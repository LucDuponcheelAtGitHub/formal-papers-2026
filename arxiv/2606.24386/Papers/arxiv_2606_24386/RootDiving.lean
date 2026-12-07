module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rolf van Lieshout, Bart van Rossum, "Line
   Planning at Scale: Models, Methods, and Insights", arXiv:2606.24386,
   https://arxiv.org/abs/2606.24386v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_24386.BranchAndPrice

/-!
# Root Diving Heuristic for Line Planning

Formalizes the branch-and-price root diving heuristic from Section 5.2 of *Line Planning at
Scale: Models, Methods, and Insights* (`arXiv:2606.24386`, `Sections/5Solution.tex`), including
fixing states, budget pruning, diving step selection, finite termination, integer line-plan
recovery, and a non-trivial active diving step witness.

## Main declarations

- `DivingState`, `DivingState.empty`, `DivingState.freeLines`, `DivingState.BudgetValid`,
  `DivingState.budgetValid_empty`, `DivingState.IsLPCompatible`, `DivingState.isLPCompatible_empty`:
  line-fixing state, budget validity, and LP compatibility.
- `divingFractionalLines`, `divingBudgetPrune`, `divingUpCandidates`, `IsDivingStep`,
  `IsDivingStep.budgetValid`, `IsDivingStep.freeLines_card_lt`, `exists_divingStep`:
  root diving iteration, rounding-up / rounding-down branching rule, and budget pruning.
- `diving_chain_length_le_card`, `exists_diving_terminal_state`,
  `DivingState.exists_isLinePlanFeasible_of_budgetValid`,
  `exists_diving_terminal_isLinePlanFeasible`:
  finite termination in at most `Fintype.card L` iterations and feasible integer line-plan recovery.
- `exists_nontrivial_divingStep`:
  non-degenerate 2-station, 2-line, 1-OD witness exhibiting an active diving step with budget
  pruning and feasible integer termination.

## Source correspondence

- `Sections/5Solution.tex` (Section 5.2, root diving heuristic):
  `DivingState`–`exists_nontrivial_divingStep`.

## Formalization notes

None for this module.
-/

@[expose] public section

namespace Papers.arxiv_2606_24386

open Finset

universe u v w

/-! ### Root Diving Heuristic and Finite Termination (Section 5.2) -/

section Diving

variable {S : Type u} {L : Type v} {OD : Type w}

/-- Fixing state in the branch-and-price root diving heuristic: disjoint sets of candidate lines
fixed to activated (`1`) and deactivated (`0`). -/
@[ext]
structure DivingState (L : Type v) where
  /-- Candidate lines fixed to activated (`z_ℓ = 1`). -/
  fixedOne : Finset L
  /-- Candidate lines fixed to deactivated (`z_ℓ = 0`). -/
  fixedZero : Finset L
  /-- No candidate line is fixed to both `0` and `1`. -/
  disjoint : Disjoint fixedOne fixedZero

namespace DivingState

/-- Empty initial diving state with no fixed lines. -/
def empty : DivingState L := ⟨∅, ∅, Finset.disjoint_empty_left _⟩

/-- Unfixed candidate lines remaining in the diving state. -/
def freeLines [Fintype L] [DecidableEq L] (st : DivingState L) : Finset L :=
  Finset.univ \ (st.fixedOne ∪ st.fixedZero)

lemma freeLines_def [Fintype L] [DecidableEq L] (st : DivingState L) :
    st.freeLines = Finset.univ \ (st.fixedOne ∪ st.fixedZero) := rfl

/-- Budget validity of a diving state: the fixed activation costs do not exceed `inst.budget`. -/
def BudgetValid (inst : LinePlanningInstance S L OD) (st : DivingState L) : Prop :=
  ∑ ℓ ∈ st.fixedOne, inst.fixCost ℓ ≤ inst.budget

lemma budgetValid_def (inst : LinePlanningInstance S L OD) (st : DivingState L) :
    st.BudgetValid inst = (∑ ℓ ∈ st.fixedOne, inst.fixCost ℓ ≤ inst.budget) := rfl

@[simp, grind =]
lemma budgetValid_iff (inst : LinePlanningInstance S L OD) (st : DivingState L) :
    st.BudgetValid inst ↔ ∑ ℓ ∈ st.fixedOne, inst.fixCost ℓ ≤ inst.budget := Iff.rfl

theorem budgetValid_empty (inst : LinePlanningInstance S L OD) :
    (DivingState.empty : DivingState L).BudgetValid inst := by
  simpa [DivingState.empty, BudgetValid] using inst.budget_nonneg

/-- Compatibility of an LP activation vector `z : L → ℝ` with the fixed bounds in `st`. -/
def IsLPCompatible (st : DivingState L) (z : L → ℝ) : Prop :=
  (∀ ℓ ∈ st.fixedOne, z ℓ = 1) ∧ (∀ ℓ ∈ st.fixedZero, z ℓ = 0)

lemma isLPCompatible_def (st : DivingState L) (z : L → ℝ) :
    st.IsLPCompatible z = ((∀ ℓ ∈ st.fixedOne, z ℓ = 1) ∧ (∀ ℓ ∈ st.fixedZero, z ℓ = 0)) := rfl

@[simp, grind =]
lemma isLPCompatible_iff (st : DivingState L) (z : L → ℝ) :
    st.IsLPCompatible z ↔ (∀ ℓ ∈ st.fixedOne, z ℓ = 1) ∧ (∀ ℓ ∈ st.fixedZero, z ℓ = 0) :=
  Iff.rfl

theorem isLPCompatible_empty (z : L → ℝ) :
    (DivingState.empty : DivingState L).IsLPCompatible z := by simp [DivingState.empty]

end DivingState

variable (inst : LinePlanningInstance S L OD)

/-- Candidate lines with strictly fractional LP activation value `0 < z ℓ < 1`. -/
noncomputable def divingFractionalLines [Fintype L] (z : L → ℝ) : Finset L := by
  classical
  exact Finset.univ.filter (fun ℓ ↦ 0 < z ℓ ∧ z ℓ < 1)

lemma mem_divingFractionalLines_iff [Fintype L] (z : L → ℝ) (ℓ : L) :
    ℓ ∈ divingFractionalLines z ↔ 0 < z ℓ ∧ z ℓ < 1 := by
  classical
  simp [divingFractionalLines]

section DivingMain

variable [DecidableEq L] [Fintype L]

/-- Budget-pruned zero-fixed line set: augments `fixedZero` with every unfixed line whose
activation cost would exceed the remaining fixed-cost budget. -/
noncomputable def divingBudgetPrune (fixedOne fixedZero : Finset L) : Finset L := by
  classical
  exact fixedZero ∪ (Finset.univ \ (fixedOne ∪ fixedZero)).filter
    (fun ℓ ↦ inst.budget < ∑ ℓ' ∈ fixedOne, inst.fixCost ℓ' + inst.fixCost ℓ)

lemma divingBudgetPrune_def (fixedOne fixedZero : Finset L) :
    divingBudgetPrune inst fixedOne fixedZero = (by
      classical
      exact fixedZero ∪ (Finset.univ \ (fixedOne ∪ fixedZero)).filter
        (fun ℓ ↦ inst.budget < ∑ ℓ' ∈ fixedOne, inst.fixCost ℓ' + inst.fixCost ℓ)) := rfl

private lemma disjoint_divingBudgetPrune {fixedOne fixedZero : Finset L}
    (hdisj : Disjoint fixedOne fixedZero) :
    Disjoint fixedOne (divingBudgetPrune inst fixedOne fixedZero) := by
  classical
  rw [divingBudgetPrune_def, Finset.disjoint_union_right]
  exact ⟨hdisj, Finset.disjoint_left.mpr fun ℓ h1 h2 ↦
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_union_left fixedZero h1)⟩

/-- Fractional lines that can be rounded up (`z_ℓ := 1`) without exceeding `inst.budget` over
the currently `1`-fixed lines. -/
noncomputable def divingUpCandidates (st : DivingState L) (z : L → ℝ) : Finset L := by
  classical
  exact (divingFractionalLines z).filter
    (fun ℓ ↦ ℓ ∈ st.freeLines ∧ ∑ ℓ' ∈ insert ℓ st.fixedOne, inst.fixCost ℓ' ≤ inst.budget)

lemma mem_divingUpCandidates_iff (st : DivingState L) (z : L → ℝ) (ℓ : L) :
    ℓ ∈ divingUpCandidates inst st z ↔ (0 < z ℓ ∧ z ℓ < 1) ∧ ℓ ∈ st.freeLines ∧
      ∑ ℓ' ∈ insert ℓ st.fixedOne, inst.fixCost ℓ' ≤ inst.budget := by
  classical
  simp [divingUpCandidates, mem_divingFractionalLines_iff]

/-- One iteration of the root diving heuristic from `st` given current LP activation vector `z`,
either rounding up the highest fractional budget-feasible line or rounding down the most
fractional line, followed by budget pruning. -/
def IsDivingStep (st : DivingState L) (z : L → ℝ) (st' : DivingState L) : Prop :=
  st.BudgetValid inst ∧ st.IsLPCompatible z ∧ (divingFractionalLines z).Nonempty ∧
  ((∃ ℓ ∈ divingUpCandidates inst st z, (∀ ℓ' ∈ divingUpCandidates inst st z, z ℓ' ≤ z ℓ) ∧
      st'.fixedOne = insert ℓ st.fixedOne ∧
      st'.fixedZero = divingBudgetPrune inst st'.fixedOne st.fixedZero) ∨
   (¬ (divingUpCandidates inst st z).Nonempty ∧ ∃ ℓ ∈ divingFractionalLines z,
      (∀ ℓ' ∈ divingFractionalLines z, |z ℓ - 1 / 2| ≤ |z ℓ' - 1 / 2|) ∧
      st'.fixedOne = st.fixedOne ∧
      st'.fixedZero = divingBudgetPrune inst st.fixedOne (insert ℓ st.fixedZero)))

lemma isDivingStep_def (st : DivingState L) (z : L → ℝ) (st' : DivingState L) :
    IsDivingStep inst st z st' = (st.BudgetValid inst ∧ st.IsLPCompatible z ∧
      (divingFractionalLines z).Nonempty ∧ ((∃ ℓ ∈ divingUpCandidates inst st z,
        (∀ ℓ' ∈ divingUpCandidates inst st z, z ℓ' ≤ z ℓ) ∧ st'.fixedOne = insert ℓ st.fixedOne ∧
        st'.fixedZero = divingBudgetPrune inst st'.fixedOne st.fixedZero) ∨
       (¬ (divingUpCandidates inst st z).Nonempty ∧ ∃ ℓ ∈ divingFractionalLines z,
        (∀ ℓ' ∈ divingFractionalLines z, |z ℓ - 1 / 2| ≤ |z ℓ' - 1 / 2|) ∧
        st'.fixedOne = st.fixedOne ∧
        st'.fixedZero = divingBudgetPrune inst st.fixedOne (insert ℓ st.fixedZero)))) := rfl

@[simp, grind =]
lemma isDivingStep_iff (st : DivingState L) (z : L → ℝ) (st' : DivingState L) :
    IsDivingStep inst st z st' ↔ st.BudgetValid inst ∧ st.IsLPCompatible z ∧
      (divingFractionalLines z).Nonempty ∧ ((∃ ℓ ∈ divingUpCandidates inst st z,
        (∀ ℓ' ∈ divingUpCandidates inst st z, z ℓ' ≤ z ℓ) ∧ st'.fixedOne = insert ℓ st.fixedOne ∧
        st'.fixedZero = divingBudgetPrune inst st'.fixedOne st.fixedZero) ∨
       (¬ (divingUpCandidates inst st z).Nonempty ∧ ∃ ℓ ∈ divingFractionalLines z,
        (∀ ℓ' ∈ divingFractionalLines z, |z ℓ - 1 / 2| ≤ |z ℓ' - 1 / 2|) ∧
        st'.fixedOne = st.fixedOne ∧
        st'.fixedZero = divingBudgetPrune inst st.fixedOne (insert ℓ st.fixedZero))) := Iff.rfl

theorem IsDivingStep.budgetValid {inst : LinePlanningInstance S L OD}
    {st st' : DivingState L} {z : L → ℝ} (hstep : IsDivingStep inst st z st') :
    st'.BudgetValid inst := by
  rcases hstep with ⟨hbud, _, _, ⟨ℓ, hℓ, _, h1, _⟩ | ⟨_, ℓ, _, _, h1, _⟩⟩
  · rw [DivingState.budgetValid_iff, h1]; exact ((mem_divingUpCandidates_iff inst st z ℓ).mp hℓ).2.2
  · rw [DivingState.budgetValid_iff, h1]; exact hbud

private lemma diving_ssubset_freeLines_card {st st' : DivingState L} {ℓ : L}
    (hℓ : ℓ ∈ st.freeLines) (h1 : st.fixedOne ⊆ st'.fixedOne)
    (h0 : st.fixedZero ⊆ st'.fixedZero) (hm : ℓ ∈ st'.fixedOne ∪ st'.fixedZero) :
    st'.freeLines.card < st.freeLines.card := by
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).mpr ⟨ℓ, hℓ, fun hmem ↦ ?_⟩)
  · intro a ha; simp only [DivingState.freeLines_def, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_union] at ha ⊢
    intro hu; exact ha (hu.elim (fun h ↦ Or.inl (h1 h)) (fun h ↦ Or.inr (h0 h)))
  · simp only [DivingState.freeLines_def, Finset.mem_sdiff, Finset.mem_univ, true_and] at hmem
    exact hmem hm

theorem IsDivingStep.freeLines_card_lt {inst : LinePlanningInstance S L OD}
    {st st' : DivingState L} {z : L → ℝ} (hstep : IsDivingStep inst st z st') :
    st'.freeLines.card < st.freeLines.card := by
  classical
  rcases hstep with ⟨_, hcomp, _, hcase⟩
  have hmem_free : ∀ ℓ ∈ divingFractionalLines z, ℓ ∈ st.freeLines := fun ℓ hℓ ↦ by
    obtain ⟨h0, h1⟩ := (mem_divingFractionalLines_iff z ℓ).mp hℓ
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ ℓ, fun hu ↦ ?_⟩
    rcases Finset.mem_union.mp hu with hf1 | hf0
    · linarith [hcomp.1 ℓ hf1]
    · linarith [hcomp.2 ℓ hf0]
  have hsub_prune : ∀ f1 f0, f0 ⊆ divingBudgetPrune inst f1 f0 := fun f1 f0 ↦ by
    rw [divingBudgetPrune_def]; exact Finset.subset_union_left
  rcases hcase with ⟨ℓ, hℓ, _, h1, h0⟩ | ⟨_, ℓ, hℓ, _, h1, h0⟩
  · exact diving_ssubset_freeLines_card ((mem_divingUpCandidates_iff inst st z ℓ).mp hℓ).2.1
      (h1 ▸ Finset.subset_insert _ _) (h0 ▸ hsub_prune _ _)
      (Finset.mem_union_left _ (h1 ▸ Finset.mem_insert_self ℓ _))
  · exact diving_ssubset_freeLines_card (hmem_free ℓ hℓ) (h1 ▸ Subset.rfl)
      (h0 ▸ (Finset.subset_insert _ _).trans (hsub_prune _ _))
      (Finset.mem_union_right _ (h0 ▸ hsub_prune _ _ (Finset.mem_insert_self ℓ _)))

/-- Existence of a valid diving step whenever at least one fractional line remains. -/
theorem exists_divingStep {st : DivingState L} {z : L → ℝ}
    (hbud : st.BudgetValid inst) (hcomp : st.IsLPCompatible z)
    (hfrac : (divingFractionalLines z).Nonempty) :
    ∃ st' : DivingState L, IsDivingStep inst st z st' := by
  classical
  by_cases hup : (divingUpCandidates inst st z).Nonempty
  · obtain ⟨ℓ, hℓ_mem, hℓ_max⟩ := Finset.exists_max_image (divingUpCandidates inst st z) z hup
    have hnot0 : ℓ ∉ st.fixedZero := fun h0 ↦ (Finset.mem_sdiff.mp
      ((mem_divingUpCandidates_iff inst st z ℓ).mp hℓ_mem).2.1).2 (Finset.mem_union_right _ h0)
    exact ⟨⟨insert ℓ st.fixedOne, divingBudgetPrune inst (insert ℓ st.fixedOne) st.fixedZero,
      disjoint_divingBudgetPrune inst (Finset.disjoint_insert_left.mpr ⟨hnot0, st.disjoint⟩)⟩,
      hbud, hcomp, hfrac, Or.inl ⟨ℓ, hℓ_mem, hℓ_max, rfl, rfl⟩⟩
  · obtain ⟨ℓ, hℓ_mem, hℓ_min⟩ :=
      Finset.exists_min_image (divingFractionalLines z) (fun ℓ ↦ |z ℓ - 1 / 2|) hfrac
    have hnot1 : ℓ ∉ st.fixedOne := fun h1 ↦ by
      have h01 := (mem_divingFractionalLines_iff z ℓ).mp hℓ_mem; linarith [hcomp.1 ℓ h1]
    exact ⟨⟨st.fixedOne, divingBudgetPrune inst st.fixedOne (insert ℓ st.fixedZero),
      disjoint_divingBudgetPrune inst (Finset.disjoint_insert_right.mpr ⟨hnot1, st.disjoint⟩)⟩,
      hbud, hcomp, hfrac, Or.inr ⟨hup, ℓ, hℓ_mem, hℓ_min, rfl, rfl⟩⟩

/-- Finite termination bound for the root diving heuristic: any sequence of consecutive diving
steps starting from `st 0` has length at most `(st 0).freeLines.card ≤ Fintype.card L`. -/
theorem diving_chain_length_le_card {n : ℕ} {st : ℕ → DivingState L} {z : ℕ → L → ℝ}
    (hchain : ∀ t < n, IsDivingStep inst (st t) (z t) (st (t + 1))) : n ≤ Fintype.card L := by
  have hdrop : ∀ t ≤ n, (st t).freeLines.card + t ≤ (st 0).freeLines.card := fun t ht ↦ by
    induction t with
    | zero => simp
    | succ t ih =>
      have := ih (Nat.le_of_succ_le ht)
      have := (hchain t (Nat.lt_of_succ_le ht)).freeLines_card_lt; omega
  have h0 := hdrop n le_rfl
  have hcard : (st 0).freeLines.card ≤ Fintype.card L := by
    simpa [DivingState.freeLines_def] using
      Finset.card_le_univ (Finset.univ \ ((st 0).fixedOne ∪ (st 0).fixedZero))
  omega

/-- Any diving trajectory driven by LP solutions `z t` compatible with `st t` must reach a
budget-valid terminal state within `t ≤ Fintype.card L` iterations where all activation variables
are binary (`z t ℓ = 0 ∨ z t ℓ = 1`) whenever `∀ ℓ, 0 ≤ z t ℓ ∧ z t ℓ ≤ 1`. -/
theorem exists_diving_terminal_state {st : ℕ → DivingState L} {z : ℕ → L → ℝ}
    (hst0 : st 0 = DivingState.empty) (hbounds : ∀ t ℓ, 0 ≤ z t ℓ ∧ z t ℓ ≤ 1)
    (hcomp : ∀ t, (st t).IsLPCompatible (z t))
    (hprog : ∀ t, (st t).BudgetValid inst → (st t).IsLPCompatible (z t) →
      (divingFractionalLines (z t)).Nonempty → IsDivingStep inst (st t) (z t) (st (t + 1))) :
    ∃ t ≤ Fintype.card L, (st t).BudgetValid inst ∧ ∀ ℓ : L, z t ℓ = 0 ∨ z t ℓ = 1 := by
  by_contra hnone; push Not at hnone
  have hchain : ∀ k ≤ Fintype.card L,
      (st k).BudgetValid inst ∧ (divingFractionalLines (z k)).Nonempty := by
    intro k hk; induction k with
    | zero =>
      refine ⟨hst0 ▸ DivingState.budgetValid_empty inst, ?_⟩
      obtain ⟨ℓ, hℓ⟩ := hnone 0 (Nat.zero_le _) (hst0 ▸ DivingState.budgetValid_empty inst)
      exact ⟨ℓ, (mem_divingFractionalLines_iff (z 0) ℓ).mpr
        ⟨lt_of_le_of_ne (hbounds 0 ℓ).1 (Ne.symm hℓ.1), lt_of_le_of_ne (hbounds 0 ℓ).2 hℓ.2⟩⟩
    | succ k ih =>
      obtain ⟨hbud_k, hfrac_k⟩ := ih (Nat.le_of_succ_le hk)
      have hbud_succ := (hprog k hbud_k (hcomp k) hfrac_k).budgetValid
      obtain ⟨ℓ, hℓ⟩ := hnone (k + 1) hk hbud_succ
      exact ⟨hbud_succ, ⟨ℓ, (mem_divingFractionalLines_iff (z (k + 1)) ℓ).mpr
        ⟨lt_of_le_of_ne (hbounds (k + 1) ℓ).1 (Ne.symm hℓ.1),
          lt_of_le_of_ne (hbounds (k + 1) ℓ).2 hℓ.2⟩⟩⟩
  have hlen := diving_chain_length_le_card inst fun t ht ↦
    hprog t (hchain t (Nat.lt_succ_iff.mp ht)).1 (hcomp t) (hchain t (Nat.lt_succ_iff.mp ht)).2
  omega

/-- Combined root diving termination and integer line-plan recovery: any diving trajectory driven
by LP-feasible solutions `(y t, z t)` compatible with `st t` terminates in `t ≤ Fintype.card L`
iterations with a budget-valid state `st t` and a compatible feasible integer line plan
`(yNat, zBool)`. -/
theorem exists_diving_terminal_isLinePlanFeasible [DecidableEq S] [Fintype inst.ptn.edgeSet]
    {st : ℕ → DivingState L} {y z : ℕ → L → ℝ}
    (hst0 : st 0 = DivingState.empty)
    (hlp : ∀ t, IsLinePlanLPFeasible inst (y t) (z t))
    (hcomp : ∀ t, (st t).IsLPCompatible (z t))
    (hprog : ∀ t, (st t).BudgetValid inst → (st t).IsLPCompatible (z t) →
      (divingFractionalLines (z t)).Nonempty → IsDivingStep inst (st t) (z t) (st (t + 1))) :
    ∃ t ≤ Fintype.card L, ∃ (yNat : L → ℕ) (zBool : L → Bool),
      (st t).BudgetValid inst ∧ IsLinePlanFeasible inst yNat zBool ∧
      (st t).IsLPCompatible (fun ℓ ↦ boolIndicator (zBool ℓ)) := by
  obtain ⟨t, ht, hbud, hbin⟩ := exists_diving_terminal_state inst hst0
    (fun t ℓ ↦ ((isLinePlanLPFeasible_iff inst (y t) (z t)).mp (hlp t)).2.1 ℓ) hcomp hprog
  refine ⟨t, ht, fun ℓ ↦ Nat.floor (y t ℓ), fun ℓ ↦ decide (z t ℓ = 1), hbud,
    (hlp t).floor_isLinePlanFeasible_of_binary hbin, ?_⟩
  have hzeq : (fun ℓ ↦ boolIndicator (decide (z t ℓ = 1))) = z t := funext fun ℓ ↦ by
    rcases hbin ℓ with hz0 | hz1
    · rw [hz0]; norm_num [boolIndicator_false]
    · rw [hz1]; simp
  rw [hzeq]
  exact hcomp t

end DivingMain

/-- Any budget-valid diving state yields a feasible integer line plan `(y = 0, z)` activating the
lines in `st.fixedOne`. -/
theorem DivingState.exists_isLinePlanFeasible_of_budgetValid [DecidableEq S] [DecidableEq L]
    [Fintype L] [Fintype inst.ptn.edgeSet] {st : DivingState L} (hbud : st.BudgetValid inst) :
    IsLinePlanFeasible inst (fun _ ↦ 0) (fun ℓ ↦ decide (ℓ ∈ st.fixedOne)) := by
  classical
  refine ⟨fun c ↦ by simpa using inst.maxFreq_nonneg c,
    fun ℓ ↦ by simp [mul_nonneg (inst.maxLineFreq_nonneg ℓ) (boolIndicator_nonneg _)], ?_⟩
  calc ∑ ℓ : L, (inst.varCost ℓ * ((0 : ℕ) : ℝ) +
          inst.fixCost ℓ * boolIndicator (decide (ℓ ∈ st.fixedOne)))
      = ∑ ℓ : L, if ℓ ∈ st.fixedOne then inst.fixCost ℓ else 0 :=
        Finset.sum_congr rfl fun ℓ _ ↦ by by_cases h : ℓ ∈ st.fixedOne <;> simp [h]
    _ = ∑ ℓ ∈ st.fixedOne, inst.fixCost ℓ := by rw [← Finset.sum_filter]; simp
    _ ≤ inst.budget := hbud

/-- Non-degenerate 2-station (`Bool`), 2-line (`Bool`), 1-OD (`Unit`) witness with unit fixed
activation costs and unit budget exhibiting an active `IsDivingStep` from `DivingState.empty` at
`z₀ = (1/2, 1/2)` that fixes `false` to `1`, prunes `true` to `0` via `divingBudgetPrune`, and
terminates with an LP-compatible, LP-feasible, and integer-feasible line plan. -/
theorem exists_nontrivial_divingStep :
    ∃ (inst : LinePlanningInstance Bool Bool Unit)
      (y₀ z₀ : Bool → ℝ) (st₁ : DivingState Bool)
      (yNat : Bool → ℕ) (zBool : Bool → Bool),
      (∀ ℓ, inst.fixCost ℓ = 1) ∧ inst.budget = 1 ∧
      z₀ false = 1 / 2 ∧ z₀ true = 1 / 2 ∧
      (∀ [Fintype inst.ptn.edgeSet], IsLinePlanLPFeasible inst y₀ z₀) ∧
      IsDivingStep inst DivingState.empty z₀ st₁ ∧
      false ∈ st₁.fixedOne ∧
      true ∈ st₁.fixedZero ∧
      st₁.fixedZero = divingBudgetPrune inst st₁.fixedOne DivingState.empty.fixedZero ∧
      st₁.freeLines = ∅ ∧
      divingFractionalLines (fun ℓ ↦ boolIndicator (zBool ℓ)) = ∅ ∧
      st₁.BudgetValid inst ∧
      st₁.IsLPCompatible (fun ℓ ↦ boolIndicator (zBool ℓ)) ∧
      (∀ [Fintype inst.ptn.edgeSet],
        IsLinePlanLPFeasible inst (fun ℓ ↦ (yNat ℓ : ℝ)) (fun ℓ ↦ boolIndicator (zBool ℓ))) ∧
      (∀ [Fintype inst.ptn.edgeSet], IsLinePlanFeasible inst yNat zBool) := by
  let ptn : SimpleGraph Bool := ⊤
  have hft : ptn.Adj false true := by decide
  have htf : ptn.Adj true false := by decide
  let wF : ptn.Walk false true := SimpleGraph.Walk.cons hft .nil
  let wT : ptn.Walk true false := SimpleGraph.Walk.cons htf .nil
  let lineF : DirectedLine ptn :=
    ⟨false, true, ⟨wF, by rw [SimpleGraph.Walk.isPath_def]; simp [wF]⟩, by simp [wF]⟩
  let lineT : DirectedLine ptn :=
    ⟨true, false, ⟨wT, by rw [SimpleGraph.Walk.isPath_def]; simp [wT]⟩, by simp [wT]⟩
  let inst : LinePlanningInstance Bool Bool Unit :=
    { ptn := ptn
      connTime := fun _ ↦ 1
      connTime_nonneg := fun _ ↦ zero_le_one
      maxFreq := fun _ ↦ 2
      maxFreq_nonneg := fun _ ↦ by norm_num
      line := fun ℓ ↦ if ℓ then lineT else lineF
      lineCap := fun _ ↦ 2
      lineCap_nonneg := fun _ ↦ by norm_num
      varCost := fun _ ↦ 0
      varCost_nonneg := fun _ ↦ le_rfl
      fixCost := fun _ ↦ 1
      fixCost_nonneg := fun _ ↦ zero_le_one
      budget := 1
      budget_nonneg := zero_le_one
      origin := fun _ ↦ false
      dest := fun _ ↦ true
      origin_ne_dest := fun _ ↦ by decide
      demand := fun _ ↦ 1
      demand_nonneg := fun _ ↦ zero_le_one
      penalty := fun _ ↦ 10
      penalty_nonneg := fun _ ↦ by norm_num
      transferPenalty := 1
      transferPenalty_nonneg := zero_le_one }
  let y₀ : Bool → ℝ := fun _ ↦ 1 / 2
  let z₀ : Bool → ℝ := fun _ ↦ 1 / 2
  let st₁ : DivingState Bool :=
    { fixedOne := {false}
      fixedZero := divingBudgetPrune inst {false} DivingState.empty.fixedZero
      disjoint := disjoint_divingBudgetPrune inst (by simp [DivingState.empty]) }
  let yNat : Bool → ℕ := fun ℓ ↦ if ℓ then 0 else 1
  let zBool : Bool → Bool := fun ℓ ↦ !ℓ
  have hfrac : (divingFractionalLines z₀).Nonempty :=
    ⟨false, (mem_divingFractionalLines_iff z₀ false).mpr ⟨by norm_num [z₀], by norm_num [z₀]⟩⟩
  have hup_false : false ∈ divingUpCandidates inst DivingState.empty z₀ := by
    rw [mem_divingUpCandidates_iff]
    refine ⟨⟨by norm_num [z₀], by norm_num [z₀]⟩, ?_, ?_⟩
    · simp [DivingState.freeLines_def, DivingState.empty]
    · simp [DivingState.empty, inst]
  have hstep : IsDivingStep inst DivingState.empty z₀ st₁ := by
    refine ⟨DivingState.budgetValid_empty inst, DivingState.isLPCompatible_empty z₀, hfrac,
      Or.inl ⟨false, hup_false, fun ℓ' _ ↦ le_rfl, rfl, rfl⟩⟩
  have htrue_prune : true ∈ st₁.fixedZero := by
    dsimp only [st₁]
    rw [divingBudgetPrune_def]
    refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨?_, ?_⟩)
    · simp [DivingState.empty]
    · norm_num [inst]
  have hfree : st₁.freeLines = ∅ := by
    rw [DivingState.freeLines_def, Finset.eq_empty_iff_forall_notMem]
    intro ℓ hℓ
    rw [Finset.mem_sdiff, Finset.mem_union] at hℓ
    cases ℓ
    · exact hℓ.2 (Or.inl (Finset.mem_singleton_self false))
    · exact hℓ.2 (Or.inr htrue_prune)
  have hfrac_term : divingFractionalLines (fun ℓ ↦ boolIndicator (zBool ℓ)) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro ℓ hℓ
    rw [mem_divingFractionalLines_iff] at hℓ
    cases ℓ <;> norm_num [zBool, boolIndicator_true, boolIndicator_false] at hℓ
  have hbud₁ : st₁.BudgetValid inst := by
    rw [DivingState.budgetValid_iff]
    simp [st₁, inst]
  have hcomp₁ : st₁.IsLPCompatible (fun ℓ ↦ boolIndicator (zBool ℓ)) := by
    rw [DivingState.isLPCompatible_iff]
    refine ⟨fun ℓ hℓ ↦ ?_, fun ℓ hℓ ↦ ?_⟩
    · have hfalse : ℓ = false := Finset.mem_singleton.mp hℓ
      subst hfalse
      simp [zBool, boolIndicator_true]
    · have hne : ℓ ≠ false :=
        fun heq ↦ Finset.disjoint_left.mp st₁.disjoint (heq ▸ Finset.mem_singleton_self false) hℓ
      have htrue : ℓ = true := Bool.eq_true_of_not_eq_false hne
      subst htrue
      simp [zBool, boolIndicator_false]
  have hfeas : ∀ [Fintype inst.ptn.edgeSet], IsLinePlanFeasible inst yNat zBool := by
    intro _
    rw [isLinePlanFeasible_iff]
    refine ⟨fun c ↦ ?_, fun ℓ ↦ ?_, ?_⟩
    · calc ∑ ℓ ∈ inst.linesOnEdge c, (yNat ℓ : ℝ)
          ≤ ∑ ℓ : Bool, (yNat ℓ : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun _ _ _ ↦ Nat.cast_nonneg _
        _ = 1 := by norm_num [yNat]
        _ ≤ inst.maxFreq c := by norm_num [inst]
    · cases ℓ
      · have hzb : zBool false = true := rfl
        rw [hzb, boolIndicator_true, mul_one, LinePlanningInstance.le_maxLineFreq_iff]
        intro c _
        norm_num [yNat, inst]
      · simp [yNat, zBool, boolIndicator_false]
    · simp [inst, yNat, zBool, boolIndicator_true, boolIndicator_false]
  refine ⟨inst, y₀, z₀, st₁, yNat, zBool, fun _ ↦ rfl, rfl, rfl, rfl, ?_, hstep,
    Finset.mem_singleton_self false, htrue_prune, rfl, hfree, hfrac_term, hbud₁, hcomp₁,
    fun [Fintype inst.ptn.edgeSet] ↦ hfeas.to_isLinePlanLPFeasible, hfeas⟩
  intro _
  rw [isLinePlanLPFeasible_iff]
  refine ⟨fun _ ↦ by norm_num [y₀], fun _ ↦ ⟨by norm_num [z₀], by norm_num [z₀]⟩, fun c ↦ ?_,
    fun ℓ ↦ ?_, ?_⟩
  · calc ∑ ℓ ∈ inst.linesOnEdge c, y₀ ℓ
        ≤ ∑ ℓ : Bool, y₀ ℓ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ by norm_num [y₀]
      _ = 1 := by norm_num [y₀]
      _ ≤ inst.maxFreq c := by norm_num [inst]
  · rw [mul_comm, ← div_le_iff₀' (by norm_num [z₀])]
    rw [LinePlanningInstance.le_maxLineFreq_iff]
    intro c _
    norm_num [y₀, z₀, inst]
  · norm_num [inst, y₀, z₀]

end Diving

end Papers.arxiv_2606_24386
