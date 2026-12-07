module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuki Nishimura, "Closure Semantics for Weak
   Modal Logics: Completeness and Representations", arXiv:2610.01433,
   https://arxiv.org/abs/2610.01433v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_01433.PrimrecFormula

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Dedup

/-!
# Bounded Closure Stabilization and Primitive-Recursive Decidability of $L_\Lambda$

This module formalizes the subformula-bounded closure characterization of $\mathrm{cl}_\Lambda$,
its finite-stage stabilization, the executable finite-countermodel search algorithm, decidability,
and primitive recursiveness of $L_\Lambda$ for $\Lambda \subseteq \{\mathsf{M, C, N, K}\}$ from
Subsection 3.1 (`main.tex:472-503`) of Yuki Nishimura, *Closure Semantics for Weak Modal Logics:
Completeness and Representations* (`arXiv:2610.01433v2`), under standard Lean axioms.

## Main declarations

- `IsSubClosed`, `boundedStage`, `boundedCl`, `mem_onePointCl_iff_mem_boundedCl`:
  subformula-closed sets and equivalence of full closure $\mathrm{cl}_\Lambda(X)$ with the
  $S$-restricted closure `boundedCl Λ S X` on elements of $S$.
- `stepPredBool`, `boundedStepList`, `clArenaList`, `boundedInitList`, `clMemBool`,
  `clMemBool_eq_true_iff`, `primrec_clMemBool`: executable list-level bounded closure, finite
  cardinality stabilization at `|S|` stages, and primitive recursiveness of
  $\psi \in \mathrm{cl}_\Lambda(G(\Delta))$.
- `genList`, `evalCandBool`, `decideLogicBool`, `decideLogicBool_eq_true_iff`,
  `primrec_decideLogicBool`: candidate singleton-model evaluation and executable decision
  procedure for $L_\Lambda$.
- `decidable_logic`, `decidablePred_logic`, `exists_decider_logic`, `primrecPred_logic`,
  `decidable_logicML0`, `primrecPred_logicML0`, `primrecPred_logic_axiomPrinciples`:
  decidability and primitive recursiveness of $L_\Lambda$ for every
  $\Lambda \subseteq \{\mathsf{M, C, N, K}\}$.

## Source correspondence

- Subsection 3.1, Corollary 3.14
  (`\label{cor:decidability}`, `main.tex:472-503`): `IsSubClosed`, `boundedStage`, `boundedCl`,
  `mem_onePointCl_iff_mem_boundedCl`, `clMemBool`, `clMemBool_eq_true_iff`, `primrec_clMemBool`,
  `evalCandBool`, `decideLogicBool`, `decideLogicBool_eq_true_iff`, `primrec_decideLogicBool`,
  `decidable_logic`, `decidablePred_logic`, `exists_decider_logic`, `primrecPred_logic`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_01433

universe u

/-! ### Subformula-Closed Sets and Subformula-Bounded Closure `boundedCl` -/

/-- A set `S` of modal formulas is subformula-closed if $\varphi \in S$ implies
$\mathsf{Sub}(\varphi) \subseteq S$. -/
def IsSubClosed {K : Type u} (S : Set (Formula K)) : Prop :=
  ∀ ⦃φ : Formula K⦄, φ ∈ S → φ.subSet ⊆ S

lemma isSubClosed_def {K : Type u} (S : Set (Formula K)) :
    IsSubClosed S = ∀ ⦃φ : Formula K⦄, φ ∈ S → φ.subSet ⊆ S := by rfl

@[simp, grind =]
theorem isSubClosed_iff {K : Type u} {S : Set (Formula K)} :
    IsSubClosed S ↔ ∀ ⦃φ : Formula K⦄, φ ∈ S → φ.subSet ⊆ S := by rfl

theorem isSubClosed_subSetOfSet {K : Type u} (A : Set (Formula K)) :
    IsSubClosed (subSetOfSet A) := by
  intro φ hφ ψ hψ
  rcases mem_subSetOfSet_iff.mp hφ with ⟨γ, hγ, hφγ⟩
  exact mem_subSetOfSet_iff.mpr ⟨γ, hγ, Formula.subSet_trans hφγ hψ⟩

theorem IsSubClosed.of_imp_mem {K : Type u} {S : Set (Formula K)} (hS : IsSubClosed S)
    {α β : Formula K} (h : α.imp β ∈ S) : α ∈ S ∧ β ∈ S := by
  rcases Formula.mem_subSet_of_imp_mem_subSet (α.imp β).self_mem_subSet with ⟨hα, hβ⟩
  exact ⟨hS h hα, hS h hβ⟩

theorem IsSubClosed.of_and_mem {K : Type u} {S : Set (Formula K)} (hS : IsSubClosed S)
    {α β : Formula K} (h : α.and β ∈ S) : α ∈ S ∧ β ∈ S := by
  rcases Formula.mem_subSet_of_and_mem_subSet (α.and β).self_mem_subSet with ⟨hα, hβ⟩
  exact ⟨hS h hα, hS h hβ⟩

/-- Iterative closure stage sequence restricted at each stage to a bounding formula set `S`. -/
def boundedStage {K : Type u} (Λ : Set ModalPrinciple) (S X : Set (Formula K)) :
    ℕ → Set (Formula K)
  | 0 => onePointStage Λ X 0 ∩ S
  | n + 1 => onePointStep Λ (boundedStage Λ S X n) ∩ S

lemma boundedStage_zero {K : Type u} (Λ : Set ModalPrinciple) (S X : Set (Formula K)) :
    boundedStage Λ S X 0 = onePointStage Λ X 0 ∩ S := by rfl
lemma boundedStage_succ {K : Type u} (Λ : Set ModalPrinciple) (S X : Set (Formula K)) (n : ℕ) :
    boundedStage Λ S X (n + 1) = onePointStep Λ (boundedStage Λ S X n) ∩ S := by rfl

theorem boundedStage_subset_right {K : Type u} (Λ : Set ModalPrinciple) (S X : Set (Formula K))
    (n : ℕ) : boundedStage Λ S X n ⊆ S := by
  cases n <;> exact Set.inter_subset_right

theorem boundedStage_subset_onePointStage {K : Type u} (Λ : Set ModalPrinciple)
    (S X : Set (Formula K)) (n : ℕ) : boundedStage Λ S X n ⊆ onePointStage Λ X n := by
  induction n with
  | zero => exact Set.inter_subset_left
  | succ k ih =>
    rw [onePointStage_succ]
    exact Set.inter_subset_left.trans (onePointStep_mono Λ ih)

theorem boundedStage_succ_subset {K : Type u} (Λ : Set ModalPrinciple) (S X : Set (Formula K))
    (n : ℕ) : boundedStage Λ S X n ⊆ boundedStage Λ S X (n + 1) :=
  fun _ h ↦ ⟨subset_onePointStep Λ _ h, boundedStage_subset_right Λ S X n h⟩

theorem boundedStage_mono_nat {K : Type u} (Λ : Set ModalPrinciple) (S X : Set (Formula K))
    {m n : ℕ} (h : m ≤ n) : boundedStage Λ S X m ⊆ boundedStage Λ S X n := by
  induction h with
  | refl => exact Set.Subset.rfl
  | step _ ih => exact ih.trans (boundedStage_succ_subset Λ S X _)

theorem boundedStage_eq_of_stabilize {K : Type u} {Λ : Set ModalPrinciple}
    {S X : Set (Formula K)} {k : ℕ} (hstab : boundedStage Λ S X (k + 1) = boundedStage Λ S X k) :
    ∀ {m : ℕ}, k ≤ m → boundedStage Λ S X m = boundedStage Λ S X k := by
  intro m hm
  induction hm with
  | refl => rfl
  | step _ ih => rw [boundedStage_succ, ih, ← boundedStage_succ, hstab]

/-- Bounded closure $\bigcup_{n \in \mathbb{N}} \text{boundedStage}_\Lambda(S, X, n)$. -/
def boundedCl {K : Type u} (Λ : Set ModalPrinciple) (S X : Set (Formula K)) : Set (Formula K) :=
  ⋃ n : ℕ, boundedStage Λ S X n

lemma boundedCl_def {K : Type u} (Λ : Set ModalPrinciple) (S X : Set (Formula K)) :
    boundedCl Λ S X = ⋃ n : ℕ, boundedStage Λ S X n := by rfl

@[simp, grind =]
theorem mem_boundedCl_iff {K : Type u} {Λ : Set ModalPrinciple} {S X : Set (Formula K)}
    {φ : Formula K} :
    φ ∈ boundedCl Λ S X ↔ ∃ n : ℕ, φ ∈ boundedStage Λ S X n := by simp [boundedCl_def]

theorem boundedCl_subset_right {K : Type u} (Λ : Set ModalPrinciple) (S X : Set (Formula K)) :
    boundedCl Λ S X ⊆ S :=
  Set.iUnion_subset (boundedStage_subset_right Λ S X)

theorem boundedCl_subset_onePointCl {K : Type u} (Λ : Set ModalPrinciple)
    (S X : Set (Formula K)) : boundedCl Λ S X ⊆ onePointCl Λ X := by
  intro φ hφ
  rcases mem_boundedCl_iff.mp hφ with ⟨n, hn⟩
  exact mem_onePointCl_iff.mpr ⟨n, boundedStage_subset_onePointStage Λ S X n hn⟩

private inductive InAndClosure {K : Type u} (Λ : Set ModalPrinciple)
    (Y : Set (Formula K)) : Formula K → Prop
  | base {φ : Formula K} (h : φ ∈ Y) : InAndClosure Λ Y φ
  | and_intro {φ ψ : Formula K} (hC : .C ∈ Λ) :
      InAndClosure Λ Y φ → InAndClosure Λ Y ψ → InAndClosure Λ Y (φ.and ψ)

private lemma inAndClosure_mem_boundedCl {K : Type u} {Λ : Set ModalPrinciple}
    {S X : Set (Formula K)} (hS : IsSubClosed S) {ζ : Formula K}
    (h : InAndClosure Λ (boundedCl Λ S X) ζ) (hζ : ζ ∈ S) :
    ζ ∈ boundedCl Λ S X := by
  induction h with
  | base hY => exact hY
  | @and_intro φ ψ hC _ _ ih₁ ih₂ =>
    rcases hS.of_and_mem hζ with ⟨hφS, hψS⟩
    rcases mem_boundedCl_iff.mp (ih₁ hφS) with ⟨m₁, hm₁⟩
    rcases mem_boundedCl_iff.mp (ih₂ hψS) with ⟨m₂, hm₂⟩
    refine mem_boundedCl_iff.mpr ⟨max m₁ m₂ + 1, ?_⟩
    rw [boundedStage_succ, onePointStep_def]
    exact ⟨Or.inl (Or.inr ⟨hC, φ, ψ,
      boundedStage_mono_nat Λ S X (Nat.le_max_left m₁ m₂) hm₁,
      boundedStage_mono_nat Λ S X (Nat.le_max_right m₁ m₂) hm₂, rfl⟩), hζ⟩

private lemma imp_mem_boundedCl_of_inAndClosure {K : Type u} {Λ : Set ModalPrinciple}
    {S X : Set (Formula K)} {α β : Formula K}
    (h : InAndClosure Λ (boundedCl Λ S X) (α.imp β)) :
    α.imp β ∈ boundedCl Λ S X := by
  generalize hEq : α.imp β = θ at h
  cases h with
  | base hY => exact hEq ▸ hY
  | and_intro _ _ _ => exact False.elim (Formula.imp_ne_and _ _ _ _ hEq)

private lemma inAndClosure_of_and {K : Type u} {Λ : Set ModalPrinciple}
    {S X : Set (Formula K)} (hS : IsSubClosed S) (hM : .M ∈ Λ) {α β : Formula K}
    (h : InAndClosure Λ (boundedCl Λ S X) (α.and β)) :
    InAndClosure Λ (boundedCl Λ S X) α ∧ InAndClosure Λ (boundedCl Λ S X) β := by
  generalize hEq : α.and β = θ at h
  cases h with
  | base hY =>
    subst hEq
    have hαβS : α.and β ∈ S := boundedCl_subset_right Λ S X hY
    rcases hS.of_and_mem hαβS with ⟨hαS, hβS⟩
    rcases mem_boundedCl_iff.mp hY with ⟨m, hm⟩
    have hstep : ∀ {θ : Formula K},
        (∃ χ, θ.and χ ∈ boundedStage Λ S X m ∨ χ.and θ ∈ boundedStage Λ S X m) →
        θ ∈ S → θ ∈ boundedStage Λ S X (m + 1) := fun hex hθS ↦ by
      rw [boundedStage_succ, onePointStep_def]
      exact ⟨Or.inl (Or.inl (Or.inr ⟨hM, hex⟩)), hθS⟩
    exact ⟨.base (mem_boundedCl_iff.mpr ⟨m + 1, hstep ⟨β, Or.inl hm⟩ hαS⟩),
      .base (mem_boundedCl_iff.mpr ⟨m + 1, hstep ⟨α, Or.inr hm⟩ hβS⟩)⟩
  | and_intro _ h₁ h₂ =>
    rcases Formula.and_inj.mp hEq.symm with ⟨rfl, rfl⟩
    exact ⟨h₁, h₂⟩

private lemma onePointStage_subset_inAndClosure {K : Type u} {Λ : Set ModalPrinciple}
    {S X : Set (Formula K)} (hS : IsSubClosed S) (hXS : X ⊆ S) (htop : .top ∈ S) :
    ∀ (n : ℕ) {ζ : Formula K},
      ζ ∈ onePointStage Λ X n → InAndClosure Λ (boundedCl Λ S X) ζ := by
  intro n
  induction n with
  | zero =>
    intro ζ hζ
    rw [onePointStage_zero] at hζ
    rcases hζ with hX | ⟨hN, rfl⟩
    · refine .base (mem_boundedCl_iff.mpr ⟨0, ?_⟩)
      rw [boundedStage_zero, onePointStage_zero]
      exact ⟨Or.inl hX, hXS hX⟩
    · refine .base (mem_boundedCl_iff.mpr ⟨0, ?_⟩)
      rw [boundedStage_zero, onePointStage_zero]
      exact ⟨Or.inr ⟨hN, rfl⟩, htop⟩
  | succ k ih =>
    intro ζ hζ
    rw [onePointStage_succ, onePointStep_def] at hζ
    rcases hζ with (((hprev | ⟨hM, χ, h₁ | h₂⟩) | ⟨hC, ψ, χ, h₁, h₂, rfl⟩) | ⟨hK, ψ, h₁, h₂⟩)
    · exact ih hprev
    · exact (inAndClosure_of_and hS hM (ih h₁)).1
    · exact (inAndClosure_of_and hS hM (ih h₂)).2
    · exact .and_intro hC (ih h₁) (ih h₂)
    · have himpY := imp_mem_boundedCl_of_inAndClosure (ih h₂)
      rcases hS.of_imp_mem (boundedCl_subset_right Λ S X himpY) with ⟨hψS, hζS⟩
      have hψY := inAndClosure_mem_boundedCl hS (ih h₁) hψS
      rcases mem_boundedCl_iff.mp hψY with ⟨m₁, hm₁⟩
      rcases mem_boundedCl_iff.mp himpY with ⟨m₂, hm₂⟩
      refine .base (mem_boundedCl_iff.mpr ⟨max m₁ m₂ + 1, ?_⟩)
      rw [boundedStage_succ, onePointStep_def]
      exact ⟨Or.inr ⟨hK, ψ,
        boundedStage_mono_nat Λ S X (Nat.le_max_left m₁ m₂) hm₁,
        boundedStage_mono_nat Λ S X (Nat.le_max_right m₁ m₂) hm₂⟩, hζS⟩

/-- Subformula-bounded closure characterization: if `S` is subformula-closed with $X \subseteq S$
and $\top \in S$, then for every $\psi \in S$, $\psi \in \mathrm{cl}_\Lambda(X)$ if and only if
$\psi$ belongs to the $S$-restricted closure `boundedCl Λ S X`. -/
theorem mem_onePointCl_iff_mem_boundedCl {K : Type u} {Λ : Set ModalPrinciple}
    {S X : Set (Formula K)} (hS : IsSubClosed S) (hXS : X ⊆ S) (htop : .top ∈ S)
    {ψ : Formula K} (hψ : ψ ∈ S) :
    ψ ∈ onePointCl Λ X ↔ ψ ∈ boundedCl Λ S X := by
  refine ⟨fun hcl ↦ ?_, fun hb ↦ boundedCl_subset_onePointCl Λ S X hb⟩
  rcases mem_onePointCl_iff.mp hcl with ⟨n, hn⟩
  exact inAndClosure_mem_boundedCl hS (onePointStage_subset_inAndClosure hS hXS htop n hn) hψ

/-! ### Executable List-Level Bounded Closure and Finite Stabilization -/

/-- Boolean test for whether `θ` is generated in one step from `YL` under flags `bM, bC, bK`. -/
def stepPredBool {K : Type u} [DecidableEq K] (bM bC bK : Bool) (YL : List (Formula K))
    (θ : Formula K) : Bool :=
  decide (θ ∈ YL) ||
    (bM && YL.any fun η ↦
      (η.unAnd?.map fun p ↦ decide (θ = p.1) || decide (θ = p.2)).getD false) ||
    (bC && YL.any fun α ↦ YL.any fun β ↦ decide (θ = α.and β)) ||
    (bK && YL.any fun α ↦ decide (α.imp θ ∈ YL))

/-- One-step bounded closure on lists, filtering the ambient subformula list `S`. -/
def boundedStepList {K : Type u} [DecidableEq K] (bM bC bK : Bool)
    (S YL : List (Formula K)) : List (Formula K) :=
  S.filter (stepPredBool bM bC bK YL)

/-- Finite subformula arena $\mathsf{Sub}(G \cup \{\psi, \top\})$ presented as a list. -/
def clArenaList {K : Type u} (G : List (Formula K)) (ψ : Formula K) : List (Formula K) :=
  (G ++ [ψ, .top]).flatMap Formula.subList

/-- Stage-0 list of the bounded closure inside `S`. -/
def boundedInitList {K : Type u} [DecidableEq K] (bN : Bool)
    (S G : List (Formula K)) : List (Formula K) :=
  S.filter fun θ ↦ decide (θ ∈ G) || (bN && decide (θ = .top))

/-- Executable Boolean decision function testing $\psi \in \mathrm{cl}_\Lambda(\{\theta \in G\})$
by iterating `boundedStepList` for `|clArenaList G ψ|` stages. -/
def clMemBool {K : Type u} [DecidableEq K] (bM bC bN bK : Bool)
    (G : List (Formula K)) (ψ : Formula K) : Bool :=
  let S := clArenaList G ψ
  decide (ψ ∈ (boundedStepList bM bC bK S)^[S.length] (boundedInitList bN S G))

private lemma stepPredBool_eq_true_iff {K : Type u} [DecidableEq K] {Λ : Set ModalPrinciple}
    {bM bC bK : Bool} (hbM : .M ∈ Λ ↔ bM = true) (hbC : .C ∈ Λ ↔ bC = true)
    (hbK : .K ∈ Λ ↔ bK = true) (YL : List (Formula K)) (θ : Formula K) :
    stepPredBool bM bC bK YL θ = true ↔ θ ∈ onePointStep Λ {x | x ∈ YL} := by
  simp only [stepPredBool, onePointStep_def, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true,
    decide_eq_true_eq, Set.mem_union, Set.mem_ofPred_eq, ← hbM, ← hbC, ← hbK]
  have hMiff : (∃ x ∈ YL,
      (Option.map (fun p ↦ decide (θ = p.1) || decide (θ = p.2)) x.unAnd?).getD false = true) ↔
      ∃ χ : Formula K, θ.and χ ∈ YL ∨ χ.and θ ∈ YL := by
    constructor
    · rintro ⟨η, hη, hopt⟩
      cases hu : η.unAnd? with
      | none => simp [hu] at hopt
      | some p =>
        rw [hu] at hopt
        have hEq := Formula.unAnd?_eq_some_iff.mp hu
        simp only [Option.map_some, Option.getD_some, Bool.or_eq_true, decide_eq_true_eq] at hopt
        rcases hopt with rfl | rfl
        · exact ⟨p.2, Or.inl (hEq ▸ hη)⟩
        · exact ⟨p.1, Or.inr (hEq ▸ hη)⟩
    · rintro ⟨χ, h₁ | h₂⟩
      · refine ⟨θ.and χ, h₁, ?_⟩
        rw [Formula.unAnd?_eq_some_iff.mpr rfl]; simp
      · refine ⟨χ.and θ, h₂, ?_⟩
        rw [Formula.unAnd?_eq_some_iff.mpr rfl]; simp
  have hCiff : (∃ α ∈ YL, ∃ β ∈ YL, θ = α.and β) ↔
      ∃ ψ χ : Formula K, ψ ∈ YL ∧ χ ∈ YL ∧ θ = ψ.and χ :=
    ⟨fun ⟨α, hα, β, hβ, h⟩ ↦ ⟨α, β, hα, hβ, h⟩,
      fun ⟨ψ, χ, hψ, hχ, h⟩ ↦ ⟨ψ, hψ, χ, hχ, h⟩⟩
  rw [hMiff, hCiff]

private lemma setOf_iterate_boundedStepList {K : Type u} [DecidableEq K] {Λ : Set ModalPrinciple}
    {bM bC bN bK : Bool} (hbM : .M ∈ Λ ↔ bM = true) (hbC : .C ∈ Λ ↔ bC = true)
    (hbN : .N ∈ Λ ↔ bN = true) (hbK : .K ∈ Λ ↔ bK = true) (S G : List (Formula K)) (n : ℕ) :
    {θ | θ ∈ (boundedStepList bM bC bK S)^[n] (boundedInitList bN S G)} =
      boundedStage Λ {θ | θ ∈ S} {θ | θ ∈ G} n := by
  induction n with
  | zero =>
    ext θ
    simp only [Function.iterate_zero, id_eq, boundedInitList, List.mem_filter, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, ← hbN, boundedStage_zero, onePointStage_zero,
      Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq]
    tauto
  | succ k ih =>
    rw [Function.iterate_succ_apply', boundedStage_succ]
    ext θ
    simp only [boundedStepList, List.mem_filter,
      stepPredBool_eq_true_iff hbM hbC hbK _ θ, Set.mem_inter_iff, Set.mem_ofPred_eq]
    have hEq : {x | x ∈ (boundedStepList bM bC bK S)^[k] (boundedInitList bN S G)} =
        boundedStage Λ {x | x ∈ S} {x | x ∈ G} k := ih
    rw [hEq]
    exact and_comm

private lemma exists_stabilize_le_card {α : Type u} (U : Finset α)
    (A : ℕ → Finset α) (hsubU : ∀ n, A n ⊆ U) (hmono : ∀ n, A n ⊆ A (n + 1)) :
    ∃ k ≤ U.card, A (k + 1) = A k := by
  by_contra hnone
  push Not at hnone
  have hgrow : ∀ j ≤ U.card + 1, j ≤ (A j).card := by
    intro j hj
    induction j with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have hi : i ≤ U.card := by omega
      have hssub : A i ⊂ A (i + 1) :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hmono i, (hnone i hi).symm⟩
      have hlt := Finset.card_lt_card hssub
      have hprev := ih (by omega)
      omega
  have hle : (A (U.card + 1)).card ≤ U.card := Finset.card_le_card (hsubU (U.card + 1))
  have hge := hgrow (U.card + 1) le_rfl
  omega

/-- Exact semantic correctness of `clMemBool`: for Boolean flags matching $\Lambda$,
`clMemBool bM bC bN bK G ψ = true` iff
$\psi \in \mathrm{cl}_\Lambda(\{\theta \mid \theta \in G\})$. -/
theorem clMemBool_eq_true_iff {K : Type u} [DecidableEq K] {Λ : Set ModalPrinciple}
    {bM bC bN bK : Bool} (hbM : .M ∈ Λ ↔ bM = true) (hbC : .C ∈ Λ ↔ bC = true)
    (hbN : .N ∈ Λ ↔ bN = true) (hbK : .K ∈ Λ ↔ bK = true)
    (G : List (Formula K)) (ψ : Formula K) :
    clMemBool bM bC bN bK G ψ = true ↔ ψ ∈ onePointCl Λ {θ | θ ∈ G} := by
  let S := clArenaList G ψ
  let S_set : Set (Formula K) := {θ | θ ∈ S}
  let G_set : Set (Formula K) := {θ | θ ∈ G}
  have hS_eq : S_set = subSetOfSet (G_set ∪ {ψ, .top}) := by
    ext θ
    simp only [S_set, S, clArenaList, Set.mem_ofPred_eq, List.mem_flatMap, List.mem_append,
      List.mem_cons, List.not_mem_nil, or_false, mem_subSetOfSet_iff, Set.mem_union,
      Set.mem_insert_iff, Set.mem_singleton_iff, Formula.mem_subSet_iff, G_set]
  have hS_closed : IsSubClosed S_set := hS_eq ▸ isSubClosed_subSetOfSet _
  have hGS : G_set ⊆ S_set := by
    intro γ hγ
    rw [hS_eq, mem_subSetOfSet_iff]
    exact ⟨γ, Or.inl hγ, γ.self_mem_subSet⟩
  have hψS : ψ ∈ S_set := by
    rw [hS_eq, mem_subSetOfSet_iff]
    exact ⟨ψ, Or.inr (Or.inl rfl), ψ.self_mem_subSet⟩
  have htopS : .top ∈ S_set := by
    rw [hS_eq, mem_subSetOfSet_iff]
    exact ⟨.top, Or.inr (Or.inr rfl), Formula.self_mem_subSet .top⟩
  let Y : ℕ → List (Formula K) :=
    fun n ↦ (boundedStepList bM bC bK S)^[n] (boundedInitList bN S G)
  have hY_set : ∀ n, {θ | θ ∈ Y n} = boundedStage Λ S_set G_set n :=
    setOf_iterate_boundedStepList hbM hbC hbN hbK S G
  let A : ℕ → Finset (Formula K) := fun n ↦ (Y n).toFinset
  have hA_coe : ∀ n, (A n : Set (Formula K)) = boundedStage Λ S_set G_set n := by
    intro n; ext θ; simp [A, ← hY_set n]
  have hsubU : ∀ n, A n ⊆ S.toFinset := by
    intro n θ hθ
    rw [List.mem_toFinset] at hθ ⊢
    have hmem : θ ∈ boundedStage Λ S_set G_set n := by rw [← hY_set n]; exact hθ
    exact boundedStage_subset_right Λ S_set G_set n hmem
  have hmono : ∀ n, A n ⊆ A (n + 1) := by
    intro n θ hθ
    rw [← Finset.mem_coe, hA_coe] at hθ ⊢
    exact boundedStage_succ_subset Λ S_set G_set n hθ
  obtain ⟨k, hk_card, hAk⟩ := exists_stabilize_le_card S.toFinset A hsubU hmono
  have hk_len : k ≤ S.length := hk_card.trans (List.toFinset_card_le S)
  have hstab : boundedStage Λ S_set G_set (k + 1) = boundedStage Λ S_set G_set k := by
    rw [← hA_coe (k + 1), ← hA_coe k, hAk]
  have hstage_eq_cl : boundedStage Λ S_set G_set S.length = boundedCl Λ S_set G_set := by
    apply Set.Subset.antisymm
    · exact fun θ hθ ↦ mem_boundedCl_iff.mpr ⟨S.length, hθ⟩
    · intro θ hθ
      rcases mem_boundedCl_iff.mp hθ with ⟨m, hm⟩
      by_cases hmk : m ≤ k
      · exact boundedStage_mono_nat Λ S_set G_set (hmk.trans hk_len) hm
      · have hkm : k ≤ m := by omega
        rw [boundedStage_eq_of_stabilize hstab hk_len]
        rwa [boundedStage_eq_of_stabilize hstab hkm] at hm
  change decide (ψ ∈ Y S.length) = true ↔ ψ ∈ onePointCl Λ G_set
  rw [decide_eq_true_eq, mem_onePointCl_iff_mem_boundedCl hS_closed hGS htopS hψS, ← hstage_eq_cl]
  change ψ ∈ {θ | θ ∈ Y S.length} ↔ ψ ∈ boundedStage Λ S_set G_set S.length
  rw [hY_set S.length]

/-! ### Candidate Singleton-Model Evaluation and Executable Decider `decideLogicBool` -/

/-- List presentation of `onePointGen {φ.neg} {θ ∈ ΔL}` for `U_L = φ.neg.subStarList`. -/
def genList {K : Type u} [DecidableEq K] (U_L ΔL : List (Formula K)) : List (Formula K) :=
  U_L.filter fun ψ ↦ decide (ψ.box ∈ ΔL)

/-- Executable truth evaluation of a formula `χ` at the singleton world of `onePointModelOfSet`
for candidate subset `ΔL` over `U_L`. -/
def evalCandBool {K : Type u} [DecidableEq K] (bM bC bN bK : Bool)
    (U_L ΔL : List (Formula K)) : Formula K → Bool
  | .var p => decide (.var p ∈ ΔL)
  | .top => true
  | .neg α => !(evalCandBool bM bC bN bK U_L ΔL α)
  | .imp α β => !(evalCandBool bM bC bN bK U_L ΔL α) || evalCandBool bM bC bN bK U_L ΔL β
  | .box α => clMemBool bM bC bN bK (genList U_L ΔL) α

theorem evalCandBool_eq_true_iff_satisfies {K : Type u} [DecidableEq K] {Λ : Set ModalPrinciple}
    {bM bC bN bK : Bool} (hbM : .M ∈ Λ ↔ bM = true) (hbC : .C ∈ Λ ↔ bC = true)
    (hbN : .N ∈ Λ ↔ bN = true) (hbK : .K ∈ Λ ↔ bK = true)
    (φ : Formula K) (ΔL : List (Formula K)) (χ : Formula K) :
    evalCandBool bM bC bN bK φ.neg.subStarList ΔL χ = true ↔
      (onePointModelOfSet Λ {φ.neg} {θ | θ ∈ ΔL}).Satisfies (onePointElem _) χ := by
  have hgen : {ψ | ψ ∈ genList φ.neg.subStarList ΔL} =
      onePointGen {φ.neg} {θ | θ ∈ ΔL} := by
    ext ψ
    simp [genList, onePointGen_def]
  induction χ with
  | var p =>
    simp [evalCandBool, ClosureModel.satisfies_var, onePointModelOfSet_val]
  | top => simp [evalCandBool]
  | neg α ih =>
    simp only [evalCandBool, Bool.not_eq_true', ClosureModel.satisfies_neg, ← ih,
      Bool.eq_false_iff]
  | imp α β ih₁ ih₂ =>
    simp only [evalCandBool, Bool.or_eq_true, Bool.not_eq_true', ClosureModel.satisfies_imp,
      ← ih₁, ← ih₂, Bool.eq_false_iff]
    tauto
  | box α _ =>
    simp only [evalCandBool, clMemBool_eq_true_iff hbM hbC hbN hbK _ α, hgen,
      ClosureModel.satisfies_box, onePointModelOfSet_cl, onePointModelOfSet_gen]

/-- Executable Boolean decider for $\varphi \in L_\Lambda$, testing satisfaction of $\varphi$ in
every candidate singleton model over `powersetList φ.neg.subStarList`. -/
def decideLogicBool {K : Type u} [DecidableEq K] (bM bC bN bK : Bool) (φ : Formula K) : Bool :=
  let U_L := φ.neg.subStarList
  (powersetList U_L).all fun ΔL ↦ evalCandBool bM bC bN bK U_L ΔL φ

/-- Exact soundness and completeness of `decideLogicBool` for
$\Lambda \subseteq \{\mathsf{M, C, N, K}\}$. -/
theorem decideLogicBool_eq_true_iff {K : Type u} [DecidableEq K] {Λ : Set ModalPrinciple}
    (hΛ : Λ ⊆ axiomPrinciples) {bM bC bN bK : Bool}
    (hbM : .M ∈ Λ ↔ bM = true) (hbC : .C ∈ Λ ↔ bC = true)
    (hbN : .N ∈ Λ ↔ bN = true) (hbK : .K ∈ Λ ↔ bK = true) (φ : Formula K) :
    decideLogicBool bM bC bN bK φ = true ↔ φ ∈ logic Λ := by
  simp only [decideLogicBool, List.all_eq_true,
    evalCandBool_eq_true_iff_satisfies hbM hbC hbN hbK φ]
  constructor
  · intro hall
    by_contra hnot
    have hnotd : ¬ Derives Λ ∅ φ := by rwa [derives_empty_iff]
    have hcons : IsConsistent Λ {φ.neg} := by
      simpa using (not_derives_iff_isConsistent_insert_neg ∅ φ).mp hnotd
    set Δ := chosenSubStarMCS Λ {φ.neg} hcons
    have hΔsub : Δ ⊆ {ψ | ψ ∈ φ.neg.subStarList} := by
      intro ψ hψ
      have hmem := chosenSubStarMCS_subset_subStarSetOfSet hcons hψ
      simpa using hmem
    obtain ⟨ΔL, hΔL_mem, hΔL_eq⟩ := exists_mem_powersetList_of_subset hΔsub
    have hsatL := hall ΔL hΔL_mem
    have hsatΔ : (onePointModelOfSet Λ {φ.neg} Δ).Satisfies (onePointElem Δ) φ := by
      rw [← hΔL_eq]; exact hsatL
    have hΔ := isSubStarMaxConsistent_chosenSubStarMCS hcons
    have hneg_mem : φ.neg ∈ subStarSetOfSet ({φ.neg} : Set (Formula K)) :=
      subset_subStarSetOfSet _ (Set.mem_singleton φ.neg)
    have hφΔ := (truth_lemma_onepoint hΔ (onePointElem Δ)
      (mem_subStarSetOfSet_of_neg_mem hneg_mem)).mp hsatΔ
    exact (hΔ.neg_mem_iff hneg_mem).mp
      (subset_chosenSubStarMCS hcons (Set.mem_singleton φ.neg)) hφΔ
  · intro hφ ΔL _
    let M := onePointModelOfSet Λ {φ.neg} {θ | θ ∈ ΔL}
    have hF : M.toClosureFrame.SatisfiesAll Λ := corresponding_lemma_onepoint hΛ {φ.neg} _
    have hval := (ClosureFrame.valid_iff.mp (valid_of_mem_logic hF hφ)) M.val (onePointElem _)
    simpa [ClosureFrame.withVal_self] using hval

/-! ### Primitive Recursiveness and Decidability of $L_\Lambda$ -/

private lemma primrecRel_mem_list {α : Type u} [Primcodable α] :
    PrimrecRel (fun (x : α) (L : List α) ↦ x ∈ L) :=
  (PrimrecRel.exists_mem_list Primrec.eq).swap.of_eq fun x L ↦ by simp

private lemma primrecRel_stepPredBool {K : Type u} [Primcodable K] [DecidableEq K]
    (bM bC bK : Bool) :
    PrimrecRel (fun (θ : Formula K) (YL : List (Formula K)) ↦
      stepPredBool bM bC bK YL θ = true) := by
  have h1 : PrimrecPred (fun p : Formula K × List (Formula K) ↦ p.1 ∈ p.2) :=
    primrecRel_mem_list.comp Primrec.fst Primrec.snd
  have hMrel : PrimrecRel (fun (η : Formula K) (θ : Formula K) ↦
      (η.unAnd?.map fun q ↦ decide (θ = q.1) || decide (θ = q.2)).getD false = true) := by
    have hf : Primrec (fun p : Formula K × Formula K ↦
        (p.1.unAnd?.map fun q ↦ decide (p.2 = q.1) || decide (p.2 = q.2)).getD false) :=
      Primrec.option_getD.comp
        (Primrec.option_map (Formula.primrec_unAnd?.comp Primrec.fst)
          (Primrec.or.comp
            (Primrec.eq.decide.comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
            (Primrec.eq.decide.comp (Primrec.snd.comp Primrec.fst)
              (Primrec.snd.comp Primrec.snd))).to₂)
        (Primrec.const false)
    exact (Primrec.eq.comp hf (Primrec.const true)).primrecRel
  have h2 : PrimrecPred (fun p : Formula K × List (Formula K) ↦
      bM = true ∧ ∃ η ∈ p.2,
        (η.unAnd?.map fun q ↦ decide (p.1 = q.1) || decide (p.1 = q.2)).getD false = true) :=
    (Primrec.eq.comp (Primrec.const bM) (Primrec.const true)).and
      ((PrimrecRel.exists_mem_list hMrel).comp Primrec.snd Primrec.fst)
  have hCinner : PrimrecRel (fun (α : Formula K) (p : Formula K × List (Formula K)) ↦
      ∃ β ∈ p.2, p.1 = α.and β) := by
    have hCeq : PrimrecRel (fun (β : Formula K) (q : Formula K × Formula K) ↦
        q.2 = q.1.and β) :=
      (Primrec.eq.comp (Primrec.snd.comp Primrec.snd)
        (Formula.primrec_and.comp (Primrec.fst.comp Primrec.snd) Primrec.fst)).primrecRel
    exact (PrimrecRel.exists_mem_list hCeq).comp₂ (Primrec.snd.comp Primrec.snd).to₂
      (Primrec₂.pair.comp₂ Primrec₂.left (Primrec.fst.comp Primrec.snd).to₂)
  have h3 : PrimrecPred (fun p : Formula K × List (Formula K) ↦
      bC = true ∧ ∃ α ∈ p.2, ∃ β ∈ p.2, p.1 = α.and β) :=
    (Primrec.eq.comp (Primrec.const bC) (Primrec.const true)).and
      ((PrimrecRel.exists_mem_list hCinner).comp Primrec.snd Primrec.id)
  have hKrel : PrimrecRel (fun (α : Formula K) (p : Formula K × List (Formula K)) ↦
      α.imp p.1 ∈ p.2) :=
    (primrecRel_mem_list.comp
      (Formula.primrec_imp.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).primrecRel
  have h4 : PrimrecPred (fun p : Formula K × List (Formula K) ↦
      bK = true ∧ ∃ α ∈ p.2, α.imp p.1 ∈ p.2) :=
    (Primrec.eq.comp (Primrec.const bK) (Primrec.const true)).and
      ((PrimrecRel.exists_mem_list hKrel).comp Primrec.snd Primrec.id)
  refine ((h1.or h2).or h3 |>.or h4).primrecRel.of_eq fun θ YL ↦ ?_
  simp only [stepPredBool, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq]

private lemma primrec_boundedStepList {K : Type u} [Primcodable K] [DecidableEq K]
    (bM bC bK : Bool) :
    Primrec₂
      (boundedStepList bM bC bK : List (Formula K) → List (Formula K) → List (Formula K)) :=
  (PrimrecRel.listFilter (primrecRel_stepPredBool bM bC bK)).of_eq fun _ _ ↦ rfl

/-- Primitive recursiveness of `clMemBool` for fixed Boolean flags `bM, bC, bN, bK`. -/
theorem primrec_clMemBool {K : Type u} [Primcodable K] [DecidableEq K] (bM bC bN bK : Bool) :
    Primrec₂ (clMemBool bM bC bN bK : List (Formula K) → Formula K → Bool) := by
  have hS : Primrec (fun p : List (Formula K) × Formula K ↦ clArenaList p.1 p.2) :=
    Primrec.list_flatMap
      (Primrec.list_append.comp Primrec.fst
        (Primrec.list_cons.comp Primrec.snd (Primrec.const [Formula.top])))
      (Formula.primrec_subList.comp Primrec.snd).to₂
  have hinitRel : PrimrecRel (fun (θ : Formula K) (G : List (Formula K)) ↦
      (decide (θ ∈ G) || (bN && decide (θ = .top))) = true) := by
    have hp : PrimrecPred (fun q : Formula K × List (Formula K) ↦
        q.1 ∈ q.2 ∨ (bN = true ∧ q.1 = .top)) :=
      (primrecRel_mem_list.comp Primrec.fst Primrec.snd).or
        ((Primrec.eq.comp (Primrec.const bN) (Primrec.const true)).and
          (Primrec.eq.comp Primrec.fst (Primrec.const Formula.top)))
    exact hp.primrecRel.of_eq fun θ G ↦ by simp [Bool.or_eq_true, Bool.and_eq_true]
  have hX₀ : Primrec (fun p : List (Formula K) × Formula K ↦
      boundedInitList bN (clArenaList p.1 p.2) p.1) :=
    (PrimrecRel.listFilter hinitRel).comp hS Primrec.fst
  have hiter : Primrec (fun p : List (Formula K) × Formula K ↦
      (boundedStepList bM bC bK (clArenaList p.1 p.2))^[(clArenaList p.1 p.2).length]
        (boundedInitList bN (clArenaList p.1 p.2) p.1)) :=
    Primrec.nat_iterate (Primrec.list_length.comp hS) hX₀
      ((primrec_boundedStepList bM bC bK).comp (hS.comp Primrec.fst) Primrec.snd).to₂
  exact (primrecRel_mem_list.comp Primrec.snd hiter).decide.to₂

private lemma primrec_genList {K : Type u} [Primcodable K] [DecidableEq K] :
    Primrec₂ (genList : List (Formula K) → List (Formula K) → List (Formula K)) := by
  have hrel : PrimrecRel (fun (ψ : Formula K) (ΔL : List (Formula K)) ↦ ψ.box ∈ ΔL) :=
    (primrecRel_mem_list.comp (Formula.primrec_box.comp Primrec.fst) Primrec.snd).primrecRel
  exact (PrimrecRel.listFilter hrel).of_eq fun _ _ ↦ rfl

private lemma primrec_evalCandBool {K : Type u} [Primcodable K] [DecidableEq K]
    (bM bC bN bK : Bool) :
    Primrec₂ (fun (a : List (Formula K) × List (Formula K)) (χ : Formula K) ↦
      evalCandBool bM bC bN bK a.1 a.2 χ) := by
  let f : (List (Formula K) × List (Formula K)) → Formula K → Bool :=
    fun a χ ↦ evalCandBool bM bC bN bK a.1 a.2 χ
  let g : (List (Formula K) × List (Formula K)) → Formula K × List Bool → Option Bool :=
    fun a q ↦ some <|
      if q.1 = .top then true
      else if q.1.unVar?.isSome then decide (q.1 ∈ a.2)
      else if q.1.unNeg?.isSome then !(q.2.getD 0 false)
      else if q.1.unImp?.isSome then !(q.2.getD 0 false) || q.2.getD 1 false
      else (q.1.unBox?.map (clMemBool bM bC bN bK (genList a.1 a.2))).getD false
  have hg : Primrec₂ g := by
    let P := (List (Formula K) × List (Formula K)) × (Formula K × List Bool)
    have hχ : Primrec (fun x : P ↦ x.2.1) := Primrec.fst.comp Primrec.snd
    have hbs : Primrec (fun x : P ↦ x.2.2) := Primrec.snd.comp Primrec.snd
    have hΔL : Primrec (fun x : P ↦ x.1.2) := Primrec.snd.comp Primrec.fst
    have hgen : Primrec (fun x : P ↦ genList x.1.1 x.1.2) :=
      primrec_genList.comp (Primrec.fst.comp Primrec.fst) hΔL
    have hb0 : Primrec (fun x : P ↦ !(x.2.2.getD 0 false)) :=
      Primrec.not.comp ((Primrec.list_getD false).comp hbs (Primrec.const 0))
    have hb1 : Primrec (fun x : P ↦ x.2.2.getD 1 false) :=
      (Primrec.list_getD false).comp hbs (Primrec.const 1)
    have hbox : Primrec (fun x : P ↦
        (x.2.1.unBox?.map (clMemBool bM bC bN bK (genList x.1.1 x.1.2))).getD false) :=
      Primrec.option_getD.comp
        (Primrec.option_map (Formula.primrec_unBox?.comp hχ)
          ((primrec_clMemBool bM bC bN bK).comp (hgen.comp Primrec.fst) Primrec.snd).to₂)
        (Primrec.const false)
    exact (Primrec.option_some.comp <|
      Primrec.ite (Primrec.eq.comp hχ (Primrec.const Formula.top)) (Primrec.const true) <|
      Primrec.ite
        (Primrec.eq.comp (Primrec.option_isSome.comp (Formula.primrec_unVar?.comp hχ))
          (Primrec.const true))
        (primrecRel_mem_list.comp hχ hΔL).decide <|
      Primrec.ite
        (Primrec.eq.comp (Primrec.option_isSome.comp (Formula.primrec_unNeg?.comp hχ))
          (Primrec.const true))
        hb0 <|
      Primrec.ite
        (Primrec.eq.comp (Primrec.option_isSome.comp (Formula.primrec_unImp?.comp hχ))
          (Primrec.const true))
        (Primrec.or.comp hb0 hb1) hbox).to₂
  refine Primrec.nat_omega_rec f
    (Primrec.encode.comp Primrec.snd).to₂
    (Formula.primrec_children.comp Primrec.snd).to₂
    hg (fun _ _ _ h ↦ Formula.encode_lt_of_mem_children h) fun a χ ↦ ?_
  cases χ <;> simp [f, g, evalCandBool]

/-- Primitive recursiveness of the Boolean decider `decideLogicBool`. -/
theorem primrec_decideLogicBool {K : Type u} [Primcodable K] [DecidableEq K]
    (bM bC bN bK : Bool) : Primrec (decideLogicBool (K := K) bM bC bN bK) := by
  have hrel : PrimrecRel (fun (ΔL : List (Formula K)) (φ : Formula K) ↦
      evalCandBool bM bC bN bK φ.neg.subStarList ΔL φ = true) := by
    have hp : Primrec (fun p : List (Formula K) × Formula K ↦
        evalCandBool bM bC bN bK p.2.neg.subStarList p.1 p.2) :=
      (primrec_evalCandBool bM bC bN bK).comp
        (Primrec₂.pair.comp
          (Formula.primrec_subStarList.comp (Formula.primrec_neg.comp Primrec.snd))
          Primrec.fst)
        Primrec.snd
    exact (Primrec.eq.comp hp (Primrec.const true)).primrecRel
  have hpred : PrimrecPred (fun φ : Formula K ↦
      ∀ ΔL ∈ powersetList φ.neg.subStarList,
        evalCandBool bM bC bN bK φ.neg.subStarList ΔL φ = true) :=
    (PrimrecRel.forall_mem_list hrel).comp
      (primrec_powersetList.comp (Formula.primrec_subStarList.comp Formula.primrec_neg))
      Primrec.id
  exact hpred.decide.of_eq fun φ ↦ by rw [Bool.eq_iff_iff]; simp [decideLogicBool]

/-- Constructive decision procedure for $\varphi \in L_\Lambda$ whenever
$\Lambda \subseteq \{\mathsf{M, C, N, K}\}$ has decidable membership and `K` has decidable
equality. -/
@[instance_reducible]
def decidable_logic {K : Type u} [DecidableEq K] {Λ : Set ModalPrinciple}
    (hΛ : Λ ⊆ axiomPrinciples) [DecidablePred (· ∈ Λ)] :
    DecidablePred (· ∈ logic (K := K) Λ) :=
  fun φ ↦ decidable_of_iff
    (decideLogicBool (decide (.M ∈ Λ)) (decide (.C ∈ Λ))
      (decide (.N ∈ Λ)) (decide (.K ∈ Λ)) φ = true)
    (decideLogicBool_eq_true_iff hΛ (by simp) (by simp) (by simp) (by simp) φ)

/-- Alias for `decidable_logic`. -/
abbrev decidablePred_logic {K : Type u} [DecidableEq K] {Λ : Set ModalPrinciple}
    (hΛ : Λ ⊆ axiomPrinciples) [DecidablePred (· ∈ Λ)] :
    DecidablePred (· ∈ logic (K := K) Λ) :=
  decidable_logic hΛ

/-- For every subset $\Lambda \subseteq \{\mathsf{M, C, N, K}\}$ and `K` with decidable equality,
some four-flag specialization of the executable `decideLogicBool` decides $L_\Lambda$. -/
theorem exists_decideLogicBool {K : Type u} [DecidableEq K] {Λ : Set ModalPrinciple}
    (hΛ : Λ ⊆ axiomPrinciples) :
    ∃ bM bC bN bK : Bool, ∀ φ : Formula K,
      φ ∈ logic Λ ↔ decideLogicBool bM bC bN bK φ = true := by
  have hex : ∀ X : ModalPrinciple, ∃ b : Bool, X ∈ Λ ↔ b = true := fun X ↦ by
    by_cases hX : X ∈ Λ
    · exact ⟨true, by simp [hX]⟩
    · exact ⟨false, by simp [hX]⟩
  obtain ⟨bM, hbM⟩ := hex .M
  obtain ⟨bC, hbC⟩ := hex .C
  obtain ⟨bN, hbN⟩ := hex .N
  obtain ⟨bK, hbK⟩ := hex .K
  exact ⟨bM, bC, bN, bK, fun φ ↦ (decideLogicBool_eq_true_iff hΛ hbM hbC hbN hbK φ).symm⟩

/-- Existence of a total Boolean decision function for $L_\Lambda$ for every subset
$\Lambda \subseteq \{\mathsf{M, C, N, K}\}$. -/
theorem exists_decider_logic {K : Type u} {Λ : Set ModalPrinciple}
    (hΛ : Λ ⊆ axiomPrinciples) :
    ∃ f : Formula K → Bool, ∀ φ : Formula K, φ ∈ logic Λ ↔ f φ = true := by
  classical
  obtain ⟨bM, bC, bN, bK, h⟩ := exists_decideLogicBool (K := K) hΛ
  exact ⟨decideLogicBool bM bC bN bK, h⟩

/-- Every weak modal logic $L_\Lambda$ with $\Lambda \subseteq \{\mathsf{M, C, N, K}\}$ is
primitive recursive (`PrimrecPred`). -/
theorem primrecPred_logic {K : Type u} [Primcodable K] {Λ : Set ModalPrinciple}
    (hΛ : Λ ⊆ axiomPrinciples) :
    PrimrecPred (· ∈ logic (K := K) Λ) := by
  let _ : DecidableEq K := Encodable.decidableEqOfEncodable K
  have hex : ∀ X : ModalPrinciple, ∃ b : Bool, X ∈ Λ ↔ b = true := fun X ↦ by
    by_cases hX : X ∈ Λ
    · exact ⟨true, by simp [hX]⟩
    · exact ⟨false, by simp [hX]⟩
  obtain ⟨bM, hbM⟩ := hex .M
  obtain ⟨bC, hbC⟩ := hex .C
  obtain ⟨bN, hbN⟩ := hex .N
  obtain ⟨bK, hbK⟩ := hex .K
  have hp : PrimrecPred (fun φ : Formula K ↦ decideLogicBool bM bC bN bK φ = true) :=
    Primrec.eq.comp (primrec_decideLogicBool bM bC bN bK) (Primrec.const true)
  exact hp.of_eq fun φ ↦ decideLogicBool_eq_true_iff hΛ hbM hbC hbN hbK φ

/-- Constructive decision procedure for the least modal logic $\mathbf{ML}_0 = L_\emptyset$. -/
@[instance_reducible]
def decidable_logicML0 {K : Type u} [DecidableEq K] : DecidablePred (· ∈ logicML0 K) :=
  decidable_logic (Set.empty_subset axiomPrinciples)

/-- The least modal logic $\mathbf{ML}_0 = L_\emptyset$ is primitive recursive. -/
theorem primrecPred_logicML0 {K : Type u} [Primcodable K] : PrimrecPred (· ∈ logicML0 K) :=
  primrecPred_logic (Set.empty_subset axiomPrinciples)

/-- The full rule-free logic $L_{\{\mathsf{M, C, N, K}\}}$ is primitive recursive. -/
theorem primrecPred_logic_axiomPrinciples {K : Type u} [Primcodable K] :
    PrimrecPred (· ∈ logic (K := K) axiomPrinciples) :=
  primrecPred_logic Set.Subset.rfl

end Papers.arxiv_2610_01433

