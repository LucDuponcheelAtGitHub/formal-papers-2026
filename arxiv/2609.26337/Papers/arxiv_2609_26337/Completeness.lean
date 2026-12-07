module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robbe Van den Eede, "An Infinitary and a
   Cyclic Sequent Calculus for Non-Monotone Inductive Definitions", arXiv:2609.26337 (v1),
   https://arxiv.org/abs/2609.26337. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2609_26337.SearchTree
import «Papers».arxiv_2609_26337.Justifications
import «Papers».arxiv_2609_26337.Soundness
import Mathlib.Data.Nat.Pairing

/-!
# Completeness of the Infinitary Sequent Calculus $\mathrm{SC}_{\mathrm{FO(ID)}}^\infty$

This module proves completeness of the infinitary sequent calculus
$\mathrm{SC}_{\mathrm{FO(ID)}}^\infty$ with respect to the well-founded semantics of
$\mathrm{FO(ID)}$ (`completeness.tex` Theorem 6.1 and `app-completeness.tex` Appendix D). Given a
valid sequent $\mathcal{S} = (\Phi, \Gamma \vdash \Delta)$, we inspect its exhaustive search tree
$\mathcal{D}_\omega$ under a fair schedule with unrestricted cuts (`AllowCut := fun _ ↦ True`). If
$\mathcal{D}_\omega$ had an untraceable infinite branch $\pi$, the limit sequent
$(\Gamma_\omega, \Delta_\omega)$ would partition all $\mathrm{FO}$-formulas, induce a congruence
$\sim$ on $\mathrm{FO}$-terms, and yield a quotient structure $\mathcal{I}_\omega$ that satisfies
$\Gamma_\omega$, refutes $\Delta_\omega$, and models $\Phi$ under the well-founded semantics via
good limit justifications $J_\omega$ whose positive or mixed infinite branches would produce
infinitely progressing traces along tails of $\pi$. We also formalize a concrete counterexample
showing that indexing definitional schedule elements solely by syntactic rule instances in
Definition D.2 fails to expand defined antecedent atoms whose arguments are not syntactic
rule-head instances.

## Main declarations

- `Papers.arxiv_2609_26337.prop_limit_sequent_partition`: Limit-sequent partition of all
  $\mathrm{FO}$-formulas along any infinite branch of $\mathcal{D}_\omega$ (`AllowCut := True`).
- `Papers.arxiv_2609_26337.termEqRel`, `Papers.arxiv_2609_26337.prop_equiv_relation`,
  `Papers.arxiv_2609_26337.termSetoid`, `Papers.arxiv_2609_26337.CountermodelDom`: Term
  congruence $t \sim s \iff (t = s) \in \Gamma_\omega$ and quotient domain of $\mathcal{I}_\omega$.
- `Papers.arxiv_2609_26337.countermodel`, `Papers.arxiv_2609_26337.prop_eval_term_eq_quot`,
  `Papers.arxiv_2609_26337.prop_cnt_fo_forms`,
  `Papers.arxiv_2609_26337.lem_interchange_equivalent_terms`: Quotient countermodel
  $\mathcal{I}_\omega$, term evaluation $t^{\mathcal{I}_\omega} = [t]$, first-order truth lemma, and
  unrestricted equivalent-term interchange in $(\Gamma_\omega, \Delta_\omega)$.
- `Papers.arxiv_2609_26337.Justification.Extends`,
  `Papers.arxiv_2609_26337.DomFOCorr`: Extension relation on justifications and domain-formula
  correspondence machinery supporting `CompletenessTheorems.lean`.

## Source correspondence

- `app-completeness.tex`: Appendix D, Proposition D.3, Definition D.4, Lemma D.5,
  Proposition D.6, Definition D.7, Proposition D.8, and Proposition D.9.
-/

public section

namespace Papers.arxiv_2609_26337

/-! ### Section 1: Finite Branch Trace Segments, Limit Partition, and Term Congruence -/

private theorem dite_pos_eq {α : Type*} {P : Prop} {inst : Decidable P} (h : P)
    (a : P → α) (b : ¬ P → α) : @dite α P inst a b = a h := by
  cases inst with | isTrue hp => rfl | isFalse hnp => exact False.elim (hnp h)

private theorem dite_neg_eq {α : Type*} {P : Prop} {inst : Decidable P} (h : ¬ P)
    (a : P → α) (b : ¬ P → α) : @dite α P inst a b = b h := by
  cases inst with | isTrue hp => exact False.elim (h hp) | isFalse _ => rfl

private theorem ite_pos_eq {α : Type*} {P : Prop} {inst : Decidable P} (h : P) (a b : α) :
    @ite α P inst a b = a := dite_pos_eq h _ _

private theorem ite_neg_eq {α : Type*} {P : Prop} {inst : Decidable P} (h : ¬ P) (a b : α) :
    @ite α P inst a b = b := dite_neg_eq h _ _

private theorem fresh_sup_add_not_mem (B : Finset ObjSym) {k : ℕ} (hk : 1 ≤ k) :
    B.sup id + k ∉ B := fun hmem ↦
  Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hk) (Finset.le_sup (f := id) hmem))

/-- Finite trace segment along branch `π` from step `e₁` (formula `τ₁`) to `e₂` (`τ₂`). -/
def IsBranchTraceSeg {Node : Type*} (D : InfDerivation Node) (π : ℕ → Node)
    (e₁ e₂ : ℕ) (τ₁ τ₂ : FOFormula) : Prop :=
  e₁ ≤ e₂ ∧ ∃ σ : ℕ → FOFormula, σ 0 = τ₁ ∧ σ (e₂ - e₁) = τ₂ ∧
    ∀ j < e₂ - e₁, D.IsEdgeTrace (π (e₁ + j)) (π (e₁ + j + 1)) (σ j) (σ (j + 1))

/-- Trace segment along `π` from `e₁` to `e₂` containing at least one progression point. -/
def IsBranchProgSeg {Node : Type*} (D : InfDerivation Node) (π : ℕ → Node)
    (e₁ e₂ : ℕ) (τ₁ τ₂ : FOFormula) : Prop :=
  e₁ < e₂ ∧ ∃ σ : ℕ → FOFormula, σ 0 = τ₁ ∧ σ (e₂ - e₁) = τ₂ ∧
    (∀ j < e₂ - e₁, D.IsEdgeTrace (π (e₁ + j)) (π (e₁ + j + 1)) (σ j) (σ (j + 1))) ∧
    ∃ j < e₂ - e₁, D.IsEdgeProgress (π (e₁ + j)) (π (e₁ + j + 1)) (σ j) (σ (j + 1))

theorem IsBranchProgSeg.toTraceSeg {Node : Type*} {D : InfDerivation Node} {π : ℕ → Node}
    {e₁ e₂ : ℕ} {τ₁ τ₂ : FOFormula} (h : IsBranchProgSeg D π e₁ e₂ τ₁ τ₂) :
    IsBranchTraceSeg D π e₁ e₂ τ₁ τ₂ := by
  rcases h with ⟨hlt, σ, h0, hend, htr, _⟩
  exact ⟨Nat.le_of_lt hlt, σ, h0, hend, htr⟩

theorem IsBranchTraceSeg.refl {Node : Type*} (D : InfDerivation Node) (π : ℕ → Node)
    (e : ℕ) (τ : FOFormula) : IsBranchTraceSeg D π e e τ τ :=
  ⟨le_rfl, fun _ ↦ τ, rfl, rfl, fun _ hj ↦ by omega⟩

theorem IsBranchTraceSeg.trans {Node : Type*} {D : InfDerivation Node} {π : ℕ → Node}
    {e₁ e₂ e₃ : ℕ} {τ₁ τ₂ τ₃ : FOFormula}
    (h₁₂ : IsBranchTraceSeg D π e₁ e₂ τ₁ τ₂) (h₂₃ : IsBranchTraceSeg D π e₂ e₃ τ₂ τ₃) :
    IsBranchTraceSeg D π e₁ e₃ τ₁ τ₃ := by
  rcases h₁₂ with ⟨hle₁₂, σ₁, hσ₁0, hσ₁end, htr₁⟩
  rcases h₂₃ with ⟨hle₂₃, σ₂, hσ₂0, hσ₂end, htr₂⟩
  refine ⟨hle₁₂.trans hle₂₃, fun j ↦ if j ≤ e₂ - e₁ then σ₁ j else σ₂ (j - (e₂ - e₁)),
    by simp [hσ₁0], ?_, fun j hj ↦ ?_⟩
  · dsimp only
    by_cases heq : e₃ - e₁ ≤ e₂ - e₁
    · have h23 : e₂ = e₃ := by omega
      subst h23; rw [ite_pos_eq heq, hσ₁end, ← hσ₂0]; simpa using hσ₂end
    · rw [ite_neg_eq heq, show e₃ - e₁ - (e₂ - e₁) = e₃ - e₂ by omega, hσ₂end]
  · by_cases hj1 : j + 1 ≤ e₂ - e₁
    · have hj0 : j ≤ e₂ - e₁ := by omega
      simp only [hj0, hj1, ↓reduceIte]
      exact htr₁ j (by omega)
    · by_cases hj0 : j ≤ e₂ - e₁
      · have hjeq : j = e₂ - e₁ := by omega
        subst hjeq
        have hn1 : ¬ (e₂ - e₁ + 1 ≤ e₂ - e₁) := by omega
        simp only [le_rfl, hn1, ↓reduceIte, hσ₁end,
          show e₂ - e₁ + 1 - (e₂ - e₁) = 1 by omega]
        have htr0 := htr₂ 0 (by omega)
        rw [hσ₂0, Nat.add_zero, show e₂ = e₁ + (e₂ - e₁) by omega] at htr0
        exact htr0
      · simp only [hj0, hj1, ↓reduceIte,
          show j + 1 - (e₂ - e₁) = (j - (e₂ - e₁)) + 1 by omega]
        have htr := htr₂ (j - (e₂ - e₁)) (by omega)
        rwa [show e₂ + (j - (e₂ - e₁)) = e₁ + j by omega] at htr

theorem branch_passive_seg {S : FOIDSequent} {AllowCut : FOFormula → Prop}
    {sched : ℕ → ScheduleElem S.defn AllowCut} {π : ℕ → SearchNode S AllowCut sched}
    (hbr : (searchTree S AllowCut sched).IsInfBranch π) {e r : ℕ} (her : e ≤ r) {τ : FOFormula}
    (hmem : τ ∈ branchLhs π e ∪ branchRhs π e) :
    IsBranchTraceSeg (searchTree S AllowCut sched) π e r τ τ := by
  refine ⟨her, fun _ ↦ τ, rfl, rfl, fun j hj ↦ ?_⟩
  have hmem' : τ ∈ branchLhs π (e + j) ∪ branchRhs π (e + j) := by
    rcases Finset.mem_union.mp hmem with hL | hR
    · exact Finset.mem_union_left _ (branchLhs_mono hbr (Nat.le_add_right e j) hL)
    · exact Finset.mem_union_right _ (branchRhs_mono hbr (Nat.le_add_right e j) hR)
  exact (branch_step_mono_and_passive hbr (e + j)).2.2 τ hmem'

theorem branch_active_trace_seg {S : FOIDSequent} {AllowCut : FOFormula → Prop}
    {sched : ℕ → ScheduleElem S.defn AllowCut} {π : ℕ → SearchNode S AllowCut sched}
    (hbr : (searchTree S AllowCut sched).IsInfBranch π) {e r : ℕ} (her : e ≤ r) {τ τ' : FOFormula}
    (hmem : τ ∈ branchLhs π e ∪ branchRhs π e)
    (htr : (searchTree S AllowCut sched).IsEdgeTrace (π r) (π (r + 1)) τ τ') :
    IsBranchTraceSeg (searchTree S AllowCut sched) π e (r + 1) τ τ' := by
  refine (branch_passive_seg hbr her hmem).trans ⟨Nat.le_succ r,
    fun j ↦ if j = 0 then τ else τ', rfl, by simp, fun j hj ↦ ?_⟩
  obtain rfl : j = 0 := by omega
  simpa using htr

theorem branch_active_prog_seg {S : FOIDSequent} {AllowCut : FOFormula → Prop}
    {sched : ℕ → ScheduleElem S.defn AllowCut} {π : ℕ → SearchNode S AllowCut sched}
    (hbr : (searchTree S AllowCut sched).IsInfBranch π) {e r : ℕ} (her : e ≤ r) {τ τ' : FOFormula}
    (hmem : τ ∈ branchLhs π e ∪ branchRhs π e)
    (hpr : (searchTree S AllowCut sched).IsEdgeProgress (π r) (π (r + 1)) τ τ') :
    IsBranchProgSeg (searchTree S AllowCut sched) π e (r + 1) τ τ' := by
  rcases branch_passive_seg hbr her hmem with ⟨_, σ₀, hσ₀0, hσ₀end, htr₀⟩
  refine ⟨by omega, fun j ↦ if j ≤ r - e then σ₀ j else τ', by simp [hσ₀0], ?_, fun j hj ↦ ?_,
    r - e, by omega, ?_⟩
  · dsimp only
    rw [ite_neg_eq (show ¬ (r + 1 - e ≤ r - e) by omega)]
  · by_cases hj1 : j + 1 ≤ r - e
    · have hj0 : j ≤ r - e := by omega
      simp only [hj0, hj1, ↓reduceIte]
      exact htr₀ j (by omega)
    · have hjeq : j = r - e := by omega
      subst hjeq
      have hn1 : ¬ (r - e + 1 ≤ r - e) := by omega
      simp only [le_rfl, hn1, ↓reduceIte, hσ₀end, show e + (r - e) = r by omega]
      exact hpr.isEdgeTrace
  · have hn1 : ¬ (r - e + 1 ≤ r - e) := by omega
    simp only [le_rfl, hn1, ↓reduceIte, hσ₀end, show e + (r - e) = r by omega]
    exact hpr

theorem infinitelyProgressingTrace_of_segs {Node : Type*} {D : InfDerivation Node}
    {π : ℕ → Node} (e : ℕ → ℕ) (τ : ℕ → FOFormula) (hlt : ∀ k, e k < e (k + 1))
    (hseg : ∀ k, IsBranchTraceSeg D π (e k) (e (k + 1)) (τ k) (τ (k + 1)))
    (hprog : ∀ K : ℕ, ∃ k ≥ K, IsBranchProgSeg D π (e k) (e (k + 1)) (τ k) (τ (k + 1))) :
    ∃ T : ℕ → FOFormula, D.IsInfinitelyProgressingTrace (fun m ↦ π (e 0 + m)) T := by
  classical
  have hmono : StrictMono e := strictMono_nat_of_lt_succ hlt
  have hge_add : ∀ k, e 0 + k ≤ e k := fun k ↦ by
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt ih (hlt k))
  have hex_seg : ∀ m : ℕ, ∃ k : ℕ, m < e (k + 1) - e 0 := fun m ↦
    ⟨m, by have := hge_add (m + 1); omega⟩
  let segIdx : ℕ → ℕ := fun m ↦ Nat.find (hex_seg m)
  have hsegIdx_lt : ∀ m, m < e (segIdx m + 1) - e 0 := fun m ↦ Nat.find_spec (hex_seg m)
  have hsegIdx_ge : ∀ m, e (segIdx m) - e 0 ≤ m := fun m ↦ by
    by_cases hk0 : segIdx m = 0
    · rw [hk0]; omega
    · have hmin := Nat.find_min (hex_seg m) (Nat.sub_lt (Nat.pos_of_ne_zero hk0) zero_lt_one)
      rwa [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk0), not_lt] at hmin
  have hsegIdx_unique : ∀ m k, e k - e 0 ≤ m → m < e (k + 1) - e 0 → segIdx m = k := by
    intro m k hlo hhi
    apply le_antisymm (Nat.find_min' (hex_seg m) hhi)
    by_contra hlt_k
    have hle : segIdx m + 1 ≤ k := Nat.succ_le_of_lt (lt_of_not_ge hlt_k)
    have h1 := hsegIdx_lt m
    have h2 : e (segIdx m + 1) ≤ e k := hmono.monotone hle
    have h0 : e 0 ≤ e (segIdx m + 1) := hmono.monotone (Nat.zero_le _)
    omega
  let σOf : ℕ → ℕ → FOFormula := fun k ↦
    @dite _ (IsBranchProgSeg D π (e k) (e (k + 1)) (τ k) (τ (k + 1))) (Classical.propDecidable _)
      (fun hp ↦ Classical.choose hp.2)
      (fun _ ↦ Classical.choose (hseg k).2)
  have hσ_props : ∀ k, σOf k 0 = τ k ∧ σOf k (e (k + 1) - e k) = τ (k + 1) ∧
      (∀ j < e (k + 1) - e k,
        D.IsEdgeTrace (π (e k + j)) (π (e k + j + 1)) (σOf k j) (σOf k (j + 1))) ∧
      (IsBranchProgSeg D π (e k) (e (k + 1)) (τ k) (τ (k + 1)) →
        ∃ j < e (k + 1) - e k,
          D.IsEdgeProgress (π (e k + j)) (π (e k + j + 1))
            (σOf k j) (σOf k (j + 1))) := by
    intro k
    by_cases hp : IsBranchProgSeg D π (e k) (e (k + 1)) (τ k) (τ (k + 1))
    · have hspec := Classical.choose_spec hp.2
      simp only [σOf, dite_pos_eq hp]
      exact ⟨hspec.1, hspec.2.1, hspec.2.2.1, fun _ ↦ hspec.2.2.2⟩
    · have hspec := Classical.choose_spec (hseg k).2
      simp only [σOf, dite_neg_eq hp]
      exact ⟨hspec.1, hspec.2.1, hspec.2.2, fun h ↦ False.elim (hp h)⟩
  let T : ℕ → FOFormula := fun m ↦ σOf (segIdx m) (m - (e (segIdx m) - e 0))
  refine ⟨T, fun m ↦ ?_, fun M ↦ ?_⟩
  · set k := segIdx m
    have hk_lo : e k - e 0 ≤ m := hsegIdx_ge m
    have hk_hi : m < e (k + 1) - e 0 := hsegIdx_lt m
    have he0k : e 0 ≤ e k := hmono.monotone (Nat.zero_le k)
    have htr_k := (hσ_props k).2.2.1 (m - (e k - e 0)) (by omega)
    have hidx_eq : e k + (m - (e k - e 0)) = e 0 + m := by omega
    rw [hidx_eq] at htr_k
    by_cases hm1 : m + 1 < e (k + 1) - e 0
    · have hnext : segIdx (m + 1) = k := hsegIdx_unique (m + 1) k (by omega) hm1
      change D.IsEdgeTrace _ _ (σOf k (m - (e k - e 0)))
        (σOf (segIdx (m + 1)) (m + 1 - (e (segIdx (m + 1)) - e 0)))
      rw [hnext, show m + 1 - (e k - e 0) = m - (e k - e 0) + 1 by omega]
      exact htr_k
    · have hmeq : m + 1 = e (k + 1) - e 0 := by omega
      have hle1 : e 0 ≤ e (k + 1) := hmono.monotone (Nat.zero_le (k + 1))
      have hlt1 : e (k + 1) < e (k + 2) := hlt (k + 1)
      have hk1_hi : m + 1 < e (k + 2) - e 0 := by
        rw [hmeq]; exact Nat.sub_lt_sub_right hle1 hlt1
      have hnext : segIdx (m + 1) = k + 1 := hsegIdx_unique (m + 1) (k + 1) (by omega) hk1_hi
      change D.IsEdgeTrace _ _ (σOf k (m - (e k - e 0)))
        (σOf (segIdx (m + 1)) (m + 1 - (e (segIdx (m + 1)) - e 0)))
      rw [hnext, show m + 1 - (e (k + 1) - e 0) = 0 by omega, (hσ_props (k + 1)).1,
        ← (hσ_props k).2.1, show e (k + 1) - e k = m - (e k - e 0) + 1 by omega]
      exact htr_k
  · obtain ⟨k, hkM, hpk⟩ := hprog M
    obtain ⟨j, hj_lt, hpr_j⟩ := (hσ_props k).2.2.2 hpk
    let m := (e k - e 0) + j
    have he0k : e 0 ≤ e k := hmono.monotone (Nat.zero_le k)
    have hm_ge : M ≤ m := by have := hge_add k; omega
    have hlt_k : e k < e (k + 1) := hlt k
    have hm_hi : m < e (k + 1) - e 0 := by omega
    have hm_seg : segIdx m = k := hsegIdx_unique m k (by omega) hm_hi
    refine ⟨m, hm_ge, ?_⟩
    change D.IsEdgeProgress (π (e 0 + m)) (π (e 0 + m + 1))
      (σOf (segIdx m) (m - (e (segIdx m) - e 0)))
      (σOf (segIdx (m + 1)) (m + 1 - (e (segIdx (m + 1)) - e 0)))
    rw [hm_seg, show m - (e k - e 0) = j by omega, show e 0 + m = e k + j by omega]
    by_cases hm1 : m + 1 < e (k + 1) - e 0
    · have hnext : segIdx (m + 1) = k := hsegIdx_unique (m + 1) k (by omega) hm1
      rw [hnext, show m + 1 - (e k - e 0) = j + 1 by omega]
      exact hpr_j
    · have hmeq : m + 1 = e (k + 1) - e 0 := by omega
      have hle1 : e 0 ≤ e (k + 1) := hmono.monotone (Nat.zero_le (k + 1))
      have hlt1 : e (k + 1) < e (k + 2) := hlt (k + 1)
      have hk1_hi : m + 1 < e (k + 2) - e 0 := by
        rw [hmeq]; exact Nat.sub_lt_sub_right hle1 hlt1
      have hnext : segIdx (m + 1) = k + 1 := hsegIdx_unique (m + 1) (k + 1) (by omega) hk1_hi
      rw [hnext, show m + 1 - (e (k + 1) - e 0) = 0 by omega, (hσ_props (k + 1)).1,
        ← (hσ_props k).2.1, show e (k + 1) - e k = j + 1 by omega]
      exact hpr_j

section LimitAndCountermodel

variable {S : FOIDSequent}

/-- Limit-sequent partition (`prop:limit-sequent-partition`, `app-completeness.tex` line 167):
along any infinite branch `π` of the unrestricted-cut search tree $\mathcal{D}_\omega$ under a
fair schedule, every $\mathrm{FO}$-formula belongs to $\Gamma_\omega$ or $\Delta_\omega$, but not
both. -/
theorem prop_limit_sequent_partition {sched : ℕ → ScheduleElem S.defn (fun _ ↦ True)}
    {π : ℕ → SearchNode S (fun _ ↦ True) sched} (hfair : IsFairSchedule sched)
    (hbr : (searchTree S (fun _ ↦ True) sched).IsInfBranch π) (φ : FOFormula) :
    (φ ∈ limitLhs π ∧ φ ∉ limitRhs π) ∨ (φ ∈ limitRhs π ∧ φ ∉ limitLhs π) :=
  (limit_cut_or hfair hbr trivial).imp
    (fun hL ↦ ⟨hL, Set.disjoint_left.mp (limit_disjoint hbr) hL⟩)
    (fun hR ↦ ⟨hR, Set.disjoint_right.mp (limit_disjoint hbr) hR⟩)

private theorem mem_limitLhs_iff_not_mem_limitRhs {sched : ℕ → ScheduleElem S.defn (fun _ ↦ True)}
    {π : ℕ → SearchNode S (fun _ ↦ True) sched} (hfair : IsFairSchedule sched)
    (hbr : (searchTree S (fun _ ↦ True) sched).IsInfBranch π) (φ : FOFormula) :
    φ ∈ limitLhs π ↔ φ ∉ limitRhs π :=
  ⟨fun hL ↦ Set.disjoint_left.mp (limit_disjoint hbr) hL,
   fun hnR ↦ (prop_limit_sequent_partition hfair hbr φ).elim And.left fun h ↦ absurd h.1 hnR⟩

/-- Term equivalence relation $t \sim s \iff (t = s) \in \Gamma_\omega$ (`def:eqrel`,
`app-completeness.tex` line 184). -/
def termEqRel {AllowCut : FOFormula → Prop} {sched : ℕ → ScheduleElem S.defn AllowCut}
    (π : ℕ → SearchNode S AllowCut sched) (t s : FOTerm) : Prop :=
  FOFormula.eq t s ∈ limitLhs π

@[simp]
theorem termEqRel_iff {AllowCut : FOFormula → Prop} {sched : ℕ → ScheduleElem S.defn AllowCut}
    (π : ℕ → SearchNode S AllowCut sched) (t s : FOTerm) :
    termEqRel π t s ↔ FOFormula.eq t s ∈ limitLhs π :=
  Iff.rfl

private theorem simulSubst_substPairMap_of_not_mem {u : FOTerm} {x y : ObjSym}
    (hx : x ∉ u.freeObjs) (hy : y ∉ u.freeObjs) (t s : FOTerm) :
    u.simulSubst (substPairMap x t y s) = u := by
  refine (FOTerm.simulSubst_congr_freeObjs fun z hz ↦ ?_).trans u.simulSubst_var
  have hzx : z ≠ x := fun h ↦ hx (h ▸ hz)
  have hzy : z ≠ y := fun h ↦ hy (h ▸ hz)
  simp [substPairMap, hzx, hzy]

private theorem termEqRel_refl {sched : ℕ → ScheduleElem S.defn (fun _ ↦ True)}
    {π : ℕ → SearchNode S (fun _ ↦ True) sched} (hfair : IsFairSchedule sched)
    (hbr : (searchTree S (fun _ ↦ True) sched).IsInfBranch π) (t : FOTerm) :
    termEqRel π t t :=
  (mem_limitLhs_iff_not_mem_limitRhs hfair hbr (.eq t t)).mpr (eq_self_not_mem_limitRhs hbr t)

private theorem termEqRel_symm {sched : ℕ → ScheduleElem S.defn (fun _ ↦ True)}
    {π : ℕ → SearchNode S (fun _ ↦ True) sched} (hfair : IsFairSchedule sched)
    (hbr : (searchTree S (fun _ ↦ True) sched).IsInfBranch π) {t s : FOTerm}
    (h : termEqRel π t s) : termEqRel π s t := by
  let x : ObjSym := t.freeObjs.sup id + 1
  let y : ObjSym := t.freeObjs.sup id + 2
  have hxy : x ≠ y := Nat.ne_of_lt (Nat.lt_succ_self _)
  have hx : x ∉ t.freeObjs := fresh_sup_add_not_mem t.freeObjs le_rfl
  have hy : y ∉ t.freeObjs := fresh_sup_add_not_mem t.freeObjs (Nat.le_succ 1)
  let φ : FOFormula := .eq (.var x) t
  have hts : φ.substPair x t y s = .eq t t := by
    simp [φ, FOFormula.substPair_def, simulSubst_substPairMap_of_not_mem hx hy]
  have hst : φ.substPair x s y t = .eq s t := by
    simp [φ, FOFormula.substPair_def, simulSubst_substPairMap_of_not_mem hx hy]
  rw [termEqRel_iff, ← hst]
  exact limitLhs_eqL_of_isQuantifierFree hfair hbr hxy (by simp [φ]) h
    (hts ▸ termEqRel_refl hfair hbr t)

private theorem termEqRel_trans {sched : ℕ → ScheduleElem S.defn (fun _ ↦ True)}
    {π : ℕ → SearchNode S (fun _ ↦ True) sched} (hfair : IsFairSchedule sched)
    (hbr : (searchTree S (fun _ ↦ True) sched).IsInfBranch π) {t s u : FOTerm}
    (hts : termEqRel π t s) (hsu : termEqRel π s u) : termEqRel π t u := by
  have hst : FOFormula.eq s t ∈ limitLhs π := termEqRel_symm hfair hbr hts
  let x : ObjSym := u.freeObjs.sup id + 1
  let y : ObjSym := u.freeObjs.sup id + 2
  have hxy : x ≠ y := Nat.ne_of_lt (Nat.lt_succ_self _)
  have hx : x ∉ u.freeObjs := fresh_sup_add_not_mem u.freeObjs le_rfl
  have hy : y ∉ u.freeObjs := fresh_sup_add_not_mem u.freeObjs (Nat.le_succ 1)
  let φ : FOFormula := .eq (.var x) u
  have h1 : φ.substPair x s y t = .eq s u := by
    simp [φ, FOFormula.substPair_def, simulSubst_substPairMap_of_not_mem hx hy]
  have h2 : φ.substPair x t y s = .eq t u := by
    simp [φ, FOFormula.substPair_def, simulSubst_substPairMap_of_not_mem hx hy]
  rw [termEqRel_iff, ← h2]
  exact limitLhs_eqL_of_isQuantifierFree hfair hbr hxy (by simp [φ]) hst (h1 ▸ hsu)

private def tupleInterp {k : ℕ} (ts ss : Fin k → FOTerm) (m : ℕ) (i : Fin k) : FOTerm :=
  if i.1 < m then ss i else ts i

private theorem tupleInterp_zero {k : ℕ} (ts ss : Fin k → FOTerm) :
    tupleInterp ts ss 0 = ts := by
  funext i; simp [tupleInterp]

private theorem tupleInterp_full {k : ℕ} (ts ss : Fin k → FOTerm) :
    tupleInterp ts ss k = ss := by
  funext i; simp [tupleInterp, i.2]

private def tupleTemplateArgs {k : ℕ} (ts ss : Fin k → FOTerm) (m : ℕ) (x : ObjSym) (i : Fin k) :
    FOTerm :=
  if i.1 = m then .var x else tupleInterp ts ss m i

private theorem tupleTemplateArgs_subst {k : ℕ} (ts ss : Fin k → FOTerm) {m : ℕ} (hm : m < k)
    {x y : ObjSym}
    (hx : ∀ i, x ∉ (ts i).freeObjs ∧ x ∉ (ss i).freeObjs)
    (hy : ∀ i, y ∉ (ts i).freeObjs ∧ y ∉ (ss i).freeObjs) :
    (fun i ↦ (tupleTemplateArgs ts ss m x i).simulSubst
        (substPairMap x (ts ⟨m, hm⟩) y (ss ⟨m, hm⟩))) = tupleInterp ts ss m ∧
    (fun i ↦ (tupleTemplateArgs ts ss m x i).simulSubst
        (substPairMap x (ss ⟨m, hm⟩) y (ts ⟨m, hm⟩))) = tupleInterp ts ss (m + 1) := by
  have hkeep : ∀ (i : Fin k) (u v : FOTerm),
      (tupleInterp ts ss m i).simulSubst (substPairMap x u y v) = tupleInterp ts ss m i := by
    intro i u v
    dsimp only [tupleInterp]
    split_ifs
    · exact simulSubst_substPairMap_of_not_mem (hx i).2 (hy i).2 u v
    · exact simulSubst_substPairMap_of_not_mem (hx i).1 (hy i).1 u v
  refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩
  · dsimp only [tupleTemplateArgs]
    by_cases him : i.1 = m
    · have hieq : i = ⟨m, hm⟩ := Fin.ext him
      subst hieq; simp [tupleInterp]
    · simp [him, hkeep]
  · dsimp only [tupleTemplateArgs]
    by_cases him : i.1 = m
    · have hieq : i = ⟨m, hm⟩ := Fin.ext him
      subst hieq; simp [tupleInterp]
    · have hlt_iff : i.1 < m ↔ i.1 < m + 1 := by omega
      rw [ite_neg_eq him, hkeep]; dsimp only [tupleInterp]
      exact ite_congr (propext hlt_iff) (fun _ ↦ rfl) (fun _ ↦ rfl)

private theorem fresh_pair_for_tuples {k : ℕ} (ts ss : Fin k → FOTerm) :
    ∃ x y : ObjSym, x ≠ y ∧
      (∀ i, x ∉ (ts i).freeObjs ∧ x ∉ (ss i).freeObjs) ∧
      (∀ i, y ∉ (ts i).freeObjs ∧ y ∉ (ss i).freeObjs) := by
  let B : Finset ObjSym := Finset.univ.biUnion fun i : Fin k ↦ (ts i).freeObjs ∪ (ss i).freeObjs
  refine ⟨B.sup id + 1, B.sup id + 2, Nat.ne_of_lt (Nat.lt_succ_self _), fun i ↦ ?_, fun i ↦ ?_⟩
  · have hnot := fresh_sup_add_not_mem B le_rfl
    exact ⟨fun h ↦ hnot (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_union_left _ h⟩),
      fun h ↦ hnot (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_union_right _ h⟩)⟩
  · have hnot := fresh_sup_add_not_mem B (Nat.le_succ 1)
    exact ⟨fun h ↦ hnot (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_union_left _ h⟩),
      fun h ↦ hnot (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_union_right _ h⟩)⟩

private theorem termEqRel_cong {sched : ℕ → ScheduleElem S.defn (fun _ ↦ True)}
    {π : ℕ → SearchNode S (fun _ ↦ True) sched} (hfair : IsFairSchedule sched)
    (hbr : (searchTree S (fun _ ↦ True) sched).IsInfBranch π) (f : FuncSym)
    {ts ss : Fin f.arity → FOTerm} (hargs : ∀ i, termEqRel π (ts i) (ss i)) :
    termEqRel π (.app f ts) (.app f ss) := by
  by_cases hf : f.arity = 0
  · rw [FOTerm.eq_var_of_arity_eq_zero hf ts, FOTerm.eq_var_of_arity_eq_zero hf ss]
    exact termEqRel_refl hfair hbr _
  · suffices ∀ m ≤ f.arity, termEqRel π (.app f ts) (.app f (tupleInterp ts ss m)) by
      simpa only [tupleInterp_full] using this f.arity le_rfl
    obtain ⟨ux, uy, huxy, hux_tup, huy_tup⟩ := fresh_pair_for_tuples ts ss
    have hkeep_app : ∀ u v : FOTerm,
        (fun i ↦ (ts i).simulSubst (substPairMap ux u uy v)) = ts := fun u v ↦ funext fun i ↦
      simulSubst_substPairMap_of_not_mem (hux_tup i).1 (huy_tup i).1 u v
    intro m hm
    induction m with
    | zero =>
      rw [tupleInterp_zero]
      exact termEqRel_refl hfair hbr _
    | succ m ih =>
      have hm_lt : m < f.arity := Nat.lt_of_succ_le hm
      have hprev := ih (Nat.le_of_lt hm_lt)
      obtain ⟨hsub1, hsub2⟩ := tupleTemplateArgs_subst ts ss hm_lt hux_tup huy_tup
      let φ : FOFormula := .eq (.app f ts) (.app f (tupleTemplateArgs ts ss m ux))
      have hφ1 : φ.substPair ux (ts ⟨m, hm_lt⟩) uy (ss ⟨m, hm_lt⟩) =
          .eq (.app f ts) (.app f (tupleInterp ts ss m)) := by
        simp [φ, FOFormula.substPair_def, FOTerm.simulSubst_app_of_arity_ne_zero hf,
          hkeep_app, hsub1]
      have hφ2 : φ.substPair ux (ss ⟨m, hm_lt⟩) uy (ts ⟨m, hm_lt⟩) =
          .eq (.app f ts) (.app f (tupleInterp ts ss (m + 1))) := by
        simp [φ, FOFormula.substPair_def, FOTerm.simulSubst_app_of_arity_ne_zero hf,
          hkeep_app, hsub2]
      rw [termEqRel_iff, ← hφ2]
      exact limitLhs_eqL_of_isQuantifierFree hfair hbr huxy (by simp [φ]) (hargs ⟨m, hm_lt⟩)
        (hφ1 ▸ hprev)

private theorem limitLhs_atom_of_termEqRel {sched : ℕ → ScheduleElem S.defn (fun _ ↦ True)}
    {π : ℕ → SearchNode S (fun _ ↦ True) sched} (hfair : IsFairSchedule sched)
    (hbr : (searchTree S (fun _ ↦ True) sched).IsInfBranch π) {P : PredSym}
    {ts ss : Fin P.arity → FOTerm} (hargs : ∀ i, termEqRel π (ts i) (ss i))
    (hmem : .atom P ts ∈ limitLhs π) : .atom P ss ∈ limitLhs π := by
  suffices ∀ m ≤ P.arity, .atom P (tupleInterp ts ss m) ∈ limitLhs π by
    simpa only [tupleInterp_full] using this P.arity le_rfl
  obtain ⟨ux, uy, huxy, hux_tup, huy_tup⟩ := fresh_pair_for_tuples ts ss
  intro m hm
  induction m with
  | zero => rwa [tupleInterp_zero]
  | succ m ih =>
    have hm_lt : m < P.arity := Nat.lt_of_succ_le hm
    obtain ⟨hsub1, hsub2⟩ := tupleTemplateArgs_subst ts ss hm_lt hux_tup huy_tup
    let φ : FOFormula := .atom P (tupleTemplateArgs ts ss m ux)
    have hφ1 : φ.substPair ux (ts ⟨m, hm_lt⟩) uy (ss ⟨m, hm_lt⟩) =
        .atom P (tupleInterp ts ss m) := by simp [φ, FOFormula.substPair_def, hsub1]
    have hφ2 : φ.substPair ux (ss ⟨m, hm_lt⟩) uy (ts ⟨m, hm_lt⟩) =
        .atom P (tupleInterp ts ss (m + 1)) := by simp [φ, FOFormula.substPair_def, hsub2]
    rw [← hφ2]
    exact limitLhs_eqL_of_isQuantifierFree hfair hbr huxy (by simp [φ]) (hargs ⟨m, hm_lt⟩)
      (hφ1 ▸ ih (Nat.le_of_lt hm_lt))

theorem branchRhs_atom_tuple_eqL_seg {sched : ℕ → ScheduleElem S.defn (fun _ ↦ True)}
    {π : ℕ → SearchNode S (fun _ ↦ True) sched} (hfair : IsFairSchedule sched)
    (hbr : (searchTree S (fun _ ↦ True) sched).IsInfBranch π) {P : PredSym}
    {ts ss : Fin P.arity → FOTerm} (hargs : ∀ i, termEqRel π (ts i) (ss i)) {e : ℕ}
    (hmem : .atom P ts ∈ branchRhs π e) :
    ∃ e' ≥ e, .atom P ss ∈ branchRhs π e' ∧
      IsBranchTraceSeg (searchTree S (fun _ ↦ True) sched) π e e' (.atom P ts) (.atom P ss) := by
  suffices ∀ m ≤ P.arity, ∃ e' ≥ e, .atom P (tupleInterp ts ss m) ∈ branchRhs π e' ∧
      IsBranchTraceSeg (searchTree S (fun _ ↦ True) sched) π e e'
        (.atom P ts) (.atom P (tupleInterp ts ss m)) by
    simpa only [tupleInterp_full] using this P.arity le_rfl
  obtain ⟨ux, uy, huxy, hux_tup, huy_tup⟩ := fresh_pair_for_tuples ts ss
  intro m hm
  induction m with
  | zero =>
    rw [tupleInterp_zero]
    exact ⟨e, le_rfl, hmem, IsBranchTraceSeg.refl _ π e _⟩
  | succ m ih =>
    have hm_lt : m < P.arity := Nat.lt_of_succ_le hm
    obtain ⟨e₁, he₁, hmem₁, hseg₁⟩ := ih (Nat.le_of_lt hm_lt)
    obtain ⟨i_eq, hi_eq⟩ := (mem_limitLhs_iff π _).mp (hargs ⟨m, hm_lt⟩)
    obtain ⟨hsub1, hsub2⟩ := tupleTemplateArgs_subst ts ss hm_lt hux_tup huy_tup
    let φ : FOFormula := .atom P (tupleTemplateArgs ts ss m ux)
    have hφ1 : φ.substPair ux (ts ⟨m, hm_lt⟩) uy (ss ⟨m, hm_lt⟩) =
        .atom P (tupleInterp ts ss m) := by simp [φ, FOFormula.substPair_def, hsub1]
    have hφ2 : φ.substPair ux (ss ⟨m, hm_lt⟩) uy (ts ⟨m, hm_lt⟩) =
        .atom P (tupleInterp ts ss (m + 1)) := by simp [φ, FOFormula.substPair_def, hsub2]
    obtain ⟨r, hr, hsched⟩ := (isFairSchedule_iff sched).mp hfair
      (.eqLStep (ts ⟨m, hm_lt⟩) (ss ⟨m, hm_lt⟩) ux uy huxy ∅ {φ}) (max e₁ i_eq)
    have he₁r : e₁ ≤ r := (le_max_left e₁ i_eq).trans hr
    have hi_eq_r : i_eq ≤ r := (le_max_right e₁ i_eq).trans hr
    obtain ⟨hmem₂, htr₂⟩ := branch_step_eqL_rhs hbr hsched
      (branchLhs_mono hbr hi_eq_r hi_eq) (Finset.mem_singleton_self φ) (by simp [φ])
      (hφ1 ▸ branchRhs_mono hbr he₁r hmem₁)
    rw [hφ1, hφ2] at htr₂
    rw [hφ2] at hmem₂
    exact ⟨r + 1, by omega, hmem₂,
      hseg₁.trans (branch_active_trace_seg hbr he₁r (Finset.mem_union_right _ hmem₁) htr₂)⟩

/-- Proposition D.6 (`app-completeness.tex` line 210): `termEqRel π` is
reflexive, symmetric, transitive, and a congruence with respect to all function symbols. -/
theorem prop_equiv_relation {sched : ℕ → ScheduleElem S.defn (fun _ ↦ True)}
    {π : ℕ → SearchNode S (fun _ ↦ True) sched} (hfair : IsFairSchedule sched)
    (hbr : (searchTree S (fun _ ↦ True) sched).IsInfBranch π) :
    (∀ t : FOTerm, termEqRel π t t) ∧
    (∀ {t s : FOTerm}, termEqRel π t s → termEqRel π s t) ∧
    (∀ {t s u : FOTerm}, termEqRel π t s → termEqRel π s u → termEqRel π t u) ∧
    (∀ (f : FuncSym) {ts ss : Fin f.arity → FOTerm},
      (∀ i, termEqRel π (ts i) (ss i)) → termEqRel π (.app f ts) (.app f ss)) :=
  ⟨termEqRel_refl hfair hbr, fun h ↦ termEqRel_symm hfair hbr h,
   fun h₁ h₂ ↦ termEqRel_trans hfair hbr h₁ h₂, fun f _ _ hargs ↦ termEqRel_cong hfair hbr f hargs⟩

/-- Setoid on `FOTerm` induced by `termEqRel π` (`app-completeness.tex` line 241). -/
def termSetoid {sched : ℕ → ScheduleElem S.defn (fun _ ↦ True)}
    {π : ℕ → SearchNode S (fun _ ↦ True) sched} (hfair : IsFairSchedule sched)
    (hbr : (searchTree S (fun _ ↦ True) sched).IsInfBranch π) : Setoid FOTerm where
  r := termEqRel π
  iseqv := ⟨termEqRel_refl hfair hbr, termEqRel_symm hfair hbr, termEqRel_trans hfair hbr⟩

/-- Quotient equality on `FOTerm` modulo `termSetoid` reduces to `termEqRel`. -/
theorem quotient_mk_eq_iff_termEqRel {sched : ℕ → ScheduleElem S.defn (fun _ ↦ True)}
    {π : ℕ → SearchNode S (fun _ ↦ True) sched} (hfair : IsFairSchedule sched)
    (hbr : (searchTree S (fun _ ↦ True) sched).IsInfBranch π) (t s : FOTerm) :
    Quotient.mk (termSetoid hfair hbr) t = Quotient.mk (termSetoid hfair hbr) s ↔
      termEqRel π t s :=
  Quotient.eq

/-- Quotient domain $\mathrm{dom}(\mathcal{I}_\omega) = \{[t] \mid t \in \mathrm{Terms}\}$ of the
countermodel (Definition D.7, `app-completeness.tex` line 248). -/
abbrev CountermodelDom {sched : ℕ → ScheduleElem S.defn (fun _ ↦ True)}
    {π : ℕ → SearchNode S (fun _ ↦ True) sched} (hfair : IsFairSchedule sched)
    (hbr : (searchTree S (fun _ ↦ True) sched).IsInfBranch π) : Type :=
  Quotient (termSetoid hfair hbr)

/-! ### Section 2: Quotient Countermodel, First-Order Satisfaction, and Term Interchange -/

/-- Definition D.7 (`app-completeness.tex` line 247): the two-valued quotient
structure $\mathcal{I}_\omega$ constructed from the limit sequent $(\Gamma_\omega, \Delta_\omega)$
along `π`. -/
noncomputable def countermodel {sched : ℕ → ScheduleElem S.defn (fun _ ↦ True)}
    {π : ℕ → SearchNode S (fun _ ↦ True) sched} (hfair : IsFairSchedule sched)
    (hbr : (searchTree S (fun _ ↦ True) sched).IsInfBranch π) :
    TwoValStruct (CountermodelDom hfair hbr) where
  voc := Set.univ
  interpFunc f q := Quotient.mk (termSetoid hfair hbr) (.app f fun i ↦ Quotient.out (q i))
  interpPred P q :=
    @decide (∃ ts : Fin P.arity → FOTerm,
      (∀ i, Quotient.mk (termSetoid hfair hbr) (ts i) = q i) ∧ .atom P ts ∈ limitLhs π)
      (Classical.propDecidable _)

@[simp]
theorem countermodel_interpFunc_mk {sched : ℕ → ScheduleElem S.defn (fun _ ↦ True)}
    {π : ℕ → SearchNode S (fun _ ↦ True) sched} (hfair : IsFairSchedule sched)
    (hbr : (searchTree S (fun _ ↦ True) sched).IsInfBranch π) (f : FuncSym)
    (ts : Fin f.arity → FOTerm) :
    (countermodel hfair hbr).interpFunc f (fun i ↦ Quotient.mk (termSetoid hfair hbr) (ts i)) =
      Quotient.mk (termSetoid hfair hbr) (.app f ts) := by
  dsimp only [countermodel]
  refine Quotient.sound (termEqRel_cong hfair hbr f fun i ↦ ?_)
  exact @Quotient.exact _ (termSetoid hfair hbr) _ _ (Quotient.out_eq _)

@[simp]
theorem countermodel_interpPred_mk {sched : ℕ → ScheduleElem S.defn (fun _ ↦ True)}
    {π : ℕ → SearchNode S (fun _ ↦ True) sched} (hfair : IsFairSchedule sched)
    (hbr : (searchTree S (fun _ ↦ True) sched).IsInfBranch π) (P : PredSym)
    (ts : Fin P.arity → FOTerm) :
    (countermodel hfair hbr).interpPred P
        (fun i ↦ Quotient.mk (termSetoid hfair hbr) (ts i)) = true ↔
      .atom P ts ∈ limitLhs π := by
  dsimp only [countermodel]
  rw [@decide_eq_true_iff _ (Classical.propDecidable _)]
  refine ⟨fun ⟨ss, hss, hmem⟩ ↦ limitLhs_atom_of_termEqRel hfair hbr
    (fun i ↦ @Quotient.exact _ (termSetoid hfair hbr) _ _ (hss i)) hmem,
    fun hmem ↦ ⟨ts, fun _ ↦ rfl, hmem⟩⟩

/-- Proposition D.8 (`app-completeness.tex` line 261): in the quotient structure
$\mathcal{I}_\omega$, every $\mathrm{FO}$-term $t$ evaluates to its equivalence class $[t]$. -/
theorem prop_eval_term_eq_quot {sched : ℕ → ScheduleElem S.defn (fun _ ↦ True)}
    {π : ℕ → SearchNode S (fun _ ↦ True) sched} (hfair : IsFairSchedule sched)
    (hbr : (searchTree S (fun _ ↦ True) sched).IsInfBranch π) (t : FOTerm) :
    t.eval (countermodel hfair hbr).interpFunc = Quotient.mk (termSetoid hfair hbr) t := by
  induction t with
  | app f args ih =>
    change (countermodel hfair hbr).interpFunc f
        (fun i ↦ (args i).eval (countermodel hfair hbr).interpFunc) = _
    simp only [ih, countermodel_interpFunc_mk]

/-- Evaluating an object symbol `x` in `countermodel hfair hbr` returns `[var x]`. -/
theorem countermodel_var_eq_quot {sched : ℕ → ScheduleElem S.defn (fun _ ↦ True)}
    {π : ℕ → SearchNode S (fun _ ↦ True) sched} (hfair : IsFairSchedule sched)
    (hbr : (searchTree S (fun _ ↦ True) sched).IsInfBranch π) (x : ObjSym) :
    ((DomTerm.var x : DomTerm (CountermodelDom hfair hbr)).eval
        (countermodel hfair hbr).interpFunc) =
      Quotient.mk (termSetoid hfair hbr) (.var x) := by
  have h1 := prop_eval_term_eq_quot hfair hbr (.var x)
  rw [FOTerm.eval_var] at h1
  refine (congrArg ((countermodel hfair hbr).interpFunc (FuncSym.ofObj x))
    (Subsingleton.elim _ Fin.elim0)).trans h1

private theorem modelsFO_eq_iff {D : Type*} {I : TwoValStruct D} {t s : FOTerm} :
    I.ModelsFO (.eq t s) ↔ t.eval I.interpFunc = s.eval I.interpFunc := by
  rw [TwoValStruct.modelsFO_iff]
  change (@ite _ (t.eval I.interpFunc = s.eval I.interpFunc) (Classical.propDecidable _)
    ThreeVal.t ThreeVal.f) = .t ↔ _
  by_cases h : t.eval I.interpFunc = s.eval I.interpFunc <;> simp [h]

private theorem modelsFO_atom_iff {D : Type*} {I : TwoValStruct D} {P : PredSym}
    {args : Fin P.arity → FOTerm} :
    I.ModelsFO (.atom P args) ↔
      I.interpPred P (fun i ↦ (args i).eval I.interpFunc) = true := by
  rw [TwoValStruct.modelsFO_iff, FOFormula.eval_atom, TwoValStruct.toThreeValStruct_interpPred,
    TwoValStruct.toThreeValStruct_interpFunc]
  cases I.interpPred P fun i ↦ (args i).eval I.interpFunc <;> simp

private theorem modelsFO_neg_iff {D : Type*} {I : TwoValStruct D} {φ : FOFormula} :
    I.ModelsFO (.neg φ) ↔ ¬ I.ModelsFO φ := by
  have hφ := FOFormula.isTwoValued_eval_of_allPreds I.toThreeValStruct φ
    fun _ _ _ ↦ Bool.isTwoValued_toThreeVal _
  rw [TwoValStruct.modelsFO_iff, TwoValStruct.modelsFO_iff, FOFormula.eval_neg]
  cases hv : φ.eval I.toThreeValStruct
  · decide
  · exact False.elim (hφ hv)
  · decide

private theorem modelsFO_conj_iff {D : Type*} {I : TwoValStruct D} {φ ψ : FOFormula} :
    I.ModelsFO (.conj φ ψ) ↔ I.ModelsFO φ ∧ I.ModelsFO ψ := by
  rw [TwoValStruct.modelsFO_iff, TwoValStruct.modelsFO_iff, TwoValStruct.modelsFO_iff,
    FOFormula.eval_conj]
  cases φ.eval I.toThreeValStruct <;> cases ψ.eval I.toThreeValStruct <;> decide

private theorem modelsFO_disj_iff {D : Type*} {I : TwoValStruct D} {φ ψ : FOFormula} :
    I.ModelsFO (.disj φ ψ) ↔ I.ModelsFO φ ∨ I.ModelsFO ψ := by
  have hφ := FOFormula.isTwoValued_eval_of_allPreds I.toThreeValStruct φ
    fun _ _ _ ↦ Bool.isTwoValued_toThreeVal _
  have hψ := FOFormula.isTwoValued_eval_of_allPreds I.toThreeValStruct ψ
    fun _ _ _ ↦ Bool.isTwoValued_toThreeVal _
  rw [TwoValStruct.modelsFO_iff, TwoValStruct.modelsFO_iff, TwoValStruct.modelsFO_iff,
    FOFormula.eval_disj]
  cases hv₁ : φ.eval I.toThreeValStruct <;> cases hv₂ : ψ.eval I.toThreeValStruct
  all_goals first | exact False.elim (hφ hv₁) | exact False.elim (hψ hv₂) | decide

private theorem modelsFO_imp_iff {D : Type*} {I : TwoValStruct D} {φ ψ : FOFormula} :
    I.ModelsFO (.imp φ ψ) ↔ (I.ModelsFO φ → I.ModelsFO ψ) := by
  have hφ := FOFormula.isTwoValued_eval_of_allPreds I.toThreeValStruct φ
    fun _ _ _ ↦ Bool.isTwoValued_toThreeVal _
  have hψ := FOFormula.isTwoValued_eval_of_allPreds I.toThreeValStruct ψ
    fun _ _ _ ↦ Bool.isTwoValued_toThreeVal _
  rw [TwoValStruct.modelsFO_iff, TwoValStruct.modelsFO_iff, TwoValStruct.modelsFO_iff,
    FOFormula.eval_imp]
  cases hv₁ : φ.eval I.toThreeValStruct <;> cases hv₂ : ψ.eval I.toThreeValStruct
  all_goals first | exact False.elim (hφ hv₁) | exact False.elim (hψ hv₂) | decide

private theorem modelsFO_all_iff {D : Type*} {I : TwoValStruct D} {x : ObjSym} {φ : FOFormula} :
    I.ModelsFO (.all x φ) ↔ ∀ a : D, (I.updateObj x a).ModelsFO φ := by
  rw [TwoValStruct.modelsFO_iff]
  change ThreeVal.infT { v | ∃ a : D, v = φ.eval (I.toThreeValStruct.updateObj x a) } = .t ↔ _
  rw [ThreeVal.infT_eq_t_iff]
  constructor
  · rintro ⟨hnf, hnu⟩ a
    rw [TwoValStruct.modelsFO_iff, TwoValStruct.toThreeValStruct_updateObj]
    cases hv : φ.eval (I.toThreeValStruct.updateObj x a)
    · exact False.elim (hnf ⟨a, hv.symm⟩)
    · exact False.elim (hnu ⟨a, hv.symm⟩)
    · rfl
  · intro h
    refine ⟨?_, ?_⟩ <;> rintro ⟨a, ha⟩ <;>
      (have ht := h a
       rw [TwoValStruct.modelsFO_iff, TwoValStruct.toThreeValStruct_updateObj] at ht
       rw [ht] at ha; cases ha)

private theorem modelsFO_ex_iff {D : Type*} {I : TwoValStruct D} {x : ObjSym} {φ : FOFormula} :
    I.ModelsFO (.ex x φ) ↔ ∃ a : D, (I.updateObj x a).ModelsFO φ := by
  rw [TwoValStruct.modelsFO_iff]
  change ThreeVal.supT { v | ∃ a : D, v = φ.eval (I.toThreeValStruct.updateObj x a) } = .t ↔ _
  rw [ThreeVal.supT_eq_t_iff]
  exact exists_congr fun a ↦ by
    rw [TwoValStruct.modelsFO_iff, TwoValStruct.toThreeValStruct_updateObj, eq_comm]

private theorem modelsFO_subst_iff {D : Type*} {I : TwoValStruct D} {φ : FOFormula} {x : ObjSym}
    {t : FOTerm} :
    I.ModelsFO (φ.subst x t) ↔ (I.updateObj x (t.eval I.interpFunc)).ModelsFO φ := by
  rw [TwoValStruct.modelsFO_iff, FOFormula.eval_subst, TwoValStruct.modelsFO_iff,
    TwoValStruct.toThreeValStruct_updateObj, TwoValStruct.toThreeValStruct_interpFunc]

/-- Proposition D.9 (`app-completeness.tex` line 274): for every
$\mathrm{FO}$-formula $\varphi$, $\varphi \in \Gamma_\omega$ implies $\mathcal{I}_\omega \models
\varphi$, and $\varphi \in \Delta_\omega$ implies $\mathcal{I}_\omega \not\models \varphi$. -/
theorem prop_cnt_fo_forms {sched : ℕ → ScheduleElem S.defn (fun _ ↦ True)}
    {π : ℕ → SearchNode S (fun _ ↦ True) sched} (hfair : IsFairSchedule sched)
    (hbr : (searchTree S (fun _ ↦ True) sched).IsInfBranch π) (φ : FOFormula) :
    (φ ∈ limitLhs π → (countermodel hfair hbr).ModelsFO φ) ∧
    (φ ∈ limitRhs π → ¬ (countermodel hfair hbr).ModelsFO φ) := by
  suffices ∀ (c : ℕ) (ψ : FOFormula), ψ.complexity = c →
      (ψ ∈ limitLhs π → (countermodel hfair hbr).ModelsFO ψ) ∧
      (ψ ∈ limitRhs π → ¬ (countermodel hfair hbr).ModelsFO ψ) from
    this φ.complexity φ rfl
  intro c
  induction c using Nat.strong_induction_on with
  | ind c ih =>
    intro ψ hc
    cases ψ with
    | top =>
      exact ⟨fun _ ↦ rfl, fun hR ↦ False.elim (top_not_mem_limitRhs hbr hR)⟩
    | bot =>
      exact ⟨fun hL ↦ False.elim (bot_not_mem_limitLhs hbr hL),
        fun _ hmod ↦ ThreeVal.noConfusion hmod⟩
    | eq t s =>
      refine ⟨fun hL ↦ ?_, fun hR hmod ↦ ?_⟩
      · rw [modelsFO_eq_iff, prop_eval_term_eq_quot, prop_eval_term_eq_quot]
        exact Quotient.sound hL
      · rw [modelsFO_eq_iff, prop_eval_term_eq_quot, prop_eval_term_eq_quot] at hmod
        have hL : FOFormula.eq t s ∈ limitLhs π :=
          @Quotient.exact _ (termSetoid hfair hbr) _ _ hmod
        exact Set.disjoint_left.mp (limit_disjoint hbr) hL hR
    | atom P args =>
      refine ⟨fun hL ↦ ?_, fun hR hmod ↦ ?_⟩
      · rw [modelsFO_atom_iff]
        simp only [prop_eval_term_eq_quot, countermodel_interpPred_mk]
        exact hL
      · rw [modelsFO_atom_iff] at hmod
        simp only [prop_eval_term_eq_quot, countermodel_interpPred_mk] at hmod
        exact Set.disjoint_left.mp (limit_disjoint hbr) hmod hR
    | neg χ =>
      have hlt : χ.complexity < c := hc ▸ Nat.lt_succ_self _
      obtain ⟨ihL, ihR⟩ := ih _ hlt χ rfl
      exact ⟨fun hL ↦ modelsFO_neg_iff.mpr (ihR (limitLhs_neg hfair hbr hL)),
        fun hR hmod ↦ modelsFO_neg_iff.mp hmod (ihL (limitRhs_neg hfair hbr hR))⟩
    | conj χ₁ χ₂ =>
      have hlt₁ : χ₁.complexity < c := by rw [← hc]; change χ₁.complexity < _ + _ + 1; omega
      have hlt₂ : χ₂.complexity < c := by rw [← hc]; change χ₂.complexity < _ + _ + 1; omega
      refine ⟨fun hL ↦ ?_, fun hR hmod ↦ ?_⟩
      · obtain ⟨h₁, h₂⟩ := limitLhs_conj hfair hbr hL
        exact modelsFO_conj_iff.mpr ⟨(ih _ hlt₁ χ₁ rfl).1 h₁, (ih _ hlt₂ χ₂ rfl).1 h₂⟩
      · obtain ⟨hm₁, hm₂⟩ := modelsFO_conj_iff.mp hmod
        exact (limitRhs_conj hfair hbr hR).elim
          (fun h₁ ↦ (ih _ hlt₁ χ₁ rfl).2 h₁ hm₁) (fun h₂ ↦ (ih _ hlt₂ χ₂ rfl).2 h₂ hm₂)
    | disj χ₁ χ₂ =>
      have hlt₁ : χ₁.complexity < c := by rw [← hc]; change χ₁.complexity < _ + _ + 1; omega
      have hlt₂ : χ₂.complexity < c := by rw [← hc]; change χ₂.complexity < _ + _ + 1; omega
      refine ⟨fun hL ↦ ?_, fun hR hmod ↦ ?_⟩
      · exact modelsFO_disj_iff.mpr ((limitLhs_disj hfair hbr hL).imp
          (ih _ hlt₁ χ₁ rfl).1 (ih _ hlt₂ χ₂ rfl).1)
      · obtain ⟨h₁, h₂⟩ := limitRhs_disj hfair hbr hR
        exact (modelsFO_disj_iff.mp hmod).elim
          ((ih _ hlt₁ χ₁ rfl).2 h₁) ((ih _ hlt₂ χ₂ rfl).2 h₂)
    | imp χ₁ χ₂ =>
      have hlt₁ : χ₁.complexity < c := by rw [← hc]; change χ₁.complexity < _ + _ + 1; omega
      have hlt₂ : χ₂.complexity < c := by rw [← hc]; change χ₂.complexity < _ + _ + 1; omega
      refine ⟨fun hL ↦ modelsFO_imp_iff.mpr fun hm₁ ↦ ?_, fun hR hmod ↦ ?_⟩
      · exact (limitLhs_imp hfair hbr hL).elim
          (fun h₁ ↦ False.elim ((ih _ hlt₁ χ₁ rfl).2 h₁ hm₁)) ((ih _ hlt₂ χ₂ rfl).1)
      · obtain ⟨h₁, h₂⟩ := limitRhs_imp hfair hbr hR
        exact (ih _ hlt₂ χ₂ rfl).2 h₂ (modelsFO_imp_iff.mp hmod ((ih _ hlt₁ χ₁ rfl).1 h₁))
    | all x χ =>
      refine ⟨fun hL ↦ modelsFO_all_iff.mpr fun a ↦ ?_, fun hR hmod ↦ ?_⟩
      · obtain ⟨t, rfl⟩ := Quotient.exists_rep a
        have hlt : (χ.subst x t).complexity < c := by
          rw [← hc, FOFormula.complexity_subst]; exact Nat.lt_succ_self _
        have hsub := (ih _ hlt (χ.subst x t) rfl).1 (limitLhs_all hfair hbr hL t)
        rwa [modelsFO_subst_iff, prop_eval_term_eq_quot] at hsub
      · obtain ⟨z, hz⟩ := limitRhs_all hfair hbr hR
        have hlt : (χ.subst x (.var z)).complexity < c := by
          rw [← hc, FOFormula.complexity_subst]; exact Nat.lt_succ_self _
        have hsub := (ih _ hlt (χ.subst x (.var z)) rfl).2 hz
        rw [modelsFO_subst_iff, prop_eval_term_eq_quot] at hsub
        exact hsub (modelsFO_all_iff.mp hmod _)
    | ex x χ =>
      refine ⟨fun hL ↦ ?_, fun hR hmod ↦ ?_⟩
      · obtain ⟨z, hz⟩ := limitLhs_ex hfair hbr hL
        have hlt : (χ.subst x (.var z)).complexity < c := by
          rw [← hc, FOFormula.complexity_subst]; exact Nat.lt_succ_self _
        have hsub := (ih _ hlt (χ.subst x (.var z)) rfl).1 hz
        rw [modelsFO_subst_iff, prop_eval_term_eq_quot] at hsub
        exact modelsFO_ex_iff.mpr ⟨_, hsub⟩
      · obtain ⟨a, ha⟩ := modelsFO_ex_iff.mp hmod
        obtain ⟨t, rfl⟩ := Quotient.exists_rep a
        have hlt : (χ.subst x t).complexity < c := by
          rw [← hc, FOFormula.complexity_subst]; exact Nat.lt_succ_self _
        have hsub := (ih _ hlt (χ.subst x t) rfl).2 (limitRhs_ex hfair hbr hR t)
        rw [modelsFO_subst_iff, prop_eval_term_eq_quot] at hsub
        exact hsub ha

/-- Lemma D.5 (`app-completeness.tex` line 188): for any
object symbols `x, y`, any $\mathrm{FO}$-formula `φ`, and any `t, s` with `termEqRel π t s`,
membership in $\Gamma_\omega$ and $\Delta_\omega$ is preserved under swapping
`φ[t/x, s/y]` with `φ[s/x, t/y]` (generalizing Lemma D.5 by dropping the unnecessary `x ≠ y`
condition). -/
theorem lem_interchange_equivalent_terms {sched : ℕ → ScheduleElem S.defn (fun _ ↦ True)}
    {π : ℕ → SearchNode S (fun _ ↦ True) sched} (hfair : IsFairSchedule sched)
    (hbr : (searchTree S (fun _ ↦ True) sched).IsInfBranch π) {x y : ObjSym}
    (φ : FOFormula) {t s : FOTerm} (hts : termEqRel π t s) :
    (φ.substPair x t y s ∈ limitLhs π → φ.substPair x s y t ∈ limitLhs π) ∧
    (φ.substPair x t y s ∈ limitRhs π → φ.substPair x s y t ∈ limitRhs π) := by
  have heval_ts : t.eval (countermodel hfair hbr).toThreeValStruct.interpFunc =
      s.eval (countermodel hfair hbr).toThreeValStruct.interpFunc := by
    rw [TwoValStruct.toThreeValStruct_interpFunc, prop_eval_term_eq_quot, prop_eval_term_eq_quot]
    exact Quotient.sound hts
  have hswap := FOFormula.eval_substPair_swap_of_eval_eq
    (countermodel hfair hbr).toThreeValStruct φ x y heval_ts
  refine ⟨fun hL ↦ ?_, fun hR ↦ ?_⟩
  · have hmod : (countermodel hfair hbr).ModelsFO (φ.substPair x s y t) := by
      rw [TwoValStruct.modelsFO_iff, ← hswap]
      exact (prop_cnt_fo_forms hfair hbr _).1 hL
    exact (prop_limit_sequent_partition hfair hbr _).elim And.left fun h ↦
      False.elim ((prop_cnt_fo_forms hfair hbr _).2 h.1 hmod)
  · have hnmod : ¬ (countermodel hfair hbr).ModelsFO (φ.substPair x s y t) := by
      rw [TwoValStruct.modelsFO_iff, ← hswap]
      exact (prop_cnt_fo_forms hfair hbr _).2 hR
    exact (prop_limit_sequent_partition hfair hbr _).elim
      (fun h ↦ False.elim (hnmod ((prop_cnt_fo_forms hfair hbr _).1 h.1))) And.left

/-! ### Section 3: Domain-Formula Correspondence and Good Limit Justifications (`J_k`, `J_ω`) -/

/-- Iterated simultaneous substitution applied left-to-right to a term. -/
def FOTerm.simulSubstList (t : FOTerm) : List (ObjSym → FOTerm) → FOTerm
  | [] => t
  | σ :: σs => (t.simulSubst σ).simulSubstList σs

/-- Singleton iterated simultaneous substitution equals a single `FOTerm.simulSubst`. -/
theorem FOTerm.simulSubstList_singleton (t : FOTerm) (σ : ObjSym → FOTerm) :
    t.simulSubstList [σ] = t.simulSubst σ := by rfl

/-- Iterated simultaneous substitution applied left-to-right to a formula. -/
def FOFormula.simulSubstList (φ : FOFormula) : List (ObjSym → FOTerm) → FOFormula
  | [] => φ
  | σ :: σs => (φ.simulSubst σ).simulSubstList σs

/-- Singleton iterated simultaneous substitution equals a single `FOFormula.simulSubst`. -/
theorem FOFormula.simulSubstList_singleton (φ : FOFormula) (σ : ObjSym → FOTerm) :
    φ.simulSubstList [σ] = φ.simulSubst σ := by rfl

private theorem FOFormula.simulSubstList_append (φ : FOFormula)
    (σs₁ σs₂ : List (ObjSym → FOTerm)) :
    φ.simulSubstList (σs₁ ++ σs₂) = (φ.simulSubstList σs₁).simulSubstList σs₂ := by
  induction σs₁ generalizing φ with | nil => rfl | cons σ _ ih => exact ih (φ.simulSubst σ)

private theorem FOTerm.simulSubstList_app_of_arity_ne_zero {f : FuncSym} (hf : f.arity ≠ 0)
    (args : Fin f.arity → FOTerm) (σs : List (ObjSym → FOTerm)) :
    (FOTerm.app f args).simulSubstList σs = .app f fun i ↦ (args i).simulSubstList σs := by
  induction σs generalizing args with
  | nil => rfl
  | cons σ _ ih =>
    dsimp only [FOTerm.simulSubstList]
    rw [FOTerm.simulSubst_app_of_arity_ne_zero hf]
    exact ih _

private theorem FOTerm.simulSubstList_congr_freeObjs (t : FOTerm)
    {σs₁ σs₂ : List (ObjSym → FOTerm)}
    (h : ∀ z ∈ t.freeObjs, (FOTerm.var z).simulSubstList σs₁ = (FOTerm.var z).simulSubstList σs₂) :
    t.simulSubstList σs₁ = t.simulSubstList σs₂ := by
  induction t with
  | app f args ih =>
    by_cases hf : f.arity = 0
    · rw [FOTerm.eq_var_of_arity_eq_zero hf args] at h ⊢
      exact h f.name (Finset.mem_singleton_self _)
    · rw [FOTerm.simulSubstList_app_of_arity_ne_zero hf,
        FOTerm.simulSubstList_app_of_arity_ne_zero hf]
      congr 1; funext i; refine ih i fun z hz ↦ h z ?_
      rw [FOTerm.freeObjs_app_of_arity_ne_zero hf]
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hz⟩

private theorem FOFormula.simulSubstList_top (σs : List (ObjSym → FOTerm)) :
    FOFormula.top.simulSubstList σs = .top := by
  induction σs with | nil => rfl | cons _ _ ih => exact ih

private theorem FOFormula.simulSubstList_bot (σs : List (ObjSym → FOTerm)) :
    FOFormula.bot.simulSubstList σs = .bot := by
  induction σs with | nil => rfl | cons _ _ ih => exact ih

private theorem FOFormula.simulSubstList_eq (u v : FOTerm) (σs : List (ObjSym → FOTerm)) :
    (FOFormula.eq u v).simulSubstList σs = .eq (u.simulSubstList σs) (v.simulSubstList σs) := by
  induction σs generalizing u v with | nil => rfl | cons _ _ ih => exact ih _ _

private theorem FOFormula.simulSubstList_atom (P : PredSym) (args : Fin P.arity → FOTerm)
    (σs : List (ObjSym → FOTerm)) :
    (FOFormula.atom P args).simulSubstList σs =
      .atom P fun i ↦ (args i).simulSubstList σs := by
  induction σs generalizing args with | nil => rfl | cons _ _ ih => exact ih _

private theorem FOFormula.simulSubstList_neg (φ : FOFormula) (σs : List (ObjSym → FOTerm)) :
    (FOFormula.neg φ).simulSubstList σs = .neg (φ.simulSubstList σs) := by
  induction σs generalizing φ with | nil => rfl | cons _ _ ih => exact ih _

private theorem FOFormula.simulSubstList_conj (φ ψ : FOFormula) (σs : List (ObjSym → FOTerm)) :
    (FOFormula.conj φ ψ).simulSubstList σs =
      .conj (φ.simulSubstList σs) (ψ.simulSubstList σs) := by
  induction σs generalizing φ ψ with | nil => rfl | cons _ _ ih => exact ih _ _

private theorem FOFormula.simulSubstList_disj (φ ψ : FOFormula) (σs : List (ObjSym → FOTerm)) :
    (FOFormula.disj φ ψ).simulSubstList σs =
      .disj (φ.simulSubstList σs) (ψ.simulSubstList σs) := by
  induction σs generalizing φ ψ with | nil => rfl | cons _ _ ih => exact ih _ _

private theorem FOFormula.simulSubstList_imp (φ ψ : FOFormula) (σs : List (ObjSym → FOTerm)) :
    (FOFormula.imp φ ψ).simulSubstList σs =
      .imp (φ.simulSubstList σs) (ψ.simulSubstList σs) := by
  induction σs generalizing φ ψ with | nil => rfl | cons _ _ ih => exact ih _ _

private theorem simulSubstList_quant_decomp (y : ObjSym) (ψ : FOFormula)
    (σs : List (ObjSym → FOTerm)) :
    ∃ (y' : ObjSym) (σs' : List (ObjSym → FOTerm)),
      (FOFormula.all y ψ).simulSubstList σs = .all y' (ψ.simulSubstList σs') ∧
      (FOFormula.ex y ψ).simulSubstList σs = .ex y' (ψ.simulSubstList σs') ∧
      ∀ t : FOTerm,
        (FOTerm.var y).simulSubstList (σs' ++ [Function.update FOTerm.var y' t]) = t ∧
        ∀ z ∈ ψ.freeObjs.erase y,
          (FOTerm.var z).simulSubstList (σs' ++ [Function.update FOTerm.var y' t]) =
            (FOTerm.var z).simulSubstList σs := by
  induction σs generalizing y ψ with
  | nil =>
    refine ⟨y, [], rfl, rfl, fun t ↦ ⟨by simp [FOTerm.simulSubstList], fun z hz ↦ ?_⟩⟩
    have hzy : z ≠ y := (Finset.mem_erase.mp hz).1
    simp [FOTerm.simulSubstList, Function.update_of_ne hzy]
  | cons σ rest ih =>
    set cap := (ψ.freeObjs.erase y).biUnion fun z ↦ (σ z).freeObjs
    let w : ObjSym := if y ∉ cap then y else (ψ.freeObjs ∪ cap).sup id + 1
    have hw_not_cap : w ∉ cap := by
      dsimp only [w]
      by_cases hy : y ∉ cap
      · rw [ite_pos_eq hy]; exact hy
      · rw [ite_neg_eq hy]
        exact fun hm ↦ fresh_sup_add_not_mem (ψ.freeObjs ∪ cap) le_rfl
          (Finset.mem_union_right _ hm)
    let σ₀ := Function.update σ y (.var w)
    have hall_step : (FOFormula.all y ψ).simulSubst σ = .all w (ψ.simulSubst σ₀) := by
      dsimp only [FOFormula.simulSubst, w, σ₀]; split_ifs <;> rfl
    have hex_step : (FOFormula.ex y ψ).simulSubst σ = .ex w (ψ.simulSubst σ₀) := by
      dsimp only [FOFormula.simulSubst, w, σ₀]; split_ifs <;> rfl
    obtain ⟨y', rest', hall', hex', hspec⟩ := ih w (ψ.simulSubst σ₀)
    refine ⟨y', σ₀ :: rest', ?_, ?_, fun t ↦ ?_⟩
    · dsimp only [FOFormula.simulSubstList]; rw [hall_step]; exact hall'
    · dsimp only [FOFormula.simulSubstList]; rw [hex_step]; exact hex'
    · obtain ⟨hy_t, hz_rest⟩ := hspec t
      refine ⟨?_, fun z hz ↦ ?_⟩
      · dsimp only [List.cons_append, FOTerm.simulSubstList, σ₀]
        rw [FOTerm.var_simulSubst, Function.update_self]
        exact hy_t
      · have hzy : z ≠ y := (Finset.mem_erase.mp hz).1
        have hzψ : z ∈ ψ.freeObjs := (Finset.mem_erase.mp hz).2
        dsimp only [List.cons_append, FOTerm.simulSubstList, σ₀]
        rw [FOTerm.var_simulSubst, Function.update_of_ne hzy]
        refine FOTerm.simulSubstList_congr_freeObjs (σ z) fun u hu ↦ hz_rest u ?_
        have huw : u ≠ w := fun heq ↦ hw_not_cap
          (Finset.mem_biUnion.mpr ⟨z, hz, heq ▸ hu⟩)
        refine Finset.mem_erase.mpr ⟨huw, ?_⟩
        rw [FOFormula.freeObjs_simulSubst]
        exact Finset.mem_biUnion.mpr ⟨z, hzψ, by dsimp only [σ₀]; rwa [Function.update_of_ne hzy]⟩

/-- Syntactic correspondence between a `DomFormula` over `CountermodelDom` and a syntactic
`FOFormula` modulo `termEqRel`. -/
def DomFOCorr {sched : ℕ → ScheduleElem S.defn (fun _ ↦ True)}
    {π : ℕ → SearchNode S (fun _ ↦ True) sched} (hfair : IsFairSchedule sched)
    (hbr : (searchTree S (fun _ ↦ True) sched).IsInfBranch π) :
    DomFormula (CountermodelDom hfair hbr) → FOFormula → Prop
  | .top, .top => True
  | .bot, .bot => True
  | .eq u v, .eq u' v' =>
    u.eval (countermodel hfair hbr).interpFunc = Quotient.mk (termSetoid hfair hbr) u' ∧
    v.eval (countermodel hfair hbr).interpFunc = Quotient.mk (termSetoid hfair hbr) v'
  | .atom P args, .atom P' args' =>
    ∃ h : P = P', ∀ i : Fin P.arity,
      (args i).eval (countermodel hfair hbr).interpFunc =
        Quotient.mk (termSetoid hfair hbr) (args' (i.cast (congrArg PredSym.arity h)))
  | .neg ψ, .neg ψ' => DomFOCorr hfair hbr ψ ψ'
  | .conj ψ χ, .conj ψ' χ' => DomFOCorr hfair hbr ψ ψ' ∧ DomFOCorr hfair hbr χ χ'
  | .disj ψ χ, .disj ψ' χ' => DomFOCorr hfair hbr ψ ψ' ∧ DomFOCorr hfair hbr χ χ'
  | .imp ψ χ, .imp ψ' χ' => DomFOCorr hfair hbr ψ ψ' ∧ DomFOCorr hfair hbr χ χ'
  | .all x ψ, .all x' ψ' =>
    ∀ t : FOTerm,
      DomFOCorr hfair hbr (ψ.substConst x (Quotient.mk (termSetoid hfair hbr) t)) (ψ'.subst x' t)
  | .ex x ψ, .ex x' ψ' =>
    ∀ t : FOTerm,
      DomFOCorr hfair hbr (ψ.substConst x (Quotient.mk (termSetoid hfair hbr) t)) (ψ'.subst x' t)
  | _, _ => False
termination_by φ _ => φ.complexity
decreasing_by
  all_goals
    simp_wf; dsimp only [DomFormula.complexity]; omega

theorem domFOCorr_eval_eq {sched : ℕ → ScheduleElem S.defn (fun _ ↦ True)}
    {π : ℕ → SearchNode S (fun _ ↦ True) sched} (hfair : IsFairSchedule sched)
    (hbr : (searchTree S (fun _ ↦ True) sched).IsInfBranch π)
    {φ_D : DomFormula (CountermodelDom hfair hbr)} {φ_T : FOFormula}
    (hcorr : DomFOCorr hfair hbr φ_D φ_T) :
    φ_D.eval (countermodel hfair hbr).toThreeValStruct =
      φ_T.eval (countermodel hfair hbr).toThreeValStruct := by
  suffices ∀ (c : ℕ) (ψ_D : DomFormula (CountermodelDom hfair hbr)) (ψ_T : FOFormula),
      ψ_D.complexity = c → DomFOCorr hfair hbr ψ_D ψ_T →
      ψ_D.eval (countermodel hfair hbr).toThreeValStruct =
        ψ_T.eval (countermodel hfair hbr).toThreeValStruct from
    this φ_D.complexity φ_D φ_T rfl hcorr
  let A := (countermodel hfair hbr).toThreeValStruct
  intro c
  induction c using Nat.strong_induction_on with
  | ind c ih =>
    intro ψ_D ψ_T hc h
    cases ψ_D <;> cases ψ_T
    all_goals try (unfold DomFOCorr at h; exact False.elim h)
    · rfl
    · rfl
    · rename_i u v u' v'
      unfold DomFOCorr at h
      have hu : u.eval A.interpFunc = u'.eval A.interpFunc :=
        h.1.trans (prop_eval_term_eq_quot hfair hbr u').symm
      have hv : v.eval A.interpFunc = v'.eval A.interpFunc :=
        h.2.trans (prop_eval_term_eq_quot hfair hbr v').symm
      change (@ite _ (u.eval A.interpFunc = v.eval A.interpFunc) (Classical.propDecidable _)
          ThreeVal.t ThreeVal.f) =
        (@ite _ (u'.eval A.interpFunc = v'.eval A.interpFunc) (Classical.propDecidable _)
          ThreeVal.t ThreeVal.f)
      rw [hu, hv]
    · rename_i P args P' args'
      unfold DomFOCorr at h
      rcases h with ⟨rfl, hargs⟩
      change A.interpPred P (fun i ↦ (args i).eval A.interpFunc) =
        A.interpPred P (fun i ↦ (args' i).eval A.interpFunc)
      congr 1; funext i
      exact (hargs i).trans (prop_eval_term_eq_quot hfair hbr (args' i)).symm
    · rename_i ψ ψ'
      unfold DomFOCorr at h
      exact congrArg ThreeVal.neg (ih _ (hc ▸ Nat.lt_succ_self _) ψ ψ' rfl h)
    · rename_i ψ₁ ψ₂ ψ₁' ψ₂'
      unfold DomFOCorr at h
      have hlt₁ : ψ₁.complexity < c := by rw [← hc]; change ψ₁.complexity < _ + _ + 1; omega
      have hlt₂ : ψ₂.complexity < c := by rw [← hc]; change ψ₂.complexity < _ + _ + 1; omega
      exact congrArg₂ ThreeVal.minT (ih _ hlt₁ ψ₁ ψ₁' rfl h.1) (ih _ hlt₂ ψ₂ ψ₂' rfl h.2)
    · rename_i ψ₁ ψ₂ ψ₁' ψ₂'
      unfold DomFOCorr at h
      have hlt₁ : ψ₁.complexity < c := by rw [← hc]; change ψ₁.complexity < _ + _ + 1; omega
      have hlt₂ : ψ₂.complexity < c := by rw [← hc]; change ψ₂.complexity < _ + _ + 1; omega
      exact congrArg₂ ThreeVal.maxT (ih _ hlt₁ ψ₁ ψ₁' rfl h.1) (ih _ hlt₂ ψ₂ ψ₂' rfl h.2)
    · rename_i ψ₁ ψ₂ ψ₁' ψ₂'
      unfold DomFOCorr at h
      have hlt₁ : ψ₁.complexity < c := by rw [← hc]; change ψ₁.complexity < _ + _ + 1; omega
      have hlt₂ : ψ₂.complexity < c := by rw [← hc]; change ψ₂.complexity < _ + _ + 1; omega
      exact congrArg₂ ThreeVal.maxT
        (congrArg ThreeVal.neg (ih _ hlt₁ ψ₁ ψ₁' rfl h.1)) (ih _ hlt₂ ψ₂ ψ₂' rfl h.2)
    · rename_i x ψ x' ψ'; unfold DomFOCorr at h
      change ThreeVal.infT { v | ∃ a, v = ψ.eval (A.updateObj x a) } =
        ThreeVal.infT { v | ∃ a, v = ψ'.eval (A.updateObj x' a) }
      congr 1; ext v; refine exists_congr fun a ↦ ?_; obtain ⟨t, rfl⟩ := Quotient.exists_rep a
      have hlt : (ψ.substConst x (Quotient.mk (termSetoid hfair hbr) t)).complexity < c := by
        rw [← hc, DomFormula.complexity_substConst]; exact Nat.lt_succ_self _
      have heq := ih _ hlt _ _ rfl (h t)
      rw [DomFormula.eval_substConst, FOFormula.eval_subst,
        TwoValStruct.toThreeValStruct_interpFunc, prop_eval_term_eq_quot hfair hbr t] at heq
      rw [heq]
    · rename_i x ψ x' ψ'; unfold DomFOCorr at h
      change ThreeVal.supT { v | ∃ a, v = ψ.eval (A.updateObj x a) } =
        ThreeVal.supT { v | ∃ a, v = ψ'.eval (A.updateObj x' a) }
      congr 1; ext v; refine exists_congr fun a ↦ ?_; obtain ⟨t, rfl⟩ := Quotient.exists_rep a
      have hlt : (ψ.substConst x (Quotient.mk (termSetoid hfair hbr) t)).complexity < c := by
        rw [← hc, DomFormula.complexity_substConst]; exact Nat.lt_succ_self _
      have heq := ih _ hlt _ _ rfl (h t)
      rw [DomFormula.eval_substConst, FOFormula.eval_subst,
        TwoValStruct.toThreeValStruct_interpFunc, prop_eval_term_eq_quot hfair hbr t] at heq
      rw [heq]

/-- Predicate that a domain-term substitution maps every variable to a constant or itself. -/
def IsConstOrVar {D : Type*} (σ : ObjSym → DomTerm D) : Prop :=
  ∀ z : ObjSym, (∃ a : D, σ z = .const a) ∨ σ z = .var z

private theorem isConstOrVar_update_var {D : Type*} {σ : ObjSym → DomTerm D}
    (h : IsConstOrVar σ) (y : ObjSym) : IsConstOrVar (Function.update σ y (.var y)) := fun z ↦ by
  by_cases hzy : z = y
  · subst hzy; rw [Function.update_self]; exact Or.inr rfl
  · rw [Function.update_of_ne hzy]; exact h z

private theorem isConstOrVar_update_const {D : Type*} {σ : ObjSym → DomTerm D}
    (h : IsConstOrVar σ) (y : ObjSym) (a : D) :
    IsConstOrVar (Function.update σ y (.const a)) := fun z ↦ by
  by_cases hzy : z = y
  · subst hzy; rw [Function.update_self]; exact Or.inl ⟨a, rfl⟩
  · rw [Function.update_of_ne hzy]; exact h z

theorem isConstOrVar_domSubstMapOfLists {D : Type*} (xs : List ObjSym) (cs : List D) :
    IsConstOrVar (domSubstMapOfLists xs cs) := by
  intro z
  induction xs generalizing cs with
  | nil => exact Or.inr rfl
  | cons x xs ih =>
    cases cs with
    | nil => exact Or.inr rfl
    | cons c cs =>
      dsimp only [domSubstMapOfLists]
      by_cases hzx : z = x
      · rw [ite_pos_eq hzx]; exact Or.inl ⟨c, rfl⟩
      · rw [ite_neg_eq hzx]; exact ih cs

private theorem not_mem_cap_of_isConstOrVar {D : Type*} {σ : ObjSym → DomTerm D}
    (h : IsConstOrVar σ) (y : ObjSym) (ψ : DomFormula D) :
    y ∉ (ψ.freeObjs.erase y).biUnion fun z ↦ (σ z).freeObjs := by
  intro hmem
  obtain ⟨z, hz, hyz⟩ := Finset.mem_biUnion.mp hmem
  have hzy : z ≠ y := (Finset.mem_erase.mp hz).1
  rcases h z with ⟨a, hconst⟩ | hvar
  · rw [hconst] at hyz; exact Finset.notMem_empty y hyz
  · rw [hvar] at hyz; exact hzy (Finset.mem_singleton.mp hyz).symm

private theorem domTerm_eq_var_of_arity_eq_zero {D : Type*} {f : FuncSym} (hf : f.arity = 0)
    (args : Fin f.arity → DomTerm D) : DomTerm.app f args = .var f.name := by
  cases f with
  | mk name arity =>
    dsimp at hf; subst hf
    exact congrArg (DomTerm.app ⟨name, 0⟩) (Subsingleton.elim args Fin.elim0)

private theorem domTerm_simulSubst_var {D : Type*} (t : DomTerm D) :
    t.simulSubst DomTerm.var = t := by
  induction t with
  | const _ => rfl
  | app f args ih =>
    by_cases hf : f.arity = 0
    · rw [domTerm_eq_var_of_arity_eq_zero hf args]; rfl
    · change (if f.arity = 0 then DomTerm.var f.name else DomTerm.app f fun i ↦
        (args i).simulSubst DomTerm.var) = _
      rw [ite_neg_eq hf]
      exact congrArg (DomTerm.app f) (funext ih)

private theorem domFormula_simulSubst_var {D : Type*} (φ : DomFormula D) :
    φ.simulSubst DomTerm.var = φ := by
  induction φ with
  | top | bot => rfl
  | eq u v => exact congrArg₂ DomFormula.eq (domTerm_simulSubst_var u) (domTerm_simulSubst_var v)
  | atom P args =>
    exact congrArg (DomFormula.atom P) (funext fun i ↦ domTerm_simulSubst_var (args i))
  | neg ψ ih => exact congrArg DomFormula.neg ih
  | conj _ _ ih₁ ih₂ => exact congrArg₂ DomFormula.conj ih₁ ih₂
  | disj _ _ ih₁ ih₂ => exact congrArg₂ DomFormula.disj ih₁ ih₂
  | imp _ _ ih₁ ih₂ => exact congrArg₂ DomFormula.imp ih₁ ih₂
  | all w ψ ih =>
    have hw := not_mem_cap_of_isConstOrVar (fun _ ↦ Or.inr rfl) w ψ
    dsimp only [DomFormula.simulSubst]
    rw [ite_pos_eq hw, Function.update_eq_self, ih]
  | ex w ψ ih =>
    have hw := not_mem_cap_of_isConstOrVar (fun _ ↦ Or.inr rfl) w ψ
    dsimp only [DomFormula.simulSubst]
    rw [ite_pos_eq hw, Function.update_eq_self, ih]

private theorem domTerm_simulSubst_substConst_of_isConstOrVar {D : Type*} (u : DomTerm D)
    {σ : ObjSym → DomTerm D} (hσ : IsConstOrVar σ) {y : ObjSym} (hy : σ y = .var y) (a : D) :
    (u.simulSubst σ).simulSubst (Function.update DomTerm.var y (.const a)) =
      u.simulSubst (Function.update σ y (.const a)) := by
  induction u with
  | const _ => rfl
  | app f args ih =>
    by_cases hf : f.arity = 0
    · rw [domTerm_eq_var_of_arity_eq_zero hf args]
      change (σ f.name).simulSubst (Function.update DomTerm.var y (.const a)) =
        Function.update σ y (.const a) f.name
      by_cases hfy : f.name = y
      · subst hfy; rw [hy, Function.update_self]; exact Function.update_self _ _ _
      · rw [Function.update_of_ne hfy]
        rcases hσ f.name with ⟨b, hb⟩ | hv
        · rw [hb]; rfl
        · rw [hv]; exact Function.update_of_ne hfy _ _
    · change ((if f.arity = 0 then σ f.name
            else DomTerm.app f fun i ↦ (args i).simulSubst σ).simulSubst
          (Function.update DomTerm.var y (.const a))) =
        (if f.arity = 0 then Function.update σ y (.const a) f.name
          else DomTerm.app f fun i ↦
            (args i).simulSubst (Function.update σ y (.const a)))
      rw [ite_neg_eq hf, ite_neg_eq hf]
      change (if f.arity = 0 then _ else DomTerm.app f fun i ↦
          ((args i).simulSubst σ).simulSubst (Function.update DomTerm.var y (.const a))) = _
      rw [ite_neg_eq hf]
      exact congrArg (DomTerm.app f) (funext ih)

private theorem domFormula_substConst_simulSubst_of_isConstOrVar {D : Type*} (χ : DomFormula D)
    {σ : ObjSym → DomTerm D} (hσ : IsConstOrVar σ) {y : ObjSym} (hy : σ y = .var y) (a : D) :
    (χ.simulSubst σ).substConst y a = χ.simulSubst (Function.update σ y (.const a)) := by
  have hcv_y : IsConstOrVar (Function.update (DomTerm.var (D := D)) y (.const a)) :=
    isConstOrVar_update_const (fun _ ↦ Or.inr rfl) y a
  induction χ generalizing σ with
  | top | bot => rfl
  | eq u v =>
    change DomFormula.eq
        ((u.simulSubst σ).simulSubst (Function.update DomTerm.var y (.const a)))
        ((v.simulSubst σ).simulSubst (Function.update DomTerm.var y (.const a))) = _
    rw [domTerm_simulSubst_substConst_of_isConstOrVar u hσ hy a,
      domTerm_simulSubst_substConst_of_isConstOrVar v hσ hy a]; rfl
  | atom P args =>
    change DomFormula.atom P
        (fun i ↦ ((args i).simulSubst σ).simulSubst
          (Function.update DomTerm.var y (.const a))) = _
    simp only [domTerm_simulSubst_substConst_of_isConstOrVar _ hσ hy a]; rfl
  | neg ξ ih => exact congrArg DomFormula.neg (ih hσ hy)
  | conj ξ₁ ξ₂ ih₁ ih₂ => exact congrArg₂ DomFormula.conj (ih₁ hσ hy) (ih₂ hσ hy)
  | disj ξ₁ ξ₂ ih₁ ih₂ => exact congrArg₂ DomFormula.disj (ih₁ hσ hy) (ih₂ hσ hy)
  | imp ξ₁ ξ₂ ih₁ ih₂ => exact congrArg₂ DomFormula.imp (ih₁ hσ hy) (ih₂ hσ hy)
  | all w ξ ih =>
    have hw1 := not_mem_cap_of_isConstOrVar hσ w ξ
    have hw2 := not_mem_cap_of_isConstOrVar hcv_y w
      (ξ.simulSubst (Function.update σ w (.var w)))
    have hw3 := not_mem_cap_of_isConstOrVar (isConstOrVar_update_const hσ y a) w ξ
    dsimp only [DomFormula.substConst, DomFormula.simulSubst]
    rw [ite_pos_eq hw1]
    dsimp only [DomFormula.simulSubst]
    rw [ite_pos_eq hw2, ite_pos_eq hw3]
    congr 1
    by_cases hwy : w = y
    · subst hwy
      have hupd1 : Function.update (Function.update DomTerm.var w (.const a)) w (.var w) =
          DomTerm.var := by simp
      have hupd2 : Function.update (Function.update σ w (.const a)) w (.var w) =
          Function.update σ w (.var w) := by simp
      rw [hupd1, hupd2, domFormula_simulSubst_var]
    · have hcomm : Function.update (Function.update σ y (.const a)) w (.var w) =
          Function.update (Function.update σ w (.var w)) y (.const a) :=
        Function.update_comm (Ne.symm hwy) _ _ _
      have hupd_id : Function.update (Function.update DomTerm.var y (.const a)) w (.var w) =
          Function.update DomTerm.var y (.const a) := by
        rw [Function.update_comm (Ne.symm hwy), Function.update_eq_self]
      rw [hcomm, hupd_id]
      exact ih (isConstOrVar_update_var hσ w) (by rw [Function.update_of_ne (Ne.symm hwy), hy])
  | ex w ξ ih =>
    have hw1 := not_mem_cap_of_isConstOrVar hσ w ξ
    have hw2 := not_mem_cap_of_isConstOrVar hcv_y w
      (ξ.simulSubst (Function.update σ w (.var w)))
    have hw3 := not_mem_cap_of_isConstOrVar (isConstOrVar_update_const hσ y a) w ξ
    dsimp only [DomFormula.substConst, DomFormula.simulSubst]
    rw [ite_pos_eq hw1]
    dsimp only [DomFormula.simulSubst]
    rw [ite_pos_eq hw2, ite_pos_eq hw3]
    congr 1
    by_cases hwy : w = y
    · subst hwy
      have hupd1 : Function.update (Function.update DomTerm.var w (.const a)) w (.var w) =
          DomTerm.var := by simp
      have hupd2 : Function.update (Function.update σ w (.const a)) w (.var w) =
          Function.update σ w (.var w) := by simp
      rw [hupd1, hupd2, domFormula_simulSubst_var]
    · have hcomm : Function.update (Function.update σ y (.const a)) w (.var w) =
          Function.update (Function.update σ w (.var w)) y (.const a) :=
        Function.update_comm (Ne.symm hwy) _ _ _
      have hupd_id : Function.update (Function.update DomTerm.var y (.const a)) w (.var w) =
          Function.update DomTerm.var y (.const a) := by
        rw [Function.update_comm (Ne.symm hwy), Function.update_eq_self]
      rw [hcomm, hupd_id]
      exact ih (isConstOrVar_update_var hσ w) (by rw [Function.update_of_ne (Ne.symm hwy), hy])

theorem domTerm_toDomTerm_simulSubst_eval {sched : ℕ → ScheduleElem S.defn (fun _ ↦ True)}
    {π : ℕ → SearchNode S (fun _ ↦ True) sched} (hfair : IsFairSchedule sched)
    (hbr : (searchTree S (fun _ ↦ True) sched).IsInfBranch π) (u : FOTerm)
    (σ_D : ObjSym → DomTerm (CountermodelDom hfair hbr)) (σs : List (ObjSym → FOTerm))
    (hσ : ∀ z ∈ u.freeObjs,
      (σ_D z).eval (countermodel hfair hbr).interpFunc =
        Quotient.mk (termSetoid hfair hbr) ((FOTerm.var z).simulSubstList σs)) :
    (u.toDomTerm.simulSubst σ_D).eval (countermodel hfair hbr).interpFunc =
      Quotient.mk (termSetoid hfair hbr) (u.simulSubstList σs) := by
  induction u with
  | app f args ih =>
    by_cases hf : f.arity = 0
    · rw [FOTerm.eq_var_of_arity_eq_zero hf args] at hσ ⊢
      exact hσ f.name (Finset.mem_singleton_self _)
    · have hsubD : (DomTerm.app f fun i ↦ (args i).toDomTerm).simulSubst σ_D =
          .app f fun i ↦ (args i).toDomTerm.simulSubst σ_D := by
        change (if f.arity = 0 then _ else _) = _; rw [ite_neg_eq hf]
      change (((DomTerm.app f fun i ↦ (args i).toDomTerm).simulSubst σ_D).eval
          (countermodel hfair hbr).interpFunc) = _
      rw [hsubD, FOTerm.simulSubstList_app_of_arity_ne_zero hf]
      change (countermodel hfair hbr).interpFunc f
          (fun i ↦ ((args i).toDomTerm.simulSubst σ_D).eval (countermodel hfair hbr).interpFunc) = _
      have harg : (fun i ↦ ((args i).toDomTerm.simulSubst σ_D).eval
            (countermodel hfair hbr).interpFunc) =
          fun i ↦ Quotient.mk (termSetoid hfair hbr) ((args i).simulSubstList σs) := by
        funext i; refine ih i fun z hz ↦ hσ z ?_
        rw [FOTerm.freeObjs_app_of_arity_ne_zero hf]
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hz⟩
      rw [harg, countermodel_interpFunc_mk]

theorem domFOCorr_toDomFormula_simulSubst_of_isConstOrVar
    {sched : ℕ → ScheduleElem S.defn (fun _ ↦ True)}
    {π : ℕ → SearchNode S (fun _ ↦ True) sched} (hfair : IsFairSchedule sched)
    (hbr : (searchTree S (fun _ ↦ True) sched).IsInfBranch π)
    (φ : FOFormula) (σ_D : ObjSym → DomTerm (CountermodelDom hfair hbr))
    (σs : List (ObjSym → FOTerm)) (hcv : IsConstOrVar σ_D)
    (hσ : ∀ z ∈ φ.freeObjs,
      (σ_D z).eval (countermodel hfair hbr).interpFunc =
        Quotient.mk (termSetoid hfair hbr) ((FOTerm.var z).simulSubstList σs)) :
    DomFOCorr hfair hbr (φ.toDomFormula.simulSubst σ_D) (φ.simulSubstList σs) := by
  induction φ generalizing σ_D σs with
  | top => rw [FOFormula.simulSubstList_top]; unfold DomFOCorr; trivial
  | bot => rw [FOFormula.simulSubstList_bot]; unfold DomFOCorr; trivial
  | eq u v =>
    rw [FOFormula.simulSubstList_eq]
    unfold DomFOCorr
    exact ⟨domTerm_toDomTerm_simulSubst_eval hfair hbr u σ_D σs
        (fun z hz ↦ hσ z (Finset.mem_union_left _ hz)),
      domTerm_toDomTerm_simulSubst_eval hfair hbr v σ_D σs
        (fun z hz ↦ hσ z (Finset.mem_union_right _ hz))⟩
  | atom P args =>
    rw [FOFormula.simulSubstList_atom]
    unfold DomFOCorr
    exact ⟨rfl, fun i ↦ domTerm_toDomTerm_simulSubst_eval hfair hbr (args i) σ_D σs fun z hz ↦
      hσ z (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hz⟩)⟩
  | neg ψ ih =>
    rw [FOFormula.simulSubstList_neg]
    unfold DomFOCorr
    exact ih σ_D σs hcv hσ
  | conj ψ χ ih₁ ih₂ =>
    rw [FOFormula.simulSubstList_conj]
    unfold DomFOCorr
    exact ⟨ih₁ σ_D σs hcv (fun z hz ↦ hσ z (Finset.mem_union_left _ hz)),
      ih₂ σ_D σs hcv (fun z hz ↦ hσ z (Finset.mem_union_right _ hz))⟩
  | disj ψ χ ih₁ ih₂ =>
    rw [FOFormula.simulSubstList_disj]
    unfold DomFOCorr
    exact ⟨ih₁ σ_D σs hcv (fun z hz ↦ hσ z (Finset.mem_union_left _ hz)),
      ih₂ σ_D σs hcv (fun z hz ↦ hσ z (Finset.mem_union_right _ hz))⟩
  | imp ψ χ ih₁ ih₂ =>
    rw [FOFormula.simulSubstList_imp]
    unfold DomFOCorr
    exact ⟨ih₁ σ_D σs hcv (fun z hz ↦ hσ z (Finset.mem_union_left _ hz)),
      ih₂ σ_D σs hcv (fun z hz ↦ hσ z (Finset.mem_union_right _ hz))⟩
  | all y ψ ih =>
    obtain ⟨y', σs', hall, _, hspec⟩ := simulSubstList_quant_decomp y ψ σs
    rw [hall]
    have hy_cap := not_mem_cap_of_isConstOrVar hcv y ψ.toDomFormula
    change DomFOCorr hfair hbr ((DomFormula.all y ψ.toDomFormula).simulSubst σ_D)
      (.all y' (ψ.simulSubstList σs'))
    dsimp only [DomFormula.simulSubst]; rw [ite_pos_eq hy_cap]; unfold DomFOCorr; intro t
    have hsub_eq : (ψ.simulSubstList σs').subst y' t =
        ψ.simulSubstList (σs' ++ [Function.update FOTerm.var y' t]) := by
      rw [FOFormula.simulSubstList_append]; rfl
    rw [domFormula_substConst_simulSubst_of_isConstOrVar _ (isConstOrVar_update_var hcv y)
        (Function.update_self _ _ _) _, Function.update_idem, hsub_eq]
    refine ih (Function.update σ_D y (.const (Quotient.mk (termSetoid hfair hbr) t)))
      (σs' ++ [Function.update FOTerm.var y' t])
      (isConstOrVar_update_const hcv y _) fun z hz ↦ ?_
    obtain ⟨hy_t, hz_rest⟩ := hspec t
    by_cases hzy : z = y
    · subst hzy; rw [Function.update_self, hy_t]; rfl
    · rw [Function.update_of_ne hzy, hz_rest z (Finset.mem_erase.mpr ⟨hzy, hz⟩)]
      exact hσ z (Finset.mem_erase.mpr ⟨hzy, hz⟩)
  | ex y ψ ih =>
    obtain ⟨y', σs', _, hex, hspec⟩ := simulSubstList_quant_decomp y ψ σs
    rw [hex]
    have hy_cap := not_mem_cap_of_isConstOrVar hcv y ψ.toDomFormula
    change DomFOCorr hfair hbr ((DomFormula.ex y ψ.toDomFormula).simulSubst σ_D)
      (.ex y' (ψ.simulSubstList σs'))
    dsimp only [DomFormula.simulSubst]; rw [ite_pos_eq hy_cap]; unfold DomFOCorr; intro t
    have hsub_eq : (ψ.simulSubstList σs').subst y' t =
        ψ.simulSubstList (σs' ++ [Function.update FOTerm.var y' t]) := by
      rw [FOFormula.simulSubstList_append]; rfl
    rw [domFormula_substConst_simulSubst_of_isConstOrVar _ (isConstOrVar_update_var hcv y)
        (Function.update_self _ _ _) _, Function.update_idem, hsub_eq]
    refine ih (Function.update σ_D y (.const (Quotient.mk (termSetoid hfair hbr) t)))
      (σs' ++ [Function.update FOTerm.var y' t])
      (isConstOrVar_update_const hcv y _) fun z hz ↦ ?_
    obtain ⟨hy_t, hz_rest⟩ := hspec t
    by_cases hzy : z = y
    · subst hzy; rw [Function.update_self, hy_t]; rfl
    · rw [Function.update_of_ne hzy, hz_rest z (Finset.mem_erase.mpr ⟨hzy, hz⟩)]
      exact hσ z (Finset.mem_erase.mpr ⟨hzy, hz⟩)

/-- Constructs a `DomFOCorr` witness for domain-constant atomic formulas. -/
theorem domFOCorr_atom_mk {sched : ℕ → ScheduleElem S.defn (fun _ ↦ True)}
    {π : ℕ → SearchNode S (fun _ ↦ True) sched} (hfair : IsFairSchedule sched)
    (hbr : (searchTree S (fun _ ↦ True) sched).IsInfBranch π) (P : PredSym)
    {args : Fin P.arity → DomTerm (CountermodelDom hfair hbr)} {args' : Fin P.arity → FOTerm}
    (h : ∀ i : Fin P.arity, (args i).eval (countermodel hfair hbr).interpFunc =
      Quotient.mk (termSetoid hfair hbr) (args' i)) :
    DomFOCorr hfair hbr (.atom P args) (.atom P args') := by unfold DomFOCorr; exact ⟨rfl, h⟩

/-- Inversion lemma for `DomFOCorr` on atomic domain formulas. -/
theorem domFOCorr_atom_inv {sched : ℕ → ScheduleElem S.defn (fun _ ↦ True)}
    {π : ℕ → SearchNode S (fun _ ↦ True) sched} (hfair : IsFairSchedule sched)
    (hbr : (searchTree S (fun _ ↦ True) sched).IsInfBranch π)
    {P : PredSym} {args : Fin P.arity → DomTerm (CountermodelDom hfair hbr)} {φ_T : FOFormula}
    (h : DomFOCorr hfair hbr (.atom P args) φ_T) :
    ∃ (args' : Fin P.arity → FOTerm), φ_T = .atom P args' ∧
      ∀ i : Fin P.arity, (args i).eval (countermodel hfair hbr).interpFunc =
        Quotient.mk (termSetoid hfair hbr) (args' i) := by
  unfold DomFOCorr at h; cases φ_T with
  | atom Q args' => rcases h with ⟨rfl, hargs⟩; exact ⟨args', rfl, hargs⟩
  | _ => exact False.elim h

/-- Inversion lemma for `DomFOCorr` on negated domain formulas. -/
theorem domFOCorr_neg_inv {sched : ℕ → ScheduleElem S.defn (fun _ ↦ True)}
    {π : ℕ → SearchNode S (fun _ ↦ True) sched} (hfair : IsFairSchedule sched)
    (hbr : (searchTree S (fun _ ↦ True) sched).IsInfBranch π)
    {ψ : DomFormula (CountermodelDom hfair hbr)} {φ_T : FOFormula}
    (h : DomFOCorr hfair hbr (.neg ψ) φ_T) :
    ∃ ψ_T : FOFormula, φ_T = .neg ψ_T ∧ DomFOCorr hfair hbr ψ ψ_T := by
  unfold DomFOCorr at h; cases φ_T with | neg a => exact ⟨a, rfl, h⟩ | _ => exact False.elim h

/-- Inversion lemma for `DomFOCorr` on conjunctive domain formulas. -/
theorem domFOCorr_conj_inv {sched : ℕ → ScheduleElem S.defn (fun _ ↦ True)}
    {π : ℕ → SearchNode S (fun _ ↦ True) sched} (hfair : IsFairSchedule sched)
    (hbr : (searchTree S (fun _ ↦ True) sched).IsInfBranch π)
    {ψ χ : DomFormula (CountermodelDom hfair hbr)} {φ_T : FOFormula}
    (h : DomFOCorr hfair hbr (.conj ψ χ) φ_T) :
    ∃ ψ_T χ_T : FOFormula, φ_T = .conj ψ_T χ_T ∧
      DomFOCorr hfair hbr ψ ψ_T ∧ DomFOCorr hfair hbr χ χ_T := by
  unfold DomFOCorr at h; cases φ_T with | conj a b => exact ⟨a, b, rfl, h⟩ | _ => exact False.elim h

/-- Inversion lemma for `DomFOCorr` on disjunctive domain formulas. -/
theorem domFOCorr_disj_inv {sched : ℕ → ScheduleElem S.defn (fun _ ↦ True)}
    {π : ℕ → SearchNode S (fun _ ↦ True) sched} (hfair : IsFairSchedule sched)
    (hbr : (searchTree S (fun _ ↦ True) sched).IsInfBranch π)
    {ψ χ : DomFormula (CountermodelDom hfair hbr)} {φ_T : FOFormula}
    (h : DomFOCorr hfair hbr (.disj ψ χ) φ_T) :
    ∃ ψ_T χ_T : FOFormula, φ_T = .disj ψ_T χ_T ∧
      DomFOCorr hfair hbr ψ ψ_T ∧ DomFOCorr hfair hbr χ χ_T := by
  unfold DomFOCorr at h; cases φ_T with | disj a b => exact ⟨a, b, rfl, h⟩ | _ => exact False.elim h

/-- Inversion lemma for `DomFOCorr` on implicational domain formulas. -/
theorem domFOCorr_imp_inv {sched : ℕ → ScheduleElem S.defn (fun _ ↦ True)}
    {π : ℕ → SearchNode S (fun _ ↦ True) sched} (hfair : IsFairSchedule sched)
    (hbr : (searchTree S (fun _ ↦ True) sched).IsInfBranch π)
    {ψ χ : DomFormula (CountermodelDom hfair hbr)} {φ_T : FOFormula}
    (h : DomFOCorr hfair hbr (.imp ψ χ) φ_T) :
    ∃ ψ_T χ_T : FOFormula, φ_T = .imp ψ_T χ_T ∧
      DomFOCorr hfair hbr ψ ψ_T ∧ DomFOCorr hfair hbr χ χ_T := by
  unfold DomFOCorr at h; cases φ_T with | imp a b => exact ⟨a, b, rfl, h⟩ | _ => exact False.elim h

/-- Inversion lemma for `DomFOCorr` on universally quantified domain formulas. -/
theorem domFOCorr_all_inv {sched : ℕ → ScheduleElem S.defn (fun _ ↦ True)}
    {π : ℕ → SearchNode S (fun _ ↦ True) sched} (hfair : IsFairSchedule sched)
    (hbr : (searchTree S (fun _ ↦ True) sched).IsInfBranch π)
    {x : ObjSym} {ψ : DomFormula (CountermodelDom hfair hbr)} {φ_T : FOFormula}
    (h : DomFOCorr hfair hbr (.all x ψ) φ_T) :
    ∃ (x' : ObjSym) (ψ_T : FOFormula), φ_T = .all x' ψ_T ∧
      ∀ t : FOTerm,
        DomFOCorr hfair hbr (ψ.substConst x (Quotient.mk (termSetoid hfair hbr) t))
          (ψ_T.subst x' t) := by
  unfold DomFOCorr at h; cases φ_T with
  | all x' a => exact ⟨x', a, rfl, h⟩ | _ => exact False.elim h

/-- Inversion lemma for `DomFOCorr` on existentially quantified domain formulas. -/
theorem domFOCorr_ex_inv {sched : ℕ → ScheduleElem S.defn (fun _ ↦ True)}
    {π : ℕ → SearchNode S (fun _ ↦ True) sched} (hfair : IsFairSchedule sched)
    (hbr : (searchTree S (fun _ ↦ True) sched).IsInfBranch π)
    {x : ObjSym} {ψ : DomFormula (CountermodelDom hfair hbr)} {φ_T : FOFormula}
    (h : DomFOCorr hfair hbr (.ex x ψ) φ_T) :
    ∃ (x' : ObjSym) (ψ_T : FOFormula), φ_T = .ex x' ψ_T ∧
      ∀ t : FOTerm,
        DomFOCorr hfair hbr (ψ.substConst x (Quotient.mk (termSetoid hfair hbr) t))
          (ψ_T.subst x' t) := by
  unfold DomFOCorr at h; cases φ_T with
  | ex x' a => exact ⟨x', a, rfl, h⟩ | _ => exact False.elim h

/-- Extension relation on justifications (`app-completeness.tex` line 365 footnote): `J` extends
`J'` via `incl : Node' → Node` when `incl` is injective, preserves the root, labels, and
non-bud edges, and faithfully embeds `J'` into `J`. -/
structure Justification.Extends {D : Type*} {Φ : FOIDDef} {O : TwoValStruct D}
    {Node Node' : Type*} (J : Justification Φ O Node) (J' : Justification Φ O Node')
    (incl : Node' → Node) : Prop where
  /-- Injectivity of the node embedding `incl : Node' → Node`. -/
  incl_injective : Function.Injective incl
  /-- Edge reflection/preservation on `Node'`: `(J'.edge n m ↔ J.edge (incl n) (incl m))`. -/
  edge_iff : ∀ n m : Node', J'.edge n m ↔ J.edge (incl n) (incl m)
  /-- Root preservation: `J.root = incl J'.root`. -/
  root_eq : J.root = incl J'.root
  /-- Label preservation: `∀ n, J.label (incl n) = J'.label n`. -/
  label_eq : ∀ n : Node', J.label (incl n) = J'.label n

end LimitAndCountermodel

end Papers.arxiv_2609_26337
