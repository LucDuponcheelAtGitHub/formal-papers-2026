module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianfeng Xu, "Rate-Distortion Theory for
   Deductive Sources under Closure Fidelity", arXiv:2604.15698 (v1),
   https://arxiv.org/abs/2604.15698. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_15698.LimitedInference

/-!
# Finite Active-Domain Datalog Operators and Closure Dynamics

Formalization of Appendix B.1 of Jianfeng Xu,
*Rate-Distortion Theory for Deductive Sources under Closure Fidelity* (`arXiv:2604.15698v1`):

- **Finite active-domain Datalog syntax and semantics** (Definition 10.1, Appendix B.1):
  `DatalogGroundAtom`, `card_datalogGroundAtom`, `GroundRule`, `FiniteDatalogInstance`,
  `datalogImmediateConsequence`, `datalogStep`.
- **Finite-step stabilization, deductive closure, and step dynamics** (Proposition 10.1,
  Appendix B.1):
  `datalogStep_monotone`, `subset_datalogStep`, `datalogStep_iterate_subset_succ`,
  `subset_datalogStep_iterate`, `datalogStep_iterate_monotone_left`,
  `datalogStep_iterate_monotone_right`, `datalogStep_iterate_eq_of_fixpoint`,
  `datalogStep_iterate_eq_of_step_eq`, `exists_le_card_datalogStep_iterate_eq`,
  `datalogStep_iterate_stable`, `datalogStep_iterate_card_is_fixpoint`,
  `datalogStep_iterate_eq_card_of_ge`, `datalogClosure`, `datalogStep_datalogClosure`,
  `datalogClosure_subset_of_datalogStep_eq`, `datalogStep_eq_self_iff_datalogClosure_eq_self`,
  `datalogFiniteStepClosure`, `mem_datalogClosure_iff_exists_iterate`.

## Main declarations

- `Papers.arxiv_2604_15698.DatalogGroundAtom`,
  `Papers.arxiv_2604_15698.card_datalogGroundAtom`,
  `Papers.arxiv_2604_15698.GroundRule`,
  `Papers.arxiv_2604_15698.FiniteDatalogInstance`,
  `Papers.arxiv_2604_15698.datalogImmediateConsequence`,
  `Papers.arxiv_2604_15698.datalogStep`,
  `Papers.arxiv_2604_15698.datalogStep_iterate_stable`,
  `Papers.arxiv_2604_15698.datalogClosure`,
  `Papers.arxiv_2604_15698.datalogFiniteStepClosure`,
  `Papers.arxiv_2604_15698.mem_datalogClosure_iff_exists_iterate`.

## Source correspondence

- Appendix B.1 (`main.tex:3195-3253`): Definition 10.1, Proposition 10.1.
- Appendix B.2 (`main.tex:3256-3280`): Definition 10.2 (`TagSeededDatalog`).
-/

public section

open Finset

namespace Papers.arxiv_2604_15698

/-! ### Appendix B.1: Finite Active-Domain Datalog -/

section FiniteActiveDomainDatalog

/-- Ground atoms `\mathbb{S}_O` over a finite predicate signature `Pred` with arity function
`arity : Pred → ℕ` and a finite active domain `Dom`
(**Definition 10.1**, Appendix B.1). -/
abbrev DatalogGroundAtom (Pred Dom : Type*) (arity : Pred → ℕ) : Type _ :=
  Σ p : Pred, Fin (arity p) → Dom

/-- Exact finite cardinality of the ground-atom universe `DatalogGroundAtom Pred Dom arity` over a
finite predicate vocabulary `Pred` and finite active domain `Dom`:
`|\mathbb{S}_O| = \sum_{p ∈ Pred} |\mathcal{D}|^{\mathrm{arity}(p)}`. -/
theorem card_datalogGroundAtom {Pred Dom : Type*} [Fintype Pred] [Fintype Dom]
    (arity : Pred → ℕ) :
    Fintype.card (DatalogGroundAtom Pred Dom arity) =
      ∑ p : Pred, (Fintype.card Dom) ^ arity p := by
  simp [DatalogGroundAtom, Fintype.card_sigma, Fintype.card_fin]

/-- An instantiated ground Horn rule `head ← body` over ground-atom universe `S`. -/
@[ext]
structure GroundRule (S : Type*) where
  /-- Finite set of premise ground atoms in the rule body. -/
  body : Finset S
  /-- Conclusion ground atom in the rule head. -/
  head : S
  deriving DecidableEq

/-- **Definition 10.1** (Appendix B.1): a finite active-domain Datalog
instance over a ground-atom universe `S`, consisting of a finite set `rules` of ground Datalog
rules and a finite stored knowledge base `S_O`. -/
@[ext]
structure FiniteDatalogInstance (S : Type*) where
  /-- Finite set of ground rules of the function-free Datalog program over the active domain. -/
  rules : Finset (GroundRule S)
  /-- Finite stored knowledge base `S_O ⊆ \mathbb{S}_O`. -/
  sO : Finset S

variable {S : Type*} [DecidableEq S]

/-- One-step Datalog immediate-consequence operator `T_P(B)` returning all rule heads whose body
premises are contained in `B`. -/
@[expose] def datalogImmediateConsequence (inst : FiniteDatalogInstance S) (B : Finset S) :
    Finset S :=
  (inst.rules.filter fun r ↦ r.body ⊆ B).image GroundRule.head

theorem datalogImmediateConsequence_def (inst : FiniteDatalogInstance S) (B : Finset S) :
    datalogImmediateConsequence inst B =
      (inst.rules.filter fun r ↦ r.body ⊆ B).image GroundRule.head := rfl

@[grind =]
theorem mem_datalogImmediateConsequence_iff {inst : FiniteDatalogInstance S}
    {B : Finset S} {s : S} :
    s ∈ datalogImmediateConsequence inst B ↔
      ∃ r ∈ inst.rules, r.body ⊆ B ∧ r.head = s := by
  rw [datalogImmediateConsequence_def, mem_image]
  simp only [mem_filter, and_assoc]

theorem datalogImmediateConsequence_monotone (inst : FiniteDatalogInstance S) :
    Monotone (datalogImmediateConsequence inst) := by
  intro B₁ B₂ hB s hs
  rcases mem_datalogImmediateConsequence_iff.mp hs with ⟨r, hr, hbody, rfl⟩
  exact mem_datalogImmediateConsequence_iff.mpr ⟨r, hr, hbody.trans hB, rfl⟩

/-- Inflationary one-step Datalog consequence operator `T_{\mathsf{PS}}(B) := B ∪ T_P(B)`
(**Proposition 10.1**, Appendix B.1). -/
@[expose] def datalogStep (inst : FiniteDatalogInstance S) (B : Finset S) : Finset S :=
  B ∪ datalogImmediateConsequence inst B

theorem datalogStep_def (inst : FiniteDatalogInstance S) (B : Finset S) :
    datalogStep inst B = B ∪ datalogImmediateConsequence inst B := rfl

@[grind =]
theorem mem_datalogStep_iff {inst : FiniteDatalogInstance S} {B : Finset S} {s : S} :
    s ∈ datalogStep inst B ↔
      s ∈ B ∨ ∃ r ∈ inst.rules, r.body ⊆ B ∧ r.head = s := by
  rw [datalogStep_def, mem_union, mem_datalogImmediateConsequence_iff]

theorem subset_datalogStep (inst : FiniteDatalogInstance S) (B : Finset S) :
    B ⊆ datalogStep inst B := by
  rw [datalogStep_def (inst := inst)]; exact subset_union_left

theorem datalogStep_monotone (inst : FiniteDatalogInstance S) :
    Monotone (datalogStep inst) :=
  fun _ _ hB ↦ union_subset_union hB (datalogImmediateConsequence_monotone inst hB)

theorem datalogStep_iterate_subset_succ (inst : FiniteDatalogInstance S) (k : ℕ) (B : Finset S) :
    (datalogStep inst)^[k] B ⊆ (datalogStep inst)^[k + 1] B := by
  rw [Function.iterate_succ_apply']
  exact subset_datalogStep inst _

theorem subset_datalogStep_iterate (inst : FiniteDatalogInstance S) (k : ℕ) (B : Finset S) :
    B ⊆ (datalogStep inst)^[k] B := by
  induction k with
  | zero => exact Subset.rfl
  | succ k ih => exact ih.trans (datalogStep_iterate_subset_succ inst k B)

theorem datalogStep_iterate_monotone_left (inst : FiniteDatalogInstance S) {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) (B : Finset S) :
    (datalogStep inst)^[k₁] B ⊆ (datalogStep inst)^[k₂] B := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm, Function.iterate_add_apply]
  exact subset_datalogStep_iterate inst d _

theorem datalogStep_iterate_monotone_right (inst : FiniteDatalogInstance S) (k : ℕ) :
    Monotone ((datalogStep inst)^[k]) := by
  induction k with
  | zero => exact fun _ _ h ↦ h
  | succ k ih =>
    intro B₁ B₂ hB
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact datalogStep_monotone inst (ih hB)

theorem datalogStep_iterate_eq_of_fixpoint (inst : FiniteDatalogInstance S) (k : ℕ)
    {C : Finset S} (hC : datalogStep inst C = C) :
    (datalogStep inst)^[k] C = C :=
  Function.iterate_fixed (f := datalogStep inst) hC k

theorem datalogStep_iterate_eq_of_step_eq (inst : FiniteDatalogInstance S) {B : Finset S}
    {j k : ℕ} (hfix : (datalogStep inst)^[j + 1] B = (datalogStep inst)^[j] B) (hjk : j ≤ k) :
    (datalogStep inst)^[k] B = (datalogStep inst)^[j] B := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
  rw [add_comm, Function.iterate_add_apply]
  rw [Function.iterate_succ_apply'] at hfix
  exact datalogStep_iterate_eq_of_fixpoint inst d hfix

variable [Fintype S]

/-- Over a finite ground-atom universe `S`, the chain of iterates `(datalogStep inst)^[j] B`
stabilizes at some step `j ≤ Fintype.card S`. -/
theorem exists_le_card_datalogStep_iterate_eq (inst : FiniteDatalogInstance S) (B : Finset S) :
    ∃ j ≤ Fintype.card S, (datalogStep inst)^[j + 1] B = (datalogStep inst)^[j] B := by
  by_contra! hne
  have hcard_ge : ∀ m ≤ Fintype.card S + 1, m ≤ ((datalogStep inst)^[m] B).card := by
    intro m
    induction m with
    | zero => intro _; exact Nat.zero_le _
    | succ m ih =>
      intro hm
      have hlt : ((datalogStep inst)^[m] B).card < ((datalogStep inst)^[m + 1] B).card :=
        Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr
            ⟨datalogStep_iterate_subset_succ inst m B, (hne m (Nat.le_of_succ_le_succ hm)).symm⟩)
      exact Nat.succ_le_of_lt ((ih (Nat.le_of_succ_le hm)).trans_lt hlt)
  have h1 := hcard_ge (Fintype.card S + 1) le_rfl
  have h2 : ((datalogStep inst)^[Fintype.card S + 1] B).card ≤ Fintype.card S :=
    Finset.card_le_univ _
  omega

/-- **Proposition 10.1 (Finite-step stabilization, Appendix B.1)**:
over a finite active domain, iterating `datalogStep inst` `Fintype.card S` times reaches a least
fixpoint. -/
@[simp, grind =]
theorem datalogStep_iterate_stable (inst : FiniteDatalogInstance S) (B : Finset S) :
    (datalogStep inst)^[Fintype.card S + 1] B = (datalogStep inst)^[Fintype.card S] B := by
  obtain ⟨j, hj, hfix⟩ := exists_le_card_datalogStep_iterate_eq inst B
  rw [datalogStep_iterate_eq_of_step_eq inst hfix (Nat.le_succ_of_le hj),
    datalogStep_iterate_eq_of_step_eq inst hfix hj]

theorem datalogStep_iterate_card_is_fixpoint (inst : FiniteDatalogInstance S) (B : Finset S) :
    datalogStep inst ((datalogStep inst)^[Fintype.card S] B) =
      (datalogStep inst)^[Fintype.card S] B := by
  have h := datalogStep_iterate_stable inst B
  rwa [Function.iterate_succ_apply'] at h

theorem datalogStep_iterate_eq_card_of_ge (inst : FiniteDatalogInstance S) (B : Finset S)
    {k : ℕ} (hk : Fintype.card S ≤ k) :
    (datalogStep inst)^[k] B = (datalogStep inst)^[Fintype.card S] B :=
  datalogStep_iterate_eq_of_step_eq inst (datalogStep_iterate_stable inst B) hk

/-- **Proposition 10.1 (Deductive closure operator of finite active-domain Datalog, Appendix B.1)**:
the least-fixpoint Datalog consequence operator forms a
`ClosureOperator (Finset S)` satisfying Assumptions 2.1–2.3. -/
@[expose] def datalogClosure (inst : FiniteDatalogInstance S) : ClosureOperator (Finset S) where
  toFun B := (datalogStep inst)^[Fintype.card S] B
  monotone' := datalogStep_iterate_monotone_right inst (Fintype.card S)
  le_closure' := subset_datalogStep_iterate inst (Fintype.card S)
  idempotent' B := datalogStep_iterate_eq_of_fixpoint inst (Fintype.card S)
    (datalogStep_iterate_card_is_fixpoint inst B)

theorem datalogClosure_apply (inst : FiniteDatalogInstance S) (B : Finset S) :
    datalogClosure inst B = (datalogStep inst)^[Fintype.card S] B := rfl

@[simp, grind =]
theorem datalogStep_datalogClosure (inst : FiniteDatalogInstance S) (B : Finset S) :
    datalogStep inst (datalogClosure inst B) = datalogClosure inst B :=
  datalogStep_iterate_card_is_fixpoint inst B

/-- `datalogClosure inst B` is the least fixpoint of `datalogStep inst` containing `B`. -/
theorem datalogClosure_subset_of_datalogStep_eq (inst : FiniteDatalogInstance S)
    {B C : Finset S} (hBC : B ⊆ C) (hC : datalogStep inst C = C) :
    datalogClosure inst B ⊆ C := by
  rw [datalogClosure_apply, ← datalogStep_iterate_eq_of_fixpoint inst (Fintype.card S) hC]
  exact datalogStep_iterate_monotone_right inst (Fintype.card S) hBC

/-- Fixed-point characterization: `datalogStep inst B = B` if and only if
`datalogClosure inst B = B`. -/
theorem datalogStep_eq_self_iff_datalogClosure_eq_self (inst : FiniteDatalogInstance S)
    (B : Finset S) :
    datalogStep inst B = B ↔ datalogClosure inst B = B :=
  ⟨fun h ↦ Subset.antisymm (datalogClosure_subset_of_datalogStep_eq inst Subset.rfl h)
    ((datalogClosure inst).le_closure B),
   fun h ↦ h ▸ datalogStep_datalogClosure inst B⟩

/-- **Proposition 10.1 (Finite-step closure dynamics of finite active-domain Datalog,
Appendix B.1)**: every finite active-domain Datalog instance induces a
canonical `FiniteStepClosure S` satisfying Assumption 6.1. -/
def datalogFiniteStepClosure (inst : FiniteDatalogInstance S) : FiniteStepClosure S where
  Cn := datalogClosure inst
  step := datalogStep inst
  le_step := subset_datalogStep inst
  step_monotone := datalogStep_monotone inst
  step_le_closure B := by
    rw [← datalogStep_datalogClosure inst B]
    exact datalogStep_monotone inst ((datalogClosure inst).le_closure B)
  exists_iterate_eq_closure B := ⟨Fintype.card S, rfl⟩

@[simp, grind =]
theorem datalogFiniteStepClosure_Cn (inst : FiniteDatalogInstance S) :
    (datalogFiniteStepClosure inst).Cn = datalogClosure inst := by
  cases inst; unfold datalogFiniteStepClosure; rfl

@[simp, grind =]
theorem datalogFiniteStepClosure_step (inst : FiniteDatalogInstance S) :
    (datalogFiniteStepClosure inst).step = datalogStep inst := by
  cases inst; unfold datalogFiniteStepClosure; rfl

@[simp, grind =]
theorem stepClosure_datalogFiniteStepClosure (inst : FiniteDatalogInstance S) (k : ℕ)
    (B : Finset S) :
    stepClosure (datalogFiniteStepClosure inst) k B = (datalogStep inst)^[k] B := by
  rw [stepClosure_def, datalogFiniteStepClosure_step inst]

theorem mem_datalogClosure_iff_exists_iterate (inst : FiniteDatalogInstance S) (B : Finset S)
    (s : S) :
    s ∈ datalogClosure inst B ↔ ∃ k : ℕ, s ∈ (datalogStep inst)^[k] B := by
  simpa using mem_closure_iff_exists_mem_stepClosure (datalogFiniteStepClosure inst) B s

end FiniteActiveDomainDatalog

/-- **Definition 10.2** (Appendix B.2): a finite active-domain Datalog
instance is **tag-seeded** with respect to `A = \Atom(S_O)` if there is an injective tag map
`τ : A → Dom` and a distinguished tag relation `tagRel : Set (S × Dom)` satisfying `(TS1)`–`(TS3)`.
-/
structure TagSeededDatalog (S Dom : Type*) [Fintype S] [DecidableEq S]
    (inst : FiniteDatalogInstance S) (order : List S) where
  /-- Map assigning a unique domain tag `τ a` to each core fact `a ∈ \Atom(S_O)`. -/
  τ : S → Dom
  /-- Relation recording pairs `(s, t)` where ground atom `s` carries tag `t` in the
  distinguished argument position. -/
  tagRel : Set (S × Dom)
  /-- Injectivity of `τ` on the irredundant core `\Atom(S_O)`. -/
  τ_injOn : Set.InjOn τ (atomCore (datalogClosure inst) inst.sO order : Set S)
  /-- Uniqueness of the tag in the distinguished argument position of a ground atom. -/
  tag_unique : ∀ s t₁ t₂, (s, t₁) ∈ tagRel → (s, t₂) ∈ tagRel → t₁ = t₂
  /-- `(TS1a)` Each core fact `a ∈ \Atom(S_O)` appears with tag `τ a`. -/
  ts1_core : ∀ a ∈ atomCore (datalogClosure inst) inst.sO order, (a, τ a) ∈ tagRel
  /-- `(TS1b)` No other stored fact in `S_O` carries tag `τ a`. -/
  ts1_unique_in_store :
    ∀ a ∈ atomCore (datalogClosure inst) inst.sO order,
      ∀ s ∈ inst.sO, (s, τ a) ∈ tagRel → s = a
  /-- `(TS2a)` Every instantiated rule propagates a common body tag `t` to its head. -/
  ts2_propagate : ∀ r ∈ inst.rules, ∀ t : Dom, (∀ b ∈ r.body, (b, t) ∈ tagRel) →
    (r.head, t) ∈ tagRel
  /-- `(TS2b)` A fact carrying tag `t` can be derived only from premises of which at least one
  already carries tag `t`. -/
  ts2_no_create : ∀ r ∈ inst.rules, ∀ t : Dom, (r.head, t) ∈ tagRel →
    ∃ b ∈ r.body, (b, t) ∈ tagRel
  /-- `(TS3)` For every `a ∈ \Atom(S_O)`, there exists at least one witness fact
  `w_a ∈ \Cn(S_O)` carrying tag `τ a` such that `w_a ∉ \Cn(S_O \ {a})`. -/
  ts3_witness :
    ∀ a ∈ atomCore (datalogClosure inst) inst.sO order,
      ∃ w_a ∈ datalogClosure inst inst.sO,
        (w_a, τ a) ∈ tagRel ∧ w_a ∉ datalogClosure inst (inst.sO.erase a)

/-- Predicate view `ts.hasTag s t := (s, t) ∈ ts.tagRel` for a `TagSeededDatalog` instance. -/
@[expose] def TagSeededDatalog.hasTag {S Dom : Type*} [Fintype S] [DecidableEq S]
    {inst : FiniteDatalogInstance S} {order : List S}
    (ts : TagSeededDatalog S Dom inst order) (s : S) (t : Dom) : Prop :=
  (s, t) ∈ ts.tagRel

theorem TagSeededDatalog.hasTag_def {S Dom : Type*} [Fintype S] [DecidableEq S]
    {inst : FiniteDatalogInstance S} {order : List S}
    (ts : TagSeededDatalog S Dom inst order) (s : S) (t : Dom) :
    ts.hasTag s t = ((s, t) ∈ ts.tagRel) := rfl

end Papers.arxiv_2604_15698

end
