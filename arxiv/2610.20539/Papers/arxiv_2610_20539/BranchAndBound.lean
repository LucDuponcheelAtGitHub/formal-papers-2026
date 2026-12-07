module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damilola Fasiku, Wentao Tang, "A
   Decomposition-Based Data-Driven Branch-and-Bound Approach for Black-Box Global Optimization",
   arXiv:2610.20539, https://arxiv.org/abs/2610.20539. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Mathlib.Topology.Order.WithTop
public import Papers.arxiv_2610_20539.Defs
public import Papers.arxiv_2610_20539.ResidualBounds
public import Papers.arxiv_2610_20539.LowerBounding
public import Papers.arxiv_2610_20539.DomainRefinement

import Mathlib.Topology.Order.Compact

/-!
# Two-Level Branch-and-Bound State Machine and Trace Invariants

Formalizes global minimizer existence on compact box domains, the Algorithm 2 two-level
branch-and-bound state machine and execution trace, and the core monotonicity, feasibility,
prefix-freeness, and lower-bound invariants for `arXiv:2610.20539` under standard Lean axioms.

## Source correspondence (`main.tex`, `arXiv:2610.20539`)

* Section 4.2: `continuousOn_partiallySeparableEval`, `exists_global_minimizer`,
  `globalMinVal_le_eval`, `exists_globalMinVal_minimizer`.
* Algorithm 2, Eq. `(30)–(31)`: `OuterNode`, `AlgoState`, `stepState`,
  `AlgoStepData`, `ValidAlgoTrace`.
* Core invariants: `active_bounds_subset`, `active_prefix_free`, `selected_path_injective`,
  `ubStar_antitone`, `incumbent_feasible`, `global_minimizer_dichotomy`,
  `lbStar_le_globalMinVal_of_not_terminated`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped BigOperators

namespace Papers.arxiv_2610_20539

/-! ### 1. Continuity and Global Minimizer Existence -/

section GlobalMinimizer

private theorem continuousOn_finset_sum {E α : Type*} [TopologicalSpace E] (I : Finset α)
    {f : α → E → ℝ} {S : Set E} (hf : ∀ i ∈ I, ContinuousOn (f i) S) :
    ContinuousOn (fun x ↦ ∑ i ∈ I, f i x) S := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    rw [show (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x from
      funext fun x ↦ Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Continuity of the isometric Euclidean product splitting `pairSum`. -/
theorem continuous_pairSum {ι κ : Type*} :
    Continuous (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦ pairSum p.1 p.2) := by
  let e₁ := PiLp.homeomorph 2 (fun _ : ι ↦ ℝ)
  let e₂ := PiLp.homeomorph 2 (fun _ : κ ↦ ℝ)
  let e₁₂ := PiLp.homeomorph 2 (fun _ : ι ⊕ κ ↦ ℝ)
  rw [show (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦ pairSum p.1 p.2) =
      fun p ↦ e₁₂.symm (Sum.elim (e₁ p.1) (e₂ p.2)) from funext fun p ↦ by
        ext c; rw [pairSum_def]; cases c <;> rfl]
  exact e₁₂.symm.continuous.comp (continuous_pi fun c ↦ match c with
    | .inl i => (continuous_apply i).comp (e₁.continuous.comp continuous_fst)
    | .inr j => (continuous_apply j).comp (e₂.continuous.comp continuous_snd))

/-- Continuity on `Z` follows from local `L`-smoothness `HasLipschitzGradOn`. -/
theorem continuousOn_of_hasLipschitzGradOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {L : ℝ} {f : E → ℝ} {g : E → E} {Z : Set E}
    (hf : HasLipschitzGradOn L f g Z) : ContinuousOn f Z :=
  fun _ hz ↦ (hf.hasFDerivWithinAt hz).continuousWithinAt

section
variable {ds K : ℕ} (P : PartiallySeparableObj ds K) (S₀ : BoxBounds (Fin ds))
  (lx ux : (k : Fin K) → Fin (P.dk k) → ℝ)

/-- Global optimal objective value `f^* = inf_{(s, x) ∈ S × X} f(s, x)` over the root domain. -/
def globalMinVal : ℝ := sInf ((fun p : EuclideanSpace ℝ (Fin ds) ×
    ((k : Fin K) → EuclideanSpace ℝ (Fin (P.dk k))) ↦ P.eval p.1 p.2) ''
  (boxSet S₀.l S₀.u ×ˢ Set.univ.pi fun k ↦ boxSet (lx k) (ux k)))

theorem globalMinVal_def : globalMinVal P S₀ lx ux =
    sInf ((fun p : EuclideanSpace ℝ (Fin ds) ×
        ((k : Fin K) → EuclideanSpace ℝ (Fin (P.dk k))) ↦ P.eval p.1 p.2) ''
      (boxSet S₀.l S₀.u ×ˢ Set.univ.pi fun k ↦ boxSet (lx k) (ux k))) := by rfl

/-- Continuity of the partially separable objective `P.eval` on `S × ∏_k X_k`. -/
theorem continuousOn_partiallySeparableEval (hcont : ∀ k : Fin K, ContinuousOn (P.blockFun k)
    (boxProd (P.blockCouplingBox k S₀.l S₀.u) (boxSet (lx k) (ux k)))) :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin ds) ×
        ((k : Fin K) → EuclideanSpace ℝ (Fin (P.dk k))) ↦ P.eval p.1 p.2)
      (boxSet S₀.l S₀.u ×ˢ Set.univ.pi fun k ↦ boxSet (lx k) (ux k)) := by
  rw [show (fun p : EuclideanSpace ℝ (Fin ds) ×
      ((k : Fin K) → EuclideanSpace ℝ (Fin (P.dk k))) ↦ P.eval p.1 p.2) =
      fun p ↦ ∑ k : Fin K, P.blockFun k (pairSum (P.couplingProj k p.1) (p.2 k)) from
    funext fun p ↦ PartiallySeparableObj.eval_def P p.1 p.2]
  refine continuousOn_finset_sum Finset.univ fun k _ ↦ (hcont k).comp ?_ fun p hp ↦
    pairSum_mem_boxProd.mpr ⟨P.couplingProj_mem_blockCouplingBox k hp.1, hp.2 k (mem_univ k)⟩
  exact (continuous_pairSum.comp ((P.continuous_couplingProj k).comp continuous_fst |>.prodMk
    ((continuous_apply k).comp continuous_snd))).continuousOn

/-- Existence of a global minimizer `(sOpt, xOpt)` on the compact box domain `S × ∏_k X_k`. -/
theorem exists_global_minimizer (hlx : ∀ k : Fin K, ∀ j : Fin (P.dk k), lx k j ≤ ux k j)
    (hcont : ∀ k : Fin K, ContinuousOn (P.blockFun k)
      (boxProd (P.blockCouplingBox k S₀.l S₀.u) (boxSet (lx k) (ux k)))) :
    ∃ sOpt ∈ boxSet S₀.l S₀.u, ∃ xOpt : (k : Fin K) → EuclideanSpace ℝ (Fin (P.dk k)),
      (∀ k : Fin K, xOpt k ∈ boxSet (lx k) (ux k)) ∧
      ∀ s ∈ boxSet S₀.l S₀.u, ∀ x : (k : Fin K) → EuclideanSpace ℝ (Fin (P.dk k)),
        (∀ k : Fin K, x k ∈ boxSet (lx k) (ux k)) → P.eval sOpt xOpt ≤ P.eval s x := by
  have hcomp := (isCompact_boxSet S₀.l S₀.u).prod
    (isCompact_univ_pi fun k ↦ isCompact_boxSet (lx k) (ux k))
  obtain ⟨s₀, hs₀⟩ := S₀.nonempty
  choose x₀ hx₀ using fun k ↦ (boxSet_nonempty_iff (lx k) (ux k)).mpr (hlx k)
  obtain ⟨⟨sOpt, xOpt⟩, ⟨hsOpt, hxOpt⟩, hmin⟩ := hcomp.exists_isMinOn
    ⟨(s₀, x₀), hs₀, fun k _ ↦ hx₀ k⟩ (continuousOn_partiallySeparableEval P S₀ lx ux hcont)
  exact ⟨sOpt, hsOpt, xOpt, fun k ↦ hxOpt k (mem_univ k), fun s hs x hx ↦ hmin (show (s, x) ∈
    (boxSet S₀.l S₀.u ×ˢ Set.univ.pi fun k ↦ boxSet (lx k) (ux k)) from ⟨hs, fun k _ ↦ hx k⟩)⟩

/-- On a compact box domain with continuous block objectives, `globalMinVal` lower-bounds every
feasible objective value. -/
theorem globalMinVal_le_eval (hlx : ∀ k : Fin K, ∀ j : Fin (P.dk k), lx k j ≤ ux k j)
    (hcont : ∀ k : Fin K, ContinuousOn (P.blockFun k)
      (boxProd (P.blockCouplingBox k S₀.l S₀.u) (boxSet (lx k) (ux k))))
    {s : EuclideanSpace ℝ (Fin ds)} {x : (k : Fin K) → EuclideanSpace ℝ (Fin (P.dk k))}
    (hs : s ∈ boxSet S₀.l S₀.u) (hx : ∀ k : Fin K, x k ∈ boxSet (lx k) (ux k)) :
    globalMinVal P S₀ lx ux ≤ P.eval s x := by
  rw [globalMinVal_def]
  obtain ⟨sOpt, _, xOpt, _, hmin⟩ := exists_global_minimizer P S₀ lx ux hlx hcont
  refine csInf_le ⟨P.eval sOpt xOpt, ?_⟩ ⟨(s, x), ⟨hs, fun k _ ↦ hx k⟩, rfl⟩
  rintro _ ⟨⟨s', x'⟩, ⟨hs', hx'⟩, rfl⟩; exact hmin s' hs' x' fun k ↦ hx' k (mem_univ k)

/-- Existence of a feasible global minimizer `(sOpt, xOpt)` attaining `globalMinVal`. -/
theorem exists_globalMinVal_minimizer
    (hlx : ∀ k : Fin K, ∀ j : Fin (P.dk k), lx k j ≤ ux k j)
    (hcont : ∀ k : Fin K, ContinuousOn (P.blockFun k)
      (boxProd (P.blockCouplingBox k S₀.l S₀.u) (boxSet (lx k) (ux k)))) :
    ∃ sOpt ∈ boxSet S₀.l S₀.u, ∃ xOpt : (k : Fin K) → EuclideanSpace ℝ (Fin (P.dk k)),
      (∀ k : Fin K, xOpt k ∈ boxSet (lx k) (ux k)) ∧
      P.eval sOpt xOpt = globalMinVal P S₀ lx ux := by
  obtain ⟨sOpt, hsOpt, xOpt, hxOpt, hmin⟩ := exists_global_minimizer P S₀ lx ux hlx hcont
  refine ⟨sOpt, hsOpt, xOpt, hxOpt, le_antisymm ?_
    (globalMinVal_le_eval P S₀ lx ux hlx hcont hsOpt hxOpt)⟩
  rw [globalMinVal_def]
  refine le_csInf ⟨P.eval sOpt xOpt, ⟨(sOpt, xOpt), ⟨hsOpt, fun k _ ↦ hxOpt k⟩, rfl⟩⟩ ?_
  rintro _ ⟨⟨s', x'⟩, ⟨hs', hx'⟩, rfl⟩; exact hmin s' hs' x' fun k ↦ hx' k (mem_univ k)
end

end GlobalMinimizer

/-! ### 2. Algorithm State, Transitions, and Execution Trace -/

section AlgorithmState

/-- Outer branch-and-bound tree node with binary tree path, coupling box bounds, and inherited
lower bound (`⊥` at root, `↑LB^{(parent)}` at children). -/
@[ext] structure OuterNode (ds : ℕ) where
  /-- Binary branching address from root (`[]`). -/
  path : List Bool
  /-- Coupling-variable box bounds `S^{(q)}`. -/
  bounds : BoxBounds (Fin ds)
  /-- Inherited lower bound (`⊥` at root). -/
  lb : WithBot ℝ

/-- Tree level `ν = path.length + 1` (root at level `1`). -/
def OuterNode.level {ds : ℕ} (q : OuterNode ds) : ℕ := q.path.length + 1
theorem OuterNode.level_def {ds : ℕ} (q : OuterNode ds) : q.level = q.path.length + 1 := by rfl
theorem OuterNode.level_pos {ds : ℕ} (q : OuterNode ds) : 1 ≤ q.level := by
  rw [OuterNode.level_def]; exact Nat.succ_pos q.path.length

/-- Coupling-variable box domain `boxSet q.bounds.l q.bounds.u` of outer node `q`. -/
def OuterNode.domain {ds : ℕ} (q : OuterNode ds) : Set (EuclideanSpace ℝ (Fin ds)) :=
  boxSet q.bounds.l q.bounds.u
theorem OuterNode.domain_def {ds : ℕ} (q : OuterNode ds) :
    q.domain = boxSet q.bounds.l q.bounds.u := by rfl

section
variable {ds : ℕ} (q : OuterNode ds) (i₀ : Fin ds) (left : Bool) (lbVal : ℝ)
/-- Bisected child node of `q` along coordinate `i₀` (`left = true/false`) with `lbVal`. -/
def OuterNode.child : OuterNode ds :=
  ⟨q.path ++ [left], bisectCoord q.bounds i₀ left, (lbVal : WithBot ℝ)⟩
theorem OuterNode.child_def : q.child i₀ left lbVal =
    ⟨q.path ++ [left], bisectCoord q.bounds i₀ left, (lbVal : WithBot ℝ)⟩ := by rfl
@[simp] theorem OuterNode.child_path : (q.child i₀ left lbVal).path = q.path ++ [left] := by rfl
@[simp] theorem OuterNode.child_bounds :
    (q.child i₀ left lbVal).bounds = bisectCoord q.bounds i₀ left := by rfl
@[simp] theorem OuterNode.child_lb : (q.child i₀ left lbVal).lb = (lbVal : WithBot ℝ) := by rfl
@[simp] theorem OuterNode.child_level :
    (q.child i₀ left lbVal).level = q.level + 1 := by simp [OuterNode.level_def]
end

/-- Outer branch-and-bound state `(L, UB^*, LB^*, x^*)`. -/
structure AlgoState (ds K : ℕ) (P : PartiallySeparableObj ds K) where
  /-- Active outer node set `L`. -/
  active : Finset (OuterNode ds)
  /-- Global upper bound `UB^*`. -/
  ubStar : WithTop ℝ
  /-- Global lower bound `LB^*`. -/
  lbStar : WithBot ℝ
  /-- Current best feasible incumbent `(s^*, x^*)`. -/
  incumbent :
    Option (EuclideanSpace ℝ (Fin ds) × ((k : Fin K) → EuclideanSpace ℝ (Fin (P.dk k))))

section
variable {ds K : ℕ} (P : PartiallySeparableObj ds K) (S₀ : BoxBounds (Fin ds))
/-- Initial state with root node `⟨[], S₀, ⊥⟩`, `UB^* = ∞`, `LB^* = -∞`, no incumbent. -/
def AlgoState.init : AlgoState ds K P := ⟨{⟨[], S₀, ⊥⟩}, ⊤, ⊥, none⟩
theorem AlgoState.init_def : AlgoState.init P S₀ = ⟨{⟨[], S₀, ⊥⟩}, ⊤, ⊥, none⟩ := by rfl
@[simp] theorem AlgoState.init_active : (AlgoState.init P S₀).active = {⟨[], S₀, ⊥⟩} := by rfl
@[simp] theorem AlgoState.init_ubStar : (AlgoState.init P S₀).ubStar = ⊤ := by rfl
@[simp] theorem AlgoState.init_lbStar : (AlgoState.init P S₀).lbStar = ⊥ := by rfl
@[simp] theorem AlgoState.init_incumbent : (AlgoState.init P S₀).incumbent = none := by rfl
end

section
variable {ds K : ℕ} {P : PartiallySeparableObj ds K}
/-- Real value of `st.ubStar` when finite (default `0` at `⊤`). -/
def AlgoState.ubReal (st : AlgoState ds K P) : ℝ := WithTop.untopD 0 st.ubStar
theorem AlgoState.ubReal_def (st : AlgoState ds K P) :
    st.ubReal = WithTop.untopD 0 st.ubStar := by rfl
@[simp] theorem AlgoState.ubReal_coe {st : AlgoState ds K P} {u : ℝ}
    (hu : st.ubStar = (u : WithTop ℝ)) : st.ubReal = u := by rw [AlgoState.ubReal_def, hu]; rfl
/-- Real value of `st.lbStar` when finite (default `0` at `⊥`). -/
def AlgoState.lbReal (st : AlgoState ds K P) : ℝ := WithBot.unbotD 0 st.lbStar
theorem AlgoState.lbReal_def (st : AlgoState ds K P) :
    st.lbReal = WithBot.unbotD 0 st.lbStar := by rfl
@[simp] theorem AlgoState.lbReal_coe {st : AlgoState ds K P} {l : ℝ}
    (hl : st.lbStar = (l : WithBot ℝ)) : st.lbReal = l := by rw [AlgoState.lbReal_def, hl]; rfl
/-- Termination condition: active node set is empty or `UB^* - LB^* ≤ ε` with finite bounds. -/
def terminated (ε : ℝ) (st : AlgoState ds K P) : Prop := st.active = ∅ ∨
  ∃ u l : ℝ, st.ubStar = (u : WithTop ℝ) ∧ st.lbStar = (l : WithBot ℝ) ∧ u - l ≤ ε
theorem terminated_def (ε : ℝ) (st : AlgoState ds K P) : terminated ε st = (st.active = ∅ ∨
    ∃ u l : ℝ, st.ubStar = (u : WithTop ℝ) ∧ st.lbStar = (l : WithBot ℝ) ∧ u - l ≤ ε) := by rfl
@[simp] theorem terminated_iff (ε : ℝ) (st : AlgoState ds K P) : terminated ε st ↔ st.active = ∅ ∨
    ∃ u l : ℝ, st.ubStar = (u : WithTop ℝ) ∧ st.lbStar = (l : WithBot ℝ) ∧ u - l ≤ ε := by rfl
end

theorem not_terminated_init {ds K : ℕ} (P : PartiallySeparableObj ds K)
    (S₀ : BoxBounds (Fin ds)) (ε : ℝ) : ¬ terminated ε (AlgoState.init P S₀) := by
  rintro (h | ⟨u, _, hu, -⟩)
  · exact Finset.singleton_ne_empty _ h
  · exact WithTop.top_ne_coe hu

section
variable {ds K : ℕ} (P : PartiallySeparableObj ds K) (lx ux : (k : Fin K) → Fin (P.dk k) → ℝ)

/-- Reduced node lower bound `LB^{(q)}` computed from partitionwise models `flb k r`. -/
def stepNodeLB (M : ℕ) (q : OuterNode ds) (flb : (k : Fin K) → (Fin (P.dk k) → Fin M) →
    EuclideanSpace ℝ (Fin (P.dsk k) ⊕ Fin (P.dk k)) → ℝ) : ℝ :=
  nodeLowerBound P (fun k r ↦ reducedPartitionFn (flb k r)
      (boxSet (uniformSubbox (lx k) (ux k) M r).1 (uniformSubbox (lx k) (ux k) M r).2))
    (fun _ ↦ Finset.univ) q.bounds.l q.bounds.u

theorem stepNodeLB_def (M : ℕ) (q : OuterNode ds) (flb : (k : Fin K) → (Fin (P.dk k) → Fin M) →
    EuclideanSpace ℝ (Fin (P.dsk k) ⊕ Fin (P.dk k)) → ℝ) :
    stepNodeLB P lx ux M q flb = nodeLowerBound P (fun k r ↦ reducedPartitionFn (flb k r)
        (boxSet (uniformSubbox (lx k) (ux k) M r).1 (uniformSubbox (lx k) (ux k) M r).2))
      (fun _ ↦ Finset.univ) q.bounds.l q.bounds.u := by rfl

/-- Deterministic outer-loop transition updating `UB^*`, `x^*`, `L`, and `LB^*`. -/
def stepState (M₀ : ℕ) (γ : ℝ) (L_M : ℕ) (st : AlgoState ds K P) (q : OuterNode ds)
    (flb : (k : Fin K) → (Fin (P.dk k) → Fin (partitionResolution M₀ γ L_M q.level)) →
      EuclideanSpace ℝ (Fin (P.dsk k) ⊕ Fin (P.dk k)) → ℝ)
    (sCand : EuclideanSpace ℝ (Fin ds))
    (xCand : (k : Fin K) → EuclideanSpace ℝ (Fin (P.dk k))) (splitCoord : Fin ds) :
    AlgoState ds K P :=
  let _ := Classical.propDecidable
  let lbq := stepNodeLB P lx ux (partitionResolution M₀ γ L_M q.level) q flb
  let ub' : WithTop ℝ := min (P.eval sCand xCand : WithTop ℝ) st.ubStar
  let act' := if (lbq : WithTop ℝ) ≥ ub' then st.active.erase q else insert
    (q.child splitCoord false lbq) (insert (q.child splitCoord true lbq) (st.active.erase q))
  ⟨act', ub', if h : act'.Nonempty then act'.inf' h (fun p ↦ p.lb) else st.lbStar,
    if (P.eval sCand xCand : WithTop ℝ) < st.ubStar then some (sCand, xCand) else st.incumbent⟩

theorem stepState_def (M₀ : ℕ) (γ : ℝ) (L_M : ℕ) (st : AlgoState ds K P) (q : OuterNode ds)
    (flb : (k : Fin K) → (Fin (P.dk k) → Fin (partitionResolution M₀ γ L_M q.level)) →
      EuclideanSpace ℝ (Fin (P.dsk k) ⊕ Fin (P.dk k)) → ℝ)
    (sCand : EuclideanSpace ℝ (Fin ds))
    (xCand : (k : Fin K) → EuclideanSpace ℝ (Fin (P.dk k))) (splitCoord : Fin ds) :
    stepState P lx ux M₀ γ L_M st q flb sCand xCand splitCoord =
      let _ := Classical.propDecidable
      let lbq := stepNodeLB P lx ux (partitionResolution M₀ γ L_M q.level) q flb
      let ub' : WithTop ℝ := min (P.eval sCand xCand : WithTop ℝ) st.ubStar
      let act' := if (lbq : WithTop ℝ) ≥ ub' then st.active.erase q else insert
        (q.child splitCoord false lbq) (insert (q.child splitCoord true lbq) (st.active.erase q))
      ⟨act', ub', if h : act'.Nonempty then act'.inf' h (fun p ↦ p.lb) else st.lbStar,
        if (P.eval sCand xCand : WithTop ℝ) < st.ubStar then
          some (sCand, xCand) else st.incumbent⟩ := by rfl
end

/-- Witness data certifying one non-terminated step `st → st'` of the two-level algorithm. -/
structure AlgoStepData {ds K : ℕ} (P : PartiallySeparableObj ds K)
    (lx ux : (k : Fin K) → Fin (P.dk k) → ℝ) (M₀ : ℕ) (γ : ℝ) (L_M : ℕ)
    (st st' : AlgoState ds K P) where
  /-- Outer node selected from `st.active`. -/
  selected : OuterNode ds
  /-- Membership of the selected node in `st.active`. -/
  selected_mem : selected ∈ st.active
  /-- Partitionwise lower-bounding models at resolution `M_ν`. -/
  flb : (k : Fin K) → (Fin (P.dk k) → Fin (partitionResolution M₀ γ L_M selected.level)) →
    EuclideanSpace ℝ (Fin (P.dsk k) ⊕ Fin (P.dk k)) → ℝ
  /-- Continuity of each partitionwise model on `Z_{k,r}^{(q)}`. -/
  flb_continuousOn : ∀ (k : Fin K)
      (r : Fin (P.dk k) → Fin (partitionResolution M₀ γ L_M selected.level)),
    ContinuousOn (flb k r) (boxProd (P.blockCouplingBox k selected.bounds.l selected.bounds.u)
      (boxSet (uniformSubbox (lx k) (ux k) (partitionResolution M₀ γ L_M selected.level) r).1
        (uniformSubbox (lx k) (ux k) (partitionResolution M₀ γ L_M selected.level) r).2))
  /-- Partitionwise underestimation validity `flb k r z ≤ f_k z` on `Z_{k,r}^{(q)}`. -/
  flb_valid : ∀ (k : Fin K)
      (r : Fin (P.dk k) → Fin (partitionResolution M₀ γ L_M selected.level)),
    ∀ z ∈ boxProd (P.blockCouplingBox k selected.bounds.l selected.bounds.u)
      (boxSet (uniformSubbox (lx k) (ux k) (partitionResolution M₀ γ L_M selected.level) r).1
        (uniformSubbox (lx k) (ux k) (partitionResolution M₀ γ L_M selected.level) r).2),
      flb k r z ≤ P.blockFun k z
  /-- Feasible coupling-variable candidate attaining `UB^{(q)}`. -/
  sCand : EuclideanSpace ℝ (Fin ds)
  /-- Feasible private-variable candidates attaining `UB^{(q)}`. -/
  xCand : (k : Fin K) → EuclideanSpace ℝ (Fin (P.dk k))
  /-- Feasibility of `sCand` in `selected.bounds`. -/
  sCand_mem : sCand ∈ boxSet selected.bounds.l selected.bounds.u
  /-- Feasibility of `xCand` in the private domain boxes. -/
  xCand_mem : ∀ k : Fin K, xCand k ∈ boxSet (lx k) (ux k)
  /-- Shared-coupling private grid coverage over all block-region combinations `r`. -/
  cand_covers : ∀ r : (k : Fin K) →
      Fin (P.dk k) → Fin (partitionResolution M₀ γ L_M selected.level),
    ∃ sS ∈ boxSet selected.bounds.l selected.bounds.u,
      ∃ xS : (k : Fin K) → EuclideanSpace ℝ (Fin (P.dk k)),
        (∀ k : Fin K, xS k ∈ boxSet
          (uniformSubbox (lx k) (ux k) (partitionResolution M₀ γ L_M selected.level) (r k)).1
          (uniformSubbox (lx k) (ux k) (partitionResolution M₀ γ L_M selected.level) (r k)).2) ∧
        P.eval sCand xCand ≤ P.eval sS xS
  /-- Coupling coordinate bisected if the selected node is not pruned. -/
  splitCoord : Fin ds
  /-- Exact state transition equation. -/
  next_eq : st' = stepState P lx ux M₀ γ L_M st selected flb sCand xCand splitCoord

private theorem inf'_eq_of_state_eq {ds K : ℕ} {P : PartiallySeparableObj ds K}
    {s₁ s₂ : AlgoState ds K P} (h : s₁ = s₂) (h₁ : s₁.active.Nonempty) :
    s₁.active.inf' h₁ (fun q ↦ q.lb) = s₂.active.inf' (h ▸ h₁) (fun q ↦ q.lb) := by subst h; rfl

section StepHelpers
variable {ds K : ℕ} {P : PartiallySeparableObj ds K}
  {lx ux : (k : Fin K) → Fin (P.dk k) → ℝ} {M₀ : ℕ} {γ : ℝ} {L_M : ℕ}
  {st st' : AlgoState ds K P}

private theorem AlgoStepData.lbStar_of_nonempty (d : AlgoStepData P lx ux M₀ γ L_M st st')
    (hne : st'.active.Nonempty) : st'.lbStar = st'.active.inf' hne (fun p ↦ p.lb) := by
  classical
  have h := congrArg AlgoState.lbStar d.next_eq; rw [stepState_def] at h; dsimp only at h
  have hne' := d.next_eq ▸ hne; rw [stepState_def] at hne'; rw [h, dite_eq_left hne']
  exact (inf'_eq_of_state_eq d.next_eq hne).symm

variable (d : AlgoStepData P lx ux M₀ γ L_M st st')
/-- Reduced node lower bound evaluated at the selected node of a step. -/
@[expose] def AlgoStepData.nodeLB : ℝ :=
  stepNodeLB P lx ux (partitionResolution M₀ γ L_M d.selected.level) d.selected d.flb
/-- Formula for the updated upper bound `ubStar` after a step. -/
theorem AlgoStepData.ubStar_eq :
    st'.ubStar = min ((P.eval d.sCand d.xCand : ℝ) : WithTop ℝ) st.ubStar :=
  (congrArg AlgoState.ubStar d.next_eq).trans (by rw [stepState_def])
/-- Formula for the updated incumbent after a step. -/
theorem AlgoStepData.incumbent_eq :
    st'.incumbent = let _ := Classical.propDecidable; if (P.eval d.sCand d.xCand : WithTop ℝ) <
      st.ubStar then some (d.sCand, d.xCand) else st.incumbent :=
  (congrArg AlgoState.incumbent d.next_eq).trans (by rw [stepState_def])
/-- Every active node after a step is either an unselected prior node or a child. -/
theorem AlgoStepData.active_cases {p : OuterNode ds} (hp : p ∈ st'.active) :
    (p ∈ st.active ∧ p ≠ d.selected) ∨
      ∃ b : Bool, p = d.selected.child d.splitCoord b d.nodeLB := by
  classical
  rw [congrArg AlgoState.active d.next_eq, stepState_def] at hp; dsimp only at hp
  split_ifs at hp
  · exact Or.inl ⟨Finset.mem_of_mem_erase hp, Finset.ne_of_mem_erase hp⟩
  · rcases Finset.mem_insert.mp hp with rfl | hp
    · exact Or.inr ⟨false, rfl⟩
    · rcases Finset.mem_insert.mp hp with rfl | hp
      · exact Or.inr ⟨true, rfl⟩
      · exact Or.inl ⟨Finset.mem_of_mem_erase hp, Finset.ne_of_mem_erase hp⟩
/-- Non-pruned child nodes are inserted into the next active set. -/
theorem AlgoStepData.branch_mem {b : Bool}
    (hnot : ¬ ((d.nodeLB : WithTop ℝ) ≥ st'.ubStar)) :
    d.selected.child d.splitCoord b d.nodeLB ∈ st'.active := by
  classical
  rw [d.ubStar_eq] at hnot; rw [congrArg AlgoState.active d.next_eq, stepState_def]; dsimp only
  split_ifs with h
  · exact absurd h hnot
  · dsimp only [AlgoStepData.nodeLB]; cases b <;> simp
/-- Every prior active node other than the selected node remains active. -/
theorem AlgoStepData.erase_mem {p : OuterNode ds} (hp : p ∈ st.active)
    (hne : p ≠ d.selected) : p ∈ st'.active := by
  classical
  have hpe := Finset.mem_erase.mpr ⟨hne, hp⟩
  rw [congrArg AlgoState.active d.next_eq, stepState_def]; dsimp only; split_ifs <;> simp [hpe]
end StepHelpers

/-- Valid execution trace of the two-level branch-and-bound procedure. -/
structure ValidAlgoTrace {ds K : ℕ} (P : PartiallySeparableObj ds K)
    (S₀ : BoxBounds (Fin ds)) (lx ux : (k : Fin K) → Fin (P.dk k) → ℝ)
    (M₀ : ℕ) (γ : ℝ) (L_M : ℕ) (ε : ℝ) where
  /-- Sequence of states `tr t`. -/
  tr : ℕ → AlgoState ds K P
  /-- Initial state at `t = 0`. -/
  init_eq : tr 0 = AlgoState.init P S₀
  /-- Valid step data whenever not yet terminated. -/
  stepData : (t : ℕ) → ¬ terminated ε (tr t) →
    AlgoStepData P lx ux M₀ γ L_M (tr t) (tr (t + 1))
  /-- Stationarity after termination. -/
  terminated_fixed : ∀ t : ℕ, terminated ε (tr t) → tr (t + 1) = tr t

/-- Validity of `stepNodeLB` on the selected node domain from partitionwise validity. -/
theorem stepNodeLB_le_eval {ds K : ℕ} {P : PartiallySeparableObj ds K}
    {lx ux : (k : Fin K) → Fin (P.dk k) → ℝ} {M₀ : ℕ} {γ : ℝ} {L_M : ℕ}
    (hM₀ : 1 ≤ M₀) (hγ : 1 < γ) (hlx : ∀ k : Fin K, ∀ j : Fin (P.dk k), lx k j ≤ ux k j)
    {st st' : AlgoState ds K P} (d : AlgoStepData P lx ux M₀ γ L_M st st')
    {s : EuclideanSpace ℝ (Fin ds)} {x : (k : Fin K) → EuclideanSpace ℝ (Fin (P.dk k))}
    (hs : s ∈ boxSet d.selected.bounds.l d.selected.bounds.u)
    (hx : ∀ k : Fin K, x k ∈ boxSet (lx k) (ux k)) :
    stepNodeLB P lx ux (partitionResolution M₀ γ L_M d.selected.level) d.selected d.flb ≤
      P.eval s x := by
  let M := partitionResolution M₀ γ L_M d.selected.level
  have hM : 1 ≤ M := partitionResolution_pos hM₀ hγ d.selected.level
  rw [stepNodeLB_def]
  refine reduced_lb_validity_of_continuousOn P d.flb (fun _ ↦ Finset.univ)
    (fun k r ↦ boxSet (uniformSubbox (lx k) (ux k) M r).1 (uniformSubbox (lx k) (ux k) M r).2)
    d.selected.bounds.l d.selected.bounds.u lx ux hs hx ?_
    (fun k r _ ↦ uniformSubbox_nonempty (lx k) (ux k) (hlx k) r) (fun _ _ _ ↦ isCompact_boxSet _ _)
    (fun k r _ ↦ d.flb_continuousOn k r) (fun k r _ z hz ↦ d.flb_valid k r z hz)
  intro k; rw [← iUnion_uniformSubbox_eq (lx k) (ux k) hM (hlx k)]
  exact iUnion_subset fun r ↦ subset_biUnion_of_mem
    (u := fun r ↦ boxSet (uniformSubbox (lx k) (ux k) M r).1 (uniformSubbox (lx k) (ux k) M r).2)
    (Finset.mem_univ r)

end AlgorithmState

/-! ### 3. Core Trace Invariants -/

section TraceInvariants

private theorem prefix_append_singleton_cases {α : Type*} {p q : List α} {b : α}
    (h : p <+: q ++ [b]) : p <+: q ∨ p = q ++ [b] := by
  obtain ⟨t, ht⟩ := h; cases t using List.reverseRecOn with
  | nil => right; simpa using ht
  | append_singleton t' c =>
    have hd := congrArg List.dropLast
      (by simpa [← List.append_assoc] using ht : (p ++ t') ++ [c] = q ++ [b])
    simp only [List.dropLast_concat] at hd; exact Or.inl ⟨t', hd⟩

section
variable {ds K : ℕ} {P : PartiallySeparableObj ds K}
  {S₀ : BoxBounds (Fin ds)} {lx ux : (k : Fin K) → Fin (P.dk k) → ℝ}
  {M₀ : ℕ} {γ : ℝ} {L_M : ℕ} {ε : ℝ} (T : ValidAlgoTrace P S₀ lx ux M₀ γ L_M ε)

/-- Every active node domain in `T.tr t` is contained in the root coupling box `S₀`. -/
theorem active_bounds_subset :
    ∀ t : ℕ, ∀ q ∈ (T.tr t).active, boxSet q.bounds.l q.bounds.u ⊆ boxSet S₀.l S₀.u := by
  intro t; induction t with
  | zero =>
    intro q hq; rw [T.init_eq, AlgoState.init_active, Finset.mem_singleton] at hq; subst hq; rfl
  | succ t ih =>
    intro q hq; by_cases ht : terminated ε (T.tr t)
    · rw [T.terminated_fixed t ht] at hq; exact ih q hq
    · rcases (T.stepData t ht).active_cases hq with ⟨hq', -⟩ | ⟨b, rfl⟩
      · exact ih q hq'
      · exact (boxSet_subset_bisect _ _ b).trans (ih _ (T.stepData t ht).selected_mem)

/-- Prefix-freeness of binary paths within `(T.tr t).active`. -/
theorem active_prefix_free : ∀ t : ℕ, ∀ p₁ ∈ (T.tr t).active, ∀ p₂ ∈ (T.tr t).active,
    p₁.path <+: p₂.path → p₁ = p₂ := by
  intro t; induction t with
  | zero =>
    intro p₁ hp₁ p₂ hp₂ _; rw [T.init_eq, AlgoState.init_active, Finset.mem_singleton] at hp₁ hp₂
    exact hp₁.trans hp₂.symm
  | succ t ih =>
    intro p₁ hp₁ p₂ hp₂ hpref; by_cases ht : terminated ε (T.tr t)
    · rw [T.terminated_fixed t ht] at hp₁ hp₂; exact ih p₁ hp₁ p₂ hp₂ hpref
    · let d := T.stepData t ht
      rcases d.active_cases hp₁ with ⟨hq₁, hne₁⟩ | ⟨b₁, rfl⟩ <;>
        rcases d.active_cases hp₂ with ⟨hq₂, hne₂⟩ | ⟨b₂, rfl⟩
      · exact ih p₁ hq₁ p₂ hq₂ hpref
      · simp only [OuterNode.child_path] at hpref
        rcases prefix_append_singleton_cases hpref with h | heq
        · exact absurd (ih p₁ hq₁ d.selected d.selected_mem h) hne₁
        · exact absurd (ih d.selected d.selected_mem p₁ hq₁
            (heq.symm ▸ List.prefix_append _ [b₂])).symm hne₁
      · simp only [OuterNode.child_path] at hpref
        exact absurd (ih d.selected d.selected_mem p₂ hq₂
          ((List.prefix_append _ [b₁]).trans hpref)).symm hne₂
      · simp only [OuterNode.child_path] at hpref; have hb := hpref.eq_of_length (by simp)
        simp only [List.append_cancel_left_eq, List.cons.injEq, and_true] at hb; subst hb; rfl

/-- Distinct active nodes at any time `t` have distinct binary paths. -/
theorem path_unique : ∀ t : ℕ, ∀ p₁ ∈ (T.tr t).active, ∀ p₂ ∈ (T.tr t).active,
    p₁.path = p₂.path → p₁ = p₂ :=
  fun t p₁ hp₁ p₂ hp₂ h ↦ active_prefix_free T t p₁ hp₁ p₂ hp₂ (h ▸ List.prefix_rfl)

private theorem active_descendant_of_le {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    ∀ p ∈ (T.tr t₂).active, ∃ q ∈ (T.tr t₁).active, q.path <+: p.path := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht; clear ht; induction k with
  | zero => intro p hp; exact ⟨p, hp, List.prefix_rfl⟩
  | succ k ih =>
    intro p hp; rw [← Nat.add_assoc] at hp
    by_cases hterm : terminated ε (T.tr (t₁ + k))
    · rw [T.terminated_fixed (t₁ + k) hterm] at hp; exact ih p hp
    · let d := T.stepData (t₁ + k) hterm
      rcases d.active_cases hp with ⟨hq', -⟩ | ⟨b, rfl⟩
      · exact ih p hq'
      · obtain ⟨q₀, hq₀, hpref⟩ := ih d.selected d.selected_mem
        exact ⟨q₀, hq₀, hpref.trans (by simp)⟩

/-- Any node selected at a non-terminated step `t₀` never reappears at any later time `t > t₀`. -/
theorem removed_never_reappears {t₀ : ℕ} (h₀ : ¬ terminated ε (T.tr t₀))
    {t : ℕ} (ht : t₀ < t) {p : OuterNode ds} (hp : p ∈ (T.tr t).active) :
    p.path ≠ (T.stepData t₀ h₀).selected.path := by
  let d := T.stepData t₀ h₀
  obtain ⟨q₁, hq₁, hpref⟩ := active_descendant_of_le T ht p hp; intro heq
  rcases d.active_cases hq₁ with ⟨hq', hne'⟩ | ⟨b, rfl⟩
  · exact hne' (active_prefix_free T t₀ q₁ hq' d.selected d.selected_mem (heq ▸ hpref))
  · have hlen := (heq ▸ hpref).length_le
    simp only [OuterNode.child_path, List.length_append, List.length_singleton] at hlen
    dsimp only [d] at hlen; omega

theorem selected_not_mem_active_of_lt {t₀ : ℕ} (h₀ : ¬ terminated ε (T.tr t₀))
    {t : ℕ} (ht : t₀ < t) : (T.stepData t₀ h₀).selected ∉ (T.tr t).active :=
  fun hmem ↦ removed_never_reappears T h₀ ht hmem rfl

theorem selected_path_injective (hnonterm : ∀ t : ℕ, ¬ terminated ε (T.tr t)) :
    Function.Injective (fun t ↦ (T.stepData t (hnonterm t)).selected.path) := by
  intro t₁ t₂ heq; rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
  · exact absurd heq.symm
      (removed_never_reappears T (hnonterm t₁) hlt (T.stepData t₂ (hnonterm t₂)).selected_mem)
  · rfl
  · exact absurd heq
      (removed_never_reappears T (hnonterm t₂) hgt (T.stepData t₁ (hnonterm t₁)).selected_mem)

/-- Every active node at `1 ≤ t` was created and inserted into `(T.tr (t' + 1)).active` at some
earlier step `t' < t`. -/
theorem exists_created_step_of_active : ∀ t : ℕ, 1 ≤ t → ∀ q ∈ (T.tr t).active,
    ∃ (t' : ℕ) (ht' : ¬ terminated ε (T.tr t')) (b : Bool), t' < t ∧
      q ∈ (T.tr (t' + 1)).active ∧
      q = (T.stepData t' ht').selected.child (T.stepData t' ht').splitCoord b
        (stepNodeLB P lx ux (partitionResolution M₀ γ L_M (T.stepData t' ht').selected.level)
          (T.stepData t' ht').selected (T.stepData t' ht').flb) := by
  intro t ht; induction t with
  | zero => omega
  | succ t ih =>
    intro q hq; by_cases hterm : terminated ε (T.tr t)
    · rw [T.terminated_fixed t hterm] at hq
      have ht0 : 1 ≤ t := by
        cases t
        · exact absurd (T.init_eq ▸ hterm) (not_terminated_init P S₀ ε)
        · omega
      obtain ⟨t', ht', b, hlt, hmem, hq_eq⟩ := ih ht0 q hq
      exact ⟨t', ht', b, Nat.lt_succ_of_lt hlt, hmem, hq_eq⟩
    · let d := T.stepData t hterm
      rcases d.active_cases hq with ⟨hq', hne'⟩ | ⟨b, rfl⟩
      · have ht0 : 1 ≤ t := by
          cases t
          · have hsel : d.selected ∈ (AlgoState.init P S₀).active := T.init_eq ▸ d.selected_mem
            rw [T.init_eq, AlgoState.init_active, Finset.mem_singleton] at hq'
            rw [AlgoState.init_active, Finset.mem_singleton] at hsel
            exact absurd (hq'.trans hsel.symm) hne'
          · omega
        obtain ⟨t'', ht'', b, hlt, hmem, hq_eq⟩ := ih ht0 q hq'
        exact ⟨t'', ht'', b, Nat.lt_succ_of_lt hlt, hmem, hq_eq⟩
      · exact ⟨t, hterm, b, Nat.lt_succ_self t, hq, rfl⟩

/-- For `1 ≤ t`, every active node has non-empty path and a finite real lower bound. -/
theorem active_pos_lb_finite {t : ℕ} (ht : 1 ≤ t) {q : OuterNode ds} (hq : q ∈ (T.tr t).active) :
    q.path ≠ [] ∧ ∃ r : ℝ, q.lb = (r : WithBot ℝ) := by
  obtain ⟨_, _, _, _, _, rfl⟩ := exists_created_step_of_active T t ht q hq; exact ⟨by simp, _, rfl⟩

/-- Whenever `(T.tr t).active` is nonempty, `(T.tr t).lbStar` equals the minimum of `q.lb` over
`(T.tr t).active`. -/
theorem lbStar_eq_inf' : ∀ t : ℕ, ∀ hne : (T.tr t).active.Nonempty,
    (T.tr t).lbStar = (T.tr t).active.inf' hne (fun q ↦ q.lb) := by
  intro t; induction t with
  | zero => intro hne; simp [T.init_eq]
  | succ t ih =>
    intro hne; by_cases hterm : terminated ε (T.tr t)
    · have heq := T.terminated_fixed t hterm
      exact (congrArg AlgoState.lbStar heq).trans
        ((ih (heq ▸ hne)).trans (inf'_eq_of_state_eq heq.symm (heq ▸ hne)))
    · exact (T.stepData t hterm).lbStar_of_nonempty hne

theorem lbStar_finite_of_pos_nonempty {t : ℕ} (ht : 1 ≤ t) (hne : (T.tr t).active.Nonempty) :
    (T.tr t).lbStar = ((T.tr t).lbReal : WithBot ℝ) := by
  obtain ⟨q, hq, hmin⟩ := Finset.exists_mem_eq_inf' hne (fun p : OuterNode ds ↦ p.lb)
  obtain ⟨-, r, hr⟩ := active_pos_lb_finite T ht hq
  have hlb : (T.tr t).lbStar = (r : WithBot ℝ) := by rw [lbStar_eq_inf' T t hne, hmin, hr]
  rw [AlgoState.lbReal_coe hlb, hlb]

/-- Antitonicity of `ubStar` along the execution trace. -/
theorem ubStar_antitone : Antitone (fun t ↦ (T.tr t).ubStar) := by
  refine antitone_nat_of_succ_le fun t ↦ ?_; by_cases hterm : terminated ε (T.tr t)
  · rw [T.terminated_fixed t hterm]
  · exact (T.stepData t hterm).ubStar_eq ▸ min_le_right _ _

/-- At every step `1 ≤ t`, an incumbent has been found. -/
theorem incumbent_isSome_of_pos :
    ∀ t : ℕ, 1 ≤ t → ∃ s x, (T.tr t).incumbent = some (s, x) := by
  intro t ht; induction t with
  | zero => omega
  | succ t ih =>
    rcases t with _ | t
    · let d := T.stepData 0 (T.init_eq ▸ not_terminated_init P S₀ ε)
      have hub0 : (T.tr 0).ubStar = ⊤ := (congrArg AlgoState.ubStar T.init_eq).trans rfl
      refine ⟨d.sCand, d.xCand, ?_⟩; rw [d.incumbent_eq]; dsimp only
      split_ifs with hlt
      · rfl
      · exact absurd (hub0 ▸ WithTop.coe_lt_top _) hlt
    · by_cases hterm : terminated ε (T.tr (t + 1))
      · rw [T.terminated_fixed (t + 1) hterm]; exact ih (by omega)
      · let d := T.stepData (t + 1) hterm; obtain ⟨s, x, hinc⟩ := ih (by omega)
        by_cases hlt : (P.eval d.sCand d.xCand : WithTop ℝ) < (T.tr (t + 1)).ubStar
        · exact ⟨d.sCand, d.xCand, by rw [d.incumbent_eq]; dsimp only; split_ifs; rfl⟩
        · exact ⟨s, x, by rw [d.incumbent_eq]; dsimp only; split_ifs; exact hinc⟩

/-- Feasibility and optimality-bound invariants of the incumbent `(s, x)`. -/
theorem incumbent_feasible (hlx : ∀ k : Fin K, ∀ j : Fin (P.dk k), lx k j ≤ ux k j)
    (hcont : ∀ k : Fin K, ContinuousOn (P.blockFun k)
      (boxProd (P.blockCouplingBox k S₀.l S₀.u) (boxSet (lx k) (ux k)))) :
    ∀ t : ℕ, ∀ s x, (T.tr t).incumbent = some (s, x) →
      s ∈ boxSet S₀.l S₀.u ∧ (∀ k : Fin K, x k ∈ boxSet (lx k) (ux k)) ∧
      (T.tr t).ubStar = (P.eval s x : WithTop ℝ) ∧
      (globalMinVal P S₀ lx ux : WithTop ℝ) ≤ (T.tr t).ubStar := by
  intro t; induction t with
  | zero => intro s x hinc; rw [T.init_eq, AlgoState.init_incumbent] at hinc; contradiction
  | succ t ih =>
    intro s x hinc; by_cases hterm : terminated ε (T.tr t)
    · rw [T.terminated_fixed t hterm] at hinc ⊢; exact ih s x hinc
    · let d := T.stepData t hterm; rw [d.incumbent_eq] at hinc; dsimp only at hinc
      split_ifs at hinc with hlt
      · obtain ⟨hs_eq, hx_eq⟩ := Prod.mk.inj (Option.some.inj hinc)
        have hs := active_bounds_subset T t d.selected d.selected_mem (hs_eq ▸ d.sCand_mem)
        have hub : (T.tr (t + 1)).ubStar = (P.eval s x : WithTop ℝ) := by
          rw [d.ubStar_eq, min_eq_left hlt.le, hs_eq, hx_eq]
        exact ⟨hs, fun k ↦ hx_eq ▸ d.xCand_mem k, hub, hub ▸ WithTop.coe_le_coe.mpr
          (globalMinVal_le_eval P S₀ lx ux hlx hcont hs (fun k ↦ hx_eq ▸ d.xCand_mem k))⟩
      · obtain ⟨hs, hx, hub_old, hf_le⟩ := ih s x hinc
        have hub : (T.tr (t + 1)).ubStar = (P.eval s x : WithTop ℝ) := by
          rw [d.ubStar_eq, min_eq_right (le_of_not_gt hlt), hub_old]
        exact ⟨hs, hx, hub, hub.symm ▸ (hub_old ▸ hf_le)⟩

theorem ubStar_finite_of_pos (hlx : ∀ k : Fin K, ∀ j : Fin (P.dk k), lx k j ≤ ux k j)
    (hcont : ∀ k : Fin K, ContinuousOn (P.blockFun k)
      (boxProd (P.blockCouplingBox k S₀.l S₀.u) (boxSet (lx k) (ux k))))
    {t : ℕ} (ht : 1 ≤ t) : (T.tr t).ubStar = ((T.tr t).ubReal : WithTop ℝ) := by
  obtain ⟨s, x, hinc⟩ := incumbent_isSome_of_pos T t ht
  obtain ⟨-, -, hub, -⟩ := incumbent_feasible T hlx hcont t s x hinc
  rw [AlgoState.ubReal_coe hub, hub]

theorem ubReal_antitone_of_pos (hlx : ∀ k : Fin K, ∀ j : Fin (P.dk k), lx k j ≤ ux k j)
    (hcont : ∀ k : Fin K, ContinuousOn (P.blockFun k)
      (boxProd (P.blockCouplingBox k S₀.l S₀.u) (boxSet (lx k) (ux k))))
    {t₁ t₂ : ℕ} (ht₁ : 1 ≤ t₁) (hle : t₁ ≤ t₂) : (T.tr t₂).ubReal ≤ (T.tr t₁).ubReal := by
  have h := ubStar_antitone T hle; dsimp only at h
  rw [ubStar_finite_of_pos T hlx hcont ht₁, ubStar_finite_of_pos T hlx hcont (ht₁.trans hle)] at h
  exact WithTop.coe_le_coe.mp h

/-- Global minimizer dichotomy: at every time `t` and for any global minimizer `(sOpt, xOpt)`,
either some active node contains `sOpt` with inherited lower bound at most `f^*`, or the global
upper bound already attains `f^*`. -/
theorem global_minimizer_dichotomy (hM₀ : 1 ≤ M₀) (hγ : 1 < γ)
    (hlx : ∀ k : Fin K, ∀ j : Fin (P.dk k), lx k j ≤ ux k j)
    (hcont : ∀ k : Fin K, ContinuousOn (P.blockFun k)
      (boxProd (P.blockCouplingBox k S₀.l S₀.u) (boxSet (lx k) (ux k))))
    {sOpt : EuclideanSpace ℝ (Fin ds)} {xOpt : (k : Fin K) → EuclideanSpace ℝ (Fin (P.dk k))}
    (hsOpt : sOpt ∈ boxSet S₀.l S₀.u) (hxOpt : ∀ k : Fin K, xOpt k ∈ boxSet (lx k) (ux k))
    (hfOpt : P.eval sOpt xOpt = globalMinVal P S₀ lx ux) : ∀ t : ℕ,
    (∃ q ∈ (T.tr t).active,
      sOpt ∈ boxSet q.bounds.l q.bounds.u ∧ q.lb ≤ (globalMinVal P S₀ lx ux : WithBot ℝ)) ∨
    (T.tr t).ubStar = (globalMinVal P S₀ lx ux : WithTop ℝ) := by
  intro t; induction t with
  | zero =>
    left; exact ⟨⟨[], S₀, ⊥⟩, by rw [T.init_eq, AlgoState.init_active, Finset.mem_singleton],
      hsOpt, bot_le⟩
  | succ t ih =>
    rcases ih with ⟨q, hq, hs_q, hlb_q⟩ | hub_eq
    · by_cases hterm : terminated ε (T.tr t)
      · left; rw [T.terminated_fixed t hterm]; exact ⟨q, hq, hs_q, hlb_q⟩
      · let d := T.stepData t hterm; by_cases hsel : d.selected = q
        · have hnodeLB : d.nodeLB ≤ globalMinVal P S₀ lx ux := by
            rw [← hfOpt]; exact stepNodeLB_le_eval hM₀ hγ hlx d (hsel ▸ hs_q) hxOpt
          have hge_f : (globalMinVal P S₀ lx ux : WithTop ℝ) ≤ (T.tr (t + 1)).ubStar := by
            obtain ⟨s, x, hinc⟩ := incumbent_isSome_of_pos T (t + 1) (Nat.succ_le_succ t.zero_le)
            exact (incumbent_feasible T hlx hcont (t + 1) s x hinc).2.2.2
          by_cases hprune : (d.nodeLB : WithTop ℝ) ≥ (T.tr (t + 1)).ubStar
          · right; exact le_antisymm (hprune.trans (WithTop.coe_le_coe.mpr hnodeLB)) hge_f
          · left; have hmem := hsel ▸ hs_q
            rw [boxSet_eq_bisect_union d.selected.bounds d.splitCoord] at hmem
            rcases hmem with hsB | hsB <;>
              exact ⟨_, d.branch_mem hprune, hsB, WithBot.coe_le_coe.mpr hnodeLB⟩
        · left; exact ⟨q, d.erase_mem hq (Ne.symm hsel), hs_q, hlb_q⟩
    · right; have hanti := ubStar_antitone T (Nat.le_succ t); dsimp only at hanti
      rw [hub_eq] at hanti
      obtain ⟨s, x, hinc⟩ := incumbent_isSome_of_pos T (t + 1) (Nat.succ_le_succ t.zero_le)
      exact le_antisymm hanti (incumbent_feasible T hlx hcont (t + 1) s x hinc).2.2.2

/-- When `0 ≤ ε` and the algorithm has not terminated at step `t ≥ 1`, `LB^* ≤ f^*`. -/
theorem lbStar_le_globalMinVal_of_not_terminated (hM₀ : 1 ≤ M₀) (hγ : 1 < γ)
    (hlx : ∀ k : Fin K, ∀ j : Fin (P.dk k), lx k j ≤ ux k j)
    (hcont : ∀ k : Fin K, ContinuousOn (P.blockFun k)
      (boxProd (P.blockCouplingBox k S₀.l S₀.u) (boxSet (lx k) (ux k))))
    (hε : 0 ≤ ε) {t : ℕ} (ht : 1 ≤ t) (hnot : ¬ terminated ε (T.tr t)) :
    (T.tr t).lbStar ≤ (globalMinVal P S₀ lx ux : WithBot ℝ) := by
  have hne : (T.tr t).active.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h ↦ hnot (Or.inl h)
  obtain ⟨sOpt, hsOpt, xOpt, hxOpt, hfOpt⟩ := exists_globalMinVal_minimizer P S₀ lx ux hlx hcont
  rcases global_minimizer_dichotomy T hM₀ hγ hlx hcont hsOpt hxOpt hfOpt t with
    ⟨q, hq, -, hlb⟩ | hub
  · exact (lbStar_eq_inf' T t hne ▸ Finset.inf'_le (fun p : OuterNode ds ↦ p.lb) hq).trans hlb
  · have hlb_fin := lbStar_finite_of_pos_nonempty T ht hne
    rw [hlb_fin, WithBot.coe_le_coe]; by_contra hlt
    exact hnot (Or.inr ⟨globalMinVal P S₀ lx ux, (T.tr t).lbReal, hub, hlb_fin,
      by linarith [lt_of_not_ge hlt]⟩)
end

end TraceInvariants

end Papers.arxiv_2610_20539
