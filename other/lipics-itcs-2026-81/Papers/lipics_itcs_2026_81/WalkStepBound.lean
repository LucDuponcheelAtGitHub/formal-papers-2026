module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Itsykson and Alexander Knop,
   "Supercritical Tradeoff Between Size and Depth for Resolution over Parities",
   lipics-itcs-2026-81, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2026.81. Original paper copyright
   (c) the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2026_81.ResXor
public import Papers.lipics_itcs_2026_81.Closure
public import Papers.lipics_itcs_2026_81.AmortizedClosure
public import Papers.lipics_itcs_2026_81.Stifling
public import Papers.lipics_itcs_2026_81.Games
public import Papers.lipics_itcs_2026_81.WidthDepthGames
public import Papers.lipics_itcs_2026_81.AffineStifling
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases

/-!
# Walk Paths and Single-Step Black-Coin Survival Bound

Support module for Section 5 (`Theorem 24`) of `lipics-itcs-2026-81`:
* `WeightedPath` and `walkResult` properties (`walkResult_eval_false`, `walkResult_length_le`,
  `walkResult_weightedPath`, `walkResult_not_axiom_implies_length_eq`,
  `walkResult_not_axiom_of_proper`).
* Safe-basis affine parametrization and `solFiber_step_bound` via `affine_blackCoins_count`.
-/

public section

namespace Papers.lipics_itcs_2026_81

open Cslib.Logic.PL

private theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

/-! ### Weighted Walk and Paths in a `Res(⊕)` Refutation -/

section WalkSection

variable {V : Type*} [DecidableEq V]

/-- Weighted path of resolution length `d` from line `i` down to premise `j` in a `Res(⊕)`
proof (`weaken` has weight `0`, `resolve` has weight `1`). -/
inductive WeightedPath {φ : CNF V} (p : ResXorProof φ) :
    ℕ → Fin p.size → Fin p.size → Prop
  | refl (i : Fin p.size) : WeightedPath p 0 i i
  | weaken {d : ℕ} {i i₁ j : Fin p.size} :
      p.rule i = .weaken i₁.1 → WeightedPath p d i₁ j → WeightedPath p d i j
  | resolve_left {d : ℕ} {i i₁ i₂ j : Fin p.size} {f : LinearForm V} {a : ZMod 2} :
      p.rule i = .resolve i₁.1 i₂.1 f a → WeightedPath p d i₁ j → WeightedPath p (d + 1) i j
  | resolve_right {d : ℕ} {i i₁ i₂ j : Fin p.size} {f : LinearForm V} {a : ZMod 2} :
      p.rule i = .resolve i₁.1 i₂.1 f a → WeightedPath p d i₂ j → WeightedPath p (d + 1) i j

theorem WeightedPath.trans {φ : CNF V} {p : ResXorProof φ} {d₁ d₂ : ℕ} {i j k : Fin p.size}
    (h₁ : WeightedPath p d₁ i j) (h₂ : WeightedPath p d₂ j k) :
    WeightedPath p (d₁ + d₂) i k := by
  induction h₁ with
  | refl _ => simpa using h₂
  | weaken hr _ ih => exact WeightedPath.weaken hr (ih h₂)
  | resolve_left hr _ ih =>
    simpa [Nat.add_right_comm] using WeightedPath.resolve_left hr (ih h₂)
  | resolve_right hr _ ih =>
    simpa [Nat.add_right_comm] using WeightedPath.resolve_right hr (ih h₂)

theorem WeightedPath.nodeDepth_add_le {φ : CNF V} {p : ResXorProof φ} {d : ℕ} {i j : Fin p.size}
    (h : WeightedPath p d i j) : p.nodeDepth j.1 + d ≤ p.nodeDepth i.1 := by
  induction h with
  | refl _ => simp
  | weaken hr _ ih =>
    rw [ResXorProof.nodeDepth_weaken hr]
    exact ih
  | @resolve_left _ i i₁ i₂ _ _ _ hr _ ih =>
    rw [ResXorProof.nodeDepth_resolve hr]
    have hle : p.nodeDepth i₁.1 ≤ max (p.nodeDepth i₁.1) (p.nodeDepth i₂.1) := le_max_left _ _
    omega
  | @resolve_right _ i i₁ i₂ _ _ _ hr _ ih =>
    rw [ResXorProof.nodeDepth_resolve hr]
    have hle : p.nodeDepth i₂.1 ≤ max (p.nodeDepth i₁.1) (p.nodeDepth i₂.1) := le_max_right _ _
    omega

/-- Deterministic `(Π, C₀, σ, t)`-walk returning `(endingLine, resolutionPivotForms)`. -/
@[expose] noncomputable def walkResult {φ : CNF V} (p : ResXorProof φ)
    (i : Fin p.size) (t : ℕ) (σ : V → ZMod 2) : Fin p.size × List (LinearForm V) :=
  if ht : t = 0 then
    match hr : p.rule i with
    | .axiomClause _ => (i, [])
    | .resolve _ _ _ _ => (i, [])
    | .weaken i₁ =>
      have hi₁ : i₁ < i.1 := by
        have hv := p.valid i
        rw [hr] at hv
        exact hv.1
      walkResult p ⟨i₁, lt_trans hi₁ i.2⟩ 0 σ
  else
    match hr : p.rule i with
    | .axiomClause _ => (i, [])
    | .weaken i₁ =>
      have hi₁ : i₁ < i.1 := by
        have hv := p.valid i
        rw [hr] at hv
        exact hv.1
      walkResult p ⟨i₁, lt_trans hi₁ i.2⟩ t σ
    | .resolve i₁ i₂ f a =>
      have hv := p.valid i
      have hi₁ : i₁ < i.1 := by rw [hr] at hv; exact hv.1
      have hi₂ : i₂ < i.1 := by rw [hr] at hv; exact hv.2.1
      let nextIdx : Fin p.size :=
        if f.eval σ = a + 1 then ⟨i₁, lt_trans hi₁ i.2⟩ else ⟨i₂, lt_trans hi₂ i.2⟩
      let res := walkResult p nextIdx (t - 1) σ
      (res.1, f :: res.2)
termination_by (t, i.1)
decreasing_by
  all_goals
    first
    | (try subst ht); exact Prod.Lex.right _ hi₁
    | exact Prod.Lex.left _ _ (Nat.sub_lt (Nat.pos_of_ne_zero ht) Nat.zero_lt_one)

theorem walkResult_axiom {φ : CNF V} (p : ResXorProof φ)
    (i : Fin p.size) (t : ℕ) (σ : V → ZMod 2) {c : Clause V}
    (hr : p.rule i = .axiomClause c) : walkResult p i t σ = (i, []) := by
  have _ : p.rule i = .axiomClause c := hr
  rw [walkResult]
  split_ifs
  · split <;> simp_all
  · split <;> simp_all

theorem walkResult_resolve_zero {φ : CNF V} (p : ResXorProof φ)
    (i : Fin p.size) (σ : V → ZMod 2) {i₁ i₂ : ℕ} {f : LinearForm V} {a : ZMod 2}
    (hr : p.rule i = .resolve i₁ i₂ f a) : walkResult p i 0 σ = (i, []) := by
  have _ : p.rule i = .resolve i₁ i₂ f a := hr
  rw [walkResult, dite_eq_left_of_eq_true (eq_true rfl)]
  split <;> simp_all

theorem walkResult_weaken {φ : CNF V} (p : ResXorProof φ)
    (i : Fin p.size) (t : ℕ) (σ : V → ZMod 2) {i₁ : ℕ}
    (hr : p.rule i = .weaken i₁)
    (hi₁ : i₁ < i.1 := by have hv := p.valid i; rw [hr] at hv; exact hv.1) :
    walkResult p i t σ = walkResult p ⟨i₁, lt_trans hi₁ i.2⟩ t σ := by
  rw [walkResult]
  split_ifs with ht
  · subst ht
    split <;> simp_all
  · split <;> simp_all

theorem walkResult_resolve_succ {φ : CNF V} (p : ResXorProof φ)
    (i : Fin p.size) {t : ℕ} (ht : t ≠ 0) (σ : V → ZMod 2)
    {i₁ i₂ : ℕ} {f : LinearForm V} {a : ZMod 2}
    (hr : p.rule i = .resolve i₁ i₂ f a)
    (hi₁ : i₁ < i.1 := by have hv := p.valid i; rw [hr] at hv; exact hv.1)
    (hi₂ : i₂ < i.1 := by have hv := p.valid i; rw [hr] at hv; exact hv.2.1) :
    walkResult p i t σ =
      let nextIdx : Fin p.size :=
        if f.eval σ = a + 1 then ⟨i₁, lt_trans hi₁ i.2⟩ else ⟨i₂, lt_trans hi₂ i.2⟩
      let res := walkResult p nextIdx (t - 1) σ
      (res.1, f :: res.2) := by
  rw [walkResult, dite_eq_right_of_eq_false (eq_false ht)]
  split
  · simp_all
  · simp_all
  · next i₁' i₂' f' a' heq =>
    have heq' : ResXorRule.resolve i₁ i₂ f a = ResXorRule.resolve i₁' i₂' f' a' :=
      hr.symm.trans heq
    cases heq'
    rfl

private theorem walkResult_rec {φ : CNF V} (p : ResXorProof φ) (σ : V → ZMod 2)
    (P : Fin p.size → ℕ → Fin p.size × List (LinearForm V) → Prop)
    (hax : ∀ i t c, p.rule i = .axiomClause c → P i t (i, []))
    (hwk : ∀ i t i₁ (hi₁ : i₁ < i.1), p.rule i = .weaken i₁ →
      P ⟨i₁, lt_trans hi₁ i.2⟩ t (walkResult p ⟨i₁, lt_trans hi₁ i.2⟩ t σ) →
      P i t (walkResult p ⟨i₁, lt_trans hi₁ i.2⟩ t σ))
    (hrz : ∀ i i₁ i₂ f a, p.rule i = .resolve i₁ i₂ f a → P i 0 (i, []))
    (hrs : ∀ i t i₁ i₂ f a (hi₁ : i₁ < i.1) (hi₂ : i₂ < i.1),
      p.rule i = .resolve i₁ i₂ f a → t ≠ 0 →
      P (if f.eval σ = a + 1 then ⟨i₁, lt_trans hi₁ i.2⟩ else ⟨i₂, lt_trans hi₂ i.2⟩) (t - 1)
        (walkResult p
          (if f.eval σ = a + 1 then ⟨i₁, lt_trans hi₁ i.2⟩ else ⟨i₂, lt_trans hi₂ i.2⟩)
          (t - 1) σ) →
      P i t
        ((walkResult p
            (if f.eval σ = a + 1 then ⟨i₁, lt_trans hi₁ i.2⟩ else ⟨i₂, lt_trans hi₂ i.2⟩)
            (t - 1) σ).1,
         f :: (walkResult p
            (if f.eval σ = a + 1 then ⟨i₁, lt_trans hi₁ i.2⟩ else ⟨i₂, lt_trans hi₂ i.2⟩)
            (t - 1) σ).2)) :
    ∀ (i : Fin p.size) (t : ℕ), P i t (walkResult p i t σ) := by
  intro i t
  induction t using Nat.strong_induction_on generalizing i with
  | ind t iht =>
    obtain ⟨n, hni⟩ : ∃ n, i.1 = n := ⟨i.1, rfl⟩
    induction n using Nat.strong_induction_on generalizing i with
    | ind n ihi =>
      have hv := p.valid i
      cases hr : p.rule i with
      | axiomClause c =>
        rw [walkResult_axiom p i t σ hr]
        exact hax i t c hr
      | weaken i₁ =>
        rw [hr] at hv
        rw [walkResult_weaken p i t σ hr hv.1]
        exact hwk i t i₁ hv.1 hr (ihi i₁ (hni ▸ hv.1) ⟨i₁, lt_trans hv.1 i.2⟩ rfl)
      | resolve i₁ i₂ f a =>
        by_cases ht : t = 0
        · subst ht
          rw [walkResult_resolve_zero p i σ hr]
          exact hrz i i₁ i₂ f a hr
        · rw [hr] at hv
          rw [walkResult_resolve_succ p i ht σ hr hv.1 hv.2.1]
          exact hrs i t i₁ i₂ f a hv.1 hv.2.1 hr ht
            (iht (t - 1) (Nat.sub_lt (Nat.pos_of_ne_zero ht) Nat.zero_lt_one) _)

theorem walkResult_eval_false {φ : CNF V} (p : ResXorProof φ)
    (i : Fin p.size) (t : ℕ) (σ : V → ZMod 2)
    (hfalse : (p.clause i).eval σ = false) :
    (p.clause (walkResult p i t σ).1).eval σ = false := by
  refine walkResult_rec p σ
    (fun i _ res => (p.clause i).eval σ = false → (p.clause res.1).eval σ = false)
    (fun i _ c _ hf => hf)
    (fun i _ i₁ hi₁ hr ih hf => by
      have hv := p.valid i; rw [hr] at hv
      refine ih ?_
      cases hev : (p.clause ⟨i₁, lt_trans hi₁ i.2⟩).eval σ with
      | false => rfl
      | true => exact absurd (hv.2.1 σ hev) (by rw [hf]; decide))
    (fun i i₁ i₂ f a _ hf => hf)
    (fun i _ i₁ i₂ f a hi₁ hi₂ hr _ ih hf => by
      have hv := p.valid i; rw [hr] at hv
      have hf' : ((p.clause ⟨i₁, lt_trans hi₁ i.2⟩).resolvent
          (p.clause ⟨i₂, lt_trans hi₂ i.2⟩) f a).eval σ = false := hv.2.2.2.2 ▸ hf
      by_cases hfev : f.eval σ = a + 1
      · simp only [hfev, ↓reduceIte] at ih ⊢
        exact ih (LinearClause.resolvent_eval_false_left hf' hfev)
      · have hfa : f.eval σ = a := by
          rcases zmod2_cases (f.eval σ) with h1 | h1 <;> rcases zmod2_cases a with h2 | h2
          · rw [h1, h2]
          · exfalso; apply hfev; rw [h1, h2]; decide
          · exfalso; apply hfev; rw [h1, h2]; decide
          · rw [h1, h2]
        simp only [hfev, ↓reduceIte] at ih ⊢
        exact ih (LinearClause.resolvent_eval_false_right hf' hfa))
    i t hfalse

theorem walkResult_length_le {φ : CNF V} (p : ResXorProof φ)
    (i : Fin p.size) (t : ℕ) (σ : V → ZMod 2) :
    (walkResult p i t σ).2.length ≤ t :=
  walkResult_rec p σ (fun _ t res => res.2.length ≤ t)
    (fun _ t _ _ => Nat.zero_le t)
    (fun _ _ _ _ _ ih => ih)
    (fun _ _ _ _ _ _ => le_rfl)
    (fun _ t _ _ _ _ _ _ _ ht ih => by dsimp only; rw [List.length_cons]; omega) i t

theorem walkResult_weightedPath {φ : CNF V} (p : ResXorProof φ)
    (i : Fin p.size) (t : ℕ) (σ : V → ZMod 2) :
    WeightedPath p (walkResult p i t σ).2.length i (walkResult p i t σ).1 :=
  walkResult_rec p σ (fun i _ res => WeightedPath p res.2.length i res.1)
    (fun i _ _ _ => WeightedPath.refl i)
    (fun i _ i₁ hi₁ hr ih => WeightedPath.weaken (i₁ := ⟨i₁, lt_trans hi₁ i.2⟩) hr ih)
    (fun i _ _ _ _ _ => WeightedPath.refl i)
    (fun i _ i₁ i₂ f a hi₁ hi₂ hr _ ih => by
      dsimp only
      rw [List.length_cons]
      by_cases hf : f.eval σ = a + 1
      · simp only [hf, ↓reduceIte] at ih ⊢
        exact WeightedPath.resolve_left (i₁ := ⟨i₁, lt_trans hi₁ i.2⟩)
          (i₂ := ⟨i₂, lt_trans hi₂ i.2⟩) hr ih
      · simp only [hf, ↓reduceIte] at ih ⊢
        exact WeightedPath.resolve_right (i₁ := ⟨i₁, lt_trans hi₁ i.2⟩)
          (i₂ := ⟨i₂, lt_trans hi₂ i.2⟩) hr ih)
    i t

theorem walkResult_not_axiom_implies_length_eq {φ : CNF V} (p : ResXorProof φ)
    (i : Fin p.size) (t : ℕ) (σ : V → ZMod 2)
    (hnotax : ∀ c, p.rule (walkResult p i t σ).1 ≠ .axiomClause c) :
    (walkResult p i t σ).2.length = t :=
  walkResult_rec p σ
    (fun _ t res => (∀ c, p.rule res.1 ≠ .axiomClause c) → res.2.length = t)
    (fun _ _ c hr hna => absurd hr (hna c))
    (fun _ _ _ _ _ ih hna => ih hna)
    (fun _ _ _ _ _ _ _ => rfl)
    (fun _ t _ _ _ _ _ _ _ ht ih hna => by dsimp only; rw [List.length_cons]; have := ih hna; omega)
    i t hnotax

theorem walkResult_not_axiom_of_proper [Fintype V] {φ : CNF V} {ℓ : ℕ}
    {g : (Fin ℓ → Bool) → Bool} (hg : IsKStifling g 1)
    {p : ResXorProof (cnfLift φ g)} {i : Fin p.size} {t : ℕ} {σ : (V × Fin ℓ) → ZMod 2}
    (hfalse : (p.clause i).eval σ = false)
    {A : Set (V → Option Bool)} (hA : ProperSet φ A)
    (hmem : fullToPartial (liftAssign g (fun x => zmod2ToBool (σ x)))
      (closure (ℓ := ℓ) ((p.clause (walkResult p i t σ).1).forms :
        Set (LinearForm (V × Fin ℓ)))) ∈ A) :
    ∀ c, p.rule (walkResult p i t σ).1 ≠ .axiomClause c := by
  intro d hd
  let res := walkResult p i t σ
  have hres_false : (p.clause res.1).eval σ = false := walkResult_eval_false p i t σ hfalse
  have hv := p.valid res.1
  rw [hd] at hv
  rcases hv with ⟨hd_mem, hd_eq⟩
  let σ_b : (V × Fin ℓ) → Bool := fun x => zmod2ToBool (σ x)
  have hσ_eq : (fun x => boolToZMod2 (σ_b x)) = σ :=
    funext fun x => boolToZMod2_zmod2ToBool (σ x)
  have hneg : (p.clause res.1).negSystem.eval (fun x => boolToZMod2 (σ_b x)) = true := by
    rw [hσ_eq, LinearClause.negSystem_eval_eq_true_iff]
    exact hres_false
  have hnoF : ∀ c ∈ φ, ∃ l ∈ c,
      l.1 ∈ closure (p.clause res.1).negSystem.formSet → liftAssign g σ_b l.1 = l.2 := by
    intro c hc
    have hnf := hA.no_falsify hmem c hc
    simp only [Clause.FalsifiedBy, not_forall] at hnf
    obtain ⟨l, hl, hnl⟩ := hnf
    refine ⟨l, hl, fun hvCl => ?_⟩
    rw [LinearSystem.formSet_eq_coe_forms, LinearClause.forms_negSystem] at hvCl
    rw [fullToPartial_apply] at hnl
    split_ifs at hnl with hvCl'
    · by_contra hne
      apply hnl
      cases hl2 : l.2 <;> cases hlift : liftAssign g σ_b l.1 <;> simp_all
    · exact absurd hvCl hvCl'
  obtain ⟨σ', hσ'_neg, hσ'_d⟩ := lemma13_satisfiable_lift φ (p.clause res.1).negSystem g hg
    σ_b hneg hnoF d hd_mem
  rw [← clauseToLinear_eval, ← hd_eq] at hσ'_d
  rw [LinearClause.negSystem_eval_eq_true_iff] at hσ'_neg
  rw [hσ'_neg] at hσ'_d
  cases hσ'_d

end WalkSection

/-! ### Single-Step Black-Coin Survival Bound via Safe-Basis Parametrization -/

section StepFiberBound

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem vanishingSub_finrank' (ℓ : ℕ) (S : Finset V) :
    Module.finrank (ZMod 2) ↥(vanishingSub V ℓ S) = (Finset.univ \ S).card * ℓ := by
  let I := Finset.univ \ S
  let e : ↥(vanishingSub V ℓ S) ≃ₗ[ZMod 2] (I × Fin ℓ → ZMod 2) :=
    { toFun := fun δ x => δ.1 (x.1.1, x.2)
      invFun := fun f =>
        ⟨fun x => if hx : x.1 ∈ I then f (⟨x.1, hx⟩, x.2) else 0, fun i hi j => by
          have hnot : i ∉ I := fun h => (Finset.mem_sdiff.1 h).2 hi
          exact dite_eq_right hnot⟩
      left_inv := fun δ => by
        ext ⟨i, j⟩
        by_cases hi : i ∈ I
        · simp [hi]
        · have hiS : i ∈ S := by
            by_contra hns
            exact hi (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hns⟩)
          simp [hi, δ.2 i hiS j]
      right_inv := fun f => by ext ⟨⟨i, hi⟩, j⟩; simp [hi]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [e.finrank_eq, Module.finrank_pi, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]

private noncomputable def safeKernelEquiv {ℓ : ℕ} (F : Set (LinearForm (V × Fin ℓ)))
    (U : Finset V) (A_I : Finset V) (hA_I_sub : A_I ⊆ Finset.univ \ U)
    (j_I : A_I → Fin ℓ)
    (hA_I_ind : LinearIndependent (ZMod 2) (fun a => colVec F (a.1, j_I a)))
    (hA_I_span : Submodule.span (ZMod 2) (Set.range fun a : A_I => colVec F (a.1, j_I a)) =
      (Finset.univ \ U).sup (blockSpan F)) :
    let Pivots := A_I.attach.image fun a => (a.1, j_I a)
    let Free := ((Finset.univ \ U) ×ˢ (Finset.univ : Finset (Fin ℓ))) \ Pivots
    LinearMap.ker ((evalDual F).domRestrict (vanishingSub V ℓ U)) ≃ₗ[ZMod 2] (Free → ZMod 2) := by
  classical
  intro Pivots Free
  let I := Finset.univ \ U
  let K := LinearMap.ker ((evalDual F).domRestrict (vanishingSub V ℓ U))
  let resFree : K →ₗ[ZMod 2] (Free → ZMod 2) :=
    { toFun := fun k x => k.1.1 x.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hPiv_sub : Pivots ⊆ I ×ˢ (Finset.univ : Finset (Fin ℓ)) := by
    intro x hx
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hx
    exact Finset.mem_product.2 ⟨hA_I_sub a.2, Finset.mem_univ _⟩
  have hPiv_card : Pivots.card = A_I.card := by
    rw [Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Prod.fst h)),
      Finset.card_attach]
  have hFree_card : Free.card = I.card * ℓ - A_I.card := by
    rw [Finset.card_sdiff_of_subset hPiv_sub, Finset.card_product, Finset.card_univ,
      Fintype.card_fin, hPiv_card]
  have hres_inj : Function.Injective resFree := by
    rw [injective_iff_map_eq_zero]
    intro k hk
    have hk_free : ∀ x ∈ Free, k.1.1 x = 0 := fun x hx => congrFun hk ⟨x, hx⟩
    have hk_eq : k.1.1 =
        ∑ a ∈ A_I.attach, k.1.1 (a.1, j_I a) • Pi.single (a.1, j_I a) (1 : ZMod 2) := by
      ext ⟨v, j⟩
      rw [Finset.sum_apply]
      by_cases hvU : v ∈ U
      · rw [k.1.2 v hvU j]
        symm
        refine Finset.sum_eq_zero fun a _ => ?_
        have hne : (a.1, j_I a) ≠ (v, j) := fun heq => by
          have h1 : a.1 = v := congrArg Prod.fst heq
          exact (Finset.mem_sdiff.1 (hA_I_sub a.2)).2 (h1 ▸ hvU)
        simp [Pi.single_eq_of_ne hne.symm]
      · have hvI : v ∈ I := Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hvU⟩
        by_cases hpiv : (v, j) ∈ Pivots
        · obtain ⟨a₀, ha₀, heq⟩ := Finset.mem_image.1 hpiv
          have hv_eq : v = a₀.1 := (congrArg Prod.fst heq).symm
          have hj_eq : j = j_I a₀ := (congrArg Prod.snd heq).symm
          symm
          rw [Finset.sum_eq_single a₀]
          · simp [hv_eq, hj_eq]
          · intro a' _ ha'
            have hne : (a'.1, j_I a') ≠ (v, j) := fun h =>
              ha' (Subtype.ext ((congrArg Prod.fst h).trans hv_eq))
            simp [Pi.single_eq_of_ne hne.symm]
          · intro hn; exact absurd ha₀ hn
        · have hxFree : (v, j) ∈ Free :=
            Finset.mem_sdiff.2 ⟨Finset.mem_product.2 ⟨hvI, Finset.mem_univ _⟩, hpiv⟩
          rw [hk_free _ hxFree]
          symm
          refine Finset.sum_eq_zero fun a _ => ?_
          have hne : (a.1, j_I a) ≠ (v, j) := fun heq => hpiv (heq ▸ Finset.mem_image.2
            ⟨a, Finset.mem_attach _ _, rfl⟩)
          simp [Pi.single_eq_of_ne hne.symm]
    have hev0 : evalDual F k.1.1 = 0 := k.2
    have hsum0 : ∑ a ∈ A_I.attach, k.1.1 (a.1, j_I a) • colVec F (a.1, j_I a) = 0 := by
      have h1 : evalDual F k.1.1 = ∑ a ∈ A_I.attach,
          k.1.1 (a.1, j_I a) • evalDual F (Pi.single (a.1, j_I a) (1 : ZMod 2)) := by
        nth_rw 1 [hk_eq]
        rw [map_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [map_smul]
      simp_rw [evalDual_piSingle] at h1
      rw [← h1, hev0]
    have hcoeff0 : ∀ a : A_I, k.1.1 (a.1, j_I a) = 0 := fun a =>
      (linearIndependent_iff'.1 hA_I_ind) Finset.univ (fun b => k.1.1 (b.1, j_I b))
        (by rw [Finset.univ_eq_attach]; exact hsum0) a (Finset.mem_univ _)
    apply Subtype.ext
    apply Subtype.ext
    rw [hk_eq]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [hcoeff0 a, zero_smul]
  let _ : Fintype K := Fintype.ofFinite K
  have hK_dim : Module.finrank (ZMod 2) K = Free.card := by
    have hrk := LinearMap.finrank_range_add_finrank_ker
      ((evalDual F).domRestrict (vanishingSub V ℓ U))
    rw [evalDual_range_vanishingSub F U, vanishingSub_finrank' ℓ U] at hrk
    have hA_I_card : A_I.card = Module.finrank (ZMod 2) ↥(I.sup (blockSpan F)) :=
      calc A_I.card = Fintype.card A_I := (Fintype.card_coe _).symm
        _ = Module.finrank (ZMod 2) ↥(Submodule.span (ZMod 2)
              (Set.range fun a : A_I => colVec F (a.1, j_I a))) :=
            (finrank_span_eq_card hA_I_ind).symm
        _ = Module.finrank (ZMod 2) ↥(I.sup (blockSpan F)) :=
            congrArg (fun M : Submodule (ZMod 2) _ => Module.finrank (ZMod 2) ↥M) hA_I_span
    dsimp only [I] at hrk hA_I_card hFree_card
    change Module.finrank (ZMod 2) ↥((Finset.univ \ U).sup (blockSpan F)) +
      Module.finrank (ZMod 2) K = (Finset.univ \ U).card * ℓ at hrk
    omega
  have hK_card : Fintype.card K = Fintype.card (Free → ZMod 2) := by
    rw [submodule_card_eq_two_pow, hK_dim, Fintype.card_fun, Fintype.card_coe, ZMod.card]
  exact LinearEquiv.ofBijective resFree ((Fintype.bijective_iff_injective_and_card resFree).2
    ⟨hres_inj, hK_card⟩)

private theorem safeKernelEquiv_apply {ℓ : ℕ} {F : Set (LinearForm (V × Fin ℓ))}
    {U : Finset V} {A_I : Finset V} {hA_I_sub : A_I ⊆ Finset.univ \ U}
    {j_I : A_I → Fin ℓ}
    {hA_I_ind : LinearIndependent (ZMod 2) (fun a => colVec F (a.1, j_I a))}
    {hA_I_span : Submodule.span (ZMod 2) (Set.range fun a : A_I => colVec F (a.1, j_I a)) =
      (Finset.univ \ U).sup (blockSpan F)}
    (k : LinearMap.ker ((evalDual F).domRestrict (vanishingSub V ℓ U)))
    (x : ↑(((Finset.univ \ U) ×ˢ (Finset.univ : Finset (Fin ℓ))) \
      (A_I.attach.image fun a => (a.1, j_I a)))) :
    safeKernelEquiv F U A_I hA_I_sub j_I hA_I_ind hA_I_span k x = k.1.1 x.1 := by
  rfl

private theorem safeKernelEquiv_symm_eval_free {ℓ : ℕ} {F : Set (LinearForm (V × Fin ℓ))}
    {U : Finset V} {A_I : Finset V} {hA_I_sub : A_I ⊆ Finset.univ \ U}
    {j_I : A_I → Fin ℓ}
    {hA_I_ind : LinearIndependent (ZMod 2) (fun a => colVec F (a.1, j_I a))}
    {hA_I_span : Submodule.span (ZMod 2) (Set.range fun a : A_I => colVec F (a.1, j_I a)) =
      (Finset.univ \ U).sup (blockSpan F)}
    (t : ↑(((Finset.univ \ U) ×ˢ (Finset.univ : Finset (Fin ℓ))) \
      (A_I.attach.image fun a => (a.1, j_I a))) → ZMod 2)
    (x : ↑(((Finset.univ \ U) ×ˢ (Finset.univ : Finset (Fin ℓ))) \
      (A_I.attach.image fun a => (a.1, j_I a)))) :
    ((safeKernelEquiv F U A_I hA_I_sub j_I hA_I_ind hA_I_span).symm t).1.1 x.1 = t x := by
  have h := congrFun
    ((safeKernelEquiv F U A_I hA_I_sub j_I hA_I_ind hA_I_span).apply_symm_apply t) x
  simpa [safeKernelEquiv_apply] using h

private def stepY (H : LinearDesc V) {k ℓ : ℕ} {freeIdx : Fin k → Finset (Fin ℓ)} :
    List V × (V → ZMod 2) × (V → (BlockCoord k ℓ freeIdx →ₗ[ZMod 2] ZMod 2)) → V →
    List V × (V → ZMod 2) × (V → (BlockCoord k ℓ freeIdx →ₗ[ZMod 2] ZMod 2))
  | (s, yc, yl), v =>
    match H.evalStep s v with
    | none => (s ++ [v], yc, yl)
    | some (h, c) =>
      let yc' := Function.update yc v (h.eval yc + c)
      let yl' := Function.update yl v (∑ z ∈ h.support, h z • yl z)
      (s ++ [v], yc', yl')

omit [Fintype V] in
private theorem foldl_stepY_eq_of_notMem {k ℓ : ℕ} {freeIdx : Fin k → Finset (Fin ℓ)}
    (H : LinearDesc V) (L : List V) (s : List V) (yc : V → ZMod 2)
    (yl : V → (BlockCoord k ℓ freeIdx →ₗ[ZMod 2] ZMod 2)) {x : V} (hx : x ∉ L) :
    (L.foldl (stepY H) (s, yc, yl)).2.1 x = yc x ∧
    (L.foldl (stepY H) (s, yc, yl)).2.2 x = yl x := by
  induction L generalizing s yc yl with
  | nil => exact ⟨rfl, rfl⟩
  | cons v vs ih =>
    have hxv : x ≠ v := fun heq => hx (heq ▸ List.mem_cons_self)
    have hxvs : x ∉ vs := fun h => hx (List.mem_cons_of_mem _ h)
    simp only [List.foldl_cons]
    rcases hev : H.evalStep s v with _ | ⟨h, c⟩
    · dsimp only [stepY]
      rw [hev]
      exact ih _ _ _ hxvs
    · dsimp only [stepY]
      rw [hev]
      have hsub := ih (s ++ [v]) (Function.update yc v (h.eval yc + c))
        (Function.update yl v (∑ z ∈ h.support, h z • yl z)) hxvs
      simpa [Function.update_of_ne hxv] using hsub

/-- Black coins produced while extending a state along `L_new`. -/
@[expose] def blackList (H : LinearDesc V) (st_seen_list : List V) : List V → List V
  | [] => []
  | v :: vs =>
    match H.evalStep st_seen_list v with
    | none => blackList H (st_seen_list ++ [v]) vs
    | some _ => v :: blackList H (st_seen_list ++ [v]) vs

omit [Fintype V] [DecidableEq V] in
theorem blackList_subset (H : LinearDesc V) (s : List V) (L : List V) :
    ∀ v ∈ blackList H s L, v ∈ L := by
  induction L generalizing s with
  | nil => intro v hv; cases hv
  | cons x xs ih =>
    intro v hv
    dsimp only [blackList] at hv
    cases hs : H.evalStep s x with
    | none =>
      rw [hs] at hv
      exact List.mem_cons_of_mem _ (ih (s ++ [x]) v hv)
    | some _ =>
      rw [hs] at hv
      rcases List.mem_cons.1 hv with rfl | hv'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih (s ++ [x]) v hv')

omit [Fintype V] [DecidableEq V] in
theorem blackList_nodup (H : LinearDesc V) (s : List V) (L : List V) (hnd : L.Nodup) :
    (blackList H s L).Nodup := by
  induction L generalizing s with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    dsimp only [blackList]
    cases hs : H.evalStep s x with
    | none => exact ih (s ++ [x]) hnd.2
    | some _ =>
      rw [List.nodup_cons]
      exact ⟨fun hmem => hnd.1 (blackList_subset H (s ++ [x]) xs x hmem),
        ih (s ++ [x]) hnd.2⟩

omit [Fintype V] in
theorem foldl_linearPlayStep_black_eq (H : LinearDesc V) (σ_b : V → Bool)
    (ys : List V) (st' : (V → Option Bool) × List V × ℕ × ℕ × Bool)
    (hynd : ys.Nodup) (hydisj : ∀ v ∈ ys, (st'.1 v).isSome = false) :
    (ys.foldl (linearPlayStep H σ_b) st').2.2.2.1 =
      st'.2.2.2.1 + (blackList H st'.2.1 ys).length := by
  induction ys generalizing st' with
  | nil => simp [blackList]
  | cons y ys' ihys =>
    rw [List.nodup_cons] at hynd
    have hyf := hydisj y List.mem_cons_self
    have hdisj' : ∀ v ∈ ys', ((linearPlayStep H σ_b st' y).1 v).isSome = false := by
      intro v hv
      have hvy : v ≠ y := fun heq => hynd.1 (heq ▸ hv)
      have hv' := hydisj v (List.mem_cons_of_mem _ hv)
      rcases st' with ⟨ρ', s', w', b', ok'⟩
      dsimp only at hv' hyf ⊢; rw [linearPlayStep_eq]
      simp only [hyf, Bool.false_eq_true, ↓reduceIte]
      cases H.evalStep s' y <;> simp [Function.update_of_ne hvy, hv']
    rcases hev' : H.evalStep st'.2.1 y with _ | ⟨hy, cy⟩
    · have hstep : linearPlayStep H σ_b st' y =
          (Function.update st'.1 y (some (σ_b y)), st'.2.1 ++ [y],
            st'.2.2.1 + 1, st'.2.2.2.1, st'.2.2.2.2) := by
        rcases st' with ⟨ρ', s', w', b', ok'⟩
        dsimp only at hyf ⊢; rw [linearPlayStep_eq]
        simp only [hyf, Bool.false_eq_true, ↓reduceIte, hev']
      simp only [List.foldl_cons, blackList, hev']
      rw [ihys _ hynd.2 hdisj', hstep]
    · let bit' := zmod2ToBool (hy.eval (fun v => boolToZMod2 (σ_b v)) + cy)
      have hstep : linearPlayStep H σ_b st' y =
          (Function.update st'.1 y (some bit'), st'.2.1 ++ [y],
            st'.2.2.1 + 1, st'.2.2.2.1 + 1, st'.2.2.2.2 && decide (σ_b y = bit')) := by
        rcases st' with ⟨ρ', s', w', b', ok'⟩
        dsimp only at hyf ⊢; rw [linearPlayStep_eq]
        simp only [hyf, Bool.false_eq_true, ↓reduceIte, hev']; rfl
      simp only [List.foldl_cons, blackList, hev', List.length_cons]
      rw [ihys _ hynd.2 hdisj', hstep]; dsimp only; omega

omit [Fintype V] [DecidableEq V] in
private theorem eval_linearForm_sum (h : LinearForm V) (yc ylt : V → ZMod 2) :
    h.eval (fun z => yc z + ylt z) = h.eval yc + ∑ z ∈ h.support, h z * ylt z := by
  simp only [LinearForm.eval_eq_sum, Finsupp.sum, mul_add, Finset.sum_add_distrib]

omit [Fintype V] in
private theorem foldl_linearPlayStep_false_pres (H : LinearDesc V) (σ_b : V → Bool)
    (L : List V) {st : (V → Option Bool) × List V × ℕ × ℕ × Bool} (hs : st.2.2.2.2 = false) :
    (L.foldl (linearPlayStep H σ_b) st).2.2.2.2 = false := by
  induction L generalizing st with
  | nil => exact hs
  | cons y ys ih =>
    simp only [List.foldl_cons]
    refine ih ?_
    rcases st with ⟨ρ', s', w', b', ok'⟩
    dsimp only at hs ⊢; subst hs
    rw [linearPlayStep_eq]
    split_ifs
    · rfl
    · cases H.evalStep s' y <;> simp

private theorem step_black_count_and_ok_iff (H : LinearDesc V) (σ_b : V → Bool)
    (st : (V → Option Bool) × List V × ℕ × ℕ × Bool) (L_new : List V)
    (hnd : L_new.Nodup) (hdisj : ∀ v ∈ L_new, (st.1 v).isSome = false)
    (hok_st : st.2.2.2.2 = true) (hs_sub : st.2.1.toFinset ⊆ assignDom st.1)
    {k ℓ : ℕ} {freeIdx : Fin k → Finset (Fin ℓ)} (t : BlockCoord k ℓ freeIdx)
    (yc0 : V → ZMod 2) (yl0 : V → (BlockCoord k ℓ freeIdx →ₗ[ZMod 2] ZMod 2))
    (hinit : ∀ z ∈ st.2.1, boolToZMod2 (σ_b z) = yc0 z + yl0 z t)
    (hinit_nB : ∀ z ∈ L_new, z ∉ blackList H st.2.1 L_new →
      boolToZMod2 (σ_b z) = yc0 z + yl0 z t) :
    (L_new.foldl (linearPlayStep H σ_b) st).2.2.2.2 = true ↔
      ∀ v ∈ blackList H st.2.1 L_new, σ_b v =
        zmod2ToBool ((L_new.foldl (stepY H) (st.2.1, yc0, yl0)).2.1 v +
          (L_new.foldl (stepY H) (st.2.1, yc0, yl0)).2.2 v t) := by
  induction L_new generalizing st yc0 yl0 with
  | nil => simp [blackList, hok_st]
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    have hxf : (st.1 x).isSome = false := hdisj x List.mem_cons_self
    have hdisj_xs : ∀ v ∈ xs, ((linearPlayStep H σ_b st x).1 v).isSome = false := by
      intro v hv
      have hvn : v ≠ x := fun heq => hnd.1 (heq ▸ hv)
      have hv_st : (st.1 v).isSome = false := hdisj v (List.mem_cons_of_mem _ hv)
      rcases st with ⟨ρ, s, w, b, ok⟩
      dsimp only at hv_st hxf ⊢
      rw [linearPlayStep_eq]
      simp only [hxf, Bool.false_eq_true, ↓reduceIte]
      cases H.evalStep s x <;> simp [Function.update_of_ne hvn, hv_st]
    have hs_sub' : (linearPlayStep H σ_b st x).2.1.toFinset ⊆
        assignDom (linearPlayStep H σ_b st x).1 := by
      rcases st with ⟨ρ, s, w, b, ok⟩
      dsimp only at hs_sub hxf ⊢
      rw [linearPlayStep_eq]
      simp only [hxf, Bool.false_eq_true, ↓reduceIte]
      cases H.evalStep s x <;>
      · intro z hz
        simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
          Finset.mem_union, Finset.mem_singleton] at hz
        rw [mem_assignDom_iff]
        rcases hz with hz | rfl
        · have hz_dom := mem_assignDom_iff.1 (hs_sub hz)
          by_cases hzx : z = x <;> simp [hzx, hz_dom]
        · simp
    rcases hev : H.evalStep st.2.1 x with _ | ⟨h, c⟩
    · have hbl : blackList H st.2.1 (x :: xs) = blackList H (st.2.1 ++ [x]) xs := by
        simp [blackList, hev]
      have hst1 : linearPlayStep H σ_b st x =
          (Function.update st.1 x (some (σ_b x)), st.2.1 ++ [x], st.2.2.1 + 1, st.2.2.2.1,
            st.2.2.2.2) := by
        rcases st with ⟨ρ, s, w, b, ok⟩
        dsimp only at hxf ⊢; rw [linearPlayStep_eq]
        simp only [hxf, Bool.false_eq_true, ↓reduceIte, hev]
      have hy1 : stepY H (st.2.1, yc0, yl0) x = (st.2.1 ++ [x], yc0, yl0) := by
        simp [stepY, hev]
      have hx_not_B : x ∉ blackList H st.2.1 (x :: xs) := by
        rw [hbl]; exact fun hmem => hnd.1 (blackList_subset H _ xs x hmem)
      have hinit' : ∀ z ∈ (linearPlayStep H σ_b st x).2.1,
          boolToZMod2 (σ_b z) = yc0 z + yl0 z t := by
        intro z hz
        rw [hst1] at hz
        simp only [List.mem_append, List.mem_singleton] at hz
        rcases hz with hz | rfl
        · exact hinit z hz
        · exact hinit_nB z List.mem_cons_self hx_not_B
      have hinit_nB' : ∀ z ∈ xs, z ∉ blackList H (linearPlayStep H σ_b st x).2.1 xs →
          boolToZMod2 (σ_b z) = yc0 z + yl0 z t := by
        intro z hz hznB
        refine hinit_nB z (List.mem_cons_of_mem _ hz) ?_
        rw [hbl]
        rw [hst1] at hznB
        exact hznB
      have hok1 : (linearPlayStep H σ_b st x).2.2.2.2 = true := by rw [hst1]; exact hok_st
      have hih := ih (linearPlayStep H σ_b st x) hnd.2 hdisj_xs hok1 hs_sub' yc0 yl0 hinit'
        hinit_nB'
      have hseen1 : (linearPlayStep H σ_b st x).2.1 = st.2.1 ++ [x] := by rw [hst1]
      rw [hbl]
      simp only [List.foldl_cons, hy1]
      rw [← hseen1]
      exact hih
    · have hbl : blackList H st.2.1 (x :: xs) = x :: blackList H (st.2.1 ++ [x]) xs := by
        simp [blackList, hev]
      let bit := zmod2ToBool (h.eval (fun v => boolToZMod2 (σ_b v)) + c)
      have hst1 : linearPlayStep H σ_b st x =
          (Function.update st.1 x (some bit), st.2.1 ++ [x], st.2.2.1 + 1, st.2.2.2.1 + 1,
            st.2.2.2.2 && decide (σ_b x = bit)) := by
        rcases st with ⟨ρ, s, w, b, ok⟩
        dsimp only at hxf ⊢; rw [linearPlayStep_eq]
        simp only [hxf, Bool.false_eq_true, ↓reduceIte, hev]; rfl
      let yc1 := Function.update yc0 x (h.eval yc0 + c)
      let yl1 := Function.update yl0 x (∑ z ∈ h.support, h z • yl0 z)
      have hy1 : stepY H (st.2.1, yc0, yl0) x = (st.2.1 ++ [x], yc1, yl1) := by
        simp [stepY, hev, yc1, yl1]
      have heval_h : h.eval (fun v => boolToZMod2 (σ_b v)) + c = yc1 x + yl1 x t := by
        have h_eq : h.eval (fun v => boolToZMod2 (σ_b v)) =
            h.eval (fun z => yc0 z + yl0 z t) :=
          LinearForm.eval_congr fun z hz =>
            hinit z (H.support_subset st.2.1 x h c hev z hz)
        rw [h_eq, eval_linearForm_sum]
        simp only [yc1, yl1, Function.update_self, LinearMap.coe_sum, Finset.sum_apply,
          LinearMap.smul_apply, smul_eq_mul]
        ring
      have hbit_eq : bit = zmod2ToBool (yc1 x + yl1 x t) := by
        dsimp only [bit]; rw [heval_h]
      have hyfin_x :
          (xs.foldl (stepY H) (st.2.1 ++ [x], yc1, yl1)).2.1 x +
          (xs.foldl (stepY H) (st.2.1 ++ [x], yc1, yl1)).2.2 x t =
          yc1 x + yl1 x t := by
        have hfold := foldl_stepY_eq_of_notMem H xs (st.2.1 ++ [x]) yc1 yl1 hnd.1
        rw [hfold.1, hfold.2]
      simp only [List.foldl_cons, hy1]
      by_cases hbx : σ_b x = bit
      · have hok1 : (linearPlayStep H σ_b st x).2.2.2.2 = true := by
          rw [hst1]; simp [hok_st, hbx]
        have hinit' : ∀ z ∈ (linearPlayStep H σ_b st x).2.1,
            boolToZMod2 (σ_b z) = yc1 z + yl1 z t := by
          intro z hz
          rw [hst1] at hz
          simp only [List.mem_append, List.mem_singleton] at hz
          rcases hz with hz | rfl
          · have hzx : z ≠ x := fun heq => by
              subst heq
              have hdom := mem_assignDom_iff.1 (hs_sub (List.mem_toFinset.2 hz))
              rw [hdom] at hxf; cases hxf
            simp only [yc1, yl1, Function.update_of_ne hzx]
            exact hinit z hz
          · rw [hbx, hbit_eq, boolToZMod2_zmod2ToBool]
        have hinit_nB' : ∀ z ∈ xs, z ∉ blackList H (linearPlayStep H σ_b st x).2.1 xs →
            boolToZMod2 (σ_b z) = yc1 z + yl1 z t := by
          intro z hz hznB
          have hzx : z ≠ x := fun heq => hnd.1 (heq ▸ hz)
          simp only [yc1, yl1, Function.update_of_ne hzx]
          refine hinit_nB z (List.mem_cons_of_mem _ hz) ?_
          rw [hbl]
          rw [hst1] at hznB
          intro hmem
          rcases List.mem_cons.1 hmem with rfl | hmem'
          · exact hzx rfl
          · exact hznB hmem'
        have hih := ih (linearPlayStep H σ_b st x) hnd.2 hdisj_xs hok1 hs_sub' yc1 yl1 hinit'
          hinit_nB'
        have hseen1 : (linearPlayStep H σ_b st x).2.1 = st.2.1 ++ [x] := by rw [hst1]
        rw [hseen1] at hih
        rw [hih, hbl]
        constructor
        · intro hall v hv
          rcases List.mem_cons.1 hv with rfl | hv'
          · rw [hyfin_x, ← hbit_eq]; exact hbx
          · exact hall v hv'
        · intro hall v hv
          exact hall v (List.mem_cons_of_mem _ hv)
      · have hok1 : (linearPlayStep H σ_b st x).2.2.2.2 = false := by
          rw [hst1]; simp [hok_st, hbx]
        have hfin_false :
            (xs.foldl (linearPlayStep H σ_b) (linearPlayStep H σ_b st x)).2.2.2.2 = false :=
          foldl_linearPlayStep_false_pres H σ_b xs hok1
        rw [hbl]
        constructor
        · intro htr; rw [hfin_false] at htr; cases htr
        · intro hall
          have hx_ok := hall x List.mem_cons_self
          rw [hyfin_x, ← hbit_eq] at hx_ok
          exact absurd hx_ok hbx

private def blockFreeIdx {ℓ : ℕ} (Free : Finset (V × Fin ℓ)) (B_list : List V) :
    Fin B_list.length → Finset (Fin ℓ) :=
  fun i => Finset.univ.filter fun j : Fin ℓ => (B_list[i], j) ∈ Free

private def splitFreeEquiv {ℓ : ℕ} (Free : Finset (V × Fin ℓ)) (B_list : List V)
    (hB_nd : B_list.Nodup) :
    ((Free.filter fun x => x.1 ∉ B_list) → ZMod 2) ×
      BlockCoord B_list.length ℓ (blockFreeIdx Free B_list) ≃ (Free → ZMod 2) :=
  { toFun := fun p x =>
      if hx : x.1.1 ∈ B_list then
        let i : Fin B_list.length := ⟨B_list.idxOf x.1.1, List.idxOf_lt_length_of_mem hx⟩
        p.2 i ⟨x.1.2, by
          simp only [blockFreeIdx, Finset.mem_filter, Finset.mem_univ, true_and, i]
          have hget : B_list[B_list.idxOf x.1.1]'(List.idxOf_lt_length_of_mem hx) = x.1.1 :=
            List.getElem_idxOf _
          change (B_list[B_list.idxOf x.1.1]'(List.idxOf_lt_length_of_mem hx), x.1.2) ∈ Free
          rw [hget]
          exact x.2⟩
      else p.1 ⟨x.1, Finset.mem_filter.2 ⟨x.2, hx⟩⟩
    invFun := fun t =>
      (fun x => t ⟨x.1, (Finset.mem_filter.1 x.2).1⟩,
       fun i j => t ⟨(B_list[i], j.1), (Finset.mem_filter.1 j.2).2⟩)
    left_inv := fun ⟨p1, p2⟩ => by
      refine Prod.ext (funext fun x => ?_) (funext fun i => funext fun j => ?_)
      · have hxn : x.1.1 ∉ B_list := (Finset.mem_filter.1 x.2).2
        simp [hxn]
      · have hm : B_list[i] ∈ B_list := List.getElem_mem i.2
        have hidx : B_list.idxOf B_list[i] = i.1 := hB_nd.idxOf_getElem i.1 i.2
        have heq_idx : (⟨B_list.idxOf B_list[i], List.idxOf_lt_length_of_mem hm⟩ :
            Fin B_list.length) = i := Fin.ext hidx
        have hcongr : ∀ (i₁ i₂ : Fin B_list.length) (_h : i₁ = i₂)
            (j₁ : blockFreeIdx Free B_list i₁) (j₂ : blockFreeIdx Free B_list i₂),
            j₁.1 = j₂.1 → p2 i₁ j₁ = p2 i₂ j₂ := fun i₁ i₂ h j₁ j₂ hj => by
          subst h; exact congrArg (p2 i₁) (Subtype.ext hj)
        simp only [hm, ↓reduceDIte]
        exact hcongr _ i heq_idx _ j rfl
    right_inv := fun t => by
      ext ⟨⟨v, j⟩, hv⟩
      by_cases hvb : v ∈ B_list
      · simp only [hvb, ↓reduceDIte]
        have hget : B_list[B_list.idxOf v]'(List.idxOf_lt_length_of_mem hvb) = v :=
          List.getElem_idxOf _
        have hsub_congr : ∀ (u₁ u₂ : V) (h : u₁ = u₂) (h₁ : (u₁, j) ∈ Free) (h₂ : (u₂, j) ∈ Free),
            t ⟨(u₁, j), h₁⟩ = t ⟨(u₂, j), h₂⟩ := fun u₁ u₂ h h₁ h₂ => by subst h; rfl
        exact hsub_congr _ v hget _ hv
      · simp [hvb] }

omit [Fintype V] in
private theorem splitFreeEquiv_apply_mem_getElem {ℓ : ℕ} (Free : Finset (V × Fin ℓ))
    (B_list : List V) (hB_nd : B_list.Nodup)
    (t_nonB : (Free.filter fun x => x.1 ∉ B_list) → ZMod 2)
    (t_B : BlockCoord B_list.length ℓ (blockFreeIdx Free B_list))
    (i : Fin B_list.length) (j : blockFreeIdx Free B_list i) (hjFree : (B_list[i], j.1) ∈ Free) :
    splitFreeEquiv Free B_list hB_nd (t_nonB, t_B) ⟨(B_list[i], j.1), hjFree⟩ = t_B i j := by
  have hm : B_list[i] ∈ B_list := List.getElem_mem i.2
  have hidx : B_list.idxOf B_list[i] = i.1 := hB_nd.idxOf_getElem i.1 i.2
  have heq_idx : (⟨B_list.idxOf B_list[i], List.idxOf_lt_length_of_mem hm⟩ :
      Fin B_list.length) = i := Fin.ext hidx
  have hcongr : ∀ (i₁ i₂ : Fin B_list.length) (_h : i₁ = i₂)
      (j₁ : blockFreeIdx Free B_list i₁) (j₂ : blockFreeIdx Free B_list i₂),
      j₁.1 = j₂.1 → t_B i₁ j₁ = t_B i₂ j₂ := fun i₁ i₂ h j₁ j₂ hj => by
    subst h; exact congrArg (t_B i₁) (Subtype.ext hj)
  dsimp only [splitFreeEquiv, Equiv.coe_fn_mk]
  simp only [hm, ↓reduceDIte]
  exact hcongr _ i heq_idx _ j rfl

omit [Fintype V] in
private theorem splitFreeEquiv_apply_notMem {ℓ : ℕ} (Free : Finset (V × Fin ℓ))
    (B_list : List V) (hB_nd : B_list.Nodup)
    (t_nonB : (Free.filter fun x => x.1 ∉ B_list) → ZMod 2)
    (t_B : BlockCoord B_list.length ℓ (blockFreeIdx Free B_list))
    (x : Free) (hx : x.1.1 ∉ B_list) :
    splitFreeEquiv Free B_list hB_nd (t_nonB, t_B) x =
      t_nonB ⟨x.1, Finset.mem_filter.2 ⟨x.2, hx⟩⟩ := by
  dsimp only [splitFreeEquiv, Equiv.coe_fn_mk]
  simp only [hx, ↓reduceDIte]

omit [Fintype V] in
private theorem splitFreeEquiv_apply_add {ℓ : ℕ} (Free : Finset (V × Fin ℓ))
    (B_list : List V) (hB_nd : B_list.Nodup)
    (t_nonB₁ t_nonB₂ : (Free.filter fun x => x.1 ∉ B_list) → ZMod 2)
    (t_B₁ t_B₂ : BlockCoord B_list.length ℓ (blockFreeIdx Free B_list)) :
    splitFreeEquiv Free B_list hB_nd (t_nonB₁ + t_nonB₂, t_B₁ + t_B₂) =
      splitFreeEquiv Free B_list hB_nd (t_nonB₁, t_B₁) +
      splitFreeEquiv Free B_list hB_nd (t_nonB₂, t_B₂) := by
  ext ⟨⟨v, j⟩, hv⟩
  by_cases hvb : v ∈ B_list
  · dsimp only [splitFreeEquiv, Equiv.coe_fn_mk]
    simp only [hvb, ↓reduceDIte, Pi.add_apply]
  · rw [Pi.add_apply,
      splitFreeEquiv_apply_notMem Free B_list hB_nd (t_nonB₁ + t_nonB₂) (t_B₁ + t_B₂)
        ⟨(v, j), hv⟩ hvb,
      splitFreeEquiv_apply_notMem Free B_list hB_nd t_nonB₁ t_B₁ ⟨(v, j), hv⟩ hvb,
      splitFreeEquiv_apply_notMem Free B_list hB_nd t_nonB₂ t_B₂ ⟨(v, j), hv⟩ hvb]
    rfl

omit [Fintype V] in
private theorem splitFreeEquiv_apply_smul {ℓ : ℕ} (Free : Finset (V × Fin ℓ))
    (B_list : List V) (hB_nd : B_list.Nodup)
    (c : ZMod 2) (t_nonB : (Free.filter fun x => x.1 ∉ B_list) → ZMod 2)
    (t_B : BlockCoord B_list.length ℓ (blockFreeIdx Free B_list)) :
    splitFreeEquiv Free B_list hB_nd (c • t_nonB, c • t_B) =
      c • splitFreeEquiv Free B_list hB_nd (t_nonB, t_B) := by
  ext ⟨⟨v, j⟩, hv⟩
  by_cases hvb : v ∈ B_list
  · dsimp only [splitFreeEquiv, Equiv.coe_fn_mk]
    simp only [hvb, ↓reduceDIte, Pi.smul_apply]
  · rw [Pi.smul_apply,
      splitFreeEquiv_apply_notMem Free B_list hB_nd (c • t_nonB) (c • t_B) ⟨(v, j), hv⟩ hvb,
      splitFreeEquiv_apply_notMem Free B_list hB_nd t_nonB t_B ⟨(v, j), hv⟩ hvb]
    rfl

omit [Fintype V] [DecidableEq V] in
private theorem slice_block_free {ℓ : ℕ}
    (Free : Finset (V × Fin ℓ))
    (K : Type*) [AddCommGroup K] [Module (ZMod 2) K]
    (toFunK : K →ₗ[ZMod 2] (V × Fin ℓ → ZMod 2))
    (eK : K ≃ₗ[ZMod 2] (Free → ZMod 2))
    (heK_free : ∀ t (x : Free), toFunK (eK.symm t) x.1 = t x)
    (σ₁ : (V × Fin ℓ) → ZMod 2)
    (hσ₁_Free : ∀ x : Free, σ₁ x.1 = 0)
    (k : ℕ) (bAt : Fin k → V) (freeIdx : Fin k → Finset (Fin ℓ))
    (hfreeIdx_mem : ∀ (i : Fin k) (j : freeIdx i), (bAt i, j.1) ∈ Free)
    (Free_nonB : Type*)
    (splitEquiv : (Free_nonB × BlockCoord k ℓ freeIdx) ≃ (Free → ZMod 2))
    (hsplit_get : ∀ t_nonB t_B i (j : freeIdx i) (hjFree : (bAt i, j.1) ∈ Free),
      splitEquiv (t_nonB, t_B) ⟨(bAt i, j.1), hjFree⟩ = t_B i j)
    (t_nonB : Free_nonB)
    (glueC : Free → ZMod 2)
    (glueLin : BlockCoord k ℓ freeIdx →ₗ[ZMod 2] (Free → ZMod 2))
    (hsplit_eq : ∀ t_B, splitEquiv (t_nonB, t_B) = glueC + glueLin t_B)
    (i : Fin k) (t_B : BlockCoord k ℓ freeIdx) (j : freeIdx i) :
    (σ₁ (bAt i, j.1) + toFunK (eK.symm glueC) (bAt i, j.1)) +
      toFunK (eK.symm (glueLin t_B)) (bAt i, j.1) = t_B i j := by
  have hjFree : (bAt i, j.1) ∈ Free := hfreeIdx_mem i j
  have h1 : (eK.symm glueC) + (eK.symm (glueLin t_B)) = eK.symm (splitEquiv (t_nonB, t_B)) := by
    rw [hsplit_eq t_B, map_add]
  have h2 : toFunK (eK.symm glueC) (bAt i, j.1) + toFunK (eK.symm (glueLin t_B)) (bAt i, j.1) =
      toFunK (eK.symm (splitEquiv (t_nonB, t_B))) (bAt i, j.1) := by
    rw [← h1, map_add, Pi.add_apply]
  have h3 : σ₁ (bAt i, j.1) + toFunK (eK.symm (splitEquiv (t_nonB, t_B))) (bAt i, j.1) =
      splitEquiv (t_nonB, t_B) ⟨(bAt i, j.1), hjFree⟩ := by
    rw [hσ₁_Free ⟨(bAt i, j.1), hjFree⟩, zero_add]
    exact heK_free (splitEquiv (t_nonB, t_B)) ⟨(bAt i, j.1), hjFree⟩
  rw [add_assoc, h2, h3]
  exact hsplit_get t_nonB t_B i j hjFree

omit [Fintype V] in
private theorem slice_hy0_eq {ℓ : ℕ} (g : (Fin ℓ → Bool) → Bool)
    (U A_I : Finset V) (j_I : A_I → Fin ℓ)
    (Free : Finset (V × Fin ℓ))
    (hFree_eq : ∀ u j, u ∉ U → (∀ hu : u ∈ A_I, j ≠ j_I ⟨u, hu⟩) → (u, j) ∈ Free)
    (K : Type*) [AddCommGroup K] [Module (ZMod 2) K]
    (toFunK : K →ₗ[ZMod 2] (V × Fin ℓ → ZMod 2))
    (hK_U : ∀ (x : K), ∀ i ∈ U, ∀ j : Fin ℓ, toFunK x (i, j) = 0)
    (eK : K ≃ₗ[ZMod 2] (Free → ZMod 2))
    (heK_free : ∀ t (x : Free), toFunK (eK.symm t) x.1 = t x)
    (σ₁ : (V × Fin ℓ) → ZMod 2)
    (B_list : List V) (k : ℕ) (freeIdx : Fin k → Finset (Fin ℓ))
    (Free_nonB : Type*)
    (splitEquiv : (Free_nonB × BlockCoord k ℓ freeIdx) ≃ (Free → ZMod 2))
    (t_nonB : Free_nonB) (glueC : Free → ZMod 2)
    (glueLin : BlockCoord k ℓ freeIdx →ₗ[ZMod 2] (Free → ZMod 2))
    (hsplit_eq : ∀ t_B, splitEquiv (t_nonB, t_B) = glueC + glueLin t_B)
    (hglue_notMem : ∀ t_B (x : Free), x.1.1 ∉ B_list → glueLin t_B x = 0)
    (u : V) (huB : u ∉ B_list) (t_B : BlockCoord k ℓ freeIdx) :
    let baseTuple (u' : V) (j : Fin ℓ) : ZMod 2 := σ₁ (u', j) + toFunK (eK.symm glueC) (u', j)
    let linU (u' : V) (hu : u' ∈ A_I) : BlockCoord k ℓ freeIdx →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun t_B => toFunK (eK.symm (glueLin t_B)) (u', j_I ⟨u', hu⟩)
        map_add' := fun t₁ t₂ => by simp [map_add]
        map_smul' := fun c t => by simp [map_smul] }
    let yc0 : ZMod 2 :=
      if hu : u ∈ A_I then
        let c0 := boolToZMod2 (g fun j => zmod2ToBool (if j =
          j_I ⟨u, hu⟩ then 0 else baseTuple u j))
        let c1 := boolToZMod2 (g fun j => zmod2ToBool (if j =
          j_I ⟨u, hu⟩ then 1 else baseTuple u j))
        c0 + (c1 - c0) * baseTuple u (j_I ⟨u, hu⟩)
      else boolToZMod2 (g fun j => zmod2ToBool (baseTuple u j))
    let yl0 : BlockCoord k ℓ freeIdx →ₗ[ZMod 2] ZMod 2 :=
      if hu : u ∈ A_I then
        let c0 := boolToZMod2 (g fun j => zmod2ToBool (if j =
          j_I ⟨u, hu⟩ then 0 else baseTuple u j))
        let c1 := boolToZMod2 (g fun j => zmod2ToBool (if j =
          j_I ⟨u, hu⟩ then 1 else baseTuple u j))
        (c1 - c0) • linU u hu
      else 0
    boolToZMod2 (liftAssign g (fun x => zmod2ToBool
      ((σ₁ + toFunK (eK.symm (splitEquiv (t_nonB, t_B)))) x)) u) = yc0 + yl0 t_B := by
  intro baseTuple linU yc0 yl0
  have h1 : (σ₁ + toFunK (eK.symm (splitEquiv (t_nonB, t_B)))) =
      fun x => (σ₁ x + toFunK (eK.symm glueC) x) + toFunK (eK.symm (glueLin t_B)) x := by
    funext x
    rw [Pi.add_apply, hsplit_eq t_B, map_add, map_add, Pi.add_apply, add_assoc]
  have hnonpiv : ∀ j : Fin ℓ, (∀ hu : u ∈ A_I, j ≠ j_I ⟨u, hu⟩) →
      (σ₁ + toFunK (eK.symm (splitEquiv (t_nonB, t_B)))) (u, j) = baseTuple u j := by
    intro j hnp
    rw [h1]
    have hzero : toFunK (eK.symm (glueLin t_B)) (u, j) = 0 := by
      by_cases huU : u ∈ U
      · exact hK_U (eK.symm (glueLin t_B)) u huU j
      · have hjFree : (u, j) ∈ Free := hFree_eq u j huU hnp
        rw [heK_free (glueLin t_B) ⟨(u, j), hjFree⟩, hglue_notMem t_B ⟨(u, j), hjFree⟩ huB]
    dsimp only; rw [hzero, add_zero]
  by_cases huA : u ∈ A_I
  · let p_u := j_I ⟨u, huA⟩
    let z := baseTuple u p_u + linU u huA t_B
    have hz_eq : (σ₁ + toFunK (eK.symm (splitEquiv (t_nonB, t_B)))) (u, p_u) = z := by
      rw [h1]; rfl
    have hg_eq : ∀ b_piv : ZMod 2, z = b_piv →
        liftAssign g (fun x => zmod2ToBool
          ((σ₁ + toFunK (eK.symm (splitEquiv (t_nonB, t_B)))) x)) u =
          g fun j => zmod2ToBool (if j = p_u then b_piv else baseTuple u j) := by
      intro b_piv hzb
      rw [liftAssign_apply]
      congr 1
      funext j
      by_cases hjp : j = p_u
      · subst hjp; simp [hz_eq, hzb]
      · simp [hjp, hnonpiv j fun hu heq => hjp (heq.trans (congrArg j_I (Subtype.ext rfl)))]
    have hrhs_eq : yc0 + yl0 t_B =
        boolToZMod2 (g fun j => zmod2ToBool (if j = p_u then 0 else baseTuple u j)) +
        (boolToZMod2 (g fun j => zmod2ToBool (if j = p_u then 1 else baseTuple u j)) -
         boolToZMod2 (g fun j => zmod2ToBool (if j = p_u then 0 else baseTuple u j))) * z := by
      dsimp only [yc0, yl0]
      simp only [huA, ↓reduceDIte, LinearMap.smul_apply, smul_eq_mul, p_u, z]
      ring
    rw [hrhs_eq]
    rcases zmod2_cases z with hz0 | hz1
    · rw [hg_eq 0 hz0, hz0]; simp
    · rw [hg_eq 1 hz1, hz1]; ring
  · have hall : ∀ j, (σ₁ + toFunK (eK.symm (splitEquiv (t_nonB, t_B)))) (u, j) =
        baseTuple u j := fun j => hnonpiv j fun hu => absurd hu huA
    rw [liftAssign_apply]
    dsimp only [yc0, yl0]
    simp only [huA, ↓reduceDIte, LinearMap.zero_apply, add_zero]
    congr 2
    funext j
    exact congrArg zmod2ToBool (hall j)

private theorem solFiber_step_slice {ℓ : ℕ} {g : (Fin ℓ → Bool) → Bool} (hg : IsKStifling g 2)
    (U : Finset V) (A_I : Finset V) (j_I : A_I → Fin ℓ)
    (Free : Finset (V × Fin ℓ))
    (hFree_eq : ∀ u j, u ∉ U → (∀ hu : u ∈ A_I, j ≠ j_I ⟨u, hu⟩) → (u, j) ∈ Free)
    (K : Submodule (ZMod 2) (vanishingSub V ℓ U))
    (eK : K ≃ₗ[ZMod 2] (Free → ZMod 2))
    (heK_free : ∀ t (x : Free), (eK.symm t).1.1 x.1 = t x)
    (σ₀ σ₁ : (V × Fin ℓ) → ZMod 2)
    (hσ₁_Free : ∀ x : Free, σ₁ x.1 = 0)
    (hσ₁_U : ∀ i ∈ U, ∀ j : Fin ℓ, σ₁ (i, j) = σ₀ (i, j))
    (H : LinearDesc V) (ρ₀ : V → Option Bool) (L_seen L_new : List V)
    (hLnew_nd : L_new.Nodup)
    (st_seen : (V → Option Bool) × List V × ℕ × ℕ × Bool)
    (hst_eq : linearPlayState H ρ₀ (liftAssign g (fun x => zmod2ToBool (σ₀ x))) L_seen = st_seen)
    (hok0 : st_seen.2.2.2.2 = true)
    (hdom0 : assignDom st_seen.1 = U)
    (hagr0 : ∀ v b, ρ₀ v = some b → liftAssign g (fun x => zmod2ToBool (σ₀ x)) v = b)
    (hst_seen_sub : st_seen.2.1.toFinset ⊆ assignDom st_seen.1)
    (hLnew_disj : ∀ v ∈ L_new, (st_seen.1 v).isSome = false)
    (B_list : List V) (hB_eq : blackList H st_seen.2.1 L_new = B_list)
    (hLnew_seen_nB : ∀ z ∈ st_seen.2.1, z ∉ B_list)
    (Free_nonB : Finset (V × Fin ℓ))
    (freeIdx : Fin B_list.length → Finset (Fin ℓ))
    (hfreeIdx_mem : ∀ (i : Fin B_list.length) (j : freeIdx i), (B_list[i], j.1) ∈ Free)
    (hfreeIdx_card : ∀ i : Fin B_list.length, (Finset.univ \ freeIdx i).card ≤ 1)
    (splitEquiv : ((Free_nonB → ZMod 2) × BlockCoord B_list.length ℓ freeIdx) ≃ (Free → ZMod 2))
    (hsplit_get : ∀ t_nonB t_B i (j : freeIdx i) (hjFree : (B_list[i], j.1) ∈ Free),
      splitEquiv (t_nonB, t_B) ⟨(B_list[i], j.1), hjFree⟩ = t_B i j)
    (hsplit_notMem_zero : ∀ t_B (x : Free), x.1.1 ∉ B_list → splitEquiv (0, t_B) x = 0)
    (hsplit_add : ∀ a₁ a₂ b₁ b₂,
      splitEquiv (a₁ + a₂, b₁ + b₂) = splitEquiv (a₁, b₁) + splitEquiv (a₂, b₂))
    (hsplit_smul : ∀ (c : ZMod 2) a b,
      splitEquiv (c • a, c • b) = c • splitEquiv (a, b))
    (SolPass : Finset ((V × Fin ℓ) → ZMod 2))
    (hmem_SolPass : ∀ t : Free → ZMod 2,
      (linearPlayState H ρ₀ (liftAssign g fun x => zmod2ToBool ((σ₁ + (eK.symm t).1.1) x))
        (L_seen ++ L_new)).2.2.2.2 = true →
      σ₁ + (eK.symm t).1.1 ∈ SolPass)
    (t_nonB : Free_nonB → ZMod 2) :
    Fintype.card (BlockCoord B_list.length ℓ freeIdx) ≤
      2 ^ (B_list.length * (ℓ - 1)) *
        (Finset.univ.filter fun t_B : BlockCoord B_list.length ℓ freeIdx =>
          σ₁ + (eK.symm (splitEquiv (t_nonB, t_B))).1.1 ∈ SolPass).card := by
  let toFunK : K →ₗ[ZMod 2] (V × Fin ℓ → ZMod 2) :=
    { toFun := fun k => k.1.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hK_U : ∀ (x : K), ∀ i ∈ U, ∀ j : Fin ℓ, toFunK x (i, j) = 0 := fun x i hi j => x.1.2 i hi j
  obtain ⟨glueLin, hglueLin⟩ : ∃ gL : BlockCoord B_list.length ℓ freeIdx →ₗ[ZMod 2] (Free → ZMod 2),
      ∀ t_B, gL t_B = splitEquiv (0, t_B) :=
    ⟨{ toFun := fun t_B => splitEquiv (0, t_B)
       map_add' := fun t₁ t₂ => by simpa [Prod.mk_add_mk] using hsplit_add 0 0 t₁ t₂
       map_smul' := fun c t => by simpa [Prod.smul_mk] using hsplit_smul c 0 t }, fun _ => rfl⟩
  let glueC : Free → ZMod 2 := splitEquiv (t_nonB, 0)
  have hsplit_eq : ∀ t_B, splitEquiv (t_nonB, t_B) = glueC + glueLin t_B := fun t_B => by
    rw [hglueLin t_B]
    simpa [glueC, Prod.mk_add_mk] using hsplit_add t_nonB 0 0 t_B
  let baseTuple (u : V) (j : Fin ℓ) : ZMod 2 := σ₁ (u, j) + toFunK (eK.symm glueC) (u, j)
  let blockConst (i : Fin B_list.length) (j : Fin ℓ) : ZMod 2 := baseTuple B_list[i] j
  let blockLin (i : Fin B_list.length) :
      BlockCoord B_list.length ℓ freeIdx →ₗ[ZMod 2] (Fin ℓ → ZMod 2) :=
    { toFun := fun t_B j => toFunK (eK.symm (glueLin t_B)) (B_list[i], j)
      map_add' := fun t₁ t₂ => by ext j; simp [map_add]
      map_smul' := fun c t => by ext j; simp [map_smul] }
  have hblock_free : ∀ (i : Fin B_list.length) (t_B : BlockCoord B_list.length ℓ freeIdx)
      (j : freeIdx i), blockConst i j.1 + blockLin i t_B j.1 = t_B i j := fun i t_B j =>
    slice_block_free Free K toFunK eK heK_free σ₁ hσ₁_Free B_list.length (fun i => B_list[i])
      freeIdx hfreeIdx_mem (Free_nonB → ZMod 2) splitEquiv hsplit_get t_nonB glueC glueLin
      hsplit_eq i t_B j
  let linU (u : V) (hu : u ∈ A_I) :
      BlockCoord B_list.length ℓ freeIdx →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun t_B => toFunK (eK.symm (glueLin t_B)) (u, j_I ⟨u, hu⟩)
      map_add' := fun t₁ t₂ => by simp [map_add]
      map_smul' := fun c t => by simp [map_smul] }
  let yc0 (u : V) : ZMod 2 :=
    if hu : u ∈ A_I then
      let c0 := boolToZMod2 (g fun j => zmod2ToBool (if j =
        j_I ⟨u, hu⟩ then 0 else baseTuple u j))
      let c1 := boolToZMod2 (g fun j => zmod2ToBool (if j =
        j_I ⟨u, hu⟩ then 1 else baseTuple u j))
      c0 + (c1 - c0) * baseTuple u (j_I ⟨u, hu⟩)
    else boolToZMod2 (g fun j => zmod2ToBool (baseTuple u j))
  let yl0 (u : V) : BlockCoord B_list.length ℓ freeIdx →ₗ[ZMod 2] ZMod 2 :=
    if hu : u ∈ A_I then
      let c0 := boolToZMod2 (g fun j => zmod2ToBool (if j =
        j_I ⟨u, hu⟩ then 0 else baseTuple u j))
      let c1 := boolToZMod2 (g fun j => zmod2ToBool (if j =
        j_I ⟨u, hu⟩ then 1 else baseTuple u j))
      (c1 - c0) • linU u hu
    else 0
  have hy0_eq : ∀ u ∉ B_list, ∀ t_B,
      boolToZMod2 (liftAssign g (fun x =>
        zmod2ToBool ((σ₁ + (eK.symm (splitEquiv (t_nonB, t_B))).1.1) x)) u) =
        yc0 u + yl0 u t_B := fun u huB t_B =>
    slice_hy0_eq g U A_I j_I Free hFree_eq K toFunK hK_U eK heK_free σ₁ B_list
      B_list.length freeIdx (Free_nonB → ZMod 2) splitEquiv t_nonB glueC glueLin hsplit_eq
      (fun t_B' x hx => by rw [hglueLin]; exact hsplit_notMem_zero t_B' x hx) u huB t_B
  obtain ⟨yfin, hyfin⟩ : ∃ yfin : List V × (V → ZMod 2) ×
      (V → (BlockCoord B_list.length ℓ freeIdx →ₗ[ZMod 2] ZMod 2)),
      yfin = L_new.foldl (stepY H) (st_seen.2.1, yc0, yl0) := ⟨_, rfl⟩
  have hcount := affine_blackCoins_count hg B_list.length freeIdx hfreeIdx_card blockConst
    blockLin hblock_free (fun i => yfin.2.1 B_list[i]) (fun i => yfin.2.2 B_list[i])
  rw [← card_blockCoord] at hcount
  refine hcount.trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
  intro t_B ht_B
  rw [Finset.mem_filter] at ht_B ⊢
  refine ⟨Finset.mem_univ _, hmem_SolPass (splitEquiv (t_nonB, t_B)) ?_⟩
  let σ := σ₁ + (eK.symm (splitEquiv (t_nonB, t_B))).1.1
  let σ_b : V → Bool := liftAssign g fun x => zmod2ToBool (σ x)
  have hσ_U : ∀ i ∈ U, ∀ j : Fin ℓ, σ (i, j) = σ₀ (i, j) := fun i hi j => by
    dsimp only [σ]
    rw [Pi.add_apply, (eK.symm (splitEquiv (t_nonB, t_B))).1.2 i hi j, add_zero, hσ₁_U i hi j]
  have hagr0' : ∀ v b, ρ₀ v = some b →
      liftAssign g (fun x => zmod2ToBool (σ₀ x)) v = b := hagr0
  have hok0' : (linearPlayState H ρ₀ (liftAssign g fun x => zmod2ToBool (σ₀ x))
      L_seen).2.2.2.2 = true := by rw [hst_eq]; exact hok0
  have hmatches0 := linearPlayState_matches_full H hagr0' L_seen hok0'
  have hcongr : linearPlayState H ρ₀ σ_b L_seen = st_seen := by
    rw [← hst_eq]
    refine linearPlayState_congr_of_agree_on_dom H hagr0' hok0' fun v b hv => ?_
    have hv_st : v ∈ assignDom st_seen.1 := by
      rw [← hst_eq, mem_assignDom_iff, hv]; rfl
    have hvU : v ∈ U := hdom0 ▸ hv_st
    have heq_v : σ_b v = liftAssign g (fun x => zmod2ToBool (σ₀ x)) v := by
      dsimp only [σ_b]
      rw [liftAssign_apply, liftAssign_apply]
      congr 1; funext j; rw [hσ_U v hvU j]
    rw [heq_v]
    exact hmatches0 v b hv
  rw [linearPlayState_eq_foldl, List.foldl_append]
  change (L_new.foldl (linearPlayStep H σ_b) (linearPlayState H ρ₀ σ_b L_seen)).2.2.2.2 = true
  rw [hcongr]
  have hstep_ok := step_black_count_and_ok_iff H σ_b st_seen L_new hLnew_nd hLnew_disj
    hok0 hst_seen_sub t_B yc0 yl0
    (fun z hz => hy0_eq z (hLnew_seen_nB z hz) t_B)
    (fun z _ hznB => hy0_eq z (hB_eq ▸ hznB) t_B)
  rw [← hyfin] at hstep_ok
  rw [hstep_ok]
  intro v hvB
  have hvB' : v ∈ B_list := hB_eq ▸ hvB
  have hidx_lt : B_list.idxOf v < B_list.length := List.idxOf_lt_length_of_mem hvB'
  let idx : Fin B_list.length := ⟨B_list.idxOf v, hidx_lt⟩
  have hget : B_list[idx] = v := List.getElem_idxOf hidx_lt
  have ht_i := ht_B.2 idx
  have hblk_eq : (fun j => zmod2ToBool (blockConst idx j + blockLin idx t_B j)) =
      fun j => zmod2ToBool (σ (v, j)) := by
    funext j
    have hbl_eq : blockConst idx j + blockLin idx t_B j = σ (v, j) := by
      dsimp only [blockConst, blockLin, baseTuple, σ, toFunK]
      rw [← hget]
      change (σ₁ (B_list[idx], j) + (eK.symm glueC).1.1 (B_list[idx], j)) +
        (eK.symm (glueLin t_B)).1.1 (B_list[idx], j) = _
      have h1 : (eK.symm glueC) + (eK.symm (glueLin t_B)) =
          eK.symm (splitEquiv (t_nonB, t_B)) := by
        rw [hsplit_eq t_B, map_add]
      rw [add_assoc, ← h1]
      rfl
    rw [hbl_eq]
  have htarg_eq : yfin.2.1 B_list[idx] + yfin.2.2 B_list[idx] t_B =
      yfin.2.1 v + yfin.2.2 v t_B := by rw [hget]
  rw [← htarg_eq, ← ht_i, hblk_eq]
  rfl

/-- **Single-step black-coin survival bound**: given a `2`-stifling gadget `g`, a satisfiable
linear system `Φ` with witness `σ₀`, and a set `U' ⊇ closure Φ.formSet`, at least a
`2^{-b_new * (ℓ - 1)}` fraction of solutions of `Φ` agreeing with `σ₀` on `closure Φ.formSet`
pass the `H`-replay on `L_seen ++ (U' \ U).toList` (while `b_paid + b_new ≤ c` if `hwin`). -/
theorem solFiber_step_bound {ℓ : ℕ} {g : (Fin ℓ → Bool) → Bool}
    (hg : IsKStifling g 2) (Φ : LinearSystem (V × Fin ℓ))
    (σ₀ : (V × Fin ℓ) → ZMod 2) (hσ₀ : Φ.eval σ₀ = true)
    {A : Set (V → Option Bool)} {H : LinearDesc V} {ρ₀ : V → Option Bool} {w c : ℕ}
    (hwin : H.IsWinningFrom A ρ₀ w c)
    {L_seen : List V}
    (hagr0 : ∀ v b, ρ₀ v = some b → liftAssign g (fun x => zmod2ToBool (σ₀ x)) v = b)
    (hok0 : (linearPlayState H ρ₀ (liftAssign g (fun x => zmod2ToBool (σ₀ x))) L_seen).2.2.2.2
      = true)
    (hdom0 : assignDom (linearPlayState H ρ₀ (liftAssign g (fun x => zmod2ToBool (σ₀ x)))
      L_seen).1 = closure Φ.formSet)
    {U' : Finset V} (hUU' : closure Φ.formSet ⊆ U')
    (hw_bound : U'.card ≤ w + assignCard ρ₀) :
    let U := closure Φ.formSet
    let L_new := (U' \ U).toList
    let Sol := Finset.univ.filter fun σ : (V × Fin ℓ) → ZMod 2 =>
      Φ.eval σ = true ∧ ∀ i ∈ U, ∀ j : Fin ℓ, σ (i, j) = σ₀ (i, j)
    let st_seen := linearPlayState H ρ₀ (liftAssign g (fun x => zmod2ToBool (σ₀ x))) L_seen
    let b_new := (blackList H st_seen.2.1 L_new).length
    let SolPass := Sol.filter fun σ =>
      (linearPlayState H ρ₀ (liftAssign g (fun x => zmod2ToBool (σ x)))
        (L_seen ++ L_new)).2.2.2.2 = true
    Sol.card ≤ 2 ^ (b_new * (ℓ - 1)) * SolPass.card ∧
    st_seen.2.2.2.1 + b_new ≤ c := by
  classical
  intro U L_new Sol st_seen b_new SolPass
  let F := Φ.formSet
  let I := Finset.univ \ U
  obtain ⟨A_I, hA_I_sub, j_I, hA_I_ind, hA_I_span⟩ := isSafe_compl_closure F
  let Pivots : Finset (V × Fin ℓ) := A_I.attach.image fun a => (a.1, j_I a)
  let Free : Finset (V × Fin ℓ) := (I ×ˢ (Finset.univ : Finset (Fin ℓ))) \ Pivots
  let K := LinearMap.ker ((evalDual F).domRestrict (vanishingSub V ℓ U))
  let eK : K ≃ₗ[ZMod 2] (Free → ZMod 2) :=
    safeKernelEquiv F U A_I hA_I_sub j_I hA_I_ind hA_I_span
  let σ₁ : V × Fin ℓ → ZMod 2 := σ₀ + (eK.symm (fun x => - σ₀ x.1)).1.1
  have hσ₁_Phi : Φ.eval σ₁ = true := LinearSystem.eval_add_of_zero hσ₀
    ((evalDual_mem_ker_iff F _).1 (eK.symm (fun x => - σ₀ x.1)).2)
  have hσ₁_U : ∀ i ∈ U, ∀ j : Fin ℓ, σ₁ (i, j) = σ₀ (i, j) := fun i hi j => by
    dsimp only [σ₁]
    rw [Pi.add_apply, (eK.symm (fun x => - σ₀ x.1)).1.2 i hi j, add_zero]
  have hσ₁_Free : ∀ x : Free, σ₁ x.1 = 0 := fun x => by
    dsimp only [σ₁, eK]
    rw [Pi.add_apply, safeKernelEquiv_symm_eval_free]
    simpa using CharTwo.add_self_eq_zero (σ₀ x.1)
  let param : (Free → ZMod 2) → (V × Fin ℓ → ZMod 2) := fun t => σ₁ + (eK.symm t).1.1
  have hparam_mem : ∀ t, param t ∈ Sol := fun t => by
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩
    · exact LinearSystem.eval_add_of_zero hσ₁_Phi ((evalDual_mem_ker_iff F _).1 (eK.symm t).2)
    · intro i hi j
      dsimp only [param]
      rw [← hσ₁_U i hi j, Pi.add_apply, (eK.symm t).1.2 i hi j, add_zero]
  have hparam_inj : Function.Injective param := fun t₁ t₂ heq => by
    funext x
    have h1 : param t₁ x.1 = t₁ x := by
      dsimp only [param, eK]
      rw [Pi.add_apply, hσ₁_Free x, zero_add, safeKernelEquiv_symm_eval_free]
    have h2 : param t₂ x.1 = t₂ x := by
      dsimp only [param, eK]
      rw [Pi.add_apply, hσ₁_Free x, zero_add, safeKernelEquiv_symm_eval_free]
    rw [← h1, ← h2, heq]
  have hparam_surj : ∀ σ ∈ Sol, ∃ t, param t = σ := by
    intro σ hσ
    obtain ⟨_, hσ_Phi, hσ_U⟩ := Finset.mem_filter.1 hσ
    have hker : ∀ f ∈ F, f.eval (σ - σ₁) = 0 :=
      (LinearSystem.eval_eq_true_iff_sub hσ₁_Phi).1 hσ_Phi
    have hvan : σ - σ₁ ∈ vanishingSub V ℓ U := fun i hi j => by
      simp [hσ_U i hi j, hσ₁_U i hi j]
    let k_el : K := ⟨⟨σ - σ₁, hvan⟩, (evalDual_mem_ker_iff F _).2 hker⟩
    refine ⟨eK k_el, ?_⟩
    dsimp only [param]
    rw [eK.symm_apply_apply]
    ext x
    simp [k_el]
  have hSol_card : Sol.card = Fintype.card (Free → ZMod 2) := by
    have himg : Sol = Finset.univ.image param := by
      ext σ
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun h => hparam_surj σ h, fun ⟨t, ht⟩ => ht ▸ hparam_mem t⟩
    rw [himg, Finset.card_image_of_injective _ hparam_inj, Finset.card_univ]
  let B_list := blackList H st_seen.2.1 L_new
  let k := B_list.length
  have hLnew_nd : L_new.Nodup := Finset.nodup_toList _
  have hB_nd : B_list.Nodup := blackList_nodup H st_seen.2.1 L_new hLnew_nd
  have hB_sub_Lnew : ∀ v ∈ B_list, v ∈ L_new := blackList_subset H st_seen.2.1 L_new
  have hB_nU : ∀ v ∈ B_list, v ∉ U := fun v hv =>
    (Finset.mem_sdiff.1 (Finset.mem_toList.1 (hB_sub_Lnew v hv))).2
  let freeIdx : Fin B_list.length → Finset (Fin ℓ) := blockFreeIdx Free B_list
  have hfreeIdx_card : ∀ i : Fin B_list.length, (Finset.univ \ freeIdx i).card ≤ 1 := by
    intro i
    let v := B_list[i]
    have hv_notU : v ∉ U := hB_nU v (List.getElem_mem i.2)
    have hvI : v ∈ I := Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hv_notU⟩
    by_cases hvA : v ∈ A_I
    · have hsub_sing : Finset.univ \ freeIdx i ⊆ {j_I ⟨v, hvA⟩} := by
        intro j hj
        rw [Finset.mem_sdiff] at hj
        simp only [freeIdx, blockFreeIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        by_contra hjne
        apply hj
        refine Finset.mem_sdiff.2 ⟨Finset.mem_product.2 ⟨hvI, Finset.mem_univ _⟩, fun hpiv => ?_⟩
        obtain ⟨a, _, ha_eq⟩ := Finset.mem_image.1 hpiv
        have hva : a.1 = v := congrArg Prod.fst ha_eq
        have ha_sub : a = ⟨v, hvA⟩ := Subtype.ext hva
        have hjeq : j_I ⟨v, hvA⟩ = j := by rw [← ha_sub]; exact congrArg Prod.snd ha_eq
        exact hjne (Finset.mem_singleton.2 hjeq.symm)
      exact (Finset.card_le_card hsub_sing).trans (by simp)
    · have hemp : Finset.univ \ freeIdx i = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro j hj
        rw [Finset.mem_sdiff] at hj
        apply hj.2
        simp only [freeIdx, blockFreeIdx, Finset.mem_filter, Finset.mem_univ, true_and]
        refine Finset.mem_sdiff.2 ⟨Finset.mem_product.2 ⟨hvI, Finset.mem_univ _⟩, fun hpiv => ?_⟩
        obtain ⟨a, _, ha_eq⟩ := Finset.mem_image.1 hpiv
        have ha1 : a.1 = B_list[i] := congrArg Prod.fst ha_eq
        exact hvA (by rw [show v = B_list[i] from rfl, ← ha1]; exact a.2)
      rw [hemp, Finset.card_empty]; exact Nat.zero_le _
  let Free_nonB : Finset (V × Fin ℓ) := Free.filter fun x => x.1 ∉ B_list
  let splitEquiv := splitFreeEquiv Free B_list hB_nd
  have hst_seen_sub : st_seen.2.1.toFinset ⊆ assignDom st_seen.1 :=
    (linearPlayState_dom_sub_and_seen H ρ₀ _ L_seen).2.1
  have hLnew_disj : ∀ v ∈ L_new, (st_seen.1 v).isSome = false := fun v hv => by
    have hv_nU : v ∉ U := (Finset.mem_sdiff.1 (Finset.mem_toList.1 hv)).2
    have hv_dom : v ∉ assignDom st_seen.1 := by rwa [hdom0]
    rw [mem_assignDom_iff] at hv_dom
    exact Bool.eq_false_iff.2 hv_dom
  have hLnew_seen_nB : ∀ z ∈ st_seen.2.1, z ∉ B_list := fun z hz hB => by
    have hzu : z ∈ closure Φ.formSet := hdom0 ▸ hst_seen_sub (List.mem_toFinset.2 hz)
    exact hB_nU z hB hzu
  have hFree_eq : ∀ u j, u ∉ U → (∀ hu : u ∈ A_I, j ≠ j_I ⟨u, hu⟩) → (u, j) ∈ Free := by
    intro u j huU hnp
    refine Finset.mem_sdiff.2 ⟨Finset.mem_product.2
      ⟨Finset.mem_sdiff.2 ⟨Finset.mem_univ _, huU⟩, Finset.mem_univ _⟩, fun hpiv => ?_⟩
    obtain ⟨a, _, ha_eq⟩ := Finset.mem_image.1 hpiv
    have hva : u = a.1 := (congrArg Prod.fst ha_eq).symm
    subst hva
    exact hnp a.2 (congrArg Prod.snd ha_eq).symm
  have hslice : ∀ t_nonB : Free_nonB → ZMod 2,
      Fintype.card (BlockCoord B_list.length ℓ freeIdx) ≤ 2 ^ (b_new * (ℓ - 1)) *
        (Finset.univ.filter fun t_B : BlockCoord B_list.length ℓ freeIdx =>
          param (splitEquiv (t_nonB, t_B)) ∈ SolPass).card := fun t_nonB =>
    solFiber_step_slice hg U A_I j_I Free hFree_eq K eK
      (fun t x => safeKernelEquiv_symm_eval_free t x) σ₀ σ₁ hσ₁_Free hσ₁_U
      H ρ₀ L_seen L_new hLnew_nd st_seen rfl hok0 hdom0 hagr0 hst_seen_sub hLnew_disj
      B_list rfl hLnew_seen_nB Free_nonB freeIdx
      (fun i j => (Finset.mem_filter.1 j.2).2) hfreeIdx_card splitEquiv
      (fun t_nonB' t_B i j hj =>
        splitFreeEquiv_apply_mem_getElem Free B_list hB_nd t_nonB' t_B i j hj)
      (fun t_B x hx => by
        simpa using splitFreeEquiv_apply_notMem Free B_list hB_nd 0 t_B x hx)
      (fun a₁ a₂ b₁ b₂ => splitFreeEquiv_apply_add Free B_list hB_nd a₁ a₂ b₁ b₂)
      (fun c a b => splitFreeEquiv_apply_smul Free B_list hB_nd c a b)
      SolPass (fun t ht => Finset.mem_filter.2 ⟨hparam_mem t, ht⟩) t_nonB
  have hSolPass_bound : Sol.card ≤ 2 ^ (b_new * (ℓ - 1)) * SolPass.card := by
    have hsum_eq : Sol.card =
        ∑ _t : Free_nonB → ZMod 2, Fintype.card (BlockCoord B_list.length ℓ freeIdx) := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, hSol_card, Fintype.card_congr
        splitEquiv.symm, Fintype.card_prod]
    let pairMap (p : (Free_nonB → ZMod 2) × BlockCoord B_list.length ℓ freeIdx) :
        (V × Fin ℓ) → ZMod 2 :=
      param (splitEquiv p)
    have hpair_inj : Function.Injective pairMap := hparam_inj.comp splitEquiv.injective
    let GoodSet := Finset.univ.sigma fun t_nonB : Free_nonB → ZMod 2 =>
      Finset.univ.filter fun t_B : BlockCoord B_list.length ℓ freeIdx =>
        param (splitEquiv (t_nonB, t_B)) ∈ SolPass
    have himg_sub : GoodSet.image (fun p => pairMap ⟨p.1, p.2⟩) ⊆ SolPass := by
      intro σ hσ
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hσ
      exact (Finset.mem_filter.1 (Finset.mem_sigma.1 hp).2).2
    have hGoodSet_card : GoodSet.card ≤ SolPass.card := by
      refine le_trans ?_ (Finset.card_le_card himg_sub)
      rw [Finset.card_image_of_injective GoodSet (fun ⟨a1, a2⟩ ⟨b1, b2⟩ h => by
        have hp := hpair_inj h
        exact Sigma.ext (congrArg Prod.fst hp) (heq_of_eq (congrArg Prod.snd hp)))]
    rw [hsum_eq]
    calc ∑ _t : Free_nonB → ZMod 2, Fintype.card (BlockCoord B_list.length ℓ freeIdx)
        ≤ ∑ t_nonB : Free_nonB → ZMod 2, 2 ^ (b_new * (ℓ - 1)) *
            (Finset.univ.filter fun t_B : BlockCoord B_list.length ℓ freeIdx =>
              param (splitEquiv (t_nonB, t_B)) ∈ SolPass).card :=
          Finset.sum_le_sum fun t_nonB _ => hslice t_nonB
      _ = 2 ^ (b_new * (ℓ - 1)) * GoodSet.card := by
          rw [← Finset.mul_sum, Finset.card_sigma]
      _ ≤ 2 ^ (b_new * (ℓ - 1)) * SolPass.card := Nat.mul_le_mul_left _ hGoodSet_card
  have hb_bound : st_seen.2.2.2.1 + b_new ≤ c := by
    have hs0 := hslice 0
    have hne : (Finset.univ.filter fun t_B : BlockCoord B_list.length ℓ freeIdx =>
        param (splitEquiv (0, t_B)) ∈ SolPass).Nonempty := by
      by_contra hem
      rw [Finset.not_nonempty_iff_eq_empty.1 hem, Finset.card_empty, mul_zero] at hs0
      exact absurd hs0 (Nat.not_le.2 Fintype.card_pos)
    obtain ⟨t_B₀, ht_B₀⟩ := hne
    have hσ₁_pass : param (splitEquiv (0, t_B₀)) ∈ SolPass := (Finset.mem_filter.1 ht_B₀).2
    let σ₁ := param (splitEquiv (0, t_B₀))
    let σ₁_b : V → Bool := liftAssign g fun x => zmod2ToBool (σ₁ x)
    have hσ₁_Sol : σ₁ ∈ Sol := (Finset.mem_filter.1 hσ₁_pass).1
    have hσ₁_ok : (linearPlayState H ρ₀ σ₁_b (L_seen ++ L_new)).2.2.2.2 = true :=
      (Finset.mem_filter.1 hσ₁_pass).2
    have hσ₁_U : ∀ i ∈ U, ∀ j : Fin ℓ, σ₁ (i, j) = σ₀ (i, j) := (Finset.mem_filter.1 hσ₁_Sol).2.2
    have hagr₁ : ∀ v b, ρ₀ v = some b → σ₁_b v = b := fun v b hv => by
      have hv_dom : v ∈ assignDom ρ₀ := by rw [mem_assignDom_iff, hv]; rfl
      have hv_st : v ∈ assignDom st_seen.1 := by
        have hsub := linearPlayState_subAssign H ρ₀ (liftAssign g fun x => zmod2ToBool (σ₀ x))
          L_seen
        rw [mem_assignDom_iff] at hv_dom ⊢
        cases hrv : ρ₀ v with
        | none => rw [hrv] at hv_dom; cases hv_dom
        | some b' => rw [hsub v b' hrv]; rfl
      have hvU : v ∈ U := by change v ∈ closure Φ.formSet; rw [← hdom0]; exact hv_st
      have heq_v : σ₁_b v = liftAssign g (fun x => zmod2ToBool (σ₀ x)) v := by
        dsimp only [σ₁_b]
        rw [liftAssign_apply, liftAssign_apply]
        congr 1; funext j; rw [hσ₁_U v hvU j]
      rw [heq_v]
      exact hagr0 v b hv
    have hcongr : linearPlayState H ρ₀ σ₁_b L_seen = st_seen :=
      linearPlayState_congr_of_agree_on_dom H hagr0 hok0 fun v b hv => by
        have hvU : v ∈ U := by
          change v ∈ closure Φ.formSet
          rw [← hdom0, mem_assignDom_iff, hv]; rfl
        have heq_v : σ₁_b v = liftAssign g (fun x => zmod2ToBool (σ₀ x)) v := by
          dsimp only [σ₁_b]
          rw [liftAssign_apply, liftAssign_apply]
          congr 1; funext j; rw [hσ₁_U v hvU j]
        rw [heq_v]
        exact linearPlayState_matches_full H hagr0 L_seen hok0 v b hv
    have hdom_all : assignDom (linearPlayState H ρ₀ σ₁_b (L_seen ++ L_new)).1 = U' := by
      have hd1 := (linearPlayState_dom_sub_and_seen H ρ₀ σ₁_b (L_seen ++ L_new)).1
      have hd0' := (linearPlayState_dom_sub_and_seen H ρ₀ σ₁_b L_seen).1
      have hdom_s1 : assignDom (linearPlayState H ρ₀ σ₁_b L_seen).1 = U := by rwa [hcongr]
      rw [hdom_s1] at hd0'
      rw [hd1, List.toFinset_append, ← Finset.union_assoc, ← hd0']
      ext v
      simp only [Finset.mem_union, List.mem_toFinset]
      refine ⟨fun h => ?_, fun hvU' => ?_⟩
      · rcases h with hvU | hv_mem
        · exact hUU' hvU
        · exact (Finset.mem_sdiff.1 (Finset.mem_toList.1 hv_mem)).1
      · by_cases hvU : v ∈ U
        · exact Or.inl hvU
        · exact Or.inr (Finset.mem_toList.2 (Finset.mem_sdiff.2 ⟨hvU', hvU⟩))
    have hw_le : (linearPlayState H ρ₀ σ₁_b (L_seen ++ L_new)).2.2.1 ≤ w := by
      have hwc := linearPlayState_white_add_card H ρ₀ σ₁_b (L_seen ++ L_new)
      have hcard_eq : assignCard (linearPlayState H ρ₀ σ₁_b (L_seen ++ L_new)).1 = U'.card := by
        rw [assignCard_eq_card, hdom_all]
      rw [hcard_eq] at hwc
      omega
    have hwin_c := (hwin.2 (L_seen ++ L_new) σ₁_b hagr₁ hw_le hσ₁_ok).2
    have hb_eq : (linearPlayState H ρ₀ σ₁_b (L_seen ++ L_new)).2.2.2.1 =
        st_seen.2.2.2.1 + b_new := by
      rw [linearPlayState_eq_foldl, List.foldl_append]
      change (L_new.foldl (linearPlayStep H σ₁_b) (linearPlayState H ρ₀ σ₁_b L_seen)).2.2.2.1 = _
      rw [hcongr]
      exact foldl_linearPlayStep_black_eq H σ₁_b L_new st_seen hLnew_nd hLnew_disj
    omega
  exact ⟨hSolPass_bound, hb_bound⟩

end StepFiberBound

end Papers.lipics_itcs_2026_81
