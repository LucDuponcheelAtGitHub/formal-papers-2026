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
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.FinCases

/-!
# Affine Stifling Counting and `LinearDesc` Replay Helpers

Support lemmas for the random-walk theorem (`Section 5` of `lipics-itcs-2026-81`):
* Semantic weakening implies linear-span inclusion (`forms_subset_span_of_weaken`).
* Determinism and `ok = true` replay extension lemmas for `LinearDesc`.
* Multi-block `2`-stifling counting over `𝔽₂`-affine fibers (`affine_blackCoins_count`).
-/

public section

namespace Papers.lipics_itcs_2026_81

open Cslib.Logic.PL

private theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

/-! ### Weakening Span Inclusion and Resolution Form Containment -/

section SpanWeaken

/-- If every `σ : α → ZMod 2` satisfying `C₁` also satisfies `C₂`, and `C₂` is falsifiable,
then `C₁.forms ⊆ span (C₂.forms)`. -/
theorem forms_subset_span_of_weaken {α : Type*} [Finite α] [DecidableEq α]
    {C₁ C₂ : LinearClause α}
    (himp : ∀ σ : α → ZMod 2, C₁.eval σ = true → C₂.eval σ = true)
    {σ₀ : α → ZMod 2} (hC₂ : C₂.eval σ₀ = false) :
    (C₁.forms : Set (LinearForm α)) ⊆
      (Submodule.span (ZMod 2) (C₂.forms : Set (LinearForm α)) : Set (LinearForm α)) := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let M : Submodule (ZMod 2) (LinearForm α) :=
    Submodule.span (ZMod 2) (C₂.forms : Set (LinearForm α))
  let Q := LinearForm α ⧸ M
  have hfin : FiniteDimensional (ZMod 2) (LinearForm α) := by
    let e : LinearForm α ≃ₗ[ZMod 2] (α → ZMod 2) :=
      Finsupp.linearEquivFunOnFinite (ZMod 2) (ZMod 2) α
    exact e.symm.finiteDimensional
  let _ : FiniteDimensional (ZMod 2) Q := inferInstance
  let b := Module.finBasis (ZMod 2) Q
  intro f hf
  by_contra hfM
  have hmk_ne : M.mkQ f ≠ 0 := fun h0 => hfM ((Submodule.Quotient.mk_eq_zero M).1 h0)
  have hrep_ne : b.repr (M.mkQ f) ≠ 0 := fun h0 => hmk_ne (b.repr.injective (by simpa using h0))
  have hex_i : ∃ i, (b.coord i) (M.mkQ f) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hrep_ne
    ext i
    exact hall i
  obtain ⟨i, hi⟩ := hex_i
  let δ : α → ZMod 2 := fun x => (b.coord i) (M.mkQ (Finsupp.single x 1))
  have heval_δ : ∀ g : LinearForm α, g.eval δ = (b.coord i) (M.mkQ g) := by
    intro g
    have hg_eq : g = ∑ x ∈ g.support, g x • Finsupp.single x (1 : ZMod 2) := by
      ext y
      rw [Finset.sum_apply']
      simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      by_cases hy : y ∈ g.support
      · rw [Finset.sum_eq_single y]
        · simp
        · intro x _ hxy; simp [Finsupp.single_eq_of_ne hxy.symm]
        · intro hy'; exact absurd hy hy'
      · have h0 : g y = 0 := Finsupp.notMem_support_iff.1 hy
        rw [h0]
        symm
        refine Finset.sum_eq_zero fun x hx => ?_
        have hxy : x ≠ y := fun heq => hy (heq ▸ hx)
        simp [Finsupp.single_eq_of_ne hxy.symm]
    nth_rw 2 [hg_eq]
    rw [map_sum, map_sum]
    simp only [map_smul, smul_eq_mul, LinearForm.eval_eq_sum, Finsupp.sum]
    rfl
  have hC₂_δ : C₂.eval (σ₀ + δ) = false := by
    rw [LinearClause.eval_eq_false_iff] at hC₂ ⊢
    intro e he
    have hgM : e.form ∈ M :=
      Submodule.subset_span (List.mem_toFinset.2 (List.mem_map.2 ⟨e, he, rfl⟩))
    have hgd : e.form.eval δ = 0 := by
      rw [heval_δ, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero M).2 hgM, map_zero]
    rw [LinearForm.eval_add_assign, hgd, add_zero]
    exact hC₂ e he
  have hC₁_0 : C₁.eval σ₀ = false := by
    cases hc : C₁.eval σ₀ with
    | false => rfl
    | true => exact absurd (himp σ₀ hc) (by rw [hC₂]; decide)
  have hC₁_1 : C₁.eval (σ₀ + δ) = false := by
    cases hc : C₁.eval (σ₀ + δ) with
    | false => rfl
    | true => exact absurd (himp (σ₀ + δ) hc) (by rw [hC₂_δ]; decide)
  rw [Finset.mem_coe, LinearClause.mem_forms_iff] at hf
  obtain ⟨e, he, rfl⟩ := hf
  rw [LinearClause.eval_eq_false_iff] at hC₁_0 hC₁_1
  have hne0 := hC₁_0 e he
  have hne1 := hC₁_1 e he
  have hfd1 : e.form.eval δ = 1 := by
    have hfd := heval_δ e.form
    rcases zmod2_cases (e.form.eval δ) with hz | ho
    · exact absurd (hfd.symm.trans hz) hi
    · exact ho
  rw [LinearForm.eval_add_assign, hfd1] at hne1
  rcases zmod2_cases (e.form.eval σ₀) with hs | hs <;>
    rcases zmod2_cases e.rhs with hr | hr
  · exact hne0 (hs.trans hr.symm)
  · exact hne1 (by rw [hs, hr]; decide)
  · exact hne1 (by rw [hs, hr]; decide)
  · exact hne0 (hs.trans hr.symm)

theorem forms_resolvent_left_subset {α : Type*} [DecidableEq α]
    {C₁ C₂ : LinearClause α} {f : LinearForm α} {a : ZMod 2} :
    (C₁.forms : Set (LinearForm α)) ⊆
      insert f ((C₁.resolvent C₂ f a).forms : Set (LinearForm α)) := by
  intro g hg
  rw [Finset.mem_coe, LinearClause.mem_forms_iff] at hg
  rcases hg with ⟨e, he, rfl⟩
  by_cases heq : e = ⟨f, a⟩
  · subst heq; exact Set.mem_insert _ _
  · right
    rw [Finset.mem_coe, LinearClause.mem_forms_iff]
    exact ⟨e, LinearClause.mem_resolvent.2 (Or.inl ⟨he, heq⟩), rfl⟩

theorem forms_resolvent_right_subset {α : Type*} [DecidableEq α]
    {C₁ C₂ : LinearClause α} {f : LinearForm α} {a : ZMod 2} :
    (C₂.forms : Set (LinearForm α)) ⊆
      insert f ((C₁.resolvent C₂ f a).forms : Set (LinearForm α)) := by
  intro g hg
  rw [Finset.mem_coe, LinearClause.mem_forms_iff] at hg
  rcases hg with ⟨e, he, rfl⟩
  by_cases heq : e = ⟨f, a + 1⟩
  · subst heq; exact Set.mem_insert _ _
  · right
    rw [Finset.mem_coe, LinearClause.mem_forms_iff]
    exact ⟨e, LinearClause.mem_resolvent.2 (Or.inr ⟨he, heq⟩), rfl⟩

end SpanWeaken

/-! ### Determinism and Replay Properties of `LinearDesc` -/

section LinearDescPlay

variable {V : Type*} [DecidableEq V]

private theorem playStep_subAssign (H : LinearDesc V) (σ : V → Bool)
    (st : (V → Option Bool) × List V × ℕ × ℕ × Bool) (x : V) :
    SubAssign st.1 (linearPlayStep H σ st x).1 := by
  rcases st with ⟨ρ, seen, w, b, ok⟩
  rw [linearPlayStep_eq]
  split_ifs with hsome
  · exact SubAssign.refl ρ
  · have hx_none : ρ x = none := Option.not_isSome_iff_eq_none.1 hsome
    cases H.evalStep seen x <;> exact SubAssign.update_of_none ρ x _ hx_none

/-- The domain predicate, `seen` history, white coin count, and black coin count of
`linearPlayState H ρ₀ σ L` are independent of `σ`. -/
theorem linearPlayState_dom_seen_coins_indep (H : LinearDesc V) (ρ₀ : V → Option Bool)
    (σ₁ σ₂ : V → Bool) (L : List V) :
    (fun v => ((linearPlayState H ρ₀ σ₁ L).1 v).isSome) =
      (fun v => ((linearPlayState H ρ₀ σ₂ L).1 v).isSome) ∧
    (linearPlayState H ρ₀ σ₁ L).2.1 = (linearPlayState H ρ₀ σ₂ L).2.1 ∧
    (linearPlayState H ρ₀ σ₁ L).2.2.1 = (linearPlayState H ρ₀ σ₂ L).2.2.1 ∧
    (linearPlayState H ρ₀ σ₁ L).2.2.2.1 = (linearPlayState H ρ₀ σ₂ L).2.2.2.1 := by
  have hgen : ∀ (L : List V) (st₁ st₂ : (V → Option Bool) × List V × ℕ × ℕ × Bool),
      (fun v => (st₁.1 v).isSome) = (fun v => (st₂.1 v).isSome) →
      st₁.2.1 = st₂.2.1 → st₁.2.2.1 = st₂.2.2.1 → st₁.2.2.2.1 = st₂.2.2.2.1 →
      (fun v => ((L.foldl (linearPlayStep H σ₁) st₁).1 v).isSome) =
        (fun v => ((L.foldl (linearPlayStep H σ₂) st₂).1 v).isSome) ∧
      (L.foldl (linearPlayStep H σ₁) st₁).2.1 = (L.foldl (linearPlayStep H σ₂) st₂).2.1 ∧
      (L.foldl (linearPlayStep H σ₁) st₁).2.2.1 = (L.foldl (linearPlayStep H σ₂) st₂).2.2.1 ∧
      (L.foldl (linearPlayStep H σ₁) st₁).2.2.2.1 =
        (L.foldl (linearPlayStep H σ₂) st₂).2.2.2.1 := by
    intro L
    induction L with
    | nil => intro st₁ st₂ h1 h2 h3 h4; exact ⟨h1, h2, h3, h4⟩
    | cons x xs ih =>
      intro st₁ st₂ h1 h2 h3 h4
      rcases st₁ with ⟨ρ₁, s₁, w₁, b₁, ok₁⟩
      rcases st₂ with ⟨ρ₂, s₂, w₂, b₂, ok₂⟩
      dsimp only at h1 h2 h3 h4
      subst h2 h3 h4
      simp only [List.foldl_cons]
      have hsome : (ρ₁ x).isSome = (ρ₂ x).isSome := congrFun h1 x
      rw [linearPlayStep_eq, linearPlayStep_eq]
      by_cases hx : (ρ₁ x).isSome
      · have hx2 : (ρ₂ x).isSome = true := hsome ▸ hx
        simp only [hx, hx2, ↓reduceIte]
        exact ih _ _ h1 rfl rfl rfl
      · have hx1f : (ρ₁ x).isSome = false := Bool.eq_false_iff.2 hx
        have hx2f : (ρ₂ x).isSome = false := hsome ▸ hx1f
        simp only [hx1f, hx2f, Bool.false_eq_true, ↓reduceIte]
        cases H.evalStep s₁ x with
        | none =>
          refine ih _ _ (funext fun v => ?_) rfl rfl rfl
          by_cases hv : v = x <;> simp [hv, congrFun h1 v]
        | some hc =>
          refine ih _ _ (funext fun v => ?_) rfl rfl rfl
          by_cases hv : v = x <;> simp [hv, congrFun h1 v]
  exact hgen L (ρ₀, [], 0, 0, true) (ρ₀, [], 0, 0, true) rfl rfl rfl rfl

theorem linearPlayState_append_step (H : LinearDesc V) (ρ₀ : V → Option Bool)
    (σ : V → Bool) (L : List V) (x : V) :
    linearPlayState H ρ₀ σ (L ++ [x]) =
      linearPlayStep H σ (linearPlayState H ρ₀ σ L) x := by
  simp only [linearPlayState_eq_foldl H, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem linearPlayState_ok_true_of_append (H : LinearDesc V) (ρ₀ : V → Option Bool)
    (σ : V → Bool) (L : List V) (x : V)
    (hok : (linearPlayState H ρ₀ σ (L ++ [x])).2.2.2.2 = true) :
    (linearPlayState H ρ₀ σ L).2.2.2.2 = true := by
  rw [linearPlayState_append_step] at hok
  rcases hst : linearPlayState H ρ₀ σ L with ⟨ρ, s, w, b, ok⟩
  rw [hst] at hok
  cases hok_val : ok with
  | true => rfl
  | false =>
    subst hok_val
    rw [linearPlayStep_eq] at hok
    by_cases hx : (ρ x).isSome
    · simp only [hx, ↓reduceIte] at hok; cases hok
    · have hxf : (ρ x).isSome = false := Bool.eq_false_iff.2 hx
      simp only [hxf, Bool.false_eq_true, ↓reduceIte] at hok
      cases hs : H.evalStep s x with
      | none => simp only [hs] at hok; cases hok
      | some hc => simp only [hs, Bool.false_and, Bool.false_eq_true] at hok

theorem linearPlayState_white_mono_append (H : LinearDesc V) (ρ₀ : V → Option Bool)
    (σ : V → Bool) (L₁ L₂ : List V) :
    (linearPlayState H ρ₀ σ L₁).2.2.1 ≤ (linearPlayState H ρ₀ σ (L₁ ++ L₂)).2.2.1 ∧
    (linearPlayState H ρ₀ σ L₁).2.2.2.1 ≤ (linearPlayState H ρ₀ σ (L₁ ++ L₂)).2.2.2.1 := by
  have hstep : ∀ (st : (V → Option Bool) × List V × ℕ × ℕ × Bool) (x : V),
      st.2.2.1 ≤ (linearPlayStep H σ st x).2.2.1 ∧
      st.2.2.2.1 ≤ (linearPlayStep H σ st x).2.2.2.1 := fun st x => by
    rcases st with ⟨ρ, s, w, b, ok⟩
    rw [linearPlayStep_eq]
    split_ifs
    · exact ⟨le_rfl, le_rfl⟩
    · cases hs : H.evalStep s x with
      | none => exact ⟨Nat.le_succ _, le_rfl⟩
      | some hc => exact ⟨Nat.le_succ _, Nat.le_succ _⟩
  have hgen : ∀ (L₂ : List V) (st : (V → Option Bool) × List V × ℕ × ℕ × Bool),
      st.2.2.1 ≤ (L₂.foldl (linearPlayStep H σ) st).2.2.1 ∧
      st.2.2.2.1 ≤ (L₂.foldl (linearPlayStep H σ) st).2.2.2.1 := fun L₂ => by
    induction L₂ with
    | nil => intro st; exact ⟨le_rfl, le_rfl⟩
    | cons x xs ih =>
      intro st
      simp only [List.foldl_cons]
      have h1 := hstep st x
      have h2 := ih (linearPlayStep H σ st x)
      exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
  simpa [linearPlayState_eq_foldl, List.foldl_append] using hgen L₂ (linearPlayState H ρ₀ σ L₁)

theorem linearPlayState_white_add_card [Fintype V] (H : LinearDesc V) (ρ₀ : V → Option Bool)
    (σ : V → Bool) (L : List V) :
    (linearPlayState H ρ₀ σ L).2.2.1 + assignCard ρ₀ =
      assignCard (linearPlayState H ρ₀ σ L).1 := by
  induction L using List.reverseRecOn with
  | nil => simp [linearPlayState_eq_foldl]
  | append_singleton xs x ih =>
    rw [linearPlayState_append_step]
    set st := linearPlayState H ρ₀ σ xs
    rcases hst : st with ⟨ρ, s, w, b, ok⟩
    rw [linearPlayStep_eq]
    by_cases hx : (ρ x).isSome
    · simp only [hx, ↓reduceIte]
      simpa [st, hst] using ih
    · have hxf : (ρ x).isSome = false := Bool.eq_false_iff.2 hx
      have hnone : ρ x = none := Option.not_isSome_iff_eq_none.1 hx
      simp only [hxf, Bool.false_eq_true, ↓reduceIte]
      cases hs : H.evalStep s x with
      | none =>
        dsimp only
        rw [assignCard_update_none hnone]
        have ih' : w + assignCard ρ₀ = assignCard ρ := by simpa [st, hst] using ih
        omega
      | some hc =>
        dsimp only
        rw [assignCard_update_none hnone]
        have ih' : w + assignCard ρ₀ = assignCard ρ := by simpa [st, hst] using ih
        omega

theorem linearPlayState_dom_sub_and_seen [Fintype V] (H : LinearDesc V) (ρ₀ : V → Option Bool)
    (σ : V → Bool) (L : List V) :
    let st := linearPlayState H ρ₀ σ L
    assignDom st.1 = assignDom ρ₀ ∪ L.toFinset ∧
    st.2.1.toFinset ⊆ assignDom st.1 ∧
    st.2.2.1 ≤ L.length := by
  have hgen : ∀ (L : List V) (st : (V → Option Bool) × List V × ℕ × ℕ × Bool),
      st.2.1.toFinset ⊆ assignDom st.1 →
      assignDom (L.foldl (linearPlayStep H σ) st).1 = assignDom st.1 ∪ L.toFinset ∧
      (L.foldl (linearPlayStep H σ) st).2.1.toFinset ⊆
        assignDom (L.foldl (linearPlayStep H σ) st).1 ∧
      (L.foldl (linearPlayStep H σ) st).2.2.1 ≤ st.2.2.1 + L.length := by
    intro L
    induction L with
    | nil =>
      intro st hsub
      refine ⟨?_, hsub, by simp⟩
      simp
    | cons x xs ih =>
      intro st hsub
      rcases st with ⟨ρ, s, w, b, ok⟩
      dsimp only at hsub ⊢
      simp only [List.foldl_cons, List.toFinset_cons, List.length_cons]
      by_cases hx : (ρ x).isSome
      · have hst : linearPlayStep H σ (ρ, s, w, b, ok) x = (ρ, s, w, b, ok) := by
          rw [linearPlayStep_eq]; simp only [hx, ↓reduceIte]
        rw [hst]
        have hxmem : x ∈ assignDom ρ := mem_assignDom_iff.2 hx
        obtain ⟨hdom, hseen, hw⟩ := ih (ρ, s, w, b, ok) hsub
        dsimp only at hdom hseen hw
        refine ⟨?_, hseen, by omega⟩
        rw [hdom]
        ext v
        simp only [Finset.mem_union, Finset.mem_insert]
        constructor
        · rintro (h | h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        · rintro (h | rfl | h)
          · exact Or.inl h
          · exact Or.inl hxmem
          · exact Or.inr h
      · have hxf : (ρ x).isSome = false := Bool.eq_false_iff.2 hx
        have hstep_dom : ∀ bit,
            assignDom (Function.update ρ x (some bit)) = insert x (assignDom ρ) := by
          intro bit
          ext v
          simp only [mem_assignDom_iff, Finset.mem_insert]
          by_cases hvx : v = x <;> simp [hvx]
        cases hs : H.evalStep s x with
        | none =>
          have hst : linearPlayStep H σ (ρ, s, w, b, ok) x =
              (Function.update ρ x (some (σ x)), s ++ [x], w + 1, b, ok) := by
            rw [linearPlayStep_eq]; simp only [hxf, Bool.false_eq_true, ↓reduceIte, hs]
          rw [hst]
          have hsub' : (s ++ [x]).toFinset ⊆ assignDom (Function.update ρ x (some (σ x))) := by
            rw [hstep_dom]
            intro v hv
            rw [List.mem_toFinset, List.mem_append, List.mem_singleton] at hv
            rcases hv with hv | rfl
            · exact Finset.mem_insert_of_mem (hsub (List.mem_toFinset.2 hv))
            · exact Finset.mem_insert_self _ _
          obtain ⟨hdom, hseen, hw⟩ :=
            ih (Function.update ρ x (some (σ x)), s ++ [x], w + 1, b, ok) hsub'
          dsimp only at hdom hseen hw
          refine ⟨?_, hseen, by omega⟩
          rw [hdom, hstep_dom]
          ext v
          simp only [Finset.mem_union, Finset.mem_insert]
          tauto
        | some hc =>
          let bit := zmod2ToBool (hc.1.eval (fun v => boolToZMod2 (σ v)) + hc.2)
          have hst : linearPlayStep H σ (ρ, s, w, b, ok) x =
              (Function.update ρ x (some bit), s ++ [x], w + 1, b + 1,
                ok && decide (σ x = bit)) := by
            rw [linearPlayStep_eq]; simp only [hxf, Bool.false_eq_true, ↓reduceIte, hs]; rfl
          rw [hst]
          have hsub' : (s ++ [x]).toFinset ⊆ assignDom (Function.update ρ x (some bit)) := by
            rw [hstep_dom]
            intro v hv
            rw [List.mem_toFinset, List.mem_append, List.mem_singleton] at hv
            rcases hv with hv | rfl
            · exact Finset.mem_insert_of_mem (hsub (List.mem_toFinset.2 hv))
            · exact Finset.mem_insert_self _ _
          obtain ⟨hdom, hseen, hw⟩ :=
            ih (Function.update ρ x (some bit), s ++ [x], w + 1, b + 1,
              ok && decide (σ x = bit)) hsub'
          dsimp only at hdom hseen hw
          refine ⟨?_, hseen, by omega⟩
          rw [hdom, hstep_dom]
          ext v
          simp only [Finset.mem_union, Finset.mem_insert]
          tauto
  obtain ⟨h1, h2, h3⟩ := hgen L (ρ₀, [], 0, 0, true) (by simp)
  change assignDom (linearPlayState H ρ₀ σ L).1 = assignDom ρ₀ ∪ L.toFinset ∧
    (linearPlayState H ρ₀ σ L).2.1.toFinset ⊆ assignDom (linearPlayState H ρ₀ σ L).1 ∧
    (linearPlayState H ρ₀ σ L).2.2.1 ≤ L.length
  rw [linearPlayState_eq_foldl]
  exact ⟨h1, h2, by simpa using h3⟩

theorem linearPlayState_congr_of_agree_on_dom [Finite V] (H : LinearDesc V)
    {ρ₀ : V → Option Bool} {σ τ : V → Bool} {L : List V}
    (hσ₀ : ∀ v b, ρ₀ v = some b → σ v = b)
    (hok : (linearPlayState H ρ₀ σ L).2.2.2.2 = true)
    (hagr : ∀ v b, (linearPlayState H ρ₀ σ L).1 v = some b → τ v = b) :
    linearPlayState H ρ₀ τ L = linearPlayState H ρ₀ σ L := by
  let _ : Fintype V := Fintype.ofFinite V
  induction L using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs x ih =>
    have hok_xs := linearPlayState_ok_true_of_append H ρ₀ σ xs x hok
    have hsub : SubAssign (linearPlayState H ρ₀ σ xs).1
        (linearPlayState H ρ₀ σ (xs ++ [x])).1 := by
      rw [linearPlayState_append_step]
      exact playStep_subAssign H σ _ x
    have hagr_xs : ∀ v b, (linearPlayState H ρ₀ σ xs).1 v = some b → τ v = b :=
      fun v b hv => hagr v b (hsub v b hv)
    have ih_eq := ih hok_xs hagr_xs
    rw [linearPlayState_append_step, linearPlayState_append_step, ih_eq]
    set st := linearPlayState H ρ₀ σ xs
    rcases hst : st with ⟨ρ, s, w, b, ok⟩
    rw [linearPlayStep_eq, linearPlayStep_eq]
    by_cases hx : (ρ x).isSome
    · simp only [hx, ↓reduceIte]
    · have hxf : (ρ x).isSome = false := Bool.eq_false_iff.2 hx
      simp only [hxf, Bool.false_eq_true, ↓reduceIte]
      have hmatches_xs := linearPlayState_matches_full H hσ₀ xs hok_xs
      have hmatches_app := linearPlayState_matches_full H hσ₀ (xs ++ [x]) hok
      cases hs : H.evalStep s x with
      | none =>
        have hx_app : (linearPlayState H ρ₀ σ (xs ++ [x])).1 x = some (σ x) := by
          rw [linearPlayState_append_step]
          change (linearPlayStep H σ st x).1 x = some (σ x)
          rw [hst, linearPlayStep_eq]
          simp only [hxf, Bool.false_eq_true, ↓reduceIte, hs, Function.update_self]
        have hτx : τ x = σ x := hagr x (σ x) hx_app
        rw [hτx]
      | some hc =>
        have heval_eq : hc.1.eval (fun v => boolToZMod2 (τ v)) =
            hc.1.eval (fun v => boolToZMod2 (σ v)) := by
          refine LinearForm.eval_congr fun v hv => congrArg boolToZMod2 ?_
          have hvs : v ∈ s := H.support_subset s x hc.1 hc.2 hs v hv
          have hs_sub : s.toFinset ⊆ assignDom ρ := by
            have hd := (linearPlayState_dom_sub_and_seen H ρ₀ σ xs).2.1
            simpa [st, hst] using hd
          have hv_dom : v ∈ assignDom ρ := hs_sub (List.mem_toFinset.2 hvs)
          rw [mem_assignDom_iff] at hv_dom
          cases hrv : ρ v with
          | none => rw [hrv] at hv_dom; cases hv_dom
          | some bv =>
            have hτv : τ v = bv := hagr_xs v bv (by simp [st, hst, hrv])
            have hσv : σ v = bv := hmatches_xs v bv (by simp [st, hst, hrv])
            exact hτv.trans hσv.symm
        let bit := zmod2ToBool (hc.1.eval (fun v => boolToZMod2 (σ v)) + hc.2)
        have hx_app : (linearPlayState H ρ₀ σ (xs ++ [x])).1 x = some bit := by
          rw [linearPlayState_append_step]
          change (linearPlayStep H σ st x).1 x = some bit
          rw [hst, linearPlayStep_eq]
          simp only [hxf, Bool.false_eq_true, ↓reduceIte, hs, Function.update_self]
          rfl
        have hσx : σ x = bit := hmatches_app x bit hx_app
        have hτx : τ x = bit := hagr x bit hx_app
        simp only [heval_eq, hτx, hσx]

/-- Extending any `ok = true` replay prefix by `L_ext` always admits at least one `ok = true` full
completion `τ : V → Bool` agreeing with the prefix partial assignment. -/
theorem exists_full_ok_extension [Finite V] (H : LinearDesc V) {ρ₀ : V → Option Bool}
    {seen L_ext : List V} {σ₀ : V → Bool}
    (hagr : ∀ v b, ρ₀ v = some b → σ₀ v = b)
    (hok : (linearPlayState H ρ₀ σ₀ seen).2.2.2.2 = true) :
    ∃ τ : V → Bool,
      (∀ v b, (linearPlayState H ρ₀ σ₀ seen).1 v = some b → τ v = b) ∧
      (linearPlayState H ρ₀ τ (seen ++ L_ext)).2.2.2.2 = true := by
  let _ : Fintype V := Fintype.ofFinite V
  induction L_ext using List.reverseRecOn with
  | nil =>
    exact ⟨σ₀, linearPlayState_matches_full H hagr seen hok, by simpa using hok⟩
  | append_singleton xs x ih =>
    obtain ⟨τ, hτ_seen, hτ_ok⟩ := ih
    have hτ_agr0 : ∀ v b, ρ₀ v = some b → τ v = b :=
      fun v b hv => hτ_seen v b (linearPlayState_subAssign H ρ₀ σ₀ seen v b hv)
    set st := linearPlayState H ρ₀ τ (seen ++ xs)
    by_cases hx : (st.1 x).isSome
    · refine ⟨τ, hτ_seen, ?_⟩
      rw [← List.append_assoc, linearPlayState_append_step]
      change (linearPlayStep H τ st x).2.2.2.2 = true
      rcases st with ⟨ρ, s, w, b, ok⟩
      dsimp only at hx hτ_ok ⊢
      rw [linearPlayStep_eq]
      simp only [hx, ↓reduceIte]
      exact hτ_ok
    · have hxf : (st.1 x).isSome = false := Bool.eq_false_iff.2 hx
      have hx_none : st.1 x = none := Option.not_isSome_iff_eq_none.1 hx
      cases hs : H.evalStep st.2.1 x with
      | none =>
        refine ⟨τ, hτ_seen, ?_⟩
        rw [← List.append_assoc, linearPlayState_append_step]
        change (linearPlayStep H τ st x).2.2.2.2 = true
        rcases st with ⟨ρ, s, w, b, ok⟩
        dsimp only at hxf hs hτ_ok ⊢
        rw [linearPlayStep_eq]
        simp only [hxf, Bool.false_eq_true, ↓reduceIte, hs]
        exact hτ_ok
      | some hc =>
        let bit := zmod2ToBool (hc.1.eval (fun v => boolToZMod2 (τ v)) + hc.2)
        let τ' := Function.update τ x bit
        have hsub_seen : SubAssign (linearPlayState H ρ₀ σ₀ seen).1 st.1 := by
          have heq : linearPlayState H ρ₀ τ seen = linearPlayState H ρ₀ σ₀ seen :=
            linearPlayState_congr_of_agree_on_dom H hagr hok hτ_seen
          rw [← heq]
          simp only [st, linearPlayState_eq_foldl, List.foldl_append]
          have hgen : ∀ (ys : List V) (st' : (V → Option Bool) × List V × ℕ × ℕ × Bool),
              SubAssign st'.1 (ys.foldl (linearPlayStep H τ) st').1 := by
            intro ys
            induction ys with
            | nil => intro st'; exact SubAssign.refl st'.1
            | cons y ys' ihys =>
              intro st'
              simp only [List.foldl_cons]
              exact (playStep_subAssign H τ st' y).trans (ihys _)
          exact hgen xs (linearPlayState H ρ₀ τ seen)
        have hτ'_st : ∀ v b, st.1 v = some b → τ' v = b := fun v b hv => by
          have hvx : v ≠ x := fun heq => by rw [heq, hx_none] at hv; cases hv
          dsimp only [τ']
          rw [Function.update_of_ne hvx]
          exact linearPlayState_matches_full H hτ_agr0 (seen ++ xs) hτ_ok v b hv
        have hτ'_seen : ∀ v b, (linearPlayState H ρ₀ σ₀ seen).1 v = some b → τ' v = b :=
          fun v b hv => hτ'_st v b (hsub_seen v b hv)
        have hst'_eq : linearPlayState H ρ₀ τ' (seen ++ xs) = st :=
          linearPlayState_congr_of_agree_on_dom H hτ_agr0 hτ_ok hτ'_st
        have heval_eq : hc.1.eval (fun v => boolToZMod2 (τ' v)) =
            hc.1.eval (fun v => boolToZMod2 (τ v)) := by
          refine LinearForm.eval_congr fun v hv => congrArg boolToZMod2 ?_
          have hvs : v ∈ st.2.1 := H.support_subset st.2.1 x hc.1 hc.2 hs v hv
          have hs_sub := (linearPlayState_dom_sub_and_seen H ρ₀ τ (seen ++ xs)).2.1
          have hv_dom : v ∈ assignDom st.1 := hs_sub (List.mem_toFinset.2 hvs)
          have hvx : v ≠ x := fun heq => by
            subst heq
            simp [mem_assignDom_iff, hx_none] at hv_dom
          exact Function.update_of_ne hvx bit τ
        refine ⟨τ', hτ'_seen, ?_⟩
        rw [← List.append_assoc, linearPlayState_append_step, hst'_eq]
        have hx' : (st.1 x).isSome = false := hxf
        rcases st with ⟨ρ, s, w, b, ok⟩
        dsimp only at hx' hs hτ_ok heval_eq ⊢
        rw [linearPlayStep_eq]
        simp only [hx', Bool.false_eq_true, ↓reduceIte, hs, heval_eq]
        have hbit : τ' x = bit := Function.update_self x bit τ
        simp [hτ_ok, bit, hbit]

theorem gameDistance_le_of_linearPlayState [Fintype V] {φ : CNF V} {A : Set (V → Option Bool)}
    (hA : ProperSet φ A) (H : LinearDesc V) {ρ₀ : V → Option Bool} {w c : ℕ}
    (hwin : H.IsWinningFrom A ρ₀ w c) {L : List V} {σ : V → Bool}
    (hagr : ∀ v b, ρ₀ v = some b → σ v = b)
    (hw : (linearPlayState H ρ₀ σ L).2.2.1 ≤ w)
    (hok : (linearPlayState H ρ₀ σ L).2.2.2.2 = true)
    {S : Finset V} (hS : S ⊆ assignDom (linearPlayState H ρ₀ σ L).1) :
    fullToPartial σ S ∈ A ∧
    gameDistance A (H.StepFrom ρ₀) ρ₀ (fullToPartial σ S) ≤ (w : WithTop ℕ) := by
  have hreach_gen : ∀ (L' : List V),
      (linearPlayState H ρ₀ σ L').2.2.1 ≤ w →
      (linearPlayState H ρ₀ σ L').2.2.2.2 = true →
      ∃ k ≤ (linearPlayState H ρ₀ σ L').2.2.1,
        GameReachable A (H.StepFrom ρ₀) k ρ₀ (linearPlayState H ρ₀ σ L').1 := by
    intro L'
    induction L' using List.reverseRecOn with
    | nil => intro _ _; exact ⟨0, le_rfl, GameReachable.refl hwin.1⟩
    | append_singleton xs x ih =>
      intro hw_app hok_app
      have hok_xs := linearPlayState_ok_true_of_append H ρ₀ σ xs x hok_app
      have hmono := linearPlayState_white_mono_append H ρ₀ σ xs [x]
      have hw_xs : (linearPlayState H ρ₀ σ xs).2.2.1 ≤ w := hmono.1.trans hw_app
      obtain ⟨k, hk_le, hreach_xs⟩ := ih hw_xs hok_xs
      set st := linearPlayState H ρ₀ σ xs
      have happ_mem : (linearPlayState H ρ₀ σ (xs ++ [x])).1 ∈ A :=
        (hwin.2 _ σ hagr hw_app hok_app).1
      by_cases hx : (st.1 x).isSome
      · have heq : linearPlayState H ρ₀ σ (xs ++ [x]) = st := by
          rw [linearPlayState_append_step]
          change linearPlayStep H σ st x = st
          rcases st with ⟨ρ, s, w', b', ok⟩
          rw [linearPlayStep_eq]
          simp only [hx, ↓reduceIte]
        rw [heq]
        exact ⟨k, hk_le, hreach_xs⟩
      · have hxf : (st.1 x).isSome = false := Bool.eq_false_iff.2 hx
        have hx_none : st.1 x = none := Option.not_isSome_iff_eq_none.1 hx
        have hstep_rel : H.StepFrom ρ₀ st.1 (linearPlayState H ρ₀ σ (xs ++ [x])).1 := by
          cases hs : H.evalStep st.2.1 x with
          | none =>
            refine ⟨xs, σ, x, σ x, hagr, hok_xs, rfl, hx_none, ?_, rfl, hok_app⟩
            rw [linearPlayState_append_step]
            change (linearPlayStep H σ st x).1 = Function.update st.1 x (some (σ x))
            rcases st with ⟨ρ, s, w', b', ok⟩
            rw [linearPlayStep_eq]
            simp only [hxf, Bool.false_eq_true, ↓reduceIte, hs]
          | some hc =>
            let bit := zmod2ToBool (hc.1.eval (fun v => boolToZMod2 (σ v)) + hc.2)
            refine ⟨xs, σ, x, bit, hagr, hok_xs, rfl, hx_none, ?_, rfl, hok_app⟩
            rw [linearPlayState_append_step]
            change (linearPlayStep H σ st x).1 = Function.update st.1 x (some bit)
            rcases st with ⟨ρ, s, w', b', ok⟩
            rw [linearPlayStep_eq]
            simp only [hxf, Bool.false_eq_true, ↓reduceIte, hs]
            rfl
        have hw_step : (linearPlayState H ρ₀ σ (xs ++ [x])).2.2.1 = st.2.2.1 + 1 := by
          rw [linearPlayState_append_step]
          change (linearPlayStep H σ st x).2.2.1 = st.2.2.1 + 1
          rcases st with ⟨ρ, s, w', b', ok⟩
          rw [linearPlayStep_eq]
          simp only [hxf, Bool.false_eq_true, ↓reduceIte]
          cases H.evalStep s x <;> rfl
        rw [hw_step]
        exact ⟨k + 1, by omega, GameReachable.step hreach_xs hstep_rel happ_mem⟩
  obtain ⟨k, hk_le, hreach⟩ := hreach_gen L hw hok
  have hmatches := linearPlayState_matches_full H hagr L hok
  have hsub_part : SubAssign (fullToPartial σ S) (linearPlayState H ρ₀ σ L).1 := by
    intro v b hv
    rw [fullToPartial_apply] at hv
    by_cases hvS : v ∈ S
    · simp only [hvS, ↓reduceIte, Option.some.injEq] at hv
      have hvdom := hS hvS
      rw [mem_assignDom_iff] at hvdom
      cases hrv : (linearPlayState H ρ₀ σ L).1 v with
      | none => rw [hrv] at hvdom; cases hvdom
      | some bv =>
        have hsb := hmatches v bv hrv
        rw [← hv, hsb]
    · simp [hvS] at hv
  have hmem_fin : (linearPlayState H ρ₀ σ L).1 ∈ A := (hwin.2 L σ hagr hw hok).1
  have hmem_S : fullToPartial σ S ∈ A := hA.closed hmem_fin hsub_part
  exact ⟨hmem_S,
    (gameDistance_le_of_reachable (GameReachable.restrict hreach hsub_part hmem_S)).trans
    (WithTop.coe_le_coe.2 (hk_le.trans hw))⟩

end LinearDescPlay

/-! ### `𝔽₂`-Affine Stifling Counting Lemma -/

section AffineCounting

/-- Dependent coordinate tuple `t : ∀ i : Fin k, freeIdx i → ZMod 2`. -/
abbrev BlockCoord (k ℓ : ℕ) (freeIdx : Fin k → Finset (Fin ℓ)) : Type :=
  ∀ i : Fin k, freeIdx i → ZMod 2

theorem card_blockCoord (k ℓ : ℕ) (freeIdx : Fin k → Finset (Fin ℓ)) :
    Fintype.card (BlockCoord k ℓ freeIdx) = 2 ^ (∑ i : Fin k, (freeIdx i).card) := by
  classical
  dsimp only [BlockCoord]
  rw [Fintype.card_pi]
  simp only [Fintype.card_fun, Fintype.card_coe, ZMod.card, Finset.prod_pow_eq_pow_sum]

private def inlBlockCoord {k ℓ : ℕ} (freeIdx : Fin (k + 1) → Finset (Fin ℓ)) :
    (freeIdx 0 → ZMod 2) →ₗ[ZMod 2] BlockCoord (k + 1) ℓ freeIdx where
  toFun t₀ := Fin.cons t₀ (fun _ _ => 0)
  map_add' t₁ t₂ := by
    ext i j
    cases i using Fin.cases with
    | zero => rfl
    | succ i => simp
  map_smul' c t := by
    ext i j
    cases i using Fin.cases with
    | zero => rfl
    | succ i => simp

private def inrBlockCoord {k ℓ : ℕ} (freeIdx : Fin (k + 1) → Finset (Fin ℓ)) :
    BlockCoord k ℓ (fun i => freeIdx i.succ) →ₗ[ZMod 2] BlockCoord (k + 1) ℓ freeIdx where
  toFun t_rest := Fin.cons (fun _ => 0) t_rest
  map_add' t₁ t₂ := by
    ext i j
    cases i using Fin.cases with
    | zero => simp
    | succ i => rfl
  map_smul' c t := by
    ext i j
    cases i using Fin.cases with
    | zero => simp
    | succ i => rfl

private theorem fin_cons_eq_inl_add_inr {k ℓ : ℕ} (freeIdx : Fin (k + 1) → Finset (Fin ℓ))
    (t₀ : freeIdx 0 → ZMod 2) (t_rest : BlockCoord k ℓ (fun i => freeIdx i.succ)) :
    (Fin.cons t₀ t_rest : BlockCoord (k + 1) ℓ freeIdx) =
      inlBlockCoord freeIdx t₀ + inrBlockCoord freeIdx t_rest := by
  ext i j
  cases i using Fin.cases with
  | zero => simp [inlBlockCoord, inrBlockCoord]
  | succ i => simp [inlBlockCoord, inrBlockCoord]

private def affLiftCoord {k ℓ : ℕ} (freeIdx : Fin (k + 1) → Finset (Fin ℓ))
    (t₀_lin : BlockCoord k ℓ (fun i => freeIdx i.succ) →ₗ[ZMod 2] (freeIdx 0 → ZMod 2)) :
    BlockCoord k ℓ (fun i => freeIdx i.succ) →ₗ[ZMod 2] BlockCoord (k + 1) ℓ freeIdx :=
  (inlBlockCoord freeIdx).comp t₀_lin + inrBlockCoord freeIdx

/-- **Multi-block `2`-stifling counting lemma**: in any affine parametrization of `k` blocks
with at most `1` pivot coordinate per block (`|(univ \ freeIdx i)| ≤ 1`) and `2`-stifling
gadget `g`, all `k` black-coin affine targets are satisfied by at least a `2^{-k(ℓ-1)}`
fraction of tuples. -/
theorem affine_blackCoins_count {ℓ : ℕ} {g : (Fin ℓ → Bool) → Bool} (hg : IsKStifling g 2) :
    ∀ (k : ℕ) (freeIdx : Fin k → Finset (Fin ℓ)),
      (∀ i : Fin k, (Finset.univ \ freeIdx i).card ≤ 1) →
      ∀ (blockConst : Fin k → (Fin ℓ → ZMod 2))
        (blockLin : Fin k → (BlockCoord k ℓ freeIdx →ₗ[ZMod 2] (Fin ℓ → ZMod 2))),
      (∀ i t (j : freeIdx i), blockConst i j.1 + blockLin i t j.1 = t i j) →
      ∀ (targConst : Fin k → ZMod 2)
        (targLin : Fin k → (BlockCoord k ℓ freeIdx →ₗ[ZMod 2] ZMod 2)),
      2 ^ (∑ i : Fin k, (freeIdx i).card) ≤
        2 ^ (k * (ℓ - 1)) *
          (Finset.univ.filter fun t : BlockCoord k ℓ freeIdx =>
            ∀ i : Fin k, g (fun j => zmod2ToBool (blockConst i j + blockLin i t j)) =
              zmod2ToBool (targConst i + targLin i t)).card := by
  classical
  intro k
  induction k with
  | zero =>
    intro freeIdx _ blockConst blockLin _ targConst targLin
    simp only [Finset.univ_eq_empty, Finset.sum_empty, pow_zero, zero_mul, one_mul]
    have hfilt : (Finset.univ.filter fun t : BlockCoord 0 ℓ freeIdx =>
        ∀ i : Fin 0, g (fun j => zmod2ToBool (blockConst i j + blockLin i t j)) =
          zmod2ToBool (targConst i + targLin i t)) = Finset.univ :=
      Finset.filter_true_of_mem fun _ _ i => Fin.elim0 i
    rw [hfilt, Finset.card_univ, card_blockCoord]
    simp
  | succ k ih =>
    intro freeIdx hfree_card blockConst blockLin hblock_free targConst targLin
    let freeRest : Fin k → Finset (Fin ℓ) := fun i => freeIdx i.succ
    have hfreeRest_card : ∀ i : Fin k, (Finset.univ \ freeRest i).card ≤ 1 := fun i =>
      hfree_card i.succ
    let L₀ : (freeIdx 0 → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      (targLin 0).comp (inlBlockCoord freeIdx)
    let L_rest : BlockCoord k ℓ freeRest →ₗ[ZMod 2] ZMod 2 :=
      (targLin 0).comp (inrBlockCoord freeIdx)
    have hL₀_split : ∀ t₀ t_rest,
        targLin 0 (Fin.cons t₀ t_rest) = L₀ t₀ + L_rest t_rest := fun t₀ t_rest => by
      rw [fin_cons_eq_inl_add_inr, map_add]
      rfl
    have hsum_split : ∑ i : Fin (k + 1), (freeIdx i).card =
        (freeIdx 0).card + ∑ i : Fin k, (freeRest i).card := Fin.sum_univ_succ _
    have hk_mul : (k + 1) * (ℓ - 1) = (ℓ - 1) + k * (ℓ - 1) := by
      rw [Nat.succ_mul, Nat.add_comm]
    let Good := Finset.univ.filter fun t : BlockCoord (k + 1) ℓ freeIdx =>
      ∀ i : Fin (k + 1), g (fun j => zmod2ToBool (blockConst i j + blockLin i t j)) =
        zmod2ToBool (targConst i + targLin i t)
    have hfree0_sum : (freeIdx 0).card + (Finset.univ \ freeIdx 0).card = ℓ := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      have := Finset.card_le_univ (freeIdx 0)
      rw [Fintype.card_fin] at this
      omega
    by_cases hL₀ : L₀ = 0
    · -- Case 1: `targLin 0` does not depend on block 0 (`L₀ = 0`). Use 1-stifling!
      have hg1 : IsKStifling g 1 := hg.mono (by decide)
      have hex_A₀ : ∃ A₀ : Finset (Fin ℓ), Finset.univ \ freeIdx 0 ⊆ A₀ ∧ A₀.card = 1 := by
        have hcomp : 1 - (Finset.univ \ freeIdx 0).card ≤
            (Finset.univ \ (Finset.univ \ freeIdx 0)).card := by
          rw [Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)]
          have h1 := hfree_card 0
          have h2 : 2 < ℓ := hg.1
          omega
        obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hcomp
        refine ⟨(Finset.univ \ freeIdx 0) ∪ B, Finset.subset_union_left, ?_⟩
        have hdisj : Disjoint (Finset.univ \ freeIdx 0) B :=
          Finset.disjoint_left.2 fun x hx hB => (Finset.mem_sdiff.1 (hBsub hB)).2 hx
        rw [Finset.card_union_of_disjoint hdisj, hBcard]
        have h1 := hfree_card 0
        omega
      obtain ⟨A₀, hA₀_sup, hA₀_card⟩ := hex_A₀
      obtain ⟨aF, haF⟩ := hg1.2 A₀ hA₀_card.le false
      obtain ⟨aT, haT⟩ := hg1.2 A₀ hA₀_card.le true
      let S_rem := freeIdx 0 ∩ A₀
      have hS_rem_card : S_rem.card + (ℓ - 1) = (freeIdx 0).card := by
        have hpart : (freeIdx 0).card = (freeIdx 0 ∩ A₀).card + (freeIdx 0 \ A₀).card :=
          (Finset.card_inter_add_card_sdiff (freeIdx 0) A₀).symm
        have hsdiff_eq : freeIdx 0 \ A₀ = Finset.univ \ A₀ := by
          ext j
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
          constructor
          · exact fun ⟨_, hn⟩ => hn
          · intro hn
            refine ⟨?_, hn⟩
            by_contra hnf
            exact hn (hA₀_sup (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hnf⟩))
        have hcompl : (Finset.univ \ A₀).card = ℓ - 1 := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
            Fintype.card_fin, hA₀_card]
        have hsdiff_card : (freeIdx 0 \ A₀).card = (Finset.univ \ A₀).card :=
          congrArg Finset.card hsdiff_eq
        dsimp only [S_rem]
        omega
      let t₀_lin : BlockCoord k ℓ freeRest →ₗ[ZMod 2] (freeIdx 0 → ZMod 2) :=
        { toFun := fun t_rest j =>
            if j.1 ∈ A₀ then 0
            else L_rest t_rest * (boolToZMod2 (aT j.1) - boolToZMod2 (aF j.1))
          map_add' := fun t₁ t₂ => by
            ext j
            by_cases hj : j.1 ∈ A₀ <;> simp [hj, map_add, add_mul]
          map_smul' := fun c t => by
            ext j
            by_cases hj : j.1 ∈ A₀ <;> simp [hj, map_smul, smul_eq_mul, mul_assoc] }
      let t₀_const (s : S_rem → ZMod 2) : freeIdx 0 → ZMod 2 := fun j =>
        if hj : j.1 ∈ A₀ then s ⟨j.1, Finset.mem_inter.2 ⟨j.2, hj⟩⟩
        else boolToZMod2 (aF j.1) + targConst 0 * (boolToZMod2 (aT j.1) - boolToZMod2 (aF j.1))
      let embed (s : S_rem → ZMod 2) (t_rest : BlockCoord k ℓ freeRest) :
          BlockCoord (k + 1) ℓ freeIdx :=
        Fin.cons (t₀_const s + t₀_lin t_rest) t_rest
      have hembed_eq : ∀ s t_rest, embed s t_rest =
          inlBlockCoord freeIdx (t₀_const s) + affLiftCoord freeIdx t₀_lin t_rest :=
        fun s t_rest => by
          dsimp only [embed, affLiftCoord]
          rw [fin_cons_eq_inl_add_inr, map_add]
          simp only [LinearMap.add_apply, LinearMap.comp_apply, add_assoc]
      have hembed_inj : ∀ s₁ s₂ t₁ t₂, embed s₁ t₁ = embed s₂ t₂ → s₁ = s₂ ∧ t₁ = t₂ := by
        intro s₁ s₂ t₁ t₂ heq
        have hrest : t₁ = t₂ := by
          funext i j
          have := congrFun (congrFun heq i.succ) j
          simpa [embed] using this
        subst hrest
        refine ⟨funext fun ⟨j, hj⟩ => ?_, rfl⟩
        have hjfree : j ∈ freeIdx 0 := (Finset.mem_inter.1 hj).1
        have hjA : j ∈ A₀ := (Finset.mem_inter.1 hj).2
        have h0 := congrFun (congrFun heq 0) ⟨j, hjfree⟩
        dsimp only [embed] at h0
        rw [Fin.cons_zero, Fin.cons_zero] at h0
        simpa [t₀_const, t₀_lin, hjA] using h0
      have hstep_good : ∀ s t_rest,
          g (fun j => zmod2ToBool (blockConst 0 j + blockLin 0 (embed s t_rest) j)) =
            zmod2ToBool (targConst 0 + targLin 0 (embed s t_rest)) := by
        intro s t_rest
        have htarg_eq : targConst 0 + targLin 0 (embed s t_rest) =
            targConst 0 + L_rest t_rest := by
          dsimp only [embed]
          rw [hL₀_split, hL₀, LinearMap.zero_apply, zero_add]
        rw [htarg_eq]
        have hcoord : ∀ j ∉ A₀,
            zmod2ToBool (blockConst 0 j + blockLin 0 (embed s t_rest) j) =
              if targConst 0 + L_rest t_rest = 0 then aF j else aT j := by
          intro j hjA
          have hjfree : j ∈ freeIdx 0 := by
            by_contra hnf
            exact hjA (hA₀_sup (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hnf⟩))
          rw [hblock_free 0 (embed s t_rest) ⟨j, hjfree⟩]
          dsimp only [embed]
          rw [Fin.cons_zero, Pi.add_apply]
          have hval : t₀_const s ⟨j, hjfree⟩ + t₀_lin t_rest ⟨j, hjfree⟩ =
              boolToZMod2 (aF j) + (targConst 0 + L_rest t_rest) *
                (boolToZMod2 (aT j) - boolToZMod2 (aF j)) := by
            dsimp only [t₀_const, t₀_lin]
            simp only [LinearMap.coe_mk, AddHom.coe_mk, hjA, ↓reduceDIte, ↓reduceIte]
            ring
          rw [hval]
          rcases zmod2_cases (targConst 0 + L_rest t_rest) with hz | ho
          · simp [hz]
          · have : boolToZMod2 (aF j) + (1 : ZMod 2) * (boolToZMod2 (aT j) - boolToZMod2 (aF j)) =
                boolToZMod2 (aT j) := by ring
            rw [ho, this]
            simp [show (1 : ZMod 2) ≠ 0 by decide]
        rcases zmod2_cases (targConst 0 + L_rest t_rest) with hz | ho
        · rw [hz, show zmod2ToBool 0 = false from rfl]
          exact haF _ fun j hjA => by rw [hcoord j hjA]; simp [hz]
        · rw [ho, show zmod2ToBool 1 = true from rfl]
          exact haT _ fun j hjA => by rw [hcoord j hjA]; simp [ho]
      let Good_s (s : S_rem → ZMod 2) :=
        Finset.univ.filter fun t_rest : BlockCoord k ℓ freeRest =>
          ∀ i : Fin k,
            g (fun j => zmod2ToBool (blockConst i.succ j + blockLin i.succ (embed s t_rest) j)) =
              zmod2ToBool (targConst i.succ + targLin i.succ (embed s t_rest))
      have hih_s : ∀ s : S_rem → ZMod 2,
          2 ^ (∑ i : Fin k, (freeRest i).card) ≤ 2 ^ (k * (ℓ - 1)) * (Good_s s).card := by
        intro s
        have hih := ih freeRest hfreeRest_card
          (fun i j => blockConst i.succ j + blockLin i.succ (inlBlockCoord freeIdx (t₀_const s)) j)
          (fun i => (blockLin i.succ).comp (affLiftCoord freeIdx t₀_lin))
          (fun i t_rest j => by
            have heq : blockConst i.succ j.1 +
                blockLin i.succ (inlBlockCoord freeIdx (t₀_const s)) j.1 +
                ((blockLin i.succ).comp (affLiftCoord freeIdx t₀_lin)) t_rest j.1 =
                blockConst i.succ j.1 + blockLin i.succ (embed s t_rest) j.1 := by
              rw [hembed_eq, map_add]; dsimp only [LinearMap.comp_apply, Pi.add_apply]; ring
            rw [heq]
            exact hblock_free i.succ (embed s t_rest) j)
          (fun i => targConst i.succ + targLin i.succ (inlBlockCoord freeIdx (t₀_const s)))
          (fun i => (targLin i.succ).comp (affLiftCoord freeIdx t₀_lin))
        convert hih using 3
        ext t_rest
        simp only [Good_s, Finset.mem_filter, Finset.mem_univ, true_and]
        refine forall_congr' fun i => ?_
        have h1 : ∀ j, blockConst i.succ j + blockLin i.succ (embed s t_rest) j =
            (blockConst i.succ j + blockLin i.succ (inlBlockCoord freeIdx (t₀_const s)) j) +
              ((blockLin i.succ).comp (affLiftCoord freeIdx t₀_lin)) t_rest j := fun j => by
          rw [hembed_eq, map_add]; dsimp only [LinearMap.comp_apply, Pi.add_apply]; ring
        have h2 : targConst i.succ + targLin i.succ (embed s t_rest) =
            (targConst i.succ + targLin i.succ (inlBlockCoord freeIdx (t₀_const s))) +
              ((targLin i.succ).comp (affLiftCoord freeIdx t₀_lin)) t_rest := by
          rw [hembed_eq, map_add]; dsimp only [LinearMap.comp_apply]; ring
        simp_rw [h1, h2]
      have hsum_inj : (∑ s : S_rem → ZMod 2, (Good_s s).card) ≤ Good.card := by
        have hmap : (Finset.univ : Finset (S_rem → ZMod 2)).biUnion
            (fun s => (Good_s s).image (embed s)) ⊆ Good := by
          intro t ht
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at ht
          rcases ht with ⟨s, t_rest, ht_good, rfl⟩
          simp only [Good_s, Finset.mem_filter, Finset.mem_univ, true_and] at ht_good
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun i => ?_⟩
          cases i using Fin.cases with
          | zero => exact hstep_good s t_rest
          | succ i => exact ht_good i
        refine le_trans ?_ (Finset.card_le_card hmap)
        rw [Finset.card_biUnion]
        · refine Finset.sum_le_sum fun s _ => ?_
          rw [Finset.card_image_of_injective _ (fun t₁ t₂ h => (hembed_inj s s t₁ t₂ h).2)]
        · intro s₁ _ s₂ _ hne
          exact Finset.disjoint_left.2 fun t h1 h2 => by
            obtain ⟨t₁, _, rfl⟩ := Finset.mem_image.1 h1
            obtain ⟨t₂, _, heq⟩ := Finset.mem_image.1 h2
            exact hne (hembed_inj s₂ s₁ t₂ t₁ heq).1.symm
      have hsum_ih : 2 ^ S_rem.card * 2 ^ (∑ i : Fin k, (freeRest i).card) ≤
          2 ^ (k * (ℓ - 1)) * Good.card := by
        calc 2 ^ S_rem.card * 2 ^ (∑ i : Fin k, (freeRest i).card)
            = Fintype.card (S_rem → ZMod 2) * 2 ^ (∑ i : Fin k, (freeRest i).card) := by
              rw [Fintype.card_fun, Fintype.card_coe, ZMod.card]
          _ = ∑ _s : S_rem → ZMod 2, 2 ^ (∑ i : Fin k, (freeRest i).card) := by
              rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
          _ ≤ ∑ s : S_rem → ZMod 2, 2 ^ (k * (ℓ - 1)) * (Good_s s).card :=
              Finset.sum_le_sum fun s _ => hih_s s
          _ = 2 ^ (k * (ℓ - 1)) * ∑ s : S_rem → ZMod 2, (Good_s s).card := by
              rw [Finset.mul_sum]
          _ ≤ 2 ^ (k * (ℓ - 1)) * Good.card := Nat.mul_le_mul_left _ hsum_inj
      rw [hsum_split, ← hS_rem_card, add_comm S_rem.card (ℓ - 1), pow_add, pow_add, mul_assoc,
        hk_mul, pow_add]
      calc 2 ^ (ℓ - 1) * (2 ^ S_rem.card * 2 ^ (∑ i : Fin k, (freeRest i).card))
          ≤ 2 ^ (ℓ - 1) * (2 ^ (k * (ℓ - 1)) * Good.card) := Nat.mul_le_mul_left _ hsum_ih
        _ = 2 ^ (ℓ - 1) * 2 ^ (k * (ℓ - 1)) * Good.card := by ring
    · -- Case 2: `L₀ ≠ 0`. Solve for pivot `j_L` and use 2-stifling on `{j_L} ∪ (univ \ freeIdx 0)`.
      have hex_jL : ∃ jL : freeIdx 0, L₀ (Pi.single jL (1 : ZMod 2)) ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hL₀
        apply LinearMap.ext
        intro f₀
        have hf₀ : f₀ = ∑ j : freeIdx 0, f₀ j • Pi.single j (1 : ZMod 2) := by
          ext j'
          simp [Finset.sum_apply, Pi.single_apply]
        nth_rw 1 [hf₀]
        rw [map_sum]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [map_smul, hall j, smul_zero]
      obtain ⟨jL, hjL_ne⟩ := hex_jL
      have hjL_one : L₀ (Pi.single jL (1 : ZMod 2)) = 1 := by
        rcases zmod2_cases (L₀ (Pi.single jL (1 : ZMod 2))) with h0 | h1
        · exact absurd h0 hjL_ne
        · exact h1
      let A_base : Finset (Fin ℓ) := insert jL.1 (Finset.univ \ freeIdx 0)
      have hA_base_card : A_base.card ≤ 2 := by
        have h1 := hfree_card 0
        exact (Finset.card_insert_le _ _).trans (by omega)
      have hex_A₀ : ∃ A₀ : Finset (Fin ℓ), A_base ⊆ A₀ ∧ A₀.card = 2 := by
        have hcomp : 2 - A_base.card ≤ (Finset.univ \ A_base).card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
            Fintype.card_fin]
          have h2 : 2 < ℓ := hg.1
          omega
        obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hcomp
        refine ⟨A_base ∪ B, Finset.subset_union_left, ?_⟩
        have hdisj : Disjoint A_base B :=
          Finset.disjoint_left.2 fun x hx hB => (Finset.mem_sdiff.1 (hBsub hB)).2 hx
        rw [Finset.card_union_of_disjoint hdisj, hBcard]
        omega
      obtain ⟨A₀, hA₀_sup, hA₀_card⟩ := hex_A₀
      obtain ⟨aF, haF⟩ := hg.2 A₀ hA₀_card.le false
      let S_rem : Finset (Fin ℓ) := (freeIdx 0 ∩ A₀).erase jL.1
      have hjL_in_inter : jL.1 ∈ freeIdx 0 ∩ A₀ :=
        Finset.mem_inter.2 ⟨jL.2, hA₀_sup (Finset.mem_insert_self _ _)⟩
      have hS_rem_card : S_rem.card + (ℓ - 1) = (freeIdx 0).card := by
        have hpart : (freeIdx 0).card = (freeIdx 0 ∩ A₀).card + (freeIdx 0 \ A₀).card :=
          (Finset.card_inter_add_card_sdiff (freeIdx 0) A₀).symm
        have her : S_rem.card + 1 = (freeIdx 0 ∩ A₀).card :=
          Finset.card_erase_add_one hjL_in_inter
        have hsdiff_eq : freeIdx 0 \ A₀ = Finset.univ \ A₀ := by
          ext j
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
          constructor
          · exact fun ⟨_, hn⟩ => hn
          · intro hn
            refine ⟨?_, hn⟩
            by_contra hnf
            exact hn (hA₀_sup (Finset.mem_insert_of_mem
              (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hnf⟩)))
        have hcompl : (Finset.univ \ A₀).card = ℓ - 2 := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
            Fintype.card_fin, hA₀_card]
        have hsdiff_card : (freeIdx 0 \ A₀).card = (Finset.univ \ A₀).card :=
          congrArg Finset.card hsdiff_eq
        dsimp only [S_rem] at her ⊢
        have h2 : 2 < ℓ := hg.1
        omega
      let t₀_other (s : S_rem → ZMod 2) (j : freeIdx 0) : ZMod 2 :=
        if hj : j.1 ∈ S_rem then s ⟨j.1, hj⟩ else boolToZMod2 (aF j.1)
      let t₀_const (s : S_rem → ZMod 2) : freeIdx 0 → ZMod 2 := fun j =>
        if j = jL then
          targConst 0 + ∑ r ∈ Finset.univ.erase jL, t₀_other s r * L₀ (Pi.single r 1)
        else t₀_other s j
      let t₀_lin : BlockCoord k ℓ freeRest →ₗ[ZMod 2] (freeIdx 0 → ZMod 2) :=
        { toFun := fun t_rest j => if j = jL then L_rest t_rest else 0
          map_add' := fun t₁ t₂ => by
            ext j
            by_cases hj : j = jL <;> simp [hj, map_add]
          map_smul' := fun c t => by
            ext j
            by_cases hj : j = jL <;> simp [hj, map_smul] }
      let embed (s : S_rem → ZMod 2) (t_rest : BlockCoord k ℓ freeRest) :
          BlockCoord (k + 1) ℓ freeIdx :=
        Fin.cons (t₀_const s + t₀_lin t_rest) t_rest
      have hembed_eq : ∀ s t_rest, embed s t_rest =
          inlBlockCoord freeIdx (t₀_const s) + affLiftCoord freeIdx t₀_lin t_rest :=
        fun s t_rest => by
          dsimp only [embed, affLiftCoord]
          rw [fin_cons_eq_inl_add_inr, map_add]
          simp only [LinearMap.add_apply, LinearMap.comp_apply, add_assoc]
      have hembed_inj : ∀ s₁ s₂ t₁ t₂, embed s₁ t₁ = embed s₂ t₂ → s₁ = s₂ ∧ t₁ = t₂ := by
        intro s₁ s₂ t₁ t₂ heq
        have hrest : t₁ = t₂ := by
          funext i j
          have := congrFun (congrFun heq i.succ) j
          simpa [embed] using this
        subst hrest
        refine ⟨funext fun ⟨j, hj⟩ => ?_, rfl⟩
        have hjfree : j ∈ freeIdx 0 := (Finset.mem_inter.1 (Finset.mem_erase.1 hj).2).1
        have hj_ne : (⟨j, hjfree⟩ : freeIdx 0) ≠ jL := fun h =>
          (Finset.mem_erase.1 hj).1 (congrArg Subtype.val h)
        have h0 := congrFun (congrFun heq 0) ⟨j, hjfree⟩
        dsimp only [embed] at h0
        rw [Fin.cons_zero, Fin.cons_zero] at h0
        simpa [t₀_const, t₀_lin, t₀_other, hj, hj_ne] using h0
      have htarg0_zero : ∀ s t_rest, targConst 0 + targLin 0 (embed s t_rest) = 0 := by
        intro s t_rest
        dsimp only [embed]
        rw [hL₀_split]
        let v₀ := t₀_const s + t₀_lin t_rest
        have hv₀_decomp : v₀ = ∑ r : freeIdx 0, v₀ r • Pi.single r (1 : ZMod 2) := by
          ext j'; simp [Finset.sum_apply, Pi.single_apply]
        have hL₀_val : L₀ v₀ =
            v₀ jL + ∑ r ∈ Finset.univ.erase jL, v₀ r * L₀ (Pi.single r 1) := by
          nth_rw 1 [hv₀_decomp]
          rw [map_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ jL)]
          simp only [map_smul, smul_eq_mul, hjL_one, mul_one]
        have hjL_val : v₀ jL =
            targConst 0 + ∑ r ∈ Finset.univ.erase jL, t₀_other s r * L₀ (Pi.single r 1) +
              L_rest t_rest := by
          simp [v₀, t₀_const, t₀_lin]
        have hrest_val : ∑ r ∈ Finset.univ.erase jL, v₀ r * L₀ (Pi.single r 1) =
            ∑ r ∈ Finset.univ.erase jL, t₀_other s r * L₀ (Pi.single r 1) := by
          refine Finset.sum_congr rfl fun r hr => ?_
          have hrne : r ≠ jL := (Finset.mem_erase.1 hr).1
          simp [v₀, t₀_const, t₀_lin, hrne]
        rw [hL₀_val, hjL_val, hrest_val]
        have htwo : ∀ x : ZMod 2, x + x = 0 := fun x => by
          rcases zmod2_cases x with rfl | rfl <;> decide
        calc targConst 0 + (targConst 0 +
              ∑ r ∈ Finset.univ.erase jL, t₀_other s r * L₀ (Pi.single r 1) +
              L_rest t_rest +
              ∑ r ∈ Finset.univ.erase jL, t₀_other s r * L₀ (Pi.single r 1) + L_rest t_rest)
            = (targConst 0 + targConst 0) +
              ((∑ r ∈ Finset.univ.erase jL, t₀_other s r * L₀ (Pi.single r 1)) +
               (∑ r ∈ Finset.univ.erase jL, t₀_other s r * L₀ (Pi.single r 1))) +
              (L_rest t_rest + L_rest t_rest) := by ring
          _ = 0 := by simp only [htwo]
      have hstep_good : ∀ s t_rest,
          g (fun j => zmod2ToBool (blockConst 0 j + blockLin 0 (embed s t_rest) j)) =
            zmod2ToBool (targConst 0 + targLin 0 (embed s t_rest)) := by
        intro s t_rest
        rw [htarg0_zero s t_rest, show zmod2ToBool 0 = false from rfl]
        refine haF _ fun j hjA => ?_
        have hjfree : j ∈ freeIdx 0 := by
          by_contra hnf
          exact hjA (hA₀_sup (Finset.mem_insert_of_mem
            (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hnf⟩)))
        have hj_ne_jL : (⟨j, hjfree⟩ : freeIdx 0) ≠ jL := fun h => by
          apply hjA
          have heq : j = jL.1 := congrArg Subtype.val h
          rw [heq]
          exact hA₀_sup (Finset.mem_insert_self _ _)
        have hj_not_S : j ∉ S_rem :=
          fun h => hjA (Finset.mem_inter.1 (Finset.mem_erase.1 h).2).2
        rw [hblock_free 0 (embed s t_rest) ⟨j, hjfree⟩]
        dsimp only [embed]
        rw [Fin.cons_zero, Pi.add_apply]
        simp [t₀_const, t₀_lin, t₀_other, hj_ne_jL, hj_not_S]
      let Good_s (s : S_rem → ZMod 2) :=
        Finset.univ.filter fun t_rest : BlockCoord k ℓ freeRest =>
          ∀ i : Fin k,
            g (fun j => zmod2ToBool (blockConst i.succ j + blockLin i.succ (embed s t_rest) j)) =
              zmod2ToBool (targConst i.succ + targLin i.succ (embed s t_rest))
      have hih_s : ∀ s : S_rem → ZMod 2,
          2 ^ (∑ i : Fin k, (freeRest i).card) ≤ 2 ^ (k * (ℓ - 1)) * (Good_s s).card := by
        intro s
        have hih := ih freeRest hfreeRest_card
          (fun i j => blockConst i.succ j + blockLin i.succ (inlBlockCoord freeIdx (t₀_const s)) j)
          (fun i => (blockLin i.succ).comp (affLiftCoord freeIdx t₀_lin))
          (fun i t_rest j => by
            have heq : blockConst i.succ j.1 +
                blockLin i.succ (inlBlockCoord freeIdx (t₀_const s)) j.1 +
                ((blockLin i.succ).comp (affLiftCoord freeIdx t₀_lin)) t_rest j.1 =
                blockConst i.succ j.1 + blockLin i.succ (embed s t_rest) j.1 := by
              rw [hembed_eq, map_add]; dsimp only [LinearMap.comp_apply, Pi.add_apply]; ring
            rw [heq]
            exact hblock_free i.succ (embed s t_rest) j)
          (fun i => targConst i.succ + targLin i.succ (inlBlockCoord freeIdx (t₀_const s)))
          (fun i => (targLin i.succ).comp (affLiftCoord freeIdx t₀_lin))
        convert hih using 3
        ext t_rest
        simp only [Good_s, Finset.mem_filter, Finset.mem_univ, true_and]
        refine forall_congr' fun i => ?_
        have h1 : ∀ j, blockConst i.succ j + blockLin i.succ (embed s t_rest) j =
            (blockConst i.succ j + blockLin i.succ (inlBlockCoord freeIdx (t₀_const s)) j) +
              ((blockLin i.succ).comp (affLiftCoord freeIdx t₀_lin)) t_rest j := fun j => by
          rw [hembed_eq, map_add]; dsimp only [LinearMap.comp_apply, Pi.add_apply]; ring
        have h2 : targConst i.succ + targLin i.succ (embed s t_rest) =
            (targConst i.succ + targLin i.succ (inlBlockCoord freeIdx (t₀_const s))) +
              ((targLin i.succ).comp (affLiftCoord freeIdx t₀_lin)) t_rest := by
          rw [hembed_eq, map_add]; dsimp only [LinearMap.comp_apply]; ring
        simp_rw [h1, h2]
      have hsum_inj : (∑ s : S_rem → ZMod 2, (Good_s s).card) ≤ Good.card := by
        have hmap : (Finset.univ : Finset (S_rem → ZMod 2)).biUnion
            (fun s => (Good_s s).image (embed s)) ⊆ Good := by
          intro t ht
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at ht
          rcases ht with ⟨s, t_rest, ht_good, rfl⟩
          simp only [Good_s, Finset.mem_filter, Finset.mem_univ, true_and] at ht_good
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun i => ?_⟩
          cases i using Fin.cases with
          | zero => exact hstep_good s t_rest
          | succ i => exact ht_good i
        refine le_trans ?_ (Finset.card_le_card hmap)
        rw [Finset.card_biUnion]
        · refine Finset.sum_le_sum fun s _ => ?_
          rw [Finset.card_image_of_injective _ (fun t₁ t₂ h => (hembed_inj s s t₁ t₂ h).2)]
        · intro s₁ _ s₂ _ hne
          exact Finset.disjoint_left.2 fun t h1 h2 => by
            obtain ⟨t₁, _, rfl⟩ := Finset.mem_image.1 h1
            obtain ⟨t₂, _, heq⟩ := Finset.mem_image.1 h2
            exact hne (hembed_inj s₂ s₁ t₂ t₁ heq).1.symm
      have hsum_ih : 2 ^ S_rem.card * 2 ^ (∑ i : Fin k, (freeRest i).card) ≤
          2 ^ (k * (ℓ - 1)) * Good.card := by
        calc 2 ^ S_rem.card * 2 ^ (∑ i : Fin k, (freeRest i).card)
            = Fintype.card (S_rem → ZMod 2) * 2 ^ (∑ i : Fin k, (freeRest i).card) := by
              rw [Fintype.card_fun, Fintype.card_coe, ZMod.card]
          _ = ∑ _s : S_rem → ZMod 2, 2 ^ (∑ i : Fin k, (freeRest i).card) := by
              rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
          _ ≤ ∑ s : S_rem → ZMod 2, 2 ^ (k * (ℓ - 1)) * (Good_s s).card :=
              Finset.sum_le_sum fun s _ => hih_s s
          _ = 2 ^ (k * (ℓ - 1)) * ∑ s : S_rem → ZMod 2, (Good_s s).card := by
              rw [Finset.mul_sum]
          _ ≤ 2 ^ (k * (ℓ - 1)) * Good.card := Nat.mul_le_mul_left _ hsum_inj
      rw [hsum_split, ← hS_rem_card, add_comm S_rem.card (ℓ - 1), pow_add, pow_add, mul_assoc,
        hk_mul, pow_add]
      calc 2 ^ (ℓ - 1) * (2 ^ S_rem.card * 2 ^ (∑ i : Fin k, (freeRest i).card))
          ≤ 2 ^ (ℓ - 1) * (2 ^ (k * (ℓ - 1)) * Good.card) := Nat.mul_le_mul_left _ hsum_ih
        _ = 2 ^ (ℓ - 1) * 2 ^ (k * (ℓ - 1)) * Good.card := by ring

end AffineCounting

end Papers.lipics_itcs_2026_81
