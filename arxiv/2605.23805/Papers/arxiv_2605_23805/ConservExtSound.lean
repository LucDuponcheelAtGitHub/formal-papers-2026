module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melissa Antonelli, Arnaud Durand, Rui Li,
   "Recursion and proof theoretical characterizations of small circuit classes with modulo
   counting via discrete differential equations (long version)", arXiv:2605.23805v1,
   https://arxiv.org/abs/2605.23805v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_23805.ConservExtElim2
import Mathlib.Tactic.FinCases

/-!
# Soundness Support for Conservative Extensions (`arXiv:2605.23805`, Sec. 4.1 & 4.3)

This module establishes the extended equivalence `ext_elimF_iff` (`φ ↔ embedF (elimF E φ)` in
`ExtDerives pm E`) together with the factored translation helpers for `(BC)`, `n-PIND` step
formulas, bounded unique existence, and free-variable freshness used by `ConservExt.lean`.

## Main results

* `ext_elimF_iff`: every extended formula `φ` is provably equivalent in `ExtDerives pm E` to
  `embedF (elimF E φ)`.
* `elimF_pindStepA_iff`: translation of the `n-PIND` step formula under `elimF E`.
* `derives_elimF_bitComp`: soundness of the extended `(BC)` axiom under `elimF E`.
* `derives_bdExUnique_of_elimF`: lifting extended `eBdExUnique` into base `bdExUnique`.
-/

namespace Papers.arxiv_2605_23805

open FirstOrder FirstOrder.Language

public section

private theorem subst_notMem_cs {L : Language} {x : ℕ} {t s : L.Term ℕ}
    (hx : x ∉ t.varFinset) :
    t.subst (fun v => if v = x then s else Term.var v) = t :=
  substTerm1_of_notMem hx

private theorem cut1_cs {Γ Δ : List (L_TAC0.Formula ℕ)} (φ : L_TAC0.Formula ℕ)
    (h1 : Derives tac0Spec Γ [φ]) (h2 : Derives tac0Spec (φ :: Γ) Δ) :
    Derives tac0Spec Γ Δ :=
  Derives.cut (T := tac0Spec) φ
    (h1.weakR_subset fun _ h => by
      rcases List.mem_singleton.mp h with rfl; exact List.mem_cons_self)
    h2

private theorem ext_cut1_cs {pm : Option ℕ} {k : ℕ} {E : ExtDefSpec pm k}
    {Γ Δ : List ((extTacLang k E.ar).Formula ℕ)} (φ : (extTacLang k E.ar).Formula ℕ)
    (h1 : ExtDerives pm E Γ [φ]) (h2 : ExtDerives pm E (φ :: Γ) Δ) :
    ExtDerives pm E Γ Δ :=
  ExtDerives.cut φ
    (h1.weakR_subset fun _ h => by
      rcases List.mem_singleton.mp h with rfl; exact List.mem_cons_self)
    h2

private theorem subst_eEqF_cs {k : ℕ} {ar : Fin k → ℕ}
    (t₁ t₂ : (extTacLang k ar).Term ℕ) (σ : ℕ → (extTacLang k ar).Term ℕ) :
    (eEqF t₁ t₂).subst σ = eEqF (t₁.subst σ) (t₂.subst σ) := by
  have ht : ∀ t : (extTacLang k ar).Term ℕ,
      (t.relabel (Sum.inl : ℕ → ℕ ⊕ Fin 0)).subst
        (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr)) =
      (t.subst σ).relabel Sum.inl := by
    intro t; induction t with
    | var v => rfl
    | func f ts ih => simp only [Term.relabel, Term.subst]; congr 1; funext j; exact ih j
  change BoundedFormula.equal _ _ = BoundedFormula.equal _ _
  dsimp only; rw [ht, ht]

private theorem subst_eLeF_cs {k : ℕ} {ar : Fin k → ℕ}
    (t₁ t₂ : (extTacLang k ar).Term ℕ) (σ : ℕ → (extTacLang k ar).Term ℕ) :
    (eLeF t₁ t₂).subst σ = eLeF (t₁.subst σ) (t₂.subst σ) := by
  have ht : ∀ t : (extTacLang k ar).Term ℕ,
      (t.relabel (Sum.inl : ℕ → ℕ ⊕ Fin 0)).subst
        (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr)) =
      (t.subst σ).relabel Sum.inl := by
    intro t; induction t with
    | var v => rfl
    | func f ts ih => simp only [Term.relabel, Term.subst]; congr 1; funext j; exact ih j
  change BoundedFormula.rel (L := extTacLang k ar) TacRel.le _ =
    BoundedFormula.rel (L := extTacLang k ar) TacRel.le _
  congr 1; funext i; fin_cases i <;> simp [ht]

private theorem mem0_cs {α : Type*} {a : α} {l : List α} : a ∈ a :: l := List.mem_cons_self
private theorem mem1_cs {α : Type*} {a b : α} {l : List α} : b ∈ a :: b :: l :=
  List.mem_cons_of_mem _ List.mem_cons_self
private theorem mem2_cs {α : Type*} {a b c : α} {l : List α} : c ∈ a :: b :: c :: l :=
  List.mem_cons_of_mem _ mem1_cs
private theorem mem3_cs {α : Type*} {a b c d : α} {l : List α} : d ∈ a :: b :: c :: d :: l :=
  List.mem_cons_of_mem _ mem2_cs
private theorem mem4_cs {α : Type*} {a b c d e : α} {l : List α} :
    e ∈ a :: b :: c :: d :: e :: l :=
  List.mem_cons_of_mem _ mem3_cs
private theorem mem5_cs {α : Type*} {a b c d e f : α} {l : List α} :
    f ∈ a :: b :: c :: d :: e :: f :: l :=
  List.mem_cons_of_mem _ mem4_cs
private theorem mem6_cs {α : Type*} {a b c d e f g : α} {l : List α} :
    g ∈ a :: b :: c :: d :: e :: f :: g :: l :=
  List.mem_cons_of_mem _ mem5_cs
private theorem mem7_cs {α : Type*} {a b c d e f g h : α} {l : List α} :
    h ∈ a :: b :: c :: d :: e :: f :: g :: h :: l :=
  List.mem_cons_of_mem _ mem6_cs
private theorem mem8_cs {α : Type*} {a b c d e f g h i : α} {l : List α} :
    i ∈ a :: b :: c :: d :: e :: f :: g :: h :: i :: l :=
  List.mem_cons_of_mem _ mem7_cs

private theorem cast_head_cs {Γ : List (L_TAC0.Formula ℕ)} {φ ψ : L_TAC0.Formula ℕ}
    (h : φ = ψ) (d : Derives tac0Spec Γ [φ]) : Derives tac0Spec Γ [ψ] := h ▸ d

private theorem cast_l0_cs {Γ Δ : List (L_TAC0.Formula ℕ)} {φ ψ : L_TAC0.Formula ℕ}
    (h : φ = ψ) (d : Derives tac0Spec (φ :: Γ) Δ) : Derives tac0Spec (ψ :: Γ) Δ := h ▸ d

private theorem permL_cs {Γ₁ Γ₂ Δ : List (L_TAC0.Formula ℕ)} (hp : Γ₁.Perm Γ₂)
    (d : Derives tac0Spec Γ₁ Δ) : Derives tac0Spec Γ₂ Δ := Derives.permL (T := tac0Spec) hp d

private theorem andL_cs {Γ Δ : List (L_TAC0.Formula ℕ)} {φ ψ : L_TAC0.Formula ℕ}
    (d : Derives tac0Spec (φ :: ψ :: Γ) Δ) : Derives tac0Spec (φ ⊓ ψ :: Γ) Δ :=
  Derives.andL (T := tac0Spec) d

private theorem andR_cs {Γ : List (L_TAC0.Formula ℕ)} {φ ψ : L_TAC0.Formula ℕ}
    (d1 : Derives tac0Spec Γ [φ]) (d2 : Derives tac0Spec Γ [ψ]) :
    Derives tac0Spec Γ [φ ⊓ ψ] := Derives.andR (T := tac0Spec) d1 d2

private theorem impR_cs {Γ Δ : List (L_TAC0.Formula ℕ)} (φ ψ : L_TAC0.Formula ℕ)
    (d : Derives tac0Spec (φ :: Γ) (ψ :: Δ)) : Derives tac0Spec Γ (φ.imp ψ :: Δ) :=
  Derives.impR (T := tac0Spec) φ ψ d

private theorem notL_cs {Γ Δ : List (L_TAC0.Formula ℕ)} {φ : L_TAC0.Formula ℕ}
    (d : Derives tac0Spec Γ (φ :: Δ)) : Derives tac0Spec (φ.not :: Γ) Δ :=
  Derives.notL (T := tac0Spec) d

private theorem notR_cs {Γ Δ : List (L_TAC0.Formula ℕ)} {φ : L_TAC0.Formula ℕ}
    (d : Derives tac0Spec (φ :: Γ) Δ) : Derives tac0Spec Γ (φ.not :: Δ) :=
  Derives.notR (T := tac0Spec) d

private theorem exR_cs {Γ Δ : List (L_TAC0.Formula ℕ)} (x : ℕ) (t : L_TAC0.Term ℕ)
    (φ : L_TAC0.Formula ℕ) (d : Derives tac0Spec Γ (subst1 x t φ :: Δ)) :
    Derives tac0Spec Γ (exVar x φ :: Δ) := Derives.exR (T := tac0Spec) x t φ d

private theorem iffR_cs {Γ : List (L_TAC0.Formula ℕ)} {φ ψ : L_TAC0.Formula ℕ}
    (d1 : Derives tac0Spec (φ :: Γ) [ψ]) (d2 : Derives tac0Spec (ψ :: Γ) [φ]) :
    Derives tac0Spec Γ [φ.iff ψ] := Derives.iffR (T := tac0Spec) d1 d2

private theorem subst1_d_cs {Γ Δ : List (L_TAC0.Formula ℕ)} (x : ℕ) (t : L_TAC0.Term ℕ)
    (h : Derives tac0Spec Γ Δ) :
    Derives tac0Spec (Γ.map (fun φ : L_TAC0.Formula ℕ => subst1 x t φ))
      (Δ.map (fun φ : L_TAC0.Formula ℕ => subst1 x t φ)) :=
  Derives.subst1 (T := tac0Spec) x t h

private theorem weakL0_cs {Γ Δ : List (L_TAC0.Formula ℕ)}
    (h : Derives tac0Spec [] Δ) : Derives tac0Spec Γ Δ :=
  h.weakL_subset fun _ hφ => absurd hφ List.not_mem_nil

private theorem weakL1_cs {a : L_TAC0.Formula ℕ} {Γ Δ : List (L_TAC0.Formula ℕ)}
    (ha : a ∈ Γ) (h : Derives tac0Spec [a] Δ) : Derives tac0Spec Γ Δ :=
  h.weakL_subset fun _ hφ => by rcases List.mem_singleton.mp hφ with rfl; exact ha

private theorem weakL2_cs {a b : L_TAC0.Formula ℕ} {Γ Δ : List (L_TAC0.Formula ℕ)}
    (ha : a ∈ Γ) (hb : b ∈ Γ) (h : Derives tac0Spec [a, b] Δ) : Derives tac0Spec Γ Δ :=
  h.weakL_subset fun _ hφ => by
    rcases List.mem_cons.mp hφ with rfl | hφ
    · exact ha
    · rcases List.mem_singleton.mp hφ with rfl; exact hb

private theorem weakL_sub_cs {Γ Γ' Δ : List (L_TAC0.Formula ℕ)}
    (hsub : ∀ φ ∈ Γ, φ ∈ Γ') (h : Derives tac0Spec Γ Δ) : Derives tac0Spec Γ' Δ :=
  h.weakL_subset hsub

private theorem of_mem_cs {Γ Δ : List (L_TAC0.Formula ℕ)} {φ : L_TAC0.Formula ℕ}
    (h1 : φ ∈ Γ) (h2 : φ ∈ Δ) : Derives tac0Spec Γ Δ :=
  Derives.of_mem (T := tac0Spec) h1 h2

private theorem exL_cs {Γ Δ : List (L_TAC0.Formula ℕ)} (x y : ℕ) (φ : L_TAC0.Formula ℕ)
    (hΓ : FreshForList y Γ) (hΔ : FreshForList y Δ) (hφ : y ∉ (exVar x φ).freeVarFinset)
    (h : Derives tac0Spec (subst1 x (varT y) φ :: Γ) Δ) :
    Derives tac0Spec (exVar x φ :: Γ) Δ :=
  Derives.exL (T := tac0Spec) x y φ hΓ hΔ hφ h

private theorem eqRw1_cs {Γ : List (L_TAC0.Formula ℕ)} (x : ℕ) (s t : L_TAC0.Term ℕ)
    (φ : L_TAC0.Formula ℕ) (h1 : Derives tac0Spec Γ [eqF s t])
    (h2 : Derives tac0Spec Γ [subst1 x s φ]) : Derives tac0Spec Γ [subst1 x t φ] :=
  Derives.eqRewriteR (T := tac0Spec) x s t φ h1 h2

private theorem allR_cs {Γ Δ : List (L_TAC0.Formula ℕ)} (x a : ℕ) (φ : L_TAC0.Formula ℕ)
    (hΓ : FreshForList a Γ) (hΔ : FreshForList a Δ) (hφ : a ∉ (allVar x φ).freeVarFinset)
    (h : Derives tac0Spec Γ (subst1 x (varT a) φ :: Δ)) :
    Derives tac0Spec Γ (allVar x φ :: Δ) :=
  Derives.allR (T := tac0Spec) x a φ hΓ hΔ hφ h

private theorem allL_cs {Γ Δ : List (L_TAC0.Formula ℕ)} (x : ℕ) (t : L_TAC0.Term ℕ)
    (φ : L_TAC0.Formula ℕ) (h : Derives tac0Spec (subst1 x t φ :: Γ) Δ) :
    Derives tac0Spec (allVar x φ :: Γ) Δ :=
  Derives.allL (T := tac0Spec) x t φ h

private theorem ext_weakL0_cs {pm : Option ℕ} {k : ℕ} {E : ExtDefSpec pm k}
    {Γ Δ : List ((extTacLang k E.ar).Formula ℕ)}
    (h : ExtDerives pm E [] Δ) : ExtDerives pm E Γ Δ :=
  h.weakL_subset fun _ hφ => absurd hφ List.not_mem_nil

private theorem embedT_func0_cs {k : ℕ} {ar : Fin k → ℕ} (f : TacFunc false 0) :
    embedT (ar := ar) (Term.func f Fin.elim0) = Term.func (ExtTacFunc.base f) Fin.elim0 := by
  simp only [embedT_eq_onTerm, LHom.onTerm]; congr 1; funext i; exact Fin.elim0 i

private theorem embedT_func1_cs {k : ℕ} {ar : Fin k → ℕ} (f : TacFunc false 1) (t : L_TAC0.Term ℕ) :
    embedT (ar := ar) (Term.func f ![t]) = Term.func (ExtTacFunc.base f) ![embedT t] := by
  simp only [embedT_eq_onTerm, LHom.onTerm]; congr 1; funext j; fin_cases j; rfl

private theorem embedT_func2_cs {k : ℕ} {ar : Fin k → ℕ} (f : TacFunc false 2)
    (s t : L_TAC0.Term ℕ) :
    embedT (ar := ar) (Term.func f ![s, t]) =
      Term.func (ExtTacFunc.base f) ![embedT s, embedT t] := by
  simp only [embedT_eq_onTerm, LHom.onTerm]; congr 1; funext j; fin_cases j <;> rfl

/-! ### Free-Variable, Substitution, and Term-Graph Helpers -/

theorem subst1_self_var {L : FirstOrder.Language} (x : ℕ) (φ : L.Formula ℕ) :
    subst1 x (Term.var x) φ = φ := by
  have hfn : (fun v => if v = x then (Term.var x : L.Term ℕ) else Term.var v) = Term.var := by
    funext v; by_cases hv : v = x <;> simp [hv]
  change φ.subst _ = _; rw [hfn, formula_subst_var]

theorem mem_relabel_inl_varFinsetLeft {L : FirstOrder.Language} {z : ℕ} (u : L.Term ℕ)
    (hz : z ∈ u.varFinset) : z ∈ (u.relabel (Sum.inl : ℕ → ℕ ⊕ Fin 0)).varFinsetLeft := by
  induction u with
  | var y => simpa [Term.varFinset, Term.relabel, Term.varFinsetLeft] using hz
  | func f us ih =>
    simp only [Term.varFinset, Term.relabel, Term.varFinsetLeft,
      Finset.mem_biUnion, Finset.mem_univ, true_and] at hz ⊢
    obtain ⟨j, hj⟩ := hz; exact ⟨j, ih j hj⟩

theorem freshForList_map_elimF_of_sup_lt {pm : Option ℕ} {k : ℕ} (E : ExtDefSpec pm k)
    (u : ℕ) (l : List ((extTacLang k E.ar).Formula ℕ))
    (hlt : (l.foldr (fun (χ : (extTacLang k E.ar).Formula ℕ) acc => χ.freeVarFinset ∪ acc)
      ∅).sup _root_.id < u) :
    FreshForList u (l.map (elimF E)) := by
  intro ψ hψ hm
  obtain ⟨χ, hχ, rfl⟩ := List.mem_map.mp hψ
  have hχm : u ∈ χ.freeVarFinset := elimF_freeVarFinset E χ hm
  have hmem_fold : ∀ (ls : List ((extTacLang k E.ar).Formula ℕ)), χ ∈ ls →
      u ∈ ls.foldr (fun (θ : (extTacLang k E.ar).Formula ℕ) acc => θ.freeVarFinset ∪ acc) ∅ := by
    intro ls; induction ls with
    | nil => intro h; exact nomatch h
    | cons a tl iht =>
      intro h; rcases List.mem_cons.mp h with rfl | htl
      · exact Finset.mem_union_left _ hχm
      · exact Finset.mem_union_right _ (iht htl)
  have hle : u ≤ (l.foldr (fun (θ : (extTacLang k E.ar).Formula ℕ) acc =>
      θ.freeVarFinset ∪ acc) ∅).sup _root_.id :=
    Finset.le_sup (f := _root_.id) (hmem_fold l hχ)
  omega

private theorem termGraph_unary_embed {pm : Option ℕ} {k : ℕ} (E : ExtDefSpec pm k)
    (f : TacFunc false 1) (t : (extTacLang k E.ar).Term ℕ) (s : L_TAC0.Term ℕ) :
    Derives tac0Spec [termGraph E t s]
      [termGraph E (Term.func (ExtTacFunc.base f) ![t]) (Term.func f ![s])] := by
  let z := max (t.varFinset.sup _root_.id) (s.varFinset.sup _root_.id) + 1
  have hz_s : z ∉ s.varFinset := fun h => by
    have hle : z ≤ s.varFinset.sup _root_.id := Finset.le_sup (f := _root_.id) h; omega
  have hz_fs : z ∉ (Term.func f ![s]).varFinset := fun h => by
    simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and] at h
    obtain ⟨j, hj⟩ := h; fin_cases j; exact hz_s hj
  have hsub_t : substTerm1 z t (Term.func (ExtTacFunc.base f) ![eVarT z]) =
      Term.func (ExtTacFunc.base f) ![t] := by
    simp only [substTerm1_eq_subst, Term.subst]; congr 1; funext j; fin_cases j; simp [Term.subst]
  have h1 : Derives tac0Spec [eqF (Term.func f ![s]) (Term.func f ![varT z])]
      [termGraph E (Term.func (ExtTacFunc.base f) ![eVarT z]) (Term.func f ![s])] := by
    have h := termGraph_embed_mpr E (Term.func f ![varT z]) (Term.func f ![s])
    have hemb : embedT (ar := E.ar) (Term.func f ![varT z]) =
        Term.func (ExtTacFunc.base f) ![eVarT z] := embedT_func1_cs f (varT z)
    exact cast_head_cs (congrArg (fun u => termGraph E u (Term.func f ![s])) hemb) h
  have h2 : Derives tac0Spec [subst1 z s (eqF (Term.func f ![s]) (Term.func f ![varT z]))]
      [subst1 z s (termGraph E (Term.func (ExtTacFunc.base f) ![eVarT z]) (Term.func f ![s]))] :=
    subst1_d_cs z s h1
  have heq_sub : subst1 z s (eqF (Term.func f ![s]) (Term.func f ![varT z])) =
      eqF (Term.func f ![s]) (Term.func f ![s]) := by
    rw [subst1, subst_eqF, subst_notMem_cs hz_fs]
    congr 1; simp only [Term.subst]; congr 1; funext j; fin_cases j; simp [Term.subst]
  have hbase : Derives tac0Spec []
      [subst1 z s (termGraph E (Term.func (ExtTacFunc.base f) ![eVarT z]) (Term.func f ![s]))] :=
    cut1_cs _ (.eqRefl (T := tac0Spec) _) (cast_l0_cs heq_sub h2)
  have hmpr : Derives tac0Spec
      [termGraph E t s,
        subst1 z s (termGraph E (Term.func (ExtTacFunc.base f) ![eVarT z]) (Term.func f ![s]))]
      [termGraph E (Term.func (ExtTacFunc.base f) ![t]) (Term.func f ![s])] :=
    cast_head_cs (congrArg (fun u => termGraph E u (Term.func f ![s])) hsub_t)
      (termGraph_subst_mpr E (Term.func (ExtTacFunc.base f) ![eVarT z]) t z s
        (Term.func f ![s]) hz_fs)
  exact cut1_cs _ (weakL0_cs hbase) (weakL2_cs mem1_cs mem0_cs hmpr)

theorem termGraph_len {pm : Option ℕ} {k : ℕ} (E : ExtDefSpec pm k)
    (t : (extTacLang k E.ar).Term ℕ) (s : L_TAC0.Term ℕ) :
    Derives tac0Spec [termGraph E t s] [termGraph E (eLenT t) (lenT s)] :=
  termGraph_unary_embed E .len t s

private theorem termGraph_pad_one {pm : Option ℕ} {k : ℕ} (E : ExtDefSpec pm k)
    (t : (extTacLang k E.ar).Term ℕ) (s : L_TAC0.Term ℕ) :
    Derives tac0Spec [termGraph E t s] [termGraph E (ePadT eOneT t) (padT oneT s)] := by
  let z := max (t.varFinset.sup _root_.id) (s.varFinset.sup _root_.id) + 1
  have hz_s : z ∉ s.varFinset := fun h => by
    have hle : z ≤ s.varFinset.sup _root_.id := Finset.le_sup (f := _root_.id) h; omega
  have hz_ps : z ∉ (padT oneT s).varFinset := fun h => by
    simp only [oneT_eq_func, Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and] at h
    obtain ⟨j, hj⟩ := h; fin_cases j
    · simp [Term.varFinset] at hj
    · exact hz_s hj
  have hsub_t : substTerm1 z t (ePadT eOneT (eVarT z)) = ePadT eOneT t := by
    simp only [substTerm1_eq_subst, Term.subst]; congr 1; funext j; fin_cases j
    · change (eOneT (ar := E.ar)).subst _ = eOneT (ar := E.ar)
      simp only [Term.subst]; congr 1; funext i; exact Fin.elim0 i
    · simp [Term.subst]
  have h1 : Derives tac0Spec [eqF (padT oneT s) (padT oneT (varT z))]
      [termGraph E (ePadT eOneT (eVarT z)) (padT oneT s)] := by
    have h := termGraph_embed_mpr E (padT oneT (varT z)) (padT oneT s)
    have hemb : embedT (ar := E.ar) (padT oneT (varT z)) = ePadT eOneT (eVarT z) := by
      rw [embedT_func2_cs, embedT_func0_cs]; rfl
    exact cast_head_cs (congrArg (fun u => termGraph E u (padT oneT s)) hemb) h
  have h2 : Derives tac0Spec [subst1 z s (eqF (padT oneT s) (padT oneT (varT z)))]
      [subst1 z s (termGraph E (ePadT eOneT (eVarT z)) (padT oneT s))] :=
    subst1_d_cs z s h1
  have heq_sub : subst1 z s (eqF (padT oneT s) (padT oneT (varT z))) =
      eqF (padT oneT s) (padT oneT s) := by
    rw [subst1, subst_eqF, subst_notMem_cs hz_ps]
    congr 1; simp only [padT_eq_func, Term.subst]; congr 1; funext j; fin_cases j
    · change (oneT (b := false)).subst _ = oneT (b := false)
      simp only [oneT_eq_func, Term.subst]; congr 1; funext i; exact Fin.elim0 i
    · simp [Term.subst]
  have hbase : Derives tac0Spec []
      [subst1 z s (termGraph E (ePadT eOneT (eVarT z)) (padT oneT s))] :=
    cut1_cs _ (.eqRefl (T := tac0Spec) _) (cast_l0_cs heq_sub h2)
  have hmpr : Derives tac0Spec
      [termGraph E t s, subst1 z s (termGraph E (ePadT eOneT (eVarT z)) (padT oneT s))]
      [termGraph E (ePadT eOneT t) (padT oneT s)] :=
    cast_head_cs (congrArg (fun u => termGraph E u (padT oneT s)) hsub_t)
      (termGraph_subst_mpr E (ePadT eOneT (eVarT z)) t z s (padT oneT s) hz_ps)
  exact cut1_cs _ (weakL0_cs hbase) (weakL2_cs mem1_cs mem0_cs hmpr)

/-- Any `elimF E (eLeF (eVarT x) s)` implies `leF (varT x) (boundTerm E s)` in `TAC⁰`. -/
theorem elimF_leF_implies_bound {pm : Option ℕ} {k : ℕ} (E : ExtDefSpec pm k)
    (x : ℕ) (s : (extTacLang k E.ar).Term ℕ) :
    Derives tac0Spec [elimF E (eLeF (eVarT x) s)] [leF (varT x) (boundTerm E s)] := by
  let u₁ := max x (s.varFinset.sup _root_.id) + 1
  let u₂ := u₁ + 1
  have hu1_x : u₁ ∉ (eVarT (ar := E.ar) x).varFinset := by
    simp only [Term.varFinset, Finset.mem_singleton, u₁]; omega
  have hu1_s : u₁ ∉ s.varFinset := fun h => by
    have hle : u₁ ≤ s.varFinset.sup _root_.id := Finset.le_sup (f := _root_.id) h; omega
  have hu2_x : u₂ ∉ (eVarT (ar := E.ar) x).varFinset := by
    simp only [Term.varFinset, Finset.mem_singleton, u₂, u₁]; omega
  have hu2_s : u₂ ∉ s.varFinset := fun h => by
    have hle : u₂ ≤ s.varFinset.sup _root_.id := Finset.le_sup (f := _root_.id) h; omega
  refine derives_elimF_leF_elim E (eVarT x) s u₁ u₂ (by omega)
    hu1_x hu1_s hu2_x hu2_s (fun _ h => nomatch h)
    (fun φ hφ hm => by
      rcases List.mem_singleton.mp hφ with rfl
      simp only [Relations.formula, Relations.boundedFormula, BoundedFormula.freeVarFinset,
        Finset.mem_biUnion, Finset.mem_univ, true_and] at hm
      obtain ⟨l, hl⟩ := hm; fin_cases l
      · have h' : u₁ ∈ (varT (b := false) x).varFinset := relabel_varFinsetLeft_subset _ hl
        simp only [Term.varFinset, Finset.mem_singleton] at h'; omega
      · exact hu1_s (boundTerm_varFinset E s (relabel_varFinsetLeft_subset _ hl)))
    (fun _ h => nomatch h)
    (fun φ hφ hm => by
      rcases List.mem_singleton.mp hφ with rfl
      simp only [Relations.formula, Relations.boundedFormula, BoundedFormula.freeVarFinset,
        Finset.mem_biUnion, Finset.mem_univ, true_and] at hm
      obtain ⟨l, hl⟩ := hm; fin_cases l
      · have h' : u₂ ∈ (varT (b := false) x).varFinset := relabel_varFinsetLeft_subset _ hl
        simp only [Term.varFinset, Finset.mem_singleton] at h'; omega
      · exact hu2_s (boundTerm_varFinset E s (relabel_varFinsetLeft_subset _ hl))) ?_
  refine cast_l0_cs (termGraph_var E x (varT u₁)).symm ?_
  have hle_b : Derives tac0Spec [eqF (varT u₁) (varT x), termGraph E s (varT u₂),
      leF (varT u₁) (varT u₂)] [leF (varT u₁) (boundTerm E s)] :=
    derives_leTrans _ (varT u₂) _ (of_mem_cs mem2_cs mem0_cs)
      (weakL1_cs mem1_cs (termGraph_le_bound E s (varT u₂)))
  have hsf : subst1 u₁ (varT u₁) (leF (varT u₁) (boundTerm E s)) =
      leF (varT u₁) (boundTerm E s) := by
    rw [subst1, subst_leF]; simp only [Term.subst, ↓reduceIte]
    rw [subst_notMem_cs (fun h => hu1_s (boundTerm_varFinset E s h))]
  have hsub : subst1 u₁ (varT x) (leF (varT u₁) (boundTerm E s)) =
      leF (varT x) (boundTerm E s) := by
    rw [subst1, subst_leF]; simp only [Term.subst, ↓reduceIte]
    rw [subst_notMem_cs (fun h => hu1_s (boundTerm_varFinset E s h))]
  exact cast_head_cs hsub (eqRw1_cs u₁ (varT u₁) (varT x) (leF (varT u₁) (boundTerm E s))
    (of_mem_cs mem0_cs mem0_cs) (cast_head_cs hsf.symm hle_b))

/-- Under `termGraph E t s`, `elimF E (eLeF (eVarT x) t) ↔ leF (varT x) s` in `TAC⁰`. -/
theorem elimF_eLeF_var_iff_of_graph {pm : Option ℕ} {k : ℕ} (E : ExtDefSpec pm k)
    (x : ℕ) (t : (extTacLang k E.ar).Term ℕ) (s : L_TAC0.Term ℕ) :
    Derives tac0Spec [termGraph E t s, elimF E (eLeF (eVarT x) t)] [leF (varT x) s] ∧
    Derives tac0Spec [termGraph E t s, leF (varT x) s] [elimF E (eLeF (eVarT x) t)] := by
  constructor
  · let u₁ := max x (max (t.varFinset.sup _root_.id) (s.varFinset.sup _root_.id)) + 1
    let u₂ := u₁ + 1
    have hu1_x : u₁ ∉ (eVarT (ar := E.ar) x).varFinset := by
      simp only [Term.varFinset, Finset.mem_singleton, u₁]; omega
    have hu1_t : u₁ ∉ t.varFinset := fun h => by
      have hle : u₁ ≤ t.varFinset.sup _root_.id := Finset.le_sup (f := _root_.id) h; omega
    have hu1_s : u₁ ∉ s.varFinset := fun h => by
      have hle : u₁ ≤ s.varFinset.sup _root_.id := Finset.le_sup (f := _root_.id) h; omega
    have hu2_x : u₂ ∉ (eVarT (ar := E.ar) x).varFinset := by
      simp only [Term.varFinset, Finset.mem_singleton, u₂, u₁]; omega
    have hu2_t : u₂ ∉ t.varFinset := fun h => by
      have hle : u₂ ≤ t.varFinset.sup _root_.id := Finset.le_sup (f := _root_.id) h; omega
    have hu2_s : u₂ ∉ s.varFinset := fun h => by
      have hle : u₂ ≤ s.varFinset.sup _root_.id := Finset.le_sup (f := _root_.id) h; omega
    refine permL_cs (List.Perm.swap _ _ _) (derives_elimF_leF_elim E (eVarT x) t u₁ u₂ (by omega)
      hu1_x hu1_t hu2_x hu2_t
      (fun φ hφ hm => by
        rcases List.mem_singleton.mp hφ with rfl
        rcases Finset.mem_union.mp (termGraph_freeVarFinset E t s hm) with hs | ht
        · exact hu1_s hs
        · exact hu1_t ht)
      (fun φ hφ hm => by
        rcases List.mem_singleton.mp hφ with rfl
        simp only [Relations.formula, Relations.boundedFormula, BoundedFormula.freeVarFinset,
          Finset.mem_biUnion, Finset.mem_univ, true_and] at hm
        obtain ⟨l, hl⟩ := hm; fin_cases l
        · have h' : u₁ ∈ (varT (b := false) x).varFinset := relabel_varFinsetLeft_subset _ hl
          simp only [Term.varFinset, Finset.mem_singleton] at h'; omega
        · exact hu1_s (relabel_varFinsetLeft_subset _ hl))
      (fun φ hφ hm => by
        rcases List.mem_singleton.mp hφ with rfl
        rcases Finset.mem_union.mp (termGraph_freeVarFinset E t s hm) with hs | ht
        · exact hu2_s hs
        · exact hu2_t ht)
      (fun φ hφ hm => by
        rcases List.mem_singleton.mp hφ with rfl
        simp only [Relations.formula, Relations.boundedFormula, BoundedFormula.freeVarFinset,
          Finset.mem_biUnion, Finset.mem_univ, true_and] at hm
        obtain ⟨l, hl⟩ := hm; fin_cases l
        · have h' : u₂ ∈ (varT (b := false) x).varFinset := relabel_varFinsetLeft_subset _ hl
          simp only [Term.varFinset, Finset.mem_singleton] at h'; omega
        · exact hu2_s (relabel_varFinsetLeft_subset _ hl)) ?_)
    refine cast_l0_cs (termGraph_var E x (varT u₁)).symm ?_
    set Γ : List (L_TAC0.Formula ℕ) := [eqF (varT u₁) (varT x), termGraph E t (varT u₂),
      leF (varT u₁) (varT u₂), termGraph E t s]
    have hu2s : Derives tac0Spec Γ [eqF (varT u₂) s] :=
      weakL2_cs mem1_cs mem3_cs (termGraph_uniq E t (varT u₂) s)
    have hstep1 : Derives tac0Spec Γ [leF (varT x) (varT u₂)] := by
      have hsf : subst1 u₁ (varT (b := false) u₁) (leF (varT u₁) (varT u₂)) =
          leF (varT u₁) (varT u₂) := by
        rw [subst1, subst_leF]; simp [Term.subst, show u₂ ≠ u₁ by omega]
      have hsub : subst1 u₁ (varT (b := false) x) (leF (varT u₁) (varT u₂)) =
          leF (varT x) (varT u₂) := by
        rw [subst1, subst_leF]; simp [Term.subst, show u₂ ≠ u₁ by omega]
      exact cast_head_cs hsub (eqRw1_cs u₁ (varT u₁) (varT x) (leF (varT u₁) (varT u₂))
        (of_mem_cs mem0_cs mem0_cs) (cast_head_cs hsf.symm (of_mem_cs mem2_cs mem0_cs)))
    have hsf2 : subst1 u₂ (varT (b := false) u₂) (leF (varT x) (varT u₂)) =
        leF (varT x) (varT u₂) := by
      rw [subst1, subst_leF]; simp [Term.subst, show x ≠ u₂ by omega]
    have hsub2 : subst1 u₂ s (leF (varT x) (varT u₂)) = leF (varT x) s := by
      rw [subst1, subst_leF]; simp [Term.subst, show x ≠ u₂ by omega]
    exact cast_head_cs hsub2 (eqRw1_cs u₂ (varT u₂) s (leF (varT x) (varT u₂)) hu2s
      (cast_head_cs hsf2.symm hstep1))
  · exact derives_elimF_leF_intro E (eVarT x) t (varT x) s
      (cast_head_cs (termGraph_var E x (varT x)).symm (weakL0_cs (.eqRefl (T := tac0Spec) _)))
      (of_mem_cs mem0_cs mem0_cs) (of_mem_cs mem1_cs mem0_cs)

/-- Under `termGraph E t s`, `elimF E (eEqF (eVarT x) t) ↔ eqF (varT x) s` in `TAC⁰`. -/
private theorem elimF_eEqF_var_iff_of_graph {pm : Option ℕ} {k : ℕ} (E : ExtDefSpec pm k)
    (x : ℕ) (t : (extTacLang k E.ar).Term ℕ) (s : L_TAC0.Term ℕ) :
    Derives tac0Spec [termGraph E t s, elimF E (eEqF (eVarT x) t)] [eqF (varT x) s] ∧
    Derives tac0Spec [termGraph E t s, eqF (varT x) s] [elimF E (eEqF (eVarT x) t)] := by
  constructor
  · let u₁ := max x (max (t.varFinset.sup _root_.id) (s.varFinset.sup _root_.id)) + 1
    let u₂ := u₁ + 1
    have hu1_x : u₁ ∉ (eVarT (ar := E.ar) x).varFinset := by
      simp only [Term.varFinset, Finset.mem_singleton, u₁]; omega
    have hu1_t : u₁ ∉ t.varFinset := fun h => by
      have hle : u₁ ≤ t.varFinset.sup _root_.id := Finset.le_sup (f := _root_.id) h; omega
    have hu1_s : u₁ ∉ s.varFinset := fun h => by
      have hle : u₁ ≤ s.varFinset.sup _root_.id := Finset.le_sup (f := _root_.id) h; omega
    have hu2_x : u₂ ∉ (eVarT (ar := E.ar) x).varFinset := by
      simp only [Term.varFinset, Finset.mem_singleton, u₂, u₁]; omega
    have hu2_t : u₂ ∉ t.varFinset := fun h => by
      have hle : u₂ ≤ t.varFinset.sup _root_.id := Finset.le_sup (f := _root_.id) h; omega
    have hu2_s : u₂ ∉ s.varFinset := fun h => by
      have hle : u₂ ≤ s.varFinset.sup _root_.id := Finset.le_sup (f := _root_.id) h; omega
    refine permL_cs (List.Perm.swap _ _ _) (derives_elimF_eqF_elim E (eVarT x) t u₁ u₂ (by omega)
      hu1_x hu1_t hu2_x hu2_t
      (fun φ hφ hm => by
        rcases List.mem_singleton.mp hφ with rfl
        rcases Finset.mem_union.mp (termGraph_freeVarFinset E t s hm) with hs | ht
        · exact hu1_s hs
        · exact hu1_t ht)
      (fun φ hφ hm => by
        rcases List.mem_singleton.mp hφ with rfl
        change u₁ ∈ (BoundedFormula.equal ((varT (b := false) x).relabel Sum.inl)
          (s.relabel Sum.inl)).freeVarFinset at hm
        simp only [BoundedFormula.freeVarFinset, Finset.mem_union] at hm
        rcases hm with h1 | h2
        · have h' : u₁ ∈ (varT (b := false) x).varFinset := relabel_varFinsetLeft_subset _ h1
          simp only [Term.varFinset, Finset.mem_singleton] at h'; omega
        · exact hu1_s (relabel_varFinsetLeft_subset _ h2))
      (fun φ hφ hm => by
        rcases List.mem_singleton.mp hφ with rfl
        rcases Finset.mem_union.mp (termGraph_freeVarFinset E t s hm) with hs | ht
        · exact hu2_s hs
        · exact hu2_t ht)
      (fun φ hφ hm => by
        rcases List.mem_singleton.mp hφ with rfl
        change u₂ ∈ (BoundedFormula.equal ((varT (b := false) x).relabel Sum.inl)
          (s.relabel Sum.inl)).freeVarFinset at hm
        simp only [BoundedFormula.freeVarFinset, Finset.mem_union] at hm
        rcases hm with h1 | h2
        · have h' : u₂ ∈ (varT (b := false) x).varFinset := relabel_varFinsetLeft_subset _ h1
          simp only [Term.varFinset, Finset.mem_singleton] at h'; omega
        · exact hu2_s (relabel_varFinsetLeft_subset _ h2)) ?_)
    refine cast_l0_cs (termGraph_var E x (varT u₁)).symm ?_
    set Γ : List (L_TAC0.Formula ℕ) := [eqF (varT u₁) (varT x), termGraph E t (varT u₂),
      eqF (varT u₁) (varT u₂), termGraph E t s]
    have hxu1 : Derives tac0Spec Γ [eqF (varT x) (varT u₁)] :=
      weakL1_cs mem0_cs (Derives.eqSymm (T := tac0Spec) (Γ := []) (Δ := []) (varT u₁) (varT x))
    have hu2s : Derives tac0Spec Γ [eqF (varT u₂) s] :=
      weakL2_cs mem1_cs mem3_cs (termGraph_uniq E t (varT u₂) s)
    exact Derives.eqTrans _ (varT u₁) _ hxu1
      (Derives.eqTrans _ (varT u₂) _ (of_mem_cs mem2_cs mem0_cs) hu2s)
  · exact derives_elimF_eqF_intro E (eVarT x) t (varT x) s
      (cast_head_cs (termGraph_var E x (varT x)).symm (weakL0_cs (.eqRefl (T := tac0Spec) _)))
      (of_mem_cs mem0_cs mem0_cs) (of_mem_cs mem1_cs mem0_cs)

/-! ### Extended Equivalence `φ ↔ embedF (elimF E φ)` -/

/-- Every extended formula `φ` is provably equivalent in `ExtDerives pm E` to
`embedF (elimF E φ)`. -/
theorem ext_elimF_iff {pm : Option ℕ} {k : ℕ} (E : ExtDefSpec pm k) :
    ∀ (φ : (extTacLang k E.ar).Formula ℕ),
      ExtDerives pm E [φ] [embedF (elimF E φ)] ∧
      ExtDerives pm E [embedF (elimF E φ)] [φ] := by
  intro φ
  generalize hd : bfDepth φ = d
  induction d using Nat.strong_induction_on generalizing φ with
  | _ d ih =>
    cases φ with
    | falsum =>
      change ExtDerives pm E [⊥] [embedF (elimF E ⊥)] ∧ ExtDerives pm E [embedF (elimF E ⊥)] [⊥]
      rw [elimF_falsum]; exact ⟨.id ⊥, .id ⊥⟩
    | equal t₁ t₂ =>
      have heq : BoundedFormula.equal t₁ t₂ = eEqF (unliftTerm t₁) (unliftTerm t₂) := by
        simp [Term.equal, Term.bdEqual, relabel_inl_unliftTerm]
      rw [heq]
      set u₁ := unliftTerm t₁
      set u₂ := unliftTerm t₂
      let v₁ := max (u₁.varFinset.sup _root_.id) (u₂.varFinset.sup _root_.id) + 1
      let v₂ := v₁ + 1
      have hv1_1 : v₁ ∉ u₁.varFinset := fun h => by
        have hle : v₁ ≤ u₁.varFinset.sup _root_.id := Finset.le_sup (f := _root_.id) h; omega
      have hv1_2 : v₁ ∉ u₂.varFinset := fun h => by
        have hle : v₁ ≤ u₂.varFinset.sup _root_.id := Finset.le_sup (f := _root_.id) h; omega
      have hv2_1 : v₂ ∉ u₁.varFinset := fun h => by
        have hle : v₂ ≤ u₁.varFinset.sup _root_.id := Finset.le_sup (f := _root_.id) h; omega
      have hv2_2 : v₂ ∉ u₂.varFinset := fun h => by
        have hle : v₂ ≤ u₂.varFinset.sup _root_.id := Finset.le_sup (f := _root_.id) h; omega
      have hfv_eq : ∀ z, z ∉ u₁.varFinset → z ∉ u₂.varFinset →
          z ∉ (eEqF u₁ u₂).freeVarFinset := fun z h1 h2 hm => by
        simp only [Term.equal, Term.bdEqual, BoundedFormula.freeVarFinset, Finset.mem_union] at hm
        rcases hm with hm | hm
        · exact h1 (relabel_varFinsetLeft_subset _ hm)
        · exact h2 (relabel_varFinsetLeft_subset _ hm)
      have hfv_elim : ∀ z, z ∉ u₁.varFinset → z ∉ u₂.varFinset →
          z ∉ (embedF (ar := E.ar) (elimF E (eEqF u₁ u₂))).freeVarFinset := fun z h1 h2 hm => by
        rw [embedF_freeVarFinset] at hm
        exact hfv_eq z h1 h2 (elimF_freeVarFinset E _ hm)
      constructor
      · have hex1 : ExtDerives pm E [eEqF u₁ u₂]
            [eBdEx v₁ (embedT (boundTerm E u₁)) (embedF (termGraph E u₁ (varT v₁)))] := by
          have h0 : ExtDerives pm E []
              [embedF (bdEx v₁ (boundTerm E u₁) (termGraph E u₁ (varT v₁)))] :=
            ExtDerives.of_base (pm := pm) (E := E)
              (tac0Family_derives_of_tac0 (termGraph_ex E u₁ v₁ hv1_1))
          rw [embedF_bdEx] at h0
          exact ext_weakL0_cs h0
        refine ext_cut1_cs _ hex1 (ExtDerives.exL v₁ v₁ _
          (fun ψ hψ => by rcases List.mem_singleton.mp hψ with rfl; exact hfv_eq v₁ hv1_1 hv1_2)
          (fun ψ hψ => by rcases List.mem_singleton.mp hψ with rfl; exact hfv_elim v₁ hv1_1 hv1_2)
          (not_mem_freeVarFinset_exVar v₁ _) ?_)
        rw [subst1_self_var]; refine ExtDerives.andL ?_
        have hex2 : ExtDerives pm E [eLeF (eVarT v₁) (embedT (boundTerm E u₁)),
            embedF (termGraph E u₁ (varT v₁)), eEqF u₁ u₂]
            [eBdEx v₂ (embedT (boundTerm E u₂)) (embedF (termGraph E u₂ (varT v₂)))] := by
          have h0 : ExtDerives pm E []
              [embedF (bdEx v₂ (boundTerm E u₂) (termGraph E u₂ (varT v₂)))] :=
            ExtDerives.of_base (pm := pm) (E := E)
              (tac0Family_derives_of_tac0 (termGraph_ex E u₂ v₂ hv2_2))
          rw [embedF_bdEx] at h0
          exact ext_weakL0_cs h0
        refine ext_cut1_cs _ hex2 (ExtDerives.exL v₂ v₂ _
          (fun ψ hψ hm => by
            rcases List.mem_cons.mp hψ with rfl | hψ'
            · simp only [Relations.formula, Relations.boundedFormula,
                BoundedFormula.freeVarFinset, Finset.mem_biUnion, Finset.mem_univ, true_and] at hm
              obtain ⟨l, hl⟩ := hm; fin_cases l
              · have h' : v₂ ∈ (eVarT (ar := E.ar) v₁).varFinset :=
                  relabel_varFinsetLeft_subset _ hl
                simp only [Term.varFinset, Finset.mem_singleton] at h'; omega
              · have h' : v₂ ∈ (embedT (ar := E.ar) (boundTerm E u₁)).varFinset :=
                  relabel_varFinsetLeft_subset _ hl
                rw [embedT_varFinset] at h'; exact hv2_1 (boundTerm_varFinset E u₁ h')
            · rcases List.mem_cons.mp hψ' with rfl | hψ''
              · rw [embedF_freeVarFinset] at hm
                rcases Finset.mem_union.mp (termGraph_freeVarFinset E u₁ (varT v₁) hm) with h1 | h2
                · simp only [Term.varFinset, Finset.mem_singleton] at h1; omega
                · exact hv2_1 h2
              · rcases List.mem_singleton.mp hψ'' with rfl; exact hfv_eq v₂ hv2_1 hv2_2 hm)
          (fun ψ hψ => by rcases List.mem_singleton.mp hψ with rfl; exact hfv_elim v₂ hv2_1 hv2_2)
          (not_mem_freeVarFinset_exVar v₂ _) ?_)
        rw [subst1_self_var]; refine ExtDerives.andL ?_
        set Γ := [eLeF (eVarT v₂) (embedT (boundTerm E u₂)),
          embedF (termGraph E u₂ (varT v₂)), eLeF (eVarT v₁) (embedT (boundTerm E u₁)),
          embedF (termGraph E u₁ (varT v₁)), eEqF u₁ u₂]
        have h1 : ExtDerives pm E Γ [eEqF (eVarT v₁) u₁] :=
          (ext_termGraph_mp E u₁ (varT v₁)).weakL_subset (by intro ψ hψ; simp [Γ] at hψ ⊢; tauto)
        have h2 : ExtDerives pm E Γ [eEqF u₂ (eVarT v₂)] :=
          ext_cut1_cs _ ((ext_termGraph_mp E u₂ (varT v₂)).weakL_subset
              (by intro ψ hψ; simp [Γ] at hψ ⊢; tauto))
            ((ExtDerives.eqSymm (Γ := []) (Δ := []) (eVarT v₂) u₂).weakL_subset fun _ h => by
              simp only [List.mem_singleton] at h; subst h; exact List.mem_cons_self)
        have hv12 : ExtDerives pm E Γ [eEqF (eVarT v₁) (eVarT v₂)] :=
          ExtDerives.eqTrans _ u₁ _ h1
            (ExtDerives.eqTrans _ u₂ _ (ExtDerives.of_mem (by simp [Γ]) List.mem_cons_self) h2)
        have hintro_base : Derives tac0Spec
            [termGraph E u₁ (varT v₁), termGraph E u₂ (varT v₂), eqF (varT v₁) (varT v₂)]
            [elimF E (eEqF u₁ u₂)] :=
          derives_elimF_eqF_intro E u₁ u₂ (varT v₁) (varT v₂)
            (of_mem_cs mem0_cs mem0_cs) (of_mem_cs mem1_cs mem0_cs) (of_mem_cs mem2_cs mem0_cs)
        have hintro : ExtDerives pm E
            [embedF (termGraph E u₁ (varT v₁)), embedF (termGraph E u₂ (varT v₂)),
              embedF (eqF (varT v₁) (varT v₂))]
            [embedF (elimF E (eEqF u₁ u₂))] :=
          ExtDerives.of_base (pm := pm) (E := E) (tac0Family_derives_of_tac0 hintro_base)
        rw [embedF_eqF, embedT_var, embedT_var] at hintro
        exact ext_cut1_cs (eEqF (eVarT v₁) (eVarT v₂)) hv12
          (hintro.weakL_subset (by intro ψ hψ; simp [Γ] at hψ ⊢; tauto))
      · have helim_base : Derives tac0Spec [elimF E (eEqF u₁ u₂)]
            [exVar v₁ (exVar v₂ (termGraph E u₁ (varT v₁) ⊓
              (termGraph E u₂ (varT v₂) ⊓ eqF (varT v₁) (varT v₂))))] :=
          derives_elimF_eqF_elim E u₁ u₂ v₁ v₂ (by omega) hv1_1 hv1_2 hv2_1 hv2_2
            (fun _ h => absurd h List.not_mem_nil)
            (fun ψ hψ hm => by
              rcases List.mem_singleton.mp hψ with rfl
              have hs := Finset.mem_erase.mp (freeVarFinset_exVar_subset v₁ _ hm)
              exact absurd rfl hs.1)
            (fun _ h => absurd h List.not_mem_nil)
            (fun ψ hψ hm => by
              rcases List.mem_singleton.mp hψ with rfl
              have hs := Finset.mem_erase.mp (freeVarFinset_exVar_subset v₁ _ hm)
              have hs2 := Finset.mem_erase.mp (freeVarFinset_exVar_subset v₂ _ hs.2)
              exact absurd rfl hs2.1)
            (exR_cs v₁ (varT v₁) _ (cast_head_cs (subst1_self_var _ _).symm
              (exR_cs v₂ (varT v₂) _ (cast_head_cs (subst1_self_var _ _).symm
                (andR_cs (of_mem_cs mem0_cs mem0_cs)
                  (andR_cs (of_mem_cs mem1_cs mem0_cs) (of_mem_cs mem2_cs mem0_cs)))))))
        have helim : ExtDerives pm E [embedF (elimF E (eEqF u₁ u₂))]
            [embedF (exVar v₁ (exVar v₂ (termGraph E u₁ (varT v₁) ⊓
              (termGraph E u₂ (varT v₂) ⊓ eqF (varT v₁) (varT v₂)))))] :=
          ExtDerives.of_base (pm := pm) (E := E) (tac0Family_derives_of_tac0 helim_base)
        rw [embedF_exVar, embedF_exVar] at helim
        refine ext_cut1_cs _ helim ((?_ : ExtDerives pm E
            [exVar v₁ (exVar v₂ (embedF (termGraph E u₁ (varT v₁) ⊓
              (termGraph E u₂ (varT v₂) ⊓ eqF (varT v₁) (varT v₂)))))] [eEqF u₁ u₂]).weakL_subset
          (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact List.mem_cons_self))
        refine ExtDerives.exL v₁ v₁ _ (fun _ h => absurd h List.not_mem_nil)
          (fun ψ hψ => by rcases List.mem_singleton.mp hψ with rfl; exact hfv_eq v₁ hv1_1 hv1_2)
          (not_mem_freeVarFinset_exVar v₁ _) ?_
        rw [subst1_self_var]
        refine ExtDerives.exL v₂ v₂ _ (fun _ h => absurd h List.not_mem_nil)
          (fun ψ hψ => by rcases List.mem_singleton.mp hψ with rfl; exact hfv_eq v₂ hv2_1 hv2_2)
          (not_mem_freeVarFinset_exVar v₂ _) ?_
        rw [subst1_self_var]
        change ExtDerives pm E
          [embedF (termGraph E u₁ (varT v₁)) ⊓
            (embedF (termGraph E u₂ (varT v₂)) ⊓ embedF (eqF (varT v₁) (varT v₂)))] [eEqF u₁ u₂]
        rw [embedF_eqF, embedT_var, embedT_var]
        refine ExtDerives.andL (.permL (List.Perm.swap _ _ _) (ExtDerives.andL ?_))
        set Γ := [embedF (termGraph E u₂ (varT v₂)), eEqF (eVarT v₁) (eVarT v₂),
          embedF (termGraph E u₁ (varT v₁))]
        have h1 : ExtDerives pm E Γ [eEqF u₁ (eVarT v₁)] :=
          ext_cut1_cs _ ((ext_termGraph_mp E u₁ (varT v₁)).weakL_subset
              (fun _ h => by simp only [Γ, List.mem_cons] at h ⊢; tauto))
            ((ExtDerives.eqSymm (Γ := []) (Δ := []) (eVarT v₁) u₁).weakL_subset fun _ h => by
              simp only [List.mem_singleton] at h; subst h; exact List.mem_cons_self)
        have h2 : ExtDerives pm E Γ [eEqF (eVarT v₂) u₂] :=
          (ext_termGraph_mp E u₂ (varT v₂)).weakL_subset
            (fun _ h => by simp only [Γ, List.mem_cons] at h ⊢; tauto)
        exact ExtDerives.eqTrans _ (eVarT v₁) _ h1
          (ExtDerives.eqTrans _ (eVarT v₂) _
            (ExtDerives.of_mem (by simp [Γ]) List.mem_cons_self) h2)
    | rel R ts =>
      cases R
      have hle : BoundedFormula.rel TacRel.le ts =
          eLeF (unliftTerm (ts 0)) (unliftTerm (ts 1)) := by
        simp only [Relations.formula, Relations.boundedFormula]
        congr 1; funext i; fin_cases i <;> simp [relabel_inl_unliftTerm]
      rw [hle]
      set u₁ := unliftTerm (ts 0)
      set u₂ := unliftTerm (ts 1)
      let v₁ := max (u₁.varFinset.sup _root_.id) (u₂.varFinset.sup _root_.id) + 1
      let v₂ := v₁ + 1
      have hv1_1 : v₁ ∉ u₁.varFinset := fun h => by
        have hle' : v₁ ≤ u₁.varFinset.sup _root_.id := Finset.le_sup (f := _root_.id) h; omega
      have hv1_2 : v₁ ∉ u₂.varFinset := fun h => by
        have hle' : v₁ ≤ u₂.varFinset.sup _root_.id := Finset.le_sup (f := _root_.id) h; omega
      have hv2_1 : v₂ ∉ u₁.varFinset := fun h => by
        have hle' : v₂ ≤ u₁.varFinset.sup _root_.id := Finset.le_sup (f := _root_.id) h; omega
      have hv2_2 : v₂ ∉ u₂.varFinset := fun h => by
        have hle' : v₂ ≤ u₂.varFinset.sup _root_.id := Finset.le_sup (f := _root_.id) h; omega
      have hfv_le : ∀ z, z ∉ u₁.varFinset → z ∉ u₂.varFinset →
          z ∉ (eLeF u₁ u₂).freeVarFinset := fun z h1 h2 hm => by
        simp only [Relations.formula, Relations.boundedFormula, BoundedFormula.freeVarFinset,
          Finset.mem_biUnion, Finset.mem_univ, true_and] at hm
        obtain ⟨l, hl⟩ := hm; fin_cases l
        · exact h1 (relabel_varFinsetLeft_subset _ hl)
        · exact h2 (relabel_varFinsetLeft_subset _ hl)
      have hfv_elim : ∀ z, z ∉ u₁.varFinset → z ∉ u₂.varFinset →
          z ∉ (embedF (ar := E.ar) (elimF E (eLeF u₁ u₂))).freeVarFinset := fun z h1 h2 hm => by
        rw [embedF_freeVarFinset] at hm
        exact hfv_le z h1 h2 (elimF_freeVarFinset E _ hm)
      constructor
      · have hex1 : ExtDerives pm E [eLeF u₁ u₂]
            [eBdEx v₁ (embedT (boundTerm E u₁)) (embedF (termGraph E u₁ (varT v₁)))] := by
          have h0 : ExtDerives pm E []
              [embedF (bdEx v₁ (boundTerm E u₁) (termGraph E u₁ (varT v₁)))] :=
            ExtDerives.of_base (pm := pm) (E := E)
              (tac0Family_derives_of_tac0 (termGraph_ex E u₁ v₁ hv1_1))
          rw [embedF_bdEx] at h0
          exact ext_weakL0_cs h0
        refine ext_cut1_cs _ hex1 (ExtDerives.exL v₁ v₁ _
          (fun ψ hψ => by rcases List.mem_singleton.mp hψ with rfl; exact hfv_le v₁ hv1_1 hv1_2)
          (fun ψ hψ => by rcases List.mem_singleton.mp hψ with rfl; exact hfv_elim v₁ hv1_1 hv1_2)
          (not_mem_freeVarFinset_exVar v₁ _) ?_)
        rw [subst1_self_var]; refine ExtDerives.andL ?_
        have hex2 : ExtDerives pm E [eLeF (eVarT v₁) (embedT (boundTerm E u₁)),
            embedF (termGraph E u₁ (varT v₁)), eLeF u₁ u₂]
            [eBdEx v₂ (embedT (boundTerm E u₂)) (embedF (termGraph E u₂ (varT v₂)))] := by
          have h0 : ExtDerives pm E []
              [embedF (bdEx v₂ (boundTerm E u₂) (termGraph E u₂ (varT v₂)))] :=
            ExtDerives.of_base (pm := pm) (E := E)
              (tac0Family_derives_of_tac0 (termGraph_ex E u₂ v₂ hv2_2))
          rw [embedF_bdEx] at h0
          exact ext_weakL0_cs h0
        refine ext_cut1_cs _ hex2 (ExtDerives.exL v₂ v₂ _
          (fun ψ hψ hm => by
            rcases List.mem_cons.mp hψ with rfl | hψ'
            · simp only [Relations.formula, Relations.boundedFormula,
                BoundedFormula.freeVarFinset, Finset.mem_biUnion, Finset.mem_univ, true_and] at hm
              obtain ⟨l, hl⟩ := hm; fin_cases l
              · have h' : v₂ ∈ (eVarT (ar := E.ar) v₁).varFinset :=
                  relabel_varFinsetLeft_subset _ hl
                simp only [Term.varFinset, Finset.mem_singleton] at h'; omega
              · have h' : v₂ ∈ (embedT (ar := E.ar) (boundTerm E u₁)).varFinset :=
                  relabel_varFinsetLeft_subset _ hl
                rw [embedT_varFinset] at h'; exact hv2_1 (boundTerm_varFinset E u₁ h')
            · rcases List.mem_cons.mp hψ' with rfl | hψ''
              · rw [embedF_freeVarFinset] at hm
                rcases Finset.mem_union.mp (termGraph_freeVarFinset E u₁ (varT v₁) hm) with h1 | h2
                · simp only [Term.varFinset, Finset.mem_singleton] at h1; omega
                · exact hv2_1 h2
              · rcases List.mem_singleton.mp hψ'' with rfl; exact hfv_le v₂ hv2_1 hv2_2 hm)
          (fun ψ hψ => by rcases List.mem_singleton.mp hψ with rfl; exact hfv_elim v₂ hv2_1 hv2_2)
          (not_mem_freeVarFinset_exVar v₂ _) ?_)
        rw [subst1_self_var]; refine ExtDerives.andL ?_
        set Γ := [eLeF (eVarT v₂) (embedT (boundTerm E u₂)),
          embedF (termGraph E u₂ (varT v₂)), eLeF (eVarT v₁) (embedT (boundTerm E u₁)),
          embedF (termGraph E u₁ (varT v₁)), eLeF u₁ u₂]
        have h1 : ExtDerives pm E Γ [eEqF u₁ (eVarT v₁)] :=
          ext_cut1_cs _ ((ext_termGraph_mp E u₁ (varT v₁)).weakL_subset
              (by intro ψ hψ; simp [Γ] at hψ ⊢; tauto))
            ((ExtDerives.eqSymm (Γ := []) (Δ := []) (eVarT v₁) u₁).weakL_subset fun _ h => by
              simp only [List.mem_singleton] at h; subst h; exact List.mem_cons_self)
        have h2 : ExtDerives pm E Γ [eEqF u₂ (eVarT v₂)] :=
          ext_cut1_cs _ ((ext_termGraph_mp E u₂ (varT v₂)).weakL_subset
              (by intro ψ hψ; simp [Γ] at hψ ⊢; tauto))
            ((ExtDerives.eqSymm (Γ := []) (Δ := []) (eVarT v₂) u₂).weakL_subset fun _ h => by
              simp only [List.mem_singleton] at h; subst h; exact List.mem_cons_self)
        have hstep1 : ExtDerives pm E Γ [eLeF (eVarT v₁) u₂] := by
          have hr := ExtDerives.eqRewriteR (Δ := []) v₁ u₁ (eVarT v₁) (eLeF (eVarT v₁) u₂) h1
            (by
              have hsub : subst1 v₁ u₁ (eLeF (eVarT v₁) u₂) = eLeF u₁ u₂ := by
                rw [subst1, subst_eLeF_cs]; simp only [Term.subst, ↓reduceIte]
                rw [subst_notMem_cs hv1_2]
              rw [hsub]; exact ExtDerives.of_mem (by simp [Γ]) List.mem_cons_self)
          have hsub : subst1 v₁ (eVarT v₁) (eLeF (eVarT v₁) u₂) = eLeF (eVarT v₁) u₂ := by
            rw [subst1, subst_eLeF_cs]; simp only [Term.subst, ↓reduceIte]
            rw [subst_notMem_cs hv1_2]
          rwa [hsub] at hr
        have hle12 : ExtDerives pm E Γ [eLeF (eVarT v₁) (eVarT v₂)] := by
          have hr := ExtDerives.eqRewriteR (Δ := []) v₂ u₂ (eVarT v₂)
              (eLeF (eVarT v₁) (eVarT v₂)) h2
            (by
              have hsub : subst1 v₂ u₂ (eLeF (eVarT v₁) (eVarT v₂)) = eLeF (eVarT v₁) u₂ := by
                rw [subst1, subst_eLeF_cs]; simp [Term.subst, show v₁ ≠ v₂ by omega]
              rwa [hsub])
          have hsub : subst1 v₂ (eVarT (ar := E.ar) v₂) (eLeF (eVarT v₁) (eVarT v₂)) =
              eLeF (eVarT v₁) (eVarT v₂) := by
            rw [subst1, subst_eLeF_cs]; simp [Term.subst, show v₁ ≠ v₂ by omega]
          rwa [hsub] at hr
        have hintro_base : Derives tac0Spec
            [termGraph E u₁ (varT v₁), termGraph E u₂ (varT v₂), leF (varT v₁) (varT v₂)]
            [elimF E (eLeF u₁ u₂)] :=
          derives_elimF_leF_intro E u₁ u₂ (varT v₁) (varT v₂)
            (of_mem_cs mem0_cs mem0_cs) (of_mem_cs mem1_cs mem0_cs) (of_mem_cs mem2_cs mem0_cs)
        have hintro : ExtDerives pm E
            [embedF (termGraph E u₁ (varT v₁)), embedF (termGraph E u₂ (varT v₂)),
              embedF (leF (varT v₁) (varT v₂))]
            [embedF (elimF E (eLeF u₁ u₂))] :=
          ExtDerives.of_base (pm := pm) (E := E) (tac0Family_derives_of_tac0 hintro_base)
        rw [embedF_leF, embedT_var, embedT_var] at hintro
        exact ext_cut1_cs (eLeF (eVarT v₁) (eVarT v₂)) hle12
          (hintro.weakL_subset (by intro ψ hψ; simp [Γ] at hψ ⊢; tauto))
      · have helim_base : Derives tac0Spec [elimF E (eLeF u₁ u₂)]
            [exVar v₁ (exVar v₂ (termGraph E u₁ (varT v₁) ⊓
              (termGraph E u₂ (varT v₂) ⊓ leF (varT v₁) (varT v₂))))] :=
          derives_elimF_leF_elim E u₁ u₂ v₁ v₂ (by omega) hv1_1 hv1_2 hv2_1 hv2_2
            (fun _ h => absurd h List.not_mem_nil)
            (fun ψ hψ hm => by
              rcases List.mem_singleton.mp hψ with rfl
              have hs := Finset.mem_erase.mp (freeVarFinset_exVar_subset v₁ _ hm)
              exact absurd rfl hs.1)
            (fun _ h => absurd h List.not_mem_nil)
            (fun ψ hψ hm => by
              rcases List.mem_singleton.mp hψ with rfl
              have hs := Finset.mem_erase.mp (freeVarFinset_exVar_subset v₁ _ hm)
              have hs2 := Finset.mem_erase.mp (freeVarFinset_exVar_subset v₂ _ hs.2)
              exact absurd rfl hs2.1)
            (exR_cs v₁ (varT v₁) _ (cast_head_cs (subst1_self_var _ _).symm
              (exR_cs v₂ (varT v₂) _ (cast_head_cs (subst1_self_var _ _).symm
                (andR_cs (of_mem_cs mem0_cs mem0_cs)
                  (andR_cs (of_mem_cs mem1_cs mem0_cs) (of_mem_cs mem2_cs mem0_cs)))))))
        have helim : ExtDerives pm E [embedF (elimF E (eLeF u₁ u₂))]
            [embedF (exVar v₁ (exVar v₂ (termGraph E u₁ (varT v₁) ⊓
              (termGraph E u₂ (varT v₂) ⊓ leF (varT v₁) (varT v₂)))))] :=
          ExtDerives.of_base (pm := pm) (E := E) (tac0Family_derives_of_tac0 helim_base)
        rw [embedF_exVar, embedF_exVar] at helim
        refine ext_cut1_cs _ helim ((?_ : ExtDerives pm E
            [exVar v₁ (exVar v₂ (embedF (termGraph E u₁ (varT v₁) ⊓
              (termGraph E u₂ (varT v₂) ⊓ leF (varT v₁) (varT v₂)))))] [eLeF u₁ u₂]).weakL_subset
          (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact List.mem_cons_self))
        refine ExtDerives.exL v₁ v₁ _ (fun _ h => absurd h List.not_mem_nil)
          (fun ψ hψ => by rcases List.mem_singleton.mp hψ with rfl; exact hfv_le v₁ hv1_1 hv1_2)
          (not_mem_freeVarFinset_exVar v₁ _) ?_
        rw [subst1_self_var]
        refine ExtDerives.exL v₂ v₂ _ (fun _ h => absurd h List.not_mem_nil)
          (fun ψ hψ => by rcases List.mem_singleton.mp hψ with rfl; exact hfv_le v₂ hv2_1 hv2_2)
          (not_mem_freeVarFinset_exVar v₂ _) ?_
        rw [subst1_self_var]
        change ExtDerives pm E
          [embedF (termGraph E u₁ (varT v₁)) ⊓
            (embedF (termGraph E u₂ (varT v₂)) ⊓ embedF (leF (varT v₁) (varT v₂)))] [eLeF u₁ u₂]
        rw [embedF_leF, embedT_var, embedT_var]
        refine ExtDerives.andL (.permL (List.Perm.swap _ _ _) (ExtDerives.andL ?_))
        set Γ := [embedF (termGraph E u₂ (varT v₂)), eLeF (eVarT v₁) (eVarT v₂),
          embedF (termGraph E u₁ (varT v₁))]
        have h1 : ExtDerives pm E Γ [eEqF (eVarT v₁) u₁] :=
          (ext_termGraph_mp E u₁ (varT v₁)).weakL_subset
            (fun _ h => by simp only [Γ, List.mem_cons] at h ⊢; tauto)
        have h2 : ExtDerives pm E Γ [eEqF (eVarT v₂) u₂] :=
          (ext_termGraph_mp E u₂ (varT v₂)).weakL_subset
            (fun _ h => by simp only [Γ, List.mem_cons] at h ⊢; tauto)
        have hstep1 : ExtDerives pm E Γ [eLeF u₁ (eVarT v₂)] := by
          have hr := ExtDerives.eqRewriteR (Δ := []) v₁ (eVarT v₁) u₁
              (eLeF (eVarT v₁) (eVarT v₂)) h1
            (by
              have hsub : subst1 v₁ (eVarT (ar := E.ar) v₁) (eLeF (eVarT v₁) (eVarT v₂)) =
                  eLeF (eVarT v₁) (eVarT v₂) := by
                rw [subst1, subst_eLeF_cs]; simp [Term.subst, show v₂ ≠ v₁ by omega]
              rw [hsub]; exact ExtDerives.of_mem (by simp [Γ]) List.mem_cons_self)
          have hsub : subst1 v₁ u₁ (eLeF (eVarT v₁) (eVarT v₂)) = eLeF u₁ (eVarT v₂) := by
            rw [subst1, subst_eLeF_cs]; simp [Term.subst, show v₂ ≠ v₁ by omega]
          rwa [hsub] at hr
        have hr2 := ExtDerives.eqRewriteR (Δ := []) v₂ (eVarT v₂) u₂ (eLeF u₁ (eVarT v₂)) h2
          (by
            have hsub : subst1 v₂ (eVarT v₂) (eLeF u₁ (eVarT v₂)) = eLeF u₁ (eVarT v₂) := by
              rw [subst1, subst_eLeF_cs, subst_notMem_cs hv2_1]; simp [Term.subst]
            rwa [hsub])
        have hsub2 : subst1 v₂ u₂ (eLeF u₁ (eVarT v₂)) = eLeF u₁ u₂ := by
          rw [subst1, subst_eLeF_cs, subst_notMem_cs hv2_1]; simp [Term.subst]
        rwa [hsub2] at hr2
    | imp φ₁ φ₂ =>
      have hd1 : bfDepth φ₁ < d := by simp at hd; omega
      have hd2 : bfDepth φ₂ < d := by simp at hd; omega
      have ih1 := ih _ hd1 φ₁ rfl
      have ih2 := ih _ hd2 φ₂ rfl
      rw [elimF_imp]
      change ExtDerives pm E [φ₁.imp φ₂] [(embedF (elimF E φ₁)).imp (embedF (elimF E φ₂))] ∧
        ExtDerives pm E [(embedF (elimF E φ₁)).imp (embedF (elimF E φ₂))] [φ₁.imp φ₂]
      constructor
      · refine .impR _ _ (.permL (List.Perm.swap _ _ _) ?_)
        exact .impL _ _
          (ih1.2.weakR_subset fun _ h => by simp only [List.mem_cons] at h ⊢; tauto)
          (ih2.1.weakL_subset fun _ h => by simp only [List.mem_cons] at h ⊢; tauto)
      · refine .impR _ _ (.permL (List.Perm.swap _ _ _) ?_)
        exact .impL _ _
          (ih1.1.weakR_subset fun _ h => by simp only [List.mem_cons] at h ⊢; tauto)
          (ih2.2.weakL_subset fun _ h => by simp only [List.mem_cons] at h ⊢; tauto)
    | all ψ =>
      set x := ψ.freeVarFinset.sup _root_.id + 1
      have hx_ψ : x ∉ ψ.freeVarFinset := fun h => by
        have hle : x ≤ ψ.freeVarFinset.sup _root_.id := Finset.le_sup (f := _root_.id) h; omega
      have hψ_eq : ψ.all = allVar x (openAt (m := 0) x ψ) := all_eq_allVar_openAt x ψ hx_ψ
      have hd' : bfDepth (openAt (m := 0) x ψ) < d := by
        simp [bfDepth_openAt (m := 0)] at hd ⊢; omega
      have ih' := ih _ hd' (openAt (m := 0) x ψ) rfl
      rw [elimF_all, embedF_allVar, hψ_eq]
      constructor
      · refine .allR x x _ (fun φ hφ hm => by
            rcases List.mem_singleton.mp hφ with rfl; exact not_mem_freeVarFinset_allVar x _ hm)
          (fun _ h => nomatch h) (not_mem_freeVarFinset_allVar x _) ?_
        rw [subst1_self_var]; refine .allL x (eVarT x) _ ?_
        rw [subst1_self_var]; exact ih'.1
      · refine .allR x x _ (fun φ hφ hm => by
            rcases List.mem_singleton.mp hφ with rfl; exact not_mem_freeVarFinset_allVar x _ hm)
          (fun _ h => nomatch h) (not_mem_freeVarFinset_allVar x _) ?_
        rw [subst1_self_var]; refine .allL x (eVarT x) _ ?_
        rw [subst1_self_var]; exact ih'.2

/-! ### Helper Lemmas for `ExtDerives` Rules under `elimF` -/

/-- Translate `ePindStepA n Bk z' b z` under `elimF` given `elimF E Bk ↔ ψBk`. -/
theorem elimF_pindStepA_iff {pm : Option ℕ} {k : ℕ} (E : ExtDefSpec pm k) (n : ℕ)
    (Bk : (extTacLang k E.ar).Formula ℕ) (ψBk : L_TAC0.Formula ℕ) (z' b z : ℕ)
    (h1 : Derives tac0Spec [elimF E Bk] [ψBk]) (h2 : Derives tac0Spec [ψBk] [elimF E Bk]) :
    Derives tac0Spec [elimF E (ePindStepA n Bk z' b z)] [pindStepA n ψBk z' b z] ∧
    Derives tac0Spec [pindStepA n ψBk z' b z] [elimF E (ePindStepA n Bk z' b z)] := by
  let tail : L_TAC0.Formula ℕ :=
    (eqF (varT z') zeroT ⊓ eqF (varT z) (varT b)) ⊔
      (eqF (varT z') oneT ⊓
        ((ltF (varT b) (numeral (n - 1)) ⊓ eqF (varT z) (addT (varT b) oneT)) ⊔
          (leF (numeral (n - 1)) (varT b) ⊓ eqF (varT z) zeroT)))
  have htail_emb : embedF (ar := E.ar) tail =
      (eEqF (eVarT z') eZeroT ⊓ eEqF (eVarT z) (eVarT b)) ⊔
        (eEqF (eVarT z') eOneT ⊓
          ((eLtF (eVarT b) (embedT (numeral (n - 1))) ⊓ eEqF (eVarT z) (eAddT (eVarT b) eOneT)) ⊔
            (eLeF (embedT (numeral (n - 1))) (eVarT b) ⊓ eEqF (eVarT z) eZeroT))) := by
    simp only [tail, ltF_eq_inf, neF_eq_not]
    change ((embedF (eqF _ _) ⊓ embedF (eqF _ _)) ⊔ (embedF (eqF _ _) ⊓
      (((embedF (leF _ _) ⊓ (embedF (eqF _ _)).not) ⊓ embedF (eqF _ _)) ⊔
        (embedF (leF _ _) ⊓ embedF (eqF _ _))))) = _
    simp only [embedF_eqF, embedF_leF, embedT_func2_cs, embedT_func0_cs]; rfl
  have hle_emb : embedF (ar := E.ar) (leF (varT z') (numeral 2)) =
      eLeF (eVarT z') (embedT (numeral 2)) := by rw [embedF_leF]; rfl
  have hne_emb : embedF (ar := E.ar) (neF (varT z') (numeral 2)) =
      eNeF (eVarT z') (embedT (numeral 2)) := by
    change (embedF (eqF _ _)).not = _; rw [embedF_eqF]; rfl
  have hle_raw := elimF_embed_iff E (leF (varT z') (numeral 2))
  have hle1 : Derives tac0Spec [elimF E (eLeF (eVarT z') (embedT (numeral 2)))]
      [leF (varT z') (numeral 2)] := cast_l0_cs (congrArg (elimF E) hle_emb) hle_raw.1
  have hle2 : Derives tac0Spec [leF (varT z') (numeral 2)]
      [elimF E (eLeF (eVarT z') (embedT (numeral 2)))] :=
    cast_head_cs (congrArg (elimF E) hle_emb) hle_raw.2
  have hne_raw := elimF_embed_iff E (neF (varT z') (numeral 2))
  have hne1 : Derives tac0Spec [elimF E (eNeF (eVarT z') (embedT (numeral 2)))]
      [neF (varT z') (numeral 2)] := cast_l0_cs (congrArg (elimF E) hne_emb) hne_raw.1
  have hne2 : Derives tac0Spec [neF (varT z') (numeral 2)]
      [elimF E (eNeF (eVarT z') (embedT (numeral 2)))] :=
    cast_head_cs (congrArg (elimF E) hne_emb) hne_raw.2
  have htail_iff := elimF_embed_iff E tail
  let eBody : (extTacLang k E.ar).Formula ℕ := eLeF (eVarT z') (embedT (numeral 2)) ⊓
    (eNeF (eVarT z') (embedT (numeral 2)) ⊓ (Bk ⊓ embedF tail))
  let bBody : L_TAC0.Formula ℕ :=
    leF (varT z') (numeral 2) ⊓ (neF (varT z') (numeral 2) ⊓ (tail ⊓ ψBk))
  have heBody_eq : elimF E eBody = elimF E (eLeF (eVarT z') (embedT (numeral 2))) ⊓
      (elimF E (eNeF (eVarT z') (embedT (numeral 2))) ⊓ (elimF E Bk ⊓ elimF E (embedF tail))) := by
    simp only [eBody, elimF_and]
  have hbody1 : Derives tac0Spec [elimF E eBody] [bBody] := by
    refine cast_l0_cs heBody_eq.symm ?_
    refine andL_cs (permL_cs (List.Perm.swap _ _ _)
      (andL_cs (permL_cs (List.Perm.swap _ _ _) (andL_cs ?_))))
    exact andR_cs (weakL1_cs mem3_cs hle1)
      (andR_cs (weakL1_cs mem2_cs hne1)
        (andR_cs (weakL1_cs mem1_cs htail_iff.1) (weakL1_cs mem0_cs h1)))
  have hbody2 : Derives tac0Spec [bBody] [elimF E eBody] := by
    refine cast_head_cs heBody_eq.symm ?_
    refine andL_cs (permL_cs (List.Perm.swap _ _ _)
      (andL_cs (permL_cs (List.Perm.swap _ _ _) (andL_cs ?_))))
    exact andR_cs (weakL1_cs mem3_cs hle2)
      (andR_cs (weakL1_cs mem2_cs hne2)
        (andR_cs (weakL1_cs mem1_cs h2) (weakL1_cs mem0_cs htail_iff.2)))
  have hlift : ∀ (φ₁ φ₂ : L_TAC0.Formula ℕ),
      Derives tac0Spec [φ₁] [φ₂] → Derives tac0Spec [exVar z' φ₁] [exVar z' φ₂] := fun φ₁ φ₂ h => by
    refine exL_cs z' z' φ₁ (fun _ hm => absurd hm List.not_mem_nil)
      (fun ψ hψ hm => by
        rcases List.mem_singleton.mp hψ with rfl; exact not_mem_freeVarFinset_exVar z' _ hm)
      (not_mem_freeVarFinset_exVar z' _) ?_
    exact cast_l0_cs (subst1_self_var z' φ₁).symm
      (exR_cs z' (varT z') φ₂ (cast_head_cs (subst1_self_var z' φ₂).symm h))
  have hex := elimF_exVar_iff E z' eBody
  have hepind_eq : ePindStepA n Bk z' b z = exVar z' eBody := by
    simp only [ePindStepA_eq_bdExLt, eBody, htail_emb]
  have hpind_eq : pindStepA n ψBk z' b z = exVar z' bBody := rfl
  exact ⟨cast_l0_cs (congrArg (elimF E) hepind_eq.symm) (cast_head_cs hpind_eq.symm
      (cut1_cs _ hex.1 (weakL1_cs mem0_cs (hlift _ _ hbody1)))),
    cast_l0_cs hpind_eq.symm (cast_head_cs (congrArg (elimF E) hepind_eq.symm)
      (cut1_cs _ (hlift _ _ hbody2) (weakL1_cs mem0_cs hex.2)))⟩

private theorem embedF_bitEq_cs {k : ℕ} {ar : Fin k → ℕ} (i y : ℕ) :
    embedF (ar := ar) (eqF (bitT (varT i) (varT y)) oneT) =
      eEqF (eBitT (eVarT i) (eVarT y)) eOneT := by
  rw [embedF_eqF]
  simp only [embedT_func2_cs, embedT_func1_cs, embedT_func0_cs]; rfl

private theorem varFinset_func1_cs {L : FirstOrder.Language} {f : L.Functions 1} {a : L.Term ℕ}
    {v : ℕ} (h : v ∈ (Term.func f ![a]).varFinset) : v ∈ a.varFinset := by
  simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and] at h
  obtain ⟨j, hj⟩ := h; fin_cases j; exact hj

private theorem varFinset_func2_cs {L : FirstOrder.Language} {f : L.Functions 2}
    {a b : L.Term ℕ} {v : ℕ} (h : v ∈ (Term.func f ![a, b]).varFinset) :
    v ∈ a.varFinset ∨ v ∈ b.varFinset := by
  simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and] at h
  obtain ⟨j, hj⟩ := h; fin_cases j
  · exact Or.inl hj
  · exact Or.inr hj

private theorem fv_not_cs {L : FirstOrder.Language} (φ : L.Formula ℕ) :
    φ.not.freeVarFinset = φ.freeVarFinset := by
  change (φ.imp ⊥).freeVarFinset = _; simp [BoundedFormula.freeVarFinset]

private theorem fv_inf_cs {L : FirstOrder.Language} (φ ψ : L.Formula ℕ) :
    (φ ⊓ ψ).freeVarFinset = φ.freeVarFinset ∪ ψ.freeVarFinset := by
  change (φ.imp ψ.not).not.freeVarFinset = _
  rw [fv_not_cs]; simp only [BoundedFormula.freeVarFinset, Finset.union_empty]

private theorem fv_iff_cs {L : FirstOrder.Language} (φ ψ : L.Formula ℕ) :
    (φ.iff ψ).freeVarFinset = φ.freeVarFinset ∪ ψ.freeVarFinset := by
  change ((φ.imp ψ) ⊓ (ψ.imp φ)).freeVarFinset = _
  rw [fv_inf_cs]; simp only [BoundedFormula.freeVarFinset]
  ext x; simp only [Finset.mem_union]; tauto

private theorem not_mem_eBitComp_cs {pm : Option ℕ} {k : ℕ} (E : ExtDefSpec pm k)
    (y i u : ℕ) (s : (extTacLang k E.ar).Term ℕ) (A : (extTacLang k E.ar).Formula ℕ)
    (hu_y : u ≠ y) (hu_i : u ≠ i) (hu_s : u ∉ s.varFinset) (hu_A : u ∉ A.freeVarFinset) :
    u ∉ (elimF E (eBitCompAxiom y i s A)).freeVarFinset := by
  intro hm
  have hsub := elimF_freeVarFinset E _ hm
  rw [eBitCompAxiom_eq_bdExLt] at hsub
  have hs1 := Finset.mem_erase.mp (freeVarFinset_exVar_subset y _ hsub)
  have hs1' := hs1.2
  simp only [fv_inf_cs, fv_not_cs, Finset.mem_union] at hs1'
  rcases hs1' with hle | (hne | hall)
  · simp only [Relations.formula, Relations.boundedFormula, BoundedFormula.freeVarFinset,
      Finset.mem_biUnion, Finset.mem_univ, true_and] at hle
    obtain ⟨l, hl⟩ := hle; fin_cases l
    · have h' : u ∈ (eVarT (ar := E.ar) y).varFinset := relabel_varFinsetLeft_subset _ hl
      simp only [Term.varFinset, Finset.mem_singleton] at h'; exact hu_y h'
    · have h' : u ∈ (ePadT (ar := E.ar) eOneT s).varFinset := relabel_varFinsetLeft_subset _ hl
      rcases varFinset_func2_cs h' with h1 | h2
      · simp [Term.varFinset] at h1
      · exact hu_s h2
  · simp only [Term.equal, Term.bdEqual, BoundedFormula.freeVarFinset, Finset.mem_union] at hne
    rcases hne with h1 | h2
    · have h' : u ∈ (eVarT (ar := E.ar) y).varFinset := relabel_varFinsetLeft_subset _ h1
      simp only [Term.varFinset, Finset.mem_singleton] at h'; exact hu_y h'
    · have h' : u ∈ (ePadT (ar := E.ar) eOneT s).varFinset := relabel_varFinsetLeft_subset _ h2
      rcases varFinset_func2_cs h' with h1 | h2
      · simp [Term.varFinset] at h1
      · exact hu_s h2
  · have hs2 := Finset.mem_erase.mp (freeVarFinset_allVar_subset i _ hall)
    have hs2' := hs2.2
    simp only [BoundedFormula.freeVarFinset, Finset.mem_union] at hs2'
    rcases hs2' with hle | (hne | hiff)
    · simp only [Relations.formula, Relations.boundedFormula,
        BoundedFormula.freeVarFinset, Finset.mem_biUnion, Finset.mem_univ, true_and] at hle
      obtain ⟨l, hl⟩ := hle; fin_cases l
      · have h' : u ∈ (eVarT (ar := E.ar) i).varFinset := relabel_varFinsetLeft_subset _ hl
        simp only [Term.varFinset, Finset.mem_singleton] at h'; exact hu_i h'
      · exact hu_s (varFinset_func1_cs (relabel_varFinsetLeft_subset _ hl))
    · simp only [Term.equal, Term.bdEqual, BoundedFormula.freeVarFinset,
        Finset.mem_union, Finset.notMem_empty, or_false] at hne
      rcases hne with h1 | h2
      · have h' : u ∈ (eVarT (ar := E.ar) i).varFinset := relabel_varFinsetLeft_subset _ h1
        simp only [Term.varFinset, Finset.mem_singleton] at h'; exact hu_i h'
      · exact hu_s (varFinset_func1_cs (relabel_varFinsetLeft_subset _ h2))
    · have hbit_u :
          u ∉ (eEqF (eBitT (ar := E.ar) (eVarT i) (eVarT y)) eOneT).freeVarFinset := by
        rw [← embedF_bitEq_cs (ar := E.ar) i y, embedF_freeVarFinset]
        intro hb
        simp only [eqF_eq_equal, Term.equal, Term.bdEqual, BoundedFormula.freeVarFinset,
          Finset.mem_union] at hb
        have hmsp : ∀ {v}, v ∈ (mspT (varT (b := false) y) (varT i)).varFinset →
            v = y ∨ v = i := fun h => by
          rcases varFinset_func2_cs h with h1 | h2
          · simp only [Term.varFinset, Finset.mem_singleton] at h1; exact Or.inl h1
          · simp only [Term.varFinset, Finset.mem_singleton] at h2; exact Or.inr h2
        rcases hb with hb1 | hb2
        · have h' : u ∈ (bitT (varT (b := false) i) (varT y)).varFinset :=
            relabel_varFinsetLeft_subset _ hb1
          rcases varFinset_func2_cs h' with h1 | h2
          · rcases hmsp h1 with h | h <;> [exact hu_y h; exact hu_i h]
          · rcases varFinset_func2_cs h2 with h3 | h3 <;>
              (rcases hmsp (varFinset_func1_cs h3) with h | h <;> [exact hu_y h; exact hu_i h])
        · have h' : u ∈ (oneT (b := false)).varFinset := relabel_varFinsetLeft_subset _ hb2
          simp [Term.varFinset] at h'
      simp only [fv_inf_cs, BoundedFormula.freeVarFinset, Finset.mem_union] at hiff
      rcases hiff with (hbit | hA) | (hA | hbit)
      · exact hbit_u hbit
      · exact hu_A hA
      · exact hu_A hA
      · exact hbit_u hbit

private theorem bitComp_fresh_i_cs {pm : Option ℕ} {k : ℕ} (E : ExtDefSpec pm k)
    (y i u : ℕ) (s : (extTacLang k E.ar).Term ℕ) (ψ : L_TAC0.Formula ℕ)
    (hyi : y ≠ i) (hu_i : u ≠ i) (his : i ∉ s.varFinset) :
    FreshForList i [neF (varT y) (padT oneT (varT u)),
      bdAllLt i (lenT (varT u)) ((eqF (bitT (varT i) (varT y)) oneT).iff ψ),
      leF (varT y) (padT oneT (varT u)),
      leF (varT u) (boundTerm E s), termGraph E s (varT u)] := by
  intro φ hφ hm
  have hpad_i : i ∉ (padT oneT (varT (b := false) u)).varFinset := fun h => by
    rcases varFinset_func2_cs h with h1 | h2
    · simp [Term.varFinset] at h1
    · simp only [Term.varFinset, Finset.mem_singleton] at h2; omega
  rcases List.mem_cons.mp hφ with rfl | hφ1
  · simp only [eqF_eq_equal, Term.equal, Term.bdEqual, BoundedFormula.freeVarFinset,
      Finset.union_empty, Finset.mem_union] at hm
    rcases hm with h1 | h2
    · have h' : i ∈ (varT (b := false) y).varFinset := relabel_varFinsetLeft_subset _ h1
      simp only [Term.varFinset, Finset.mem_singleton] at h'; omega
    · exact hpad_i (relabel_varFinsetLeft_subset _ h2)
  · rcases List.mem_cons.mp hφ1 with rfl | hφ2
    · exact not_mem_freeVarFinset_allVar i _ hm
    · rcases List.mem_cons.mp hφ2 with rfl | hφ3
      · simp only [leF_eq_rel, Relations.formula, Relations.boundedFormula,
          BoundedFormula.freeVarFinset, Finset.mem_biUnion, Finset.mem_univ, true_and] at hm
        obtain ⟨l, hl⟩ := hm; fin_cases l
        · have h' : i ∈ (varT (b := false) y).varFinset := relabel_varFinsetLeft_subset _ hl
          simp only [Term.varFinset, Finset.mem_singleton] at h'; omega
        · exact hpad_i (relabel_varFinsetLeft_subset _ hl)
      · rcases List.mem_cons.mp hφ3 with rfl | hφ4
        · simp only [leF_eq_rel, Relations.formula, Relations.boundedFormula,
            BoundedFormula.freeVarFinset, Finset.mem_biUnion, Finset.mem_univ, true_and] at hm
          obtain ⟨l, hl⟩ := hm; fin_cases l
          · have h' : i ∈ (varT (b := false) u).varFinset := relabel_varFinsetLeft_subset _ hl
            simp only [Term.varFinset, Finset.mem_singleton] at h'; omega
          · exact his (boundTerm_varFinset E s (relabel_varFinsetLeft_subset _ hl))
        · rcases List.mem_singleton.mp hφ4 with rfl
          rcases Finset.mem_union.mp (termGraph_freeVarFinset E s (varT u) hm) with h1 | h2
          · simp only [Term.varFinset, Finset.mem_singleton] at h1; omega
          · exact his h2

private theorem bitComp_all_i_cs {pm : Option ℕ} {k : ℕ} (E : ExtDefSpec pm k)
    (y i u : ℕ) (s : (extTacLang k E.ar).Term ℕ) (A : (extTacLang k E.ar).Formula ℕ)
    (ψ : L_TAC0.Formula ℕ) (hyi : y ≠ i) (hu_i : u ≠ i) (his : i ∉ s.varFinset)
    (hA1 : Derives tac0Spec [elimF E A] [ψ]) (hA2 : Derives tac0Spec [ψ] [elimF E A]) :
    Derives tac0Spec [neF (varT y) (padT oneT (varT u)),
      bdAllLt i (lenT (varT u)) ((eqF (bitT (varT i) (varT y)) oneT).iff ψ),
      leF (varT y) (padT oneT (varT u)),
      leF (varT u) (boundTerm E s), termGraph E s (varT u)]
      [elimF E (eBdAllLt i (eLenT s) ((eEqF (eBitT (eVarT i) (eVarT y)) eOneT).iff A))] := by
  set Γy : List (L_TAC0.Formula ℕ) := [neF (varT y) (padT oneT (varT u)),
    bdAllLt i (lenT (varT u)) ((eqF (bitT (varT i) (varT y)) oneT).iff ψ),
    leF (varT y) (padT oneT (varT u)),
    leF (varT u) (boundTerm E s), termGraph E s (varT u)]
  have hlen : Derives tac0Spec Γy [termGraph E (eLenT s) (lenT (varT u))] :=
    weakL1_cs mem4_cs (termGraph_len E s (varT u))
  have hall_i := elimF_allVar_iff E i ((eLeF (eVarT i) (eLenT s)).imp
    ((eNeF (eVarT i) (eLenT s)).imp ((eEqF (eBitT (eVarT i) (eVarT y)) eOneT).iff A)))
  refine cut1_cs _ ?_ (weakL1_cs mem0_cs hall_i.2)
  refine allR_cs i i _ (bitComp_fresh_i_cs E y i u s ψ hyi hu_i his)
    (fun _ h => absurd h List.not_mem_nil) (not_mem_freeVarFinset_allVar i _) ?_
  have heBody_i : subst1 i (varT i) (elimF E ((eLeF (eVarT i) (eLenT s)).imp
      ((eNeF (eVarT i) (eLenT s)).imp ((eEqF (eBitT (eVarT i) (eVarT y)) eOneT).iff A)))) =
      (elimF E (eLeF (eVarT i) (eLenT s))).imp (((elimF E (eEqF (eVarT i) (eLenT s))).not).imp
        ((elimF E (eEqF (eBitT (eVarT i) (eVarT y)) eOneT)).iff (elimF E A))) := by
    rw [subst1_self_var, elimF_imp, elimF_imp, elimF_not, elimF_iff]
  refine cast_head_cs heBody_i.symm (impR_cs _ _ (impR_cs _ _ ?_))
  set Γi : List (L_TAC0.Formula ℕ) :=
    (elimF E (eEqF (eVarT i) (eLenT s))).not :: elimF E (eLeF (eVarT i) (eLenT s)) :: Γy
  have hlen_i : Derives tac0Spec Γi [termGraph E (eLenT s) (lenT (varT u))] :=
    weakL_sub_cs (fun _ hφ => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hφ)) hlen
  have hle_iu : Derives tac0Spec Γi [leF (varT i) (lenT (varT u))] :=
    cut1_cs _ hlen_i (weakL2_cs mem0_cs mem2_cs
      (elimF_eLeF_var_iff_of_graph E i (eLenT s) (lenT (varT u))).1)
  have hne_iu : Derives tac0Spec Γi [neF (varT i) (lenT (varT u))] :=
    notR_cs (cut1_cs _ (weakL_sub_cs (fun _ h => List.mem_cons_of_mem _ h) hlen_i)
      (cut1_cs (elimF E (eEqF (eVarT i) (eLenT s)))
        (weakL2_cs mem0_cs mem1_cs
          (elimF_eEqF_var_iff_of_graph E i (eLenT s) (lenT (varT u))).2)
        (weakL2_cs mem3_cs mem0_cs (notL_cs (of_mem_cs mem0_cs mem0_cs)))))
  have hinst : Derives tac0Spec Γi [(eqF (bitT (varT i) (varT y)) oneT).iff ψ] := by
    have hbody : Derives tac0Spec Γi
        [(leF (varT i) (lenT (varT u))).imp
          ((neF (varT i) (lenT (varT u))).imp ((eqF (bitT (varT i) (varT y)) oneT).iff ψ))] := by
      refine cut1_cs (bdAllLt i (lenT (varT u)) ((eqF (bitT (varT i) (varT y)) oneT).iff ψ))
        (of_mem_cs mem3_cs mem0_cs) (allL_cs i (varT i) _ ?_)
      exact cast_l0_cs (subst1_self_var i _).symm (of_mem_cs mem0_cs mem0_cs)
    exact Derives.mp (Derives.mp hbody hle_iu) hne_iu
  have hbit_raw := elimF_embed_iff E (eqF (bitT (varT i) (varT y)) oneT)
  have hbit1 : Derives tac0Spec [elimF E (eEqF (eBitT (eVarT i) (eVarT y)) eOneT)]
      [eqF (bitT (varT i) (varT y)) oneT] :=
    cast_l0_cs (congrArg (elimF E) (embedF_bitEq_cs i y)) hbit_raw.1
  have hbit2 : Derives tac0Spec [eqF (bitT (varT i) (varT y)) oneT]
      [elimF E (eEqF (eBitT (eVarT i) (eVarT y)) eOneT)] :=
    cast_head_cs (congrArg (elimF E) (embedF_bitEq_cs i y)) hbit_raw.2
  refine iffR_cs ?_ ?_
  · exact cut1_cs _ (weakL1_cs mem0_cs hbit1)
      (cut1_cs ψ (cut1_cs _ (weakL_sub_cs
          (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)) hinst)
        (Derives.iffL1 (of_mem_cs mem0_cs mem0_cs) (of_mem_cs mem0_cs mem0_cs)))
        (weakL1_cs mem0_cs hA2))
  · exact cut1_cs ψ (weakL1_cs mem0_cs hA1)
      (cut1_cs _ (cut1_cs _ (weakL_sub_cs
          (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)) hinst)
        (Derives.iffL2 (of_mem_cs mem0_cs mem0_cs) (of_mem_cs mem0_cs mem0_cs)))
        (weakL1_cs mem0_cs hbit2))

private theorem bitComp_body_y_cs {pm : Option ℕ} {k : ℕ} (E : ExtDefSpec pm k)
    (y i u : ℕ) (s : (extTacLang k E.ar).Term ℕ) (A : (extTacLang k E.ar).Formula ℕ)
    (ψ : L_TAC0.Formula ℕ) (hyi : y ≠ i) (hu_i : u ≠ i) (his : i ∉ s.varFinset)
    (hA1 : Derives tac0Spec [elimF E A] [ψ]) (hA2 : Derives tac0Spec [ψ] [elimF E A]) :
    Derives tac0Spec [neF (varT y) (padT oneT (varT u)),
      bdAllLt i (lenT (varT u)) ((eqF (bitT (varT i) (varT y)) oneT).iff ψ),
      leF (varT y) (padT oneT (varT u)),
      leF (varT u) (boundTerm E s), termGraph E s (varT u)]
      [elimF E (eLeF (eVarT y) (ePadT eOneT s) ⊓
        (eNeF (eVarT y) (ePadT eOneT s) ⊓
          eBdAllLt i (eLenT s) ((eEqF (eBitT (eVarT i) (eVarT y)) eOneT).iff A)))] := by
  have heBody_y : elimF E (eLeF (eVarT y) (ePadT eOneT s) ⊓
      (eNeF (eVarT y) (ePadT eOneT s) ⊓
        eBdAllLt i (eLenT s) ((eEqF (eBitT (eVarT i) (eVarT y)) eOneT).iff A))) =
      elimF E (eLeF (eVarT y) (ePadT eOneT s)) ⊓
      ((elimF E (eEqF (eVarT y) (ePadT eOneT s))).not ⊓
        elimF E (eBdAllLt i (eLenT s) ((eEqF (eBitT (eVarT i) (eVarT y)) eOneT).iff A))) := by
    rw [elimF_and, elimF_and, elimF_not]
  refine cast_head_cs heBody_y.symm ?_
  set Γy : List (L_TAC0.Formula ℕ) := [neF (varT y) (padT oneT (varT u)),
    bdAllLt i (lenT (varT u)) ((eqF (bitT (varT i) (varT y)) oneT).iff ψ),
    leF (varT y) (padT oneT (varT u)),
    leF (varT u) (boundTerm E s), termGraph E s (varT u)]
  have hpad : Derives tac0Spec Γy [termGraph E (ePadT eOneT s) (padT oneT (varT u))] :=
    weakL1_cs mem4_cs (termGraph_pad_one E s (varT u))
  have h1 : Derives tac0Spec Γy [elimF E (eLeF (eVarT y) (ePadT eOneT s))] :=
    cut1_cs _ hpad (weakL2_cs mem0_cs mem3_cs
      (elimF_eLeF_var_iff_of_graph E y (ePadT eOneT s) (padT oneT (varT u))).2)
  have h2 : Derives tac0Spec Γy [(elimF E (eEqF (eVarT y) (ePadT eOneT s))).not] :=
    notR_cs (cut1_cs _ (weakL_sub_cs (fun _ h => List.mem_cons_of_mem _ h) hpad)
      (cut1_cs (eqF (varT y) (padT oneT (varT u)))
        (weakL2_cs mem0_cs mem1_cs
          (elimF_eEqF_var_iff_of_graph E y (ePadT eOneT s) (padT oneT (varT u))).1)
        (weakL2_cs mem3_cs mem0_cs (notL_cs (of_mem_cs mem0_cs mem0_cs)))))
  exact andR_cs h1 (andR_cs h2 (bitComp_all_i_cs E y i u s A ψ hyi hu_i his hA1 hA2))

/-- Soundness of the extended `(BC)` axiom under `elimF E`. -/
theorem derives_elimF_bitComp {pm : Option ℕ} {k : ℕ} (E : ExtDefSpec pm k)
    (y i : ℕ) (s : (extTacLang k E.ar).Term ℕ) (A : (extTacLang k E.ar).Formula ℕ)
    (hyi : y ≠ i) (hys : y ∉ s.varFinset) (his : i ∉ s.varFinset) (hyA : y ∉ A.freeVarFinset)
    (ψ : L_TAC0.Formula ℕ) (hψ : IsEsb tac0Spec ψ) (hψ_fv : ψ.freeVarFinset ⊆ A.freeVarFinset)
    (hA1 : Derives tac0Spec [elimF E A] [ψ]) (hA2 : Derives tac0Spec [ψ] [elimF E A]) :
    Derives tac0Spec [] [elimF E (eBitCompAxiom y i s A)] := by
  obtain ⟨u, hu_s, hu_A, hu_y, hu_i⟩ :
      ∃ u : ℕ, u ∉ s.varFinset ∧ u ∉ A.freeVarFinset ∧ u ≠ y ∧ u ≠ i := by
    refine ⟨max (max y i) (max (s.varFinset.sup _root_.id) (A.freeVarFinset.sup _root_.id)) + 1,
      fun h => ?_, fun h => ?_, by omega, by omega⟩
    · have hle := Finset.le_sup (f := _root_.id) h; simp only [id_eq] at hle; omega
    · have hle := Finset.le_sup (f := _root_.id) h; simp only [id_eq] at hle; omega
  have hbc0 : Derives tac0Spec [] [bitCompAxiom y i (varT u) ψ] :=
    Derives.bitComp (T := tac0Spec) y i (varT u) ψ hyi (by simp [Term.varFinset, hu_y.symm])
      (by simp [Term.varFinset, hu_i.symm]) (fun h => hyA (hψ_fv h)) hψ
  have hbc_eq : bitCompAxiom y i (varT u) ψ =
      exVar y (leF (varT y) (padT oneT (varT u)) ⊓
        (neF (varT y) (padT oneT (varT u)) ⊓
          bdAllLt i (lenT (varT u)) ((eqF (bitT (varT i) (varT y)) oneT).iff ψ))) := rfl
  have hbc := cast_head_cs hbc_eq hbc0
  have hebc : eBitCompAxiom (ar := E.ar) y i s A =
      exVar y (eLeF (eVarT y) (ePadT eOneT s) ⊓
        (eNeF (eVarT y) (ePadT eOneT s) ⊓
          eBdAllLt i (eLenT s) ((eEqF (eBitT (eVarT i) (eVarT y)) eOneT).iff A))) := rfl
  refine cut1_cs _ (termGraph_ex E s u hu_s) ?_
  refine exL_cs u u _ (fun _ h => absurd h List.not_mem_nil)
    (fun φ hφ => by
      rcases List.mem_singleton.mp hφ with rfl
      exact not_mem_eBitComp_cs E y i u s A hu_y hu_i hu_s hu_A)
    (not_mem_freeVarFinset_exVar u _) ?_
  refine cast_l0_cs (subst1_self_var u _).symm (andL_cs ?_)
  refine cast_head_cs (congrArg (elimF E) hebc.symm) ?_
  refine cut1_cs _ (weakL0_cs hbc) ?_
  have hex_y := elimF_exVar_iff E y (eLeF (eVarT y) (ePadT eOneT s) ⊓
    (eNeF (eVarT y) (ePadT eOneT s) ⊓
      eBdAllLt i (eLenT s) ((eEqF (eBitT (eVarT i) (eVarT y)) eOneT).iff A)))
  refine cut1_cs _ ?_ (weakL1_cs mem0_cs hex_y.2)
  refine exL_cs y y _
    (fun φ hφ hm => by
      rcases List.mem_cons.mp hφ with rfl | hφ'
      · simp only [Relations.formula, Relations.boundedFormula, BoundedFormula.freeVarFinset,
          Finset.mem_biUnion, Finset.mem_univ, true_and] at hm
        obtain ⟨l, hl⟩ := hm; fin_cases l
        · have h' : y ∈ (varT (b := false) u).varFinset := relabel_varFinsetLeft_subset _ hl
          simp only [Term.varFinset, Finset.mem_singleton] at h'; omega
        · exact hys (boundTerm_varFinset E s (relabel_varFinsetLeft_subset _ hl))
      · rcases List.mem_singleton.mp hφ' with rfl
        rcases Finset.mem_union.mp (termGraph_freeVarFinset E s (varT u) hm) with h1 | h2
        · simp only [Term.varFinset, Finset.mem_singleton] at h1; omega
        · exact hys h2)
    (fun φ hφ hm => by
      rcases List.mem_singleton.mp hφ with rfl
      exact not_mem_freeVarFinset_exVar y _ hm)
    (not_mem_freeVarFinset_exVar y _) ?_
  refine cast_l0_cs (subst1_self_var y _).symm ?_
  refine exR_cs y (varT y) _ (cast_head_cs (subst1_self_var y _).symm ?_)
  refine andL_cs (permL_cs (List.Perm.swap _ _ _) (andL_cs ?_))
  exact bitComp_body_y_cs E y i u s A ψ hyi hu_i his hA1 hA2

/-- Lifting an extended `eBdExUnique x s A` derivation (under `elimF E`) into base
`bdExUnique x (boundTerm E s) (elimF E (eLeF (eVarT x) s) ⊓ ψA)`. -/
theorem derives_bdExUnique_of_elimF {pm : Option ℕ} {k : ℕ} (E : ExtDefSpec pm k)
    (x : ℕ) (s : (extTacLang k E.ar).Term ℕ) (A : (extTacLang k E.ar).Formula ℕ)
    (ψA : L_TAC0.Formula ℕ) (hxs : x ∉ s.varFinset)
    (hA1 : Derives tac0Spec [elimF E A] [ψA]) (hA2 : Derives tac0Spec [ψA] [elimF E A])
    (ihU : Derives tac0Spec [] [elimF E (eBdExUnique x s A)]) :
    Derives tac0Spec [] [bdExUnique x (boundTerm E s) (elimF E (eLeF (eVarT x) s) ⊓ ψA)] := by
  let A' : L_TAC0.Formula ℕ := elimF E (eLeF (eVarT x) s) ⊓ ψA
  have hU_and : elimF E (eBdExUnique x s A) =
      elimF E (eBdEx x s A) ⊓ elimF E (allVar x (allVar (freshVar x s A)
        (((eLeF (eVarT x) s ⊓ A) ⊓
          (eLeF (eVarT (freshVar x s A)) s ⊓ subst1 x (eVarT (freshVar x s A)) A)).imp
            (eEqF (eVarT x) (eVarT (freshVar x s A)))))) := by
    rw [eBdExUnique_eq_inf, elimF_and]
  have hex_e : Derives tac0Spec [] [elimF E (eBdEx x s A)] :=
    cut1_cs _ (cast_head_cs hU_and ihU) (andL_cs (of_mem_cs mem0_cs mem0_cs))
  have huniq_e : Derives tac0Spec []
      [elimF E (allVar x (allVar (freshVar x s A) (((eLeF (eVarT x) s ⊓ A) ⊓
        (eLeF (eVarT (freshVar x s A)) s ⊓ subst1 x (eVarT (freshVar x s A)) A)).imp
          (eEqF (eVarT x) (eVarT (freshVar x s A))))))] :=
    cut1_cs _ (cast_head_cs hU_and ihU) (andL_cs (of_mem_cs mem1_cs mem0_cs))
  have hex' : Derives tac0Spec [] [bdEx x (boundTerm E s) A'] := by
    refine cut1_cs (exVar x (elimF E (eLeF (eVarT x) s ⊓ A)))
      (cut1_cs _ hex_e (elimF_exVar_iff E x _).1) ?_
    refine exL_cs x x _ (fun _ h => absurd h List.not_mem_nil)
      (fun χ hχ hm => by
        rcases List.mem_singleton.mp hχ with rfl; exact not_mem_freeVarFinset_exVar x _ hm)
      (not_mem_freeVarFinset_exVar x _) ?_
    refine cast_l0_cs ((subst1_self_var x _).trans (elimF_and E _ _)).symm (andL_cs ?_)
    refine exR_cs x (varT x) _ (cast_head_cs (subst1_self_var x _).symm ?_)
    exact andR_cs (weakL1_cs mem0_cs (elimF_leF_implies_bound E x s))
      (andR_cs (of_mem_cs mem0_cs mem0_cs) (weakL1_cs mem1_cs hA1))
  refine derives_bdExUnique_of_uniq hex' fun z hzx hzb hzA' => ?_
  set z0 := freshVar x s A
  have hz0_gt : x < z0 := freshVar_gt_var x s A
  have hz0_s : z0 ∉ s.varFinset := freshVar_not_mem_term x s A
  have hz0_A : z0 ∉ A.freeVarFinset := freshVar_not_mem_formula x s A
  have hinst1 : Derives tac0Spec []
      [elimF E (allVar z0 (((eLeF (eVarT x) s ⊓ A) ⊓
        (eLeF (eVarT z0) s ⊓ subst1 x (eVarT z0) A)).imp (eEqF (eVarT x) (eVarT z0))))] :=
    cut1_cs _ (cut1_cs _ huniq_e (elimF_allVar_iff E x _).1)
      (allL_cs x (varT x) _ (cast_l0_cs (subst1_self_var x _).symm (of_mem_cs mem0_cs mem0_cs)))
  have hinst2 : Derives tac0Spec []
      [subst1 z0 (varT z) (elimF E (((eLeF (eVarT x) s ⊓ A) ⊓
        (eLeF (eVarT z0) s ⊓ subst1 x (eVarT z0) A)).imp (eEqF (eVarT x) (eVarT z0))))] :=
    cut1_cs _ (cut1_cs _ hinst1 (elimF_allVar_iff E z0 _).1)
      (allL_cs z0 (varT z) _ (of_mem_cs mem0_cs mem0_cs))
  have hinst3_raw : Derives tac0Spec []
      [elimF E (((eLeF (eVarT x) s ⊓ A) ⊓
        (eLeF (eVarT z) s ⊓ subst1 x (eVarT z) A)).imp (eEqF (eVarT x) (eVarT z)))] := by
    have hsub : subst1 z0 (eVarT z) (((eLeF (eVarT x) s ⊓ A) ⊓
        (eLeF (eVarT z0) s ⊓ subst1 x (eVarT z0) A)).imp (eEqF (eVarT x) (eVarT z0))) =
        ((eLeF (eVarT x) s ⊓ A) ⊓ (eLeF (eVarT z) s ⊓ subst1 x (eVarT z) A)).imp
          (eEqF (eVarT x) (eVarT z)) := by
      change ((((eLeF _ _).subst _ ⊓ A.subst _) ⊓
        ((eLeF _ _).subst _ ⊓ (subst1 x (eVarT z0) A).subst _)).imp ((eEqF _ _).subst _)) = _
      have hA_fix : A.subst (fun v => if v = z0 then eVarT z else eVarT v) = A :=
        (formula_subst_congr (σ₂ := Term.var) fun v hv => by
          have hne : v ≠ z0 := fun h => hz0_A (h ▸ hv); simp [hne]).trans (formula_subst_var A)
      have hA_sub : (subst1 x (eVarT z0) A).subst
          (fun v => if v = z0 then eVarT z else eVarT v) = subst1 x (eVarT z) A := by
        simp only [subst1, formula_subst_subst]
        refine formula_subst_congr fun v hv => ?_
        by_cases hvx : v = x
        · subst hvx; simp [Term.subst]
        · have hvz : v ≠ z0 := fun h => hz0_A (h ▸ hv); simp [hvx, hvz, Term.subst]
      have hne : x ≠ z0 := by omega
      rw [subst_eLeF_cs, subst_eLeF_cs, subst_eEqF_cs]
      simp only [Term.subst, hne, ↓reduceIte]
      rw [subst_notMem_cs hz0_s, hA_fix, hA_sub]
    exact cast_head_cs (congrArg (elimF E) hsub)
      (cut1_cs _ hinst2 (elimF_subst1_var E _ z0 z).2)
  have hinst3_eq : elimF E (((eLeF (eVarT x) s ⊓ A) ⊓
      (eLeF (eVarT z) s ⊓ subst1 x (eVarT z) A)).imp (eEqF (eVarT x) (eVarT z))) =
      ((elimF E (eLeF (eVarT x) s) ⊓ elimF E A) ⊓
        (elimF E (eLeF (eVarT z) s) ⊓ elimF E (subst1 x (eVarT z) A))).imp
          (elimF E (eEqF (eVarT x) (eVarT z))) := by
    rw [elimF_imp, elimF_and, elimF_and, elimF_and]
  have hinst3 := cast_head_cs hinst3_eq hinst3_raw
  have hsub_A' : subst1 x (varT z) A' =
      subst1 x (varT z) (elimF E (eLeF (eVarT x) s)) ⊓ subst1 x (varT z) ψA := rfl
  refine andL_cs (permL_cs
    ((List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ _)))
    (cast_l0_cs hsub_A'.symm (andL_cs ?_)))
  have hle_z : Derives tac0Spec [subst1 x (varT z) (elimF E (eLeF (eVarT x) s))]
      [elimF E (eLeF (eVarT z) s)] := by
    have hsub : subst1 x (eVarT z) (eLeF (eVarT x) s) = eLeF (eVarT z) s := by
      rw [subst1, subst_eLeF_cs]; simp only [Term.subst, ↓reduceIte]; rw [subst_notMem_cs hxs]
    exact cast_head_cs (congrArg (elimF E) hsub) (elimF_subst1_var E (eLeF (eVarT x) s) x z).2
  have hAz : Derives tac0Spec [subst1 x (varT z) ψA] [elimF E (subst1 x (eVarT z) A)] :=
    cut1_cs _ (subst1_d_cs x (varT z) hA2) (weakL1_cs mem0_cs (elimF_subst1_var E A x z).2)
  set Γu : List (L_TAC0.Formula ℕ) := [subst1 x (varT z) (elimF E (eLeF (eVarT x) s)),
    subst1 x (varT z) ψA, elimF E (eLeF (eVarT x) s), ψA]
  have heq_e : Derives tac0Spec Γu [elimF E (eEqF (eVarT x) (eVarT z))] :=
    Derives.mp (weakL0_cs hinst3)
      (andR_cs
        (andR_cs (of_mem_cs mem2_cs mem0_cs) (weakL1_cs mem3_cs hA2))
        (andR_cs (weakL1_cs mem0_cs hle_z) (weakL1_cs mem1_cs hAz)))
  have heq_emb : embedF (ar := E.ar) (eqF (varT x) (varT z)) = eEqF (eVarT x) (eVarT z) := by
    rw [embedF_eqF]; rfl
  have heq_i : Derives tac0Spec [elimF E (eEqF (eVarT x) (eVarT z))] [eqF (varT x) (varT z)] :=
    cast_l0_cs (congrArg (elimF E) heq_emb) (elimF_embed_iff E (eqF (varT x) (varT z))).1
  exact cut1_cs _ heq_e (weakL1_cs mem0_cs heq_i)

end

end Papers.arxiv_2605_23805
