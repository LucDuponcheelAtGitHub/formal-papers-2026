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

public import Papers.arxiv_2605_23805.ConservExtSound
import Mathlib.Tactic.FinCases

/-!
# Conservative Extensions of `TAC⁰` and `TAC⁰[n]` (`arXiv:2605.23805`, Sec. 4.1 & 4.3)

This module completes the conservative extension and `esb`-formula elimination theorems for `TAC⁰`
(`ArXiv_ICALP.tex:2302`, Clote–Takeuti) and `TAC⁰[n]` (`prop:conservext`,
`ArXiv_ICALP.tex:3070`).

## Main results

* `elimF_sound_and_esb`: simultaneous soundness of `elimF E` (`ExtDerives pm E Γ Δ → Derives
  tac0Spec (Γ.map (elimF E)) (Δ.map (elimF E))`) and base `esb` representability of every
  `ExtIsEsb pm E φ`.
* `conserv_ext_of_spec`: `ExtDerives pm E (Γ.map embedF) (Δ.map embedF) ↔ Derives (tac0FamilySpec
  pm) Γ Δ`.
* `ext_esb_equiv_base`: every extended `esb`-formula is provably equivalent to an embedded base
  `esb`-formula without the new symbols.
* `prop_conservext_TAC0`: conservative extension of `TAC⁰` by any finite tuple `f₁, …, fₖ` of
  `esb`-definable functions (`ArXiv_ICALP.tex:2302`).
* `prop_conservext`: Proposition `prop:conservext` (`ArXiv_ICALP.tex:3070`) for `TAC⁰[n](f)`.
-/

namespace Papers.arxiv_2605_23805

open FirstOrder FirstOrder.Language

public section

private theorem subst_notMem_ce {L : Language} {x : ℕ} {t s : L.Term ℕ} (hx : x ∉ t.varFinset) :
    t.subst (fun v => if v = x then s else Term.var v) = t := substTerm1_of_notMem hx

private theorem cut_ce {Γ Δ : List (L_TAC0.Formula ℕ)} (φ : L_TAC0.Formula ℕ)
    (h1 : Derives tac0Spec Γ (φ :: Δ)) (h2 : Derives tac0Spec (φ :: Γ) Δ) :
    Derives tac0Spec Γ Δ := Derives.cut (T := tac0Spec) φ h1 h2

private theorem cut1_ce {Γ Δ : List (L_TAC0.Formula ℕ)} (φ : L_TAC0.Formula ℕ)
    (h1 : Derives tac0Spec Γ [φ]) (h2 : Derives tac0Spec (φ :: Γ) Δ) :
    Derives tac0Spec Γ Δ :=
  Derives.cut (T := tac0Spec) φ
    (h1.weakR_subset fun _ h => by
      rcases List.mem_singleton.mp h with rfl; exact List.mem_cons_self)
    h2

private theorem ext_cut1_ce {pm : Option ℕ} {k : ℕ} {E : ExtDefSpec pm k}
    {Γ Δ : List ((extTacLang k E.ar).Formula ℕ)} (φ : (extTacLang k E.ar).Formula ℕ)
    (h1 : ExtDerives pm E Γ [φ]) (h2 : ExtDerives pm E (φ :: Γ) Δ) :
    ExtDerives pm E Γ Δ :=
  ExtDerives.cut φ
    (h1.weakR_subset fun _ h => by
      rcases List.mem_singleton.mp h with rfl; exact List.mem_cons_self)
    h2

private theorem mem0_ce {α : Type*} {a : α} {l : List α} : a ∈ a :: l := List.mem_cons_self
private theorem mem1_ce {α : Type*} {a b : α} {l : List α} : b ∈ a :: b :: l :=
  List.mem_cons_of_mem _ List.mem_cons_self
private theorem mem2_ce {α : Type*} {a b c : α} {l : List α} : c ∈ a :: b :: c :: l :=
  List.mem_cons_of_mem _ mem1_ce
private theorem mem3_ce {α : Type*} {a b c d : α} {l : List α} : d ∈ a :: b :: c :: d :: l :=
  List.mem_cons_of_mem _ mem2_ce
private theorem mem4_ce {α : Type*} {a b c d e : α} {l : List α} :
    e ∈ a :: b :: c :: d :: e :: l := List.mem_cons_of_mem _ mem3_ce

private theorem cast_head_ce {Γ : List (L_TAC0.Formula ℕ)} {φ ψ : L_TAC0.Formula ℕ}
    (h : φ = ψ) (d : Derives tac0Spec Γ [φ]) : Derives tac0Spec Γ [ψ] := h ▸ d

private theorem cast_r0_ce {Γ Δ : List (L_TAC0.Formula ℕ)} {φ ψ : L_TAC0.Formula ℕ}
    (h : φ = ψ) (d : Derives tac0Spec Γ (φ :: Δ)) : Derives tac0Spec Γ (ψ :: Δ) := h ▸ d

private theorem cast_l0_ce {Γ Δ : List (L_TAC0.Formula ℕ)} {φ ψ : L_TAC0.Formula ℕ}
    (h : φ = ψ) (d : Derives tac0Spec (φ :: Γ) Δ) : Derives tac0Spec (ψ :: Γ) Δ := h ▸ d

private theorem cast_seq_ce {Γ₁ Γ₂ Δ₁ Δ₂ : List (L_TAC0.Formula ℕ)}
    (hΓ : Γ₁ = Γ₂) (hΔ : Δ₁ = Δ₂) (d : Derives tac0Spec Γ₁ Δ₁) :
    Derives tac0Spec Γ₂ Δ₂ := hΓ ▸ hΔ ▸ d

private theorem permL_ce {Γ₁ Γ₂ Δ : List (L_TAC0.Formula ℕ)} (hp : Γ₁.Perm Γ₂)
    (d : Derives tac0Spec Γ₁ Δ) : Derives tac0Spec Γ₂ Δ := Derives.permL (T := tac0Spec) hp d

private theorem andL_ce {Γ Δ : List (L_TAC0.Formula ℕ)} {φ ψ : L_TAC0.Formula ℕ}
    (d : Derives tac0Spec (φ :: ψ :: Γ) Δ) : Derives tac0Spec (φ ⊓ ψ :: Γ) Δ :=
  Derives.andL (T := tac0Spec) d

private theorem andR_ce {Γ : List (L_TAC0.Formula ℕ)} {φ ψ : L_TAC0.Formula ℕ}
    (d1 : Derives tac0Spec Γ [φ]) (d2 : Derives tac0Spec Γ [ψ]) :
    Derives tac0Spec Γ [φ ⊓ ψ] := Derives.andR (T := tac0Spec) d1 d2

private theorem impL_ce {Γ Δ : List (L_TAC0.Formula ℕ)} (φ ψ : L_TAC0.Formula ℕ)
    (d1 : Derives tac0Spec Γ (φ :: Δ)) (d2 : Derives tac0Spec (ψ :: Γ) Δ) :
    Derives tac0Spec (φ.imp ψ :: Γ) Δ := Derives.impL (T := tac0Spec) φ ψ d1 d2

private theorem impR_ce {Γ Δ : List (L_TAC0.Formula ℕ)} (φ ψ : L_TAC0.Formula ℕ)
    (d : Derives tac0Spec (φ :: Γ) (ψ :: Δ)) : Derives tac0Spec Γ (φ.imp ψ :: Δ) :=
  Derives.impR (T := tac0Spec) φ ψ d

private theorem exR_ce {Γ Δ : List (L_TAC0.Formula ℕ)} (x : ℕ) (t : L_TAC0.Term ℕ)
    (φ : L_TAC0.Formula ℕ) (d : Derives tac0Spec Γ (subst1 x t φ :: Δ)) :
    Derives tac0Spec Γ (exVar x φ :: Δ) := Derives.exR (T := tac0Spec) x t φ d

private theorem subst1_d_ce {Γ Δ : List (L_TAC0.Formula ℕ)} (x : ℕ) (t : L_TAC0.Term ℕ)
    (h : Derives tac0Spec Γ Δ) :
    Derives tac0Spec (Γ.map (fun φ : L_TAC0.Formula ℕ => subst1 x t φ))
      (Δ.map (fun φ : L_TAC0.Formula ℕ => subst1 x t φ)) :=
  Derives.subst1 (T := tac0Spec) x t h

private theorem weakL0_ce {Γ Δ : List (L_TAC0.Formula ℕ)} (h : Derives tac0Spec [] Δ) :
    Derives tac0Spec Γ Δ := h.weakL_subset fun _ hφ => absurd hφ List.not_mem_nil

private theorem weakL1_ce {a : L_TAC0.Formula ℕ} {Γ Δ : List (L_TAC0.Formula ℕ)}
    (ha : a ∈ Γ) (h : Derives tac0Spec [a] Δ) : Derives tac0Spec Γ Δ :=
  h.weakL_subset fun _ hφ => by rcases List.mem_singleton.mp hφ with rfl; exact ha

private theorem weakL2_ce {a b : L_TAC0.Formula ℕ} {Γ Δ : List (L_TAC0.Formula ℕ)}
    (ha : a ∈ Γ) (hb : b ∈ Γ) (h : Derives tac0Spec [a, b] Δ) : Derives tac0Spec Γ Δ :=
  h.weakL_subset fun _ hφ => by
    rcases List.mem_cons.mp hφ with rfl | hφ
    · exact ha
    · rcases List.mem_singleton.mp hφ with rfl; exact hb

private theorem weakR1_ce {a : L_TAC0.Formula ℕ} {Γ Δ : List (L_TAC0.Formula ℕ)}
    (ha : a ∈ Δ) (h : Derives tac0Spec Γ [a]) : Derives tac0Spec Γ Δ :=
  h.weakR_subset fun _ hφ => by rcases List.mem_singleton.mp hφ with rfl; exact ha

private theorem weakR_ins1_ce {Γ Δ : List (L_TAC0.Formula ℕ)} {a b : L_TAC0.Formula ℕ}
    (h : Derives tac0Spec Γ (a :: Δ)) : Derives tac0Spec Γ (a :: b :: Δ) :=
  Derives.permR (T := tac0Spec) (List.Perm.swap a b Δ) (Derives.weakR (T := tac0Spec) b h)

private theorem mem_fv_leF_var_ce {v a : ℕ} {s : L_TAC0.Term ℕ}
    (h : v ∈ (leF (varT a) s).freeVarFinset) : v = a ∨ v ∈ s.varFinset := by
  simp only [leF_eq_rel, Relations.formula, Relations.boundedFormula, BoundedFormula.freeVarFinset,
    Finset.mem_biUnion, Finset.mem_univ, true_and] at h
  obtain ⟨l, hl⟩ := h; fin_cases l
  · left; have h' : v ∈ (varT (b := false) a).varFinset := relabel_varFinsetLeft_subset _ hl
    simpa [Term.varFinset] using h'
  · right; exact relabel_varFinsetLeft_subset _ hl

private theorem mem_fv_eLeF_len_ce {k : ℕ} {ar : Fin k → ℕ} {v x : ℕ}
    {t : (extTacLang k ar).Term ℕ}
    (h : v ∈ (eLeF (eVarT (ar := ar) x) (eLenT t)).freeVarFinset) : v = x ∨ v ∈ t.varFinset := by
  simp only [Relations.formula, Relations.boundedFormula, BoundedFormula.freeVarFinset,
    Finset.mem_biUnion, Finset.mem_univ, true_and] at h
  obtain ⟨l, hl⟩ := h; fin_cases l
  · left; have h' : v ∈ (eVarT (ar := ar) x).varFinset := relabel_varFinsetLeft_subset _ hl
    simpa [Term.varFinset] using h'
  · right; have h' : v ∈ (eLenT (ar := ar) t).varFinset := relabel_varFinsetLeft_subset _ hl
    simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and] at h'
    obtain ⟨j, hj⟩ := h'; fin_cases j; exact hj

private theorem weakL_sub_ce {Γ Γ' Δ : List (L_TAC0.Formula ℕ)}
    (hsub : ∀ φ ∈ Γ, φ ∈ Γ') (h : Derives tac0Spec Γ Δ) : Derives tac0Spec Γ' Δ :=
  h.weakL_subset hsub

private theorem of_mem_ce {Γ Δ : List (L_TAC0.Formula ℕ)} {φ : L_TAC0.Formula ℕ}
    (h1 : φ ∈ Γ) (h2 : φ ∈ Δ) : Derives tac0Spec Γ Δ := Derives.of_mem (T := tac0Spec) h1 h2

private theorem exL_ce {Γ Δ : List (L_TAC0.Formula ℕ)} (x y : ℕ) (φ : L_TAC0.Formula ℕ)
    (hΓ : FreshForList y Γ) (hΔ : FreshForList y Δ) (hφ : y ∉ (exVar x φ).freeVarFinset)
    (h : Derives tac0Spec (subst1 x (varT y) φ :: Γ) Δ) :
    Derives tac0Spec (exVar x φ :: Γ) Δ := Derives.exL (T := tac0Spec) x y φ hΓ hΔ hφ h

private theorem allR_ce {Γ Δ : List (L_TAC0.Formula ℕ)} (x a : ℕ) (φ : L_TAC0.Formula ℕ)
    (hΓ : FreshForList a Γ) (hΔ : FreshForList a Δ) (hφ : a ∉ (allVar x φ).freeVarFinset)
    (h : Derives tac0Spec Γ (subst1 x (varT a) φ :: Δ)) :
    Derives tac0Spec Γ (allVar x φ :: Δ) := Derives.allR (T := tac0Spec) x a φ hΓ hΔ hφ h

private theorem allL_ce {Γ Δ : List (L_TAC0.Formula ℕ)} (x : ℕ) (t : L_TAC0.Term ℕ)
    (φ : L_TAC0.Formula ℕ) (h : Derives tac0Spec (subst1 x t φ :: Γ) Δ) :
    Derives tac0Spec (allVar x φ :: Γ) Δ := Derives.allL (T := tac0Spec) x t φ h

private theorem fv_not_ce2 {L : FirstOrder.Language} (φ : L.Formula ℕ) :
    φ.not.freeVarFinset = φ.freeVarFinset := by
  change (φ.imp ⊥).freeVarFinset = _; simp [BoundedFormula.freeVarFinset]

private theorem fv_inf_ce2 {L : FirstOrder.Language} (φ ψ : L.Formula ℕ) :
    (φ ⊓ ψ).freeVarFinset = φ.freeVarFinset ∪ ψ.freeVarFinset := by
  change (φ.imp ψ.not).not.freeVarFinset = _
  rw [fv_not_ce2]; simp only [BoundedFormula.freeVarFinset, Finset.union_empty]

private theorem embedT_func0_ce {k : ℕ} {ar : Fin k → ℕ} (f : TacFunc false 0) :
    embedT (ar := ar) (Term.func f Fin.elim0) = Term.func (ExtTacFunc.base f) Fin.elim0 := by
  simp only [embedT_eq_onTerm, LHom.onTerm]; congr 1; funext i; exact Fin.elim0 i

private theorem embedT_func1_ce {k : ℕ} {ar : Fin k → ℕ} (f : TacFunc false 1) (t : L_TAC0.Term ℕ) :
    embedT (ar := ar) (Term.func f ![t]) = Term.func (ExtTacFunc.base f) ![embedT t] := by
  simp only [embedT_eq_onTerm, LHom.onTerm]; congr 1; funext j; fin_cases j; rfl

private theorem embedT_func2_ce {k : ℕ} {ar : Fin k → ℕ} (f : TacFunc false 2)
    (s t : L_TAC0.Term ℕ) :
    embedT (ar := ar) (Term.func f ![s, t]) =
      Term.func (ExtTacFunc.base f) ![embedT s, embedT t] := by
  simp only [embedT_eq_onTerm, LHom.onTerm]; congr 1; funext j; fin_cases j <;> rfl

/-! ### Simultaneous Soundness of `elimF` and Base `esb` Representability -/

/-- Simultaneous elimination theorem:
1. Every extended derivation `ExtDerives pm E Γ Δ` translates via `elimF E` into a base
   `TAC⁰` derivation `Derives tac0Spec (Γ.map (elimF E)) (Δ.map (elimF E))`.
2. Every extended `esb` formula `φ` has a base `IsEsb tac0Spec` equivalent `ψ` with
   `ψ.freeVarFinset ⊆ φ.freeVarFinset`. -/
theorem elimF_sound_and_esb {pm : Option ℕ} {k : ℕ} (E : ExtDefSpec pm k) :
    (∀ Γ Δ, ExtDerives pm E Γ Δ →
      Derives tac0Spec (Γ.map (elimF E)) (Δ.map (elimF E))) ∧
    (∀ φ, ExtIsEsb pm E φ →
      ∃ ψ : L_TAC0.Formula ℕ, IsEsb tac0Spec ψ ∧ ψ.freeVarFinset ⊆ φ.freeVarFinset ∧
        Derives tac0Spec [elimF E φ] [ψ] ∧ Derives tac0Spec [ψ] [elimF E φ]) := by
  let M1 : ∀ Γ Δ, ExtDerives pm E Γ Δ → Prop :=
    fun Γ Δ _ => Derives tac0Spec (Γ.map (elimF E)) (Δ.map (elimF E))
  let M2 : ∀ φ, ExtIsEsb pm E φ → Prop :=
    fun φ _ => ∃ ψ : L_TAC0.Formula ℕ, IsEsb tac0Spec ψ ∧ ψ.freeVarFinset ⊆ φ.freeVarFinset ∧
      Derives tac0Spec [elimF E φ] [ψ] ∧ Derives tac0Spec [ψ] [elimF E φ]
  refine (fun
      b01 b02 b03 b04 b05 b06 b07 b08 b09 b10 b11 b12 b13 b14 b15
      b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 =>
    ⟨fun _ _ h => ExtDerives.rec (motive_1 := M1) (motive_2 := M2)
      b01 b02 b03 b04 b05 b06 b07 b08 b09 b10 b11 b12 b13 b14 b15
      b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 h,
     fun _ h => ExtIsEsb.rec (motive_1 := M1) (motive_2 := M2)
      b01 b02 b03 b04 b05 b06 b07 b08 b09 b10 b11 b12 b13 b14 b15
      b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 h⟩)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro φ; exact Derives.id (T := tac0Spec) (elimF E φ)
  · intro _ _ φ _ ih; exact Derives.weakL (T := tac0Spec) (elimF E φ) ih
  · intro _ _ φ _ ih; exact Derives.weakR (T := tac0Spec) (elimF E φ) ih
  · intro _ _ φ _ ih; exact Derives.contrL (T := tac0Spec) (elimF E φ) ih
  · intro _ _ φ _ ih; exact Derives.contrR (T := tac0Spec) (elimF E φ) ih
  · intro _ _ _ hp _ ih; exact Derives.permL (T := tac0Spec) (hp.map (elimF E)) ih
  · intro _ _ _ hp _ ih; exact Derives.permR (T := tac0Spec) (hp.map (elimF E)) ih
  · intro _ _ φ _ _ ih1 ih2; exact Derives.cut (T := tac0Spec) (elimF E φ) ih1 ih2
  · exact cast_l0_ce (elimF_falsum E).symm (Derives.botL (T := tac0Spec))
  · intro _ _ φ ψ _ _ ih1 ih2
    exact cast_l0_ce (elimF_imp E φ ψ).symm (impL_ce (elimF E φ) (elimF E ψ) ih1 ih2)
  · intro _ _ φ ψ _ ih
    exact cast_r0_ce (elimF_imp E φ ψ).symm (impR_ce (elimF E φ) (elimF E ψ) ih)
  · -- `allL`
    intro Γ Δ x t φ _ ih
    let u := max (max (t.varFinset.sup _root_.id) (φ.freeVarFinset.sup _root_.id))
      (max ((Γ.foldr (fun (χ : (extTacLang k E.ar).Formula ℕ) acc => χ.freeVarFinset ∪ acc)
          ∅).sup _root_.id)
        ((Δ.foldr (fun (χ : (extTacLang k E.ar).Formula ℕ) acc => χ.freeVarFinset ∪ acc)
          ∅).sup _root_.id)) + 1
    have hu_t : u ∉ t.varFinset := fun h => by
      have hle : u ≤ t.varFinset.sup _root_.id := Finset.le_sup (f := _root_.id) h; omega
    have hu_φ : u ∉ φ.freeVarFinset := fun h => by
      have hle : u ≤ φ.freeVarFinset.sup _root_.id := Finset.le_sup (f := _root_.id) h; omega
    have hu_Γ : FreshForList u (Γ.map (elimF E)) :=
      freshForList_map_elimF_of_sup_lt E u Γ (by omega)
    have hu_Δ : FreshForList u (Δ.map (elimF E)) :=
      freshForList_map_elimF_of_sup_lt E u Δ (by omega)
    have hu_all : u ∉ (elimF E (allVar x φ)).freeVarFinset := fun hm =>
      hu_φ (Finset.mem_of_mem_erase (freeVarFinset_allVar_subset x φ (elimF_freeVarFinset E _ hm)))
    refine cut_ce _ (weakR1_ce mem0_ce (weakL0_ce (termGraph_ex E t u hu_t))) ?_
    refine exL_ce u u _ (fun ψ hψ => by
        rcases List.mem_cons.mp hψ with rfl | hΓ
        · exact hu_all
        · exact hu_Γ ψ hΓ) hu_Δ (not_mem_freeVarFinset_exVar u _) ?_
    refine cast_l0_ce (subst1_self_var u _).symm (andL_ce ?_)
    have hall : Derives tac0Spec [elimF E (allVar x φ)] [subst1 x (varT u) (elimF E φ)] :=
      cut1_ce _ (elimF_allVar_iff E x φ).1
        (weakL1_ce mem0_ce (allL_ce x (varT u) (elimF E φ) (of_mem_ce mem0_ce mem0_ce)))
    have hsub := (elimF_subst_iff E φ x t (varT u)).2
    have hgoal : Derives tac0Spec (termGraph E t (varT u) :: elimF E (allVar x φ) ::
        Γ.map (elimF E)) (Δ.map (elimF E)) :=
      cut_ce (subst1 x (varT u) (elimF E φ))
        (weakR1_ce mem0_ce (weakL1_ce mem1_ce hall))
        (cut_ce (elimF E (subst1 x t φ))
          (weakR1_ce mem0_ce (weakL2_ce mem1_ce mem0_ce hsub))
          (weakL_sub_ce (fun _ hψ => by
            rcases List.mem_cons.mp hψ with rfl | hΓ
            · exact mem0_ce
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ hΓ)))) ih))
    exact weakL_sub_ce (fun _ hψ => List.mem_cons_of_mem _ hψ) hgoal
  · -- `allR`
    intro Γ Δ x a φ hΓ hΔ hφ _ ih
    refine cut_ce (allVar x (elimF E φ)) ?_
      (weakR1_ce mem0_ce (weakL1_ce mem0_ce (elimF_allVar_iff E x φ).2))
    refine allR_ce x a (elimF E φ)
      (fun ψ hψ hm => by
        obtain ⟨χ, hχ, rfl⟩ := List.mem_map.mp hψ
        exact hΓ χ hχ (elimF_freeVarFinset E χ hm))
      (fun ψ hψ hm => by
        rcases List.mem_cons.mp hψ with rfl | hψ'
        · exact hφ (elimF_freeVarFinset E _ hm)
        · obtain ⟨χ, hχ, rfl⟩ := List.mem_map.mp hψ'
          exact hΔ χ hχ (elimF_freeVarFinset E χ hm))
      (fun hm => by
        have hs := Finset.mem_erase.mp (freeVarFinset_allVar_subset x _ hm)
        exact hφ (by
          simpa [allVar_eq_all, BoundedFormula.freeVarFinset] using
            mem_freeVarFinset_bindVar_of_ne hs.1 (elimF_freeVarFinset E φ hs.2))) ?_
    exact cut_ce (elimF E (subst1 x (eVarT a) φ)) (weakR_ins1_ce (weakR_ins1_ce ih))
      (weakR1_ce mem0_ce (weakL1_ce mem0_ce (elimF_subst1_var E φ x a).1))
  · -- `eqRefl`
    intro t
    let u := t.varFinset.sup _root_.id + 1
    have hu_t : u ∉ t.varFinset := fun h => by
      have hle : u ≤ t.varFinset.sup _root_.id := Finset.le_sup (f := _root_.id) h; omega
    refine cut1_ce _ (termGraph_ex E t u hu_t) ?_
    refine exL_ce u u _ (fun _ h => absurd h List.not_mem_nil)
      (fun ψ hψ hm => by
        rcases List.mem_singleton.mp hψ with rfl
        have h' := elimF_freeVarFinset E _ hm
        simp only [Term.equal, Term.bdEqual, BoundedFormula.freeVarFinset, Finset.mem_union] at h'
        rcases h' with h1 | h1 <;> exact hu_t (relabel_varFinsetLeft_subset _ h1))
      (not_mem_freeVarFinset_exVar u _) ?_
    refine cast_l0_ce (subst1_self_var u _).symm (andL_ce ?_)
    exact derives_elimF_eqF_intro E t t (varT u) (varT u)
      (of_mem_ce mem1_ce mem0_ce) (of_mem_ce mem1_ce mem0_ce)
      (weakL0_ce (.eqRefl (T := tac0Spec) (varT u)))
  · -- `eqSubst`
    intro x t₁ t₂ φ
    let u₁ := max (max (t₁.varFinset.sup _root_.id) (t₂.varFinset.sup _root_.id))
      (φ.freeVarFinset.sup _root_.id) + 1
    let u₂ := u₁ + 1
    have hu1_1 : u₁ ∉ t₁.varFinset := fun h => by
      have hle : u₁ ≤ t₁.varFinset.sup _root_.id := Finset.le_sup (f := _root_.id) h; omega
    have hu1_2 : u₁ ∉ t₂.varFinset := fun h => by
      have hle : u₁ ≤ t₂.varFinset.sup _root_.id := Finset.le_sup (f := _root_.id) h; omega
    have hu1_φ : u₁ ∉ φ.freeVarFinset := fun h => by
      have hle : u₁ ≤ φ.freeVarFinset.sup _root_.id := Finset.le_sup (f := _root_.id) h; omega
    have hu2_1 : u₂ ∉ t₁.varFinset := fun h => by
      have hle : u₂ ≤ t₁.varFinset.sup _root_.id := Finset.le_sup (f := _root_.id) h; omega
    have hu2_2 : u₂ ∉ t₂.varFinset := fun h => by
      have hle : u₂ ≤ t₂.varFinset.sup _root_.id := Finset.le_sup (f := _root_.id) h; omega
    have hu2_φ : u₂ ∉ φ.freeVarFinset := fun h => by
      have hle : u₂ ≤ φ.freeVarFinset.sup _root_.id := Finset.le_sup (f := _root_.id) h; omega
    have hfv_sub : ∀ z t, z ∉ t.varFinset → z ∉ φ.freeVarFinset →
        z ∉ (elimF E (subst1 x t φ)).freeVarFinset := fun z t hzt hzφ hm => by
      obtain ⟨v, hv, hvz⟩ := Finset.mem_biUnion.mp
        (freeVarFinset_subst_subset _ _ (elimF_freeVarFinset E _ hm))
      by_cases hvx : v = x
      · subst hvx; simp only [↓reduceIte] at hvz; exact hzt hvz
      · simp only [hvx, ↓reduceIte, Term.varFinset, Finset.mem_singleton] at hvz
        exact hzφ (hvz ▸ hv)
    refine derives_elimF_eqF_elim E t₁ t₂ u₁ u₂ (by omega) hu1_1 hu1_2 hu2_1 hu2_2
      (fun ψ hψ => by rcases List.mem_singleton.mp hψ with rfl; exact hfv_sub u₁ t₁ hu1_1 hu1_φ)
      (fun ψ hψ => by rcases List.mem_singleton.mp hψ with rfl; exact hfv_sub u₁ t₂ hu1_2 hu1_φ)
      (fun ψ hψ => by rcases List.mem_singleton.mp hψ with rfl; exact hfv_sub u₂ t₁ hu2_1 hu2_φ)
      (fun ψ hψ => by rcases List.mem_singleton.mp hψ with rfl; exact hfv_sub u₂ t₂ hu2_2 hu2_φ) ?_
    set Γ : List (L_TAC0.Formula ℕ) := [termGraph E t₁ (varT u₁), termGraph E t₂ (varT u₂),
      eqF (varT u₁) (varT u₂), elimF E (subst1 x t₁ φ)]
    have h1 : Derives tac0Spec Γ [subst1 x (varT u₁) (elimF E φ)] :=
      weakL2_ce mem0_ce mem3_ce (elimF_subst_iff E φ x t₁ (varT u₁)).1
    have h2 : Derives tac0Spec Γ [subst1 x (varT u₂) (elimF E φ)] :=
      cut1_ce (subst1 x (varT u₁) (elimF E φ)) h1
        (weakL2_ce mem3_ce mem0_ce (Derives.eqSubst (T := tac0Spec) x (varT u₁) (varT u₂)
          (elimF E φ)))
    exact cut1_ce (subst1 x (varT u₂) (elimF E φ)) h2
      (weakL2_ce mem2_ce mem0_ce (elimF_subst_iff E φ x t₂ (varT u₂)).2)
  · -- `basicAx`
    intro φ hφ σ
    refine derives_elimF_subst_list E (embedF (ar := E.ar) φ).freeVarFinset.toList
      (Finset.nodup_toList _) (embedF φ) σ
      (fun v hv => Or.inl (Finset.mem_toList.mpr hv)) (fun τ _ => ?_)
    exact cast_head_ce (congrArg (elimF E) (embedF_subst φ τ))
      (cut1_ce (φ.subst τ) (Derives.basicAx (T := tac0Spec) φ hφ τ)
        (weakL1_ce mem0_ce (elimF_embed_iff E (φ.subst τ)).2))
  · -- `bitExt`
    intro σ
    refine derives_elimF_subst_list E
      (embedF (ar := E.ar) (bitExtAxiom false)).freeVarFinset.toList
      (Finset.nodup_toList _) (embedF (bitExtAxiom false)) σ
      (fun v hv => Or.inl (Finset.mem_toList.mpr hv)) (fun τ _ => ?_)
    exact cast_head_ce (congrArg (elimF E) (embedF_subst (bitExtAxiom false) τ))
      (cut1_ce ((bitExtAxiom false).subst τ) (Derives.bitExt (T := tac0Spec) τ)
        (weakL1_ce mem0_ce (elimF_embed_iff E ((bitExtAxiom false).subst τ)).2))
  · -- `extDefAx`
    intro i σ
    refine derives_elimF_subst_list E (extDefAxiom E i).freeVarFinset.toList
      (Finset.nodup_toList _) (extDefAxiom E i) σ
      (fun v hv => Or.inl (Finset.mem_toList.mpr hv)) (fun τ _ => ?_)
    let ts : Fin (E.ar i) → L_TAC0.Term ℕ := fun j => τ j.val
    let tExt : (extTacLang k E.ar).Term ℕ := Term.func (ExtTacFunc.ext i) (fun j => embedT (ts j))
    let w0 := max (E.ar i)
      ((Finset.univ.biUnion fun j : Fin (E.ar i) => (ts j).varFinset).sup _root_.id) + 1
    have hw0_ts : ∀ j : Fin (E.ar i), w0 ∉ (ts j).varFinset := fun j hm => by
      have hmem : w0 ∈ Finset.univ.biUnion fun l : Fin (E.ar i) => (ts l).varFinset :=
        Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hm⟩
      have hle : w0 ≤
          (Finset.univ.biUnion fun l : Fin (E.ar i) => (ts l).varFinset).sup _root_.id :=
        Finset.le_sup (f := _root_.id) hmem
      omega
    let baseF : L_TAC0.Formula ℕ := (E.defF i).subst fun v =>
      if h : v < E.ar i then ts ⟨v, h⟩ else if v = E.ar i then varT w0 else varT v
    have hrew_ax : (extDefAxiom E i).subst (embedT ∘ τ) = subst1 w0 tExt (embedF baseF) := by
      simp only [extDefAxiom_eq_subst, baseF, subst1, embedF_subst, formula_subst_subst]
      refine formula_subst_congr fun v hv => ?_
      rw [embedF_freeVarFinset] at hv
      have hle := E.fvF i v hv
      by_cases hlt : v < E.ar i
      · simp only [hlt.ne, ↓reduceIte, hlt, ↓reduceDIte, Term.subst, Function.comp_apply]
        have hnw : w0 ∉ (embedT (ar := E.ar) (ts ⟨v, hlt⟩)).varFinset := by
          rw [embedT_varFinset]; exact hw0_ts ⟨v, hlt⟩
        exact (subst_notMem_ce hnw).symm
      · have heq : v = E.ar i := by omega
        subst heq; simp only [↓reduceIte, lt_irrefl, ↓reduceDIte, Term.subst, Function.comp_apply,
          embedT_var, tExt]; rfl
    refine cast_head_ce (congrArg (elimF E) hrew_ax.symm) ?_
    let out0 := tExt.varFinset.sup _root_.id + 1
    let baseIdx := out0 + 1
    let u := max (max w0 (baseIdx + E.ar i)) (baseF.freeVarFinset.sup _root_.id) + 1
    have hu_tExt : u ∉ tExt.varFinset := fun hm => by
      have hle : u ≤ tExt.varFinset.sup _root_.id := Finset.le_sup (f := _root_.id) hm
      simp only [u, baseIdx, out0] at *; omega
    have hu_baseF : u ∉ baseF.freeVarFinset := fun hm => by
      have hle : u ≤ baseF.freeVarFinset.sup _root_.id := Finset.le_sup (f := _root_.id) hm; omega
    have hu_goal : u ∉ (elimF E (subst1 w0 tExt (embedF baseF))).freeVarFinset := fun hm => by
      obtain ⟨v, hv, hvu⟩ := Finset.mem_biUnion.mp
        (freeVarFinset_subst_subset _ _ (elimF_freeVarFinset E _ hm))
      rw [embedF_freeVarFinset] at hv
      by_cases hvw : v = w0
      · subst hvw; simp only [↓reduceIte] at hvu; exact hu_tExt hvu
      · simp only [hvw, ↓reduceIte, Term.varFinset, Finset.mem_singleton] at hvu
        exact hu_baseF (hvu ▸ hv)
    refine cut1_ce _ (termGraph_ex E tExt u hu_tExt) ?_
    refine exL_ce u u _ (fun _ h => absurd h List.not_mem_nil)
      (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; exact hu_goal)
      (not_mem_freeVarFinset_exVar u _) ?_
    refine cast_l0_ce (subst1_self_var u _).symm (andL_ce ?_)
    have hdef_u : Derives tac0Spec [termGraph E tExt (varT u)] [subst1 w0 (varT u) baseF] := by
      have hts_lt : ∀ j : Fin (E.ar i), ∀ v ∈ (ts j).varFinset, v < out0 := fun j v hv => by
        have hm : v ∈ tExt.varFinset := by
          simp only [tExt, Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and,
            embedT_varFinset]
          exact ⟨j, hv⟩
        have hle : v ≤ tExt.varFinset.sup _root_.id := Finset.le_sup (f := _root_.id) hm; omega
      refine cast_l0_ce (termGraph_func_eq E (ExtTacFunc.ext i) (fun j => embedT (ts j)) (varT u)
        (fun j hm => by
          have hm' :
              (Term.func (ExtTacFunc.ext i) fun j => embedT (ar := E.ar) (ts j)).varFinset.sup
                _root_.id + 2 + j.val = u := Finset.mem_singleton.mp hm
          simp only [u, baseIdx, out0, tExt] at hm'; have := j.isLt; omega)).symm ?_
      let gs : Fin (E.ar i) → ℕ × L_TAC0.Term ℕ × L_TAC0.Formula ℕ := fun j =>
        (baseIdx + j.val, boundTerm E (embedT (ts j)),
          termGraph E (embedT (ts j)) (varT (baseIdx + j.val)))
      have hdist_gs : Function.Injective (fun j => (gs j).1) := fun j₁ j₂ h => by
        simp only [gs] at h; exact Fin.ext (by omega)
      let us : Fin (E.ar i) → ℕ := fun j => u + 1 + j.val
      have hdist_us : Function.Injective us := fun j₁ j₂ h => by
        simp only [us] at h; exact Fin.ext (by omega)
      refine derives_foldBdEx_elim gs _ us hdist_gs hdist_us
        (fun j₁ j₂ hm => by
          have hmem := boundTerm_varFinset E (embedT (ts j₂)) hm
          rw [embedT_varFinset] at hmem
          have := hts_lt j₂ _ hmem; simp only [gs, baseIdx] at *; omega)
        (fun j₁ j₂ hne hm => by
          rcases Finset.mem_union.mp (termGraph_freeVarFinset E (embedT (ts j₂)) _ hm) with hv | ht
          · simp only [gs, Term.varFinset, Finset.mem_singleton] at hv
            exact hne (Fin.ext (by omega))
          · rw [embedT_varFinset] at ht
            have := hts_lt j₂ _ ht; simp only [gs, baseIdx] at *; omega)
        (fun j₁ j₂ h => by simp only [us, gs, u] at h; have := j₂.isLt; omega)
        (fun j₁ j₂ hm => by
          have hmem := boundTerm_varFinset E (embedT (ts j₂)) hm
          rw [embedT_varFinset] at hmem
          have := hts_lt j₂ _ hmem; simp only [us, u, baseIdx] at *; omega)
        (fun j₁ j₂ hm => by
          rcases Finset.mem_union.mp (termGraph_freeVarFinset E (embedT (ts j₂)) _ hm) with hv | ht
          · simp only [us, u, Term.varFinset, Finset.mem_singleton] at hv
            have := j₂.isLt; omega
          · rw [embedT_varFinset] at ht
            have := hts_lt j₂ _ ht; simp only [us, u, baseIdx] at *; omega)
        (fun j hm => by
          obtain ⟨v, hv, hvu⟩ := Finset.mem_biUnion.mp (freeVarFinset_subst_subset _ _ hm)
          have hle := E.fvF i v hv
          by_cases hlt : v < E.ar i
          · simp only [hlt, ↓reduceDIte, Term.varFinset, Finset.mem_singleton, us, u, baseIdx,
              out0, tExt] at hvu
            omega
          · have heq : v = E.ar i := by omega
            subst heq
            simp only [lt_irrefl, ↓reduceDIte, ↓reduceIte, Term.varFinset, Finset.mem_singleton,
              us, u] at hvu
            omega)
        (fun _ _ h => absurd h List.not_mem_nil)
        (fun j φ hφ hm => by
          rcases List.mem_singleton.mp hφ with rfl
          obtain ⟨v, hv, hvu⟩ := Finset.mem_biUnion.mp (freeVarFinset_subst_subset _ _ hm)
          by_cases hvw : v = w0
          · subst hvw
            simp only [↓reduceIte, Term.varFinset, Finset.mem_singleton, us] at hvu; omega
          · simp only [hvw, ↓reduceIte, Term.varFinset, Finset.mem_singleton, us] at hvu
            have hle : u + 1 + j.val ≤ baseF.freeVarFinset.sup _root_.id :=
              Finset.le_sup (f := _root_.id) (hvu ▸ hv)
            simp only [u] at *; omega) ?_
      set Γ : List (L_TAC0.Formula ℕ) := (List.ofFn fun j => leF (varT (us j)) (gs j).2.1) ++
        (List.ofFn fun j => subst1 (gs j).1 (varT (us j)) (gs j).2.2) ++
        [((E.defF i).subst fun v => if h : v < E.ar i then varT (baseIdx + v)
          else if v = E.ar i then varT u else varT v).subst
          (finSubst (fun j => (gs j).1) (fun j => varT (us j)))]
      let σ₁ : ℕ → L_TAC0.Term ℕ := fun v =>
        if h : v < E.ar i then varT (us ⟨v, h⟩) else if v = E.ar i then varT u else varT v
      let σ₂ : ℕ → L_TAC0.Term ℕ := fun v =>
        if h : v < E.ar i then ts ⟨v, h⟩ else if v = E.ar i then varT u else varT v
      have hA1 : Derives tac0Spec Γ [(E.defF i).subst σ₁] := by
        have hrew : ((E.defF i).subst fun v => if h : v < E.ar i then varT (baseIdx + v)
            else if v = E.ar i then varT u else varT v).subst
            (finSubst (fun j => (gs j).1) (fun j => varT (us j))) = (E.defF i).subst σ₁ := by
          rw [formula_subst_subst]
          refine formula_subst_congr fun v hv => ?_
          have hle := E.fvF i v hv
          by_cases hlt : v < E.ar i
          · simp only [hlt, ↓reduceDIte, Term.subst, σ₁]; exact finSubst_apply_eq hdist_gs ⟨v, hlt⟩
          · have heq : v = E.ar i := by omega
            subst heq; simp only [lt_irrefl, ↓reduceDIte, ↓reduceIte, Term.subst, σ₁]
            exact finSubst_apply_ne fun j h => by simp only [gs, u] at h; have := j.isLt; omega
        refine cast_head_ce hrew (of_mem_ce ?_ mem0_ce)
        simp [Γ]
      have hu_eq : ∀ j : Fin (E.ar i), Derives tac0Spec Γ [eqF (varT (us j)) (ts j)] := fun j => by
        have hgr : Derives tac0Spec Γ [termGraph E (embedT (ts j)) (varT (us j))] := by
          have hout := termGraph_subst1_out E (embedT (ts j)) (baseIdx + j.val) (varT (us j))
            (fun h => by
              rw [embedT_varFinset] at h; have := hts_lt j _ h; simp only [baseIdx] at *; omega)
          refine cast_head_ce hout (of_mem_ce ?_ mem0_ce)
          simp only [Γ, List.mem_append, List.mem_ofFn]; exact Or.inl (Or.inr ⟨j, rfl⟩)
        exact cut1_ce _ hgr (weakL1_ce mem0_ce (termGraph_embed_mp E (ts j) (varT (us j))))
      have hA2 : Derives tac0Spec Γ [(E.defF i).subst σ₂] :=
        derives_subst_congr_fin (T := tac0Spec) (E.defF i) σ₁ σ₂
          (fun v _ => by
            by_cases hlt : v < E.ar i
            · exact Or.inl hlt
            · exact Or.inr (by simp only [σ₁, σ₂, hlt, ↓reduceDIte]; rfl))
          (fun j => cast_head_ce (by simp only [σ₁, σ₂, j.isLt, ↓reduceDIte]; rfl) (hu_eq j)) hA1
      have htarget : (E.defF i).subst σ₂ = subst1 w0 (varT u) baseF := by
        simp only [baseF, subst1, formula_subst_subst]
        refine formula_subst_congr fun v hv => ?_
        have hle := E.fvF i v hv
        by_cases hlt : v < E.ar i
        · simp only [σ₂, hlt, ↓reduceDIte]
          exact (subst_notMem_ce (hw0_ts ⟨v, hlt⟩)).symm
        · have heq : v = E.ar i := by omega
          subst heq; simp [σ₂, Term.subst]
      exact cast_head_ce htarget hA2
    have hstep1 : Derives tac0Spec [subst1 w0 (varT u) baseF]
        [subst1 w0 (varT u) (elimF E (embedF baseF))] := by
      have h0 := cast_head_ce (congrArg (elimF E) (embedF_subst1 w0 (varT u) baseF))
        (elimF_embed_iff E (subst1 w0 (varT u) baseF)).2
      exact cut1_ce _ h0 (weakL1_ce mem0_ce (elimF_subst1_var E (embedF baseF) w0 u).1)
    exact cut1_ce (subst1 w0 (varT u) baseF) (weakL1_ce mem1_ce hdef_u)
      (cut1_ce (subst1 w0 (varT u) (elimF E (embedF baseF))) (weakL1_ce mem0_ce hstep1)
        (weakL2_ce mem3_ce mem0_ce (elimF_subst_iff E (embedF baseF) w0 tExt (varT u)).2))
  · -- `bitComp`
    intro y i s A h1 h2 h3 h4 _ ihA
    obtain ⟨ψ, hψ, hψ_fv, hA1, hA2⟩ := ihA
    exact derives_elimF_bitComp E y i s A h1 h2 h3 h4 ψ hψ hψ_fv hA1 hA2
  · -- `esbLIND`
    intro Γ Δ a t A _ hΓ hΔ _ ihA ihstep
    obtain ⟨ψ, hψ, hψ_fv, hA1, hA2⟩ := ihA
    have hstep_ψ : Derives tac0Spec (ψ :: Γ.map (elimF E))
        (subst1 a (addT (varT a) oneT) ψ :: Δ.map (elimF E)) := by
      have hsubA : Derives tac0Spec [elimF E (subst1 a (eAddT (eVarT a) eOneT) A)]
          [subst1 a (addT (varT a) oneT) ψ] := by
        have h1 : eAddT (ar := E.ar) (eVarT a) eOneT = embedT (addT (varT a) oneT) := by
          rw [embedT_func2_ce, embedT_func0_ce]; rfl
        exact cast_l0_ce (congrArg (fun u => elimF E (subst1 a u A)) h1.symm)
          (cut1_ce _ (elimF_subst1_embed E A a (addT (varT a) oneT)).1
            (weakL1_ce mem0_ce (subst1_d_ce a (addT (varT a) oneT) hA1)))
      exact cut_ce (elimF E A) (weakR1_ce mem0_ce (weakL1_ce mem0_ce hA2))
        (cut_ce (elimF E (subst1 a (eAddT (eVarT a) eOneT) A))
          (weakR_ins1_ce (weakL_sub_ce (fun _ hφ => by
            rcases List.mem_cons.mp hφ with rfl | hΓ
            · exact mem0_ce
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hΓ)) ihstep))
          (weakR1_ce mem0_ce (weakL1_ce mem0_ce hsubA)))
    let u := max (max a (t.varFinset.sup _root_.id))
      (max (A.freeVarFinset.sup _root_.id)
        (max ((Γ.foldr (fun (χ : (extTacLang k E.ar).Formula ℕ) acc => χ.freeVarFinset ∪ acc)
            ∅).sup _root_.id)
          ((Δ.foldr (fun (χ : (extTacLang k E.ar).Formula ℕ) acc => χ.freeVarFinset ∪ acc)
            ∅).sup _root_.id))) + 1
    have hu_t : u ∉ t.varFinset := fun h => by
      have hle : u ≤ t.varFinset.sup _root_.id := Finset.le_sup (f := _root_.id) h; omega
    have hu_A : u ∉ A.freeVarFinset := fun h => by
      have hle : u ≤ A.freeVarFinset.sup _root_.id := Finset.le_sup (f := _root_.id) h; omega
    have hu_Γ : FreshForList u (Γ.map (elimF E)) :=
      freshForList_map_elimF_of_sup_lt E u Γ (by omega)
    have hu_Δ : FreshForList u (Δ.map (elimF E)) :=
      freshForList_map_elimF_of_sup_lt E u Δ (by omega)
    have hlind : Derives tac0Spec (subst1 a zeroT ψ :: Γ.map (elimF E))
        (subst1 a (lenT (varT u)) ψ :: Δ.map (elimF E)) :=
      Derives.esbLIND (T := tac0Spec) a (varT u) ψ hψ
        (fun χ hχ hm => by
          obtain ⟨θ, hθ, rfl⟩ := List.mem_map.mp hχ
          exact hΓ θ hθ (elimF_freeVarFinset E θ hm))
        (fun χ hχ hm => by
          obtain ⟨θ, hθ, rfl⟩ := List.mem_map.mp hχ
          exact hΔ θ hθ (elimF_freeVarFinset E θ hm))
        hstep_ψ
    have hzero : Derives tac0Spec [elimF E (subst1 a eZeroT A)] [subst1 a zeroT ψ] := by
      have h0 : eZeroT (ar := E.ar) = embedT zeroT := (embedT_func0_ce .zero).symm
      exact cast_l0_ce (congrArg (fun u => elimF E (subst1 a u A)) h0.symm)
        (cut1_ce _ (elimF_subst1_embed E A a zeroT).1
          (weakL1_ce mem0_ce (subst1_d_ce a zeroT hA1)))
    have hfv_sub : ∀ s : (extTacLang k E.ar).Term ℕ, u ∉ s.varFinset →
        u ∉ (elimF E (subst1 a s A)).freeVarFinset := fun s hus hm => by
      obtain ⟨v, hv, hvu⟩ := Finset.mem_biUnion.mp
        (freeVarFinset_subst_subset _ _ (elimF_freeVarFinset E _ hm))
      by_cases hva : v = a
      · subst hva; simp only [↓reduceIte] at hvu; exact hus hvu
      · simp only [hva, ↓reduceIte, Term.varFinset, Finset.mem_singleton] at hvu
        exact hu_A (hvu ▸ hv)
    refine cut_ce _ (weakR1_ce mem0_ce (weakL0_ce (termGraph_ex E t u hu_t))) ?_
    refine exL_ce u u _
      (fun χ hχ => by
        rcases List.mem_cons.mp hχ with rfl | hΓ'
        · exact hfv_sub eZeroT (by simp [Term.varFinset])
        · exact hu_Γ χ hΓ')
      (fun χ hχ => by
        rcases List.mem_cons.mp hχ with rfl | hΔ'
        · exact hfv_sub (eLenT t) (fun hm => by
            simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and] at hm
            obtain ⟨j, hj⟩ := hm; fin_cases j; exact hu_t hj)
        · exact hu_Δ χ hΔ')
      (not_mem_freeVarFinset_exVar u _) ?_
    refine cast_l0_ce (subst1_self_var u _).symm (andL_ce ?_)
    have hconcl : Derives tac0Spec [termGraph E t (varT u), subst1 a (lenT (varT u)) ψ]
        [elimF E (subst1 a (eLenT t) A)] :=
      cut1_ce (termGraph E (eLenT t) (lenT (varT u)))
        (weakL1_ce mem0_ce (termGraph_len E t (varT u)))
        (cut1_ce (subst1 a (lenT (varT u)) (elimF E A))
          (weakL1_ce mem2_ce (subst1_d_ce a (lenT (varT u)) hA2))
          (weakL2_ce mem1_ce mem0_ce (elimF_subst_iff E A a (eLenT t) (lenT (varT u))).2))
    exact cut_ce (subst1 a zeroT ψ) (weakR1_ce mem0_ce (weakL1_ce mem2_ce hzero))
      (cut_ce (subst1 a (lenT (varT u)) ψ)
        (weakR_ins1_ce (weakL_sub_ce (fun _ hφ => by
          rcases List.mem_cons.mp hφ with rfl | hΓ
          · exact mem0_ce
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ hΓ)))) hlind))
        (weakR1_ce mem0_ce (weakL2_ce mem3_ce mem0_ce hconcl)))
  · -- `nPIND`
    intro Γ Δ n hn a b y z z' t B Bk hab hya hyt hyB hza hzb hz'a hz'b hz'z hbBk hzBk hzB
      _ _ hΓa hΔa hΓb hΔb _ _ ihB ihBk ih1 ih2
    obtain ⟨ψB, hψB, hψB_fv, hB1, hB2⟩ := ihB
    obtain ⟨ψBk, hψBk, hψBk_fv, hBk1, hBk2⟩ := ihBk
    let u := max (max (max a b) (max y (max z z')))
      (max (max (t.varFinset.sup _root_.id) (max (B.freeVarFinset.sup _root_.id)
        (Bk.freeVarFinset.sup _root_.id)))
        (max ((Γ.foldr (fun (χ : (extTacLang k E.ar).Formula ℕ) acc => χ.freeVarFinset ∪ acc)
            ∅).sup _root_.id)
          ((Δ.foldr (fun (χ : (extTacLang k E.ar).Formula ℕ) acc => χ.freeVarFinset ∪ acc)
            ∅).sup _root_.id))) + 1
    have hu_t : u ∉ t.varFinset := fun h => by
      have hle : u ≤ t.varFinset.sup _root_.id := Finset.le_sup (f := _root_.id) h; omega
    have hu_B : u ∉ B.freeVarFinset := fun h => by
      have hle : u ≤ B.freeVarFinset.sup _root_.id := Finset.le_sup (f := _root_.id) h; omega
    have hu_Γ : FreshForList u (Γ.map (elimF E)) :=
      freshForList_map_elimF_of_sup_lt E u Γ (by omega)
    have hu_Δ : FreshForList u (Δ.map (elimF E)) :=
      freshForList_map_elimF_of_sup_lt E u Δ (by omega)
    have hlt_emb : embedF (ar := E.ar) (ltF (varT b) (numeral n)) =
        eLtF (eVarT b) (embedT (numeral n)) := by
      change embedF (leF _ _) ⊓ (embedF (eqF _ _)).not = _
      rw [embedF_leF, embedF_eqF]; rfl
    have hlt_raw := elimF_embed_iff E (ltF (varT b) (numeral n))
    have hlt1 : Derives tac0Spec [elimF E (eLtF (eVarT b) (embedT (numeral n)))]
        [ltF (varT b) (numeral n)] := cast_l0_ce (congrArg (elimF E) hlt_emb) hlt_raw.1
    have hlt2 : Derives tac0Spec [ltF (varT b) (numeral n)]
        [elimF E (eLtF (eVarT b) (embedT (numeral n)))] :=
      cast_head_ce (congrArg (elimF E) hlt_emb) hlt_raw.2
    have hdiv_B : Derives tac0Spec [subst1 a (div2T (varT a)) ψB]
        [elimF E (subst1 a (eDiv2T (eVarT a)) B)] := by
      have hd : eDiv2T (ar := E.ar) (eVarT a) = embedT (div2T (varT a)) :=
        (embedT_func1_ce .div2 (varT a)).symm
      exact cast_head_ce (congrArg (fun u => elimF E (subst1 a u B)) hd.symm)
        (cut1_ce _ (subst1_d_ce a (div2T (varT a)) hB2)
          (weakL1_ce mem0_ce (elimF_subst1_embed E B a (div2T (varT a))).2))
    have hstep_r : Derives tac0Spec
        [elimF E (eBdExLt z (embedT (numeral n))
          (subst1 b (eVarT z) B ⊓ ePindStepA n Bk z' b z))]
        [bdExLt z (numeral n) (subst1 b (varT z) ψB ⊓ pindStepA n ψBk z' b z)] := by
      have hle_emb : embedF (ar := E.ar) (leF (varT z) (numeral n)) =
          eLeF (eVarT z) (embedT (numeral n)) := by rw [embedF_leF]; rfl
      have hne_emb : embedF (ar := E.ar) (neF (varT z) (numeral n)) =
          eNeF (eVarT z) (embedT (numeral n)) := by
        change (embedF (eqF _ _)).not = _; rw [embedF_eqF]; rfl
      have hle1 : Derives tac0Spec [elimF E (eLeF (eVarT z) (embedT (numeral n)))]
          [leF (varT z) (numeral n)] :=
        cast_l0_ce (congrArg (elimF E) hle_emb) (elimF_embed_iff E (leF (varT z) (numeral n))).1
      have hne1 : Derives tac0Spec [elimF E (eNeF (eVarT z) (embedT (numeral n)))]
          [neF (varT z) (numeral n)] :=
        cast_l0_ce (congrArg (elimF E) hne_emb) (elimF_embed_iff E (neF (varT z) (numeral n))).1
      have hps := (elimF_pindStepA_iff E n Bk ψBk z' b z hBk1 hBk2).1
      have hBz : Derives tac0Spec [elimF E (subst1 b (eVarT z) B)] [subst1 b (varT z) ψB] :=
        cut1_ce _ (elimF_subst1_var E B b z).1 (weakL1_ce mem0_ce (subst1_d_ce b (varT z) hB1))
      have hex := (elimF_exVar_iff E z (eLeF (eVarT z) (embedT (numeral n)) ⊓
        (eNeF (eVarT z) (embedT (numeral n)) ⊓
          (subst1 b (eVarT z) B ⊓ ePindStepA n Bk z' b z)))).1
      refine cut1_ce _ hex (weakL1_ce mem0_ce (exL_ce z z _ (fun _ h => absurd h List.not_mem_nil)
        (fun ψ hψ hm => by
          rcases List.mem_singleton.mp hψ with rfl; exact not_mem_freeVarFinset_exVar z _ hm)
        (not_mem_freeVarFinset_exVar z _) ?_))
      have hbody : subst1 z (varT z) (elimF E (eLeF (eVarT z) (embedT (numeral n)) ⊓
          (eNeF (eVarT z) (embedT (numeral n)) ⊓
            (subst1 b (eVarT z) B ⊓ ePindStepA n Bk z' b z)))) =
          elimF E (eLeF (eVarT z) (embedT (numeral n))) ⊓
          (elimF E (eNeF (eVarT z) (embedT (numeral n))) ⊓
            (elimF E (subst1 b (eVarT z) B) ⊓ elimF E (ePindStepA n Bk z' b z))) := by
        rw [subst1_self_var, elimF_and, elimF_and, elimF_and]
      refine cast_l0_ce hbody.symm (exR_ce z (varT z) _
        (cast_head_ce (subst1_self_var z _).symm ?_))
      refine andL_ce (permL_ce (List.Perm.swap _ _ _)
        (andL_ce (permL_ce (List.Perm.swap _ _ _) (andL_ce ?_))))
      exact andR_ce (weakL1_ce mem3_ce hle1) (andR_ce (weakL1_ce mem2_ce hne1)
        (andR_ce (weakL1_ce mem0_ce hBz) (weakL1_ce mem1_ce hps)))
    have hprem1 : Derives tac0Spec
        (ltF (varT b) (numeral n) :: subst1 a (div2T (varT a)) ψB :: Γ.map (elimF E))
        (bdExLt z (numeral n) (subst1 b (varT z) ψB ⊓ pindStepA n ψBk z' b z) ::
          Δ.map (elimF E)) :=
      cut_ce (elimF E (eLtF (eVarT b) (embedT (numeral n))))
        (weakR1_ce mem0_ce (weakL1_ce mem0_ce hlt2))
        (cut_ce (elimF E (subst1 a (eDiv2T (eVarT a)) B))
          (weakR1_ce mem0_ce (weakL1_ce mem2_ce hdiv_B))
          (cut_ce (elimF E (eBdExLt z (embedT (numeral n))
              (subst1 b (eVarT z) B ⊓ ePindStepA n Bk z' b z)))
            (weakR_ins1_ce (weakL_sub_ce (fun _ hφ => by
              rcases List.mem_cons.mp hφ with rfl | hφ1
              · exact mem1_ce
              · rcases List.mem_cons.mp hφ1 with rfl | hΓ
                · exact mem0_ce
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    (List.mem_cons_of_mem _ hΓ)))) ih1))
            (weakR1_ce mem0_ce (weakL1_ce mem0_ce hstep_r))))
    have hbk_r : Derives tac0Spec
        [elimF E (eBdExLt z' (embedT (numeral 2)) Bk)] [bdExLt z' (numeral 2) ψBk] := by
      have hle_emb : embedF (ar := E.ar) (leF (varT z') (numeral 2)) =
          eLeF (eVarT z') (embedT (numeral 2)) := by rw [embedF_leF]; rfl
      have hne_emb : embedF (ar := E.ar) (neF (varT z') (numeral 2)) =
          eNeF (eVarT z') (embedT (numeral 2)) := by
        change (embedF (eqF _ _)).not = _; rw [embedF_eqF]; rfl
      have hle1 : Derives tac0Spec [elimF E (eLeF (eVarT z') (embedT (numeral 2)))]
          [leF (varT z') (numeral 2)] :=
        cast_l0_ce (congrArg (elimF E) hle_emb) (elimF_embed_iff E (leF (varT z') (numeral 2))).1
      have hne1 : Derives tac0Spec [elimF E (eNeF (eVarT z') (embedT (numeral 2)))]
          [neF (varT z') (numeral 2)] :=
        cast_l0_ce (congrArg (elimF E) hne_emb) (elimF_embed_iff E (neF (varT z') (numeral 2))).1
      have hex := (elimF_exVar_iff E z' (eLeF (eVarT z') (embedT (numeral 2)) ⊓
        (eNeF (eVarT z') (embedT (numeral 2)) ⊓ Bk))).1
      refine cut1_ce _ hex (weakL1_ce mem0_ce (exL_ce z' z' _ (fun _ h => absurd h List.not_mem_nil)
        (fun ψ hψ hm => by
          rcases List.mem_singleton.mp hψ with rfl; exact not_mem_freeVarFinset_exVar z' _ hm)
        (not_mem_freeVarFinset_exVar z' _) ?_))
      have hbody : subst1 z' (varT z') (elimF E (eLeF (eVarT z') (embedT (numeral 2)) ⊓
          (eNeF (eVarT z') (embedT (numeral 2)) ⊓ Bk))) =
          elimF E (eLeF (eVarT z') (embedT (numeral 2))) ⊓
          (elimF E (eNeF (eVarT z') (embedT (numeral 2))) ⊓ elimF E Bk) := by
        rw [subst1_self_var, elimF_and, elimF_and]
      refine cast_l0_ce hbody.symm (exR_ce z' (varT z') _
        (cast_head_ce (subst1_self_var z' _).symm ?_))
      refine andL_ce (permL_ce (List.Perm.swap _ _ _) (andL_ce ?_))
      exact andR_ce (weakL1_ce mem2_ce hle1)
        (andR_ce (weakL1_ce mem0_ce hne1) (weakL1_ce mem1_ce hBk1))
    have hprem2 : Derives tac0Spec (Γ.map (elimF E))
        (bdExLt z' (numeral 2) ψBk :: Δ.map (elimF E)) :=
      cut_ce _ (weakR_ins1_ce ih2) (weakR1_ce mem0_ce (weakL1_ce mem0_ce hbk_r))
    have hpind_fam : Derives (tac0FamilySpec pm)
        (ltF (varT b) (numeral n) :: subst1 a zeroT ψB :: Γ.map (elimF E))
        (exVar y (subst1 a (varT u) (subst1 b (varT y) ψB)) :: Δ.map (elimF E)) :=
      Derives.nPIND (T := tac0FamilySpec pm) rfl n hn a b y z z' (varT u) ψB ψBk
        hab hya (by simp only [Term.varFinset, Finset.mem_singleton, u]; omega)
        (hyB.imp _root_.id (fun h hmem => h (hψB_fv hmem)))
        hza hzb hz'a hz'b hz'z
        (fun h => hbBk (hψBk_fv h)) (fun h => hzBk (hψBk_fv h)) (fun h => hzB (hψB_fv h))
        (tac0Family_esb_of_tac0 hψB) (tac0Family_esb_of_tac0 hψBk)
        (fun χ hχ hm => by
          obtain ⟨θ, hθ, rfl⟩ := List.mem_map.mp hχ; exact hΓa θ hθ (elimF_freeVarFinset E θ hm))
        (fun χ hχ hm => by
          obtain ⟨θ, hθ, rfl⟩ := List.mem_map.mp hχ; exact hΔa θ hθ (elimF_freeVarFinset E θ hm))
        (fun χ hχ hm => by
          obtain ⟨θ, hθ, rfl⟩ := List.mem_map.mp hχ; exact hΓb θ hθ (elimF_freeVarFinset E θ hm))
        (fun χ hχ hm => by
          obtain ⟨θ, hθ, rfl⟩ := List.mem_map.mp hχ; exact hΔb θ hθ (elimF_freeVarFinset E θ hm))
        (tac0Family_derives_of_tac0 hprem1) (tac0Family_derives_of_tac0 hprem2)
    have hpind : Derives tac0Spec
        (ltF (varT b) (numeral n) :: subst1 a zeroT ψB :: Γ.map (elimF E))
        (exVar y (subst1 a (varT u) (subst1 b (varT y) ψB)) :: Δ.map (elimF E)) :=
      (tac0Family_derives_iff pm).mp hpind_fam
    have hzeroB : Derives tac0Spec [elimF E (subst1 a eZeroT B)] [subst1 a zeroT ψB] := by
      have h0 : eZeroT (ar := E.ar) = embedT zeroT := (embedT_func0_ce .zero).symm
      exact cast_l0_ce (congrArg (fun u => elimF E (subst1 a u B)) h0.symm)
        (cut1_ce _ (elimF_subst1_embed E B a zeroT).1
          (weakL1_ce mem0_ce (subst1_d_ce a zeroT hB1)))
    have hu_ex : u ∉ (elimF E (exVar y (subst1 a t (subst1 b (eVarT y) B)))).freeVarFinset :=
        fun hm => by
      have hs := Finset.mem_erase.mp (freeVarFinset_exVar_subset y _ (elimF_freeVarFinset E _ hm))
      obtain ⟨v, hv, hvu⟩ := Finset.mem_biUnion.mp (freeVarFinset_subst_subset _ _ hs.2)
      by_cases hva : v = a
      · subst hva; simp only [↓reduceIte] at hvu; exact hu_t hvu
      · simp only [hva, ↓reduceIte, Term.varFinset, Finset.mem_singleton] at hvu
        subst hvu
        obtain ⟨w, hw, hwu⟩ := Finset.mem_biUnion.mp (freeVarFinset_subst_subset _ _ hv)
        by_cases hwb : w = b
        · subst hwb; simp only [↓reduceIte, Term.varFinset, Finset.mem_singleton] at hwu; omega
        · simp only [hwb, ↓reduceIte, Term.varFinset, Finset.mem_singleton] at hwu
          exact hu_B (hwu ▸ hw)
    have hu_lt : u ∉ (elimF E (eLtF (eVarT b) (embedT (numeral n)))).freeVarFinset := fun hm => by
      have h' := elimF_freeVarFinset E _ hm
      rw [← hlt_emb, embedF_freeVarFinset] at h'
      have hnum : ∀ m, (numeral (b := false) m).varFinset = ∅ := by
        intro m; induction m with
        | zero => simp [numeral_zero, zeroT_eq_func, Term.varFinset]
        | succ m ih =>
          cases m with
          | zero => simp [numeral_one, oneT_eq_func, Term.varFinset]
          | succ m =>
            ext v; simp only [numeral_add_two, addT_eq_func, oneT_eq_func, Term.varFinset,
              Finset.mem_biUnion,
              Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_exists]
            intro j; fin_cases j
            · change v ∉ (numeral (m + 1)).varFinset; rw [ih]; exact Finset.notMem_empty v
            · simp [Term.varFinset]
      simp only [ltF_eq_inf, neF_eq_not, fv_inf_ce2, fv_not_ce2, Finset.mem_union] at h'
      rcases h' with hle | heq
      · simp only [leF_eq_rel, Relations.formula, Relations.boundedFormula,
        BoundedFormula.freeVarFinset,
          Finset.mem_biUnion, Finset.mem_univ, true_and] at hle
        obtain ⟨l, hl⟩ := hle; fin_cases l
        · have h1 : u ∈ (varT (b := false) b).varFinset := relabel_varFinsetLeft_subset _ hl
          simp only [Term.varFinset, Finset.mem_singleton] at h1; omega
        · have h1 : u ∈ (numeral (b := false) n).varFinset := relabel_varFinsetLeft_subset _ hl
          rw [hnum] at h1; exact nomatch h1
      · simp only [eqF_eq_equal, Term.equal, Term.bdEqual, BoundedFormula.freeVarFinset,
          Finset.mem_union] at heq
        rcases heq with h1 | h2
        · have h1' : u ∈ (varT (b := false) b).varFinset := relabel_varFinsetLeft_subset _ h1
          simp only [Term.varFinset, Finset.mem_singleton] at h1'; omega
        · have h2' : u ∈ (numeral (b := false) n).varFinset := relabel_varFinsetLeft_subset _ h2
          rw [hnum] at h2'; exact nomatch h2'
    have hu_zB : u ∉ (elimF E (subst1 a eZeroT B)).freeVarFinset := fun hm => by
      obtain ⟨v, hv, hvu⟩ := Finset.mem_biUnion.mp
        (freeVarFinset_subst_subset _ _ (elimF_freeVarFinset E _ hm))
      by_cases hva : v = a
      · subst hva; simp [Term.varFinset] at hvu
      · simp only [hva, ↓reduceIte, Term.varFinset, Finset.mem_singleton] at hvu
        exact hu_B (hvu ▸ hv)
    refine cut_ce _ (weakR1_ce mem0_ce (weakL0_ce (termGraph_ex E t u hu_t))) ?_
    refine exL_ce u u _
      (fun χ hχ => by
        rcases List.mem_cons.mp hχ with rfl | hχ1
        · exact hu_lt
        · rcases List.mem_cons.mp hχ1 with rfl | hΓ'
          · exact hu_zB
          · exact hu_Γ χ hΓ')
      (fun χ hχ => by
        rcases List.mem_cons.mp hχ with rfl | hΔ'
        · exact hu_ex
        · exact hu_Δ χ hΔ')
      (not_mem_freeVarFinset_exVar u _) ?_
    refine cast_l0_ce (subst1_self_var u _).symm (andL_ce ?_)
    have hconcl : Derives tac0Spec
        [termGraph E t (varT u), exVar y (subst1 a (varT u) (subst1 b (varT y) ψB))]
        [elimF E (exVar y (subst1 a t (subst1 b (eVarT y) B)))] := by
      refine cut1_ce _ ?_ (weakL1_ce mem0_ce
        (elimF_exVar_iff E y (subst1 a t (subst1 b (eVarT y) B))).2)
      refine permL_ce (List.Perm.swap _ _ _) (exL_ce y y _
        (fun χ hχ hm => by
          rcases List.mem_singleton.mp hχ with rfl
          rcases Finset.mem_union.mp (termGraph_freeVarFinset E t (varT u) hm) with h1 | h2
          · simp only [Term.varFinset, Finset.mem_singleton] at h1; omega
          · exact hyt h2)
        (fun χ hχ hm => by
          rcases List.mem_singleton.mp hχ with rfl; exact not_mem_freeVarFinset_exVar y _ hm)
        (not_mem_freeVarFinset_exVar y _) ?_)
      refine cast_l0_ce (subst1_self_var y _).symm
        (exR_ce y (varT y) _ (cast_head_ce (subst1_self_var y _).symm ?_))
      have h1 : Derives tac0Spec [subst1 a (varT u) (subst1 b (varT y) ψB)]
          [subst1 a (varT u) (elimF E (subst1 b (eVarT y) B))] :=
        subst1_d_ce a (varT u) (cut1_ce _ (subst1_d_ce b (varT y) hB2)
          (weakL1_ce mem0_ce (elimF_subst1_var E B b y).2))
      exact cut1_ce _ (weakL1_ce mem0_ce h1)
        (weakL2_ce mem2_ce mem0_ce (elimF_subst_iff E (subst1 b (eVarT y) B) a t (varT u)).2)
    exact cut_ce (ltF (varT b) (numeral n)) (weakR1_ce mem0_ce (weakL1_ce mem2_ce hlt1))
      (cut_ce (subst1 a zeroT ψB) (weakR1_ce mem0_ce (weakL1_ce mem4_ce hzeroB))
        (cut_ce (exVar y (subst1 a (varT u) (subst1 b (varT y) ψB)))
          (weakR_ins1_ce (weakL_sub_ce (fun _ hφ => by
            rcases List.mem_cons.mp hφ with rfl | hφ1
            · exact mem1_ce
            · rcases List.mem_cons.mp hφ1 with rfl | hΓ
              · exact mem0_ce
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hΓ))))))
            hpind))
          (weakR1_ce mem0_ce (weakL2_ce mem4_ce mem0_ce hconcl))))
  · -- `ExtIsEsb.falsum`
    exact ⟨⊥, .falsum, by simp, cast_l0_ce (elimF_falsum E).symm (of_mem_ce mem0_ce mem0_ce),
      cast_head_ce (elimF_falsum E).symm (of_mem_ce mem0_ce mem0_ce)⟩
  · -- `ExtIsEsb.equal`
    intro t₁ t₂
    exact ⟨elimF E (eEqF t₁ t₂), elimF_eqF_isEsb E t₁ t₂, elimF_freeVarFinset E _,
      of_mem_ce mem0_ce mem0_ce, of_mem_ce mem0_ce mem0_ce⟩
  · -- `ExtIsEsb.le`
    intro t₁ t₂
    exact ⟨elimF E (eLeF t₁ t₂), elimF_leF_isEsb E t₁ t₂, elimF_freeVarFinset E _,
      of_mem_ce mem0_ce mem0_ce, of_mem_ce mem0_ce mem0_ce⟩
  · -- `ExtIsEsb.imp`
    intro φ₁ φ₂ _ _ ih1 ih2
    obtain ⟨ψ₁, hψ1, hfv1, h1a, h1b⟩ := ih1
    obtain ⟨ψ₂, hψ2, hfv2, h2a, h2b⟩ := ih2
    refine ⟨ψ₁.imp ψ₂, .imp hψ1 hψ2, Finset.union_subset_union hfv1 hfv2, ?_, ?_⟩
    · refine cast_l0_ce (elimF_imp E φ₁ φ₂).symm (impR_ce _ _ (permL_ce (List.Perm.swap _ _ _) ?_))
      exact impL_ce _ _ (weakR1_ce mem0_ce h1b) (weakL1_ce mem0_ce h2a)
    · refine cast_head_ce (elimF_imp E φ₁ φ₂).symm
        (impR_ce _ _ (permL_ce (List.Perm.swap _ _ _) ?_))
      exact impL_ce _ _ (weakR1_ce mem0_ce h1a) (weakL1_ce mem0_ce h2b)
  · -- `ExtIsEsb.sbdEx`
    intro x t φ hxt _ ihφ
    obtain ⟨ψ, hψ, hψ_fv, hφ1, hφ2⟩ := ihφ
    let w := max x (max (t.varFinset.sup _root_.id) (φ.freeVarFinset.sup _root_.id)) + 1
    have hw_t : w ∉ t.varFinset := fun h => by
      have hle : w ≤ t.varFinset.sup _root_.id := Finset.le_sup (f := _root_.id) h; omega
    have hw_φ : w ∉ φ.freeVarFinset := fun h => by
      have hle : w ≤ φ.freeVarFinset.sup _root_.id := Finset.le_sup (f := _root_.id) h; omega
    have hwx : w ≠ x := by omega
    let res : L_TAC0.Formula ℕ :=
      bdEx w (boundTerm E t) (termGraph E t (varT w) ⊓ sbdEx x (varT w) ψ)
    have hres_esb : IsEsb tac0Spec res :=
      .exUniqueEx (fun h => hw_t (boundTerm_varFinset E t h)) (termGraph_isEsb E t (varT w))
        (.sbdEx (by simp [Term.varFinset, hwx.symm]) hψ) (termGraph_exUnique E t w hw_t)
    have hres_fv : res.freeVarFinset ⊆ (eSbdEx x t φ).freeVarFinset := by
      have hmem_sbd : ∀ z, z ∈ t.varFinset ∨ (z ≠ x ∧ z ∈ φ.freeVarFinset) →
          z ∈ (eSbdEx x t φ).freeVarFinset := fun z hz => by
        have hzx : z ≠ x := hz.elim (fun hzt h => hxt (h ▸ hzt)) And.left
        have h1 : z ∈ (eLeF (eVarT x) (eLenT t) ⊓ φ).freeVarFinset := by
          rw [fv_inf_ce2, Finset.mem_union]
          rcases hz with hzt | ⟨_, hzφ⟩
          · left; simp only [Relations.formula, Relations.boundedFormula,
              BoundedFormula.freeVarFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
            refine ⟨1, mem_relabel_inl_varFinsetLeft (eLenT t) ?_⟩
            simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
            exact ⟨0, hzt⟩
          · exact Or.inr hzφ
        simpa [exVar_eq_ex, BoundedFormula.ex, BoundedFormula.not,
          BoundedFormula.freeVarFinset] using mem_freeVarFinset_bindVar_of_ne hzx h1
      intro v hv
      have hsw := Finset.mem_erase.mp (freeVarFinset_exVar_subset w _ hv)
      have hsw2 := hsw.2
      simp only [fv_inf_ce2, Finset.mem_union] at hsw2
      rcases hsw2 with hle | (hg | hsbd)
      · rcases mem_fv_leF_var_ce hle with rfl | ht
        · exact absurd rfl hsw.1
        · exact hmem_sbd v (Or.inl (boundTerm_varFinset E t ht))
      · rcases Finset.mem_union.mp (termGraph_freeVarFinset E t (varT w) hg) with hw | ht
        · simp only [Term.varFinset, Finset.mem_singleton] at hw; exact absurd hw hsw.1
        · exact hmem_sbd v (Or.inl ht)
      · have hsx := Finset.mem_erase.mp (freeVarFinset_exVar_subset x _ hsbd)
        have hsx2 := hsx.2
        simp only [fv_inf_ce2, Finset.mem_union] at hsx2
        rcases hsx2 with hle | hψm
        · rcases mem_fv_leF_var_ce hle with rfl | h'
          · exact absurd rfl hsx.1
          · simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and] at h'
            obtain ⟨j, hj⟩ := h'; fin_cases j
            have hj' : v ∈ (varT (b := false) w).varFinset := hj
            simp only [Term.varFinset, Finset.mem_singleton] at hj'; exact absurd hj' hsw.1
        · exact hmem_sbd v (Or.inr ⟨hsx.1, hψ_fv hψm⟩)
    refine ⟨res, hres_esb, hres_fv, ?_, ?_⟩
    · refine cut1_ce _ (weakL0_ce (termGraph_ex E t w hw_t)) ?_
      refine exL_ce w w _
        (fun χ hχ hm => by
          rcases List.mem_singleton.mp hχ with rfl
          have hs := Finset.mem_erase.mp
            (freeVarFinset_exVar_subset x _ (elimF_freeVarFinset E _ hm))
          have hs2 := hs.2
          simp only [fv_inf_ce2, Finset.mem_union] at hs2
          rcases hs2 with hle | hφm
          · exact (mem_fv_eLeF_len_ce hle).elim (fun _ => by omega) hw_t
          · exact hw_φ hφm)
        (fun χ hχ hm => by
          rcases List.mem_singleton.mp hχ with rfl; exact not_mem_freeVarFinset_exVar w _ hm)
        (not_mem_freeVarFinset_exVar w _) ?_
      refine cast_l0_ce (subst1_self_var w _).symm (andL_ce ?_)
      refine cut1_ce (exVar x (elimF E (eLeF (eVarT x) (eLenT t) ⊓ φ)))
        (weakL1_ce mem2_ce (elimF_exVar_iff E x _).1) ?_
      refine exL_ce x x _
        (fun χ hχ hm => by
          rcases List.mem_cons.mp hχ with rfl | hχ1
          · rcases mem_fv_leF_var_ce hm with hxw | ht
            · omega
            · exact hxt (boundTerm_varFinset E t ht)
          · rcases List.mem_cons.mp hχ1 with rfl | hχ2
            · rcases Finset.mem_union.mp (termGraph_freeVarFinset E t (varT w) hm) with h1 | h2
              · simp only [Term.varFinset, Finset.mem_singleton] at h1; omega
              · exact hxt h2
            · rcases List.mem_singleton.mp hχ2 with rfl
              exact not_mem_freeVarFinset_exVar x _ (elimF_freeVarFinset E _ hm))
        (fun χ hχ hm => by
          rcases List.mem_singleton.mp hχ with rfl
          exact not_mem_freeVarFinset_exVar x _ (hres_fv hm))
        (not_mem_freeVarFinset_exVar x _) ?_
      refine cast_l0_ce ((subst1_self_var x _).trans (elimF_and E _ _)).symm (andL_ce ?_)
      refine exR_ce w (varT w) _ (cast_head_ce (subst1_self_var w _).symm ?_)
      refine andR_ce (of_mem_ce mem2_ce mem0_ce) (andR_ce (of_mem_ce mem3_ce mem0_ce) ?_)
      refine exR_ce x (varT x) _ (cast_head_ce (subst1_self_var x _).symm ?_)
      have hle_xw : Derives tac0Spec [elimF E (eLeF (eVarT x) (eLenT t)), elimF E φ,
          leF (varT w) (boundTerm E t), termGraph E t (varT w), elimF E (eSbdEx x t φ)]
          [leF (varT x) (lenT (varT w))] :=
        cut1_ce (termGraph E (eLenT t) (lenT (varT w)))
          (weakL1_ce mem3_ce (termGraph_len E t (varT w)))
          (weakL2_ce mem0_ce mem1_ce
            (elimF_eLeF_var_iff_of_graph E x (eLenT t) (lenT (varT w))).1)
      exact andR_ce hle_xw (weakL1_ce mem1_ce hφ1)
    · refine cut1_ce _ ?_ (weakL1_ce mem0_ce (elimF_exVar_iff E x _).2)
      refine exL_ce w w _ (fun _ h => absurd h List.not_mem_nil)
        (fun χ hχ hm => by
          rcases List.mem_singleton.mp hχ with rfl
          have hs := Finset.mem_erase.mp (freeVarFinset_exVar_subset x _ hm)
          have h' := elimF_freeVarFinset E _ hs.2
          simp only [fv_inf_ce2, Finset.mem_union] at h'
          rcases h' with hle | hφm
          · exact (mem_fv_eLeF_len_ce hle).elim (fun _ => by omega) hw_t
          · exact hw_φ hφm)
        (not_mem_freeVarFinset_exVar w _) ?_
      refine cast_l0_ce (subst1_self_var w _).symm (andL_ce (permL_ce (List.Perm.swap _ _ _)
        (andL_ce (permL_ce (List.Perm.swap _ _ _) ?_))))
      refine exL_ce x x _
        (fun χ hχ hm => by
          rcases List.mem_cons.mp hχ with rfl | hχ1
          · rcases Finset.mem_union.mp (termGraph_freeVarFinset E t (varT w) hm) with h1 | h2
            · simp only [Term.varFinset, Finset.mem_singleton] at h1; omega
            · exact hxt h2
          · rcases List.mem_singleton.mp hχ1 with rfl
            rcases mem_fv_leF_var_ce hm with hxw | ht
            · omega
            · exact hxt (boundTerm_varFinset E t ht))
        (fun χ hχ hm => by
          rcases List.mem_singleton.mp hχ with rfl; exact not_mem_freeVarFinset_exVar x _ hm)
        (not_mem_freeVarFinset_exVar x _) ?_
      refine cast_l0_ce (subst1_self_var x _).symm (andL_ce ?_)
      refine exR_ce x (varT x) _
        (cast_head_ce ((subst1_self_var x _).trans (elimF_and E _ _)).symm ?_)
      have hle_e : Derives tac0Spec [leF (varT x) (lenT (varT w)), ψ,
          termGraph E t (varT w), leF (varT w) (boundTerm E t)]
          [elimF E (eLeF (eVarT x) (eLenT t))] :=
        cut1_ce (termGraph E (eLenT t) (lenT (varT w)))
          (weakL1_ce mem2_ce (termGraph_len E t (varT w)))
          (weakL2_ce mem0_ce mem1_ce
            (elimF_eLeF_var_iff_of_graph E x (eLenT t) (lenT (varT w))).2)
      exact andR_ce hle_e (weakL1_ce mem1_ce hφ2)
  · -- `ExtIsEsb.sbdAll`
    intro x t φ hxt _ ihφ
    obtain ⟨ψ, hψ, hψ_fv, hφ1, hφ2⟩ := ihφ
    let w := max x (max (t.varFinset.sup _root_.id) (φ.freeVarFinset.sup _root_.id)) + 1
    have hw_t : w ∉ t.varFinset := fun h => by
      have hle : w ≤ t.varFinset.sup _root_.id := Finset.le_sup (f := _root_.id) h; omega
    have hw_φ : w ∉ φ.freeVarFinset := fun h => by
      have hle : w ≤ φ.freeVarFinset.sup _root_.id := Finset.le_sup (f := _root_.id) h; omega
    have hwx : w ≠ x := by omega
    let res : L_TAC0.Formula ℕ :=
      bdAll w (boundTerm E t) ((termGraph E t (varT w)).imp (sbdAll x (varT w) ψ))
    have hres_esb : IsEsb tac0Spec res :=
      .exUniqueAll (fun h => hw_t (boundTerm_varFinset E t h)) (termGraph_isEsb E t (varT w))
        (.sbdAll (by simp [Term.varFinset, hwx.symm]) hψ) (termGraph_exUnique E t w hw_t)
    have hres_fv : res.freeVarFinset ⊆ (eSbdAll x t φ).freeVarFinset := by
      have hmem_sbd : ∀ z, z ∈ t.varFinset ∨ (z ≠ x ∧ z ∈ φ.freeVarFinset) →
          z ∈ (eSbdAll x t φ).freeVarFinset := fun z hz => by
        have hzx : z ≠ x := hz.elim (fun hzt h => hxt (h ▸ hzt)) And.left
        have h1 : z ∈ ((eLeF (eVarT x) (eLenT t)).imp φ).freeVarFinset := by
          simp only [BoundedFormula.freeVarFinset, Finset.mem_union]
          rcases hz with hzt | ⟨_, hzφ⟩
          · left; simp only [Relations.formula, Relations.boundedFormula,
              BoundedFormula.freeVarFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
            refine ⟨1, mem_relabel_inl_varFinsetLeft (eLenT t) ?_⟩
            simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
            exact ⟨0, hzt⟩
          · exact Or.inr hzφ
        simpa [allVar_eq_all, BoundedFormula.freeVarFinset] using
          mem_freeVarFinset_bindVar_of_ne hzx h1
      intro v hv
      have hsw := Finset.mem_erase.mp (freeVarFinset_allVar_subset w _ hv)
      simp only [BoundedFormula.freeVarFinset, Finset.mem_union] at hsw
      rcases hsw.2 with hle | (hg | hsbd)
      · rcases mem_fv_leF_var_ce hle with rfl | ht
        · exact absurd rfl hsw.1
        · exact hmem_sbd v (Or.inl (boundTerm_varFinset E t ht))
      · rcases Finset.mem_union.mp (termGraph_freeVarFinset E t (varT w) hg) with hw | ht
        · simp only [Term.varFinset, Finset.mem_singleton] at hw; exact absurd hw hsw.1
        · exact hmem_sbd v (Or.inl ht)
      · have hsx := Finset.mem_erase.mp (freeVarFinset_allVar_subset x _ hsbd)
        simp only [BoundedFormula.freeVarFinset, Finset.mem_union] at hsx
        rcases hsx.2 with hle | hψm
        · rcases mem_fv_leF_var_ce hle with rfl | h'
          · exact absurd rfl hsx.1
          · simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and] at h'
            obtain ⟨j, hj⟩ := h'; fin_cases j
            have hj' : v ∈ (varT (b := false) w).varFinset := hj
            simp only [Term.varFinset, Finset.mem_singleton] at hj'; exact absurd hj' hsw.1
        · exact hmem_sbd v (Or.inr ⟨hsx.1, hψ_fv hψm⟩)
    refine ⟨res, hres_esb, hres_fv, ?_, ?_⟩
    · refine allR_ce w w _
        (fun χ hχ hm => by
          rcases List.mem_singleton.mp hχ with rfl
          have hs := Finset.mem_erase.mp
            (freeVarFinset_allVar_subset x _ (elimF_freeVarFinset E _ hm))
          simp only [BoundedFormula.freeVarFinset, Finset.mem_union] at hs
          rcases hs.2 with hle | hφm
          · exact (mem_fv_eLeF_len_ce hle).elim (fun _ => by omega) hw_t
          · exact hw_φ hφm)
        (fun _ h => absurd h List.not_mem_nil) (not_mem_freeVarFinset_allVar w _) ?_
      refine cast_head_ce (subst1_self_var w _).symm (impR_ce _ _ (impR_ce _ _ ?_))
      refine allR_ce x x _
        (fun χ hχ hm => by
          rcases List.mem_cons.mp hχ with rfl | hχ1
          · rcases Finset.mem_union.mp (termGraph_freeVarFinset E t (varT w) hm) with h1 | h2
            · simp only [Term.varFinset, Finset.mem_singleton] at h1; omega
            · exact hxt h2
          · rcases List.mem_cons.mp hχ1 with rfl | hχ2
            · rcases mem_fv_leF_var_ce hm with hxw | ht
              · omega
              · exact hxt (boundTerm_varFinset E t ht)
            · rcases List.mem_singleton.mp hχ2 with rfl
              exact not_mem_freeVarFinset_allVar x _ (elimF_freeVarFinset E _ hm))
        (fun _ h => absurd h List.not_mem_nil) (not_mem_freeVarFinset_allVar x _) ?_
      refine cast_head_ce (subst1_self_var x _).symm (impR_ce _ _ ?_)
      set Γ : List (L_TAC0.Formula ℕ) := [leF (varT x) (lenT (varT w)), termGraph E t (varT w),
        leF (varT w) (boundTerm E t), elimF E (eSbdAll x t φ)]
      have hle_e : Derives tac0Spec Γ [elimF E (eLeF (eVarT x) (eLenT t))] :=
        cut1_ce (termGraph E (eLenT t) (lenT (varT w)))
          (weakL1_ce mem1_ce (termGraph_len E t (varT w)))
          (weakL2_ce mem0_ce mem1_ce
            (elimF_eLeF_var_iff_of_graph E x (eLenT t) (lenT (varT w))).2)
      have hinst : Derives tac0Spec Γ [(elimF E (eLeF (eVarT x) (eLenT t))).imp (elimF E φ)] := by
        refine cut1_ce (allVar x (elimF E ((eLeF (eVarT x) (eLenT t)).imp φ)))
          (weakL1_ce mem3_ce (elimF_allVar_iff E x _).1) (allL_ce x (varT x) _ ?_)
        exact cast_l0_ce ((subst1_self_var x _).trans (elimF_imp E _ _)).symm
          (of_mem_ce mem0_ce mem0_ce)
      exact cut1_ce (elimF E φ) (Derives.mp hinst hle_e) (weakL1_ce mem0_ce hφ1)
    · refine cut1_ce _ ?_ (weakL1_ce mem0_ce (elimF_allVar_iff E x _).2)
      refine allR_ce x x _
        (fun χ hχ hm => by
          rcases List.mem_singleton.mp hχ with rfl
          exact not_mem_freeVarFinset_allVar x _ (hres_fv hm))
        (fun _ h => absurd h List.not_mem_nil) (not_mem_freeVarFinset_allVar x _) ?_
      refine cast_head_ce ((subst1_self_var x _).trans (elimF_imp E _ _)).symm (impR_ce _ _ ?_)
      refine cut1_ce _ (weakL0_ce (termGraph_ex E t w hw_t)) ?_
      refine exL_ce w w _
        (fun χ hχ hm => by
          rcases List.mem_cons.mp hχ with rfl | hχ1
          · rcases mem_fv_eLeF_len_ce (elimF_freeVarFinset E _ hm) with hwx' | ht
            · omega
            · exact hw_t ht
          · rcases List.mem_singleton.mp hχ1 with rfl
            exact not_mem_freeVarFinset_allVar w _ hm)
        (fun χ hχ hm => by
          rcases List.mem_singleton.mp hχ with rfl; exact hw_φ (elimF_freeVarFinset E _ hm))
        (not_mem_freeVarFinset_exVar w _) ?_
      refine cast_l0_ce (subst1_self_var w _).symm (andL_ce ?_)
      set Γ : List (L_TAC0.Formula ℕ) := [leF (varT w) (boundTerm E t), termGraph E t (varT w),
        elimF E (eLeF (eVarT x) (eLenT t)), res]
      have hle_xw : Derives tac0Spec Γ [leF (varT x) (lenT (varT w))] :=
        cut1_ce (termGraph E (eLenT t) (lenT (varT w)))
          (weakL1_ce mem1_ce (termGraph_len E t (varT w)))
          (weakL2_ce mem0_ce mem3_ce
            (elimF_eLeF_var_iff_of_graph E x (eLenT t) (lenT (varT w))).1)
      have hsbd_w : Derives tac0Spec Γ [sbdAll x (varT w) ψ] := by
        have h1 : Derives tac0Spec Γ [(leF (varT w) (boundTerm E t)).imp
            ((termGraph E t (varT w)).imp (sbdAll x (varT w) ψ))] :=
          cut1_ce res (of_mem_ce mem3_ce mem0_ce) (allL_ce w (varT w) _
            (cast_l0_ce (subst1_self_var w _).symm (of_mem_ce mem0_ce mem0_ce)))
        exact Derives.mp (Derives.mp h1 (of_mem_ce mem0_ce mem0_ce)) (of_mem_ce mem1_ce mem0_ce)
      have hψ_x : Derives tac0Spec Γ [ψ] := by
        have h1 : Derives tac0Spec Γ [(leF (varT x) (lenT (varT w))).imp ψ] :=
          cut1_ce (sbdAll x (varT w) ψ) hsbd_w (allL_ce x (varT x) _
            (cast_l0_ce (subst1_self_var x _).symm (of_mem_ce mem0_ce mem0_ce)))
        exact Derives.mp h1 hle_xw
      exact cut1_ce ψ hψ_x (weakL1_ce mem0_ce hφ2)
  · -- `ExtIsEsb.exUniqueEx`
    intro x s A B hxs _ _ _ ihA ihB ihU
    obtain ⟨ψA, hψA, hψA_fv, hA1, hA2⟩ := ihA
    obtain ⟨ψB, hψB, hψB_fv, hB1, hB2⟩ := ihB
    let A' : L_TAC0.Formula ℕ := elimF E (eLeF (eVarT x) s) ⊓ ψA
    have hA'_esb : IsEsb tac0Spec A' := (elimF_leF_isEsb E (eVarT x) s).and hψA
    have hA'_uniq : Derives tac0Spec [] [bdExUnique x (boundTerm E s) A'] :=
      derives_bdExUnique_of_elimF E x s A ψA hxs hA1 hA2 ihU
    let res : L_TAC0.Formula ℕ := bdEx x (boundTerm E s) (A' ⊓ ψB)
    have hres_esb : IsEsb tac0Spec res :=
      .exUniqueEx (fun h => hxs (boundTerm_varFinset E s h)) hA'_esb hψB hA'_uniq
    have hres_fv : res.freeVarFinset ⊆ (eBdEx x s (A ⊓ B)).freeVarFinset := by
      intro v hv
      have hsx := Finset.mem_erase.mp (freeVarFinset_exVar_subset x _ hv)
      have hsx2 := hsx.2
      simp only [A', fv_inf_ce2, Finset.mem_union] at hsx2
      have h1 : v ∈ (eLeF (eVarT x) s ⊓ (A ⊓ B)).freeVarFinset := by
        simp only [fv_inf_ce2, Finset.mem_union]
        rcases hsx2 with hle | ((hle' | hA) | hB)
        · simp only [leF_eq_rel, Relations.formula, Relations.boundedFormula,
          BoundedFormula.freeVarFinset,
            Finset.mem_biUnion, Finset.mem_univ, true_and] at hle
          obtain ⟨l, hl⟩ := hle; fin_cases l
          · have h' : v ∈ (varT (b := false) x).varFinset := relabel_varFinsetLeft_subset _ hl
            simp only [Term.varFinset, Finset.mem_singleton] at h'; exact absurd h' hsx.1
          · left; simp only [Relations.formula, Relations.boundedFormula,
              BoundedFormula.freeVarFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
            exact ⟨1, mem_relabel_inl_varFinsetLeft s
              (boundTerm_varFinset E s (relabel_varFinsetLeft_subset _ hl))⟩
        · exact Or.inl (elimF_freeVarFinset E _ hle')
        · exact Or.inr (Or.inl (hψA_fv hA))
        · exact Or.inr (Or.inr (hψB_fv hB))
      simpa [exVar_eq_ex, BoundedFormula.ex, BoundedFormula.not,
        BoundedFormula.freeVarFinset] using mem_freeVarFinset_bindVar_of_ne hsx.1 h1
    refine ⟨res, hres_esb, hres_fv, ?_, ?_⟩
    · refine cut1_ce (exVar x (elimF E (eLeF (eVarT x) s ⊓ (A ⊓ B))))
        (elimF_exVar_iff E x _).1 (weakL1_ce mem0_ce ?_)
      refine exL_ce x x _ (fun _ h => absurd h List.not_mem_nil)
        (fun χ hχ hm => by
          rcases List.mem_singleton.mp hχ with rfl; exact not_mem_freeVarFinset_exVar x _ hm)
        (not_mem_freeVarFinset_exVar x _) ?_
      have hbody : subst1 x (varT x) (elimF E (eLeF (eVarT x) s ⊓ (A ⊓ B))) =
          elimF E (eLeF (eVarT x) s) ⊓ (elimF E A ⊓ elimF E B) := by
        rw [subst1_self_var, elimF_and, elimF_and]
      refine cast_l0_ce hbody.symm (andL_ce (permL_ce (List.Perm.swap _ _ _) (andL_ce ?_)))
      refine exR_ce x (varT x) _ (cast_head_ce (subst1_self_var x _).symm ?_)
      exact andR_ce (weakL1_ce mem2_ce (elimF_leF_implies_bound E x s))
        (andR_ce (andR_ce (of_mem_ce mem2_ce mem0_ce) (weakL1_ce mem0_ce hA1))
          (weakL1_ce mem1_ce hB1))
    · refine cut1_ce _ ?_ (weakL1_ce mem0_ce (elimF_exVar_iff E x _).2)
      refine exL_ce x x _ (fun _ h => absurd h List.not_mem_nil)
        (fun χ hχ hm => by
          rcases List.mem_singleton.mp hχ with rfl; exact not_mem_freeVarFinset_exVar x _ hm)
        (not_mem_freeVarFinset_exVar x _) ?_
      refine cast_l0_ce (subst1_self_var x _).symm
        (andL_ce (permL_ce (List.Perm.swap _ _ _) (andL_ce (andL_ce ?_))))
      have hbody : subst1 x (varT x) (elimF E (eLeF (eVarT x) s ⊓ (A ⊓ B))) =
          elimF E (eLeF (eVarT x) s) ⊓ (elimF E A ⊓ elimF E B) := by
        rw [subst1_self_var, elimF_and, elimF_and]
      refine exR_ce x (varT x) _ (cast_head_ce hbody.symm ?_)
      exact andR_ce (of_mem_ce mem0_ce mem0_ce)
        (andR_ce (weakL1_ce mem1_ce hA2) (weakL1_ce mem2_ce hB2))
  · -- `ExtIsEsb.exUniqueAll`
    intro x s A B hxs _ _ _ ihA ihB ihU
    obtain ⟨ψA, hψA, hψA_fv, hA1, hA2⟩ := ihA
    obtain ⟨ψB, hψB, hψB_fv, hB1, hB2⟩ := ihB
    let A' : L_TAC0.Formula ℕ := elimF E (eLeF (eVarT x) s) ⊓ ψA
    have hA'_esb : IsEsb tac0Spec A' := (elimF_leF_isEsb E (eVarT x) s).and hψA
    have hA'_uniq : Derives tac0Spec [] [bdExUnique x (boundTerm E s) A'] :=
      derives_bdExUnique_of_elimF E x s A ψA hxs hA1 hA2 ihU
    let res : L_TAC0.Formula ℕ := bdAll x (boundTerm E s) (A'.imp ψB)
    have hres_esb : IsEsb tac0Spec res :=
      .exUniqueAll (fun h => hxs (boundTerm_varFinset E s h)) hA'_esb hψB hA'_uniq
    have hres_fv : res.freeVarFinset ⊆ (eBdAll x s (A.imp B)).freeVarFinset := by
      intro v hv
      have hsx := Finset.mem_erase.mp (freeVarFinset_allVar_subset x _ hv)
      have hsx2 := hsx.2
      simp only [A', BoundedFormula.freeVarFinset, fv_inf_ce2, Finset.mem_union] at hsx2
      have h1 : v ∈ ((eLeF (eVarT x) s).imp (A.imp B)).freeVarFinset := by
        simp only [BoundedFormula.freeVarFinset, Finset.mem_union]
        rcases hsx2 with hle | ((hle' | hA) | hB)
        · simp only [leF_eq_rel, Relations.formula, Relations.boundedFormula,
          BoundedFormula.freeVarFinset,
            Finset.mem_biUnion, Finset.mem_univ, true_and] at hle
          obtain ⟨l, hl⟩ := hle; fin_cases l
          · have h' : v ∈ (varT (b := false) x).varFinset := relabel_varFinsetLeft_subset _ hl
            simp only [Term.varFinset, Finset.mem_singleton] at h'; exact absurd h' hsx.1
          · left; simp only [Relations.formula, Relations.boundedFormula,
              BoundedFormula.freeVarFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
            exact ⟨1, mem_relabel_inl_varFinsetLeft s
              (boundTerm_varFinset E s (relabel_varFinsetLeft_subset _ hl))⟩
        · exact Or.inl (elimF_freeVarFinset E _ hle')
        · exact Or.inr (Or.inl (hψA_fv hA))
        · exact Or.inr (Or.inr (hψB_fv hB))
      simpa [allVar_eq_all, BoundedFormula.freeVarFinset] using
        mem_freeVarFinset_bindVar_of_ne hsx.1 h1
    refine ⟨res, hres_esb, hres_fv, ?_, ?_⟩
    · refine allR_ce x x _
        (fun χ hχ hm => by
          rcases List.mem_singleton.mp hχ with rfl
          exact not_mem_freeVarFinset_allVar x _ (elimF_freeVarFinset E _ hm))
        (fun _ h => absurd h List.not_mem_nil) (not_mem_freeVarFinset_allVar x _) ?_
      refine cast_head_ce (subst1_self_var x _).symm (impR_ce _ _ (impR_ce _ _ (andL_ce ?_)))
      have hinst : Derives tac0Spec [elimF E (eLeF (eVarT x) s), ψA, leF (varT x) (boundTerm E s),
          elimF E (eBdAll x s (A.imp B))]
          [(elimF E (eLeF (eVarT x) s)).imp ((elimF E A).imp (elimF E B))] := by
        refine cut1_ce (allVar x (elimF E ((eLeF (eVarT x) s).imp (A.imp B))))
          (weakL1_ce mem3_ce (elimF_allVar_iff E x _).1) (allL_ce x (varT x) _ ?_)
        have hbody : subst1 x (varT x) (elimF E ((eLeF (eVarT x) s).imp (A.imp B))) =
            (elimF E (eLeF (eVarT x) s)).imp ((elimF E A).imp (elimF E B)) := by
          rw [subst1_self_var, elimF_imp, elimF_imp]
        exact cast_l0_ce hbody.symm (of_mem_ce mem0_ce mem0_ce)
      exact cut1_ce (elimF E B)
        (Derives.mp (Derives.mp hinst (of_mem_ce mem0_ce mem0_ce)) (weakL1_ce mem1_ce hA2))
        (weakL1_ce mem0_ce hB1)
    · refine cut1_ce _ ?_ (weakL1_ce mem0_ce (elimF_allVar_iff E x _).2)
      refine allR_ce x x _
        (fun χ hχ hm => by
          rcases List.mem_singleton.mp hχ with rfl; exact not_mem_freeVarFinset_allVar x _ hm)
        (fun _ h => absurd h List.not_mem_nil) (not_mem_freeVarFinset_allVar x _) ?_
      have hbody : subst1 x (varT x) (elimF E ((eLeF (eVarT x) s).imp (A.imp B))) =
          (elimF E (eLeF (eVarT x) s)).imp ((elimF E A).imp (elimF E B)) := by
        rw [subst1_self_var, elimF_imp, elimF_imp]
      refine cast_head_ce hbody.symm (impR_ce _ _ (impR_ce _ _ ?_))
      have hinst : Derives tac0Spec [elimF E A, elimF E (eLeF (eVarT x) s), res]
          [(leF (varT x) (boundTerm E s)).imp (A'.imp ψB)] :=
        cut1_ce res (of_mem_ce mem2_ce mem0_ce) (allL_ce x (varT x) _
          (cast_l0_ce (subst1_self_var x _).symm (of_mem_ce mem0_ce mem0_ce)))
      have hψB_d : Derives tac0Spec [elimF E A, elimF E (eLeF (eVarT x) s), res] [ψB] :=
        Derives.mp (Derives.mp hinst (weakL1_ce mem1_ce (elimF_leF_implies_bound E x s)))
          (andR_ce (of_mem_ce mem1_ce mem0_ce) (weakL1_ce mem0_ce hA1))
      exact cut1_ce ψB hψB_d (weakL1_ce mem0_ce hB2)

/-! ### Conservative Extension Theorems (`ArXiv_ICALP.tex:2302` and `prop:conservext`, `:3070`) -/

/-- **General conservative extension theorem**: for `pm = none` (`TAC⁰`) or `pm = some n`
(`TAC⁰[n]`) and any specification `E : ExtDefSpec pm k` of `k` `esb`-definable functions,
`ExtDerives pm E` is a conservative extension of `Derives (tac0FamilySpec pm)`. -/
theorem conserv_ext_of_spec {pm : Option ℕ} {k : ℕ} (E : ExtDefSpec pm k)
    (Γ Δ : List (L_TAC0.Formula ℕ)) :
    ExtDerives pm E (Γ.map embedF) (Δ.map embedF) ↔ Derives (tac0FamilySpec pm) Γ Δ := by
  constructor
  · intro h
    have h0 : Derives tac0Spec (Γ.map (elimF E ∘ embedF)) (Δ.map (elimF E ∘ embedF)) :=
      cast_seq_ce (List.map_map ..) (List.map_map ..) ((elimF_sound_and_esb E).1 _ _ h)
    have hL : ∀ (Γ₁ Γ₂ : List (L_TAC0.Formula ℕ)) (Δ₀ : List (L_TAC0.Formula ℕ)),
        Derives tac0Spec (Γ₁.map (elimF E ∘ embedF) ++ Γ₂) Δ₀ → Derives tac0Spec (Γ₁ ++ Γ₂) Δ₀ := by
      intro Γ₁
      induction Γ₁ with
      | nil => intro _ _ h; exact h
      | cons φ Γ₁ ih =>
        intro Γ₂ Δ₀ h
        have h1 : Derives tac0Spec (Γ₁.map (elimF E ∘ embedF) ++ (φ :: Γ₂)) Δ₀ :=
          permL_ce List.perm_middle.symm
            (cut_ce (elimF E (embedF φ)) (weakR1_ce mem0_ce (weakL1_ce mem0_ce
              (elimF_embed_iff E φ).2))
              (permL_ce (List.Perm.swap _ _ _) (Derives.weakL (T := tac0Spec) φ h)))
        exact permL_ce List.perm_middle (ih (φ :: Γ₂) Δ₀ h1)
    have hR : ∀ (Γ₀ Δ₁ Δ₂ : List (L_TAC0.Formula ℕ)),
        Derives tac0Spec Γ₀ (Δ₁.map (elimF E ∘ embedF) ++ Δ₂) → Derives tac0Spec Γ₀ (Δ₁ ++ Δ₂) := by
      intro Γ₀ Δ₁
      induction Δ₁ with
      | nil => intro _ h; exact h
      | cons φ Δ₁ ih =>
        intro Δ₂ h
        have h1 : Derives tac0Spec Γ₀ (Δ₁.map (elimF E ∘ embedF) ++ (φ :: Δ₂)) :=
          Derives.permR (T := tac0Spec) List.perm_middle.symm
            (cut_ce (elimF E (embedF φ))
              (Derives.permR (T := tac0Spec) (List.Perm.swap _ _ _)
                (Derives.weakR (T := tac0Spec) φ h))
              (weakR1_ce mem0_ce (weakL1_ce mem0_ce (elimF_embed_iff E φ).1)))
        exact Derives.permR (T := tac0Spec) List.perm_middle (ih (φ :: Δ₂) h1)
    have h1 : Derives tac0Spec Γ (Δ.map (elimF E ∘ embedF)) :=
      cast_seq_ce (List.append_nil Γ) rfl
        (hL Γ [] (Δ.map (elimF E ∘ embedF)) (cast_seq_ce (List.append_nil _).symm rfl h0))
    have h2 : Derives tac0Spec Γ Δ :=
      cast_seq_ce rfl (List.append_nil Δ)
        (hR Γ Δ [] (cast_seq_ce rfl (List.append_nil _).symm h1))
    exact tac0Family_derives_of_tac0 h2
  · exact ExtDerives.of_base

/-- **Elimination of `esb` formulas in `ExtDerives pm E`**: every `ExtIsEsb pm E B` is provably
equivalent in `ExtDerives pm E` to an embedded base `IsEsb (tac0FamilySpec pm)` formula `B'`
without the new symbols. -/
theorem ext_esb_equiv_base {pm : Option ℕ} {k : ℕ} (E : ExtDefSpec pm k)
    {B : (extTacLang k E.ar).Formula ℕ} (hB : ExtIsEsb pm E B) :
    ∃ B' : L_TAC0.Formula ℕ, IsEsb (tac0FamilySpec pm) B' ∧
      B'.freeVarFinset ⊆ B.freeVarFinset ∧
      ExtDerives pm E [] [B.iff (embedF B')] := by
  obtain ⟨B', hB'esb, hfv, h1, h2⟩ := (elimF_sound_and_esb E).2 B hB
  refine ⟨B', tac0Family_esb_of_tac0 hB'esb, hfv, ExtDerives.iffR ?_ ?_⟩
  · have he1 : ExtDerives pm E [embedF (elimF E B)] [embedF B'] :=
      ExtDerives.of_base (pm := pm) (E := E) (tac0Family_derives_of_tac0 h1)
    exact ext_cut1_ce _ (ext_elimF_iff E B).1
      (he1.weakL_subset fun _ h => by
        rcases List.mem_singleton.mp h with rfl; exact List.mem_cons_self)
  · have he2 : ExtDerives pm E [embedF B'] [embedF (elimF E B)] :=
      ExtDerives.of_base (pm := pm) (E := E) (tac0Family_derives_of_tac0 h2)
    exact ext_cut1_ce _ he2
      ((ext_elimF_iff E B).2.weakL_subset fun _ h => by
        rcases List.mem_singleton.mp h with rfl; exact List.mem_cons_self)

/-- Helper constructing an explicit `ExtDefSpec pm k` with prescribed arities `ar` and standard
`ℕ`-realization from `IsEsbDefinable (tac0FamilySpec pm) 0` witnesses. -/
private theorem exists_extDefSpec_of_esbDefinable (pm : Option ℕ) {k : ℕ} (ar : Fin k → ℕ)
    (fs : ∀ i : Fin k, (Fin (ar i) → ℕ) → ℕ)
    (hdef : ∀ i, IsEsbDefinable (tac0FamilySpec pm) 0 (fs i)) :
    ∃ E : ExtDefSpec pm k, ∃ _ : E.ar = ar,
      ∀ (i : Fin k) (x : Fin (ar i) → ℕ),
        let _ := tac0NatStruct
        (E.defF i).Realize (fun v => if h : v < ar i then x ⟨v, h⟩
          else if v = ar i then fs i x else 0) := by
  choose A t hEsb hfvA hfvT hEx hUniq hReal using hdef
  have hstrip : ∀ {T : TheorySpec} (p : ℕ) (φ : (tacLang T.hasCmod).Formula ℕ),
      Derives T [] [allVars p φ] → Derives T [] [φ] := by
    intro T p; induction p with
    | zero => intro φ h; exact h
    | succ p ih =>
      intro φ h
      refine ih φ (Derives.cut (allVar p (allVars p φ))
        (h.weakR_subset fun _ h' => by
          rcases List.mem_singleton.mp h' with rfl; exact List.mem_cons_self)
        (Derives.allL p (varT p) (allVars p φ) ?_))
      rw [subst1_self_var]; exact .id _
  have hexU : ∀ i : Fin k, Derives (tac0FamilySpec pm) [] [bdExUnique (ar i) (t i) (A i)] := by
    intro i
    have hEx0 : Derives tac0Spec [] [bdEx (ar i) (t i) (A i)] :=
      (tac0Family_derives_iff pm).mp (hstrip (ar i) _ (hEx i))
    have hUn0 : Derives tac0Spec [] [allVar (ar i) (allVar (ar i + 1)
        ((A i ⊓ subst1 (ar i) (varT (ar i + 1)) (A i)).imp
          (eqF (varT (ar i)) (varT (ar i + 1)))))] :=
      (tac0Family_derives_iff pm).mp (hstrip (ar i) _ (hUniq i))
    refine tac0Family_derives_of_tac0 (derives_bdExUnique_of_uniq hEx0 fun z hzx _ _ => ?_)
    have h1 : Derives tac0Spec [] [allVar (ar i + 1)
        ((A i ⊓ subst1 (ar i) (varT (ar i + 1)) (A i)).imp
          (eqF (varT (ar i)) (varT (ar i + 1))))] :=
      cut1_ce _ hUn0 (allL_ce (ar i) (varT (ar i)) _
        (cast_l0_ce (subst1_self_var (ar i) _).symm (of_mem_ce mem0_ce mem0_ce)))
    have h2 : Derives tac0Spec []
        [(A i ⊓ subst1 (ar i) (varT z) (A i)).imp (eqF (varT (ar i)) (varT z))] := by
      refine cut1_ce _ h1 (allL_ce (ar i + 1) (varT z) _ ?_)
      have hsub : subst1 (ar i + 1) (varT z)
          ((A i ⊓ subst1 (ar i) (varT (ar i + 1)) (A i)).imp
            (eqF (varT (ar i)) (varT (ar i + 1)))) =
          (A i ⊓ subst1 (ar i) (varT z) (A i)).imp (eqF (varT (ar i)) (varT z)) := by
        change ((A i).subst _ ⊓ (subst1 (ar i) (varT (ar i + 1)) (A i)).subst _).imp
          ((eqF (varT (ar i)) (varT (ar i + 1))).subst _) = _
        have hA1 : (A i).subst
            (fun y => if y = ar i + 1 then varT z else Term.var y) = A i :=
          (formula_subst_congr (σ₂ := Term.var) fun v hv => by
            have := hfvA i v hv; have hne : v ≠ ar i + 1 := by omega
            simp only [hne, ↓reduceIte]).trans (formula_subst_var _)
        have hA2 : (subst1 (ar i) (varT (ar i + 1)) (A i)).subst
            (fun y => if y = ar i + 1 then varT z else Term.var y) =
            subst1 (ar i) (varT z) (A i) := by
          simp only [subst1, formula_subst_subst]
          refine formula_subst_congr fun v hv => ?_
          have := hfvA i v hv
          by_cases hv1 : v = ar i
          · subst hv1; simp [Term.subst, varT_eq_var]
          · have hv2 : v ≠ ar i + 1 := by omega
            simp only [hv1, hv2, ↓reduceIte, Term.subst]
        rw [hA1, hA2, subst_eqF]
        simp [Term.subst, varT_eq_var]
      exact cast_l0_ce hsub.symm (of_mem_ce mem0_ce mem0_ce)
    exact Derives.mp (weakL0_ce h2)
      (andR_ce (of_mem_ce mem0_ce mem0_ce) (of_mem_ce mem1_ce mem0_ce))
  exact ⟨⟨ar, A, t, hEsb, hfvA, hfvT, hexU, fun i => hstrip (ar i) _ (hUniq i)⟩, rfl, hReal⟩

/-- **Conservative Extension of `TAC⁰` (`ArXiv_ICALP.tex:2302`, Clote–Takeuti)**:
endowing `TAC⁰` with new function symbols `f₀, …, f_{k-1}` for `esb`-definable functions of `TAC⁰`,
their defining axioms, `(BC)` for extended `esb` formulas, and `esb-LIND` for extended `esb`
formulas yields a conservative extension of `TAC⁰`. -/
theorem prop_conservext_TAC0 {k : ℕ} (ar : Fin k → ℕ)
    (fs : ∀ i : Fin k, (Fin (ar i) → ℕ) → ℕ)
    (hdef : ∀ i, IsEsbDefinable tac0Spec 0 (fs i)) :
    ∃ E : ExtDefSpec none k, E.ar = ar ∧
      (∀ (i : Fin k) (x : Fin (ar i) → ℕ),
        let _ := tac0NatStruct
        (E.defF i).Realize (fun v => if h : v < ar i then x ⟨v, h⟩
          else if v = ar i then fs i x else 0)) ∧
      (∀ Γ Δ : List (L_TAC0.Formula ℕ),
        ExtDerives none E (Γ.map embedF) (Δ.map embedF) ↔ Derives tac0Spec Γ Δ) ∧
      (∀ B, ExtIsEsb none E B →
        ∃ B' : L_TAC0.Formula ℕ, IsEsb tac0Spec B' ∧
          B'.freeVarFinset ⊆ B.freeVarFinset ∧
          ExtDerives none E [] [B.iff (embedF B')]) := by
  obtain ⟨E, hAr, hReal⟩ := exists_extDefSpec_of_esbDefinable none ar fs hdef
  exact ⟨E, hAr, hReal, conserv_ext_of_spec E, fun _ hB => ext_esb_equiv_base E hB⟩

/-- **Proposition `prop:conservext` (`ArXiv_ICALP.tex:3070`)**:
let `f` be an `esb`-definable function in `TAC⁰[n]`. Then in the conservative extension
`TAC⁰[n](f)`, (1) for every `esb`-formula `B` in `TAC⁰[n](f)` there exists a base `TAC⁰[n]`
`esb`-formula `B'` without `f` such that `TAC⁰[n](f) ⊢ B ↔ B'`, and (2) `TAC⁰[n](f)` is a
conservative extension of `TAC⁰[n]`. -/
theorem prop_conservext (n : ℕ) {p : ℕ} (f : (Fin p → ℕ) → ℕ)
    (hdef : IsEsbDefinable (tac0RuleSpec n) 0 f) :
    ∃ E : ExtDefSpec (some n) 1, E.ar 0 = p ∧
      (∀ x : Fin p → ℕ,
        let _ := tac0NatStruct
        (E.defF 0).Realize (fun v => if h : v < p then x ⟨v, h⟩
          else if v = p then f x else 0)) ∧
      (∀ B, ExtIsEsb (some n) E B →
        ∃ B' : L_TAC0.Formula ℕ, IsEsb (tac0RuleSpec n) B' ∧
          B'.freeVarFinset ⊆ B.freeVarFinset ∧
          ExtDerives (some n) E [] [B.iff (embedF B')]) ∧
      (∀ Γ Δ : List (L_TAC0.Formula ℕ),
        ExtDerives (some n) E (Γ.map embedF) (Δ.map embedF) ↔ Derives (tac0RuleSpec n) Γ Δ) := by
  obtain ⟨E, hAr, hReal⟩ := exists_extDefSpec_of_esbDefinable (some n) (fun _ : Fin 1 => p)
    (fun _ => f) (fun _ => hdef)
  refine ⟨E, congrFun hAr 0, hReal 0, fun _ hB => ext_esb_equiv_base E hB, conserv_ext_of_spec E⟩

end

end Papers.arxiv_2605_23805
