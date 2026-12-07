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

public import Papers.arxiv_2605_23805.ConservExtElim
import Mathlib.Tactic.FinCases

/-!
# Substitution Invariance, Quantifier Commutation, and Base Embedding (`arXiv:2605.23805`)

Continuation of `ConservExtElim.lean`: proves substitution invariance (`elimF_subst_iff`),
quantifier commutation (`elimF_allVar_iff`, `elimF_exVar_iff`), base-formula equivalence
(`elimF_embed_iff`), and simultaneous substitution elimination (`derives_elimF_subst_list`).
-/

namespace Papers.arxiv_2605_23805

open FirstOrder FirstOrder.Language

public section

private theorem subst_notMem_ce2 {L : Language} {x : ℕ} {t s : L.Term ℕ}
    (hx : x ∉ t.varFinset) :
    t.subst (fun v => if v = x then s else Term.var v) = t :=
  substTerm1_of_notMem hx

private theorem cut1_ce2 {Γ Δ : List (L_TAC0.Formula ℕ)} (φ : L_TAC0.Formula ℕ)
    (h1 : Derives tac0Spec Γ [φ]) (h2 : Derives tac0Spec (φ :: Γ) Δ) :
    Derives tac0Spec Γ Δ :=
  Derives.cut (T := tac0Spec) φ
    (h1.weakR_subset fun _ h => by
      rcases List.mem_singleton.mp h with rfl; exact List.mem_cons_self)
    h2

private theorem cast_head_ce2 {Γ : List (L_TAC0.Formula ℕ)} {φ ψ : L_TAC0.Formula ℕ}
    (h : φ = ψ) (d : Derives tac0Spec Γ [φ]) : Derives tac0Spec Γ [ψ] := h ▸ d

private theorem cast_l0_ce2 {Γ Δ : List (L_TAC0.Formula ℕ)} {φ ψ : L_TAC0.Formula ℕ}
    (h : φ = ψ) (d : Derives tac0Spec (φ :: Γ) Δ) : Derives tac0Spec (ψ :: Γ) Δ := h ▸ d

private theorem cast_l1_ce2 {a φ ψ : L_TAC0.Formula ℕ} {Γ Δ : List (L_TAC0.Formula ℕ)}
    (h : φ = ψ) (d : Derives tac0Spec (a :: φ :: Γ) Δ) :
    Derives tac0Spec (a :: ψ :: Γ) Δ := h ▸ d

private theorem cast_l2_ce2 {a b φ ψ : L_TAC0.Formula ℕ} {Γ Δ : List (L_TAC0.Formula ℕ)}
    (h : φ = ψ) (d : Derives tac0Spec (a :: b :: φ :: Γ) Δ) :
    Derives tac0Spec (a :: b :: ψ :: Γ) Δ := h ▸ d

private theorem notL_ce2 {Γ Δ : List (L_TAC0.Formula ℕ)} {φ : L_TAC0.Formula ℕ}
    (d : Derives tac0Spec Γ (φ :: Δ)) : Derives tac0Spec (φ.not :: Γ) Δ :=
  Derives.notL (T := tac0Spec) d

private theorem notR_ce2 {Γ Δ : List (L_TAC0.Formula ℕ)} {φ : L_TAC0.Formula ℕ}
    (d : Derives tac0Spec (φ :: Γ) Δ) : Derives tac0Spec Γ (φ.not :: Δ) :=
  Derives.notR (T := tac0Spec) d

private theorem cast_seq_ce2 {Γ₁ Γ₂ Δ₁ Δ₂ : List (L_TAC0.Formula ℕ)}
    (hΓ : Γ₁ = Γ₂) (hΔ : Δ₁ = Δ₂) (d : Derives tac0Spec Γ₁ Δ₁) :
    Derives tac0Spec Γ₂ Δ₂ := hΓ ▸ hΔ ▸ d

private theorem permL_ce2 {Γ₁ Γ₂ Δ : List (L_TAC0.Formula ℕ)} (hp : Γ₁.Perm Γ₂)
    (d : Derives tac0Spec Γ₁ Δ) : Derives tac0Spec Γ₂ Δ := Derives.permL (T := tac0Spec) hp d

private theorem andL_ce2 {Γ Δ : List (L_TAC0.Formula ℕ)} {φ ψ : L_TAC0.Formula ℕ}
    (d : Derives tac0Spec (φ :: ψ :: Γ) Δ) : Derives tac0Spec (φ ⊓ ψ :: Γ) Δ :=
  Derives.andL (T := tac0Spec) d

private theorem impR_ce2 {Γ Δ : List (L_TAC0.Formula ℕ)} (φ ψ : L_TAC0.Formula ℕ)
    (d : Derives tac0Spec (φ :: Γ) (ψ :: Δ)) : Derives tac0Spec Γ (φ.imp ψ :: Δ) :=
  Derives.impR (T := tac0Spec) φ ψ d

private theorem impL_ce2 {Γ Δ : List (L_TAC0.Formula ℕ)} (φ ψ : L_TAC0.Formula ℕ)
    (d1 : Derives tac0Spec Γ (φ :: Δ)) (d2 : Derives tac0Spec (ψ :: Γ) Δ) :
    Derives tac0Spec (φ.imp ψ :: Γ) Δ := Derives.impL (T := tac0Spec) φ ψ d1 d2

private theorem subst_eEqF_ce2 {k : ℕ} {ar : Fin k → ℕ}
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

private theorem subst_eLeF_ce2 {k : ℕ} {ar : Fin k → ℕ}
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

private theorem mem0_ce2 {α : Type*} {a : α} {l : List α} : a ∈ a :: l := List.mem_cons_self
private theorem mem1_ce2 {α : Type*} {a b : α} {l : List α} : b ∈ a :: b :: l :=
  List.mem_cons_of_mem _ List.mem_cons_self
private theorem mem2_ce2 {α : Type*} {a b c : α} {l : List α} : c ∈ a :: b :: c :: l :=
  List.mem_cons_of_mem _ mem1_ce2
private theorem mem3_ce2 {α : Type*} {a b c d : α} {l : List α} : d ∈ a :: b :: c :: d :: l :=
  List.mem_cons_of_mem _ mem2_ce2
private theorem mem4_ce2 {α : Type*} {a b c d e : α} {l : List α} :
    e ∈ a :: b :: c :: d :: e :: l :=
  List.mem_cons_of_mem _ mem3_ce2
private theorem mem5_ce2 {α : Type*} {a b c d e f : α} {l : List α} :
    f ∈ a :: b :: c :: d :: e :: f :: l :=
  List.mem_cons_of_mem _ mem4_ce2
private theorem mem6_ce2 {α : Type*} {a b c d e f g : α} {l : List α} :
    g ∈ a :: b :: c :: d :: e :: f :: g :: l :=
  List.mem_cons_of_mem _ mem5_ce2
private theorem mem7_ce2 {α : Type*} {a b c d e f g h : α} {l : List α} :
    h ∈ a :: b :: c :: d :: e :: f :: g :: h :: l :=
  List.mem_cons_of_mem _ mem6_ce2

private theorem weakL0_ce2 {Γ Δ : List (L_TAC0.Formula ℕ)}
    (h : Derives tac0Spec [] Δ) : Derives tac0Spec Γ Δ :=
  h.weakL_subset fun _ hφ => absurd hφ List.not_mem_nil

private theorem weakL1_ce2 {a : L_TAC0.Formula ℕ} {Γ Δ : List (L_TAC0.Formula ℕ)}
    (ha : a ∈ Γ) (h : Derives tac0Spec [a] Δ) : Derives tac0Spec Γ Δ :=
  h.weakL_subset fun _ hφ => by rcases List.mem_singleton.mp hφ with rfl; exact ha

private theorem weakL2_ce2 {a b : L_TAC0.Formula ℕ} {Γ Δ : List (L_TAC0.Formula ℕ)}
    (ha : a ∈ Γ) (hb : b ∈ Γ) (h : Derives tac0Spec [a, b] Δ) : Derives tac0Spec Γ Δ :=
  h.weakL_subset fun _ hφ => by
    rcases List.mem_cons.mp hφ with rfl | hφ
    · exact ha
    · rcases List.mem_singleton.mp hφ with rfl; exact hb

private theorem weakL3_ce2 {a b c : L_TAC0.Formula ℕ} {Γ Δ : List (L_TAC0.Formula ℕ)}
    (ha : a ∈ Γ) (hb : b ∈ Γ) (hc : c ∈ Γ) (h : Derives tac0Spec [a, b, c] Δ) :
    Derives tac0Spec Γ Δ :=
  h.weakL_subset fun _ hφ => by
    rcases List.mem_cons.mp hφ with rfl | hφ
    · exact ha
    · rcases List.mem_cons.mp hφ with rfl | hφ
      · exact hb
      · rcases List.mem_singleton.mp hφ with rfl; exact hc

private theorem weakR1_ce2 {a : L_TAC0.Formula ℕ} {Γ Δ : List (L_TAC0.Formula ℕ)}
    (ha : a ∈ Δ) (h : Derives tac0Spec Γ [a]) : Derives tac0Spec Γ Δ :=
  h.weakR_subset fun _ hφ => by rcases List.mem_singleton.mp hφ with rfl; exact ha

private theorem weakL_sub_ce2 {Γ Γ' Δ : List (L_TAC0.Formula ℕ)}
    (hsub : ∀ φ ∈ Γ, φ ∈ Γ') (h : Derives tac0Spec Γ Δ) : Derives tac0Spec Γ' Δ :=
  h.weakL_subset hsub

private theorem of_mem_ce2 {Γ Δ : List (L_TAC0.Formula ℕ)} {φ : L_TAC0.Formula ℕ}
    (h1 : φ ∈ Γ) (h2 : φ ∈ Δ) : Derives tac0Spec Γ Δ :=
  Derives.of_mem (T := tac0Spec) h1 h2

private theorem exL_ce2 {Γ Δ : List (L_TAC0.Formula ℕ)} (x y : ℕ) (φ : L_TAC0.Formula ℕ)
    (hΓ : FreshForList y Γ) (hΔ : FreshForList y Δ) (hφ : y ∉ (exVar x φ).freeVarFinset)
    (h : Derives tac0Spec (subst1 x (varT y) φ :: Γ) Δ) :
    Derives tac0Spec (exVar x φ :: Γ) Δ :=
  Derives.exL (T := tac0Spec) x y φ hΓ hΔ hφ h

private theorem subst_d_ce2 {Γ Δ : List (L_TAC0.Formula ℕ)}
    (σ : ℕ → L_TAC0.Term ℕ) (h : Derives tac0Spec Γ Δ) :
    Derives tac0Spec (Γ.map (fun φ : L_TAC0.Formula ℕ => (φ.subst σ : L_TAC0.Formula ℕ)))
      (Δ.map (fun φ : L_TAC0.Formula ℕ => (φ.subst σ : L_TAC0.Formula ℕ))) :=
  Derives.subst (T := tac0Spec) σ h

private theorem eqRw1_ce2 {Γ : List (L_TAC0.Formula ℕ)} (x : ℕ) (s t : L_TAC0.Term ℕ)
    (φ : L_TAC0.Formula ℕ) (h1 : Derives tac0Spec Γ [eqF s t])
    (h2 : Derives tac0Spec Γ [subst1 x s φ]) : Derives tac0Spec Γ [subst1 x t φ] :=
  Derives.eqRewriteR (T := tac0Spec) x s t φ h1 h2

private theorem allR_ce2 {Γ Δ : List (L_TAC0.Formula ℕ)} (x a : ℕ) (φ : L_TAC0.Formula ℕ)
    (hΓ : FreshForList a Γ) (hΔ : FreshForList a Δ) (hφ : a ∉ (allVar x φ).freeVarFinset)
    (h : Derives tac0Spec Γ (subst1 x (varT a) φ :: Δ)) :
    Derives tac0Spec Γ (allVar x φ :: Δ) :=
  Derives.allR (T := tac0Spec) x a φ hΓ hΔ hφ h

private theorem allL_ce2 {Γ Δ : List (L_TAC0.Formula ℕ)} (x : ℕ) (t : L_TAC0.Term ℕ)
    (φ : L_TAC0.Formula ℕ) (h : Derives tac0Spec (subst1 x t φ :: Γ) Δ) :
    Derives tac0Spec (allVar x φ :: Γ) Δ :=
  Derives.allL (T := tac0Spec) x t φ h

/-! ### Substitution Invariance of `elimF`, Quantifier Commutation, and Base Embedding -/

/-- Under `termGraph E r w`, `elimF E (subst1 x r φ)` is provably equivalent in `TAC⁰` to
`subst1 x w (elimF E φ)`. -/
theorem elimF_subst_iff {pm : Option ℕ} {k : ℕ} (E : ExtDefSpec pm k) :
    ∀ (φ : (extTacLang k E.ar).Formula ℕ) (x : ℕ) (r : (extTacLang k E.ar).Term ℕ)
      (w : L_TAC0.Term ℕ),
      Derives tac0Spec [termGraph E r w, elimF E (subst1 x r φ)] [subst1 x w (elimF E φ)] ∧
      Derives tac0Spec [termGraph E r w, subst1 x w (elimF E φ)] [elimF E (subst1 x r φ)] := by
  intro φ
  generalize hd : bfDepth φ = d
  induction d using Nat.strong_induction_on generalizing φ with
  | _ d ih =>
    intro x r w
    cases φ with
    | falsum =>
      have he1 : elimF E (subst1 x r (⊥ : (extTacLang k E.ar).Formula ℕ)) =
          (⊥ : L_TAC0.Formula ℕ) := elimF_falsum E
      have he2 : subst1 x w (elimF E (⊥ : (extTacLang k E.ar).Formula ℕ)) =
          (⊥ : L_TAC0.Formula ℕ) := by rw [elimF_falsum]; rfl
      have hbot : Derives tac0Spec [termGraph E r w, (⊥ : L_TAC0.Formula ℕ)]
          [(⊥ : L_TAC0.Formula ℕ)] := of_mem_ce2 mem1_ce2 mem0_ce2
      exact ⟨cast_head_ce2 he2.symm (cast_l1_ce2 he1.symm hbot),
        cast_head_ce2 he1.symm (cast_l1_ce2 he2.symm hbot)⟩
    | equal t₁ t₂ =>
      have heq : BoundedFormula.equal t₁ t₂ = eEqF (unliftTerm t₁) (unliftTerm t₂) := by
        simp [Term.equal, Term.bdEqual, relabel_inl_unliftTerm]
      rw [heq]
      set s₁ := unliftTerm t₁
      set s₂ := unliftTerm t₂
      have hsub : subst1 x r (eEqF s₁ s₂) = eEqF (substTerm1 x r s₁) (substTerm1 x r s₂) := by
        rw [subst1, subst_eEqF_ce2]; rfl
      rw [hsub]
      -- First prove for fresh `w = varT uw` and lift? Direct proof works for ALL `w` via fresh `u₁,
      -- u₂`!
      let u₁ := max (max (max (s₁.varFinset.sup id) (s₂.varFinset.sup id))
        (max (r.varFinset.sup id) (w.varFinset.sup id))) x + 5
      let u₂ := u₁ + 1
      have hu1_s1 : u₁ ∉ s₁.varFinset := fun h => by
        have hle : u₁ ≤ s₁.varFinset.sup id := Finset.le_sup (f := id) h; omega
      have hu1_s2 : u₁ ∉ s₂.varFinset := fun h => by
        have hle : u₁ ≤ s₂.varFinset.sup id := Finset.le_sup (f := id) h; omega
      have hu2_s1 : u₂ ∉ s₁.varFinset := fun h => by
        have hle : u₂ ≤ s₁.varFinset.sup id := Finset.le_sup (f := id) h; omega
      have hu2_s2 : u₂ ∉ s₂.varFinset := fun h => by
        have hle : u₂ ≤ s₂.varFinset.sup id := Finset.le_sup (f := id) h; omega
      have hu1_r : u₁ ∉ r.varFinset := fun h => by
        have hle : u₁ ≤ r.varFinset.sup id := Finset.le_sup (f := id) h; omega
      have hu2_r : u₂ ∉ r.varFinset := fun h => by
        have hle : u₂ ≤ r.varFinset.sup id := Finset.le_sup (f := id) h; omega
      have hu1_w : u₁ ∉ w.varFinset := fun h => by
        have hle : u₁ ≤ w.varFinset.sup id := Finset.le_sup (f := id) h; omega
      have hu2_w : u₂ ∉ w.varFinset := fun h => by
        have hle : u₂ ≤ w.varFinset.sup id := Finset.le_sup (f := id) h; omega
      have hu1_x : u₁ ≠ x := by omega
      have hu2_x : u₂ ≠ x := by omega
      have hu_st : ∀ (u : ℕ) (s : (extTacLang k E.ar).Term ℕ),
          u ∉ s.varFinset → u ∉ r.varFinset → u ∉ (substTerm1 x r s).varFinset := by
        intro u s hus hur hm
        obtain ⟨v, hv, hvu⟩ := Finset.mem_biUnion.mp (varFinset_subst_subset _ _ hm)
        by_cases hvx : v = x
        · subst hvx; simp only [↓reduceIte] at hvu; exact hur hvu
        · simp only [hvx, ↓reduceIte, Term.varFinset, Finset.mem_singleton] at hvu
          exact hus (hvu ▸ hv)
      have hu1_st1 := hu_st u₁ s₁ hu1_s1 hu1_r
      have hu1_st2 := hu_st u₁ s₂ hu1_s2 hu1_r
      have hu2_st1 := hu_st u₂ s₁ hu2_s1 hu2_r
      have hu2_st2 := hu_st u₂ s₂ hu2_s2 hu2_r
      -- Helper: substitute `x ↦ w` into `elimF_eqF_intro` and `elimF_eqF_elim`!
      have hintro_sub : ∀ (Γ : List (L_TAC0.Formula ℕ)),
          Derives tac0Spec Γ [subst1 x w (termGraph E s₁ (varT u₁))] →
          Derives tac0Spec Γ [subst1 x w (termGraph E s₂ (varT u₂))] →
          Derives tac0Spec Γ [eqF (varT u₁) (varT u₂)] →
          Derives tac0Spec Γ [subst1 x w (elimF E (eEqF s₁ s₂))] := by
        intro Γ h1 h2 h3
        have hraw : Derives tac0Spec
            [termGraph E s₁ (varT u₁), termGraph E s₂ (varT u₂), eqF (varT u₁) (varT u₂)]
            [elimF E (eEqF s₁ s₂)] :=
          derives_elimF_eqF_intro E s₁ s₂ (varT u₁) (varT u₂)
            (of_mem_ce2 mem0_ce2 mem0_ce2)
            (of_mem_ce2 mem1_ce2 mem0_ce2)
            (of_mem_ce2 mem2_ce2 mem0_ce2)
        have hsub0 : Derives tac0Spec
            [subst1 x w (termGraph E s₁ (varT u₁)), subst1 x w (termGraph E s₂ (varT u₂)),
              (eqF (varT u₁) (varT u₂)).subst (fun v => if v = x then w else varT v)]
            [subst1 x w (elimF E (eEqF s₁ s₂))] :=
          subst_d_ce2 (fun v => if v = x then w else varT v) hraw
        have heq_sub : (eqF (varT u₁) (varT u₂)).subst (fun v => if v = x then w else varT v) =
            eqF (varT u₁) (varT u₂) := by rw [subst_eqF]; simp [Term.subst, hu1_x, hu2_x]
        have hsub0' := cast_l2_ce2 heq_sub hsub0
        exact cut1_ce2 _ h1 (cut1_ce2 _ (weakL_sub_ce2 (fun _ h => List.mem_cons_of_mem _ h) h2)
          (cut1_ce2 _ (weakL_sub_ce2
            (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)) h3)
            (weakL3_ce2 mem2_ce2 mem1_ce2 mem0_ce2 hsub0')))
      constructor
      · refine permL_ce2 (List.Perm.swap _ _ _) ?_
        refine derives_elimF_eqF_elim E (substTerm1 x r s₁) (substTerm1 x r s₂) u₁ u₂ (by omega)
          hu1_st1 hu1_st2 hu2_st1 hu2_st2
          (fun φ hφ hm => by
            rcases List.mem_singleton.mp hφ with rfl
            rcases Finset.mem_union.mp (termGraph_freeVarFinset E r w hm) with h1 | h2
            · exact hu1_w h1
            · exact hu1_r h2)
          (fun φ hφ hm => by
            rcases List.mem_singleton.mp hφ with rfl
            obtain ⟨v, hv, hvu⟩ := Finset.mem_biUnion.mp (freeVarFinset_subst_subset _ _ hm)
            by_cases hvx : v = x
            · subst hvx; simp only [↓reduceIte] at hvu; exact hu1_w hvu
            · simp only [hvx, ↓reduceIte, Term.varFinset, Finset.mem_singleton] at hvu
              have hfv := elimF_freeVarFinset E (eEqF s₁ s₂) (hvu ▸ hv)
              simp only [Term.equal, Term.bdEqual, BoundedFormula.freeVarFinset,
                Finset.mem_union] at hfv
              rcases hfv with h1 | h2
              · exact hu1_s1 (relabel_varFinsetLeft_subset _ h1)
              · exact hu1_s2 (relabel_varFinsetLeft_subset _ h2))
          (fun φ hφ hm => by
            rcases List.mem_singleton.mp hφ with rfl
            rcases Finset.mem_union.mp (termGraph_freeVarFinset E r w hm) with h1 | h2
            · exact hu2_w h1
            · exact hu2_r h2)
          (fun φ hφ hm => by
            rcases List.mem_singleton.mp hφ with rfl
            obtain ⟨v, hv, hvu⟩ := Finset.mem_biUnion.mp (freeVarFinset_subst_subset _ _ hm)
            by_cases hvx : v = x
            · subst hvx; simp only [↓reduceIte] at hvu; exact hu2_w hvu
            · simp only [hvx, ↓reduceIte, Term.varFinset, Finset.mem_singleton] at hvu
              have hfv := elimF_freeVarFinset E (eEqF s₁ s₂) (hvu ▸ hv)
              simp only [Term.equal, Term.bdEqual, BoundedFormula.freeVarFinset,
                Finset.mem_union] at hfv
              rcases hfv with h1 | h2
              · exact hu2_s1 (relabel_varFinsetLeft_subset _ h1)
              · exact hu2_s2 (relabel_varFinsetLeft_subset _ h2)) ?_
        refine hintro_sub _
          (weakL2_ce2 mem3_ce2 mem0_ce2
            (termGraph_subst_mp E s₁ r x w (varT u₁) (by simp [Term.varFinset, hu1_x.symm])))
          (weakL2_ce2 mem3_ce2 mem1_ce2
            (termGraph_subst_mp E s₂ r x w (varT u₂) (by simp [Term.varFinset, hu2_x.symm])))
          (of_mem_ce2 mem2_ce2 mem0_ce2)
      · refine cut1_ce2 _ (weakL0_ce2 (termGraph_ex E (substTerm1 x r s₁) u₁ hu1_st1)) ?_
        refine exL_ce2 u₁ u₁ _
          (fun φ hφ hm => by
            rcases List.mem_cons.mp hφ with rfl | hφ'
            · rcases Finset.mem_union.mp (termGraph_freeVarFinset E r w hm) with h1 | h2
              · exact hu1_w h1
              · exact hu1_r h2
            · rcases List.mem_singleton.mp hφ' with rfl
              obtain ⟨v, hv, hvu⟩ := Finset.mem_biUnion.mp (freeVarFinset_subst_subset _ _ hm)
              by_cases hvx : v = x
              · subst hvx; simp only [↓reduceIte] at hvu; exact hu1_w hvu
              · simp only [hvx, ↓reduceIte, Term.varFinset, Finset.mem_singleton] at hvu
                have hfv := elimF_freeVarFinset E (eEqF s₁ s₂) (hvu ▸ hv)
                simp only [Term.equal, Term.bdEqual, BoundedFormula.freeVarFinset,
                Finset.mem_union] at hfv
                rcases hfv with h1 | h2
                · exact hu1_s1 (relabel_varFinsetLeft_subset _ h1)
                · exact hu1_s2 (relabel_varFinsetLeft_subset _ h2))
          (fun φ hφ hm => by
            rcases List.mem_singleton.mp hφ with rfl
            have hfv := elimF_freeVarFinset E (eEqF (substTerm1 x r s₁) (substTerm1 x r s₂)) hm
            simp only [Term.equal, Term.bdEqual, BoundedFormula.freeVarFinset,
              Finset.mem_union] at hfv
            rcases hfv with h1 | h2
            · exact hu1_st1 (relabel_varFinsetLeft_subset _ h1)
            · exact hu1_st2 (relabel_varFinsetLeft_subset _ h2))
          (not_mem_freeVarFinset_exVar u₁ _) ?_
        have hsf1 : subst1 u₁ (varT u₁) (leF (varT u₁) (boundTerm E (substTerm1 x r s₁)) ⊓
            termGraph E (substTerm1 x r s₁) (varT u₁)) =
            leF (varT u₁) (boundTerm E (substTerm1 x r s₁)) ⊓
              termGraph E (substTerm1 x r s₁) (varT u₁) := by
          have hfn : (fun v => if v = u₁ then (varT u₁ : L_TAC0.Term ℕ) else varT v) =
            Term.var := by
            funext v; by_cases hv : v = u₁ <;> simp [hv]
          change BoundedFormula.subst _ _ = _; rw [hfn, formula_subst_var]
        refine cast_l0_ce2 hsf1.symm (andL_ce2 ?_)
        refine cut1_ce2 _ (weakL0_ce2 (termGraph_ex E (substTerm1 x r s₂) u₂ hu2_st2)) ?_
        refine exL_ce2 u₂ u₂ _
          (fun φ hφ hm => by
            rcases List.mem_cons.mp hφ with rfl | hφ'
            · simp only [leF_eq_rel, Relations.formula, Relations.boundedFormula,
              BoundedFormula.freeVarFinset,
                Finset.mem_biUnion, Finset.mem_univ, true_and] at hm
              obtain ⟨l, hl⟩ := hm; fin_cases l
              · have h' : u₂ ∈ (varT u₁).varFinset := relabel_varFinsetLeft_subset _ hl
                simp only [Term.varFinset, Finset.mem_singleton] at h'; omega
              · exact hu2_st1 (boundTerm_varFinset E _ (relabel_varFinsetLeft_subset _ hl))
            · rcases List.mem_cons.mp hφ' with rfl | hφ''
              · rcases Finset.mem_union.mp
                  (termGraph_freeVarFinset E (substTerm1 x r s₁) (varT u₁) hm) with
                    h1 | h2
                · simp only [Term.varFinset, Finset.mem_singleton] at h1; omega
                · exact hu2_st1 h2
              · rcases List.mem_cons.mp hφ'' with rfl | hφ'''
                · rcases Finset.mem_union.mp (termGraph_freeVarFinset E r w hm) with h1 | h2
                  · exact hu2_w h1
                  · exact hu2_r h2
                · rcases List.mem_singleton.mp hφ''' with rfl
                  obtain ⟨v, hv, hvu⟩ := Finset.mem_biUnion.mp (freeVarFinset_subst_subset _ _ hm)
                  by_cases hvx : v = x
                  · subst hvx; simp only [↓reduceIte] at hvu; exact hu2_w hvu
                  · simp only [hvx, ↓reduceIte, Term.varFinset, Finset.mem_singleton] at hvu
                    have hfv := elimF_freeVarFinset E (eEqF s₁ s₂) (hvu ▸ hv)
                    simp only [Term.equal, Term.bdEqual, BoundedFormula.freeVarFinset,
                      Finset.mem_union] at hfv
                    rcases hfv with h1 | h2
                    · exact hu2_s1 (relabel_varFinsetLeft_subset _ h1)
                    · exact hu2_s2 (relabel_varFinsetLeft_subset _ h2))
          (fun φ hφ hm => by
            rcases List.mem_singleton.mp hφ with rfl
            have hfv := elimF_freeVarFinset E (eEqF (substTerm1 x r s₁) (substTerm1 x r s₂)) hm
            simp only [Term.equal, Term.bdEqual, BoundedFormula.freeVarFinset,
              Finset.mem_union] at hfv
            rcases hfv with h1 | h2
            · exact hu2_st1 (relabel_varFinsetLeft_subset _ h1)
            · exact hu2_st2 (relabel_varFinsetLeft_subset _ h2))
          (not_mem_freeVarFinset_exVar u₂ _) ?_
        have hsf2 : subst1 u₂ (varT u₂) (leF (varT u₂) (boundTerm E (substTerm1 x r s₂)) ⊓
            termGraph E (substTerm1 x r s₂) (varT u₂)) =
            leF (varT u₂) (boundTerm E (substTerm1 x r s₂)) ⊓
              termGraph E (substTerm1 x r s₂) (varT u₂) := by
          have hfn : (fun v => if v = u₂ then (varT u₂ : L_TAC0.Term ℕ) else varT v) =
            Term.var := by
            funext v; by_cases hv : v = u₂ <;> simp [hv]
          change BoundedFormula.subst _ _ = _; rw [hfn, formula_subst_var]
        refine cast_l0_ce2 hsf2.symm (andL_ce2 ?_)
        -- Now we have `termGraph E (substTerm1 x r s₁) (varT u₁)`, `termGraph E (substTerm1 x r s₂)
        -- (varT u₂)`,
        -- `termGraph E r w`, and `subst1 x w (elimF E (eEqF s₁ s₂))`!
        -- From `elimF E (eEqF s₁ s₂)`, `termGraph E s₁ (varT u₁)`, `termGraph E s₂ (varT u₂)` →
        -- `eqF (varT u₁) (varT u₂)`!
        have heq_raw : Derives tac0Spec
            [elimF E (eEqF s₁ s₂), termGraph E s₁ (varT u₁), termGraph E s₂ (varT u₂)]
            [eqF (varT u₁) (varT u₂)] := by
          let v₁ := u₂ + 1
          let v₂ := u₂ + 2
          refine derives_elimF_eqF_elim E s₁ s₂ v₁ v₂ (by omega)
            (fun h => by have hle : v₁ ≤ s₁.varFinset.sup id := Finset.le_sup (f := id) h; omega)
            (fun h => by have hle : v₁ ≤ s₂.varFinset.sup id := Finset.le_sup (f := id) h; omega)
            (fun h => by have hle : v₂ ≤ s₁.varFinset.sup id := Finset.le_sup (f := id) h; omega)
            (fun h => by have hle : v₂ ≤ s₂.varFinset.sup id := Finset.le_sup (f := id) h; omega)
            (fun φ hφ hm => by
              rcases List.mem_cons.mp hφ with rfl | hφ'
              · rcases Finset.mem_union.mp (termGraph_freeVarFinset E s₁ (varT u₁) hm) with h1 | h2
                · simp only [Term.varFinset, Finset.mem_singleton] at h1; omega
                · have hle : v₁ ≤ s₁.varFinset.sup id := Finset.le_sup (f := id) h2; omega
              · rcases List.mem_singleton.mp hφ' with rfl
                rcases Finset.mem_union.mp (termGraph_freeVarFinset E s₂ (varT u₂) hm) with h1 | h2
                · simp only [Term.varFinset, Finset.mem_singleton] at h1; omega
                · have hle : v₁ ≤ s₂.varFinset.sup id := Finset.le_sup (f := id) h2; omega)
            (fun φ hφ hm => by
              rcases List.mem_singleton.mp hφ with rfl
              simp only [Term.equal, Term.bdEqual, BoundedFormula.freeVarFinset,
                Finset.mem_union] at hm
              rcases hm with h | h <;>
                (have h' := relabel_varFinsetLeft_subset _ h
                 simp only [Term.varFinset, Finset.mem_singleton] at h'; omega))
            (fun φ hφ hm => by
              rcases List.mem_cons.mp hφ with rfl | hφ'
              · rcases Finset.mem_union.mp (termGraph_freeVarFinset E s₁ (varT u₁) hm) with h1 | h2
                · simp only [Term.varFinset, Finset.mem_singleton] at h1; omega
                · have hle : v₂ ≤ s₁.varFinset.sup id := Finset.le_sup (f := id) h2; omega
              · rcases List.mem_singleton.mp hφ' with rfl
                rcases Finset.mem_union.mp (termGraph_freeVarFinset E s₂ (varT u₂) hm) with h1 | h2
                · simp only [Term.varFinset, Finset.mem_singleton] at h1; omega
                · have hle : v₂ ≤ s₂.varFinset.sup id := Finset.le_sup (f := id) h2; omega)
            (fun φ hφ hm => by
              rcases List.mem_singleton.mp hφ with rfl
              simp only [Term.equal, Term.bdEqual, BoundedFormula.freeVarFinset,
                Finset.mem_union] at hm
              rcases hm with h | h <;>
                (have h' := relabel_varFinsetLeft_subset _ h
                 simp only [Term.varFinset, Finset.mem_singleton] at h'; omega)) ?_
          set Γraw : List (L_TAC0.Formula ℕ) := [termGraph E s₁ (varT v₁),
            termGraph E s₂ (varT v₂), eqF (varT v₁) (varT v₂),
            termGraph E s₁ (varT u₁), termGraph E s₂ (varT u₂)]
          have h1 : Derives tac0Spec Γraw [eqF (varT u₁) (varT v₁)] :=
            weakL2_ce2 mem3_ce2 mem0_ce2 (termGraph_uniq E s₁ (varT u₁) (varT v₁))
          have h2 : Derives tac0Spec Γraw [eqF (varT v₂) (varT u₂)] :=
            weakL2_ce2 mem1_ce2 mem4_ce2 (termGraph_uniq E s₂ (varT v₂) (varT u₂))
          exact Derives.eqTrans _ (varT v₁) _ h1
            (Derives.eqTrans _ (varT v₂) _ (of_mem_ce2 mem2_ce2 mem0_ce2) h2)
        have heq_sub0 : Derives tac0Spec
            [subst1 x w (elimF E (eEqF s₁ s₂)), subst1 x w (termGraph E s₁ (varT u₁)),
              subst1 x w (termGraph E s₂ (varT u₂))]
            [(eqF (varT u₁) (varT u₂)).subst (fun v => if v = x then w else varT v)] :=
          subst_d_ce2 (fun v => if v = x then w else varT v) heq_raw
        have hrew : (eqF (varT u₁) (varT u₂)).subst (fun v => if v = x then w else varT v) =
            eqF (varT u₁) (varT u₂) := by rw [subst_eqF]; simp [Term.subst, hu1_x, hu2_x]
        have heq_sub := cast_head_ce2 hrew heq_sub0
        set Γeq : List (L_TAC0.Formula ℕ) :=
          [leF (varT u₂) (boundTerm E (substTerm1 x r s₂)),
            termGraph E (substTerm1 x r s₂) (varT u₂),
            leF (varT u₁) (boundTerm E (substTerm1 x r s₁)),
            termGraph E (substTerm1 x r s₁) (varT u₁),
            termGraph E r w, subst1 x w (elimF E (eEqF s₁ s₂))]
        have hu12 : Derives tac0Spec Γeq [eqF (varT u₁) (varT u₂)] :=
          cut1_ce2 _ (weakL2_ce2 mem4_ce2 mem3_ce2
              (termGraph_subst_mp E s₁ r x w (varT u₁) (by simp [Term.varFinset, hu1_x.symm])))
            (cut1_ce2 _ (weakL2_ce2 mem5_ce2 mem2_ce2
                (termGraph_subst_mp E s₂ r x w (varT u₂) (by simp [Term.varFinset, hu2_x.symm])))
              (weakL3_ce2 mem7_ce2 mem1_ce2 mem0_ce2 heq_sub))
        exact derives_elimF_eqF_intro E (substTerm1 x r s₁) (substTerm1 x r s₂) (varT u₁) (varT u₂)
          (of_mem_ce2 mem3_ce2 mem0_ce2) (of_mem_ce2 mem1_ce2 mem0_ce2) hu12
    | rel R ts =>
      cases R
      have hle : BoundedFormula.rel TacRel.le ts =
        eLeF (unliftTerm (ts 0)) (unliftTerm (ts 1)) := by
        simp only [Relations.formula, Relations.boundedFormula]
        congr 1; funext i; fin_cases i <;> simp [relabel_inl_unliftTerm]
      rw [hle]
      set s₁ := unliftTerm (ts 0)
      set s₂ := unliftTerm (ts 1)
      have hsub : subst1 x r (eLeF s₁ s₂) = eLeF (substTerm1 x r s₁) (substTerm1 x r s₂) := by
        rw [subst1, subst_eLeF_ce2]; rfl
      rw [hsub]
      let u₁ := max (max (max (s₁.varFinset.sup id) (s₂.varFinset.sup id))
        (max (r.varFinset.sup id) (w.varFinset.sup id))) x + 5
      let u₂ := u₁ + 1
      have hu1_s1 : u₁ ∉ s₁.varFinset := fun h => by
        have hle : u₁ ≤ s₁.varFinset.sup id := Finset.le_sup (f := id) h; omega
      have hu1_s2 : u₁ ∉ s₂.varFinset := fun h => by
        have hle : u₁ ≤ s₂.varFinset.sup id := Finset.le_sup (f := id) h; omega
      have hu2_s1 : u₂ ∉ s₁.varFinset := fun h => by
        have hle : u₂ ≤ s₁.varFinset.sup id := Finset.le_sup (f := id) h; omega
      have hu2_s2 : u₂ ∉ s₂.varFinset := fun h => by
        have hle : u₂ ≤ s₂.varFinset.sup id := Finset.le_sup (f := id) h; omega
      have hu1_r : u₁ ∉ r.varFinset := fun h => by
        have hle : u₁ ≤ r.varFinset.sup id := Finset.le_sup (f := id) h; omega
      have hu2_r : u₂ ∉ r.varFinset := fun h => by
        have hle : u₂ ≤ r.varFinset.sup id := Finset.le_sup (f := id) h; omega
      have hu1_w : u₁ ∉ w.varFinset := fun h => by
        have hle : u₁ ≤ w.varFinset.sup id := Finset.le_sup (f := id) h; omega
      have hu2_w : u₂ ∉ w.varFinset := fun h => by
        have hle : u₂ ≤ w.varFinset.sup id := Finset.le_sup (f := id) h; omega
      have hu1_x : u₁ ≠ x := by omega
      have hu2_x : u₂ ≠ x := by omega
      have hu_st : ∀ (u : ℕ) (s : (extTacLang k E.ar).Term ℕ),
          u ∉ s.varFinset → u ∉ r.varFinset → u ∉ (substTerm1 x r s).varFinset := by
        intro u s hus hur hm
        obtain ⟨v, hv, hvu⟩ := Finset.mem_biUnion.mp (varFinset_subst_subset _ _ hm)
        by_cases hvx : v = x
        · subst hvx; simp only [↓reduceIte] at hvu; exact hur hvu
        · simp only [hvx, ↓reduceIte, Term.varFinset, Finset.mem_singleton] at hvu
          exact hus (hvu ▸ hv)
      have hu1_st1 := hu_st u₁ s₁ hu1_s1 hu1_r
      have hu1_st2 := hu_st u₁ s₂ hu1_s2 hu1_r
      have hu2_st1 := hu_st u₂ s₁ hu2_s1 hu2_r
      have hu2_st2 := hu_st u₂ s₂ hu2_s2 hu2_r
      have hintro_sub : ∀ (Γ : List (L_TAC0.Formula ℕ)),
          Derives tac0Spec Γ [subst1 x w (termGraph E s₁ (varT u₁))] →
          Derives tac0Spec Γ [subst1 x w (termGraph E s₂ (varT u₂))] →
          Derives tac0Spec Γ [leF (varT u₁) (varT u₂)] →
          Derives tac0Spec Γ [subst1 x w (elimF E (eLeF s₁ s₂))] := by
        intro Γ h1 h2 h3
        have hraw : Derives tac0Spec
            [termGraph E s₁ (varT u₁), termGraph E s₂ (varT u₂), leF (varT u₁) (varT u₂)]
            [elimF E (eLeF s₁ s₂)] :=
          derives_elimF_leF_intro E s₁ s₂ (varT u₁) (varT u₂)
            (of_mem_ce2 mem0_ce2 mem0_ce2)
            (of_mem_ce2 mem1_ce2 mem0_ce2)
            (of_mem_ce2 mem2_ce2 mem0_ce2)
        have hsub0 : Derives tac0Spec
            [subst1 x w (termGraph E s₁ (varT u₁)), subst1 x w (termGraph E s₂ (varT u₂)),
              (leF (varT u₁) (varT u₂)).subst (fun v => if v = x then w else varT v)]
            [subst1 x w (elimF E (eLeF s₁ s₂))] :=
          subst_d_ce2 (fun v => if v = x then w else varT v) hraw
        have hle_sub : (leF (varT u₁) (varT u₂)).subst (fun v => if v = x then w else varT v) =
            leF (varT u₁) (varT u₂) := by rw [subst_leF]; simp [Term.subst, hu1_x, hu2_x]
        have hsub0' := cast_l2_ce2 hle_sub hsub0
        exact cut1_ce2 _ h1 (cut1_ce2 _ (weakL_sub_ce2 (fun _ h => List.mem_cons_of_mem _ h) h2)
          (cut1_ce2 _ (weakL_sub_ce2
            (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)) h3)
            (weakL3_ce2 mem2_ce2 mem1_ce2 mem0_ce2 hsub0')))
      constructor
      · refine permL_ce2 (List.Perm.swap _ _ _) ?_
        refine derives_elimF_leF_elim E (substTerm1 x r s₁) (substTerm1 x r s₂) u₁ u₂ (by omega)
          hu1_st1 hu1_st2 hu2_st1 hu2_st2
          (fun φ hφ hm => by
            rcases List.mem_singleton.mp hφ with rfl
            rcases Finset.mem_union.mp (termGraph_freeVarFinset E r w hm) with h1 | h2
            · exact hu1_w h1
            · exact hu1_r h2)
          (fun φ hφ hm => by
            rcases List.mem_singleton.mp hφ with rfl
            obtain ⟨v, hv, hvu⟩ := Finset.mem_biUnion.mp (freeVarFinset_subst_subset _ _ hm)
            by_cases hvx : v = x
            · subst hvx; simp only [↓reduceIte] at hvu; exact hu1_w hvu
            · simp only [hvx, ↓reduceIte, Term.varFinset, Finset.mem_singleton] at hvu
              have hfv := elimF_freeVarFinset E (eLeF s₁ s₂) (hvu ▸ hv)
              simp only [Relations.formula, Relations.boundedFormula,
                BoundedFormula.freeVarFinset, Finset.mem_biUnion, Finset.mem_univ, true_and] at hfv
              obtain ⟨l, hl⟩ := hfv; fin_cases l
              · exact hu1_s1 (relabel_varFinsetLeft_subset _ hl)
              · exact hu1_s2 (relabel_varFinsetLeft_subset _ hl))
          (fun φ hφ hm => by
            rcases List.mem_singleton.mp hφ with rfl
            rcases Finset.mem_union.mp (termGraph_freeVarFinset E r w hm) with h1 | h2
            · exact hu2_w h1
            · exact hu2_r h2)
          (fun φ hφ hm => by
            rcases List.mem_singleton.mp hφ with rfl
            obtain ⟨v, hv, hvu⟩ := Finset.mem_biUnion.mp (freeVarFinset_subst_subset _ _ hm)
            by_cases hvx : v = x
            · subst hvx; simp only [↓reduceIte] at hvu; exact hu2_w hvu
            · simp only [hvx, ↓reduceIte, Term.varFinset, Finset.mem_singleton] at hvu
              have hfv := elimF_freeVarFinset E (eLeF s₁ s₂) (hvu ▸ hv)
              simp only [Relations.formula, Relations.boundedFormula,
                BoundedFormula.freeVarFinset, Finset.mem_biUnion, Finset.mem_univ, true_and] at hfv
              obtain ⟨l, hl⟩ := hfv; fin_cases l
              · exact hu2_s1 (relabel_varFinsetLeft_subset _ hl)
              · exact hu2_s2 (relabel_varFinsetLeft_subset _ hl)) ?_
        refine hintro_sub _
          (weakL2_ce2 mem3_ce2 mem0_ce2
            (termGraph_subst_mp E s₁ r x w (varT u₁) (by simp [Term.varFinset, hu1_x.symm])))
          (weakL2_ce2 mem3_ce2 mem1_ce2
            (termGraph_subst_mp E s₂ r x w (varT u₂) (by simp [Term.varFinset, hu2_x.symm])))
          (of_mem_ce2 mem2_ce2 mem0_ce2)
      · refine cut1_ce2 _ (weakL0_ce2 (termGraph_ex E (substTerm1 x r s₁) u₁ hu1_st1)) ?_
        refine exL_ce2 u₁ u₁ _
          (fun φ hφ hm => by
            rcases List.mem_cons.mp hφ with rfl | hφ'
            · rcases Finset.mem_union.mp (termGraph_freeVarFinset E r w hm) with h1 | h2
              · exact hu1_w h1
              · exact hu1_r h2
            · rcases List.mem_singleton.mp hφ' with rfl
              obtain ⟨v, hv, hvu⟩ := Finset.mem_biUnion.mp (freeVarFinset_subst_subset _ _ hm)
              by_cases hvx : v = x
              · subst hvx; simp only [↓reduceIte] at hvu; exact hu1_w hvu
              · simp only [hvx, ↓reduceIte, Term.varFinset, Finset.mem_singleton] at hvu
                have hfv := elimF_freeVarFinset E (eLeF s₁ s₂) (hvu ▸ hv)
                simp only [Relations.formula, Relations.boundedFormula,
                  BoundedFormula.freeVarFinset, Finset.mem_biUnion, Finset.mem_univ,
                    true_and] at hfv
                obtain ⟨l, hl⟩ := hfv; fin_cases l
                · exact hu1_s1 (relabel_varFinsetLeft_subset _ hl)
                · exact hu1_s2 (relabel_varFinsetLeft_subset _ hl))
          (fun φ hφ hm => by
            rcases List.mem_singleton.mp hφ with rfl
            have hfv := elimF_freeVarFinset E (eLeF (substTerm1 x r s₁) (substTerm1 x r s₂)) hm
            simp only [Relations.formula, Relations.boundedFormula,
              BoundedFormula.freeVarFinset, Finset.mem_biUnion, Finset.mem_univ, true_and] at hfv
            obtain ⟨l, hl⟩ := hfv; fin_cases l
            · exact hu1_st1 (relabel_varFinsetLeft_subset _ hl)
            · exact hu1_st2 (relabel_varFinsetLeft_subset _ hl))
          (not_mem_freeVarFinset_exVar u₁ _) ?_
        have hsf1 : subst1 u₁ (varT u₁) (leF (varT u₁) (boundTerm E (substTerm1 x r s₁)) ⊓
            termGraph E (substTerm1 x r s₁) (varT u₁)) =
            leF (varT u₁) (boundTerm E (substTerm1 x r s₁)) ⊓
              termGraph E (substTerm1 x r s₁) (varT u₁) := by
          have hfn : (fun v => if v = u₁ then (varT u₁ : L_TAC0.Term ℕ) else varT v) =
            Term.var := by
            funext v; by_cases hv : v = u₁ <;> simp [hv]
          change BoundedFormula.subst _ _ = _; rw [hfn, formula_subst_var]
        refine cast_l0_ce2 hsf1.symm (andL_ce2 ?_)
        refine cut1_ce2 _ (weakL0_ce2 (termGraph_ex E (substTerm1 x r s₂) u₂ hu2_st2)) ?_
        refine exL_ce2 u₂ u₂ _
          (fun φ hφ hm => by
            rcases List.mem_cons.mp hφ with rfl | hφ'
            · simp only [leF_eq_rel, Relations.formula, Relations.boundedFormula,
              BoundedFormula.freeVarFinset,
                Finset.mem_biUnion, Finset.mem_univ, true_and] at hm
              obtain ⟨l, hl⟩ := hm; fin_cases l
              · have h' : u₂ ∈ (varT u₁).varFinset := relabel_varFinsetLeft_subset _ hl
                simp only [Term.varFinset, Finset.mem_singleton] at h'; omega
              · exact hu2_st1 (boundTerm_varFinset E _ (relabel_varFinsetLeft_subset _ hl))
            · rcases List.mem_cons.mp hφ' with rfl | hφ''
              · rcases Finset.mem_union.mp
                  (termGraph_freeVarFinset E (substTerm1 x r s₁) (varT u₁) hm) with
                    h1 | h2
                · simp only [Term.varFinset, Finset.mem_singleton] at h1; omega
                · exact hu2_st1 h2
              · rcases List.mem_cons.mp hφ'' with rfl | hφ'''
                · rcases Finset.mem_union.mp (termGraph_freeVarFinset E r w hm) with h1 | h2
                  · exact hu2_w h1
                  · exact hu2_r h2
                · rcases List.mem_singleton.mp hφ''' with rfl
                  obtain ⟨v, hv, hvu⟩ := Finset.mem_biUnion.mp (freeVarFinset_subst_subset _ _ hm)
                  by_cases hvx : v = x
                  · subst hvx; simp only [↓reduceIte] at hvu; exact hu2_w hvu
                  · simp only [hvx, ↓reduceIte, Term.varFinset, Finset.mem_singleton] at hvu
                    have hfv := elimF_freeVarFinset E (eLeF s₁ s₂) (hvu ▸ hv)
                    simp only [Relations.formula, Relations.boundedFormula,
                      BoundedFormula.freeVarFinset, Finset.mem_biUnion, Finset.mem_univ,
                        true_and] at hfv
                    obtain ⟨l, hl⟩ := hfv; fin_cases l
                    · exact hu2_s1 (relabel_varFinsetLeft_subset _ hl)
                    · exact hu2_s2 (relabel_varFinsetLeft_subset _ hl))
          (fun φ hφ hm => by
            rcases List.mem_singleton.mp hφ with rfl
            have hfv := elimF_freeVarFinset E (eLeF (substTerm1 x r s₁) (substTerm1 x r s₂)) hm
            simp only [Relations.formula, Relations.boundedFormula,
              BoundedFormula.freeVarFinset, Finset.mem_biUnion, Finset.mem_univ, true_and] at hfv
            obtain ⟨l, hl⟩ := hfv; fin_cases l
            · exact hu2_st1 (relabel_varFinsetLeft_subset _ hl)
            · exact hu2_st2 (relabel_varFinsetLeft_subset _ hl))
          (not_mem_freeVarFinset_exVar u₂ _) ?_
        have hsf2 : subst1 u₂ (varT u₂) (leF (varT u₂) (boundTerm E (substTerm1 x r s₂)) ⊓
            termGraph E (substTerm1 x r s₂) (varT u₂)) =
            leF (varT u₂) (boundTerm E (substTerm1 x r s₂)) ⊓
              termGraph E (substTerm1 x r s₂) (varT u₂) := by
          have hfn : (fun v => if v = u₂ then (varT u₂ : L_TAC0.Term ℕ) else varT v) =
            Term.var := by
            funext v; by_cases hv : v = u₂ <;> simp [hv]
          change BoundedFormula.subst _ _ = _; rw [hfn, formula_subst_var]
        refine cast_l0_ce2 hsf2.symm (andL_ce2 ?_)
        have hle_raw : Derives tac0Spec
            [elimF E (eLeF s₁ s₂), termGraph E s₁ (varT u₁), termGraph E s₂ (varT u₂)]
            [leF (varT u₁) (varT u₂)] := by
          let v₁ := u₂ + 1
          let v₂ := u₂ + 2
          refine derives_elimF_leF_elim E s₁ s₂ v₁ v₂ (by omega)
            (fun h => by have hle : v₁ ≤ s₁.varFinset.sup id := Finset.le_sup (f := id) h; omega)
            (fun h => by have hle : v₁ ≤ s₂.varFinset.sup id := Finset.le_sup (f := id) h; omega)
            (fun h => by have hle : v₂ ≤ s₁.varFinset.sup id := Finset.le_sup (f := id) h; omega)
            (fun h => by have hle : v₂ ≤ s₂.varFinset.sup id := Finset.le_sup (f := id) h; omega)
            (fun φ hφ hm => by
              rcases List.mem_cons.mp hφ with rfl | hφ'
              · rcases Finset.mem_union.mp (termGraph_freeVarFinset E s₁ (varT u₁) hm) with h1 | h2
                · simp only [Term.varFinset, Finset.mem_singleton] at h1; omega
                · have hle : v₁ ≤ s₁.varFinset.sup id := Finset.le_sup (f := id) h2; omega
              · rcases List.mem_singleton.mp hφ' with rfl
                rcases Finset.mem_union.mp (termGraph_freeVarFinset E s₂ (varT u₂) hm) with h1 | h2
                · simp only [Term.varFinset, Finset.mem_singleton] at h1; omega
                · have hle : v₁ ≤ s₂.varFinset.sup id := Finset.le_sup (f := id) h2; omega)
            (fun φ hφ hm => by
              rcases List.mem_singleton.mp hφ with rfl
              simp only [leF_eq_rel, Relations.formula, Relations.boundedFormula,
                BoundedFormula.freeVarFinset,
                Finset.mem_biUnion, Finset.mem_univ, true_and] at hm
              obtain ⟨l, hl⟩ := hm
              fin_cases l
              · have h' : v₁ ∈ (varT u₁).varFinset := relabel_varFinsetLeft_subset _ hl
                simp only [Term.varFinset, Finset.mem_singleton] at h'; omega
              · have h' : v₁ ∈ (varT u₂).varFinset := relabel_varFinsetLeft_subset _ hl
                simp only [Term.varFinset, Finset.mem_singleton] at h'; omega)
            (fun φ hφ hm => by
              rcases List.mem_cons.mp hφ with rfl | hφ'
              · rcases Finset.mem_union.mp (termGraph_freeVarFinset E s₁ (varT u₁) hm) with h1 | h2
                · simp only [Term.varFinset, Finset.mem_singleton] at h1; omega
                · have hle : v₂ ≤ s₁.varFinset.sup id := Finset.le_sup (f := id) h2; omega
              · rcases List.mem_singleton.mp hφ' with rfl
                rcases Finset.mem_union.mp (termGraph_freeVarFinset E s₂ (varT u₂) hm) with h1 | h2
                · simp only [Term.varFinset, Finset.mem_singleton] at h1; omega
                · have hle : v₂ ≤ s₂.varFinset.sup id := Finset.le_sup (f := id) h2; omega)
            (fun φ hφ hm => by
              rcases List.mem_singleton.mp hφ with rfl
              simp only [leF_eq_rel, Relations.formula, Relations.boundedFormula,
                BoundedFormula.freeVarFinset,
                Finset.mem_biUnion, Finset.mem_univ, true_and] at hm
              obtain ⟨l, hl⟩ := hm
              fin_cases l
              · have h' : v₂ ∈ (varT u₁).varFinset := relabel_varFinsetLeft_subset _ hl
                simp only [Term.varFinset, Finset.mem_singleton] at h'; omega
              · have h' : v₂ ∈ (varT u₂).varFinset := relabel_varFinsetLeft_subset _ hl
                simp only [Term.varFinset, Finset.mem_singleton] at h'; omega) ?_
          set Γraw : List (L_TAC0.Formula ℕ) := [termGraph E s₁ (varT v₁),
            termGraph E s₂ (varT v₂), leF (varT v₁) (varT v₂),
            termGraph E s₁ (varT u₁), termGraph E s₂ (varT u₂)]
          have h1 : Derives tac0Spec Γraw [eqF (varT v₁) (varT u₁)] :=
            weakL2_ce2 mem0_ce2 mem3_ce2 (termGraph_uniq E s₁ (varT v₁) (varT u₁))
          have h2 : Derives tac0Spec Γraw [eqF (varT v₂) (varT u₂)] :=
            weakL2_ce2 mem1_ce2 mem4_ce2 (termGraph_uniq E s₂ (varT v₂) (varT u₂))
          have hstep1 : Derives tac0Spec Γraw [leF (varT u₁) (varT v₂)] := by
            have hsf : subst1 v₁ (varT (b := false) v₁) (leF (varT v₁) (varT v₂)) =
                leF (varT v₁) (varT v₂) := by
              rw [subst1, subst_leF]; simp [Term.subst, show v₂ ≠ v₁ by omega]
            have hsub' : subst1 v₁ (varT (b := false) u₁) (leF (varT v₁) (varT v₂)) =
                leF (varT u₁) (varT v₂) := by
              rw [subst1, subst_leF]; simp [Term.subst, show v₂ ≠ v₁ by omega]
            exact cast_head_ce2 hsub' (eqRw1_ce2 v₁ (varT v₁) (varT u₁) (leF (varT v₁) (varT v₂)) h1
              (cast_head_ce2 hsf.symm (of_mem_ce2 mem2_ce2 mem0_ce2)))
          have hsf : subst1 v₂ (varT (b := false) v₂) (leF (varT u₁) (varT v₂)) =
              leF (varT u₁) (varT v₂) := by
            rw [subst1, subst_leF]; simp [Term.subst, show u₁ ≠ v₂ by omega]
          have hsub' : subst1 v₂ (varT (b := false) u₂) (leF (varT u₁) (varT v₂)) =
              leF (varT u₁) (varT u₂) := by
            rw [subst1, subst_leF]; simp [Term.subst, show u₁ ≠ v₂ by omega]
          exact cast_head_ce2 hsub' (eqRw1_ce2 v₂ (varT v₂) (varT u₂) (leF (varT u₁) (varT v₂)) h2
            (cast_head_ce2 hsf.symm hstep1))
        have hle_sub0 : Derives tac0Spec
            [subst1 x w (elimF E (eLeF s₁ s₂)), subst1 x w (termGraph E s₁ (varT u₁)),
              subst1 x w (termGraph E s₂ (varT u₂))]
            [(leF (varT u₁) (varT u₂)).subst (fun v => if v = x then w else varT v)] :=
          subst_d_ce2 (fun v => if v = x then w else varT v) hle_raw
        have hrew : (leF (varT u₁) (varT u₂)).subst (fun v => if v = x then w else varT v) =
            leF (varT u₁) (varT u₂) := by rw [subst_leF]; simp [Term.subst, hu1_x, hu2_x]
        have hle_sub := cast_head_ce2 hrew hle_sub0
        set Γle : List (L_TAC0.Formula ℕ) :=
          [leF (varT u₂) (boundTerm E (substTerm1 x r s₂)),
            termGraph E (substTerm1 x r s₂) (varT u₂),
            leF (varT u₁) (boundTerm E (substTerm1 x r s₁)),
            termGraph E (substTerm1 x r s₁) (varT u₁),
            termGraph E r w, subst1 x w (elimF E (eLeF s₁ s₂))]
        have hu12 : Derives tac0Spec Γle [leF (varT u₁) (varT u₂)] :=
          cut1_ce2 _ (weakL2_ce2 mem4_ce2 mem3_ce2
              (termGraph_subst_mp E s₁ r x w (varT u₁) (by simp [Term.varFinset, hu1_x.symm])))
            (cut1_ce2 _ (weakL2_ce2 mem5_ce2 mem2_ce2
                (termGraph_subst_mp E s₂ r x w (varT u₂) (by simp [Term.varFinset, hu2_x.symm])))
              (weakL3_ce2 mem7_ce2 mem1_ce2 mem0_ce2 hle_sub))
        exact derives_elimF_leF_intro E (substTerm1 x r s₁) (substTerm1 x r s₂) (varT u₁) (varT u₂)
          (of_mem_ce2 mem3_ce2 mem0_ce2) (of_mem_ce2 mem1_ce2 mem0_ce2) hu12
    | imp φ₁ φ₂ =>
      have hd1 : bfDepth φ₁ < d := by simp at hd; omega
      have hd2 : bfDepth φ₂ < d := by simp at hd; omega
      have ih1 := ih _ hd1 φ₁ rfl x r w
      have ih2 := ih _ hd2 φ₂ rfl x r w
      have he1 : elimF E (subst1 x r (φ₁.imp φ₂)) =
          (elimF E (subst1 x r φ₁)).imp (elimF E (subst1 x r φ₂)) := elimF_imp E _ _
      have he2 : subst1 x w (elimF E (φ₁.imp φ₂)) =
          (subst1 x w (elimF E φ₁)).imp (subst1 x w (elimF E φ₂)) := by
        rw [elimF_imp]; rfl
      refine ⟨cast_head_ce2 he2.symm (cast_l1_ce2 he1.symm ?_),
        cast_head_ce2 he1.symm (cast_l1_ce2 he2.symm ?_)⟩
      · refine impR_ce2 _ _ (permL_ce2 ((List.Perm.swap _ _ _).trans
            (List.Perm.cons _ (List.Perm.swap _ _ _))) ?_)
        exact impL_ce2 _ _ (weakR1_ce2 mem0_ce2 (weakL2_ce2 mem1_ce2 mem0_ce2 ih1.2))
          (weakL2_ce2 mem2_ce2 mem0_ce2 ih2.1)
      · refine impR_ce2 _ _ (permL_ce2 ((List.Perm.swap _ _ _).trans
            (List.Perm.cons _ (List.Perm.swap _ _ _))) ?_)
        exact impL_ce2 _ _ (weakR1_ce2 mem0_ce2 (weakL2_ce2 mem1_ce2 mem0_ce2 ih1.1))
          (weakL2_ce2 mem2_ce2 mem0_ce2 ih2.2)
    | all ψ =>
      let σ : ℕ → (extTacLang k E.ar).Term ℕ := fun v => if v = x then r else eVarT v
      set y₁ := (ψ.subst σ).freeVarFinset.sup id + 1
      set y₂ := ψ.freeVarFinset.sup id + 1
      let z := max (max y₁ y₂) (max (max (r.varFinset.sup id) (w.varFinset.sup id)) x) + 1
      have hz_x : z ≠ x := by omega
      have hz_y1 : z ≠ y₁ := by omega
      have hz_y2 : z ≠ y₂ := by omega
      have hz_ψ : z ∉ ψ.freeVarFinset := fun h => by
        have hle : z ≤ ψ.freeVarFinset.sup id := Finset.le_sup (f := id) h; omega
      have hz_ψs : z ∉ (ψ.subst σ).freeVarFinset := fun h => by
        have hle : z ≤ (ψ.subst σ).freeVarFinset.sup id := Finset.le_sup (f := id) h; omega
      have hz_r : z ∉ r.varFinset := fun h => by
        have hle : z ≤ r.varFinset.sup id := Finset.le_sup (f := id) h; omega
      have hz_w : z ∉ w.varFinset := fun h => by
        have hle : z ≤ w.varFinset.sup id := Finset.le_sup (f := id) h; omega
      have hy1_ψs : y₁ ∉ (ψ.subst σ).freeVarFinset := fun h => by
        have hle : y₁ ≤ (ψ.subst σ).freeVarFinset.sup id := Finset.le_sup (f := id) h; omega
      have hy2_ψ : y₂ ∉ ψ.freeVarFinset := fun h => by
        have hle : y₂ ≤ ψ.freeVarFinset.sup id := Finset.le_sup (f := id) h; omega
      have hopen_sub : openAt (m := 0) z (ψ.subst σ) = subst1 x r (openAt (m := 0) z ψ) := by
        rw [openAt_subst z ψ σ (fun v hv => by
          by_cases hvx : v = x
          · subst hvx; simp only [σ, ↓reduceIte]; exact hz_r
          · simp only [σ, hvx, ↓reduceIte, Term.varFinset, Finset.mem_singleton]
            exact fun h => hz_ψ (h ▸ hv)) hz_ψ]
        refine formula_subst_congr fun v _ => ?_
        by_cases hv : v = z
        · subst hv; simp [Function.update, hz_x]
        · simp [Function.update, hv, σ]
      have hsub_all : subst1 x w (allVar y₂ (elimF E (openAt (m := 0) y₂ ψ))) =
          allVar z (subst1 x w (subst1 y₂ (varT z) (elimF E (openAt (m := 0) y₂ ψ)))) := by
        rw [subst1, allVar_subst y₂ z _ (fun v => if v = x then w else varT v) (fun v hv => by
          have hv_ne : v ≠ y₂ := (Finset.mem_erase.mp hv).1
          by_cases hvx : v = x
          · subst hvx; simp only [↓reduceIte]; exact hz_w
          · simp only [hvx, ↓reduceIte, Term.varFinset, Finset.mem_singleton]
            intro h; subst h
            have hm := openAt_freeVarFinset_subset (m := 0) y₂ ψ
              (elimF_freeVarFinset E (openAt (m := 0) y₂ ψ) (Finset.mem_of_mem_erase hv))
            rcases Finset.mem_insert.mp hm with h_eq | h'
            · exact hv_ne h_eq
            · exact hz_ψ h')]
        congr 1
        rw [subst1, subst1, formula_subst_subst]
        refine formula_subst_congr fun v _ => ?_
        by_cases hvy : v = y₂
        · subst hvy; simp [Function.update, Term.subst, hz_x]
        · simp [Function.update, hvy, Term.subst]
      have he1 : elimF E (subst1 x r ψ.all) =
          allVar y₁ (elimF E (openAt (m := 0) y₁ (ψ.subst σ))) := elimF_all E (ψ.subst σ)
      have he2 : subst1 x w (elimF E ψ.all) =
          allVar z (subst1 x w (subst1 y₂ (varT z) (elimF E (openAt (m := 0) y₂ ψ)))) := by
        rw [elimF_all]; exact hsub_all
      have hd1 : bfDepth (openAt (m := 0) y₁ (ψ.subst σ)) < d := by
        simp [bfDepth_openAt (m := 0), bfDepth_subst] at hd ⊢; omega
      have hd2 : bfDepth (openAt (m := 0) z ψ) < d := by
        simp [bfDepth_openAt (m := 0)] at hd ⊢; omega
      have hd3 : bfDepth (openAt (m := 0) y₂ ψ) < d := by
        simp [bfDepth_openAt (m := 0)] at hd ⊢; omega
      have hA0 := ih _ hd1 (openAt (m := 0) y₁ (ψ.subst σ)) rfl y₁ (eVarT z) (varT z)
      have htg_z : termGraph E (eVarT z) (varT z) = eqF (varT z) (varT z) := termGraph_var E z _
      have hA_eq : elimF E (subst1 y₁ (eVarT z) (openAt (m := 0) y₁ (ψ.subst σ))) =
          elimF E (subst1 x r (openAt (m := 0) z ψ)) := by
        rw [subst1_openAt_eq y₁ z (ψ.subst σ) hy1_ψs, hopen_sub]
      have hA1 : Derives tac0Spec [elimF E (subst1 x r (openAt (m := 0) z ψ))]
          [subst1 y₁ (varT z) (elimF E (openAt (m := 0) y₁ (ψ.subst σ)))] :=
        cut1_ce2 (eqF (varT z) (varT z)) (weakL0_ce2 (.eqRefl (T := tac0Spec) _))
          (cast_l1_ce2 hA_eq (cast_l0_ce2 htg_z hA0.1))
      have hA2 : Derives tac0Spec
          [subst1 y₁ (varT z) (elimF E (openAt (m := 0) y₁ (ψ.subst σ)))]
          [elimF E (subst1 x r (openAt (m := 0) z ψ))] :=
        cut1_ce2 (eqF (varT z) (varT z)) (weakL0_ce2 (.eqRefl (T := tac0Spec) _))
          (cast_head_ce2 hA_eq (cast_l0_ce2 htg_z hA0.2))
      have hB := ih _ hd2 (openAt (m := 0) z ψ) rfl x r w
      have hC0 := ih _ hd3 (openAt (m := 0) y₂ ψ) rfl y₂ (eVarT z) (varT z)
      have hC_eq : elimF E (subst1 y₂ (eVarT z) (openAt (m := 0) y₂ ψ)) =
          elimF E (openAt (m := 0) z ψ) := by rw [subst1_openAt_eq y₂ z ψ hy2_ψ]
      have hC1 : Derives tac0Spec [subst1 x w (elimF E (openAt (m := 0) z ψ))]
          [subst1 x w (subst1 y₂ (varT z) (elimF E (openAt (m := 0) y₂ ψ)))] := by
        have h0 : Derives tac0Spec [elimF E (openAt (m := 0) z ψ)]
            [subst1 y₂ (varT z) (elimF E (openAt (m := 0) y₂ ψ))] :=
          cut1_ce2 (eqF (varT z) (varT z)) (weakL0_ce2 (.eqRefl (T := tac0Spec) _))
            (cast_l1_ce2 hC_eq (cast_l0_ce2 htg_z hC0.1))
        exact subst_d_ce2 (fun v => if v = x then w else varT v) h0
      have hC2 : Derives tac0Spec
          [subst1 x w (subst1 y₂ (varT z) (elimF E (openAt (m := 0) y₂ ψ)))]
          [subst1 x w (elimF E (openAt (m := 0) z ψ))] := by
        have h0 : Derives tac0Spec [subst1 y₂ (varT z) (elimF E (openAt (m := 0) y₂ ψ))]
            [elimF E (openAt (m := 0) z ψ)] :=
          cut1_ce2 (eqF (varT z) (varT z)) (weakL0_ce2 (.eqRefl (T := tac0Spec) _))
            (cast_head_ce2 hC_eq (cast_l0_ce2 htg_z hC0.2))
        exact subst_d_ce2 (fun v => if v = x then w else varT v) h0
      have hfresh_rw : FreshForList z [termGraph E r w] := fun φ hφ hm => by
        rcases List.mem_singleton.mp hφ with rfl
        rcases Finset.mem_union.mp (termGraph_freeVarFinset E r w hm) with h1 | h2
        · exact hz_w h1
        · exact hz_r h2
      have hfresh_all1 :
          z ∉ (allVar y₁ (elimF E (openAt (m := 0) y₁ (ψ.subst σ)))).freeVarFinset :=
        fun hm => by
        have hs := Finset.mem_erase.mp (freeVarFinset_allVar_subset y₁ _ hm)
        have ho := openAt_freeVarFinset_subset (m := 0) y₁ (ψ.subst σ)
          (elimF_freeVarFinset E _ hs.2)
        rcases Finset.mem_insert.mp ho with h_eq | h'
        · exact hs.1 h_eq
        · exact hz_ψs h'
      have hsf_z : subst1 z (varT z)
          (subst1 x w (subst1 y₂ (varT z) (elimF E (openAt (m := 0) y₂ ψ)))) =
          subst1 x w (subst1 y₂ (varT z) (elimF E (openAt (m := 0) y₂ ψ))) := by
        have hfn : (fun v => if v = z then (varT z : L_TAC0.Term ℕ) else varT v) = Term.var := by
          funext v; by_cases hv : v = z <;> simp [hv]
        change BoundedFormula.subst _ _ = _; rw [hfn, formula_subst_var]
      refine ⟨cast_head_ce2 he2.symm (cast_l1_ce2 he1.symm ?_),
        cast_head_ce2 he1.symm (cast_l1_ce2 he2.symm ?_)⟩
      · refine allR_ce2 z z _ (fun φ hφ hm => by
            rcases List.mem_cons.mp hφ with rfl | hφ'
            · exact hfresh_rw _ List.mem_cons_self hm
            · rcases List.mem_singleton.mp hφ' with rfl; exact hfresh_all1 hm)
          (fun _ h => nomatch h) (not_mem_freeVarFinset_allVar z _) ?_
        refine cast_head_ce2 hsf_z.symm (permL_ce2 (List.Perm.swap _ _ _)
          (allL_ce2 y₁ (varT z) _ ?_))
        exact cut1_ce2 _ (weakL1_ce2 mem0_ce2 hA2)
          (cut1_ce2 _ (weakL2_ce2 mem2_ce2 mem0_ce2 hB.1) (weakL1_ce2 mem0_ce2 hC1))
      · refine allR_ce2 y₁ z _ (fun φ hφ hm => by
            rcases List.mem_cons.mp hφ with rfl | hφ'
            · exact hfresh_rw _ List.mem_cons_self hm
            · rcases List.mem_singleton.mp hφ' with rfl
              exact not_mem_freeVarFinset_allVar z _ hm)
          (fun _ h => nomatch h) hfresh_all1 ?_
        refine permL_ce2 (List.Perm.swap _ _ _) (allL_ce2 z (varT z) _
          (cast_l0_ce2 hsf_z.symm ?_))
        exact cut1_ce2 _ (weakL1_ce2 mem0_ce2 hC2)
          (cut1_ce2 _ (weakL2_ce2 mem2_ce2 mem0_ce2 hB.2) (weakL1_ce2 mem0_ce2 hA1))

theorem elimF_subst1_var {pm : Option ℕ} {k : ℕ} (E : ExtDefSpec pm k)
    (φ : (extTacLang k E.ar).Formula ℕ) (x y : ℕ) :
    Derives tac0Spec [elimF E (subst1 x (eVarT y) φ)] [subst1 x (varT y) (elimF E φ)] ∧
    Derives tac0Spec [subst1 x (varT y) (elimF E φ)] [elimF E (subst1 x (eVarT y) φ)] := by
  have h := elimF_subst_iff E φ x (eVarT y) (varT y)
  rw [termGraph_var] at h
  exact ⟨cut1_ce2 (eqF (varT y) (varT y)) (weakL0_ce2 (.eqRefl (T := tac0Spec) _)) h.1,
    cut1_ce2 (eqF (varT y) (varT y)) (weakL0_ce2 (.eqRefl (T := tac0Spec) _)) h.2⟩

theorem elimF_subst1_embed {pm : Option ℕ} {k : ℕ} (E : ExtDefSpec pm k)
    (φ : (extTacLang k E.ar).Formula ℕ) (x : ℕ) (s : L_TAC0.Term ℕ) :
    Derives tac0Spec [elimF E (subst1 x (embedT s) φ)] [subst1 x s (elimF E φ)] ∧
    Derives tac0Spec [subst1 x s (elimF E φ)] [elimF E (subst1 x (embedT s) φ)] := by
  have h := elimF_subst_iff E φ x (embedT s) s
  exact ⟨cut1_ce2 _ (weakL0_ce2 (termGraph_embed_self E s)) h.1,
    cut1_ce2 _ (weakL0_ce2 (termGraph_embed_self E s)) h.2⟩

theorem elimF_allVar_iff {pm : Option ℕ} {k : ℕ} (E : ExtDefSpec pm k)
    (x : ℕ) (φ : (extTacLang k E.ar).Formula ℕ) :
    Derives tac0Spec [elimF E (allVar x φ)] [allVar x (elimF E φ)] ∧
    Derives tac0Spec [allVar x (elimF E φ)] [elimF E (allVar x φ)] := by
  rw [allVar_eq_all, elimF_all]
  set y := (bindVar x φ).freeVarFinset.sup id + 1
  rw [openAt_bindVar_eq_subst1]
  -- Pick `z := max y (φ.freeVarFinset.sup id + 1)` so `z` is fresh for both sides.
  let z := max y (φ.freeVarFinset.sup id + 1)
  have hz_φ : z ∉ φ.freeVarFinset := fun h => by
    have hle : z ≤ φ.freeVarFinset.sup id := Finset.le_sup (f := id) h; omega
  have hz_elim : z ∉ (elimF E φ).freeVarFinset := fun h => hz_φ (elimF_freeVarFinset E φ h)
  have hz_all : z ∉ (allVar x (elimF E φ)).freeVarFinset := fun h =>
    hz_elim (Finset.mem_of_mem_erase (freeVarFinset_allVar_subset x _ h))
  have hz_all_y : z ∉ (allVar y (elimF E (subst1 x (eVarT y) φ))).freeVarFinset := fun hm => by
    have hs := Finset.mem_erase.mp (freeVarFinset_allVar_subset y _ hm)
    obtain ⟨v, hv, hvz⟩ := Finset.mem_biUnion.mp
      (freeVarFinset_subst_subset _ _ (elimF_freeVarFinset E _ hs.2))
    by_cases hvx : v = x
    · subst hvx; simp only [↓reduceIte, Term.varFinset, Finset.mem_singleton] at hvz; exact hs.1 hvz
    · simp only [hvx, ↓reduceIte, Term.varFinset, Finset.mem_singleton] at hvz
      exact hz_φ (hvz ▸ hv)
  have hsub_yz' : subst1 y (eVarT z) (subst1 x (eVarT y) φ) = subst1 x (eVarT z) φ := by
    rw [← openAt_bindVar_eq_subst1 x y φ, subst1_openAt_eq y z (bindVar x φ)
      (fun h => by
        have hle : y ≤ (bindVar x φ).freeVarFinset.sup id := Finset.le_sup (f := id) h; omega),
      openAt_bindVar_eq_subst1]
  have h1 := elimF_subst1_var E (subst1 x (eVarT y) φ) y z
  rw [hsub_yz'] at h1
  have h2 := elimF_subst1_var E φ x z
  constructor
  · refine allR_ce2 x z _
      (fun ψ hψ hm => by rcases List.mem_singleton.mp hψ with rfl; exact hz_all_y hm)
      (fun _ h => nomatch h) hz_all ?_
    refine allL_ce2 y (varT z) _ ?_
    exact cut1_ce2 _ h1.2 (weakL1_ce2 mem0_ce2 h2.1)
  · refine allR_ce2 y z _
      (fun ψ hψ hm => by rcases List.mem_singleton.mp hψ with rfl; exact hz_all hm)
      (fun _ h => nomatch h) hz_all_y ?_
    refine allL_ce2 x (varT z) _ ?_
    exact cut1_ce2 _ h2.2 (weakL1_ce2 mem0_ce2 h1.1)

theorem elimF_exVar_iff {pm : Option ℕ} {k : ℕ} (E : ExtDefSpec pm k)
    (x : ℕ) (φ : (extTacLang k E.ar).Formula ℕ) :
    Derives tac0Spec [elimF E (exVar x φ)] [exVar x (elimF E φ)] ∧
    Derives tac0Spec [exVar x (elimF E φ)] [elimF E (exVar x φ)] := by
  have h1 : elimF E (exVar x φ) = (elimF E (allVar x φ.not)).not := elimF_not E _
  have h2 : exVar x (elimF E φ) = (allVar x (elimF E φ).not).not := rfl
  have h := elimF_allVar_iff E x φ.not
  have hnot := elimF_not E φ
  have h' : Derives tac0Spec [elimF E (allVar x φ.not)] [allVar x (elimF E φ).not] ∧
      Derives tac0Spec [allVar x (elimF E φ).not] [elimF E (allVar x φ.not)] :=
    ⟨cast_head_ce2 (by rw [hnot]) h.1, cast_l0_ce2 (by rw [hnot]) h.2⟩
  exact ⟨cast_l0_ce2 h1.symm (cast_head_ce2 h2.symm
      (notR_ce2 (permL_ce2 (List.Perm.swap _ _ _) (notL_ce2 h'.2)))),
    cast_l0_ce2 h2.symm (cast_head_ce2 h1.symm
      (notR_ce2 (permL_ce2 (List.Perm.swap _ _ _) (notL_ce2 h'.1))))⟩

/-- For every base `L_TAC0` formula `φ`, `elimF E (embedF φ)` is provably equivalent to `φ` in
`TAC⁰`. -/
theorem elimF_embed_iff {pm : Option ℕ} {k : ℕ} (E : ExtDefSpec pm k) :
    ∀ (φ : L_TAC0.Formula ℕ),
      Derives tac0Spec [elimF E (embedF φ)] [φ] ∧ Derives tac0Spec [φ] [elimF E (embedF φ)] := by
  intro φ
  generalize hd : bfDepth φ = d
  induction d using Nat.strong_induction_on generalizing φ with
  | _ d ih =>
    cases φ with
    | falsum =>
      change Derives tac0Spec [elimF E ⊥] [⊥] ∧ Derives tac0Spec [⊥] [elimF E ⊥]
      rw [elimF_falsum]; exact ⟨.id ⊥, .id ⊥⟩
    | equal t₁ t₂ =>
      have heq : BoundedFormula.equal t₁ t₂ = eqF (unliftTerm t₁) (unliftTerm t₂) := by
        simp [eqF_eq_equal, Term.equal, Term.bdEqual, relabel_inl_unliftTerm]
      rw [heq, embedF_eqF]
      set s₁ := unliftTerm t₁
      set s₂ := unliftTerm t₂
      let u₁ := max (s₁.varFinset.sup id) (s₂.varFinset.sup id) + 1
      let u₂ := u₁ + 1
      have hu1_1 : u₁ ∉ (embedT (ar := E.ar) s₁).varFinset := by
        rw [embedT_varFinset]; intro h
        have hle : u₁ ≤ s₁.varFinset.sup id := Finset.le_sup (f := id) h; omega
      have hu1_2 : u₁ ∉ (embedT (ar := E.ar) s₂).varFinset := by
        rw [embedT_varFinset]; intro h
        have hle : u₁ ≤ s₂.varFinset.sup id := Finset.le_sup (f := id) h; omega
      have hu2_1 : u₂ ∉ (embedT (ar := E.ar) s₁).varFinset := by
        rw [embedT_varFinset]; intro h
        have hle : u₂ ≤ s₁.varFinset.sup id := Finset.le_sup (f := id) h; omega
      have hu2_2 : u₂ ∉ (embedT (ar := E.ar) s₂).varFinset := by
        rw [embedT_varFinset]; intro h
        have hle : u₂ ≤ s₂.varFinset.sup id := Finset.le_sup (f := id) h; omega
      constructor
      · refine derives_elimF_eqF_elim E (embedT s₁) (embedT s₂) u₁ u₂ (by omega)
          hu1_1 hu1_2 hu2_1 hu2_2 (fun _ h => nomatch h)
          (fun ψ hψ hm => by
            rcases List.mem_singleton.mp hψ with rfl
            simp only [Term.equal, Term.bdEqual, BoundedFormula.freeVarFinset,
              Finset.mem_union] at hm
            rcases hm with h1 | h2
            · have hle : u₁ ≤ s₁.varFinset.sup id :=
                Finset.le_sup (f := id) (relabel_varFinsetLeft_subset _ h1); omega
            · have hle : u₁ ≤ s₂.varFinset.sup id :=
                Finset.le_sup (f := id) (relabel_varFinsetLeft_subset _ h2); omega)
          (fun _ h => nomatch h)
          (fun ψ hψ hm => by
            rcases List.mem_singleton.mp hψ with rfl
            simp only [Term.equal, Term.bdEqual, BoundedFormula.freeVarFinset,
              Finset.mem_union] at hm
            rcases hm with h1 | h2
            · have hle : u₂ ≤ s₁.varFinset.sup id :=
                Finset.le_sup (f := id) (relabel_varFinsetLeft_subset _ h1); omega
            · have hle : u₂ ≤ s₂.varFinset.sup id :=
                Finset.le_sup (f := id) (relabel_varFinsetLeft_subset _ h2); omega) ?_
        set Γem : List (L_TAC0.Formula ℕ) := [termGraph E (embedT s₁) (varT u₁),
          termGraph E (embedT s₂) (varT u₂), eqF (varT u₁) (varT u₂)]
        have h1 : Derives tac0Spec Γem [eqF s₁ (varT u₁)] :=
          cut1_ce2 _ (weakL1_ce2 mem0_ce2 (termGraph_embed_mp E s₁ (varT u₁)))
            (weakL1_ce2 mem0_ce2 (Derives.eqSymm (T := tac0Spec) (Γ := []) (Δ := []) (varT u₁) s₁))
        have h2 : Derives tac0Spec Γem [eqF (varT u₂) s₂] :=
          weakL1_ce2 mem1_ce2 (termGraph_embed_mp E s₂ (varT u₂))
        exact Derives.eqTrans _ (varT u₁) _ h1
          (Derives.eqTrans _ (varT u₂) _ (of_mem_ce2 mem2_ce2 mem0_ce2) h2)
      · exact derives_elimF_eqF_intro E (embedT s₁) (embedT s₂) s₁ s₂
          (weakL0_ce2 (termGraph_embed_self E s₁))
          (weakL0_ce2 (termGraph_embed_self E s₂))
          (of_mem_ce2 List.mem_cons_self List.mem_cons_self)
    | rel R ts =>
      cases R
      have hle : BoundedFormula.rel TacRel.le ts = leF (unliftTerm (ts 0)) (unliftTerm (ts 1)) := by
        simp only [leF_eq_rel, Relations.formula, Relations.boundedFormula]
        congr 1; funext i; fin_cases i <;> simp [relabel_inl_unliftTerm]
      rw [hle, embedF_leF]
      set s₁ := unliftTerm (ts 0)
      set s₂ := unliftTerm (ts 1)
      let u₁ := max (s₁.varFinset.sup id) (s₂.varFinset.sup id) + 1
      let u₂ := u₁ + 1
      have hu1_1 : u₁ ∉ (embedT (ar := E.ar) s₁).varFinset := by
        rw [embedT_varFinset]; intro h
        have hle : u₁ ≤ s₁.varFinset.sup id := Finset.le_sup (f := id) h; omega
      have hu1_2 : u₁ ∉ (embedT (ar := E.ar) s₂).varFinset := by
        rw [embedT_varFinset]; intro h
        have hle : u₁ ≤ s₂.varFinset.sup id := Finset.le_sup (f := id) h; omega
      have hu2_1 : u₂ ∉ (embedT (ar := E.ar) s₁).varFinset := by
        rw [embedT_varFinset]; intro h
        have hle : u₂ ≤ s₁.varFinset.sup id := Finset.le_sup (f := id) h; omega
      have hu2_2 : u₂ ∉ (embedT (ar := E.ar) s₂).varFinset := by
        rw [embedT_varFinset]; intro h
        have hle : u₂ ≤ s₂.varFinset.sup id := Finset.le_sup (f := id) h; omega
      constructor
      · refine derives_elimF_leF_elim E (embedT s₁) (embedT s₂) u₁ u₂ (by omega)
          hu1_1 hu1_2 hu2_1 hu2_2 (fun _ h => nomatch h)
          (fun ψ hψ hm => by
            rcases List.mem_singleton.mp hψ with rfl
            simp only [leF_eq_rel, Relations.formula, Relations.boundedFormula,
              BoundedFormula.freeVarFinset,
              Finset.mem_biUnion, Finset.mem_univ, true_and] at hm
            obtain ⟨l, hl⟩ := hm
            fin_cases l
            · have hle : u₁ ≤ s₁.varFinset.sup id :=
                Finset.le_sup (f := id) (relabel_varFinsetLeft_subset _ hl); omega
            · have hle : u₁ ≤ s₂.varFinset.sup id :=
                Finset.le_sup (f := id) (relabel_varFinsetLeft_subset _ hl); omega)
          (fun _ h => nomatch h)
          (fun ψ hψ hm => by
            rcases List.mem_singleton.mp hψ with rfl
            simp only [leF_eq_rel, Relations.formula, Relations.boundedFormula,
              BoundedFormula.freeVarFinset,
              Finset.mem_biUnion, Finset.mem_univ, true_and] at hm
            obtain ⟨l, hl⟩ := hm
            fin_cases l
            · have hle : u₂ ≤ s₁.varFinset.sup id :=
                Finset.le_sup (f := id) (relabel_varFinsetLeft_subset _ hl); omega
            · have hle : u₂ ≤ s₂.varFinset.sup id :=
                Finset.le_sup (f := id) (relabel_varFinsetLeft_subset _ hl); omega) ?_
        set Γem : List (L_TAC0.Formula ℕ) := [termGraph E (embedT s₁) (varT u₁),
          termGraph E (embedT s₂) (varT u₂), leF (varT u₁) (varT u₂)]
        have h1 : Derives tac0Spec Γem [eqF (varT u₁) s₁] :=
          weakL1_ce2 mem0_ce2 (termGraph_embed_mp E s₁ (varT u₁))
        have h2 : Derives tac0Spec Γem [eqF (varT u₂) s₂] :=
          weakL1_ce2 mem1_ce2 (termGraph_embed_mp E s₂ (varT u₂))
        have hstep1 : Derives tac0Spec Γem [leF s₁ (varT u₂)] := by
          have hsf : subst1 u₁ (varT (b := false) u₁) (leF (varT u₁) (varT u₂)) =
              leF (varT u₁) (varT u₂) := by
            rw [subst1, subst_leF]; simp [Term.subst, show u₂ ≠ u₁ by omega]
          have hsub' : subst1 u₁ s₁ (leF (varT u₁) (varT u₂)) = leF s₁ (varT u₂) := by
            rw [subst1, subst_leF]; simp [Term.subst, show u₂ ≠ u₁ by omega]
          exact cast_head_ce2 hsub' (eqRw1_ce2 u₁ (varT u₁) s₁ (leF (varT u₁) (varT u₂)) h1
            (cast_head_ce2 hsf.symm (of_mem_ce2 mem2_ce2 mem0_ce2)))
        have hsf : subst1 u₂ (varT u₂) (leF s₁ (varT u₂)) = leF s₁ (varT u₂) := by
          rw [subst1, subst_leF]; simp only [Term.subst, ↓reduceIte]
          rw [subst_notMem_ce2 (fun h => by
            have hle : u₂ ≤ s₁.varFinset.sup id := Finset.le_sup (f := id) h; omega)]
        have hsub' : subst1 u₂ s₂ (leF s₁ (varT u₂)) = leF s₁ s₂ := by
          rw [subst1, subst_leF]; simp only [Term.subst, ↓reduceIte]
          rw [subst_notMem_ce2 (fun h => by
            have hle : u₂ ≤ s₁.varFinset.sup id := Finset.le_sup (f := id) h; omega)]
        exact cast_head_ce2 hsub' (eqRw1_ce2 u₂ (varT u₂) s₂ (leF s₁ (varT u₂)) h2
          (cast_head_ce2 hsf.symm hstep1))
      · exact derives_elimF_leF_intro E (embedT s₁) (embedT s₂) s₁ s₂
          (weakL0_ce2 (termGraph_embed_self E s₁))
          (weakL0_ce2 (termGraph_embed_self E s₂))
          (of_mem_ce2 List.mem_cons_self List.mem_cons_self)
    | imp φ₁ φ₂ =>
      have hd1 : bfDepth φ₁ < d := by simp at hd; omega
      have hd2 : bfDepth φ₂ < d := by simp at hd; omega
      have ih1 := ih _ hd1 φ₁ rfl
      have ih2 := ih _ hd2 φ₂ rfl
      have he : elimF E (embedF (φ₁.imp φ₂)) = (elimF E (embedF φ₁)).imp (elimF E (embedF φ₂)) :=
        elimF_imp E _ _
      refine ⟨cast_l0_ce2 he.symm ?_, cast_head_ce2 he.symm ?_⟩
      · refine impR_ce2 _ _ (permL_ce2 (List.Perm.swap _ _ _) ?_)
        exact impL_ce2 _ _ (weakR1_ce2 mem0_ce2 ih1.2) (weakL1_ce2 mem0_ce2 ih2.1)
      · refine impR_ce2 _ _ (permL_ce2 (List.Perm.swap _ _ _) ?_)
        exact impL_ce2 _ _ (weakR1_ce2 mem0_ce2 ih1.1) (weakL1_ce2 mem0_ce2 ih2.2)
    | all ψ =>
      set x := ψ.freeVarFinset.sup id + 1
      have hx_ψ : x ∉ ψ.freeVarFinset := fun h => by
        have hle : x ≤ ψ.freeVarFinset.sup id := Finset.le_sup (f := id) h; omega
      have hψ_eq : ψ.all = allVar x (openAt (m := 0) x ψ) := all_eq_allVar_openAt x ψ hx_ψ
      have hd' : bfDepth (openAt (m := 0) x ψ) < d := by
        simp [bfDepth_openAt (m := 0)] at hd ⊢; omega
      have ih' := ih _ hd' (openAt (m := 0) x ψ) rfl
      rw [hψ_eq, embedF_allVar]
      have hall := elimF_allVar_iff E x (embedF (openAt (m := 0) x ψ))
      have h1 : Derives tac0Spec [allVar x (elimF E (embedF (openAt (m := 0) x ψ)))]
          [allVar x (openAt (m := 0) x ψ)] := by
        refine allR_ce2 x x _ (fun φ hφ hm => by
            rcases List.mem_singleton.mp hφ with rfl; exact not_mem_freeVarFinset_allVar x _ hm)
          (fun _ h => nomatch h) (not_mem_freeVarFinset_allVar x _) ?_
        have hsf : subst1 x (varT x) (openAt (m := 0) x ψ) = openAt (m := 0) x ψ := by
          have hfn : (fun v => if v = x then (varT x : L_TAC0.Term ℕ) else varT v) = Term.var := by
            funext v; by_cases hv : v = x <;> simp [hv]
          change BoundedFormula.subst _ _ = _; rw [hfn, formula_subst_var]
        refine cast_head_ce2 hsf.symm (allL_ce2 x (varT x) _ ?_)
        have hsf2 : subst1 x (varT x) (elimF E (embedF (openAt (m := 0) x ψ))) =
            elimF E (embedF (openAt (m := 0) x ψ)) := by
          have hfn : (fun v => if v = x then (varT x : L_TAC0.Term ℕ) else varT v) = Term.var := by
            funext v; by_cases hv : v = x <;> simp [hv]
          change BoundedFormula.subst _ _ = _; rw [hfn, formula_subst_var]
        exact cast_l0_ce2 hsf2.symm ih'.1
      have h2 : Derives tac0Spec [allVar x (openAt (m := 0) x ψ)]
          [allVar x (elimF E (embedF (openAt (m := 0) x ψ)))] := by
        refine allR_ce2 x x _ (fun φ hφ hm => by
            rcases List.mem_singleton.mp hφ with rfl; exact not_mem_freeVarFinset_allVar x _ hm)
          (fun _ h => nomatch h) (not_mem_freeVarFinset_allVar x _) ?_
        have hsf : subst1 x (varT x) (elimF E (embedF (openAt (m := 0) x ψ))) =
            elimF E (embedF (openAt (m := 0) x ψ)) := by
          have hfn : (fun v => if v = x then (varT x : L_TAC0.Term ℕ) else varT v) = Term.var := by
            funext v; by_cases hv : v = x <;> simp [hv]
          change BoundedFormula.subst _ _ = _; rw [hfn, formula_subst_var]
        refine cast_head_ce2 hsf.symm (allL_ce2 x (varT x) _ ?_)
        have hsf2 : subst1 x (varT x) (openAt (m := 0) x ψ) = openAt (m := 0) x ψ := by
          have hfn : (fun v => if v = x then (varT x : L_TAC0.Term ℕ) else varT v) = Term.var := by
            funext v; by_cases hv : v = x <;> simp [hv]
          change BoundedFormula.subst _ _ = _; rw [hfn, formula_subst_var]
        exact cast_l0_ce2 hsf2.symm ih'.2
      exact ⟨cut1_ce2 _ hall.1 (weakL1_ce2 mem0_ce2 h1),
        cut1_ce2 _ h2 (weakL1_ce2 mem0_ce2 hall.2)⟩

/-- Simultaneous substitution lemma: for any extended formula `φ` and base-derivable `φ` under
arbitrary extended substitution `σ`, eliminate `σ` via fresh graph witnesses. -/
theorem derives_elimF_subst_list {pm : Option ℕ} {k : ℕ} (E : ExtDefSpec pm k)
    (vs : List ℕ) (hnd : vs.Nodup)
    (φ : (extTacLang k E.ar).Formula ℕ) (σ : ℕ → (extTacLang k E.ar).Term ℕ)
    (hsub : ∀ v ∈ φ.freeVarFinset, v ∈ vs ∨ σ v = eVarT v)
    (hbase : ∀ (τ : ℕ → L_TAC0.Term ℕ),
      (∀ v, v ∉ vs → τ v = varT v) →
      Derives tac0Spec [] [elimF E (φ.subst (embedT ∘ τ))]) :
    Derives tac0Spec [] [elimF E (φ.subst σ)] := by
  induction vs generalizing φ σ with
  | nil =>
    have heq : φ.subst σ = φ.subst (embedT ∘ Term.var) := by
      refine formula_subst_congr fun v hv => ?_
      rcases hsub v hv with hm | heq'
      · exact nomatch hm
      · exact heq'
    rw [heq]; exact hbase Term.var (fun _ _ => rfl)
  | cons x xs ih =>
    obtain ⟨hx_not, hxs_nd⟩ := List.nodup_cons.mp hnd
    let u' := max (max (φ.freeVarFinset.sup id)
        ((φ.freeVarFinset.biUnion fun v => (σ v).varFinset).sup id))
      (max (max ((σ x).varFinset.sup id) (xs.foldr max 0)) x) + 1
    have hu'_σx : u' ∉ (σ x).varFinset := fun h => by
      have hle : u' ≤ (σ x).varFinset.sup id := Finset.le_sup (f := id) h; omega
    have hu'_φ : u' ∉ φ.freeVarFinset := fun h => by
      have hle : u' ≤ φ.freeVarFinset.sup id := Finset.le_sup (f := id) h; omega
    have hu'_σv : ∀ v ∈ φ.freeVarFinset, u' ∉ (σ v).varFinset := fun v hv hm => by
      have hmem : u' ∈ φ.freeVarFinset.biUnion fun y => (σ y).varFinset :=
        Finset.mem_biUnion.mpr ⟨v, hv, hm⟩
      have hle : u' ≤ (φ.freeVarFinset.biUnion fun y => (σ y).varFinset).sup id :=
        Finset.le_sup (f := id) hmem
      omega
    have hu'_φs : u' ∉ (φ.subst σ).freeVarFinset := fun hm => by
      obtain ⟨v, hv, hvu⟩ := Finset.mem_biUnion.mp (freeVarFinset_subst_subset _ _ hm)
      exact hu'_σv v hv hvu
    have hu'_x : u' ≠ x := by omega
    have hu'_not_xs : u' ∉ xs := fun hm => by
      have hle : ∀ l : List ℕ, ∀ v ∈ l, v ≤ l.foldr max 0 := by
        intro l; induction l with
        | nil => intro _ h; exact nomatch h
        | cons a t iht =>
          intro v hv; rcases List.mem_cons.mp hv with rfl | ht
          · exact le_max_left _ _
          · exact (iht v ht).trans (le_max_right _ _)
      have := hle xs u' hm; omega
    let φ'' := subst1 x (eVarT u') φ
    let σ'' : ℕ → (extTacLang k E.ar).Term ℕ := fun v => if v = u' then eVarT u' else σ v
    have hcomp' : subst1 u' (σ x) (φ''.subst σ'') = φ.subst σ := by
      simp only [φ'', subst1, formula_subst_subst]
      refine formula_subst_congr fun v hv => ?_
      by_cases hvx : v = x
      · subst hvx; simp [Term.subst, σ'']
      · have hvu : v ≠ u' := fun h => hu'_φ (h ▸ hv)
        simp only [hvx, ↓reduceIte, Term.subst, σ'', hvu]
        exact subst_notMem_ce2 (hu'_σv v hv)
    have hstep : Derives tac0Spec [] [elimF E (φ''.subst σ'')] := by
      refine ih hxs_nd φ'' σ'' (fun v hv => ?_) (fun τ hτ => ?_)
      · obtain ⟨y, hy, hyv⟩ := Finset.mem_biUnion.mp (freeVarFinset_subst_subset _ _ hv)
        by_cases hyx : y = x
        · subst hyx; simp only [↓reduceIte, Term.varFinset, Finset.mem_singleton] at hyv
          subst hyv; exact Or.inr (by simp [σ''])
        · simp only [hyx, ↓reduceIte, Term.varFinset, Finset.mem_singleton] at hyv
          subst hyv
          have hvu : v ≠ u' := fun h => hu'_φ (h ▸ hy)
          rcases hsub v hy with hmem | heq'
          · rcases List.mem_cons.mp hmem with rfl | hxs
            · exact absurd rfl hyx
            · exact Or.inl hxs
          · exact Or.inr (by simp [σ'', hvu, heq'])
      · have hrew : φ''.subst (embedT ∘ τ) =
            φ.subst (embedT ∘ fun v => if v = x then varT u' else τ v) := by
          simp only [φ'', subst1, formula_subst_subst]
          refine formula_subst_congr fun v _ => ?_
          by_cases hvx : v = x
          · subst hvx; simp [Term.subst, hτ u' hu'_not_xs]
          · simp [hvx, Term.subst]
        rw [hrew]
        refine hbase (fun v => if v = x then varT u' else τ v) fun v hv => ?_
        have hvx : v ≠ x := fun h => hv (h ▸ List.mem_cons_self)
        have hxs : v ∉ xs := fun h => hv (List.mem_cons_of_mem _ h)
        simp [hvx, hτ v hxs]
    refine cut1_ce2 _ (termGraph_ex E (σ x) u' hu'_σx) ?_
    refine exL_ce2 u' u' _ (fun _ h => nomatch h)
      (fun ψ hψ hm => by
        rcases List.mem_singleton.mp hψ with rfl
        exact hu'_φs (elimF_freeVarFinset E _ hm))
      (not_mem_freeVarFinset_exVar u' _) ?_
    have hsf : subst1 u' (varT u') (leF (varT u') (boundTerm E (σ x)) ⊓
        termGraph E (σ x) (varT u')) =
        leF (varT u') (boundTerm E (σ x)) ⊓ termGraph E (σ x) (varT u') := by
      have hfn : (fun v => if v = u' then (varT u' : L_TAC0.Term ℕ) else varT v) = Term.var := by
        funext v; by_cases hv : v = u' <;> simp [hv]
      change BoundedFormula.subst _ _ = _; rw [hfn, formula_subst_var]
    refine cast_l0_ce2 hsf.symm (andL_ce2 ?_)
    have hsubst_self : subst1 u' (varT u') (elimF E (φ''.subst σ'')) = elimF E (φ''.subst σ'') := by
      have hfn : (fun v => if v = u' then (varT u' : L_TAC0.Term ℕ) else varT v) = Term.var := by
        funext v; by_cases hv : v = u' <;> simp [hv]
      change BoundedFormula.subst _ _ = _; rw [hfn, formula_subst_var]
    have hmain : Derives tac0Spec [termGraph E (σ x) (varT u'), elimF E (φ''.subst σ'')]
        [elimF E (φ.subst σ)] :=
      cast_head_ce2 (congrArg (elimF E) hcomp') (cast_l1_ce2 hsubst_self
        (elimF_subst_iff E (φ''.subst σ'') u' (σ x) (varT u')).2)
    exact cut1_ce2 (elimF E (φ''.subst σ'')) (weakL0_ce2 hstep)
      (weakL2_ce2 mem2_ce2 mem0_ce2 hmain)

end

end Papers.arxiv_2605_23805
