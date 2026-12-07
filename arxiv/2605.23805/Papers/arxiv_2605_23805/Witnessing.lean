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


public import Papers.arxiv_2605_23805.WitnessingBase
import Papers.arxiv_2605_23805.WitnessingSoundHelpers
import Papers.arxiv_2605_23805.WitnessingReprHelpers
import Mathlib.ModelTheory.Complexity
import Mathlib.Tactic.Linarith

/-!
# Soundness, `esb`-Representability, and Witnessing (`arXiv:2605.23805`, Sec. 4)

Combines `WitnessingBase`, `WitnessingSoundHelpers`, and `WitnessingReprHelpers` to establish
simultaneous universal-model soundness and `esb`-representability for any `TAC⁰`-family theory,
yielding `esbDefinable_mem_odeAlg` and `epSigma1b_witness_multi` (`lemma:TACFAC`).
-/

namespace Papers.arxiv_2605_23805

open FirstOrder FirstOrder.Language

private theorem algNatStruct_funMap {S : ExtraSchema} {k : ℕ} (f : (algLang S).Functions k)
    (v : Fin k → ℕ) :
    @Structure.funMap (algLang S) ℕ (algNatStruct S) k f v = f.1 v := rfl

private theorem algNatStruct_relMap {S : ExtraSchema} (v : Fin 2 → ℕ) :
    @Structure.RelMap (algLang S) ℕ (algNatStruct S) 2 TacRel.le v ↔ (v 0 ≤ v 1) :=
  Iff.rfl

private theorem embedTacLang_reduct_nat {b : Bool} {nMod : ℕ} {S : ExtraSchema}
    (hc : b = true → InODEAlg noOracles S (fun x : Fin 1 → ℕ => cmodn nMod (x 0) (x 0))) :
    @LHom.reduct _ _ (embedTacLang b nMod hc) ℕ (algNatStruct S) = tacNatStruct b nMod := by
  let _ := algNatStruct S
  change FirstOrder.Language.Structure.mk _ _ = FirstOrder.Language.Structure.mk _ _
  congr 1
  · funext k f x; cases f <;> rfl
  · funext k r x; cases r; rfl

private theorem realize_vec2 {L : FirstOrder.Language} {M α : Type*} [L.Structure M]
    (v : α → M) (t₁ t₂ : L.Term α) :
    (fun i : Fin 2 => (![t₁, t₂] i).realize v) = ![t₁.realize v, t₂.realize v] := by
  funext i; fin_cases i <;> rfl

private theorem realize_elim0 {L : FirstOrder.Language} {M α : Type*} [L.Structure M]
    (v : α → M) :
    (fun i : Fin 0 => (Fin.elim0 i : L.Term α).realize v) = Fin.elim0 := by
  funext i; exact Fin.elim0 i

private theorem freeVarFinset_inf {L : FirstOrder.Language} {k : ℕ}
    (φ ψ : L.BoundedFormula ℕ k) :
    (φ ⊓ ψ).freeVarFinset = φ.freeVarFinset ∪ ψ.freeVarFinset := by
  change ((φ.imp ψ.not).not).freeVarFinset = _
  simp [BoundedFormula.freeVarFinset]

private theorem term_varFinset_relabel_inl {L : FirstOrder.Language}
    (u : L.Term ℕ) (v : ℕ) (hv : v ∈ u.varFinset) :
    v ∈ (u.relabel (Sum.inl : ℕ → ℕ ⊕ Fin 0)).varFinsetLeft := by
  induction u with
  | var y =>
    simp only [Term.varFinset, Finset.mem_singleton] at hv
    subst hv; simp [Term.relabel, Term.varFinsetLeft]
  | func f ts ih =>
    simp only [Term.varFinset, Term.relabel, Term.varFinsetLeft, Finset.mem_biUnion,
      Finset.mem_univ, true_and] at hv ⊢
    obtain ⟨i, hi⟩ := hv; exact ⟨i, ih i hi⟩

private theorem cmodAx_sound_helper {T : TheorySpec} {nMod : ℕ} {S : ExtraSchema}
    (hC : TheoryCompat T nMod S) (hT : T.hasCmod = true) (n : ℕ) (hn : T.cmodMod = some n)
    (φ : L_TACn.Formula ℕ) (hφ : φ ∈ cmodAxioms n) (σ : ℕ → L_TACn.Term ℕ)
    (M : Type) [(algLang S).Structure M] [M ⊨ universalTheory S] (ρ : ℕ → M) :
    ∃ ψ ∈ [hT ▸ φ.subst σ], tacRealizeIn hC.cmod_mem M ψ ρ := by
  cases T with | mk hc cm pm ex =>
  dsimp at hT; subst hT
  obtain ⟨rfl, hn1⟩ := hC.cmod_mod n hn
  refine ⟨φ.subst σ, List.mem_cons_self, ?_⟩
  let _ := (embedTacLang true n hC.cmod_mem).reduct M
  rw [tacRealizeIn_iff_realize, Formula.Realize, BoundedFormula.realize_subst]
  have hQF : φ.IsQF := by
    simp only [cmodAxioms_eq_list, List.mem_cons, List.not_mem_nil, or_false] at hφ
    rcases hφ with rfl | rfl | rfl
    all_goals
      repeat first
        | exact .falsum
        | exact (BoundedFormula.IsAtomic.equal _ _).isQF
        | exact (BoundedFormula.IsAtomic.rel _ _).isQF
        | refine BoundedFormula.IsQF.imp ?_ ?_
  exact tacQF_valid_in_model hC.cmod_mem hQF (cmodAxiom_realize_nat hn1 hφ) M
    (fun a => (σ a).realize ρ)

public section

mutual

/-- Simultaneous soundness of `Derives T` in every nonempty model of `universalTheory S`. -/
theorem derives_sound_universal {T : TheorySpec} {nMod : ℕ} {S : ExtraSchema}
    (hC : TheoryCompat T nMod S) {Γ Δ : List ((tacLang T.hasCmod).Formula ℕ)}
    (hd : Derives T Γ Δ) :
    ∀ (M : Type) [(algLang S).Structure M] [M ⊨ universalTheory S] [Nonempty M] (ρ : ℕ → M),
      (∀ φ ∈ Γ, tacRealizeIn hC.cmod_mem M φ ρ) →
      ∃ ψ ∈ Δ, tacRealizeIn hC.cmod_mem M ψ ρ :=
  match hd with
  | .id φ => fun M _ _ _ ρ hΓ => ⟨φ, List.mem_cons_self, hΓ φ List.mem_cons_self⟩
  | .weakL _ h => fun M _ _ _ ρ hΓ =>
    derives_sound_universal hC h M ρ (fun ψ hψ => hΓ ψ (List.mem_cons_of_mem _ hψ))
  | .weakR _ h => fun M _ _ _ ρ hΓ => by
    obtain ⟨ψ, hψm, hψr⟩ := derives_sound_universal hC h M ρ hΓ
    exact ⟨ψ, List.mem_cons_of_mem _ hψm, hψr⟩
  | .contrL _ h => fun M _ _ _ ρ hΓ =>
    derives_sound_universal hC h M ρ fun ψ hψ => by
      rcases List.mem_cons.mp hψ with hψeq | hψ'
      · rw [hψeq]; exact hΓ _ List.mem_cons_self
      · exact hΓ ψ hψ'
  | .contrR _ h => fun M _ _ _ ρ hΓ => by
    obtain ⟨ψ, hψm, hψr⟩ := derives_sound_universal hC h M ρ hΓ
    rcases List.mem_cons.mp hψm with hψeq | hψ'
    · rw [hψeq] at hψr; exact ⟨_, List.mem_cons_self, hψr⟩
    · exact ⟨ψ, hψ', hψr⟩
  | .permL hp h => fun M _ _ _ ρ hΓ =>
    derives_sound_universal hC h M ρ (fun ψ hψ => hΓ ψ (hp.subset hψ))
  | .permR hp h => fun M _ _ _ ρ hΓ => by
    obtain ⟨ψ, hψm, hψr⟩ := derives_sound_universal hC h M ρ hΓ
    exact ⟨ψ, hp.subset hψm, hψr⟩
  | .cut _ h1 h2 => fun M _ _ _ ρ hΓ => by
    obtain ⟨ψ, hψm, hψr⟩ := derives_sound_universal hC h1 M ρ hΓ
    rcases List.mem_cons.mp hψm with hψeq | hψ'
    · refine derives_sound_universal hC h2 M ρ fun χ hχ => ?_
      rcases List.mem_cons.mp hχ with hχeq | hχ'
      · rw [hχeq, ← hψeq]; exact hψr
      · exact hΓ χ hχ'
    · exact ⟨ψ, hψ', hψr⟩
  | .botL => fun M _ _ _ ρ hΓ => False.elim (hΓ ⊥ List.mem_cons_self)
  | .impL φ ψ h1 h2 => fun M _ _ _ ρ hΓ => by
    have himp : tacRealizeIn hC.cmod_mem M φ ρ → tacRealizeIn hC.cmod_mem M ψ ρ :=
      hΓ (φ.imp ψ) List.mem_cons_self
    obtain ⟨χ, hχm, hχr⟩ :=
      derives_sound_universal hC h1 M ρ (fun θ hθ => hΓ θ (List.mem_cons_of_mem _ hθ))
    rcases List.mem_cons.mp hχm with hχeq | hχ'
    · refine derives_sound_universal hC h2 M ρ fun θ hθ => ?_
      rcases List.mem_cons.mp hθ with hθeq | hθ'
      · rw [hθeq]; exact himp (hχeq ▸ hχr)
      · exact hΓ θ (List.mem_cons_of_mem _ hθ')
    · exact ⟨χ, hχ', hχr⟩
  | .impR φ ψ h => fun M _ _ _ ρ hΓ => by
    by_cases hφ : tacRealizeIn hC.cmod_mem M φ ρ
    · obtain ⟨χ, hχm, hχr⟩ := derives_sound_universal hC h M ρ fun θ hθ => by
        rcases List.mem_cons.mp hθ with hθeq | hθ'
        · rw [hθeq]; exact hφ
        · exact hΓ θ hθ'
      rcases List.mem_cons.mp hχm with hχeq | hχ'
      · exact ⟨φ.imp ψ, List.mem_cons_self, fun _ => hχeq ▸ hχr⟩
      · exact ⟨χ, List.mem_cons_of_mem _ hχ', hχr⟩
    · exact ⟨φ.imp ψ, List.mem_cons_self, fun h => False.elim (hφ h)⟩
  | .allL x t φ h => fun M _ _ _ ρ hΓ => by
    have hall : ∀ a : M, tacRealizeIn hC.cmod_mem M φ (Function.update ρ x a) := by
      let _ := (embedTacLang T.hasCmod nMod hC.cmod_mem).reduct M
      exact (realize_allVar x φ ρ).mp (hΓ (allVar x φ) List.mem_cons_self)
    refine derives_sound_universal hC h M ρ fun θ hθ => ?_
    rcases List.mem_cons.mp hθ with hθeq | hθ'
    · rw [hθeq]
      let _ := (embedTacLang T.hasCmod nMod hC.cmod_mem).reduct M
      exact (realize_subst1 x t φ ρ).mpr (hall (t.realize ρ))
    · exact hΓ θ (List.mem_cons_of_mem _ hθ')
  | .allR x a φ hΓf hΔf hφf h => fun M _ _ _ ρ hΓ => by
    by_contra hnone
    push Not at hnone
    have hnotAll : ¬ tacRealizeIn hC.cmod_mem M (allVar x φ) ρ :=
      hnone (allVar x φ) List.mem_cons_self
    let _ := (embedTacLang T.hasCmod nMod hC.cmod_mem).reduct M
    rw [tacRealizeIn_iff_realize, realize_allVar] at hnotAll
    push Not at hnotAll
    obtain ⟨val, hval⟩ := hnotAll
    have hΓ' : ∀ θ ∈ _, tacRealizeIn hC.cmod_mem M θ (Function.update ρ a val) := fun θ hθ =>
      (formula_realize_congr fun y hy => by
        have hya : y ≠ a := fun heq => hΓf θ hθ (heq ▸ hy)
        simp [Function.update, hya]).mpr (hΓ θ hθ)
    obtain ⟨χ, hχm, hχr⟩ := derives_sound_universal hC h M (Function.update ρ a val) hΓ'
    rcases List.mem_cons.mp hχm with hχeq | hχ'
    · apply hval
      rw [hχeq] at hχr
      rw [tacRealizeIn_iff_realize, realize_subst1] at hχr
      refine (formula_realize_congr ?_).mp hχr
      intro y hy
      by_cases hyx : y = x
      · subst hyx; simp [Function.update]
      · have hya : y ≠ a := fun heq => by
          subst heq
          exact hφf (by
            simpa [allVar_eq_all, BoundedFormula.freeVarFinset] using
              mem_freeVarFinset_bindVar_of_ne hyx hy)
        simp [Function.update, hyx, hya]
    · apply hnone χ (List.mem_cons_of_mem _ hχ')
      exact (formula_realize_congr fun y hy => by
        have hya : y ≠ a := fun heq => hΔf χ hχ' (heq ▸ hy)
        simp [Function.update, hya]).mp hχr
  | .eqRefl t => fun M _ _ _ ρ _ => ⟨eqF t t, List.mem_cons_self, rfl⟩
  | .eqSubst x t₁ t₂ φ => fun M _ _ _ ρ hΓ => by
    refine ⟨subst1 x t₂ φ, List.mem_cons_self, ?_⟩
    let _ := (embedTacLang T.hasCmod nMod hC.cmod_mem).reduct M
    have heq : t₁.realize ρ = t₂.realize ρ := by
      simpa [tacRealizeIn_iff_realize, eqF_eq_equal] using hΓ (eqF t₁ t₂) List.mem_cons_self
    have h1 := (realize_subst1 x t₁ φ ρ).mp (hΓ (subst1 x t₁ φ)
      (List.mem_cons_of_mem _ List.mem_cons_self))
    rw [heq] at h1
    exact (realize_subst1 x t₂ φ ρ).mpr h1
  | .basicAx φ hφ σ => fun M _ _ _ ρ _ => by
    refine ⟨φ.subst σ, List.mem_cons_self, ?_⟩
    let _ := (embedTacLang T.hasCmod nMod hC.cmod_mem).reduct M
    rw [tacRealizeIn_iff_realize, Formula.Realize, BoundedFormula.realize_subst]
    have hQF : φ.IsQF := by
      simp only [basicAxiomList_eq_axioms, List.mem_cons, List.not_mem_nil, or_false] at hφ
      rcases hφ with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        repeat first
          | exact .falsum
          | exact (BoundedFormula.IsAtomic.equal _ _).isQF
          | exact (BoundedFormula.IsAtomic.rel _ _).isQF
          | refine BoundedFormula.IsQF.imp ?_ ?_
    exact tacQF_valid_in_model hC.cmod_mem hQF (basicAxiom_realize_nat hφ) M
      (fun a => (σ a).realize ρ)
  | .bitExt σ => fun M _ _ _ ρ _ => bitExt_sound_helper hC σ M ρ
  | .bitComp y i s A hyi hys his hyA hA => fun M _ _ _ ρ _ =>
    bitComp_sound_helper hC y i s A hyi hys his hyA
      (fun p hp => esb_repr_universal_aux hC hA p hp) M ρ
  | .cmodAx hT n hn φ hφ σ => fun M _ _ _ ρ _ =>
    cmodAx_sound_helper hC hT n hn φ hφ σ M ρ
  | .extraAx φ hφ σ => fun M _ _ _ ρ _ => by
    refine ⟨φ.subst σ, List.mem_cons_self, ?_⟩
    let _ := (embedTacLang T.hasCmod nMod hC.cmod_mem).reduct M
    rw [tacRealizeIn_iff_realize, Formula.Realize, BoundedFormula.realize_subst]
    exact hC.extra_valid φ hφ M (fun a => (σ a).realize ρ)
  | .esbLIND a t A hA hΓf hΔf hstep => fun M _ _ _ ρ hΓ =>
    esbLIND_sound_helper hC a t A hΓf hΔf
      (fun p hp => esb_repr_universal_aux hC hA p hp)
      (fun N _ _ _ τ hτ => derives_sound_universal hC hstep N τ hτ) M ρ hΓ
  | .nPIND _ _ hn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    False.elim (by rw [hC.no_pind] at hn; cases hn)
termination_by structural hd

/-- Internal mutual companion for `esb`-representability with `hφ` as the structural argument. -/
private theorem esb_repr_universal_aux {T : TheorySpec} {nMod : ℕ} {S : ExtraSchema}
    (hC : TheoryCompat T nMod S) {φ : (tacLang T.hasCmod).Formula ℕ} (hφ : IsEsb T φ) :
    ∀ (p : ℕ), (∀ v ∈ φ.freeVarFinset, v < p) →
      ∃ (f : (Fin p → ℕ) → ℕ) (hf : InODEAlg noOracles S f), (∀ x, f x ≤ 1) ∧
        ∀ (M : Type) [(algLang S).Structure M] [M ⊨ universalTheory S] [Nonempty M] (ρ : ℕ → M),
          tacRealizeIn hC.cmod_mem M φ ρ ↔
            Structure.funMap (L := algLang S) ⟨f, hf⟩ (fun i : Fin p => ρ i.val) =
            Structure.funMap (L := algLang S) (algOneSym S) Fin.elim0 :=
  match hφ with
  | .falsum => fun p _ => by
    refine ⟨fun _ => 0, InODEAlg.zero p, fun _ => Nat.zero_le 1, fun M _ _ _ ρ => ?_⟩
    have h01 : Structure.funMap (L := algLang S) ⟨fun _ : Fin p → ℕ => 0, InODEAlg.zero p⟩
        (fun i : Fin p => ρ i.val) ≠ Structure.funMap (L := algLang S) (algOneSym S) Fin.elim0 := by
      have hM := qf_valid_in_model
        (φ := (Term.equal (Term.func (L := algLang S) ⟨fun _ : Fin p → ℕ => 0, InODEAlg.zero p⟩
          Term.var) (Term.func (L := algLang S) (algOneSym S) Fin.elim0)).not)
        (BoundedFormula.IsAtomic.equal _ _).isQF.not
        (fun _ => by
          dsimp only
          simp only [Formula.realize_not, Formula.realize_equal, Term.realize_func,
            Term.realize_var, realize_elim0, algNatStruct_funMap, algOneSym_eq_mk]
          decide) M (fun i : Fin p => ρ i.val)
      simp only [Formula.realize_not, Formula.realize_equal, Term.realize_func, Term.realize_var,
        realize_elim0] at hM
      exact hM
    simp [tacRealizeIn_iff_realize, h01]
  | .equal t₁ t₂ => fun p hp => by
    have hp1 : ∀ v ∈ t₁.varFinset, v < p := fun v hv => hp v (by
      change v ∈ (t₁.relabel (Sum.inl : ℕ → ℕ ⊕ Fin 0)).varFinsetLeft ∪
        (t₂.relabel (Sum.inl : ℕ → ℕ ⊕ Fin 0)).varFinsetLeft
      exact Finset.mem_union_left _ (term_varFinset_relabel_inl t₁ v hv))
    have hp2 : ∀ v ∈ t₂.varFinset, v < p := fun v hv => hp v (by
      change v ∈ (t₁.relabel (Sum.inl : ℕ → ℕ ⊕ Fin 0)).varFinsetLeft ∪
        (t₂.relabel (Sum.inl : ℕ → ℕ ⊕ Fin 0)).varFinsetLeft
      exact Finset.mem_union_right _ (term_varFinset_relabel_inl t₂ v hv))
    let f₁ := tacTermFun nMod p t₁
    let f₂ := tacTermFun nMod p t₂
    have hf₁ := tacTermFun_mem_odeAlg hC.cmod_mem p t₁
    have hf₂ := tacTermFun_mem_odeAlg hC.cmod_mem p t₂
    let f : (Fin p → ℕ) → ℕ := fun x => if f₁ x = f₂ x then 1 else 0
    have hf : InODEAlg noOracles S f := InODEAlg.eqInd hf₁ hf₂
    refine ⟨f, hf, fun x => by simp only [f]; split_ifs <;> omega, fun M _ _ _ ρ => ?_⟩
    have h1 := tacTermIn_eq_algFun hC.cmod_mem M t₁ hp1 ρ
    have h2 := tacTermIn_eq_algFun hC.cmod_mem M t₂ hp2 ρ
    have hM := qf_valid_in_model
      (φ := (Term.equal (Term.func (L := algLang S) ⟨f₁, hf₁⟩ Term.var)
          (Term.func (L := algLang S) ⟨f₂, hf₂⟩ Term.var)).iff
        (Term.equal (Term.func (L := algLang S) ⟨f, hf⟩ Term.var)
          (Term.func (L := algLang S) (algOneSym S) Fin.elim0)))
      (BoundedFormula.IsQF.inf
        (BoundedFormula.IsQF.imp (BoundedFormula.IsAtomic.equal _ _).isQF
          (BoundedFormula.IsAtomic.equal _ _).isQF)
        (BoundedFormula.IsQF.imp (BoundedFormula.IsAtomic.equal _ _).isQF
          (BoundedFormula.IsAtomic.equal _ _).isQF))
      (fun x => by
        dsimp only
        simp only [f, Formula.realize_iff, Formula.realize_equal, Term.realize_func,
          Term.realize_var, realize_elim0, algNatStruct_funMap, algOneSym_eq_mk]
        split_ifs <;> simp_all) M (fun i : Fin p => ρ i.val)
    simp only [Formula.realize_iff, Formula.realize_equal, Term.realize_func, Term.realize_var,
      realize_elim0] at hM
    rw [← h1, ← h2] at hM
    simpa [tacRealizeIn_iff_realize, eqF_eq_equal, tacTermIn_eq_realize] using hM
  | .le t₁ t₂ => fun p hp => by
    have hp1 : ∀ v ∈ t₁.varFinset, v < p := fun v hv => hp v (by
      simp only [leF_eq_rel, Relations.formula, Relations.boundedFormula,
        BoundedFormula.freeVarFinset,
        Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨0, term_varFinset_relabel_inl t₁ v hv⟩)
    have hp2 : ∀ v ∈ t₂.varFinset, v < p := fun v hv => hp v (by
      simp only [leF_eq_rel, Relations.formula, Relations.boundedFormula,
        BoundedFormula.freeVarFinset,
        Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨1, term_varFinset_relabel_inl t₂ v hv⟩)
    let f₁ := tacTermFun nMod p t₁
    let f₂ := tacTermFun nMod p t₂
    have hf₁ := tacTermFun_mem_odeAlg hC.cmod_mem p t₁
    have hf₂ := tacTermFun_mem_odeAlg hC.cmod_mem p t₂
    let f : (Fin p → ℕ) → ℕ := fun x => if f₁ x ≤ f₂ x then 1 else 0
    have hf : InODEAlg noOracles S f := InODEAlg.leInd hf₁ hf₂
    refine ⟨f, hf, fun x => by simp only [f]; split_ifs <;> omega, fun M _ _ _ ρ => ?_⟩
    have h1 := tacTermIn_eq_algFun hC.cmod_mem M t₁ hp1 ρ
    have h2 := tacTermIn_eq_algFun hC.cmod_mem M t₂ hp2 ρ
    have hM := qf_valid_in_model
      (φ := (Relations.formula (L := algLang S) TacRel.le
          ![Term.func (L := algLang S) ⟨f₁, hf₁⟩ Term.var,
            Term.func (L := algLang S) ⟨f₂, hf₂⟩ Term.var]).iff
        (Term.equal (Term.func (L := algLang S) ⟨f, hf⟩ Term.var)
          (Term.func (L := algLang S) (algOneSym S) Fin.elim0)))
      (BoundedFormula.IsQF.inf
        (BoundedFormula.IsQF.imp (BoundedFormula.IsAtomic.rel _ _).isQF
          (BoundedFormula.IsAtomic.equal _ _).isQF)
        (BoundedFormula.IsQF.imp (BoundedFormula.IsAtomic.equal _ _).isQF
          (BoundedFormula.IsAtomic.rel _ _).isQF))
      (fun x => by
        dsimp only
        simp only [f, Formula.realize_iff, Formula.realize_rel, Formula.realize_equal,
          Term.realize_func, Term.realize_var, realize_vec2, realize_elim0,
          algNatStruct_funMap, algNatStruct_relMap, algOneSym_eq_mk,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        split_ifs <;> simp_all) M (fun i : Fin p => ρ i.val)
    simp only [Formula.realize_iff, Formula.realize_rel, Formula.realize_equal,
      Term.realize_func, Term.realize_var, realize_vec2, realize_elim0] at hM
    let _ := (embedTacLang T.hasCmod nMod hC.cmod_mem).reduct M
    have hvec : (fun i : Fin 2 => (![t₁, t₂] i).realize ρ) =
        ![Structure.funMap (L := algLang S) ⟨f₁, hf₁⟩ (fun i : Fin p => ρ i.val),
          Structure.funMap (L := algLang S) ⟨f₂, hf₂⟩ (fun i : Fin p => ρ i.val)] := by
      funext i; fin_cases i
      · exact h1
      · exact h2
    rw [tacRealizeIn_iff_realize, leF_eq_rel, Formula.realize_rel]
    change Structure.RelMap (L := algLang S) TacRel.le
      (fun i : Fin 2 => (![t₁, t₂] i).realize ρ) ↔ _
    rw [hvec]; exact hM
  | .imp h₁ h₂ => fun p hp => by
    obtain ⟨f₁, hf₁, _, hr₁⟩ := esb_repr_universal_aux hC h₁ p
      (fun v hv => hp v (Finset.mem_union_left _ hv))
    obtain ⟨f₂, hf₂, _, hr₂⟩ := esb_repr_universal_aux hC h₂ p
      (fun v hv => hp v (Finset.mem_union_right _ hv))
    let f : (Fin p → ℕ) → ℕ := fun x => if f₁ x = 1 → f₂ x = 1 then 1 else 0
    have hf : InODEAlg noOracles S f := by
      have h := (InODEAlg.eqInd hf₁ (InODEAlg.one p)).cosg.orBool
        (InODEAlg.eqInd hf₂ (InODEAlg.one p))
      convert h using 1
      funext x; simp only [f]; by_cases h1 : f₁ x = 1 <;> by_cases h2 : f₂ x = 1 <;>
        simp [h1, h2, cosgNat_eq_sub, sgNat_eq_ite]
    refine ⟨f, hf, fun x => by simp only [f]; split_ifs <;> omega, fun M _ _ _ ρ => ?_⟩
    have hM := qf_valid_in_model
      (φ := ((Term.equal (Term.func (L := algLang S) ⟨f₁, hf₁⟩ Term.var)
            (Term.func (L := algLang S) (algOneSym S) Fin.elim0)).imp
          (Term.equal (Term.func (L := algLang S) ⟨f₂, hf₂⟩ Term.var)
            (Term.func (L := algLang S) (algOneSym S) Fin.elim0))).iff
        (Term.equal (Term.func (L := algLang S) ⟨f, hf⟩ Term.var)
          (Term.func (L := algLang S) (algOneSym S) Fin.elim0)))
      (BoundedFormula.IsQF.inf
        (BoundedFormula.IsQF.imp
          (BoundedFormula.IsQF.imp (BoundedFormula.IsAtomic.equal _ _).isQF
            (BoundedFormula.IsAtomic.equal _ _).isQF)
          (BoundedFormula.IsAtomic.equal _ _).isQF)
        (BoundedFormula.IsQF.imp (BoundedFormula.IsAtomic.equal _ _).isQF
          (BoundedFormula.IsQF.imp (BoundedFormula.IsAtomic.equal _ _).isQF
            (BoundedFormula.IsAtomic.equal _ _).isQF)))
      (fun x => by
        dsimp only
        simp only [f, Formula.realize_iff, Formula.realize_imp, Formula.realize_equal,
          Term.realize_func, Term.realize_var, realize_elim0, algNatStruct_funMap, algOneSym_eq_mk]
        split_ifs <;> simp_all) M (fun i : Fin p => ρ i.val)
    simp only [Formula.realize_iff, Formula.realize_imp, Formula.realize_equal,
      Term.realize_func, Term.realize_var, realize_elim0] at hM
    change (tacRealizeIn hC.cmod_mem M _ ρ → tacRealizeIn hC.cmod_mem M _ ρ) ↔ _
    rw [hr₁ M ρ, hr₂ M ρ]; exact hM
  | .sbdEx hx hψ => fun p hp =>
    sbdEx_repr_helper hC hx p hp (fun q hq => esb_repr_universal_aux hC hψ q hq)
  | .sbdAll hx hψ => fun p hp =>
    sbdAll_repr_helper hC hx p hp (fun q hq => esb_repr_universal_aux hC hψ q hq)
  | .exUniqueEx hx hA hB huniq => fun p hp => by
    have hpA : ∀ v ∈ _, v ≠ _ → v < p := fun v hv hvx =>
      hp v (mem_freeVarFinset_bdEx_of_ne hvx
        (by rw [freeVarFinset_inf]; exact Finset.mem_union_left _ hv))
    have hpB : ∀ v ∈ _, v ≠ _ → v < p := fun v hv hvx =>
      hp v (mem_freeVarFinset_bdEx_of_ne hvx
        (by rw [freeVarFinset_inf]; exact Finset.mem_union_right _ hv))
    have hps : ∀ v ∈ _, v < p := fun v hv =>
      hp v (mem_freeVarFinset_bdEx_term (fun h => hx (h ▸ hv)) hv)
    obtain ⟨f, hf, h01, hEx, _⟩ := exUnique_repr_helper hC hx p hpA hpB hps
      (fun q hq => esb_repr_universal_aux hC hA q hq)
      (fun q hq => esb_repr_universal_aux hC hB q hq)
      (fun M _ _ _ ρ => by
        obtain ⟨_, hm, hr⟩ := derives_sound_universal hC huniq M ρ (fun _ h => nomatch h)
        rwa [List.mem_singleton.mp hm] at hr)
    exact ⟨f, hf, h01, hEx⟩
  | .exUniqueAll hx hA hB huniq => fun p hp => by
    have hpA : ∀ v ∈ _, v ≠ _ → v < p := fun v hv hvx =>
      hp v (mem_freeVarFinset_bdAll_of_ne hvx (Finset.mem_union_left _ hv))
    have hpB : ∀ v ∈ _, v ≠ _ → v < p := fun v hv hvx =>
      hp v (mem_freeVarFinset_bdAll_of_ne hvx (Finset.mem_union_right _ hv))
    have hps : ∀ v ∈ _, v < p := fun v hv =>
      hp v (mem_freeVarFinset_bdAll_term (fun h => hx (h ▸ hv)) hv)
    obtain ⟨f, hf, h01, _, hAll⟩ := exUnique_repr_helper hC hx p hpA hpB hps
      (fun q hq => esb_repr_universal_aux hC hA q hq)
      (fun q hq => esb_repr_universal_aux hC hB q hq)
      (fun M _ _ _ ρ => by
        obtain ⟨_, hm, hr⟩ := derives_sound_universal hC huniq M ρ (fun _ h => nomatch h)
        rwa [List.mem_singleton.mp hm] at hr)
    exact ⟨f, hf, h01, hAll⟩
termination_by structural hφ

end

/-- Simultaneous `esb`-representability in every nonempty model of `universalTheory S`. -/
theorem esb_repr_universal {T : TheorySpec} {nMod : ℕ} {S : ExtraSchema}
    (hC : TheoryCompat T nMod S) {φ : (tacLang T.hasCmod).Formula ℕ} (hφ : IsEsb T φ)
    (p : ℕ) (hp : ∀ v ∈ φ.freeVarFinset, v < p) :
    ∃ (f : (Fin p → ℕ) → ℕ) (hf : InODEAlg noOracles S f), (∀ x, f x ≤ 1) ∧
      ∀ (M : Type) [(algLang S).Structure M] [M ⊨ universalTheory S] [Nonempty M] (ρ : ℕ → M),
        tacRealizeIn hC.cmod_mem M φ ρ ↔
          Structure.funMap (L := algLang S) ⟨f, hf⟩ (fun i : Fin p => ρ i.val) =
          Structure.funMap (L := algLang S) (algOneSym S) Fin.elim0 :=
  esb_repr_universal_aux hC hφ p hp

/-! ### Main Witnessing Corollaries: `esbDefinable_mem_odeAlg` and `epSigma1b_witness_multi` -/

/-- Every `esb`-definable function of a `TheoryCompat T nMod S` theory belongs to
`InODEAlg noOracles S`. -/
theorem esbDefinable_mem_odeAlg {T : TheorySpec} {nMod : ℕ} {S : ExtraSchema}
    (hC : TheoryCompat T nMod S) {p : ℕ} {f : (Fin p → ℕ) → ℕ}
    (hf : IsEsbDefinable T nMod f) : InODEAlg noOracles S f := by
  obtain ⟨A, t, hA, hAfv, htfv, hex, huniq, hnat⟩ := hf
  have hpA : ∀ v ∈ A.freeVarFinset, v < p + 1 := fun v hv => by have := hAfv v hv; omega
  obtain ⟨fA, hfA, _, hrA⟩ := esb_repr_universal hC hA (p + 1) hpA
  let tFun := tacTermFun nMod p t
  have htFun := tacTermFun_mem_odeAlg hC.cmod_mem p t
  have hvalid : ∀ (M : Type) [(algLang S).Structure M] [M ⊨ universalTheory S] [Nonempty M]
      (a : Fin p → M), (⊤ : (algLang S).Formula (Fin p)).Realize a →
      ∃ (j : Fin 1) (y : M),
        Structure.RelMap (L := algLang S) TacRel.le
          ![y, (Term.func (L := algLang S) ⟨tFun, htFun⟩ Term.var).realize a] ∧
        (Term.equal (Term.func (L := algLang S) ⟨fA, hfA⟩ Term.var)
          (Term.func (L := algLang S) (algOneSym S) Fin.elim0)).Realize (Fin.snoc a y) := by
    intro M _ _ _ a _
    let ρ₀ : ℕ → M := fun _ => Structure.funMap (L := algLang S) (algZeroSym S) Fin.elim0
    obtain ⟨_, hm, hr⟩ := derives_sound_universal hC hex M ρ₀ (fun _ h => nomatch h)
    rw [List.mem_singleton.mp hm] at hr
    let _ := (embedTacLang T.hasCmod nMod hC.cmod_mem).reduct M
    rw [tacRealizeIn_iff_realize, realize_allVars] at hr
    have hpt : p ∉ t.varFinset := fun h => by have := htfv p h; omega
    have hbd := (realize_bdEx hpt _).mp (hr a)
    obtain ⟨y, hle, hAy⟩ := hbd
    let ρ₁ : ℕ → M := fun v => if h : v < p then a ⟨v, h⟩ else ρ₀ v
    have ht_eq := tacTermIn_eq_algFun hC.cmod_mem M t htfv ρ₁
    have hρ₁_vec : (fun i : Fin p => ρ₁ i.val) = a := by funext i; simp [ρ₁, i.isLt]
    rw [hρ₁_vec] at ht_eq
    refine ⟨0, y, ?_, ?_⟩
    · simp only [Term.realize_func, Term.realize_var]
      rw [tacTermIn_eq_realize] at ht_eq; rw [← ht_eq]; exact hle
    · have hA1 := (hrA M (Function.update ρ₁ p y)).mp hAy
      have hvec : (fun i : Fin (p + 1) => (Function.update ρ₁ p y) i.val) = Fin.snoc a y := by
        funext i; refine Fin.lastCases (by simp [Function.update]) (fun k => by
          simp [ρ₁, Function.update, k.isLt, Nat.ne_of_lt k.isLt]) i
      simp only [Formula.realize_equal, Term.realize_func, Term.realize_var, realize_elim0]
      rw [← hvec]; exact hA1
  obtain ⟨wFam, hwAlg, hwSpec⟩ := herbrand_witness_multi (p := p) (m := 1)
    BoundedFormula.IsQF.top (fun _ => (BoundedFormula.IsAtomic.equal _ _).isQF) hvalid
  have hfeq : f = wFam 0 := by
    funext x
    let _ := algNatStruct S
    have : ℕ ⊨ universalTheory S := nat_models_universalTheory S
    obtain ⟨j, _, hwA⟩ := hwSpec x (by simp [Formula.Realize])
    rw [Subsingleton.elim j 0] at hwA
    have hred := embedTacLang_reduct_nat hC.cmod_mem
    have hAw : let _ := tacNatStruct T.hasCmod nMod
        A.Realize (fun v => if h : v < p then x ⟨v, h⟩ else if v = p then wFam 0 x else 0) := by
      dsimp only
      rw [← hred]
      change tacRealizeIn hC.cmod_mem ℕ A _
      rw [hrA ℕ]
      have hvec : (fun i : Fin (p + 1) =>
          if h : i.val < p then x ⟨i.val, h⟩ else if i.val = p then wFam 0 x else 0) =
          Fin.snoc x (wFam 0 x) := by
        funext i; refine Fin.lastCases (by simp) (fun k => by simp [k.isLt]) i
      simp only [Formula.Realize, BoundedFormula.realize_bdEqual, Term.realize_relabel,
        Sum.elim_comp_inl, Term.realize_func, Term.realize_var, realize_elim0] at hwA
      rw [hvec]; exact hwA
    -- Uniqueness on `ℕ` forces `f x = wFam 0 x`.
    obtain ⟨_, hm, hrU⟩ := derives_sound_universal hC huniq ℕ (fun _ => 0) (fun _ h => nomatch h)
    rw [List.mem_singleton.mp hm] at hrU
    let _ := tacNatStruct T.hasCmod nMod
    have hrU' : (allVars p (allVar p (allVar (p + 1)
        ((A ⊓ subst1 p (varT (p + 1)) A).imp (eqF (varT p) (varT (p + 1))))))).Realize
        (fun _ => 0) := by
      rw [tacRealizeIn_iff_realize, hred] at hrU; exact hrU
    rw [realize_allVars] at hrU'
    have hu := hrU' x
    rw [realize_allVar] at hu
    have hu' := (realize_allVar _ _ _).mp (hu (f x)) (wFam 0 x)
    simp only [Formula.realize_imp, Formula.realize_inf, Formula.realize_equal, realize_subst1,
      Term.realize_var, Function.update_self] at hu'
    have h1 : A.Realize (Function.update (Function.update
        (fun v => if h : v < p then x ⟨v, h⟩ else 0) p (f x)) (p + 1) (wFam 0 x)) := by
      refine (formula_realize_congr ?_).mp (hnat x)
      intro v hv
      have hvp : v ≤ p := hAfv v hv
      have hne1 : v ≠ p + 1 := by omega
      by_cases hlt : v < p
      · simp [Function.update, hne1, Nat.ne_of_lt hlt, hlt]
      · have heq : v = p := by omega
        subst heq; simp [Function.update]
    have h2 : A.Realize (Function.update (Function.update (Function.update
        (fun v => if h : v < p then x ⟨v, h⟩ else 0) p (f x)) (p +
          1) (wFam 0 x)) p (wFam 0 x)) := by
      refine (formula_realize_congr ?_).mp hAw
      intro v hv
      have hvp : v ≤ p := hAfv v hv
      have hne1 : v ≠ p + 1 := by omega
      by_cases hlt : v < p
      · simp [Function.update, hne1, Nat.ne_of_lt hlt, hlt]
      · have heq : v = p := by omega
        subst heq; simp [Function.update]
    have heq := hu' ⟨h1, h2⟩
    simpa [Function.update, Nat.ne_of_lt (Nat.lt_succ_self p)] using heq
  rw [hfeq]; exact hwAlg 0

/-- Buss-style multi-formula witnessing theorem for `epΣ^b_1` sequents (`lemma:TACFAC` part (ii),
`ArXiv_ICALP.tex:2450-2462`): if `T ⊢ (∃ x_i ≤ s_i, A_i)_{i < r} ⇒ (∃ y_j ≤ t_j, B_j)_{j < m}`
with `A_i, B_j` `esb` in `T` (free variables among `0..p-1` plus the bound variable `p`), then
there exist functions `w_0, ..., w_{m-1} ∈ InODEAlg noOracles S` of arity `p + r` witnessing the
disjunction in `ℕ`. -/
theorem epSigma1b_witness_multi {T : TheorySpec} {nMod : ℕ} {S : ExtraSchema}
    (hC : TheoryCompat T nMod S) {p r m : ℕ}
    {s : Fin r → (tacLang T.hasCmod).Term ℕ} {A : Fin r → (tacLang T.hasCmod).Formula ℕ}
    {t : Fin m → (tacLang T.hasCmod).Term ℕ} {B : Fin m → (tacLang T.hasCmod).Formula ℕ}
    (hA : ∀ i, IsEsb T (A i)) (hB : ∀ j, IsEsb T (B j))
    (hsfv : ∀ i, ∀ v ∈ (s i).varFinset, v < p) (hAfv : ∀ i, ∀ v ∈ (A i).freeVarFinset, v ≤ p)
    (htfv : ∀ j, ∀ v ∈ (t j).varFinset, v < p) (hBfv : ∀ j, ∀ v ∈ (B j).freeVarFinset, v ≤ p)
    (hder : Derives T (List.ofFn fun i => bdEx p (s i) (A i))
      (List.ofFn fun j => bdEx p (t j) (B j))) :
    ∃ w : Fin m → (Fin (p + r) → ℕ) → ℕ,
      (∀ j, InODEAlg noOracles S (w j)) ∧
      ∀ (a : Fin p → ℕ) (b : Fin r → ℕ),
        let _ := tacNatStruct T.hasCmod nMod
        (∀ i : Fin r,
          b i ≤ (s i).realize (fun v => if h : v < p then a ⟨v, h⟩ else 0) ∧
          (A i).Realize (fun v => if h : v < p then a ⟨v, h⟩ else if v = p then b i else 0)) →
        ∃ j : Fin m,
          w j (Fin.append a b) ≤ (t j).realize (fun v => if h : v < p then a ⟨v, h⟩ else 0) ∧
          (B j).Realize (fun v => if h : v < p then a ⟨v, h⟩
            else if v = p then w j (Fin.append a b) else 0) := by
  choose fA hfA _ hrA using fun i : Fin r =>
    esb_repr_universal hC (hA i) (p + 1) (fun v hv => by have := hAfv i v hv; omega)
  choose fB hfB _ hrB using fun j : Fin m =>
    esb_repr_universal hC (hB j) (p + 1) (fun v hv => by have := hBfv j v hv; omega)
  let sFun : Fin r → (Fin p → ℕ) → ℕ := fun i => tacTermFun nMod p (s i)
  have hsFun : ∀ i, InODEAlg noOracles S (sFun i) :=
    fun i => tacTermFun_mem_odeAlg hC.cmod_mem p (s i)
  let tFun : Fin m → (Fin p → ℕ) → ℕ := fun j => tacTermFun nMod p (t j)
  have htFun : ∀ j, InODEAlg noOracles S (tFun j) :=
    fun j => tacTermFun_mem_odeAlg hC.cmod_mem p (t j)
  -- Build QF condition on `Fin (p + r)` expressing `⋀_i (b_i ≤ s_i(a) ∧ fA_i(a, b_i) = 1)`.
  let cond_i (i : Fin r) : (algLang S).Formula (Fin (p + r)) :=
    Relations.formula TacRel.le
      ![Term.var (Fin.natAdd p i), Term.func ⟨sFun i,
        hsFun i⟩ (fun k : Fin p => Term.var (Fin.castAdd r k))] ⊓
    Term.equal (Term.func ⟨fA i, hfA i⟩ (Fin.snoc (fun k : Fin p => Term.var (Fin.castAdd r k))
      (Term.var (Fin.natAdd p i)))) (Term.func (algOneSym S) Fin.elim0)
  have hcond_i_QF : ∀ i, (cond_i i).IsQF := fun i =>
    BoundedFormula.IsQF.inf (BoundedFormula.IsAtomic.rel _ _).isQF
      (BoundedFormula.IsAtomic.equal _ _).isQF
  let cond : (algLang S).Formula (Fin (p + r)) :=
    Fin.foldl r (fun acc i => acc ⊓ cond_i i) ⊤
  have hcondQF : cond.IsQF := by
    have hgen : ∀ (k : ℕ) (hk : k ≤ r),
        (Fin.foldl k (fun acc (i : Fin k) => acc ⊓ cond_i ⟨i.val, by omega⟩) ⊤).IsQF := by
      intro k hk
      induction k with
      | zero => exact BoundedFormula.IsQF.top
      | succ k ih =>
        rw [Fin.foldl_succ_last]
        exact (ih (Nat.le_of_succ_le hk)).inf (hcond_i_QF _)
    exact hgen r le_rfl
  have hcond_realize : ∀ {N : Type} [(algLang S).Structure N] (z : Fin (p + r) → N),
      cond.Realize z ↔ ∀ i : Fin r, (cond_i i).Realize z := by
    intro N _ z
    have hgen : ∀ (k : ℕ) (hk : k ≤ r),
        (Fin.foldl k (fun acc (i : Fin k) => acc ⊓ cond_i ⟨i.val, by omega⟩) ⊤).Realize z ↔
        ∀ i : Fin k, (cond_i ⟨i.val, by omega⟩).Realize z := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Fin.foldl_succ_last, Formula.realize_inf]
        simp only [Fin.val_castSucc]
        rw [ih (Nat.le_of_succ_le hk)]
        exact ⟨fun ⟨h1, h2⟩ i => Fin.lastCases h2 h1 i,
          fun h => ⟨fun i => h i.castSucc, h (Fin.last k)⟩⟩
    exact hgen r le_rfl
  let bounds : Fin m → (algLang S).Term (Fin (p + r)) := fun j =>
    Term.func (L := algLang S) ⟨tFun j, htFun j⟩ (fun k : Fin p => Term.var (Fin.castAdd r k))
  let goals : Fin m → (algLang S).Formula (Fin (p + r + 1)) := fun j =>
    Term.equal (Term.func (L := algLang S) ⟨fB j, hfB j⟩
      (Fin.snoc (fun k : Fin p => Term.var (Fin.castSucc (Fin.castAdd r k)))
        (Term.var (Fin.last (p + r)))))
      (Term.func (L := algLang S) (algOneSym S) Fin.elim0)
  have hgoalsQF : ∀ j, (goals j).IsQF := fun j => (BoundedFormula.IsAtomic.equal _ _).isQF
  have hvalid : ∀ (M : Type) [(algLang S).Structure M] [M ⊨ universalTheory S] [Nonempty M]
      (z : Fin (p + r) → M), cond.Realize z →
      ∃ (j : Fin m) (y : M),
        Structure.RelMap (L := algLang S) TacRel.le ![y, (bounds j).realize z] ∧
        (goals j).Realize (Fin.snoc z y) := by
    intro M _ _ _ z hcz
    rw [hcond_realize] at hcz
    let a : Fin p → M := fun k => z (Fin.castAdd r k)
    let b : Fin r → M := fun i => z (Fin.natAdd p i)
    let ρ : ℕ → M := fun v => if h : v < p then a ⟨v, h⟩ else
      Structure.funMap (L := algLang S) (algZeroSym S) Fin.elim0
    have hρa : (fun k : Fin p => ρ k.val) = a := by funext k; simp [ρ, k.isLt]
    have hΓ : ∀ φ ∈ List.ofFn (fun i => bdEx p (s i) (A i)), tacRealizeIn hC.cmod_mem M φ ρ := by
      intro φ hφ
      rw [List.mem_ofFn] at hφ
      obtain ⟨i, rfl⟩ := hφ
      have hci := hcz i
      simp only [cond_i, Formula.realize_inf, Formula.realize_rel, Formula.realize_equal,
        Term.realize_func, Term.realize_var, realize_vec2, realize_elim0] at hci
      have hs_eq := tacTermIn_eq_algFun hC.cmod_mem M (s i) (hsfv i) ρ
      rw [hρa] at hs_eq
      let _ := (embedTacLang T.hasCmod nMod hC.cmod_mem).reduct M
      rw [tacRealizeIn_iff_realize, realize_bdEx (fun h => by have := hsfv i p h; omega)]
      refine ⟨b i, ?_, ?_⟩
      · rw [tacTermIn_eq_realize] at hs_eq; rw [hs_eq]; exact hci.1
      · change tacRealizeIn hC.cmod_mem M (A i) (Function.update ρ p (b i))
        rw [hrA i M]
        have hvec : (fun k : Fin (p + 1) => (Function.update ρ p (b i)) k.val) =
            (fun k : Fin (p + 1) =>
              (Fin.snoc (α := fun _ => (algLang S).Term (Fin (p + r)))
                (fun l : Fin p => Term.var (Fin.castAdd r l))
                (Term.var (Fin.natAdd p i)) k).realize z) := by
          funext k; refine Fin.lastCases (by simp [Function.update, b]) (fun l => by
            simp [ρ, Function.update, l.isLt, Nat.ne_of_lt l.isLt, a]; rfl) k
        rw [hvec]; exact hci.2
    obtain ⟨ψ, hψm, hψr⟩ := derives_sound_universal hC hder M ρ hΓ
    rw [List.mem_ofFn] at hψm
    obtain ⟨j, rfl⟩ := hψm
    have ht_eq := tacTermIn_eq_algFun hC.cmod_mem M (t j) (htfv j) ρ
    rw [hρa] at ht_eq
    let _ := (embedTacLang T.hasCmod nMod hC.cmod_mem).reduct M
    rw [tacRealizeIn_iff_realize, realize_bdEx (fun h => by have := htfv j p h; omega)] at hψr
    obtain ⟨y, hle, hBy⟩ := hψr
    refine ⟨j, y, ?_, ?_⟩
    · simp only [bounds, Term.realize_func, Term.realize_var]
      rw [tacTermIn_eq_realize] at ht_eq; rw [← ht_eq]; exact hle
    · have hB1 := (hrB j M (Function.update ρ p y)).mp hBy
      simp only [goals, Formula.realize_equal, Term.realize_func, realize_elim0]
      have hvec : (fun k : Fin (p + 1) =>
          (Fin.snoc (α := fun _ => (algLang S).Term (Fin (p + r + 1)))
            (fun l : Fin p => Term.var (Fin.castSucc (Fin.castAdd r l)))
            (Term.var (Fin.last (p + r))) k).realize (Fin.snoc z y)) =
          fun k : Fin (p + 1) => (Function.update ρ p y) k.val := by
        funext k; refine Fin.lastCases (by simp [Function.update]) (fun l => by
          simp [ρ, Function.update, l.isLt, Nat.ne_of_lt l.isLt, a]; rfl) k
      rw [hvec]; exact hB1
  obtain ⟨w, hwAlg, hwSpec⟩ := herbrand_witness_multi hcondQF hgoalsQF hvalid
  refine ⟨w, hwAlg, fun a b hab => ?_⟩
  let _ := algNatStruct S
  have hred := embedTacLang_reduct_nat hC.cmod_mem
  have : ℕ ⊨ universalTheory S := nat_models_universalTheory S
  have hcz : cond.Realize (Fin.append a b) := by
    rw [hcond_realize]; intro i
    obtain ⟨hle, hAi⟩ := hab i
    simp only [cond_i, Formula.realize_inf, Formula.realize_rel, Formula.realize_equal,
      Term.realize_func, Term.realize_var, realize_vec2, realize_elim0,
      algNatStruct_funMap, algNatStruct_relMap, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.append_left, Fin.append_right]
    have hsNat : sFun i a = (let _ := tacNatStruct T.hasCmod nMod
        (s i).realize (fun v => if h : v < p then a ⟨v, h⟩ else 0)) := by
      have h1 := tacTermIn_eq_algFun hC.cmod_mem ℕ (s i) (hsfv i)
        (fun v => if h : v < p then a ⟨v, h⟩ else 0)
      have ha : (fun k : Fin p => (if h : k.val < p then a ⟨k.val, h⟩ else 0)) = a := by
        funext k; simp [k.isLt]
      rw [ha, algNatStruct_funMap, tacTermIn_eq_realize, hred] at h1
      exact h1.symm
    refine ⟨by rw [hsNat]; exact hle, ?_⟩
    have hA1 := (hrA i ℕ (fun v => if h : v < p then a ⟨v, h⟩ else if v = p then b i else 0)).mp
      (by rw [tacRealizeIn_iff_realize, hred]; exact hAi)
    rw [algNatStruct_funMap, algNatStruct_funMap] at hA1
    have hvec : (fun k : Fin (p + 1) =>
        (Fin.snoc (α := fun _ => (algLang S).Term (Fin (p + r)))
          (fun l : Fin p => Term.var (Fin.castAdd r l))
          (Term.var (Fin.natAdd p i)) k).realize (Fin.append a b)) =
        fun k : Fin (p + 1) => if h : k.val < p then a ⟨k.val, h⟩
          else if k.val = p then b i else 0 := by
      funext k; refine Fin.lastCases (by simp [Fin.append_right]) (fun l => by
        simp [l.isLt, Fin.append_left]) k
    rw [hvec]; exact hA1
  obtain ⟨j, hwle, hwgl⟩ := hwSpec (Fin.append a b) hcz
  refine ⟨j, ?_, ?_⟩
  · have htNat : tFun j a = (let _ := tacNatStruct T.hasCmod nMod
        (t j).realize (fun v => if h : v < p then a ⟨v, h⟩ else 0)) := by
      have h1 := tacTermIn_eq_algFun hC.cmod_mem ℕ (t j) (htfv j)
        (fun v => if h : v < p then a ⟨v, h⟩ else 0)
      have ha : (fun k : Fin p => (if h : k.val < p then a ⟨k.val, h⟩ else 0)) = a := by
        funext k; simp [k.isLt]
      rw [ha, algNatStruct_funMap, tacTermIn_eq_realize, hred] at h1
      exact h1.symm
    simp only [bounds, Term.realize_func, Term.realize_var, algNatStruct_funMap,
      Fin.append_left] at hwle
    rwa [htNat] at hwle
  · rw [← hred]; change tacRealizeIn hC.cmod_mem ℕ (B j) _; rw [hrB j ℕ]
    have hvec : (fun k : Fin (p + 1) => if h : k.val < p then a ⟨k.val, h⟩
        else if k.val = p then w j (Fin.append a b) else 0) =
        fun k : Fin (p + 1) =>
          (Fin.snoc (α := fun _ => (algLang S).Term (Fin (p + r + 1)))
            (fun l : Fin p => Term.var (Fin.castSucc (Fin.castAdd r l)))
            (Term.var (Fin.last (p + r))) k).realize
          (Fin.snoc (Fin.append a b) (w j (Fin.append a b))) := by
      funext k; refine Fin.lastCases (by simp) (fun l => by simp [l.isLt, Fin.append_left]) k
    simp only [goals, Formula.realize_equal, Term.realize_func, realize_elim0] at hwgl
    rw [hvec]; exact hwgl

end

end Papers.arxiv_2605_23805
