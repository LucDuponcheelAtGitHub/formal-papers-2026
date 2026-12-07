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


public import Papers.arxiv_2605_23805.EsbDefinabilityBase
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Composition Closure of `esb`-Definability (`arXiv:2605.23805`, Sec. 4.1)
-/

namespace Papers.arxiv_2605_23805

open FirstOrder FirstOrder.Language

private theorem term_relabel_inl_varFinsetLeft_sub {L : FirstOrder.Language} (u : L.Term ℕ) :
    (u.relabel (Sum.inl : ℕ → ℕ ⊕ Fin 0)).varFinsetLeft ⊆ u.varFinset := by
  induction u with
  | var z => simp [Term.relabel, Term.varFinsetLeft, Term.varFinset]
  | func _ us ih =>
    intro z hz
    simp only [Term.relabel, Term.varFinsetLeft, Term.varFinset,
      Finset.mem_biUnion, Finset.mem_univ, true_and] at hz ⊢
    obtain ⟨k, hk⟩ := hz
    exact ⟨k, ih k hk⟩

private theorem freeVarFinset_inf_eq {L : FirstOrder.Language} (φ ψ : L.Formula ℕ) :
    (φ ⊓ ψ).freeVarFinset = φ.freeVarFinset ∪ ψ.freeVarFinset := by
  change ((φ.imp ψ.not).not).freeVarFinset = _
  simp [BoundedFormula.freeVarFinset]

private theorem freeVarFinset_imp_eq {L : FirstOrder.Language} (φ ψ : L.Formula ℕ) :
    (φ.imp ψ).freeVarFinset = φ.freeVarFinset ∪ ψ.freeVarFinset := rfl

private theorem freeVarFinset_leF_sub {b : Bool} (t u : (tacLang b).Term ℕ) :
    (leF t u).freeVarFinset ⊆ t.varFinset ∪ u.varFinset := by
  intro v hv
  simp only [leF_eq_rel, Relations.formula, Relations.boundedFormula, BoundedFormula.freeVarFinset,
    Finset.mem_biUnion, Finset.mem_univ, true_and] at hv
  obtain ⟨j, hj⟩ := hv
  rw [Finset.mem_union]
  fin_cases j
  · exact Or.inl (term_relabel_inl_varFinsetLeft_sub t hj)
  · exact Or.inr (term_relabel_inl_varFinsetLeft_sub u hj)

private theorem freeVarFinset_eqF_sub {b : Bool} (t u : (tacLang b).Term ℕ) :
    (eqF t u).freeVarFinset ⊆ t.varFinset ∪ u.varFinset := by
  intro v hv
  simp only [eqF_eq_equal, Term.equal, Term.bdEqual, BoundedFormula.freeVarFinset,
    Finset.mem_union] at hv
  rw [Finset.mem_union]
  rcases hv with h1 | h2
  · exact Or.inl (term_relabel_inl_varFinsetLeft_sub t h1)
  · exact Or.inr (term_relabel_inl_varFinsetLeft_sub u h2)

private theorem subst1_self {b : Bool} (x : ℕ) (φ : (tacLang b).Formula ℕ) :
    subst1 x (varT x) φ = φ := by
  have hfn : (fun y => if y = x then (Term.var x : (tacLang b).Term ℕ) else Term.var y) =
      Term.var := by funext y; by_cases hy : y = x <;> simp [hy]
  change φ.subst _ = _; rw [hfn, formula_subst_var]

private theorem derives_allVar {T : TheorySpec} (x : ℕ) (φ : (tacLang T.hasCmod).Formula ℕ)
    (h : Derives T [] [φ]) : Derives T [] [allVar x φ] :=
  .allR x x φ (fun _ hm => nomatch hm) (fun _ hm => nomatch hm)
    (not_mem_freeVarFinset_allVar x φ) (by rwa [subst1_self])

private theorem derives_elim_allVar {T : TheorySpec} (x : ℕ) (t : (tacLang T.hasCmod).Term ℕ)
    (φ : (tacLang T.hasCmod).Formula ℕ) (h : Derives T [] [allVar x φ]) :
    Derives T [] [subst1 x t φ] :=
  Derives.cut_ax h (.allL x t φ (.id _))

private theorem term_subst_ite_of_notMem {b : Bool} {x : ℕ} {t s : (tacLang b).Term ℕ}
    (h : x ∉ t.varFinset) : t.subst (fun y => if y = x then s else Term.var y) = t := by
  rw [term_subst_congr (σ₂ := Term.var) fun y hy => by
    have : y ≠ x := fun heq => h (heq ▸ hy); simp [this], term_subst_var]

private theorem subst1_leF_inf_var {b : Bool} {x : ℕ} {s t : (tacLang b).Term ℕ}
    {φ : (tacLang b).Formula ℕ} (ht : x ∉ t.varFinset) :
    subst1 x s (leF (varT x) t ⊓ φ) = leF s t ⊓ subst1 x s φ := by
  change (leF (varT x) t ⊓ φ).subst _ = _
  rw [subst_inf, subst_leF, subst_varT]
  simp only [ite_true, term_subst_ite_of_notMem ht]
  rfl

/-- Chain `k` bounded existential quantifiers for `y_0, ..., y_{k-1}` around `AgBase`. -/
private def compChain {b : Bool} {q : ℕ} (base : ℕ) (th : Fin q → (tacLang b).Term ℕ)
    (AhS : Fin q → (tacLang b).Formula ℕ) (AgBase : (tacLang b).Formula ℕ) :
    (k : ℕ) → k ≤ q → (tacLang b).Formula ℕ
  | 0, _ => AgBase
  | k + 1, hk =>
    bdEx (base + k) (th ⟨k, hk⟩)
      (AhS ⟨k, hk⟩ ⊓ compChain base th AhS AgBase k (Nat.le_of_succ_le hk))

private theorem compChain_esb {T : TheorySpec} {q : ℕ} {base : ℕ}
    {th : Fin q → (tacLang T.hasCmod).Term ℕ} {AhS : Fin q → (tacLang T.hasCmod).Formula ℕ}
    {AgBase : (tacLang T.hasCmod).Formula ℕ}
    (hAg : IsEsb T AgBase)
    (hth_not : ∀ (i : Fin q) (k : ℕ), base + k ∉ (th i).varFinset)
    (hAhS_esb : ∀ i, IsEsb T (AhS i))
    (hAhS_uniq : ∀ i : Fin q, Derives T [] [bdExUnique (base + i.val) (th i) (AhS i)])
    (k : ℕ) (hk : k ≤ q) : IsEsb T (compChain base th AhS AgBase k hk) := by
  induction k with
  | zero => exact hAg
  | succ k ih =>
    exact .exUniqueEx (hth_not ⟨k, hk⟩ k) (hAhS_esb ⟨k, hk⟩) (ih (Nat.le_of_succ_le hk))
      (hAhS_uniq ⟨k, hk⟩)

private theorem compChain_fv {b : Bool} {p q : ℕ} {base : ℕ}
    {th : Fin q → (tacLang b).Term ℕ} {AhS : Fin q → (tacLang b).Formula ℕ}
    {AgBase : (tacLang b).Formula ℕ} (bound : ℕ)
    (hAg_fv : ∀ v ∈ AgBase.freeVarFinset, v ≤ bound ∨ (∃ i : Fin q, v = base + i.val))
    (hth_fv : ∀ i, ∀ v ∈ (th i).varFinset, v < p)
    (hAhS_fv : ∀ i, ∀ v ∈ (AhS i).freeVarFinset, v < p ∨ v = base + i.val)
    (hp_le : p ≤ bound)
    (k : ℕ) (hk : k ≤ q) (v : ℕ) (hv : v ∈ (compChain base th AhS AgBase k hk).freeVarFinset) :
    v ≤ bound ∨ (∃ i : Fin q, k ≤ i.val ∧ v = base + i.val) := by
  induction k with
  | zero =>
    rcases hAg_fv v hv with hle | ⟨i, rfl⟩
    · exact Or.inl hle
    · exact Or.inr ⟨i, Nat.zero_le _, rfl⟩
  | succ k ih =>
    dsimp only [compChain] at hv
    have hne : v ≠ base + k := fun h => not_mem_freeVarFinset_exVar (base + k) _ (h ▸ hv)
    have hsub := Finset.mem_erase.mp (freeVarFinset_exVar_subset (base + k) _ hv)
    have h2 := hsub.2
    rw [freeVarFinset_inf_eq, freeVarFinset_inf_eq, Finset.mem_union, Finset.mem_union] at h2
    rcases h2 with hle | hAhk | hch
    · rcases Finset.mem_union.mp (freeVarFinset_leF_sub _ _ hle) with hvar | hth
      · simp only [Term.varFinset, Finset.mem_singleton] at hvar; exact absurd hvar hne
      · exact Or.inl ((hth_fv ⟨k, hk⟩ v hth).le.trans hp_le)
    · rcases hAhS_fv ⟨k, hk⟩ v hAhk with hlt | heq
      · exact Or.inl (hlt.le.trans hp_le)
      · exact absurd heq hne
    · rcases ih (Nat.le_of_succ_le hk) hch with hle | ⟨i, hki, rfl⟩
      · exact Or.inl hle
      · exact Or.inr ⟨i, by omega, rfl⟩

private theorem compChain_subst1_var {b : Bool} {p q : ℕ} {base : ℕ} (hbase : base = p + 2)
    {th : Fin q → (tacLang b).Term ℕ} {AhS : Fin q → (tacLang b).Formula ℕ}
    {AgBase AgBase' : (tacLang b).Formula ℕ} {tgt : ℕ} (htgt : p < tgt)
    (hth_fv : ∀ i, ∀ v ∈ (th i).varFinset, v < p)
    (hAhS_fv : ∀ i, ∀ v ∈ (AhS i).freeVarFinset, v < p ∨ v = base + i.val)
    (hAg : subst1 p (varT tgt) AgBase = AgBase')
    (k : ℕ) (hk : k ≤ q) (hno : ∀ i : Fin q, i.val < k → tgt ≠ base + i.val) :
    subst1 p (varT tgt) (compChain base th AhS AgBase k hk) =
      compChain base th AhS AgBase' k hk := by
  induction k with
  | zero => exact hAg
  | succ k ih =>
    simp only [compChain, bdEx_eq_exVar]
    have htgt_ne : tgt ≠ base + k := hno ⟨k, hk⟩ (Nat.lt_succ_self k)
    rw [subst1, exVar_subst (base + k) (base + k) _ _ (fun y hy => by
      by_cases hyp : y = p
      · subst hyp
        simp only [ite_true, varT_eq_var, Term.varFinset, Finset.mem_singleton]
        exact htgt_ne.symm
      · simp only [ite_eq_right hyp, Term.varFinset, Finset.mem_singleton]
        exact (Finset.mem_erase.mp hy).1.symm)]
    congr 1
    change (leF (varT (base + k)) (th ⟨k, hk⟩)).subst _ ⊓
      ((AhS ⟨k, hk⟩).subst _ ⊓ (compChain base th AhS AgBase k (Nat.le_of_succ_le hk)).subst _) = _
    rw [subst_leF]
    have hth_eq : (th ⟨k, hk⟩).subst (Function.update
        (fun y => if y = p then varT tgt else Term.var y) (base + k) (varT (base + k))) =
        th ⟨k, hk⟩ := by
      rw [term_subst_congr (σ₂ := Term.var) fun y hy => by
        have hylt := hth_fv ⟨k, hk⟩ y hy
        simp [Function.update, show y ≠ base + k by omega, show y ≠ p by omega], term_subst_var]
    have hAh_eq : (AhS ⟨k, hk⟩).subst (Function.update
        (fun y => if y = p then varT tgt else Term.var y) (base + k) (varT (base + k))) =
        AhS ⟨k, hk⟩ := by
      rw [formula_subst_congr (σ₂ := Term.var) fun y hy => by
        rcases hAhS_fv ⟨k, hk⟩ y hy with hlt | heq
        · simp [Function.update, show y ≠ base + k by omega, show y ≠ p by omega]
        · subst heq; simp [Function.update], formula_subst_var]
    have hch_eq : (compChain base th AhS AgBase k (Nat.le_of_succ_le hk)).subst
        (Function.update (fun y => if y = p then varT tgt else Term.var y)
          (base + k) (varT (base + k))) =
        compChain base th AhS AgBase' k (Nat.le_of_succ_le hk) := by
      rw [← ih (Nat.le_of_succ_le hk) (fun i hi => hno i (Nat.lt_succ_of_lt hi))]
      exact formula_subst_congr fun y _ => by
        by_cases hy : y = base + k
        · subst hy; simp [Function.update, show base + k ≠ p by omega]
        · simp [Function.update, hy]
    simp [Term.subst, Function.update, hth_eq, hAh_eq, hch_eq]

private theorem comp_AgS_fv {T : TheorySpec} {p q base : ℕ}
    {Ag : (tacLang T.hasCmod).Formula ℕ}
    (hAg_fv : ∀ v ∈ Ag.freeVarFinset, v ≤ q) :
    ∀ v ∈ (Ag.subst (fun w => if w < q then varT (base + w)
      else if w = q then varT p else varT w)).freeVarFinset,
      v ≤ p ∨ (∃ i : Fin q, v = base + i.val) := fun v hv => by
  obtain ⟨w, hw, hvw⟩ := Finset.mem_biUnion.mp (freeVarFinset_subst_subset Ag _ hv)
  have hwq := hAg_fv w hw
  by_cases hlt : w < q
  · simp only [hlt, ite_true, Term.varFinset, Finset.mem_singleton] at hvw
    exact Or.inr ⟨⟨w, hlt⟩, hvw⟩
  · have hweq : w = q := by omega
    subst hweq
    simp only [lt_irrefl, ite_false, ite_true, Term.varFinset, Finset.mem_singleton] at hvw
    exact Or.inl hvw.le

private theorem comp_ex_chain {T : TheorySpec} {p q : ℕ} {base : ℕ} (hbase : base = p + 2)
    {Ag : (tacLang T.hasCmod).Formula ℕ} {tg M : (tacLang T.hasCmod).Term ℕ}
    {th : Fin q → (tacLang T.hasCmod).Term ℕ} {AhS : Fin q → (tacLang T.hasCmod).Formula ℕ}
    (hAg_fv : ∀ v ∈ Ag.freeVarFinset, v ≤ q)
    (htg_fv : ∀ v ∈ tg.varFinset, v < q)
    (hAg_ex : Derives T [] [allVars q (bdEx q tg Ag)])
    (hth_fv : ∀ i, ∀ v ∈ (th i).varFinset, v < p)
    (hAhS_fv : ∀ i, ∀ v ∈ (AhS i).freeVarFinset, v < p ∨ v = base + i.val)
    (hAhS_ex : ∀ i : Fin q, Derives T [] [bdEx (base + i.val) (th i) (AhS i)])
    (hMv : ∀ v ∈ M.varFinset, v < p)
    (hMder : Derives T (List.ofFn fun i : Fin q => leF (varT (base + i.val)) (th i))
      [leF (tg.subst (fun v => if v < q then varT (base + v)
        else if v = q then varT p else varT v)) M]) :
    Derives T [] [allVars p (bdEx p M (compChain base th AhS
      (Ag.subst (fun v => if v < q then varT (base + v)
        else if v = q then varT p else varT v)) q le_rfl))] := by
  let σg : ℕ → (tacLang T.hasCmod).Term ℕ := fun v =>
    if v < q then varT (base + v) else if v = q then varT p else varT v
  let AgS : (tacLang T.hasCmod).Formula ℕ := Ag.subst σg
  let tgS : (tacLang T.hasCmod).Term ℕ := tg.subst σg
  have hAgS_fv : ∀ v ∈ AgS.freeVarFinset, v ≤ p ∨ (∃ i : Fin q, v = base + i.val) :=
    comp_AgS_fv hAg_fv
  have hchain_fv : ∀ (k : ℕ) (hk : k ≤ q) (v : ℕ),
      v ∈ (compChain base th AhS AgS k hk).freeVarFinset →
      v ≤ p ∨ (∃ i : Fin q, k ≤ i.val ∧ v = base + i.val) := fun k hk v hv =>
    compChain_fv p hAgS_fv hth_fv hAhS_fv le_rfl k hk v hv
  let ΓEx (k : ℕ) : List ((tacLang T.hasCmod).Formula ℕ) :=
    (List.ofFn fun i : Fin (q - k) => leF (varT (base + (k + i.val))) (th ⟨k + i.val, by omega⟩)) ++
    (List.ofFn fun i : Fin (q - k) => AhS ⟨k + i.val, by omega⟩)
  let z := base + q
  have hz_M : z ∉ M.varFinset := fun h => by have := hMv z h; omega
  have hp_M : p ∉ M.varFinset := fun h => by have := hMv p h; omega
  have hz_tgS : z ∉ tgS.varFinset := fun h => by
    obtain ⟨w, hw, hzw⟩ := Finset.mem_biUnion.mp (varFinset_subst_subset tg σg h)
    have hwq := htg_fv w hw; simp [σg, hwq, Term.varFinset] at hzw; omega
  have hz_Γ : ∀ k, FreshForList z (ΓEx k) := fun k φ hφ hmem => by
    simp only [ΓEx, List.mem_append, List.mem_ofFn] at hφ
    rcases hφ with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rcases Finset.mem_union.mp (freeVarFinset_leF_sub _ _ hmem) with hvar | hth
      · simp [Term.varFinset] at hvar; omega
      · have := hth_fv ⟨k + i.val, by omega⟩ z hth; omega
    · rcases hAhS_fv ⟨k + i.val, by omega⟩ z hmem with hlt | heq <;> omega
  have hz_bd : ∀ (k' : ℕ) (hk' : k' ≤ q),
      z ∉ (bdEx p M (compChain base th AhS AgS k' hk')).freeVarFinset := by
    intro k' hk' hmem
    have hsub := Finset.mem_erase.mp (freeVarFinset_exVar_subset p _ hmem)
    have h2 := hsub.2
    rw [freeVarFinset_inf_eq, Finset.mem_union] at h2
    rcases h2 with hle | hch
    · rcases Finset.mem_union.mp (freeVarFinset_leF_sub _ _ hle) with hvar | hM
      · simp only [Term.varFinset, Finset.mem_singleton] at hvar; exact absurd hvar hsub.1
      · exact hz_M hM
    · rcases hchain_fv k' hk' z hch with hle | ⟨i, _, heq⟩ <;> omega
  have hEx_chain : ∀ (k : ℕ) (hk : k ≤ q),
      Derives T (ΓEx k) [bdEx p M (compChain base th AhS AgS k hk)] := by
    intro k hk
    induction k with
    | zero =>
      have hg0 : Derives T [] [(bdEx q tg Ag).subst
          (fun v => if v < q then varT (base + v) else varT v)] := by
        have h := derives_elim_allVars hAg_ex (fun i : Fin q => varT (base + i.val))
        have hσ : (fun v => if hv : v < q then (varT (base + (⟨v, hv⟩ : Fin q).val) :
            (tacLang T.hasCmod).Term ℕ) else varT v) =
            (fun v => if v < q then varT (base + v) else varT v) := by
          funext v; by_cases hv : v < q <;> simp [hv]
        rwa [hσ] at h
      have halpha_g : (bdEx q tg Ag).subst
          (fun v => if v < q then varT (base + v) else varT v) = bdEx p tgS AgS := by
        have h1 := exVar_subst q p (leF (varT q) tg ⊓ Ag)
          (fun v => if v < q then varT (base + v) else varT v) (fun y hy => by
            rw [Finset.mem_erase] at hy
            have hy_lt : y < q := by
              have hmem := hy.2
              rw [freeVarFinset_inf_eq, Finset.mem_union] at hmem
              rcases hmem with hle | hA
              · rcases Finset.mem_union.mp (freeVarFinset_leF_sub _ _ hle) with hvar | htg
                · simp only [Term.varFinset, Finset.mem_singleton] at hvar
                  exact absurd hvar hy.1
                · exact htg_fv y htg
              · have := hAg_fv y hA; omega
            simp [hy_lt, Term.varFinset]; omega)
        change (exVar q (leF (varT q) tg ⊓ Ag)).subst _ = _
        rw [h1]; congr 1
        change (leF (varT q) tg).subst _ ⊓ Ag.subst _ = _
        rw [subst_leF]
        have hteq : tg.subst (Function.update (fun v => if v < q then varT (base + v) else varT v)
            q (varT p)) = tgS := term_subst_congr fun y hy => by
          have hyq := htg_fv y hy; simp [σg, Function.update, hyq, Nat.ne_of_lt hyq]
        have hAeq : Ag.subst (Function.update (fun v => if v < q then varT (base + v) else varT v)
            q (varT p)) = AgS := formula_subst_congr fun y hy => by
          have hyq := hAg_fv y hy
          by_cases hlt : y < q
          · simp [σg, Function.update, hlt, Nat.ne_of_lt hlt]
          · have heq : y = q := by omega
            subst heq; simp [σg, Function.update]
        simp [Term.subst, Function.update, hteq, hAeq]
      rw [halpha_g] at hg0
      have hz_bd_tg : z ∉ (bdEx p tgS AgS).freeVarFinset := fun hmem => by
        have hsub := Finset.mem_erase.mp (freeVarFinset_exVar_subset p _ hmem)
        have h2 := hsub.2
        rw [freeVarFinset_inf_eq, Finset.mem_union] at h2
        rcases h2 with hle | hA
        · rcases Finset.mem_union.mp (freeVarFinset_leF_sub _ _ hle) with hvar | htg
          · simp only [Term.varFinset, Finset.mem_singleton] at hvar; exact absurd hvar hsub.1
          · exact hz_tgS htg
        · rcases hAgS_fv z hA with hle | ⟨i, heq⟩ <;> omega
      refine Derives.cut_ax hg0 (Derives.exL p z (leF (varT p) tgS ⊓ AgS) (hz_Γ 0)
        (fun φ hφ => by rw [List.mem_singleton.mp hφ]; exact hz_bd 0 hk) hz_bd_tg ?_)
      have hp_tgS : p ∉ tgS.varFinset := fun h => by
        obtain ⟨w, hw, hpw⟩ := Finset.mem_biUnion.mp (varFinset_subst_subset tg σg h)
        have hwq := htg_fv w hw; simp [σg, hwq, Term.varFinset] at hpw; omega
      have hsub1 := subst1_leF_inf_var (s := varT z) (φ := AgS) hp_tgS
      have hsub2 := subst1_leF_inf_var (s := varT z) (φ := AgS) hp_M
      rw [hsub1]
      refine Derives.andL (Derives.exR p (varT z) (leF (varT p) M ⊓ AgS) (by
        rw [hsub2]
        refine Derives.andR ?_ (Derives.of_mem (List.mem_cons_of_mem _ List.mem_cons_self)
          List.mem_cons_self)
        have hM' : Derives T (leF (varT z) tgS :: subst1 p (varT z) AgS :: ΓEx 0) [leF tgS M] :=
          hMder.weakL_subset fun φ hφ => by
            rw [List.mem_ofFn] at hφ; obtain ⟨i, rfl⟩ := hφ
            refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)
            simp only [ΓEx, List.mem_append, List.mem_ofFn]
            left; refine ⟨⟨i.val, by omega⟩, by simp⟩
        exact derives_leTrans (varT z) tgS M
          (Derives.of_mem List.mem_cons_self List.mem_cons_self) hM'))
    | succ k ih =>
      have hprev := ih (Nat.le_of_succ_le hk)
      have hwrap : Derives T (ΓEx k) [bdEx p M (compChain base th AhS AgS (k + 1) hk)] := by
        refine .cut (bdEx p M (compChain base th AhS AgS k (Nat.le_of_succ_le hk)))
          (hprev.weakR_subset (by simp))
          (Derives.exL p z (leF (varT p) M ⊓ compChain base th AhS AgS k (Nat.le_of_succ_le hk))
            (hz_Γ k)
            (fun φ hφ => by rw [List.mem_singleton.mp hφ]; exact hz_bd (k + 1) hk)
            (hz_bd k (Nat.le_of_succ_le hk)) ?_)
        have hsub_k := subst1_leF_inf_var (s := varT z)
          (φ := compChain base th AhS AgS k (Nat.le_of_succ_le hk)) hp_M
        have hsub_k1 : subst1 p (varT z) (leF (varT p) M ⊓ compChain base th AhS AgS (k + 1) hk) =
            leF (varT z) M ⊓ bdEx (base + k) (th ⟨k, hk⟩)
              (AhS ⟨k, hk⟩ ⊓ subst1 p (varT z)
                (compChain base th AhS AgS k (Nat.le_of_succ_le hk))) := by
          rw [subst1_leF_inf_var hp_M,
            compChain_subst1_var hbase (by omega) hth_fv hAhS_fv rfl (k + 1) hk
              (fun i _ => by omega),
            compChain_subst1_var hbase (by omega) hth_fv hAhS_fv rfl k (Nat.le_of_succ_le hk)
              (fun i _ => by omega)]
          rfl
        rw [hsub_k]
        refine Derives.andL (Derives.exR p (varT z)
          (leF (varT p) M ⊓ compChain base th AhS AgS (k + 1) hk) ?_)
        rw [hsub_k1]
        refine Derives.andR (Derives.of_mem List.mem_cons_self List.mem_cons_self) ?_
        refine Derives.exR (base + k) (varT (base + k)) _ (by
          rw [subst1_self]
          refine Derives.andR (Derives.of_mem ?_ List.mem_cons_self)
            (Derives.andR (Derives.of_mem ?_ List.mem_cons_self)
              (Derives.of_mem (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self))
          · refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)
            simp only [ΓEx, List.mem_append, List.mem_ofFn]
            left; exact ⟨⟨0, by omega⟩, by simp⟩
          · refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)
            simp only [ΓEx, List.mem_append, List.mem_ofFn]
            right; exact ⟨⟨0, by omega⟩, by simp⟩)
      have hbk_Γ : FreshForList (base + k) (ΓEx (k + 1)) := fun φ hφ hmem => by
        simp only [ΓEx, List.mem_append, List.mem_ofFn] at hφ
        rcases hφ with ⟨i, rfl⟩ | ⟨i, rfl⟩
        · rcases Finset.mem_union.mp (freeVarFinset_leF_sub _ _ hmem) with hvar | hth
          · simp [Term.varFinset] at hvar; omega
          · have := hth_fv ⟨k + 1 + i.val, by omega⟩ (base + k) hth; omega
        · rcases hAhS_fv ⟨k + 1 + i.val, by omega⟩ (base + k) hmem with hlt | heq
          · omega
          · dsimp only at heq; omega
      have hbk_Δ : FreshForList (base + k)
          [bdEx p M (compChain base th AhS AgS (k + 1) hk)] := fun φ hφ hmem => by
        rw [List.mem_singleton.mp hφ] at hmem
        have hsub := Finset.mem_erase.mp (freeVarFinset_exVar_subset p _ hmem)
        have h2 := hsub.2
        rw [freeVarFinset_inf_eq, Finset.mem_union] at h2
        rcases h2 with hle | hch
        · rcases Finset.mem_union.mp (freeVarFinset_leF_sub _ _ hle) with hvar | hM
          · simp [Term.varFinset] at hvar; omega
          · have := hMv (base + k) hM; omega
        · rcases hchain_fv (k + 1) hk (base + k) hch with hle | ⟨i, hki, heq⟩ <;> omega
      refine Derives.cut_ax (hAhS_ex ⟨k, hk⟩) (Derives.exL (base + k) (base + k) _ hbk_Γ hbk_Δ
        (not_mem_freeVarFinset_exVar _ _) (by
          rw [subst1_self]
          refine Derives.andL (hwrap.weakL_subset fun φ hφ => ?_)
          simp only [ΓEx, List.mem_append, List.mem_ofFn] at hφ
          simp only [List.mem_cons]
          rcases hφ with ⟨i, rfl⟩ | ⟨i, rfl⟩
          · by_cases hi0 : i.val = 0
            · left; simp [hi0]
            · right; right; simp only [ΓEx, List.mem_append, List.mem_ofFn]
              left
              have hki : k + 1 + (i.val - 1) = k + i.val := by omega
              exact ⟨⟨i.val - 1, by omega⟩, by simp only [hki]⟩
          · by_cases hi0 : i.val = 0
            · right; left; simp [hi0]
            · right; right; simp only [ΓEx, List.mem_append, List.mem_ofFn]
              right
              have hki : k + 1 + (i.val - 1) = k + i.val := by omega
              exact ⟨⟨i.val - 1, by omega⟩, by simp only [hki]⟩))
  have h0 := hEx_chain q le_rfl
  have hΓnil : ΓEx q = [] := by simp [ΓEx]
  rw [hΓnil] at h0
  exact derives_allVars p h0

private theorem comp_uniq_chain {T : TheorySpec} {p q : ℕ} {base : ℕ} (hbase : base = p + 2)
    {Ag : (tacLang T.hasCmod).Formula ℕ}
    {Ah : Fin q → (tacLang T.hasCmod).Formula ℕ} {th : Fin q → (tacLang T.hasCmod).Term ℕ}
    (hAg_fv : ∀ v ∈ Ag.freeVarFinset, v ≤ q)
    (hAg_uniq : Derives T [] [allVars q (allVar q (allVar (q + 1)
      ((Ag ⊓ subst1 q (varT (q + 1)) Ag).imp (eqF (varT q) (varT (q + 1))))))])
    (hAh_fv : ∀ i, ∀ v ∈ (Ah i).freeVarFinset, v ≤ p)
    (hth_fv : ∀ i, ∀ v ∈ (th i).varFinset, v < p)
    (hth_not : ∀ (i : Fin q) (k : ℕ), base + k ∉ (th i).varFinset)
    (hAhS_uniq_pair : ∀ (i : Fin q) (u v : (tacLang T.hasCmod).Term ℕ),
      Derives T [] [(subst1 p u (Ah i) ⊓ subst1 p v (Ah i)).imp (eqF u v)]) :
    let AhS (i : Fin q) := subst1 p (varT (base + i.val)) (Ah i)
    let AgS := Ag.subst (fun v => if v < q then varT (base + v)
      else if v = q then varT p else varT v)
    Derives T [] [allVars p (allVar p (allVar (p + 1)
      ((compChain base th AhS AgS q le_rfl ⊓
        subst1 p (varT (p + 1)) (compChain base th AhS AgS q le_rfl)).imp
        (eqF (varT p) (varT (p + 1))))))] := by
  intro AhS AgS
  let σg : ℕ → (tacLang T.hasCmod).Term ℕ := fun v =>
    if v < q then varT (base + v) else if v = q then varT p else varT v
  let AgAlt : (tacLang T.hasCmod).Formula ℕ := Ag.subst (fun v =>
    if v < q then varT (base + v) else if v = q then varT (p + 1) else varT v)
  have hAhS_fv : ∀ i, ∀ v ∈ (AhS i).freeVarFinset, v < p ∨ v = base + i.val := fun i v hv => by
    obtain ⟨w, hw, hvw⟩ := Finset.mem_biUnion.mp (freeVarFinset_subst_subset (Ah i) _ hv)
    have hwp := hAh_fv i w hw
    by_cases hweq : w = p
    · subst hweq
      simp only [ite_true, varT_eq_var, Term.varFinset, Finset.mem_singleton] at hvw
      exact Or.inr hvw
    · simp only [ite_eq_right hweq, Term.varFinset, Finset.mem_singleton] at hvw
      subst hvw; exact Or.inl (by omega)
  have hAgS_fv : ∀ v ∈ AgS.freeVarFinset, v ≤ p ∨ (∃ i : Fin q, v = base + i.val) :=
    comp_AgS_fv hAg_fv
  have hAgAlt_fv : ∀ v ∈ AgAlt.freeVarFinset,
      v ≤ p + 1 ∨ (∃ i : Fin q, v = base + i.val) := fun v hv => by
    obtain ⟨w, hw, hvw⟩ := Finset.mem_biUnion.mp (freeVarFinset_subst_subset Ag _ hv)
    have hwq := hAg_fv w hw
    by_cases hlt : w < q
    · simp only [hlt, ite_true, varT_eq_var, Term.varFinset, Finset.mem_singleton] at hvw
      exact Or.inr ⟨⟨w, hlt⟩, hvw⟩
    · have hweq : w = q := by omega
      subst hweq
      simp only [lt_irrefl, ite_false, ite_true, varT_eq_var, Term.varFinset,
        Finset.mem_singleton] at hvw
      exact Or.inl hvw.le
  have hchain_fv : ∀ (k : ℕ) (hk : k ≤ q) (v : ℕ),
      v ∈ (compChain base th AhS AgS k hk).freeVarFinset →
      v ≤ p ∨ (∃ i : Fin q, k ≤ i.val ∧ v = base + i.val) := fun k hk v hv =>
    compChain_fv p hAgS_fv hth_fv hAhS_fv le_rfl k hk v hv
  have hchainAlt_fv : ∀ (k : ℕ) (hk : k ≤ q) (v : ℕ),
      v ∈ (compChain base th AhS AgAlt k hk).freeVarFinset →
      v ≤ p + 1 ∨ (∃ i : Fin q, k ≤ i.val ∧ v = base + i.val) := fun k hk v hv =>
    compChain_fv (p + 1) hAgAlt_fv hth_fv hAhS_fv (Nat.le_succ p) k hk v hv
  have hAg_alt_eq : subst1 p (varT (p + 1)) AgS = AgAlt := by
    simp only [AgS, AgAlt, subst1, formula_subst_subst]
    refine formula_subst_congr fun y hy => ?_
    have hyq := hAg_fv y hy
    by_cases hlt : y < q
    · simp [hlt, Term.subst, show base + y ≠ p by omega]
    · have heq : y = q := by omega
      subst heq; simp [Term.subst]
  have hchainAlt_eq : ∀ (k : ℕ) (hk : k ≤ q),
      subst1 p (varT (p + 1)) (compChain base th AhS AgS k hk) =
        compChain base th AhS AgAlt k hk := fun k hk =>
    compChain_subst1_var hbase (Nat.lt_succ_self p) hth_fv hAhS_fv hAg_alt_eq k hk
      (fun i _ => by omega)
  have hUniq_base : Derives T [AgS, AgAlt] [eqF (varT p) (varT (p + 1))] := by
    have hgu0 : Derives T [] [(allVar q (allVar (q + 1)
        ((Ag ⊓ subst1 q (varT (q + 1)) Ag).imp (eqF (varT q) (varT (q + 1)))))).subst
        (fun v => if v < q then varT (base + v) else varT v)] := by
      have h := derives_elim_allVars hAg_uniq (fun i : Fin q => varT (base + i.val))
      have hσ : (fun v => if hv : v < q then (varT (base + (⟨v, hv⟩ : Fin q).val) :
          (tacLang T.hasCmod).Term ℕ) else varT v) =
          (fun v => if v < q then varT (base + v) else varT v) := by
        funext v; by_cases hv : v < q <;> simp [hv]
      rwa [hσ] at h
    have hall1 : (allVar q (allVar (q + 1)
        ((Ag ⊓ subst1 q (varT (q + 1)) Ag).imp (eqF (varT q) (varT (q + 1)))))).subst
        (fun v => if v < q then varT (base + v) else varT v) =
        allVar p (allVar (p + 1) ((AgS ⊓ AgAlt).imp (eqF (varT p) (varT (p + 1))))) := by
      have hfv_inner : ∀ y ∈ ((Ag ⊓ subst1 q (varT (q + 1)) Ag).imp
          (eqF (varT q) (varT (q + 1)))).freeVarFinset, y ≤ q + 1 := by
        intro y hy
        rw [freeVarFinset_imp_eq, freeVarFinset_inf_eq, Finset.mem_union, Finset.mem_union] at hy
        rcases hy with (h1 | h2) | h3
        · have := hAg_fv y h1; omega
        · obtain ⟨w, hw, hyw⟩ := Finset.mem_biUnion.mp (freeVarFinset_subst_subset Ag _ h2)
          by_cases hwq : w = q
          · subst hwq; simp [Term.varFinset] at hyw; omega
          · simp only [ite_eq_right hwq, Term.varFinset, Finset.mem_singleton] at hyw
            subst hyw; have := hAg_fv y hw; omega
        · rcases Finset.mem_union.mp (freeVarFinset_eqF_sub _ _ h3) with h | h <;>
            simp [Term.varFinset] at h <;> omega
      rw [allVar_subst q p _ _ (fun y hy => by
        rw [Finset.mem_erase] at hy
        have hy_in := Finset.mem_erase.mp (freeVarFinset_allVar_subset (q + 1) _ hy.2)
        have hylt : y < q := by have := hfv_inner y hy_in.2; omega
        simp [hylt, Term.varFinset]; omega)]
      rw [allVar_subst (q + 1) (p + 1) _ _ (fun y hy => by
        rw [Finset.mem_erase] at hy
        have hyle := hfv_inner y hy.2
        by_cases hyq : y = q
        · subst hyq; simp [Function.update, Term.varFinset]
        · have hylt : y < q := by omega
          simp [Function.update, hyq, hylt, Term.varFinset]; omega)]
      congr 2
      change (Ag.subst _ ⊓ (subst1 q (varT (q + 1)) Ag).subst _).imp
        ((eqF (varT q) (varT (q + 1))).subst _) = _
      have h1 : Ag.subst (Function.update
          (Function.update (fun v => if v < q then varT (base + v) else varT v) q (varT p))
          (q + 1) (varT (p + 1))) = AgS := formula_subst_congr fun y hy => by
        have hyq := hAg_fv y hy
        by_cases hlt : y < q
        · simp [Function.update, hlt, show y ≠ q + 1 by omega, show y ≠ q by omega]
        · have heq : y = q := by omega
          rw [heq]; simp [Function.update]
      have h2 : (subst1 q (varT (q + 1)) Ag).subst (Function.update
          (Function.update (fun v => if v < q then varT (base + v) else varT v) q (varT p))
          (q + 1) (varT (p + 1))) = AgAlt := by
        simp only [AgAlt, subst1, formula_subst_subst]
        refine formula_subst_congr fun y hy => ?_
        have hyq := hAg_fv y hy
        by_cases hlt : y < q
        · simp [Term.subst, Function.update, hlt, show y ≠ q + 1 by omega, show y ≠ q by omega]
        · have heq : y = q := by omega
          subst heq; simp [Term.subst, Function.update]
      have h3 : (eqF (b := T.hasCmod) (varT q) (varT (q + 1))).subst (Function.update
          (Function.update (fun v => if v < q then varT (base + v) else varT v) q (varT p))
          (q + 1) (varT (p + 1))) = eqF (b := T.hasCmod) (varT p) (varT (p + 1)) := by
        rw [subst_eqF]; simp [Term.subst, Function.update]
      rw [h1, h2, h3]
    rw [hall1] at hgu0
    have hgu1 := derives_elim_allVar p (varT p) _ hgu0
    rw [subst1_self] at hgu1
    have hgu2 := derives_elim_allVar (p + 1) (varT (p + 1)) _ hgu1
    rw [subst1_self] at hgu2
    exact Derives.mp (hgu2.weakL_subset (by simp))
      (Derives.andR (Derives.of_mem List.mem_cons_self List.mem_cons_self)
        (Derives.of_mem (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self))
  have hUniq_chain : ∀ (k : ℕ) (hk : k ≤ q),
      Derives T [compChain base th AhS AgS k hk, compChain base th AhS AgAlt k hk]
        [eqF (varT p) (varT (p + 1))] := by
    intro k hk
    induction k with
    | zero => exact hUniq_base
    | succ k ih =>
      let yk := base + k
      let wk := base + q + k
      have hsub_wk : subst1 yk (varT wk)
          (leF (varT yk) (th ⟨k, hk⟩) ⊓
            (AhS ⟨k, hk⟩ ⊓ compChain base th AhS AgAlt k (Nat.le_of_succ_le hk))) =
          leF (varT wk) (th ⟨k, hk⟩) ⊓ (subst1 p (varT wk) (Ah ⟨k, hk⟩) ⊓
            subst1 yk (varT wk) (compChain base th AhS AgAlt k (Nat.le_of_succ_le hk))) := by
        rw [subst1_leF_inf_var (hth_not ⟨k, hk⟩ k)]
        congr 1
        change (AhS ⟨k, hk⟩).subst _ ⊓ subst1 yk (varT wk) _ = _
        congr 1
        simp only [AhS, subst1, formula_subst_subst]
        refine formula_subst_congr fun y hy => ?_
        by_cases hyp : y = p
        · subst hyp; simp [Term.subst]
        · have hyk : y ≠ base + k := by have := hAh_fv ⟨k, hk⟩ y hy; omega
          simp [hyp, Term.subst, hyk]
      refine Derives.exL yk yk _
        (fun φ hφ hmem => by
          rw [List.mem_singleton.mp hφ] at hmem
          rcases hchainAlt_fv (k + 1) hk yk hmem with hle | ⟨i, hki, heq⟩ <;> omega)
        (fun φ hφ hmem => by
          rw [List.mem_singleton.mp hφ] at hmem
          rcases Finset.mem_union.mp (freeVarFinset_eqF_sub _ _ hmem) with h | h <;>
            simp [Term.varFinset] at h <;> omega)
        (not_mem_freeVarFinset_exVar _ _) ?_
      rw [subst1_self]
      refine Derives.andL (Derives.permL (List.Perm.swap _ _ _) (Derives.andL ?_))
      suffices hinner : Derives T
          [compChain base th AhS AgAlt (k + 1) hk, AhS ⟨k, hk⟩,
            compChain base th AhS AgS k (Nat.le_of_succ_le hk)]
          [eqF (varT p) (varT (p + 1))] by
        exact hinner.weakL_subset (by intro ψ hψ; simp at hψ ⊢; tauto)
      refine Derives.exL yk wk _
        (fun φ hφ hmem => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
          rcases hφ with rfl | rfl
          · rcases hAhS_fv ⟨k, hk⟩ wk hmem with hlt | heq <;> omega
          · rcases hchain_fv k (Nat.le_of_succ_le hk) wk hmem with hle | ⟨i, _, heq⟩ <;> omega)
        (fun φ hφ hmem => by
          rw [List.mem_singleton.mp hφ] at hmem
          rcases Finset.mem_union.mp (freeVarFinset_eqF_sub _ _ hmem) with h | h <;>
            simp [Term.varFinset] at h <;> omega)
        (fun hmem => by
          rcases hchainAlt_fv (k + 1) hk wk hmem with hle | ⟨i, _, heq⟩ <;> omega) ?_
      rw [hsub_wk]
      refine Derives.andL (Derives.permL (List.Perm.swap _ _ _) (Derives.andL ?_))
      have heq_wy : Derives T
          [subst1 p (varT wk) (Ah ⟨k, hk⟩),
            subst1 yk (varT wk) (compChain base th AhS AgAlt k (Nat.le_of_succ_le hk)),
            leF (varT wk) (th ⟨k, hk⟩), AhS ⟨k, hk⟩,
            compChain base th AhS AgS k (Nat.le_of_succ_le hk)]
          [eqF (varT wk) (varT yk)] :=
        Derives.mp ((hAhS_uniq_pair ⟨k, hk⟩ (varT wk) (varT yk)).weakL_subset (by simp))
          (Derives.andR (Derives.of_mem List.mem_cons_self List.mem_cons_self)
            (Derives.of_mem (by simp [AhS, yk]) List.mem_cons_self))
      have hrew := Derives.eqRewriteL yk (varT wk) (varT yk)
        (compChain base th AhS AgAlt k (Nat.le_of_succ_le hk))
        (heq_wy.weakR_subset (Δ₂ := [eqF (varT wk) (varT yk), eqF (varT p) (varT (p + 1))])
          (by simp)) (by
          rw [subst1_self]
          exact (ih (Nat.le_of_succ_le hk)).weakL_subset (by intro ψ hψ; simp at hψ ⊢; tauto))
      exact hrew.weakL_subset (by intro ψ hψ; simp at hψ ⊢; tauto)
  have hbody : Derives T []
      [(compChain base th AhS AgS q le_rfl ⊓
        subst1 p (varT (p + 1)) (compChain base th AhS AgS q le_rfl)).imp
        (eqF (varT p) (varT (p + 1)))] := by
    rw [hchainAlt_eq q le_rfl]
    exact .impR _ _ (Derives.andL (hUniq_chain q le_rfl))
  exact derives_allVars p (derives_allVar p _ (derives_allVar (p + 1) _ hbody))

public section

section GeneralClosures

variable {T : TheorySpec} {nMod : ℕ}

theorem esbDefinable_comp {p q : ℕ} {g : (Fin q → ℕ) → ℕ} {hs : Fin q → (Fin p → ℕ) → ℕ}
    (hNatSound : ∀ {Γ Δ}, Derives T Γ Δ → ∀ ρ : ℕ → ℕ,
      let _ := tacNatStruct T.hasCmod nMod
      (∀ φ ∈ Γ, φ.Realize ρ) → ∃ ψ ∈ Δ, ψ.Realize ρ)
    (hcmodBound : ∀ (hb : T.hasCmod = true), ∃ B : (tacLang T.hasCmod).Term ℕ, B.varFinset = ∅ ∧
      ∀ u : (tacLang T.hasCmod).Term ℕ, Derives T [] [leF (Term.func (TacFunc.cmod hb) ![u]) B])
    (hg : IsEsbDefinable T nMod g) (hhs : ∀ i, IsEsbDefinable T nMod (hs i)) :
    IsEsbDefinable T nMod (fun x => g fun i => hs i x) := by
  obtain ⟨Ag, tg, hAg_esb, hAg_fv, htg_fv, hAg_ex, hAg_uniq, hAg_nat⟩ := hg
  choose Ah th hAh_esb hAh_fv hth_fv hAh_ex hAh_uniq hAh_nat using hhs
  let base := p + 2
  let AhS (i : Fin q) : (tacLang T.hasCmod).Formula ℕ :=
    subst1 p (varT (base + i.val)) (Ah i)
  let σg : ℕ → (tacLang T.hasCmod).Term ℕ := fun v =>
    if v < q then varT (base + v) else if v = q then varT p else varT v
  let AgS : (tacLang T.hasCmod).Formula ℕ := Ag.subst σg
  let tgS : (tacLang T.hasCmod).Term ℕ := tg.subst σg
  have hAhS_esb : ∀ i, IsEsb T (AhS i) := fun i => (hAh_esb i).subst1 p _
  have hAgS_esb : IsEsb T AgS := hAg_esb.subst σg
  have hAhS_fv : ∀ i, ∀ v ∈ (AhS i).freeVarFinset, v < p ∨ v = base + i.val := fun i v hv => by
    obtain ⟨w, hw, hvw⟩ := Finset.mem_biUnion.mp (freeVarFinset_subst_subset (Ah i) _ hv)
    have hwp := hAh_fv i w hw
    by_cases hweq : w = p
    · subst hweq
      simp only [ite_true, varT_eq_var, Term.varFinset, Finset.mem_singleton] at hvw
      exact Or.inr hvw
    · simp only [ite_eq_right hweq, Term.varFinset, Finset.mem_singleton] at hvw
      subst hvw; exact Or.inl (by omega)
  have hAgS_fv : ∀ v ∈ AgS.freeVarFinset, v ≤ p ∨ (∃ i : Fin q, v = base + i.val) :=
    comp_AgS_fv hAg_fv
  have hth_not : ∀ (i : Fin q) (k : ℕ), base + k ∉ (th i).varFinset := fun i k h => by
    have := hth_fv i (base + k) h; omega
  have hAhS_ex : ∀ i : Fin q, Derives T [] [bdEx (base + i.val) (th i) (AhS i)] := by
    intro i
    have hex0 : Derives T [] [bdEx p (th i) (Ah i)] := by
      have h := derives_elim_allVars (hAh_ex i) (fun k : Fin p => varT k.val)
      have hfn : (fun v => if hv : v < p then (varT (⟨v, hv⟩ : Fin p).val :
          (tacLang T.hasCmod).Term ℕ) else varT v) = Term.var := by
        funext v; by_cases hv : v < p <;> simp [hv]
      simpa [hfn, formula_subst_var] using h
    have halpha : bdEx p (th i) (Ah i) = bdEx (base + i.val) (th i) (AhS i) := by
      have h1 := exVar_subst p (base + i.val) (leF (varT p) (th i) ⊓ Ah i) Term.var (fun y hy => by
        rw [Finset.mem_erase] at hy
        simp only [Term.varFinset, Finset.mem_singleton]
        intro heq; subst heq
        have hmem := hy.2
        rw [freeVarFinset_inf_eq, Finset.mem_union] at hmem
        rcases hmem with hle | hA
        · rcases Finset.mem_union.mp (freeVarFinset_leF_sub _ _ hle) with hvar | hth
          · simp [Term.varFinset] at hvar; omega
          · have := hth_fv i (base + i.val) hth; omega
        · have := hAh_fv i (base + i.val) hA; omega)
      rw [formula_subst_var] at h1
      change exVar p (leF (varT p) (th i) ⊓ Ah i) = _
      rw [h1]; congr 1
      change (leF (varT p) (th i)).subst _ ⊓ (Ah i).subst _ = _
      rw [subst_leF]
      have hths : (th i).subst (Function.update Term.var p (varT (base + i.val))) = th i := by
        rw [term_subst_congr (σ₂ := Term.var) fun y hy => by
          have hyp : y ≠ p := by have := hth_fv i y hy; omega
          simp [Function.update, hyp], term_subst_var]
      have hAeq : (Ah i).subst (Function.update Term.var p (varT (base + i.val))) = AhS i :=
        formula_subst_congr fun y _ => by by_cases hy : y = p <;> simp [Function.update, hy]
      simp [Term.subst, Function.update, hths, hAeq]
    rwa [← halpha]
  have hAhS_uniq_pair : ∀ (i : Fin q) (u v : (tacLang T.hasCmod).Term ℕ),
      Derives T [] [(subst1 p u (Ah i) ⊓ subst1 p v (Ah i)).imp (eqF u v)] := by
    intro i u v
    have hu0 : Derives T [] [allVar p (allVar (p + 1)
        ((Ah i ⊓ subst1 p (varT (p + 1)) (Ah i)).imp (eqF (varT p) (varT (p + 1)))))] := by
      have h := derives_elim_allVars (hAh_uniq i) (fun k : Fin p => varT k.val)
      have hfn : (fun w => if hw : w < p then (varT (⟨w, hw⟩ : Fin p).val :
          (tacLang T.hasCmod).Term ℕ) else varT w) = Term.var := by
        funext w; by_cases hw : w < p <;> simp [hw]
      simpa [hfn, formula_subst_var] using h
    let w := max (p + 2) (max (u.varFinset.sup id + 1) (v.varFinset.sup id + 1))
    have hwu : w ∉ u.varFinset := fun h => by
      have hle : w ≤ u.varFinset.sup id := Finset.le_sup (f := id) h
      omega
    have hs1 := derives_elim_allVar p u _ hu0
    have hall_s : subst1 p u (allVar (p + 1)
        ((Ah i ⊓ subst1 p (varT (p + 1)) (Ah i)).imp (eqF (varT p) (varT (p + 1))))) =
        allVar w ((subst1 p u (Ah i) ⊓ subst1 p (varT w) (Ah i)).imp (eqF u (varT w))) := by
      rw [subst1, allVar_subst (p + 1) w _ _ (fun y hy => by
        rw [Finset.mem_erase] at hy
        by_cases hyp : y = p
        · subst hyp; simp only [ite_true]; exact hwu
        · simp only [ite_eq_right hyp, Term.varFinset, Finset.mem_singleton]
          intro heq; subst heq
          have hmem := hy.2
          rw [freeVarFinset_imp_eq, freeVarFinset_inf_eq,
            Finset.mem_union, Finset.mem_union] at hmem
          rcases hmem with (h1 | h2) | h3
          · have := hAh_fv i w h1; omega
          · obtain ⟨z, hz, hwz⟩ := Finset.mem_biUnion.mp (freeVarFinset_subst_subset (Ah i) _ h2)
            by_cases hzp : z = p
            · subst hzp; simp [Term.varFinset] at hwz; omega
            · simp only [ite_eq_right hzp, Term.varFinset, Finset.mem_singleton] at hwz
              subst hwz; have := hAh_fv i w hz; omega
          · rcases Finset.mem_union.mp (freeVarFinset_eqF_sub _ _ h3) with h | h <;>
              simp [Term.varFinset] at h <;> omega)]
      congr 1
      change ((Ah i).subst _ ⊓ (subst1 p (varT (p + 1)) (Ah i)).subst _).imp
        ((eqF (varT p) (varT (p + 1))).subst _) = _
      have h1 : (Ah i).subst (Function.update (fun y => if y = p then u else Term.var y)
          (p + 1) (varT w)) = subst1 p u (Ah i) := formula_subst_congr fun y hy => by
        have hyp1 : y ≠ p + 1 := by have := hAh_fv i y hy; omega
        simp [Function.update, hyp1]
      have h2 : (subst1 p (varT (p + 1)) (Ah i)).subst
          (Function.update (fun y => if y = p then u else Term.var y) (p + 1) (varT w)) =
          subst1 p (varT w) (Ah i) := by
        simp only [subst1, formula_subst_subst]
        refine formula_subst_congr fun y hy => ?_
        by_cases hyp : y = p
        · subst hyp; simp [Term.subst, Function.update]
        · have hyp1 : y ≠ p + 1 := by have := hAh_fv i y hy; omega
          simp [hyp, Term.subst, Function.update, hyp1]
      have h3 : (eqF (varT p) (varT (p + 1))).subst
          (Function.update (fun y => if y = p then u else Term.var y) (p + 1) (varT w)) =
          eqF u (varT w) := by
        rw [subst_eqF]; simp [Term.subst, Function.update]
      rw [h1, h2, h3]
    rw [hall_s] at hs1
    have hs2 := derives_elim_allVar w v _ hs1
    have hfin : subst1 w v ((subst1 p u (Ah i) ⊓ subst1 p (varT w) (Ah i)).imp (eqF u (varT w))) =
        (subst1 p u (Ah i) ⊓ subst1 p v (Ah i)).imp (eqF u v) := by
      change (subst1 w v (subst1 p u (Ah i)) ⊓ subst1 w v (subst1 p (varT w) (Ah i))).imp
        (subst1 w v (eqF u (varT w))) = _
      have h1 : subst1 w v (subst1 p u (Ah i)) = subst1 p u (Ah i) := by
        refine subst1_of_notMem fun h => ?_
        obtain ⟨z, hz, hwz⟩ := Finset.mem_biUnion.mp (freeVarFinset_subst_subset (Ah i) _ h)
        by_cases hzp : z = p
        · subst hzp; simp only [ite_true] at hwz; exact hwu hwz
        · simp only [ite_eq_right hzp, Term.varFinset, Finset.mem_singleton] at hwz
          subst hwz; have := hAh_fv i w hz; omega
      have h2 : subst1 w v (subst1 p (varT w) (Ah i)) = subst1 p v (Ah i) := by
        simp only [subst1, formula_subst_subst]
        refine formula_subst_congr fun y hy => ?_
        by_cases hyp : y = p
        · subst hyp; simp [Term.subst]
        · have hyw : y ≠ w := by have := hAh_fv i y hy; omega
          simp [hyp, Term.subst, hyw]
      have h3 : subst1 w v (eqF u (varT w)) = eqF u v := by
        change (eqF u (varT w)).subst _ = _
        rw [subst_eqF, term_subst_ite_of_notMem hwu, subst_varT]
        simp
      rw [h1, h2, h3]
    rwa [hfin] at hs2
  have hAhS_uniq : ∀ i : Fin q, Derives T [] [bdExUnique (base + i.val) (th i) (AhS i)] := by
    intro i
    let yi := base + i.val
    let zi := freshVar yi (th i) (AhS i)
    have hsub_zi : subst1 yi (varT zi) (AhS i) = subst1 p (varT zi) (Ah i) := by
      simp only [AhS, subst1, formula_subst_subst]
      refine formula_subst_congr fun y hy => ?_
      by_cases hyp : y = p
      · subst hyp; simp [yi, Term.subst]
      · have hyi : y ≠ yi := by have := hAh_fv i y hy; omega
        simp [hyp, Term.subst, hyi]
    have hu_pair := hAhS_uniq_pair i (varT yi) (varT zi)
    rw [← hsub_zi] at hu_pair
    have hu_bd : Derives T [] [(((leF (varT yi) (th i) ⊓ AhS i) ⊓
        (leF (varT zi) (th i) ⊓ subst1 yi (varT zi) (AhS i))).imp (eqF (varT yi) (varT zi)))] := by
      refine .impR _ _ (Derives.andL (Derives.andL ?_))
      suffices h : Derives T
          [leF (varT zi) (th i) ⊓ subst1 yi (varT zi) (AhS i), AhS i]
          [eqF (varT yi) (varT zi)] by
        exact h.weakL_subset (by intro ψ hψ; simp at hψ ⊢; tauto)
      refine Derives.andL ?_
      exact Derives.mp (hu_pair.weakL_subset (by simp))
        (Derives.andR (Derives.of_mem (by simp [AhS, yi]) List.mem_cons_self)
          (Derives.of_mem (by simp) List.mem_cons_self))
    exact Derives.andR (hAhS_ex i) (derives_allVar yi _ (derives_allVar zi _ hu_bd))
  have hAf_esb := compChain_esb hAgS_esb hth_not hAhS_esb hAhS_uniq q le_rfl
  have hAf_fv : ∀ v ∈ (compChain base th AhS AgS q le_rfl).freeVarFinset, v ≤ p := fun v hv => by
    rcases compChain_fv p hAgS_fv hth_fv hAhS_fv le_rfl q le_rfl v hv with
      hle | ⟨i, hqi, _⟩
    · exact hle
    · omega
  obtain ⟨M, hMv, hMder0⟩ := term_mono_bound base hcmodBound th hth_fv tg htg_fv
  have htgS_eq : tg.subst (fun v => varT (base + v)) = tgS :=
    term_subst_congr fun v hv => by have hvq := htg_fv v hv; simp [σg, hvq]
  have hMder : Derives T (List.ofFn fun i : Fin q => leF (varT (base + i.val)) (th i))
      [leF tgS M] := htgS_eq ▸ hMder0
  have hEx_final := comp_ex_chain rfl hAg_fv htg_fv hAg_ex hth_fv hAhS_fv hAhS_ex hMv hMder
  have hUniq_final := comp_uniq_chain rfl hAg_fv hAg_uniq hAh_fv hth_fv hth_not hAhS_uniq_pair
  have hle_nat : ∀ (i : Fin q) (x : Fin p → ℕ),
      let _ := tacNatStruct T.hasCmod nMod
      hs i x ≤ (th i).realize (fun v => if h : v < p then x ⟨v, h⟩ else 0) := by
    intro i x
    let _ := tacNatStruct T.hasCmod nMod
    obtain ⟨_, hm, hr⟩ := hNatSound (hAh_ex i) (fun _ => 0) (fun _ h => nomatch h)
    rw [List.mem_singleton.mp hm, realize_allVars] at hr
    have hbd := (realize_bdEx (fun h => by have := hth_fv i p h; omega) _).mp (hr x)
    obtain ⟨y, hle, hAy⟩ := hbd
    obtain ⟨_, hmU, hrU⟩ := hNatSound (hAh_uniq i) (fun _ => 0) (fun _ h => nomatch h)
    rw [List.mem_singleton.mp hmU, realize_allVars] at hrU
    have hu := hrU x
    rw [realize_allVar] at hu
    have hu1 := hu y
    rw [realize_allVar] at hu1
    have hu' := hu1 (hs i x)
    simp only [Formula.realize_imp, Formula.realize_inf, Formula.realize_equal, realize_subst1,
      Term.realize_var, Function.update_self] at hu'
    have h1 : (Ah i).Realize (Function.update (Function.update
        (fun v => if h : v < p then x ⟨v, h⟩ else 0) p y) (p + 1) (hs i x)) :=
      (formula_realize_congr fun v hv => by
        have hvp := hAh_fv i v hv
        have hne1 : v ≠ p + 1 := by omega
        simp [Function.update, hne1]).mp hAy
    have h2 : (Ah i).Realize (Function.update (Function.update (Function.update
        (fun v => if h : v < p then x ⟨v, h⟩ else 0) p y) (p + 1) (hs i x)) p (hs i x)) :=
      (formula_realize_congr fun v hv => by
        have hvp := hAh_fv i v hv
        have hne1 : v ≠ p + 1 := by omega
        by_cases hlt : v < p
        · simp [Function.update, hne1, Nat.ne_of_lt hlt, hlt]
        · have heq : v = p := by omega
          rw [heq]; simp [Function.update]).mp (hAh_nat i x)
    have hyeq : y = hs i x := by
      simpa [Function.update, Nat.ne_of_lt (Nat.lt_succ_self p)] using hu' ⟨h1, h2⟩
    rw [hyeq] at hle
    exact hle
  have hNat_final : ∀ x : Fin p → ℕ,
      let _ := tacNatStruct T.hasCmod nMod
      (compChain base th AhS AgS q le_rfl).Realize
        (fun v => if h : v < p then x ⟨v, h⟩ else if v = p then g fun i => hs i x else 0) := by
    intro x
    let _ := tacNatStruct T.hasCmod nMod
    let ρFull : ℕ → ℕ := fun v =>
      if h : v < p then x ⟨v, h⟩
      else if v = p then g (fun i => hs i x)
      else if h2 : base ≤ v ∧ v - base < q then hs ⟨v - base, h2.2⟩ x
      else 0
    have hchain_nat : ∀ (k : ℕ) (hk : k ≤ q),
        (compChain base th AhS AgS k hk).Realize ρFull := by
      intro k hk
      induction k with
      | zero =>
        simp only [compChain, AgS, Formula.Realize, BoundedFormula.realize_subst]
        refine (formula_realize_congr ?_).mp (hAg_nat fun i => hs i x)
        intro v hv
        have hvq := hAg_fv v hv
        by_cases hlt : v < q
        · simp [σg, hlt, ρFull, show ¬ base + v < p by omega, show base + v ≠ p by omega,
            show base ≤ base + v by omega]
        · have heq : v = q := by omega
          rw [heq]; simp [σg, ρFull]
      | succ k ih =>
        simp only [compChain]
        rw [realize_bdEx (hth_not ⟨k, hk⟩ k)]
        refine ⟨hs ⟨k, hk⟩ x, ?_, ?_⟩
        · have hth_c : (th ⟨k, hk⟩).realize ρFull =
              (th ⟨k, hk⟩).realize (fun v => if h : v < p then x ⟨v, h⟩ else 0) :=
            term_realize_congr fun v hv => by have := hth_fv ⟨k, hk⟩ v hv; simp [ρFull, this]
          change hs ⟨k, hk⟩ x ≤ (th ⟨k, hk⟩).realize ρFull
          rw [hth_c]; exact hle_nat ⟨k, hk⟩ x
        · have hupd : Function.update ρFull (base + k) (hs ⟨k, hk⟩ x) = ρFull := by
            funext v; by_cases hv : v = base + k
            · subst hv
              simp [Function.update, ρFull, show ¬ base + k < p by omega,
                show base + k ≠ p by omega, show base ≤ base + k by omega, show k < q by omega]
            · simp [Function.update, hv]
          rw [hupd, Formula.realize_inf]
          refine ⟨?_, ih (Nat.le_of_succ_le hk)⟩
          simp only [AhS, realize_subst1]
          refine (formula_realize_congr ?_).mp (hAh_nat ⟨k, hk⟩ x)
          intro v hv
          have hvp := hAh_fv ⟨k, hk⟩ v hv
          by_cases hlt : v < p
          · simp [Function.update, hlt, Nat.ne_of_lt hlt, ρFull]
          · have heq : v = p := by omega
            rw [heq]
            simp [Function.update, ρFull, show ¬ base + k < p by omega,
              show base + k ≠ p by omega, show base ≤ base + k by omega, show k < q by omega]
    refine (formula_realize_congr ?_).mp (hchain_nat q le_rfl)
    intro v hv
    have hvp := hAf_fv v hv
    by_cases hlt : v < p
    · simp [ρFull, hlt]
    · have heq : v = p := by omega
      subst heq; simp [ρFull]
  exact ⟨compChain base th AhS AgS q le_rfl, M, hAf_esb, hAf_fv, hMv, hEx_final, hUniq_final,
    hNat_final⟩

end GeneralClosures

end

end Papers.arxiv_2605_23805
