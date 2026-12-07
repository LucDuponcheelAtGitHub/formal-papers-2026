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
import Mathlib.ModelTheory.Complexity
import Mathlib.Tactic.Linarith

/-!
# Representability Helpers for Sharply Bounded and `esb-∃!` Quantifiers (`arXiv:2605.23805`)
-/

namespace Papers.arxiv_2605_23805

open FirstOrder FirstOrder.Language

private abbrev consTerm {S : ExtraSchema} {α : Type*} {p : ℕ}
    (t : (algLang S).Term α) (ts : Fin p → (algLang S).Term α) :
    Fin (p + 1) → (algLang S).Term α :=
  Fin.cons (α := fun _ => (algLang S).Term α) t ts

private theorem realize_vec1 {L : FirstOrder.Language} {M : Type*} [L.Structure M] {α : Type*}
    (v : α → M) (t : L.Term α) :
    (fun i : Fin 1 => (![t] i).realize v) = ![t.realize v] := by
  funext i; fin_cases i; rfl

private theorem realize_vec2 {L : FirstOrder.Language} {M : Type*} [L.Structure M] {α : Type*}
    (v : α → M) (t₁ t₂ : L.Term α) :
    (fun i : Fin 2 => (![t₁, t₂] i).realize v) = ![t₁.realize v, t₂.realize v] := by
  funext i; fin_cases i <;> rfl

private theorem realize_elim0 {L : FirstOrder.Language} {M : Type*} [L.Structure M] {α : Type*}
    (v : α → M) :
    (fun i : Fin 0 => (Fin.elim0 i : L.Term α).realize v) = Fin.elim0 :=
  Subsingleton.elim _ _

private theorem realize_consTerm {S : ExtraSchema} {α : Type*} {p : ℕ}
    {M : Type*} [(algLang S).Structure M] (v : α → M)
    (t : (algLang S).Term α) (ts : Fin p → (algLang S).Term α) :
    (fun j : Fin (p + 1) => (consTerm t ts j).realize v) =
      Fin.cons (t.realize v) (fun k => (ts k).realize v) := by
  funext j; refine Fin.cases (by simp [consTerm]) (fun k => by simp [consTerm]) j

private theorem algNatStruct_funMap {S : ExtraSchema} {k : ℕ}
    (f : (algLang S).Functions k) (x : Fin k → ℕ) :
    @Structure.funMap (algLang S) ℕ (algNatStruct S) k f x = f.val x := rfl

private theorem algNatStruct_relMap {S : ExtraSchema} (x : Fin 2 → ℕ) :
    @Structure.RelMap (algLang S) ℕ (algNatStruct S) 2 TacRel.le x ↔ x 0 ≤ x 1 := Iff.rfl

public section

theorem sbdEx_repr_helper {T : TheorySpec} {nMod : ℕ} {S : ExtraSchema}
    (hC : TheoryCompat T nMod S) {x : ℕ} {t : (tacLang T.hasCmod).Term ℕ}
    {ψ : (tacLang T.hasCmod).Formula ℕ} (hx : x ∉ t.varFinset)
    (p : ℕ) (hp : ∀ v ∈ (sbdEx x t ψ).freeVarFinset, v < p)
    (hψ_repr : ∀ q, (∀ v ∈ ψ.freeVarFinset, v < q) →
      ∃ (f : (Fin q → ℕ) → ℕ) (hf : InODEAlg noOracles S f), (∀ z, f z ≤ 1) ∧
        ∀ (M : Type) [(algLang S).Structure M] [M ⊨ universalTheory S] [Nonempty M] (ρ : ℕ → M),
          tacRealizeIn hC.cmod_mem M ψ ρ ↔
            Structure.funMap (L := algLang S) ⟨f, hf⟩ (fun j : Fin q => ρ j.val) =
            Structure.funMap (L := algLang S) (algOneSym S) Fin.elim0) :
    ∃ (f : (Fin p → ℕ) → ℕ) (hf : InODEAlg noOracles S f), (∀ z, f z ≤ 1) ∧
      ∀ (M : Type) [(algLang S).Structure M] [M ⊨ universalTheory S] [Nonempty M] (ρ : ℕ → M),
        tacRealizeIn hC.cmod_mem M (sbdEx x t ψ) ρ ↔
          Structure.funMap (L := algLang S) ⟨f, hf⟩ (fun j : Fin p => ρ j.val) =
          Structure.funMap (L := algLang S) (algOneSym S) Fin.elim0 := by
  let q := max p (x + 1)
  have hqψ : ∀ v ∈ ψ.freeVarFinset, v < q := fun v hv => by
    by_cases hvx : v = x
    · omega
    · have := hp v (mem_freeVarFinset_bdEx_of_ne hvx hv); omega
  have hpt : ∀ v ∈ t.varFinset, v < p := fun v hv => by
    have hvx : v ≠ x := fun h => hx (h ▸ hv)
    exact hp v (mem_freeVarFinset_bdEx_term hvx (by simpa [lenT_eq_func, Term.varFinset] using hv))
  obtain ⟨fψ, hfψ, hfψ01, hrψ⟩ := hψ_repr q hqψ
  let P : (Fin (p + 1) → ℕ) → ℕ := fun args =>
    fψ (fun j : Fin q => if j.val = x then args 0
      else if h : j.val < p then args (Fin.succ ⟨j.val, h⟩) else 0)
  have hP : InODEAlg noOracles S P :=
    InODEAlg.comp hfψ fun j => by
      by_cases hj : j.val = x
      · simp only [hj, ↓reduceIte]; exact InODEAlg.proj 0
      · by_cases hjp : j.val < p
        · simp only [hj, ↓reduceIte, hjp, ↓reduceDIte]; exact InODEAlg.proj (Fin.succ ⟨j.val, hjp⟩)
        · simp only [hj, ↓reduceIte, hjp, ↓reduceDIte]; exact InODEAlg.zero _
  let tFun := tacTermFun nMod p t
  have htFun := tacTermFun_mem_odeAlg hC.cmod_mem p t
  let B : (Fin p → ℕ) → ℕ := fun y => pad 1 (tFun y)
  have hB : InODEAlg noOracles S B := inODEAlg_pad (InODEAlg.one p) htFun
  have hBlen : ∀ y, len (B y) = len (tFun y) + 1 := fun y => by simp [B, pad_eq_mul, len_two_pow]
  let gEx : (Fin p → ℕ) → ℕ := fun y =>
    if ∃ u < len (B y), P (consArg u y) ≠ 0 then 1 else 0
  have hgEx : InODEAlg noOracles S gEx := inODEAlg_exists_lt_len hB hP
  let wEx : (Fin p → ℕ) → ℕ := fun y => muLt (len (B y)) (fun u => P (consArg u y) ≠ 0)
  have hwEx : InODEAlg noOracles S wEx := inODEAlg_mu_lt_len hB hP
  refine ⟨gEx, hgEx, fun y => by simp only [gEx]; split_ifs <;> omega, fun M _ _ _ ρ => ?_⟩
  let xVec : Fin p → M := fun i => ρ i.val
  let lenTFn : (algLang S).Functions p := ⟨fun y => len (tFun y), htFun.len⟩
  have hlen_eq : Structure.funMap (L := algLang S) lenTFn xVec =
      tacTermIn hC.cmod_mem M (lenT t) ρ := by
    have ht_eq := tacTermIn_eq_algFun hC.cmod_mem M t hpt ρ
    have hMl := qf_valid_in_model (BoundedFormula.IsAtomic.equal _ _).isQF
      (φ := Term.equal (Term.func lenTFn Term.var)
        (Term.func ⟨fun z => len (z 0), (InODEAlg.proj 0).len⟩
          ![Term.func (L := algLang S) ⟨tFun, htFun⟩ Term.var]))
      (fun _ => by dsimp only; rfl) M xVec
    simp only [Formula.realize_equal, Term.realize_func, Term.realize_var, realize_vec1] at hMl
    rw [hMl, ← ht_eq]
    simp only [tacTermIn_eq_realize, lenT_eq_func, Term.realize_func, realize_vec1]; rfl
  have hP_iff : ∀ a : M, tacRealizeIn hC.cmod_mem M ψ (Function.update ρ x a) ↔
      Structure.funMap (L := algLang S) ⟨P, hP⟩ (Fin.cons a xVec) =
      Structure.funMap (L := algLang S) (algOneSym S) Fin.elim0 := fun a => by
    let ρ' : ℕ → M := fun v => if v = x then a else if h : v < p then ρ v else
      Structure.funMap (L := algLang S) (algZeroSym S) Fin.elim0
    have hcongr : tacRealizeIn hC.cmod_mem M ψ (Function.update ρ x a) ↔
        tacRealizeIn hC.cmod_mem M ψ ρ' := by
      let _ := (embedTacLang T.hasCmod nMod hC.cmod_mem).reduct M
      refine formula_realize_congr fun v hv => ?_
      by_cases hvx : v = x
      · subst hvx; simp [ρ', Function.update]
      · have hvp : v < p := hp v (mem_freeVarFinset_bdEx_of_ne hvx hv)
        simp [ρ', Function.update, hvx, hvp]
    rw [hcongr, hrψ M ρ']
    let pf : (algLang S).Formula (Fin (p + 1)) :=
      Term.equal
        (Term.func ⟨P,
          hP⟩ (consTerm (Term.var (Fin.last p)) (fun k : Fin p => Term.var k.castSucc)))
        (Term.func ⟨fψ, hfψ⟩ (fun j : Fin q =>
          if j.val = x then Term.var (Fin.last p)
          else if h : j.val < p then Term.var (Fin.castSucc ⟨j.val, h⟩)
          else Term.func (algZeroSym S) Fin.elim0))
    have hMp := qf_valid_in_model (BoundedFormula.IsAtomic.equal _ _).isQF (φ := pf)
      (fun z => by
        dsimp only
        simp only [pf, P, algZeroSym_eq_mk, Formula.realize_equal, Term.realize_func,
          algNatStruct_funMap, realize_consTerm, Term.realize_var]
        congr 1; funext j
        by_cases h1 : j.val = x
        · simp [h1]
        · by_cases h2 : j.val < p
          · simp only [h1, ↓reduceIte, h2, ↓reduceDIte, Fin.cons_succ, Term.realize_var]
          · simp [h1, h2, algNatStruct_funMap]) M (Fin.snoc xVec a)
    simp only [pf, Formula.realize_equal, Term.realize_func, realize_consTerm,
      Term.realize_var, Fin.snoc_last, Fin.snoc_castSucc] at hMp
    have hc2 : (fun j : Fin q =>
        (if j.val = x then Term.var (Fin.last p)
         else if h : j.val < p then Term.var (Fin.castSucc ⟨j.val, h⟩)
         else Term.func (algZeroSym S) Fin.elim0).realize (Fin.snoc xVec a)) =
        fun j : Fin q => ρ' j.val := by
      funext j
      by_cases h1 : j.val = x
      · simp [h1, ρ']
      · by_cases h2 : j.val < p
        · simp only [h1, ↓reduceIte, h2, ↓reduceDIte, Term.realize_var, Fin.snoc_castSucc, ρ', xVec]
        · simp [h1, h2, ρ', realize_elim0]
    rw [hc2] at hMp
    rw [hMp]
  let _ := (embedTacLang T.hasCmod nMod hC.cmod_mem).reduct M
  rw [tacRealizeIn_iff_realize, sbdEx_eq_bdEx, realize_bdEx (by simpa [lenT_eq_func,
    Term.varFinset] using hx)]
  constructor
  · rintro ⟨a, hale, hψa⟩
    have hPa : Structure.funMap (L := algLang S) ⟨P, hP⟩ (Fin.cons a xVec) =
        Structure.funMap (L := algLang S) (algOneSym S) Fin.elim0 := (hP_iff a).mp hψa
    -- Universal sentence (i): `u ≤ len(tFun y) ∧ P(u, y) = 1 → gEx y = 1`.
    let u1 : (algLang S).Formula (Fin (p + 1)) :=
      (Relations.formula TacRel.le ![Term.var (Fin.last p),
          Term.func lenTFn (fun k : Fin p => Term.var k.castSucc)] ⊓
        Term.equal (Term.func ⟨P, hP⟩ (consTerm (Term.var (Fin.last p))
          (fun k : Fin p => Term.var k.castSucc))) (Term.func (algOneSym S) Fin.elim0)).imp
      (Term.equal (Term.func ⟨gEx, hgEx⟩ (fun k : Fin p => Term.var k.castSucc))
        (Term.func (algOneSym S) Fin.elim0))
    have hM1 := qf_valid_in_model (φ := u1)
      (BoundedFormula.IsQF.imp
        (BoundedFormula.IsQF.inf (BoundedFormula.IsAtomic.rel _ _).isQF
          (BoundedFormula.IsAtomic.equal _ _).isQF)
        (BoundedFormula.IsAtomic.equal _ _).isQF)
      (fun z => by
        dsimp only
        simp only [u1, lenTFn, gEx, algOneSym_eq_mk, Formula.realize_imp, Formula.realize_inf,
          Formula.realize_rel, Formula.realize_equal, Term.realize_func, Term.realize_var,
          realize_vec2, realize_elim0, realize_consTerm, algNatStruct_funMap,
          algNatStruct_relMap, Matrix.cons_val_zero, Matrix.cons_val_one]
        rintro ⟨hle, hP1⟩
        have hex : ∃ u < len (B (fun k : Fin p => z k.castSucc)),
            P (consArg u (fun k : Fin p => z k.castSucc)) ≠ 0 :=
          ⟨z (Fin.last p), by rw [hBlen]; omega, by
            change P (Fin.cons (z (Fin.last p)) (fun k : Fin p => z k.castSucc)) ≠ 0; omega⟩
        rw [ite_eq_left hex]) M (Fin.snoc xVec a)
    simp only [u1, Formula.realize_imp, Formula.realize_inf, Formula.realize_rel,
      Formula.realize_equal, Term.realize_func, Term.realize_var, realize_vec2, realize_elim0,
      realize_consTerm, Fin.snoc_last, Fin.snoc_castSucc] at hM1
    exact hM1 ⟨by rw [hlen_eq]; exact hale, hPa⟩
  · intro hg1
    -- Universal sentence (ii): `gEx y = 1 → wEx y ≤ len(tFun y) ∧ P(wEx y, y) = 1`.
    let u2 : (algLang S).Formula (Fin p) :=
      (Term.equal (Term.func (L := algLang S) ⟨gEx, hgEx⟩ Term.var)
        (Term.func (algOneSym S) Fin.elim0)).imp
      (Relations.formula TacRel.le
        ![Term.func (L := algLang S) ⟨wEx, hwEx⟩ Term.var, Term.func lenTFn Term.var] ⊓
        Term.equal (Term.func (L := algLang S) ⟨P, hP⟩
          (consTerm (Term.func (L := algLang S) ⟨wEx, hwEx⟩ Term.var) Term.var))
          (Term.func (algOneSym S) Fin.elim0))
    have hM2 := qf_valid_in_model (φ := u2)
      (BoundedFormula.IsQF.imp (BoundedFormula.IsAtomic.equal _ _).isQF
        (BoundedFormula.IsQF.inf (BoundedFormula.IsAtomic.rel _ _).isQF
          (BoundedFormula.IsAtomic.equal _ _).isQF))
      (fun y => by
        dsimp only
        simp only [u2, gEx, wEx, lenTFn, algOneSym_eq_mk, Formula.realize_imp, Formula.realize_inf,
          Formula.realize_rel, Formula.realize_equal, Term.realize_func, Term.realize_var,
          realize_vec2, realize_elim0, realize_consTerm, algNatStruct_funMap,
          algNatStruct_relMap, Matrix.cons_val_zero, Matrix.cons_val_one]
        intro h1
        have hex : ∃ u < len (B y), P (consArg u y) ≠ 0 := by
          by_contra hno; rw [ite_eq_right hno] at h1; omega
        obtain ⟨hwlt, hwP, _⟩ := muLt_spec hex
        have h01 : P (consArg (wEx y) y) ≤ 1 := hfψ01 _
        change wEx y ≤ len (tFun y) ∧ P (consArg (wEx y) y) = 1
        dsimp only [wEx] at h01 ⊢
        have hBl := hBlen y
        refine ⟨by omega, by omega⟩) M xVec
    simp only [u2, Formula.realize_imp, Formula.realize_inf, Formula.realize_rel,
      Formula.realize_equal, Term.realize_func, Term.realize_var, realize_vec2,
      realize_elim0, realize_consTerm] at hM2
    obtain ⟨hwle, hwP⟩ := hM2 hg1
    exact ⟨Structure.funMap (L := algLang S) ⟨wEx, hwEx⟩ xVec,
      by rw [hlen_eq] at hwle; exact hwle, (hP_iff _).mpr hwP⟩

theorem sbdAll_repr_helper {T : TheorySpec} {nMod : ℕ} {S : ExtraSchema}
    (hC : TheoryCompat T nMod S) {x : ℕ} {t : (tacLang T.hasCmod).Term ℕ}
    {ψ : (tacLang T.hasCmod).Formula ℕ} (hx : x ∉ t.varFinset)
    (p : ℕ) (hp : ∀ v ∈ (sbdAll x t ψ).freeVarFinset, v < p)
    (hψ_repr : ∀ q, (∀ v ∈ ψ.freeVarFinset, v < q) →
      ∃ (f : (Fin q → ℕ) → ℕ) (hf : InODEAlg noOracles S f), (∀ z, f z ≤ 1) ∧
        ∀ (M : Type) [(algLang S).Structure M] [M ⊨ universalTheory S] [Nonempty M] (ρ : ℕ → M),
          tacRealizeIn hC.cmod_mem M ψ ρ ↔
            Structure.funMap (L := algLang S) ⟨f, hf⟩ (fun j : Fin q => ρ j.val) =
            Structure.funMap (L := algLang S) (algOneSym S) Fin.elim0) :
    ∃ (f : (Fin p → ℕ) → ℕ) (hf : InODEAlg noOracles S f), (∀ z, f z ≤ 1) ∧
      ∀ (M : Type) [(algLang S).Structure M] [M ⊨ universalTheory S] [Nonempty M] (ρ : ℕ → M),
        tacRealizeIn hC.cmod_mem M (sbdAll x t ψ) ρ ↔
          Structure.funMap (L := algLang S) ⟨f, hf⟩ (fun j : Fin p => ρ j.val) =
          Structure.funMap (L := algLang S) (algOneSym S) Fin.elim0 := by
  let q := max p (x + 1)
  have hqψ : ∀ v ∈ ψ.freeVarFinset, v < q := fun v hv => by
    by_cases hvx : v = x
    · omega
    · have := hp v (mem_freeVarFinset_bdAll_of_ne hvx hv); omega
  have hpt : ∀ v ∈ t.varFinset, v < p := fun v hv => by
    have hvx : v ≠ x := fun h => hx (h ▸ hv)
    exact hp v (mem_freeVarFinset_bdAll_term hvx (by simpa [lenT_eq_func, Term.varFinset] using hv))
  obtain ⟨fψ, hfψ, hfψ01, hrψ⟩ := hψ_repr q hqψ
  let P : (Fin (p + 1) → ℕ) → ℕ := fun args =>
    fψ (fun j : Fin q => if j.val = x then args 0
      else if h : j.val < p then args (Fin.succ ⟨j.val, h⟩) else 0)
  have hP : InODEAlg noOracles S P :=
    InODEAlg.comp hfψ fun j => by
      by_cases hj : j.val = x
      · simp only [hj, ↓reduceIte]; exact InODEAlg.proj 0
      · by_cases hjp : j.val < p
        · simp only [hj, ↓reduceIte, hjp, ↓reduceDIte]; exact InODEAlg.proj (Fin.succ ⟨j.val, hjp⟩)
        · simp only [hj, ↓reduceIte, hjp, ↓reduceDIte]; exact InODEAlg.zero _
  let Pneg : (Fin (p + 1) → ℕ) → ℕ := fun args => cosgNat (P args)
  have hPneg : InODEAlg noOracles S Pneg := hP.cosg
  let tFun := tacTermFun nMod p t
  have htFun := tacTermFun_mem_odeAlg hC.cmod_mem p t
  let B : (Fin p → ℕ) → ℕ := fun y => pad 1 (tFun y)
  have hB : InODEAlg noOracles S B := inODEAlg_pad (InODEAlg.one p) htFun
  have hBlen : ∀ y, len (B y) = len (tFun y) + 1 := fun y => by simp [B, pad_eq_mul, len_two_pow]
  let gAll : (Fin p → ℕ) → ℕ := fun y =>
    if ∀ u < len (B y), P (consArg u y) ≠ 0 then 1 else 0
  have hgAll : InODEAlg noOracles S gAll := inODEAlg_forall_lt_len hB hP
  let wCtr : (Fin p → ℕ) → ℕ := fun y => muLt (len (B y)) (fun u => Pneg (consArg u y) ≠ 0)
  have hwCtr : InODEAlg noOracles S wCtr := inODEAlg_mu_lt_len hB hPneg
  refine ⟨gAll, hgAll, fun y => by simp only [gAll]; split_ifs <;> omega, fun M _ _ _ ρ => ?_⟩
  let xVec : Fin p → M := fun i => ρ i.val
  let lenTFn : (algLang S).Functions p := ⟨fun y => len (tFun y), htFun.len⟩
  have hlen_eq : Structure.funMap (L := algLang S) lenTFn xVec =
      tacTermIn hC.cmod_mem M (lenT t) ρ := by
    have ht_eq := tacTermIn_eq_algFun hC.cmod_mem M t hpt ρ
    have hMl := qf_valid_in_model (BoundedFormula.IsAtomic.equal _ _).isQF
      (φ := Term.equal (Term.func lenTFn Term.var)
        (Term.func ⟨fun z => len (z 0), (InODEAlg.proj 0).len⟩
          ![Term.func (L := algLang S) ⟨tFun, htFun⟩ Term.var]))
      (fun _ => by dsimp only; rfl) M xVec
    simp only [Formula.realize_equal, Term.realize_func, Term.realize_var, realize_vec1] at hMl
    rw [hMl, ← ht_eq]
    simp only [tacTermIn_eq_realize, lenT_eq_func, Term.realize_func, realize_vec1]; rfl
  have hP_iff : ∀ a : M, tacRealizeIn hC.cmod_mem M ψ (Function.update ρ x a) ↔
      Structure.funMap (L := algLang S) ⟨P, hP⟩ (Fin.cons a xVec) =
      Structure.funMap (L := algLang S) (algOneSym S) Fin.elim0 := fun a => by
    let ρ' : ℕ → M := fun v => if v = x then a else if h : v < p then ρ v else
      Structure.funMap (L := algLang S) (algZeroSym S) Fin.elim0
    have hcongr : tacRealizeIn hC.cmod_mem M ψ (Function.update ρ x a) ↔
        tacRealizeIn hC.cmod_mem M ψ ρ' := by
      let _ := (embedTacLang T.hasCmod nMod hC.cmod_mem).reduct M
      refine formula_realize_congr fun v hv => ?_
      by_cases hvx : v = x
      · subst hvx; simp [ρ', Function.update]
      · have hvp : v < p := hp v (mem_freeVarFinset_bdAll_of_ne hvx hv)
        simp [ρ', Function.update, hvx, hvp]
    rw [hcongr, hrψ M ρ']
    let pf : (algLang S).Formula (Fin (p + 1)) :=
      Term.equal
        (Term.func ⟨P,
          hP⟩ (consTerm (Term.var (Fin.last p)) (fun k : Fin p => Term.var k.castSucc)))
        (Term.func ⟨fψ, hfψ⟩ (fun j : Fin q =>
          if j.val = x then Term.var (Fin.last p)
          else if h : j.val < p then Term.var (Fin.castSucc ⟨j.val, h⟩)
          else Term.func (algZeroSym S) Fin.elim0))
    have hMp := qf_valid_in_model (BoundedFormula.IsAtomic.equal _ _).isQF (φ := pf)
      (fun z => by
        dsimp only
        simp only [pf, P, algZeroSym_eq_mk, Formula.realize_equal, Term.realize_func,
          algNatStruct_funMap, realize_consTerm, Term.realize_var]
        congr 1; funext j
        by_cases h1 : j.val = x
        · simp [h1]
        · by_cases h2 : j.val < p
          · simp only [h1, ↓reduceIte, h2, ↓reduceDIte, Fin.cons_succ, Term.realize_var]
          · simp [h1, h2, algNatStruct_funMap]) M (Fin.snoc xVec a)
    simp only [pf, Formula.realize_equal, Term.realize_func, realize_consTerm,
      Term.realize_var, Fin.snoc_last, Fin.snoc_castSucc] at hMp
    have hc2 : (fun j : Fin q =>
        (if j.val = x then Term.var (Fin.last p)
         else if h : j.val < p then Term.var (Fin.castSucc ⟨j.val, h⟩)
         else Term.func (algZeroSym S) Fin.elim0).realize (Fin.snoc xVec a)) =
        fun j : Fin q => ρ' j.val := by
      funext j
      by_cases h1 : j.val = x
      · simp [h1, ρ']
      · by_cases h2 : j.val < p
        · simp only [h1, ↓reduceIte, h2, ↓reduceDIte, Term.realize_var, Fin.snoc_castSucc, ρ', xVec]
        · simp [h1, h2, ρ', realize_elim0]
    rw [hc2] at hMp; rw [hMp]
  let _ := (embedTacLang T.hasCmod nMod hC.cmod_mem).reduct M
  rw [tacRealizeIn_iff_realize, sbdAll_eq_bdAll, realize_bdAll (by simpa [lenT_eq_func,
    Term.varFinset] using hx)]
  constructor
  · intro hall
    by_contra hne
    let u2 : (algLang S).Formula (Fin p) :=
      (Term.equal (Term.func (L := algLang S) ⟨gAll, hgAll⟩ Term.var)
        (Term.func (algOneSym S) Fin.elim0)).not.imp
      (Relations.formula TacRel.le
        ![Term.func (L := algLang S) ⟨wCtr, hwCtr⟩ Term.var, Term.func lenTFn Term.var] ⊓
        (Term.equal (Term.func (L := algLang S) ⟨P, hP⟩
          (consTerm (Term.func (L := algLang S) ⟨wCtr, hwCtr⟩ Term.var) Term.var))
          (Term.func (algOneSym S) Fin.elim0)).not)
    have hM2 := qf_valid_in_model (φ := u2)
      (BoundedFormula.IsQF.imp (BoundedFormula.IsAtomic.equal _ _).isQF.not
        (BoundedFormula.IsQF.inf (BoundedFormula.IsAtomic.rel _ _).isQF
          (BoundedFormula.IsAtomic.equal _ _).isQF.not))
      (fun y => by
        dsimp only
        simp only [u2, gAll, wCtr, lenTFn, algOneSym_eq_mk, Formula.realize_imp,
          Formula.realize_inf,
          Formula.realize_not, Formula.realize_rel, Formula.realize_equal, Term.realize_func,
          Term.realize_var, realize_vec2, realize_elim0, realize_consTerm, algNatStruct_funMap,
          algNatStruct_relMap, Matrix.cons_val_zero, Matrix.cons_val_one]
        intro hnot1
        have hex : ∃ u < len (B y), Pneg (consArg u y) ≠ 0 := by
          by_contra hno; push Not at hno
          apply hnot1; rw [ite_eq_left fun u hu => by
            intro h0
            have h0' : P (consArg u y) = 0 := h0
            have := hno u hu
            simp [Pneg, h0', cosgNat_eq_sub, sgNat_eq_ite] at this]
        obtain ⟨hwlt, hwPn, _⟩ := muLt_spec hex
        change wCtr y ≤ len (tFun y) ∧ P (consArg (wCtr y) y) ≠ 1
        dsimp only [wCtr]
        have hBl := hBlen y
        refine ⟨by omega, ?_⟩
        intro hP1; apply hwPn
        change cosgNat (P (consArg (muLt (len (B y)) fun u => Pneg (consArg u y) ≠ 0) y)) = 0
        rw [hP1]; decide) M xVec
    simp only [u2, Formula.realize_imp, Formula.realize_inf, Formula.realize_not,
      Formula.realize_rel, Formula.realize_equal, Term.realize_func, Term.realize_var,
      realize_vec2, realize_elim0, realize_consTerm] at hM2
    obtain ⟨hwle, hwPn⟩ := hM2 hne
    exact hwPn ((hP_iff _).mp (hall _ (by rw [hlen_eq] at hwle; exact hwle)))
  · intro hg1 a hale
    change tacRealizeIn hC.cmod_mem M ψ (Function.update ρ x a)
    rw [hP_iff a]
    let u1 : (algLang S).Formula (Fin (p + 1)) :=
      (Term.equal (Term.func (L := algLang S) ⟨gAll, hgAll⟩
          (fun k : Fin p => Term.var k.castSucc))
          (Term.func (algOneSym S) Fin.elim0) ⊓
        Relations.formula TacRel.le ![Term.var (Fin.last p),
          Term.func lenTFn (fun k : Fin p => Term.var k.castSucc)]).imp
      (Term.equal (Term.func (L := algLang S) ⟨P, hP⟩ (consTerm (Term.var (Fin.last p))
        (fun k : Fin p => Term.var k.castSucc))) (Term.func (algOneSym S) Fin.elim0))
    have hM1 := qf_valid_in_model (φ := u1)
      (BoundedFormula.IsQF.imp
        (BoundedFormula.IsQF.inf (BoundedFormula.IsAtomic.equal _ _).isQF
          (BoundedFormula.IsAtomic.rel _ _).isQF)
        (BoundedFormula.IsAtomic.equal _ _).isQF)
      (fun z => by
        dsimp only
        simp only [u1, gAll, lenTFn, algOneSym_eq_mk, Formula.realize_imp, Formula.realize_inf,
          Formula.realize_rel, Formula.realize_equal, Term.realize_func, Term.realize_var,
          realize_vec2, realize_elim0, realize_consTerm, algNatStruct_funMap,
          algNatStruct_relMap, Matrix.cons_val_zero, Matrix.cons_val_one]
        rintro ⟨h1, hle⟩
        have hall : ∀ u < len (B (fun k : Fin p => z k.castSucc)),
            P (consArg u (fun k : Fin p => z k.castSucc)) ≠ 0 := by
          by_contra hno; rw [ite_eq_right hno] at h1; omega
        have hne0 := hall (z (Fin.last p)) (by rw [hBlen]; omega)
        have h01 : P (consArg (z (Fin.last p)) (fun k : Fin p => z k.castSucc)) ≤ 1 := hfψ01 _
        change P (consArg (z (Fin.last p)) (fun k : Fin p => z k.castSucc)) = 1
        omega) M (Fin.snoc xVec a)
    simp only [u1, Formula.realize_imp, Formula.realize_inf, Formula.realize_rel,
      Formula.realize_equal, Term.realize_func, Term.realize_var, realize_vec2, realize_elim0,
      realize_consTerm, Fin.snoc_last, Fin.snoc_castSucc] at hM1
    exact hM1 ⟨hg1, by rw [hlen_eq]; exact hale⟩

theorem exUnique_repr_helper {T : TheorySpec} {nMod : ℕ} {S : ExtraSchema}
    (hC : TheoryCompat T nMod S) {x : ℕ} {s : (tacLang T.hasCmod).Term ℕ}
    {A B : (tacLang T.hasCmod).Formula ℕ} (hx : x ∉ s.varFinset)
    (p : ℕ) (hpA : ∀ v ∈ A.freeVarFinset, v ≠ x → v < p)
    (hpB : ∀ v ∈ B.freeVarFinset, v ≠ x → v < p)
    (hps : ∀ v ∈ s.varFinset, v < p)
    (hA_repr : ∀ q, (∀ v ∈ A.freeVarFinset, v < q) →
      ∃ (f : (Fin q → ℕ) → ℕ) (hf : InODEAlg noOracles S f), (∀ z, f z ≤ 1) ∧
        ∀ (M : Type) [(algLang S).Structure M] [M ⊨ universalTheory S] [Nonempty M] (ρ : ℕ → M),
          tacRealizeIn hC.cmod_mem M A ρ ↔
            Structure.funMap (L := algLang S) ⟨f, hf⟩ (fun j : Fin q => ρ j.val) =
            Structure.funMap (L := algLang S) (algOneSym S) Fin.elim0)
    (hB_repr : ∀ q, (∀ v ∈ B.freeVarFinset, v < q) →
      ∃ (f : (Fin q → ℕ) → ℕ) (hf : InODEAlg noOracles S f), (∀ z, f z ≤ 1) ∧
        ∀ (M : Type) [(algLang S).Structure M] [M ⊨ universalTheory S] [Nonempty M] (ρ : ℕ → M),
          tacRealizeIn hC.cmod_mem M B ρ ↔
            Structure.funMap (L := algLang S) ⟨f, hf⟩ (fun j : Fin q => ρ j.val) =
            Structure.funMap (L := algLang S) (algOneSym S) Fin.elim0)
    (huniq_sem : ∀ (M : Type) [(algLang S).Structure M] [M ⊨ universalTheory S] [Nonempty M]
      (ρ : ℕ → M), tacRealizeIn hC.cmod_mem M (bdExUnique x s A) ρ) :
    ∃ (f : (Fin p → ℕ) → ℕ) (hf : InODEAlg noOracles S f), (∀ z, f z ≤ 1) ∧
      (∀ (M : Type) [(algLang S).Structure M] [M ⊨ universalTheory S] [Nonempty M] (ρ : ℕ → M),
        tacRealizeIn hC.cmod_mem M (bdEx x s (A ⊓ B)) ρ ↔
          Structure.funMap (L := algLang S) ⟨f, hf⟩ (fun j : Fin p => ρ j.val) =
          Structure.funMap (L := algLang S) (algOneSym S) Fin.elim0) ∧
      (∀ (M : Type) [(algLang S).Structure M] [M ⊨ universalTheory S] [Nonempty M] (ρ : ℕ → M),
        tacRealizeIn hC.cmod_mem M (bdAll x s (A.imp B)) ρ ↔
          Structure.funMap (L := algLang S) ⟨f, hf⟩ (fun j : Fin p => ρ j.val) =
          Structure.funMap (L := algLang S) (algOneSym S) Fin.elim0) := by
  let q := max p (x + 1)
  have hqA : ∀ v ∈ A.freeVarFinset, v < q := fun v hv => by
    by_cases hvx : v = x; · omega
    have := hpA v hv hvx; omega
  have hqB : ∀ v ∈ B.freeVarFinset, v < q := fun v hv => by
    by_cases hvx : v = x; · omega
    have := hpB v hv hvx; omega
  obtain ⟨fA, hfA, hfA01, hrA⟩ := hA_repr q hqA
  obtain ⟨fB, hfB, hfB01, hrB⟩ := hB_repr q hqB
  let PA : (Fin (p + 1) → ℕ) → ℕ := fun args =>
    fA (fun j : Fin q => if j.val = x then args 0
      else if h : j.val < p then args (Fin.succ ⟨j.val, h⟩) else 0)
  have hPA : InODEAlg noOracles S PA :=
    InODEAlg.comp hfA fun j => by
      by_cases hj : j.val = x
      · simp only [hj, ↓reduceIte]; exact InODEAlg.proj 0
      · by_cases hjp : j.val < p
        · simp only [hj, ↓reduceIte, hjp, ↓reduceDIte]; exact InODEAlg.proj (Fin.succ ⟨j.val, hjp⟩)
        · simp only [hj, ↓reduceIte, hjp, ↓reduceDIte]; exact InODEAlg.zero _
  let PB : (Fin (p + 1) → ℕ) → ℕ := fun args =>
    fB (fun j : Fin q => if j.val = x then args 0
      else if h : j.val < p then args (Fin.succ ⟨j.val, h⟩) else 0)
  have hPB : InODEAlg noOracles S PB :=
    InODEAlg.comp hfB fun j => by
      by_cases hj : j.val = x
      · simp only [hj, ↓reduceIte]; exact InODEAlg.proj 0
      · by_cases hjp : j.val < p
        · simp only [hj, ↓reduceIte, hjp, ↓reduceDIte]; exact InODEAlg.proj (Fin.succ ⟨j.val, hjp⟩)
        · simp only [hj, ↓reduceIte, hjp, ↓reduceDIte]; exact InODEAlg.zero _
  let sFun := tacTermFun nMod p s
  have hsFun := tacTermFun_mem_odeAlg hC.cmod_mem p s
  -- Extract a global Skolem function `w ∈ InODEAlg noOracles S` via `herbrand_witness_multi`.
  have hvalid_ex : ∀ (M : Type) [(algLang S).Structure M] [M ⊨ universalTheory S] [Nonempty M]
      (a : Fin p → M), (⊤ : (algLang S).Formula (Fin p)).Realize a →
      ∃ (j : Fin 1) (y : M),
        Structure.RelMap (L := algLang S) TacRel.le
          ![y, (Term.func (L := algLang S) ⟨sFun, hsFun⟩ Term.var).realize a] ∧
        (Term.equal (Term.func (L := algLang S) ⟨PA, hPA⟩ (consTerm (Term.var (Fin.last p))
            (fun k : Fin p => Term.var k.castSucc)))
          (Term.func (algOneSym S) Fin.elim0)).Realize (Fin.snoc a y) := by
    intro M _ _ _ a _
    let ρ : ℕ → M := fun v => if h : v < p then a ⟨v, h⟩ else
      Structure.funMap (L := algLang S) (algZeroSym S) Fin.elim0
    have hr := huniq_sem M ρ
    let _ := (embedTacLang T.hasCmod nMod hC.cmod_mem).reduct M
    rw [tacRealizeIn_iff_realize, realize_bdExUnique hx] at hr
    obtain ⟨y, ⟨hle, hAy⟩, _⟩ := hr
    have hs_eq := tacTermIn_eq_algFun hC.cmod_mem M s hps ρ
    have hρ_vec : (fun i : Fin p => ρ i.val) = a := by funext i; simp [ρ, i.isLt]
    rw [hρ_vec] at hs_eq
    refine ⟨0, y, by rw [Term.realize_func]; simp only [Term.realize_var]; rw [← hs_eq]; exact hle,
      ?_⟩
    -- Show `PA(y, a) = 1` from `A(update ρ x y)`.
    have hA1 := (hrA M (Function.update ρ x y)).mp hAy
    have hMp := qf_valid_in_model (BoundedFormula.IsAtomic.equal _ _).isQF
      (φ := Term.equal
        (Term.func (L := algLang S) ⟨PA,
          hPA⟩ (consTerm (Term.var (Fin.last p)) (fun k : Fin p => Term.var k.castSucc)))
        (Term.func (L := algLang S) ⟨fA, hfA⟩ (fun j : Fin q =>
          if j.val = x then Term.var (Fin.last p)
          else if h : j.val < p then Term.var (Fin.castSucc ⟨j.val, h⟩)
          else Term.func (algZeroSym S) Fin.elim0)))
      (fun z => by
        dsimp only
        simp only [PA, algZeroSym_eq_mk, Formula.realize_equal, Term.realize_func,
          algNatStruct_funMap,
          realize_consTerm, Term.realize_var]
        congr 1; funext j
        by_cases h1 : j.val = x
        · simp [h1]
        · by_cases h2 : j.val < p
          · simp only [h1, ↓reduceIte, h2, ↓reduceDIte, Fin.cons_succ, Term.realize_var]
          · simp [h1, h2, algNatStruct_funMap]) M
        (Fin.snoc a y)
    simp only [Formula.realize_equal, Term.realize_func, realize_elim0] at hMp ⊢
    have hc2 : (fun j : Fin q =>
        (if j.val = x then Term.var (Fin.last p)
         else if h : j.val < p then Term.var (Fin.castSucc ⟨j.val, h⟩)
         else Term.func (algZeroSym S) Fin.elim0).realize (Fin.snoc a y)) =
        fun j : Fin q => (Function.update ρ x y) j.val := by
      funext j
      by_cases h1 : j.val = x
      · simp [h1, Function.update]
      · by_cases h2 : j.val < p
        · simp only [h1, ↓reduceIte, h2, ↓reduceDIte, Term.realize_var, Fin.snoc_castSucc, ρ,
            Function.update]
        · simp [h1, h2, ρ, Function.update, realize_elim0]
    rw [hc2] at hMp; exact hMp.trans hA1
  obtain ⟨wFam, hwAlg, hwSpec⟩ := herbrand_witness_multi (p := p) (m := 1)
    BoundedFormula.IsQF.top (fun _ => (BoundedFormula.IsAtomic.equal _ _).isQF) hvalid_ex
  let w := wFam 0
  have hw : InODEAlg noOracles S w := hwAlg 0
  let f : (Fin p → ℕ) → ℕ := fun a => PB (consArg (w a) a)
  have hf : InODEAlg noOracles S f :=
    InODEAlg.comp hPB (fun j => Fin.cases hw (fun i => InODEAlg.proj i) j)
  have hboth : ∀ (M : Type) [(algLang S).Structure M] [M ⊨ universalTheory S] [Nonempty M] (ρ : ℕ →
    M),
      (tacRealizeIn hC.cmod_mem M (bdEx x s (A ⊓ B)) ρ ↔
        Structure.funMap (L := algLang S) ⟨f, hf⟩ (fun j : Fin p => ρ j.val) =
        Structure.funMap (L := algLang S) (algOneSym S) Fin.elim0) ∧
      (tacRealizeIn hC.cmod_mem M (bdAll x s (A.imp B)) ρ ↔
        Structure.funMap (L := algLang S) ⟨f, hf⟩ (fun j : Fin p => ρ j.val) =
        Structure.funMap (L := algLang S) (algOneSym S) Fin.elim0) := by
    intro M _ _ _ ρ
    let a : Fin p → M := fun i => ρ i.val
    let ρ' : ℕ → M := fun v => if h : v < p then ρ v else
      Structure.funMap (L := algLang S) (algZeroSym S) Fin.elim0
    -- Universal transfer: `w(a) ≤ sFun(a) ∧ PA(w(a), a) = 1` holds in `M`.
    have hwM := qf_valid_in_model
      (BoundedFormula.IsQF.inf (BoundedFormula.IsAtomic.rel _ _).isQF
        (BoundedFormula.IsAtomic.equal _ _).isQF)
      (φ := Relations.formula TacRel.le ![Term.func (L := algLang S) ⟨w, hw⟩ Term.var,
        Term.func (L := algLang S) ⟨sFun, hsFun⟩ Term.var] ⊓
        Term.equal (Term.func (L := algLang S) ⟨PA, hPA⟩
          (consTerm (Term.func (L := algLang S) ⟨w, hw⟩ Term.var) Term.var))
          (Term.func (algOneSym S) Fin.elim0))
      (fun x₀ => by
        dsimp only
        obtain ⟨j, hle, hgl⟩ := hwSpec x₀ (by simp [Formula.Realize])
        rw [Subsingleton.elim j 0] at hle hgl
        simp only [Formula.Realize, BoundedFormula.realize_bdEqual, Term.realize_relabel,
          Sum.elim_comp_inl, Term.realize_func, Term.realize_var, realize_elim0, realize_consTerm,
          algNatStruct_funMap, Fin.snoc_last, Fin.snoc_castSucc] at hle hgl
        simp only [Formula.realize_inf, Formula.realize_rel, Formula.realize_equal,
          Term.realize_func, Term.realize_var, realize_vec2, realize_elim0, realize_consTerm,
          algNatStruct_funMap, algNatStruct_relMap, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact ⟨hle, hgl⟩) M a
    -- Uniqueness in `M` from `huniq`:
    have hrU := huniq_sem M ρ
    let _ := (embedTacLang T.hasCmod nMod hC.cmod_mem).reduct M
    rw [tacRealizeIn_iff_realize, realize_bdExUnique hx] at hrU
    obtain ⟨yU, ⟨hyU_le, hyU_A⟩, hyU_uniq⟩ := hrU
    have hPA_iff : ∀ v : M, tacRealizeIn hC.cmod_mem M A (Function.update ρ x v) ↔
        Structure.funMap (L := algLang S) ⟨PA, hPA⟩ (Fin.cons v a) =
        Structure.funMap (L := algLang S) (algOneSym S) Fin.elim0 := fun v => by
      have hcg : tacRealizeIn hC.cmod_mem M A (Function.update ρ x v) ↔
          tacRealizeIn hC.cmod_mem M A (Function.update ρ' x v) :=
        formula_realize_congr fun u hu => by
          by_cases hux : u = x
          · subst hux; simp [Function.update]
          · have hup : u < p := hpA u hu hux
            simp [ρ', Function.update, hux, hup]
      rw [hcg, hrA M (Function.update ρ' x v)]
      have hMp := qf_valid_in_model (BoundedFormula.IsAtomic.equal _ _).isQF
        (φ := Term.equal
          (Term.func (L := algLang S) ⟨PA,
            hPA⟩ (consTerm (Term.var (Fin.last p)) (fun k : Fin p => Term.var k.castSucc)))
          (Term.func (L := algLang S) ⟨fA, hfA⟩ (fun j : Fin q =>
            if j.val = x then Term.var (Fin.last p)
            else if h : j.val < p then Term.var (Fin.castSucc ⟨j.val, h⟩)
            else Term.func (algZeroSym S) Fin.elim0)))
        (fun z => by
          dsimp only
          simp only [PA, algZeroSym_eq_mk, Formula.realize_equal, Term.realize_func,
            algNatStruct_funMap,
            realize_consTerm, Term.realize_var]
          congr 1; funext j
          by_cases h1 : j.val = x
          · simp [h1]
          · by_cases h2 : j.val < p
            · simp only [h1, ↓reduceIte, h2, ↓reduceDIte, Fin.cons_succ, Term.realize_var]
            · simp [h1, h2, algNatStruct_funMap]) M
          (Fin.snoc a v)
      simp only [Formula.realize_equal, Term.realize_func, realize_consTerm, Term.realize_var,
        Fin.snoc_last, Fin.snoc_castSucc] at hMp
      have hc2 : (fun j : Fin q =>
          (if j.val = x then Term.var (Fin.last p)
           else if h : j.val < p then Term.var (Fin.castSucc ⟨j.val, h⟩)
           else Term.func (algZeroSym S) Fin.elim0).realize (Fin.snoc a v)) =
          fun j : Fin q => (Function.update ρ' x v) j.val := by
        funext j
        by_cases h1 : j.val = x
        · simp [h1, Function.update]
        · by_cases h2 : j.val < p
          · simp only [h1, ↓reduceIte, h2, ↓reduceDIte, Term.realize_var, Fin.snoc_castSucc, ρ', a,
              Function.update]
          · simp [h1, h2, ρ', Function.update, realize_elim0]
      rw [hc2] at hMp; rw [hMp]
    have hPB_iff : ∀ v : M, tacRealizeIn hC.cmod_mem M B (Function.update ρ x v) ↔
        Structure.funMap (L := algLang S) ⟨PB, hPB⟩ (Fin.cons v a) =
        Structure.funMap (L := algLang S) (algOneSym S) Fin.elim0 := fun v => by
      have hcg : tacRealizeIn hC.cmod_mem M B (Function.update ρ x v) ↔
          tacRealizeIn hC.cmod_mem M B (Function.update ρ' x v) :=
        formula_realize_congr fun u hu => by
          by_cases hux : u = x
          · subst hux; simp [Function.update]
          · have hup : u < p := hpB u hu hux
            simp [ρ', Function.update, hux, hup]
      rw [hcg, hrB M (Function.update ρ' x v)]
      have hMp := qf_valid_in_model (BoundedFormula.IsAtomic.equal _ _).isQF
        (φ := Term.equal
          (Term.func (L := algLang S) ⟨PB,
            hPB⟩ (consTerm (Term.var (Fin.last p)) (fun k : Fin p => Term.var k.castSucc)))
          (Term.func (L := algLang S) ⟨fB, hfB⟩ (fun j : Fin q =>
            if j.val = x then Term.var (Fin.last p)
            else if h : j.val < p then Term.var (Fin.castSucc ⟨j.val, h⟩)
            else Term.func (algZeroSym S) Fin.elim0)))
        (fun z => by
          dsimp only
          simp only [PB, algZeroSym_eq_mk, Formula.realize_equal, Term.realize_func,
            algNatStruct_funMap,
            realize_consTerm, Term.realize_var]
          congr 1; funext j
          by_cases h1 : j.val = x
          · simp [h1]
          · by_cases h2 : j.val < p
            · simp only [h1, ↓reduceIte, h2, ↓reduceDIte, Fin.cons_succ, Term.realize_var]
            · simp [h1, h2, algNatStruct_funMap]) M
          (Fin.snoc a v)
      simp only [Formula.realize_equal, Term.realize_func, realize_consTerm, Term.realize_var,
        Fin.snoc_last, Fin.snoc_castSucc] at hMp
      have hc2 : (fun j : Fin q =>
          (if j.val = x then Term.var (Fin.last p)
           else if h : j.val < p then Term.var (Fin.castSucc ⟨j.val, h⟩)
           else Term.func (algZeroSym S) Fin.elim0).realize (Fin.snoc a v)) =
          fun j : Fin q => (Function.update ρ' x v) j.val := by
        funext j
        by_cases h1 : j.val = x
        · simp [h1, Function.update]
        · by_cases h2 : j.val < p
          · simp only [h1, ↓reduceIte, h2, ↓reduceDIte, Term.realize_var, Fin.snoc_castSucc, ρ', a,
              Function.update]
          · simp [h1, h2, ρ', Function.update, realize_elim0]
      rw [hc2] at hMp; rw [hMp]
    set wVal : M := Structure.funMap (L := algLang S) ⟨w, hw⟩ a
    have hs_eq := tacTermIn_eq_algFun hC.cmod_mem M s hps ρ
    simp only [Formula.realize_inf, Formula.realize_rel, Formula.realize_equal,
      Term.realize_func, Term.realize_var, realize_vec2, realize_elim0, realize_consTerm] at hwM
    have hw_le_s : Structure.RelMap (L := tacLang T.hasCmod) TacRel.le ![wVal, s.realize ρ] := by
      rw [← hs_eq] at hwM; exact hwM.1
    have hw_A : A.Realize (Function.update ρ x wVal) := (hPA_iff wVal).mpr hwM.2
    have hw_eq_yU : wVal = yU := hyU_uniq wVal ⟨hw_le_s, hw_A⟩
    have hf_eq_PB : Structure.funMap (L := algLang S) ⟨f, hf⟩ a =
        Structure.funMap (L := algLang S) ⟨PB, hPB⟩ (Fin.cons wVal a) := by
      have hMf := qf_valid_in_model (BoundedFormula.IsAtomic.equal _ _).isQF
        (φ := Term.equal (Term.func (L := algLang S) ⟨f, hf⟩ Term.var)
          (Term.func (L := algLang S) ⟨PB, hPB⟩
            (consTerm (Term.func (L := algLang S) ⟨w, hw⟩ Term.var) Term.var)))
        (fun x₀ => by
          dsimp only
          simp only [f, Formula.realize_equal, Term.realize_func, Term.realize_var,
            algNatStruct_funMap, realize_consTerm]) M a
      simpa [Formula.realize_equal, Term.realize_func, Term.realize_var, realize_consTerm,
        wVal] using hMf
    constructor
    · rw [tacRealizeIn_iff_realize, realize_bdEx hx, hf_eq_PB]
      simp only [Formula.realize_inf]
      constructor
      · rintro ⟨v, hvle, hvA, hvB⟩
        have hveq : v = wVal := (hyU_uniq v ⟨hvle, hvA⟩).trans hw_eq_yU.symm
        rw [← hveq]; exact (hPB_iff v).mp hvB
      · intro hPBw
        exact ⟨wVal, hw_le_s, hw_A, (hPB_iff wVal).mpr hPBw⟩
    · rw [tacRealizeIn_iff_realize, realize_bdAll hx, hf_eq_PB]
      constructor
      · intro hall; exact (hPB_iff wVal).mp (hall wVal hw_le_s hw_A)
      · intro hPBw v hvle hvA
        have hveq : v = wVal := (hyU_uniq v ⟨hvle, hvA⟩).trans hw_eq_yU.symm
        rw [hveq]; exact (hPB_iff wVal).mpr hPBw
  exact ⟨f, hf, fun a => hfB01 _, fun M _ _ _ ρ => (hboth M ρ).1, fun M _ _ _ ρ => (hboth M ρ).2⟩

end

end Papers.arxiv_2605_23805
