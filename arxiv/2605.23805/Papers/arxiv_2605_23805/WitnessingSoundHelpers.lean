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
# Soundness Helpers for `(BE)`, `(BC)`, and `esb-LIND` (`arXiv:2605.23805`, Sec. 4)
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

private theorem bitFn_eq_bitT {T : TheorySpec} {nMod : ℕ} {S : ExtraSchema}
    (hC : TheoryCompat T nMod S)
    (M : Type) [(algLang S).Structure M] [M ⊨ universalTheory S]
    (a b : ℕ) (ρ : ℕ → M) :
    let _ := (embedTacLang T.hasCmod nMod hC.cmod_mem).reduct M
    Structure.funMap (L := algLang S)
      ⟨fun z => bit (z 0) (z 1), (InODEAlg.proj 0).bit (.proj 1)⟩ ![ρ a, ρ b] =
    (bitT (b := T.hasCmod) (varT a) (varT b)).realize ρ := by
  dsimp only
  let _ := (embedTacLang T.hasCmod nMod hC.cmod_mem).reduct M
  let bitFn : (algLang S).Functions 2 :=
    ⟨fun z => bit (z 0) (z 1), (InODEAlg.proj 0).bit (.proj 1)⟩
  let bf : (algLang S).Formula (Fin 2) :=
    Term.equal (Term.func bitFn ![Term.var 0, Term.var 1])
      ((embedTacLang T.hasCmod nMod hC.cmod_mem).onTerm (bitT (varT 0) (varT 1))
        |>.relabel (fun | 0 => 0 | _ => 1))
  have hbfNat : ∀ x : Fin 2 → ℕ, (let _ := algNatStruct S; bf.Realize x) := fun x => by
    dsimp only
    let _ := algNatStruct S
    let _ := (embedTacLang T.hasCmod nMod hC.cmod_mem).reduct ℕ
    rw [Formula.realize_equal, Term.realize_func, realize_vec2, Term.realize_var, Term.realize_var,
      algNatStruct_funMap, Term.realize_relabel,
      (embedTacLang T.hasCmod nMod hC.cmod_mem).realize_onTerm]
    rw [bitT_eq_mod2, mod2T_eq_sub, twoMulT_eq_add, mspT_eq_func, div2T_eq_func, subT_eq_func,
      addT_eq_func, varT_eq_var]
    simp only [bitFn, Term.realize_func, Term.realize_var, realize_vec1, realize_vec2,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    change bit (x 0) (x 1) = msp (x 1) (x 0) - (msp (x 1) (x 0) / 2 + msp (x 1) (x 0) / 2)
    rw [bit_eq_div_mod, msp_eq_div]; omega
  have h0 := qf_valid_in_model (φ := bf) (BoundedFormula.IsAtomic.equal _ _).isQF hbfNat M
    ![ρ a, ρ b]
  simp only [bf, Formula.realize_equal, Term.realize_func, Term.realize_relabel,
    Term.realize_var, realize_vec2, Matrix.cons_val_zero, Matrix.cons_val_one] at h0
  rw [h0]
  have hR : ((embedTacLang T.hasCmod nMod hC.cmod_mem).onTerm (bitT (varT 0) (varT 1))).realize
      (![ρ a, ρ b] ∘ fun | 0 => 0 | _ => 1) =
      (bitT (varT 0) (varT 1)).realize (![ρ a, ρ b] ∘ fun | 0 => 0 | _ => 1) :=
    (embedTacLang T.hasCmod nMod hC.cmod_mem).realize_onTerm _ _
  rw [hR]
  have hsubst : bitT (b := T.hasCmod) (varT a) (varT b) =
      (bitT (b := T.hasCmod) (varT 0) (varT 1)).subst (fun | 0 => varT a | _ => varT b) := by
    have hs1 : ∀ (f : (tacLang T.hasCmod).Functions 1) (t : (tacLang T.hasCmod).Term ℕ)
        (σ : ℕ → (tacLang T.hasCmod).Term ℕ),
        (Term.func f ![t]).subst σ = Term.func f ![t.subst σ] := fun f t σ => by
      simp only [Term.subst]; congr 1; funext i; fin_cases i; simp
    have hs2 : ∀ (f : (tacLang T.hasCmod).Functions 2) (t₁ t₂ : (tacLang T.hasCmod).Term ℕ)
        (σ : ℕ → (tacLang T.hasCmod).Term ℕ),
        (Term.func f ![t₁, t₂]).subst σ = Term.func f ![t₁.subst σ, t₂.subst σ] :=
      fun f t₁ t₂ σ => by
        simp only [Term.subst]; congr 1; funext i; fin_cases i <;> simp
    rw [bitT_eq_mod2, mod2T_eq_sub, twoMulT_eq_add, mspT_eq_func, div2T_eq_func, subT_eq_func,
      addT_eq_func, varT_eq_var]
    simp only [hs1, hs2]; rfl
  rw [hsubst, Term.realize_subst]
  congr 1; funext n; cases n <;> rfl

public section

theorem bitExt_sound_helper {T : TheorySpec} {nMod : ℕ} {S : ExtraSchema}
    (hC : TheoryCompat T nMod S) (σ : ℕ → (tacLang T.hasCmod).Term ℕ)
    (M : Type) [(algLang S).Structure M] [M ⊨ universalTheory S] (ρ : ℕ → M) :
    ∃ ψ ∈ [(bitExtAxiom T.hasCmod).subst σ], tacRealizeIn hC.cmod_mem M ψ ρ := by
  refine ⟨(bitExtAxiom T.hasCmod).subst σ, List.mem_cons_self, ?_⟩
  let _ := (embedTacLang T.hasCmod nMod hC.cmod_mem).reduct M
  rw [tacRealizeIn_iff_realize, Formula.Realize, BoundedFormula.realize_subst]
  set ρ' : ℕ → M := fun a => (σ a).realize ρ
  change (bitExtAxiom T.hasCmod).Realize ρ'
  have h2len : (2 : ℕ) ∉ (lenT (b := T.hasCmod) (varT 0)).varFinset := by
    simp only [varT_eq_var, Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and,
      not_exists]
    intro j; fin_cases j; simp [Term.varFinset]
  simp only [bitExtAxiom_eq_imp, Formula.realize_imp, Formula.realize_inf, Formula.realize_equal,
    realize_bdAllLt h2len]
  rintro ⟨hlen, hbits⟩
  -- Use `diffBit(a, b) = μ i < |a|, bit(i, a) ≠ bit(i, b)` in `InACDL ⊆ InODEAlg noOracles S`.
  let diffPred : (Fin 3 → ℕ) → ℕ := fun z => if bit (z 0) (z 1) = bit (z 0) (z 2) then 0 else 1
  have hdiffPred : InODEAlg noOracles S diffPred := by
    have h := (InODEAlg.eqInd (O := noOracles) (S := S)
      ((InODEAlg.proj (p := 3) 0).bit (.proj 1)) ((InODEAlg.proj 0).bit (.proj 2))).cosg
    convert h using 1
    funext z; simp only [diffPred]; split_ifs <;> simp [cosgNat_eq_sub, sgNat_eq_ite]
  let diffBit : (Fin 2 → ℕ) → ℕ := fun x =>
    muLt (len (x 0)) (fun i => diffPred (consArg i x) ≠ 0)
  have hdiffBit : InODEAlg noOracles S diffBit :=
    inODEAlg_mu_lt_len (InODEAlg.proj 0) hdiffPred
  -- Universal sentence: `|a| = |b| ∧ a ≠ b → diffBit(a, b) < |a| ∧ bit(diffBit(a, b), a) ≠
  -- bit(diffBit(a, b), b)`.
  let aT : (algLang S).Term (Fin 2) := Term.var 0
  let bT : (algLang S).Term (Fin 2) := Term.var 1
  let dT : (algLang S).Term (Fin 2) := Term.func ⟨diffBit, hdiffBit⟩ ![aT, bT]
  let lenFn : (algLang S).Functions 1 := ⟨fun x => len (x 0), (InODEAlg.proj 0).len⟩
  let bitFn : (algLang S).Functions 2 := ⟨fun x => bit (x 0) (x 1), (InODEAlg.proj 0).bit (.proj 1)⟩
  let uForm : (algLang S).Formula (Fin 2) :=
    (Term.equal (Term.func lenFn ![aT]) (Term.func lenFn ![bT]) ⊓ (Term.equal aT bT).not).imp
      ((Relations.formula TacRel.le ![dT, Term.func lenFn ![aT] ] ⊓
        (Term.equal dT (Term.func lenFn ![aT])).not) ⊓
        (Term.equal (Term.func bitFn ![dT, aT]) (Term.func bitFn ![dT, bT])).not)
  have huQF : uForm.IsQF := by
    refine BoundedFormula.IsQF.imp (BoundedFormula.IsQF.inf
      (BoundedFormula.IsAtomic.equal _ _).isQF (BoundedFormula.IsAtomic.equal _ _).isQF.not)
      (BoundedFormula.IsQF.inf (BoundedFormula.IsQF.inf
        (BoundedFormula.IsAtomic.rel _ _).isQF (BoundedFormula.IsAtomic.equal _ _).isQF.not)
        (BoundedFormula.IsAtomic.equal _ _).isQF.not)
  have huNat : ∀ x : Fin 2 → ℕ, (let _ := algNatStruct S; uForm.Realize x) := fun x => by
    dsimp only
    simp only [uForm, aT, bT, dT, lenFn, bitFn, Formula.realize_imp, Formula.realize_inf,
      Formula.realize_not, Formula.realize_equal, Formula.realize_rel, Term.realize_func,
      Term.realize_var, realize_vec1, realize_vec2, algNatStruct_funMap, algNatStruct_relMap,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rintro ⟨hl, hne⟩
    have hex : ∃ i < len (x 0), diffPred (consArg i x) ≠ 0 := by
      by_contra hall; push Not at hall
      apply hne
      apply Nat.eq_of_testBit_eq; intro i
      by_cases hi : i < len (x 0)
      · have hbi := hall i hi
        have hbeq : bit i (x 0) = bit i (x 1) := by
          by_contra hnb
          have h1 : diffPred (consArg i x) = 1 := by
            simp only [diffPred, consArg_eq_finCons]
            exact ite_eq_right hnb
          omega
        simp only [bit] at hbeq
        cases hx0 : (x 0).testBit i <;> cases hx1 : (x 1).testBit i <;> simp [hx0, hx1] at hbeq ⊢
      · have h1 : (x 0).testBit i = false :=
          Nat.testBit_lt_two_pow ((lt_two_pow_len (x 0)).trans_le
            (Nat.pow_le_pow_right (by omega) (not_lt.mp hi)))
        have h2 : (x 1).testBit i = false :=
          Nat.testBit_lt_two_pow ((lt_two_pow_len (x 1)).trans_le
            (Nat.pow_le_pow_right (by omega) (by omega)))
        rw [h1, h2]
    obtain ⟨hdlt, hdP, _⟩ := muLt_spec hex
    have hvec : ![x 0, x 1] = x := by funext i; fin_cases i <;> rfl
    rw [hvec]
    refine ⟨⟨hdlt.le, hdlt.ne⟩, ?_⟩
    intro heq; apply hdP
    change diffPred (consArg (diffBit x) x) = 0
    simp only [diffPred, consArg_eq_finCons]
    exact ite_eq_left heq
  have hM := qf_valid_in_model huQF huNat M ![ρ' 0, ρ' 1]
  by_contra hne
  have hbit_eq : ∀ u : M, Structure.funMap (L := algLang S) bitFn ![u, ρ' 0] =
      (bitT (varT 2) (varT 0)).realize (Function.update ρ' 2 u) ∧
      Structure.funMap (L := algLang S) bitFn ![u, ρ' 1] =
      (bitT (varT 2) (varT 1)).realize (Function.update ρ' 2 u) := fun u => by
    constructor
    · simpa [bitFn, Function.update] using bitFn_eq_bitT hC M 2 0 (Function.update ρ' 2 u)
    · simpa [bitFn, Function.update] using bitFn_eq_bitT hC M 2 1 (Function.update ρ' 2 u)
  simp only [uForm, aT, bT, dT, lenFn, Formula.realize_imp, Formula.realize_inf,
    Formula.realize_not, Formula.realize_equal, Formula.realize_rel, Term.realize_func,
    Term.realize_var, realize_vec1, realize_vec2, Matrix.cons_val_zero, Matrix.cons_val_one] at hM
  have hlen_val : ∀ k : ℕ, (lenT (b := T.hasCmod) (varT k)).realize ρ' =
      Structure.funMap (L := algLang S) lenFn ![ρ' k] := fun k => by
    simp only [lenT_eq_func, varT_eq_var, Term.realize_func, Term.realize_var, realize_vec1]; rfl
  have hlen' : Structure.funMap (L := algLang S) lenFn ![ρ' 0] =
      Structure.funMap (L := algLang S) lenFn ![ρ' 1] := by
    rwa [hlen_val 0, hlen_val 1] at hlen
  obtain ⟨hdlt, hdne⟩ := hM ⟨hlen', hne⟩
  let dVal := Structure.funMap (L := algLang S) ⟨diffBit, hdiffBit⟩ ![ρ' 0, ρ' 1]
  have hbd := hbits dVal (by rw [hlen_val 0]; exact hdlt)
  have ⟨hb0, hb1⟩ := hbit_eq dVal
  exact hdne (hb0.trans (hbd.trans hb1.symm))

theorem bitComp_sound_helper {T : TheorySpec} {nMod : ℕ} {S : ExtraSchema}
    (hC : TheoryCompat T nMod S) (y i : ℕ) (s : (tacLang T.hasCmod).Term ℕ)
    (A : (tacLang T.hasCmod).Formula ℕ)
    (hyi : y ≠ i) (hys : y ∉ s.varFinset) (his : i ∉ s.varFinset) (hyA : y ∉ A.freeVarFinset)
    (hA_repr : ∀ p, (∀ v ∈ A.freeVarFinset, v < p) →
      ∃ (f : (Fin p → ℕ) → ℕ) (hf : InODEAlg noOracles S f), (∀ x, f x ≤ 1) ∧
        ∀ (M : Type) [(algLang S).Structure M] [M ⊨ universalTheory S] [Nonempty M] (ρ : ℕ → M),
          tacRealizeIn hC.cmod_mem M A ρ ↔
            Structure.funMap (L := algLang S) ⟨f, hf⟩ (fun j : Fin p => ρ j.val) =
            Structure.funMap (L := algLang S) (algOneSym S) Fin.elim0)
    (M : Type) [(algLang S).Structure M] [M ⊨ universalTheory S] [Nonempty M] (ρ : ℕ → M) :
    ∃ ψ ∈ [bitCompAxiom y i s A], tacRealizeIn hC.cmod_mem M ψ ρ := by
  refine ⟨bitCompAxiom y i s A, List.mem_cons_self, ?_⟩
  let p := max (s.varFinset.sup id + 1) (max (A.freeVarFinset.sup id + 1) (max (y + 1) (i + 1)))
  have hpA : ∀ v ∈ A.freeVarFinset, v < p := fun v hv => by
    have : v ≤ A.freeVarFinset.sup id := Finset.le_sup (f := id) hv; omega
  have hps : ∀ v ∈ s.varFinset, v < p := fun v hv => by
    have : v ≤ s.varFinset.sup id := Finset.le_sup (f := id) hv; omega
  obtain ⟨fA, hfA_alg, hfA_01, hfA_rep⟩ := hA_repr p hpA
  -- Build `P (consArg r x) = fA (x with slot i ↦ r)` and `y_A` via `inODEAlg_bitBuild`.
  let sFun : (Fin p → ℕ) → ℕ := tacTermFun nMod p s
  have hsFun : InODEAlg noOracles S sFun := tacTermFun_mem_odeAlg hC.cmod_mem p s
  let P : (Fin (p + 1) → ℕ) → ℕ := fun args =>
    fA (fun j : Fin p => if j.val = i then args 0 else args j.succ)
  have hP : InODEAlg noOracles S P :=
    InODEAlg.comp hfA_alg fun j => by
      by_cases hj : j.val = i
      · simp only [hj, ↓reduceIte]; exact InODEAlg.proj 0
      · simp only [hj, ↓reduceIte]; exact InODEAlg.proj j.succ
  let yFun : (Fin p → ℕ) → ℕ := fun x =>
    ∑ r ∈ Finset.range (len (sFun x)), (if P (consArg r x) ≠ 0 then 1 else 0) * 2 ^ r
  have hyFun_lt : ∀ x, yFun x < 2 ^ len (sFun x) := fun x => by
    have hle : yFun x ≤ ∑ r ∈ Finset.range (len (sFun x)), 2 ^ r :=
      Finset.sum_le_sum fun r _ => by split_ifs <;> simp
    have hgeom : ∑ r ∈ Finset.range (len (sFun x)), 2 ^ r + 1 = 2 ^ len (sFun x) := by
      induction len (sFun x) with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, pow_succ]; omega
    omega
  have hyFun_bit : ∀ x r, r < len (sFun x) →
      (yFun x).testBit r = decide (P (consArg r x) ≠ 0) := fun x r hr => by
    have hgeom : ∀ m, ∑ u ∈ Finset.range m, 2 ^ u + 1 = 2 ^ m := fun m => by
      induction m with
      | zero => simp
      | succ m ihm => rw [Finset.sum_range_succ, pow_succ]; omega
    have hsum_bit : ∀ (k : ℕ) (c : ℕ → ℕ), (∀ u, c u ≤ 1) → ∀ j < k,
        (∑ u ∈ Finset.range k, c u * 2 ^ u).testBit j = decide (c j = 1) := by
      intro k c hc
      induction k with
      | zero => intro _ hj; omega
      | succ k ih =>
        intro j hj
        rw [Finset.sum_range_succ]
        set s0 := ∑ u ∈ Finset.range k, c u * 2 ^ u
        have hlt_k : s0 < 2 ^ k := by
          have hle : s0 ≤ ∑ u ∈ Finset.range k, 2 ^ u :=
            Finset.sum_le_sum fun u _ => by
              have := hc u; nlinarith [Nat.pow_pos (a := 2) (n := u) (by omega)]
          have hg := hgeom k; omega
        by_cases hjk : j < k
        · have hpow : 2 ^ k = (2 * 2 ^ (k - j - 1)) * 2 ^ j := by
            have he : k = (k - j - 1) + 1 + j := by omega
            conv_lhs => rw [he]
            rw [pow_add, pow_add, pow_one, mul_comm (2 ^ (k - j - 1)) 2]
          have ihj := ih j hjk
          rw [Nat.testBit_eq_decide_div_mod_eq] at ihj ⊢
          have hdiv : (s0 + c k * 2 ^ k) / 2 ^ j = s0 / 2 ^ j + 2 * (c k * 2 ^ (k - j - 1)) := by
            rw [hpow, ← mul_assoc, Nat.add_mul_div_right _ _ (Nat.pow_pos (by omega)),
              mul_left_comm (c k) 2]
          rw [hdiv, Nat.add_mul_mod_self_left]
          exact ihj
        · have hjeq : j = k := by omega
          subst hjeq
          rw [Nat.testBit_eq_decide_div_mod_eq,
            Nat.add_mul_div_right _ _ (Nat.pow_pos (by omega)),
            Nat.div_eq_of_lt hlt_k, Nat.zero_add]
          have := hc j
          interval_cases (c j) <;> decide
    have h := hsum_bit (len (sFun x)) (fun u => if P (consArg u x) ≠ 0 then 1 else 0)
      (fun u => by split_ifs <;> omega) r hr
    simpa [yFun] using h
  have hyFun : InODEAlg noOracles S yFun := inODEAlg_bitBuild hsFun hP hyFun_lt hyFun_bit
  let xVec : Fin p → M := fun j => ρ j.val
  let yVal : M := Structure.funMap (L := algLang S) ⟨yFun, hyFun⟩ xVec
  let _ := (embedTacLang T.hasCmod nMod hC.cmod_mem).reduct M
  rw [tacRealizeIn_iff_realize, bitCompAxiom_eq_bdEx, realize_bdExLt (by
    simp only [oneT_eq_func, Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and,
      not_exists]
    intro k; fin_cases k
    · simp [Term.varFinset]
    · exact hys)]
  refine ⟨yVal, ?_, ?_⟩
  · let pad1Fn : (algLang S).Functions p :=
      ⟨fun x => pad 1 (sFun x), inODEAlg_pad (InODEAlg.one p) hsFun⟩
    let uLt : (algLang S).Formula (Fin p) :=
      Relations.formula TacRel.le
        ![Term.func (L := algLang S) ⟨yFun, hyFun⟩ Term.var, Term.func pad1Fn Term.var] ⊓
      (Term.equal (Term.func (L := algLang S) ⟨yFun, hyFun⟩ Term.var)
        (Term.func pad1Fn Term.var)).not
    have hMlt := qf_valid_in_model (φ := uLt)
      (BoundedFormula.IsQF.inf (BoundedFormula.IsAtomic.rel _ _).isQF
        (BoundedFormula.IsAtomic.equal _ _).isQF.not)
      (fun x => by
        dsimp only
        simp only [uLt, pad1Fn, Formula.realize_inf, Formula.realize_rel, Formula.realize_not,
          Formula.realize_equal, Term.realize_func, Term.realize_var, realize_vec2,
          algNatStruct_funMap, algNatStruct_relMap, Matrix.cons_val_zero, Matrix.cons_val_one,
          pad_eq_mul, mul_one]
        exact ⟨(hyFun_lt x).le, (hyFun_lt x).ne⟩)
      M xVec
    have hpad_eq : Structure.funMap (L := algLang S) pad1Fn xVec =
        (padT oneT s).realize ρ := by
      have hs_eq := tacTermIn_eq_algFun hC.cmod_mem M s hps ρ
      have hpad_u : ∀ x : Fin p → ℕ, (let _ := algNatStruct S;
          (Term.equal (Term.func pad1Fn Term.var)
            (Term.func ⟨fun z => pad (z 0) (z 1), inODEAlg_pad (.proj 0) (.proj 1)⟩
              ![Term.func (algOneSym S) Fin.elim0,
                Term.func (L := algLang S) ⟨sFun, hsFun⟩ Term.var])).Realize x) := fun _ => by
        dsimp only; rfl
      have hMpad := qf_valid_in_model
        (φ := Term.equal (Term.func pad1Fn Term.var)
          (Term.func ⟨fun z => pad (z 0) (z 1), inODEAlg_pad (.proj 0) (.proj 1)⟩
            ![Term.func (algOneSym S) Fin.elim0,
              Term.func (L := algLang S) ⟨sFun, hsFun⟩ Term.var]))
        (BoundedFormula.IsAtomic.equal _ _).isQF hpad_u M xVec
      simp only [Formula.realize_equal, Term.realize_func, Term.realize_var,
        realize_vec2, realize_elim0] at hMpad
      rw [hMpad, ← hs_eq]
      simp only [padT_eq_func, oneT_eq_func, Term.realize_func, realize_vec2, realize_elim0]; rfl
    simp only [uLt, Formula.realize_inf, Formula.realize_rel, Formula.realize_not,
      Formula.realize_equal, Term.realize_func, Term.realize_var, realize_vec2] at hMlt
    rw [hpad_eq] at hMlt
    exact hMlt
  · rw [realize_bdAllLt (by simpa [lenT_eq_func, Term.varFinset] using his)]
    intro r hrlt
    have hs_upd : (lenT s).realize (Function.update ρ y yVal) = (lenT s).realize ρ :=
      term_realize_congr fun v hv => by
        have hvy : v ≠ y := fun h => hys (by
          simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and] at hv
          obtain ⟨j, hj⟩ := hv; fin_cases j; exact h ▸ hj)
        simp [Function.update, hvy]
    rw [hs_upd] at hrlt
    let lenSFn : (algLang S).Functions p := ⟨fun x => len (sFun x), hsFun.len⟩
    let bitFn : (algLang S).Functions 2 :=
      ⟨fun z => bit (z 0) (z 1), (InODEAlg.proj 0).bit (.proj 1)⟩
    let uBit : (algLang S).Formula (Fin (p + 1)) :=
      (Relations.formula TacRel.le ![Term.var (Fin.last p),
          Term.func lenSFn (fun k : Fin p => Term.var k.castSucc)] ⊓
        (Term.equal (Term.var (Fin.last p))
          (Term.func lenSFn (fun k : Fin p => Term.var k.castSucc))).not).imp
        ((Term.equal (Term.func bitFn ![Term.var (Fin.last p),
            Term.func ⟨yFun, hyFun⟩ (fun k : Fin p => Term.var k.castSucc)])
          (Term.func (algOneSym S) Fin.elim0)).iff
        (Term.equal (Term.func ⟨P, hP⟩ (consTerm (Term.var (Fin.last p))
            (fun k : Fin p => Term.var k.castSucc)))
          (Term.func (algOneSym S) Fin.elim0)))
    have huBitQF : uBit.IsQF := by
      refine BoundedFormula.IsQF.imp
        (BoundedFormula.IsQF.inf (BoundedFormula.IsAtomic.rel _ _).isQF
          (BoundedFormula.IsAtomic.equal _ _).isQF.not)
        (BoundedFormula.IsQF.inf
          (BoundedFormula.IsQF.imp (BoundedFormula.IsAtomic.equal _ _).isQF
            (BoundedFormula.IsAtomic.equal _ _).isQF)
          (BoundedFormula.IsQF.imp (BoundedFormula.IsAtomic.equal _ _).isQF
            (BoundedFormula.IsAtomic.equal _ _).isQF))
    have huBitNat : ∀ z : Fin (p + 1) → ℕ, (let _ := algNatStruct S; uBit.Realize z) := fun z => by
      dsimp only
      simp only [uBit, lenSFn, bitFn, algOneSym_eq_mk, Formula.realize_imp, Formula.realize_inf,
        Formula.realize_not, Formula.realize_iff, Formula.realize_rel, Formula.realize_equal,
        Term.realize_func, Term.realize_var, realize_vec2, realize_elim0, realize_consTerm,
        algNatStruct_funMap, algNatStruct_relMap, Matrix.cons_val_zero, Matrix.cons_val_one]
      rintro ⟨hle, hne⟩
      have hlt : z (Fin.last p) < len (sFun (fun k : Fin p => z k.castSucc)) :=
        lt_of_le_of_ne hle hne
      rw [bit_eq_one_iff, hyFun_bit _ _ hlt, decide_eq_true_iff]
      have hP01 : P (consArg (z (Fin.last p)) (fun k : Fin p => z k.castSucc)) ≤ 1 := hfA_01 _
      change P (consArg (z (Fin.last p)) (fun k : Fin p => z k.castSucc)) ≠ 0 ↔
        P (consArg (z (Fin.last p)) (fun k : Fin p => z k.castSucc)) = 1
      omega
    have hMbit := qf_valid_in_model huBitQF huBitNat M (Fin.snoc xVec r)
    have hlen_eq : Structure.funMap (L := algLang S) lenSFn xVec = (lenT s).realize ρ := by
      have hs_eq := tacTermIn_eq_algFun hC.cmod_mem M s hps ρ
      have hlu : ∀ x : Fin p → ℕ, (let _ := algNatStruct S;
          (Term.equal (Term.func lenSFn Term.var)
            (Term.func ⟨fun z => len (z 0), (InODEAlg.proj 0).len⟩
              ![Term.func (L := algLang S) ⟨sFun, hsFun⟩ Term.var])).Realize x) := fun _ => by
        dsimp only; rfl
      have hMl := qf_valid_in_model
        (φ := Term.equal (Term.func lenSFn Term.var)
          (Term.func ⟨fun z => len (z 0), (InODEAlg.proj 0).len⟩
            ![Term.func (L := algLang S) ⟨sFun, hsFun⟩ Term.var]))
        (BoundedFormula.IsAtomic.equal _ _).isQF hlu M xVec
      simp only [Formula.realize_equal, Term.realize_func, Term.realize_var, realize_vec1] at hMl
      rw [hMl, ← hs_eq]
      simp only [lenT_eq_func, Term.realize_func, realize_vec1]; rfl
    have hbit_eq : Structure.funMap (L := algLang S) bitFn ![r, yVal] =
        (bitT (b := T.hasCmod) (varT i) (varT y)).realize
          (Function.update (Function.update ρ y yVal) i r) := by
      simpa [bitFn, Function.update, hyi] using
        bitFn_eq_bitT hC M i y (Function.update (Function.update ρ y yVal) i r)
    have hP_eq : Structure.funMap (L := algLang S) ⟨P, hP⟩ (Fin.cons r xVec) =
        Structure.funMap (L := algLang S) ⟨fA, hfA_alg⟩
          (fun j : Fin p => (Function.update ρ i r) j.val) := by
      let pf : (algLang S).Formula (Fin (p + 1)) :=
        Term.equal
          (Term.func ⟨P,
            hP⟩ (consTerm (Term.var (Fin.last p)) (fun k : Fin p => Term.var k.castSucc)))
          (Term.func ⟨fA, hfA_alg⟩ (fun j : Fin p =>
            if j.val = i then Term.var (Fin.last p) else Term.var j.castSucc))
      have hpfNat : ∀ z : Fin (p + 1) → ℕ, (let _ := algNatStruct S; pf.Realize z) := fun z => by
        dsimp only
        simp only [pf, P, Formula.realize_equal, Term.realize_func, algNatStruct_funMap,
          realize_consTerm, Term.realize_var]
        congr 1; funext j
        by_cases hji : j.val = i <;> simp [hji]
      have hMp := qf_valid_in_model (φ := pf) (BoundedFormula.IsAtomic.equal _ _).isQF hpfNat M
        (Fin.snoc xVec r)
      simp only [pf, Formula.realize_equal, Term.realize_func, realize_consTerm,
        Term.realize_var, Fin.snoc_last, Fin.snoc_castSucc] at hMp
      have hc2 : (fun j : Fin p =>
          (if j.val = i then Term.var (L := algLang S) (Fin.last p)
            else Term.var (L := algLang S) j.castSucc).realize
            (Fin.snoc xVec r)) = fun j : Fin p => (Function.update ρ i r) j.val := by
        funext j; by_cases hji : j.val = i
        · simp [hji, Function.update]
        · simp [hji, Function.update, xVec]
      rwa [hc2] at hMp
    have hA_upd : A.Realize (Function.update (Function.update ρ y yVal) i r) ↔
        A.Realize (Function.update ρ i r) :=
      formula_realize_congr fun v hv => by
        by_cases hvi : v = i
        · subst hvi; simp [Function.update]
        · have hvy : v ≠ y := fun h => hyA (h ▸ hv)
          simp [Function.update, hvi, hvy]
    simp only [uBit, Formula.realize_imp, Formula.realize_inf, Formula.realize_not,
      Formula.realize_iff, Formula.realize_rel, Formula.realize_equal, Term.realize_func,
      Term.realize_var, realize_vec2, realize_elim0, realize_consTerm, Fin.snoc_last,
      Fin.snoc_castSucc] at hMbit
    have hiff := hMbit (by rw [hlen_eq]; exact hrlt)
    simp only [Formula.realize_iff, Formula.realize_equal, hA_upd]
    have hone : (oneT (b := T.hasCmod)).realize
        (Function.update (Function.update ρ y yVal) i r) =
        Structure.funMap (L := algLang S) (algOneSym S) Fin.elim0 := by
      simp only [oneT_eq_func, Term.realize_func, realize_elim0]; rfl
    rw [← hbit_eq, hone]
    change _ ↔ tacRealizeIn hC.cmod_mem M A (Function.update ρ i r)
    rw [hfA_rep M (Function.update ρ i r), ← hP_eq]
    exact hiff

theorem esbLIND_sound_helper {T : TheorySpec} {nMod : ℕ} {S : ExtraSchema}
    (hC : TheoryCompat T nMod S) {Γ Δ : List ((tacLang T.hasCmod).Formula ℕ)}
    (a : ℕ) (t : (tacLang T.hasCmod).Term ℕ) (A : (tacLang T.hasCmod).Formula ℕ)
    (hΓf : FreshForList a Γ) (hΔf : FreshForList a Δ)
    (hA_repr : ∀ p, (∀ v ∈ A.freeVarFinset, v < p) →
      ∃ (f : (Fin p → ℕ) → ℕ) (hf : InODEAlg noOracles S f), (∀ x, f x ≤ 1) ∧
        ∀ (M : Type) [(algLang S).Structure M] [M ⊨ universalTheory S] [Nonempty M] (ρ : ℕ → M),
          tacRealizeIn hC.cmod_mem M A ρ ↔
            Structure.funMap (L := algLang S) ⟨f, hf⟩ (fun j : Fin p => ρ j.val) =
            Structure.funMap (L := algLang S) (algOneSym S) Fin.elim0)
    (hstep_sem : ∀ (M : Type) [(algLang S).Structure M] [M ⊨ universalTheory S] [Nonempty M]
      (ρ : ℕ → M), (∀ φ ∈ A :: Γ, tacRealizeIn hC.cmod_mem M φ ρ) →
      ∃ ψ ∈ subst1 a (addT (varT a) oneT) A :: Δ, tacRealizeIn hC.cmod_mem M ψ ρ)
    (M : Type) [(algLang S).Structure M] [M ⊨ universalTheory S] [Nonempty M] (ρ : ℕ → M)
    (hΓ : ∀ φ ∈ subst1 a zeroT A :: Γ, tacRealizeIn hC.cmod_mem M φ ρ) :
    ∃ ψ ∈ subst1 a (lenT t) A :: Δ, tacRealizeIn hC.cmod_mem M ψ ρ := by
  by_contra hnone
  push Not at hnone
  have hA0 : tacRealizeIn hC.cmod_mem M (subst1 a zeroT A) ρ := hΓ _ List.mem_cons_self
  have hAt : ¬ tacRealizeIn hC.cmod_mem M (subst1 a (lenT t) A) ρ := hnone _ List.mem_cons_self
  let p := max (a + 1) (max (t.varFinset.sup id + 1) (A.freeVarFinset.sup id + 1))
  have hpA : ∀ v ∈ A.freeVarFinset, v < p := fun v hv => by
    have : v ≤ A.freeVarFinset.sup id := Finset.le_sup (f := id) hv; omega
  have hpt : ∀ v ∈ t.varFinset, v < p := fun v hv => by
    have : v ≤ t.varFinset.sup id := Finset.le_sup (f := id) hv; omega
  obtain ⟨fA, hfA_alg, _, hfA_rep⟩ := hA_repr p hpA
  let tFun : (Fin p → ℕ) → ℕ := tacTermFun nMod p t
  have htFun : InODEAlg noOracles S tFun := tacTermFun_mem_odeAlg hC.cmod_mem p t
  let updA : ℕ → (Fin p → ℕ) → (Fin p → ℕ) := fun u x j => if j.val = a then u else x j
  let P : (Fin (p + 1) → ℕ) → ℕ := fun args => fA (updA (args 0) (fun j => args j.succ))
  have hP : InODEAlg noOracles S P :=
    InODEAlg.comp hfA_alg fun j => by
      by_cases hj : j.val = a
      · simp only [hj, ↓reduceIte]; exact InODEAlg.proj 0
      · simp only [hj, ↓reduceIte]; exact InODEAlg.proj j.succ
  let flipPred : (Fin (p + 1) → ℕ) → ℕ := fun args =>
    if P args = 1 ∧ P (consArg (args 0 + 1) (fun j => args j.succ)) ≠ 1 then 1 else 0
  have hflipPred : InODEAlg noOracles S flipPred := by
    have hP1 : InODEAlg noOracles S (fun args : Fin (p + 1) → ℕ =>
        P (consArg (args 0 + 1) (fun j => args j.succ))) := by
      let hs : Fin (p + 1) → (Fin (p + 1) → ℕ) → ℕ :=
        Fin.cases (motive := fun _ => (Fin (p + 1) → ℕ) → ℕ)
          (fun z => z 0 + 1) (fun k z => z k.succ)
      have hc : InODEAlg noOracles S (fun z => P (fun j => hs j z)) :=
        InODEAlg.comp hP (hs := hs) fun j =>
          Fin.cases (motive := fun j => InODEAlg noOracles S (hs j))
            ((InODEAlg.proj 0).add (.one _)) (fun k => .proj k.succ) j
      have hfun : (fun args : Fin (p + 1) → ℕ =>
          P (consArg (args 0 + 1) (fun j => args j.succ))) =
          (fun z => P (fun j => hs j z)) := by
        funext args
        exact congrArg P (funext fun j => Fin.cases rfl (fun _ => rfl) j)
      rw [hfun]; exact hc
    have h1 := InODEAlg.eqInd hP (InODEAlg.one _)
    have h2 := (InODEAlg.eqInd hP1 (InODEAlg.one _)).cosg
    have h3 := h1.andBool h2
    convert h3 using 1
    funext args; simp only [flipPred]
    by_cases hA1 : P args = 1 <;>
      by_cases hA2 : P (consArg (args 0 + 1) (fun j => args j.succ)) = 1 <;>
      simp [hA1, hA2, cosgNat_eq_sub, sgNat_eq_ite]
  let leastFlip : (Fin p → ℕ) → ℕ := fun x =>
    muLt (len (tFun x)) (fun u => flipPred (consArg u x) ≠ 0)
  have hleastFlip : InODEAlg noOracles S leastFlip :=
    inODEAlg_mu_lt_len htFun hflipPred
  -- Universal sentence: `P(0, x) = 1 ∧ P(|t(x)|, x) ≠ 1 → P(leastFlip x, x) = 1 ∧ P(leastFlip x +
  -- 1, x) ≠ 1`.
  let addFn : (algLang S).Functions 2 := ⟨fun z => z 0 + z 1, (InODEAlg.proj 0).add (.proj 1)⟩
  let lenTFn : (algLang S).Functions p := ⟨fun x => len (tFun x), htFun.len⟩
  let lfT : (algLang S).Term (Fin p) := Term.func ⟨leastFlip, hleastFlip⟩ Term.var
  let zeroM : (algLang S).Term (Fin p) := Term.func (algZeroSym S) Fin.elim0
  let oneM : (algLang S).Term (Fin p) := Term.func (algOneSym S) Fin.elim0
  let uFlip : (algLang S).Formula (Fin p) :=
    (Term.equal (Term.func (L := algLang S) ⟨P, hP⟩ (consTerm zeroM Term.var)) oneM ⊓
      (Term.equal (Term.func (L := algLang S) ⟨P, hP⟩
        (consTerm (Term.func lenTFn Term.var) Term.var)) oneM).not).imp
    (Term.equal (Term.func (L := algLang S) ⟨P, hP⟩ (consTerm lfT Term.var)) oneM ⊓
      (Term.equal (Term.func (L := algLang S) ⟨P, hP⟩
        (consTerm (Term.func addFn ![lfT, oneM]) Term.var)) oneM).not)
  have huFlipQF : uFlip.IsQF := by
    refine BoundedFormula.IsQF.imp
      (BoundedFormula.IsQF.inf (BoundedFormula.IsAtomic.equal _ _).isQF
        (BoundedFormula.IsAtomic.equal _ _).isQF.not)
      (BoundedFormula.IsQF.inf (BoundedFormula.IsAtomic.equal _ _).isQF
        (BoundedFormula.IsAtomic.equal _ _).isQF.not)
  have huFlipNat : ∀ x : Fin p → ℕ, (let _ := algNatStruct S; uFlip.Realize x) := fun x => by
    dsimp only
    simp only [uFlip, lfT, zeroM, oneM, addFn, lenTFn, algZeroSym_eq_mk, algOneSym_eq_mk,
      Formula.realize_imp, Formula.realize_inf, Formula.realize_not, Formula.realize_equal,
      Term.realize_func, Term.realize_var, realize_consTerm, realize_vec2, realize_elim0,
      algNatStruct_funMap, Matrix.cons_val_zero, Matrix.cons_val_one]
    rintro ⟨h0, hk⟩
    have h0' : P (consArg 0 x) = 1 := h0
    have hk' : P (consArg (len (tFun x)) x) ≠ 1 := hk
    -- By induction on `len (tFun x)`, some `u < len (tFun x)` has `flipPred (consArg u x) ≠ 0`.
    have hex : ∃ u < len (tFun x), flipPred (consArg u x) ≠ 0 := by
      by_contra hno; push Not at hno
      have hall : ∀ u ≤ len (tFun x), P (consArg u x) = 1 := by
        intro u hu
        induction u with
        | zero => exact h0'
        | succ u ih =>
          have hprev := ih (by omega)
          have hfu := hno u (by omega)
          by_contra hne
          have h1 : flipPred (consArg u x) = 1 := by simp [flipPred, consArg_eq_finCons, hprev, hne]
          omega
      exact hk' (hall _ le_rfl)
    obtain ⟨_, hP_lf, _⟩ := muLt_spec hex
    have hfl : P (consArg (leastFlip x) x) = 1 ∧
        P (consArg (leastFlip x + 1) x) ≠ 1 := by
      by_contra hneg
      have h0 : flipPred (consArg (leastFlip x) x) = 0 := by
        simp only [flipPred, consArg_eq_finCons, Fin.cons_zero, Fin.cons_succ]
        rw [ite_eq_right hneg]
      exact hP_lf h0
    exact hfl
  -- Instantiate `uFlip` in `M` at `xVec := fun j => ρ j.val`.
  let xVec : Fin p → M := fun j => ρ j.val
  have hP_eval : ∀ v : M,
      Structure.funMap (L := algLang S) ⟨P, hP⟩ (Fin.cons v xVec) =
      Structure.funMap (L := algLang S) ⟨fA, hfA_alg⟩
        (fun j : Fin p => (Function.update ρ a v) j.val) := fun v => by
    let pf : (algLang S).Formula (Fin (p + 1)) :=
      Term.equal
        (Term.func ⟨P,
          hP⟩ (consTerm (Term.var (Fin.last p)) (fun k : Fin p => Term.var k.castSucc)))
        (Term.func ⟨fA, hfA_alg⟩ (fun j : Fin p =>
          if j.val = a then Term.var (Fin.last p) else Term.var j.castSucc))
    have hpfNat : ∀ z : Fin (p + 1) → ℕ, (let _ := algNatStruct S; pf.Realize z) := fun z => by
      dsimp only
      simp only [pf, P, updA, Formula.realize_equal, Term.realize_func, algNatStruct_funMap,
        realize_consTerm, Term.realize_var]
      congr 1; funext j; by_cases hja : j.val = a <;> simp [hja]
    have hMp := qf_valid_in_model (φ := pf) (BoundedFormula.IsAtomic.equal _ _).isQF hpfNat M
      (Fin.snoc xVec v)
    simp only [pf, Formula.realize_equal, Term.realize_func, realize_consTerm,
      Term.realize_var, Fin.snoc_last, Fin.snoc_castSucc] at hMp
    have hc2 : (fun j : Fin p =>
        (if j.val = a then Term.var (L := algLang S) (Fin.last p)
          else Term.var (L := algLang S) j.castSucc).realize
          (Fin.snoc xVec v)) = fun j : Fin p => (Function.update ρ a v) j.val := by
      funext j; by_cases hja : j.val = a
      · simp [hja, Function.update]
      · simp [hja, Function.update, xVec]
    rwa [hc2] at hMp
  let _ := (embedTacLang T.hasCmod nMod hC.cmod_mem).reduct M
  have hA0_val : Structure.funMap (L := algLang S) ⟨P, hP⟩
      (Fin.cons (Structure.funMap (L := algLang S) (algZeroSym S) Fin.elim0) xVec) =
      Structure.funMap (L := algLang S) (algOneSym S) Fin.elim0 := by
    rw [hP_eval, ← hfA_rep M]
    simp only [tacRealizeIn_iff_realize, realize_subst1, zeroT_eq_func, Term.realize_func,
      realize_elim0] at hA0
    exact hA0
  have hlen_eq : Structure.funMap (L := algLang S) lenTFn xVec = (lenT t).realize ρ := by
    have ht_eq := tacTermIn_eq_algFun hC.cmod_mem M t hpt ρ
    have hlu : ∀ x : Fin p → ℕ, (let _ := algNatStruct S;
        (Term.equal (Term.func lenTFn Term.var)
          (Term.func ⟨fun z => len (z 0), (InODEAlg.proj 0).len⟩
            ![Term.func (L := algLang S) ⟨tFun, htFun⟩ Term.var])).Realize x) := fun _ => by
      dsimp only; rfl
    have hMl := qf_valid_in_model
      (φ := Term.equal (Term.func lenTFn Term.var)
        (Term.func ⟨fun z => len (z 0), (InODEAlg.proj 0).len⟩
          ![Term.func (L := algLang S) ⟨tFun, htFun⟩ Term.var]))
      (BoundedFormula.IsAtomic.equal _ _).isQF hlu M xVec
    simp only [Formula.realize_equal, Term.realize_func, Term.realize_var, realize_vec1] at hMl
    rw [hMl, ← ht_eq]
    simp only [lenT_eq_func, Term.realize_func, realize_vec1]; rfl
  have hAt_val : Structure.funMap (L := algLang S) ⟨P, hP⟩
      (Fin.cons (Structure.funMap (L := algLang S) lenTFn xVec) xVec) ≠
      Structure.funMap (L := algLang S) (algOneSym S) Fin.elim0 := by
    intro h
    rw [hP_eval, hlen_eq, ← hfA_rep M] at h
    rw [tacRealizeIn_iff_realize, realize_subst1] at hAt
    exact hAt h
  have hMflip := qf_valid_in_model huFlipQF huFlipNat M xVec
  simp only [uFlip, lfT, zeroM, oneM, addFn, lenTFn, Formula.realize_imp, Formula.realize_inf,
    Formula.realize_not, Formula.realize_equal, Term.realize_func, Term.realize_var,
    realize_consTerm, realize_vec2, realize_elim0] at hMflip
  obtain ⟨hm1, hm2⟩ := hMflip ⟨hA0_val, hAt_val⟩
  set mVal : M := Structure.funMap (L := algLang S) ⟨leastFlip, hleastFlip⟩ xVec
  have hAm : tacRealizeIn hC.cmod_mem M A (Function.update ρ a mVal) := by
    rw [hfA_rep M, ← hP_eval]; exact hm1
  have hΓm : ∀ φ ∈ A :: Γ, tacRealizeIn hC.cmod_mem M φ (Function.update ρ a mVal) := by
    intro φ hφ
    rcases List.mem_cons.mp hφ with rfl | hφ'
    · exact hAm
    · exact (formula_realize_congr fun y hy => by
        have hya : y ≠ a := fun h => hΓf φ hφ' (h ▸ hy)
        simp [Function.update, hya]).mpr (hΓ φ (List.mem_cons_of_mem _ hφ'))
  obtain ⟨χ, hχm, hχr⟩ := hstep_sem M (Function.update ρ a mVal) hΓm
  rcases List.mem_cons.mp hχm with rfl | hχ'
  · apply hm2
    rw [hP_eval, ← hfA_rep M]
    rw [tacRealizeIn_iff_realize, realize_subst1] at hχr
    have hupd : Function.update (Function.update ρ a mVal) a
        ((addT (b := T.hasCmod) (varT a) oneT).realize (Function.update ρ a mVal)) =
        Function.update ρ a (Structure.funMap (L := algLang S) addFn
          ![mVal, Structure.funMap (L := algLang S) (algOneSym S) Fin.elim0]) := by
      funext y; by_cases hya : y = a
      · subst hya
        simp only [Function.update_self, addT_eq_func, oneT_eq_func, varT_eq_var, Term.realize_func,
          Term.realize_var,
          realize_vec2, realize_elim0]; rfl
      · simp [Function.update, hya]
    rwa [hupd] at hχr
  · apply hnone χ (List.mem_cons_of_mem _ hχ')
    exact (formula_realize_congr fun y hy => by
      have hya : y ≠ a := fun h => hΔf χ hχ' (h ▸ hy)
      simp [Function.update, hya]).mp hχr

end

end Papers.arxiv_2605_23805
