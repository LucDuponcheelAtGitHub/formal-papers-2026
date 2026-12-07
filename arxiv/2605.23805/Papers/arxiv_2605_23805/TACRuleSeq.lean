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

public import Papers.arxiv_2605_23805.TACRuleCollapse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Sequences, Computation History Encoding, and `B₁, B₂, B_f` (`arXiv:2605.23805`, Sec. 4.3)

This module formalizes the sound components of Appendix B.3 (`ArXiv_ICALP.tex:3148-3285`):
fixed-width sequences in `TAC⁰` (`prop:seq`), the `FAC⁰` bit-history encoding/decoding maps
`W : x ↦ \hat{w}_x` and `X : \hat{w}_x ↦ x` (`lemma:wx`), the explicit sharply bounded formula
`B₁(w, x)` with `TAC⁰ ⊢ ∀ x, ∃! w ≤ pad(1, pad(x, x)), B₁(w, x)` (`ArXiv_ICALP.tex:3277`),
and the history formula `B_f(x, y, u)` satisfying `prop:phif` (`ArXiv_ICALP.tex:3268`) and
`cor:esb` (`ArXiv_ICALP.tex:3282`).

## Main results

* `prop_seq` (`seq`, `ArXiv_ICALP.tex:3166`): `seqPred`, `seqLen`, `seqElem`, `seqPrefix`, and
  `seqConcat` are `esb`-definable in `TAC⁰` (and hence in `TAC⁰[n]`).
* `lemma_wx` (`wx`, `ArXiv_ICALP.tex:3194`): `encodeBitHist` (`W`) and `decodeBitHist` (`X`)
  are in `FAC⁰`, with `decodeBitHist (encodeBitHist x) = x`.
* `prop_existsUnique_B1` (`ArXiv_ICALP.tex:3277`): `TAC⁰ ⊢ ∀ x, ∃! w, B₁(w, x)`.
* `prop_phif` (`phif`, `ArXiv_ICALP.tex:3268`): in `ℕ`, `B_f(x, y, u)` defines `y = f(x)` and
  its history `u`.
* `cor_esb` (`esb`, `ArXiv_ICALP.tex:3282`): `B_f` is an `esb`-formula in `TAC⁰` and `TAC⁰[n]`.
-/

namespace Papers.arxiv_2605_23805

open FirstOrder FirstOrder.Language

private theorem fv_not_sq {L : FirstOrder.Language} (φ : L.Formula ℕ) :
    φ.not.freeVarFinset = φ.freeVarFinset := by
  change (φ.imp ⊥).freeVarFinset = _; simp [BoundedFormula.freeVarFinset]

private theorem fv_imp_sq {L : FirstOrder.Language} (φ ψ : L.Formula ℕ) :
    (φ.imp ψ).freeVarFinset = φ.freeVarFinset ∪ ψ.freeVarFinset := rfl

private theorem fv_inf_sq {L : FirstOrder.Language} (φ ψ : L.Formula ℕ) :
    (φ ⊓ ψ).freeVarFinset = φ.freeVarFinset ∪ ψ.freeVarFinset := by
  change ((φ.imp ψ.not).not).freeVarFinset = _
  rw [fv_not_sq, fv_imp_sq, fv_not_sq]

private theorem fv_sup_sq {L : FirstOrder.Language} (φ ψ : L.Formula ℕ) :
    (φ ⊔ ψ).freeVarFinset = φ.freeVarFinset ∪ ψ.freeVarFinset := by
  change (φ.not.imp ψ).freeVarFinset = _; rw [fv_imp_sq, fv_not_sq]

private theorem fv_iff_sq {L : FirstOrder.Language} (φ ψ : L.Formula ℕ) :
    (φ.iff ψ).freeVarFinset = φ.freeVarFinset ∪ ψ.freeVarFinset := by
  change ((φ.imp ψ) ⊓ (ψ.imp φ)).freeVarFinset = _
  rw [fv_inf_sq, fv_imp_sq, fv_imp_sq]; ext v; simp only [Finset.mem_union]; tauto

private theorem varFinsetLeft_relabel_inl_sq {L : FirstOrder.Language} {t : L.Term ℕ} {v : ℕ}
    (hv : v ∈ (t.relabel (Sum.inl : ℕ → ℕ ⊕ Fin 0)).varFinsetLeft) : v ∈ t.varFinset := by
  induction t with
  | var y => simpa [Term.relabel, Term.varFinsetLeft, Term.varFinset] using hv
  | func f ts ih =>
    simp only [Term.relabel, Term.varFinsetLeft, Term.varFinset, Finset.mem_biUnion,
      Finset.mem_univ, true_and] at hv ⊢
    obtain ⟨i, hi⟩ := hv; exact ⟨i, ih i hi⟩

private theorem fv_eqF_sq {b : Bool} (t u : (tacLang b).Term ℕ) :
    (eqF t u).freeVarFinset ⊆ t.varFinset ∪ u.varFinset := by
  intro v hv
  change v ∈ ((t.relabel (Sum.inl : ℕ → ℕ ⊕ Fin 0)).varFinsetLeft ∪
    (u.relabel (Sum.inl : ℕ → ℕ ⊕ Fin 0)).varFinsetLeft) at hv
  rw [Finset.mem_union] at hv ⊢
  rcases hv with h | h
  · exact Or.inl (varFinsetLeft_relabel_inl_sq h)
  · exact Or.inr (varFinsetLeft_relabel_inl_sq h)

private theorem fv_leF_sq {b : Bool} (t u : (tacLang b).Term ℕ) :
    (leF t u).freeVarFinset ⊆ t.varFinset ∪ u.varFinset := by
  intro v hv
  simp only [leF_eq_rel, Relations.formula, Relations.boundedFormula, BoundedFormula.freeVarFinset,
    Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union] at hv ⊢
  obtain ⟨i, hi⟩ := hv
  fin_cases i
  · exact Or.inl (varFinsetLeft_relabel_inl_sq hi)
  · exact Or.inr (varFinsetLeft_relabel_inl_sq hi)

private theorem fv_neF_sq {b : Bool} (t u : (tacLang b).Term ℕ) :
    (neF t u).freeVarFinset ⊆ t.varFinset ∪ u.varFinset := by
  change (eqF t u).not.freeVarFinset ⊆ _; rw [fv_not_sq]; exact fv_eqF_sq t u

private theorem fv_ltF_sq {b : Bool} (t u : (tacLang b).Term ℕ) :
    (ltF t u).freeVarFinset ⊆ t.varFinset ∪ u.varFinset := by
  change (leF t u ⊓ neF t u).freeVarFinset ⊆ _; rw [fv_inf_sq]
  exact Finset.union_subset (fv_leF_sq t u) (fv_neF_sq t u)

private theorem varFinset_varT_sq {b : Bool} (x : ℕ) :
    (varT (b := b) x).varFinset = {x} := rfl

private theorem varFinset_zeroT_sq {b : Bool} : (zeroT (b := b)).varFinset = ∅ := by
  simp [Term.varFinset]

private theorem varFinset_oneT_sq {b : Bool} : (oneT (b := b)).varFinset = ∅ := by
  simp [Term.varFinset]

private theorem varFinset_lenT_sq {b : Bool} (t : (tacLang b).Term ℕ) :
    (lenT t).varFinset = t.varFinset := by simp [Term.varFinset]

private theorem varFinset_div2T_sq {b : Bool} (t : (tacLang b).Term ℕ) :
    (div2T t).varFinset = t.varFinset := by simp [Term.varFinset]

private theorem varFinset_addT_sq {b : Bool} (t u : (tacLang b).Term ℕ) :
    (addT t u).varFinset = t.varFinset ∪ u.varFinset := by
  ext v; simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_union]
  constructor
  · rintro ⟨i, hi⟩; fin_cases i
    · exact Or.inl hi
    · exact Or.inr hi
  · rintro (h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩

private theorem varFinset_subT_sq {b : Bool} (t u : (tacLang b).Term ℕ) :
    (subT t u).varFinset = t.varFinset ∪ u.varFinset := by
  ext v; simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_union]
  constructor
  · rintro ⟨i, hi⟩; fin_cases i
    · exact Or.inl hi
    · exact Or.inr hi
  · rintro (h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩

private theorem varFinset_padT_sq {b : Bool} (t u : (tacLang b).Term ℕ) :
    (padT t u).varFinset = t.varFinset ∪ u.varFinset := by
  ext v; simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_union]
  constructor
  · rintro ⟨i, hi⟩; fin_cases i
    · exact Or.inl hi
    · exact Or.inr hi
  · rintro (h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩

private theorem varFinset_mspT_sq {b : Bool} (t u : (tacLang b).Term ℕ) :
    (mspT t u).varFinset = t.varFinset ∪ u.varFinset := by
  ext v; simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_union]
  constructor
  · rintro ⟨i, hi⟩; fin_cases i
    · exact Or.inl hi
    · exact Or.inr hi
  · rintro (h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩

private theorem varFinset_mod2T_sq {b : Bool} (t : (tacLang b).Term ℕ) :
    (mod2T t).varFinset = t.varFinset := by
  change (subT t (addT (div2T t) (div2T t))).varFinset = _
  rw [varFinset_subT_sq, varFinset_addT_sq, varFinset_div2T_sq]; simp

private theorem varFinset_bitT_sq {b : Bool} (i t : (tacLang b).Term ℕ) :
    (bitT i t).varFinset = t.varFinset ∪ i.varFinset := by
  change (mod2T (mspT t i)).varFinset = _
  rw [varFinset_mod2T_sq, varFinset_mspT_sq]

private theorem subst_varT_sq {b : Bool} (x : ℕ) (σ : ℕ → (tacLang b).Term ℕ) :
    (varT x).subst σ = σ x := rfl

private theorem subst_oneT_sq {b : Bool} (σ : ℕ → (tacLang b).Term ℕ) :
    (oneT (b := b)).subst σ = oneT := by
  simp only [oneT_eq_func, Term.subst]; congr 1; funext i; exact Fin.elim0 i

private theorem subst_lenT_sq {b : Bool} (t : (tacLang b).Term ℕ) (σ : ℕ → (tacLang b).Term ℕ) :
    (lenT t).subst σ = lenT (t.subst σ) := by
  simp only [lenT_eq_func, Term.subst]; congr 1; funext i; fin_cases i; rfl

private theorem subst_div2T_sq {b : Bool} (t : (tacLang b).Term ℕ) (σ : ℕ → (tacLang b).Term ℕ) :
    (div2T t).subst σ = div2T (t.subst σ) := by
  simp only [div2T_eq_func, Term.subst]; congr 1; funext i; fin_cases i; rfl

private theorem subst_addT_sq {b : Bool} (t u : (tacLang b).Term ℕ) (σ : ℕ → (tacLang b).Term ℕ) :
    (addT t u).subst σ = addT (t.subst σ) (u.subst σ) := by
  simp only [addT_eq_func, Term.subst]; congr 1; funext i; fin_cases i <;> rfl

private theorem subst_subT_sq {b : Bool} (t u : (tacLang b).Term ℕ) (σ : ℕ → (tacLang b).Term ℕ) :
    (subT t u).subst σ = subT (t.subst σ) (u.subst σ) := by
  simp only [subT_eq_func, Term.subst]; congr 1; funext i; fin_cases i <;> rfl

private theorem subst_padT_sq {b : Bool} (t u : (tacLang b).Term ℕ) (σ : ℕ → (tacLang b).Term ℕ) :
    (padT t u).subst σ = padT (t.subst σ) (u.subst σ) := by
  simp only [padT_eq_func, Term.subst]; congr 1; funext i; fin_cases i <;> rfl

private theorem subst_mspT_sq {b : Bool} (t u : (tacLang b).Term ℕ) (σ : ℕ → (tacLang b).Term ℕ) :
    (mspT t u).subst σ = mspT (t.subst σ) (u.subst σ) := by
  simp only [mspT_eq_func, Term.subst]; congr 1; funext i; fin_cases i <;> rfl

private theorem subst_mod2T_sq {b : Bool} (t : (tacLang b).Term ℕ) (σ : ℕ → (tacLang b).Term ℕ) :
    (mod2T t).subst σ = mod2T (t.subst σ) := by
  simp only [mod2T_eq_sub, twoMulT_eq_add, subst_subT_sq, subst_addT_sq, subst_div2T_sq]

private theorem subst_bitT_sq {b : Bool} (i t : (tacLang b).Term ℕ) (σ : ℕ → (tacLang b).Term ℕ) :
    (bitT i t).subst σ = bitT (i.subst σ) (t.subst σ) := by
  simp only [bitT_eq_mod2, subst_mod2T_sq, subst_mspT_sq]

private theorem subst1_self_sq {b : Bool} (x : ℕ) (φ : (tacLang b).Formula ℕ) :
    subst1 x (varT x) φ = φ := by
  have hfn : (fun y => if y = x then (varT (b := b) x) else varT y) = Term.var := by
    funext y; by_cases hy : y = x <;> simp [hy]
  change φ.subst _ = φ; rw [hfn, formula_subst_var]

private theorem realize_mod2T_nat {b : Bool} {nMod : ℕ} (t : (tacLang b).Term ℕ) (ρ : ℕ → ℕ) :
    @Term.realize (tacLang b) ℕ (tacNatStruct b nMod) ℕ ρ (mod2T t) =
      @Term.realize (tacLang b) ℕ (tacNatStruct b nMod) ℕ ρ t % 2 := by
  let _ := tacNatStruct b nMod
  simp only [mod2T_eq_sub, twoMulT_eq_add, realize_subT_nat, realize_addT_nat, realize_div2T_nat]
  omega

private theorem realize_bitT_nat {b : Bool} {nMod : ℕ} (i t : (tacLang b).Term ℕ) (ρ : ℕ → ℕ) :
    @Term.realize (tacLang b) ℕ (tacNatStruct b nMod) ℕ ρ (bitT i t) =
      bit (@Term.realize (tacLang b) ℕ (tacNatStruct b nMod) ℕ ρ i)
        (@Term.realize (tacLang b) ℕ (tacNatStruct b nMod) ℕ ρ t) := by
  let _ := tacNatStruct b nMod
  simp only [bitT_eq_mod2, realize_mod2T_nat, realize_mspT_nat, bit_eq_div_mod, msp_eq_div]

public section

/-! ### Fixed-Width Sequences in `TAC⁰` (`ArXiv_ICALP.tex:3151-3174`, `prop:seq`) -/

/-- Number of `(len b + 1)`-bit blocks in `a` (`lh(a, b)`, `ArXiv_ICALP.tex:3157`). -/
def seqLen (a b : ℕ) : ℕ := len a / (len b + 1)

/-- Characteristic predicate `seq(a, b)`: `len a` is a multiple of `len b + 1`
(`ArXiv_ICALP.tex:3168`). -/
def seqPred (a b : ℕ) : ℕ := if len a % (len b + 1) = 0 then 1 else 0

/-- Prefix `⟨w(0), ..., w(i)⟩` (`w[i]`, `ArXiv_ICALP.tex:3171`): drop the trailing
`(seqLen a b - 1 - i) * (len b + 1)` bits from `a`. -/
def seqPrefix (a b i : ℕ) : ℕ := msp a ((seqLen a b - 1 - i) * (len b + 1))

/-- The `i`-th element `w(i)` (`ArXiv_ICALP.tex:3170`): low `len b + 1` bits of `w[i]`. -/
def seqElem (a b i : ℕ) : ℕ := seqPrefix a b i % 2 ^ (len b + 1)

/-- Sequence concatenation `w * u = pad(w, u) + u` (`ArXiv_ICALP.tex:3172`). -/
def seqConcat (a₁ a₂ : ℕ) : ℕ := pad a₁ a₂ + a₂

/-- `seqLen` belongs to `InACDL`. -/
theorem inACDL_seqLen : InACDL (fun x : Fin 2 → ℕ => seqLen (x 0) (x 1)) := by
  let B : (Fin 2 → ℕ) → ℕ := fun x => pad 1 ((x 0 + x 1) + 2)
  have hB : InACDL B :=
    inODEAlg_pad (.one 2) (((InODEAlg.proj 0).add (.proj 1)).add (InODEAlg.const 2 2))
  have hBlen : ∀ x : Fin 2 → ℕ, len (B x) = len (x 0 + x 1 + 2) + 1 := fun x => by
    simp [B, pad_eq_mul, len_two_pow]
  exact inODEAlg_div_lt_len (InODEAlg.proj 0).len ((InODEAlg.proj 1).len.add (.one 2)) hB
    (fun x => by
      have h1 : len (x 0) ≤ len (x 0 + x 1 + 2) := len_mono (by omega)
      rw [hBlen]; omega)
    (fun _ => by omega)
    (fun x => by
      have h1 : len (x 1) ≤ len (x 0 + x 1 + 2) := len_mono (by omega)
      rw [hBlen]; omega)

/-- `seqPred` belongs to `InACDL`. -/
theorem inACDL_seqPred : InACDL (fun x : Fin 2 → ℕ => seqPred (x 0) (x 1)) := by
  let B : (Fin 2 → ℕ) → ℕ := fun x => pad 1 ((x 0 + x 1) + 2)
  have hB : InACDL B :=
    inODEAlg_pad (.one 2) (((InODEAlg.proj 0).add (.proj 1)).add (InODEAlg.const 2 2))
  have hBlen : ∀ x : Fin 2 → ℕ, len (B x) = len (x 0 + x 1 + 2) + 1 := fun x => by
    simp [B, pad_eq_mul, len_two_pow]
  have hmod : InACDL (fun x : Fin 2 → ℕ => len (x 0) % (len (x 1) + 1)) :=
    inODEAlg_mod_lt_len (InODEAlg.proj 0).len ((InODEAlg.proj 1).len.add (.one 2)) hB
      (fun x => by
        have h1 : len (x 0) ≤ len (x 0 + x 1 + 2) := len_mono (by omega)
        rw [hBlen]; omega)
      (fun _ => by omega)
      (fun x => by
        have h1 : len (x 1) ≤ len (x 0 + x 1 + 2) := len_mono (by omega)
        rw [hBlen]; omega)
  exact InODEAlg.eqInd hmod (.zero 2)

/-- `seqPrefix` belongs to `InACDL`. -/
theorem inACDL_seqPrefix : InACDL (fun x : Fin 3 → ℕ => seqPrefix (x 0) (x 1) (x 2)) := by
  have hlen : InACDL (fun x : Fin 3 → ℕ => seqLen (x 0) (x 1)) :=
    InODEAlg.comp2 inACDL_seqLen (.proj 0) (.proj 1)
  let B : (Fin 3 → ℕ) → ℕ := fun x => pad 1 ((x 0 + x 1) + 2)
  have hB : InACDL B :=
    inODEAlg_pad (.one 3) (((InODEAlg.proj 0).add (.proj 1)).add (InODEAlg.const 3 2))
  have hBlen : ∀ x : Fin 3 → ℕ, len (B x) = len (x 0 + x 1 + 2) + 1 := fun x => by
    simp [B, pad_eq_mul, len_two_pow]
  have hshift : InACDL (fun x : Fin 3 → ℕ => (seqLen (x 0) (x 1) - 1 - x 2) * (len (x 1) + 1)) :=
    inODEAlg_mul_le_len ((hlen.sub (.one 3)).sub (.proj 2))
      ((InODEAlg.proj 1).len.add (.one 3)) hB
      (fun x => by
        have h1 : seqLen (x 0) (x 1) ≤ len (x 0) := Nat.div_le_self _ _
        have h2 : len (x 0) ≤ len (x 0 + x 1 + 2) := len_mono (by omega)
        rw [hBlen]; omega)
      (fun x => by
        have h1 : len (x 1) ≤ len (x 0 + x 1 + 2) := len_mono (by omega)
        rw [hBlen]; omega)
  exact inODEAlg_msp (.proj 0) hshift

/-- `seqElem` belongs to `InACDL`. -/
theorem inACDL_seqElem : InACDL (fun x : Fin 3 → ℕ => seqElem (x 0) (x 1) (x 2)) := by
  let B : (Fin 3 → ℕ) → ℕ := fun x => pad 1 (x 0)
  have hB : InACDL B := inODEAlg_pad (.one 3) (.proj 0)
  let P : (Fin 4 → ℕ) → ℕ := fun args =>
    if (if args 0 < len (args 2) + 1 then 1 else 0) ≠ 0 ∧
        bit (args 0) (seqPrefix (args 1) (args 2) (args 3)) ≠ 0
    then 1 else 0
  have hP : InACDL P := by
    have hpref : InACDL (fun args : Fin 4 → ℕ => seqPrefix (args 1) (args 2) (args 3)) := by
      have hc := InODEAlg.comp inACDL_seqPrefix
        (hs := ![fun a : Fin 4 → ℕ => a 1, fun a => a 2, fun a => a 3])
        (fun i => by
          fin_cases i
          · exact .proj 1
          · exact .proj 2
          · exact .proj 3)
      convert hc using 1
      funext a; congr 1
    exact (InODEAlg.ltInd (.proj 0) ((InODEAlg.proj 2).len.add (.one 4))).andBool
      ((InODEAlg.proj 0).bit hpref)
  refine inODEAlg_bitBuild hB hP (fun x => ?_) (fun x r _ => ?_)
  · have h1 : seqElem (x 0) (x 1) (x 2) ≤ seqPrefix (x 0) (x 1) (x 2) := Nat.mod_le _ _
    have h2 : seqPrefix (x 0) (x 1) (x 2) ≤ x 0 := Nat.div_le_self _ _
    have h3 : x 0 < 2 ^ len (x 0) := lt_two_pow_len _
    have h4 : len (x 0) ≤ len (B x) := by simp [B, pad_eq_mul, len_two_pow]
    exact lt_of_le_of_lt (h1.trans h2) (h3.trans_le (Nat.pow_le_pow_right (by omega) h4))
  · have hP_eval : P (consArg r x) =
        if (if r < len (x 1) + 1 then 1 else 0) ≠ 0 ∧
            bit r (seqPrefix (x 0) (x 1) (x 2)) ≠ 0
        then 1 else 0 := rfl
    rw [seqElem, Nat.testBit_mod_two_pow, hP_eval]
    by_cases hlt : r < len (x 1) + 1
    · simp only [hlt, decide_true, Bool.true_and, ↓reduceIte, bit]
      cases (seqPrefix (x 0) (x 1) (x 2)).testBit r <;> decide
    · simp [hlt]

/-- `seqConcat` belongs to `InACDL`. -/
theorem inACDL_seqConcat : InACDL (fun x : Fin 2 → ℕ => seqConcat (x 0) (x 1)) :=
  (inODEAlg_pad (.proj 0) (.proj 1)).add (.proj 1)

/-- Proposition `seq` (`ArXiv_ICALP.tex:3166`): `seqPred`, `seqLen`, `seqElem`, `seqPrefix`, and
`seqConcat` are `esb`-definable in `TAC⁰` (and therefore in `TAC⁰[n]` for every `n`). -/
theorem prop_seq (n : ℕ) :
    IsEsbDefinable (tac0RuleSpec n) 0 (fun x : Fin 2 → ℕ => seqPred (x 0) (x 1)) ∧
    IsEsbDefinable (tac0RuleSpec n) 0 (fun x : Fin 2 → ℕ => seqLen (x 0) (x 1)) ∧
    IsEsbDefinable (tac0RuleSpec n) 0 (fun x : Fin 3 → ℕ => seqElem (x 0) (x 1) (x 2)) ∧
    IsEsbDefinable (tac0RuleSpec n) 0 (fun x : Fin 3 → ℕ => seqPrefix (x 0) (x 1) (x 2)) ∧
    IsEsbDefinable (tac0RuleSpec n) 0 (fun x : Fin 2 → ℕ => seqConcat (x 0) (x 1)) :=
  ⟨(tac0Rule_esbDefinable_iff n).mpr (lemma_FACTAC (inFAC0_iff_inACDL.mpr inACDL_seqPred)),
   (tac0Rule_esbDefinable_iff n).mpr (lemma_FACTAC (inFAC0_iff_inACDL.mpr inACDL_seqLen)),
   (tac0Rule_esbDefinable_iff n).mpr (lemma_FACTAC (inFAC0_iff_inACDL.mpr inACDL_seqElem)),
   (tac0Rule_esbDefinable_iff n).mpr (lemma_FACTAC (inFAC0_iff_inACDL.mpr inACDL_seqPrefix)),
   (tac0Rule_esbDefinable_iff n).mpr (lemma_FACTAC (inFAC0_iff_inACDL.mpr inACDL_seqConcat))⟩

/-! ### Bit-History Encoding `W : x ↦ \hat{w}_x` and Decoding `X : \hat{w}_x ↦ x` (`lemma:wx`) -/

/-- Fixed-width 2-bit encoding `W(x) = \hat{w}_x` of the bits of `x` (`ArXiv_ICALP.tex:3188-3200`):
slot `i < len x` holds `2 + bit i x ∈ {2, 3}` (exact length `2 = |1| + 1`). -/
def encodeBitHist (x : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (len x), (2 + bit i x) * 2 ^ (2 * i)

/-- Decoding map `X(w)` recovering `x` from `W(x)` (`ArXiv_ICALP.tex:3200`). -/
def decodeBitHist (w : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (len w / 2), bit (2 * i) w * 2 ^ i

/-- Upper bound `encodeBitHist x < 2 ^ (2 * len x)`. -/
theorem encodeBitHist_lt (x : ℕ) : encodeBitHist x < 2 ^ (2 * len x) := by
  unfold encodeBitHist
  generalize len x = L
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, Nat.mul_succ, pow_add]
    have hbit : 2 + bit L x ≤ 3 := by have := bit_le_one L x; omega
    have hmul : (2 + bit L x) * 2 ^ (2 * L) ≤ 3 * 2 ^ (2 * L) := Nat.mul_le_mul_right _ hbit
    have h2 : (2 : ℕ) ^ 2 = 4 := by decide
    rw [h2]; omega

/-- Bit characterization of `encodeBitHist x`. -/
theorem testBit_encodeBitHist (x r : ℕ) :
    (encodeBitHist x).testBit r =
      if r < 2 * len x then (if r % 2 = 1 then true else x.testBit (r / 2)) else false := by
  have hgen : ∀ (L : ℕ) (r : ℕ),
      (∑ i ∈ Finset.range L, (2 + bit i x) * 2 ^ (2 * i)).testBit r =
        if r < 2 * L then (if r % 2 = 1 then true else x.testBit (r / 2)) else false := by
    intro L
    induction L with
    | zero => intro r; simp
    | succ L ih =>
      intro r
      rw [Finset.sum_range_succ]
      have hlt : ∑ i ∈ Finset.range L, (2 + bit i x) * 2 ^ (2 * i) < 2 ^ (2 * L) := by
        clear ih r
        induction L with
        | zero => simp
        | succ m ihm =>
          rw [Finset.sum_range_succ, Nat.mul_succ, pow_add]
          have hbit : 2 + bit m x ≤ 3 := by have := bit_le_one m x; omega
          have hmul : (2 + bit m x) * 2 ^ (2 * m) ≤ 3 * 2 ^ (2 * m) := Nat.mul_le_mul_right _ hbit
          have h2 : (2 : ℕ) ^ 2 = 4 := by decide
          rw [h2]; omega
      by_cases hlow : r < 2 * L
      · have hpow : 2 ^ (2 * L) = (2 * 2 ^ (2 * L - r - 1)) * 2 ^ r := by
          conv_lhs => rw [show 2 * L = (2 * L - r - 1) + 1 + r by omega, pow_add, pow_add, pow_one,
            mul_comm (2 ^ (2 * L - r - 1)) 2]
        have htb : (∑ i ∈ Finset.range L, (2 + bit i x) * 2 ^ (2 * i) +
            (2 + bit L x) * 2 ^ (2 * L)).testBit r =
            (∑ i ∈ Finset.range L, (2 + bit i x) * 2 ^ (2 * i)).testBit r := by
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hpow,
            ← mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos r),
            mul_left_comm (2 + bit L x) 2, Nat.add_mul_mod_self_left]
        rw [htb, ih r, ite_eq_left hlow, ite_eq_left (by omega : r < 2 * (L + 1))]
      · by_cases hmid : r < 2 * (L + 1)
        · rw [ite_eq_left hmid]
          have hge : 2 * L ≤ r := not_lt.mp hlow
          have hdiv : (∑ i ∈ Finset.range L, (2 + bit i x) * 2 ^ (2 * i) +
              (2 + bit L x) * 2 ^ (2 * L)) / 2 ^ (2 * L) = 2 + bit L x := by
            rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlt, zero_add]
          have hpow : 2 ^ r = 2 ^ (2 * L) * 2 ^ (r - 2 * L) := by
            rw [← pow_add, Nat.add_sub_of_le hge]
          have htb : (∑ i ∈ Finset.range L, (2 + bit i x) * 2 ^ (2 * i) +
              (2 + bit L x) * 2 ^ (2 * L)).testBit r = (2 + bit L x).testBit (r - 2 * L) := by
            rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hpow,
              ← Nat.div_div_eq_div_mul, hdiv]
          rw [htb]
          have hcases : r = 2 * L ∨ r = 2 * L + 1 := by omega
          rcases hcases with rfl | rfl
          · have hsub : 2 * L - 2 * L = 0 := Nat.sub_self _
            have hmod : (2 * L) % 2 = 0 := by omega
            have hq : (2 * L) / 2 = L := by omega
            rw [hsub, hmod, hq, ite_eq_right (by omega : (0 : ℕ) ≠ 1)]
            simp only [bit]; cases x.testBit L <;> decide
          · have hsub : 2 * L + 1 - 2 * L = 1 := by omega
            have hmod : (2 * L + 1) % 2 = 1 := by omega
            rw [hsub, hmod, ite_eq_left rfl]
            simp only [bit]; cases x.testBit L <;> decide
        · rw [ite_eq_right hmid]
          have hlt2 : ∑ i ∈ Finset.range L, (2 + bit i x) * 2 ^ (2 * i) +
              (2 + bit L x) * 2 ^ (2 * L) < 2 ^ r := by
            have hbit : 2 + bit L x ≤ 3 := by have := bit_le_one L x; omega
            have h1 : ∑ i ∈ Finset.range L, (2 + bit i x) * 2 ^ (2 * i) +
                (2 + bit L x) * 2 ^ (2 * L) < 2 ^ (2 * (L + 1)) := by
              have hmul : (2 + bit L x) * 2 ^ (2 * L) ≤ 3 * 2 ^ (2 * L) :=
                Nat.mul_le_mul_right _ hbit
              rw [Nat.mul_succ, pow_add, show (2 : ℕ) ^ 2 = 4 by decide]; omega
            exact h1.trans_le (Nat.pow_le_pow_right (by omega) (not_lt.mp hmid))
          exact Nat.testBit_lt_two_pow hlt2
  exact hgen (len x) r

/-- Exact length identity: `len (encodeBitHist x) = 2 * len x`. -/
theorem len_encodeBitHist (x : ℕ) : len (encodeBitHist x) = 2 * len x := by
  by_cases hx : x = 0
  · subst hx; simp [encodeBitHist, len_zero]
  · have hpos : 0 < len x := len_pos_of_ne_zero hx
    have hle : len (encodeBitHist x) ≤ 2 * len x :=
      len_le_iff_lt_two_pow.mpr (encodeBitHist_lt x)
    have htb : (encodeBitHist x).testBit (2 * len x - 1) = true := by
      rw [testBit_encodeBitHist, ite_eq_left (by omega), ite_eq_left (by omega)]
    have hge : 2 * len x - 1 < len (encodeBitHist x) := by
      by_contra h
      rw [Nat.testBit_lt_two_pow
        ((lt_two_pow_len _).trans_le (Nat.pow_le_pow_right (by omega) (not_lt.mp h)))] at htb
      cases htb
    omega

/-- Bit characterization of `decodeBitHist w`. -/
theorem testBit_decodeBitHist (w r : ℕ) :
    (decodeBitHist w).testBit r = if r < len w / 2 then w.testBit (2 * r) else false := by
  have hgen : ∀ (L : ℕ) (r : ℕ),
      (∑ i ∈ Finset.range L, bit (2 * i) w * 2 ^ i).testBit r =
        if r < L then w.testBit (2 * r) else false := by
    intro L
    induction L with
    | zero => intro r; simp
    | succ L ih =>
      intro r
      rw [Finset.sum_range_succ]
      have hlt : ∑ i ∈ Finset.range L, bit (2 * i) w * 2 ^ i < 2 ^ L := by
        clear ih r
        induction L with
        | zero => simp
        | succ m ihm =>
          rw [Finset.sum_range_succ, pow_succ]
          have hmul : bit (2 * m) w * 2 ^ m ≤ 1 * 2 ^ m :=
            Nat.mul_le_mul_right _ (bit_le_one (2 * m) w)
          omega
      by_cases hlow : r < L
      · have hpow : 2 ^ L = (2 * 2 ^ (L - r - 1)) * 2 ^ r := by
          conv_lhs => rw [show L = (L - r - 1) + 1 + r by omega, pow_add, pow_add, pow_one,
            mul_comm (2 ^ (L - r - 1)) 2]
        have htb : (∑ i ∈ Finset.range L, bit (2 * i) w * 2 ^ i +
            bit (2 * L) w * 2 ^ L).testBit r =
            (∑ i ∈ Finset.range L, bit (2 * i) w * 2 ^ i).testBit r := by
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hpow,
            ← mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos r),
            mul_left_comm (bit (2 * L) w) 2, Nat.add_mul_mod_self_left]
        rw [htb, ih r, ite_eq_left hlow, ite_eq_left (Nat.lt_succ_of_lt hlow)]
      · by_cases heq : r = L
        · subst heq
          rw [ite_eq_left (Nat.lt_succ_self r), Nat.testBit_eq_decide_div_mod_eq,
            Nat.add_mul_div_right _ _ (Nat.two_pow_pos r), Nat.div_eq_of_lt hlt, zero_add]
          cases htb : w.testBit (2 * r) <;> simp [bit, htb]
        · rw [ite_eq_right (by omega)]
          have h1 : ∑ i ∈ Finset.range L, bit (2 * i) w * 2 ^ i + bit (2 * L) w * 2 ^ L <
              2 ^ (L + 1) := by
            rw [pow_succ]
            have hmul : bit (2 * L) w * 2 ^ L ≤ 1 * 2 ^ L :=
              Nat.mul_le_mul_right _ (bit_le_one (2 * L) w)
            omega
          exact Nat.testBit_lt_two_pow
            (h1.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))
  exact hgen (len w / 2) r

/-- `X` is a left inverse to `W`: `decodeBitHist (encodeBitHist x) = x`. -/
theorem decodeBitHist_encodeBitHist (x : ℕ) : decodeBitHist (encodeBitHist x) = x := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_decodeBitHist, len_encodeBitHist, Nat.mul_div_cancel_left _ (by omega)]
  by_cases hr : r < len x
  · rw [ite_eq_left hr, testBit_encodeBitHist, ite_eq_left (by omega),
      ite_eq_right (by omega : (2 * r) % 2 ≠ 1), Nat.mul_div_cancel_left _ (by omega)]
  · rw [ite_eq_right hr]
    exact (Nat.testBit_lt_two_pow
      ((lt_two_pow_len x).trans_le (Nat.pow_le_pow_right (by omega) (not_lt.mp hr)))).symm

/-- Lemma `wx` (`ArXiv_ICALP.tex:3194`): both `W : x ↦ \hat{w}_x` (`encodeBitHist`) and
`X : \hat{w}_x ↦ x` (`decodeBitHist`) are computable in `FAC⁰`. -/
theorem lemma_wx :
    InFAC0 (fun a : Fin 1 → ℕ => encodeBitHist (a 0)) ∧
    InFAC0 (fun a : Fin 1 → ℕ => decodeBitHist (a 0)) := by
  constructor
  · -- `W` in `ACDL` via `inODEAlg_bitBuild` with bound `pad (pad 1 x) x`.
    refine inFAC0_iff_inACDL.mpr ?_
    let B : (Fin 1 → ℕ) → ℕ := fun a => pad (pad 1 (a 0)) (a 0)
    have hB : InACDL B := inODEAlg_pad (inODEAlg_pad (.one 1) (.proj 0)) (.proj 0)
    have hBlen : ∀ a : Fin 1 → ℕ, len (B a) = 2 * len (a 0) + 1 := fun a => by
      simp only [B, pad_eq_mul, mul_one, ← pow_add, len_two_pow]; omega
    let P : (Fin 2 → ℕ) → ℕ := fun args =>
      if (if args 0 < len (args 1) + len (args 1) then 1 else 0) ≠ 0 ∧
          (if (if args 0 - (args 0 / 2 + args 0 / 2) = 1 then 1 else 0) ≠ 0 ∨
              bit (args 0 / 2) (args 1) ≠ 0 then 1 else 0) ≠ 0
      then 1 else 0
    have hP : InACDL P :=
      (InODEAlg.ltInd (.proj 0) ((InODEAlg.proj 1).len.add (InODEAlg.proj 1).len)).andBool
        ((InODEAlg.eqInd ((InODEAlg.proj 0).sub ((InODEAlg.proj 0).div2.add (InODEAlg.proj 0).div2))
          (.one 2)).orBool ((InODEAlg.proj 0).div2.bit (.proj 1)))
    refine inODEAlg_bitBuild hB hP (fun a => ?_) (fun a r _ => ?_)
    · exact (encodeBitHist_lt (a 0)).trans_le
        (Nat.pow_le_pow_right (by omega) (by rw [hBlen]; omega))
    · rw [testBit_encodeBitHist]
      simp only [P, consArg_eq_finCons, Fin.cons_zero, Fin.cons_one, bit]
      have hmod : r - (r / 2 + r / 2) = r % 2 := by omega
      rw [hmod]
      by_cases hr : r < 2 * len (a 0)
      · have hr' : r < len (a 0) + len (a 0) := by omega
        rw [ite_eq_left hr, ite_eq_left hr']
        by_cases hm : r % 2 = 1
        · simp [hm]
        · simp only [hm, ↓reduceIte, one_ne_zero, ne_eq, not_false_eq_true, true_and]
          cases (a 0).testBit (r / 2) <;> simp
      · have hr' : ¬ (r < len (a 0) + len (a 0)) := by omega
        simp [hr, hr']
  · -- `X` in `ACDL` via `inODEAlg_bitBuild` with bound `pad 1 w`.
    refine inFAC0_iff_inACDL.mpr ?_
    let B : (Fin 1 → ℕ) → ℕ := fun a => pad 1 (a 0)
    have hB : InACDL B := inODEAlg_pad (.one 1) (.proj 0)
    have hBlen : ∀ a : Fin 1 → ℕ, len (B a) = len (a 0) + 1 := fun a => by
      simp [B, pad_eq_mul, len_two_pow]
    let P : (Fin 2 → ℕ) → ℕ := fun args =>
      if (if args 0 < len (args 1) / 2 then 1 else 0) ≠ 0 ∧
          bit (args 0 + args 0) (args 1) ≠ 0
      then 1 else 0
    have hP : InACDL P :=
      (InODEAlg.ltInd (.proj 0) (InODEAlg.proj 1).len.div2).andBool
        (((InODEAlg.proj 0).add (.proj 0)).bit (.proj 1))
    refine inODEAlg_bitBuild hB hP (fun a => ?_) (fun a r _ => ?_)
    · have hlt : decodeBitHist (a 0) < 2 ^ (len (a 0) / 2) := by
        unfold decodeBitHist
        generalize len (a 0) / 2 = L
        induction L with
        | zero => simp
        | succ m ihm =>
          rw [Finset.sum_range_succ, pow_succ]
          have hmul : bit (2 * m) (a 0) * 2 ^ m ≤ 1 * 2 ^ m :=
            Nat.mul_le_mul_right _ (bit_le_one (2 * m) (a 0))
          omega
      exact hlt.trans_le (Nat.pow_le_pow_right (by omega) (by rw [hBlen]; omega))
    · rw [testBit_decodeBitHist]
      simp only [P, consArg_eq_finCons, Fin.cons_zero, Fin.cons_one, bit, show r + r =
        2 * r by omega]
      by_cases hr : r < len (a 0) / 2
      · rw [ite_eq_left hr, ite_eq_left hr]
        cases (a 0).testBit (2 * r) <;> simp
      · simp [hr]

/-! ### Explicit `B₁`, `B₂`, `B_f`, Unique Existence of `B₁`, `prop:phif`, and `cor:esb` -/

/-- Explicit sharply bounded formula `B₁(x, w)` (`ArXiv_ICALP.tex:3215`, free vars `0 = x, 1 = w`)
characterizing `w = encodeBitHist x`. -/
@[expose] def B1Formula : L_TAC0.Formula ℕ :=
  let s : L_TAC0.Term ℕ := padT (varT 0) (varT 0)
  let K : L_TAC0.Formula ℕ :=
    eqF (mod2T (varT 2)) oneT ⊔
      (eqF (mod2T (varT 2)) zeroT ⊓ eqF (bitT (div2T (varT 2)) (varT 0)) oneT)
  ltF (varT 1) (padT oneT s) ⊓
    bdAllLt 2 (lenT s) ((eqF (bitT (varT 2) (varT 1)) oneT).iff K)

/-- `B1Formula` is sharply bounded (`IsSbf false`) and hence `esb` in `TAC⁰` and `TAC⁰[n]`. -/
theorem B1Formula_isSbf : IsSbf false B1Formula := by
  have hK : IsSbf false (eqF (mod2T (varT 2)) oneT ⊔
      (eqF (mod2T (varT 2)) zeroT ⊓ eqF (bitT (div2T (varT 2)) (varT 0)) oneT)) :=
    .imp (.imp (.equal _ _) .falsum)
      (.imp (.imp (.equal _ _) (.imp (.equal _ _) .falsum)) .falsum)
  have hiff : IsSbf false ((eqF (bitT (varT 2) (varT 1)) oneT).iff
      (eqF (mod2T (varT 2)) oneT ⊔
        (eqF (mod2T (varT 2)) zeroT ⊓ eqF (bitT (div2T (varT 2)) (varT 0)) oneT))) :=
    .imp (.imp (.imp (.equal _ _) hK) (.imp (.imp hK (.equal _ _)) .falsum)) .falsum
  have hall : IsSbf false (bdAllLt 2 (lenT (padT (varT 0) (varT 0)))
      ((eqF (bitT (varT 2) (varT 1)) oneT).iff
        (eqF (mod2T (varT 2)) oneT ⊔
          (eqF (mod2T (varT 2)) zeroT ⊓ eqF (bitT (div2T (varT 2)) (varT 0)) oneT)))) :=
    .sbdAll (by simp [Term.varFinset]) (.imp (.imp (.equal _ _) .falsum) hiff)
  exact .imp (.imp (.imp (.imp (.le _ _) (.imp (.imp (.equal _ _) .falsum) .falsum)) .falsum)
    (.imp hall .falsum)) .falsum

/-- In `ℕ`, `B1Formula` holds for `(x, w)` iff `w = encodeBitHist x`. -/
theorem B1Formula_realize_nat (ρ : ℕ → ℕ) :
    (let _ := tac0NatStruct; B1Formula.Realize ρ) ↔ ρ 1 = encodeBitHist (ρ 0) := by
  change (let _ := tacNatStruct false 0; B1Formula.Realize ρ) ↔ _
  let _ := tacNatStruct false 0
  have hlen_pad : len (pad (ρ 0) (ρ 0)) = 2 * len (ρ 0) := by
    by_cases hx : ρ 0 = 0
    · simp [hx, pad_eq_mul, len_zero]
    · simp only [pad_eq_mul]
      have h1 : 2 ^ (2 * len (ρ 0) - 1) ≤ 2 ^ len (ρ 0) * ρ 0 := by
        have hpos : 1 ≤ len (ρ 0) := len_pos_of_ne_zero hx
        have hge : 2 ^ (len (ρ 0) - 1) ≤ ρ 0 := two_pow_len_sub_one_le (Nat.pos_of_ne_zero hx)
        calc 2 ^ (2 * len (ρ 0) - 1) = 2 ^ len (ρ 0) * 2 ^ (len (ρ 0) - 1) := by
              rw [← pow_add]; congr 1; omega
          _ ≤ 2 ^ len (ρ 0) * ρ 0 := Nat.mul_le_mul_left _ hge
      have h2 : 2 ^ len (ρ 0) * ρ 0 < 2 ^ (2 * len (ρ 0)) := by
        rw [show 2 * len (ρ 0) = len (ρ 0) + len (ρ 0) by omega, pow_add]
        exact Nat.mul_lt_mul_of_pos_left (lt_two_pow_len _) (Nat.two_pow_pos _)
      have hle := len_le_iff_lt_two_pow.mpr h2
      have hge := lt_len_iff_two_pow_le.mpr h1
      have hpos := len_pos_of_ne_zero hx
      omega
  have hpad1 : pad 1 (pad (ρ 0) (ρ 0)) = 2 ^ (2 * len (ρ 0)) := by
    rw [pad_eq_mul, mul_one, hlen_pad]
  simp only [B1Formula, ltF_eq_inf, neF_eq_not, eqF_eq_equal, Formula.realize_inf,
    Formula.realize_not,
    Formula.realize_equal, realize_leF_nat, realize_padT_nat, realize_oneT_nat,
    Term.realize_var, hpad1]
  rw [realize_bdAllLt (by simp [Term.varFinset])]
  simp only [realize_lenT_nat, realize_padT_nat, Term.realize_var, hlen_pad]
  have hbit_iff : ∀ r < 2 * len (ρ 0),
      (((eqF (bitT (varT 2) (varT 1)) oneT).iff
        (eqF (mod2T (varT 2)) oneT ⊔
          (eqF (mod2T (varT 2)) zeroT ⊓ eqF (bitT (div2T (varT 2)) (varT 0)) oneT))).Realize
        (Function.update ρ 2 r)) ↔
      (ρ 1).testBit r = (encodeBitHist (ρ 0)).testBit r := fun r hr => by
    simp only [Formula.realize_iff, Formula.realize_sup, Formula.realize_inf, eqF_eq_equal,
      Formula.realize_equal]
    let ρ' := Function.update ρ 2 r
    change (Term.realize ρ' (bitT (b := false) (varT 2) (varT 1)) =
        Term.realize ρ' (oneT (b := false)) ↔
      Term.realize ρ' (mod2T (b := false) (varT 2)) = Term.realize ρ' (oneT (b := false)) ∨
      Term.realize ρ' (mod2T (b := false) (varT 2)) = Term.realize ρ' (zeroT (b := false)) ∧
      Term.realize ρ' (bitT (b := false) (div2T (varT 2)) (varT 0)) =
        Term.realize ρ' (oneT (b := false))) ↔ _
    rw [realize_bitT_nat (b := false) (nMod := 0) _ _ ρ',
      realize_bitT_nat (b := false) (nMod := 0) _ _ ρ',
      realize_mod2T_nat (b := false) (nMod := 0) _ ρ',
      realize_div2T_nat _ ρ', realize_oneT_nat ρ', realize_zeroT_nat ρ']
    simp only [ρ', Term.realize_var, Function.update_self,
      Function.update_of_ne (show (1 : ℕ) ≠ 2 by omega),
      Function.update_of_ne (show (0 : ℕ) ≠ 2 by omega),
      bit_eq_one_iff, testBit_encodeBitHist, ite_eq_left hr]
    by_cases hm : r % 2 = 1
    · simp [hm]
    · have hm0 : r % 2 = 0 := by omega
      simp [hm0]
  have hrel_le : ∀ a b : ℕ,
      @Structure.RelMap (tacLang false) ℕ (tacNatStruct false 0) 2 TacRel.le ![a, b] ↔ a ≤ b :=
    fun _ _ => Iff.rfl
  simp only [hrel_le]
  constructor
  · rintro ⟨⟨hle, hne⟩, hall⟩
    apply Nat.eq_of_testBit_eq; intro r
    by_cases hr : r < 2 * len (ρ 0)
    · exact (hbit_iff r hr).mp (hall r ⟨hr.le, hr.ne⟩)
    · have h1 : (ρ 1).testBit r = false :=
        Nat.testBit_lt_two_pow
          ((lt_of_le_of_ne hle hne).trans_le (Nat.pow_le_pow_right (by omega) (not_lt.mp hr)))
      rw [h1, testBit_encodeBitHist, ite_eq_right hr]
  · intro heq
    rw [heq]
    refine ⟨⟨(encodeBitHist_lt (ρ 0)).le, (encodeBitHist_lt (ρ 0)).ne⟩, fun r hr => ?_⟩
    exact (hbit_iff r (lt_of_le_of_ne hr.1 hr.2)).mpr (by rw [heq])

/-- Proposition (`ArXiv_ICALP.tex:3277`): `TAC⁰ ⊢ ∀ x, ∃! w ≤ pad(1, pad(x, x)), B₁(x, w)`. -/
theorem prop_existsUnique_B1 :
    Derives tac0Spec []
      [allVar 0 (bdExUnique 1 (padT oneT (padT (varT 0) (varT 0))) B1Formula)] := by
  let s : (tacLang tac0Spec.hasCmod).Term ℕ := padT (varT 0) (varT 0)
  let K : (tacLang tac0Spec.hasCmod).Formula ℕ :=
    eqF (mod2T (varT 2)) oneT ⊔
      (eqF (mod2T (varT 2)) zeroT ⊓ eqF (bitT (div2T (varT 2)) (varT 0)) oneT)
  let B1 : (tacLang tac0Spec.hasCmod).Formula ℕ :=
    ltF (varT 1) (padT oneT s) ⊓
      bdAllLt 2 (lenT s) ((eqF (bitT (varT 2) (varT 1)) oneT).iff K)
  change Derives tac0Spec [] [allVar 0 (bdExUnique 1 (padT oneT s) B1)]
  have hK_esb : IsEsb tac0Spec K :=
    (IsEsb.equal _ _).or ((IsEsb.equal _ _).and (IsEsb.equal _ _))
  have hK_fv : ∀ v ∈ K.freeVarFinset, v = 0 ∨ v = 2 := fun v hv => by
    simp only [K, fv_sup_sq, fv_inf_sq, Finset.mem_union] at hv
    rcases hv with h1 | (h2 | h3)
    · have h1' := fv_eqF_sq _ _ h1
      simp only [varFinset_mod2T_sq, varFinset_varT_sq, varFinset_oneT_sq, Finset.union_empty,
        Finset.mem_singleton] at h1'
      exact Or.inr h1'
    · have h2' := fv_eqF_sq _ _ h2
      simp only [varFinset_mod2T_sq, varFinset_varT_sq, varFinset_zeroT_sq, Finset.union_empty,
        Finset.mem_singleton] at h2'
      exact Or.inr h2'
    · have h3' := fv_eqF_sq _ _ h3
      simp only [varFinset_bitT_sq, varFinset_div2T_sq, varFinset_varT_sq, varFinset_oneT_sq,
        Finset.union_empty, Finset.mem_union, Finset.mem_singleton] at h3'
      exact h3'
  have hs_fv : ∀ v, v ∈ s.varFinset → v = 0 := fun v hv => by
    simp only [s, varFinset_padT_sq, varFinset_varT_sq, Finset.union_idempotent,
      Finset.mem_singleton] at hv
    exact hv
  have hpad1s_fv : ∀ v, v ∈ (padT oneT s).varFinset → v = 0 := fun v hv => by
    simp only [varFinset_padT_sq, varFinset_oneT_sq, Finset.empty_union] at hv
    exact hs_fv v hv
  have hB1_fv : ∀ v ∈ B1.freeVarFinset, v = 0 ∨ v = 1 := fun v hv => by
    simp only [B1, fv_inf_sq, Finset.mem_union] at hv
    rcases hv with (hle | hne) | hall
    · have h' := fv_leF_sq _ _ hle
      simp only [varFinset_varT_sq, Finset.mem_union, Finset.mem_singleton] at h'
      rcases h' with rfl | h0
      · exact Or.inr rfl
      · exact Or.inl (hpad1s_fv v h0)
    · have h' := fv_neF_sq _ _ hne
      simp only [varFinset_varT_sq, Finset.mem_union, Finset.mem_singleton] at h'
      rcases h' with rfl | h0
      · exact Or.inr rfl
      · exact Or.inl (hpad1s_fv v h0)
    · have hsub := Finset.mem_erase.mp (freeVarFinset_allVar_subset 2 _ hall)
      have hbody := hsub.2
      simp only [fv_imp_sq, fv_iff_sq, Finset.mem_union] at hbody
      rcases hbody with hle | (hne | (hb | hK))
      · have h' := fv_leF_sq _ _ hle
        simp only [varFinset_varT_sq, varFinset_lenT_sq, Finset.mem_union,
          Finset.mem_singleton] at h'
        rcases h' with rfl | h0
        · exact absurd rfl hsub.1
        · exact Or.inl (hs_fv v h0)
      · have h' := fv_neF_sq _ _ hne
        simp only [varFinset_varT_sq, varFinset_lenT_sq, Finset.mem_union,
          Finset.mem_singleton] at h'
        rcases h' with rfl | h0
        · exact absurd rfl hsub.1
        · exact Or.inl (hs_fv v h0)
      · have h' := fv_eqF_sq _ _ hb
        simp only [varFinset_bitT_sq, varFinset_varT_sq, varFinset_oneT_sq, Finset.union_empty,
          Finset.mem_union, Finset.mem_singleton] at h'
        rcases h' with rfl | rfl
        · exact Or.inr rfl
        · exact absurd rfl hsub.1
      · rcases hK_fv v hK with rfl | rfl
        · exact Or.inl rfl
        · exact absurd rfl hsub.1
  -- Existence via `(BC)` (`Derives.bitComp 1 2 s K`).
  have hEx : Derives tac0Spec [] [bdEx 1 (padT oneT s) B1] := by
    have hbc : Derives tac0Spec [] [bitCompAxiom 1 2 s K] :=
      .bitComp 1 2 s K (by omega) (fun h => by have := hs_fv 1 h; omega)
        (fun h => by have := hs_fv 2 h; omega)
        (fun h => by rcases hK_fv 1 h with h1 | h2 <;> omega) hK_esb
    let w := 3
    have hw_ex1 : w ∉ (bdEx 1 (padT oneT s) B1).freeVarFinset := fun hm => by
      have hsub := Finset.mem_erase.mp (freeVarFinset_exVar_subset 1 _ hm)
      have hsub2 := hsub.2
      rw [fv_inf_sq, Finset.mem_union] at hsub2
      rcases hsub2 with hle | hB
      · have h' := fv_leF_sq _ _ hle
        simp only [varFinset_varT_sq, Finset.mem_union, Finset.mem_singleton] at h'
        rcases h' with h1 | h0
        · omega
        · have := hpad1s_fv w h0; omega
      · rcases hB1_fv w hB with h0 | h1 <;> omega
    have hw_bc : w ∉ (bitCompAxiom 1 2 s K).freeVarFinset := fun hm => by
      have hsub := Finset.mem_erase.mp (freeVarFinset_exVar_subset 1 _ hm)
      rw [fv_inf_sq, fv_inf_sq, Finset.mem_union, Finset.mem_union] at hsub
      rcases hsub.2 with hle | (hne | hall)
      · have h' := fv_leF_sq _ _ hle
        simp only [varFinset_varT_sq, Finset.mem_union, Finset.mem_singleton] at h'
        rcases h' with h1 | h0
        · omega
        · have := hpad1s_fv w h0; omega
      · have h' := fv_neF_sq _ _ hne
        simp only [varFinset_varT_sq, Finset.mem_union, Finset.mem_singleton] at h'
        rcases h' with h1 | h0
        · omega
        · have := hpad1s_fv w h0; omega
      · have hB : w ∈ B1.freeVarFinset := by
          simp only [B1, fv_inf_sq, Finset.mem_union]; exact Or.inr hall
        rcases hB1_fv w hB with h0 | h1 <;> omega
    refine .cut _ (Derives.permR (List.Perm.swap _ _ _) (Derives.weakR _ hbc))
      (Derives.exL 1 w _ (fun _ h => nomatch h)
        (fun φ hφ => by rw [List.mem_singleton.mp hφ]; exact hw_ex1) hw_bc ?_)
    have h1 : subst1 1 (varT w) (leF (varT 1) (padT oneT s) ⊓
        (neF (varT 1) (padT oneT s) ⊓
          bdAllLt 2 (lenT s) ((eqF (bitT (varT 2) (varT 1)) oneT).iff K))) =
        leF (varT w) (padT oneT s) ⊓ (neF (varT w) (padT oneT s) ⊓
          subst1 1 (varT w) (bdAllLt 2 (lenT s) ((eqF (bitT (varT 2) (varT 1)) oneT).iff K))) := by
      change (leF (varT 1) (padT oneT s)).subst _ ⊓
        (((eqF (varT 1) (padT oneT s)).subst _).not ⊓ _) = _
      rw [subst_leF, subst_eqF]
      simp only [s, subst_padT_sq, subst_oneT_sq, subst_varT_sq,
        show (0 : ℕ) ≠ 1 by omega, ↓reduceIte]
      rfl
    have h2 : subst1 1 (varT w) (leF (varT 1) (padT oneT s) ⊓ B1) =
        leF (varT w) (padT oneT s) ⊓
          ((leF (varT w) (padT oneT s) ⊓ neF (varT w) (padT oneT s)) ⊓
            subst1 1 (varT w) (bdAllLt 2 (lenT s) ((eqF (bitT (varT 2) (varT 1)) oneT).iff K)))
              := by
      change (leF (varT 1) (padT oneT s)).subst _ ⊓
        (((leF (varT 1) (padT oneT s)).subst _ ⊓
          ((eqF (varT 1) (padT oneT s)).subst _).not) ⊓ _) = _
      rw [subst_leF, subst_eqF]
      simp only [s, subst_padT_sq, subst_oneT_sq, subst_varT_sq,
        show (0 : ℕ) ≠ 1 by omega, ↓reduceIte]
      rfl
    rw [h1]
    refine Derives.andL (Derives.permL (List.Perm.swap _ _ _) (Derives.andL
      (Derives.exR 1 (varT w) _ (by
        rw [h2]
        exact Derives.andR (Derives.of_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            List.mem_cons_self)) List.mem_cons_self)
          (Derives.andR
            (Derives.andR
              (Derives.of_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                List.mem_cons_self)) List.mem_cons_self)
              (Derives.of_mem List.mem_cons_self List.mem_cons_self))
            (Derives.of_mem (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self))))))
  -- Uniqueness via `derives_bitExt_below_pad`.
  let z2 := freshVar 1 (padT oneT s) B1
  have hz2_gt : 1 < z2 := freshVar_gt_var 1 (padT oneT s) B1
  have hUniq : Derives tac0Spec [] [allVar 1 (allVar z2
      (((leF (varT 1) (padT oneT s) ⊓ B1) ⊓
        (leF (varT z2) (padT oneT s) ⊓ subst1 1 (varT z2) B1)).imp
          (eqF (varT 1) (varT z2))))] := by
    let j := z2 + 3
    let xVar := z2 + 4
    have hbe0 := derives_bitExt_below_pad (T := tac0Spec) (z₁ := 1) (z₂ := z2) (x := xVar)
      (iVar := j) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have hbeS := Derives.subst (fun v => if v = xVar then s else varT v) hbe0
    have hbe_eq : ([ltF (varT 1) (padT oneT (varT xVar)), ltF (varT z2) (padT oneT (varT xVar)),
        bdAllLt j (lenT (varT xVar)) ((eqF (bitT (varT j) (varT 1)) oneT).iff
          (eqF (bitT (varT j) (varT z2)) oneT))].map
          (·.subst fun v => if v = xVar then s else varT v)) =
        [ltF (varT 1) (padT oneT s), ltF (varT z2) (padT oneT s),
          bdAllLt j (lenT s) ((eqF (bitT (varT j) (varT 1)) oneT).iff
            (eqF (bitT (varT j) (varT z2)) oneT))] := by
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
      refine ⟨?_, ?_, ?_⟩
      · change (leF (varT 1) (padT oneT (varT xVar))).subst _ ⊓
          ((eqF (varT 1) (padT oneT (varT xVar))).subst _).not = _
        rw [subst_leF, subst_eqF]
        simp only [subst_padT_sq, subst_oneT_sq, subst_varT_sq,
          show (1 : ℕ) ≠ xVar by omega, ↓reduceIte]
      · change (leF (varT z2) (padT oneT (varT xVar))).subst _ ⊓
          ((eqF (varT z2) (padT oneT (varT xVar))).subst _).not = _
        rw [subst_leF, subst_eqF]
        simp only [subst_padT_sq, subst_oneT_sq, subst_varT_sq,
          show z2 ≠ xVar by omega, ↓reduceIte]
      · rw [bdAllLt_eq_bdAll, bdAll_eq_allVar, allVar_subst j j _ _ (fun y hy => by
          rw [Finset.mem_erase] at hy
          by_cases hyx : y = xVar
          · subst hyx; intro hm; have := hs_fv j hm; omega
          · simpa [hyx, Term.varFinset] using hy.1.symm)]
        congr 1
        change ((leF (varT j) (lenT (varT xVar))).subst _).imp
          ((((eqF (varT j) (lenT (varT xVar))).subst _).not).imp
            (((eqF (bitT (varT j) (varT 1)) oneT).subst _).iff
              ((eqF (bitT (varT j) (varT z2)) oneT).subst _))) = _
        rw [subst_leF, subst_eqF, subst_eqF, subst_eqF]
        simp only [subst_lenT_sq, subst_bitT_sq, subst_oneT_sq, subst_varT_sq,
          Function.update_self, Function.update_of_ne (show xVar ≠ j by omega),
          Function.update_of_ne (show (1 : ℕ) ≠ j by omega),
          Function.update_of_ne (show z2 ≠ j by omega),
          show (1 : ℕ) ≠ xVar by omega, show z2 ≠ xVar by omega, ↓reduceIte]
    have hrhs_be : (eqF (varT 1) (varT z2) : (tacLang tac0Spec.hasCmod).Formula ℕ).subst
        (fun v => if v = xVar then s else varT v) = eqF (varT 1) (varT z2) := by
      rw [subst_eqF]
      simp only [subst_varT_sq, show (1 : ℕ) ≠ xVar by omega, show z2 ≠ xVar by omega, ↓reduceIte]
    simp only [hbe_eq, List.map_cons, List.map_nil, hrhs_be] at hbeS
    have hsubB1 : subst1 1 (varT z2) B1 =
        ltF (varT z2) (padT oneT s) ⊓
          bdAllLt j (lenT s) ((eqF (bitT (varT j) (varT z2)) oneT).iff (subst1 2 (varT j) K)) := by
      change ((leF (varT 1) (padT oneT s)).subst _ ⊓
        ((eqF (varT 1) (padT oneT s)).subst _).not) ⊓
        (bdAllLt 2 (lenT s) ((eqF (bitT (varT 2) (varT 1)) oneT).iff K)).subst _ = _
      rw [subst_leF, subst_eqF, bdAllLt_eq_bdAll, bdAll_eq_allVar,
        allVar_subst 2 j _ _ (fun y hy => by
        rw [Finset.mem_erase] at hy
        by_cases hy1 : y = 1
        · subst hy1; simp only [ite_true, varFinset_varT_sq, Finset.mem_singleton]; omega
        · simp only [ite_eq_right hy1, varFinset_varT_sq, Finset.mem_singleton]
          have hbody := hy.2
          simp only [fv_imp_sq, fv_iff_sq, Finset.mem_union] at hbody
          rcases hbody with hle | (hne | (hb | hK))
          · have h' := fv_leF_sq _ _ hle
            simp only [varFinset_varT_sq, varFinset_lenT_sq, Finset.mem_union,
              Finset.mem_singleton] at h'
            rcases h' with rfl | h0
            · exact absurd rfl hy.1
            · have := hs_fv y h0; omega
          · have h' := fv_neF_sq _ _ hne
            simp only [varFinset_varT_sq, varFinset_lenT_sq, Finset.mem_union,
              Finset.mem_singleton] at h'
            rcases h' with rfl | h0
            · exact absurd rfl hy.1
            · have := hs_fv y h0; omega
          · have h' := fv_eqF_sq _ _ hb
            simp only [varFinset_bitT_sq, varFinset_varT_sq, varFinset_oneT_sq, Finset.union_empty,
              Finset.mem_union, Finset.mem_singleton] at h'
            rcases h' with rfl | rfl
            · exact absurd rfl hy1
            · exact absurd rfl hy.1
          · rcases hK_fv y hK with rfl | rfl
            · omega
            · exact absurd rfl hy.1)]
      have hK_j : K.subst (Function.update (fun y => if y = 1 then varT z2 else varT y)
          2 (varT j)) = subst1 2 (varT j) K :=
        formula_subst_congr fun y hy => by
          rcases hK_fv y hy with rfl | rfl <;> simp [Function.update]
      change (leF _ _ ⊓ neF _ _) ⊓ allVar j (((leF (varT 2) (lenT s)).subst _).imp
        ((((eqF (varT 2) (lenT s)).subst _).not).imp
          (((eqF (bitT (varT 2) (varT 1)) oneT).subst _).iff (K.subst _)))) = _
      rw [subst_leF, subst_eqF, subst_eqF, hK_j]
      simp only [s, subst_padT_sq, subst_oneT_sq, subst_lenT_sq, subst_bitT_sq, subst_varT_sq,
        Function.update_self, Function.update_of_ne (show (0 : ℕ) ≠ 2 by omega),
        Function.update_of_ne (show (1 : ℕ) ≠ 2 by omega),
        show (0 : ℕ) ≠ 1 by omega, ↓reduceIte]
      rfl
    have hbody : Derives tac0Spec []
        [(((leF (varT 1) (padT oneT s) ⊓ B1) ⊓
          (leF (varT z2) (padT oneT s) ⊓ subst1 1 (varT z2) B1)).imp
            (eqF (varT 1) (varT z2)))] := by
      let all2 := bdAllLt 2 (lenT s) ((eqF (bitT (varT 2) (varT 1)) oneT).iff K)
      let allj := bdAllLt j (lenT s)
        ((eqF (bitT (varT j) (varT z2)) oneT).iff (subst1 2 (varT j) K))
      let Γ0 : List ((tacLang tac0Spec.hasCmod).Formula ℕ) :=
        [ltF (varT z2) (padT oneT s), allj, leF (varT z2) (padT oneT s),
         ltF (varT 1) (padT oneT s), all2, leF (varT 1) (padT oneT s)]
      have hcomb : Derives tac0Spec Γ0 [bdAllLt j (lenT s)
          ((eqF (bitT (varT j) (varT 1)) oneT).iff (eqF (bitT (varT j) (varT z2)) oneT))] := by
        refine .allR j j _ (fun φ hφ hm => by
          simp only [Γ0, List.mem_cons, List.not_mem_nil, or_false] at hφ
          rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl
          · have h' := fv_ltF_sq _ _ hm
            simp only [varFinset_varT_sq, Finset.mem_union, Finset.mem_singleton] at h'
            rcases h' with h1 | h0
            · omega
            · have := hpad1s_fv j h0; omega
          · exact not_mem_freeVarFinset_allVar j _ hm
          · have h' := fv_leF_sq _ _ hm
            simp only [varFinset_varT_sq, Finset.mem_union, Finset.mem_singleton] at h'
            rcases h' with h1 | h0
            · omega
            · have := hpad1s_fv j h0; omega
          · have h' := fv_ltF_sq _ _ hm
            simp only [varFinset_varT_sq, Finset.mem_union, Finset.mem_singleton] at h'
            rcases h' with h1 | h0
            · omega
            · have := hpad1s_fv j h0; omega
          · have hB : j ∈ B1.freeVarFinset := by
              simp only [B1, fv_inf_sq, Finset.mem_union]; exact Or.inr hm
            rcases hB1_fv j hB with h0 | h1 <;> omega
          · have h' := fv_leF_sq _ _ hm
            simp only [varFinset_varT_sq, Finset.mem_union, Finset.mem_singleton] at h'
            rcases h' with h1 | h0
            · omega
            · have := hpad1s_fv j h0; omega)
          (fun _ h => nomatch h) (not_mem_freeVarFinset_allVar _ _) ?_
        rw [subst1_self_sq]
        refine .impR _ _ (.impR _ _ ?_)
        have hinst1 : Derives tac0Spec
            (neF (varT j) (lenT s) :: leF (varT j) (lenT s) :: Γ0)
            [(eqF (bitT (varT j) (varT 1)) oneT).iff (subst1 2 (varT j) K)] := by
          have hall := Derives.of_mem (T := tac0Spec)
            (Γ := neF (varT j) (lenT s) :: leF (varT j) (lenT s) :: Γ0)
            (Δ := [all2])
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                List.mem_cons_self))))))
            List.mem_cons_self
          have hsub2 : subst1 2 (varT j) ((leF (varT 2) (lenT s)).imp ((neF (varT 2) (lenT s)).imp
              ((eqF (bitT (varT 2) (varT 1)) oneT).iff K))) =
              (leF (varT j) (lenT s)).imp ((neF (varT j) (lenT s)).imp
                ((eqF (bitT (varT j) (varT 1)) oneT).iff (subst1 2 (varT j) K))) := by
            change ((leF (varT 2) (lenT s)).subst _).imp
              ((((eqF (varT 2) (lenT s)).subst _).not).imp
                (((eqF (bitT (varT 2) (varT 1)) oneT).subst _).iff _)) = _
            rw [subst_leF, subst_eqF, subst_eqF]
            simp only [s, subst_lenT_sq, subst_padT_sq, subst_bitT_sq, subst_oneT_sq, subst_varT_sq,
              show (0 : ℕ) ≠ 2 by omega, show (1 : ℕ) ≠ 2 by omega, ↓reduceIte]
            rfl
          have hi : Derives tac0Spec (neF (varT j) (lenT s) :: leF (varT j) (lenT s) :: Γ0)
              [(leF (varT j) (lenT s)).imp ((neF (varT j) (lenT s)).imp
                ((eqF (bitT (varT j) (varT 1)) oneT).iff (subst1 2 (varT j) K)))] :=
            .cut _ (Derives.permR (List.Perm.swap _ _ _) (Derives.weakR _ hall))
              (.allL 2 (varT j) _ (by
                rw [hsub2]; exact Derives.of_mem List.mem_cons_self List.mem_cons_self))
          exact Derives.mp
            (Derives.mp hi (Derives.of_mem (List.mem_cons_of_mem _ List.mem_cons_self)
              List.mem_cons_self))
            (Derives.of_mem List.mem_cons_self List.mem_cons_self)
        have hinst2 : Derives tac0Spec
            (neF (varT j) (lenT s) :: leF (varT j) (lenT s) :: Γ0)
            [(eqF (bitT (varT j) (varT z2)) oneT).iff (subst1 2 (varT j) K)] := by
          have hall := Derives.of_mem (T := tac0Spec)
            (Γ := neF (varT j) (lenT s) :: leF (varT j) (lenT s) :: Γ0)
            (Δ := [allj])
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              List.mem_cons_self)))
            List.mem_cons_self
          have hi : Derives tac0Spec (neF (varT j) (lenT s) :: leF (varT j) (lenT s) :: Γ0)
              [(leF (varT j) (lenT s)).imp ((neF (varT j) (lenT s)).imp
                ((eqF (bitT (varT j) (varT z2)) oneT).iff (subst1 2 (varT j) K)))] :=
            .cut _ (Derives.permR (List.Perm.swap _ _ _) (Derives.weakR _ hall))
              (.allL j (varT j) _ (by
                rw [subst1_self_sq]; exact Derives.of_mem List.mem_cons_self List.mem_cons_self))
          exact Derives.mp
            (Derives.mp hi (Derives.of_mem (List.mem_cons_of_mem _ List.mem_cons_self)
              List.mem_cons_self))
            (Derives.of_mem List.mem_cons_self List.mem_cons_self)
        refine Derives.iffR ?_ ?_
        · exact .cut _
            (Derives.permR (List.Perm.swap _ _ _) (Derives.weakR _ (Derives.weakL _ hinst2)))
            (Derives.iffL2
              (Derives.permR (List.Perm.swap _ _ _) (Derives.weakR _
                (.cut _
                  (Derives.permR (List.Perm.swap _ _ _)
                    (Derives.weakR _ (Derives.weakL _ hinst1)))
                  (Derives.iffL1 (Derives.of_mem List.mem_cons_self List.mem_cons_self)
                    (Derives.of_mem List.mem_cons_self List.mem_cons_self)))))
              (Derives.of_mem List.mem_cons_self List.mem_cons_self))
        · exact .cut _
            (Derives.permR (List.Perm.swap _ _ _) (Derives.weakR _ (Derives.weakL _ hinst1)))
            (Derives.iffL2
              (Derives.permR (List.Perm.swap _ _ _) (Derives.weakR _
                (.cut _
                  (Derives.permR (List.Perm.swap _ _ _)
                    (Derives.weakR _ (Derives.weakL _ hinst2)))
                  (Derives.iffL1 (Derives.of_mem List.mem_cons_self List.mem_cons_self)
                    (Derives.of_mem List.mem_cons_self List.mem_cons_self)))))
              (Derives.of_mem List.mem_cons_self List.mem_cons_self))
      have hΓ0_eq : Derives tac0Spec Γ0 [eqF (varT 1) (varT z2)] :=
        .cut _ (Derives.permR (List.Perm.swap _ _ _) (Derives.weakR _ hcomb))
          (hbeS.weakL_subset (fun φ hφ => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
            rcases hφ with rfl | rfl | rfl
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ List.mem_cons_self)))
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · exact List.mem_cons_self))
      rw [hsubB1]
      refine .impR _ _ (Derives.andL (Derives.andL (Derives.permL (List.Perm.swap _ _ _)
        (Derives.andL ?_))))
      have hmove : ([ltF (varT 1) (padT oneT s), all2, leF (varT 1) (padT oneT s),
          leF (varT z2) (padT oneT s) ⊓ (ltF (varT z2) (padT oneT s) ⊓ allj)]).Perm
          [leF (varT z2) (padT oneT s) ⊓ (ltF (varT z2) (padT oneT s) ⊓ allj),
            ltF (varT 1) (padT oneT s), all2, leF (varT 1) (padT oneT s)] :=
        (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _))).trans
          ((List.Perm.cons _ (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _))
      exact .permL hmove.symm (Derives.andL (.permL (List.Perm.swap _ _ _) (Derives.andL hΓ0_eq)))
    exact .allR 1 1 _ (fun _ h => nomatch h) (fun _ h => nomatch h)
      (not_mem_freeVarFinset_allVar _ _) (by
        rw [subst1_self_sq]
        exact .allR z2 z2 _ (fun _ h => nomatch h) (fun _ h => nomatch h)
          (not_mem_freeVarFinset_allVar _ _) (by rw [subst1_self_sq]; exact hbody))
  have hbu : Derives tac0Spec [] [bdExUnique 1 (padT oneT s) B1] :=
    Derives.andR hEx hUniq
  exact .allR 0 0 _ (fun _ h => nomatch h) (fun _ h => nomatch h)
    (not_mem_freeVarFinset_allVar _ _) (by rw [subst1_self_sq]; exact hbu)

/-- Iterative binary-prefix computation of `f` and its history sequence `u`
(`ArXiv_ICALP.tex:3176-3272`) from modulus `n > 1`, initial value `b < n`, and `{0, 1}`-valued
`k : ℕ → ℕ`: `histModSeq n b k x` stores the `len x` previous states in `d = len n`-bit blocks. -/
@[expose] def stepModN (n : ℕ) (v c : ℕ) : ℕ := (v + c) % n

/-- Binary-prefix modulo-`n` recursion `f_pind(0) = b`, `f_pind(x) = (f_pind(⌊x/2⌋) + k(x)) % n`
for `x > 0` (`ArXiv_ICALP.tex:3220, 3251, 3271`). -/
@[expose] def pindModFun (n b : ℕ) (k : ℕ → ℕ) : ℕ → ℕ
  | 0 => b
  | x + 1 => stepModN n (pindModFun n b k ((x + 1) / 2)) (k (x + 1))

/-- Computation history `histModSeq n b k x`: packs `pindModFun n b k (⌊x/2^(len x - i)⌋)` for
`i = 0, ..., len x - 1` into `len x` blocks of width `d = len n` (least-significant block =
`pindModFun n b k (⌊x/2⌋)`). -/
@[expose] def histModSeq (n b : ℕ) (k : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | x + 1 => pad (histModSeq n b k ((x + 1) / 2)) n + pindModFun n b k ((x + 1) / 2)

/-- Fixed constant multiplication term `d * u` in `L_TAC0` (`u + ... + u`, `d` times). -/
@[expose] def natMulTerm : ℕ → L_TAC0.Term ℕ → L_TAC0.Term ℕ
  | 0, _ => zeroT
  | 1, u => u
  | d + 2, u => addT (natMulTerm (d + 1) u) u

/-- Realization of `natMulTerm d u` in `ℕ`. -/
theorem natMulTerm_realize (d : ℕ) (u : L_TAC0.Term ℕ) (ρ : ℕ → ℕ) :
    (let _ := tac0NatStruct; (natMulTerm d u).realize ρ) =
      d * (let _ := tac0NatStruct; u.realize ρ) := by
  change (let _ := tacNatStruct false 0; (natMulTerm d u).realize ρ) =
    d * (let _ := tacNatStruct false 0; u.realize ρ)
  induction d with
  | zero =>
    simp only [natMulTerm, zero_mul]
    exact realize_zeroT_nat ρ
  | succ d ih =>
    cases d with
    | zero => simp [natMulTerm]
    | succ d =>
      simp only [natMulTerm, realize_addT_nat, ih]
      ring

/-- Variables in `natMulTerm d u` are contained in `u.varFinset`. -/
theorem natMulTerm_varFinset (d : ℕ) (u : L_TAC0.Term ℕ) :
    (natMulTerm d u).varFinset ⊆ u.varFinset := by
  induction d with
  | zero => simp [natMulTerm, zeroT_eq_func, Term.varFinset]
  | succ d ih =>
    cases d with
    | zero => exact Finset.Subset.refl _
    | succ d =>
      intro v hv
      simp only [natMulTerm, addT_eq_func, Term.varFinset, Finset.mem_biUnion, Finset.mem_univ,
        true_and] at hv
      obtain ⟨j, hj⟩ := hv; fin_cases j
      · exact ih hj
      · exact hj

/-- Quantifier-free formula asserting that the `j`-th `d`-bit block of `u` equals constant `c < n`
(where `d = len n`). -/
@[expose] def slotIs (n : ℕ) (u j : L_TAC0.Term ℕ) (c : Fin n) : L_TAC0.Formula ℕ :=
  let d := len n
  finAnd d (fun r : Fin d =>
    eqF (bitT (addT (natMulTerm d j) (numeral r.val)) u)
      (if c.val.testBit r.val then oneT else zeroT))

/-- `slotIs` is sharply bounded (`IsSbf false`). -/
theorem slotIs_isSbf (n : ℕ) (u j : L_TAC0.Term ℕ) (c : Fin n) :
    IsSbf false (slotIs n u j c) := by
  have hfin : ∀ (m : ℕ) (f : Fin m → L_TAC0.Formula ℕ),
      (∀ r, IsSbf false (f r)) → IsSbf false (finAnd m f) := by
    intro m f hf
    induction m with
    | zero => exact .imp .falsum .falsum
    | succ m ih =>
      exact .imp (.imp (ih _ (fun r => hf r.castSucc)) (.imp (hf (Fin.last m)) .falsum)) .falsum
  exact hfin (len n) _ fun _ => .equal _ _

/-- In `ℕ`, `slotIs n u j c` holds iff `(u / 2 ^ (j * len n)) % 2 ^ (len n) = c.val`. -/
theorem slotIs_realize_nat {n : ℕ} (u j : L_TAC0.Term ℕ) (c : Fin n) (ρ : ℕ → ℕ) :
    (let _ := tac0NatStruct; (slotIs n u j c).Realize ρ) ↔
      let _ := tac0NatStruct
      (u.realize ρ / 2 ^ (j.realize ρ * len n)) % 2 ^ len n = c.val := by
  change (let _ := tacNatStruct false 0; (slotIs n u j c).Realize ρ) ↔
    (let _ := tacNatStruct false 0;
      (u.realize ρ / 2 ^ (j.realize ρ * len n)) % 2 ^ len n = c.val)
  let _ := tacNatStruct false 0
  have hfin : ∀ (m : ℕ) (f : Fin m → L_TAC0.Formula ℕ),
      (finAnd m f).Realize ρ ↔ ∀ r : Fin m, (f r).Realize ρ := by
    intro m f
    induction m with
    | zero => simp [finAnd, Formula.Realize]
    | succ m ih =>
      simp only [finAnd, Formula.realize_inf, ih]
      exact ⟨fun ⟨h1, h2⟩ r => Fin.lastCases h2 h1 r,
        fun h => ⟨fun r => h r.castSucc, h (Fin.last m)⟩⟩
  rw [slotIs, hfin]
  have hc_lt : c.val < 2 ^ len n := c.isLt.trans (lt_two_pow_len n)
  have hmul_nat : ∀ (d : ℕ) (t : L_TAC0.Term ℕ),
      (natMulTerm d t).realize ρ = d * t.realize ρ := fun d t => natMulTerm_realize d t ρ
  constructor
  · intro hall
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_mod_two_pow]
    by_cases hr : r < len n
    · simp only [hr, decide_true, Bool.true_and, Nat.testBit_div_two_pow]
      have h1 := hall ⟨r, hr⟩
      simp only [eqF_eq_equal, Formula.realize_equal, realize_bitT_nat, realize_addT_nat,
        hmul_nat, numeral_realize_nat] at h1
      rw [mul_comm (j.realize ρ) (len n), add_comm r]
      cases htc : c.val.testBit r
      · simp only [htc, Bool.false_eq_true, ↓reduceIte, realize_zeroT_nat, bit] at h1
        cases htu : (u.realize ρ).testBit (len n * j.realize ρ + r) <;> simp_all
      · simp only [htc, ↓reduceIte, realize_oneT_nat, bit_eq_one_iff] at h1; exact h1
    · simp only [hr, decide_false, Bool.false_and]
      exact (Nat.testBit_lt_two_pow
        (hc_lt.trans_le (Nat.pow_le_pow_right (by omega) (not_lt.mp hr)))).symm
  · intro heq r
    have htb : (u.realize ρ).testBit (len n * j.realize ρ + r.val) = c.val.testBit r.val := by
      rw [← heq, Nat.testBit_mod_two_pow]
      simp only [r.isLt, decide_true, Bool.true_and, Nat.testBit_div_two_pow, mul_comm, add_comm]
    simp only [eqF_eq_equal, Formula.realize_equal, realize_bitT_nat, realize_addT_nat,
      hmul_nat, numeral_realize_nat, bit, htb]
    cases c.val.testBit r.val
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_false]
      exact (realize_zeroT_nat (b := false) (n := 0) ρ).symm
    · simp only [↓reduceIte, Bool.toNat_true]
      exact (realize_oneT_nat (b := false) (n := 0) ρ).symm

/-! ### Semantic Characterization Equations -/

theorem stepModN_eq_mod (n v c : ℕ) : stepModN n v c = (v + c) % n := rfl

@[simp] theorem pindModFun_zero (n b : ℕ) (k : ℕ → ℕ) : pindModFun n b k 0 = b := by
  rw [pindModFun]

@[simp] theorem pindModFun_succ (n b : ℕ) (k : ℕ → ℕ) (x : ℕ) :
    pindModFun n b k (x + 1) = stepModN n (pindModFun n b k ((x + 1) / 2)) (k (x + 1)) := by
  rw [pindModFun]

@[simp] theorem histModSeq_zero (n b : ℕ) (k : ℕ → ℕ) : histModSeq n b k 0 = 0 := by
  rw [histModSeq]

@[simp] theorem histModSeq_succ (n b : ℕ) (k : ℕ → ℕ) (x : ℕ) :
    histModSeq n b k (x + 1) =
      pad (histModSeq n b k ((x + 1) / 2)) n + pindModFun n b k ((x + 1) / 2) := by
  rw [histModSeq]

theorem slotIs_eq_finAnd (n : ℕ) (u j : L_TAC0.Term ℕ) (c : Fin n) :
    slotIs n u j c =
      finAnd (len n) (fun r : Fin (len n) =>
        eqF (bitT (addT (natMulTerm (len n) j) (numeral r.val)) u)
          (if c.val.testBit r.val then oneT else zeroT)) := rfl

theorem B1Formula_eq_formula :
    B1Formula =
      (let s : L_TAC0.Term ℕ := padT (varT 0) (varT 0)
       let K : L_TAC0.Formula ℕ :=
         eqF (mod2T (varT 2)) oneT ⊔
           (eqF (mod2T (varT 2)) zeroT ⊓ eqF (bitT (div2T (varT 2)) (varT 0)) oneT)
       ltF (varT 1) (padT oneT s) ⊓
         bdAllLt 2 (lenT s) ((eqF (bitT (varT 2) (varT 1)) oneT).iff K)) := rfl

end

end Papers.arxiv_2605_23805
