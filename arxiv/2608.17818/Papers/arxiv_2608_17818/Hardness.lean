module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Anton Herrmann, "Integer Quadratic Programming is W[1]-Hard Parameterized by the Number of
Variables", arXiv:2608.17818 (v1), https://arxiv.org/abs/2608.17818. Original paper copyright
(c) 2026 Anton Herrmann, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2608_17818.Reduction

import PaperLib.Computability.Complexity.PolynomialTime.CslibBridge
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Computability of the IQP Reduction and Theorem 1 ($\mathrm{W}[1]$-Hardness)

Formalizes the polynomial-time and parameterized complexity proofs of "Deriving the Main Theorem"
and Theorem 1 of Anton Herrmann, *Integer Quadratic Programming is W[1]-Hard Parameterized by the
Number of Variables* (`arXiv:2608.17818v1`, `main.tex` lines
148--151, 304--325):

1. **Polynomial-time computability** (`computableInPolyTime_indepSetToIQPDecision`):
   the reduction `indepSetToIQPDecision` from `IndependentSetInstance` to `IQPDecisionInstance`
   is computable in polynomial time (`ComputableInPolyTime encodeIndependentSet encodeIQPDecision`)
   with standard base-2 binary integer encoding (`encodeIntToken`, `encodeIQPDecision`).
2. **Many-one (Karp) and parameterized reductions**
   (`polyTimeManyOneReducible_independentSet_iqpDecision`,
   `parameterizedReduction_independentSet_iqpDecision`,
   `parameterizedReduction_cslibIndependentSet_iqpDecision`):
   `indepSetToIQPDecision` yields a polynomial-time many-one reduction and a parameterized
   reduction from Independent Set (parameterized by $k$) to `iqpDecisionLanguage`
   (parameterized by the number of variables $n_{\mathrm{vars}} = 2k$).
3. **Main Theorem (Theorem 1)** (`iqpDecisionLanguage_isW1Hard`,
   `iqpDecisionLanguage_not_fpt_of_w1_ne_fpt`,
   `iqpDecisionLanguage_not_fpt_of_not_fpt_independentSet`,
   `iqpDecisionLanguage_not_isFPT_of_not_isFPT_independentSet`):
   Integer Quadratic Programming is $\mathrm{W}[1]$-hard (`Cslib.Complexity.WHard 1`, via weft-1
   bounded-depth circuits `Cslib.Complexity.WCS 1 d`) parameterized by the number of variables,
   and cannot be solved in FPT time $f(n) \cdot |\mathcal{I}|^{O(1)}$ unless $\mathrm{W}[1] =
   \mathrm{FPT}$.
4. **Concrete non-vacuity witnesses** (`indepSetToIQPDecision_yesWitness_mem`,
   `indepSetToIQPDecision_noWitness_not_mem`): explicit yes- and no-instances verifying that
   the reduction produces genuine separable-concave IQP decision instances with $2k = 4$ variables.

## Source correspondence

- `main.tex`, Theorem 1 (lines 148--151, 304--325),
  Abstract (lines 48--57), and Section 1 (lines 109--117).
-/

public section

namespace Papers.arxiv_2608_17818

open Computability Matrix

/-! ### Section 1: Token and Encoding Lemmas for `indepSetToIQPDecision` -/

private lemma instHasCslibEncodingFinGraph_aux :
    PaperLib.Computability.HasCslibEncoding SimpleGraph.encodeFinGraph encFinGraph :=
  PaperLib.Computability.HasCslibEncoding.of_eq fun _ ↦ rfl

attribute [local instance] instHasCslibEncodingFinGraph_aux

private lemma instHasCslibEncodingIndependentSet_aux :
    PaperLib.Computability.HasCslibEncoding encodeIndependentSet
      (Turing.MultiTapeTM.encPair encFinGraph Turing.MultiTapeTM.encUnary) :=
  let h := PaperLib.Computability.instHasCslibEncodingProd
    (ea := SimpleGraph.encodeFinGraph) (eb := unaryUnit)
    (encA := encFinGraph) (encB := Turing.MultiTapeTM.encUnary)
  ⟨h.to_cslib, h.of_cslib⟩

attribute [local instance] instHasCslibEncodingIndependentSet_aux

private lemma instHasCslibEncodingIQPDecision_aux :
    PaperLib.Computability.HasCslibEncoding encodeIQPDecision encIQPDecision :=
  PaperLib.Computability.HasCslibEncoding.of_eq fun _ ↦ rfl

attribute [local instance] instHasCslibEncodingIQPDecision_aux

private lemma encodeIntToken_eq_of_sign_natAbs (z : ℤ) (s : Bool) (m : ℕ)
    (hs : decide (0 ≤ z) = s) (hm : z.natAbs = m) :
    encodeIntToken z =
      Turing.MultiTapeTM.frame
        (Turing.MultiTapeTM.encIntBin (if !s then -(m : ℤ) else (m : ℤ))) := by
  rw [encodeIntToken_def]
  congr 2
  subst hs hm
  cases h : decide (0 ≤ z)
  · have hlt : z < 0 := by simp_all
    simp only [Bool.not_false, ↓reduceIte]
    cases z <;> simp at hlt ⊢ <;> omega
  · have hle : 0 ≤ z := by simp_all
    simp only [Bool.not_true]
    exact (Int.natAbs_of_nonneg hle).symm

private lemma flatMap_finRange_eq_range {β : Type*} (n : ℕ) (f : Fin n → List β)
    (g : ℕ → List β) (h : ∀ i : Fin n, f i = g i.1) :
    (List.finRange n).flatMap f = (List.range n).flatMap g := by
  have hfin : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun _ _ _ ↦ by simp
  rw [← hfin, List.flatMap_map]
  exact List.flatMap_congr fun i _ ↦ h i

private lemma getElem?_flatMap_const {α β : Type*} {f : α → List β} {m : ℕ}
    (hf : ∀ a, (f a).length = m) : ∀ (L : List α) (k j : ℕ), j < m →
    (L.flatMap f)[k * m + j]? = (L[k]?).bind fun a ↦ (f a)[j]?
  | [], _, _, _ => by simp
  | a :: _, 0, j, hj => by
    simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem?_cons_zero, Option.bind_some]
    exact List.getElem?_append_left (by rw [hf a]; exact hj)
  | a :: as, k + 1, j, hj => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf]; nlinarith)]
    rw [show (k + 1) * m + j - (f a).length = k * m + j by rw [hf, Nat.add_one_mul]; omega]
    exact getElem?_flatMap_const hf as k j hj

private lemma encodeFinGraph_getD_entry (G : SimpleGraph.FinGraph) (u v : Fin G.1) :
    (SimpleGraph.encodeFinGraph G).getD (u.1 * G.1 + v.1) false =
      (let _ := Classical.decRel G.2.Adj; decide (G.2.Adj u v)) := by
  rw [List.getD_eq_getElem?_getD, SimpleGraph.encodeFinGraph_def]
  rw [getElem?_flatMap_const (m := G.1) (fun _ ↦ by simp) _ u.1 v.1 v.2]
  simp [u.2, v.2]

section PolyCombinators
variable {α β : Type} {ea : α → List Bool} {encA : α ↪ List Bool} {encB : β ↪ List Bool}

private lemma mtFst :
    Turing.MultiTapeTM.ComputableInPolyTime (Prod.fst : α × β → α)
      (Turing.MultiTapeTM.encPair encA encB) encA :=
  Turing.MultiTapeTM.ComputableInPolyTime.fst encA encB

private lemma mtSnd :
    Turing.MultiTapeTM.ComputableInPolyTime (Prod.snd : α × β → β)
      (Turing.MultiTapeTM.encPair encA encB) encB :=
  Turing.MultiTapeTM.ComputableInPolyTime.snd encA encB

private lemma mtConst (b : β) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun _ : α ↦ b) encA encB :=
  Turing.MultiTapeTM.ComputableInPolyTime.const b

private lemma mtAdd {f g : α → ℕ}
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f encA Turing.MultiTapeTM.encNat)
    (hg : Turing.MultiTapeTM.ComputableInPolyTime g encA Turing.MultiTapeTM.encNat) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x ↦ f x + g x) encA Turing.MultiTapeTM.encNat :=
  Turing.MultiTapeTM.ComputableInPolyTime.binary_add' hf hg

private lemma mtSub {f g : α → ℕ}
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f encA Turing.MultiTapeTM.encNat)
    (hg : Turing.MultiTapeTM.ComputableInPolyTime g encA Turing.MultiTapeTM.encNat) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x ↦ f x - g x) encA Turing.MultiTapeTM.encNat :=
  Turing.MultiTapeTM.ComputableInPolyTime.binary_sub' hf hg

private lemma mtMul {f g : α → ℕ}
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f encA Turing.MultiTapeTM.encNat)
    (hg : Turing.MultiTapeTM.ComputableInPolyTime g encA Turing.MultiTapeTM.encNat) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x ↦ f x * g x) encA Turing.MultiTapeTM.encNat :=
  Turing.MultiTapeTM.ComputableInPolyTime.binary_mul' hf hg

private lemma mtDiv {f g : α → ℕ}
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f encA Turing.MultiTapeTM.encNat)
    (hg : Turing.MultiTapeTM.ComputableInPolyTime g encA Turing.MultiTapeTM.encNat) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x ↦ f x / g x) encA Turing.MultiTapeTM.encNat :=
  Turing.MultiTapeTM.ComputableInPolyTime.binary_div.comp (hf.prod hg)

private lemma mtMod {f g : α → ℕ}
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f encA Turing.MultiTapeTM.encNat)
    (hg : Turing.MultiTapeTM.ComputableInPolyTime g encA Turing.MultiTapeTM.encNat) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x ↦ f x % g x) encA Turing.MultiTapeTM.encNat :=
  Turing.MultiTapeTM.ComputableInPolyTime.binary_mod.comp (hf.prod hg)

private lemma mtLt {f g : α → ℕ}
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f encA Turing.MultiTapeTM.encNat)
    (hg : Turing.MultiTapeTM.ComputableInPolyTime g encA Turing.MultiTapeTM.encNat) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x ↦ decide (f x < g x))
      encA Turing.MultiTapeTM.encBool :=
  Turing.MultiTapeTM.ComputableInPolyTime.binary_lt' hf hg

private lemma mtEq {f g : α → ℕ}
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f encA Turing.MultiTapeTM.encNat)
    (hg : Turing.MultiTapeTM.ComputableInPolyTime g encA Turing.MultiTapeTM.encNat) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x ↦ decide (f x = g x))
      encA Turing.MultiTapeTM.encBool :=
  Turing.MultiTapeTM.ComputableInPolyTime.decide_eq' hf hg

private lemma mtNot {f : α → Bool}
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f encA Turing.MultiTapeTM.encBool) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x ↦ !f x) encA Turing.MultiTapeTM.encBool :=
  Turing.MultiTapeTM.ComputableInPolyTime.bool_not.comp hf

private lemma mtAnd {f g : α → Bool}
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f encA Turing.MultiTapeTM.encBool)
    (hg : Turing.MultiTapeTM.ComputableInPolyTime g encA Turing.MultiTapeTM.encBool) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x ↦ f x && g x) encA Turing.MultiTapeTM.encBool :=
  Turing.MultiTapeTM.ComputableInPolyTime.bool_and.comp (hf.prod hg)

private lemma mtOr {f g : α → Bool}
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f encA Turing.MultiTapeTM.encBool)
    (hg : Turing.MultiTapeTM.ComputableInPolyTime g encA Turing.MultiTapeTM.encBool) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x ↦ f x || g x) encA Turing.MultiTapeTM.encBool :=
  Turing.MultiTapeTM.ComputableInPolyTime.bool_or' hf hg

private lemma mtApp {f g : α → List Bool}
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f encA Turing.MultiTapeTM.encBits)
    (hg : Turing.MultiTapeTM.ComputableInPolyTime g encA Turing.MultiTapeTM.encBits) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x ↦ f x ++ g x) encA Turing.MultiTapeTM.encBits :=
  Turing.MultiTapeTM.ComputableInPolyTime.bitsAppend hf hg

private lemma mtGetD {f : α → List Bool} {g : α → ℕ}
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f encA Turing.MultiTapeTM.encBits)
    (hg : Turing.MultiTapeTM.ComputableInPolyTime g encA Turing.MultiTapeTM.encNat) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x ↦ (f x).getD (g x) false)
      encA Turing.MultiTapeTM.encBool := by
  have hlen : Turing.MultiTapeTM.ComputableInPolyTime (fun x ↦ (f x).length)
      encA Turing.MultiTapeTM.encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.length_bits_comp hf
  have hidx : Turing.MultiTapeTM.ComputableInPolyTime (fun x ↦ min (f x).length (g x))
      encA Turing.MultiTapeTM.encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.binary_min_unary' hlen hg
  have hget := Turing.MultiTapeTM.ComputableInPolyTime.bitsGetDWithInput hf hidx false
  refine hget.of_enc_eq fun x ↦ congrArg Turing.MultiTapeTM.encBool ?_
  by_cases hlt : g x < (f x).length
  · simp [min_eq_right hlt.le]
  · have hle : (f x).length ≤ g x := Nat.le_of_not_lt hlt
    rw [min_eq_left hle, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none le_rfl, List.getElem?_eq_none hle]

private lemma mtFlatMap {count : α → ℕ} {body : α × ℕ → List Bool}
    (hcount : Turing.MultiTapeTM.ComputableInPolyTime count encA Turing.MultiTapeTM.encUnary)
    (hbody : Turing.MultiTapeTM.ComputableInPolyTime body
      (Turing.MultiTapeTM.encPair encA Turing.MultiTapeTM.encUnary) Turing.MultiTapeTM.encBits) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun x ↦ (List.range (count x)).flatMap (fun i ↦ body (x, i)))
      encA Turing.MultiTapeTM.encBits := by
  have hrange := Turing.MultiTapeTM.ComputableInPolyTime.unary_range' hcount
  have hbodyL : Turing.MultiTapeTM.ComputableInPolyTime body
      (Turing.MultiTapeTM.encPair encA Turing.MultiTapeTM.encUnary)
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBool) :=
    (Turing.MultiTapeTM.bits_encList_polyTime Turing.MultiTapeTM.encBool).1.comp hbody
  have hbodyL' : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : α × ℕ ↦ (fun a i ↦ body (a, i)) p.1 p.2)
      (Turing.MultiTapeTM.encPair encA Turing.MultiTapeTM.encUnary)
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBool) :=
    hbodyL.of_enc_eq fun _ ↦ rfl
  have hflat := Turing.MultiTapeTM.ComputableInPolyTime.flatMapWithInput
    (f := fun a i ↦ body (a, i)) (encB := Turing.MultiTapeTM.encBool) hrange hbodyL'
  exact (Turing.MultiTapeTM.bits_encList_polyTime Turing.MultiTapeTM.encBool).2.comp hflat

private lemma mtToken {s : α → Bool} {m : α → ℕ}
    (hs : Turing.MultiTapeTM.ComputableInPolyTime s encA Turing.MultiTapeTM.encBool)
    (hm : Turing.MultiTapeTM.ComputableInPolyTime m encA Turing.MultiTapeTM.encNat) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun x ↦ Turing.MultiTapeTM.frame
        (Turing.MultiTapeTM.encIntBin (if !s x then -(m x : ℤ) else (m x : ℤ))))
      encA Turing.MultiTapeTM.encBits := by
  have hz := Turing.MultiTapeTM.ComputableInPolyTime.intBin_signMagnitude' (mtNot hs) hm
  exact (Turing.MultiTapeTM.ComputableInPolyTime.frame.comp
    (Turing.MultiTapeTM.ComputableInPolyTime.of_eq (f := Turing.MultiTapeTM.encIntBin)
      (encOut := Turing.MultiTapeTM.encBits) fun _ ↦ rfl)).comp hz

end PolyCombinators

private noncomputable def rawASign (I : IndependentSetInstance) (r col : ℕ) : Bool :=
  let n := I.1.1
  let k := I.2
  if r < k then
    !decide (col = r)
  else if r < 2 * k then
    true
  else if r < 2 * k + k * n then
    !decide (col = k + (r - 2 * k) / n)
  else if r < 2 * k + k * n + k * k * n then
    let m₃ := r - (2 * k + k * n)
    let i := (m₃ / n) / k
    let j := (m₃ / n) % k
    !(decide (i ≠ j) && (decide (col = k + i) || decide (col = k + j)))
  else
    let m₄ := r - (2 * k + k * n + k * k * n)
    let i := ((m₄ / n) / n) / k
    let j := ((m₄ / n) / n) % k
    let u := (m₄ / n) % n
    let v := m₄ % n
    let adj := (SimpleGraph.encodeFinGraph I.1).getD (u * n + v) false
    !((decide (i ≠ j) && adj) && (decide (col = k + i) || decide (col = k + j)))

private noncomputable def rawAAbs (I : IndependentSetInstance) (r col : ℕ) : ℕ :=
  let n := I.1.1
  let k := I.2
  if r < k then
    if col = r then 1 else 0
  else if r < 2 * k then
    if col = r - k then 1 else 0
  else if r < 2 * k + k * n then
    let m₂ := r - 2 * k
    let i := m₂ / n
    let u := m₂ % n
    if col = i then 2 * (u + 1) + 1 else if col = k + i then 1 else 0
  else if r < 2 * k + k * n + k * k * n then
    let m₃ := r - (2 * k + k * n)
    let i := (m₃ / n) / k
    let j := (m₃ / n) % k
    let w := m₃ % n
    if i ≠ j then
      if decide (col = i) || decide (col = j) then 2 * (w + 1)
      else if decide (col = k + i) || decide (col = k + j) then 1
      else 0
    else 0
  else
    let m₄ := r - (2 * k + k * n + k * k * n)
    let i := ((m₄ / n) / n) / k
    let j := ((m₄ / n) / n) % k
    let u := (m₄ / n) % n
    let v := m₄ % n
    let adj := (SimpleGraph.encodeFinGraph I.1).getD (u * n + v) false
    if decide (i ≠ j) && adj then
      if col = i then 2 * (u + 1)
      else if col = j then 2 * (v + 1)
      else if decide (col = k + i) || decide (col = k + j) then 1
      else 0
    else 0

private noncomputable def rawBAbs (I : IndependentSetInstance) (r : ℕ) : ℕ :=
  let n := I.1.1
  let k := I.2
  if r < k then
    1
  else if r < 2 * k then
    n
  else if r < 2 * k + k * n then
    let u := (r - 2 * k) % n
    (u + 1) * (u + 2)
  else if r < 2 * k + k * n + k * k * n then
    let m₃ := r - (2 * k + k * n)
    let i := (m₃ / n) / k
    let j := (m₃ / n) % k
    let w := m₃ % n
    if i ≠ j then 2 * (w + 1) * (w + 1) - 1 else 0
  else
    let m₄ := r - (2 * k + k * n + k * k * n)
    let i := ((m₄ / n) / n) / k
    let j := ((m₄ / n) / n) % k
    let u := (m₄ / n) % n
    let v := m₄ % n
    let adj := (SimpleGraph.encodeFinGraph I.1).getD (u * n + v) false
    if decide (i ≠ j) && adj then (v + 1) * (v + 1) + (u + 1) * (u + 1) - 1 else 0

private lemma two_col_sign {k n : ℕ} (i : Fin k) (u : Fin n) (col : Fin (2 * k)) :
    decide (0 ≤ singleCol (xVarIdx i) (2 * vertexInt u + 1) col + singleCol (yVarIdx i) (-1) col) =
      !decide (col.1 = k + i.1) := by
  rw [singleCol_two_disjoint i (2 * vertexInt u + 1) (-1) col]
  by_cases hcx : col = xVarIdx i
  · subst hcx
    have h1 : ¬ ((xVarIdx i).1 = k + i.1) := by rw [xVarIdx_val]; omega
    have h2 : 0 ≤ 2 * vertexInt u + 1 := by have := one_le_vertexInt u; omega
    simp only [↓reduceIte, decide_eq_true h2, decide_eq_false h1]
    rfl
  · by_cases hcy : col = yVarIdx i
    · subst hcy
      have h1 : (yVarIdx i).1 = k + i.1 := rfl
      simp only [hcx, ↓reduceIte, decide_eq_true h1]
      rfl
    · have h1 : col.1 ≠ k + i.1 := fun h ↦ hcy (Fin.ext h)
      simp only [hcx, hcy, ↓reduceIte, decide_eq_false h1]
      rfl

private lemma two_col_natAbs {k n : ℕ} (i : Fin k) (u : Fin n) (col : Fin (2 * k)) :
    (singleCol (xVarIdx i) (2 * vertexInt u + 1) col + singleCol (yVarIdx i) (-1) col).natAbs =
      if col.1 = i.1 then 2 * (u.1 + 1) + 1 else if col.1 = k + i.1 then 1 else 0 := by
  rw [singleCol_two_disjoint i (2 * vertexInt u + 1) (-1) col]
  by_cases hcx : col = xVarIdx i
  · subst hcx
    have h1 : (xVarIdx i).1 = i.1 := rfl
    simp only [↓reduceIte, h1]
    rw [vertexInt_def]
    omega
  · have h1 : col.1 ≠ i.1 := fun h ↦ hcx (Fin.ext h)
    by_cases hcy : col = yVarIdx i
    · subst hcy
      have h2 : (yVarIdx i).1 = k + i.1 := rfl
      simp only [hcx, h1, ↓reduceIte]
      simp only [h2, ↓reduceIte]
      rfl
    · have h2 : col.1 ≠ k + i.1 := fun h ↦ hcy (Fin.ext h)
      simp only [hcx, hcy, h1, h2, ↓reduceIte]
      rfl

private lemma four_col_sign {k n : ℕ} {i j : Fin k} (hij : i ≠ j) (u v : Fin n)
    (col : Fin (2 * k)) :
    decide (0 ≤ singleCol (xVarIdx i) (2 * vertexInt u) col + singleCol (yVarIdx i) (-1) col +
      singleCol (xVarIdx j) (2 * vertexInt v) col + singleCol (yVarIdx j) (-1) col) =
      !(decide (col.1 = k + i.1) || decide (col.1 = k + j.1)) := by
  rw [singleCol_four_disjoint hij (2 * vertexInt u) (2 * vertexInt v) col]
  by_cases h1 : col = xVarIdx i
  · subst h1
    have hpos : 0 ≤ 2 * vertexInt u := by have := one_le_vertexInt u; omega
    have hni : ¬ ((xVarIdx i).1 = k + i.1) := by rw [xVarIdx_val]; omega
    have hnj : ¬ ((xVarIdx i).1 = k + j.1) := by rw [xVarIdx_val]; omega
    simp only [↓reduceIte, decide_eq_true hpos, decide_eq_false hni, decide_eq_false hnj]
    rfl
  · by_cases h2 : col = xVarIdx j
    · subst h2
      have hpos : 0 ≤ 2 * vertexInt v := by have := one_le_vertexInt v; omega
      have hni : ¬ ((xVarIdx j).1 = k + i.1) := by rw [xVarIdx_val]; omega
      have hnj : ¬ ((xVarIdx j).1 = k + j.1) := by rw [xVarIdx_val]; omega
      simp only [h1, ↓reduceIte, decide_eq_true hpos, decide_eq_false hni, decide_eq_false hnj]
      rfl
    · by_cases h3 : col = yVarIdx i ∨ col = yVarIdx j
      · simp only [h1, h2, h3, ↓reduceIte]
        rcases h3 with h | h
        · have hval : col.1 = k + i.1 := congrArg Fin.val h
          simp only [decide_eq_true hval, Bool.true_or]
          rfl
        · have hval : col.1 = k + j.1 := congrArg Fin.val h
          simp only [decide_eq_true hval, Bool.or_true]
          rfl
      · have h3' := not_or.mp h3
        have hni : col.1 ≠ k + i.1 := fun h ↦ h3'.1 (Fin.ext h)
        have hnj : col.1 ≠ k + j.1 := fun h ↦ h3'.2 (Fin.ext h)
        simp only [h1, h2, h3, ↓reduceIte, decide_eq_false hni, decide_eq_false hnj]
        rfl

private lemma four_col_natAbs {k n : ℕ} {i j : Fin k} (hij : i ≠ j) (u v : Fin n)
    (col : Fin (2 * k)) :
    (singleCol (xVarIdx i) (2 * vertexInt u) col + singleCol (yVarIdx i) (-1) col +
      singleCol (xVarIdx j) (2 * vertexInt v) col + singleCol (yVarIdx j) (-1) col).natAbs =
      if col.1 = i.1 then 2 * (u.1 + 1)
      else if col.1 = j.1 then 2 * (v.1 + 1)
      else if decide (col.1 = k + i.1) || decide (col.1 = k + j.1) then 1
      else 0 := by
  rw [singleCol_four_disjoint hij (2 * vertexInt u) (2 * vertexInt v) col]
  by_cases h1 : col = xVarIdx i
  · subst h1
    have h1_val : (xVarIdx i).1 = i.1 := rfl
    simp only [↓reduceIte, h1_val]
    rw [vertexInt_def]
    omega
  · have h1_val : col.1 ≠ i.1 := fun h ↦ h1 (Fin.ext h)
    by_cases h2 : col = xVarIdx j
    · subst h2
      have h2_val : (xVarIdx j).1 = j.1 := rfl
      simp only [h1, h1_val, ↓reduceIte]
      simp only [h2_val, ↓reduceIte]
      rw [vertexInt_def]
      omega
    · have h2_val : col.1 ≠ j.1 := fun h ↦ h2 (Fin.ext h)
      by_cases h3 : col = yVarIdx i ∨ col = yVarIdx j
      · simp only [h1, h2, h3, h1_val, h2_val, ↓reduceIte]
        rcases h3 with h | h
        · have hval : col.1 = k + i.1 := congrArg Fin.val h
          simp only [decide_eq_true hval, Bool.true_or, ↓reduceIte]
          rfl
        · have hval : col.1 = k + j.1 := congrArg Fin.val h
          simp only [decide_eq_true hval, Bool.or_true, ↓reduceIte]
          rfl
      · have h3' := not_or.mp h3
        have hni : col.1 ≠ k + i.1 := fun h ↦ h3'.1 (Fin.ext h)
        have hnj : col.1 ≠ k + j.1 := fun h ↦ h3'.2 (Fin.ext h)
        simp only [h1, h2, h3, h1_val, h2_val, ↓reduceIte, decide_eq_false hni,
          decide_eq_false hnj, Bool.or_self, Bool.false_eq_true]
        rfl

private lemma encodeIntToken_A_eq (I : IndependentSetInstance)
    (r : Fin (indepSetIQPNumConstraints I.1.1 I.2)) (col : Fin (2 * I.2)) :
    encodeIntToken ((indepSetToIQPDecision I).A r col) =
      Turing.MultiTapeTM.frame (Turing.MultiTapeTM.encIntBin
        (if !(rawASign I r.1 col.1) then -(rawAAbs I r.1 col.1 : ℤ)
         else (rawAAbs I r.1 col.1 : ℤ))) := by
  apply encodeIntToken_eq_of_sign_natAbs
  · change decide (0 ≤ indepSetIQPMatrixA I.1.2 I.2 r col) = rawASign I r.1 col.1
    rw [indepSetIQPMatrixA_def]
    dsimp only
    split_ifs with h1 h2 h3 h4 h4_ne h5_adj
    · simp only [rawASign, h1, ↓reduceIte]
      rw [singleCol_def]
      by_cases hc : col.1 = r.1
      · have hfin : col = xVarIdx ⟨r.1, h1⟩ := Fin.ext hc
        simp [hfin]
      · have hfin : col ≠ xVarIdx ⟨r.1, h1⟩ := fun h ↦ hc (congrArg Fin.val h)
        simp [hfin, hc]
    · simp only [rawASign, h1, h2, ↓reduceIte]
      rw [singleCol_def]
      split_ifs <;> rfl
    · simp only [rawASign, h1, h2, h3, ↓reduceIte]
      let m₂ := r.1 - 2 * I.2
      have hm₂ : m₂ < I.2 * I.1.1 := by omega
      have hn : 0 < I.1.1 := by by_contra h; simp [Nat.eq_zero_of_not_pos h] at hm₂
      let i : Fin I.2 := ⟨m₂ / I.1.1, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hm₂)⟩
      let u : Fin I.1.1 := ⟨m₂ % I.1.1, Nat.mod_lt _ hn⟩
      exact two_col_sign i u col
    · simp only [rawASign, h1, h2, h3, h4, ↓reduceIte]
      let m₃ := r.1 - (2 * I.2 + I.2 * I.1.1)
      have hm₃ : m₃ < I.2 * I.2 * I.1.1 := by omega
      have hn : 0 < I.1.1 := by by_contra h; simp [Nat.eq_zero_of_not_pos h] at hm₃
      have hm₃_div : m₃ / I.1.1 < I.2 * I.2 :=
        Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hm₃)
      have hk : 0 < I.2 := by by_contra h; simp [Nat.eq_zero_of_not_pos h] at hm₃_div
      let i : Fin I.2 :=
        ⟨(m₃ / I.1.1) / I.2, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hm₃_div)⟩
      let j : Fin I.2 := ⟨(m₃ / I.1.1) % I.2, Nat.mod_lt _ hk⟩
      let w : Fin I.1.1 := ⟨m₃ % I.1.1, Nat.mod_lt _ hn⟩
      have hij_val : (m₃ / I.1.1) / I.2 ≠ (m₃ / I.1.1) % I.2 := fun h ↦ h4_ne (Fin.ext h)
      rw [four_col_sign h4_ne w w col, decide_eq_true hij_val, Bool.true_and]
    · simp only [rawASign, h1, h2, h3, h4, ↓reduceIte]
      have hij_eq : ((r.1 - (2 * I.2 + I.2 * I.1.1)) / I.1.1) / I.2 =
          ((r.1 - (2 * I.2 + I.2 * I.1.1)) / I.1.1) % I.2 :=
        congrArg Fin.val (not_ne_iff.mp h4_ne)
      simp [hij_eq]
    · simp only [rawASign, h1, h2, h3, h4, ↓reduceIte]
      let m₄ := r.1 - (2 * I.2 + I.2 * I.1.1 + I.2 * I.2 * I.1.1)
      have hm₄ : m₄ < I.2 * I.2 * I.1.1 * I.1.1 := by
        have hr := lt_of_lt_of_eq r.2 (indepSetIQPNumConstraints_def I.1.1 I.2); omega
      have hn : 0 < I.1.1 := by by_contra h; simp [Nat.eq_zero_of_not_pos h] at hm₄
      have hm₄_1 : m₄ / I.1.1 < I.2 * I.2 * I.1.1 :=
        Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hm₄)
      have hm₄_2 : (m₄ / I.1.1) / I.1.1 < I.2 * I.2 :=
        Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hm₄_1)
      have hk : 0 < I.2 := by by_contra h; simp [Nat.eq_zero_of_not_pos h] at hm₄_2
      let i : Fin I.2 :=
        ⟨((m₄ / I.1.1) / I.1.1) / I.2, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hm₄_2)⟩
      let j : Fin I.2 := ⟨((m₄ / I.1.1) / I.1.1) % I.2, Nat.mod_lt _ hk⟩
      let u : Fin I.1.1 := ⟨(m₄ / I.1.1) % I.1.1, Nat.mod_lt _ hn⟩
      let v : Fin I.1.1 := ⟨m₄ % I.1.1, Nat.mod_lt _ hn⟩
      have hij_val : ((m₄ / I.1.1) / I.1.1) / I.2 ≠ ((m₄ / I.1.1) / I.1.1) % I.2 :=
        fun h ↦ h5_adj.1 (Fin.ext h)
      have hadj_bit : (SimpleGraph.encodeFinGraph I.1).getD (u.1 * I.1.1 + v.1) false = true := by
        rw [encodeFinGraph_getD_entry I.1 u v]
        let _ := Classical.decRel I.1.2.Adj
        exact decide_eq_true h5_adj.2
      rw [four_col_sign h5_adj.1 u v col, decide_eq_true hij_val]
      change _ = !((true && (SimpleGraph.encodeFinGraph I.1).getD (u.1 * I.1.1 + v.1) false) && _)
      rw [hadj_bit]; rfl
    · simp only [rawASign, h1, h2, h3, h4, ↓reduceIte]
      let m₄ := r.1 - (2 * I.2 + I.2 * I.1.1 + I.2 * I.2 * I.1.1)
      have hm₄ : m₄ < I.2 * I.2 * I.1.1 * I.1.1 := by
        have hr := lt_of_lt_of_eq r.2 (indepSetIQPNumConstraints_def I.1.1 I.2); omega
      have hn : 0 < I.1.1 := by by_contra h; simp [Nat.eq_zero_of_not_pos h] at hm₄
      have hm₄_1 : m₄ / I.1.1 < I.2 * I.2 * I.1.1 :=
        Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hm₄)
      have hm₄_2 : (m₄ / I.1.1) / I.1.1 < I.2 * I.2 :=
        Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hm₄_1)
      have hk : 0 < I.2 := by by_contra h; simp [Nat.eq_zero_of_not_pos h] at hm₄_2
      let i : Fin I.2 :=
        ⟨((m₄ / I.1.1) / I.1.1) / I.2, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hm₄_2)⟩
      let j : Fin I.2 := ⟨((m₄ / I.1.1) / I.1.1) % I.2, Nat.mod_lt _ hk⟩
      let u : Fin I.1.1 := ⟨(m₄ / I.1.1) % I.1.1, Nat.mod_lt _ hn⟩
      let v : Fin I.1.1 := ⟨m₄ % I.1.1, Nat.mod_lt _ hn⟩
      have hfalse : (decide (i.1 ≠ j.1) &&
          (SimpleGraph.encodeFinGraph I.1).getD (u.1 * I.1.1 + v.1) false) = false := by
        rw [encodeFinGraph_getD_entry I.1 u v]
        let _ := Classical.decRel I.1.2.Adj
        rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
        by_cases hij : i ≠ j
        · right; exact fun hadj ↦ h5_adj ⟨hij, hadj⟩
        · left; exact fun hne ↦ hij (fun h ↦ hne (congrArg Fin.val h))
      change true = !((decide (i.1 ≠ j.1) &&
        (SimpleGraph.encodeFinGraph I.1).getD (u.1 * I.1.1 + v.1) false) && _)
      rw [hfalse]; rfl
  · change (indepSetIQPMatrixA I.1.2 I.2 r col).natAbs = rawAAbs I r.1 col.1
    rw [indepSetIQPMatrixA_def]
    dsimp only
    split_ifs with h1 h2 h3 h4 h4_ne h5_adj
    · simp only [rawAAbs, h1, ↓reduceIte]
      rw [singleCol_def]
      by_cases hc : col.1 = r.1
      · have hfin : col = xVarIdx ⟨r.1, h1⟩ := Fin.ext hc; simp [hfin]
      · have hfin : col ≠ xVarIdx ⟨r.1, h1⟩ := fun h ↦ hc (congrArg Fin.val h); simp [hfin, hc]
    · simp only [rawAAbs, h1, h2, ↓reduceIte]
      rw [singleCol_def]
      by_cases hc : col.1 = r.1 - I.2
      · have hfin : col = xVarIdx ⟨r.1 - I.2, by omega⟩ := Fin.ext hc; simp [hfin]
      · have hfin : col ≠ xVarIdx ⟨r.1 - I.2, by omega⟩ := fun h ↦ hc (congrArg Fin.val h)
        simp [hfin, hc]
    · simp only [rawAAbs, h1, h2, h3, ↓reduceIte]
      let m₂ := r.1 - 2 * I.2
      have hm₂ : m₂ < I.2 * I.1.1 := by omega
      have hn : 0 < I.1.1 := by by_contra h; simp [Nat.eq_zero_of_not_pos h] at hm₂
      let i : Fin I.2 := ⟨m₂ / I.1.1, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hm₂)⟩
      let u : Fin I.1.1 := ⟨m₂ % I.1.1, Nat.mod_lt _ hn⟩
      exact two_col_natAbs i u col
    · simp only [rawAAbs, h1, h2, h3, h4, ↓reduceIte]
      let m₃ := r.1 - (2 * I.2 + I.2 * I.1.1)
      have hm₃ : m₃ < I.2 * I.2 * I.1.1 := by omega
      have hn : 0 < I.1.1 := by by_contra h; simp [Nat.eq_zero_of_not_pos h] at hm₃
      have hm₃_div : m₃ / I.1.1 < I.2 * I.2 :=
        Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hm₃)
      have hk : 0 < I.2 := by by_contra h; simp [Nat.eq_zero_of_not_pos h] at hm₃_div
      let i : Fin I.2 :=
        ⟨(m₃ / I.1.1) / I.2, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hm₃_div)⟩
      let j : Fin I.2 := ⟨(m₃ / I.1.1) % I.2, Nat.mod_lt _ hk⟩
      let w : Fin I.1.1 := ⟨m₃ % I.1.1, Nat.mod_lt _ hn⟩
      have hij_val : (m₃ / I.1.1) / I.2 ≠ (m₃ / I.1.1) % I.2 := fun h ↦ h4_ne (Fin.ext h)
      rw [four_col_natAbs h4_ne w w col]
      change (if col.1 = i.1 then 2 * (w.1 + 1) else if col.1 = j.1 then 2 * (w.1 + 1) else _) =
        if (m₃ / I.1.1) / I.2 ≠ (m₃ / I.1.1) % I.2 then
          if (decide (col.1 = i.1) || decide (col.1 = j.1)) = true then 2 * (w.1 + 1) else _
        else 0
      simp only [hij_val, ne_eq, not_false_eq_true, ↓reduceIte]
      by_cases hc1 : col.1 = i.1
      · simp only [hc1, decide_true, Bool.true_or, ↓reduceIte]
      · by_cases hc2 : col.1 = j.1
        · simp only [hc1, ↓reduceIte]; simp only [hc2, decide_true, Bool.or_true, ↓reduceIte]
        · simp only [hc1, hc2, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    · simp only [rawAAbs, h1, h2, h3, h4, ↓reduceIte]
      have hij_eq : ((r.1 - (2 * I.2 + I.2 * I.1.1)) / I.1.1) / I.2 =
          ((r.1 - (2 * I.2 + I.2 * I.1.1)) / I.1.1) % I.2 :=
        congrArg Fin.val (not_ne_iff.mp h4_ne)
      simp [hij_eq]
    · simp only [rawAAbs, h1, h2, h3, h4, ↓reduceIte]
      let m₄ := r.1 - (2 * I.2 + I.2 * I.1.1 + I.2 * I.2 * I.1.1)
      have hm₄ : m₄ < I.2 * I.2 * I.1.1 * I.1.1 := by
        have hr := lt_of_lt_of_eq r.2 (indepSetIQPNumConstraints_def I.1.1 I.2); omega
      have hn : 0 < I.1.1 := by by_contra h; simp [Nat.eq_zero_of_not_pos h] at hm₄
      have hm₄_1 : m₄ / I.1.1 < I.2 * I.2 * I.1.1 :=
        Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hm₄)
      have hm₄_2 : (m₄ / I.1.1) / I.1.1 < I.2 * I.2 :=
        Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hm₄_1)
      have hk : 0 < I.2 := by by_contra h; simp [Nat.eq_zero_of_not_pos h] at hm₄_2
      let i : Fin I.2 :=
        ⟨((m₄ / I.1.1) / I.1.1) / I.2, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hm₄_2)⟩
      let j : Fin I.2 := ⟨((m₄ / I.1.1) / I.1.1) % I.2, Nat.mod_lt _ hk⟩
      let u : Fin I.1.1 := ⟨(m₄ / I.1.1) % I.1.1, Nat.mod_lt _ hn⟩
      let v : Fin I.1.1 := ⟨m₄ % I.1.1, Nat.mod_lt _ hn⟩
      have hij_val : ((m₄ / I.1.1) / I.1.1) / I.2 ≠ ((m₄ / I.1.1) / I.1.1) % I.2 :=
        fun h ↦ h5_adj.1 (Fin.ext h)
      have hadj_bit : (SimpleGraph.encodeFinGraph I.1).getD (u.1 * I.1.1 + v.1) false = true := by
        rw [encodeFinGraph_getD_entry I.1 u v]
        let _ := Classical.decRel I.1.2.Adj
        exact decide_eq_true h5_adj.2
      rw [four_col_natAbs h5_adj.1 u v col]
      change _ = if (decide ((((m₄ / I.1.1) / I.1.1) / I.2) ≠ (((m₄ / I.1.1) / I.1.1) % I.2)) &&
        (SimpleGraph.encodeFinGraph I.1).getD (u.1 * I.1.1 + v.1) false) = true then _ else 0
      rw [decide_eq_true hij_val, hadj_bit]; rfl
    · simp only [rawAAbs, h1, h2, h3, h4, ↓reduceIte]
      let m₄ := r.1 - (2 * I.2 + I.2 * I.1.1 + I.2 * I.2 * I.1.1)
      have hm₄ : m₄ < I.2 * I.2 * I.1.1 * I.1.1 := by
        have hr := lt_of_lt_of_eq r.2 (indepSetIQPNumConstraints_def I.1.1 I.2); omega
      have hn : 0 < I.1.1 := by by_contra h; simp [Nat.eq_zero_of_not_pos h] at hm₄
      have hm₄_1 : m₄ / I.1.1 < I.2 * I.2 * I.1.1 :=
        Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hm₄)
      have hm₄_2 : (m₄ / I.1.1) / I.1.1 < I.2 * I.2 :=
        Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hm₄_1)
      have hk : 0 < I.2 := by by_contra h; simp [Nat.eq_zero_of_not_pos h] at hm₄_2
      let i : Fin I.2 :=
        ⟨((m₄ / I.1.1) / I.1.1) / I.2, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hm₄_2)⟩
      let j : Fin I.2 := ⟨((m₄ / I.1.1) / I.1.1) % I.2, Nat.mod_lt _ hk⟩
      let u : Fin I.1.1 := ⟨(m₄ / I.1.1) % I.1.1, Nat.mod_lt _ hn⟩
      let v : Fin I.1.1 := ⟨m₄ % I.1.1, Nat.mod_lt _ hn⟩
      have hfalse : (decide (i.1 ≠ j.1) &&
          (SimpleGraph.encodeFinGraph I.1).getD (u.1 * I.1.1 + v.1) false) = false := by
        rw [encodeFinGraph_getD_entry I.1 u v]
        let _ := Classical.decRel I.1.2.Adj
        rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
        by_cases hij : i ≠ j
        · right; exact fun hadj ↦ h5_adj ⟨hij, hadj⟩
        · left; exact fun hne ↦ hij (fun h ↦ hne (congrArg Fin.val h))
      change 0 = if (decide (i.1 ≠ j.1) &&
        (SimpleGraph.encodeFinGraph I.1).getD (u.1 * I.1.1 + v.1) false) = true then _ else 0
      rw [hfalse]; rfl

private lemma encodeIntToken_b_eq (I : IndependentSetInstance)
    (r : Fin (indepSetIQPNumConstraints I.1.1 I.2)) :
    encodeIntToken ((indepSetToIQPDecision I).b r) =
      Turing.MultiTapeTM.frame (Turing.MultiTapeTM.encIntBin
        (if !(!decide (r.1 < I.2)) then -(rawBAbs I r.1 : ℤ) else (rawBAbs I r.1 : ℤ))) := by
  apply encodeIntToken_eq_of_sign_natAbs
  · change decide (0 ≤ indepSetIQPVecB I.1.2 I.2 r) = !decide (r.1 < I.2)
    rw [indepSetIQPVecB_def]
    dsimp only
    split_ifs with h1 h2 h3 h4 h4_ne h5_adj
    · simp [h1]
    · simp [h1]
    · let m₂ := r.1 - 2 * I.2
      have hm₂ : m₂ < I.2 * I.1.1 := by omega
      have hn : 0 < I.1.1 := by by_contra h; simp [Nat.eq_zero_of_not_pos h] at hm₂
      let u : Fin I.1.1 := ⟨m₂ % I.1.1, Nat.mod_lt _ hn⟩
      have hu1 : 1 ≤ vertexInt u := one_le_vertexInt u
      have hpos : 0 ≤ vertexInt u * (vertexInt u + 1) := by nlinarith
      simp only [h1, decide_false, Bool.not_false, decide_eq_true_eq]
      exact hpos
    · let m₃ := r.1 - (2 * I.2 + I.2 * I.1.1)
      have hm₃ : m₃ < I.2 * I.2 * I.1.1 := by omega
      have hn : 0 < I.1.1 := by by_contra h; simp [Nat.eq_zero_of_not_pos h] at hm₃
      let w : Fin I.1.1 := ⟨m₃ % I.1.1, Nat.mod_lt _ hn⟩
      have hw1 : 1 ≤ vertexInt w := one_le_vertexInt w
      have hpos : 0 ≤ 2 * (vertexInt w) ^ 2 - 1 := by nlinarith
      simp only [h1, decide_false, Bool.not_false, decide_eq_true_eq]
      exact hpos
    · simp [h1]
    · let m₄ := r.1 - (2 * I.2 + I.2 * I.1.1 + I.2 * I.2 * I.1.1)
      have hm₄ : m₄ < I.2 * I.2 * I.1.1 * I.1.1 := by
        have hr := lt_of_lt_of_eq r.2 (indepSetIQPNumConstraints_def I.1.1 I.2); omega
      have hn : 0 < I.1.1 := by by_contra h; simp [Nat.eq_zero_of_not_pos h] at hm₄
      let u : Fin I.1.1 := ⟨(m₄ / I.1.1) % I.1.1, Nat.mod_lt _ hn⟩
      let v : Fin I.1.1 := ⟨m₄ % I.1.1, Nat.mod_lt _ hn⟩
      have hu1 : 1 ≤ vertexInt u := one_le_vertexInt u
      have hv1 : 1 ≤ vertexInt v := one_le_vertexInt v
      have hpos : 0 ≤ (vertexInt v) ^ 2 + (vertexInt u) ^ 2 - 1 := by nlinarith
      simp only [h1, decide_false, Bool.not_false, decide_eq_true_eq]
      exact hpos
    · simp [h1]
  · change (indepSetIQPVecB I.1.2 I.2 r).natAbs = rawBAbs I r.1
    rw [indepSetIQPVecB_def]
    dsimp only
    split_ifs with h1 h2 h3 h4 h4_ne h5_adj
    · simp [rawBAbs, h1]
    · simp only [rawBAbs, h1, h2, ↓reduceIte]
      exact Int.natAbs_natCast I.1.1
    · simp only [rawBAbs, h1, h2, h3, ↓reduceIte]
      let u_nat := (r.1 - 2 * I.2) % I.1.1
      change (((u_nat : ℤ) + 1) * ((u_nat : ℤ) + 1 + 1)).natAbs = (u_nat + 1) * (u_nat + 2)
      have hcast : ((u_nat : ℤ) + 1) * ((u_nat : ℤ) + 1 + 1) =
          (((u_nat + 1) * (u_nat + 2) : ℕ) : ℤ) := by
        push_cast; ring
      rw [hcast, Int.natAbs_natCast]
    · simp only [rawBAbs, h1, h2, h3, h4, ↓reduceIte]
      let m₃ := r.1 - (2 * I.2 + I.2 * I.1.1)
      have hm₃ : m₃ < I.2 * I.2 * I.1.1 := by omega
      have hn : 0 < I.1.1 := by by_contra h; simp [Nat.eq_zero_of_not_pos h] at hm₃
      have hm₃_div : m₃ / I.1.1 < I.2 * I.2 :=
        Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hm₃)
      have hk : 0 < I.2 := by by_contra h; simp [Nat.eq_zero_of_not_pos h] at hm₃_div
      let i : Fin I.2 :=
        ⟨(m₃ / I.1.1) / I.2, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hm₃_div)⟩
      let j : Fin I.2 := ⟨(m₃ / I.1.1) % I.2, Nat.mod_lt _ hk⟩
      have hij_val : (m₃ / I.1.1) / I.2 ≠ (m₃ / I.1.1) % I.2 := fun h ↦ h4_ne (Fin.ext h)
      change (2 * (((m₃ % I.1.1 : ℕ) : ℤ) + 1) ^ 2 - 1).natAbs =
        if (m₃ / I.1.1) / I.2 ≠ (m₃ / I.1.1) % I.2 then
          2 * (m₃ % I.1.1 + 1) * (m₃ % I.1.1 + 1) - 1
        else 0
      simp only [hij_val, ne_eq, not_false_eq_true, ↓reduceIte]
      have hsq : 2 * (((m₃ % I.1.1 : ℕ) : ℤ) + 1) ^ 2 - 1 =
          ((2 * (m₃ % I.1.1 + 1) * (m₃ % I.1.1 + 1) - 1 : ℕ) : ℤ) := by
        have h1_le : 1 ≤ m₃ % I.1.1 + 1 := Nat.le_add_left 1 _
        have hge : 1 ≤ 2 * (m₃ % I.1.1 + 1) * (m₃ % I.1.1 + 1) := by nlinarith
        rw [Nat.cast_sub hge]; push_cast; ring
      rw [hsq, Int.natAbs_natCast]
    · simp only [rawBAbs, h1, h2, h3, h4, ↓reduceIte]
      have hij_eq : ((r.1 - (2 * I.2 + I.2 * I.1.1)) / I.1.1) / I.2 =
          ((r.1 - (2 * I.2 + I.2 * I.1.1)) / I.1.1) % I.2 :=
        congrArg Fin.val (not_ne_iff.mp h4_ne)
      simp [hij_eq]
    · simp only [rawBAbs, h1, h2, h3, h4, ↓reduceIte]
      let m₄ := r.1 - (2 * I.2 + I.2 * I.1.1 + I.2 * I.2 * I.1.1)
      have hm₄ : m₄ < I.2 * I.2 * I.1.1 * I.1.1 := by
        have hr := lt_of_lt_of_eq r.2 (indepSetIQPNumConstraints_def I.1.1 I.2); omega
      have hn : 0 < I.1.1 := by by_contra h; simp [Nat.eq_zero_of_not_pos h] at hm₄
      have hm₄_1 : m₄ / I.1.1 < I.2 * I.2 * I.1.1 :=
        Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hm₄)
      have hm₄_2 : (m₄ / I.1.1) / I.1.1 < I.2 * I.2 :=
        Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hm₄_1)
      have hk : 0 < I.2 := by by_contra h; simp [Nat.eq_zero_of_not_pos h] at hm₄_2
      let i : Fin I.2 :=
        ⟨((m₄ / I.1.1) / I.1.1) / I.2, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hm₄_2)⟩
      let j : Fin I.2 := ⟨((m₄ / I.1.1) / I.1.1) % I.2, Nat.mod_lt _ hk⟩
      let u : Fin I.1.1 := ⟨(m₄ / I.1.1) % I.1.1, Nat.mod_lt _ hn⟩
      let v : Fin I.1.1 := ⟨m₄ % I.1.1, Nat.mod_lt _ hn⟩
      have hij_val : i.1 ≠ j.1 := fun h ↦ h5_adj.1 (Fin.ext h)
      have hadj_bit : (SimpleGraph.encodeFinGraph I.1).getD (u.1 * I.1.1 + v.1) false = true := by
        rw [encodeFinGraph_getD_entry I.1 u v]
        let _ := Classical.decRel I.1.2.Adj
        exact decide_eq_true h5_adj.2
      change (((v.1 : ℤ) + 1) ^ 2 + ((u.1 : ℤ) + 1) ^ 2 - 1).natAbs =
        if (decide (i.1 ≠ j.1) &&
          (SimpleGraph.encodeFinGraph I.1).getD (u.1 * I.1.1 + v.1) false) = true then
          (v.1 + 1) * (v.1 + 1) + (u.1 + 1) * (u.1 + 1) - 1
        else 0
      rw [hadj_bit]
      simp only [hij_val, ne_eq, not_false_eq_true, decide_true, Bool.and_self, ↓reduceIte]
      have hsq : ((v.1 : ℤ) + 1) ^ 2 + ((u.1 : ℤ) + 1) ^ 2 - 1 =
          (((v.1 + 1) * (v.1 + 1) + (u.1 + 1) * (u.1 + 1) - 1 : ℕ) : ℤ) := by
        have h1_le : 1 ≤ v.1 + 1 := Nat.le_add_left 1 _
        have hge : 1 ≤ (v.1 + 1) * (v.1 + 1) + (u.1 + 1) * (u.1 + 1) := by nlinarith
        rw [Nat.cast_sub hge]; push_cast; ring
      rw [hsq, Int.natAbs_natCast]
    · simp only [rawBAbs, h1, h2, h3, h4, ↓reduceIte]
      let m₄ := r.1 - (2 * I.2 + I.2 * I.1.1 + I.2 * I.2 * I.1.1)
      have hm₄ : m₄ < I.2 * I.2 * I.1.1 * I.1.1 := by
        have hr := lt_of_lt_of_eq r.2 (indepSetIQPNumConstraints_def I.1.1 I.2); omega
      have hn : 0 < I.1.1 := by by_contra h; simp [Nat.eq_zero_of_not_pos h] at hm₄
      have hm₄_1 : m₄ / I.1.1 < I.2 * I.2 * I.1.1 :=
        Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hm₄)
      have hm₄_2 : (m₄ / I.1.1) / I.1.1 < I.2 * I.2 :=
        Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hm₄_1)
      have hk : 0 < I.2 := by by_contra h; simp [Nat.eq_zero_of_not_pos h] at hm₄_2
      let i : Fin I.2 :=
        ⟨((m₄ / I.1.1) / I.1.1) / I.2, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hm₄_2)⟩
      let j : Fin I.2 := ⟨((m₄ / I.1.1) / I.1.1) % I.2, Nat.mod_lt _ hk⟩
      let u : Fin I.1.1 := ⟨(m₄ / I.1.1) % I.1.1, Nat.mod_lt _ hn⟩
      let v : Fin I.1.1 := ⟨m₄ % I.1.1, Nat.mod_lt _ hn⟩
      have hfalse : (decide (i.1 ≠ j.1) &&
          (SimpleGraph.encodeFinGraph I.1).getD (u.1 * I.1.1 + v.1) false) = false := by
        rw [encodeFinGraph_getD_entry I.1 u v]
        let _ := Classical.decRel I.1.2.Adj
        rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
        by_cases hij : i ≠ j
        · right; exact fun hadj ↦ h5_adj ⟨hij, hadj⟩
        · left; exact fun hne ↦ hij (fun h ↦ hne (congrArg Fin.val h))
      change 0 = if (decide (i.1 ≠ j.1) &&
        (SimpleGraph.encodeFinGraph I.1).getD (u.1 * I.1.1 + v.1) false) = true then _ else 0
      rw [hfalse]; rfl

/-! ### Section 2: Polynomial-Time Reduction and Theorem 1 ($\mathrm{W}[1]$-Hardness) -/

private lemma computableInPolyTime_indepSetToIQPDecision_multiTape :
    Turing.MultiTapeTM.ComputableInPolyTime indepSetToIQPDecision
      (Turing.MultiTapeTM.encPair encFinGraph Turing.MultiTapeTM.encUnary) encIQPDecision := by
  let enc0 := Turing.MultiTapeTM.encPair encFinGraph Turing.MultiTapeTM.encUnary
  let enc1 := Turing.MultiTapeTM.encPair enc0 Turing.MultiTapeTM.encUnary
  let enc2 := Turing.MultiTapeTM.encPair enc1 Turing.MultiTapeTM.encUnary
  have hbits0 : Turing.MultiTapeTM.ComputableInPolyTime
      (fun I : IndependentSetInstance ↦ SimpleGraph.encodeFinGraph I.1)
      enc0 Turing.MultiTapeTM.encBits :=
    Turing.MultiTapeTM.ComputableInPolyTime.encoding_comp mtFst
  have hlen0 : Turing.MultiTapeTM.ComputableInPolyTime
      (fun I : IndependentSetInstance ↦ (SimpleGraph.encodeFinGraph I.1).length)
      enc0 Turing.MultiTapeTM.encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.length_bits_comp hbits0
  have hfind_n : Turing.MultiTapeTM.ComputableInPolyTime
      (fun I : IndependentSetInstance ↦
        (List.range ((SimpleGraph.encodeFinGraph I.1).length + 1)).find?
          (fun i ↦ i * i == (SimpleGraph.encodeFinGraph I.1).length))
      enc0 (Turing.MultiTapeTM.encOption Turing.MultiTapeTM.encUnary) :=
    Turing.MultiTapeTM.ComputableInPolyTime.findWithInput
      (Turing.MultiTapeTM.ComputableInPolyTime.unary_range'
        (Turing.MultiTapeTM.ComputableInPolyTime.unary_succ.comp hlen0))
      (Turing.MultiTapeTM.ComputableInPolyTime.unary_beq
        (Turing.MultiTapeTM.ComputableInPolyTime.unary_mul' mtSnd mtSnd)
        (hlen0.comp mtFst))
  have hn0_unary : Turing.MultiTapeTM.ComputableInPolyTime
      (fun I : IndependentSetInstance ↦ I.1.1) enc0 Turing.MultiTapeTM.encUnary := by
    refine (Turing.MultiTapeTM.ComputableInPolyTime.optionGetDWithInput hfind_n
      (mtConst 0)).of_enc_eq fun I ↦ congrArg Turing.MultiTapeTM.encUnary ?_
    have hlen_sq : (SimpleGraph.encodeFinGraph I.1).length = I.1.1 * I.1.1 := by simp
    have hn_le : I.1.1 ≤ I.1.1 * I.1.1 := by
      cases h : I.1.1 with
      | zero => simp
      | succ m => exact Nat.le_mul_self (m + 1)
    have hmem : I.1.1 ∈ List.range ((SimpleGraph.encodeFinGraph I.1).length + 1) := by
      rw [List.mem_range, hlen_sq]; omega
    have hpred : (I.1.1 * I.1.1 == (SimpleGraph.encodeFinGraph I.1).length) = true := by
      simp [hlen_sq]
    have huniq : ∀ j ∈ List.range ((SimpleGraph.encodeFinGraph I.1).length + 1),
        (j * j == (SimpleGraph.encodeFinGraph I.1).length) = true → j = I.1.1 := by
      intro j _ hj
      simp only [beq_iff_eq, hlen_sq] at hj
      nlinarith
    cases hres : (List.range ((SimpleGraph.encodeFinGraph I.1).length + 1)).find?
        (fun i ↦ i * i == (SimpleGraph.encodeFinGraph I.1).length) with
    | none =>
      exfalso
      exact absurd hpred (List.find?_eq_none.mp hres _ hmem)
    | some j =>
      simp only [Option.getD_some]
      exact (huniq j (List.mem_of_find?_eq_some hres)
        (by simpa using List.find?_some hres)).symm
  have hk0_unary : Turing.MultiTapeTM.ComputableInPolyTime
      (fun I : IndependentSetInstance ↦ I.2) enc0 Turing.MultiTapeTM.encUnary := mtSnd
  have hn0 : Turing.MultiTapeTM.ComputableInPolyTime
      (fun I : IndependentSetInstance ↦ I.1.1) enc0 Turing.MultiTapeTM.encNat :=
    Turing.MultiTapeTM.ComputableInPolyTime.unary_to_binary.comp hn0_unary
  have hk0 : Turing.MultiTapeTM.ComputableInPolyTime
      (fun I : IndependentSetInstance ↦ I.2) enc0 Turing.MultiTapeTM.encNat :=
    Turing.MultiTapeTM.ComputableInPolyTime.unary_to_binary.comp hk0_unary
  have hnumVars0_unary : Turing.MultiTapeTM.ComputableInPolyTime
      (fun I : IndependentSetInstance ↦ 2 * I.2) enc0 Turing.MultiTapeTM.encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.unary_mul' (mtConst 2) hk0_unary
  have hnumCons0_unary : Turing.MultiTapeTM.ComputableInPolyTime
      (fun I : IndependentSetInstance ↦ indepSetIQPNumConstraints I.1.1 I.2)
      enc0 Turing.MultiTapeTM.encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.unary_add'
      (Turing.MultiTapeTM.ComputableInPolyTime.unary_add'
        (Turing.MultiTapeTM.ComputableInPolyTime.unary_add'
          hnumVars0_unary
          (Turing.MultiTapeTM.ComputableInPolyTime.unary_mul' hk0_unary hn0_unary))
        (Turing.MultiTapeTM.ComputableInPolyTime.unary_mul'
          (Turing.MultiTapeTM.ComputableInPolyTime.unary_mul' hk0_unary hk0_unary) hn0_unary))
      (Turing.MultiTapeTM.ComputableInPolyTime.unary_mul'
        (Turing.MultiTapeTM.ComputableInPolyTime.unary_mul'
          (Turing.MultiTapeTM.ComputableInPolyTime.unary_mul' hk0_unary hk0_unary) hn0_unary)
        hn0_unary)
  have hnumVars0 : Turing.MultiTapeTM.ComputableInPolyTime
      (fun I : IndependentSetInstance ↦ 2 * I.2) enc0 Turing.MultiTapeTM.encNat :=
    Turing.MultiTapeTM.ComputableInPolyTime.unary_to_binary.comp hnumVars0_unary
  have hnumCons0 : Turing.MultiTapeTM.ComputableInPolyTime
      (fun I : IndependentSetInstance ↦ indepSetIQPNumConstraints I.1.1 I.2)
      enc0 Turing.MultiTapeTM.encNat :=
    Turing.MultiTapeTM.ComputableInPolyTime.unary_to_binary.comp hnumCons0_unary
  have htokVars := mtToken (mtConst true) hnumVars0
  have htokCons := mtToken (mtConst true) hnumCons0
  have htokD := mtToken (mtConst (encA := enc0) true) (mtConst 0)
  -- Q matrix tokens on enc2 = (I, i), j
  have hk2 : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : (IndependentSetInstance × ℕ) × ℕ ↦ q.1.1.2)
      enc2 Turing.MultiTapeTM.encNat :=
    hk0.comp (mtFst.comp mtFst)
  have hi2 : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : (IndependentSetInstance × ℕ) × ℕ ↦ q.1.2)
      enc2 Turing.MultiTapeTM.encNat :=
    Turing.MultiTapeTM.ComputableInPolyTime.unary_to_binary.comp (mtSnd.comp mtFst)
  have hj2 : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : (IndependentSetInstance × ℕ) × ℕ ↦ q.2)
      enc2 Turing.MultiTapeTM.encNat :=
    Turing.MultiTapeTM.ComputableInPolyTime.unary_to_binary.comp mtSnd
  have hQcond := mtAnd (mtEq hi2 hj2) (mtLt hi2 hk2)
  have hQtok := mtToken (mtNot hQcond)
    (Turing.MultiTapeTM.ComputableInPolyTime.ite hQcond
      (mtConst 1) (mtConst 0))
  have hQrow := mtFlatMap (hnumVars0_unary.comp (mtFst (encB := Turing.MultiTapeTM.encUnary))) hQtok
  have hQall := mtFlatMap hnumVars0_unary hQrow
  -- c vector tokens on enc1 = (I, i)
  have hk1 : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : IndependentSetInstance × ℕ ↦ p.1.2) enc1 Turing.MultiTapeTM.encNat :=
    hk0.comp mtFst
  have hi1 : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : IndependentSetInstance × ℕ ↦ p.2) enc1 Turing.MultiTapeTM.encNat :=
    Turing.MultiTapeTM.ComputableInPolyTime.unary_to_binary.comp mtSnd
  have hctok := mtToken (mtConst (encA := enc1) true)
    (Turing.MultiTapeTM.ComputableInPolyTime.ite (mtLt hi1 hk1)
      (mtConst 0) (mtConst 1))
  have hcall := mtFlatMap hnumVars0_unary hctok
  -- A matrix tokens on enc2 = (I, r), col
  have hn2 : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : (IndependentSetInstance × ℕ) × ℕ ↦ q.1.1.1.1)
      enc2 Turing.MultiTapeTM.encNat :=
    hn0.comp (mtFst.comp mtFst)
  have hbits2 : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : (IndependentSetInstance × ℕ) × ℕ ↦ SimpleGraph.encodeFinGraph q.1.1.1)
      enc2 Turing.MultiTapeTM.encBits :=
    hbits0.comp (mtFst.comp mtFst)
  let hr2 := hi2
  let hcol2 := hj2
  let h2k2 := mtMul (mtConst 2) hk2
  let hkn2 := mtMul hk2 hn2
  let hk2n2 := mtMul (mtMul hk2 hk2) hn2
  let hbd2_2 := mtAdd h2k2 hkn2
  let hbd3_2 := mtAdd hbd2_2 hk2n2
  let hm2 := mtSub hr2 h2k2
  let hi_b3 := mtDiv hm2 hn2
  let hu_b3 := mtMod hm2 hn2
  let hm3 := mtSub hr2 hbd2_2
  let hi_b4 := mtDiv (mtDiv hm3 hn2) hk2
  let hj_b4 := mtMod (mtDiv hm3 hn2) hk2
  let hw_b4 := mtMod hm3 hn2
  let hm4 := mtSub hr2 hbd3_2
  let hi_b5 := mtDiv (mtDiv (mtDiv hm4 hn2) hn2) hk2
  let hj_b5 := mtMod (mtDiv (mtDiv hm4 hn2) hn2) hk2
  let hu_b5 := mtMod (mtDiv hm4 hn2) hn2
  let hv_b5 := mtMod hm4 hn2
  let hadj_b5 := mtGetD hbits2 (mtAdd (mtMul hu_b5 hn2) hv_b5)
  have hAsign : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : (IndependentSetInstance × ℕ) × ℕ ↦ rawASign q.1.1 q.1.2 q.2)
      enc2 Turing.MultiTapeTM.encBool :=
    (Turing.MultiTapeTM.ComputableInPolyTime.ite (mtLt hr2 hk2) (mtNot (mtEq hcol2 hr2))
      (Turing.MultiTapeTM.ComputableInPolyTime.ite (mtLt hr2 h2k2)
        (mtConst true)
        (Turing.MultiTapeTM.ComputableInPolyTime.ite (mtLt hr2 hbd2_2)
          (mtNot (mtEq hcol2 (mtAdd hk2 hi_b3)))
          (Turing.MultiTapeTM.ComputableInPolyTime.ite (mtLt hr2 hbd3_2)
            (mtNot (mtAnd (mtNot (mtEq hi_b4 hj_b4))
              (mtOr (mtEq hcol2 (mtAdd hk2 hi_b4)) (mtEq hcol2 (mtAdd hk2 hj_b4)))))
            (mtNot (mtAnd (mtAnd (mtNot (mtEq hi_b5 hj_b5)) hadj_b5)
              (mtOr (mtEq hcol2 (mtAdd hk2 hi_b5)) (mtEq hcol2 (mtAdd hk2 hj_b5))))))))).of_enc_eq
      fun q ↦ congrArg Turing.MultiTapeTM.encBool <| by
        dsimp only [rawASign]
        by_cases h1 : q.1.2 < q.1.1.2
        · simp [h1]
        · by_cases h2 : q.1.2 < 2 * q.1.1.2
          · simp [h1, h2]
          · by_cases h3 : q.1.2 < 2 * q.1.1.2 + q.1.1.2 * q.1.1.1.1
            · simp [h1, h2, h3]
            · by_cases h4 :
                q.1.2 < 2 * q.1.1.2 + q.1.1.2 * q.1.1.1.1 + q.1.1.2 * q.1.1.2 * q.1.1.1.1 <;>
                simp [h1, h2, h3, h4]
  have hAabs : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : (IndependentSetInstance × ℕ) × ℕ ↦ rawAAbs q.1.1 q.1.2 q.2)
      enc2 Turing.MultiTapeTM.encNat :=
    (Turing.MultiTapeTM.ComputableInPolyTime.ite (mtLt hr2 hk2)
      (Turing.MultiTapeTM.ComputableInPolyTime.ite (mtEq hcol2 hr2)
        (mtConst 1) (mtConst 0))
      (Turing.MultiTapeTM.ComputableInPolyTime.ite (mtLt hr2 h2k2)
        (Turing.MultiTapeTM.ComputableInPolyTime.ite (mtEq hcol2 (mtSub hr2 hk2))
          (mtConst 1) (mtConst 0))
        (Turing.MultiTapeTM.ComputableInPolyTime.ite (mtLt hr2 hbd2_2)
          (Turing.MultiTapeTM.ComputableInPolyTime.ite (mtEq hcol2 hi_b3)
            (mtAdd (mtMul (mtConst 2)
              (mtAdd hu_b3 (mtConst 1)))
              (mtConst 1))
            (Turing.MultiTapeTM.ComputableInPolyTime.ite (mtEq hcol2 (mtAdd hk2 hi_b3))
              (mtConst 1) (mtConst 0)))
          (Turing.MultiTapeTM.ComputableInPolyTime.ite (mtLt hr2 hbd3_2)
            (Turing.MultiTapeTM.ComputableInPolyTime.ite (mtNot (mtEq hi_b4 hj_b4))
              (Turing.MultiTapeTM.ComputableInPolyTime.ite
                (mtOr (mtEq hcol2 hi_b4) (mtEq hcol2 hj_b4))
                (mtMul (mtConst 2)
                  (mtAdd hw_b4 (mtConst 1)))
                (Turing.MultiTapeTM.ComputableInPolyTime.ite
                  (mtOr (mtEq hcol2 (mtAdd hk2 hi_b4)) (mtEq hcol2 (mtAdd hk2 hj_b4)))
                  (mtConst 1) (mtConst 0)))
              (mtConst 0))
            (Turing.MultiTapeTM.ComputableInPolyTime.ite
              (mtAnd (mtNot (mtEq hi_b5 hj_b5)) hadj_b5)
              (Turing.MultiTapeTM.ComputableInPolyTime.ite (mtEq hcol2 hi_b5)
                (mtMul (mtConst 2)
                  (mtAdd hu_b5 (mtConst 1)))
                (Turing.MultiTapeTM.ComputableInPolyTime.ite (mtEq hcol2 hj_b5)
                  (mtMul (mtConst 2)
                    (mtAdd hv_b5 (mtConst 1)))
                  (Turing.MultiTapeTM.ComputableInPolyTime.ite
                    (mtOr (mtEq hcol2 (mtAdd hk2 hi_b5)) (mtEq hcol2 (mtAdd hk2 hj_b5)))
                    (mtConst 1) (mtConst 0))))
              (mtConst 0)))))).of_enc_eq
      fun q ↦ congrArg Turing.MultiTapeTM.encNat <| by
        dsimp only [rawAAbs]
        by_cases h1 : q.1.2 < q.1.1.2
        · simp [h1]
        · by_cases h2 : q.1.2 < 2 * q.1.1.2
          · simp [h1, h2]
          · by_cases h3 : q.1.2 < 2 * q.1.1.2 + q.1.1.2 * q.1.1.1.1
            · simp [h1, h2, h3]
            · by_cases h4 :
                q.1.2 < 2 * q.1.1.2 + q.1.1.2 * q.1.1.1.1 + q.1.1.2 * q.1.1.2 * q.1.1.1.1 <;>
                simp [h1, h2, h3, h4]
  have hAtok := mtToken hAsign hAabs
  have hArow := mtFlatMap (hnumVars0_unary.comp (mtFst (encB := Turing.MultiTapeTM.encUnary))) hAtok
  have hAall := mtFlatMap hnumCons0_unary hArow
  -- b vector tokens on enc1 = (I, r)
  have hn1 : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : IndependentSetInstance × ℕ ↦ p.1.1.1) enc1 Turing.MultiTapeTM.encNat :=
    hn0.comp mtFst
  have hbits1 : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : IndependentSetInstance × ℕ ↦ SimpleGraph.encodeFinGraph p.1.1)
      enc1 Turing.MultiTapeTM.encBits :=
    hbits0.comp mtFst
  let hr1 := hi1
  let h2k1 := mtMul (mtConst 2) hk1
  let hkn1 := mtMul hk1 hn1
  let hk2n1 := mtMul (mtMul hk1 hk1) hn1
  let hbd2_1 := mtAdd h2k1 hkn1
  let hbd3_1 := mtAdd hbd2_1 hk2n1
  let hu_b3_1 := mtMod (mtSub hr1 h2k1) hn1
  let hm3_1 := mtSub hr1 hbd2_1
  let hi_b4_1 := mtDiv (mtDiv hm3_1 hn1) hk1
  let hj_b4_1 := mtMod (mtDiv hm3_1 hn1) hk1
  let hw_b4_1 := mtMod hm3_1 hn1
  let hm4_1 := mtSub hr1 hbd3_1
  let hi_b5_1 := mtDiv (mtDiv (mtDiv hm4_1 hn1) hn1) hk1
  let hj_b5_1 := mtMod (mtDiv (mtDiv hm4_1 hn1) hn1) hk1
  let hu_b5_1 := mtMod (mtDiv hm4_1 hn1) hn1
  let hv_b5_1 := mtMod hm4_1 hn1
  let hadj_b5_1 := mtGetD hbits1 (mtAdd (mtMul hu_b5_1 hn1) hv_b5_1)
  have hBsign : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : IndependentSetInstance × ℕ ↦ !decide (p.2 < p.1.2))
      enc1 Turing.MultiTapeTM.encBool :=
    mtNot (mtLt hr1 hk1)
  have hBabs : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : IndependentSetInstance × ℕ ↦ rawBAbs p.1 p.2)
      enc1 Turing.MultiTapeTM.encNat :=
    (Turing.MultiTapeTM.ComputableInPolyTime.ite (mtLt hr1 hk1)
      (mtConst 1)
      (Turing.MultiTapeTM.ComputableInPolyTime.ite (mtLt hr1 h2k1) hn1
        (Turing.MultiTapeTM.ComputableInPolyTime.ite (mtLt hr1 hbd2_1)
          (mtMul (mtAdd hu_b3_1 (mtConst 1))
            (mtAdd hu_b3_1 (mtConst 2)))
          (Turing.MultiTapeTM.ComputableInPolyTime.ite (mtLt hr1 hbd3_1)
            (Turing.MultiTapeTM.ComputableInPolyTime.ite (mtNot (mtEq hi_b4_1 hj_b4_1))
              (mtSub (mtMul (mtMul (mtConst 2)
                (mtAdd hw_b4_1 (mtConst 1)))
                (mtAdd hw_b4_1 (mtConst 1)))
                (mtConst 1))
              (mtConst 0))
            (Turing.MultiTapeTM.ComputableInPolyTime.ite
              (mtAnd (mtNot (mtEq hi_b5_1 hj_b5_1)) hadj_b5_1)
              (mtSub
                (mtAdd
                  (mtMul (mtAdd hv_b5_1 (mtConst 1))
                    (mtAdd hv_b5_1 (mtConst 1)))
                  (mtMul (mtAdd hu_b5_1 (mtConst 1))
                    (mtAdd hu_b5_1 (mtConst 1))))
                (mtConst 1))
              (mtConst 0)))))).of_enc_eq
      fun p ↦ congrArg Turing.MultiTapeTM.encNat <| by
        dsimp only [rawBAbs]
        by_cases h1 : p.2 < p.1.2
        · simp [h1]
        · by_cases h2 : p.2 < 2 * p.1.2
          · simp [h1, h2]
          · by_cases h3 : p.2 < 2 * p.1.2 + p.1.2 * p.1.1.1
            · simp [h1, h2, h3]
            · by_cases h4 :
                p.2 < 2 * p.1.2 + p.1.2 * p.1.1.1 + p.1.2 * p.1.2 * p.1.1.1 <;>
                simp [h1, h2, h3, h4]
  have hBtok := mtToken hBsign hBabs
  have hBall := mtFlatMap hnumCons0_unary hBtok
  have hall := mtApp (mtApp (mtApp (mtApp (mtApp (mtApp htokVars htokCons) htokD) hQall) hcall)
    hAall) hBall
  refine hall.of_enc_eq fun I ↦ ?_
  change encodeIQPDecision (indepSetToIQPDecision I) = _
  rw [encodeIQPDecision_def]
  refine congr_arg₂ (· ++ ·) (congr_arg₂ (· ++ ·) (congr_arg₂ (· ++ ·)
    (congr_arg₂ (· ++ ·) (congr_arg₂ (· ++ ·) (congr_arg₂ (· ++ ·) ?_ ?_) ?_) ?_) ?_) ?_) ?_
  · exact encodeIntToken_eq_of_sign_natAbs ((2 * I.2 : ℕ) : ℤ) true (2 * I.2)
      (decide_eq_true (Nat.cast_nonneg (2 * I.2))) (Int.natAbs_natCast _)
  · exact encodeIntToken_eq_of_sign_natAbs
      ((indepSetIQPNumConstraints I.1.1 I.2 : ℕ) : ℤ) true
      (indepSetIQPNumConstraints I.1.1 I.2)
      (decide_eq_true (Nat.cast_nonneg (indepSetIQPNumConstraints I.1.1 I.2)))
      (Int.natAbs_natCast _)
  · exact encodeIntToken_eq_of_sign_natAbs (0 : ℤ) true 0 rfl rfl
  · refine flatMap_finRange_eq_range (2 * I.2) _ _ fun i ↦ ?_
    refine flatMap_finRange_eq_range (2 * I.2) _ _ fun j ↦ ?_
    apply encodeIntToken_eq_of_sign_natAbs
    · change decide (0 ≤ (indepSetToIQP I.1.2 I.2).Q i j) = _
      rw [indepSetToIQP_Q]
      dsimp [Matrix.diagonal]
      by_cases hij : i = j
      · subst hij
        by_cases hlt : i.1 < I.2 <;> simp [hlt]
      · have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
        simp [hij, hne]
    · change ((indepSetToIQP I.1.2 I.2).Q i j).natAbs = _
      rw [indepSetToIQP_Q]
      dsimp [Matrix.diagonal]
      by_cases hij : i = j
      · subst hij
        by_cases hlt : i.1 < I.2 <;> simp [hlt]
      · have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
        simp [hij, hne]
  · refine flatMap_finRange_eq_range (2 * I.2) _ _ fun i ↦ ?_
    apply encodeIntToken_eq_of_sign_natAbs
    · change decide (0 ≤ (indepSetToIQP I.1.2 I.2).c i) = true
      rw [indepSetToIQP_c]
      dsimp only
      split_ifs <;> rfl
    · change ((indepSetToIQP I.1.2 I.2).c i).natAbs = _
      rw [indepSetToIQP_c]
      dsimp only
      by_cases hlt : i.1 < I.2 <;> simp [hlt]
  · refine flatMap_finRange_eq_range (indepSetIQPNumConstraints I.1.1 I.2) _ _ fun r ↦ ?_
    refine flatMap_finRange_eq_range (2 * I.2) _ _ fun col ↦ ?_
    exact encodeIntToken_A_eq I r col
  · refine flatMap_finRange_eq_range (indepSetIQPNumConstraints I.1.1 I.2) _ _ fun r ↦ ?_
    exact encodeIntToken_b_eq I r

/-- The reduction `indepSetToIQPDecision` is computable in polynomial time from
`encodeIndependentSet` to `encodeIQPDecision` (`main.tex` lines 145, 307--308). -/
theorem computableInPolyTime_indepSetToIQPDecision :
    ComputableInPolyTime encodeIndependentSet encodeIQPDecision indepSetToIQPDecision :=
  PaperLib.Computability.computableInPolyTime_of_cslib
    computableInPolyTime_indepSetToIQPDecision_multiTape

/-- Polynomial-time many-one (Karp) reduction from `independentSetLanguage` to
`iqpDecisionLanguage`. -/
theorem polyTimeManyOneReducible_independentSet_iqpDecision :
    PolyTimeManyOneReducible encodeIndependentSet encodeIQPDecision
      independentSetLanguage iqpDecisionLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨indepSetToIQPDecision, computableInPolyTime_indepSetToIQPDecision,
      indepSetToIQPDecision_mem_iff⟩

/-- Parameterized reduction from `independentSetLanguage` (parameterized by target independent set
size $k$) to `iqpDecisionLanguage` (parameterized by the number of variables $n_{\mathrm{vars}}$,
with $n_{\mathrm{vars}} = 2k$) (`main.tex` Section 2, lines 138--151, 304--325). -/
theorem parameterizedReduction_independentSet_iqpDecision :
    ParameterizedReduction
      encodeIndependentSet independentSetParam
      encodeIQPDecision IQPDecisionInstance.numVarsParam
      independentSetLanguage iqpDecisionLanguage :=
  ParameterizedReduction.of_polyTime
    indepSetToIQPDecision
    indepSetToIQPDecision_mem_iff
    (g := fun k ↦ 2 * k)
    (Primrec.nat_mul.to_comp.comp (Computable.const 2) Computable.id)
    (fun _ ↦ le_rfl)
    computableInPolyTime_indepSetToIQPDecision

/-- Polynomial-time reduction from `Cslib.Complexity.IndependentSetInstance` (with binary target
size) to `IQPDecisionInstance`. -/
noncomputable def cslibIndepSetToIQPDecision
    (x : Cslib.Complexity.IndependentSetInstance) : IQPDecisionInstance :=
  indepSetToIQPDecision (toFinIndependentSet x)

/-- Membership equivalence for `cslibIndepSetToIQPDecision`. -/
theorem cslibIndepSetToIQPDecision_mem_iff (x : Cslib.Complexity.IndependentSetInstance) :
    x ∈ Cslib.Complexity.IndependentSet ↔
      cslibIndepSetToIQPDecision x ∈ iqpDecisionLanguage :=
  (toFinIndependentSet_mem_iff x).trans (indepSetToIQPDecision_mem_iff (toFinIndependentSet x))

/-- Parameterized FPT-reduction from `Cslib.Complexity.IndependentSet` (binary target size `m`) to
`iqpDecisionLanguage` (parameterized by number of variables $n_{\mathrm{vars}} \le 2m$)
(`main.tex` Section 2, lines 138--151, 304--325). -/
theorem parameterizedReduction_cslibIndependentSet_iqpDecision :
    Cslib.Complexity.FPTReducible
      Cslib.Complexity.encIndependentSetInstance encIQPDecision
      (·.m) IQPDecisionInstance.numVarsParam
      Cslib.Complexity.IndependentSet iqpDecisionLanguage := by
  have hcomp : Turing.MultiTapeTM.ComputableInPolyTime cslibIndepSetToIQPDecision
      Cslib.Complexity.encIndependentSetInstance encIQPDecision :=
    computableInPolyTime_indepSetToIQPDecision_multiTape.comp
      computableInPolyTime_toFinIndependentSet
  refine Cslib.Complexity.FPTReducible.of_computableInPolyTime (h := fun m ↦ 2 * m)
    hcomp (fun x ↦ ?_) cslibIndepSetToIQPDecision_mem_iff
  dsimp only [cslibIndepSetToIQPDecision]
  rw [indepSetToIQPDecision_numVarsParam, independentSetParam_apply]
  exact Nat.mul_le_mul_left 2 (toFinIndependentSet_param_le x)

/-- **Theorem 1** (`main.tex` lines 148--151, 304--325):
Integer Quadratic Programming (`iqpDecisionLanguage`) is $\mathrm{W}[1]$-hard
(`Cslib.Complexity.WHard 1`, via weft-1 bounded-depth circuits `Cslib.Complexity.WCS 1 d`)
parameterized by the number of variables (`IQPDecisionInstance.numVarsParam`). -/
theorem iqpDecisionLanguage_isW1Hard :
    IsW1Hard encIQPDecision IQPDecisionInstance.numVarsParam iqpDecisionLanguage :=
  independentSet_isW1Hard.of_cslibFPTReducible
    parameterizedReduction_cslibIndependentSet_iqpDecision

/-- Under the standard parameterized complexity assumption $\mathrm{W}[1] \ne \mathrm{FPT}$
in `Cslib.Complexity` (`¬ ∀ α enc κ, W 1 enc κ = FPT enc κ`), Integer Quadratic Programming
is not in `Cslib.Complexity.FPT` parameterized by the number of variables
(`main.tex` Abstract line 54 and Section 1 lines 110--111). -/
theorem iqpDecisionLanguage_not_fpt_of_w1_ne_fpt
    (hHyp : ¬ (∀ ⦃α : Type⦄ (enc : α ↪ List Bool) (κ : α → ℕ),
      Cslib.Complexity.W 1 enc κ = Cslib.Complexity.FPT enc κ)) :
    iqpDecisionLanguage ∉
      Cslib.Complexity.FPT encIQPDecision IQPDecisionInstance.numVarsParam :=
  iqpDecisionLanguage_isW1Hard.not_fpt_of_w1_ne_fpt hHyp

/-- Under the standard parameterized complexity assumption
`Cslib.Complexity.IndependentSet ∉ Cslib.Complexity.FPT ...`, Integer Quadratic Programming
is not in `Cslib.Complexity.FPT` parameterized by the number of variables. -/
theorem iqpDecisionLanguage_not_fpt_of_not_fpt_independentSet
    (hHyp : Cslib.Complexity.IndependentSet ∉
      Cslib.Complexity.FPT Cslib.Complexity.encIndependentSetInstance (·.m)) :
    iqpDecisionLanguage ∉
      Cslib.Complexity.FPT encIQPDecision IQPDecisionInstance.numVarsParam :=
  iqpDecisionLanguage_isW1Hard.not_fpt_of_not_fpt_independentSet hHyp

/-- Under the computable-parameter-bound FPT assumption
`¬ IsFPT encodeIndependentSet independentSetParam independentSetLanguage`
(`PaperLib.Computability.ParameterizedComplexity.Basic`),
Integer Quadratic Programming cannot be solved in FPT time $f(n) \cdot |\mathcal{I}|^{O(1)}$
parameterized by the number of variables $n$ (`main.tex` Abstract line 54 and Section 1
lines 110--111). -/
theorem iqpDecisionLanguage_not_isFPT_of_not_isFPT_independentSet
    (hHyp : ¬ IsFPT encodeIndependentSet independentSetParam independentSetLanguage) :
    ¬ IsFPT encodeIQPDecision IQPDecisionInstance.numVarsParam iqpDecisionLanguage :=
  fun hFPT ↦
    hHyp (IsFPT.of_parameterizedReduction parameterizedReduction_independentSet_iqpDecision hFPT)

/-! ### Section 3: Concrete Non-Vacuity Witnesses -/

/-- Concrete yes-instance witness for `indepSetToIQPDecision`: the 3-vertex graph with single edge
`{0, 1}` and target $k = 2$ (`yesWitnessIndependentSet`) maps to a yes-instance of Integer
Quadratic Programming with $2k = 4$ variables and separable concave objective. -/
theorem indepSetToIQPDecision_yesWitness_mem :
    indepSetToIQPDecision yesWitnessIndependentSet ∈ iqpDecisionLanguage ∧
      (indepSetToIQPDecision yesWitnessIndependentSet).numVars = 4 ∧
      (indepSetToIQPDecision yesWitnessIndependentSet).toIQPInstance.IsSeparableConcave :=
  ⟨(indepSetToIQPDecision_mem_iff yesWitnessIndependentSet).mp yesWitnessIndependentSet_mem,
   rfl,
   indepSetToIQP_isSeparableConcave _ _⟩

/-- Concrete no-instance witness for `indepSetToIQPDecision`: the complete graph $K_2$ with target
$k = 2$ (`noWitnessIndependentSet`) maps to a no-instance of Integer Quadratic Programming with
$2k = 4$ variables. -/
theorem indepSetToIQPDecision_noWitness_not_mem :
    indepSetToIQPDecision noWitnessIndependentSet ∉ iqpDecisionLanguage :=
  fun h ↦
    noWitnessIndependentSet_not_mem
      ((indepSetToIQPDecision_mem_iff noWitnessIndependentSet).mpr h)

end Papers.arxiv_2608_17818
