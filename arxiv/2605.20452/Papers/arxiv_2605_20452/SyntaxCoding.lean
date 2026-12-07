module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franziskus Wiesnet, "On the Limits of
   Recursive Characterizations in the Refined $A$-Translation", arXiv:2605.20452,
   https://arxiv.org/abs/2605.20452. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_20452.Syntax
public import Mathlib.Computability.Primrec.List

/-!
# Gödel Coding and Primitive Recursiveness of Types and Terms

Effective Gödel encodings (`Primcodable`) for finite types `Ty` and locally-nameless System T
terms `Term`, together with primitive recursiveness (`Primrec`) of type and term constructors,
numerals, type inference `Term.typeOf`, and closedness predicates `Term.isClosedAt` and
`Term.isClosed`.

## Main declarations

- `Papers.arxiv_2605_20452.encodableTy`, `prim_decodeTy`, `instPrimcodableTy`,
  `primrec_ty_var`, `primrec_ty_list`, `primrec_ty_arrow`, `primrec_ty_prod`: `Primcodable`
  Gödel numbering and primitive-recursive constructors for finite types `Ty`.
- `Papers.arxiv_2605_20452.encodableTerm`, `prim_decodeTerm`, `instPrimcodableTerm`,
  `primrec_term_fvar`, `primrec_term_bvar`, `primrec_term_pair`, `primrec_term_app`,
  `primrec_term_lam`, `primrec_term_numeral`, `primrec_term_typeOf`, `primrec_term_isClosedAt`,
  `primrec_term_isClosed`: `Primcodable` Gödel numbering and primitive-recursive operations on
  System T terms `Term`.

## Source correspondence

- `ATrans.tex` (`arXiv:2605.20452v3`, Section 2.1, Definitions 2.1
  and 2.3; Section 3.1, Proposition 3.3; Section 3.2, Proposition 3.7).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_20452

/-! ### Auxiliary Primitive-Recursive Combinators -/

private def natBranch {β : Type*} (tag : ℕ) (here rest : β) : β :=
  tag.casesOn here fun _ => rest

@[simp] private lemma natBranch_zero {β : Type*} (here rest : β) :
    natBranch 0 here rest = here := rfl
@[simp] private lemma natBranch_succ {β : Type*} (k : ℕ) (here rest : β) :
    natBranch (k + 1) here rest = rest := rfl

private lemma primrec_natBranch {α β : Type*} [Primcodable α] [Primcodable β]
    {t : α → ℕ} {f g : α → β} (ht : Primrec t) (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => natBranch (t a) (f a) (g a) :=
  Primrec.nat_casesOn ht hf (hg.comp Primrec.fst)

private def optMapCode (c : ℕ) (f : ℕ → ℕ) : ℕ := c.casesOn 0 fun x => (f x).succ
private def optBindCode (c : ℕ) (f : ℕ → ℕ) : ℕ := c.casesOn 0 f

private lemma primrec_optMapCode {α : Type*} [Primcodable α] {c : α → ℕ} {f : α → ℕ → ℕ}
    (hc : Primrec c) (hf : Primrec₂ f) : Primrec fun a => optMapCode (c a) (f a) :=
  Primrec.nat_casesOn hc (Primrec.const 0) (Primrec.succ.comp hf)
private lemma primrec_optBindCode {α : Type*} [Primcodable α] {c : α → ℕ} {f : α → ℕ → ℕ}
    (hc : Primrec c) (hf : Primrec₂ f) : Primrec fun a => optBindCode (c a) (f a) :=
  Primrec.nat_casesOn hc (Primrec.const 0) hf

private lemma nat_strong_rec₁ {σ : Type*} [Primcodable σ] (f : ℕ → σ)
    {step : ℕ → List σ → σ} (hstep : Primrec₂ step)
    (H : ∀ n, step n ((List.range n).map f) = f n) : Primrec f := by
  have hg : Primrec₂ fun (_ : Unit) (l : List σ) => some (step l.length l) :=
    Primrec.option_some.comp (hstep.comp (Primrec.list_length.comp Primrec.snd) Primrec.snd)
  exact (Primrec.nat_strong_rec (fun (_ : Unit) n => f n) hg fun _ n => by
    simp [H n]).comp (Primrec.const ()) Primrec.id

private lemma getD_map_range_zero (f : ℕ → ℕ) {m n : ℕ} (hmn : m < n) :
    ((List.range n).map f).getD m 0 = f m := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hmn]; rfl

private lemma unpair_snd_lt_of_fst_ne_zero {n : ℕ} (h : n.unpair.1 ≠ 0) : n.unpair.2 < n := by
  have hle := Nat.unpair_add_le n; lia

private lemma snd_lt_of_tag_eq {n k : ℕ} (ht : n.unpair.1 = k) (hk : k ≠ 0) : n.unpair.2 < n :=
  unpair_snd_lt_of_fst_ne_zero (ht.symm ▸ hk)
private lemma snd_fst_lt_of_tag_eq {n k : ℕ} (ht : n.unpair.1 = k) (hk : k ≠ 0) :
    n.unpair.2.unpair.1 < n := lt_of_le_of_lt (Nat.unpair_left_le _) (snd_lt_of_tag_eq ht hk)
private lemma snd_snd_lt_of_tag_eq {n k : ℕ} (ht : n.unpair.1 = k) (hk : k ≠ 0) :
    n.unpair.2.unpair.2 < n := lt_of_le_of_lt (Nat.unpair_right_le _) (snd_lt_of_tag_eq ht hk)

private lemma dite_eq_left_of_eq {α : Sort*} {a b : ℕ} (h : a = b) {f : a = b → α}
    {g : ¬ a = b → α} : dite (a = b) f g = f h := dite_eq_left h
private lemma dite_eq_right_of_ne {α : Sort*} {a b : ℕ} (h : a ≠ b) {f : a = b → α}
    {g : ¬ a = b → α} : dite (a = b) f g = g h := dite_eq_right h

private lemma lt_pair_of_pos {tag x : ℕ} (htag : 0 < tag) : x < Nat.pair tag x := by
  have hle := Nat.add_le_pair tag x; lia
private lemma left_lt_pair_of_pos (tag : ℕ) {a b : ℕ} (htag : 0 < tag) :
    a < Nat.pair tag (Nat.pair a b) := lt_of_le_of_lt (Nat.left_le_pair a b) (lt_pair_of_pos htag)
private lemma right_lt_pair_of_pos (tag : ℕ) {a b : ℕ} (htag : 0 < tag) :
    b < Nat.pair tag (Nat.pair a b) := lt_of_le_of_lt (Nat.right_le_pair a b) (lt_pair_of_pos htag)

private lemma primrec_fst_unpair {α : Type*} [Primcodable α] {f : α → ℕ} (hf : Primrec f) :
    Primrec fun a => (f a).unpair.1 := Primrec.fst.comp (Primrec.unpair.comp hf)
private lemma primrec_snd_unpair {α : Type*} [Primcodable α] {f : α → ℕ} (hf : Primrec f) :
    Primrec fun a => (f a).unpair.2 := Primrec.snd.comp (Primrec.unpair.comp hf)
private lemma primrec_tag_sub {α : Type*} [Primcodable α] {f : α → ℕ} (hf : Primrec f) (k : ℕ) :
    Primrec fun a => f a - k := Primrec.nat_sub.comp hf (Primrec.const k)

private def decodePairBin (k arg : ℕ) (prev : List ℕ) : ℕ :=
  optBindCode (prev.getD arg.unpair.1 0) fun c1 =>
    optMapCode (prev.getD arg.unpair.2 0) fun c2 => Nat.pair k (Nat.pair c1 c2)

private lemma primrec_decodePairBin (k : ℕ) :
    Primrec fun p : ℕ × List ℕ => decodePairBin k p.1.unpair.2 p.2 := by
  have harg := primrec_snd_unpair (Primrec.fst : Primrec fun p : ℕ × List ℕ => p.1)
  have hget : Primrec₂ fun (l : List ℕ) (i : ℕ) => l.getD i 0 := Primrec.list_getD 0
  exact primrec_optBindCode (hget.comp Primrec.snd (primrec_fst_unpair harg))
    (Primrec.to₂ (primrec_optMapCode
      (hget.comp (Primrec.snd.comp Primrec.fst) ((primrec_snd_unpair harg).comp Primrec.fst))
      (Primrec.to₂ (Primrec₂.natPair.comp (Primrec.const k)
        (Primrec₂.natPair.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)))))

private lemma primrec_encodePairBin {α β γ : Type*} [Primcodable α] [Primcodable β]
    [Primcodable γ] {f : α → β → γ} (k : ℕ)
    (hf : ∀ a b,
      Encodable.encode (f a b) = Nat.pair k (Nat.pair (Encodable.encode a) (Encodable.encode b))) :
    Primrec₂ f :=
  Primrec₂.encode_iff.1 ((Primrec₂.natPair.comp (Primrec.const k)
    (Primrec₂.natPair.comp (Primrec.encode.comp Primrec.fst)
      (Primrec.encode.comp Primrec.snd))).of_eq fun p => (hf p.1 p.2).symm).to₂

/-! ### Gödel Coding of Finite Types (`Ty`) -/

private def encodeTy : Ty → ℕ
  | .var n => Nat.pair 0 n
  | .bool => Nat.pair 1 0
  | .nat => Nat.pair 2 0
  | .list τ => Nat.pair 3 (encodeTy τ)
  | .arrow τ ρ => Nat.pair 4 (Nat.pair (encodeTy τ) (encodeTy ρ))
  | .prod τ ρ => Nat.pair 5 (Nat.pair (encodeTy τ) (encodeTy ρ))

private def decodeTy : ℕ → Option Ty
  | n =>
    let tag := n.unpair.1
    let arg := n.unpair.2
    if h3 : tag = 3 then
      have _ := snd_lt_of_tag_eq h3 (by decide)
      (decodeTy arg).map .list
    else if h4 : tag = 4 then
      have _ := snd_fst_lt_of_tag_eq h4 (by decide)
      have _ := snd_snd_lt_of_tag_eq h4 (by decide)
      (decodeTy arg.unpair.1).bind fun τ => (decodeTy arg.unpair.2).map fun ρ => .arrow τ ρ
    else if h5 : tag = 5 then
      have _ := snd_fst_lt_of_tag_eq h5 (by decide)
      have _ := snd_snd_lt_of_tag_eq h5 (by decide)
      (decodeTy arg.unpair.1).bind fun τ => (decodeTy arg.unpair.2).map fun ρ => .prod τ ρ
    else if tag = 0 then some (.var arg)
    else if tag = 1 then if arg = 0 then some .bool else none
    else if tag = 2 then if arg = 0 then some .nat else none
    else none
termination_by n => n

private lemma decodeTy_encodeTy (τ : Ty) : decodeTy (encodeTy τ) = some τ := by
  induction τ <;> rw [decodeTy] <;> simp [encodeTy, *]

/-- Canonical `Encodable` witness for `Ty`. -/
@[instance_reducible]
def encodableTy : Encodable Ty := ⟨encodeTy, decodeTy, decodeTy_encodeTy⟩

private def decodeTyCode (n : ℕ) : ℕ :=
  @Encodable.encode _ (@Option.encodable _ encodableTy) (decodeTy n)

private def decodeTyCodeStep (n : ℕ) (prev : List ℕ) : ℕ :=
  let tag := n.unpair.1
  let arg := n.unpair.2
  natBranch tag (Nat.pair 0 arg).succ <|
  natBranch (tag - 1) (if arg = 0 then (Nat.pair 1 0).succ else 0) <|
  natBranch (tag - 2) (if arg = 0 then (Nat.pair 2 0).succ else 0) <|
  natBranch (tag - 3) (optMapCode (prev.getD arg 0) (Nat.pair 3)) <|
  natBranch (tag - 4) (decodePairBin 4 arg prev) <|
  natBranch (tag - 5) (decodePairBin 5 arg prev) 0

private lemma decodeTyCodeStep_eq (n : ℕ) :
    decodeTyCodeStep n ((List.range n).map decodeTyCode) = decodeTyCode n := by
  dsimp only [decodeTyCode, decodeTyCodeStep, decodePairBin]
  rw [decodeTy]
  by_cases h3 : n.unpair.1 = 3
  · rw [dite_eq_left_of_eq h3, h3]
    simp only [natBranch_succ, natBranch_zero, Nat.reduceSubDiff,
      getD_map_range_zero decodeTyCode (snd_lt_of_tag_eq h3 (by decide)), decodeTyCode]
    cases decodeTy n.unpair.2 <;> rfl
  rw [dite_eq_right_of_ne h3]
  by_cases h4 : n.unpair.1 = 4
  · rw [dite_eq_left_of_eq h4, h4]
    simp only [natBranch_succ, natBranch_zero, Nat.reduceSubDiff,
      getD_map_range_zero decodeTyCode (snd_fst_lt_of_tag_eq h4 (by decide)),
      getD_map_range_zero decodeTyCode (snd_snd_lt_of_tag_eq h4 (by decide)), decodeTyCode]
    cases decodeTy n.unpair.2.unpair.1 <;> cases decodeTy n.unpair.2.unpair.2 <;> rfl
  rw [dite_eq_right_of_ne h4]
  by_cases h5 : n.unpair.1 = 5
  · rw [dite_eq_left_of_eq h5, h5]
    simp only [natBranch_succ, natBranch_zero, Nat.reduceSubDiff,
      getD_map_range_zero decodeTyCode (snd_fst_lt_of_tag_eq h5 (by decide)),
      getD_map_range_zero decodeTyCode (snd_snd_lt_of_tag_eq h5 (by decide)), decodeTyCode]
    cases decodeTy n.unpair.2.unpair.1 <;> cases decodeTy n.unpair.2.unpair.2 <;> rfl
  rw [dite_eq_right_of_ne h5]
  rcases htag : n.unpair.1 with _ | _ | _ | _ | _ | _ | k
  · simp [Encodable.encode, encodeTy]
  · by_cases harg : n.unpair.2 = 0 <;> simp [harg, Encodable.encode, encodeTy]
  · by_cases harg : n.unpair.2 = 0 <;> simp [harg, Encodable.encode, encodeTy]
  · exact absurd htag h3
  · exact absurd htag h4
  · exact absurd htag h5
  · simp

private lemma primrec_decodeTyCode : Primrec decodeTyCode := by
  refine nat_strong_rec₁ decodeTyCode ?_ decodeTyCodeStep_eq
  have htag := primrec_fst_unpair (Primrec.fst : Primrec fun p : ℕ × List ℕ => p.1)
  have harg := primrec_snd_unpair (Primrec.fst : Primrec fun p : ℕ × List ℕ => p.1)
  have hget : Primrec₂ fun (l : List ℕ) (i : ℕ) => l.getD i 0 := Primrec.list_getD 0
  exact primrec_natBranch htag
    (Primrec.succ.comp (Primrec₂.natPair.comp (Primrec.const 0) harg)) <|
    primrec_natBranch (primrec_tag_sub htag 1)
      (Primrec.ite (Primrec.eq.comp harg (Primrec.const 0))
        (Primrec.const (Nat.pair 1 0).succ) (Primrec.const 0)) <|
    primrec_natBranch (primrec_tag_sub htag 2)
      (Primrec.ite (Primrec.eq.comp harg (Primrec.const 0))
        (Primrec.const (Nat.pair 2 0).succ) (Primrec.const 0)) <|
    primrec_natBranch (primrec_tag_sub htag 3)
      (primrec_optMapCode (hget.comp Primrec.snd harg)
        (Primrec.to₂ (Primrec₂.natPair.comp (Primrec.const 3) Primrec.snd))) <|
    primrec_natBranch (primrec_tag_sub htag 4) (primrec_decodePairBin 4) <|
    primrec_natBranch (primrec_tag_sub htag 5) (primrec_decodePairBin 5) (Primrec.const 0)

/-- Primitive recursiveness of `Ty` decoding. -/
lemma prim_decodeTy :
    Nat.Primrec fun n =>
      @Encodable.encode _ (@Option.encodable _ encodableTy) (@Encodable.decode Ty encodableTy n) :=
  Primrec.nat_iff.1 primrec_decodeTyCode

/-- Effective `Primcodable` Gödel numbering for finite types `Ty`. -/
@[instance_reducible]
instance instPrimcodableTy : Primcodable Ty where
  toEncodable := encodableTy
  prim := prim_decodeTy

/-- `Ty.var` is primitive recursive. -/
theorem primrec_ty_var : Primrec Ty.var :=
  Primrec.encode_iff.1 (Primrec₂.natPair.comp (Primrec.const 0) Primrec.id)
/-- `Ty.list` is primitive recursive. -/
theorem primrec_ty_list : Primrec Ty.list :=
  Primrec.encode_iff.1 (Primrec₂.natPair.comp (Primrec.const 3) Primrec.encode)
/-- `Ty.arrow` is primitive recursive. -/
theorem primrec_ty_arrow : Primrec₂ Ty.arrow := primrec_encodePairBin 4 fun _ _ => rfl
/-- `Ty.prod` is primitive recursive. -/
theorem primrec_ty_prod : Primrec₂ Ty.prod := primrec_encodePairBin 5 fun _ _ => rfl

/-! ### Gödel Coding of Locally-Nameless System T Terms (`Term`) -/

private def encodeTerm : Term → ℕ
  | .fvar x τ => Nat.pair 0 (Nat.pair x (Encodable.encode τ))
  | .bvar i τ => Nat.pair 1 (Nat.pair i (Encodable.encode τ))
  | .pair t s => Nat.pair 2 (Nat.pair (encodeTerm t) (encodeTerm s))
  | .tt => Nat.pair 3 0
  | .ff => Nat.pair 4 0
  | .zero => Nat.pair 5 0
  | .succ => Nat.pair 6 0
  | .nil τ => Nat.pair 7 (Encodable.encode τ)
  | .cons τ => Nat.pair 8 (Encodable.encode τ)
  | .split ρ σ τ =>
    Nat.pair 9 (Nat.pair (Encodable.encode ρ) (Nat.pair (Encodable.encode σ) (Encodable.encode τ)))
  | .cases τ => Nat.pair 10 (Encodable.encode τ)
  | .recNat τ => Nat.pair 11 (Encodable.encode τ)
  | .recList ρ τ => Nat.pair 12 (Nat.pair (Encodable.encode ρ) (Encodable.encode τ))
  | .app t s => Nat.pair 13 (Nat.pair (encodeTerm t) (encodeTerm s))
  | .lam τ body => Nat.pair 14 (Nat.pair (Encodable.encode τ) (encodeTerm body))

private def decodeTerm : ℕ → Option Term
  | n =>
    let tag := n.unpair.1
    let arg := n.unpair.2
    if h2 : tag = 2 then
      have _ := snd_fst_lt_of_tag_eq h2 (by decide)
      have _ := snd_snd_lt_of_tag_eq h2 (by decide)
      (decodeTerm arg.unpair.1).bind fun t => (decodeTerm arg.unpair.2).map fun s => .pair t s
    else if h13 : tag = 13 then
      have _ := snd_fst_lt_of_tag_eq h13 (by decide)
      have _ := snd_snd_lt_of_tag_eq h13 (by decide)
      (decodeTerm arg.unpair.1).bind fun t => (decodeTerm arg.unpair.2).map fun s => .app t s
    else if h14 : tag = 14 then
      have _ := snd_snd_lt_of_tag_eq h14 (by decide)
      (Encodable.decode arg.unpair.1).bind fun τ =>
        (decodeTerm arg.unpair.2).map fun body => .lam τ body
    else if tag = 0 then (Encodable.decode arg.unpair.2).map fun τ => .fvar arg.unpair.1 τ
    else if tag = 1 then (Encodable.decode arg.unpair.2).map fun τ => .bvar arg.unpair.1 τ
    else if tag = 3 then if arg = 0 then some .tt else none
    else if tag = 4 then if arg = 0 then some .ff else none
    else if tag = 5 then if arg = 0 then some .zero else none
    else if tag = 6 then if arg = 0 then some .succ else none
    else if tag = 7 then (Encodable.decode arg).map .nil
    else if tag = 8 then (Encodable.decode arg).map .cons
    else if tag = 9 then
      (Encodable.decode arg.unpair.1).bind fun ρ =>
        (Encodable.decode arg.unpair.2.unpair.1).bind fun σ =>
          (Encodable.decode arg.unpair.2.unpair.2).map fun τ => .split ρ σ τ
    else if tag = 10 then (Encodable.decode arg).map .cases
    else if tag = 11 then (Encodable.decode arg).map .recNat
    else if tag = 12 then
      (Encodable.decode arg.unpair.1).bind fun ρ =>
        (Encodable.decode arg.unpair.2).map fun τ => .recList ρ τ
    else none
termination_by n => n

private lemma decodeTerm_encodeTerm (t : Term) : decodeTerm (encodeTerm t) = some t := by
  induction t <;> rw [decodeTerm] <;> simp [encodeTerm, Encodable.encodek, *]

/-- Canonical `Encodable` witness for `Term`. -/
@[instance_reducible]
def encodableTerm : Encodable Term := ⟨encodeTerm, decodeTerm, decodeTerm_encodeTerm⟩

private def decodeTermCode (n : ℕ) : ℕ :=
  @Encodable.encode _ (@Option.encodable _ encodableTerm) (decodeTerm n)

private def decodeTermCodeStep (n : ℕ) (prev : List ℕ) : ℕ :=
  let tag := n.unpair.1
  let arg := n.unpair.2
  let decTy (c : ℕ) : ℕ := Encodable.encode (@Encodable.decode Ty _ c)
  let null (k : ℕ) : ℕ := if arg = 0 then (Nat.pair k 0).succ else 0
  natBranch tag (optMapCode (decTy arg.unpair.2) fun cτ => Nat.pair 0 (Nat.pair arg.unpair.1 cτ)) <|
  natBranch (tag - 1)
    (optMapCode (decTy arg.unpair.2) fun cτ => Nat.pair 1 (Nat.pair arg.unpair.1 cτ)) <|
  natBranch (tag - 2) (decodePairBin 2 arg prev) <|
  natBranch (tag - 3) (null 3) <| natBranch (tag - 4) (null 4) <|
  natBranch (tag - 5) (null 5) <| natBranch (tag - 6) (null 6) <|
  natBranch (tag - 7) (optMapCode (decTy arg) (Nat.pair 7)) <|
  natBranch (tag - 8) (optMapCode (decTy arg) (Nat.pair 8)) <|
  natBranch (tag - 9)
    (optBindCode (decTy arg.unpair.1) fun cρ =>
      optBindCode (decTy arg.unpair.2.unpair.1) fun cσ =>
        optMapCode (decTy arg.unpair.2.unpair.2) fun cτ =>
          Nat.pair 9 (Nat.pair cρ (Nat.pair cσ cτ))) <|
  natBranch (tag - 10) (optMapCode (decTy arg) (Nat.pair 10)) <|
  natBranch (tag - 11) (optMapCode (decTy arg) (Nat.pair 11)) <|
  natBranch (tag - 12)
    (optBindCode (decTy arg.unpair.1) fun cρ =>
      optMapCode (decTy arg.unpair.2) fun cτ => Nat.pair 12 (Nat.pair cρ cτ)) <|
  natBranch (tag - 13) (decodePairBin 13 arg prev) <|
  natBranch (tag - 14)
    (optBindCode (decTy arg.unpair.1) fun cτ =>
      optMapCode (prev.getD arg.unpair.2 0) fun cb => Nat.pair 14 (Nat.pair cτ cb)) 0

private lemma decodeTermCodeStep_eq (n : ℕ) :
    decodeTermCodeStep n ((List.range n).map decodeTermCode) = decodeTermCode n := by
  dsimp only [decodeTermCode, decodeTermCodeStep, decodePairBin]
  rw [decodeTerm]
  by_cases h2 : n.unpair.1 = 2
  · rw [dite_eq_left_of_eq h2, h2]
    simp only [natBranch_succ, natBranch_zero, Nat.reduceSubDiff,
      getD_map_range_zero decodeTermCode (snd_fst_lt_of_tag_eq h2 (by decide)),
      getD_map_range_zero decodeTermCode (snd_snd_lt_of_tag_eq h2 (by decide)), decodeTermCode]
    cases decodeTerm n.unpair.2.unpair.1 <;> cases decodeTerm n.unpair.2.unpair.2 <;> rfl
  rw [dite_eq_right_of_ne h2]
  by_cases h13 : n.unpair.1 = 13
  · rw [dite_eq_left_of_eq h13, h13]
    simp only [natBranch_succ, natBranch_zero, Nat.reduceSubDiff,
      getD_map_range_zero decodeTermCode (snd_fst_lt_of_tag_eq h13 (by decide)),
      getD_map_range_zero decodeTermCode (snd_snd_lt_of_tag_eq h13 (by decide)), decodeTermCode]
    cases decodeTerm n.unpair.2.unpair.1 <;> cases decodeTerm n.unpair.2.unpair.2 <;> rfl
  rw [dite_eq_right_of_ne h13]
  by_cases h14 : n.unpair.1 = 14
  · rw [dite_eq_left_of_eq h14, h14]
    simp only [natBranch_succ, natBranch_zero, Nat.reduceSubDiff,
      getD_map_range_zero decodeTermCode (snd_snd_lt_of_tag_eq h14 (by decide)), decodeTermCode]
    cases (Encodable.decode n.unpair.2.unpair.1 : Option Ty) <;>
      cases decodeTerm n.unpair.2.unpair.2 <;> rfl
  rw [dite_eq_right_of_ne h14]
  rcases htag : n.unpair.1 with
    _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
  · simp only [natBranch_zero]; cases (Encodable.decode n.unpair.2.unpair.2 : Option Ty) <;> rfl
  · simp only [natBranch_succ, natBranch_zero, Nat.reduceSubDiff]
    cases (Encodable.decode n.unpair.2.unpair.2 : Option Ty) <;> rfl
  · exact absurd htag h2
  · by_cases harg : n.unpair.2 = 0 <;> simp [harg, Encodable.encode, encodeTerm]
  · by_cases harg : n.unpair.2 = 0 <;> simp [harg, Encodable.encode, encodeTerm]
  · by_cases harg : n.unpair.2 = 0 <;> simp [harg, Encodable.encode, encodeTerm]
  · by_cases harg : n.unpair.2 = 0 <;> simp [harg, Encodable.encode, encodeTerm]
  · simp only [natBranch_succ, natBranch_zero, Nat.reduceSubDiff]
    cases (Encodable.decode n.unpair.2 : Option Ty) <;> rfl
  · simp only [natBranch_succ, natBranch_zero, Nat.reduceSubDiff]
    cases (Encodable.decode n.unpair.2 : Option Ty) <;> rfl
  · simp only [natBranch_succ, natBranch_zero, Nat.reduceSubDiff]
    cases (Encodable.decode n.unpair.2.unpair.1 : Option Ty) <;>
      cases (Encodable.decode n.unpair.2.unpair.2.unpair.1 : Option Ty) <;>
      cases (Encodable.decode n.unpair.2.unpair.2.unpair.2 : Option Ty) <;> rfl
  · simp only [natBranch_succ, natBranch_zero, Nat.reduceSubDiff]
    cases (Encodable.decode n.unpair.2 : Option Ty) <;> rfl
  · simp only [natBranch_succ, natBranch_zero, Nat.reduceSubDiff]
    cases (Encodable.decode n.unpair.2 : Option Ty) <;> rfl
  · simp only [natBranch_succ, natBranch_zero, Nat.reduceSubDiff]
    cases (Encodable.decode n.unpair.2.unpair.1 : Option Ty) <;>
      cases (Encodable.decode n.unpair.2.unpair.2 : Option Ty) <;> rfl
  · exact absurd htag h13
  · exact absurd htag h14
  · simp

private lemma primrec_decodeTermCode : Primrec decodeTermCode := by
  refine nat_strong_rec₁ decodeTermCode ?_ decodeTermCodeStep_eq
  have htag := primrec_fst_unpair (Primrec.fst : Primrec fun p : ℕ × List ℕ => p.1)
  have harg := primrec_snd_unpair (Primrec.fst : Primrec fun p : ℕ × List ℕ => p.1)
  have harg1 := primrec_fst_unpair harg
  have harg2 := primrec_snd_unpair harg
  have hget : Primrec₂ fun (l : List ℕ) (i : ℕ) => l.getD i 0 := Primrec.list_getD 0
  have hdecTy : Primrec fun c : ℕ => Encodable.encode (@Encodable.decode Ty _ c) := Primrec.encdec
  let mkVar (k : ℕ) := primrec_optMapCode (hdecTy.comp harg2)
    (Primrec.to₂ (Primrec₂.natPair.comp (Primrec.const k)
      (Primrec₂.natPair.comp (harg1.comp Primrec.fst) Primrec.snd)))
  let mkTy1 (k : ℕ) := primrec_optMapCode (hdecTy.comp harg)
    (Primrec.to₂ (Primrec₂.natPair.comp (Primrec.const k) Primrec.snd))
  let mkNull (k : ℕ) := Primrec.ite (Primrec.eq.comp harg (Primrec.const 0))
    (Primrec.const (Nat.pair k 0).succ) (Primrec.const 0)
  let hb9 := primrec_optBindCode (hdecTy.comp harg1)
    (Primrec.to₂ (primrec_optBindCode (hdecTy.comp ((primrec_fst_unpair harg2).comp Primrec.fst))
      (Primrec.to₂ (primrec_optMapCode
        (hdecTy.comp ((primrec_snd_unpair harg2).comp (Primrec.fst.comp Primrec.fst)))
        (Primrec.to₂ (Primrec₂.natPair.comp (Primrec.const 9)
          (Primrec₂.natPair.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
            (Primrec₂.natPair.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))))))))
  let hb12 := primrec_optBindCode (hdecTy.comp harg1)
    (Primrec.to₂ (primrec_optMapCode (hdecTy.comp (harg2.comp Primrec.fst))
      (Primrec.to₂ (Primrec₂.natPair.comp (Primrec.const 12)
        (Primrec₂.natPair.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)))))
  let hb14 := primrec_optBindCode (hdecTy.comp harg1)
    (Primrec.to₂ (primrec_optMapCode
      (hget.comp (Primrec.snd.comp Primrec.fst) (harg2.comp Primrec.fst))
      (Primrec.to₂ (Primrec₂.natPair.comp (Primrec.const 14)
        (Primrec₂.natPair.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)))))
  let br (k : ℕ) {f g : ℕ × List ℕ → ℕ} (hf : Primrec f) (hg : Primrec g) :=
    primrec_natBranch (primrec_tag_sub htag k) hf hg
  exact primrec_natBranch htag (mkVar 0) <| br 1 (mkVar 1) <| br 2 (primrec_decodePairBin 2) <|
    br 3 (mkNull 3) <| br 4 (mkNull 4) <| br 5 (mkNull 5) <| br 6 (mkNull 6) <|
    br 7 (mkTy1 7) <| br 8 (mkTy1 8) <| br 9 hb9 <| br 10 (mkTy1 10) <|
    br 11 (mkTy1 11) <| br 12 hb12 <| br 13 (primrec_decodePairBin 13) <|
    br 14 hb14 (Primrec.const 0)

/-- Primitive recursiveness of `Term` decoding. -/
lemma prim_decodeTerm :
    Nat.Primrec fun n =>
      @Encodable.encode _ (@Option.encodable _ encodableTerm)
        (@Encodable.decode Term encodableTerm n) :=
  Primrec.nat_iff.1 primrec_decodeTermCode

/-- Effective `Primcodable` Gödel numbering for System T terms `Term`. -/
@[instance_reducible]
instance instPrimcodableTerm : Primcodable Term where
  toEncodable := encodableTerm
  prim := prim_decodeTerm

/-- `Term.fvar` is primitive recursive. -/
theorem primrec_term_fvar : Primrec₂ Term.fvar :=
  Primrec₂.encode_iff.1 (Primrec₂.natPair.comp (Primrec.const 0)
    (Primrec₂.natPair.comp Primrec.fst (Primrec.encode.comp Primrec.snd))).to₂
/-- `Term.bvar` is primitive recursive. -/
theorem primrec_term_bvar : Primrec₂ Term.bvar :=
  Primrec₂.encode_iff.1 (Primrec₂.natPair.comp (Primrec.const 1)
    (Primrec₂.natPair.comp Primrec.fst (Primrec.encode.comp Primrec.snd))).to₂
/-- `Term.pair` is primitive recursive. -/
theorem primrec_term_pair : Primrec₂ Term.pair := primrec_encodePairBin 2 fun _ _ => rfl
/-- `Term.nil` is primitive recursive. -/
theorem primrec_term_nil : Primrec Term.nil :=
  Primrec.encode_iff.1 (Primrec₂.natPair.comp (Primrec.const 7) Primrec.encode)
/-- `Term.cons` is primitive recursive. -/
theorem primrec_term_cons : Primrec Term.cons :=
  Primrec.encode_iff.1 (Primrec₂.natPair.comp (Primrec.const 8) Primrec.encode)
/-- `Term.split` is primitive recursive. -/
theorem primrec_term_split : Primrec fun p : Ty × Ty × Ty => Term.split p.1 p.2.1 p.2.2 :=
  Primrec.encode_iff.1 (Primrec₂.natPair.comp (Primrec.const 9)
    (Primrec₂.natPair.comp (Primrec.encode.comp Primrec.fst)
      (Primrec₂.natPair.comp (Primrec.encode.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.encode.comp (Primrec.snd.comp Primrec.snd)))))
/-- `Term.cases` is primitive recursive. -/
theorem primrec_term_cases : Primrec Term.cases :=
  Primrec.encode_iff.1 (Primrec₂.natPair.comp (Primrec.const 10) Primrec.encode)
/-- `Term.recNat` is primitive recursive. -/
theorem primrec_term_recNat : Primrec Term.recNat :=
  Primrec.encode_iff.1 (Primrec₂.natPair.comp (Primrec.const 11) Primrec.encode)
/-- `Term.recList` is primitive recursive. -/
theorem primrec_term_recList : Primrec₂ Term.recList := primrec_encodePairBin 12 fun _ _ => rfl
/-- `Term.app` is primitive recursive. -/
theorem primrec_term_app : Primrec₂ Term.app := primrec_encodePairBin 13 fun _ _ => rfl
/-- `Term.lam` is primitive recursive. -/
theorem primrec_term_lam : Primrec₂ Term.lam := primrec_encodePairBin 14 fun _ _ => rfl

/-- `Term.numeral` is primitive recursive. -/
theorem primrec_term_numeral : Primrec Term.numeral :=
  (Primrec.nat_rec₁ Term.zero
    (Primrec.to₂ (primrec_term_app.comp (Primrec.const Term.succ) Primrec.snd))).of_eq fun n => by
    induction n with
    | zero => simp
    | succ n ih => simp [Term.numeral_succ, ih]

private lemma primrec_subPairList {α β : Type*} [Primcodable α] [Primcodable β]
    {c₁ c₂ : α → ℕ} {g : α → Term → β} (hc₁ : Primrec c₁) (hc₂ : Primrec c₂) (hg : Primrec₂ g) :
    Primrec fun a =>
      ((Encodable.decode (α := Term) (c₁ a)).bind fun t =>
        (Encodable.decode (α := Term) (c₂ a)).map fun s => [g a t, g a s]).getD [] :=
  Primrec.option_getD_default.comp
    (Primrec.option_bind (Primrec.decode.comp hc₁)
      (Primrec.to₂ (Primrec.option_map (Primrec.decode.comp (hc₂.comp Primrec.fst))
        (Primrec.to₂ (Primrec.list_cons.comp
          (hg.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst))
          (Primrec.list_cons.comp
            (hg.comp (Primrec.fst.comp Primrec.fst) Primrec.snd) (Primrec.const [])))))))

private lemma primrec_subSingleList {α β : Type*} [Primcodable α] [Primcodable β]
    {c : α → ℕ} {g : α → Term → β} (hc : Primrec c) (hg : Primrec₂ g) :
    Primrec fun a =>
      ((Encodable.decode (α := Term) (c a)).map fun s => [g a s]).getD [] :=
  Primrec.option_getD_default.comp
    (Primrec.option_map (Primrec.decode.comp hc)
      (Primrec.to₂ (Primrec.list_cons.comp hg (Primrec.const []))))

/-- Immediate subterms of a System T term `t`. -/
@[expose] def termSubterms : Term → List Term
  | .pair t s => [t, s]
  | .app t s => [t, s]
  | .lam _ body => [body]
  | _ => []

/-- Every immediate subterm has strictly smaller Gödel code than the parent term. -/
lemma termSubterms_encode_lt (t : Term) :
    ∀ s ∈ termSubterms t, Encodable.encode s < Encodable.encode t := by
  intro s hs
  cases t <;> simp only [termSubterms, List.mem_cons, List.not_mem_nil, or_false] at hs
  · rcases hs with rfl | rfl
    · exact left_lt_pair_of_pos 2 (by decide)
    · exact right_lt_pair_of_pos 2 (by decide)
  · rcases hs with rfl | rfl
    · exact left_lt_pair_of_pos 13 (by decide)
    · exact right_lt_pair_of_pos 13 (by decide)
  · subst hs; exact right_lt_pair_of_pos 14 (by decide)

/-- `termSubterms` is primitive recursive. -/
lemma primrec_termSubterms : Primrec termSubterms := by
  have hcode : Primrec (Encodable.encode (α := Term)) := Primrec.encode
  have htag := primrec_fst_unpair hcode
  have harg := primrec_snd_unpair hcode
  have hsub : Primrec₂ fun (_ : Term) (u : Term) => u := Primrec.snd
  have hpair2 := primrec_subPairList (primrec_fst_unpair harg) (primrec_snd_unpair harg) hsub
  have hlam1 := primrec_subSingleList (primrec_snd_unpair harg) hsub
  have h := Primrec.ite (Primrec.eq.comp htag (Primrec.const 2)) hpair2
    (Primrec.ite (Primrec.eq.comp htag (Primrec.const 13)) hpair2
      (Primrec.ite (Primrec.eq.comp htag (Primrec.const 14)) hlam1 (Primrec.const [])))
  refine h.of_eq fun t => ?_
  have hdecTerm : ∀ u : Term, Encodable.decode (encodeTerm u) = some u := Encodable.encodek
  cases t <;> simp [termSubterms, Encodable.encode, encodeTerm, hdecTerm]

/-- Structural pattern-matching eliminator on `Term`. -/
@[expose] def termCases {α : Type*} (fFVar fBVar : ℕ → Ty → α) (fPair : Term → Term → α)
    (fTt fFf fZero fSucc : α) (fNil fCons : Ty → α) (fSplit : Ty → Ty → Ty → α)
    (fCases fRecNat : Ty → α) (fRecList : Ty → Ty → α) (fApp : Term → Term → α)
    (fLam : Ty → Term → α) : Term → α
  | .fvar x τ => fFVar x τ | .bvar i τ => fBVar i τ | .pair t s => fPair t s
  | .tt => fTt | .ff => fFf | .zero => fZero | .succ => fSucc | .nil τ => fNil τ
  | .cons τ => fCons τ | .split ρ σ τ => fSplit ρ σ τ | .cases τ => fCases τ
  | .recNat τ => fRecNat τ | .recList ρ τ => fRecList ρ τ | .app t s => fApp t s
  | .lam τ b => fLam τ b

private lemma primrec_decElimTerm₁ {γ β σ : Type*} [Primcodable γ] [Primcodable β] [Primcodable σ]
    {c : γ → ℕ} {d : γ → σ} {f : γ → β → σ} (hc : Primrec c) (hd : Primrec d)
    (hf : Primrec₂ f) : Primrec fun x =>
      Option.casesOn (motive := fun _ => σ) (@Encodable.decode β _ (c x)) (d x) (f x) :=
  Primrec.option_casesOn (Primrec.decode.comp hc) hd hf

private lemma primrec_decElimTerm₂ {γ β δ σ : Type*} [Primcodable γ] [Primcodable β]
    [Primcodable δ] [Primcodable σ] {c₁ c₂ : γ → ℕ} {d : γ → σ} {f : γ → β → δ → σ}
    (hc₁ : Primrec c₁) (hc₂ : Primrec c₂) (hd : Primrec d)
    (hf : Primrec fun p : (γ × β) × δ => f p.1.1 p.1.2 p.2) : Primrec fun x =>
      Option.casesOn (motive := fun _ => σ) (@Encodable.decode β _ (c₁ x)) (d x) fun b =>
        Option.casesOn (motive := fun _ => σ) (@Encodable.decode δ _ (c₂ x)) (d x) fun g =>
          f x b g :=
  primrec_decElimTerm₁ hc₁ hd
    (Primrec.to₂ (primrec_decElimTerm₁ (hc₂.comp Primrec.fst) (hd.comp Primrec.fst)
      (Primrec.to₂ hf)))

private lemma primrec_decElimTerm₃ {γ α β δ σ : Type*} [Primcodable γ] [Primcodable α]
    [Primcodable β] [Primcodable δ] [Primcodable σ] {c₁ c₂ c₃ : γ → ℕ} {d : γ → σ}
    {f : γ → α → β → δ → σ} (hc₁ : Primrec c₁) (hc₂ : Primrec c₂) (hc₃ : Primrec c₃)
    (hd : Primrec d) (hf : Primrec fun p : ((γ × α) × β) × δ => f p.1.1.1 p.1.1.2 p.1.2 p.2) :
    Primrec fun x =>
      Option.casesOn (motive := fun _ => σ) (@Encodable.decode α _ (c₁ x)) (d x) fun a =>
        Option.casesOn (motive := fun _ => σ) (@Encodable.decode β _ (c₂ x)) (d x) fun b =>
          Option.casesOn (motive := fun _ => σ) (@Encodable.decode δ _ (c₃ x)) (d x) fun g =>
            f x a b g :=
  primrec_decElimTerm₂ hc₁ hc₂ hd
    (primrec_decElimTerm₁ (hc₃.comp (Primrec.fst.comp Primrec.fst))
      (hd.comp (Primrec.fst.comp Primrec.fst)) (Primrec.to₂ hf))

/-- Primitive recursiveness combinator for structural pattern matching via `termCases`. -/
lemma primrec_termCases {γ α : Type*} [Primcodable γ] [Primcodable α]
    {fFVar fBVar : γ → ℕ → Ty → α} {fPair : γ → Term → Term → α}
    {fTt fFf fZero fSucc : γ → α} {fNil fCons : γ → Ty → α} {fSplit : γ → Ty → Ty → Ty → α}
    {fCases fRecNat : γ → Ty → α} {fRecList : γ → Ty → Ty → α} {fApp : γ → Term → Term → α}
    {fLam : γ → Ty → Term → α} {T : γ → Term}
    (hFVar : Primrec fun p : (γ × ℕ) × Ty => fFVar p.1.1 p.1.2 p.2)
    (hBVar : Primrec fun p : (γ × ℕ) × Ty => fBVar p.1.1 p.1.2 p.2)
    (hPair : Primrec fun p : (γ × Term) × Term => fPair p.1.1 p.1.2 p.2)
    (hTt : Primrec fTt) (hFf : Primrec fFf) (hZero : Primrec fZero) (hSucc : Primrec fSucc)
    (hNil : Primrec₂ fNil) (hCons : Primrec₂ fCons)
    (hSplit : Primrec fun p : ((γ × Ty) × Ty) × Ty => fSplit p.1.1.1 p.1.1.2 p.1.2 p.2)
    (hCases : Primrec₂ fCases) (hRecNat : Primrec₂ fRecNat)
    (hRecList : Primrec fun p : (γ × Ty) × Ty => fRecList p.1.1 p.1.2 p.2)
    (hApp : Primrec fun p : (γ × Term) × Term => fApp p.1.1 p.1.2 p.2)
    (hLam : Primrec fun p : (γ × Ty) × Term => fLam p.1.1 p.1.2 p.2) (hT : Primrec T) :
    Primrec fun x => termCases (fFVar x) (fBVar x) (fPair x) (fTt x) (fFf x) (fZero x)
      (fSucc x) (fNil x) (fCons x) (fSplit x) (fCases x) (fRecNat x) (fRecList x) (fApp x)
      (fLam x) (T x) := by
  have hcode : Primrec fun x : γ => Encodable.encode (T x) := Primrec.encode.comp hT
  have htag := primrec_fst_unpair hcode
  have harg := primrec_snd_unpair hcode
  have harg1 := primrec_fst_unpair harg
  have harg2 := primrec_snd_unpair harg
  have harg21 := primrec_fst_unpair harg2
  have harg22 := primrec_snd_unpair harg2
  let hbVar (fn : γ → ℕ → Ty → α) (hf : Primrec fun p : (γ × ℕ) × Ty => fn p.1.1 p.1.2 p.2) :=
    primrec_decElimTerm₁ harg2 hTt (Primrec.to₂ (hf.comp
      ((Primrec.fst.pair (harg1.comp Primrec.fst)).pair Primrec.snd)))
  let hbSplit := primrec_decElimTerm₃ harg1 harg21 harg22 hTt hSplit
  let br (k : ℕ) {f g : γ → α} (hf : Primrec f) (hg : Primrec g) :=
    primrec_natBranch (primrec_tag_sub htag k) hf hg
  have h := primrec_natBranch htag (hbVar fFVar hFVar) <| br 1 (hbVar fBVar hBVar) <|
    br 2 (primrec_decElimTerm₂ harg1 harg2 hTt hPair) <| br 3 hTt <| br 4 hFf <|
    br 5 hZero <| br 6 hSucc <| br 7 (primrec_decElimTerm₁ harg hTt hNil) <|
    br 8 (primrec_decElimTerm₁ harg hTt hCons) <| br 9 hbSplit <|
    br 10 (primrec_decElimTerm₁ harg hTt hCases) <|
    br 11 (primrec_decElimTerm₁ harg hTt hRecNat) <|
    br 12 (primrec_decElimTerm₂ harg1 harg2 hTt hRecList) <|
    br 13 (primrec_decElimTerm₂ harg1 harg2 hTt hApp) <|
    br 14 (primrec_decElimTerm₂ harg1 harg2 hTt hLam) hTt
  refine h.of_eq fun x => ?_
  have hdt : ∀ t : Term, Encodable.decode (encodeTerm t) = some t := Encodable.encodek
  have hdty : ∀ τ : Ty, Encodable.decode (encodeTy τ) = some τ := Encodable.encodek
  rcases hTx : T x with ⟨n, τ⟩ | ⟨i, τ⟩ | ⟨t, s⟩ | _ | _ | _ | _ | τ | τ | ⟨ρ, σ, τ⟩ |
      τ | τ | ⟨ρ, τ⟩ | ⟨t, s⟩ | ⟨τ, b⟩ <;>
    simp [hTx, Encodable.encode, encodeTerm, hdt, hdty, termCases]

private def matchArrowTy : Option Ty → Option (Ty × Ty)
  | some (.arrow τ ρ) => some (τ, ρ)
  | _ => none

private lemma primrec_matchArrowTy : Primrec matchArrowTy := by
  have hdecTy : Primrec (Encodable.decode (α := Ty)) := Primrec.decode
  have h := Primrec.option_bind (Primrec.id : Primrec (id : Option Ty → Option Ty))
    (Primrec.to₂ (Primrec.ite
      (Primrec.eq.comp (primrec_fst_unpair (Primrec.encode.comp Primrec.snd)) (Primrec.const 4))
      (Primrec.option_bind
        (hdecTy.comp (primrec_fst_unpair (primrec_snd_unpair (Primrec.encode.comp Primrec.snd))))
        (Primrec.to₂ (Primrec.option_map
          (hdecTy.comp (primrec_snd_unpair (primrec_snd_unpair
            (Primrec.encode.comp (Primrec.snd.comp Primrec.fst)))))
          (Primrec.to₂ (Primrec₂.pair.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)))))
      (Primrec.const none)))
  exact h.of_eq fun o => by
    have hdec : ∀ σ : Ty, Encodable.decode (encodeTy σ) = some σ := Encodable.encodek
    cases o with
    | none => rfl
    | some τ => cases τ <;> simp [matchArrowTy, Encodable.encode, encodeTy, hdec]

private def typeOfStep (t : Term) (recVals : List (Option Ty)) : Option (Option Ty) :=
  let tag := (Encodable.encode t).unpair.1
  let arg := (Encodable.encode t).unpair.2
  some <|
    natBranch tag (Encodable.decode arg.unpair.2) <|
    natBranch (tag - 1) (Encodable.decode arg.unpair.2) <|
    natBranch (tag - 2)
      ((recVals.getD 0 none).bind fun τ => (recVals.getD 1 none).map fun ρ => .prod τ ρ) <|
    natBranch (tag - 3) (some .bool) <| natBranch (tag - 4) (some .bool) <|
    natBranch (tag - 5) (some .nat) <| natBranch (tag - 6) (some (.arrow .nat .nat)) <|
    natBranch (tag - 7) ((Encodable.decode arg).map .list) <|
    natBranch (tag - 8)
      ((Encodable.decode arg).map fun τ => .arrow τ (.arrow (.list τ) (.list τ))) <|
    natBranch (tag - 9)
      ((Encodable.decode arg.unpair.1).bind fun ρ =>
        (Encodable.decode arg.unpair.2.unpair.1).bind fun σ =>
          (Encodable.decode arg.unpair.2.unpair.2).map fun τ =>
            .arrow (.prod ρ σ) (.arrow (.arrow ρ (.arrow σ τ)) τ)) <|
    natBranch (tag - 10)
      ((Encodable.decode arg).map fun τ => .arrow .bool (.arrow τ (.arrow τ τ))) <|
    natBranch (tag - 11)
      ((Encodable.decode arg).map fun τ =>
        .arrow .nat (.arrow τ (.arrow (.arrow .nat (.arrow τ τ)) τ))) <|
    natBranch (tag - 12)
      ((Encodable.decode arg.unpair.1).bind fun ρ =>
        (Encodable.decode arg.unpair.2).map fun τ =>
          .arrow (.list ρ) (.arrow τ (.arrow (.arrow ρ (.arrow (.list ρ) (.arrow τ τ))) τ))) <|
    natBranch (tag - 13)
      ((matchArrowTy (recVals.getD 0 none)).bind fun p =>
        (recVals.getD 1 none).bind fun τ' =>
          if p.1 = τ' then some p.2 else none) <|
    natBranch (tag - 14)
      ((Encodable.decode arg.unpair.1).bind fun τ =>
        (recVals.getD 0 none).map fun ρ => .arrow τ ρ) none

private lemma primrec_typeOfStep : Primrec₂ typeOfStep := by
  have hcode : Primrec fun p : Term × List (Option Ty) => Encodable.encode p.1 :=
    Primrec.encode.comp Primrec.fst
  have htag := primrec_fst_unpair hcode
  have harg := primrec_snd_unpair hcode
  have harg1 := primrec_fst_unpair harg
  have harg2 := primrec_snd_unpair harg
  have hdecTy : Primrec (Encodable.decode (α := Ty)) := Primrec.decode
  have hr0 : Primrec fun p : Term × List (Option Ty) => p.2.getD 0 none :=
    (Primrec.list_getD none).comp Primrec.snd (Primrec.const 0)
  have hr1 : Primrec fun p : Term × List (Option Ty) => p.2.getD 1 none :=
    (Primrec.list_getD none).comp Primrec.snd (Primrec.const 1)
  let ar := primrec_ty_arrow
  let ls := primrec_ty_list
  let br (k : ℕ) {f g : Term × List (Option Ty) → Option Ty} (hf : Primrec f) (hg : Primrec g) :=
    primrec_natBranch (primrec_tag_sub htag k) hf hg
  let hb2 := Primrec.option_bind hr0 (Primrec.to₂ (Primrec.option_map (hr1.comp Primrec.fst)
    (Primrec.to₂ (primrec_ty_prod.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))))
  let hb8 := Primrec.option_map (hdecTy.comp harg)
    (Primrec.to₂ (ar.comp Primrec.snd (ar.comp (ls.comp Primrec.snd) (ls.comp Primrec.snd))))
  let hb9 := Primrec.option_bind (hdecTy.comp harg1)
    (Primrec.to₂ (Primrec.option_bind (hdecTy.comp ((primrec_fst_unpair harg2).comp Primrec.fst))
      (Primrec.to₂ (Primrec.option_map
        (hdecTy.comp ((primrec_snd_unpair harg2).comp (Primrec.fst.comp Primrec.fst)))
        (Primrec.to₂ (ar.comp
          (primrec_ty_prod.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
            (Primrec.snd.comp Primrec.fst))
          (ar.comp (ar.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
            (ar.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)) Primrec.snd)))))))
  let hb10 := Primrec.option_map (hdecTy.comp harg)
    (Primrec.to₂ (ar.comp (Primrec.const Ty.bool)
      (ar.comp Primrec.snd (ar.comp Primrec.snd Primrec.snd))))
  let hb11 := Primrec.option_map (hdecTy.comp harg)
    (Primrec.to₂ (ar.comp (Primrec.const Ty.nat) (ar.comp Primrec.snd
      (ar.comp (ar.comp (Primrec.const Ty.nat) (ar.comp Primrec.snd Primrec.snd)) Primrec.snd))))
  let hb12 := Primrec.option_bind (hdecTy.comp harg1)
    (Primrec.to₂ (Primrec.option_map (hdecTy.comp (harg2.comp Primrec.fst))
      (Primrec.to₂ (ar.comp (ls.comp (Primrec.snd.comp Primrec.fst)) (ar.comp Primrec.snd
        (ar.comp (ar.comp (Primrec.snd.comp Primrec.fst)
          (ar.comp (ls.comp (Primrec.snd.comp Primrec.fst)) (ar.comp Primrec.snd Primrec.snd)))
          Primrec.snd))))))
  let hb13 := Primrec.option_bind (primrec_matchArrowTy.comp hr0)
    (Primrec.to₂ (Primrec.option_bind (hr1.comp Primrec.fst)
      (Primrec.to₂ (Primrec.ite
        (Primrec.eq.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)
        (Primrec.option_some.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
        (Primrec.const none)))))
  let hb14 := Primrec.option_bind (hdecTy.comp harg1)
    (Primrec.to₂ (Primrec.option_map (hr0.comp Primrec.fst)
      (Primrec.to₂ (ar.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))))
  let bBool : Primrec fun _ : Term × List (Option Ty) => some Ty.bool :=
    Primrec.const (some Ty.bool)
  exact Primrec.option_some.comp <| primrec_natBranch htag (hdecTy.comp harg2) <|
    br 1 (hdecTy.comp harg2) <| br 2 hb2 <| br 3 bBool <| br 4 bBool <|
    br 5 (Primrec.const (some Ty.nat)) <| br 6 (Primrec.const (some (Ty.arrow Ty.nat Ty.nat))) <|
    br 7 (Primrec.option_map (hdecTy.comp harg) (Primrec.to₂ (ls.comp Primrec.snd))) <|
    br 8 hb8 <| br 9 hb9 <| br 10 hb10 <| br 11 hb11 <| br 12 hb12 <| br 13 hb13 <|
    br 14 hb14 (Primrec.const none)

/-- `Term.typeOf` is primitive recursive. -/
theorem primrec_term_typeOf : Primrec Term.typeOf := by
  refine Primrec.nat_omega_rec' Term.typeOf Primrec.encode primrec_termSubterms primrec_typeOfStep
    termSubterms_encode_lt fun t => ?_
  have hdecTy : ∀ σ : Ty, Encodable.decode (encodeTy σ) = some σ := Encodable.encodek
  cases t with
  | pair t s =>
    simp only [typeOfStep, termSubterms, List.map_cons, List.map_nil, List.getD_cons_zero,
      List.getD_cons_succ, Encodable.encode, encodeTerm, Nat.unpair_pair, natBranch_succ,
      natBranch_zero, Nat.reduceSubDiff, Term.typeOf_pair]
    cases t.typeOf <;> cases s.typeOf <;> rfl
  | app t s =>
    simp only [typeOfStep, termSubterms, List.map_cons, List.map_nil, List.getD_cons_zero,
      List.getD_cons_succ, Encodable.encode, encodeTerm, Nat.unpair_pair, natBranch_succ,
      natBranch_zero, Nat.reduceSubDiff, Term.typeOf_app]
    cases t.typeOf with
    | none => rfl
    | some τ₀ =>
      cases τ₀ with
      | arrow τ ρ => simp only [matchArrowTy, Option.bind_some]; cases s.typeOf <;> rfl
      | _ => rfl
  | lam τ body =>
    simp only [typeOfStep, termSubterms, List.map_cons, List.map_nil, List.getD_cons_zero,
      Encodable.encode, encodeTerm, Nat.unpair_pair, natBranch_succ, natBranch_zero,
      Nat.reduceSubDiff, hdecTy, Option.bind_some, Term.typeOf_lam]
    cases body.typeOf <;> rfl
  | _ => simp [typeOfStep, termSubterms, Encodable.encode, encodeTerm, hdecTy]

private def termClosedSub : ℕ × Term → List (ℕ × Term)
  | (k, .pair t s) => [(k, t), (k, s)]
  | (k, .app t s) => [(k, t), (k, s)]
  | (k, .lam _ body) => [(k + 1, body)]
  | (_, _) => []

private lemma primrec_termClosedSub : Primrec termClosedSub := by
  have hcode : Primrec fun p : ℕ × Term => Encodable.encode p.2 := Primrec.encode.comp Primrec.snd
  have htag := primrec_fst_unpair hcode
  have harg := primrec_snd_unpair hcode
  have hpair2 := primrec_subPairList (primrec_fst_unpair harg) (primrec_snd_unpair harg)
    (Primrec₂.pair.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
  have hlam1 := primrec_subSingleList (primrec_snd_unpair harg)
    (Primrec₂.pair.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd).to₂
  have h := Primrec.ite (Primrec.eq.comp htag (Primrec.const 2)) hpair2
    (Primrec.ite (Primrec.eq.comp htag (Primrec.const 13)) hpair2
      (Primrec.ite (Primrec.eq.comp htag (Primrec.const 14)) hlam1 (Primrec.const [])))
  refine h.of_eq fun ⟨k, t⟩ => ?_
  have hdecTerm : ∀ u : Term, Encodable.decode (encodeTerm u) = some u := Encodable.encodek
  cases t <;> simp [termClosedSub, Encodable.encode, encodeTerm, hdecTerm]

private def termClosedStep (p : ℕ × Term) (recVals : List Bool) : Option Bool :=
  let tag := (Encodable.encode p.2).unpair.1
  let arg := (Encodable.encode p.2).unpair.2
  some <|
    natBranch tag false <| natBranch (tag - 1) (decide (arg.unpair.1 < p.1)) <|
    natBranch (tag - 2) (recVals.getD 0 false && recVals.getD 1 false) <|
    natBranch (tag - 3) true <| natBranch (tag - 4) true <| natBranch (tag - 5) true <|
    natBranch (tag - 6) true <| natBranch (tag - 7) true <| natBranch (tag - 8) true <|
    natBranch (tag - 9) true <| natBranch (tag - 10) true <| natBranch (tag - 11) true <|
    natBranch (tag - 12) true <|
    natBranch (tag - 13) (recVals.getD 0 false && recVals.getD 1 false) <|
    natBranch (tag - 14) (recVals.getD 0 false) false

private lemma primrec_termClosedStep : Primrec₂ termClosedStep := by
  have hcode : Primrec fun q : (ℕ × Term) × List Bool => Encodable.encode q.1.2 :=
    Primrec.encode.comp (Primrec.snd.comp Primrec.fst)
  have htag := primrec_fst_unpair hcode
  have harg := primrec_snd_unpair hcode
  have hr0 : Primrec fun q : (ℕ × Term) × List Bool => q.2.getD 0 false :=
    (Primrec.list_getD false).comp Primrec.snd (Primrec.const 0)
  have hand := Primrec.and.comp hr0 ((Primrec.list_getD false).comp Primrec.snd (Primrec.const 1))
  have ht : Primrec fun _ : (ℕ × Term) × List Bool => true := Primrec.const true
  let br (k : ℕ) {f g : (ℕ × Term) × List Bool → Bool} (hf : Primrec f) (hg : Primrec g) :=
    primrec_natBranch (primrec_tag_sub htag k) hf hg
  refine Primrec.option_some.comp <| primrec_natBranch htag (Primrec.const false) <|
    br 1 (Primrec.nat_lt.decide.comp (primrec_fst_unpair harg) (Primrec.fst.comp Primrec.fst)) <|
    br 2 hand <| br 3 ht <| br 4 ht <| br 5 ht <| br 6 ht <| br 7 ht <| br 8 ht <| br 9 ht <|
    br 10 ht <| br 11 ht <| br 12 ht <| br 13 hand <| br 14 hr0 (Primrec.const false)

/-- `Term.isClosedAt` is primitive recursive in both arguments. -/
theorem primrec_term_isClosedAt : Primrec₂ Term.isClosedAt := by
  refine Primrec.nat_omega_rec' (fun p : ℕ × Term => Term.isClosedAt p.1 p.2)
    (Primrec.encode.comp Primrec.snd) primrec_termClosedSub primrec_termClosedStep ?_ ?_
  · rintro ⟨k, t⟩ ⟨m, s⟩ hm
    refine termSubterms_encode_lt t s ?_
    cases t <;> simp_all [termClosedSub, termSubterms] <;> tauto
  · rintro ⟨k, t⟩; cases t <;> simp [termClosedStep, termClosedSub, Encodable.encode, encodeTerm]

/-- `Term.isClosed` is primitive recursive. -/
theorem primrec_term_isClosed : Primrec Term.isClosed :=
  (primrec_term_isClosedAt.comp (Primrec.const 0) Primrec.id).of_eq fun t =>
    (Term.isClosed_def t).symm

end Papers.arxiv_2605_20452
