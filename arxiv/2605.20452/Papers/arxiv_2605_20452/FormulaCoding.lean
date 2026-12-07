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

public import Papers.arxiv_2605_20452.SyntaxCoding
public import Papers.arxiv_2605_20452.Formula

/-!
# Gödel Coding and Primitive Recursiveness of Formulas

Effective Gödel encoding (`Primcodable`) for formulas `Formula` and the restricted formula
subtypes `ClosedNAForm`, `MAForm`, and `ClosedMAForm`, together with primitive recursiveness
(`Primrec`) of all formula constructors, derived connectives, language predicates (`isNAForm`,
`isMAForm`, `isHAForm`), closedness predicates (`isClosedAt`, `isClosed`), $\bot$-substitution
`substBot`, and the Gödel--Gentzen negative translation `gg`.

## Main declarations

- `Papers.arxiv_2605_20452.encodableFormula`, `Papers.arxiv_2605_20452.prim_decodeFormula`,
  `Papers.arxiv_2605_20452.instPrimcodableFormula`: `Primcodable` Gödel numbering for formulas.
- `Papers.arxiv_2605_20452.primrec_formula_atom`, `Papers.arxiv_2605_20452.primrec_formula_imp`,
  `Papers.arxiv_2605_20452.primrec_formula_and`, `Papers.arxiv_2605_20452.primrec_formula_all`,
  `Papers.arxiv_2605_20452.primrec_formula_or`, `Papers.arxiv_2605_20452.primrec_formula_ex`,
  `Papers.arxiv_2605_20452.primrec_formula_neg`, `Papers.arxiv_2605_20452.primrec_formula_iff`:
  primitive recursiveness of formula constructors and derived connectives.
- `Papers.arxiv_2605_20452.primrec_formula_isNAForm`,
  `Papers.arxiv_2605_20452.primrec_formula_isMAForm`,
  `Papers.arxiv_2605_20452.primrec_formula_isHAForm`,
  `Papers.arxiv_2605_20452.primrec_formula_isClosedAt`,
  `Papers.arxiv_2605_20452.primrec_formula_isClosed`,
  `Papers.arxiv_2605_20452.primrec_formula_substBot`,
  `Papers.arxiv_2605_20452.primrec_formula_gg`: primitive recursiveness of syntactic predicates,
  closedness, $\bot$-substitution, and Gödel--Gentzen translation.
- `Papers.arxiv_2605_20452.ClosedNAForm`, `Papers.arxiv_2605_20452.MAForm`,
  `Papers.arxiv_2605_20452.ClosedMAForm`,
  `Papers.arxiv_2605_20452.instPrimcodableClosedNAForm`,
  `Papers.arxiv_2605_20452.instPrimcodableMAForm`,
  `Papers.arxiv_2605_20452.instPrimcodableClosedMAForm`,
  `Papers.arxiv_2605_20452.primrec_closedNAForm_val`,
  `Papers.arxiv_2605_20452.primrec_maForm_val`,
  `Papers.arxiv_2605_20452.primrec_closedMAForm_val`: `Primcodable` formula subtypes used in the
  undecidability theorems.

## Source correspondence

- `ATrans.tex` (`arXiv:2605.20452v3`, Section 2.1, Definitions 2.5
  and 2.6; Section 2.3, Definition 2.11; Section 3.1, Proposition 3.3; Section 3.2,
  Proposition 3.7).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_20452

/-! ### Auxiliary Primitive-Recursive Combinators -/

private def natBranch {β : Type*} (tag : ℕ) (here rest : β) : β :=
  tag.casesOn here fun _ => rest

@[simp]
private lemma natBranch_zero {β : Type*} (here rest : β) : natBranch 0 here rest = here := rfl

@[simp]
private lemma natBranch_succ {β : Type*} (k : ℕ) (here rest : β) :
    natBranch (k + 1) here rest = rest := rfl

private lemma primrec_natBranch {α β : Type*} [Primcodable α] [Primcodable β]
    {t : α → ℕ} {f g : α → β} (ht : Primrec t) (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => natBranch (t a) (f a) (g a) :=
  Primrec.nat_casesOn ht hf (hg.comp Primrec.fst)

private def optMapCode (c : ℕ) (f : ℕ → ℕ) : ℕ :=
  c.casesOn 0 fun x => (f x).succ

private lemma primrec_optMapCode {α : Type*} [Primcodable α] {c : α → ℕ} {f : α → ℕ → ℕ}
    (hc : Primrec c) (hf : Primrec₂ f) : Primrec fun a => optMapCode (c a) (f a) :=
  Primrec.nat_casesOn hc (Primrec.const 0) (Primrec.succ.comp hf)

private def optBindCode (c : ℕ) (f : ℕ → ℕ) : ℕ :=
  c.casesOn 0 f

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
    n.unpair.2.unpair.1 < n :=
  lt_of_le_of_lt (Nat.unpair_left_le _) (snd_lt_of_tag_eq ht hk)

private lemma snd_snd_lt_of_tag_eq {n k : ℕ} (ht : n.unpair.1 = k) (hk : k ≠ 0) :
    n.unpair.2.unpair.2 < n :=
  lt_of_le_of_lt (Nat.unpair_right_le _) (snd_lt_of_tag_eq ht hk)

private lemma dite_eq_left_of_eq {α : Sort*} {a b : ℕ} (h : a = b) {f : a = b → α}
    {g : ¬ a = b → α} : dite (a = b) f g = f h := dite_eq_left h

private lemma dite_eq_right_of_ne {α : Sort*} {a b : ℕ} (h : a ≠ b) {f : a = b → α}
    {g : ¬ a = b → α} : dite (a = b) f g = g h := dite_eq_right h

private lemma lt_pair_of_pos {tag x : ℕ} (htag : 0 < tag) : x < Nat.pair tag x := by
  have hle := Nat.add_le_pair tag x; lia

private lemma left_lt_pair_of_pos (tag : ℕ) {a b : ℕ} (htag : 0 < tag) :
    a < Nat.pair tag (Nat.pair a b) :=
  lt_of_le_of_lt (Nat.left_le_pair a b) (lt_pair_of_pos htag)

private lemma right_lt_pair_of_pos (tag : ℕ) {a b : ℕ} (htag : 0 < tag) :
    b < Nat.pair tag (Nat.pair a b) :=
  lt_of_le_of_lt (Nat.right_le_pair a b) (lt_pair_of_pos htag)

private lemma primrec_fst_unpair {α : Type*} [Primcodable α] {f : α → ℕ} (hf : Primrec f) :
    Primrec fun a => (f a).unpair.1 :=
  Primrec.fst.comp (Primrec.unpair.comp hf)

private lemma primrec_snd_unpair {α : Type*} [Primcodable α] {f : α → ℕ} (hf : Primrec f) :
    Primrec fun a => (f a).unpair.2 :=
  Primrec.snd.comp (Primrec.unpair.comp hf)

private lemma primrec_tag_sub {α : Type*} [Primcodable α] {f : α → ℕ} (hf : Primrec f) (k : ℕ) :
    Primrec fun a => f a - k :=
  Primrec.nat_sub.comp hf (Primrec.const k)

private lemma primrec_decElim₁ {α β σ : Type*} [Primcodable α] [Primcodable β] [Primcodable σ]
    {c : α → ℕ} {d : α → σ} {f : α → β → σ} (hc : Primrec c) (hd : Primrec d) (hf : Primrec₂ f) :
    Primrec fun a =>
      Option.casesOn (motive := fun _ => σ) (@Encodable.decode β _ (c a)) (d a) (f a) :=
  Primrec.option_casesOn (Primrec.decode.comp hc) hd hf

private lemma primrec_decElim₂ {α β γ σ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    [Primcodable σ] {c₁ c₂ : α → ℕ} {d : α → σ} {f : α → β → γ → σ}
    (hc₁ : Primrec c₁) (hc₂ : Primrec c₂) (hd : Primrec d)
    (hf : Primrec fun p : (α × β) × γ => f p.1.1 p.1.2 p.2) :
    Primrec fun a =>
      Option.casesOn (motive := fun _ => σ) (@Encodable.decode β _ (c₁ a)) (d a) fun b =>
        Option.casesOn (motive := fun _ => σ) (@Encodable.decode γ _ (c₂ a)) (d a) fun g =>
          f a b g :=
  primrec_decElim₁ hc₁ hd
    (Primrec.to₂ (primrec_decElim₁ (hc₂.comp Primrec.fst) (hd.comp Primrec.fst) (Primrec.to₂ hf)))

private lemma primrec_decodePairBin (k : ℕ) :
    Primrec fun p : ℕ × List ℕ =>
      optBindCode (p.2.getD p.1.unpair.2.unpair.1 0) fun c1 =>
        optMapCode (p.2.getD p.1.unpair.2.unpair.2 0) fun c2 => Nat.pair k (Nat.pair c1 c2) := by
  have harg := primrec_snd_unpair (Primrec.fst : Primrec fun p : ℕ × List ℕ => p.1)
  have hget : Primrec₂ fun (l : List ℕ) (i : ℕ) => l.getD i 0 := Primrec.list_getD 0
  exact primrec_optBindCode (hget.comp Primrec.snd (primrec_fst_unpair harg))
    (Primrec.to₂ (primrec_optMapCode
      (hget.comp (Primrec.snd.comp Primrec.fst) ((primrec_snd_unpair harg).comp Primrec.fst))
      (Primrec.to₂ (Primrec₂.natPair.comp (Primrec.const k)
        (Primrec₂.natPair.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)))))

/-! ### Gödel Coding of Formulas (`Formula`) -/

private def encodeFormula : Formula → ℕ
  | .bot => Nat.pair 0 0
  | .atom t => Nat.pair 1 (Encodable.encode t)
  | .imp A B => Nat.pair 2 (Nat.pair (encodeFormula A) (encodeFormula B))
  | .and A B => Nat.pair 3 (Nat.pair (encodeFormula A) (encodeFormula B))
  | .all τ A => Nat.pair 4 (Nat.pair (Encodable.encode τ) (encodeFormula A))
  | .or A B => Nat.pair 5 (Nat.pair (encodeFormula A) (encodeFormula B))
  | .ex τ A => Nat.pair 6 (Nat.pair (Encodable.encode τ) (encodeFormula A))

private def decodeFormula : ℕ → Option Formula
  | n =>
    let tag := n.unpair.1
    let arg := n.unpair.2
    if h2 : tag = 2 then
      have _ := snd_fst_lt_of_tag_eq h2 (by decide)
      have _ := snd_snd_lt_of_tag_eq h2 (by decide)
      (decodeFormula arg.unpair.1).bind fun A => (decodeFormula arg.unpair.2).map fun B => .imp A B
    else if h3 : tag = 3 then
      have _ := snd_fst_lt_of_tag_eq h3 (by decide)
      have _ := snd_snd_lt_of_tag_eq h3 (by decide)
      (decodeFormula arg.unpair.1).bind fun A => (decodeFormula arg.unpair.2).map fun B => .and A B
    else if h4 : tag = 4 then
      have _ := snd_snd_lt_of_tag_eq h4 (by decide)
      (Encodable.decode arg.unpair.1).bind fun τ =>
        (decodeFormula arg.unpair.2).map fun A => .all τ A
    else if h5 : tag = 5 then
      have _ := snd_fst_lt_of_tag_eq h5 (by decide)
      have _ := snd_snd_lt_of_tag_eq h5 (by decide)
      (decodeFormula arg.unpair.1).bind fun A => (decodeFormula arg.unpair.2).map fun B => .or A B
    else if h6 : tag = 6 then
      have _ := snd_snd_lt_of_tag_eq h6 (by decide)
      (Encodable.decode arg.unpair.1).bind fun τ =>
        (decodeFormula arg.unpair.2).map fun A => .ex τ A
    else if tag = 0 then if arg = 0 then some .bot else none
    else if tag = 1 then (Encodable.decode arg).map .atom
    else none
termination_by n => n

private lemma decodeFormula_encodeFormula (A : Formula) :
    decodeFormula (encodeFormula A) = some A := by
  induction A <;> rw [decodeFormula] <;> simp [encodeFormula, Encodable.encodek, *]

/-- Canonical `Encodable` witness for `Formula`. -/
@[instance_reducible]
def encodableFormula : Encodable Formula :=
  ⟨encodeFormula, decodeFormula, decodeFormula_encodeFormula⟩

private def decodeFormulaCode (n : ℕ) : ℕ :=
  @Encodable.encode _ (@Option.encodable _ encodableFormula) (decodeFormula n)

private def decodeFormulaCodeStep (n : ℕ) (prev : List ℕ) : ℕ :=
  let tag := n.unpair.1
  let arg := n.unpair.2
  let decTy (c : ℕ) : ℕ := Encodable.encode (@Encodable.decode Ty _ c)
  let decTerm (c : ℕ) : ℕ := Encodable.encode (@Encodable.decode Term _ c)
  natBranch tag (if arg = 0 then (Nat.pair 0 0).succ else 0) <|
  natBranch (tag - 1) (optMapCode (decTerm arg) (Nat.pair 1)) <|
  natBranch (tag - 2)
    (optBindCode (prev.getD arg.unpair.1 0) fun c1 =>
      optMapCode (prev.getD arg.unpair.2 0) fun c2 => Nat.pair 2 (Nat.pair c1 c2)) <|
  natBranch (tag - 3)
    (optBindCode (prev.getD arg.unpair.1 0) fun c1 =>
      optMapCode (prev.getD arg.unpair.2 0) fun c2 => Nat.pair 3 (Nat.pair c1 c2)) <|
  natBranch (tag - 4)
    (optBindCode (decTy arg.unpair.1) fun cτ =>
      optMapCode (prev.getD arg.unpair.2 0) fun cA => Nat.pair 4 (Nat.pair cτ cA)) <|
  natBranch (tag - 5)
    (optBindCode (prev.getD arg.unpair.1 0) fun c1 =>
      optMapCode (prev.getD arg.unpair.2 0) fun c2 => Nat.pair 5 (Nat.pair c1 c2)) <|
  natBranch (tag - 6)
    (optBindCode (decTy arg.unpair.1) fun cτ =>
      optMapCode (prev.getD arg.unpair.2 0) fun cA => Nat.pair 6 (Nat.pair cτ cA))
    0

private lemma decodeFormulaCodeStep_eq (n : ℕ) :
    decodeFormulaCodeStep n ((List.range n).map decodeFormulaCode) = decodeFormulaCode n := by
  dsimp only [decodeFormulaCode, decodeFormulaCodeStep]
  rw [decodeFormula]
  by_cases h2 : n.unpair.1 = 2
  · rw [dite_eq_left_of_eq h2, h2]
    simp only [natBranch_succ, natBranch_zero, Nat.reduceSubDiff,
      getD_map_range_zero decodeFormulaCode (snd_fst_lt_of_tag_eq h2 (by decide)),
      getD_map_range_zero decodeFormulaCode (snd_snd_lt_of_tag_eq h2 (by decide)),
      decodeFormulaCode]
    cases decodeFormula n.unpair.2.unpair.1 <;> cases decodeFormula n.unpair.2.unpair.2 <;> rfl
  rw [dite_eq_right_of_ne h2]
  by_cases h3 : n.unpair.1 = 3
  · rw [dite_eq_left_of_eq h3, h3]
    simp only [natBranch_succ, natBranch_zero, Nat.reduceSubDiff,
      getD_map_range_zero decodeFormulaCode (snd_fst_lt_of_tag_eq h3 (by decide)),
      getD_map_range_zero decodeFormulaCode (snd_snd_lt_of_tag_eq h3 (by decide)),
      decodeFormulaCode]
    cases decodeFormula n.unpair.2.unpair.1 <;> cases decodeFormula n.unpair.2.unpair.2 <;> rfl
  rw [dite_eq_right_of_ne h3]
  by_cases h4 : n.unpair.1 = 4
  · rw [dite_eq_left_of_eq h4, h4]
    simp only [natBranch_succ, natBranch_zero, Nat.reduceSubDiff,
      getD_map_range_zero decodeFormulaCode (snd_snd_lt_of_tag_eq h4 (by decide)),
      decodeFormulaCode]
    cases (Encodable.decode n.unpair.2.unpair.1 : Option Ty) <;>
      cases decodeFormula n.unpair.2.unpair.2 <;> rfl
  rw [dite_eq_right_of_ne h4]
  by_cases h5 : n.unpair.1 = 5
  · rw [dite_eq_left_of_eq h5, h5]
    simp only [natBranch_succ, natBranch_zero, Nat.reduceSubDiff,
      getD_map_range_zero decodeFormulaCode (snd_fst_lt_of_tag_eq h5 (by decide)),
      getD_map_range_zero decodeFormulaCode (snd_snd_lt_of_tag_eq h5 (by decide)),
      decodeFormulaCode]
    cases decodeFormula n.unpair.2.unpair.1 <;> cases decodeFormula n.unpair.2.unpair.2 <;> rfl
  rw [dite_eq_right_of_ne h5]
  by_cases h6 : n.unpair.1 = 6
  · rw [dite_eq_left_of_eq h6, h6]
    simp only [natBranch_succ, natBranch_zero, Nat.reduceSubDiff,
      getD_map_range_zero decodeFormulaCode (snd_snd_lt_of_tag_eq h6 (by decide)),
      decodeFormulaCode]
    cases (Encodable.decode n.unpair.2.unpair.1 : Option Ty) <;>
      cases decodeFormula n.unpair.2.unpair.2 <;> rfl
  rw [dite_eq_right_of_ne h6]
  rcases htag : n.unpair.1 with _ | _ | _ | _ | _ | _ | _ | k
  · by_cases harg : n.unpair.2 = 0 <;> simp [harg, Encodable.encode, encodeFormula]
  · simp only [natBranch_succ, natBranch_zero, Nat.reduceSubDiff]
    cases (Encodable.decode n.unpair.2 : Option Term) <;> rfl
  · exact absurd htag h2
  · exact absurd htag h3
  · exact absurd htag h4
  · exact absurd htag h5
  · exact absurd htag h6
  · simp

private lemma primrec_decodeFormulaCode : Primrec decodeFormulaCode := by
  refine nat_strong_rec₁ decodeFormulaCode ?_ decodeFormulaCodeStep_eq
  have htag := primrec_fst_unpair (Primrec.fst : Primrec fun p : ℕ × List ℕ => p.1)
  have harg := primrec_snd_unpair (Primrec.fst : Primrec fun p : ℕ × List ℕ => p.1)
  have hget : Primrec₂ fun (l : List ℕ) (i : ℕ) => l.getD i 0 := Primrec.list_getD 0
  have hdecTy : Primrec fun c : ℕ => Encodable.encode (@Encodable.decode Ty _ c) := Primrec.encdec
  have hdecTerm : Primrec fun c : ℕ => Encodable.encode (@Encodable.decode Term _ c) :=
    Primrec.encdec
  let mkQuant (k : ℕ) :=
    primrec_optBindCode (hdecTy.comp (primrec_fst_unpair harg))
      (Primrec.to₂ (primrec_optMapCode (hget.comp (Primrec.snd.comp Primrec.fst)
        ((primrec_snd_unpair harg).comp Primrec.fst))
        (Primrec.to₂ (Primrec₂.natPair.comp (Primrec.const k)
          (Primrec₂.natPair.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)))))
  refine primrec_natBranch htag
    (Primrec.ite (Primrec.eq.comp harg (Primrec.const 0))
      (Primrec.const (Nat.pair 0 0).succ) (Primrec.const 0)) ?_
  refine primrec_natBranch (primrec_tag_sub htag 1)
    (primrec_optMapCode (hdecTerm.comp harg)
      (Primrec.to₂ (Primrec₂.natPair.comp (Primrec.const 1) Primrec.snd))) ?_
  refine primrec_natBranch (primrec_tag_sub htag 2) (primrec_decodePairBin 2) ?_
  refine primrec_natBranch (primrec_tag_sub htag 3) (primrec_decodePairBin 3) ?_
  refine primrec_natBranch (primrec_tag_sub htag 4) (mkQuant 4) ?_
  refine primrec_natBranch (primrec_tag_sub htag 5) (primrec_decodePairBin 5) ?_
  exact primrec_natBranch (primrec_tag_sub htag 6) (mkQuant 6) (Primrec.const 0)

/-- Primitive recursiveness of `Formula` decoding. -/
lemma prim_decodeFormula :
    Nat.Primrec fun n =>
      @Encodable.encode _ (@Option.encodable _ encodableFormula)
        (@Encodable.decode Formula encodableFormula n) :=
  Primrec.nat_iff.1 primrec_decodeFormulaCode

/-- Effective `Primcodable` Gödel numbering for formulas `Formula`. -/
@[instance_reducible]
instance instPrimcodableFormula : Primcodable Formula where
  toEncodable := encodableFormula
  prim := prim_decodeFormula

private lemma primrec_formula_bin {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → β → Formula} (k : ℕ)
    (hf : ∀ a b,
      Encodable.encode (f a b) = Nat.pair k (Nat.pair (Encodable.encode a) (Encodable.encode b))) :
    Primrec₂ f :=
  Primrec₂.encode_iff.1 ((Primrec₂.natPair.comp (Primrec.const k)
    (Primrec₂.natPair.comp (Primrec.encode.comp Primrec.fst)
      (Primrec.encode.comp Primrec.snd))).of_eq fun p => (hf p.1 p.2).symm).to₂

/-- `Formula.atom` is primitive recursive. -/
theorem primrec_formula_atom : Primrec Formula.atom :=
  Primrec.encode_iff.1 (Primrec₂.natPair.comp (Primrec.const 1) Primrec.encode)

/-- `Formula.imp` is primitive recursive. -/
theorem primrec_formula_imp : Primrec₂ Formula.imp :=
  primrec_formula_bin 2 fun _ _ => rfl

/-- `Formula.and` is primitive recursive. -/
theorem primrec_formula_and : Primrec₂ Formula.and :=
  primrec_formula_bin 3 fun _ _ => rfl

/-- `Formula.all` is primitive recursive. -/
theorem primrec_formula_all : Primrec₂ Formula.all :=
  primrec_formula_bin 4 fun _ _ => rfl

/-- `Formula.or` is primitive recursive. -/
theorem primrec_formula_or : Primrec₂ Formula.or :=
  primrec_formula_bin 5 fun _ _ => rfl

/-- `Formula.ex` is primitive recursive. -/
theorem primrec_formula_ex : Primrec₂ Formula.ex :=
  primrec_formula_bin 6 fun _ _ => rfl

/-- Definitional negation `Formula.neg` is primitive recursive. -/
theorem primrec_formula_neg : Primrec Formula.neg :=
  (primrec_formula_imp.comp Primrec.id (Primrec.const Formula.falsehood)).of_eq fun A =>
    (Formula.neg_def A).symm

/-- Definitional bi-implication `Formula.iff` is primitive recursive. -/
theorem primrec_formula_iff : Primrec₂ Formula.iff :=
  (primrec_formula_and.comp
    (primrec_formula_imp.comp Primrec.fst Primrec.snd)
    (primrec_formula_imp.comp Primrec.snd Primrec.fst)).to₂.of_eq fun A B =>
    (Formula.iff_def A B).symm

/-! ### Primitive Recursiveness of Formula Predicates and Translations -/

/-- Structural pattern-matching eliminator on `Formula`. -/
@[expose] def formulaCases {α : Type*} (fBot : α) (fAtom : Term → α)
    (fImp fAnd : Formula → Formula → α) (fAll : Ty → Formula → α)
    (fOr : Formula → Formula → α) (fEx : Ty → Formula → α) : Formula → α
  | .bot => fBot
  | .atom t => fAtom t
  | .imp A B => fImp A B
  | .and A B => fAnd A B
  | .all τ A => fAll τ A
  | .or A B => fOr A B
  | .ex τ A => fEx τ A

/-- Primitive recursiveness combinator for structural pattern matching via `formulaCases`. -/
lemma primrec_formulaCases {γ α : Type*} [Primcodable γ] [Primcodable α]
    {fBot : γ → α} {fAtom : γ → Term → α} {fImp fAnd : γ → Formula → Formula → α}
    {fAll : γ → Ty → Formula → α} {fOr : γ → Formula → Formula → α}
    {fEx : γ → Ty → Formula → α} {F : γ → Formula}
    (hBot : Primrec fBot) (hAtom : Primrec₂ fAtom)
    (hImp : Primrec fun p : (γ × Formula) × Formula => fImp p.1.1 p.1.2 p.2)
    (hAnd : Primrec fun p : (γ × Formula) × Formula => fAnd p.1.1 p.1.2 p.2)
    (hAll : Primrec fun p : (γ × Ty) × Formula => fAll p.1.1 p.1.2 p.2)
    (hOr : Primrec fun p : (γ × Formula) × Formula => fOr p.1.1 p.1.2 p.2)
    (hEx : Primrec fun p : (γ × Ty) × Formula => fEx p.1.1 p.1.2 p.2)
    (hF : Primrec F) :
    Primrec fun x => formulaCases (fBot x) (fAtom x) (fImp x) (fAnd x) (fAll x) (fOr x) (fEx x)
      (F x) := by
  have hcode : Primrec fun x : γ => Encodable.encode (F x) := Primrec.encode.comp hF
  have htag := primrec_fst_unpair hcode
  have harg := primrec_snd_unpair hcode
  have harg1 := primrec_fst_unpair harg
  have harg2 := primrec_snd_unpair harg
  have h :=
    primrec_natBranch htag hBot <|
    primrec_natBranch (primrec_tag_sub htag 1) (primrec_decElim₁ harg hBot hAtom) <|
    primrec_natBranch (primrec_tag_sub htag 2) (primrec_decElim₂ harg1 harg2 hBot hImp) <|
    primrec_natBranch (primrec_tag_sub htag 3) (primrec_decElim₂ harg1 harg2 hBot hAnd) <|
    primrec_natBranch (primrec_tag_sub htag 4) (primrec_decElim₂ harg1 harg2 hBot hAll) <|
    primrec_natBranch (primrec_tag_sub htag 5) (primrec_decElim₂ harg1 harg2 hBot hOr) <|
    primrec_natBranch (primrec_tag_sub htag 6) (primrec_decElim₂ harg1 harg2 hBot hEx) hBot
  refine h.of_eq fun x => ?_
  have he0 : Encodable.encode Formula.bot = Nat.pair 0 0 := rfl
  have he1 : ∀ t, Encodable.encode (Formula.atom t) = Nat.pair 1 (Encodable.encode t) :=
    fun _ => rfl
  have he2 : ∀ A B, Encodable.encode (Formula.imp A B) =
      Nat.pair 2 (Nat.pair (Encodable.encode A) (Encodable.encode B)) := fun _ _ => rfl
  have he3 : ∀ A B, Encodable.encode (Formula.and A B) =
      Nat.pair 3 (Nat.pair (Encodable.encode A) (Encodable.encode B)) := fun _ _ => rfl
  have he4 : ∀ τ A, Encodable.encode (Formula.all τ A) =
      Nat.pair 4 (Nat.pair (Encodable.encode τ) (Encodable.encode A)) := fun _ _ => rfl
  have he5 : ∀ A B, Encodable.encode (Formula.or A B) =
      Nat.pair 5 (Nat.pair (Encodable.encode A) (Encodable.encode B)) := fun _ _ => rfl
  have he6 : ∀ τ A, Encodable.encode (Formula.ex τ A) =
      Nat.pair 6 (Nat.pair (Encodable.encode τ) (Encodable.encode A)) := fun _ _ => rfl
  rcases hFx : F x with _ | t | ⟨A, B⟩ | ⟨A, B⟩ | ⟨τ, A⟩ | ⟨A, B⟩ | ⟨τ, A⟩ <;>
    simp [he0, he1, he2, he3, he4, he5, he6, formulaCases, Encodable.encodek]

/-- Immediate subformulas of a formula `A`. -/
@[expose] def formulaSubformulas : Formula → List Formula :=
  formulaCases [] (fun _ => []) (fun A B => [A, B]) (fun A B => [A, B]) (fun _ A => [A])
    (fun A B => [A, B]) (fun _ A => [A])

/-- Every immediate subformula has strictly smaller Gödel code than the parent formula. -/
lemma formulaSubformulas_encode_lt (A : Formula) :
    ∀ B ∈ formulaSubformulas A, Encodable.encode B < Encodable.encode A := by
  intro B hB
  rcases A with _ | t | ⟨A, B'⟩ | ⟨A, B'⟩ | ⟨τ, A⟩ | ⟨A, B'⟩ | ⟨τ, A⟩ <;>
    simp only [formulaSubformulas, formulaCases, List.mem_cons, List.not_mem_nil, or_false] at hB
  · rcases hB with rfl | rfl
    · exact left_lt_pair_of_pos 2 (by decide)
    · exact right_lt_pair_of_pos 2 (by decide)
  · rcases hB with rfl | rfl
    · exact left_lt_pair_of_pos 3 (by decide)
    · exact right_lt_pair_of_pos 3 (by decide)
  · subst hB; exact right_lt_pair_of_pos 4 (by decide)
  · rcases hB with rfl | rfl
    · exact left_lt_pair_of_pos 5 (by decide)
    · exact right_lt_pair_of_pos 5 (by decide)
  · subst hB; exact right_lt_pair_of_pos 6 (by decide)

/-- `formulaSubformulas` is primitive recursive. -/
lemma primrec_formulaSubformulas : Primrec formulaSubformulas :=
  let hpair2 : Primrec fun p : (Formula × Formula) × Formula => [p.1.2, p.2] :=
    Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst)
      (Primrec.list_cons.comp Primrec.snd (Primrec.const []))
  let hun1 : Primrec fun p : (Formula × Ty) × Formula => [p.2] :=
    Primrec.list_cons.comp Primrec.snd (Primrec.const [])
  primrec_formulaCases (Primrec.const []) (Primrec.const []).to₂ hpair2 hpair2 hun1 hpair2 hun1
    Primrec.id

private def formulaBoolClassStep (botVal orExVal : Bool) (A : Formula) (recVals : List Bool) :
    Option Bool :=
  some <| formulaCases botVal (fun t => decide (t.typeOf = some .bool))
    (fun _ _ => recVals.getD 0 false && recVals.getD 1 false)
    (fun _ _ => recVals.getD 0 false && recVals.getD 1 false)
    (fun _ _ => recVals.getD 0 false)
    (fun _ _ => orExVal && recVals.getD 0 false && recVals.getD 1 false)
    (fun _ _ => orExVal && recVals.getD 0 false) A

private lemma primrec_formulaBoolClassStep (botVal orExVal : Bool) :
    Primrec₂ (formulaBoolClassStep botVal orExVal) := by
  have hr0 : Primrec fun p : Formula × List Bool => p.2.getD 0 false :=
    (Primrec.list_getD false).comp Primrec.snd (Primrec.const 0)
  have hr1 : Primrec fun p : Formula × List Bool => p.2.getD 1 false :=
    (Primrec.list_getD false).comp Primrec.snd (Primrec.const 1)
  have hand : Primrec fun p : Formula × List Bool => p.2.getD 0 false && p.2.getD 1 false :=
    Primrec.and.comp hr0 hr1
  refine Primrec.option_some.comp (primrec_formulaCases (Primrec.const botVal)
    (Primrec.to₂ (Primrec.eq.decide.comp (primrec_term_typeOf.comp Primrec.snd)
      (Primrec.const (some Ty.bool))))
    (hand.comp (Primrec.fst.comp Primrec.fst))
    (hand.comp (Primrec.fst.comp Primrec.fst))
    (hr0.comp (Primrec.fst.comp Primrec.fst))
    ((Primrec.and.comp (Primrec.and.comp (Primrec.const orExVal) hr0) hr1).comp
      (Primrec.fst.comp Primrec.fst))
    ((Primrec.and.comp (Primrec.const orExVal) hr0).comp (Primrec.fst.comp Primrec.fst))
    Primrec.fst)

private lemma primrec_formulaBoolClass {f : Formula → Bool} (botVal orExVal : Bool)
    (hf : ∀ A, formulaBoolClassStep botVal orExVal A ((formulaSubformulas A).map f) = some (f A)) :
    Primrec f :=
  Primrec.nat_omega_rec' f Primrec.encode primrec_formulaSubformulas
    (primrec_formulaBoolClassStep botVal orExVal) formulaSubformulas_encode_lt hf

/-- `Formula.isNAForm` is primitive recursive. -/
theorem primrec_formula_isNAForm : Primrec Formula.isNAForm :=
  primrec_formulaBoolClass false false fun A => by
    cases A <;> simp [formulaBoolClassStep, formulaSubformulas, formulaCases]

/-- `Formula.isMAForm` is primitive recursive. -/
theorem primrec_formula_isMAForm : Primrec Formula.isMAForm :=
  primrec_formulaBoolClass true false fun A => by
    cases A <;> simp [formulaBoolClassStep, formulaSubformulas, formulaCases]

/-- `Formula.isHAForm` is primitive recursive. -/
theorem primrec_formula_isHAForm : Primrec Formula.isHAForm :=
  primrec_formulaBoolClass false true fun A => by
    cases A <;> simp [formulaBoolClassStep, formulaSubformulas, formulaCases]

private def formulaClosedSub (p : Formula × ℕ) : List (Formula × ℕ) :=
  formulaCases [] (fun _ => [])
    (fun A B => [(A, p.2), (B, p.2)]) (fun A B => [(A, p.2), (B, p.2)])
    (fun _ A => [(A, p.2 + 1)]) (fun A B => [(A, p.2), (B, p.2)])
    (fun _ A => [(A, p.2 + 1)]) p.1

private lemma primrec_formulaClosedSub : Primrec formulaClosedSub := by
  have hk : Primrec fun p : Formula × ℕ => p.2 := Primrec.snd
  have hbin : Primrec fun q : ((Formula × ℕ) × Formula) × Formula =>
      [(q.1.2, q.1.1.2), (q.2, q.1.1.2)] :=
    Primrec.list_cons.comp
      (Primrec₂.pair.comp (Primrec.snd.comp Primrec.fst) (hk.comp (Primrec.fst.comp Primrec.fst)))
      (Primrec.list_cons.comp
        (Primrec₂.pair.comp Primrec.snd (hk.comp (Primrec.fst.comp Primrec.fst)))
        (Primrec.const []))
  have hun : Primrec fun q : ((Formula × ℕ) × Ty) × Formula => [(q.2, q.1.1.2 + 1)] :=
    Primrec.list_cons.comp
      (Primrec₂.pair.comp Primrec.snd (Primrec.succ.comp (hk.comp (Primrec.fst.comp Primrec.fst))))
      (Primrec.const [])
  exact primrec_formulaCases (Primrec.const []) (Primrec.const []).to₂ hbin hbin hun hbin hun
    Primrec.fst

private def formulaClosedStep (p : Formula × ℕ) (recVals : List Bool) : Option Bool :=
  some <| formulaCases true (fun t => t.isClosedAt p.2)
    (fun _ _ => recVals.getD 0 false && recVals.getD 1 false)
    (fun _ _ => recVals.getD 0 false && recVals.getD 1 false)
    (fun _ _ => recVals.getD 0 false)
    (fun _ _ => recVals.getD 0 false && recVals.getD 1 false)
    (fun _ _ => recVals.getD 0 false) p.1

private lemma primrec_formulaClosedStep : Primrec₂ formulaClosedStep := by
  have hr0 : Primrec fun q : (Formula × ℕ) × List Bool => q.2.getD 0 false :=
    (Primrec.list_getD false).comp Primrec.snd (Primrec.const 0)
  have hr1 : Primrec fun q : (Formula × ℕ) × List Bool => q.2.getD 1 false :=
    (Primrec.list_getD false).comp Primrec.snd (Primrec.const 1)
  have hand : Primrec fun q : (Formula × ℕ) × List Bool => q.2.getD 0 false && q.2.getD 1 false :=
    Primrec.and.comp hr0 hr1
  have hatom : Primrec fun q : ((Formula × ℕ) × List Bool) × Term => q.2.isClosedAt q.1.1.2 :=
    primrec_term_isClosedAt.comp
      (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd
  exact Primrec.option_some.comp (primrec_formulaCases (Primrec.const true) hatom.to₂
    (hand.comp (Primrec.fst.comp Primrec.fst))
    (hand.comp (Primrec.fst.comp Primrec.fst))
    (hr0.comp (Primrec.fst.comp Primrec.fst))
    (hand.comp (Primrec.fst.comp Primrec.fst))
    (hr0.comp (Primrec.fst.comp Primrec.fst))
    (Primrec.fst.comp Primrec.fst))

/-- `Formula.isClosedAt` is primitive recursive in both arguments. -/
theorem primrec_formula_isClosedAt : Primrec₂ Formula.isClosedAt := by
  have hswap : Primrec fun p : Formula × ℕ => p.1.isClosedAt p.2 := by
    refine Primrec.nat_omega_rec' (fun p : Formula × ℕ => p.1.isClosedAt p.2)
      (Primrec.encode.comp Primrec.fst) primrec_formulaClosedSub primrec_formulaClosedStep ?_ ?_
    · rintro ⟨A, k⟩ ⟨B, m⟩ hm
      have hB : B ∈ formulaSubformulas A := by
        cases A <;> simp only [formulaClosedSub, formulaSubformulas, formulaCases, List.mem_cons,
          List.not_mem_nil, or_false, Prod.mk.injEq] at hm ⊢ <;> tauto
      exact formulaSubformulas_encode_lt A B hB
    · rintro ⟨A, k⟩
      cases A <;> simp [formulaClosedStep, formulaClosedSub, formulaCases]
  exact Primrec₂.swap hswap.to₂

/-- `Formula.isClosed` is primitive recursive. -/
theorem primrec_formula_isClosed : Primrec Formula.isClosed :=
  (primrec_formula_isClosedAt.comp (Primrec.const 0) Primrec.id).of_eq fun A =>
    (Formula.isClosed_def A).symm

private def substBotSub (p : Formula × Formula) : List (Formula × Formula) :=
  (formulaSubformulas p.1).map fun B => (B, p.2)

private lemma primrec_substBotSub : Primrec substBotSub :=
  Primrec.list_map (primrec_formulaSubformulas.comp Primrec.fst)
    (Primrec₂.pair.comp Primrec.snd (Primrec.snd.comp Primrec.fst))

private def substBotStep (p : Formula × Formula) (recVals : List Formula) : Option Formula :=
  some <| formulaCases p.2 Formula.atom
    (fun _ _ => .imp (recVals.getD 0 .bot) (recVals.getD 1 .bot))
    (fun _ _ => .and (recVals.getD 0 .bot) (recVals.getD 1 .bot))
    (fun τ _ => .all τ (recVals.getD 0 .bot))
    (fun _ _ => .or (recVals.getD 0 .bot) (recVals.getD 1 .bot))
    (fun τ _ => .ex τ (recVals.getD 0 .bot)) p.1

private lemma primrec_substBotStep : Primrec₂ substBotStep := by
  have hr0 : Primrec fun q : (Formula × Formula) × List Formula => q.2.getD 0 Formula.bot :=
    (Primrec.list_getD Formula.bot).comp Primrec.snd (Primrec.const 0)
  have hr1 : Primrec fun q : (Formula × Formula) × List Formula => q.2.getD 1 Formula.bot :=
    (Primrec.list_getD Formula.bot).comp Primrec.snd (Primrec.const 1)
  exact Primrec.option_some.comp (primrec_formulaCases (Primrec.snd.comp Primrec.fst)
    (primrec_formula_atom.comp Primrec.snd).to₂
    ((primrec_formula_imp.comp hr0 hr1).comp (Primrec.fst.comp Primrec.fst))
    ((primrec_formula_and.comp hr0 hr1).comp (Primrec.fst.comp Primrec.fst))
    (primrec_formula_all.comp (Primrec.snd.comp Primrec.fst)
      (hr0.comp (Primrec.fst.comp Primrec.fst)))
    ((primrec_formula_or.comp hr0 hr1).comp (Primrec.fst.comp Primrec.fst))
    (primrec_formula_ex.comp (Primrec.snd.comp Primrec.fst)
      (hr0.comp (Primrec.fst.comp Primrec.fst)))
    (Primrec.fst.comp Primrec.fst))

/-- $\bot$-substitution `Formula.substBot` is primitive recursive in both arguments. -/
theorem primrec_formula_substBot : Primrec₂ Formula.substBot := by
  refine Primrec.nat_omega_rec' (fun p : Formula × Formula => p.1.substBot p.2)
    (Primrec.encode.comp Primrec.fst) primrec_substBotSub primrec_substBotStep ?_ ?_
  · rintro ⟨A, S⟩ ⟨B, S'⟩ hm
    simp only [substBotSub, List.mem_map, Prod.mk.injEq] at hm
    rcases hm with ⟨C, hC, rfl, rfl⟩
    exact formulaSubformulas_encode_lt A C hC
  · rintro ⟨A, S⟩
    cases A <;> simp [substBotStep, substBotSub, formulaSubformulas, formulaCases]

private lemma primrec_formula_weakOr : Primrec₂ Formula.weakOr :=
  (primrec_formula_neg.comp (primrec_formula_and.comp
    (primrec_formula_neg.comp Primrec.fst)
    (primrec_formula_neg.comp Primrec.snd))).to₂.of_eq fun A B =>
    (Formula.weakOr_def A B).symm

private lemma primrec_formula_weakEx : Primrec₂ Formula.weakEx :=
  (primrec_formula_neg.comp (primrec_formula_all.comp Primrec.fst
    (primrec_formula_neg.comp Primrec.snd))).to₂.of_eq fun τ A =>
    (Formula.weakEx_def τ A).symm

private def ggStep (A : Formula) (recVals : List Formula) : Option Formula :=
  some <| formulaCases .bot (fun t => if t = .ff then .falsehood else .neg (.neg (.atom t)))
    (fun _ _ => .imp (recVals.getD 0 .bot) (recVals.getD 1 .bot))
    (fun _ _ => .and (recVals.getD 0 .bot) (recVals.getD 1 .bot))
    (fun τ _ => .all τ (recVals.getD 0 .bot))
    (fun _ _ => .weakOr (recVals.getD 0 .bot) (recVals.getD 1 .bot))
    (fun τ _ => .weakEx τ (recVals.getD 0 .bot)) A

private lemma primrec_ggStep : Primrec₂ ggStep := by
  have hr0 : Primrec fun p : Formula × List Formula => p.2.getD 0 Formula.bot :=
    (Primrec.list_getD Formula.bot).comp Primrec.snd (Primrec.const 0)
  have hr1 : Primrec fun p : Formula × List Formula => p.2.getD 1 Formula.bot :=
    (Primrec.list_getD Formula.bot).comp Primrec.snd (Primrec.const 1)
  have hatom : Primrec fun q : (Formula × List Formula) × Term =>
      if q.2 = .ff then Formula.falsehood else Formula.neg (Formula.neg (Formula.atom q.2)) :=
    Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const Term.ff))
      (Primrec.const Formula.falsehood)
      (primrec_formula_neg.comp (primrec_formula_neg.comp
        (primrec_formula_atom.comp Primrec.snd)))
  exact Primrec.option_some.comp (primrec_formulaCases (Primrec.const Formula.bot) hatom.to₂
    ((primrec_formula_imp.comp hr0 hr1).comp (Primrec.fst.comp Primrec.fst))
    ((primrec_formula_and.comp hr0 hr1).comp (Primrec.fst.comp Primrec.fst))
    (primrec_formula_all.comp (Primrec.snd.comp Primrec.fst)
      (hr0.comp (Primrec.fst.comp Primrec.fst)))
    ((primrec_formula_weakOr.comp hr0 hr1).comp (Primrec.fst.comp Primrec.fst))
    (primrec_formula_weakEx.comp (Primrec.snd.comp Primrec.fst)
      (hr0.comp (Primrec.fst.comp Primrec.fst)))
    Primrec.fst)

/-- The Gödel--Gentzen negative translation `Formula.gg` is primitive recursive. -/
theorem primrec_formula_gg : Primrec Formula.gg := by
  refine Primrec.nat_omega_rec' Formula.gg Primrec.encode primrec_formulaSubformulas
    primrec_ggStep formulaSubformulas_encode_lt fun A => ?_
  cases A with
  | atom t =>
    cases t with
    | ff => simp [ggStep, formulaCases]
    | _ => simp [ggStep, formulaCases, Formula.gg_atom_of_ne_ff]
  | bot | imp _ _ | and _ _ | all _ _ | or _ _ | ex _ _ =>
    simp [ggStep, formulaSubformulas, formulaCases]

/-! ### `Primcodable` Subtype Carriers for Undecidability -/

/-- Closed formulas of $\mathsf{NA}^\omega$. -/
abbrev ClosedNAForm : Type := {A : Formula // A.isNAForm = true ∧ A.isClosed = true}
/-- Formulas of $\mathsf{MA}^\omega$. -/
abbrev MAForm : Type := {A : Formula // A.isMAForm = true}
/-- Closed formulas of $\mathsf{MA}^\omega$. -/
abbrev ClosedMAForm : Type := {A : Formula // A.isMAForm = true ∧ A.isClosed = true}

/-- Effective `Primcodable` instance on `ClosedNAForm`. -/
instance instPrimcodableClosedNAForm : Primcodable ClosedNAForm :=
  Primcodable.subtype (PrimrecPred.and
    (Primrec.eq.comp primrec_formula_isNAForm (Primrec.const true))
    (Primrec.eq.comp primrec_formula_isClosed (Primrec.const true)))

/-- Effective `Primcodable` instance on `MAForm`. -/
instance instPrimcodableMAForm : Primcodable MAForm :=
  Primcodable.subtype (Primrec.eq.comp primrec_formula_isMAForm (Primrec.const true))

/-- Effective `Primcodable` instance on `ClosedMAForm`. -/
instance instPrimcodableClosedMAForm : Primcodable ClosedMAForm :=
  Primcodable.subtype (PrimrecPred.and
    (Primrec.eq.comp primrec_formula_isMAForm (Primrec.const true))
    (Primrec.eq.comp primrec_formula_isClosed (Primrec.const true)))

/-- Coercion from `ClosedNAForm` to `Formula` is primitive recursive. -/
theorem primrec_closedNAForm_val : Primrec (Subtype.val : ClosedNAForm → Formula) :=
  Primrec.subtype_val

/-- Coercion from `MAForm` to `Formula` is primitive recursive. -/
theorem primrec_maForm_val : Primrec (Subtype.val : MAForm → Formula) := Primrec.subtype_val

/-- Coercion from `ClosedMAForm` to `Formula` is primitive recursive. -/
theorem primrec_closedMAForm_val : Primrec (Subtype.val : ClosedMAForm → Formula) :=
  Primrec.subtype_val

/-- Constructing a `ClosedNAForm` from primitive recursive data is primitive recursive. -/
theorem primrec_closedNAForm_mk {α : Type*} [Primcodable α] {f : α → Formula} (hf : Primrec f)
    (h : ∀ a, (f a).isNAForm = true ∧ (f a).isClosed = true) :
    Primrec fun a => (⟨f a, h a⟩ : ClosedNAForm) :=
  Primrec.encode_iff.1 ((Primrec.encode.comp hf).of_eq fun _ => rfl)

/-- Constructing an `MAForm` from primitive recursive data is primitive recursive. -/
theorem primrec_maForm_mk {α : Type*} [Primcodable α] {f : α → Formula} (hf : Primrec f)
    (h : ∀ a, (f a).isMAForm = true) :
    Primrec fun a => (⟨f a, h a⟩ : MAForm) :=
  Primrec.encode_iff.1 ((Primrec.encode.comp hf).of_eq fun _ => rfl)

/-- Constructing a `ClosedMAForm` from primitive recursive data is primitive recursive. -/
theorem primrec_closedMAForm_mk {α : Type*} [Primcodable α] {f : α → Formula} (hf : Primrec f)
    (h : ∀ a, (f a).isMAForm = true ∧ (f a).isClosed = true) :
    Primrec fun a => (⟨f a, h a⟩ : ClosedMAForm) :=
  Primrec.encode_iff.1 ((Primrec.encode.comp hf).of_eq fun _ => rfl)

end Papers.arxiv_2605_20452
