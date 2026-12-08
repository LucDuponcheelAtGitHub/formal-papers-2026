module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander W. Kocurek, James Walsh, Yale
   Weiss, "Stalnaker's logical problem of conditionals is unsolvable", arXiv:2608.07387,
   https://arxiv.org/abs/2608.07387v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_07387.Prerequisites.Logic.Modal.Conditional.Defs
public import Mathlib.Computability.Primrec.List
public import Mathlib.Computability.RE

/-!
# First-Order Conditional Logic: Gödel Coding and Effective Enumerability

This module develops an explicit primitive-recursive Cantor-pairing Gödel coding for first-order
quantified conditional formulas (`ConditionalLogic.CondFormula`) under standard Lean axioms:
- Explicit encoder `encodeCondFormula`, partial inverse decoder `decodeCondFormula`, and bijection
  characterizations (`decodeCondFormula_encodeCondFormula`, `decodeCondFormula_eq_some_iff`).
- Course-of-values primitive recursion along the five syntactic constructor tags
  (`primrec₂_condCode_rec`), primitive-recursive code recognizer `isCondCode`
  (`primrec_isCondCode`), and `Encodable` and `Primcodable` instances on `CondFormula`.
- Primitive-recursive code-level primitive and derived constructors (`condAtomCode`..`condDiaCode`)
  with strict subformula code monotonicity (`lt_condNegCode`, `lt_condImpCode_left`, ...), plus
  primitive recursiveness of formula constructors (`primrec_condFormula_neg`, ...).
- Code-level logic membership `logicCodes` and equivalence of recursive enumerability between
  `CondFormula` predicates and numerical code sets (`rePred_mem_iff_rePred_logicCodes`).

## Main declarations

- `ConditionalLogic.encodeCondFormula`, `ConditionalLogic.decodeCondFormula`,
  `ConditionalLogic.decodeCondFormula_encodeCondFormula`,
  `ConditionalLogic.encodeCondFormula_injective`,
  `ConditionalLogic.decodeCondFormula_eq_some_iff`:
  injective Cantor-pairing Gödel coding and partial inverse decoding.
- `ConditionalLogic.primrec₂_condCode_rec`, `ConditionalLogic.isCondCode`,
  `ConditionalLogic.primrec_isCondCode`, `ConditionalLogic.instEncodableCondFormula`,
  `ConditionalLogic.instPrimcodableCondFormula`:
  course-of-values code recursion, primitive-recursive code recognition, and `Primcodable`
  structure on `CondFormula`.
- `ConditionalLogic.condAtomCode`, `ConditionalLogic.condNegCode`, `ConditionalLogic.condImpCode`,
  `ConditionalLogic.condCondCode`, `ConditionalLogic.condAllCode`, `ConditionalLogic.condOrCode`,
  `ConditionalLogic.condAndCode`, `ConditionalLogic.condIffCode`, `ConditionalLogic.condExCode`,
  `ConditionalLogic.condTopCode`, `ConditionalLogic.condBotCode`, `ConditionalLogic.condBoxCode`,
  `ConditionalLogic.condDiaCode`:
  primitive-recursive syntactic code combinators and strict subformula monotonicity inequalities.
- `ConditionalLogic.logicCodes`, `ConditionalLogic.rePred_mem_iff_rePred_logicCodes`:
  code-level logic sets and computable enumerability equivalence.
-/

public section

namespace ConditionalLogic

/-! ### 1. Pairing Bounds, Encoder, and Decoder -/

private lemma add_le_natPair (a b : ℕ) : a + b ≤ Nat.pair a b := by
  have h := Nat.unpair_add_le (Nat.pair a b)
  rwa [Nat.unpair_pair] at h

/-- If `0 < n.unpair.1`, then `n.unpair.2 < n`. -/
theorem nat_unpair_right_lt_of_pos_left {n : ℕ} (h : 0 < n.unpair.1) : n.unpair.2 < n := by
  have hp : Nat.pair n.unpair.1 n.unpair.2 = n := Nat.pair_unpair n
  have hle := add_le_natPair n.unpair.1 n.unpair.2
  omega

/-- If `0 < n.unpair.1`, then both components of `n.unpair.2.unpair` are strictly below `n`. -/
theorem nat_unpair_sub_lt {n : ℕ} (h : 0 < n.unpair.1) :
    n.unpair.2.unpair.1 < n ∧ n.unpair.2.unpair.2 < n :=
  ⟨lt_of_le_of_lt (Nat.unpair_left_le _) (nat_unpair_right_lt_of_pos_left h),
   lt_of_le_of_lt (Nat.unpair_right_le _) (nat_unpair_right_lt_of_pos_left h)⟩

/-- Explicit injective Gödel encoding of `CondFormula` into `ℕ` using Cantor pairing and
constructor tags `0..4`. -/
def encodeCondFormula : CondFormula → ℕ
  | .atom _ idx args => Nat.pair 0 (Nat.pair idx (Encodable.encode (List.ofFn args)))
  | .neg φ => Nat.pair 1 (encodeCondFormula φ)
  | .imp φ ψ => Nat.pair 2 (Nat.pair (encodeCondFormula φ) (encodeCondFormula ψ))
  | .cond φ ψ => Nat.pair 3 (Nat.pair (encodeCondFormula φ) (encodeCondFormula ψ))
  | .all x φ => Nat.pair 4 (Nat.pair x (encodeCondFormula φ))

@[simp, grind =] theorem encodeCondFormula_atom (n idx : ℕ) (args : Fin n → ℕ) :
    encodeCondFormula (.atom n idx args) =
      Nat.pair 0 (Nat.pair idx (Encodable.encode (List.ofFn args))) := by rfl

@[simp, grind =] theorem encodeCondFormula_neg (φ : CondFormula) :
    encodeCondFormula φ.neg = Nat.pair 1 (encodeCondFormula φ) := by rfl

@[simp, grind =] theorem encodeCondFormula_imp (φ ψ : CondFormula) :
    encodeCondFormula (φ.imp ψ) =
      Nat.pair 2 (Nat.pair (encodeCondFormula φ) (encodeCondFormula ψ)) := by rfl

@[simp, grind =] theorem encodeCondFormula_cond (φ ψ : CondFormula) :
    encodeCondFormula (φ.cond ψ) =
      Nat.pair 3 (Nat.pair (encodeCondFormula φ) (encodeCondFormula ψ)) := by rfl

@[simp, grind =] theorem encodeCondFormula_all (x : ℕ) (φ : CondFormula) :
    encodeCondFormula (.all x φ) = Nat.pair 4 (Nat.pair x (encodeCondFormula φ)) := by rfl

/-- Partial inverse decoder `ℕ → Option CondFormula` for `encodeCondFormula`. -/
def decodeCondFormula (n : ℕ) : Option CondFormula :=
  let tag := n.unpair.1
  let body := n.unpair.2
  if tag = 0 then
    let l := Denumerable.ofNat (List ℕ) body.unpair.2
    some (.atom l.length body.unpair.1 (fun i ↦ l[i.val]))
  else if h1 : tag = 1 then
    have : body < n := nat_unpair_right_lt_of_pos_left (by omega)
    (decodeCondFormula body).map CondFormula.neg
  else if h2 : tag = 2 then
    have : body.unpair.1 < n := (nat_unpair_sub_lt (by omega)).1
    have : body.unpair.2 < n := (nat_unpair_sub_lt (by omega)).2
    (decodeCondFormula body.unpair.1).bind fun φ ↦
      (decodeCondFormula body.unpair.2).map fun ψ ↦ .imp φ ψ
  else if h3 : tag = 3 then
    have : body.unpair.1 < n := (nat_unpair_sub_lt (by omega)).1
    have : body.unpair.2 < n := (nat_unpair_sub_lt (by omega)).2
    (decodeCondFormula body.unpair.1).bind fun φ ↦
      (decodeCondFormula body.unpair.2).map fun ψ ↦ .cond φ ψ
  else if h4 : tag = 4 then
    have : body.unpair.2 < n := (nat_unpair_sub_lt (by omega)).2
    (decodeCondFormula body.unpair.2).map fun φ ↦ .all body.unpair.1 φ
  else none
termination_by n

private lemma atom_congr_list {idx₁ idx₂ : ℕ} {l₁ l₂ : List ℕ}
    (hi : idx₁ = idx₂) (hl : l₁ = l₂) :
    CondFormula.atom l₁.length idx₁ (fun i ↦ l₁[i.val]) =
      CondFormula.atom l₂.length idx₂ (fun i ↦ l₂[i.val]) := by
  subst hi; subst hl; rfl

private lemma decodeCondFormula_pair_zero (idx c : ℕ) :
    decodeCondFormula (Nat.pair 0 (Nat.pair idx c)) =
      some (.atom (Denumerable.ofNat (List ℕ) c).length idx
        (fun i ↦ (Denumerable.ofNat (List ℕ) c)[i.val])) := by
  rw [decodeCondFormula]; dsimp only
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by simp) h), Option.some.injEq]
  have hi : (Nat.unpair (Nat.unpair (Nat.pair 0 (Nat.pair idx c))).2).1 = idx := by simp
  have hc : (Nat.unpair (Nat.unpair (Nat.pair 0 (Nat.pair idx c))).2).2 = c := by simp
  exact atom_congr_list hi (congrArg (Denumerable.ofNat (List ℕ)) hc)

private lemma decodeCondFormula_pair_one (c : ℕ) :
    decodeCondFormula (Nat.pair 1 c) = (decodeCondFormula c).map CondFormula.neg := by
  rw [decodeCondFormula]; simp

private lemma decodeCondFormula_pair_two (c₁ c₂ : ℕ) :
    decodeCondFormula (Nat.pair 2 (Nat.pair c₁ c₂)) =
      (decodeCondFormula c₁).bind fun φ ↦ (decodeCondFormula c₂).map fun ψ ↦ .imp φ ψ := by
  rw [decodeCondFormula]; simp

private lemma decodeCondFormula_pair_three (c₁ c₂ : ℕ) :
    decodeCondFormula (Nat.pair 3 (Nat.pair c₁ c₂)) =
      (decodeCondFormula c₁).bind fun φ ↦ (decodeCondFormula c₂).map fun ψ ↦ .cond φ ψ := by
  rw [decodeCondFormula]; simp

private lemma decodeCondFormula_pair_four (x c : ℕ) :
    decodeCondFormula (Nat.pair 4 (Nat.pair x c)) = (decodeCondFormula c).map (.all x) := by
  rw [decodeCondFormula]; simp

private lemma decodeCondFormula_pair_ge_five {t body : ℕ} (ht : 5 ≤ t) :
    decodeCondFormula (Nat.pair t body) = none := by
  rw [decodeCondFormula]
  have h0 : t ≠ 0 := by omega
  have h1 : t ≠ 1 := by omega
  have h2 : t ≠ 2 := by omega
  have h3 : t ≠ 3 := by omega
  have h4 : t ≠ 4 := by omega
  simp [h0, h1, h2, h3, h4]

private lemma atom_ofFn_getElem {n idx : ℕ} (args : Fin n → ℕ) :
    CondFormula.atom (List.ofFn args).length idx (fun i ↦ (List.ofFn args)[i.val]) =
      .atom n idx args := by
  have h : ∀ (l : List ℕ) (hl : l.length = n)
      (_ : ∀ i : Fin n, l[i.val]'(hl ▸ i.isLt) = args i),
      CondFormula.atom l.length idx (fun i ↦ l[i.val]) = .atom n idx args := by
    intro l hl hget; subst hl; congr 1; funext i; exact hget i
  exact h (List.ofFn args) List.length_ofFn fun i ↦ by simp

/-- `decodeCondFormula` is a left inverse of `encodeCondFormula`. -/
@[simp] theorem decodeCondFormula_encodeCondFormula (φ : CondFormula) :
    decodeCondFormula (encodeCondFormula φ) = some φ := by
  induction φ with
  | atom _ _ args =>
    rw [encodeCondFormula_atom, decodeCondFormula_pair_zero]
    exact congrArg some <| (atom_congr_list rfl (Denumerable.ofNat_encode _)).trans
      (atom_ofFn_getElem args)
  | neg _ ih => simp only [encodeCondFormula_neg, decodeCondFormula_pair_one, ih, Option.map_some]
  | imp _ _ ih₁ ih₂ =>
    simp only [encodeCondFormula_imp, decodeCondFormula_pair_two, ih₁, ih₂, Option.bind_some,
      Option.map_some]
  | cond _ _ ih₁ ih₂ =>
    simp only [encodeCondFormula_cond, decodeCondFormula_pair_three, ih₁, ih₂, Option.bind_some,
      Option.map_some]
  | all _ _ ih =>
    simp only [encodeCondFormula_all, decodeCondFormula_pair_four, ih, Option.map_some]

/-- `encodeCondFormula` is injective. -/
theorem encodeCondFormula_injective : Function.Injective encodeCondFormula := fun _ _ h ↦ by
  have hdec := congrArg decodeCondFormula h
  simpa only [decodeCondFormula_encodeCondFormula, Option.some.injEq] using hdec

@[simp] theorem encodeCondFormula_inj {φ₁ φ₂ : CondFormula} :
    encodeCondFormula φ₁ = encodeCondFormula φ₂ ↔ φ₁ = φ₂ :=
  encodeCondFormula_injective.eq_iff

private theorem encodeCondFormula_of_decodeCondFormula (n : ℕ) (φ : CondFormula)
    (h : decodeCondFormula n = some φ) : encodeCondFormula φ = n := by
  induction n using Nat.strong_induction_on generalizing φ with
  | ind n ih =>
    match ht : n.unpair.1 with
    | 0 =>
      have hn : n = Nat.pair 0 (Nat.pair n.unpair.2.unpair.1 n.unpair.2.unpair.2) := by
        rw [Nat.pair_unpair, ← ht, Nat.pair_unpair]
      rw [hn, decodeCondFormula_pair_zero, Option.some.injEq] at h
      subst h
      have hofFn : List.ofFn
          (fun i : Fin (Denumerable.ofNat (List ℕ) n.unpair.2.unpair.2).length ↦
            (Denumerable.ofNat (List ℕ) n.unpair.2.unpair.2)[i.val]) =
          Denumerable.ofNat (List ℕ) n.unpair.2.unpair.2 :=
        List.ext_getElem (by simp) fun i _ _ ↦ by simp
      rw [encodeCondFormula_atom, hofFn, Denumerable.encode_ofNat, ← hn]
    | 1 =>
      have hn : n = Nat.pair 1 n.unpair.2 := by rw [← ht, Nat.pair_unpair]
      rw [hn, decodeCondFormula_pair_one, Option.map_eq_some_iff] at h
      obtain ⟨ψ, hψ, rfl⟩ := h
      have hlt : n.unpair.2 < n := nat_unpair_right_lt_of_pos_left (by omega)
      rw [encodeCondFormula_neg, ih _ hlt ψ hψ, ← hn]
    | 2 =>
      have hn : n = Nat.pair 2 (Nat.pair n.unpair.2.unpair.1 n.unpair.2.unpair.2) := by
        rw [Nat.pair_unpair, ← ht, Nat.pair_unpair]
      rw [hn, decodeCondFormula_pair_two, Option.bind_eq_some_iff] at h
      obtain ⟨φ₁, h₁, hmap⟩ := h
      rw [Option.map_eq_some_iff] at hmap
      obtain ⟨φ₂, h₂, rfl⟩ := hmap
      have hlt := nat_unpair_sub_lt (n := n) (by omega)
      rw [encodeCondFormula_imp, ih _ hlt.1 φ₁ h₁, ih _ hlt.2 φ₂ h₂, ← hn]
    | 3 =>
      have hn : n = Nat.pair 3 (Nat.pair n.unpair.2.unpair.1 n.unpair.2.unpair.2) := by
        rw [Nat.pair_unpair, ← ht, Nat.pair_unpair]
      rw [hn, decodeCondFormula_pair_three, Option.bind_eq_some_iff] at h
      obtain ⟨φ₁, h₁, hmap⟩ := h
      rw [Option.map_eq_some_iff] at hmap
      obtain ⟨φ₂, h₂, rfl⟩ := hmap
      have hlt := nat_unpair_sub_lt (n := n) (by omega)
      rw [encodeCondFormula_cond, ih _ hlt.1 φ₁ h₁, ih _ hlt.2 φ₂ h₂, ← hn]
    | 4 =>
      have hn : n = Nat.pair 4 (Nat.pair n.unpair.2.unpair.1 n.unpair.2.unpair.2) := by
        rw [Nat.pair_unpair, ← ht, Nat.pair_unpair]
      rw [hn, decodeCondFormula_pair_four, Option.map_eq_some_iff] at h
      obtain ⟨ψ, hψ, rfl⟩ := h
      have hlt : n.unpair.2.unpair.2 < n := (nat_unpair_sub_lt (n := n) (by omega)).2
      rw [encodeCondFormula_all, ih _ hlt ψ hψ, ← hn]
    | k + 5 =>
      have hn : n = Nat.pair n.unpair.1 n.unpair.2 := (Nat.pair_unpair n).symm
      rw [hn, decodeCondFormula_pair_ge_five (by omega)] at h
      cases h

/-- Characterization of `decodeCondFormula n = some φ` in terms of `encodeCondFormula`. -/
@[simp, grind =] theorem decodeCondFormula_eq_some_iff (n : ℕ) (φ : CondFormula) :
    decodeCondFormula n = some φ ↔ encodeCondFormula φ = n :=
  ⟨encodeCondFormula_of_decodeCondFormula n φ, fun h ↦ h ▸ decodeCondFormula_encodeCondFormula φ⟩

/-! ### 2. Course-of-Values Code Recursion, `isCondCode`, and `Primcodable CondFormula` -/

/-- Boolean recognizer for valid Gödel codes of `CondFormula`. -/
def isCondCode (n : ℕ) : Bool := (decodeCondFormula n).isSome

/-- Definitional expansion of `isCondCode`. -/
theorem isCondCode_def (n : ℕ) : isCondCode n = (decodeCondFormula n).isSome := by rfl

/-- `isCondCode n = true` iff `n` is the Gödel code of some `CondFormula`. -/
@[simp, grind =] theorem isCondCode_iff (n : ℕ) :
    isCondCode n = true ↔ ∃ φ : CondFormula, encodeCondFormula φ = n := by
  simp only [isCondCode, Option.isSome_iff_exists, decodeCondFormula_eq_some_iff]

private lemma primrec_tag : Primrec (fun c : ℕ ↦ c.unpair.1) := Primrec.fst.comp Primrec.unpair

private lemma primrec_body : Primrec (fun c : ℕ ↦ c.unpair.2) := Primrec.snd.comp Primrec.unpair

private lemma primrec_body1 : Primrec (fun c : ℕ ↦ c.unpair.2.unpair.1) :=
  Primrec.fst.comp (Primrec.unpair.comp primrec_body)

private lemma primrec_body2 : Primrec (fun c : ℕ ↦ c.unpair.2.unpair.2) :=
  Primrec.snd.comp (Primrec.unpair.comp primrec_body)

private lemma primrec_cases5 {α β : Type*} [Primcodable α] [Primcodable β]
    {t : α → ℕ} {f0 f1 f2 f3 f4 fd : α → β} (ht : Primrec t) (h0 : Primrec f0)
    (h1 : Primrec f1) (h2 : Primrec f2) (h3 : Primrec f3) (h4 : Primrec f4) (hd : Primrec fd) :
    Primrec fun a ↦
      if t a = 0 then f0 a else if t a = 1 then f1 a else if t a = 2 then f2 a
      else if t a = 3 then f3 a else if t a = 4 then f4 a else fd a :=
  Primrec.ite (Primrec.eq.comp ht (.const 0)) h0 <|
    Primrec.ite (Primrec.eq.comp ht (.const 1)) h1 <|
    Primrec.ite (Primrec.eq.comp ht (.const 2)) h2 <|
    Primrec.ite (Primrec.eq.comp ht (.const 3)) h3 <|
    Primrec.ite (Primrec.eq.comp ht (.const 4)) h4 hd

private def subCondCodes (c : ℕ) : List ℕ :=
  if c.unpair.1 = 1 then [c.unpair.2]
  else if c.unpair.1 = 2 then [c.unpair.2.unpair.1, c.unpair.2.unpair.2]
  else if c.unpair.1 = 3 then [c.unpair.2.unpair.1, c.unpair.2.unpair.2]
  else if c.unpair.1 = 4 then [c.unpair.2.unpair.2]
  else []

private lemma primrec_subCondCodes : Primrec subCondCodes := by
  have h1 : Primrec fun c : ℕ ↦ [c.unpair.2] := Primrec.list_cons.comp primrec_body (.const [])
  have h2 : Primrec fun c : ℕ ↦ [c.unpair.2.unpair.1, c.unpair.2.unpair.2] :=
    Primrec.list_cons.comp primrec_body1 (Primrec.list_cons.comp primrec_body2 (.const []))
  have h4 : Primrec fun c : ℕ ↦ [c.unpair.2.unpair.2] :=
    Primrec.list_cons.comp primrec_body2 (.const [])
  exact Primrec.ite (Primrec.eq.comp primrec_tag (.const 1)) h1 <|
    Primrec.ite (Primrec.eq.comp primrec_tag (.const 2)) h2 <|
    Primrec.ite (Primrec.eq.comp primrec_tag (.const 3)) h2 <|
    Primrec.ite (Primrec.eq.comp primrec_tag (.const 4)) h4 (.const [])

private lemma subCondCodes_lt (c m : ℕ) (hm : m ∈ subCondCodes c) : m < c := by
  simp only [subCondCodes] at hm
  split_ifs at hm with h1 h2 h3 h4
  · simp only [List.mem_singleton] at hm; subst hm
    exact nat_unpair_right_lt_of_pos_left (by omega)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact (nat_unpair_sub_lt (by omega)).1
    · exact (nat_unpair_sub_lt (by omega)).2
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact (nat_unpair_sub_lt (by omega)).1
    · exact (nat_unpair_sub_lt (by omega)).2
  · simp only [List.mem_singleton] at hm; subst hm
    exact (nat_unpair_sub_lt (by omega)).2
  · cases hm

/-- Course-of-values primitive recursion along the five syntactic constructor tags `0..4`
of `CondFormula` Gödel codes. -/
theorem primrec₂_condCode_rec {α β : Type*} [Primcodable α] [Primcodable β] [Inhabited β]
    (f : α → ℕ → β) (g0 : α → ℕ → β) (g1 : α → ℕ → β → β)
    (g2 g3 : α → ℕ → β → β → β) (g4 : α → ℕ → β → β) (gd : α → ℕ → β)
    (hg0 : Primrec₂ g0)
    (hg1 : Primrec fun q : α × ℕ × β ↦ g1 q.1 q.2.1 q.2.2)
    (hg2 : Primrec fun q : α × ℕ × β × β ↦ g2 q.1 q.2.1 q.2.2.1 q.2.2.2)
    (hg3 : Primrec fun q : α × ℕ × β × β ↦ g3 q.1 q.2.1 q.2.2.1 q.2.2.2)
    (hg4 : Primrec fun q : α × ℕ × β ↦ g4 q.1 q.2.1 q.2.2)
    (hgd : Primrec₂ gd)
    (hf0 : ∀ a c, c.unpair.1 = 0 → f a c = g0 a c)
    (hf1 : ∀ a c, c.unpair.1 = 1 → f a c = g1 a c (f a c.unpair.2))
    (hf2 : ∀ a c, c.unpair.1 = 2 →
      f a c = g2 a c (f a c.unpair.2.unpair.1) (f a c.unpair.2.unpair.2))
    (hf3 : ∀ a c, c.unpair.1 = 3 →
      f a c = g3 a c (f a c.unpair.2.unpair.1) (f a c.unpair.2.unpair.2))
    (hf4 : ∀ a c, c.unpair.1 = 4 → f a c = g4 a c (f a c.unpair.2.unpair.2))
    (hfd : ∀ a c, 5 ≤ c.unpair.1 → f a c = gd a c) :
    Primrec₂ f := by
  have pa : Primrec fun p : α × (ℕ × List β) ↦ p.1 := Primrec.fst
  have pc : Primrec fun p : α × (ℕ × List β) ↦ p.2.1 := Primrec.fst.comp Primrec.snd
  have prs : Primrec fun p : α × (ℕ × List β) ↦ p.2.2 := Primrec.snd.comp Primrec.snd
  have r0 := (Primrec.list_getD default).comp prs (.const 0)
  have r1 := (Primrec.list_getD default).comp prs (.const 1)
  have hg := primrec_cases5 (primrec_tag.comp pc)
    (hg0.comp pa pc)
    (hg1.comp (pa.pair (pc.pair r0)))
    (hg2.comp (pa.pair (pc.pair (r0.pair r1))))
    (hg3.comp (pa.pair (pc.pair (r0.pair r1))))
    (hg4.comp (pa.pair (pc.pair r0)))
    (hgd.comp pa pc)
  let step : α → ℕ × List β → Option β := fun a cr ↦
    some <|
      if cr.1.unpair.1 = 0 then g0 a cr.1
      else if cr.1.unpair.1 = 1 then g1 a cr.1 (cr.2.getD 0 default)
      else if cr.1.unpair.1 = 2 then g2 a cr.1 (cr.2.getD 0 default) (cr.2.getD 1 default)
      else if cr.1.unpair.1 = 3 then g3 a cr.1 (cr.2.getD 0 default) (cr.2.getD 1 default)
      else if cr.1.unpair.1 = 4 then g4 a cr.1 (cr.2.getD 0 default)
      else gd a cr.1
  have hstep : Primrec₂ step := (Primrec.option_some.comp hg).to₂
  refine Primrec.nat_omega_rec f Primrec.snd.to₂ (primrec_subCondCodes.comp Primrec.snd).to₂ hstep
    (fun _ c m hm ↦ subCondCodes_lt c m hm) fun a c ↦ ?_
  dsimp only [step]; apply congrArg some
  match h : c.unpair.1 with
  | 0 => simp [hf0 a c h]
  | 1 => simp [subCondCodes, h, hf1 a c h]
  | 2 => simp [subCondCodes, h, hf2 a c h]
  | 3 => simp [subCondCodes, h, hf3 a c h]
  | 4 => simp [subCondCodes, h, hf4 a c h]
  | k + 5 =>
    have h5 : 5 ≤ c.unpair.1 := by omega
    simp [hfd a c h5]

/-- `isCondCode` is primitive recursive. -/
theorem primrec_isCondCode : Primrec isCondCode := by
  have hf : Primrec₂ fun (_ : PUnit.{1}) (c : ℕ) ↦ isCondCode c := by
    refine primrec₂_condCode_rec (fun (_ : PUnit.{1}) ↦ isCondCode)
      (fun _ _ ↦ true) (fun _ _ b ↦ b) (fun _ _ b₁ b₂ ↦ b₁ && b₂)
      (fun _ _ b₁ b₂ ↦ b₁ && b₂) (fun _ _ b ↦ b) (fun _ _ ↦ false)
      (Primrec.const true).to₂
      (Primrec.snd.comp Primrec.snd)
      (Primrec.and.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
      (Primrec.and.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
      (Primrec.snd.comp Primrec.snd)
      (Primrec.const false).to₂
      ?_ ?_ ?_ ?_ ?_ ?_
    · intro _ c hc; rw [isCondCode, decodeCondFormula]; simp [hc]
    · intro _ c hc; rw [isCondCode, decodeCondFormula]; simp [hc, isCondCode]
    · intro _ c hc
      rw [isCondCode, decodeCondFormula]
      simp only [hc, Nat.reduceEqDiff, ↓reduceIte, ↓reduceDIte, isCondCode]
      cases decodeCondFormula c.unpair.2.unpair.1 <;>
        cases decodeCondFormula c.unpair.2.unpair.2 <;> rfl
    · intro _ c hc
      rw [isCondCode, decodeCondFormula]
      simp only [hc, Nat.reduceEqDiff, ↓reduceIte, ↓reduceDIte, isCondCode]
      cases decodeCondFormula c.unpair.2.unpair.1 <;>
        cases decodeCondFormula c.unpair.2.unpair.2 <;> rfl
    · intro _ c hc; rw [isCondCode, decodeCondFormula]; simp [hc, isCondCode]
    · intro _ c h5
      rw [isCondCode, show c = Nat.pair c.unpair.1 c.unpair.2 from (Nat.pair_unpair c).symm,
        decodeCondFormula_pair_ge_five h5]; rfl
  exact hf.comp (Primrec.const PUnit.unit) Primrec.id

/-- `Encodable` instance on `CondFormula` via `encodeCondFormula` and `decodeCondFormula`. -/
instance instEncodableCondFormula : Encodable CondFormula where
  encode := encodeCondFormula
  decode := decodeCondFormula
  encodek := decodeCondFormula_encodeCondFormula

@[simp, grind =] theorem encode_condFormula_eq (φ : CondFormula) :
    Encodable.encode φ = encodeCondFormula φ := by rfl

@[simp, grind =] theorem decode_condFormula_eq (n : ℕ) :
    Encodable.decode (α := CondFormula) n = decodeCondFormula n := by rfl

/-- `Primcodable` instance on `CondFormula`. -/
instance instPrimcodableCondFormula : Primcodable CondFormula where
  toEncodable := instEncodableCondFormula
  prim := by
    have hp : Primrec (fun c : ℕ ↦ if isCondCode c = true then c + 1 else 0) :=
      Primrec.ite (Primrec.eq.comp primrec_isCondCode (.const true)) .succ (.const 0)
    refine (Primrec.nat_iff.mp hp).of_eq fun c ↦ ?_
    change _ = Encodable.encode (decodeCondFormula c)
    cases h : decodeCondFormula c with
    | none => simp [isCondCode, h]
    | some φ =>
      simp only [isCondCode, h, Option.isSome_some, ↓reduceIte, Encodable.encode_some,
        encode_condFormula_eq]
      exact congrArg (· + 1) (encodeCondFormula_of_decodeCondFormula c φ h).symm

/-! ### 3. Code Combinators and Strict Subformula Monotonicity -/

/-- Code-level constructor for an atomic formula. -/
def condAtomCode (idx argsCode : ℕ) : ℕ := Nat.pair 0 (Nat.pair idx argsCode)

theorem condAtomCode_def (idx argsCode : ℕ) :
    condAtomCode idx argsCode = Nat.pair 0 (Nat.pair idx argsCode) := by rfl

/-- Code-level constructor for negation `¬ φ`. -/
def condNegCode (c : ℕ) : ℕ := Nat.pair 1 c

theorem condNegCode_def (c : ℕ) : condNegCode c = Nat.pair 1 c := by rfl

/-- Code-level constructor for material implication `φ → ψ`. -/
def condImpCode (c₁ c₂ : ℕ) : ℕ := Nat.pair 2 (Nat.pair c₁ c₂)

theorem condImpCode_def (c₁ c₂ : ℕ) : condImpCode c₁ c₂ = Nat.pair 2 (Nat.pair c₁ c₂) := by rfl

/-- Code-level constructor for conditional `φ > ψ`. -/
def condCondCode (c₁ c₂ : ℕ) : ℕ := Nat.pair 3 (Nat.pair c₁ c₂)

theorem condCondCode_def (c₁ c₂ : ℕ) : condCondCode c₁ c₂ = Nat.pair 3 (Nat.pair c₁ c₂) := by rfl

/-- Code-level constructor for universal quantification `∀ x φ`. -/
def condAllCode (x c : ℕ) : ℕ := Nat.pair 4 (Nat.pair x c)

theorem condAllCode_def (x c : ℕ) : condAllCode x c = Nat.pair 4 (Nat.pair x c) := by rfl

/-- Code-level constructor for disjunction `φ ∨ ψ`. -/
def condOrCode (c₁ c₂ : ℕ) : ℕ := condImpCode (condNegCode c₁) c₂

theorem condOrCode_def (c₁ c₂ : ℕ) : condOrCode c₁ c₂ = condImpCode (condNegCode c₁) c₂ := by rfl

/-- Code-level constructor for conjunction `φ ∧ ψ`. -/
def condAndCode (c₁ c₂ : ℕ) : ℕ := condNegCode (condImpCode c₁ (condNegCode c₂))

theorem condAndCode_def (c₁ c₂ : ℕ) :
    condAndCode c₁ c₂ = condNegCode (condImpCode c₁ (condNegCode c₂)) := by rfl

/-- Code-level constructor for biconditional `φ ↔ ψ`. -/
def condIffCode (c₁ c₂ : ℕ) : ℕ := condAndCode (condImpCode c₁ c₂) (condImpCode c₂ c₁)

theorem condIffCode_def (c₁ c₂ : ℕ) :
    condIffCode c₁ c₂ = condAndCode (condImpCode c₁ c₂) (condImpCode c₂ c₁) := by rfl

/-- Code-level constructor for existential quantification `∃ x φ`. -/
def condExCode (x c : ℕ) : ℕ := condNegCode (condAllCode x (condNegCode c))

theorem condExCode_def (x c : ℕ) :
    condExCode x c = condNegCode (condAllCode x (condNegCode c)) := by rfl

/-- Code of `CondFormula.top`. -/
def condTopCode : ℕ :=
  let a := condAllCode 0 (condAtomCode 0 (Encodable.encode ([0] : List ℕ)))
  condImpCode a a

theorem condTopCode_def :
    condTopCode =
      condImpCode (condAllCode 0 (condAtomCode 0 (Encodable.encode ([0] : List ℕ))))
        (condAllCode 0 (condAtomCode 0 (Encodable.encode ([0] : List ℕ)))) := by rfl

/-- Code of `CondFormula.bot`. -/
def condBotCode : ℕ := condNegCode condTopCode

theorem condBotCode_def : condBotCode = condNegCode condTopCode := by rfl

/-- Code-level constructor for necessity `□ φ`. -/
def condBoxCode (c : ℕ) : ℕ := condCondCode (condNegCode c) condBotCode

theorem condBoxCode_def (c : ℕ) : condBoxCode c = condCondCode (condNegCode c) condBotCode := by
  rfl

/-- Code-level constructor for possibility `◇ φ`. -/
def condDiaCode (c : ℕ) : ℕ := condNegCode (condCondCode c condBotCode)

theorem condDiaCode_def (c : ℕ) : condDiaCode c = condNegCode (condCondCode c condBotCode) := by
  rfl

@[simp, grind =] theorem condAtomCode_eq_encodeCondFormula (n idx : ℕ) (args : Fin n → ℕ) :
    condAtomCode idx (Encodable.encode (List.ofFn args)) =
      encodeCondFormula (.atom n idx args) := by rfl

@[simp, grind =] theorem condNegCode_encodeCondFormula (φ : CondFormula) :
    condNegCode (encodeCondFormula φ) = encodeCondFormula φ.neg := by rfl

@[simp, grind =] theorem condImpCode_encodeCondFormula (φ ψ : CondFormula) :
    condImpCode (encodeCondFormula φ) (encodeCondFormula ψ) =
      encodeCondFormula (φ.imp ψ) := by rfl

@[simp, grind =] theorem condCondCode_encodeCondFormula (φ ψ : CondFormula) :
    condCondCode (encodeCondFormula φ) (encodeCondFormula ψ) =
      encodeCondFormula (φ.cond ψ) := by rfl

@[simp, grind =] theorem condAllCode_encodeCondFormula (x : ℕ) (φ : CondFormula) :
    condAllCode x (encodeCondFormula φ) = encodeCondFormula (.all x φ) := by rfl

@[simp, grind =] theorem condOrCode_encodeCondFormula (φ ψ : CondFormula) :
    condOrCode (encodeCondFormula φ) (encodeCondFormula ψ) =
      encodeCondFormula (φ.or ψ) := by
  rw [CondFormula.or_def, encodeCondFormula_imp, encodeCondFormula_neg, condOrCode_def,
    condImpCode_def, condNegCode_def]

@[simp, grind =] theorem condAndCode_encodeCondFormula (φ ψ : CondFormula) :
    condAndCode (encodeCondFormula φ) (encodeCondFormula ψ) =
      encodeCondFormula (φ.and ψ) := by
  simp only [CondFormula.and_def, encodeCondFormula_neg, encodeCondFormula_imp,
    condAndCode_def, condNegCode_def, condImpCode_def]

@[simp, grind =] theorem condIffCode_encodeCondFormula (φ ψ : CondFormula) :
    condIffCode (encodeCondFormula φ) (encodeCondFormula ψ) =
      encodeCondFormula (φ.iff ψ) := by
  rw [CondFormula.iff_def, ← condAndCode_encodeCondFormula, ← condImpCode_encodeCondFormula,
    ← condImpCode_encodeCondFormula, condIffCode_def]

@[simp, grind =] theorem condExCode_encodeCondFormula (x : ℕ) (φ : CondFormula) :
    condExCode x (encodeCondFormula φ) = encodeCondFormula (.ex x φ) := by
  simp only [CondFormula.ex_def, encodeCondFormula_neg, encodeCondFormula_all,
    condExCode_def, condNegCode_def, condAllCode_def]

@[simp, grind =] theorem condTopCode_eq_encodeCondFormula :
    condTopCode = encodeCondFormula CondFormula.top := by
  rw [condTopCode_def, CondFormula.top_def, CondFormula.closedAtom_def]
  simp [condImpCode, condAllCode, condAtomCode]

@[simp, grind =] theorem condBotCode_eq_encodeCondFormula :
    condBotCode = encodeCondFormula CondFormula.bot := by
  rw [condBotCode_def, CondFormula.bot_def, encodeCondFormula_neg,
    ← condTopCode_eq_encodeCondFormula, condNegCode_def]

@[simp, grind =] theorem condBoxCode_encodeCondFormula (φ : CondFormula) :
    condBoxCode (encodeCondFormula φ) = encodeCondFormula φ.box := by
  rw [condBoxCode_def, CondFormula.box_def, encodeCondFormula_cond, encodeCondFormula_neg,
    condBotCode_eq_encodeCondFormula, condCondCode_def, condNegCode_def]

@[simp, grind =] theorem condDiaCode_encodeCondFormula (φ : CondFormula) :
    condDiaCode (encodeCondFormula φ) = encodeCondFormula φ.dia := by
  rw [condDiaCode_def, CondFormula.dia_def, encodeCondFormula_neg, encodeCondFormula_cond,
    condBotCode_eq_encodeCondFormula, condNegCode_def, condCondCode_def]

theorem lt_condNegCode (c : ℕ) : c < condNegCode c := by
  have := add_le_natPair 1 c; rw [condNegCode_def]; omega

theorem lt_condImpCode_left (c₁ c₂ : ℕ) : c₁ < condImpCode c₁ c₂ := by
  have := add_le_natPair c₁ c₂; have := add_le_natPair 2 (Nat.pair c₁ c₂)
  rw [condImpCode_def]; omega

theorem lt_condImpCode_right (c₁ c₂ : ℕ) : c₂ < condImpCode c₁ c₂ := by
  have := add_le_natPair c₁ c₂; have := add_le_natPair 2 (Nat.pair c₁ c₂)
  rw [condImpCode_def]; omega

theorem lt_condCondCode_left (c₁ c₂ : ℕ) : c₁ < condCondCode c₁ c₂ := by
  have := add_le_natPair c₁ c₂; have := add_le_natPair 3 (Nat.pair c₁ c₂)
  rw [condCondCode_def]; omega

theorem lt_condCondCode_right (c₁ c₂ : ℕ) : c₂ < condCondCode c₁ c₂ := by
  have := add_le_natPair c₁ c₂; have := add_le_natPair 3 (Nat.pair c₁ c₂)
  rw [condCondCode_def]; omega

theorem lt_condAllCode_left (x c : ℕ) : x < condAllCode x c := by
  have := add_le_natPair x c; have := add_le_natPair 4 (Nat.pair x c)
  rw [condAllCode_def]; omega

theorem lt_condAllCode_right (x c : ℕ) : c < condAllCode x c := by
  have := add_le_natPair x c; have := add_le_natPair 4 (Nat.pair x c)
  rw [condAllCode_def]; omega

theorem lt_condOrCode_left (c₁ c₂ : ℕ) : c₁ < condOrCode c₁ c₂ := by
  rw [condOrCode_def]; exact (lt_condNegCode c₁).trans (lt_condImpCode_left _ _)

theorem lt_condOrCode_right (c₁ c₂ : ℕ) : c₂ < condOrCode c₁ c₂ := by
  rw [condOrCode_def]; exact lt_condImpCode_right _ _

theorem lt_condAndCode_left (c₁ c₂ : ℕ) : c₁ < condAndCode c₁ c₂ := by
  rw [condAndCode_def]; exact (lt_condImpCode_left c₁ _).trans (lt_condNegCode _)

theorem lt_condAndCode_right (c₁ c₂ : ℕ) : c₂ < condAndCode c₁ c₂ := by
  rw [condAndCode_def]
  exact (lt_condNegCode c₂).trans ((lt_condImpCode_right _ _).trans (lt_condNegCode _))

theorem lt_condIffCode_left (c₁ c₂ : ℕ) : c₁ < condIffCode c₁ c₂ := by
  rw [condIffCode_def]; exact (lt_condImpCode_left c₁ c₂).trans (lt_condAndCode_left _ _)

theorem lt_condIffCode_right (c₁ c₂ : ℕ) : c₂ < condIffCode c₁ c₂ := by
  rw [condIffCode_def]; exact (lt_condImpCode_right c₁ c₂).trans (lt_condAndCode_left _ _)

theorem lt_condExCode_left (x c : ℕ) : x < condExCode x c := by
  rw [condExCode_def]; exact (lt_condAllCode_left x _).trans (lt_condNegCode _)

theorem lt_condExCode_right (x c : ℕ) : c < condExCode x c := by
  rw [condExCode_def]
  exact (lt_condNegCode c).trans ((lt_condAllCode_right x _).trans (lt_condNegCode _))

theorem lt_condBoxCode (c : ℕ) : c < condBoxCode c := by
  rw [condBoxCode_def]; exact (lt_condNegCode c).trans (lt_condCondCode_left _ _)

theorem lt_condDiaCode (c : ℕ) : c < condDiaCode c := by
  rw [condDiaCode_def]; exact (lt_condCondCode_left c _).trans (lt_condNegCode _)

theorem primrec₂_condAtomCode : Primrec₂ condAtomCode := by
  exact (Primrec₂.natPair.comp (.const 0) (Primrec₂.natPair.comp .fst .snd)).to₂

theorem primrec_condNegCode : Primrec condNegCode := by
  exact Primrec₂.natPair.comp (.const 1) Primrec.id

theorem primrec₂_condImpCode : Primrec₂ condImpCode := by
  exact (Primrec₂.natPair.comp (.const 2) (Primrec₂.natPair.comp .fst .snd)).to₂

theorem primrec₂_condCondCode : Primrec₂ condCondCode := by
  exact (Primrec₂.natPair.comp (.const 3) (Primrec₂.natPair.comp .fst .snd)).to₂

theorem primrec₂_condAllCode : Primrec₂ condAllCode := by
  exact (Primrec₂.natPair.comp (.const 4) (Primrec₂.natPair.comp .fst .snd)).to₂

theorem primrec₂_condOrCode : Primrec₂ condOrCode := by
  exact (primrec₂_condImpCode.comp (primrec_condNegCode.comp .fst) .snd).to₂

theorem primrec₂_condAndCode : Primrec₂ condAndCode := by
  exact (primrec_condNegCode.comp (primrec₂_condImpCode.comp .fst
    (primrec_condNegCode.comp .snd))).to₂

theorem primrec₂_condIffCode : Primrec₂ condIffCode := by
  exact (primrec₂_condAndCode.comp (primrec₂_condImpCode.comp .fst .snd)
    (primrec₂_condImpCode.comp .snd .fst)).to₂

theorem primrec₂_condExCode : Primrec₂ condExCode := by
  exact (primrec_condNegCode.comp (primrec₂_condAllCode.comp .fst
    (primrec_condNegCode.comp .snd))).to₂

theorem primrec_condBoxCode : Primrec condBoxCode := by
  exact primrec₂_condCondCode.comp primrec_condNegCode (.const condBotCode)

theorem primrec_condDiaCode : Primrec condDiaCode := by
  exact primrec_condNegCode.comp (primrec₂_condCondCode.comp Primrec.id (.const condBotCode))

theorem primrec_condFormula_neg : Primrec CondFormula.neg := by
  refine Primrec.encode_iff.mp ((primrec_condNegCode.comp Primrec.encode).of_eq fun _ ↦ ?_); simp

theorem primrec₂_condFormula_imp : Primrec₂ CondFormula.imp := by
  refine Primrec₂.encode_iff.mp ((primrec₂_condImpCode.comp (Primrec.encode.comp .fst)
    (Primrec.encode.comp .snd)).to₂.of_eq fun _ _ ↦ ?_); simp

theorem primrec₂_condFormula_cond : Primrec₂ CondFormula.cond := by
  refine Primrec₂.encode_iff.mp ((primrec₂_condCondCode.comp (Primrec.encode.comp .fst)
    (Primrec.encode.comp .snd)).to₂.of_eq fun _ _ ↦ ?_); simp

theorem primrec₂_condFormula_all : Primrec₂ CondFormula.all := by
  refine Primrec₂.encode_iff.mp ((primrec₂_condAllCode.comp .fst
    (Primrec.encode.comp .snd)).to₂.of_eq fun _ _ ↦ ?_); simp

theorem primrec₂_condFormula_or : Primrec₂ CondFormula.or := by
  refine Primrec₂.encode_iff.mp ((primrec₂_condOrCode.comp (Primrec.encode.comp .fst)
    (Primrec.encode.comp .snd)).to₂.of_eq fun _ _ ↦ ?_); simp

theorem primrec₂_condFormula_and : Primrec₂ CondFormula.and := by
  refine Primrec₂.encode_iff.mp ((primrec₂_condAndCode.comp (Primrec.encode.comp .fst)
    (Primrec.encode.comp .snd)).to₂.of_eq fun _ _ ↦ ?_); simp

theorem primrec₂_condFormula_iff : Primrec₂ CondFormula.iff := by
  refine Primrec₂.encode_iff.mp ((primrec₂_condIffCode.comp (Primrec.encode.comp .fst)
    (Primrec.encode.comp .snd)).to₂.of_eq fun _ _ ↦ ?_); simp

theorem primrec₂_condFormula_ex : Primrec₂ CondFormula.ex := by
  refine Primrec₂.encode_iff.mp ((primrec₂_condExCode.comp .fst
    (Primrec.encode.comp .snd)).to₂.of_eq fun _ _ ↦ ?_); simp

theorem primrec_condFormula_box : Primrec CondFormula.box := by
  refine Primrec.encode_iff.mp ((primrec_condBoxCode.comp Primrec.encode).of_eq fun _ ↦ ?_); simp

theorem primrec_condFormula_dia : Primrec CondFormula.dia := by
  refine Primrec.encode_iff.mp ((primrec_condDiaCode.comp Primrec.encode).of_eq fun _ ↦ ?_); simp

/-! ### 4. Logic Codes, Recursive Enumerability, and Non-Vacuity Witnesses -/

/-- The predicate on `ℕ` of Gödel codes of formulas belonging to a logic `L : Set CondFormula`. -/
def logicCodes (L : Set CondFormula) : ℕ → Prop :=
  fun n ↦ ∃ φ, encodeCondFormula φ = n ∧ φ ∈ L

theorem logicCodes_def (L : Set CondFormula) :
    logicCodes L = fun n ↦ ∃ φ, encodeCondFormula φ = n ∧ φ ∈ L := by rfl

@[grind =] theorem logicCodes_iff (L : Set CondFormula) (n : ℕ) :
    logicCodes L n ↔ ∃ φ, encodeCondFormula φ = n ∧ φ ∈ L := by rfl

@[simp, grind =] theorem logicCodes_encodeCondFormula_iff (L : Set CondFormula) (φ : CondFormula) :
    logicCodes L (encodeCondFormula φ) ↔ φ ∈ L :=
  ⟨fun ⟨_, hψ, hmem⟩ ↦ encodeCondFormula_injective hψ ▸ hmem, fun h ↦ ⟨φ, rfl, h⟩⟩

/-- A set of conditional formulas `L` is recursively enumerable as a predicate on `CondFormula`
if and only if its Gödel-code predicate `logicCodes L` on `ℕ` is recursively enumerable. -/
theorem rePred_mem_iff_rePred_logicCodes (L : Set CondFormula) :
    REPred (· ∈ L) ↔ REPred (logicCodes L) := by
  constructor
  · intro hL
    have hbind : Partrec fun n : ℕ ↦
        (Part.ofOption (Encodable.decode (α := CondFormula) n)).bind
          fun φ ↦ Part.assert (φ ∈ L) fun _ ↦ Part.some () :=
      Partrec.bind (Computable.ofOption Computable.decode)
        (hL.comp Computable.snd).to₂
    refine hbind.of_eq fun n ↦ Part.ext fun u ↦ ?_
    simp only [Part.mem_bind_iff, Part.mem_ofOption, Part.mem_assert_iff, Part.mem_some_iff,
      decode_condFormula_eq, logicCodes_iff]
    constructor
    · rintro ⟨φ, hφ, hmem, _⟩
      exact ⟨⟨φ, (decodeCondFormula_eq_some_iff n φ).1 hφ, hmem⟩, trivial⟩
    · rintro ⟨⟨φ, hφ, hmem⟩, _⟩
      exact ⟨φ, (decodeCondFormula_eq_some_iff n φ).2 hφ, hmem, trivial⟩
  · intro hC
    refine (hC.comp (Primrec.encode (α := CondFormula)).to_comp).of_eq fun φ ↦
      Part.ext fun u ↦ ?_
    change (u ∈ Part.assert (logicCodes L (encodeCondFormula φ)) fun _ ↦ Part.some ()) ↔
      (u ∈ Part.assert (φ ∈ L) fun _ ↦ Part.some ())
    simp

/-- Non-vacuity positive witness: `condTopCode` is recognized as a valid formula code. -/
theorem isCondCode_condTopCode : isCondCode condTopCode = true := by
  rw [isCondCode_iff]
  exact ⟨CondFormula.top, condTopCode_eq_encodeCondFormula.symm⟩

/-- Non-vacuity negative witness: any Cantor pair with tag `5` is rejected by `isCondCode`. -/
theorem isCondCode_pair_five_eq_false (b : ℕ) : isCondCode (Nat.pair 5 b) = false := by
  rw [isCondCode_def, decodeCondFormula_pair_ge_five (le_refl 5), Option.isSome_none]

end ConditionalLogic
