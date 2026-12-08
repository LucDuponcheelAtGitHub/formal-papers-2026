module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qian Chen, Tenyo Takahashi, "Most
   Properties are Undecidable for Transitive Tense Logics", arXiv:2606.31863,
   https://arxiv.org/abs/2606.31863, DOI: https://doi.org/10.4204/EPTCS.447.11. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.NeighborhoodModal.CanonicalModel
public import Mathlib.Computability.Primrec.List
public import Mathlib.ModelTheory.Graph

/-!
# Normal Tense Logics, Bounded Neighborhoods, Frames, and Canonical Tense Models

Gödel-numbering (`Primcodable`) and primitive recursiveness for `MultiModal.Formula`, variable
support (`Formula.varsOf`) and renaming (`Formula.mapVar`), tense operators (`futBox`, `futDia`,
`pastBox`, `pastDia`, iterated modalities, `deltaIter`, `nablaIter`, `tenseRel`, `tenseSharp`,
`relPow`), `logicKt` ($\mathbf{K}_t$) and `logicK4t` ($\mathbf{K4}_t$), `TenseKripkeFrame`,
`TenseGeneralFrame`, and `canonicalTenseFrame`.
-/

public section
universe u v w w'
namespace MultiModal

section FormulaCoding
/-! ### Primitive Recursive Coding of Multimodal Formulas -/
namespace Formula
section Coding
variable {I P : Type*} [Encodable I] [Encodable P]
/-- Gödel encoding `encodeNat` of a multimodal formula as a natural number. -/
@[expose] def encodeNat : Formula I P → ℕ
  | .bot => 0 | .var p => 5 * Encodable.encode p + 1 | .neg φ => 5 * encodeNat φ + 2
  | .and φ ψ => 5 * Nat.pair (encodeNat φ) (encodeNat ψ) + 3
  | .box i φ => 5 * Nat.pair (Encodable.encode i) (encodeNat φ) + 4

lemma encodeNat_def (φ : Formula I P) : encodeNat φ = match φ with
    | .bot => 0 | .var p => 5 * Encodable.encode p + 1 | .neg ψ => 5 * encodeNat ψ + 2
    | .and ψ χ => 5 * Nat.pair (encodeNat ψ) (encodeNat χ) + 3
    | .box i ψ => 5 * Nat.pair (Encodable.encode i) (encodeNat ψ) + 4 := by cases φ <;> rfl

/-- Partial decoding helper for multimodal formulas. -/
def decodeNatAux : ℕ → Option (Formula I P)
  | 0 => some .bot
  | m + 1 => let q := (m + 1) / 5; let r := (m + 1) % 5
    if r = 1 then (Encodable.decode (α := P) q).map .var
    else if r = 2 then (decodeNatAux q).map .neg else if r = 3 then
      (decodeNatAux q.unpair.1).bind fun φ ↦ (decodeNatAux q.unpair.2).map (.and φ)
    else if r = 4 then
      (Encodable.decode (α := I) q.unpair.1).bind fun i ↦ (decodeNatAux q.unpair.2).map (.box i)
    else none
termination_by n => n
decreasing_by
  all_goals exact lt_of_le_of_lt (by first | exact le_rfl | exact Nat.unpair_left_le _ |
    exact Nat.unpair_right_le _) (Nat.div_lt_self (Nat.succ_pos _) (by decide))

private lemma decodeNatAux_encodeNat (φ : Formula I P) : decodeNatAux (encodeNat φ) = some φ := by
  have hd : ∀ n k, k < 5 → (5 * n + k) / 5 = n ∧ (5 * n + k) % 5 = k := fun _ _ _ ↦ by omega
  induction φ with
  | bot => rw [encodeNat, decodeNatAux]
  | var _ => simp [encodeNat, decodeNatAux, (hd _ 1 (by decide)).1, (hd _ 1 (by decide)).2]
  | neg _ ih => rw [encodeNat, show 5 * encodeNat _ + 2 = (5 * encodeNat _ + 1) + 1 from rfl,
      decodeNatAux]; simp [(hd _ 2 (by decide)).1, (hd _ 2 (by decide)).2, ih]
  | and _ _ ih₁ ih₂ => rw [encodeNat, show 5 * _ + 3 = (5 * _ + 2) + 1 from rfl, decodeNatAux]
                       simp [(hd _ 3 (by decide)).1, (hd _ 3 (by decide)).2, ih₁, ih₂]
  | box _ _ ih => rw [encodeNat, show 5 * _ + 4 = (5 * _ + 3) + 1 from rfl, decodeNatAux]
                  simp [(hd _ 4 (by decide)).1, (hd _ 4 (by decide)).2, ih]

/-- Partial inverse `decodeVal` for `encodeNat`, validating round-trip equality. -/
@[expose] def decodeVal (n : ℕ) : Option (Formula I P) :=
  (decodeNatAux n).bind (Option.guard fun φ ↦ encodeNat φ = n)

lemma decodeVal_def (n : ℕ) : decodeVal (I := I) (P := P) n =
    (decodeNatAux n).bind (Option.guard fun φ ↦ encodeNat φ = n) := rfl

/-- Round-trip property for `encodeNat` and `decodeVal`. -/
theorem decodeVal_encodeNat (φ : Formula I P) : decodeVal (encodeNat φ) = some φ := by
  simp [decodeVal, decodeNatAux_encodeNat, Option.guard]

/-- Canonical `Encodable` Gödel numbering for multimodal formulas `Formula I P`. -/
instance instEncodable : Encodable (Formula I P) where
  encode := encodeNat; decode := decodeVal; encodek := decodeVal_encodeNat

@[simp] lemma encode_bot : Encodable.encode (bot : Formula I P) = 0 := rfl

@[simp] lemma encode_var (p : P) :
    Encodable.encode (var p : Formula I P) = 5 * Encodable.encode p + 1 := rfl

@[simp] lemma encode_neg (φ : Formula I P) :
    Encodable.encode φ.neg = 5 * Encodable.encode φ + 2 := rfl

@[simp] lemma encode_and (φ ψ : Formula I P) :
    Encodable.encode (φ.and ψ) = 5 * Nat.pair (Encodable.encode φ) (Encodable.encode ψ) + 3 := rfl

@[simp] lemma encode_box (i : I) (φ : Formula I P) :
    Encodable.encode (box i φ) = 5 * Nat.pair (Encodable.encode i) (Encodable.encode φ) + 4 := rfl

lemma encode_of_decode {n : ℕ} {φ : Formula I P} (h : Encodable.decode n = some φ) :
    Encodable.encode φ = n := by
  simp only [Encodable.decode, decodeVal, Option.bind_eq_some_iff, Option.guard] at h
  rcases h with ⟨_, _, hψ⟩; split_ifs at hψ with heq; cases hψ; exact of_decide_eq_true heq
end Coding

section PrimrecCoding
variable {I P : Type*} [Primcodable I] [Primcodable P]
private lemma primrec_decodeNatAux_map {α σ : Type*} [Primcodable α] [Primcodable σ]
    (F : α → Formula I P → σ) (z : α → σ) (v : α → P → σ) (n : α → σ → σ)
    (a : α → σ → σ → σ) (b : α → I → σ → σ) (hz : ∀ x, F x .bot = z x)
    (hv : ∀ x p, F x (.var p) = v x p) (hn : ∀ x φ, F x φ.neg = n x (F x φ))
    (ha : ∀ x φ ψ, F x (φ.and ψ) = a x (F x φ) (F x ψ))
    (hb : ∀ x i φ, F x (.box i φ) = b x i (F x φ)) (pz : Primrec z) (pv : Primrec₂ v)
    (pn : Primrec₂ n) (pa : Primrec fun p : α × σ × σ ↦ a p.1 p.2.1 p.2.2)
    (pb : Primrec fun p : α × I × σ ↦ b p.1 p.2.1 p.2.2) :
    Primrec₂ fun (x : α) (m : ℕ) ↦ (decodeNatAux (I := I) (P := P) m).map (F x) := by
  let stepFn : α × List (Option σ) → Option σ := fun p ↦
    let len := p.2.length; let q := len / 5; let r := len % 5
    if len = 0 then some (z p.1) else if r = 1 then (Encodable.decode (α := P) q).map (v p.1)
    else if r = 2 then (p.2.getD q none).map (n p.1) else if r = 3 then
      (p.2.getD q.unpair.1 none).bind fun y ↦ (p.2.getD q.unpair.2 none).map (a p.1 y)
    else if r = 4 then (Encodable.decode (α := I) q.unpair.1).bind fun i ↦
      (p.2.getD q.unpair.2 none).map (b p.1 i) else none
  have hstepFn : Primrec stepFn := by
    have hl : Primrec fun p : α × List (Option σ) ↦ p.2.length := Primrec.list_length.comp .snd
    have hq := Primrec.nat_div.comp hl (.const 5); have hr := Primrec.nat_mod.comp hl (.const 5)
    have hq1 := Primrec.fst.comp (Primrec.unpair.comp hq)
    have hg := (Primrec.list_getD (none : Option σ)).comp .snd hq
    have hg1 := (Primrec.list_getD (none : Option σ)).comp .snd hq1
    have hg2 := (Primrec.list_getD (none : Option σ)).comp .snd
      (Primrec.snd.comp (Primrec.unpair.comp hq))
    have hpa : Primrec₂ fun (p : (α × List (Option σ)) × σ) (u : σ) ↦ a p.1.1 p.2 u :=
      Primrec.to₂ <| pa.comp <| Primrec.pair (Primrec.fst.comp (Primrec.fst.comp .fst))
        (Primrec.pair (Primrec.snd.comp .fst) .snd)
    have hpb : Primrec₂ fun (p : (α × List (Option σ)) × I) (u : σ) ↦ b p.1.1 p.2 u :=
      Primrec.to₂ <| pb.comp <| Primrec.pair (Primrec.fst.comp (Primrec.fst.comp .fst))
        (Primrec.pair (Primrec.snd.comp .fst) .snd)
    exact (Primrec.ite (Primrec.eq.comp hl (.const 0)) (Primrec.option_some.comp (pz.comp .fst))
      <| Primrec.ite (Primrec.eq.comp hr (.const 1)) (Primrec.option_map (Primrec.decode.comp hq)
        (pv.comp (Primrec.fst.comp .fst) .snd).to₂)
      <| Primrec.ite (Primrec.eq.comp hr (.const 2)) (Primrec.option_map hg
        (pn.comp (Primrec.fst.comp .fst) .snd).to₂)
      <| Primrec.ite (Primrec.eq.comp hr (.const 3)) (Primrec.option_bind hg1 <| Primrec.to₂ <|
        Primrec.option_map (hg2.comp .fst) hpa)
      <| Primrec.ite (Primrec.eq.comp hr (.const 4)) (Primrec.option_bind (Primrec.decode.comp hq1)
        <| Primrec.to₂ <| Primrec.option_map (hg2.comp .fst) hpb)
        (.const (none : Option σ))).of_eq fun _ ↦ rfl
  refine Primrec.nat_strong_rec _ (Primrec.to₂ (Primrec.option_some_iff.mpr hstepFn)) fun x m ↦ ?_
  simp only [stepFn, List.length_map, List.length_range]
  have hget : ∀ k < m, ((List.range m).map fun j ↦ (decodeNatAux (I := I) (P := P) j).map
      (F x)).getD k none = (decodeNatAux (I := I) (P := P) k).map (F x) := fun k hk ↦ by
    simp [List.getD_eq_getElem?_getD, hk]
  cases m with | zero => rw [decodeNatAux]; simp [hz] | succ k =>
    have hq : (k + 1) / 5 < k + 1 := Nat.div_lt_self (Nat.succ_pos k) (by decide)
    have h1 : ((k + 1) / 5).unpair.1 < k + 1 := lt_of_le_of_lt (Nat.unpair_left_le _) hq
    have h2 : ((k + 1) / 5).unpair.2 < k + 1 := lt_of_le_of_lt (Nat.unpair_right_le _) hq
    simp only [Nat.succ_ne_zero, ↓reduceIte]; rw [decodeNatAux]
    rcases hr : (k + 1) % 5 with _ | _ | _ | _ | _ | _
    · simp
    · simp only [↓reduceIte]; cases Encodable.decode (α := P) ((k + 1) / 5) <;> simp [hv]
    · simp only [↓reduceIte, hget _ hq]
      cases decodeNatAux (I := I) (P := P) ((k + 1) / 5) <;> simp [hn]
    · simp only [↓reduceIte, hget _ h1, hget _ h2]
      cases decodeNatAux (I := I) (P := P) ((k + 1) / 5).unpair.1 <;>
        cases decodeNatAux (I := I) (P := P) ((k + 1) / 5).unpair.2 <;> simp [ha]
    · simp only [↓reduceIte, hget _ h2]; cases Encodable.decode (α := I) ((k + 1) / 5).unpair.1 <;>
        cases decodeNatAux (I := I) (P := P) ((k + 1) / 5).unpair.2 <;> simp [hb]
    · omega

private lemma primrec_tag {α : Type*} [Primcodable α] (k c : ℕ) (f : α → ℕ) (hf : Primrec f) :
    Primrec (fun x ↦ k * f x + c) :=
  Primrec.nat_add.comp (Primrec.nat_mul.comp (.const k) hf) (.const c)

/-- Canonical `Primcodable` Gödel numbering for multimodal formulas `Formula I P`. -/
instance instPrimcodable : Primcodable (Formula I P) where
  prim := Primrec.nat_iff.mp <| by
    let aux : ℕ → ℕ := fun n ↦ Encodable.encode ((decodeNatAux (I := I) (P := P) n).map encodeNat)
    have haux : Primrec aux := Primrec.encode.comp <| (primrec_decodeNatAux_map (I := I) (P := P)
      (α := Unit) (σ := ℕ) (fun _ ↦ encodeNat) (fun _ ↦ 0) (fun _ p ↦ 5 * Encodable.encode p + 1)
      (fun _ c ↦ 5 * c + 2) (fun _ c₁ c₂ ↦ 5 * Nat.pair c₁ c₂ + 3)
      (fun _ i c ↦ 5 * Nat.pair (Encodable.encode i) c + 4) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
      (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (.const 0)
      (Primrec.to₂ <| primrec_tag 5 1 _ (Primrec.encode.comp .snd))
      (Primrec.to₂ <| primrec_tag 5 2 _ .snd) (primrec_tag 5 3 _ (Primrec₂.natPair.comp
        (Primrec.fst.comp .snd) (Primrec.snd.comp .snd))) (primrec_tag 5 4 _
        (Primrec₂.natPair.comp (Primrec.encode.comp (Primrec.fst.comp .snd))
          (Primrec.snd.comp .snd)))).comp (.const ()) .id
    refine (Primrec.ite (Primrec.eq.comp haux (Primrec.succ.comp .id))
      (Primrec.succ.comp .id) (.const 0)).of_eq fun n ↦ ?_
    change (if aux n = n + 1 then n + 1 else 0) = Encodable.encode (decodeVal (I := I) (P := P) n)
    rw [decodeVal_def]; rcases h : decodeNatAux (I := I) (P := P) n with _ | φ
    · simp [aux, h]
    · simp only [aux, h, Option.map_some, Encodable.encode_some, Option.bind_some, Option.guard]
      by_cases heq : encodeNat φ = n
      · simp only [heq, ↓reduceIte, decide_true, Encodable.encode_nat, Encodable.encode_some]
        exact congrArg Nat.succ heq.symm
      · simp [heq]

private lemma primrec₂_formulaRec {α σ : Type*} [Primcodable α] [Primcodable σ]
    (F : α → Formula I P → σ) (z : α → σ) (v : α → P → σ) (n : α → σ → σ)
    (a : α → σ → σ → σ) (b : α → I → σ → σ) (hz : ∀ x, F x .bot = z x)
    (hv : ∀ x p, F x (.var p) = v x p) (hn : ∀ x φ, F x φ.neg = n x (F x φ))
    (ha : ∀ x φ ψ, F x (φ.and ψ) = a x (F x φ) (F x ψ))
    (hb : ∀ x i φ, F x (.box i φ) = b x i (F x φ)) (pz : Primrec z) (pv : Primrec₂ v)
    (pn : Primrec₂ n) (pa : Primrec fun p : α × σ × σ ↦ a p.1 p.2.1 p.2.2)
    (pb : Primrec fun p : α × I × σ ↦ b p.1 p.2.1 p.2.2) : Primrec₂ F :=
  Primrec.to₂ <| Primrec.option_some_iff.mp <| ((primrec_decodeNatAux_map F z v n a b hz hv hn
    ha hb pz pv pn pa pb).comp .fst (Primrec.encode.comp .snd)).of_eq fun p ↦ by
      change (decodeNatAux (encodeNat p.2)).map (F p.1) = some (F p.1 p.2)
      rw [decodeNatAux_encodeNat]; rfl

theorem primrec_bot : Primrec (fun _ : Unit ↦ (bot : Formula I P)) := .const _

theorem primrec_var : Primrec (var : P → Formula I P) := Primrec.encode_iff.mp <|
  (primrec_tag 5 1 _ Primrec.encode).of_eq fun p ↦ (encode_var (I := I) p).symm

theorem primrec_neg : Primrec (neg : Formula I P → Formula I P) := Primrec.encode_iff.mp <|
  (primrec_tag 5 2 _ Primrec.encode).of_eq fun φ ↦ (encode_neg (I := I) (P := P) φ).symm

theorem primrec₂_and : Primrec₂ (and : Formula I P → Formula I P → Formula I P) :=
  Primrec.encode_iff.mp <| (primrec_tag 5 3 _ (Primrec₂.natPair.comp (Primrec.encode.comp .fst)
    (Primrec.encode.comp .snd))).of_eq fun p ↦ (encode_and (I := I) (P := P) p.1 p.2).symm

theorem primrec₂_box : Primrec₂ (box : I → Formula I P → Formula I P) := Primrec.encode_iff.mp <|
  (primrec_tag 5 4 _ (Primrec₂.natPair.comp (Primrec.encode.comp .fst)
    (Primrec.encode.comp .snd))).of_eq fun p ↦ (encode_box (I := I) (P := P) p.1 p.2).symm

theorem primrec_top : Primrec (fun _ : Unit ↦ (top : Formula I P)) := .const _

theorem primrec₂_or : Primrec₂ (or : Formula I P → Formula I P → Formula I P) := Primrec.to₂ <|
  primrec_neg.comp <| primrec₂_and.comp (primrec_neg.comp .fst) (primrec_neg.comp .snd)

theorem primrec₂_imp : Primrec₂ (imp : Formula I P → Formula I P → Formula I P) := Primrec.to₂ <|
  primrec_neg.comp <| primrec₂_and.comp .fst (primrec_neg.comp .snd)

theorem primrec₂_iff : Primrec₂ (iff : Formula I P → Formula I P → Formula I P) := Primrec.to₂ <|
  primrec₂_and.comp (primrec₂_imp.comp .fst .snd) (primrec₂_imp.comp .snd .fst)

theorem primrec₂_dia : Primrec₂ (dia : I → Formula I P → Formula I P) := Primrec.to₂ <|
  primrec_neg.comp <| primrec₂_box.comp .fst (primrec_neg.comp .snd)

theorem primrec_conjList : Primrec (conjList : List (Formula I P) → Formula I P) := by
  refine (Primrec.list_foldr .id (.const (top : Formula I P)) <| Primrec.to₂ <|
    primrec₂_and.comp (Primrec.fst.comp .snd) (Primrec.snd.comp .snd)).of_eq fun l ↦ ?_
  induction l with | nil => rfl | cons φ _ ih => change φ.and _ = _; rw [conjList_cons, ← ih]; rfl

theorem primrec_disjList : Primrec (disjList : List (Formula I P) → Formula I P) := by
  refine (Primrec.list_foldr .id (.const (bot : Formula I P)) <| Primrec.to₂ <|
    primrec₂_or.comp (Primrec.fst.comp .snd) (Primrec.snd.comp .snd)).of_eq fun l ↦ ?_
  induction l with | nil => rfl | cons φ _ ih => change φ.or _ = _; rw [disjList_cons, ← ih]; rfl
end PrimrecCoding

section SubstList
variable {I P P' : Type*}
/-- Simultaneous substitution along `pairs : List (P × Formula I P')` with fallback `fb`. -/
def substList [DecidableEq P] (pairs : List (P × Formula I P')) (fb : P → Formula I P')
    (φ : Formula I P) : Formula I P' :=
  φ.subst fun q ↦ match pairs.lookup q with | some χ => χ | none => fb q

lemma substList_def [DecidableEq P] (pairs : List (P × Formula I P')) (fb : P → Formula I P')
    (φ : Formula I P) : φ.substList pairs fb =
      φ.subst (fun q ↦ match pairs.lookup q with | some χ => χ | none => fb q) := by
  unfold substList; rfl
section SubstListSimp
variable [DecidableEq P] (pairs : List (P × Formula I P')) (fb : P → Formula I P')
@[simp, grind =] theorem substList_bot :
    (bot : Formula I P).substList pairs fb = .bot := by rw [substList_def]; rfl

@[simp, grind =] theorem substList_var (q : P) : (var q : Formula I P).substList pairs fb =
    match pairs.lookup q with | some χ => χ | none => fb q := by rw [substList_def]; rfl

@[simp, grind =] theorem substList_neg (φ : Formula I P) :
    φ.neg.substList pairs fb = (φ.substList pairs fb).neg := by rw [substList_def]; rfl

@[simp, grind =] theorem substList_and (φ ψ : Formula I P) : (φ.and ψ).substList pairs fb =
    (φ.substList pairs fb).and (ψ.substList pairs fb) := by simp [substList_def]

@[simp, grind =] theorem substList_box (i : I) (φ : Formula I P) :
    (box i φ).substList pairs fb = .box i (φ.substList pairs fb) := by rw [substList_def]; rfl
end SubstListSimp
/-- Simultaneous finitary substitution `Formula.substList` is primitive recursive. -/
theorem primrec₂_substList [Primcodable I] [Primcodable P] [DecidableEq P] [Primcodable P']
    (fb : P → Formula I P') (hfb : Primrec fb) : Primrec₂ (fun
      (pairs : List (P × Formula I P')) (φ : Formula I P) ↦ φ.substList pairs fb) :=
  primrec₂_formulaRec (fun pairs φ ↦ φ.substList pairs fb) (fun _ ↦ .bot)
    (fun pairs q ↦ Option.casesOn (pairs.lookup q) (fb q) id) (fun _ ↦ neg) (fun _ ↦ and)
    (fun _ ↦ box) (fun _ ↦ substList_bot _ _)
    (fun pairs p ↦ by simp only [substList_var]; cases pairs.lookup p <;> rfl)
    (fun _ _ ↦ substList_neg _ _ _) (fun _ _ _ ↦ substList_and _ _ _ _)
    (fun _ _ _ ↦ substList_box _ _ _ _) (.const (bot : Formula I P'))
    (Primrec.to₂ <| Primrec.option_casesOn (Primrec.listLookup.comp .snd .fst)
      (hfb.comp .snd) Primrec₂.right) (primrec_neg.comp .snd).to₂
    (primrec₂_and.comp (Primrec.fst.comp .snd) (Primrec.snd.comp .snd))
    (primrec₂_box.comp (Primrec.fst.comp .snd) (Primrec.snd.comp .snd))

/-- Single-variable substitution `fun (φ, p, ψ) ↦ φ.substSingle p ψ` is primitive recursive. -/
theorem primrec_substSingle [Primcodable I] [Primcodable P] :
    Primrec (fun x : Formula I P × P × Formula I P ↦ x.1.substSingle x.2.1 x.2.2) := by
  classical
  refine ((primrec₂_substList (var : P → Formula I P) primrec_var).comp (Primrec.list_cons.comp
    (Primrec.pair (Primrec.fst.comp .snd) (Primrec.snd.comp .snd)) (.const [])) .fst).of_eq
    fun ⟨φ, p, ψ⟩ ↦ ?_
  simp only [substList_def, List.lookup_cons, List.lookup_nil, substSingle_def]; congr 1; funext q
  by_cases hqp : q = p <;> simp [hqp, beq_false_of_ne]

/-- Simultaneous finitary substitution along `σ : Fin n → Formula I P` is primitive recursive. -/
theorem primrec₂_substFin [Primcodable I] [Primcodable P] {n : ℕ} :
    Primrec₂ (fun (σ : Fin n → Formula I P) (φ : Formula I (Fin n)) ↦ φ.subst σ) := by
  refine ((primrec₂_substList (fun _ : Fin n ↦ (bot : Formula I P))
      (Primrec.const (bot : Formula I P))).comp
    ((Primrec.list_ofFn fun i : Fin n ↦ Primrec.pair (.const i)
      (Primrec.fin_app.comp .id (.const i))).comp .fst) .snd).of_eq fun ⟨σ, φ⟩ ↦ ?_
  simp only [substList_def]; congr 1; funext q
  have hm : ∀ l : List (Fin n), q ∈ l → (l.map fun i ↦ (i, σ i)).lookup q = some (σ q) := by
    intro l hl; induction l with | nil => cases hl | cons a _ ih =>
      simp only [List.map_cons, List.lookup_cons]; by_cases hqa : q = a; · subst hqa; simp
      · simp only [beq_false_of_ne hqa]; exact ih ((List.mem_cons.mp hl).resolve_left hqa)
  have hl := hm (List.finRange n) (List.mem_finRange q); rw [← List.ofFn_eq_map] at hl; simp [hl]
end SubstList
end Formula
end FormulaCoding

section VariableSupportAndRenaming
/-! ### Variable Support and Variable Renaming -/
namespace Formula
section VarsOf
variable {I P : Type*} [DecidableEq P]
/-- Finite support `φ.varsOf` of propositional variables occurring in `φ`. -/
def varsOf : Formula I P → Finset P
  | .bot => ∅ | .var p => {p} | .neg φ => φ.varsOf
  | .and φ ψ => φ.varsOf ∪ ψ.varsOf | .box _ φ => φ.varsOf

lemma varsOf_def (φ : Formula I P) : φ.varsOf = match φ with
    | .bot => ∅ | .var p => {p} | .neg ψ => ψ.varsOf
    | .and ψ χ => ψ.varsOf ∪ χ.varsOf | .box _ ψ => ψ.varsOf := by cases φ <;> rw [varsOf]

@[simp, grind =] theorem varsOf_bot : (bot : Formula I P).varsOf = ∅ := by rw [varsOf_def]

@[simp, grind =] theorem varsOf_var (p : P) : (var p : Formula I P).varsOf = {p} := by
  rw [varsOf_def]

@[simp, grind =] theorem varsOf_neg (φ : Formula I P) : φ.neg.varsOf = φ.varsOf := by
  rw [varsOf_def]

@[simp, grind =] theorem varsOf_and (φ ψ : Formula I P) :
    (φ.and ψ).varsOf = φ.varsOf ∪ ψ.varsOf := by rw [varsOf_def]

@[simp, grind =] theorem varsOf_box (i : I) (φ : Formula I P) :
    (box i φ).varsOf = φ.varsOf := by rw [varsOf_def]

@[simp, grind =] theorem varsOf_top : (top : Formula I P).varsOf = ∅ := by simp [top_def]

@[simp, grind =] theorem varsOf_or (φ ψ : Formula I P) :
    (φ.or ψ).varsOf = φ.varsOf ∪ ψ.varsOf := by simp [or_def]

@[simp, grind =] theorem varsOf_imp (φ ψ : Formula I P) :
    (φ.imp ψ).varsOf = φ.varsOf ∪ ψ.varsOf := by simp [imp_def]

@[simp, grind =] theorem varsOf_iff (φ ψ : Formula I P) :
    (φ.iff ψ).varsOf = φ.varsOf ∪ ψ.varsOf := by simp [iff_def, Finset.union_comm]

@[simp, grind =] theorem varsOf_dia (i : I) (φ : Formula I P) :
    (dia i φ).varsOf = φ.varsOf := by simp [dia_def]

/-- Kripke truth sets depend only on the valuation values of variables in `φ.varsOf`. -/
theorem kripkeTruthSet_congr_varsOf {W : Type*} {R : I → SetRel W W} {V₁ V₂ : P → Set W}
    {φ : Formula I P} (h : ∀ p ∈ φ.varsOf, V₁ p = V₂ p) :
    φ.kripkeTruthSet R V₁ = φ.kripkeTruthSet R V₂ := by
  induction φ with
  | bot => rfl | var p => exact h p (Finset.mem_singleton_self p)
  | neg ψ ih =>
    rw [kripkeTruthSet_def, kripkeTruthSet_def (φ := ψ.neg)]; exact congrArg compl (ih h)
  | and ψ χ ih₁ ih₂ =>
    rw [kripkeTruthSet_def, kripkeTruthSet_def (φ := ψ.and χ)]
    exact congrArg₂ (· ∩ ·) (ih₁ fun p hp ↦ h p (Finset.mem_union_left _ hp))
      (ih₂ fun p hp ↦ h p (Finset.mem_union_right _ hp))
  | box i ψ ih => rw [kripkeTruthSet_def, kripkeTruthSet_def (φ := .box i ψ)]; ext; simp [ih h]

/-- Kripke satisfaction depends only on the valuation values of variables in `φ.varsOf`. -/
theorem kripkeSatisfies_congr_varsOf {W : Type*} {R : I → SetRel W W} {V₁ V₂ : P → Set W}
    {w : W} {φ : Formula I P} (h : ∀ p ∈ φ.varsOf, V₁ p = V₂ p) :
    φ.KripkeSatisfies R V₁ w ↔ φ.KripkeSatisfies R V₂ w := by
  simp only [kripkeSatisfies_def, kripkeTruthSet_congr_varsOf h]
end VarsOf

section MapVar
variable {I P P' : Type*} (f : P → P')
/-- Variable renaming `φ.mapVar f := φ.subst (Formula.var ∘ f)` along `f : P → P'`. -/
def mapVar (φ : Formula I P) : Formula I P' := φ.subst (var ∘ f)

lemma mapVar_def (φ : Formula I P) : φ.mapVar f = φ.subst (var ∘ f) := by unfold mapVar; rfl

@[simp, grind =] theorem mapVar_bot : (bot : Formula I P).mapVar f = .bot := by simp [mapVar_def]

@[simp, grind =] theorem mapVar_var (p : P) :
    (var p : Formula I P).mapVar f = .var (f p) := by simp [mapVar_def]

@[simp, grind =] theorem mapVar_neg (φ : Formula I P) :
    φ.neg.mapVar f = (φ.mapVar f).neg := by simp [mapVar_def]

@[simp, grind =] theorem mapVar_and (φ ψ : Formula I P) :
    (φ.and ψ).mapVar f = (φ.mapVar f).and (ψ.mapVar f) := by simp [mapVar_def]

@[simp, grind =] theorem mapVar_box (i : I) (φ : Formula I P) :
    (box i φ).mapVar f = .box i (φ.mapVar f) := by simp [mapVar_def]

@[simp, grind =] theorem mapVar_top : (top : Formula I P).mapVar f = .top := by simp [mapVar_def]

@[simp, grind =] theorem mapVar_or (φ ψ : Formula I P) :
    (φ.or ψ).mapVar f = (φ.mapVar f).or (ψ.mapVar f) := by simp [mapVar_def]

@[simp, grind =] theorem mapVar_imp (φ ψ : Formula I P) :
    (φ.imp ψ).mapVar f = (φ.mapVar f).imp (ψ.mapVar f) := by simp [mapVar_def]

@[simp, grind =] theorem mapVar_iff (φ ψ : Formula I P) :
    (φ.iff ψ).mapVar f = (φ.mapVar f).iff (ψ.mapVar f) := by simp [mapVar_def]

@[simp, grind =] theorem mapVar_dia (i : I) (φ : Formula I P) :
    (dia i φ).mapVar f = .dia i (φ.mapVar f) := by simp [mapVar_def]

@[simp] theorem mapVar_id (φ : Formula I P) : φ.mapVar id = φ := by simp [mapVar_def]

@[simp] theorem mapVar_comp {P'' : Type*} (g : P' → P'') (φ : Formula I P) :
    φ.mapVar (g ∘ f) = (φ.mapVar f).mapVar g := by
  simp [mapVar_def, subst_comp, Function.comp_def]

/-- Kripke satisfaction under variable renaming `φ.mapVar f` pulls back the valuation
along `f`. -/
theorem kripkeSatisfies_mapVar {W : Type*} {R : I → SetRel W W} {V : P' → Set W} {w : W}
    {φ : Formula I P} :
    (φ.mapVar f).KripkeSatisfies R V w ↔ φ.KripkeSatisfies R (fun p ↦ V (f p)) w := by
  rw [mapVar_def, kripkeSatisfies_subst]; simp [kripkeTruthSet_def]
end MapVar
end Formula
/-- Every normal multimodal logic is closed under variable renaming `Formula.mapVar f`. -/
theorem mem_normalLogic_mapVar {I P : Type*} {Λ : Set (Formula I P)} (hΛ : IsNormalLogic Λ)
    (f : P → P) {φ : Formula I P} (hφ : φ ∈ Λ) : φ.mapVar f ∈ Λ :=
  hΛ.subst_closed hφ (Formula.var ∘ f)

/-- An injective variable renaming `f : P → P'` maps `normalLogicClosure Γ` into
`normalLogicClosure (Formula.mapVar f '' Γ)`. -/
theorem mapVar_mem_normalLogicClosure {I P P' : Type*} {Γ : Set (Formula I P)} {f : P → P'}
    (hf : Function.Injective f) {φ : Formula I P} (hφ : φ ∈ normalLogicClosure Γ) :
    φ.mapVar f ∈ normalLogicClosure (Formula.mapVar f '' Γ) := by
  have hN := isNormalLogic_normalLogicClosure (Formula.mapVar f '' Γ)
  induction hφ with
  | mem_gen h => exact subset_normalLogicClosure _ ⟨_, h, rfl⟩
  | taut h => exact hN.taut _ (h.subst _) | k_axiom i _ _ => exact hN.k_axiom i _ _
  | mp _ _ ih₁ ih₂ => exact hN.mp ih₁ ih₂ | nec i _ ih => exact hN.nec i ih
  | @subst _ _ σ ih =>
    classical
    let τ : P' → Formula I P' := fun q ↦
      if h : ∃ p, f p = q then (σ h.choose).mapVar f else .var q
    have hc : ∀ {χ : Formula I P}, (χ.mapVar f).subst τ = (χ.subst σ).mapVar f := fun {χ} ↦ by
      induction χ with
      | bot => rfl
      | var p => have hex : ∃ p', f p' = f p := ⟨p, rfl⟩; simp [τ, hex, hf hex.choose_spec]
      | neg _ ihχ | box _ _ ihχ => simp [ihχ] | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]
    exact hc ▸ hN.subst_closed ih τ
end VariableSupportAndRenaming

section TenseOperators
/-! ### Tense Modal Operators and Accessibility Pairs -/
namespace Formula
section Defs
variable {P : Type*}
/-- Future necessity modality index `0 : Fin 2` ($\Box$). -/
def futIdx : Fin 2 := 0

lemma futIdx_def : futIdx = (0 : Fin 2) := by unfold futIdx; rfl

/-- Past necessity modality index `1 : Fin 2` ($\blacksquare$). -/
def pastIdx : Fin 2 := 1

lemma pastIdx_def : pastIdx = (1 : Fin 2) := by unfold pastIdx; rfl

/-- Future necessity $\Box \varphi := \Box_0 \varphi$. -/
def futBox (φ : Formula (Fin 2) P) : Formula (Fin 2) P := .box futIdx φ

lemma futBox_def (φ : Formula (Fin 2) P) : φ.futBox = .box 0 φ := by unfold futBox futIdx; rfl

/-- Future possibility $\Diamond \varphi := \Diamond_0 \varphi$. -/
def futDia (φ : Formula (Fin 2) P) : Formula (Fin 2) P := .dia futIdx φ

lemma futDia_def (φ : Formula (Fin 2) P) : φ.futDia = .dia 0 φ := by unfold futDia futIdx; rfl

/-- Past necessity $\blacksquare \varphi := \Box_1 \varphi$. -/
def pastBox (φ : Formula (Fin 2) P) : Formula (Fin 2) P := .box pastIdx φ

lemma pastBox_def (φ : Formula (Fin 2) P) : φ.pastBox = .box 1 φ := by unfold pastBox pastIdx; rfl

/-- Past possibility $\blacklozenge \varphi := \Diamond_1 \varphi$. -/
def pastDia (φ : Formula (Fin 2) P) : Formula (Fin 2) P := .dia pastIdx φ

lemma pastDia_def (φ : Formula (Fin 2) P) : φ.pastDia = .dia 1 φ := by unfold pastDia pastIdx; rfl

/-- Iterated future necessity $\Box^n \varphi$. -/
def boxIter : ℕ → Formula (Fin 2) P → Formula (Fin 2) P
  | 0, φ => φ | n + 1, φ => (boxIter n φ).futBox

@[simp, grind =] theorem boxIter_zero (φ : Formula (Fin 2) P) : boxIter 0 φ = φ := by rw [boxIter]

@[simp, grind =] theorem boxIter_succ (n : ℕ) (φ : Formula (Fin 2) P) :
    boxIter (n + 1) φ = (boxIter n φ).futBox := by rw [boxIter]

lemma boxIter_def (n : ℕ) (φ : Formula (Fin 2) P) :
    boxIter n φ = Nat.rec φ (fun _ ψ ↦ ψ.futBox) n := by induction n <;> simp [*]

/-- Iterated future possibility $\Diamond^n \varphi$. -/
def diaIter : ℕ → Formula (Fin 2) P → Formula (Fin 2) P
  | 0, φ => φ | n + 1, φ => (diaIter n φ).futDia

@[simp, grind =] theorem diaIter_zero (φ : Formula (Fin 2) P) : diaIter 0 φ = φ := by rw [diaIter]

@[simp, grind =] theorem diaIter_succ (n : ℕ) (φ : Formula (Fin 2) P) :
    diaIter (n + 1) φ = (diaIter n φ).futDia := by rw [diaIter]

lemma diaIter_def (n : ℕ) (φ : Formula (Fin 2) P) :
    diaIter n φ = Nat.rec φ (fun _ ψ ↦ ψ.futDia) n := by induction n <;> simp [*]

/-- Iterated past necessity $\blacksquare^n \varphi$. -/
def pastBoxIter : ℕ → Formula (Fin 2) P → Formula (Fin 2) P
  | 0, φ => φ | n + 1, φ => (pastBoxIter n φ).pastBox

@[simp, grind =] theorem pastBoxIter_zero (φ : Formula (Fin 2) P) :
    pastBoxIter 0 φ = φ := by rw [pastBoxIter]

@[simp, grind =] theorem pastBoxIter_succ (n : ℕ) (φ : Formula (Fin 2) P) :
    pastBoxIter (n + 1) φ = (pastBoxIter n φ).pastBox := by rw [pastBoxIter]

lemma pastBoxIter_def (n : ℕ) (φ : Formula (Fin 2) P) :
    pastBoxIter n φ = Nat.rec φ (fun _ ψ ↦ ψ.pastBox) n := by induction n <;> simp [*]

/-- Iterated past possibility $\blacklozenge^n \varphi$. -/
def pastDiaIter : ℕ → Formula (Fin 2) P → Formula (Fin 2) P
  | 0, φ => φ | n + 1, φ => (pastDiaIter n φ).pastDia

@[simp, grind =] theorem pastDiaIter_zero (φ : Formula (Fin 2) P) :
    pastDiaIter 0 φ = φ := by rw [pastDiaIter]

@[simp, grind =] theorem pastDiaIter_succ (n : ℕ) (φ : Formula (Fin 2) P) :
    pastDiaIter (n + 1) φ = (pastDiaIter n φ).pastDia := by rw [pastDiaIter]

lemma pastDiaIter_def (n : ℕ) (φ : Formula (Fin 2) P) :
    pastDiaIter n φ = Nat.rec φ (fun _ ψ ↦ ψ.pastDia) n := by induction n <;> simp [*]

/-- Bounded-radius symmetric neighborhood formula $\Delta^{\le n} \varphi$:
$\Delta^{\le 0} \varphi := \varphi$,
$\Delta^{\le k+1} \varphi := \Delta^{\le k}\varphi \lor (\Diamond \Delta^{\le k}\varphi \lor
\blacklozenge \Delta^{\le k}\varphi)$. -/
def deltaIter : ℕ → Formula (Fin 2) P → Formula (Fin 2) P
  | 0, φ => φ
  | n + 1, φ => (deltaIter n φ).or (((deltaIter n φ).futDia).or ((deltaIter n φ).pastDia))

@[simp, grind =] theorem deltaIter_zero (φ : Formula (Fin 2) P) : deltaIter 0 φ = φ := by
  rw [deltaIter]

@[simp, grind =] theorem deltaIter_succ (n : ℕ) (φ : Formula (Fin 2) P) : deltaIter (n + 1) φ =
    (deltaIter n φ).or (((deltaIter n φ).futDia).or ((deltaIter n φ).pastDia)) := by rw [deltaIter]

lemma deltaIter_def (n : ℕ) (φ : Formula (Fin 2) P) : deltaIter n φ =
    Nat.rec φ (fun _ ψ ↦ ψ.or (ψ.futDia.or ψ.pastDia)) n := by induction n <;> simp [*]

/-- Dual bounded-radius universal formula $\nabla^{\le n} \varphi := \neg \Delta^{\le n} \neg
\varphi$. -/
def nablaIter (n : ℕ) (φ : Formula (Fin 2) P) : Formula (Fin 2) P := (deltaIter n φ.neg).neg

lemma nablaIter_def (n : ℕ) (φ : Formula (Fin 2) P) :
    nablaIter n φ = (deltaIter n φ.neg).neg := by unfold nablaIter; rfl
end Defs
end Formula
/-- Bimodal Kripke relation pair `(0 ↦ R, 1 ↦ R.inv)` associated with `R : SetRel W W`. -/
def tenseRel {W : Type*} (R : SetRel W W) : Fin 2 → SetRel W W | ⟨0, _⟩ => R | ⟨1, _⟩ => R.inv

lemma tenseRel_def {W : Type*} (R : SetRel W W) :
    tenseRel R = fun i : Fin 2 ↦ match i.val with | 0 => R | _ => R.inv := by
  ext ⟨_ | _ | n, hn⟩ _ <;> [unfold tenseRel; unfold tenseRel; omega] <;> rfl

@[simp, grind =] theorem tenseRel_zero {W : Type*} (R : SetRel W W) :
    tenseRel R 0 = R := by rw [tenseRel_def]; rfl

@[simp, grind =] theorem tenseRel_one {W : Type*} (R : SetRel W W) :
    tenseRel R 1 = R.inv := by rw [tenseRel_def]; rfl

/-- Symmetric reflexive closure $R_\sharp := {=} \cup R \cup R^{-1}$ of `R : SetRel W W`. -/
def tenseSharp {W : Type*} (R : SetRel W W) : SetRel W W :=
  {p : W × W | p.1 = p.2 ∨ (p.1, p.2) ∈ R ∨ (p.2, p.1) ∈ R}

lemma tenseSharp_def {W : Type*} (R : SetRel W W) :
    tenseSharp R = {p : W × W | p.1 = p.2 ∨ (p.1, p.2) ∈ R ∨ (p.2, p.1) ∈ R} := by
  unfold tenseSharp; rfl

@[simp, grind =] theorem mem_tenseSharp_iff {W : Type*} {R : SetRel W W} {x y : W} :
    (x, y) ∈ tenseSharp R ↔ x = y ∨ (x, y) ∈ R ∨ (y, x) ∈ R := by
  rw [tenseSharp_def, Set.mem_ofPred_eq]

theorem tenseSharp_refl {W : Type*} (R : SetRel W W) (w : W) : (w, w) ∈ tenseSharp R :=
  mem_tenseSharp_iff.mpr (Or.inl rfl)

theorem tenseSharp_symm {W : Type*} {R : SetRel W W} {x y : W} (h : (x, y) ∈ tenseSharp R) :
    (y, x) ∈ tenseSharp R := by
  rcases mem_tenseSharp_iff.mp h with rfl | h1 | h2
  · exact tenseSharp_refl R _
  · exact mem_tenseSharp_iff.mpr (Or.inr (Or.inr h1))
  · exact mem_tenseSharp_iff.mpr (Or.inr (Or.inl h2))

/-- Relational power $S^n$ for a homogeneous binary relation `S : SetRel W W`. -/
def relPow {W : Type*} (S : SetRel W W) : ℕ → SetRel W W
  | 0 => SetRel.id | n + 1 => S.comp (relPow S n)

@[simp, grind =] theorem relPow_zero {W : Type*} (S : SetRel W W) :
    relPow S 0 = SetRel.id := by rw [relPow]

@[simp, grind =] theorem relPow_succ {W : Type*} (S : SetRel W W) (n : ℕ) :
    relPow S (n + 1) = S.comp (relPow S n) := by rw [relPow]

lemma relPow_def {W : Type*} (S : SetRel W W) (n : ℕ) :
    relPow S n = (S.comp ·)^[n] SetRel.id := by
  induction n with | zero => simp | succ n ih => rw [relPow_succ, Function.iterate_succ_apply', ih]

theorem mem_relPow_succ_iff {W : Type*} {S : SetRel W W} {n : ℕ} {x y : W} :
    (x, y) ∈ relPow S (n + 1) ↔ ∃ z : W, (x, z) ∈ S ∧ (z, y) ∈ relPow S n := by
  simp [relPow_succ, SetRel.mem_comp]

theorem relPow_add {W : Type*} (S : SetRel W W) (m n : ℕ) :
    relPow S (m + n) = (relPow S m).comp (relPow S n) := by
  induction m with
  | zero => ext ⟨x, y⟩; simp
  | succ m ih =>
    ext ⟨x, y⟩; simp only [Nat.succ_add, relPow_succ, ih, SetRel.mem_comp]
    exact ⟨fun ⟨z, hxz, w, hzw, hwy⟩ ↦ ⟨w, ⟨z, hxz, hzw⟩, hwy⟩,
      fun ⟨w, ⟨z, hxz, hzw⟩, hwy⟩ ↦ ⟨z, hxz, w, hzw, hwy⟩⟩

theorem relPow_succ_right {W : Type*} (S : SetRel W W) (n : ℕ) :
    relPow S (n + 1) = (relPow S n).comp S := by
  rw [relPow_add]; ext ⟨x, y⟩; simp [SetRel.mem_comp]

theorem relPow_mono_of_refl {W : Type*} {S : SetRel W W} (hr : ∀ w : W, (w, w) ∈ S)
    {m n : ℕ} (hmn : m ≤ n) : relPow S m ⊆ relPow S n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  clear hmn
  induction k with
  | zero => simp
  | succ k ih =>
    intro ⟨x, y⟩ h; rw [← Nat.add_assoc, mem_relPow_succ_iff]; exact ⟨x, hr x, ih h⟩

theorem mem_relPow_tenseSharp_symm {W : Type*} {R : SetRel W W} {n : ℕ} {x y : W}
    (h : (x, y) ∈ relPow (tenseSharp R) n) : (y, x) ∈ relPow (tenseSharp R) n := by
  induction n generalizing x y with
  | zero => simp only [relPow_zero, SetRel.mem_id] at h ⊢; exact h.symm
  | succ n ih =>
    rw [mem_relPow_succ_iff] at h; rcases h with ⟨z, hxz, hzy⟩
    rw [relPow_succ_right, SetRel.mem_comp]; exact ⟨z, ih hzy, tenseSharp_symm hxz⟩

/-- Characterization of `relPow S n` via an `n`-step `S`-path `C : Fin (n + 1) → W`. -/
theorem mem_relPow_iff_exists_path {W : Type*} {S : SetRel W W} {n : ℕ} {x y : W} :
    (x, y) ∈ relPow S n ↔ ∃ C : Fin (n + 1) → W,
      C 0 = x ∧ C ⟨n, Nat.lt_succ_self n⟩ = y ∧ ∀ i : Fin n, (C i.castSucc, C i.succ) ∈ S := by
  induction n generalizing x with
  | zero =>
    simp only [relPow_zero, SetRel.mem_id]
    refine ⟨fun h ↦ ⟨fun _ ↦ x, rfl, h, fun i ↦ Fin.elim0 i⟩, fun ⟨C, h0, hn, _⟩ ↦ ?_⟩
    exact h0.symm.trans hn
  | succ n ih =>
    rw [mem_relPow_succ_iff]; refine ⟨fun ⟨z, hxz, hzy⟩ ↦ ?_, fun ⟨C, h0, hn, hst⟩ ↦ ?_⟩
    · obtain ⟨C', h0', hn', hst'⟩ := (ih (x := z)).mp hzy
      refine ⟨Fin.cons x C', rfl, ?_, fun i ↦ ?_⟩
      · exact (Fin.cons_succ (α := fun _ ↦ W) x C' ⟨n, Nat.lt_succ_self n⟩).trans hn'
      · induction i using Fin.cases with
        | zero => simpa using h0'.symm ▸ hxz
        | succ j => simpa using hst' j
    · refine ⟨C 1, ?_, (ih (x := C 1)).mpr ⟨fun i ↦ C i.succ, rfl, hn, fun i ↦ ?_⟩⟩
      · simpa [← h0] using hst 0
      · simpa using hst i.succ

/-- Characterization of `relPow (tenseSharp R) n` via a `k`-path with `k ≤ n`. -/
theorem mem_relPow_tenseSharp_iff_exists_short_path {W : Type*} {R : SetRel W W} {n : ℕ}
    {x y : W} : (x, y) ∈ relPow (tenseSharp R) n ↔ ∃ (k : ℕ) (_ : k ≤ n) (C : Fin (k + 1) → W),
      C 0 = x ∧ C ⟨k, Nat.lt_succ_self k⟩ = y ∧
        ∀ i : Fin k, (C i.castSucc, C i.succ) ∈ tenseSharp R :=
  ⟨fun h ↦ ⟨n, le_rfl, (mem_relPow_iff_exists_path.mp h)⟩, fun ⟨_, hk, C, h0, hn, hst⟩ ↦
    relPow_mono_of_refl (tenseSharp_refl R) hk (mem_relPow_iff_exists_path.mpr ⟨C, h0, hn, hst⟩)⟩
namespace Formula
section TenseOperatorSimp
variable {P P' W : Type*} {R : Fin 2 → SetRel W W} {V : P → Set W} {w : W}
@[simp, grind =] theorem kripkeSatisfies_futBox (φ : Formula (Fin 2) P) :
    φ.futBox.KripkeSatisfies R V w ↔ ∀ v : W, (w, v) ∈ R 0 → φ.KripkeSatisfies R V v := by
  simp [futBox_def]

@[simp, grind =] theorem kripkeSatisfies_futDia (φ : Formula (Fin 2) P) :
    φ.futDia.KripkeSatisfies R V w ↔ ∃ v : W, (w, v) ∈ R 0 ∧ φ.KripkeSatisfies R V v := by
  simp [futDia_def]

@[simp, grind =] theorem kripkeSatisfies_pastBox (φ : Formula (Fin 2) P) :
    φ.pastBox.KripkeSatisfies R V w ↔ ∀ v : W, (w, v) ∈ R 1 → φ.KripkeSatisfies R V v := by
  simp [pastBox_def]

@[simp, grind =] theorem kripkeSatisfies_pastDia (φ : Formula (Fin 2) P) :
    φ.pastDia.KripkeSatisfies R V w ↔ ∃ v : W, (w, v) ∈ R 1 ∧ φ.KripkeSatisfies R V v := by
  simp [pastDia_def]

@[simp, grind =] theorem subst_futBox (σ : P → Formula (Fin 2) P') (φ : Formula (Fin 2) P) :
    φ.futBox.subst σ = (φ.subst σ).futBox := by simp [futBox_def]

@[simp, grind =] theorem subst_futDia (σ : P → Formula (Fin 2) P') (φ : Formula (Fin 2) P) :
    φ.futDia.subst σ = (φ.subst σ).futDia := by simp [futDia_def]

@[simp, grind =] theorem subst_pastBox (σ : P → Formula (Fin 2) P') (φ : Formula (Fin 2) P) :
    φ.pastBox.subst σ = (φ.subst σ).pastBox := by simp [pastBox_def]

@[simp, grind =] theorem subst_pastDia (σ : P → Formula (Fin 2) P') (φ : Formula (Fin 2) P) :
    φ.pastDia.subst σ = (φ.subst σ).pastDia := by simp [pastDia_def]

@[simp, grind =] theorem subst_boxIter (σ : P → Formula (Fin 2) P') (n : ℕ)
    (φ : Formula (Fin 2) P) : (boxIter n φ).subst σ = boxIter n (φ.subst σ) := by
  induction n <;> simp [*]

@[simp, grind =] theorem subst_diaIter (σ : P → Formula (Fin 2) P') (n : ℕ)
    (φ : Formula (Fin 2) P) : (diaIter n φ).subst σ = diaIter n (φ.subst σ) := by
  induction n <;> simp [*]

@[simp, grind =] theorem subst_pastBoxIter (σ : P → Formula (Fin 2) P') (n : ℕ)
    (φ : Formula (Fin 2) P) : (pastBoxIter n φ).subst σ = pastBoxIter n (φ.subst σ) := by
  induction n <;> simp [*]

@[simp, grind =] theorem subst_pastDiaIter (σ : P → Formula (Fin 2) P') (n : ℕ)
    (φ : Formula (Fin 2) P) : (pastDiaIter n φ).subst σ = pastDiaIter n (φ.subst σ) := by
  induction n <;> simp [*]

@[simp, grind =] theorem subst_deltaIter (σ : P → Formula (Fin 2) P') (n : ℕ)
    (φ : Formula (Fin 2) P) : (deltaIter n φ).subst σ = deltaIter n (φ.subst σ) := by
  induction n <;> simp [*]

@[simp, grind =] theorem subst_nablaIter (σ : P → Formula (Fin 2) P') (n : ℕ)
    (φ : Formula (Fin 2) P) : (nablaIter n φ).subst σ = nablaIter n (φ.subst σ) := by
  simp [nablaIter_def]

@[simp, grind =] theorem mapVar_futBox (f : P → P') (φ : Formula (Fin 2) P) :
    φ.futBox.mapVar f = (φ.mapVar f).futBox := by simp [mapVar_def]

@[simp, grind =] theorem mapVar_futDia (f : P → P') (φ : Formula (Fin 2) P) :
    φ.futDia.mapVar f = (φ.mapVar f).futDia := by simp [mapVar_def]

@[simp, grind =] theorem mapVar_pastBox (f : P → P') (φ : Formula (Fin 2) P) :
    φ.pastBox.mapVar f = (φ.mapVar f).pastBox := by simp [mapVar_def]

@[simp, grind =] theorem mapVar_pastDia (f : P → P') (φ : Formula (Fin 2) P) :
    φ.pastDia.mapVar f = (φ.mapVar f).pastDia := by simp [mapVar_def]

@[simp, grind =] theorem mapVar_boxIter (f : P → P') (n : ℕ) (φ : Formula (Fin 2) P) :
    (boxIter n φ).mapVar f = boxIter n (φ.mapVar f) := by simp [mapVar_def]

@[simp, grind =] theorem mapVar_diaIter (f : P → P') (n : ℕ) (φ : Formula (Fin 2) P) :
    (diaIter n φ).mapVar f = diaIter n (φ.mapVar f) := by simp [mapVar_def]

@[simp, grind =] theorem mapVar_pastBoxIter (f : P → P') (n : ℕ) (φ : Formula (Fin 2) P) :
    (pastBoxIter n φ).mapVar f = pastBoxIter n (φ.mapVar f) := by simp [mapVar_def]

@[simp, grind =] theorem mapVar_pastDiaIter (f : P → P') (n : ℕ) (φ : Formula (Fin 2) P) :
    (pastDiaIter n φ).mapVar f = pastDiaIter n (φ.mapVar f) := by simp [mapVar_def]

@[simp, grind =] theorem mapVar_deltaIter (f : P → P') (n : ℕ) (φ : Formula (Fin 2) P) :
    (deltaIter n φ).mapVar f = deltaIter n (φ.mapVar f) := by simp [mapVar_def]

@[simp, grind =] theorem mapVar_nablaIter (f : P → P') (n : ℕ) (φ : Formula (Fin 2) P) :
    (nablaIter n φ).mapVar f = nablaIter n (φ.mapVar f) := by simp [mapVar_def]

@[simp, grind =] theorem varsOf_futBox [DecidableEq P] (φ : Formula (Fin 2) P) :
    φ.futBox.varsOf = φ.varsOf := by simp [futBox_def]

@[simp, grind =] theorem varsOf_futDia [DecidableEq P] (φ : Formula (Fin 2) P) :
    φ.futDia.varsOf = φ.varsOf := by simp [futDia_def]

@[simp, grind =] theorem varsOf_pastBox [DecidableEq P] (φ : Formula (Fin 2) P) :
    φ.pastBox.varsOf = φ.varsOf := by simp [pastBox_def]

@[simp, grind =] theorem varsOf_pastDia [DecidableEq P] (φ : Formula (Fin 2) P) :
    φ.pastDia.varsOf = φ.varsOf := by simp [pastDia_def]

@[simp, grind =] theorem varsOf_deltaIter [DecidableEq P] (n : ℕ) (φ : Formula (Fin 2) P) :
    (deltaIter n φ).varsOf = φ.varsOf := by induction n <;> simp [*]

@[simp, grind =] theorem varsOf_nablaIter [DecidableEq P] (n : ℕ) (φ : Formula (Fin 2) P) :
    (nablaIter n φ).varsOf = φ.varsOf := by simp [nablaIter_def]

private lemma kripkeSatisfies_iterBox (i : Fin 2) (op : Formula (Fin 2) P → Formula (Fin 2) P)
    (hop : ∀ ψ u, (op ψ).KripkeSatisfies R V u ↔ ∀ v, (u, v) ∈ R i → ψ.KripkeSatisfies R V v)
    (n : ℕ) (φ : Formula (Fin 2) P) (w : W) :
    (Nat.rec (motive := fun _ ↦ Formula (Fin 2) P) φ (fun _ ψ ↦ op ψ) n).KripkeSatisfies R V w ↔
      ∀ v : W, (w, v) ∈ ((R i).comp ·)^[n] SetRel.id → φ.KripkeSatisfies R V v := by
  induction n generalizing w with
  | zero => simp [SetRel.mem_id]
  | succ _ ih => simp [hop, ih, Function.iterate_succ_apply', SetRel.mem_comp]; aesop

private lemma kripkeSatisfies_iterDia (i : Fin 2) (op : Formula (Fin 2) P → Formula (Fin 2) P)
    (hop : ∀ ψ u, (op ψ).KripkeSatisfies R V u ↔ ∃ v, (u, v) ∈ R i ∧ ψ.KripkeSatisfies R V v)
    (n : ℕ) (φ : Formula (Fin 2) P) (w : W) :
    (Nat.rec (motive := fun _ ↦ Formula (Fin 2) P) φ (fun _ ψ ↦ op ψ) n).KripkeSatisfies R V w ↔
      ∃ v : W, (w, v) ∈ ((R i).comp ·)^[n] SetRel.id ∧ φ.KripkeSatisfies R V v := by
  induction n generalizing w with
  | zero => simp [SetRel.mem_id]
  | succ _ ih => simp [hop, ih, Function.iterate_succ_apply', SetRel.mem_comp]; aesop

/-- Kripke satisfaction of iterated future necessity `boxIter n φ`. -/
theorem kripkeSatisfies_boxIter (n : ℕ) (φ : Formula (Fin 2) P) : (boxIter n φ).KripkeSatisfies R
    V w ↔ ∀ v : W, (w, v) ∈ ((R 0).comp ·)^[n] SetRel.id → φ.KripkeSatisfies R V v :=
  boxIter_def n φ ▸ kripkeSatisfies_iterBox 0 futBox (fun _ _ ↦ kripkeSatisfies_futBox _) n φ w

/-- Kripke satisfaction of iterated future possibility `diaIter n φ`. -/
theorem kripkeSatisfies_diaIter (n : ℕ) (φ : Formula (Fin 2) P) : (diaIter n φ).KripkeSatisfies R
    V w ↔ ∃ v : W, (w, v) ∈ ((R 0).comp ·)^[n] SetRel.id ∧ φ.KripkeSatisfies R V v :=
  diaIter_def n φ ▸ kripkeSatisfies_iterDia 0 futDia (fun _ _ ↦ kripkeSatisfies_futDia _) n φ w

/-- Kripke satisfaction of iterated past necessity `pastBoxIter n φ`. -/
theorem kripkeSatisfies_pastBoxIter (n : ℕ) (φ : Formula (Fin 2) P) :
    (pastBoxIter n φ).KripkeSatisfies R V w ↔
      ∀ v : W, (w, v) ∈ ((R 1).comp ·)^[n] SetRel.id → φ.KripkeSatisfies R V v :=
  pastBoxIter_def n φ ▸ kripkeSatisfies_iterBox 1 _ (fun _ _ ↦ kripkeSatisfies_pastBox _) n φ w

/-- Kripke satisfaction of iterated past possibility `pastDiaIter n φ`. -/
theorem kripkeSatisfies_pastDiaIter (n : ℕ) (φ : Formula (Fin 2) P) :
    (pastDiaIter n φ).KripkeSatisfies R V w ↔
      ∃ v : W, (w, v) ∈ ((R 1).comp ·)^[n] SetRel.id ∧ φ.KripkeSatisfies R V v :=
  pastDiaIter_def n φ ▸ kripkeSatisfies_iterDia 1 _ (fun _ _ ↦ kripkeSatisfies_pastDia _) n φ w

/-- Kripke satisfaction of bounded-radius neighborhood `deltaIter n φ` over `tenseRel R`:
$(R, V), w \models \Delta^{\le n} \varphi \iff \exists v \in R_\sharp^n[w],\, (R, V), v \models
\varphi$. -/
theorem kripkeSatisfies_deltaIter {R : SetRel W W} (n : ℕ) (φ : Formula (Fin 2) P) :
    (deltaIter n φ).KripkeSatisfies (tenseRel R) V w ↔
      ∃ v : W, (w, v) ∈ relPow (tenseSharp R) n ∧ φ.KripkeSatisfies (tenseRel R) V v := by
  induction n generalizing w with
  | zero => simp [SetRel.mem_id]
  | succ n ih =>
    simp only [deltaIter_succ, kripkeSatisfies_or, kripkeSatisfies_futDia, kripkeSatisfies_pastDia,
      tenseRel_zero, tenseRel_one, SetRel.mem_inv, mem_relPow_succ_iff, mem_tenseSharp_iff]
    refine ⟨fun h ↦ ?_, fun ⟨v, ⟨z, hz, hzv⟩, hv⟩ ↦ ?_⟩
    · rcases h with h0 | ⟨z, hxz, hz⟩ | ⟨z, hzx, hz⟩
      · obtain ⟨v, hzv, hv⟩ := (ih (w := w)).mp h0; exact ⟨v, ⟨w, Or.inl rfl, hzv⟩, hv⟩
      · obtain ⟨v, hzv, hv⟩ := (ih (w := z)).mp hz; exact ⟨v, ⟨z, Or.inr (Or.inl hxz), hzv⟩, hv⟩
      · obtain ⟨v, hzv, hv⟩ := (ih (w := z)).mp hz; exact ⟨v, ⟨z, Or.inr (Or.inr hzx), hzv⟩, hv⟩
    · rcases hz with rfl | hxz | hzx
      · exact Or.inl (ih.mpr ⟨v, hzv, hv⟩)
      · exact Or.inr (Or.inl ⟨z, hxz, (ih (w := z)).mpr ⟨v, hzv, hv⟩⟩)
      · exact Or.inr (Or.inr ⟨z, hzx, (ih (w := z)).mpr ⟨v, hzv, hv⟩⟩)

/-- Kripke satisfaction of dual bounded-radius `nablaIter n φ` over `tenseRel R`:
$(R, V), w \models \nabla^{\le n} \varphi \iff \forall v \in R_\sharp^n[w],\, (R, V), v \models
\varphi$. -/
theorem kripkeSatisfies_nablaIter {R : SetRel W W} (n : ℕ) (φ : Formula (Fin 2) P) :
    (nablaIter n φ).KripkeSatisfies (tenseRel R) V w ↔
      ∀ v : W, (w, v) ∈ relPow (tenseSharp R) n → φ.KripkeSatisfies (tenseRel R) V v := by
  simp [nablaIter_def, kripkeSatisfies_deltaIter]
end TenseOperatorSimp
end Formula
end TenseOperators

section TenseLogics
/-! ### Minimal Tense Logics `logicKt`, `logicK4t`, and Syntactic Rules -/
section Logics
open Formula
variable {P : Type*}
/-- Minimal normal tense logic $\mathbf{K}_t$, generated by $\varphi \to \Box \blacklozenge
\varphi$ and $\varphi \to \blacksquare \Diamond \varphi$. -/
def logicKt : Set (Formula (Fin 2) P) := normalLogicClosure
    ({φ : Formula (Fin 2) P | ∃ ψ : Formula (Fin 2) P, φ = ψ.imp ψ.pastDia.futBox} ∪
      {φ : Formula (Fin 2) P | ∃ ψ : Formula (Fin 2) P, φ = ψ.imp ψ.futDia.pastBox})

lemma logicKt_def : (logicKt : Set (Formula (Fin 2) P)) = normalLogicClosure
    ({φ : Formula (Fin 2) P | ∃ ψ : Formula (Fin 2) P, φ = ψ.imp ψ.pastDia.futBox} ∪
      {φ : Formula (Fin 2) P | ∃ ψ : Formula (Fin 2) P, φ = ψ.imp ψ.futDia.pastBox}) := by
  unfold logicKt; rfl

/-- Minimal transitive normal tense logic $\mathbf{K4}_t := \mathbf{K}_t \oplus
(\Diamond \Diamond \varphi \to \Diamond \varphi)$. -/
def logicK4t : Set (Formula (Fin 2) P) := logicAddSet (logicKt : Set (Formula (Fin 2) P))
    {φ : Formula (Fin 2) P | ∃ ψ : Formula (Fin 2) P, φ = ψ.futDia.futDia.imp ψ.futDia}

lemma logicK4t_def : (logicK4t : Set (Formula (Fin 2) P)) = logicAddSet
    (logicKt : Set (Formula (Fin 2) P))
    {φ : Formula (Fin 2) P | ∃ ψ : Formula (Fin 2) P, φ = ψ.futDia.futDia.imp ψ.futDia} := by
  unfold logicK4t; rfl

theorem isNormalLogic_logicKt : IsNormalLogic (logicKt : Set (Formula (Fin 2) P)) := by
  rw [logicKt_def]; exact isNormalLogic_normalLogicClosure _

theorem isNormalLogic_logicK4t : IsNormalLogic (logicK4t : Set (Formula (Fin 2) P)) := by
  rw [logicK4t_def]; exact isNormalLogic_logicAddSet _ _

theorem logicKt_subset_logicK4t : (logicKt : Set (Formula (Fin 2) P)) ⊆ logicK4t := by
  rw [logicK4t_def]; exact Set.subset_union_left.trans (subset_normalLogicClosure _)

theorem mem_logicKt_futBox_pastDia (φ : Formula (Fin 2) P) : φ.imp φ.pastDia.futBox ∈
    (logicKt : Set (Formula (Fin 2) P)) := by
  rw [logicKt_def]; exact subset_normalLogicClosure _ (Or.inl ⟨φ, rfl⟩)

theorem mem_logicKt_pastBox_futDia (φ : Formula (Fin 2) P) : φ.imp φ.futDia.pastBox ∈
    (logicKt : Set (Formula (Fin 2) P)) := by
  rw [logicKt_def]; exact subset_normalLogicClosure _ (Or.inr ⟨φ, rfl⟩)

theorem mem_logicK4t_dia_dia_imp_dia (φ : Formula (Fin 2) P) : φ.futDia.futDia.imp φ.futDia ∈
    (logicK4t : Set (Formula (Fin 2) P)) := by
  rw [logicK4t_def]; exact subset_normalLogicClosure _ (Or.inr ⟨φ, rfl⟩)

/-- Single-variable axiom characterization of $\mathbf{K}_t$. -/
theorem logicKt_eq_logicAdd_var (p : P) : (logicKt : Set (Formula (Fin 2) P)) =
      logicAdd (logicAdd logicK ((var p).imp (var p).pastDia.futBox))
        ((var p).imp (var p).futDia.pastBox) := by
  have hkt := isNormalLogic_logicKt (P := P); rw [logicKt_def]
  refine Set.Subset.antisymm (normalLogicClosure_minimal ?_ (isNormalLogic_logicAdd _ _))
    (normalLogicClosure_minimal (Set.insert_subset (mem_logicKt_pastBox_futDia (.var p)) <|
      normalLogicClosure_minimal (Set.insert_subset (mem_logicKt_futBox_pastDia (.var p))
        (logicK_subset hkt)) hkt) hkt)
  rintro _ (⟨ψ, rfl⟩ | ⟨ψ, rfl⟩)
  · have h1 : (var p).imp (var p).pastDia.futBox ∈ logicAdd (logicAdd logicK
        ((var p).imp (var p).pastDia.futBox)) ((var p).imp (var p).futDia.pastBox) :=
      subset_normalLogicClosure _ (Set.mem_insert_of_mem _ (subset_normalLogicClosure _
        (Set.mem_insert _ _)))
    simpa using (isNormalLogic_logicAdd _ _).subst_closed h1 (fun _ ↦ ψ)
  · have h2 : (var p).imp (var p).futDia.pastBox ∈ logicAdd (logicAdd logicK
        ((var p).imp (var p).pastDia.futBox)) ((var p).imp (var p).futDia.pastBox) :=
      subset_normalLogicClosure _ (Set.mem_insert _ _)
    simpa using (isNormalLogic_logicAdd _ _).subst_closed h2 (fun _ ↦ ψ)

/-- Single-variable axiom characterization of $\mathbf{K4}_t$. -/
theorem logicK4t_eq_logicAdd_var (p : P) : (logicK4t : Set (Formula (Fin 2) P)) =
      logicAdd (logicKt : Set (Formula (Fin 2) P))
        ((var p).futDia.futDia.imp (var p).futDia) := by
  have hk4 := isNormalLogic_logicK4t (P := P); nth_rw 1 [logicK4t_def]
  refine Set.Subset.antisymm (normalLogicClosure_minimal ?_ (isNormalLogic_logicAdd _ _))
    (normalLogicClosure_minimal (Set.insert_subset (mem_logicK4t_dia_dia_imp_dia (.var p))
      logicKt_subset_logicK4t) hk4)
  rintro _ (hkt | ⟨ψ, rfl⟩)
  · exact subset_normalLogicClosure _ (Set.mem_insert_of_mem _ hkt)
  · have h1 : (var p).futDia.futDia.imp (var p).futDia ∈
        logicAdd (logicKt : Set (Formula (Fin 2) P)) _ :=
      subset_normalLogicClosure _ (Set.mem_insert _ _)
    simpa using (isNormalLogic_logicAdd _ _).subst_closed h1 (fun _ ↦ ψ)
end Logics
/-- Normal extensions $\mathrm{NExt}(L_0)$ of a modal/tense logic `L₀`. -/
def NExt {I P : Type*} (L₀ : Set (Formula I P)) : Set (Set (Formula I P)) :=
  {L | IsNormalLogic L ∧ L₀ ⊆ L}

lemma nExt_def {I P : Type*} (L₀ : Set (Formula I P)) :
    NExt L₀ = {L | IsNormalLogic L ∧ L₀ ⊆ L} := by unfold NExt; rfl

@[simp, grind =] theorem mem_nExt_iff {I P : Type*} {L₀ L : Set (Formula I P)} :
    L ∈ NExt L₀ ↔ IsNormalLogic L ∧ L₀ ⊆ L := by rw [nExt_def, Set.mem_ofPred_eq]
namespace IsNormalLogic
section TenseRules
open Formula
variable {P : Type*} {L : Set (Formula (Fin 2) P)}
private lemma mem_imp_not_not {I : Type*} {M : Set (Formula I P)} (hM : IsNormalLogic M)
    (φ : Formula I P) : φ.imp φ.neg.neg ∈ M := hM.taut _ fun _ ↦ by simp

private lemma mem_not_not_imp {I : Type*} {M : Set (Formula I P)} (hM : IsNormalLogic M)
    (φ : Formula I P) : φ.neg.neg.imp φ ∈ M := hM.taut _ fun _ ↦ by simp [Classical.not_not]

private lemma mem_box_neg_iff_dia_neg {I : Type*} {M : Set (Formula I P)} (hM : IsNormalLogic M)
    (i : I) (φ : Formula I P) : ((box i φ).neg).iff (dia i φ.neg) ∈ M :=
  have hm := hM.taut (φ.iff φ.neg.neg) fun _ ↦ by simp [Classical.not_not]
  have hb := hM.mem_iff_intro (hM.mem_box_mono i (hM.mem_iff_left hm))
    (hM.mem_box_mono i (hM.mem_iff_right hm))
  hM.mem_iff_intro (hM.mem_contrapose (hM.mem_iff_right hb))
    (hM.mem_contrapose (hM.mem_iff_left hb))

private lemma mem_adj_conv (hL : IsNormalLogic L) {i j : Fin 2}
    (hji : ∀ ψ : Formula (Fin 2) P, ψ.imp (box i (dia j ψ)) ∈ L)
    {φ ψ : Formula (Fin 2) P} (h : φ.imp (box j ψ) ∈ L) : (dia i φ).imp ψ ∈ L :=
  hL.mem_imp_trans (hL.mem_dia_mono i h) (hL.mem_imp_trans (hL.mem_dia_mono i
    (hL.mem_imp_trans (mem_imp_not_not hL _) (hL.mem_contrapose (hL.mem_iff_right
      (mem_box_neg_iff_dia_neg hL j ψ))))) (hL.mem_imp_trans (hL.mem_contrapose
    (hL.mem_box_mono i (mem_imp_not_not hL _))) (hL.mem_imp_trans (hL.mem_contrapose (hji ψ.neg))
    (mem_not_not_imp hL _))))

/-- Past/future adjunction in normal extensions of $\mathbf{K}_t$:
$\blacklozenge \varphi \to \psi \in L \iff \varphi \to \Box \psi \in L$. -/
theorem mem_pastDia_imp_iff_imp_futBox (hL : IsNormalLogic L) (hKt : logicKt ⊆ L)
    (φ ψ : Formula (Fin 2) P) : φ.pastDia.imp ψ ∈ L ↔ φ.imp ψ.futBox ∈ L :=
  ⟨fun h ↦ hL.mem_imp_trans (hKt (mem_logicKt_futBox_pastDia φ)) (hL.mem_box_mono futIdx h),
    fun h ↦ pastDia_def φ ▸ mem_adj_conv hL (fun χ ↦ by
        simpa [pastBox_def, futDia_def] using hKt (mem_logicKt_pastBox_futDia χ))
      (by simpa [futBox_def] using h)⟩

/-- Future/past adjunction in normal extensions of $\mathbf{K}_t$:
$\Diamond \varphi \to \psi \in L \iff \varphi \to \blacksquare \psi \in L$. -/
theorem mem_futDia_imp_iff_imp_pastBox (hL : IsNormalLogic L) (hKt : logicKt ⊆ L)
    (φ ψ : Formula (Fin 2) P) : φ.futDia.imp ψ ∈ L ↔ φ.imp ψ.pastBox ∈ L :=
  ⟨fun h ↦ hL.mem_imp_trans (hKt (mem_logicKt_pastBox_futDia φ)) (hL.mem_box_mono pastIdx h),
    fun h ↦ futDia_def φ ▸ mem_adj_conv hL (fun χ ↦ by
        simpa [futBox_def, pastDia_def] using hKt (mem_logicKt_futBox_pastDia χ))
      (by simpa [pastBox_def] using h)⟩

theorem mem_futDia_futDia_imp_futDia (hK4t : logicK4t ⊆ L) (φ : Formula (Fin 2) P) :
    φ.futDia.futDia.imp φ.futDia ∈ L := hK4t (mem_logicK4t_dia_dia_imp_dia φ)

theorem mem_futBox_imp_futBox_futBox (hL : IsNormalLogic L) (hK4t : logicK4t ⊆ L)
    (φ : Formula (Fin 2) P) : φ.futBox.imp φ.futBox.futBox ∈ L := by
  rw [futBox_def]
  exact hL.mem_imp_trans (hL.mem_imp_trans (mem_imp_not_not hL _) (hL.mem_contrapose
    (hL.mem_iff_right (mem_box_neg_iff_dia_neg hL 0 φ)))) (hL.mem_imp_trans (hL.mem_contrapose (by
      simpa [futDia_def] using mem_futDia_futDia_imp_futDia hK4t φ.neg))
    (hL.mem_imp_trans (hL.taut _ fun _ ↦ by simp [Classical.not_not]) (hL.mem_box_mono 0
      (hL.mem_imp_trans (hL.mem_contrapose (hL.mem_iff_left (mem_box_neg_iff_dia_neg hL 0 φ)))
        (mem_not_not_imp hL _)))))

theorem mem_pastBox_imp_pastBox_pastBox (hL : IsNormalLogic L) (hK4t : logicK4t ⊆ L)
    (φ : Formula (Fin 2) P) : φ.pastBox.imp φ.pastBox.pastBox ∈ L := by
  have hkt := logicKt_subset_logicK4t.trans hK4t
  exact (hL.mem_futDia_imp_iff_imp_pastBox hkt _ _).mp <| (hL.mem_futDia_imp_iff_imp_pastBox hkt _
    _).mp <| hL.mem_imp_trans (mem_futDia_futDia_imp_futDia hK4t φ.pastBox) <|
      (hL.mem_futDia_imp_iff_imp_pastBox hkt _ _).mpr (hL.taut _ fun _ ↦ by simp)

theorem mem_pastDia_pastDia_imp_pastDia (hL : IsNormalLogic L) (hK4t : logicK4t ⊆ L)
    (φ : Formula (Fin 2) P) : φ.pastDia.pastDia.imp φ.pastDia ∈ L :=
  have hkt := logicKt_subset_logicK4t.trans hK4t
  have h4 := (hL.mem_pastDia_imp_iff_imp_futBox hkt _ _).mp
    (hL.taut (φ.pastDia.imp φ.pastDia) fun _ ↦ by simp)
  (hL.mem_pastDia_imp_iff_imp_futBox hkt _ _).mpr <|
    (hL.mem_pastDia_imp_iff_imp_futBox hkt _ _).mpr <|
      hL.mem_imp_trans h4 (hL.mem_futBox_imp_futBox_futBox hK4t φ.pastDia)
end TenseRules
section CongruenceRules
variable {I P : Type*} {L : Set (Formula I P)}
theorem mem_iff_refl (hL : IsNormalLogic L) (φ : Formula I P) : φ.iff φ ∈ L :=
  hL.taut _ fun _ ↦ by simp

theorem mem_iff_symm (hL : IsNormalLogic L) {φ ψ : Formula I P} (h : φ.iff ψ ∈ L) :
    ψ.iff φ ∈ L := hL.mem_iff_intro (hL.mem_iff_right h) (hL.mem_iff_left h)

theorem mem_iff_trans (hL : IsNormalLogic L) {φ ψ χ : Formula I P} (h₁ : φ.iff ψ ∈ L)
    (h₂ : ψ.iff χ ∈ L) : φ.iff χ ∈ L :=
  hL.mem_iff_intro (hL.mem_imp_trans (hL.mem_iff_left h₁) (hL.mem_iff_left h₂))
    (hL.mem_imp_trans (hL.mem_iff_right h₂) (hL.mem_iff_right h₁))

theorem mem_iff_neg (hL : IsNormalLogic L) {φ ψ : Formula I P} (h : φ.iff ψ ∈ L) :
    φ.neg.iff ψ.neg ∈ L :=
  hL.mem_iff_intro (hL.mem_contrapose (hL.mem_iff_right h)) (hL.mem_contrapose (hL.mem_iff_left h))

theorem mem_iff_and (hL : IsNormalLogic L) {φ₁ φ₂ ψ₁ ψ₂ : Formula I P} (h₁ : φ₁.iff ψ₁ ∈ L)
    (h₂ : φ₂.iff ψ₂ ∈ L) : (φ₁.and φ₂).iff (ψ₁.and ψ₂) ∈ L :=
  hL.mp h₂ (hL.mp h₁ (hL.taut _ fun _ ↦ by simp; tauto))

theorem mem_iff_or (hL : IsNormalLogic L) {φ₁ φ₂ ψ₁ ψ₂ : Formula I P} (h₁ : φ₁.iff ψ₁ ∈ L)
    (h₂ : φ₂.iff ψ₂ ∈ L) : (φ₁.or φ₂).iff (ψ₁.or ψ₂) ∈ L :=
  hL.mem_iff_neg (hL.mem_iff_and (hL.mem_iff_neg h₁) (hL.mem_iff_neg h₂))

theorem mem_iff_imp (hL : IsNormalLogic L) {φ₁ φ₂ ψ₁ ψ₂ : Formula I P} (h₁ : φ₁.iff ψ₁ ∈ L)
    (h₂ : φ₂.iff ψ₂ ∈ L) : (φ₁.imp φ₂).iff (ψ₁.imp ψ₂) ∈ L :=
  hL.mem_iff_neg (hL.mem_iff_and h₁ (hL.mem_iff_neg h₂))

theorem mem_iff_box (hL : IsNormalLogic L) (i : I) {φ ψ : Formula I P} (h : φ.iff ψ ∈ L) :
    (Formula.box i φ).iff (Formula.box i ψ) ∈ L :=
  hL.mem_iff_intro (hL.mem_box_mono i (hL.mem_iff_left h))
    (hL.mem_box_mono i (hL.mem_iff_right h))

theorem mem_iff_dia (hL : IsNormalLogic L) (i : I) {φ ψ : Formula I P} (h : φ.iff ψ ∈ L) :
    (Formula.dia i φ).iff (Formula.dia i ψ) ∈ L :=
  hL.mem_iff_neg (hL.mem_iff_box i (hL.mem_iff_neg h))

theorem mem_iff_futBox {L : Set (Formula (Fin 2) P)} (hL : IsNormalLogic L)
    {φ ψ : Formula (Fin 2) P} (h : φ.iff ψ ∈ L) : φ.futBox.iff ψ.futBox ∈ L :=
  hL.mem_iff_box Formula.futIdx h

theorem mem_iff_futDia {L : Set (Formula (Fin 2) P)} (hL : IsNormalLogic L)
    {φ ψ : Formula (Fin 2) P} (h : φ.iff ψ ∈ L) : φ.futDia.iff ψ.futDia ∈ L :=
  hL.mem_iff_dia Formula.futIdx h

theorem mem_iff_pastBox {L : Set (Formula (Fin 2) P)} (hL : IsNormalLogic L)
    {φ ψ : Formula (Fin 2) P} (h : φ.iff ψ ∈ L) : φ.pastBox.iff ψ.pastBox ∈ L :=
  hL.mem_iff_box Formula.pastIdx h

theorem mem_iff_pastDia {L : Set (Formula (Fin 2) P)} (hL : IsNormalLogic L)
    {φ ψ : Formula (Fin 2) P} (h : φ.iff ψ ∈ L) : φ.pastDia.iff ψ.pastDia ∈ L :=
  hL.mem_iff_dia Formula.pastIdx h

theorem mem_iff_boxIter {L : Set (Formula (Fin 2) P)} (hL : IsNormalLogic L) (n : ℕ)
    {φ ψ : Formula (Fin 2) P} (h : φ.iff ψ ∈ L) :
    (Formula.boxIter n φ).iff (Formula.boxIter n ψ) ∈ L := by
  induction n <;> simp_all [hL.mem_iff_futBox]

theorem mem_iff_diaIter {L : Set (Formula (Fin 2) P)} (hL : IsNormalLogic L) (n : ℕ)
    {φ ψ : Formula (Fin 2) P} (h : φ.iff ψ ∈ L) :
    (Formula.diaIter n φ).iff (Formula.diaIter n ψ) ∈ L := by
  induction n <;> simp_all [hL.mem_iff_futDia]

theorem mem_iff_deltaIter {L : Set (Formula (Fin 2) P)} (hL : IsNormalLogic L) (n : ℕ)
    {φ ψ : Formula (Fin 2) P} (h : φ.iff ψ ∈ L) :
    (Formula.deltaIter n φ).iff (Formula.deltaIter n ψ) ∈ L := by
  induction n with
  | zero => simpa using h
  | succ _ ih =>
    simpa only [Formula.deltaIter_succ] using
      hL.mem_iff_or ih (hL.mem_iff_or (hL.mem_iff_futDia ih) (hL.mem_iff_pastDia ih))

theorem mem_iff_nablaIter {L : Set (Formula (Fin 2) P)} (hL : IsNormalLogic L) (n : ℕ)
    {φ ψ : Formula (Fin 2) P} (h : φ.iff ψ ∈ L) :
    (Formula.nablaIter n φ).iff (Formula.nablaIter n ψ) ∈ L := by
  simp only [Formula.nablaIter_def]
  exact hL.mem_iff_neg (hL.mem_iff_deltaIter n (hL.mem_iff_neg h))
end CongruenceRules
end IsNormalLogic
end TenseLogics

section TenseFrames
/-! ### Tense Kripke Frames, First-Order Graph Interpretation, and Tense General Frames -/
/-- A tense Kripke frame `(W, R)` with nonempty world carrier `World : Type w` and future
accessibility relation `rel : SetRel World World`. -/
structure TenseKripkeFrame : Type (w + 1) where
  /-- Underlying nonempty set of worlds. -/ World : Type w
  /-- Witness that the world carrier is nonempty. -/ [nonempty : Nonempty World]
  /-- Future accessibility relation $R \subseteq W \times W$. -/ rel : SetRel World World
attribute [instance] TenseKripkeFrame.nonempty
private lemma fin2_cases {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) (i : Fin 2) : P i := by
  rcases i with ⟨_ | _ | n, hn⟩; exacts [h0, h1, by omega]

private lemma tenseRel_valid_logicKt {P : Type v} {W : Type w} {R : SetRel W W}
    {φ : Formula (Fin 2) P}
    (hmem : φ ∈ ({φ : Formula (Fin 2) P | ∃ ψ : Formula (Fin 2) P, φ = ψ.imp ψ.pastDia.futBox} ∪
      {φ : Formula (Fin 2) P | ∃ ψ : Formula (Fin 2) P, φ = ψ.imp ψ.futDia.pastBox})) :
    φ.KripkeValidOnFrame (tenseRel R) := by
  rcases hmem with ⟨ψ, rfl⟩ | ⟨ψ, rfl⟩ <;> intro V w <;> simp only [Formula.kripkeSatisfies_imp,
    Formula.kripkeSatisfies_futBox, Formula.kripkeSatisfies_pastBox, Formula.kripkeSatisfies_futDia,
    Formula.kripkeSatisfies_pastDia, tenseRel_zero, tenseRel_one]
  · exact fun h v hwv ↦ ⟨w, SetRel.mem_inv.mpr hwv, h⟩
  · exact fun h v hwv ↦ ⟨w, SetRel.mem_inv.mp hwv, h⟩

private lemma tenseRel_valid_trans {P : Type v} {W : Type w} {R : SetRel W W} [R.IsTrans]
    (ψ : Formula (Fin 2) P) : (ψ.futDia.futDia.imp ψ.futDia).KripkeValidOnFrame (tenseRel R) := by
  intro V w; simp only [Formula.kripkeSatisfies_imp, Formula.kripkeSatisfies_futDia,
    tenseRel_zero]; rintro ⟨u, hwu, v, huv, hvψ⟩; exact ⟨v, R.trans hwu huv, hvψ⟩
namespace TenseKripkeFrame
variable {P : Type v} (F : TenseKripkeFrame.{w})
/-- Underlying bimodal `KripkeFrame` with future `F.rel` (`0`) and past `F.rel.inv` (`1`). -/
@[expose] def toMultiModal : KripkeFrame.{0, w} (Fin 2) := ⟨F.World, tenseRel F.rel⟩

lemma toMultiModal_world : F.toMultiModal.World = F.World := rfl

@[simp] theorem toMultiModal_rel : F.toMultiModal.rel = tenseRel F.rel := rfl

/-- Tense Kripke satisfaction $(F, V), w \models \varphi$. -/
def Satisfies (V : P → Set F.World) (w : F.World) (φ : Formula (Fin 2) P) : Prop :=
  φ.KripkeSatisfies (tenseRel F.rel) V w

lemma satisfies_def (V : P → Set F.World) (w : F.World) (φ : Formula (Fin 2) P) :
    F.Satisfies V w φ = φ.KripkeSatisfies (tenseRel F.rel) V w := by unfold Satisfies; rfl

@[simp, grind =] theorem satisfies_iff {F : TenseKripkeFrame.{w}} {V : P → Set F.World} {w}
    {φ : Formula (Fin 2) P} : F.Satisfies V w φ ↔ φ.KripkeSatisfies (tenseRel F.rel) V w := by
  rw [satisfies_def]

/-- Tense Kripke model validity $(F, V) \models \varphi$. -/
def ValidInModel (V : P → Set F.World) (φ : Formula (Fin 2) P) : Prop :=
  φ.KripkeValidInModel (tenseRel F.rel) V

lemma validInModel_def (V : P → Set F.World) (φ : Formula (Fin 2) P) :
    F.ValidInModel V φ = φ.KripkeValidInModel (tenseRel F.rel) V := by unfold ValidInModel; rfl

@[simp, grind =] theorem validInModel_iff {F : TenseKripkeFrame.{w}} {V : P → Set F.World}
    {φ : Formula (Fin 2) P} : F.ValidInModel V φ ↔ ∀ w : F.World, F.Satisfies V w φ := by
  rw [validInModel_def, Formula.kripkeValidInModel_iff]; simp only [satisfies_iff]

/-- Tense Kripke frame validity $F \models \varphi$. -/
def ValidOnFrame (φ : Formula (Fin 2) P) : Prop := φ.KripkeValidOnFrame (tenseRel F.rel)

lemma validOnFrame_def (φ : Formula (Fin 2) P) :
    F.ValidOnFrame φ = φ.KripkeValidOnFrame (tenseRel F.rel) := by unfold ValidOnFrame; rfl

@[simp, grind =] theorem validOnFrame_iff {F : TenseKripkeFrame.{w}} {φ : Formula (Fin 2) P} :
    F.ValidOnFrame φ ↔ ∀ (V : P → Set F.World) (w : F.World), F.Satisfies V w φ := by
  rw [validOnFrame_def, Formula.kripkeValidOnFrame_iff]; simp only [satisfies_iff]

/-- Tense Kripke frame logic $\mathrm{Log}(F) \subseteq \mathcal{L}(\mathrm{Fin}\,2, P)$. -/
def logic : Set (Formula (Fin 2) P) := kripkeFrameLogic (tenseRel F.rel)

lemma logic_def : (F.logic : Set (Formula (Fin 2) P)) = kripkeFrameLogic (tenseRel F.rel) := by
  unfold logic; rfl

@[simp, grind =] theorem mem_logic_iff {F : TenseKripkeFrame.{w}} {φ : Formula (Fin 2) P} :
    φ ∈ (F.logic : Set (Formula (Fin 2) P)) ↔ F.ValidOnFrame φ := by
  rw [logic_def, mem_kripkeFrameLogic_iff, validOnFrame_def]

theorem isNormalLogic_logic : IsNormalLogic (F.logic : Set (Formula (Fin 2) P)) := by
  rw [logic_def]; exact isNormalLogic_kripkeFrameLogic (tenseRel F.rel)

/-- Soundness of $\mathbf{K}_t$: every tense Kripke frame validates $\mathbf{K}_t$. -/
theorem logicKt_subset_logic : (logicKt : Set (Formula (Fin 2) P)) ⊆ F.logic := by
  rw [logicKt_def, logic_def]
  exact normalLogicClosure_minimal (fun _ h ↦ tenseRel_valid_logicKt h)
    (isNormalLogic_kripkeFrameLogic _)

/-- Soundness of $\mathbf{K4}_t$: every transitive tense Kripke frame validates
$\mathbf{K4}_t$. -/
theorem logicK4t_subset_logic_of_trans [htr : F.rel.IsTrans] :
    (logicK4t : Set (Formula (Fin 2) P)) ⊆ F.logic := by
  rw [logicK4t_def]; refine normalLogicClosure_minimal ?_ F.isNormalLogic_logic
  rintro _ (h | ⟨ψ, rfl⟩); · exact F.logicKt_subset_logic h
  · rw [mem_logic_iff, validOnFrame_def]; exact tenseRel_valid_trans ψ

/-- Transitivity correspondence: if $\mathbf{K4}_t \subseteq \mathrm{Log}(F)$ (with `Nonempty P`),
then `F.rel` is transitive. -/
theorem isTrans_of_logicK4t_subset [Nonempty P] {F : TenseKripkeFrame.{w}}
    (hK4t : (logicK4t : Set (Formula (Fin 2) P)) ⊆ F.logic) : F.rel.IsTrans := by
  obtain ⟨p⟩ := ‹Nonempty P›; refine ⟨fun w u v hwu huv ↦ ?_⟩
  have hv := (validOnFrame_def F _).mp (mem_logic_iff.mp
    (hK4t (mem_logicK4t_dia_dia_imp_dia (.var p)))) (fun _ ↦ {v}) w
  simp only [Formula.kripkeSatisfies_imp, Formula.kripkeSatisfies_futDia,
    Formula.kripkeSatisfies_var, tenseRel_zero, Set.mem_singleton_iff] at hv
  rcases hv ⟨u, hwu, v, huv, rfl⟩ with ⟨z, hwz, rfl⟩; exact hwz

/-- First-order `FirstOrder.Language.graph` structure associated with `(W, R)`. -/
@[expose, instance_reducible]
def foStructure : FirstOrder.Language.graph.Structure F.World where
  RelMap | .adj => fun x ↦ (x 0, x 1) ∈ F.rel

lemma foStructure_relMap (x y : F.World) :
    @FirstOrder.Language.Structure.RelMap _ _ F.foStructure _ FirstOrder.Language.adj ![x, y] ↔
      (x, y) ∈ F.rel := Iff.rfl

/-- Satisfaction of a first-order `Language.graph` theory `T` by a tense Kripke frame `F`. -/
def SatisfiesTheory (T : FirstOrder.Language.graph.Theory) : Prop :=
  @FirstOrder.Language.Theory.Model _ F.World F.foStructure T

lemma satisfiesTheory_def (T : FirstOrder.Language.graph.Theory) :
    F.SatisfiesTheory T = @FirstOrder.Language.Theory.Model _ F.World F.foStructure T := by
  unfold SatisfiesTheory; rfl

@[simp, grind =] theorem satisfiesTheory_iff {F : TenseKripkeFrame.{w}}
    {T : FirstOrder.Language.graph.Theory} : F.SatisfiesTheory T ↔
      ∀ φ ∈ T, @FirstOrder.Language.Sentence.Realize _ F.World F.foStructure φ := by
  rw [satisfiesTheory_def, @FirstOrder.Language.Theory.model_iff _ F.World F.foStructure T]

/-- Universe lift of `F : TenseKripkeFrame.{w}` to `TenseKripkeFrame.{max w w'}`. -/
@[expose] def ulift : TenseKripkeFrame.{max w w'} where
  World := ULift.{w', w} F.World; nonempty := ⟨ULift.up (Classical.arbitrary F.World)⟩
  rel := {p : ULift F.World × ULift F.World | (p.1.down, p.2.down) ∈ F.rel}

lemma ulift_world : (F.ulift : TenseKripkeFrame.{max w w'}).World = ULift.{w', w} F.World := rfl

@[simp] theorem mem_ulift_rel_iff {F : TenseKripkeFrame.{w}} {x y : ULift.{w', w} F.World} :
    (x, y) ∈ (F.ulift : TenseKripkeFrame.{max w w'}).rel ↔ (x.down, y.down) ∈ F.rel := Iff.rfl

/-- Universe lifting preserves tense frame validity and hence frame logic. -/
@[simp] theorem logic_ulift :
    ((F.ulift : TenseKripkeFrame.{max w w'}).logic : Set (Formula (Fin 2) P)) = F.logic := by
  have hd : IsKripkeBoundedMorphism (tenseRel (F.ulift : TenseKripkeFrame.{max w w'}).rel)
      (tenseRel F.rel) (ULift.down : ULift.{w', w} F.World → F.World) :=
    ⟨fun i _ _ h ↦ by induction i using fin2_cases <;> exact h,
      fun i _ u h ↦ ⟨ULift.up u, by induction i using fin2_cases <;> exact h, rfl⟩⟩
  have hu : IsKripkeBoundedMorphism (tenseRel F.rel) (tenseRel
      (F.ulift : TenseKripkeFrame.{max w w'}).rel) (ULift.up : F.World → ULift.{w', w} F.World) :=
    ⟨fun i _ _ h ↦ by induction i using fin2_cases <;> exact h,
      fun i _ u h ↦ ⟨u.down, by induction i using fin2_cases <;> exact h, rfl⟩⟩
  ext φ; rw [mem_logic_iff, mem_logic_iff, validOnFrame_def, validOnFrame_def]
  exact ⟨hd.validOnFrame_of_surjective ULift.down_surjective,
    fun h _ x ↦ (hu.satisfies_iff _ x.down φ).mp (h _ x.down)⟩

instance instFiniteUlift [Finite F.World] :
    Finite (F.ulift : TenseKripkeFrame.{max w w'}).World :=
  Finite.of_equiv F.World Equiv.ulift.symm
end TenseKripkeFrame

/-- A tense general frame `(W, R, A)`: a nonempty world carrier `W`, accessibility relation `rel`,
and an admissible algebra `admissible : Set (Set W)` closed under Boolean operations,
`rel.preimage`, and `rel.image`. -/
structure TenseGeneralFrame : Type (w + 1) where
  /-- Underlying nonempty set of worlds. -/ World : Type w
  /-- Witness that the world carrier is nonempty. -/ [nonempty : Nonempty World]
  /-- Future accessibility relation $R \subseteq W \times W$. -/ rel : SetRel World World
  /-- Algebra of admissible truth-set subsets of `World`. -/ admissible : Set (Set World)
  /-- Closure under $\emptyset$. -/ empty_mem : (∅ : Set World) ∈ admissible
  /-- Closure under complement. -/ compl_mem : ∀ {S : Set World}, S ∈ admissible → Sᶜ ∈ admissible
  /-- Closure under finite intersection. -/
  inter_mem : ∀ {S T : Set World}, S ∈ admissible → T ∈ admissible → S ∩ T ∈ admissible
  /-- Closure under relational preimage (`R.preimage`). -/
  preimage_mem : ∀ {S : Set World}, S ∈ admissible → rel.preimage S ∈ admissible
  /-- Closure under relational image (`R.image`). -/
  image_mem : ∀ {S : Set World}, S ∈ admissible → rel.image S ∈ admissible
attribute [instance] TenseGeneralFrame.nonempty

namespace TenseGeneralFrame
variable {P : Type v} (G : TenseGeneralFrame.{w})
/-- Admissibility predicate for valuations `V : P → Set G.World` in a tense general frame `G`. -/
def IsAdmissibleVal (V : P → Set G.World) : Prop := ∀ p : P, V p ∈ G.admissible

lemma isAdmissibleVal_def (V : P → Set G.World) :
    G.IsAdmissibleVal V = ∀ p : P, V p ∈ G.admissible := by unfold IsAdmissibleVal; rfl

/-- Every formula truth set under an admissible valuation belongs to `G.admissible`. -/
theorem truthSet_mem_admissible {V : P → Set G.World} (hV : G.IsAdmissibleVal V)
    (φ : Formula (Fin 2) P) : φ.kripkeTruthSet (tenseRel G.rel) V ∈ G.admissible := by
  induction φ with
  | bot => exact G.empty_mem | var p => exact hV p
  | neg _ ih => exact G.compl_mem ih | and _ _ ih₁ ih₂ => exact G.inter_mem ih₁ ih₂
  | box i ψ ih =>
    let S := ψ.kripkeTruthSet (tenseRel G.rel) V
    have hbox (op : Set G.World → Set G.World) (hop : op Sᶜ ∈ G.admissible)
        (heq : ∀ w, (∀ v, (w, v) ∈ tenseRel G.rel i → v ∈ S) ↔ w ∉ op Sᶜ) :
        (Formula.box i ψ).kripkeTruthSet (tenseRel G.rel) V ∈ G.admissible := by
      rw [show (Formula.box i ψ).kripkeTruthSet (tenseRel G.rel) V = (op Sᶜ)ᶜ from
        Set.ext fun w ↦ by rw [Formula.kripkeTruthSet_def]; exact heq w]
      exact G.compl_mem hop
    induction i using fin2_cases
    · exact hbox G.rel.preimage (G.preimage_mem (G.compl_mem ih)) fun _ ↦ by
        simp only [tenseRel_zero, SetRel.mem_preimage, Set.mem_compl_iff, not_exists, not_and]
        exact ⟨fun h _ hn hx ↦ hn (h _ hx), fun h v hv ↦ Classical.byContradiction (h v · hv)⟩
    · exact hbox G.rel.image (G.image_mem (G.compl_mem ih)) fun _ ↦ by
        simp only [tenseRel_one, SetRel.mem_inv, SetRel.mem_image, Set.mem_compl_iff, not_exists,
          not_and]
        exact ⟨fun h _ hn hx ↦ hn (h _ hx), fun h v hv ↦ Classical.byContradiction (h v · hv)⟩

/-- Tense general frame satisfaction $(G, V), w \models \varphi$. -/
def Satisfies (V : P → Set G.World) (w : G.World) (φ : Formula (Fin 2) P) : Prop :=
  φ.KripkeSatisfies (tenseRel G.rel) V w

lemma satisfies_def (V : P → Set G.World) (w : G.World) (φ : Formula (Fin 2) P) :
    G.Satisfies V w φ = φ.KripkeSatisfies (tenseRel G.rel) V w := by unfold Satisfies; rfl

@[simp, grind =] theorem satisfies_iff {G : TenseGeneralFrame.{w}} {V : P → Set G.World}
    {w : G.World} {φ : Formula (Fin 2) P} :
    G.Satisfies V w φ ↔ φ.KripkeSatisfies (tenseRel G.rel) V w := by rw [satisfies_def]

/-- Tense general frame model validity $(G, V) \models \varphi$. -/
def ValidInModel (V : P → Set G.World) (φ : Formula (Fin 2) P) : Prop :=
  φ.KripkeValidInModel (tenseRel G.rel) V

lemma validInModel_def (V : P → Set G.World) (φ : Formula (Fin 2) P) :
    G.ValidInModel V φ = φ.KripkeValidInModel (tenseRel G.rel) V := by unfold ValidInModel; rfl

@[simp, grind =] theorem validInModel_iff {G : TenseGeneralFrame.{w}} {V : P → Set G.World}
    {φ : Formula (Fin 2) P} : G.ValidInModel V φ ↔ ∀ w : G.World, G.Satisfies V w φ := by
  rw [validInModel_def, Formula.kripkeValidInModel_iff]; simp only [satisfies_iff]

/-- Tense general frame validity $G \models \varphi$ over admissible valuations. -/
def ValidOnFrame (φ : Formula (Fin 2) P) : Prop :=
  ∀ (V : P → Set G.World), G.IsAdmissibleVal V → G.ValidInModel V φ

lemma validOnFrame_def (φ : Formula (Fin 2) P) : G.ValidOnFrame φ =
    ∀ (V : P → Set G.World), G.IsAdmissibleVal V → G.ValidInModel V φ := by
  unfold ValidOnFrame; rfl

@[simp, grind =] theorem validOnFrame_iff {G : TenseGeneralFrame.{w}} {φ : Formula (Fin 2) P} :
    G.ValidOnFrame φ ↔
      ∀ (V : P → Set G.World), G.IsAdmissibleVal V → ∀ w : G.World, G.Satisfies V w φ := by
  rw [validOnFrame_def]; simp only [validInModel_iff]

/-- Tense general frame logic $\mathrm{Log}(G) \subseteq \mathcal{L}(\mathrm{Fin}\,2, P)$. -/
def logic : Set (Formula (Fin 2) P) := {φ : Formula (Fin 2) P | G.ValidOnFrame φ}

lemma logic_def : (G.logic : Set (Formula (Fin 2) P)) =
    {φ : Formula (Fin 2) P | G.ValidOnFrame φ} := by unfold logic; rfl

@[simp, grind =] theorem mem_logic_iff {G : TenseGeneralFrame.{w}} {φ : Formula (Fin 2) P} :
    φ ∈ (G.logic : Set (Formula (Fin 2) P)) ↔ G.ValidOnFrame φ := by
  rw [logic_def, Set.mem_ofPred_eq]

theorem isNormalLogic_logic : IsNormalLogic (G.logic : Set (Formula (Fin 2) P)) where
  taut _ h := mem_logic_iff.mpr fun _ _ ↦ (isNormalLogic_kripkeFrameLogic _).taut _ h _
  k_axiom i φ ψ := mem_logic_iff.mpr fun _ _ ↦ (isNormalLogic_kripkeFrameLogic _).k_axiom i φ ψ _
  mp hφ hi := mem_logic_iff.mpr fun V hV w ↦
    (Formula.kripkeSatisfies_imp.mp ((mem_logic_iff.mp hi) V hV w)) ((mem_logic_iff.mp hφ) V hV w)
  nec _ _ hφ := mem_logic_iff.mpr fun V hV _ _ _ ↦ (mem_logic_iff.mp hφ) V hV _
  subst_closed hφ σ := mem_logic_iff.mpr fun V hV w ↦ Formula.kripkeSatisfies_subst.mpr
    ((mem_logic_iff.mp hφ) (fun p ↦ (σ p).kripkeTruthSet (tenseRel G.rel) V)
      (fun p ↦ G.truthSet_mem_admissible hV (σ p)) w)

theorem logicKt_subset_logic : (logicKt : Set (Formula (Fin 2) P)) ⊆ G.logic := by
  rw [logicKt_def]; exact normalLogicClosure_minimal (fun _ h ↦ mem_logic_iff.mpr fun V _ ↦
    tenseRel_valid_logicKt h V) G.isNormalLogic_logic

theorem logicK4t_subset_logic_of_trans [htr : G.rel.IsTrans] :
    (logicK4t : Set (Formula (Fin 2) P)) ⊆ G.logic := by
  rw [logicK4t_def]; refine normalLogicClosure_minimal ?_ G.isNormalLogic_logic
  rintro _ (h | ⟨ψ, rfl⟩); · exact G.logicKt_subset_logic h
  · rw [mem_logic_iff]; exact fun V _ ↦ tenseRel_valid_trans ψ V
end TenseGeneralFrame
/-- Full tense general frame `(W, R, Set.univ)` associated with a tense Kripke frame `(W, R)`. -/
@[expose] def TenseKripkeFrame.toGeneralFrame (F : TenseKripkeFrame.{w}) :
    TenseGeneralFrame.{w} where
  World := F.World; nonempty := F.nonempty; rel := F.rel; admissible := Set.univ
  empty_mem := Set.mem_univ _; compl_mem _ := Set.mem_univ _; inter_mem _ _ := Set.mem_univ _
  preimage_mem _ := Set.mem_univ _; image_mem _ := Set.mem_univ _

@[simp] theorem TenseKripkeFrame.logic_toGeneralFrame {P : Type v} (F : TenseKripkeFrame.{w}) :
    (F.toGeneralFrame.logic : Set (Formula (Fin 2) P)) = F.logic := by
  ext φ; rw [TenseGeneralFrame.mem_logic_iff, TenseKripkeFrame.mem_logic_iff,
    TenseGeneralFrame.validOnFrame_iff, TenseKripkeFrame.validOnFrame_iff]
  exact ⟨fun h V w ↦ h V (fun _ ↦ Set.mem_univ _) w, fun h V _ w ↦ h V w⟩
end TenseFrames

section CanonicalTenseFrame
/-! ### Canonical Tense Frame for Normal Extensions of $\mathbf{K}_t$ and $\mathbf{K4}_t$ -/
section Canonical
variable {P : Type v} {L : Set (Formula (Fin 2) P)}
/-- For a normal extension $L$ of $\mathbf{K}_t$, $R_1^L = (R_0^L)^{-1}$. -/
theorem canonicalRel_one_eq_inv_zero (hL : IsNormalLogic L) (hKt : logicKt ⊆ L) :
    canonicalRel L 1 = (canonicalRel L 0).inv := by
  have step : ∀ {i j : Fin 2} {A B : MaxConsistent L}, (A, B) ∈ canonicalRel L i →
      (∀ ψ : Formula (Fin 2) P, ψ.imp (.box i (.dia j ψ)) ∈ L) → (B, A) ∈ canonicalRel L j :=
    fun {i j A B} hAB hax φ hbox ↦ Classical.byContradiction fun hnot ↦
      (B.neg_mem_iff hL (.box j φ)).mp (B.mp hL ((mem_canonicalRel_iff.mp hAB) _ (A.mp hL
        ((A.neg_mem_iff hL φ).mpr hnot) (A.subset_of_isNormalLogic hL (hax φ.neg))))
        (B.subset_of_isNormalLogic hL (hL.mem_iff_right
          (IsNormalLogic.mem_box_neg_iff_dia_neg hL j φ)))) hbox
  exact Set.Subset.antisymm (fun ⟨_, _⟩ h ↦ SetRel.mem_inv.mpr (step h fun ψ ↦ by
      simpa [Formula.pastBox_def, Formula.futDia_def] using hKt (mem_logicKt_pastBox_futDia ψ)))
    (fun ⟨_, _⟩ h ↦ step (SetRel.mem_inv.mp h) fun ψ ↦ by
      simpa [Formula.futBox_def, Formula.pastDia_def] using hKt (mem_logicKt_futBox_pastDia ψ))

theorem canonicalRel_eq_tenseRel (hL : IsNormalLogic L) (hKt : logicKt ⊆ L) :
    canonicalRel L = tenseRel (canonicalRel L 0) := by
  ext i p; induction i using fin2_cases <;>
    simp [tenseRel_one, canonicalRel_one_eq_inv_zero, hL, hKt]

theorem isTrans_canonicalRel_zero (hL : IsNormalLogic L) (hK4t : logicK4t ⊆ L) :
    (canonicalRel L 0).IsTrans :=
  ⟨fun Γ _ _ h12 h23 φ hbox ↦ h23 φ (h12 (Formula.futBox φ)
    (Γ.mp hL hbox (Γ.subset_of_isNormalLogic hL (hL.mem_futBox_imp_futBox_futBox hK4t φ))))⟩

/-- Canonical tense Kripke frame $F_t^L = (W^L, R_0^L)$ for a consistent logic $L$. -/
@[expose] noncomputable def canonicalTenseFrame (L : Set (Formula (Fin 2) P))
    (hcon : Consistent L ∅) : TenseKripkeFrame.{v} where
  World := MaxConsistent L; nonempty := let ⟨Γ, _⟩ := lindenbaum hcon; ⟨Γ⟩
  rel := canonicalRel L 0

lemma canonicalTenseFrame_world (L : Set (Formula (Fin 2) P)) (hcon : Consistent L ∅) :
    (canonicalTenseFrame L hcon).World = MaxConsistent L := rfl

@[simp] theorem canonicalTenseFrame_rel (L : Set (Formula (Fin 2) P)) (hcon : Consistent L ∅) :
    (canonicalTenseFrame L hcon).rel = canonicalRel L 0 := rfl

theorem isTrans_canonicalTenseFrame (hL : IsNormalLogic L) (hK4t : logicK4t ⊆ L)
    (hcon : Consistent L ∅) : (canonicalTenseFrame L hcon).rel.IsTrans :=
  isTrans_canonicalRel_zero hL hK4t

/-- For any consistent normal extension $L$ of $\mathbf{K}_t$, $\mathrm{Log}(F_t^L) \subseteq
L$. -/
theorem canonicalTenseFrame_logic_subset (hL : IsNormalLogic L) (hKt : logicKt ⊆ L)
    (hcon : Consistent L ∅) :
    ((canonicalTenseFrame L hcon).logic : Set (Formula (Fin 2) P)) ⊆ L := by
  intro φ hφ; refine (canonical_completeness hL φ).mpr fun Γ ↦ ?_
  rw [canonicalRel_eq_tenseRel hL hKt]
  exact (TenseKripkeFrame.mem_logic_iff.mp hφ) (canonicalVal L) Γ
end Canonical
end CanonicalTenseFrame

end MultiModal
