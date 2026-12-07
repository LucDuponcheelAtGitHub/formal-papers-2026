module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zidong Gao, Miaomiao Ren, Mengya Yue, "The
   Interval $[\mathsf{V}(S_7),\mathsf{V}(B_2^1)]$ of Semiring Varieties Has the Cardinality of
   the Continuum", arXiv:2601.07116, https://arxiv.org/abs/2601.07116. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Basic.Countable.Basic
public import Papers.arxiv_2601_07116.PActIdealRealization
import Mathlib.Logic.Equiv.List

/-!
# The Monoid `NMonoid` and Its Two-Sided Congruence Trichotomy

Constructs the monoid with zero `NMonoid = P_Σ^1 ∪ A ∪ {0}` combining the polycyclic monoid
`P_Σ^1` with the `AVertex` bimodule of `PActVertices.lean` / `PActIdealRealization.lean`, proves
countability of `NMonoid`, defines the lattice of two-sided congruences `NCong`, and establishes
`nCong_trichotomy`: every two-sided congruence on `NMonoid` is either `⊤`, the Rees congruence
`nablaA`, or `thetaCong I` for some `I : IdealFL`.

## Main declarations

- `NMonoid`, `cancelQP`, `mulPQ`, `actQWord`, `leftAct`, `rightActQ`, `mulN`
- `instMonoidWithZeroNMonoid`, `instCountableNMonoid`
- `NCong`, `NCong.meet`, `NCong.join`, `nablaA`, `thetaCong`, `nCong_trichotomy`
-/

public section

namespace Papers.arxiv_2601_07116

/-! ### The Monoid with Zero `NMonoid` -/

section NMonoidConstruction

/-- Elements of the monoid with zero `NMonoid = P_Σ^1 ∪ A ∪ {0}`:
- `zero`: absorbing element `0`
- `pq p q`: polycyclic monoid element `p_{p[0]} ⋯ p_{p[m-1]} q_{q[n-1]} ⋯ q_{q[0]}`
- `paq p a y`: bimodule element `p_{p[0]} ⋯ p_{p[m-1]} · a · q_{y[n-1]} ⋯ q_{y[0]}` -/
inductive NMonoid : Type
  /-- Absorbing zero element. -/
  | zero
  /-- Polycyclic monoid element `p * q^R`. -/
  | pq (p q : List SigmaOp)
  /-- Bimodule element `p * a * q_y^R`. -/
  | paq (p : List SigmaOp) (a : AVertex) (y : List SigmaOp)
  deriving DecidableEq

/-- Cancels `q` (head-first) against `p` (head-first) using `q_r * p_k = δ_{r,k}`. -/
@[expose] def cancelQP : List SigmaOp → List SigmaOp → Option (List SigmaOp ⊕ List SigmaOp)
  | [], ps => some (.inr ps)
  | q :: qs, [] => some (.inl (q :: qs))
  | q :: qs, p :: ps => if q = p then cancelQP qs ps else none

theorem cancelQP_self (l : List SigmaOp) : cancelQP l l = some (.inr []) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [cancelQP, ih]

theorem cancelQP_eq_inl_imp {a b l : List SigmaOp}
    (h : cancelQP a b = some (.inl l)) : l ≠ [] ∧ a = b ++ l := by
  induction a generalizing b with
  | nil => simp [cancelQP] at h
  | cons x xs ih =>
    cases b with
    | nil =>
      simp only [cancelQP, Option.some.injEq, Sum.inl.injEq] at h
      subst h
      exact ⟨List.cons_ne_nil _ _, rfl⟩
    | cons y ys =>
      simp only [cancelQP] at h
      split_ifs at h with hxy
      · subst hxy
        obtain ⟨hne, heq⟩ := ih h
        exact ⟨hne, by simp [heq]⟩

theorem cancelQP_eq_inr_imp {a b l : List SigmaOp}
    (h : cancelQP a b = some (.inr l)) : b = a ++ l := by
  induction a generalizing b with
  | nil =>
    simp only [cancelQP, Option.some.injEq, Sum.inr.injEq] at h
    simpa using h
  | cons x xs ih =>
    cases b with
    | nil => simp [cancelQP] at h
    | cons y ys =>
      simp only [cancelQP] at h
      split_ifs at h with hxy
      · subst hxy
        simp [ih h]

theorem cancelQP_append_left (a b c : List SigmaOp) :
    cancelQP (a ++ b) c =
      match cancelQP a c with
      | none => none
      | some (.inl a') => some (.inl (a' ++ b))
      | some (.inr c') => cancelQP b c' := by
  induction a generalizing c with
  | nil => simp [cancelQP]
  | cons x xs ih =>
    cases c with
    | nil => simp [cancelQP]
    | cons y ys =>
      simp only [List.cons_append, cancelQP]
      split_ifs with hxy
      · exact ih ys
      · rfl

theorem cancelQP_append_right (a b c : List SigmaOp) :
    cancelQP a (b ++ c) =
      match cancelQP a b with
      | none => none
      | some (.inl a') => cancelQP a' c
      | some (.inr b') => some (.inr (b' ++ c)) := by
  induction b generalizing a with
  | nil =>
    cases a <;> simp [cancelQP]
  | cons y ys ih =>
    cases a with
    | nil => simp [cancelQP]
    | cons x xs =>
      simp only [List.cons_append, cancelQP]
      split_ifs with hxy
      · exact ih xs
      · rfl

private lemma cancelQP_self_append (a c : List SigmaOp) :
    cancelQP a (a ++ c) = some (.inr c) := by
  rw [cancelQP_append_right, cancelQP_self]; rfl

/-- Strips prefix `q` from the head of stack `s`. -/
private def stripPrefix : List SigmaOp → List SigmaOp → Option (List SigmaOp)
  | [], s => some s
  | _ :: _, [] => none
  | q :: qs, k :: s => if q = k then stripPrefix qs s else none

private lemma stripPrefix_self (q : List SigmaOp) : stripPrefix q q = some [] := by
  induction q with
  | nil => rfl
  | cons x xs ih => simp [stripPrefix, ih]

private lemma stripPrefix_append_eq {a b s : List SigmaOp} :
    stripPrefix a (b ++ s) =
      match cancelQP a b with
      | none => none
      | some (.inl a') => stripPrefix a' s
      | some (.inr b') => some (b' ++ s) := by
  induction a generalizing b with
  | nil => simp [cancelQP, stripPrefix]
  | cons x xs ih =>
    cases b with
    | nil => simp [cancelQP]
    | cons y ys =>
      simp only [List.cons_append, stripPrefix, cancelQP]
      split_ifs with hxy
      · exact ih
      · rfl

private lemma stripPrefix_eq_some_imp {a s t : List SigmaOp}
    (h : stripPrefix a s = some t) : s = a ++ t := by
  induction a generalizing s with
  | nil =>
    simp only [stripPrefix, Option.some.injEq] at h
    simpa using h
  | cons x xs ih =>
    cases s with
    | nil => simp [stripPrefix] at h
    | cons y ys =>
      simp only [stripPrefix] at h
      split_ifs at h with hxy
      · subst hxy; simp [ih h]

private lemma stripPrefix_append_right_eq (a b s : List SigmaOp) :
    stripPrefix (b ++ a) s = (stripPrefix b s).bind (stripPrefix a) := by
  induction b generalizing s with
  | nil => simp [stripPrefix]
  | cons x xs ih =>
    cases s with
    | nil => simp [stripPrefix]
    | cons y ys =>
      simp only [List.cons_append, stripPrefix]
      split_ifs with hxy
      · exact ih ys
      · rfl

/-- Action of a `P_Σ^1` pair `(p, q)` on a stack `s`. -/
private def stackAct (pq : Option (List SigmaOp × List SigmaOp)) (s : List SigmaOp) :
    Option (List SigmaOp) :=
  pq.bind fun (p, q) ↦ (stripPrefix q s).map (p ++ ·)

private lemma stackAct_inj {x y : Option (List SigmaOp × List SigmaOp)}
    (h : ∀ s, stackAct x s = stackAct y s) : x = y := by
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some pq₂ =>
      have hs := h pq₂.2
      simp [stackAct, stripPrefix_self] at hs
  | some pq₁ =>
    cases y with
    | none =>
      have hs := h pq₁.2
      simp [stackAct, stripPrefix_self] at hs
    | some pq₂ =>
      have hs₁ := h pq₁.2
      have hs₂ := h pq₂.2
      simp only [stackAct, Option.bind_some, stripPrefix_self, Option.map_some,
        List.append_nil] at hs₁ hs₂
      cases hst : stripPrefix pq₂.2 pq₁.2 with
      | none => simp [hst] at hs₁
      | some r =>
        rw [hst] at hs₁
        have hp₁ : pq₁.1 = pq₂.1 ++ r := by simpa using hs₁
        have hq₁ : pq₁.2 = pq₂.2 ++ r := stripPrefix_eq_some_imp hst
        rw [hq₁] at hs₂
        have hr : r = [] := by
          cases hst2 : stripPrefix (pq₂.2 ++ r) pq₂.2 with
          | none => simp [hst2] at hs₂
          | some r' =>
            have hlen := congrArg List.length (stripPrefix_eq_some_imp hst2)
            simp only [List.length_append] at hlen
            exact List.length_eq_zero_iff.mp (by omega)
        subst hr
        simp only [List.append_nil] at hp₁ hq₁
        congr 1; exact Prod.ext hp₁ hq₁

/-- Multiplication of `P_Σ^1` elements. -/
@[expose] def mulPQ (x y : List SigmaOp × List SigmaOp) :
    Option (List SigmaOp × List SigmaOp) :=
  match cancelQP x.2 y.1 with
  | none => none
  | some (.inl q') => some (x.1, y.2 ++ q')
  | some (.inr p') => some (x.1 ++ p', y.2)

private def optMulPQ (x y : Option (List SigmaOp × List SigmaOp)) :
    Option (List SigmaOp × List SigmaOp) :=
  x.bind fun a ↦ y.bind fun b ↦ mulPQ a b

private lemma stackAct_mulPQ (x y : List SigmaOp × List SigmaOp) (s : List SigmaOp) :
    stackAct (mulPQ x y) s = (stackAct (some y) s).bind (fun s' ↦ stackAct (some x) s') := by
  dsimp [stackAct, mulPQ]
  cases hs : stripPrefix y.2 s with
  | none =>
    cases hcan : cancelQP x.2 y.1 with
    | none => rfl
    | some res =>
      cases res with
      | inl q' => simp [stripPrefix_append_right_eq, hs]
      | inr p' => simp [hs]
  | some u =>
    simp only [Option.map_some, Option.bind_some]
    rw [stripPrefix_append_eq]
    cases hcan : cancelQP x.2 y.1 with
    | none => rfl
    | some res =>
      cases res with
      | inl q' =>
        simp only [Option.bind_some, stripPrefix_append_right_eq, hs]
      | inr p' =>
        simp only [Option.bind_some, hs, Option.map_some, List.append_assoc]

private lemma stackAct_optMulPQ (x y : Option (List SigmaOp × List SigmaOp)) (s : List SigmaOp) :
    stackAct (optMulPQ x y) s = (stackAct y s).bind (fun s' ↦ stackAct x s') := by
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some b =>
      dsimp [optMulPQ, stackAct]
      cases stripPrefix b.2 s <;> rfl
  | some a =>
    cases y with
    | none => rfl
    | some b => exact stackAct_mulPQ a b s

private lemma optMulPQ_assoc (x y z : Option (List SigmaOp × List SigmaOp)) :
    optMulPQ (optMulPQ x y) z = optMulPQ x (optMulPQ y z) := by
  apply stackAct_inj
  intro s
  simp only [stackAct_optMulPQ]
  cases stackAct z s <;> rfl

/-- Left action of a `q`-word (head-first) on `AVertex`. -/
@[expose] def actQWord : List SigmaOp → AVertex → Option AVertex
  | [], a => some a
  | r :: rs, a => (evalQ r a).bind (actQWord rs)

private lemma actQWord_append (q₁ q₂ : List SigmaOp) (a : AVertex) :
    actQWord (q₁ ++ q₂) a = (actQWord q₁ a).bind (actQWord q₂) := by
  induction q₁ generalizing a with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.cons_append, actQWord]
    cases evalQ r a with
    | none => rfl
    | some v => exact ih v

/-- Left action of `(p, q) ∈ P_Σ` on `(p', a) ∈ List SigmaOp × AVertex`. -/
@[expose] def leftAct (pq : List SigmaOp × List SigmaOp) (pa : List SigmaOp × AVertex) :
    Option (List SigmaOp × AVertex) :=
  match cancelQP pq.2 pa.1 with
  | none => none
  | some (.inr p') => some (pq.1 ++ p', pa.2)
  | some (.inl q') => (actQWord q' pa.2).map (pq.1, ·)

private lemma leftAct_assoc (pq₁ pq₂ : List SigmaOp × List SigmaOp) (pa : List SigmaOp × AVertex) :
    (leftAct pq₂ pa).bind (leftAct pq₁) = (mulPQ pq₁ pq₂).bind (leftAct · pa) := by
  rcases pq₁ with ⟨p₁, q₁⟩
  rcases pq₂ with ⟨p₂, q₂⟩
  rcases pa with ⟨p₃, a⟩
  simp only [leftAct, mulPQ]
  cases h23 : cancelQP q₂ p₃ with
  | none =>
    cases h12 : cancelQP q₁ p₂ with
    | none => rfl
    | some res =>
      cases res with
      | inl q' => simp [leftAct, cancelQP_append_left, h23]
      | inr p' => simp [leftAct, h23]
  | some res23 =>
    cases res23 with
    | inl q₃' =>
      dsimp only
      cases ha : actQWord q₃' a with
      | none =>
        dsimp only [Option.map, Option.bind]
        cases h12 : cancelQP q₁ p₂ with
        | none => rfl
        | some res =>
          cases res with
          | inl q' =>
            simp [cancelQP_append_left, h23, actQWord_append, ha]
          | inr p' => simp [h23, ha]
      | some v =>
        dsimp only [Option.map, Option.bind, leftAct]
        cases h12 : cancelQP q₁ p₂ with
        | none => rfl
        | some res =>
          cases res with
          | inl q' =>
            simp [cancelQP_append_left, h23, actQWord_append, ha]
          | inr p' => simp [h23, ha]
    | inr p₃' =>
      simp only [Option.bind_some]
      cases h12 : cancelQP q₁ p₂ with
      | none => simp [leftAct, cancelQP_append_right, h12]
      | some res =>
        cases res with
        | inl q' =>
          simp [leftAct, cancelQP_append_right, h12, cancelQP_append_left, h23]
        | inr p' =>
          simp [leftAct, cancelQP_append_right, h12, h23, List.append_assoc]

/-- Projection extracting pure `q`-words from `Option (List SigmaOp × List SigmaOp)`. -/
@[expose] def toPureQ : Option (List SigmaOp × List SigmaOp) → Option (List SigmaOp)
  | some ([], y) => some y
  | _ => none

/-- Right action of `(p, q) ∈ P_Σ` on the right `q`-word `y` of an element `paq p a y`. -/
@[expose] def rightActQ (y : List SigmaOp) (pq : List SigmaOp × List SigmaOp) :
    Option (List SigmaOp) :=
  toPureQ (mulPQ ([], y) pq)

private lemma toPureQ_optMulPQ (w₁ w₂ : Option (List SigmaOp × List SigmaOp)) :
    toPureQ (optMulPQ w₁ w₂) =
      (toPureQ w₁).bind (fun y' ↦ toPureQ (optMulPQ (some ([], y')) w₂)) := by
  cases w₁ with
  | none => rfl
  | some pq₁ =>
    rcases pq₁ with ⟨p₁, q₁⟩
    cases p₁ with
    | nil => rfl
    | cons k ks =>
      dsimp [toPureQ, optMulPQ]
      cases w₂ with
      | none => rfl
      | some pq₂ =>
        dsimp [mulPQ]
        cases cancelQP q₁ pq₂.1 with
        | none => rfl
        | some res => cases res <;> rfl

private lemma rightActQ_assoc (y : List SigmaOp) (u v : List SigmaOp × List SigmaOp) :
    (rightActQ y u).bind (rightActQ · v) = (mulPQ u v).bind (rightActQ y ·) := by
  have h := toPureQ_optMulPQ (optMulPQ (some ([], y)) (some u)) (some v)
  rw [optMulPQ_assoc] at h
  have hbind : toPureQ (optMulPQ (some ([], y)) (mulPQ u v)) =
      (mulPQ u v).bind (fun x ↦ toPureQ (mulPQ ([], y) x)) := by
    cases mulPQ u v <;> rfl
  dsimp [rightActQ]
  change (toPureQ (mulPQ ([], y) u)).bind (fun x ↦ toPureQ (mulPQ ([], x) v)) =
    (mulPQ u v).bind (fun x ↦ toPureQ (mulPQ ([], y) x))
  dsimp [optMulPQ] at h
  exact h.symm.trans hbind

/-- Converts an optional polycyclic monoid product into an `NMonoid` element (`none ↦ 0`). -/
@[expose] def ofOptPQ : Option (List SigmaOp × List SigmaOp) → NMonoid
  | none => .zero
  | some (p, q) => .pq p q

/-- Converts an optional left-act result into an `NMonoid` element (`none ↦ 0`). -/
@[expose] def ofOptPA (y : List SigmaOp) : Option (List SigmaOp × AVertex) → NMonoid
  | none => .zero
  | some (p, a) => .paq p a y

/-- Converts an optional right-act result into an `NMonoid` element (`none ↦ 0`). -/
@[expose] def ofOptQ (p : List SigmaOp) (a : AVertex) : Option (List SigmaOp) → NMonoid
  | none => .zero
  | some y => .paq p a y

/-- Multiplication on `NMonoid`. -/
@[expose] def mulN : NMonoid → NMonoid → NMonoid
  | .zero, _ => .zero
  | _, .zero => .zero
  | .pq p₁ q₁, .pq p₂ q₂ => ofOptPQ (mulPQ (p₁, q₁) (p₂, q₂))
  | .pq p₁ q₁, .paq p₂ a y => ofOptPA y (leftAct (p₁, q₁) (p₂, a))
  | .paq p a y, .pq p₂ q₂ => ofOptQ p a (rightActQ y (p₂, q₂))
  | .paq _ _ _, .paq _ _ _ => .zero

instance instZeroNMonoid : Zero NMonoid := ⟨.zero⟩
instance instOneNMonoid : One NMonoid := ⟨.pq [] []⟩
instance instMulNMonoid : Mul NMonoid := ⟨mulN⟩

theorem mulN_one_left (x : NMonoid) : (1 : NMonoid) * x = x := by
  change mulN (.pq [] []) x = x
  cases x with
  | zero => rfl
  | pq p q => simp [mulN, ofOptPQ, mulPQ, cancelQP]
  | paq p a y => simp [mulN, ofOptPA, leftAct, cancelQP]

theorem mulN_one_right (x : NMonoid) : x * (1 : NMonoid) = x := by
  change mulN x (.pq [] []) = x
  cases x with
  | zero => rfl
  | pq p q => cases q <;> simp [mulN, ofOptPQ, mulPQ, cancelQP]
  | paq p a y => cases y <;> simp [mulN, ofOptQ, rightActQ, mulPQ, cancelQP, toPureQ]

theorem mulN_zero_left (x : NMonoid) : (0 : NMonoid) * x = 0 := rfl

theorem mulN_zero_right (x : NMonoid) : x * (0 : NMonoid) = 0 := by
  cases x <;> rfl

theorem mulN_assoc (x y z : NMonoid) : (x * y) * z = x * (y * z) := by
  change mulN (mulN x y) z = mulN x (mulN y z)
  cases x with
  | zero => simp [mulN]
  | pq p₁ q₁ =>
    cases y with
    | zero => simp [mulN]
    | pq p₂ q₂ =>
      cases z with
      | zero =>
        simp only [mulN]
        cases mulPQ (p₁, q₁) (p₂, q₂) <;> rfl
      | pq p₃ q₃ =>
        have hassoc := optMulPQ_assoc (some (p₁, q₁)) (some (p₂, q₂)) (some (p₃, q₃))
        have hL : mulN (ofOptPQ (mulPQ (p₁, q₁) (p₂, q₂))) (.pq p₃ q₃) =
            ofOptPQ (optMulPQ (optMulPQ (some (p₁, q₁)) (some (p₂, q₂))) (some (p₃, q₃))) := by
          change mulN (ofOptPQ (optMulPQ (some (p₁, q₁)) (some (p₂, q₂)))) (.pq p₃ q₃) = _
          cases optMulPQ (some (p₁, q₁)) (some (p₂, q₂)) <;> rfl
        have hR : mulN (.pq p₁ q₁) (ofOptPQ (mulPQ (p₂, q₂) (p₃, q₃))) =
            ofOptPQ (optMulPQ (some (p₁, q₁)) (optMulPQ (some (p₂, q₂)) (some (p₃, q₃)))) := by
          change mulN (.pq p₁ q₁) (ofOptPQ (optMulPQ (some (p₂, q₂)) (some (p₃, q₃)))) = _
          cases optMulPQ (some (p₂, q₂)) (some (p₃, q₃)) <;> rfl
        change mulN (ofOptPQ (mulPQ (p₁, q₁) (p₂, q₂))) (.pq p₃ q₃) =
          mulN (.pq p₁ q₁) (ofOptPQ (mulPQ (p₂, q₂) (p₃, q₃)))
        rw [hL, hR, hassoc]
      | paq p₃ a y₃ =>
        have hleft := leftAct_assoc (p₁, q₁) (p₂, q₂) (p₃, a)
        have hL : mulN (ofOptPQ (mulPQ (p₁, q₁) (p₂, q₂))) (.paq p₃ a y₃) =
            ofOptPA y₃ ((mulPQ (p₁, q₁) (p₂, q₂)).bind (leftAct · (p₃, a))) := by
          cases mulPQ (p₁, q₁) (p₂, q₂) <;> rfl
        have hR : mulN (.pq p₁ q₁) (ofOptPA y₃ (leftAct (p₂, q₂) (p₃, a))) =
            ofOptPA y₃ ((leftAct (p₂, q₂) (p₃, a)).bind (leftAct (p₁, q₁))) := by
          cases leftAct (p₂, q₂) (p₃, a) <;> rfl
        change mulN (ofOptPQ (mulPQ (p₁, q₁) (p₂, q₂))) (.paq p₃ a y₃) =
          mulN (.pq p₁ q₁) (ofOptPA y₃ (leftAct (p₂, q₂) (p₃, a)))
        rw [hL, hR, hleft]
    | paq p₂ a y₂ =>
      cases z with
      | zero =>
        dsimp only [mulN, ofOptPA]
        cases leftAct (p₁, q₁) (p₂, a) <;> rfl
      | pq p₃ q₃ =>
        dsimp only [mulN]
        cases hl : leftAct (p₁, q₁) (p₂, a) <;> cases hr : rightActQ y₂ (p₃, q₃)
        · rfl
        · dsimp only [ofOptPA, ofOptQ, mulN]; rw [hl]
        · dsimp only [ofOptPA, ofOptQ, mulN]; rw [hr]
        · dsimp only [ofOptPA, ofOptQ, mulN]; rw [hl, hr]
      | paq p₃ b y₃ =>
        dsimp only [mulN]
        cases leftAct (p₁, q₁) (p₂, a) <;> rfl
  | paq p₁ a y₁ =>
    cases y with
    | zero => simp [mulN]
    | pq p₂ q₂ =>
      cases z with
      | zero =>
        dsimp only [mulN, ofOptQ]
        cases rightActQ y₁ (p₂, q₂) <;> rfl
      | pq p₃ q₃ =>
        have hright := rightActQ_assoc y₁ (p₂, q₂) (p₃, q₃)
        have hL : mulN (ofOptQ p₁ a (rightActQ y₁ (p₂, q₂))) (.pq p₃ q₃) =
            ofOptQ p₁ a ((rightActQ y₁ (p₂, q₂)).bind (rightActQ · (p₃, q₃))) := by
          cases rightActQ y₁ (p₂, q₂) <;> rfl
        have hR : mulN (.paq p₁ a y₁) (ofOptPQ (mulPQ (p₂, q₂) (p₃, q₃))) =
            ofOptQ p₁ a ((mulPQ (p₂, q₂) (p₃, q₃)).bind (rightActQ y₁ ·)) := by
          cases mulPQ (p₂, q₂) (p₃, q₃) <;> rfl
        change mulN (ofOptQ p₁ a (rightActQ y₁ (p₂, q₂))) (.pq p₃ q₃) =
          mulN (.paq p₁ a y₁) (ofOptPQ (mulPQ (p₂, q₂) (p₃, q₃)))
        rw [hL, hR, hright]
      | paq p₃ b y₃ =>
        dsimp only [mulN]
        cases rightActQ y₁ (p₂, q₂) <;> cases leftAct (p₂, q₂) (p₃, b) <;> rfl
    | paq p₂ b y₂ =>
      cases z with
      | zero => rfl
      | pq p₃ q₃ =>
        dsimp only [mulN]
        cases rightActQ y₂ (p₃, q₃) <;> rfl
      | paq p₃ c y₃ => rfl

instance instMonoidWithZeroNMonoid : MonoidWithZero NMonoid where
  mul := mulN
  mul_assoc := mulN_assoc
  one := .pq [] []
  one_mul := mulN_one_left
  mul_one := mulN_one_right
  zero := .zero
  zero_mul := mulN_zero_left
  mul_zero := mulN_zero_right

end NMonoidConstruction

/-! ### Countability of `NMonoid` -/

section NMonoidCountable

private def encodePGen : PGen → ℕ × ℕ
  | .a n => (0, n)
  | .b n => (1, n)

private def encodeLTerm : LTerm → List ℕ
  | .gen p => let e := encodePGen p; [0, e.1, e.2]
  | .sup u v => 1 :: encodeLTerm u ++ encodeLTerm v
  | .inf u v => 2 :: encodeLTerm u ++ encodeLTerm v

private def decodeLTermAux : ℕ → List ℕ → Option (LTerm × List ℕ)
  | 0, _ => none
  | _ + 1, 0 :: 0 :: n :: rest => some (.gen (.a n), rest)
  | _ + 1, 0 :: 1 :: n :: rest => some (.gen (.b n), rest)
  | fuel + 1, 1 :: rest =>
    match decodeLTermAux fuel rest with
    | some (u, rest₁) =>
      match decodeLTermAux fuel rest₁ with
      | some (v, rest₂) => some (.sup u v, rest₂)
      | none => none
    | none => none
  | fuel + 1, 2 :: rest =>
    match decodeLTermAux fuel rest with
    | some (u, rest₁) =>
      match decodeLTermAux fuel rest₁ with
      | some (v, rest₂) => some (.inf u v, rest₂)
      | none => none
    | none => none
  | _ + 1, _ => none

private lemma decodeLTermAux_encode (t : LTerm) (fuel : ℕ) (rest : List ℕ)
    (hfuel : (encodeLTerm t).length ≤ fuel) :
    decodeLTermAux fuel (encodeLTerm t ++ rest) = some (t, rest) := by
  induction t generalizing fuel rest with
  | gen p =>
    cases fuel with
    | zero => cases p <;> simp [encodeLTerm] at hfuel
    | succ k => cases p <;> rfl
  | sup u v ihu ihv =>
    simp only [encodeLTerm, List.length_cons, List.length_append] at hfuel
    cases fuel with
    | zero => omega
    | succ k =>
      simp only [encodeLTerm, List.cons_append, List.append_assoc, decodeLTermAux]
      rw [ihu k (encodeLTerm v ++ rest) (by omega)]
      dsimp only
      rw [ihv k rest (by omega)]
  | inf u v ihu ihv =>
    simp only [encodeLTerm, List.length_cons, List.length_append] at hfuel
    cases fuel with
    | zero => omega
    | succ k =>
      simp only [encodeLTerm, List.cons_append, List.append_assoc, decodeLTermAux]
      rw [ihu k (encodeLTerm v ++ rest) (by omega)]
      dsimp only
      rw [ihv k rest (by omega)]

private lemma encodeLTerm_inj : Function.Injective encodeLTerm := by
  intro t₁ t₂ h
  have h1 := decodeLTermAux_encode t₁ ((encodeLTerm t₁).length + 1) [] (by omega)
  rw [h] at h1
  have h2 := decodeLTermAux_encode t₂ ((encodeLTerm t₂).length + 1) [] (by omega)
  rw [h2] at h1
  cases h1
  rfl

private instance instCountableLTerm : Countable LTerm := encodeLTerm_inj.countable

private lemma pushStep_inj :
    Function.Injective (fun s : PushStep ↦ (s.w, s.y, s.z, s.slot)) := by
  rintro ⟨w₁, y₁, z₁, h₁, sl₁⟩ ⟨w₂, y₂, z₂, h₂, sl₂⟩ h
  simp only [Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl⟩
  rfl

private instance instCountablePushStep : Countable PushStep := pushStep_inj.countable

private def stripPV : PreVertex →
    List PushStep × (Unit ⊕ LTerm ⊕ LTerm ⊕ (Fin 6 × LTerm × LTerm × LTerm))
  | .star => ([], .inl ())
  | .c w => ([], .inr (.inl w))
  | .d w => ([], .inr (.inr (.inl w)))
  | .m r w y z _ => ([], .inr (.inr (.inr (r, w, y, z))))
  | .refine s v => let p := stripPV v; (s :: p.1, p.2)

private lemma stripPV_inj : Function.Injective stripPV := by
  intro v₁ v₂ h
  induction v₁ generalizing v₂ with
  | star => cases v₂ <;> cases h; rfl
  | c w => cases v₂ <;> cases h; rfl
  | d w => cases v₂ <;> cases h; rfl
  | m r w y z hwf =>
    cases v₂ with
    | m r' w' y' z' hwf' => cases h; rfl
    | _ => cases h
  | refine s v ih =>
    cases v₂ with
    | refine s' v' =>
      simp only [stripPV, Prod.mk.injEq, List.cons.injEq] at h
      rcases h with ⟨⟨rfl, hp1⟩, hp2⟩
      have hvv' : v = v' := ih (Prod.ext hp1 hp2)
      subst hvv'; rfl
    | _ => cases h

private instance instCountablePreVertex : Countable PreVertex := stripPV_inj.countable

private instance instCountableAVertex : Countable AVertex := Subtype.coe_injective.countable

private def encSigmaOp : SigmaOp →
    Unit ⊕ Unit ⊕ Unit ⊕ AVertex ⊕ LTerm ⊕ (LTerm × LTerm) ⊕
      (Fin 4 × LTerm × LTerm × LTerm) ⊕ (Fin 3 × LTerm × LTerm × LTerm) ⊕ PushStep
  | .k0 => .inl ()
  | .k1 => .inr (.inl ())
  | .kbase => .inr (.inr (.inl ()))
  | .kstar v => .inr (.inr (.inr (.inl v)))
  | .kdiff w => .inr (.inr (.inr (.inr (.inl w))))
  | .korder x y _ => .inr (.inr (.inr (.inr (.inr (.inl (x, y))))))
  | .kq0 k w y z _ => .inr (.inr (.inr (.inr (.inr (.inr (.inl (k, w, y, z)))))))
  | .kq1 k w y z _ => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (k, w, y, z))))))))
  | .kpush s => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr s)))))))

private instance instCountableSigmaOp : Countable SigmaOp := by
  refine Function.Injective.countable (f := encSigmaOp) fun a b h ↦ ?_
  cases a <;> cases b <;> cases h
  all_goals rfl

private def encNMonoid : NMonoid →
    Unit ⊕ (List SigmaOp × List SigmaOp) ⊕ (List SigmaOp × AVertex × List SigmaOp)
  | .zero => .inl ()
  | .pq p q => .inr (.inl (p, q))
  | .paq p a y => .inr (.inr (p, a, y))

instance instCountableNMonoid : Countable NMonoid := by
  refine Function.Injective.countable (f := encNMonoid) fun a b h ↦ ?_
  cases a <;> cases b <;> cases h
  all_goals rfl

end NMonoidCountable

/-! ### Two-Sided Congruences on `NMonoid` and Trichotomy -/

section NMonoidCongruences

/-- Two-sided congruence on the monoid `NMonoid`. -/
@[ext]
structure NCong : Type where
  /-- Underlying equivalence relation on `NMonoid` as a set of pairs. -/
  rel : Set (NMonoid × NMonoid)
  /-- Equivalence property. -/
  equiv : Equivalence (fun x y ↦ (x, y) ∈ rel)
  /-- Left multiplication compatibility. -/
  mul_left : ∀ (w : NMonoid) {x y : NMonoid}, (x, y) ∈ rel → (w * x, w * y) ∈ rel
  /-- Right multiplication compatibility. -/
  mul_right : ∀ {x y : NMonoid} (w : NMonoid), (x, y) ∈ rel → (x * w, y * w) ∈ rel

instance instPartialOrderNCong : PartialOrder NCong where
  le Φ₁ Φ₂ := ∀ ⦃x y : NMonoid⦄, (x, y) ∈ Φ₁.rel → (x, y) ∈ Φ₂.rel
  le_refl _ _ _ h := h
  le_trans _ _ _ h12 h23 _ _ h := h23 (h12 h)
  le_antisymm _ _ h12 h21 := by
    ext ⟨x, y⟩
    exact ⟨fun h ↦ h12 h, fun h ↦ h21 h⟩

instance instTopNCong : Top NCong where
  top :=
    { rel := Set.univ
      equiv := ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩
      mul_left := fun _ {_ _} _ ↦ trivial
      mul_right := fun {_ _} _ _ ↦ trivial }

theorem le_top_nCong (Φ : NCong) : Φ ≤ ⊤ := fun _ _ _ ↦ trivial

/-- Meet (intersection) of two congruences on `NMonoid`. -/
@[expose] def NCong.meet (Φ₁ Φ₂ : NCong) : NCong where
  rel := Φ₁.rel ∩ Φ₂.rel
  equiv :=
    ⟨fun x ↦ ⟨Φ₁.equiv.refl x, Φ₂.equiv.refl x⟩,
     fun h ↦ ⟨Φ₁.equiv.symm h.1, Φ₂.equiv.symm h.2⟩,
     fun h1 h2 ↦ ⟨Φ₁.equiv.trans h1.1 h2.1, Φ₂.equiv.trans h1.2 h2.2⟩⟩
  mul_left w {_ _} h := ⟨Φ₁.mul_left w h.1, Φ₂.mul_left w h.2⟩
  mul_right {_ _} w h := ⟨Φ₁.mul_right w h.1, Φ₂.mul_right w h.2⟩

theorem NCong.meet_le_left (Φ₁ Φ₂ : NCong) : Φ₁.meet Φ₂ ≤ Φ₁ := fun _ _ h ↦ h.1
theorem NCong.meet_le_right (Φ₁ Φ₂ : NCong) : Φ₁.meet Φ₂ ≤ Φ₂ := fun _ _ h ↦ h.2
theorem NCong.le_meet {Ψ Φ₁ Φ₂ : NCong} (h1 : Ψ ≤ Φ₁) (h2 : Ψ ≤ Φ₂) :
    Ψ ≤ Φ₁.meet Φ₂ := fun _ _ h ↦ ⟨h1 h, h2 h⟩

/-- Join of two congruences on `NMonoid` (transitive closure of union). -/
@[expose] def NCong.join (Φ₁ Φ₂ : NCong) : NCong where
  rel := { p | Relation.EqvGen (fun x y ↦ (x, y) ∈ Φ₁.rel ∨ (x, y) ∈ Φ₂.rel) p.1 p.2 }
  equiv := Relation.EqvGen.is_equivalence _
  mul_left w {x y} h := by
    have aux : ∀ {a b : NMonoid},
        Relation.EqvGen (fun u v ↦ (u, v) ∈ Φ₁.rel ∨ (u, v) ∈ Φ₂.rel) a b →
        Relation.EqvGen (fun u v ↦ (u, v) ∈ Φ₁.rel ∨ (u, v) ∈ Φ₂.rel) (w * a) (w * b) := by
      intro a b hab
      induction hab with
      | rel _ _ hxy =>
        rcases hxy with h1 | h2
        · exact Relation.EqvGen.rel _ _ (Or.inl (Φ₁.mul_left w h1))
        · exact Relation.EqvGen.rel _ _ (Or.inr (Φ₂.mul_left w h2))
      | refl _ => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans _ _ _ ih2
    exact aux h
  mul_right {x y} w h := by
    have aux : ∀ {a b : NMonoid},
        Relation.EqvGen (fun u v ↦ (u, v) ∈ Φ₁.rel ∨ (u, v) ∈ Φ₂.rel) a b →
        Relation.EqvGen (fun u v ↦ (u, v) ∈ Φ₁.rel ∨ (u, v) ∈ Φ₂.rel) (a * w) (b * w) := by
      intro a b hab
      induction hab with
      | rel _ _ hxy =>
        rcases hxy with h1 | h2
        · exact Relation.EqvGen.rel _ _ (Or.inl (Φ₁.mul_right w h1))
        · exact Relation.EqvGen.rel _ _ (Or.inr (Φ₂.mul_right w h2))
      | refl _ => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans _ _ _ ih2
    exact aux h

theorem NCong.le_join_left (Φ₁ Φ₂ : NCong) : Φ₁ ≤ Φ₁.join Φ₂ := fun x y h ↦ by
  change Relation.EqvGen (fun a b ↦ (a, b) ∈ Φ₁.rel ∨ (a, b) ∈ Φ₂.rel) x y
  exact Relation.EqvGen.rel x y (Or.inl h)

theorem NCong.le_join_right (Φ₁ Φ₂ : NCong) : Φ₂ ≤ Φ₁.join Φ₂ := fun x y h ↦ by
  change Relation.EqvGen (fun a b ↦ (a, b) ∈ Φ₁.rel ∨ (a, b) ∈ Φ₂.rel) x y
  exact Relation.EqvGen.rel x y (Or.inr h)

theorem NCong.join_le {Φ₁ Φ₂ Ψ : NCong} (h1 : Φ₁ ≤ Ψ) (h2 : Φ₂ ≤ Ψ) :
    Φ₁.join Φ₂ ≤ Ψ := by
  intro x y h
  have aux : ∀ {a b : NMonoid},
      Relation.EqvGen (fun u v ↦ (u, v) ∈ Φ₁.rel ∨ (u, v) ∈ Φ₂.rel) a b →
      (a, b) ∈ Ψ.rel := by
    intro a b hab
    induction hab with
    | rel _ _ hxy =>
      rcases hxy with hx | hx
      · exact h1 hx
      · exact h2 hx
    | refl _ => exact Ψ.equiv.refl _
    | symm _ _ _ ih => exact Ψ.equiv.symm ih
    | trans _ _ _ _ _ ih1 ih2 => exact Ψ.equiv.trans ih1 ih2
  exact aux h

private lemma nMul_eq (a b : NMonoid) : a * b = mulN a b := rfl

private lemma nOne_eq : (1 : NMonoid) = .pq [] [] := rfl

private lemma nZero_eq : (0 : NMonoid) = .zero := rfl

private def isNotPQ : NMonoid → Prop
  | .pq _ _ => False
  | _ => True

private lemma mul_left_isNotPQ (w : NMonoid) {x : NMonoid} (hx : isNotPQ x) :
    isNotPQ (w * x) := by
  cases x with
  | zero => rw [nMul_eq]; cases w <;> trivial
  | pq _ _ => cases hx
  | paq p a y =>
    rw [nMul_eq]
    cases w with
    | zero => trivial
    | pq p' q' =>
      dsimp only [mulN]
      cases leftAct (p', q') (p, a) <;> trivial
    | paq _ _ _ => trivial

private lemma mul_right_isNotPQ {x : NMonoid} (w : NMonoid) (hx : isNotPQ x) :
    isNotPQ (x * w) := by
  cases x with
  | zero => rw [nMul_eq]; trivial
  | pq _ _ => cases hx
  | paq p a y =>
    rw [nMul_eq]
    cases w with
    | zero => trivial
    | pq p' q' =>
      dsimp only [mulN]
      cases rightActQ y (p', q') <;> trivial
    | paq _ _ _ => trivial

/-- The Rees congruence `∇_A` collapsing the entire ideal `A ∪ {0}` while keeping `P_Σ^1`
discrete. -/
@[expose] def nablaA : NCong where
  rel := { p |
    match p.1, p.2 with
    | .pq p₁ q₁, .pq p₂ q₂ => p₁ = p₂ ∧ q₁ = q₂
    | .pq _ _, _ => False
    | _, .pq _ _ => False
    | _, _ => True }
  equiv := by
    refine ⟨?_, ?_, ?_⟩
    · intro x; cases x <;> simp
    · intro x y h; cases x <;> cases y <;> simp_all
    · intro x y z h1 h2; cases x <;> cases y <;> cases z <;> simp_all
  mul_left w {x y} h := by
    have hin : isNotPQ x → isNotPQ y →
        (w * x, w * y) ∈ { p : NMonoid × NMonoid |
          match p.1, p.2 with
          | .pq p₁ q₁, .pq p₂ q₂ => p₁ = p₂ ∧ q₁ = q₂
          | .pq _ _, _ => False
          | _, .pq _ _ => False
          | _, _ => True } := fun hx hy ↦ by
      have h1 := mul_left_isNotPQ w hx
      have h2 := mul_left_isNotPQ w hy
      cases hwx : w * x <;> cases hwy : w * y <;> rw [hwx] at h1 <;> rw [hwy] at h2 <;>
        trivial
    cases x <;> cases y
    · exact hin trivial trivial
    · cases h
    · exact hin trivial trivial
    · cases h
    · simp only [Set.mem_ofPred_eq] at h; rcases h with ⟨rfl, rfl⟩
      cases w * NMonoid.pq _ _ <;> simp
    · cases h
    · exact hin trivial trivial
    · cases h
    · exact hin trivial trivial
  mul_right {x y} w h := by
    have hin : isNotPQ x → isNotPQ y →
        (x * w, y * w) ∈ { p : NMonoid × NMonoid |
          match p.1, p.2 with
          | .pq p₁ q₁, .pq p₂ q₂ => p₁ = p₂ ∧ q₁ = q₂
          | .pq _ _, _ => False
          | _, .pq _ _ => False
          | _, _ => True } := fun hx hy ↦ by
      have h1 := mul_right_isNotPQ w hx
      have h2 := mul_right_isNotPQ w hy
      cases hwx : x * w <;> cases hwy : y * w <;> rw [hwx] at h1 <;> rw [hwy] at h2 <;>
        trivial
    cases x <;> cases y
    · exact hin trivial trivial
    · cases h
    · exact hin trivial trivial
    · cases h
    · simp only [Set.mem_ofPred_eq] at h; rcases h with ⟨rfl, rfl⟩
      cases NMonoid.pq _ _ * w <;> simp
    · cases h
    · exact hin trivial trivial
    · cases h
    · exact hin trivial trivial

private lemma actQWord_preserves_relX (I : IdealFL) (q : List SigmaOp) {a b : AVertex}
    (hab : RelX I a b) : OptRel (RelX I) (actQWord q a) (actQWord q b) := by
  induction q generalizing a b with
  | nil => exact hab
  | cons r rs ih =>
    simp only [actQWord]
    have hr := evalQ_preserves_relX I r hab
    cases hqa : evalQ r a <;> cases hqb : evalQ r b <;> rw [hqa, hqb] at hr
    · trivial
    · exact (optRelX_none_some I _ hr).elim
    · exact (optRelX_some_none I _ hr).elim
    · exact ih ((optRelX_some_some I _ _).mp hr)

/-- The congruence `θ_I` on `NMonoid` induced by an ideal `I : IdealFL`: isolates `0` and each
`pq p q`, and acts as `RelX I` inside each `(p, ·, y)` slice. -/
@[expose] def thetaCong (I : IdealFL) : NCong where
  rel := { p |
    match p.1, p.2 with
    | .zero, .zero => True
    | .pq p₁ q₁, .pq p₂ q₂ => p₁ = p₂ ∧ q₁ = q₂
    | .paq p₁ a₁ y₁, .paq p₂ a₂ y₂ => p₁ = p₂ ∧ y₁ = y₂ ∧ RelX I a₁ a₂
    | _, _ => False }
  equiv := by
    refine ⟨?_, ?_, ?_⟩
    · intro x; cases x with
      | zero => trivial
      | pq p q => exact ⟨rfl, rfl⟩
      | paq p a y => exact ⟨rfl, rfl, Relation.EqvGen.refl a⟩
    · intro x y h
      cases x <;> cases y <;> simp only [Set.mem_ofPred_eq] at h ⊢
      · exact ⟨h.1.symm, h.2.symm⟩
      · exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩
    · intro x y z h1 h2
      cases x <;> cases y <;> cases z <;> simp only [Set.mem_ofPred_eq] at h1 h2 ⊢
      · exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
      · exact ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.trans _ _ _ h2.2.2⟩
  mul_left w {x y} h := by
    cases x <;> cases y
    · cases w <;> simp [nMul_eq, mulN]
    · cases h
    · cases h
    · cases h
    · simp only [Set.mem_ofPred_eq] at h; rcases h with ⟨rfl, rfl⟩
      cases w with
      | zero => simp [nMul_eq, mulN]
      | pq p' q' =>
        simp only [nMul_eq, mulN, ofOptPQ]
        cases mulPQ (p', q') _ with
        | none => trivial
        | some _ => exact ⟨rfl, rfl⟩
      | paq p' a' y' =>
        simp only [nMul_eq, mulN, ofOptQ]
        cases rightActQ y' _ with
        | none => trivial
        | some _ => exact ⟨rfl, rfl, Relation.EqvGen.refl _⟩
    · cases h
    · cases h
    · cases h
    · rename_i p₁ a₁ y₁ p₂ a₂ y₂
      simp only [Set.mem_ofPred_eq] at h; rcases h with ⟨rfl, rfl, hab⟩
      cases w with
      | zero => simp [nMul_eq, mulN]
      | pq p' q' =>
        simp only [nMul_eq, mulN, ofOptPA, leftAct]
        cases cancelQP q' p₁ with
        | none => trivial
        | some res =>
          cases res with
          | inl q'' =>
            have hact := actQWord_preserves_relX I q'' hab
            dsimp only
            cases ha1 : actQWord q'' a₁ with
            | none =>
              cases ha2 : actQWord q'' a₂ with
              | none => dsimp only [Option.map, ofOptPA]; trivial
              | some _ => rw [ha1, ha2] at hact; exact (optRel_none_some _ hact).elim
            | some _ =>
              cases ha2 : actQWord q'' a₂ with
              | none => rw [ha1, ha2] at hact; exact (optRel_some_none _ hact).elim
              | some _ =>
                rw [ha1, ha2] at hact
                dsimp only [Option.map, ofOptPA]
                exact ⟨rfl, rfl, (optRel_some_some _ _).mp hact⟩
          | inr p'' => exact ⟨rfl, rfl, hab⟩
      | paq p' a' y' => simp [nMul_eq, mulN]
  mul_right {x y} w h := by
    cases x <;> cases y
    · cases w <;> simp [nMul_eq, mulN]
    · cases h
    · cases h
    · cases h
    · simp only [Set.mem_ofPred_eq] at h; rcases h with ⟨rfl, rfl⟩
      cases w with
      | zero => simp [nMul_eq, mulN]
      | pq p' q' =>
        simp only [nMul_eq, mulN, ofOptPQ]
        cases mulPQ _ (p', q') with
        | none => trivial
        | some _ => exact ⟨rfl, rfl⟩
      | paq p' a' y' =>
        simp only [nMul_eq, mulN, ofOptPA]
        cases leftAct _ (p', a') with
        | none => trivial
        | some _ => exact ⟨rfl, rfl, Relation.EqvGen.refl _⟩
    · cases h
    · cases h
    · cases h
    · simp only [Set.mem_ofPred_eq] at h; rcases h with ⟨rfl, rfl, hab⟩
      cases w with
      | zero => simp [nMul_eq, mulN]
      | pq p' q' =>
        simp only [nMul_eq, mulN, ofOptQ]
        cases rightActQ _ (p', q') with
        | none => trivial
        | some y'' => exact ⟨rfl, rfl, hab⟩
      | paq p' a' y' => simp [nMul_eq, mulN]

theorem thetaCong_le_nablaA (I : IdealFL) : thetaCong I ≤ nablaA := by
  intro x y (h : (x, y) ∈ (thetaCong I).rel)
  cases x <;> cases y <;> simp only [thetaCong, nablaA, Set.mem_ofPred_eq] at h ⊢ ; trivial

theorem thetaCong_le_iff (I₁ I₂ : IdealFL) : thetaCong I₁ ≤ thetaCong I₂ ↔ I₁ ≤ I₂ := by
  constructor
  · intro h w hw
    have hcd : (.paq [] (cA w) [], .paq [] (dA w) []) ∈ (thetaCong I₁).rel :=
      ⟨rfl, rfl, (relX_c_d_iff I₁ w).mpr hw⟩
    have hcd2 := h hcd
    exact (relX_c_d_iff I₂ w).mp hcd2.2.2
  · intro h x y hxy
    cases x <;> cases y <;> simp only [thetaCong, Set.mem_ofPred_eq] at hxy ⊢ <;>
      first | trivial | exact ⟨hxy.1, hxy.2.1, (relX_le_iff I₁ I₂).mpr h _ _ hxy.2.2⟩

private lemma rel_one_zero_imp_top {Φ : NCong} (h : ((1 : NMonoid), (0 : NMonoid)) ∈ Φ.rel) :
    Φ = ⊤ := by
  apply le_antisymm (le_top_nCong Φ)
  intro x y _
  have hx : (x, (0 : NMonoid)) ∈ Φ.rel := by
    simpa [mul_one, mul_zero] using Φ.mul_left x h
  have hy : ((0 : NMonoid), y) ∈ Φ.rel :=
    Φ.equiv.symm (by simpa [mul_one, mul_zero] using Φ.mul_left y h)
  exact Φ.equiv.trans hx hy

private lemma rel_pq_zero_imp_top {Φ : NCong} {p q : List SigmaOp}
    (h : ((NMonoid.pq p q), (0 : NMonoid)) ∈ Φ.rel) : Φ = ⊤ := by
  apply rel_one_zero_imp_top
  have h1 := Φ.mul_right (.pq q []) (Φ.mul_left (.pq [] p) h)
  have hl : ((.pq [] p : NMonoid) * .pq p q) * .pq q [] = (1 : NMonoid) := by
    simp [nMul_eq, nOne_eq, mulN, ofOptPQ, mulPQ, cancelQP_self]
  have hr : ((.pq [] p : NMonoid) * (0 : NMonoid)) * .pq q [] = (0 : NMonoid) := by
    simp [nMul_eq, nZero_eq, mulN]
  rw [hl, hr] at h1
  exact h1

private lemma rel_pq_paq_imp_top {Φ : NCong} {p q p' : List SigmaOp} {a : AVertex}
    {y : List SigmaOp} (h : ((NMonoid.pq p q), (NMonoid.paq p' a y)) ∈ Φ.rel) : Φ = ⊤ := by
  have h1 := Φ.mul_right (.pq q []) (Φ.mul_left (.pq [] p) h)
  have hl : ((.pq [] p : NMonoid) * .pq p q) * .pq q [] = (1 : NMonoid) := by
    simp [nMul_eq, nOne_eq, mulN, ofOptPQ, mulPQ, cancelQP_self]
  rw [hl] at h1
  cases hr : ((.pq [] p : NMonoid) * .paq p' a y) * .pq q [] with
  | zero => rw [hr] at h1; exact rel_one_zero_imp_top h1
  | pq _ _ =>
    exfalso
    dsimp only [nMul_eq, mulN] at hr
    cases hleft : leftAct ([], p) (p', a) with
    | none => simp [hleft, ofOptPA] at hr
    | some pa =>
      simp only [hleft, ofOptPA] at hr
      cases hright : rightActQ y (q, []) <;> simp [hright, ofOptQ] at hr
  | paq p'' a'' y'' =>
    rw [hr] at h1
    have h2 := Φ.mul_right (.pq (y'' ++ [.k0]) []) h1
    have hkill : (.paq p'' a'' y'' : NMonoid) * .pq (y'' ++ [.k0]) [] = 0 := by
      simp [nMul_eq, nZero_eq, mulN, ofOptQ, rightActQ, mulPQ, cancelQP_self_append, toPureQ]
    have hkeep : (1 : NMonoid) * .pq (y'' ++ [.k0]) [] = .pq (y'' ++ [.k0]) [] := mulN_one_left _
    rw [hkill, hkeep] at h2
    exact rel_pq_zero_imp_top h2

private lemma sigmaOp_k0_ne_k1 : SigmaOp.k0 ≠ SigmaOp.k1 := fun h ↦ by cases h

private lemma rel_pq_pq_ne_imp_top {Φ : NCong} {p₁ q₁ p₂ q₂ : List SigmaOp}
    (h : ((NMonoid.pq p₁ q₁), (NMonoid.pq p₂ q₂)) ∈ Φ.rel)
    (hne : (p₁, q₁) ≠ (p₂, q₂)) : Φ = ⊤ := by
  by_cases hq : q₁ = q₂
  · subst hq
    have hp : p₁ ≠ p₂ := fun hpeq ↦ hne (Prod.ext hpeq rfl)
    have hlen : ∀ {u₁ u₂ : List SigmaOp}, u₁.length ≥ u₂.length → u₁ ≠ u₂ →
        ((NMonoid.pq u₁ q₁), (NMonoid.pq u₂ q₁)) ∈ Φ.rel → Φ = ⊤ := by
      intro u₁ u₂ hu_len hu_ne hrel
      cases hcan : cancelQP u₁ u₂ with
      | none =>
        have h1 := Φ.mul_left (.pq [] u₁) hrel
        have hL : (.pq [] u₁ : NMonoid) * .pq u₁ q₁ = .pq [] q₁ := by
          simp [nMul_eq, mulN, ofOptPQ, mulPQ, cancelQP_self]
        have hR : (.pq [] u₁ : NMonoid) * .pq u₂ q₁ = 0 := by
          simp [nMul_eq, nZero_eq, mulN, ofOptPQ, mulPQ, hcan]
        rw [hL, hR] at h1
        exact rel_pq_zero_imp_top h1
      | some res =>
        cases res with
        | inl l =>
          obtain ⟨hl_ne, hsplit⟩ := cancelQP_eq_inl_imp hcan
          cases l with
          | nil => exact absurd rfl hl_ne
          | cons k ks =>
            let op : SigmaOp := if k = .k0 then .k1 else .k0
            have hop : k ≠ op := by
              dsimp [op]
              split_ifs with hk
              · rw [hk]; exact sigmaOp_k0_ne_k1
              · exact hk
            have h1 := Φ.mul_left (.pq [] (u₂ ++ [op])) hrel
            have hL : (.pq [] (u₂ ++ [op]) : NMonoid) * .pq u₁ q₁ = 0 := by
              rw [hsplit]
              simp [nMul_eq, nZero_eq, mulN, ofOptPQ, mulPQ, cancelQP_append_left,
                cancelQP_self_append, cancelQP, hop.symm]
            have hR : (.pq [] (u₂ ++ [op]) : NMonoid) * .pq u₂ q₁ = .pq [] (q₁ ++ [op]) := by
              simp [nMul_eq, mulN, ofOptPQ, mulPQ, cancelQP_append_left, cancelQP_self, cancelQP]
            rw [hL, hR] at h1
            exact rel_pq_zero_imp_top (Φ.equiv.symm h1)
        | inr r =>
          have heq := cancelQP_eq_inr_imp hcan
          have hle := congrArg List.length heq
          simp only [List.length_append] at hle
          have hr0 : r = [] := List.length_eq_zero_iff.mp (by omega)
          subst hr0
          simp only [List.append_nil] at heq
          exact absurd heq.symm hu_ne
    rcases le_total p₂.length p₁.length with hle | hle
    · exact hlen hle hp h
    · exact hlen hle (Ne.symm hp) (Φ.equiv.symm h)
  · have hlen : ∀ {v₁ v₂ u₁ u₂ : List SigmaOp}, u₁.length ≥ u₂.length → u₁ ≠ u₂ →
        ((NMonoid.pq v₁ u₁), (NMonoid.pq v₂ u₂)) ∈ Φ.rel → Φ = ⊤ := by
      intro v₁ v₂ u₁ u₂ hu_len hu_ne hrel
      cases hcan : cancelQP u₂ u₁ with
      | none =>
        have h1 := Φ.mul_right (.pq u₁ []) hrel
        have hL : (.pq v₁ u₁ : NMonoid) * .pq u₁ [] = .pq v₁ [] := by
          simp [nMul_eq, mulN, ofOptPQ, mulPQ, cancelQP_self]
        have hR : (.pq v₂ u₂ : NMonoid) * .pq u₁ [] = 0 := by
          simp [nMul_eq, nZero_eq, mulN, ofOptPQ, mulPQ, hcan]
        rw [hL, hR] at h1
        exact rel_pq_zero_imp_top h1
      | some res =>
        cases res with
        | inl l =>
          have hlt := congrArg List.length (cancelQP_eq_inl_imp hcan).2
          have hl_pos : 0 < l.length :=
            List.length_pos_iff.mpr (cancelQP_eq_inl_imp hcan).1
          simp only [List.length_append] at hlt
          omega
        | inr r =>
          have heq := cancelQP_eq_inr_imp hcan
          cases r with
          | nil =>
            simp only [List.append_nil] at heq
            exact absurd heq hu_ne
          | cons k ks =>
            let op : SigmaOp := if k = .k0 then .k1 else .k0
            have hop : k ≠ op := by
              dsimp [op]
              split_ifs with hk
              · rw [hk]; exact sigmaOp_k0_ne_k1
              · exact hk
            have h1 := Φ.mul_right (.pq (u₂ ++ [op]) []) hrel
            have hL : (.pq v₁ u₁ : NMonoid) * .pq (u₂ ++ [op]) [] = 0 := by
              rw [heq]
              simp [nMul_eq, nZero_eq, mulN, ofOptPQ, mulPQ, cancelQP_append_left,
                cancelQP_self_append, cancelQP, hop]
            have hR : (.pq v₂ u₂ : NMonoid) * .pq (u₂ ++ [op]) [] = .pq (v₂ ++ [op]) [] := by
              simp [nMul_eq, mulN, ofOptPQ, mulPQ, cancelQP_self_append]
            rw [hL, hR] at h1
            exact rel_pq_zero_imp_top (Φ.equiv.symm h1)
    rcases le_total q₂.length q₁.length with hle | hle
    · exact hlen hle hq h
    · exact hlen hle (Ne.symm hq) (Φ.equiv.symm h)

/-- **Congruence trichotomy on `NMonoid`**: every two-sided congruence on `NMonoid` is either the
total congruence `⊤`, the Rees congruence `nablaA`, or `thetaCong I` for some `I : IdealFL`. -/
theorem nCong_trichotomy (Φ : NCong) :
    Φ = ⊤ ∨ Φ = nablaA ∨ ∃ I : IdealFL, Φ = thetaCong I := by
  by_cases hPQ_bad :
      (∃ p q, ((NMonoid.pq p q), (0 : NMonoid)) ∈ Φ.rel) ∨
      (∃ p q p' a y, ((NMonoid.pq p q), (NMonoid.paq p' a y)) ∈ Φ.rel) ∨
      (∃ p₁ q₁ p₂ q₂, (p₁, q₁) ≠ (p₂, q₂) ∧ ((NMonoid.pq p₁ q₁), (NMonoid.pq p₂ q₂)) ∈ Φ.rel)
  · left
    rcases hPQ_bad with ⟨p, q, h⟩ | ⟨p, q, p', a, y, h⟩ | ⟨p₁, q₁, p₂, q₂, hne, h⟩
    · exact rel_pq_zero_imp_top h
    · exact rel_pq_paq_imp_top h
    · exact rel_pq_pq_ne_imp_top h hne
  · push Not at hPQ_bad
    rcases hPQ_bad with ⟨hPQ_zero, hPQ_paq, hPQ_pq⟩
    have hPQ_iso : ∀ p₁ q₁ p₂ q₂,
        ((NMonoid.pq p₁ q₁), (NMonoid.pq p₂ q₂)) ∈ Φ.rel ↔ p₁ = p₂ ∧ q₁ = q₂ := by
      intro p₁ q₁ p₂ q₂
      constructor
      · intro h
        by_contra hne
        exact hPQ_pq p₁ q₁ p₂ q₂
          (fun hpair ↦ hne ⟨congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩) h
      · rintro ⟨rfl, rfl⟩; exact Φ.equiv.refl _
    by_cases hPAQ_zero : ∃ p a y, ((NMonoid.paq p a y), (0 : NMonoid)) ∈ Φ.rel
    · right; left
      rcases hPAQ_zero with ⟨p₀, a₀, y₀, hpaz⟩
      have hall_zero : ∀ p a y, ((NMonoid.paq p a y), (0 : NMonoid)) ∈ Φ.rel := by
        intro p a y
        have hstep1 := Φ.mul_right (.pq y₀ y) (Φ.mul_left (.pq [] p₀) hpaz)
        have hleft1 : ((.pq [] p₀ : NMonoid) * .paq p₀ a₀ y₀) * .pq y₀ y = .paq [] a₀ y := by
          simp [nMul_eq, mulN, ofOptPA, ofOptQ, leftAct, rightActQ, mulPQ, cancelQP_self,
            toPureQ]
        have hright1 : ((.pq [] p₀ : NMonoid) * 0) * .pq y₀ y = 0 := by
          simp [nMul_eq, nZero_eq, mulN]
        rw [hleft1, hright1] at hstep1
        have hstep2 := Φ.mul_left (.pq p [.kbase, .kstar a]) hstep1
        have hleft2 : (.pq p [.kbase, .kstar a] : NMonoid) * .paq [] a₀ y = .paq p a y := by
          simp [nMul_eq, mulN, ofOptPA, leftAct, cancelQP, actQWord, evalQ_kbase, evalQ_kstar]
        have hright2 : (.pq p [.kbase, .kstar a] : NMonoid) * 0 = 0 := by
          simp [nMul_eq, nZero_eq, mulN]
        rw [hleft2, hright2] at hstep2
        exact hstep2
      ext ⟨x, y⟩
      cases x with
      | zero =>
        cases y with
        | zero => simp [nablaA, Φ.equiv.refl]
        | pq p q => exact ⟨fun h ↦ False.elim (hPQ_zero p q (Φ.equiv.symm h)), False.elim⟩
        | paq p a y =>
          exact ⟨fun _ ↦ trivial, fun _ ↦ Φ.equiv.symm (hall_zero p a y)⟩
      | pq p₁ q₁ =>
        cases y with
        | zero => exact ⟨fun h ↦ False.elim (hPQ_zero p₁ q₁ h), False.elim⟩
        | pq p₂ q₂ => simpa [nablaA] using hPQ_iso p₁ q₁ p₂ q₂
        | paq p₂ a₂ y₂ => exact ⟨fun h ↦ False.elim (hPQ_paq p₁ q₁ p₂ a₂ y₂ h), False.elim⟩
      | paq p₁ a₁ y₁ =>
        cases y with
        | zero =>
          exact ⟨fun _ ↦ trivial, fun _ ↦ hall_zero p₁ a₁ y₁⟩
        | pq p₂ q₂ =>
          exact ⟨fun h ↦ False.elim (hPQ_paq p₂ q₂ p₁ a₁ y₁ (Φ.equiv.symm h)), False.elim⟩
        | paq p₂ a₂ y₂ =>
          simp only [nablaA, Set.mem_ofPred_eq, iff_true]
          exact Φ.equiv.trans (hall_zero p₁ a₁ y₁) (Φ.equiv.symm (hall_zero p₂ a₂ y₂))
    · push Not at hPAQ_zero
      right; right
      let R : AVertex → AVertex → Prop :=
        fun a b ↦ ((NMonoid.paq [] a []), (NMonoid.paq [] b [])) ∈ Φ.rel
      have hR : IsClosedRel R := by
        refine ⟨⟨fun a ↦ Φ.equiv.refl _, fun h ↦ Φ.equiv.symm h, fun h1 h2 ↦ Φ.equiv.trans h1 h2⟩,
          ?_⟩
        intro k a b hab
        have hk := Φ.mul_left (.pq [] [k]) hab
        have hact : ∀ v : AVertex, (.pq [] [k] : NMonoid) * .paq [] v [] =
            match evalQ k v with | none => 0 | some v' => .paq [] v' [] := by
          intro v
          simp only [nMul_eq, mulN, ofOptPA, leftAct, cancelQP, actQWord]
          cases evalQ k v <;> rfl
        rw [hact a, hact b] at hk
        cases ha : evalQ k a <;> cases hb : evalQ k b <;> rw [ha, hb] at hk <;> dsimp only at hk
        · change True; trivial
        · exact False.elim (hPAQ_zero [] _ [] (Φ.equiv.symm hk))
        · exact False.elim (hPAQ_zero [] _ [] hk)
        · exact (optRel_some_some _ _).mpr hk
      refine ⟨idealOfClosed hR, ?_⟩
      have hR_eq := eq_relX_idealOfClosed hR
      have hy_eq : ∀ {p₁ a₁ y₁ p₂ a₂ y₂},
          ((NMonoid.paq p₁ a₁ y₁), (NMonoid.paq p₂ a₂ y₂)) ∈ Φ.rel → y₁ = y₂ := by
        intro p₁ a₁ y₁ p₂ a₂ y₂ hrel
        have hlen : ∀ {pa₁ pb₁ uy₁ pa₂ pb₂ uy₂}, uy₁.length ≥ uy₂.length → uy₁ ≠ uy₂ →
            ((NMonoid.paq pa₁ pb₁ uy₁), (NMonoid.paq pa₂ pb₂ uy₂)) ∈ Φ.rel → False := by
          intro pa₁ pb₁ uy₁ pa₂ pb₂ uy₂ hle hne hxy
          have h1 := Φ.mul_right (.pq uy₁ []) hxy
          have hL : (.paq pa₁ pb₁ uy₁ : NMonoid) * .pq uy₁ [] = .paq pa₁ pb₁ [] := by
            simp [nMul_eq, mulN, ofOptQ, rightActQ, mulPQ, cancelQP_self, toPureQ]
          have hR_none : (.paq pa₂ pb₂ uy₂ : NMonoid) * .pq uy₁ [] = 0 := by
            simp only [nMul_eq, mulN, ofOptQ, rightActQ, mulPQ]
            cases hcan : cancelQP uy₂ uy₁ with
            | none => rfl
            | some res =>
              cases res with
              | inl l =>
                have hlt := congrArg List.length (cancelQP_eq_inl_imp hcan).2
                have hl_pos : 0 < l.length :=
                  List.length_pos_iff.mpr (cancelQP_eq_inl_imp hcan).1
                simp only [List.length_append] at hlt
                omega
              | inr r =>
                cases r with
                | nil =>
                  have heq := cancelQP_eq_inr_imp hcan
                  simp only [List.append_nil] at heq
                  exact absurd heq hne
                | cons _ _ => rfl
          rw [hL, hR_none] at h1
          exact hPAQ_zero pa₁ pb₁ [] h1
        by_contra hne
        rcases le_total y₂.length y₁.length with hle | hle
        · exact hlen hle hne hrel
        · exact hlen hle (Ne.symm hne) (Φ.equiv.symm hrel)
      have hp_eq : ∀ {p₁ a₁ y₁ p₂ a₂ y₂},
          ((NMonoid.paq p₁ a₁ y₁), (NMonoid.paq p₂ a₂ y₂)) ∈ Φ.rel → p₁ = p₂ := by
        intro p₁ a₁ y₁ p₂ a₂ y₂ hrel
        have hlen : ∀ {up₁ ua₁ uy₁ up₂ ua₂ uy₂}, up₁.length ≥ up₂.length → up₁ ≠ up₂ →
            ((NMonoid.paq up₁ ua₁ uy₁), (NMonoid.paq up₂ ua₂ uy₂)) ∈ Φ.rel → False := by
          intro up₁ ua₁ uy₁ up₂ ua₂ uy₂ hle hne hxy
          cases hcan : cancelQP up₁ up₂ with
          | none =>
            have h1 := Φ.mul_left (.pq [] up₁) hxy
            have hL : (.pq [] up₁ : NMonoid) * .paq up₁ ua₁ uy₁ = .paq [] ua₁ uy₁ := by
              simp [nMul_eq, mulN, ofOptPA, leftAct, cancelQP_self]
            have hR_none : (.pq [] up₁ : NMonoid) * .paq up₂ ua₂ uy₂ = 0 := by
              simp [nMul_eq, nZero_eq, mulN, ofOptPA, leftAct, hcan]
            rw [hL, hR_none] at h1
            exact hPAQ_zero [] ua₁ uy₁ h1
          | some res =>
            cases res with
            | inl l =>
              obtain ⟨hl_ne, hsplit⟩ := cancelQP_eq_inl_imp hcan
              cases l with
              | nil => exact absurd rfl hl_ne
              | cons k ks =>
                let op : SigmaOp := if k = .k0 then .k1 else .k0
                have hop : k ≠ op := by
                  dsimp [op]
                  split_ifs with hk
                  · rw [hk]; exact sigmaOp_k0_ne_k1
                  · exact hk
                have hop_eval : evalQ op ua₂ = some ua₂ := by
                  dsimp [op]; split_ifs <;> rfl
                have h1 := Φ.mul_left (.pq [] (up₂ ++ [op])) hxy
                have hL : (.pq [] (up₂ ++ [op]) : NMonoid) * .paq up₁ ua₁ uy₁ = 0 := by
                  rw [hsplit]
                  simp [nMul_eq, nZero_eq, mulN, ofOptPA, leftAct, cancelQP_append_left,
                    cancelQP_self_append, cancelQP, hop.symm]
                have hR_some : (.pq [] (up₂ ++ [op]) : NMonoid) * .paq up₂ ua₂ uy₂ =
                    .paq [] ua₂ uy₂ := by
                  simp [nMul_eq, mulN, ofOptPA, leftAct, cancelQP_append_left, cancelQP_self,
                    cancelQP, actQWord, hop_eval]
                rw [hL, hR_some] at h1
                exact hPAQ_zero [] ua₂ uy₂ (Φ.equiv.symm h1)
            | inr r =>
              have heq := cancelQP_eq_inr_imp hcan
              have hle2 := congrArg List.length heq
              simp only [List.length_append] at hle2
              have hr0 : r = [] := List.length_eq_zero_iff.mp (by omega)
              subst hr0
              simp only [List.append_nil] at heq
              exact absurd heq.symm hne
        by_contra hne
        rcases le_total p₂.length p₁.length with hle | hle
        · exact hlen hle hne hrel
        · exact hlen hle (Ne.symm hne) (Φ.equiv.symm hrel)
      ext ⟨x, y⟩
      cases x with
      | zero =>
        cases y with
        | zero => simp [thetaCong, Φ.equiv.refl]
        | pq p q => exact ⟨fun h ↦ False.elim (hPQ_zero p q (Φ.equiv.symm h)), False.elim⟩
        | paq p a y => exact ⟨fun h ↦ False.elim (hPAQ_zero p a y (Φ.equiv.symm h)), False.elim⟩
      | pq p₁ q₁ =>
        cases y with
        | zero => exact ⟨fun h ↦ False.elim (hPQ_zero p₁ q₁ h), False.elim⟩
        | pq p₂ q₂ => simpa [thetaCong] using hPQ_iso p₁ q₁ p₂ q₂
        | paq p₂ a₂ y₂ => exact ⟨fun h ↦ False.elim (hPQ_paq p₁ q₁ p₂ a₂ y₂ h), False.elim⟩
      | paq p₁ a₁ y₁ =>
        cases y with
        | zero => exact ⟨fun h ↦ False.elim (hPAQ_zero p₁ a₁ y₁ h), False.elim⟩
        | pq p₂ q₂ =>
          exact ⟨fun h ↦ False.elim (hPQ_paq p₂ q₂ p₁ a₁ y₁ (Φ.equiv.symm h)), False.elim⟩
        | paq p₂ a₂ y₂ =>
          simp only [thetaCong, Set.mem_ofPred_eq]
          constructor
          · intro hrel
            have hp : p₁ = p₂ := hp_eq hrel
            have hy : y₁ = y₂ := hy_eq hrel
            subst hp hy
            have hstrip := Φ.mul_right (.pq y₁ []) (Φ.mul_left (.pq [] p₁) hrel)
            have h1 : ((.pq [] p₁ : NMonoid) * .paq p₁ a₁ y₁) * .pq y₁ [] =
                .paq [] a₁ [] := by
              simp [nMul_eq, mulN, ofOptPA, ofOptQ, leftAct, rightActQ, mulPQ, cancelQP_self,
                toPureQ]
            have h2 : ((.pq [] p₁ : NMonoid) * .paq p₁ a₂ y₁) * .pq y₁ [] =
                .paq [] a₂ [] := by
              simp [nMul_eq, mulN, ofOptPA, ofOptQ, leftAct, rightActQ, mulPQ, cancelQP_self,
                toPureQ]
            rw [h1, h2] at hstrip
            have hR12 : R a₁ a₂ := hstrip
            rw [hR_eq] at hR12
            exact ⟨rfl, rfl, hR12⟩
          · rintro ⟨rfl, rfl, hrel⟩
            rw [← hR_eq] at hrel
            have hbuild := Φ.mul_right (.pq [] y₁) (Φ.mul_left (.pq p₁ []) hrel)
            have h1 : ((.pq p₁ [] : NMonoid) * .paq [] a₁ []) * .pq [] y₁ =
                .paq p₁ a₁ y₁ := by
              simp [nMul_eq, mulN, ofOptPA, ofOptQ, leftAct, rightActQ, mulPQ, cancelQP, toPureQ]
            have h2 : ((.pq p₁ [] : NMonoid) * .paq [] a₂ []) * .pq [] y₁ =
                .paq p₁ a₂ y₁ := by
              simp [nMul_eq, mulN, ofOptPA, ofOptQ, leftAct, rightActQ, mulPQ, cancelQP, toPureQ]
            rwa [h1, h2] at hbuild

end NMonoidCongruences

end Papers.arxiv_2601_07116
