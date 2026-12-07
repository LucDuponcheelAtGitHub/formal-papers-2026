module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Ciccarelli, Fabio Furini, "A tight
   1/3-approximation algorithm and fully polynomial-time approximation schemes for the Colored
   Knapsack Problem", arXiv:2609.17713 (v1), https://arxiv.org/abs/2609.17713v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Rat.Defs
public import Mathlib.Order.Defs.LinearOrder
public import Papers.arxiv_2609_17713.StepModel

import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lexicographic Dual Rationals (`DualQ`)

Provides `DualQ` (`val + eps * δ` over `ℚ × ℚ` with lexicographic linear order), scaling,
infinitesimal evaluation `DualQ.eval`, and `DualQ.exists_pos_eval_iff` showing any finite system
of inequalities in `DualQ` transfers to `ℚ` for all sufficiently small `δ > 0`.
-/

public section

namespace Papers.arxiv_2609_17713

/-- Dual rational number `val + eps * δ` representing first-order perturbations for small
`δ > 0`, ordered lexicographically. -/
@[ext]
structure DualQ where
  /-- Standard rational part. -/
  val : ℚ
  /-- Infinitesimal `δ`-coefficient. -/
  eps : ℚ
  deriving DecidableEq, Repr

namespace DualQ

instance : Zero DualQ := ⟨⟨0, 0⟩⟩
instance : Add DualQ := ⟨fun a b ↦ ⟨a.val + b.val, a.eps + b.eps⟩⟩
instance : Neg DualQ := ⟨fun a ↦ ⟨-a.val, -a.eps⟩⟩
instance : Sub DualQ := ⟨fun a b ↦ ⟨a.val - b.val, a.eps - b.eps⟩⟩

/-- Scalar multiplication by a rational `q : ℚ`. -/
@[expose] def scale (q : ℚ) (a : DualQ) : DualQ := ⟨q * a.val, q * a.eps⟩

/-- Lexicographic weak inequality `≤` on dual rationals `a.val + a.eps * ε`. -/
@[expose] def dualLe (a b : DualQ) : Prop :=
  a.val < b.val ∨ (a.val = b.val ∧ a.eps ≤ b.eps)

/-- Lexicographic strict inequality `<` on dual rationals `a.val + a.eps * ε`. -/
@[expose] def dualLt (a b : DualQ) : Prop :=
  a.val < b.val ∨ (a.val = b.val ∧ a.eps < b.eps)

instance : LinearOrder DualQ where
  le := dualLe
  lt := dualLt
  le_refl a := Or.inr ⟨rfl, Rat.le_refl⟩
  le_trans a b c hab hbc := by
    rcases hab with h1 | ⟨h1, h2⟩ <;> rcases hbc with h3 | ⟨h3, h4⟩
    · exact Or.inl (lt_trans h1 h3)
    · exact Or.inl (by rw [← h3]; exact h1)
    · exact Or.inl (by rw [h1]; exact h3)
    · exact Or.inr ⟨h1.trans h3, le_trans h2 h4⟩
  lt_iff_le_not_ge a b := by
    simp only [dualLe, dualLt]
    constructor
    · rintro (h | ⟨h1, h2⟩)
      · exact ⟨Or.inl h, fun hba ↦ by rcases hba with h3 | ⟨h3, _⟩ <;> linarith⟩
      · exact ⟨Or.inr ⟨h1, le_of_lt h2⟩, fun hba ↦ by rcases hba with h3 | ⟨_, h4⟩ <;> linarith⟩
    · rintro ⟨hab, hba⟩
      rcases hab with h | ⟨h1, h2⟩
      · exact Or.inl h
      · refine Or.inr ⟨h1, lt_of_le_of_ne h2 ?_⟩
        intro heq
        exact hba (Or.inr ⟨h1.symm, le_of_eq heq.symm⟩)
  le_antisymm a b hab hba := by
    rcases hab with h1 | ⟨h1, h2⟩ <;> rcases hba with h3 | ⟨h3, h4⟩
    · exact absurd (lt_trans h1 h3) (lt_irrefl _)
    · linarith
    · linarith
    · ext <;> [exact h1; exact le_antisymm h2 h4]
  le_total a b := by
    rcases lt_trichotomy a.val b.val with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases le_total a.eps b.eps with he | he
      · exact Or.inl (Or.inr ⟨h, he⟩)
      · exact Or.inr (Or.inr ⟨h.symm, he⟩)
    · exact Or.inr (Or.inl h)
  toDecidableLE a b :=
    inferInstanceAs (Decidable (a.val < b.val ∨ (a.val = b.val ∧ a.eps ≤ b.eps)))
  toDecidableLT a b :=
    inferInstanceAs (Decidable (a.val < b.val ∨ (a.val = b.val ∧ a.eps < b.eps)))
  toDecidableEq := inferInstance

theorem le_def (a b : DualQ) : a ≤ b ↔ a.val < b.val ∨ (a.val = b.val ∧ a.eps ≤ b.eps) := Iff.rfl
theorem lt_def (a b : DualQ) : a < b ↔ a.val < b.val ∨ (a.val = b.val ∧ a.eps < b.eps) := Iff.rfl

@[simp] theorem zero_val : (0 : DualQ).val = 0 := rfl
@[simp] theorem zero_eps : (0 : DualQ).eps = 0 := rfl
@[simp] theorem add_val (a b : DualQ) : (a + b).val = a.val + b.val := rfl
@[simp] theorem add_eps (a b : DualQ) : (a + b).eps = a.eps + b.eps := rfl
@[simp] theorem sub_val (a b : DualQ) : (a - b).val = a.val - b.val := rfl
@[simp] theorem sub_eps (a b : DualQ) : (a - b).eps = a.eps - b.eps := rfl
@[simp] theorem neg_val (a : DualQ) : (-a).val = -a.val := rfl
@[simp] theorem neg_eps (a : DualQ) : (-a).eps = -a.eps := rfl
@[simp] theorem scale_val (q : ℚ) (a : DualQ) : (scale q a).val = q * a.val := rfl
@[simp] theorem scale_eps (q : ℚ) (a : DualQ) : (scale q a).eps = q * a.eps := rfl

theorem add_comm (a b : DualQ) : a + b = b + a := by
  ext <;> simp [_root_.add_comm]

theorem add_assoc (a b c : DualQ) : a + b + c = a + (b + c) := by
  ext <;> simp [_root_.add_assoc]

theorem add_zero (a : DualQ) : a + 0 = a := by cases a; ext <;> simp
theorem zero_add (a : DualQ) : 0 + a = a := by cases a; ext <;> simp
theorem sub_self (a : DualQ) : a - a = 0 := by cases a; ext <;> simp
theorem add_sub_cancel (a b : DualQ) : a + b - b = a := by ext <;> simp
theorem sub_add_cancel (a b : DualQ) : a - b + b = a := by ext <;> simp

theorem scale_add (q : ℚ) (a b : DualQ) : scale q (a + b) = scale q a + scale q b := by
  ext <;> simp [mul_add]

theorem scale_sub (q : ℚ) (a b : DualQ) : scale q (a - b) = scale q a - scale q b := by
  ext <;> simp [mul_sub]

theorem add_scale (p q : ℚ) (a : DualQ) : scale (p + q) a = scale p a + scale q a := by
  cases a; ext <;> simp [add_mul]

theorem sub_scale (p q : ℚ) (a : DualQ) : scale (p - q) a = scale p a - scale q a := by
  cases a; ext <;> simp [sub_mul]

theorem scale_scale (p q : ℚ) (a : DualQ) : scale p (scale q a) = scale (p * q) a := by
  cases a; ext <;> simp [mul_assoc]

theorem one_scale (a : DualQ) : scale 1 a = a := by cases a; ext <;> simp
theorem zero_scale (a : DualQ) : scale 0 a = 0 := by cases a; ext <;> simp
theorem scale_zero (q : ℚ) : scale q 0 = 0 := by ext <;> simp

theorem add_le_add_left {a b : DualQ} (h : a ≤ b) (c : DualQ) : c + a ≤ c + b := by
  rcases h with h1 | ⟨h1, h2⟩
  · exact Or.inl (by simp [h1])
  · exact Or.inr ⟨by simp [h1], by simp; linarith⟩

theorem add_le_add {a b c d : DualQ} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  rcases h1 with h1 | ⟨h1a, h1b⟩ <;> rcases h2 with h2 | ⟨h2a, h2b⟩
  · exact Or.inl (by simp; linarith)
  · exact Or.inl (by simp; linarith)
  · exact Or.inl (by simp; linarith)
  · exact Or.inr ⟨by simp [h1a, h2a], by simp; linarith⟩

theorem scale_le_scale_of_nonneg {q : ℚ} (hq : 0 ≤ q) {a b : DualQ} (h : a ≤ b) :
    scale q a ≤ scale q b := by
  rcases eq_or_lt_of_le hq with rfl | hpos
  · simp [zero_scale]
  · rcases h with h1 | ⟨h1, h2⟩
    · exact Or.inl (by simp; nlinarith)
    · exact Or.inr ⟨by simp [h1], by simp; nlinarith⟩

theorem scale_nonneg_of_nonneg {q : ℚ} (hq : 0 ≤ q) {a : DualQ} (ha : 0 ≤ a) :
    0 ≤ scale q a := by
  have h := scale_le_scale_of_nonneg hq ha
  rwa [scale_zero] at h

theorem max_zero_sub_scale {a b : DualQ} {q : ℚ} (hq : 0 ≤ q) :
    scale q (max 0 (a - b)) = max 0 (scale q a - scale q b) := by
  rw [← scale_sub]
  by_cases h : (0 : DualQ) ≤ a - b
  · have hq0 : (0 : DualQ) ≤ scale q (a - b) := scale_nonneg_of_nonneg hq h
    rw [max_eq_right h, max_eq_right hq0]
  · have hle : a - b ≤ 0 := le_of_not_ge h
    have hq0 : scale q (a - b) ≤ 0 := by
      have hs := scale_le_scale_of_nonneg hq hle
      rwa [scale_zero] at hs
    rw [max_eq_left hle, max_eq_left hq0, scale_zero]

/-- Evaluation of a dual number at a rational step `δ`. -/
@[expose] def eval (δ : ℚ) (x : DualQ) : ℚ := x.val + δ * x.eps

theorem eval_def (δ : ℚ) (x : DualQ) : eval δ x = x.val + δ * x.eps := rfl

@[simp] theorem eval_zero (δ : ℚ) : eval δ 0 = 0 := by simp [eval]
@[simp] theorem eval_add (δ : ℚ) (a b : DualQ) : eval δ (a + b) = eval δ a + eval δ b := by
  simp [eval]; ring
@[simp] theorem eval_sub (δ : ℚ) (a b : DualQ) : eval δ (a - b) = eval δ a - eval δ b := by
  simp [eval]; ring
@[simp] theorem eval_scale (δ q : ℚ) (a : DualQ) : eval δ (scale q a) = q * eval δ a := by
  simp [eval]; ring

/-- For any finite list of pairs of `DualQ`, sufficiently small `δ > 0` preserves all strict
and weak inequalities. -/
theorem exists_pos_eval_iff :
    ∀ L : List (DualQ × DualQ), ∃ δ₀ : ℚ, 0 < δ₀ ∧
      ∀ δ : ℚ, 0 < δ → δ < δ₀ → ∀ p ∈ L,
        (p.1 < p.2 ↔ eval δ p.1 < eval δ p.2) ∧
        (p.1 ≤ p.2 ↔ eval δ p.1 ≤ eval δ p.2)
  | [] => ⟨1, one_pos, fun _ _ _ _ hp ↦ by simp at hp⟩
  | p :: ps => by
      obtain ⟨δ₁, hδ₁, hps⟩ := exists_pos_eval_iff ps
      have hp1 : ∃ δ₂ : ℚ, 0 < δ₂ ∧ ∀ δ : ℚ, 0 < δ → δ < δ₂ →
          (p.1 < p.2 ↔ eval δ p.1 < eval δ p.2) ∧
          (p.1 ≤ p.2 ↔ eval δ p.1 ≤ eval δ p.2) := by
        rcases lt_trichotomy p.1.val p.2.val with hlt | heq | hgt
        · refine ⟨(p.2.val - p.1.val) / (|p.1.eps - p.2.eps| + 1), by positivity, ?_⟩
          intro δ hpos hltδ
          have hmul : δ * |p.1.eps - p.2.eps| < p.2.val - p.1.val := by
            have hd : 0 < |p.1.eps - p.2.eps| + 1 := by positivity
            have h1 := (lt_div_iff₀ hd).mp hltδ
            nlinarith [abs_nonneg (p.1.eps - p.2.eps)]
          have hdiff : eval δ p.1 < eval δ p.2 := by
            simp only [eval]
            nlinarith [le_abs_self (p.1.eps - p.2.eps), neg_abs_le (p.1.eps - p.2.eps)]
          have h1 : p.1 < p.2 := (lt_def _ _).mpr (Or.inl hlt)
          have h2 : p.1 ≤ p.2 := (le_def _ _).mpr (Or.inl hlt)
          exact ⟨⟨fun _ ↦ hdiff, fun _ ↦ h1⟩, ⟨fun _ ↦ le_of_lt hdiff, fun _ ↦ h2⟩⟩
        · refine ⟨1, one_pos, fun δ hpos _ ↦ ?_⟩
          simp only [lt_def, le_def, eval, heq, lt_self_iff_false, false_or, true_and]
          constructor <;> constructor <;> intro h <;> nlinarith
        · refine ⟨(p.1.val - p.2.val) / (|p.2.eps - p.1.eps| + 1), by positivity, ?_⟩
          intro δ hpos hltδ
          have hmul : δ * |p.2.eps - p.1.eps| < p.1.val - p.2.val := by
            have hd : 0 < |p.2.eps - p.1.eps| + 1 := by positivity
            have h1 := (lt_div_iff₀ hd).mp hltδ
            nlinarith [abs_nonneg (p.2.eps - p.1.eps)]
          have hdiff : eval δ p.2 < eval δ p.1 := by
            simp only [eval]
            nlinarith [le_abs_self (p.2.eps - p.1.eps), neg_abs_le (p.2.eps - p.1.eps)]
          have h1 : ¬ p.1 < p.2 := fun h ↦ by
            rcases (lt_def _ _).mp h with h | ⟨h', _⟩ <;> linarith
          have h2 : ¬ p.1 ≤ p.2 := fun h ↦ by
            rcases (le_def _ _).mp h with h | ⟨h', _⟩ <;> linarith
          exact ⟨⟨fun h ↦ absurd h h1, fun h ↦ absurd h (not_lt_of_gt hdiff)⟩,
                 ⟨fun h ↦ absurd h h2, fun h ↦ absurd h (not_le_of_gt hdiff)⟩⟩
      obtain ⟨δ₂, hδ₂, hp2⟩ := hp1
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun δ hpos hlt q hq ↦ ?_⟩
      rcases List.mem_cons.mp hq with rfl | hqs
      · exact hp2 δ hpos (lt_of_lt_of_le hlt (min_le_right _ _))
      · exact hps δ hpos (lt_of_lt_of_le hlt (min_le_left _ _)) q hqs

end DualQ

/-! ### 1D Piecewise-Linear Objective Representation on `DualQ` -/

/-- Objective value `c • x + ∑ (α, β) ∈ terms, max 0 (α - β • x)` on `DualQ`. -/
@[expose] def evalObj1D (c : ℚ) (terms : List (DualQ × ℚ)) (x : DualQ) : DualQ :=
  DualQ.scale c x + (terms.map fun t ↦ max 0 (t.1 - DualQ.scale t.2 x)).foldl (· + ·) 0

theorem evalObj1D_def (c : ℚ) (terms : List (DualQ × ℚ)) (x : DualQ) :
    evalObj1D c terms x =
      DualQ.scale c x + (terms.map fun t ↦ max 0 (t.1 - DualQ.scale t.2 x)).foldl (· + ·) 0 := rfl

private lemma foldl_add_dual (init : DualQ) :
    ∀ l : List DualQ, l.foldl (· + ·) init = init + l.foldl (· + ·) 0
  | [] => by simp [DualQ.add_zero]
  | a :: as => by
      simp only [List.foldl_cons, DualQ.zero_add]
      rw [foldl_add_dual (init + a) as, foldl_add_dual a as, DualQ.add_assoc]

theorem foldl_add_cons (a : DualQ) (l : List DualQ) :
    (a :: l).foldl (· + ·) 0 = a + l.foldl (· + ·) 0 := by
  rw [List.foldl_cons, DualQ.zero_add, foldl_add_dual a l]

theorem foldl_add_append (l₁ l₂ : List DualQ) :
    (l₁ ++ l₂).foldl (· + ·) 0 = l₁.foldl (· + ·) 0 + l₂.foldl (· + ·) 0 := by
  induction l₁ with
  | nil => simp [DualQ.zero_add]
  | cons a as ih => simp only [List.cons_append, foldl_add_cons, ih, DualQ.add_assoc]

theorem foldl_add_perm {l₁ l₂ : List DualQ} (hp : l₁.Perm l₂) :
    l₁.foldl (· + ·) 0 = l₂.foldl (· + ·) 0 := by
  induction hp with
  | nil => rfl
  | cons a _ ih => simp only [foldl_add_cons, ih]
  | swap a b l =>
      simp only [foldl_add_cons, ← DualQ.add_assoc]
      rw [DualQ.add_comm b a]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- Canonical breakpoint representation `(bp, weight)` for `max 0 (x - bp)` with `0 < weight`. -/
@[expose] def prepTerms1D (c : ℚ) :
    List (DualQ × ℚ) → Timed (DualQ × ℚ × List (DualQ × ℚ))
  | [] => Timed.pure (0, c, [])
  | (α, β) :: rest =>
      (prepTerms1D c rest).bind fun (const0, s0, bps) ↦
        if β = 0 then
          Timed.pure (const0 + max 0 α, s0, bps) |>.tick 1
        else if 0 < β then
          Timed.pure (const0 + α, s0 - β, (DualQ.scale (1 / β) α, β) :: bps) |>.tick 1
        else
          Timed.pure (const0, s0, (DualQ.scale (1 / β) α, -β) :: bps) |>.tick 1

theorem prepTerms1D_steps_le (c : ℚ) :
    ∀ terms : List (DualQ × ℚ), (prepTerms1D c terms).steps ≤ terms.length
  | [] => by simp [prepTerms1D]
  | (α, β) :: rest => by
      have ih := prepTerms1D_steps_le c rest
      unfold prepTerms1D
      simp only [Timed.bind_steps, List.length_cons]
      split_ifs <;> simp only [Timed.tick_steps, Timed.pure_steps] <;> omega

/-- Canonical 1D objective value `const0 + s0 • x + ∑ (bp, w) ∈ bps, w • max 0 (x - bp)`. -/
@[expose] def evalBps1D (s0 : ℚ) (bps : List (DualQ × ℚ)) (x : DualQ) : DualQ :=
  DualQ.scale s0 x + (bps.map fun p ↦ DualQ.scale p.2 (max 0 (x - p.1))).foldl (· + ·) 0

theorem evalBps1D_def (s0 : ℚ) (bps : List (DualQ × ℚ)) (x : DualQ) :
    evalBps1D s0 bps x =
      DualQ.scale s0 x + (bps.map fun p ↦ DualQ.scale p.2 (max 0 (x - p.1))).foldl (· + ·) 0 :=
  rfl

private lemma max_zero_sub_of_pos {α x : DualQ} {β : ℚ} (hβ : 0 < β) :
    max 0 (α - DualQ.scale β x) =
      α - DualQ.scale β x + DualQ.scale β (max 0 (x - DualQ.scale (1 / β) α)) := by
  have h1 : DualQ.scale β (x - DualQ.scale (1 / β) α) = DualQ.scale β x - α := by
    rw [DualQ.scale_sub, DualQ.scale_scale, mul_one_div_cancel (ne_of_gt hβ), DualQ.one_scale]
  rw [DualQ.max_zero_sub_scale (le_of_lt hβ), DualQ.scale_scale,
    mul_one_div_cancel (ne_of_gt hβ), DualQ.one_scale]
  by_cases h : (0 : DualQ) ≤ α - DualQ.scale β x
  · have hle : DualQ.scale β x - α ≤ 0 := by
      have := DualQ.add_le_add_left h (DualQ.scale β x - α)
      have heq1 : DualQ.scale β x - α + 0 = DualQ.scale β x - α := DualQ.add_zero _
      have heq2 : DualQ.scale β x - α + (α - DualQ.scale β x) = 0 := by ext <;> simp
      rw [heq1, heq2] at this; exact this
    rw [max_eq_right h, max_eq_left hle, DualQ.add_zero]
  · have hle : α - DualQ.scale β x ≤ 0 := le_of_not_ge h
    have hge : (0 : DualQ) ≤ DualQ.scale β x - α := by
      have := DualQ.add_le_add_left hle (DualQ.scale β x - α)
      have heq1 : DualQ.scale β x - α + (α - DualQ.scale β x) = 0 := by ext <;> simp
      have heq2 : DualQ.scale β x - α + 0 = DualQ.scale β x - α := DualQ.add_zero _
      rw [heq1, heq2] at this; exact this
    rw [max_eq_left hle, max_eq_right hge]
    ext <;> simp

private lemma max_zero_sub_of_neg {α x : DualQ} {β : ℚ} (hβ : β < 0) :
    max 0 (α - DualQ.scale β x) = DualQ.scale (-β) (max 0 (x - DualQ.scale (1 / β) α)) := by
  have hpos : 0 < -β := neg_pos.mpr hβ
  rw [DualQ.max_zero_sub_scale (le_of_lt hpos), DualQ.scale_scale]
  have hmul : (-β) * (1 / β) = -1 := by field_simp [ne_of_lt hβ]
  rw [hmul]
  have h1 : DualQ.scale (-β) x - DualQ.scale (-1) α = α - DualQ.scale β x := by
    ext <;> simp <;> ring
  rw [h1]

theorem prepTerms1D_spec (c : ℚ) :
    ∀ (terms : List (DualQ × ℚ)),
      let res := (prepTerms1D c terms).val
      res.2.2.length ≤ terms.length ∧
      (∀ p ∈ res.2.2, 0 < p.2) ∧
      (∀ x : DualQ, evalObj1D c terms x = res.1 + evalBps1D res.2.1 res.2.2 x) := by
  intro terms
  induction terms with
  | nil =>
      refine ⟨le_rfl, fun _ h ↦ by simp [prepTerms1D] at h, fun x ↦ ?_⟩
      ext <;> simp [prepTerms1D, evalObj1D, evalBps1D]
  | cons t rest ih =>
      rcases t with ⟨α, β⟩
      obtain ⟨hlen, hpos, heval⟩ := ih
      unfold prepTerms1D
      simp only [Timed.bind_val]
      rcases hres : (prepTerms1D c rest).val with ⟨const0, s0, bps⟩
      rw [hres] at hlen hpos heval
      dsimp only at hlen hpos heval
      by_cases h0 : β = 0
      · subst h0
        simp only [↓reduceIte, Timed.tick_val, Timed.pure_val, List.length_cons]
        refine ⟨by omega, hpos, fun x ↦ ?_⟩
        have hsub : α - DualQ.scale 0 x = α := by ext <;> simp
        have hx := heval x
        simp only [evalObj1D, evalBps1D, List.map_cons, foldl_add_cons, hsub] at hx ⊢
        have hv := congrArg DualQ.val hx
        have he := congrArg DualQ.eps hx
        simp at hv he
        ext <;> simp <;> linarith
      · by_cases hp : 0 < β
        · simp only [h0, ↓reduceIte, hp, Timed.tick_val, Timed.pure_val, List.length_cons,
            List.mem_cons]
          refine ⟨by omega, ?_, fun x ↦ ?_⟩
          · rintro p (rfl | hp')
            · exact hp
            · exact hpos p hp'
          · have hx := heval x
            simp only [evalObj1D, evalBps1D, List.map_cons, foldl_add_cons] at hx ⊢
            rw [max_zero_sub_of_pos hp]
            have hv := congrArg DualQ.val hx
            have he := congrArg DualQ.eps hx
            simp at hv he
            ext <;> simp [DualQ.sub_scale] <;> linarith
        · have hn : β < 0 := lt_of_le_of_ne (le_of_not_gt hp) h0
          simp only [h0, ↓reduceIte, hp, Timed.tick_val, Timed.pure_val, List.length_cons,
            List.mem_cons]
          refine ⟨by omega, ?_, fun x ↦ ?_⟩
          · rintro p (rfl | hp')
            · exact neg_pos.mpr hn
            · exact hpos p hp'
          · have hx := heval x
            simp only [evalObj1D, evalBps1D, List.map_cons, foldl_add_cons] at hx ⊢
            rw [max_zero_sub_of_neg hn]
            have hv := congrArg DualQ.val hx
            have he := congrArg DualQ.eps hx
            simp at hv he
            ext <;> simp <;> linarith

end Papers.arxiv_2609_17713
