module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Lewis-Pye, "Reaching Univalency with
   Subquadratic Communication", arXiv:2602.05356, https://arxiv.org/abs/2602.05356. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_05356.ProbabilisticRPK
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counterexample to Literal Lemma 6 (`arXiv:2602.05356`)

This module proves `lemma_good_implies_correct_literal_false`, showing that under the literal
Step-1 threshold `k (2/3 - ε/2)` and literal bad-sampling tolerance `ε/2` (`main.tex:397, 436-437`),
there exists a concrete instance (`n = 100`, `f = 23`, `ε = 1/10`, `k = 100`) satisfying all
standing hypotheses in which **zero** correct processors have bad sampling under
`IsBadForLiteral` and yet `36` correct processors output `false` while `36` output `true` for
every choice of committee outputs `outC1, outC2`, violating `ε`-Agreement (`36 ≥ 10 = n ε`).
-/

public section

namespace Papers.arxiv_2602_05356

open Finset

private theorem card_filter_lt_fin100 (a : ℕ) (ha : a ≤ 100) :
    (univ.filter (fun j : Fin 100 => j.val < a)).card = a := by
  have heq : univ.filter (fun j : Fin 100 => j.val < a) =
      (univ : Finset (Fin a)).map ⟨fun i : Fin a => ⟨i.val, lt_of_lt_of_le i.isLt ha⟩,
        fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩ := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_map]
    constructor
    · intro hj; exact ⟨⟨j.val, hj⟩, Fin.ext rfl⟩
    · rintro ⟨i, rfl⟩; exact i.isLt
  rw [heq, card_map, card_univ, Fintype.card_fin]

private theorem card_filter_Ico_fin100 (a b : ℕ) (hab : a ≤ b) (hb : b ≤ 100) :
    (univ.filter (fun j : Fin 100 => a ≤ j.val ∧ j.val < b)).card = b - a := by
  have hdisj : Disjoint (univ.filter (fun j : Fin 100 => j.val < a))
      (univ.filter (fun j : Fin 100 => a ≤ j.val ∧ j.val < b)) := by
    rw [Finset.disjoint_filter]; intro j _ h1 h2; omega
  have hunion : univ.filter (fun j : Fin 100 => j.val < a) ∪
      univ.filter (fun j : Fin 100 => a ≤ j.val ∧ j.val < b) =
      univ.filter (fun j : Fin 100 => j.val < b) := by
    ext j; simp only [mem_union, mem_filter, mem_univ, true_and]; omega
  have h1 := card_union_of_disjoint hdisj
  rw [hunion, card_filter_lt_fin100 a (hab.trans hb), card_filter_lt_fin100 b hb] at h1
  omega

private theorem card_filter_ge_fin100 (a : ℕ) (ha : a ≤ 100) :
    (univ.filter (fun j : Fin 100 => a ≤ j.val)).card = 100 - a := by
  have h := card_filter_Ico_fin100 a 100 ha le_rfl
  convert h using 2
  ext j; simp

private def piece3 (a b : ℕ) (x y z : Fin 100) (j : Fin 100) : Fin 100 :=
  if j.val < a then x else if j.val < b then y else z

private def piece4 (a b c : ℕ) (x y z w : Fin 100) (j : Fin 100) : Fin 100 :=
  if j.val < a then x else if j.val < b then y else if j.val < c then z else w

private theorem card_filter_piece3 (a b : ℕ) (hab : a ≤ b) (hb : b ≤ 100)
    (x y z : Fin 100) (P : Fin 100 → Prop) [DecidablePred P] :
    (univ.filter (fun j : Fin 100 => P (piece3 a b x y z j))).card =
      (if P x then a else 0) + (if P y then b - a else 0) + (if P z then 100 - b else 0) := by
  let I1 := univ.filter (fun j : Fin 100 => j.val < a)
  let I2 := univ.filter (fun j : Fin 100 => a ≤ j.val ∧ j.val < b)
  let I3 := univ.filter (fun j : Fin 100 => b ≤ j.val)
  let Q : Fin 100 → Prop := fun j => P (piece3 a b x y z j)
  have hpart : (univ : Finset (Fin 100)) = I1 ∪ I2 ∪ I3 := by
    ext j; simp only [mem_univ, mem_union, I1, I2, I3, mem_filter, true_and, true_iff]; omega
  have hd12 : Disjoint (I1.filter Q) (I2.filter Q) := by
    rw [Finset.disjoint_left]; intro j h1 h2
    simp only [I1, I2, mem_filter, mem_univ, true_and] at h1 h2; omega
  have hd123 : Disjoint ((I1 ∪ I2).filter Q) (I3.filter Q) := by
    rw [Finset.disjoint_left]; intro j h1 h2
    simp only [I1, I2, I3, mem_filter, mem_union, mem_univ, true_and] at h1 h2; omega
  have hsplit : (univ.filter Q).card = (I1.filter Q).card + (I2.filter Q).card +
      (I3.filter Q).card := by
    conv_lhs => rw [hpart]
    rw [filter_union, card_union_of_disjoint hd123, filter_union, card_union_of_disjoint hd12]
  have h1 : (I1.filter Q).card = if P x then a else 0 := by
    have heq : I1.filter Q = I1.filter (fun _ => P x) := by
      refine filter_congr fun j hj => ?_
      simp only [I1, mem_filter, mem_univ, true_and] at hj
      simp only [Q, piece3, hj, ↓reduceIte]
    rw [heq]; by_cases hx : P x <;> simp [hx, I1, card_filter_lt_fin100 a (hab.trans hb)]
  have h2 : (I2.filter Q).card = if P y then b - a else 0 := by
    have heq : I2.filter Q = I2.filter (fun _ => P y) := by
      refine filter_congr fun j hj => ?_
      simp only [I2, mem_filter, mem_univ, true_and] at hj
      have hna : ¬ j.val < a := by omega
      simp only [Q, piece3, hna, hj.2, ↓reduceIte]
    rw [heq]; by_cases hy : P y <;> simp [hy, I2, card_filter_Ico_fin100 a b hab hb]
  have h3 : (I3.filter Q).card = if P z then 100 - b else 0 := by
    have heq : I3.filter Q = I3.filter (fun _ => P z) := by
      refine filter_congr fun j hj => ?_
      simp only [I3, mem_filter, mem_univ, true_and] at hj
      have hna : ¬ j.val < a := by omega
      have hnb : ¬ j.val < b := by omega
      simp only [Q, piece3, hna, hnb, ↓reduceIte]
    rw [heq]; by_cases hz : P z <;> simp [hz, I3, card_filter_ge_fin100 b hb]
  rw [hsplit, h1, h2, h3]

private theorem card_filter_piece4 (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ 100)
    (x y z w : Fin 100) (P : Fin 100 → Prop) [DecidablePred P] :
    (univ.filter (fun j : Fin 100 => P (piece4 a b c x y z w j))).card =
      (if P x then a else 0) + (if P y then b - a else 0) +
      (if P z then c - b else 0) + (if P w then 100 - c else 0) := by
  let I1 := univ.filter (fun j : Fin 100 => j.val < a)
  let I2 := univ.filter (fun j : Fin 100 => a ≤ j.val ∧ j.val < b)
  let I3 := univ.filter (fun j : Fin 100 => b ≤ j.val ∧ j.val < c)
  let I4 := univ.filter (fun j : Fin 100 => c ≤ j.val)
  let Q : Fin 100 → Prop := fun j => P (piece4 a b c x y z w j)
  have hpart : (univ : Finset (Fin 100)) = I1 ∪ I2 ∪ I3 ∪ I4 := by
    ext j; simp only [mem_univ, mem_union, I1, I2, I3, I4, mem_filter, true_and, true_iff]; omega
  have hd12 : Disjoint (I1.filter Q) (I2.filter Q) := by
    rw [Finset.disjoint_left]; intro j h1 h2
    simp only [I1, I2, mem_filter, mem_univ, true_and] at h1 h2; omega
  have hd123 : Disjoint ((I1 ∪ I2).filter Q) (I3.filter Q) := by
    rw [Finset.disjoint_left]; intro j h1 h2
    simp only [I1, I2, I3, mem_filter, mem_union, mem_univ, true_and] at h1 h2; omega
  have hd1234 : Disjoint ((I1 ∪ I2 ∪ I3).filter Q) (I4.filter Q) := by
    rw [Finset.disjoint_left]; intro j h1 h2
    simp only [I1, I2, I3, I4, mem_filter, mem_union, mem_univ, true_and] at h1 h2; omega
  have hsplit : (univ.filter Q).card = (I1.filter Q).card + (I2.filter Q).card +
      (I3.filter Q).card + (I4.filter Q).card := by
    conv_lhs => rw [hpart]
    rw [filter_union, card_union_of_disjoint hd1234, filter_union,
      card_union_of_disjoint hd123, filter_union, card_union_of_disjoint hd12]
  have h1 : (I1.filter Q).card = if P x then a else 0 := by
    have heq : I1.filter Q = I1.filter (fun _ => P x) := by
      refine filter_congr fun j hj => ?_
      simp only [I1, mem_filter, mem_univ, true_and] at hj
      simp only [Q, piece4, hj, ↓reduceIte]
    rw [heq]
    by_cases hx : P x <;> simp [hx, I1, card_filter_lt_fin100 a (hab.trans (hbc.trans hc))]
  have h2 : (I2.filter Q).card = if P y then b - a else 0 := by
    have heq : I2.filter Q = I2.filter (fun _ => P y) := by
      refine filter_congr fun j hj => ?_
      simp only [I2, mem_filter, mem_univ, true_and] at hj
      have hna : ¬ j.val < a := by omega
      simp only [Q, piece4, hna, hj.2, ↓reduceIte]
    rw [heq]; by_cases hy : P y <;> simp [hy, I2, card_filter_Ico_fin100 a b hab (hbc.trans hc)]
  have h3 : (I3.filter Q).card = if P z then c - b else 0 := by
    have heq : I3.filter Q = I3.filter (fun _ => P z) := by
      refine filter_congr fun j hj => ?_
      simp only [I3, mem_filter, mem_univ, true_and] at hj
      have hna : ¬ j.val < a := by omega
      have hnb : ¬ j.val < b := by omega
      simp only [Q, piece4, hna, hnb, hj.2, ↓reduceIte]
    rw [heq]; by_cases hz : P z <;> simp [hz, I3, card_filter_Ico_fin100 b c hbc hc]
  have h4 : (I4.filter Q).card = if P w then 100 - c else 0 := by
    have heq : I4.filter Q = I4.filter (fun _ => P w) := by
      refine filter_congr fun j hj => ?_
      simp only [I4, mem_filter, mem_univ, true_and] at hj
      have hna : ¬ j.val < a := by omega
      have hnb : ¬ j.val < b := by omega
      have hnc : ¬ j.val < c := by omega
      simp only [Q, piece4, hna, hnb, hnc, ↓reduceIte]
    rw [heq]; by_cases hw : P w <;> simp [hw, I4, card_filter_ge_fin100 c hc]
  rw [hsplit, h1, h2, h3, h4]

private theorem card_filter_mod50_fin100 (P : Fin 50 → Prop) [DecidablePred P] :
    (univ.filter (fun j : Fin 100 => P ⟨j.val % 50, Nat.mod_lt _ (by omega)⟩)).card =
      2 * (univ.filter P).card := by
  let Q : Fin 100 → Prop := fun j => P ⟨j.val % 50, Nat.mod_lt _ (by omega)⟩
  let A := univ.filter (fun j : Fin 100 => j.val < 50 ∧ Q j)
  let B := univ.filter (fun j : Fin 100 => 50 ≤ j.val ∧ Q j)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_filter]; intro j _ h1 h2; omega
  have hunion : A ∪ B = univ.filter Q := by
    ext j
    simp only [A, B, mem_union, mem_filter, mem_univ, true_and]
    constructor
    · rintro (h | h) <;> exact h.2
    · intro hj
      by_cases hlt : j.val < 50
      · exact Or.inl ⟨hlt, hj⟩
      · exact Or.inr ⟨by omega, hj⟩
  have hA : A.card = (univ.filter P).card := by
    refine Finset.card_bij (fun j _ => (⟨j.val % 50, Nat.mod_lt _ (by omega)⟩ : Fin 50))
      (fun j hj => by
        simp only [A, Q, mem_filter, mem_univ, true_and] at hj ⊢; exact hj.2)
      (fun j1 hj1 j2 hj2 heq => by
        simp only [A, mem_filter, mem_univ, true_and] at hj1 hj2
        have hv := congrArg Fin.val heq
        simp only [Nat.mod_eq_of_lt hj1.1, Nat.mod_eq_of_lt hj2.1] at hv
        exact Fin.ext hv)
      (fun u hu => by
        simp only [mem_filter, mem_univ, true_and] at hu
        refine ⟨⟨u.val, by omega⟩, ?_, Fin.ext (by simp [Nat.mod_eq_of_lt u.isLt])⟩
        simp only [A, Q, mem_filter, mem_univ, true_and, u.isLt]
        have hmod : (⟨u.val % 50, Nat.mod_lt _ (by omega)⟩ : Fin 50) = u :=
          Fin.ext (Nat.mod_eq_of_lt u.isLt)
        rwa [hmod])
  have hB : B.card = (univ.filter P).card := by
    refine Finset.card_bij (fun j _ => (⟨j.val % 50, Nat.mod_lt _ (by omega)⟩ : Fin 50))
      (fun j hj => by
        simp only [B, Q, mem_filter, mem_univ, true_and] at hj ⊢; exact hj.2)
      (fun j1 hj1 j2 hj2 heq => by
        simp only [B, mem_filter, mem_univ, true_and] at hj1 hj2
        have hv : j1.val % 50 = j2.val % 50 := congrArg Fin.val heq
        have h1 : j1.val % 50 = j1.val - 50 := by omega
        have h2 : j2.val % 50 = j2.val - 50 := by omega
        rw [h1, h2] at hv
        exact Fin.ext (by omega))
      (fun u hu => by
        simp only [mem_filter, mem_univ, true_and] at hu
        refine ⟨⟨u.val + 50, by omega⟩, ?_,
          Fin.ext (by simp [Nat.add_mod_right, Nat.mod_eq_of_lt u.isLt])⟩
        simp only [B, Q, mem_filter, mem_univ, true_and]
        refine ⟨by omega, ?_⟩
        have hmod : (⟨(u.val + 50) % 50, Nat.mod_lt _ (by omega)⟩ : Fin 50) = u :=
          Fin.ext (by simp [Nat.add_mod_right, Nat.mod_eq_of_lt u.isLt])
        rwa [hmod])
  rw [← hunion, card_union_of_disjoint hdisj, hA, hB, two_mul]

/-- **Counterexample to the literal statement of Lemma 6 (`main.tex:397, 436-445`)**: on
`n = 100`, `f = 23`, `ε = 1/10`, `k = 100` (satisfying all standing
hypotheses `n > 2`, `ε ∈ (0, 1/3)`, `f < n (1/3 - ε)`, `|F| ≤ f`), there exist inputs `x`, a
sampling choice `smp`, and an adversary `adv` such that for **every** pair of committee output
functions `outC1, outC2`:
1. **Zero** correct processors have bad sampling under `IsBadForLiteral` (tolerance `ε / 2`).
2. Yet `36` correct processors output `false` and `36` correct processors output `true` under
   literal Probabilistic `ε`-RPK (`θ₁ = 2/3 - ε/2`), violating `ε`-Agreement (`36 ≥ 10 = n ε`). -/
theorem lemma_good_implies_correct_literal_false :
    let n : ℕ := 100
    let f : ℕ := 23
    let k : ℕ := 100
    let ε : ℝ := 1 / 10
    2 < n ∧ 0 < ε ∧ ε < 1 / 3 ∧ (f : ℝ) < (n : ℝ) * (1 / 3 - ε) ∧
    ∃ (F : Finset (Fin n)) (x : Fin n → Bool) (smp : SamplingChoice n k) (adv : RPKAdversary n),
      F.card ≤ f ∧
      ∀ (outC1 : Fin (n / 2) → Bool) (outC2 : Fin (n - n / 2) → Bool),
        let tr := runRPK (2 / 3 - ε / 2) F x smp adv outC1 outC2
        (∀ p ∉ F, ¬ IsBadForLiteral F x tr smp outC1 outC2 p ε) ∧
        ¬ (∃ (v : Bool) (X : Finset (Fin n)),
            (∀ p ∈ X, p ∉ F) ∧
            (X.card : ℝ) < (n : ℝ) * ε ∧
            (∀ p ∉ F, p ∉ X → tr.out6 p = v)) := by
  classical
  refine ⟨by omega, by norm_num, by norm_num, by norm_num, ?_⟩
  let F : Finset (Fin 100) := univ.filter (fun p : Fin 100 => 77 ≤ p.val)
  let x : Fin 100 → Bool := fun p => decide (39 ≤ p.val)
  let p0 : Fin 100 := ⟨0, by omega⟩
  let p36 : Fin 100 := ⟨36, by omega⟩
  let p40 : Fin 100 := ⟨40, by omega⟩
  let p72 : Fin 100 := ⟨72, by omega⟩
  let p77 : Fin 100 := ⟨77, by omega⟩
  let smp1 : Fin 100 → Fin 100 → Fin 100 := fun p =>
    if p.val < 36 then piece3 42 77 p0 p40 p77
    else if p.val < 72 then piece3 35 77 p0 p40 p77
    else piece3 39 78 p0 p40 p77
  let smp2 : Fin 100 → Fin 100 → Fin 100 := fun p =>
    if p.val < 36 then piece4 40 72 73 p0 p36 p72 p77
    else if p.val < 72 then piece4 32 72 73 p0 p36 p72 p77
    else piece4 36 72 77 p0 p36 p72 p77
  let smp3 : Fin 100 → Fin 100 → Fin 50 := fun _ j => ⟨j.val % 50, Nat.mod_lt _ (by omega)⟩
  let smp4 : Fin 100 → Fin 100 → Fin 100 := fun p =>
    if p.val < 36 then piece3 40 77 p0 p36 p77
    else if p.val < 72 then piece3 37 77 p0 p36 p77
    else piece3 39 78 p0 p36 p77
  let smp : SamplingChoice 100 100 := ⟨smp1, smp2, smp3, smp4, smp2, smp3⟩
  let byzDir : Fin 100 → Fin 100 → Option Bool := fun _ p =>
    if p.val < 36 then some false else if p.val < 72 then some true else none
  let adv : RPKAdversary 100 := ⟨byzDir, byzDir, fun _ _ => none, byzDir, byzDir, fun _ _ => none⟩
  have hp0F : p0 ∉ F := by simp [F, p0]
  have hp36F : p36 ∉ F := by simp [F, p36]
  have hp40F : p40 ∉ F := by simp [F, p40]
  have hp72F : p72 ∉ F := by simp [F, p72]
  have hp77F : p77 ∈ F := by simp [F, p77]
  have hx0 : x p0 = false := by decide
  have hx40 : x p40 = true := by decide
  refine ⟨F, x, smp, adv, ?_, ?_⟩
  · have hFc : F.card = 23 := by simpa [F] using card_filter_ge_fin100 77 (by omega)
    omega
  · intro outC1 outC2
    set tr := runRPK (2 / 3 - (1 / 10 : ℝ) / 2) F x smp adv outC1 outC2
    have hresp1 : ∀ p : Fin 100,
        tr.resp1 p = if p.val < 36 then some false else if p.val < 72 then some true else none := by
      intro p
      change (if (100 : ℝ) * (2 / 3 - (1 / 10 : ℝ) / 2) ≤
            ((univ.filter (fun j : Fin 100 =>
              (if smp1 p j ∈ F then byzDir (smp1 p j) p else some (x (smp1 p j))) =
                some true)).card : ℝ) ∧
          ¬ ((100 : ℝ) * (2 / 3 - (1 / 10 : ℝ) / 2) ≤
            ((univ.filter (fun j : Fin 100 =>
              (if smp1 p j ∈ F then byzDir (smp1 p j) p else some (x (smp1 p j))) =
                some false)).card : ℝ)) then some true
        else if (100 : ℝ) * (2 / 3 - (1 / 10 : ℝ) / 2) ≤
            ((univ.filter (fun j : Fin 100 =>
              (if smp1 p j ∈ F then byzDir (smp1 p j) p else some (x (smp1 p j))) =
                some false)).card : ℝ) ∧
          ¬ ((100 : ℝ) * (2 / 3 - (1 / 10 : ℝ) / 2) ≤
            ((univ.filter (fun j : Fin 100 =>
              (if smp1 p j ∈ F then byzDir (smp1 p j) p else some (x (smp1 p j))) =
                some true)).card : ℝ)) then some false
        else none) = _
      by_cases h36 : p.val < 36
      · simp only [smp1, h36, ↓reduceIte]
        rw [card_filter_piece3 42 77 (by omega) (by omega) p0 p40 p77
            (fun q => (if q ∈ F then byzDir q p else some (x q)) = some true),
          card_filter_piece3 42 77 (by omega) (by omega) p0 p40 p77
            (fun q => (if q ∈ F then byzDir q p else some (x q)) = some false)]
        simp only [hp0F, hp40F, hp77F, hx0, hx40, byzDir, h36, ↓reduceIte, Option.some.injEq,
          Bool.false_eq_true, Bool.true_eq_false]
        norm_num
      · by_cases h72 : p.val < 72
        · simp only [smp1, h36, h72, ↓reduceIte]
          rw [card_filter_piece3 35 77 (by omega) (by omega) p0 p40 p77
              (fun q => (if q ∈ F then byzDir q p else some (x q)) = some true),
            card_filter_piece3 35 77 (by omega) (by omega) p0 p40 p77
              (fun q => (if q ∈ F then byzDir q p else some (x q)) = some false)]
          simp only [hp0F, hp40F, hp77F, hx0, hx40, byzDir, h36, h72, ↓reduceIte,
            Option.some.injEq, Bool.false_eq_true, Bool.true_eq_false]
          norm_num
        · simp only [smp1, h36, h72, ↓reduceIte]
          rw [card_filter_piece3 39 78 (by omega) (by omega) p0 p40 p77
              (fun q => (if q ∈ F then byzDir q p else some (x q)) = some true),
            card_filter_piece3 39 78 (by omega) (by omega) p0 p40 p77
              (fun q => (if q ∈ F then byzDir q p else some (x q)) = some false)]
          simp only [hp0F, hp40F, hp77F, hx0, hx40, byzDir, h36, h72, ↓reduceIte,
            Option.some.injEq, Bool.false_eq_true, Bool.true_eq_false, reduceCtorEq]
          norm_num
    have hstep2_aux : ∀ (v_in : Fin 100 → Bool) (resp : Fin 100 → Option Bool),
        (∀ q : Fin 100, resp q =
          if q.val < 36 then some false else if q.val < 72 then some true else none) →
        (∀ p : Fin 100, p.val < 36 → rpkStep2 F v_in resp smp2 byzDir p = (false, 2)) ∧
        (∀ p : Fin 100, 36 ≤ p.val → p.val < 72 →
          rpkStep2 F v_in resp smp2 byzDir p = (true, 2)) := by
      intro v_in resp hresp
      have hr0 : resp p0 = some false := by simp [hresp, p0]
      have hr36 : resp p36 = some true := by simp [hresp, p36]
      have hr72 : resp p72 = none := by simp [hresp, p72]
      constructor
      · intro p h36
        change (if (100 : ℝ) * (2 / 3) ≤ ((univ.filter (fun j : Fin 100 =>
              (if smp2 p j ∈ F then byzDir (smp2 p j) p else resp (smp2 p j)) =
                some true)).card : ℝ) then (true, 2)
          else if (100 : ℝ) * (2 / 3) ≤ ((univ.filter (fun j : Fin 100 =>
              (if smp2 p j ∈ F then byzDir (smp2 p j) p else resp (smp2 p j)) =
                some false)).card : ℝ) then (false, 2)
          else _) = (false, 2)
        simp only [smp2, h36, ↓reduceIte]
        rw [card_filter_piece4 40 72 73 (by omega) (by omega) (by omega) p0 p36 p72 p77
            (fun q => (if q ∈ F then byzDir q p else resp q) = some true),
          card_filter_piece4 40 72 73 (by omega) (by omega) (by omega) p0 p36 p72 p77
            (fun q => (if q ∈ F then byzDir q p else resp q) = some false)]
        simp only [hp0F, hp36F, hp72F, hp77F, hr0, hr36, hr72, byzDir, h36, ↓reduceIte,
          Option.some.injEq, Bool.false_eq_true, Bool.true_eq_false, reduceCtorEq]
        norm_num
      · intro p h36ge h72
        have h36 : ¬ p.val < 36 := by omega
        change (if (100 : ℝ) * (2 / 3) ≤ ((univ.filter (fun j : Fin 100 =>
              (if smp2 p j ∈ F then byzDir (smp2 p j) p else resp (smp2 p j)) =
                some true)).card : ℝ) then (true, 2)
          else _) = (true, 2)
        simp only [smp2, h36, h72, ↓reduceIte]
        rw [card_filter_piece4 32 72 73 (by omega) (by omega) (by omega) p0 p36 p72 p77
            (fun q => (if q ∈ F then byzDir q p else resp q) = some true)]
        simp only [hp0F, hp36F, hp72F, hp77F, hr0, hr36, hr72, byzDir, h36, h72, ↓reduceIte,
          Option.some.injEq, Bool.false_eq_true, reduceCtorEq]
        norm_num
    have hvg2 := hstep2_aux x tr.resp1 hresp1
    have hval3_0 : ∀ p : Fin 100, p.val < 36 → tr.val3 p = false := fun p hp => by
      have hvgp : tr.vg2 p = (false, 2) := hvg2.1 p hp
      change rpkStep3 F (embedC1 100) tr.vg2 outC1 smp3 adv.byz3 p = false
      rw [rpkStep3_of_grade_eq_two (hg := by rw [hvgp]), hvgp]
    have hval3_1 : ∀ p : Fin 100, 36 ≤ p.val → p.val < 72 → tr.val3 p = true := fun p h1 h2 => by
      have hvgp : tr.vg2 p = (true, 2) := hvg2.2 p h1 h2
      change rpkStep3 F (embedC1 100) tr.vg2 outC1 smp3 adv.byz3 p = true
      rw [rpkStep3_of_grade_eq_two (hg := by rw [hvgp]), hvgp]
    have hv0 : tr.val3 p0 = false := hval3_0 p0 (by decide)
    have hv36 : tr.val3 p36 = true := hval3_1 p36 (by decide) (by decide)
    have hresp4 : ∀ p : Fin 100,
        tr.resp4 p = if p.val < 36 then some false else if p.val < 72 then some true else none := by
      intro p
      change (if (100 : ℝ) * (2 / 3 - (1 / 10 : ℝ) / 2) ≤
            ((univ.filter (fun j : Fin 100 =>
              (if smp4 p j ∈ F then byzDir (smp4 p j) p else some (tr.val3 (smp4 p j))) =
                some true)).card : ℝ) ∧
          ¬ ((100 : ℝ) * (2 / 3 - (1 / 10 : ℝ) / 2) ≤
            ((univ.filter (fun j : Fin 100 =>
              (if smp4 p j ∈ F then byzDir (smp4 p j) p else some (tr.val3 (smp4 p j))) =
                some false)).card : ℝ)) then some true
        else if (100 : ℝ) * (2 / 3 - (1 / 10 : ℝ) / 2) ≤
            ((univ.filter (fun j : Fin 100 =>
              (if smp4 p j ∈ F then byzDir (smp4 p j) p else some (tr.val3 (smp4 p j))) =
                some false)).card : ℝ) ∧
          ¬ ((100 : ℝ) * (2 / 3 - (1 / 10 : ℝ) / 2) ≤
            ((univ.filter (fun j : Fin 100 =>
              (if smp4 p j ∈ F then byzDir (smp4 p j) p else some (tr.val3 (smp4 p j))) =
                some true)).card : ℝ)) then some false
        else none) = _
      by_cases h36 : p.val < 36
      · simp only [smp4, h36, ↓reduceIte]
        rw [card_filter_piece3 40 77 (by omega) (by omega) p0 p36 p77
            (fun q => (if q ∈ F then byzDir q p else some (tr.val3 q)) = some true),
          card_filter_piece3 40 77 (by omega) (by omega) p0 p36 p77
            (fun q => (if q ∈ F then byzDir q p else some (tr.val3 q)) = some false)]
        simp only [hp0F, hp36F, hp77F, hv0, hv36, byzDir, h36, ↓reduceIte, Option.some.injEq,
          Bool.false_eq_true, Bool.true_eq_false]
        norm_num
      · by_cases h72 : p.val < 72
        · simp only [smp4, h36, h72, ↓reduceIte]
          rw [card_filter_piece3 37 77 (by omega) (by omega) p0 p36 p77
              (fun q => (if q ∈ F then byzDir q p else some (tr.val3 q)) = some true),
            card_filter_piece3 37 77 (by omega) (by omega) p0 p36 p77
              (fun q => (if q ∈ F then byzDir q p else some (tr.val3 q)) = some false)]
          simp only [hp0F, hp36F, hp77F, hv0, hv36, byzDir, h36, h72, ↓reduceIte,
            Option.some.injEq, Bool.false_eq_true, Bool.true_eq_false]
          norm_num
        · simp only [smp4, h36, h72, ↓reduceIte]
          rw [card_filter_piece3 39 78 (by omega) (by omega) p0 p36 p77
              (fun q => (if q ∈ F then byzDir q p else some (tr.val3 q)) = some true),
            card_filter_piece3 39 78 (by omega) (by omega) p0 p36 p77
              (fun q => (if q ∈ F then byzDir q p else some (tr.val3 q)) = some false)]
          simp only [hp0F, hp36F, hp77F, hv0, hv36, byzDir, h36, h72, ↓reduceIte,
            Option.some.injEq, Bool.false_eq_true, Bool.true_eq_false, reduceCtorEq]
          norm_num
    have hvg5 := hstep2_aux tr.val3 tr.resp4 hresp4
    have hout6_0 : ∀ p : Fin 100, p.val < 36 → tr.out6 p = false := fun p hp => by
      have hvgp : tr.vg5 p = (false, 2) := hvg5.1 p hp
      change rpkStep3 F (embedC2 100) tr.vg5 outC2 smp3 adv.byz6 p = false
      rw [rpkStep3_of_grade_eq_two (hg := by rw [hvgp]), hvgp]
    have hout6_1 : ∀ p : Fin 100, 36 ≤ p.val → p.val < 72 → tr.out6 p = true := fun p h1 h2 => by
      have hvgp : tr.vg5 p = (true, 2) := hvg5.2 p h1 h2
      change rpkStep3 F (embedC2 100) tr.vg5 outC2 smp3 adv.byz6 p = true
      rw [rpkStep3_of_grade_eq_two (hg := by rw [hvgp]), hvgp]
    constructor
    · intro p _ hbad
      have hnot_step36 : ∀ (FC : Finset (Fin 50)) (outC : Fin 50 → Bool),
          ¬ IsBadStepForLiteral FC (fun u => some (outC u)) smp3 p (1 / 10) := by
        intro FC outC ⟨b, hb⟩
        have heq : smpFracVal FC (fun u => some (outC u)) smp3 p b =
            popFracVal FC (fun u => some (outC u)) b := by
          rw [smpFracVal_eq_div, popFracVal_eq_div]
          have hc := card_filter_mod50_fin100 (fun u : Fin 50 => u ∉ FC ∧ some (outC u) = some b)
          have hcr : ((univ.filter (fun j : Fin 100 =>
              smp3 p j ∉ FC ∧ some (outC (smp3 p j)) = some b)).card : ℝ) =
              2 * ((univ.filter (fun u : Fin 50 =>
                u ∉ FC ∧ some (outC u) = some b)).card : ℝ) := by
            exact_mod_cast hc
          rw [hcr]; ring
        rw [heq, sub_self, abs_zero] at hb
        norm_num at hb
      have hnot_step25 : ∀ resp : Fin 100 → Option Bool,
          (∀ q : Fin 100, resp q =
            if q.val < 36 then some false else if q.val < 72 then some true else none) →
          ¬ IsBadStepForLiteral F resp smp2 p (1 / 10) := by
        intro resp hresp ⟨b, hb⟩
        have hr0 : resp p0 = some false := by simp [hresp, p0]
        have hr36 : resp p36 = some true := by simp [hresp, p36]
        have hr72 : resp p72 = none := by simp [hresp, p72]
        have hpop : popFracVal F resp b = 36 / 100 := by
          rw [popFracVal_eq_div]
          cases b
          · have hset : univ.filter (fun u : Fin 100 => u ∉ F ∧ resp u = some false) =
                univ.filter (fun u : Fin 100 => u.val < 36) := by
              ext u; simp only [mem_filter, mem_univ, true_and, F, hresp]
              split_ifs <;>
                simp only [Option.some.injEq, Bool.true_eq_false, and_true, and_false, false_iff,
                  not_lt] <;>
                omega
            rw [hset, card_filter_lt_fin100 36 (by omega)]; norm_num
          · have hset : univ.filter (fun u : Fin 100 => u ∉ F ∧ resp u = some true) =
                univ.filter (fun u : Fin 100 => 36 ≤ u.val ∧ u.val < 72) := by
              ext u; simp only [mem_filter, mem_univ, true_and, F, hresp]
              split_ifs <;>
                simp only [Option.some.injEq, Bool.false_eq_true, and_true, and_false, false_iff,
                  not_and, not_lt] <;>
                omega
            rw [hset, card_filter_Ico_fin100 36 72 (by omega) (by omega)]; norm_num
        rw [hpop, smpFracVal_eq_div] at hb
        by_cases h36 : p.val < 36
        · simp only [smp2, h36, ↓reduceIte] at hb
          rw [card_filter_piece4 40 72 73 (by omega) (by omega) (by omega) p0 p36 p72 p77
            (fun q => q ∉ F ∧ resp q = some b)] at hb
          cases b <;>
            simp only [hp0F, hp36F, hp72F, hp77F, hr0, hr36, hr72, not_true_eq_false, false_and,
              not_false_eq_true, true_and, Option.some.injEq, Bool.false_eq_true,
              Bool.true_eq_false, reduceCtorEq, ↓reduceIte] at hb <;>
            norm_num at hb
        · by_cases h72 : p.val < 72
          · simp only [smp2, h36, h72, ↓reduceIte] at hb
            rw [card_filter_piece4 32 72 73 (by omega) (by omega) (by omega) p0 p36 p72 p77
              (fun q => q ∉ F ∧ resp q = some b)] at hb
            cases b <;>
              simp only [hp0F, hp36F, hp72F, hp77F, hr0, hr36, hr72, not_true_eq_false, false_and,
                not_false_eq_true, true_and, Option.some.injEq, Bool.false_eq_true,
                Bool.true_eq_false, reduceCtorEq, ↓reduceIte] at hb <;>
              norm_num at hb
          · simp only [smp2, h36, h72, ↓reduceIte] at hb
            rw [card_filter_piece4 36 72 77 (by omega) (by omega) (by omega) p0 p36 p72 p77
              (fun q => q ∉ F ∧ resp q = some b)] at hb
            cases b <;>
              simp only [hp0F, hp36F, hp72F, hp77F, hr0, hr36, hr72, not_true_eq_false, false_and,
                not_false_eq_true, true_and, Option.some.injEq, Bool.false_eq_true,
                Bool.true_eq_false, reduceCtorEq, ↓reduceIte] at hb <;>
              norm_num at hb
      rcases hbad with h1 | h2 | h3 | h4 | h5 | h6
      · rcases h1 with ⟨b, hb⟩
        have hpop : popFracVal F (fun q => some (x q)) b = if b then 38 / 100 else 39 / 100 := by
          rw [popFracVal_eq_div]
          cases b
          · have hset : univ.filter (fun u : Fin 100 => u ∉ F ∧ some (x u) = some false) =
                univ.filter (fun u : Fin 100 => u.val < 39) := by
              ext u
              simp only [mem_filter, mem_univ, true_and, Option.some.injEq, F, x,
                decide_eq_false_iff_not]
              omega
            rw [hset, card_filter_lt_fin100 39 (by omega)]; norm_num
          · have hset : univ.filter (fun u : Fin 100 => u ∉ F ∧ some (x u) = some true) =
                univ.filter (fun u : Fin 100 => 39 ≤ u.val ∧ u.val < 77) := by
              ext u
              simp only [mem_filter, mem_univ, true_and, Option.some.injEq, F, x, decide_eq_true_eq]
              omega
            rw [hset, card_filter_Ico_fin100 39 77 (by omega) (by omega)]; norm_num
        rw [hpop, smpFracVal_eq_div] at hb
        by_cases h36 : p.val < 36
        · simp only [smp, smp1, h36, ↓reduceIte] at hb
          rw [card_filter_piece3 42 77 (by omega) (by omega) p0 p40 p77
            (fun q => q ∉ F ∧ some (x q) = some b)] at hb
          cases b <;>
            simp only [hp0F, hp40F, hp77F, hx0, hx40, not_true_eq_false, false_and,
              not_false_eq_true, true_and, Option.some.injEq, Bool.false_eq_true,
              Bool.true_eq_false, ↓reduceIte] at hb <;>
            norm_num at hb
        · by_cases h72 : p.val < 72
          · simp only [smp, smp1, h36, h72, ↓reduceIte] at hb
            rw [card_filter_piece3 35 77 (by omega) (by omega) p0 p40 p77
              (fun q => q ∉ F ∧ some (x q) = some b)] at hb
            cases b <;>
              simp only [hp0F, hp40F, hp77F, hx0, hx40, not_true_eq_false, false_and,
                not_false_eq_true, true_and, Option.some.injEq, Bool.false_eq_true,
                Bool.true_eq_false, ↓reduceIte] at hb <;>
              norm_num at hb
          · simp only [smp, smp1, h36, h72, ↓reduceIte] at hb
            rw [card_filter_piece3 39 78 (by omega) (by omega) p0 p40 p77
              (fun q => q ∉ F ∧ some (x q) = some b)] at hb
            cases b <;>
              simp only [hp0F, hp40F, hp77F, hx0, hx40, not_true_eq_false, false_and,
                not_false_eq_true, true_and, Option.some.injEq, Bool.false_eq_true,
                Bool.true_eq_false, ↓reduceIte] at hb <;>
              norm_num at hb
      · exact hnot_step25 tr.resp1 hresp1 h2
      · exact hnot_step36 (faultyC1 F) outC1 h3
      · rcases h4 with ⟨b, hb⟩
        have hpop_range : (36 : ℝ) / 100 ≤ popFracVal F (fun q => some (tr.val3 q)) b ∧
            popFracVal F (fun q => some (tr.val3 q)) b ≤ 41 / 100 := by
          rw [popFracVal_eq_div]
          cases b
          · have hsub1 : univ.filter (fun u : Fin 100 => u.val < 36) ⊆
                univ.filter (fun u : Fin 100 => u ∉ F ∧ some (tr.val3 u) = some false) := by
              intro u hu; simp only [mem_filter, mem_univ, true_and, Option.some.injEq, F] at hu ⊢
              exact ⟨by omega, hval3_0 u hu⟩
            have hsub2 : univ.filter (fun u : Fin 100 => u ∉ F ∧ some (tr.val3 u) = some false) ⊆
                univ.filter (fun u : Fin 100 => u.val < 36) ∪
                univ.filter (fun u : Fin 100 => 72 ≤ u.val ∧ u.val < 77) := by
              intro u hu
              simp only [mem_filter, mem_univ, true_and, Option.some.injEq, mem_union, F] at hu ⊢
              by_cases h36 : u.val < 36
              · exact Or.inl h36
              · by_cases h72 : u.val < 72
                · exfalso; have := hval3_1 u (by omega) h72; rw [this] at hu; simp at hu
                · exact Or.inr ⟨by omega, by omega⟩
            have hlo : 36 ≤ (univ.filter (fun u : Fin 100 =>
                u ∉ F ∧ some (tr.val3 u) = some false)).card := by
              have := card_le_card hsub1
              rw [card_filter_lt_fin100 36 (by omega)] at this; exact this
            have hhi : (univ.filter (fun u : Fin 100 =>
                u ∉ F ∧ some (tr.val3 u) = some false)).card ≤ 41 := by
              have h1 := (card_le_card hsub2).trans (card_union_le _ _)
              rw [card_filter_lt_fin100 36 (by omega),
                card_filter_Ico_fin100 72 77 (by omega) (by omega)] at h1
              exact h1
            have hloR : (36 : ℝ) ≤ ((univ.filter (fun u : Fin 100 =>
                u ∉ F ∧ some (tr.val3 u) = some false)).card : ℝ) := by exact_mod_cast hlo
            have hhiR : ((univ.filter (fun u : Fin 100 =>
                u ∉ F ∧ some (tr.val3 u) = some false)).card : ℝ) ≤ 41 := by exact_mod_cast hhi
            constructor <;> linarith
          · have hsub1 : univ.filter (fun u : Fin 100 => 36 ≤ u.val ∧ u.val < 72) ⊆
                univ.filter (fun u : Fin 100 => u ∉ F ∧ some (tr.val3 u) = some true) := by
              intro u hu; simp only [mem_filter, mem_univ, true_and, Option.some.injEq, F] at hu ⊢
              exact ⟨by omega, hval3_1 u hu.1 hu.2⟩
            have hsub2 : univ.filter (fun u : Fin 100 => u ∉ F ∧ some (tr.val3 u) = some true) ⊆
                univ.filter (fun u : Fin 100 => 36 ≤ u.val ∧ u.val < 72) ∪
                univ.filter (fun u : Fin 100 => 72 ≤ u.val ∧ u.val < 77) := by
              intro u hu
              simp only [mem_filter, mem_univ, true_and, Option.some.injEq, mem_union, F] at hu ⊢
              by_cases h36 : u.val < 36
              · exfalso; have := hval3_0 u h36; rw [this] at hu; simp at hu
              · by_cases h72 : u.val < 72
                · exact Or.inl ⟨by omega, h72⟩
                · exact Or.inr ⟨by omega, by omega⟩
            have hlo : 36 ≤ (univ.filter (fun u : Fin 100 =>
                u ∉ F ∧ some (tr.val3 u) = some true)).card := by
              have := card_le_card hsub1
              rw [card_filter_Ico_fin100 36 72 (by omega) (by omega)] at this; exact this
            have hhi : (univ.filter (fun u : Fin 100 =>
                u ∉ F ∧ some (tr.val3 u) = some true)).card ≤ 41 := by
              have h1 := (card_le_card hsub2).trans (card_union_le _ _)
              rw [card_filter_Ico_fin100 36 72 (by omega) (by omega),
                card_filter_Ico_fin100 72 77 (by omega) (by omega)] at h1
              exact h1
            have hloR : (36 : ℝ) ≤ ((univ.filter (fun u : Fin 100 =>
                u ∉ F ∧ some (tr.val3 u) = some true)).card : ℝ) := by exact_mod_cast hlo
            have hhiR : ((univ.filter (fun u : Fin 100 =>
                u ∉ F ∧ some (tr.val3 u) = some true)).card : ℝ) ≤ 41 := by exact_mod_cast hhi
            constructor <;> linarith
        have hsmp_range : (37 : ℝ) / 100 ≤ smpFracVal F (fun q => some (tr.val3 q)) smp4 p b ∧
            smpFracVal F (fun q => some (tr.val3 q)) smp4 p b ≤ 40 / 100 := by
          rw [smpFracVal_eq_div]
          by_cases h36 : p.val < 36
          · simp only [smp4, h36, ↓reduceIte]
            rw [card_filter_piece3 40 77 (by omega) (by omega) p0 p36 p77
              (fun q => q ∉ F ∧ some (tr.val3 q) = some b)]
            cases b <;>
              simp only [hp0F, hp36F, hp77F, hv0, hv36, not_true_eq_false, false_and,
                not_false_eq_true, true_and, Option.some.injEq, Bool.false_eq_true,
                Bool.true_eq_false, ↓reduceIte] <;>
              norm_num
          · by_cases h72 : p.val < 72
            · simp only [smp4, h36, h72, ↓reduceIte]
              rw [card_filter_piece3 37 77 (by omega) (by omega) p0 p36 p77
                (fun q => q ∉ F ∧ some (tr.val3 q) = some b)]
              cases b <;>
                simp only [hp0F, hp36F, hp77F, hv0, hv36, not_true_eq_false, false_and,
                  not_false_eq_true, true_and, Option.some.injEq, Bool.false_eq_true,
                  Bool.true_eq_false, ↓reduceIte] <;>
                norm_num
            · simp only [smp4, h36, h72, ↓reduceIte]
              rw [card_filter_piece3 39 78 (by omega) (by omega) p0 p36 p77
                (fun q => q ∉ F ∧ some (tr.val3 q) = some b)]
              cases b <;>
                simp only [hp0F, hp36F, hp77F, hv0, hv36, not_true_eq_false, false_and,
                  not_false_eq_true, true_and, Option.some.injEq, Bool.false_eq_true,
                  Bool.true_eq_false, ↓reduceIte] <;>
                norm_num
        rcases le_abs.mp hb with h' | h' <;>
          linarith [hpop_range.1, hpop_range.2, hsmp_range.1, hsmp_range.2]
      · exact hnot_step25 tr.resp4 hresp4 h5
      · exact hnot_step36 (faultyC2 F) outC2 h6
    · rintro ⟨v, X, _, hXcard, hXout⟩
      cases v
      · have hsub : univ.filter (fun p : Fin 100 => 36 ≤ p.val ∧ p.val < 72) ⊆ X := by
          intro p hp
          simp only [mem_filter, mem_univ, true_and] at hp
          by_contra hpX
          have hpF : p ∉ F := by simp [F]; omega
          have := hXout p hpF hpX
          rw [hout6_1 p hp.1 hp.2] at this
          simp at this
        have hle : 36 ≤ X.card := by
          have := card_le_card hsub
          rw [card_filter_Ico_fin100 36 72 (by omega) (by omega)] at this
          exact this
        have hleR : (36 : ℝ) ≤ (X.card : ℝ) := by exact_mod_cast hle
        norm_num at hXcard
        linarith
      · have hsub : univ.filter (fun p : Fin 100 => p.val < 36) ⊆ X := by
          intro p hp
          simp only [mem_filter, mem_univ, true_and] at hp
          by_contra hpX
          have hpF : p ∉ F := by simp [F]; omega
          have := hXout p hpF hpX
          rw [hout6_0 p hp] at this
          simp at this
        have hle : 36 ≤ X.card := by
          have := card_le_card hsub
          rw [card_filter_lt_fin100 36 (by omega)] at this
          exact this
        have hleR : (36 : ℝ) ≤ (X.card : ℝ) := by exact_mod_cast hle
        norm_num at hXcard
        linarith

end Papers.arxiv_2602_05356
