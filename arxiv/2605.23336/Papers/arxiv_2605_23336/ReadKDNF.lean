module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samruddhi Pednekar, Supartha Podder, "On
   the Approximate Non-Deterministic Degree of Total Boolean Functions", arXiv:2605.23336,
   https://arxiv.org/abs/2605.23336. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.DNF
public import Papers.arxiv_2605_23336.Defs
public import Papers.arxiv_2605_23336.MarkovNor
import CslibFrontier.Computability.DecisionTree.Certificate
import CslibFrontier.Computability.QueryComplexity.Relations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Read-`k` DNF formulas (Section 3.6)

This module formalizes read-`k` and minimal DNF formulas on top of `Cslib.Logic.PL.DNF` and proves
every lemma and theorem of Section 3.6 unconditionally under standard Lean axioms:

- **Lemma `minimal_sensitive_lower_bound`**: for any `f`, `x` with `f x = false`, and minimal
  sensitive block `B` at `x`, `#B ≤ 8 * N(f)²`.
- **Lemma `lem:ndeg-alpha`**: for a minimal read-`k` DNF of size `α` and maximum width `β`
  computing a non-constant `f`, `α ≤ 8 * k * β * N(¬f)²`.
- **Lemma `lem:read-k`**: for a minimal read-`k` DNF computing `f`,
  `s₀(f) ≤ 8 * (2k + 1) * N(¬f)²` and `s₁(f) ≤ 8 * (k + 1) * N(f)²`.
- **Lemma `lem:sens-width-lb`** (Bafna–Satya–Srinivasan 2016): for a minimal read-`k` DNF of
  maximum width `β` computing `f`, `β ≤ s₁(f) + (1 + k) * s₀(f)`.
- **Lemma (Section 3.6)** & **Theorem `thm:readk-dnf-main`**:
  `β ≤ 8 * (k + 1) * (N(f)² + (2k + 1) * N(¬f)²)`, and for non-constant `f`,
  `adeg(f) ≤ D(f) ≤ 2048 * k * (k + 1)² * (2k + 1)² * (N(f) * N(¬f))⁶` (plus general `0 < ε < 1`).
-/

public section

namespace Papers.arxiv_2605_23336

open Cslib Cslib.BitString Cslib.QueryComplexity Cslib.DecisionTree Cslib.Logic.PL Finset

/-! ### Minimal sensitive block lower bound (Lemma `minimal_sensitive_lower_bound`) -/

/-- **Lemma `minimal_sensitive_lower_bound`**: if `f(x) = false` and `B` is a minimal sensitive
block of `f` at `x`, then `#B ≤ 8 * N(f)²` and `√(#B / 8) ≤ N(f)`. -/
theorem card_le_eight_mul_approxNdegThird_sq_of_isMinimalSensitiveBlock {n : ℕ}
    {f : BooleanFunction n} {x : BitString n} {B : Block n}
    (hfx : f x = false) (hB : IsMinimalSensitiveBlock f x B) :
    #B ≤ 8 * approxNdegThird f ^ 2 ∧ √((#B : ℝ) / 8) ≤ (approxNdegThird f : ℝ) := by
  let eB : Fin #B ≃ B := (Fintype.equivOfCardEq (by simp)).symm
  let σ : Fin n → LiteralSubst #B := fun i =>
    if hi : i ∈ B then LiteralSubst.lit (eB.symm ⟨i, hi⟩) (x i)
    else LiteralSubst.const (x i)
  have hcomp : (fun y : BitString #B => f (applySubst σ y)) = andFunc #B := by
    funext y
    let C : Block n := B.filter fun i =>
      if hi : i ∈ B then y (eB.symm ⟨i, hi⟩) = true else False
    have hCsub : C ⊆ B := filter_subset _ _
    have happ : applySubst σ y = flipBlock C x := by
      funext i
      by_cases hi : i ∈ B
      · simp only [applySubst_apply, σ, hi, ↓reduceDIte]
        by_cases hy : y (eB.symm ⟨i, hi⟩) = true
        · have hiC : i ∈ C := mem_filter.2 ⟨hi, by simp [hi, hy]⟩
          rw [flipBlock_apply_of_mem hiC, hy]
          cases x i <;> rfl
        · have hyf : y (eB.symm ⟨i, hi⟩) = false := Bool.eq_false_iff.2 hy
          have hiC : i ∉ C := by simp [C, hi, hyf]
          rw [flipBlock_apply_of_notMem hiC, hyf]
          cases x i <;> rfl
      · have hiC : i ∉ C := fun h => hi (hCsub h)
        simp [applySubst_apply, σ, hi, flipBlock_apply_of_notMem hiC]
    rw [happ]
    by_cases htop : ∀ j : Fin #B, y j = true
    · have hCB : C = B := by
        ext i
        simp only [C, mem_filter]
        exact ⟨fun h => h.1, fun hi => ⟨hi, by simp [hi, htop]⟩⟩
      rw [hCB, (andFunc_eq_true_iff y).2 htop]
      have hne : f (flipBlock B x) ≠ false := hfx ▸ hB.1
      exact Bool.eq_true_of_not_eq_false hne
    · have hCssub : C ⊂ B := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨hCsub, fun heq => htop fun j => ?_⟩
        have hmem : (eB j).1 ∈ C := heq.symm ▸ (eB j).2
        have hspec := (mem_filter.1 hmem).2
        have hsymm : eB.symm ⟨(eB j).1, (eB j).2⟩ = j := by
          change eB.symm (eB j) = j; exact eB.symm_apply_apply j
        simpa [(eB j).2, hsymm] using hspec
      have hnsens : ¬ IsSensitiveBlock f x C := hB.2 C hCssub
      have hfc : f (flipBlock C x) = false := by
        have hne : ¬ (f (flipBlock C x) ≠ f x) := hnsens
        rw [hfx] at hne
        exact not_not.1 hne
      have handf : andFunc #B y = false := by
        cases h : andFunc #B y with
        | false => rfl
        | true => exact absurd ((andFunc_eq_true_iff y).1 h) htop
      rw [hfc, handf]
  have hle : approxNdegThird (andFunc #B) ≤ approxNdegThird f := by
    rw [← hcomp]
    exact approxNdeg_comp_subst_le (by norm_num) f σ
  have hnat : #B ≤ 8 * approxNdegThird f ^ 2 :=
    (and_approxNdegThird_lower #B).1.trans (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hle 2))
  refine ⟨hnat, ?_⟩
  rw [Real.sqrt_le_left (Nat.cast_nonneg _)]
  have hR : (#B : ℝ) ≤ 8 * (approxNdegThird f : ℝ) ^ 2 := by exact_mod_cast hnat
  linarith

/-! ### Graph independent-set bounds (greedy & Turán / Caro–Wei) -/

/-- **Greedy max-degree independent set**: if every vertex in `V` has at most `Δ` neighbors in `V`
under a symmetric irreflexive relation `adj`, then `V` contains an independent set `I` with
`#V ≤ (Δ + 1) * #I`. -/
private theorem exists_indepSet_of_maxDeg {α : Type*}
    (adj : α → α → Prop) [DecidableRel adj]
    (h_irrefl : ∀ a, ¬ adj a a) (h_symm : ∀ a b, adj a b → adj b a)
    (Δ : ℕ) (V : Finset α) (hdeg : ∀ v ∈ V, #(V.filter (adj v)) ≤ Δ) :
    ∃ I ⊆ V, (∀ u ∈ I, ∀ w ∈ I, ¬ adj u w) ∧ #V ≤ (Δ + 1) * #I := by
  classical
  have hstrong : ∀ m : ℕ, ∀ W : Finset α, #W ≤ m → (∀ v ∈ W, #(W.filter (adj v)) ≤ Δ) →
      ∃ I ⊆ W, (∀ u ∈ I, ∀ w ∈ I, ¬ adj u w) ∧ #W ≤ (Δ + 1) * #I := by
    intro m
    induction m with
    | zero =>
      intro W hW _
      have h0 : W = ∅ := card_eq_zero.1 (Nat.le_zero.1 hW)
      subst h0
      exact ⟨∅, Subset.rfl, by simp, by simp⟩
    | succ m ih =>
      intro W hW hdegW
      rcases W.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
      · exact ⟨∅, Subset.rfl, by simp, by simp⟩
      let N : Finset α := W.filter (adj v)
      let W' : Finset α := W \ insert v N
      have hv_not_N : v ∉ N := fun h => h_irrefl v (mem_filter.1 h).2
      have hSsub : insert v N ⊆ W := insert_subset_iff.2 ⟨hv, filter_subset _ _⟩
      have hcard_split : #W' + (#N + 1) = #W := by
        have := card_sdiff_add_card_eq_card hSsub
        rw [card_insert_of_notMem hv_not_N] at this
        exact this
      have hdeg_W' : ∀ u ∈ W', #(W'.filter (adj u)) ≤ Δ := fun u hu =>
        (card_le_card (filter_subset_filter _ sdiff_subset)).trans (hdegW u (mem_sdiff.1 hu).1)
      obtain ⟨I', hI'sub, hI'ind, hI'card⟩ := ih W' (by omega) hdeg_W'
      have hv_not_I' : v ∉ I' := fun h => (mem_sdiff.1 (hI'sub h)).2 (mem_insert_self v N)
      refine ⟨insert v I', insert_subset_iff.2 ⟨hv, hI'sub.trans sdiff_subset⟩, ?_, ?_⟩
      · intro u hu w hw
        rcases mem_insert.1 hu with rfl | hu' <;> rcases mem_insert.1 hw with rfl | hw'
        · exact h_irrefl _
        · intro hadj
          have hwW : w ∈ W := (mem_sdiff.1 (hI'sub hw')).1
          exact (mem_sdiff.1 (hI'sub hw')).2 (mem_insert_of_mem (mem_filter.2 ⟨hwW, hadj⟩))
        · intro hadj
          have huW : u ∈ W := (mem_sdiff.1 (hI'sub hu')).1
          exact (mem_sdiff.1 (hI'sub hu')).2
            (mem_insert_of_mem (mem_filter.2 ⟨huW, h_symm u w hadj⟩))
        · exact hI'ind u hu' w hw'
      · rw [card_insert_of_notMem hv_not_I', mul_add, mul_one]
        have hNle : #N ≤ Δ := hdegW v hv
        omega
  exact hstrong #V V le_rfl hdeg

/-- **Turán / Caro–Wei theorem**: every finite graph `(V, adj)` contains an independent set `I ⊆ V`
satisfying `#V² ≤ (#V + ∑ v ∈ V, deg_V(v)) * #I`. -/
private theorem exists_indepSet_turan {α : Type*}
    (adj : α → α → Prop) [DecidableRel adj]
    (h_irrefl : ∀ a, ¬ adj a a) (h_symm : ∀ a b, adj a b → adj b a)
    (V : Finset α) :
    ∃ I ⊆ V, (∀ u ∈ I, ∀ w ∈ I, ¬ adj u w) ∧
      #V * #V ≤ (#V + ∑ v ∈ V, #(V.filter (adj v))) * #I := by
  classical
  have hstrong : ∀ m : ℕ, ∀ W : Finset α, #W ≤ m →
      ∃ I ⊆ W, (∀ u ∈ I, ∀ w ∈ I, ¬ adj u w) ∧
        #W * #W ≤ (#W + ∑ v ∈ W, #(W.filter (adj v))) * #I := by
    intro m
    induction m with
    | zero =>
      intro W hW
      have h0 : W = ∅ := card_eq_zero.1 (Nat.le_zero.1 hW)
      subst h0
      exact ⟨∅, Subset.rfl, by simp, by simp⟩
    | succ m ih =>
      intro W hW
      rcases W.eq_empty_or_nonempty with rfl | hWne
      · exact ⟨∅, Subset.rfl, by simp, by simp⟩
      obtain ⟨v, hv, hmin⟩ := exists_min_image W (fun u => #(W.filter (adj u))) hWne
      let N : Finset α := W.filter (adj v)
      let S : Finset α := insert v N
      let W' : Finset α := W \ S
      have hv_not_N : v ∉ N := fun h => h_irrefl v (mem_filter.1 h).2
      have hSsub : S ⊆ W := insert_subset_iff.2 ⟨hv, filter_subset _ _⟩
      set d := #N
      have hScard : #S = d + 1 := card_insert_of_notMem hv_not_N
      have hWcard : #W = #W' + (d + 1) := by
        have := card_sdiff_add_card_eq_card hSsub
        rw [hScard] at this
        exact this.symm
      have hD_split :
          (∑ u ∈ W', #(W'.filter (adj u))) + (d + 1) * d ≤ ∑ u ∈ W, #(W.filter (adj u)) := by
        have hdisj : Disjoint W' S := sdiff_disjoint
        have hunion : W' ∪ S = W := sdiff_union_of_subset hSsub
        rw [← hunion, sum_union hdisj]
        refine Nat.add_le_add ?_ ?_
        · exact sum_le_sum fun u _ => card_le_card (filter_subset_filter _ subset_union_left)
        · rw [hunion]
          calc (d + 1) * d = ∑ _u ∈ S, d := by simp [hScard]
            _ ≤ ∑ u ∈ S, #(W.filter (adj u)) :=
                sum_le_sum fun u hu => hmin u (hSsub hu)
      obtain ⟨I', hI'sub, hI'ind, hI'turan⟩ := ih W' (by omega)
      have hv_not_I' : v ∉ I' := fun h => (mem_sdiff.1 (hI'sub h)).2 (mem_insert_self v N)
      refine ⟨insert v I', insert_subset_iff.2 ⟨hv, hI'sub.trans sdiff_subset⟩, ?_, ?_⟩
      · intro u hu w hw
        rcases mem_insert.1 hu with rfl | hu' <;> rcases mem_insert.1 hw with rfl | hw'
        · exact h_irrefl _
        · intro hadj
          have hwW : w ∈ W := (mem_sdiff.1 (hI'sub hw')).1
          exact (mem_sdiff.1 (hI'sub hw')).2 (mem_insert_of_mem (mem_filter.2 ⟨hwW, hadj⟩))
        · intro hadj
          have huW : u ∈ W := (mem_sdiff.1 (hI'sub hu')).1
          exact (mem_sdiff.1 (hI'sub hu')).2
            (mem_insert_of_mem (mem_filter.2 ⟨huW, h_symm u w hadj⟩))
        · exact hI'ind u hu' w hw'
      · rw [card_insert_of_notMem hv_not_I']
        set A := #W' + ∑ u ∈ W', #(W'.filter (adj u))
        set B := (d + 1) * (d + 1)
        have hAB : A + B ≤ #W + ∑ u ∈ W, #(W.filter (adj u)) := by
          have : (d + 1) + (d + 1) * d = (d + 1) * (d + 1) := by ring
          omega
        have hCS : (#W' + (d + 1)) * (#W' + (d + 1)) ≤ (A + B) * (#I' + 1) := by
          have h2 : 2 * #W' * (d + 1) ≤ A + B * #I' := by
            have hsq : (2 * #W' * (d + 1)) ^ 2 ≤ (A + B * #I') ^ 2 := by
              have h1 : (#W' * #W') * (4 * B) ≤ (A * #I') * (4 * B) :=
                Nat.mul_le_mul_right _ hI'turan
              have h_amgm : 4 * (A * (B * #I')) ≤ (A + B * #I') ^ 2 := by
                have hR : (4 : ℤ) * ((A : ℤ) * ((B : ℤ) * (#I' : ℤ))) ≤
                    ((A : ℤ) + (B : ℤ) * (#I' : ℤ)) ^ 2 := by
                  nlinarith [sq_nonneg ((A : ℤ) - (B : ℤ) * (#I' : ℤ))]
                exact_mod_cast hR
              have hleft : (2 * #W' * (d + 1)) ^ 2 = (#W' * #W') * (4 * B) := by
                simp only [B]; ring
              have hmid : (A * #I') * (4 * B) = 4 * (A * (B * #I')) := by ring
              omega
            by_contra hlt
            push Not at hlt
            have : (A + B * #I') ^ 2 < (2 * #W' * (d + 1)) ^ 2 :=
              Nat.pow_lt_pow_left hlt (by omega)
            omega
          have hexp : (#W' + (d + 1)) * (#W' + (d + 1)) =
              #W' * #W' + 2 * #W' * (d + 1) + B := by simp only [B]; ring
          have hrhs : (A + B) * (#I' + 1) = A * #I' + (A + B * #I') + B := by ring
          omega
        rw [← hWcard] at hCS
        exact hCS.trans (Nat.mul_le_mul_right _ hAB)
  exact hstrong #V V le_rfl

/-! ### Minimal read-`k` DNF definitions (Definition 18) -/

/-- Set of variable indices occurring in a DNF term `t`. -/
@[expose] def termVars {n : ℕ} (t : Term (Fin n)) : Finset (Fin n) :=
  (t.map Prod.fst).toFinset

theorem termVars_nil {n : ℕ} : termVars ([] : Term (Fin n)) = ∅ := rfl

theorem termVars_cons {n : ℕ} (l : Literal (Fin n)) (t : Term (Fin n)) :
    termVars (l :: t) = insert l.1 (termVars t) := by
  simp [termVars]

/-- Number of terms `α` in a DNF formula `φ`. -/
@[expose] def dnfSize {n : ℕ} (φ : DNF (Fin n)) : ℕ := φ.length

/-- Maximum term width `β` (number of variables in a term) of a DNF formula `φ`. -/
@[expose] def dnfMaxWidth {n : ℕ} (φ : DNF (Fin n)) : ℕ :=
  φ.foldr (fun t m => max #(termVars t) m) 0

theorem dnfMaxWidth_nil {n : ℕ} : dnfMaxWidth ([] : DNF (Fin n)) = 0 := rfl

theorem dnfMaxWidth_cons {n : ℕ} (t : Term (Fin n)) (φ : DNF (Fin n)) :
    dnfMaxWidth (t :: φ) = max #(termVars t) (dnfMaxWidth φ) := rfl

/-- **Definition 18**: `φ` is a read-`k` DNF if every variable occurs in at most `k` terms. -/
@[expose] def IsReadK {n : ℕ} (k : ℕ) (φ : DNF (Fin n)) : Prop :=
  ∀ v : Fin n, #(univ.filter fun idx : Fin φ.length => v ∈ termVars φ[idx]) ≤ k

/-- A DNF formula `φ` is minimal if:
1. every term has pairwise distinct variables (no duplicate or contradictory literals),
2. no term is redundant (each term has a unique witness input satisfying only that term), and
3. no literal is redundant (removing any literal from a term creates an input falsifying `φ`). -/
@[expose] def IsMinimalDNF {n : ℕ} (φ : DNF (Fin n)) : Prop :=
  (∀ t ∈ φ, (t.map Prod.fst).Nodup) ∧
  (∀ idx : Fin φ.length, ∃ x : BitString n,
    φ[idx].eval x = true ∧ ∀ j : Fin φ.length, j ≠ idx → φ[j].eval x = false) ∧
  (∀ (idx : Fin φ.length) (l : Literal (Fin n)), l ∈ φ[idx] →
    ∃ x : BitString n, Term.eval x (φ[idx].erase l) = true ∧ φ.eval x = false)

private theorem card_termVars_le_dnfMaxWidth {n : ℕ} :
    ∀ (φ : DNF (Fin n)) (t : Term (Fin n)), t ∈ φ → #(termVars t) ≤ dnfMaxWidth φ
  | [], _, ht => nomatch ht
  | t₀ :: rest, t, ht => by
    simp only [dnfMaxWidth, List.foldr_cons]
    rcases List.mem_cons.1 ht with rfl | hmem
    · exact le_max_left _ _
    · exact (card_termVars_le_dnfMaxWidth rest t hmem).trans (le_max_right _ _)

private theorem exists_term_card_termVars_eq_dnfMaxWidth {n : ℕ} :
    ∀ (φ : DNF (Fin n)), 1 ≤ dnfMaxWidth φ →
      ∃ idx : Fin φ.length, #(termVars φ[idx]) = dnfMaxWidth φ
  | [], h => by simp [dnfMaxWidth] at h
  | t₀ :: rest, h => by
    have hfold : dnfMaxWidth (t₀ :: rest) = max #(termVars t₀) (dnfMaxWidth rest) := rfl
    rw [hfold] at h ⊢
    by_cases hle : dnfMaxWidth rest ≤ #(termVars t₀)
    · refine ⟨⟨0, by simp⟩, ?_⟩
      exact (max_eq_left hle).symm
    · push Not at hle
      have hpos : 1 ≤ dnfMaxWidth rest := by omega
      obtain ⟨idx, hidx⟩ := exists_term_card_termVars_eq_dnfMaxWidth rest hpos
      refine ⟨idx.succ, ?_⟩
      rw [max_eq_right hle.le]
      exact hidx

private theorem mem_termVars_iff {n : ℕ} {t : Term (Fin n)} {v : Fin n} :
    v ∈ termVars t ↔ ∃ b : Bool, (v, b) ∈ t := by
  simp only [termVars, List.mem_toFinset, List.mem_map, Prod.exists]
  exact ⟨fun ⟨a, b, hmem, ha⟩ => ⟨b, ha ▸ hmem⟩, fun ⟨b, hmem⟩ => ⟨v, b, hmem, rfl⟩⟩

private theorem term_eval_eq_of_eq_on_termVars {n : ℕ} {t : Term (Fin n)} {x y : BitString n}
    (h : ∀ v ∈ termVars t, x v = y v) : t.eval x = t.eval y := by
  rw [Bool.eq_iff_iff, Term.eval_eq_true_iff, Term.eval_eq_true_iff]
  refine forall₂_congr fun l hl => ?_
  have hv : l.1 ∈ termVars t := mem_termVars_iff.2 ⟨l.2, hl⟩
  rw [h l.1 hv]

/-! ### Lemma `lem:ndeg-alpha`: `α ≤ 8 * k * β * N(¬f)²` -/

/-- Counterexample showing that non-constancy `¬ Function.IsConst f` is necessary in Lemma 14
(`lem:ndeg-alpha`): the 1-term empty-conjunction DNF `[[]]` on `1` variable is a minimal read-`1`
DNF computing `f ≡ true`, with size `α = 1`, width `β = 0`, and `N(¬f) = 0`. -/
theorem ndeg_alpha_const_counterexample :
    ∃ (n k : ℕ) (f : BooleanFunction n) (φ : DNF (Fin n)),
      (∀ x, f x = φ.eval x) ∧ IsMinimalDNF φ ∧ IsReadK k φ ∧
      ∀ C : ℝ, ¬ ((dnfSize φ : ℝ) ≤
        C * (k : ℝ) * (dnfMaxWidth φ : ℝ) * (approxNdegThird (negBool f) : ℝ) ^ 2) := by
  let φ : DNF (Fin 1) := [[]]
  refine ⟨1, 1, fun _ => true, φ, fun x => ?_, ?_, ?_, fun C => ?_⟩
  · simp [φ, Term.eval]
  · refine ⟨fun t ht => ?_, fun idx => ?_, fun idx l hl => ?_⟩
    · simp only [φ, List.mem_singleton] at ht
      subst ht
      simp
    · refine ⟨fun _ => false, ?_, fun j hj => ?_⟩
      · have h0 : idx = 0 := Fin.eq_zero idx
        subst h0
        simp [φ, Term.eval]
      · have hj0 : j = 0 := Fin.eq_zero j
        have hi0 : idx = 0 := Fin.eq_zero idx
        exact absurd (hj0.trans hi0.symm) hj
    · have h0 : idx = 0 := Fin.eq_zero idx
      subst h0
      simp [φ] at hl
  · intro v
    have hsub : (univ.filter fun idx : Fin φ.length => v ∈ termVars φ[idx]) = ∅ := by
      ext idx
      have h0 : idx = 0 := Fin.eq_zero idx
      subst h0
      simp [φ, termVars]
    rw [hsub, card_empty]
    omega
  · simp [φ, dnfSize, dnfMaxWidth, termVars]

/-- **Lemma `lem:ndeg-alpha`**: if a minimal read-`k` DNF `φ` of size `α` and maximum width `β`
computes a non-constant Boolean function `f`, then `α ≤ 8 * k * β * N(¬f)²`. -/
theorem dnfSize_le_eight_mul_readK_mul_width_mul_approxNdegThird_neg_sq {n k : ℕ}
    {f : BooleanFunction n} {φ : DNF (Fin n)}
    (hf : ∀ x, f x = φ.eval x) (hnc : ¬ Function.IsConst f)
    (hmin : IsMinimalDNF φ) (hrk : IsReadK k φ) :
    dnfSize φ ≤ 8 * k * dnfMaxWidth φ * approxNdegThird (negBool f) ^ 2 := by
  classical
  rcases Nat.eq_zero_or_pos φ.length with hlen0 | hlen_pos
  · simp [dnfSize, hlen0]
  -- Pick a maximal family `S ⊆ Fin φ.length` of terms with pairwise disjoint variable sets
  let good : Finset (Finset (Fin φ.length)) :=
    univ.filter fun S =>
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (termVars φ[i]) (termVars φ[j])
  have hgood_ne : good.Nonempty := ⟨∅, mem_filter.2 ⟨mem_univ _, by simp⟩⟩
  obtain ⟨S, hSgood, hSmax⟩ := exists_max_image good card hgood_ne
  have hSdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (termVars φ[i]) (termVars φ[j]) :=
    (mem_filter.1 hSgood).2
  -- Every term is nonempty (otherwise `f ≡ true`, contradicting `hnc`)
  have hterm_ne : ∀ idx : Fin φ.length, (termVars φ[idx]).Nonempty := by
    intro idx
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall_true : ∀ x : BitString n, f x = true := fun x => by
      rw [hf x, DNF.eval_eq_true_iff]
      refine ⟨φ[idx], List.getElem_mem idx.isLt, (Term.eval_eq_true_iff x _).2 fun l hl => ?_⟩
      have : l.1 ∈ termVars φ[idx] := mem_termVars_iff.2 ⟨l.2, hl⟩
      rw [hemp] at this
      exact absurd this (notMem_empty _)
    exact hnc fun x y => by rw [hall_true x, hall_true y]
  -- Every term index `j : Fin φ.length` hits `V_S := ⋃_{i ∈ S} termVars φ[i]`
  let VS : Finset (Fin n) := S.biUnion fun i => termVars φ[i]
  have hhit : ∀ j : Fin φ.length, (termVars φ[j] ∩ VS).Nonempty := by
    intro j
    by_cases hjS : j ∈ S
    · obtain ⟨v, hv⟩ := hterm_ne j
      exact ⟨v, mem_inter.2 ⟨hv, mem_biUnion.2 ⟨j, hjS, hv⟩⟩⟩
    · by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty, ← Finset.disjoint_iff_inter_eq_empty] at hemp
      have hins : insert j S ∈ good := by
        refine mem_filter.2 ⟨mem_univ _, fun a ha b hb hab => ?_⟩
        rcases mem_insert.1 ha with rfl | haS <;> rcases mem_insert.1 hb with rfl | hbS
        · exact absurd rfl hab
        · exact Disjoint.mono_right (subset_biUnion_of_mem (fun i => termVars φ[i]) hbS) hemp
        · exact (Disjoint.mono_right (subset_biUnion_of_mem (fun i => termVars φ[i]) haS) hemp).symm
        · exact hSdisj a haS b hbS hab
      have := hSmax (insert j S) hins
      rw [card_insert_of_notMem hjS] at this
      omega
  have hS_ne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    obtain ⟨v, hv⟩ := hhit ⟨0, hlen_pos⟩
    simp [VS, hemp] at hv
  -- Double count: `α = φ.length ≤ #VS * k ≤ #S * β * k`
  have hα_le : dnfSize φ ≤ #S * dnfMaxWidth φ * k := by
    have h1 : dnfSize φ ≤ ∑ v ∈ VS, #(univ.filter fun j : Fin φ.length => v ∈ termVars φ[j]) := by
      have hsub : (univ : Finset (Fin φ.length)) ⊆
          VS.biUnion fun v => univ.filter fun j : Fin φ.length => v ∈ termVars φ[j] := by
        intro j _
        obtain ⟨v, hv⟩ := hhit j
        exact mem_biUnion.2 ⟨v, (mem_inter.1 hv).2, mem_filter.2 ⟨mem_univ j, (mem_inter.1 hv).1⟩⟩
      calc dnfSize φ = #(univ : Finset (Fin φ.length)) := (card_fin _).symm
        _ ≤ #(VS.biUnion fun v => univ.filter fun j : Fin φ.length => v ∈ termVars φ[j]) :=
            card_le_card hsub
        _ ≤ ∑ v ∈ VS, #(univ.filter fun j : Fin φ.length => v ∈ termVars φ[j]) := card_biUnion_le
    have h2 : ∑ v ∈ VS, #(univ.filter fun j : Fin φ.length => v ∈ termVars φ[j]) ≤ #VS * k :=
      (sum_le_card_nsmul _ _ k fun v _ => hrk v).trans_eq (smul_eq_mul _ _)
    have h3 : #VS ≤ #S * dnfMaxWidth φ :=
      card_biUnion_le.trans <|
        (sum_le_card_nsmul S (fun i : Fin φ.length => #(termVars φ[i])) (dnfMaxWidth φ) fun i _ =>
          card_termVars_le_dnfMaxWidth φ φ[i] (List.getElem_mem i.isLt)).trans_eq (smul_eq_mul _ _)
    exact h1.trans (h2.trans (Nat.mul_le_mul_right k h3))
  -- Build an assignment `x'` simultaneously satisfying all terms `φ[i]` for `i ∈ S`
  let x' : BitString n := fun v =>
    if h : ∃ i ∈ S, v ∈ termVars φ[i] then
      let i := Classical.choose h
      decide ((v, true) ∈ φ[i])
    else false
  have hx'_sat : ∀ i ∈ S, φ[i].eval x' = true := by
    intro i hiS
    rw [Term.eval_eq_true_iff]
    intro l hl
    have hv : l.1 ∈ termVars φ[i] := mem_termVars_iff.2 ⟨l.2, hl⟩
    have hex : ∃ i' ∈ S, l.1 ∈ termVars φ[i'] := ⟨i, hiS, hv⟩
    have hi_eq : Classical.choose hex = i := by
      by_contra hne
      obtain ⟨hchS, hchv⟩ := Classical.choose_spec hex
      exact Finset.disjoint_left.1 (hSdisj _ hchS i hiS hne) hchv hv
    simp only [x', hex, ↓reduceDIte, hi_eq]
    have hnodup : (φ[i].map Prod.fst).Nodup := hmin.1 φ[i] (List.getElem_mem i.isLt)
    cases hb : l.2 with
    | true =>
      have hl' : (l.1, true) ∈ φ[i] := by rw [← hb]; exact hl
      exact decide_eq_true hl'
    | false =>
      have hl' : (l.1, false) ∈ φ[i] := by rw [← hb]; exact hl
      have hnot_true : (l.1, true) ∉ φ[i] := by
        intro htr
        have hpair : ∀ (a b : Literal (Fin n)), a ∈ φ[i] → b ∈ φ[i] → a.1 = b.1 → a = b := by
          intro a b ha hb hab
          rw [List.nodup_map_iff_inj_on] at hnodup
          · exact hnodup a ha b hb hab
          · exact List.Nodup.of_map Prod.fst hnodup
        have := hpair (l.1, true) (l.1, false) htr hl' rfl
        exact Bool.noConfusion (congrArg Prod.snd this)
      exact decide_eq_false hnot_true
  have hfx' : negBool f x' = false := by
    obtain ⟨i₀, hi₀⟩ := hS_ne
    have hft : f x' = true := by
      rw [hf x', DNF.eval_eq_true_iff]
      exact ⟨φ[i₀], List.getElem_mem i₀.isLt, hx'_sat i₀ hi₀⟩
    simp [negBool_apply, hft]
  -- Pick a minimal sensitive block `B` of `negBool f` at `x'`
  have hex_false : ∃ y : BitString n, negBool f y ≠ negBool f x' := by
    by_contra hall
    push Not at hall
    exact hnc fun a b => by
      have ha := hall a; have hb := hall b
      simp only [negBool_apply, Bool.not_inj_iff] at ha hb
      rw [ha, hb]
  obtain ⟨y, hy⟩ := hex_false
  have hsens : IsSensitiveBlock (negBool f) x' ({v | y v ≠ x' v} : Finset (Fin n)) := by
    change negBool f (flipBlock {v | y v ≠ x' v} x') ≠ negBool f x'
    rwa [flipBlock_filter_ne]
  obtain ⟨B, _, hBmin⟩ := hsens.exists_isMinimalSensitiveBlock_subset
  have hfB_false : f (flipBlock B x') = false := by
    have hne : negBool f (flipBlock B x') ≠ negBool f x' := hBmin.1
    rw [hfx'] at hne
    have ht : negBool f (flipBlock B x') = true := Bool.eq_true_of_not_eq_false hne
    simpa [negBool_apply] using ht
  -- `B` must intersect `termVars φ[i]` for every `i ∈ S`, so `#S ≤ #B`
  have hB_hits : ∀ i ∈ S, (termVars φ[i] ∩ B).Nonempty := by
    intro i hiS
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, ← Finset.disjoint_iff_inter_eq_empty] at hemp
    have heq_t : φ[i].eval (flipBlock B x') = φ[i].eval x' :=
      term_eval_eq_of_eq_on_termVars fun v hv =>
        flipBlock_apply_of_notMem (Finset.disjoint_left.1 hemp hv)
    have hft : f (flipBlock B x') = true := by
      rw [hf _, DNF.eval_eq_true_iff]
      exact ⟨φ[i], List.getElem_mem i.isLt, heq_t.trans (hx'_sat i hiS)⟩
    rw [hfB_false] at hft; exact Bool.noConfusion hft
  have hS_le_B : #S ≤ #B :=
    (Finset.card_le_card_biUnion
      (fun i₁ hi₁ i₂ hi₂ hne => Disjoint.mono inter_subset_left inter_subset_left
        (hSdisj i₁ hi₁ i₂ hi₂ hne))
      hB_hits).trans (card_le_card (biUnion_subset.2 fun _ _ => inter_subset_right))
  have hB_le : #B ≤ 8 * approxNdegThird (negBool f) ^ 2 :=
    (card_le_eight_mul_approxNdegThird_sq_of_isMinimalSensitiveBlock hfx' hBmin).1
  calc dnfSize φ ≤ #S * dnfMaxWidth φ * k := hα_le
    _ ≤ (8 * approxNdegThird (negBool f) ^ 2) * dnfMaxWidth φ * k :=
        Nat.mul_le_mul_right k (Nat.mul_le_mul_right _ (hS_le_B.trans hB_le))
    _ = 8 * k * dnfMaxWidth φ * approxNdegThird (negBool f) ^ 2 := by ring

/-! ### Lemma `lem:read-k`: `s₀(f) ≤ 8(2k+1) N(¬f)²` and `s₁(f) ≤ 8(k+1) N(f)²` -/

/-- **Lemma `lem:read-k`** (first inequality): for any read-`k` DNF computing `f`,
`s₀(f) ≤ 8 * (2k + 1) * N(¬f)²`. -/
theorem sensitivityFor_false_le_of_readK_dnf {n k : ℕ} {f : BooleanFunction n} {φ : DNF (Fin n)}
    (hf : ∀ x, f x = φ.eval x) (hrk : IsReadK k φ) :
    sensitivityFor f false ≤ 8 * (2 * k + 1) * approxNdegThird (negBool f) ^ 2 := by
  classical
  refine Finset.sup_le fun x hx => ?_
  have hfx : f x = false := (mem_filter.1 hx).2
  set S := sensitiveCoords f x
  -- For each `i ∈ S`, pick a term `φ[t i]` satisfied by `x^{i}`
  have hex_t : ∀ i : S,
      ∃ idx : Fin φ.length, φ[idx].eval (Function.update x i.1 (!x i.1)) = true := by
    intro ⟨i, hiS⟩
    have hsens : f (Function.update x i (!x i)) = true := by
      have hne : f (Function.update x i (!x i)) ≠ false := hfx ▸ mem_sensitiveCoords.1 hiS
      exact Bool.eq_true_of_not_eq_false hne
    rw [hf _, DNF.eval_eq_true_iff] at hsens
    obtain ⟨t, htmem, hteval⟩ := hsens
    obtain ⟨idx, hidx_lt, rfl⟩ := List.getElem_of_mem htmem
    exact ⟨⟨idx, hidx_lt⟩, hteval⟩
  choose t ht_sat using hex_t
  -- Each `φ[t i]` contains `(i, !x i)` and agrees with `x` on all other literals
  have ht_lit : ∀ i : S, (i.1, !x i.1) ∈ φ[t i] ∧
      ∀ l ∈ φ[t i], l.1 ≠ i.1 → x l.1 = l.2 := by
    intro i
    have hsat := (Term.eval_eq_true_iff _ _).1 (ht_sat i)
    have hother : ∀ l ∈ φ[t i], l.1 ≠ i.1 → x l.1 = l.2 := fun l hl hne => by
      have := hsat l hl; simpa [hne] using this
    have hunsat : φ[t i].eval x = false := by
      cases h : φ[t i].eval x with
      | false => rfl
      | true =>
        have hft : f x = true := by
          rw [hf x, DNF.eval_eq_true_iff]
          exact ⟨φ[t i], List.getElem_mem (t i).isLt, h⟩
        rw [hfx] at hft; exact Bool.noConfusion hft
    have hmem : (i.1, !x i.1) ∈ φ[t i] := by
      by_contra hnot
      have hall : ∀ l ∈ φ[t i], x l.1 = l.2 := by
        intro l hl
        by_cases hli : l.1 = i.1
        · have hl2 : l.2 = x i.1 := by
            have := hsat l hl
            simp only [hli, Function.update_self] at this
            have hlne : l.2 ≠ !x i.1 := fun heq => hnot (by
              have : l = (i.1, !x i.1) := Prod.ext hli heq
              rwa [← this])
            exact absurd this.symm hlne
          rw [hli, hl2]
        · exact hother l hl hli
      have htr : φ[t i].eval x = true := (Term.eval_eq_true_iff _ _).2 hall
      rw [hunsat] at htr; exact Bool.noConfusion htr
    exact ⟨hmem, hother⟩
  -- `t` is injective on `S`
  have ht_inj : Function.Injective t := by
    intro a b hab
    by_contra hne
    have hval_ne : a.1 ≠ b.1 := fun h => hne (Subtype.ext h)
    have hterm : φ[t a] = φ[t b] := congrArg (fun idx : Fin φ.length => φ[idx]) hab
    have hlit : (a.1, !x a.1) ∈ φ[t b] := hterm ▸ (ht_lit a).1
    have hsat := (Term.eval_eq_true_iff _ _).1 (ht_sat b) (a.1, !x a.1) hlit
    simp only [Function.update_of_ne hval_ne] at hsat
    cases hx' : x a.1 <;> simp [hx'] at hsat
  -- Conflict graph on `S`
  let adj : S → S → Prop := fun a b =>
    a ≠ b ∧ (b.1 ∈ termVars φ[t a] ∨ a.1 ∈ termVars φ[t b])
  have hirr : ∀ a : S, ¬ adj a a := fun _ h => h.1 rfl
  have hsym : ∀ a b : S, adj a b → adj b a := fun _ _ ⟨hne, hor⟩ => ⟨hne.symm, hor.symm⟩
  -- Total degree sum is at most `2 * k * #S`
  have hdeg_sum : ∑ a : S, #(univ.filter (adj a)) ≤ 2 * k * #S := by
    have hsplit : ∀ a : S, #(univ.filter (adj a)) ≤
        #(univ.filter fun b : S => b.1 ∈ termVars φ[t a]) +
        #(univ.filter fun b : S => a.1 ∈ termVars φ[t b]) := fun a => by
      have hsub : univ.filter (adj a) ⊆
          (univ.filter fun b : S => b.1 ∈ termVars φ[t a]) ∪
          (univ.filter fun b : S => a.1 ∈ termVars φ[t b]) := by
        intro b hb
        rcases (mem_filter.1 hb).2.2 with h1 | h2
        · exact mem_union_left _ (mem_filter.2 ⟨mem_univ b, h1⟩)
        · exact mem_union_right _ (mem_filter.2 ⟨mem_univ b, h2⟩)
      exact (card_le_card hsub).trans (card_union_le _ _)
    have hsum1 : ∑ a : S, #(univ.filter fun b : S => b.1 ∈ termVars φ[t a]) =
        ∑ b : S, #(univ.filter fun a : S => b.1 ∈ termVars φ[t a]) := by
      simp only [card_filter]
      exact Finset.sum_comm
    have hcol : ∀ b : S, #(univ.filter fun a : S => b.1 ∈ termVars φ[t a]) ≤ k := fun b => by
      have himg : (univ.filter fun a : S => b.1 ∈ termVars φ[t a]).image t ⊆
          univ.filter fun idx : Fin φ.length => b.1 ∈ termVars φ[idx] := by
        intro idx hidx
        obtain ⟨a, ha, rfl⟩ := mem_image.1 hidx
        exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 ha).2⟩
      calc #(univ.filter fun a : S => b.1 ∈ termVars φ[t a])
          = #((univ.filter fun a : S => b.1 ∈ termVars φ[t a]).image t) :=
            (card_image_of_injective _ ht_inj).symm
        _ ≤ #(univ.filter fun idx : Fin φ.length => b.1 ∈ termVars φ[idx]) := card_le_card himg
        _ ≤ k := hrk b.1
    calc ∑ a : S, #(univ.filter (adj a))
        ≤ ∑ a : S, (#(univ.filter fun b : S => b.1 ∈ termVars φ[t a]) +
            #(univ.filter fun b : S => a.1 ∈ termVars φ[t b])) := sum_le_sum fun a _ => hsplit a
      _ = (∑ a : S, #(univ.filter fun b : S => b.1 ∈ termVars φ[t a])) +
          (∑ a : S, #(univ.filter fun b : S => a.1 ∈ termVars φ[t b])) := sum_add_distrib
      _ = 2 * ∑ b : S, #(univ.filter fun a : S => b.1 ∈ termVars φ[t a]) := by
          rw [hsum1, two_mul]
      _ ≤ 2 * (#S * k) := Nat.mul_le_mul_left 2 <|
          (sum_le_card_nsmul _ _ k fun b _ => hcol b).trans_eq (by simp [smul_eq_mul])
      _ = 2 * k * #S := by ring
  obtain ⟨I, _, hIind, hIturan⟩ := exists_indepSet_turan adj hirr hsym (univ : Finset S)
  have hS_le_I : #S ≤ (2 * k + 1) * #I := by
    have hcard_univ : #(univ : Finset S) = #S := by simp
    rw [hcard_univ] at hIturan
    rcases Nat.eq_zero_or_pos #S with h0 | hpos
    · omega
    have hbound : #S * #S ≤ ((2 * k + 1) * #S) * #I := by
      refine hIturan.trans (Nat.mul_le_mul_right #I ?_)
      have : #S + 2 * k * #S = (2 * k + 1) * #S := by ring
      omega
    have hbound' : #S * #S ≤ #S * ((2 * k + 1) * #I) := by
      calc #S * #S ≤ ((2 * k + 1) * #S) * #I := hbound
        _ = #S * ((2 * k + 1) * #I) := by ring
    exact Nat.le_of_mul_le_mul_left hbound' hpos
  -- Restrict `negBool f` onto `I` (oriented at `x`): yields `norFunc #I`!
  let IV : Finset (Fin n) := I.image Subtype.val
  have hIV_card : #IV = #I := card_image_of_injective _ Subtype.val_injective
  let eI : Fin #I ≃ I := (Fintype.equivOfCardEq (by simp)).symm
  let σ : Fin n → LiteralSubst #I := fun v =>
    if hv : v ∈ IV then
      let j := eI.symm ⟨⟨v, by obtain ⟨a, _, rfl⟩ := mem_image.1 hv; exact a.2⟩,
        by obtain ⟨a, haI, rfl⟩ := mem_image.1 hv; exact haI⟩
      LiteralSubst.lit j (x v)
    else LiteralSubst.const (x v)
  have hcomp : (fun y : BitString #I => negBool f (applySubst σ y)) = norFunc #I := by
    funext y
    by_cases hy : y = fun _ => false
    · subst hy
      have happ : applySubst σ (fun _ => false) = x := by
        funext v
        by_cases hv : v ∈ IV
        · simp only [applySubst_apply, σ, hv, ↓reduceDIte]
          cases x v <;> rfl
        · simp [applySubst_apply, σ, hv]
      rw [happ, norFunc_zero]
      simp [negBool_apply, hfx]
    · have hex : ∃ j : Fin #I, y j = true := by
        by_contra hall; push Not at hall
        exact hy (_root_.funext fun j => Bool.eq_false_iff.2 (hall j))
      obtain ⟨j, hj⟩ := hex
      set a : S := (eI j).1
      have haI : a ∈ I := (eI j).2
      have hsat_a : φ[t a].eval (applySubst σ y) = true := by
        rw [Term.eval_eq_true_iff]
        intro l hl
        by_cases hla : l.1 = a.1
        · have hl2 : l.2 = !x a.1 := by
            have := (Term.eval_eq_true_iff _ _).1 (ht_sat a) l hl
            simp only [hla, Function.update_self] at this
            exact this.symm
          have haIV : a.1 ∈ IV := mem_image.2 ⟨a, haI, rfl⟩
          have hsymm : eI.symm ⟨a, haI⟩ = j := by
            change eI.symm (eI j) = j; exact eI.symm_apply_apply j
          rw [hla, hl2]
          simp only [applySubst_apply, σ, haIV, ↓reduceDIte]
          have hidx_eq : eI.symm ⟨⟨a.1, a.2⟩, haI⟩ = j := hsymm
          rw [hidx_eq, hj]
          cases x a.1 <;> rfl
        · have hl_not_IV : l.1 ∉ IV := by
            intro hlIV
            obtain ⟨b, hbI, hbl⟩ := mem_image.1 hlIV
            have hab : a ≠ b := fun heq => hla (by rw [← hbl, heq])
            exact hIind a haI b hbI ⟨hab, Or.inl (hbl ▸ mem_termVars_iff.2 ⟨l.2, hl⟩)⟩
          simp only [applySubst_apply, σ, hl_not_IV, ↓reduceDIte]
          exact (ht_lit a).2 l hl hla
      have hft : f (applySubst σ y) = true := by
        rw [hf _, DNF.eval_eq_true_iff]
        exact ⟨φ[t a], List.getElem_mem (t a).isLt, hsat_a⟩
      have hnf : norFunc #I y = false := by
        cases h : norFunc #I y with
        | false => rfl
        | true => exact absurd ((norFunc_eq_true_iff y).1 h) hy
      simp [negBool_apply, hft, hnf]
  have hle_ndeg : approxNdegThird (norFunc #I) ≤ approxNdegThird (negBool f) := by
    rw [← hcomp]
    exact approxNdeg_comp_subst_le (by norm_num) (negBool f) σ
  have hI_le : #I ≤ 8 * approxNdegThird (negBool f) ^ 2 :=
    (nor_approxNdegThird_lower #I).1.trans (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hle_ndeg 2))
  calc sensitivityAt f x = #S := rfl
    _ ≤ (2 * k + 1) * #I := hS_le_I
    _ ≤ (2 * k + 1) * (8 * approxNdegThird (negBool f) ^ 2) := Nat.mul_le_mul_left _ hI_le
    _ = 8 * (2 * k + 1) * approxNdegThird (negBool f) ^ 2 := by ring

/-- **Lemma `lem:read-k`** (second inequality): for any read-`k` DNF computing `f`,
`s₁(f) ≤ 8 * (k + 1) * N(f)²`. -/
theorem sensitivityFor_true_le_of_readK_dnf {n k : ℕ} {f : BooleanFunction n} {φ : DNF (Fin n)}
    (hf : ∀ x, f x = φ.eval x) (hrk : IsReadK k φ) :
    sensitivityFor f true ≤ 8 * (k + 1) * approxNdegThird f ^ 2 := by
  classical
  refine Finset.sup_le fun x hx => ?_
  have hfx : f x = true := (mem_filter.1 hx).2
  set S := sensitiveCoords f x
  -- For any term `φ[idx]`, `badVars idx` is the set of `i ∈ S` with opposite literal `(i, !x i)`.
  let badVars : Fin φ.length → Finset S := fun idx =>
    univ.filter fun a : S => (a.1, !x a.1) ∈ φ[idx]
  -- Pick one pair of distinct vertices from `badVars idx` whenever `2 ≤ #(badVars idx)`.
  have hex_pair : ∀ idx : Fin φ.length, 2 ≤ #(badVars idx) →
      ∃ p : S × S, p.1 ∈ badVars idx ∧ p.2 ∈ badVars idx ∧ p.1 ≠ p.2 := fun idx h2 => by
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (by omega : 1 < #(badVars idx))
    exact ⟨(a, b), ha, hb, hab⟩
  let edgeOf (idx : Fin φ.length) (h : 2 ≤ #(badVars idx)) : S × S :=
    Classical.choose (hex_pair idx h)
  have hedge_spec (idx : Fin φ.length) (h : 2 ≤ #(badVars idx)) :=
    Classical.choose_spec (hex_pair idx h)
  let adj : S → S → Prop := fun a b =>
    ∃ (idx : Fin φ.length) (h : 2 ≤ #(badVars idx)),
      (edgeOf idx h = (a, b) ∨ edgeOf idx h = (b, a))
  have hirr : ∀ a : S, ¬ adj a a := by
    rintro a ⟨idx, h, heq | heq⟩
    · have hne := (hedge_spec idx h).2.2
      dsimp only [edgeOf] at heq; rw [heq] at hne; exact hne rfl
    · have hne := (hedge_spec idx h).2.2
      dsimp only [edgeOf] at heq; rw [heq] at hne; exact hne rfl
  have hsym : ∀ a b : S, adj a b → adj b a := by
    rintro a b ⟨idx, h, hor⟩; exact ⟨idx, h, hor.symm⟩
  -- Maximum degree of `(S, adj)` is at most `k`
  have hmaxdeg : ∀ a : S, #(univ.filter (adj a)) ≤ k := by
    intro a
    let incTerms : Finset (Fin φ.length) :=
      univ.filter fun idx => ∃ h : 2 ≤ #(badVars idx),
        (edgeOf idx h).1 = a ∨ (edgeOf idx h).2 = a
    have hinc_le : #incTerms ≤ k := by
      refine (card_le_card fun idx hidx => ?_).trans (hrk a.1)
      obtain ⟨h2, h1 | h2'⟩ := (mem_filter.1 hidx).2
      · have hmem := (hedge_spec idx h2).1
        rw [h1] at hmem
        exact mem_filter.2 ⟨mem_univ idx, mem_termVars_iff.2 ⟨!x a.1, (mem_filter.1 hmem).2⟩⟩
      · have hmem := (hedge_spec idx h2).2.1
        rw [h2'] at hmem
        exact mem_filter.2 ⟨mem_univ idx, mem_termVars_iff.2 ⟨!x a.1, (mem_filter.1 hmem).2⟩⟩
    let otherEnd : Fin φ.length → S := fun idx =>
      if h : 2 ≤ #(badVars idx) then
        if (edgeOf idx h).1 = a then (edgeOf idx h).2 else (edgeOf idx h).1
      else a
    have hsub : univ.filter (adj a) ⊆ incTerms.image otherEnd := by
      intro b hb
      obtain ⟨idx, h2, h1 | h2'⟩ := (mem_filter.1 hb).2
      · refine mem_image.2 ⟨idx, mem_filter.2 ⟨mem_univ idx, h2, Or.inl (by rw [h1])⟩, ?_⟩
        simp [otherEnd, h2, h1]
      · have hne : b ≠ a := fun heq => hirr a (heq ▸ (mem_filter.1 hb).2)
        refine mem_image.2 ⟨idx, mem_filter.2 ⟨mem_univ idx, h2, Or.inr (by rw [h2'])⟩, ?_⟩
        simp [otherEnd, h2, h2', hne]
    exact (card_le_card hsub).trans (card_image_le.trans hinc_le)
  obtain ⟨I, _, hIind, hS_le_I⟩ := exists_indepSet_of_maxDeg adj hirr hsym k (univ : Finset S)
    fun a _ => hmaxdeg a
  simp only [card_univ, Fintype.card_coe] at hS_le_I
  -- Restrict `f` onto `I` (oriented so `1^{#I}` maps to `x`): yields `andFunc #I`!
  let IV : Finset (Fin n) := I.image Subtype.val
  let eI : Fin #I ≃ I := (Fintype.equivOfCardEq (by simp)).symm
  let σ : Fin n → LiteralSubst #I := fun v =>
    if hv : v ∈ IV then
      let j := eI.symm ⟨⟨v, by obtain ⟨a, _, rfl⟩ := mem_image.1 hv; exact a.2⟩,
        by obtain ⟨a, haI, rfl⟩ := mem_image.1 hv; exact haI⟩
      LiteralSubst.lit j (!x v)
    else LiteralSubst.const (x v)
  have hcomp : (fun y : BitString #I => f (applySubst σ y)) = andFunc #I := by
    funext y
    by_cases htop : ∀ j : Fin #I, y j = true
    · have happ : applySubst σ y = x := by
        funext v
        by_cases hv : v ∈ IV
        · simp only [applySubst_apply, σ, hv, ↓reduceDIte, htop]
          cases x v <;> rfl
        · simp [applySubst_apply, σ, hv]
      rw [happ, hfx, (andFunc_eq_true_iff y).2 htop]
    · have handf : andFunc #I y = false := by
        cases h : andFunc #I y with
        | false => rfl
        | true => exact absurd ((andFunc_eq_true_iff y).1 h) htop
      rw [handf]
      -- Show `f (applySubst σ y) = false`, i.e., no term `φ[idx]` is satisfied at `z`
      set z := applySubst σ y
      have hz_out : ∀ v, v ∉ IV → z v = x v := fun v hv => by simp [z, applySubst_apply, σ, hv]
      have hex_flip : ∃ a ∈ I, z a.1 = !x a.1 := by
        push Not at htop
        obtain ⟨j, hj⟩ := htop
        have hjf : y j = false := Bool.eq_false_iff.2 hj
        set a : S := (eI j).1
        have haI : a ∈ I := (eI j).2
        have haIV : a.1 ∈ IV := mem_image.2 ⟨a, haI, rfl⟩
        have hsymm : eI.symm ⟨a, haI⟩ = j := by
          change eI.symm (eI j) = j; exact eI.symm_apply_apply j
        refine ⟨a, haI, ?_⟩
        simp only [z, applySubst_apply, σ, haIV, ↓reduceDIte]
        have hidx_eq : eI.symm ⟨⟨a.1, a.2⟩, haI⟩ = j := hsymm
        rw [hidx_eq, hjf]
        cases x a.1 <;> rfl
      suffices hno : ∀ idx : Fin φ.length, φ[idx].eval z = false by
        rw [hf z]
        cases h : φ.eval z with
        | false => rfl
        | true =>
          obtain ⟨t, htmem, htsat⟩ := (DNF.eval_eq_true_iff z φ).1 h
          obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem htmem
          have hz0 : φ[idx].eval z = false := hno ⟨idx, hidx⟩
          rw [hz0] at htsat; exact Bool.noConfusion htsat
      intro idx
      by_contra hne_f
      have hsat_z : φ[idx].eval z = true := Bool.eq_true_of_not_eq_false hne_f
      have hsat_lit := (Term.eval_eq_true_iff z φ[idx]).1 hsat_z
      -- Case split on `#(badVars idx)`
      by_cases h2 : 2 ≤ #(badVars idx)
      · -- At least one endpoint of `edgeOf idx h2` lies outside `I`
        set p := edgeOf idx h2
        have hp1 : p.1 ∈ badVars idx := (hedge_spec idx h2).1
        have hp2 : p.2 ∈ badVars idx := (hedge_spec idx h2).2.1
        have hnot_both : ¬ (p.1 ∈ I ∧ p.2 ∈ I) := fun ⟨h1, h2'⟩ =>
          hIind p.1 h1 p.2 h2' ⟨idx, h2, Or.inl rfl⟩
        have hex_out : ∃ w : S, w ∉ I ∧ (w.1, !x w.1) ∈ φ[idx] := by
          by_cases h1 : p.1 ∈ I
          · exact ⟨p.2, fun h2' => hnot_both ⟨h1, h2'⟩, (mem_filter.1 hp2).2⟩
          · exact ⟨p.1, h1, (mem_filter.1 hp1).2⟩
        obtain ⟨w, hwI, hwlit⟩ := hex_out
        have hwIV : w.1 ∉ IV := fun hmem => by
          obtain ⟨b, hbI, hbw⟩ := mem_image.1 hmem
          exact hwI (Subtype.ext hbw.symm ▸ hbI)
        have hzw : z w.1 = !x w.1 := hsat_lit (w.1, !x w.1) hwlit
        rw [hz_out w.1 hwIV] at hzw
        cases hx' : x w.1 <;> simp [hx'] at hzw
      · -- `#(badVars idx) ≤ 1`
        rcases Nat.eq_zero_or_pos #(badVars idx) with h0 | h1pos
        · -- `badVars idx = ∅`: show `φ[idx]` must be satisfied by `x`, hence contain every `a ∈ S`
          have hbad_emp : ∀ a : S, (a.1, !x a.1) ∉ φ[idx] := fun a ha => by
            have : a ∈ badVars idx := mem_filter.2 ⟨mem_univ a, ha⟩
            rw [card_eq_zero.1 h0] at this; exact notMem_empty a this
          have hsat_x : φ[idx].eval x = true := by
            rw [Term.eval_eq_true_iff]
            intro l hl
            have hzl : z l.1 = l.2 := hsat_lit l hl
            by_cases hlIV : l.1 ∈ IV
            · obtain ⟨b, _, hbl⟩ := mem_image.1 hlIV
              cases hl2 : l.2 == x l.1 with
              | true => exact (beq_iff_eq.1 hl2).symm
              | false =>
                have hne : l.2 ≠ x l.1 := beq_eq_false_iff_ne.1 hl2
                have hl_opp : l = (b.1, !x b.1) :=
                  Prod.ext hbl.symm
                    (by rw [hbl]; cases hx' : x l.1 <;> cases hl' : l.2 <;> simp_all)
                exact absurd (hl_opp ▸ hl) (hbad_emp b)
            · rw [← hz_out l.1 hlIV, hzl]
          -- Flipping `a₀ ∈ I` where `z a₀ = !x a₀` gives `f (update x a₀ (!x a₀)) = false`,
          -- so `(a₀, x a₀) ∈ φ[idx]`, contradicting `z a₀ = !x a₀` and `φ[idx].eval z = true`!
          obtain ⟨a₀, _, hza₀⟩ := hex_flip
          have hsens_a₀ : f (Function.update x a₀.1 (!x a₀.1)) = false := by
            have hne : f (Function.update x a₀.1 (!x a₀.1)) ≠ true :=
              hfx ▸ mem_sensitiveCoords.1 a₀.2
            exact Bool.eq_false_iff.2 hne
          have hunsat_flip : φ[idx].eval (Function.update x a₀.1 (!x a₀.1)) = false := by
            cases h : φ[idx].eval (Function.update x a₀.1 (!x a₀.1)) with
            | false => rfl
            | true =>
              have hft : f (Function.update x a₀.1 (!x a₀.1)) = true := by
                rw [hf _, DNF.eval_eq_true_iff]
                exact ⟨φ[idx], List.getElem_mem idx.isLt, h⟩
              rw [hsens_a₀] at hft; exact Bool.noConfusion hft
          have hmem_a₀ : (a₀.1, x a₀.1) ∈ φ[idx] := by
            by_contra hnot
            have hall : ∀ l ∈ φ[idx], Function.update x a₀.1 (!x a₀.1) l.1 = l.2 := by
              intro l hl
              have hlx : x l.1 = l.2 := (Term.eval_eq_true_iff x φ[idx]).1 hsat_x l hl
              by_cases hla : l.1 = a₀.1
              · have hl_eq : l = (a₀.1, x a₀.1) := Prod.ext hla (by rw [← hlx, hla])
                exact absurd (hl_eq ▸ hl) hnot
              · simp [hla, hlx]
            have htr : φ[idx].eval (Function.update x a₀.1 (!x a₀.1)) = true :=
              (Term.eval_eq_true_iff _ _).2 hall
            rw [hunsat_flip] at htr; exact Bool.noConfusion htr
          have hza₀' : z a₀.1 = x a₀.1 := hsat_lit (a₀.1, x a₀.1) hmem_a₀
          rw [hza₀] at hza₀'
          cases hx' : x a₀.1 <;> simp [hx'] at hza₀'
        · -- `#(badVars idx) = 1`: flipping the unique bad variable satisfies `φ[idx]`
          have hcard1 : #(badVars idx) = 1 := by omega
          obtain ⟨a₀, ha₀_eq⟩ := Finset.card_eq_one.1 hcard1
          have ha₀_mem : a₀ ∈ badVars idx := by rw [ha₀_eq]; exact mem_singleton_self a₀
          have hsat_flip : φ[idx].eval (Function.update x a₀.1 (!x a₀.1)) = true := by
            rw [Term.eval_eq_true_iff]
            intro l hl
            have hzl : z l.1 = l.2 := hsat_lit l hl
            by_cases hla : l.1 = a₀.1
            · rw [hla, Function.update_self]
              by_contra hne
              have hlx : l.2 = x a₀.1 := by
                cases hx' : x a₀.1 <;> cases hl' : l.2 <;> simp_all
              have hlit1 : (a₀.1, !x a₀.1) ∈ φ[idx] := (mem_filter.1 ha₀_mem).2
              have hlit2 : (a₀.1, x a₀.1) ∈ φ[idx] := by
                have : l = (a₀.1, x a₀.1) := Prod.ext hla hlx
                rwa [← this]
              have h1 := hsat_lit _ hlit1
              have h2 := hsat_lit _ hlit2
              rw [h1] at h2
              cases hx' : x a₀.1 <;> simp [hx'] at h2
            · rw [Function.update_of_ne hla]
              by_cases hlIV : l.1 ∈ IV
              · obtain ⟨b, _, hbl⟩ := mem_image.1 hlIV
                by_contra hne
                have hl_opp : l = (b.1, !x b.1) :=
                  Prod.ext hbl.symm
                    (by rw [hbl]; cases hx' : x l.1 <;> cases hl' : l.2 <;> simp_all)
                have hb_bad : b ∈ badVars idx := mem_filter.2 ⟨mem_univ b, hl_opp ▸ hl⟩
                rw [ha₀_eq, mem_singleton] at hb_bad
                exact hla (hbl.symm.trans (congrArg Subtype.val hb_bad))
              · rw [← hz_out l.1 hlIV, hzl]
          have hft : f (Function.update x a₀.1 (!x a₀.1)) = true := by
            rw [hf _, DNF.eval_eq_true_iff]
            exact ⟨φ[idx], List.getElem_mem idx.isLt, hsat_flip⟩
          have hsens_a₀ : f (Function.update x a₀.1 (!x a₀.1)) ≠ true :=
            hfx ▸ mem_sensitiveCoords.1 a₀.2
          exact hsens_a₀ hft
  have hle_ndeg : approxNdegThird (andFunc #I) ≤ approxNdegThird f := by
    rw [← hcomp]
    exact approxNdeg_comp_subst_le (by norm_num) f σ
  have hI_le : #I ≤ 8 * approxNdegThird f ^ 2 :=
    (and_approxNdegThird_lower #I).1.trans (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hle_ndeg 2))
  calc sensitivityAt f x = #S := rfl
    _ ≤ (k + 1) * #I := hS_le_I
    _ ≤ (k + 1) * (8 * approxNdegThird f ^ 2) := Nat.mul_le_mul_left _ hI_le
    _ = 8 * (k + 1) * approxNdegThird f ^ 2 := by ring

/-! ### Lemma `lem:sens-width-lb` (Bafna–Satya–Srinivasan 2016) & Theorem `thm:readk-dnf-main` -/

/-- **Lemma `lem:sens-width-lb`** (Bafna–Satya–Srinivasan 2016): for every minimal read-`k` DNF
formula computing `f`, `β ≤ s₁(f) + (1 + k) * s₀(f)`. -/
theorem dnfMaxWidth_le_sensitivityFor_true_add_mul_false {n k : ℕ}
    {f : BooleanFunction n} {φ : DNF (Fin n)}
    (hf : ∀ x, f x = φ.eval x) (hmin : IsMinimalDNF φ) (hrk : IsReadK k φ) :
    dnfMaxWidth φ ≤ sensitivityFor f true + (1 + k) * sensitivityFor f false := by
  classical
  rcases Nat.eq_zero_or_pos (dnfMaxWidth φ) with hβ0 | hβpos
  · omega
  obtain ⟨idx₀, hidx₀_card⟩ := exists_term_card_termVars_eq_dnfMaxWidth φ hβpos
  obtain ⟨x, hx_sat, hx_uniq⟩ := hmin.2.1 idx₀
  have hfx : f x = true := by
    rw [hf x, DNF.eval_eq_true_iff]
    exact ⟨φ[idx₀], List.getElem_mem idx₀.isLt, hx_sat⟩
  set V := termVars φ[idx₀]
  set S₁ := V.filter fun i => IsSensitiveCoord f x i
  set U := V.filter fun i => ¬ IsSensitiveCoord f x i
  have hV_split : #V = #S₁ + #U := (card_filter_add_card_filter_not _).symm
  have hS₁_le : #S₁ ≤ sensitivityFor f true :=
    (card_le_sensitivityAt fun i hi => (mem_filter.1 hi).2).trans
      (sensitivityAt_le_sensitivityFor hfx)
  -- Since `β ≥ 1`, `φ[idx₀]` is nonempty, so literal-minimality yields `y` with `f y = false`.
  have hT_ne : φ[idx₀] ≠ [] := by
    intro hnil
    have h0 : #(termVars φ[idx₀]) = 0 := by simp [termVars, hnil]
    rw [hidx₀_card] at h0
    omega
  obtain ⟨l₀, hl₀_mem⟩ := List.exists_mem_of_ne_nil φ[idx₀] hT_ne
  obtain ⟨y, _, hy_false⟩ := hmin.2.2 idx₀ l₀ hl₀_mem
  have hfy : f y = false := (hf y).trans hy_false
  have hsens_y : IsSensitiveBlock f x ({i | y i ≠ x i} : Finset (Fin n)) := by
    change f (flipBlock {i | y i ≠ x i} x) ≠ f x
    rw [flipBlock_filter_ne, hfy, hfx]; exact Bool.noConfusion
  obtain ⟨B, _, hBmin⟩ := hsens_y.exists_isMinimalSensitiveBlock_subset
  set z := flipBlock B x
  have hfz : f z = false := by
    have hne : f z ≠ true := hfx ▸ hBmin.1
    exact Bool.eq_false_iff.2 hne
  have hB_sens : ∀ b ∈ B, IsSensitiveCoord f z b := fun b hb => hBmin.isSensitiveCoord_flipBlock hb
  have hB_le : #B ≤ sensitivityFor f false :=
    (card_le_sensitivityAt hB_sens).trans (sensitivityAt_le_sensitivityFor hfz)
  -- For each `i ∈ U`, flipping `i` falsifies `φ[idx₀]`, so some other term `φ[j i]` is satisfied
  have hex_j : ∀ i : U, ∃ j : Fin φ.length,
      j ≠ idx₀ ∧ φ[j].eval (Function.update x i.1 (!x i.1)) = true := by
    intro ⟨i, hiU⟩
    have hiV : i ∈ V := (mem_filter.1 hiU).1
    have hnsens : ¬ IsSensitiveCoord f x i := (mem_filter.1 hiU).2
    have hf_flip : f (Function.update x i (!x i)) = true := by
      have hne : ¬ (f (Function.update x i (!x i)) ≠ f x) := hnsens
      rw [hfx] at hne
      exact not_not.1 hne
    rw [hf _, DNF.eval_eq_true_iff] at hf_flip
    obtain ⟨t, htmem, htsat⟩ := hf_flip
    obtain ⟨j, hjlt, rfl⟩ := List.getElem_of_mem htmem
    have hj_ne : (⟨j, hjlt⟩ : Fin φ.length) ≠ idx₀ := by
      intro heq
      obtain ⟨b, hlit⟩ := mem_termVars_iff.1 hiV
      have hxb : x i = b := (Term.eval_eq_true_iff x φ[idx₀]).1 hx_sat (i, b) hlit
      have hfl : Function.update x i (!x i) i = b :=
        (Term.eval_eq_true_iff _ _).1 (heq ▸ htsat) (i, b) hlit
      simp only [Function.update_self, ← hxb] at hfl
      cases hx' : x i <;> simp [hx'] at hfl
    exact ⟨⟨j, hjlt⟩, hj_ne, htsat⟩
  choose jU hjU_ne hjU_sat using hex_j
  -- Each `φ[jU i]` contains `(i, !x i)` and is satisfied by `x` on all other literals
  have hjU_lit : ∀ i : U, (i.1, !x i.1) ∈ φ[jU i] ∧
      ∀ l ∈ φ[jU i], l.1 ≠ i.1 → x l.1 = l.2 := by
    intro i
    have hsat := (Term.eval_eq_true_iff _ _).1 (hjU_sat i)
    have hother : ∀ l ∈ φ[jU i], l.1 ≠ i.1 → x l.1 = l.2 := fun l hl hne => by
      have := hsat l hl; simpa [hne] using this
    have hunsat : φ[jU i].eval x = false := hx_uniq (jU i) (hjU_ne i)
    have hmem : (i.1, !x i.1) ∈ φ[jU i] := by
      by_contra hnot
      have hall : ∀ l ∈ φ[jU i], x l.1 = l.2 := by
        intro l hl
        by_cases hli : l.1 = i.1
        · have hl2 : l.2 = x i.1 := by
            have := hsat l hl
            simp only [hli, Function.update_self] at this
            have hlne : l.2 ≠ !x i.1 := fun heq => hnot (by
              have : l = (i.1, !x i.1) := Prod.ext hli heq
              rwa [← this])
            exact absurd this.symm hlne
          rw [hli, hl2]
        · exact hother l hl hli
      have htr : φ[jU i].eval x = true := (Term.eval_eq_true_iff _ _).2 hall
      rw [hunsat] at htr; exact Bool.noConfusion htr
    exact ⟨hmem, hother⟩
  -- `jU` is injective on `U`
  have hjU_inj : Function.Injective jU := by
    intro a b hab
    by_contra hne
    have hval_ne : a.1 ≠ b.1 := fun h => hne (Subtype.ext h)
    have hterm : φ[jU a] = φ[jU b] := congrArg (fun idx : Fin φ.length => φ[idx]) hab
    have hlit : (a.1, !x a.1) ∈ φ[jU b] := hterm ▸ (hjU_lit a).1
    have hsat := (Term.eval_eq_true_iff _ _).1 (hjU_sat b) (a.1, !x a.1) hlit
    simp only [Function.update_of_ne hval_ne] at hsat
    cases hx' : x a.1 <;> simp [hx'] at hsat
  -- Partition `U` into `U_in = U ∩ B`, `U_out` (disjoint from `B` and `termVars φ[jU i]` disjoint
  -- from `B`), and `U_hit` (disjoint from `B` and `termVars φ[jU i]` intersects `B`).
  let U_in : Finset U := univ.filter fun i : U => i.1 ∈ B
  let U_out : Finset U := univ.filter fun i : U => i.1 ∉ B ∧ Disjoint B (termVars φ[jU i])
  let U_hit : Finset U := univ.filter fun i : U => i.1 ∉ B ∧ ¬ Disjoint B (termVars φ[jU i])
  have hU_cover : #U ≤ #U_in + #U_out + #U_hit := by
    have hsub : (univ : Finset U) ⊆ U_in ∪ U_out ∪ U_hit := by
      intro i _
      by_cases hiB : i.1 ∈ B
      · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨mem_univ i, hiB⟩))
      · by_cases hdisj : Disjoint B (termVars φ[jU i])
        · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨mem_univ i, hiB, hdisj⟩))
        · exact mem_union_right _ (mem_filter.2 ⟨mem_univ i, hiB, hdisj⟩)
    calc #U = #(univ : Finset U) := by simp
      _ ≤ #(U_in ∪ U_out ∪ U_hit) := card_le_card hsub
      _ ≤ #(U_in ∪ U_out) + #U_hit := card_union_le _ _
      _ ≤ #U_in + #U_out + #U_hit := Nat.add_le_add_right (card_union_le _ _) _
  -- Bound `#U_in + #U_out ≤ s₀(f)` because `B ∪ U_out.image Subtype.val ⊆ sensitiveCoords f z`!
  have hU_in_out_le : #U_in + #U_out ≤ sensitivityFor f false := by
    have hUin_le : #U_in ≤ #B := by
      calc #U_in = #(U_in.image Subtype.val) :=
            (card_image_of_injective _ Subtype.val_injective).symm
        _ ≤ #B := card_le_card fun v hv => by
            obtain ⟨i, hi, rfl⟩ := mem_image.1 hv; exact (mem_filter.1 hi).2
    have hdisj_BU : Disjoint B (U_out.image Subtype.val) := by
      rw [Finset.disjoint_right]
      intro v hv
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hv
      exact (mem_filter.1 hi).2.1
    have hsens_BU : ∀ v ∈ B ∪ U_out.image Subtype.val, IsSensitiveCoord f z v := by
      intro v hv
      rcases mem_union.1 hv with hvB | hvU
      · exact hB_sens v hvB
      · obtain ⟨i, hi, rfl⟩ := mem_image.1 hvU
        obtain ⟨hiB, hdisjB⟩ := (mem_filter.1 hi).2
        have hsat_zflip : φ[jU i].eval (Function.update z i.1 (!z i.1)) = true := by
          rw [Term.eval_eq_true_iff]
          intro l hl
          have hlnotB : l.1 ∉ B :=
            Finset.disjoint_right.1 hdisjB (mem_termVars_iff.2 ⟨l.2, hl⟩)
          by_cases hli : l.1 = i.1
          · rw [hli, Function.update_self]
            have hzi : z i.1 = x i.1 := flipBlock_apply_of_notMem hiB
            rw [hzi]
            have := (Term.eval_eq_true_iff _ _).1 (hjU_sat i) l hl
            simpa [hli] using this
          · rw [Function.update_of_ne hli]
            simp only [z, flipBlock_apply_of_notMem hlnotB]
            exact (hjU_lit i).2 l hl hli
        have hft : f (Function.update z i.1 (!z i.1)) = true := by
          rw [hf _, DNF.eval_eq_true_iff]
          exact ⟨φ[jU i], List.getElem_mem (jU i).isLt, hsat_zflip⟩
        change f (Function.update z i.1 (!z i.1)) ≠ f z
        rw [hft, hfz]; exact Bool.noConfusion
    have hcard_BU : #B + #U_out ≤ sensitivityFor f false := by
      calc #B + #U_out = #B + #(U_out.image Subtype.val) := by
            rw [card_image_of_injective _ Subtype.val_injective]
        _ = #(B ∪ U_out.image Subtype.val) := (card_union_of_disjoint hdisj_BU).symm
        _ ≤ sensitivityAt f z := card_le_sensitivityAt hsens_BU
        _ ≤ sensitivityFor f false := sensitivityAt_le_sensitivityFor hfz
    omega
  -- Bound `#U_hit ≤ k * #B ≤ k * s₀(f)` via injectivity of `jU` and `IsReadK k φ`
  have hU_hit_le : #U_hit ≤ k * sensitivityFor f false := by
    have hsub : U_hit.image jU ⊆
        B.biUnion fun b => univ.filter fun idx : Fin φ.length => b ∈ termVars φ[idx] := by
      intro idx hidx
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hidx
      have hndisj : ¬ Disjoint B (termVars φ[jU i]) := (mem_filter.1 hi).2.2
      obtain ⟨b, hb⟩ := Finset.not_disjoint_iff_nonempty_inter.1 hndisj
      exact mem_biUnion.2 ⟨b, (mem_inter.1 hb).1, mem_filter.2 ⟨mem_univ _, (mem_inter.1 hb).2⟩⟩
    calc #U_hit = #(U_hit.image jU) := (card_image_of_injective _ hjU_inj).symm
      _ ≤ #(B.biUnion fun b => univ.filter fun idx : Fin φ.length => b ∈ termVars φ[idx]) :=
          card_le_card hsub
      _ ≤ ∑ b ∈ B, #(univ.filter fun idx : Fin φ.length => b ∈ termVars φ[idx]) := card_biUnion_le
      _ ≤ #B * k := (sum_le_card_nsmul _ _ k fun b _ => hrk b).trans_eq (smul_eq_mul _ _)
      _ = k * #B := mul_comm _ _
      _ ≤ k * sensitivityFor f false := Nat.mul_le_mul_left k hB_le
  rw [← hidx₀_card]
  have h1k : (1 + k) * sensitivityFor f false =
      sensitivityFor f false + k * sensitivityFor f false := by ring
  omega

/-- **Lemma (Section 3.6, width bound)**: for every minimal read-`k` DNF computing `f`,
`β ≤ 8 * (k + 1) * (N(f)² + (2k + 1) * N(¬f)²)`. -/
theorem dnfMaxWidth_le_approxNdegThird_of_readK_dnf {n k : ℕ}
    {f : BooleanFunction n} {φ : DNF (Fin n)}
    (hf : ∀ x, f x = φ.eval x) (hmin : IsMinimalDNF φ) (hrk : IsReadK k φ) :
    dnfMaxWidth φ ≤
      8 * (k + 1) * (approxNdegThird f ^ 2 + (2 * k + 1) * approxNdegThird (negBool f) ^ 2) := by
  have h1 := dnfMaxWidth_le_sensitivityFor_true_add_mul_false hf hmin hrk
  have hs0 := sensitivityFor_false_le_of_readK_dnf hf hrk
  have hs1 := sensitivityFor_true_le_of_readK_dnf hf hrk
  calc dnfMaxWidth φ ≤ sensitivityFor f true + (1 + k) * sensitivityFor f false := h1
    _ ≤ 8 * (k + 1) * approxNdegThird f ^ 2 +
          (1 + k) * (8 * (2 * k + 1) * approxNdegThird (negBool f) ^ 2) :=
        Nat.add_le_add hs1 (Nat.mul_le_mul_left _ hs0)
    _ = 8 * (k + 1) * (approxNdegThird f ^ 2 +
          (2 * k + 1) * approxNdegThird (negBool f) ^ 2) := by ring

/-- Certificate bounds for any DNF formula `φ` computing `f`: `C¹(f) ≤ β` and `C⁰(f) ≤ α`. -/
theorem certificateComplexityFor_le_of_dnf {n : ℕ} {f : BooleanFunction n} {φ : DNF (Fin n)}
    (hf : ∀ x, f x = φ.eval x) :
    certificateComplexityFor f true ≤ dnfMaxWidth φ ∧
      certificateComplexityFor f false ≤ dnfSize φ := by
  classical
  constructor
  · refine Finset.sup_le fun x hx => ?_
    have hfx : f x = true := (mem_filter.1 hx).2
    rw [hf x, DNF.eval_eq_true_iff] at hfx
    obtain ⟨t, htmem, htsat⟩ := hfx
    have hcert : IsCertificate f x (termVars t) := fun y hy => by
      have hty : t.eval y = true := (term_eval_eq_of_eq_on_termVars hy).trans htsat
      rw [hf y, (DNF.eval_eq_true_iff y φ).2 ⟨t, htmem, hty⟩, (mem_filter.1 hx).2]
    exact (certificateComplexityAt_le hcert).trans (card_termVars_le_dnfMaxWidth φ t htmem)
  · refine Finset.sup_le fun x hx => ?_
    have hfx : f x = false := (mem_filter.1 hx).2
    have hex_lit : ∀ idx : Fin φ.length, ∃ l ∈ φ[idx], x l.1 ≠ l.2 := by
      intro idx
      have hunsat : φ[idx].eval x = false := by
        cases h : φ[idx].eval x with
        | false => rfl
        | true =>
          have hft : f x = true := by
            rw [hf x, DNF.eval_eq_true_iff]
            exact ⟨φ[idx], List.getElem_mem idx.isLt, h⟩
          rw [hfx] at hft; exact Bool.noConfusion hft
      by_contra hall
      push Not at hall
      have htr : φ[idx].eval x = true := (Term.eval_eq_true_iff x φ[idx]).2 hall
      rw [hunsat] at htr; exact Bool.noConfusion htr
    choose lF hlF_mem hlF_ne using hex_lit
    let S : Finset (Fin n) := (univ : Finset (Fin φ.length)).image fun idx => (lF idx).1
    have hcert : IsCertificate f x S := fun y hy => by
      rw [hfx, hf y]
      cases h : φ.eval y with
      | false => rfl
      | true =>
        obtain ⟨t, htmem, htsat⟩ := (DNF.eval_eq_true_iff y φ).1 h
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem htmem
        let idx' : Fin φ.length := ⟨idx, hidx⟩
        have hyl : y (lF idx').1 = (lF idx').2 :=
          (Term.eval_eq_true_iff y _).1 htsat (lF idx') (hlF_mem idx')
        have hyx : y (lF idx').1 = x (lF idx').1 := hy _ (mem_image.2 ⟨idx', mem_univ idx', rfl⟩)
        exact absurd (hyx.symm.trans hyl) (hlF_ne idx')
    calc certificateComplexityAt f x ≤ #S := certificateComplexityAt_le hcert
      _ ≤ #(univ : Finset (Fin φ.length)) := card_image_le
      _ = dnfSize φ := card_fin _

/-- **Theorem `thm:readk-dnf-main`** (`ε = 1/3` explicit form): for every non-constant Boolean
function `f` computed by a minimal read-`k` DNF formula,
`adeg(f) ≤ D(f) ≤ 2048 * k * (k + 1)² * (2k + 1)² * (N(f) * N(¬f))⁶`. -/
theorem readK_dnf_main {n k : ℕ} {f : BooleanFunction n} {φ : DNF (Fin n)}
    (hf : ∀ x, f x = φ.eval x) (hnc : ¬ Function.IsConst f)
    (hmin : IsMinimalDNF φ) (hrk : IsReadK k φ) :
    approxDegree (1 / 3) f ≤
        2048 * k * (k + 1) ^ 2 * (2 * k + 1) ^ 2 *
          (approxNdegThird f * approxNdegThird (negBool f)) ^ 6 ∧
      complexity f ≤
        2048 * k * (k + 1) ^ 2 * (2 * k + 1) ^ 2 *
          (approxNdegThird f * approxNdegThird (negBool f)) ^ 6 := by
  set N1 := approxNdegThird f
  set N0 := approxNdegThird (negBool f)
  have hN1 : 1 ≤ N1 := one_le_approxNdeg_of_not_isConst (by norm_num) (by norm_num) hnc
  have hN0 : 1 ≤ N0 :=
    one_le_approxNdeg_of_not_isConst (by norm_num) (by norm_num) fun hc => hnc fun x y => by
      have := hc x y; simp only [negBool_apply, Bool.not_inj_iff] at this; exact this
  obtain ⟨hC1, hC0⟩ := certificateComplexityFor_le_of_dnf hf
  have hD_le : complexity f ≤ dnfSize φ * dnfMaxWidth φ :=
    (complexity_le_certificateComplexityFor_mul f).trans (Nat.mul_le_mul hC0 hC1)
  have hα := dnfSize_le_eight_mul_readK_mul_width_mul_approxNdegThird_neg_sq hf hnc hmin hrk
  have hβ := dnfMaxWidth_le_approxNdegThird_of_readK_dnf hf hmin hrk
  have hsum_le : N1 ^ 2 + (2 * k + 1) * N0 ^ 2 ≤ 2 * (2 * k + 1) * N1 ^ 2 * N0 ^ 2 := by
    have h1 : 1 ≤ N1 ^ 2 := one_le_pow₀ hN1
    have h2 : 1 ≤ N0 ^ 2 := one_le_pow₀ hN0
    have h3 : N1 ^ 2 ≤ (2 * k + 1) * N1 ^ 2 * N0 ^ 2 := by
      calc N1 ^ 2 = 1 * N1 ^ 2 * 1 := by ring
        _ ≤ (2 * k + 1) * N1 ^ 2 * N0 ^ 2 :=
            Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) h2
    have h4 : (2 * k + 1) * N0 ^ 2 ≤ (2 * k + 1) * N1 ^ 2 * N0 ^ 2 := by
      calc (2 * k + 1) * N0 ^ 2 = (2 * k + 1) * 1 * N0 ^ 2 := by ring
        _ ≤ (2 * k + 1) * N1 ^ 2 * N0 ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1)
    linarith
  have hβ' : dnfMaxWidth φ ≤ 16 * (k + 1) * (2 * k + 1) * N1 ^ 2 * N0 ^ 2 := by
    calc dnfMaxWidth φ ≤ 8 * (k + 1) * (N1 ^ 2 + (2 * k + 1) * N0 ^ 2) := hβ
      _ ≤ 8 * (k + 1) * (2 * (2 * k + 1) * N1 ^ 2 * N0 ^ 2) := Nat.mul_le_mul_left _ hsum_le
      _ = 16 * (k + 1) * (2 * k + 1) * N1 ^ 2 * N0 ^ 2 := by ring
  have hD_bound : complexity f ≤
      2048 * k * (k + 1) ^ 2 * (2 * k + 1) ^ 2 * (N1 * N0) ^ 6 := by
    have hN1_sq : 1 ≤ N1 ^ 2 := one_le_pow₀ hN1
    calc complexity f ≤ dnfSize φ * dnfMaxWidth φ := hD_le
      _ ≤ (8 * k * dnfMaxWidth φ * N0 ^ 2) * dnfMaxWidth φ := Nat.mul_le_mul_right _ hα
      _ = 8 * k * dnfMaxWidth φ ^ 2 * N0 ^ 2 := by ring
      _ ≤ 8 * k * (16 * (k + 1) * (2 * k + 1) * N1 ^ 2 * N0 ^ 2) ^ 2 * N0 ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hβ' 2))
      _ = 2048 * k * (k + 1) ^ 2 * (2 * k + 1) ^ 2 * N1 ^ 4 * N0 ^ 6 := by ring
      _ ≤ 2048 * k * (k + 1) ^ 2 * (2 * k + 1) ^ 2 * (N1 ^ 4 * N1 ^ 2) * N0 ^ 6 := by
          have hmul : N1 ^ 4 ≤ N1 ^ 4 * N1 ^ 2 := Nat.le_mul_of_pos_right _ (by omega)
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hmul)
      _ = 2048 * k * (k + 1) ^ 2 * (2 * k + 1) ^ 2 * (N1 * N0) ^ 6 := by ring
  have hadeg : approxDegree (1 / 3) f ≤ complexity f :=
    approxDegree_le_degree.trans (degree_le_complexity f)
  exact ⟨hadeg.trans hD_bound, hD_bound⟩

/-- **Theorem `thm:readk-dnf-main`** (general `0 < ε < 1`): for every fixed `0 < ε < 1`, there
exists `C > 0` such that every non-constant Boolean function `f` computed by a minimal read-`k`
DNF satisfies `adeg(f) ≤ C * k * (k + 1)² * (2k + 1)² * (N_ε(f) * N_ε(¬f))⁶`. -/
theorem readK_dnf_main_eps {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n k : ℕ} {f : BooleanFunction n} {φ : DNF (Fin n)},
      (∀ x, f x = φ.eval x) → ¬ Function.IsConst f → IsMinimalDNF φ → IsReadK k φ →
      (approxDegree (1 / 3) f : ℝ) ≤
        C * (k : ℝ) * ((k : ℝ) + 1) ^ 2 * (2 * (k : ℝ) + 1) ^ 2 *
          ((approxNdeg ε f : ℝ) * (approxNdeg ε (negBool f) : ℝ)) ^ 6 := by
  obtain ⟨m, _, hamp, _⟩ := exists_amp_const hε0 hε1
  refine ⟨2048 * (m : ℝ) ^ 12, by positivity, fun {n k f φ} hf hnc hmin hrk => ?_⟩
  have h1 := (readK_dnf_main hf hnc hmin hrk).1
  have hN1 : approxNdegThird f ≤ m * approxNdeg ε f := hamp f
  have hN0 : approxNdegThird (negBool f) ≤ m * approxNdeg ε (negBool f) := hamp (negBool f)
  have hprod : approxNdegThird f * approxNdegThird (negBool f) ≤
      m ^ 2 * (approxNdeg ε f * approxNdeg ε (negBool f)) := by
    calc approxNdegThird f * approxNdegThird (negBool f)
        ≤ (m * approxNdeg ε f) * (m * approxNdeg ε (negBool f)) := Nat.mul_le_mul hN1 hN0
      _ = m ^ 2 * (approxNdeg ε f * approxNdeg ε (negBool f)) := by ring
  have hnat : approxDegree (1 / 3) f ≤
      2048 * k * (k + 1) ^ 2 * (2 * k + 1) ^ 2 *
        (m ^ 2 * (approxNdeg ε f * approxNdeg ε (negBool f))) ^ 6 :=
    h1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hprod 6))
  have hR : (approxDegree (1 / 3) f : ℝ) ≤
      2048 * (k : ℝ) * ((k : ℝ) + 1) ^ 2 * (2 * (k : ℝ) + 1) ^ 2 *
        ((m : ℝ) ^ 2 * ((approxNdeg ε f : ℝ) * (approxNdeg ε (negBool f) : ℝ))) ^ 6 := by
    exact_mod_cast hnat
  calc (approxDegree (1 / 3) f : ℝ)
      ≤ 2048 * (k : ℝ) * ((k : ℝ) + 1) ^ 2 * (2 * (k : ℝ) + 1) ^ 2 *
          ((m : ℝ) ^ 2 * ((approxNdeg ε f : ℝ) * (approxNdeg ε (negBool f) : ℝ))) ^ 6 := hR
    _ = 2048 * (m : ℝ) ^ 12 * (k : ℝ) * ((k : ℝ) + 1) ^ 2 * (2 * (k : ℝ) + 1) ^ 2 *
          ((approxNdeg ε f : ℝ) * (approxNdeg ε (negBool f) : ℝ)) ^ 6 := by ring

end Papers.arxiv_2605_23336
