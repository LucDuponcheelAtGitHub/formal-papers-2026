module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constantin Kogler, "The Odlyzko-Poonen
   Conjecture on Irreducibility of Random Polynomials", arXiv:2609.26771,
   https://arxiv.org/abs/2609.26771. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_26771.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Basic

import PaperLib.Algebra.Polynomial.SelfReciprocal
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.RingTheory.PrincipalIdealDomain
import TauCeti.Algebra.Polynomial.Reverse

/-!
# Autocorrelations Modulo Four and Rigidity of Binary Polynomials

This module proves `prop_pairs`, `thm_rigidity`, and `cor_difference_multiset_count` from
Constantin Kogler's *"The Odlyzko--Poonen conjecture on irreducibility of random polynomials"*
(`arXiv:2609.26771v2`).

## Main declarations

* `Papers.arxiv_2609_26771.prop_pairs`: upper bound $2 (3/4)^{\lfloor(e-1)/2\rfloor}$ on
  non-reciprocal pairs $(a, b) \in \mathcal{B}_d \times \mathcal{B}_e$ producing congruent
  modulo-$4$ autocorrelations for $s(ab)$ and $s(ab^*)$.
* `Papers.arxiv_2609_26771.thm_rigidity`: exponential bound $8 (3/4)^{\lfloor(n-1)/4\rfloor}$
  on the probability that $P_n \in \mathcal{P}_n$ admits a non-trivial modulo-$4$ twin
  $Q \in \mathcal{P}_n \setminus \{P_n, P_n^*\}$.
* `Papers.arxiv_2609_26771.diffMultiset`, `Papers.arxiv_2609_26771.diffMultisetFinset`,
  `Papers.arxiv_2609_26771.diffMultisetCount`: difference multisets $A - A$ for
  $A \subseteq \{0, \ldots, n\}$ with $0, n \in A$.
* `Papers.arxiv_2609_26771.diffMultisetCount_bounds`,
  `Papers.arxiv_2609_26771.cor_difference_multiset_count`: finite bounds and asymptotic
  $M_n = 2^{n-2} + O(12^{n/4})$.

## Source correspondence

* `sections/autocorrelations-modulo-four.tex:10-17` (Proposition 2.1): `prop_pairs`.
* `sections/introduction.tex:48-54` (Theorem 1.3 / Equation (1.2)): `thm_rigidity`.
* `sections/autocorrelations-modulo-four.tex:193-202` (Section 2.1 / Corollary 2.2): `diffMultiset`,
  `diffMultisetFinset`, `diffMultisetCount`, `diffMultisetCount_bounds`,
  `cor_difference_multiset_count`.
-/

public section

open Polynomial ProbabilityTheory MeasureTheory
open scoped BigOperators

namespace Papers.arxiv_2609_26771

/-! ### Difference Multisets -/

/-- Difference multiset $A - A$ of a finite subset $A \subseteq \mathbb{N}$. -/
def diffMultiset (A : Finset ℕ) : Multiset ℤ :=
  (A.val.product A.val).map (fun p ↦ (p.1 : ℤ) - (p.2 : ℤ))

/-- Definitional equation for `diffMultiset`. -/
theorem diffMultiset_def (A : Finset ℕ) :
    diffMultiset A = (A.val.product A.val).map (fun p ↦ (p.1 : ℤ) - (p.2 : ℤ)) := by rfl

/-- Difference multiset of the empty set is `0`. -/
@[simp] theorem diffMultiset_empty : diffMultiset ∅ = 0 := by rfl

/-- Difference multiset of a singleton `{a}` is `{0}`. -/
@[simp] theorem diffMultiset_singleton (a : ℕ) : diffMultiset {a} = {0} := by
  rw [diffMultiset_def, Finset.singleton_val]
  change (({a} : Multiset ℕ) ×ˢ ({a} : Multiset ℕ)).map (fun p ↦ (p.1 : ℤ) - (p.2 : ℤ)) = {0}
  rw [Multiset.product_singleton, Multiset.map_singleton, sub_self]

/-- Membership characterization for `diffMultiset`. -/
@[simp] theorem mem_diffMultiset_iff {A : Finset ℕ} {z : ℤ} :
    z ∈ diffMultiset A ↔ ∃ a ∈ A, ∃ b ∈ A, (a : ℤ) - (b : ℤ) = z := by
  rw [diffMultiset_def, Multiset.mem_map]
  exact ⟨fun ⟨p, h, e⟩ ↦ let hp := Multiset.mem_product.mp h; ⟨p.1, hp.1, p.2, hp.2, e⟩,
    fun ⟨a, ha, b, hb, e⟩ ↦ ⟨(a, b), Multiset.mem_product.mpr ⟨ha, hb⟩, e⟩⟩

/-- Multiplicity of `z : ℤ` in `diffMultiset A`. -/
theorem count_diffMultiset (A : Finset ℕ) (z : ℤ) :
    (diffMultiset A).count z = ((A ×ˢ A).filter (fun p ↦ (p.1 : ℤ) - (p.2 : ℤ) = z)).card := by
  rw [diffMultiset_def, Multiset.count_eq_card_filter_eq, Multiset.filter_map, Multiset.card_map,
    Finset.card_def, Finset.filter_val]; congr 2; ext p; simp [eq_comm]

/-- Finset of distinct difference multisets $A - A$ for $A \subseteq \{0, \ldots, n\}$ with
$0, n \in A$. -/
def diffMultisetFinset (n : ℕ) : Finset (Multiset ℤ) :=
  ((Finset.range (n + 1)).powerset.filter (fun A ↦ 0 ∈ A ∧ n ∈ A)).image diffMultiset

/-- Definitional equation for `diffMultisetFinset`. -/
theorem diffMultisetFinset_def (n : ℕ) : diffMultisetFinset n =
    ((Finset.range (n + 1)).powerset.filter fun A ↦ 0 ∈ A ∧ n ∈ A).image diffMultiset := by rfl

/-- Membership characterization for `diffMultisetFinset`. -/
@[simp] theorem mem_diffMultisetFinset_iff {n : ℕ} {M : Multiset ℤ} : M ∈ diffMultisetFinset n ↔
    ∃ A ⊆ Finset.range (n + 1), 0 ∈ A ∧ n ∈ A ∧ diffMultiset A = M := by
  simp [diffMultisetFinset_def, and_assoc]

/-- At `n = 0`, `diffMultisetFinset 0` is the singleton `{{0}}`. -/
@[simp] theorem diffMultisetFinset_zero : diffMultisetFinset 0 = {{0}} := by
  ext M; rw [mem_diffMultisetFinset_iff, Finset.mem_singleton]
  refine ⟨fun ⟨A, hs, h0, _, hM⟩ ↦ hM ▸ (show A = {0} from Finset.ext fun x ↦ ⟨fun hx ↦ by
    have := Finset.mem_range.mp (hs hx); simp [show x = 0 by omega], fun hx ↦ by simp_all⟩) ▸
    diffMultiset_singleton 0, fun h ↦ h ▸ ⟨{0}, by simp⟩⟩

/-- Number $M_n$ of distinct difference multisets $A - A$ for $A \subseteq \{0, \ldots, n\}$
with $0, n \in A$. -/
def diffMultisetCount (n : ℕ) : ℕ := (diffMultisetFinset n).card

/-- Definitional equation for `diffMultisetCount`. -/
theorem diffMultisetCount_def (n : ℕ) :
    diffMultisetCount n = (diffMultisetFinset n).card := by rfl

/-- At `n = 0`, `diffMultisetCount 0 = 1`. -/
@[simp] theorem diffMultisetCount_zero : diffMultisetCount 0 = 1 := by
  rw [diffMultisetCount_def, diffMultisetFinset_zero, Finset.card_singleton]

/-- At `n = 1`, `diffMultisetCount 1 = 1`. -/
@[simp] theorem diffMultisetCount_one : diffMultisetCount 1 = 1 := by
  rw [diffMultisetCount_def, Finset.card_eq_one]; refine ⟨diffMultiset {0, 1},
    Finset.eq_singleton_iff_unique_mem.mpr ⟨mem_diffMultisetFinset_iff.mpr ⟨{0, 1},
      by decide, by decide, by decide, rfl⟩, fun M hM ↦ ?_⟩⟩
  rcases mem_diffMultisetFinset_iff.mp hM with ⟨A, hs, h0, h1, rfl⟩; congr 1; ext x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun hx ↦ by have := Finset.mem_range.mp (hs hx); omega,
    by rintro (rfl | rfl) <;> assumption⟩

/-! ### Binary Polynomial Helpers and Parameterization -/

private abbrev BVec (m : ℕ) := Fin m → ZMod 2
private abbrev HVec (n : ℕ) := Fin ((n - 1) / 2) → ZMod 2
private lemma zmod2_or (x : ZMod 2) : x = 0 ∨ x = 1 := by fin_cases x <;> [left; right] <;> rfl
private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by fin_cases x <;> rfl
private lemma zmod2_neg (x : ZMod 2) : -x = x := by fin_cases x <;> rfl
private lemma zmod2_mul_one {x y : ZMod 2} : x * y = 1 ↔ x = 1 ∧ y = 1 := by revert x y; decide
private def midF (n : ℕ) : Finset (ZMod 2) := if Even n then Finset.univ else {0}
private lemma card_midF (n : ℕ) : (midF n).card = 2 ^ (if Even n then 1 else 0) := by
  rw [midF]; split_ifs <;> simp [ZMod.card]
private lemma half_mid {n : ℕ} (hn : 1 ≤ n) : 2 * ((n - 1) / 2) + (if Even n then 1 else 0) =
    n - 1 := by simp only [Nat.even_iff]; split_ifs <;> omega
private noncomputable def bc (n : ℕ) (c x : HVec n) (m : ZMod 2) (k : ℕ) : ZMod 2 :=
  if k = 0 ∨ k = n then 1 else if _ : 1 ≤ k ∧ k ≤ (n - 1) / 2 then x ⟨k - 1, by omega⟩
  else if _ : n - (n - 1) / 2 ≤ k ∧ k < n then
    x ⟨n - k - 1, by omega⟩ + c ⟨n - k - 1, by omega⟩ else if Even n ∧ k = n / 2 then m else 0
private noncomputable def bp (n : ℕ) (c x : HVec n) (m : ZMod 2) : (ZMod 2)[X] :=
  ∑ k ∈ Finset.range (n + 1), C (bc n c x m k) * X ^ k
private lemma c_bp (n : ℕ) (c x : HVec n) (m : ZMod 2) (k : ℕ) :
    (bp n c x m).coeff k = if k ≤ n then bc n c x m k else 0 := by
  simp [bp, Finset.sum_ite_eq]
private lemma c_bp_lo {n : ℕ} (c x : HVec n) (m : ZMod 2) (i : Fin ((n - 1) / 2)) :
    (bp n c x m).coeff (i.1 + 1) = x i := by
  have := i.2; rw [c_bp, ite_eq_left (by omega), bc, ite_eq_right (by omega),
    dite_eq_left ⟨by omega, by omega⟩]; congr 1
private lemma c_bp_hi {n : ℕ} (c x : HVec n) (m : ZMod 2) (i : Fin ((n - 1) / 2)) :
    (bp n c x m).coeff (n - (i.1 + 1)) = x i + c i := by
  have := i.2; rw [c_bp, ite_eq_left (by omega), bc, ite_eq_right (by omega), dite_eq_right
    (by omega), dite_eq_left ⟨by omega, by omega⟩]; congr 2 <;> exact Fin.ext (by dsimp; omega)
private lemma bp_deg (n : ℕ) (c x : HVec n) (m : ZMod 2) : (bp n c x m).natDegree = n :=
  le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun _ hk ↦ by
    rw [c_bp, ite_eq_right (by omega)]) (le_natDegree_of_ne_zero (by simp [c_bp, bc]))
private lemma bp_mem {n : ℕ} (hn : 1 ≤ n) (c x : HVec n) (m : ZMod 2) :
    bp n c x m ∈ binPolyFinset n := by
  rw [mem_binPolyFinset_iff hn]
  exact ⟨bp_deg n c x m, by rw [Monic, leadingCoeff, bp_deg]; simp [c_bp, bc], by simp [c_bp, bc]⟩
private def binC (n : ℕ) (f : (ZMod 2)[X]) (i : Fin ((n - 1) / 2)) : ZMod 2 :=
  f.coeff (i.1 + 1) + f.coeff (n - (i.1 + 1))
private def binX (n : ℕ) (f : (ZMod 2)[X]) (i : Fin ((n - 1) / 2)) : ZMod 2 := f.coeff (i.1 + 1)
private def binMid (n : ℕ) (f : (ZMod 2)[X]) : ZMod 2 := if Even n then f.coeff (n / 2) else 0
private lemma bp_ext {n : ℕ} (hn : 1 ≤ n) {f : (ZMod 2)[X]} (hf : f ∈ binPolyFinset n) :
    bp n (binC n f) (binX n f) (binMid n f) = f ∧ binMid n f ∈ midF n := by
  refine ⟨?_, by rw [midF, binMid]; split_ifs <;> simp⟩
  rw [mem_binPolyFinset_iff hn] at hf; rcases hf with ⟨hdeg, hmon, hc0⟩; ext k; rw [c_bp]
  split_ifs with hkn
  · simp only [bc, Nat.even_iff]; split_ifs with h0n h1 h2 hev
    · rcases h0n with rfl | rfl; exacts [hc0.symm, by rw [← hdeg]; exact hmon.leadingCoeff.symm]
    · dsimp [binX]; congr 1; omega
    · simp only [binX, binC, show n - (n - k - 1 + 1) = k by omega]
      rw [← add_assoc, zmod2_add_self, zero_add]
    · simp only [binMid, Nat.even_iff, hev.1, ↓reduceIte, hev.2]
    · exfalso; omega
  · exact (coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < k)).symm
private lemma c_bp_rev {n : ℕ} (hn : 1 ≤ n) (c x : HVec n) (m : ZMod 2) (i : Fin ((n - 1) / 2)) :
    (bp n c x m + (bp n c x m).reverse).coeff (i.1 + 1) = c i := by
  have := i.2; rw [coeff_add, coeff_reverse, bp_deg, revAt_le (by omega), c_bp_lo, c_bp_hi,
    ← add_assoc, zmod2_add_self, zero_add]
private lemma bp_ne_rev {n : ℕ} (hn : 1 ≤ n) (c x : HVec n) (m : ZMod 2) :
    bp n c x m ≠ (bp n c x m).reverse ↔ c ≠ 0 := by
  refine ⟨fun hne hc ↦ hne ?_, fun hc heq ↦ hc (funext fun i ↦ ?_)⟩
  · subst hc; ext k; by_cases hkn : k ≤ n
    · rw [coeff_reverse, bp_deg, revAt_le hkn, c_bp, c_bp, ite_eq_left hkn,
        ite_eq_left (Nat.sub_le _ _)]; simp only [bc, Nat.even_iff]
      split_ifs <;> try (first | rfl | (exfalso; omega))
      all_goals simp only [Pi.zero_apply, add_zero]; first | done | (congr 1; ext; dsimp; omega)
    · rw [coeff_reverse, bp_deg, revAt_eq_self_of_lt (not_le.mp hkn), c_bp, ite_eq_right hkn]
  · have hi := c_bp_rev hn c x m i; rw [← heq, coeff_add, zmod2_add_self] at hi; exact hi.symm
private lemma bp_upd (n : ℕ) (c x : HVec n) (m : ZMod 2) (i₀ : Fin ((n - 1) / 2)) :
    bp n c (Function.update x i₀ (x i₀ + 1)) m =
      bp n c x m + X ^ (i₀.1 + 1) + X ^ (n - (i₀.1 + 1)) := by
  have := i₀.2; ext k; rw [coeff_add, coeff_add, coeff_X_pow, coeff_X_pow]
  by_cases hk1 : k = i₀.1 + 1
  · subst hk1; rw [c_bp_lo, c_bp_lo, Function.update_self, ite_eq_left rfl,
      ite_eq_right (by omega), add_zero]
  by_cases hk2 : k = n - (i₀.1 + 1)
  · subst hk2; rw [c_bp_hi, c_bp_hi, Function.update_self, ite_eq_right hk1, ite_eq_left rfl,
      add_zero]; ring
  rw [ite_eq_right hk1, ite_eq_right hk2, add_zero, add_zero, c_bp, c_bp]; split_ifs with hkn
  · simp only [bc]; split_ifs <;> try rfl
    all_goals rw [Function.update_of_ne fun h ↦ by have := congrArg Fin.val h; dsimp at *; omega]
  · rfl
private lemma bp_upd_rev {n : ℕ} (hn : 1 ≤ n) (c x : HVec n) (m : ZMod 2)
    (i₀ : Fin ((n - 1) / 2)) : (bp n c (Function.update x i₀ (x i₀ + 1)) m).reverse =
      (bp n c x m).reverse + X ^ (i₀.1 + 1) + X ^ (n - (i₀.1 + 1)) := by
  have := i₀.2; rw [reverse, bp_deg, bp_upd n, reflect_add, reflect_add,
    show (bp n c x m).reflect n = (bp n c x m).reverse by rw [reverse, bp_deg],
    reflect_monomial, revAt_le (by omega), reflect_monomial, revAt_le (Nat.sub_le _ _),
    show n - (n - (i₀.1 + 1)) = i₀.1 + 1 by omega]; ring
private def lamT {m : ℕ} (r : (ZMod 2)[X]) (c : BVec m) (k : Fin m) : ZMod 2 :=
  ∑ l : Fin (k.1 + 1), r.coeff (k.1 - l.1) * c ⟨l.1, lt_of_lt_of_le l.2 k.2⟩
private lemma c_mul_bp_rev {e : ℕ} (he : 1 ≤ e) (r : (ZMod 2)[X]) (c x : HVec e) (m : ZMod 2)
    (k : Fin ((e - 1) / 2)) : (r * (bp e c x m + (bp e c x m).reverse)).coeff (k.1 + 1) =
      lamT r c k := by
  have h0 : (bp e c x m + (bp e c x m).reverse).coeff 0 = 0 := by
    simp [coeff_reverse, bp_deg, c_bp, bc, zmod2_add_self]
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ r.coeff i *
      (bp e c x m + (bp e c x m).reverse).coeff j), Finset.sum_range_succ, Nat.sub_self, h0,
    mul_zero, add_zero, ← Finset.sum_range_reflect _ (k.1 + 1), ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun l _ ↦ ?_; have hk := k.2; have hl := l.2
  rw [show k.1 + 1 - 1 - l.1 = k.1 - l.1 by omega, show k.1 + 1 - (k.1 - l.1) = l.1 + 1 by omega,
    c_bp_rev he c x m ⟨l.1, lt_of_lt_of_le hl hk⟩]

private lemma card_zeros_le : ∀ (m : ℕ) (D : BVec m → BVec m) (lam : BVec m),
    (∀ x i j, j < i → D (Function.update x i (x i + 1)) j = D x j) →
    (∀ x i, D (Function.update x i (x i + 1)) i = D x i + lam i) →
    ((Finset.univ : Finset (BVec m)).filter fun x ↦ ∀ i : Fin m, D x i = 0).card ≤
      ∏ i : Fin m, (if lam i = 1 then 1 else 2)
  | 0, _, _, _, _ => by simp
  | m + 1, D, lam, hno, hflip => by
    let D' : BVec m → BVec m := fun y i ↦ D (Fin.snoc y 0) i.castSucc
    have hsn (y : BVec m) : Fin.snoc (α := fun _ ↦ ZMod 2) y 1 =
        Function.update (Fin.snoc (α := fun _ ↦ ZMod 2) y 0) (Fin.last m) (0 + 1) :=
      funext <| Fin.lastCases (by simp) fun j ↦ by simp [(Fin.castSucc_lt_last j).ne]
    have hup (y : BVec m) i v : Fin.snoc (α := fun _ ↦ ZMod 2) (Function.update y i v) 0 =
        Function.update (Fin.snoc (α := fun _ ↦ ZMod 2) y 0) i.castSucc v := funext <|
      Fin.lastCases (by simp [(Fin.castSucc_lt_last i).ne']) fun j ↦ by
        by_cases hji : j = i <;> simp [Function.update, hji]
    have hD'_eq y z (i : Fin m) : D (Fin.snoc y z) i.castSucc = D' y i := by
      rcases zmod2_or z with rfl | rfl <;> [rfl; simpa [hsn, Fin.snoc_last] using
        hno (Fin.snoc y 0) (Fin.last m) i.castSucc i.castSucc_lt_last]
    have hD'_no y i j (hij : j < i) : D' (Function.update y i (y i + 1)) j = D' y j := by
      dsimp [D']; rw [hup]; simpa [Fin.snoc_castSucc] using
        hno (Fin.snoc y 0) i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hij)
    have hD'_flip y i : D' (Function.update y i (y i + 1)) i = D' y i + lam i.castSucc := by
      dsimp [D']; rw [hup]; simpa [Fin.snoc_castSucc] using hflip (Fin.snoc y 0) i.castSucc
    let fib (y : BVec m) := Finset.univ.filter fun z ↦ D (Fin.snoc y z) (Fin.last m) = 0
    have hbij : ((Finset.univ : Finset (BVec (m + 1))).filter fun x ↦ ∀ i, D x i = 0).card =
        (((Finset.univ : Finset (BVec m)).filter fun y ↦ ∀ i, D' y i = 0).sigma fib).card :=
      Finset.card_bij (fun x _ ↦ ⟨Fin.init x, x (Fin.last m)⟩) (fun x hx ↦ let hx' :=
        (Finset.mem_filter.mp hx).2; Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fun i ↦ by rw [← hD'_eq _ _ i, Fin.snoc_init_self]; exact hx' _⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Fin.snoc_init_self]; exact hx' _⟩⟩)
      (fun x₁ _ x₂ _ heq ↦ by
        have h1 : Fin.init x₁ = Fin.init x₂ := congrArg Sigma.fst heq
        rw [← Fin.snoc_init_self x₁, ← Fin.snoc_init_self x₂, h1,
          show x₁ (Fin.last m) = x₂ (Fin.last m) by simpa using congrArg Sigma.snd heq])
      (fun ⟨y, z⟩ hyz ↦ by
        rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_filter] at hyz
        exact ⟨Fin.snoc y z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lastCases hyz.2.2
          fun j ↦ (hD'_eq y z j).symm ▸ hyz.1.2 j⟩, Sigma.ext (by simp) (by simp)⟩)
    have hfib_le (y : BVec m) : (fib y).card ≤ if lam (Fin.last m) = 1 then 1 else 2 := by
      by_cases h1 : lam (Fin.last m) = 1
      · rw [ite_eq_left h1]; refine Finset.card_le_one.mpr fun z₁ hz₁ z₂ hz₂ ↦ ?_
        have h0 := hflip (Fin.snoc y 0) (Fin.last m); rw [Fin.snoc_last, ← hsn, h1] at h0
        rw [Finset.mem_filter] at hz₁ hz₂; have h10 : (1 : ZMod 2) ≠ 0 := by decide
        rcases zmod2_or z₁ with rfl | rfl <;> rcases zmod2_or z₂ with rfl | rfl <;> first
          | rfl | exact absurd (by simpa [hz₁.2, hz₂.2] using h0.symm) h10
      · rw [ite_eq_right h1]; exact (Finset.card_le_univ _).trans_eq (ZMod.card 2)
    rw [hbij, Finset.card_sigma, Fin.prod_univ_castSucc]
    exact ((Finset.sum_le_sum fun y _ ↦ hfib_le y).trans_eq (by rw [Finset.sum_const,
      smul_eq_mul])).trans (Nat.mul_le_mul_right _ (card_zeros_le m D' _ hD'_no hD'_flip))

private lemma sum_lam_eq {m j : ℕ} (hjm : j ≤ m) {r : (ZMod 2)[X]}
    (hr0 : ∀ s < j, r.coeff s = 0) (hrj : r.coeff j = 1) :
    (∑ c : BVec m, ∏ i : Fin m, (if lamT r c i = 1 then 1 else 2)) = 4 ^ j * 3 ^ (m - j) := by
  let joinC : BVec (m - j) × BVec j → BVec m :=
    fun p i ↦ if hi : i.1 < m - j then p.1 ⟨i.1, hi⟩ else p.2 ⟨i.1 - (m - j), by omega⟩
  have hjoin_inj : Function.Injective joinC := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq; refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    · simpa [joinC, dite_eq_left i.2] using congrFun heq ⟨i.1, by omega⟩
    · have h := congrFun heq ⟨m - j + i.1, by omega⟩; dsimp [joinC] at h
      rw [dite_eq_right (by omega), dite_eq_right (by omega), show (⟨m - j + i.1 - (m - j),
        by omega⟩ : Fin j) = i from Fin.ext (by dsimp; omega)] at h; exact h
  let eC := Equiv.ofBijective joinC ((Fintype.bijective_iff_injective_and_card joinC).mpr
    ⟨hjoin_inj, by simp [Nat.sub_add_cancel hjm, ← pow_add]⟩)
  let phi (c₁ : BVec (m - j)) (t : Fin (m - j)) : ZMod 2 :=
    c₁ t + ∑ l : Fin t.1, r.coeff (j + t.1 - l.1) * c₁ ⟨l.1, lt_trans l.2 t.2⟩
  have hphi_inj : Function.Injective phi := fun a b heq ↦ funext fun ⟨k, hk⟩ ↦ by
    induction k using Nat.strong_induction_on with | ind k ih =>
      have hpk := congrFun heq ⟨k, hk⟩; dsimp [phi] at hpk
      rw [Finset.sum_congr rfl fun l _ ↦ by rw [ih l.1 l.2 (lt_trans l.2 hk)]] at hpk
      exact add_right_cancel hpk
  let eP := Equiv.ofBijective phi (Finite.injective_iff_bijective.mp hphi_inj)
  have hlam_low (c : BVec m) (i : Fin j) : lamT r c ⟨i.1, lt_of_lt_of_le i.2 hjm⟩ = 0 :=
    Finset.sum_eq_zero fun l _ ↦ by dsimp; rw [hr0 _ (by have := i.2; omega), zero_mul]
  have hlam_high c₁ c₂ (t : Fin (m - j)) :
      lamT r (joinC (c₁, c₂)) ⟨j + t.1, by omega⟩ = phi c₁ t := by
    dsimp only [lamT]; let g : Fin (t.1 + 1 + j) → ZMod 2 := fun l ↦
      r.coeff (j + t.1 - l.1) * joinC (c₁, c₂) ⟨l.1, by have := l.2; omega⟩
    rw [Fintype.sum_equiv (finCongr (by omega : j + t.1 + 1 = t.1 + 1 + j)) (fun l ↦
        r.coeff (j + t.1 - l.1) * joinC (c₁, c₂) ⟨l.1, by have := l.2; omega⟩) g (fun _ ↦ rfl),
      Fin.sum_univ_add]
    have htail : (∑ l : Fin j, g (Fin.natAdd (t.1 + 1) l)) = 0 := Finset.sum_eq_zero fun l _ ↦ by
      simp only [g, Fin.val_natAdd]; rw [hr0 _ (by omega), zero_mul]
    rw [htail, add_zero, Fin.sum_univ_castSucc, add_comm,
      show g (Fin.castAdd j (Fin.last t.1)) = c₁ t by simp [g, joinC, hrj, t.2]]
    exact congrArg (c₁ t + ·)
      (Finset.sum_congr rfl fun l _ ↦ by simp [g, joinC, dite_eq_left (lt_trans l.2 t.2)])
  have hprod_split c₁ c₂ : (∏ i : Fin m, (if lamT r (joinC (c₁, c₂)) i = 1 then 1 else 2)) =
      2 ^ j * ∏ t : Fin (m - j), (if phi c₁ t = 1 then 1 else 2) := by
    let f : Fin (j + (m - j)) → ℕ := fun i ↦
      if lamT r (joinC (c₁, c₂)) ⟨i.1, by have := i.2; omega⟩ = 1 then 1 else 2
    rw [Fintype.prod_equiv (finCongr (Nat.add_sub_of_le hjm).symm) (fun i : Fin m ↦
        if lamT r (joinC (c₁, c₂)) i = 1 then 1 else 2) f (fun _ ↦ rfl), Fin.prod_univ_add,
      Finset.prod_congr rfl (fun (i : Fin j) _ ↦ show f (Fin.castAdd _ i) = 2 from by
        simp only [f, Fin.val_castAdd, hlam_low]; decide), Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    exact congrArg (2 ^ j * ·)
      (Finset.prod_congr rfl fun t _ ↦ by dsimp [f, Fin.natAdd]; rw [hlam_high])
  rw [← Fintype.sum_equiv eC _ (fun c ↦ ∏ i, if lamT r c i = 1 then 1 else 2) (fun _ ↦ rfl),
    Fintype.sum_prod_type]
  simp_rw [show ∀ p, eC p = joinC p from fun _ ↦ rfl, hprod_split, Finset.sum_const,
    Finset.card_univ, Fintype.card_fun, ZMod.card 2, Fintype.card_fin, smul_eq_mul,
    ← Finset.mul_sum, show ∀ c₁, phi c₁ = eP c₁ from fun _ ↦ rfl]
  rw [Fintype.sum_equiv eP _ (fun y ↦ ∏ t, if y t = 1 then 1 else 2) (fun _ ↦ rfl),
    ← Fintype.prod_sum (fun (_ : Fin (m - j)) (v : ZMod 2) ↦ if v = 1 then (1 : ℕ) else 2),
    show (∑ v : ZMod 2, (if v = 1 then (1 : ℕ) else 2)) = 3 by decide, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← mul_assoc,
    show 2 ^ j * 2 ^ j = 4 ^ j by rw [← mul_pow]; norm_num]

private lemma cmr_of {n r : ℕ} (hn : 1 ≤ n) {P : ℤ[X]} (hP : P ∈ polySet n) (hr1 : 1 ≤ r)
    (hrn : r ≤ n) : (P * P.reverse).coeff r = P.coeff r + P.coeff (n - r) +
      ∑ j ∈ Finset.range (r - 1), P.coeff (j + 1) * P.coeff (n - r + (j + 1)) := by
  have hdeg := natDegree_of_mem_polySet hn hP; have hc0 := coeff_zero_of_mem_polySet hn hP
  have hcn : P.coeff n = 1 := by rw [← hdeg]; exact (monic_of_mem_polySet hn hP).leadingCoeff
  have hrev (j : ℕ) (hj : j ≤ r) : P.reverse.coeff (r - j) = P.coeff (n - r + j) := by
    rw [coeff_reverse, hdeg, revAt_le (by omega)]; congr 1; omega
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ P.coeff i *
      P.reverse.coeff j), Nat.succ_eq_add_one, show r + 1 = (r - 1) + 1 + 1 by omega,
    Finset.sum_range_succ, Finset.sum_range_succ', show (r - 1) + 1 = r by omega, hrev r le_rfl,
    hrev 0 (Nat.zero_le r), Nat.add_zero, Nat.sub_add_cancel hrn, hc0, one_mul, hcn, mul_one]
  rw [Finset.sum_congr rfl fun j hj ↦ congrArg (P.coeff (j + 1) * ·)
    (hrev (j + 1) (by rw [Finset.mem_range] at hj; omega))]; ring
private lemma lift_add1 {f f' : (ZMod 2)[X]} {s : ℕ} (hs : f'.coeff s = f.coeff s + 1) :
    (modTwoLift f').coeff s = 1 - (modTwoLift f).coeff s := by
  rw [coeff_modTwoLift, coeff_modTwoLift, hs]
  rcases zmod2_or (f.coeff s) with h | h <;> simp [h, show (1 : ZMod 2) + 1 = 0 from rfl]
private lemma c_mul_X0 {a : (ZMod 2)[X]} {d m s : ℕ} (hadeg : a.natDegree = d)
    (hs : s < m ∨ m + d < s) : (a * X ^ m).coeff s = 0 := by
  rw [coeff_mul_X_pow']; split_ifs; exacts [coeff_eq_zero_of_natDegree_lt (by omega), rfl]
private lemma lift_mul_add {d e k : ℕ} (hd : 1 ≤ d) (hk1 : 1 ≤ k) (hkm : 2 * k < e)
    {a b b' : (ZMod 2)[X]} (ha : a ∈ binPolySet d) (hb' : b' = b + X ^ k + X ^ (e - k)) :
    (∀ s < k, (modTwoLift (a * b')).coeff s = (modTwoLift (a * b)).coeff s) ∧
    (∀ s, d + e - k < s → (modTwoLift (a * b')).coeff s = (modTwoLift (a * b)).coeff s) ∧
    (modTwoLift (a * b')).coeff k = 1 - (modTwoLift (a * b)).coeff k ∧
    (modTwoLift (a * b')).coeff (d + e - k) = 1 - (modTwoLift (a * b)).coeff (d + e - k) := by
  have hadeg := natDegree_of_mem_binPolySet hd ha; have hac0 := coeff_zero_of_mem_binPolySet hd ha
  have hacd : a.coeff d = 1 := by rw [← hadeg]; exact (monic_of_mem_binPolySet hd ha).leadingCoeff
  have hc s : (a * b').coeff s = (a * b).coeff s + (a * X ^ k).coeff s +
      (a * X ^ (e - k)).coeff s := by rw [hb', mul_add, mul_add, coeff_add, coeff_add]
  have hc0 s (h1 : s < k ∨ k + d < s) (h2 : s < e - k ∨ e - k + d < s) :
      (modTwoLift (a * b')).coeff s = (modTwoLift (a * b)).coeff s := by
    simp only [coeff_modTwoLift, hc, c_mul_X0 hadeg h1, c_mul_X0 hadeg h2, add_zero]
  refine ⟨fun s hs ↦ hc0 s (Or.inl hs) (Or.inl (by omega)),
    fun s hs ↦ hc0 s (Or.inr (by omega)) (Or.inr (by omega)),
    lift_add1 (by rw [hc, coeff_mul_X_pow', ite_eq_left le_rfl, Nat.sub_self, hac0,
      c_mul_X0 hadeg (Or.inl (by omega)), add_zero]),
    lift_add1 (by rw [hc, c_mul_X0 hadeg (Or.inr (by omega)), coeff_mul_X_pow',
      ite_eq_left (by omega), show d + e - k - (e - k) = d by omega, hacd, add_zero])⟩
private lemma lift_mul_mem {d e : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e) {a b : (ZMod 2)[X]}
    (ha : a ∈ binPolySet d) (hb : b ∈ binPolySet e) : modTwoLift (a * b) ∈ polySet (d + e) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hamon := monic_of_mem_binPolySet hd ha; have hbmon := monic_of_mem_binPolySet he hb
  rw [modTwoLift_mem_polySet_iff (by omega), mem_binPolySet_iff (by omega)]
  refine ⟨by rw [hamon.natDegree_mul hbmon, natDegree_of_mem_binPolySet hd ha,
    natDegree_of_mem_binPolySet he hb], hamon.mul hbmon, by rw [coeff_zero_eq_eval_zero, eval_mul,
    ← coeff_zero_eq_eval_zero, ← coeff_zero_eq_eval_zero, coeff_zero_of_mem_binPolySet hd ha,
    coeff_zero_of_mem_binPolySet he hb, mul_one]⟩
private lemma lift_c2 (f : (ZMod 2)[X]) (k : ℕ) :
    (((modTwoLift f).coeff k : ℤ) : ZMod 2) = f.coeff k := by
  change (Int.castRingHom (ZMod 2)) ((modTwoLift f).coeff k) = f.coeff k
  rw [← coeff_map, ← modTwoReduce_apply, modTwoReduce_modTwoLift]
private lemma lift_rev_c2 {n k : ℕ} (hkn : k ≤ n) {f : (ZMod 2)[X]} (hdeg : f.natDegree = n) :
    (((modTwoLift f).coeff (n - k) : ℤ) : ZMod 2) = f.reverse.coeff k := by
  rw [show (modTwoLift f).coeff (n - k) = (modTwoLift f).reverse.coeff k by
    rw [coeff_reverse, natDegree_modTwoLift, hdeg, revAt_le hkn], modTwoLift_reverse, lift_c2]
private lemma cmr_lt {n k r : ℕ} (hn : 1 ≤ n) (hr1 : 1 ≤ r) (hrk : r < k) (hkn : k ≤ n)
    (hrn : r ≤ n) {P P' : ℤ[X]} (hP : P ∈ polySet n) (hP' : P' ∈ polySet n)
    (hlo : ∀ s < k, P'.coeff s = P.coeff s) (hhi : ∀ s, n - k < s → P'.coeff s = P.coeff s) :
    (P' * P'.reverse).coeff r = (P * P.reverse).coeff r := by
  rw [cmr_of hn hP' hr1 hrn, cmr_of hn hP hr1 hrn, hlo r hrk, hhi (n - r) (by omega)]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun u hu ↦ by
    rw [Finset.mem_range] at hu; rw [hlo (u + 1) (by omega), hhi (n - r + (u + 1)) (by omega)])
private lemma cmr_eq {n k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n) {P P' : ℤ[X]}
    (hP : P ∈ polySet n) (hP' : P' ∈ polySet n) (hlo : ∀ s < k, P'.coeff s = P.coeff s)
    (hhi : ∀ s, n - k < s → P'.coeff s = P.coeff s) (hfk : P'.coeff k = 1 - P.coeff k)
    (hfnk : P'.coeff (n - k) = 1 - P.coeff (n - k)) : (P' * P'.reverse).coeff k =
      (P * P.reverse).coeff k + (2 - 2 * P.coeff k - 2 * P.coeff (n - k)) := by
  rw [cmr_of hn hP' hk1 hkn, cmr_of hn hP hk1 hkn, hfk, hfnk]
  rw [Finset.sum_congr rfl fun u hu ↦ congrArg₂ (· * ·)
    (hlo _ (by rw [Finset.mem_range] at hu; omega))
    (hhi _ (by rw [Finset.mem_range] at hu; omega))]; ring

private lemma goodB_le {d e : ℕ} (hd : 1 ≤ d) (hde : d ≤ e) {a : (ZMod 2)[X]}
    (ha_set : a ∈ binPolySet d) {k₀ : Fin ((d - 1) / 2)}
    (hk₀_lt : ∀ s < k₀.1 + 1, (a + a.reverse).coeff s = 0)
    (hk₀_eq : (a + a.reverse).coeff (k₀.1 + 1) = 1) : ((binPolyFinset e).filter fun b ↦
      modFourReduce (modTwoLift (a * b) * (modTwoLift (a * b)).reverse) = modFourReduce
        (modTwoLift (a * b.reverse) * (modTwoLift (a * b.reverse)).reverse)).card ≤
    (midF e).card * (4 ^ (k₀.1 + 1) * 3 ^ ((e - 1) / 2 - (k₀.1 + 1))) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; have he : 1 ≤ e := le_trans hd hde
  let m := (e - 1) / 2; let L (u : (ZMod 2)[X]) := modTwoLift (a * u)
  let diffK (b : (ZMod 2)[X]) (k : ℕ) : ℤ :=
    (L b * (L b).reverse).coeff k - (L b.reverse * (L b.reverse).reverse).coeff k
  let D (c : BVec m) (mid : ZMod 2) (x : BVec m) (i : Fin m) : ZMod 2 :=
    ((diffK (bp e c x mid) (i.1 + 1) / 2 : ℤ) : ZMod 2)
  have hD_flip c mid x (i₀ : Fin m) : (∀ j < i₀, D c mid (Function.update x i₀ (x i₀ + 1)) j =
      D c mid x j) ∧ D c mid (Function.update x i₀ (x i₀ + 1)) i₀ = D c mid x i₀ +
      lamT (a + a.reverse) c i₀ := by
    let b := bp e c x mid; let b' := bp e c (Function.update x i₀ (x i₀ + 1)) mid
    have hmem {u} (hu : u ∈ binPolySet e) := lift_mul_mem hd he ha_set hu
    have hdeg {u} (hu : u ∈ binPolySet e) : (a * u).natDegree = d + e := by
      rw [(monic_of_mem_binPolySet hd ha_set).natDegree_mul (monic_of_mem_binPolySet he hu),
        natDegree_of_mem_binPolySet hd ha_set, natDegree_of_mem_binPolySet he hu]
    have memB (y) : bp e c y mid ∈ binPolySet e :=
      (binPolySet_def e).symm ▸ Finset.mem_coe.mpr (bp_mem he c y mid)
    have hbr := reverse_mem_binPolySet he (memB x)
    have hbr' := reverse_mem_binPolySet he (memB (Function.update x i₀ (x i₀ + 1)))
    let k := i₀.1 + 1; have hkm : 2 * k < e := by have := i₀.2; omega
    have hPf := lift_mul_add hd (Nat.succ_pos _) hkm ha_set (bp_upd e c x mid i₀)
    have hQf := lift_mul_add hd (Nat.succ_pos _) hkm ha_set (bp_upd_rev he c x mid i₀)
    refine ⟨fun j hj ↦ ?_, ?_⟩
    · have := j.2; dsimp only [D, diffK, L]
      rw [cmr_lt (by omega) (Nat.succ_pos _) (Nat.succ_lt_succ hj) (by omega) (by omega)
        (hmem (memB x)) (hmem (memB _)) hPf.1 hPf.2.1, cmr_lt (by omega) (Nat.succ_pos _)
        (Nat.succ_lt_succ hj) (by omega) (by omega) (hmem hbr) (hmem hbr') hQf.1 hQf.2.1]
    · have hdiff : diffK b' k = diffK b k + 2 * (-(L b).coeff k - (L b).coeff (d + e - k) +
          (L b.reverse).coeff k + (L b.reverse).coeff (d + e - k)) := by
        dsimp only [diffK, L]; rw [cmr_eq (by omega) (Nat.succ_pos _) (by omega) (hmem (memB x))
          (hmem (memB _)) hPf.1 hPf.2.1 hPf.2.2.1 hPf.2.2.2, cmr_eq (by omega) (Nat.succ_pos _)
          (by omega) (hmem hbr) (hmem hbr') hQf.1 hQf.2.1 hQf.2.2.1 hQf.2.2.2]; ring
      dsimp only [D]; rw [hdiff, Int.add_mul_ediv_left _ _ (by norm_num), Int.cast_add]; congr 1
      dsimp only [L]; rw [Int.cast_add, Int.cast_add, Int.cast_sub, Int.cast_neg,
        lift_c2 (a * b) k, lift_rev_c2 (by omega) (hdeg (memB x)), lift_c2 (a * b.reverse) k,
        lift_rev_c2 (by omega) (hdeg hbr), reverse_mul_of_domain, reverse_mul_of_domain,
        reverse_reverse_of_mem_binPolySet he (memB x), zmod2_neg, sub_eq_add_neg, zmod2_neg,
        ← c_mul_bp_rev he (a + a.reverse) c x mid i₀, show (a + a.reverse) * (b + b.reverse) =
          a * b + a.reverse * b.reverse + a * b.reverse + a.reverse * b by ring,
        coeff_add, coeff_add, coeff_add]
  let filt := ((Finset.univ : Finset (BVec m)) ×ˢ ((Finset.univ : Finset (BVec m)) ×ˢ
    midF e)).filter fun p ↦ ∀ i : Fin m, D p.1 p.2.2 p.2.1 i = 0
  have hcard_le : ((binPolyFinset e).filter fun b ↦ modFourReduce (L b * (L b).reverse) =
      modFourReduce (L b.reverse * (L b.reverse).reverse)).card ≤ filt.card :=
    Finset.card_le_card_of_injOn (fun b ↦ (binC e b, binX e b, binMid e b)) (fun b hb ↦ by
      rw [Finset.mem_coe, Finset.mem_filter] at hb; obtain ⟨hb_eq, hmid⟩ := bp_ext he hb.1
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_product.mpr ⟨Finset.mem_univ _, hmid⟩⟩, fun i ↦ ?_⟩)
      have h4 := congrArg (fun f : (ZMod 4)[X] ↦ f.coeff (i.1 + 1)) hb.2
      rw [modFourReduce_apply, modFourReduce_apply, coeff_map, coeff_map] at h4
      rcases (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp (show (diffK b (i.1 + 1) : ZMod 4) = 0 by
        dsimp only [diffK, L]; rw [Int.cast_sub, sub_eq_zero]; exact h4) with ⟨t, ht⟩
      dsimp only [D]; rw [hb_eq, ht, show ((4 : ℕ) : ℤ) * t / 2 = 2 * t by omega,
        Int.cast_mul, show ((2 : ℤ) : ZMod 2) = 0 from rfl, zero_mul]) (fun b₁ hb₁ b₂ hb₂ heq ↦ by
      rw [Finset.mem_coe, Finset.mem_filter] at hb₁ hb₂; simp only [Prod.mk.injEq] at heq
      rw [← (bp_ext he hb₁.1).1, ← (bp_ext he hb₂.1).1, heq.1, heq.2.1, heq.2.2])
  refine hcard_le.trans (le_trans ?_ (congrArg ((midF e).card * ·)
    (sum_lam_eq (by have := k₀.2; omega) hk₀_lt hk₀_eq)).le)
  rw [show filt.card = ∑ mid ∈ midF e, ∑ c : BVec m,
      ((Finset.univ : Finset (BVec m)).filter fun x ↦ ∀ i : Fin m, D c mid x i = 0).card by
    simp only [Finset.card_filter, filt, Finset.sum_product]
    exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm,
    ← smul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun mid _ ↦ Finset.sum_le_sum fun c _ ↦ card_zeros_le m (D c mid) _
    (fun x i ↦ (hD_flip c mid x i).1) (fun x i ↦ (hD_flip c mid x i).2)

/-- Proposition 2.1: for `1 ≤ d ≤ e` and independent uniform
`a ∈ binPolySet d`, `b ∈ binPolySet e`, the probability that `a ≠ a.reverse` and
`modTwoLift (a * b)` and `modTwoLift (a * b.reverse)` have congruent modulo-4 reciprocal
products is at most `2 * (3 / 4) ^ ((e - 1) / 2)`. -/
theorem prop_pairs {d e : ℕ} (hd : 1 ≤ d) (hde : d ≤ e) :
    ((ProbabilityTheory.uniformOn (binPolySet d)).prod
      (ProbabilityTheory.uniformOn (binPolySet e))).real
      {ab | ab.1 ≠ ab.1.reverse ∧
        modFourReduce (modTwoLift (ab.1 * ab.2) * (modTwoLift (ab.1 * ab.2)).reverse) =
        modFourReduce (modTwoLift (ab.1 * ab.2.reverse) *
          (modTwoLift (ab.1 * ab.2.reverse)).reverse)} ≤
      2 * (3 / 4 : ℝ) ^ ((e - 1) / 2) := by
  have he : 1 ≤ e := le_trans hd hde; rw [uniformOn_binPolySet_prod_real hd he]
  let m4 (P : ℤ[X]) := modFourReduce (P * P.reverse)
  let S := ((binPolyFinset d) ×ˢ (binPolyFinset e)).filter fun ab ↦ ab.1 ≠ ab.1.reverse ∧
    m4 (modTwoLift (ab.1 * ab.2)) = m4 (modTwoLift (ab.1 * ab.2.reverse))
  change (S.card : ℝ) / ((2 : ℝ) ^ (d - 1) * (2 : ℝ) ^ (e - 1)) ≤ 2 * (3 / 4 : ℝ) ^ ((e - 1) / 2)
  let h := (d - 1) / 2; let m := (e - 1) / 2
  let goodB (a : (ZMod 2)[X]) := (binPolyFinset e).filter fun b ↦
    m4 (modTwoLift (a * b)) = m4 (modTwoLift (a * b.reverse))
  let nonRecA := (binPolyFinset d).filter (fun a ↦ a ≠ a.reverse)
  have hS_card : S.card = ∑ a ∈ nonRecA, (goodB a).card := by
    rw [Finset.card_filter, Finset.sum_product, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ ↦ by
      by_cases ha : a ≠ a.reverse <;> [simp [goodB, ha]; simp [ha]]
  have hC_ne a (ha : a ∈ nonRecA) : binC d a ≠ 0 := fun hc ↦ (Finset.mem_filter.mp ha).2 (by
    obtain ⟨ha_eq, _⟩ := bp_ext hd (Finset.mem_filter.mp ha).1
    by_contra h0; exact (bp_ne_rev hd _ _ _).mp (ha_eq.symm ▸ h0) hc)
  by_cases hh0 : h = 0
  · have hnon : nonRecA = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun a ha ↦
      hC_ne a ha (funext fun i ↦ Fin.elim0 (hh0 ▸ i))
    rw [hS_card, hnon, Finset.sum_empty, Nat.cast_zero, zero_div]; positivity
  have hh_pos : 0 < h := Nat.pos_of_ne_zero hh0
  have hhasDiff a (ha : a ∈ nonRecA) : ∃ k : ℕ, ∃ _ : k < h, binC d a ⟨k, ‹_›⟩ ≠ 0 := by
    by_contra hn; push Not at hn; exact hC_ne a ha (funext fun i ↦ hn _ i.2)
  let aMap (a : (ZMod 2)[X]) : Fin h := if ha : ∃ k : ℕ, ∃ _ : k < h, binC d a ⟨k, ‹_›⟩ ≠ 0
    then ⟨Nat.find ha, (Nat.find_spec ha).1⟩ else ⟨0, hh_pos⟩
  have haMap_prop a (ha : a ∈ nonRecA) : (∀ s < (aMap a).1 + 1, (a + a.reverse).coeff s = 0) ∧
      (a + a.reverse).coeff ((aMap a).1 + 1) = 1 ∧
      (∀ i : Fin h, i.1 < (aMap a).1 → binC d a i = 0) ∧ binC d a (aMap a) = 1 := by
    have hex := hhasDiff a ha; rw [show aMap a = ⟨Nat.find hex, _⟩ from dite_eq_left hex]
    obtain ⟨hdeg, hmon, hc0⟩ := (mem_binPolyFinset_iff hd).mp (Finset.mem_filter.mp ha).1
    have hci (i : Fin h) : (a + a.reverse).coeff (i.1 + 1) = binC d a i := by
      have := i.2; rw [coeff_add, coeff_reverse, hdeg, revAt_le (by omega)]; rfl
    have hmin (i : Fin h) (hi : i.1 < Nat.find hex) : binC d a i = 0 :=
      Classical.byContradiction fun hne ↦ Nat.find_min hex hi ⟨i.2, hne⟩
    have hsp := (zmod2_or (binC d a ⟨Nat.find hex, _⟩)).resolve_left (Nat.find_spec hex).2
    refine ⟨fun s hs ↦ ?_, by rw [hci, hsp], hmin, hsp⟩
    rcases Nat.eq_zero_or_pos s with rfl | hs0
    · rw [coeff_add, coeff_reverse, hdeg, revAt_le (Nat.zero_le d), Nat.sub_zero, hc0,
        show a.coeff d = 1 by rw [← hdeg]; exact hmon.leadingCoeff, zmod2_add_self]
    · rw [← Nat.sub_add_cancel hs0, hci ⟨s - 1, by have := (Nat.find_spec hex).1; omega⟩]
      exact hmin _ (by dsimp at hs ⊢; omega)
  have hfib_card (k₀ : Fin h) :
      (nonRecA.filter fun a ↦ aMap a = k₀).card ≤ 2 ^ (d - 1 - (k₀.1 + 1)) := by
    let tgt := (Finset.univ : Finset (BVec (h - (k₀.1 + 1)))) ×ˢ
      ((Finset.univ : Finset (BVec h)) ×ˢ midF d)
    rw [← show tgt.card = 2 ^ (d - 1 - (k₀.1 + 1)) from by
      simp only [tgt, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        ZMod.card 2, card_midF, ← pow_add]; have := half_mid hd; have := k₀.2; congr 1; omega]
    refine Finset.card_le_card_of_injOn (fun a ↦ (fun t : Fin (h - (k₀.1 + 1)) ↦
      binC d a ⟨k₀.1 + 1 + t.1, by omega⟩, binX d a, binMid d a)) (fun a ha ↦ by
      rw [Finset.mem_coe, Finset.mem_filter] at ha
      simp [tgt, (bp_ext hd (Finset.mem_filter.mp ha.1).1).2]) (fun a₁ ha₁ a₂ ha₂ heq ↦ by
      rw [Finset.mem_coe, Finset.mem_filter] at ha₁ ha₂
      have hp₁ := ha₁.2 ▸ haMap_prop a₁ ha₁.1; have hp₂ := ha₂.2 ▸ haMap_prop a₂ ha₂.1
      have h1 := (bp_ext hd (Finset.mem_filter.mp ha₁.1).1).1
      have h2 := (bp_ext hd (Finset.mem_filter.mp ha₂.1).1).1
      have hc : binC d a₁ = binC d a₂ := funext fun i ↦ by
        rcases lt_trichotomy i.1 k₀.1 with hlt | heq_i | hgt
        · rw [hp₁.2.2.1 i hlt, hp₂.2.2.1 i hlt]
        · rw [Fin.ext heq_i, hp₁.2.2.2, hp₂.2.2.2]
        · have ht := congrFun (congrArg Prod.fst heq) ⟨i.1 - (k₀.1 + 1), by omega⟩
          dsimp at ht; rwa [show (⟨k₀.1 + 1 + (i.1 - (k₀.1 + 1)), by omega⟩ : Fin h) = i from
            Fin.ext (by dsimp; omega)] at ht
      have hx : binX d a₁ = binX d a₂ := congrArg (fun p ↦ p.2.1) heq
      have hm : binMid d a₁ = binMid d a₂ := congrArg (fun p ↦ p.2.2) heq
      rw [← h1, ← h2, hc, hx, hm])
  have hS_le_real : (S.card : ℝ) ≤ ∑ k₀ : Fin h, (2 : ℝ) ^ (d - 1 - (k₀.1 + 1)) *
      (((midF e).card : ℝ) * ((4 : ℝ) ^ (k₀.1 + 1) * (3 : ℝ) ^ (m - (k₀.1 + 1)))) := by
    norm_cast; rw [hS_card, ← Finset.sum_fiberwise_of_maps_to (s := nonRecA)
      (t := (Finset.univ : Finset (Fin h))) (g := aMap) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_le_sum fun k₀ _ ↦ ((Finset.sum_le_sum (g := fun _ ↦ (midF e).card *
        (4 ^ (k₀.1 + 1) * 3 ^ (m - (k₀.1 + 1)))) fun a ha ↦ by
      rw [Finset.mem_filter] at ha; have hp := ha.2 ▸ haMap_prop a ha.1
      exact goodB_le hd hde ((binPolySet_def d).symm ▸ Finset.mem_coe.mpr
        (Finset.mem_filter.mp ha.1).1) hp.1 hp.2.1).trans_eq (by simp)).trans
      (Nat.mul_le_mul_right _ (hfib_card k₀))
  have he_pow : (2 : ℝ) ^ (e - 1) = ((midF e).card : ℝ) * (4 : ℝ) ^ m := by
    rw [card_midF, show (4 : ℝ) ^ m = (2 : ℝ) ^ (2 * m) by rw [pow_mul]; norm_num,
      Nat.cast_pow, Nat.cast_ofNat, ← pow_add, add_comm, half_mid he]
  have hterm (k₀ : Fin h) : (2 : ℝ) ^ (d - 1 - (k₀.1 + 1)) * (((midF e).card : ℝ) *
      ((4 : ℝ) ^ (k₀.1 + 1) * (3 : ℝ) ^ (m - (k₀.1 + 1)))) /
      ((2 : ℝ) ^ (d - 1) * (2 : ℝ) ^ (e - 1)) = (3 / 4 : ℝ) ^ m * (2 / 3 : ℝ) ^ (k₀.1 + 1) := by
    have := k₀.2; have hhm : h ≤ m := Nat.div_le_div_right (Nat.sub_le_sub_right hde 1)
    have : (0 : ℝ) < ((midF e).card : ℝ) := by rw [card_midF]; positivity
    have hpow (c : ℝ) u (hu : k₀.1 + 1 ≤ u) : c ^ u = c ^ (u - (k₀.1 + 1)) * c ^ (k₀.1 + 1) :=
      by rw [← pow_add, Nat.sub_add_cancel hu]
    rw [he_pow, div_pow, div_pow, hpow 2 (d - 1) (by omega), hpow 3 m (by omega),
      hpow 4 m (by omega), show (4 : ℝ) ^ (k₀.1 + 1) = (2 * 2) ^ (k₀.1 + 1) by norm_num, mul_pow]
    field_simp
  have hgeom : ∑ k : Fin h, (2 / 3 : ℝ) ^ (k.1 + 1) ≤ 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ (2 / 3 : ℝ) ^ (j + 1)), show ∑ j ∈ Finset.range h,
      (2 / 3 : ℝ) ^ (j + 1) = 2 * (1 - (2 / 3 : ℝ) ^ h) from by
      induction h with | zero => simp | succ h ih => rw [Finset.sum_range_succ, ih]; ring]
    linarith [show (0 : ℝ) ≤ (2 / 3 : ℝ) ^ h by positivity]
  refine (div_le_div_of_nonneg_right hS_le_real (by positivity)).trans ?_
  rw [div_eq_mul_inv, Finset.sum_mul]; simp_rw [← div_eq_mul_inv, hterm, ← Finset.mul_sum]
  linarith [mul_le_mul_of_nonneg_left hgeom (by positivity : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ m)]

private lemma monic_zmod2 {f : (ZMod 2)[X]} (hf : f ≠ 0) : f.Monic :=
  (zmod2_or f.leadingCoeff).resolve_left (leadingCoeff_ne_zero.mpr hf)
private lemma natDeg_rev_c0 {R : Type*} [Semiring R] {f : R[X]} (hf : f.coeff 0 ≠ 0) :
    f.reverse.natDegree = f.natDegree := le_antisymm (natDegree_reflect_le_of_natDegree_le le_rfl)
  (le_natDegree_of_ne_zero (by rwa [reverse, coeff_reflect_self]))
private lemma rev_rev_c0 {R : Type*} [Semiring R] {f : R[X]} (hf : f.coeff 0 ≠ 0) :
    f.reverse.reverse = f := by rw [reverse, natDeg_rev_c0 hf, reverse, reflect_reflect]
private lemma factor_props {n : ℕ} (hn : 1 ≤ n) {F u v : (ZMod 2)[X]} (hF : F ∈ binPolySet n)
    (heq : F = u * v) : u ≠ 0 ∧ v ≠ 0 ∧ u.Monic ∧ v.Monic ∧ u.coeff 0 = 1 ∧ v.coeff 0 = 1 ∧
      u.natDegree + v.natDegree = n := by
  have hFm := monic_of_mem_binPolySet hn hF
  have hu0 : u ≠ 0 := fun h ↦ hFm.ne_zero (by rw [heq, h, zero_mul])
  have hv0 : v ≠ 0 := fun h ↦ hFm.ne_zero (by rw [heq, h, mul_zero])
  have hum := monic_zmod2 hu0; have hvm := monic_zmod2 hv0
  have hc := zmod2_mul_one.mp (by
    rw [← mul_coeff_zero, ← heq, coeff_zero_of_mem_binPolySet hn hF])
  exact ⟨hu0, hv0, hum, hvm, hc.1, hc.2,
    by rw [← hum.natDegree_mul hvm, ← heq, natDegree_of_mem_binPolySet hn hF]⟩
private lemma geom34_le (a b : ℕ) :
    ∑ k ∈ Finset.Icc a b, (3 / 4 : ℝ) ^ k ≤ 4 * (3 / 4 : ℝ) ^ a := by
  by_cases hab : a ≤ b
  · have hid : ∑ i ∈ Finset.Icc a b, (3 / 4 : ℝ) ^ i = 4 * (3 / 4 : ℝ) ^ a -
        4 * (3 / 4 : ℝ) ^ (b + 1) := by
      induction b, hab using Nat.le_induction with
      | base => simp; ring
      | succ k _ ih =>
        rw [show Finset.Icc a (k + 1) = insert (k + 1) (Finset.Icc a k) from Finset.ext fun x ↦
          by simp; omega, Finset.sum_insert (by simp), ih]; ring
    rw [hid]; linarith [show (0 : ℝ) ≤ (3 / 4 : ℝ) ^ (b + 1) by positivity]
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity

/-- Main rigidity theorem (Theorem 1.3 / Equation (1.2)): for `1 ≤ n`, the proportion of
polynomials `P ∈ polySet n` admitting a distinct non-reciprocal partner `Q ∈ polySet n`
with `modFourReduce (Q * Q.reverse) = modFourReduce (P * P.reverse)` is at most
`8 * (3 / 4) ^ ((n - 1) / 4)`. -/
theorem thm_rigidity {n : ℕ} (hn : 1 ≤ n) :
    (ProbabilityTheory.uniformOn (polySet n)).real
      {P | ∃ Q ∈ polySet n, Q ≠ P ∧ Q ≠ P.reverse ∧
        modFourReduce (Q * Q.reverse) = modFourReduce (P * P.reverse)} ≤
      8 * (3 / 4 : ℝ) ^ ((n - 1) / 4) := by classical
  rw [uniformOn_polySet_real hn]; let m4 (P : ℤ[X]) := modFourReduce (P * P.reverse)
  let S := (polyFinset n).filter fun P ↦ ∃ Q ∈ polySet n, Q ≠ P ∧ Q ≠ P.reverse ∧ m4 Q = m4 P
  let goodPairs (d e : ℕ) := ((binPolyFinset d) ×ˢ (binPolyFinset e)).filter fun ab ↦
    ab.1 ≠ ab.1.reverse ∧ m4 (modTwoLift (ab.1 * ab.2)) = m4 (modTwoLift (ab.1 * ab.2.reverse))
  let tgt := (Finset.Icc ((n + 1) / 2) (n - 1)).biUnion fun e ↦
    (goodPairs (n - e) e).image fun xy ↦ modTwoLift (xy.1 * xy.2)
  have hsub : S ⊆ tgt := by
    intro P hPmem; rcases Finset.mem_filter.mp hPmem with ⟨hP0, Q, hQ, hQP, hQPrev, h4⟩
    have hP : P ∈ polySet n := (polySet_def n).symm ▸ Finset.mem_coe.mpr hP0
    let F := modTwoReduce P; let G := modTwoReduce Q; have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let a₀ : (ZMod 2)[X] := EuclideanDomain.gcd F G
    have haF : a₀ ∣ F := EuclideanDomain.gcd_dvd_left F G
    have haG : a₀ ∣ G := EuclideanDomain.gcd_dvd_right F G
    rcases haF with ⟨b₀, hb₀_eq⟩; rcases haG with ⟨t₀, ht₀_eq⟩
    obtain ⟨ha₀_ne, hb₀_ne, ha₀_mon, hb₀_mon, ha₀_c0, hb₀_c0, hdeg_sum⟩ :=
      factor_props hn (modTwoReduce_mem_binPolySet hn hP) hb₀_eq
    obtain ⟨_, ht₀_ne, _, ht₀_mon, _, ht₀_c0, hdeg_sum'⟩ :=
      factor_props hn (modTwoReduce_mem_binPolySet hn hQ) ht₀_eq
    have hcop : IsCoprime b₀ t₀ := ⟨EuclideanDomain.gcdA F G, EuclideanDomain.gcdB F G,
      mul_left_cancel₀ ha₀_ne (by
        have h := EuclideanDomain.gcd_eq_gcd_ab F G; change a₀ = _ at h
        rw [hb₀_eq, ht₀_eq] at h ⊢; linear_combination -h)⟩
    have h2 : F * F.reverse = G * G.reverse := by
      rw [← modTwoReduce_reverse (monic_of_mem_polySet hn hP),
        ← modTwoReduce_reverse (monic_of_mem_polySet hn hQ), ← map_mul, ← map_mul]
      let ψ := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)
      simpa only [m4, modFourReduce_apply, modTwoReduce_apply, map_map, RingHom.ext_int
        (ψ.comp _) (Int.castRingHom (ZMod 2))] using congrArg (map ψ) h4.symm
    have hbt : b₀ * b₀.reverse = t₀ * t₀.reverse := mul_left_cancel₀ (mul_ne_zero ha₀_ne
      (mt reverse_eq_zero.mp ha₀_ne)) (by
      rw [hb₀_eq, ht₀_eq, reverse_mul_of_domain, reverse_mul_of_domain] at h2
      linear_combination h2)
    have ht₀_eq_rev : t₀ = b₀.reverse := by
      rcases hcop.dvd_of_dvd_mul_left ⟨b₀.reverse, hbt.symm⟩ with ⟨k, hk⟩
      have hk_ne : k ≠ 0 := fun h ↦ ht₀_ne (reverse_eq_zero.mp ((h ▸ hk).trans (mul_zero _)))
      have hk_mon := monic_zmod2 hk_ne; have h1 := hk.symm ▸ hb₀_mon.natDegree_mul hk_mon
      rw [natDeg_rev_c0 (by simp [ht₀_c0])] at h1; rw [hk_mon.natDegree_eq_zero.mp (by omega),
        mul_one] at hk; rw [← rev_rev_c0 (f := t₀) (by simp [ht₀_c0]), hk]
    have hP_lift : P = modTwoLift (a₀ * b₀) := by
      rw [← hb₀_eq]; exact (modTwoLift_modTwoReduce_of_mem_polySet hn hP).symm
    have hQ_lift : Q = modTwoLift (a₀ * b₀.reverse) := by
      rw [← ht₀_eq_rev, ← ht₀_eq]; exact (modTwoLift_modTwoReduce_of_mem_polySet hn hQ).symm
    have ha₀_pos : 1 ≤ a₀.natDegree := by
      by_contra h0; have ha1 : a₀ = 1 := ha₀_mon.natDegree_eq_zero.mp (by omega)
      exact hQPrev (by rw [hQ_lift, hP_lift, ha1, one_mul, one_mul, modTwoLift_reverse])
    have hb₀_pos : 1 ≤ b₀.natDegree := by_contra fun h0 ↦ hQP (by
      rw [hQ_lift, hP_lift, hb₀_mon.natDegree_eq_zero.mp (by omega)]; simp [reverse])
    have ha₀_nrev : a₀ ≠ a₀.reverse := fun h ↦
      hQPrev (by rw [hQ_lift, hP_lift, modTwoLift_reverse, reverse_mul_of_domain, ← h])
    have hb₀_nrev : b₀ ≠ b₀.reverse := fun h ↦ hQP (by rw [hQ_lift, hP_lift, ← h])
    have hpack {u v : (ZMod 2)[X]} (hum : u.Monic) (hvm : v.Monic) (huc : u.coeff 0 = 1)
        (hvc : v.coeff 0 = 1) (hu1 : 1 ≤ u.natDegree) (huv : u.natDegree ≤ v.natDegree)
        (hsum : u.natDegree + v.natDegree = n) (hun : u ≠ u.reverse)
        (hPuv : modTwoLift (u * v) = P)
        (h4uv : m4 (modTwoLift (u * v)) = m4 (modTwoLift (u * v.reverse))) : P ∈ tgt := by
      refine Finset.mem_biUnion.mpr ⟨v.natDegree, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        Finset.mem_image.mpr ⟨(u, v), ?_, hPuv⟩⟩
      rw [Finset.mem_filter, Finset.mem_product]; dsimp only
      rw [← Finset.mem_coe, ← Finset.mem_coe, ← binPolySet_def, ← binPolySet_def,
        mem_binPolySet_iff (by omega), mem_binPolySet_iff (by omega)]
      exact ⟨⟨⟨by omega, hum, huc⟩, ⟨rfl, hvm, hvc⟩⟩, hun, h4uv⟩
    rcases le_or_gt a₀.natDegree b₀.natDegree with hle | hlt
    · exact hpack ha₀_mon hb₀_mon ha₀_c0 hb₀_c0 ha₀_pos hle hdeg_sum ha₀_nrev hP_lift.symm
        (by rw [← hP_lift, ← hQ_lift, h4])
    · refine hpack hb₀_mon ha₀_mon hb₀_c0 ha₀_c0 hb₀_pos hlt.le (by omega) hb₀_nrev
        (by rw [mul_comm, ← hP_lift]) ?_
      rw [show modTwoLift (b₀ * a₀) = P by rw [mul_comm, ← hP_lift], show modTwoLift
        (b₀ * a₀.reverse) = Q.reverse by rw [hQ_lift, modTwoLift_reverse, reverse_mul_of_domain,
          rev_rev_c0 (by simp [hb₀_c0]), mul_comm]]
      simp only [m4, reverse_reverse_of_mem_polySet hn hQ, mul_comm Q.reverse Q, h4]
  change (S.card : ℝ) / (2 : ℝ) ^ (n - 1) ≤ 8 * (3 / 4 : ℝ) ^ ((n - 1) / 4)
  by_cases hn1 : n = 1
  · subst hn1; dsimp only [tgt] at hsub; rw [Finset.Icc_eq_empty (by omega),
      Finset.biUnion_empty, Finset.subset_empty] at hsub; simp [hsub]
  have hn2 : 2 ≤ n := by omega
  have hS_real_card : (S.card : ℝ) ≤ ∑ e ∈ Finset.Icc ((n + 1) / 2) (n - 1),
      ((goodPairs (n - e) e).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
      (Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le))
  have hS_real : (S.card : ℝ) / (2 : ℝ) ^ (n - 1) ≤
      ∑ e ∈ Finset.Icc ((n + 1) / 2) (n - 1), (3 / 4 : ℝ) ^ ((e - 1) / 2) := by
    refine (div_le_div_of_nonneg_right hS_real_card (by positivity)).trans ?_
    rw [div_eq_mul_inv, Finset.sum_mul]; simp_rw [← div_eq_mul_inv]
    refine Finset.sum_le_sum fun e he ↦ ?_; rw [Finset.mem_Icc] at he
    have hd1 : 1 ≤ n - e := (by omega); have hpp := prop_pairs hd1 (by omega : n - e ≤ e)
    rw [uniformOn_binPolySet_prod_real hd1 (by omega)] at hpp
    have hpow : (2 : ℝ) ^ (n - 1) = 2 * ((2 : ℝ) ^ (n - e - 1) * (2 : ℝ) ^ (e - 1)) := by
      rw [← pow_add, ← pow_succ']; congr 1; omega
    change ((goodPairs (n - e) e).card : ℝ) / ((2 : ℝ) ^ (n - e - 1) * (2 : ℝ) ^ (e - 1)) ≤
      2 * (3 / 4 : ℝ) ^ ((e - 1) / 2) at hpp; rw [hpow, div_mul_eq_div_div_swap]; linarith
  have hfib : (∑ e ∈ Finset.Icc ((n + 1) / 2) (n - 1), (3 / 4 : ℝ) ^ ((e - 1) / 2)) ≤
      ∑ k ∈ Finset.Icc ((n - 1) / 4) ((n - 1) / 2), 2 * (3 / 4 : ℝ) ^ k := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.Icc ((n + 1) / 2) (n - 1))
      (t := Finset.Icc ((n - 1) / 4) ((n - 1) / 2)) (g := fun e ↦ (e - 1) / 2) fun e he ↦ by
        rw [Finset.mem_Icc] at he ⊢; omega]
    refine Finset.sum_le_sum fun k _ ↦ (Finset.sum_congr rfl fun e he ↦ by
      rw [(Finset.mem_filter.mp he).2]).trans_le (by
        rw [Finset.sum_const, nsmul_eq_mul]; gcongr
        exact_mod_cast (Finset.card_le_card (t := ({2 * k + 1, 2 * k + 2} : Finset ℕ))
          fun e he ↦ by simp at he ⊢; omega).trans Finset.card_le_two)
  rw [← Finset.mul_sum] at hfib; linarith [hS_real, hfib, geom34_le ((n - 1) / 4) ((n - 1) / 2)]

private def setsF (n : ℕ) := (Finset.range (n + 1)).powerset.filter fun A ↦ 0 ∈ A ∧ n ∈ A
private noncomputable def sPoly (A : Finset ℕ) : ℤ[X] := ∑ a ∈ A, X ^ a
private lemma c_sPoly (A : Finset ℕ) (j : ℕ) : (sPoly A).coeff j = if j ∈ A then 1 else 0 := by
  rw [sPoly, finsetSum_coeff]; simp [coeff_X_pow]
private lemma sPoly_mem {n : ℕ} (hn : 1 ≤ n) {A : Finset ℕ} (hA : A ∈ setsF n) :
    sPoly A ∈ polyFinset n := by
  rw [setsF, Finset.mem_filter, Finset.mem_powerset] at hA
  have hcn : (sPoly A).coeff n = 1 := by rw [c_sPoly, ite_eq_left hA.2.2]
  have hdeg : (sPoly A).natDegree = n := le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun k
    hk ↦ (c_sPoly A k).trans (ite_eq_right fun h ↦ not_le.mpr hk (Nat.lt_succ_iff.mp
      (Finset.mem_range.mp (hA.1 h))))) (le_natDegree_of_ne_zero (hcn ▸ one_ne_zero))
  rw [mem_polyFinset_iff hn]; exact ⟨hdeg, by rw [Monic, leadingCoeff, hdeg, hcn],
    by simp [c_sPoly, hA.2.1], fun j ↦ by rw [c_sPoly]; split_ifs <;> simp⟩
private lemma sPoly_surj {n : ℕ} (hn : 1 ≤ n) {P : ℤ[X]} (hP : P ∈ polyFinset n) :
    ∃ A ∈ setsF n, sPoly A = P := by
  rw [mem_polyFinset_iff hn] at hP; rcases hP with ⟨hdeg, hmon, hc0, hbin⟩
  refine ⟨(Finset.range (n + 1)).filter fun j ↦ P.coeff j = 1, by simp [setsF, hc0,
    show P.coeff n = 1 by simpa [leadingCoeff, hdeg] using hmon.leadingCoeff], ?_⟩
  ext j; rw [c_sPoly]; split_ifs with hj
  · exact (Finset.mem_filter.mp hj).2.symm
  · exact (hbin j).elim Eq.symm fun h1 ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (Nat.lt_succ_of_le (hdeg ▸ le_natDegree_of_ne_zero (by simp [h1]))), h1⟩) hj
private lemma c_sPoly_rev {n : ℕ} (hn : 1 ≤ n) {A : Finset ℕ} (hA : A ∈ setsF n) (k : ℕ) :
    (sPoly A * (sPoly A).reverse).coeff k = ((diffMultiset A).count ((k : ℤ) - n) : ℤ) := by
  have hdeg := ((mem_polyFinset_iff hn).mp (sPoly_mem hn hA)).1
  rw [setsF, Finset.mem_filter, Finset.mem_powerset] at hA
  have hsub : ∀ b ∈ A, b ≤ n := fun b hb ↦ Nat.lt_succ_iff.mp (Finset.mem_range.mp (hA.1 hb))
  have hrev : (sPoly A).reverse = ∑ b ∈ A, X ^ (n - b) := by
    ext j; rw [coeff_reverse, hdeg, finsetSum_coeff, c_sPoly, ← Finset.sum_ite_eq' A (revAt n j)
      (fun _ ↦ (1 : ℤ))]; simp only [coeff_X_pow]; refine Finset.sum_congr rfl fun b hb ↦ ?_
    have := hsub b hb
    rcases le_or_gt j n with hj | hj <;> [rw [revAt_le hj]; rw [revAt_eq_self_of_lt hj]] <;>
      split_ifs <;> omega
  rw [hrev, sPoly, Finset.sum_mul_sum, finsetSum_coeff]; simp_rw [finsetSum_coeff, ← pow_add,
    coeff_X_pow]; rw [← Finset.sum_product', Finset.sum_congr rfl fun p hp ↦ (show (if k = p.1 +
      (n - p.2) then (1 : ℤ) else 0) = if (p.1 : ℤ) - (p.2 : ℤ) = (k : ℤ) - n then 1 else 0
      from by have := hsub p.2 (Finset.mem_product.mp hp).2; split_ifs <;> omega),
    Finset.sum_boole, count_diffMultiset]
private lemma count_eq_img {n : ℕ} (hn : 1 ≤ n) :
    diffMultisetCount n = ((polyFinset n).image fun P ↦ P * P.reverse).card := by
  let polyOfM (M : Multiset ℤ) : ℤ[X] :=
    ∑ k ∈ Finset.range (2 * n + 1), C ((M.count ((k : ℤ) - n) : ℤ)) * X ^ k
  have hpolyOfM A (hA : A ∈ setsF n) :
      polyOfM (diffMultiset A) = sPoly A * (sPoly A).reverse := by
    have hdeg := ((mem_polyFinset_iff hn).mp (sPoly_mem hn hA)).1
    have hdeg_le : (sPoly A * (sPoly A).reverse).natDegree ≤ 2 * n := natDegree_mul_le.trans
      (by have := natDegree_reflect_le_of_natDegree_le hdeg.le; rw [reverse, hdeg]; omega)
    ext k; simp only [polyOfM, finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq,
      Finset.mem_range]; split_ifs with hk
    exacts [(c_sPoly_rev hn hA k).symm, (coeff_eq_zero_of_natDegree_lt (by omega)).symm]
  rw [diffMultisetCount_def, diffMultisetFinset_def]
  refine Finset.card_bij (fun M _ ↦ polyOfM M) (fun M hM ↦ by
    rcases Finset.mem_image.mp hM with ⟨A, hA, rfl⟩
    exact Finset.mem_image.mpr ⟨sPoly A, sPoly_mem hn hA, (hpolyOfM A hA).symm⟩)
    (fun M₁ hM₁ M₂ hM₂ heq ↦ by
      rcases Finset.mem_image.mp hM₁ with ⟨A₁, hA₁, rfl⟩
      rcases Finset.mem_image.mp hM₂ with ⟨A₂, hA₂, rfl⟩
      rw [hpolyOfM A₁ hA₁, hpolyOfM A₂ hA₂] at heq; ext z; by_cases hz : -(n : ℤ) ≤ z ∧ z ≤ n
      · have h1 := c_sPoly_rev hn hA₁ (z + n).toNat; rw [heq, c_sPoly_rev hn hA₂ (z + n).toNat,
          show (((z + n).toNat : ℤ) - n) = z by omega] at h1; exact Int.ofNat.inj h1.symm
      · have hnot A (hA : A ∈ setsF n) : z ∉ diffMultiset A := fun hm ↦ by
          simp only [setsF, Finset.mem_filter, Finset.mem_powerset] at hA
          rcases mem_diffMultiset_iff.mp hm with ⟨a, ha, b, hb, rfl⟩
          have := Finset.mem_range.mp (hA.1 ha); have := Finset.mem_range.mp (hA.1 hb); omega
        rw [Multiset.count_eq_zero.mpr (hnot A₁ hA₁), Multiset.count_eq_zero.mpr (hnot A₂ hA₂)])
    (fun Y hY ↦ by
      rcases Finset.mem_image.mp hY with ⟨P, hP, rfl⟩; rcases sPoly_surj hn hP with ⟨A, hA, rfl⟩
      exact ⟨diffMultiset A, Finset.mem_image.mpr ⟨A, hA, rfl⟩, hpolyOfM A hA⟩)
private lemma card_selfRec {n : ℕ} (hn : 1 ≤ n) :
    ((polyFinset n).filter fun P ↦ P.reverse = P).card = 2 ^ (n / 2) := by
  rw [← show ((Finset.univ : Finset (HVec n)) ×ˢ midF n).card = 2 ^ (n / 2) from by
    simp only [Finset.card_product, Finset.card_univ, Fintype.card_fun, ZMod.card 2,
      Fintype.card_fin, card_midF, ← pow_add, Nat.even_iff]
    congr 1; split_ifs <;> omega]; symm
  refine Finset.card_bij (fun p _ ↦ modTwoLift (bp n 0 p.1 p.2)) (fun ⟨x, mid⟩ _ ↦ by
    have hrev : bp n 0 x mid = (bp n 0 x mid).reverse :=
      Classical.byContradiction fun hne ↦ (bp_ne_rev hn 0 x mid).mp hne rfl
    refine Finset.mem_filter.mpr ⟨?_, by rw [modTwoLift_reverse, ← hrev]⟩
    rw [← Finset.mem_coe, ← polySet_def, modTwoLift_mem_polySet_iff hn, binPolySet_def,
      Finset.mem_coe]; exact bp_mem hn 0 x mid) (fun ⟨x₁, m₁⟩ h₁ ⟨x₂, m₂⟩ h₂ heq ↦ by
    rw [Finset.mem_product] at h₁ h₂; have heq' := congrArg modTwoReduce heq
    rw [modTwoReduce_modTwoLift, modTwoReduce_modTwoLift] at heq'
    refine Prod.ext (_root_.funext fun i ↦ by
      simpa only [c_bp_lo] using congrArg (fun f : (ZMod 2)[X] ↦ f.coeff (i.1 + 1)) heq') ?_
    by_cases hev : Even n
    · have hc x m : (bp n 0 x m).coeff (n / 2) = m := by
        rw [c_bp, ite_eq_left (Nat.div_le_self _ _), bc]; have := Nat.even_iff.mp hev
        simp only [hev, true_and]; split_ifs <;> first | rfl | (exfalso; omega)
      simpa only [hc] using congrArg (fun f : (ZMod 2)[X] ↦ f.coeff (n / 2)) heq'
    · rw [midF, ite_eq_right hev, Finset.mem_singleton] at h₁ h₂; rw [h₁.2, h₂.2])
    (fun P hP ↦ by
      have hPf := Finset.mem_filter.mp hP; let R := modTwoReduce P
      have hP_set : P ∈ polySet n := (polySet_def n).symm ▸ Finset.mem_coe.mpr hPf.1
      obtain ⟨hceq, hmid⟩ := bp_ext hn (Finset.mem_coe.mp (binPolySet_def n ▸
        modTwoReduce_mem_binPolySet hn hP_set))
      have hc : binC n R = 0 := Classical.byContradiction fun hne ↦ (bp_ne_rev hn _ _ _).mpr hne
        (by rw [hceq, ← modTwoReduce_reverse (monic_of_mem_polySet hn hP_set), hPf.2])
      exact ⟨(binX n R, binMid n R), Finset.mem_product.mpr ⟨Finset.mem_univ _, hmid⟩,
        by rw [← hc, hceq, modTwoLift_modTwoReduce_of_mem_polySet hn hP_set]⟩)
private lemma sum_fib {α β : Type*} [DecidableEq β] (s : Finset α) (g : α → β) :
    ∑ y ∈ s.image g, (s.filter fun x ↦ g x = y).card = s.card := by
  rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to
    (fun x hx ↦ Finset.mem_image_of_mem g hx) (fun _ ↦ 1)]; simp [Finset.sum_const]

/-- Explicit finite bounds (Corollary 2.2) for `diffMultisetCount n` when
`2 ≤ n`: `(2 : ℝ) ^ (n - 2) * (1 - 8 * (3 / 4) ^ ((n - 1) / 4)) ≤ diffMultisetCount n ≤
(2 : ℝ) ^ (n - 2) + (2 : ℝ) ^ (n / 2 - 1)`. -/
theorem diffMultisetCount_bounds {n : ℕ} (hn : 2 ≤ n) :
    (2 : ℝ) ^ (n - 2) * (1 - 8 * (3 / 4 : ℝ) ^ ((n - 1) / 4)) ≤ (diffMultisetCount n : ℝ) ∧
      (diffMultisetCount n : ℝ) ≤ (2 : ℝ) ^ (n - 2) + (2 : ℝ) ^ (n / 2 - 1) := by
  have hn1 := Nat.le_of_succ_le hn; let sq := fun P : ℤ[X] ↦ P * P.reverse; rw [count_eq_img hn1]
  let img := (polyFinset n).image sq; have h2pow : (2 : ℝ) ^ (n - 1) = 2 * (2 : ℝ) ^ (n - 2) :=
    by rw [← pow_succ', show n - 2 + 1 = n - 1 by omega]
  constructor
  · classical
    let bad := (polyFinset n).filter fun P ↦ ∃ Q ∈ polySet n, Q ≠ P ∧ Q ≠ P.reverse ∧
      modFourReduce (sq Q) = modFourReduce (sq P); let good := polyFinset n \ bad
    have hbad_le : (bad.card : ℝ) ≤ (2 : ℝ) ^ (n - 1) * (8 * (3 / 4 : ℝ) ^ ((n - 1) / 4)) := by
      have hrig := thm_rigidity hn1; rw [uniformOn_polySet_real hn1] at hrig
      exact ((div_le_iff₀ (by positivity)).mp hrig).trans_eq (by ring)
    have hcast : (good.card : ℝ) + (bad.card : ℝ) = (2 : ℝ) ^ (n - 1) := by
      exact_mod_cast (Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)).trans
        (card_polyFinset hn1)
    have hgood_fib : (good.card : ℝ) ≤ 2 * (img.card : ℝ) := by
      exact_mod_cast ((sum_fib good sq).symm.trans_le ((Finset.sum_le_sum (g := fun _ ↦ 2)
        fun Y hY ↦ by
          rcases Finset.mem_image.mp hY with ⟨P₀, hP₀, rfl⟩; have hPg := Finset.mem_sdiff.mp hP₀
          refine (Finset.card_le_card (t := {P₀, P₀.reverse}) fun Q hQ ↦ by
            rw [Finset.mem_filter] at hQ; by_contra hnot
            rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
            exact hPg.2 (Finset.mem_filter.mpr ⟨hPg.1, Q, (polySet_def n).symm ▸
              Finset.mem_coe.mpr (Finset.mem_sdiff.mp hQ.1).1, hnot.1, hnot.2,
              congrArg modFourReduce hQ.2⟩)).trans Finset.card_le_two).trans_eq
        (by simp [mul_comm]))).trans (Nat.mul_le_mul_left 2 (Finset.card_le_card
        (Finset.image_subset_image (show good ⊆ polyFinset n from Finset.sdiff_subset))))
    have : (2 : ℝ) ^ (n - 2) * (1 - 8 * (3 / 4 : ℝ) ^ ((n - 1) / 4)) = ((2 : ℝ) ^ (n - 1) -
        (2 : ℝ) ^ (n - 1) * (8 * (3 / 4 : ℝ) ^ ((n - 1) / 4))) / 2 := by rw [h2pow]; ring
    linarith
  · let selfRec := (polyFinset n).filter fun P ↦ P.reverse = P
    let nonRec := (polyFinset n).filter fun P ↦ P.reverse ≠ P; have hself := card_selfRec hn1
    have huni : selfRec ∪ nonRec = polyFinset n :=
      Finset.ext fun P ↦ by simp [selfRec, nonRec]; tauto
    have hpart : 2 ^ (n / 2) + nonRec.card = 2 ^ (n - 1) := by
      rw [← hself, ← Finset.card_union_of_disjoint
        (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1), huni, card_polyFinset hn1]
    have hnon_fib : 2 * (nonRec.image sq).card ≤ nonRec.card := by
      rw [← sum_fib nonRec sq, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun Y hY ↦ ?_; rcases Finset.mem_image.mp hY with ⟨P, hP, rfl⟩
      have hPf := Finset.mem_filter.mp hP
      have hPs : P ∈ polySet n := (polySet_def n).symm ▸ Finset.mem_coe.mpr hPf.1
      refine (Finset.card_pair (Ne.symm hPf.2)).symm ▸ Finset.card_le_card fun Q hQ ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hQ; rw [Finset.mem_filter]
      rcases hQ with rfl | rfl <;> [exact ⟨hP, rfl⟩; exact ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_coe.mp (polySet_def n ▸ reverse_mem_polySet hn1 hPs),
          by rw [reverse_reverse_of_mem_polySet hn1 hPs]; exact hPf.2.symm⟩,
        by simp [sq, reverse_reverse_of_mem_polySet hn1 hPs, mul_comm]⟩]
    have h2img : 2 * img.card ≤ 2 ^ (n - 1) + 2 ^ (n / 2) := by
      have := Finset.card_union_le (selfRec.image sq) (nonRec.image sq)
      rw [← Finset.image_union, huni] at this; change img.card ≤ _ at this
      have := (Finset.card_image_le (s := selfRec) (f := sq)).trans_eq hself; omega
    linarith [h2pow, show (2 : ℝ) ^ (n / 2) = 2 * (2 : ℝ) ^ (n / 2 - 1) by
        rw [← pow_succ', show n / 2 - 1 + 1 = n / 2 by omega],
      show 2 * (img.card : ℝ) ≤ (2 : ℝ) ^ (n - 1) + (2 : ℝ) ^ (n / 2) by exact_mod_cast h2img]

/-- Corollary 2.2: `diffMultisetCount n = 2 ^ (n - 2) + O(12 ^ (n / 4))`. -/
theorem cor_difference_multiset_count :
    (fun n : ℕ ↦ (diffMultisetCount n : ℝ) - (2 : ℝ) ^ (n - 2)) =O[Filter.atTop]
      fun n : ℕ ↦ (12 : ℝ) ^ ((n : ℝ) / 4) := by
  refine Asymptotics.isBigO_iff.mpr ⟨3, Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩⟩
  have hb := diffMultisetCount_bounds hn
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), abs_le]
  have hterm1 : (2 : ℝ) ^ (n - 2) * (8 * (3 / 4 : ℝ) ^ ((n - 1) / 4)) ≤
      (8 / 3 : ℝ) * (12 : ℝ) ^ ((n : ℝ) / 4) := by
    have hexp : (n : ℝ) / 4 - 1 ≤ (((n - 1) / 4 : ℕ) : ℝ) := by
      linarith [show (n : ℝ) ≤ 4 * (((n - 1) / 4 : ℕ) : ℝ) + 4 by
        exact_mod_cast (by omega : n ≤ 4 * ((n - 1) / 4) + 4)]
    have h34 : (3 / 4 : ℝ) ^ ((n - 1) / 4) ≤ (4 / 3 : ℝ) * (3 / 4 : ℝ) ^ ((n : ℝ) / 4) := by
      have := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num) hexp
      rw [Real.rpow_sub (by norm_num), Real.rpow_one, Real.rpow_natCast] at this; linarith
    have h1 : (2 : ℝ) ^ (n - 2) * 8 = 2 * (16 : ℝ) ^ ((n : ℝ) / 4) := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_add, show n - 2 + 3 = n + 1 by omega, pow_succ',
        ← Real.rpow_natCast, show (n : ℝ) = 4 * ((n : ℝ) / 4) by ring,
        Real.rpow_mul (by norm_num)]; norm_num
    rw [← mul_assoc, h1]; refine (mul_le_mul_of_nonneg_left h34 (by positivity)).trans_eq ?_
    rw [show (2 * (16 : ℝ) ^ ((n : ℝ) / 4)) * ((4 / 3 : ℝ) * (3 / 4 : ℝ) ^ ((n : ℝ) / 4)) =
      (8 / 3 : ℝ) * ((16 : ℝ) ^ ((n : ℝ) / 4) * (3 / 4 : ℝ) ^ ((n : ℝ) / 4)) by ring,
      ← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
  have hterm2 : (2 : ℝ) ^ (n / 2 - 1) ≤ (12 : ℝ) ^ ((n : ℝ) / 4) := by
    have hexp : (((n / 2 - 1 : ℕ) : ℝ)) ≤ (n : ℝ) / 2 := by
      linarith [show 2 * (((n / 2 - 1 : ℕ) : ℝ)) ≤ (n : ℝ) by
        exact_mod_cast (by omega : 2 * (n / 2 - 1) ≤ n)]
    calc (2 : ℝ) ^ (n / 2 - 1) = (2 : ℝ) ^ (((n / 2 - 1 : ℕ) : ℝ)) := (Real.rpow_natCast _ _).symm
      _ ≤ (2 : ℝ) ^ ((n : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ = (4 : ℝ) ^ ((n : ℝ) / 4) := by
          rw [show (n : ℝ) / 2 = 2 * ((n : ℝ) / 4) by ring, Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ (12 : ℝ) ^ ((n : ℝ) / 4) := by gcongr; norm_num
  constructor <;> linarith [hb.1, hb.2]

end Papers.arxiv_2609_26771
