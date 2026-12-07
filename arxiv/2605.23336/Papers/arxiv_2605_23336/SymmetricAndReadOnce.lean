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

public import Papers.arxiv_2605_23336.Defs
public import Papers.arxiv_2605_23336.MarkovNor
public import Papers.arxiv_2605_23336.Alternation
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Computability.DecisionTree.Sensitivity
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symmetric Boolean functions and read-once formulas (Sections 3.5 & 3.6)

This module proves:

- **Lemma `symm_alt`**: every symmetric Boolean function `f` satisfies `alt(f) ≤ 2 * N(f)`.
- **Corollary `symmetric_relation`**: every symmetric Boolean function `f` satisfies
  `D(f) ≤ 256 * M(f)⁶`, and every non-constant symmetric `f` on `n` bits satisfies
  `n + 1 ≤ 512 * M(f)⁶`.
- **Lemma `improved_symm_lemma`** & **Corollary `cor:symmetric-stronger`**: if a non-constant
  symmetric function `f(x) = D(|x|)` has `ℓ₀(D) < n / 5` or `ℓ₁(D) < n / 5`, then
  `n ≤ 32 * M(f)²` and `adeg(f) ≤ deg(f) ≤ 32 * M(f)²`.
- **Lemma `read_once_composition`**: for a read-once composition `h = f(g₁, ..., gₙ)` with
  relevant variables, `M_ε(h) ≥ max(M_ε(f), M_ε(g₁), ..., M_ε(gₙ))`.
- **Lemma `read_once`**: for a read-once formula `t` of depth `d` with symmetric gates,
  `deg(t.eval) ≤ (512 * M(t.eval)⁶)^d`, so `M(t.eval) ≥ (1 / (2√2)) * deg(t.eval)^(1/(6d))`.
-/

public section

namespace Papers.arxiv_2605_23336

open Cslib Cslib.BitString Cslib.QueryComplexity Cslib.DecisionTree Finset Polynomial

/-! ### Symmetric functions are zebra, and `alt(f) ≤ 2 * N(f)` (Lemma `symm_alt`) -/

/-- Exact weight indicator `EXACT_k(x) = 1 ↔ |x| = k`. -/
@[expose] def exactK (n k : ℕ) : BooleanFunction n :=
  fun x => decide (weight x = k)

/-- Minimum `ℓ₀ ∈ {0, ..., ⌊n/2⌋}` such that `D` is constant on `[ℓ₀, ⌊n/2⌋]`. -/
noncomputable def ell0 (D : ℕ → Bool) (n : ℕ) : ℕ :=
  sInf {ℓ : ℕ | ℓ ≤ n / 2 ∧ ∀ k, ℓ ≤ k → k ≤ n / 2 → D k = D (n / 2)}

/-- Minimum `ℓ₁ ∈ {0, ..., ⌊n/2⌋}` such that `D` is constant on `[⌈n/2⌉, n - ℓ₁]`. -/
noncomputable def ell1 (D : ℕ → Bool) (n : ℕ) : ℕ :=
  sInf {ℓ : ℕ | ℓ ≤ n / 2 ∧ ∀ k, n - n / 2 ≤ k → k ≤ n - ℓ → D k = D (n - n / 2)}

theorem ell0_mem (D : ℕ → Bool) (n : ℕ) :
    ell0 D n ≤ n / 2 ∧ ∀ k, ell0 D n ≤ k → k ≤ n / 2 → D k = D (n / 2) := by
  unfold ell0
  have hne : ({ℓ : ℕ | ℓ ≤ n / 2 ∧ ∀ k, ℓ ≤ k → k ≤ n / 2 → D k = D (n / 2)} : Set ℕ).Nonempty :=
    ⟨n / 2, le_rfl, fun k h1 h2 => by rw [le_antisymm h2 h1]⟩
  exact Nat.sInf_mem hne

theorem ell1_mem (D : ℕ → Bool) (n : ℕ) :
    ell1 D n ≤ n / 2 ∧ ∀ k, n - n / 2 ≤ k → k ≤ n - ell1 D n → D k = D (n - n / 2) := by
  unfold ell1
  have hne : ({ℓ : ℕ | ℓ ≤ n / 2 ∧ ∀ k, n - n / 2 ≤ k → k ≤ n - ℓ → D k = D (n - n / 2)} :
      Set ℕ).Nonempty :=
    ⟨n / 2, le_rfl, fun k h1 h2 => by rw [le_antisymm h2 h1]⟩
  exact Nat.sInf_mem hne

/-- Construct a bitstring of any prescribed Hamming weight `k ≤ n`. -/
theorem exists_bitString_weight_eq {n k : ℕ} (hk : k ≤ n) :
    ∃ x : BitString n, weight x = k := by
  refine ⟨fun i : Fin n => decide (i.val < k), ?_⟩
  have himg : (univ.filter fun i : Fin n => i.val < k).image Fin.val = range k := by
    ext m
    simp only [mem_image, mem_filter, mem_univ, true_and, mem_range]
    exact ⟨fun ⟨i, hi, heq⟩ => heq ▸ hi, fun hm => ⟨⟨m, by omega⟩, hm, rfl⟩⟩
  have hcard : #(univ.filter fun i : Fin n => i.val < k) = k := by
    rw [← card_image_of_injective _ Fin.val_injective, himg, card_range]
  simpa [weight] using hcard

/-- Along any monotone path from `x` to `y`, a symmetric function `f(z) = D(|z|)` alternates
exactly at the weight transitions in `[|x|, |y|)`. -/
theorem pathAlt_eq_of_eq_comp_weight {n : ℕ} {f : BooleanFunction n} {D : ℕ → Bool}
    (hD : ∀ x, f x = D (weight x)) :
    ∀ {p : List (BitString n)} {x y : BitString n},
      IsMonotonePathFrom p x y →
      pathAlt f p = #{k ∈ Finset.Ico (weight x) (weight y) | D k ≠ D (k + 1)}
  | [], _, _, hp => nomatch hp.2.1
  | [a], x, y, hp => by
    obtain ⟨_, hx, hy⟩ := hp
    simp only [List.head?_cons, Option.some.injEq] at hx
    simp only [List.getLast?_singleton, Option.some.injEq] at hy
    subst hx hy
    simp [pathAlt_singleton]
  | a :: b :: rest, x, y, hp => by
    obtain ⟨hch, hx, hy⟩ := hp
    simp only [List.head?_cons, Option.some.injEq] at hx
    subst hx
    rw [List.isChain_cons_cons] at hch
    have htail : IsMonotonePathFrom (b :: rest) b y := ⟨hch.2, rfl, by simpa using hy⟩
    have ih := pathAlt_eq_of_eq_comp_weight hD htail
    have hwb : weight b = weight a + 1 := hch.1.weight_eq
    have hwy : weight b ≤ weight y := by
      have hlen := htail.length_eq
      have hpos : 1 ≤ (b :: rest).length := by simp
      omega
    have hIco : Finset.Ico (weight a) (weight y) =
        insert (weight a) (Finset.Ico (weight b) (weight y)) := by
      ext k
      simp only [Finset.mem_Ico, mem_insert]
      omega
    have hnotmem : weight a ∉ Finset.Ico (weight b) (weight y) := by
      simp [Finset.mem_Ico]; omega
    simp only [pathAlt_cons_cons, hD a, hD b, hwb, ih]
    rw [hIco, filter_insert]
    split_ifs with h
    · rw [card_insert_of_notMem (fun hm => hnotmem (mem_filter.1 hm).1), hwb]
      omega
    · rw [hwb, zero_add]

/-- Every symmetric Boolean function is a zebra function. -/
theorem isZebra_of_isSymmetric {n : ℕ} {f : BooleanFunction n} (hsym : f.IsSymmetric) :
    IsZebra f := by
  obtain ⟨D, hD⟩ := hsym.exists_eq_comp_weight
  have hD' : ∀ x, f x = D (weight x) := fun x => (hD x).symm
  intro p q hp hq
  rw [pathAlt_eq_of_eq_comp_weight hD' hp, pathAlt_eq_of_eq_comp_weight hD' hq]

/-- The alternating number of a symmetric function `f(x) = D(|x|)` is the number of weight
transitions `k ∈ {0, ..., n - 1}` with `D(k) ≠ D(k + 1)`. -/
theorem alt_eq_card_transitions_of_isSymmetric {n : ℕ} {f : BooleanFunction n} {D : ℕ → Bool}
    (hD : ∀ x, f x = D (weight x)) :
    alt f = #{k ∈ range n | D k ≠ D (k + 1)} := by
  obtain ⟨p, hp⟩ := exists_isMonotonePathFrom (botBit_le (topBit n))
  have hz : IsZebra f := isZebra_of_isSymmetric fun x y hxy => by rw [hD x, hD y, hxy]
  rw [← hz.pathAlt_eq_alt hp, pathAlt_eq_of_eq_comp_weight hD hp]
  have hw0 : weight (botBit n) = 0 := by simp [weight]
  have hw1 : weight (topBit n) = n := by simp [weight]
  rw [hw0, hw1, Nat.Ico_zero_eq_range]

/-- **Lemma `symm_alt`**: for every symmetric Boolean function `f`, `alt(f) ≤ 2 * N(f)`
(equivalently `N(f) ≥ alt(f) / 2`). -/
theorem alt_le_two_mul_approxNdegThird_of_isSymmetric {n : ℕ} {f : BooleanFunction n}
    (hsym : f.IsSymmetric) :
    alt f ≤ 2 * approxNdegThird f := by
  obtain ⟨D, hD_sym⟩ := hsym.exists_eq_comp_weight
  have hD : ∀ x, f x = D (weight x) := fun x => (hD_sym x).symm
  rw [alt_eq_card_transitions_of_isSymmetric hD]
  obtain ⟨p, hp_deg, hp0, hp1⟩ :=
    exists_mem_lowDegree_approxNdeg (ε := 1 / 3) (by norm_num) f
  have hp2_deg : p ^ 2 ∈ lowDegree ℝ (Fin n) (2 * approxNdegThird f) := pow_mem_lowDegree hp_deg 2
  obtain ⟨q, hq_deg, hq_eval⟩ := exists_natDegree_le_eval_eq_layerAverage hp2_deg
  rw [Fintype.card_fin] at hq_eval
  have hq_false : ∀ k ≤ n, D k = false → q.eval (k : ℝ) ≤ 1 / 3 := fun k hk hDk => by
    rw [hq_eval k hk, layerAverage]
    have hne : ({x : BitString n | weight x = k} : Finset (BitString n)).Nonempty := by
      obtain ⟨x, hx⟩ := exists_bitString_weight_eq hk
      exact ⟨x, mem_filter.2 ⟨mem_univ x, hx⟩⟩
    refine expect_le hne fun x hx => ?_
    have hwx : weight x = k := (mem_filter.1 hx).2
    have hfx : f x = false := by rw [hD x, hwx, hDk]
    have hpx : |p x| ≤ 1 / 3 := hp0 x hfx
    simp only [Pi.pow_apply]
    nlinarith [sq_abs (p x), abs_nonneg (p x)]
  have hq_true : ∀ k ≤ n, D k = true → 1 ≤ q.eval (k : ℝ) := fun k hk hDk => by
    rw [hq_eval k hk, layerAverage]
    have hne : ({x : BitString n | weight x = k} : Finset (BitString n)).Nonempty := by
      obtain ⟨x, hx⟩ := exists_bitString_weight_eq hk
      exact ⟨x, mem_filter.2 ⟨mem_univ x, hx⟩⟩
    refine le_expect hne fun x hx => ?_
    have hwx : weight x = k := (mem_filter.1 hx).2
    have hfx : f x = true := by rw [hD x, hwx, hDk]
    have hpx : 1 ≤ |p x| := hp1 x hfx
    simp only [Pi.pow_apply]
    nlinarith [sq_abs (p x), abs_nonneg (p x)]
  set r : ℝ[X] := q - C (2 / 3 : ℝ)
  have hr_deg : r.natDegree ≤ 2 * approxNdegThird f :=
    (natDegree_sub_le _ _).trans (max_le hq_deg (by simp))
  let T : Finset ℕ := (range n).filter fun k => D k ≠ D (k + 1)
  by_cases hT : T = ∅
  · simp [T, hT]
  have hTne : T.Nonempty := Finset.nonempty_iff_ne_empty.2 hT
  have hr_ne : r ≠ 0 := by
    intro hr0
    have hev0 : q.eval 0 = 2 / 3 := by
      have := congrArg (Polynomial.eval (0 : ℝ)) hr0
      simp only [r, eval_sub, eval_C, eval_zero] at this
      linarith
    cases hD0 : D 0 with
    | false =>
      have h0 := hq_false 0 (Nat.zero_le n) hD0
      simp only [Nat.cast_zero] at h0
      linarith
    | true =>
      have h0 := hq_true 0 (Nat.zero_le n) hD0
      simp only [Nat.cast_zero] at h0
      linarith
  have hex_root : ∀ k : T, ∃ ρ ∈ Set.Ioo (k.1 : ℝ) ((k.1 + 1 : ℕ) : ℝ), r.eval ρ = 0 := by
    intro ⟨k, hkT⟩
    have hkn : k < n := mem_range.1 (mem_filter.1 hkT).1
    have hne : D k ≠ D (k + 1) := (mem_filter.1 hkT).2
    have hle_k : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
    cases hDk : D k with
    | false =>
      have hDk1 : D (k + 1) = true := by
        cases h : D (k + 1) with
        | true => rfl
        | false => exact absurd (hDk.trans h.symm) hne
      have h1 : r.eval (k : ℝ) < 0 := by
        have := hq_false k hkn.le hDk
        simp only [r, eval_sub, eval_C]; linarith
      have h2 : 0 < r.eval ((k + 1 : ℕ) : ℝ) := by
        have := hq_true (k + 1) (Nat.succ_le_of_lt hkn) hDk1
        simp only [r, eval_sub, eval_C]; linarith
      have h0mem : (0 : ℝ) ∈ Set.Icc (r.eval (k : ℝ)) (r.eval ((k + 1 : ℕ) : ℝ)) :=
        ⟨h1.le, h2.le⟩
      obtain ⟨ρ, hρ_mem, hρ_eq⟩ :=
        intermediate_value_Icc hle_k r.continuous.continuousOn h0mem
      dsimp only at hρ_eq
      exact ⟨ρ, ⟨lt_of_le_of_ne hρ_mem.1 fun h => by rw [← h] at hρ_eq; linarith,
        lt_of_le_of_ne hρ_mem.2 fun h => by rw [h] at hρ_eq; linarith⟩, hρ_eq⟩
    | true =>
      have hDk1 : D (k + 1) = false := by
        cases h : D (k + 1) with
        | false => rfl
        | true => exact absurd (hDk.trans h.symm) hne
      have h1 : 0 < r.eval (k : ℝ) := by
        have := hq_true k hkn.le hDk
        simp only [r, eval_sub, eval_C]; linarith
      have h2 : r.eval ((k + 1 : ℕ) : ℝ) < 0 := by
        have := hq_false (k + 1) (Nat.succ_le_of_lt hkn) hDk1
        simp only [r, eval_sub, eval_C]; linarith
      have h0mem : (0 : ℝ) ∈ Set.Icc (r.eval ((k + 1 : ℕ) : ℝ)) (r.eval (k : ℝ)) :=
        ⟨h2.le, h1.le⟩
      obtain ⟨ρ, hρ_mem, hρ_eq⟩ :=
        intermediate_value_Icc' hle_k r.continuous.continuousOn h0mem
      dsimp only at hρ_eq
      exact ⟨ρ, ⟨lt_of_le_of_ne hρ_mem.1 fun h => by rw [← h] at hρ_eq; linarith,
        lt_of_le_of_ne hρ_mem.2 fun h => by rw [h] at hρ_eq; linarith⟩, hρ_eq⟩
  choose ρ hρ_int hρ_root using hex_root
  have hρ_inj : Function.Injective ρ := by
    intro a b hab
    by_contra hne
    have hval_ne : a.1 ≠ b.1 := fun h => hne (Subtype.ext h)
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · have h1 : ((a.1 + 1 : ℕ) : ℝ) ≤ (b.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      linarith [(hρ_int a).2, (hρ_int b).1]
    · have h1 : ((b.1 + 1 : ℕ) : ℝ) ≤ (a.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      linarith [(hρ_int b).2, (hρ_int a).1]
  have hsub : (univ : Finset T).image ρ ⊆ r.roots.toFinset := by
    intro x hx
    obtain ⟨k, _, rfl⟩ := mem_image.1 hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hr_ne]
    exact hρ_root k
  calc #T = #(univ : Finset T) := by simp
    _ = #((univ : Finset T).image ρ) := (card_image_of_injective _ hρ_inj).symm
    _ ≤ #r.roots.toFinset := card_le_card hsub
    _ ≤ Multiset.card r.roots := Multiset.toFinset_card_le _
    _ ≤ r.natDegree := Polynomial.card_roots' r
    _ ≤ 2 * approxNdegThird f := hr_deg

/-- **Corollary `symmetric_relation`**: for every symmetric Boolean function `f`,
`D(f) ≤ 256 * M(f)⁶`. -/
theorem complexity_le_of_isSymmetric {n : ℕ} {f : BooleanFunction n} (hsym : f.IsSymmetric) :
    complexity f ≤ 256 * maxApproxNdegThird f ^ 6 := by
  have hz : IsZebra f := isZebra_of_isSymmetric hsym
  have halt : alt f ≤ 2 * maxApproxNdegThird f :=
    (alt_le_two_mul_approxNdegThird_of_isSymmetric hsym).trans
      (Nat.mul_le_mul_left 2 (le_max_left _ _))
  calc complexity f ≤ 64 * alt f ^ 2 * maxApproxNdegThird f ^ 4 := complexity_le_of_isZebra hz
    _ ≤ 64 * (2 * maxApproxNdegThird f) ^ 2 * maxApproxNdegThird f ^ 4 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left halt 2))
    _ = 256 * maxApproxNdegThird f ^ 6 := by ring

/-- Every non-constant symmetric Boolean function on `n` bits has `2 * s(f) ≥ n + 1`,
`2 * D(f) ≥ n + 1`, and `n + 1 ≤ 512 * M(f)⁶`. -/
theorem linear_lower_bound_of_isSymmetric_not_isConst {n : ℕ} {f : BooleanFunction n}
    (hsym : f.IsSymmetric) (hnc : ¬ Function.IsConst f) :
    n + 1 ≤ 2 * sensitivity f ∧
      n + 1 ≤ 2 * complexity f ∧
      n + 1 ≤ 512 * maxApproxNdegThird f ^ 6 := by
  obtain ⟨D, hD_sym⟩ := hsym.exists_eq_comp_weight
  have hD : ∀ x, f x = D (weight x) := fun x => (hD_sym x).symm
  have hex_k : ∃ k < n, D k ≠ D (k + 1) := by
    by_contra hall
    push Not at hall
    have hconstD : ∀ k ≤ n, D k = D 0 := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ih => rw [← hall k (by omega), ih (by omega)]
    exact hnc fun x y => by
      have hwx : weight x ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
      have hwy : weight y ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
      rw [hD x, hD y, hconstD _ hwx, hconstD _ hwy]
  obtain ⟨k, hkn, hDk⟩ := hex_k
  obtain ⟨x, hwx⟩ := exists_bitString_weight_eq hkn.le
  obtain ⟨y, hwy⟩ := exists_bitString_weight_eq (Nat.succ_le_of_lt hkn)
  have hsx : n - k ≤ sensitivityAt f x := by
    have hzeros_card : #(zerosSet x) = n - k := by
      have hpart : #(onesSet x) + #(zerosSet x) = n := by
        have hdisj : Disjoint (onesSet x) (zerosSet x) := by
          rw [Finset.disjoint_left]; intro i h1 h2
          have a := (mem_filter.1 h1).2; have b := (mem_filter.1 h2).2
          rw [a] at b; exact Bool.noConfusion b
        have hunion : onesSet x ∪ zerosSet x = univ := by
          ext i; simp only [mem_union, mem_onesSet, mem_zerosSet, mem_univ, iff_true]
          cases x i <;> simp
        rw [← card_union_of_disjoint hdisj, hunion, card_fin]
      have hones : #(onesSet x) = k := hwx
      omega
    rw [← hzeros_card]
    refine card_le_sensitivityAt fun i hi => ?_
    have hxi : x i = false := (mem_filter.1 hi).2
    have hstep : IsMonotoneStep x (Function.update x i (!x i)) := ⟨i, hxi, by simp [hxi]⟩
    have hw' : weight (Function.update x i (!x i)) = k + 1 := by
      rw [hstep.weight_eq, hwx]
    change f (Function.update x i (!x i)) ≠ f x
    rw [hD _, hD x, hw', hwx]
    exact hDk.symm
  have hsy : k + 1 ≤ sensitivityAt f y := by
    have hones_card : #(onesSet y) = k + 1 := hwy
    rw [← hones_card]
    refine card_le_sensitivityAt fun i hi => ?_
    have hyi : y i = true := (mem_filter.1 hi).2
    have hstep : IsMonotoneStep (Function.update y i (!y i)) y := by
      refine ⟨i, by simp [hyi], ?_⟩
      funext j
      by_cases hj : j = i
      · subst hj; simp [hyi]
      · simp [hj]
    have hw' : weight (Function.update y i (!y i)) = k := by
      have := hstep.weight_eq
      rw [hwy] at this
      omega
    change f (Function.update y i (!y i)) ≠ f y
    rw [hD _, hD y, hw', hwy]
    exact hDk
  have hs1 : n - k ≤ sensitivity f := hsx.trans (sensitivityAt_le_sensitivity f x)
  have hs2 : k + 1 ≤ sensitivity f := hsy.trans (sensitivityAt_le_sensitivity f y)
  have h2s : n + 1 ≤ 2 * sensitivity f := by omega
  have hsc : sensitivity f ≤ complexity f :=
    (sensitivity_le_blockSensitivity f).trans
      ((blockSensitivity_le_certificateComplexity f).trans (certificateComplexity_le_complexity f))
  have h2D : n + 1 ≤ 2 * complexity f := h2s.trans (Nat.mul_le_mul_left 2 hsc)
  have hD := complexity_le_of_isSymmetric hsym
  exact ⟨h2s, h2D, h2D.trans (by omega)⟩

/-! ### Improved bounds for symmetric functions (Lemma `improved_symm_lemma` & Corollary) -/

/-- Helper for `improved_symm_lemma`: if a symmetric function `f(x) = D(|x|)` has `D(a) = true`
and `D(a + t) = false` for `1 ≤ t ≤ m` (with `a + m ≤ n`), then `m ≤ 8 * N(f)²`. -/
private theorem step_le_eight_mul_approxNdegThird_sq_right {n a m : ℕ}
    {f : BooleanFunction n} {D : ℕ → Bool}
    (hD : ∀ x, f x = D (weight x)) (ham : a + m ≤ n)
    (ha : D a = true) (hrest : ∀ t, 1 ≤ t → t ≤ m → D (a + t) = false) :
    m ≤ 8 * approxNdegThird f ^ 2 := by
  obtain ⟨p, hp_deg, hp0, hp1⟩ :=
    exists_mem_lowDegree_approxNdeg (ε := 1 / 3) (by norm_num) f
  have hp2_deg : p ^ 2 ∈ lowDegree ℝ (Fin n) (2 * approxNdegThird f) := pow_mem_lowDegree hp_deg 2
  obtain ⟨q, hq_deg, hq_eval⟩ := exists_natDegree_le_eval_eq_layerAverage hp2_deg
  rw [Fintype.card_fin] at hq_eval
  have hq_a : 1 ≤ q.eval (a : ℝ) := by
    rw [hq_eval a (by omega), layerAverage]
    have hne : ({x : BitString n | weight x = a} : Finset (BitString n)).Nonempty := by
      obtain ⟨x, hx⟩ := exists_bitString_weight_eq (show a ≤ n by omega)
      exact ⟨x, mem_filter.2 ⟨mem_univ x, hx⟩⟩
    refine le_expect hne fun x hx => ?_
    have hfx : f x = true := by rw [hD x, (mem_filter.1 hx).2, ha]
    have hpx : 1 ≤ |p x| := hp1 x hfx
    simp only [Pi.pow_apply]
    nlinarith [sq_abs (p x), abs_nonneg (p x)]
  have hq_rest : ∀ t, 1 ≤ t → t ≤ m → 0 ≤ q.eval ((a + t : ℕ) : ℝ) ∧
      q.eval ((a + t : ℕ) : ℝ) ≤ 1 / 9 := fun t ht1 htm => by
    rw [hq_eval (a + t) (by omega), layerAverage]
    have hne : ({x : BitString n | weight x = a + t} : Finset (BitString n)).Nonempty := by
      obtain ⟨x, hx⟩ := exists_bitString_weight_eq (show a + t ≤ n by omega)
      exact ⟨x, mem_filter.2 ⟨mem_univ x, hx⟩⟩
    refine ⟨le_expect hne fun x _ => sq_nonneg (p x), expect_le hne fun x hx => ?_⟩
    have hfx : f x = false := by rw [hD x, (mem_filter.1 hx).2, hrest t ht1 htm]
    have hpx : |p x| ≤ 1 / 3 := hp0 x hfx
    simp only [Pi.pow_apply]
    nlinarith [sq_abs (p x), abs_nonneg (p x)]
  set r : ℝ[X] := q.comp (X + C (a : ℝ)) - C (1 / 3 : ℝ)
  have hr_deg : r.natDegree ≤ 2 * approxNdegThird f := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ (by simp))
    refine natDegree_comp_le.trans ?_
    have hlin : (X + C (a : ℝ)).natDegree ≤ 1 := by
      refine (natDegree_add_le _ _).trans (max_le (natDegree_X_le) (by simp))
    exact (Nat.mul_le_mul_left _ hlin).trans (by simpa using hq_deg)
  set h := r.eval 0
  have hh_ge : (2 / 3 : ℝ) ≤ h := by
    simp only [h, r, eval_sub, eval_comp, eval_add, eval_X, eval_C, zero_add]
    linarith
  have hh_pos : 0 < h := by linarith
  have hr_eval_t : ∀ t : ℕ, r.eval (t : ℝ) = q.eval ((a + t : ℕ) : ℝ) - 1 / 3 := fun t => by
    simp only [r, eval_sub, eval_comp, eval_add, eval_X, eval_C]
    push_cast
    ring_nf
  have hr1 : 1 ≤ m → r.eval 1 ≤ 0 := fun hm1 => by
    have h1 := hr_eval_t 1
    simp only [Nat.cast_one] at h1
    rw [h1]
    linarith [(hq_rest 1 le_rfl hm1).2]
  have hrb : ∀ t ≤ m, |r.eval (t : ℝ)| ≤ h := fun t htm => by
    rcases Nat.eq_zero_or_pos t with rfl | htpos
    · rw [Nat.cast_zero, show r.eval 0 = h from rfl, abs_of_pos hh_pos]
    · rw [hr_eval_t t]
      obtain ⟨hl, hu⟩ := hq_rest t htpos htm
      exact abs_le.2 ⟨by linarith, by linarith⟩
  have hmk := nat_le_two_mul_sq_of_eval_zero_eq hr_deg hh_pos rfl hr1 hrb
  have h8 : 2 * (2 * approxNdegThird f) ^ 2 = 8 * approxNdegThird f ^ 2 := by ring
  omega

/-- **Lemma `improved_symm_lemma`**: let `f(x) = D(|x|)` be a non-constant symmetric Boolean
function. If `D` is constant on `[ℓ₀, n - ℓ₁]` with `ℓ₀, ℓ₁ ≤ ⌊n/2⌋` and either `5 * ℓ₀ < n` or
`5 * ℓ₁ < n` (i.e. `ℓ₀ < n / 5` or `ℓ₁ < n / 5`), then `n ≤ 32 * M(f)²` and
`√(n / 32) ≤ M(f)`. -/
theorem card_le_thirty_two_mul_maxApproxNdegThird_sq_of_small_ell {n ℓ₀ ℓ₁ : ℕ}
    {f : BooleanFunction n} {D : ℕ → Bool}
    (hD : ∀ x, f x = D (weight x)) (hnc : ¬ Function.IsConst f)
    (hℓ₀ : ℓ₀ ≤ n / 2) (hℓ₁ : ℓ₁ ≤ n / 2)
    (hconst : ∀ k, ℓ₀ ≤ k → k ≤ n - ℓ₁ → D k = D ℓ₀)
    (hmin0 : 1 ≤ ℓ₀ → D (ℓ₀ - 1) ≠ D ℓ₀)
    (hmin1 : 1 ≤ ℓ₁ → D (n - ℓ₁ + 1) ≠ D ℓ₀)
    (hsmall : 5 * ℓ₀ < n ∨ 5 * ℓ₁ < n) :
    n ≤ 32 * maxApproxNdegThird f ^ 2 ∧
      √((n : ℝ) / 32) ≤ (maxApproxNdegThird f : ℝ) := by
  have hM1 : 1 ≤ maxApproxNdegThird f :=
    (one_le_approxNdeg_of_not_isConst (by norm_num) (by norm_num) hnc).trans (le_max_left _ _)
  suffices hnat : n ≤ 32 * maxApproxNdegThird f ^ 2 by
    refine ⟨hnat, ?_⟩
    rw [Real.sqrt_le_left (Nat.cast_nonneg _)]
    have hR : (n : ℝ) ≤ 32 * (maxApproxNdegThird f : ℝ) ^ 2 := by exact_mod_cast hnat
    linarith
  by_cases hn32 : n ≤ 32
  · have : 1 ≤ maxApproxNdegThird f ^ 2 := by nlinarith
    omega
  push Not at hn32
  -- First handle the `5 * ℓ₀ < n` case (symmetric to `5 * ℓ₁ < n` via `flipInputs`).
  have hleft_case : ∀ (g : BooleanFunction n) (E : ℕ → Bool) (a b : ℕ),
      (∀ x, g x = E (weight x)) → ¬ Function.IsConst g →
      a ≤ n / 2 → b ≤ n / 2 →
      (∀ k, a ≤ k → k ≤ n - b → E k = E a) →
      (1 ≤ a → E (a - 1) ≠ E a) →
      (1 ≤ b → E (n - b + 1) ≠ E a) →
      5 * a < n →
      n ≤ 32 * maxApproxNdegThird g ^ 2 := by
    intro g E a b hE hgnc ha hb hEconst hEmin0 hEmin1 ha_small
    rcases Nat.eq_zero_or_pos a with rfl | hapos
    · -- `a = 0`: `E` is constant on `[0, n - b]`, so `1 ≤ b` since `g` is non-constant.
      have hbpos : 1 ≤ b := by
        by_contra hb0
        have hb0' : b = 0 := by omega
        subst hb0'
        exact hgnc fun x y => by
          have hwx : weight x ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
          have hwy : weight y ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
          rw [hE x, hE y, hEconst _ (Nat.zero_le _) (by omega)]
          exact (hEconst _ (Nat.zero_le _) (by omega)).symm
      set m := n - b + 1
      have hmn : m ≤ n := by omega
      have h2m : n ≤ 2 * m := by omega
      obtain ⟨z, hwz⟩ := exists_bitString_weight_eq hmn
      let r : BooleanFunction #(onesSet z) := subcubeRestrict g (botBit n) (onesSet z)
      have hcard_z : #(onesSet z) = m := hwz
      have htop_val : r (topBit #(onesSet z)) = E m := by
        simp [r, subcubeRestrict_apply, subcubeEmbed_lower_top, hE z, hwz]
      have hother_val : ∀ y : BitString #(onesSet z), y ≠ topBit #(onesSet z) → r y = E 0 := by
        intro y hy
        have hlt : weight (subcubeEmbed (botBit n) (onesSet z) y) < m := by
          have hle : subcubeEmbed (botBit n) (onesSet z) y ≤ z := fun i => by
            by_cases hi : i ∈ onesSet z
            · have hzi : z i = true := (mem_filter.1 hi).2
              rw [hzi]; exact Bool.le_true _
            · rw [subcubeEmbed_apply_notMem _ _ _ hi, botBit_apply]; exact Bool.false_le _
          have hne : subcubeEmbed (botBit n) (onesSet z) y ≠ z := fun heq => hy <| by
            have := congrArg (subcubeProj (onesSet z)) heq
            rw [subcubeProj_subcubeEmbed] at this
            funext j
            have hj : (finEquivSet (onesSet z) j).1 ∈ onesSet z := (finEquivSet (onesSet z) j).2
            have hz1 : z (finEquivSet (onesSet z) j).1 = true := (mem_filter.1 hj).2
            have hproj := congrFun this j
            simpa [subcubeProj_apply, topBit_apply, hz1] using hproj
          have hsub : (univ.filter fun i => subcubeEmbed (botBit n) (onesSet z) y i = true) ⊂
              (univ.filter fun i => z i = true) := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun i hi => ?_, fun heq => hne ?_⟩
            · simp only [mem_filter, mem_univ, true_and] at hi ⊢
              have := hle i; rw [hi] at this; exact le_antisymm (Bool.le_true _) this
            · funext i
              have hiff := Finset.ext_iff.1 heq i
              simp only [mem_filter, mem_univ, true_and] at hiff
              cases h1 : subcubeEmbed (botBit n) (onesSet z) y i <;>
                cases h2 : z i <;> simp_all
          simpa [weight] using (card_lt_card hsub).trans_eq hwz
        change g (subcubeEmbed (botBit n) (onesSet z) y) = E 0
        rw [hE, hEconst _ (Nat.zero_le _) (by omega)]
      have hne_E : E m ≠ E 0 := hEmin1 hbpos
      have hand_le : approxNdegThird (andFunc #(onesSet z)) ≤ maxApproxNdegThird r := by
        cases hEm : E m with
        | true =>
          have hE0 : E 0 = false := by
            cases h : E 0 with
            | false => rfl
            | true => exact absurd (hEm.trans h.symm) hne_E
          have hreq : r = andFunc #(onesSet z) := by
            funext y
            by_cases hy : y = topBit #(onesSet z)
            · subst hy; rw [htop_val, hEm]; symm; exact (andFunc_eq_true_iff _).2 fun _ => rfl
            · rw [hother_val y hy, hE0]
              cases h : andFunc #(onesSet z) y with
              | false => rfl
              | true =>
                exact absurd (_root_.funext ((andFunc_eq_true_iff y).1 h)) hy
          rw [← hreq]; exact le_max_left _ _
        | false =>
          have hE0 : E 0 = true := by
            cases h : E 0 with
            | true => rfl
            | false => exact absurd (hEm.trans h.symm) hne_E
          have hreq : negBool r = andFunc #(onesSet z) := by
            funext y
            by_cases hy : y = topBit #(onesSet z)
            · subst hy; simp only [negBool_apply, htop_val, hEm]; symm
              exact (andFunc_eq_true_iff _).2 fun _ => rfl
            · simp only [negBool_apply, hother_val y hy, hE0]
              cases h : andFunc #(onesSet z) y with
              | false => rfl
              | true =>
                exact absurd (_root_.funext ((andFunc_eq_true_iff y).1 h)) hy
          rw [← hreq]; exact le_max_right _ _
      have hMr : maxApproxNdegThird r ≤ maxApproxNdegThird g :=
        maxApproxNdegThird_subcubeRestrict_le g (botBit n) (onesSet z)
      have hm_le : m ≤ 8 * maxApproxNdegThird g ^ 2 := by
        rw [← hcard_z]
        calc #(onesSet z) ≤ 8 * approxNdegThird (andFunc #(onesSet z)) ^ 2 :=
              (and_approxNdegThird_lower _).1
          _ ≤ 8 * maxApproxNdegThird r ^ 2 := Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hand_le 2)
          _ ≤ 8 * maxApproxNdegThird g ^ 2 := Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hMr 2)
      omega
    · -- `1 ≤ a` and `5 * a < n`: shift to `a - 1` and apply the right-step bound
      set m := n / 2 + 1 - a
      have h4m : n ≤ 4 * m := by omega
      have hstep : m ≤ 8 * maxApproxNdegThird g ^ 2 := by
        cases hEa : E a with
        | false =>
          have hEa1 : E (a - 1) = true := by
            cases h : E (a - 1) with
            | true => rfl
            | false => exact absurd (h.trans hEa.symm) (hEmin0 hapos)
          have h1 := step_le_eight_mul_approxNdegThird_sq_right hE (a := a - 1) (m := m)
            (by omega) hEa1 fun t ht1 htm => by
              have := hEconst (a - 1 + t) (by omega) (by omega)
              rw [this, hEa]
          exact h1.trans (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (le_max_left _ _) 2))
        | true =>
          have hEa1 : E (a - 1) = false := by
            cases h : E (a - 1) with
            | false => rfl
            | true => exact absurd (h.trans hEa.symm) (hEmin0 hapos)
          have hE' : ∀ x, negBool g x = (!E (weight x)) := fun x => by simp [negBool_apply, hE x]
          have h1 := step_le_eight_mul_approxNdegThird_sq_right (n := n) (a := a - 1) (m := m)
            (D := fun k => !E k) hE' (by omega) (by rw [hEa1]; rfl) fun t ht1 htm => by
              have hct := hEconst (a - 1 + t) (by omega) (by omega)
              rw [hct, hEa]; rfl
          exact h1.trans (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (le_max_right _ _) 2))
      omega
  rcases hsmall with h0 | h1
  · exact hleft_case f D ℓ₀ ℓ₁ hD hnc hℓ₀ hℓ₁ hconst hmin0 hmin1 h0
  · -- Flip inputs: `g x = f (¬x) = D (n - |x|)` swaps `ℓ₀` and `ℓ₁`!
    let g : BooleanFunction n := flipInputs f
    let E : ℕ → Bool := fun k => D (n - k)
    have hE : ∀ x, g x = E (weight x) := fun x => by
      have hwn : weight (notBit x) = n - weight x := by
        have hpart : #(onesSet x) + #(onesSet (notBit x)) = n := by
          have hdisj : Disjoint (onesSet x) (onesSet (notBit x)) := by
            rw [Finset.disjoint_left]; intro i h1 h2
            have a := (mem_filter.1 h1).2; have b := (mem_filter.1 h2).2
            simp [notBit, a] at b
          have hunion : onesSet x ∪ onesSet (notBit x) = univ := by
            ext i; simp only [mem_union, mem_onesSet, notBit, mem_univ, iff_true]
            cases hx : x i <;> simp
          rw [← card_union_of_disjoint hdisj, hunion, card_fin]
        have h1 : #(onesSet x) = weight x := rfl
        have h2 : #(onesSet (notBit x)) = weight (notBit x) := rfl
        omega
      simp only [g, flipInputs_apply, hD, hwn, E]
    have hgnc : ¬ Function.IsConst g := fun hc => hnc fun x y => by
      have := hc (notBit x) (notBit y)
      simpa [g, flipInputs_apply] using this
    have hEconst : ∀ k, ℓ₁ ≤ k → k ≤ n - ℓ₀ → E k = E ℓ₁ := fun k hk1 hk2 => by
      simp only [E]
      rw [hconst (n - k) (by omega) (by omega), hconst (n - ℓ₁) (by omega) le_rfl]
    have hEmin0 : 1 ≤ ℓ₁ → E (ℓ₁ - 1) ≠ E ℓ₁ := fun hpos => by
      simp only [E]
      have hsub : n - (ℓ₁ - 1) = n - ℓ₁ + 1 := by omega
      rw [hsub, hconst (n - ℓ₁) (by omega) le_rfl]
      exact hmin1 hpos
    have hEmin1 : 1 ≤ ℓ₀ → E (n - ℓ₀ + 1) ≠ E ℓ₁ := fun hpos => by
      simp only [E]
      have hsub : n - (n - ℓ₀ + 1) = ℓ₀ - 1 := by omega
      rw [hsub, hconst (n - ℓ₁) (by omega) le_rfl]
      exact hmin0 hpos
    have hres := hleft_case g E ℓ₁ ℓ₀ hE hgnc hℓ₁ hℓ₀ hEconst hEmin0 hEmin1 h1
    rwa [maxApproxNdegThird_flipInputs] at hres

/-- Counterexample showing that non-constancy `¬ Function.IsConst f` is necessary in Lemma 10
(`improved_symm_lemma`): for `n = 1`, `f ≡ false` (`D ≡ false`) satisfies
`ℓ₀ = ℓ₁ = 0 < 1/5` and all interval hypotheses, yet `M(f) = 0`. -/
theorem improved_symm_lemma_const_counterexample :
    ∃ (n ℓ₀ ℓ₁ : ℕ) (f : BooleanFunction n) (D : ℕ → Bool),
      (∀ x, f x = D (weight x)) ∧
      ℓ₀ ≤ n / 2 ∧ ℓ₁ ≤ n / 2 ∧
      (∀ k, ℓ₀ ≤ k → k ≤ n - ℓ₁ → D k = D ℓ₀) ∧
      (1 ≤ ℓ₀ → D (ℓ₀ - 1) ≠ D ℓ₀) ∧
      (1 ≤ ℓ₁ → D (n - ℓ₁ + 1) ≠ D ℓ₀) ∧
      (5 * ℓ₀ < n ∨ 5 * ℓ₁ < n) ∧
      ∀ C : ℝ, 0 < C → ¬ (C * √(n : ℝ) ≤ (maxApproxNdegThird f : ℝ)) := by
  refine ⟨1, 0, 0, fun _ => false, fun _ => false, fun _ => rfl, by omega, by omega,
    fun _ _ _ => rfl, fun h => by omega, fun h => by omega, Or.inl (by omega), fun C hC => ?_⟩
  have hM : maxApproxNdegThird (fun _ : BitString 1 => false) = 0 :=
    maxApproxNdeg_eq_zero_of_isConst (by norm_num) (fun _ _ => rfl)
  rw [hM]
  norm_num
  exact hC

/-- **Corollary `cor:symmetric-stronger`**: under the hypotheses of Lemma `improved_symm_lemma`
(without requiring non-constancy), `adeg(f) ≤ deg(f) ≤ 32 * M(f)²`. -/
theorem approxDegree_le_thirty_two_mul_maxApproxNdegThird_sq_of_small_ell {n ℓ₀ ℓ₁ : ℕ}
    {f : BooleanFunction n} {D : ℕ → Bool}
    (hD : ∀ x, f x = D (weight x))
    (hℓ₀ : ℓ₀ ≤ n / 2) (hℓ₁ : ℓ₁ ≤ n / 2)
    (hconst : ∀ k, ℓ₀ ≤ k → k ≤ n - ℓ₁ → D k = D ℓ₀)
    (hmin0 : 1 ≤ ℓ₀ → D (ℓ₀ - 1) ≠ D ℓ₀)
    (hmin1 : 1 ≤ ℓ₁ → D (n - ℓ₁ + 1) ≠ D ℓ₀)
    (hsmall : 5 * ℓ₀ < n ∨ 5 * ℓ₁ < n) :
    approxDegree (1 / 3) f ≤ 32 * maxApproxNdegThird f ^ 2 ∧
      degree f ≤ 32 * maxApproxNdegThird f ^ 2 := by
  by_cases hc : Function.IsConst f
  · have hdeg0 : degree f = 0 := by
      refine Nat.le_zero.1 (degree_le_iff_mem_lowDegree.2 ?_)
      have heq : (fun x : BitString n => bitVal ℝ (f x)) =
          fun _ => bitVal ℝ (f (fun _ => false)) :=
        _root_.funext fun x => congrArg (bitVal ℝ) (hc x _)
      rw [heq]
      exact const_mem_lowDegree 0 _
    have hadeg0 : approxDegree (1 / 3) f = 0 :=
      Nat.le_zero.1 (approxDegree_le_degree.trans hdeg0.le)
    rw [hadeg0, hdeg0]
    exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  · have hn :=
      (card_le_thirty_two_mul_maxApproxNdegThird_sq_of_small_ell
        hD hc hℓ₀ hℓ₁ hconst hmin0 hmin1 hsmall).1
    have hdeg : degree f ≤ 32 * maxApproxNdegThird f ^ 2 := (degree_le_card f).trans hn
    exact ⟨approxDegree_le_degree.trans hdeg, hdeg⟩

/-! ### Read-once composition and read-once formulas with symmetric gates (Section 3.6) -/

/-- Variable `i` is relevant for `f` if flipping `i` changes `f` on at least one input. -/
@[expose] def IsRelevant {n : ℕ} (f : BooleanFunction n) (i : Fin n) : Prop :=
  ∃ x : BitString n, f (Function.update x i (!x i)) ≠ f x

/-- If `i` is relevant for `f`, fixing all other variables yields a literal `b ↦ b` or `b ↦ !b`. -/
private theorem exists_fix_eq_lit_of_isRelevant {n : ℕ} {f : BooleanFunction n} {i : Fin n}
    (hi : IsRelevant f i) :
    ∃ (a : BitString n) (neg : Bool),
      ∀ b : Bool, f (Function.update a i b) = if neg then !b else b := by
  obtain ⟨x, hx⟩ := hi
  refine ⟨x, f (Function.update x i false), fun b => ?_⟩
  have hne : f (Function.update x i true) ≠ f (Function.update x i false) := by
    cases hxi : x i with
    | false =>
      rw [hxi, Bool.not_false] at hx
      have hupd : Function.update x i false = x := Function.update_eq_self_iff.2 hxi.symm
      rwa [hupd]
    | true =>
      rw [hxi, Bool.not_true] at hx
      have hupd : Function.update x i true = x := Function.update_eq_self_iff.2 hxi.symm
      rw [hupd]
      exact hx.symm
  cases hf0 : f (Function.update x i false) <;> cases b <;> simp_all

/-- Any non-constant Boolean function on `n` bits has at least one relevant variable. -/
theorem exists_isRelevant_of_not_isConst {n : ℕ} {f : BooleanFunction n}
    (hnc : ¬ Function.IsConst f) : ∃ i : Fin n, IsRelevant f i := by
  by_contra hall
  push Not at hall
  have hfix : ∀ (k : ℕ) (x y : BitString n),
      #(univ.filter fun i : Fin n => x i ≠ y i) = k → f x = f y := by
    intro k
    induction k with
    | zero =>
      intro x y h0
      have heq : x = y := by
        funext i
        by_contra hne
        have : i ∈ univ.filter fun j : Fin n => x j ≠ y j := mem_filter.2 ⟨mem_univ i, hne⟩
        have hpos : 0 < #(univ.filter fun j : Fin n => x j ≠ y j) := card_pos.2 ⟨i, this⟩
        omega
      rw [heq]
    | succ k ih =>
      intro x y hk
      have hne : (univ.filter fun i : Fin n => x i ≠ y i).Nonempty := card_pos.1 (by omega)
      obtain ⟨i, hi⟩ := hne
      have hxy : x i ≠ y i := (mem_filter.1 hi).2
      set x' := Function.update x i (!x i)
      have hfx : f x' = f x := not_ne_iff.1 fun hne => hall i ⟨x, hne⟩
      have hx'i : x' i = y i := by
        simp only [x', Function.update_self]
        cases hx : x i <;> cases hy : y i <;> simp_all
      have hfilt : (univ.filter fun j : Fin n => x' j ≠ y j) =
          (univ.filter fun j : Fin n => x j ≠ y j).erase i := by
        ext j
        by_cases hj : j = i
        · subst hj; simp [hx'i]
        · simp [x', hj]
      have hcard' : #(univ.filter fun j : Fin n => x' j ≠ y j) = k := by
        rw [hfilt, card_erase_of_mem hi, hk]; omega
      rw [← hfx, ih x' y hcard']
  exact hnc fun x y => hfix _ x y rfl

/-- **Lemma `read_once_composition`**: let `h(x¹, ..., xⁿ) = f(g₁(x¹), ..., gₙ(xⁿ))` be a
read-once composition via an index bijection `e : ((i : Fin n) × Fin (m i)) ≃ Fin N`. If every
variable of `f` is relevant and each `g_i` has at least one relevant variable, then for all
`ε ≥ 0`, `M_ε(h) ≥ max(M_ε(f), M_ε(g₁), ..., M_ε(gₙ))`. -/
theorem maxApproxNdeg_readOnceComp_ge {ε : ℝ} (hε : 0 ≤ ε)
    {n N : ℕ} {m : Fin n → ℕ} (e : ((i : Fin n) × Fin (m i)) ≃ Fin N)
    (f : BooleanFunction n) (g : ∀ i : Fin n, BooleanFunction (m i))
    (hf_rel : ∀ i : Fin n, IsRelevant f i)
    (hg_rel : ∀ i : Fin n, ∃ j : Fin (m i), IsRelevant (g i) j) :
    let h : BooleanFunction N :=
      fun x => f (fun i => g i (fun j => x (e ⟨i, j⟩)))
    maxApproxNdeg ε f ≤ maxApproxNdeg ε h ∧
      ∀ i : Fin n, maxApproxNdeg ε (g i) ≤ maxApproxNdeg ε h := by
  intro h
  constructor
  · -- Embed `f` into `h` by restricting each `g i` to a single relevant literal.
    choose j₀ hj₀ using hg_rel
    have hex_lit : ∀ i : Fin n, ∃ (a : BitString (m i)) (neg : Bool),
        ∀ b : Bool, g i (Function.update a (j₀ i) b) = if neg then !b else b :=
      fun i => exists_fix_eq_lit_of_isRelevant (hj₀ i)
    choose a neg ha using hex_lit
    let σ' : ((i : Fin n) × Fin (m i)) → LiteralSubst n := fun ⟨i, j⟩ =>
      if j = j₀ i then LiteralSubst.lit i (neg i) else LiteralSubst.const (a i j)
    let σ : Fin N → LiteralSubst n := fun p => σ' (e.symm p)
    have hcomp : (fun y => h (applySubst σ y)) = f := by
      funext y
      simp only [h]
      congr 1
      funext i
      have harg : (fun j => applySubst σ y (e ⟨i, j⟩)) =
          Function.update (a i) (j₀ i) (if neg i then !y i else y i) := by
        funext j
        have hσ : σ (e ⟨i, j⟩) = σ' ⟨i, j⟩ := by simp only [σ, Equiv.symm_apply_apply]
        simp only [applySubst_apply, hσ, σ']
        by_cases hj : j = j₀ i
        · subst hj; simp
        · simp [hj]
      rw [harg, ha i]
      cases neg i <;> simp
    rw [← hcomp]
    exact maxApproxNdeg_comp_subst_le hε h σ
  · -- Embed each `g k` into `h` by fixing all other blocks `i ≠ k` to constants.
    intro k
    obtain ⟨z, neg_f, hz⟩ := exists_fix_eq_lit_of_isRelevant (hf_rel k)
    have hex_val : ∀ (i : Fin n) (b : Bool), ∃ w : BitString (m i), g i w = b := by
      intro i b
      obtain ⟨j, hj⟩ := hg_rel i
      obtain ⟨a, neg, ha⟩ := exists_fix_eq_lit_of_isRelevant hj
      refine ⟨Function.update a j (if neg then !b else b), ?_⟩
      rw [ha]
      cases neg <;> cases b <;> rfl
    choose w hw using fun i : Fin n => hex_val i (z i)
    let σ' : ((i : Fin n) × Fin (m i)) → LiteralSubst (m k) := fun ⟨i, j⟩ =>
      if hi : i = k then LiteralSubst.lit (hi ▸ j) false
      else LiteralSubst.const (w i j)
    let σ : Fin N → LiteralSubst (m k) := fun p => σ' (e.symm p)
    have hcomp : (fun y => h (applySubst σ y)) = if neg_f then negBool (g k) else g k := by
      funext y
      have hvec : (fun i => g i (fun j => applySubst σ y (e ⟨i, j⟩))) =
          Function.update z k (g k y) := by
        funext i
        by_cases hi : i = k
        · subst hi
          simp only [Function.update_self]
          congr 1
          funext j
          have hσ : σ (e ⟨i, j⟩) = σ' ⟨i, j⟩ := by simp only [σ, Equiv.symm_apply_apply]
          simp [applySubst_apply, hσ, σ']
        · rw [Function.update_of_ne hi, ← hw i]
          congr 1
          funext j
          have hσ : σ (e ⟨i, j⟩) = σ' ⟨i, j⟩ := by simp only [σ, Equiv.symm_apply_apply]
          simp [applySubst_apply, hσ, σ', hi]
      simp only [h, hvec, hz]
      cases neg_f <;> simp [negBool_apply]
    have hle := maxApproxNdeg_comp_subst_le hε h σ
    rw [hcomp] at hle
    cases neg_f
    · simpa using hle
    · simpa [maxApproxNdeg_not] using hle

/-- A Boolean formula built from input literals and arbitrary symmetric gates. -/
inductive SymFormula (n : ℕ) where
  | var (i : Fin n) (neg : Bool)
  | gate {k : ℕ} (g : BooleanFunction k) (hg : g.IsSymmetric) (children : Fin k → SymFormula n)

/-- Evaluation of a symmetric-gate formula. -/
@[expose] def SymFormula.eval {n : ℕ} : SymFormula n → BooleanFunction n
  | .var i neg => fun x => if neg then !x i else x i
  | .gate g _ ch => fun x => g (fun j => (ch j).eval x)

/-- Depth of a symmetric-gate formula (0 for a single literal). -/
@[expose] def SymFormula.depth {n : ℕ} : SymFormula n → ℕ
  | .var _ _ => 0
  | .gate _ _ ch => 1 + univ.sup fun j => (ch j).depth

/-- Set of input variables appearing in a symmetric-gate formula. -/
@[expose] def SymFormula.vars {n : ℕ} : SymFormula n → Finset (Fin n)
  | .var i _ => {i}
  | .gate _ _ ch => univ.biUnion fun j => (ch j).vars

/-- A formula is read-once if every gate's children depend on pairwise disjoint variable sets. -/
@[expose] def SymFormula.IsReadOnce {n : ℕ} : SymFormula n → Prop
  | .var _ _ => True
  | .gate _ _ ch =>
      (∀ j, (ch j).IsReadOnce) ∧ ∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (ch j₁).vars (ch j₂).vars

theorem SymFormula.eval_var {n : ℕ} (i : Fin n) (neg : Bool) (x : BitString n) :
    (SymFormula.var i neg).eval x = if neg then !x i else x i := rfl

theorem SymFormula.eval_gate {n k : ℕ} (g : BooleanFunction k) (hg : g.IsSymmetric)
    (ch : Fin k → SymFormula n) (x : BitString n) :
    (SymFormula.gate g hg ch).eval x = g (fun j => (ch j).eval x) := rfl

theorem SymFormula.depth_var {n : ℕ} (i : Fin n) (neg : Bool) :
    (SymFormula.var i neg).depth = 0 := rfl

theorem SymFormula.depth_gate {n k : ℕ} (g : BooleanFunction k) (hg : g.IsSymmetric)
    (ch : Fin k → SymFormula n) :
    (SymFormula.gate g hg ch).depth = 1 + univ.sup fun j => (ch j).depth := rfl

theorem SymFormula.vars_var {n : ℕ} (i : Fin n) (neg : Bool) :
    (SymFormula.var i neg).vars = {i} := rfl

theorem SymFormula.vars_gate {n k : ℕ} (g : BooleanFunction k) (hg : g.IsSymmetric)
    (ch : Fin k → SymFormula n) :
    (SymFormula.gate g hg ch).vars = univ.biUnion fun j => (ch j).vars := rfl

theorem SymFormula.isReadOnce_var {n : ℕ} (i : Fin n) (neg : Bool) :
    (SymFormula.var i neg).IsReadOnce := trivial

theorem SymFormula.isReadOnce_gate {n k : ℕ} {g : BooleanFunction k} {hg : g.IsSymmetric}
    {ch : Fin k → SymFormula n}
    (h1 : ∀ j, (ch j).IsReadOnce)
    (h2 : ∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (ch j₁).vars (ch j₂).vars) :
    (SymFormula.gate g hg ch).IsReadOnce := ⟨h1, h2⟩

/-- Evaluation of `t` depends only on variables in `t.vars`. -/
private theorem SymFormula.eval_eq_of_eq_on_vars {n : ℕ} :
    ∀ (t : SymFormula n) {x y : BitString n},
      (∀ i ∈ t.vars, x i = y i) → t.eval x = t.eval y
  | .var i neg, x, y, h => by
    simp only [SymFormula.eval, h i (by simp [SymFormula.vars])]
  | .gate g hg ch, x, y, h => by
    simp only [SymFormula.eval]
    congr 1
    funext j
    exact (ch j).eval_eq_of_eq_on_vars fun i hi =>
      h i (mem_biUnion.2 ⟨j, mem_univ j, hi⟩)

/-- Degree bound for composing any Boolean function `g` with `k` Boolean functions `h_j`:
`deg(x ↦ g(h_1(x), ..., h_k(x))) ≤ ∑ j, deg(h_j)`. -/
private theorem degree_comp_le_sum {n k : ℕ} (g : BooleanFunction k)
    (h : Fin k → BooleanFunction n) :
    degree (fun x => g (fun j => h j x)) ≤ ∑ j : Fin k, degree (h j) := by
  have hg_mem : (fun y : BitString k => bitVal ℝ (g y)) ∈ lowDegree ℝ (Fin k) k :=
    degree_le_iff_mem_lowDegree.1 (degree_le_card g)
  have hcomp_mem : (fun x : BitString n => bitVal ℝ (g (fun j => h j x))) ∈
      lowDegree ℝ (Fin n) (∑ j : Fin k, degree (h j)) := by
    suffices hsub : ∀ p : BitString k → ℝ, p ∈ lowDegree ℝ (Fin k) k →
        (fun x => p (fun j => h j x)) ∈ lowDegree ℝ (Fin n) (∑ j : Fin k, degree (h j)) from
      hsub _ hg_mem
    intro p hp
    induction hp using Submodule.span_induction with
    | mem q hq =>
      obtain ⟨S, _, rfl⟩ := hq
      have hprod : (fun x : BitString n => monomial ℝ S (fun j => h j x)) =
          ∏ j ∈ S, fun x => bitVal ℝ (h j x) := by
        funext x; rw [Finset.prod_apply]; rfl
      rw [hprod]
      have hdeg_S : ∀ T : Finset (Fin k),
          (∏ j ∈ T, fun x => bitVal ℝ (h j x)) ∈ lowDegree ℝ (Fin n) (∑ j ∈ T, degree (h j)) := by
        intro T
        induction T using Finset.induction_on with
        | empty =>
          rw [prod_empty, sum_empty]
          exact const_mem_lowDegree (R := ℝ) (ι := Fin n) 0 (1 : ℝ)
        | insert a s ha ih =>
          rw [prod_insert ha, sum_insert ha]
          exact mul_mem_lowDegree (degree_le_iff_mem_lowDegree.1 le_rfl) ih
      exact lowDegree_mono (sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _) (hdeg_S S)
    | zero => exact Submodule.zero_mem _
    | add _ _ _ _ ih1 ih2 => exact Submodule.add_mem _ ih1 ih2
    | smul c _ _ ih => exact Submodule.smul_mem _ c ih
  exact degree_le_iff_mem_lowDegree.2 hcomp_mem

/-- Every variable of a non-constant symmetric Boolean function is relevant. -/
private theorem isRelevant_of_isSymmetric_not_isConst {k : ℕ} {g : BooleanFunction k}
    (hg : g.IsSymmetric) (hnc : ¬ Function.IsConst g) (j : Fin k) :
    IsRelevant g j := by
  obtain ⟨D, hD_sym⟩ := hg.exists_eq_comp_weight
  have hD : ∀ x, g x = D (weight x) := fun x => (hD_sym x).symm
  have hex : ∃ w < k, D w ≠ D (w + 1) := by
    by_contra hall
    push Not at hall
    have hconst : ∀ w ≤ k, D w = D 0 := by
      intro w hw
      induction w with
      | zero => rfl
      | succ w ih => rw [← hall w (by omega), ih (by omega)]
    exact hnc fun x y => by
      have hx : weight x ≤ k := (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)
      have hy : weight y ≤ k := (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)
      rw [hD x, hD y, hconst _ hx, hconst _ hy]
  obtain ⟨w, hwk, hDw⟩ := hex
  -- Pick `w` indices in `univ.erase j`
  have hcard_er : #(univ.erase j) = k - 1 := by simp
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq (s := univ.erase j) (n := w) (by omega)
  let x : BitString k := fun i => decide (i ∈ S)
  have hxj : x j = false := by
    have hjnot : j ∉ S := fun hj => (mem_erase.1 (hSsub hj)).1 rfl
    simp [x, hjnot]
  have hwx : weight x = w := by
    have : (univ.filter fun i : Fin k => x i = true) = S := by
      ext i; simp [x]
    rw [weight, this, hScard]
  have hstep : IsMonotoneStep x (Function.update x j (!x j)) := ⟨j, hxj, by simp [hxj]⟩
  refine ⟨x, ?_⟩
  rw [hD _, hD x, hstep.weight_eq, hwx]
  exact hDw.symm

/-- **Lemma `read_once`** (exact integer form): for every read-once formula `t` with symmetric
gates, `deg(t.eval) ≤ (512 * M(t.eval)⁶)^(t.depth)`. -/
theorem degree_le_pow_depth_of_symReadOnce {n : ℕ} (t : SymFormula n) (hro : t.IsReadOnce) :
    degree t.eval ≤ (512 * maxApproxNdegThird t.eval ^ 6) ^ t.depth := by
  induction t with
  | var i neg =>
    have h1 : degree (SymFormula.var i neg).eval ≤ 1 := by
      rw [degree_le_iff_mem_lowDegree]
      cases neg
      · exact bitVal_mem_lowDegree i
      · have heq : (fun x : BitString n => bitVal ℝ (!x i)) = 1 - fun x => bitVal ℝ (x i) := by
          funext x; simp [bitVal_not]
        simpa [SymFormula.eval, heq] using one_sub_mem_lowDegree (bitVal_mem_lowDegree i)
    simpa [SymFormula.depth] using h1
  | @gate k g hg ch ih =>
    classical
    set f := (SymFormula.gate g hg ch).eval
    set d := (SymFormula.gate g hg ch).depth
    set M := maxApproxNdegThird f
    by_cases hconst : Function.IsConst f
    · have h0 : degree f = 0 := by
        obtain ⟨b, hb⟩ := hconst.exists_eq_const
        rw [hb]
        exact Nat.le_zero.1 (degree_le_iff_mem_lowDegree.2 (const_mem_lowDegree 0 (bitVal ℝ b)))
      omega
    have hM1 : 1 ≤ M :=
      (one_le_approxNdeg_of_not_isConst (by norm_num) (by norm_num) hconst).trans (le_max_left _ _)
    have hB1 : 1 ≤ 512 * M ^ 6 := by
      have : 1 ≤ M ^ 6 := one_le_pow₀ hM1
      omega
    obtain ⟨hro_ch, hdisj⟩ := hro
    -- Partition children into constant and non-constant subformulas
    let NC : Finset (Fin k) := univ.filter fun j => ¬ Function.IsConst (ch j).eval
    let eNC : Fin #NC ≃ NC := (Fintype.equivOfCardEq (by simp)).symm
    let cVal : Fin k → Bool := fun j => (ch j).eval (botBit n)
    have hcVal : ∀ j, j ∉ NC → ∀ x, (ch j).eval x = cVal j := fun j hj x => by
      simp only [NC, mem_filter, mem_univ, true_and, not_not] at hj
      exact hj x (botBit n)
    let g' : BooleanFunction #NC := fun y =>
      g (fun j => if hj : j ∈ NC then y (eNC.symm ⟨j, hj⟩) else cVal j)
    have hg'_sym : g'.IsSymmetric := by
      obtain ⟨D, hD⟩ := hg.exists_eq_comp_weight
      intro y₁ y₂ hwy
      simp only [g']
      rw [← hD _, ← hD _]
      congr 1
      have hsplit : ∀ y : BitString #NC,
          weight (fun j => if hj : j ∈ NC then y (eNC.symm ⟨j, hj⟩) else cVal j) =
            weight y + #(univ.filter fun j : Fin k => j ∉ NC ∧ cVal j = true) := by
        intro y
        set A := univ.filter fun j : Fin k =>
          (if hj : j ∈ NC then y (eNC.symm ⟨j, hj⟩) else cVal j) = true
        set A₁ := A.filter fun j => j ∈ NC
        set A₂ := A.filter fun j => j ∉ NC
        have hpart : #A = #A₁ + #A₂ := (card_filter_add_card_filter_not _).symm
        have h1 : #A₁ = weight y := by
          have himg : (univ.filter fun r : Fin #NC => y r = true).image (fun r => (eNC r).1) =
              A₁ := by
            ext j
            simp only [mem_image, mem_filter, mem_univ, true_and, A₁, A]
            constructor
            · rintro ⟨r, hry, rfl⟩
              have hmem : (eNC r).1 ∈ NC := (eNC r).2
              have hsymm : eNC.symm ⟨(eNC r).1, hmem⟩ = r := by
                change eNC.symm (eNC r) = r; exact eNC.symm_apply_apply r
              exact ⟨by simp [hmem, hsymm, hry], hmem⟩
            · rintro ⟨hyj, hjNC⟩
              simp only [hjNC, ↓reduceDIte] at hyj
              exact ⟨eNC.symm ⟨j, hjNC⟩, hyj, by simp⟩
          rw [weight, ← himg,
            card_image_of_injective _ fun r₁ r₂ h => eNC.injective (Subtype.ext h)]
        have h2 : A₂ = univ.filter fun j : Fin k => j ∉ NC ∧ cVal j = true := by
          ext j
          by_cases hj : j ∈ NC <;> simp [A₂, A, hj]
        rw [weight, hpart, h1, h2]
      rw [hsplit y₁, hsplit y₂, hwy]
    have hf_eq : ∀ x, f x = g' (fun r : Fin #NC => (ch (eNC r).1).eval x) := fun x => by
      simp only [f, SymFormula.eval, g']
      congr 1
      funext j
      by_cases hj : j ∈ NC
      · simp [hj]
      · simp [hj, hcVal j hj x]
    have hg'_nc : ¬ Function.IsConst g' := fun hc => hconst fun x y => by
      rw [hf_eq x, hf_eq y]
      exact hc (fun r => (ch (eNC r).1).eval x) (fun r => (ch (eNC r).1).eval y)
    -- Each non-constant child `ch (eNC r).1` has a relevant variable inside its `vars`!
    have hex_ch_lit : ∀ r : Fin #NC,
        ∃ (v : Fin n) (a : BitString n) (neg : Bool),
          v ∈ (ch (eNC r).1).vars ∧
          ∀ b : Bool, (ch (eNC r).1).eval (Function.update a v b) = if neg then !b else b := by
      intro r
      have hr_nc : ¬ Function.IsConst (ch (eNC r).1).eval := (mem_filter.1 (eNC r).2).2
      obtain ⟨v, hv⟩ := exists_isRelevant_of_not_isConst hr_nc
      have hv_vars : v ∈ (ch (eNC r).1).vars := by
        by_contra hvnot
        obtain ⟨x, hx⟩ := hv
        exact hx ((ch (eNC r).1).eval_eq_of_eq_on_vars fun i hi => by
          have hne : i ≠ v := fun heq => hvnot (heq ▸ hi)
          simp [hne])
      obtain ⟨a, neg, ha⟩ := exists_fix_eq_lit_of_isRelevant hv
      exact ⟨v, a, neg, hv_vars, ha⟩
    choose v_ch a_ch neg_ch hv_ch ha_ch using hex_ch_lit
    -- Embed `g'` into `f` via a literal substitution on the disjoint variable sets of `NC`.
    have hM_g' : maxApproxNdegThird g' ≤ M := by
      let σ : Fin n → LiteralSubst #NC := fun i =>
        if h : ∃ r : Fin #NC, i ∈ (ch (eNC r).1).vars then
          let r := Classical.choose h
          if i = v_ch r then LiteralSubst.lit r (neg_ch r) else LiteralSubst.const (a_ch r i)
        else LiteralSubst.const false
      have hcomp : (fun y => f (applySubst σ y)) = g' := by
        funext y
        rw [hf_eq]
        have harg : (fun r : Fin #NC => (ch (eNC r).1).eval (applySubst σ y)) = y := by
          funext r
          have hagree : ∀ i ∈ (ch (eNC r).1).vars,
              applySubst σ y i =
                Function.update (a_ch r) (v_ch r) (if neg_ch r then !y r else y r) i := by
            intro i hi
            have hex : ∃ r' : Fin #NC, i ∈ (ch (eNC r').1).vars := ⟨r, hi⟩
            have hr_eq : Classical.choose hex = r := by
              by_contra hne
              have he_ne : (eNC (Classical.choose hex)).1 ≠ (eNC r).1 := fun h =>
                hne (eNC.injective (Subtype.ext h))
              exact Finset.disjoint_left.1 (hdisj _ _ he_ne) (Classical.choose_spec hex) hi
            simp only [applySubst_apply, σ, hex, ↓reduceDIte, hr_eq]
            by_cases hiv : i = v_ch r
            · subst hiv; simp
            · simp [hiv]
          rw [(ch (eNC r).1).eval_eq_of_eq_on_vars hagree, ha_ch r]
          cases neg_ch r <;> simp
        rw [harg]
      rw [← hcomp]
      exact maxApproxNdeg_comp_subst_le (by norm_num) f σ
    have hNC_le : #NC ≤ 512 * M ^ 6 := by
      have hlin := (linear_lower_bound_of_isSymmetric_not_isConst hg'_sym hg'_nc).2.2
      have hpow : maxApproxNdegThird g' ^ 6 ≤ M ^ 6 := Nat.pow_le_pow_left hM_g' 6
      omega
    -- Embed each non-constant child `ch (eNC r₀).1` into `f` using relevance of `r₀` in `g'`.
    have hM_ch : ∀ r₀ : Fin #NC, maxApproxNdegThird (ch (eNC r₀).1).eval ≤ M := by
      intro r₀
      have hrel := isRelevant_of_isSymmetric_not_isConst hg'_sym hg'_nc r₀
      obtain ⟨z, neg_g, hz⟩ := exists_fix_eq_lit_of_isRelevant hrel
      have hex_w : ∀ r : Fin #NC, ∃ w : BitString n, (ch (eNC r).1).eval w = z r := fun r => by
        refine ⟨Function.update (a_ch r) (v_ch r) (if neg_ch r then !z r else z r), ?_⟩
        rw [ha_ch r]
        cases neg_ch r <;> cases z r <;> rfl
      choose w_ch hw_ch using hex_w
      let σ : Fin n → LiteralSubst n := fun i =>
        if h : ∃ r : Fin #NC, i ∈ (ch (eNC r).1).vars then
          let r := Classical.choose h
          if r = r₀ then LiteralSubst.lit i false else LiteralSubst.const (w_ch r i)
        else LiteralSubst.const false
      have hcomp : (fun y => f (applySubst σ y)) =
          if neg_g then negBool (ch (eNC r₀).1).eval else (ch (eNC r₀).1).eval := by
        funext y
        rw [hf_eq]
        have hvec : (fun r : Fin #NC => (ch (eNC r).1).eval (applySubst σ y)) =
            Function.update z r₀ ((ch (eNC r₀).1).eval y) := by
          funext r
          by_cases hr : r = r₀
          · subst hr
            simp only [Function.update_self]
            refine (ch (eNC r).1).eval_eq_of_eq_on_vars fun i hi => ?_
            have hex : ∃ r' : Fin #NC, i ∈ (ch (eNC r').1).vars := ⟨r, hi⟩
            have hr_eq : Classical.choose hex = r := by
              by_contra hne
              have he_ne : (eNC (Classical.choose hex)).1 ≠ (eNC r).1 := fun h =>
                hne (eNC.injective (Subtype.ext h))
              exact Finset.disjoint_left.1 (hdisj _ _ he_ne) (Classical.choose_spec hex) hi
            simp [applySubst_apply, σ, hex, hr_eq]
          · rw [Function.update_of_ne hr, ← hw_ch r]
            refine (ch (eNC r).1).eval_eq_of_eq_on_vars fun i hi => ?_
            have hex : ∃ r' : Fin #NC, i ∈ (ch (eNC r').1).vars := ⟨r, hi⟩
            have hr_eq : Classical.choose hex = r := by
              by_contra hne
              have he_ne : (eNC (Classical.choose hex)).1 ≠ (eNC r).1 := fun h =>
                hne (eNC.injective (Subtype.ext h))
              exact Finset.disjoint_left.1 (hdisj _ _ he_ne) (Classical.choose_spec hex) hi
            simp [applySubst_apply, σ, hex, hr_eq, hr]
        rw [hvec, hz]
        cases neg_g <;> simp [negBool_apply]
      have hle := maxApproxNdeg_comp_subst_le (ε := 1 / 3) (by norm_num) f σ
      rw [hcomp] at hle
      cases neg_g
      · exact hle
      · simp only [↓reduceIte, maxApproxNdeg_not] at hle; exact hle
    -- Combine via `degree_comp_le_sum` and the inductive hypothesis on each child in `NC`.
    have hdeg_sum : degree f ≤ ∑ r : Fin #NC, degree (ch (eNC r).1).eval := by
      have heq : f = fun x => g' (fun r => (ch (eNC r).1).eval x) := _root_.funext hf_eq
      rw [heq]
      exact degree_comp_le_sum g' fun r => (ch (eNC r).1).eval
    have hch_bound : ∀ r : Fin #NC, degree (ch (eNC r).1).eval ≤ (512 * M ^ 6) ^ (d - 1) := by
      intro r
      have hih := ih (eNC r).1 (hro_ch (eNC r).1)
      have hbase : 512 * maxApproxNdegThird (ch (eNC r).1).eval ^ 6 ≤ 512 * M ^ 6 :=
        Nat.mul_le_mul_left 512 (Nat.pow_le_pow_left (hM_ch r) 6)
      have hdep : (ch (eNC r).1).depth ≤ d - 1 := by
        have hle : (ch (eNC r).1).depth ≤ univ.sup fun j => (ch j).depth :=
          Finset.le_sup (f := fun j => (ch j).depth) (mem_univ (eNC r).1)
        simp only [d, SymFormula.depth]
        omega
      calc degree (ch (eNC r).1).eval
          ≤ (512 * maxApproxNdegThird (ch (eNC r).1).eval ^ 6) ^ (ch (eNC r).1).depth := hih
        _ ≤ (512 * M ^ 6) ^ (ch (eNC r).1).depth := Nat.pow_le_pow_left hbase _
        _ ≤ (512 * M ^ 6) ^ (d - 1) := Nat.pow_le_pow_right hB1 hdep
    have hd_pos : 1 ≤ d := by simp [d, SymFormula.depth]
    calc degree f ≤ ∑ r : Fin #NC, degree (ch (eNC r).1).eval := hdeg_sum
      _ ≤ ∑ _r : Fin #NC, (512 * M ^ 6) ^ (d - 1) := sum_le_sum fun r _ => hch_bound r
      _ = #NC * (512 * M ^ 6) ^ (d - 1) := by simp
      _ ≤ (512 * M ^ 6) * (512 * M ^ 6) ^ (d - 1) := Nat.mul_le_mul_right _ hNC_le
      _ = (512 * M ^ 6) ^ d := by
          rw [← pow_succ', Nat.sub_add_cancel hd_pos]

/-- **Lemma `read_once`** (asymptotic real-exponent form): for every read-once formula `t` with
symmetric gates and depth `d ≥ 1`,
`M(t.eval) ≥ (1 / (2 * √2)) * deg(t.eval)^(1 / (6 * d))`. -/
theorem maxApproxNdegThird_ge_rpow_of_symReadOnce {n : ℕ} (t : SymFormula n) (hro : t.IsReadOnce)
    (hd : 1 ≤ t.depth) :
    (1 / (2 * √2)) * (degree t.eval : ℝ) ^ (1 / (6 * (t.depth : ℝ))) ≤
      (maxApproxNdegThird t.eval : ℝ) := by
  have hnat := degree_le_pow_depth_of_symReadOnce t hro
  have hR : (degree t.eval : ℝ) ≤ (512 * (maxApproxNdegThird t.eval : ℝ) ^ 6) ^ t.depth := by
    exact_mod_cast hnat
  have hdR : (0 : ℝ) < 6 * (t.depth : ℝ) := by positivity
  have hexp_nn : (0 : ℝ) ≤ 1 / (6 * (t.depth : ℝ)) := by positivity
  have hbase_nn : (0 : ℝ) ≤ 512 * (maxApproxNdegThird t.eval : ℝ) ^ 6 := by positivity
  have hpow : (degree t.eval : ℝ) ^ (1 / (6 * (t.depth : ℝ))) ≤
      ((512 * (maxApproxNdegThird t.eval : ℝ) ^ 6) ^ t.depth) ^ (1 / (6 * (t.depth : ℝ))) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hR hexp_nn
  have h512 : (512 : ℝ) = (2 * √2) ^ (6 : ℕ) := by
    have hsq : (2 * √2) ^ (2 : ℕ) = 8 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    symm
    calc (2 * √2) ^ (6 : ℕ) = ((2 * √2) ^ (2 : ℕ)) ^ (3 : ℕ) := by ring
      _ = 8 ^ (3 : ℕ) := by rw [hsq]
      _ = 512 := by norm_num
  have h2s2_pos : (0 : ℝ) < 2 * √2 := by positivity
  have hM_nn : (0 : ℝ) ≤ (maxApproxNdegThird t.eval : ℝ) := Nat.cast_nonneg _
  have hprod_nn : (0 : ℝ) ≤ 2 * √2 * (maxApproxNdegThird t.eval : ℝ) := by positivity
  have hrew : (512 * (maxApproxNdegThird t.eval : ℝ) ^ 6) ^ t.depth =
      (2 * √2 * (maxApproxNdegThird t.eval : ℝ)) ^ (6 * t.depth) := by
    rw [h512, ← mul_pow, ← pow_mul]
  rw [hrew, ← Real.rpow_natCast, ← Real.rpow_mul hprod_nn] at hpow
  have hmul1 : ((6 * t.depth : ℕ) : ℝ) * (1 / (6 * (t.depth : ℝ))) = 1 := by
    push_cast
    have hdne : (t.depth : ℝ) ≠ 0 := by exact_mod_cast (show t.depth ≠ 0 by omega)
    field_simp [hdne]
  rw [hmul1, Real.rpow_one] at hpow
  rw [one_div, inv_mul_le_iff₀ h2s2_pos]
  exact hpow

end Papers.arxiv_2605_23336
