module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zixuan Xu, "Affine Subspace Statistics in
   the Hypercube", arXiv:2604.13402 (v1), https://arxiv.org/abs/2604.13402v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_13402.Prelims

import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-!
# Turán Upper Bound for Axis-Aligned Subcube Statistics

This module formalizes the Turán graph-theoretic upper bound on $\lambda(d + 2, d, s)$ and
$\lambda(d, s)$ cited in Zixuan Xu's *Affine Subspace Statistics in the Hypercube*
(`arXiv:2604.13402v1`).

## Main declarations

- `maxSubcubeStat_add_two_le_turan`: Turán upper bound
  $\lambda(d + 2, d, s) \le (1 - (4s - 1)^{-1})(1 + (d + 1)^{-1})$ for $1 < s$.
- `subcubeLimit_le_turan`: asymptotic upper bound
  $\lambda(d, s) \le \lambda(d + 2, d, s) \le (1 - (4s - 1)^{-1})(1 + (d + 1)^{-1})$
  for $1 < s$.

## Source correspondence

- Zixuan Xu, *Affine Subspace Statistics in the Hypercube*, `arXiv:2604.13402v1`:
  - Section 1.1 (`\label{thm:AAG}` Item 2): `maxSubcubeStat_add_two_le_turan`,
    `subcubeLimit_le_turan`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_13402

private lemma zmod2_cases : ∀ a : ZMod 2, a = 0 ∨ a = 1
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr rfl

private noncomputable def fixedSet {n : ℕ} (c : Subcube (Fin n)) : Finset (Fin n) :=
  Finset.univ \ (Subcube.isFiniteDim_of_finite c).freeFinset

private lemma mem_fixedSet_iff {n : ℕ} {c : Subcube (Fin n)} {i : Fin n} :
    i ∈ fixedSet c ↔ c i ≠ none := by
  rw [fixedSet, Finset.mem_sdiff, Subcube.mem_freeFinset_iff]; simp

private lemma fixedSet_mem_powersetCard {d : ℕ} {c : Subcube (Fin (d + 2))}
    (hc : c ∈ subcubeFinset (d + 2) d) :
    fixedSet c ∈ (Finset.univ : Finset (Fin (d + 2))).powersetCard 2 := by
  rw [Finset.mem_powersetCard]
  refine ⟨Finset.sdiff_subset, ?_⟩
  rw [fixedSet, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
    (Subcube.isFiniteDim_of_finite c).card_freeFinset, mem_subcubeFinset.mp hc]
  omega

private def qSub {d : ℕ} (i j : Fin (d + 2)) (a b : Bool) : Subcube (Fin (d + 2)) :=
  ⟨fun k ↦ if k = i then some a else if k = j then some b else none⟩

private lemma qSub_mem_subcubeFinset {d : ℕ} {i j : Fin (d + 2)} (hij : i ≠ j) (a b : Bool) :
    qSub i j a b ∈ subcubeFinset (d + 2) d ∧ fixedSet (qSub i j a b) = {i, j} := by
  have hfix : fixedSet (qSub i j a b) = {i, j} := by
    ext k; rw [mem_fixedSet_iff, Finset.mem_insert, Finset.mem_singleton]
    change (if k = i then some a else if k = j then some b else none) ≠ none ↔ k = i ∨ k = j
    by_cases hki : k = i <;> by_cases hkj : k = j <;> simp [hki, hkj, hij.symm]
  have hfree : (Subcube.isFiniteDim_of_finite (qSub i j a b)).freeFinset =
      Finset.univ \ ({i, j} : Finset (Fin (d + 2))) := by
    ext k
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Subcube.mem_freeFinset_iff]
    change (if k = i then some a else if k = j then some b else none) = none ↔
      k ∈ Finset.univ ∧ ¬ (k = i ∨ k = j)
    by_cases hki : k = i <;> by_cases hkj : k = j <;> simp [hki, hkj, hij.symm]
  refine ⟨?_, hfix⟩
  rw [mem_subcubeFinset, ← (Subcube.isFiniteDim_of_finite (qSub i j a b)).card_freeFinset, hfree,
    Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, Finset.card_pair hij]
  omega

private lemma qSub_inj {d : ℕ} {i j : Fin (d + 2)} (hij : i ≠ j) {a₁ b₁ a₂ b₂ : Bool}
    (h : qSub i j a₁ b₁ = qSub i j a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have hi := congrArg (fun c : Subcube (Fin (d + 2)) ↦ c i) h
  have hj := congrArg (fun c : Subcube (Fin (d + 2)) ↦ c j) h
  change (if i = i then some a₁ else if i = j then some b₁ else none) =
      (if i = i then some a₂ else if i = j then some b₂ else none) at hi
  change (if j = i then some a₁ else if j = j then some b₁ else none) =
      (if j = i then some a₂ else if j = j then some b₂ else none) at hj
  simp only [↓reduceIte, hij.symm, Option.some.injEq] at hi hj; exact ⟨hi, hj⟩

private lemma mem_subcubeToF2_qSub {d : ℕ} {i j : Fin (d + 2)} (hij : i ≠ j) (a b : Bool)
    (x : F2Vec (d + 2)) :
    x ∈ subcubeToF2 (d + 2) (qSub i j a b) ↔
      x i = BooleanFunction.boolEquivZMod2 a ∧ x j = BooleanFunction.boolEquivZMod2 b := by
  rw [mem_subcubeToF2_iff_forall]
  refine ⟨fun hx ↦ ⟨hx i a (by change (if i = i then some a else _) = some a; simp),
      hx j b (by change (if j = i then some a else _) = some b; simp [hij.symm])⟩,
    fun ⟨hxi, hxj⟩ k c hkc ↦ ?_⟩
  change (if k = i then some a else if k = j then some b else none) = some c at hkc
  by_cases hki : k = i
  · subst hki; simp only [↓reduceIte, Option.some.injEq] at hkc; rw [← hkc, hxi]
  · by_cases hkj : k = j
    · subst hkj; simp only [hki, ↓reduceIte, Option.some.injEq] at hkc; rw [← hkc, hxj]
    · simp [hki, hkj] at hkc

private lemma eq_qSub_of_fixedSet {d : ℕ} {i j : Fin (d + 2)} (hij : i ≠ j)
    {c : Subcube (Fin (d + 2))} (hfix : fixedSet c = {i, j}) :
    ∃ a b : Bool, c = qSub i j a b := by
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp
    (mem_fixedSet_iff.mp (hfix ▸ Finset.mem_insert_self i {j}))
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp
    (mem_fixedSet_iff.mp (hfix ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j)))
  refine ⟨a, b, ?_⟩
  cases c with
  | mk coeff =>
    have ha' : coeff i = some a := ha; have hb' : coeff j = some b := hb
    congr 1; funext k
    by_cases hki : k = i
    · simp [hki, ha']
    · by_cases hkj : k = j
      · simp [hkj, hij.symm, hb']
      · have hk_none : coeff k = none := by
          by_contra hne
          have hmem : k ∈ fixedSet (⟨coeff⟩ : Subcube (Fin (d + 2))) := mem_fixedSet_iff.mpr hne
          rw [hfix, Finset.mem_insert, Finset.mem_singleton] at hmem
          exact hmem.elim hki hkj
        simp [hki, hkj, hk_none]

private lemma card_fiber_fixedSet_filter {d : ℕ} {i j : Fin (d + 2)} (hij : i ≠ j)
    (p : Subcube (Fin (d + 2)) → Prop) [DecidablePred p] :
    ((subcubeFinset (d + 2) d).filter (fun c ↦ fixedSet c = {i, j} ∧ p c)).card =
      ((Finset.univ : Finset (Bool × Bool)).filter (fun ab ↦ p (qSub i j ab.1 ab.2))).card := by
  classical
  refine (Finset.card_bij (fun ab _ ↦ qSub i j ab.1 ab.2) ?_ ?_ ?_).symm
  · intro ab hab; have hq := qSub_mem_subcubeFinset hij ab.1 ab.2
    exact Finset.mem_filter.mpr ⟨hq.1, hq.2, (Finset.mem_filter.mp hab).2⟩
  · intro ab₁ _ ab₂ _ heq; exact Prod.ext (qSub_inj hij heq).1 (qSub_inj hij heq).2
  · intro c hc; rw [Finset.mem_filter] at hc
    obtain ⟨a, b, rfl⟩ := eq_qSub_of_fixedSet hij hc.2.1
    exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc.2.2⟩, rfl⟩

private lemma card_boolProd_filter_eq_sum {Q : Bool × Bool → Prop} [DecidablePred Q] :
    ((Finset.univ : Finset (Bool × Bool)).filter Q).card =
      (if Q (false, false) then 1 else 0) + (if Q (false, true) then 1 else 0) +
        (if Q (true, false) then 1 else 0) + (if Q (true, true) then 1 else 0) := by
  rw [Finset.card_filter, Fintype.sum_prod_type]; simp only [Fintype.sum_bool]; omega

private lemma card_good_fixedSet_pair {d s : ℕ} (A : Finset (F2Vec (d + 2)))
    {i j : Fin (d + 2)} (hij : i ≠ j) :
    ((subcubeFinset (d + 2) d).filter (fun c ↦
        (A ∩ subcubeToF2 (d + 2) c).card = s ∧ fixedSet c = {i, j})).card =
      (if (A.filter (fun x ↦ x i = 0 ∧ x j = 0)).card = s then 1 else 0) +
        (if (A.filter (fun x ↦ x i = 0 ∧ x j = 1)).card = s then 1 else 0) +
        (if (A.filter (fun x ↦ x i = 1 ∧ x j = 0)).card = s then 1 else 0) +
        (if (A.filter (fun x ↦ x i = 1 ∧ x j = 1)).card = s then 1 else 0) := by
  have hord :
      (subcubeFinset (d + 2) d).filter
          (fun c ↦ (A ∩ subcubeToF2 (d + 2) c).card = s ∧ fixedSet c = {i, j}) =
        (subcubeFinset (d + 2) d).filter
          (fun c ↦ fixedSet c = {i, j} ∧ (A ∩ subcubeToF2 (d + 2) c).card = s) := by
    ext c; simp only [Finset.mem_filter]; tauto
  have hcnt : ∀ (a b : Bool) (u v : ZMod 2),
      BooleanFunction.boolEquivZMod2 a = u → BooleanFunction.boolEquivZMod2 b = v →
      (A ∩ subcubeToF2 (d + 2) (qSub i j a b)).card =
        (A.filter (fun x ↦ x i = u ∧ x j = v)).card := fun a b u v ha hb ↦ by
    congr 1; ext x
    simp only [Finset.mem_inter, Finset.mem_filter, mem_subcubeToF2_qSub hij, ha, hb]
  rw [hord, card_fiber_fixedSet_filter hij (fun c ↦ (A ∩ subcubeToF2 (d + 2) c).card = s),
    card_boolProd_filter_eq_sum,
    hcnt false false 0 0 rfl rfl,
    hcnt false true 0 1 rfl rfl,
    hcnt true false 1 0 rfl rfl,
    hcnt true true 1 1 rfl rfl]

private lemma pair_count_bounds {c00 c01 c10 c11 s : ℕ} :
    let tot := (if c00 = s then 1 else 0) + (if c01 = s then 1 else 0) +
      (if c10 = s then 1 else 0) + (if c11 = s then 1 else 0)
    (c00 + c01 + c10 + c11 ≠ 4 * s → tot ≤ 3) ∧
      (c00 + c01 + c10 + c11 = 4 * s → c10 + c11 ≠ 2 * s → tot ≤ 2) ∧
      (c00 + c01 + c10 + c11 = 4 * s → c01 + c11 ≠ 2 * s → tot ≤ 2) ∧
      (c00 + c01 + c10 + c11 = 4 * s → c10 + c11 = 2 * s → c01 + c11 = 2 * s →
        c11 ≠ s → tot = 0) := by
  refine ⟨fun h ↦ ?_, fun h1 h2 ↦ ?_, fun h1 h2 ↦ ?_, fun h1 h2 h3 h4 ↦ ?_⟩ <;> split_ifs <;> omega

private lemma card_filter_pair_sum_eq {d : ℕ} (A : Finset (F2Vec (d + 2))) (i j : Fin (d + 2)) :
    (A.filter (fun x ↦ x i = 0 ∧ x j = 0)).card +
        (A.filter (fun x ↦ x i = 0 ∧ x j = 1)).card +
        (A.filter (fun x ↦ x i = 1 ∧ x j = 0)).card +
        (A.filter (fun x ↦ x i = 1 ∧ x j = 1)).card = A.card ∧
      (A.filter (fun x ↦ x i = 1 ∧ x j = 0)).card +
        (A.filter (fun x ↦ x i = 1 ∧ x j = 1)).card = (A.filter (fun x ↦ x i = 1)).card ∧
      (A.filter (fun x ↦ x i = 0 ∧ x j = 1)).card +
        (A.filter (fun x ↦ x i = 1 ∧ x j = 1)).card = (A.filter (fun x ↦ x j = 1)).card := by
  have hsplit : ∀ (S : Finset (F2Vec (d + 2))) (k : Fin (d + 2)),
      (S.filter (fun x ↦ x k = 0)).card + (S.filter (fun x ↦ x k = 1)).card = S.card :=
    fun S k ↦ by
    have h1 : S.filter (fun x ↦ ¬ x k = 0) = S.filter (fun x ↦ x k = 1) := by
      ext x; simp only [Finset.mem_filter]
      exact ⟨fun ⟨hx, hk⟩ ↦ ⟨hx, (zmod2_cases (x k)).resolve_left hk⟩,
        fun ⟨hx, hk⟩ ↦ ⟨hx, by rw [hk]; decide⟩⟩
    rw [← h1, Finset.card_filter_add_card_filter_not]
  have hand : ∀ (k l : Fin (d + 2)) (a b : ZMod 2),
      (A.filter (fun x ↦ x k = a)).filter (fun x ↦ x l = b) =
        A.filter (fun x ↦ x k = a ∧ x l = b) := fun k l a b ↦ by
    ext x; simp only [Finset.mem_filter, and_assoc]
  have hrow0 := hsplit (A.filter (fun x ↦ x i = 0)) j
  have hrow1 := hsplit (A.filter (fun x ↦ x i = 1)) j
  have hcol1 := hsplit (A.filter (fun x ↦ x j = 1)) i
  rw [hand, hand] at hrow0 hrow1
  have hc0 : (A.filter (fun x ↦ x j = 1)).filter (fun x ↦ x i = 0) =
      A.filter (fun x ↦ x i = 0 ∧ x j = 1) := by ext x; simp only [Finset.mem_filter]; tauto
  have hc1 : (A.filter (fun x ↦ x j = 1)).filter (fun x ↦ x i = 1) =
      A.filter (fun x ↦ x i = 1 ∧ x j = 1) := by ext x; simp only [Finset.mem_filter]; tauto
  rw [hc0, hc1] at hcol1; exact ⟨by linarith [hsplit A i], hrow1, hcol1⟩

private def balFinset {d s : ℕ} (A : Finset (F2Vec (d + 2))) : Finset (Fin (d + 2)) :=
  Finset.univ.filter (fun i ↦ (A.filter (fun x ↦ x i = 1)).card = 2 * s)

private lemma mem_balFinset {d s : ℕ} {A : Finset (F2Vec (d + 2))} {i : Fin (d + 2)} :
    i ∈ balFinset (s := s) A ↔ (A.filter (fun x ↦ x i = 1)).card = 2 * s := by
  simp [balFinset]

private def balGraph {d s : ℕ} (A : Finset (F2Vec (d + 2))) :
    SimpleGraph (balFinset (s := s) A) where
  Adj i j := i ≠ j ∧ (A.filter (fun x ↦ x i.1 = 1 ∧ x j.1 = 1)).card = s
  symm := ⟨fun i j h ↦ ⟨h.1.symm, by
    have hfilt :
        A.filter (fun x ↦ x j.1 = 1 ∧ x i.1 = 1) =
          A.filter (fun x ↦ x i.1 = 1 ∧ x j.1 = 1) := by
      ext x; simp only [Finset.mem_filter]; tauto
    rw [hfilt]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma cliqueFree_balGraph {d s : ℕ} (hs : 0 < s) (A : Finset (F2Vec (d + 2)))
    (hA : A.card = 4 * s) : (balGraph (s := s) A).CliqueFree (4 * s) := by
  classical
  intro t ht
  let φ : (↥A → ℝ) →ₗ[ℝ] ℝ := ∑ x : ↥A, LinearMap.proj x
  have hApos : (0 : ℝ) < A.card := by rw [hA]; positivity
  have hrange : LinearMap.range φ = ⊤ := eq_top_iff.mpr fun r _ ↦ ⟨fun _ ↦ r / (A.card : ℝ), by
    simp only [φ, LinearMap.sum_apply, LinearMap.proj_apply, Finset.sum_const, Finset.card_univ,
      Fintype.card_coe, nsmul_eq_mul]
    exact mul_div_cancel₀ r hApos.ne'⟩
  have hfinW : Module.finrank ℝ (LinearMap.ker φ) = 4 * s - 1 := by
    have hrk := LinearMap.finrank_range_add_finrank_ker φ
    rw [hrange, finrank_top, Module.finrank_self, Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe, hA] at hrk; omega
  have hsub_cnt : ∀ (p : F2Vec (d + 2) → Prop) [DecidablePred p],
      ((Finset.univ : Finset ↥A).filter fun x ↦ p x.1).card = (A.filter p).card := fun p _ ↦
    Finset.card_bij (fun x _ ↦ x.1)
      (fun x hx ↦ Finset.mem_filter.mpr ⟨x.2, (Finset.mem_filter.mp hx).2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun x hx ↦ ⟨⟨x, (Finset.mem_filter.mp hx).1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩, rfl⟩)
  let u : balFinset (s := s) A → (↥A → ℝ) := fun i x ↦ if x.1 i.1 = 1 then 1 else -1
  have hu_mem : ∀ i, u i ∈ LinearMap.ker φ := fun i ↦ by
    rw [LinearMap.mem_ker]
    have hpt : ∀ x : ↥A, u i x = 2 * (if x.1 i.1 = 1 then (1 : ℝ) else 0) - 1 := fun x ↦ by
      dsimp only [u]; split_ifs <;> norm_num
    have hcnt : ((Finset.univ : Finset ↥A).filter (fun x ↦ x.1 i.1 = 1)).card = 2 * s := by
      convert (hsub_cnt (fun y ↦ y i.1 = 1)).trans (mem_balFinset.mp i.2)
    simp only [φ, LinearMap.sum_apply, LinearMap.proj_apply, hpt, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_boole, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one, Fintype.card_coe, hcnt, hA]; push_cast; ring
  have hself : ∀ i, ∑ x : ↥A, u i x * u i x = 4 * (s : ℝ) := fun i ↦ by
    have h1 : ∀ x : ↥A, u i x * u i x = 1 := fun x ↦ by dsimp only [u]; split_ifs <;> norm_num
    simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_coe, hA, nsmul_eq_mul, mul_one]
    push_cast; rfl
  have horth : ∀ i j, (balGraph (s := s) A).Adj i j → ∑ x : ↥A, u i x * u j x = 0 :=
    fun i j hij ↦ by
    have hpt : ∀ x : ↥A, u i x * u j x =
        4 * (if x.1 i.1 = 1 ∧ x.1 j.1 = 1 then (1 : ℝ) else 0) -
          2 * (if x.1 i.1 = 1 then (1 : ℝ) else 0) -
          2 * (if x.1 j.1 = 1 then (1 : ℝ) else 0) + 1 := fun x ↦ by
      dsimp only [u]
      by_cases hi : x.1 i.1 = 1 <;> by_cases hj : x.1 j.1 = 1 <;> simp [hi, hj] <;> norm_num
    have hcnt_pair :
        ((Finset.univ : Finset ↥A).filter (fun x ↦ x.1 i.1 = 1 ∧ x.1 j.1 = 1)).card = s := by
      convert (hsub_cnt (fun y ↦ y i.1 = 1 ∧ y j.1 = 1)).trans hij.2
    have hcnt_i : ((Finset.univ : Finset ↥A).filter (fun x ↦ x.1 i.1 = 1)).card = 2 * s := by
      convert (hsub_cnt (fun y ↦ y i.1 = 1)).trans (mem_balFinset.mp i.2)
    have hcnt_j : ((Finset.univ : Finset ↥A).filter (fun x ↦ x.1 j.1 = 1)).card = 2 * s := by
      convert (hsub_cnt (fun y ↦ y j.1 = 1)).trans (mem_balFinset.mp j.2)
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_boole, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      Fintype.card_coe, hcnt_pair, hcnt_i, hcnt_j, hA]; push_cast; ring
  let v : ↥t → LinearMap.ker φ := fun i ↦ ⟨u i.1, hu_mem i.1⟩
  have hv_li : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]; intro c hc i₀
    have hdot := congrArg (fun w : LinearMap.ker φ ↦ ∑ x : ↥A, (w : ↥A → ℝ) x * u i₀.1 x) hc
    simp only [ZeroMemClass.coe_zero, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
      Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, v] at hdot
    have hswap : (∑ x : ↥A, (∑ i : ↥t, c i * u i.1 x) * u i₀.1 x) =
        ∑ i : ↥t, c i * ∑ x : ↥A, u i.1 x * u i₀.1 x := by
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring
    have hsingle : (∑ i : ↥t, c i * ∑ x : ↥A, u i.1 x * u i₀.1 x) = c i₀ * (4 * (s : ℝ)) := by
      rw [Finset.sum_eq_single i₀]
      · rw [hself i₀.1]
      · intro i _ hne
        exact mul_eq_zero_of_right _ (horth i.1 i₀.1 (ht.1 i.2 i₀.2 (fun h ↦ hne (Subtype.ext h))))
      · intro hno; exact (hno (Finset.mem_univ i₀)).elim
    rw [hswap, hsingle] at hdot; exact (mul_eq_zero.mp hdot).resolve_right (by positivity)
  have hle := hv_li.fintype_card_le_finrank
  rw [Fintype.card_coe, ht.card_eq, hfinW] at hle; omega

private lemma turan_real_bound {d s good edge bal : ℕ} (hs1 : 1 < s) (hble : bal ≤ d + 2)
    (hturan : 2 * (4 * s - 1) * edge ≤ (4 * s - 2) * bal ^ 2)
    (hgood : good ≤ 4 * edge + 2 * ((d + 2).choose 2 - bal.choose 2)) :
    (good : ℝ) / (2 * (((d : ℝ) + 2) * ((d : ℝ) + 1))) ≤
      (1 - 1 / (4 * (s : ℝ) - 1)) * (1 + 1 / ((d : ℝ) + 1)) := by
  have hs2 : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
  have h4s_pos : (0 : ℝ) < 4 * (s : ℝ) - 1 := by linarith
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hden_pos : (0 : ℝ) < 2 * (((d : ℝ) + 2) * ((d : ℝ) + 1)) := by positivity
  have hch_le : 2 * bal.choose 2 ≤ 2 * (d + 2).choose 2 :=
    Nat.mul_le_mul_left 2 (Nat.choose_le_choose 2 hble)
  have hch2_real : ∀ n : ℕ, ((2 * n.choose 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := fun n ↦ by
    rcases n with _ | m
    · simp
    · have hdvd : 2 ∣ (m + 1) * m := by
        simpa [Nat.add_sub_cancel] using (Nat.even_mul_pred_self (m + 1)).two_dvd
      rw [Nat.choose_two_right, show m + 1 - 1 = m by omega, mul_comm 2, Nat.div_mul_cancel hdvd]
      push_cast; ring
  have hgood_real :
      (good : ℝ) ≤ 4 * (edge : ℝ) +
        (((d : ℝ) + 2) * ((d : ℝ) + 1) - (bal : ℝ) * ((bal : ℝ) - 1)) := by
    have h1 : (good : ℝ) ≤ 4 * (edge : ℝ) +
        ((2 * (d + 2).choose 2 - 2 * bal.choose 2 : ℕ) : ℝ) := by
      exact_mod_cast (by simpa only [Nat.mul_sub] using hgood :
        good ≤ 4 * edge + (2 * (d + 2).choose 2 - 2 * bal.choose 2))
    rw [Nat.cast_sub hch_le, hch2_real (d + 2), hch2_real bal] at h1
    push_cast at h1; linarith [h1]
  have hturan_real :
      2 * (4 * (s : ℝ) - 1) * (edge : ℝ) ≤ (4 * (s : ℝ) - 2) * (bal : ℝ) ^ 2 := by
    have hnat : ((2 * (4 * s - 1) * edge : ℕ) : ℝ) ≤ (((4 * s - 2) * bal ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast hturan
    push_cast [show 1 ≤ 4 * s by omega, show 2 ≤ 4 * s by omega] at hnat; exact hnat
  have hN : (bal : ℝ) ≤ (d : ℝ) + 2 := by exact_mod_cast hble
  have hb0 : (0 : ℝ) ≤ (bal : ℝ) := Nat.cast_nonneg _
  have hmul_poly :
      (4 * (s : ℝ) - 1) * (good : ℝ) ≤ 2 * (4 * (s : ℝ) - 2) * ((d : ℝ) + 2) ^ 2 := by
    have hstep1 :
        (4 * (s : ℝ) - 1) * (good : ℝ) ≤ 2 * (4 * (s : ℝ) - 2) * (bal : ℝ) ^ 2 +
          (4 * (s : ℝ) - 1) * (((d : ℝ) + 2) * ((d : ℝ) + 1) - (bal : ℝ) * ((bal : ℝ) - 1)) := by
      nlinarith
    have hsq : 0 ≤ ((d : ℝ) + 2) ^ 2 - (bal : ℝ) ^ 2 := by nlinarith
    have hpoly : (4 * (s : ℝ) - 3) * (((d : ℝ) + 2) ^ 2 - (bal : ℝ) ^ 2) +
        (4 * (s : ℝ) - 1) * (((d : ℝ) + 2) - (bal : ℝ)) ≥ 0 := by nlinarith
    linarith
  have hprod_eq :
      (1 - 1 / (4 * (s : ℝ) - 1)) * (1 + 1 / ((d : ℝ) + 1)) *
          (2 * (((d : ℝ) + 2) * ((d : ℝ) + 1))) * (4 * (s : ℝ) - 1) =
        2 * (4 * (s : ℝ) - 2) * ((d : ℝ) + 2) ^ 2 := by
    field_simp [h4s_pos.ne', hd1_pos.ne']; ring
  rw [div_le_iff₀ hden_pos]
  exact le_of_mul_le_mul_right (by linarith [hmul_poly, hprod_eq]) h4s_pos

private lemma good_subcubes_case_bal {d s : ℕ} (hs1 : 1 < s) (A : Finset (F2Vec (d + 2)))
    (hA : A.card = 4 * s)
    (hden_card : (subcubeFinset (d + 2) d).card = 2 * ((d + 2) * (d + 1))) :
    (((subcubeFinset (d + 2) d).filter
        (fun c ↦ (A ∩ subcubeToF2 (d + 2) c).card = s)).card : ℝ) /
        ((subcubeFinset (d + 2) d).card : ℝ) ≤
      (1 - 1 / (4 * (s : ℝ) - 1)) * (1 + 1 / ((d : ℝ) + 1)) := by
  classical
  let bal := balFinset (s := s) A
  let G := balGraph (s := s) A
  have hturan_nat : 2 * (4 * s - 1) * G.edgeFinset.card ≤ (4 * s - 2) * bal.card ^ 2 := by
    have hcf' : G.CliqueFree (4 * s - 1 + 1) := by
      simpa [show 4 * s - 1 + 1 = 4 * s by omega] using
        cliqueFree_balGraph (by omega : 0 < s) A hA
    have h2 := SimpleGraph.mul_turanNumber_le (n := Fintype.card bal) (r := 4 * s - 1)
    rw [Fintype.card_coe, show 4 * s - 1 - 1 = 4 * s - 2 by omega] at h2
    have h1 := Nat.mul_le_mul_left (2 * (4 * s - 1)) hcf'.card_edgeFinset_le
    rw [Fintype.card_coe] at h1
    exact h1.trans h2
  let good := (subcubeFinset (d + 2) d).filter (fun c ↦ (A ∩ subcubeToF2 (d + 2) c).card = s)
  let pairs := (Finset.univ : Finset (Fin (d + 2))).powersetCard 2
  let goodBalP : Finset (Finset (Fin (d + 2))) :=
    (bal.powersetCard 2).filter (fun P ↦
      ∀ i ∈ P, ∀ j ∈ P, i ≠ j → (A.filter (fun x ↦ x i = 1 ∧ x j = 1)).card = s)
  let φ : Sym2 bal → Finset (Fin (d + 2)) :=
    Sym2.lift ⟨fun a b ↦ {a.1, b.1}, fun _ _ ↦ Finset.pair_comm _ _⟩
  have hEdge_eq : G.edgeFinset.card = goodBalP.card := by
    refine Finset.card_bij (fun e _ ↦ φ e) ?_ ?_ ?_
    · intro e he
      induction e using Sym2.inductionOn with
      | _ a b =>
        have hadj := G.mem_edgeFinset.mp he
        have hne : a.1 ≠ b.1 := fun h ↦ hadj.1 (Subtype.ext h)
        rw [Finset.mem_filter, Finset.mem_powersetCard]
        refine ⟨⟨fun k hk ↦ ?_, Finset.card_pair hne⟩, fun u hu v hv huv ↦ ?_⟩
        · rcases Finset.mem_insert.mp hk with rfl | hm
          · exact a.2
          · rw [Finset.mem_singleton.mp hm]; exact b.2
        · rcases Finset.mem_insert.mp hu with rfl | hu' <;>
            rcases Finset.mem_insert.mp hv with rfl | hv'
          · exact (huv rfl).elim
          · rw [Finset.mem_singleton.mp hv']; exact hadj.2
          · rw [Finset.mem_singleton.mp hu']
            refine Eq.trans ?_ hadj.2; congr 1; ext x; simp only [Finset.mem_filter]; tauto
          · rw [Finset.mem_singleton.mp hu', Finset.mem_singleton.mp hv'] at huv
            exact (huv rfl).elim
    · intro e₁ he₁ e₂ he₂ heq
      induction e₁ using Sym2.inductionOn with
      | _ a₁ b₁ =>
        induction e₂ using Sym2.inductionOn with
        | _ a₂ b₂ =>
          have hne1 : a₁.1 ≠ b₁.1 := fun h ↦ (G.mem_edgeFinset.mp he₁).1 (Subtype.ext h)
          change ({a₁.1, b₁.1} : Finset (Fin (d + 2))) = {a₂.1, b₂.1} at heq
          have ha : a₁.1 ∈ ({a₂.1, b₂.1} : Finset (Fin (d + 2))) :=
            heq ▸ Finset.mem_insert_self _ _
          have hb : b₁.1 ∈ ({a₂.1, b₂.1} : Finset (Fin (d + 2))) :=
            heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          rcases Finset.mem_insert.mp ha with ha' | ha' <;>
            rcases Finset.mem_insert.mp hb with hb' | hb'
          · exact (hne1 (ha'.trans hb'.symm)).elim
          · rw [Subtype.ext ha', Subtype.ext (Finset.mem_singleton.mp hb')]
          · rw [Subtype.ext (Finset.mem_singleton.mp ha'), Subtype.ext hb', Sym2.eq_swap]
          · exact (hne1 ((Finset.mem_singleton.mp ha').trans
              (Finset.mem_singleton.mp hb').symm)).elim
    · intro P hP
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hP
      obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hP.1.2
      refine ⟨s(⟨i, hP.1.1 (Finset.mem_insert_self i {j})⟩,
        ⟨j, hP.1.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self j))⟩),
        G.mem_edgeFinset.mpr ⟨fun h ↦ hij (congrArg Subtype.val h), hP.2 i
          (Finset.mem_insert_self i {j}) j
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self j)) hij⟩, rfl⟩
  have hfib_eq : ∀ P : Finset (Fin (d + 2)),
      (good.filter (fun c ↦ fixedSet c = P)).card =
        ((subcubeFinset (d + 2) d).filter (fun c ↦
          (A ∩ subcubeToF2 (d + 2) c).card = s ∧ fixedSet c = P)).card := fun P ↦ by
    congr 1; ext c; simp only [good, Finset.mem_filter]; tauto
  have hfilter_eq : pairs.filter (· ⊆ bal) = bal.powersetCard 2 := by
    ext P; simp only [pairs, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
      true_and]; tauto
  have hsub_bound :
      ∑ P ∈ pairs.filter (· ⊆ bal), (good.filter (fun c ↦ fixedSet c = P)).card ≤
        4 * goodBalP.card := by
    rw [hfilter_eq]
    calc ∑ P ∈ bal.powersetCard 2, (good.filter (fun c ↦ fixedSet c = P)).card
        ≤ ∑ P ∈ bal.powersetCard 2, if P ∈ goodBalP then 4 else 0 := by
          refine Finset.sum_le_sum fun P hP ↦ ?_
          obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hP).2
          have hbi := mem_balFinset.mp
            ((Finset.mem_powersetCard.mp hP).1 (Finset.mem_insert_self i {j}))
          have hbj := mem_balFinset.mp ((Finset.mem_powersetCard.mp hP).1
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self j)))
          obtain ⟨htot, hr1, hc1⟩ := card_filter_pair_sum_eq A i j
          rw [hfib_eq, card_good_fixedSet_pair A hij]
          by_cases hp : ({i, j} : Finset (Fin (d + 2))) ∈ goodBalP
          · rw [ite_eq_left_iff.mpr (absurd hp)]
            have h1 : ∀ m : ℕ, (if m = s then 1 else 0) ≤ 1 := fun m ↦ by split_ifs <;> omega
            linarith [h1 (A.filter (fun x ↦ x i = 0 ∧ x j = 0)).card,
              h1 (A.filter (fun x ↦ x i = 0 ∧ x j = 1)).card,
              h1 (A.filter (fun x ↦ x i = 1 ∧ x j = 0)).card,
              h1 (A.filter (fun x ↦ x i = 1 ∧ x j = 1)).card]
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hp)]
            have hm_ne : (A.filter (fun x ↦ x i = 1 ∧ x j = 1)).card ≠ s := fun hm ↦ hp <| by
              rw [Finset.mem_filter]; refine ⟨hP, fun a ha b hb hab ↦ ?_⟩
              rcases Finset.mem_insert.mp ha with rfl | ha' <;>
                rcases Finset.mem_insert.mp hb with rfl | hb'
              · exact (hab rfl).elim
              · rw [Finset.mem_singleton.mp hb']; exact hm
              · rw [Finset.mem_singleton.mp ha']
                refine Eq.trans ?_ hm; congr 1; ext x; simp only [Finset.mem_filter]; tauto
              · rw [Finset.mem_singleton.mp ha', Finset.mem_singleton.mp hb'] at hab
                exact (hab rfl).elim
            rw [pair_count_bounds.2.2.2 (htot.trans hA) (hr1.trans hbi) (hc1.trans hbj) hm_ne]
      _ = 4 * goodBalP.card := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
            Finset.inter_eq_right.mpr (Finset.filter_subset _ _), Finset.sum_const,
            smul_eq_mul, mul_comm]
  have hnon_bound :
      ∑ P ∈ pairs.filter (¬ · ⊆ bal), (good.filter (fun c ↦ fixedSet c = P)).card ≤
        2 * ((d + 2).choose 2 - bal.card.choose 2) := by
    have hterm : ∀ P ∈ pairs.filter (¬ · ⊆ bal),
        (good.filter (fun c ↦ fixedSet c = P)).card ≤ 2 := fun P hP ↦ by
      rw [Finset.mem_filter] at hP
      obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hP.1).2
      obtain ⟨htot, hr1, hc1⟩ := card_filter_pair_sum_eq A i j
      rw [hfib_eq, card_good_fixedSet_pair A hij]
      have hnot : i ∉ bal ∨ j ∉ bal := by
        by_contra hall; push Not at hall
        exact hP.2 fun k hk ↦ by
          rcases Finset.mem_insert.mp hk with rfl | hk'
          · exact hall.1
          · rw [Finset.mem_singleton.mp hk']; exact hall.2
      rcases hnot with hi_not | hj_not
      · exact pair_count_bounds.2.1 (htot.trans hA)
          (by rw [hr1]; exact fun h ↦ hi_not (mem_balFinset.mpr h))
      · exact pair_count_bounds.2.2.1 (htot.trans hA)
          (by rw [hc1]; exact fun h ↦ hj_not (mem_balFinset.mpr h))
    have hcard_non : (pairs.filter (¬ · ⊆ bal)).card = (d + 2).choose 2 - bal.card.choose 2 := by
      have hadd := Finset.card_filter_add_card_filter_not (s := pairs) (p := (· ⊆ bal))
      rw [hfilter_eq, Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_univ,
        Fintype.card_fin] at hadd; omega
    calc ∑ P ∈ pairs.filter (¬ · ⊆ bal), (good.filter (fun c ↦ fixedSet c = P)).card
        ≤ ∑ _P ∈ pairs.filter (¬ · ⊆ bal), 2 := Finset.sum_le_sum hterm
      _ = 2 * ((d + 2).choose 2 - bal.card.choose 2) := by
          rw [Finset.sum_const, smul_eq_mul, hcard_non, mul_comm]
  have hgood_fib : good.card = ∑ P ∈ pairs, (good.filter (fun c ↦ fixedSet c = P)).card :=
    Finset.card_eq_sum_card_fiberwise fun c hc ↦
      fixedSet_mem_powersetCard (Finset.mem_filter.mp hc).1
  have hsplit := Finset.sum_filter_add_sum_filter_not pairs (· ⊆ bal)
    (fun P ↦ (good.filter (fun c ↦ fixedSet c = P)).card)
  have hgood_tot : good.card ≤
      4 * G.edgeFinset.card + 2 * ((d + 2).choose 2 - bal.card.choose 2) := by
    rw [hEdge_eq, hgood_fib, ← hsplit]; exact Nat.add_le_add hsub_bound hnon_bound
  have hble : bal.card ≤ d + 2 := (Finset.card_le_univ _).trans_eq (Fintype.card_fin (d + 2))
  have hden_real : ((subcubeFinset (d + 2) d).card : ℝ) =
      2 * (((d : ℝ) + 2) * ((d : ℝ) + 1)) := by rw [hden_card]; push_cast; ring
  change (good.card : ℝ) / ((subcubeFinset (d + 2) d).card : ℝ) ≤ _
  rw [hden_real]; exact turan_real_bound hs1 hble hturan_nat hgood_tot

/-- Turán upper bound (Alon–Axenovich–Goldwasser, Theorem 1.7 Item 2): for `1 < s`,
`maxSubcubeStat (d + 2) d s ≤ (1 - 1 / (4 * s - 1)) * (1 + 1 / (d + 1))`. -/
theorem maxSubcubeStat_add_two_le_turan {d s : ℕ} (hs1 : 1 < s) :
    maxSubcubeStat (d + 2) d s ≤ (1 - 1 / (4 * (s : ℝ) - 1)) * (1 + 1 / ((d : ℝ) + 1)) := by
  classical
  refine maxSubcubeStat_le_iff.mpr fun A ↦ ?_
  have hsub_4ch : (subcubeFinset (d + 2) d).card = 4 * (d + 2).choose 2 := by
    rw [card_subcubeFinset, ← Nat.choose_symm (by omega : d ≤ d + 2), Nat.add_sub_cancel_left]
    ring
  have hden_card : (subcubeFinset (d + 2) d).card = 2 * ((d + 2) * (d + 1)) := by
    rw [hsub_4ch, Nat.choose_two_right, show d + 2 - 1 = d + 1 by omega]
    have hdvd : 2 ∣ (d + 2) * (d + 1) := by
      simpa [Nat.add_sub_cancel] using (Nat.even_mul_pred_self (d + 2)).two_dvd
    rw [show 4 = 2 * 2 by rfl, mul_assoc, Nat.mul_div_cancel' hdvd]
  rw [subcubeStat_eq_div]
  by_cases hA : A.card = 4 * s
  · exact good_subcubes_case_bal hs1 A hA hden_card
  · let good := (subcubeFinset (d + 2) d).filter (fun c ↦ (A ∩ subcubeToF2 (d + 2) c).card = s)
    let pairs := (Finset.univ : Finset (Fin (d + 2))).powersetCard 2
    have hterm : ∀ P ∈ pairs, (good.filter (fun c ↦ fixedSet c = P)).card ≤ 3 := fun P hP ↦ by
      obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hP).2
      obtain ⟨htot, _, _⟩ := card_filter_pair_sum_eq A i j
      have heq : good.filter (fun c ↦ fixedSet c = {i, j}) = (subcubeFinset (d + 2) d).filter
          (fun c ↦ (A ∩ subcubeToF2 (d + 2) c).card = s ∧ fixedSet c = {i, j}) := by
        ext c; simp only [good, Finset.mem_filter]; tauto
      rw [heq, card_good_fixedSet_pair A hij]; exact pair_count_bounds.1 (htot.symm ▸ hA)
    have hgood_le : good.card ≤ 3 * (d + 2).choose 2 := by
      calc good.card
          = ∑ P ∈ pairs, (good.filter (fun c ↦ fixedSet c = P)).card :=
            Finset.card_eq_sum_card_fiberwise fun c hc ↦
              fixedSet_mem_powersetCard (Finset.mem_filter.mp hc).1
        _ ≤ ∑ _P ∈ pairs, 3 := Finset.sum_le_sum hterm
        _ = 3 * (d + 2).choose 2 := by
            rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, Finset.card_univ,
              Fintype.card_fin, mul_comm]
    have hden_pos : (0 : ℝ) < (subcubeFinset (d + 2) d).card :=
      Nat.cast_pos.mpr (card_subcubeFinset_pos (by omega))
    have hle_34 : (good.card : ℝ) / ((subcubeFinset (d + 2) d).card : ℝ) ≤ 3 / 4 := by
      rw [div_le_iff₀ hden_pos]
      have hcast : (good.card : ℝ) ≤ 3 * ((d + 2).choose 2 : ℝ) := by exact_mod_cast hgood_le
      have hcast4 : ((subcubeFinset (d + 2) d).card : ℝ) = 4 * ((d + 2).choose 2 : ℝ) := by
        exact_mod_cast hsub_4ch
      linarith
    have hs2 : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
    have h34_le_a : (3 : ℝ) / 4 ≤ 1 - 1 / (4 * (s : ℝ) - 1) := by
      have hinv : 1 / (4 * (s : ℝ) - 1) ≤ 1 / 7 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    have h1_le_b : 1 ≤ 1 + 1 / ((d : ℝ) + 1) := by
      have : 0 ≤ 1 / ((d : ℝ) + 1) := by positivity
      linarith
    exact hle_34.trans (h34_le_a.trans (le_mul_of_one_le_right (by linarith) h1_le_b))

/-- Turán upper bound on the asymptotic subcube statistic (Alon–Axenovich–Goldwasser,
Theorem 1.7 Item 2): for `1 < s`,
`subcubeLimit d s ≤ maxSubcubeStat (d + 2) d s ≤ (1 - 1 / (4 * s - 1)) * (1 + 1 / (d + 1))`. -/
theorem subcubeLimit_le_turan {d s : ℕ} (hs1 : 1 < s) :
    subcubeLimit d s ≤ maxSubcubeStat (d + 2) d s ∧
      maxSubcubeStat (d + 2) d s ≤ (1 - 1 / (4 * (s : ℝ) - 1)) * (1 + 1 / ((d : ℝ) + 1)) :=
  ⟨subcubeLimit_le_maxSubcubeStat (Nat.le_add_right d 2), maxSubcubeStat_add_two_le_turan hs1⟩

end Papers.arxiv_2604_13402
