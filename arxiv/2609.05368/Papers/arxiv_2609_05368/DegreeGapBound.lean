module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgios Stamoulis, "Integrality Gap Bounds
   for the Goemans-Linial SDP on Finite Abelian Cayley Graphs", arXiv:2609.05368,
   https://arxiv.org/abs/2609.05368v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_05368.CyclicAveraging
public import Papers.arxiv_2609_05368.RegularMultigraphTensor

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Pow

/-!
# Degree-$\sqrt{|S|}$ Goemans–Linial Integrality-Gap Bound and Combined Bound

This module formalizes the Oveis Gharan–Trevisan $O(\sqrt{|S|})$ Goemans–Linial integrality-gap
bound for finite Abelian Cayley graphs via $t$-step lazy-walk cancellation and combines it with the
cyclic-averaging bound $2 \rho(S)$ (Eq. (29)) from `arXiv:2609.05368v1` under
standard Lean axioms:

1. **Translation-averaged SDP metrics & $t$-step lazy walks**: translation-invariant metric
   symmetrization `avDist`, $t$-step lazy-walk multiset `dispMultiset S t` with character Laplacian
   eigenvalues `1 - (1 - λ_χ / 2)^t`, and paired generator cancellation (`±s` difference variance
   and order-2 parity cancellation) giving $O(\sqrt{t / |S|})$ metric growth.
2. **Spectral-to-SDP and sparsest-cut degree bounds**:
   `sqrt_lambda2_le_four_mul_sqrt_card_mul_glSDP` ($\sqrt{\lambda_2(G)} \le 4 \sqrt{|S|} \,
   \mathrm{GL}(G)$), `sparsestCut_le_eight_mul_sqrt_two_mul_sqrt_card_mul_glSDP`
   ($\psi(G) \le 8 \sqrt{2 |S|} \, \mathrm{GL}(G)$), and
   `sparsestCut_div_glSDP_le_eight_mul_sqrt_two_mul_sqrt_card`.
3. **Combined order-versus-degree guarantee (Eq. (29))**:
   `sparsestCut_le_min_maxAvgCycleDist_and_sqrt_card_mul_glSDP` and
   `sparsestCut_div_glSDP_le_min_maxAvgCycleDist_and_sqrt_card`, establishing
   $\psi(G) / \mathrm{GL}(G) \le \min(2 \rho(S),\, 8 \sqrt{2 |S|})$ for every connected finite
   Abelian Cayley multigraph.

## Main declarations

- `Papers.arxiv_2609_05368.sqrt_lambda2_le_four_mul_sqrt_card_mul_glSDP`,
  `Papers.arxiv_2609_05368.sparsestCut_le_eight_mul_sqrt_two_mul_sqrt_card_mul_glSDP`,
  `Papers.arxiv_2609_05368.sparsestCut_div_glSDP_le_eight_mul_sqrt_two_mul_sqrt_card`,
  `Papers.arxiv_2609_05368.sparsestCut_le_min_maxAvgCycleDist_and_sqrt_card_mul_glSDP`,
  `Papers.arxiv_2609_05368.sparsestCut_div_glSDP_le_min_maxAvgCycleDist_and_sqrt_card`

## Source correspondence

Corresponds to `CayleyCharacterGeometry_Final_4_Sept.tex`:
- Section 1.1 (l. 122), Section 1.2 (l. 277), & Section 6.4 (Eq. (29), ll. 1444–1449):
  `sqrt_lambda2_le_four_mul_sqrt_card_mul_glSDP`,
  `sparsestCut_le_eight_mul_sqrt_two_mul_sqrt_card_mul_glSDP`,
  `sparsestCut_div_glSDP_le_eight_mul_sqrt_two_mul_sqrt_card`,
  `sparsestCut_le_min_maxAvgCycleDist_and_sqrt_card_mul_glSDP`,
  `sparsestCut_div_glSDP_le_min_maxAvgCycleDist_and_sqrt_card`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2609_05368

section DegreeGapBound

private lemma card_fin_fun_split {α : Type*} [Fintype α] {k : ℕ} (j : Fin k) :
    Fintype.card (Fin k → α) = Fintype.card α * Fintype.card ({i : Fin k // i ≠ j} → α) := by
  rw [← Fintype.card_prod]; exact Fintype.card_congr (Equiv.piSplitAt j fun _ ↦ α)

private lemma sum_eval_fin_coord {α : Type*} [Fintype α] {k : ℕ} (j : Fin k) (g : α → ℝ) :
    (∑ x : Fin k → α, g (x j)) =
      (Fintype.card ({i : Fin k // i ≠ j} → α) : ℝ) * ∑ u : α, g u := by
  let e := Equiv.piSplitAt j (fun _ ↦ α)
  have he : ∀ u w, e.symm (u, w) j = u := fun u w ↦ by simp [e, Equiv.piSplitAt]
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  simp_rw [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]

private noncomputable def avDist {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]
    (d : Γ → Γ → ℝ) (x y : Γ) : ℝ :=
  (Fintype.card Γ : ℝ)⁻¹ * ∑ z : Γ, d (x + z) (y + z)

private lemma avDist_add_right {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]
    (d : Γ → Γ → ℝ) (x y w : Γ) : avDist d (x + w) (y + w) = avDist d x y := by
  dsimp [avDist]; congr 1
  exact Fintype.sum_equiv (Equiv.addRight w) _ _ fun z ↦ by simp [add_assoc, add_comm w z]

private lemma isGLFeasible_avDist {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] [Nonempty Γ]
    {d : Γ → Γ → ℝ} (hd : IsGLFeasible d) : IsGLFeasible (avDist d) := by
  refine ⟨?_, fun x y z ↦ ?_⟩
  · obtain ⟨m, v, hv⟩ := hd.1
    let c : ℝ := 1 / Real.sqrt (Fintype.card Γ : ℝ)
    let w : Γ → PiLp 2 (fun _ : Γ ↦ EuclideanSpace ℝ (Fin m)) :=
      fun x ↦ WithLp.toLp 2 fun z : Γ ↦ c • v (x + z)
    refine isSquaredEuclidean_of_innerProductSpace w fun x y ↦ ?_
    have hcard : (0 : ℝ) < (Fintype.card Γ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hsq : c ^ 2 = (Fintype.card Γ : ℝ)⁻¹ := by
      dsimp [c]; rw [div_pow, one_pow, Real.sq_sqrt hcard.le, one_div]
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    simp only [w, PiLp.sub_apply, real_inner_self_eq_norm_sq, ← smul_sub, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs, hsq, ← hv, avDist, Finset.mul_sum]
  · simp only [avDist, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) _))
    exact (Finset.sum_le_sum fun w _ ↦ hd.2 (x + w) (y + w) (z + w)).trans_eq
      Finset.sum_add_distrib

private lemma avDist_zsmul_le {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]
    {d : Γ → Γ → ℝ} (hd : IsSemimetric d) (k : ℤ) (a : Γ) :
    avDist d 0 (k • a) ≤ (k.natAbs : ℝ) * avDist d 0 a := by
  have h00 : avDist d 0 0 = 0 := by simp [avDist, hd.2.1]
  have hsym : ∀ x : Γ, avDist d 0 (-x) = avDist d 0 x := fun x ↦ by
    have hs : avDist d 0 (-x) = avDist d (-x) 0 := by
      simp only [avDist]; congr 1; exact Finset.sum_congr rfl fun z _ ↦ hd.2.2.1 _ _
    rw [hs, ← avDist_add_right d (-x) 0 x, neg_add_cancel, zero_add]
  have htri : ∀ x y : Γ, avDist d 0 (x + y) ≤ avDist d 0 x + avDist d 0 y := fun x y ↦ by
    have h1 : avDist d x (x + y) = avDist d 0 y := by
      rw [← avDist_add_right d 0 y x, zero_add, add_comm y x]
    rw [← h1]
    simp only [avDist, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) _))
    exact (Finset.sum_le_sum fun z _ ↦ hd.2.2.2 (0 + z) (x + z) (x + y + z)).trans_eq
      Finset.sum_add_distrib
  have hnat : ∀ n : ℕ, avDist d 0 (n • a) ≤ (n : ℝ) * avDist d 0 a := fun n ↦ by
    induction n with
    | zero => simp [h00]
    | succ n ih =>
      rw [succ_nsmul]
      calc avDist d 0 (n • a + a) ≤ avDist d 0 (n • a) + avDist d 0 a := htri _ _
        _ ≤ (n : ℝ) * avDist d 0 a + avDist d 0 a := by linarith
        _ = ((n + 1 : ℕ) : ℝ) * avDist d 0 a := by push_cast; ring
  cases k with
  | ofNat n => simpa using hnat n
  | negSucc n =>
    rw [Int.negSucc_eq, neg_smul, hsym]
    have hn : (-(n + 1 : ℤ)).natAbs = n + 1 := by omega
    rw [hn]
    exact_mod_cast hnat (n + 1)

private lemma metricDenominator_avDist {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]
    (d : Γ → Γ → ℝ) : metricDenominator (avDist d) = metricDenominator d := by
  by_cases hΓ : Nonempty Γ
  · have hc0 : (Fintype.card Γ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [metricDenominator_def, avDist, ← Finset.mul_sum]
    have hswap : (∑ x : Γ, ∑ y : Γ, ∑ z : Γ, d (x + z) (y + z)) =
        ∑ z : Γ, ∑ x : Γ, ∑ y : Γ, d (x + z) (y + z) := by
      calc ∑ x : Γ, ∑ y : Γ, ∑ z : Γ, d (x + z) (y + z)
          = ∑ x : Γ, ∑ z : Γ, ∑ y : Γ, d (x + z) (y + z) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ z : Γ, ∑ x : Γ, ∑ y : Γ, d (x + z) (y + z) := Finset.sum_comm
    have hinv : ∀ z : Γ, (∑ x : Γ, ∑ y : Γ, d (x + z) (y + z)) = ∑ x : Γ, ∑ y : Γ, d x y := by
      intro z
      have hy : ∀ x : Γ, (∑ y : Γ, d (x + z) (y + z)) = ∑ y : Γ, d (x + z) y := fun x ↦
        sum_add_right_eq (fun y ↦ d (x + z) y) z
      simp_rw [hy]
      exact sum_add_right_eq (fun x ↦ ∑ y : Γ, d x y) z
    rw [hswap]
    simp_rw [hinv, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  · have : IsEmpty Γ := not_nonempty_iff.mp hΓ
    simp [metricDenominator_def, Fintype.card_eq_zero]

private lemma metricNumerator_cayleyMultigraph_eq_avDist {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]
    {S : Multiset Γ} (hS_ne : S ≠ 0) (hS_symm : IsSymmMultiset S) (d : Γ → Γ → ℝ) :
    (cayleyMultigraph S hS_ne hS_symm).metricNumerator d =
      (1 / (S.card : ℝ)) * (S.map (avDist d 0)).sum := by
  rw [metricNumerator_cayleyMultigraph_eq_sum_map]
  refine congr_arg ((1 / (S.card : ℝ)) * ·) (congrArg Multiset.sum <|
    Multiset.map_congr rfl fun s _ ↦ ?_)
  simp only [avDist, zero_add, one_div]
  congr 1; exact Finset.sum_congr rfl fun x _ ↦ by rw [add_comm x s]

private lemma metricNumerator_cayleyMultigraph_avDist {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]
    {S : Multiset Γ} (hS_ne : S ≠ 0) (hS_symm : IsSymmMultiset S) (d : Γ → Γ → ℝ) :
    (cayleyMultigraph S hS_ne hS_symm).metricNumerator (avDist d) =
      (cayleyMultigraph S hS_ne hS_symm).metricNumerator d := by
  obtain ⟨s₀, _⟩ := Multiset.exists_mem_of_ne_zero hS_ne
  have : Nonempty Γ := ⟨s₀⟩
  rw [metricNumerator_cayleyMultigraph_eq_sum_map, metricNumerator_cayleyMultigraph_eq_avDist]
  refine congr_arg ((1 / (S.card : ℝ)) * ·) (congrArg Multiset.sum <|
    Multiset.map_congr rfl fun s _ ↦ ?_)
  have hc0 : (Fintype.card Γ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hconst : ∀ x : Γ, avDist d x (x + s) = avDist d 0 s := fun x ↦ by
    rw [← avDist_add_right d 0 s x, zero_add, add_comm s x]
  simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

private noncomputable def lazyList {Γ : Type*} (S : Multiset Γ) : List Γ := Quot.out S

private lemma lazyList_coe {Γ : Type*} (S : Multiset Γ) : (lazyList S : Multiset Γ) = S :=
  Quot.out_eq S

private lemma length_lazyList {Γ : Type*} (S : Multiset Γ) : (lazyList S).length = S.card := by
  rw [← Multiset.coe_card, lazyList_coe]

private lemma sum_lazyList_get {Γ : Type*} (S : Multiset Γ) (g : Γ → ℝ) :
    (∑ i : Fin (lazyList S).length, g ((lazyList S).get i)) = (S.map g).sum := by
  have hL : ∀ L : List Γ, (∑ i : Fin L.length, g (L.get i)) = (L.map g).sum := fun L ↦ by
    induction L with
    | nil => simp
    | cons a xs ih =>
      dsimp only [List.length_cons]
      rw [Fin.sum_univ_succ, List.map_cons, List.sum_cons, ← ih]
      rfl
  conv_rhs => rw [← lazyList_coe S, Multiset.map_coe, Multiset.sum_coe]
  exact hL (lazyList S)

private lemma multiset_count_eq_sum_ite {Γ : Type*} (M : Multiset Γ) (a : Γ)
    [DecidableEq Γ] : M.count a = (M.map fun x ↦ if x = a then 1 else 0).sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons x T ih =>
    simp only [Multiset.count_cons, Multiset.map_cons, Multiset.sum_cons, ih]
    by_cases h : x = a
    · subst h; simp [add_comm]
    · simp [h, Ne.symm h]

private lemma count_lazyList_get {Γ : Type*} [DecidableEq Γ] (S : Multiset Γ) (a : Γ) :
    (∑ i : Fin (lazyList S).length, if (lazyList S).get i = a then (1 : ℝ) else 0) =
      (S.count a : ℝ) := by
  rw [sum_lazyList_get S (fun x ↦ if x = a then (1 : ℝ) else 0)]
  induction S using Multiset.induction_on with
  | empty => simp
  | cons x T ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.count_cons, Nat.cast_add, ih]
    by_cases hx : x = a
    · subst hx; simp [add_comm]
    · simp [hx, Ne.symm hx]

private noncomputable def lazyStep {Γ : Type*} [AddCommGroup Γ] (S : Multiset Γ)
    (p : Bool × Fin (lazyList S).length) : Γ :=
  if p.1 then (lazyList S).get p.2 else 0

private noncomputable def disp {Γ : Type*} [AddCommGroup Γ] (S : Multiset Γ) (t : ℕ)
    (w : Fin t → Bool × Fin (lazyList S).length) : Γ :=
  ∑ j : Fin t, lazyStep S (w j)

private noncomputable def dispMultiset {Γ : Type*} [AddCommGroup Γ] (S : Multiset Γ)
    (t : ℕ) : Multiset Γ :=
  (Finset.univ : Finset (Fin t → Bool × Fin (lazyList S).length)).val.map (disp S t)

private lemma card_dispMultiset {Γ : Type*} [AddCommGroup Γ] (S : Multiset Γ) (t : ℕ) :
    (dispMultiset S t).card = (2 * S.card) ^ t := by
  simp [dispMultiset, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, length_lazyList]

private lemma dispMultiset_ne_zero {Γ : Type*} [AddCommGroup Γ] {S : Multiset Γ}
    (hS_ne : S ≠ 0) (t : ℕ) : dispMultiset S t ≠ 0 := by
  rw [← Multiset.card_pos, card_dispMultiset]
  exact pow_pos (Nat.mul_pos (by decide) (Multiset.card_pos.mpr hS_ne)) t

private lemma count_univ_val_map {α Γ : Type*} [Fintype α] [DecidableEq Γ] (f : α → Γ) (a : Γ) :
    ((Finset.univ : Finset α).val.map f).count a = ∑ x : α, if f x = a then 1 else 0 := by
  rw [multiset_count_eq_sum_ite, Multiset.map_map]; rfl

private lemma multiset_univ_map_lazyStep {Γ : Type*} [AddCommGroup Γ] (S : Multiset Γ) :
    ((Finset.univ : Finset (Bool × Fin (lazyList S).length)).val.map (lazyStep S)) =
      S + Multiset.replicate S.card (0 : Γ) := by
  classical
  ext a
  rw [Multiset.count_add, Multiset.count_replicate, count_univ_val_map,
    Fintype.sum_prod_type, Fintype.sum_bool]
  have ht : (∑ i : Fin (lazyList S).length, if lazyStep S (true, i) = a then 1 else 0) =
      S.count a := by
    have hR : ((∑ i : Fin (lazyList S).length,
        if (lazyList S).get i = a then (1 : ℝ) else 0) : ℝ) = (S.count a : ℝ) :=
      count_lazyList_get S a
    exact_mod_cast hR
  have hf : (∑ i : Fin (lazyList S).length, if lazyStep S (false, i) = a then 1 else 0) =
      if a = 0 then S.card else 0 := by
    simp only [lazyStep, Bool.false_eq_true, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_ite, mul_one, mul_zero, length_lazyList]
    by_cases h : a = 0 <;> simp [h, eq_comm]
  rw [ht, hf]; by_cases h : a = 0 <;> simp [h, eq_comm]

private lemma dispMultiset_succ {Γ : Type*} [AddCommGroup Γ] (S : Multiset Γ) (t : ℕ) :
    dispMultiset S (t + 1) =
      (S + Multiset.replicate S.card (0 : Γ)).bind fun s ↦ (dispMultiset S t).map (s + ·) := by
  classical
  let P := Bool × Fin (lazyList S).length
  let e : P × (Fin t → P) ≃ (Fin (t + 1) → P) :=
    { toFun := fun pw ↦ Fin.cons pw.1 pw.2
      invFun := fun w ↦ (w 0, fun j ↦ w j.succ)
      left_inv := fun ⟨p, w⟩ ↦ Prod.ext rfl (funext fun _ ↦ rfl)
      right_inv := fun w ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i }
  have he : ∀ (p : P) (w : Fin t → P), disp S (t + 1) (e (p, w)) = lazyStep S p + disp S t w :=
    fun p w ↦ by simp [disp, e, Fin.sum_univ_succ]
  ext a
  rw [ ← multiset_univ_map_lazyStep S, dispMultiset, count_univ_val_map, ← e.sum_comp,
    Fintype.sum_prod_type]
  simp_rw [he]
  rw [Multiset.count_bind, Multiset.map_map]
  simp only [Function.comp_def, dispMultiset, Multiset.map_map]
  simp_rw [count_univ_val_map]
  rfl

private lemma dispMultiset_zero {Γ : Type*} [AddCommGroup Γ] (S : Multiset Γ) :
    dispMultiset S 0 = {(0 : Γ)} := by
  rw [dispMultiset, Finset.univ_unique]; simp [disp]

private lemma isSymmMultiset_dispMultiset {Γ : Type*} [AddCommGroup Γ] {S : Multiset Γ}
    (hS_symm : IsSymmMultiset S) (t : ℕ) : IsSymmMultiset (dispMultiset S t) := by
  classical
  induction t with
  | zero => rw [isSymmMultiset_def, dispMultiset_zero]; simp
  | succ t ih =>
    rw [isSymmMultiset_def, dispMultiset_succ, Multiset.map_bind]
    have hT : (S + Multiset.replicate S.card (0 : Γ)).map (-·) =
        S + Multiset.replicate S.card (0 : Γ) := by
      simp [Multiset.map_add, hS_symm.map_neg]
    calc ((S + Multiset.replicate S.card (0 : Γ)).bind fun s ↦
            ((dispMultiset S t).map (s + ·)).map (-·))
        = (S + Multiset.replicate S.card (0 : Γ)).bind fun s ↦
            (dispMultiset S t).map (-s + ·) := by
          refine Multiset.bind_congr fun r _ ↦ ?_
          rw [Multiset.map_map]
          have hcomp : Neg.neg ∘ (r + ·) = (-r + ·) ∘ Neg.neg := by ext x; simp; abel
          rw [hcomp, ← Multiset.map_map, ih.map_neg]
      _ = ((S + Multiset.replicate S.card (0 : Γ)).map (-·)).bind fun s ↦
            (dispMultiset S t).map (s + ·) := by rw [Multiset.bind_map]
      _ = (S + Multiset.replicate S.card (0 : Γ)).bind fun s ↦
            (dispMultiset S t).map (s + ·) := by rw [hT]

private lemma multiset_map_add_sum_bind {Γ : Type*} [AddCommGroup Γ] (χ : AddChar Γ ℂ)
    (A B : Multiset Γ) :
    ((A.bind fun s ↦ B.map (s + ·)).map fun s ↦ χ s).sum =
      (A.map fun s ↦ χ s).sum * (B.map fun s ↦ χ s).sum := by
  have hm : ∀ a : Γ, (B.map fun x ↦ χ (a + x)).sum = χ a * (B.map fun x ↦ χ x).sum := fun a ↦ by
    induction B using Multiset.induction_on with
    | empty => simp
    | cons b U ihU =>
      rw [Multiset.map_cons, Multiset.sum_cons, χ.map_add_eq_mul, ihU,
        Multiset.map_cons, Multiset.sum_cons, mul_add]
  induction A using Multiset.induction_on with
  | empty => simp
  | cons a T ihA =>
    simp only [Multiset.cons_bind, Multiset.map_add, Multiset.sum_add, Multiset.map_cons,
      Multiset.sum_cons, Multiset.map_map, Function.comp_def, ihA, hm a]
    ring

private lemma charLapEigenvalue_dispMultiset {Γ : Type*} [AddCommGroup Γ] [Finite Γ]
    {S : Multiset Γ} (hS_ne : S ≠ 0) (hS_symm : IsSymmMultiset S) (t : ℕ)
    (χ : AddChar Γ ℂ) :
    charLapEigenvalue (dispMultiset S t) χ =
      1 - (1 - charLapEigenvalue S χ / 2) ^ t := by
  classical
  have hsum_t : ((dispMultiset S t).map fun s ↦ χ s).sum =
      ((2 * S.card : ℝ) : ℂ) ^ t * ((1 - charLapEigenvalue S χ / 2 : ℝ) : ℂ) ^ t := by
    induction t with
    | zero => simp [dispMultiset_zero]
    | succ t ih =>
      have hstep_sum : ((S + Multiset.replicate S.card (0 : Γ)).map fun s ↦ χ s).sum =
          ((2 * S.card : ℝ) : ℂ) * ((1 - charLapEigenvalue S χ / 2 : ℝ) : ℂ) := by
        have hSsum : (S.map fun s ↦ χ s).sum =
            (S.card : ℂ) * (charAdjEigenvalue S χ : ℂ) := by
          have hc := charAdjEigenvalue_coe_eq hS_symm χ
          have hne0 : (S.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Multiset.card_pos.mpr hS_ne).ne'
          calc (S.map fun s ↦ χ s).sum = (S.card : ℂ) * ((1 / (S.card : ℂ)) * _) := by
                field_simp
            _ = (S.card : ℂ) * (charAdjEigenvalue S χ : ℂ) := by rw [hc]
        simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_replicate,
          Multiset.sum_replicate, χ.map_zero_eq_one, nsmul_one, hSsum, charLapEigenvalue_def]
        push_cast; ring
      rw [dispMultiset_succ, multiset_map_add_sum_bind, ih, hstep_sum]
      push_cast; ring
  have hre := congrArg Complex.re hsum_t
  have hc_pos : (0 : ℝ) < (2 * (S.card : ℝ)) ^ t := by
    positivity [Multiset.card_pos.mpr hS_ne]
  have hc0 : (2 * (S.card : ℝ)) ^ t ≠ 0 := hc_pos.ne'
  rw [charLapEigenvalue_eq_one_sub_re, card_dispMultiset]
  have hre' : ((dispMultiset S t).map fun s ↦ (χ s).re).sum =
      (2 * (S.card : ℝ)) ^ t * (1 - charLapEigenvalue S χ / 2) ^ t := by
    have hL : ((dispMultiset S t).map fun s ↦ (χ s).re).sum =
        (((dispMultiset S t).map fun s ↦ χ s).sum).re := by
      induction (dispMultiset S t) using Multiset.induction_on with
      | empty => simp
      | cons a T ih => simp [ih]
    rw [hL, hre]
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hre']
  push_cast
  field_simp [hc0]

private lemma expect_disp_le {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]
    {S : Multiset Γ} (hS_ne : S ≠ 0) (hS_symm : IsSymmMultiset S) (t : ℕ)
    {d : Γ → Γ → ℝ} (hd : IsGLFeasible d) :
    ((dispMultiset S t).map (avDist d 0)).sum / ((dispMultiset S t).card : ℝ) ≤
      Real.sqrt ((t : ℝ) / (S.card : ℝ)) * (S.map (avDist d 0)).sum := by
  classical
  let L := lazyList S
  let P := Bool × Fin L.length
  let W := Fin t → P
  let idx := Fintype.equivFin Γ
  let G0 : Finset Γ := Finset.univ.filter fun a ↦ a = -a
  let Gpos : Finset Γ := Finset.univ.filter fun a ↦ idx a < idx (-a)
  let Gneg : Finset Γ := Finset.univ.filter fun a ↦ idx (-a) < idx a
  let cnt : W → Γ → ℕ := fun w a ↦
    (Finset.univ.filter fun j : Fin t ↦ (w j).1 = true ∧ L.get (w j).2 = a).card
  have hW_card : Fintype.card W = (2 * S.card) ^ t := by
    simp [W, P, L, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, length_lazyList]
  have hW_pos : (0 : ℝ) < (Fintype.card W : ℝ) := by
    rw [hW_card]
    exact_mod_cast pow_pos (Nat.mul_pos (by decide) (Multiset.card_pos.mpr hS_ne)) t
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Multiset.card_pos.mpr hS_ne)
  have hsum_disp : ((dispMultiset S t).map (avDist d 0)).sum =
      ∑ w : W, avDist d 0 (disp S t w) := by
    simp only [dispMultiset, W, P, L, Multiset.map_map, Function.comp_def]
    rfl
  have hdisp_split : ∀ w : W, disp S t w =
      (∑ a ∈ G0, ((cnt w a % 2 : ℕ) : ℤ) • a) +
      ∑ a ∈ Gpos, ((cnt w a : ℤ) - cnt w (-a)) • a := fun w ↦ by
    have hstep : disp S t w = ∑ a : Γ, (cnt w a : ℤ) • a := by
      have h1 : ∀ j : Fin t, lazyStep S (w j) =
          ∑ a : Γ, if (w j).1 = true ∧ L.get (w j).2 = a then a else 0 := fun j ↦ by
        by_cases hb : (w j).1 = true <;> simp [lazyStep, L, hb]
      simp_rw [disp, h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp [cnt, Finset.sum_ite]
    have hdisj01 : Disjoint G0 Gpos := Finset.disjoint_left.mpr fun a h0 h1 ↦ by
      have ha0 : a = -a := (Finset.mem_filter.mp h0).2
      have ha1 : idx a < idx (-a) := (Finset.mem_filter.mp h1).2
      rw [← ha0] at ha1; omega
    have hdisj02 : Disjoint (G0 ∪ Gpos) Gneg := Finset.disjoint_left.mpr fun a h01 h2 ↦ by
      have ha2 : idx (-a) < idx a := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h01 with h0 | h1
      · have ha0 : a = -a := (Finset.mem_filter.mp h0).2
        rw [← ha0] at ha2; omega
      · have ha1 : idx a < idx (-a) := (Finset.mem_filter.mp h1).2
        omega
    have hunion : G0 ∪ Gpos ∪ Gneg = Finset.univ := by
      ext a; simp only [G0, Gpos, Gneg, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]
      rcases lt_trichotomy (idx a) (idx (-a)) with h | h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inl (idx.injective h))
      · exact Or.inr h
    rw [hstep, ← hunion, Finset.sum_union hdisj02, Finset.sum_union hdisj01]
    have h0_eq : ∑ a ∈ G0, (cnt w a : ℤ) • a = ∑ a ∈ G0, ((cnt w a % 2 : ℕ) : ℤ) • a := by
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have h2a : (2 : ℤ) • a = 0 := by
        have hneg : a = -a := (Finset.mem_filter.mp ha).2
        rw [two_zsmul]; nth_rw 2 [hneg]; exact add_neg_cancel a
      have hdiv : (cnt w a : ℤ) = 2 * (cnt w a / 2 : ℕ) + (cnt w a % 2 : ℕ) := by omega
      rw [hdiv, add_smul, mul_smul, smul_comm, h2a, smul_zero, zero_add]
    have hneg_eq : ∑ a ∈ Gneg, (cnt w a : ℤ) • a = ∑ a ∈ Gpos, (-(cnt w (-a) : ℤ)) • a :=
      Finset.sum_bij (fun a _ ↦ -a)
        (fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa using (Finset.mem_filter.mp ha).2⟩)
        (fun a₁ _ a₂ _ h ↦ neg_injective h)
        (fun a ha ↦ ⟨-a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa using (Finset.mem_filter.mp ha).2⟩, neg_neg a⟩)
        (fun a _ ↦ by simp [neg_smul, smul_neg])
    rw [h0_eq, hneg_eq, add_assoc, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun a _ ↦ by rw [← add_smul, sub_eq_add_neg]
  have hav_le : ∀ w : W, avDist d 0 (disp S t w) ≤
      (∑ a ∈ G0, ((cnt w a % 2 : ℕ) : ℝ) * avDist d 0 a) +
      ∑ a ∈ Gpos, |(cnt w a : ℝ) - (cnt w (-a) : ℝ)| * avDist d 0 a := fun w ↦ by
    have htri : ∀ (s : Finset Γ) (f : Γ → Γ),
        avDist d 0 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, avDist d 0 (f i) := by
      intro s f
      induction s using Finset.induction_on with
      | empty => simp [avDist, hd.isSemimetric.2.1]
      | @insert i s hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi]
        have h2 : avDist d 0 (f i + ∑ j ∈ s, f j) ≤
            avDist d 0 (f i) + avDist d 0 (∑ j ∈ s, f j) := by
          have hadd : avDist d (f i) (f i + ∑ j ∈ s, f j) = avDist d 0 (∑ j ∈ s, f j) := by
            rw [← avDist_add_right d 0 (∑ j ∈ s, f j) (f i), zero_add, add_comm]
          rw [← hadd]
          simp only [avDist, ← mul_add]
          exact mul_le_mul_of_nonneg_left
            ((Finset.sum_le_sum fun z _ ↦ hd.2 _ _ _).trans_eq Finset.sum_add_distrib)
            (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) _))
        linarith
    rw [hdisp_split w]
    have h2 : avDist d 0 ((∑ a ∈ G0, ((cnt w a % 2 : ℕ) : ℤ) • a) +
        ∑ a ∈ Gpos, ((cnt w a : ℤ) - cnt w (-a)) • a) ≤
        avDist d 0 (∑ a ∈ G0, ((cnt w a % 2 : ℕ) : ℤ) • a) +
        avDist d 0 (∑ a ∈ Gpos, ((cnt w a : ℤ) - cnt w (-a)) • a) := by
      have hadd : avDist d (∑ a ∈ G0, ((cnt w a % 2 : ℕ) : ℤ) • a)
          ((∑ a ∈ G0, ((cnt w a % 2 : ℕ) : ℤ) • a) +
            ∑ a ∈ Gpos, ((cnt w a : ℤ) - cnt w (-a)) • a) =
          avDist d 0 (∑ a ∈ Gpos, ((cnt w a : ℤ) - cnt w (-a)) • a) := by
        rw [← avDist_add_right d 0 _ _, zero_add, add_comm]
      rw [← hadd]
      simp only [avDist, ← mul_add]
      exact mul_le_mul_of_nonneg_left
        ((Finset.sum_le_sum fun z _ ↦ hd.2 _ _ _).trans_eq Finset.sum_add_distrib)
        (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) _))
    refine h2.trans (add_le_add ?_ ?_)
    · refine (htri G0 _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
      simpa only [Int.natAbs_natCast] using
        avDist_zsmul_le hd.isSemimetric ((cnt w a % 2 : ℕ) : ℤ) a
    · refine (htri Gpos _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
      have hnatAbs : (((((cnt w a : ℤ) - cnt w (-a)).natAbs : ℕ) : ℝ)) =
          |(cnt w a : ℝ) - (cnt w (-a) : ℝ)| := by
        rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
      rw [← hnatAbs]
      exact avDist_zsmul_le hd.isSemimetric ((cnt w a : ℤ) - cnt w (-a)) a
  have hP_count : ∀ a : Γ, (∑ p : P, if p.1 = true ∧ L.get p.2 = a then (1 : ℝ) else 0) =
      (S.count a : ℝ) := fun a ↦ by
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [Bool.false_eq_true, true_and, false_and, ↓reduceIte, Finset.sum_const_zero, add_zero]
    exact count_lazyList_get S a
  have hG0_bd : ∀ a ∈ G0,
      (∑ w : W, ((cnt w a % 2 : ℕ) : ℝ)) / (Fintype.card W : ℝ) ≤
        (S.count a : ℝ) * Real.sqrt ((t : ℝ) / (S.card : ℝ)) := fun a _ ↦ by
    have hle1 : (∑ w : W, ((cnt w a % 2 : ℕ) : ℝ)) ≤ (Fintype.card W : ℝ) := by
      calc (∑ w : W, ((cnt w a % 2 : ℕ) : ℝ)) ≤ ∑ _w : W, (1 : ℝ) :=
            Finset.sum_le_sum fun w _ ↦ by
              have : cnt w a % 2 ≤ 1 := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by decide))
              exact_mod_cast this
        _ = (Fintype.card W : ℝ) := by simp
    have hcnt_sum : (∑ w : W, (cnt w a : ℝ)) =
        (Fintype.card W : ℝ) * ((t : ℝ) * (S.count a : ℝ) / (2 * (S.card : ℝ))) := by
      have hc : ∀ w : W, (cnt w a : ℝ) =
          ∑ j : Fin t, if (w j).1 = true ∧ L.get (w j).2 = a then (1 : ℝ) else 0 := fun w ↦ by
        simp [cnt, Finset.sum_boole]
      simp_rw [hc]
      rw [Finset.sum_comm]
      have hj : ∀ j : Fin t,
          (∑ w : W, if (w j).1 = true ∧ L.get (w j).2 = a then (1 : ℝ) else 0) =
          (Fintype.card W : ℝ) * ((S.count a : ℝ) / (2 * (S.card : ℝ))) := fun j ↦ by
        rw [sum_eval_fin_coord j (fun p : P ↦ if p.1 = true ∧ L.get p.2 = a then (1 : ℝ) else 0),
          hP_count, card_fin_fun_split j]
        have hPcard : (Fintype.card P : ℝ) = 2 * (S.card : ℝ) := by
          simp [P, L, Fintype.card_prod, Fintype.card_bool, length_lazyList]
        have hP0 : (Fintype.card P : ℝ) ≠ 0 := by rw [hPcard]; positivity
        push_cast; rw [hPcard]; field_simp
      simp_rw [hj, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hle2 : (∑ w : W, ((cnt w a % 2 : ℕ) : ℝ)) / (Fintype.card W : ℝ) ≤
        (t : ℝ) * (S.count a : ℝ) / (2 * (S.card : ℝ)) := by
      rw [div_le_iff₀ hW_pos, mul_comm, ← hcnt_sum]
      exact Finset.sum_le_sum fun w _ ↦ by exact_mod_cast Nat.mod_le (cnt w a) 2
    have hle1' : (∑ w : W, ((cnt w a % 2 : ℕ) : ℝ)) / (Fintype.card W : ℝ) ≤ 1 :=
      (div_le_one hW_pos).mpr hle1
    have hmin_sqrt : ∀ u : ℝ, 0 ≤ u → min 1 u ≤ Real.sqrt u := fun u hu ↦ by
      rcases le_or_gt u 1 with h1 | h1
      · rw [min_eq_right h1]
        calc u = Real.sqrt u * Real.sqrt u := (Real.mul_self_sqrt hu).symm
          _ ≤ 1 * Real.sqrt u := mul_le_mul_of_nonneg_right
              ((Real.sqrt_le_one).mpr h1) (Real.sqrt_nonneg u)
          _ = Real.sqrt u := one_mul _
      · rw [min_eq_left h1.le]
        exact (Real.one_le_sqrt).mpr h1.le
    have hsqrt_nat : Real.sqrt (S.count a : ℝ) ≤ (S.count a : ℝ) := by
      rcases Nat.eq_zero_or_pos (S.count a) with h0 | hpos
      · simp [h0]
      · have h1 : (1 : ℝ) ≤ (S.count a : ℝ) := by exact_mod_cast hpos
        nlinarith [Real.sq_sqrt (Nat.cast_nonneg (S.count a)), Real.sqrt_nonneg (S.count a)]
    have hhalf : Real.sqrt ((t : ℝ) * (S.count a : ℝ) / (2 * (S.card : ℝ))) ≤
        (S.count a : ℝ) * Real.sqrt ((t : ℝ) / (S.card : ℝ)) := by
      have hdiv : (t : ℝ) * (S.count a : ℝ) / (2 * (S.card : ℝ)) ≤
          (S.count a : ℝ) * ((t : ℝ) / (S.card : ℝ)) := by
        have ht0 : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
        have hc0 : (0 : ℝ) ≤ (S.count a : ℝ) := Nat.cast_nonneg _
        have h1 : (t : ℝ) * (S.count a : ℝ) / (2 * (S.card : ℝ)) =
            (1 / 2) * ((S.count a : ℝ) * ((t : ℝ) / (S.card : ℝ))) := by ring
        rw [h1]
        nlinarith [div_nonneg ht0 hS_pos.le]
      calc Real.sqrt ((t : ℝ) * (S.count a : ℝ) / (2 * (S.card : ℝ)))
          ≤ Real.sqrt ((S.count a : ℝ) * ((t : ℝ) / (S.card : ℝ))) := Real.sqrt_le_sqrt hdiv
        _ = Real.sqrt (S.count a : ℝ) * Real.sqrt ((t : ℝ) / (S.card : ℝ)) :=
            Real.sqrt_mul (Nat.cast_nonneg _) _
        _ ≤ (S.count a : ℝ) * Real.sqrt ((t : ℝ) / (S.card : ℝ)) :=
            mul_le_mul_of_nonneg_right hsqrt_nat (Real.sqrt_nonneg _)
    exact (le_min hle1' hle2).trans ((hmin_sqrt _ (by positivity)).trans hhalf)
  have hGpos_bd : ∀ a ∈ Gpos,
      (∑ w : W, |(cnt w a : ℝ) - (cnt w (-a) : ℝ)|) / (Fintype.card W : ℝ) ≤
        (S.count a : ℝ) * Real.sqrt ((t : ℝ) / (S.card : ℝ)) := fun a ha ↦ by
    have hne : a ≠ -a := fun heq ↦ by
      have hlt : idx a < idx (-a) := (Finset.mem_filter.mp ha).2
      rw [← heq] at hlt; exact lt_irrefl _ hlt
    let Y : P → ℝ := fun p ↦
      (if p.1 = true ∧ L.get p.2 = a then 1 else 0) -
        (if p.1 = true ∧ L.get p.2 = -a then 1 else 0)
    have hdiff : ∀ w : W, (cnt w a : ℝ) - (cnt w (-a) : ℝ) = ∑ j : Fin t, Y (w j) := fun w ↦ by
      simp [cnt, Y, Finset.sum_sub_distrib, Finset.sum_boole]
    have hYsum : ∑ p : P, Y p = 0 := by
      simp only [Y, Finset.sum_sub_distrib, hP_count, hS_symm.count_neg a, sub_self]
    have hYsq : ∑ p : P, (Y p) ^ 2 = 2 * (S.count a : ℝ) := by
      have hpt : ∀ p : P, (Y p) ^ 2 =
          (if p.1 = true ∧ L.get p.2 = a then (1 : ℝ) else 0) +
            (if p.1 = true ∧ L.get p.2 = -a then 1 else 0) := fun p ↦ by
        dsimp only [Y]
        split_ifs with h1 h2
        · exact absurd (h1.2.symm.trans h2.2) hne
        · norm_num
        · norm_num
        · norm_num
      simp_rw [hpt, Finset.sum_add_distrib, hP_count, hS_symm.count_neg a]; ring
    have hsec : ∑ w : W, ((cnt w a : ℝ) - (cnt w (-a) : ℝ)) ^ 2 =
        (Fintype.card W : ℝ) * ((t : ℝ) * (S.count a : ℝ) / (S.card : ℝ)) := by
      have hsq : ∀ w : W, ((cnt w a : ℝ) - (cnt w (-a) : ℝ)) ^ 2 =
          ∑ j : Fin t, ∑ j' : Fin t, Y (w j) * Y (w j') := fun w ↦ by
        rw [hdiff w, sq, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _
      simp_rw [hsq]
      rw [Finset.sum_comm]
      have hdiag : ∀ j : Fin t, (∑ j' : Fin t, ∑ w : W, Y (w j) * Y (w j')) =
          (Fintype.card W : ℝ) * ((S.count a : ℝ) / (S.card : ℝ)) := fun j ↦ by
        rw [Finset.sum_eq_single j]
        · have hY2 : (∑ w : W, Y (w j) * Y (w j)) =
              (Fintype.card ({i : Fin t // i ≠ j} → P) : ℝ) * (2 * (S.count a : ℝ)) := by
            simp_rw [← sq]
            rw [sum_eval_fin_coord j (fun p : P ↦ (Y p) ^ 2), hYsq]
          rw [hY2, card_fin_fun_split j]
          have hPcard : (Fintype.card P : ℝ) = 2 * (S.card : ℝ) := by
            simp [P, L, Fintype.card_prod, Fintype.card_bool, length_lazyList]
          push_cast; rw [hPcard]; field_simp
        · intro j' _ hj'
          let e := Equiv.piSplitAt j (fun _ : Fin t ↦ P)
          have hj_eq : ∀ u w', e.symm (u, w') j = u := fun u w' ↦ by simp [e, Equiv.piSplitAt]
          have hj'_eq : ∀ u w', e.symm (u, w') j' = w' ⟨j', hj'⟩ := fun u w' ↦ by
            simp [e, Equiv.piSplitAt, hj']
          rw [← e.symm.sum_comp, Fintype.sum_prod_type]
          simp_rw [hj_eq, hj'_eq, ← Finset.mul_sum, ← Finset.sum_mul, hYsum, zero_mul]
        · intro h; exact absurd (Finset.mem_univ j) h
      have hswap2 : (∑ j : Fin t, ∑ w : W, ∑ j' : Fin t, Y (w j) * Y (w j')) =
          ∑ j : Fin t, ∑ j' : Fin t, ∑ w : W, Y (w j) * Y (w j') :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      rw [hswap2]
      simp_rw [hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset W)
      (fun _ ↦ (1 : ℝ)) (fun w ↦ |(cnt w a : ℝ) - (cnt w (-a) : ℝ)|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      sq_abs, hsec] at hcs
    have hcs' : (∑ w : W, |(cnt w a : ℝ) - (cnt w (-a) : ℝ)|) ^ 2 ≤
        ((Fintype.card W : ℝ) * Real.sqrt ((t : ℝ) * (S.count a : ℝ) / (S.card : ℝ))) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      linarith
    have habs : ∑ w : W, |(cnt w a : ℝ) - (cnt w (-a) : ℝ)| ≤
        (Fintype.card W : ℝ) * Real.sqrt ((t : ℝ) * (S.count a : ℝ) / (S.card : ℝ)) :=
      le_of_sq_le_sq hcs' (by positivity)
    have hdiv_le : (∑ w : W, |(cnt w a : ℝ) - (cnt w (-a) : ℝ)|) / (Fintype.card W : ℝ) ≤
        Real.sqrt ((t : ℝ) * (S.count a : ℝ) / (S.card : ℝ)) :=
      (div_le_iff₀ hW_pos).mpr (by linarith)
    have hsqrt_nat : Real.sqrt (S.count a : ℝ) ≤ (S.count a : ℝ) := by
      rcases Nat.eq_zero_or_pos (S.count a) with h0 | hpos
      · simp [h0]
      · have : (1 : ℝ) ≤ (S.count a : ℝ) := by exact_mod_cast hpos
        nlinarith [Real.sq_sqrt (Nat.cast_nonneg (S.count a)), Real.sqrt_nonneg (S.count a)]
    calc (∑ w : W, |(cnt w a : ℝ) - (cnt w (-a) : ℝ)|) / (Fintype.card W : ℝ)
        ≤ Real.sqrt ((S.count a : ℝ) * ((t : ℝ) / (S.card : ℝ))) := by
          refine hdiv_le.trans_eq (congrArg Real.sqrt (by ring))
      _ = Real.sqrt (S.count a : ℝ) * Real.sqrt ((t : ℝ) / (S.card : ℝ)) :=
          Real.sqrt_mul (Nat.cast_nonneg _) _
      _ ≤ (S.count a : ℝ) * Real.sqrt ((t : ℝ) / (S.card : ℝ)) :=
          mul_le_mul_of_nonneg_right hsqrt_nat (Real.sqrt_nonneg _)
  have hav_nn : ∀ a : Γ, 0 ≤ avDist d 0 a := fun a ↦
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) _))
      (Finset.sum_nonneg fun z _ ↦ hd.isSemimetric.1 _ _)
  have hSmap_eq : ∀ M : Multiset Γ,
      (M.map (avDist d 0)).sum = ∑ a : Γ, (M.count a : ℝ) * avDist d 0 a := fun M ↦ by
    induction M using Multiset.induction_on with
    | empty => simp
    | cons x T ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, ih]
      have hcnt : ∀ a : Γ, ((x ::ₘ T).count a : ℝ) * avDist d 0 a =
          (if a = x then avDist d 0 x else 0) + (T.count a : ℝ) * avDist d 0 a := fun a ↦ by
        rw [Multiset.count_cons]; push_cast; by_cases h : a = x <;> simp [h, add_mul, add_comm]
      simp_rw [hcnt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hdisj01 : Disjoint G0 Gpos := Finset.disjoint_left.mpr fun a h0 h1 ↦ by
    have ha0 : a = -a := (Finset.mem_filter.mp h0).2
    have ha1 : idx a < idx (-a) := (Finset.mem_filter.mp h1).2
    rw [← ha0] at ha1; omega
  calc ((dispMultiset S t).map (avDist d 0)).sum / ((dispMultiset S t).card : ℝ)
      = (∑ w : W, avDist d 0 (disp S t w)) / (Fintype.card W : ℝ) := by
          rw [hsum_disp, card_dispMultiset, hW_card]
    _ ≤ ((∑ a ∈ G0, (∑ w : W, ((cnt w a % 2 : ℕ) : ℝ)) * avDist d 0 a) +
          ∑ a ∈ Gpos, (∑ w : W, |(cnt w a : ℝ) - (cnt w (-a) : ℝ)|) * avDist d 0 a) /
          (Fintype.card W : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ hW_pos.le
        have h1 := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) ↦ hav_le w
        simp_rw [Finset.sum_add_distrib] at h1
        rw [Finset.sum_comm (s := Finset.univ) (t := G0),
          Finset.sum_comm (s := Finset.univ) (t := Gpos)] at h1
        simp_rw [← Finset.sum_mul] at h1
        exact h1
    _ = (∑ a ∈ G0, ((∑ w : W, ((cnt w a % 2 : ℕ) : ℝ)) / (Fintype.card W : ℝ)) *
            avDist d 0 a) +
          ∑ a ∈ Gpos, ((∑ w : W, |(cnt w a : ℝ) - (cnt w (-a) : ℝ)|) / (Fintype.card W : ℝ)) *
            avDist d 0 a := by
        rw [add_div, Finset.sum_div, Finset.sum_div]
        simp_rw [mul_div_right_comm]
    _ ≤ (∑ a ∈ G0, ((S.count a : ℝ) * Real.sqrt ((t : ℝ) / (S.card : ℝ))) * avDist d 0 a) +
          ∑ a ∈ Gpos, ((S.count a : ℝ) * Real.sqrt ((t : ℝ) / (S.card : ℝ))) * avDist d 0 a := by
        exact add_le_add
          (Finset.sum_le_sum fun a ha ↦ mul_le_mul_of_nonneg_right (hG0_bd a ha) (hav_nn a))
          (Finset.sum_le_sum fun a ha ↦ mul_le_mul_of_nonneg_right (hGpos_bd a ha) (hav_nn a))
    _ = Real.sqrt ((t : ℝ) / (S.card : ℝ)) *
          ∑ a ∈ G0 ∪ Gpos, (S.count a : ℝ) * avDist d 0 a := by
        rw [Finset.sum_union hdisj01, mul_add, Finset.mul_sum, Finset.mul_sum]
        congr 1 <;> refine Finset.sum_congr rfl fun a _ ↦ by ring
    _ ≤ Real.sqrt ((t : ℝ) / (S.card : ℝ)) * (S.map (avDist d 0)).sum := by
        rw [hSmap_eq S]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_univ_sum_of_nonneg fun a ↦
          mul_nonneg (Nat.cast_nonneg _) (hav_nn a)) (Real.sqrt_nonneg _)

private lemma one_sub_div_two_pow_ceil_le_half {lam : ℝ} (hpos : 0 < lam) (hle : lam ≤ 2) :
    let t := Nat.ceil (2 / lam)
    1 ≤ t ∧ (t : ℝ) ≤ 4 / lam ∧ (1 - lam / 2) ^ t ≤ 1 / 2 := by
  intro t
  have ht1 : 1 ≤ t := Nat.one_le_ceil_iff.mpr (by positivity)
  have ht_ge : 2 / lam ≤ (t : ℝ) := Nat.le_ceil _
  have ht_le : (t : ℝ) ≤ 4 / lam := by
    rcases eq_or_lt_of_le hle with rfl | hlt
    · norm_num [t]
    · have h1 : 1 < 2 / lam := (one_lt_div hpos).mpr hlt
      have hlt1 : (t : ℝ) < 2 / lam + 1 := Nat.ceil_lt_add_one (by positivity)
      have h4 : 2 / lam + 2 / lam = 4 / lam := by ring
      linarith
  have hx0 : 0 ≤ lam / 2 := by linarith
  have h1mx : 0 ≤ 1 - lam / 2 := by linarith
  have hber : 1 + (t : ℝ) * (lam / 2) ≤ (1 + lam / 2) ^ t := by
    simpa using one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ lam / 2) t
  have hprod : (1 - lam / 2) ^ t * (1 + (t : ℝ) * (lam / 2)) ≤ 1 := by
    calc (1 - lam / 2) ^ t * (1 + (t : ℝ) * (lam / 2))
        ≤ (1 - lam / 2) ^ t * (1 + lam / 2) ^ t :=
          mul_le_mul_of_nonneg_left hber (pow_nonneg h1mx t)
      _ = ((1 - lam / 2) * (1 + lam / 2)) ^ t := (mul_pow _ _ _).symm
      _ = (1 - (lam / 2) ^ 2) ^ t := by ring_nf
      _ ≤ 1 ^ t := pow_le_pow_left₀ (by nlinarith) (by nlinarith [sq_nonneg (lam / 2)]) t
      _ = 1 := one_pow t
  have h2 : (2 : ℝ) ≤ 1 + (t : ℝ) * (lam / 2) := by
    have : 1 ≤ (t : ℝ) * (lam / 2) := by
      have := mul_le_mul_of_nonneg_right ht_ge hx0
      rwa [div_mul_div_cancel₀ hpos.ne', div_self (by norm_num)] at this
    linarith
  have hpow : (1 - lam / 2) ^ t * 2 ≤ 1 :=
    (mul_le_mul_of_nonneg_left h2 (pow_nonneg h1mx t)).trans hprod
  exact ⟨ht1, ht_le, by linarith⟩

/-- Oveis Gharan–Trevisan spectral-gap-to-Goemans–Linial bound for finite Abelian Cayley graphs:
$\sqrt{\lambda_2(\mathrm{Cay}(\Gamma, S))} \le
4 \sqrt{|S|} \, \mathrm{GL}(\mathrm{Cay}(\Gamma, S))$. -/
theorem sqrt_lambda2_le_four_mul_sqrt_card_mul_glSDP {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]
    {S : Multiset Γ} (hS : IsValidCayleyMultiset S) :
    Real.sqrt hS.cayley.lambda2 ≤ 4 * Real.sqrt (S.card : ℝ) * hS.cayley.glSDP := by
  classical
  have : Nontrivial Γ := hS.nontrivial
  have hlam_nn : 0 ≤ hS.cayley.lambda2 := hS.cayley.lambda2_nonneg
  rcases eq_or_lt_of_le hlam_nn with h0 | hlam_pos
  · rw [← h0, Real.sqrt_zero]
    exact mul_nonneg (by positivity) (hlam_nn.trans hS.cayley.lambda2_le_glSDP)
  · obtain ⟨x₀, y₀, hxy⟩ := exists_pair_ne Γ
    have hA : IsNontrivialCut ({x₀} : Set Γ) :=
      ⟨⟨x₀, rfl⟩, fun hu ↦ hxy.symm (by simpa using (hu ▸ Set.mem_univ y₀ : y₀ ∈ ({x₀} : Set Γ)))⟩
    have hD₀ : 0 < metricDenominator (cutMetric ({x₀} : Set Γ)) :=
      cutDenominator_eq_metricDenominator_cutMetric ({x₀} : Set Γ) ▸ cutDenominator_pos_iff.mpr hA
    have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
    have h4s_pos : 0 < 4 * Real.sqrt (S.card : ℝ) := by positivity
    rw [mul_comm (4 * Real.sqrt (S.card : ℝ)), ← div_le_iff₀ h4s_pos, RegularMultigraph.glSDP_def]
    refine le_csInf ⟨hS.cayley.metricNumerator (cutMetric {x₀}) /
        metricDenominator (cutMetric {x₀}),
      cutMetric {x₀}, isGLFeasible_cutMetric {x₀}, hD₀, rfl⟩ ?_
    rintro _ ⟨d, hd, hD, rfl⟩
    rw [div_le_iff₀ h4s_pos]
    let t := Nat.ceil (2 / hS.cayley.lambda2)
    obtain ⟨_, ht_le, hpow⟩ :=
      one_sub_div_two_pow_ceil_le_half hlam_pos hS.cayley.lambda2_le_two
    let T := dispMultiset S t
    have hT_ne : T ≠ 0 := dispMultiset_ne_zero hS.ne_zero t
    have hT_symm : IsSymmMultiset T := isSymmMultiset_dispMultiset hS.symm t
    let Gt := cayleyMultigraph T hT_ne hT_symm
    have hGt_lam : 1 / 2 ≤ Gt.lambda2 := by
      rw [lambda2_cayleyMultigraph]
      refine le_csInf ?_ ?_
      · obtain ⟨χ, hχ, _⟩ := hS.exists_ne_one_charLapEigenvalue_eq_lambda2
        exact ⟨charLapEigenvalue T χ, χ, hχ, rfl⟩
      · rintro _ ⟨χ, hχ, rfl⟩
        rw [charLapEigenvalue_dispMultiset hS.ne_zero hS.symm t χ]
        have hlo : hS.cayley.lambda2 ≤ charLapEigenvalue S χ :=
          hS.charLapEigenvalue_ge_lambda2 hχ
        have hhi : charLapEigenvalue S χ ≤ 2 := charLapEigenvalue_le_two S χ
        have hpow_le : (1 - charLapEigenvalue S χ / 2) ^ t ≤ (1 - hS.cayley.lambda2 / 2) ^ t :=
          pow_le_pow_left₀ (by linarith) (by linarith) t
        linarith
    have hGt_sdp : Gt.lambda2 ≤ Gt.metricNumerator (avDist d) / metricDenominator (avDist d) :=
      Gt.lambda2_le_glSDP.trans (Gt.glSDP_le_of_isGLFeasible (isGLFeasible_avDist hd)
        (metricDenominator_avDist d ▸ hD))
    have hGt_num : Gt.metricNumerator (avDist d) ≤
        Real.sqrt ((t : ℝ) * (S.card : ℝ)) * hS.cayley.metricNumerator d := by
      rw [metricNumerator_cayleyMultigraph_avDist, metricNumerator_cayleyMultigraph_eq_avDist,
        hS.cayley_def, metricNumerator_cayleyMultigraph_eq_avDist]
      have hbd := expect_disp_le hS.ne_zero hS.symm t hd
      have hsq_eq1 : Real.sqrt ((t : ℝ) / (S.card : ℝ)) * (S.card : ℝ) =
          Real.sqrt ((t : ℝ) * (S.card : ℝ)) := by
        have hs0 : Real.sqrt (S.card : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hS_pos).ne'
        rw [Real.sqrt_div (Nat.cast_nonneg t), Real.sqrt_mul (Nat.cast_nonneg t)]
        calc Real.sqrt (t : ℝ) / Real.sqrt (S.card : ℝ) * (S.card : ℝ)
            = Real.sqrt (t : ℝ) / Real.sqrt (S.card : ℝ) *
                (Real.sqrt (S.card : ℝ) * Real.sqrt (S.card : ℝ)) := by
                  rw [Real.mul_self_sqrt hS_pos.le]
          _ = Real.sqrt (t : ℝ) * Real.sqrt (S.card : ℝ) := by field_simp [hs0]
      calc (1 / (T.card : ℝ)) * (T.map (avDist d 0)).sum
          = (T.map (avDist d 0)).sum / (T.card : ℝ) := by ring
        _ ≤ Real.sqrt ((t : ℝ) / (S.card : ℝ)) * (S.map (avDist d 0)).sum := hbd
        _ = (Real.sqrt ((t : ℝ) / (S.card : ℝ)) * (S.card : ℝ)) *
              ((1 / (S.card : ℝ)) * (S.map (avDist d 0)).sum) := by field_simp
        _ = Real.sqrt ((t : ℝ) * (S.card : ℝ)) *
              ((1 / (S.card : ℝ)) * (S.map (avDist d 0)).sum) := by rw [hsq_eq1]
    have hhalf_le : 1 / 2 ≤
        Real.sqrt ((4 / hS.cayley.lambda2) * (S.card : ℝ)) *
          (hS.cayley.metricNumerator d / metricDenominator d) := by
      have h1 : 1 / 2 ≤
          Real.sqrt ((t : ℝ) * (S.card : ℝ)) *
            (hS.cayley.metricNumerator d / metricDenominator d) := by
        calc 1 / 2 ≤ Gt.lambda2 := hGt_lam
          _ ≤ Gt.metricNumerator (avDist d) / metricDenominator (avDist d) := hGt_sdp
          _ = Gt.metricNumerator (avDist d) / metricDenominator d := by
              rw [metricDenominator_avDist]
          _ ≤ (Real.sqrt ((t : ℝ) * (S.card : ℝ)) * hS.cayley.metricNumerator d) /
                metricDenominator d := div_le_div_of_nonneg_right hGt_num hD.le
          _ = Real.sqrt ((t : ℝ) * (S.card : ℝ)) *
                (hS.cayley.metricNumerator d / metricDenominator d) := by ring
      have hnum_nn : 0 ≤ hS.cayley.metricNumerator d := by
        rw [RegularMultigraph.metricNumerator_def]
        exact mul_nonneg (one_div_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
          (Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦
            mul_nonneg (Nat.cast_nonneg _) (hd.isSemimetric.1 x y))
      have hratio_nn : 0 ≤ hS.cayley.metricNumerator d / metricDenominator d :=
        div_nonneg hnum_nn hD.le
      refine h1.trans (mul_le_mul_of_nonneg_right ?_ hratio_nn)
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right ht_le (Nat.cast_nonneg _))
    have hsq_eq : Real.sqrt ((4 / hS.cayley.lambda2) * (S.card : ℝ)) =
        2 * Real.sqrt (S.card : ℝ) / Real.sqrt hS.cayley.lambda2 := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_div (by norm_num),
        show Real.sqrt 4 = 2 from by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      ring
    rw [hsq_eq] at hhalf_le
    have hsq_pos : 0 < Real.sqrt hS.cayley.lambda2 := Real.sqrt_pos.mpr hlam_pos
    have hmul := mul_le_mul_of_nonneg_left hhalf_le
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hsq_pos.le)
    rw [show 2 * Real.sqrt hS.cayley.lambda2 * (1 / 2) = Real.sqrt hS.cayley.lambda2 by ring]
      at hmul
    have hrhs : 2 * Real.sqrt hS.cayley.lambda2 *
        (2 * Real.sqrt (S.card : ℝ) / Real.sqrt hS.cayley.lambda2 *
          (hS.cayley.metricNumerator d / metricDenominator d)) =
        (hS.cayley.metricNumerator d / metricDenominator d) * (4 * Real.sqrt (S.card : ℝ)) := by
      field_simp; ring
    exact hmul.trans_eq hrhs

/-- Oveis Gharan–Trevisan $O(\sqrt{|S|})$ Goemans–Linial upper bound on the uniform sparsest cut
of any finite Abelian Cayley graph:
$\psi(\mathrm{Cay}(\Gamma, S)) \le 8 \sqrt{2 |S|} \, \mathrm{GL}(\mathrm{Cay}(\Gamma, S))$. -/
theorem sparsestCut_le_eight_mul_sqrt_two_mul_sqrt_card_mul_glSDP {Γ : Type*} [AddCommGroup Γ]
    [Fintype Γ] {S : Multiset Γ} (hS : IsValidCayleyMultiset S) :
    hS.cayley.sparsestCut ≤
      8 * Real.sqrt 2 * Real.sqrt (S.card : ℝ) * hS.cayley.glSDP := by
  have : Nontrivial Γ := hS.nontrivial
  calc hS.cayley.sparsestCut
      ≤ 2 * Real.sqrt (2 * hS.cayley.lambda2) :=
          hS.cayley.sparsestCut_le_two_mul_sqrt_two_mul_lambda2
    _ = 2 * Real.sqrt 2 * Real.sqrt hS.cayley.lambda2 := by
          rw [Real.sqrt_mul (by norm_num)]; ring
    _ ≤ 2 * Real.sqrt 2 * (4 * Real.sqrt (S.card : ℝ) * hS.cayley.glSDP) :=
          mul_le_mul_of_nonneg_left (sqrt_lambda2_le_four_mul_sqrt_card_mul_glSDP hS)
            (by positivity)
    _ = 8 * Real.sqrt 2 * Real.sqrt (S.card : ℝ) * hS.cayley.glSDP := by ring

/-- Oveis Gharan–Trevisan $O(\sqrt{|S|})$ Goemans–Linial integrality-gap bound on any connected
finite Abelian Cayley graph:
$\psi(\mathrm{Cay}(\Gamma, S)) / \mathrm{GL}(\mathrm{Cay}(\Gamma, S)) \le 8 \sqrt{2 |S|}$. -/
theorem sparsestCut_div_glSDP_le_eight_mul_sqrt_two_mul_sqrt_card {Γ : Type*} [AddCommGroup Γ]
    [Fintype Γ] {S : Multiset Γ} (hS : IsValidCayleyMultiset S)
    (hconn : hS.cayley.IsConnected) :
    hS.cayley.sparsestCut / hS.cayley.glSDP ≤ 8 * Real.sqrt 2 * Real.sqrt (S.card : ℝ) := by
  have : Nontrivial Γ := hS.nontrivial
  exact (div_le_iff₀ (hS.cayley.glSDP_pos_of_isConnected hconn)).mpr
    (sparsestCut_le_eight_mul_sqrt_two_mul_sqrt_card_mul_glSDP hS)

/-- Combined order-versus-degree multiplicative Goemans–Linial bound:
$\psi(G) \le \min(2 \rho(S),\, 8 \sqrt{2 |S|}) \cdot \mathrm{GL}(G)$ for every finite Abelian
Cayley multigraph $G = \mathrm{Cay}(\Gamma, S)$. -/
theorem sparsestCut_le_min_maxAvgCycleDist_and_sqrt_card_mul_glSDP {Γ : Type*} [AddCommGroup Γ]
    [Fintype Γ] {S : Multiset Γ} (hS : IsValidCayleyMultiset S) :
    hS.cayley.sparsestCut ≤
      min (2 * maxAvgCycleDist S) (8 * Real.sqrt 2 * Real.sqrt (S.card : ℝ)) *
        hS.cayley.glSDP := by
  have : Nontrivial Γ := hS.nontrivial
  have hgl_nn : 0 ≤ hS.cayley.glSDP :=
    hS.cayley.lambda2_nonneg.trans hS.cayley.lambda2_le_glSDP
  rw [min_mul_of_nonneg _ _ hgl_nn]
  exact le_min (sparsestCut_le_two_mul_maxAvgCycleDist_mul_glSDP hS)
    (sparsestCut_le_eight_mul_sqrt_two_mul_sqrt_card_mul_glSDP hS)

/-- Combined order-versus-degree Goemans–Linial integrality-gap bound:
$\psi(G) / \mathrm{GL}(G) \le \min(2 \rho(S),\, 8 \sqrt{2 |S|})$ for every connected finite
Abelian Cayley multigraph $G = \mathrm{Cay}(\Gamma, S)$. -/
theorem sparsestCut_div_glSDP_le_min_maxAvgCycleDist_and_sqrt_card {Γ : Type*} [AddCommGroup Γ]
    [Fintype Γ] {S : Multiset Γ} (hS : IsValidCayleyMultiset S)
    (hconn : hS.cayley.IsConnected) :
    hS.cayley.sparsestCut / hS.cayley.glSDP ≤
      min (2 * maxAvgCycleDist S) (8 * Real.sqrt 2 * Real.sqrt (S.card : ℝ)) := by
  have : Nontrivial Γ := hS.nontrivial
  exact (div_le_iff₀ (hS.cayley.glSDP_pos_of_isConnected hconn)).mpr
    (sparsestCut_le_min_maxAvgCycleDist_and_sqrt_card_mul_glSDP hS)

end DegreeGapBound

end Papers.arxiv_2609_05368
