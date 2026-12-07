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

public import Papers.arxiv_2609_05368.CayleyQuotient
public import Papers.arxiv_2609_05368.ExplicitCharBase
import Mathlib.LinearAlgebra.Pi

/-!
# Cyclic Averaging, Kernel Rounding, and Exact Averaging Constant

Formalization of cyclic subgroup averaging, kernel rounding guarantees, explicit cyclic
decomposition characters, prime-exponent vector space bounds, and optimality of `avgCycleDist`
from `arXiv:2609.05368v1` under standard Lean axioms.

## Main declarations

- Cyclic walk & averaging: `maxAvgCycleDist`, `cyclicAvgMultiset`, `cyclicAvgGraph`,
  `nonZeroMultGraph`, `adjOp_cyclicAvgGraph_eq_nonZeroMultGraph`,
  `lapOp_cyclicAvgGraph_eq_nonZeroMultGraph`.
- Metric comparison: `expect_semimetric_nsmul_le_cycleDist`, `metricNumerator_cyclicAvgGraph_le`,
  `glSDP_cyclicAvgGraph_le`, `metricRelaxation_cyclicAvgGraph_le`.
- Spectrum & rounding: `charMoveProb`, `charLapEigenvalue_cyclicAvgGraph`,
  `lapOpComplex_cyclicAvgGraph_addChar`, `cutSparsity_charKer_eq_mul_charMoveProb`,
  `cutSparsity_charKer_le_mul_glSDP`, `general_cyclic_averaging_chain`,
  `sparsestCut_le_two_mul_maxAvgCycleDist_mul_glSDP`,
  `sparsestCut_div_glSDP_le_two_mul_avgCycleDist`.
- Explicit algorithm, prime spaces & optimality: `prodAddChar`, `prodAddCharEquiv`,
  `explicitMinTuple`, `explicitMinChar`, `explicitKernelCut`,
  `prime_vec_sparsestCut_div_glSDP_le_avgCycleDist`,
  `prime_vec_sparsestCut_div_glSDP_le_add_one_div_four`, `f2SqCycle_sparsestCut_div_glSDP_gt`,
  `sSup_semimetric_cyclicAvg_ratio`, `sSup_glFeasible_cyclicAvg_ratio`.

## Source correspondence

`CayleyCharacterGeometry_Final_4_Sept.tex`:
- Sec. 1.1–1.2 (`thm:intro-general`, ll. 222–227, 283–286): `nonZeroMultGraph`,
  `adjOp_cyclicAvgGraph_eq_nonZeroMultGraph`, `lapOp_cyclicAvgGraph_eq_nonZeroMultGraph`,
  `f2SqCycle_sparsestCut_div_glSDP_gt`.
- Sec. 2.2 (`eq:invariant-factors`): `prodAddChar`, `prodAddCharEquiv`.
- Sec. 5.1–5.2 (`eq:rho-def`, `def:cyclic-averaging`, `lem:averaged-path`, `prop:metric-averaging`):
  `maxAvgCycleDist`, `cyclicAvgMultiset`, `cyclicAvgGraph`, `expect_semimetric_nsmul_le_cycleDist`,
  `metricNumerator_cyclicAvgGraph_le`, `glSDP_cyclicAvgGraph_le`.
- Sec. 5.3–5.4 (`lem:saturated-spectrum`, `lem:kernel-rounding`, `thm:general-bound`,
  `cor:bounded-order`): `charMoveProb`, `charLapEigenvalue_cyclicAvgGraph`,
  `lapOpComplex_cyclicAvgGraph_addChar`, `cutSparsity_charKer_eq_mul_charMoveProb`,
  `general_cyclic_averaging_chain`, `sparsestCut_div_glSDP_le_two_mul_avgCycleDist`.
- Sec. 5.5–5.6 (`cor:kernel-algorithm`, `cor:prime-exponent`, `thm:alpha-optimal`):
  `explicitKernelCut`, `prime_vec_sparsestCut_div_glSDP_le_add_one_div_four`,
  `sSup_semimetric_cyclicAvg_ratio`, `sSup_glFeasible_cyclicAvg_ratio`.

## Formalization Notes

In Sec. 1.1 (`arXiv:2609.05368v1`, ll. 222–227), the overview states for connected Cayley graphs
over $\mathbb{F}_p^k$ ($p$ prime) that
$\psi(G) / \mathrm{GL}(G) \le \frac{p}{p - 1} \alpha(p) = \frac{p + 1}{4}$ without restricting to
odd primes (unlike `cor:prime-exponent`, which assumes $p \ge 5$ and notes odd $p$). At $p = 2$,
$\frac{2}{2 - 1} \alpha(2) = 1 \ne \frac{2 + 1}{4} = \frac{3}{4}$, witnessed on $\mathbb{F}_2^2$ by
`f2SqCycle_sparsestCut_div_glSDP_gt`; `prime_vec_sparsestCut_div_glSDP_le_avgCycleDist` holds for
all primes $p$, and `prime_vec_sparsestCut_div_glSDP_le_add_one_div_four` holds for $p \ge 3$.
-/

public section

open scoped BigOperators NNRat

namespace Papers.arxiv_2609_05368

/-! ### 1. Worst-Case Cyclic Cost and Cyclically Averaged Multigraph -/

section Helpers

private lemma multiset_sum_add_real {α : Type*} (S : Multiset α) (f g : α → ℝ) :
    (S.map fun a ↦ f a + g a).sum = (S.map f).sum + (S.map g).sum := by
  induction S using Multiset.induction_on <;> simp [*, add_assoc, add_left_comm]

private lemma multiset_sum_sub_real {α : Type*} (S : Multiset α) (f g : α → ℝ) :
    (S.map fun a ↦ f a - g a).sum = (S.map f).sum - (S.map g).sum := by
  induction S using Multiset.induction_on with
  | empty => simp | cons a T ih => simp only [Multiset.map_cons, Multiset.sum_cons, ih]; ring

private lemma multiset_sum_mul_real {α : Type*} (c : ℝ) (S : Multiset α) (f : α → ℝ) :
    (S.map fun a ↦ c * f a).sum = c * (S.map f).sum := by
  induction S using Multiset.induction_on with
  | empty => simp | cons a T ih => simp only [Multiset.map_cons, Multiset.sum_cons, ih]; ring

private lemma multiset_sum_const_nat {α : Type*} (S : Multiset α) (k : ℕ) :
    (S.map fun _ ↦ k).sum = S.card * k := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a T ih => simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, ih]; ring

private lemma multiset_sum_const_real' {α : Type*} (S : Multiset α) (c : ℝ) :
    (S.map fun _ ↦ c).sum = (S.card : ℝ) * c := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a T ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
      Nat.cast_one, ih]; ring

private lemma multiset_sum_le_sum_real {α : Type*} (S : Multiset α) {f g : α → ℝ}
    (hfg : ∀ s ∈ S, f s ≤ g s) : (S.map f).sum ≤ (S.map g).sum := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a T ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact add_le_add (hfg a (Multiset.mem_cons_self a T))
      (ih fun s hs ↦ hfg s (Multiset.mem_cons_of_mem hs))

private lemma multiset_sum_nonneg_real {α : Type*} (S : Multiset α) {f : α → ℝ}
    (hf : ∀ s ∈ S, 0 ≤ f s) : 0 ≤ (S.map f).sum := by
  simpa using multiset_sum_le_sum_real S (f := fun _ ↦ (0 : ℝ)) hf

private lemma addOrderOf_pos_of_finite {Γ : Type*} [AddCommGroup Γ] [Finite Γ] (s : Γ) :
    0 < addOrderOf s := addOrderOf_pos_iff.mpr (isOfFinAddOrder_of_finite s)

private lemma two_le_addOrderOf_of_ne_zero {Γ : Type*} [AddCommGroup Γ] [Finite Γ] {s : Γ}
    (hs : s ≠ 0) : 2 ≤ addOrderOf s := by
  have := addOrderOf_pos_of_finite s
  have : addOrderOf s ≠ 1 := fun h1 ↦ hs (AddMonoid.addOrderOf_eq_one_iff.mp h1)
  omega

private lemma real_expect_eq_sum {V : Type*} [Fintype V] (f : V → ℝ) :
    (𝔼 x : V, f x) = (1 / (Fintype.card V : ℝ)) * ∑ x : V, f x := by
  rw [Finset.expect_univ, NNRat.smul_def]; push_cast; ring

private lemma isSymmMultiset_nsmul_replicate {Γ : Type*} [AddCommGroup Γ] (k : ℕ)
    {T : Multiset Γ} (hT : IsSymmMultiset T) : IsSymmMultiset (k • T) := by
  induction k with | zero => simp | succ k ih => rw [succ_nsmul]; exact ih.add hT

private lemma finset_nsmul_symm {Γ : Type*} [AddCommGroup Γ] (A : Finset ℕ) (σ : ℕ → ℕ) (s : Γ)
    (hsub : Finset.image σ A ⊆ A) (hinj : Set.InjOn σ (A : Set ℕ))
    (hpt : ∀ l ∈ A.val, -(l • s) = σ l • s) :
    IsSymmMultiset (A.val.map fun l ↦ l • s) := by
  rw [isSymmMultiset_def, Multiset.map_map]
  have himg : Finset.image σ A = A :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injOn hinj])
  have hval : A.val.map σ = A.val := by
    have hcard := Finset.val_inj.mpr himg; rwa [Finset.image_val_of_injOn hinj] at hcard
  calc
    A.val.map (Neg.neg ∘ fun l ↦ l • s)
        = A.val.map ((fun l ↦ l • s) ∘ σ) := Multiset.map_congr rfl hpt
    _ = (A.val.map σ).map (fun l ↦ l • s) := (Multiset.map_map _ _ _).symm
    _ = A.val.map (fun l ↦ l • s) := by rw [hval]

end Helpers

section MaxAvgCycleDist
variable {Γ : Type*} [AddCommGroup Γ]

/-- Worst-case generator average cyclic distance $\rho(S) = \max_{s \in S} \alpha(\mathrm{ord}(s))$
over a generator multiset `S` (`0` when `S = 0`). -/
noncomputable def maxAvgCycleDist (S : Multiset Γ) : ℝ := by
  classical
  exact if h : S.toFinset.Nonempty then S.toFinset.sup' h (fun s ↦ avgCycleDist (addOrderOf s))
    else 0

/-- Definitional unfolding of `maxAvgCycleDist`. -/
theorem maxAvgCycleDist_def [DecidableEq Γ] (S : Multiset Γ) :
    maxAvgCycleDist S = if h : S.toFinset.Nonempty then
      S.toFinset.sup' h (fun s ↦ avgCycleDist (addOrderOf s)) else 0 := by
  unfold maxAvgCycleDist; congr!

/-- On the empty multiset `0`, `maxAvgCycleDist` equals `0`. -/
@[simp, grind =]
theorem maxAvgCycleDist_zero : maxAvgCycleDist (0 : Multiset Γ) = 0 := by
  classical simp [maxAvgCycleDist_def]

/-- `avgCycleDist r` is nonnegative for every `r : ℕ`. -/
theorem avgCycleDist_nonneg (r : ℕ) : 0 ≤ avgCycleDist r := by
  rw [avgCycleDist_def]; positivity

/-- `maxAvgCycleDist S` is nonnegative for every multiset `S`. -/
theorem maxAvgCycleDist_nonneg (S : Multiset Γ) : 0 ≤ maxAvgCycleDist S := by
  classical rw [maxAvgCycleDist_def]; split_ifs with h
  · obtain ⟨s, hs⟩ := h
    exact (avgCycleDist_nonneg (addOrderOf s)).trans
      (Finset.le_sup' (fun x ↦ avgCycleDist (addOrderOf x)) hs)
  · exact le_rfl

/-- Every generator `s ∈ S` has `avgCycleDist (addOrderOf s) ≤ maxAvgCycleDist S`. -/
theorem avgCycleDist_addOrderOf_le_maxAvgCycleDist {S : Multiset Γ} {s : Γ} (hs : s ∈ S) :
    avgCycleDist (addOrderOf s) ≤ maxAvgCycleDist S := by
  classical
  have hs_fin : s ∈ S.toFinset := Multiset.mem_toFinset.mpr hs
  rw [maxAvgCycleDist_def]; split_ifs with h
  · exact Finset.le_sup' (fun x ↦ avgCycleDist (addOrderOf x)) hs_fin
  · exact False.elim (h ⟨s, hs_fin⟩)

/-- For any nonempty multiset `S ≠ 0`, some element `s ∈ S` attains `maxAvgCycleDist S`. -/
theorem exists_mem_avgCycleDist_eq_maxAvgCycleDist {S : Multiset Γ} (hS : S ≠ 0) :
    ∃ s ∈ S, avgCycleDist (addOrderOf s) = maxAvgCycleDist S := by
  classical
  obtain ⟨s₀, hs₀⟩ := Multiset.exists_mem_of_ne_zero hS
  have hne : S.toFinset.Nonempty := ⟨s₀, Multiset.mem_toFinset.mpr hs₀⟩
  obtain ⟨s, hs_fin, hsup⟩ := Finset.exists_mem_eq_sup' hne (fun x ↦ avgCycleDist (addOrderOf x))
  refine ⟨s, Multiset.mem_toFinset.mp hs_fin, ?_⟩
  rw [maxAvgCycleDist_def]
  split_ifs
  exact hsup.symm

/-- Upper bound criterion for `maxAvgCycleDist S` when `0 ≤ B`. -/
theorem maxAvgCycleDist_le_of_forall_le {S : Multiset Γ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ s ∈ S, avgCycleDist (addOrderOf s) ≤ B) : maxAvgCycleDist S ≤ B := by
  rcases eq_or_ne S 0 with rfl | hS
  · simpa using hB
  · obtain ⟨s, hs, hseq⟩ := exists_mem_avgCycleDist_eq_maxAvgCycleDist hS; exact hseq ▸ h s hs

/-- Every valid loopless Cayley generator multiset on a finite group has `0 < maxAvgCycleDist S`. -/
theorem maxAvgCycleDist_pos [Finite Γ] {S : Multiset Γ} (hS : IsValidCayleyMultiset S) :
    0 < maxAvgCycleDist S := by
  obtain ⟨s, hs⟩ := hS.exists_mem
  exact (avgCycleDist_pos (two_le_addOrderOf_of_ne_zero (hS.ne_zero_of_mem hs))).trans_le
    (avgCycleDist_addOrderOf_le_maxAvgCycleDist hs)

end MaxAvgCycleDist

section CyclicAvgMultisetDef
variable {Γ : Type*} [AddCommGroup Γ]

/-- Regularized multiset realizing the zero-inclusive cyclically averaged walk $G^\sharp$. -/
noncomputable def cyclicAvgMultiset (S : Multiset Γ) : Multiset Γ :=
  S.bind fun s ↦ ((S.map addOrderOf).prod / addOrderOf s) •
    ((Finset.range (addOrderOf s)).val.map fun l ↦ l • s)

/-- Definitional unfolding of `cyclicAvgMultiset`. -/
theorem cyclicAvgMultiset_def (S : Multiset Γ) :
    cyclicAvgMultiset S = S.bind fun s ↦ ((S.map addOrderOf).prod / addOrderOf s) •
      ((Finset.range (addOrderOf s)).val.map fun l ↦ l • s) := by rfl

/-- The cardinality of `cyclicAvgMultiset S` equals `S.card * (S.map addOrderOf).prod`. -/
@[simp, grind =]
theorem card_cyclicAvgMultiset (S : Multiset Γ) :
    (cyclicAvgMultiset S).card = S.card * (S.map addOrderOf).prod := by
  rw [cyclicAvgMultiset_def, Multiset.card_bind]
  have hcongr : S.map (Multiset.card ∘ fun s ↦ ((S.map addOrderOf).prod / addOrderOf s) •
      ((Finset.range (addOrderOf s)).val.map fun l ↦ l • s)) =
      S.map (fun _ ↦ (S.map addOrderOf).prod) :=
    Multiset.map_congr rfl fun s hs ↦ by
      simp only [Function.comp_apply, Multiset.card_nsmul, Multiset.card_map, Finset.card_val,
        Finset.card_range]
      exact Nat.div_mul_cancel (Multiset.dvd_prod (Multiset.mem_map_of_mem addOrderOf hs))
  rw [hcongr, multiset_sum_const_nat]

/-- Nonzero-multiple Cayley multiset replacing each `s ∈ S` by `{l • s | 1 ≤ l ≤ p - 1}`. -/
noncomputable def nonZeroMultMultiset (S : Multiset Γ) (p : ℕ) : Multiset Γ :=
  S.bind fun s ↦ (Finset.Ico 1 p).val.map fun l ↦ l • s

/-- Definitional unfolding of `nonZeroMultMultiset`. -/
theorem nonZeroMultMultiset_def (S : Multiset Γ) (p : ℕ) :
    nonZeroMultMultiset S p = S.bind fun s ↦ (Finset.Ico 1 p).val.map fun l ↦ l • s := by rfl

/-- Cardinality of `nonZeroMultMultiset S p` equals `S.card * (p - 1)`. -/
@[simp, grind =]
theorem card_nonZeroMultMultiset (S : Multiset Γ) (p : ℕ) :
    (nonZeroMultMultiset S p).card = S.card * (p - 1) := by
  rw [nonZeroMultMultiset_def, Multiset.card_bind]
  have hmap : S.map (Multiset.card ∘ fun s ↦ (Finset.Ico 1 p).val.map fun l ↦ l • s) =
      S.map (fun _ ↦ p - 1) :=
    Multiset.map_congr rfl fun _ _ ↦ by
      simp [Function.comp_apply]
  rw [hmap, multiset_sum_const_nat]

/-- When `S ≠ 0` and `2 ≤ p`, `nonZeroMultMultiset S p` is nonempty. -/
theorem nonZeroMultMultiset_ne_zero {S : Multiset Γ} (hS_ne : S ≠ 0) {p : ℕ} (hp2 : 2 ≤ p) :
    nonZeroMultMultiset S p ≠ 0 := by
  rw [← Multiset.card_pos, card_nonZeroMultMultiset]
  exact Nat.mul_pos (Multiset.card_pos.mpr hS_ne) (by omega)

/-- When every `s ∈ S` has order `p`, `nonZeroMultMultiset S p` is symmetric under negation. -/
theorem isSymmMultiset_nonZeroMultMultiset {S : Multiset Γ} {p : ℕ}
    (hp : ∀ s ∈ S, addOrderOf s = p) : IsSymmMultiset (nonZeroMultMultiset S p) := by
  rw [isSymmMultiset_def, nonZeroMultMultiset_def, Multiset.map_bind, Multiset.bind, Multiset.bind]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun s hs ↦ ?_)
  refine (finset_nsmul_symm (Finset.Ico 1 p) (fun l ↦ p - l) s ?_ ?_ ?_).map_neg
  · rw [Finset.image_subset_iff]; intro l hl; simp only [Finset.mem_Ico] at hl ⊢; omega
  · intro a ha b hb hab; simp only [Finset.mem_coe, Finset.mem_Ico] at ha hb hab; omega
  · intro l hl; rw [Finset.mem_val, Finset.mem_Ico] at hl; apply neg_eq_of_add_eq_zero_left
    rw [← add_nsmul, Nat.sub_add_cancel hl.2.le, ← hp s hs]; exact addOrderOf_nsmul_eq_zero (x := s)

end CyclicAvgMultisetDef

section CyclicAvgMultisetFinite
variable {Γ : Type*} [AddCommGroup Γ] [Finite Γ]

private lemma orderProd_pos (S : Multiset Γ) : 0 < (S.map addOrderOf).prod := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons s T ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]; exact Nat.mul_pos (addOrderOf_pos_of_finite s) ih

private lemma range_nsmul_symm (s : Γ) :
    IsSymmMultiset ((Finset.range (addOrderOf s)).val.map fun l ↦ l • s) := by
  have hr_pos : 0 < addOrderOf s := addOrderOf_pos_of_finite s
  refine finset_nsmul_symm (Finset.range (addOrderOf s))
    (fun l ↦ if l = 0 then 0 else addOrderOf s - l) s ?_ ?_ ?_
  · rw [Finset.image_subset_iff]; intro l hl
    simp only [Finset.mem_range] at hl ⊢; split_ifs <;> omega
  · intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_range] at ha hb hab; split_ifs at hab <;> omega
  · intro l hl; rw [Finset.mem_val, Finset.mem_range] at hl; split_ifs with hl0
    · subst hl0; simp
    · apply neg_eq_of_add_eq_zero_left
      rw [← add_nsmul, Nat.sub_add_cancel (by omega)]; exact addOrderOf_nsmul_eq_zero (x := s)

/-- If `S ≠ 0`, then `cyclicAvgMultiset S ≠ 0`. -/
theorem cyclicAvgMultiset_ne_zero {S : Multiset Γ} (hS_ne : S ≠ 0) : cyclicAvgMultiset S ≠ 0 := by
  rw [← Multiset.card_pos, card_cyclicAvgMultiset]
  exact Nat.mul_pos (Multiset.card_pos.mpr hS_ne) (orderProd_pos S)

/-- `cyclicAvgMultiset S` is always symmetric under negation. -/
theorem isSymmMultiset_cyclicAvgMultiset (S : Multiset Γ) :
    IsSymmMultiset (cyclicAvgMultiset S) := by
  rw [isSymmMultiset_def, cyclicAvgMultiset_def, Multiset.map_bind, Multiset.bind, Multiset.bind]
  exact congrArg Multiset.sum (Multiset.map_congr rfl fun s _ ↦
    (isSymmMultiset_nsmul_replicate _ (range_nsmul_symm s)).map_neg)

private lemma sum_map_cyclicAvgMultiset {R : Type*} [CommRing R] [Algebra ℝ R]
    (S : Multiset Γ) (g : Γ → R) :
    (1 / ((cyclicAvgMultiset S).card : ℝ)) • ((cyclicAvgMultiset S).map g).sum =
      (1 / (S.card : ℝ)) • (S.map fun s ↦
        (1 / (addOrderOf s : ℝ)) • ∑ l ∈ Finset.range (addOrderOf s), g (l • s)).sum := by
  rcases eq_or_ne S 0 with rfl | hS_ne
  · simp [cyclicAvgMultiset_def]
  set M : ℕ := (S.map addOrderOf).prod with hM_def
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (orderProd_pos S).ne'
  have hScard_ne : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Multiset.card_pos.mpr hS_ne).ne'
  rw [card_cyclicAvgMultiset, cyclicAvgMultiset_def, ← hM_def, Multiset.map_bind, Multiset.sum_bind]
  have hterm : S.map (fun s ↦ (((M / addOrderOf s) •
        ((Finset.range (addOrderOf s)).val.map fun l ↦ l • s)).map g).sum) =
      S.map (fun s ↦ (M : ℝ) •
        ((1 / (addOrderOf s : ℝ)) • ∑ l ∈ Finset.range (addOrderOf s), g (l • s))) := by
    refine Multiset.map_congr rfl fun s hs ↦ ?_
    have hr_ne : (addOrderOf s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (addOrderOf_pos_of_finite s).ne'
    have hdiv_cast : ((M / addOrderOf s : ℕ) : ℝ) = (M : ℝ) * (1 / (addOrderOf s : ℝ)) := by
      have hmulR : ((M / addOrderOf s : ℕ) : ℝ) * (addOrderOf s : ℝ) = (M : ℝ) := by
        exact_mod_cast Nat.div_mul_cancel
          (hM_def ▸ Multiset.dvd_prod (Multiset.mem_map_of_mem addOrderOf hs))
      field_simp [hr_ne]; linarith
    rw [Multiset.map_nsmul, Multiset.sum_nsmul, Multiset.map_map]
    change ((M / addOrderOf s) • ∑ l ∈ Finset.range (addOrderOf s), g (l • s)) = _
    rw [← Nat.cast_smul_eq_nsmul ℝ, hdiv_cast, mul_smul]
  have hpull : ∀ (c : ℝ) (T : Multiset R), (T.map fun x ↦ c • x).sum = c • T.sum := fun c T ↦ by
    induction T using Multiset.induction_on with
    | empty => simp | cons x U ih => simp [ih, smul_add]
  rw [hterm, show (S.map fun s ↦ (M : ℝ) •
        ((1 / (addOrderOf s : ℝ)) • ∑ l ∈ Finset.range (addOrderOf s), g (l • s))) =
      ((S.map fun s ↦ (1 / (addOrderOf s : ℝ)) •
        ∑ l ∈ Finset.range (addOrderOf s), g (l • s)).map fun x ↦ (M : ℝ) • x) by
        rw [Multiset.map_map]; rfl, hpull, smul_smul, Nat.cast_mul]
  congr 1; field_simp [hM_ne, hScard_ne]

end CyclicAvgMultisetFinite

section CyclicAvgGraph
variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]

/-- Zero-inclusive cyclically averaged Cayley regular multigraph $G^\sharp$ on `Γ`. -/
noncomputable def cyclicAvgGraph (S : Multiset Γ) (hS_ne : S ≠ 0) : RegularMultigraph Γ :=
  cayleyMultigraph (cyclicAvgMultiset S) (cyclicAvgMultiset_ne_zero hS_ne)
    (isSymmMultiset_cyclicAvgMultiset S)

/-- Definitional unfolding of `cyclicAvgGraph`. -/
theorem cyclicAvgGraph_def (S : Multiset Γ) (hS_ne : S ≠ 0) :
    cyclicAvgGraph S hS_ne = cayleyMultigraph (cyclicAvgMultiset S)
      (cyclicAvgMultiset_ne_zero hS_ne) (isSymmMultiset_cyclicAvgMultiset S) := by rfl

/-- Ergonomic cyclically averaged graph `hS.cyclicAvgGraph` for `hS : IsValidCayleyMultiset S`. -/
noncomputable def IsValidCayleyMultiset.cyclicAvgGraph {S : Multiset Γ}
    (hS : IsValidCayleyMultiset S) : RegularMultigraph Γ :=
  Papers.arxiv_2609_05368.cyclicAvgGraph S hS.ne_zero

/-- Conditional subgroup expectation formula for `adjOp` on `cyclicAvgGraph`. -/
theorem adjOp_cyclicAvgGraph_apply {S : Multiset Γ} (hS_ne : S ≠ 0) (f : Γ → ℝ) (x : Γ) :
    (cyclicAvgGraph S hS_ne).adjOp f x = (1 / (S.card : ℝ)) * (S.map fun s ↦
      (1 / (addOrderOf s : ℝ)) * ∑ l ∈ Finset.range (addOrderOf s), f (x + l • s)).sum := by
  rw [cyclicAvgGraph_def, adjOp_cayleyMultigraph_apply]
  simpa only [smul_eq_mul] using sum_map_cyclicAvgMultiset S (fun u ↦ f (x + u))

/-- Conditional subgroup expectation formula for `metricNumerator` on `cyclicAvgGraph`. -/
theorem metricNumerator_cyclicAvgGraph {S : Multiset Γ} (hS_ne : S ≠ 0) (d : Γ → Γ → ℝ) :
    (cyclicAvgGraph S hS_ne).metricNumerator d =
      (1 / (S.card : ℝ)) * (S.map fun s ↦ (1 / (addOrderOf s : ℝ)) *
        ∑ l ∈ Finset.range (addOrderOf s),
          (1 / (Fintype.card Γ : ℝ)) * ∑ x : Γ, d x (x + l • s)).sum := by
  rw [cyclicAvgGraph_def, metricNumerator_cayleyMultigraph_eq_sum_map]
  simpa only [smul_eq_mul] using
    sum_map_cyclicAvgMultiset S (fun u ↦ (1 / (Fintype.card Γ : ℝ)) * ∑ x : Γ, d x (x + u))

/-- Expectation-notation formula for `metricNumerator` on `cyclicAvgGraph`. -/
theorem metricNumerator_cyclicAvgGraph_expect {S : Multiset Γ} (hS_ne : S ≠ 0) (d : Γ → Γ → ℝ) :
    (cyclicAvgGraph S hS_ne).metricNumerator d =
      (1 / (S.card : ℝ)) * (S.map fun s ↦ (1 / (addOrderOf s : ℝ)) *
        ∑ l ∈ Finset.range (addOrderOf s), 𝔼 x : Γ, d x (x + l • s)).sum := by
  rw [metricNumerator_cyclicAvgGraph]; congr 2; refine Multiset.map_congr rfl fun s _ ↦ ?_
  congr 1; exact Finset.sum_congr rfl fun l _ ↦ (real_expect_eq_sum _).symm

/-- Nonzero-multiple Cayley regular multigraph $G'$ for generators of common order `p ≥ 2`. -/
noncomputable def nonZeroMultGraph (S : Multiset Γ) (hS_ne : S ≠ 0) {p : ℕ} (hp2 : 2 ≤ p)
    (hp : ∀ s ∈ S, addOrderOf s = p) : RegularMultigraph Γ :=
  cayleyMultigraph (nonZeroMultMultiset S p) (nonZeroMultMultiset_ne_zero hS_ne hp2)
    (isSymmMultiset_nonZeroMultMultiset hp)

/-- Pointwise evaluation of the normalized adjacency operator of `nonZeroMultGraph`. -/
theorem adjOp_nonZeroMultGraph_apply {S : Multiset Γ} (hS_ne : S ≠ 0) {p : ℕ} (hp2 : 2 ≤ p)
    (hp : ∀ s ∈ S, addOrderOf s = p) (f : Γ → ℝ) (x : Γ) :
    (nonZeroMultGraph S hS_ne hp2 hp).adjOp f x = (1 / ((S.card : ℝ) * ((p : ℝ) - 1))) *
      (S.map fun s ↦ ∑ l ∈ Finset.Ico 1 p, f (x + l • s)).sum := by
  have hp_sub : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  rw [nonZeroMultGraph, adjOp_cayleyMultigraph_apply, card_nonZeroMultMultiset, Nat.cast_mul,
    hp_sub, nonZeroMultMultiset_def, Multiset.map_bind, Multiset.sum_bind]
  congr 2; refine Multiset.map_congr rfl fun s _ ↦ ?_; rw [Multiset.map_map]; rfl

/-- Operator decomposition $A_{G^\sharp} f = \frac{1}{p} f + \frac{p - 1}{p} A_{G'} f$ for
generators of common order `p ≥ 2`. -/
theorem adjOp_cyclicAvgGraph_eq_nonZeroMultGraph {S : Multiset Γ} (hS_ne : S ≠ 0) {p : ℕ}
    (hp2 : 2 ≤ p) (hp : ∀ s ∈ S, addOrderOf s = p) (f : Γ → ℝ) :
    (cyclicAvgGraph S hS_ne).adjOp f = (1 / (p : ℝ)) • f +
      (((p : ℝ) - 1) / (p : ℝ)) • (nonZeroMultGraph S hS_ne hp2 hp).adjOp f := by
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith [show (2 : ℝ) ≤ (p : ℝ) by exact_mod_cast hp2]
  have hScard_ne : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Multiset.card_pos.mpr hS_ne).ne'
  ext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [adjOp_cyclicAvgGraph_apply, adjOp_nonZeroMultGraph_apply]
  have hsplit : Finset.range p = insert 0 (Finset.Ico 1 p) := by
    ext l; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  have hmap : (S.map fun s ↦
        (1 / (addOrderOf s : ℝ)) * ∑ l ∈ Finset.range (addOrderOf s), f (x + l • s)) =
      S.map (fun s ↦
        (1 / (p : ℝ)) * f x + (1 / (p : ℝ)) * ∑ l ∈ Finset.Ico 1 p, f (x + l • s)) :=
    Multiset.map_congr rfl fun s hs ↦ by
      rw [hp s hs, hsplit, Finset.sum_insert (by simp), zero_smul, add_zero, mul_add]
  rw [hmap, multiset_sum_add_real, multiset_sum_const_real', multiset_sum_mul_real]
  field_simp [hp_ne, hp1_ne, hScard_ne]

/-- Normalized Laplacian rescaling $L_{G^\sharp} = \frac{p - 1}{p} L_{G'}$ for common generator
order `p ≥ 2`. -/
theorem lapOp_cyclicAvgGraph_eq_nonZeroMultGraph {S : Multiset Γ} (hS_ne : S ≠ 0) {p : ℕ}
    (hp2 : 2 ≤ p) (hp : ∀ s ∈ S, addOrderOf s = p) :
    (cyclicAvgGraph S hS_ne).lapOp =
      (((p : ℝ) - 1) / (p : ℝ)) • (nonZeroMultGraph S hS_ne hp2 hp).lapOp := by
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext f x
  simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, RegularMultigraph.lapOp_apply]
  rw [congr_fun (adjOp_cyclicAvgGraph_eq_nonZeroMultGraph hS_ne hp2 hp f) x]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp [hp_ne]; ring

end CyclicAvgGraph

/-! ### 2. Averaged Cyclic Path Inequality and Metric Comparison -/

section AveragedPathAndMetricComparison
variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]

private lemma expect_semimetric_nsmul_le {d : Γ → Γ → ℝ} (hd : IsSemimetric d) (s : Γ) (k : ℕ) :
    (𝔼 x : Γ, d x (x + k • s)) ≤ (k : ℝ) * (𝔼 x : Γ, d x (x + s)) := by
  simp_rw [real_expect_eq_sum]
  induction k with
  | zero => simp [hd.2.1]
  | succ k ih =>
    have htri : ∑ x : Γ, d x (x + (k + 1) • s) ≤
        (∑ x : Γ, d x (x + k • s)) + ∑ x : Γ, d x (x + s) := by
      calc
        ∑ x : Γ, d x (x + (k + 1) • s)
            ≤ ∑ x : Γ, (d x (x + k • s) + d (x + k • s) (x + k • s + s)) :=
          Finset.sum_le_sum fun x _ ↦ by
            rw [add_nsmul, one_nsmul, ← add_assoc]; exact hd.2.2.2 x (x + k • s) (x + k • s + s)
        _ = (∑ x : Γ, d x (x + k • s)) + ∑ x : Γ, d x (x + s) := by
          rw [Finset.sum_add_distrib, sum_add_right_eq (fun u ↦ d u (u + s)) (k • s)]
    have hmul := mul_le_mul_of_nonneg_left htri (by positivity : (0 : ℝ) ≤ 1 / (Fintype.card Γ : ℝ))
    push_cast; linarith

private lemma expect_semimetric_neg_eq {d : Γ → Γ → ℝ} (hd : IsSemimetric d) (u : Γ) :
    (𝔼 x : Γ, d x (x + (-u))) = 𝔼 x : Γ, d x (x + u) := by
  simp_rw [real_expect_eq_sum]; congr 1
  simp_rw [show ∀ x : Γ, d x (x + (-u)) = d (x - u) (x - u + u) from fun x ↦ by
    rw [sub_add_cancel, ← sub_eq_add_neg, hd.2.2.1]]
  exact sum_sub_eq (fun y ↦ d y (y + u)) u

/-- Averaged cyclic path inequality: for any semimetric `d` on `Γ`, `s : Γ`, and
`l ≤ addOrderOf s`, `𝔼 x, d x (x + l • s) ≤ cycleDist (addOrderOf s) l * 𝔼 x, d x (x + s)`. -/
theorem expect_semimetric_nsmul_le_cycleDist {d : Γ → Γ → ℝ} (hd : IsSemimetric d) (s : Γ)
    {l : ℕ} (hl : l ≤ addOrderOf s) :
    (𝔼 x : Γ, d x (x + l • s)) ≤ (cycleDist (addOrderOf s) l : ℝ) * (𝔼 x : Γ, d x (x + s)) := by
  rw [cycleDist_def]; rcases le_total l (addOrderOf s - l) with hle | hge
  · rw [min_eq_left hle]; exact expect_semimetric_nsmul_le hd s l
  · rw [min_eq_right hge]
    have hneg : l • s = -((addOrderOf s - l) • s) := eq_neg_of_add_eq_zero_left
      (by rw [← add_nsmul, Nat.add_sub_of_le hl]; exact addOrderOf_nsmul_eq_zero (x := s))
    rw [hneg, expect_semimetric_neg_eq hd]; exact expect_semimetric_nsmul_le hd s (addOrderOf s - l)

/-- Averaged cyclic path inequality for strict residue indices `l < addOrderOf s`. -/
theorem expect_semimetric_nsmul_le_cycleDist_of_lt {d : Γ → Γ → ℝ} (hd : IsSemimetric d)
    (s : Γ) {l : ℕ} (hl : l < addOrderOf s) :
    (𝔼 x : Γ, d x (x + l • s)) ≤ (cycleDist (addOrderOf s) l : ℝ) * (𝔼 x : Γ, d x (x + s)) :=
  expect_semimetric_nsmul_le_cycleDist hd s hl.le

/-- Averaging `d x (x + l • s)` uniformly over `0 ≤ l < addOrderOf s` loses at most
`avgCycleDist (addOrderOf s)`. -/
theorem avg_expect_semimetric_nsmul_le {d : Γ → Γ → ℝ} (hd : IsSemimetric d) (s : Γ) :
    (1 / (addOrderOf s : ℝ)) * (∑ l ∈ Finset.range (addOrderOf s), 𝔼 x : Γ, d x (x + l • s)) ≤
      avgCycleDist (addOrderOf s) * (𝔼 x : Γ, d x (x + s)) := by
  have hsum : (∑ l ∈ Finset.range (addOrderOf s), 𝔼 x : Γ, d x (x + l • s)) ≤
      (∑ l ∈ Finset.range (addOrderOf s), (cycleDist (addOrderOf s) l : ℝ)) *
        (𝔼 x : Γ, d x (x + s)) := by
    rw [Finset.sum_mul]; exact Finset.sum_le_sum fun l hl ↦
      expect_semimetric_nsmul_le_cycleDist hd s (Finset.mem_range.mp hl).le
  have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / (addOrderOf s : ℝ))
  rw [avgCycleDist_def]; linarith

/-- Metric numerator comparison under full cyclic averaging: `N_{G^\sharp}(d) ≤ ρ(S) · N_G(d)`. -/
theorem metricNumerator_cyclicAvgGraph_le {S : Multiset Γ} (hS_ne : S ≠ 0)
    (hS_symm : IsSymmMultiset S) {d : Γ → Γ → ℝ} (hd : IsSemimetric d) :
    (cyclicAvgGraph S hS_ne).metricNumerator d ≤
      maxAvgCycleDist S * (cayleyMultigraph S hS_ne hS_symm).metricNumerator d := by
  rw [metricNumerator_cyclicAvgGraph_expect, metricNumerator_cayleyMultigraph_eq_sum_map]
  simp_rw [← real_expect_eq_sum]
  have hexp_nn : ∀ s : Γ, 0 ≤ 𝔼 x : Γ, d x (x + s) := fun s ↦ by
    rw [real_expect_eq_sum]; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ ↦ hd.1 _ _)
  have hle := multiset_sum_le_sum_real S fun s hs ↦
    (avg_expect_semimetric_nsmul_le hd s).trans
      (mul_le_mul_of_nonneg_right (avgCycleDist_addOrderOf_le_maxAvgCycleDist hs) (hexp_nn s))
  rw [multiset_sum_mul_real] at hle
  linarith [mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 1 / (S.card : ℝ))]

omit [AddCommGroup Γ] in
private lemma sInf_metric_ratio_le_mul [Nontrivial Γ] {P : (Γ → Γ → ℝ) → Prop}
    (hcut : ∀ A : Set Γ, P (cutMetric A)) (hsemi : ∀ {d}, P d → IsSemimetric d)
    (H₁ H₂ : RegularMultigraph Γ) {c : ℝ} (hc : 0 ≤ c)
    (hnum : ∀ {d}, IsSemimetric d → H₁.metricNumerator d ≤ c * H₂.metricNumerator d) :
    sInf {r : ℝ | ∃ d, P d ∧ 0 < metricDenominator d ∧
        r = H₁.metricNumerator d / metricDenominator d} ≤
      c * sInf {r : ℝ | ∃ d, P d ∧ 0 < metricDenominator d ∧
        r = H₂.metricNumerator d / metricDenominator d} := by
  obtain ⟨x₀, y₀, hxy⟩ := exists_pair_ne Γ
  have hA : IsNontrivialCut ({x₀} : Set Γ) :=
    ⟨⟨x₀, rfl⟩, fun hu ↦ hxy.symm (by simpa using (hu ▸ Set.mem_univ y₀ : y₀ ∈ ({x₀} : Set Γ)))⟩
  have hd₀_pos : 0 < metricDenominator (cutMetric ({x₀} : Set Γ)) :=
    cutDenominator_eq_metricDenominator_cutMetric ({x₀} : Set Γ) ▸ cutDenominator_pos_iff.mpr hA
  have hlb₁ : BddBelow {r : ℝ | ∃ d, P d ∧ 0 < metricDenominator d ∧
      r = H₁.metricNumerator d / metricDenominator d} :=
    ⟨0, fun _ ⟨d, hd, hD, hr⟩ ↦ hr ▸ div_nonneg (mul_nonneg (by positivity) <|
      Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦
        mul_nonneg (Nat.cast_nonneg _) ((hsemi hd).1 x y)) hD.le⟩
  have hpt : ∀ d, P d → 0 < metricDenominator d →
      sInf {r : ℝ | ∃ d', P d' ∧ 0 < metricDenominator d' ∧
        r = H₁.metricNumerator d' / metricDenominator d'} ≤
        c * (H₂.metricNumerator d / metricDenominator d) := fun d hd hD ↦
    (csInf_le hlb₁ ⟨d, hd, hD, rfl⟩).trans
      ((div_le_div_of_nonneg_right (hnum (hsemi hd)) hD.le).trans_eq (mul_div_assoc _ _ _))
  rcases hc.eq_or_lt with rfl | hc_pos
  · simpa using hpt (cutMetric {x₀}) (hcut {x₀}) hd₀_pos
  · rw [← div_le_iff₀' hc_pos]; refine le_csInf ⟨_, cutMetric {x₀}, hcut {x₀}, hd₀_pos, rfl⟩ ?_
    rintro r ⟨d, hd, hD, rfl⟩; exact (div_le_iff₀' hc_pos).mpr (hpt d hd hD)

/-- Goemans–Linial SDP comparison under full cyclic averaging:
$\mathrm{GL}(G^\sharp) \le \rho(S) \cdot \mathrm{GL}(G)$. -/
theorem glSDP_cyclicAvgGraph_le [Nontrivial Γ] {S : Multiset Γ} (hS_ne : S ≠ 0)
    (hS_symm : IsSymmMultiset S) : (cyclicAvgGraph S hS_ne).glSDP ≤
      maxAvgCycleDist S * (cayleyMultigraph S hS_ne hS_symm).glSDP := by
  rw [RegularMultigraph.glSDP_def, RegularMultigraph.glSDP_def]
  exact sInf_metric_ratio_le_mul isGLFeasible_cutMetric (fun hd ↦ hd.isSemimetric) _ _
    (maxAvgCycleDist_nonneg S) (metricNumerator_cyclicAvgGraph_le hS_ne hS_symm)

/-- Semimetric relaxation comparison under full cyclic averaging. -/
theorem metricRelaxation_cyclicAvgGraph_le [Nontrivial Γ] {S : Multiset Γ} (hS_ne : S ≠ 0)
    (hS_symm : IsSymmMultiset S) : (cyclicAvgGraph S hS_ne).metricRelaxation ≤
      maxAvgCycleDist S * (cayleyMultigraph S hS_ne hS_symm).metricRelaxation := by
  rw [RegularMultigraph.metricRelaxation_def, RegularMultigraph.metricRelaxation_def]
  exact sInf_metric_ratio_le_mul (fun A ↦ (isGLFeasible_cutMetric A).isSemimetric) id _ _
    (maxAvgCycleDist_nonneg S) (metricNumerator_cyclicAvgGraph_le hS_ne hS_symm)

/-- Ergonomic Goemans–Linial SDP averaging bound for `hS : IsValidCayleyMultiset S`. -/
theorem IsValidCayleyMultiset.glSDP_cyclicAvgGraph_le {S : Multiset Γ}
    (hS : IsValidCayleyMultiset S) :
    hS.cyclicAvgGraph.glSDP ≤ maxAvgCycleDist S * hS.cayley.glSDP := by
  have := hS.nontrivial; exact Papers.arxiv_2609_05368.glSDP_cyclicAvgGraph_le hS.ne_zero hS.symm

/-- Ergonomic semimetric relaxation averaging bound for `hS : IsValidCayleyMultiset S`. -/
theorem IsValidCayleyMultiset.metricRelaxation_cyclicAvgGraph_le {S : Multiset Γ}
    (hS : IsValidCayleyMultiset S) :
    hS.cyclicAvgGraph.metricRelaxation ≤ maxAvgCycleDist S * hS.cayley.metricRelaxation := by
  have := hS.nontrivial
  exact Papers.arxiv_2609_05368.metricRelaxation_cyclicAvgGraph_le hS.ne_zero hS.symm

end AveragedPathAndMetricComparison

/-! ### 3. Simplified Fourier Spectrum, Kernel Rounding, and General Bound -/

section CharMoveProbDef
variable {Γ : Type*} [AddCommGroup Γ]

/-- Probability $\Pr_{s \sim S}[\chi(s) \ne 1]$ that a random generator in `S` moves `χ`. -/
noncomputable def charMoveProb (S : Multiset Γ) (χ : AddChar Γ ℂ) : ℝ :=
  (1 / (S.card : ℝ)) * (S.map fun s ↦ @ite ℝ (χ s ≠ 1) (Classical.propDecidable _) 1 0).sum

/-- Definitional unfolding of `charMoveProb`. -/
theorem charMoveProb_def (S : Multiset Γ) (χ : AddChar Γ ℂ) :
    charMoveProb S χ = (1 / (S.card : ℝ)) *
      (S.map fun s ↦ @ite ℝ (χ s ≠ 1) (Classical.propDecidable _) 1 0).sum := by rfl

/-- `charMoveProb S χ` is nonnegative. -/
theorem charMoveProb_nonneg (S : Multiset Γ) (χ : AddChar Γ ℂ) : 0 ≤ charMoveProb S χ :=
  mul_nonneg (by positivity) (multiset_sum_nonneg_real S fun _ _ ↦ by split_ifs <;> norm_num)

/-- On the trivial character `1`, `charMoveProb S 1 = 0`. -/
@[simp, grind =]
theorem charMoveProb_one (S : Multiset Γ) : charMoveProb S (1 : AddChar Γ ℂ) = 0 := by
  simp [charMoveProb_def]

private lemma sum_range_addOrderOf_addChar (χ : AddChar Γ ℂ) (s : Γ) :
    (∑ l ∈ Finset.range (addOrderOf s), χ (l • s)) =
      @ite ℂ (χ s = 1) (Classical.propDecidable _) (addOrderOf s : ℂ) 0 := by
  simp_rw [χ.map_nsmul_eq_pow]; split_ifs with hs
  · simp [hs]
  · have hmul : (χ s - 1) * ∑ l ∈ Finset.range (addOrderOf s), (χ s) ^ l = 0 := by
      rw [mul_geom_sum, addChar_pow_addOrderOf, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hs)

end CharMoveProbDef

section SaturatedSpectrum
variable {Γ : Type*} [AddCommGroup Γ] [Finite Γ]

/-- Normalized adjacency eigenvalue of `cyclicAvgMultiset S` at `χ`. -/
theorem charAdjEigenvalue_cyclicAvgMultiset {S : Multiset Γ} (_hS_ne : S ≠ 0) (χ : AddChar Γ ℂ) :
    charAdjEigenvalue (cyclicAvgMultiset S) χ = (1 / (S.card : ℝ)) *
      (S.map fun s ↦ @ite ℝ (χ s = 1) (Classical.propDecidable _) 1 0).sum := by
  have hcoe := charAdjEigenvalue_coe_eq (isSymmMultiset_cyclicAvgMultiset S) χ
  have hsum := sum_map_cyclicAvgMultiset S (χ : Γ → ℂ)
  rw [show ((1 / ((cyclicAvgMultiset S).card : ℝ)) • ((cyclicAvgMultiset S).map (χ : Γ → ℂ)).sum) =
      (1 / ((cyclicAvgMultiset S).card : ℂ)) * ((cyclicAvgMultiset S).map χ).sum by
        rw [Algebra.smul_def]; push_cast; rfl, hcoe] at hsum
  have hmap : (S.map fun s ↦
      (1 / (addOrderOf s : ℝ)) • ∑ l ∈ Finset.range (addOrderOf s), χ (l • s)) =
      S.map (fun s ↦ ((@ite ℝ (χ s = 1) (Classical.propDecidable _) 1 0 : ℝ) : ℂ)) := by
    refine Multiset.map_congr rfl fun s _ ↦ ?_
    have hr_ne : (addOrderOf s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (addOrderOf_pos_of_finite s).ne'
    rw [sum_range_addOrderOf_addChar, Algebra.smul_def]
    split_ifs <;> [ (push_cast; field_simp [hr_ne]); simp ]
  have hcast_sum : ∀ T : Multiset ℝ, (T.map (fun r : ℝ ↦ (r : ℂ))).sum = ((T.sum : ℝ) : ℂ) :=
    fun T ↦ by induction T using Multiset.induction_on <;> simp [*]
  rw [hmap, show (S.map fun s ↦ ((@ite ℝ (χ s = 1) (Classical.propDecidable _) 1 0 : ℝ) : ℂ)) =
      ((S.map fun s ↦ @ite ℝ (χ s = 1) (Classical.propDecidable _) 1 0).map
        fun r : ℝ ↦ (r : ℂ)) by rw [Multiset.map_map]; rfl, hcast_sum, Algebra.smul_def] at hsum
  simp only [Complex.coe_algebraMap, ← Complex.ofReal_mul] at hsum
  exact Complex.ofReal_injective hsum

/-- Exact saturated Fourier spectrum $\lambda_\chi(G^\sharp) = \Pr_{s \sim S}[\chi(s) \ne 1]$. -/
theorem charLapEigenvalue_cyclicAvgGraph {S : Multiset Γ} (hS_ne : S ≠ 0) (χ : AddChar Γ ℂ) :
    charLapEigenvalue (cyclicAvgMultiset S) χ = charMoveProb S χ := by
  have hScard_ne : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Multiset.card_pos.mpr hS_ne).ne'
  rw [charLapEigenvalue_def, charAdjEigenvalue_cyclicAvgMultiset hS_ne, charMoveProb_def]
  conv_lhs => arg 1; rw [show (1 : ℝ) = (1 / (S.card : ℝ)) * (S.map fun _ ↦ (1 : ℝ)).sum by
    rw [multiset_sum_const_real']; field_simp [hScard_ne]]
  rw [← mul_sub, ← multiset_sum_sub_real]
  congr 2; refine Multiset.map_congr rfl fun s _ ↦ by by_cases hs : χ s = 1 <;> simp [hs]

/-- Existence of a nontrivial character minimizing `charMoveProb S` on a nontrivial finite group. -/
theorem exists_ne_one_min_charMoveProb [Nontrivial Γ] (S : Multiset Γ) :
    ∃ χ_star : AddChar Γ ℂ, χ_star ≠ 1 ∧
      ∀ χ : AddChar Γ ℂ, χ ≠ 1 → charMoveProb S χ_star ≤ charMoveProb S χ := by
  classical cases nonempty_fintype Γ
  obtain ⟨χ₀, hχ₀⟩ := exists_addChar_ne_one Γ
  obtain ⟨χ_star, hmem, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun χ ↦ χ ≠ 1)
    (charMoveProb S) ⟨χ₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hχ₀⟩⟩
  exact ⟨χ_star, (Finset.mem_filter.mp hmem).2,
    fun χ hχ ↦ hmin χ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hχ⟩)⟩

end SaturatedSpectrum

section KernelRoundingAndGeneralBound
variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]

/-- Complex normalized Laplacian eigenfunction identity on `cyclicAvgGraph`:
`L_{G^\sharp} χ = Pr_{s ~ S}[χ(s) ≠ 1] • χ`. -/
theorem lapOpComplex_cyclicAvgGraph_addChar {S : Multiset Γ} (hS_ne : S ≠ 0) (χ : AddChar Γ ℂ) :
    (cyclicAvgGraph S hS_ne).lapOpComplex (χ : Γ → ℂ) = (charMoveProb S χ : ℂ) • (χ : Γ → ℂ) := by
  rw [cyclicAvgGraph_def, lapOpComplex_addChar, charLapEigenvalue_cyclicAvgGraph hS_ne]

/-- Uniform separation denominator $D(\ker \chi) = 2 (q - 1) / q^2$ for $q = |\chi(\Gamma)|$. -/
theorem cutDenominator_charKer (χ : AddChar Γ ℂ) :
    cutDenominator (charKer χ : Set Γ) =
      2 * ((charImageCard χ : ℝ) - 1) / ((charImageCard χ : ℝ) ^ 2) := by
  have hq_ne : (charImageCard χ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (charImageCard_pos χ).ne'
  rw [cutDenominator_eq_two_mul_cutDensity, cutDensity_charKer]; field_simp [hq_ne]

/-- Edge-crossing numerator $N_G(\ker \chi) = \frac{2}{q} \Pr_{s \sim S}[\chi(s) \ne 1]$. -/
theorem cutNumerator_charKer {S : Multiset Γ} (hS_ne : S ≠ 0) (hS_symm : IsSymmMultiset S)
    (χ : AddChar Γ ℂ) :
    (cayleyMultigraph S hS_ne hS_symm).cutNumerator (charKer χ : Set Γ) =
      (2 / (charImageCard χ : ℝ)) * charMoveProb S χ := by
  rw [(cayleyMultigraph S hS_ne hS_symm).cutNumerator_eq_metricNumerator_cutMetric,
    metricNumerator_cayleyMultigraph_eq_sum_map, charMoveProb_def]
  have hstep : ∀ s : Γ,
      (1 / (Fintype.card Γ : ℝ)) * (∑ x : Γ, cutMetric (charKer χ : Set Γ) x (x + s)) =
        (2 / (charImageCard χ : ℝ)) * @ite ℝ (χ s ≠ 1) (Classical.propDecidable _) 1 0 := fun s ↦ by
    by_cases hs : χ s = 1
    · simp only [hs, ne_eq, not_true_eq_false, ↓reduceIte, mul_zero]
      simp_rw [show ∀ x : Γ, cutMetric (charKer χ : Set Γ) x (x + s) = 0 from fun x ↦ by
        have hiff : (x ∈ (charKer χ : Set Γ)) ↔ (x + s ∈ (charKer χ : Set Γ)) := by
          simp only [SetLike.mem_coe, mem_charKer_iff, χ.map_add_eq_mul, hs, mul_one]
        by_cases hx : x ∈ (charKer χ : Set Γ)
        · simp [cutMetric_apply, hx, hiff.mp hx]
        · have hxs : x + s ∉ (charKer χ : Set Γ) := fun h ↦ hx (hiff.mpr h)
          simp [cutMetric_apply, hx, hxs]]; simp
    · simp only [hs, ne_eq, not_false_eq_true, ↓reduceIte, mul_one]
      simp_rw [show ∀ x : Γ, cutMetric (charKer χ : Set Γ) x (x + s) =
          cutInd (charKer χ : Set Γ) x + cutInd (charKer χ : Set Γ) (x + s) from fun x ↦ by
        by_cases hx : x ∈ (charKer χ : Set Γ)
        · have hxs : x + s ∉ (charKer χ : Set Γ) :=
            by simpa [mem_charKer_iff, χ.map_add_eq_mul, mem_charKer_iff.mp hx] using hs
          simp [cutMetric_apply, hx, hxs]
        · by_cases hxs : x + s ∈ (charKer χ : Set Γ) <;> simp [cutMetric_apply, hx, hxs],
        Finset.sum_add_distrib, sum_add_right_eq (cutInd (charKer χ : Set Γ)) s, sum_cutInd]
      have hd := cutDensity_charKer χ; rw [cutDensity_def] at hd
      calc
        1 / (Fintype.card Γ : ℝ) *
            ((Nat.card (charKer χ : Set Γ) : ℝ) + (Nat.card (charKer χ : Set Γ) : ℝ))
            = 2 * ((Nat.card (charKer χ : Set Γ) : ℝ) / (Fintype.card Γ : ℝ)) := by ring
        _ = 2 / (charImageCard χ : ℝ) := by rw [hd]; ring
  rw [Multiset.map_congr rfl fun s _ ↦ hstep s, multiset_sum_mul_real]; ring

/-- Kernel cut sparsity formula $\psi_G(\ker \chi) = \frac{q}{q - 1} \Pr_{s \sim S}[\chi(s) \ne 1]$
for `χ ≠ 1`. -/
theorem cutSparsity_charKer_eq_mul_charMoveProb {S : Multiset Γ} (hS_ne : S ≠ 0)
    (hS_symm : IsSymmMultiset S) {χ : AddChar Γ ℂ} (hχ : χ ≠ 1) :
    (cayleyMultigraph S hS_ne hS_symm).cutSparsity (charKer χ : Set Γ) =
      ((charImageCard χ : ℝ) / ((charImageCard χ : ℝ) - 1)) * charMoveProb S χ := by
  have hq2R : (2 : ℝ) ≤ (charImageCard χ : ℝ) := by
    exact_mod_cast (two_le_charImageCard_iff χ).mpr hχ
  rw [RegularMultigraph.cutSparsity_def, cutNumerator_charKer, cutDenominator_charKer]
  field_simp [show (charImageCard χ : ℝ) ≠ 0 by linarith,
    show (charImageCard χ : ℝ) - 1 ≠ 0 by linarith]

/-- Kernel cut sparsity in terms of `cyclicAvgMultiset`:
$\psi_G(\ker \chi) = \frac{q}{q - 1} \lambda_\chi(G^\sharp)$ for `χ ≠ 1`. -/
theorem cutSparsity_charKer_eq_mul_charLapEigenvalue_cyclicAvg {S : Multiset Γ} (hS_ne : S ≠ 0)
    (hS_symm : IsSymmMultiset S) {χ : AddChar Γ ℂ} (hχ : χ ≠ 1) :
    (cayleyMultigraph S hS_ne hS_symm).cutSparsity (charKer χ : Set Γ) =
      ((charImageCard χ : ℝ) / ((charImageCard χ : ℝ) - 1)) *
        charLapEigenvalue (cyclicAvgMultiset S) χ := by
  rw [cutSparsity_charKer_eq_mul_charMoveProb hS_ne hS_symm hχ,
    charLapEigenvalue_cyclicAvgGraph hS_ne]

/-- Bounds `0 ≤ q / (q - 1) ≤ 2` on the image-size factor for `χ ≠ 1`. -/
theorem charImageCard_div_sub_one_bounds {χ : AddChar Γ ℂ} (hχ : χ ≠ 1) :
    0 ≤ (charImageCard χ : ℝ) / ((charImageCard χ : ℝ) - 1) ∧
      (charImageCard χ : ℝ) / ((charImageCard χ : ℝ) - 1) ≤ 2 := by
  have hq2 : (2 : ℝ) ≤ (charImageCard χ : ℝ) := by
    exact_mod_cast (two_le_charImageCard_iff χ).mpr hχ
  have hden_pos : (0 : ℝ) < (charImageCard χ : ℝ) - 1 := by linarith
  exact ⟨div_nonneg (by linarith) hden_pos.le, (div_le_iff₀ hden_pos).mpr (by linarith)⟩

/-- Minimizer of `charMoveProb S` among nontrivial characters attains
`(cyclicAvgGraph S hS_ne).lambda2`. -/
theorem charMoveProb_eq_lambda2_cyclicAvgGraph_of_min [Nontrivial Γ] {S : Multiset Γ}
    (hS_ne : S ≠ 0) {χ_star : AddChar Γ ℂ} (hχ_star : χ_star ≠ 1)
    (hmin : ∀ χ : AddChar Γ ℂ, χ ≠ 1 → charMoveProb S χ_star ≤ charMoveProb S χ) :
    charMoveProb S χ_star = (cyclicAvgGraph S hS_ne).lambda2 := by
  obtain ⟨ψ, hψ_ne, hψ_eq⟩ := exists_ne_one_charLapEigenvalue_eq_lambda2
    (cyclicAvgMultiset_ne_zero hS_ne) (isSymmMultiset_cyclicAvgMultiset S)
  rw [← cyclicAvgGraph_def S hS_ne, charLapEigenvalue_cyclicAvgGraph hS_ne] at hψ_eq
  refine le_antisymm (hψ_eq ▸ hmin ψ hψ_ne) ?_
  rw [← charLapEigenvalue_cyclicAvgGraph hS_ne, cyclicAvgGraph_def S hS_ne]
  exact charLapEigenvalue_ge_lambda2 (cyclicAvgMultiset_ne_zero hS_ne)
    (isSymmMultiset_cyclicAvgMultiset S) hχ_star

/-- Kernel cut SDP bound $\psi_G(\ker \chi^*) \le \frac{q^*}{q^* - 1} \rho(S) \mathrm{GL}(G)$. -/
theorem cutSparsity_charKer_le_mul_glSDP [Nontrivial Γ] {S : Multiset Γ} (hS_ne : S ≠ 0)
    (hS_symm : IsSymmMultiset S) {χ_star : AddChar Γ ℂ} (hχ_star : χ_star ≠ 1)
    (hmin : ∀ χ : AddChar Γ ℂ, χ ≠ 1 → charMoveProb S χ_star ≤ charMoveProb S χ) :
    (cayleyMultigraph S hS_ne hS_symm).cutSparsity (charKer χ_star : Set Γ) ≤
      ((charImageCard χ_star : ℝ) / ((charImageCard χ_star : ℝ) - 1)) *
        maxAvgCycleDist S * (cayleyMultigraph S hS_ne hS_symm).glSDP := by
  have hprob_le : charMoveProb S χ_star ≤
      maxAvgCycleDist S * (cayleyMultigraph S hS_ne hS_symm).glSDP := by
    rw [charMoveProb_eq_lambda2_cyclicAvgGraph_of_min hS_ne hχ_star hmin]
    exact (cyclicAvgGraph S hS_ne).lambda2_le_glSDP.trans (glSDP_cyclicAvgGraph_le hS_ne hS_symm)
  rw [cutSparsity_charKer_eq_mul_charMoveProb hS_ne hS_symm hχ_star, mul_assoc]
  exact mul_le_mul_of_nonneg_left hprob_le (charImageCard_div_sub_one_bounds hχ_star).1

/-- Quotient rounding bound
$\mathrm{round}(\chi^*) \le \frac{q^*}{q^* - 1} \rho(S) \mathrm{GL}(G)$. -/
theorem roundVal_le_mul_glSDP [Nontrivial Γ] {S : Multiset Γ} (hS_ne : S ≠ 0)
    (hS_symm : IsSymmMultiset S) {χ_star : AddChar Γ ℂ} (hχ_star : χ_star ≠ 1)
    (hmin : ∀ χ : AddChar Γ ℂ, χ ≠ 1 → charMoveProb S χ_star ≤ charMoveProb S χ) :
    roundVal S hS_ne hS_symm χ_star ≤
      ((charImageCard χ_star : ℝ) / ((charImageCard χ_star : ℝ) - 1)) *
        maxAvgCycleDist S * (cayleyMultigraph S hS_ne hS_symm).glSDP :=
  (roundVal_le_cutSparsity_charKer hS_ne hS_symm hχ_star).trans
    (cutSparsity_charKer_le_mul_glSDP hS_ne hS_symm hχ_star hmin)

/-- Factor bound $\frac{q^*}{q^* - 1} \rho(S) \mathrm{GL}(G) \le 2 \rho(S) \mathrm{GL}(G)$. -/
theorem imageFactor_mul_maxAvgCycleDist_mul_glSDP_le [Nontrivial Γ] {S : Multiset Γ}
    (hS_ne : S ≠ 0) (hS_symm : IsSymmMultiset S) {χ_star : AddChar Γ ℂ} (hχ_star : χ_star ≠ 1) :
    ((charImageCard χ_star : ℝ) / ((charImageCard χ_star : ℝ) - 1)) *
        maxAvgCycleDist S * (cayleyMultigraph S hS_ne hS_symm).glSDP ≤
      2 * maxAvgCycleDist S * (cayleyMultigraph S hS_ne hS_symm).glSDP := by
  have hgl_nn : 0 ≤ (cayleyMultigraph S hS_ne hS_symm).glSDP :=
    (cayleyMultigraph S hS_ne hS_symm).lambda2_nonneg.trans
      (cayleyMultigraph S hS_ne hS_symm).lambda2_le_glSDP
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_right (charImageCard_div_sub_one_bounds hχ_star).2
    (mul_nonneg (maxAvgCycleDist_nonneg S) hgl_nn)

/-- Full general cyclic-averaging and quotient-rounding chain for a minimizer `χ_star ≠ 1`. -/
theorem general_cyclic_averaging_chain [Nontrivial Γ] {S : Multiset Γ} (hS_ne : S ≠ 0)
    (hS_symm : IsSymmMultiset S) {χ_star : AddChar Γ ℂ} (hχ_star : χ_star ≠ 1)
    (hmin : ∀ χ : AddChar Γ ℂ, χ ≠ 1 → charMoveProb S χ_star ≤ charMoveProb S χ) :
    (cayleyMultigraph S hS_ne hS_symm).sparsestCut ≤ roundVal S hS_ne hS_symm χ_star ∧
      roundVal S hS_ne hS_symm χ_star ≤
        (cayleyMultigraph S hS_ne hS_symm).cutSparsity (charKer χ_star : Set Γ) ∧
      (cayleyMultigraph S hS_ne hS_symm).cutSparsity (charKer χ_star : Set Γ) ≤
        ((charImageCard χ_star : ℝ) / ((charImageCard χ_star : ℝ) - 1)) *
          maxAvgCycleDist S * (cayleyMultigraph S hS_ne hS_symm).glSDP ∧
      ((charImageCard χ_star : ℝ) / ((charImageCard χ_star : ℝ) - 1)) *
          maxAvgCycleDist S * (cayleyMultigraph S hS_ne hS_symm).glSDP ≤
        2 * maxAvgCycleDist S * (cayleyMultigraph S hS_ne hS_symm).glSDP :=
  ⟨sparsestCut_le_roundVal hS_ne hS_symm hχ_star,
    roundVal_le_cutSparsity_charKer hS_ne hS_symm hχ_star,
    cutSparsity_charKer_le_mul_glSDP hS_ne hS_symm hχ_star hmin,
    imageFactor_mul_maxAvgCycleDist_mul_glSDP_le hS_ne hS_symm hχ_star⟩

/-- Ergonomic general cyclic-averaging chain for `hS : IsValidCayleyMultiset S`. -/
theorem IsValidCayleyMultiset.general_cyclic_averaging_chain {S : Multiset Γ}
    (hS : IsValidCayleyMultiset S) {χ_star : AddChar Γ ℂ} (hχ_star : χ_star ≠ 1)
    (hmin : ∀ χ : AddChar Γ ℂ, χ ≠ 1 → charMoveProb S χ_star ≤ charMoveProb S χ) :
    hS.cayley.sparsestCut ≤ hS.roundVal χ_star ∧
      hS.roundVal χ_star ≤ hS.cayley.cutSparsity (charKer χ_star : Set Γ) ∧
      hS.cayley.cutSparsity (charKer χ_star : Set Γ) ≤
        ((charImageCard χ_star : ℝ) / ((charImageCard χ_star : ℝ) - 1)) *
          maxAvgCycleDist S * hS.cayley.glSDP ∧
      ((charImageCard χ_star : ℝ) / ((charImageCard χ_star : ℝ) - 1)) *
          maxAvgCycleDist S * hS.cayley.glSDP ≤ 2 * maxAvgCycleDist S * hS.cayley.glSDP := by
  have := hS.nontrivial
  exact Papers.arxiv_2609_05368.general_cyclic_averaging_chain hS.ne_zero hS.symm hχ_star hmin

/-- Unconditional integrality gap inequality $\psi(G) \le 2 \rho(S) \mathrm{GL}(G)$. -/
theorem sparsestCut_le_two_mul_maxAvgCycleDist_mul_glSDP {S : Multiset Γ}
    (hS : IsValidCayleyMultiset S) :
    hS.cayley.sparsestCut ≤ 2 * maxAvgCycleDist S * hS.cayley.glSDP := by
  have := hS.nontrivial; obtain ⟨χ_star, hχ_star, hmin⟩ := exists_ne_one_min_charMoveProb S
  obtain ⟨h1, h2, h3, h4⟩ := hS.general_cyclic_averaging_chain hχ_star hmin
  exact h1.trans (h2.trans (h3.trans h4))

/-- Ratio integrality gap bound $\psi(G) / \mathrm{GL}(G) \le 2 \rho(S)$ for connected Cayley
multigraphs. -/
theorem sparsestCut_div_glSDP_le_two_mul_maxAvgCycleDist {S : Multiset Γ}
    (hS : IsValidCayleyMultiset S) (hconn : hS.cayley.IsConnected) :
    hS.cayley.sparsestCut / hS.cayley.glSDP ≤ 2 * maxAvgCycleDist S := by
  have := hS.nontrivial; exact (div_le_iff₀ (hS.cayley.glSDP_pos_of_isConnected hconn)).mpr
    (sparsestCut_le_two_mul_maxAvgCycleDist_mul_glSDP hS)

/-- Bounded-order integrality gap bound $\psi(G) / \mathrm{GL}(G) \le 2 \alpha(R)$. -/
theorem sparsestCut_div_glSDP_le_two_mul_avgCycleDist {S : Multiset Γ}
    (hS : IsValidCayleyMultiset S) (hconn : hS.cayley.IsConnected) {R : ℕ}
    (hR : ∀ s ∈ S, addOrderOf s ≤ R) :
    hS.cayley.sparsestCut / hS.cayley.glSDP ≤ 2 * avgCycleDist R := by
  have hrho : maxAvgCycleDist S ≤ avgCycleDist R := maxAvgCycleDist_le_of_forall_le
    (avgCycleDist_nonneg R) fun s hs ↦ avgCycleDist_monotone (hR s hs)
  exact (sparsestCut_div_glSDP_le_two_mul_maxAvgCycleDist hS hconn).trans (by linarith)

/-- Even-order specialization $\psi(G) / \mathrm{GL}(G) \le R / 2$. -/
theorem sparsestCut_div_glSDP_le_of_even_order {S : Multiset Γ}
    (hS : IsValidCayleyMultiset S) (hconn : hS.cayley.IsConnected) {R : ℕ}
    (hR : ∀ s ∈ S, addOrderOf s ≤ R) (heven : Even R) :
    hS.cayley.sparsestCut / hS.cayley.glSDP ≤ (R : ℝ) / 2 := by
  have h := sparsestCut_div_glSDP_le_two_mul_avgCycleDist hS hconn hR
  rw [avgCycleDist_of_even heven] at h; linarith

/-- Odd-order specialization $\psi(G) / \mathrm{GL}(G) \le (R^2 - 1) / (2 R)$. -/
theorem sparsestCut_div_glSDP_le_of_odd_order {S : Multiset Γ}
    (hS : IsValidCayleyMultiset S) (hconn : hS.cayley.IsConnected) {R : ℕ}
    (hR : ∀ s ∈ S, addOrderOf s ≤ R) (hodd : Odd R) :
    hS.cayley.sparsestCut / hS.cayley.glSDP ≤ ((R : ℝ) ^ 2 - 1) / (2 * (R : ℝ)) := by
  have h := sparsestCut_div_glSDP_le_two_mul_avgCycleDist hS hconn hR
  rw [avgCycleDist_of_odd hodd] at h
  linarith [show 2 * (((R : ℝ) ^ 2 - 1) / (4 * (R : ℝ))) = ((R : ℝ) ^ 2 - 1) / (2 * (R : ℝ))
    by ring]

end KernelRoundingAndGeneralBound

/-! ### 4. Explicit Kernel Algorithm, Prime-Exponent Vector Spaces, and Exact `avgCycleDist` -/

section ProductCharacters
variable {k : ℕ} {n : Fin k → ℕ} [∀ j, NeZero (n j)]

/-- Product character $\chi_a(x) = \prod_{j=1}^k \omega_{n_j}^{a_j x_j}$ on
`∀ j : Fin k, ZMod (n j)`. -/
noncomputable def prodAddChar (a : ∀ j : Fin k, ZMod (n j)) :
    AddChar (∀ j : Fin k, ZMod (n j)) ℂ where
  toFun x := ∏ j : Fin k, ZMod.stdAddChar (a j * x j)
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by
    simp_rw [Pi.add_apply, mul_add, AddChar.map_add_eq_mul, Finset.prod_mul_distrib]

/-- Pointwise evaluation of `prodAddChar`. -/
@[simp, grind =]
theorem prodAddChar_apply (a x : ∀ j : Fin k, ZMod (n j)) :
    prodAddChar a x = ∏ j : Fin k, ZMod.stdAddChar (a j * x j) := by rfl

/-- At `a = 0`, `prodAddChar 0` is the trivial character `1`. -/
@[simp, grind =]
theorem prodAddChar_zero : prodAddChar (0 : ∀ j : Fin k, ZMod (n j)) = 1 := by ext x; simp

/-- `prodAddChar` is injective: distinct coefficient tuples define distinct characters. -/
theorem prodAddChar_injective :
    Function.Injective (prodAddChar : (∀ j : Fin k, ZMod (n j)) → _) := by
  intro a b hab; ext j₀
  have hj := DFunLike.congr_fun hab (Pi.single j₀ 1)
  have heval : ∀ c : ∀ j : Fin k, ZMod (n j),
      prodAddChar c (Pi.single j₀ 1) = ZMod.stdAddChar (c j₀) := fun c ↦ by
    rw [prodAddChar_apply, Finset.prod_eq_single j₀]
    · simp
    · intro j _ hne; simp [Pi.single_eq_of_ne hne]
    · intro h; exact False.elim (h (Finset.mem_univ j₀))
  rw [heval, heval] at hj; exact ZMod.injective_stdAddChar hj

/-- `prodAddChar` is a bijection onto the complex character group. -/
theorem prodAddChar_bijective :
    Function.Bijective (prodAddChar : (∀ j : Fin k, ZMod (n j)) → _) :=
  (Fintype.bijective_iff_injective_and_card prodAddChar).mpr
    ⟨prodAddChar_injective, (card_addChar_eq _).symm⟩

/-- Canonical additive isomorphism `(∀ j : Fin k, ZMod (n j)) ≃+ AddChar (∀ j, ZMod (n j)) ℂ`. -/
noncomputable def prodAddCharEquiv :
    (∀ j : Fin k, ZMod (n j)) ≃+ AddChar (∀ j : Fin k, ZMod (n j)) ℂ :=
  AddEquiv.ofBijective (AddMonoidHom.mk' prodAddChar fun a b ↦ by
    ext x; change (∏ j : Fin k, ZMod.stdAddChar ((a j + b j) * x j)) =
      (∏ j : Fin k, ZMod.stdAddChar (a j * x j)) * ∏ j : Fin k, ZMod.stdAddChar (b j * x j)
    simp_rw [add_mul, AddChar.map_add_eq_mul, Finset.prod_mul_distrib]) prodAddChar_bijective

/-- Applying `prodAddCharEquiv` coincides with `prodAddChar`. -/
@[simp, grind =]
theorem prodAddCharEquiv_apply (a : ∀ j : Fin k, ZMod (n j)) :
    prodAddCharEquiv a = prodAddChar a := by rfl

/-- `prodAddChar a = 1` if and only if `a = 0`. -/
@[simp, grind =]
theorem prodAddChar_eq_one_iff {a : ∀ j : Fin k, ZMod (n j)} : prodAddChar a = 1 ↔ a = 0 := by
  rw [← prodAddChar_zero (n := n), prodAddChar_injective.eq_iff]

end ProductCharacters

section ExplicitKernelChar
variable {Γ : Type*} [AddCommGroup Γ] {k : ℕ} {n : Fin k → ℕ} [∀ j, NeZero (n j)]

/-- Complex additive character on `Γ` induced by `e : Γ ≃+ ∀ j : Fin k, ZMod (n j)` and `a`. -/
noncomputable def decompAddChar (e : Γ ≃+ ∀ j : Fin k, ZMod (n j))
    (a : ∀ j : Fin k, ZMod (n j)) : AddChar Γ ℂ where
  toFun x := prodAddChar a (e x)
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by rw [map_add, AddChar.map_add_eq_mul]

/-- Pointwise evaluation of `decompAddChar`. -/
@[simp, grind =]
theorem decompAddChar_apply (e : Γ ≃+ ∀ j : Fin k, ZMod (n j))
    (a : ∀ j : Fin k, ZMod (n j)) (x : Γ) : decompAddChar e a x = prodAddChar a (e x) := by rfl

/-- `decompAddChar e a = 1` if and only if `a = 0`. -/
@[simp, grind =]
theorem decompAddChar_eq_one_iff (e : Γ ≃+ ∀ j : Fin k, ZMod (n j))
    {a : ∀ j : Fin k, ZMod (n j)} : decompAddChar e a = 1 ↔ a = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; ext x; simp⟩
  rw [← prodAddChar_eq_one_iff (n := n)]
  ext y; obtain ⟨x, rfl⟩ := e.surjective y; exact DFunLike.congr_fun h x

/-- Every complex additive character on `Γ` arises as `decompAddChar e a` for some tuple `a`. -/
theorem decompAddChar_surjective (e : Γ ≃+ ∀ j : Fin k, ZMod (n j)) :
    Function.Surjective (decompAddChar e) := fun χ ↦ by
  let ψ : AddChar (∀ j : Fin k, ZMod (n j)) ℂ :=
    { toFun := fun y ↦ χ (e.symm y), map_zero_eq_one' := by simp,
      map_add_eq_mul' := fun x y ↦ by rw [map_add, χ.map_add_eq_mul] }
  refine ⟨prodAddCharEquiv.symm ψ, ?_⟩; ext x
  simp only [decompAddChar_apply, ← prodAddCharEquiv_apply, prodAddCharEquiv.apply_symm_apply]
  exact congrArg χ (e.symm_apply_apply x)

/-- Nonemptiness of nonzero frequency tuples when `Γ` admits a valid Cayley multiset. -/
theorem erase_zero_nonempty_of_valid (e : Γ ≃+ ∀ j : Fin k, ZMod (n j)) {S : Multiset Γ}
    (hS : IsValidCayleyMultiset S) :
    ((Finset.univ : Finset (∀ j : Fin k, ZMod (n j))).erase 0).Nonempty := by
  have := hS.nontrivial; obtain ⟨x, y, hxy⟩ := exists_pair_ne Γ
  by_cases hx0 : e x = 0
  · exact ⟨e y, Finset.mem_erase.mpr
      ⟨fun hy0 ↦ hxy (e.injective (hx0.trans hy0.symm)), Finset.mem_univ _⟩⟩
  · exact ⟨e x, Finset.mem_erase.mpr ⟨hx0, Finset.mem_univ _⟩⟩

/-- Coordinate list of a tuple `v : ∀ j : Fin k, ZMod (n j)`. -/
@[expose] def tupleToNatList (v : ∀ j : Fin k, ZMod (n j)) : List ℕ :=
  List.ofFn fun j ↦ (v j).val

omit [∀ j, NeZero (n j)] in
@[simp, grind =]
theorem length_tupleToNatList (v : ∀ j : Fin k, ZMod (n j)) : (tupleToNatList v).length = k := by
  simp [tupleToNatList]

omit [∀ j, NeZero (n j)] in
@[grind =]
theorem getD_tupleToNatList (v : ∀ j : Fin k, ZMod (n j)) (j : ℕ) (hj : j < k) :
    (tupleToNatList v).getD j 0 = (v ⟨j, hj⟩).val := by simp [tupleToNatList, hj]

/-- Reconstruct a tuple in `∀ j : Fin k, ZMod (n j)` from a coordinate list. -/
@[expose] def natListToTuple (n : Fin k → ℕ) (l : List ℕ) : ∀ j : Fin k, ZMod (n j) :=
  fun j ↦ (l.getD j.1 0 : ZMod (n j))

@[simp, grind =]
theorem natListToTuple_tupleToNatList (v : ∀ j : Fin k, ZMod (n j)) :
    natListToTuple n (tupleToNatList v) = v := by ext j; simp [natListToTuple, tupleToNatList]

omit [∀ j, NeZero (n j)] in
theorem tupleToNatList_natListToTuple (l : List ℕ) (hlen : l.length = k)
    (hlt : ∀ j : Fin k, l.getD j.1 0 < n j) :
    tupleToNatList (natListToTuple n l) = l := by
  apply List.ext_getElem
  · simp [tupleToNatList, hlen]
  · intro i hi1 hi2
    simp only [tupleToNatList, List.getElem_ofFn, natListToTuple]
    have hik : i < k := by simpa [hlen] using hi2
    have hval : ((l.getD i 0 : ZMod (n ⟨i, hik⟩)).val) = l.getD i 0 := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hlt ⟨i, hik⟩)]
    rw [hval]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2]

/-- Exact characterization `prodAddChar a x = 1 ↔ prodCharEqOneBool N (List.ofFn n) ... = true`. -/
theorem prodAddChar_eq_one_iff_prodCharEqOneBool (a x : ∀ j : Fin k, ZMod (n j)) :
    prodAddChar a x = 1 ↔
      prodCharEqOneBool (List.ofFn n).prod (List.ofFn n)
        (tupleToNatList a) (tupleToNatList x) = true := by
  have hN_eq : (List.ofFn n).prod = ∏ j : Fin k, n j := List.prod_ofFn
  have hN_pos : 0 < ∏ j : Fin k, n j :=
    Finset.prod_pos fun j _ ↦ Nat.pos_of_ne_zero (NeZero.ne (n j))
  have hdot : prodCharDot (List.ofFn n).prod (List.ofFn n)
      (tupleToNatList a) (tupleToNatList x) =
      ∑ j : Fin k, (a j).val * (x j).val * ((∏ i, n i) / n j) := by
    rw [prodCharDot_def, List.length_ofFn, Finset.sum_range, hN_eq]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [tupleToNatList]
  have hexp : prodAddChar a x = Complex.exp (2 * Real.pi * Complex.I *
      ((∑ j : Fin k, (a j).val * (x j).val * ((∏ i, n i) / n j) : ℕ) : ℂ) /
      ((∏ i, n i : ℕ) : ℂ)) := by
    rw [prodAddChar_apply]
    have hterm : ∀ j : Fin k, ZMod.stdAddChar (a j * x j) =
        Complex.exp (2 * Real.pi * Complex.I *
          (((a j).val * (x j).val * ((∏ i, n i) / n j) : ℕ) : ℂ) /
          ((∏ i, n i : ℕ) : ℂ)) := fun j ↦ by
      have hcast : (a j * x j : ZMod (n j)) = (((a j).val * (x j).val : ℤ) : ZMod (n j)) := by
        push_cast; simp
      rw [hcast, ZMod.stdAddChar_coe]
      have hmul_div : (n j : ℂ) * (((∏ i, n i) / n j : ℕ) : ℂ) = ((∏ i, n i : ℕ) : ℂ) := by
        exact_mod_cast Nat.mul_div_cancel' (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))
      have hnj_ne : (n j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (n j))
      have hN_ne : ((∏ i, n i : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
      congr 1; rw [div_eq_div_iff hnj_ne (by simpa using hN_ne)]; push_cast at hmul_div ⊢
      rw [← hmul_div]; ring
    simp_rw [hterm, ← Complex.exp_sum, ← Finset.sum_div, ← Finset.mul_sum]
    congr 2; push_cast; rfl
  rw [prodCharEqOneBool_def, hdot, hN_eq, decide_eq_true_eq, hexp, Complex.exp_eq_one_iff]
  set M := ∑ j : Fin k, (a j).val * (x j).val * ((∏ i, n i) / n j)
  set N := ∏ i : Fin k, n i
  constructor
  · rintro ⟨m, hm⟩
    have hm' : ((M : ℂ) / (N : ℂ)) = (m : ℂ) := by
      apply mul_left_cancel₀ (by simp [Real.pi_ne_zero, Complex.I_ne_zero] :
        (2 : ℂ) * Real.pi * Complex.I ≠ 0)
      calc (2 : ℂ) * Real.pi * Complex.I * ((M : ℂ) / (N : ℂ))
            = (2 : ℂ) * Real.pi * Complex.I * (M : ℂ) / (N : ℂ) := by ring
        _ = (2 : ℂ) * Real.pi * Complex.I * (m : ℂ) := by rw [hm]; ring
    have hMN : (M : ℝ) = (m : ℝ) * (N : ℝ) :=
      (div_eq_iff (Nat.cast_ne_zero.mpr hN_pos.ne')).mp
        (by simpa using congrArg Complex.re hm')
    have hm_nonneg : (0 : ℤ) ≤ m := by
      by_contra hlt; have : (M : ℝ) < 0 := hMN ▸ mul_neg_of_neg_of_pos
        (Int.cast_lt_zero.mpr (lt_of_not_ge hlt)) (Nat.cast_pos.mpr hN_pos)
      linarith [Nat.cast_nonneg (α := ℝ) M]
    lift m to ℕ using hm_nonneg
    exact Nat.mod_eq_zero_of_dvd ⟨m, by rw [show M = m * N by exact_mod_cast hMN, mul_comm]⟩
  · intro hmod
    obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero hmod
    refine ⟨(m : ℤ), ?_⟩
    have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
    have hMN : (M : ℂ) = (N : ℂ) * (m : ℂ) := by exact_mod_cast hm
    calc (2 : ℂ) * Real.pi * Complex.I * (M : ℂ) / (N : ℂ)
        = (2 * Real.pi * Complex.I) * ((M : ℂ) / (N : ℂ)) := by ring
      _ = ((m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        rw [hMN, mul_div_cancel_left₀ _ hN_ne]; push_cast; ring

/-- Computable count of generators `s ∈ S` with `prodAddChar a s ≠ 1`. -/
@[expose] def prodCharMoveCount (n : Fin k → ℕ) (S : Multiset (∀ j : Fin k, ZMod (n j)))
    (a : ∀ j : Fin k, ZMod (n j)) : ℕ :=
  let moduli := List.ofFn n; let N := moduli.prod; let aL := tupleToNatList a
  S.countP fun x ↦ !(prodCharEqOneBool N moduli aL (tupleToNatList x))

theorem prodCharMoveCount_def (n : Fin k → ℕ) (S : Multiset (∀ j : Fin k, ZMod (n j)))
    (a : ∀ j : Fin k, ZMod (n j)) :
    prodCharMoveCount n S a =
      S.countP fun x ↦ !(prodCharEqOneBool (List.ofFn n).prod (List.ofFn n)
        (tupleToNatList a) (tupleToNatList x)) := by rfl

theorem prodCharMoveCount_eq (e : Γ ≃+ ∀ j : Fin k, ZMod (n j)) (S : Multiset Γ)
    (a : ∀ j : Fin k, ZMod (n j)) :
    (prodCharMoveCount n (S.map e) a : ℝ) / (S.card : ℝ) =
      charMoveProb S (decompAddChar e a) := by
  classical
  rw [charMoveProb_def, prodCharMoveCount]
  have hsum : (S.map fun s ↦ if decompAddChar e a s ≠ 1 then (1 : ℝ) else 0).sum =
      (((S.map e).countP fun x ↦
        !(prodCharEqOneBool (List.ofFn n).prod (List.ofFn n)
          (tupleToNatList a) (tupleToNatList x))) : ℝ) := by
    induction S using Multiset.induction_on with
    | empty => simp
    | cons s S ih =>
      have heq : decompAddChar e a s = 1 ↔
          prodCharEqOneBool (List.ofFn n).prod (List.ofFn n)
            (tupleToNatList a) (tupleToNatList (e s)) = true :=
        decompAddChar_apply e a s ▸ prodAddChar_eq_one_iff_prodCharEqOneBool a (e s)
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.countP_cons]
      by_cases h1 : decompAddChar e a s = 1
      · simp only [ne_eq, h1, not_true_eq_false, ↓reduceIte, heq.mp h1, Bool.not_true,
          Bool.false_eq_true, ih, zero_add, add_zero]
      · have hb : prodCharEqOneBool (List.ofFn n).prod (List.ofFn n)
            (tupleToNatList a) (tupleToNatList (e s)) = false :=
          Bool.eq_false_iff.mpr (mt heq.mpr h1)
        simp only [ne_eq, h1, not_false_eq_true, ↓reduceIte, hb, Bool.not_false, ih,
          Nat.cast_add, Nat.cast_one]; ring
  rw [← hsum, one_div, inv_mul_eq_div]
  exact congrArg (· / (S.card : ℝ))
    (congrArg Multiset.sum (Multiset.map_congr rfl fun _ _ ↦ by split_ifs <;> rfl))

/-- Two ≤ `(List.ofFn n).prod` whenever `Γ` admits a valid Cayley multiset. -/
theorem two_le_prod_ofFn_of_valid (e : Γ ≃+ ∀ j : Fin k, ZMod (n j)) {S : Multiset Γ}
    (hS : IsValidCayleyMultiset S) : 2 ≤ (List.ofFn n).prod := by
  have hnt : Nontrivial (∀ j : Fin k, ZMod (n j)) :=
    @Function.Injective.nontrivial _ _ hS.nontrivial _ e.injective
  have hcard : 2 ≤ Fintype.card (∀ j : Fin k, ZMod (n j)) := @Fintype.one_lt_card _ _ hnt
  rwa [Fintype.card_pi, Finset.prod_congr rfl fun j _ ↦ ZMod.card (n j),
    ← List.prod_ofFn] at hcard

/-- Computable minimizing nontrivial frequency tuple on `∀ j : Fin k, ZMod (n j)`. -/
@[expose] def explicitMinTuple (n : Fin k → ℕ) (S : Multiset (∀ j : Fin k, ZMod (n j))) :
    ∀ j : Fin k, ZMod (n j) :=
  let moduli := List.ofFn n
  let idx := argminRange
    (fun i ↦ prodCharMoveCount n S (natListToTuple n (mixedRadixDecode moduli i)))
    1 (moduli.prod - 1)
  natListToTuple n (mixedRadixDecode moduli idx)

theorem explicitMinTuple_def (n : Fin k → ℕ) (S : Multiset (∀ j : Fin k, ZMod (n j))) :
    explicitMinTuple n S = natListToTuple n (mixedRadixDecode (List.ofFn n)
      (argminRange (fun i ↦ prodCharMoveCount n S
        (natListToTuple n (mixedRadixDecode (List.ofFn n) i))) 1 ((List.ofFn n).prod - 1))) := by
  rfl

/-- Minimizing nontrivial character `χ_star` selected computably from `e` via `explicitMinTuple`. -/
noncomputable def explicitMinChar (e : Γ ≃+ ∀ j : Fin k, ZMod (n j)) (S : Multiset Γ)
    (_hS : IsValidCayleyMultiset S) : AddChar Γ ℂ :=
  decompAddChar e (explicitMinTuple n (S.map e))

theorem explicitMinChar_def (e : Γ ≃+ ∀ j : Fin k, ZMod (n j)) (S : Multiset Γ)
    (hS : IsValidCayleyMultiset S) :
    explicitMinChar e S hS = decompAddChar e (explicitMinTuple n (S.map e)) := by rfl

/-- Explicit kernel cut `charKer (explicitMinChar e S hS)` from enumerating product characters. -/
noncomputable def explicitKernelCut (e : Γ ≃+ ∀ j : Fin k, ZMod (n j)) (S : Multiset Γ)
    (hS : IsValidCayleyMultiset S) : Set Γ :=
  (charKer (explicitMinChar e S hS) : Set Γ)

theorem mem_explicitKernelCut_iff (e : Γ ≃+ ∀ j : Fin k, ZMod (n j)) (S : Multiset Γ)
    (hS : IsValidCayleyMultiset S) (x : Γ) :
    x ∈ explicitKernelCut e S hS ↔ explicitMinChar e S hS x = 1 := by exact mem_charKer_iff

/-- `explicitMinChar e S hS` is nontrivial (`≠ 1`). -/
theorem explicitMinChar_ne_one (e : Γ ≃+ ∀ j : Fin k, ZMod (n j)) {S : Multiset Γ}
    (hS : IsValidCayleyMultiset S) : explicitMinChar e S hS ≠ 1 := by
  have h2 := two_le_prod_ofFn_of_valid e hS
  have hpos : ∀ m ∈ List.ofFn n, 0 < m := fun m hm ↦ by
    obtain ⟨j, _, rfl⟩ := List.mem_ofFn.mp hm; exact Nat.pos_of_ne_zero (NeZero.ne (n j))
  set moduli := List.ofFn n
  set idx := argminRange
    (fun i ↦ prodCharMoveCount n (S.map e) (natListToTuple n (mixedRadixDecode moduli i)))
    1 (moduli.prod - 1)
  obtain ⟨h1, hlt, _⟩ := argminRange_spec
    (fun i ↦ prodCharMoveCount n (S.map e) (natListToTuple n (mixedRadixDecode moduli i)))
    1 (moduli.prod - 1)
  have hlt' : idx < moduli.prod := by have := hlt (by omega); omega
  rw [explicitMinChar, ne_eq, decompAddChar_eq_one_iff, explicitMinTuple]
  intro hzero
  have hlist : tupleToNatList (natListToTuple n (mixedRadixDecode moduli idx)) =
      tupleToNatList (0 : ∀ j : Fin k, ZMod (n j)) := congrArg tupleToNatList hzero
  rw [tupleToNatList_natListToTuple _ (by simp [moduli]) fun j ↦ by
      simpa [moduli] using getD_mixedRadixDecode_lt moduli idx j.1 hpos (by simp [moduli])] at hlist
  have hzero_list : tupleToNatList (0 : ∀ j : Fin k, ZMod (n j)) =
      List.replicate moduli.length 0 :=
    List.ext_getElem (by simp [tupleToNatList, moduli]) fun i _ _ ↦ by simp [tupleToNatList]
  rw [hzero_list] at hlist
  have henc := congrArg (mixedRadixEncode moduli) hlist
  rw [mixedRadixEncode_mixedRadixDecode moduli idx hpos hlt', ← mixedRadixDecode_zero moduli,
    mixedRadixEncode_mixedRadixDecode moduli 0 hpos (by omega)] at henc
  omega

/-- `explicitMinChar e S hS` minimizes `charMoveProb S` over all nontrivial characters on `Γ`. -/
theorem explicitMinChar_min (e : Γ ≃+ ∀ j : Fin k, ZMod (n j)) {S : Multiset Γ}
    (hS : IsValidCayleyMultiset S) {χ : AddChar Γ ℂ} (hχ : χ ≠ 1) :
    charMoveProb S (explicitMinChar e S hS) ≤ charMoveProb S χ := by
  obtain ⟨a, rfl⟩ := decompAddChar_surjective e χ
  have ha0 : a ≠ 0 := fun h0 ↦ hχ ((decompAddChar_eq_one_iff e).mpr h0)
  have h2 := two_le_prod_ofFn_of_valid e hS
  have hpos : ∀ m ∈ List.ofFn n, 0 < m := fun m hm ↦ by
    obtain ⟨j, _, rfl⟩ := List.mem_ofFn.mp hm; exact Nat.pos_of_ne_zero (NeZero.ne (n j))
  set moduli := List.ofFn n
  set aL := tupleToNatList a
  have haL_len : aL.length = moduli.length := by simp [aL, tupleToNatList, moduli]
  have haL_lt : ∀ j < moduli.length, aL.getD j 0 < moduli.getD j 0 := by
    intro j hj
    have hjk : j < k := by simpa [moduli] using hj
    simp only [aL, tupleToNatList, moduli, List.getD_eq_getElem?_getD,
      List.getElem?_ofFn, hjk, ↓reduceDIte, Option.getD_some]
    exact ZMod.val_lt (a ⟨j, hjk⟩)
  set ja := mixedRadixEncode moduli aL
  have hja_lt : ja < moduli.prod := mixedRadixEncode_lt_prod moduli aL hpos haL_len haL_lt
  have hja_ne0 : ja ≠ 0 := by
    intro h0
    have hdec := congrArg (mixedRadixDecode moduli) h0
    rw [mixedRadixDecode_mixedRadixEncode moduli aL haL_len haL_lt,
      mixedRadixDecode_zero] at hdec
    apply ha0; ext j
    have hj := congrArg (fun l : List ℕ ↦ l.getD j.1 0) hdec
    simp only [aL, tupleToNatList, moduli, List.length_ofFn, List.getD_eq_getElem?_getD,
      List.getElem?_ofFn, j.isLt, ↓reduceDIte, List.getElem?_replicate, Option.getD_some] at hj
    exact ZMod.val_injective (n j) (by simpa using hj)
  have hja_ge1 : 1 ≤ ja := Nat.one_le_iff_ne_zero.mpr hja_ne0
  have hja_lt' : ja < 1 + (moduli.prod - 1) := by omega
  obtain ⟨_, _, hmin⟩ := argminRange_spec
    (fun i ↦ prodCharMoveCount n (S.map e) (natListToTuple n (mixedRadixDecode moduli i)))
    1 (moduli.prod - 1)
  have hcnt := hmin ja hja_ge1 hja_lt'
  have hdec_a : natListToTuple n (mixedRadixDecode moduli ja) = a := by
    rw [mixedRadixDecode_mixedRadixEncode moduli aL haL_len haL_lt]
    exact natListToTuple_tupleToNatList a
  rw [hdec_a] at hcnt
  rw [explicitMinChar, ← prodCharMoveCount_eq e S, ← prodCharMoveCount_eq e S a]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hcnt) (Nat.cast_nonneg _)

/-- `explicitKernelCut e S hS` is a nontrivial cut in `Γ`. -/
theorem isNontrivialCut_explicitKernelCut (e : Γ ≃+ ∀ j : Fin k, ZMod (n j)) {S : Multiset Γ}
    (hS : IsValidCayleyMultiset S) : IsNontrivialCut (explicitKernelCut e S hS) :=
  isNontrivialCut_charKer (explicitMinChar_ne_one e hS)

end ExplicitKernelChar

section ExplicitKernelBounds
variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] {k : ℕ} {n : Fin k → ℕ} [∀ j, NeZero (n j)]

/-- Goemans–Linial SDP guarantee $\psi_G(K) \le \frac{q^*}{q^* - 1} \rho(S) \mathrm{GL}(G)$ for
`explicitKernelCut`. -/
theorem cutSparsity_explicitKernelCut_le_glSDP (e : Γ ≃+ ∀ j : Fin k, ZMod (n j))
    {S : Multiset Γ} (hS : IsValidCayleyMultiset S) :
    hS.cayley.cutSparsity (explicitKernelCut e S hS) ≤
      ((charImageCard (explicitMinChar e S hS) : ℝ) /
          ((charImageCard (explicitMinChar e S hS) : ℝ) - 1)) *
        maxAvgCycleDist S * hS.cayley.glSDP :=
  (hS.general_cyclic_averaging_chain (explicitMinChar_ne_one e hS)
    (fun _ hχ ↦ explicitMinChar_min e hS hχ)).2.2.1

/-- Sparsest-cut `2 ρ(S)`-approximation guarantee $\psi_G(K) \le 2 \rho(S) \psi(G)$ for
`explicitKernelCut`. -/
theorem cutSparsity_explicitKernelCut_le_sparsestCut (e : Γ ≃+ ∀ j : Fin k, ZMod (n j))
    {S : Multiset Γ} (hS : IsValidCayleyMultiset S) :
    hS.cayley.cutSparsity (explicitKernelCut e S hS) ≤
      2 * maxAvgCycleDist S * hS.cayley.sparsestCut := by
  have := hS.nontrivial; obtain ⟨_, _, h3, h4⟩ := hS.general_cyclic_averaging_chain
    (explicitMinChar_ne_one e hS) (fun _ hχ ↦ explicitMinChar_min e hS hχ)
  exact (h3.trans h4).trans (mul_le_mul_of_nonneg_left hS.cayley.glSDP_le_sparsestCut
    (mul_nonneg (by norm_num) (maxAvgCycleDist_nonneg S)))

end ExplicitKernelBounds

section PrimeExponentVectorSpaces

/-- Every nonzero vector in `Fin k → ZMod p` (`p` prime) has additive order `p`. -/
theorem addOrderOf_prime_vec_of_ne_zero {p k : ℕ} [Fact p.Prime] {s : Fin k → ZMod p}
    (hs : s ≠ 0) : addOrderOf s = p := by
  have hp_smul : p • s = 0 := by ext j; simp [Pi.smul_apply, nsmul_eq_mul]
  rcases (Fact.out : p.Prime).eq_one_or_self_of_dvd _ (addOrderOf_dvd_of_nsmul_eq_zero hp_smul)
    with h1 | hp
  · exact False.elim (hs (AddMonoid.addOrderOf_eq_one_iff.mp h1))
  · exact hp

/-- For any valid Cayley multiset `S` on `Fin k → ZMod p`, `maxAvgCycleDist S = avgCycleDist p`. -/
theorem maxAvgCycleDist_prime_vec {p k : ℕ} [Fact p.Prime] {S : Multiset (Fin k → ZMod p)}
    (hS : IsValidCayleyMultiset S) : maxAvgCycleDist S = avgCycleDist p := by
  obtain ⟨s, hs, hseq⟩ := exists_mem_avgCycleDist_eq_maxAvgCycleDist hS.ne_zero
  rw [← hseq, addOrderOf_prime_vec_of_ne_zero (hS.ne_zero_of_mem hs)]

/-- Every nontrivial character on `Fin k → ZMod p` (`p` prime) has image cardinality `p`. -/
theorem charImageCard_prime_vec_of_ne_one {p k : ℕ} [Fact p.Prime]
    {χ : AddChar (Fin k → ZMod p) ℂ} (hχ : χ ≠ 1) : charImageCard χ = p := by
  have hp_smul : p • χ = 0 := by
    ext x; have hx : p • x = 0 := by ext j; simp [Pi.smul_apply, nsmul_eq_mul]
    rw [AddChar.nsmul_apply, AddChar.zero_apply, ← χ.map_nsmul_eq_pow, hx, χ.map_zero_eq_one]
  rcases (Fact.out : p.Prime).eq_one_or_self_of_dvd _
    (charImageCard_eq_addOrderOf χ ▸ addOrderOf_dvd_of_nsmul_eq_zero hp_smul) with h1 | hp
  · exact False.elim (hχ ((charImageCard_eq_one_iff χ).mp h1))
  · exact hp

/-- General prime-exponent integrality gap bound (valid for all primes `p`, including `p = 2`):
$\psi(G) / \mathrm{GL}(G) \le \frac{p}{p - 1} \alpha(p)$. -/
theorem prime_vec_sparsestCut_div_glSDP_le_avgCycleDist {p k : ℕ} [Fact p.Prime]
    {S : Multiset (Fin k → ZMod p)} (hS : IsValidCayleyMultiset S)
    (hconn : hS.cayley.IsConnected) :
    hS.cayley.sparsestCut / hS.cayley.glSDP ≤ ((p : ℝ) / ((p : ℝ) - 1)) * avgCycleDist p := by
  have := hS.nontrivial; obtain ⟨χ_star, hχ_star, hmin⟩ := exists_ne_one_min_charMoveProb S
  obtain ⟨h1, h2, h3, _⟩ := hS.general_cyclic_averaging_chain hχ_star hmin
  have hle := h1.trans (h2.trans h3)
  rw [charImageCard_prime_vec_of_ne_one hχ_star, maxAvgCycleDist_prime_vec hS] at hle
  exact (div_le_iff₀ (hS.cayley.glSDP_pos_of_isConnected hconn)).mpr hle

/-- Identity $\frac{p}{p - 1} \alpha(p) = \frac{p + 1}{4}$ for every odd integer `p ≥ 3`. -/
theorem prime_imageFactor_mul_avgCycleDist_of_odd {p : ℕ} (hp3 : 3 ≤ p) (hodd : Odd p) :
    ((p : ℝ) / ((p : ℝ) - 1)) * avgCycleDist p = ((p : ℝ) + 1) / 4 := by
  have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
  rw [avgCycleDist_of_odd hodd]
  field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]; ring

/-- Odd-prime integrality gap bound $\psi(G) / \mathrm{GL}(G) \le (p + 1) / 4$ for `p ≥ 3`. -/
theorem prime_vec_sparsestCut_div_glSDP_le_add_one_div_four {p k : ℕ} [Fact p.Prime]
    (hp3 : 3 ≤ p) {S : Multiset (Fin k → ZMod p)} (hS : IsValidCayleyMultiset S)
    (hconn : hS.cayley.IsConnected) :
    hS.cayley.sparsestCut / hS.cayley.glSDP ≤ ((p : ℝ) + 1) / 4 := by
  rw [← prime_imageFactor_mul_avgCycleDist_of_odd hp3 ((Fact.out : p.Prime).odd_of_ne_two
    (by omega))]; exact prime_vec_sparsestCut_div_glSDP_le_avgCycleDist hS hconn

/-- Prime-exponent integrality gap bound for `p ≥ 5` over `Fin k → ZMod p`. -/
theorem prime_vec_sparsestCut_div_glSDP_le_of_five_le {p k : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {S : Multiset (Fin k → ZMod p)} (hS : IsValidCayleyMultiset S)
    (hconn : hS.cayley.IsConnected) :
    ((p : ℝ) / ((p : ℝ) - 1)) * avgCycleDist p = ((p : ℝ) + 1) / 4 ∧
      hS.cayley.sparsestCut / hS.cayley.glSDP ≤ ((p : ℝ) + 1) / 4 :=
  ⟨prime_imageFactor_mul_avgCycleDist_of_odd (by omega)
      ((Fact.out : p.Prime).odd_of_ne_two (by omega)),
    prime_vec_sparsestCut_div_glSDP_le_add_one_div_four (by omega) hS hconn⟩

/-- Standard two-generator multiset `{e₀, e₁}` on `Fin 2 → ZMod 2` ($p = 2$). -/
@[expose] def f2SqCycleMultiset : Multiset (Fin 2 → ZMod 2) :=
  Pi.single (0 : Fin 2) (1 : ZMod 2) ::ₘ Pi.single (1 : Fin 2) (1 : ZMod 2) ::ₘ 0

/-- `f2SqCycleMultiset` is a valid loopless symmetric Cayley generator multiset. -/
theorem isValidCayleyMultiset_f2SqCycleMultiset : IsValidCayleyMultiset f2SqCycleMultiset := by
  refine ⟨by simp [f2SqCycleMultiset], ?_, ?_⟩
  · rw [isSymmMultiset_def, show (Neg.neg : (Fin 2 → ZMod 2) → (Fin 2 → ZMod 2)) = id by
      ext x i; exact (by decide : ∀ a : ZMod 2, -a = a) (x i), Multiset.map_id]
  · simp only [f2SqCycleMultiset, Multiset.mem_cons, Multiset.notMem_zero, or_false, not_or]
    exact ⟨fun h0 ↦ by have := congr_fun h0 0; simp at this,
      fun h1 ↦ by have := congr_fun h1 1; simp at this⟩

/-- The Cayley multigraph of `f2SqCycleMultiset` on `Fin 2 → ZMod 2` is connected. -/
theorem isConnected_f2SqCycle : isValidCayleyMultiset_f2SqCycleMultiset.cayley.IsConnected := by
  rw [IsValidCayleyMultiset.cayley_def, isConnected_cayleyMultigraph_iff, AddSubgroup.eq_top_iff']
  intro x; let H := AddSubgroup.closure {s : Fin 2 → ZMod 2 | s ∈ f2SqCycleMultiset}
  have he0 : Pi.single (0 : Fin 2) (1 : ZMod 2) ∈ H :=
    AddSubgroup.subset_closure (by simp [f2SqCycleMultiset])
  have he1 : Pi.single (1 : Fin 2) (1 : ZMod 2) ∈ H :=
    AddSubgroup.subset_closure (by simp [f2SqCycleMultiset])
  have hx : x = (if x 0 = 0 then 0 else Pi.single (0 : Fin 2) (1 : ZMod 2)) +
      (if x 1 = 0 then 0 else Pi.single (1 : Fin 2) (1 : ZMod 2)) := by revert x; decide
  rw [hx]; refine H.add_mem ?_ ?_ <;> split_ifs <;>
    [exact H.zero_mem; exact he0; exact H.zero_mem; exact he1]

/-- Witness at $p = 2$ on `Fin 2 → ZMod 2`: $\frac{2}{2 - 1} \alpha(2) = 1$,
$\frac{2 + 1}{4} = 3 / 4$, and $\psi(G) / \mathrm{GL}(G) = 1 > (2 + 1) / 4$. -/
theorem f2SqCycle_sparsestCut_div_glSDP_gt :
    ((2 : ℝ) / ((2 : ℝ) - 1)) * avgCycleDist 2 = 1 ∧ ((2 : ℝ) + 1) / 4 = 3 / 4 ∧
      isValidCayleyMultiset_f2SqCycleMultiset.cayley.sparsestCut /
          isValidCayleyMultiset_f2SqCycleMultiset.cayley.glSDP = 1 ∧
      ((2 : ℝ) + 1) / 4 < isValidCayleyMultiset_f2SqCycleMultiset.cayley.sparsestCut /
          isValidCayleyMultiset_f2SqCycleMultiset.cayley.glSDP := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let G := isValidCayleyMultiset_f2SqCycleMultiset.cayley
  have := isValidCayleyMultiset_f2SqCycleMultiset.nontrivial
  have hge1 : 1 ≤ G.sparsestCut / G.glSDP :=
    (one_le_div (G.glSDP_pos_of_isConnected isConnected_f2SqCycle)).mpr G.glSDP_le_sparsestCut
  have hle1 : G.sparsestCut / G.glSDP ≤ 1 := by
    linarith [prime_vec_sparsestCut_div_glSDP_le_avgCycleDist
      isValidCayleyMultiset_f2SqCycleMultiset isConnected_f2SqCycle,
      show ((2 : ℝ) / ((2 : ℝ) - 1)) * avgCycleDist 2 = 1 by
        rw [avgCycleDist_of_even ⟨1, rfl⟩]; norm_num]
  exact ⟨by rw [avgCycleDist_of_even ⟨1, rfl⟩]; norm_num, by norm_num, le_antisymm hle1 hge1,
    by linarith [le_antisymm hle1 hge1]⟩

end PrimeExponentVectorSpaces

section AlphaOptimal

/-- The element `1 : ZMod r` has additive order `r` for every `r : ℕ`. -/
theorem addOrderOf_one_zmod (r : ℕ) : addOrderOf (1 : ZMod r) = r := by
  refine Nat.dvd_antisymm (addOrderOf_dvd_of_nsmul_eq_zero ?_) ?_
  · rw [nsmul_one, ZMod.natCast_self]
  · rw [← ZMod.natCast_eq_zero_iff, ← nsmul_one]
    exact addOrderOf_nsmul_eq_zero (x := (1 : ZMod r))

/-- Vertex-sum of `cutMetric (halfCircleZMod r) x (x + l)` equals `2 * cycleDist r l`. -/
theorem sum_cutMetric_halfCircleZMod {r : ℕ} [NeZero r] (hr : 2 ≤ r) {l : ℕ} (hl : l < r) :
    (∑ x : ZMod r, cutMetric (halfCircleZMod r) x (x + (l : ZMod r))) =
      2 * (cycleDist r l : ℝ) := by
  simp_rw [show ∀ x : ZMod r, cutMetric (halfCircleZMod r) x (x + (l : ZMod r)) =
      if (x ∈ halfCircleZMod r) ≠ (x + (l : ZMod r) ∈ halfCircleZMod r) then 1 else 0
      from fun x ↦ by
    by_cases hx : x ∈ halfCircleZMod r <;>
      by_cases hxl : x + (l : ZMod r) ∈ halfCircleZMod r <;>
        simp [cutMetric_apply, hx, hxl],
    Finset.sum_boole]
  exact_mod_cast card_crossing_halfCircleZMod_mem hr hl

/-- Uniform shift expectation `𝔼 x, d_A(x, x + l) = 2 * cycleDist r l / r` on
`halfCircleZMod r`. -/
theorem expect_cutMetric_halfCircleZMod {r : ℕ} [NeZero r] (hr : 2 ≤ r) {l : ℕ} (hl : l < r) :
    (𝔼 x : ZMod r, cutMetric (halfCircleZMod r) x (x + (l : ZMod r))) =
      (2 * (cycleDist r l : ℝ)) / (r : ℝ) := by
  rw [real_expect_eq_sum, ZMod.card, sum_cutMetric_halfCircleZMod hr hl]; ring

/-- Unit-step expectation `𝔼 x, d_A(x, x + 1) = 2 / r > 0` for `halfCircleZMod r` (`2 ≤ r`). -/
theorem expect_cutMetric_halfCircleZMod_one {r : ℕ} [NeZero r] (hr : 2 ≤ r) :
    (𝔼 x : ZMod r, cutMetric (halfCircleZMod r) x (x + 1)) = 2 / (r : ℝ) ∧
      0 < 𝔼 x : ZMod r, cutMetric (halfCircleZMod r) x (x + 1) := by
  have heq : (𝔼 x : ZMod r, cutMetric (halfCircleZMod r) x (x + 1)) = 2 / (r : ℝ) := by
    rw [show (1 : ZMod r) = ((1 : ℕ) : ZMod r) from Nat.cast_one.symm,
      expect_cutMetric_halfCircleZMod hr (by omega : 1 < r),
      show cycleDist r 1 = 1 by rw [cycleDist_def]; omega]; ring
  exact ⟨heq, heq ▸ div_pos (by norm_num) (by exact_mod_cast (by omega : 0 < r))⟩

/-- Upper bound `≤ avgCycleDist r` for the cyclic-to-unit ratio of any semimetric on `ZMod r`. -/
theorem semimetric_cyclicAvg_ratio_le {r : ℕ} [NeZero r] {d : ZMod r → ZMod r → ℝ}
    (hd : IsSemimetric d) (hden : 0 < 𝔼 x : ZMod r, d x (x + 1)) :
    ((1 / (r : ℝ)) * ∑ l ∈ Finset.range r, 𝔼 x : ZMod r, d x (x + (l : ZMod r))) /
        (𝔼 x : ZMod r, d x (x + 1)) ≤ avgCycleDist r := by
  have havg := avg_expect_semimetric_nsmul_le hd (1 : ZMod r)
  rw [addOrderOf_one_zmod r] at havg; simp_rw [nsmul_one] at havg; exact (div_le_iff₀ hden).mpr havg

/-- Exact attainment of `avgCycleDist r` by `cutMetric (halfCircleZMod r)` on `ZMod r` (`2 ≤ r`). -/
theorem cutMetric_halfCircleZMod_cyclicAvg_ratio {r : ℕ} [NeZero r] (hr : 2 ≤ r) :
    ((1 / (r : ℝ)) * ∑ l ∈ Finset.range r,
        𝔼 x : ZMod r, cutMetric (halfCircleZMod r) x (x + (l : ZMod r))) /
      (𝔼 x : ZMod r, cutMetric (halfCircleZMod r) x (x + 1)) = avgCycleDist r := by
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
  have hsum : (∑ l ∈ Finset.range r,
      𝔼 x : ZMod r, cutMetric (halfCircleZMod r) x (x + (l : ZMod r))) =
      (2 / (r : ℝ)) * ∑ l ∈ Finset.range r, (cycleDist r l : ℝ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [expect_cutMetric_halfCircleZMod hr (Finset.mem_range.mp hl)]; ring
  rw [hsum, (expect_cutMetric_halfCircleZMod_one hr).1, avgCycleDist_def]; field_simp [hr_ne]

/-- Exact supremum of the cyclic averaging ratio over semimetrics on `ZMod r` (`2 ≤ r`). -/
theorem sSup_semimetric_cyclicAvg_ratio {r : ℕ} [NeZero r] (hr : 2 ≤ r) :
    sSup {q : ℝ | ∃ d : ZMod r → ZMod r → ℝ, IsSemimetric d ∧ (0 < 𝔼 x : ZMod r, d x (x + 1)) ∧
      q = ((1 / (r : ℝ)) * ∑ l ∈ Finset.range r, 𝔼 x : ZMod r, d x (x + (l : ZMod r))) /
        (𝔼 x : ZMod r, d x (x + 1))} = avgCycleDist r := by
  have hd₀_mem : avgCycleDist r ∈ {q : ℝ | ∃ d : ZMod r → ZMod r → ℝ,
      IsSemimetric d ∧ (0 < 𝔼 x : ZMod r, d x (x + 1)) ∧
        q = ((1 / (r : ℝ)) * ∑ l ∈ Finset.range r, 𝔼 x : ZMod r, d x (x + (l : ZMod r))) /
          (𝔼 x : ZMod r, d x (x + 1))} :=
    ⟨cutMetric (halfCircleZMod r), (isGLFeasible_cutMetric _).isSemimetric,
      (expect_cutMetric_halfCircleZMod_one hr).2,
      (cutMetric_halfCircleZMod_cyclicAvg_ratio hr).symm⟩
  refine le_antisymm (csSup_le ⟨_, hd₀_mem⟩ ?_) (le_csSup ⟨avgCycleDist r, ?_⟩ hd₀_mem) <;>
    · rintro q ⟨d, hd, hden, rfl⟩; exact semimetric_cyclicAvg_ratio_le hd hden

/-- Exact supremum of the cyclic averaging ratio over Goemans–Linial feasible metrics on
`ZMod r` (`2 ≤ r`). -/
theorem sSup_glFeasible_cyclicAvg_ratio {r : ℕ} [NeZero r] (hr : 2 ≤ r) :
    sSup {q : ℝ | ∃ d : ZMod r → ZMod r → ℝ, IsGLFeasible d ∧ (0 < 𝔼 x : ZMod r, d x (x + 1)) ∧
      q = ((1 / (r : ℝ)) * ∑ l ∈ Finset.range r, 𝔼 x : ZMod r, d x (x + (l : ZMod r))) /
        (𝔼 x : ZMod r, d x (x + 1))} = avgCycleDist r := by
  have hd₀_mem : avgCycleDist r ∈ {q : ℝ | ∃ d : ZMod r → ZMod r → ℝ,
      IsGLFeasible d ∧ (0 < 𝔼 x : ZMod r, d x (x + 1)) ∧
        q = ((1 / (r : ℝ)) * ∑ l ∈ Finset.range r, 𝔼 x : ZMod r, d x (x + (l : ZMod r))) /
          (𝔼 x : ZMod r, d x (x + 1))} :=
    ⟨cutMetric (halfCircleZMod r), isGLFeasible_cutMetric _,
      (expect_cutMetric_halfCircleZMod_one hr).2,
      (cutMetric_halfCircleZMod_cyclicAvg_ratio hr).symm⟩
  refine le_antisymm (csSup_le ⟨_, hd₀_mem⟩ ?_) (le_csSup ⟨avgCycleDist r, ?_⟩ hd₀_mem) <;>
    · rintro q ⟨d, hd, hden, rfl⟩; exact semimetric_cyclicAvg_ratio_le hd.isSemimetric hden

end AlphaOptimal

end Papers.arxiv_2609_05368
