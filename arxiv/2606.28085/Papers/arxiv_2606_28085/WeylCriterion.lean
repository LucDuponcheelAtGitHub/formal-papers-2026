module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anwesh Ray, Mishty Ray, "Average
   divisibility in character tables of $\mathrm{GL}_2(\mathbb{F}_q)$", arXiv:2606.28085 (v1),
   https://arxiv.org/abs/2606.28085v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Topology.Order.ProjIcc

/-!
# Variant of Weyl's Criterion for Finite Multisets in $[0, 2\pi]$

This module formalizes under standard Lean axioms the multiset equidistribution criterion on
$[0, 2\pi]$ used to establish angular equidistribution of nonzero character values of
$\mathrm{GL}_2(\mathbb{F}_q)$. Given a filter-indexed family of nonempty finite multisets $A_i$ of
real numbers supported in $[0, 2\pi]$ whose normalized exponential sums
$|A_i|^{-1} \sum_{\theta \in A_i} e^{i n \theta}$ tend to $0$ for every nonzero integer $n$, the
proportion of elements of $A_i$ lying in any subinterval $I \subseteq [0, 2\pi]$ with endpoints
$a \le b$ converges to $(b - a) / (2\pi)$, and empirical averages of continuous functions on
$[0, 2\pi]$ converge to their normalized Lebesgue integral.

## Main declarations

- `Papers.arxiv_2606_28085.multisetCountMem`: multiplicity-counted number of elements of a
  multiset `M : Multiset ℝ` belonging to a set `J : Set ℝ`, together with cardinal, monotonicity,
  disjoint-union, and `Fintype` bridge lemmas (`multisetCountMem_map_univ`).
- `Papers.arxiv_2606_28085.multisetProportion`: empirical measure
  `#(M ∩ J) / |M|` of a set `J : Set ℝ` with respect to `M : Multiset ℝ`, together with range
  bounds and `Fintype` bridge lemmas (`multisetProportion_map_univ`).
- `Papers.arxiv_2606_28085.multisetExpAvg`: normalized trigonometric moment
  `|M|⁻¹ ∑_{θ ∈ M} exp(i n θ)` for `n : ℤ`, together with norm bounds and `Fintype` bridge lemmas
  (`multisetExpAvg_map_univ`).
- `Papers.arxiv_2606_28085.tendsto_multisetProportion_Icc_of_tendsto_multisetExpAvg`:
  filter-polymorphic Weyl criterion for closed intervals $[a, b] \subseteq [0, 2\pi]$.
- `Papers.arxiv_2606_28085.tendsto_multisetProportion_Ico_of_tendsto_multisetExpAvg`,
  `Papers.arxiv_2606_28085.tendsto_multisetProportion_Ioc_of_tendsto_multisetExpAvg`,
  `Papers.arxiv_2606_28085.tendsto_multisetProportion_Ioo_of_tendsto_multisetExpAvg`:
  companion equidistribution theorems for half-open and open subintervals of $[0, 2\pi]$.
- `Papers.arxiv_2606_28085.tendsto_multisetAvg_continuousOn_of_tendsto_multisetExpAvg`,
  `Papers.arxiv_2606_28085.tendsto_multisetAvg_continuous_of_tendsto_multisetExpAvg`:
  convergence of empirical averages of arbitrary continuous functions on $[0, 2\pi]$ to the
  normalized Lebesgue integral $(2\pi)^{-1} \int_0^{2\pi} f(\theta)\,d\theta$.

## Source correspondence

- Proposition 5.1 in `v3.tex`
  (`arXiv:2606.28085v1`, lines 1309--1402):
  `tendsto_multisetProportion_Icc_of_tendsto_multisetExpAvg`, together with its intermediate
  continuous-observable step `tendsto_multisetAvg_continuous_of_tendsto_multisetExpAvg` and
  half-open interval variant `tendsto_multisetProportion_Ico_of_tendsto_multisetExpAvg`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_28085

/-! ### Multiplicity-counted membership in a real multiset -/

/-- The number of elements (counted with multiplicity) of a finite multiset `M : Multiset ℝ`
that belong to a subset `J : Set ℝ`. -/
noncomputable def multisetCountMem (M : Multiset ℝ) (J : Set ℝ) : ℕ := by
  classical exact Multiset.countP (· ∈ J) M

/-- Explicit unfolding of `multisetCountMem` as `Multiset.countP` for any `DecidablePred` instance
on `(· ∈ J)`. -/
theorem multisetCountMem_def (M : Multiset ℝ) (J : Set ℝ) [DecidablePred (· ∈ J)] :
    multisetCountMem M J = Multiset.countP (· ∈ J) M := by
  unfold multisetCountMem
  congr!

/-- The empty multiset has zero elements in every set `J`. -/
@[simp]
theorem multisetCountMem_zero (J : Set ℝ) : multisetCountMem 0 J = 0 := by
  classical rw [multisetCountMem_def, Multiset.countP_zero]

/-- Adding a head element `x` to `M` increments `multisetCountMem` by `1` if `x ∈ J` and by `0`
otherwise. -/
theorem multisetCountMem_cons (x : ℝ) (M : Multiset ℝ) (J : Set ℝ) [Decidable (x ∈ J)] :
    multisetCountMem (x ::ₘ M) J = (if x ∈ J then 1 else 0) + multisetCountMem M J := by
  classical
  rw [multisetCountMem_def, multisetCountMem_def, Multiset.countP_cons, add_comm]
  congr!

/-- Adding a head element `x ∈ J` increments `multisetCountMem` by `1`. -/
@[simp]
theorem multisetCountMem_cons_of_mem {x : ℝ} (M : Multiset ℝ) {J : Set ℝ} (hx : x ∈ J) :
    multisetCountMem (x ::ₘ M) J = multisetCountMem M J + 1 := by
  classical rw [multisetCountMem_def, multisetCountMem_def, Multiset.countP_cons_of_pos _ hx]

/-- Adding a head element `x ∉ J` leaves `multisetCountMem` unchanged. -/
@[simp]
theorem multisetCountMem_cons_of_notMem {x : ℝ} (M : Multiset ℝ) {J : Set ℝ} (hx : x ∉ J) :
    multisetCountMem (x ::ₘ M) J = multisetCountMem M J := by
  classical rw [multisetCountMem_def, multisetCountMem_def, Multiset.countP_cons_of_neg _ hx]

/-- Multiplicity-counted membership is additive over multiset sum. -/
@[simp]
theorem multisetCountMem_add (M₁ M₂ : Multiset ℝ) (J : Set ℝ) :
    multisetCountMem (M₁ + M₂) J = multisetCountMem M₁ J + multisetCountMem M₂ J := by
  classical rw [multisetCountMem_def, multisetCountMem_def, multisetCountMem_def,
    Multiset.countP_add]

/-- Every multiset has zero elements in the empty set. -/
@[simp]
theorem multisetCountMem_empty (M : Multiset ℝ) : multisetCountMem M ∅ = 0 := by
  classical
  rw [multisetCountMem_def, Multiset.countP_eq_zero]
  intro _ _ h
  exact h

/-- Every element of `M` belongs to `Set.univ`, so `multisetCountMem M Set.univ = M.card`. -/
@[simp]
theorem multisetCountMem_univ (M : Multiset ℝ) : multisetCountMem M Set.univ = M.card := by
  classical
  rw [multisetCountMem_def, Multiset.countP_eq_card]
  intro _ _
  trivial

/-- All elements of `M` lie in `J` if and only if `multisetCountMem M J = M.card`. -/
theorem multisetCountMem_eq_card_iff {M : Multiset ℝ} {J : Set ℝ} :
    multisetCountMem M J = M.card ↔ ∀ θ ∈ M, θ ∈ J := by
  classical rw [multisetCountMem_def, Multiset.countP_eq_card]

/-- Counting elements of `M.map f` in `J` coincides with counting elements `x` of `M` satisfying
`f x ∈ J`. -/
theorem multisetCountMem_map {α : Type*} (M : Multiset α) (f : α → ℝ) (J : Set ℝ)
    [DecidablePred (fun x ↦ f x ∈ J)] :
    multisetCountMem (M.map f) J = Multiset.countP (fun x ↦ f x ∈ J) M := by
  classical
  rw [multisetCountMem_def]
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.countP_cons, ih]
    congr!

/-- The number of elements of `M` in `J` never exceeds the cardinality of `M`. -/
theorem multisetCountMem_le_card (M : Multiset ℝ) (J : Set ℝ) :
    multisetCountMem M J ≤ M.card := by
  classical
  rw [multisetCountMem_def]
  exact Multiset.countP_le_card _ M

/-- Multiplicity-counted membership is monotone in the target subset `J`. -/
theorem multisetCountMem_mono {M : Multiset ℝ} {J₁ J₂ : Set ℝ} (h : J₁ ⊆ J₂) :
    multisetCountMem M J₁ ≤ multisetCountMem M J₂ := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    by_cases hx₁ : x ∈ J₁
    · rw [multisetCountMem_cons_of_mem s hx₁, multisetCountMem_cons_of_mem s (h hx₁)]
      exact Nat.add_le_add_right ih 1
    · rw [multisetCountMem_cons_of_notMem s hx₁]
      by_cases hx₂ : x ∈ J₂
      · rw [multisetCountMem_cons_of_mem s hx₂]
        exact ih.trans (Nat.le_succ _)
      · rw [multisetCountMem_cons_of_notMem s hx₂]
        exact ih

/-- Multiplicity-counted membership is additive over disjoint unions of sets. -/
theorem multisetCountMem_union_disjoint (M : Multiset ℝ) {J₁ J₂ : Set ℝ} (hd : Disjoint J₁ J₂) :
    multisetCountMem M (J₁ ∪ J₂) = multisetCountMem M J₁ + multisetCountMem M J₂ := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    by_cases hx₁ : x ∈ J₁
    · have hx₂ : x ∉ J₂ := hd.notMem_of_mem_left hx₁
      rw [multisetCountMem_cons_of_mem s (Or.inl hx₁), multisetCountMem_cons_of_mem s hx₁,
        multisetCountMem_cons_of_notMem s hx₂, ih]
      omega
    · by_cases hx₂ : x ∈ J₂
      · rw [multisetCountMem_cons_of_mem s (Or.inr hx₂), multisetCountMem_cons_of_notMem s hx₁,
          multisetCountMem_cons_of_mem s hx₂, ih]
        omega
      · have hx₁₂ : x ∉ J₁ ∪ J₂ := fun h ↦ h.elim hx₁ hx₂
        rw [multisetCountMem_cons_of_notMem s hx₁₂, multisetCountMem_cons_of_notMem s hx₁,
          multisetCountMem_cons_of_notMem s hx₂, ih]

/-- For a finite type `α` and map `f : α → ℝ`, counting elements of `(Finset.univ.val.map f)` in
`J` equals `Nat.card {x : α // f x ∈ J}`. -/
@[simp]
theorem multisetCountMem_map_univ {α : Type*} [Fintype α] (f : α → ℝ) (J : Set ℝ) :
    multisetCountMem ((Finset.univ : Finset α).val.map f) J = Nat.card {x : α // f x ∈ J} := by
  classical
  rw [multisetCountMem_map, Multiset.countP_eq_card_filter, Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  rfl

/-! ### Empirical multiset proportions -/

/-- The proportion `#(M ∩ J) / |M|` of elements of a multiset `M : Multiset ℝ` (counted with
multiplicity) lying in `J : Set ℝ`. -/
noncomputable def multisetProportion (M : Multiset ℝ) (J : Set ℝ) : ℝ :=
  (multisetCountMem M J : ℝ) / (M.card : ℝ)

/-- Explicit unfolding of `multisetProportion`. -/
theorem multisetProportion_def (M : Multiset ℝ) (J : Set ℝ) :
    multisetProportion M J = (multisetCountMem M J : ℝ) / (M.card : ℝ) := by
  rfl

/-- The empty multiset has totalized empirical proportion `0`. -/
@[simp]
theorem multisetProportion_zero (J : Set ℝ) : multisetProportion 0 J = 0 := by
  simp [multisetProportion_def]

/-- The empirical proportion of the empty set is `0`. -/
@[simp]
theorem multisetProportion_empty (M : Multiset ℝ) : multisetProportion M ∅ = 0 := by
  simp [multisetProportion_def]

/-- For a nonempty multiset `M`, the empirical proportion of `Set.univ` is `1`. -/
theorem multisetProportion_univ {M : Multiset ℝ} (hM : M ≠ 0) :
    multisetProportion M Set.univ = 1 := by
  have hcard : (M.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Multiset.card_pos.mpr hM).ne'
  rw [multisetProportion_def, multisetCountMem_univ, div_self hcard]

/-- If `M` is nonempty and supported in `J`, then `multisetProportion M J = 1`. -/
theorem multisetProportion_eq_one_of_forall_mem {M : Multiset ℝ} {J : Set ℝ} (hM : M ≠ 0)
    (h : ∀ θ ∈ M, θ ∈ J) : multisetProportion M J = 1 := by
  have hcard : (M.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Multiset.card_pos.mpr hM).ne'
  rw [multisetProportion_def, multisetCountMem_eq_card_iff.mpr h, div_self hcard]

/-- Empirical multiset proportions are nonnegative. -/
theorem multisetProportion_nonneg (M : Multiset ℝ) (J : Set ℝ) :
    0 ≤ multisetProportion M J := by
  rw [multisetProportion_def]
  positivity

/-- Empirical multiset proportions are at most `1`. -/
theorem multisetProportion_le_one (M : Multiset ℝ) (J : Set ℝ) :
    multisetProportion M J ≤ 1 := by
  rw [multisetProportion_def]
  rcases eq_or_ne M.card 0 with h0 | hpos
  · simp [h0]
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hpos))]
    exact_mod_cast multisetCountMem_le_card M J

/-- Empirical multiset proportions are monotone with respect to set inclusion. -/
theorem multisetProportion_mono {M : Multiset ℝ} {J₁ J₂ : Set ℝ} (h : J₁ ⊆ J₂) :
    multisetProportion M J₁ ≤ multisetProportion M J₂ := by
  rw [multisetProportion_def, multisetProportion_def]
  gcongr
  exact multisetCountMem_mono h

/-- Empirical multiset proportions are additive over disjoint unions. -/
theorem multisetProportion_union_disjoint (M : Multiset ℝ) {J₁ J₂ : Set ℝ}
    (hd : Disjoint J₁ J₂) :
    multisetProportion M (J₁ ∪ J₂) = multisetProportion M J₁ + multisetProportion M J₂ := by
  rw [multisetProportion_def, multisetProportion_def, multisetProportion_def,
    multisetCountMem_union_disjoint M hd, Nat.cast_add, add_div]

/-- For a finite type `α` and `f : α → ℝ`, the empirical proportion of `J` in
`(Finset.univ.val.map f)` equals `(Nat.card {x : α // f x ∈ J} : ℝ) / (Nat.card α : ℝ)`. -/
@[simp]
theorem multisetProportion_map_univ {α : Type*} [Fintype α] (f : α → ℝ) (J : Set ℝ) :
    multisetProportion ((Finset.univ : Finset α).val.map f) J =
      (Nat.card {x : α // f x ∈ J} : ℝ) / (Nat.card α : ℝ) := by
  rw [multisetProportion_def, multisetCountMem_map_univ, Multiset.card_map, Finset.card_val,
    Finset.card_univ, Nat.card_eq_fintype_card (α := α)]

/-! ### Normalized exponential averages on real multisets -/

/-- The normalized `n`-th exponential moment `|M|⁻¹ ∑_{θ ∈ M} exp(i n θ)` of a finite multiset
`M : Multiset ℝ`. -/
noncomputable def multisetExpAvg (M : Multiset ℝ) (n : ℤ) : ℂ :=
  ((M.map fun θ : ℝ ↦ Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ))).sum) / (M.card : ℝ)

/-- Explicit unfolding of `multisetExpAvg`. -/
theorem multisetExpAvg_def (M : Multiset ℝ) (n : ℤ) :
    multisetExpAvg M n =
      ((M.map fun θ : ℝ ↦ Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ))).sum) / (M.card : ℝ) := by
  rfl

/-- The normalized exponential moment of the empty multiset is `0`. -/
@[simp]
theorem multisetExpAvg_zero_left (n : ℤ) : multisetExpAvg 0 n = 0 := by
  simp [multisetExpAvg_def]

/-- For any nonempty multiset `M`, the `0`-th normalized exponential moment is `1`. -/
@[simp]
theorem multisetExpAvg_zero_right {M : Multiset ℝ} (hM : M ≠ 0) :
    multisetExpAvg M 0 = 1 := by
  simp [multisetExpAvg_def, hM]

/-- Every normalized exponential moment has complex norm at most `1`. -/
theorem norm_multisetExpAvg_le_one (M : Multiset ℝ) (n : ℤ) :
    ‖multisetExpAvg M n‖ ≤ 1 := by
  rw [multisetExpAvg_def, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg M.card)]
  rcases eq_or_ne M.card 0 with h0 | hpos
  · simp [h0]
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hpos))]
    calc
      ‖(M.map fun θ : ℝ ↦ Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ))).sum‖
        ≤ ((M.map fun θ : ℝ ↦ Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ))).map norm).sum :=
          norm_multiset_sum_le _
      _ = (M.card : ℝ) := by
        rw [Multiset.map_map]
        have hunit : (norm ∘ fun x : ℝ ↦ Complex.exp (Complex.I * (n : ℂ) * (x : ℂ))) =
            fun _ : ℝ ↦ (1 : ℝ) := by
          ext θ
          change ‖Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ))‖ = 1
          have harg : Complex.I * (n : ℂ) * (θ : ℂ) = (((n : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
            push_cast
            ring
          rw [harg, Complex.norm_exp_ofReal_mul_I]
        rw [hunit]
        simp

/-- For a finite type `α` and `f : α → ℝ`, the normalized exponential moment of
`(Finset.univ.val.map f)` equals `(∑ x : α, exp (I * n * f x)) / Fintype.card α`. -/
@[simp]
theorem multisetExpAvg_map_univ {α : Type*} [Fintype α] (f : α → ℝ) (n : ℤ) :
    multisetExpAvg ((Finset.univ : Finset α).val.map f) n =
      (∑ x : α, Complex.exp (Complex.I * (n : ℂ) * (f x : ℂ))) / (Fintype.card α : ℝ) := by
  rw [multisetExpAvg_def, Multiset.map_map, Multiset.card_map, Finset.card_val, Finset.card_univ]
  rfl

/-! ### Internal harmonic-approximation and periodic-trapezoid engine on `AddCircle (2 * π)` -/

private local instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) :=
  Fact.mk Real.two_pi_pos

private noncomputable abbrev circleAvgC (M : Multiset ℝ) (g : C(AddCircle (2 * Real.pi), ℂ)) : ℂ :=
  ((M.map fun θ : ℝ ↦ g (θ : AddCircle (2 * Real.pi))).sum) / (M.card : ℝ)

private lemma fourier_two_pi_coe_apply (n : ℤ) (θ : ℝ) :
    @fourier (2 * Real.pi) n (θ : AddCircle (2 * Real.pi)) =
      Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) := by
  rw [fourier_coe_apply]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  congr 1
  push_cast
  field_simp

private lemma integral_fourier_two_pi_eq_zero {n : ℤ} (hn : n ≠ 0) :
    (∫ z : AddCircle (2 * Real.pi),
      @fourier (2 * Real.pi) n z ∂AddCircle.haarAddCircle) = 0 := by
  have h := congr_fun (fourierCoeff_const (T := 2 * Real.pi) (1 : ℂ)) (-n)
  simpa [fourierCoeff, hn] using h

private lemma norm_circleAvgC_le_norm (M : Multiset ℝ) (g : C(AddCircle (2 * Real.pi), ℂ)) :
    ‖circleAvgC M g‖ ≤ ‖g‖ := by
  rw [circleAvgC, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg M.card)]
  rcases eq_or_ne M.card 0 with h0 | hpos
  · simp [h0]
  · rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hpos))]
    calc
      ‖(M.map fun θ : ℝ ↦ g (θ : AddCircle (2 * Real.pi))).sum‖
        ≤ ((M.map fun θ : ℝ ↦ g (θ : AddCircle (2 * Real.pi))).map norm).sum :=
          norm_multiset_sum_le _
      _ ≤ (M.map fun _ : ℝ ↦ ‖g‖).sum := by
        rw [Multiset.map_map]
        exact Multiset.sum_map_le_sum_map _ _ fun θ _ ↦ g.norm_coe_le_norm _
      _ = ‖g‖ * (M.card : ℝ) := by
        simp [mul_comm]

private lemma norm_integral_haarAddCircle_le_norm (g : C(AddCircle (2 * Real.pi), ℂ)) :
    ‖∫ z : AddCircle (2 * Real.pi), g z ∂AddCircle.haarAddCircle‖ ≤ ‖g‖ := by
  calc
    ‖∫ z : AddCircle (2 * Real.pi), g z ∂AddCircle.haarAddCircle‖
      ≤ ∫ z : AddCircle (2 * Real.pi), ‖g z‖ ∂AddCircle.haarAddCircle :=
        MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ ∫ _ : AddCircle (2 * Real.pi), ‖g‖ ∂AddCircle.haarAddCircle :=
        MeasureTheory.integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          (MeasureTheory.integrable_const _)
          (Filter.Eventually.of_forall fun z ↦ g.norm_coe_le_norm z)
    _ = ‖g‖ := by simp

private lemma circleAvgC_add (M : Multiset ℝ) (g₁ g₂ : C(AddCircle (2 * Real.pi), ℂ)) :
    circleAvgC M (g₁ + g₂) = circleAvgC M g₁ + circleAvgC M g₂ := by
  simp only [circleAvgC, ContinuousMap.add_apply]
  rw [← add_div]
  congr 1
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, ih]
    ring

private lemma circleAvgC_smul (M : Multiset ℝ) (c : ℂ) (g : C(AddCircle (2 * Real.pi), ℂ)) :
    circleAvgC M (c • g) = c * circleAvgC M g := by
  simp only [circleAvgC, ContinuousMap.smul_apply, smul_eq_mul]
  rw [← mul_div_assoc]
  congr 1
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, ih]
    ring

private lemma tendsto_circleAvgC_of_tendsto_multisetExpAvg {ι : Type*} {l : Filter ι}
    {A : ι → Multiset ℝ} (hne : ∀ i, A i ≠ 0)
    (hweyl : ∀ n : ℤ, n ≠ 0 → Filter.Tendsto (fun i ↦ multisetExpAvg (A i) n) l (nhds 0))
    (g : C(AddCircle (2 * Real.pi), ℂ)) :
    Filter.Tendsto (fun i ↦ circleAvgC (A i) g) l
      (nhds (∫ z : AddCircle (2 * Real.pi), g z ∂AddCircle.haarAddCircle)) := by
  have hint (φ : C(AddCircle (2 * Real.pi), ℂ)) :
      MeasureTheory.Integrable φ AddCircle.haarAddCircle :=
    φ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace φ)
  have hspan : ∀ {P : C(AddCircle (2 * Real.pi), ℂ)},
      P ∈ Submodule.span ℂ (Set.range (@fourier (2 * Real.pi))) →
      Filter.Tendsto (fun i ↦ circleAvgC (A i) P) l
        (nhds (∫ z : AddCircle (2 * Real.pi), P z ∂AddCircle.haarAddCircle)) := by
    intro P hP
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hP
    · rintro _ ⟨n, rfl⟩
      rcases eq_or_ne n 0 with rfl | hn
      · have heq : (fun i ↦ circleAvgC (A i) (@fourier (2 * Real.pi) 0)) = fun _ ↦ (1 : ℂ) := by
          ext i
          simp only [circleAvgC, fourier_two_pi_coe_apply, ← multisetExpAvg_def]
          exact multisetExpAvg_zero_right (hne i)
        rw [heq]
        have hint0 : (∫ z : AddCircle (2 * Real.pi),
            @fourier (2 * Real.pi) 0 z ∂AddCircle.haarAddCircle) = 1 := by
          simp
        rw [hint0]
        exact tendsto_const_nhds
      · rw [integral_fourier_two_pi_eq_zero hn]
        have heq : (fun i ↦ circleAvgC (A i) (@fourier (2 * Real.pi) n)) =
            fun i ↦ multisetExpAvg (A i) n := by
          ext i
          simp only [circleAvgC, fourier_two_pi_coe_apply, multisetExpAvg_def]
        rw [heq]
        exact hweyl n hn
    · simp only [circleAvgC, ContinuousMap.zero_apply, MeasureTheory.integral_zero]
      have hz : (fun i : ι ↦ (((A i).map fun _ : ℝ ↦ (0 : ℂ)).sum) / ((A i).card : ℝ)) =
          fun _ ↦ (0 : ℂ) := by
        ext i
        simp
      rw [hz]
      exact tendsto_const_nhds
    · intro P₁ P₂ _ _ ih₁ ih₂
      simp_rw [circleAvgC_add]
      have hi : (∫ z : AddCircle (2 * Real.pi),
          (P₁ + P₂) z ∂AddCircle.haarAddCircle) =
          (∫ z : AddCircle (2 * Real.pi), P₁ z ∂AddCircle.haarAddCircle) +
            (∫ z : AddCircle (2 * Real.pi), P₂ z ∂AddCircle.haarAddCircle) :=
        MeasureTheory.integral_add (hint P₁) (hint P₂)
      rw [hi]
      exact ih₁.add ih₂
    · intro c P₁ _ ih₁
      simp_rw [circleAvgC_smul]
      have hi : (∫ z : AddCircle (2 * Real.pi),
          (c • P₁) z ∂AddCircle.haarAddCircle) =
          c * ∫ z : AddCircle (2 * Real.pi), P₁ z ∂AddCircle.haarAddCircle := by
        simpa [smul_eq_mul] using MeasureTheory.integral_const_mul c P₁
      rw [hi]
      exact ih₁.const_mul c
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hmem : g ∈ closure (Submodule.span ℂ (Set.range (@fourier (2 * Real.pi))) :
      Set C(AddCircle (2 * Real.pi), ℂ)) := by
    rw [← Submodule.topologicalClosure_coe, span_fourier_closure_eq_top]
    trivial
  obtain ⟨P, hP, hgP⟩ := Metric.mem_closure_iff.mp hmem (ε / 3) (by positivity)
  rw [dist_eq_norm] at hgP
  have hPlim := (Metric.tendsto_nhds.mp (hspan hP)) (ε / 3) (by positivity)
  filter_upwards [hPlim] with i hi
  rw [dist_eq_norm] at hi ⊢
  have hsplit : circleAvgC (A i) g -
      (∫ z : AddCircle (2 * Real.pi), g z ∂AddCircle.haarAddCircle) =
      circleAvgC (A i) (g - P) +
        (circleAvgC (A i) P - ∫ z : AddCircle (2 * Real.pi), P z ∂AddCircle.haarAddCircle) +
        ∫ z : AddCircle (2 * Real.pi), (P - g) z ∂AddCircle.haarAddCircle := by
    have hsub₁ : circleAvgC (A i) g = circleAvgC (A i) (g - P) + circleAvgC (A i) P := by
      rw [← circleAvgC_add, sub_add_cancel]
    have hsub₂ : (∫ z : AddCircle (2 * Real.pi), (P - g) z ∂AddCircle.haarAddCircle) =
        (∫ z : AddCircle (2 * Real.pi), P z ∂AddCircle.haarAddCircle) -
          (∫ z : AddCircle (2 * Real.pi), g z ∂AddCircle.haarAddCircle) :=
      MeasureTheory.integral_sub (hint P) (hint g)
    rw [hsub₁, hsub₂]
    ring
  rw [hsplit]
  have hb₁ : ‖circleAvgC (A i) (g - P)‖ < ε / 3 :=
    (norm_circleAvgC_le_norm (A i) (g - P)).trans_lt hgP
  have hb₂ : ‖∫ z : AddCircle (2 * Real.pi), (P - g) z ∂AddCircle.haarAddCircle‖ < ε / 3 :=
    (norm_integral_haarAddCircle_le_norm (P - g)).trans_lt (by rwa [norm_sub_rev])
  calc
    ‖circleAvgC (A i) (g - P) +
        (circleAvgC (A i) P - ∫ z : AddCircle (2 * Real.pi), P z ∂AddCircle.haarAddCircle) +
        ∫ z : AddCircle (2 * Real.pi), (P - g) z ∂AddCircle.haarAddCircle‖
      ≤ ‖circleAvgC (A i) (g - P)‖ +
          ‖circleAvgC (A i) P - ∫ z : AddCircle (2 * Real.pi), P z ∂AddCircle.haarAddCircle‖ +
          ‖∫ z : AddCircle (2 * Real.pi), (P - g) z ∂AddCircle.haarAddCircle‖ :=
        norm_add₃_le
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

private lemma tendsto_periodicOnIcc_of_tendsto_multisetExpAvg {ι : Type*} {l : Filter ι}
    {A : ι → Multiset ℝ}
    (hne : ∀ i, A i ≠ 0)
    (hsupp : ∀ i θ, θ ∈ A i → θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi))
    (hweyl : ∀ n : ℤ, n ≠ 0 → Filter.Tendsto (fun i ↦ multisetExpAvg (A i) n) l (nhds 0))
    {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Set.Icc 0 (2 * Real.pi)))
    (hper : φ 0 = φ (2 * Real.pi)) :
    Filter.Tendsto (fun i ↦ ((A i).map φ).sum / ((A i).card : ℝ)) l
      (nhds ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), φ θ)) := by
  let gR : C(AddCircle (2 * Real.pi), ℝ) :=
    ⟨AddCircle.liftIoc (2 * Real.pi) 0 φ, AddCircle.liftIoc_zero_continuous hper hφ⟩
  let gC : C(AddCircle (2 * Real.pi), ℂ) :=
    ⟨fun z ↦ (gR z : ℂ), Complex.continuous_ofReal.comp gR.continuous⟩
  have hgR_coe (θ : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi)) :
      gR (θ : AddCircle (2 * Real.pi)) = φ θ := by
    rcases eq_or_lt_of_le hθ.1 with rfl | hpos
    · change AddCircle.liftIoc (2 * Real.pi) 0 φ ↑(0 : ℝ) = φ 0
      rw [AddCircle.coe_zero, ← AddCircle.coe_period (2 * Real.pi),
        AddCircle.liftIoc_zero_coe_apply ⟨Real.two_pi_pos, le_rfl⟩, hper]
    · exact AddCircle.liftIoc_zero_coe_apply ⟨hpos, hθ.2⟩
  have hlimC := tendsto_circleAvgC_of_tendsto_multisetExpAvg hne hweyl gC
  have hlimR := (Complex.continuous_re.tendsto _).comp hlimC
  have hre_avg (i : ι) : (circleAvgC (A i) gC).re = ((A i).map φ).sum / ((A i).card : ℝ) := by
    have hmap : ((A i).map fun θ : ℝ ↦ gC (θ : AddCircle (2 * Real.pi))) =
        ((A i).map φ).map Complex.ofReal := by
      rw [Multiset.map_map]
      exact Multiset.map_congr rfl fun θ hθ ↦ congrArg Complex.ofReal (hgR_coe θ (hsupp i θ hθ))
    rw [circleAvgC, hmap]
    have hsum : (((A i).map φ).map Complex.ofReal).sum = (((A i).map φ).sum : ℂ) := by
      induction (A i).map φ using Multiset.induction_on with
      | empty => simp
      | cons r s ih => simp [ih]
    rw [hsum, ← Complex.ofReal_div, Complex.ofReal_re]
  have hre_int : (∫ z : AddCircle (2 * Real.pi), gC z ∂AddCircle.haarAddCircle).re =
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), φ θ := by
    have hint_eq : (∫ z : AddCircle (2 * Real.pi), gC z ∂AddCircle.haarAddCircle) =
        ((∫ z : AddCircle (2 * Real.pi), gR z ∂AddCircle.haarAddCircle : ℝ) : ℂ) :=
      integral_ofReal
    rw [hint_eq, Complex.ofReal_re, AddCircle.integral_haarAddCircle, smul_eq_mul]
    congr 1
    change ∫ z : AddCircle (2 * Real.pi), AddCircle.liftIoc (2 * Real.pi) 0 φ z = _
    rw [AddCircle.integral_liftIoc_eq_intervalIntegral, zero_add]
  simpa only [Function.comp_def, hre_avg, hre_int] using hlimR

private noncomputable def innerTrap (u v δ θ : ℝ) : ℝ :=
  max 0 (min 1 (min ((θ - u) / δ) ((v - θ) / δ)))

private lemma continuous_innerTrap (u v δ : ℝ) : Continuous (innerTrap u v δ) := by
  unfold innerTrap
  fun_prop

private lemma innerTrap_nonneg (u v δ θ : ℝ) : 0 ≤ innerTrap u v δ θ :=
  le_max_left 0 _

private lemma innerTrap_le_one (u v δ θ : ℝ) : innerTrap u v δ θ ≤ 1 :=
  max_le zero_le_one (min_le_left 1 _)

private lemma innerTrap_eq_zero_of_notMem_Ioo {u v δ θ : ℝ} (hδ : 0 < δ)
    (hθ : θ ∉ Set.Ioo u v) : innerTrap u v δ θ = 0 := by
  unfold innerTrap
  apply max_eq_left
  refine (min_le_right 1 _).trans ?_
  rcases le_or_gt θ u with hle | hgt
  · exact (min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)
  · have hv : v ≤ θ := by
      by_contra hlt
      exact hθ ⟨hgt, not_le.mp hlt⟩
    exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)

private lemma innerTrap_eq_one_of_mem_Icc {u v δ θ : ℝ} (hδ : 0 < δ)
    (hθ : θ ∈ Set.Icc (u + δ) (v - δ)) : innerTrap u v δ θ = 1 := by
  unfold innerTrap
  have h₁ : 1 ≤ (θ - u) / δ := (one_le_div hδ).mpr (by linarith [hθ.1])
  have h₂ : 1 ≤ (v - θ) / δ := (one_le_div hδ).mpr (by linarith [hθ.2])
  rw [min_eq_left (le_min h₁ h₂), max_eq_right zero_le_one]

private lemma sum_map_innerTrap_le_multisetCountMem (M : Multiset ℝ) {u v δ : ℝ} (hδ : 0 < δ) :
    (M.map (innerTrap u v δ)).sum ≤ (multisetCountMem M (Set.Ioo u v) : ℝ) := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons θ s ih =>
    by_cases hθ : θ ∈ Set.Ioo u v
    · rw [Multiset.map_cons, Multiset.sum_cons, multisetCountMem_cons_of_mem s hθ, Nat.cast_add,
        Nat.cast_one]
      linarith [innerTrap_le_one u v δ θ]
    · rw [Multiset.map_cons, Multiset.sum_cons, multisetCountMem_cons_of_notMem s hθ,
        innerTrap_eq_zero_of_notMem_Ioo hδ hθ, zero_add]
      exact ih

private lemma sub_two_mul_le_integral_innerTrap {u v δ : ℝ} (hu : 0 ≤ u) (hv : v ≤ 2 * Real.pi)
    (hδ : 0 < δ) (huv : u + 2 * δ ≤ v) :
    v - u - 2 * δ ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), innerTrap u v δ θ := by
  have hc : Continuous (innerTrap u v δ) := continuous_innerTrap u v δ
  have h₁ : 0 ≤ u + δ := by linarith
  have h₂ : u + δ ≤ v - δ := by linarith
  have h₃ : v - δ ≤ 2 * Real.pi := by linarith
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 (v - δ)) (hc.intervalIntegrable (v - δ) (2 * Real.pi)),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 (u + δ)) (hc.intervalIntegrable (u + δ) (v - δ))]
  have I₁ : 0 ≤ ∫ θ in (0 : ℝ)..(u + δ), innerTrap u v δ θ :=
    intervalIntegral.integral_nonneg h₁ fun θ _ ↦ innerTrap_nonneg u v δ θ
  have I₃ : 0 ≤ ∫ θ in (v - δ)..(2 * Real.pi), innerTrap u v δ θ :=
    intervalIntegral.integral_nonneg h₃ fun θ _ ↦ innerTrap_nonneg u v δ θ
  have I₂ : ∫ θ in (u + δ)..(v - δ), innerTrap u v δ θ = (v - δ) - (u + δ) := by
    refine (intervalIntegral.integral_congr (g := fun _ ↦ (1 : ℝ)) ?_).trans (by simp)
    rw [Set.uIcc_of_le h₂]
    intro θ hθ
    exact innerTrap_eq_one_of_mem_Icc hδ hθ
  linarith

private lemma eventually_lt_multisetProportion_Ioo {ι : Type*} {l : Filter ι}
    {A : ι → Multiset ℝ}
    (hne : ∀ i, A i ≠ 0)
    (hsupp : ∀ i θ, θ ∈ A i → θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi))
    (hweyl : ∀ n : ℤ, n ≠ 0 → Filter.Tendsto (fun i ↦ multisetExpAvg (A i) n) l (nhds 0))
    {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 2 * Real.pi) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, (v - u) / (2 * Real.pi) - ε < multisetProportion (A i) (Set.Ioo u v) := by
  rcases eq_or_lt_of_le huv with rfl | hlt
  · refine Filter.Eventually.of_forall fun i ↦ ?_
    have hnn := multisetProportion_nonneg (A i) (Set.Ioo u u)
    have hzero : (u - u) / (2 * Real.pi) = 0 := by ring
    linarith
  · set δ := min ((v - u) / 3) (Real.pi * ε / 2)
    have hδ : 0 < δ := lt_min (by linarith) (by positivity)
    have huvδ : u + 2 * δ ≤ v := by linarith [min_le_left ((v - u) / 3) (Real.pi * ε / 2)]
    have hδε : δ ≤ Real.pi * ε / 2 := min_le_right ((v - u) / 3) (Real.pi * ε / 2)
    have hper : innerTrap u v δ 0 = innerTrap u v δ (2 * Real.pi) := by
      rw [innerTrap_eq_zero_of_notMem_Ioo hδ (fun h ↦ by linarith [h.1]),
        innerTrap_eq_zero_of_notMem_Ioo hδ (fun h ↦ by linarith [h.2])]
    have hlim := tendsto_periodicOnIcc_of_tendsto_multisetExpAvg hne hsupp hweyl
      (continuous_innerTrap u v δ).continuousOn hper
    have hev := (Metric.tendsto_nhds.mp hlim) (ε / 2) (half_pos hε)
    filter_upwards [hev] with i hi
    rw [Real.dist_eq] at hi
    have havg_le : ((A i).map (innerTrap u v δ)).sum / ((A i).card : ℝ) ≤
        multisetProportion (A i) (Set.Ioo u v) := by
      rw [multisetProportion_def]
      gcongr
      exact sum_map_innerTrap_le_multisetCountMem (A i) hδ
    have hint_ge : (v - u) / (2 * Real.pi) - ε / 2 ≤
        (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), innerTrap u v δ θ := by
      have hint := sub_two_mul_le_integral_innerTrap hu hv hδ huvδ
      have hdiv : (v - u - 2 * δ) / (2 * Real.pi) ≤
          (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), innerTrap u v δ θ := by
        rw [div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr Real.two_pi_pos.le)
      have hδdiv : (2 * δ) / (2 * Real.pi) ≤ ε / 2 := by
        rw [div_le_iff₀ Real.two_pi_pos]
        linarith
      linarith [show (v - u - 2 * δ) / (2 * Real.pi) =
        (v - u) / (2 * Real.pi) - (2 * δ) / (2 * Real.pi) by ring]
    linarith [(abs_lt.mp hi).1]

private lemma tendsto_multisetProportion_of_Ioo_subset_subset_Icc {ι : Type*} {l : Filter ι}
    {A : ι → Multiset ℝ}
    (hne : ∀ i, A i ≠ 0)
    (hsupp : ∀ i θ, θ ∈ A i → θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi))
    (hweyl : ∀ n : ℤ, n ≠ 0 → Filter.Tendsto (fun i ↦ multisetExpAvg (A i) n) l (nhds 0))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 2 * Real.pi)
    {J : Set ℝ} (hlo : Set.Ioo a b ⊆ J) (hhi : J ⊆ Set.Icc a b) :
    Filter.Tendsto (fun i ↦ multisetProportion (A i) J) l
      (nhds ((b - a) / (2 * Real.pi))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hM := eventually_lt_multisetProportion_Ioo hne hsupp hweyl ha hab hb hε
  have hL := eventually_lt_multisetProportion_Ioo hne hsupp hweyl
    le_rfl ha (hab.trans hb) (half_pos hε)
  have hR := eventually_lt_multisetProportion_Ioo hne hsupp hweyl
    (ha.trans hab) hb le_rfl (half_pos hε)
  filter_upwards [hM, hL, hR] with i hiM hiL hiR
  have hmono_lo : multisetProportion (A i) (Set.Ioo a b) ≤ multisetProportion (A i) J :=
    multisetProportion_mono hlo
  have hmono_hi : multisetProportion (A i) J ≤ multisetProportion (A i) (Set.Icc a b) :=
    multisetProportion_mono hhi
  have hd₁ : Disjoint (Set.Ioo 0 a) (Set.Icc a b) :=
    Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ not_le_of_gt hx₁.2 hx₂.1
  have hd₂ : Disjoint (Set.Ioo 0 a ∪ Set.Icc a b) (Set.Ioo b (2 * Real.pi)) :=
    Set.disjoint_left.mpr fun x hx₁₂ hx₃ ↦ by
      rcases hx₁₂ with hx₁ | hx₂
      · linarith [hx₁.2, hx₃.1]
      · linarith [hx₂.2, hx₃.1]
  have hsub : Set.Ioo 0 a ∪ Set.Icc a b ∪ Set.Ioo b (2 * Real.pi) ⊆
      Set.Icc 0 (2 * Real.pi) := by
    rintro x ((hx₁ | hx₂) | hx₃)
    · exact ⟨hx₁.1.le, hx₁.2.le.trans (hab.trans hb)⟩
    · exact ⟨ha.trans hx₂.1, hx₂.2.trans hb⟩
    · exact ⟨(ha.trans hab).trans hx₃.1.le, hx₃.2.le⟩
  have hsum_le : multisetProportion (A i) (Set.Ioo 0 a) +
      multisetProportion (A i) (Set.Icc a b) +
      multisetProportion (A i) (Set.Ioo b (2 * Real.pi)) ≤ 1 := by
    rw [← multisetProportion_union_disjoint (A i) hd₁,
      ← multisetProportion_union_disjoint (A i) hd₂]
    exact (multisetProportion_mono hsub).trans_eq
      (multisetProportion_eq_one_of_forall_mem (hne i) (hsupp i))
  have hpart : (a - 0) / (2 * Real.pi) + (b - a) / (2 * Real.pi) +
      (2 * Real.pi - b) / (2 * Real.pi) = 1 := by
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
    field_simp
    ring
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-! ### Main filter-polymorphic Weyl equidistribution theorems on $[0, 2\pi]$ -/

/-- **Variant of Weyl's criterion on $[0, 2\pi]$ (closed intervals)**: if $(A_i)$ is a family of
nonempty finite multisets of real numbers supported in $[0, 2\pi]$ whose normalized nonzero
exponential moments tend to $0$ along a filter $l$, then for every closed subinterval
$[a, b] \subseteq [0, 2\pi]$ the proportion of elements of $A_i$ lying in $[a, b]$ tends to
$(b - a) / (2\pi)$ along $l$. -/
theorem tendsto_multisetProportion_Icc_of_tendsto_multisetExpAvg {ι : Type*} {l : Filter ι}
    {A : ι → Multiset ℝ}
    (hne : ∀ i, A i ≠ 0)
    (hsupp : ∀ i θ, θ ∈ A i → θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi))
    (hweyl : ∀ n : ℤ, n ≠ 0 → Filter.Tendsto (fun i ↦ multisetExpAvg (A i) n) l (nhds 0))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 2 * Real.pi) :
    Filter.Tendsto (fun i ↦ multisetProportion (A i) (Set.Icc a b)) l
      (nhds ((b - a) / (2 * Real.pi))) :=
  tendsto_multisetProportion_of_Ioo_subset_subset_Icc hne hsupp hweyl ha hab hb
    Set.Ioo_subset_Icc_self Set.Subset.rfl

/-- **Variant of Weyl's criterion on $[0, 2\pi]$ (open intervals)**: under the same hypotheses,
for every $0 \le a \le b \le 2\pi$, the proportion of elements of $A_i$ lying in $(a, b)$ tends to
$(b - a) / (2\pi)$ along $l$. -/
theorem tendsto_multisetProportion_Ioo_of_tendsto_multisetExpAvg {ι : Type*} {l : Filter ι}
    {A : ι → Multiset ℝ}
    (hne : ∀ i, A i ≠ 0)
    (hsupp : ∀ i θ, θ ∈ A i → θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi))
    (hweyl : ∀ n : ℤ, n ≠ 0 → Filter.Tendsto (fun i ↦ multisetExpAvg (A i) n) l (nhds 0))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 2 * Real.pi) :
    Filter.Tendsto (fun i ↦ multisetProportion (A i) (Set.Ioo a b)) l
      (nhds ((b - a) / (2 * Real.pi))) :=
  tendsto_multisetProportion_of_Ioo_subset_subset_Icc hne hsupp hweyl ha hab hb
    Set.Subset.rfl Set.Ioo_subset_Icc_self

/-- **Variant of Weyl's criterion on $[0, 2\pi]$ (left-closed right-open intervals)**: under the
same hypotheses, for every $0 \le a \le b \le 2\pi$, the proportion of elements of $A_i$ lying in
$[a, b)$ tends to $(b - a) / (2\pi)$ along $l$. -/
theorem tendsto_multisetProportion_Ico_of_tendsto_multisetExpAvg {ι : Type*} {l : Filter ι}
    {A : ι → Multiset ℝ}
    (hne : ∀ i, A i ≠ 0)
    (hsupp : ∀ i θ, θ ∈ A i → θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi))
    (hweyl : ∀ n : ℤ, n ≠ 0 → Filter.Tendsto (fun i ↦ multisetExpAvg (A i) n) l (nhds 0))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 2 * Real.pi) :
    Filter.Tendsto (fun i ↦ multisetProportion (A i) (Set.Ico a b)) l
      (nhds ((b - a) / (2 * Real.pi))) :=
  tendsto_multisetProportion_of_Ioo_subset_subset_Icc hne hsupp hweyl ha hab hb
    Set.Ioo_subset_Ico_self Set.Ico_subset_Icc_self

/-- **Variant of Weyl's criterion on $[0, 2\pi]$ (left-open right-closed intervals)**: under the
same hypotheses, for every $0 \le a \le b \le 2\pi$, the proportion of elements of $A_i$ lying in
$(a, b]$ tends to $(b - a) / (2\pi)$ along $l$. -/
theorem tendsto_multisetProportion_Ioc_of_tendsto_multisetExpAvg {ι : Type*} {l : Filter ι}
    {A : ι → Multiset ℝ}
    (hne : ∀ i, A i ≠ 0)
    (hsupp : ∀ i θ, θ ∈ A i → θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi))
    (hweyl : ∀ n : ℤ, n ≠ 0 → Filter.Tendsto (fun i ↦ multisetExpAvg (A i) n) l (nhds 0))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 2 * Real.pi) :
    Filter.Tendsto (fun i ↦ multisetProportion (A i) (Set.Ioc a b)) l
      (nhds ((b - a) / (2 * Real.pi))) :=
  tendsto_multisetProportion_of_Ioo_subset_subset_Icc hne hsupp hweyl ha hab hb
    Set.Ioo_subset_Ioc_self Set.Ioc_subset_Icc_self

/-! ### Convergence of empirical averages of arbitrary continuous functions on $[0, 2\pi]$ -/

private lemma sum_map_sub_le_mul_multisetCountMem (M : Multiset ℝ) {F G : ℝ → ℝ} {C δ : ℝ}
    (hsuppM : ∀ θ ∈ M, θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi))
    (hzero : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      θ ∉ Set.Icc (2 * Real.pi - δ) (2 * Real.pi) → F θ = G θ)
    (hbdd : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), |F θ - G θ| ≤ C) :
    |(M.map F).sum - (M.map G).sum| ≤
      C * (multisetCountMem M (Set.Icc (2 * Real.pi - δ) (2 * Real.pi)) : ℝ) := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons θ s ih =>
    have hθ_mem : θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := hsuppM θ (Multiset.mem_cons_self θ s)
    have hs_mem : ∀ x ∈ s, x ∈ Set.Icc (0 : ℝ) (2 * Real.pi) :=
      fun x hx ↦ hsuppM x (Multiset.mem_cons_of_mem hx)
    have ih' := ih hs_mem
    simp only [Multiset.map_cons, Multiset.sum_cons]
    rw [show F θ + (s.map F).sum - (G θ + (s.map G).sum) =
      (F θ - G θ) + ((s.map F).sum - (s.map G).sum) by ring]
    by_cases hθ_end : θ ∈ Set.Icc (2 * Real.pi - δ) (2 * Real.pi)
    · rw [multisetCountMem_cons_of_mem s hθ_end, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
      linarith [abs_add_le (F θ - G θ) ((s.map F).sum - (s.map G).sum), hbdd θ hθ_mem]
    · rw [multisetCountMem_cons_of_notMem s hθ_end, hzero θ hθ_mem hθ_end, sub_self, zero_add]
      exact ih'

/-- If $(A_i)$ is a family of nonempty finite multisets supported in $[0, 2\pi]$ satisfying Weyl's
exponential-sum hypothesis along $l$, then for every function `f : ℝ → ℝ` continuous on
$[0, 2\pi]$ (without assuming $f(0) = f(2\pi)$), the empirical average
$|A_i|^{-1} \sum_{\theta \in A_i} f(\theta)$ converges along $l$ to the normalized Lebesgue
integral $(2\pi)^{-1} \int_0^{2\pi} f(\theta)\,d\theta$. -/
theorem tendsto_multisetAvg_continuousOn_of_tendsto_multisetExpAvg {ι : Type*} {l : Filter ι}
    {A : ι → Multiset ℝ}
    (hne : ∀ i, A i ≠ 0)
    (hsupp : ∀ i θ, θ ∈ A i → θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi))
    (hweyl : ∀ n : ℤ, n ≠ 0 → Filter.Tendsto (fun i ↦ multisetExpAvg (A i) n) l (nhds 0))
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 (2 * Real.pi))) :
    Filter.Tendsto (fun i ↦ ((A i).map f).sum / ((A i).card : ℝ)) l
      (nhds ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ)) := by
  let F : ℝ → ℝ :=
    Set.IccExtend Real.two_pi_pos.le (Set.domRestrict (Set.Icc (0 : ℝ) (2 * Real.pi)) f)
  have hF_cont : Continuous F :=
    (continuousOn_iff_continuous_domRestrict.mp hf).Icc_extend'
  have hF_eq (θ : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi)) : F θ = f θ :=
    Set.IccExtend_of_mem Real.two_pi_pos.le (Set.domRestrict (Set.Icc (0 : ℝ) (2 * Real.pi)) f) hθ
  have hF_avg (i : ι) : ((A i).map F).sum / ((A i).card : ℝ) =
      ((A i).map f).sum / ((A i).card : ℝ) := by
    congr 2
    exact Multiset.map_congr rfl fun θ hθ ↦ hF_eq θ (hsupp i θ hθ)
  have hF_int : (∫ θ in (0 : ℝ)..(2 * Real.pi), F θ) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ := by
    refine intervalIntegral.integral_congr ?_
    rw [Set.uIcc_of_le Real.two_pi_pos.le]
    exact fun θ hθ ↦ hF_eq θ hθ
  simp_rw [← hF_avg, ← hF_int]
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hF_cont.continuousOn
  set B : ℝ := max M₀ 1
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
  have hFB (θ : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi)) : |F θ| ≤ B :=
    (Real.norm_eq_abs (F θ) ▸ hM₀ θ hθ).trans (le_max_left M₀ 1)
  rw [Metric.tendsto_nhds]
  intro ε hε
  set δ : ℝ := min Real.pi (Real.pi * ε / (8 * B))
  have hδ : 0 < δ := lt_min Real.pi_pos (by positivity)
  have hδ_pi : δ ≤ Real.pi := min_le_left Real.pi (Real.pi * ε / (8 * B))
  have hδ_eps : 2 * B * (δ / (2 * Real.pi)) ≤ ε / 8 := by
    have hle : δ ≤ Real.pi * ε / (8 * B) := min_le_right Real.pi (Real.pi * ε / (8 * B))
    calc
      2 * B * (δ / (2 * Real.pi)) = B * δ / Real.pi := by
        have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_pos.ne'
        field_simp
      _ ≤ B * (Real.pi * ε / (8 * B)) / Real.pi := by gcongr
      _ = ε / 8 := by
        have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_pos.ne'
        have hB0 : B ≠ 0 := hB.ne'
        field_simp
  let G : ℝ → ℝ := fun θ ↦
    F θ + (F 0 - F (2 * Real.pi)) * min 1 (max 0 ((θ - (2 * Real.pi - δ)) / δ))
  have hG_cont : Continuous G := by
    unfold G
    fun_prop
  have hG_per : G 0 = G (2 * Real.pi) := by
    have h0 : (0 - (2 * Real.pi - δ)) / δ ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
    have h2pi : ((2 * Real.pi) - (2 * Real.pi - δ)) / δ = 1 := by
      rw [sub_sub_cancel, div_self hδ.ne']
    simp only [G, max_eq_left h0, min_eq_right zero_le_one, mul_zero, add_zero, h2pi,
      max_eq_right zero_le_one, min_self, mul_one, add_sub_cancel]
  have hFG_zero (θ : ℝ) (_ : θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi))
      (hnot : θ ∉ Set.Icc (2 * Real.pi - δ) (2 * Real.pi)) : F θ = G θ := by
    have hlt : θ < 2 * Real.pi - δ := by
      by_contra hge
      exact hnot ⟨not_lt.mp hge, ‹θ ∈ Set.Icc 0 (2 * Real.pi)›.2⟩
    have hnp : (θ - (2 * Real.pi - δ)) / δ ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
    simp [G, max_eq_left hnp]
  have hFG_bdd (θ : ℝ) : |F θ - G θ| ≤ 2 * B := by
    have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := ⟨le_rfl, Real.two_pi_pos.le⟩
    have h2_mem : (2 * Real.pi : ℝ) ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := ⟨Real.two_pi_pos.le, le_rfl⟩
    have hdiff : |F 0 - F (2 * Real.pi)| ≤ 2 * B :=
      (abs_sub _ _).trans (by linarith [hFB 0 h0_mem, hFB (2 * Real.pi) h2_mem])
    have hramp_nn : 0 ≤ min 1 (max 0 ((θ - (2 * Real.pi - δ)) / δ)) :=
      le_min zero_le_one (le_max_left 0 _)
    have hramp_le : min 1 (max 0 ((θ - (2 * Real.pi - δ)) / δ)) ≤ 1 := min_le_left 1 _
    calc
      |F θ - G θ| = |F 0 - F (2 * Real.pi)| * min 1 (max 0 ((θ - (2 * Real.pi - δ)) / δ)) := by
        simp only [G, sub_add_cancel_left, abs_neg, abs_mul, abs_of_nonneg hramp_nn]
      _ ≤ (2 * B) * 1 := mul_le_mul hdiff hramp_le hramp_nn (by positivity)
      _ = 2 * B := mul_one _
  have hG_lim := (Metric.tendsto_nhds.mp
    (tendsto_periodicOnIcc_of_tendsto_multisetExpAvg hne hsupp hweyl
      hG_cont.continuousOn hG_per)) (ε / 4) (by positivity)
  have hprop_lim := (Metric.tendsto_nhds.mp
    (tendsto_multisetProportion_Icc_of_tendsto_multisetExpAvg hne hsupp hweyl
      (by linarith : 0 ≤ 2 * Real.pi - δ) (by linarith : 2 * Real.pi - δ ≤ 2 * Real.pi) le_rfl))
    (ε / (8 * B)) (by positivity)
  have hint_diff : |(2 * Real.pi)⁻¹ * (∫ θ in (0 : ℝ)..(2 * Real.pi), F θ) -
      (2 * Real.pi)⁻¹ * (∫ θ in (0 : ℝ)..(2 * Real.pi), G θ)| ≤ ε / 8 := by
    have hsub_int : Continuous fun θ : ℝ ↦ F θ - G θ := hF_cont.sub hG_cont
    rw [← mul_sub, ← intervalIntegral.integral_sub
      (hF_cont.intervalIntegrable _ _) (hG_cont.intervalIntegrable _ _),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hsub_int.intervalIntegrable 0 (2 * Real.pi - δ))
        (hsub_int.intervalIntegrable (2 * Real.pi - δ) (2 * Real.pi))]
    have hI₁ : (∫ θ in (0 : ℝ)..(2 * Real.pi - δ), (F θ - G θ)) = 0 := by
      refine (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) ?_).trans (by simp)
      rw [Set.uIcc_of_le (by linarith)]
      intro θ hθ
      have hle : (θ - (2 * Real.pi - δ)) / δ ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith [hθ.2]) hδ.le
      simp [G, max_eq_left hle]
    rw [hI₁, zero_add, abs_mul, abs_of_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)]
    have hI₂ : |∫ θ in (2 * Real.pi - δ)..(2 * Real.pi), (F θ - G θ)| ≤ 2 * B * δ := by
      calc
        |∫ θ in (2 * Real.pi - δ)..(2 * Real.pi), (F θ - G θ)|
          ≤ ∫ θ in (2 * Real.pi - δ)..(2 * Real.pi), |F θ - G θ| :=
            intervalIntegral.abs_integral_le_integral_abs (by linarith)
        _ ≤ ∫ _ in (2 * Real.pi - δ)..(2 * Real.pi), (2 * B) :=
            intervalIntegral.integral_mono_on (by linarith)
              (hsub_int.abs.intervalIntegrable _ _)
              intervalIntegrable_const fun θ _ ↦ hFG_bdd θ
        _ = 2 * B * δ := by
          simp
          ring
    calc
      (2 * Real.pi)⁻¹ * |∫ θ in (2 * Real.pi - δ)..(2 * Real.pi), (F θ - G θ)|
        ≤ (2 * Real.pi)⁻¹ * (2 * B * δ) :=
          mul_le_mul_of_nonneg_left hI₂ (inv_nonneg.mpr Real.two_pi_pos.le)
      _ = 2 * B * (δ / (2 * Real.pi)) := by ring
      _ ≤ ε / 8 := hδ_eps
  filter_upwards [hG_lim, hprop_lim] with i hiG hiprop
  rw [Real.dist_eq] at hiG hiprop ⊢
  have hprop_upper : multisetProportion (A i) (Set.Icc (2 * Real.pi - δ) (2 * Real.pi)) <
      δ / (2 * Real.pi) + ε / (8 * B) := by
    have hlen : (2 * Real.pi - (2 * Real.pi - δ)) / (2 * Real.pi) = δ / (2 * Real.pi) := by ring
    rw [hlen] at hiprop
    linarith [(abs_lt.mp hiprop).2]
  have havg_diff : |((A i).map F).sum / ((A i).card : ℝ) -
      ((A i).map G).sum / ((A i).card : ℝ)| < 3 * ε / 8 := by
    rw [← sub_div, abs_div, Nat.abs_cast]
    have hsum_le := sum_map_sub_le_mul_multisetCountMem (A i)
      (hsupp i) hFG_zero (fun θ _ ↦ hFG_bdd θ)
    calc
      |((A i).map F).sum - ((A i).map G).sum| / ((A i).card : ℝ)
        ≤ (2 * B * (multisetCountMem (A i) (Set.Icc (2 * Real.pi - δ) (2 * Real.pi)) : ℝ)) /
            ((A i).card : ℝ) := by gcongr
      _ = 2 * B * multisetProportion (A i) (Set.Icc (2 * Real.pi - δ) (2 * Real.pi)) := by
        rw [multisetProportion_def, mul_div_assoc]
      _ < 2 * B * (δ / (2 * Real.pi) + ε / (8 * B)) :=
        mul_lt_mul_of_pos_left hprop_upper (by positivity)
      _ = 2 * B * (δ / (2 * Real.pi)) + ε / 4 := by
        have hB0 : B ≠ 0 := hB.ne'
        field_simp
        ring
      _ ≤ ε / 8 + ε / 4 := by linarith
      _ = 3 * ε / 8 := by ring
  let IF : ℝ := (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), F θ
  let IG : ℝ := (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), G θ
  let AF : ℝ := ((A i).map F).sum / ((A i).card : ℝ)
  let AG : ℝ := ((A i).map G).sum / ((A i).card : ℝ)
  change |IF - IG| ≤ ε / 8 at hint_diff
  change |AG - IG| < ε / 4 at hiG
  change |AF - AG| < 3 * ε / 8 at havg_diff
  change |AF - IF| < ε
  have htri : |AF - IF| ≤ |AF - AG| + |AG - IG| + |IG - IF| := by
    have hsplit : AF - IF = (AF - AG) + (AG - IG) + (IG - IF) := by ring
    rw [hsplit]
    linarith [abs_add_le ((AF - AG) + (AG - IG)) (IG - IF), abs_add_le (AF - AG) (AG - IG)]
  rw [abs_sub_comm IG IF] at htri
  linarith

/-- Bundled continuous-map form of `tendsto_multisetAvg_continuousOn_of_tendsto_multisetExpAvg`:
for every continuous function `f : C(Set.Icc (0 : ℝ) (2 * Real.pi), ℝ)` on $[0, 2\pi]$, the
empirical average of `f` along $(A_i)$ converges to $(2\pi)^{-1} \int_0^{2\pi} f(\theta)\,d\theta$
along $l$. -/
theorem tendsto_multisetAvg_continuous_of_tendsto_multisetExpAvg {ι : Type*} {l : Filter ι}
    {A : ι → Multiset ℝ}
    (hne : ∀ i, A i ≠ 0)
    (hsupp : ∀ i θ, θ ∈ A i → θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi))
    (hweyl : ∀ n : ℤ, n ≠ 0 → Filter.Tendsto (fun i ↦ multisetExpAvg (A i) n) l (nhds 0))
    (f : C(Set.Icc (0 : ℝ) (2 * Real.pi), ℝ)) :
    Filter.Tendsto
      (fun i ↦ ((A i).map (Set.IccExtend Real.two_pi_pos.le f)).sum / ((A i).card : ℝ)) l
      (nhds ((2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), Set.IccExtend Real.two_pi_pos.le f θ)) :=
  tendsto_multisetAvg_continuousOn_of_tendsto_multisetExpAvg hne hsupp hweyl
    f.continuous.Icc_extend'.continuousOn

end Papers.arxiv_2606_28085
