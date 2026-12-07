module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pravesh K. Kothari, Andrew D. Lin, "An
   Approximate Cauchy-Schwarz Inequality and Improved Bounds for Sherali-Adams Refutation of
   Semirandom CSPs", arXiv:2608.18048v1, https://arxiv.org/abs/2608.18048. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import Papers.arxiv_2608_18048.FunctionalEntropy
public import Mathlib.Data.Finset.Update
public import Mathlib.Logic.Function.DependsOn
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.MeasureTheory.Integral.Entropy
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Read-$k$ Chernoff Bounds and Rademacher Anti-Concentration

This module formalizes under standard Lean axioms the probabilistic concentration and
anti-concentration tools underlying random and semirandom $k$-XOR Sherali–Adams refutations:
projected functional entropy supermodularity (`coordCondExpect`,
`sum_entropy_coordCondExpect_le_mul`), the Gavinsky–Lovett–Saks–Srinivasan read-$k$ Chernoff
inequality (`IsReadKFamily`, `IsReadKOnProbSpace`, `readK_chernoff_sum_le_of_mean_ge_onProbSpace`),
disjoint-block independence (`iIndepFun_block_comp`), Rademacher anti-concentration
(`measureReal_rademacher_pair_mul_add_eq_le_half`), conditional non-vanishing Chernoff
(`measureReal_card_rademacher_add_ne_zero_le`), and centered sub-Gaussian Hoeffding bounds
(`measureReal_abs_sum_gt_four_mul_sqrt_le_inv_pow`).

## Main declarations

* `Papers.arxiv_2608_18048.coordCondExpect`,
  `Papers.arxiv_2608_18048.sum_entropy_coordCondExpect_le_mul`
* `Papers.arxiv_2608_18048.IsReadKFamily`, `Papers.arxiv_2608_18048.IsReadKOnProbSpace`,
  `Papers.arxiv_2608_18048.readK_chernoff_sum_le_of_mean_ge_onProbSpace`
* `Papers.arxiv_2608_18048.iIndepFun_block_comp`,
  `Papers.arxiv_2608_18048.measureReal_rademacher_pair_mul_add_eq_le_half`,
  `Papers.arxiv_2608_18048.measureReal_card_rademacher_add_ne_zero_le`,
  `Papers.arxiv_2608_18048.measureReal_abs_sum_gt_four_mul_sqrt_le_inv_pow`

## Source correspondence

* `main.tex` (`arXiv:2608.18048v1`), Fact A.4 (lines 747–754), Remark 4.6 (lines 524–526),
  Proposition A.2 (lines 703–717), and Lemma 4.13 (lines 755–763).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2608_18048

/-! ### Supermodularity of projected functional entropy on product spaces -/

section ProjectedEntropy

private lemma fin_sum_prefix_sub_set {S : Type*} [DecidableEq S] (f : Finset S → ℝ) {n : ℕ}
    (e : Fin n → S) : f (Finset.univ.image e) - f ∅ = ∑ r : Fin n,
      (f ((Finset.univ.filter (· ≤ r)).image e) - f ((Finset.univ.filter (· < r)).image e)) := by
  have hrange : ∀ m : ℕ, m ≤ n → f ((Finset.univ.filter (fun r : Fin n ↦ r.val < m)).image e) -
      f ∅ = ∑ r : Fin n with r.val < m, (f ((Finset.univ.filter (· ≤ r)).image e) -
        f ((Finset.univ.filter (· < r)).image e)) := by
    intro m hm; induction m with
    | zero => simp
    | succ m ih =>
      let r₀ : Fin n := ⟨m, hm⟩
      have hfilt : Finset.univ.filter (fun r : Fin n ↦ r.val < m + 1) =
          insert r₀ (Finset.univ.filter (fun r : Fin n ↦ r.val < m)) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, r₀]; omega
      have hlt_eq : Finset.univ.filter (fun r : Fin n ↦ r.val < m) =
          Finset.univ.filter (· < r₀) := by ext r; simp [Fin.lt_def, r₀]
      have hle_eq : insert r₀ (Finset.univ.filter (· < r₀)) =
          Finset.univ.filter (· ≤ r₀) := by ext r; simp [le_iff_eq_or_lt]
      rw [hfilt, Finset.image_insert, Finset.sum_insert (by simp [r₀] :
        r₀ ∉ Finset.univ.filter (fun r : Fin n ↦ r.val < m)), ← ih (Nat.le_of_lt hm),
        hlt_eq, ← Finset.image_insert, hle_eq]; linarith
  simpa [show Finset.univ.filter (fun r : Fin n ↦ r.val < n) = Finset.univ by ext r; simp]
    using hrange n le_rfl

section MarginalHelpers
variable {S : Type*} [DecidableEq S] {α : S → Type*} [∀ s, MeasurableSpace (α s)]
  (μ : ∀ s, Measure (α s))

private def marginalReal (B : Finset S) (g : (∀ s, α s) → ℝ) (x : ∀ s, α s) : ℝ :=
  ∫ y : ∀ s : ↥B, α s, g (Function.updateFinset x B y) ∂Measure.pi fun s : ↥B ↦ μ s

private lemma marginalReal_nonneg (B : Finset S) {g : (∀ s, α s) → ℝ} (hg0 : ∀ x, 0 ≤ g x)
    (x : ∀ s, α s) : 0 ≤ marginalReal μ B g x :=
  integral_nonneg fun y ↦ hg0 (Function.updateFinset x B y)

private lemma marginalReal_singleton (s : S) (g : (∀ t, α t) → ℝ) (x : ∀ t, α t) :
    marginalReal μ {s} g x = ∫ v : α s, g (Function.update x s v) ∂μ s := by
  let U := ↥({s} : Finset S)
  let e : α (default : U) ≃ᵐ (∀ j : U, α j) := (MeasurableEquiv.piUnique fun j : U ↦ α j).symm
  rw [marginalReal, ← ((measurePreserving_piUnique fun j : U ↦ μ j).symm _).integral_comp'
    (f := e) (fun y ↦ g (Function.updateFinset x {s} y))]
  refine integral_congr_ae (Eventually.of_forall fun v ↦ congrArg g ?_); ext t; by_cases hts : t = s
  · subst hts; simp only [Function.updateFinset_def, Finset.mem_singleton, dite_true,
      Function.update_self]; exact (MeasurableEquiv.piUnique fun j : U ↦ α j).apply_symm_apply v
  · simp [hts, Function.updateFinset_def]

variable [∀ s, IsProbabilityMeasure (μ s)]

private lemma measurable_marginalReal (B : Finset S) {g : (∀ s, α s) → ℝ} (hg : Measurable g) :
    Measurable (marginalReal μ B g) :=
  (hg.comp measurable_updateFinset').stronglyMeasurable.integral_prod_right'.measurable

private lemma marginalReal_le (B : Finset S) {g : (∀ s, α s) → ℝ} {M : ℝ} (hg : Measurable g)
    (hg0 : ∀ x, 0 ≤ g x) (hgM : ∀ x, g x ≤ M) (x : ∀ s, α s) : marginalReal μ B g x ≤ M :=
  (integral_mono (integrable_of_nonneg_le (hg.comp (measurable_updateFinset (x := x)))
    (fun _ ↦ hg0 _) (fun _ ↦ hgM _)) (integrable_const M) fun _ ↦ hgM _).trans_eq (by simp)

private lemma marginalReal_empty (g : (∀ s, α s) → ℝ) (x : ∀ s, α s) :
    marginalReal μ ∅ g x = g x := by simp [marginalReal]

private lemma marginalReal_univ [Fintype S] (g : (∀ s, α s) → ℝ) (x : ∀ s, α s) :
    marginalReal μ Finset.univ g x = ∫ z, g z ∂Measure.pi μ := by
  let e : ↥(Finset.univ : Finset S) ≃ S := Equiv.subtypeUnivEquiv Finset.mem_univ
  rw [marginalReal, show (fun y : ∀ s : ↥(Finset.univ : Finset S), α s ↦
    g (Function.updateFinset x .univ y)) = fun y ↦ g (MeasurableEquiv.piCongrLeft α e y) from
    funext fun y ↦ congrArg g <| funext fun s ↦ by
      rw [Function.updateFinset_univ_apply]
      exact (MeasurableEquiv.piCongrLeft_apply_apply e y ⟨s, Finset.mem_univ s⟩).symm]
  exact (measurePreserving_piCongrLeft μ e).integral_comp' (f := MeasurableEquiv.piCongrLeft α e) g

private lemma marginalReal_union {B₁ B₂ : Finset S} (hdisj : Disjoint B₁ B₂)
    {g : (∀ s, α s) → ℝ} {M : ℝ} (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x)
    (hgM : ∀ x, g x ≤ M) (x : ∀ s, α s) :
    marginalReal μ (B₁ ∪ B₂) g x = marginalReal μ B₁ (marginalReal μ B₂ g) x := by
  let e := MeasurableEquiv.piFinsetUnion α hdisj
  have hint : Integrable
      (fun p : (∀ s : ↥B₁, α s) × (∀ s : ↥B₂, α s) ↦ g (Function.updateFinset x (B₁ ∪ B₂) (e p)))
      ((Measure.pi fun s : ↥B₁ ↦ μ s).prod (Measure.pi fun s : ↥B₂ ↦ μ s)) :=
    integrable_of_nonneg_le (hg.comp (measurable_updateFinset.comp e.measurable))
      (fun _ ↦ hg0 _) (fun _ ↦ hgM _)
  rw [marginalReal, ← (measurePreserving_piFinsetUnion hdisj μ).integral_comp' (f := e)
    (fun w ↦ g (Function.updateFinset x (B₁ ∪ B₂) w)), integral_prod _ hint]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ integral_congr_ae
    (Eventually.of_forall fun _ ↦ congrArg g (Function.updateFinset_updateFinset hdisj).symm))

private lemma marginalReal_idem (B : Finset S) (g : (∀ s, α s) → ℝ) (x : ∀ s, α s) :
    marginalReal μ B (marginalReal μ B g) x = marginalReal μ B g x := by
  rw [marginalReal, show (fun y : ∀ s : ↥B, α s ↦ marginalReal μ B g (Function.updateFinset x B y))
    = fun _ ↦ marginalReal μ B g x from funext fun y ↦ integral_congr_ae
      (Eventually.of_forall fun z ↦ congrArg g <| funext fun s ↦ by
        by_cases hs : s ∈ B <;> simp [Function.updateFinset_def, hs]),
    integral_const, probReal_univ, smul_eq_mul, one_mul]

private lemma integral_marginalReal_eq [Fintype S] (B : Finset S) {g : (∀ s, α s) → ℝ} {M : ℝ}
    (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x) (hgM : ∀ x, g x ≤ M) :
    ∫ x, marginalReal μ B g x ∂Measure.pi μ = ∫ x, g x ∂Measure.pi μ := by
  obtain ⟨x₀⟩ : Nonempty (∀ s, α s) := Classical.nonempty_pi.mpr fun s ↦ by
    by_contra hempty; rw [not_nonempty_iff] at hempty
    have h1 : μ s Set.univ = 1 := measure_univ
    rw [Set.eq_empty_of_isEmpty (Set.univ : Set (α s)), measure_empty] at h1; exact zero_ne_one h1
  have huniv : Bᶜ ∪ B = (Finset.univ : Finset S) := by ext s; simp
  rw [← marginalReal_univ μ (marginalReal μ B g) x₀, ← huniv, marginalReal_union μ
    disjoint_compl_left (measurable_marginalReal μ B hg) (marginalReal_nonneg μ B hg0)
    (marginalReal_le μ B hg hg0 hgM) x₀, funext (marginalReal_idem μ B g),
    ← marginalReal_union μ disjoint_compl_left hg hg0 hgM x₀, huniv, marginalReal_univ μ g x₀]

private lemma entropy_sub_entropy_marginalReal_singleton [Fintype S] (s : S)
    {k : (∀ t, α t) → ℝ} {M : ℝ} (hk : Measurable k) (hk0 : ∀ x, 0 ≤ k x) (hkM : ∀ x, k x ≤ M) :
    (Measure.pi μ).entropy k - (Measure.pi μ).entropy (marginalReal μ {s} k) =
      ∫ x, (μ s).entropy (fun v ↦ k (Function.update x s v)) ∂Measure.pi μ := by
  set ks := marginalReal μ {s} k
  have hklog_int := integrable_mul_log_of_nonneg_le (P := Measure.pi μ) hk hk0 hkM
  have hkslog_int := integrable_mul_log_of_nonneg_le (P := Measure.pi μ)
    (measurable_marginalReal μ {s} hk) (marginalReal_nonneg μ {s} hk0)
    (marginalReal_le μ {s} hk hk0 hkM)
  have hslice_int : Integrable (fun x ↦ ∫ v, k (Function.update x s v) *
      Real.log (k (Function.update x s v)) ∂μ s) (Measure.pi μ) :=
    ((TauCeti.measurePreserving_update_prod_pi μ s).integrable_comp_of_integrable
      hklog_int).integral_prod_left
  rw [Measure.entropy_def, Measure.entropy_def, integral_marginalReal_eq μ {s} hk hk0 hkM,
    (TauCeti.integral_integral_update_pi μ s hklog_int).symm]
  have hdiff : (∫ x, (∫ v, k (Function.update x s v) * Real.log (k (Function.update x s v)) ∂μ s)
        ∂Measure.pi μ) - (∫ x, ks x * Real.log (ks x) ∂Measure.pi μ) =
      ∫ x, (μ s).entropy (fun v ↦ k (Function.update x s v)) ∂Measure.pi μ := by
    rw [← integral_sub hslice_int hkslog_int]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only [Pi.sub_apply, ks]; rw [marginalReal_singleton μ s k x, Measure.entropy_def])
  linarith

end MarginalHelpers

variable {S : Type*} [Fintype S] [DecidableEq S] {α : S → Type*} [∀ s, MeasurableSpace (α s)]
  (μ : ∀ s, Measure (α s))

/-- Conditional expectation of an observable `g : (∀ s : S, α s) → ℝ` given the coordinates in
`A : Finset S` under the product measure `Measure.pi μ`, defined by integrating out `Aᶜ`. -/
def coordCondExpect (A : Finset S) (g : (∀ s, α s) → ℝ) (x : ∀ s, α s) : ℝ :=
  ∫ y : ∀ s : ↥Aᶜ, α s, g (Function.updateFinset x Aᶜ y) ∂Measure.pi fun s : ↥Aᶜ ↦ μ s

/-- Function-level unfolding of `coordCondExpect`. -/
theorem coordCondExpect_def (A : Finset S) (g : (∀ s, α s) → ℝ) :
    coordCondExpect μ A g = fun x ↦ ∫ y : ∀ s : ↥Aᶜ, α s, g (Function.updateFinset x Aᶜ y)
      ∂Measure.pi fun s : ↥Aᶜ ↦ μ s := by unfold coordCondExpect; rfl

/-- Pointwise evaluation of `coordCondExpect`. -/
theorem coordCondExpect_apply (A : Finset S) (g : (∀ s, α s) → ℝ) (x : ∀ s, α s) :
    coordCondExpect μ A g x =
      ∫ y : ∀ s : ↥Aᶜ, α s, g (Function.updateFinset x Aᶜ y) ∂Measure.pi fun s : ↥Aᶜ ↦ μ s := by
  unfold coordCondExpect; rfl

private lemma coordCondExpect_eq_marginalReal (A : Finset S) (g : (∀ s, α s) → ℝ) :
    coordCondExpect μ A g = marginalReal μ Aᶜ g := rfl

variable [∀ s, IsProbabilityMeasure (μ s)]

/-- Conditioning on `∅` yields the constant expectation `∫ z, g z`. -/
@[simp] theorem coordCondExpect_empty (g : (∀ s, α s) → ℝ) (x : ∀ s, α s) :
    coordCondExpect μ ∅ g x = ∫ z, g z ∂Measure.pi μ := by
  rw [coordCondExpect_eq_marginalReal, Finset.compl_empty]; exact marginalReal_univ μ g x

/-- Conditioning on `Finset.univ` leaves `g` unchanged. -/
@[simp] theorem coordCondExpect_univ (g : (∀ s, α s) → ℝ) (x : ∀ s, α s) :
    coordCondExpect μ Finset.univ g x = g x := by
  rw [coordCondExpect_eq_marginalReal, Finset.compl_univ]; exact marginalReal_empty μ g x

/-- The expectation of `coordCondExpect μ A g` under `Measure.pi μ` equals `∫ x, g x`. -/
theorem integral_coordCondExpect (A : Finset S) {g : (∀ s, α s) → ℝ} {M : ℝ}
    (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x) (hgM : ∀ x, g x ≤ M) :
    ∫ x, coordCondExpect μ A g x ∂Measure.pi μ = ∫ x, g x ∂Measure.pi μ :=
  integral_marginalReal_eq μ Aᶜ hg hg0 hgM

/-- Tower/orthogonality identity: if a `[0, 1]`-valued measurable observable `Y` depends only on
coordinates in `A`, then `∫ (coordCondExpect μ A g) * Y = ∫ g * Y`. -/
theorem integral_coordCondExpect_mul_of_dependsOn (A : Finset S) {g Y : (∀ s, α s) → ℝ} {M : ℝ}
    (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x) (hgM : ∀ x, g x ≤ M)
    (hY : Measurable Y) (hYb : ∀ x, Y x ∈ Set.Icc (0 : ℝ) 1) (hDep : DependsOn Y (A : Set S)) :
    ∫ x, coordCondExpect μ A g x * Y x ∂Measure.pi μ = ∫ x, g x * Y x ∂Measure.pi μ := by
  have hprodM : ∀ x, g x * Y x ≤ max M 0 := fun x ↦
    (mul_le_mul_of_nonneg_left (hYb x).2 (hg0 x)).trans
      ((mul_one _).le.trans ((hgM x).trans (le_max_left M 0)))
  have hpoint : ∀ x, coordCondExpect μ A g x * Y x = marginalReal μ Aᶜ (fun z ↦ g z * Y z) x := by
    intro x; have hY_eq : ∀ y : ∀ s : ↥Aᶜ, α s, Y (Function.updateFinset x Aᶜ y) = Y x := fun y ↦
      hDep fun s hs ↦ by
        simp [Function.updateFinset_def, Finset.notMem_compl.mpr (Finset.mem_coe.mp hs)]
    dsimp only [coordCondExpect, marginalReal]; rw [← integral_mul_const]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by dsimp only; rw [hY_eq y])
  simp_rw [hpoint]
  exact integral_marginalReal_eq μ Aᶜ (hg.mul hY) (fun x ↦ mul_nonneg (hg0 x) (hYb x).1) hprodM

/-- Functional entropy of `coordCondExpect μ ∅ g` vanishes. -/
@[simp] theorem entropy_coordCondExpect_empty (g : (∀ s, α s) → ℝ) :
    (Measure.pi μ).entropy (coordCondExpect μ ∅ g) = 0 := by
  rw [funext (coordCondExpect_empty μ g), entropy_const_prob]

/-- Functional entropy of `coordCondExpect μ Finset.univ g` equals `(Measure.pi μ).entropy g`. -/
@[simp] theorem entropy_coordCondExpect_univ (g : (∀ s, α s) → ℝ) :
    (Measure.pi μ).entropy (coordCondExpect μ Finset.univ g) = (Measure.pi μ).entropy g := by
  rw [funext (coordCondExpect_univ μ g)]

/-- **Supermodularity of projected functional entropy**: for `A ⊆ B` (`A, B : Finset S`) and
`s ∉ B`, adding coordinate `s` to `B` increases the functional entropy of `coordCondExpect` by at
least as much as adding `s` to `A` (and both increments are nonnegative). -/
theorem entropy_coordCondExpect_insert_sub_le {g : (∀ s, α s) → ℝ} {M : ℝ}
    (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x) (hgM : ∀ x, g x ≤ M)
    {A B : Finset S} (hAB : A ⊆ B) {s : S} (hsB : s ∉ B) :
    0 ≤ (Measure.pi μ).entropy (coordCondExpect μ (insert s A) g) -
          (Measure.pi μ).entropy (coordCondExpect μ A g) ∧
      (Measure.pi μ).entropy (coordCondExpect μ (insert s A) g) -
          (Measure.pi μ).entropy (coordCondExpect μ A g) ≤
        (Measure.pi μ).entropy (coordCondExpect μ (insert s B) g) -
          (Measure.pi μ).entropy (coordCondExpect μ B g) := by
  set h := coordCondExpect μ (insert s B) g
  have hh_meas : Measurable h := measurable_marginalReal μ (insert s B)ᶜ hg
  have hh0 : ∀ x, 0 ≤ h x := marginalReal_nonneg μ (insert s B)ᶜ hg0
  have hhM : ∀ x, h x ≤ M := marginalReal_le μ (insert s B)ᶜ hg hg0 hgM
  let D : Finset S := B \ A; have hsD : s ∉ D := fun hmem ↦ hsB (Finset.sdiff_subset hmem)
  have hB_eq : coordCondExpect μ B g = marginalReal μ {s} h := funext fun x ↦ by
    have hset : Bᶜ = {s} ∪ (insert s B)ᶜ := by
      ext t; by_cases hts : t = s <;> [(subst hts; simp [hsB]); simp [hts]]
    rw [coordCondExpect_eq_marginalReal, hset, marginalReal_union μ (by simp) hg hg0 hgM]; rfl
  have hinsA_eq : coordCondExpect μ (insert s A) g = marginalReal μ D h := funext fun x ↦ by
    have hset : (insert s A)ᶜ = D ∪ (insert s B)ᶜ := by
      ext t; simp only [D, Finset.mem_compl, Finset.mem_insert, Finset.mem_union, Finset.mem_sdiff,
        not_or]; refine ⟨fun ⟨hts, htA⟩ ↦ ?_, ?_⟩
      · by_cases htB : t ∈ B <;> [exact Or.inl ⟨htB, htA⟩; exact Or.inr ⟨hts, htB⟩]
      · rintro (⟨htB, htA⟩ | ⟨hts, htB⟩)
        · exact ⟨fun hts ↦ hsB (hts ▸ htB), htA⟩
        · exact ⟨hts, fun htA ↦ htB (hAB htA)⟩
    have hdisj : Disjoint D (insert s B)ᶜ :=
      Finset.disjoint_left.mpr fun t htD ↦ by simp [Finset.sdiff_subset htD]
    rw [coordCondExpect_eq_marginalReal, hset, marginalReal_union μ hdisj hg hg0 hgM]; rfl
  have hA_eq : coordCondExpect μ A g = marginalReal μ {s} (marginalReal μ D h) := funext fun x ↦ by
    have hsA : s ∉ A := fun hmem ↦ hsB (hAB hmem)
    have hset : Aᶜ = {s} ∪ (insert s A)ᶜ := by
      ext t; by_cases hts : t = s <;> [(subst hts; simp [hsA]); simp [hts]]
    rw [coordCondExpect_eq_marginalReal, hset, marginalReal_union μ (by simp) hg hg0 hgM,
      ← coordCondExpect_eq_marginalReal, hinsA_eq]
  set k := marginalReal μ D h; have hk_meas : Measurable k := measurable_marginalReal μ D hh_meas
  have hk0 : ∀ x, 0 ≤ k x := marginalReal_nonneg μ D hh0
  have hkM : ∀ x, k x ≤ M := marginalReal_le μ D hh_meas hh0 hhM
  rw [hinsA_eq, hA_eq, hB_eq, entropy_sub_entropy_marginalReal_singleton μ s hk_meas hk0 hkM,
    entropy_sub_entropy_marginalReal_singleton μ s hh_meas hh0 hhM]
  refine ⟨integral_nonneg fun x ↦ entropy_nonneg_prob (Eventually.of_forall fun _ ↦ hk0 _)
    (integrable_of_nonneg_le (hk_meas.comp (measurable_update x)) (fun _ ↦ hk0 _) (fun _ ↦ hkM _))
    (integrable_mul_log_of_nonneg_le (hk_meas.comp (measurable_update x))
      (fun _ ↦ hk0 _) (fun _ ↦ hkM _)), ?_⟩
  let entH : (∀ t, α t) → ℝ := fun x ↦ (μ s).entropy (fun v ↦ h (Function.update x s v))
  have hentH_meas : Measurable entH := by
    have hp : Measurable (fun p : (∀ t, α t) × α s ↦ h (Function.update p.1 s p.2)) :=
      hh_meas.comp measurable_update'
    rw [show entH = fun x ↦ (∫ v, h (Function.update x s v) *
        Real.log (h (Function.update x s v)) ∂μ s) - (∫ v, h (Function.update x s v) ∂μ s) *
        Real.log (∫ v, h (Function.update x s v) ∂μ s) from funext fun _ ↦ Measure.entropy_def _ _]
    exact ((Real.continuous_mul_log.measurable.comp hp).stronglyMeasurable.integral_prod_right'
      (ν := μ s).measurable).sub (Real.continuous_mul_log.measurable.comp
      (hp.stronglyMeasurable.integral_prod_right' (ν := μ s).measurable))
  have hentH0 : ∀ x, 0 ≤ entH x := fun x ↦
    entropy_nonneg_prob (Eventually.of_forall fun _ ↦ hh0 _)
      (integrable_of_nonneg_le (hh_meas.comp (measurable_update x)) (fun _ ↦ hh0 _) (fun _ ↦ hhM _))
      (integrable_mul_log_of_nonneg_le (hh_meas.comp (measurable_update x))
        (fun _ ↦ hh0 _) (fun _ ↦ hhM _))
  let C := 1 + max M 0 * |Real.log (max M 1)|
  have hentHM : ∀ x, entH x ≤ C + C := fun x ↦ by
    have hhv : Measurable (fun v ↦ h (Function.update x s v)) := hh_meas.comp (measurable_update x)
    have hb1 : ∫ v, h (Function.update x s v) * Real.log (h (Function.update x s v)) ∂μ s ≤ C :=
      (integral_mono (integrable_mul_log_of_nonneg_le hhv (fun _ ↦ hh0 _) (fun _ ↦ hhM _))
        (integrable_const C) fun _ ↦ (le_abs_self _).trans
          (abs_mul_log_le_of_nonneg_le (hh0 _) (hhM _))).trans_eq (by simp)
    have hm_le : ∫ v, h (Function.update x s v) ∂μ s ≤ M :=
      (integral_mono (integrable_of_nonneg_le hhv (fun _ ↦ hh0 _) (fun _ ↦ hhM _))
        (integrable_const M) fun _ ↦ hhM _).trans_eq (by simp)
    have hb2 : |(∫ v, h (Function.update x s v) ∂μ s) *
        Real.log (∫ v, h (Function.update x s v) ∂μ s)| ≤ C :=
      abs_mul_log_le_of_nonneg_le (integral_nonneg fun _ ↦ hh0 _) hm_le
    dsimp only [entH]; rw [Measure.entropy_def]; linarith [neg_abs_le
      ((∫ v, h (Function.update x s v) ∂μ s) * Real.log (∫ v, h (Function.update x s v) ∂μ s))]
  rw [← integral_marginalReal_eq μ D hentH_meas hentH0 hentHM]; refine integral_mono
    (integrable_entropy_update_pi_of_bdd μ hk_meas hk0 hkM s)
    (integrable_of_nonneg_le (measurable_marginalReal μ D hentH_meas)
      (marginalReal_nonneg μ D hentH0) (marginalReal_le μ D hentH_meas hentH0 hentHM)) fun x ↦ ?_
  let F : α s × (∀ d : ↥D, α d) → ℝ :=
    fun p ↦ h (Function.update (Function.updateFinset x D p.2) s p.1)
  have hF_meas : Measurable F := hh_meas.comp (measurable_update'.comp
    ((measurable_updateFinset (x := x)).comp measurable_snd |>.prodMk measurable_fst))
  rw [show (fun v ↦ k (Function.update x s v)) =
      fun v ↦ ∫ u : ∀ d : ↥D, α d, F (v, u) ∂Measure.pi fun d : ↥D ↦ μ d from funext fun v ↦
    integral_congr_ae (Eventually.of_forall fun u ↦ congrArg h <| funext fun t ↦ by
      by_cases hts : t = s
      · subst hts; simp [Function.updateFinset_def, hsD]
      · by_cases htD : t ∈ D <;> simp [Function.updateFinset_def, htD, hts])]
  exact entropy_integral_prod_le_of_bdd hF_meas (fun _ ↦ hh0 _) (fun _ ↦ hhM _)

/-- Coordinate monotonicity of projected functional entropy under subset inclusion `A ⊆ B`. -/
theorem entropy_coordCondExpect_mono {g : (∀ s, α s) → ℝ} {M : ℝ}
    (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x) (hgM : ∀ x, g x ≤ M) {A B : Finset S} (hAB : A ⊆ B) :
    (Measure.pi μ).entropy (coordCondExpect μ A g) ≤
      (Measure.pi μ).entropy (coordCondExpect μ B g) := by
  have hD : ∀ D : Finset S, Disjoint A D → (Measure.pi μ).entropy (coordCondExpect μ A g) ≤
      (Measure.pi μ).entropy (coordCondExpect μ (A ∪ D) g) := fun D hdisj ↦ by
    induction D using Finset.induction_on with
    | empty => simp
    | insert s D hsD ih =>
      have hsAD : s ∉ A ∪ D := fun hm ↦ (Finset.mem_union.mp hm).elim
        (fun hA ↦ Finset.disjoint_left.mp hdisj hA (Finset.mem_insert_self s D)) hsD
      have hstep := (entropy_coordCondExpect_insert_sub_le μ hg hg0 hgM Finset.Subset.rfl hsAD).1
      have hih := ih (Finset.disjoint_of_subset_right (Finset.subset_insert s D) hdisj)
      rw [Finset.union_insert]; linarith
  simpa [Finset.union_sdiff_of_subset hAB] using hD (B \ A) disjoint_sdiff_self_right

/-- **Supermodular Shearer inequality for projected functional entropy**: if every coordinate
`s : S` belongs to at most `K` subsets `T i` (`i ∈ J`), then the sum of projected functional
entropies `(Measure.pi μ).entropy (coordCondExpect μ (T i) g)` is at most
`K * (Measure.pi μ).entropy g`. -/
theorem sum_entropy_coordCondExpect_le_mul {ι : Type*} {g : (∀ s, α s) → ℝ} {M K : ℝ}
    (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x) (hgM : ∀ x, g x ≤ M) (J : Finset ι)
    (T : ι → Finset S) (hcov : ∀ s : S, ((J.filter fun i ↦ s ∈ T i).card : ℝ) ≤ K) :
    ∑ i ∈ J, (Measure.pi μ).entropy (coordCondExpect μ (T i) g) ≤
      K * (Measure.pi μ).entropy g := by
  let f : Finset S → ℝ := fun A ↦ (Measure.pi μ).entropy (coordCondExpect μ A g)
  have hf0 : f ∅ = 0 := entropy_coordCondExpect_empty μ g
  have hfuniv : f Finset.univ = (Measure.pi μ).entropy g := entropy_coordCondExpect_univ μ g
  let n := Fintype.card S; let e : Fin n ≃ S := (Fintype.equivFin S).symm
  let P : Fin n → Finset S := fun r ↦ (Finset.univ.filter (· ≤ r)).image e
  let Q : Fin n → Finset S := fun r ↦ (Finset.univ.filter (· < r)).image e
  have hPQ : ∀ r : Fin n, P r = insert (e r) (Q r) := fun r ↦ by
    dsimp only [P, Q]; rw [show Finset.univ.filter (· ≤ r) = insert r (Finset.univ.filter (· < r))
      by ext j; simp [le_iff_eq_or_lt], Finset.image_insert]
  have hnotQ : ∀ r : Fin n, e r ∉ Q r := fun r ↦ by simp [Q, e.injective.eq_iff]
  have himg_univ : Finset.univ.image (e : Fin n → S) = Finset.univ := by ext s; simp
  have hstep_nn : ∀ r : Fin n, 0 ≤ f (P r) - f (Q r) := fun r ↦ by
    rw [hPQ r]
    exact (entropy_coordCondExpect_insert_sub_le μ hg hg0 hgM Finset.Subset.rfl (hnotQ r)).1
  have hU_le : ∀ U : Finset S,
      f U ≤ ∑ r : Fin n, if e r ∈ U then f (P r) - f (Q r) else 0 := fun U ↦ by
    have htele := fin_sum_prefix_sub_set (fun A ↦ f (U ∩ A)) e
    rw [himg_univ, Finset.inter_univ, Finset.inter_empty, hf0, sub_zero] at htele; rw [htele]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    change f (U ∩ P r) - f (U ∩ Q r) ≤ if e r ∈ U then f (P r) - f (Q r) else 0
    by_cases hmem : e r ∈ U
    · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hmem), hPQ r, Finset.inter_insert_of_mem hmem]
      exact (entropy_coordCondExpect_insert_sub_le μ hg hg0 hgM
        Finset.inter_subset_right (hnotQ r)).2
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hmem h), hPQ r,
        Finset.inter_insert_of_notMem hmem, sub_self]
  have htele_univ : f Finset.univ = ∑ r : Fin n, (f (P r) - f (Q r)) := by
    have h := fin_sum_prefix_sub_set f e; rwa [himg_univ, hf0, sub_zero] at h
  calc ∑ i ∈ J, f (T i)
      ≤ ∑ i ∈ J, ∑ r : Fin n, (if e r ∈ T i then f (P r) - f (Q r) else 0) :=
          Finset.sum_le_sum fun i _ ↦ hU_le (T i)
    _ = ∑ r : Fin n, ((J.filter fun i ↦ e r ∈ T i).card : ℝ) * (f (P r) - f (Q r)) := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun r _ ↦ by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ r : Fin n, K * (f (P r) - f (Q r)) :=
          Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_right (hcov (e r)) (hstep_nn r)
    _ = K * (Measure.pi μ).entropy g := by rw [← Finset.mul_sum, ← htele_univ, hfuniv]

end ProjectedEntropy

/-! ### Read-$k$ observable families and the Gavinsky–Lovett–Saks–Srinivasan Chernoff bound -/

section ReadKChernoff

section ReadKFamilyDefs
variable {S ι : Type*} [DecidableEq S] {α : S → Type*} [∀ s, MeasurableSpace (α s)]

/-- A finite family `(Y i)_{i ∈ J}` of real-valued observables on a product space `∀ s : S, α s` is
a *read-$k$ family* with respect to coordinate subsets `T : ι → Finset S` if each `Y i` (`i ∈ J`) is
measurable, takes values in `[0, 1]`, and depends only on `T i`, and every coordinate `s : S`
belongs to at most `k` subsets `T i` for `i ∈ J`. -/
def IsReadKFamily (k : ℕ) (J : Finset ι) (T : ι → Finset S) (Y : ι → (∀ s, α s) → ℝ) : Prop :=
  (∀ i ∈ J, Measurable (Y i)) ∧ (∀ i ∈ J, ∀ x, Y i x ∈ Set.Icc (0 : ℝ) 1) ∧
  (∀ i ∈ J, DependsOn (Y i) (T i : Set S)) ∧ (∀ s : S, (J.filter fun i ↦ s ∈ T i).card ≤ k)

/-- Definitional unfolding of `IsReadKFamily`. -/
theorem isReadKFamily_def (k : ℕ) (J : Finset ι) (T : ι → Finset S) (Y : ι → (∀ s, α s) → ℝ) :
    IsReadKFamily k J T Y = ((∀ i ∈ J, Measurable (Y i)) ∧
      (∀ i ∈ J, ∀ x, Y i x ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ i ∈ J, DependsOn (Y i) (T i : Set S)) ∧
      (∀ s : S, (J.filter fun i ↦ s ∈ T i).card ≤ k)) := by unfold IsReadKFamily; rfl

section
variable {k : ℕ} {J : Finset ι} {T : ι → Finset S} {Y : ι → (∀ s, α s) → ℝ}

/-- Equivalence characterization of `IsReadKFamily`. -/
theorem isReadKFamily_iff : IsReadKFamily k J T Y ↔
    (∀ i ∈ J, Measurable (Y i)) ∧ (∀ i ∈ J, ∀ x, Y i x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ i ∈ J, DependsOn (Y i) (T i : Set S)) ∧ (∀ s : S, (J.filter fun i ↦ s ∈ T i).card ≤ k) :=
  Iff.rfl

/-- Measurability projection for `IsReadKFamily`. -/
theorem IsReadKFamily.measurable (h : IsReadKFamily k J T Y) : ∀ i ∈ J, Measurable (Y i) := h.1

/-- Unit-interval range projection for `IsReadKFamily`. -/
theorem IsReadKFamily.mem_Icc (h : IsReadKFamily k J T Y) :
    ∀ i ∈ J, ∀ x, Y i x ∈ Set.Icc (0 : ℝ) 1 := h.2.1

/-- Coordinate-dependence projection for `IsReadKFamily`. -/
theorem IsReadKFamily.dependsOn (h : IsReadKFamily k J T Y) :
    ∀ i ∈ J, DependsOn (Y i) (T i : Set S) := h.2.2.1

/-- Every coordinate `s : S` belongs to at most `k` read sets `T i` (`i ∈ J`). -/
theorem IsReadKFamily.card_filter_le (h : IsReadKFamily k J T Y) (s : S) :
    (J.filter fun i ↦ s ∈ T i).card ≤ k := h.2.2.2 s

/-- Constructor for `IsReadKFamily` from `{0, 1}`-valued indicator observables. -/
theorem IsReadKFamily.of_zero_or_one (hMeas : ∀ _i ∈ J, Measurable (Y _i))
    (h01 : ∀ _i ∈ J, ∀ x, Y _i x = 0 ∨ Y _i x = 1)
    (hDep : ∀ _i ∈ J, ∀ x x', (∀ s ∈ T _i, x s = x' s) → Y _i x = Y _i x')
    (hCov : ∀ s : S, (J.filter fun i ↦ s ∈ T i).card ≤ k) : IsReadKFamily k J T Y :=
  ⟨hMeas, fun i hi x ↦ by rcases h01 i hi x with h0 | h1 <;> [simp [h0]; simp [h1]],
    fun i hi x x' hx ↦ hDep i hi x x' hx, hCov⟩

end

/-- Monotonicity of `IsReadKFamily` in the read parameter `k` and index set `J`. -/
theorem IsReadKFamily.mono {k k' : ℕ} {J J' : Finset ι} {T : ι → Finset S}
    {Y : ι → (∀ s, α s) → ℝ} (h : IsReadKFamily k J T Y) (hJ : J' ⊆ J) (hk : k ≤ k') :
    IsReadKFamily k' J' T Y :=
  ⟨fun i hi ↦ h.measurable i (hJ hi), fun i hi ↦ h.mem_Icc i (hJ hi),
    fun i hi ↦ h.dependsOn i (hJ hi), fun s ↦ (Finset.card_le_card
      (Finset.filter_subset_filter _ hJ)).trans ((h.card_filter_le s).trans hk)⟩

end ReadKFamilyDefs

/-- A finite family `(W i)_{i ∈ J}` of random variables on a probability space `(Ω, P)` is a
*read-$k$ family* over an independent coordinate family `X : ∀ s : S, Ω → α s` with subsets
`T : ι → Finset S` if `X` consists of a.e.-measurable mutually independent coordinates and there
exists an `IsReadKFamily k J T Y` such that `W i =ᵐ[P] fun ω ↦ Y i (X · ω)` for every `i ∈ J`. -/
def IsReadKOnProbSpace {Ω S ι : Type*} [MeasurableSpace Ω] [DecidableEq S]
    {α : S → Type*} [∀ s, MeasurableSpace (α s)] (P : Measure Ω) (X : ∀ s : S, Ω → α s)
    (k : ℕ) (J : Finset ι) (T : ι → Finset S) (W : ι → Ω → ℝ) : Prop :=
  (∀ s, AEMeasurable (X s) P) ∧ iIndepFun X P ∧ ∃ Y : ι → (∀ s, α s) → ℝ,
    IsReadKFamily k J T Y ∧ ∀ i ∈ J, W i =ᵐ[P] fun ω ↦ Y i (fun s ↦ X s ω)

/-- Definitional unfolding of `IsReadKOnProbSpace`. -/
theorem isReadKOnProbSpace_def {Ω S ι : Type*} [MeasurableSpace Ω] [DecidableEq S]
    {α : S → Type*} [∀ s, MeasurableSpace (α s)] (P : Measure Ω) (X : ∀ s : S, Ω → α s)
    (k : ℕ) (J : Finset ι) (T : ι → Finset S) (W : ι → Ω → ℝ) :
    IsReadKOnProbSpace P X k J T W = ((∀ s, AEMeasurable (X s) P) ∧ iIndepFun X P ∧
      ∃ Y : ι → (∀ s, α s) → ℝ,
        IsReadKFamily k J T Y ∧ ∀ i ∈ J, W i =ᵐ[P] fun ω ↦ Y i (fun s ↦ X s ω)) := by
  unfold IsReadKOnProbSpace; rfl

/-- Equivalence characterization of `IsReadKOnProbSpace`. -/
theorem isReadKOnProbSpace_iff {Ω S ι : Type*} [MeasurableSpace Ω]
    [DecidableEq S] {α : S → Type*} [∀ s, MeasurableSpace (α s)] {P : Measure Ω}
    {X : ∀ s : S, Ω → α s} {k : ℕ} {J : Finset ι} {T : ι → Finset S} {W : ι → Ω → ℝ} :
    IsReadKOnProbSpace P X k J T W ↔ (∀ s, AEMeasurable (X s) P) ∧ iIndepFun X P ∧
      ∃ Y : ι → (∀ s, α s) → ℝ,
        IsReadKFamily k J T Y ∧ ∀ i ∈ J, W i =ᵐ[P] fun ω ↦ Y i (fun s ↦ X s ω) := Iff.rfl

/-- Every `IsReadKFamily` on `Measure.pi μ` canonically yields an `IsReadKOnProbSpace` with respect
to the coordinate projections `fun s x ↦ x s`. -/
theorem IsReadKFamily.isReadKOnProbSpace_pi {S ι : Type*} [Fintype S] [DecidableEq S]
    {α : S → Type*} [∀ s, MeasurableSpace (α s)] (μ : ∀ s, Measure (α s))
    [∀ s, IsProbabilityMeasure (μ s)] {k : ℕ} {J : Finset ι} {T : ι → Finset S}
    {Y : ι → (∀ s, α s) → ℝ} (h : IsReadKFamily k J T Y) :
    IsReadKOnProbSpace (Measure.pi μ) (fun s x ↦ x s) k J T Y :=
  ⟨fun s ↦ (measurable_pi_apply s).aemeasurable, iIndepFun_pi fun _ ↦ aemeasurable_id,
    Y, h, fun _ _ ↦ EventuallyEq.rfl⟩

/-- **Variational Pinsker–Hoeffding inequality**: for any bounded nonnegative unit-mean density `g`
and any measurable `[0, 1]`-valued observable `Y` on a probability space `(Ω, P)`,
`2 * (∫ g * Y - ∫ Y) ^ 2 ≤ P.entropy g`. -/
theorem two_mul_sq_integral_sub_le_entropy {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {g Y : Ω → ℝ} {M : ℝ} (hg : Measurable g) (hg0 : ∀ ω, 0 ≤ g ω)
    (hgM : ∀ ω, g ω ≤ M) (hg1 : ∫ ω, g ω ∂P = 1) (hY : Measurable Y)
    (hYb : ∀ ω, Y ω ∈ Set.Icc (0 : ℝ) 1) :
    2 * ((∫ ω, g ω * Y ω ∂P) - ∫ ω, Y ω ∂P) ^ 2 ≤ P.entropy g := by
  set p : ℝ := ∫ ω, Y ω ∂P; set q : ℝ := ∫ ω, g ω * Y ω ∂P; set θ : ℝ := 4 * (q - p)
  let u : Ω → ℝ := fun ω ↦ θ * (Y ω - p)
  have hg_int := integrable_of_nonneg_le (P := P) hg hg0 hgM
  have hglog_int := integrable_mul_log_of_nonneg_le (P := P) hg hg0 hgM
  have hsubG := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (μ := P)
    (a := 0) (b := 1) hY.aemeasurable (Eventually.of_forall hYb)
  have hu_exp := hsubG.integrable_exp_mul θ
  have hgy_int : Integrable (fun ω ↦ g ω * Y ω) P :=
    (integrable_const (max M 0)).mono' (hg.mul hY).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hg0 ω) (hYb ω).1)]
        linarith [mul_le_mul_of_nonneg_left (hYb ω).2 (hg0 ω), hgM ω, le_max_left M 0])
  have hgu_eq : (fun ω ↦ g ω * u ω) = fun ω ↦ θ * (g ω * Y ω) - (θ * p) * g ω :=
    funext fun _ ↦ by dsimp only [u]; ring
  have hdv := integral_mul_sub_mul_log_integral_exp_le_entropy
    (Eventually.of_forall hg0) hg_int hglog_int
    (hgu_eq ▸ (hgy_int.const_mul θ).sub (hg_int.const_mul (θ * p))) hu_exp
  have hgu_val : ∫ ω, g ω * u ω ∂P = θ * (q - p) := by
    rw [hgu_eq, integral_sub (hgy_int.const_mul θ) (hg_int.const_mul (θ * p)),
      integral_const_mul, integral_const_mul, hg1]; dsimp only [q]; ring
  have hlog_le : Real.log (∫ ω, Real.exp (u ω) ∂P) ≤ θ ^ 2 / 8 :=
    (Real.log_le_log (integral_exp_pos hu_exp) ((hsubG.mgf_le θ).trans_eq
      (by congr 1; norm_num; ring))).trans_eq (Real.log_exp _)
  rw [hgu_val, hg1, one_mul] at hdv; linarith [show 2 * (q - p) ^ 2 = θ * (q - p) - θ ^ 2 / 8 by
    dsimp only [θ]; ring]

/-- **Sub-Gaussian MGF bound for read-$K$ observable sums on product spaces**
(Gavinsky–Lovett–Saks–Srinivasan): if `(Y i)_{i ∈ J}` are measurable `[0, 1]`-valued observables on
`Measure.pi μ` such that `Y i` depends only on `T i` and each coordinate `s : S` belongs to at most
`K` (`0 ≤ K`) subsets `T i` (`i ∈ J`), then the centered sum has a sub-Gaussian MGF with variance
proxy `|J| * K / 4` (i.e. `mgf · t ≤ exp (|J| * K * t ^ 2 / 8)` for all `t : ℝ`). -/
theorem hasSubgaussianMGF_sum_sub_of_dependsOn_pi {S ι : Type*} [Fintype S] [DecidableEq S]
    {α : S → Type*} [∀ s, MeasurableSpace (α s)] (μ : ∀ s, Measure (α s))
    [∀ s, IsProbabilityMeasure (μ s)] {J : Finset ι} {T : ι → Finset S}
    {Y : ι → (∀ s, α s) → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hMeas : ∀ _i ∈ J, Measurable (Y _i)) (hBdd : ∀ _i ∈ J, ∀ x, Y _i x ∈ Set.Icc (0 : ℝ) 1)
    (hDep : ∀ _i ∈ J, DependsOn (Y _i) (T _i : Set S))
    (hCov : ∀ s : S, ((J.filter fun i ↦ s ∈ T i).card : ℝ) ≤ K) :
    HasSubgaussianMGF (fun x ↦ (∑ i ∈ J, Y i x) - ∑ i ∈ J, ∫ y, Y i y ∂Measure.pi μ)
      ⟨(J.card : ℝ) * K / 4, by positivity⟩ (Measure.pi μ) := by
  set P := Measure.pi μ; let p : ι → ℝ := fun i ↦ ∫ y, Y i y ∂P
  let SY : (∀ s, α s) → ℝ := fun x ↦ ∑ i ∈ J, Y i x; let m : ℝ := ∑ i ∈ J, p i
  let W : (∀ s, α s) → ℝ := fun x ↦ SY x - m
  have hW_meas : Measurable W :=
    (Finset.measurable_sum J fun i hi ↦ hMeas i hi).sub measurable_const
  have hSY_bdd : ∀ x, SY x ∈ Set.Icc (0 : ℝ) (J.card : ℝ) := fun x ↦
    ⟨Finset.sum_nonneg fun i hi ↦ (hBdd i hi x).1,
      (Finset.sum_le_sum fun i hi ↦ (hBdd i hi x).2).trans_eq (by simp)⟩
  have hm_bdd : m ∈ Set.Icc (0 : ℝ) (J.card : ℝ) := by
    have hp_bdd : ∀ i ∈ J, p i ∈ Set.Icc (0 : ℝ) 1 := fun i hi ↦
      ⟨integral_nonneg fun x ↦ (hBdd i hi x).1, (integral_mono (integrable_of_nonneg_le
        (hMeas i hi) (fun x ↦ (hBdd i hi x).1) (fun x ↦ (hBdd i hi x).2))
        (integrable_const 1) fun x ↦ (hBdd i hi x).2).trans_eq (by simp)⟩
    exact ⟨Finset.sum_nonneg fun i hi ↦ (hp_bdd i hi).1,
      (Finset.sum_le_sum fun i hi ↦ (hp_bdd i hi).2).trans_eq (by simp)⟩
  have hW_abs : ∀ x, |W x| ≤ (J.card : ℝ) := fun x ↦
    abs_le.mpr ⟨by linarith [(hSY_bdd x).1, hm_bdd.2], by linarith [(hSY_bdd x).2, hm_bdd.1]⟩
  have hexp_int : ∀ t : ℝ, Integrable (fun x ↦ Real.exp (t * W x)) P := fun t ↦
    (integrable_const (Real.exp (|t| * (J.card : ℝ)))).mono'
      (measurable_const.mul hW_meas).exp.aestronglyMeasurable (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
        exact (le_abs_self _).trans ((abs_mul t (W x)).le.trans
          (mul_le_mul_of_nonneg_left (hW_abs x) (abs_nonneg t))))
  refine ⟨hexp_int, fun t ↦ ?_⟩; change mgf W P t ≤ Real.exp (((J.card : ℝ) * K / 4) * t ^ 2 / 2)
  rcases J.eq_empty_or_nonempty with rfl | hJ
  · rw [show W = fun _ ↦ 0 from funext fun _ ↦ by simp [W, SY, m]]; simp [mgf]
  · rcases hK.eq_or_lt with rfl | hK_pos
    · have hconst : ∀ i ∈ J, ∀ x, Y i x = p i := fun i hi x ↦ by
        have hTi : T i = ∅ := by
          by_contra hne; obtain ⟨s, hs⟩ := Finset.nonempty_iff_ne_empty.mpr hne
          have hcard : 1 ≤ (J.filter fun j ↦ s ∈ T j).card :=
            Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hs⟩⟩
          have h0 := hCov s; norm_cast at h0; omega
        have heq : Y i = fun _ ↦ Y i x := funext fun y ↦
          (show DependsOn (Y i) (∅ : Set S) by simpa [hTi] using hDep i hi).empty y x
        dsimp only [p]; rw [heq, integral_const, probReal_univ, smul_eq_mul, one_mul]
      rw [show W = fun _ ↦ 0 from funext fun x ↦ by
        dsimp only [W, SY, m]; rw [Finset.sum_congr rfl fun i hi ↦ hconst i hi x, sub_self]]
      simp [mgf]
    · set Z : ℝ := ∫ x, Real.exp (t * W x) ∂P; have hZ_pos : 0 < Z := integral_exp_pos (hexp_int t)
      let g : (∀ s, α s) → ℝ := fun x ↦ Real.exp (t * W x) / Z
      let Mg : ℝ := Real.exp (|t| * (J.card : ℝ)) / Z
      have hg_meas : Measurable g := (measurable_const.mul hW_meas).exp.div_const Z
      have hg0 : ∀ x, 0 ≤ g x := fun _ ↦ div_nonneg (Real.exp_pos _).le hZ_pos.le
      have hgM : ∀ x, g x ≤ Mg := fun x ↦ div_le_div_of_nonneg_right (Real.exp_le_exp.mpr <|
        (le_abs_self _).trans ((abs_mul t (W x)).le.trans
          (mul_le_mul_of_nonneg_left (hW_abs x) (abs_nonneg t)))) hZ_pos.le
      have hg_int := integrable_of_nonneg_le (P := P) hg_meas hg0 hgM
      have hg1 : ∫ x, g x ∂P = 1 := by dsimp only [g]; rw [integral_div, div_self hZ_pos.ne']
      have hgW_int : Integrable (fun x ↦ g x * W x) P :=
        (integrable_const (Mg * (J.card : ℝ))).mono' (hg_meas.mul hW_meas).aestronglyMeasurable
          (Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg0 x)]
            exact mul_le_mul (hgM x) (hW_abs x) (abs_nonneg _)
              (div_nonneg (Real.exp_pos _).le hZ_pos.le))
      set Δ : ℝ := ∫ x, g x * W x ∂P
      have hent_g : P.entropy g = t * Δ - Real.log Z := by
        have hlog_eq : (fun x ↦ g x * Real.log (g x)) =
            fun x ↦ t * (g x * W x) - Real.log Z * g x := funext fun x ↦ by
          dsimp only [g]; rw [Real.log_div (Real.exp_pos _).ne' hZ_pos.ne', Real.log_exp]; ring
        rw [Measure.entropy_def, hg1, Real.log_one, mul_zero, sub_zero, hlog_eq,
          integral_sub (hgW_int.const_mul t) (hg_int.const_mul (Real.log Z)),
          integral_const_mul, integral_const_mul, hg1, mul_one]
      let q : ι → ℝ := fun i ↦ ∫ x, g x * Y i x ∂P
      have hterm_le : ∀ i ∈ J, 2 * (q i - p i) ^ 2 ≤ P.entropy (coordCondExpect μ (T i) g) :=
        fun i hi ↦ by
          have hpinsk := two_mul_sq_integral_sub_le_entropy
            (measurable_marginalReal μ (T i)ᶜ hg_meas) (marginalReal_nonneg μ (T i)ᶜ hg0)
            (marginalReal_le μ (T i)ᶜ hg_meas hg0 hgM)
            (by change ∫ x, coordCondExpect μ (T i) g x ∂P = 1
                rw [integral_coordCondExpect μ (T i) hg_meas hg0 hgM, hg1])
            (hMeas i hi) (hBdd i hi)
          have hqi := integral_coordCondExpect_mul_of_dependsOn μ (T i) hg_meas hg0 hgM
            (hMeas i hi) (hBdd i hi) (hDep i hi)
          change _ ≤ P.entropy (coordCondExpect μ (T i) g) at hpinsk
          change 2 * (∫ x, coordCondExpect μ (T i) g x * Y i x ∂P - p i) ^ 2 ≤ _ at hpinsk
          rwa [hqi] at hpinsk
      have hsum_qp : ∑ i ∈ J, (q i - p i) = Δ := by
        have hgy_int : ∀ i ∈ J, Integrable (fun x ↦ g x * Y i x) P := fun i hi ↦
          integrable_of_nonneg_le (M := Mg) (hg_meas.mul (hMeas i hi))
            (fun x ↦ mul_nonneg (hg0 x) (hBdd i hi x).1) (fun x ↦ (mul_le_mul_of_nonneg_left
              (hBdd i hi x).2 (hg0 x)).trans ((mul_one _).le.trans (hgM x)))
        have hgSY_int : Integrable (fun x ↦ g x * SY x) P := by
          simp_rw [SY, Finset.mul_sum]; exact integrable_finsetSum J hgy_int
        have hsum_q : ∑ i ∈ J, q i = ∫ x, g x * SY x ∂P := by
          dsimp only [q, SY]; simp_rw [Finset.mul_sum]; exact (integral_finsetSum J hgy_int).symm
        have hΔ_eq : Δ = (∫ x, g x * SY x ∂P) - m := by
          dsimp only [Δ, W]; rw [show (fun x ↦ g x * (SY x - m)) = fun x ↦ g x * SY x - m * g x
              from funext fun _ ↦ by ring,
            integral_sub hgSY_int (hg_int.const_mul m), integral_const_mul, hg1, mul_one]
        rw [Finset.sum_sub_distrib, hsum_q, hΔ_eq]
      have hshearer := sum_entropy_coordCondExpect_le_mul μ hg_meas hg0 hgM J T hCov
      have hr_pos : 0 < (J.card : ℝ) := Nat.cast_pos.mpr hJ.card_pos
      set R : ℝ := (J.card : ℝ) * K; have hR_pos : 0 < R := mul_pos hr_pos hK_pos
      have hchain : 2 * Δ ^ 2 ≤ R * (t * Δ - Real.log Z) := calc
        2 * Δ ^ 2 ≤ 2 * ((J.card : ℝ) * ∑ i ∈ J, (q i - p i) ^ 2) :=
          mul_le_mul_of_nonneg_left (hsum_qp ▸ sq_sum_le_card_mul_sum_sq) zero_le_two
        _ = (J.card : ℝ) * ∑ i ∈ J, 2 * (q i - p i) ^ 2 := by rw [← Finset.mul_sum]; ring
        _ ≤ (J.card : ℝ) * ∑ i ∈ J, P.entropy (coordCondExpect μ (T i) g) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_le) hr_pos.le
        _ ≤ (J.card : ℝ) * (K * P.entropy g) := mul_le_mul_of_nonneg_left hshearer hr_pos.le
        _ = R * (t * Δ - Real.log Z) := by rw [hent_g]; dsimp only [R]; ring
      have hRlog : R * Real.log Z ≤ R ^ 2 * t ^ 2 / 8 := by
        linarith [sq_nonneg (2 * Δ - R * t / 2)]
      have hlogZ : Real.log Z ≤ R * t ^ 2 / 8 := by
        have hdiv := div_le_div_of_nonneg_right hRlog hR_pos.le
        rw [mul_div_cancel_left₀ _ hR_pos.ne'] at hdiv
        have hr : (R ^ 2 * t ^ 2 / 8) / R = R * t ^ 2 / 8 := by field_simp [hR_pos.ne']
        linarith
      calc mgf W P t = Real.exp (Real.log Z) := (Real.exp_log hZ_pos).symm
        _ ≤ Real.exp (R * t ^ 2 / 8) := Real.exp_le_exp.mpr hlogZ
        _ = Real.exp (((J.card : ℝ) * K / 4) * t ^ 2 / 2) := by congr 1; dsimp only [R]; ring

/-- Sub-Gaussian MGF bound for an `IsReadKFamily k J T Y` on `Measure.pi μ`. -/
theorem IsReadKFamily.hasSubgaussianMGF_sum_sub {S ι : Type*} [Fintype S] [DecidableEq S]
    {α : S → Type*} [∀ s, MeasurableSpace (α s)] (μ : ∀ s, Measure (α s))
    [∀ s, IsProbabilityMeasure (μ s)] {k : ℕ} {J : Finset ι} {T : ι → Finset S}
    {Y : ι → (∀ s, α s) → ℝ} (h : IsReadKFamily k J T Y) :
    HasSubgaussianMGF (fun x ↦ (∑ i ∈ J, Y i x) - ∑ i ∈ J, ∫ y, Y i y ∂Measure.pi μ)
      ⟨(J.card : ℝ) * (k : ℝ) / 4, by positivity⟩ (Measure.pi μ) :=
  hasSubgaussianMGF_sum_sub_of_dependsOn_pi μ (Nat.cast_nonneg k) h.measurable h.mem_Icc
    h.dependsOn fun s ↦ by exact_mod_cast h.card_filter_le s

/-- Sub-Gaussian MGF transfer to an arbitrary probability space `(Ω, P)` with mutually independent
coordinates `X : ∀ s : S, Ω → α s` and real read bound `K ≥ 0`. -/
theorem hasSubgaussianMGF_sum_sub_onProbSpace_of_le {Ω S ι : Type*} [MeasurableSpace Ω]
    [Finite S] [DecidableEq S] {α : S → Type*} [∀ s, MeasurableSpace (α s)]
    {P : Measure Ω} {X : ∀ s : S, Ω → α s} (hX : ∀ s, AEMeasurable (X s) P) (hIndep : iIndepFun X P)
    {J : Finset ι} {T : ι → Finset S} {Y : ι → (∀ s, α s) → ℝ} {W : ι → Ω → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hMeas : ∀ _i ∈ J, Measurable (Y _i)) (hBdd : ∀ _i ∈ J, ∀ x, Y _i x ∈ Set.Icc (0 : ℝ) 1)
    (hDep : ∀ _i ∈ J, DependsOn (Y _i) (T _i : Set S))
    (hCov : ∀ s : S, ((J.filter fun i ↦ s ∈ T i).card : ℝ) ≤ K)
    (hW : ∀ i ∈ J, W i =ᵐ[P] fun ω ↦ Y i (fun s ↦ X s ω)) :
    HasSubgaussianMGF (fun ω ↦ (∑ i ∈ J, W i ω) - ∑ i ∈ J, ∫ ω', W i ω' ∂P)
      ⟨(J.card : ℝ) * K / 4, by positivity⟩ P := by
  cases nonempty_fintype S; have : IsProbabilityMeasure P := hIndep.isProbabilityMeasure
  let Φ : Ω → ∀ s, α s := fun ω s ↦ X s ω; have hΦ : AEMeasurable Φ P := AEMeasurable.of_eval hX
  let μ : ∀ s, Measure (α s) := fun s ↦ P.map (X s)
  have : ∀ s, IsProbabilityMeasure (μ s) := fun s ↦
    (HasLaw.isProbabilityMeasure_iff ⟨hX s, rfl⟩).mp inferInstance
  have hmean_eq : ∀ i ∈ J, ∫ y, Y i y ∂P.map Φ = ∫ ω', W i ω' ∂P := fun i hi ↦ by
    rw [integral_congr_ae (hW i hi), integral_map hΦ (hMeas i hi).aestronglyMeasurable]
  have hsubG_pi := hasSubgaussianMGF_sum_sub_of_dependsOn_pi μ hK hMeas hBdd hDep hCov
  rw [← hIndep.map_fun_eq_pi_map hX] at hsubG_pi
  refine (HasSubgaussianMGF.of_map hΦ hsubG_pi).congr ?_
  filter_upwards [(eventually_all_finset J).mpr hW] with ω hω
  dsimp only [Function.comp_def, Φ]
  rw [Finset.sum_congr rfl fun i hi ↦ (hω i hi).symm, Finset.sum_congr rfl hmean_eq]

/-- Sub-Gaussian MGF bound for an `IsReadKOnProbSpace` family on `(Ω, P)`. -/
theorem IsReadKOnProbSpace.hasSubgaussianMGF_sum_sub {Ω S ι : Type*} [MeasurableSpace Ω]
    [Finite S] [DecidableEq S] {α : S → Type*} [∀ s, MeasurableSpace (α s)]
    {P : Measure Ω} {X : ∀ s : S, Ω → α s} {k : ℕ} {J : Finset ι} {T : ι → Finset S}
    {W : ι → Ω → ℝ} (h : IsReadKOnProbSpace P X k J T W) :
    HasSubgaussianMGF (fun ω ↦ (∑ i ∈ J, W i ω) - ∑ i ∈ J, ∫ ω', W i ω' ∂P)
      ⟨(J.card : ℝ) * (k : ℝ) / 4, by positivity⟩ P := by
  obtain ⟨hX, hIndep, Y, hY, hW⟩ := h
  exact hasSubgaussianMGF_sum_sub_onProbSpace_of_le hX hIndep (Nat.cast_nonneg k)
    hY.measurable hY.mem_Icc hY.dependsOn (fun s ↦ by exact_mod_cast hY.card_filter_le s) hW

private lemma subgaussian_upper_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {D : Ω → ℝ} {r K ε : ℝ} (hr : 0 ≤ r) (hK : 0 < K) (hε : 0 ≤ ε)
    (hsubG : HasSubgaussianMGF D ⟨r * K / 4, by positivity⟩ P) :
    P.real {ω | ε * r ≤ D ω} ≤ Real.exp (-2 * ε ^ 2 * r / K) := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp only [mul_zero, zero_div, Real.exp_zero]; exact measureReal_le_one
  · refine (hsubG.measure_ge_le (mul_nonneg hε hr_pos.le)).trans_eq ?_
    congr 1; change -(ε * r) ^ 2 / (2 * (r * K / 4)) = -2 * ε ^ 2 * r / K
    field_simp [hr_pos.ne', hK.ne']; ring

private lemma subgaussian_abs_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {D : Ω → ℝ} {r K ε : ℝ} (hr : 0 ≤ r) (hK : 0 < K) (hε : 0 ≤ ε)
    (hsubG : HasSubgaussianMGF D ⟨r * K / 4, by positivity⟩ P) :
    P.real {ω | ε * r ≤ |D ω|} ≤ 2 * Real.exp (-2 * ε ^ 2 * r / K) := by
  rw [show {ω | ε * r ≤ |D ω|} = {ω | ε * r ≤ D ω} ∪ {ω | ε * r ≤ (-D) ω} by ext ω; simp [le_abs]]
  exact (measureReal_union_le _ _).trans
    (by linarith [subgaussian_upper_tail hr hK hε hsubG, subgaussian_upper_tail hr hK hε hsubG.neg])

section ReadKProbBounds
variable {Ω S ι : Type*} [MeasurableSpace Ω] [Finite S] [DecidableEq S] {α : S → Type*}
  [∀ s, MeasurableSpace (α s)] {P : Measure Ω} {X : ∀ s : S, Ω → α s}

/-- Real-degree upper-tail read-$K$ Chernoff bound on `(Ω, P)` (`0 < K`, `0 ≤ ε`). -/
theorem readK_chernoff_sum_sub_ge_onProbSpace (hX : ∀ s, AEMeasurable (X s) P)
    (hIndep : iIndepFun X P) {J : Finset ι} {T : ι → Finset S} {Y : ι → (∀ s, α s) → ℝ}
    {W : ι → Ω → ℝ} {K ε : ℝ} (hK : 0 < K) (hε : 0 ≤ ε) (hMeas : ∀ _i ∈ J, Measurable (Y _i))
    (hBdd : ∀ _i ∈ J, ∀ x, Y _i x ∈ Set.Icc (0 : ℝ) 1)
    (hDep : ∀ _i ∈ J, DependsOn (Y _i) (T _i : Set S))
    (hCov : ∀ s : S, ((J.filter fun i ↦ s ∈ T i).card : ℝ) ≤ K)
    (hW : ∀ i ∈ J, W i =ᵐ[P] fun ω ↦ Y i (fun s ↦ X s ω)) :
    P.real {ω | ε * (J.card : ℝ) ≤ (∑ i ∈ J, W i ω) - ∑ i ∈ J, ∫ ω', W i ω' ∂P} ≤
      Real.exp (-2 * ε ^ 2 * (J.card : ℝ) / K) := by
  have : IsProbabilityMeasure P := hIndep.isProbabilityMeasure
  exact subgaussian_upper_tail (Nat.cast_nonneg _) hK hε
    (hasSubgaussianMGF_sum_sub_onProbSpace_of_le hX hIndep hK.le hMeas hBdd hDep hCov hW)

/-- Real-degree lower-tail read-$K$ Chernoff bound on `(Ω, P)` (`0 < K`, `0 ≤ ε`). -/
theorem readK_chernoff_sum_sub_le_onProbSpace (hX : ∀ s, AEMeasurable (X s) P)
    (hIndep : iIndepFun X P) {J : Finset ι} {T : ι → Finset S} {Y : ι → (∀ s, α s) → ℝ}
    {W : ι → Ω → ℝ} {K ε : ℝ} (hK : 0 < K) (hε : 0 ≤ ε) (hMeas : ∀ _i ∈ J, Measurable (Y _i))
    (hBdd : ∀ _i ∈ J, ∀ x, Y _i x ∈ Set.Icc (0 : ℝ) 1)
    (hDep : ∀ _i ∈ J, DependsOn (Y _i) (T _i : Set S))
    (hCov : ∀ s : S, ((J.filter fun i ↦ s ∈ T i).card : ℝ) ≤ K)
    (hW : ∀ i ∈ J, W i =ᵐ[P] fun ω ↦ Y i (fun s ↦ X s ω)) :
    P.real {ω | (∑ i ∈ J, W i ω) - (∑ i ∈ J, ∫ ω', W i ω' ∂P) ≤ -ε * (J.card : ℝ)} ≤
      Real.exp (-2 * ε ^ 2 * (J.card : ℝ) / K) := by
  have : IsProbabilityMeasure P := hIndep.isProbabilityMeasure
  refine (measureReal_mono fun ω hω ↦ ?_).trans
    (subgaussian_upper_tail (Nat.cast_nonneg _) hK hε
      (hasSubgaussianMGF_sum_sub_onProbSpace_of_le hX hIndep hK.le hMeas hBdd hDep hCov hW).neg)
  simp only [Set.mem_ofPred_eq, Pi.neg_apply] at hω ⊢; linarith

/-- Real-degree one-sided lower-tail read-$K$ Chernoff bound on `(Ω, P)` when `μ₀ ≤ E[W i]` for all
`i ∈ J` (`0 < K`, `0 ≤ ε`). -/
theorem readK_chernoff_sum_le_of_mean_ge_onProbSpace (hX : ∀ s, AEMeasurable (X s) P)
    (hIndep : iIndepFun X P) {J : Finset ι} {T : ι → Finset S} {Y : ι → (∀ s, α s) → ℝ}
    {W : ι → Ω → ℝ} {K μ₀ ε : ℝ} (hK : 0 < K) (hε : 0 ≤ ε)
    (hMeas : ∀ _i ∈ J, Measurable (Y _i)) (hBdd : ∀ _i ∈ J, ∀ x, Y _i x ∈ Set.Icc (0 : ℝ) 1)
    (hDep : ∀ _i ∈ J, DependsOn (Y _i) (T _i : Set S))
    (hCov : ∀ s : S, ((J.filter fun i ↦ s ∈ T i).card : ℝ) ≤ K)
    (hW : ∀ i ∈ J, W i =ᵐ[P] fun ω ↦ Y i (fun s ↦ X s ω)) (hmean : ∀ i ∈ J, μ₀ ≤ ∫ ω, W i ω ∂P) :
    P.real {ω | ∑ i ∈ J, W i ω ≤ (μ₀ - ε) * (J.card : ℝ)} ≤
      Real.exp (-2 * ε ^ 2 * (J.card : ℝ) / K) := by
  have : IsProbabilityMeasure P := hIndep.isProbabilityMeasure
  have hsum : μ₀ * (J.card : ℝ) ≤ ∑ i ∈ J, ∫ ω, W i ω ∂P := by
    calc μ₀ * (J.card : ℝ) = ∑ _i ∈ J, μ₀ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ i ∈ J, ∫ ω, W i ω ∂P := Finset.sum_le_sum hmean
  refine (measureReal_mono fun ω hω ↦ ?_).trans
    (readK_chernoff_sum_sub_le_onProbSpace hX hIndep hK hε hMeas hBdd hDep hCov hW)
  simp only [Set.mem_ofPred_eq] at hω ⊢; linarith

/-- Real-degree two-sided read-$K$ Chernoff bound on `(Ω, P)` (`0 < K`, `0 ≤ ε`). -/
theorem readK_chernoff_abs_sub_ge_onProbSpace (hX : ∀ s, AEMeasurable (X s) P)
    (hIndep : iIndepFun X P) {J : Finset ι} {T : ι → Finset S} {Y : ι → (∀ s, α s) → ℝ}
    {W : ι → Ω → ℝ} {K ε : ℝ} (hK : 0 < K) (hε : 0 ≤ ε) (hMeas : ∀ _i ∈ J, Measurable (Y _i))
    (hBdd : ∀ _i ∈ J, ∀ x, Y _i x ∈ Set.Icc (0 : ℝ) 1)
    (hDep : ∀ _i ∈ J, DependsOn (Y _i) (T _i : Set S))
    (hCov : ∀ s : S, ((J.filter fun i ↦ s ∈ T i).card : ℝ) ≤ K)
    (hW : ∀ i ∈ J, W i =ᵐ[P] fun ω ↦ Y i (fun s ↦ X s ω)) :
    P.real {ω | ε * (J.card : ℝ) ≤ |(∑ i ∈ J, W i ω) - ∑ i ∈ J, ∫ ω', W i ω' ∂P|} ≤
      2 * Real.exp (-2 * ε ^ 2 * (J.card : ℝ) / K) := by
  have : IsProbabilityMeasure P := hIndep.isProbabilityMeasure
  exact subgaussian_abs_tail (Nat.cast_nonneg _) hK hε
    (hasSubgaussianMGF_sum_sub_onProbSpace_of_le hX hIndep hK.le hMeas hBdd hDep hCov hW)

end ReadKProbBounds

section ReadKOnProbTails
variable {Ω S ι : Type*} [MeasurableSpace Ω] [Finite S] [DecidableEq S] {α : S → Type*}
  [∀ s, MeasurableSpace (α s)] {P : Measure Ω} {X : ∀ s : S, Ω → α s}
  {k : ℕ} {J : Finset ι} {T : ι → Finset S} {W : ι → Ω → ℝ}

/-- **Two-sided Gavinsky–Lovett–Saks–Srinivasan read-$k$ Chernoff bound** on `(Ω, P)` for an
`IsReadKOnProbSpace` family. -/
theorem IsReadKOnProbSpace.measureReal_abs_sub_ge_le (h : IsReadKOnProbSpace P X k J T W)
    (hk : 0 < k) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε * (J.card : ℝ) ≤ |(∑ i ∈ J, W i ω) - ∑ i ∈ J, ∫ ω', W i ω' ∂P|} ≤
      2 * Real.exp (-2 * ε ^ 2 * (J.card : ℝ) / (k : ℝ)) := by
  obtain ⟨hX, hIndep, Y, hY, hW⟩ := h
  exact readK_chernoff_abs_sub_ge_onProbSpace hX hIndep (Nat.cast_pos.mpr hk) hε
    hY.measurable hY.mem_Icc hY.dependsOn (fun s ↦ by exact_mod_cast hY.card_filter_le s) hW

/-- Identical-mean interval-complement form of the read-$k$ Chernoff bound on `(Ω, P)`. -/
theorem IsReadKOnProbSpace.measureReal_notMem_Icc_le (h : IsReadKOnProbSpace P X k J T W)
    (hk : 0 < k) {μ₀ ε : ℝ} (hmean : ∀ i ∈ J, ∫ ω, W i ω ∂P = μ₀) (hε : 0 ≤ ε) :
    P.real
      {ω | (∑ i ∈ J, W i ω) ∉ Set.Icc ((μ₀ - ε) * (J.card : ℝ)) ((μ₀ + ε) * (J.card : ℝ))} ≤
      2 * Real.exp (-2 * ε ^ 2 * (J.card : ℝ) / (k : ℝ)) := by
  have : IsProbabilityMeasure P := h.2.1.isProbabilityMeasure
  have hsum_mean : ∑ i ∈ J, ∫ ω, W i ω ∂P = μ₀ * (J.card : ℝ) := by
    rw [Finset.sum_congr rfl hmean, Finset.sum_const, nsmul_eq_mul, mul_comm]
  refine (measureReal_mono fun ω hω ↦ ?_).trans (h.measureReal_abs_sub_ge_le hk hε)
  simp only [Set.mem_ofPred_eq, Set.mem_Icc, not_and_or, not_le] at hω ⊢; rw [hsum_mean]
  rcases hω with hlt | hgt <;> [exact le_trans (by linarith) (neg_le_abs _);
    exact le_trans (by linarith) (le_abs_self _)]

/-- One-sided lower-tail read-$k$ Chernoff bound on `(Ω, P)` when `μ₀ ≤ E[W i]` for all `i ∈ J`. -/
theorem IsReadKOnProbSpace.measureReal_sum_le_of_mean_ge (h : IsReadKOnProbSpace P X k J T W)
    (hk : 0 < k) {μ₀ ε : ℝ} (hmean : ∀ i ∈ J, μ₀ ≤ ∫ ω, W i ω ∂P) (hε : 0 ≤ ε) :
    P.real {ω | ∑ i ∈ J, W i ω ≤ (μ₀ - ε) * (J.card : ℝ)} ≤
      Real.exp (-2 * ε ^ 2 * (J.card : ℝ) / (k : ℝ)) := by
  obtain ⟨hX, hIndep, Y, hY, hW⟩ := h
  exact readK_chernoff_sum_le_of_mean_ge_onProbSpace hX hIndep (Nat.cast_pos.mpr hk) hε
    hY.measurable hY.mem_Icc hY.dependsOn (fun s ↦ by exact_mod_cast hY.card_filter_le s) hW hmean

/-- One-sided upper-tail read-$k$ Chernoff bound on `(Ω, P)` when `E[W i] ≤ μ₀` for all `i ∈ J`. -/
theorem IsReadKOnProbSpace.measureReal_sum_ge_of_mean_le (h : IsReadKOnProbSpace P X k J T W)
    (hk : 0 < k) {μ₀ ε : ℝ} (hmean : ∀ i ∈ J, ∫ ω, W i ω ∂P ≤ μ₀) (hε : 0 ≤ ε) :
    P.real {ω | (μ₀ + ε) * (J.card : ℝ) ≤ ∑ i ∈ J, W i ω} ≤
      Real.exp (-2 * ε ^ 2 * (J.card : ℝ) / (k : ℝ)) := by
  have : IsProbabilityMeasure P := h.2.1.isProbabilityMeasure
  have hsum : ∑ i ∈ J, ∫ ω, W i ω ∂P ≤ μ₀ * (J.card : ℝ) := by
    calc ∑ i ∈ J, ∫ ω, W i ω ∂P ≤ ∑ _i ∈ J, μ₀ := Finset.sum_le_sum hmean
      _ = μ₀ * (J.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  refine (measureReal_mono fun ω hω ↦ ?_).trans
    (subgaussian_upper_tail (Nat.cast_nonneg _) (Nat.cast_pos.mpr hk) hε
      h.hasSubgaussianMGF_sum_sub)
  simp only [Set.mem_ofPred_eq] at hω ⊢; linarith

end ReadKOnProbTails

section ReadKPiTails
variable {S ι : Type*} [Fintype S] [DecidableEq S] {α : S → Type*} [∀ s, MeasurableSpace (α s)]
  (μ : ∀ s, Measure (α s)) [∀ s, IsProbabilityMeasure (μ s)] {k : ℕ} {J : Finset ι}
  {T : ι → Finset S} {Y : ι → (∀ s, α s) → ℝ}

/-- Upper-tail Gavinsky–Lovett–Saks–Srinivasan Chernoff bound for an `IsReadKFamily`. -/
theorem IsReadKFamily.measureReal_sum_sub_ge_le (h : IsReadKFamily k J T Y) (hk : 0 < k)
    {ε : ℝ} (hε : 0 ≤ ε) : (Measure.pi μ).real
      {x | ε * (J.card : ℝ) ≤ (∑ i ∈ J, Y i x) - ∑ i ∈ J, ∫ y, Y i y ∂Measure.pi μ} ≤
      Real.exp (-2 * ε ^ 2 * (J.card : ℝ) / (k : ℝ)) :=
  subgaussian_upper_tail (Nat.cast_nonneg _) (Nat.cast_pos.mpr hk) hε
    (h.hasSubgaussianMGF_sum_sub μ)

/-- Lower-tail Gavinsky–Lovett–Saks–Srinivasan Chernoff bound for an `IsReadKFamily`. -/
theorem IsReadKFamily.measureReal_sum_sub_le_le (h : IsReadKFamily k J T Y) (hk : 0 < k)
    {ε : ℝ} (hε : 0 ≤ ε) : (Measure.pi μ).real
      {x | (∑ i ∈ J, Y i x) - (∑ i ∈ J, ∫ y, Y i y ∂Measure.pi μ) ≤ -ε * (J.card : ℝ)} ≤
      Real.exp (-2 * ε ^ 2 * (J.card : ℝ) / (k : ℝ)) := by
  refine (measureReal_mono fun x hx ↦ ?_).trans (subgaussian_upper_tail (Nat.cast_nonneg _)
    (Nat.cast_pos.mpr hk) hε (h.hasSubgaussianMGF_sum_sub μ).neg)
  simp only [Set.mem_ofPred_eq, Pi.neg_apply] at hx ⊢; linarith

/-- **Two-sided Gavinsky–Lovett–Saks–Srinivasan read-$k$ Chernoff bound** on `Measure.pi μ`. -/
theorem IsReadKFamily.measureReal_abs_sub_ge_le (h : IsReadKFamily k J T Y) (hk : 0 < k)
    {ε : ℝ} (hε : 0 ≤ ε) : (Measure.pi μ).real
      {x | ε * (J.card : ℝ) ≤ |(∑ i ∈ J, Y i x) - ∑ i ∈ J, ∫ y, Y i y ∂Measure.pi μ|} ≤
      2 * Real.exp (-2 * ε ^ 2 * (J.card : ℝ) / (k : ℝ)) :=
  (h.isReadKOnProbSpace_pi μ).measureReal_abs_sub_ge_le hk hε

/-- Identical-mean interval-complement form of the read-$k$ Chernoff bound on `Measure.pi μ`. -/
theorem IsReadKFamily.measureReal_notMem_Icc_le (h : IsReadKFamily k J T Y) (hk : 0 < k)
    {μ₀ ε : ℝ} (hmean : ∀ i ∈ J, ∫ y, Y i y ∂Measure.pi μ = μ₀) (hε : 0 ≤ ε) :
    (Measure.pi μ).real
      {x | (∑ i ∈ J, Y i x) ∉ Set.Icc ((μ₀ - ε) * (J.card : ℝ)) ((μ₀ + ε) * (J.card : ℝ))} ≤
      2 * Real.exp (-2 * ε ^ 2 * (J.card : ℝ) / (k : ℝ)) :=
  (h.isReadKOnProbSpace_pi μ).measureReal_notMem_Icc_le hk hmean hε

/-- One-sided lower-tail read-$k$ Chernoff bound on `Measure.pi μ` when `μ₀ ≤ E[Y i]` (`i ∈ J`). -/
theorem IsReadKFamily.measureReal_sum_le_of_mean_ge (h : IsReadKFamily k J T Y) (hk : 0 < k)
    {μ₀ ε : ℝ} (hmean : ∀ i ∈ J, μ₀ ≤ ∫ y, Y i y ∂Measure.pi μ) (hε : 0 ≤ ε) :
    (Measure.pi μ).real {x | ∑ i ∈ J, Y i x ≤ (μ₀ - ε) * (J.card : ℝ)} ≤
      Real.exp (-2 * ε ^ 2 * (J.card : ℝ) / (k : ℝ)) :=
  (h.isReadKOnProbSpace_pi μ).measureReal_sum_le_of_mean_ge hk hmean hε

/-- One-sided upper-tail read-$k$ Chernoff bound on `Measure.pi μ` when `E[Y i] ≤ μ₀` (`i ∈ J`). -/
theorem IsReadKFamily.measureReal_sum_ge_of_mean_le (h : IsReadKFamily k J T Y) (hk : 0 < k)
    {μ₀ ε : ℝ} (hmean : ∀ i ∈ J, ∫ y, Y i y ∂Measure.pi μ ≤ μ₀) (hε : 0 ≤ ε) :
    (Measure.pi μ).real {x | (μ₀ + ε) * (J.card : ℝ) ≤ ∑ i ∈ J, Y i x} ≤
      Real.exp (-2 * ε ^ 2 * (J.card : ℝ) / (k : ℝ)) :=
  (h.isReadKOnProbSpace_pi μ).measureReal_sum_ge_of_mean_le hk hmean hε

end ReadKPiTails

end ReadKChernoff

/-! ### Disjoint-block independence, Rademacher sign products, and anti-concentration -/

section RademacherAntiConcentration

/-- **Disjoint-block independence**: if `X : ∀ u : U, Ω → α u` is a mutually independent family of
a.e.-measurable random variables on `(Ω, P)`, `B : ι → Finset U` is a pairwise-disjoint family of
finite coordinate subsets, and `f i : (∀ u : ↥(B i), α u) → β i` is measurable for each `i`, then
the block observables `fun i ω ↦ f i (fun u ↦ X u.1 ω)` are mutually independent. -/
theorem iIndepFun_block_comp {Ω U ι : Type*} [MeasurableSpace Ω] {α : U → Type*}
    [∀ u, MeasurableSpace (α u)] {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    {P : Measure Ω} {X : ∀ u : U, Ω → α u} (hX : ∀ u, AEMeasurable (X u) P)
    (hIndep : iIndepFun X P) (B : ι → Finset U) (hDisj : Pairwise fun i j ↦ Disjoint (B i) (B j))
    (f : ∀ i : ι, (∀ u : ↥(B i), α u) → β i) (hf : ∀ i, Measurable (f i)) :
    iIndepFun (fun i ω ↦ f i (fun u ↦ X u.1 ω)) P := by
  classical
  have : IsProbabilityMeasure P := hIndep.isProbabilityMeasure
  let X' : ∀ u : U, Ω → α u := fun u ↦ (hX u).mk (X u)
  have hX'_meas : ∀ u, Measurable (X' u) := fun u ↦ (hX u).measurable_mk
  have hIndep' : iIndepFun X' P := hIndep.congr fun u ↦ (hX u).ae_eq_mk
  let Y' : ∀ i : ι, Ω → ∀ u : ↥(B i), α u := fun i ω u ↦ X' u.1 ω
  have hY'_indep : iIndepFun Y' P := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro F sets hsets
    induction F using Finset.induction_on with
    | empty => simp
    | insert i₀ F hi₀ ih =>
      have hdisj_bi : Disjoint (B i₀) (F.biUnion B) :=
        Finset.disjoint_left.mpr fun u hu₀ huF ↦ by
          obtain ⟨j, hjF, huj⟩ := Finset.mem_biUnion.mp huF
          exact Finset.disjoint_left.mp (hDisj (by rintro rfl; exact hi₀ hjF)) hu₀ huj
      have hind_pair := hIndep'.indepFun_finset (B i₀) (F.biUnion B) hdisj_bi hX'_meas
      let proj : ∀ j : ↥F, (∀ u : ↥(F.biUnion B), α u) → (∀ u : ↥(B j.1), α u) :=
        fun j z u ↦ z ⟨u.1, Finset.mem_biUnion.mpr ⟨j.1, j.2, u.2⟩⟩
      let T₂ : Set (∀ u : ↥(F.biUnion B), α u) := ⋂ j : ↥F, proj j ⁻¹' sets j.1
      have hT₂ : MeasurableSet T₂ := MeasurableSet.iInter fun j ↦
        (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
          (hsets j.1 (Finset.mem_insert_of_mem j.2))
      have hpre : (fun ω (u : ↥(F.biUnion B)) ↦ X' u.1 ω) ⁻¹' T₂ =
          ⋂ j ∈ F, Y' j ⁻¹' sets j := by ext ω; simp [T₂, proj, Y']
      have hmul := hind_pair.measure_inter_preimage_eq_mul (sets i₀) T₂
        (hsets i₀ (Finset.mem_insert_self i₀ F)) hT₂
      change P (Y' i₀ ⁻¹' sets i₀ ∩ (fun ω (u : ↥(F.biUnion B)) ↦ X' u.1 ω) ⁻¹' T₂) =
        P (Y' i₀ ⁻¹' sets i₀) * P ((fun ω (u : ↥(F.biUnion B)) ↦ X' u.1 ω) ⁻¹' T₂) at hmul
      rw [hpre] at hmul; rw [Finset.set_biInter_insert, hmul,
        ih (fun j hj ↦ hsets j (Finset.mem_insert_of_mem hj)), Finset.prod_insert hi₀]
  refine (hY'_indep.comp f hf).congr fun i ↦ ?_
  filter_upwards [eventually_all.mpr fun u : ↥(B i) ↦ (hX u.1).ae_eq_mk.symm] with ω hω
  exact congrArg (f i) (funext hω)

/-- **Conditioning anti-concentration under independence**: if `U` and `V` are independent real
random variables on `(Ω, P)` and every point mass of `U` has probability at most `α` (`0 ≤ α`), then
`P(U + V = d) ≤ α` for every `d : ℝ`. -/
theorem measureReal_add_eq_le_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U V : Ω → ℝ} (hUV : IndepFun U V P)
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) {α : ℝ} (hα : 0 ≤ α)
    (hbound : ∀ c : ℝ, P.real {ω | U ω = c} ≤ α) (d : ℝ) : P.real {ω | U ω + V ω = d} ≤ α := by
  let μU := P.map U; let μV := P.map V
  have : IsProbabilityMeasure μU := (HasLaw.isProbabilityMeasure_iff ⟨hU, rfl⟩).mp inferInstance
  have : IsProbabilityMeasure μV := (HasLaw.isProbabilityMeasure_iff ⟨hV, rfl⟩).mp inferInstance
  let E : Set (ℝ × ℝ) := {p | p.1 + p.2 = d}
  have hE : MeasurableSet E :=
    measurableSet_eq_fun (measurable_fst.add measurable_snd) measurable_const
  have hle : P {ω | U ω + V ω = d} ≤ ENNReal.ofReal α := by
    rw [show P {ω | U ω + V ω = d} = (μU.prod μV) E by
        rw [← hUV.map_prod_eq_prod_map_map hU hV,
          Measure.map_apply_of_aemeasurable (hU.prodMk hV) hE]; rfl, Measure.prod_apply_symm hE]
    refine (lintegral_mono fun v ↦ ?_).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
    dsimp only [μU]
    rw [show (fun u : ℝ ↦ (u, v)) ⁻¹' E = {d - v} by ext u; simp [E, eq_sub_iff_add_eq],
      Measure.map_apply_of_aemeasurable hU (measurableSet_singleton (d - v)),
      ← ENNReal.ofReal_toReal (measure_ne_top P _)]
    exact ENNReal.ofReal_le_ofReal (hbound (d - v))
  exact ENNReal.toReal_le_of_le_ofReal hα hle

/-- **Sum anti-concentration for mutually independent families**: if `(X i)_{i ∈ I}` is a mutually
independent family of a.e.-measurable real random variables and some `i₀ ∈ I` satisfies
`∀ c, P(X i₀ = c) ≤ α` (`0 ≤ α`), then `P(∑ i ∈ I, X i = d) ≤ α` for every `d : ℝ`. -/
theorem measureReal_sum_eq_le_of_indep {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {I : Finset ι} {X : ι → Ω → ℝ} (hIndep : iIndepFun (I.restrict X) P)
    (hMeas : ∀ _i ∈ I, AEMeasurable (X _i) P) {i₀ : ι} (hi₀ : i₀ ∈ I) {α : ℝ} (hα : 0 ≤ α)
    (hbound : ∀ c : ℝ, P.real {ω | X i₀ ω = c} ≤ α) (d : ℝ) :
    P.real {ω | ∑ i ∈ I, X i ω = d} ≤ α := by
  classical
  have : IsProbabilityMeasure P := hIndep.isProbabilityMeasure
  let j₀ : ↥I := ⟨i₀, hi₀⟩; let S : Finset ↥I := Finset.univ.erase j₀
  have hind_sum := hIndep.indepFun_finsetSum_of_notMem₀ (fun j ↦ hMeas j.1 j.2)
    (Finset.notMem_erase j₀ Finset.univ)
  have hsum_eq : ∀ ω, ∑ i ∈ I, X i ω = X i₀ ω + (∑ j ∈ S, I.restrict X j) ω := fun ω ↦ by
    rw [Finset.sum_apply, ← Finset.sum_coe_sort I (fun i ↦ X i ω)]
    exact (Finset.add_sum_erase (s := (Finset.univ : Finset ↥I))
      (f := fun j : ↥I ↦ X j.1 ω) (Finset.mem_univ j₀)).symm
  rw [show {ω | ∑ i ∈ I, X i ω = d} = {ω | X i₀ ω + (∑ j ∈ S, I.restrict X j) ω = d}
    from Set.ext fun ω ↦ by simp [hsum_eq ω]]
  exact measureReal_add_eq_le_of_indepFun hind_sum.symm (hMeas i₀ hi₀)
    (S.aemeasurable_sum fun j _ ↦ hMeas j.1 j.2) hα hbound d

/-- Specialization of `measureReal_sum_eq_le_of_indep` to `α = 1 / 2` and target `0` under global
`iIndepFun X P`. -/
theorem measureReal_sum_eq_zero_le_half_of_indep {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {I : Finset ι} {X : ι → Ω → ℝ} (hIndep : iIndepFun X P)
    (hMeas : ∀ _i ∈ I, AEMeasurable (X _i) P) {i₀ : ι} (hi₀ : i₀ ∈ I)
    (hbound : ∀ c : ℝ, P.real {ω | X i₀ ω = c} ≤ 1 / 2) :
    P.real {ω | ∑ i ∈ I, X i ω = 0} ≤ 1 / 2 :=
  measureReal_sum_eq_le_of_indep (hIndep.restrict I) hMeas hi₀ (by norm_num) hbound 0

/-- Every singleton under `rademacherMeasure` has real mass at most `1 / 2`. -/
theorem rademacherMeasure_real_singleton_le_half (c : ℝ) : rademacherMeasure.real {c} ≤ 1 / 2 := by
  rw [measureReal_def, rademacherMeasure_singleton]; split_ifs <;> norm_num

/-- Point-mass anti-concentration of a Rademacher random variable: `P(R = c) ≤ 1 / 2`. -/
theorem measureReal_rademacher_eq_le_half {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {R : Ω → ℝ} (hR : HasLaw R rademacherMeasure P) (c : ℝ) : P.real {ω | R ω = c} ≤ 1 / 2 := by
  rw [hR.measureReal_eq (p := (· = c)) (measurableSet_singleton c)]
  exact rademacherMeasure_real_singleton_le_half c

/-- Point-mass anti-concentration of a nonzero scalar multiple of a Rademacher random variable. -/
theorem measureReal_const_mul_rademacher_eq_le_half {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {R : Ω → ℝ} (hR : HasLaw R rademacherMeasure P) {a : ℝ} (ha : a ≠ 0) (c : ℝ) :
    P.real {ω | a * R ω = c} ≤ 1 / 2 := by
  rw [show {ω | a * R ω = c} = {ω | R ω = c / a} from
    Set.ext fun _ ↦ by simp [mul_comm a, eq_div_iff ha]]
  exact measureReal_rademacher_eq_le_half hR (c / a)

/-- Shifted Rademacher anti-concentration: if `R` has law `rademacherMeasure` and is independent of
`V`, then `P(R + V = c) ≤ 1 / 2` for every `c : ℝ`. -/
theorem measureReal_rademacher_add_eq_le_half {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {R V : Ω → ℝ} (hR : HasLaw R rademacherMeasure P) (hV : AEMeasurable V P)
    (hRV : IndepFun R V P) (c : ℝ) : P.real {ω | R ω + V ω = c} ≤ 1 / 2 := by
  have : IsProbabilityMeasure P := hR.isProbabilityMeasure
  exact measureReal_add_eq_le_of_indepFun hRV hR.aemeasurable hV (by norm_num)
    (measureReal_rademacher_eq_le_half hR) c

/-- **Anti-concentration of nonempty sums of independent Rademacher random variables**: if `I` is
nonempty and `(R i)_{i ∈ I}` are mutually independent Rademacher random variables on `(Ω, P)`, then
`P(∑ i ∈ I, R i = 0) ≤ 1 / 2`. -/
theorem measureReal_sum_rademacher_eq_zero_le_half {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {I : Finset ι} (hI : I.Nonempty) {R : ι → Ω → ℝ}
    (hIndep : iIndepFun (I.restrict R) P) (hLaw : ∀ _i ∈ I, HasLaw (R _i) rademacherMeasure P) :
    P.real {ω | ∑ i ∈ I, R i ω = 0} ≤ 1 / 2 := by
  obtain ⟨i₀, hi₀⟩ := hI; exact measureReal_sum_eq_le_of_indep hIndep
    (fun i hi ↦ (hLaw i hi).aemeasurable) hi₀ (by norm_num)
    (measureReal_rademacher_eq_le_half (hLaw i₀ hi₀)) 0

/-- Non-vanishing probability lower bound `1 / 2 ≤ P(∑ i ∈ I, R i ≠ 0)` for a nonempty sum of
mutually independent Rademacher random variables. -/
theorem half_le_measureReal_sum_rademacher_ne_zero {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {I : Finset ι} (hI : I.Nonempty) {R : ι → Ω → ℝ}
    (hIndep : iIndepFun (I.restrict R) P) (hLaw : ∀ _i ∈ I, HasLaw (R _i) rademacherMeasure P) :
    1 / 2 ≤ P.real {ω | ∑ i ∈ I, R i ω ≠ 0} := by
  have : IsProbabilityMeasure P := hIndep.isProbabilityMeasure
  have hsum_meas : AEMeasurable (fun ω ↦ ∑ i ∈ I, R i ω) P :=
    Finset.aemeasurable_fun_sum I fun i hi ↦ (hLaw i hi).aemeasurable
  have hzero_null : NullMeasurableSet {ω | ∑ i ∈ I, R i ω = 0} P :=
    hsum_meas.nullMeasurable (measurableSet_singleton 0)
  have hle := measureReal_sum_rademacher_eq_zero_le_half hI hIndep hLaw
  change 1 / 2 ≤ P.real ({ω | ∑ i ∈ I, R i ω = 0}ᶜ)
  rw [probReal_compl_eq_one_sub₀ hzero_null]; linarith

/-- **Joint law invariance of a Rademacher variable multiplied by an independent `{±1}` sign**: if
`X` has law `rademacherMeasure` and is independent of `Z : Ω → β`, and `φ : β → ℝ` is measurable
with `φ (Z ω) ∈ {1, -1}` a.e., then `(X * (φ ∘ Z), Z)` has law `rademacherMeasure.prod (P.map Z)`.
-/
theorem map_rademacher_mul_sign_prod_eq {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {P : Measure Ω} {X : Ω → ℝ} {Z : Ω → β} {φ : β → ℝ}
    (hX : HasLaw X rademacherMeasure P) (hZ : AEMeasurable Z P) (hXZ : IndepFun X Z P)
    (hφ : Measurable φ) (hsign : ∀ᵐ ω ∂P, φ (Z ω) = 1 ∨ φ (Z ω) = -1) :
    P.map (fun ω ↦ (X ω * φ (Z ω), Z ω)) = rademacherMeasure.prod (P.map Z) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure; let ν := P.map Z
  have : IsProbabilityMeasure ν := (HasLaw.isProbabilityMeasure_iff ⟨hZ, rfl⟩).mp inferInstance
  let ψ : ℝ × β → ℝ × β := fun p ↦ (p.1 * φ p.2, p.2)
  have hψ : Measurable ψ := (measurable_fst.mul (hφ.comp measurable_snd)).prodMk measurable_snd
  rw [show (fun ω ↦ (X ω * φ (Z ω), Z ω)) = ψ ∘ fun ω ↦ (X ω, Z ω) from rfl,
    ← AEMeasurable.map_map_of_aemeasurable hψ.aemeasurable (hX.aemeasurable.prodMk hZ),
    hXZ.map_prod_eq_prod_map_map hX.aemeasurable hZ, hX.map_eq]
  have hsign_ν : ∀ᵐ z ∂ν, φ z = 1 ∨ φ z = -1 := (ae_map_iff hZ ((measurableSet_eq_fun hφ
    measurable_const).union (measurableSet_eq_fun hφ measurable_const))).mpr hsign
  refine (Measure.prod_eq fun A B hA hB ↦ ?_).symm
  rw [Measure.map_apply hψ (hA.prod hB), Measure.prod_apply_symm (hψ (hA.prod hB))]
  have hae_slice : (fun z : β ↦ rademacherMeasure ((fun x : ℝ ↦ (x, z)) ⁻¹' (ψ ⁻¹' (A ×ˢ B))))
      =ᵐ[ν] Set.indicator B (fun _ ↦ rademacherMeasure A) := by
    filter_upwards [hsign_ν] with z hz; by_cases hzB : z ∈ B
    · rw [Set.indicator_of_mem hzB]; rcases hz with hz1 | hzn1
      · rw [show (fun x : ℝ ↦ (x, z)) ⁻¹' (ψ ⁻¹' (A ×ˢ B)) = A by ext x; simp [ψ, hzB, hz1]]
      · rw [show (fun x : ℝ ↦ (x, z)) ⁻¹' (ψ ⁻¹' (A ×ˢ B)) = (fun x : ℝ ↦ -x) ⁻¹' A by
            ext x; simp [ψ, hzB, hzn1], ← Measure.map_apply measurable_neg hA,
          rademacherMeasure_map_neg]
    · rw [Set.indicator_of_notMem hzB,
        show (fun x : ℝ ↦ (x, z)) ⁻¹' (ψ ⁻¹' (A ×ˢ B)) = ∅ by ext x; simp [ψ, hzB], measure_empty]
  rw [lintegral_congr_ae hae_slice, lintegral_indicator_const hB]

/-- Multiplying a Rademacher variable `X` by an independent `{±1}`-valued factor `φ ∘ Z` preserves
both `HasLaw · rademacherMeasure P` and independence from `Z`. -/
theorem hasLaw_and_indepFun_rademacher_mul_sign {Ω β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] {P : Measure Ω} {X : Ω → ℝ} {Z : Ω → β} {φ : β → ℝ}
    (hX : HasLaw X rademacherMeasure P) (hZ : AEMeasurable Z P) (hXZ : IndepFun X Z P)
    (hφ : Measurable φ) (hsign : ∀ᵐ ω ∂P, φ (Z ω) = 1 ∨ φ (Z ω) = -1) :
    HasLaw (fun ω ↦ X ω * φ (Z ω)) rademacherMeasure P ∧
      IndepFun (fun ω ↦ X ω * φ (Z ω)) Z P := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have : IsProbabilityMeasure (P.map Z) :=
    (HasLaw.isProbabilityMeasure_iff ⟨hZ, rfl⟩).mp inferInstance
  have hprod := map_rademacher_mul_sign_prod_eq hX hZ hXZ hφ hsign
  have hW_meas : AEMeasurable (fun ω ↦ X ω * φ (Z ω)) P :=
    hX.aemeasurable.mul (hφ.comp_aemeasurable hZ)
  have hlaw : HasLaw (fun ω ↦ X ω * φ (Z ω)) rademacherMeasure P := ⟨hW_meas, by
    change P.map (Prod.fst ∘ fun ω ↦ (X ω * φ (Z ω), Z ω)) = rademacherMeasure
    rw [← AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (hW_meas.prodMk hZ),
      hprod, Measure.map_fst_prod, measure_univ, one_smul]⟩
  exact ⟨hlaw, (indepFun_iff_map_prod_eq_prod_map_map hW_meas hZ).mpr (hlaw.map_eq ▸ hprod)⟩

/-- For an i.i.d. Rademacher family `b : U → Ω → ℝ` and any two distinct indices `u₁ ≠ u₂`, the
product `b u₁ * b u₂` has law `rademacherMeasure`. -/
theorem hasLaw_rademacher_mul_of_ne {Ω U : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {b : U → Ω → ℝ} (hIndep : iIndepFun b P) (hLaw : ∀ u, HasLaw (b u) rademacherMeasure P)
    {u₁ u₂ : U} (hne : u₁ ≠ u₂) : HasLaw (fun ω ↦ b u₁ ω * b u₂ ω) rademacherMeasure P :=
  (hasLaw_and_indepFun_rademacher_mul_sign (hLaw u₁) (hLaw u₂).aemeasurable (hIndep.indepFun hne)
    measurable_id (ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (hLaw u₂).map_eq)).1

/-- If `b : U → Ω → ℝ` is an i.i.d. Rademacher family, `u₁ ∉ S`, and `u₂ ≠ u₁` (even when `u₂ ∈ S`),
`b u₁ * b u₂` has law `rademacherMeasure` and is independent of `fun ω (s : ↥S) ↦ b s.1 ω`. -/
theorem indepFun_rademacher_mul_finset_of_notMem {Ω U : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {b : U → Ω → ℝ} (hIndep : iIndepFun b P) (hLaw : ∀ u, HasLaw (b u) rademacherMeasure P)
    {S : Finset U} {u₁ u₂ : U} (hu₁ : u₁ ∉ S) (hne : u₂ ≠ u₁) :
    HasLaw (fun ω ↦ b u₁ ω * b u₂ ω) rademacherMeasure P ∧
      IndepFun (fun ω ↦ b u₁ ω * b u₂ ω) (fun ω (s : ↥S) ↦ b s.1 ω) P := by
  classical
  have : IsProbabilityMeasure P := hIndep.isProbabilityMeasure
  refine ⟨hasLaw_rademacher_mul_of_ne hIndep hLaw hne.symm, ?_⟩; by_cases hu₂ : u₂ ∈ S
  · let Z : Ω → ∀ s : ↥S, ℝ := fun ω s ↦ b s.1 ω
    have hZ : AEMeasurable Z P := AEMeasurable.of_eval fun s ↦ (hLaw s.1).aemeasurable
    have hind_set := hIndep.indepFun_finset₀ {u₁} S (Finset.disjoint_singleton_left.mpr hu₁)
      fun u ↦ (hLaw u).aemeasurable
    exact (hasLaw_and_indepFun_rademacher_mul_sign (hLaw u₁) hZ
      (hind_set.comp (measurable_pi_apply (⟨u₁, Finset.mem_singleton_self u₁⟩ : ↥({u₁} : Finset U)))
        measurable_id) (measurable_pi_apply (⟨u₂, hu₂⟩ : ↥S))
      (ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (hLaw u₂).map_eq)).2
  · have hdisj : Disjoint ({u₁, u₂} : Finset U) S := Finset.disjoint_left.mpr fun u hu ↦ by
      rcases Finset.mem_insert.mp hu with rfl | hu' <;>
        [exact hu₁; exact Finset.mem_singleton.mp hu' ▸ hu₂]
    have hind_set := hIndep.indepFun_finset₀ {u₁, u₂} S hdisj fun u ↦ (hLaw u).aemeasurable
    let j₁ : ↥({u₁, u₂} : Finset U) := ⟨u₁, Finset.mem_insert_self u₁ {u₂}⟩
    let j₂ : ↥({u₁, u₂} : Finset U) := ⟨u₂, Finset.mem_insert_of_mem (Finset.mem_singleton_self u₂)⟩
    exact hind_set.comp ((measurable_pi_apply j₁).mul (measurable_pi_apply j₂)) measurable_id

/-- **Universal anti-concentration of sums of two Rademacher pair-products**: for any i.i.d.
Rademacher family `b : U → Ω → ℝ` and any indices `u₁ ≠ u₂` and `u₃ ≠ u₄` (whether the two pairs
are disjoint, overlap in one element, or coincide up to order),
`P(b u₁ * b u₂ + b u₃ * b u₄ = c) ≤ 1 / 2` for every `c : ℝ`. -/
theorem measureReal_rademacher_pair_mul_add_eq_le_half {Ω U : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {b : U → Ω → ℝ} (hIndep : iIndepFun b P)
    (hLaw : ∀ u, HasLaw (b u) rademacherMeasure P)
    {u₁ u₂ u₃ u₄ : U} (hne₁₂ : u₁ ≠ u₂) (hne₃₄ : u₃ ≠ u₄) (c : ℝ) :
    P.real {ω | b u₁ ω * b u₂ ω + b u₃ ω * b u₄ ω = c} ≤ 1 / 2 := by
  classical
  have haux : ∀ {x₁ x₂ x₃ x₄ : U}, x₁ ≠ x₂ → x₁ ∉ ({x₃, x₄} : Finset U) →
      P.real {ω | b x₁ ω * b x₂ ω + b x₃ ω * b x₄ ω = c} ≤ 1 / 2 := by
    intro x₁ x₂ x₃ x₄ hx12 hx1_not; let S : Finset U := insert x₂ {x₃, x₄}
    have hx₁S : x₁ ∉ S := fun hx₁ ↦ by
      rcases Finset.mem_insert.mp hx₁ with rfl | hx₁' <;> [exact hx12 rfl; exact hx1_not hx₁']
    obtain ⟨hlaw12, hindS⟩ := indepFun_rademacher_mul_finset_of_notMem hIndep hLaw hx₁S hx12.symm
    let j₃ : ↥S := ⟨x₃, Finset.mem_insert_of_mem (Finset.mem_insert_self x₃ {x₄})⟩
    let j₄ : ↥S := ⟨x₄, Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self x₄))⟩
    exact measureReal_rademacher_add_eq_le_half hlaw12
      ((hLaw x₃).aemeasurable.mul (hLaw x₄).aemeasurable)
      (hindS.comp measurable_id ((measurable_pi_apply j₃).mul (measurable_pi_apply j₄))) c
  by_cases h1 : u₁ ∉ ({u₃, u₄} : Finset U)
  · exact haux hne₁₂ h1
  · by_cases h2 : u₂ ∉ ({u₃, u₄} : Finset U)
    · rw [show {ω | b u₁ ω * b u₂ ω + b u₃ ω * b u₄ ω = c} =
          {ω | b u₂ ω * b u₁ ω + b u₃ ω * b u₄ ω = c} from
        Set.ext fun ω ↦ by simp [mul_comm (b u₁ ω) (b u₂ ω)]]; exact haux hne₁₂.symm h2
    · push Not at h1 h2
      have hpair : (u₁ = u₃ ∧ u₂ = u₄) ∨ (u₁ = u₄ ∧ u₂ = u₃) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h1 with rfl | rfl <;> rcases h2 with h2a | h2b <;>
          first | exact False.elim (hne₁₂ h2a.symm) | exact False.elim (hne₁₂ h2b.symm) |
            exact Or.inl ⟨rfl, h2b⟩ | exact Or.inr ⟨rfl, h2a⟩
      rw [show {ω | b u₁ ω * b u₂ ω + b u₃ ω * b u₄ ω = c} = {ω | 2 * (b u₁ ω * b u₂ ω) = c} by
        ext ω; rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          (simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith)]
      exact measureReal_const_mul_rademacher_eq_le_half
        (hasLaw_rademacher_mul_of_ne hIndep hLaw hne₁₂) two_ne_zero c

/-- **Conditional non-vanishing Chernoff bound**: if `(Z i)_{i ∈ J}` are mutually independent random
variables with point masses `≤ 1 / 2` and `(Z i)_{i ∈ J}` is independent of `(V i)_{i ∈ J}`, then
`P(#{i ∈ J | Z i + V i ≠ 0} ≤ (1 / 2 - ε) |J|) ≤ exp (-2 * ε ^ 2 * |J|)` for every `0 ≤ ε`. -/
theorem measureReal_card_add_ne_zero_le_of_indep {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {J : Finset ι} {Z V : ι → Ω → ℝ} (hZ_meas : ∀ _i ∈ J, AEMeasurable (Z _i) P)
    (hV_meas : ∀ _i ∈ J, AEMeasurable (V _i) P) (hZ_indep : iIndepFun (J.restrict Z) P)
    (hZV_indep : IndepFun (fun ω (i : ↥J) ↦ Z i.1 ω) (fun ω (i : ↥J) ↦ V i.1 ω) P)
    (hAtom : ∀ i ∈ J, ∀ c : ℝ, P.real {ω | Z i ω = c} ≤ 1 / 2) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ((J.filter fun i ↦ Z i ω + V i ω ≠ 0).card : ℝ) ≤ (1 / 2 - ε) * (J.card : ℝ)} ≤
      Real.exp (-2 * ε ^ 2 * (J.card : ℝ)) := by
  classical
  have : IsProbabilityMeasure P := hZ_indep.isProbabilityMeasure
  let ZJ : Ω → ↥J → ℝ := fun ω i ↦ Z i.1 ω; let VJ : Ω → ↥J → ℝ := fun ω i ↦ V i.1 ω
  have hZJ : AEMeasurable ZJ P := AEMeasurable.of_eval fun i ↦ hZ_meas i.1 i.2
  have hVJ : AEMeasurable VJ P := AEMeasurable.of_eval fun i ↦ hV_meas i.1 i.2
  let μZ : ∀ i : ↥J, Measure ℝ := fun i ↦ P.map (Z i.1)
  have : ∀ i : ↥J, IsProbabilityMeasure (μZ i) := fun i ↦
    (HasLaw.isProbabilityMeasure_iff ⟨hZ_meas i.1 i.2, rfl⟩).mp inferInstance
  have : IsProbabilityMeasure (P.map VJ) :=
    (HasLaw.isProbabilityMeasure_iff ⟨hVJ, rfl⟩).mp inferInstance
  let indPair : (↥J → ℝ) × (↥J → ℝ) → ℝ :=
    fun p ↦ ∑ i : ↥J, if p.1 i + p.2 i ≠ 0 then (1 : ℝ) else 0
  let E : Set ((↥J → ℝ) × (↥J → ℝ)) := {p | indPair p ≤ (1 / 2 - ε) * (J.card : ℝ)}
  have hE : MeasurableSet E := measurableSet_le (Finset.measurable_sum Finset.univ fun i _ ↦
    Measurable.ite (measurableSet_eq_fun (((measurable_pi_apply i).comp measurable_fst).add
      ((measurable_pi_apply i).comp measurable_snd)) measurable_const).compl
      measurable_const measurable_const) measurable_const
  have hcard_eq : ∀ ω, ((J.filter fun i ↦ Z i ω + V i ω ≠ 0).card : ℝ) = indPair (ZJ ω, VJ ω) :=
    fun ω ↦ by
      dsimp only [indPair]; rw [Finset.sum_coe_sort J (fun i ↦ if Z i ω + V i ω ≠ 0 then (1 : ℝ)
        else 0), ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hslice : ∀ v : ↥J → ℝ, Measure.pi μZ ((fun z ↦ (z, v)) ⁻¹' E) ≤
      ENNReal.ofReal (Real.exp (-2 * ε ^ 2 * (J.card : ℝ))) := fun v ↦ by
    let Yv : ↥J → (↥J → ℝ) → ℝ := fun i z ↦ if z i + v i ≠ 0 then 1 else 0
    have hread1 : IsReadKFamily 1 Finset.univ (fun i : ↥J ↦ {i}) Yv :=
      IsReadKFamily.of_zero_or_one
        (fun i _ ↦ Measurable.ite (measurableSet_eq_fun ((measurable_pi_apply i).add
          measurable_const) measurable_const).compl measurable_const measurable_const)
        (fun _ _ _ ↦ by dsimp only [Yv]; split_ifs <;> [right; left] <;> rfl)
        (fun i _ _ _ hz ↦ by dsimp only [Yv]; rw [hz i (Finset.mem_singleton_self i)])
        (fun s ↦ Finset.card_le_one.mpr fun a ha b hb ↦ by
          simp only [Finset.mem_filter, Finset.mem_singleton] at ha hb; exact ha.2.symm.trans hb.2)
    have hmean_ge : ∀ i ∈ (Finset.univ : Finset ↥J),
        (1 / 2 : ℝ) ≤ ∫ z, Yv i z ∂Measure.pi μZ := fun i _ ↦ by
      let φi : ℝ → ℝ := fun x ↦ if x + v i ≠ 0 then 1 else 0
      have hφi : Measurable φi := Measurable.ite (measurableSet_eq_fun
        (measurable_id.add measurable_const) measurable_const).compl
        measurable_const measurable_const
      have hset_compl : {x : ℝ | x + v i ≠ 0} = ({-v i} : Set ℝ)ᶜ := by
        ext x; simp [add_eq_zero_iff_eq_neg]
      rw [show Yv i = φi ∘ Function.eval i from rfl,
        (measurePreserving_eval μZ i).hasLaw.integral_comp hφi.aestronglyMeasurable,
        show φi = Set.indicator ({-v i} : Set ℝ)ᶜ 1 from funext fun x ↦ by
          dsimp only [φi]; rw [← hset_compl]; by_cases hx : x + v i ≠ 0 <;> simp [hx],
        integral_indicator_one (measurableSet_singleton (-v i)).compl,
        probReal_compl_eq_one_sub (measurableSet_singleton (-v i))]
      have hmap_atom : (μZ i).real {-v i} = P.real {ω | Z i.1 ω = -v i} := by
        dsimp only [μZ]; rw [map_measureReal_apply_of_aemeasurable (hZ_meas i.1 i.2)
          (measurableSet_singleton (-v i))]; rfl
      linarith [hAtom i.1 i.2 (-v i), hmap_atom]
    have htail := hread1.measureReal_sum_le_of_mean_ge μZ Nat.one_pos hmean_ge hε
    simp only [Finset.card_univ, Fintype.card_coe, Nat.cast_one, div_one] at htail
    rw [show (fun z : ↥J → ℝ ↦ (z, v)) ⁻¹' E =
        {z | ∑ i ∈ (Finset.univ : Finset ↥J), Yv i z ≤ (1 / 2 - ε) * (J.card : ℝ)} from rfl,
      ← ENNReal.ofReal_toReal (measure_ne_top (Measure.pi μZ) _)]
    exact ENNReal.ofReal_le_ofReal htail
  have hle_enn : P {ω | ((J.filter fun i ↦ Z i ω + V i ω ≠ 0).card : ℝ) ≤
      (1 / 2 - ε) * (J.card : ℝ)} ≤ ENNReal.ofReal (Real.exp (-2 * ε ^ 2 * (J.card : ℝ))) := by
    have hmapZ : P.map ZJ = Measure.pi μZ := hZ_indep.map_fun_eq_pi_map fun i : ↥J ↦ hZ_meas i.1 i.2
    rw [show {ω | ((J.filter fun i ↦ Z i ω + V i ω ≠ 0).card : ℝ) ≤ (1 / 2 - ε) * (J.card : ℝ)} =
        (fun ω ↦ (ZJ ω, VJ ω)) ⁻¹' E from Set.ext fun ω ↦ by simp [E, hcard_eq ω],
      ← Measure.map_apply_of_aemeasurable (hZJ.prodMk hVJ) hE,
      hZV_indep.map_prod_eq_prod_map_map hZJ hVJ, hmapZ, Measure.prod_apply_symm hE]
    exact (lintegral_mono hslice).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
  exact ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le hle_enn

/-- Rademacher specialization of `measureReal_card_add_ne_zero_le_of_indep`: if `(Z i)_{i ∈ J}` are
mutually independent Rademacher random variables jointly independent of `(V i)_{i ∈ J}`, then
`P(#{i ∈ J | Z i + V i ≠ 0} ≤ (1 / 2 - ε) |J|) ≤ exp (-2 * ε ^ 2 * |J|)` for `0 ≤ ε`. -/
theorem measureReal_card_rademacher_add_ne_zero_le {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {J : Finset ι} {Z V : ι → Ω → ℝ}
    (hZ_law : ∀ _i ∈ J, HasLaw (Z _i) rademacherMeasure P)
    (hV_meas : ∀ _i ∈ J, AEMeasurable (V _i) P) (hZ_indep : iIndepFun (J.restrict Z) P)
    (hZV_indep : IndepFun (fun ω (i : ↥J) ↦ Z i.1 ω) (fun ω (i : ↥J) ↦ V i.1 ω) P)
    {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ((J.filter fun i ↦ Z i ω + V i ω ≠ 0).card : ℝ) ≤ (1 / 2 - ε) * (J.card : ℝ)} ≤
      Real.exp (-2 * ε ^ 2 * (J.card : ℝ)) :=
  measureReal_card_add_ne_zero_le_of_indep (fun i hi ↦ (hZ_law i hi).aemeasurable) hV_meas
    hZ_indep hZV_indep (fun i hi ↦ measureReal_rademacher_eq_le_half (hZ_law i hi)) hε

end RademacherAntiConcentration

/-! ### Sub-Gaussian Hoeffding tail bounds for centered bounded independent sums -/

section CenteredHoeffding

/-- **Two-sided Hoeffding inequality for centered bounded independent sums**: if `(X i)_{i ∈ I}` are
mutually independent centered random variables satisfying `|X i| ≤ a i` a.e. (`0 ≤ a i`), then for
all `0 ≤ t`, `P(|∑ i ∈ I, X i| ≥ t) ≤ 2 * exp (-t ^ 2 / (2 * ∑ i ∈ I, a i ^ 2))`. -/
theorem measureReal_abs_sum_ge_le_of_indep_centered_abs_le {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {I : Finset ι} {X : ι → Ω → ℝ} {a : ι → ℝ}
    (hIndep : iIndepFun (I.restrict X) P) (hMeas : ∀ _i ∈ I, AEMeasurable (X _i) P)
    (ha : ∀ _i ∈ I, 0 ≤ a _i) (hBdd : ∀ _i ∈ I, ∀ᵐ ω ∂P, |X _i ω| ≤ a _i)
    (hMean : ∀ _i ∈ I, ∫ ω, X _i ω ∂P = 0) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |∑ i ∈ I, X i ω|} ≤ 2 * Real.exp (-t ^ 2 / (2 * ∑ i ∈ I, a i ^ 2)) := by
  have : IsProbabilityMeasure P := hIndep.isProbabilityMeasure
  let c : ↥I → ℝ≥0 := fun j ↦ ⟨a j.1 ^ 2, sq_nonneg (a j.1)⟩
  have hsubG_each : ∀ j ∈ (Finset.univ : Finset ↥I),
      HasSubgaussianMGF (I.restrict X j) (c j) P := fun j _ ↦ by
    have hraw := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
      (hMeas j.1 j.2) ((hBdd j.1 j.2).mono fun _ hω ↦ abs_le.mp hω) (hMean j.1 j.2)
    have hparam : ((‖a j.1 - -a j.1‖₊ / 2) ^ 2 : ℝ≥0) = c j := by
      rw [← NNReal.coe_inj]; simp only [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat,
        coe_nnNorm, Real.norm_eq_abs, sub_neg_eq_add]
      rw [abs_of_nonneg (add_nonneg (ha j.1 j.2) (ha j.1 j.2))]
      change ((a j.1 + a j.1) / 2) ^ 2 = a j.1 ^ 2; ring
    rwa [hparam] at hraw
  have hsubG : HasSubgaussianMGF (fun ω ↦ ∑ i ∈ I, X i ω) (∑ j : ↥I, c j) P :=
    (HasSubgaussianMGF.sum_of_iIndepFun hIndep hsubG_each).congr
      (Eventually.of_forall fun ω ↦ Finset.sum_coe_sort I (fun i ↦ X i ω))
  have hcoe_sum : ((∑ j : ↥I, c j : ℝ≥0) : ℝ) = ∑ i ∈ I, a i ^ 2 := by
    push_cast; exact Finset.sum_coe_sort I (fun i ↦ a i ^ 2)
  set SX : Ω → ℝ := fun ω ↦ ∑ i ∈ I, X i ω
  have h1 := (hsubG.measure_ge_le ht).trans_eq (by rw [hcoe_sum])
  have h2 := (hsubG.neg.measure_ge_le ht).trans_eq (by rw [hcoe_sum])
  rw [show {ω | t ≤ |SX ω|} = {ω | t ≤ SX ω} ∪ {ω | t ≤ (-SX) ω} by ext ω; simp [le_abs]]
  exact (measureReal_union_le _ _).trans (by linarith [h1, h2])

/-- Centered bounded Hoeffding tail bound specialized to summand bounds `a i ∈ [0, 2]`:
`P(|∑ i ∈ I, X i| ≥ t) ≤ 2 * exp (-t ^ 2 / (4 * ∑ i ∈ I, a i))`. -/
theorem measureReal_abs_sum_ge_le_of_indep_centered_abs_le_two {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {I : Finset ι} {X : ι → Ω → ℝ} {a : ι → ℝ}
    (hIndep : iIndepFun (I.restrict X) P) (hMeas : ∀ _i ∈ I, AEMeasurable (X _i) P)
    (ha : ∀ _i ∈ I, a _i ∈ Set.Icc (0 : ℝ) 2) (hBdd : ∀ _i ∈ I, ∀ᵐ ω ∂P, |X _i ω| ≤ a _i)
    (hMean : ∀ _i ∈ I, ∫ ω, X _i ω ∂P = 0) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |∑ i ∈ I, X i ω|} ≤ 2 * Real.exp (-t ^ 2 / (4 * ∑ i ∈ I, a i)) := by
  refine (measureReal_abs_sum_ge_le_of_indep_centered_abs_le hIndep hMeas
    (fun i hi ↦ (ha i hi).1) hBdd hMean ht).trans ?_
  have hsq_le : ∑ i ∈ I, a i ^ 2 ≤ 2 * ∑ i ∈ I, a i := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i hi ↦ by nlinarith [(ha i hi).1, (ha i hi).2]
  rcases (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _ : 0 ≤ ∑ i ∈ I, a i ^ 2).eq_or_lt with h0 | hpos
  · rw [← h0, Finset.sum_eq_zero fun i hi ↦ sq_eq_zero_iff.mp <|
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp h0.symm i hi]; simp
  · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two
    simpa only [neg_div] using neg_le_neg
      (div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) (by linarith))

/-- Polynomial-tail Hoeffding bound for sums of independent centered random variables bounded by
`a i ∈ [0, 2]`: for `1 ≤ k` and `2 ≤ n`,
`P(|∑ i ∈ I, X i| > 4 * k * sqrt((∑ i ∈ I, a i) * log n)) ≤ 1 / n ^ (2 * k)`. -/
theorem measureReal_abs_sum_gt_four_mul_sqrt_le_inv_pow {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {I : Finset ι} {X : ι → Ω → ℝ} {a : ι → ℝ}
    (hIndep : iIndepFun (I.restrict X) P) (hMeas : ∀ _i ∈ I, AEMeasurable (X _i) P)
    (ha : ∀ _i ∈ I, a _i ∈ Set.Icc (0 : ℝ) 2) (hBdd : ∀ _i ∈ I, ∀ᵐ ω ∂P, |X _i ω| ≤ a _i)
    (hMean : ∀ _i ∈ I, ∫ ω, X _i ω ∂P = 0) {k n : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n) :
    P.real {ω | 4 * (k : ℝ) * Real.sqrt ((∑ i ∈ I, a i) * Real.log (n : ℝ)) <
        |∑ i ∈ I, X i ω|} ≤ 1 / (n : ℝ) ^ (2 * k) := by
  have : IsProbabilityMeasure P := hIndep.isProbabilityMeasure
  set A₀ : ℝ := ∑ i ∈ I, a i; have hn_pos : 0 < (n : ℝ) := by positivity
  have hA0_nn : 0 ≤ A₀ := Finset.sum_nonneg fun i hi ↦ (ha i hi).1
  rcases hA0_nn.eq_or_lt with hA0 | hA_pos
  · have ha_zero := (Finset.sum_eq_zero_iff_of_nonneg fun i hi ↦ (ha i hi).1).mp hA0.symm
    have hX_zero : ∀ᵐ ω ∂P, ∑ i ∈ I, X i ω = 0 := by
      filter_upwards [(eventually_all_finset I).mpr hBdd] with ω hω
      exact Finset.sum_eq_zero fun i hi ↦ abs_nonpos_iff.mp (ha_zero i hi ▸ hω i hi)
    rw [measureReal_def, show P {ω | 4 * (k : ℝ) * Real.sqrt (A₀ * Real.log (n : ℝ)) <
        |∑ i ∈ I, X i ω|} = 0 from measure_mono_null (fun ω (hω : _ < _) ↦ by
          change ¬∑ i ∈ I, X i ω = 0; intro hsum0; rw [← hA0, hsum0] at hω; norm_num at hω)
        (ae_iff.mp hX_zero), ENNReal.toReal_zero]; positivity
  · set t : ℝ := 4 * (k : ℝ) * Real.sqrt (A₀ * Real.log (n : ℝ))
    have ht_nn : 0 ≤ t := by positivity
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
    have hsq_t : t ^ 2 = 16 * (k : ℝ) ^ 2 * (A₀ * Real.log (n : ℝ)) := by
      dsimp only [t]; rw [mul_pow, Real.sq_sqrt (mul_pos hA_pos hlog_pos).le]; ring
    have hdiv_eq : -t ^ 2 / (4 * A₀) = -(4 * (k : ℝ) ^ 2) * Real.log (n : ℝ) := by
      rw [hsq_t]; field_simp [hA_pos.ne']; ring
    have h1 : -(4 * (k : ℝ) ^ 2) * Real.log (n : ℝ) ≤ -((2 * k + 1 : ℕ) : ℝ) * Real.log (n : ℝ) :=
      mul_le_mul_of_nonneg_right (neg_le_neg (by exact_mod_cast (show 2 * k + 1 ≤ 4 * k ^ 2 by
        nlinarith))) hlog_pos.le
    have hexp_nat : Real.exp (-((2 * k + 1 : ℕ) : ℝ) * Real.log (n : ℝ)) =
        ((n : ℝ) ^ (2 * k + 1))⁻¹ := by
      rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hn_pos]
    calc P.real {ω | t < |∑ i ∈ I, X i ω|} ≤ P.real {ω | t ≤ |∑ i ∈ I, X i ω|} :=
          measureReal_mono fun _ (hω : t < |∑ i ∈ I, X i _|) ↦ le_of_lt hω
      _ ≤ 2 * Real.exp (-t ^ 2 / (4 * A₀)) :=
          measureReal_abs_sum_ge_le_of_indep_centered_abs_le_two hIndep hMeas ha hBdd hMean ht_nn
      _ = 2 * Real.exp (-(4 * (k : ℝ) ^ 2) * Real.log (n : ℝ)) := by rw [hdiv_eq]
      _ ≤ 2 * Real.exp (-((2 * k + 1 : ℕ) : ℝ) * Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) zero_le_two
      _ = 2 / ((n : ℝ) ^ (2 * k) * (n : ℝ)) := by rw [hexp_nat, pow_succ, div_eq_mul_inv]
      _ ≤ (n : ℝ) / ((n : ℝ) ^ (2 * k) * (n : ℝ)) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hn) (by positivity)
      _ = 1 / (n : ℝ) ^ (2 * k) := by field_simp [hn_pos.ne']

end CenteredHoeffding

/-! ### Non-vacuity and intended-domain read-$2$ Rademacher witness -/

section NonVacuity

/-- Genuine overlapping read-$2$ family of three cyclic Rademacher pair-product indicators on
`Fin 3 → ℝ` under `Measure.pi (fun _ : Fin 3 ↦ rademacherMeasure)`, witnessing simultaneously:
`IsReadKFamily 2 Finset.univ T Y`, `¬ IsReadKFamily 1 Finset.univ T Y`, `IsReadKOnProbSpace`,
exact expectation `1 / 2`, and the Gavinsky–Lovett–Saks–Srinivasan tail bound. -/
theorem exists_overlapping_readTwo_rademacher_witness :
    let μ : Fin 3 → Measure ℝ := fun _ ↦ rademacherMeasure
    let T : Fin 3 → Finset (Fin 3) := fun i ↦ {i, i + 1}
    let Y : Fin 3 → (Fin 3 → ℝ) → ℝ := fun i x ↦ if x i * x (i + 1) = 1 then 1 else 0
    IsReadKFamily 2 Finset.univ T Y ∧ ¬ IsReadKFamily 1 Finset.univ T Y ∧
      IsReadKOnProbSpace (Measure.pi μ) (fun s x ↦ x s) 2 Finset.univ T Y ∧
      (∀ i : Fin 3, ∫ x, Y i x ∂Measure.pi μ = 1 / 2) ∧
      (Measure.pi μ).real {x | (∑ i : Fin 3, Y i x) ∉ Set.Icc (3 / 4 : ℝ) (9 / 4 : ℝ)} ≤
        2 * Real.exp (-3 / 16) := by
  intro μ T Y
  have hread2 : IsReadKFamily 2 Finset.univ T Y := IsReadKFamily.of_zero_or_one
    (fun i _ ↦ Measurable.ite (measurableSet_eq_fun ((measurable_pi_apply i).mul
      (measurable_pi_apply (i + 1))) measurable_const) measurable_const measurable_const)
    (fun _ _ _ ↦ by dsimp only [Y]; split_ifs <;> [right; left] <;> rfl)
    (fun i _ x x' hxx' ↦ by dsimp only [Y]; rw [hxx' i (by simp [T]), hxx' (i + 1) (by simp [T])])
    (fun s ↦ by fin_cases s <;> decide)
  have hnot1 : ¬ IsReadKFamily 1 Finset.univ T Y := fun h1 ↦ by
    have hc := h1.card_filter_le 0
    have hc2 : (Finset.univ.filter fun i : Fin 3 ↦ (0 : Fin 3) ∈ T i).card = 2 := by decide
    omega
  have hind : iIndepFun (fun s (x : Fin 3 → ℝ) ↦ x s) (Measure.pi μ) :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  have hmean : ∀ i : Fin 3, ∫ x, Y i x ∂Measure.pi μ = 1 / 2 := fun i ↦ by
    have hlaw_prod := hasLaw_rademacher_mul_of_ne hind
      (fun s ↦ (measurePreserving_eval μ s).hasLaw) (by fin_cases i <;> decide : i ≠ i + 1)
    let φ : ℝ → ℝ := fun t ↦ if t = 1 then 1 else 0
    have hφ : Measurable φ := Measurable.ite
      (measurableSet_eq_fun measurable_id measurable_const) measurable_const measurable_const
    rw [show Y i = φ ∘ fun x : Fin 3 → ℝ ↦ x i * x (i + 1) from rfl,
      hlaw_prod.integral_comp hφ.aestronglyMeasurable, integral_rademacherMeasure]; norm_num [φ]
  have hbound := hread2.measureReal_notMem_Icc_le μ (by decide : 0 < 2)
    (fun i _ ↦ hmean i) (ε := 1 / 4) (by norm_num)
  exact ⟨hread2, hnot1, hread2.isReadKOnProbSpace_pi μ, hmean, by
    convert hbound using 2 <;> simp [Finset.card_univ] <;> norm_num⟩
end NonVacuity
end Papers.arxiv_2608_18048
