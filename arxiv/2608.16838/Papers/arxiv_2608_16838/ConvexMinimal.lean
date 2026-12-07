module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdellah Aznag, Robin Bowers, Rachel
   Cummings, Jason Hartline, Matthew vonAllmen, Bo Waggoner, "Sample Complexity of Peer
   Prediction", arXiv:2608.16838 (v1), https://arxiv.org/abs/2608.16838. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_16838.Defs
public import Papers.arxiv_2608_16838.Estimators
public import Papers.arxiv_2608_16838.TallyMatrices
public import Papers.arxiv_2608_16838.BinaryDPI
public import Mathlib.Analysis.Convex.Jensen

import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convex-Minimal Fixed-Sample Estimators and Binary DMI Estimation

Sections 3.4–3.5 and Appendices A.4–A.5 of Aznag, Bowers, Cummings, Hartline, vonAllmen, and
Waggoner, "Sample Complexity of Peer Prediction" (`arXiv:2608.16838v1`).

## Main declarations

* `ConvexDominates`, `StrictConvexDominates`, `IsConvexMinimal`, `permGrinder`, `sampleVariance`:
  convex dominance, convex-minimality, the permutation variance grinder, and finite-sample variance.
* `permGrinder_isSampleOrderInvariant`, `sampleExpectation_permGrinder`,
  `permGrinder_isUnbiasedEstimator`: properties of the permutation variance grinder.
* `eq_of_isUnbiasedEstimator_of_isSampleOrderInvariant`: uniqueness of sample-order-invariant
  unbiased estimators.
* `convexDominates_permGrinder`,
  `strictConvexDominates_permGrinder_of_not_isSampleOrderInvariant`: spread reduction via Jensen's
  inequality.
* `existsUnique_isConvexMinimal`, `unique_convexMinimal_characterization`: existence and uniqueness
  of the convex-minimal unbiased estimator.
* `convexMinimalDMITally`, `convexMinimalDMI`, `tallyExpectation_convexMinimalDMI_tally`,
  `isConvexMinimal_convexMinimalDMI`, `convexMinimalDMI_tally_eq_plugin`,
  `sampleVariance_convexMinimalDMI_antitone`: closed-form `k`-sample convex-minimal estimator of
  unit-normalized binary DMI for `4 ≤ k`, plug-in representation, and variance monotonicity.
* `convexMinimalDMI_tally_four`, `isConvexMinimal_convexMinimalDMI_four`: explicit 4-sample lookup
  table.

## Source correspondence

* `arxiv-main.tex`: Section 3.4, Section 3.5.
* `app-fixed-sample-proofs.tex`: Appendix A.4–A.5 omitted proofs.

## Axioms

All results in this module are proved under standard Lean axioms only.
-/

noncomputable section

namespace Papers.arxiv_2608_16838

open scoped BigOperators Matrix

public section

/-! ### Convex Dominance, Convex-Minimality, Variance, and the Permutation Variance Grinder -/

section ConvexDominanceDefs

variable {k n m : ℕ}

/-- An estimator `g` convex-dominates `g'` if both have the same
expectation under every joint distribution `F`, and `E[φ(g')] ≤ E[φ(g)]` for every joint
distribution `F` and convex function `φ : ℝ → ℝ`. -/
def ConvexDominates (g g' : (Fin k → Fin n × Fin m) → ℝ) : Prop :=
  (∀ F : PMF (Fin n × Fin m), sampleExpectation k F g = sampleExpectation k F g') ∧
  ∀ (F : PMF (Fin n × Fin m)) (φ : ℝ → ℝ), ConvexOn ℝ Set.univ φ →
    sampleExpectation k F (φ ∘ g') ≤ sampleExpectation k F (φ ∘ g)

lemma convexDominates_def (g g' : (Fin k → Fin n × Fin m) → ℝ) :
    ConvexDominates g g' =
      ((∀ F : PMF (Fin n × Fin m), sampleExpectation k F g = sampleExpectation k F g') ∧
       ∀ (F : PMF (Fin n × Fin m)) (φ : ℝ → ℝ), ConvexOn ℝ Set.univ φ →
         sampleExpectation k F (φ ∘ g') ≤ sampleExpectation k F (φ ∘ g)) :=
  (rfl)

lemma convexDominates_iff (g g' : (Fin k → Fin n × Fin m) → ℝ) :
    ConvexDominates g g' ↔
      (∀ F : PMF (Fin n × Fin m), sampleExpectation k F g = sampleExpectation k F g') ∧
      ∀ (F : PMF (Fin n × Fin m)) (φ : ℝ → ℝ), ConvexOn ℝ Set.univ φ →
        sampleExpectation k F (φ ∘ g') ≤ sampleExpectation k F (φ ∘ g) :=
  Iff.rfl

lemma ConvexDominates.refl (g : (Fin k → Fin n × Fin m) → ℝ) : ConvexDominates g g :=
  ⟨fun _ ↦ rfl, fun _ _ _ ↦ le_rfl⟩

lemma ConvexDominates.trans {g₁ g₂ g₃ : (Fin k → Fin n × Fin m) → ℝ}
    (h₁₂ : ConvexDominates g₁ g₂) (h₂₃ : ConvexDominates g₂ g₃) :
    ConvexDominates g₁ g₃ :=
  ⟨fun F ↦ (h₁₂.1 F).trans (h₂₃.1 F), fun F φ hφ ↦ (h₂₃.2 F φ hφ).trans (h₁₂.2 F φ hφ)⟩

/-- An estimator `g` strictly convex-dominates `g'` if `g`
convex-dominates `g'` and there exist a joint distribution `F` and convex function `φ : ℝ → ℝ`
with strict inequality `E[φ(g')] < E[φ(g)]`. -/
def StrictConvexDominates (g g' : (Fin k → Fin n × Fin m) → ℝ) : Prop :=
  ConvexDominates g g' ∧
  ∃ (F : PMF (Fin n × Fin m)) (φ : ℝ → ℝ), ConvexOn ℝ Set.univ φ ∧
    sampleExpectation k F (φ ∘ g') < sampleExpectation k F (φ ∘ g)

lemma strictConvexDominates_def (g g' : (Fin k → Fin n × Fin m) → ℝ) :
    StrictConvexDominates g g' =
      (ConvexDominates g g' ∧
       ∃ (F : PMF (Fin n × Fin m)) (φ : ℝ → ℝ), ConvexOn ℝ Set.univ φ ∧
         sampleExpectation k F (φ ∘ g') < sampleExpectation k F (φ ∘ g)) :=
  (rfl)

lemma strictConvexDominates_iff (g g' : (Fin k → Fin n × Fin m) → ℝ) :
    StrictConvexDominates g g' ↔
      ConvexDominates g g' ∧
      ∃ (F : PMF (Fin n × Fin m)) (φ : ℝ → ℝ), ConvexOn ℝ Set.univ φ ∧
        sampleExpectation k F (φ ∘ g') < sampleExpectation k F (φ ∘ g) :=
  Iff.rfl

lemma StrictConvexDominates.convexDominates {g g' : (Fin k → Fin n × Fin m) → ℝ}
    (h : StrictConvexDominates g g') : ConvexDominates g g' :=
  h.1

lemma StrictConvexDominates.not_convexDominates_symm {g g' : (Fin k → Fin n × Fin m) → ℝ}
    (h : StrictConvexDominates g g') : ¬ ConvexDominates g' g := by
  intro hsymm
  rcases h.2 with ⟨F, φ, hφ, hlt⟩
  exact not_lt_of_ge (hsymm.2 F φ hφ) hlt

lemma StrictConvexDominates.irrefl (g : (Fin k → Fin n × Fin m) → ℝ) :
    ¬ StrictConvexDominates g g := fun h ↦
  h.not_convexDominates_symm (ConvexDominates.refl g)

/-- A `k`-sample unbiased estimator `gstar` of `G` is convex-minimal
if it is convex-dominated by every `k`-sample unbiased estimator `g` of `G`. -/
def IsConvexMinimal (gstar : (Fin k → Fin n × Fin m) → ℝ) (G : PMF (Fin n × Fin m) → ℝ) : Prop :=
  IsUnbiasedEstimator gstar G ∧
  ∀ g : (Fin k → Fin n × Fin m) → ℝ, IsUnbiasedEstimator g G → ConvexDominates g gstar

lemma isConvexMinimal_def (gstar : (Fin k → Fin n × Fin m) → ℝ) (G : PMF (Fin n × Fin m) → ℝ) :
    IsConvexMinimal gstar G =
      (IsUnbiasedEstimator gstar G ∧
       ∀ g : (Fin k → Fin n × Fin m) → ℝ, IsUnbiasedEstimator g G → ConvexDominates g gstar) :=
  (rfl)

lemma isConvexMinimal_iff (gstar : (Fin k → Fin n × Fin m) → ℝ) (G : PMF (Fin n × Fin m) → ℝ) :
    IsConvexMinimal gstar G ↔
      IsUnbiasedEstimator gstar G ∧
      ∀ g : (Fin k → Fin n × Fin m) → ℝ, IsUnbiasedEstimator g G → ConvexDominates g gstar :=
  Iff.rfl

/-- The permutation variance grinder, which averages a
`k`-sample estimator `g` uniformly over all permutations of the sample indices. -/
def permGrinder (g : (Fin k → Fin n × Fin m) → ℝ) (seq : Fin k → Fin n × Fin m) : ℝ :=
  (Fintype.card (Equiv.Perm (Fin k)) : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin k), g (seq ∘ σ)

lemma permGrinder_def (g : (Fin k → Fin n × Fin m) → ℝ) :
    permGrinder g = fun seq ↦
      (Fintype.card (Equiv.Perm (Fin k)) : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin k), g (seq ∘ σ) :=
  (rfl)

@[simp, grind =]
lemma permGrinder_apply (g : (Fin k → Fin n × Fin m) → ℝ) (seq : Fin k → Fin n × Fin m) :
    permGrinder g seq =
      (Fintype.card (Equiv.Perm (Fin k)) : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin k), g (seq ∘ σ) :=
  (rfl)

/-- Finite-sample variance of a `k`-sample estimator `g` under `k` i.i.d. draws from `F`. -/
def sampleVariance (F : PMF (Fin n × Fin m)) (g : (Fin k → Fin n × Fin m) → ℝ) : ℝ :=
  sampleExpectation k F (fun seq ↦ (g seq - sampleExpectation k F g) ^ 2)

lemma sampleVariance_def (F : PMF (Fin n × Fin m)) (g : (Fin k → Fin n × Fin m) → ℝ) :
    sampleVariance F g =
      sampleExpectation k F (fun seq ↦ (g seq - sampleExpectation k F g) ^ 2) :=
  (rfl)

lemma sampleVariance_nonneg (F : PMF (Fin n × Fin m)) (g : (Fin k → Fin n × Fin m) → ℝ) :
    0 ≤ sampleVariance F g := by
  rw [sampleVariance_def]
  exact sampleExpectation_nonneg k F fun seq ↦ sq_nonneg _

lemma sampleVariance_eq_sub_sq (F : PMF (Fin n × Fin m)) (g : (Fin k → Fin n × Fin m) → ℝ) :
    sampleVariance F g =
      sampleExpectation k F (fun seq ↦ (g seq) ^ 2) - (sampleExpectation k F g) ^ 2 := by
  rw [sampleVariance_def]
  set μ : ℝ := sampleExpectation k F g
  have hexp : (fun seq ↦ (g seq - μ) ^ 2) =
      fun seq ↦ ((g seq) ^ 2 - (2 * μ) * g seq) + μ ^ 2 := by
    ext seq
    ring
  rw [hexp, sampleExpectation_add, sampleExpectation_sub, sampleExpectation_smul,
    sampleExpectation_const]
  ring

private lemma convexOn_sq : ConvexOn ℝ Set.univ (fun x : ℝ ↦ x ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have h : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
    have ha' : a = 1 - b := by linarith
    rw [ha']
    ring
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]

/-- Convex dominance implies smaller or equal variance (taking `φ(x) = x ^ 2`). -/
theorem sampleVariance_le_of_convexDominates {g g' : (Fin k → Fin n × Fin m) → ℝ}
    (hdom : ConvexDominates g g') (F : PMF (Fin n × Fin m)) :
    sampleVariance F g' ≤ sampleVariance F g := by
  rw [sampleVariance_eq_sub_sq, sampleVariance_eq_sub_sq, hdom.1 F]
  have hsq : sampleExpectation k F ((fun x : ℝ ↦ x ^ 2) ∘ g') ≤
      sampleExpectation k F ((fun x : ℝ ↦ x ^ 2) ∘ g) := hdom.2 F _ convexOn_sq
  exact sub_le_sub_right hsq _

/-- Every convex-minimal unbiased estimator is a minimum-variance unbiased estimator. -/
theorem sampleVariance_le_of_isConvexMinimal {G : PMF (Fin n × Fin m) → ℝ}
    {gstar g : (Fin k → Fin n × Fin m) → ℝ}
    (hmin : IsConvexMinimal gstar G) (hg : IsUnbiasedEstimator g G)
    (F : PMF (Fin n × Fin m)) :
    sampleVariance F gstar ≤ sampleVariance F g :=
  sampleVariance_le_of_convexDominates (hmin.2 g hg) F

end ConvexDominanceDefs

/-! ### Properties of the Permutation Variance Grinder and Uniqueness (§3.4) -/

section PermGrinderResults

variable {k n m : ℕ}

private lemma sampleExpectation_finset_sum {ι : Type*} (s : Finset ι) (F : PMF (Fin n × Fin m))
    (f : ι → (Fin k → Fin n × Fin m) → ℝ) :
    sampleExpectation k F (fun seq ↦ ∑ i ∈ s, f i seq) =
      ∑ i ∈ s, sampleExpectation k F (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using sampleExpectation_const k F 0
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [sampleExpectation_add, ih]

/-- Permuting the sample indices does not change the i.i.d. expectation. -/
lemma sampleExpectation_comp_perm (F : PMF (Fin n × Fin m))
    (g : (Fin k → Fin n × Fin m) → ℝ) (σ : Equiv.Perm (Fin k)) :
    sampleExpectation k F (fun seq ↦ g (seq ∘ σ)) = sampleExpectation k F g := by
  rw [sampleExpectation_def, sampleExpectation_def]
  let e : (Fin k → Fin n × Fin m) ≃ (Fin k → Fin n × Fin m) :=
    { toFun := fun seq r ↦ seq (σ r)
      invFun := fun seq r ↦ seq (σ⁻¹ r)
      left_inv := fun seq ↦ by funext r; simp
      right_inv := fun seq ↦ by funext r; simp }
  refine Fintype.sum_equiv e _ _ fun seq ↦ ?_
  have hprod : (∏ r : Fin k, jointMatrix F (seq r).1 (seq r).2) =
      ∏ r : Fin k, jointMatrix F (seq (σ r)).1 (seq (σ r)).2 :=
    (Fintype.prod_equiv σ _ _ fun _ ↦ rfl).symm
  rw [hprod]
  rfl

/-- Observation 22 (part 1): the output of the permutation variance
grinder is sample-order-invariant. -/
theorem permGrinder_isSampleOrderInvariant (g : (Fin k → Fin n × Fin m) → ℝ) :
    IsSampleOrderInvariant (permGrinder g) := by
  rw [isSampleOrderInvariant_iff]
  intro seq τ
  simp only [permGrinder_apply]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ ↦ ?_
  rfl

/-- Observation 22 (part 2): the permutation variance grinder
preserves expectations under every joint distribution `F`. -/
theorem sampleExpectation_permGrinder (F : PMF (Fin n × Fin m))
    (g : (Fin k → Fin n × Fin m) → ℝ) :
    sampleExpectation k F (permGrinder g) = sampleExpectation k F g := by
  rw [permGrinder_def, sampleExpectation_smul, sampleExpectation_finset_sum]
  simp_rw [sampleExpectation_comp_perm]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hpos : (Fintype.card (Equiv.Perm (Fin k)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [← mul_assoc, inv_mul_cancel₀ hpos, one_mul]

/-- Observation 22 (part 3): if `g` is an unbiased estimator of `G`,
then `permGrinder g` is also an unbiased estimator of `G`. -/
theorem permGrinder_isUnbiasedEstimator {G : PMF (Fin n × Fin m) → ℝ}
    {g : (Fin k → Fin n × Fin m) → ℝ} (hg : IsUnbiasedEstimator g G) :
    IsUnbiasedEstimator (permGrinder g) G := by
  rw [isUnbiasedEstimator_iff] at hg ⊢
  intro F
  rw [sampleExpectation_permGrinder, hg F]

/-- The permutation variance grinder acts as the identity on sample-order-invariant estimators. -/
lemma permGrinder_eq_self_of_isSampleOrderInvariant {g : (Fin k → Fin n × Fin m) → ℝ}
    (hinv : IsSampleOrderInvariant g) : permGrinder g = g := by
  ext seq
  rw [permGrinder_apply]
  have hterm : ∀ σ : Equiv.Perm (Fin k), g (seq ∘ σ) = g seq :=
    fun σ ↦ (isSampleOrderInvariant_iff g).mp hinv seq σ
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hpos : (Fintype.card (Equiv.Perm (Fin k)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [← mul_assoc, inv_mul_cancel₀ hpos, one_mul]

/-- Proposition:
any function `G` of the joint distribution has at most one `k`-sample sample-order-invariant
unbiased estimator. -/
theorem eq_of_isUnbiasedEstimator_of_isSampleOrderInvariant [NeZero n] [NeZero m]
    {G : PMF (Fin n × Fin m) → ℝ} {g₁ g₂ : (Fin k → Fin n × Fin m) → ℝ}
    (h₁ : IsUnbiasedEstimator g₁ G) (h₂ : IsUnbiasedEstimator g₂ G)
    (hinv₁ : IsSampleOrderInvariant g₁) (hinv₂ : IsSampleOrderInvariant g₂) :
    g₁ = g₂ := by
  rcases (isSampleOrderInvariant_iff_exists_tally g₁).mp hinv₁ with ⟨t₁, rfl⟩
  rcases (isSampleOrderInvariant_iff_exists_tally g₂).mp hinv₂ with ⟨t₂, rfl⟩
  have hteq : t₁ = t₂ := by
    refine eq_of_tallyExpectation_eq fun F ↦ ?_
    rw [← sampleExpectation_comp_seqToTally, ← sampleExpectation_comp_seqToTally,
      ← (isUnbiasedEstimator_iff _ _).mp h₁ F, ← (isUnbiasedEstimator_iff _ _).mp h₂ F]
  rw [hteq]

/-- Theorem 24 (weak form): the output of
the permutation variance grinder is convex-dominated by the input estimator `g`. -/
theorem convexDominates_permGrinder (g : (Fin k → Fin n × Fin m) → ℝ) :
    ConvexDominates g (permGrinder g) := by
  refine ⟨fun F ↦ (sampleExpectation_permGrinder F g).symm, fun F φ hφ ↦ ?_⟩
  have hpt : ∀ seq : Fin k → Fin n × Fin m,
      (φ ∘ permGrinder g) seq ≤ permGrinder (φ ∘ g) seq := by
    intro seq
    have hcard_ne : (Fintype.card (Equiv.Perm (Fin k)) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hw_nonneg : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin k))),
        (0 : ℝ) ≤ (Fintype.card (Equiv.Perm (Fin k)) : ℝ)⁻¹ :=
      fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)
    have hw_sum : ∑ _σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin k))),
        (Fintype.card (Equiv.Perm (Fin k)) : ℝ)⁻¹ = 1 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hcard_ne]
    have hmem : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin k))),
        g (seq ∘ σ) ∈ (Set.univ : Set ℝ) := fun _ _ ↦ Set.mem_univ _
    have hjensen := hφ.map_sum_le hw_nonneg hw_sum hmem
    simp only [smul_eq_mul, ← Finset.mul_sum] at hjensen
    simpa only [Function.comp_apply, permGrinder_apply] using hjensen
  calc
    sampleExpectation k F (φ ∘ permGrinder g)
      ≤ sampleExpectation k F (permGrinder (φ ∘ g)) := sampleExpectation_mono k F hpt
    _ = sampleExpectation k F (φ ∘ g) := sampleExpectation_permGrinder F (φ ∘ g)

private lemma permGrinder_sq_sub_sq_permGrinder (g : (Fin k → Fin n × Fin m) → ℝ)
    (seq : Fin k → Fin n × Fin m) :
    permGrinder (fun s ↦ (g s) ^ 2) seq - (permGrinder g seq) ^ 2 =
      (Fintype.card (Equiv.Perm (Fin k)) : ℝ)⁻¹ *
        ∑ σ : Equiv.Perm (Fin k), (g (seq ∘ σ) - permGrinder g seq) ^ 2 := by
  set c : ℝ := permGrinder g seq
  set N : ℝ := (Fintype.card (Equiv.Perm (Fin k)) : ℝ)
  have hN : N ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hc : ∑ σ : Equiv.Perm (Fin k), g (seq ∘ σ) = N * c := by
    have hc_def : c = N⁻¹ * ∑ σ : Equiv.Perm (Fin k), g (seq ∘ σ) := rfl
    rw [hc_def, ← mul_assoc, mul_inv_cancel₀ hN, one_mul]
  have hexpand :
      (∑ σ : Equiv.Perm (Fin k), (g (seq ∘ σ) - c) ^ 2) =
        (∑ σ : Equiv.Perm (Fin k), (g (seq ∘ σ)) ^ 2) -
          2 * c * (∑ σ : Equiv.Perm (Fin k), g (seq ∘ σ)) + N * c ^ 2 := by
    have h1 : ∀ σ : Equiv.Perm (Fin k),
        (g (seq ∘ σ) - c) ^ 2 = (g (seq ∘ σ)) ^ 2 - (2 * c) * g (seq ∘ σ) + c ^ 2 :=
      fun σ ↦ by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rfl
  rw [hexpand, hc, permGrinder_apply]
  field_simp [hN]
  ring

private def uniformJointPMF (n m : ℕ) [NeZero n] [NeZero m] : PMF (Fin n × Fin m) :=
  ofJointMatrix (fun (_ : Fin n) (_ : Fin m) ↦ ((n * m : ℕ) : ℝ)⁻¹)
    ((isJointMatrix_iff _).mpr ⟨
      fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _),
      by
        have hnm : ((n * m : ℕ) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (NeZero.ne n) (NeZero.ne m))
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast at hnm ⊢
        field_simp [hnm]
        exact div_self hnm⟩)

private lemma jointMatrix_uniformJointPMF_pos [NeZero n] [NeZero m] (i : Fin n) (j : Fin m) :
    0 < jointMatrix (uniformJointPMF n m) i j := by
  have heq : jointMatrix (uniformJointPMF n m) i j = ((n * m : ℕ) : ℝ)⁻¹ :=
    congrFun (congrFun (jointMatrix_ofJointMatrix _ _) i) j
  rw [heq]
  have hnm : (0 : ℝ) < ((n * m : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne n))
      (Nat.pos_of_ne_zero (NeZero.ne m)))
  exact inv_pos.mpr hnm

/-- Theorem 24 (strict form): if `g` is
not sample-order-invariant, then `g` strictly convex-dominates `permGrinder g`. -/
theorem strictConvexDominates_permGrinder_of_not_isSampleOrderInvariant [NeZero n] [NeZero m]
    {g : (Fin k → Fin n × Fin m) → ℝ} (hnot : ¬ IsSampleOrderInvariant g) :
    StrictConvexDominates g (permGrinder g) := by
  refine ⟨convexDominates_permGrinder g, uniformJointPMF n m, fun x ↦ x ^ 2, convexOn_sq, ?_⟩
  rw [isSampleOrderInvariant_iff] at hnot
  push Not at hnot
  rcases hnot with ⟨seq₀, σ₀, hne⟩
  set F := uniformJointPMF n m
  have hdiff : sampleExpectation k F ((fun x : ℝ ↦ x ^ 2) ∘ g) -
      sampleExpectation k F ((fun x : ℝ ↦ x ^ 2) ∘ permGrinder g) =
      sampleExpectation k F (fun seq ↦
        permGrinder (fun s ↦ (g s) ^ 2) seq - (permGrinder g seq) ^ 2) := by
    rw [sampleExpectation_sub, sampleExpectation_permGrinder]
    rfl
  have hterm_nonneg : ∀ seq : Fin k → Fin n × Fin m,
      0 ≤ permGrinder (fun s ↦ (g s) ^ 2) seq - (permGrinder g seq) ^ 2 := by
    intro seq
    rw [permGrinder_sq_sub_sq_permGrinder]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hterm_pos : 0 < permGrinder (fun s ↦ (g s) ^ 2) seq₀ - (permGrinder g seq₀) ^ 2 := by
    rw [permGrinder_sq_sub_sq_permGrinder]
    have hinv_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin k)) : ℝ)⁻¹ :=
      inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
    refine mul_pos hinv_pos ?_
    have hex_ne : ∃ σ : Equiv.Perm (Fin k), g (seq₀ ∘ σ) ≠ permGrinder g seq₀ := by
      by_cases h1 : g (seq₀ ∘ σ₀) = permGrinder g seq₀
      · refine ⟨1, fun h2 ↦ hne ?_⟩
        have h2' : g seq₀ = permGrinder g seq₀ := by simpa using h2
        exact h1.trans h2'.symm
      · exact ⟨σ₀, h1⟩
    rcases hex_ne with ⟨σ₁, hσ₁⟩
    refine Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨σ₁, Finset.mem_univ _, ?_⟩
    exact sq_pos_of_ne_zero (sub_ne_zero.mpr hσ₁)
  have hpos : 0 < sampleExpectation k F (fun seq ↦
      permGrinder (fun s ↦ (g s) ^ 2) seq - (permGrinder g seq) ^ 2) := by
    rw [sampleExpectation_def]
    refine Finset.sum_pos' (fun seq _ ↦ mul_nonneg
      (Finset.prod_nonneg fun r _ ↦ jointMatrix_nonneg F (seq r).1 (seq r).2)
      (hterm_nonneg seq)) ⟨seq₀, Finset.mem_univ _, ?_⟩
    exact mul_pos
      (Finset.prod_pos fun r _ ↦ jointMatrix_uniformJointPMF_pos (seq₀ r).1 (seq₀ r).2)
      hterm_pos
  linarith

/-- For any unbiased estimator `g` of `G`, `permGrinder g` is convex-minimal for `G`. -/
theorem isConvexMinimal_permGrinder [NeZero n] [NeZero m]
    {G : PMF (Fin n × Fin m) → ℝ} {g : (Fin k → Fin n × Fin m) → ℝ}
    (hg : IsUnbiasedEstimator g G) :
    IsConvexMinimal (permGrinder g) G := by
  refine ⟨permGrinder_isUnbiasedEstimator hg, fun g' hg' ↦ ?_⟩
  have heq : permGrinder g' = permGrinder g :=
    eq_of_isUnbiasedEstimator_of_isSampleOrderInvariant
      (permGrinder_isUnbiasedEstimator hg') (permGrinder_isUnbiasedEstimator hg)
      (permGrinder_isSampleOrderInvariant g') (permGrinder_isSampleOrderInvariant g)
  rw [← heq]
  exact convexDominates_permGrinder g'

/-- An unbiased estimator is convex-minimal if and only if it is sample-order-invariant. -/
theorem isConvexMinimal_iff_isSampleOrderInvariant [NeZero n] [NeZero m]
    {G : PMF (Fin n × Fin m) → ℝ} {gstar : (Fin k → Fin n × Fin m) → ℝ} :
    IsConvexMinimal gstar G ↔ IsUnbiasedEstimator gstar G ∧ IsSampleOrderInvariant gstar := by
  constructor
  · intro hmin
    refine ⟨hmin.1, ?_⟩
    by_contra hnot
    have hstrict := strictConvexDominates_permGrinder_of_not_isSampleOrderInvariant hnot
    have hdom := hmin.2 (permGrinder gstar) (permGrinder_isUnbiasedEstimator hmin.1)
    exact hstrict.not_convexDominates_symm hdom
  · rintro ⟨hunb, hinv⟩
    have hself : permGrinder gstar = gstar := permGrinder_eq_self_of_isSampleOrderInvariant hinv
    rw [← hself]
    exact isConvexMinimal_permGrinder hunb

/-- Any convex-minimal estimator is strictly convex-dominated by every other unbiased estimator of
the same function `G`. -/
theorem strictConvexDominates_of_isConvexMinimal_of_ne [NeZero n] [NeZero m]
    {G : PMF (Fin n × Fin m) → ℝ} {gstar g : (Fin k → Fin n × Fin m) → ℝ}
    (hmin : IsConvexMinimal gstar G) (hg : IsUnbiasedEstimator g G) (hne : g ≠ gstar) :
    StrictConvexDominates g gstar := by
  have hinv_star : IsSampleOrderInvariant gstar :=
    (isConvexMinimal_iff_isSampleOrderInvariant.mp hmin).2
  have hnot_inv : ¬ IsSampleOrderInvariant g := fun hinv ↦
    hne (eq_of_isUnbiasedEstimator_of_isSampleOrderInvariant hg hmin.1 hinv hinv_star)
  have hgrind : permGrinder g = gstar :=
    eq_of_isUnbiasedEstimator_of_isSampleOrderInvariant
      (permGrinder_isUnbiasedEstimator hg) hmin.1
      (permGrinder_isSampleOrderInvariant g) hinv_star
  rw [← hgrind]
  exact strictConvexDominates_permGrinder_of_not_isSampleOrderInvariant hnot_inv

/-- Theorem:
any function `G` admitting a `k`-sample unbiased estimator has a unique convex-minimal `k`-sample
unbiased estimator. -/
theorem existsUnique_isConvexMinimal [NeZero n] [NeZero m]
    {G : PMF (Fin n × Fin m) → ℝ}
    (hex : ∃ g : (Fin k → Fin n × Fin m) → ℝ, IsUnbiasedEstimator g G) :
    ∃! gstar : (Fin k → Fin n × Fin m) → ℝ, IsConvexMinimal gstar G := by
  rcases hex with ⟨g₀, hg₀⟩
  refine ⟨permGrinder g₀, isConvexMinimal_permGrinder hg₀, fun gstar hmin ↦ ?_⟩
  have hinv : IsSampleOrderInvariant gstar :=
    (isConvexMinimal_iff_isSampleOrderInvariant.mp hmin).2
  exact eq_of_isUnbiasedEstimator_of_isSampleOrderInvariant
    hmin.1 (permGrinder_isUnbiasedEstimator hg₀) hinv (permGrinder_isSampleOrderInvariant g₀)

/-- Full characterization of the unique convex-minimal estimator from `Theorem 25`: it equals
`permGrinder g` for every unbiased estimator `g`, is sample-order-invariant, and is strictly
convex-dominated by every other unbiased estimator. -/
theorem unique_convexMinimal_characterization [NeZero n] [NeZero m]
    {G : PMF (Fin n × Fin m) → ℝ}
    (hex : ∃ g : (Fin k → Fin n × Fin m) → ℝ, IsUnbiasedEstimator g G) :
    ∃! gstar : (Fin k → Fin n × Fin m) → ℝ,
      IsConvexMinimal gstar G ∧
      IsSampleOrderInvariant gstar ∧
      (∀ g : (Fin k → Fin n × Fin m) → ℝ, IsUnbiasedEstimator g G → gstar = permGrinder g) ∧
      (∀ g : (Fin k → Fin n × Fin m) → ℝ, IsUnbiasedEstimator g G → g ≠ gstar →
        StrictConvexDominates g gstar) := by
  rcases existsUnique_isConvexMinimal hex with ⟨gstar, hmin, huniq⟩
  have hinv : IsSampleOrderInvariant gstar :=
    (isConvexMinimal_iff_isSampleOrderInvariant.mp hmin).2
  refine ⟨gstar, ⟨hmin, hinv, fun g hg ↦ ?_, fun g hg hne ↦
    strictConvexDominates_of_isConvexMinimal_of_ne hmin hg hne⟩, fun g' hg' ↦ huniq g' hg'.1⟩
  exact eq_of_isUnbiasedEstimator_of_isSampleOrderInvariant
    hmin.1 (permGrinder_isUnbiasedEstimator hg) hinv (permGrinder_isSampleOrderInvariant g)

end PermGrinderResults

/-! ### Sample Padding and Variance Monotonicity in Sample Size -/

section SamplePadding

variable {n m : ℕ}

/-- Pad a `k₁`-sample estimator `g` to `k₂ ≥ k₁` samples by evaluating `g` on the first `k₁`
samples and ignoring the remaining `k₂ - k₁` samples. -/
def padEstimator {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) (g : (Fin k₁ → Fin n × Fin m) → ℝ)
    (seq : Fin k₂ → Fin n × Fin m) : ℝ :=
  g (fun r ↦ seq (Fin.castLE h r))

lemma padEstimator_def {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) (g : (Fin k₁ → Fin n × Fin m) → ℝ) :
    padEstimator h g = fun seq ↦ g (fun r ↦ seq (Fin.castLE h r)) :=
  (rfl)

@[simp, grind =]
lemma padEstimator_apply {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) (g : (Fin k₁ → Fin n × Fin m) → ℝ)
    (seq : Fin k₂ → Fin n × Fin m) :
    padEstimator h g seq = g (fun r ↦ seq (Fin.castLE h r)) :=
  (rfl)

/-- Padding an estimator with extra ignored i.i.d. samples preserves its expectation. -/
theorem sampleExpectation_padEstimator {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) (F : PMF (Fin n × Fin m))
    (g : (Fin k₁ → Fin n × Fin m) → ℝ) :
    sampleExpectation k₂ F (padEstimator h g) = sampleExpectation k₁ F g := by
  let e : (Fin k₂ → Fin n × Fin m) ≃
      (Fin k₁ → Fin n × Fin m) × (Fin (k₂ - k₁) → Fin n × Fin m) :=
    { toFun := fun seq ↦
        (fun r₁ ↦ seq (Fin.castLE h r₁), fun r₂ ↦ seq ⟨k₁ + r₂.val, by omega⟩)
      invFun := fun p r ↦
        if hr : r.val < k₁ then p.1 ⟨r.val, hr⟩ else p.2 ⟨r.val - k₁, by omega⟩
      left_inv := fun seq ↦ by
        funext r
        dsimp only
        split_ifs with hr
        · exact congrArg seq (Fin.ext rfl)
        · exact congrArg seq (Fin.ext (by dsimp; omega))
      right_inv := fun ⟨s₁, s₂⟩ ↦ by
        refine Prod.ext ?_ ?_
        · funext r₁
          dsimp only
          simp [Fin.castLE, r₁.isLt]
        · funext r₂
          dsimp only
          have hlt : ¬ (k₁ + r₂.val < k₁) := by omega
          simp only [hlt, ↓reduceDIte]
          exact congrArg s₂ (Fin.ext (by dsimp; omega)) }
  let idxEquiv : Fin k₁ ⊕ Fin (k₂ - k₁) ≃ Fin k₂ :=
    { toFun := fun s ↦ match s with
        | Sum.inl r₁ => Fin.castLE h r₁
        | Sum.inr r₂ => ⟨k₁ + r₂.val, by omega⟩
      invFun := fun r ↦
        if hr : r.val < k₁ then Sum.inl ⟨r.val, hr⟩ else Sum.inr ⟨r.val - k₁, by omega⟩
      left_inv := fun s ↦ by
        cases s with
        | inl r₁ => simp [Fin.castLE, r₁.isLt]
        | inr r₂ =>
          have hlt : ¬ (k₁ + r₂.val < k₁) := by omega
          simp only [hlt, ↓reduceDIte]
          exact congrArg Sum.inr (Fin.ext (by dsimp; omega))
      right_inv := fun r ↦ by
        dsimp only
        split_ifs with hr
        · exact Fin.ext rfl
        · exact Fin.ext (by dsimp; omega) }
  rw [sampleExpectation_def]
  have hsum : (∑ seq : Fin k₂ → Fin n × Fin m,
      (∏ r : Fin k₂, jointMatrix F (seq r).1 (seq r).2) * padEstimator h g seq) =
      ∑ p : (Fin k₁ → Fin n × Fin m) × (Fin (k₂ - k₁) → Fin n × Fin m),
        ((∏ r₁ : Fin k₁, jointMatrix F (p.1 r₁).1 (p.1 r₁).2) *
          (∏ r₂ : Fin (k₂ - k₁), jointMatrix F (p.2 r₂).1 (p.2 r₂).2)) * g p.1 := by
    refine Fintype.sum_equiv e _ _ fun seq ↦ ?_
    have hprod : (∏ r : Fin k₂, jointMatrix F (seq r).1 (seq r).2) =
        (∏ r₁ : Fin k₁, jointMatrix F ((e seq).1 r₁).1 ((e seq).1 r₁).2) *
        (∏ r₂ : Fin (k₂ - k₁), jointMatrix F ((e seq).2 r₂).1 ((e seq).2 r₂).2) := by
      rw [← Fintype.prod_equiv idxEquiv _ _ fun _ ↦ rfl, Fintype.prod_sum_type]
      rfl
    rw [hprod]
    rfl
  rw [hsum, Fintype.sum_prod_type]
  have hinner : ∀ s₁ : Fin k₁ → Fin n × Fin m,
      (∑ s₂ : Fin (k₂ - k₁) → Fin n × Fin m,
        ((∏ r₁ : Fin k₁, jointMatrix F (s₁ r₁).1 (s₁ r₁).2) *
          (∏ r₂ : Fin (k₂ - k₁), jointMatrix F (s₂ r₂).1 (s₂ r₂).2)) * g s₁) =
      (∏ r₁ : Fin k₁, jointMatrix F (s₁ r₁).1 (s₁ r₁).2) * g s₁ := by
    intro s₁
    have hfac : ∀ s₂ : Fin (k₂ - k₁) → Fin n × Fin m,
        ((∏ r₁ : Fin k₁, jointMatrix F (s₁ r₁).1 (s₁ r₁).2) *
          (∏ r₂ : Fin (k₂ - k₁), jointMatrix F (s₂ r₂).1 (s₂ r₂).2)) * g s₁ =
        ((∏ r₁ : Fin k₁, jointMatrix F (s₁ r₁).1 (s₁ r₁).2) * g s₁) *
          ((∏ r₂ : Fin (k₂ - k₁), jointMatrix F (s₂ r₂).1 (s₂ r₂).2) * 1) := fun s₂ ↦ by ring
    simp_rw [hfac, ← Finset.mul_sum]
    have h1 : (∑ s₂ : Fin (k₂ - k₁) → Fin n × Fin m,
        (∏ r₂ : Fin (k₂ - k₁), jointMatrix F (s₂ r₂).1 (s₂ r₂).2) * 1) = 1 := by
      rw [← sampleExpectation_def]
      exact sampleExpectation_const (k₂ - k₁) F 1
    rw [h1, mul_one]
  simp_rw [hinner]
  exact (sampleExpectation_def k₁ F g).symm

lemma padEstimator_isUnbiasedEstimator {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) {G : PMF (Fin n × Fin m) → ℝ}
    {g : (Fin k₁ → Fin n × Fin m) → ℝ} (hg : IsUnbiasedEstimator g G) :
    IsUnbiasedEstimator (padEstimator h g) G := by
  rw [isUnbiasedEstimator_iff] at hg ⊢
  intro F
  rw [sampleExpectation_padEstimator, hg F]

lemma sampleVariance_padEstimator {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) (F : PMF (Fin n × Fin m))
    (g : (Fin k₁ → Fin n × Fin m) → ℝ) :
    sampleVariance F (padEstimator h g) = sampleVariance F g := by
  rw [sampleVariance_def, sampleVariance_def, sampleExpectation_padEstimator]
  exact sampleExpectation_padEstimator h F (fun s ↦ (g s - sampleExpectation k₁ F g) ^ 2)

/-- For any `k₁ ≤ k₂`, a convex-minimal `k₂`-sample estimator has variance no larger than any
unbiased `k₁`-sample estimator of the same function `G`. -/
theorem sampleVariance_le_of_isConvexMinimal_le {k₁ k₂ : ℕ} (h : k₁ ≤ k₂)
    {G : PMF (Fin n × Fin m) → ℝ}
    {g₁ : (Fin k₁ → Fin n × Fin m) → ℝ} {g₂ : (Fin k₂ → Fin n × Fin m) → ℝ}
    (hg₁ : IsUnbiasedEstimator g₁ G) (hmin₂ : IsConvexMinimal g₂ G)
    (F : PMF (Fin n × Fin m)) :
    sampleVariance F g₂ ≤ sampleVariance F g₁ := by
  rw [← sampleVariance_padEstimator h F g₁]
  exact sampleVariance_le_of_isConvexMinimal hmin₂ (padEstimator_isUnbiasedEstimator h hg₁) F

end SamplePadding

/-! ### Closed-Form Convex-Minimal Estimator of Binary DMI (§3.5) -/

section BinaryConvexMinimalDMI

/-- The tally-matrix form of the `k`-sample convex-minimal unbiased estimator of unit-normalized
binary DMI. -/
def convexMinimalDMITally (k : ℕ) (q : TallyMatrix k 2 2) : ℝ :=
  let q00 : ℝ := q.toFun 0 0
  let q01 : ℝ := q.toFun 0 1
  let q10 : ℝ := q.toFun 1 0
  let q11 : ℝ := q.toFun 1 1
  (16 * ((k - 4).factorial : ℝ) / (k.factorial : ℝ)) *
    (q00 * q11 * ((q00 - 1) * (q11 - 1) - q10 * q01) +
      q10 * q01 * ((q10 - 1) * (q01 - 1) - q00 * q11))

lemma convexMinimalDMI_tally_def (k : ℕ) (q : TallyMatrix k 2 2) :
    convexMinimalDMITally k q =
      (16 * ((k - 4).factorial : ℝ) / (k.factorial : ℝ)) *
        ((q.toFun 0 0 : ℝ) * (q.toFun 1 1 : ℝ) *
            (((q.toFun 0 0 : ℝ) - 1) * ((q.toFun 1 1 : ℝ) - 1) -
              (q.toFun 1 0 : ℝ) * (q.toFun 0 1 : ℝ)) +
          (q.toFun 1 0 : ℝ) * (q.toFun 0 1 : ℝ) *
            (((q.toFun 1 0 : ℝ) - 1) * ((q.toFun 0 1 : ℝ) - 1) -
              (q.toFun 0 0 : ℝ) * (q.toFun 1 1 : ℝ))) :=
  (rfl)

/-- Sequence-level `k`-sample convex-minimal estimator of unit-normalized binary DMI. -/
def convexMinimalDMI (k : ℕ) (seq : Fin k → Fin 2 × Fin 2) : ℝ :=
  convexMinimalDMITally k (seqToTally seq)

lemma convexMinimalDMI_def (k : ℕ) :
    convexMinimalDMI k = convexMinimalDMITally k ∘ seqToTally :=
  (rfl)

@[simp, grind =]
lemma convexMinimalDMI_apply (k : ℕ) (seq : Fin k → Fin 2 × Fin 2) :
    convexMinimalDMI k seq = convexMinimalDMITally k (seqToTally seq) :=
  (rfl)

lemma isSampleOrderInvariant_convexMinimalDMI (k : ℕ) :
    IsSampleOrderInvariant (convexMinimalDMI k) :=
  (isSampleOrderInvariant_iff_exists_tally (convexMinimalDMI k)).mpr
    ⟨convexMinimalDMITally k, rfl⟩

/-- Empirical joint distribution `q / k` associated to a nonempty tally matrix `q`. -/
def empiricalPMF {k n m : ℕ} (hk : 0 < k) (q : TallyMatrix k n m) : PMF (Fin n × Fin m) :=
  ofJointMatrix (fun i j ↦ (q.toFun i j : ℝ) / (k : ℝ))
    ((isJointMatrix_iff _).mpr ⟨
      fun _ _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      by
        have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
        simp_rw [← Finset.sum_div, ← Nat.cast_sum]
        rw [q.sum_eq, div_self hk0]⟩)

@[grind =]
lemma jointMatrix_empiricalPMF {k n m : ℕ} (hk : 0 < k) (q : TallyMatrix k n m)
    (i : Fin n) (j : Fin m) :
    jointMatrix (empiricalPMF hk q) i j = (q.toFun i j : ℝ) / (k : ℝ) :=
  congrFun (congrFun (jointMatrix_ofJointMatrix _ _) i) j

/-- Ordered 4-tuple indicator expectation: for any injective map `e : Fin 4 ↪ Fin k` and target
values `v : Fin 4 → Fin n × Fin m`, the probability that `seq (e t) = v t` for all `t : Fin 4`
equals `∏ t, F (v t)`. -/
private lemma sampleExpectation_embedding_indicator {k n m : ℕ} (F : PMF (Fin n × Fin m))
    (e : Fin 4 ↪ Fin k) (v : Fin 4 → Fin n × Fin m) :
    sampleExpectation k F
        (fun seq ↦ if ∀ t : Fin 4, seq (e t) = v t then (1 : ℝ) else 0) =
      ∏ t : Fin 4, jointMatrix F (v t).1 (v t).2 := by
  classical
  let w : Fin k → (Fin n × Fin m) → ℝ := fun r p ↦
    if h : ∃ t : Fin 4, e t = r then
      if p = v h.choose then jointMatrix F p.1 p.2 else 0
    else jointMatrix F p.1 p.2
  have hseq : ∀ seq : Fin k → Fin n × Fin m,
      (∏ r : Fin k, jointMatrix F (seq r).1 (seq r).2) *
        (if ∀ t : Fin 4, seq (e t) = v t then (1 : ℝ) else 0) =
      ∏ r : Fin k, w r (seq r) := by
    intro seq
    by_cases hall : ∀ t : Fin 4, seq (e t) = v t
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hall hn), mul_one]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      dsimp only [w]
      split_ifs with hr hEq
      · rfl
      · exfalso
        have h' : seq r = seq (e hr.choose) := congrArg seq hr.choose_spec.symm
        exact hEq (h'.trans (hall hr.choose))
      · rfl
    · rw [ite_eq_right_iff.mpr (fun hy ↦ absurd hy hall), mul_zero]
      push Not at hall
      rcases hall with ⟨t, ht⟩
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ (e t)) ?_
      dsimp only [w]
      have hex : ∃ t' : Fin 4, e t' = e t := ⟨t, rfl⟩
      simp only [hex, ↓reduceDIte]
      have hch : hex.choose = t := e.injective hex.choose_spec
      rw [hch]
      exact ite_eq_right_iff.mpr (fun hEq ↦ absurd hEq ht)
  rw [sampleExpectation_def]
  simp_rw [hseq]
  rw [← Fintype.prod_sum w]
  have hsum_r : ∀ r : Fin k, (∑ p : Fin n × Fin m, w r p) =
      if h : ∃ t : Fin 4, e t = r then jointMatrix F (v h.choose).1 (v h.choose).2 else 1 := by
    intro r
    dsimp only [w]
    split_ifs with hr
    · simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · rw [Fintype.sum_prod_type]
      exact sum_jointMatrix F
  simp_rw [hsum_r]
  have hsplit := Finset.prod_filter_mul_prod_filter_not (s := (Finset.univ : Finset (Fin k)))
    (p := fun r ↦ ∃ t : Fin 4, e t = r)
    (f := fun r ↦ if h : ∃ t : Fin 4, e t = r then
      jointMatrix F (v h.choose).1 (v h.choose).2 else 1)
  rw [← hsplit]
  have hnot : (∏ r ∈ Finset.univ.filter (fun r ↦ ¬ ∃ t : Fin 4, e t = r),
      if h : ∃ t : Fin 4, e t = r then jointMatrix F (v h.choose).1 (v h.choose).2 else 1) = 1 := by
    refine Finset.prod_eq_one fun r hr ↦ ?_
    have hnr : ¬ ∃ t : Fin 4, e t = r := (Finset.mem_filter.mp hr).2
    simp only [hnr, ↓reduceDIte]
  rw [hnot, mul_one]
  have hfilt : Finset.univ.filter (fun r : Fin k ↦ ∃ t : Fin 4, e t = r) =
      Finset.univ.image e := by
    ext r
    simp
  rw [hfilt, Finset.prod_image (fun _ _ _ _ h ↦ e.injective h)]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  have hex : ∃ t' : Fin 4, e t' = e t := ⟨t, rfl⟩
  simp only [hex, ↓reduceDIte]
  have hch : hex.choose = t := e.injective hex.choose_spec
  rw [hch]

/-- Expected count of ordered 4-tuples of distinct sample indices matching
`v : Fin 4 → Fin n × Fin m`. -/
private lemma sampleExpectation_card_embedding {k n m : ℕ} (F : PMF (Fin n × Fin m))
    (v : Fin 4 → Fin n × Fin m) :
    sampleExpectation k F (fun seq ↦
        ((Finset.univ.filter fun e : Fin 4 ↪ Fin k ↦ ∀ t : Fin 4, seq (e t) = v t).card : ℝ)) =
      (k.descFactorial 4 : ℝ) * ∏ t : Fin 4, jointMatrix F (v t).1 (v t).2 := by
  classical
  have hcard : ∀ seq : Fin k → Fin n × Fin m,
      ((Finset.univ.filter fun e : Fin 4 ↪ Fin k ↦ ∀ t : Fin 4, seq (e t) = v t).card : ℝ) =
      ∑ e : Fin 4 ↪ Fin k, if ∀ t : Fin 4, seq (e t) = v t then (1 : ℝ) else 0 := by
    intro seq
    rw [Finset.sum_boole]
  simp_rw [hcard]
  rw [sampleExpectation_finset_sum]
  simp_rw [sampleExpectation_embedding_indicator]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_embedding_eq,
    Fintype.card_fin, Fintype.card_fin]

private lemma card_offDiag_real {α : Type*} (s : Finset α) :
    (s.offDiag.card : ℝ) = (s.card : ℝ) * ((s.card : ℝ) - 1) := by
  have hle : s.card ≤ s.card * s.card := Nat.le_mul_self s.card
  rw [Finset.offDiag_card, Nat.cast_sub hle, Nat.cast_mul]
  ring

private lemma card_embedding_pair_pair {k : ℕ} (seq : Fin k → Fin 2 × Fin 2)
    {a b : Fin 2 × Fin 2} (hab : a ≠ b) :
    ((Finset.univ.filter fun e : Fin 4 ↪ Fin k ↦
        ∀ t : Fin 4, seq (e t) = ![a, a, b, b] t).card : ℝ) =
      ((seqToTally seq).toFun a.1 a.2 : ℝ) * (((seqToTally seq).toFun a.1 a.2 : ℝ) - 1) *
        (((seqToTally seq).toFun b.1 b.2 : ℝ) * (((seqToTally seq).toFun b.1 b.2 : ℝ) - 1)) := by
  classical
  let Sa : Finset (Fin k) := Finset.univ.filter fun r : Fin k ↦ seq r = a
  let Sb : Finset (Fin k) := Finset.univ.filter fun r : Fin k ↦ seq r = b
  have hbij : (Finset.univ.filter fun e : Fin 4 ↪ Fin k ↦
        ∀ t : Fin 4, seq (e t) = ![a, a, b, b] t).card =
      (Sa.offDiag ×ˢ Sb.offDiag).card := by
    refine Finset.card_bij (fun e _ ↦ ((e 0, e 1), (e 2, e 3))) ?_ ?_ ?_
    · intro e he
      have hcond := (Finset.mem_filter.mp he).2
      rw [Finset.mem_product, Finset.mem_offDiag, Finset.mem_offDiag]
      refine ⟨⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcond 0⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcond 1⟩,
          fun h01 ↦ by have := e.injective h01; exact absurd this (by decide)⟩,
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcond 2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcond 3⟩,
          fun h23 ↦ by have := e.injective h23; exact absurd this (by decide)⟩⟩
    · intro e₁ _ e₂ _ heq
      have h0 : e₁ 0 = e₂ 0 := congrArg (fun p ↦ p.1.1) heq
      have h1 : e₁ 1 = e₂ 1 := congrArg (fun p ↦ p.1.2) heq
      have h2 : e₁ 2 = e₂ 2 := congrArg (fun p ↦ p.2.1) heq
      have h3 : e₁ 3 = e₂ 3 := congrArg (fun p ↦ p.2.2) heq
      refine DFunLike.ext _ _ fun t ↦ ?_
      fin_cases t <;> assumption
    · rintro ⟨⟨r₀, r₁⟩, ⟨r₂, r₃⟩⟩ hp
      rw [Finset.mem_product, Finset.mem_offDiag, Finset.mem_offDiag] at hp
      rcases hp with ⟨⟨hr₀, hr₁, h01⟩, ⟨hr₂, hr₃, h23⟩⟩
      have hs₀ : seq r₀ = a := (Finset.mem_filter.mp hr₀).2
      have hs₁ : seq r₁ = a := (Finset.mem_filter.mp hr₁).2
      have hs₂ : seq r₂ = b := (Finset.mem_filter.mp hr₂).2
      have hs₃ : seq r₃ = b := (Finset.mem_filter.mp hr₃).2
      let f : Fin 4 → Fin k := ![r₀, r₁, r₂, r₃]
      have hfinj : Function.Injective f := by
        intro t₁ t₂ hft
        fin_cases t₁ <;> fin_cases t₂ <;> simp only [f] at hft
        all_goals first
          | rfl
          | exact absurd hft h01
          | exact absurd hft.symm h01
          | exact absurd hft h23
          | exact absurd hft.symm h23
          | exact absurd (hs₀.symm.trans ((congrArg seq hft).trans hs₂)) hab
          | exact absurd (hs₀.symm.trans ((congrArg seq hft).trans hs₃)) hab
          | exact absurd (hs₁.symm.trans ((congrArg seq hft).trans hs₂)) hab
          | exact absurd (hs₁.symm.trans ((congrArg seq hft).trans hs₃)) hab
          | exact absurd (hs₀.symm.trans ((congrArg seq hft.symm).trans hs₂)) hab
          | exact absurd (hs₀.symm.trans ((congrArg seq hft.symm).trans hs₃)) hab
          | exact absurd (hs₁.symm.trans ((congrArg seq hft.symm).trans hs₂)) hab
          | exact absurd (hs₁.symm.trans ((congrArg seq hft.symm).trans hs₃)) hab
      refine ⟨⟨f, hfinj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun t ↦ ?_⟩, rfl⟩
      fin_cases t <;> simp [f, hs₀, hs₁, hs₂, hs₃]
  rw [hbij, Finset.card_product, Nat.cast_mul, card_offDiag_real, card_offDiag_real]
  have hca : Sa.card = (seqToTally seq).toFun a.1 a.2 := (seqToTally_toFun seq a.1 a.2).symm
  have hcb : Sb.card = (seqToTally seq).toFun b.1 b.2 := (seqToTally_toFun seq b.1 b.2).symm
  rw [hca, hcb]

private lemma card_embedding_four_distinct {k : ℕ} (seq : Fin k → Fin 2 × Fin 2) :
    ((Finset.univ.filter fun e : Fin 4 ↪ Fin k ↦
        ∀ t : Fin 4, seq (e t) = ![(0, 0), (0, 1), (1, 0), (1, 1)] t).card : ℝ) =
      ((seqToTally seq).toFun 0 0 : ℝ) * ((seqToTally seq).toFun 0 1 : ℝ) *
        (((seqToTally seq).toFun 1 0 : ℝ) * ((seqToTally seq).toFun 1 1 : ℝ)) := by
  classical
  let S00 : Finset (Fin k) := Finset.univ.filter fun r : Fin k ↦ seq r = (0, 0)
  let S01 : Finset (Fin k) := Finset.univ.filter fun r : Fin k ↦ seq r = (0, 1)
  let S10 : Finset (Fin k) := Finset.univ.filter fun r : Fin k ↦ seq r = (1, 0)
  let S11 : Finset (Fin k) := Finset.univ.filter fun r : Fin k ↦ seq r = (1, 1)
  have hbij : (Finset.univ.filter fun e : Fin 4 ↪ Fin k ↦
        ∀ t : Fin 4, seq (e t) = ![(0, 0), (0, 1), (1, 0), (1, 1)] t).card =
      ((S00 ×ˢ S01) ×ˢ (S10 ×ˢ S11)).card := by
    refine Finset.card_bij (fun e _ ↦ ((e 0, e 1), (e 2, e 3))) ?_ ?_ ?_
    · intro e he
      have hcond := (Finset.mem_filter.mp he).2
      rw [Finset.mem_product, Finset.mem_product, Finset.mem_product]
      exact ⟨⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcond 0⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcond 1⟩⟩,
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcond 2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcond 3⟩⟩⟩
    · intro e₁ _ e₂ _ heq
      have h0 : e₁ 0 = e₂ 0 := congrArg (fun p ↦ p.1.1) heq
      have h1 : e₁ 1 = e₂ 1 := congrArg (fun p ↦ p.1.2) heq
      have h2 : e₁ 2 = e₂ 2 := congrArg (fun p ↦ p.2.1) heq
      have h3 : e₁ 3 = e₂ 3 := congrArg (fun p ↦ p.2.2) heq
      refine DFunLike.ext _ _ fun t ↦ ?_
      fin_cases t <;> assumption
    · rintro ⟨⟨r₀, r₁⟩, ⟨r₂, r₃⟩⟩ hp
      rw [Finset.mem_product, Finset.mem_product, Finset.mem_product] at hp
      rcases hp with ⟨⟨hr₀, hr₁⟩, ⟨hr₂, hr₃⟩⟩
      have hs₀ : seq r₀ = (0, 0) := (Finset.mem_filter.mp hr₀).2
      have hs₁ : seq r₁ = (0, 1) := (Finset.mem_filter.mp hr₁).2
      have hs₂ : seq r₂ = (1, 0) := (Finset.mem_filter.mp hr₂).2
      have hs₃ : seq r₃ = (1, 1) := (Finset.mem_filter.mp hr₃).2
      let f : Fin 4 → Fin k := ![r₀, r₁, r₂, r₃]
      have hval : ∀ t : Fin 4, seq (f t) = ![(0, 0), (0, 1), (1, 0), (1, 1)] t := by
        intro t
        fin_cases t <;> simp [f, hs₀, hs₁, hs₂, hs₃]
      have hfinj : Function.Injective f := by
        intro t₁ t₂ hft
        have hseq := (hval t₁).symm.trans ((congrArg seq hft).trans (hval t₂))
        fin_cases t₁ <;> fin_cases t₂ <;> simp at hseq ⊢
      exact ⟨⟨f, hfinj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hval⟩, rfl⟩
  rw [hbij, Finset.card_product, Finset.card_product, Finset.card_product]
  push_cast
  simp only [S00, S01, S10, S11, seqToTally_toFun]

private lemma descFactorial_four_mul_factorial_sub {k : ℕ} (hk : 4 ≤ k) :
    k.descFactorial 4 * (k - 4).factorial = k.factorial := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hsub : 4 + m - 4 = m := by omega
  rw [hsub]
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero]
  have h1 : 4 + m - 3 = m + 1 := by omega
  have h2 : 4 + m - 2 = m + 2 := by omega
  have h3 : 4 + m - 1 = m + 3 := by omega
  have h4 : 4 + m = m + 4 := by omega
  rw [h1, h2, h3, h4]
  simp only [Nat.factorial_succ]
  ring

/-- Theorem 26 (unbiasedness):
for any `4 ≤ k` and any binary joint distribution `F`, the tally-matrix estimator
`convexMinimalDMITally k` is unbiased for `dmiNormalized F = 16 * det(F)^2`. -/
theorem tallyExpectation_convexMinimalDMI_tally {k : ℕ} (hk : 4 ≤ k)
    (F : PMF (Fin 2 × Fin 2)) :
    tallyExpectation F (convexMinimalDMITally k) = dmiNormalized F := by
  rw [← sampleExpectation_comp_seqToTally]
  have hdecomp : (convexMinimalDMITally k ∘ seqToTally) =
      fun seq : Fin k → Fin 2 × Fin 2 ↦
        (16 * ((k - 4).factorial : ℝ) / (k.factorial : ℝ)) *
          ((((Finset.univ.filter fun e : Fin 4 ↪ Fin k ↦
              ∀ t : Fin 4, seq (e t) = ![(0, 0), (0, 0), (1, 1), (1, 1)] t).card : ℝ) +
            ((Finset.univ.filter fun e : Fin 4 ↪ Fin k ↦
              ∀ t : Fin 4, seq (e t) = ![(1, 0), (1, 0), (0, 1), (0, 1)] t).card : ℝ)) -
            2 * ((Finset.univ.filter fun e : Fin 4 ↪ Fin k ↦
              ∀ t : Fin 4, seq (e t) = ![(0, 0), (0, 1), (1, 0), (1, 1)] t).card : ℝ)) := by
    ext seq
    rw [Function.comp_apply, convexMinimalDMI_tally_def,
      card_embedding_pair_pair seq (by decide : ((0 : Fin 2), (0 : Fin 2)) ≠ (1, 1)),
      card_embedding_pair_pair seq (by decide : ((1 : Fin 2), (0 : Fin 2)) ≠ (0, 1)),
      card_embedding_four_distinct seq]
    ring
  rw [hdecomp, sampleExpectation_smul, sampleExpectation_sub, sampleExpectation_add,
    sampleExpectation_smul,
    sampleExpectation_card_embedding F ![(0, 0), (0, 0), (1, 1), (1, 1)],
    sampleExpectation_card_embedding F ![(1, 0), (1, 0), (0, 1), (0, 1)],
    sampleExpectation_card_embedding F ![(0, 0), (0, 1), (1, 0), (1, 1)]]
  simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hfac_nat : k.descFactorial 4 * (k - 4).factorial = k.factorial :=
    descFactorial_four_mul_factorial_sub hk
  have hfac : (k.descFactorial 4 : ℝ) * ((k - 4).factorial : ℝ) = (k.factorial : ℝ) := by
    exact_mod_cast hfac_nat
  have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [dmiNormalized_def, dmi_def, Matrix.det_fin_two]
  have hcancel :
      (16 * ((k - 4).factorial : ℝ) / (k.factorial : ℝ)) * (k.descFactorial 4 : ℝ) = 16 := by
    field_simp [hkf]
    linarith [hfac]
  calc
    (16 * ((k - 4).factorial : ℝ) / (k.factorial : ℝ)) *
        ((k.descFactorial 4 : ℝ) *
            (jointMatrix F 0 0 * jointMatrix F 0 0 * jointMatrix F 1 1 * jointMatrix F 1 1) +
          (k.descFactorial 4 : ℝ) *
            (jointMatrix F 1 0 * jointMatrix F 1 0 * jointMatrix F 0 1 * jointMatrix F 0 1) -
          2 * ((k.descFactorial 4 : ℝ) *
            (jointMatrix F 0 0 * jointMatrix F 0 1 * jointMatrix F 1 0 * jointMatrix F 1 1)))
      = ((16 * ((k - 4).factorial : ℝ) / (k.factorial : ℝ)) * (k.descFactorial 4 : ℝ)) *
          (jointMatrix F 0 0 * jointMatrix F 1 1 - jointMatrix F 0 1 * jointMatrix F 1 0) ^ 2 := by
        ring
    _ = 16 * (jointMatrix F 0 0 * jointMatrix F 1 1 -
          jointMatrix F 0 1 * jointMatrix F 1 0) ^ 2 := by
        rw [hcancel]

/-- Unbiasedness of the sequence-level estimator `convexMinimalDMI k` for `4 ≤ k`. -/
theorem isUnbiasedEstimator_convexMinimalDMI {k : ℕ} (hk : 4 ≤ k) :
    IsUnbiasedEstimator (convexMinimalDMI k) dmiNormalized := by
  rw [isUnbiasedEstimator_iff]
  intro F
  rw [convexMinimalDMI_def, sampleExpectation_comp_seqToTally,
    tallyExpectation_convexMinimalDMI_tally hk F]

/-- Theorem: for `4 ≤ k`,
`convexMinimalDMI k` is the unique convex-minimal `k`-sample unbiased estimator of
`dmiNormalized`. -/
theorem isConvexMinimal_convexMinimalDMI {k : ℕ} (hk : 4 ≤ k) :
    IsConvexMinimal (convexMinimalDMI k) dmiNormalized :=
  isConvexMinimal_iff_isSampleOrderInvariant.mpr
    ⟨isUnbiasedEstimator_convexMinimalDMI hk, isSampleOrderInvariant_convexMinimalDMI k⟩

/-- Plug-in empirical DMI representation (`arxiv-main.tex:612`) of `convexMinimalDMITally k` for
`4 ≤ k`: it equals a rescaled and shifted version of `dmiNormalized` evaluated at the empirical
joint distribution `empiricalPMF`. -/
theorem convexMinimalDMI_tally_eq_plugin {k : ℕ} (hk : 4 ≤ k) (q : TallyMatrix k 2 2) :
    convexMinimalDMITally k q =
      (((k - 4).factorial : ℝ) * (k : ℝ) ^ 4 / (k.factorial : ℝ)) *
        (dmiNormalized (empiricalPMF (by omega) q) +
          (16 / (k : ℝ) ^ 4) *
            ((q.toFun 0 0 : ℝ) * (q.toFun 1 1 : ℝ) *
                (1 - (q.toFun 0 0 : ℝ) - (q.toFun 1 1 : ℝ)) +
              (q.toFun 0 1 : ℝ) * (q.toFun 1 0 : ℝ) *
                (1 - (q.toFun 0 1 : ℝ) - (q.toFun 1 0 : ℝ)))) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [convexMinimalDMI_tally_def, dmiNormalized_def, dmi_def, Matrix.det_fin_two]
  simp only [jointMatrix_empiricalPMF]
  field_simp [hk0, hkf]
  ring

/-- Variance of the convex-minimal binary DMI estimator is nonincreasing in the sample size `k`
for `4 ≤ k₁ ≤ k₂`. -/
theorem sampleVariance_convexMinimalDMI_antitone {k₁ k₂ : ℕ} (hk₁ : 4 ≤ k₁) (hle : k₁ ≤ k₂)
    (F : PMF (Fin 2 × Fin 2)) :
    sampleVariance F (convexMinimalDMI k₂) ≤ sampleVariance F (convexMinimalDMI k₁) :=
  sampleVariance_le_of_isConvexMinimal_le hle
    (isUnbiasedEstimator_convexMinimalDMI hk₁)
    (isConvexMinimal_convexMinimalDMI (hk₁.trans hle)) F

/-! ### Four-Sample Binary DMI Lookup Table (Corollary 3.5) -/

/-- Corollary 27 (lookup table): explicit evaluation of `convexMinimalDMITally 4` on every
`4`-sample binary tally matrix. -/
theorem convexMinimalDMI_tally_four (q : TallyMatrix 4 2 2) :
    convexMinimalDMITally 4 q =
      if (q.toFun 0 0, q.toFun 0 1, q.toFun 1 0, q.toFun 1 1) = (2, 0, 0, 2) ∨
          (q.toFun 0 0, q.toFun 0 1, q.toFun 1 0, q.toFun 1 1) = (0, 2, 2, 0) then (8 : ℝ) / 3
      else if (q.toFun 0 0, q.toFun 0 1, q.toFun 1 0, q.toFun 1 1) = (1, 1, 1, 1) then -(4 : ℝ) / 3
      else 0 := by
  have hsum : q.toFun 0 0 + q.toFun 0 1 + q.toFun 1 0 + q.toFun 1 1 = 4 := by
    have h := q.sum_eq
    simp only [Fin.sum_univ_two] at h
    omega
  rw [convexMinimalDMI_tally_def]
  have hfac : (16 * ((4 - 4).factorial : ℝ) / (Nat.factorial 4 : ℝ)) = 2 / 3 := by
    norm_num [Nat.factorial]
  rw [hfac]
  set a : ℕ := q.toFun 0 0
  set b : ℕ := q.toFun 0 1
  set c : ℕ := q.toFun 1 0
  set d : ℕ := q.toFun 1 1
  split_ifs with h1 h2
  · rcases h1 with h1 | h1 <;>
      rcases Prod.mk.inj h1 with ⟨ha, hbcd⟩ <;>
      rcases Prod.mk.inj hbcd with ⟨hb, hcd⟩ <;>
      rcases Prod.mk.inj hcd with ⟨hc, hd⟩ <;>
      rw [ha, hb, hc, hd] <;>
      norm_num
  · rcases Prod.mk.inj h2 with ⟨ha, hbcd⟩
    rcases Prod.mk.inj hbcd with ⟨hb, hcd⟩
    rcases Prod.mk.inj hcd with ⟨hc, hd⟩
    rw [ha, hb, hc, hd]
    norm_num
  · have hneq1 : ¬ (a = 2 ∧ b = 0 ∧ c = 0 ∧ d = 2) := fun ⟨ha, hb, hc, hd⟩ ↦
      h1 (Or.inl (by simp [ha, hb, hc, hd]))
    have hneq2 : ¬ (a = 0 ∧ b = 2 ∧ c = 2 ∧ d = 0) := fun ⟨ha, hb, hc, hd⟩ ↦
      h1 (Or.inr (by simp [ha, hb, hc, hd]))
    have hneq3 : ¬ (a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1) := fun ⟨ha, hb, hc, hd⟩ ↦
      h2 (by simp [ha, hb, hc, hd])
    have ht1 : (a : ℝ) * (d : ℝ) * (((a : ℝ) - 1) * ((d : ℝ) - 1)) = 0 := by
      have hor : a = 0 ∨ a = 1 ∨ d = 0 ∨ d = 1 := by omega
      rcases hor with h | h | h | h <;> simp [h]
    have ht2 : (c : ℝ) * (b : ℝ) * (((c : ℝ) - 1) * ((b : ℝ) - 1)) = 0 := by
      have hor : c = 0 ∨ c = 1 ∨ b = 0 ∨ b = 1 := by omega
      rcases hor with h | h | h | h <;> simp [h]
    have ht3 : (a : ℝ) * (b : ℝ) * (c : ℝ) * (d : ℝ) = 0 := by
      have hor : a = 0 ∨ b = 0 ∨ c = 0 ∨ d = 0 := by omega
      rcases hor with h | h | h | h <;> simp [h]
    have hrewrite :
        (a : ℝ) * (d : ℝ) * (((a : ℝ) - 1) * ((d : ℝ) - 1) - (c : ℝ) * (b : ℝ)) +
          (c : ℝ) * (b : ℝ) * (((c : ℝ) - 1) * ((b : ℝ) - 1) - (a : ℝ) * (d : ℝ)) =
        (a : ℝ) * (d : ℝ) * (((a : ℝ) - 1) * ((d : ℝ) - 1)) +
          (c : ℝ) * (b : ℝ) * (((c : ℝ) - 1) * ((b : ℝ) - 1)) -
          2 * ((a : ℝ) * (b : ℝ) * (c : ℝ) * (d : ℝ)) := by
      ring
    rw [hrewrite, ht1, ht2, ht3]
    norm_num

/-- Corollary 27 (convex-minimality): the 4-sample estimator `convexMinimalDMI 4` is the unique
convex-minimal 4-sample unbiased estimator of `dmiNormalized`. -/
theorem isConvexMinimal_convexMinimalDMI_four :
    IsConvexMinimal (convexMinimalDMI 4) dmiNormalized :=
  isConvexMinimal_convexMinimalDMI (le_refl 4)

end BinaryConvexMinimalDMI

end

end Papers.arxiv_2608_16838
