module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raphaël Tinarrage, "Sharp approximate
   Carathéodory theorem and application to iterated Delaunay refinement", arXiv:2606.25854 (v1),
   https://arxiv.org/abs/2606.25854. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import TauCeti.Probability.Distributions.Categorical.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fintype.Powerset
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Pivotal Sampling Without Replacement and the Chauvet–Ruiz-Gazen Variance Bound

Given a finite index type `ι`, a target sample size `r : ℕ`, and first-order inclusion
probabilities `π : ι → ℝ` satisfying `0 ≤ π i ≤ 1` and `∑ i, π i = r`, Deville and Tillé's
*pivotal sampling* (splitting method) constructs a fixed-size random `r`-subset `R ⊆ ι` whose
marginal inclusion probabilities match `π` exactly, whose pairwise co-inclusion probabilities are
negatively associated (`ℙ(i ∈ R ∧ j ∈ R) ≤ π i * π j` for `i ≠ j`), and whose linear statistics
satisfy the Chauvet–Ruiz-Gazen variance inequality (`r ≥ 1`):
`Var(∑_{i ∈ R} a_i) ≤ ∑_i π_i a_i^2 - r⁻¹ (∑_i π_i a_i)^2`.

Because the right-hand side equals `r` times the single-draw categorical variance under sampling
with replacement with draw weights `w_i = π_i / r`, pivotal sampling without replacement never
increases the variance of any Horvitz–Thompson or Hansen–Hurwitz linear estimator relative to
independent categorical sampling with replacement, and transfers directly by finite-dimensional
orthonormal expansion on `span ℝ (range v)` to unbiased empirical barycenter approximation in
arbitrary real inner product spaces.

## Main declarations

- `ProbabilityTheory.exists_pivotalSamplingPMF`, `ProbabilityTheory.pivotalSamplingPMF`,
  `ProbabilityTheory.pivotalSamplingMeasure`, `ProbabilityTheory.pivotalSamplingMeasure_def`,
  `ProbabilityTheory.instIsProbabilityMeasurePivotalSamplingMeasure`:
  existence and chosen pivotal probability measure on `{R : Finset ι // R.card = r}` for
  prescribed inclusion probabilities `0 ≤ π i ≤ 1` summing to `r` (non-canonically selected via
  `Classical.choose` from `exists_pivotalSamplingPMF`).
- `ProbabilityTheory.pivotalSamplingMeasure_zero`,
  `ProbabilityTheory.pivotalSamplingMeasure_real_mem`,
  `ProbabilityTheory.pivotalSamplingMeasure_mem`,
  `ProbabilityTheory.pivotalSamplingMeasure_real_mem_and_mem_le`:
  degenerate `r = 0` law, exact first-order inclusion marginals, and pairwise negative dependence.
- `ProbabilityTheory.integral_pivotalSamplingMeasure`,
  `ProbabilityTheory.integral_sum_pivotalSamplingMeasure`,
  `ProbabilityTheory.integral_sum_pivotalSamplingMeasure_real`,
  `ProbabilityTheory.integral_barycenter_pivotalSamplingMeasure`:
  Bochner expectation formulas for subset sums and empirical barycenters in real Banach spaces.
- `ProbabilityTheory.integral_sum_sub_sq_pivotalSamplingMeasure_le`,
  `ProbabilityTheory.variance_sum_pivotalSamplingMeasure_zero`,
  `ProbabilityTheory.variance_sum_pivotalSamplingMeasure_le`,
  `ProbabilityTheory.variance_sum_pivotalSamplingMeasure_le_categorical`,
  `ProbabilityTheory.variance_sum_pivotalSamplingMeasure_le_toMeasure`:
  the Chauvet–Ruiz-Gazen variance inequality and direct variance domination against `r`-draw
  categorical sampling with replacement.
- `ProbabilityTheory.integral_norm_sum_sub_sq_pivotalSamplingMeasure_le`,
  `ProbabilityTheory.integral_norm_barycenter_sub_sq_pivotalSamplingMeasure_le`,
  `ProbabilityTheory.exists_finset_card_norm_barycenter_sub_sq_le`:
  Hilbert and inner-product-space `L²` empirical barycenter bounds without completeness or
  ambient finite-dimensionality hypotheses, plus deterministic subset existence.
- `ProbabilityTheory.variance_pivotalSamplingMeasure_fin_four_single`,
  `ProbabilityTheory.variance_pivotalSamplingMeasure_fin_four_const_sharp`:
  strict variance improvement (`1 / 4 < 3 / 8`) over categorical sampling with replacement and
  sharpness of the `(r : ℝ)⁻¹` subtraction constant on `Fin 4` at `r = 2`, `π ≡ 1 / 2`.

## References

- J.-C. Deville and Y. Tillé, *Unequal probability sampling without replacement through a
  splitting method*, Biometrika 85(1) (1998), 89–101.
- G. Chauvet and A. Ruiz-Gazen, *A comparison of pivotal sampling and unequal probability
  sampling with replacement*, Statistics & Probability Letters 121 (2017), 1–5, Theorem 1.
-/

public section

noncomputable section

open Convexity MeasureTheory TauCeti.Probability
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### Private `PMF` expectation and recursive splitting infrastructure -/

section PrivateHelpers

private lemma pmf_toMeasure_real_singleton {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : PMF α) (x : α) :
    p.toMeasure.real {x} = (p x).toReal := by
  rw [Measure.real, p.toMeasure_apply_singleton x (MeasurableSet.singleton x)]

private lemma pmf_toMeasure_real_eq_sum_indicator {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : PMF α) (s : Set α) :
    p.toMeasure.real s = ∑ x : α, (p x).toReal * s.indicator (fun _ ↦ (1 : ℝ)) x := by
  classical
  calc
    p.toMeasure.real s = (p.toMeasure (s.toFinset : Set α)).toReal := by
      rw [Measure.real, Set.coe_toFinset]
    _ = ∑ x ∈ s.toFinset, (p x).toReal := by
      rw [p.toMeasure_apply_finset, ENNReal.toReal_sum fun x _ ↦ p.apply_ne_top x]
    _ = ∑ x : α, if x ∈ s.toFinset then (p x).toReal else 0 := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    _ = ∑ x : α, (p x).toReal * s.indicator (fun _ ↦ (1 : ℝ)) x :=
      Finset.sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ s <;> simp [hx]

private lemma sum_toReal_pure_mul {β : Type*} [Fintype β] (b₀ : β) (F : β → ℝ) :
    ∑ b : β, (PMF.pure b₀ b).toReal * F b = F b₀ := by
  classical
  simp [PMF.pure_apply, apply_ite ENNReal.toReal]

private lemma sum_toReal_bind_mul {α β : Type*} [Fintype α] [Fintype β] (p : PMF α)
    (K : α → PMF β) (F : β → ℝ) :
    ∑ b : β, ((p.bind K) b).toReal * F b =
      ∑ a : α, (p a).toReal * ∑ b : β, (K a b).toReal * F b := by
  have hbind : ∀ b : β, ((p.bind K) b).toReal = ∑ a : α, (p a).toReal * (K a b).toReal := by
    intro b
    rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum]
    · exact Finset.sum_congr rfl fun a _ ↦ ENNReal.toReal_mul
    · exact fun a _ ↦ ENNReal.mul_ne_top (p.apply_ne_top a) ((K a).apply_ne_top b)
  simp_rw [hbind, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ ↦ by simp_rw [mul_assoc, ← Finset.mul_sum]

private lemma sum_toReal_mul_const_mul {α : Type*} [Fintype α] (p : PMF α) (c : ℝ) (F : α → ℝ) :
    ∑ a : α, (p a).toReal * (c * F a) = c * ∑ a : α, (p a).toReal * F a := by
  simp_rw [← mul_assoc, mul_comm _ c, mul_assoc, ← Finset.mul_sum]

private lemma sum_toReal_mul_linear {α : Type*} [Fintype α] (p : PMF α) (c₁ c₂ : ℝ)
    (F : α → ℝ) :
    ∑ a : α, (p a).toReal * (c₁ + c₂ * F a) =
      c₁ + c₂ * ∑ a : α, (p a).toReal * F a := by
  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul,
    sum_toReal_mul_const_mul]

private lemma sum_toReal_mul_add_linear {α : Type*} [Fintype α] (p : PMF α) (c₁ c₂ : ℝ)
    (F₁ F₂ : α → ℝ) :
    ∑ a : α, (p a).toReal * (c₁ * F₁ a + c₂ * F₂ a) =
      c₁ * (∑ a : α, (p a).toReal * F₁ a) + c₂ * (∑ a : α, (p a).toReal * F₂ a) := by
  simp_rw [mul_add, Finset.sum_add_distrib, sum_toReal_mul_const_mul]

private def splitTwo {β : Type*} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (b₁ b₂ : β) : PMF β :=
  (PMF.ofFintype
    (fun c : Bool ↦ if c then ENNReal.ofReal q else ENNReal.ofReal (1 - q))
    (by
      rw [Fintype.sum_bool]
      simp [← ENNReal.ofReal_add hq0 (sub_nonneg.mpr hq1)])).bind
    (fun c : Bool ↦ PMF.pure (if c then b₁ else b₂))

private lemma sum_toReal_splitTwo_mul {β : Type*} [Fintype β] {q : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (b₁ b₂ : β) (F : β → ℝ) :
    ∑ b : β, (splitTwo q hq0 hq1 b₁ b₂ b).toReal * F b = q * F b₁ + (1 - q) * F b₂ := by
  rw [splitTwo, sum_toReal_bind_mul, Fintype.sum_bool]
  simp_rw [sum_toReal_pure_mul]
  simp [ENNReal.toReal_ofReal hq0, ENNReal.toReal_ofReal (sub_nonneg.mpr hq1)]

private lemma exists_second_fractional {ι : Type*} [Fintype ι] {r : ℕ} {π : ι → ℝ}
    (hπ0 : ∀ i, 0 ≤ π i) (hπ1 : ∀ i, π i ≤ 1) (hsum : ∑ i, π i = r) {u : ι}
    (hu0 : 0 < π u) (hu1 : π u < 1) :
    ∃ v : ι, v ≠ u ∧ 0 < π v ∧ π v < 1 := by
  classical
  by_contra! hall
  have hbin : ∀ i ∈ Finset.univ.erase u, π i = 0 ∨ π i = 1 := by
    intro i hi
    have hne : i ≠ u := (Finset.mem_erase.mp hi).1
    by_cases h0 : π i ≤ 0
    · exact Or.inl (le_antisymm h0 (hπ0 i))
    · exact Or.inr (le_antisymm (hπ1 i) (hall i hne (lt_of_not_ge h0)))
  let T : Finset ι := (Finset.univ.erase u).filter fun i ↦ π i = 1
  have herase : ∑ i ∈ Finset.univ.erase u, π i = T.card := by
    calc
      ∑ i ∈ Finset.univ.erase u, π i = ∑ i ∈ T, π i := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi hni ↦ ?_
        rcases hbin i hi with h0 | h1
        · exact h0
        · exact False.elim (hni (Finset.mem_filter.mpr ⟨hi, h1⟩))
      _ = ∑ _i ∈ T, (1 : ℝ) := Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2
      _ = T.card := by simp
  have htot : π u + (T.card : ℝ) = r := by
    rw [← herase, Finset.add_sum_erase Finset.univ π (Finset.mem_univ u), hsum]
  have hlt : (T.card : ℝ) < (r : ℝ) := by linarith
  have hle : T.card + 1 ≤ r := Nat.succ_le_of_lt (Nat.cast_lt.mp hlt)
  have hleR : (T.card : ℝ) + 1 ≤ r := by exact_mod_cast hle
  linarith

private lemma sum_eq_pair_add_rest {ι : Type*} [Fintype ι] [DecidableEq ι] {u v : ι}
    (huv : u ≠ v) (g : ι → ℝ) :
    ∑ i : ι, g i = g u + g v + ∑ x : {i : ι // i ≠ u ∧ i ≠ v}, g x.1 := by
  have hv_mem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
  rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ u),
    ← Finset.add_sum_erase (Finset.univ.erase u) g hv_mem, ← add_assoc]
  congr 1
  exact Finset.sum_subtype ((Finset.univ.erase u).erase v) (fun i ↦ by simp [and_comm]) g

private lemma card_option_rest_lt {ι : Type*} [Fintype ι] [DecidableEq ι] {u v : ι}
    (huv : u ≠ v) :
    Fintype.card (Option {i : ι // i ≠ u ∧ i ≠ v}) < Fintype.card ι := by
  have hcard2 : 2 ≤ Fintype.card ι :=
    Finset.one_lt_card.mpr ⟨u, Finset.mem_univ u, v, Finset.mem_univ v, huv⟩
  have hrest : Fintype.card {i : ι // i ≠ u ∧ i ≠ v} = Fintype.card ι - 2 := by
    rw [Fintype.card_of_subtype ((Finset.univ.erase u).erase v) fun i ↦ by simp [and_comm]]
    have hv : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
    rw [Finset.card_erase_of_mem hv, Finset.card_erase_of_mem (Finset.mem_univ u),
      Finset.card_univ]
    omega
  rw [Fintype.card_option, hrest]
  omega

private def coreFinset {ι : Type*} [Fintype ι] [DecidableEq ι] (u v : ι)
    (S : Finset (Option {i : ι // i ≠ u ∧ i ≠ v})) : Finset ι :=
  (Finset.univ.filter fun x : {i : ι // i ≠ u ∧ i ≠ v} ↦ some x ∈ S).map
    (Function.Embedding.subtype _)

private lemma mem_coreFinset_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {u v : ι}
    {S : Finset (Option {i : ι // i ≠ u ∧ i ≠ v})} {i : ι} :
    i ∈ coreFinset u v S ↔ ∃ h : i ≠ u ∧ i ≠ v, some ⟨i, h⟩ ∈ S := by
  simp [coreFinset]

private lemma notMem_coreFinset_left {ι : Type*} [Fintype ι] [DecidableEq ι] (u v : ι)
    (S : Finset (Option {i : ι // i ≠ u ∧ i ≠ v})) : u ∉ coreFinset u v S := by
  simp [mem_coreFinset_iff]

private lemma notMem_coreFinset_right {ι : Type*} [Fintype ι] [DecidableEq ι] (u v : ι)
    (S : Finset (Option {i : ι // i ≠ u ∧ i ≠ v})) : v ∉ coreFinset u v S := by
  simp [mem_coreFinset_iff]

private lemma coe_mem_coreFinset_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {u v : ι}
    {S : Finset (Option {i : ι // i ≠ u ∧ i ≠ v})} (x : {i : ι // i ≠ u ∧ i ≠ v}) :
    x.1 ∈ coreFinset u v S ↔ some x ∈ S := by
  simp [mem_coreFinset_iff, x.2]

private lemma eq_map_some_of_none_notMem {α : Type*} [Fintype α] [DecidableEq α]
    {S : Finset (Option α)} (hnone : none ∉ S) :
    S = (Finset.univ.filter fun x : α ↦ some x ∈ S).map ⟨some, Option.some_injective α⟩ := by
  ext j
  cases j with
  | none => simp [hnone]
  | some x => simp

private lemma eq_insert_none_of_none_mem {α : Type*} [Fintype α] [DecidableEq α]
    {S : Finset (Option α)} (hnone : none ∈ S) :
    S = insert none
      ((Finset.univ.filter fun x : α ↦ some x ∈ S).map ⟨some, Option.some_injective α⟩) := by
  ext j
  cases j with
  | none => simp [hnone]
  | some x => simp

private lemma card_coreFinset_of_none_notMem {ι : Type*} [Fintype ι] [DecidableEq ι] {u v : ι}
    {S : Finset (Option {i : ι // i ≠ u ∧ i ≠ v})} (hnone : none ∉ S) :
    (coreFinset u v S).card = S.card := by
  conv_rhs => rw [eq_map_some_of_none_notMem hnone]
  simp [coreFinset]

private lemma card_coreFinset_add_one_of_none_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    {u v : ι} {S : Finset (Option {i : ι // i ≠ u ∧ i ≠ v})} (hnone : none ∈ S) :
    (coreFinset u v S).card + 1 = S.card := by
  conv_rhs => rw [eq_insert_none_of_none_mem hnone]
  rw [Finset.card_insert_of_notMem (by simp)]
  simp [coreFinset]

private lemma sum_coreFinset_of_none_notMem {ι : Type*} [Fintype ι] [DecidableEq ι] {u v : ι}
    {S : Finset (Option {i : ι // i ≠ u ∧ i ≠ v})} (hnone : none ∉ S) (a : ι → ℝ)
    (aNone : ℝ) :
    ∑ i ∈ coreFinset u v S, a i =
      ∑ j ∈ S, Option.elim j aNone (fun x ↦ a x.1) := by
  conv_rhs => rw [eq_map_some_of_none_notMem hnone]
  simp [coreFinset]

private lemma add_sum_coreFinset_of_none_mem {ι : Type*} [Fintype ι] [DecidableEq ι] {u v : ι}
    {S : Finset (Option {i : ι // i ≠ u ∧ i ≠ v})} (hnone : none ∈ S) (a : ι → ℝ)
    (aNone : ℝ) :
    aNone + ∑ i ∈ coreFinset u v S, a i =
      ∑ j ∈ S, Option.elim j aNone (fun x ↦ a x.1) := by
  conv_rhs => rw [eq_insert_none_of_none_mem hnone]
  rw [Finset.sum_insert (by simp)]
  simp [coreFinset]

/-- Bundle of pivotal sampling properties carried through strong induction on `#ι`. -/
private structure IsPivotalPMF {ι : Type*} [Fintype ι] (r : ℕ) (π : ι → ℝ)
    (p : PMF {R : Finset ι // R.card = r}) : Prop where
  marg : ∀ i : ι, ∑ R : {R : Finset ι // R.card = r},
    (p R).toReal * Set.indicator {R | i ∈ R.1} (fun _ ↦ (1 : ℝ)) R = π i
  pair : ∀ i j : ι, i ≠ j → ∑ R : {R : Finset ι // R.card = r},
    (p R).toReal * Set.indicator {R | i ∈ R.1 ∧ j ∈ R.1} (fun _ ↦ (1 : ℝ)) R ≤ π i * π j
  var : 1 ≤ r → ∀ a : ι → ℝ,
    ∑ R : {R : Finset ι // R.card = r},
      (p R).toReal * ((∑ i ∈ R.1, a i) - ∑ i, π i * a i) ^ 2 ≤
      ∑ i, π i * a i ^ 2 - (r : ℝ)⁻¹ * (∑ i, π i * a i) ^ 2

private lemma marg_of_uv_cases {ι : Type*} [Fintype ι] {r : ℕ} {π : ι → ℝ} (u v : ι)
    {q : PMF {R : Finset ι // R.card = r}}
    (hu : ∑ R, (q R).toReal * Set.indicator {R | u ∈ R.1} (fun _ ↦ (1 : ℝ)) R = π u)
    (hv : ∑ R, (q R).toReal * Set.indicator {R | v ∈ R.1} (fun _ ↦ (1 : ℝ)) R = π v)
    (hx : ∀ x : {k : ι // k ≠ u ∧ k ≠ v},
      ∑ R, (q R).toReal * Set.indicator {R | x.1 ∈ R.1} (fun _ ↦ (1 : ℝ)) R = π x.1)
    (i : ι) :
    ∑ R, (q R).toReal * Set.indicator {R | i ∈ R.1} (fun _ ↦ (1 : ℝ)) R = π i := by
  by_cases hiu : i = u
  · exact hiu ▸ hu
  · by_cases hiv : i = v
    · exact hiv ▸ hv
    · exact hx ⟨i, hiu, hiv⟩

private lemma pair_of_uv_cases {ι : Type*} [Fintype ι] {r : ℕ} {π : ι → ℝ} (u v : ι)
    {q : PMF {R : Finset ι // R.card = r}}
    (huv : ∑ R, (q R).toReal *
      Set.indicator {R | u ∈ R.1 ∧ v ∈ R.1} (fun _ ↦ (1 : ℝ)) R ≤ π u * π v)
    (hu : ∀ y : {k : ι // k ≠ u ∧ k ≠ v}, ∑ R, (q R).toReal *
      Set.indicator {R | u ∈ R.1 ∧ y.1 ∈ R.1} (fun _ ↦ (1 : ℝ)) R ≤ π u * π y.1)
    (hv : ∀ y : {k : ι // k ≠ u ∧ k ≠ v}, ∑ R, (q R).toReal *
      Set.indicator {R | v ∈ R.1 ∧ y.1 ∈ R.1} (fun _ ↦ (1 : ℝ)) R ≤ π v * π y.1)
    (hxy : ∀ x y : {k : ι // k ≠ u ∧ k ≠ v}, x ≠ y → ∑ R, (q R).toReal *
      Set.indicator {R | x.1 ∈ R.1 ∧ y.1 ∈ R.1} (fun _ ↦ (1 : ℝ)) R ≤ π x.1 * π y.1)
    (i j : ι) (hij : i ≠ j) :
    ∑ R, (q R).toReal *
      Set.indicator {R | i ∈ R.1 ∧ j ∈ R.1} (fun _ ↦ (1 : ℝ)) R ≤ π i * π j := by
  have symm : ∀ {a b : ι},
      (∑ R, (q R).toReal * Set.indicator {R | a ∈ R.1 ∧ b ∈ R.1} (fun _ ↦ (1 : ℝ)) R ≤
        π a * π b) →
      ∑ R, (q R).toReal * Set.indicator {R | b ∈ R.1 ∧ a ∈ R.1} (fun _ ↦ (1 : ℝ)) R ≤
        π b * π a := fun h ↦ by simpa only [and_comm, mul_comm] using h
  by_cases hiu : i = u
  · subst hiu
    by_cases hjv : j = v
    · exact hjv ▸ huv
    · exact hu ⟨j, hij.symm, hjv⟩
  · by_cases hiv : i = v
    · subst hiv
      by_cases hju : j = u
      · exact hju ▸ symm huv
      · exact hv ⟨j, hju, hij.symm⟩
    · by_cases hju : j = u
      · exact hju ▸ symm (hu ⟨i, hiu, hiv⟩)
      · by_cases hjv : j = v
        · exact hjv ▸ symm (hv ⟨i, hiu, hiv⟩)
        · exact hxy ⟨i, hiu, hiv⟩ ⟨j, hju, hjv⟩ fun h ↦ hij (congrArg Subtype.val h)

/-- Binary base case (`∀ i, π i = 0 ∨ π i = 1`): deterministic Dirac mass on `{i | π i = 1}`. -/
private lemma exists_isPivotalPMF_of_binary {ι : Type*} [Fintype ι] (r : ℕ) (π : ι → ℝ)
    (hsum : ∑ i, π i = r) (hbin : ∀ i, π i = 0 ∨ π i = 1) :
    ∃ p : PMF {R : Finset ι // R.card = r}, IsPivotalPMF r π p := by
  classical
  let S : Finset ι := Finset.univ.filter fun i ↦ π i = 1
  have hπ_ite : ∀ i : ι, π i = if i ∈ S then 1 else 0 := by
    intro i
    by_cases hi : i ∈ S
    · simp [hi, (Finset.mem_filter.mp hi).2]
    · have hne1 : π i ≠ 1 := fun h1 ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩)
      rcases hbin i with h0 | h1
      · simp [hi, h0]
      · exact False.elim (hne1 h1)
  have hScard_real : (S.card : ℝ) = r := by
    rw [← hsum]
    calc
      (S.card : ℝ) = ∑ _i ∈ S, (1 : ℝ) := by simp
      _ = ∑ i : ι, if i ∈ S then (1 : ℝ) else 0 := by
        rw [← Finset.sum_filter]
        simp
      _ = ∑ i : ι, π i := Finset.sum_congr rfl fun i _ ↦ (hπ_ite i).symm
  have hScard : S.card = r := Nat.cast_injective hScard_real
  refine ⟨PMF.pure ⟨S, hScard⟩, ⟨?_, ?_, ?_⟩⟩
  · intro i
    rw [sum_toReal_pure_mul, hπ_ite i]
    by_cases hi : i ∈ S <;> simp [hi]
  · intro i j _hij
    rw [sum_toReal_pure_mul, hπ_ite i, hπ_ite j]
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hi, hj]
  · intro hr a
    rw [sum_toReal_pure_mul]
    have hmean : ∑ i : ι, π i * a i = ∑ i ∈ S, a i := by
      calc
        ∑ i : ι, π i * a i = ∑ i : ι, (if i ∈ S then 1 else 0) * a i :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hπ_ite i]
        _ = ∑ i ∈ S, a i := by
          simp_rw [ite_mul, one_mul, zero_mul, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
            Finset.univ_inter]
    have hsq : ∑ i : ι, π i * a i ^ 2 = ∑ i ∈ S, a i ^ 2 := by
      calc
        ∑ i : ι, π i * a i ^ 2 = ∑ i : ι, (if i ∈ S then 1 else 0) * a i ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hπ_ite i]
        _ = ∑ i ∈ S, a i ^ 2 := by
          simp_rw [ite_mul, one_mul, zero_mul, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
            Finset.univ_inter]
    rw [hmean, sub_self, zero_pow two_ne_zero, hsq]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ)) a
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hScard] at hcs
    have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr
    have hdiv : (r : ℝ)⁻¹ * (∑ i ∈ S, a i) ^ 2 ≤ ∑ i ∈ S, a i ^ 2 := by
      rw [inv_mul_le_iff₀ hr_pos]
      linarith
    linarith

private lemma indicator_none_mem {α : Type*} {r : ℕ}
    {R' : {S : Finset (Option α) // S.card = r}} (hnone : none ∈ R'.1) :
    Set.indicator {x | none ∈ x.1} (fun _ ↦ (1 : ℝ)) R' = 1 := by simp [hnone]

private lemma indicator_none_notMem {α : Type*} {r : ℕ}
    {R' : {S : Finset (Option α) // S.card = r}} (hnone : none ∉ R'.1) :
    Set.indicator {x | none ∈ x.1} (fun _ ↦ (1 : ℝ)) R' = 0 := by simp [hnone]

/-- Deville–Tillé Case A (`π u + π v ≤ 1`): merge `(u, v)` into `none` with weight `π u + π v` at
unchanged sample size `r`, then split `none` into `u` or `v` proportionally. -/
private lemma exists_isPivotalPMF_low {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    {π : ι → ℝ} (hπ0 : ∀ i, 0 ≤ π i) {u v : ι} (huv : u ≠ v) (hu0 : 0 < π u) (hv0 : 0 < π v)
    {p' : PMF {S : Finset (Option {i : ι // i ≠ u ∧ i ≠ v}) // S.card = r}}
    (hp' : IsPivotalPMF r (fun j ↦ Option.elim j (π u + π v) (fun x ↦ π x.1)) p') :
    ∃ p : PMF {R : Finset ι // R.card = r}, IsPivotalPMF r π p := by
  let s : ℝ := π u + π v
  have hs_pos : 0 < s := by linarith
  have hs_ne : s ≠ 0 := ne_of_gt hs_pos
  have hqu0 : 0 ≤ π u / s := div_nonneg (le_of_lt hu0) (le_of_lt hs_pos)
  have hqu1 : π u / s ≤ 1 := (div_le_one hs_pos).mpr (by simp [s]; linarith)
  have hqv0 : 0 ≤ π v / s := div_nonneg (le_of_lt hv0) (le_of_lt hs_pos)
  have h1_sub_qu : 1 - π u / s = π v / s := by dsimp [s]; field_simp; ring
  let K : {S : Finset (Option {i : ι // i ≠ u ∧ i ≠ v}) // S.card = r} →
      PMF {R : Finset ι // R.card = r} := fun R' ↦
    if hnone : none ∈ R'.1 then
      have hcard_u : (insert u (coreFinset u v R'.1)).card = r := by
        rw [Finset.card_insert_of_notMem (notMem_coreFinset_left u v R'.1),
          card_coreFinset_add_one_of_none_mem hnone, R'.2]
      have hcard_v : (insert v (coreFinset u v R'.1)).card = r := by
        rw [Finset.card_insert_of_notMem (notMem_coreFinset_right u v R'.1),
          card_coreFinset_add_one_of_none_mem hnone, R'.2]
      splitTwo (π u / s) hqu0 hqu1
        ⟨insert u (coreFinset u v R'.1), hcard_u⟩
        ⟨insert v (coreFinset u v R'.1), hcard_v⟩
    else
      PMF.pure ⟨coreFinset u v R'.1, (card_coreFinset_of_none_notMem hnone).trans R'.2⟩
  refine ⟨p'.bind K, ⟨marg_of_uv_cases u v ?_ ?_ ?_, pair_of_uv_cases u v ?_ ?_ ?_ ?_, ?_⟩⟩
  · -- Marginal at `u`
    rw [sum_toReal_bind_mul]
    have hker : ∀ R', (∑ R, (K R' R).toReal * Set.indicator {R | u ∈ R.1} (fun _ ↦ (1 : ℝ)) R) =
        (π u / s) * Set.indicator {R' | none ∈ R'.1} (fun _ ↦ (1 : ℝ)) R' := fun R' ↦ by
      dsimp only [K]; split_ifs with hnone
      · rw [sum_toReal_splitTwo_mul]; simp [hnone, huv, notMem_coreFinset_left]
      · rw [sum_toReal_pure_mul]; simp [hnone, notMem_coreFinset_left]
    simp_rw [hker]
    rw [sum_toReal_mul_const_mul, hp'.marg none]
    exact div_mul_cancel₀ (π u) hs_ne
  · -- Marginal at `v`
    rw [sum_toReal_bind_mul]
    have hker : ∀ R', (∑ R, (K R' R).toReal * Set.indicator {R | v ∈ R.1} (fun _ ↦ (1 : ℝ)) R) =
        (π v / s) * Set.indicator {R' | none ∈ R'.1} (fun _ ↦ (1 : ℝ)) R' := fun R' ↦ by
      dsimp only [K]; split_ifs with hnone
      · rw [sum_toReal_splitTwo_mul, h1_sub_qu]; simp [hnone, huv.symm, notMem_coreFinset_right]
      · rw [sum_toReal_pure_mul]; simp [hnone, notMem_coreFinset_right]
    simp_rw [hker]
    rw [sum_toReal_mul_const_mul, hp'.marg none]
    exact div_mul_cancel₀ (π v) hs_ne
  · -- Marginal at `x ∉ {u, v}`
    intro x
    rw [sum_toReal_bind_mul]
    have hker : ∀ R',
        (∑ R, (K R' R).toReal * Set.indicator {R | x.1 ∈ R.1} (fun _ ↦ (1 : ℝ)) R) =
          Set.indicator {R' | some x ∈ R'.1} (fun _ ↦ (1 : ℝ)) R' := fun R' ↦ by
      dsimp only [K]; split_ifs with hnone
      · rw [sum_toReal_splitTwo_mul]
        by_cases hxs : some x ∈ R'.1 <;>
          simp [hxs, coe_mem_coreFinset_iff x, x.2.1, x.2.2]
      · rw [sum_toReal_pure_mul]
        by_cases hxs : some x ∈ R'.1 <;> simp [hxs, coe_mem_coreFinset_iff x]
    simp_rw [hker]
    exact hp'.marg (some x)
  · -- Pairwise `(u, v)`
    rw [sum_toReal_bind_mul]
    have hker : ∀ R', (∑ R, (K R' R).toReal *
        Set.indicator {R | u ∈ R.1 ∧ v ∈ R.1} (fun _ ↦ (1 : ℝ)) R) = 0 := fun R' ↦ by
      dsimp only [K]; split_ifs with hnone
      · rw [sum_toReal_splitTwo_mul]
        simp [huv, huv.symm, notMem_coreFinset_left, notMem_coreFinset_right]
      · rw [sum_toReal_pure_mul]
        simp [notMem_coreFinset_left, notMem_coreFinset_right]
    simp_rw [hker, mul_zero, Finset.sum_const_zero]
    exact mul_nonneg (hπ0 u) (hπ0 v)
  · -- Pairwise `(u, y)`
    intro y
    rw [sum_toReal_bind_mul]
    have hker : ∀ R', (∑ R, (K R' R).toReal *
        Set.indicator {R | u ∈ R.1 ∧ y.1 ∈ R.1} (fun _ ↦ (1 : ℝ)) R) =
          (π u / s) *
            Set.indicator {R' | none ∈ R'.1 ∧ some y ∈ R'.1} (fun _ ↦ (1 : ℝ)) R' := fun R' ↦ by
      dsimp only [K]; split_ifs with hnone
      · rw [sum_toReal_splitTwo_mul]
        by_cases hys : some y ∈ R'.1 <;>
          simp [hnone, hys, coe_mem_coreFinset_iff y, huv, y.2.1, notMem_coreFinset_left]
      · rw [sum_toReal_pure_mul]; simp [hnone, notMem_coreFinset_left]
    simp_rw [hker]
    rw [sum_toReal_mul_const_mul]
    calc
      (π u / s) * ∑ R', (p' R').toReal *
          Set.indicator {R' | none ∈ R'.1 ∧ some y ∈ R'.1} (fun _ ↦ (1 : ℝ)) R'
        ≤ (π u / s) * (s * π y.1) :=
          mul_le_mul_of_nonneg_left (hp'.pair none (some y) (by simp)) hqu0
      _ = π u * π y.1 := by rw [← mul_assoc, div_mul_cancel₀ _ hs_ne]
  · -- Pairwise `(v, y)`
    intro y
    rw [sum_toReal_bind_mul]
    have hker : ∀ R', (∑ R, (K R' R).toReal *
        Set.indicator {R | v ∈ R.1 ∧ y.1 ∈ R.1} (fun _ ↦ (1 : ℝ)) R) =
          (π v / s) *
            Set.indicator {R' | none ∈ R'.1 ∧ some y ∈ R'.1} (fun _ ↦ (1 : ℝ)) R' := fun R' ↦ by
      dsimp only [K]; split_ifs with hnone
      · rw [sum_toReal_splitTwo_mul, h1_sub_qu]
        by_cases hys : some y ∈ R'.1 <;>
          simp [hnone, hys, coe_mem_coreFinset_iff y, huv.symm, y.2.2, notMem_coreFinset_right]
      · rw [sum_toReal_pure_mul]; simp [hnone, notMem_coreFinset_right]
    simp_rw [hker]
    rw [sum_toReal_mul_const_mul]
    calc
      (π v / s) * ∑ R', (p' R').toReal *
          Set.indicator {R' | none ∈ R'.1 ∧ some y ∈ R'.1} (fun _ ↦ (1 : ℝ)) R'
        ≤ (π v / s) * (s * π y.1) :=
          mul_le_mul_of_nonneg_left (hp'.pair none (some y) (by simp)) hqv0
      _ = π v * π y.1 := by rw [← mul_assoc, div_mul_cancel₀ _ hs_ne]
  · -- Pairwise `(x, y)`
    intro x y hxy
    rw [sum_toReal_bind_mul]
    have hker : ∀ R', (∑ R, (K R' R).toReal *
        Set.indicator {R | x.1 ∈ R.1 ∧ y.1 ∈ R.1} (fun _ ↦ (1 : ℝ)) R) =
          Set.indicator {R' | some x ∈ R'.1 ∧ some y ∈ R'.1} (fun _ ↦ (1 : ℝ)) R' := fun R' ↦ by
      dsimp only [K]; split_ifs with hnone
      · rw [sum_toReal_splitTwo_mul]
        by_cases hxs : some x ∈ R'.1 <;> by_cases hys : some y ∈ R'.1 <;>
          simp [hxs, hys, coe_mem_coreFinset_iff, x.2.1, x.2.2, y.2.1, y.2.2]
      · rw [sum_toReal_pure_mul]
        by_cases hxs : some x ∈ R'.1 <;> by_cases hys : some y ∈ R'.1 <;>
          simp [hxs, hys, coe_mem_coreFinset_iff]
    simp_rw [hker]
    exact hp'.pair (some x) (some y) (fun h ↦ hxy (Option.some.inj h))
  · -- Chauvet–Ruiz-Gazen variance bound
    intro hr a
    let aNone : ℝ := (π u * a u + π v * a v) / s
    let a' : Option {k : ι // k ≠ u ∧ k ≠ v} → ℝ := fun j ↦ Option.elim j aNone (fun x ↦ a x.1)
    let π' : Option {k : ι // k ≠ u ∧ k ≠ v} → ℝ := fun j ↦ Option.elim j s (fun x ↦ π x.1)
    have hmean_eq : ∑ j, π' j * a' j = ∑ i, π i * a i := by
      rw [Fintype.sum_option, sum_eq_pair_add_rest huv (fun i ↦ π i * a i)]
      dsimp [π', a', aNone, s]
      rw [mul_div_cancel₀ _ hs_ne]
    rw [sum_toReal_bind_mul]
    have hker : ∀ R',
        (∑ R, (K R' R).toReal * ((∑ i ∈ R.1, a i) - ∑ i, π i * a i) ^ 2) =
          ((∑ j ∈ R'.1, a' j) - ∑ j, π' j * a' j) ^ 2 +
            ((π u / s) * a u ^ 2 + (1 - π u / s) * a v ^ 2 - aNone ^ 2) *
              Set.indicator {R' | none ∈ R'.1} (fun _ ↦ (1 : ℝ)) R' := fun R' ↦ by
      dsimp only [K]; rw [← hmean_eq]; split_ifs with hnone
      · rw [sum_toReal_splitTwo_mul, Finset.sum_insert (notMem_coreFinset_left u v R'.1),
          Finset.sum_insert (notMem_coreFinset_right u v R'.1),
          ← add_sum_coreFinset_of_none_mem hnone a aNone, indicator_none_mem hnone]
        have haNone_eq : (π u / s) * a u + (1 - π u / s) * a v = aNone := by
          rw [h1_sub_qu]; dsimp [aNone]; ring
        dsimp [a']; rw [← haNone_eq]; ring
      · rw [sum_toReal_pure_mul, sum_coreFinset_of_none_notMem hnone a aNone,
          indicator_none_notMem hnone]
        dsimp [a']; ring
    simp_rw [hker, mul_add, Finset.sum_add_distrib]
    rw [sum_toReal_mul_const_mul, hp'.marg none]
    have hextra :
        ((π u / s) * a u ^ 2 + (1 - π u / s) * a v ^ 2 - aNone ^ 2) * (π u + π v) =
          π u * a u ^ 2 + π v * a v ^ 2 - s * aNone ^ 2 := by
      rw [h1_sub_qu]
      change ((π u / s) * a u ^ 2 + (π v / s) * a v ^ 2 - aNone ^ 2) * s = _
      field_simp
    calc
      (∑ R', (p' R').toReal * ((∑ j ∈ R'.1, a' j) - ∑ j, π' j * a' j) ^ 2) +
          ((π u / s) * a u ^ 2 + (1 - π u / s) * a v ^ 2 - aNone ^ 2) * (π u + π v)
        ≤ (∑ j, π' j * a' j ^ 2 - (r : ℝ)⁻¹ * (∑ j, π' j * a' j) ^ 2) +
            (π u * a u ^ 2 + π v * a v ^ 2 - s * aNone ^ 2) :=
          add_le_add (hp'.var hr a') (le_of_eq hextra)
      _ = ∑ i, π i * a i ^ 2 - (r : ℝ)⁻¹ * (∑ i, π i * a i) ^ 2 := by
          rw [hmean_eq, Fintype.sum_option, sum_eq_pair_add_rest huv (fun i ↦ π i * a i ^ 2)]
          dsimp [π', a']
          ring

/-- Deville–Tillé Case B (`1 < π u + π v`): reduce sample size to `r - 1 ≥ 1` with merged weight
`β = π u + π v - 1`, inserting `{u, v}` when `none` is drawn and splitting `u` vs `v` otherwise. -/
private lemma exists_isPivotalPMF_high {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    {π : ι → ℝ} (hπ0 : ∀ i, 0 ≤ π i) (hsum : ∑ i, π i = r)
    {u v : ι} (huv : u ≠ v) (hu1 : π u < 1) (hv1 : π v < 1) (hhigh : 1 < π u + π v)
    {p' : PMF {S : Finset (Option {i : ι // i ≠ u ∧ i ≠ v}) // S.card = r - 1}}
    (hp' : IsPivotalPMF (r - 1) (fun j ↦ Option.elim j (π u + π v - 1) (fun x ↦ π x.1)) p') :
    ∃ p : PMF {R : Finset ι // R.card = r}, IsPivotalPMF r π p := by
  have hr_gt1_real : (1 : ℝ) < r := by
    have hpair_le : π u + π v ≤ ∑ i : ι, π i := by
      rw [sum_eq_pair_add_rest huv π]
      have hrest_nn : 0 ≤ ∑ x : {k : ι // k ≠ u ∧ k ≠ v}, π x.1 :=
        Finset.sum_nonneg fun x _ ↦ hπ0 x.1
      linarith
    linarith [hsum]
  have hr2 : 2 ≤ r := Nat.succ_le_of_lt (Nat.one_lt_cast.mp hr_gt1_real)
  have hr'1 : 1 ≤ r - 1 := by omega
  have hrr' : r - 1 + 1 = r := by omega
  let β : ℝ := π u + π v - 1
  have hβ0 : 0 < β := by dsimp [β]; linarith
  have h1_sub_β : 0 < 1 - β := by dsimp [β]; linarith
  let qu : ℝ := (1 - π v) / (1 - β)
  let qv : ℝ := 1 - qu
  have hqu0 : 0 ≤ qu := div_nonneg (by linarith) (le_of_lt h1_sub_β)
  have hqu1 : qu ≤ 1 := (div_le_one h1_sub_β).mpr (by dsimp [β]; linarith)
  have hqv0 : 0 ≤ qv := sub_nonneg.mpr hqu1
  have hqu_lin : qu - β * qu = 1 - π v := by
    rw [show qu - β * qu = qu * (1 - β) by ring]
    exact div_mul_cancel₀ _ (ne_of_gt h1_sub_β)
  have hπu_eq : π u = qu + β * qv := by
    calc
      π u = β + (1 - π v) := by dsimp [β]; ring
      _ = β + (qu - β * qu) := by rw [hqu_lin]
      _ = qu + β * qv := by dsimp [qv]; ring
  have hπv_eq : π v = qv + β * qu := by
    calc
      π v = 1 - (1 - π v) := by ring
      _ = 1 - (qu - β * qu) := by rw [hqu_lin]
      _ = qv + β * qu := by dsimp [qv]; ring
  let K : {S : Finset (Option {i : ι // i ≠ u ∧ i ≠ v}) // S.card = r - 1} →
      PMF {R : Finset ι // R.card = r} := fun R' ↦
    if hnone : none ∈ R'.1 then
      have hu_notMem : u ∉ insert v (coreFinset u v R'.1) := by
        simp [huv, notMem_coreFinset_left]
      have hcard_uv : (insert u (insert v (coreFinset u v R'.1))).card = r := by
        rw [Finset.card_insert_of_notMem hu_notMem,
          Finset.card_insert_of_notMem (notMem_coreFinset_right u v R'.1),
          card_coreFinset_add_one_of_none_mem hnone, R'.2, hrr']
      PMF.pure ⟨insert u (insert v (coreFinset u v R'.1)), hcard_uv⟩
    else
      have hcard_u : (insert u (coreFinset u v R'.1)).card = r := by
        rw [Finset.card_insert_of_notMem (notMem_coreFinset_left u v R'.1),
          card_coreFinset_of_none_notMem hnone, R'.2, hrr']
      have hcard_v : (insert v (coreFinset u v R'.1)).card = r := by
        rw [Finset.card_insert_of_notMem (notMem_coreFinset_right u v R'.1),
          card_coreFinset_of_none_notMem hnone, R'.2, hrr']
      splitTwo qu hqu0 hqu1
        ⟨insert u (coreFinset u v R'.1), hcard_u⟩
        ⟨insert v (coreFinset u v R'.1), hcard_v⟩
  refine ⟨p'.bind K, ⟨marg_of_uv_cases u v ?_ ?_ ?_, pair_of_uv_cases u v ?_ ?_ ?_ ?_, ?_⟩⟩
  · -- Marginal at `u`
    rw [sum_toReal_bind_mul]
    have hker : ∀ R', (∑ R, (K R' R).toReal * Set.indicator {R | u ∈ R.1} (fun _ ↦ (1 : ℝ)) R) =
        qu + qv * Set.indicator {R' | none ∈ R'.1} (fun _ ↦ (1 : ℝ)) R' := fun R' ↦ by
      dsimp only [K]; split_ifs with hnone
      · rw [sum_toReal_pure_mul]; simp [hnone, qv]
      · rw [sum_toReal_splitTwo_mul]; simp [hnone, huv, notMem_coreFinset_left]
    simp_rw [hker]
    rw [sum_toReal_mul_linear, hp'.marg none]
    dsimp only [Option.elim]
    linarith [hπu_eq]
  · -- Marginal at `v`
    rw [sum_toReal_bind_mul]
    have hker : ∀ R', (∑ R, (K R' R).toReal * Set.indicator {R | v ∈ R.1} (fun _ ↦ (1 : ℝ)) R) =
        qv + qu * Set.indicator {R' | none ∈ R'.1} (fun _ ↦ (1 : ℝ)) R' := fun R' ↦ by
      dsimp only [K]; split_ifs with hnone
      · rw [sum_toReal_pure_mul]; simp [hnone, qv]
      · rw [sum_toReal_splitTwo_mul]; simp [hnone, huv.symm, notMem_coreFinset_right, qv]
    simp_rw [hker]
    rw [sum_toReal_mul_linear, hp'.marg none]
    dsimp only [Option.elim]
    linarith [hπv_eq]
  · -- Marginal at `x ∉ {u, v}`
    intro x
    rw [sum_toReal_bind_mul]
    have hker : ∀ R',
        (∑ R, (K R' R).toReal * Set.indicator {R | x.1 ∈ R.1} (fun _ ↦ (1 : ℝ)) R) =
          Set.indicator {R' | some x ∈ R'.1} (fun _ ↦ (1 : ℝ)) R' := fun R' ↦ by
      dsimp only [K]; split_ifs with hnone
      · rw [sum_toReal_pure_mul]
        by_cases hxs : some x ∈ R'.1 <;> simp [hxs, coe_mem_coreFinset_iff x, x.2.1, x.2.2]
      · rw [sum_toReal_splitTwo_mul]
        by_cases hxs : some x ∈ R'.1 <;>
          simp [hxs, coe_mem_coreFinset_iff x, x.2.1, x.2.2]
    simp_rw [hker]
    exact hp'.marg (some x)
  · -- Pairwise `(u, v)`
    rw [sum_toReal_bind_mul]
    have hker : ∀ R', (∑ R, (K R' R).toReal *
        Set.indicator {R | u ∈ R.1 ∧ v ∈ R.1} (fun _ ↦ (1 : ℝ)) R) =
          Set.indicator {R' | none ∈ R'.1} (fun _ ↦ (1 : ℝ)) R' := fun R' ↦ by
      dsimp only [K]; split_ifs with hnone
      · rw [sum_toReal_pure_mul]; simp [hnone]
      · rw [sum_toReal_splitTwo_mul]
        simp [hnone, huv, huv.symm, notMem_coreFinset_left, notMem_coreFinset_right]
    simp_rw [hker]
    rw [hp'.marg none]
    dsimp only [Option.elim]
    have hprod_nn : 0 ≤ (1 - π u) * (1 - π v) := mul_nonneg (by linarith) (by linarith)
    linarith [show π u * π v - (π u + π v - 1) = (1 - π u) * (1 - π v) by ring]
  · -- Pairwise `(u, y)`
    intro y
    rw [sum_toReal_bind_mul]
    have hker : ∀ R', (∑ R, (K R' R).toReal *
        Set.indicator {R | u ∈ R.1 ∧ y.1 ∈ R.1} (fun _ ↦ (1 : ℝ)) R) =
          qu * Set.indicator {R' | some y ∈ R'.1} (fun _ ↦ (1 : ℝ)) R' +
            qv * Set.indicator {R' | none ∈ R'.1 ∧ some y ∈ R'.1} (fun _ ↦ (1 : ℝ)) R' :=
      fun R' ↦ by
        dsimp only [K]; split_ifs with hnone
        · rw [sum_toReal_pure_mul]
          by_cases hys : some y ∈ R'.1 <;>
            simp [hnone, hys, coe_mem_coreFinset_iff y, y.2.1, y.2.2, qv]
        · rw [sum_toReal_splitTwo_mul]
          by_cases hys : some y ∈ R'.1 <;>
            simp [hnone, hys, coe_mem_coreFinset_iff y, huv, y.2.1, y.2.2, notMem_coreFinset_left]
    simp_rw [hker]
    rw [sum_toReal_mul_add_linear, hp'.marg (some y)]
    calc
      qu * π y.1 + qv * ∑ R', (p' R').toReal *
          Set.indicator {R' | none ∈ R'.1 ∧ some y ∈ R'.1} (fun _ ↦ (1 : ℝ)) R'
        ≤ qu * π y.1 + qv * (β * π y.1) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left (hp'.pair none (some y) (by simp)) hqv0)
      _ = π u * π y.1 := by rw [hπu_eq]; ring
  · -- Pairwise `(v, y)`
    intro y
    rw [sum_toReal_bind_mul]
    have hker : ∀ R', (∑ R, (K R' R).toReal *
        Set.indicator {R | v ∈ R.1 ∧ y.1 ∈ R.1} (fun _ ↦ (1 : ℝ)) R) =
          qv * Set.indicator {R' | some y ∈ R'.1} (fun _ ↦ (1 : ℝ)) R' +
            qu * Set.indicator {R' | none ∈ R'.1 ∧ some y ∈ R'.1} (fun _ ↦ (1 : ℝ)) R' :=
      fun R' ↦ by
        dsimp only [K]; split_ifs with hnone
        · rw [sum_toReal_pure_mul]
          by_cases hys : some y ∈ R'.1 <;>
            simp [hnone, hys, coe_mem_coreFinset_iff y, y.2.1, y.2.2, qv]
        · rw [sum_toReal_splitTwo_mul]
          by_cases hys : some y ∈ R'.1 <;>
            simp [hnone, hys, coe_mem_coreFinset_iff y, huv.symm, y.2.1, y.2.2,
              notMem_coreFinset_right, qv]
    simp_rw [hker]
    rw [sum_toReal_mul_add_linear, hp'.marg (some y)]
    calc
      qv * π y.1 + qu * ∑ R', (p' R').toReal *
          Set.indicator {R' | none ∈ R'.1 ∧ some y ∈ R'.1} (fun _ ↦ (1 : ℝ)) R'
        ≤ qv * π y.1 + qu * (β * π y.1) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left (hp'.pair none (some y) (by simp)) hqu0)
      _ = π v * π y.1 := by rw [hπv_eq]; ring
  · -- Pairwise `(x, y)`
    intro x y hxy
    rw [sum_toReal_bind_mul]
    have hker : ∀ R', (∑ R, (K R' R).toReal *
        Set.indicator {R | x.1 ∈ R.1 ∧ y.1 ∈ R.1} (fun _ ↦ (1 : ℝ)) R) =
          Set.indicator {R' | some x ∈ R'.1 ∧ some y ∈ R'.1} (fun _ ↦ (1 : ℝ)) R' := fun R' ↦ by
      dsimp only [K]; split_ifs with hnone
      · rw [sum_toReal_pure_mul]
        by_cases hxs : some x ∈ R'.1 <;> by_cases hys : some y ∈ R'.1 <;>
          simp [hxs, hys, coe_mem_coreFinset_iff, x.2.1, x.2.2, y.2.1, y.2.2]
      · rw [sum_toReal_splitTwo_mul]
        by_cases hxs : some x ∈ R'.1 <;> by_cases hys : some y ∈ R'.1 <;>
          simp [hxs, hys, coe_mem_coreFinset_iff, x.2.1, x.2.2, y.2.1, y.2.2]
    simp_rw [hker]
    exact hp'.pair (some x) (some y) (fun h ↦ hxy (Option.some.inj h))
  · -- Chauvet–Ruiz-Gazen variance bound via exact sum-of-squares decomposition
    intro _hr a
    let m0 : ℝ := qu * a u + qv * a v
    let aStar : ℝ := qv * a u + qu * a v
    let a' : Option {k : ι // k ≠ u ∧ k ≠ v} → ℝ := fun j ↦ Option.elim j aStar (fun x ↦ a x.1)
    let π' : Option {k : ι // k ≠ u ∧ k ≠ v} → ℝ := fun j ↦ Option.elim j β (fun x ↦ π x.1)
    let S' : ℝ := ∑ j, π' j * a' j
    have hmean_eq : m0 + S' = ∑ i, π i * a i := by
      rw [sum_eq_pair_add_rest huv (fun i ↦ π i * a i)]
      dsimp [S', π', a', m0, aStar]
      rw [Fintype.sum_option]
      dsimp only [Option.elim]
      rw [hπu_eq, hπv_eq]; ring
    rw [sum_toReal_bind_mul]
    have hker : ∀ R',
        (∑ R, (K R' R).toReal * ((∑ i ∈ R.1, a i) - ∑ i, π i * a i) ^ 2) =
          ((∑ j ∈ R'.1, a' j) - S') ^ 2 +
            (qu * qv * (a u - a v) ^ 2 + (-(qu * qv * (a u - a v) ^ 2)) *
              Set.indicator {R' | none ∈ R'.1} (fun _ ↦ (1 : ℝ)) R') := fun R' ↦ by
      dsimp only [K]; rw [← hmean_eq]; split_ifs with hnone
      · have hu_notMem : u ∉ insert v (coreFinset u v R'.1) := by
          simp [huv, notMem_coreFinset_left]
        rw [sum_toReal_pure_mul, Finset.sum_insert hu_notMem,
          Finset.sum_insert (notMem_coreFinset_right u v R'.1),
          ← add_assoc, (by dsimp [m0, aStar, qv]; ring : a u + a v = m0 + aStar), add_assoc,
          add_sum_coreFinset_of_none_mem hnone a aStar, indicator_none_mem hnone]
        dsimp [a']; ring
      · rw [sum_toReal_splitTwo_mul, Finset.sum_insert (notMem_coreFinset_left u v R'.1),
          Finset.sum_insert (notMem_coreFinset_right u v R'.1),
          sum_coreFinset_of_none_notMem hnone a aStar, indicator_none_notMem hnone]
        dsimp [m0, qv, a']; ring
    simp_rw [hker, mul_add, Finset.sum_add_distrib]
    rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul, sum_toReal_mul_const_mul, hp'.marg none]
    dsimp only [Option.elim]
    have hextra :
        qu * qv * (a u - a v) ^ 2 + -(qu * qv * (a u - a v) ^ 2) * (π u + π v - 1) =
          (1 - β) * qu * qv * (a u - a v) ^ 2 := by dsimp [β]; ring
    rw [hextra]
    have hpiece1 :
        π u * a u ^ 2 + π v * a v ^ 2 - β * aStar ^ 2 - (1 - β) * qu * qv * (a u - a v) ^ 2 =
          m0 ^ 2 + 2 * β * qu * qv * (a u - a v) ^ 2 := by
      rw [hπu_eq, hπv_eq]; dsimp [m0, aStar, qv]; ring
    have hr'_pos : (0 : ℝ) < (r - 1 : ℕ) := by exact_mod_cast hr'1
    have hr_pos : (0 : ℝ) < r := by exact_mod_cast (by omega : 1 ≤ r)
    have hr_cast : (r : ℝ) = ((r - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast hrr'.symm
    have hpiece2 :
        m0 ^ 2 + ((r - 1 : ℕ) : ℝ)⁻¹ * S' ^ 2 - (r : ℝ)⁻¹ * (m0 + S') ^ 2 =
          (((r - 1 : ℕ) : ℝ) * (r : ℝ))⁻¹ * (((r - 1 : ℕ) : ℝ) * m0 - S') ^ 2 := by
      have hr'_ne : ((r - 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hr'_pos
      have hr_ne : (r : ℝ) ≠ 0 := ne_of_gt hr_pos
      rw [hr_cast]; field_simp; ring
    have hgap_nonneg :
        0 ≤ 2 * β * qu * qv * (a u - a v) ^ 2 +
          (((r - 1 : ℕ) : ℝ) * (r : ℝ))⁻¹ * (((r - 1 : ℕ) : ℝ) * m0 - S') ^ 2 := by positivity
    have hstep_le :
        (∑ j, π' j * a' j ^ 2 - ((r - 1 : ℕ) : ℝ)⁻¹ * S' ^ 2) +
            (1 - β) * qu * qv * (a u - a v) ^ 2 ≤
          ∑ i, π i * a i ^ 2 - (r : ℝ)⁻¹ * (∑ i, π i * a i) ^ 2 := by
      rw [← hmean_eq, sum_eq_pair_add_rest huv (fun i ↦ π i * a i ^ 2)]
      dsimp [π', a']; rw [Fintype.sum_option]; dsimp only [Option.elim]
      linarith [hpiece1, hpiece2, hgap_nonneg]
    exact le_trans (add_le_add (hp'.var hr'1 a') le_rfl) hstep_le

private lemma exists_isPivotalPMF_aux :
    ∀ (n : ℕ) {ι : Type*} [Fintype ι], Fintype.card ι ≤ n →
      ∀ (r : ℕ) (π : ι → ℝ), (∀ i, 0 ≤ π i) → (∀ i, π i ≤ 1) → ∑ i, π i = r →
        ∃ p : PMF {R : Finset ι // R.card = r}, IsPivotalPMF r π p
  | 0, ι, _, hn, r, π, _hπ0, _hπ1, hsum => by
      have hempty : IsEmpty ι := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hn)
      exact exists_isPivotalPMF_of_binary r π hsum fun i ↦ hempty.elim i
  | n + 1, ι, _, hn, r, π, hπ0, hπ1, hsum => by
      classical
      by_cases hbin : ∀ i : ι, π i = 0 ∨ π i = 1
      · exact exists_isPivotalPMF_of_binary r π hsum hbin
      · push Not at hbin
        rcases hbin with ⟨u, hu0_ne, hu1_ne⟩
        have hu0 : 0 < π u := lt_of_le_of_ne (hπ0 u) (Ne.symm hu0_ne)
        have hu1 : π u < 1 := lt_of_le_of_ne (hπ1 u) hu1_ne
        rcases exists_second_fractional hπ0 hπ1 hsum hu0 hu1 with ⟨v, hvu, hv0, hv1⟩
        have huv : u ≠ v := hvu.symm
        have hlt : Fintype.card (Option {i : ι // i ≠ u ∧ i ≠ v}) < Fintype.card ι :=
          card_option_rest_lt huv
        have hn' : Fintype.card (Option {i : ι // i ≠ u ∧ i ≠ v}) ≤ n := by omega
        by_cases hlow : π u + π v ≤ 1
        · let π' : Option {i : ι // i ≠ u ∧ i ≠ v} → ℝ :=
            fun j ↦ Option.elim j (π u + π v) (fun x ↦ π x.1)
          have hπ'0 : ∀ j, 0 ≤ π' j := fun j ↦ Option.casesOn j (by dsimp [π']; linarith)
            fun x ↦ hπ0 x.1
          have hπ'1 : ∀ j, π' j ≤ 1 := fun j ↦ Option.casesOn j hlow fun x ↦ hπ1 x.1
          have hsum' : ∑ j, π' j = r := by
            rw [Fintype.sum_option, ← hsum, sum_eq_pair_add_rest huv π]; rfl
          rcases exists_isPivotalPMF_aux n hn' r π' hπ'0 hπ'1 hsum' with ⟨p', hp'⟩
          exact exists_isPivotalPMF_low hπ0 huv hu0 hv0 hp'
        · have hhigh : 1 < π u + π v := lt_of_not_ge hlow
          let π' : Option {i : ι // i ≠ u ∧ i ≠ v} → ℝ :=
            fun j ↦ Option.elim j (π u + π v - 1) (fun x ↦ π x.1)
          have hπ'0 : ∀ j, 0 ≤ π' j := fun j ↦ Option.casesOn j (by dsimp [π']; linarith)
            fun x ↦ hπ0 x.1
          have hπ'1 : ∀ j, π' j ≤ 1 := fun j ↦ Option.casesOn j (by dsimp [π']; linarith)
            fun x ↦ hπ1 x.1
          have hr1 : 1 ≤ r := by
            have hpair_le : π u + π v ≤ ∑ i : ι, π i := by
              rw [sum_eq_pair_add_rest huv π]
              have hnn : 0 ≤ ∑ x : {i : ι // i ≠ u ∧ i ≠ v}, π x.1 :=
                Finset.sum_nonneg fun x _ ↦ hπ0 x.1
              linarith
            exact le_of_lt (Nat.one_lt_cast.mp (by linarith [hsum] : (1 : ℝ) < r))
          have hsum' : ∑ j, π' j = (r - 1 : ℕ) := by
            rw [Fintype.sum_option, Nat.cast_sub hr1, Nat.cast_one, ← hsum,
              sum_eq_pair_add_rest huv π]
            dsimp [π']
            ring
          rcases exists_isPivotalPMF_aux n hn' (r - 1) π' hπ'0 hπ'1 hsum' with ⟨p', hp'⟩
          exact exists_isPivotalPMF_high hπ0 hsum huv hu1 hv1 hhigh hp'

end PrivateHelpers

/-! ### Existence, Pivotal Sampling Law, and Inclusion Marginals -/

section PivotalLaw

variable {ι : Type*} [Fintype ι]

/-- **Deville–Tillé Existence and Chauvet–Ruiz-Gazen Theorem (`PMF` form)**: for any finite index
type `ι`, target cardinality `r : ℕ`, and inclusion weights `π : ι → ℝ` with `0 ≤ π i ≤ 1` and
`∑ i, π i = r`, there exists a probability mass function `p` supported on `r`-element subsets of
`ι` having exact first-order inclusion probabilities `π`, negatively associated pairwise
co-inclusion probabilities `≤ π i * π j` (`i ≠ j`), and linear-statistic variance at most
`∑ i, π i * a i ^ 2 - (r : ℝ)⁻¹ * (∑ i, π i * a i) ^ 2` whenever `1 ≤ r`. -/
theorem exists_pivotalSamplingPMF (r : ℕ) (π : ι → ℝ) (hπ0 : ∀ i, 0 ≤ π i)
    (hπ1 : ∀ i, π i ≤ 1) (hsum : ∑ i, π i = r) :
    ∃ p : PMF {R : Finset ι // R.card = r},
      (∀ i : ι, p.toMeasure.real {R | i ∈ R.1} = π i) ∧
      (∀ i j : ι, i ≠ j → p.toMeasure.real {R | i ∈ R.1 ∧ j ∈ R.1} ≤ π i * π j) ∧
      (1 ≤ r → ∀ a : ι → ℝ,
        ∑ R : {R : Finset ι // R.card = r},
          (p R).toReal * ((∑ i ∈ R.1, a i) - ∑ i, π i * a i) ^ 2 ≤
          ∑ i, π i * a i ^ 2 - (r : ℝ)⁻¹ * (∑ i, π i * a i) ^ 2) := by
  rcases exists_isPivotalPMF_aux (Fintype.card ι) le_rfl r π hπ0 hπ1 hsum with
    ⟨p, ⟨hmarg, hpair, hvar⟩⟩
  refine ⟨p, fun i ↦ ?_, fun i j hij ↦ ?_, hvar⟩
  · rw [pmf_toMeasure_real_eq_sum_indicator]
    exact hmarg i
  · rw [pmf_toMeasure_real_eq_sum_indicator]
    exact hpair i j hij

/-- A pivotal-sampling probability mass function on `{R : Finset ι // R.card = r}` for first-order
inclusion probabilities `π : ι → ℝ` satisfying `0 ≤ π i ≤ 1` and `∑ i, π i = r`.

Note that this law is chosen non-canonically via `exists_pivotalSamplingPMF`: it is guaranteed to
have exact first-order marginals `π`, pairwise negative dependence, and the Chauvet–Ruiz-Gazen
variance bound, rather than fixing a unique pivotal splitting order. -/
def pivotalSamplingPMF (r : ℕ) (π : ι → ℝ) (hπ0 : ∀ i, 0 ≤ π i) (hπ1 : ∀ i, π i ≤ 1)
    (hsum : ∑ i, π i = r) : PMF {R : Finset ι // R.card = r} :=
  (exists_pivotalSamplingPMF r π hπ0 hπ1 hsum).choose

/-- A pivotal-sampling probability measure on `{R : Finset ι // R.card = r}` associated to
first-order inclusion probabilities `π : ι → ℝ` satisfying `0 ≤ π i ≤ 1` and `∑ i, π i = r`,
induced by the non-canonically chosen `pivotalSamplingPMF`. -/
def pivotalSamplingMeasure (r : ℕ) (π : ι → ℝ) (hπ0 : ∀ i, 0 ≤ π i) (hπ1 : ∀ i, π i ≤ 1)
    (hsum : ∑ i, π i = r) : Measure {R : Finset ι // R.card = r} :=
  (pivotalSamplingPMF r π hπ0 hπ1 hsum).toMeasure

/-- Unfolding formula expressing `pivotalSamplingMeasure` as the measure induced by
`pivotalSamplingPMF`. -/
theorem pivotalSamplingMeasure_def (r : ℕ) (π : ι → ℝ) (hπ0 : ∀ i, 0 ≤ π i)
    (hπ1 : ∀ i, π i ≤ 1) (hsum : ∑ i, π i = r) :
    pivotalSamplingMeasure r π hπ0 hπ1 hsum =
      (pivotalSamplingPMF r π hπ0 hπ1 hsum).toMeasure := by rfl

/-- `pivotalSamplingMeasure r π hπ0 hπ1 hsum` is a probability measure on `r`-subsets of `ι`. -/
instance instIsProbabilityMeasurePivotalSamplingMeasure (r : ℕ) (π : ι → ℝ)
    (hπ0 : ∀ i, 0 ≤ π i) (hπ1 : ∀ i, π i ≤ 1) (hsum : ∑ i, π i = r) :
    IsProbabilityMeasure (pivotalSamplingMeasure r π hπ0 hπ1 hsum) :=
  PMF.toMeasure.isProbabilityMeasure _

/-- Real singleton mass of `pivotalSamplingMeasure` at an `r`-subset `R`. -/
@[simp, grind =]
theorem pivotalSamplingMeasure_real_singleton {r : ℕ} {π : ι → ℝ} (hπ0 : ∀ i, 0 ≤ π i)
    (hπ1 : ∀ i, π i ≤ 1) (hsum : ∑ i, π i = r) (R : {R : Finset ι // R.card = r}) :
    (pivotalSamplingMeasure r π hπ0 hπ1 hsum).real {R} =
      (pivotalSamplingPMF r π hπ0 hπ1 hsum R).toReal :=
  pmf_toMeasure_real_singleton _ R

/-- At sample size `r = 0`, `pivotalSamplingMeasure` concentrates deterministically on the empty
subset. -/
@[simp]
theorem pivotalSamplingMeasure_zero {π : ι → ℝ} (hπ0 : ∀ i, 0 ≤ π i) (hπ1 : ∀ i, π i ≤ 1)
    (hsum : ∑ i, π i = (0 : ℕ)) :
    pivotalSamplingMeasure 0 π hπ0 hπ1 hsum = Measure.dirac ⟨∅, Finset.card_empty⟩ := by
  let e : {R : Finset ι // R.card = 0} := ⟨∅, Finset.card_empty⟩
  have hsub : Subsingleton {R : Finset ι // R.card = 0} :=
    ⟨fun R₁ R₂ ↦ Subtype.ext
      ((Finset.card_eq_zero.mp R₁.2).trans (Finset.card_eq_zero.mp R₂.2).symm)⟩
  refine Measure.ext_of_singleton fun R ↦ ?_
  have hRe : R = e := Subsingleton.elim R e
  subst hRe
  have huniv : ({e} : Set {R : Finset ι // R.card = 0}) = Set.univ := by
    ext R'
    simp [Subsingleton.elim R' e]
  rw [huniv, measure_univ, Measure.dirac_apply_of_mem (Set.mem_univ e)]

/-- Exact first-order inclusion probability (`ℝ`-valued): each unit `i : ι` belongs to the sampled
`r`-subset `R` with probability `π i`. -/
@[simp]
theorem pivotalSamplingMeasure_real_mem {r : ℕ} {π : ι → ℝ} (hπ0 : ∀ i, 0 ≤ π i)
    (hπ1 : ∀ i, π i ≤ 1) (hsum : ∑ i, π i = r) (i : ι) :
    (pivotalSamplingMeasure r π hπ0 hπ1 hsum).real {R | i ∈ R.1} = π i :=
  (exists_pivotalSamplingPMF r π hπ0 hπ1 hsum).choose_spec.1 i

/-- Exact first-order inclusion probability (`ℝ≥0∞`-valued) under `pivotalSamplingMeasure`. -/
@[simp]
theorem pivotalSamplingMeasure_mem {r : ℕ} {π : ι → ℝ} (hπ0 : ∀ i, 0 ≤ π i)
    (hπ1 : ∀ i, π i ≤ 1) (hsum : ∑ i, π i = r) (i : ι) :
    pivotalSamplingMeasure r π hπ0 hπ1 hsum {R | i ∈ R.1} = ENNReal.ofReal (π i) := by
  have hreal := pivotalSamplingMeasure_real_mem hπ0 hπ1 hsum i
  rw [← hreal, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- Pairwise negative dependence (Sen–Yates–Grundy condition): for any two distinct indices
`i ≠ j`, the joint co-inclusion probability under `pivotalSamplingMeasure` is at most
`π i * π j`. -/
theorem pivotalSamplingMeasure_real_mem_and_mem_le {r : ℕ} {π : ι → ℝ} (hπ0 : ∀ i, 0 ≤ π i)
    (hπ1 : ∀ i, π i ≤ 1) (hsum : ∑ i, π i = r) {i j : ι} (hij : i ≠ j) :
    (pivotalSamplingMeasure r π hπ0 hπ1 hsum).real {R | i ∈ R.1 ∧ j ∈ R.1} ≤ π i * π j :=
  (exists_pivotalSamplingPMF r π hπ0 hπ1 hsum).choose_spec.2.1 i j hij

end PivotalLaw

/-! ### Linear Expectations in Banach Spaces -/

section LinearExpectation

variable {ι : Type*} [Fintype ι]

/-- Bochner expectation of an observable `g : {R : Finset ι // R.card = r} → E` in a real Banach
space `E` against `pivotalSamplingMeasure` as a finite probability-weighted sum. -/
theorem integral_pivotalSamplingMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {r : ℕ} {π : ι → ℝ} (hπ0 : ∀ i, 0 ≤ π i) (hπ1 : ∀ i, π i ≤ 1)
    (hsum : ∑ i, π i = r) (g : {R : Finset ι // R.card = r} → E) :
    ∫ R, g R ∂pivotalSamplingMeasure r π hπ0 hπ1 hsum =
      ∑ R : {R : Finset ι // R.card = r},
        (pivotalSamplingPMF r π hπ0 hπ1 hsum R).toReal • g R := by
  rw [integral_fintype Integrable.of_finite]
  exact Finset.sum_congr rfl fun R _ ↦ by rw [pivotalSamplingMeasure_real_singleton]

/-- Unbiased Horvitz–Thompson / linear-sum identity in a real Banach space `E`: the Bochner
expectation of `∑ i ∈ R.1, v i` under `pivotalSamplingMeasure` equals `∑ i, π i • v i`. -/
theorem integral_sum_pivotalSamplingMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {r : ℕ} {π : ι → ℝ} (hπ0 : ∀ i, 0 ≤ π i) (hπ1 : ∀ i, π i ≤ 1)
    (hsum : ∑ i, π i = r) (v : ι → E) :
    ∫ R, (∑ i ∈ R.1, v i) ∂pivotalSamplingMeasure r π hπ0 hπ1 hsum = ∑ i, π i • v i := by
  classical
  rw [integral_pivotalSamplingMeasure]
  let p := pivotalSamplingPMF r π hπ0 hπ1 hsum
  calc
    ∑ R : {R : Finset ι // R.card = r}, (p R).toReal • ∑ i ∈ R.1, v i
      = ∑ R : {R : Finset ι // R.card = r},
          ∑ i : ι, ((p R).toReal *
            Set.indicator {R | i ∈ R.1} (fun _ ↦ (1 : ℝ)) R) • v i := by
        refine Finset.sum_congr rfl fun R _ ↦ ?_
        rw [Finset.smul_sum, ← Finset.sum_subset (Finset.subset_univ R.1)]
        · refine Finset.sum_congr rfl fun i hi ↦ ?_
          simp [hi]
        · intro i _ hi
          simp [hi]
    _ = ∑ i : ι, (∑ R : {R : Finset ι // R.card = r},
          (p R).toReal * Set.indicator {R | i ∈ R.1} (fun _ ↦ (1 : ℝ)) R) • v i := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ (Finset.sum_smul).symm
    _ = ∑ i : ι, π i • v i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hm := pivotalSamplingMeasure_real_mem hπ0 hπ1 hsum i
        rw [pivotalSamplingMeasure_def, pmf_toMeasure_real_eq_sum_indicator] at hm
        rw [hm]

/-- Scalar expectation of `∑ i ∈ R.1, a i` under `pivotalSamplingMeasure`. -/
theorem integral_sum_pivotalSamplingMeasure_real {r : ℕ} {π : ι → ℝ} (hπ0 : ∀ i, 0 ≤ π i)
    (hπ1 : ∀ i, π i ≤ 1) (hsum : ∑ i, π i = r) (a : ι → ℝ) :
    ∫ R, (∑ i ∈ R.1, a i) ∂pivotalSamplingMeasure r π hπ0 hπ1 hsum = ∑ i, π i * a i := by
  simpa only [smul_eq_mul] using integral_sum_pivotalSamplingMeasure hπ0 hπ1 hsum a

/-- Empirical barycenter unbiasedness in a real Banach space `E`: when `1 ≤ r` and `π i = r * w i`
for weights `w : ι → ℝ`, the sample average `(r : ℝ)⁻¹ • ∑ i ∈ R.1, v i` has expectation
`∑ i, w i • v i`. -/
theorem integral_barycenter_pivotalSamplingMeasure {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {r : ℕ} (hr : 1 ≤ r) {w π : ι → ℝ}
    (hπ0 : ∀ i, 0 ≤ π i) (hπ1 : ∀ i, π i ≤ 1) (hsum : ∑ i, π i = r)
    (hπ : ∀ i, π i = (r : ℝ) * w i) (v : ι → E) :
    ∫ R, ((r : ℝ)⁻¹ • ∑ i ∈ R.1, v i) ∂pivotalSamplingMeasure r π hπ0 hπ1 hsum =
      ∑ i, w i • v i := by
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [integral_smul, integral_sum_pivotalSamplingMeasure, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hπ i, smul_smul, inv_mul_cancel_left₀ hr_ne]

end LinearExpectation

/-! ### Chauvet–Ruiz-Gazen Variance Bound and Categorical Comparison -/

section VarianceBound

variable {ι : Type*} [Fintype ι]

/-- Centered second-moment form of the Chauvet–Ruiz-Gazen inequality (`1 ≤ r`). -/
theorem integral_sum_sub_sq_pivotalSamplingMeasure_le {r : ℕ} (hr : 1 ≤ r) {π : ι → ℝ}
    (hπ0 : ∀ i, 0 ≤ π i) (hπ1 : ∀ i, π i ≤ 1) (hsum : ∑ i, π i = r) (a : ι → ℝ) :
    ∫ R, ((∑ i ∈ R.1, a i) - ∑ i, π i * a i) ^ 2 ∂pivotalSamplingMeasure r π hπ0 hπ1 hsum ≤
      ∑ i, π i * a i ^ 2 - (r : ℝ)⁻¹ * (∑ i, π i * a i) ^ 2 := by
  rw [integral_pivotalSamplingMeasure, pivotalSamplingPMF]
  simpa only [smul_eq_mul] using
    (exists_pivotalSamplingPMF r π hπ0 hπ1 hsum).choose_spec.2.2 hr a

/-- At sample size `r = 0`, the variance of any subset sum under `pivotalSamplingMeasure` is `0`. -/
theorem variance_sum_pivotalSamplingMeasure_zero {π : ι → ℝ} (hπ0 : ∀ i, 0 ≤ π i)
    (hπ1 : ∀ i, π i ≤ 1) (hsum : ∑ i, π i = (0 : ℕ)) (a : ι → ℝ) :
    variance (fun R : {R : Finset ι // R.card = 0} ↦ ∑ i ∈ R.1, a i)
      (pivotalSamplingMeasure 0 π hπ0 hπ1 hsum) = 0 := by simp

/-- **Chauvet–Ruiz-Gazen Variance Inequality**: for every `1 ≤ r` and every vector `a : ι → ℝ`,
the variance of `∑ i ∈ R.1, a i` under `pivotalSamplingMeasure r π hπ0 hπ1 hsum` is at most
`∑ i, π i * a i ^ 2 - (r : ℝ)⁻¹ * (∑ i, π i * a i) ^ 2`. -/
theorem variance_sum_pivotalSamplingMeasure_le {r : ℕ} (hr : 1 ≤ r) {π : ι → ℝ}
    (hπ0 : ∀ i, 0 ≤ π i) (hπ1 : ∀ i, π i ≤ 1) (hsum : ∑ i, π i = r) (a : ι → ℝ) :
    variance (fun R ↦ ∑ i ∈ R.1, a i) (pivotalSamplingMeasure r π hπ0 hπ1 hsum) ≤
      ∑ i, π i * a i ^ 2 - (r : ℝ)⁻¹ * (∑ i, π i * a i) ^ 2 := by
  let μ := pivotalSamplingMeasure r π hπ0 hπ1 hsum
  have hmeas : Measurable (fun R : {R : Finset ι // R.card = r} ↦ ∑ i ∈ R.1, a i) :=
    Measurable.of_discrete
  rw [variance_eq_integral hmeas.aemeasurable, integral_sum_pivotalSamplingMeasure_real]
  exact integral_sum_sub_sq_pivotalSamplingMeasure_le hr hπ0 hπ1 hsum a

/-- **Comparison with Categorical Sampling with Replacement (`categoricalMeasure`)**: when `1 ≤ r`
and `π i = r * p.weights i` for a simplex weight vector `p : Convexity.StdSimplex ℝ≥0 ι`, the
variance of `∑ i ∈ R.1, a i` under pivotal sampling without replacement is at most `r` times the
single-draw variance under `categoricalMeasure p` (the exact variance of an `r`-draw independent
categorical sample with replacement). -/
theorem variance_sum_pivotalSamplingMeasure_le_categorical [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {r : ℕ} (hr : 1 ≤ r) {π : ι → ℝ} (hπ0 : ∀ i, 0 ≤ π i)
    (hπ1 : ∀ i, π i ≤ 1) (hsum : ∑ i, π i = r) (p : StdSimplex ℝ≥0 ι)
    (hp : ∀ i, π i = (r : ℝ) * (p.weights i : ℝ)) (a : ι → ℝ) :
    variance (fun R ↦ ∑ i ∈ R.1, a i) (pivotalSamplingMeasure r π hπ0 hπ1 hsum) ≤
      (r : ℝ) * variance a (categoricalMeasure p) := by
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmem : MemLp a 2 (categoricalMeasure p) := MemLp.of_discrete
  rw [variance_eq_sub hmem]
  have hint1 : (categoricalMeasure p)[a] = ∑ i, (p.weights i : ℝ) * a i := by
    simpa only [smul_eq_mul] using integral_categoricalMeasure a p
  have hint2 : (categoricalMeasure p)[a ^ 2] = ∑ i, (p.weights i : ℝ) * a i ^ 2 := by
    simpa only [Pi.pow_apply, smul_eq_mul] using integral_categoricalMeasure (fun i ↦ a i ^ 2) p
  rw [hint1, hint2]
  refine (variance_sum_pivotalSamplingMeasure_le hr hπ0 hπ1 hsum a).trans_eq ?_
  have h1 : ∑ i, π i * a i ^ 2 = (r : ℝ) * ∑ i, (p.weights i : ℝ) * a i ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hp i, mul_assoc]
  have h2 : ∑ i, π i * a i = (r : ℝ) * ∑ i, (p.weights i : ℝ) * a i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hp i, mul_assoc]
  rw [h1, h2]
  field_simp

/-- **Comparison with Discrete `PMF` Sampling with Replacement**: when `1 ≤ r` and
`π i = r * (q i).toReal` for `q : PMF ι`, the variance of `∑ i ∈ R.1, a i` under
`pivotalSamplingMeasure` is at most `(r : ℝ) * variance a q.toMeasure`. -/
theorem variance_sum_pivotalSamplingMeasure_le_toMeasure [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {r : ℕ} (hr : 1 ≤ r) {π : ι → ℝ} (hπ0 : ∀ i, 0 ≤ π i)
    (hπ1 : ∀ i, π i ≤ 1) (hsum : ∑ i, π i = r) (q : PMF ι)
    (hq : ∀ i, π i = (r : ℝ) * (q i).toReal) (a : ι → ℝ) :
    variance (fun R ↦ ∑ i ∈ R.1, a i) (pivotalSamplingMeasure r π hπ0 hπ1 hsum) ≤
      (r : ℝ) * variance a q.toMeasure := by
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmem : MemLp a 2 q.toMeasure := MemLp.of_discrete
  rw [variance_eq_sub hmem]
  have hint1 : q.toMeasure[a] = ∑ i, (q i).toReal * a i := by
    rw [integral_fintype Integrable.of_finite]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [pmf_toMeasure_real_singleton, smul_eq_mul]
  have hint2 : q.toMeasure[a ^ 2] = ∑ i, (q i).toReal * a i ^ 2 := by
    rw [integral_fintype Integrable.of_finite]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [pmf_toMeasure_real_singleton, Pi.pow_apply, smul_eq_mul]
  rw [hint1, hint2]
  refine (variance_sum_pivotalSamplingMeasure_le hr hπ0 hπ1 hsum a).trans_eq ?_
  have h1 : ∑ i, π i * a i ^ 2 = (r : ℝ) * ∑ i, (q i).toReal * a i ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hq i, mul_assoc]
  have h2 : ∑ i, π i * a i = (r : ℝ) * ∑ i, (q i).toReal * a i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hq i, mul_assoc]
  rw [h1, h2]
  field_simp

end VarianceBound

/-! ### Inner-Product-Space Empirical Barycenter Approximation -/

section InnerProductBarycenter

variable {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Vector Chauvet–Ruiz-Gazen Inequality in Real Inner Product Spaces**: for any real inner
product space `E` (without completeness or ambient finite-dimensionality assumptions), `1 ≤ r`,
and `v : ι → E`, the expected squared norm deviation of `∑ i ∈ R.1, v i` from `∑ i, π i • v i`
under `pivotalSamplingMeasure` is at most `∑ i, π i * ‖v i‖ ^ 2 - (r : ℝ)⁻¹ * ‖∑ i, π i • v i‖ ^ 2`.
-/
theorem integral_norm_sum_sub_sq_pivotalSamplingMeasure_le {r : ℕ} (hr : 1 ≤ r) {π : ι → ℝ}
    (hπ0 : ∀ i, 0 ≤ π i) (hπ1 : ∀ i, π i ≤ 1) (hsum : ∑ i, π i = r) (v : ι → E) :
    ∫ R, ‖(∑ i ∈ R.1, v i) - ∑ i, π i • v i‖ ^ 2 ∂pivotalSamplingMeasure r π hπ0 hπ1 hsum ≤
      ∑ i, π i * ‖v i‖ ^ 2 - (r : ℝ)⁻¹ * ‖∑ i, π i • v i‖ ^ 2 := by
  let V : Submodule ℝ E := Submodule.span ℝ (Set.range v)
  have hfin : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_range v)
  let b := stdOrthonormalBasis ℝ V
  let vV : ι → V := fun i ↦ ⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩
  let mV : V := ∑ i : ι, π i • vV i
  have hmV : (mV : E) = ∑ i : ι, π i • v i := by
    simp [mV, vV]
  have hsubV : ∀ R : {R : Finset ι // R.card = r},
      ‖(∑ i ∈ R.1, v i) - ∑ i, π i • v i‖ ^ 2 =
        ∑ k : Fin (Module.finrank ℝ V),
          ((∑ i ∈ R.1, ⟪b k, vV i⟫) - ∑ i, π i * ⟪b k, vV i⟫) ^ 2 := by
    intro R
    have hcoe : (∑ i ∈ R.1, v i) - ∑ i, π i • v i = (((∑ i ∈ R.1, vV i) - mV : V) : E) := by
      simp [hmV, vV]
    rw [hcoe, Submodule.norm_coe, ← b.sum_sq_inner_right]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_sub_right, inner_sum, inner_sum]
    simp_rw [inner_smul_right]
  let p := pivotalSamplingPMF r π hπ0 hπ1 hsum
  rw [integral_pivotalSamplingMeasure]
  simp_rw [smul_eq_mul, hsubV, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    ∑ k : Fin (Module.finrank ℝ V), ∑ R : {R : Finset ι // R.card = r},
        (p R).toReal * ((∑ i ∈ R.1, ⟪b k, vV i⟫) - ∑ i, π i * ⟪b k, vV i⟫) ^ 2
      ≤ ∑ k : Fin (Module.finrank ℝ V),
          (∑ i, π i * ⟪b k, vV i⟫ ^ 2 - (r : ℝ)⁻¹ * (∑ i, π i * ⟪b k, vV i⟫) ^ 2) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hk := integral_sum_sub_sq_pivotalSamplingMeasure_le hr hπ0 hπ1 hsum
          (fun i ↦ ⟪b k, vV i⟫)
        rw [integral_pivotalSamplingMeasure] at hk
        simpa only [smul_eq_mul] using hk
    _ = (∑ k, ∑ i, π i * ⟪b k, vV i⟫ ^ 2) -
          (r : ℝ)⁻¹ * ∑ k, (∑ i, π i * ⟪b k, vV i⟫) ^ 2 := by
        rw [Finset.sum_sub_distrib, Finset.mul_sum]
    _ = ∑ i, π i * ‖v i‖ ^ 2 - (r : ℝ)⁻¹ * ‖∑ i, π i • v i‖ ^ 2 := by
        congr 1
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.mul_sum, b.sum_sq_inner_right]
          rfl
        · congr 1
          rw [← hmV, Submodule.norm_coe, ← b.sum_sq_inner_right]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [inner_sum]
          simp_rw [inner_smul_right]

/-- **Empirical Barycenter `L²` Bound under Pivotal Sampling**: in any real inner product space `E`,
when `1 ≤ r` and `π i = r * w i` for weights `w : ι → ℝ`, the expected squared distance from the
equal-weight `r`-subset average `(r : ℝ)⁻¹ • ∑ i ∈ R.1, v i` to the barycenter `∑ i, w i • v i` is
at most `(r : ℝ)⁻¹ * (∑ i, w i * ‖v i‖ ^ 2 - ‖∑ i, w i • v i‖ ^ 2)`. -/
theorem integral_norm_barycenter_sub_sq_pivotalSamplingMeasure_le {r : ℕ} (hr : 1 ≤ r)
    {w π : ι → ℝ} (hπ0 : ∀ i, 0 ≤ π i) (hπ1 : ∀ i, π i ≤ 1) (hsum : ∑ i, π i = r)
    (hπ : ∀ i, π i = (r : ℝ) * w i) (v : ι → E) :
    ∫ R, ‖((r : ℝ)⁻¹ • ∑ i ∈ R.1, v i) - ∑ i, w i • v i‖ ^ 2
        ∂pivotalSamplingMeasure r π hπ0 hπ1 hsum ≤
      (r : ℝ)⁻¹ * (∑ i, w i * ‖v i‖ ^ 2 - ‖∑ i, w i • v i‖ ^ 2) := by
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr
  have hr_ne : (r : ℝ) ≠ 0 := ne_of_gt hr_pos
  have hpull : ∀ R : {R : Finset ι // R.card = r},
      ‖((r : ℝ)⁻¹ • ∑ i ∈ R.1, v i) - ∑ i, w i • v i‖ ^ 2 =
        ((r : ℝ)⁻¹) ^ 2 * ‖(∑ i ∈ R.1, v i) - ∑ i, π i • v i‖ ^ 2 := by
    intro R
    have hfactor : ((r : ℝ)⁻¹ • ∑ i ∈ R.1, v i) - ∑ i, w i • v i =
        (r : ℝ)⁻¹ • ((∑ i ∈ R.1, v i) - ∑ i, π i • v i) := by
      rw [smul_sub]
      refine congrArg (((r : ℝ)⁻¹ • ∑ i ∈ R.1, v i) - ·) ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hπ i, smul_smul, inv_mul_cancel_left₀ hr_ne]
    rw [hfactor, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hr_pos)), mul_pow]
  simp_rw [hpull]
  rw [integral_const_mul]
  calc
    ((r : ℝ)⁻¹) ^ 2 *
        ∫ R, ‖(∑ i ∈ R.1, v i) - ∑ i, π i • v i‖ ^ 2 ∂pivotalSamplingMeasure r π hπ0 hπ1 hsum
      ≤ ((r : ℝ)⁻¹) ^ 2 * (∑ i, π i * ‖v i‖ ^ 2 - (r : ℝ)⁻¹ * ‖∑ i, π i • v i‖ ^ 2) :=
        mul_le_mul_of_nonneg_left
          (integral_norm_sum_sub_sq_pivotalSamplingMeasure_le hr hπ0 hπ1 hsum v) (sq_nonneg _)
    _ = (r : ℝ)⁻¹ * (∑ i, w i * ‖v i‖ ^ 2 - ‖∑ i, w i • v i‖ ^ 2) := by
        have h1 : ∑ i, π i * ‖v i‖ ^ 2 = (r : ℝ) * ∑ i, w i * ‖v i‖ ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [hπ i, mul_assoc]
        have h2 : (∑ i, π i • v i) = (r : ℝ) • ∑ i, w i • v i := by
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [hπ i, mul_smul]
        rw [h1, h2, norm_smul, Real.norm_of_nonneg (le_of_lt hr_pos), mul_pow]
        field_simp

/-- **Without-Replacement Empirical Barycenter Subset Existence**: for `1 ≤ r` and convex weights
`w : ι → ℝ` satisfying `0 ≤ w i ≤ r⁻¹` and `∑ i, w i = 1`, there exists an `r`-element subset
`R : Finset ι` (`R.card = r`, with no repeated indices) whose unweighted sample mean approximates
`∑ i, w i • v i` within `(r : ℝ)⁻¹ * (∑ i, w i * ‖v i‖ ^ 2 - ‖∑ i, w i • v i‖ ^ 2)`. -/
theorem exists_finset_card_norm_barycenter_sub_sq_le {r : ℕ} (hr : 1 ≤ r) {w : ι → ℝ}
    (hw0 : ∀ i, 0 ≤ w i) (hwr : ∀ i, w i ≤ (r : ℝ)⁻¹) (hwsum : ∑ i, w i = 1) (v : ι → E) :
    ∃ R : Finset ι, R.card = r ∧
      ‖((r : ℝ)⁻¹ • ∑ i ∈ R, v i) - ∑ i, w i • v i‖ ^ 2 ≤
        (r : ℝ)⁻¹ * (∑ i, w i * ‖v i‖ ^ 2 - ‖∑ i, w i • v i‖ ^ 2) := by
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr
  let π : ι → ℝ := fun i ↦ (r : ℝ) * w i
  have hπ0 : ∀ i, 0 ≤ π i := fun i ↦ mul_nonneg (le_of_lt hr_pos) (hw0 i)
  have hπ1 : ∀ i, π i ≤ 1 := fun i ↦ by
    calc
      (r : ℝ) * w i ≤ (r : ℝ) * (r : ℝ)⁻¹ := mul_le_mul_of_nonneg_left (hwr i) (le_of_lt hr_pos)
      _ = 1 := mul_inv_cancel₀ (ne_of_gt hr_pos)
  have hsum : ∑ i, π i = r := by
    dsimp [π]
    rw [← Finset.mul_sum, hwsum, mul_one]
  let B : ℝ := (r : ℝ)⁻¹ * (∑ i, w i * ‖v i‖ ^ 2 - ‖∑ i, w i • v i‖ ^ 2)
  have hbound :=
    integral_norm_barycenter_sub_sq_pivotalSamplingMeasure_le hr hπ0 hπ1 hsum (fun _ ↦ rfl) v
  rw [integral_pivotalSamplingMeasure] at hbound
  by_contra! hall
  let p := pivotalSamplingPMF r π hπ0 hπ1 hsum
  have hstrict : B < ∑ R : {R : Finset ι // R.card = r},
      (p R).toReal • ‖((r : ℝ)⁻¹ • ∑ i ∈ R.1, v i) - ∑ i, w i • v i‖ ^ 2 := by
    have hsum1 : ∑ R : {R : Finset ι // R.card = r}, (p R).toReal = 1 := PMF.sum_toReal_eq_one p
    obtain ⟨R₀, _, hR₀_pos⟩ : ∃ R₀ ∈ Finset.univ, 0 < (p R₀).toReal := by
      by_contra! hle0
      have h0 : ∑ R : {R : Finset ι // R.card = r}, (p R).toReal = 0 :=
        Finset.sum_eq_zero fun R hR ↦ le_antisymm (hle0 R hR) ENNReal.toReal_nonneg
      linarith
    calc
      B = ∑ R : {R : Finset ι // R.card = r}, (p R).toReal * B := by
          rw [← Finset.sum_mul, hsum1, one_mul]
      _ < ∑ R : {R : Finset ι // R.card = r},
            (p R).toReal • ‖((r : ℝ)⁻¹ • ∑ i ∈ R.1, v i) - ∑ i, w i • v i‖ ^ 2 := by
          simp_rw [smul_eq_mul]
          refine Finset.sum_lt_sum (fun R _ ↦ mul_le_mul_of_nonneg_left
            (le_of_lt (hall R.1 R.2)) ENNReal.toReal_nonneg) ⟨R₀, Finset.mem_univ R₀, ?_⟩
          exact mul_lt_mul_of_pos_left (hall R₀.1 R₀.2) hR₀_pos
  linarith

end InnerProductBarycenter

/-! ### Non-Vacuity, Strict-Improvement, and Sharpness Witnesses on `Fin 4` -/

section Witnesses

/-- On `Fin 4` with strictly fractional inclusion probabilities `π ≡ 1 / 2` (`r = 2`) and single
coordinate vector `a = Pi.single 0 1`, pivotal sampling achieves exact variance `1 / 4`, strictly
smaller than the Chauvet–Ruiz-Gazen / with-replacement categorical bound `3 / 8`. -/
theorem variance_pivotalSamplingMeasure_fin_four_single :
    let π : Fin 4 → ℝ := fun _ ↦ 1 / 2
    let hπ0 : ∀ i, 0 ≤ π i := fun _ ↦ by norm_num
    let hπ1 : ∀ i, π i ≤ 1 := fun _ ↦ by norm_num
    let hsum : ∑ i, π i = (2 : ℕ) := by norm_num [π]
    let a : Fin 4 → ℝ := Pi.single 0 1
    variance (fun R ↦ ∑ i ∈ R.1, a i) (pivotalSamplingMeasure 2 π hπ0 hπ1 hsum) = 1 / 4 ∧
      ∑ i, π i * a i ^ 2 - ((2 : ℕ) : ℝ)⁻¹ * (∑ i, π i * a i) ^ 2 = 3 / 8 ∧
      variance (fun R ↦ ∑ i ∈ R.1, a i) (pivotalSamplingMeasure 2 π hπ0 hπ1 hsum) <
        ∑ i, π i * a i ^ 2 - ((2 : ℕ) : ℝ)⁻¹ * (∑ i, π i * a i) ^ 2 := by
  intro π hπ0 hπ1 hsum a
  let μ := pivotalSamplingMeasure 2 π hπ0 hπ1 hsum
  have hX : ∀ R : {R : Finset (Fin 4) // R.card = 2},
      ∑ i ∈ R.1, a i = Set.indicator {R | (0 : Fin 4) ∈ R.1} (fun _ ↦ (1 : ℝ)) R := by
    intro R
    by_cases h0 : (0 : Fin 4) ∈ R.1
    · rw [← Finset.add_sum_erase R.1 a h0]
      have hrest : ∑ i ∈ R.1.erase 0, a i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ Pi.single_eq_of_ne (Finset.mem_erase.mp hi).1 1
      simp [a, h0, hrest]
    · have hrest : ∑ i ∈ R.1, a i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ Pi.single_eq_of_ne (fun h : i = 0 ↦ h0 (h ▸ hi)) 1
      simp [h0, hrest]
  have hsq : (fun R : {R : Finset (Fin 4) // R.card = 2} ↦ ∑ i ∈ R.1, a i) ^ 2 =
      fun R ↦ ∑ i ∈ R.1, a i := by
    ext R
    rw [Pi.pow_apply, hX R]
    by_cases h0 : (0 : Fin 4) ∈ R.1 <;> simp [h0]
  have hvar : variance (fun R ↦ ∑ i ∈ R.1, a i) μ = 1 / 4 := by
    rw [variance_eq_sub MemLp.of_discrete, hsq, integral_sum_pivotalSamplingMeasure_real]
    have hm : ∑ i : Fin 4, π i * a i = 1 / 2 := by
      rw [Fin.sum_univ_four]
      norm_num [π, a]
    rw [hm]
    norm_num
  have hrhs : ∑ i : Fin 4, π i * a i ^ 2 - ((2 : ℕ) : ℝ)⁻¹ * (∑ i : Fin 4, π i * a i) ^ 2 =
      3 / 8 := by
    simp only [Fin.sum_univ_four]
    norm_num [π, a]
  exact ⟨hvar, hrhs, by linarith⟩

/-- Sharpness of the `(r : ℝ)⁻¹` subtraction constant in `variance_sum_pivotalSamplingMeasure_le`
on the strictly fractional instance `(Fin 4, r = 2, π ≡ 1 / 2)`: at `a ≡ 1`, both the pivotal
variance and the Chauvet–Ruiz-Gazen upper bound vanish (`0 = 0`), and every larger constant
`c > (2 : ℝ)⁻¹` violates the upper bound. -/
theorem variance_pivotalSamplingMeasure_fin_four_const_sharp :
    let π : Fin 4 → ℝ := fun _ ↦ 1 / 2
    let hπ0 : ∀ i, 0 ≤ π i := fun _ ↦ by norm_num
    let hπ1 : ∀ i, π i ≤ 1 := fun _ ↦ by norm_num
    let hsum : ∑ i, π i = (2 : ℕ) := by norm_num [π]
    let a : Fin 4 → ℝ := fun _ ↦ 1
    variance (fun R ↦ ∑ i ∈ R.1, a i) (pivotalSamplingMeasure 2 π hπ0 hπ1 hsum) = 0 ∧
      ∑ i, π i * a i ^ 2 - ((2 : ℕ) : ℝ)⁻¹ * (∑ i, π i * a i) ^ 2 = 0 ∧
      ∀ c : ℝ, ((2 : ℕ) : ℝ)⁻¹ < c →
        ∑ i, π i * a i ^ 2 - c * (∑ i, π i * a i) ^ 2 <
          variance (fun R ↦ ∑ i ∈ R.1, a i) (pivotalSamplingMeasure 2 π hπ0 hπ1 hsum) := by
  intro π hπ0 hπ1 hsum a
  let μ := pivotalSamplingMeasure 2 π hπ0 hπ1 hsum
  have hconst : (fun R : {R : Finset (Fin 4) // R.card = 2} ↦ ∑ i ∈ R.1, a i) = fun _ ↦ 2 := by
    ext R
    simp [a, R.2]
  have hvar : variance (fun R ↦ ∑ i ∈ R.1, a i) μ = 0 := by
    rw [hconst, variance_eq_sub MemLp.of_discrete]
    simp
  have hsum_sq : ∑ i : Fin 4, π i * a i ^ 2 = 2 := by norm_num [π, a]
  have hsum_lin : ∑ i : Fin 4, π i * a i = 2 := by norm_num [π, a]
  refine ⟨hvar, ?_, fun c hc ↦ ?_⟩
  · rw [hsum_sq, hsum_lin]
    norm_num
  · rw [hvar, hsum_sq, hsum_lin]
    norm_num at hc ⊢
    linarith

end Witnesses

end ProbabilityTheory
