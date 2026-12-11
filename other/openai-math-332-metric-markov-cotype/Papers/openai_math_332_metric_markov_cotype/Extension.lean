module

public import Papers.openai_math_332_metric_markov_cotype.Defs
public import Mathlib.Analysis.InnerProductSpace.Defs

import Papers.openai_math_332_metric_markov_cotype.Main
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Hilbert-Space Lipschitz Extension into `ℓ₁`

Self-contained Lean 4 formalization (under standard Lean axioms) of Corollary 6.2
(`main.tex:614-643`) of OpenAI, *"Metric Markov Cotype Two of `ℓ₁`"* (October 5, 2026).

In the source manuscript, Corollary 6.2 is deduced by citing Ball (1992) (Hilbert spaces have
Markov type two with constant `1`) and Mendel–Naor (2013, Corollary 1.13) (Lipschitz extension
from a Markov type two source into a dual Banach target with metric Markov cotype two). Both
ingredients are proved directly below for target `ℓ₁`:

1. `innerProductSpace_hasMarkovTypeTwo_one`: every real inner product space has Markov type two
   with constant `1`, proved by restricting to the support of `π`, expanding in an orthonormal
   basis of the finite span of the points, and applying the spectral theorem to the symmetrized
   transition matrix `B_{ij} = √(π_i) A_{ij} / √(π_j)`.
2. `exists_lipschitzWith_extension_to_ellOneReal`: every `L`-Lipschitz map from a subset of a
   Markov type two space (constant `M`) into `ℓ₁` extends to the whole space with Lipschitz
   constant `2 * C * √(max 6 (3 * M²)) * L`, proved via weighted quadratic duality (splitting each
   free vertex over anchor weights and applying geometric Hahn–Banach separation) followed by
   Tychonoff compactness in the coordinatewise product topology on `ℕ → ℝ`.
3. `exists_lipschitzWith_extension_hilbert_to_ellOneReal` and
   `exists_lipschitz_extension_hilbert_to_ellOneReal`: Corollary 6.2 with explicit universal
   constant `K = 72 √14` (`K² = 24 · 3024 = 72576`).
-/

open scoped BigOperators ENNReal NNReal
open Finset Filter Topology

namespace Papers.openai_math_332_metric_markov_cotype

universe u

/-! ### Part 1: Markov type two of real inner product spaces (Ball 1992) -/

private lemma real_markovTypeTwo_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {π : ι → ℝ} {A : Matrix ι ι ℝ} (hπ_pos : ∀ i, 0 < π i) (hA : ∀ i j, 0 ≤ A i j)
    (hrow : ∀ i, ∑ j, A i j = 1) (hrev : ∀ i j, π i * A i j = π j * A j i)
    (t : ℕ) (u : ι → ℝ) :
    ∑ i, ∑ j, π i * (A ^ t) i j * (u i - u j) ^ 2 ≤
      (t : ℝ) * ∑ i, ∑ j, π i * A i j * (u i - u j) ^ 2 := by
  let B : Matrix ι ι ℝ := Matrix.of fun i j ↦ Real.sqrt (π i) * A i j / Real.sqrt (π j)
  have hB_herm : B.IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, B, Matrix.of_apply]
    have hi : 0 < Real.sqrt (π i) := Real.sqrt_pos.2 (hπ_pos i)
    have hj : 0 < Real.sqrt (π j) := Real.sqrt_pos.2 (hπ_pos j)
    field_simp [hi.ne', hj.ne']
    rw [Real.sq_sqrt (hπ_pos i).le, Real.sq_sqrt (hπ_pos j).le]
    exact (hrev i j).symm
  have hB_pow : ∀ k : ℕ, ∀ i j : ι,
      (B ^ k) i j = Real.sqrt (π i) * (A ^ k) i j / Real.sqrt (π j) := by
    intro k
    induction k with
    | zero =>
        intro i j
        have hi : Real.sqrt (π i) ≠ 0 := (Real.sqrt_pos.2 (hπ_pos i)).ne'
        by_cases hij : i = j
        · subst hij; simp [hi]
        · simp [Matrix.one_apply_ne hij]
    | succ k ih =>
        intro i j
        simp only [pow_succ, Matrix.mul_apply, ih, B, Matrix.of_apply]
        rw [Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hr : Real.sqrt (π r) ≠ 0 := (Real.sqrt_pos.2 (hπ_pos r)).ne'
        field_simp [hr]
  have hA_row_pow : ∀ k : ℕ, ∀ i : ι, ∑ j, (A ^ k) i j = 1 := by
    intro k
    induction k with
    | zero => intro i; simp [Matrix.one_apply]
    | succ k ih =>
        intro i
        simp only [pow_succ, Matrix.mul_apply]
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum, hrow, mul_one, ih]
  have hA_stat_pow : ∀ k : ℕ, ∀ j : ι, ∑ i, π i * (A ^ k) i j = π j := by
    intro k
    have hstat : ∀ j, ∑ i, π i * A i j = π j := fun j ↦ by
      calc ∑ i, π i * A i j = ∑ i, π j * A j i := Finset.sum_congr rfl fun i _ ↦ hrev i j
        _ = π j := by rw [← Finset.mul_sum, hrow j, mul_one]
    induction k with
    | zero => intro j; simp [Matrix.one_apply]
    | succ k ih =>
        intro j
        simp only [pow_succ, Matrix.mul_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        have : ∀ r, ∑ i, π i * ((A ^ k) i r * A r j) = π r * A r j := fun r ↦ by
          simp_rw [← mul_assoc, ← Finset.sum_mul, ih r]
        simp_rw [this, hstat]
  let w : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦ Real.sqrt (π i) * u i
  have hquad : ∀ k : ℕ, ∑ i, ∑ j, π i * (A ^ k) i j * (u i - u j) ^ 2 =
      2 * (∑ i, w.ofLp i ^ 2 - ∑ i, ∑ j, w.ofLp i * (B ^ k) i j * w.ofLp j) := by
    intro k
    have hs1 : ∑ i, ∑ j, π i * (A ^ k) i j * u i ^ 2 = ∑ i, w.ofLp i ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_mul, ← Finset.mul_sum, hA_row_pow k i, mul_one]
      simp [w, mul_pow, Real.sq_sqrt (hπ_pos i).le]
    have hs2 : ∑ i, ∑ j, π i * (A ^ k) i j * u j ^ 2 = ∑ j, w.ofLp j ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_mul, hA_stat_pow k j]
      simp [w, mul_pow, Real.sq_sqrt (hπ_pos j).le]
    have hs3 : ∑ i, ∑ j, π i * (A ^ k) i j * (u i * u j) =
        ∑ i, ∑ j, w.ofLp i * (B ^ k) i j * w.ofLp j := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hB_pow k i j]
      have hj : Real.sqrt (π j) ≠ 0 := (Real.sqrt_pos.2 (hπ_pos j)).ne'
      simp only [w]
      field_simp [hj]
      rw [Real.sq_sqrt (hπ_pos i).le]
      ring
    have hexp : ∀ i j, π i * (A ^ k) i j * (u i - u j) ^ 2 =
        π i * (A ^ k) i j * u i ^ 2 + π i * (A ^ k) i j * u j ^ 2 -
          2 * (π i * (A ^ k) i j * (u i * u j)) := fun _ _ ↦ by ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith
  let b := hB_herm.eigenvectorBasis
  let lam := hB_herm.eigenvalues
  have heig_bound : ∀ a : ι, |lam a| ≤ 1 := by
    intro a
    let v : ι → ℝ := (b a).ofLp
    have hv_ne : ∃ i, v i ≠ 0 := by
      by_contra hall
      push Not at hall
      have h0 : b a = 0 := by ext i; exact hall i
      have hn1 : ‖b a‖ = 1 := b.orthonormal.left a
      simp [h0] at hn1
    let g : ι → ℝ := fun i ↦ v i / Real.sqrt (π i)
    obtain ⟨i₁, hi₁⟩ := hv_ne
    have hne_univ : (Finset.univ : Finset ι).Nonempty := ⟨i₁, Finset.mem_univ i₁⟩
    obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ (fun i ↦ |g i|) hne_univ
    have hg_pos : 0 < |g i₀| := lt_of_lt_of_le
      (abs_pos.2 (div_ne_zero hi₁ (Real.sqrt_pos.2 (hπ_pos i₁)).ne'))
      (hi₀_max i₁ (Finset.mem_univ i₁))
    have hBv : B.mulVec v = lam a • v := hB_herm.mulVec_eigenvectorBasis a
    have hrow0 := congrFun hBv i₀
    simp only [Matrix.mulVec, dotProduct, B, Matrix.of_apply, Pi.smul_apply, smul_eq_mul] at hrow0
    have hAg : ∑ j, A i₀ j * g j = lam a * g i₀ := by
      have hi0 : Real.sqrt (π i₀) ≠ 0 := (Real.sqrt_pos.2 (hπ_pos i₀)).ne'
      dsimp only [g]
      have hl : ∑ j, A i₀ j * (v j / Real.sqrt (π j)) =
          (∑ j, Real.sqrt (π i₀) * A i₀ j / Real.sqrt (π j) * v j) / Real.sqrt (π i₀) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        field_simp [hi0]
      rw [hl, hrow0]
      ring
    have habs : |lam a| * |g i₀| ≤ |g i₀| := by
      calc |lam a| * |g i₀| = |lam a * g i₀| := (abs_mul _ _).symm
        _ = |∑ j, A i₀ j * g j| := by rw [hAg]
        _ ≤ ∑ j, |A i₀ j * g j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j, A i₀ j * |g i₀| := Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul, abs_of_nonneg (hA i₀ j)]
            exact mul_le_mul_of_nonneg_left (hi₀_max j (Finset.mem_univ j)) (hA i₀ j)
        _ = |g i₀| := by rw [← Finset.sum_mul, hrow i₀, one_mul]
    nlinarith
  have hB_pow_eig : ∀ (k : ℕ) (a : ι),
      (B ^ k).mulVec (b a).ofLp = (lam a ^ k) • (b a).ofLp := by
    intro k a
    induction k with
    | zero => simp [Matrix.one_mulVec]
    | succ k ih =>
        dsimp only [b, lam] at ih ⊢
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul,
          hB_herm.mulVec_eigenvectorBasis a, smul_smul, ← pow_succ]
  have hspec : ∀ k : ℕ, ∑ i, w.ofLp i ^ 2 - ∑ i, ∑ j, w.ofLp i * (B ^ k) i j * w.ofLp j =
      ∑ a : ι, (inner ℝ (b a) w) ^ 2 * (1 - lam a ^ k) := by
    intro k
    have hnorm : ∑ i, w.ofLp i ^ 2 = ∑ a : ι, (inner ℝ (b a) w) ^ 2 := by
      have h1 : ‖w‖ ^ 2 = ∑ a : ι, ‖inner ℝ (b a) w‖ ^ 2 := by
        simpa using (b.sum_sq_norm_inner_right w).symm
      simpa [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] using h1
    let c : ι → ℝ := fun a ↦ inner ℝ (b a) w
    have hw_exp : w = ∑ a : ι, c a • b a := (b.sum_repr' w).symm
    have hw_coord : ∀ i, w.ofLp i = ∑ a : ι, c a * (b a).ofLp i := fun i ↦ by
      have := congrArg (fun v : EuclideanSpace ℝ ι ↦ v.ofLp i) hw_exp
      simpa only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul] using this
    have hmul_w : (B ^ k).mulVec w.ofLp = ∑ a : ι, (c a * lam a ^ k) • (b a).ofLp := by
      have hw_vec : w.ofLp = ∑ a : ι, c a • (b a).ofLp := by
        funext i
        rw [hw_coord i, Finset.sum_apply]
        simp only [Pi.smul_apply, smul_eq_mul]
      rw [hw_vec, Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Matrix.mulVec_smul, hB_pow_eig k a, smul_smul]
    have hlin : ∑ i, ∑ j, w.ofLp i * (B ^ k) i j * w.ofLp j =
        ∑ a : ι, c a ^ 2 * lam a ^ k := by
      have h1 : ∑ i, ∑ j, w.ofLp i * (B ^ k) i j * w.ofLp j =
          ∑ i, w.ofLp i * (B ^ k).mulVec w.ofLp i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [h1, hmul_w]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have horth : ∑ i, w.ofLp i * (b a).ofLp i = c a := by
        dsimp only [c]
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp only [star_trivial, dotProduct]
      calc ∑ i, w.ofLp i * (c a * lam a ^ k * (b a).ofLp i)
          = (c a * lam a ^ k) * ∑ i, w.ofLp i * (b a).ofLp i := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
        _ = c a ^ 2 * lam a ^ k := by rw [horth]; ring
    rw [hnorm, hlin, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  have hq1 : ∑ i, ∑ j, π i * A i j * (u i - u j) ^ 2 =
      2 * (∑ i, w.ofLp i ^ 2 - ∑ i, ∑ j, w.ofLp i * (B ^ 1) i j * w.ofLp j) := by
    simpa [pow_one] using hquad 1
  rw [hquad t, hq1, hspec t, hspec 1]
  simp only [pow_one]
  rw [← mul_assoc, mul_comm (t : ℝ) 2, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  have h1m : 0 ≤ 1 - lam a := by linarith [(abs_le.1 (heig_bound a)).right]
  have hgeom : 1 - lam a ^ t = (1 - lam a) * ∑ k ∈ Finset.range t, lam a ^ k := by
    have h := geom_sum_mul (lam a) t
    linarith
  have hsum_le : ∑ k ∈ Finset.range t, lam a ^ k ≤ (t : ℝ) := by
    calc ∑ k ∈ Finset.range t, lam a ^ k
        ≤ ∑ _k ∈ Finset.range t, (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ by
          have := pow_le_one₀ (abs_nonneg (lam a)) (heig_bound a) (n := k)
          rw [← abs_pow] at this
          exact le_of_abs_le this
      _ = (t : ℝ) := by simp
  have hineq : 1 - lam a ^ t ≤ (t : ℝ) * (1 - lam a) := by
    rw [hgeom]
    nlinarith
  nlinarith [sq_nonneg (inner ℝ (b a) w)]

private lemma real_markovTypeTwo {n : ℕ} {π : Fin n → ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hπ : IsProbVec π) (hA : IsStochasticMatrix A) (hrev : IsReversible π A)
    (t : ℕ) (u : Fin n → ℝ) :
    ∑ i, ∑ j, π i * (A ^ t) i j * (u i - u j) ^ 2 ≤
      (t : ℝ) * ∑ i, ∑ j, π i * A i j * (u i - u j) ^ 2 := by
  classical
  let supp : Finset (Fin n) := Finset.univ.filter fun i ↦ 0 < π i
  have hπ_zero : ∀ i, i ∉ supp → π i = 0 := fun i hi ↦ by
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
    exact le_antisymm hi (hπ.nonneg i)
  have hA_zero : ∀ i ∈ supp, ∀ j, j ∉ supp → A i j = 0 := by
    intro i hi j hj
    have hpi : 0 < π i := (Finset.mem_filter.1 hi).right
    have hpj : π j = 0 := hπ_zero j hj
    have h := hrev i j
    rw [hpj, zero_mul] at h
    exact (mul_eq_zero.1 h).resolve_left hpi.ne'
  let πs : supp → ℝ := fun i ↦ π i.val
  let As : Matrix supp supp ℝ := Matrix.of fun i j ↦ A i.val j.val
  have hAs_pow : ∀ k : ℕ, ∀ i j : supp, (As ^ k) i j = (A ^ k) i.val j.val := by
    intro k
    induction k with
    | zero =>
        intro i j
        by_cases h : i = j
        · subst h; simp
        · simp [Matrix.one_apply_ne h, Matrix.one_apply_ne (mt Subtype.ext h)]
    | succ k ih =>
        intro i j
        simp only [pow_succ, Matrix.mul_apply, ih, As, Matrix.of_apply]
        rw [Finset.sum_coe_sort supp fun r ↦ (A ^ k) i.val r * A r j.val]
        refine Finset.sum_subset (Finset.subset_univ supp) fun r _ hr ↦ ?_
        have hrev_k : π i.val * (A ^ k) i.val r = 0 := by
          rw [hrev.pow k i.val r, hπ_zero r hr, zero_mul]
        have hpi : 0 < π i.val := (Finset.mem_filter.1 i.property).right
        rw [(mul_eq_zero.1 hrev_k).resolve_left hpi.ne', zero_mul]
  have hsum_restrict : ∀ k : ℕ, ∑ i, ∑ j, π i * (A ^ k) i j * (u i - u j) ^ 2 =
      ∑ i : supp, ∑ j : supp, πs i * (As ^ k) i j * (u i.val - u j.val) ^ 2 := by
    intro k
    rw [← Finset.sum_subset (Finset.subset_univ supp)]
    · rw [← Finset.sum_coe_sort supp]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_subset (Finset.subset_univ supp)]
      · rw [← Finset.sum_coe_sort supp]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [hAs_pow k i j]
      · intro j _ hj
        have h := hrev.pow k i.val j
        rw [hπ_zero j hj, zero_mul] at h
        rw [h, zero_mul]
    · intro i _ hi
      exact Finset.sum_eq_zero fun j _ ↦ by rw [hπ_zero i hi, zero_mul, zero_mul]
  have hr1 : ∑ i, ∑ j, π i * A i j * (u i - u j) ^ 2 =
      ∑ i : supp, ∑ j : supp, πs i * As i j * (u i.val - u j.val) ^ 2 := by
    simpa [pow_one] using hsum_restrict 1
  rw [hsum_restrict t, hr1]
  refine real_markovTypeTwo_pos (π := πs) (A := As)
    (fun i ↦ (Finset.mem_filter.1 i.property).right)
    (fun i j ↦ hA.nonneg i.val j.val) (fun i ↦ ?_) (fun i j ↦ hrev i.val j.val) t
    (fun i ↦ u i.val)
  simp only [As, Matrix.of_apply, Finset.sum_coe_sort supp fun j ↦ A i.val j]
  rw [← hA.row_sum i.val]
  exact Finset.sum_subset (Finset.subset_univ supp) fun j _ hj ↦ hA_zero i.val i.property j hj

/-- Every real inner product space (in particular every real Hilbert space) has Markov type two
with constant `1` (Ball 1992; cited at `main.tex:622-624`). -/
public theorem innerProductSpace_hasMarkovTypeTwo_one (H : Type u) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] : HasMarkovTypeTwo H 1 := by
  classical
  refine ⟨zero_lt_one, fun n t _ _ π A hπ hA hrev u ↦ ?_⟩
  let S : Submodule ℝ H := Submodule.span ℝ (Set.range u)
  have hfin : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (Set.finite_range u)
  let b := stdOrthonormalBasis ℝ S
  have hdist : ∀ i j : Fin n, dist (u i) (u j) ^ 2 =
      ∑ r, (inner ℝ (b r : H) (u i) - inner ℝ (b r : H) (u j)) ^ 2 := by
    intro i j
    let ui : S := ⟨u i, Submodule.subset_span (Set.mem_range_self i)⟩
    let uj : S := ⟨u j, Submodule.subset_span (Set.mem_range_self j)⟩
    have h1 : ‖ui - uj‖ ^ 2 = ∑ r, ‖inner ℝ (b r) (ui - uj)‖ ^ 2 :=
      (b.sum_sq_norm_inner_right (ui - uj)).symm
    change ‖ui - uj‖ ^ 2 = _ at *
    rw [dist_eq_norm]
    have hnorm : ‖u i - u j‖ = ‖ui - uj‖ := rfl
    rw [hnorm, h1]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, inner_sub_right]
    rfl
  simp_rw [hdist, one_pow, one_mul, Finset.mul_sum]
  have hlhs_swap : ∑ i, ∑ j, ∑ r,
      π i * (A ^ t) i j * (inner ℝ (b r : H) (u i) - inner ℝ (b r : H) (u j)) ^ 2 =
      ∑ r, ∑ i, ∑ j,
        π i * (A ^ t) i j * (inner ℝ (b r : H) (u i) - inner ℝ (b r : H) (u j)) ^ 2 := by
    calc _ = ∑ i, ∑ r, ∑ j, _ := Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = ∑ r, ∑ i, ∑ j, _ := Finset.sum_comm
  have hrhs_swap : ∑ i, ∑ j, ∑ r,
      (t : ℝ) * (π i * A i j * (inner ℝ (b r : H) (u i) - inner ℝ (b r : H) (u j)) ^ 2) =
      ∑ r, ∑ i, ∑ j,
        (t : ℝ) * (π i * A i j * (inner ℝ (b r : H) (u i) - inner ℝ (b r : H) (u j)) ^ 2) := by
    calc _ = ∑ i, ∑ r, ∑ j, _ := Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = ∑ r, ∑ i, ∑ j, _ := Finset.sum_comm
  rw [hlhs_swap, hrhs_swap]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  have hinner : ∑ i, ∑ j, (t : ℝ) * (π i * A i j *
      (inner ℝ (b r : H) (u i) - inner ℝ (b r : H) (u j)) ^ 2) =
      (t : ℝ) * ∑ i, ∑ j, π i * A i j *
        (inner ℝ (b r : H) (u i) - inner ℝ (b r : H) (u j)) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hinner]
  exact real_markovTypeTwo hπ hA hrev t fun i ↦ inner ℝ (b r : H) (u i)

/-! ### Part 2: Weighted quadratic duality and Hahn–Banach separation -/

private lemma avg_norm_sq_le {ι E : Type*} [Fintype ι] [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) (x : ι → E) :
    ‖∑ i, p i • x i‖ ^ 2 ≤ ∑ i, p i * ‖x i‖ ^ 2 := by
  have h1 : ‖∑ i, p i • x i‖ ≤ ∑ i, p i * ‖x i‖ :=
    (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hp i)])
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
    (fun i ↦ Real.sqrt (p i)) (fun i ↦ Real.sqrt (p i) * ‖x i‖)
  have hl : ∑ i, Real.sqrt (p i) * (Real.sqrt (p i) * ‖x i‖) = ∑ i, p i * ‖x i‖ :=
    Finset.sum_congr rfl fun i _ ↦ by rw [← mul_assoc, Real.mul_self_sqrt (hp i)]
  have hr1 : ∑ i, Real.sqrt (p i) ^ 2 = 1 := by
    rw [← hsum]
    exact Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (hp i)
  have hr2 : ∑ i, (Real.sqrt (p i) * ‖x i‖) ^ 2 = ∑ i, p i * ‖x i‖ ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow, Real.sq_sqrt (hp i)]
  rw [hl, hr1, one_mul, hr2] at hcs
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans hcs

private lemma weighted_quadratic_bound_pos {Z : Type u} [PseudoMetricSpace Z]
    {M C L : ℝ} (hZ : HasMarkovTypeTwo Z M) (hY : HasMetricMarkovCotypeTwo ellOneReal C)
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (u : Fin n → Z) (v : Fin m → Z) (f : Fin n → ellOneReal)
    (hf : ∀ i j, dist (f i) (f j) ≤ L * dist (u i) (u j))
    (c : Fin m → Fin n → ℝ) (hc : ∀ r i, 0 < c r i)
    (d : Fin m → Fin m → ℝ) (hd : ∀ r s, 0 ≤ d r s) (hdsym : ∀ r s, d r s = d s r)
    (hddiag : ∀ r, d r r = 0) :
    ∃ y : Fin m → ellOneReal,
      ∑ r, ∑ i, c r i * dist (y r) (f i) ^ 2 + ∑ r, ∑ s, d r s * dist (y r) (y s) ^ 2 ≤
        4 * C ^ 2 * max 6 (3 * M ^ 2) * L ^ 2 *
          (∑ r, ∑ i, c r i * dist (v r) (u i) ^ 2 + ∑ r, ∑ s, d r s * dist (v r) (v s) ^ 2) := by
  let cSum : Fin m → ℝ := fun r ↦ ∑ i, c r i
  let dSum : Fin m → ℝ := fun r ↦ ∑ s, d r s
  have hcSum_pos : ∀ r, 0 < cSum r := fun r ↦
    Finset.sum_pos (fun i _ ↦ hc r i) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hdSum_nn : ∀ r, 0 ≤ dSum r := fun r ↦ Finset.sum_nonneg fun s _ ↦ hd r s
  let Ztot : ℝ := ∑ r, cSum r
  have hZtot_pos : 0 < Ztot :=
    Finset.sum_pos (fun r _ ↦ hcSum_pos r) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hratio_bd : ∃ t : ℕ, 1 ≤ t ∧ ∀ r : Fin m, 2 * dSum r ≤ (t : ℝ) * cSum r := by
    let R : ℝ := ∑ r, 2 * dSum r / cSum r
    obtain ⟨t, ht⟩ := exists_nat_gt (max 1 R)
    refine ⟨t, by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) ht).le, fun r ↦ ?_⟩
    have hle : 2 * dSum r / cSum r ≤ (t : ℝ) := by
      have h1 : 2 * dSum r / cSum r ≤ R :=
        Finset.single_le_sum (f := fun s ↦ 2 * dSum s / cSum s)
          (fun s _ ↦ div_nonneg (by linarith [hdSum_nn s]) (hcSum_pos s).le)
          (Finset.mem_univ r)
      linarith [le_max_right (1 : ℝ) R]
    exact (div_le_iff₀ (hcSum_pos r)).1 hle
  obtain ⟨t, ht1, htratio⟩ := hratio_bd
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht1
  let piBar : Fin m → ℝ := fun r ↦ cSum r / Ztot
  let aBar : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun r s ↦
    if r = s then 1 - dSum r / ((t : ℝ) * cSum r) else d r s / ((t : ℝ) * cSum r)
  have hpiBar : IsProbVec piBar :=
    ⟨fun r ↦ div_nonneg (hcSum_pos r).le hZtot_pos.le, by
      dsimp only [piBar]; rw [← Finset.sum_div, div_self hZtot_pos.ne']⟩
  have haBar_diag : ∀ r, (1 : ℝ) / 2 ≤ aBar r r := fun r ↦ by
    simp only [aBar, Matrix.of_apply, ↓reduceIte]
    have hden : 0 < (t : ℝ) * cSum r := mul_pos ht_pos (hcSum_pos r)
    have hle : dSum r / ((t : ℝ) * cSum r) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hden zero_lt_two]
      linarith [htratio r]
    linarith
  have haBar : IsStochasticMatrix aBar := by
    refine ⟨fun r s ↦ ?_, fun r ↦ ?_⟩
    · by_cases hrs : r = s
      · subst hrs; linarith [haBar_diag r]
      · simp only [aBar, Matrix.of_apply, hrs, ↓reduceIte]
        exact div_nonneg (hd r s) (mul_pos ht_pos (hcSum_pos r)).le
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
      simp only [aBar, Matrix.of_apply, ↓reduceIte]
      have hrest : ∑ s ∈ Finset.univ.erase r,
          (if r = s then 1 - dSum r / ((t : ℝ) * cSum r) else d r s / ((t : ℝ) * cSum r)) =
          dSum r / ((t : ℝ) * cSum r) := by
        have h1 : ∀ s ∈ Finset.univ.erase r,
            (if r = s then 1 - dSum r / ((t : ℝ) * cSum r) else d r s / ((t : ℝ) * cSum r)) =
              d r s / ((t : ℝ) * cSum r) := fun s hs ↦ by
                simp only [(Finset.ne_of_mem_erase hs).symm, ↓reduceIte]
        rw [Finset.sum_congr rfl h1, ← Finset.sum_div]
        congr 1
        dsimp only [dSum]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r), hddiag r, zero_add]
      linarith
  have haBar_rev : IsReversible piBar aBar := by
    intro r s
    by_cases hrs : r = s
    · subst hrs; rfl
    · simp only [piBar, aBar, Matrix.of_apply, hrs, Ne.symm hrs, ↓reduceIte]
      have hr : cSum r ≠ 0 := (hcSum_pos r).ne'
      have hs : cSum s ≠ 0 := (hcSum_pos s).ne'
      field_simp [hr, hs, hZtot_pos.ne', ht_pos.ne']
      exact hdsym r s
  let e : Fin (m * n) ≃ Fin m × Fin n := finProdFinEquiv.symm
  let π : Fin (m * n) → ℝ := fun a ↦ c (e a).fst (e a).snd / Ztot
  let A : Matrix (Fin (m * n)) (Fin (m * n)) ℝ := Matrix.of fun a b ↦
    aBar (e a).fst (e b).fst * (c (e b).fst (e b).snd / cSum (e b).fst)
  have hpi : IsProbVec π := by
    refine ⟨fun a ↦ div_nonneg (hc _ _).le hZtot_pos.le, ?_⟩
    rw [e.sum_comp fun p ↦ c p.fst p.snd / Ztot, Fintype.sum_prod_type]
    simp_rw [← Finset.sum_div]
    exact div_self hZtot_pos.ne'
  have hA : IsStochasticMatrix A := by
    refine ⟨fun a b ↦ mul_nonneg (haBar.nonneg _ _) (div_nonneg (hc _ _).le (hcSum_pos _).le),
      fun a ↦ ?_⟩
    simp only [A, Matrix.of_apply]
    rw [e.sum_comp fun p ↦ aBar (e a).fst p.fst * (c p.fst p.snd / cSum p.fst),
      Fintype.sum_prod_type]
    have hrow : ∀ s, ∑ j, aBar (e a).fst s * (c s j / cSum s) = aBar (e a).fst s := fun s ↦ by
      rw [← Finset.mul_sum, ← Finset.sum_div, div_self (hcSum_pos s).ne', mul_one]
    simp_rw [hrow, haBar.row_sum]
  have hrev : IsReversible π A := by
    intro a b
    simp only [π, A, Matrix.of_apply]
    have hr := haBar_rev (e a).fst (e b).fst
    simp only [piBar] at hr
    have hcr : cSum (e a).fst ≠ 0 := (hcSum_pos _).ne'
    have hcs : cSum (e b).fst ≠ 0 := (hcSum_pos _).ne'
    field_simp [hcr, hcs, hZtot_pos.ne'] at hr ⊢
    rw [hr]
  have hApow : ∀ k : ℕ, 1 ≤ k → ∀ a b : Fin (m * n),
      (A ^ k) a b = (aBar ^ k) (e a).fst (e b).fst * (c (e b).fst (e b).snd / cSum (e b).fst) := by
    intro k hk
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
    induction k' with
    | zero => intro a b; simp [A]
    | succ k' ih =>
        intro a b
        have heq : k' + 1 + 1 = (k' + 1) + 1 := rfl
        rw [pow_succ, Matrix.mul_apply]
        simp_rw [ih (Nat.succ_pos k')]
        simp only [A, Matrix.of_apply]
        rw [e.sum_comp fun p ↦ (aBar ^ (k' + 1)) (e a).fst p.fst * (c p.fst p.snd / cSum p.fst) *
          (aBar p.fst (e b).fst * (c (e b).fst (e b).snd / cSum (e b).fst)), Fintype.sum_prod_type]
        have hmid : ∀ w, ∑ l, (aBar ^ (k' + 1)) (e a).fst w * (c w l / cSum w) *
            (aBar w (e b).fst * (c (e b).fst (e b).snd / cSum (e b).fst)) =
            (aBar ^ (k' + 1)) (e a).fst w * aBar w (e b).fst *
              (c (e b).fst (e b).snd / cSum (e b).fst) := fun w ↦ by
          have : ∑ l, (aBar ^ (k' + 1)) (e a).fst w * (c w l / cSum w) *
              (aBar w (e b).fst * (c (e b).fst (e b).snd / cSum (e b).fst)) =
              (aBar ^ (k' + 1)) (e a).fst w * aBar w (e b).fst *
                (c (e b).fst (e b).snd / cSum (e b).fst) * (∑ l, c w l / cSum w) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun l _ ↦ by ring
          rw [this, ← Finset.sum_div, div_self (hcSum_pos w).ne', mul_one]
        simp_rw [hmid, ← Finset.sum_mul, pow_succ, Matrix.mul_apply]
  obtain ⟨yRaw, hyRaw⟩ := hY.right (m * n) t (Nat.mul_pos hm hn) ht1 π A hpi hA hrev
    (fun a ↦ f (e a).snd)
  let yr : Fin m → Fin n → ellOneReal := fun r i ↦ yRaw (e.symm (r, i))
  let yBar : Fin m → ellOneReal := fun r ↦ ∑ i, (c r i / cSum r) • yr r i
  have hwt_nn : ∀ r i, 0 ≤ c r i / cSum r := fun r i ↦ div_nonneg (hc r i).le (hcSum_pos r).le
  have hwt_sum : ∀ r, ∑ i, c r i / cSum r = 1 := fun r ↦ by
    rw [← Finset.sum_div, div_self (hcSum_pos r).ne']
  have hlhs_rew : ∑ a, π a * dist (f (e a).snd) (yRaw a) ^ 2 =
      (1 / Ztot) * ∑ r, ∑ i, c r i * dist (yr r i) (f i) ^ 2 := by
    rw [← e.symm.sum_comp, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [π, Equiv.apply_symm_apply, yr]
    rw [dist_comm]
    ring
  have hstep_rew : ∑ a, ∑ b, π a * A a b * dist (yRaw a) (yRaw b) ^ 2 =
      ∑ r, ∑ s, ∑ i, ∑ j, (c r i / Ztot) * aBar r s * (c s j / cSum s) *
        dist (yr r i) (yr s j) ^ 2 := by
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hinner : ∀ i : Fin n, ∑ b, π (e.symm (r, i)) * A (e.symm (r, i)) b *
        dist (yRaw (e.symm (r, i))) (yRaw b) ^ 2 =
        ∑ s, ∑ j, (c r i / Ztot) * aBar r s * (c s j / cSum s) *
          dist (yr r i) (yr s j) ^ 2 := fun i ↦ by
      rw [← e.symm.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [π, A, Matrix.of_apply, Equiv.apply_symm_apply, yr]
      ring
    simp_rw [hinner]
    rw [Finset.sum_comm]
  have hdiag_est : (1 / Ztot) * ∑ r, ∑ i, c r i * dist (yBar r) (yr r i) ^ 2 ≤
      2 * (t : ℝ) * ∑ r, ∑ i, ∑ j, (c r i / Ztot) * aBar r r * (c r j / cSum r) *
        dist (yr r i) (yr r j) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hdiff : yBar r - yr r i = ∑ j, (c r j / cSum r) • (yr r j - yr r i) := by
      simp only [yBar, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hwt_sum r, one_smul]
    have hjensen : dist (yBar r) (yr r i) ^ 2 ≤
        ∑ j, (c r j / cSum r) * dist (yr r i) (yr r j) ^ 2 := by
      rw [dist_eq_norm, hdiff]
      refine (avg_norm_sq_le (hwt_nn r) (hwt_sum r) _).trans_eq ?_
      exact Finset.sum_congr rfl fun j _ ↦ by rw [← dist_eq_norm, dist_comm]
    have hcoeff : 1 / Ztot * c r i ≤ 2 * (t : ℝ) * ((c r i / Ztot) * aBar r r) := by
      have ha := haBar_diag r
      have h1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
      have hpos : 0 ≤ c r i / Ztot := div_nonneg (hc r i).le hZtot_pos.le
      have hm1 : 1 ≤ 2 * (t : ℝ) * aBar r r := by nlinarith
      calc 1 / Ztot * c r i = (c r i / Ztot) * 1 := by ring
        _ ≤ (c r i / Ztot) * (2 * (t : ℝ) * aBar r r) := mul_le_mul_of_nonneg_left hm1 hpos
        _ = 2 * (t : ℝ) * ((c r i / Ztot) * aBar r r) := by ring
    calc 1 / Ztot * (c r i * dist (yBar r) (yr r i) ^ 2)
        = (1 / Ztot * c r i) * dist (yBar r) (yr r i) ^ 2 := by ring
      _ ≤ (1 / Ztot * c r i) * ∑ j, (c r j / cSum r) * dist (yr r i) (yr r j) ^ 2 :=
          mul_le_mul_of_nonneg_left hjensen (mul_nonneg (div_nonneg zero_le_one hZtot_pos.le)
            (hc r i).le)
      _ ≤ (2 * (t : ℝ) * ((c r i / Ztot) * aBar r r)) *
            ∑ j, (c r j / cSum r) * dist (yr r i) (yr r j) ^ 2 :=
          mul_le_mul_of_nonneg_right hcoeff
            (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hwt_nn r j) (sq_nonneg _))
      _ = 2 * (t : ℝ) * ∑ j, (c r i / Ztot) * aBar r r * (c r j / cSum r) *
            dist (yr r i) (yr r j) ^ 2 := by
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hoff_est : (1 / Ztot) * ∑ r, ∑ s, d r s * dist (yBar r) (yBar s) ^ 2 ≤
      (t : ℝ) * ∑ r, ∑ s ∈ Finset.univ.erase r, ∑ i, ∑ j,
        (c r i / Ztot) * aBar r s * (c s j / cSum s) * dist (yr r i) (yr s j) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r), hddiag r, zero_mul, zero_add,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun s hs ↦ ?_
    have hrs : r ≠ s := (Finset.ne_of_mem_erase hs).symm
    have hdiff : yBar r - yBar s =
        ∑ p : Fin n × Fin n, ((c r p.fst / cSum r) * (c s p.snd / cSum s)) •
          (yr r p.fst - yr s p.snd) := by
      simp only [Fintype.sum_prod_type, smul_sub, Finset.sum_sub_distrib, yBar]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_smul, ← Finset.mul_sum, hwt_sum s, mul_one]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.sum_smul, ← Finset.sum_mul, hwt_sum r, one_mul]
    have hjensen : dist (yBar r) (yBar s) ^ 2 ≤
        ∑ i, ∑ j, (c r i / cSum r) * (c s j / cSum s) * dist (yr r i) (yr s j) ^ 2 := by
      rw [dist_eq_norm, hdiff]
      have hp_nn : ∀ p : Fin n × Fin n, 0 ≤ (c r p.fst / cSum r) * (c s p.snd / cSum s) :=
        fun p ↦ mul_nonneg (hwt_nn r p.fst) (hwt_nn s p.snd)
      have hp_sum : ∑ p : Fin n × Fin n, (c r p.fst / cSum r) * (c s p.snd / cSum s) = 1 := by
        rw [Fintype.sum_prod_type]
        simp_rw [← Finset.mul_sum, hwt_sum s, mul_one]
        exact hwt_sum r
      have havg := avg_norm_sq_le hp_nn hp_sum (fun p : Fin n × Fin n ↦ yr r p.fst - yr s p.snd)
      refine havg.trans_eq ?_
      simp_rw [← dist_eq_norm]
      exact Fintype.sum_prod_type _
    have ha_eq : aBar r s = d r s / ((t : ℝ) * cSum r) := by
      simp only [aBar, Matrix.of_apply, hrs, ↓reduceIte]
    have hrhs_eq : (t : ℝ) * ∑ i, ∑ j, (c r i / Ztot) * aBar r s * (c s j / cSum s) *
        dist (yr r i) (yr s j) ^ 2 =
        (1 / Ztot * d r s) *
          ∑ i, ∑ j, (c r i / cSum r) * (c s j / cSum s) * dist (yr r i) (yr s j) ^ 2 := by
      rw [ha_eq]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hcr : cSum r ≠ 0 := (hcSum_pos r).ne'
      field_simp [hcr, hZtot_pos.ne', ht_pos.ne']
    rw [hrhs_eq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hjensen
      (mul_nonneg (div_nonneg zero_le_one hZtot_pos.le) (hd r s))
  have hsplit_step : ∑ r, ∑ s, ∑ i, ∑ j, (c r i / Ztot) * aBar r s * (c s j / cSum s) *
      dist (yr r i) (yr s j) ^ 2 =
      (∑ r, ∑ i, ∑ j, (c r i / Ztot) * aBar r r * (c r j / cSum r) *
        dist (yr r i) (yr r j) ^ 2) +
      ∑ r, ∑ s ∈ Finset.univ.erase r, ∑ i, ∑ j,
        (c r i / Ztot) * aBar r s * (c s j / cSum s) * dist (yr r i) (yr s j) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ (Finset.add_sum_erase _ _ (Finset.mem_univ r)).symm
  have htri_y : ∑ r, ∑ i, c r i * dist (yBar r) (f i) ^ 2 ≤
      2 * ∑ r, ∑ i, c r i * dist (yBar r) (yr r i) ^ 2 +
        2 * ∑ r, ∑ i, c r i * dist (yr r i) (f i) ^ 2 := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
    have h1 := pow_le_pow_left₀ dist_nonneg (dist_triangle (yBar r) (yr r i) (f i)) 2
    nlinarith [hc r i, sq_nonneg (dist (yBar r) (yr r i) - dist (yr r i) (f i))]
  have hoff_nn : 0 ≤ ∑ r, ∑ s ∈ Finset.univ.erase r, ∑ i, ∑ j,
      (c r i / Ztot) * aBar r s * (c s j / cSum s) * dist (yr r i) (yr s j) ^ 2 :=
    Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (mul_nonneg (mul_nonneg
        (div_nonneg (hc r i).le hZtot_pos.le) (haBar.nonneg r s)) (hwt_nn s j)) (sq_nonneg _)
  have happrox_nn : 0 ≤ ∑ r, ∑ i, c r i * dist (yr r i) (f i) ^ 2 :=
    Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc r i).le (sq_nonneg _)
  have hLHS_le : (1 / Ztot) * (∑ r, ∑ i, c r i * dist (yBar r) (f i) ^ 2 +
      ∑ r, ∑ s, d r s * dist (yBar r) (yBar s) ^ 2) ≤
      4 * (∑ a, π a * dist (f (e a).snd) (yRaw a) ^ 2 +
        (t : ℝ) * ∑ a, ∑ b, π a * A a b * dist (yRaw a) (yRaw b) ^ 2) := by
    rw [hlhs_rew, hstep_rew, hsplit_step]
    have h1 : (1 / Ztot) * ∑ r, ∑ i, c r i * dist (yBar r) (f i) ^ 2 ≤
        2 * ((1 / Ztot) * ∑ r, ∑ i, c r i * dist (yBar r) (yr r i) ^ 2) +
          2 * ((1 / Ztot) * ∑ r, ∑ i, c r i * dist (yr r i) (f i) ^ 2) := by
      have := mul_le_mul_of_nonneg_left htri_y (by positivity : 0 ≤ 1 / Ztot)
      linarith
    have h2 : 0 ≤ (1 / Ztot) * ∑ r, ∑ i, c r i * dist (yr r i) (f i) ^ 2 :=
      mul_nonneg (by positivity) happrox_nn
    nlinarith
  have hk_step : ∀ k ∈ Finset.Icc 1 t,
      ∑ a, ∑ b, π a * (A ^ k) a b * dist (f (e a).snd) (f (e b).snd) ^ 2 ≤
        L ^ 2 * ((6 / Ztot) * ∑ r, ∑ i, c r i * dist (v r) (u i) ^ 2 +
          (3 * M ^ 2 / Ztot) * ∑ r, ∑ s, d r s * dist (v r) (v s) ^ 2) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.1 hk).left
    have hkt : k ≤ t := (Finset.mem_Icc.1 hk).right
    have haBar_k := haBar.pow k
    have hstat_k := (haBar_rev.isStationary haBar).pow k
    have hlip : ∑ a, ∑ b, π a * (A ^ k) a b * dist (f (e a).snd) (f (e b).snd) ^ 2 ≤
        L ^ 2 * ∑ a, ∑ b, π a * (A ^ k) a b * dist (u (e a).snd) (u (e b).snd) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun b _ ↦ ?_
      have hw : 0 ≤ π a * (A ^ k) a b := mul_nonneg (hpi.nonneg a) ((hA.pow k).nonneg a b)
      have hf2 := pow_le_pow_left₀ dist_nonneg (hf (e a).snd (e b).snd) 2
      rw [mul_pow] at hf2
      nlinarith
    refine hlip.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg L))
    have hrew_k : ∑ a, ∑ b, π a * (A ^ k) a b * dist (u (e a).snd) (u (e b).snd) ^ 2 =
        ∑ r, ∑ i, ∑ s, ∑ j, (c r i / Ztot) * (aBar ^ k) r s * (c s j / cSum s) *
          dist (u i) (u j) ^ 2 := by
      rw [← e.symm.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← e.symm.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hApow k hk1]
      simp only [π, Equiv.apply_symm_apply, mul_assoc]
    rw [hrew_k]
    have htri3 : ∀ r i s j, dist (u i) (u j) ^ 2 ≤
        3 * dist (v r) (u i) ^ 2 + 3 * dist (v r) (v s) ^ 2 + 3 * dist (v s) (u j) ^ 2 := by
      intro r i s j
      have h1 : dist (u i) (u j) ≤ dist (v r) (u i) + dist (v r) (v s) + dist (v s) (u j) := by
        calc dist (u i) (u j) ≤ dist (u i) (v s) + dist (v s) (u j) := dist_triangle _ _ _
          _ ≤ dist (u i) (v r) + dist (v r) (v s) + dist (v s) (u j) := by
              linarith [dist_triangle (u i) (v r) (v s)]
          _ = dist (v r) (u i) + dist (v r) (v s) + dist (v s) (u j) := by rw [dist_comm (u i)]
      have h2 := pow_le_pow_left₀ dist_nonneg h1 2
      set x1 := dist (v r) (u i)
      set x2 := dist (v r) (v s)
      set x3 := dist (v s) (u j)
      nlinarith [sq_nonneg (x1 - x2), sq_nonneg (x2 - x3), sq_nonneg (x3 - x1)]
    have hbound := Finset.sum_le_sum (s := Finset.univ) fun r _ ↦
      Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
      Finset.sum_le_sum (s := Finset.univ) fun s _ ↦
      Finset.sum_le_sum (s := Finset.univ) fun j _ ↦
        mul_le_mul_of_nonneg_left (htri3 r i s j)
          (mul_nonneg (mul_nonneg (div_nonneg (hc r i).le hZtot_pos.le) (haBar_k.nonneg r s))
            (hwt_nn s j))
    simp only [mul_add, Finset.sum_add_distrib] at hbound
    have ht1_eq : ∑ r, ∑ i, ∑ s, ∑ j, (c r i / Ztot) * (aBar ^ k) r s * (c s j / cSum s) *
        (3 * dist (v r) (u i) ^ 2) =
        (3 / Ztot) * ∑ r, ∑ i, c r i * dist (v r) (u i) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have : ∀ s, ∑ j, (c r i / Ztot) * (aBar ^ k) r s * (c s j / cSum s) *
          (3 * dist (v r) (u i) ^ 2) =
          (c r i / Ztot) * (3 * dist (v r) (u i) ^ 2) * (aBar ^ k) r s := fun s ↦ by
        rw [← Finset.sum_mul, ← Finset.mul_sum, hwt_sum s, mul_one]; ring
      simp_rw [this, ← Finset.mul_sum, haBar_k.row_sum r, mul_one]
      ring
    have ht3_eq : ∑ r, ∑ i, ∑ s, ∑ j, (c r i / Ztot) * (aBar ^ k) r s * (c s j / cSum s) *
        (3 * dist (v s) (u j) ^ 2) =
        (3 / Ztot) * ∑ s, ∑ j, c s j * dist (v s) (u j) ^ 2 := by
      have hi_sum : ∀ r, ∑ i, ∑ s, ∑ j, (c r i / Ztot) * (aBar ^ k) r s * (c s j / cSum s) *
          (3 * dist (v s) (u j) ^ 2) =
          ∑ s, ∑ j, piBar r * (aBar ^ k) r s * (c s j / cSum s) *
            (3 * dist (v s) (u j) ^ 2) := fun r ↦ by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp_rw [← Finset.sum_mul, ← Finset.sum_div]
        rfl
      simp_rw [hi_sum]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp_rw [← Finset.sum_mul, hstat_k s]
      simp only [piBar]
      have hcs : cSum s ≠ 0 := (hcSum_pos s).ne'
      field_simp [hcs, hZtot_pos.ne']
    have ht2_eq : ∑ r, ∑ i, ∑ s, ∑ j, (c r i / Ztot) * (aBar ^ k) r s * (c s j / cSum s) *
        (3 * dist (v r) (v s) ^ 2) =
        3 * ∑ r, ∑ s, piBar r * (aBar ^ k) r s * dist (v r) (v s) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have : ∀ i, ∑ j, (c r i / Ztot) * (aBar ^ k) r s * (c s j / cSum s) *
          (3 * dist (v r) (v s) ^ 2) =
          (c r i / Ztot) * ((aBar ^ k) r s * (3 * dist (v r) (v s) ^ 2)) := fun i ↦ by
        rw [← Finset.sum_mul, ← Finset.mul_sum, hwt_sum s, mul_one]; ring
      simp_rw [this, ← Finset.sum_mul, ← Finset.sum_div]
      simp only [piBar]; ring
    have hmt := hZ.right m k hm hk1 piBar aBar hpiBar haBar haBar_rev v
    have hmt_t : ∑ r, ∑ s, piBar r * (aBar ^ k) r s * dist (v r) (v s) ^ 2 ≤
        M ^ 2 * (t : ℝ) * ∑ r, ∑ s, piBar r * aBar r s * dist (v r) (v s) ^ 2 := by
      refine hmt.trans ?_
      have hkt_r : (k : ℝ) ≤ (t : ℝ) := by exact_mod_cast hkt
      have hnn : 0 ≤ ∑ r, ∑ s, piBar r * aBar r s * dist (v r) (v s) ^ 2 :=
        Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun s _ ↦
          mul_nonneg (mul_nonneg (hpiBar.nonneg r) (haBar.nonneg r s)) (sq_nonneg _)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkt_r (sq_nonneg M)) hnn
    have hone_step : (t : ℝ) * ∑ r, ∑ s, piBar r * aBar r s * dist (v r) (v s) ^ 2 =
        (1 / Ztot) * ∑ r, ∑ s, d r s * dist (v r) (v s) ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      by_cases hrs : r = s
      · subst hrs
        simp only [dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
      · simp only [piBar, aBar, Matrix.of_apply, hrs, ↓reduceIte]
        have hcr : cSum r ≠ 0 := (hcSum_pos r).ne'
        have hZne : Ztot ≠ 0 := hZtot_pos.ne'
        have htne : (t : ℝ) ≠ 0 := ht_pos.ne'
        field_simp
    have hinner : ∑ a, ∑ b, π a * (A ^ k) a b * dist (u (e a).snd) (u (e b).snd) ^ 2 ≤
        (6 / Ztot) * ∑ r, ∑ i, c r i * dist (v r) (u i) ^ 2 +
          (3 * M ^ 2 / Ztot) * ∑ r, ∑ s, d r s * dist (v r) (v s) ^ 2 := by
      rw [hrew_k]
      have ht2_le : 3 * ∑ r, ∑ s, piBar r * (aBar ^ k) r s * dist (v r) (v s) ^ 2 ≤
          (3 * M ^ 2 / Ztot) * ∑ r, ∑ s, d r s * dist (v r) (v s) ^ 2 := by
        calc 3 * ∑ r, ∑ s, piBar r * (aBar ^ k) r s * dist (v r) (v s) ^ 2
            ≤ 3 * (M ^ 2 * (t : ℝ) * ∑ r, ∑ s, piBar r * aBar r s * dist (v r) (v s) ^ 2) :=
              mul_le_mul_of_nonneg_left hmt_t (by norm_num)
          _ = 3 * M ^ 2 * ((t : ℝ) * ∑ r, ∑ s, piBar r * aBar r s * dist (v r) (v s) ^ 2) := by
              ring
          _ = 3 * M ^ 2 * ((1 / Ztot) * ∑ r, ∑ s, d r s * dist (v r) (v s) ^ 2) := by
              rw [hone_step]
          _ = (3 * M ^ 2 / Ztot) * ∑ r, ∑ s, d r s * dist (v r) (v s) ^ 2 := by ring
      have hmid := hbound.trans_eq (by rw [ht1_eq, ht2_eq, ht3_eq])
      set S1 := ∑ r, ∑ i, c r i * dist (v r) (u i) ^ 2
      have h6 : 3 / Ztot * S1 + 3 / Ztot * S1 = 6 / Ztot * S1 := by ring
      linarith only [hmid, ht2_le, h6]
    exact hrew_k ▸ hinner
  have hRHS_le : ∑ a, ∑ b, π a * ((1 / (t : ℝ)) * ∑ k ∈ Finset.Icc 1 t, (A ^ k) a b) *
      dist (f (e a).snd) (f (e b).snd) ^ 2 ≤
      L ^ 2 * ((6 / Ztot) * ∑ r, ∑ i, c r i * dist (v r) (u i) ^ 2 +
        (3 * M ^ 2 / Ztot) * ∑ r, ∑ s, d r s * dist (v r) (v s) ^ 2) := by
    have hswap : ∑ a, ∑ b, π a * ((1 / (t : ℝ)) * ∑ k ∈ Finset.Icc 1 t, (A ^ k) a b) *
        dist (f (e a).snd) (f (e b).snd) ^ 2 =
        (1 / (t : ℝ)) * ∑ k ∈ Finset.Icc 1 t,
          ∑ a, ∑ b, π a * (A ^ k) a b * dist (f (e a).snd) (f (e b).snd) ^ 2 := by
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.mul_sum]
      have : ∀ a b, π a * ((1 / (t : ℝ)) * ∑ k ∈ Finset.Icc 1 t, (A ^ k) a b) *
          dist (f (e a).snd) (f (e b).snd) ^ 2 =
          ∑ k ∈ Finset.Icc 1 t, (1 / (t : ℝ)) *
            (π a * (A ^ k) a b * dist (f (e a).snd) (f (e b).snd) ^ 2) := fun a b ↦ by
          simp only [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
      simp_rw [this]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Finset.mul_sum]
    rw [hswap]
    have hsum := Finset.sum_le_sum hk_step
    simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at hsum
    have := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 1 / (t : ℝ))
    rwa [← mul_assoc, one_div_mul_cancel ht_pos.ne', one_mul] at this
  refine ⟨yBar, ?_⟩
  have hS1_nn : 0 ≤ ∑ r, ∑ i, c r i * dist (v r) (u i) ^ 2 :=
    Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc r i).le (sq_nonneg _)
  have hS2_nn : 0 ≤ ∑ r, ∑ s, d r s * dist (v r) (v s) ^ 2 :=
    Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun s _ ↦ mul_nonneg (hd r s) (sq_nonneg _)
  have hmax : (6 / Ztot) * ∑ r, ∑ i, c r i * dist (v r) (u i) ^ 2 +
      (3 * M ^ 2 / Ztot) * ∑ r, ∑ s, d r s * dist (v r) (v s) ^ 2 ≤
      (max 6 (3 * M ^ 2) / Ztot) *
        (∑ r, ∑ i, c r i * dist (v r) (u i) ^ 2 + ∑ r, ∑ s, d r s * dist (v r) (v s) ^ 2) := by
    have h1 : 6 / Ztot ≤ max 6 (3 * M ^ 2) / Ztot :=
      div_le_div_of_nonneg_right (le_max_left _ _) hZtot_pos.le
    have h2 : 3 * M ^ 2 / Ztot ≤ max 6 (3 * M ^ 2) / Ztot :=
      div_le_div_of_nonneg_right (le_max_right _ _) hZtot_pos.le
    nlinarith
  have htot : (1 / Ztot) * (∑ r, ∑ i, c r i * dist (yBar r) (f i) ^ 2 +
      ∑ r, ∑ s, d r s * dist (yBar r) (yBar s) ^ 2) ≤
      (1 / Ztot) * (4 * C ^ 2 * max 6 (3 * M ^ 2) * L ^ 2 *
        (∑ r, ∑ i, c r i * dist (v r) (u i) ^ 2 + ∑ r, ∑ s, d r s * dist (v r) (v s) ^ 2)) := by
    have hcomb : (1 / Ztot) * (∑ r, ∑ i, c r i * dist (yBar r) (f i) ^ 2 +
        ∑ r, ∑ s, d r s * dist (yBar r) (yBar s) ^ 2) ≤
        4 * C ^ 2 * (L ^ 2 * ((max 6 (3 * M ^ 2) / Ztot) *
          (∑ r, ∑ i, c r i * dist (v r) (u i) ^ 2 +
            ∑ r, ∑ s, d r s * dist (v r) (v s) ^ 2))) := by
      have hc2 : 0 ≤ 4 * C ^ 2 := by positivity
      have hl2 : 0 ≤ L ^ 2 := sq_nonneg L
      exact hLHS_le.trans
        ((mul_le_mul_of_nonneg_left hyRaw (by norm_num)).trans
          (by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (hRHS_le.trans (mul_le_mul_of_nonneg_left hmax hl2)) hc2))
    exact hcomb.trans_eq (by ring)
  exact le_of_mul_le_mul_left htot (div_pos zero_lt_one hZtot_pos)

private lemma exists_finite_approx_extension {Z : Type u} [PseudoMetricSpace Z]
    {M C L : ℝ} (hZ : HasMarkovTypeTwo Z M) (hY : HasMetricMarkovCotypeTwo ellOneReal C)
    (hL : 0 ≤ L) {n m : ℕ} (hn : 1 ≤ n)
    (u : Fin n → Z) (v : Fin m → Z) (f : Fin n → ellOneReal)
    (hf : ∀ i j, dist (f i) (f j) ≤ L * dist (u i) (u j)) {ε : ℝ} (hε : 0 < ε) :
    let K : ℝ := 2 * C * Real.sqrt (max 6 (3 * M ^ 2))
    ∃ y : Fin m → ellOneReal,
      (∀ r i, dist (y r) (f i) ≤ K * L * dist (v r) (u i) + ε) ∧
      (∀ r s, dist (y r) (y s) ≤ K * L * dist (v r) (v s) + ε) := by
  intro K
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨Fin.elim0, fun r ↦ Fin.elim0 r, fun r ↦ Fin.elim0 r⟩
  let E := (Fin m × Fin n → ℝ) × (Fin m × Fin m → ℝ)
  let Sconv : Set E := {p | ∃ y : Fin m → ellOneReal,
    (∀ ri : Fin m × Fin n, dist (y ri.fst) (f ri.snd) ^ 2 ≤ p.fst ri) ∧
    (∀ rs : Fin m × Fin m, dist (y rs.fst) (y rs.snd) ^ 2 ≤ p.snd rs)}
  have hconv : Convex ℝ Sconv := by
    rintro p ⟨yp, hp1, hp2⟩ q ⟨yq, hq1, hq2⟩ a b ha hb hab
    refine ⟨fun r ↦ a • yp r + b • yq r, fun ri ↦ ?_, fun rs ↦ ?_⟩
    · have hsub : a • yp ri.fst + b • yq ri.fst - f ri.snd =
          a • (yp ri.fst - f ri.snd) + b • (yq ri.fst - f ri.snd) := by
        have h1 : f ri.snd = a • f ri.snd + b • f ri.snd := by rw [← add_smul, hab, one_smul]
        conv_lhs => rw [h1]
        rw [smul_sub, smul_sub]
        abel
      have hn1 : ‖a • yp ri.fst + b • yq ri.fst - f ri.snd‖ ≤
          a * dist (yp ri.fst) (f ri.snd) + b * dist (yq ri.fst) (f ri.snd) := by
        rw [hsub]
        refine (norm_add_le _ _).trans_eq ?_
        simp [norm_smul, abs_of_nonneg ha, abs_of_nonneg hb, dist_eq_norm]
      have hsq : dist (a • yp ri.fst + b • yq ri.fst) (f ri.snd) ^ 2 ≤
          a * dist (yp ri.fst) (f ri.snd) ^ 2 + b * dist (yq ri.fst) (f ri.snd) ^ 2 := by
        rw [dist_eq_norm]
        refine (pow_le_pow_left₀ (norm_nonneg _) hn1 2).trans ?_
        have h := convexOn_pow (𝕜 := ℝ) 2
        have := h.2 (Set.mem_Ici.2 (dist_nonneg (x := yp ri.fst) (y := f ri.snd)))
          (Set.mem_Ici.2 (dist_nonneg (x := yq ri.fst) (y := f ri.snd))) ha hb hab
        simpa [smul_eq_mul] using this
      change dist (a • yp ri.fst + b • yq ri.fst) (f ri.snd) ^ 2 ≤ a * p.fst ri + b * q.fst ri
      nlinarith [hp1 ri, hq1 ri]
    · have hsub : (a • yp rs.fst + b • yq rs.fst) - (a • yp rs.snd + b • yq rs.snd) =
          a • (yp rs.fst - yp rs.snd) + b • (yq rs.fst - yq rs.snd) := by
        rw [smul_sub, smul_sub]; abel
      have hn1 : ‖(a • yp rs.fst + b • yq rs.fst) - (a • yp rs.snd + b • yq rs.snd)‖ ≤
          a * dist (yp rs.fst) (yp rs.snd) + b * dist (yq rs.fst) (yq rs.snd) := by
        rw [hsub]
        refine (norm_add_le _ _).trans_eq ?_
        simp [norm_smul, abs_of_nonneg ha, abs_of_nonneg hb, dist_eq_norm]
      have hsq : dist (a • yp rs.fst + b • yq rs.fst) (a • yp rs.snd + b • yq rs.snd) ^ 2 ≤
          a * dist (yp rs.fst) (yp rs.snd) ^ 2 + b * dist (yq rs.fst) (yq rs.snd) ^ 2 := by
        rw [dist_eq_norm]
        refine (pow_le_pow_left₀ (norm_nonneg _) hn1 2).trans ?_
        have := (convexOn_pow 2).2 (Set.mem_Ici.2 (dist_nonneg (x := yp rs.fst) (y := yp rs.snd)))
          (Set.mem_Ici.2 (dist_nonneg (x := yq rs.fst) (y := yq rs.snd))) ha hb hab
        simpa [smul_eq_mul] using this
      change dist (a • yp rs.fst + b • yq rs.fst) (a • yp rs.snd + b • yq rs.snd) ^ 2 ≤
        a * p.snd rs + b * q.snd rs
      nlinarith [hp2 rs, hq2 rs]
  let δ : ℝ := ε ^ 2
  have hδ : 0 < δ := sq_pos_of_pos hε
  let target : E :=
    (fun ri ↦ (K * L) ^ 2 * dist (v ri.fst) (u ri.snd) ^ 2 + δ,
     fun rs ↦ (K * L) ^ 2 * dist (v rs.fst) (v rs.snd) ^ 2 + δ)
  have hmem : target ∈ Sconv := by
    by_contra hnot
    let mid : E :=
      (fun ri ↦ (K * L) ^ 2 * dist (v ri.fst) (u ri.snd) ^ 2 + δ / 2,
       fun rs ↦ (K * L) ^ 2 * dist (v rs.fst) (v rs.snd) ^ 2 + δ / 2)
    have hnot_cl : mid ∉ closure Sconv := by
      intro hcl
      rw [Metric.mem_closure_iff] at hcl
      obtain ⟨p, hpS, hpdist⟩ := hcl (δ / 2) (half_pos hδ)
      obtain ⟨y, hy1, hy2⟩ := hpS
      refine hnot ⟨y, fun ri ↦ ?_, fun rs ↦ ?_⟩
      · have h1 : dist (mid.fst ri) (p.fst ri) < δ / 2 :=
          (dist_le_pi_dist mid.fst p.fst ri).trans_lt
            ((le_max_left (dist mid.fst p.fst) (dist mid.snd p.snd)).trans_lt hpdist)
        rw [Real.dist_eq] at h1
        have hm : target.fst ri = mid.fst ri + δ / 2 := by dsimp [target, mid]; ring
        linarith [(abs_lt.1 h1).left, hy1 ri, hm]
      · have h2 : dist (mid.snd rs) (p.snd rs) < δ / 2 :=
          (dist_le_pi_dist mid.snd p.snd rs).trans_lt
            ((le_max_right (dist mid.fst p.fst) (dist mid.snd p.snd)).trans_lt hpdist)
        rw [Real.dist_eq] at h2
        have hm : target.snd rs = mid.snd rs + δ / 2 := by dsimp [target, mid]; ring
        linarith [(abs_lt.1 h2).left, hy2 rs, hm]
    obtain ⟨φ, α, hφ_lt, hφ_gt⟩ :=
      geometric_hahn_banach_point_closed hconv.closure isClosed_closure hnot_cl
    let e1 : Fin m × Fin n → E := fun ri ↦ (Pi.single ri 1, 0)
    let e2 : Fin m × Fin m → E := fun rs ↦ (0, Pi.single rs 1)
    let c : Fin m → Fin n → ℝ := fun r i ↦ φ (e1 (r, i))
    let d0 : Fin m → Fin m → ℝ := fun r s ↦ φ (e2 (r, s))
    have hφ_eq : ∀ p : E,
        φ p = ∑ r, ∑ i, c r i * p.fst (r, i) + ∑ r, ∑ s, d0 r s * p.snd (r, s) := by
      intro p
      have hp : p = ∑ ri : Fin m × Fin n, p.fst ri • e1 ri +
          ∑ rs : Fin m × Fin m, p.snd rs • e2 rs := by
        apply Prod.ext
        · funext idx
          dsimp only [E]
          rw [Prod.fst_add, Prod.fst_sum, Prod.fst_sum, Pi.add_apply, Finset.sum_apply,
            Finset.sum_apply]
          simp [e1, e2, Pi.single_apply]
        · funext idx
          dsimp only [E]
          rw [Prod.snd_add, Prod.snd_sum, Prod.snd_sum, Pi.add_apply, Finset.sum_apply,
            Finset.sum_apply]
          simp [e1, e2, Pi.single_apply]
      conv_lhs => rw [hp]
      simp only [map_add, map_sum, map_smul, smul_eq_mul, Fintype.sum_prod_type]
      congr 1
      · exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      · exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ mul_comm _ _
    let p0 : E := (fun ri ↦ dist (0 : ellOneReal) (f ri.snd) ^ 2, fun _ ↦ 0)
    have hp0 : p0 ∈ Sconv := ⟨fun _ ↦ 0, fun _ ↦ le_rfl, fun _ ↦ by dsimp [p0]; simp⟩
    have hc_nn : ∀ r i, 0 ≤ c r i := by
      intro r i
      by_contra hneg
      push Not at hneg
      set tBig : ℝ := max 0 ((φ p0 - α) / (-c r i) + 1)
      have htBig : 0 ≤ tBig := le_max_left _ _
      have hmem' : p0 + tBig • e1 (r, i) ∈ Sconv := by
        refine ⟨fun _ ↦ 0, fun ri ↦ ?_, fun rs ↦ ?_⟩
        · rw [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          by_cases hri : ri = (r, i)
          · subst hri; simp [p0, e1, htBig]
          · simp [p0, e1, Pi.single_eq_of_ne hri]
        · rw [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          simp [p0, e1]
      have hgt := hφ_gt _ (subset_closure hmem')
      rw [map_add, map_smul, smul_eq_mul] at hgt
      have hge : (φ p0 - α) / (-c r i) + 1 ≤ tBig := le_max_right _ _
      have hmul := (div_le_iff₀ (show 0 < -c r i by linarith)).1 (le_trans (by linarith) hge)
      have hceq : φ (e1 (r, i)) = c r i := rfl
      linarith
    have hd0_nn : ∀ r s, 0 ≤ d0 r s := by
      intro r s
      by_contra hneg
      push Not at hneg
      set tBig : ℝ := max 0 ((φ p0 - α) / (-d0 r s) + 1)
      have htBig : 0 ≤ tBig := le_max_left _ _
      have hmem' : p0 + tBig • e2 (r, s) ∈ Sconv := by
        refine ⟨fun _ ↦ 0, fun ri ↦ ?_, fun rs ↦ ?_⟩
        · rw [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          simp [p0, e2]
        · rw [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          by_cases hrs : rs = (r, s)
          · subst hrs; simp [p0, e2, htBig]
          · simp [p0, e2, Pi.single_eq_of_ne hrs]
      have hgt := hφ_gt _ (subset_closure hmem')
      rw [map_add, map_smul, smul_eq_mul] at hgt
      have hge : (φ p0 - α) / (-d0 r s) + 1 ≤ tBig := le_max_right _ _
      have hmul := (div_le_iff₀ (show 0 < -d0 r s by linarith)).1 (le_trans (by linarith) hge)
      have hdeq : φ (e2 (r, s)) = d0 r s := rfl
      linarith
    let d : Fin m → Fin m → ℝ := fun r s ↦ if r = s then 0 else (d0 r s + d0 s r) / 2
    have hd_nn : ∀ r s, 0 ≤ d r s := fun r s ↦ by
      dsimp only [d]
      split_ifs
      · exact le_rfl
      · linarith [hd0_nn r s, hd0_nn s r]
    have hd_sym : ∀ r s, d r s = d s r := fun r s ↦ by
      dsimp only [d]
      by_cases h : r = s
      · subst h; simp
      · simp [h, Ne.symm h, add_comm]
    have hd_diag : ∀ r, d r r = 0 := fun r ↦ by simp [d]
    have hd_sum_eq : ∀ g : Fin m → Fin m → ℝ, (∀ r s, g r s = g s r) → (∀ r, g r r = 0) →
        ∑ r, ∑ s, d0 r s * g r s = ∑ r, ∑ s, d r s * g r s := by
      intro g hgsym hgdiag
      have hswap : ∑ r, ∑ s, d0 r s * g r s = ∑ r, ∑ s, d0 s r * g r s := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by rw [hgsym]
      have havg : ∑ r, ∑ s, d0 r s * g r s = ∑ r, ∑ s, (d0 r s + d0 s r) / 2 * g r s := by
        have : ∑ r, ∑ s, (d0 r s + d0 s r) / 2 * g r s =
            (∑ r, ∑ s, d0 r s * g r s + ∑ r, ∑ s, d0 s r * g r s) / 2 := by
          rw [← Finset.sum_add_distrib, Finset.sum_div]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [← Finset.sum_add_distrib, Finset.sum_div]
          exact Finset.sum_congr rfl fun s _ ↦ by ring
        linarith
      rw [havg]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
      by_cases hrs : r = s <;> simp [d, hrs, hgdiag]
    set gap : ℝ := α - φ mid
    have hgap : 0 < gap := sub_pos.2 hφ_lt
    set Dtot : ℝ := ∑ r, ∑ i, dist (v r) (u i) ^ 2
    have hDtot_nn : 0 ≤ Dtot :=
      Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have hKsq : (K * L) ^ 2 = 4 * C ^ 2 * max 6 (3 * M ^ 2) * L ^ 2 := by
      dsimp only [K]
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      ring
    set η : ℝ := gap / ((K * L) ^ 2 * Dtot + 1)
    have hη_pos : 0 < η := div_pos hgap (by positivity)
    obtain ⟨y, hy⟩ := weighted_quadratic_bound_pos hZ hY hn hm u v f hf
      (fun r i ↦ c r i + η) (fun r i ↦ by linarith [hc_nn r i]) d hd_nn hd_sym hd_diag
    let py : E := (fun ri ↦ dist (y ri.fst) (f ri.snd) ^ 2,
      fun rs ↦ dist (y rs.fst) (y rs.snd) ^ 2)
    have hpy_gt : α < φ py := hφ_gt py (subset_closure ⟨y, fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩)
    rw [hφ_eq py] at hpy_gt
    rw [hd_sum_eq (fun r s ↦ dist (y r) (y s) ^ 2) (fun r s ↦ by rw [dist_comm])
      (fun r ↦ by simp)] at hpy_gt
    have hc_le : ∑ r, ∑ i, c r i * dist (y r) (f i) ^ 2 ≤
        ∑ r, ∑ i, (c r i + η) * dist (y r) (f i) ^ 2 :=
      Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun i _ ↦ by
        nlinarith [sq_nonneg (dist (y r) (f i))]
    rw [← hKsq] at hy
    have hmid_ge : (K * L) ^ 2 * (∑ r, ∑ i, c r i * dist (v r) (u i) ^ 2 +
        ∑ r, ∑ s, d r s * dist (v r) (v s) ^ 2) ≤ φ mid := by
      rw [hφ_eq mid]
      simp only [mid, mul_add, Finset.sum_add_distrib]
      have hc_pull : ∑ r, ∑ i, c r i * ((K * L) ^ 2 * dist (v r) (u i) ^ 2) =
          (K * L) ^ 2 * ∑ r, ∑ i, c r i * dist (v r) (u i) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      have hd_pull : ∑ r, ∑ s, d0 r s * ((K * L) ^ 2 * dist (v r) (v s) ^ 2) =
          (K * L) ^ 2 * ∑ r, ∑ s, d r s * dist (v r) (v s) ^ 2 := by
        rw [← hd_sum_eq (fun r s ↦ dist (v r) (v s) ^ 2) (fun r s ↦ by rw [dist_comm])
          (fun r ↦ by simp), Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ ↦ by ring
      have h1 : 0 ≤ ∑ r, ∑ i, c r i * (δ / 2) :=
        Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun i _ ↦
          mul_nonneg (hc_nn r i) (half_pos hδ).le
      have h2 : 0 ≤ ∑ r, ∑ s, d0 r s * (δ / 2) :=
        Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun s _ ↦
          mul_nonneg (hd0_nn r s) (half_pos hδ).le
      linarith [hc_pull, hd_pull]
    have hη_err : (K * L) ^ 2 * (η * Dtot) < gap := by
      dsimp only [η]
      rw [show (K * L) ^ 2 * (gap / ((K * L) ^ 2 * Dtot + 1) * Dtot) =
        gap * ((K * L) ^ 2 * Dtot / ((K * L) ^ 2 * Dtot + 1)) by ring]
      have hfrac : (K * L) ^ 2 * Dtot / ((K * L) ^ 2 * Dtot + 1) < 1 :=
        (div_lt_one (by positivity)).2 (by linarith)
      nlinarith
    have hsplit_c : ∑ r, ∑ i, (c r i + η) * dist (v r) (u i) ^ 2 =
        ∑ r, ∑ i, c r i * dist (v r) (u i) ^ 2 + η * Dtot := by
      simp only [add_mul, Finset.sum_add_distrib, Dtot, Finset.mul_sum]
    rw [hsplit_c] at hy
    linarith
  obtain ⟨y, hy1, hy2⟩ := hmem
  have hK_nn : 0 ≤ K := mul_nonneg (mul_nonneg zero_le_two hY.left.le) (Real.sqrt_nonneg _)
  refine ⟨y, fun r i ↦ ?_, fun r s ↦ ?_⟩
  · have h := hy1 (r, i)
    have hsq : dist (y r) (f i) ^ 2 ≤ (K * L * dist (v r) (u i) + ε) ^ 2 := by
      dsimp only [target, δ] at h
      nlinarith [mul_nonneg (mul_nonneg hK_nn hL) (dist_nonneg (x := v r) (y := u i))]
    exact le_of_sq_le_sq hsq (by positivity)
  · have h := hy2 (r, s)
    have hsq : dist (y r) (y s) ^ 2 ≤ (K * L * dist (v r) (v s) + ε) ^ 2 := by
      dsimp only [target, δ] at h
      nlinarith [mul_nonneg (mul_nonneg hK_nn hL) (dist_nonneg (x := v r) (y := v s))]
    exact le_of_sq_le_sq hsq (by positivity)

/-! ### Part 3: Global extension via product-topology compactness -/

public section

/-- Lipschitz extension from any subset of a Markov type two space into `ℓ₁` (Mendel–Naor 2013,
Corollary 1.13 specialized to `ℓ₁`; cited at `main.tex:635-642`). -/
theorem exists_lipschitzWith_extension_to_ellOneReal {Z : Type u} [PseudoMetricSpace Z]
    {M C : ℝ} (hZ : HasMarkovTypeTwo Z M) (hY : HasMetricMarkovCotypeTwo ellOneReal C)
    (S : Set Z) (L : ℝ≥0) (f : S → ellOneReal) (hf : LipschitzWith L f) :
    let K : ℝ≥0 := ⟨2 * C * Real.sqrt (max 6 (3 * M ^ 2)),
      mul_nonneg (mul_nonneg zero_le_two hY.left.le) (Real.sqrt_nonneg _)⟩
    ∃ F : Z → ellOneReal, (∀ x : S, F x.val = f x) ∧ LipschitzWith (K * L) F := by
  classical
  intro K
  by_cases hS : S.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hS
    let rad : Z → ℝ := fun x ↦ ‖f ⟨x₀, hx₀⟩‖ + (K : ℝ) * (L : ℝ) * dist x x₀ + 1
    let box : Set (Z → ℕ → ℝ) :=
      Set.univ.pi fun x ↦ Set.univ.pi fun _k ↦ Set.Icc (-rad x) (rad x)
    have hbox_compact : IsCompact box :=
      isCompact_univ_pi fun x ↦ isCompact_univ_pi fun _k ↦ isCompact_Icc
    let Idx := {q : Finset Z × ℕ // x₀ ∈ q.fst}
    let slice : Idx → Set (Z → ℕ → ℝ) := fun q ↦
      box ∩
        (⋂ s : {z : Z // z ∈ q.val.fst ∧ z ∈ S}, ⋂ k : ℕ,
          {g : Z → ℕ → ℝ | g s.val k = f ⟨s.val, s.property.right⟩ k}) ∩
        (⋂ x : {z : Z // z ∈ q.val.fst}, ⋂ y : {z : Z // z ∈ q.val.fst}, ⋂ I : Finset ℕ,
          {g : Z → ℕ → ℝ | ∑ k ∈ I, |g x.val k - g y.val k| ≤
            (K : ℝ) * (L : ℝ) * dist x.val y.val + 1 / ((q.val.snd : ℝ) + 1)})
    have hslice_closed : ∀ q : Idx, IsClosed (slice q) := by
      intro q
      refine (hbox_compact.isClosed.inter ?_).inter ?_
      · exact isClosed_iInter fun s ↦ isClosed_iInter fun k ↦
          isClosed_eq ((continuous_apply k).comp (continuous_apply s.val)) continuous_const
      · exact isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ isClosed_iInter fun I ↦
          isClosed_le (by fun_prop : Continuous fun g : Z → ℕ → ℝ ↦
            ∑ k ∈ I, |g x.val k - g y.val k|) continuous_const
    have hslice_nonempty : ∀ q : Idx, (slice q).Nonempty := by
      intro q
      let A := q.val.fst
      let N := q.val.snd
      let As : Finset Z := A.filter (· ∈ S)
      let Af : Finset Z := A.filter (· ∉ S)
      have hx₀_As : x₀ ∈ As := Finset.mem_filter.2 ⟨q.property, hx₀⟩
      let eu : Fin As.card ≃ {z : Z // z ∈ As} :=
        (Fintype.equivFinOfCardEq (Fintype.card_coe As)).symm
      let ev : Fin Af.card ≃ {z : Z // z ∈ Af} :=
        (Fintype.equivFinOfCardEq (Fintype.card_coe Af)).symm
      let u : Fin As.card → Z := fun i ↦ (eu i).val
      let v : Fin Af.card → Z := fun r ↦ (ev r).val
      let fu : Fin As.card → ellOneReal := fun i ↦
        f ⟨u i, (Finset.mem_filter.1 (eu i).property).right⟩
      have hfu : ∀ i j, dist (fu i) (fu j) ≤ (L : ℝ) * dist (u i) (u j) :=
        fun i j ↦ hf.dist_le_mul _ _
      set ε : ℝ := 1 / ((N : ℝ) + 1)
      have hε_pos : 0 < ε := by positivity
      have hε_le : ε ≤ 1 :=
        div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) N]) (by positivity)
      obtain ⟨y, hy1, hy2⟩ := exists_finite_approx_extension hZ hY L.coe_nonneg
        (Finset.card_pos.2 ⟨x₀, hx₀_As⟩) u v fu hfu hε_pos
      let extFn : Z → ellOneReal := fun z ↦
        if hzS : z ∈ S then f ⟨z, hzS⟩
        else if hzA : z ∈ A then y (ev.symm ⟨z, Finset.mem_filter.2 ⟨hzA, hzS⟩⟩)
        else 0
      let g : Z → ℕ → ℝ := fun z k ↦ if z ∈ A then extFn z k else 0
      have hdist_A : ∀ x y' : Z, x ∈ A → y' ∈ A →
          dist (extFn x) (extFn y') ≤ (K : ℝ) * (L : ℝ) * dist x y' + ε := by
        have hK_ge : (1 : ℝ) ≤ (K : ℝ) := by
          have hC1 : 1 / Real.sqrt 5 ≤ C := by
            have := one_div_sqrt_five_le_metricMarkovCotypeTwoConst_ellOneReal
            have hle := this.trans (metricMarkovCotypeTwoConst_le hY)
            exact (ENNReal.ofReal_le_ofReal_iff hY.left.le).1 hle
          have hsq : (1 : ℝ) ≤ (2 * (1 / Real.sqrt 5) * Real.sqrt (max 6 (3 * M ^ 2))) ^ 2 := by
            rw [mul_pow, mul_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num),
              Real.sq_sqrt (by positivity)]
            have hm6 : (6 : ℝ) ≤ max 6 (3 * M ^ 2) := le_max_left _ _
            linarith
          have h1 : (1 : ℝ) ≤ 2 * (1 / Real.sqrt 5) * Real.sqrt (max 6 (3 * M ^ 2)) :=
            le_of_sq_le_sq (by simpa only [one_pow] using hsq) (by positivity)
          exact h1.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hC1 zero_le_two) (Real.sqrt_nonneg _))
        intro x y' hxA hy'A
        by_cases hxS : x ∈ S <;> by_cases hy'S : y' ∈ S
        · simp only [extFn, hxS, hy'S, ↓reduceDIte]
          have h := hf.dist_le_mul ⟨x, hxS⟩ ⟨y', hy'S⟩
          have hd_eq : dist (⟨x, hxS⟩ : S) ⟨y', hy'S⟩ = dist x y' := rfl
          rw [hd_eq] at h
          nlinarith [mul_nonneg L.coe_nonneg (dist_nonneg (x := x) (y := y'))]
        · simp only [extFn, hxS, hy'S, hy'A, ↓reduceDIte]
          rw [dist_comm]
          let i := eu.symm ⟨x, Finset.mem_filter.2 ⟨hxA, hxS⟩⟩
          let r := ev.symm ⟨y', Finset.mem_filter.2 ⟨hy'A, hy'S⟩⟩
          have hi : u i = x := by simp [u, i]
          have hr : v r = y' := by simp [v, r]
          have hfu_eq : fu i = f ⟨x, hxS⟩ := by dsimp only [fu]; congr 1; exact Subtype.ext hi
          have h := hy1 r i
          rwa [hi, hr, hfu_eq, dist_comm y' x] at h
        · simp only [extFn, hxS, hxA, hy'S, ↓reduceDIte]
          let r := ev.symm ⟨x, Finset.mem_filter.2 ⟨hxA, hxS⟩⟩
          let j := eu.symm ⟨y', Finset.mem_filter.2 ⟨hy'A, hy'S⟩⟩
          have hr : v r = x := by simp [v, r]
          have hj : u j = y' := by simp [u, j]
          have hfu_eq : fu j = f ⟨y', hy'S⟩ := by dsimp only [fu]; congr 1; exact Subtype.ext hj
          have h := hy1 r j
          rwa [hr, hj, hfu_eq] at h
        · simp only [extFn, hxS, hxA, hy'S, hy'A, ↓reduceDIte]
          let r := ev.symm ⟨x, Finset.mem_filter.2 ⟨hxA, hxS⟩⟩
          let s := ev.symm ⟨y', Finset.mem_filter.2 ⟨hy'A, hy'S⟩⟩
          have hr : v r = x := by simp [v, r]
          have hs : v s = y' := by simp [v, s]
          have h := hy2 r s
          rwa [hr, hs] at h
      refine ⟨g, ⟨?_, ?_⟩, ?_⟩
      · intro z _ k _
        have hrad_nn : 0 ≤ rad z := by dsimp only [rad]; positivity
        by_cases hzA : z ∈ A
        · simp only [g, hzA, ↓reduceIte]
          have hk_le : |extFn z k| ≤ ‖extFn z‖ := by
            have := lp.norm_apply_le_norm (by norm_num : (1 : ℝ≥0∞) ≠ 0) (extFn z) k
            simpa [Real.norm_eq_abs] using this
          have hnorm_le : ‖extFn z‖ ≤ rad z := by
            have hd := hdist_A z x₀ hzA q.property
            simp only [dist_eq_norm] at hd
            have hx0_eq : extFn x₀ = f ⟨x₀, hx₀⟩ := by simp [extFn, hx₀]
            rw [hx0_eq] at hd
            have htri : ‖extFn z‖ ≤ ‖f ⟨x₀, hx₀⟩‖ + ‖extFn z - f ⟨x₀, hx₀⟩‖ :=
              norm_le_insert' _ _
            dsimp only [rad]
            linarith
          exact abs_le.1 (hk_le.trans hnorm_le)
        · simp only [g, hzA, ↓reduceIte, Set.mem_Icc]
          exact ⟨by linarith, hrad_nn⟩
      · intro T hT
        rcases hT with ⟨s, rfl⟩
        intro T' hT'
        rcases hT' with ⟨k, rfl⟩
        change g s.val k = f ⟨s.val, s.property.right⟩ k
        have hsA : s.val ∈ A := s.property.left
        simp only [g, hsA, ↓reduceIte, extFn, s.property.right, ↓reduceDIte]
      · intro T hT
        rcases hT with ⟨x, rfl⟩
        intro T' hT'
        rcases hT' with ⟨y', rfl⟩
        intro T'' hT''
        rcases hT'' with ⟨I, rfl⟩
        change ∑ k ∈ I, |g x.val k - g y'.val k| ≤ (K : ℝ) * (L : ℝ) * dist x.val y'.val + ε
        have hxA : x.val ∈ A := x.property
        have hyA : y'.val ∈ A := y'.property
        simp only [g, hxA, hyA, ↓reduceIte]
        have hsum_le : ∑ k ∈ I, |extFn x.val k - extFn y'.val k| ≤
            ‖extFn x.val - extFn y'.val‖ := by
          rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
          simp only [ENNReal.toReal_one, div_one, Real.rpow_one, lp.coeFn_sub, Pi.sub_apply,
            Real.norm_eq_abs]
          have hs := (lp.memℓp (extFn x.val - extFn y'.val)).summable
            (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)
          simp only [ENNReal.toReal_one, Real.rpow_one, lp.coeFn_sub, Pi.sub_apply,
            Real.norm_eq_abs] at hs
          exact hs.sum_le_tsum I fun k _ ↦ abs_nonneg _
        have hda := hdist_A x.val y'.val x.property y'.property
        rw [dist_eq_norm] at hda
        exact hsum_le.trans hda
    have hdir : Directed (· ⊇ ·) slice := by
      intro q₁ q₂
      refine ⟨⟨(q₁.val.fst ∪ q₂.val.fst, max q₁.val.snd q₂.val.snd),
        Finset.mem_union_left _ q₁.property⟩, ?_, ?_⟩
      · rintro g ⟨⟨hbox, hfix⟩, hlip⟩
        refine ⟨⟨hbox, ?_⟩, ?_⟩
        · simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hfix ⊢
          intro s k
          exact hfix ⟨s.val, Finset.mem_union_left _ s.property.left, s.property.right⟩ k
        · simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hlip ⊢
          intro x y I
          have h := hlip ⟨x.val, Finset.mem_union_left _ x.property⟩
            ⟨y.val, Finset.mem_union_left _ y.property⟩ I
          have hle : (1 : ℝ) / ((max q₁.val.snd q₂.val.snd : ℕ) : ℝ) + 0 ≤ _ := le_rfl
          have hdec : 1 / (((max q₁.val.snd q₂.val.snd : ℕ) : ℝ) + 1) ≤
              1 / ((q₁.val.snd : ℝ) + 1) :=
            div_le_div_of_nonneg_left zero_le_one (by positivity)
              (by exact_mod_cast Nat.succ_le_succ (le_max_left _ _))
          linarith
      · rintro g ⟨⟨hbox, hfix⟩, hlip⟩
        refine ⟨⟨hbox, ?_⟩, ?_⟩
        · simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hfix ⊢
          intro s k
          exact hfix ⟨s.val, Finset.mem_union_right _ s.property.left, s.property.right⟩ k
        · simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hlip ⊢
          intro x y I
          have h := hlip ⟨x.val, Finset.mem_union_right _ x.property⟩
            ⟨y.val, Finset.mem_union_right _ y.property⟩ I
          have hdec : 1 / (((max q₁.val.snd q₂.val.snd : ℕ) : ℝ) + 1) ≤
              1 / ((q₂.val.snd : ℝ) + 1) :=
            div_le_div_of_nonneg_left zero_le_one (by positivity)
              (by exact_mod_cast Nat.succ_le_succ (le_max_right _ _))
          linarith
    have : Nonempty Idx := ⟨⟨({x₀}, 0), Finset.mem_singleton_self x₀⟩⟩
    obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      slice hdir hslice_nonempty (fun q ↦ hbox_compact.of_isClosed_subset (hslice_closed q)
        fun _ h ↦ h.left.left) hslice_closed
    simp only [Set.mem_iInter] at hg
    have hg_fix : ∀ (s : S) (k : ℕ), g s.val k = f s k := by
      intro s k
      let q : Idx := ⟨({x₀, s.val}, 0), by simp⟩
      have h := (hg q).left.right
      simp only [Set.mem_iInter, Set.mem_ofPred_eq] at h
      exact h ⟨s.val, by simp [q], s.property⟩ k
    have hg_lip_fin : ∀ (x y : Z) (I : Finset ℕ),
        ∑ k ∈ I, |g x k - g y k| ≤ (K : ℝ) * (L : ℝ) * dist x y := by
      intro x y I
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      let q : Idx := ⟨({x₀, x, y}, N), by simp⟩
      have h := (hg q).right
      simp only [Set.mem_iInter, Set.mem_ofPred_eq] at h
      have hbound := h ⟨x, by simp [q]⟩ ⟨y, by simp [q]⟩ I
      linarith
    have hg_mem : ∀ x : Z, Memℓp (g x) 1 := by
      intro x
      rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
      simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs]
      refine summable_of_sum_le (fun _ ↦ abs_nonneg _)
        (c := (K : ℝ) * (L : ℝ) * dist x x₀ + ‖f ⟨x₀, hx₀⟩‖) fun I ↦ ?_
      have htri : ∑ k ∈ I, |g x k| ≤ ∑ k ∈ I, |g x k - f ⟨x₀, hx₀⟩ k| +
          ∑ k ∈ I, |f ⟨x₀, hx₀⟩ k| := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun k _ ↦ by
          have h := abs_add_le (g x k - f ⟨x₀, hx₀⟩ k) (f ⟨x₀, hx₀⟩ k)
          rwa [sub_add_cancel] at h
      have h1 : ∑ k ∈ I, |g x k - f ⟨x₀, hx₀⟩ k| ≤ (K : ℝ) * (L : ℝ) * dist x x₀ := by
        have heq : ∀ k, g x k - f ⟨x₀, hx₀⟩ k = g x k - g x₀ k :=
          fun k ↦ by rw [hg_fix ⟨x₀, hx₀⟩ k]
        simp_rw [heq]
        exact hg_lip_fin x x₀ I
      have h2 : ∑ k ∈ I, |f ⟨x₀, hx₀⟩ k| ≤ ‖f ⟨x₀, hx₀⟩‖ := by
        rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
        simp only [ENNReal.toReal_one, div_one, Real.rpow_one, Real.norm_eq_abs]
        have hs := (lp.memℓp (f ⟨x₀, hx₀⟩)).summable (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)
        simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs] at hs
        exact hs.sum_le_tsum I fun k _ ↦ abs_nonneg _
      linarith
    refine ⟨fun x ↦ ⟨g x, hg_mem x⟩, fun s ↦ by ext k; exact hg_fix s k, ?_⟩
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm, lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_one, div_one, Real.rpow_one, lp.coeFn_sub, Pi.sub_apply,
      Real.norm_eq_abs, NNReal.coe_mul]
    have hs := (lp.memℓp (⟨g x, hg_mem x⟩ - ⟨g y, hg_mem y⟩ : ellOneReal)).summable
      (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)
    simp only [ENNReal.toReal_one, Real.rpow_one, lp.coeFn_sub, Pi.sub_apply,
      Real.norm_eq_abs] at hs
    exact hs.tsum_le_of_sum_le (hg_lip_fin x y)
  · exact ⟨fun _ ↦ 0, fun x ↦ absurd ⟨x.val, x.property⟩ hS,
      (LipschitzWith.const 0).weaken zero_le⟩

/-- Explicit-constant `LipschitzWith` form of **Corollary 6.2** (`main.tex:627-633`): every
`L`-Lipschitz map from an arbitrary subset `S` of a real inner product space (in particular, any
real Hilbert space) into `ℓ₁` extends to the whole space with Lipschitz constant `72 √14 · L`. -/
theorem exists_lipschitzWith_extension_hilbert_to_ellOneReal (H : Type u)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (S : Set H) (L : ℝ≥0) (f : S → ellOneReal) (hf : LipschitzWith L f) :
    let K : ℝ≥0 := ⟨72 * Real.sqrt 14, by positivity⟩
    ∃ F : H → ellOneReal, (∀ x : S, F x.val = f x) ∧ LipschitzWith (K * L) F := by
  intro K
  have hext := exists_lipschitzWith_extension_to_ellOneReal
    (innerProductSpace_hasMarkovTypeTwo_one H) ellOneReal_hasMetricMarkovCotypeTwo S L f hf
  obtain ⟨F, hF_eq, hF_lip⟩ := hext
  have hK_eq : (⟨2 * (12 * Real.sqrt 21) * Real.sqrt (max 6 (3 * (1 : ℝ) ^ 2)), by positivity⟩ :
      ℝ≥0) = K := by
    ext
    simp only [K, one_pow, mul_one, show max (6 : ℝ) 3 = 6 by norm_num]
    have hsq : (2 * (12 * Real.sqrt 21) * Real.sqrt 6) ^ 2 = (72 * Real.sqrt 14) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
        Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
      norm_num
    exact (sq_eq_sq₀ (by positivity) (by positivity)).1 hsq
  exact ⟨F, hF_eq, hK_eq ▸ hF_lip⟩

/-- **Corollary 6.2** (`main.tex:627-633`): There exists a universal constant `K ≥ 0` (namely
`K = 72 √14`) such that for every real Hilbert space `H`, every subset `S ⊆ H`, and every Lipschitz
map `f : S → ℓ₁`, there is an extension `F : H → ℓ₁` satisfying `Lip(F) ≤ K · Lip(f)`. -/
theorem exists_lipschitz_extension_hilbert_to_ellOneReal :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        (S : Set H) (f : S → ellOneReal),
        (∃ L : ℝ≥0, LipschitzWith L f) →
        ∃ F : H → ellOneReal,
          (∀ x : S, F x.val = f x) ∧
          (∃ L' : ℝ≥0, LipschitzWith L' F) ∧
          lipConst F ≤ K * lipConst f := by
  refine ⟨72 * Real.sqrt 14, by positivity, fun H _ _ _ S f hf ↦ ?_⟩
  let Lf : ℝ≥0 := ⟨lipConst f, lipConst_nonneg f⟩
  let Knn : ℝ≥0 := ⟨72 * Real.sqrt 14, by positivity⟩
  obtain ⟨F, hFeq, hFlip⟩ := exists_lipschitzWith_extension_hilbert_to_ellOneReal H S Lf f
    (lipschitzWith_lipConst hf)
  refine ⟨F, hFeq, ⟨Knn * Lf, hFlip⟩, ?_⟩
  exact lipConst_le (Knn * Lf).coe_nonneg fun x y ↦ by
    exact hFlip.dist_le_mul x y

/-- Non-collapse evaluation witness confirming `lipConst` does not collapse to `0`. -/
theorem lipConst_three_mul : lipConst (fun x : ℝ ↦ 3 * x) = 3 := by
  apply le_antisymm
  · refine lipConst_le (by norm_num) fun x y ↦ ?_
    rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (by norm_num)]
  · refine le_lipConst ⟨3, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩ fun L _ hL ↦ ?_
    · rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (by norm_num)]
      norm_num
    · simpa [Real.dist_eq] using hL 1 0

end

end Papers.openai_math_332_metric_markov_cotype
