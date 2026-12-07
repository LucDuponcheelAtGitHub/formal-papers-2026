module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Bergermann, Francesco Gravili, Valeria
   Simoncini, Martin Stoll, "Edge-based Katz centralities for spatio-temporal multiplex
   networks", arXiv:2609.24638 (v2), https://arxiv.org/abs/2609.24638. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.HermitianInverseDecay
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_2609_24638.Defs

/-!
# Single-Matrix Resolvent Decay and Euclidean Norm Foundations

This module formalizes the single-matrix resolvent spectral decay, off-diagonal entry bounds,
damping-parameter spectral scaling, Euclidean vector norm inequalities, and spectral Neumann-series
walk and monotonicity foundations from Sections 2.2, 3.1, and 4 of Bergermann, Gravili, Simoncini,
and Stoll (*Edge-based Katz centralities for spatio-temporal multiplex networks*,
`arXiv:2609.24638v2`).

## Main declarations

* `abs_dist_sub_dist_le_one`, `pow_dist_neighbor_le`: shortest-path distance bounds for adjacent
  vertices in a simple graph.
* `decayRate`, `decayConst`, `decayRate_le_of_Icc`, `decayRate_tendsto_one`, `decayRate_half_le`,
  `decayRate_four_fifths`, `decayRate_nine_tenths_le`, `decayRate_ninety_nine_hundredths_le`,
  `scaledLayerMatrix_isHermitian`, `scaledLayerMatrix_eigenvalues_mem_Icc`,
  `symmSpectralRadius`, `maxLayerSpectralRadius`,
  `scaledLayerMatrix_maxLayerSpectralRadius_eigenvalues_mem_Icc`,
  `abs_resolvent_entry_le_decay`, `neighbor_resolvent_entry_le`,
  `resolvent_entry_eq_zero_of_not_reachable`: Demko–Moss–Smith exponential entry decay for
  `K(A) = (I - A)⁻¹` when `A` is symmetric with eigenvalues in `[-c_α, c_α]` (`c_α < 1`),
  including `A_ℓ = dampingParam c_α (max_m ρ(Ã_m)) • Ã_ℓ` and `c_α → 1⁻` rate corollaries.
* `abs_resolvent_sub_one_entry_le`: entrywise bound `|(K(A) - I)_{u,j}| ≤ |K(A)_{u,j}|`.
* `euclidNorm`, `abs_apply_le_euclidNorm`, `resolvent_mulVec_euclidNorm_le`,
  `pow_mulVec_euclidNorm_le`: Euclidean `ℓ₂` norm properties and operator norm bounds for `K(A)`
  and `A ^ n`.
* `scaledLayerMatrix_adjMatrix_pow_apply`, `resolvent_eq_tsum_pow_of_eigenvalues_Icc`,
  `katzCentrality_eq_tsum_mulVec_of_eigenvalues_Icc`, `resolvent_entrywise_nonneg`,
  `resolvent_entrywise_nonneg_le`: walk-count power entries, spectral Neumann series convergence
  under `λ(A) ∈ [-c_α, c_α]`, and entrywise nonnegativity and monotonicity of `K(A)`.

## Source correspondence

* **Section 2.2** (`sec:standard_model`, `eq:def_alpha`): `scaledLayerMatrix_isHermitian`,
  `scaledLayerMatrix_eigenvalues_mem_Icc`, `symmSpectralRadius`, `maxLayerSpectralRadius`,
  `scaledLayerMatrix_maxLayerSpectralRadius_eigenvalues_mem_Icc`.
* **Section 3.1** (walk counts and Neumann series): `scaledLayerMatrix_adjMatrix_pow_apply`,
  `resolvent_eq_tsum_pow_of_eigenvalues_Icc`, `katzCentrality_eq_tsum_mulVec_of_eigenvalues_Icc`.
* **Section 4, Lemma 4.4** (`lemma:lemma_1`): `abs_dist_sub_dist_le_one`, `pow_dist_neighbor_le`.
* **Section 4, Lemma 4.5 & spectral rate bounds** (`lem:lemma2`, `eq:bound_entries_of_inverse`):
  `decayRate`, `decayConst`, `decayRate_le_of_Icc`, `decayRate_tendsto_one`, `decayRate_half_le`,
  `decayRate_four_fifths`, `decayRate_nine_tenths_le`, `decayRate_ninety_nine_hundredths_le`,
  `resolvent_entry_eq_zero_of_not_reachable`, `abs_resolvent_entry_le_decay`,
  `neighbor_resolvent_entry_le`, `abs_resolvent_sub_one_entry_le`, `resolvent_entrywise_nonneg`,
  `resolvent_entrywise_nonneg_le`.

## Formalization Notes

* In Lemma 4.5 (`lem:lemma2`, `main.tex:476-483`), the off-diagonal Demko–Moss–Smith constant
  `(1 + √(b / a))² / (2 b)` requires taking `max (1 / a) ((1 + √(b / a))² / (2 b))` when applied
  at `i = j` (`d(i, i) = 0`); `decayConst` incorporates the `1 / (1 - c_α)` diagonal branch.
-/

public section

namespace Papers.arxiv_2609_24638

open scoped Matrix

section GraphDistanceLemma

/-- Shortest-path distances from two adjacent vertices `i` and `i'` to any target vertex `j`
differ by at most `1`. -/
theorem abs_dist_sub_dist_le_one {ι : Type*} {G : SimpleGraph ι} {i i' j : ι}
    (hadj : G.Adj i i') :
    |((G.dist i j : ℤ) - (G.dist i' j : ℤ))| ≤ 1 := by
  by_cases hreach : G.Reachable i j
  · have hdist1 : G.dist i i' ≤ 1 := by simpa using G.dist_le (SimpleGraph.Adj.toWalk hadj)
    have hdist2 : G.dist i' i ≤ 1 := by simpa using G.dist_le (SimpleGraph.Adj.toWalk hadj.symm)
    have hle1 : G.dist i j ≤ 1 + G.dist i' j := by
      have := (SimpleGraph.Adj.reachable hadj).dist_triangle_left j; omega
    have hle2 : G.dist i' j ≤ 1 + G.dist i j := by
      have := (SimpleGraph.Adj.reachable hadj).symm.dist_triangle_left j; omega
    rw [abs_le]; constructor <;> omega
  · have hreach' : ¬G.Reachable i' j := fun h ↦ hreach ((SimpleGraph.Adj.reachable hadj).trans h)
    rw [SimpleGraph.dist_eq_zero_of_not_reachable hreach,
      SimpleGraph.dist_eq_zero_of_not_reachable hreach']
    norm_num

/-- If `i` and `i'` are adjacent, then `r ^ dist i' j` is bounded above by `r ^ (dist i j - 1)`
for `0 < r ≤ 1`. -/
lemma pow_dist_neighbor_le {ι : Type*} {G : SimpleGraph ι} {i i' j : ι}
    (hadj : G.Adj i i') {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    r ^ (G.dist i' j) ≤ r ^ ((G.dist i j : ℤ) - 1) := by
  have hdiff := abs_le.mp (abs_dist_sub_dist_le_one (j := j) hadj)
  rw [← zpow_natCast]
  exact zpow_le_zpow_right_of_le_one₀ hr0 hr1 (by omega)

end GraphDistanceLemma

section ResolventSpectralDecay

/-- Worst-case exponential decay rate
`λ(c_α) = (√((1 + c_α) / (1 - c_α)) - 1) / (√((1 + c_α) / (1 - c_α)) + 1)`
for the resolvent `(I - A)⁻¹` when the spectrum of `A` lies in `[-c_α, c_α]`. -/
noncomputable def decayRate (cα : ℝ) : ℝ :=
  (Real.sqrt ((1 + cα) / (1 - cα)) - 1) / (Real.sqrt ((1 + cα) / (1 - cα)) + 1)

lemma decayRate_def (cα : ℝ) :
    decayRate cα =
      (Real.sqrt ((1 + cα) / (1 - cα)) - 1) / (Real.sqrt ((1 + cα) / (1 - cα)) + 1) := by
  rfl

/-- Uniform Demko–Moss–Smith prefactor
`C(c_α) = max (1 / (1 - c_α)) ((1 + √((1 + c_α) / (1 - c_α))) ^ 2 / (2 * (1 + c_α)))`
for the resolvent `(I - A)⁻¹` when the spectrum of `A` lies in `[-c_α, c_α]`. -/
noncomputable def decayConst (cα : ℝ) : ℝ :=
  max (1 / (1 - cα)) ((1 + Real.sqrt ((1 + cα) / (1 - cα))) ^ 2 / (2 * (1 + cα)))

lemma decayConst_def (cα : ℝ) :
    decayConst cα =
      max (1 / (1 - cα)) ((1 + Real.sqrt ((1 + cα) / (1 - cα))) ^ 2 / (2 * (1 + cα))) := by
  rfl

lemma decayRate_nonneg {cα : ℝ} (hc0 : 0 ≤ cα) (hc1 : cα < 1) : 0 ≤ decayRate cα := by
  have hs1 : 1 ≤ Real.sqrt ((1 + cα) / (1 - cα)) :=
    Real.one_le_sqrt.mpr ((one_le_div (sub_pos.mpr hc1)).mpr (by linarith))
  rw [decayRate_def]; exact div_nonneg (by linarith) (by linarith)

lemma decayRate_pos {cα : ℝ} (hc0 : 0 < cα) (hc1 : cα < 1) : 0 < decayRate cα := by
  have hgt1 : 1 < (1 + cα) / (1 - cα) := (one_lt_div (sub_pos.mpr hc1)).mpr (by linarith)
  have hs1 : 1 < Real.sqrt ((1 + cα) / (1 - cα)) := Real.lt_sqrt_of_sq_lt (by simpa using hgt1)
  rw [decayRate_def]; exact div_pos (by linarith) (by linarith)

lemma decayRate_lt_one (cα : ℝ) : decayRate cα < 1 := by
  have hs_nonneg : 0 ≤ Real.sqrt ((1 + cα) / (1 - cα)) := Real.sqrt_nonneg _
  rw [decayRate_def, div_lt_one (by linarith)]; linarith

lemma decayConst_pos {cα : ℝ} (hc1 : cα < 1) : 0 < decayConst cα := by
  rw [decayConst_def]
  exact lt_of_lt_of_le (one_div_pos.mpr (sub_pos.mpr hc1)) (le_max_left _ _)

/-- Spectral-interval monotonicity for the Demko–Moss–Smith decay rate: if `[a, b]` is contained
in `[1 - c_α, 1 + c_α]` with `c_α < 1` and `a ≤ b`, then the interval decay rate
`(√(b / a) - 1) / (√(b / a) + 1)` is bounded above by `decayRate c_α`. -/
theorem decayRate_le_of_Icc {a b cα : ℝ} (hc1 : cα < 1) (ha : 1 - cα ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1 + cα) :
    (Real.sqrt (b / a) - 1) / (Real.sqrt (b / a) + 1) ≤ decayRate cα := by
  have h1c : 0 < 1 - cα := sub_pos.mpr hc1
  have hdiv : b / a ≤ (1 + cα) / (1 - cα) := div_le_div₀ (by linarith) hb h1c ha
  have hsqrt : Real.sqrt (b / a) ≤ Real.sqrt ((1 + cα) / (1 - cα)) := Real.sqrt_le_sqrt hdiv
  have hs1 : 0 ≤ Real.sqrt (b / a) := Real.sqrt_nonneg _
  have hs2 : 0 ≤ Real.sqrt ((1 + cα) / (1 - cα)) := Real.sqrt_nonneg _
  rw [decayRate_def, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [ha, hab]

/-- As `c_α → 1⁻`, the worst-case decay rate `decayRate c_α` converges to `1`. -/
theorem decayRate_tendsto_one :
    Filter.Tendsto decayRate (nhdsWithin 1 (Set.Iio 1)) (nhds 1) := by
  have hsub : Filter.Tendsto (fun cα : ℝ ↦ 1 - cα)
      (nhdsWithin 1 (Set.Iio 1)) (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h0 : Filter.Tendsto (fun cα : ℝ ↦ 1 - cα) (nhds (1 : ℝ)) (nhds (1 - 1)) :=
        tendsto_const_nhds.sub Filter.tendsto_id
      simpa using h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with cα hcα
      change 0 < 1 - cα
      linarith [Set.mem_Iio.mp hcα]
  have hinv : Filter.Tendsto (fun cα : ℝ ↦ (1 - cα)⁻¹)
      (nhdsWithin 1 (Set.Iio 1)) Filter.atTop :=
    tendsto_inv_nhdsGT_zero.comp hsub
  have hnum : Filter.Tendsto (fun cα : ℝ ↦ 1 + cα)
      (nhdsWithin 1 (Set.Iio 1)) (nhds 2) := by
    have h2 : Filter.Tendsto (fun cα : ℝ ↦ 1 + cα) (nhds (1 : ℝ)) (nhds (1 + 1)) :=
      tendsto_const_nhds.add Filter.tendsto_id
    simpa [show (1 : ℝ) + 1 = 2 by norm_num] using h2.mono_left nhdsWithin_le_nhds
  have hquot : Filter.Tendsto (fun cα : ℝ ↦ (1 + cα) / (1 - cα))
      (nhdsWithin 1 (Set.Iio 1)) Filter.atTop := by
    simpa only [div_eq_mul_inv] using hnum.pos_mul_atTop (by norm_num) hinv
  have hsqrt : Filter.Tendsto (fun cα : ℝ ↦ Real.sqrt ((1 + cα) / (1 - cα)))
      (nhdsWithin 1 (Set.Iio 1)) Filter.atTop :=
    Real.tendsto_sqrt_atTop.comp hquot
  have hden : Filter.Tendsto (fun cα : ℝ ↦ Real.sqrt ((1 + cα) / (1 - cα)) + 1)
      (nhdsWithin 1 (Set.Iio 1)) Filter.atTop :=
    hsqrt.atTop_add tendsto_const_nhds
  have herr : Filter.Tendsto (fun cα : ℝ ↦ 2 / (Real.sqrt ((1 + cα) / (1 - cα)) + 1))
      (nhdsWithin 1 (Set.Iio 1)) (nhds 0) :=
    tendsto_const_nhds.div_atTop hden
  have hlim : Filter.Tendsto (fun cα : ℝ ↦ 1 - 2 / (Real.sqrt ((1 + cα) / (1 - cα)) + 1))
      (nhdsWithin 1 (Set.Iio 1)) (nhds 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub herr
  refine hlim.congr fun cα ↦ ?_
  have hs_ne : Real.sqrt ((1 + cα) / (1 - cα)) + 1 ≠ 0 := by positivity
  rw [decayRate_def]
  field_simp [hs_ne]
  ring

private lemma decayRate_le_of_sq_le {cα r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1)
    (hsq : (1 - r) ^ 2 * ((1 + cα) / (1 - cα)) ≤ (1 + r) ^ 2) :
    decayRate cα ≤ r := by
  have hs_nonneg : 0 ≤ Real.sqrt ((1 + cα) / (1 - cα)) := Real.sqrt_nonneg _
  have hden_pos : 0 < 1 - r := sub_pos.mpr hr1
  by_cases hquot_nonneg : 0 ≤ (1 + cα) / (1 - cα)
  · have hmul_sq : ((1 - r) * Real.sqrt ((1 + cα) / (1 - cα))) ^ 2 ≤ (1 + r) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hquot_nonneg]
      exact hsq
    have hlin : (1 - r) * Real.sqrt ((1 + cα) / (1 - cα)) ≤ 1 + r := by
      nlinarith [mul_nonneg (le_of_lt hden_pos) hs_nonneg]
    rw [decayRate_def, div_le_iff₀ (by positivity)]
    linarith
  · push Not at hquot_nonneg
    have hs0 : Real.sqrt ((1 + cα) / (1 - cα)) = 0 :=
      Real.sqrt_eq_zero_of_nonpos (le_of_lt hquot_nonneg)
    have h0 : decayRate cα ≤ 0 := by rw [decayRate_def, hs0]; norm_num
    exact le_trans h0 hr

/-- For `c_α = 0.5`, `decayRate (1 / 2) ≤ 0.268`. -/
theorem decayRate_half_le : decayRate (1 / 2) ≤ 268 / 1000 := by
  refine decayRate_le_of_sq_le (by norm_num) (by norm_num) ?_
  norm_num

/-- For `c_α = 0.8`, `decayRate (4 / 5) = 0.5`. -/
theorem decayRate_four_fifths : decayRate (4 / 5) = 1 / 2 := by
  rw [decayRate_def]
  have hq : (1 + (4 / 5 : ℝ)) / (1 - 4 / 5) = 3 ^ 2 := by norm_num
  rw [hq, Real.sqrt_sq (by norm_num)]
  norm_num

/-- For `c_α = 0.9`, `decayRate (9 / 10) ≤ 0.627`. -/
theorem decayRate_nine_tenths_le : decayRate (9 / 10) ≤ 627 / 1000 := by
  refine decayRate_le_of_sq_le (by norm_num) (by norm_num) ?_
  norm_num

/-- For `c_α = 0.99`, `decayRate (99 / 100) ≤ 0.868`. -/
theorem decayRate_ninety_nine_hundredths_le : decayRate (99 / 100) ≤ 868 / 1000 := by
  refine decayRate_le_of_sq_le (by norm_num) (by norm_num) ?_
  norm_num

/-- If `A` is real symmetric (`Hermitian`), then so is its resolvent `K(A) = (I - A)⁻¹`. -/
theorem resolvent_isHermitian_of_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) : (resolvent A).IsHermitian := by
  rw [resolvent_def]; exact (Matrix.isHermitian_one.sub hA).inv

/-- If a real symmetric matrix `A` has eigenvalues in `[-c_α, c_α]`, then `I - A` has
eigenvalues in `[1 - c_α, 1 + c_α]`. -/
theorem eigenvalues_one_sub_mem_Icc {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {cα : ℝ}
    (hspec : ∀ k : ι, hA.eigenvalues k ∈ Set.Icc (-cα) cα) (k : ι) :
    (Matrix.isHermitian_one.sub hA).eigenvalues k ∈ Set.Icc (1 - cα) (1 + cα) := by
  let h1A := Matrix.isHermitian_one.sub hA
  let v := h1A.eigenvectorBasis k
  have hv_one : (1 - A) *ᵥ v.ofLp = h1A.eigenvalues k • v.ofLp := h1A.mulVec_eigenvectorBasis k
  have hvA : A *ᵥ v.ofLp = (1 - h1A.eigenvalues k) • v.ofLp := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_iff_eq_add] at hv_one
    ext i; have hi := congrFun hv_one i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢; linarith
  let b := hA.eigenvectorBasis
  have hex : ∃ j : ι, (b.repr v).ofLp j ≠ 0 := by
    by_contra hall; push Not at hall
    have hv0 : v = 0 := by
      rw [← b.sum_repr v]; exact Finset.sum_eq_zero fun j _ ↦ by simp [hall j]
    have hnorm := h1A.eigenvectorBasis.orthonormal.1 k
    simp [v, hv0] at hnorm
  rcases hex with ⟨j, hj⟩
  have hrepr : (b.repr (WithLp.toLp 2 (A *ᵥ v.ofLp))).ofLp j =
      (1 - h1A.eigenvalues k) * (b.repr v).ofLp j := by
    have hvec : WithLp.toLp 2 (A *ᵥ v.ofLp) = (1 - h1A.eigenvalues k) • v := by
      ext i; exact congrFun hvA i
    rw [hvec, map_smul]; rfl
  have hreprA : (b.repr (WithLp.toLp 2 (A *ᵥ v.ofLp))).ofLp j =
      hA.eigenvalues j * (b.repr v).ofLp j := by
    rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply,
      EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct]
    have hsym : ∀ u w : ι, A u w = A w u := fun u w ↦ (congrFun (congrFun hA u) w).symm
    calc
      ∑ u : ι, (A *ᵥ v.ofLp) u * (b j).ofLp u
          = ∑ w : ι, v.ofLp w * (A *ᵥ (b j).ofLp) w := by
            simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
            rw [hsym u w]; ring
      _ = hA.eigenvalues j * ∑ w : ι, v.ofLp w * (b j).ofLp w := by
            rw [hA.mulVec_eigenvectorBasis j, Finset.mul_sum]
            refine Finset.sum_congr rfl fun w _ ↦ ?_
            simp only [Pi.smul_apply, smul_eq_mul]; ring
  have heig_eq : 1 - h1A.eigenvalues k = hA.eigenvalues j :=
    mul_right_cancel₀ hj (hrepr.symm.trans hreprA)
  have hmem := hspec j; rw [Set.mem_Icc] at hmem ⊢; constructor <;> linarith

/-- If a real symmetric matrix `A` has eigenvalues in `[-c_α, c_α]` with `c_α < 1`, then
`I - A` is nonsingular. -/
theorem resolvent_isUnit_of_eigenvalues_Icc {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {cα : ℝ} (hc1 : cα < 1)
    (hspec : ∀ k : ι, hA.eigenvalues k ∈ Set.Icc (-cα) cα) : IsUnit (1 - A) := by
  let h1A := Matrix.isHermitian_one.sub hA
  refine (h1A.posDef_iff_eigenvalues_pos.mpr fun k ↦ ?_).isUnit
  have hk := (eigenvalues_one_sub_mem_Icc hA hspec k).1; linarith

/-- If `A` is real symmetric with eigenvalues in `[-c_α, c_α]` (`c_α < 1`) and off-diagonal
support contained in `G`, then `K(A)_{i,j} = 0` whenever `i` and `j` are not reachable in `G`. -/
theorem resolvent_entry_eq_zero_of_not_reachable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {cα : ℝ} (hc1 : cα < 1)
    (hspec : ∀ k : ι, hA.eigenvalues k ∈ Set.Icc (-cα) cα)
    {G : SimpleGraph ι} (hsupp : ∀ u v : ι, u ≠ v → ¬G.Adj u v → A u v = 0)
    {i j : ι} (hreach : ¬G.Reachable i j) : resolvent A i j = 0 := by
  rw [resolvent_def]
  exact (Matrix.isHermitian_one.sub hA).inv_entry_eq_zero_of_not_reachable (sub_pos.mpr hc1)
    (eigenvalues_one_sub_mem_Icc hA hspec)
    (fun u v huv hnadj ↦ by simp [Matrix.sub_apply, huv, hsupp u v huv hnadj]) hreach

/-- **Demko–Moss–Smith spectral interval decay**: if `A` is real symmetric with eigenvalues in
`[-c_α, c_α]` (`c_α < 1`) and off-diagonal support contained in `G`, then for every
reachable pair `(i, j)`, `|K(A)_{i,j}| ≤ decayConst c_α * (decayRate c_α) ^ (G.dist i j)`. -/
theorem abs_resolvent_entry_le_decay {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {cα : ℝ} (hc1 : cα < 1)
    (hspec : ∀ k : ι, hA.eigenvalues k ∈ Set.Icc (-cα) cα)
    {G : SimpleGraph ι} (hsupp : ∀ u v : ι, u ≠ v → ¬G.Adj u v → A u v = 0)
    {i j : ι} (hreach : G.Reachable i j) :
    |resolvent A i j| ≤ decayConst cα * (decayRate cα) ^ (G.dist i j) := by
  rw [resolvent_def, decayConst_def, decayRate_def]
  exact (Matrix.isHermitian_one.sub hA).abs_inv_entry_le_decay (sub_pos.mpr hc1)
    (eigenvalues_one_sub_mem_Icc hA hspec)
    (fun u v huv hnadj ↦ by simp [Matrix.sub_apply, huv, hsupp u v huv hnadj]) hreach

/-- Neighbor exponential decay bound for `K(A)_{u,j}` when `u` is adjacent to `i` and `j` is
reachable from `i`. -/
theorem neighbor_resolvent_entry_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph ι} {A : Matrix ι ι ℝ} {cα : ℝ} (hc0 : 0 < cα) (hc1 : cα < 1)
    (hA_herm : A.IsHermitian)
    (hA_spec : ∀ k : ι, hA_herm.eigenvalues k ∈ Set.Icc (-cα) cα)
    (hA_supp : ∀ u v : ι, u ≠ v → ¬G.Adj u v → A u v = 0)
    {i u j : ι} (hadj : G.Adj u i) (hreach : G.Reachable i j) :
    |resolvent A u j| ≤ decayConst cα * (decayRate cα) ^ ((G.dist i j : ℤ) - 1) := by
  have hur : G.Reachable u j := (SimpleGraph.Adj.reachable hadj).trans hreach
  calc
    |resolvent A u j| ≤ decayConst cα * (decayRate cα) ^ (G.dist u j) :=
      abs_resolvent_entry_le_decay hA_herm hc1 hA_spec hA_supp hur
    _ ≤ decayConst cα * (decayRate cα) ^ ((G.dist i j : ℤ) - 1) :=
      mul_le_mul_of_nonneg_left
        (pow_dist_neighbor_le hadj.symm (decayRate_pos hc0 hc1) (le_of_lt (decayRate_lt_one cα)))
        (le_of_lt (decayConst_pos hc1))

/-- Scaling a real symmetric (`Hermitian`) matrix produces a Hermitian matrix. -/
lemma scaledLayerMatrix_isHermitian {ι : Type*} (α : ℝ) {Atilde : Matrix ι ι ℝ}
    (hAtilde : Atilde.IsHermitian) :
    (scaledLayerMatrix α Atilde).IsHermitian := by
  ext i j
  have hij : Atilde j i = Atilde i j := congrFun (congrFun hAtilde i) j
  simp only [Matrix.conjTranspose_apply, star_trivial, scaledLayerMatrix_apply, hij]

/-- If `Atilde` is real symmetric with `|λ_k(Atilde)| ≤ ρ_max` (`0 < ρ_max`) and
`α = dampingParam c_α ρ_max` (`0 ≤ c_α`), then every eigenvalue of `scaledLayerMatrix α Atilde`
lies in `[-c_α, c_α]`. -/
theorem scaledLayerMatrix_eigenvalues_mem_Icc {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Atilde : Matrix ι ι ℝ} (hAtilde : Atilde.IsHermitian) {cα ρmax : ℝ}
    (hc0 : 0 ≤ cα) (hρ : 0 < ρmax) (hspec : ∀ k : ι, |hAtilde.eigenvalues k| ≤ ρmax) (k : ι) :
    (scaledLayerMatrix_isHermitian (dampingParam cα ρmax) hAtilde).eigenvalues k ∈
      Set.Icc (-cα) cα := by
  let α : ℝ := dampingParam cα ρmax
  let hA := scaledLayerMatrix_isHermitian α hAtilde
  let v := hA.eigenvectorBasis k
  have hvA : scaledLayerMatrix α Atilde *ᵥ v.ofLp = hA.eigenvalues k • v.ofLp :=
    hA.mulVec_eigenvectorBasis k
  let b := hAtilde.eigenvectorBasis
  have hex : ∃ j : ι, (b.repr v).ofLp j ≠ 0 := by
    by_contra hall; push Not at hall
    have hv0 : v = 0 := by
      rw [← b.sum_repr v]; exact Finset.sum_eq_zero fun j _ ↦ by simp [hall j]
    have hnorm := hA.eigenvectorBasis.orthonormal.1 k
    simp [v, hv0] at hnorm
  rcases hex with ⟨j, hj⟩
  have hrepr : (b.repr (WithLp.toLp 2 (scaledLayerMatrix α Atilde *ᵥ v.ofLp))).ofLp j =
      hA.eigenvalues k * (b.repr v).ofLp j := by
    have hvec : WithLp.toLp 2 (scaledLayerMatrix α Atilde *ᵥ v.ofLp) =
        hA.eigenvalues k • v := by
      ext i; exact congrFun hvA i
    rw [hvec, map_smul]; rfl
  have hreprAtilde :
      (b.repr (WithLp.toLp 2 (scaledLayerMatrix α Atilde *ᵥ v.ofLp))).ofLp j =
        (α * hAtilde.eigenvalues j) * (b.repr v).ofLp j := by
    rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply,
      EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct]
    have hsym : ∀ u w : ι, Atilde u w = Atilde w u :=
      fun u w ↦ (congrFun (congrFun hAtilde u) w).symm
    calc
      ∑ u : ι, (scaledLayerMatrix α Atilde *ᵥ v.ofLp) u * (b j).ofLp u
          = α * ∑ w : ι, v.ofLp w * (Atilde *ᵥ (b j).ofLp) w := by
            simp only [Matrix.mulVec, dotProduct, scaledLayerMatrix_apply,
              Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
            rw [hsym u w]; ring
      _ = (α * hAtilde.eigenvalues j) * ∑ w : ι, v.ofLp w * (b j).ofLp w := by
            rw [hAtilde.mulVec_eigenvectorBasis j, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun w _ ↦ ?_
            simp only [Pi.smul_apply, smul_eq_mul]; ring
  have heig_eq : hA.eigenvalues k = α * hAtilde.eigenvalues j :=
    mul_right_cancel₀ hj (hrepr.symm.trans hreprAtilde)
  have hα_nonneg : 0 ≤ α := by
    dsimp [α]; rw [dampingParam_def]; exact div_nonneg hc0 (le_of_lt hρ)
  have hle : |hA.eigenvalues k| ≤ cα := by
    rw [heig_eq, abs_mul, abs_of_nonneg hα_nonneg]
    calc
      α * |hAtilde.eigenvalues j| ≤ α * ρmax := mul_le_mul_of_nonneg_left (hspec j) hα_nonneg
      _ = cα := by simp [α, dampingParam_def, div_mul_cancel₀ _ (ne_of_gt hρ)]
  exact abs_le.mp hle

/-- Spectral radius `ρ(Ã) = max_k |λ_k(Ã)|` of a real symmetric matrix on a nonempty finite
index type `ι`. -/
noncomputable def symmSpectralRadius {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {Atilde : Matrix ι ι ℝ} (hAtilde : Atilde.IsHermitian) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun k : ι ↦ |hAtilde.eigenvalues k|

lemma symmSpectralRadius_def {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {Atilde : Matrix ι ι ℝ} (hAtilde : Atilde.IsHermitian) :
    symmSpectralRadius hAtilde =
      Finset.univ.sup' Finset.univ_nonempty fun k : ι ↦ |hAtilde.eigenvalues k| := by
  rfl

/-- Maximum spectral radius `max_{ℓ = 1, …, L} ρ(Ã_ℓ)` across a nonempty family of `L` real
symmetric layer adjacency matrices. -/
noncomputable def maxLayerSpectralRadius {L : ℕ} [NeZero L]
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {Atilde : Fin L → Matrix ι ι ℝ} (hAtilde : ∀ ℓ : Fin L, (Atilde ℓ).IsHermitian) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun ℓ : Fin L ↦ symmSpectralRadius (hAtilde ℓ)

lemma maxLayerSpectralRadius_def {L : ℕ} [NeZero L]
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {Atilde : Fin L → Matrix ι ι ℝ} (hAtilde : ∀ ℓ : Fin L, (Atilde ℓ).IsHermitian) :
    maxLayerSpectralRadius hAtilde =
      Finset.univ.sup' Finset.univ_nonempty fun ℓ : Fin L ↦ symmSpectralRadius (hAtilde ℓ) := by
  rfl

/-- Choosing `α = c_α / max_{ℓ = 1, …, L} ρ(Ã_ℓ)` places all eigenvalues of every scaled layer
matrix `A_ℓ = α Ã_ℓ` inside `[-c_α, c_α]` whenever `max_ℓ ρ(Ã_ℓ) > 0` and `0 ≤ c_α`. -/
theorem scaledLayerMatrix_maxLayerSpectralRadius_eigenvalues_mem_Icc
    {L : ℕ} [NeZero L] {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {Atilde : Fin L → Matrix ι ι ℝ} (hAtilde : ∀ ℓ : Fin L, (Atilde ℓ).IsHermitian)
    {cα : ℝ} (hc0 : 0 ≤ cα) (hρ : 0 < maxLayerSpectralRadius hAtilde) (ℓ : Fin L) (k : ι) :
    (scaledLayerMatrix_isHermitian (dampingParam cα (maxLayerSpectralRadius hAtilde))
      (hAtilde ℓ)).eigenvalues k ∈ Set.Icc (-cα) cα := by
  refine scaledLayerMatrix_eigenvalues_mem_Icc (hAtilde ℓ) hc0 hρ (fun j ↦ ?_) k
  have h1 : |(hAtilde ℓ).eigenvalues j| ≤ symmSpectralRadius (hAtilde ℓ) :=
    Finset.le_sup' (fun i : ι ↦ |(hAtilde ℓ).eigenvalues i|) (Finset.mem_univ j)
  have h2 : symmSpectralRadius (hAtilde ℓ) ≤ maxLayerSpectralRadius hAtilde :=
    Finset.le_sup' (fun m : Fin L ↦ symmSpectralRadius (hAtilde m)) (Finset.mem_univ ℓ)
  exact le_trans h1 h2

private lemma resolvent_mulVec_eigenvector {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {cα : ℝ} (hc1 : cα < 1)
    (hspec : ∀ k : ι, hA.eigenvalues k ∈ Set.Icc (-cα) cα) (k : ι) :
    resolvent A *ᵥ ((Matrix.isHermitian_one.sub hA).eigenvectorBasis k).ofLp =
      ((Matrix.isHermitian_one.sub hA).eigenvalues k)⁻¹ •
        ((Matrix.isHermitian_one.sub hA).eigenvectorBasis k).ofLp := by
  have ha : 0 < 1 - cα := sub_pos.mpr hc1
  let h1A := Matrix.isHermitian_one.sub hA
  let b := h1A.eigenvectorBasis
  have hdet : IsUnit (1 - A).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (resolvent_isUnit_of_eigenvalues_Icc hA hc1 hspec)
  have hinv_mul : resolvent A * (1 - A) = 1 := by
    rw [resolvent_def]; exact Matrix.nonsing_inv_mul _ hdet
  have hk_ne : h1A.eigenvalues k ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le ha (eigenvalues_one_sub_mem_Icc hA hspec k).1)
  have h2 : (1 - A) *ᵥ ((h1A.eigenvalues k)⁻¹ • (b k).ofLp) = (b k).ofLp := by
    rw [Matrix.mulVec_smul, h1A.mulVec_eigenvectorBasis k, smul_smul,
      inv_mul_cancel₀ hk_ne, one_smul]
  calc
    resolvent A *ᵥ (b k).ofLp
        = (resolvent A * (1 - A)) *ᵥ ((h1A.eigenvalues k)⁻¹ • (b k).ofLp) := by
          rw [← Matrix.mulVec_mulVec, h2]
    _ = (h1A.eigenvalues k)⁻¹ • (b k).ofLp := by rw [hinv_mul, Matrix.one_mulVec]

private lemma norm_sq_eq_sum_repr_sq {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) (z : EuclideanSpace ℝ ι) :
    ‖z‖ ^ 2 = ∑ k : ι, (b.repr z).ofLp k ^ 2 := by
  have h := b.repr.norm_map z
  rw [EuclideanSpace.norm_eq] at h
  have hsq := congrArg (fun r : ℝ ↦ r ^ 2) h
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsq
  rw [← hsq]
  refine Finset.sum_congr rfl fun k _ ↦ by rw [Real.norm_eq_abs, sq_abs]

private lemma repr_sum_smul_coeff {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) (c : ι → ℝ) (k : ι) :
    (b.repr (∑ j : ι, c j • b j)).ofLp k = c k := by
  rw [OrthonormalBasis.repr_apply_apply, inner_sum,
    Finset.sum_eq_single k
      (fun j _ hj ↦ by rw [inner_smul_right, b.orthonormal.2 hj.symm, mul_zero])
      (fun hk ↦ absurd (Finset.mem_univ k) hk),
    inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 k, one_pow, mul_one]

/-- Every entry of `K(A) - I` is bounded in absolute value by the corresponding entry of `K(A)`
when `A` is symmetric with eigenvalues in `[-c_α, c_α]` (`c_α < 1`). -/
theorem abs_resolvent_sub_one_entry_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {cα : ℝ} (hc1 : cα < 1)
    (hspec : ∀ k : ι, hA.eigenvalues k ∈ Set.Icc (-cα) cα) (u j : ι) :
    |(resolvent A - 1) u j| ≤ |resolvent A u j| := by
  by_cases huj : u = j
  · subst huj
    let h1A := Matrix.isHermitian_one.sub hA
    let b := h1A.eigenvectorBasis
    let e : EuclideanSpace ℝ ι := WithLp.toLp 2 (basisVec u)
    let y : EuclideanSpace ℝ ι := WithLp.toLp 2 (resolvent A *ᵥ basisVec u)
    have he_repr : basisVec u = ∑ k : ι, (b.repr e).ofLp k • (b k).ofLp := by
      simpa [e] using congrArg WithLp.ofLp (b.sum_repr e).symm
    have hy_repr : y = ∑ k : ι, ((h1A.eigenvalues k)⁻¹ * (b.repr e).ofLp k) • b k := by
      ext i
      have hmul : resolvent A *ᵥ basisVec u =
          ∑ k : ι, ((h1A.eigenvalues k)⁻¹ * (b.repr e).ofLp k) • (b k).ofLp := by
        conv_lhs => rw [he_repr]
        rw [Matrix.mulVec_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Matrix.mulVec_smul, resolvent_mulVec_eigenvector hA hc1 hspec k, smul_smul, mul_comm]
      simpa [y] using congrFun hmul i
    have hy_coeff : ∀ k : ι, (b.repr y).ofLp k = (h1A.eigenvalues k)⁻¹ * (b.repr e).ofLp k :=
      fun k ↦ by rw [hy_repr]; exact repr_sum_smul_coeff b _ k
    have hinner_eq : inner ℝ e y = resolvent A u u := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct, e, y]
      have hcol : ∀ i : ι, (resolvent A *ᵥ basisVec u) i * basisVec u i =
          if i = u then resolvent A u u else 0 := by
        intro i
        by_cases hiu : i = u
        · subst hiu
          simp [Matrix.mulVec, dotProduct, basisVec_apply]
        · simp [basisVec_apply, hiu]
      simp_rw [hcol, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hinner_spec : inner ℝ e y = ∑ k : ι, (h1A.eigenvalues k)⁻¹ * (b.repr e).ofLp k ^ 2 := by
      have hmap : inner ℝ (b.repr e) (b.repr y) = inner ℝ e y := b.repr.inner_map_map e y
      rw [← hmap, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hy_coeff k]; ring
    have he_norm : ‖e‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      simp [e, basisVec_apply]
    have hge_half : (1 / 2 : ℝ) ≤ resolvent A u u := by
      rw [← hinner_eq, hinner_spec]
      have hsum_ge : ∑ k : ι, (1 / 2 : ℝ) * (b.repr e).ofLp k ^ 2 ≤
          ∑ k : ι, (h1A.eigenvalues k)⁻¹ * (b.repr e).ofLp k ^ 2 := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hk_mem := eigenvalues_one_sub_mem_Icc hA hspec k
        have hk_pos : 0 < h1A.eigenvalues k := lt_of_lt_of_le (sub_pos.mpr hc1) hk_mem.1
        have hk_lt2 : h1A.eigenvalues k ≤ 2 := by linarith [hk_mem.2]
        have hinv_ge : (1 / 2 : ℝ) ≤ (h1A.eigenvalues k)⁻¹ := by
          rw [one_div]; exact inv_anti₀ hk_pos hk_lt2
        exact mul_le_mul_of_nonneg_right hinv_ge (sq_nonneg _)
      have hnorm_sum : ∑ k : ι, (b.repr e).ofLp k ^ 2 = 1 := by
        rw [← norm_sq_eq_sum_repr_sq b e, he_norm]
      rw [← Finset.mul_sum, hnorm_sum, mul_one] at hsum_ge
      exact hsum_ge
    simp only [Matrix.sub_apply, Matrix.one_apply_eq]
    rw [abs_of_nonneg (by linarith : 0 ≤ resolvent A u u), abs_le]
    constructor <;> linarith
  · simp [Matrix.sub_apply, huj]

end ResolventSpectralDecay

section EuclideanNormAndSpectralBounds

/-- Euclidean `ℓ₂` vector norm `‖v‖₂ = √(∑ i, v i ^ 2)`. -/
noncomputable def euclidNorm {ι : Type*} [Fintype ι] (v : ι → ℝ) : ℝ :=
  Real.sqrt (∑ i : ι, v i ^ 2)

lemma euclidNorm_def {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    euclidNorm v = Real.sqrt (∑ i : ι, v i ^ 2) := by rfl

lemma euclidNorm_nonneg {ι : Type*} [Fintype ι] (v : ι → ℝ) : 0 ≤ euclidNorm v :=
  Real.sqrt_nonneg _

@[simp]
lemma euclidNorm_zero {ι : Type*} [Fintype ι] : euclidNorm (0 : ι → ℝ) = 0 := by
  simp [euclidNorm_def]

lemma euclidNorm_smul {ι : Type*} [Fintype ι] (c : ℝ) (v : ι → ℝ) :
    euclidNorm (c • v) = |c| * euclidNorm v := by
  rw [euclidNorm_def, euclidNorm_def]
  have hsum : ∑ i : ι, (c • v) i ^ 2 = c ^ 2 * ∑ i : ι, v i ^ 2 := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
  rw [hsum, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

lemma euclidNorm_fin2 (w : Fin 2 → ℝ) :
    euclidNorm w = Real.sqrt (w 0 ^ 2 + w 1 ^ 2) := by
  rw [euclidNorm_def, Fin.sum_univ_two]

lemma euclidNorm_add_le {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    euclidNorm (u + v) ≤ euclidNorm u + euclidNorm v := by
  have hu := euclidNorm_nonneg u; have hv := euclidNorm_nonneg v
  rw [euclidNorm_def]; refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hsq_u : euclidNorm u ^ 2 = ∑ i : ι, u i ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hsq_v : euclidNorm v ^ 2 = ∑ i : ι, v i ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hcs : (∑ i : ι, u i * v i) ^ 2 ≤ (euclidNorm u * euclidNorm v) ^ 2 := by
    rw [mul_pow, hsq_u, hsq_v]; exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  have hprod : ∑ i : ι, u i * v i ≤ euclidNorm u * euclidNorm v := by nlinarith [mul_nonneg hu hv]
  have hexp : ∑ i : ι, (u + v) i ^ 2 =
      ∑ i : ι, u i ^ 2 + 2 * ∑ i : ι, u i * v i + ∑ i : ι, v i ^ 2 := by
    have hterm : ∀ i : ι, (u + v) i ^ 2 = u i ^ 2 + 2 * (u i * v i) + v i ^ 2 := fun i ↦ by
      simp only [Pi.add_apply]; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.mul_sum]
  nlinarith

lemma abs_apply_le_euclidNorm {ι : Type*} [Fintype ι] (v : ι → ℝ) (i : ι) :
    |v i| ≤ euclidNorm v := by
  rw [euclidNorm_def, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))

/-- Operator norm bound `‖K(A) v‖₂ ≤ (1 / (1 - c_α)) ‖v‖₂` when `A` is symmetric with
eigenvalues in `[-c_α, c_α]` (`c_α < 1`). -/
theorem resolvent_mulVec_euclidNorm_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {cα : ℝ} (hc1 : cα < 1)
    (hspec : ∀ k : ι, hA.eigenvalues k ∈ Set.Icc (-cα) cα) (v : ι → ℝ) :
    euclidNorm (resolvent A *ᵥ v) ≤ (1 / (1 - cα)) * euclidNorm v := by
  have ha : 0 < 1 - cα := sub_pos.mpr hc1
  let h1A := Matrix.isHermitian_one.sub hA
  let b := h1A.eigenvectorBasis
  let x : EuclideanSpace ℝ ι := WithLp.toLp 2 v
  have hx_repr : v = ∑ k : ι, (b.repr x).ofLp k • (b k).ofLp := by
    simpa [x] using congrArg WithLp.ofLp (b.sum_repr x).symm
  let y : EuclideanSpace ℝ ι := WithLp.toLp 2 (resolvent A *ᵥ v)
  have hy_repr : y = ∑ k : ι, ((h1A.eigenvalues k)⁻¹ * (b.repr x).ofLp k) • b k := by
    ext i
    have hmul : resolvent A *ᵥ v =
        ∑ k : ι, ((h1A.eigenvalues k)⁻¹ * (b.repr x).ofLp k) • (b k).ofLp := by
      conv_lhs => rw [hx_repr]
      rw [Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.mulVec_smul, resolvent_mulVec_eigenvector hA hc1 hspec k, smul_smul, mul_comm]
    simpa [y] using congrFun hmul i
  have hy_coeff : ∀ k : ι, (b.repr y).ofLp k = (h1A.eigenvalues k)⁻¹ * (b.repr x).ofLp k :=
    fun k ↦ by rw [hy_repr]; exact repr_sum_smul_coeff b _ k
  have hy_sq : ‖y‖ ^ 2 = ∑ k : ι, ((h1A.eigenvalues k)⁻¹ * (b.repr x).ofLp k) ^ 2 := by
    rw [norm_sq_eq_sum_repr_sq b y]
    refine Finset.sum_congr rfl fun k _ ↦ by rw [hy_coeff k]
  have hsum_le : ∑ k : ι, ((h1A.eigenvalues k)⁻¹ * (b.repr x).ofLp k) ^ 2 ≤
      ((1 / (1 - cα)) * ‖x‖) ^ 2 := by
    rw [mul_pow, norm_sq_eq_sum_repr_sq b x, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [mul_pow]
    have hk_ge : 1 - cα ≤ h1A.eigenvalues k := (eigenvalues_one_sub_mem_Icc hA hspec k).1
    have hk_inv : (h1A.eigenvalues k)⁻¹ ≤ 1 / (1 - cα) := by rw [one_div]; exact inv_anti₀ ha hk_ge
    have hk_nonneg : 0 ≤ (h1A.eigenvalues k)⁻¹ := inv_nonneg.mpr (le_trans (le_of_lt ha) hk_ge)
    have hsq_le : (h1A.eigenvalues k)⁻¹ ^ 2 ≤ (1 / (1 - cα)) ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right hsq_le (sq_nonneg _)
  have hx_norm : euclidNorm v = ‖x‖ := by rw [euclidNorm_def, EuclideanSpace.norm_eq]; simp [x]
  have hy_norm : euclidNorm (resolvent A *ᵥ v) = ‖y‖ := by
    rw [euclidNorm_def, EuclideanSpace.norm_eq]; simp [y]
  rw [hy_norm, hx_norm]
  have hrhs : 0 ≤ (1 / (1 - cα)) * ‖x‖ := by positivity
  nlinarith [norm_nonneg y, hy_sq]

private lemma mulVec_euclidNorm_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {cα : ℝ} (hc0 : 0 ≤ cα)
    (hspec : ∀ k : ι, hA.eigenvalues k ∈ Set.Icc (-cα) cα) (v : ι → ℝ) :
    euclidNorm (A *ᵥ v) ≤ cα * euclidNorm v := by
  let b := hA.eigenvectorBasis
  let x : EuclideanSpace ℝ ι := WithLp.toLp 2 v
  have hx_repr : v = ∑ k : ι, (b.repr x).ofLp k • (b k).ofLp := by
    simpa [x] using congrArg WithLp.ofLp (b.sum_repr x).symm
  let y : EuclideanSpace ℝ ι := WithLp.toLp 2 (A *ᵥ v)
  have hy_repr : y = ∑ k : ι, (hA.eigenvalues k * (b.repr x).ofLp k) • b k := by
    ext i
    have hmul : A *ᵥ v = ∑ k : ι, (hA.eigenvalues k * (b.repr x).ofLp k) • (b k).ofLp := by
      conv_lhs => rw [hx_repr]
      rw [Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.mulVec_smul, hA.mulVec_eigenvectorBasis k, smul_smul, mul_comm]
    simpa [y] using congrFun hmul i
  have hy_coeff : ∀ k : ι, (b.repr y).ofLp k = hA.eigenvalues k * (b.repr x).ofLp k :=
    fun k ↦ by rw [hy_repr]; exact repr_sum_smul_coeff b _ k
  have hy_sq : ‖y‖ ^ 2 = ∑ k : ι, (hA.eigenvalues k * (b.repr x).ofLp k) ^ 2 := by
    rw [norm_sq_eq_sum_repr_sq b y]
    refine Finset.sum_congr rfl fun k _ ↦ by rw [hy_coeff k]
  have hsum_le : ∑ k : ι, (hA.eigenvalues k * (b.repr x).ofLp k) ^ 2 ≤ (cα * ‖x‖) ^ 2 := by
    rw [mul_pow, norm_sq_eq_sum_repr_sq b x, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [mul_pow]
    have hmem := hspec k
    rw [Set.mem_Icc] at hmem
    have hsq_le : hA.eigenvalues k ^ 2 ≤ cα ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right hsq_le (sq_nonneg _)
  have hx_norm : euclidNorm v = ‖x‖ := by rw [euclidNorm_def, EuclideanSpace.norm_eq]; simp [x]
  have hy_norm : euclidNorm (A *ᵥ v) = ‖y‖ := by
    rw [euclidNorm_def, EuclideanSpace.norm_eq]; simp [y]
  rw [hy_norm, hx_norm]
  have hrhs : 0 ≤ cα * ‖x‖ := mul_nonneg hc0 (norm_nonneg x)
  nlinarith [norm_nonneg y, hy_sq]

/-- Euclidean norm bound `‖A ^ n v‖₂ ≤ c_α ^ n ‖v‖₂` for a symmetric matrix `A` with eigenvalues
in `[-c_α, c_α]`. -/
theorem pow_mulVec_euclidNorm_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {cα : ℝ} (hc0 : 0 ≤ cα)
    (hspec : ∀ k : ι, hA.eigenvalues k ∈ Set.Icc (-cα) cα) (n : ℕ) (v : ι → ℝ) :
    euclidNorm ((A ^ n) *ᵥ v) ≤ cα ^ n * euclidNorm v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    calc
      euclidNorm (A *ᵥ ((A ^ n) *ᵥ v)) ≤ cα * euclidNorm ((A ^ n) *ᵥ v) :=
        mulVec_euclidNorm_le hA hc0 hspec _
      _ ≤ cα * (cα ^ n * euclidNorm v) := mul_le_mul_of_nonneg_left ih hc0
      _ = cα ^ (n + 1) * euclidNorm v := by rw [pow_succ', mul_assoc]

private lemma one_sub_mul_sum_range_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (N : ℕ) :
    (1 - A) * (∑ k ∈ Finset.range N, A ^ k) = 1 - A ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, pow_succ']
    abel

private lemma tendsto_neumann_partialSum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {cα : ℝ} (hc0 : 0 ≤ cα) (hc1 : cα < 1)
    (hspec : ∀ k : ι, hA.eigenvalues k ∈ Set.Icc (-cα) cα) (u w : ι) :
    Filter.Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (A ^ k) u w)
      Filter.atTop (nhds (resolvent A u w)) := by
  have ha : 0 < 1 - cα := sub_pos.mpr hc1
  have hunit := resolvent_isUnit_of_eigenvalues_Icc hA hc1 hspec
  have hinv_mul : resolvent A * (1 - A) = 1 := by
    rw [resolvent_def]
    exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
  have hpart : ∀ N : ℕ,
      ∑ k ∈ Finset.range N, (A ^ k) u w = resolvent A u w - (resolvent A * A ^ N) u w := by
    intro N
    have hmat : ∑ k ∈ Finset.range N, A ^ k = resolvent A - resolvent A * A ^ N := by
      calc
        ∑ k ∈ Finset.range N, A ^ k
            = (resolvent A * (1 - A)) * ∑ k ∈ Finset.range N, A ^ k := by rw [hinv_mul, one_mul]
        _ = resolvent A * ((1 - A) * ∑ k ∈ Finset.range N, A ^ k) := by rw [mul_assoc]
        _ = resolvent A * (1 - A ^ N) := by rw [one_sub_mul_sum_range_pow]
        _ = resolvent A - resolvent A * A ^ N := by rw [mul_sub, mul_one]
    have hent := congrFun (congrFun hmat u) w
    simpa only [Matrix.sum_apply, Matrix.sub_apply] using hent
  have hrem_bound : ∀ N : ℕ, |(resolvent A * A ^ N) u w| ≤ (1 / (1 - cα)) * cα ^ N := by
    intro N
    have hent_eq : (resolvent A * A ^ N) u w = (resolvent A *ᵥ ((A ^ N) *ᵥ basisVec w)) u := by
      rw [Matrix.mulVec_mulVec]
      simp [Matrix.mulVec, dotProduct, basisVec_apply]
    have hbasis_norm : euclidNorm (basisVec w) = 1 := by
      rw [euclidNorm_def]; simp [basisVec_apply]
    calc
      |(resolvent A * A ^ N) u w|
          = |(resolvent A *ᵥ ((A ^ N) *ᵥ basisVec w)) u| := by rw [hent_eq]
      _ ≤ euclidNorm (resolvent A *ᵥ ((A ^ N) *ᵥ basisVec w)) :=
          abs_apply_le_euclidNorm _ u
      _ ≤ (1 / (1 - cα)) * euclidNorm ((A ^ N) *ᵥ basisVec w) :=
          resolvent_mulVec_euclidNorm_le hA hc1 hspec _
      _ ≤ (1 / (1 - cα)) * (cα ^ N * euclidNorm (basisVec w)) :=
          mul_le_mul_of_nonneg_left (pow_mulVec_euclidNorm_le hA hc0 hspec N _) (by positivity)
      _ = (1 / (1 - cα)) * cα ^ N := by rw [hbasis_norm, mul_one]
  have hlim_pow : Filter.Tendsto (fun N : ℕ ↦ (1 / (1 - cα)) * cα ^ N) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).const_mul (1 / (1 - cα))
  have hlim_rem : Filter.Tendsto (fun N : ℕ ↦ (resolvent A * A ^ N) u w) Filter.atTop (nhds 0) :=
    squeeze_zero_norm (fun N ↦ by simpa [Real.norm_eq_abs] using hrem_bound N) hlim_pow
  simp_rw [hpart]
  simpa only [sub_zero] using tendsto_const_nhds.sub hlim_rem

private lemma pow_entry_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hnonneg : ∀ u w : ι, 0 ≤ A u w) (k : ℕ) (u w : ι) :
    0 ≤ (A ^ k) u w := by
  induction k generalizing u w with
  | zero =>
    simp only [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (ih u m) (hnonneg m w)

private lemma pow_entry_le_pow_entry {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A Afull : Matrix ι ι ℝ} (hnonneg : ∀ u w : ι, 0 ≤ A u w)
    (hle : ∀ u w : ι, A u w ≤ Afull u w) (k : ℕ) (u w : ι) :
    (A ^ k) u w ≤ (Afull ^ k) u w := by
  induction k generalizing u w with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    exact Finset.sum_le_sum fun m _ ↦
      mul_le_mul (ih u m) (hle m w) (hnonneg m w)
        (le_trans (pow_entry_nonneg hnonneg k u m) (ih u m))

/-- Entry `(i, j)` of the `p`-th power of a scaled simple-graph adjacency matrix `α Ã` equals
`α ^ p` times the number of walks of length `p` from `i` to `j` in `G`. -/
theorem scaledLayerMatrix_adjMatrix_pow_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGraph ι) [DecidableRel G.Adj] (α : ℝ) (p : ℕ) (i j : ι) :
    ((scaledLayerMatrix α (G.adjMatrix ℝ)) ^ p) i j =
      α ^ p * (Fintype.card { w : G.Walk i j | w.length = p } : ℝ) := by
  rw [scaledLayerMatrix_def, smul_pow, Matrix.smul_apply, smul_eq_mul,
    SimpleGraph.adjMatrix_pow_apply_eq_card_walk]

private lemma summable_pow_entry_of_eigenvalues_Icc {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {cα : ℝ} (hc0 : 0 ≤ cα) (hc1 : cα < 1)
    (hspec : ∀ k : ι, hA.eigenvalues k ∈ Set.Icc (-cα) cα) (u w : ι) :
    Summable (fun p : ℕ ↦ (A ^ p) u w) := by
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one hc0 hc1) fun p ↦ ?_
  rw [Real.norm_eq_abs]
  have hent_eq : (A ^ p) u w = ((A ^ p) *ᵥ basisVec w) u := by
    simp [Matrix.mulVec, dotProduct, basisVec_apply]
  have hbasis_norm : euclidNorm (basisVec w) = 1 := by
    rw [euclidNorm_def]; simp [basisVec_apply]
  calc
    |(A ^ p) u w| = |((A ^ p) *ᵥ basisVec w) u| := by rw [hent_eq]
    _ ≤ euclidNorm ((A ^ p) *ᵥ basisVec w) := abs_apply_le_euclidNorm _ u
    _ ≤ cα ^ p * euclidNorm (basisVec w) := pow_mulVec_euclidNorm_le hA hc0 hspec p _
    _ = cα ^ p := by rw [hbasis_norm, mul_one]

/-- Spectral Neumann-series expansion `K(A) = (I - A)⁻¹ = ∑' p : ℕ, A ^ p` for any real symmetric
matrix `A` whose eigenvalues lie in `[-c_α, c_α]` (`0 ≤ c_α < 1`). -/
theorem resolvent_eq_tsum_pow_of_eigenvalues_Icc {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {cα : ℝ} (hc0 : 0 ≤ cα) (hc1 : cα < 1)
    (hspec : ∀ k : ι, hA.eigenvalues k ∈ Set.Icc (-cα) cα) :
    resolvent A = ∑' p : ℕ, A ^ p := by
  have hhas : HasSum (fun p : ℕ ↦ fun u w : ι ↦ (A ^ p) u w)
      (fun u w : ι ↦ resolvent A u w) :=
    Pi.hasSum.mpr fun u ↦ Pi.hasSum.mpr fun w ↦
      ((summable_pow_entry_of_eigenvalues_Icc hA hc0 hc1 hspec u w).hasSum_iff_tendsto_nat).mpr
        (tendsto_neumann_partialSum hA hc0 hc1 hspec u w)
  have hmat : HasSum (fun p : ℕ ↦ A ^ p) (resolvent A) := hhas
  exact hmat.tsum_eq.symm

/-- Spectral walk-sum expansion `x = ∑' p : ℕ, A ^ p *ᵥ 1` of single-layer Katz centrality for any
real symmetric matrix `A` whose eigenvalues lie in `[-c_α, c_α]` (`0 ≤ c_α < 1`). -/
theorem katzCentrality_eq_tsum_mulVec_of_eigenvalues_Icc {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {cα : ℝ} (hc0 : 0 ≤ cα) (hc1 : cα < 1)
    (hspec : ∀ k : ι, hA.eigenvalues k ∈ Set.Icc (-cα) cα) :
    katzCentrality A = ∑' p : ℕ, (A ^ p) *ᵥ 1 := by
  have hhas_vec : HasSum (fun p : ℕ ↦ (A ^ p) *ᵥ (1 : ι → ℝ)) (katzCentrality A) := by
    refine Pi.hasSum.mpr fun u ↦ ?_
    have hterm : (fun p : ℕ ↦ ((A ^ p) *ᵥ (1 : ι → ℝ)) u) =
        fun p : ℕ ↦ ∑ w : ι, (A ^ p) u w := by
      ext p; simp [Matrix.mulVec, dotProduct]
    have hgoal : katzCentrality A u = ∑ w : ι, resolvent A u w := by
      simp [katzCentrality_def, Matrix.mulVec, dotProduct]
    rw [hterm, hgoal]
    refine hasSum_sum fun w _ ↦ ?_
    exact ((summable_pow_entry_of_eigenvalues_Icc hA hc0 hc1 hspec u w).hasSum_iff_tendsto_nat).mpr
      (tendsto_neumann_partialSum hA hc0 hc1 hspec u w)
  exact hhas_vec.tsum_eq.symm

/-- Entrywise nonnegativity of the resolvent `K(A) = (I - A)⁻¹` for a symmetric entrywise
nonnegative matrix `A` with eigenvalues in `[-c_α, c_α]` (`c_α < 1`). -/
theorem resolvent_entrywise_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {cα : ℝ} (hc0 : 0 ≤ cα) (hc1 : cα < 1)
    (hspec : ∀ k : ι, hA.eigenvalues k ∈ Set.Icc (-cα) cα)
    (hnonneg : ∀ u w : ι, 0 ≤ A u w) (u w : ι) :
    0 ≤ resolvent A u w := by
  refine ge_of_tendsto (tendsto_neumann_partialSum hA hc0 hc1 hspec u w) ?_
  exact Filter.Eventually.of_forall fun N ↦
    Finset.sum_nonneg fun k _ ↦ pow_entry_nonneg hnonneg k u w

/-- Entrywise monotonicity `K(A)_{u,w} ≤ K(A_{\mathrm{full}})_{u,w}` for symmetric entrywise
nonnegative matrices `0 ≤ A ≤ A_{\mathrm{full}}` with eigenvalues in `[-c_α, c_α]` (`c_α < 1`). -/
theorem resolvent_entrywise_nonneg_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A Afull : Matrix ι ι ℝ} (hA : A.IsHermitian) (hAfull : Afull.IsHermitian)
    {cα : ℝ} (hc0 : 0 ≤ cα) (hc1 : cα < 1)
    (hspecA : ∀ k : ι, hA.eigenvalues k ∈ Set.Icc (-cα) cα)
    (hspecAfull : ∀ k : ι, hAfull.eigenvalues k ∈ Set.Icc (-cα) cα)
    (hnonneg : ∀ u w : ι, 0 ≤ A u w) (hle : ∀ u w : ι, A u w ≤ Afull u w) (u w : ι) :
    resolvent A u w ≤ resolvent Afull u w := by
  refine le_of_tendsto_of_tendsto'
    (tendsto_neumann_partialSum hA hc0 hc1 hspecA u w)
    (tendsto_neumann_partialSum hAfull hc0 hc1 hspecAfull u w) fun N ↦ ?_
  exact Finset.sum_le_sum fun k _ ↦ pow_entry_le_pow_entry hnonneg hle k u w

end EuclideanNormAndSpectralBounds

end Papers.arxiv_2609_24638
