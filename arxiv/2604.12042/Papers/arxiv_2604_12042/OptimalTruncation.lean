module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trajan Murphy, "Karhunen Loève Expansions
   of Hilbert Space-Valued Random Elements", arXiv:2604.12042 (v1),
   https://arxiv.org/abs/2604.12042. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2604_12042.BochnerExpectation

import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Count
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Family

/-!
# Optimal $M$-Term Truncation Property of the KL Expansion

Formalizes the optimal $M$-term truncation theorem (Section 2.4, proved in Section 2.6) of Trajan
Murphy's *Karhunen Loève Expansions of Hilbert Space-Valued Random Elements* (`arXiv:2604.12042v1`),
together with the sharp uniqueness characterization under a spectral gap and a complete
probability-space counterexample to uniqueness when eigenvalues repeat, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2604_12042.KLE.centered`: the centered random element $v - \mathbb{E}(v)$.
- `Papers.arxiv_2604_12042.KLE.principalSubspace`: the $M$-term principal subspace
  $\mathrm{Span}\{\phi_r : r < M\} \subseteq \mathcal{H}$, along with finite-dimensionality,
  orthogonal projection, and dimension formulas `KLE.finrank_principalSubspace_le` and
  `KLE.finrank_principalSubspace_eq`.
- `Papers.arxiv_2604_12042.KLE.truncationResidualSq`: mean-squared projection residual
  $\|(\mathrm{id}_{\mathcal{H}} - \mathbf{P}_{\mathcal{S}})(v - \mathbb{E}(v))\|_{L^2}^2$.
- `Papers.arxiv_2604_12042.optimal_truncation_ineq`: unconditional lower bound
  $\|(\mathrm{id}_{\mathcal{H}} - \mathbf{P}_{\mathcal{S}})(v - \mathbb{E}(v))\|_{L^2}^2 \ge
  \sum_{r \ge M} \lambda_r$ for every finite-dimensional subspace $\mathcal{S}$ with
  $\dim \mathcal{S} \le M$.
- `Papers.arxiv_2604_12042.optimal_truncation_attained`: projection formula and exact residual
  identity at $\mathcal{S} = \mathrm{Span}\{\phi_r : r < M\}$.
- `Papers.arxiv_2604_12042.optimal_truncation_eq_iff_of_spectralGap`: sharp biconditional
  uniqueness of the optimal $M$-dimensional subspace under the spectral gap $\lambda_M <
  \lambda_{M-1}$.
- `Papers.arxiv_2604_12042.optimal_truncation_nonunique_counterexample`: genuine complete
  probability-space counterexample showing non-uniqueness when $\lambda_0 = \lambda_1 = 1$.

## Source correspondence

- `H-valued_functions/Properties_of_the_KL-Expansion.tex`:
  - Theorem 2.6 (Optimal $M$-Term Truncation Property, lines 151–153): `KLE.principalSubspace`,
    `optimal_truncation_ineq`, `optimal_truncation_attained`,
    `optimal_truncation_eq_iff_of_spectralGap`,
    `optimal_truncation_nonunique_counterexample`
- `H-valued_functions/Naturality_and_Finite_Dimensional_Computation.tex`:
  - Proof of Theorem 2.6 (lines 61–90): `KLE.hasSum_compLp`,
    `KLE.hasSum_norm_compLp_sq`, `optimal_truncation_ineq`, `optimal_truncation_attained`

## Formalization notes

In `H-valued_functions/Properties_of_the_KL-Expansion.tex` (Theorem 2.6, lines 151–153), the
uniqueness direction ("with equality iff $\mathcal{S} = \mathrm{Span}\{\phi_r\}_{r=1}^M$")
requires a strict spectral gap between the $M$-th and $(M+1)$-st eigenvalues when $0 < M < R$:
if $\lambda_{M-1} = \lambda_M$ (0-indexed), any $M$-dimensional subspace exchanging $\phi_{M-1}$
for $\phi_M$ achieves the same minimum residual $\sum_{r \ge M} \lambda_r$. Both the unconditional
lower bound (`optimal_truncation_ineq`), attainment (`optimal_truncation_attained`), sharp
uniqueness under spectral gap (`optimal_truncation_eq_iff_of_spectralGap`), and a
complete-probability-space repeated-eigenvalue counterexample
(`optimal_truncation_nonunique_counterexample`) are proved here under standard Lean axioms; see
`README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory TopologicalSpace
open scoped ENNReal InnerProductSpace MeasureTheory Topology

namespace Papers.arxiv_2604_12042

open scoped KLE

section OptimalTruncation

variable {Ω H G : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Mean-squared residual $\|(\mathrm{id}_{\mathcal{H}} - \mathbf{P}_{\mathcal{S}})(v -
\mathbb{E}(v))\|_{L^2(\Omega, \mathcal{H})}^2$ of projecting the centered random element onto a
closed subspace $\mathcal{S} \subseteq \mathcal{H}$. -/
noncomputable def KLE.truncationResidualSq (P : Measure Ω) [IsProbabilityMeasure P]
    (v : Ω →₂[P] H) (S : Submodule ℝ H) [S.HasOrthogonalProjection] : ℝ :=
  ‖((ContinuousLinearMap.id ℝ H - S.starProjection).compLp
      (v - constLp P (expectationLp v)))‖ ^ 2

/-- Definitional formula for `KLE.truncationResidualSq`. -/
theorem KLE.truncationResidualSq_def (P : Measure Ω) [IsProbabilityMeasure P]
    (v : Ω →₂[P] H) (S : Submodule ℝ H) [S.HasOrthogonalProjection] :
    KLE.truncationResidualSq P v S =
      ‖((ContinuousLinearMap.id ℝ H - S.starProjection).compLp
          (v - constLp P (expectationLp v)))‖ ^ 2 := by
  rfl

private theorem compLp_rankLp [NormedAddCommGroup G] [NormedSpace ℝ G]
    {P : Measure Ω} (T : H →L[ℝ] G) (Y : Ω →₂[P] ℝ) (φ : H) :
    T.compLp (rankLp Y φ) = rankLp Y (T φ) := by
  ext1
  filter_upwards [T.coeFn_compLp (rankLp Y φ), coeFn_rankLp Y φ, coeFn_rankLp Y (T φ)]
    with ω h1 h2 h3
  rw [h1, h2, h3, map_smul]

private theorem norm_id_sub_starProjection_sq (S : Submodule ℝ H) [S.HasOrthogonalProjection]
    (x : H) :
    ‖(ContinuousLinearMap.id ℝ H - S.starProjection) x‖ ^ 2 =
      ‖x‖ ^ 2 - ‖S.starProjection x‖ ^ 2 := by
  have hdecomp : S.starProjection x + (x - S.starProjection x) = x := add_sub_cancel _ _
  have horth : ⟪S.starProjection x, x - S.starProjection x⟫_ℝ = 0 := by
    rw [← Submodule.starProjection_orthogonal_val]
    exact Submodule.inner_right_of_mem_orthogonal
      (Submodule.starProjection_apply_mem S x) (Submodule.starProjection_apply_mem Sᗮ x)
  have hpyth : ‖x‖ ^ 2 = ‖S.starProjection x‖ ^ 2 + ‖x - S.starProjection x‖ ^ 2 := by
    conv_lhs => rw [← hdecomp]
    rw [norm_add_sq_real, horth]
    ring
  simp only [sub_apply, ContinuousLinearMap.id_apply]
  linarith

private theorem norm_sum_sq_of_pairwise_inner_eq_zero {ι E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : ι → E}
    (horth : Pairwise fun i j ↦ ⟪f i, f j⟫_ℝ = 0) (s : Finset ι) :
    ‖∑ i ∈ s, f i‖ ^ 2 = ∑ i ∈ s, ‖f i‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    have hinner : ⟪f a, ∑ i ∈ s, f i⟫_ℝ = 0 := by
      rw [inner_sum]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      exact horth (ne_of_mem_of_not_mem hi ha).symm
    rw [norm_add_sq_real, hinner]
    ring

section WithCompleteSpace

variable [CompleteSpace H] {P : Measure Ω} [IsProbabilityMeasure P] {v : Ω →₂[P] H}

/-- The centered random element $v_0 := v - \mathbb{E}(v) \in L^2(\Omega, \mathcal{H})$. -/
noncomputable def KLE.centered (_K : KLE P v) : Ω →₂[P] H :=
  v - constLp P (expectationLp v)

/-- Definitional formula for `KLE.centered`. -/
theorem KLE.centered_def (K : KLE P v) :
    K.centered = v - constLp P (expectationLp v) :=
  by rfl

/-- The $M$-term principal subspace $\mathrm{Span}\{\phi_r : r < M\} \subseteq \mathcal{H}$
associated with a Karhunen–Loève expansion `K`. -/
noncomputable def KLE.principalSubspace (K : KLE P v) (M : ℕ) : Submodule ℝ H :=
  Submodule.span ℝ (K.basis '' {r : {r : ℕ // (r : ℕ∞) < K.rank} | r.1 < M})

/-- Definitional formula for `KLE.principalSubspace`. -/
theorem KLE.principalSubspace_def (K : KLE P v) (M : ℕ) :
    K.principalSubspace M =
      Submodule.span ℝ (K.basis '' {r : {r : ℕ // (r : ℕ∞) < K.rank} | r.1 < M}) :=
  by rfl

/-- The finite index set $\{r < R : r < M\}$ of the first $\min(M, R)$ KLE modes. -/
private def KLE.headFinset (K : KLE P v) (M : ℕ) : Finset {r : ℕ // (r : ℕ∞) < K.rank} :=
  (Finset.range M).subtype fun r : ℕ ↦ (r : ℕ∞) < K.rank

@[simp]
private theorem KLE.mem_headFinset_iff (K : KLE P v) (M : ℕ)
    (r : {r : ℕ // (r : ℕ∞) < K.rank}) :
    r ∈ K.headFinset M ↔ r.1 < M := by
  simp [KLE.headFinset]

private theorem KLE.principalSubspace_eq_span_headFinset (K : KLE P v) (M : ℕ) :
    K.principalSubspace M =
      Submodule.span ℝ (Set.range fun r : K.headFinset M ↦ K.basis r.1) := by
  rw [KLE.principalSubspace_def]
  congr 1
  ext x
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range, Subtype.exists,
    KLE.mem_headFinset_iff]
  constructor
  · rintro ⟨a, ha, haM, rfl⟩
    exact ⟨a, ha, haM, rfl⟩
  · rintro ⟨a, ha, haM, rfl⟩
    exact ⟨a, ha, haM, rfl⟩

/-- Every $M$-term principal subspace is finite-dimensional. -/
scoped instance KLE.instFiniteDimensionalPrincipalSubspace (K : KLE P v) (M : ℕ) :
    FiniteDimensional ℝ (K.principalSubspace M) := by
  rw [K.principalSubspace_eq_span_headFinset M]
  exact FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

/-- Every $M$-term principal subspace admits an orthogonal projection. -/
theorem KLE.hasOrthogonalProjection_principalSubspace (K : KLE P v) (M : ℕ) :
    (K.principalSubspace M).HasOrthogonalProjection :=
  let _ : FiniteDimensional ℝ (K.principalSubspace M) :=
    K.instFiniteDimensionalPrincipalSubspace M
  inferInstance

/-- Every basis vector $\phi_r$ with $r < M$ belongs to `K.principalSubspace M`. -/
theorem KLE.basis_mem_principalSubspace (K : KLE P v) {M : ℕ}
    {r : {r : ℕ // (r : ℕ∞) < K.rank}} (hr : r.1 < M) :
    K.basis r ∈ K.principalSubspace M := by
  rw [KLE.principalSubspace_def]
  exact Submodule.subset_span ⟨r, hr, rfl⟩

/-- Every basis vector $\phi_r$ with $M \le r$ is orthogonal to `K.principalSubspace M`. -/
theorem KLE.basis_mem_principalSubspace_orthogonal (K : KLE P v) {M : ℕ}
    {r : {r : ℕ // (r : ℕ∞) < K.rank}} (hr : M ≤ r.1) :
    K.basis r ∈ (K.principalSubspace M)ᗮ := by
  have hker : K.principalSubspace M ≤ LinearMap.ker (innerSL ℝ (K.basis r)).toLinearMap := by
    rw [KLE.principalSubspace_def, Submodule.span_le]
    rintro _ ⟨s, hs, rfl⟩
    have hs_lt : s.1 < M := hs
    have hne : r ≠ s := by rintro rfl; omega
    exact K.basis_orthonormal.2 hne
  rw [Submodule.mem_orthogonal]
  intro u hu
  rw [real_inner_comm]
  exact hker hu

private theorem KLE.finrank_principalSubspace_eq_card (K : KLE P v) (M : ℕ) :
    Module.finrank ℝ (K.principalSubspace M) = (K.headFinset M).card := by
  rw [K.principalSubspace_eq_span_headFinset M]
  have horth : Orthonormal ℝ (fun r : K.headFinset M ↦ K.basis r.1) :=
    K.basis_orthonormal.comp Subtype.val Subtype.val_injective
  rw [finrank_span_eq_card horth.linearIndependent, Fintype.card_coe]

/-- The dimension of `K.principalSubspace M` is at most $M$. -/
theorem KLE.finrank_principalSubspace_le (K : KLE P v) (M : ℕ) :
    Module.finrank ℝ (K.principalSubspace M) ≤ M := by
  classical
  rw [K.finrank_principalSubspace_eq_card M, KLE.headFinset, Finset.card_subtype]
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- When $M \le R$, `K.principalSubspace M` has exact dimension $M$. -/
theorem KLE.finrank_principalSubspace_eq (K : KLE P v) {M : ℕ} (hM : (M : ℕ∞) ≤ K.rank) :
    Module.finrank ℝ (K.principalSubspace M) = M := by
  classical
  rw [K.finrank_principalSubspace_eq_card M, KLE.headFinset, Finset.card_subtype,
    Finset.filter_true_of_mem]
  · simp
  · intro r hr
    rw [Finset.mem_range] at hr
    exact (Nat.cast_lt.mpr hr).trans_le hM

/-- Naturality of the KL expansion under any continuous linear map $T : \mathcal{H} \to_L
\mathcal{G}$: $T(v - \mathbb{E}(v)) = \sum_{r < R} \lambda_r^{1/2} Y_r (T \phi_r)$ in
$L^2(\Omega, \mathcal{G})$. -/
theorem KLE.hasSum_compLp [NormedAddCommGroup G] [NormedSpace ℝ G]
    (K : KLE P v) (T : H →L[ℝ] G) :
    HasSum (fun r ↦ Real.sqrt (K.eigval r) • rankLp (K.stoch r) (T (K.basis r)))
      (T.compLp (v - constLp P (expectationLp v))) := by
  let L : (Ω →₂[P] H) →L[ℝ] (Ω →₂[P] G) := T.compLpL 2 P
  have hmap := K.hasSum_expansion.map L L.continuous
  refine hmap.congr_fun fun r ↦ ?_
  symm
  change L (Real.sqrt (K.eigval r) • rankLp (K.stoch r) (K.basis r)) = _
  rw [map_smul]
  exact congrArg (Real.sqrt (K.eigval r) • ·) (compLp_rankLp T (K.stoch r) (K.basis r))

/-- Parseval identity for $T(v - \mathbb{E}(v))$: for any continuous linear operator
$T : \mathcal{H} \to_L \mathcal{G}$, $\|T(v - \mathbb{E}(v))\|_{L^2(\Omega, \mathcal{G})}^2 =
\sum_{r < R} \lambda_r \|T \phi_r\|_{\mathcal{G}}^2$. -/
theorem KLE.hasSum_norm_compLp_sq [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (K : KLE P v) (T : H →L[ℝ] G) :
    HasSum (fun r ↦ K.eigval r * ‖T (K.basis r)‖ ^ 2)
      (‖T.compLp (v - constLp P (expectationLp v))‖ ^ 2) := by
  have hsum := K.hasSum_compLp T
  let u : {r : ℕ // (r : ℕ∞) < K.rank} → (Ω →₂[P] G) :=
    fun r ↦ Real.sqrt (K.eigval r) • rankLp (K.stoch r) (T (K.basis r))
  have horth : Pairwise fun r s ↦ ⟪u r, u s⟫_ℝ = 0 := by
    intro r s hrs
    simp only [u, inner_smul_left, inner_smul_right, inner_rankLp, starRingEnd_apply,
      star_trivial, K.stoch_orthonormal.2 hrs, zero_mul, mul_zero]
  have hnorm_sq : ∀ r, ‖u r‖ ^ 2 = K.eigval r * ‖T (K.basis r)‖ ^ 2 := fun r ↦ by
    simp only [u, norm_smul, Real.norm_eq_abs, norm_rankLp, K.stoch_orthonormal.1 r, one_mul,
      mul_pow, sq_abs, Real.sq_sqrt (K.eigval_pos r).le]
  rw [HasSum]
  have htend : Tendsto (fun s : Finset {r : ℕ // (r : ℕ∞) < K.rank} ↦ ‖∑ r ∈ s, u r‖ ^ 2)
      atTop (𝓝 (‖T.compLp (v - constLp P (expectationLp v))‖ ^ 2)) :=
    ((continuous_norm.pow 2).tendsto _).comp hsum
  refine htend.congr fun s ↦ ?_
  rw [norm_sum_sq_of_pairwise_inner_eq_zero horth s]
  exact Finset.sum_congr rfl fun r _ ↦ hnorm_sq r

/-- Residual variance expansion for any subspace $\mathcal{S}$ admitting an orthogonal projection:
$\|(\mathrm{id}_{\mathcal{H}} - \mathbf{P}_{\mathcal{S}})(v - \mathbb{E}(v))\|_{L^2}^2 =
\sum_{r < R} \lambda_r (1 - \|\mathbf{P}_{\mathcal{S}} \phi_r\|_{\mathcal{H}}^2)$. -/
theorem KLE.hasSum_residual_sq (K : KLE P v) (S : Submodule ℝ H) [S.HasOrthogonalProjection] :
    HasSum (fun r ↦ K.eigval r * (1 - ‖S.starProjection (K.basis r)‖ ^ 2))
      (‖((ContinuousLinearMap.id ℝ H - S.starProjection).compLp
          (v - constLp P (expectationLp v)))‖ ^ 2) := by
  refine (K.hasSum_norm_compLp_sq (ContinuousLinearMap.id ℝ H - S.starProjection)).congr_fun
    fun r ↦ ?_
  rw [norm_id_sub_starProjection_sq S (K.basis r), K.basis_orthonormal.1 r, one_pow]

/-- Summability of the tail eigenvalues $\sum_{r \ge M} \lambda_r < \infty$ for any $M \in
\mathbb{N}$. -/
theorem KLE.summable_tail_eigval (K : KLE P v) (M : ℕ) :
    Summable (fun r : {r : {r : ℕ // (r : ℕ∞) < K.rank} // M ≤ r.1} ↦ K.eigval r.1) :=
  K.summable_eigval.subtype _

private theorem KLE.tsum_ite_ge_eq_tail (K : KLE P v) (M : ℕ) :
    (∑' r : {r : ℕ // (r : ℕ∞) < K.rank}, if M ≤ r.1 then K.eigval r else 0) =
      ∑' r : {r : {r : ℕ // (r : ℕ∞) < K.rank} // M ≤ r.1}, K.eigval r.1 := by
  let s : Set {r : ℕ // (r : ℕ∞) < K.rank} := {r | M ≤ r.1}
  change _ = ∑' r : s, K.eigval r.1
  rw [tsum_subtype s K.eigval]
  congr 1 with r
  simp [s, Set.indicator_apply]

private theorem KLE.summable_norm_starProjection_sq (K : KLE P v) (S : Submodule ℝ H)
    [FiniteDimensional ℝ S] :
    Summable (fun r ↦ ‖S.starProjection (K.basis r)‖ ^ 2) ∧
      (∑' r, ‖S.starProjection (K.basis r)‖ ^ 2) ≤ (Module.finrank ℝ S : ℝ) := by
  let d := Module.finrank ℝ S
  let b : OrthonormalBasis (Fin d) ℝ S := stdOrthonormalBasis ℝ S
  let e : Fin d → H := fun m ↦ (b m : H)
  have he_orth : Orthonormal ℝ e := by
    rw [orthonormal_iff_ite]
    intro i j
    simpa [e] using (orthonormal_iff_ite.mp b.orthonormal) i j
  have he_span : Submodule.span ℝ (Set.range e) = S := by
    have hrange : Set.range e = S.subtype '' Set.range b.toBasis := by
      ext x
      simp [e]
    rw [hrange, ← Submodule.map_span, b.toBasis.span_eq]
    exact Submodule.map_subtype_top S
  have hsum_le : ∀ F : Finset {r : ℕ // (r : ℕ∞) < K.rank},
      ∑ r ∈ F, ‖S.starProjection (K.basis r)‖ ^ 2 ≤ (d : ℝ) := by
    intro F
    have hproj : ∀ r, ‖S.starProjection (K.basis r)‖ ^ 2 =
        ∑ m : Fin d, ‖⟪K.basis r, e m⟫_ℝ‖ ^ 2 := fun r ↦ by
      rw [he_orth.norm_starProjection_sq_eq_sum he_span (K.basis r)]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [real_inner_comm]
    simp_rw [hproj]
    rw [Finset.sum_comm]
    calc ∑ m : Fin d, ∑ r ∈ F, ‖⟪K.basis r, e m⟫_ℝ‖ ^ 2
        ≤ ∑ m : Fin d, ‖e m‖ ^ 2 :=
          Finset.sum_le_sum fun m _ ↦ Orthonormal.sum_inner_products_le (e m) K.basis_orthonormal
      _ = ∑ _m : Fin d, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [he_orth.1 m, one_pow]
      _ = (d : ℝ) := by simp
  have hsumm : Summable (fun r ↦ ‖S.starProjection (K.basis r)‖ ^ 2) :=
    summable_of_sum_le (fun _ ↦ sq_nonneg _) hsum_le
  exact ⟨hsumm, hsumm.tsum_le_of_sum_le hsum_le⟩

private theorem KLE.norm_starProjection_basis_sq_le_one (K : KLE P v) (S : Submodule ℝ H)
    [S.HasOrthogonalProjection] (r : {r : ℕ // (r : ℕ∞) < K.rank}) :
    ‖S.starProjection (K.basis r)‖ ^ 2 ≤ 1 := by
  have hle : ‖S.starProjection (K.basis r)‖ ≤ ‖K.basis r‖ :=
    S.norm_starProjection_apply_le (K.basis r)
  rw [K.basis_orthonormal.1 r] at hle
  nlinarith [norm_nonneg (S.starProjection (K.basis r))]

private theorem KLE.kyFan_excess_decomposition (K : KLE P v) {M : ℕ}
    (hMR : (M : ℕ∞) < K.rank) (S : Submodule ℝ H) [FiniteDimensional ℝ S] :
    let μ := K.eigval ⟨M, hMR⟩
    let w := fun r : {r : ℕ // (r : ℕ∞) < K.rank} ↦ ‖S.starProjection (K.basis r)‖ ^ 2
    let δ := fun r : {r : ℕ // (r : ℕ∞) < K.rank} ↦
      K.eigval r * (1 - w r) -
        ((if r.1 < M then μ else 0) + (if M ≤ r.1 then K.eigval r else 0) - μ * w r)
    (∀ r, 0 ≤ δ r) ∧ Summable δ ∧ Summable w ∧
      (∑' r, w r) ≤ (Module.finrank ℝ S : ℝ) ∧
      (∑' r, δ r) =
        ‖((ContinuousLinearMap.id ℝ H - S.starProjection).compLp
            (v - constLp P (expectationLp v)))‖ ^ 2 -
          ((M : ℝ) * μ + (∑' r : {r : {r : ℕ // (r : ℕ∞) < K.rank} // M ≤ r.1}, K.eigval r.1) -
            μ * ∑' r, w r) := by
  let rM : {r : ℕ // (r : ℕ∞) < K.rank} := ⟨M, hMR⟩
  let μ : ℝ := K.eigval rM
  let w : {r : ℕ // (r : ℕ∞) < K.rank} → ℝ := fun r ↦ ‖S.starProjection (K.basis r)‖ ^ 2
  let δ : {r : ℕ // (r : ℕ∞) < K.rank} → ℝ := fun r ↦
    K.eigval r * (1 - w r) -
      ((if r.1 < M then μ else 0) + (if M ≤ r.1 then K.eigval r else 0) - μ * w r)
  obtain ⟨hw_summ, hw_le⟩ := K.summable_norm_starProjection_sq S
  have hδ_nonneg : ∀ r, 0 ≤ δ r := by
    intro r
    by_cases hr : r.1 < M
    · have hnot : ¬ (M ≤ r.1) := not_le.mpr hr
      have hle_eig : μ ≤ K.eigval r := K.eigval_antitone (Subtype.mk_le_mk.mpr hr.le)
      have h1w : 0 ≤ 1 - w r := sub_nonneg.mpr (K.norm_starProjection_basis_sq_le_one S r)
      simp only [δ, hr, ↓reduceIte, hnot, add_zero]
      nlinarith
    · have hge : M ≤ r.1 := le_of_not_gt hr
      have hle_eig : K.eigval r ≤ μ := K.eigval_antitone (Subtype.mk_le_mk.mpr hge)
      have hw0 : 0 ≤ w r := sq_nonneg _
      simp only [δ, hr, ↓reduceIte, hge, zero_add]
      nlinarith
  have hs_head : Summable (fun r : {r : ℕ // (r : ℕ∞) < K.rank} ↦
      if r.1 < M then μ else 0) := by
    refine summable_of_ne_finset_zero (s := K.headFinset M) fun r hr ↦ ?_
    rw [K.mem_headFinset_iff] at hr
    exact ite_eq_right_iff.mpr fun h ↦ False.elim (hr h)
  have htsum_head : (∑' r : {r : ℕ // (r : ℕ∞) < K.rank}, if r.1 < M then μ else 0) =
      (M : ℝ) * μ := by
    rw [tsum_eq_sum (s := K.headFinset M) fun r hr ↦
      ite_eq_right_iff.mpr fun h ↦ False.elim (hr ((K.mem_headFinset_iff M r).mpr h))]
    have hcongr : ∑ r ∈ K.headFinset M, (if r.1 < M then μ else 0) =
        ∑ _r ∈ K.headFinset M, μ :=
      Finset.sum_congr rfl fun r hr ↦
        ite_eq_left_iff.mpr fun h ↦ False.elim (h ((K.mem_headFinset_iff M r).mp hr))
    have hcard : (K.headFinset M).card = M := by
      rw [← K.finrank_principalSubspace_eq_card M]
      exact K.finrank_principalSubspace_eq hMR.le
    rw [hcongr, Finset.sum_const, hcard, nsmul_eq_mul]
  have hs_tail : Summable (fun r : {r : ℕ // (r : ℕ∞) < K.rank} ↦
      if M ≤ r.1 then K.eigval r else 0) :=
    Summable.of_nonneg_of_le (fun r ↦ by split_ifs <;> linarith [K.eigval_pos r])
      (fun r ↦ by split_ifs <;> linarith [K.eigval_pos r]) K.summable_eigval
  have hs_base : Summable (fun r ↦
      (if r.1 < M then μ else 0) + (if M ≤ r.1 then K.eigval r else 0) - μ * w r) :=
    (hs_head.add hs_tail).sub (hw_summ.mul_left μ)
  have hs_res := K.hasSum_residual_sq S
  have hs_δ : Summable δ := hs_res.summable.sub hs_base
  refine ⟨hδ_nonneg, hs_δ, hw_summ, hw_le, ?_⟩
  rw [Summable.tsum_sub hs_res.summable hs_base, hs_res.tsum_eq,
    Summable.tsum_sub (hs_head.add hs_tail) (hw_summ.mul_left μ),
    Summable.tsum_add hs_head hs_tail, htsum_head, K.tsum_ite_ge_eq_tail M, tsum_mul_left]

/-- **Optimal $M$-Term Truncation Property — Unconditional Lower Bound**: for every $M \in
\mathbb{N}$ and every finite-dimensional subspace $\mathcal{S} \subseteq \mathcal{H}$ with
$\dim \mathcal{S} \le M$, the tail eigenvalue series $\sum_{r \ge M} \lambda_r$ is summable and
$\|(\mathrm{id}_{\mathcal{H}} - \mathbf{P}_{\mathcal{S}})(v - \mathbb{E}(v))\|_{L^2(\Omega,
\mathcal{H})}^2 \ge \sum_{r \ge M} \lambda_r$. -/
theorem optimal_truncation_ineq (K : KLE P v) (M : ℕ) (S : Submodule ℝ H)
    [FiniteDimensional ℝ S] (hdim : Module.finrank ℝ S ≤ M) :
    Summable (fun r : {r : {r : ℕ // (r : ℕ∞) < K.rank} // M ≤ r.1} ↦ K.eigval r.1) ∧
      (∑' r : {r : {r : ℕ // (r : ℕ∞) < K.rank} // M ≤ r.1}, K.eigval r.1) ≤
        ‖((ContinuousLinearMap.id ℝ H - S.starProjection).compLp
            (v - constLp P (expectationLp v)))‖ ^ 2 := by
  refine ⟨K.summable_tail_eigval M, ?_⟩
  by_cases hMR : (M : ℕ∞) < K.rank
  · obtain ⟨hδ_nonneg, _hs_δ, _hw_summ, hw_le, htsum_δ⟩ := K.kyFan_excess_decomposition hMR S
    have hδ_sum_nonneg := tsum_nonneg (L := .unconditional _) hδ_nonneg
    have hw_le_M : (∑' r, ‖S.starProjection (K.basis r)‖ ^ 2) ≤ (M : ℝ) :=
      hw_le.trans (Nat.cast_le.mpr hdim)
    have hμ_pos : 0 < K.eigval ⟨M, hMR⟩ := K.eigval_pos ⟨M, hMR⟩
    linarith [hδ_sum_nonneg, htsum_δ, mul_nonneg hμ_pos.le (sub_nonneg.mpr hw_le_M)]
  · have hemp : IsEmpty {r : {r : ℕ // (r : ℕ∞) < K.rank} // M ≤ r.1} := by
      refine ⟨fun x ↦ hMR ?_⟩
      exact lt_of_le_of_lt (Nat.cast_le.mpr x.2) x.1.2
    rw [tsum_empty]
    exact sq_nonneg _

/-- **Optimal $M$-Term Truncation Property — Attainment**: projecting $v - \mathbb{E}(v)$ onto
`K.principalSubspace M` yields the $M$-term KL partial sum $\sum_{r < \min(M, R)} \lambda_r^{1/2}
Y_r \phi_r$, and its mean-squared residual equals $\sum_{r \ge M} \lambda_r$. -/
theorem optimal_truncation_attained (K : KLE P v) (M : ℕ) :
    (K.principalSubspace M).starProjection.compLp (v - constLp P (expectationLp v)) =
        (∑ r ∈ (Finset.range M).subtype (fun r : ℕ ↦ (r : ℕ∞) < K.rank),
          Real.sqrt (K.eigval r) • rankLp (K.stoch r) (K.basis r)) ∧
      ‖((ContinuousLinearMap.id ℝ H - (K.principalSubspace M).starProjection).compLp
          (v - constLp P (expectationLp v)))‖ ^ 2 =
        ∑' r : {r : {r : ℕ // (r : ℕ∞) < K.rank} // M ≤ r.1}, K.eigval r.1 := by
  constructor
  · have hproj := K.hasSum_compLp (K.principalSubspace M).starProjection
    have hterm : ∀ r,
        Real.sqrt (K.eigval r) •
            rankLp (K.stoch r) ((K.principalSubspace M).starProjection (K.basis r)) =
          if r ∈ K.headFinset M then
            Real.sqrt (K.eigval r) • rankLp (K.stoch r) (K.basis r)
          else 0 := by
      intro r
      by_cases hr : r.1 < M
      · have hmem : r ∈ K.headFinset M := (K.mem_headFinset_iff M r).mpr hr
        have hp : (K.principalSubspace M).starProjection (K.basis r) = K.basis r :=
          Submodule.starProjection_eq_self_iff.mpr (K.basis_mem_principalSubspace hr)
        rw [hp, ite_eq_left_iff.mpr fun h ↦ False.elim (h hmem)]
      · have hnot : r ∉ K.headFinset M := by rwa [K.mem_headFinset_iff]
        have hp : (K.principalSubspace M).starProjection (K.basis r) = 0 :=
          (Submodule.starProjection_apply_eq_zero_iff (K.principalSubspace M)).mpr
            (K.basis_mem_principalSubspace_orthogonal (le_of_not_gt hr))
        rw [hp, rankLp_zero_right, smul_zero, ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h)]
    simp_rw [hterm] at hproj
    have hfin : HasSum
        (fun r ↦ if r ∈ K.headFinset M then
          Real.sqrt (K.eigval r) • rankLp (K.stoch r) (K.basis r) else 0)
        (∑ r ∈ K.headFinset M,
          if r ∈ K.headFinset M then
            Real.sqrt (K.eigval r) • rankLp (K.stoch r) (K.basis r) else 0) :=
      hasSum_sum_of_ne_finset_zero fun r hr ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (hr h)
    have hsum_eq :
        (∑ r ∈ K.headFinset M,
            if r ∈ K.headFinset M then
              Real.sqrt (K.eigval r) • rankLp (K.stoch r) (K.basis r) else 0) =
          ∑ r ∈ K.headFinset M, Real.sqrt (K.eigval r) • rankLp (K.stoch r) (K.basis r) :=
      Finset.sum_congr rfl fun r hr ↦ ite_eq_left_iff.mpr fun h ↦ False.elim (h hr)
    rw [hsum_eq] at hfin
    exact hproj.unique hfin
  · have hres := K.hasSum_residual_sq (K.principalSubspace M)
    have hterm : ∀ r,
        (if M ≤ r.1 then K.eigval r else 0) =
          K.eigval r * (1 - ‖(K.principalSubspace M).starProjection (K.basis r)‖ ^ 2) := by
      intro r
      by_cases hr : r.1 < M
      · have hp : (K.principalSubspace M).starProjection (K.basis r) = K.basis r :=
          Submodule.starProjection_eq_self_iff.mpr (K.basis_mem_principalSubspace hr)
        rw [hp, K.basis_orthonormal.1 r, one_pow, sub_self, mul_zero,
          ite_eq_right_iff.mpr fun h ↦ False.elim ((not_le.mpr hr) h)]
      · have hge : M ≤ r.1 := le_of_not_gt hr
        have hp : (K.principalSubspace M).starProjection (K.basis r) = 0 :=
          (Submodule.starProjection_apply_eq_zero_iff (K.principalSubspace M)).mpr
            (K.basis_mem_principalSubspace_orthogonal hge)
        rw [hp, norm_zero, sq, zero_mul, sub_zero, mul_one,
          ite_eq_left_iff.mpr fun h ↦ False.elim (h hge)]
    rw [← K.tsum_ite_ge_eq_tail M]
    exact ((hres.congr_fun hterm).tsum_eq).symm

/-- **Optimal $M$-Term Truncation Property — Sharp Uniqueness Under Spectral Gap**: if $M \le R$,
$\dim \mathcal{S} = M$, and $\lambda_s < \lambda_r$ whenever $r < M \le s$ (i.e. $\lambda_M <
\lambda_{M-1}$ when $0 < M < R$, and automatic when $M = 0$ or $M = R$), then $\mathcal{S}$
attains the minimum residual $\sum_{r \ge M} \lambda_r$ if and only if $\mathcal{S} =
\mathrm{Span}\{\phi_r : r < M\}$. -/
theorem optimal_truncation_eq_iff_of_spectralGap (K : KLE P v) {M : ℕ}
    (hMR : (M : ℕ∞) ≤ K.rank) (S : Submodule ℝ H) [FiniteDimensional ℝ S]
    (hdim : Module.finrank ℝ S = M)
    (hgap : ∀ r s : {r : ℕ // (r : ℕ∞) < K.rank}, r.1 < M → M ≤ s.1 → K.eigval s < K.eigval r) :
    ‖((ContinuousLinearMap.id ℝ H - S.starProjection).compLp
        (v - constLp P (expectationLp v)))‖ ^ 2 =
      (∑' r : {r : {r : ℕ // (r : ℕ∞) < K.rank} // M ≤ r.1}, K.eigval r.1) ↔
      S = K.principalSubspace M := by
  refine ⟨fun heq ↦ ?_, fun hS ↦ by subst hS; exact (optimal_truncation_attained K M).2⟩
  suffices hsub : K.principalSubspace M ≤ S by
    exact (Submodule.eq_of_le_of_finrank_eq hsub
      ((K.finrank_principalSubspace_eq hMR).trans hdim.symm)).symm
  rw [KLE.principalSubspace_def, Submodule.span_le]
  rintro _ ⟨r₀, hr₀, rfl⟩
  have hr₀_lt : r₀.1 < M := hr₀
  let w : {r : ℕ // (r : ℕ∞) < K.rank} → ℝ := fun r ↦ ‖S.starProjection (K.basis r)‖ ^ 2
  suffices hw_eq_one : w r₀ = 1 by
    rw [SetLike.mem_coe, Submodule.mem_iff_norm_starProjection, K.basis_orthonormal.1 r₀]
    nlinarith [hw_eq_one, norm_nonneg (S.starProjection (K.basis r₀))]
  rcases hMR.lt_or_eq with hlt | hEq
  · obtain ⟨hδ_nonneg, hs_δ, _hw_summ, hw_le, htsum_δ⟩ := K.kyFan_excess_decomposition hlt S
    have hw_le_M : (∑' r, w r) ≤ (M : ℝ) := hw_le.trans (by simp [hdim])
    let rM : {r : ℕ // (r : ℕ∞) < K.rank} := ⟨M, hlt⟩
    let μ : ℝ := K.eigval rM
    let δ : {r : ℕ // (r : ℕ∞) < K.rank} → ℝ := fun r ↦
      K.eigval r * (1 - w r) -
        ((if r.1 < M then μ else 0) + (if M ≤ r.1 then K.eigval r else 0) - μ * w r)
    have hδ_le_zero : δ r₀ ≤ 0 := by
      have hle_tsum : δ r₀ ≤ ∑' r, δ r := hs_δ.le_tsum r₀ fun r _ ↦ hδ_nonneg r
      have hμ_pos : 0 < μ := K.eigval_pos rM
      linarith [hle_tsum, htsum_δ, heq, mul_nonneg hμ_pos.le (sub_nonneg.mpr hw_le_M)]
    have hδ_zero : δ r₀ = 0 := le_antisymm hδ_le_zero (hδ_nonneg r₀)
    have hr₀_not : ¬ (M ≤ r₀.1) := not_le.mpr hr₀_lt
    simp only [δ, hr₀_lt, ↓reduceIte, hr₀_not, add_zero] at hδ_zero
    have hgap₀ : μ < K.eigval r₀ := hgap r₀ rM hr₀_lt le_rfl
    nlinarith
  · have hemp : IsEmpty {r : {r : ℕ // (r : ℕ∞) < K.rank} // M ≤ r.1} := by
      refine ⟨fun x ↦ ?_⟩
      have hlt : (x.1.1 : ℕ∞) < (M : ℕ∞) := by simpa [← hEq] using x.1.2
      exact (not_lt.mpr x.2) (Nat.cast_lt.mp hlt)
    rw [tsum_empty] at heq
    have hs_res := K.hasSum_residual_sq S
    have hterm_nonneg : ∀ r, 0 ≤ K.eigval r * (1 - w r) := fun r ↦
      mul_nonneg (K.eigval_pos r).le (sub_nonneg.mpr (K.norm_starProjection_basis_sq_le_one S r))
    have hle_tsum : K.eigval r₀ * (1 - w r₀) ≤ ∑' r, K.eigval r * (1 - w r) :=
      hs_res.summable.le_tsum r₀ fun r _ ↦ hterm_nonneg r
    rw [hs_res.tsum_eq, heq] at hle_tsum
    have hpos : 0 < K.eigval r₀ := K.eigval_pos r₀
    nlinarith [hterm_nonneg r₀]

end WithCompleteSpace

end OptimalTruncation

section Counterexample

private abbrev CounterΩ : Type := Fin 2 × Fin 2

private noncomputable def counterMeasure : Measure CounterΩ :=
  (1 / 4 : ℝ≥0∞) • Measure.count

private instance instIsProbabilityMeasureCounter : IsProbabilityMeasure counterMeasure := by
  refine ⟨?_⟩
  simp only [counterMeasure, smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_fintype_card, Fintype.card_prod, Fintype.card_fin]
  simpa using ENNReal.inv_mul_cancel (a := 4) (by norm_num) (by norm_num)

private theorem isComplete_counterMeasure : counterMeasure.IsComplete :=
  ⟨fun s _ ↦ s.toFinite.measurableSet⟩

private def rademacher0 (ω : CounterΩ) : ℝ :=
  if ω.1 = 0 then 1 else -1

private def rademacher1 (ω : CounterΩ) : ℝ :=
  if ω.2 = 0 then 1 else -1

private noncomputable abbrev stoch0 : CounterΩ →₂[counterMeasure] ℝ :=
  (MemLp.of_discrete (f := rademacher0)).toLp rademacher0

private noncomputable abbrev stoch1 : CounterΩ →₂[counterMeasure] ℝ :=
  (MemLp.of_discrete (f := rademacher1)).toLp rademacher1

private theorem counterMeasure_real_singleton (ω : CounterΩ) :
    counterMeasure.real {ω} = 1 / 4 := by
  simp [Measure.real, counterMeasure]

private theorem integral_counterMeasure (f : CounterΩ → ℝ) :
    ∫ ω, f ω ∂counterMeasure = (1 / 4 : ℝ) * ∑ ω : CounterΩ, f ω := by
  rw [integral_fintype (Integrable.of_finite), Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [counterMeasure_real_singleton, smul_eq_mul]

private theorem expectationLp_stoch0 : expectationLp stoch0 = 0 := by
  rw [expectationLp_def,
    integral_congr_ae (MemLp.of_discrete (f := rademacher0)).coeFn_toLp,
    integral_counterMeasure, Fintype.sum_prod_type]
  simp [rademacher0, Fin.sum_univ_two]

private theorem expectationLp_stoch1 : expectationLp stoch1 = 0 := by
  rw [expectationLp_def,
    integral_congr_ae (MemLp.of_discrete (f := rademacher1)).coeFn_toLp,
    integral_counterMeasure, Fintype.sum_prod_type]
  simp [rademacher1, Fin.sum_univ_two]

private theorem inner_stoch0_self : ⟪stoch0, stoch0⟫_ℝ = 1 := by
  rw [L2.inner_def]
  have h0 : (stoch0 : CounterΩ → ℝ) =ᵐ[counterMeasure] rademacher0 :=
    (MemLp.of_discrete (f := rademacher0)).coeFn_toLp
  have hcongr : (fun ω ↦ ⟪stoch0 ω, stoch0 ω⟫_ℝ) =ᵐ[counterMeasure]
      fun ω ↦ rademacher0 ω * rademacher0 ω := by
    filter_upwards [h0] with ω hω
    rw [hω, RCLike.inner_apply, conj_trivial]
  rw [integral_congr_ae hcongr, integral_counterMeasure, Fintype.sum_prod_type]
  simp [rademacher0, Fin.sum_univ_two]
  norm_num

private theorem inner_stoch1_self : ⟪stoch1, stoch1⟫_ℝ = 1 := by
  rw [L2.inner_def]
  have h1 : (stoch1 : CounterΩ → ℝ) =ᵐ[counterMeasure] rademacher1 :=
    (MemLp.of_discrete (f := rademacher1)).coeFn_toLp
  have hcongr : (fun ω ↦ ⟪stoch1 ω, stoch1 ω⟫_ℝ) =ᵐ[counterMeasure]
      fun ω ↦ rademacher1 ω * rademacher1 ω := by
    filter_upwards [h1] with ω hω
    rw [hω, RCLike.inner_apply, conj_trivial]
  rw [integral_congr_ae hcongr, integral_counterMeasure, Fintype.sum_prod_type]
  simp [rademacher1, Fin.sum_univ_two]
  norm_num

private theorem inner_stoch0_stoch1 : ⟪stoch0, stoch1⟫_ℝ = 0 := by
  rw [L2.inner_def]
  have h0 : (stoch0 : CounterΩ → ℝ) =ᵐ[counterMeasure] rademacher0 :=
    (MemLp.of_discrete (f := rademacher0)).coeFn_toLp
  have h1 : (stoch1 : CounterΩ → ℝ) =ᵐ[counterMeasure] rademacher1 :=
    (MemLp.of_discrete (f := rademacher1)).coeFn_toLp
  have hcongr : (fun ω ↦ ⟪stoch0 ω, stoch1 ω⟫_ℝ) =ᵐ[counterMeasure]
      fun ω ↦ rademacher1 ω * rademacher0 ω := by
    filter_upwards [h0, h1] with ω hω0 hω1
    rw [hω0, hω1, RCLike.inner_apply, conj_trivial]
  rw [integral_congr_ae hcongr, integral_counterMeasure, Fintype.sum_prod_type]
  simp [rademacher0, rademacher1, Fin.sum_univ_two]

/-- **Repeated-Eigenvalue Non-Uniqueness Counterexample**: on the complete probability space
$\Omega = \{0, 1\}^2$ with uniform probability measure $\mathbb{P}$ and $\mathcal{H} =
\mathbb{R}^2$, there exists a random vector $v \in L^2(\Omega, \mathbb{R}^2)$ with a rank-$2$
KL expansion having $\lambda_0 = \lambda_1 = 1$, together with a $1$-dimensional subspace
$\mathcal{S} \subseteq \mathbb{R}^2$ such that $\mathcal{S}$ attains the optimal $1$-term
mean-squared residual $\sum_{r \ge 1} \lambda_r = 1$ yet $\mathcal{S} \ne
\mathrm{Span}\{\phi_0\}$. -/
theorem optimal_truncation_nonunique_counterexample :
    ∃ (P : Measure (Fin 2 × Fin 2)) (_ : IsProbabilityMeasure P),
      P.IsComplete ∧
      ∃ (v : (Fin 2 × Fin 2) →₂[P] EuclideanSpace ℝ (Fin 2)) (K : KLE P v)
        (S : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) (_ : FiniteDimensional ℝ S),
        (1 : ℕ∞) ≤ K.rank ∧
        Module.finrank ℝ S = 1 ∧
        ‖((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) - S.starProjection).compLp
            (v - constLp P (expectationLp v)))‖ ^ 2 =
          (∑' r : {r : {r : ℕ // (r : ℕ∞) < K.rank} // 1 ≤ r.1}, K.eigval r.1) ∧
        S ≠ K.principalSubspace 1 := by
  let H₂ := EuclideanSpace ℝ (Fin 2)
  let e0 : H₂ := EuclideanSpace.single 0 1
  let e1 : H₂ := EuclideanSpace.single 1 1
  let v : CounterΩ →₂[counterMeasure] H₂ := rankLp stoch0 e0 + rankLp stoch1 e1
  have hexp_v : expectationLp v = 0 := by
    rw [← expectationCLM_apply, map_add, expectationCLM_apply, expectationCLM_apply,
      expectationLp_rankLp, expectationLp_rankLp, expectationLp_stoch0, expectationLp_stoch1,
      zero_smul, zero_smul, add_zero]
  have hv_cent : v - constLp counterMeasure (expectationLp v) = v := by
    rw [hexp_v, map_zero, sub_zero]
  have he0_norm : ‖e0‖ = 1 := by
    rw [show e0 = PiLp.single 2 (0 : Fin 2) (1 : ℝ) from rfl, PiLp.norm_single]
    norm_num
  have he1_norm : ‖e1‖ = 1 := by
    rw [show e1 = PiLp.single 2 (1 : Fin 2) (1 : ℝ) from rfl, PiLp.norm_single]
    norm_num
  have he01_inner : ⟪e0, e1⟫_ℝ = 0 := by
    rw [EuclideanSpace.inner_single_right]
    simp [e0]
  have hy0_norm : ‖stoch0‖ = 1 := by
    have hsq : ‖stoch0‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, inner_stoch0_self]
    nlinarith [norm_nonneg stoch0]
  have hy1_norm : ‖stoch1‖ = 1 := by
    have hsq : ‖stoch1‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, inner_stoch1_self]
    nlinarith [norm_nonneg stoch1]
  have hv_norm_sq : ‖v‖ ^ 2 = 2 := by
    change ‖rankLp stoch0 e0 + rankLp stoch1 e1‖ ^ 2 = 2
    rw [norm_add_sq_real, inner_rankLp, inner_stoch0_stoch1, zero_mul, norm_rankLp, norm_rankLp,
      hy0_norm, hy1_norm, he0_norm, he1_norm]
    norm_num
  let equiv2 : {r : ℕ // (r : ℕ∞) < (2 : ℕ∞)} ≃ Fin 2 :=
    { toFun := fun r ↦ ⟨r.1, by exact_mod_cast r.2⟩
      invFun := fun i ↦ ⟨i.1, by exact_mod_cast i.2⟩
      left_inv := fun r ↦ Subtype.ext rfl
      right_inv := fun i ↦ Fin.ext rfl }
  let instFin2 : Fintype {r : ℕ // (r : ℕ∞) < (2 : ℕ∞)} := Fintype.ofEquiv (Fin 2) equiv2.symm
  let K : KLE counterMeasure v :=
    { rank := 2
      eigval := fun _ ↦ 1
      stoch := fun r ↦ if r.1 = 0 then stoch0 else stoch1
      basis := fun r ↦ if r.1 = 0 then e0 else e1
      eigval_pos := fun _ ↦ zero_lt_one
      eigval_antitone := antitone_const
      summable_eigval := (hasSum_fintype _).summable
      tsum_eigval := by
        rw [hv_cent, hv_norm_sq, tsum_fintype, Finset.sum_const, Finset.card_univ,
          Fintype.card_congr equiv2, Fintype.card_fin]
        norm_num
      stoch_mean_zero := fun r ↦ by
        split_ifs
        · exact expectationLp_stoch0
        · exact expectationLp_stoch1
      stoch_orthonormal := by
        rw [orthonormal_iff_ite]
        intro r s
        have hr : r.1 = 0 ∨ r.1 = 1 := by
          have : r.1 < 2 := by exact_mod_cast r.2
          omega
        have hs : s.1 = 0 ∨ s.1 = 1 := by
          have : s.1 < 2 := by exact_mod_cast s.2
          omega
        rcases hr with hr | hr <;> rcases hs with hs | hs
        · have hEq : r = s := Subtype.ext (hr.trans hs.symm)
          rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hr),
            ite_eq_left_iff.mpr fun h ↦ False.elim (h hs),
            ite_eq_left_iff.mpr fun h ↦ False.elim (h hEq)]
          exact inner_stoch0_self
        · have hNe : r ≠ s := fun h ↦ by have := congrArg Subtype.val h; omega
          have hs0 : ¬ (s.1 = 0) := by omega
          rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hr),
            ite_eq_right_iff.mpr fun h ↦ False.elim (hs0 h),
            ite_eq_right_iff.mpr fun h ↦ False.elim (hNe h)]
          exact inner_stoch0_stoch1
        · have hNe : r ≠ s := fun h ↦ by have := congrArg Subtype.val h; omega
          have hr0 : ¬ (r.1 = 0) := by omega
          rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hr0 h),
            ite_eq_left_iff.mpr fun h ↦ False.elim (h hs),
            ite_eq_right_iff.mpr fun h ↦ False.elim (hNe h), real_inner_comm]
          exact inner_stoch0_stoch1
        · have hEq : r = s := Subtype.ext (hr.trans hs.symm)
          have hr0 : ¬ (r.1 = 0) := by omega
          have hs0 : ¬ (s.1 = 0) := by omega
          rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hr0 h),
            ite_eq_right_iff.mpr fun h ↦ False.elim (hs0 h),
            ite_eq_left_iff.mpr fun h ↦ False.elim (h hEq)]
          exact inner_stoch1_self
      basis_orthonormal := by
        rw [orthonormal_iff_ite]
        intro r s
        have hr : r.1 = 0 ∨ r.1 = 1 := by
          have : r.1 < 2 := by exact_mod_cast r.2
          omega
        have hs : s.1 = 0 ∨ s.1 = 1 := by
          have : s.1 < 2 := by exact_mod_cast s.2
          omega
        rcases hr with hr | hr <;> rcases hs with hs | hs
        · have hEq : r = s := Subtype.ext (hr.trans hs.symm)
          rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hr),
            ite_eq_left_iff.mpr fun h ↦ False.elim (h hs),
            ite_eq_left_iff.mpr fun h ↦ False.elim (h hEq),
            real_inner_self_eq_norm_sq, he0_norm, one_pow]
        · have hNe : r ≠ s := fun h ↦ by have := congrArg Subtype.val h; omega
          have hs0 : ¬ (s.1 = 0) := by omega
          rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hr),
            ite_eq_right_iff.mpr fun h ↦ False.elim (hs0 h),
            ite_eq_right_iff.mpr fun h ↦ False.elim (hNe h)]
          exact he01_inner
        · have hNe : r ≠ s := fun h ↦ by have := congrArg Subtype.val h; omega
          have hr0 : ¬ (r.1 = 0) := by omega
          rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hr0 h),
            ite_eq_left_iff.mpr fun h ↦ False.elim (h hs),
            ite_eq_right_iff.mpr fun h ↦ False.elim (hNe h), real_inner_comm]
          exact he01_inner
        · have hEq : r = s := Subtype.ext (hr.trans hs.symm)
          have hr0 : ¬ (r.1 = 0) := by omega
          have hs0 : ¬ (s.1 = 0) := by omega
          rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hr0 h),
            ite_eq_right_iff.mpr fun h ↦ False.elim (hs0 h),
            ite_eq_left_iff.mpr fun h ↦ False.elim (h hEq),
            real_inner_self_eq_norm_sq, he1_norm, one_pow]
      hasSum_expansion := by
        rw [hv_cent]
        have hsum_eq :
            (∑ r : {r : ℕ // (r : ℕ∞) < (2 : ℕ∞)},
                Real.sqrt 1 • rankLp (if r.1 = 0 then stoch0 else stoch1)
                  (if r.1 = 0 then e0 else e1)) = v := by
          rw [← equiv2.symm.sum_comp, Fin.sum_univ_two]
          simp [equiv2, v]
        rw [← hsum_eq]
        exact hasSum_fintype _ }
  let S : Submodule ℝ H₂ := Submodule.span ℝ {e1}
  have he1_ne : e1 ≠ 0 := by
    intro h
    rw [h, norm_zero] at he1_norm
    norm_num at he1_norm
  have hS_dim : Module.finrank ℝ S = 1 := finrank_span_singleton he1_ne
  refine ⟨counterMeasure, inferInstance, isComplete_counterMeasure, v, K, S, inferInstance,
    by norm_num [K], hS_dim, ?_, ?_⟩
  · have hres := K.hasSum_residual_sq S
    have he1_mem : e1 ∈ S := Submodule.subset_span (Set.mem_singleton e1)
    have he0_orth : e0 ∈ Sᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm]
      exact he01_inner
    have hp0 : S.starProjection e0 = 0 :=
      (Submodule.starProjection_apply_eq_zero_iff S).mpr he0_orth
    have hp1 : S.starProjection e1 = e1 := Submodule.starProjection_eq_self_iff.mpr he1_mem
    have hLHS : ‖((ContinuousLinearMap.id ℝ H₂ - S.starProjection).compLp
        (v - constLp counterMeasure (expectationLp v)))‖ ^ 2 = 1 := by
      rw [← hres.tsum_eq, tsum_fintype, ← equiv2.symm.sum_comp, Fin.sum_univ_two]
      simp [K, equiv2, hp0, hp1, he1_norm]
    have hRHS : (∑' r : {r : {r : ℕ // (r : ℕ∞) < K.rank} // 1 ≤ r.1}, K.eigval r.1) = 1 := by
      rw [← K.tsum_ite_ge_eq_tail 1, tsum_fintype, ← equiv2.symm.sum_comp, Fin.sum_univ_two]
      simp [K, equiv2]
    rw [hLHS, hRHS]
  · intro hEq
    have hr0 : (⟨0, by norm_num [K]⟩ : {r : ℕ // (r : ℕ∞) < K.rank}).1 < 1 := Nat.zero_lt_one
    have hmem : e0 ∈ K.principalSubspace 1 := by
      simpa [K] using K.basis_mem_principalSubspace hr0
    rw [← hEq, Submodule.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    have hinner := congrArg (fun x : H₂ ↦ ⟪e0, x⟫_ℝ) hc
    simp only [inner_smul_right, he01_inner, mul_zero, real_inner_self_eq_norm_sq,
      he0_norm, one_pow] at hinner
    norm_num at hinner

end Counterexample

end Papers.arxiv_2604_12042
