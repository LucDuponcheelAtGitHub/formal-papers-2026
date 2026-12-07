module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Diana Vieira Fernandes and Carlos Santos Silva, "Distributed Vector Assembly via Selector-Anchored
Diffusion with Local Innovation", arXiv:2609.10201 (v2), https://arxiv.org/abs/2609.10201v2.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.Nonconvex.ProximalAlternating.Basic
public import PaperLib.Optimization.VariationalAnalysis.SemialgebraicKL
public import Papers.arxiv_2609_10201.LyapunovDescent

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# Kurdyka–Łojasiewicz Finite-Length Convergence in the Potential Case

Formalizes Section V (`eq:Psi_subdiff`, `lem:relerr_conf`, `thm:kl_conf`), Appendix F, Appendix G,
and the exact local block substitution counterpart (`rem:exact_local_substitution`, Appendix H.3)
from `arXiv:2609.10201v2` under standard Lean axioms.

## Main declarations

- **Consensus transpose operator $\mathbf H^\top$ and subdifferential formula (`eq:Psi_subdiff`)**:
  - `Papers.arxiv_2609_10201.consensusTranspose`,
    `Papers.arxiv_2609_10201.consensusTranspose_def`,
    `Papers.arxiv_2609_10201.consensusTranspose_apply`,
    `Papers.arxiv_2609_10201.inner_toEucl_consensusStack`,
    `Papers.arxiv_2609_10201.norm_toEucl_consensusTranspose_le`,
    `Papers.arxiv_2609_10201.prodDual`,
    `Papers.arxiv_2609_10201.prodDual_def`,
    `Papers.arxiv_2609_10201.prodDual_apply`,
    `Papers.arxiv_2609_10201.mem_limitingSubdiff_lyapunovPsi_iff`,
    `Papers.arxiv_2609_10201.zero_mem_limitingSubdiff_lyapunovPsi_iff`.
- **Relative error bound (`lem:relerr_conf`, `rem:exact_local_substitution`)**:
  - `Papers.arxiv_2609_10201.relative_error_bound`,
    `Papers.arxiv_2609_10201.relative_error_bound_exactLocalSub`.
- **Semialgebraic KL property of $\Psi$ (`ass:kl`, `eq:Psi_conf`)**:
  - `Papers.arxiv_2609_10201.lyapunovCoordEquiv`,
    `Papers.arxiv_2609_10201.isSubdiffKLFun_lyapunovPsi`.
- **KL finite-length convergence (`thm:kl_conf`, `rem:exact_local_substitution`)**:
  - `Papers.arxiv_2609_10201.kl_convergence_potential`,
    `Papers.arxiv_2609_10201.kl_convergence_potential_exactLocalSub`,
    `Papers.arxiv_2609_10201.summable_euclNorm_of_summable_prodNorm`.

## Source correspondence

- `arXiv_version_1.tex` (`arXiv:2609.10201v2`):
  - Section V (`ass:kl`, `eq:Psi_conf`, `eq:Psi_subdiff`, `lem:relerr_conf`, `thm:kl_conf`),
    Appendix F (`app:relerr_proof`), Appendix G (`app:kl_proof`), and Appendix H.3
    (`rem:exact_local_substitution`, building on `exactLocalCoupledIterate` in
    `LyapunovDescent`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped InnerProductSpace Topology Gradient

namespace Papers.arxiv_2609_10201

/-! ### Consensus transpose operator $\mathbf H^\top$ and tracking-penalty derivative -/

/-- Adjoint operator $\mathbf H^\top = (\mathbf 1_N \otimes I_d)^\top : \mathbb R^{Nd} \to
\mathbb R^d$ summing replica blocks across agents: $(\mathbf H^\top z)_\ell =
\sum_{i=1}^N z_{i,\ell}$. -/
def consensusTranspose (N : ℕ) {d : ℕ} (z : Fin N × Fin d → ℝ) : Fin d → ℝ :=
  fun l ↦ ∑ i : Fin N, z (i, l)

/-- Defining equation for `consensusTranspose`. -/
theorem consensusTranspose_def (N : ℕ) {d : ℕ} (z : Fin N × Fin d → ℝ) :
    consensusTranspose N z = fun l ↦ ∑ i : Fin N, z (i, l) := rfl

/-- Coordinate evaluation of `consensusTranspose N z`. -/
@[simp]
theorem consensusTranspose_apply (N : ℕ) {d : ℕ} (z : Fin N × Fin d → ℝ) (l : Fin d) :
    consensusTranspose N z l = ∑ i : Fin N, z (i, l) := rfl

@[simp]
theorem consensusTranspose_zero (N d : ℕ) :
    consensusTranspose N (0 : Fin N × Fin d → ℝ) = 0 := by
  ext l; simp

@[simp]
theorem consensusTranspose_sub (N : ℕ) {d : ℕ} (y z : Fin N × Fin d → ℝ) :
    consensusTranspose N (y - z) = consensusTranspose N y - consensusTranspose N z := by
  ext l; simp [Finset.sum_sub_distrib]

@[simp]
theorem consensusTranspose_smul (N : ℕ) {d : ℕ} (c : ℝ) (z : Fin N × Fin d → ℝ) :
    consensusTranspose N (c • z) = c • consensusTranspose N z := by
  ext l; simp [Finset.mul_sum]

/-- Inner-product adjointness between `consensusStack N` and `consensusTranspose N`:
$\langle \mathbf H v, z \rangle = \langle v, \mathbf H^\top z \rangle$. -/
theorem inner_toEucl_consensusStack (N : ℕ) {d : ℕ} (v : Fin d → ℝ)
    (z : Fin N × Fin d → ℝ) :
    ⟪toEucl (consensusStack N v), toEucl z⟫_ℝ =
      ⟪toEucl v, toEucl (consensusTranspose N z)⟫_ℝ := by
  rw [inner_toEucl, inner_toEucl, dotProduct, dotProduct, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp [consensusStack_def, consensusTranspose_apply, Finset.mul_sum]

private lemma sq_sum_fin_le (N : ℕ) (f : Fin N → ℝ) :
    (∑ i : Fin N, f i) ^ 2 ≤ (N : ℝ) * ∑ i : Fin N, (f i) ^ 2 := by
  have hnonneg : 0 ≤ ∑ i : Fin N, ∑ j : Fin N, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexpand :
      ∑ i : Fin N, ∑ j : Fin N, (f i - f j) ^ 2 =
        2 * (N : ℝ) * ∑ i : Fin N, (f i) ^ 2 - 2 * (∑ i : Fin N, f i) ^ 2 := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum, ← Finset.sum_mul, sq]
    ring
  linarith

/-- Euclidean operator-norm bound for $\mathbf H^\top$:
$\|\mathbf H^\top z\|_2 \le \sqrt{N}\,\|z\|_2$. -/
theorem norm_toEucl_consensusTranspose_le (N : ℕ) {d : ℕ} (z : Fin N × Fin d → ℝ) :
    ‖toEucl (consensusTranspose N z)‖ ≤ Real.sqrt (N : ℝ) * ‖toEucl z‖ := by
  have hsq : ‖toEucl (consensusTranspose N z)‖ ^ 2 ≤ (Real.sqrt (N : ℝ) * ‖toEucl z‖) ^ 2 := by
    rw [norm_toEucl_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N), norm_toEucl_sq,
      Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ ↦ ?_
    simpa [consensusTranspose_apply] using sq_sum_fin_le N (fun i ↦ z (i, l))
  have h1 : 0 ≤ ‖toEucl (consensusTranspose N z)‖ := norm_nonneg _
  have h2 : 0 ≤ Real.sqrt (N : ℝ) * ‖toEucl z‖ :=
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  nlinarith

/-- Canonical continuous linear functional on `E₁ × E₂` represented by `(w_u, w_s)` via the
product inner product `(du, ds) ↦ ⟪w_u, du⟫_ℝ + ⟪w_s, ds⟫_ℝ`. -/
noncomputable def prodDual {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [CompleteSpace E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    (w_u : E₁) (w_s : E₂) :
    (E₁ × E₂) →L[ℝ] ℝ :=
  (InnerProductSpace.toDual ℝ E₁ w_u).comp (.fst ℝ E₁ E₂) +
    (InnerProductSpace.toDual ℝ E₂ w_s).comp (.snd ℝ E₁ E₂)

/-- Defining equation for `prodDual`. -/
theorem prodDual_def {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [CompleteSpace E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    (w_u : E₁) (w_s : E₂) :
    prodDual w_u w_s =
      (InnerProductSpace.toDual ℝ E₁ w_u).comp (.fst ℝ E₁ E₂) +
        (InnerProductSpace.toDual ℝ E₂ w_s).comp (.snd ℝ E₁ E₂) := rfl

/-- Evaluation of `prodDual w_u w_s` at `(du, ds)`. -/
@[simp]
theorem prodDual_apply {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [CompleteSpace E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    (w_u : E₁) (w_s : E₂) (du : E₁) (ds : E₂) :
    prodDual w_u w_s (du, ds) = ⟪w_u, du⟫_ℝ + ⟪w_s, ds⟫_ℝ := rfl

@[simp]
theorem prodDual_zero (E₁ E₂ : Type*) [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [CompleteSpace E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂] :
    prodDual (0 : E₁) (0 : E₂) = 0 :=
  ContinuousLinearMap.ext fun ⟨du, ds⟩ ↦ by simp

private lemma prodDual_sub {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [CompleteSpace E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    (w₁ u₁ : E₁) (w₂ u₂ : E₂) :
    prodDual w₁ w₂ - prodDual u₁ u₂ = prodDual (w₁ - u₁) (w₂ - u₂) :=
  ContinuousLinearMap.ext fun ⟨du, ds⟩ ↦ by
    simp [inner_sub_left]
    ring

private lemma norm_prodDual_le {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [CompleteSpace E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    (w_u : E₁) (w_s : E₂) :
    ‖prodDual w_u w_s‖ ≤ ‖w_u‖ + ‖w_s‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (add_nonneg (norm_nonneg w_u) (norm_nonneg w_s)) ?_
  rintro ⟨du, ds⟩
  rw [prodDual_apply, Real.norm_eq_abs]
  have h1 : |⟪w_u, du⟫_ℝ| ≤ ‖w_u‖ * ‖(du, ds)‖ :=
    (abs_real_inner_le_norm w_u du).trans
      (mul_le_mul_of_nonneg_left (norm_fst_le (du, ds)) (norm_nonneg w_u))
  have h2 : |⟪w_s, ds⟫_ℝ| ≤ ‖w_s‖ * ‖(du, ds)‖ :=
    (abs_real_inner_le_norm w_s ds).trans
      (mul_le_mul_of_nonneg_left (norm_snd_le (du, ds)) (norm_nonneg w_s))
  calc |⟪w_u, du⟫_ℝ + ⟪w_s, ds⟫_ℝ| ≤ |⟪w_u, du⟫_ℝ| + |⟪w_s, ds⟫_ℝ| := abs_add_le _ _
    _ ≤ ‖w_u‖ * ‖(du, ds)‖ + ‖w_s‖ * ‖(du, ds)‖ := add_le_add h1 h2
    _ = (‖w_u‖ + ‖w_s‖) * ‖(du, ds)‖ := by ring

private noncomputable def consensusCLM (N d : ℕ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin N × Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ toEucl (consensusStack N u.ofLp)
      map_add' := fun u v ↦ by ext ⟨i, l⟩; simp [consensusStack_def]
      map_smul' := fun c u ↦ by ext ⟨i, l⟩; simp [consensusStack_def] }

private noncomputable def trackingResidualCLM (N d : ℕ) :
    (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin N × Fin d)) →L[ℝ]
      EuclideanSpace ℝ (Fin N × Fin d) :=
  ContinuousLinearMap.snd ℝ _ _ - (consensusCLM N d).comp (ContinuousLinearMap.fst ℝ _ _)

private lemma trackingResidualCLM_apply (N d : ℕ)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin N × Fin d)) :
    trackingResidualCLM N d p = p.2 - toEucl (consensusStack N p.1.ofLp) := rfl

private lemma hasFDerivAt_trackingPenalty (N d : ℕ) (κ_s : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (s : EuclideanSpace ℝ (Fin N × Fin d)) :
    HasFDerivAt
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin N × Fin d) ↦
        (κ_s / 2) * ‖p.2 - toEucl (consensusStack N p.1.ofLp)‖ ^ 2)
      (prodDual
        (κ_s • toEucl (consensusTranspose N (consensusStack N u.ofLp - s.ofLp)))
        (κ_s • (s - toEucl (consensusStack N u.ofLp))))
      (u, s) := by
  let L := trackingResidualCLM N d
  have hL_lin : ∀ a b, L (a + b) = L a + L b := fun a b ↦ L.map_add a b
  have hderiv_eq : ∀ du ds,
      prodDual
        (κ_s • toEucl (consensusTranspose N (consensusStack N u.ofLp - s.ofLp)))
        (κ_s • (s - toEucl (consensusStack N u.ofLp))) (du, ds) =
      κ_s * ⟪L (u, s), L (du, ds)⟫_ℝ := by
    intro du ds
    rw [prodDual_apply, real_inner_smul_left, real_inner_smul_left]
    have hL_us : L (u, s) = s - toEucl (consensusStack N u.ofLp) := rfl
    have hL_d : L (du, ds) = ds - toEucl (consensusStack N du.ofLp) := rfl
    rw [hL_us, hL_d, inner_sub_right]
    have hadj : ⟪s - toEucl (consensusStack N u.ofLp), toEucl (consensusStack N du.ofLp)⟫_ℝ =
        ⟪toEucl (consensusTranspose N (s.ofLp - consensusStack N u.ofLp)), du⟫_ℝ := by
      rw [real_inner_comm]
      have hsub : s - toEucl (consensusStack N u.ofLp) =
          toEucl (s.ofLp - consensusStack N u.ofLp) := by
        ext p; simp
      rw [hsub, inner_toEucl_consensusStack]
      exact real_inner_comm _ _
    have hneg :
        toEucl (consensusTranspose N (consensusStack N u.ofLp - s.ofLp)) =
          -toEucl (consensusTranspose N (s.ofLp - consensusStack N u.ofLp)) := by
      have hsub : consensusStack N u.ofLp - s.ofLp = -(s.ofLp - consensusStack N u.ofLp) := by
        abel
      rw [hsub]
      ext l
      simp
    rw [hadj, hneg, inner_neg_left]
    ring
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hrem : ∀ h : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin N × Fin d),
      (κ_s / 2) * ‖L ((u, s) + h)‖ ^ 2 - (κ_s / 2) * ‖L (u, s)‖ ^ 2 -
        prodDual
          (κ_s • toEucl (consensusTranspose N (consensusStack N u.ofLp - s.ofLp)))
          (κ_s • (s - toEucl (consensusStack N u.ofLp))) h =
      (κ_s / 2) * ‖L h‖ ^ 2 := by
    rintro ⟨du, ds⟩
    rw [hderiv_eq du ds, hL_lin (u, s) (du, ds), norm_add_sq_real]
    ring
  have hquad :
      (fun h : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin N × Fin d) ↦
        (κ_s / 2) * ‖L ((u, s) + h)‖ ^ 2 - (κ_s / 2) * ‖L (u, s)‖ ^ 2 -
          prodDual
            (κ_s • toEucl (consensusTranspose N (consensusStack N u.ofLp - s.ofLp)))
            (κ_s • (s - toEucl (consensusStack N u.ofLp))) h) =
      fun h ↦ (κ_s / 2) * ‖L h‖ ^ 2 := funext hrem
  change (fun h : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin N × Fin d) ↦
      (κ_s / 2) * ‖L ((u, s) + h)‖ ^ 2 - (κ_s / 2) * ‖L (u, s)‖ ^ 2 -
        prodDual
          (κ_s • toEucl (consensusTranspose N (consensusStack N u.ofLp - s.ofLp)))
          (κ_s • (s - toEucl (consensusStack N u.ofLp))) h) =o[𝓝 0]
    (fun h ↦ h)
  rw [hquad, Asymptotics.isLittleO_iff]
  intro c hc
  let M : ℝ := |κ_s / 2| * ‖L‖ ^ 2 + 1
  have hM : 0 < M := by positivity
  filter_upwards [Metric.ball_mem_nhds
    (0 : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin N × Fin d)) (div_pos hc hM)] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_norm]
  have hLh : ‖L h‖ ^ 2 ≤ (‖L‖ * ‖h‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm h) 2
  calc |κ_s / 2| * ‖L h‖ ^ 2 ≤ |κ_s / 2| * (‖L‖ * ‖h‖) ^ 2 :=
        mul_le_mul_of_nonneg_left hLh (abs_nonneg _)
    _ = (|κ_s / 2| * ‖L‖ ^ 2) * ‖h‖ * ‖h‖ := by ring
    _ ≤ M * ‖h‖ * ‖h‖ := by
        have h1 : |κ_s / 2| * ‖L‖ ^ 2 ≤ M := by dsimp [M]; linarith
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h1 (norm_nonneg h)) (norm_nonneg h)
    _ ≤ M * (c / M) * ‖h‖ := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hh.le hM.le) (norm_nonneg h)
    _ = c * ‖h‖ := by field_simp [hM.ne']

private lemma contDiff_trackingPenalty (N d : ℕ) (κ_s : ℝ) :
    ContDiff ℝ 1
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin N × Fin d) ↦
        (κ_s / 2) * ‖q.2 - toEucl (consensusStack N q.1.ofLp)‖ ^ 2) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun q ↦ (hasFDerivAt_trackingPenalty N d κ_s q.1 q.2).differentiableAt, ?_⟩
  have hfderiv_eq :
      fderiv ℝ
        (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin N × Fin d) ↦
          (κ_s / 2) * ‖q.2 - toEucl (consensusStack N q.1.ofLp)‖ ^ 2) =
      fun q ↦
        prodDual
          (κ_s • toEucl (consensusTranspose N (consensusStack N q.1.ofLp - q.2.ofLp)))
          (κ_s • (q.2 - toEucl (consensusStack N q.1.ofLp))) :=
    funext fun q ↦ (hasFDerivAt_trackingPenalty N d κ_s q.1 q.2).fderiv
  rw [hfderiv_eq]
  let A : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin N × Fin d)) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin N × Fin d)) →L[ℝ] ℝ :=
    { toFun := fun q ↦
        prodDual
          (κ_s • toEucl (consensusTranspose N (consensusStack N q.1.ofLp - q.2.ofLp)))
          (κ_s • (q.2 - toEucl (consensusStack N q.1.ofLp)))
      map_add' := fun p q ↦ ContinuousLinearMap.ext fun ⟨du, ds⟩ ↦ by
        simp only [prodDual_apply, add_apply]
        have h1 : ∀ l : Fin d,
            ∑ i : Fin N, (p.1.ofLp l + q.1.ofLp l - (p.2.ofLp (i, l) + q.2.ofLp (i, l))) =
              (∑ i : Fin N, (p.1.ofLp l - p.2.ofLp (i, l))) +
                (∑ i : Fin N, (q.1.ofLp l - q.2.ofLp (i, l))) := fun l ↦ by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
        have h2 :
            toEucl (consensusTranspose N
              (consensusStack N (p + q).1.ofLp - (p + q).2.ofLp)) =
            toEucl (consensusTranspose N (consensusStack N p.1.ofLp - p.2.ofLp)) +
              toEucl (consensusTranspose N (consensusStack N q.1.ofLp - q.2.ofLp)) := by
          ext l; exact h1 l
        have h3 :
            (p + q).2 - toEucl (consensusStack N (p + q).1.ofLp) =
              (p.2 - toEucl (consensusStack N p.1.ofLp)) +
                (q.2 - toEucl (consensusStack N q.1.ofLp)) := by
          ext ⟨i, l⟩; simp [consensusStack_def]; ring
        rw [h2, h3, smul_add, smul_add, inner_add_left, inner_add_left]
        ring
      map_smul' := fun c p ↦ ContinuousLinearMap.ext fun ⟨du, ds⟩ ↦ by
        simp only [prodDual_apply, smul_apply, smul_eq_mul, RingHom.id_apply]
        have h1 :
            toEucl (consensusTranspose N (consensusStack N (c • p).1.ofLp - (c • p).2.ofLp)) =
              c • toEucl (consensusTranspose N (consensusStack N p.1.ofLp - p.2.ofLp)) := by
          ext l
          simp [consensusStack_def, Finset.mul_sum, mul_sub]
          ring
        have h2 :
            (c • p).2 - toEucl (consensusStack N (c • p).1.ofLp) =
              c • (p.2 - toEucl (consensusStack N p.1.ofLp)) := by
          ext ⟨i, l⟩
          simp [consensusStack_def, mul_sub]
        rw [h1, h2]
        simp only [real_inner_smul_left]
        ring }
  exact A.continuous_of_finiteDimensional

/-! ### Limiting subdifferential characterization (`eq:Psi_subdiff`) -/

private lemma charIndicator_prod_univ_eq {E₁ E₂ : Type*} (U : Set E₁) (p : E₁ × E₂) :
    VariationalAnalysis.charIndicator (U ×ˢ (Set.univ : Set E₂)) p =
      Optimization.erealIndicator U p.1 := by
  by_cases hu : p.1 ∈ U <;> simp [hu]

/-- **Limiting subdifferential of the composite Lyapunov potential (`eq:Psi_subdiff`)**:
For any closed convex set $\mathcal U \subseteq \mathbb R^d$, $u \in \mathcal U$, $\mathbf s \in
\mathbb R^{Nd}$, and $C^1$ function $F$, $(w_u, w_s) \in \partial\Psi(u, \mathbf s)$ iff
$w_u - (\nabla F(u) + \kappa_s \mathbf H^\top(\mathbf H u - \mathbf s)) \in N_{\mathcal U}(u)$
and $w_s = \kappa_s(\mathbf s - \mathbf H u)$. -/
theorem mem_limitingSubdiff_lyapunovPsi_iff {N d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (_hU_cl : IsClosed U) (hU_conv : Convex ℝ U)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (κ_s : ℝ)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ U) (hF : ContDiffAt ℝ 1 F u)
    (s : EuclideanSpace ℝ (Fin N × Fin d))
    (w_u : EuclideanSpace ℝ (Fin d)) (w_s : EuclideanSpace ℝ (Fin N × Fin d)) :
    prodDual w_u w_s ∈
      VariationalAnalysis.limitingSubdiff (lyapunovPsi U F κ_s) (u, s) ↔
        w_u - (∇ F u + κ_s • toEucl (consensusTranspose N (consensusStack N u.ofLp - s.ofLp))) ∈
          Optimization.normalCone U u ∧
        w_s = κ_s • (s - toEucl (consensusStack N u.ofLp)) := by
  let E₁ := EuclideanSpace ℝ (Fin d)
  let E₂ := EuclideanSpace ℝ (Fin N × Fin d)
  let G : E₁ × E₂ → ℝ := fun p ↦ F p.1 + (κ_s / 2) * ‖p.2 - toEucl (consensusStack N p.1.ofLp)‖ ^ 2
  have hF_diff : DifferentiableAt ℝ F u := hF.differentiableAt one_ne_zero
  have hF_fderiv : HasFDerivAt (fun p : E₁ × E₂ ↦ F p.1) (prodDual (∇ F u) 0) (u, s) := by
    have hg : HasFDerivAt F (InnerProductSpace.toDual ℝ E₁ (∇ F u)) u :=
      hF_diff.hasGradientAt.hasFDerivAt
    have h1 := hg.comp (u, s) (ContinuousLinearMap.fst ℝ E₁ E₂).hasFDerivAt
    have h2 :
        (InnerProductSpace.toDual ℝ E₁ (∇ F u)).comp (ContinuousLinearMap.fst ℝ E₁ E₂) =
          prodDual (∇ F u) 0 :=
      ContinuousLinearMap.ext fun ⟨du, ds⟩ ↦ by simp
    rwa [h2] at h1
  have hG_fderiv : HasFDerivAt G
      (prodDual
        (∇ F u + κ_s • toEucl (consensusTranspose N (consensusStack N u.ofLp - s.ofLp)))
        (κ_s • (s - toEucl (consensusStack N u.ofLp))))
      (u, s) := by
    have h1 := HasFDerivAt.add hF_fderiv (hasFDerivAt_trackingPenalty N d κ_s u s)
    have h2 :
        prodDual (∇ F u) 0 +
            prodDual
              (κ_s • toEucl (consensusTranspose N (consensusStack N u.ofLp - s.ofLp)))
              (κ_s • (s - toEucl (consensusStack N u.ofLp))) =
          prodDual
            (∇ F u + κ_s • toEucl (consensusTranspose N (consensusStack N u.ofLp - s.ofLp)))
            (κ_s • (s - toEucl (consensusStack N u.ofLp))) :=
      ContinuousLinearMap.ext fun ⟨du, ds⟩ ↦ by simp [inner_add_left]; ring
    rwa [h2] at h1
  have hG_c1 : ContDiffAt ℝ 1 G (u, s) :=
    (hF.comp (u, s) (contDiff_fst (𝕜 := ℝ) (E := E₁) (F := E₂)).contDiffAt).add
      ((contDiff_trackingPenalty N d κ_s).contDiffAt)
  have hpsi_eq : lyapunovPsi U F κ_s =
      fun p : E₁ × E₂ ↦ VariationalAnalysis.charIndicator (U ×ˢ (Set.univ : Set E₂)) p +
        (G p : EReal) := by
    ext p
    rw [lyapunovPsi_def, charIndicator_prod_univ_eq, EReal.coe_add]
    ac_rfl
  rw [hpsi_eq, VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_contDiffAt hG_c1,
    hG_fderiv.fderiv, prodDual_sub,
    VariationalAnalysis.mem_limitingSubdiff_charIndicator_iff_mem_limitingNormalCone
      (Set.mk_mem_prod hu (Set.mem_univ s)),
    VariationalAnalysis.limitingNormalCone_eq_frechetNormalCone_of_convex
      (hU_conv.prod convex_univ) (Set.mk_mem_prod hu (Set.mem_univ s)),
    VariationalAnalysis.mem_frechetNormalCone_iff_of_convex
      (hU_conv.prod convex_univ) (Set.mk_mem_prod hu (Set.mem_univ s))]
  set v_u : E₁ :=
    w_u - (∇ F u + κ_s • toEucl (consensusTranspose N (consensusStack N u.ofLp - s.ofLp)))
  set v_s : E₂ := w_s - κ_s • (s - toEucl (consensusStack N u.ofLp))
  constructor
  · intro hall
    have hvs0 : v_s = 0 := by
      have h1 := hall (u, s + v_s) (Set.mk_mem_prod hu (Set.mem_univ _))
      change prodDual v_u v_s (u - u, s + v_s - s) ≤ 0 at h1
      rw [prodDual_apply] at h1
      simp only [sub_self, inner_zero_right, add_sub_cancel_left, zero_add,
        real_inner_self_eq_norm_sq] at h1
      have hnorm0 : ‖v_s‖ = 0 := by nlinarith [sq_nonneg ‖v_s‖, norm_nonneg v_s]
      exact norm_eq_zero.mp hnorm0
    refine ⟨⟨hu, fun y hy ↦ ?_⟩, sub_eq_zero.mp hvs0⟩
    have h2 := hall (y, s) (Set.mk_mem_prod hy (Set.mem_univ s))
    change prodDual v_u v_s (y - u, s - s) ≤ 0 at h2
    rw [prodDual_apply] at h2
    simpa using h2
  · rintro ⟨hnc, hws⟩ ⟨y, t⟩ ⟨hy, _⟩
    change prodDual v_u v_s (y - u, t - s) ≤ 0
    rw [prodDual_apply]
    dsimp only [v_s]
    rw [sub_eq_zero.mpr hws, inner_zero_left, add_zero]
    exact hnc.2 y hy

/-- Zero-subgradient specialization of `mem_limitingSubdiff_lyapunovPsi_iff` for $\kappa_s > 0$:
$0 \in \partial\Psi(u, \mathbf s)$ at $u \in \mathcal U$ iff $-\nabla F(u) \in N_{\mathcal U}(u)$
and $\mathbf s = \mathbf 1_N \otimes u$. -/
theorem zero_mem_limitingSubdiff_lyapunovPsi_iff {N d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU_cl : IsClosed U) (hU_conv : Convex ℝ U)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {κ_s : ℝ} (hκ : 0 < κ_s)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ U) (hF : ContDiffAt ℝ 1 F u)
    (s : EuclideanSpace ℝ (Fin N × Fin d)) :
    (0 : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin N × Fin d)) →L[ℝ] ℝ) ∈
      VariationalAnalysis.limitingSubdiff (lyapunovPsi U F κ_s) (u, s) ↔
        -∇ F u ∈ Optimization.normalCone U u ∧ s = toEucl (consensusStack N u.ofLp) := by
  rw [← prodDual_zero (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin N × Fin d)),
    mem_limitingSubdiff_lyapunovPsi_iff hU_cl hU_conv κ_s hu hF s 0 0]
  constructor
  · rintro ⟨hnc, hws⟩
    have hs_eq : s = toEucl (consensusStack N u.ofLp) := by
      have hsmul : κ_s • (s - toEucl (consensusStack N u.ofLp)) = 0 := hws.symm
      rcases smul_eq_zero.mp hsmul with rfl | hsub
      · exact False.elim (hκ.ne' rfl)
      · exact sub_eq_zero.mp hsub
    have hcons0 : consensusStack N u.ofLp - s.ofLp = 0 := by
      rw [hs_eq]; ext p; simp
    rw [hcons0, consensusTranspose_zero, toEucl_zero, smul_zero, add_zero, zero_sub] at hnc
    exact ⟨hnc, hs_eq⟩
  · rintro ⟨hnc, hs_eq⟩
    have hcons0 : consensusStack N u.ofLp - s.ofLp = 0 := by
      rw [hs_eq]; ext p; simp
    refine ⟨?_, ?_⟩
    · rw [hcons0, consensusTranspose_zero, toEucl_zero, smul_zero, add_zero, zero_sub]
      exact hnc
    · rw [hs_eq, sub_self, smul_zero]

/-! ### Relative error bound (`lem:relerr_conf`, Appendix F & `rem:exact_local_substitution`) -/

private lemma normalCone_step_of_metricProj {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {U : Set H} (hne : U.Nonempty)
    (hcl : IsClosed U) (hconv : Convex ℝ U) {η : ℝ} (hη : 0 < η)
    (u_curr g_hat : H) :
    let u_next := Optimization.metricProj U (u_curr - η • g_hat)
    η⁻¹ • (u_curr - u_next) - g_hat ∈ Optimization.normalCone U u_next := by
  intro u_next
  have hu_mem : u_next ∈ U := Optimization.metricProj_mem hne hcl hconv _
  have hnc : u_curr - u_next - η • g_hat ∈ Optimization.normalCone U u_next := by
    refine ⟨hu_mem, fun y hy ↦ ?_⟩
    have hopt := Optimization.inner_sub_metricProj_le_zero hne hcl hconv (u_curr - η • g_hat) hy
    have heq : (u_curr - η • g_hat) - u_next = u_curr - u_next - η • g_hat := by abel
    rwa [heq] at hopt
  have hsmul := Optimization.smul_mem_normalCone (inv_pos.mpr hη).le hnc
  rwa [smul_sub, smul_smul, inv_mul_cancel₀ hη.ne', one_smul] at hsmul

private lemma relative_error_bound_of_step {N d : ℕ} {G : SimpleGraph (Fin N)}
    [DecidableRel G.Adj] (P : SelectorPartition N d) {α : ℝ}
    (hσ : dliContractionFactor G P α < 1)
    {U_block : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (P.blockDim i)))}
    (hne : ∀ i, (U_block i).Nonempty) (hcomp : ∀ i, IsCompact (U_block i))
    (hconv : ∀ i, Convex ℝ (U_block i))
    (g_block : ∀ i : Fin N, EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (P.blockDim i)))
    (L_block : Fin N → ℝ)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {L_g : ℝ}
    (hF_c1 : ContDiff ℝ 1 F)
    (hF_grad : ∀ u ∈ jointFeasibleSet P U_block, ∇ F u = globalCoordMap P g_block u)
    (hF_lip : ∀ x ∈ jointFeasibleSet P U_block, ∀ y ∈ jointFeasibleSet P U_block,
      ‖∇ F x - ∇ F y‖ ≤ L_g * ‖x - y‖)
    {T : ℕ} (hT : 1 ≤ T) {η : ℝ} (hη : 0 < η) (κ_s : ℝ)
    (u : ℕ → EuclideanSpace ℝ (Fin d)) (s : ℕ → Fin N × Fin d → ℝ)
    (g_hat : ℕ → EuclideanSpace ℝ (Fin d))
    (hu₀ : u 0 ∈ jointFeasibleSet P U_block)
    (hu_step : ∀ k : ℕ,
      u (k + 1) = Optimization.metricProj (jointFeasibleSet P U_block) (u k - η • g_hat k))
    (hs_step : ∀ k : ℕ,
      s (k + 1) = dliInnerRun G P α T (fun i ↦ (toBlockEucl P i (u k)).ofLp) (s k))
    (hmismatch : ∀ k : ℕ,
      ‖g_hat k - globalCoordMap P g_block (u k)‖ ≤
        maxBlockLip L_block * ‖toEucl (s (k + 1) - consensusStack N (u k).ofLp)‖) :
    let U := jointFeasibleSet P U_block
    let ξ : ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin N × Fin d) :=
      fun k ↦ (u k, toEucl (s k))
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ,
      ∃ w ∈ VariationalAnalysis.limitingSubdiff (lyapunovPsi U F κ_s) (ξ (k + 1)),
        ‖w‖ ≤ C * (‖u (k + 1) - u k‖ + ‖toEucl (s (k + 1)) - toEucl (s k)‖) ∧
        ‖w‖ ≤ (2 * C) * ‖ξ (k + 1) - ξ k‖ := by
  intro U ξ
  have hcl : ∀ i, IsClosed (U_block i) := fun i ↦ (hcomp i).isClosed
  have hU_ne : U.Nonempty := jointFeasibleSet_nonempty P hne
  have hU_cl : IsClosed U := jointFeasibleSet_isClosed P hcl
  have hU_conv : Convex ℝ U := jointFeasibleSet_convex P hconv
  have hu_mem : ∀ k : ℕ, u k ∈ U := by
    intro k
    induction k with
    | zero => exact hu₀
    | succ k _ =>
      rw [hu_step k]
      exact Optimization.metricProj_mem hU_ne hU_cl hU_conv _
  set σ := dliContractionFactor G P α
  set L_blk := maxBlockLip L_block
  set r_T : ℝ := σ ^ T / (1 - σ ^ T)
  have hσ₀ : 0 ≤ σ := dliContractionFactor_nonneg G P α
  have hr_T_nonneg : 0 ≤ r_T :=
    div_nonneg (pow_nonneg hσ₀ T) (sub_nonneg.mpr (pow_le_one₀ hσ₀ hσ.le))
  let C_u : ℝ := η⁻¹ + |L_g| + |κ_s| * Real.sqrt (N : ℝ) * (Real.sqrt (N : ℝ) + 1)
  let C_e : ℝ := L_blk + |κ_s| * Real.sqrt (N : ℝ) + |κ_s|
  let C : ℝ := C_u + C_e * r_T + 1
  have hC_pos : 0 < C := by
    have h1 : 0 ≤ C_u := by dsimp [C_u]; positivity
    have h2 : 0 ≤ C_e := by
      have hL : 0 ≤ L_blk := maxBlockLip_nonneg L_block
      dsimp [C_e]; positivity
    dsimp [C]; linarith [mul_nonneg h2 hr_T_nonneg]
  refine ⟨C, hC_pos, fun k ↦ ?_⟩
  let du := u (k + 1) - u k
  let ds := toEucl (s (k + 1)) - toEucl (s k)
  let e_T := s (k + 1) - consensusStack N (u k).ofLp
  let w_u : EuclideanSpace ℝ (Fin d) :=
    ∇ F (u (k + 1)) +
      κ_s • toEucl (consensusTranspose N (consensusStack N (u (k + 1)).ofLp - s (k + 1))) +
      η⁻¹ • (u k - u (k + 1)) - g_hat k
  let w_s : EuclideanSpace ℝ (Fin N × Fin d) :=
    κ_s • (toEucl (s (k + 1)) - toEucl (consensusStack N (u (k + 1)).ofLp))
  let w := prodDual w_u w_s
  have hw_mem : w ∈ VariationalAnalysis.limitingSubdiff (lyapunovPsi U F κ_s) (ξ (k + 1)) := by
    rw [mem_limitingSubdiff_lyapunovPsi_iff hU_cl hU_conv κ_s (hu_mem (k + 1))
      (hF_c1.contDiffAt) (toEucl (s (k + 1))) w_u w_s]
    refine ⟨?_, rfl⟩
    have hsub : w_u -
        (∇ F (u (k + 1)) +
          κ_s • toEucl (consensusTranspose N
            (consensusStack N (u (k + 1)).ofLp - (toEucl (s (k + 1))).ofLp))) =
        η⁻¹ • (u k - u (k + 1)) - g_hat k := by
      have hof : (toEucl (s (k + 1))).ofLp = s (k + 1) := rfl
      rw [hof]
      dsimp [w_u]
      abel
    rw [hsub]
    have hproj := normalCone_step_of_metricProj hU_ne hU_cl hU_conv hη (u k) (g_hat k)
    dsimp only at hproj
    rwa [← hu_step k] at hproj
  have heT_bound : ‖toEucl e_T‖ ≤ r_T * ‖ds‖ := by
    have h := norm_terminal_error_le_ratio_mul_sub G P hσ hT (u k) (s k)
    dsimp only at h
    rw [← hs_step k] at h
    exact h
  have hres_eq :
      toEucl (s (k + 1)) - toEucl (consensusStack N (u (k + 1)).ofLp) =
        toEucl e_T - toEucl (consensusStack N du.ofLp) := by
    rw [← toEucl_sub, ← toEucl_sub, outer_error_warmstart N (s (k + 1)) (u k).ofLp (u (k + 1)).ofLp]
    rfl
  have hres_norm :
      ‖toEucl (s (k + 1)) - toEucl (consensusStack N (u (k + 1)).ofLp)‖ ≤
        ‖toEucl e_T‖ + Real.sqrt (N : ℝ) * ‖du‖ := by
    rw [hres_eq]
    calc ‖toEucl e_T - toEucl (consensusStack N du.ofLp)‖ ≤
          ‖toEucl e_T‖ + ‖toEucl (consensusStack N du.ofLp)‖ := norm_sub_le _ _
      _ = ‖toEucl e_T‖ + Real.sqrt (N : ℝ) * ‖du‖ := by
          rw [norm_toEucl_consensusStack]
          rfl
  have hwu_split :
      w_u = (∇ F (u (k + 1)) - ∇ F (u k)) - (g_hat k - globalCoordMap P g_block (u k)) +
        κ_s • toEucl (consensusTranspose N (consensusStack N (u (k + 1)).ofLp - s (k + 1))) -
        η⁻¹ • du := by
    have hgk : ∇ F (u k) = globalCoordMap P g_block (u k) := hF_grad (u k) (hu_mem k)
    dsimp [w_u, du]
    rw [← hgk, ← neg_sub (u (k + 1)) (u k), smul_neg]
    abel
  have hwu_norm :
      ‖w_u‖ ≤ |L_g| * ‖du‖ + L_blk * ‖toEucl e_T‖ +
        |κ_s| * Real.sqrt (N : ℝ) * (‖toEucl e_T‖ + Real.sqrt (N : ℝ) * ‖du‖) +
        η⁻¹ * ‖du‖ := by
    rw [hwu_split]
    have h1 : ‖∇ F (u (k + 1)) - ∇ F (u k)‖ ≤ |L_g| * ‖du‖ :=
      (hF_lip (u (k + 1)) (hu_mem (k + 1)) (u k) (hu_mem k)).trans
        (mul_le_mul_of_nonneg_right (le_abs_self L_g) (norm_nonneg du))
    have h2 : ‖g_hat k - globalCoordMap P g_block (u k)‖ ≤ L_blk * ‖toEucl e_T‖ := hmismatch k
    have h3 :
        ‖κ_s • toEucl (consensusTranspose N (consensusStack N (u (k + 1)).ofLp - s (k + 1)))‖ ≤
          |κ_s| * Real.sqrt (N : ℝ) * (‖toEucl e_T‖ + Real.sqrt (N : ℝ) * ‖du‖) := by
      rw [norm_smul, Real.norm_eq_abs, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg κ_s)
      have htr_norm :
          ‖toEucl (consensusTranspose N (consensusStack N (u (k + 1)).ofLp - s (k + 1)))‖ ≤
            Real.sqrt (N : ℝ) *
              ‖toEucl (s (k + 1)) - toEucl (consensusStack N (u (k + 1)).ofLp)‖ := by
        have h1' :
            toEucl (consensusTranspose N (consensusStack N (u (k + 1)).ofLp - s (k + 1))) =
              -toEucl (consensusTranspose N (s (k + 1) - consensusStack N (u (k + 1)).ofLp)) := by
          ext l; simp
        rw [h1', norm_neg, ← toEucl_sub]
        exact norm_toEucl_consensusTranspose_le N _
      exact htr_norm.trans (mul_le_mul_of_nonneg_left hres_norm (Real.sqrt_nonneg _))
    have h4 : ‖η⁻¹ • du‖ = η⁻¹ * ‖du‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hη).le]
    calc ‖(∇ F (u (k + 1)) - ∇ F (u k)) - (g_hat k - globalCoordMap P g_block (u k)) +
            κ_s • toEucl (consensusTranspose N (consensusStack N (u (k + 1)).ofLp - s (k + 1))) -
            η⁻¹ • du‖
        ≤ ‖(∇ F (u (k + 1)) - ∇ F (u k)) - (g_hat k - globalCoordMap P g_block (u k)) +
            κ_s • toEucl (consensusTranspose N (consensusStack N (u (k + 1)).ofLp - s (k + 1)))‖ +
          ‖η⁻¹ • du‖ := norm_sub_le _ _
      _ ≤ ‖(∇ F (u (k + 1)) - ∇ F (u k)) - (g_hat k - globalCoordMap P g_block (u k))‖ +
          ‖κ_s • toEucl (consensusTranspose N (consensusStack N (u (k + 1)).ofLp - s (k + 1)))‖ +
          ‖η⁻¹ • du‖ := by gcongr; exact norm_add_le _ _
      _ ≤ ‖∇ F (u (k + 1)) - ∇ F (u k)‖ + ‖g_hat k - globalCoordMap P g_block (u k)‖ +
          ‖κ_s • toEucl (consensusTranspose N (consensusStack N (u (k + 1)).ofLp - s (k + 1)))‖ +
          ‖η⁻¹ • du‖ := by gcongr; exact norm_sub_le _ _
      _ ≤ |L_g| * ‖du‖ + L_blk * ‖toEucl e_T‖ +
          |κ_s| * Real.sqrt (N : ℝ) * (‖toEucl e_T‖ + Real.sqrt (N : ℝ) * ‖du‖) +
          η⁻¹ * ‖du‖ := by linarith
  have hws_norm : ‖w_s‖ ≤ |κ_s| * (‖toEucl e_T‖ + Real.sqrt (N : ℝ) * ‖du‖) := by
    dsimp [w_s]
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hres_norm (abs_nonneg κ_s)
  have hw_norm : ‖w‖ ≤ ‖w_u‖ + ‖w_s‖ := norm_prodDual_le w_u w_s
  have hCe_nonneg : 0 ≤ C_e := by
    have hL : 0 ≤ L_blk := maxBlockLip_nonneg L_block
    dsimp [C_e]; positivity
  have hbound_sum : ‖w‖ ≤ C * (‖du‖ + ‖ds‖) := by
    have h1 : ‖w‖ ≤ C_u * ‖du‖ + C_e * ‖toEucl e_T‖ := by
      have hlin : C_u * ‖du‖ + C_e * ‖toEucl e_T‖ =
          (|L_g| * ‖du‖ + L_blk * ‖toEucl e_T‖ +
            |κ_s| * Real.sqrt (N : ℝ) * (‖toEucl e_T‖ + Real.sqrt (N : ℝ) * ‖du‖) +
            η⁻¹ * ‖du‖) +
          |κ_s| * (‖toEucl e_T‖ + Real.sqrt (N : ℝ) * ‖du‖) := by
        dsimp [C_u, C_e]; ring
      linarith
    have h2 : C_e * ‖toEucl e_T‖ ≤ (C_e * r_T) * ‖ds‖ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left heT_bound hCe_nonneg
    have hdu_nonneg : 0 ≤ ‖du‖ := norm_nonneg _
    have hds_nonneg : 0 ≤ ‖ds‖ := norm_nonneg _
    have hCu_le : C_u ≤ C := by dsimp [C]; linarith [mul_nonneg hCe_nonneg hr_T_nonneg]
    have hCe_le : C_e * r_T ≤ C := by
      have hCu0 : 0 ≤ C_u := by dsimp [C_u]; positivity
      dsimp [C]; linarith
    calc ‖w‖ ≤ C_u * ‖du‖ + C_e * ‖toEucl e_T‖ := h1
      _ ≤ C_u * ‖du‖ + (C_e * r_T) * ‖ds‖ := by linarith
      _ ≤ C * ‖du‖ + C * ‖ds‖ := add_le_add
          (mul_le_mul_of_nonneg_right hCu_le hdu_nonneg)
          (mul_le_mul_of_nonneg_right hCe_le hds_nonneg)
      _ = C * (‖du‖ + ‖ds‖) := by ring
  refine ⟨w, hw_mem, hbound_sum, ?_⟩
  have h1 : ‖du‖ ≤ ‖ξ (k + 1) - ξ k‖ := norm_fst_le (ξ (k + 1) - ξ k)
  have h2 : ‖ds‖ ≤ ‖ξ (k + 1) - ξ k‖ := norm_snd_le (ξ (k + 1) - ξ k)
  calc ‖w‖ ≤ C * (‖du‖ + ‖ds‖) := hbound_sum
    _ ≤ C * (‖ξ (k + 1) - ξ k‖ + ‖ξ (k + 1) - ξ k‖) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 h2) hC_pos.le
    _ = (2 * C) * ‖ξ (k + 1) - ξ k‖ := by ring

/-- **Lemma 2 (`lem:relerr_conf`, Relative error bound)**: Under Lemma 1 ($\sigma < 1$),
Assumption 2 (`ass:smooth_c`), and Assumption 3 (`ass:kl`), for $T \ge 1$ and $\eta > 0$, there
exists $C > 0$ such that along $\xi^k = (u^k, \mathbf s^{k,0})$,
$\mathrm{dist}(0, \partial\Psi(\xi^{k+1})) \le C (\|u^{k+1} - u^k\|_2 +
\|\mathbf s^{k+1,0} - \mathbf s^{k,0}\|_2)$. -/
theorem relative_error_bound {N d : ℕ} {G : SimpleGraph (Fin N)} [DecidableRel G.Adj]
    (P : SelectorPartition N d) {α : ℝ} (hσ : dliContractionFactor G P α < 1)
    {U_block : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (P.blockDim i)))}
    (hne : ∀ i, (U_block i).Nonempty) (hcomp : ∀ i, IsCompact (U_block i))
    (hconv : ∀ i, Convex ℝ (U_block i))
    (g_block : ∀ i : Fin N, EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (P.blockDim i)))
    (L_block : Fin N → ℝ) (hL_nonneg : ∀ i, 0 ≤ L_block i)
    (hLip : ∀ i, ∀ x ∈ jointFeasibleSet P U_block, ∀ y ∈ jointFeasibleSet P U_block,
      ‖g_block i x - g_block i y‖ ≤ L_block i * ‖x - y‖)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {L_g : ℝ}
    (hF_c1 : ContDiff ℝ 1 F)
    (hF_grad : ∀ u ∈ jointFeasibleSet P U_block, ∇ F u = globalCoordMap P g_block u)
    (hF_lip : ∀ x ∈ jointFeasibleSet P U_block, ∀ y ∈ jointFeasibleSet P U_block,
      ‖∇ F x - ∇ F y‖ ≤ L_g * ‖x - y‖)
    {T : ℕ} (hT : 1 ≤ T) {η : ℝ} (hη : 0 < η) (κ_s : ℝ)
    {u₀ : ∀ i : Fin N, EuclideanSpace ℝ (Fin (P.blockDim i))}
    (hu₀ : ∀ i, u₀ i ∈ U_block i) (s₀ : Fin N × Fin d → ℝ) :
    let U := jointFeasibleSet P U_block
    let traj := coupledOuterIterate G P U_block g_block α η T u₀ s₀
    let u : ℕ → EuclideanSpace ℝ (Fin d) := fun k ↦ assembleEucl P (traj k).1
    let s : ℕ → EuclideanSpace ℝ (Fin N × Fin d) := fun k ↦ toEucl (traj k).2
    let ξ : ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin N × Fin d) := fun k ↦ (u k, s k)
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ,
      ∃ w ∈ VariationalAnalysis.limitingSubdiff (lyapunovPsi U F κ_s) (ξ (k + 1)),
        ‖w‖ ≤ C * (‖u (k + 1) - u k‖ + ‖s (k + 1) - s k‖) ∧
        ‖w‖ ≤ (2 * C) * ‖ξ (k + 1) - ξ k‖ := by
  intro U traj u s ξ
  have hcl : ∀ i, IsClosed (U_block i) := fun i ↦ (hcomp i).isClosed
  have hU_cl : IsClosed U := jointFeasibleSet_isClosed P hcl
  have hU_conv : Convex ℝ U := jointFeasibleSet_convex P hconv
  let g_hat : ℕ → EuclideanSpace ℝ (Fin d) := fun k ↦
    assembleEucl P fun i ↦
      g_block i (Optimization.metricProj U (toEucl fun l ↦ (traj (k + 1)).2 (i, l)))
  have hu_mem : ∀ k : ℕ, u k ∈ U := fun k ↦
    coupledOuterIterate_mem_jointFeasibleSet G P hne hcl hconv g_block α η T hu₀ s₀ k
  have hu_step : ∀ k : ℕ, u (k + 1) = Optimization.metricProj U (u k - η • g_hat k) := by
    intro k
    dsimp only [u, traj]
    rw [coupledOuterIterate_succ]
    dsimp only
    rw [assembleEucl_decentralizedOuterBlockStep_eq_decentralizedOuterStep P hne hcl hconv,
      decentralizedOuterStep_def]
    rfl
  have hs_step : ∀ k : ℕ,
      (traj (k + 1)).2 = dliInnerRun G P α T (fun i ↦ (toBlockEucl P i (u k)).ofLp) (traj k).2 := by
    intro k
    have heq : (fun i ↦ (toBlockEucl P i (u k)).ofLp) = (fun i ↦ ((traj k).1 i).ofLp) := by
      ext i r; simp [u]
    dsimp only [traj]
    rw [coupledOuterIterate_succ]
    dsimp only
    rw [heq]
  exact relative_error_bound_of_step P hσ hne hcomp hconv g_block L_block
    hF_c1 hF_grad hF_lip hT hη κ_s u (fun k ↦ (traj k).2) g_hat (hu_mem 0)
    hu_step hs_step
    (fun k ↦ norm_estimatedGrad_sub_globalCoordMap_le P hU_cl hU_conv
      g_block L_block hL_nonneg hLip (hu_mem k) (traj (k + 1)).2)

/-- **Lemma 2 under exact local substitution (`lem:relerr_conf`, `rem:exact_local_substitution`)**:
The relative-error bound holds with the exact same constants when $\bar s_i^{k,T}$ is replaced by
$\check s_i^{k,T}$ (`exactLocalOuterStep`). -/
theorem relative_error_bound_exactLocalSub {N d : ℕ} {G : SimpleGraph (Fin N)}
    [DecidableRel G.Adj] (P : SelectorPartition N d) {α : ℝ}
    (hσ : dliContractionFactor G P α < 1)
    {U_block : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (P.blockDim i)))}
    (hne : ∀ i, (U_block i).Nonempty) (hcomp : ∀ i, IsCompact (U_block i))
    (hconv : ∀ i, Convex ℝ (U_block i))
    (g_block : ∀ i : Fin N, EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (P.blockDim i)))
    (L_block : Fin N → ℝ) (hL_nonneg : ∀ i, 0 ≤ L_block i)
    (hLip : ∀ i, ∀ x ∈ jointFeasibleSet P U_block, ∀ y ∈ jointFeasibleSet P U_block,
      ‖g_block i x - g_block i y‖ ≤ L_block i * ‖x - y‖)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {L_g : ℝ}
    (hF_c1 : ContDiff ℝ 1 F)
    (hF_grad : ∀ u ∈ jointFeasibleSet P U_block, ∇ F u = globalCoordMap P g_block u)
    (hF_lip : ∀ x ∈ jointFeasibleSet P U_block, ∀ y ∈ jointFeasibleSet P U_block,
      ‖∇ F x - ∇ F y‖ ≤ L_g * ‖x - y‖)
    {T : ℕ} (hT : 1 ≤ T) {η : ℝ} (hη : 0 < η) (κ_s : ℝ)
    {u₀ : EuclideanSpace ℝ (Fin d)} (hu₀ : u₀ ∈ jointFeasibleSet P U_block)
    (s₀ : Fin N × Fin d → ℝ) :
    let U := jointFeasibleSet P U_block
    let traj := exactLocalCoupledIterate G P U_block g_block α η T u₀ s₀
    let u : ℕ → EuclideanSpace ℝ (Fin d) := fun k ↦ (traj k).1
    let s : ℕ → EuclideanSpace ℝ (Fin N × Fin d) := fun k ↦ toEucl (traj k).2
    let ξ : ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin N × Fin d) := fun k ↦ (u k, s k)
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ,
      ∃ w ∈ VariationalAnalysis.limitingSubdiff (lyapunovPsi U F κ_s) (ξ (k + 1)),
        ‖w‖ ≤ C * (‖u (k + 1) - u k‖ + ‖s (k + 1) - s k‖) ∧
        ‖w‖ ≤ (2 * C) * ‖ξ (k + 1) - ξ k‖ := by
  intro U traj u s ξ
  have hcl : ∀ i, IsClosed (U_block i) := fun i ↦ (hcomp i).isClosed
  let g_hat : ℕ → EuclideanSpace ℝ (Fin d) := fun k ↦
    assembleEucl P fun i ↦
      g_block i (exactLocalSub P i (toBlockEucl P i (u k))
        (Optimization.metricProj U (toEucl fun l ↦ (traj (k + 1)).2 (i, l))))
  have hu_mem : ∀ k : ℕ, u k ∈ U := fun k ↦
    exactLocalCoupledIterate_mem_jointFeasibleSet G P hne hcl hconv g_block α η T hu₀ s₀ k
  have hu_step : ∀ k : ℕ, u (k + 1) = Optimization.metricProj U (u k - η • g_hat k) := fun _ ↦ rfl
  have hs_step : ∀ k : ℕ,
      (traj (k + 1)).2 = dliInnerRun G P α T (fun i ↦ (toBlockEucl P i (u k)).ofLp) (traj k).2 :=
    fun _ ↦ rfl
  have hmismatch : ∀ k : ℕ,
      ‖g_hat k - globalCoordMap P g_block (u k)‖ ≤
        maxBlockLip L_block * ‖toEucl ((traj (k + 1)).2 - consensusStack N (u k).ofLp)‖ := by
    intro k
    have hsq :
        ‖g_hat k - globalCoordMap P g_block (u k)‖ ^ 2 ≤
          (maxBlockLip L_block *
            ‖toEucl ((traj (k + 1)).2 - consensusStack N (u k).ofLp)‖) ^ 2 := by
      have hdiff :
          g_hat k - globalCoordMap P g_block (u k) =
            assembleEucl P fun i ↦
              g_block i (exactLocalSub P i (toBlockEucl P i (u k))
                (Optimization.metricProj U (toEucl fun l ↦ (traj (k + 1)).2 (i, l)))) -
                g_block i (u k) := by
        dsimp only [g_hat]; rw [globalCoordMap_def, assembleEucl_sub]
      have hstack :
          ‖toEucl ((traj (k + 1)).2 - consensusStack N (u k).ofLp)‖ ^ 2 =
            ∑ i : Fin N, ‖(toEucl fun l ↦ (traj (k + 1)).2 (i, l)) - u k‖ ^ 2 := by
        rw [norm_toEucl_sq, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have h1 : (toEucl fun l ↦ (traj (k + 1)).2 (i, l)) - u k =
            toEucl fun l ↦ (traj (k + 1)).2 (i, l) - (u k).ofLp l := by
          ext l; rfl
        rw [h1, norm_toEucl_sq]; rfl
      rw [hdiff, norm_assembleEucl_sq, mul_pow, hstack, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hblock :
          ‖g_block i (exactLocalSub P i (toBlockEucl P i (u k))
              (Optimization.metricProj U (toEucl fun l ↦ (traj (k + 1)).2 (i, l)))) -
              g_block i (u k)‖ ≤
            maxBlockLip L_block * ‖(toEucl fun l ↦ (traj (k + 1)).2 (i, l)) - u k‖ :=
        (norm_blockMap_exactLocalSub_sub_le P hcl hconv g_block L_block hL_nonneg hLip i
          (hu_mem k) _).trans
          (mul_le_mul_of_nonneg_right (le_maxBlockLip hL_nonneg i) (norm_nonneg _))
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hblock 2
    have h1 : 0 ≤ ‖g_hat k - globalCoordMap P g_block (u k)‖ := norm_nonneg _
    have h2 : 0 ≤ maxBlockLip L_block *
        ‖toEucl ((traj (k + 1)).2 - consensusStack N (u k).ofLp)‖ :=
      mul_nonneg (maxBlockLip_nonneg L_block) (norm_nonneg _)
    nlinarith
  exact relative_error_bound_of_step P hσ hne hcomp hconv g_block L_block
    hF_c1 hF_grad hF_lip hT hη κ_s u (fun k ↦ (traj k).2) g_hat hu₀
    hu_step hs_step hmismatch

/-! ### Semialgebraicity and subdifferential KL property of $\Psi$ (`ass:kl`, `eq:Psi_conf`) -/

/-- Canonical continuous linear coordinate isomorphism
$\mathbb R^{d + Nd} \simeq_L \mathbb R^d \times \mathbb R^{Nd}$ identifying flat real coordinate
vectors with joint `(u, s)` pairs. -/
noncomputable def lyapunovCoordEquiv (N d : ℕ) :
    (Fin (d + N * d) → ℝ) ≃L[ℝ]
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin N × Fin d)) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x ↦
        (toEucl (fun l : Fin d ↦ x (Fin.castAdd (N * d) l)),
          toEucl (fun p : Fin N × Fin d ↦ x (Fin.natAdd d (finProdFinEquiv p))))
      invFun := fun p ↦
        Fin.addCases (fun l : Fin d ↦ p.1.ofLp l)
          (fun idx : Fin (N * d) ↦ p.2.ofLp (finProdFinEquiv.symm idx))
      left_inv := fun x ↦ by
        ext k
        refine Fin.addCases (fun l ↦ ?_) (fun idx ↦ ?_) k
        · simp
        · simp only [Fin.addCases_right]
          exact congrArg x (congrArg (Fin.natAdd d) (Equiv.apply_symm_apply finProdFinEquiv idx))
      right_inv := fun p ↦ by
        ext i
        · simp
        · simp only [Fin.addCases_right]
          exact congrArg p.2.ofLp (Equiv.symm_apply_apply finProdFinEquiv i)
      map_add' := fun x y ↦ by
        ext <;> simp
      map_smul' := fun c x ↦ by
        ext <;> simp }

/-- **Subdifferential KL property of $\Psi$ (`ass:kl`, `eq:Psi_conf`)**: When $F$ and $\mathcal U$
are semialgebraic, the composite Lyapunov potential
$\Psi(u, \mathbf s) = F(u) + \frac{\kappa_s}{2}\|\mathbf s - \mathbf 1_N \otimes u\|_2^2 +
\iota_{\mathcal U}(u)$ is a subdifferential Kurdyka–Łojasiewicz function. -/
theorem isSubdiffKLFun_lyapunovPsi {N d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} {F : EuclideanSpace ℝ (Fin d) → ℝ} (κ_s : ℝ)
    (hF_sa : TauCeti.IsSemialgebraicMap (fun x : Fin d → ℝ ↦ (![F (toEucl x)] : Fin 1 → ℝ)))
    (hU_sa : TauCeti.IsSemialgebraic {x : Fin d → ℝ | toEucl x ∈ U}) :
    VariationalAnalysis.IsSubdiffKLFun (lyapunovPsi (N := N) U F κ_s) := by
  let L_u : (Fin (d + N * d) → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
    { toFun := fun x l ↦ x (Fin.castAdd (N * d) l)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let P_pen : MvPolynomial (Fin (d + N * d)) ℝ :=
    MvPolynomial.C (κ_s / 2) *
      ∑ p : Fin N × Fin d,
        (MvPolynomial.X (Fin.natAdd d (finProdFinEquiv p)) -
          MvPolynomial.X (Fin.castAdd (N * d) p.2)) ^ 2
  have h1 : VariationalAnalysis.IsSemialgebraicEReal
      (fun x : Fin (d + N * d) → ℝ ↦ (F (toEucl (L_u x)) : EReal)) :=
    VariationalAnalysis.isSemialgebraicEReal_comp_linearMap
      (VariationalAnalysis.isSemialgebraicEReal_coe_fin1 hF_sa) L_u
  have h2 : VariationalAnalysis.IsSemialgebraicEReal
      (fun x : Fin (d + N * d) → ℝ ↦ (MvPolynomial.eval x P_pen : EReal)) :=
    VariationalAnalysis.isSemialgebraicEReal_mvPolynomial P_pen
  have h3 : VariationalAnalysis.IsSemialgebraicEReal
      (fun x : Fin (d + N * d) → ℝ ↦
        VariationalAnalysis.charIndicator {y : Fin d → ℝ | toEucl y ∈ U} (L_u x)) :=
    VariationalAnalysis.isSemialgebraicEReal_comp_linearMap
      (VariationalAnalysis.isSemialgebraicEReal_charIndicator hU_sa) L_u
  have hcomp :
      lyapunovPsi (N := N) U F κ_s ∘ lyapunovCoordEquiv N d =
        fun x : Fin (d + N * d) → ℝ ↦
          ((F (toEucl (L_u x)) : EReal) + (MvPolynomial.eval x P_pen : EReal)) +
            VariationalAnalysis.charIndicator {y : Fin d → ℝ | toEucl y ∈ U} (L_u x) := by
    ext x
    change
      (F (toEucl (fun l : Fin d ↦ x (Fin.castAdd (N * d) l))) : EReal) +
        (((κ_s / 2) *
          ‖toEucl (fun p : Fin N × Fin d ↦ x (Fin.natAdd d (finProdFinEquiv p))) -
            toEucl (consensusStack N
              (toEucl (fun l : Fin d ↦ x (Fin.castAdd (N * d) l))).ofLp)‖ ^ 2 : ℝ) : EReal) +
        Optimization.erealIndicator U
          (toEucl (fun l : Fin d ↦ x (Fin.castAdd (N * d) l))) =
      ((F (toEucl (fun l : Fin d ↦ x (Fin.castAdd (N * d) l))) : EReal) +
          (MvPolynomial.eval x P_pen : EReal)) +
        VariationalAnalysis.charIndicator {y : Fin d → ℝ | toEucl y ∈ U}
          (fun l : Fin d ↦ x (Fin.castAdd (N * d) l))
    have hpen_eq :
        (κ_s / 2) *
            ‖toEucl (fun p : Fin N × Fin d ↦ x (Fin.natAdd d (finProdFinEquiv p))) -
              toEucl (consensusStack N
                (toEucl (fun l : Fin d ↦ x (Fin.castAdd (N * d) l))).ofLp)‖ ^ 2 =
          MvPolynomial.eval x P_pen := by
      have hsub :
          toEucl (fun p : Fin N × Fin d ↦ x (Fin.natAdd d (finProdFinEquiv p))) -
            toEucl (consensusStack N
              (toEucl (fun l : Fin d ↦ x (Fin.castAdd (N * d) l))).ofLp) =
            toEucl (fun p : Fin N × Fin d ↦
              x (Fin.natAdd d (finProdFinEquiv p)) - x (Fin.castAdd (N * d) p.2)) := by
        ext ⟨i, l⟩; simp [consensusStack_def]
      rw [hsub, norm_toEucl_sq]
      simp [P_pen, map_mul, map_sum, map_pow, map_sub]
    have hind_eq :
        Optimization.erealIndicator U
            (toEucl (fun l : Fin d ↦ x (Fin.castAdd (N * d) l))) =
          VariationalAnalysis.charIndicator {y : Fin d → ℝ | toEucl y ∈ U}
            (fun l : Fin d ↦ x (Fin.castAdd (N * d) l)) := by
      by_cases hx : toEucl (fun l : Fin d ↦ x (Fin.castAdd (N * d) l)) ∈ U <;> simp [hx]
    rw [hpen_eq, hind_eq]
  refine VariationalAnalysis.isSubdiffKLFun_of_isSemialgebraicEReal_comp
    (lyapunovCoordEquiv N d) ?_
  rw [hcomp]
  exact VariationalAnalysis.isSemialgebraicEReal_add
    (VariationalAnalysis.isSemialgebraicEReal_add h1 h2) h3

/-! ### KL finite-length convergence in the potential case (`thm:kl_conf`, Appendix G) -/

private theorem kl_convergence_of_kl_hypotheses {N d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU_ne : U.Nonempty) (hU_comp : IsCompact U) (hU_conv : Convex ℝ U)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_c1 : ContDiff ℝ 1 F)
    (hF_grad : ∀ u ∈ U, ∇ F u = g u)
    (hF_sa : TauCeti.IsSemialgebraicMap (fun x : Fin d → ℝ ↦ (![F (toEucl x)] : Fin 1 → ℝ)))
    (hU_sa : TauCeti.IsSemialgebraic {x : Fin d → ℝ | toEucl x ∈ U})
    {κ_s : ℝ} (hκ : 0 < κ_s)
    (u : ℕ → EuclideanSpace ℝ (Fin d)) (s : ℕ → EuclideanSpace ℝ (Fin N × Fin d))
    (hu_mem : ∀ k : ℕ, u k ∈ U)
    (hdesc : ∃ μ : ℝ, 0 < μ ∧ ∀ k : ℕ,
      lyapunovPsiReal F κ_s (u (k + 1)) (s (k + 1)) +
          μ * ‖(u (k + 1), s (k + 1)) - (u k, s k)‖ ^ 2 ≤
        lyapunovPsiReal F κ_s (u k) (s k))
    (hrel : ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ,
      ∃ w ∈ VariationalAnalysis.limitingSubdiff (lyapunovPsi U F κ_s) (u (k + 1), s (k + 1)),
        ‖w‖ ≤ C * ‖(u (k + 1), s (k + 1)) - (u k, s k)‖) :
    let ξ := fun k : ℕ ↦ (u k, s k)
    Summable (fun k ↦ ‖ξ (k + 1) - ξ k‖) ∧
      ∃ ξ_star, Tendsto ξ atTop (𝓝 ξ_star) ∧
        (0 : _ →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff (lyapunovPsi U F κ_s) ξ_star ∧
        -g ξ_star.1 ∈ Optimization.normalCone U ξ_star.1 ∧
        ξ_star.2 = toEucl (consensusStack N ξ_star.1.ofLp) := by
  intro ξ
  have hU_cl : IsClosed U := hU_comp.isClosed
  let φ : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin N × Fin d)) → EReal :=
    lyapunovPsi U F κ_s
  have hbot : ∀ x, φ x ≠ ⊥ := lyapunovPsi_ne_bot U F κ_s
  have hkl : VariationalAnalysis.IsSubdiffKLFun φ := isSubdiffKLFun_lyapunovPsi κ_s hF_sa hU_sa
  have htop : ∀ k : ℕ, φ (ξ k) ≠ ⊤ := by
    intro k
    dsimp only [φ, ξ]
    rw [lyapunovPsi_of_mem F κ_s (hu_mem k)]
    exact EReal.coe_ne_top _
  rcases hdesc with ⟨μ, hμ_pos, hdesc_k⟩
  have hH1 : ∃ a > (0 : ℝ), ∀ k : ℕ,
      φ (ξ (k + 1)) + ((a * ‖ξ (k + 1) - ξ k‖ ^ 2 : ℝ) : EReal) ≤ φ (ξ k) := by
    refine ⟨μ, hμ_pos, fun k ↦ ?_⟩
    dsimp only [φ, ξ]
    rw [lyapunovPsi_of_mem F κ_s (hu_mem (k + 1)), lyapunovPsi_of_mem F κ_s (hu_mem k),
      ← EReal.coe_add, EReal.coe_le_coe_iff]
    exact hdesc_k k
  have hF_cont : Continuous F := hF_c1.continuous
  have hbdd : Bornology.IsBounded (Set.range ξ) := by
    obtain ⟨R_u, hR_u⟩ := isBounded_iff_forall_norm_le.mp hU_comp.isBounded
    obtain ⟨u_min, _, hu_min⟩ := hU_comp.exists_isMinOn hU_ne hF_cont.continuousOn
    let F_min : ℝ := F u_min
    have hpsi_anti : Antitone (fun k ↦ lyapunovPsiReal F κ_s (u k) (s k)) :=
      antitone_nat_of_succ_le fun k ↦ by
        linarith [hdesc_k k, mul_nonneg hμ_pos.le (sq_nonneg ‖(u (k + 1), s (k + 1)) - (u k, s k)‖)]
    let B_res : ℝ := max 0 ((2 / κ_s) * (lyapunovPsiReal F κ_s (u 0) (s 0) - F_min))
    let R_s : ℝ := Real.sqrt B_res + Real.sqrt (N : ℝ) * max 0 R_u
    rw [isBounded_iff_forall_norm_le]
    refine ⟨max (max 0 R_u) R_s, ?_⟩
    rintro _ ⟨k, rfl⟩
    have huk_norm : ‖u k‖ ≤ max 0 R_u :=
      (hR_u (u k) (hu_mem k)).trans (le_max_right _ _)
    have hF_le : F_min ≤ F (u k) := hu_min (hu_mem k)
    have hpsi_le : lyapunovPsiReal F κ_s (u k) (s k) ≤ lyapunovPsiReal F κ_s (u 0) (s 0) :=
      hpsi_anti (Nat.zero_le k)
    have hres_sq : ‖s k - toEucl (consensusStack N (u k).ofLp)‖ ^ 2 ≤ B_res := by
      rw [lyapunovPsiReal_def] at hpsi_le
      have h1 : (κ_s / 2) * ‖s k - toEucl (consensusStack N (u k).ofLp)‖ ^ 2 ≤
          lyapunovPsiReal F κ_s (u 0) (s 0) - F_min := by linarith
      have h2 : ‖s k - toEucl (consensusStack N (u k).ofLp)‖ ^ 2 ≤
          (2 / κ_s) * (lyapunovPsiReal F κ_s (u 0) (s 0) - F_min) := by
        have hmul := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 / κ_s by positivity)
        have hcancel : (2 / κ_s) * ((κ_s / 2) *
            ‖s k - toEucl (consensusStack N (u k).ofLp)‖ ^ 2) =
            ‖s k - toEucl (consensusStack N (u k).ofLp)‖ ^ 2 := by
          field_simp [hκ.ne']
        linarith
      exact h2.trans (le_max_right _ _)
    have hres_norm : ‖s k - toEucl (consensusStack N (u k).ofLp)‖ ≤ Real.sqrt B_res := by
      rw [← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt hres_sq
    have hsk_norm : ‖s k‖ ≤ R_s := by
      have htri : ‖s k‖ ≤
          ‖s k - toEucl (consensusStack N (u k).ofLp)‖ +
            ‖toEucl (consensusStack N (u k).ofLp)‖ := by
        simpa [sub_add_cancel] using
          norm_add_le (s k - toEucl (consensusStack N (u k).ofLp))
            (toEucl (consensusStack N (u k).ofLp))
      have hcons_le : ‖toEucl (consensusStack N (u k).ofLp)‖ ≤ Real.sqrt (N : ℝ) * max 0 R_u := by
        rw [norm_toEucl_consensusStack]
        exact mul_le_mul_of_nonneg_left huk_norm (Real.sqrt_nonneg _)
      dsimp [R_s]
      linarith
    dsimp only [ξ]
    rw [Prod.norm_def, max_def]
    split_ifs
    · exact hsk_norm.trans (le_max_right _ _)
    · exact huk_norm.trans (le_max_left _ _)
  have hH3 : ∀ (x : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin N × Fin d))
      (σ : ℕ → ℕ), StrictMono σ → Tendsto (ξ ∘ σ) atTop (𝓝 x) →
        φ x ≠ ⊤ ∧ Tendsto (fun j ↦ (φ (ξ (σ j))).toReal) atTop (𝓝 (φ x).toReal) := by
    intro x σ _ hlim
    have hu_lim : Tendsto (fun j ↦ u (σ j)) atTop (𝓝 x.1) :=
      (continuous_fst.tendsto x).comp hlim
    have hx1_mem : x.1 ∈ U :=
      hU_cl.mem_of_tendsto hu_lim (Eventually.of_forall fun j ↦ hu_mem (σ j))
    refine ⟨?_, ?_⟩
    · dsimp only [φ]
      rw [lyapunovPsi_of_mem F κ_s hx1_mem]
      exact EReal.coe_ne_top _
    · have hreal_j : ∀ j : ℕ, (φ (ξ (σ j))).toReal = lyapunovPsiReal F κ_s (u (σ j)) (s (σ j)) := by
        intro j
        dsimp only [φ, ξ]
        rw [lyapunovPsi_of_mem F κ_s (hu_mem (σ j)), EReal.toReal_coe]
      have hreal_x : (φ x).toReal = lyapunovPsiReal F κ_s x.1 x.2 := by
        dsimp only [φ]
        rw [lyapunovPsi_of_mem F κ_s hx1_mem, EReal.toReal_coe]
      simp_rw [hreal_j, hreal_x, lyapunovPsiReal_def]
      have hF_lim : Tendsto (fun j ↦ F (u (σ j))) atTop (𝓝 (F x.1)) :=
        (hF_cont.tendsto x.1).comp hu_lim
      have hcons_cont :
          Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin N × Fin d) ↦
            (κ_s / 2) * ‖p.2 - toEucl (consensusStack N p.1.ofLp)‖ ^ 2) :=
        (contDiff_trackingPenalty N d κ_s).continuous
      have hpen_lim : Tendsto
          (fun j ↦ (κ_s / 2) * ‖(ξ (σ j)).2 - toEucl (consensusStack N (ξ (σ j)).1.ofLp)‖ ^ 2)
          atTop (𝓝 ((κ_s / 2) * ‖x.2 - toEucl (consensusStack N x.1.ofLp)‖ ^ 2)) :=
        (hcons_cont.tendsto x).comp hlim
      exact hF_lim.add hpen_lim
  obtain ⟨_, _, hsum, ξ_star, hξ_lim, hξ_crit⟩ :=
    PaperLib.Optimization.summable_norm_sub_and_tendsto_of_kl_descent
      hbot hkl hbdd htop hH1 hrel hH3
  have hξ_star_mem : ξ_star.1 ∈ U := by
    by_contra hnot
    have htop_star : φ ξ_star = ⊤ := lyapunovPsi_of_notMem F κ_s hnot ξ_star.2
    exact VariationalAnalysis.ne_top_of_mem_limitingSubdiff hξ_crit htop_star
  obtain ⟨hnc_F, hs_star_eq⟩ :=
    (zero_mem_limitingSubdiff_lyapunovPsi_iff hU_cl hU_conv hκ hξ_star_mem
      (hF_c1.contDiffAt) ξ_star.2).mp hξ_crit
  rw [hF_grad ξ_star.1 hξ_star_mem] at hnc_F
  exact ⟨hsum, ξ_star, hξ_lim, hξ_crit, hnc_F, hs_star_eq⟩

/-- **Theorem 4 (`thm:kl_conf`, KL convergence in the potential case)**: Under Lemma 1
($\sigma = \|\mathbf A_{\mathrm{sys}}\|_2 < 1$), Assumption 2 (`ass:smooth_c`), and Assumption 3
(`ass:kl`), for $T \ge 1$ and positive parameters $\eta, \varepsilon, \tau, \kappa_s$ satisfying
$\tilde c_u > 0$ and $c_s^+(T) > 0$, the coupled sequence $\xi^k = (u^k, \mathbf s^{k,0})$
satisfies:
1. **Finite length**: $\sum_{k=0}^\infty \|\xi^{k+1} - \xi^k\| < \infty$;
2. **Convergence**: $\xi^k \to \xi^\star = (u^\star, \mathbf s^\star)$ with
   $0 \in \partial\Psi(\xi^\star)$;
3. **Stationarity**: $-g(u^\star) \in N_{\mathcal U}(u^\star)$;
4. **Exact assembly agreement**: $\mathbf s^\star = \mathbf 1_N \otimes u^\star$. -/
theorem kl_convergence_potential {N d : ℕ} {G : SimpleGraph (Fin N)} [DecidableRel G.Adj]
    (P : SelectorPartition N d) {α : ℝ} (hσ : dliContractionFactor G P α < 1)
    {U_block : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (P.blockDim i)))}
    (hne : ∀ i, (U_block i).Nonempty) (hcomp : ∀ i, IsCompact (U_block i))
    (hconv : ∀ i, Convex ℝ (U_block i))
    (g_block : ∀ i : Fin N, EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (P.blockDim i)))
    (L_block : Fin N → ℝ) (hL_nonneg : ∀ i, 0 ≤ L_block i)
    (hLip : ∀ i, ∀ x ∈ jointFeasibleSet P U_block, ∀ y ∈ jointFeasibleSet P U_block,
      ‖g_block i x - g_block i y‖ ≤ L_block i * ‖x - y‖)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {L_g : ℝ}
    (hF_c1 : ContDiff ℝ 1 F)
    (hF_grad : ∀ u ∈ jointFeasibleSet P U_block, ∇ F u = globalCoordMap P g_block u)
    (hF_lip : ∀ x ∈ jointFeasibleSet P U_block, ∀ y ∈ jointFeasibleSet P U_block,
      ‖∇ F x - ∇ F y‖ ≤ L_g * ‖x - y‖)
    (hF_sa : TauCeti.IsSemialgebraicMap (fun x : Fin d → ℝ ↦ (![F (toEucl x)] : Fin 1 → ℝ)))
    (hU_sa : TauCeti.IsSemialgebraic {x : Fin d → ℝ | toEucl x ∈ jointFeasibleSet P U_block})
    {T : ℕ} (hT : 1 ≤ T) {η ε τ κ_s : ℝ} (hη : 0 < η) (hε : 0 < ε) (hτ : 0 < τ) (hκ : 0 < κ_s)
    (hcu : 0 < descentTildeCu N η L_g ε τ κ_s)
    (hcs_plus : 0 < pointwiseCsPlus T (dliContractionFactor G P α) ε (maxBlockLip L_block) τ κ_s)
    {u₀ : ∀ i : Fin N, EuclideanSpace ℝ (Fin (P.blockDim i))}
    (hu₀ : ∀ i, u₀ i ∈ U_block i) (s₀ : Fin N × Fin d → ℝ) :
    let U := jointFeasibleSet P U_block
    let traj := coupledOuterIterate G P U_block g_block α η T u₀ s₀
    let ξ : ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin N × Fin d) :=
      fun k ↦ (assembleEucl P (traj k).1, toEucl (traj k).2)
    Summable (fun k ↦ ‖ξ (k + 1) - ξ k‖) ∧
      ∃ ξ_star : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin N × Fin d),
        Tendsto ξ atTop (𝓝 ξ_star) ∧
        (0 : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin N × Fin d)) →L[ℝ] ℝ) ∈
          VariationalAnalysis.limitingSubdiff (lyapunovPsi U F κ_s) ξ_star ∧
        -globalCoordMap P g_block ξ_star.1 ∈ Optimization.normalCone U ξ_star.1 ∧
        ξ_star.2 = toEucl (consensusStack N ξ_star.1.ofLp) := by
  intro U traj ξ
  have hcl : ∀ i, IsClosed (U_block i) := fun i ↦ (hcomp i).isClosed
  have hF_diff : ∀ u ∈ U, DifferentiableAt ℝ F u :=
    fun _ _ ↦ hF_c1.contDiffAt.differentiableAt one_ne_zero
  obtain ⟨μ, hμ_pos, _, hdesc⟩ :=
    exists_pointwise_sufficient_decrease_traj P hσ hne hcomp hconv g_block L_block hL_nonneg hLip
      hF_diff hF_grad hF_lip hT hη hε hτ hκ hcu hcs_plus hu₀ s₀
  obtain ⟨C, hC_pos, hrel⟩ :=
    relative_error_bound P hσ hne hcomp hconv g_block L_block hL_nonneg hLip
      hF_c1 hF_grad hF_lip hT hη κ_s hu₀ s₀
  exact kl_convergence_of_kl_hypotheses
    (jointFeasibleSet_nonempty P hne) (jointFeasibleSet_isCompact P hcomp)
    (jointFeasibleSet_convex P hconv) (globalCoordMap P g_block)
    hF_c1 hF_grad hF_sa hU_sa hκ
    (fun k ↦ (ξ k).1) (fun k ↦ (ξ k).2)
    (fun k ↦ coupledOuterIterate_mem_jointFeasibleSet G P hne hcl hconv g_block α η T hu₀ s₀ k)
    ⟨μ, hμ_pos, hdesc⟩
    ⟨2 * C, by positivity, fun k ↦ by
      obtain ⟨w, hw, _, hw_prod⟩ := hrel k
      exact ⟨w, hw, hw_prod⟩⟩

/-- **Theorem 4 under exact local substitution (`thm:kl_conf`, `rem:exact_local_substitution`)**:
All four conclusions of `kl_convergence_potential` (finite length, convergence to a critical
point of $\Psi$, normal-cone stationarity, and exact assembly agreement) remain valid with the
exact same constants when $\bar s_i^{k,T}$ is replaced at gradient evaluation by
$\check s_i^{k,T}$ (`exactLocalOuterStep`, `exactLocalCoupledIterate`). -/
theorem kl_convergence_potential_exactLocalSub {N d : ℕ} {G : SimpleGraph (Fin N)}
    [DecidableRel G.Adj] (P : SelectorPartition N d) {α : ℝ}
    (hσ : dliContractionFactor G P α < 1)
    {U_block : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (P.blockDim i)))}
    (hne : ∀ i, (U_block i).Nonempty) (hcomp : ∀ i, IsCompact (U_block i))
    (hconv : ∀ i, Convex ℝ (U_block i))
    (g_block : ∀ i : Fin N, EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (P.blockDim i)))
    (L_block : Fin N → ℝ) (hL_nonneg : ∀ i, 0 ≤ L_block i)
    (hLip : ∀ i, ∀ x ∈ jointFeasibleSet P U_block, ∀ y ∈ jointFeasibleSet P U_block,
      ‖g_block i x - g_block i y‖ ≤ L_block i * ‖x - y‖)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {L_g : ℝ}
    (hF_c1 : ContDiff ℝ 1 F)
    (hF_grad : ∀ u ∈ jointFeasibleSet P U_block, ∇ F u = globalCoordMap P g_block u)
    (hF_lip : ∀ x ∈ jointFeasibleSet P U_block, ∀ y ∈ jointFeasibleSet P U_block,
      ‖∇ F x - ∇ F y‖ ≤ L_g * ‖x - y‖)
    (hF_sa : TauCeti.IsSemialgebraicMap (fun x : Fin d → ℝ ↦ (![F (toEucl x)] : Fin 1 → ℝ)))
    (hU_sa : TauCeti.IsSemialgebraic {x : Fin d → ℝ | toEucl x ∈ jointFeasibleSet P U_block})
    {T : ℕ} (hT : 1 ≤ T) {η ε τ κ_s : ℝ} (hη : 0 < η) (hε : 0 < ε) (hτ : 0 < τ) (hκ : 0 < κ_s)
    (hcu : 0 < descentTildeCu N η L_g ε τ κ_s)
    (hcs_plus : 0 < pointwiseCsPlus T (dliContractionFactor G P α) ε (maxBlockLip L_block) τ κ_s)
    {u₀ : EuclideanSpace ℝ (Fin d)} (hu₀ : u₀ ∈ jointFeasibleSet P U_block)
    (s₀ : Fin N × Fin d → ℝ) :
    let U := jointFeasibleSet P U_block
    let traj := exactLocalCoupledIterate G P U_block g_block α η T u₀ s₀
    let ξ : ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin N × Fin d) :=
      fun k ↦ ((traj k).1, toEucl (traj k).2)
    Summable (fun k ↦ ‖ξ (k + 1) - ξ k‖) ∧
      ∃ ξ_star : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin N × Fin d),
        Tendsto ξ atTop (𝓝 ξ_star) ∧
        (0 : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin N × Fin d)) →L[ℝ] ℝ) ∈
          VariationalAnalysis.limitingSubdiff (lyapunovPsi U F κ_s) ξ_star ∧
        -globalCoordMap P g_block ξ_star.1 ∈ Optimization.normalCone U ξ_star.1 ∧
        ξ_star.2 = toEucl (consensusStack N ξ_star.1.ofLp) := by
  intro U traj ξ
  have hcl : ∀ i, IsClosed (U_block i) := fun i ↦ (hcomp i).isClosed
  have hF_diff : ∀ u ∈ U, DifferentiableAt ℝ F u :=
    fun _ _ ↦ hF_c1.contDiffAt.differentiableAt one_ne_zero
  let μ := min (descentTildeCu N η L_g ε τ κ_s)
    (pointwiseCsPlus T (dliContractionFactor G P α) ε (maxBlockLip L_block) τ κ_s)
  have hμ_pos : 0 < μ := lt_min hcu hcs_plus
  have hdesc : ∀ k : ℕ,
      lyapunovPsiReal F κ_s (ξ (k + 1)).1 (ξ (k + 1)).2 + μ * ‖ξ (k + 1) - ξ k‖ ^ 2 ≤
        lyapunovPsiReal F κ_s (ξ k).1 (ξ k).2 := by
    intro k
    have huk_mem : (ξ k).1 ∈ U :=
      exactLocalCoupledIterate_mem_jointFeasibleSet G P hne hcl hconv g_block α η T hu₀ s₀ k
    have hpt := pointwise_one_step_descent_exactLocalSub P hσ hne hcomp hconv g_block L_block
      hL_nonneg hLip hF_diff hF_grad hF_lip hT hη hε hτ hκ hcu hcs_plus huk_mem (traj k).2
    dsimp only at hpt
    have hprod_le :
        ‖ξ (k + 1) - ξ k‖ ^ 2 ≤
          ‖(ξ (k + 1)).1 - (ξ k).1‖ ^ 2 + ‖(ξ (k + 1)).2 - (ξ k).2‖ ^ 2 := by
      rw [Prod.norm_def, max_def]
      split_ifs
      · exact le_add_of_nonneg_left (sq_nonneg _)
      · exact le_add_of_nonneg_right (sq_nonneg _)
    have h1 : μ * ‖(ξ (k + 1)).1 - (ξ k).1‖ ^ 2 ≤
        descentTildeCu N η L_g ε τ κ_s * ‖(ξ (k + 1)).1 - (ξ k).1‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
    have h2 : μ * ‖(ξ (k + 1)).2 - (ξ k).2‖ ^ 2 ≤
        pointwiseCsPlus T (dliContractionFactor G P α) ε (maxBlockLip L_block) τ κ_s *
          ‖(ξ (k + 1)).2 - (ξ k).2‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
    have hmul := mul_le_mul_of_nonneg_left hprod_le hμ_pos.le
    dsimp only [ξ, traj] at h1 h2 hmul ⊢
    rw [exactLocalCoupledIterate_succ] at h1 h2 hmul ⊢
    dsimp only at h1 h2 hmul ⊢
    linarith
  obtain ⟨C, hC_pos, hrel⟩ :=
    relative_error_bound_exactLocalSub P hσ hne hcomp hconv g_block L_block hL_nonneg hLip
      hF_c1 hF_grad hF_lip hT hη κ_s hu₀ s₀
  exact kl_convergence_of_kl_hypotheses
    (jointFeasibleSet_nonempty P hne) (jointFeasibleSet_isCompact P hcomp)
    (jointFeasibleSet_convex P hconv) (globalCoordMap P g_block)
    hF_c1 hF_grad hF_sa hU_sa hκ
    (fun k ↦ (ξ k).1) (fun k ↦ (ξ k).2)
    (fun k ↦ exactLocalCoupledIterate_mem_jointFeasibleSet G P hne hcl hconv g_block α η T hu₀ s₀ k)
    ⟨μ, hμ_pos, hdesc⟩
    ⟨2 * C, by positivity, fun k ↦ by
      obtain ⟨w, hw, _, hw_prod⟩ := hrel k
      exact ⟨w, hw, hw_prod⟩⟩

/-- Product-norm step summability `Summable (fun k ↦ ‖ξ (k + 1) - ξ k‖)` on `E × F` implies
joint Euclidean step summability
`Summable (fun k ↦ Real.sqrt (‖(ξ (k + 1)).1 - (ξ k).1‖ ^ 2 + ‖(ξ (k + 1)).2 - (ξ k).2‖ ^ 2))`,
as well as componentwise summability in `E` and `F`. -/
theorem summable_euclNorm_of_summable_prodNorm {E F : Type*}
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] (ξ : ℕ → E × F)
    (hsum : Summable (fun k ↦ ‖ξ (k + 1) - ξ k‖)) :
    Summable (fun k ↦
      Real.sqrt (‖(ξ (k + 1)).1 - (ξ k).1‖ ^ 2 + ‖(ξ (k + 1)).2 - (ξ k).2‖ ^ 2)) ∧
      Summable (fun k ↦ ‖(ξ (k + 1)).1 - (ξ k).1‖) ∧
      Summable (fun k ↦ ‖(ξ (k + 1)).2 - (ξ k).2‖) := by
  have h1 : Summable (fun k ↦ ‖(ξ (k + 1)).1 - (ξ k).1‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun k ↦ norm_fst_le (ξ (k + 1) - ξ k)) hsum
  have h2 : Summable (fun k ↦ ‖(ξ (k + 1)).2 - (ξ k).2‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun k ↦ norm_snd_le (ξ (k + 1) - ξ k)) hsum
  have h12 : Summable (fun k ↦
      Real.sqrt (‖(ξ (k + 1)).1 - (ξ k).1‖ ^ 2 + ‖(ξ (k + 1)).2 - (ξ k).2‖ ^ 2)) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ Real.sqrt_nonneg _) (fun k ↦ ?_) (h1.add h2)
    rw [Real.sqrt_le_iff]
    refine ⟨add_nonneg (norm_nonneg _) (norm_nonneg _), ?_⟩
    nlinarith [norm_nonneg ((ξ (k + 1)).1 - (ξ k).1), norm_nonneg ((ξ (k + 1)).2 - (ξ k).2)]
  exact ⟨h12, h1, h2⟩

end Papers.arxiv_2609_10201
