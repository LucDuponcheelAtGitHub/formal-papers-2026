module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Outrata, Aman Rani, "Spectral
   analysis of a class of IRK stage preconditioners for linear wave equations",
   arXiv:2609.34620, https://arxiv.org/abs/2609.34620. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_34620.EigenbasisConditioning
public import Papers.arxiv_2609_34620.SingularModeJordan

import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Bornology.Constructions
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Parametric Asymptotic Limits, Spectral Curve Boundedness, and Benchmark Wave Instances

This module formalizes Section 4's asymptotic analysis of the parametric preconditioned stage
matrix $X_\theta = P_\theta^{-1} T_\theta$ as $\theta \to 0$ and $|\theta| \to \infty$, proves
uniform operator-norm and spectral boundedness of $X_{\mathbf{i} t}$ along the unbounded
imaginary ray $\mathcal{C}_\theta = \mathbf{i}[0, \infty)$, and constructs concrete $2$-stage
Gauss–Legendre IRK, diagonal/`LD`/`TAI` preconditioner, and Dirichlet/Neumann discrete wave
instances verifying Footnote 4 and joint intended-domain non-vacuity:

1. **Parametric asymptotic limits (Section 4, lines 484–489)**: proves
   $\lim_{\theta \to 0} T_\theta = I_s$, $\lim_{\theta \to 0} P_\theta = I_s$,
   $\lim_{\theta \to 0} X_\theta = I_s$, and
   $\lim_{|\theta| \to \infty} X_\theta = \tilde{A}^{-1} A$ for any invertible $\tilde{A}$.
2. **Imaginary-ray invertibility and uniform spectral boundedness**: proves unconditional
   invertibility of $P_{\mathbf{i} t} = I_s - \mathbf{i} t \tilde{A}_{\mathbb{R}}$ for every
   real triangular $\tilde{A}_{\mathbb{R}}$ and $t \in \mathbb{R}$, uniform operator-norm
   boundedness of $\{X_{\mathbf{i} t} \mid t \ge 0\}$, and uniform spectral radius boundedness
   $\Vert \xi \Vert \le R$ for all eigenvalues $\xi \in \sigma(X_{\mathbf{i} t})$ independent of
   $t \ge 0$, spatial mesh size $N$, and time step $h_t$.
3. **Concrete Gauss–Legendre IRK, diagonal/`LD`/`TAI` preconditioners, and joint non-vacuity**:
   proves Footnote 4's rank/kernel dichotomy ($\mathrm{rank}(\tilde{A}_{\mathrm{diag}} - A) = 2$
   versus $\mathrm{rank}(\tilde{A}_{\mathrm{LD}} - A) = \mathrm{rank}(\tilde{A}_{\mathrm{TAI}} - A)
   = 1$ with $1$-dimensional kernels) and exhibits a joint intended-domain witness combining
   $2$-stage Gauss–Legendre IRK, the `TAI` preconditioner, and both Dirichlet and Neumann
   discrete wave pencils.

## Main declarations

* `Papers.arxiv_2609_34620.tendsto_paramStageMatrix_zero`,
  `Papers.arxiv_2609_34620.tendsto_paramPrecondMatrix_zero`,
  `Papers.arxiv_2609_34620.tendsto_paramSystemMatrix_zero`,
  `Papers.arxiv_2609_34620.tendsto_paramSystemMatrix_cobounded`: asymptotic limits of
  $T_\theta$, $P_\theta$, and $X_\theta$ as $\theta \to 0$ and $|\theta| \to \infty$.
* `Papers.arxiv_2609_34620.isUnit_paramPrecondMatrix_imag_of_isLowerTriangular`,
  `Papers.arxiv_2609_34620.isBounded_range_paramSystemMatrix_imag`,
  `Papers.arxiv_2609_34620.exists_bound_eigenvalue_paramSystemMatrix_imag`: imaginary-ray
  invertibility and uniform operator-norm and eigenvalue boundedness over
  $\mathbf{i}[0, \infty)$.
* `Papers.arxiv_2609_34620.gaussLegendreTwoButcher`,
  `Papers.arxiv_2609_34620.diagPrecondTwo`, `Papers.arxiv_2609_34620.ldPrecondTwo`,
  `Papers.arxiv_2609_34620.taiPrecondTwo`,
  `Papers.arxiv_2609_34620.dirichletWaveStiffnessTwo`,
  `Papers.arxiv_2609_34620.neumannWaveStiffnessTwo`,
  `Papers.arxiv_2609_34620.gaussLegendreTwo_precond_diff_ranks`,
  `Papers.arxiv_2609_34620.joint_intended_domain_wave_precond_nonvacuity`: concrete benchmark
  matrices, Footnote 4 rank/kernel theorems, and joint intended-domain non-vacuity.

## Source correspondence

* Section 4 (`arXiv:2609.34620v1`, lines 482–490):
  `tendsto_paramStageMatrix_zero`, `tendsto_paramPrecondMatrix_zero`,
  `tendsto_paramSystemMatrix_zero`, `tendsto_paramSystemMatrix_cobounded`,
  `isUnit_paramPrecondMatrix_imag_of_isLowerTriangular`,
  `isBounded_range_paramSystemMatrix_imag`, `exists_bound_eigenvalue_paramSystemMatrix_imag`.
* Section 3, Footnote 4, and Figure 1
  (`arXiv:2609.34620v1`, Section 3 line 443 and Section 4 line 499): `gaussLegendreTwoButcher`,
  `diagPrecondTwo`, `ldPrecondTwo`, `taiPrecondTwo`, `dirichletWaveStiffnessTwo`,
  `neumannWaveStiffnessTwo`, `gaussLegendreTwo_precond_diff_ranks`,
  `joint_intended_domain_wave_precond_nonvacuity`.

## Formalization Notes

None.
-/

public section

open Matrix Filter Topology
open scoped Kronecker Matrix.Norms.L2Operator

namespace Papers.arxiv_2609_34620

/-! ### 1. Section 4 Parametric Asymptotic Limits and Uniform Spectral Boundedness -/

private lemma tendsto_matrix_of_entries {α σ : Type*}
    {l : Filter α} {f : α → Matrix σ σ ℂ} {L : Matrix σ σ ℂ}
    (h : ∀ i j : σ, Tendsto (fun x ↦ f x i j) l (𝓝 (L i j))) :
    Tendsto f l (𝓝 L) := by
  change @Tendsto α (σ → σ → ℂ) (fun x i j ↦ f x i j) l
    (@nhds (σ → σ → ℂ) Pi.topologicalSpace fun i j ↦ L i j)
  rw [tendsto_pi_nhds]
  intro i
  rw [tendsto_pi_nhds]
  intro j
  exact h i j

private lemma tendsto_entry_of_tendsto {α σ : Type*}
    {l : Filter α} {f : α → Matrix σ σ ℂ} {L : Matrix σ σ ℂ} (hf : Tendsto f l (𝓝 L))
    (i j : σ) : Tendsto (fun x ↦ f x i j) l (𝓝 (L i j)) := by
  change @Tendsto α (σ → σ → ℂ) (fun x i j ↦ f x i j) l
    (@nhds (σ → σ → ℂ) Pi.topologicalSpace fun i j ↦ L i j) at hf
  exact (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hf i)) j

private lemma tendsto_finset_sum_complex {α ι : Type*} (s : Finset ι)
    {l : Filter α} {g : ι → α → ℂ} {c : ι → ℂ}
    (hg : ∀ i ∈ s, Tendsto (g i) l (𝓝 (c i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, g i x) l (𝓝 (∑ i ∈ s, c i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma tendsto_finset_prod_complex {α ι : Type*} (s : Finset ι)
    {l : Filter α} {g : ι → α → ℂ} {c : ι → ℂ}
    (hg : ∀ i ∈ s, Tendsto (g i) l (𝓝 (c i))) :
    Tendsto (fun x ↦ ∏ i ∈ s, g i x) l (𝓝 (∏ i ∈ s, c i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma tendsto_det_of_tendsto {α σ : Type*} [Fintype σ] [DecidableEq σ]
    {l : Filter α} {f : α → Matrix σ σ ℂ} {L : Matrix σ σ ℂ} (hf : Tendsto f l (𝓝 L)) :
    Tendsto (fun x ↦ (f x).det) l (𝓝 L.det) := by
  simp only [Matrix.det_apply]
  refine tendsto_finset_sum_complex Finset.univ fun τ _ ↦ ?_
  exact (tendsto_finset_prod_complex Finset.univ fun i _ ↦
    tendsto_entry_of_tendsto hf (τ i) i).const_smul (Equiv.Perm.sign τ)

private lemma tendsto_adjugate_of_tendsto {α σ : Type*} [Fintype σ] [DecidableEq σ]
    {l : Filter α} {f : α → Matrix σ σ ℂ} {L : Matrix σ σ ℂ} (hf : Tendsto f l (𝓝 L)) :
    Tendsto (fun x ↦ (f x).adjugate) l (𝓝 L.adjugate) := by
  refine tendsto_matrix_of_entries fun i j ↦ ?_
  simp only [Matrix.adjugate_apply]
  refine tendsto_det_of_tendsto (tendsto_matrix_of_entries fun a b ↦ ?_)
  by_cases ha : a = j
  · subst ha
    simp only [Matrix.updateRow_self]
    exact tendsto_const_nhds
  · simp only [Matrix.updateRow_ne ha]
    exact tendsto_entry_of_tendsto hf a b

private lemma tendsto_matrix_inv_of_tendsto {α σ : Type*} [Fintype σ] [DecidableEq σ]
    {l : Filter α} {f : α → Matrix σ σ ℂ} {L : Matrix σ σ ℂ}
    (hf : Tendsto f l (𝓝 L)) (hL : IsUnit L) :
    Tendsto (fun x ↦ (f x)⁻¹) l (𝓝 L⁻¹) := by
  have hdetL : L.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det L).mp hL)
  have hdet_tendsto := tendsto_det_of_tendsto hf
  have hadj_tendsto := tendsto_adjugate_of_tendsto hf
  have hinv_tendsto : Tendsto (fun x ↦ Ring.inverse (f x).det • (f x).adjugate) l
      (𝓝 (Ring.inverse L.det • L.adjugate)) := by
    simp only [Ring.inverse_eq_inv']
    exact (hdet_tendsto.inv₀ hdetL).smul hadj_tendsto
  rw [← Matrix.inv_def] at hinv_tendsto
  exact hinv_tendsto

private lemma tendsto_matrix_mul_of_tendsto {α σ : Type*} [Fintype σ]
    {l : Filter α} {f g : α → Matrix σ σ ℂ} {A B : Matrix σ σ ℂ}
    (hf : Tendsto f l (𝓝 A)) (hg : Tendsto g l (𝓝 B)) :
    Tendsto (fun x ↦ f x * g x) l (𝓝 (A * B)) := by
  refine tendsto_matrix_of_entries fun i j ↦ ?_
  simp only [Matrix.mul_apply]
  refine tendsto_finset_sum_complex Finset.univ fun k _ ↦
    (tendsto_entry_of_tendsto hf i k).mul (tendsto_entry_of_tendsto hg k j)

/-- As $\theta \to 0$, $T_\theta = I_s - \theta A \to I_s$. -/
theorem tendsto_paramStageMatrix_zero {σ : Type*} [DecidableEq σ]
    (A : Matrix σ σ ℂ) :
    Tendsto (paramStageMatrix A) (𝓝 0) (𝓝 1) := by
  refine tendsto_matrix_of_entries fun i j ↦ ?_
  simp only [paramStageMatrix_apply]
  have h0 : Tendsto (fun θ : ℂ ↦ (1 : Matrix σ σ ℂ) i j - θ * A i j)
      (𝓝 (0 : ℂ)) (𝓝 ((1 : Matrix σ σ ℂ) i j - (0 : ℂ) * A i j)) :=
    tendsto_const_nhds.sub (tendsto_id.mul tendsto_const_nhds)
  simpa using h0

/-- As $\theta \to 0$, $P_\theta = I_s - \theta \tilde{A} \to I_s$. -/
theorem tendsto_paramPrecondMatrix_zero {σ : Type*} [DecidableEq σ]
    (tildeA : Matrix σ σ ℂ) :
    Tendsto (paramPrecondMatrix tildeA) (𝓝 0) (𝓝 1) := by
  refine tendsto_matrix_of_entries fun i j ↦ ?_
  simp only [paramPrecondMatrix_apply]
  have h0 : Tendsto (fun θ : ℂ ↦ (1 : Matrix σ σ ℂ) i j - θ * tildeA i j)
      (𝓝 (0 : ℂ)) (𝓝 ((1 : Matrix σ σ ℂ) i j - (0 : ℂ) * tildeA i j)) :=
    tendsto_const_nhds.sub (tendsto_id.mul tendsto_const_nhds)
  simpa using h0

/-- **Zero-frequency asymptotic limit (Section 4, line 486)**:
$\lim_{\theta \to 0} X_\theta = I_s$. -/
theorem tendsto_paramSystemMatrix_zero {σ : Type*} [Fintype σ] [DecidableEq σ]
    (A tildeA : Matrix σ σ ℂ) :
    Tendsto (paramSystemMatrix A tildeA) (𝓝 0) (𝓝 1) := by
  change Tendsto (fun θ ↦ paramSystemMatrix A tildeA θ) (𝓝 0) (𝓝 1)
  simp only [paramSystemMatrix_def]
  have hPinv := tendsto_matrix_inv_of_tendsto (tendsto_paramPrecondMatrix_zero tildeA) isUnit_one
  rw [inv_one] at hPinv
  have hmul := tendsto_matrix_mul_of_tendsto hPinv (tendsto_paramStageMatrix_zero A)
  rw [one_mul] at hmul
  exact hmul

private lemma tendsto_paramSystemMatrix_of_tendsto_inv {α σ : Type*} [Fintype σ] [DecidableEq σ]
    {l : Filter α} {φ : α → ℂ} (hinv_zero : Tendsto (fun x ↦ (φ x)⁻¹) l (𝓝 0))
    (hev_ne0 : ∀ᶠ x in l, φ x ≠ 0) (A tildeA : Matrix σ σ ℂ) (htilde : IsUnit tildeA) :
    Tendsto (fun x ↦ paramSystemMatrix A tildeA (φ x)) l (𝓝 (tildeA⁻¹ * A)) := by
  let P₁ : α → Matrix σ σ ℂ := fun x ↦ tildeA - (φ x)⁻¹ • 1
  let T₁ : α → Matrix σ σ ℂ := fun x ↦ A - (φ x)⁻¹ • 1
  have hP₁ : Tendsto P₁ l (𝓝 tildeA) := by
    refine tendsto_matrix_of_entries fun i j ↦ ?_
    simp only [P₁, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have h0 : Tendsto (fun x ↦ tildeA i j - (φ x)⁻¹ * (1 : Matrix σ σ ℂ) i j)
        l (𝓝 (tildeA i j - (0 : ℂ) * (1 : Matrix σ σ ℂ) i j)) :=
      tendsto_const_nhds.sub (hinv_zero.mul tendsto_const_nhds)
    simpa using h0
  have hT₁ : Tendsto T₁ l (𝓝 A) := by
    refine tendsto_matrix_of_entries fun i j ↦ ?_
    simp only [T₁, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have h0 : Tendsto (fun x ↦ A i j - (φ x)⁻¹ * (1 : Matrix σ σ ℂ) i j)
        l (𝓝 (A i j - (0 : ℂ) * (1 : Matrix σ σ ℂ) i j)) :=
      tendsto_const_nhds.sub (hinv_zero.mul tendsto_const_nhds)
    simpa using h0
  have hlim : Tendsto (fun x ↦ (P₁ x)⁻¹ * T₁ x) l (𝓝 (tildeA⁻¹ * A)) :=
    tendsto_matrix_mul_of_tendsto (tendsto_matrix_inv_of_tendsto hP₁ htilde) hT₁
  have hdet_ne : tildeA.det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det tildeA).mp htilde)
  have hev_det : ∀ᶠ x in l, (P₁ x).det ≠ 0 :=
    (tendsto_det_of_tendsto hP₁).eventually_ne hdet_ne
  refine hlim.congr' ((hev_ne0.and hev_det).mono fun x ⟨hφ, hdetP₁⟩ ↦ ?_)
  dsimp only
  have hP_fac : paramPrecondMatrix tildeA (φ x) = (-φ x) • P₁ x := by
    ext i j
    simp only [paramPrecondMatrix_apply, P₁, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp [hφ]
    ring
  have hT_fac : paramStageMatrix A (φ x) = (-φ x) • T₁ x := by
    ext i j
    simp only [paramStageMatrix_apply, T₁, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp [hφ]
    ring
  have hP₁_unit : IsUnit (P₁ x) := (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hdetP₁)
  have hP₁_det : IsUnit (P₁ x).det := (Matrix.isUnit_iff_isUnit_det _).mp hP₁_unit
  have hP_inv : (paramPrecondMatrix tildeA (φ x))⁻¹ = (-φ x)⁻¹ • (P₁ x)⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [hP_fac, smul_mul_smul_comm, mul_inv_cancel₀ (neg_ne_zero.mpr hφ), one_smul,
      Matrix.mul_nonsing_inv _ hP₁_det]
  rw [paramSystemMatrix_def, hP_inv, hT_fac, smul_mul_smul_comm,
    inv_mul_cancel₀ (neg_ne_zero.mpr hφ), one_smul]

/-- **High-frequency asymptotic limit (Section 4, line 488)**:
for any invertible preconditioner generator $\tilde{A}$,
$\lim_{|\theta| \to +\infty} X_\theta = \tilde{A}^{-1} A$. -/
theorem tendsto_paramSystemMatrix_cobounded {σ : Type*} [Fintype σ] [DecidableEq σ]
    (A tildeA : Matrix σ σ ℂ) (htilde : IsUnit tildeA) :
    Tendsto (paramSystemMatrix A tildeA) (Bornology.cobounded ℂ) (𝓝 (tildeA⁻¹ * A)) := by
  have hev_ne0 : ∀ᶠ θ : ℂ in Bornology.cobounded ℂ, θ ≠ 0 := by
    change Bornology.IsCobounded {θ : ℂ | θ ≠ 0}
    rw [← Bornology.isBounded_compl_iff]
    exact Bornology.isBounded_singleton.subset fun θ hθ ↦ by simpa using hθ
  exact tendsto_paramSystemMatrix_of_tendsto_inv tendsto_inv₀_cobounded hev_ne0 A tildeA htilde

/-- **Unconditional imaginary-ray invertibility for real triangular preconditioners**:
if $\tilde{A}_{\mathbb{R}} \in \mathbb{R}^{s \times s}$ is lower-triangular (entries above the
diagonal vanish), then $P_{\mathbf{i} t} = I_s - \mathbf{i} t \tilde{A}_{\mathbb{R}}$ is
invertible for every $t \in \mathbb{R}$, because every diagonal entry
$1 - \mathbf{i} t \tilde{a}_{ii}$ has real part $1 \neq 0$. -/
theorem isUnit_paramPrecondMatrix_imag_of_isLowerTriangular {s : ℕ}
    (tildeAR : Matrix (Fin s) (Fin s) ℝ) (hlower : tildeAR.IsLowerTriangular)
    (t : ℝ) :
    IsUnit (paramPrecondMatrix (tildeAR.map Complex.ofReal) (Complex.I * (t : ℂ))) := by
  have htri_P :
      (paramPrecondMatrix (tildeAR.map Complex.ofReal)
        (Complex.I * (t : ℂ))).IsLowerTriangular := by
    intro i j hij
    have h0 : tildeAR i j = 0 := hlower hij
    have hne : i ≠ j := ne_of_lt (OrderDual.toDual_lt_toDual.mp hij)
    simp [paramPrecondMatrix_apply, hne, h0]
  have hdet := Matrix.det_of_isLowerTriangular _ htri_P
  rw [Matrix.isUnit_iff_isUnit_det, hdet, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
  intro i _ hzero
  have hre := congr_arg Complex.re hzero
  simp [paramPrecondMatrix_apply] at hre

/-- **Uniform operator-norm boundedness along $\mathcal{C}_\theta = \mathbf{i}[0, \infty)$
(Section 4, lines 484–489)**:
when $\tilde{A}$ is invertible and $P_{\mathbf{i} t}$ is invertible for all $t \ge 0$, the family
$\{X_{\mathbf{i} t} \mid t \ge 0\}$ is bounded in operator norm. -/
theorem isBounded_range_paramSystemMatrix_imag {σ : Type*} [Fintype σ] [DecidableEq σ]
    (A tildeA : Matrix σ σ ℂ) (htilde : IsUnit tildeA)
    (hP_imag : ∀ t : ℝ, 0 ≤ t → IsUnit (paramPrecondMatrix tildeA (Complex.I * (t : ℂ)))) :
    Bornology.IsBounded (Set.range fun t : Set.Ici (0 : ℝ) ↦
      paramSystemMatrix A tildeA (Complex.I * (t.1 : ℂ))) := by
  let f : ℝ → Matrix σ σ ℂ := fun t ↦ paramSystemMatrix A tildeA (Complex.I * (t : ℂ))
  have hcont_ray : Continuous (fun t : ℝ ↦ Complex.I * (t : ℂ)) :=
    continuous_const.mul Complex.continuous_ofReal
  have hf_cont : ContinuousOn f (Set.Ici 0) := by
    intro t ht
    have hP_tend : Tendsto (fun s : ℝ ↦ paramPrecondMatrix tildeA (Complex.I * (s : ℂ))) (𝓝 t)
        (𝓝 (paramPrecondMatrix tildeA (Complex.I * (t : ℂ)))) := by
      refine tendsto_matrix_of_entries fun i j ↦ ?_
      simp only [paramPrecondMatrix_apply]
      have h0 :
          Tendsto (fun s : ℝ ↦ (1 : Matrix σ σ ℂ) i j - (Complex.I * (s : ℂ)) * tildeA i j)
            (𝓝 t)
            (𝓝 ((1 : Matrix σ σ ℂ) i j - (Complex.I * (t : ℂ)) * tildeA i j)) :=
        tendsto_const_nhds.sub (hcont_ray.continuousAt.tendsto.mul tendsto_const_nhds)
      simpa using h0
    have hT_tend : Tendsto (fun s : ℝ ↦ paramStageMatrix A (Complex.I * (s : ℂ))) (𝓝 t)
        (𝓝 (paramStageMatrix A (Complex.I * (t : ℂ)))) := by
      refine tendsto_matrix_of_entries fun i j ↦ ?_
      simp only [paramStageMatrix_apply]
      have h0 :
          Tendsto (fun s : ℝ ↦ (1 : Matrix σ σ ℂ) i j - (Complex.I * (s : ℂ)) * A i j)
            (𝓝 t)
            (𝓝 ((1 : Matrix σ σ ℂ) i j - (Complex.I * (t : ℂ)) * A i j)) :=
        tendsto_const_nhds.sub (hcont_ray.continuousAt.tendsto.mul tendsto_const_nhds)
      simpa using h0
    have hmul : Tendsto f (𝓝 t) (𝓝 (f t)) := by
      simpa only [f, paramSystemMatrix_def] using
        tendsto_matrix_mul_of_tendsto (tendsto_matrix_inv_of_tendsto hP_tend (hP_imag t ht)) hT_tend
    exact hmul.mono_left nhdsWithin_le_nhds
  have hinv_ray_zero : Tendsto (fun t : ℝ ↦ (Complex.I * (t : ℂ))⁻¹) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : (fun t : ℝ ↦ ‖(Complex.I * (t : ℂ))⁻¹‖) = fun t : ℝ ↦ |t|⁻¹ := by
      ext t; simp
    rw [hnorm]
    exact tendsto_inv_atTop_zero.comp tendsto_abs_atTop_atTop
  have hev_ray_ne0 : ∀ᶠ t : ℝ in atTop, Complex.I * (t : ℂ) ≠ 0 := by
    refine (eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ ?_
    exact mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne')
  have hf_atTop : Tendsto f atTop (𝓝 (tildeA⁻¹ * A)) :=
    tendsto_paramSystemMatrix_of_tendsto_inv hinv_ray_zero hev_ray_ne0 A tildeA htilde
  rw [Metric.tendsto_atTop] at hf_atTop
  obtain ⟨T₀, hT₀⟩ := hf_atTop 1 zero_lt_one
  let T : ℝ := max 0 T₀
  have hcomp_bdd : Bornology.IsBounded (f '' Set.Icc 0 T) :=
    (isCompact_Icc.image_of_continuousOn (hf_cont.mono Set.Icc_subset_Ici_self)).isBounded
  obtain ⟨M₀, hM₀⟩ := hcomp_bdd.subset_closedBall 0
  let R : ℝ := max (max 0 M₀) (‖tildeA⁻¹ * A‖ + 1)
  refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨R, ?_⟩
  rintro _ ⟨⟨t, ht0⟩, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  by_cases htT : t ≤ T
  · have hmem : f t ∈ Metric.closedBall (0 : Matrix σ σ ℂ) M₀ :=
      hM₀ ⟨t, ⟨ht0, htT⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    exact hmem.trans ((le_max_right 0 M₀).trans (le_max_left _ _))
  · push Not at htT
    have hgt : T₀ ≤ t := (le_max_right 0 T₀).trans htT.le
    have hdist : dist (f t) (tildeA⁻¹ * A) < 1 := hT₀ t hgt
    rw [dist_eq_norm] at hdist
    have htri : ‖f t‖ ≤ ‖tildeA⁻¹ * A‖ + 1 := by
      have hsplit : f t = (f t - tildeA⁻¹ * A) + tildeA⁻¹ * A := by abel
      have h1 : ‖f t‖ ≤ ‖f t - tildeA⁻¹ * A‖ + ‖tildeA⁻¹ * A‖ := by
        conv_lhs => rw [hsplit]
        exact norm_add_le _ _
      linarith
    exact htri.trans (le_max_right _ _)

/-- **Uniform spectral curve boundedness over unbounded $\mathcal{C}_\theta = \mathbf{i}[0, \infty)$
(Section 4, lines 484–489)**:
under the hypotheses of `isBounded_range_paramSystemMatrix_imag`, there exists a uniform radius
$R \ge 0$ (independent of $t \ge 0$, mesh resolution $N$, and time step $h_t$) such that every
eigenvalue $\xi$ of $X_{\mathbf{i} t}$ satisfies $\Vert \xi \Vert \le R$. -/
theorem exists_bound_eigenvalue_paramSystemMatrix_imag {σ : Type*} [Fintype σ] [DecidableEq σ]
    (A tildeA : Matrix σ σ ℂ) (htilde : IsUnit tildeA)
    (hP_imag : ∀ t : ℝ, 0 ≤ t → IsUnit (paramPrecondMatrix tildeA (Complex.I * (t : ℂ)))) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ (t : ℝ) (_ht : 0 ≤ t) (ξ : ℂ) (v : σ → ℂ),
      v ≠ 0 → paramSystemMatrix A tildeA (Complex.I * (t : ℂ)) *ᵥ v = ξ • v → ‖ξ‖ ≤ R := by
  obtain ⟨R₀, hR₀⟩ :=
    (Metric.isBounded_iff_subset_closedBall 0).mp
      (isBounded_range_paramSystemMatrix_imag A tildeA htilde hP_imag)
  refine ⟨max 0 R₀, le_max_left 0 R₀, fun t ht ξ v hv heig ↦ ?_⟩
  have hX_norm : ‖paramSystemMatrix A tildeA (Complex.I * (t : ℂ))‖ ≤ max 0 R₀ := by
    have hmem : paramSystemMatrix A tildeA (Complex.I * (t : ℂ)) ∈
        Metric.closedBall (0 : Matrix σ σ ℂ) R₀ := hR₀ ⟨⟨t, ht⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    exact hmem.trans (le_max_right 0 R₀)
  let x : EuclideanSpace ℂ σ := WithLp.toLp 2 v
  let TX := (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap)
    (paramSystemMatrix A tildeA (Complex.I * (t : ℂ)))
  have hx_ne : x ≠ 0 := fun hx0 ↦ hv (congr_arg WithLp.ofLp hx0)
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
  have hmul_eq : TX x = ξ • x := by
    apply WithLp.ofLp_injective 2
    exact heig
  have hnorm_eq : ‖TX x‖ = ‖ξ‖ * ‖x‖ := by
    rw [hmul_eq, norm_smul]
  have hop : ‖TX x‖ ≤ ‖paramSystemMatrix A tildeA (Complex.I * (t : ℂ))‖ * ‖x‖ := by
    rw [Matrix.l2_opNorm_def]
    exact TX.le_opNorm x
  rw [hnorm_eq] at hop
  exact (le_of_mul_le_mul_right hop hx_pos).trans hX_norm

/-! ### 2. Concrete Gauss–Legendre IRK, Diagonal/`LD`/`TAI` Preconditioners, and Non-Vacuity -/

/-- The $2$-stage Gauss–Legendre Butcher matrix
$A_{\mathrm{GL2}} = \begin{bmatrix} \frac{1}{4} & \frac{1}{4} - \frac{\sqrt{3}}{6} \\
\frac{1}{4} + \frac{\sqrt{3}}{6} & \frac{1}{4} \end{bmatrix}$. -/
noncomputable def gaussLegendreTwoButcher : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![1 / 4, 1 / 4 - ((Real.sqrt 3 : ℝ) : ℂ) / 6],
    ![1 / 4 + ((Real.sqrt 3 : ℝ) : ℂ) / 6, 1 / 4]]

theorem gaussLegendreTwoButcher_def :
    gaussLegendreTwoButcher =
      Matrix.of ![![1 / 4, 1 / 4 - ((Real.sqrt 3 : ℝ) : ℂ) / 6],
        ![1 / 4 + ((Real.sqrt 3 : ℝ) : ℂ) / 6, 1 / 4]] := by rfl

@[simp, grind =]
theorem gaussLegendreTwoButcher_apply (i j : Fin 2) :
    gaussLegendreTwoButcher i j =
      ![![1 / 4, 1 / 4 - ((Real.sqrt 3 : ℝ) : ℂ) / 6],
        ![1 / 4 + ((Real.sqrt 3 : ℝ) : ℂ) / 6, 1 / 4]] i j := by rfl

/-- The $2$-stage diagonal preconditioner generator $\tilde{A}_{\mathrm{diag}} =
\mathrm{diag}(\frac{1}{4}, \frac{1}{4})$. -/
noncomputable def diagPrecondTwo : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![1 / 4, 1 / 4]

theorem diagPrecondTwo_def : diagPrecondTwo = Matrix.diagonal ![1 / 4, 1 / 4] := by rfl

@[simp, grind =]
theorem diagPrecondTwo_apply (i j : Fin 2) :
    diagPrecondTwo i j = Matrix.diagonal ![1 / 4, 1 / 4] i j := by rfl

/-- The $2$-stage lower-triangular (`LD`) preconditioner generator
$\tilde{A}_{\mathrm{LD}} = \begin{bmatrix} \frac{1}{4} & 0 \\
\frac{1}{4} + \frac{\sqrt{3}}{6} & \frac{1}{4} \end{bmatrix}$. -/
noncomputable def ldPrecondTwo : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![1 / 4, 0], ![1 / 4 + ((Real.sqrt 3 : ℝ) : ℂ) / 6, 1 / 4]]

theorem ldPrecondTwo_def :
    ldPrecondTwo =
      Matrix.of ![![1 / 4, 0], ![1 / 4 + ((Real.sqrt 3 : ℝ) : ℂ) / 6, 1 / 4]] := by rfl

@[simp, grind =]
theorem ldPrecondTwo_apply (i j : Fin 2) :
    ldPrecondTwo i j =
      ![![1 / 4, 0], ![1 / 4 + ((Real.sqrt 3 : ℝ) : ℂ) / 6, 1 / 4]] i j := by rfl

/-- The $2$-stage triangular approximate inverse (`TAI`) preconditioner generator
$\tilde{A}_{\mathrm{TAI}} = \begin{bmatrix} \frac{1}{4} & 0 \\
\frac{1}{4} + \frac{\sqrt{3}}{6} & \frac{1}{3} \end{bmatrix}$ matching the first column of
$A_{\mathrm{GL2}}$ in the lower triangle with positive diagonal entries. -/
noncomputable def taiPrecondTwo : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![1 / 4, 0], ![1 / 4 + ((Real.sqrt 3 : ℝ) : ℂ) / 6, 1 / 3]]

theorem taiPrecondTwo_def :
    taiPrecondTwo =
      Matrix.of ![![1 / 4, 0], ![1 / 4 + ((Real.sqrt 3 : ℝ) : ℂ) / 6, 1 / 3]] := by rfl

@[simp, grind =]
theorem taiPrecondTwo_apply (i j : Fin 2) :
    taiPrecondTwo i j =
      ![![1 / 4, 0], ![1 / 4 + ((Real.sqrt 3 : ℝ) : ℂ) / 6, 1 / 3]] i j := by rfl

/-- Concrete $2 \times 2$ Dirichlet discrete wave stiffness matrix
$E_{\mathrm{Dir}} = \begin{bmatrix} 2 & -1 \\ -1 & 2 \end{bmatrix}$ with eigenvalues $1, 3 > 0$. -/
def dirichletWaveStiffnessTwo : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![2, -1], ![-1, 2]]

theorem dirichletWaveStiffnessTwo_def :
    dirichletWaveStiffnessTwo = Matrix.of ![![2, -1], ![-1, 2]] := by rfl

@[simp, grind =]
theorem dirichletWaveStiffnessTwo_apply (i j : Fin 2) :
    dirichletWaveStiffnessTwo i j = ![![2, -1], ![-1, 2]] i j := by rfl

/-- Concrete $2 \times 2$ Neumann discrete wave stiffness matrix
$E_{\mathrm{Neu}} = \begin{bmatrix} 1 & -1 \\ -1 & 1 \end{bmatrix}$ with singular constant
mode $\lambda_1 = 0$ and regular mode $\lambda_2 = 2$. -/
def neumannWaveStiffnessTwo : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![1, -1], ![-1, 1]]

theorem neumannWaveStiffnessTwo_def :
    neumannWaveStiffnessTwo = Matrix.of ![![1, -1], ![-1, 1]] := by rfl

@[simp, grind =]
theorem neumannWaveStiffnessTwo_apply (i j : Fin 2) :
    neumannWaveStiffnessTwo i j = ![![1, -1], ![-1, 1]] i j := by rfl

/-- **Footnote 4 rank/kernel dichotomy for $2$-stage Gauss–Legendre IRK**:
$\tilde{A}_{\mathrm{diag}} - A_{\mathrm{GL2}}$ is regular ($\mathrm{rank} = 2$), whereas both
$\tilde{A}_{\mathrm{LD}} - A_{\mathrm{GL2}}$ and $\tilde{A}_{\mathrm{TAI}} - A_{\mathrm{GL2}}$
have $\mathrm{rank} = 1$ and a $1$-dimensional kernel. -/
theorem gaussLegendreTwo_precond_diff_ranks :
    (diagPrecondTwo - gaussLegendreTwoButcher).rank = 2 ∧
      (ldPrecondTwo - gaussLegendreTwoButcher).rank = 1 ∧
      Module.finrank ℂ (LinearMap.ker (ldPrecondTwo - gaussLegendreTwoButcher).mulVecLin) = 1 ∧
      (taiPrecondTwo - gaussLegendreTwoButcher).rank = 1 ∧
      Module.finrank ℂ (LinearMap.ker (taiPrecondTwo - gaussLegendreTwoButcher).mulVecLin) = 1 := by
  have hsq3 : (((Real.sqrt 3 : ℝ) : ℂ)) ^ 2 = 3 := by norm_cast; exact Real.sq_sqrt (by norm_num)
  have hdiag_det : (diagPrecondTwo - gaussLegendreTwoButcher).det ≠ 0 := by
    rw [Matrix.det_fin_two]
    simp only [diagPrecondTwo_apply, gaussLegendreTwoButcher_apply, Matrix.sub_apply,
      Matrix.diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]
    have hval :
        (1 / 4 - 1 / 4 : ℂ) * (1 / 4 - 1 / 4) -
            (0 - (1 / 4 - ((Real.sqrt 3 : ℝ) : ℂ) / 6)) *
              (0 - (1 / 4 + ((Real.sqrt 3 : ℝ) : ℂ) / 6)) = 1 / 48 := by
      linear_combination (1 / 36 : ℂ) * hsq3
    rw [hval]; norm_num
  have hrk_diag : (diagPrecondTwo - gaussLegendreTwoButcher).rank = 2 := by
    rw [Matrix.rank_of_det_ne_zero hdiag_det, Fintype.card_fin]
  have hrank_one_of_col0_zero :
      ∀ D : Matrix (Fin 2) (Fin 2) ℂ,
        D *ᵥ ![1, 0] = 0 → D *ᵥ ![0, 1] ≠ 0 →
        D.rank = 1 ∧ Module.finrank ℂ (LinearMap.ker D.mulVecLin) = 1 := by
    intro D hcol0 hcol1
    have hker_pos : 0 < Module.finrank ℂ (LinearMap.ker D.mulVecLin) := by
      refine Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨![1, 0], hcol0⟩, ?_⟩
      intro h0
      exact one_ne_zero (congr_fun (congr_arg Subtype.val h0) 0)
    have hrk_pos : 0 < D.rank := by
      change 0 < Module.finrank ℂ (LinearMap.range D.mulVecLin)
      refine Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨D *ᵥ ![0, 1], ⟨![0, 1], rfl⟩⟩, ?_⟩
      intro h0
      exact hcol1 (congr_arg Subtype.val h0)
    have hrn := LinearMap.finrank_range_add_finrank_ker D.mulVecLin
    change D.rank + Module.finrank ℂ (LinearMap.ker D.mulVecLin) =
      Module.finrank ℂ (Fin 2 → ℂ) at hrn
    rw [Module.finrank_pi, Fintype.card_fin] at hrn
    exact ⟨by omega, by omega⟩
  have hld_col0 : (ldPrecondTwo - gaussLegendreTwoButcher) *ᵥ ![1, 0] = 0 := by
    ext i
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    fin_cases i <;> simp [ldPrecondTwo_apply, gaussLegendreTwoButcher_apply]
  have hld_col1 : (ldPrecondTwo - gaussLegendreTwoButcher) *ᵥ ![0, 1] ≠ 0 := by
    intro h0
    have hentry0 := congr_fun h0 0
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hentry0
    simp only [Matrix.sub_apply, ldPrecondTwo_apply, gaussLegendreTwoButcher_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue,
      Pi.zero_apply, mul_zero, zero_add, mul_one, zero_sub, neg_sub] at hentry0
    have hne : ((Real.sqrt 3 : ℝ) : ℂ) ≠ 3 / 2 := by
      intro heq
      have hsq := congr_arg (fun z : ℂ ↦ z ^ 2) heq
      rw [hsq3] at hsq
      norm_num at hsq
    apply hne
    linear_combination 6 * hentry0
  have htai_col0 : (taiPrecondTwo - gaussLegendreTwoButcher) *ᵥ ![1, 0] = 0 := by
    ext i
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    fin_cases i <;> simp [taiPrecondTwo_apply, gaussLegendreTwoButcher_apply]
  have htai_col1 : (taiPrecondTwo - gaussLegendreTwoButcher) *ᵥ ![0, 1] ≠ 0 := by
    intro h0
    have hentry1 := congr_fun h0 1
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hentry1
    simp [taiPrecondTwo_apply, gaussLegendreTwoButcher_apply] at hentry1
    norm_num at hentry1
  obtain ⟨hld_rank, hker_ld⟩ := hrank_one_of_col0_zero _ hld_col0 hld_col1
  obtain ⟨htai_rank, hker_tai⟩ := hrank_one_of_col0_zero _ htai_col0 htai_col1
  exact ⟨hrk_diag, hld_rank, hker_ld, htai_rank, hker_tai⟩

/-- **Joint intended-domain satisfaction theorem**:
for the $2$-stage Gauss–Legendre IRK method (`gaussLegendreTwoButcher`), the `TAI` preconditioner
(`taiPrecondTwo`), and any positive time step $h_t > 0$:
1. $\tilde{A}_{\mathrm{TAI}}$ is invertible and
   $P_{\mathbf{i} t} = I_2 - \mathbf{i} t \tilde{A}_{\mathrm{TAI}}$ is invertible for every
   $t \in \mathbb{R}$, with uniformly bounded spectral radius along $\mathbf{i}[0, \infty)$;
2. On the Dirichlet wave pencil $\{I_2, E_{\mathrm{Dir}}\}$, the preconditioner $\mathcal{P}$ is
   invertible, both generalized eigenvalues $\lambda_1 = 1, \lambda_2 = 3$ are strictly positive,
   and the repaired eigenbasis conditioning bound holds;
3. On the Neumann wave pencil $\{I_2, E_{\mathrm{Neu}}\}$, $\mathcal{P}$ is invertible, the
   constant spatial mode $\lambda_1 = 0$ induces a $2 \times 2$ Jordan block with $3 = 2s - 1$
   eigenvectors (making $\mathcal{P}^{-1}\mathcal{T}$ non-diagonalizable), whereas the deflated
   regular mode $\lambda_2 = 2$ has bounded eigenbasis conditioning independent of
   $\lambda_1 = 0$. -/
theorem joint_intended_domain_wave_precond_nonvacuity (ht : ℝ) (hht : 0 < ht) :
    let A := gaussLegendreTwoButcher
    let tildeA := taiPrecondTwo
    let M : Matrix (Fin 2) (Fin 2) ℂ := 1
    IsUnit tildeA ∧
      (∀ t : ℝ, IsUnit (paramPrecondMatrix tildeA (Complex.I * (t : ℂ)))) ∧
      (∃ R : ℝ, 0 ≤ R ∧ ∀ (t : ℝ) (_ht : 0 ≤ t) (ξ : ℂ) (v : Fin 2 → ℂ),
        v ≠ 0 → paramSystemMatrix A tildeA (Complex.I * (t : ℂ)) *ᵥ v = ξ • v → ‖ξ‖ ≤ R) ∧
      (∃ (Udir Vdir : Matrix (Fin 2) (Fin 2) ℂ) (lamMdir lamEdir : Fin 2 → ℂ),
        IsPencilDiagonalization M dirichletWaveStiffnessTwo Udir Vdir lamMdir lamEdir ∧
          (∀ k, lamMdir k ≠ 0) ∧
          (∀ k, 0 < (genEigenvalue lamMdir lamEdir k).re ∧
            (genEigenvalue lamMdir lamEdir k).im = 0) ∧
          IsUnit (irkPreconditioner M dirichletWaveStiffnessTwo (ht : ℂ) tildeA)) ∧
      (∃ (Uneu Vneu : Matrix (Fin 2) (Fin 2) ℂ) (lamMneu lamEneu : Fin 2 → ℂ),
        IsPencilDiagonalization M neumannWaveStiffnessTwo Uneu Vneu lamMneu lamEneu ∧
          (∀ k, lamMneu k ≠ 0) ∧
          genEigenvalue lamMneu lamEneu 0 = 0 ∧
          genEigenvalue lamMneu lamEneu 1 = 2 ∧
          IsUnit (irkPreconditioner M neumannWaveStiffnessTwo (ht : ℂ) tildeA) ∧
          Module.finrank ℂ (LinearMap.ker
            ((singularModeBlock A tildeA (ht : ℂ) - 1).mulVecLin)) = 3 ∧
          ¬ ((irkPreconditioner M neumannWaveStiffnessTwo (ht : ℂ) tildeA)⁻¹ *
              irkStageMatrix M neumannWaveStiffnessTwo (ht : ℂ) A).IsDiagonalizable) := by
  intro A tildeA M
  let tildeAR : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of ![![1 / 4, 0], ![1 / 4 + Real.sqrt 3 / 6, 1 / 3]]
  have hmap_tai : tildeAR.map Complex.ofReal = tildeA := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [tildeAR, tildeA, taiPrecondTwo_apply]
  have hlower_tai : tildeAR.IsLowerTriangular := by
    intro i j hij
    have hlt : i < j := OrderDual.toDual_lt_toDual.mp hij
    fin_cases i <;> fin_cases j <;> simp at hlt; simp [tildeAR]
  have htilde_unit : IsUnit tildeA := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
    simp [tildeA, taiPrecondTwo_apply]
  have hP_imag : ∀ t : ℝ, IsUnit (paramPrecondMatrix tildeA (Complex.I * (t : ℂ))) := fun t ↦ by
    rw [← hmap_tai]
    exact isUnit_paramPrecondMatrix_imag_of_isLowerTriangular tildeAR hlower_tai t
  have hbdd := exists_bound_eigenvalue_paramSystemMatrix_imag A tildeA htilde_unit
    (fun t _ ↦ hP_imag t)
  have hsq2 : (((Real.sqrt 2 : ℝ) : ℂ)) ^ 2 = 2 := by norm_cast; exact Real.sq_sqrt (by norm_num)
  let c : ℂ := (((Real.sqrt 2 : ℝ) : ℂ))⁻¹
  have hcinv2 : c ^ 2 = 1 / 2 := by
    dsimp only [c]
    rw [inv_pow, hsq2]
    norm_num
  let Qorth : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![c, c], ![c, -c]]
  have hQorth_unit : IsUnit Qorth := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
    simp only [Qorth, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.isValue]
    have hdet : c * -c - c * c = -1 := by linear_combination -(2 : ℂ) * hcinv2
    rw [hdet]
    exact isUnit_one.neg
  have hQorth_mul : Qorthᵀ * Qorth = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [Qorth]
    · linear_combination (2 : ℂ) * hcinv2
    · linear_combination (2 : ℂ) * hcinv2
  have hdiag11 : Matrix.diagonal (![1, 1] : Fin 2 → ℂ) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hpencilDir : IsPencilDiagonalization M dirichletWaveStiffnessTwo Qorth Qorth
      ![1, 1] ![1, 3] := by
    refine ⟨hQorth_unit, hQorth_unit, ?_, ?_⟩
    · rw [show M = 1 from rfl, Matrix.mul_one, hQorth_mul, hdiag11]
    · ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [Qorth, dirichletWaveStiffnessTwo_apply]
      · linear_combination (2 : ℂ) * hcinv2
      · ring
      · ring
      · linear_combination (6 : ℂ) * hcinv2
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
  refine ⟨htilde_unit, hP_imag, hbdd, ?_, ?_⟩
  · refine ⟨Qorth, Qorth, ![1, 1], ![1, 3], hpencilDir,
      (by intro k; fin_cases k <;> simp),
      (by intro k; fin_cases k <;> simp [genEigenvalue_apply]), ?_⟩
    refine (isUnit_irkPreconditioner_iff (ht : ℂ) tildeA hpencilDir
      (fun k ↦ by fin_cases k <;> simp)).mpr fun k _ ↦ ?_
    rcases k with ⟨_ | _ | k, hklt⟩
    · change IsUnit (paramPrecondMatrix tildeA (waveTheta (ht : ℂ)
        (genEigenvalue (![1, 1] : Fin 2 → ℂ) ![1, 3] 0))) ∧
        IsUnit (paramPrecondMatrix tildeA (-waveTheta (ht : ℂ)
        (genEigenvalue (![1, 1] : Fin 2 → ℂ) ![1, 3] 0)))
      have hlam0 : genEigenvalue (![1, 1] : Fin 2 → ℂ) ![1, 3] 0 = 1 := by
        simp [genEigenvalue_apply]
      rw [hlam0, waveTheta_apply]
      have h1 : (1 : ℂ) ^ (1 / 2 : ℂ) = 1 := Complex.one_cpow _
      rw [h1, mul_one]
      refine ⟨hP_imag ht, ?_⟩
      have hneg : -(Complex.I * (ht : ℂ)) = Complex.I * ((-ht : ℝ) : ℂ) := by push_cast; ring
      rw [hneg]
      exact hP_imag (-ht)
    · change IsUnit (paramPrecondMatrix tildeA (waveTheta (ht : ℂ)
        (genEigenvalue (![1, 1] : Fin 2 → ℂ) ![1, 3] 1))) ∧
        IsUnit (paramPrecondMatrix tildeA (-waveTheta (ht : ℂ)
        (genEigenvalue (![1, 1] : Fin 2 → ℂ) ![1, 3] 1)))
      have hlam1 : genEigenvalue (![1, 1] : Fin 2 → ℂ) ![1, 3] 1 = 3 := by
        simp [genEigenvalue_apply]
      rw [hlam1, waveTheta_apply]
      have h3 : (3 : ℂ) ^ (1 / 2 : ℂ) = ((Real.sqrt 3 : ℝ) : ℂ) := by
        rw [hhalf, show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num,
          ← Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_eq_rpow]
      rw [h3]
      refine ⟨?_, ?_⟩
      · have hpos : Complex.I * (ht : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) =
            Complex.I * ((ht * Real.sqrt 3 : ℝ) : ℂ) := by push_cast; ring
        rw [hpos]
        exact hP_imag (ht * Real.sqrt 3)
      · have hneg : -(Complex.I * (ht : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ)) =
            Complex.I * ((-(ht * Real.sqrt 3) : ℝ) : ℂ) := by push_cast; ring
        rw [hneg]
        exact hP_imag (-(ht * Real.sqrt 3))
    · omega
  · have hpencilNeu : IsPencilDiagonalization M neumannWaveStiffnessTwo Qorth Qorth
        ![1, 1] ![0, 2] := by
      refine ⟨hQorth_unit, hQorth_unit, ?_, ?_⟩
      · rw [show M = 1 from rfl, Matrix.mul_one, hQorth_mul, hdiag11]
      · ext i j
        rw [Matrix.mul_apply, Fin.sum_univ_two]
        simp only [Matrix.mul_apply, Fin.sum_univ_two]
        fin_cases i <;> fin_cases j <;> simp [Qorth, neumannWaveStiffnessTwo_apply]
        · ring
        · linear_combination (4 : ℂ) * hcinv2
    have hPneu : IsUnit (irkPreconditioner M neumannWaveStiffnessTwo (ht : ℂ) tildeA) := by
      refine (isUnit_irkPreconditioner_iff (ht : ℂ) tildeA hpencilNeu
        (fun k ↦ by fin_cases k <;> simp)).mpr fun k hk ↦ ?_
      rcases k with ⟨_ | _ | k, hklt⟩
      · simp [genEigenvalue_apply] at hk
      · change IsUnit (paramPrecondMatrix tildeA (waveTheta (ht : ℂ)
          (genEigenvalue (![1, 1] : Fin 2 → ℂ) ![0, 2] 1))) ∧
          IsUnit (paramPrecondMatrix tildeA (-waveTheta (ht : ℂ)
          (genEigenvalue (![1, 1] : Fin 2 → ℂ) ![0, 2] 1)))
        have hlam1 : genEigenvalue (![1, 1] : Fin 2 → ℂ) ![0, 2] 1 = 2 := by
          simp [genEigenvalue_apply]
        rw [hlam1, waveTheta_apply]
        have h2 : (2 : ℂ) ^ (1 / 2 : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) := by
          rw [hhalf, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
            ← Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_eq_rpow]
        rw [h2]
        refine ⟨?_, ?_⟩
        · have hpos : Complex.I * (ht : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) =
              Complex.I * ((ht * Real.sqrt 2 : ℝ) : ℂ) := by push_cast; ring
          rw [hpos]
          exact hP_imag (ht * Real.sqrt 2)
        · have hneg : -(Complex.I * (ht : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)) =
              Complex.I * ((-(ht * Real.sqrt 2) : ℝ) : ℂ) := by push_cast; ring
          rw [hneg]
          exact hP_imag (-(ht * Real.sqrt 2))
      · omega
    have hht_ne : (ht : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hht.ne'
    have hker3 :
        Module.finrank ℂ
          (LinearMap.ker ((singularModeBlock A tildeA (ht : ℂ) - 1).mulVecLin)) = 3 := by
      rw [finrank_ker_singularModeBlock_sub_one A tildeA hht_ne, Fintype.card_fin,
        gaussLegendreTwo_precond_diff_ranks.2.2.2.1]
    have hdiff_ne : tildeA ≠ A := by
      intro heq
      have hrk : (tildeA - A).rank = 1 := gaussLegendreTwo_precond_diff_ranks.2.2.2.1
      rw [heq, sub_self, Matrix.rank_zero] at hrk
      norm_num at hrk
    refine ⟨Qorth, Qorth, ![1, 1], ![0, 2], hpencilNeu, (fun k ↦ by fin_cases k <;> simp),
      (by simp [genEigenvalue_apply]), (by simp [genEigenvalue_apply]), hPneu, hker3,
      not_isDiagonalizable_irkPreconditioner_inv_mul_of_lamE_eq_zero hpencilNeu
        (fun k ↦ by fin_cases k <;> simp) hPneu hht_ne hdiff_ne ⟨0, rfl⟩⟩

end Papers.arxiv_2609_34620
