module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Gaoxiang Tang, Huanran Chen, and Ziming Liu, "Beyond Quadratic Loss: The Stability Phase
Diagram of Adam", arXiv:2609.18314 (v2), https://arxiv.org/abs/2609.18314v2. Original paper
copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Papers.arxiv_2609_18314.HessianCollapse

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.Order.Field
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Entropic Hessian Collapse and Binary Cross-Entropy Specialization

Formalization of empirical cross-entropy Hessian collapse on canonical `Optimization.hessianMatrix`,
simplex vector convergence to canonical `Pi.single` targets, coordinate-wise binary cross-entropy
(BCE) reduction via `Real.sigmoid`, and linear, nonlinear multi-class, and imperfect-reconstruction
sharpness witnesses in *Beyond Quadratic Loss: The Stability Phase Diagram of Adam*
(`arXiv:2609.18314v2`), proved under standard Lean axioms:

1. **Empirical cross-entropy Hessian collapse**: empirical-average operator norm bound
   `l2_opNorm_hessianMatrix_empiricalCrossEntropy_le`, vector-to-target equivalence
   `tendsto_softmax_piSingle_iff`, pointwise-neighborhood collapse `hessian_collapse_tendsto_zero`
   and `hessian_collapse_of_tendsto_piSingle`, and global twice-differentiable corollary
   `hessian_collapse_of_twice_differentiable`.
2. **Coordinate-wise binary cross-entropy specialization**: `binaryCrossEntropyLoss`,
   `empiricalBinaryCrossEntropy`, and `bce_hessian_collapse_tendsto_zero` via `Real.sigmoid`.
3. **Sharpness and non-degeneracy witnesses**: confident linear BCE collapse
   (`witness_hessian_collapse_linear`), multi-sample multi-class 2D nonlinear-logit collapse with
   nontrivial GGN second-order remainder (`witness_hessian_collapse_nonlinear_multiclass`), and
   nonzero curvature `‖∇²ℓ(0)‖ = 1 / 4 > 0` at `p_1 = 1 / 2`
   (`witness_hessian_noncollapse_when_imperfect`).

## Main declarations

- `Papers.arxiv_2609_18314.l2_opNorm_hessianMatrix_empiricalCrossEntropy_le`,
  `Papers.arxiv_2609_18314.tendsto_softmax_piSingle_iff`,
  `Papers.arxiv_2609_18314.hessian_collapse_tendsto_zero`,
  `Papers.arxiv_2609_18314.hessian_collapse_of_tendsto_piSingle`,
  `Papers.arxiv_2609_18314.hessian_collapse_of_twice_differentiable`.
- `Papers.arxiv_2609_18314.binaryCrossEntropyLoss`,
  `Papers.arxiv_2609_18314.empiricalBinaryCrossEntropy`,
  `Papers.arxiv_2609_18314.bce_hessian_collapse_tendsto_zero`.
- `Papers.arxiv_2609_18314.witness_hessian_collapse_linear`,
  `Papers.arxiv_2609_18314.witness_hessian_collapse_nonlinear_multiclass`,
  `Papers.arxiv_2609_18314.witness_hessian_noncollapse_when_imperfect`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2609.18314v2`):
- `\label{lem:hessian-collapse}` & `\label{proof:hessian-collapse}`:
  `l2_opNorm_hessianMatrix_empiricalCrossEntropy_le`, `tendsto_softmax_piSingle_iff`,
  `hessian_collapse_tendsto_zero`, `hessian_collapse_of_tendsto_piSingle`,
  `hessian_collapse_of_twice_differentiable`, `binaryCrossEntropyLoss`,
  `empiricalBinaryCrossEntropy`, `bce_hessian_collapse_tendsto_zero`,
  `witness_hessian_collapse_linear`, `witness_hessian_collapse_nonlinear_multiclass`, and
  `witness_hessian_noncollapse_when_imperfect`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_18314

open Filter Optimization Topology
open scoped Matrix Matrix.Norms.L2Operator RealInnerProductSpace

private lemma eventually_all_finset {α β : Type*} {l : Filter α} (s : Finset β)
    (P : β → α → Prop) (h : ∀ b ∈ s, ∀ᶠ a in l, P b a) :
    ∀ᶠ a in l, ∀ b ∈ s, P b a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Eventually.of_forall fun _ _ hb ↦ absurd hb (Finset.notMem_empty _)
  | insert b s hbs ih =>
    rw [Finset.forall_mem_insert] at h
    filter_upwards [h.1, ih h.2] with a ha1 ha2 b' hb'
    rcases Finset.mem_insert.mp hb' with rfl | hb's
    · exact ha1
    · exact ha2 b' hb's

private lemma contDiffAt_two_twiceDiffAt {ι : Type*} [Fintype ι]
    {f : EuclideanSpace ℝ ι → ℝ} {θ : EuclideanSpace ℝ ι} (hf : ContDiffAt ℝ 2 f θ) :
    (∀ᶠ θ' in 𝓝 θ, DifferentiableAt ℝ f θ') ∧ DifferentiableAt ℝ (fderiv ℝ f) θ := by
  have hf2 : ContDiffAt ℝ ((1 : ℕ) + 1 : ℕ) f θ := hf
  obtain ⟨df, ⟨u, hu_mem, hu⟩, hdf_c1⟩ := (contDiffAt_succ_iff_hasFDerivAt (n := 1)).mp hf2
  have hev : ∀ᶠ θ' in 𝓝 θ, HasFDerivAt f (df θ') θ' := Filter.eventually_of_mem hu_mem hu
  refine ⟨hev.mono fun _ h ↦ h.differentiableAt, ?_⟩
  exact (hdf_c1.differentiableAt one_ne_zero).congr_of_eventuallyEq (hev.mono fun _ h ↦ h.fderiv)

private lemma tendsto_finset_sum_zero {α β : Type*} {l : Filter α} (s : Finset β)
    (f : β → α → ℝ) (h : ∀ b ∈ s, Tendsto (f b) l (𝓝 0)) :
    Tendsto (fun a ↦ ∑ b ∈ s, f b a) l (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert b s hbs ih =>
    rw [Finset.forall_mem_insert] at h
    have hsum : (fun a ↦ ∑ b' ∈ insert b s, f b' a) = fun a ↦ f b a + ∑ b' ∈ s, f b' a :=
      funext fun _ ↦ Finset.sum_insert hbs
    rw [hsum, show (0 : ℝ) = 0 + 0 from (add_zero 0).symm]
    exact h.1.add (ih h.2)

private lemma fderiv_apply_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : EuclideanSpace ℝ ι →L[ℝ] ℝ) (x : EuclideanSpace ℝ ι) :
    L x = ∑ i : ι, x i * L (EuclideanSpace.single i 1) := by
  have hx : x = ∑ i : ι, x i • EuclideanSpace.single i (1 : ℝ) := by ext i; simp [Pi.single_apply]
  conv_lhs => rw [hx]
  simp only [map_sum, map_smul, smul_eq_mul]

/-! ### Empirical cross-entropy Hessian norm bound and collapse -/

/-- Empirical average Hessian operator norm bound over `N` samples (`N = Fintype.card ιData`):
`‖∇²L(θ)‖ ≤ (2 / N) * ∑ i, (1 - p_{i, c_i}(θ)) * (‖J_i(θ)‖² + B₂)` where
`p_i(θ) = Finset.univ.softmax (z i θ)`. -/
theorem l2_opNorm_hessianMatrix_empiricalCrossEntropy_le
    {ι K ιData : Type*} [Fintype ι] [DecidableEq ι] [Fintype K] [Nonempty K]
    [Fintype ιData] (z : ιData → EuclideanSpace ℝ ι → K → ℝ) (c : ιData → K)
    (θ : EuclideanSpace ℝ ι)
    (hz₁ : ∀ i : ιData, ∀ k : K, ∀ᶠ θ' in 𝓝 θ, DifferentiableAt ℝ (fun θ'' ↦ z i θ'' k) θ')
    (hz₂ : ∀ i : ιData, ∀ k : K, DifferentiableAt ℝ (fderiv ℝ (fun θ'' ↦ z i θ'' k)) θ)
    {B₂ : ℝ} (hB₂ : ∀ i : ιData, ∀ k : K, ‖hessianMatrix (fun θ' ↦ z i θ' k) θ‖ ≤ B₂) :
    ‖hessianMatrix (empiricalCrossEntropy z c) θ‖ ≤
      (2 / (Fintype.card ιData : ℝ)) *
        ∑ i : ιData,
          (1 - Finset.univ.softmax (z i θ) (c i)) * (‖jacobianMatrix (z i) θ‖ ^ 2 + B₂) := by
  classical
  have hce : ∀ i : ιData,
      (∀ᶠ θ' in 𝓝 θ, DifferentiableAt ℝ (crossEntropySample (z i) (c i)) θ') ∧
      DifferentiableAt ℝ (fderiv ℝ (crossEntropySample (z i) (c i))) θ :=
    fun i ↦ differentiableAt_fderiv_crossEntropySample (z i) (c i) θ (hz₁ i) (hz₂ i)
  have hsum_d1 : ∀ᶠ θ' in 𝓝 θ,
      DifferentiableAt ℝ (fun θ'' ↦ ∑ i : ιData, crossEntropySample (z i) (c i) θ'') θ' := by
    have hall := eventually_all_finset Finset.univ
      (fun i θ' ↦ DifferentiableAt ℝ (crossEntropySample (z i) (c i)) θ') fun i _ ↦ (hce i).1
    filter_upwards [hall] with θ' hθ'
    exact (HasFDerivAt.fun_sum fun i hi ↦ (hθ' i hi).hasFDerivAt).differentiableAt
  have hsum_d2 :
      DifferentiableAt ℝ
        (fderiv ℝ (fun θ'' ↦ ∑ i : ιData, crossEntropySample (z i) (c i) θ'')) θ := by
    have hall := eventually_all_finset Finset.univ
      (fun i θ' ↦ DifferentiableAt ℝ (crossEntropySample (z i) (c i)) θ') fun i _ ↦ (hce i).1
    have hev : fderiv ℝ (fun θ'' ↦ ∑ i : ιData, crossEntropySample (z i) (c i) θ'') =ᶠ[𝓝 θ]
        fun θ' ↦ ∑ i : ιData, fderiv ℝ (crossEntropySample (z i) (c i)) θ' := by
      filter_upwards [hall] with θ' hθ'
      exact (HasFDerivAt.fun_sum fun i hi ↦ (hθ' i hi).hasFDerivAt).fderiv
    have hd :=
      (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ (hce i).2.hasFDerivAt).differentiableAt
    exact hd.congr_of_eventuallyEq hev
  rw [funext fun θ' ↦ empiricalCrossEntropy_def z c θ', hessianMatrix_smul _ _ θ hsum_d1 hsum_d2,
    hessianMatrix_sum Finset.univ _ θ (fun i _ ↦ (hce i).1) (fun i _ ↦ (hce i).2),
    norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  calc (Fintype.card ιData : ℝ)⁻¹ * ‖∑ i : ιData, hessianMatrix (crossEntropySample (z i) (c i)) θ‖
      ≤ (Fintype.card ιData : ℝ)⁻¹ *
          ∑ i : ιData, ‖hessianMatrix (crossEntropySample (z i) (c i)) θ‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ ≤ (Fintype.card ιData : ℝ)⁻¹ *
          ∑ i : ιData, 2 * (1 - Finset.univ.softmax (z i θ) (c i)) *
            (‖jacobianMatrix (z i) θ‖ ^ 2 + B₂) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
          l2_opNorm_hessianMatrix_crossEntropySample_le (z i) (c i) θ (hz₁ i) (hz₂ i) (hB₂ i))
          (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = (2 / (Fintype.card ιData : ℝ)) *
          ∑ i : ιData, (1 - Finset.univ.softmax (z i θ) (c i)) *
            (‖jacobianMatrix (z i) θ‖ ^ 2 + B₂) := by
        simp_rw [mul_assoc]; rw [← Finset.mul_sum]; ring

/-- On a finite nonempty class set `K`, full vector convergence of `Finset.univ.softmax (u t)` to
the canonical one-hot target `Pi.single c (1 : ℝ)` is equivalent to convergence of the target-class
probability `Finset.univ.softmax (u t) c` to `1`. -/
theorem tendsto_softmax_piSingle_iff
    {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K] (u : ℕ → K → ℝ) (c : K) :
    Tendsto (fun t ↦ Finset.univ.softmax (u t)) atTop (𝓝 (Pi.single c (1 : ℝ))) ↔
      Tendsto (fun t ↦ Finset.univ.softmax (u t) c) atTop (𝓝 1) := by
  rw [tendsto_pi_nhds]
  refine ⟨fun h ↦ by simpa using h c, fun hc k ↦ ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hbound : ∀ t : ℕ,
      ‖Finset.univ.softmax (u t) k - (Pi.single c (1 : ℝ) : K → ℝ) k‖ ≤
        2 * (1 - Finset.univ.softmax (u t) c) := fun t ↦ by
    rw [Real.norm_eq_abs,
      ← l1_sub_piSingle_eq (Finset.univ.softmax (u t))
        (Finset.softmax_nonneg Finset.univ (u t))
        (Finset.sum_softmax Finset.univ_nonempty (u t)) c]
    exact Finset.single_le_sum
      (f := fun j ↦ |Finset.univ.softmax (u t) j - (Pi.single c (1 : ℝ) : K → ℝ) j|)
      (fun j _ ↦ abs_nonneg _) (Finset.mem_univ k)
  have htend : Tendsto (fun t ↦ 2 * (1 - Finset.univ.softmax (u t) c)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hc)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend
    (fun _ ↦ norm_nonneg _) hbound

/-- **Hessian Collapse for Confident Cross-Entropy**:
on a finite dataset of `N` samples with target classes `c_i`, along any parameter sequence `θ_t`
where each logit `z_{i, k}` is differentiable near `θ_t` and twice Fréchet differentiable at `θ_t`,
every sample's predicted target probability `Finset.univ.softmax (z i (θ t)) (c i)` converges to
`1`, and the logit Jacobians and Hessians remain uniformly bounded, the empirical loss Hessian
operator norm converges to `0`. -/
theorem hessian_collapse_tendsto_zero
    {ι K ιData : Type*} [Fintype ι] [DecidableEq ι] [Fintype K] [Nonempty K]
    [Fintype ιData] (z : ιData → EuclideanSpace ℝ ι → K → ℝ) (c : ιData → K)
    (θ : ℕ → EuclideanSpace ℝ ι)
    (hz₁ : ∀ t : ℕ, ∀ i : ιData, ∀ k : K,
      ∀ᶠ θ' in 𝓝 (θ t), DifferentiableAt ℝ (fun θ'' ↦ z i θ'' k) θ')
    (hz₂ : ∀ t : ℕ, ∀ i : ιData, ∀ k : K,
      DifferentiableAt ℝ (fderiv ℝ (fun θ'' ↦ z i θ'' k)) (θ t))
    (hprob : ∀ i : ιData, Tendsto (fun t ↦ Finset.univ.softmax (z i (θ t)) (c i)) atTop (𝓝 1))
    (B₁ B₂ : ℝ) (hB₁ : ∀ t : ℕ, ∀ i : ιData, ‖jacobianMatrix (z i) (θ t)‖ ≤ B₁)
    (hB₂ : ∀ t : ℕ, ∀ i : ιData, ∀ k : K, ‖hessianMatrix (fun θ' ↦ z i θ' k) (θ t)‖ ≤ B₂) :
    Tendsto (fun t ↦ ‖hessianMatrix (empiricalCrossEntropy z c) (θ t)‖) atTop (𝓝 0) := by
  classical
  by_cases hi : Nonempty ιData
  · obtain ⟨i₀⟩ := hi
    have _hB₁_nn : 0 ≤ B₁ := (norm_nonneg _).trans (hB₁ 0 i₀)
    have _hB₂_nn : 0 ≤ B₂ := (norm_nonneg _).trans (hB₂ 0 i₀ (Classical.arbitrary K))
    let upper : ℕ → ℝ := fun t ↦
      (2 / (Fintype.card ιData : ℝ)) * (B₁ ^ 2 + B₂) *
        ∑ i : ιData, (1 - Finset.univ.softmax (z i (θ t)) (c i))
    have hbound : ∀ t : ℕ, ‖hessianMatrix (empiricalCrossEntropy z c) (θ t)‖ ≤ upper t := fun t ↦ by
      have h1 := l2_opNorm_hessianMatrix_empiricalCrossEntropy_le z c (θ t) (hz₁ t) (hz₂ t) (hB₂ t)
      have hsum_le : ∑ i : ιData, (1 - Finset.univ.softmax (z i (θ t)) (c i)) *
            (‖jacobianMatrix (z i) (θ t)‖ ^ 2 + B₂) ≤
          ∑ i : ιData, (1 - Finset.univ.softmax (z i (θ t)) (c i)) * (B₁ ^ 2 + B₂) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hε : 0 ≤ 1 - Finset.univ.softmax (z i (θ t)) (c i) :=
          sub_nonneg.mpr (Finset.softmax_le_one (z i (θ t)) (Finset.mem_univ (c i)))
        have hsq : ‖jacobianMatrix (z i) (θ t)‖ ^ 2 ≤ B₁ ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg (jacobianMatrix (z i) (θ t))]) (hB₁ t i)
        exact mul_le_mul_of_nonneg_left (by linarith) hε
      calc ‖hessianMatrix (empiricalCrossEntropy z c) (θ t)‖
          ≤ (2 / (Fintype.card ιData : ℝ)) *
              ∑ i : ιData, (1 - Finset.univ.softmax (z i (θ t)) (c i)) *
                (‖jacobianMatrix (z i) (θ t)‖ ^ 2 + B₂) := h1
        _ ≤ (2 / (Fintype.card ιData : ℝ)) *
              ∑ i : ιData, (1 - Finset.univ.softmax (z i (θ t)) (c i)) * (B₁ ^ 2 + B₂) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = upper t := by dsimp [upper]; rw [← Finset.sum_mul]; ring
    have htend_upper : Tendsto upper atTop (𝓝 0) := by
      have hsum_tend := tendsto_finset_sum_zero Finset.univ
        (fun i t ↦ 1 - Finset.univ.softmax (z i (θ t)) (c i))
        fun i _ ↦ by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hprob i)
      simpa [upper] using
        (tendsto_const_nhds (x := (2 / (Fintype.card ιData : ℝ)) * (B₁ ^ 2 + B₂))).mul hsum_tend
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_upper
      (fun _ ↦ norm_nonneg _) hbound
  · have hemp : IsEmpty ιData := not_nonempty_iff.mp hi
    have hconst : (fun t ↦ ‖hessianMatrix (empiricalCrossEntropy z c) (θ t)‖) = fun _ ↦ 0 := by
      ext t
      have hf0 : empiricalCrossEntropy z c = fun _ ↦ 0 := by
        ext θ'; simp [empiricalCrossEntropy_def]
      have hhess0 : hessianMatrix (fun _ : EuclideanSpace ℝ ι ↦ (0 : ℝ)) (θ t) = 0 := by
        ext a b
        have hfd0 : fderiv ℝ (fun _ : EuclideanSpace ℝ ι ↦ (0 : ℝ)) = fun _ ↦ 0 := by ext; simp
        rw [hessianMatrix_apply, hfd0]; simp
      rw [hf0, hhess0, norm_zero]
    rw [hconst]
    exact tendsto_const_nhds

/-- **Hessian Collapse for Confident Cross-Entropy (Vector One-Hot Formulation)**:
on a finite dataset of `N` samples with one-hot targets `y_i = Pi.single (c i) (1 : ℝ)`, along any
parameter sequence `θ_t` such that `Finset.univ.softmax (z i (θ t)) → Pi.single (c i) (1 : ℝ)` for
every sample `i` while the logit Jacobians and Hessians remain uniformly bounded, the empirical
cross-entropy Hessian operator norm `‖∇²L(θ_t)‖` converges to `0`. -/
theorem hessian_collapse_of_tendsto_piSingle
    {ι K ιData : Type*} [Fintype ι] [DecidableEq ι] [Fintype K] [DecidableEq K] [Nonempty K]
    [Fintype ιData] (z : ιData → EuclideanSpace ℝ ι → K → ℝ) (c : ιData → K)
    (θ : ℕ → EuclideanSpace ℝ ι)
    (hz₁ : ∀ t : ℕ, ∀ i : ιData, ∀ k : K,
      ∀ᶠ θ' in 𝓝 (θ t), DifferentiableAt ℝ (fun θ'' ↦ z i θ'' k) θ')
    (hz₂ : ∀ t : ℕ, ∀ i : ιData, ∀ k : K,
      DifferentiableAt ℝ (fderiv ℝ (fun θ'' ↦ z i θ'' k)) (θ t))
    (hprob : ∀ i : ιData,
      Tendsto (fun t ↦ Finset.univ.softmax (z i (θ t))) atTop (𝓝 (Pi.single (c i) (1 : ℝ))))
    (B₁ B₂ : ℝ) (hB₁ : ∀ t : ℕ, ∀ i : ιData, ‖jacobianMatrix (z i) (θ t)‖ ≤ B₁)
    (hB₂ : ∀ t : ℕ, ∀ i : ιData, ∀ k : K, ‖hessianMatrix (fun θ' ↦ z i θ' k) (θ t)‖ ≤ B₂) :
    Tendsto (fun t ↦ ‖hessianMatrix (empiricalCrossEntropy z c) (θ t)‖) atTop (𝓝 0) :=
  hessian_collapse_tendsto_zero z c θ hz₁ hz₂
    (fun i ↦ (tendsto_softmax_piSingle_iff (fun t ↦ z i (θ t)) (c i)).mp (hprob i))
    B₁ B₂ hB₁ hB₂

/-- **Hessian Collapse for Globally Twice-Differentiable Logits**:
direct specialization of `hessian_collapse_of_tendsto_piSingle` to globally twice Fréchet
differentiable logits (`Differentiable ℝ (z_{i, k})` and `Differentiable ℝ (fderiv ℝ z_{i, k})`). -/
theorem hessian_collapse_of_twice_differentiable
    {ι K ιData : Type*} [Fintype ι] [DecidableEq ι] [Fintype K] [DecidableEq K] [Nonempty K]
    [Fintype ιData] (z : ιData → EuclideanSpace ℝ ι → K → ℝ) (c : ιData → K)
    (θ : ℕ → EuclideanSpace ℝ ι)
    (hz₁ : ∀ i : ιData, ∀ k : K, Differentiable ℝ (fun θ' ↦ z i θ' k))
    (hz₂ : ∀ i : ιData, ∀ k : K, Differentiable ℝ (fderiv ℝ (fun θ' ↦ z i θ' k)))
    (hprob : ∀ i : ιData,
      Tendsto (fun t ↦ Finset.univ.softmax (z i (θ t))) atTop (𝓝 (Pi.single (c i) (1 : ℝ))))
    (B₁ B₂ : ℝ) (hB₁ : ∀ t : ℕ, ∀ i : ιData, ‖jacobianMatrix (z i) (θ t)‖ ≤ B₁)
    (hB₂ : ∀ t : ℕ, ∀ i : ιData, ∀ k : K, ‖hessianMatrix (fun θ' ↦ z i θ' k) (θ t)‖ ≤ B₂) :
    Tendsto (fun t ↦ ‖hessianMatrix (empiricalCrossEntropy z c) (θ t)‖) atTop (𝓝 0) :=
  hessian_collapse_of_tendsto_piSingle z c θ
    (fun _ i k ↦ Eventually.of_forall fun θ' ↦ hz₁ i k θ')
    (fun t i k ↦ hz₂ i k (θ t)) hprob B₁ B₂ hB₁ hB₂

/-! ### Coordinate-wise binary cross-entropy (BCE) specialization -/

/-- Single-logit binary cross-entropy loss `log(1 + exp(u)) - y * u` for logit `u : ℝ` and target
`y : ℝ`. -/
noncomputable def binaryCrossEntropyLoss (y u : ℝ) : ℝ :=
  Real.log (1 + Real.exp u) - y * u

/-- Definitional unfolding of `Papers.arxiv_2609_18314.binaryCrossEntropyLoss`. -/
theorem binaryCrossEntropyLoss_def (y u : ℝ) :
    binaryCrossEntropyLoss y u = Real.log (1 + Real.exp u) - y * u := by rfl

/-- Empirical coordinate-wise binary cross-entropy loss
`L_BCE(θ) = (1 / |ιData|) ∑_i (log(1 + exp(z_i(θ))) - y_i z_i(θ))` indexed by sample--coordinate
pairs `i : ιData`. -/
noncomputable def empiricalBinaryCrossEntropy {ι ιData : Type*} [Fintype ιData]
    (z : ιData → EuclideanSpace ℝ ι → ℝ) (y : ιData → Bool) (θ : EuclideanSpace ℝ ι) : ℝ :=
  ((Fintype.card ιData : ℝ)⁻¹) *
    ∑ i : ιData, binaryCrossEntropyLoss (if y i then 1 else 0) (z i θ)

/-- Definitional unfolding of `Papers.arxiv_2609_18314.empiricalBinaryCrossEntropy`. -/
theorem empiricalBinaryCrossEntropy_def {ι ιData : Type*} [Fintype ιData]
    (z : ιData → EuclideanSpace ℝ ι → ℝ) (y : ιData → Bool) (θ : EuclideanSpace ℝ ι) :
    empiricalBinaryCrossEntropy z y θ =
      ((Fintype.card ιData : ℝ)⁻¹) *
        ∑ i : ιData, binaryCrossEntropyLoss (if y i then 1 else 0) (z i θ) := by rfl

private noncomputable def bceTwoClassLogits {ι : Type*} (z : EuclideanSpace ℝ ι → ℝ) :
    EuclideanSpace ℝ ι → Fin 2 → ℝ :=
  fun θ k ↦ if k = 1 then z θ else 0

private lemma bceTwoClass_softmax_one {ι : Type*}
    (z : EuclideanSpace ℝ ι → ℝ) (θ : EuclideanSpace ℝ ι) :
    Finset.univ.softmax (bceTwoClassLogits z θ) 1 = Real.sigmoid (z θ) := by
  rw [Finset.softmax_apply, Real.sigmoid_def, Fin.sum_univ_two]
  simp only [bceTwoClassLogits, Fin.reduceEq, ↓reduceIte, Real.exp_zero]
  have hexp_ne : Real.exp (z θ) ≠ 0 := Real.exp_ne_zero (z θ)
  rw [Real.exp_neg]; field_simp [hexp_ne]; ring

private lemma bceTwoClass_softmax_zero {ι : Type*}
    (z : EuclideanSpace ℝ ι → ℝ) (θ : EuclideanSpace ℝ ι) :
    Finset.univ.softmax (bceTwoClassLogits z θ) 0 = 1 - Real.sigmoid (z θ) := by
  have hsum := Finset.sum_softmax (Finset.univ_nonempty (α := Fin 2)) (bceTwoClassLogits z θ)
  rw [Fin.sum_univ_two, bceTwoClass_softmax_one] at hsum
  linarith

private lemma crossEntropySample_bceTwoClass_eq {ι : Type*}
    (z : EuclideanSpace ℝ ι → ℝ) (y : Bool) (θ : EuclideanSpace ℝ ι) :
    crossEntropySample (bceTwoClassLogits z) (if y then 1 else 0) θ =
      binaryCrossEntropyLoss (if y then 1 else 0) (z θ) := by
  rw [crossEntropySample_eq_log_sum_exp, binaryCrossEntropyLoss_def, Fin.sum_univ_two]
  cases y <;> simp [bceTwoClassLogits]

/-- **Hessian Collapse for Confident Coordinate-Wise Binary Cross-Entropy**:
reducing each binary logit `(z_i, y_i)` to a two-class softmax cross-entropy on `Fin 2`, if every
sigmoid prediction `Real.sigmoid (z_i(θ_t))` converges to its binary target `y_i ∈ {0, 1}` while
the logit gradients and Hessians remain uniformly bounded, then `‖∇²L_BCE(θ_t)‖ → 0`. -/
theorem bce_hessian_collapse_tendsto_zero
    {ι ιData : Type*} [Fintype ι] [DecidableEq ι] [Fintype ιData]
    (z : ιData → EuclideanSpace ℝ ι → ℝ) (y : ιData → Bool) (θ : ℕ → EuclideanSpace ℝ ι)
    (hz₁ : ∀ t : ℕ, ∀ i : ιData, ∀ᶠ θ' in 𝓝 (θ t), DifferentiableAt ℝ (z i) θ')
    (hz₂ : ∀ t : ℕ, ∀ i : ιData, DifferentiableAt ℝ (fderiv ℝ (z i)) (θ t))
    (hprob : ∀ i : ιData,
      Tendsto (fun t ↦ Real.sigmoid (z i (θ t))) atTop (𝓝 (if y i then (1 : ℝ) else 0)))
    (B₁ B₂ : ℝ)
    (hB₁ : ∀ t : ℕ, ∀ i : ιData, ‖fderiv ℝ (z i) (θ t)‖ ≤ B₁)
    (hB₂ : ∀ t : ℕ, ∀ i : ιData, ‖hessianMatrix (z i) (θ t)‖ ≤ B₂) :
    Tendsto (fun t ↦ ‖hessianMatrix (empiricalBinaryCrossEntropy z y) (θ t)‖) atTop (𝓝 0) := by
  let z2 : ιData → EuclideanSpace ℝ ι → Fin 2 → ℝ := fun i ↦ bceTwoClassLogits (z i)
  let c2 : ιData → Fin 2 := fun i ↦ if y i then 1 else 0
  have hemp_eq : empiricalBinaryCrossEntropy z y = empiricalCrossEntropy z2 c2 := by
    ext θ'; rw [empiricalBinaryCrossEntropy_def, empiricalCrossEntropy_def]
    exact congrArg (_ * ·)
      (Finset.sum_congr rfl fun i _ ↦ (crossEntropySample_bceTwoClass_eq (z i) (y i) θ').symm)
  rw [hemp_eq]
  have hz2₁ : ∀ t : ℕ, ∀ i : ιData, ∀ k : Fin 2,
      ∀ᶠ θ' in 𝓝 (θ t), DifferentiableAt ℝ (fun θ'' ↦ z2 i θ'' k) θ' := by
    intro t i k; rcases k with ⟨_ | _ | k, hk⟩
    · exact Eventually.of_forall fun _ ↦ by simp [z2, bceTwoClassLogits]
    · simpa [z2, bceTwoClassLogits] using hz₁ t i
    · omega
  have hz2₂ : ∀ t : ℕ, ∀ i : ιData, ∀ k : Fin 2,
      DifferentiableAt ℝ (fderiv ℝ (fun θ'' ↦ z2 i θ'' k)) (θ t) := by
    intro t i k; rcases k with ⟨_ | _ | k, hk⟩
    · have h0 : fderiv ℝ (fun θ'' : EuclideanSpace ℝ ι ↦ z2 i θ'' ⟨0, hk⟩) = fun _ ↦ 0 := by
        ext; simp [z2, bceTwoClassLogits]
      rw [h0]
      exact differentiableAt_const 0
    · simpa [z2, bceTwoClassLogits] using hz₂ t i
    · omega
  have hprob2 : ∀ i : ιData,
      Tendsto (fun t ↦ Finset.univ.softmax (z2 i (θ t)) (c2 i)) atTop (𝓝 1) := fun i ↦ by
    cases hy : y i
    · have hp := hprob i; simp only [hy, Bool.false_eq_true, ↓reduceIte] at hp
      rw [show c2 i = 0 by simp [c2, hy]]; simp_rw [z2, bceTwoClass_softmax_zero]
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hp
    · have hp := hprob i; simp only [hy, ↓reduceIte] at hp
      rw [show c2 i = 1 by simp [c2, hy]]; simp_rw [z2, bceTwoClass_softmax_one]; exact hp
  have hB₁' : ∀ t : ℕ, ∀ i : ιData, ‖jacobianMatrix (z2 i) (θ t)‖ ≤ B₁ := fun t i ↦ by
    let J := jacobianMatrix (z2 i) (θ t)
    have hnorm_eq : ‖J‖ ^ 2 = ‖Jᵀ * J‖ := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, sq] using
        (Matrix.l2_opNorm_conjTranspose_mul_self J).symm
    have hB₁_nn : 0 ≤ B₁ := (norm_nonneg _).trans (hB₁ t i)
    refine (sq_le_sq₀ (norm_nonneg J) hB₁_nn).mp ?_
    let M : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
      (Matrix.toEuclideanLin (Jᵀ * J)).toContinuousLinearMap
    rw [hnorm_eq, Matrix.l2_opNorm_def]
    refine M.opNorm_le_bound (sq_nonneg B₁) fun v ↦ ?_
    by_cases hv0 : M v = 0
    · rw [hv0, norm_zero]; exact mul_nonneg (sq_nonneg B₁) (norm_nonneg v)
    · have hquad_eq : ∀ x y : EuclideanSpace ℝ ι,
          ⟪x, M y⟫ = (fderiv ℝ (z i) (θ t)) x * (fderiv ℝ (z i) (θ t)) y := fun x y ↦ by
        have hM_clm : M y = Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (Jᵀ * J) y := rfl
        rw [hM_clm, Matrix.inner_toEuclideanCLM]
        have hderiv0 : ∀ e : EuclideanSpace ℝ ι,
            (fderiv ℝ (fun θ' ↦ z2 i θ' 0) (θ t)) e = 0 := fun e ↦ by
          change (fderiv ℝ (Function.const (EuclideanSpace ℝ ι) (0 : ℝ)) (θ t)) e = 0
          rw [fderiv_const]; rfl
        have hderiv1 : ∀ e : EuclideanSpace ℝ ι,
            (fderiv ℝ (fun θ' ↦ z2 i θ' 1) (θ t)) e = (fderiv ℝ (z i) (θ t)) e := fun _ ↦ rfl
        simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
          Fin.sum_univ_two, Fin.isValue, J, jacobianMatrix_apply, hderiv0, hderiv1, zero_mul,
          zero_add]
        rw [fderiv_apply_eq_sum (fderiv ℝ (z i) (θ t)) x,
          fderiv_apply_eq_sum (fderiv ℝ (z i) (θ t)) y, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ ↦ by ring
      set w := M v
      have hw_f : |(fderiv ℝ (z i) (θ t)) w| ≤ B₁ * ‖w‖ :=
        ((fderiv ℝ (z i) (θ t)).le_opNorm w).trans
          (mul_le_mul_of_nonneg_right (hB₁ t i) (norm_nonneg w))
      have hv_f : |(fderiv ℝ (z i) (θ t)) v| ≤ B₁ * ‖v‖ :=
        ((fderiv ℝ (z i) (θ t)).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right (hB₁ t i) (norm_nonneg v))
      have hstep : ‖w‖ ^ 2 ≤ (B₁ ^ 2 * ‖v‖) * ‖w‖ := by
        calc ‖w‖ ^ 2 = ⟪w, M v⟫ := (real_inner_self_eq_norm_sq w).symm
          _ = (fderiv ℝ (z i) (θ t)) w * (fderiv ℝ (z i) (θ t)) v := hquad_eq w v
          _ ≤ |(fderiv ℝ (z i) (θ t)) w| * |(fderiv ℝ (z i) (θ t)) v| := by
              rw [← abs_mul]; exact le_abs_self _
          _ ≤ (B₁ * ‖w‖) * (B₁ * ‖v‖) :=
              mul_le_mul hw_f hv_f (abs_nonneg _) (mul_nonneg hB₁_nn (norm_nonneg w))
          _ = (B₁ ^ 2 * ‖v‖) * ‖w‖ := by ring
      exact le_of_mul_le_mul_right (by simpa only [sq] using hstep) (norm_pos_iff.mpr hv0)
  have hB₂' : ∀ t : ℕ, ∀ i : ιData, ∀ k : Fin 2,
      ‖hessianMatrix (fun θ' ↦ z2 i θ' k) (θ t)‖ ≤ B₂ := by
    intro t i k; rcases k with ⟨_ | _ | k, hk⟩
    · have h0 : hessianMatrix (fun θ' ↦ z2 i θ' ⟨0, hk⟩) (θ t) = 0 := by
        ext a b; simp [z2, bceTwoClassLogits]
      rw [h0, norm_zero]; exact (norm_nonneg _).trans (hB₂ t i)
    · simpa [z2, bceTwoClassLogits] using hB₂ t i
    · omega
  exact hessian_collapse_tendsto_zero z2 c2 θ hz2₁ hz2₂ hprob2 B₁ B₂ hB₁' hB₂'

/-! ### Concrete collapse and imperfect-confidence sharpness witnesses -/

/-- **Concrete Hessian-Collapse Witness**:
along the diverging linear-logit trajectory `θ_t = (t)` (`ι = Fin 1`, `ιData = Unit`,
`z () θ = θ 0`, `y () = true`), all differentiability and derivative bounds of
`bce_hessian_collapse_tendsto_zero` hold with `B₁ = 1`, `B₂ = 0`, `Real.sigmoid (t) → 1`, and the
empirical BCE Hessian norm converges to `0`. -/
theorem witness_hessian_collapse_linear :
    let z : Unit → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ θ ↦ θ 0
    let y : Unit → Bool := fun _ ↦ true
    let θ : ℕ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ (t : ℝ))
    Tendsto (fun t ↦ ‖hessianMatrix (empiricalBinaryCrossEntropy z y) (θ t)‖) atTop (𝓝 0) := by
  intro z y θ
  let proj : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0
  have hz_eq : z () = proj := rfl
  have hz_c2 : ∀ t : ℕ, ContDiffAt ℝ 2 (z ()) (θ t) := fun _ ↦ by
    rw [hz_eq]; exact proj.contDiff.contDiffAt
  refine bce_hessian_collapse_tendsto_zero z y θ
    (fun t _ ↦ (contDiffAt_two_twiceDiffAt (hz_c2 t)).1)
    (fun t _ ↦ (contDiffAt_two_twiceDiffAt (hz_c2 t)).2)
    (fun _ ↦ ?_)
    1 0
    (fun _ _ ↦ by
      rw [hz_eq, proj.fderiv]
      refine proj.opNorm_le_bound zero_le_one fun v ↦ ?_
      rw [one_mul, Real.norm_eq_abs]; simpa [proj] using PiLp.norm_apply_le v 0)
    (fun t _ ↦ by
      have h0 : hessianMatrix (z ()) (θ t) = 0 := by
        ext a b
        have hfd : fderiv ℝ (z ()) = fun _ ↦ proj := by
          ext θ' x; rw [hz_eq, proj.fderiv]
        rw [hessianMatrix_apply, hfd]; simp
      rw [h0, norm_zero])
  simp only [y, ↓reduceIte]
  exact Real.tendsto_sigmoid_atTop.comp tendsto_natCast_atTop_atTop

private lemma fderiv_cos_coord1 (θ' : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (x 1)) θ' =
      (-Real.sin (θ' 1)) • PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1 := by
  let proj1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hcomp : (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (x 1)) = Real.cos ∘ proj1 := rfl
  rw [hcomp]
  exact ((Real.hasDerivAt_cos (θ' 1)).comp_hasFDerivAt θ' proj1.hasFDerivAt).fderiv

private lemma hessianMatrix_cos_coord1_at_zero (t : ℕ) :
    hessianMatrix (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (x 1))
      (WithLp.toLp 2 ![(t : ℝ), 0]) = Matrix.diagonal ![(0 : ℝ), -1] := by
  let proj1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
  let θ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(t : ℝ), 0]
  have hfd : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (y 1)) =
      fun x ↦ (-Real.sin (x 1)) • proj1 := funext fderiv_cos_coord1
  have hsin_comp :
      HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (x 1))
        (Real.cos (θ₀ 1) • proj1) θ₀ := by
    have hc : (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (x 1)) = Real.sin ∘ proj1 := rfl
    rw [hc]
    exact (Real.hasDerivAt_sin (θ₀ 1)).comp_hasFDerivAt θ₀ proj1.hasFDerivAt
  have hd2 : fderiv ℝ (fun x ↦ (-Real.sin (x 1)) • proj1) θ₀ =
      (-(Real.cos (θ₀ 1) • proj1)).smulRight proj1 :=
    (hsin_comp.neg.smul_const proj1).fderiv
  ext a b
  rw [hessianMatrix_apply, hfd, hd2]
  fin_cases a <;> fin_cases b <;> simp [proj1, θ₀]

/-- **Multi-Sample Multi-Class Nonlinear-Logit Hessian-Collapse Witness**:
on a `2`-sample (`ιData = Fin 2`), `3`-class (`K = Fin 3`), `2`-parameter (`ι = Fin 2`)
cross-entropy problem with distinct target classes `c = ![1, 2]` and nonlinear logit map
`z i θ k = (if k = c i then θ 0 else 0) + (if k = 0 then Real.cos (θ 1) else 0)` along
`θ_t = WithLp.toLp 2 ![t, 0]`, the second-order logit Hessian `∇²z_{0,0}(θ_t)` is nonzero at
every step `t` (so the GGN remainder `R_i` is genuinely nontrivial), yet
`Finset.univ.softmax (z i (θ_t))` converges to `Pi.single (c i) (1 : ℝ)` and `‖∇²L(θ_t)‖ → 0`
via `hessian_collapse_of_twice_differentiable`. -/
theorem witness_hessian_collapse_nonlinear_multiclass :
    let c : Fin 2 → Fin 3 := ![1, 2]
    let z : Fin 2 → EuclideanSpace ℝ (Fin 2) → Fin 3 → ℝ :=
      fun i θ k ↦ (if k = c i then θ 0 else 0) + (if k = 0 then Real.cos (θ 1) else 0)
    let θ : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![(t : ℝ), 0]
    (∀ t : ℕ, hessianMatrix (fun θ' ↦ z 0 θ' 0) (θ t) ≠ 0) ∧
      Tendsto (fun t ↦ ‖hessianMatrix (empiricalCrossEntropy z c) (θ t)‖) atTop (𝓝 0) := by
  intro c z θ
  let proj0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  let proj1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hz0_eq : ∀ i : Fin 2, (fun θ' : EuclideanSpace ℝ (Fin 2) ↦ z i θ' 0) =
      fun θ' ↦ Real.cos (θ' 1) := by
    intro i; ext θ'; fin_cases i <;> simp [z, c]
  have hz_c2 : ∀ (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) (k : Fin 3),
      ContDiffAt ℝ 2 (fun θ' ↦ z i θ' k) x := by
    intro x i k
    have hc0 : ContDiffAt ℝ 2 (fun θ' : EuclideanSpace ℝ (Fin 2) ↦
        if k = c i then θ' 0 else 0) x := by
      by_cases hk : k = c i
      · have hf0 : (fun θ' : EuclideanSpace ℝ (Fin 2) ↦ if k = c i then θ' 0 else 0) = proj0 := by
          ext θ'; simp [hk, proj0]
        rw [hf0]; exact proj0.contDiff.contDiffAt
      · have hf0 : (fun θ' : EuclideanSpace ℝ (Fin 2) ↦ if k = c i then θ' 0 else 0) =
            fun _ ↦ 0 := by ext θ'; simp [hk]
        rw [hf0]; exact contDiffAt_const
    have hc1 : ContDiffAt ℝ 2 (fun θ' : EuclideanSpace ℝ (Fin 2) ↦
        if k = 0 then Real.cos (θ' 1) else 0) x := by
      by_cases hk0 : k = 0
      · have hf1 : (fun θ' : EuclideanSpace ℝ (Fin 2) ↦ if k = 0 then Real.cos (θ' 1) else 0) =
            Real.cos ∘ proj1 := by ext θ'; simp [hk0, proj1]
        rw [hf1]; exact Real.contDiff_cos.contDiffAt.comp x proj1.contDiff.contDiffAt
      · have hf1 : (fun θ' : EuclideanSpace ℝ (Fin 2) ↦ if k = 0 then Real.cos (θ' 1) else 0) =
            fun _ ↦ 0 := by ext θ'; simp [hk0]
        rw [hf1]; exact contDiffAt_const
    exact hc0.add hc1
  refine ⟨fun t h0 ↦ ?_, ?_⟩
  · rw [hz0_eq 0, hessianMatrix_cos_coord1_at_zero t] at h0
    have h11 := congr_fun (congr_fun h0 1) 1
    simp at h11
  · refine hessian_collapse_of_twice_differentiable z c θ
      (fun i k x ↦ (contDiffAt_two_twiceDiffAt (hz_c2 x i k)).1.self_of_nhds)
      (fun i k x ↦ (contDiffAt_two_twiceDiffAt (hz_c2 x i k)).2) ?_ 1 1 ?_ ?_
    · intro i
      rw [tendsto_softmax_piSingle_iff]
      have hsoft_eq : (fun t : ℕ ↦ Finset.univ.softmax (z i (θ t)) (c i)) =
          fun t : ℕ ↦ (1 + (Real.exp 1 + 1) * Real.exp (-(t : ℝ)))⁻¹ := by
        ext t
        have hexp_ne : Real.exp (t : ℝ) ≠ 0 := Real.exp_ne_zero _
        rcases i with ⟨_ | _ | i, hi⟩
        · have hc0 : c ⟨0, hi⟩ = 1 := rfl
          have hz00 : z ⟨0, hi⟩ (θ t) 0 = 1 := by simp [z, c, θ]
          have hz01 : z ⟨0, hi⟩ (θ t) 1 = (t : ℝ) := by simp [z, c, θ]
          have hz02 : z ⟨0, hi⟩ (θ t) 2 = 0 := by simp [z, c]
          rw [hc0, Finset.softmax_apply, Fin.sum_univ_three, hz00, hz01, hz02, Real.exp_zero,
            Real.exp_neg]
          field_simp [hexp_ne]
          ring
        · have hc1 : c ⟨1, hi⟩ = 2 := rfl
          have hz10 : z ⟨1, hi⟩ (θ t) 0 = 1 := by simp [z, c, θ]
          have hz11 : z ⟨1, hi⟩ (θ t) 1 = 0 := by simp [z, c]
          have hz12 : z ⟨1, hi⟩ (θ t) 2 = (t : ℝ) := by simp [z, c, θ]
          rw [hc1, Finset.softmax_apply, Fin.sum_univ_three, hz10, hz11, hz12, Real.exp_zero,
            Real.exp_neg]
          field_simp [hexp_ne]
          ring
        · omega
      rw [hsoft_eq]
      have hexp0 : Tendsto (fun t : ℕ ↦ Real.exp (-(t : ℝ))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
      have hden :
          Tendsto (fun t : ℕ ↦ 1 + (Real.exp 1 + 1) * Real.exp (-(t : ℝ))) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_const_nhds (x := Real.exp 1 + 1)).mul hexp0)
      simpa using hden.inv₀ one_ne_zero
    · intro t i
      refine (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      have hnorm_eq : ‖jacobianMatrix (z i) (θ t)‖ ^ 2 =
          ‖(jacobianMatrix (z i) (θ t))ᵀ * jacobianMatrix (z i) (θ t)‖ := by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, sq] using
          (Matrix.l2_opNorm_conjTranspose_mul_self (jacobianMatrix (z i) (θ t))).symm
      have hj0 : ∀ a : Fin 2, jacobianMatrix (z i) (θ t) 0 a = 0 := fun a ↦ by
        simp only [jacobianMatrix_apply, hz0_eq i, fderiv_cos_coord1]
        simp [θ]
      have hJTJ : (jacobianMatrix (z i) (θ t))ᵀ * jacobianMatrix (z i) (θ t) =
          Matrix.diagonal ![(1 : ℝ), 0] := by
        ext a b
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, hj0, zero_mul,
          zero_add]
        rcases i with ⟨_ | _ | i, hi⟩
        · have hz01 : (fun θ' ↦ z ⟨0, hi⟩ θ' 1) = proj0 := by ext θ'; simp [z, c, proj0]
          have hz02 : (fun θ' ↦ z ⟨0, hi⟩ θ' 2) = fun _ ↦ 0 := by ext θ'; simp [z, c]
          simp only [jacobianMatrix_apply, hz01, hz02, proj0.fderiv]
          fin_cases a <;> fin_cases b <;> simp [proj0]
        · have hz11 : (fun θ' ↦ z ⟨1, hi⟩ θ' 1) = fun _ ↦ 0 := by ext θ'; simp [z, c]
          have hz12 : (fun θ' ↦ z ⟨1, hi⟩ θ' 2) = proj0 := by ext θ'; simp [z, c, proj0]
          simp only [jacobianMatrix_apply, hz11, hz12, proj0.fderiv]
          fin_cases a <;> fin_cases b <;> simp [proj0]
        · omega
      rw [one_pow, hnorm_eq, hJTJ, Matrix.l2_opNorm_diagonal]
      exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun a ↦ by fin_cases a <;> norm_num
    · intro t i k
      by_cases hk0 : k = 0
      · subst hk0
        rw [hz0_eq i, hessianMatrix_cos_coord1_at_zero t, Matrix.l2_opNorm_diagonal]
        exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun a ↦ by fin_cases a <;> norm_num
      · by_cases hkc : k = c i
        · subst hkc
          have hzc : (fun θ' ↦ z i θ' (c i)) = proj0 := by ext θ'; simp [z, hk0, proj0]
          have h0 : hessianMatrix (fun θ' ↦ z i θ' (c i)) (θ t) = 0 := by
            ext a b
            have hfd : fderiv ℝ (fun θ'' ↦ z i θ'' (c i)) = fun _ ↦ proj0 := by
              ext θ' x; rw [hzc, proj0.fderiv]
            rw [hessianMatrix_apply, hfd]; simp
          rw [h0, norm_zero]; exact zero_le_one
        · have hz_zero : (fun θ' ↦ z i θ' k) = fun _ ↦ 0 := by ext θ'; simp [z, hkc, hk0]
          have h0 : hessianMatrix (fun θ' ↦ z i θ' k) (θ t) = 0 := by
            ext a b; rw [hz_zero, hessianMatrix_apply]; simp
          rw [h0, norm_zero]; exact zero_le_one

/-- **Non-Collapse Witness for Imperfect Confidence**:
for a one-parameter linear logit pair `z(θ) = (0, θ)` (`K = Fin 2`, `ι = Fin 1`) at `θ = 0`, the
predicted target probability is `p_1 = 1 / 2 < 1` (`ε = 1 / 2`), the covariance matrix `C(p)` has
exact spectral norm `1 / 2`, and the cross-entropy Hessian satisfies `‖∇²ℓ(0)‖ = 1 / 4 > 0`. -/
theorem witness_hessian_noncollapse_when_imperfect :
    let z : EuclideanSpace ℝ (Fin 1) → Fin 2 → ℝ := fun θ k ↦ if k = 1 then θ 0 else 0
    let p := Finset.univ.softmax (z 0)
    p 1 = 1 / 2 ∧
      ‖softmaxCovariance p‖ = 1 / 2 ∧
      ‖hessianMatrix (crossEntropySample z 1) 0‖ = 1 / 4 := by
  intro z p
  have hp1 : p 1 = 1 / 2 := by
    simp only [p, Finset.softmax_apply, Fin.sum_univ_two, z, Fin.isValue, Fin.reduceEq,
      ↓reduceIte, PiLp.zero_apply, Real.exp_zero]; norm_num
  have hp0 : p 0 = 1 / 2 := by
    simp only [p, Finset.softmax_apply, Fin.sum_univ_two, z, Fin.isValue, Fin.reduceEq,
      ↓reduceIte, PiLp.zero_apply, Real.exp_zero]; norm_num
  have hC_norm : ‖softmaxCovariance p‖ = 1 / 2 := by
    have hidem : (softmaxCovariance p)ᵀ * softmaxCovariance p =
        (1 / 2 : ℝ) • softmaxCovariance p := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, softmaxCovariance_apply,
          hp0, hp1] <;> norm_num
    have hsq : ‖softmaxCovariance p‖ * ‖softmaxCovariance p‖ =
        (1 / 2 : ℝ) * ‖softmaxCovariance p‖ := by
      have h1 : ‖(softmaxCovariance p)ᵀ * softmaxCovariance p‖ =
          ‖softmaxCovariance p‖ * ‖softmaxCovariance p‖ := by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
          Matrix.l2_opNorm_conjTranspose_mul_self (softmaxCovariance p)
      rw [← h1, hidem, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    have hne : ‖softmaxCovariance p‖ ≠ 0 := fun h0 ↦ by
      have hM0 : softmaxCovariance p = 0 := norm_eq_zero.mp h0
      have h00 := congr_fun (congr_fun hM0 0) 0
      simp [softmaxCovariance_apply, hp0] at h00; norm_num at h00
    exact mul_right_cancel₀ hne hsq
  let proj : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0
  have hz_c2 : ∀ k : Fin 2, ContDiffAt ℝ 2 (fun θ' : EuclideanSpace ℝ (Fin 1) ↦ z θ' k) 0 := by
    intro k; rcases k with ⟨_ | _ | k, hk⟩
    · simpa [z] using contDiffAt_const
    · exact proj.contDiff.contDiffAt
    · omega
  have hhess : hessianMatrix (crossEntropySample z 1) 0 =
      Matrix.of fun _ _ : Fin 1 ↦ (1 / 4 : ℝ) := by
    rw [hessianMatrix_crossEntropySample_eq z 1 0
      (fun k ↦ (contDiffAt_two_twiceDiffAt (hz_c2 k)).1)
      (fun k ↦ (contDiffAt_two_twiceDiffAt (hz_c2 k)).2)]
    have h2 : ∀ k : Fin 2, hessianMatrix (fun θ' : EuclideanSpace ℝ (Fin 1) ↦ z θ' k) 0 = 0 := by
      intro k; ext a b; fin_cases a; fin_cases b
      rcases k with ⟨_ | _ | k, hk⟩
      · simp [z]
      · have hfd : fderiv ℝ (fun θ'' : EuclideanSpace ℝ (Fin 1) ↦ θ'' 0) =
            fun _ ↦ proj := funext fun _ ↦ proj.fderiv
        have hz1 : (fun θ' : EuclideanSpace ℝ (Fin 1) ↦ z θ' ⟨1, hk⟩) = fun θ' ↦ θ' 0 := rfl
        rw [hessianMatrix_apply, hz1, hfd]; simp
      · omega
    simp only [h2, smul_zero, Finset.sum_const_zero, add_zero, ggnMatrix_def]
    ext a b
    have hfin1 : ∀ x : Fin 1, x = 0 := fun x ↦ Fin.ext (by omega)
    rw [hfin1 a, hfin1 b]
    have hj0 : jacobianMatrix z 0 0 0 = 0 := by simp [z]
    have hj1 : jacobianMatrix z 0 1 0 = 1 := by
      rw [jacobianMatrix_apply]
      have hproj : (fun θ' : EuclideanSpace ℝ (Fin 1) ↦ z θ' 1) = proj := rfl
      rw [hproj, proj.fderiv]; simp [proj]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Fin.isValue,
      Matrix.of_apply]
    rw [hj0, hj1]
    change (0 * softmaxCovariance p 0 0 + 1 * softmaxCovariance p 1 0) * 0 +
      (0 * softmaxCovariance p 0 1 + 1 * softmaxCovariance p 1 1) * 1 = 1 / 4
    simp only [softmaxCovariance_apply, hp1]; norm_num
  have hhess_norm : ‖hessianMatrix (crossEntropySample z 1) 0‖ = 1 / 4 := by
    have hdiag : Matrix.of (fun _ _ : Fin 1 ↦ (1 / 4 : ℝ)) =
        Matrix.diagonal (fun _ : Fin 1 ↦ (1 / 4 : ℝ)) := by
      ext a b; fin_cases a; fin_cases b; simp
    rw [hhess, hdiag, Matrix.l2_opNorm_diagonal]; simp [Pi.norm_def]
  exact ⟨hp1, hC_norm, hhess_norm⟩

end Papers.arxiv_2609_18314
