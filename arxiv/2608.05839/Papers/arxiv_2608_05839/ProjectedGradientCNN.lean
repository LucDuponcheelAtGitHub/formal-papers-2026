module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alexander Auras, Martin Burger, Samira Kabri,
Michael Moeller, Michael Schopf-Kuester, "A neural operator view on U-Nets for inverse imaging
problems", arXiv:2608.05839 (v1, 2026-08-06), https://arxiv.org/abs/2608.05839v1. Original paper
copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Papers.arxiv_2608_05839.DiscreteConvolution

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Projected Gradient Descent and Equivalent Convolutional Network Steps (Subsection 5.1)

Formalization of Subsection 5.1 ("A toy example", `main.tex:645-665`, Eqs. (22)-(24)) of
`arXiv:2608.05839v1`, providing both the 1D formulation on `ℝ^n` (modeled canonically on
`ZMod n → ℝ` with explicit identification `zmod1DEquivFin : (ZMod n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)` and
`euclideanZMod1DEquivFin : EuclideanSpace ℝ (ZMod n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)`) and the
2D circular-grid generalization on `ZMod n × ZMod n → ℝ`:

## 1D Formulation on `ℝ^n` (`ZMod n → ℝ`, `main.tex:645-665`)
1. `zmod1DEquivFin`, `euclideanZMod1DEquivFin`, `zeroPadGrid1D`, `circPadGrid1D`,
   `discConvCirc1D`, `toZModGrid1D`, `ofZModGrid1D`, `convOpCirc1D`, general `ℓ²`-adjoint
   `convOpCircAdjoint1D`, and self-adjointness under `zeroPadGrid1D` even symmetry or odd `m`.
2. `lassoObjective1D` and directional derivative `hasDerivAt_lassoObjective1D_of_adjoint`.
3. `projNonneg1D` (`NeuralNetwork.relu`), variational characterization, and unique Euclidean
   distance minimization in `EuclideanSpace ℝ (ZMod n)`.
4. `deltaZero1D`, `circConvKernel1D`, `gKernel1D`, `hKernel1D`, `projGradStep1D` (Eq. (22)),
   `cnnNet1Step1D` (Eq. (23)), `cnnNet2Step1D` (Eq. (24)), and exact equivalences
   `projGradStep1D = cnnNet1Step1D` and `cnnNet1Step1D = cnnNet2Step1D`.
5. Non-degenerate `n = 5, m = 3` 1D witness (`gaussianKernel1D3`, `sparseImpulse1D`,
   `sparseTargetData1D`, `witness_projGradStep1D_nondegenerate`).

## 2D Circular-Grid Generalization (`ZMod n × ZMod n → ℝ`)
1. `convOpCirc`, general `ℓ²`-adjoint `convOpCircAdjoint`, and self-adjointness under
   `∀ j, zeroPadGrid m kTilde (-j) = zeroPadGrid m kTilde j` (even-`m` boundary & odd-`m`).
2. `lassoObjective` and directional derivative `hasDerivAt_lassoObjective_of_adjoint`.
3. `projNonneg` (`NeuralNetwork.relu`), variational characterization, and unique Euclidean
   distance minimization in `EuclideanSpace ℝ (ZMod n × ZMod n)`.
4. `deltaZero`, `circConvKernel`, `gKernel`, `hKernel`, `projGradStep`, `cnnNet1Step`,
   `cnnNet2Step`, and exact equivalences `projGradStep = cnnNet1Step` and
   `cnnNet1Step = cnnNet2Step`.
5. Non-degenerate `n = 5, m = 3` 2D witness with `gaussianKernel3x3`, `γ > 0`, and `τ > 0`.

## Formalization Notes
* Subsection 5.1 (`main.tex:645-665`) presents the projected-gradient-as-CNN toy example on 1D
  discretizations in `ℝ^n`, treating discrete convolution with a symmetric Gaussian kernel as
  self-adjoint. Sections 6–10 formalize this 1D setting on `ZMod n → ℝ` (explicitly identified
  with `ℝ^n` via `zmod1DEquivFin` and `euclideanZMod1DEquivFin`) using circular discrete convolution
  `convOpCirc1D` so that `convOpCirc1D` is exact `ℓ²`-self-adjoint for symmetric kernels and
  satisfies `convOpCirc1D n n (circConvKernel1D m n kTilde) = convOpCirc1D m n kTilde ∘
  convOpCirc1D m n kTilde`. Sections 1–5 also retain the 2D circular-grid generalization
  (`ZMod n × ZMod n → ℝ`).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2608_05839

/-! ### 1. Circular Convolution Operator, General Adjoint, and Self-Adjointness -/

section ConvolutionOperator

private theorem convOpCirc_map_add (m n : ℕ) [NeZero n] (kTilde : (ℤ × ℤ) → ℝ)
    (u v : ZMod n × ZMod n → ℝ) :
    toZModGrid n (discConvCirc m n kTilde (ofZModGrid n (u + v))) =
      toZModGrid n (discConvCirc m n kTilde (ofZModGrid n u)) +
        toZModGrid n (discConvCirc m n kTilde (ofZModGrid n v)) := by
  have h : ofZModGrid n (u + v) = ofZModGrid n u + ofZModGrid n v := by
    ext j; by_cases hj : j ∈ centeredBoxFinset n <;> simp [ofZModGrid_apply, hj]
  rw [h, discConvCirc_add_right]; ext p; simp [toZModGrid_apply]

private theorem convOpCirc_map_smul (m n : ℕ) [NeZero n] (kTilde : (ℤ × ℤ) → ℝ)
    (r : ℝ) (u : ZMod n × ZMod n → ℝ) :
    toZModGrid n (discConvCirc m n kTilde (ofZModGrid n (r • u))) =
      r • toZModGrid n (discConvCirc m n kTilde (ofZModGrid n u)) := by
  have h : ofZModGrid n (r • u) = r • ofZModGrid n u := by
    ext j; by_cases hj : j ∈ centeredBoxFinset n <;> simp [ofZModGrid_apply, hj]
  rw [h, discConvCirc_smul_right]; ext p; simp [toZModGrid_apply]

/-- Circular discrete convolution operator on `ZMod n × ZMod n → ℝ` induced by `kTilde`. -/
def convOpCirc (m n : ℕ) [NeZero n] (kTilde : (ℤ × ℤ) → ℝ) :
    (ZMod n × ZMod n → ℝ) →ₗ[ℝ] (ZMod n × ZMod n → ℝ) where
  toFun u := toZModGrid n (discConvCirc m n kTilde (ofZModGrid n u))
  map_add' := convOpCirc_map_add m n kTilde
  map_smul' := convOpCirc_map_smul m n kTilde
theorem convOpCirc_def (m n : ℕ) [NeZero n] (kTilde : (ℤ × ℤ) → ℝ) :
    (convOpCirc m n kTilde : (ZMod n × ZMod n → ℝ) → (ZMod n × ZMod n → ℝ)) =
      fun u ↦ toZModGrid n (discConvCirc m n kTilde (ofZModGrid n u)) := by rfl
@[simp, grind =] theorem convOpCirc_apply (m n : ℕ) [NeZero n] (kTilde : (ℤ × ℤ) → ℝ)
    (u : ZMod n × ZMod n → ℝ) :
    convOpCirc m n kTilde u = toZModGrid n (discConvCirc m n kTilde (ofZModGrid n u)) := by rfl

/-- Explicit torus-sum formula for `convOpCirc m n kTilde u p` for arbitrary `m, n`. -/
theorem convOpCirc_apply_eq_sum (m n : ℕ) [NeZero n] (kTilde : (ℤ × ℤ) → ℝ)
    (u : ZMod n × ZMod n → ℝ) (p : ZMod n × ZMod n) :
    convOpCirc m n kTilde u p =
      ∑ j ∈ centeredBoxFinset m, kTilde j * u (p - ((j.1 : ZMod n), (j.2 : ZMod n))) := by
  rw [convOpCirc_apply, toZModGrid_apply, discConvCirc_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [circPadGrid_eq_toZModGrid, toZModGrid_ofZModGrid]
  simp only [Prod.fst_sub, Prod.snd_sub, Int.cast_sub, centeredBoxEquivZMod_symm_fst,
    centeredBoxEquivZMod_symm_snd, intCast_centeredEquivZMod_symm_eq]; rfl

theorem convOpCirc_apply_eq_sum_zmod {m n : ℕ} [NeZero n] (hmn : m ≤ n)
    (kTilde : (ℤ × ℤ) → ℝ) (u : ZMod n × ZMod n → ℝ) (p : ZMod n × ZMod n) :
    convOpCirc m n kTilde u p =
      ∑ q : ZMod n × ZMod n, toZModGrid n (zeroPadGrid m kTilde) q * u (p - q) := by
  rw [convOpCirc_apply, toZModGrid_discConvCirc hmn, toZModGrid_ofZModGrid]

theorem convOpCirc_sub_left (m n : ℕ) [NeZero n] (κ₁ κ₂ : (ℤ × ℤ) → ℝ)
    (u : ZMod n × ZMod n → ℝ) :
    convOpCirc m n (κ₁ - κ₂) u = convOpCirc m n κ₁ u - convOpCirc m n κ₂ u := by
  ext p; simp only [Pi.sub_apply, convOpCirc_apply_eq_sum, sub_mul, Finset.sum_sub_distrib]

theorem convOpCirc_smul_left (m n : ℕ) [NeZero n] (r : ℝ) (κ : (ℤ × ℤ) → ℝ)
    (u : ZMod n × ZMod n → ℝ) : convOpCirc m n (r • κ) u = r • convOpCirc m n κ u := by
  ext p
  simp only [Pi.smul_apply, smul_eq_mul, convOpCirc_apply_eq_sum, mul_assoc, ← Finset.mul_sum]

/-- Exact $\ell^2$-adjoint of `convOpCirc m n kTilde` for an arbitrary kernel `kTilde`. -/
def convOpCircAdjoint (m n : ℕ) (kTilde : (ℤ × ℤ) → ℝ) :
    (ZMod n × ZMod n → ℝ) →ₗ[ℝ] (ZMod n × ZMod n → ℝ) where
  toFun v p := ∑ j ∈ centeredBoxFinset m, kTilde j * v (p + ((j.1 : ZMod n), (j.2 : ZMod n)))
  map_add' u v := by ext p; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r u := by
    ext p; simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
theorem convOpCircAdjoint_def (m n : ℕ) (kTilde : (ℤ × ℤ) → ℝ) :
    (convOpCircAdjoint m n kTilde : (ZMod n × ZMod n → ℝ) → (ZMod n × ZMod n → ℝ)) =
      fun v p ↦ ∑ j ∈ centeredBoxFinset m,
        kTilde j * v (p + ((j.1 : ZMod n), (j.2 : ZMod n))) := by rfl
@[simp, grind =] theorem convOpCircAdjoint_apply (m n : ℕ) (kTilde : (ℤ × ℤ) → ℝ)
    (v : ZMod n × ZMod n → ℝ) (p : ZMod n × ZMod n) :
    convOpCircAdjoint m n kTilde v p =
      ∑ j ∈ centeredBoxFinset m, kTilde j * v (p + ((j.1 : ZMod n), (j.2 : ZMod n))) := by rfl

/-- General $\ell^2$-adjoint identity for `convOpCirc` without any symmetry assumption. -/
theorem sum_mul_convOpCirc_eq (m n : ℕ) [NeZero n] (kTilde : (ℤ × ℤ) → ℝ)
    (u v : ZMod n × ZMod n → ℝ) :
    ∑ p : ZMod n × ZMod n, convOpCirc m n kTilde u p * v p =
      ∑ p : ZMod n × ZMod n, u p * convOpCircAdjoint m n kTilde v p := by
  simp_rw [convOpCirc_apply_eq_sum, convOpCircAdjoint_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  refine Fintype.sum_equiv (Equiv.subRight ((j.1 : ZMod n), (j.2 : ZMod n))) _ _ fun p ↦ ?_
  simp only [Equiv.subRight_apply, sub_add_cancel]; ring

/-- `EuclideanSpace ℝ (ZMod n × ZMod n)` inner-product form of `sum_mul_convOpCirc_eq`. -/
theorem inner_toLp_convOpCirc_eq (m n : ℕ) [NeZero n] (kTilde : (ℤ × ℤ) → ℝ)
    (u v : ZMod n × ZMod n → ℝ) :
    @inner ℝ _ _ (WithLp.toLp 2 (convOpCirc m n kTilde u)) (WithLp.toLp 2 v) =
      @inner ℝ _ _ (WithLp.toLp 2 u) (WithLp.toLp 2 (convOpCircAdjoint m n kTilde v)) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  simpa only [mul_comm] using sum_mul_convOpCirc_eq m n kTilde u v

/-- Expresses `convOpCircAdjoint m n kTilde` as `convOpCirc (m + 1) n` of the reflected
zero-padded kernel, accommodating even-`m` boundary asymmetry. -/
theorem convOpCircAdjoint_eq_convOpCirc_rev (m n : ℕ) [NeZero n] (kTilde : (ℤ × ℤ) → ℝ) :
    convOpCircAdjoint m n kTilde = convOpCirc (m + 1) n (fun j ↦ zeroPadGrid m kTilde (-j)) := by
  refine LinearMap.ext fun v ↦ funext fun p ↦ ?_
  rw [convOpCircAdjoint_apply, convOpCirc_apply_eq_sum]; symm
  let img : Finset (ℤ × ℤ) := (centeredBoxFinset m).map (Equiv.neg (ℤ × ℤ)).toEmbedding
  have hsub : img ⊆ centeredBoxFinset (m + 1) := fun j hj ↦ by
    rcases Finset.mem_map.mp hj with ⟨j₀, hj₀, rfl⟩
    rcases (mem_centeredBoxFinset m j₀).mp hj₀ with ⟨h1, h2⟩
    rw [mem_centeredIndexFinset] at h1 h2
    simp only [Equiv.coe_toEmbedding, Equiv.neg_apply, mem_centeredBoxFinset,
      mem_centeredIndexFinset, Prod.fst_neg, Prod.snd_neg]; omega
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_map]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Equiv.coe_toEmbedding, Equiv.neg_apply, neg_neg, zeroPadGrid_of_mem m kTilde hj,
      Prod.fst_neg, Prod.snd_neg, Int.cast_neg]
    rw [show p - (-(j.1 : ZMod n), -(j.2 : ZMod n)) = p + ((j.1 : ZMod n), (j.2 : ZMod n)) from
      by ext <;> simp [sub_eq_add_neg]]
  · intro j _ hj
    rw [zeroPadGrid_of_notMem m kTilde (fun hm ↦ hj (Finset.mem_map.mpr ⟨-j, hm, neg_neg j⟩)),
      zero_mul]

/-- Self-adjointness of `convOpCirc m n kTilde` when `zeroPadGrid m kTilde` is even on `ℤ × ℤ`.
-/
theorem convOpCircAdjoint_eq_self_of_zeroPadGrid_neg (m n : ℕ) [NeZero n] (kTilde : (ℤ × ℤ) → ℝ)
    (hSymm : ∀ j : ℤ × ℤ, zeroPadGrid m kTilde (-j) = zeroPadGrid m kTilde j) :
    convOpCircAdjoint m n kTilde = convOpCirc m n kTilde := by
  rw [convOpCircAdjoint_eq_convOpCirc_rev]
  refine LinearMap.ext fun v ↦ funext fun p ↦ ?_
  rw [convOpCirc_apply_eq_sum, convOpCirc_apply_eq_sum]; simp_rw [hSymm]
  rw [← Finset.sum_subset (centeredBoxFinset_mono (Nat.le_succ m))]
  · exact Finset.sum_congr rfl fun j hj ↦ by rw [zeroPadGrid_of_mem m kTilde hj]
  · intro j _ hj; rw [zeroPadGrid_of_notMem m kTilde hj, zero_mul]

/-- For odd `m`, symmetry on `centeredBoxFinset m` implies `zeroPadGrid` symmetry on `ℤ × ℤ`. -/
theorem forall_zeroPadGrid_neg_of_odd {m : ℕ} (hm : Odd m) {kTilde : (ℤ × ℤ) → ℝ}
    (hSymm : ∀ j ∈ centeredBoxFinset m, kTilde (-j) = kTilde j) (j : ℤ × ℤ) :
    zeroPadGrid m kTilde (-j) = zeroPadGrid m kTilde j := by
  have hbox : -j ∈ centeredBoxFinset m ↔ j ∈ centeredBoxFinset m := by
    obtain ⟨k, rfl⟩ := hm
    simp only [mem_centeredBoxFinset, mem_centeredIndexFinset, Prod.fst_neg, Prod.snd_neg]; omega
  by_cases hj : j ∈ centeredBoxFinset m
  · rw [zeroPadGrid_of_mem m kTilde (hbox.mpr hj), zeroPadGrid_of_mem m kTilde hj, hSymm j hj]
  · rw [zeroPadGrid_of_notMem m kTilde (fun h ↦ hj (hbox.mp h)), zeroPadGrid_of_notMem m kTilde hj]

theorem convOpCircAdjoint_eq_self_of_odd {m n : ℕ} [NeZero n] (hm : Odd m)
    {kTilde : (ℤ × ℤ) → ℝ} (hSymm : ∀ j ∈ centeredBoxFinset m, kTilde (-j) = kTilde j) :
    convOpCircAdjoint m n kTilde = convOpCirc m n kTilde :=
  convOpCircAdjoint_eq_self_of_zeroPadGrid_neg m n kTilde (forall_zeroPadGrid_neg_of_odd hm hSymm)

theorem sum_mul_convOpCirc_symm (m n : ℕ) [NeZero n] (kTilde : (ℤ × ℤ) → ℝ)
    (hSymm : ∀ j : ℤ × ℤ, zeroPadGrid m kTilde (-j) = zeroPadGrid m kTilde j)
    (u v : ZMod n × ZMod n → ℝ) :
    ∑ p : ZMod n × ZMod n, convOpCirc m n kTilde u p * v p =
      ∑ p : ZMod n × ZMod n, u p * convOpCirc m n kTilde v p := by
  rw [sum_mul_convOpCirc_eq, convOpCircAdjoint_eq_self_of_zeroPadGrid_neg m n kTilde hSymm]

theorem inner_toLp_convOpCirc_symm (m n : ℕ) [NeZero n] (kTilde : (ℤ × ℤ) → ℝ)
    (hSymm : ∀ j : ℤ × ℤ, zeroPadGrid m kTilde (-j) = zeroPadGrid m kTilde j)
    (u v : ZMod n × ZMod n → ℝ) :
    @inner ℝ _ _ (WithLp.toLp 2 (convOpCirc m n kTilde u)) (WithLp.toLp 2 v) =
      @inner ℝ _ _ (WithLp.toLp 2 u) (WithLp.toLp 2 (convOpCirc m n kTilde v)) := by
  rw [inner_toLp_convOpCirc_eq, convOpCircAdjoint_eq_self_of_zeroPadGrid_neg m n kTilde hSymm]

end ConvolutionOperator

/-! ### 2. Nonnegative $\ell^1$-Regularized Least-Squares Objective and Derivative -/

section LassoObjective

/-- Smooth objective `(1 / 2) * ∑ p, (A u p - f p)^2 + γ * ∑ p, u p`, agreeing with
`(1 / 2) * ‖A u - f‖₂^2 + γ * ‖u‖₁` on `{u | ∀ p, 0 ≤ u p}`. -/
noncomputable def lassoObjective (n : ℕ) [NeZero n]
    (A : (ZMod n × ZMod n → ℝ) →ₗ[ℝ] (ZMod n × ZMod n → ℝ))
    (f : ZMod n × ZMod n → ℝ) (γ : ℝ) (u : ZMod n × ZMod n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ p : ZMod n × ZMod n, (A u p - f p) ^ 2 + γ * ∑ p : ZMod n × ZMod n, u p
theorem lassoObjective_def (n : ℕ) [NeZero n]
    (A : (ZMod n × ZMod n → ℝ) →ₗ[ℝ] (ZMod n × ZMod n → ℝ))
    (f : ZMod n × ZMod n → ℝ) (γ : ℝ) (u : ZMod n × ZMod n → ℝ) :
    lassoObjective n A f γ u = (1 / 2 : ℝ) * ∑ p : ZMod n × ZMod n, (A u p - f p) ^ 2 +
      γ * ∑ p : ZMod n × ZMod n, u p := by rfl
@[simp, grind =] theorem lassoObjective_apply (n : ℕ) [NeZero n]
    (A : (ZMod n × ZMod n → ℝ) →ₗ[ℝ] (ZMod n × ZMod n → ℝ))
    (f : ZMod n × ZMod n → ℝ) (γ : ℝ) (u : ZMod n × ZMod n → ℝ) :
    lassoObjective n A f γ u = (1 / 2 : ℝ) * ∑ p : ZMod n × ZMod n, (A u p - f p) ^ 2 +
      γ * ∑ p : ZMod n × ZMod n, u p := by rfl

theorem lassoObjective_eq_norm_sq_add_l1_of_nonneg (n : ℕ) [NeZero n]
    (A : (ZMod n × ZMod n → ℝ) →ₗ[ℝ] (ZMod n × ZMod n → ℝ))
    (f : ZMod n × ZMod n → ℝ) (γ : ℝ) {u : ZMod n × ZMod n → ℝ} (hu : ∀ p, 0 ≤ u p) :
    (1 / 2 : ℝ) * ‖WithLp.toLp 2 (A u - f)‖ ^ 2 + γ * ∑ p : ZMod n × ZMod n, |u p| =
      lassoObjective n A f γ u := by
  rw [EuclideanSpace.norm_sq_eq, lassoObjective_apply]
  have h1 : ∑ p : ZMod n × ZMod n, ‖(WithLp.toLp 2 (A u - f)) p‖ ^ 2 =
      ∑ p : ZMod n × ZMod n, (A u p - f p) ^ 2 :=
    Finset.sum_congr rfl fun p _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  have h2 : ∑ p : ZMod n × ZMod n, |u p| = ∑ p : ZMod n × ZMod n, u p :=
    Finset.sum_congr rfl fun p _ ↦ abs_of_nonneg (hu p)
  rw [h1, h2]

/-- Exact quadratic expansion of `lassoObjective` around `u` in terms of an adjoint `Aadj`. -/
theorem lassoObjective_add_eq (n : ℕ) [NeZero n]
    (A Aadj : (ZMod n × ZMod n → ℝ) →ₗ[ℝ] (ZMod n × ZMod n → ℝ))
    (hAdj : ∀ x y : ZMod n × ZMod n → ℝ,
      ∑ p : ZMod n × ZMod n, A x p * y p = ∑ p : ZMod n × ZMod n, x p * Aadj y p)
    (f : ZMod n × ZMod n → ℝ) (γ : ℝ) (u h : ZMod n × ZMod n → ℝ) :
    lassoObjective n A f γ (u + h) =
      lassoObjective n A f γ u + ∑ p : ZMod n × ZMod n, (Aadj (A u - f) p + γ) * h p +
        (1 / 2 : ℝ) * ∑ p : ZMod n × ZMod n, (A h p) ^ 2 := by
  rw [lassoObjective_apply, lassoObjective_apply]
  have hsq : ∑ p : ZMod n × ZMod n, (A (u + h) p - f p) ^ 2 =
      ∑ p, (A u p - f p) ^ 2 + 2 * ∑ p, A h p * (A u p - f p) + ∑ p, (A h p) ^ 2 := by
    have ht : ∀ p, (A (u + h) p - f p) ^ 2 =
        (A u p - f p) ^ 2 + 2 * (A h p * (A u p - f p)) + (A h p) ^ 2 := fun p ↦ by
      simp only [map_add, Pi.add_apply]; ring
    simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hadj : ∑ p, A h p * (A u p - f p) = ∑ p, Aadj (A u - f) p * h p := by
    simpa only [Pi.sub_apply, mul_comm] using hAdj h (A u - f)
  have hlin : γ * ∑ p, (u + h) p = γ * ∑ p, u p + ∑ p, γ * h p := by
    simp only [Pi.add_apply, Finset.sum_add_distrib, mul_add, Finset.mul_sum]
  have hgrad : ∑ p, (Aadj (A u - f) p + γ) * h p =
      ∑ p, Aadj (A u - f) p * h p + ∑ p, γ * h p := by simp_rw [add_mul, Finset.sum_add_distrib]
  rw [hsq, hadj, hlin, hgrad]; ring

/-- Exact directional derivative of `lassoObjective` at `u` along `v`. -/
theorem hasDerivAt_lassoObjective_of_adjoint (n : ℕ) [NeZero n]
    (A Aadj : (ZMod n × ZMod n → ℝ) →ₗ[ℝ] (ZMod n × ZMod n → ℝ))
    (hAdj : ∀ x y : ZMod n × ZMod n → ℝ,
      ∑ p : ZMod n × ZMod n, A x p * y p = ∑ p : ZMod n × ZMod n, x p * Aadj y p)
    (f : ZMod n × ZMod n → ℝ) (γ : ℝ) (u v : ZMod n × ZMod n → ℝ) :
    HasDerivAt (fun t : ℝ ↦ lassoObjective n A f γ (u + t • v))
      (∑ p : ZMod n × ZMod n, (Aadj (A u - f) p + γ) * v p) 0 := by
  let c₀ : ℝ := lassoObjective n A f γ u
  let c₁ : ℝ := ∑ p : ZMod n × ZMod n, (Aadj (A u - f) p + γ) * v p
  let c₂ : ℝ := (1 / 2 : ℝ) * ∑ p : ZMod n × ZMod n, (A v p) ^ 2
  have hfun : (fun t : ℝ ↦ lassoObjective n A f γ (u + t • v)) =
      fun t : ℝ ↦ c₀ + c₁ * t + c₂ * t ^ 2 := by
    ext t; rw [lassoObjective_add_eq n A Aadj hAdj f γ u (t • v)]
    have hlin : ∑ p, (Aadj (A u - f) p + γ) * (t • v) p = c₁ * t := by
      simp only [c₁, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun p _ ↦ by ring
    have hquad : (1 / 2 : ℝ) * ∑ p, (A (t • v) p) ^ 2 = c₂ * t ^ 2 := by
      simp only [c₂, map_smul, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]; ring
    rw [hlin, hquad]
  rw [hfun]
  have hd1 := HasDerivAt.add (hasDerivAt_const (0 : ℝ) c₀)
    (HasDerivAt.const_mul c₁ (hasDerivAt_id (0 : ℝ)))
  have hd2 := HasDerivAt.const_mul c₂ (HasDerivAt.pow (hasDerivAt_id (0 : ℝ)) 2)
  have hd : HasDerivAt (fun t : ℝ ↦ c₀ + c₁ * t + c₂ * t ^ 2) c₁ 0 := by
    simpa [Pi.add_def] using hd1.add hd2
  exact hd

theorem hasDerivAt_lassoObjective_convOpCirc (m n : ℕ) [NeZero n] (kTilde : (ℤ × ℤ) → ℝ)
    (f : ZMod n × ZMod n → ℝ) (γ : ℝ) (u v : ZMod n × ZMod n → ℝ) :
    HasDerivAt (fun t : ℝ ↦ lassoObjective n (convOpCirc m n kTilde) f γ (u + t • v))
      (∑ p : ZMod n × ZMod n,
        (convOpCircAdjoint m n kTilde (convOpCirc m n kTilde u - f) p + γ) * v p) 0 :=
  hasDerivAt_lassoObjective_of_adjoint n (convOpCirc m n kTilde) (convOpCircAdjoint m n kTilde)
    (sum_mul_convOpCirc_eq m n kTilde) f γ u v

theorem hasDerivAt_lassoObjective_convOpCirc_of_symm (m n : ℕ) [NeZero n]
    (kTilde : (ℤ × ℤ) → ℝ)
    (hSymm : ∀ j : ℤ × ℤ, zeroPadGrid m kTilde (-j) = zeroPadGrid m kTilde j)
    (f : ZMod n × ZMod n → ℝ) (γ : ℝ) (u v : ZMod n × ZMod n → ℝ) :
    HasDerivAt (fun t : ℝ ↦ lassoObjective n (convOpCirc m n kTilde) f γ (u + t • v))
      (∑ p : ZMod n × ZMod n,
        (convOpCirc m n kTilde (convOpCirc m n kTilde u - f) p + γ) * v p) 0 :=
  hasDerivAt_lassoObjective_of_adjoint n (convOpCirc m n kTilde) (convOpCirc m n kTilde)
    (sum_mul_convOpCirc_symm m n kTilde hSymm) f γ u v

end LassoObjective

/-! ### 3. Nonnegative Orthant Projection Characterization -/

section NonnegProjection

/-- Componentwise projection onto `{w : ZMod n × ZMod n → ℝ | ∀ p, 0 ≤ w p}` via ReLU. -/
def projNonneg (n : ℕ) (v : ZMod n × ZMod n → ℝ) (p : ZMod n × ZMod n) : ℝ :=
  NeuralNetwork.relu (v p)
theorem projNonneg_def (n : ℕ) (v : ZMod n × ZMod n → ℝ) :
    projNonneg n v = fun p ↦ NeuralNetwork.relu (v p) := by rfl
@[simp, grind =] theorem projNonneg_apply (n : ℕ) (v : ZMod n × ZMod n → ℝ)
    (p : ZMod n × ZMod n) : projNonneg n v p = NeuralNetwork.relu (v p) := by rfl

theorem projNonneg_nonneg (n : ℕ) (v : ZMod n × ZMod n → ℝ) (p : ZMod n × ZMod n) :
    0 ≤ projNonneg n v p := NeuralNetwork.relu_nonneg (v p)

/-- Variational inequality characterizing `projNonneg n v` on `{w | ∀ p, 0 ≤ w p}`. -/
theorem projNonneg_variational (n : ℕ) [NeZero n] (v w : ZMod n × ZMod n → ℝ)
    (hw : ∀ p, 0 ≤ w p) :
    0 ≤ ∑ p : ZMod n × ZMod n, (projNonneg n v p - v p) * (w p - projNonneg n v p) := by
  refine Finset.sum_nonneg fun p _ ↦ ?_
  rcases le_total 0 (v p) with hx | hx
  · rw [projNonneg_apply, NeuralNetwork.relu_eq_self_of_nonneg hx, sub_self, zero_mul]
  · rw [projNonneg_apply, NeuralNetwork.relu_eq_zero_of_nonpos hx, zero_sub, sub_zero]
    exact mul_nonneg (neg_nonneg.mpr hx) (hw p)

/-- Inner-product form of `projNonneg_variational` in `EuclideanSpace ℝ (ZMod n × ZMod n)`. -/
theorem projNonneg_variational_inner (n : ℕ) [NeZero n] (v w : ZMod n × ZMod n → ℝ)
    (hw : ∀ p, 0 ≤ w p) :
    0 ≤ @inner ℝ _ _ (WithLp.toLp 2 (projNonneg n v) - WithLp.toLp 2 v)
      (WithLp.toLp 2 w - WithLp.toLp 2 (projNonneg n v)) := by
  simp only [PiLp.inner_apply, PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
  simpa only [mul_comm] using projNonneg_variational n v w hw

private lemma sum_sq_sub_expand (n : ℕ) [NeZero n] (v u w : ZMod n × ZMod n → ℝ) :
    ∑ p : ZMod n × ZMod n, (v p - w p) ^ 2 = ∑ p : ZMod n × ZMod n, (v p - u p) ^ 2 +
      2 * ∑ p : ZMod n × ZMod n, (u p - v p) * (w p - u p) +
      ∑ p : ZMod n × ZMod n, (u p - w p) ^ 2 := by
  have ht : ∀ p, (v p - w p) ^ 2 =
      (v p - u p) ^ 2 + 2 * ((u p - v p) * (w p - u p)) + (u p - w p) ^ 2 := fun p ↦ by ring
  simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- `projNonneg n v` minimizes squared Euclidean distance over `{w | ∀ p, 0 ≤ w p}`. -/
theorem sum_sq_sub_projNonneg_le (n : ℕ) [NeZero n] (v w : ZMod n × ZMod n → ℝ)
    (hw : ∀ p, 0 ≤ w p) :
    ∑ p : ZMod n × ZMod n, (v p - projNonneg n v p) ^ 2 ≤
      ∑ p : ZMod n × ZMod n, (v p - w p) ^ 2 := by
  rw [sum_sq_sub_expand n v (projNonneg n v) w]
  have hvar := projNonneg_variational n v w hw
  have hsq : 0 ≤ ∑ p : ZMod n × ZMod n, (projNonneg n v p - w p) ^ 2 :=
    Finset.sum_nonneg fun p _ ↦ sq_nonneg _
  linarith

/-- Uniqueness of the squared Euclidean distance minimizer in `{w | ∀ p, 0 ≤ w p}`. -/
theorem eq_projNonneg_of_sum_sq_le (n : ℕ) [NeZero n] {v w : ZMod n × ZMod n → ℝ}
    (hw : ∀ p, 0 ≤ w p)
    (hle : ∑ p : ZMod n × ZMod n, (v p - w p) ^ 2 ≤
      ∑ p : ZMod n × ZMod n, (v p - projNonneg n v p) ^ 2) :
    w = projNonneg n v := by
  rw [sum_sq_sub_expand n v (projNonneg n v) w] at hle
  have hvar := projNonneg_variational n v w hw
  have hzero : ∑ p : ZMod n × ZMod n, (projNonneg n v p - w p) ^ 2 = 0 :=
    le_antisymm (by linarith) (Finset.sum_nonneg fun p _ ↦ sq_nonneg _)
  ext p
  have hp : (projNonneg n v p - w p) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦ sq_nonneg _).mp hzero p (Finset.mem_univ p)
  exact (sub_eq_zero.mp (sq_eq_zero_iff.mp hp)).symm

private lemma norm_sq_toLp_sub (n : ℕ) [NeZero n] (a b : ZMod n × ZMod n → ℝ) :
    ‖WithLp.toLp 2 a - WithLp.toLp 2 b‖ ^ 2 = ∑ p : ZMod n × ZMod n, (a p - b p) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun p _ ↦ by simp [Real.norm_eq_abs, sq_abs]

/-- `projNonneg n v` minimizes `EuclideanSpace ℝ (ZMod n × ZMod n)` norm over `{w | w ≥ 0}`. -/
theorem norm_sub_projNonneg_le (n : ℕ) [NeZero n] (v w : ZMod n × ZMod n → ℝ)
    (hw : ∀ p, 0 ≤ w p) :
    ‖WithLp.toLp 2 v - WithLp.toLp 2 (projNonneg n v)‖ ≤ ‖WithLp.toLp 2 v - WithLp.toLp 2 w‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_sq_toLp_sub, norm_sq_toLp_sub]; exact sum_sq_sub_projNonneg_le n v w hw

/-- Uniqueness of the `EuclideanSpace` norm minimizer in `{w | ∀ p, 0 ≤ w p}`. -/
theorem eq_projNonneg_of_norm_le (n : ℕ) [NeZero n] {v w : ZMod n × ZMod n → ℝ}
    (hw : ∀ p, 0 ≤ w p)
    (hle : ‖WithLp.toLp 2 v - WithLp.toLp 2 w‖ ≤
      ‖WithLp.toLp 2 v - WithLp.toLp 2 (projNonneg n v)‖) :
    w = projNonneg n v := by
  have hsq : ‖WithLp.toLp 2 v - WithLp.toLp 2 w‖ ^ 2 ≤
      ‖WithLp.toLp 2 v - WithLp.toLp 2 (projNonneg n v)‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hle 2
  rw [norm_sq_toLp_sub, norm_sq_toLp_sub] at hsq
  exact eq_projNonneg_of_sum_sq_le n hw hsq

theorem eq_projNonneg_iff_norm_le (n : ℕ) [NeZero n] (v u : ZMod n × ZMod n → ℝ) :
    u = projNonneg n v ↔ (∀ p, 0 ≤ u p) ∧ ∀ w : ZMod n × ZMod n → ℝ, (∀ p, 0 ≤ w p) →
      ‖WithLp.toLp 2 v - WithLp.toLp 2 u‖ ≤ ‖WithLp.toLp 2 v - WithLp.toLp 2 w‖ :=
  ⟨fun h ↦ h ▸ ⟨projNonneg_nonneg n v, norm_sub_projNonneg_le n v⟩,
    fun ⟨hu, hmin⟩ ↦ eq_projNonneg_of_norm_le n hu (hmin (projNonneg n v) (projNonneg_nonneg n v))⟩

end NonnegProjection

/-! ### 4. Dirac Kernel, Projected Gradient Step, and CNN Formulations -/

section ProjectedGradientEquivalence

/-- Discrete Dirac delta kernel at `(0, 0)` on `ℤ × ℤ`. -/
def deltaZero (j : ℤ × ℤ) : ℝ := if j = (0, 0) then 1 else 0
theorem deltaZero_def : deltaZero = fun j : ℤ × ℤ ↦ if j = (0, 0) then (1 : ℝ) else 0 := by rfl
@[simp, grind =] theorem deltaZero_apply (j : ℤ × ℤ) :
    deltaZero j = if j = (0, 0) then 1 else 0 := by rfl

/-- Convolving with `deltaZero` under circular padding acts as `circPadGrid n` for `0 < m`. -/
theorem discConvCirc_deltaZero {m n : ℕ} (hm : 0 < m) [NeZero n] (u : (ℤ × ℤ) → ℝ) :
    discConvCirc m n deltaZero u = circPadGrid n u := by
  ext i; rw [discConvCirc_apply]
  have hterm : ∀ j ∈ centeredBoxFinset m,
      deltaZero j * circPadGrid n u (i - j) =
        if j = (0, 0) then circPadGrid n u i else 0 := fun j _ ↦ by
    by_cases hj0 : j = (0, 0)
    · subst hj0; simp [show i - (0, 0) = i from Prod.ext (sub_zero _) (sub_zero _)]
    · simp [hj0]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp only [zero_mem_centeredBoxFinset hm, ↓reduceIte]

theorem convOpCirc_deltaZero_apply {m n : ℕ} (hm : 0 < m) [NeZero n]
    (u : ZMod n × ZMod n → ℝ) : convOpCirc m n deltaZero u = u := by
  rw [convOpCirc_apply, discConvCirc_deltaZero hm, toZModGrid_circPadGrid, toZModGrid_ofZModGrid]

/-- Kernel-linearity identity matching Eq. (23) (`aa_eq:gradProj_net1`) for `g := δ₀ - τ • k2`. -/
theorem convOpCirc_deltaZero_sub_smul (n : ℕ) [NeZero n] (τ : ℝ) (k2 : (ℤ × ℤ) → ℝ)
    (u : ZMod n × ZMod n → ℝ) :
    convOpCirc n n (deltaZero - τ • k2) u = u - τ • convOpCirc n n k2 u := by
  rw [convOpCirc_sub_left, convOpCirc_smul_left, convOpCirc_deltaZero_apply (NeZero.pos n)]

/-- Explicit circular convolution kernel `kTilde * zeroPadGrid m kTilde` representing `A ∘ A`
on `ZMod n × ZMod n` when `m ≤ n`. -/
def circConvKernel (m n : ℕ) [NeZero n] (kTilde : (ℤ × ℤ) → ℝ) : (ℤ × ℤ) → ℝ :=
  discConvCirc m n kTilde (zeroPadGrid m kTilde)
theorem circConvKernel_def (m n : ℕ) [NeZero n] (kTilde : (ℤ × ℤ) → ℝ) :
    circConvKernel m n kTilde = discConvCirc m n kTilde (zeroPadGrid m kTilde) := by rfl
@[simp, grind =] theorem circConvKernel_apply (m n : ℕ) [NeZero n] (kTilde : (ℤ × ℤ) → ℝ)
    (i : ℤ × ℤ) :
    circConvKernel m n kTilde i = discConvCirc m n kTilde (zeroPadGrid m kTilde) i := by rfl

/-- For `m ≤ n`, convolving with `circConvKernel m n kTilde` equals `A ∘ A`. -/
theorem convOpCirc_circConvKernel {m n : ℕ} [NeZero n] (hmn : m ≤ n) (kTilde : (ℤ × ℤ) → ℝ)
    (u : ZMod n × ZMod n → ℝ) :
    convOpCirc n n (circConvKernel m n kTilde) u =
      convOpCirc m n kTilde (convOpCirc m n kTilde u) := by
  ext p
  rw [convOpCirc_apply_eq_sum_zmod (le_refl n), convOpCirc_apply_eq_sum_zmod hmn]
  let κ : ZMod n × ZMod n → ℝ := toZModGrid n (zeroPadGrid m kTilde)
  have hk2 : ∀ r, toZModGrid n (zeroPadGrid n (circConvKernel m n kTilde)) r =
      ∑ q, κ q * κ (r - q) := fun r ↦ by
    rw [toZModGrid_zeroPadGrid, circConvKernel_def, toZModGrid_discConvCirc hmn]
  simp_rw [hk2, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [convOpCirc_apply_eq_sum_zmod hmn, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.subRight q) _ _ fun r ↦ ?_
  simp only [Equiv.subRight_apply]
  rw [show p - q - (r - q) = p - r by abel]; ring

/-- Combined kernel `gKernel := deltaZero - τ • circConvKernel m n kTilde`. -/
def gKernel (m n : ℕ) [NeZero n] (kTilde : (ℤ × ℤ) → ℝ) (τ : ℝ) : (ℤ × ℤ) → ℝ :=
  deltaZero - τ • circConvKernel m n kTilde
theorem gKernel_def (m n : ℕ) [NeZero n] (kTilde : (ℤ × ℤ) → ℝ) (τ : ℝ) :
    gKernel m n kTilde τ = deltaZero - τ • circConvKernel m n kTilde := by rfl
@[simp, grind =] theorem gKernel_apply (m n : ℕ) [NeZero n] (kTilde : (ℤ × ℤ) → ℝ) (τ : ℝ)
    (j : ℤ × ℤ) : gKernel m n kTilde τ j = deltaZero j - τ * circConvKernel m n kTilde j := by rfl

theorem convOpCirc_gKernel {m n : ℕ} [NeZero n] (hmn : m ≤ n) (kTilde : (ℤ × ℤ) → ℝ)
    (τ : ℝ) (u : ZMod n × ZMod n → ℝ) :
    convOpCirc n n (gKernel m n kTilde τ) u =
      u - τ • convOpCirc m n kTilde (convOpCirc m n kTilde u) := by
  rw [gKernel_def, convOpCirc_deltaZero_sub_smul, convOpCirc_circConvKernel hmn]

/-- Convolution kernel `hKernel := -(τ • circConvKernel m n kTilde)`. -/
def hKernel (m n : ℕ) [NeZero n] (kTilde : (ℤ × ℤ) → ℝ) (τ : ℝ) : (ℤ × ℤ) → ℝ :=
  -(τ • circConvKernel m n kTilde)
theorem hKernel_def (m n : ℕ) [NeZero n] (kTilde : (ℤ × ℤ) → ℝ) (τ : ℝ) :
    hKernel m n kTilde τ = -(τ • circConvKernel m n kTilde) := by rfl
@[simp, grind =] theorem hKernel_apply (m n : ℕ) [NeZero n] (kTilde : (ℤ × ℤ) → ℝ) (τ : ℝ)
    (j : ℤ × ℤ) : hKernel m n kTilde τ j = -(τ * circConvKernel m n kTilde j) := by rfl

theorem convOpCirc_hKernel (m n : ℕ) [NeZero n] (kTilde : (ℤ × ℤ) → ℝ)
    (τ : ℝ) (u : ZMod n × ZMod n → ℝ) :
    convOpCirc n n (hKernel m n kTilde τ) u =
      -(τ • convOpCirc n n (circConvKernel m n kTilde) u) := by
  rw [hKernel_def, show -(τ • circConvKernel m n kTilde) = (-τ) • circConvKernel m n kTilde from
    by ext j; simp, convOpCirc_smul_left, neg_smul]

/-- Projected gradient descent update (Eq. (22), `aa_eq:gradProj`) for `lassoObjective`. -/
def projGradStep (m n : ℕ) [NeZero n] (kTilde : (ℤ × ℤ) → ℝ)
    (f : ZMod n × ZMod n → ℝ) (γ τ : ℝ) (u : ZMod n × ZMod n → ℝ) : ZMod n × ZMod n → ℝ :=
  projNonneg n fun p ↦
    u p - τ * (convOpCircAdjoint m n kTilde (convOpCirc m n kTilde u - f) p + γ)
theorem projGradStep_def (m n : ℕ) [NeZero n] (kTilde : (ℤ × ℤ) → ℝ)
    (f : ZMod n × ZMod n → ℝ) (γ τ : ℝ) (u : ZMod n × ZMod n → ℝ) :
    projGradStep m n kTilde f γ τ u = projNonneg n (fun p ↦
      u p - τ * (convOpCircAdjoint m n kTilde (convOpCirc m n kTilde u - f) p + γ)) := by rfl
@[simp, grind =] theorem projGradStep_apply (m n : ℕ) [NeZero n] (kTilde : (ℤ × ℤ) → ℝ)
    (f : ZMod n × ZMod n → ℝ) (γ τ : ℝ) (u : ZMod n × ZMod n → ℝ) (p : ZMod n × ZMod n) :
    projGradStep m n kTilde f γ τ u p = NeuralNetwork.relu
      (u p - τ * (convOpCircAdjoint m n kTilde (convOpCirc m n kTilde u - f) p + γ)) := by rfl

/-- First CNN formulation (Eq. (23), `aa_eq:gradProj_net1`) with kernel `gKernel`. -/
def cnnNet1Step (m n : ℕ) [NeZero n] (kTilde : (ℤ × ℤ) → ℝ)
    (f : ZMod n × ZMod n → ℝ) (γ τ : ℝ) (u : ZMod n × ZMod n → ℝ) : ZMod n × ZMod n → ℝ :=
  fun p ↦ NeuralNetwork.relu
    (convOpCirc n n (gKernel m n kTilde τ) u p + (-τ * γ) + τ * convOpCirc m n kTilde f p)
theorem cnnNet1Step_def (m n : ℕ) [NeZero n] (kTilde : (ℤ × ℤ) → ℝ)
    (f : ZMod n × ZMod n → ℝ) (γ τ : ℝ) (u : ZMod n × ZMod n → ℝ) :
    cnnNet1Step m n kTilde f γ τ u = fun p ↦ NeuralNetwork.relu (convOpCirc n n
      (gKernel m n kTilde τ) u p + (-τ * γ) + τ * convOpCirc m n kTilde f p) := by rfl
@[simp, grind =] theorem cnnNet1Step_apply (m n : ℕ) [NeZero n] (kTilde : (ℤ × ℤ) → ℝ)
    (f : ZMod n × ZMod n → ℝ) (γ τ : ℝ) (u : ZMod n × ZMod n → ℝ) (p : ZMod n × ZMod n) :
    cnnNet1Step m n kTilde f γ τ u p = NeuralNetwork.relu (convOpCirc n n
      (gKernel m n kTilde τ) u p + (-τ * γ) + τ * convOpCirc m n kTilde f p) := by rfl

/-- Second CNN formulation (Eq. (24), `aa_eq:gradProj_net2`) with explicit skip `u` and
`hKernel`. -/
def cnnNet2Step (m n : ℕ) [NeZero n] (kTilde : (ℤ × ℤ) → ℝ)
    (f : ZMod n × ZMod n → ℝ) (γ τ : ℝ) (u : ZMod n × ZMod n → ℝ) : ZMod n × ZMod n → ℝ :=
  fun p ↦ NeuralNetwork.relu (u p + convOpCirc n n (hKernel m n kTilde τ) u p + (-τ * γ) +
    τ * convOpCirc m n kTilde f p)
theorem cnnNet2Step_def (m n : ℕ) [NeZero n] (kTilde : (ℤ × ℤ) → ℝ)
    (f : ZMod n × ZMod n → ℝ) (γ τ : ℝ) (u : ZMod n × ZMod n → ℝ) :
    cnnNet2Step m n kTilde f γ τ u = fun p ↦ NeuralNetwork.relu (u p + convOpCirc n n
      (hKernel m n kTilde τ) u p + (-τ * γ) + τ * convOpCirc m n kTilde f p) := by rfl
@[simp, grind =] theorem cnnNet2Step_apply (m n : ℕ) [NeZero n] (kTilde : (ℤ × ℤ) → ℝ)
    (f : ZMod n × ZMod n → ℝ) (γ τ : ℝ) (u : ZMod n × ZMod n → ℝ) (p : ZMod n × ZMod n) :
    cnnNet2Step m n kTilde f γ τ u p = NeuralNetwork.relu (u p + convOpCirc n n
      (hKernel m n kTilde τ) u p + (-τ * γ) + τ * convOpCirc m n kTilde f p) := by rfl

/-- Exact equivalence Eq. (23) = Eq. (24) (`aa_eq:gradProj_net1`, `aa_eq:gradProj_net2`). -/
theorem cnnNet1Step_eq_cnnNet2Step (m n : ℕ) [NeZero n] (kTilde : (ℤ × ℤ) → ℝ)
    (f : ZMod n × ZMod n → ℝ) (γ τ : ℝ) (u : ZMod n × ZMod n → ℝ) :
    cnnNet1Step m n kTilde f γ τ u = cnnNet2Step m n kTilde f γ τ u := by
  ext p
  rw [cnnNet1Step_apply, cnnNet2Step_apply, gKernel_def, convOpCirc_deltaZero_sub_smul,
    convOpCirc_hKernel]
  simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, sub_eq_add_neg]

/-- Exact equivalence Eq. (22) = Eq. (23) (`aa_eq:gradProj`, `aa_eq:gradProj_net1`) for
`m ≤ n` and symmetric zero-padded kernel `kTilde`. -/
theorem projGradStep_eq_cnnNet1Step {m n : ℕ} [NeZero n] (hmn : m ≤ n) (kTilde : (ℤ × ℤ) → ℝ)
    (hSymm : ∀ j : ℤ × ℤ, zeroPadGrid m kTilde (-j) = zeroPadGrid m kTilde j)
    (f : ZMod n × ZMod n → ℝ) (γ τ : ℝ) (u : ZMod n × ZMod n → ℝ) :
    projGradStep m n kTilde f γ τ u = cnnNet1Step m n kTilde f γ τ u := by
  ext p
  rw [projGradStep_apply, cnnNet1Step_apply,
    convOpCircAdjoint_eq_self_of_zeroPadGrid_neg m n kTilde hSymm, convOpCirc_gKernel hmn,
    map_sub]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; congr 1; ring

theorem projGradStep_eq_cnnNet2Step {m n : ℕ} [NeZero n] (hmn : m ≤ n) (kTilde : (ℤ × ℤ) → ℝ)
    (hSymm : ∀ j : ℤ × ℤ, zeroPadGrid m kTilde (-j) = zeroPadGrid m kTilde j)
    (f : ZMod n × ZMod n → ℝ) (γ τ : ℝ) (u : ZMod n × ZMod n → ℝ) :
    projGradStep m n kTilde f γ τ u = cnnNet2Step m n kTilde f γ τ u :=
  (projGradStep_eq_cnnNet1Step hmn kTilde hSymm f γ τ u).trans
    (cnnNet1Step_eq_cnnNet2Step m n kTilde f γ τ u)

end ProjectedGradientEquivalence

/-! ### 5. Concrete Non-Degenerate Witness (`n = 5`, `m = 3`) -/

section Witness

/-- Normalized symmetric $3 \times 3$ discrete Gaussian-like kernel on `centeredBoxFinset 3`. -/
noncomputable def gaussianKernel3x3 (j : ℤ × ℤ) : ℝ :=
  if j ∈ centeredBoxFinset 3 then
    if j = (0, 0) then 1 / 4 else if j.1.natAbs + j.2.natAbs = 1 then 1 / 8 else 1 / 16
  else 0
theorem gaussianKernel3x3_def :
    gaussianKernel3x3 = fun j : ℤ × ℤ ↦ if j ∈ centeredBoxFinset 3 then
      if j = (0, 0) then (1 / 4 : ℝ) else if j.1.natAbs + j.2.natAbs = 1 then 1 / 8 else 1 / 16
      else 0 := by rfl
@[simp, grind =] theorem gaussianKernel3x3_apply (j : ℤ × ℤ) :
    gaussianKernel3x3 j = if j ∈ centeredBoxFinset 3 then
      if j = (0, 0) then 1 / 4 else if j.1.natAbs + j.2.natAbs = 1 then 1 / 8 else 1 / 16
      else 0 := by rfl

/-- Sparse nonnegative impulse signal on `ZMod 5 × ZMod 5` for the concrete witness. -/
def sparseImpulseSample (p : ZMod 5 × ZMod 5) : ℝ := if p = (0, 0) then 1 else 0
theorem sparseImpulseSample_def :
    sparseImpulseSample = fun p : ZMod 5 × ZMod 5 ↦ if p = (0, 0) then (1 : ℝ) else 0 := by rfl
@[simp, grind =] theorem sparseImpulseSample_apply (p : ZMod 5 × ZMod 5) :
    sparseImpulseSample p = if p = (0, 0) then 1 else 0 := by rfl

/-- Scaled blurred measurement `(1 / 2) • convOpCirc 3 5 gaussianKernel3x3 sparseImpulseSample`.
-/
noncomputable def sparseTargetData : ZMod 5 × ZMod 5 → ℝ :=
  (1 / 2 : ℝ) • convOpCirc 3 5 gaussianKernel3x3 sparseImpulseSample
theorem sparseTargetData_def :
    sparseTargetData =
      (1 / 2 : ℝ) • convOpCirc 3 5 gaussianKernel3x3 sparseImpulseSample := by rfl
@[simp, grind =] theorem sparseTargetData_apply (p : ZMod 5 × ZMod 5) :
    sparseTargetData p =
      (1 / 2 : ℝ) * convOpCirc 3 5 gaussianKernel3x3 sparseImpulseSample p := by rfl

theorem gaussianKernel3x3_nonneg (j : ℤ × ℤ) : 0 ≤ gaussianKernel3x3 j := by
  rw [gaussianKernel3x3_apply]; split_ifs <;> norm_num

theorem gaussianKernel3x3_symm (j : ℤ × ℤ) (hj : j ∈ centeredBoxFinset 3) :
    gaussianKernel3x3 (-j) = gaussianKernel3x3 j := by
  have hnj : -j ∈ centeredBoxFinset 3 := by
    simp only [mem_centeredBoxFinset, mem_centeredIndexFinset, Prod.fst_neg, Prod.snd_neg] at hj ⊢
    omega
  rw [gaussianKernel3x3_apply, gaussianKernel3x3_apply, ite_eq_left_iff.mpr fun h ↦ absurd hnj h,
    ite_eq_left_iff.mpr fun h ↦ absurd hj h]
  have hz : (-j = (0, 0)) ↔ (j = (0, 0)) := by
    simp only [Prod.ext_iff, Prod.fst_neg, Prod.snd_neg, neg_eq_zero]
  simp only [hz, Prod.fst_neg, Prod.snd_neg, Int.natAbs_neg]

theorem zeroPadGrid_gaussianKernel3x3_symm (j : ℤ × ℤ) :
    zeroPadGrid 3 gaussianKernel3x3 (-j) = zeroPadGrid 3 gaussianKernel3x3 j :=
  forall_zeroPadGrid_neg_of_odd (by decide) gaussianKernel3x3_symm j

theorem gaussianKernel3x3_sum : ∑ j ∈ centeredBoxFinset 3, gaussianKernel3x3 j = 1 := by
  rw [centeredBoxFinset_def, centeredIndexFinset_three, Finset.sum_product]
  have hsum : ∀ f : ℤ → ℝ, ∑ x ∈ ({-1, 0, 1} : Finset ℤ), f x = f (-1) + f 0 + f 1 := fun f ↦ by
    rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]; ring
  simp only [hsum, gaussianKernel3x3_apply, mem_centeredBoxFinset, centeredIndexFinset_three]
  norm_num

private lemma convOpCirc_nonneg_of_nonneg {m n : ℕ} [NeZero n] {kTilde : (ℤ × ℤ) → ℝ}
    (hk : ∀ j ∈ centeredBoxFinset m, 0 ≤ kTilde j) {u : ZMod n × ZMod n → ℝ}
    (hu : ∀ p, 0 ≤ u p) (p : ZMod n × ZMod n) : 0 ≤ convOpCirc m n kTilde u p := by
  rw [convOpCirc_apply_eq_sum]; exact Finset.sum_nonneg fun j hj ↦ mul_nonneg (hk j hj) (hu _)

private lemma convOpCirc_le_one_of_le_one {m n : ℕ} [NeZero n] {kTilde : (ℤ × ℤ) → ℝ}
    (hk : ∀ j ∈ centeredBoxFinset m, 0 ≤ kTilde j)
    (hsum : ∑ j ∈ centeredBoxFinset m, kTilde j = 1) {u : ZMod n × ZMod n → ℝ}
    (hu : ∀ p, u p ≤ 1) (p : ZMod n × ZMod n) : convOpCirc m n kTilde u p ≤ 1 := by
  rw [convOpCirc_apply_eq_sum]
  calc ∑ j ∈ centeredBoxFinset m, kTilde j * u (p - ((j.1 : ZMod n), (j.2 : ZMod n)))
      ≤ ∑ j ∈ centeredBoxFinset m, kTilde j * 1 :=
        Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (hu _) (hk j hj)
    _ = 1 := by simp [hsum]

private lemma convOpCirc_gaussian_impulse_at_zero :
    convOpCirc 3 5 gaussianKernel3x3 sparseImpulseSample (0, 0) = 1 / 4 := by
  rw [convOpCirc_apply_eq_sum, centeredBoxFinset_def, centeredIndexFinset_three, Finset.sum_product]
  have hsum : ∀ f : ℤ → ℝ, ∑ x ∈ ({-1, 0, 1} : Finset ℤ), f x = f (-1) + f 0 + f 1 := fun f ↦ by
    rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]; ring
  simp only [hsum, sparseImpulseSample_apply, gaussianKernel3x3_apply, mem_centeredBoxFinset,
    centeredIndexFinset_three]
  norm_num [Prod.ext_iff, show ((-1 : ℤ) : ZMod 5) = 4 by decide,
    show ((1 : ℤ) : ZMod 5) = 1 by decide]
  simp only [show (1 : ZMod 5) ≠ 0 by decide, ↓reduceIte]; norm_num

/-- Concrete non-degenerate `n = 5, m = 3` witness verifying the `projGradStep`, `cnnNet1Step`,
and `cnnNet2Step` equivalences, `γ > 0`, `τ > 0`, nontrivial residual, and simultaneous positive
and ReLU-clipped coordinates. -/
theorem witness_projGradStep_nondegenerate :
    (0 : ℝ) < 1 / 10 ∧ (0 : ℝ) < 1 / 2 ∧ 3 ≤ 5 ∧
      projGradStep 3 5 gaussianKernel3x3 sparseTargetData (1 / 10) (1 / 2) sparseImpulseSample =
        cnnNet1Step 3 5 gaussianKernel3x3 sparseTargetData (1 / 10) (1 / 2) sparseImpulseSample ∧
      cnnNet1Step 3 5 gaussianKernel3x3 sparseTargetData (1 / 10) (1 / 2) sparseImpulseSample =
        cnnNet2Step 3 5 gaussianKernel3x3 sparseTargetData (1 / 10) (1 / 2) sparseImpulseSample ∧
      0 < projGradStep 3 5 gaussianKernel3x3 sparseTargetData (1 / 10) (1 / 2)
        sparseImpulseSample (0, 0) ∧
      projGradStep 3 5 gaussianKernel3x3 sparseTargetData (1 / 10) (1 / 2)
        sparseImpulseSample (2, 2) = 0 ∧
      convOpCirc 3 5 gaussianKernel3x3 sparseImpulseSample - sparseTargetData ≠ 0 := by
  have hk : ∀ j ∈ centeredBoxFinset 3, 0 ≤ gaussianKernel3x3 j :=
    fun j _ ↦ gaussianKernel3x3_nonneg j
  have hu0 : ∀ p, 0 ≤ sparseImpulseSample p := fun p ↦ by
    rw [sparseImpulseSample_apply]; split_ifs <;> norm_num
  have hu1 : ∀ p, sparseImpulseSample p ≤ 1 := fun p ↦ by
    rw [sparseImpulseSample_apply]; split_ifs <;> norm_num
  have hAu0 := convOpCirc_nonneg_of_nonneg hk hu0
  have hAu1 := convOpCirc_le_one_of_le_one hk gaussianKernel3x3_sum hu1
  have hres : convOpCirc 3 5 gaussianKernel3x3 sparseImpulseSample - sparseTargetData =
      (1 / 2 : ℝ) • convOpCirc 3 5 gaussianKernel3x3 sparseImpulseSample := by
    ext p; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sparseTargetData_apply]; ring
  have hadj := convOpCircAdjoint_eq_self_of_odd (n := 5) (by decide) gaussianKernel3x3_symm
  have hAAu0 : ∀ p, 0 ≤ convOpCircAdjoint 3 5 gaussianKernel3x3
      (convOpCirc 3 5 gaussianKernel3x3 sparseImpulseSample - sparseTargetData) p := by
    rw [hadj, hres]; intro p; rw [map_smul, Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg (by norm_num) (convOpCirc_nonneg_of_nonneg hk hAu0 p)
  have hAAu1 : ∀ p, convOpCircAdjoint 3 5 gaussianKernel3x3
      (convOpCirc 3 5 gaussianKernel3x3 sparseImpulseSample - sparseTargetData) p ≤ 1 := by
    rw [hadj, hres]; intro p; rw [map_smul, Pi.smul_apply, smul_eq_mul]
    linarith [convOpCirc_le_one_of_le_one hk gaussianKernel3x3_sum hAu1 p]
  refine ⟨by norm_num, by norm_num, by decide,
    projGradStep_eq_cnnNet1Step (by decide) gaussianKernel3x3 zeroPadGrid_gaussianKernel3x3_symm
      sparseTargetData (1 / 10) (1 / 2) sparseImpulseSample,
    cnnNet1Step_eq_cnnNet2Step 3 5 gaussianKernel3x3 sparseTargetData (1 / 10) (1 / 2)
      sparseImpulseSample,
    ?_, ?_, ?_⟩
  · rw [projGradStep_apply, sparseImpulseSample_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    have hpre : 0 < 1 - (1 / 2 : ℝ) * (convOpCircAdjoint 3 5 gaussianKernel3x3
        (convOpCirc 3 5 gaussianKernel3x3 sparseImpulseSample - sparseTargetData) (0, 0) +
        1 / 10) := by linarith [hAAu1 (0, 0)]
    rwa [NeuralNetwork.relu_eq_self_of_nonneg hpre.le]
  · rw [projGradStep_apply, sparseImpulseSample_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd (congrArg Prod.fst h) (by decide)]
    have hpre : 0 - (1 / 2 : ℝ) * (convOpCircAdjoint 3 5 gaussianKernel3x3
        (convOpCirc 3 5 gaussianKernel3x3 sparseImpulseSample - sparseTargetData) (2, 2) +
        1 / 10) ≤ 0 := by linarith [hAAu0 (2, 2)]
    exact NeuralNetwork.relu_eq_zero_of_nonpos hpre
  · intro hz; have h0 := congrFun hz (0, 0)
    simp only [hres, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      convOpCirc_gaussian_impulse_at_zero] at h0
    norm_num at h0

end Witness

/-! ### 6. 1D `ℝ^n` Identification, Padding, Circular Convolution, and Adjoint -/

section ConvolutionOperator1D

/-- Explicit linear equivalence identifying `ZMod n → ℝ` with `ℝ^n` (`Fin n → ℝ`). -/
def zmod1DEquivFin (n : ℕ) [NeZero n] : (ZMod n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
  LinearEquiv.funCongrLeft ℝ ℝ (ZMod.finEquiv n).toEquiv
@[simp, grind =] theorem zmod1DEquivFin_apply (n : ℕ) [NeZero n] (u : ZMod n → ℝ) (i : Fin n) :
    zmod1DEquivFin n u i = u (ZMod.finEquiv n i) := by rfl
@[simp, grind =] theorem zmod1DEquivFin_symm_apply (n : ℕ) [NeZero n] (v : Fin n → ℝ)
    (z : ZMod n) : (zmod1DEquivFin n).symm v z = v ((ZMod.finEquiv n).symm z) := by rfl

/-- Linear isometric equivalence between `EuclideanSpace ℝ (ZMod n)` and
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def euclideanZMod1DEquivFin (n : ℕ) [NeZero n] :
    EuclideanSpace ℝ (ZMod n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (ZMod.finEquiv n).symm.toEquiv
@[simp, grind =] theorem euclideanZMod1DEquivFin_apply (n : ℕ) [NeZero n]
    (u : EuclideanSpace ℝ (ZMod n)) (i : Fin n) :
    euclideanZMod1DEquivFin n u i = u (ZMod.finEquiv n i) := by rfl

/-- 1D zero-padding of `u : ℤ → α` outside `centeredIndexFinset n`. -/
def zeroPadGrid1D {α : Type*} [Zero α] (n : ℕ) (u : ℤ → α) (j : ℤ) : α :=
  if j ∈ centeredIndexFinset n then u j else 0
theorem zeroPadGrid1D_def {α : Type*} [Zero α] (n : ℕ) (u : ℤ → α) :
    zeroPadGrid1D n u = fun j ↦ if j ∈ centeredIndexFinset n then u j else 0 := by rfl
@[simp, grind =] theorem zeroPadGrid1D_apply {α : Type*} [Zero α] (n : ℕ) (u : ℤ → α) (j : ℤ) :
    zeroPadGrid1D n u j = if j ∈ centeredIndexFinset n then u j else 0 := by rfl
theorem zeroPadGrid1D_of_mem {α : Type*} [Zero α] (n : ℕ) (u : ℤ → α) {j : ℤ}
    (hj : j ∈ centeredIndexFinset n) : zeroPadGrid1D n u j = u j := by simp [hj]
theorem zeroPadGrid1D_of_notMem {α : Type*} [Zero α] (n : ℕ) (u : ℤ → α) {j : ℤ}
    (hj : j ∉ centeredIndexFinset n) : zeroPadGrid1D n u j = 0 := by simp [hj]

/-- Restriction of `u : ℤ → α` to `ZMod n → α` via `(centeredEquivZMod n).symm`. -/
def toZModGrid1D {α : Type*} (n : ℕ) [NeZero n] (u : ℤ → α) : ZMod n → α :=
  fun q ↦ u ((centeredEquivZMod n).symm q).1
theorem toZModGrid1D_def {α : Type*} (n : ℕ) [NeZero n] (u : ℤ → α) :
    toZModGrid1D n u = fun q ↦ u ((centeredEquivZMod n).symm q).1 := by rfl
@[simp, grind =] theorem toZModGrid1D_apply {α : Type*} (n : ℕ) [NeZero n] (u : ℤ → α)
    (q : ZMod n) : toZModGrid1D n u q = u ((centeredEquivZMod n).symm q).1 := by rfl
theorem toZModGrid1D_intCast_of_mem {α : Type*} (n : ℕ) [NeZero n] (u : ℤ → α) {j : ℤ}
    (hj : j ∈ centeredIndexFinset n) : toZModGrid1D n u (j : ZMod n) = u j := by
  rw [toZModGrid1D_apply, centeredEquivZMod_symm_intCast_eq_self hj]
@[simp] theorem toZModGrid1D_zeroPadGrid1D {α : Type*} [Zero α] (n : ℕ) [NeZero n]
    (u : ℤ → α) : toZModGrid1D n (zeroPadGrid1D n u) = toZModGrid1D n u := by
  ext q; simp [centeredEquivZMod_symm_mem n q]

/-- Embedding `X : ZMod n → α` into `ℤ → α` by zero-padding outside `centeredIndexFinset n`. -/
def ofZModGrid1D {α : Type*} [Zero α] (n : ℕ) (X : ZMod n → α) (j : ℤ) : α :=
  if j ∈ centeredIndexFinset n then X (j : ZMod n) else 0
theorem ofZModGrid1D_def {α : Type*} [Zero α] (n : ℕ) (X : ZMod n → α) :
    ofZModGrid1D n X = fun j ↦ if j ∈ centeredIndexFinset n then X (j : ZMod n) else 0 := by rfl
@[simp, grind =] theorem ofZModGrid1D_apply {α : Type*} [Zero α] (n : ℕ) (X : ZMod n → α)
    (j : ℤ) : ofZModGrid1D n X j = if j ∈ centeredIndexFinset n then X (j : ZMod n) else 0 := by
  rfl
@[simp] theorem toZModGrid1D_ofZModGrid1D {α : Type*} [Zero α] (n : ℕ) [NeZero n]
    (X : ZMod n → α) : toZModGrid1D n (ofZModGrid1D n X) = X := by
  ext q; simp [centeredEquivZMod_symm_mem n q]

/-- 1D circular (periodic) padding of `u : ℤ → α` modulo `n` via `centeredEquivZMod n`. -/
def circPadGrid1D {α : Type*} (n : ℕ) [NeZero n] (u : ℤ → α) (j : ℤ) : α :=
  u ((centeredEquivZMod n).symm (j : ZMod n)).1
theorem circPadGrid1D_def {α : Type*} (n : ℕ) [NeZero n] (u : ℤ → α) :
    circPadGrid1D n u = fun j : ℤ ↦ u ((centeredEquivZMod n).symm (j : ZMod n)).1 := by rfl
@[simp, grind =] theorem circPadGrid1D_apply {α : Type*} (n : ℕ) [NeZero n] (u : ℤ → α)
    (j : ℤ) : circPadGrid1D n u j = u ((centeredEquivZMod n).symm (j : ZMod n)).1 := by rfl
@[simp] theorem toZModGrid1D_circPadGrid1D {α : Type*} (n : ℕ) [NeZero n] (u : ℤ → α) :
    toZModGrid1D n (circPadGrid1D n u) = toZModGrid1D n u := by
  ext q; simp only [toZModGrid1D_apply, circPadGrid1D_apply, intCast_centeredEquivZMod_symm_eq]
theorem circPadGrid1D_eq_toZModGrid1D {α : Type*} (n : ℕ) [NeZero n] (u : ℤ → α) (j : ℤ) :
    circPadGrid1D n u j = toZModGrid1D n u (j : ZMod n) := by rfl

/-- 1D discrete circular convolution of `κ` on `[m]` with `u` on `[n]` modulo `n`. -/
def discConvCirc1D {R : Type*} [NonUnitalNonAssocSemiring R] (m n : ℕ) [NeZero n]
    (κ u : ℤ → R) (i : ℤ) : R :=
  ∑ j ∈ centeredIndexFinset m, κ j * circPadGrid1D n u (i - j)
theorem discConvCirc1D_def {R : Type*} [NonUnitalNonAssocSemiring R] (m n : ℕ) [NeZero n]
    (κ u : ℤ → R) : discConvCirc1D m n κ u =
      fun i ↦ ∑ j ∈ centeredIndexFinset m, κ j * circPadGrid1D n u (i - j) := by rfl
@[simp, grind =] theorem discConvCirc1D_apply {R : Type*} [NonUnitalNonAssocSemiring R]
    (m n : ℕ) [NeZero n] (κ u : ℤ → R) (i : ℤ) : discConvCirc1D m n κ u i =
      ∑ j ∈ centeredIndexFinset m, κ j * circPadGrid1D n u (i - j) := by rfl
theorem discConvCirc1D_add_right {R : Type*} [NonUnitalNonAssocSemiring R] (m n : ℕ) [NeZero n]
    (κ u₁ u₂ : ℤ → R) :
    discConvCirc1D m n κ (u₁ + u₂) = discConvCirc1D m n κ u₁ + discConvCirc1D m n κ u₂ := by
  ext i; simp [discConvCirc1D_apply, mul_add, Finset.sum_add_distrib]
theorem discConvCirc1D_smul_right {R S : Type*} [NonUnitalNonAssocSemiring R] [DistribSMul S R]
    [SMulCommClass S R R] (m n : ℕ) [NeZero n] (r : S) (κ u : ℤ → R) :
    discConvCirc1D m n κ (r • u) = r • discConvCirc1D m n κ u := by
  ext i; simp [discConvCirc1D_apply, mul_smul_comm, Finset.smul_sum]

theorem discConvCirc1D_eq_sum_zmod {R : Type*} [NonUnitalNonAssocSemiring R] {m n : ℕ}
    [NeZero n] (hmn : m ≤ n) (κ u : ℤ → R) (i : ℤ) :
    discConvCirc1D m n κ u i =
      ∑ q : ZMod n, toZModGrid1D n (zeroPadGrid1D m κ) q * toZModGrid1D n u ((i : ZMod n) - q) := by
  rw [discConvCirc1D_apply, sum_zmod_eq_sum_centeredIndexFinset,
    ← Finset.sum_subset (centeredIndexFinset_mono hmn)]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [toZModGrid1D_intCast_of_mem n (zeroPadGrid1D m κ) (centeredIndexFinset_mono hmn hj),
      zeroPadGrid1D_of_mem m κ hj, circPadGrid1D_eq_toZModGrid1D, Int.cast_sub]
  · intro j hj_n hj_m
    rw [toZModGrid1D_intCast_of_mem n (zeroPadGrid1D m κ) hj_n, zeroPadGrid1D_of_notMem m κ hj_m,
      zero_mul]
theorem toZModGrid1D_discConvCirc1D {R : Type*} [NonUnitalNonAssocSemiring R] {m n : ℕ}
    [NeZero n] (hmn : m ≤ n) (κ u : ℤ → R) (p : ZMod n) :
    toZModGrid1D n (discConvCirc1D m n κ u) p =
      ∑ q : ZMod n, toZModGrid1D n (zeroPadGrid1D m κ) q * toZModGrid1D n u (p - q) := by
  rw [toZModGrid1D_apply, discConvCirc1D_eq_sum_zmod hmn κ u, intCast_centeredEquivZMod_symm_eq]

private theorem convOpCirc1D_map_add (m n : ℕ) [NeZero n] (kTilde : ℤ → ℝ) (u v : ZMod n → ℝ) :
    toZModGrid1D n (discConvCirc1D m n kTilde (ofZModGrid1D n (u + v))) =
      toZModGrid1D n (discConvCirc1D m n kTilde (ofZModGrid1D n u)) +
        toZModGrid1D n (discConvCirc1D m n kTilde (ofZModGrid1D n v)) := by
  have h : ofZModGrid1D n (u + v) = ofZModGrid1D n u + ofZModGrid1D n v := by
    ext j; by_cases hj : j ∈ centeredIndexFinset n <;> simp [ofZModGrid1D_apply, hj]
  rw [h, discConvCirc1D_add_right]; ext p; simp [toZModGrid1D_apply]
private theorem convOpCirc1D_map_smul (m n : ℕ) [NeZero n] (kTilde : ℤ → ℝ) (r : ℝ)
    (u : ZMod n → ℝ) :
    toZModGrid1D n (discConvCirc1D m n kTilde (ofZModGrid1D n (r • u))) =
      r • toZModGrid1D n (discConvCirc1D m n kTilde (ofZModGrid1D n u)) := by
  have h : ofZModGrid1D n (r • u) = r • ofZModGrid1D n u := by
    ext j; by_cases hj : j ∈ centeredIndexFinset n <;> simp [ofZModGrid1D_apply, hj]
  rw [h, discConvCirc1D_smul_right]; ext p; simp [toZModGrid1D_apply]

/-- 1D circular discrete convolution operator on `ℝ^n` (`ZMod n → ℝ`) induced by `kTilde`. -/
def convOpCirc1D (m n : ℕ) [NeZero n] (kTilde : ℤ → ℝ) : (ZMod n → ℝ) →ₗ[ℝ] (ZMod n → ℝ) where
  toFun u := toZModGrid1D n (discConvCirc1D m n kTilde (ofZModGrid1D n u))
  map_add' := convOpCirc1D_map_add m n kTilde
  map_smul' := convOpCirc1D_map_smul m n kTilde
theorem convOpCirc1D_def (m n : ℕ) [NeZero n] (kTilde : ℤ → ℝ) :
    (convOpCirc1D m n kTilde : (ZMod n → ℝ) → (ZMod n → ℝ)) =
      fun u ↦ toZModGrid1D n (discConvCirc1D m n kTilde (ofZModGrid1D n u)) := by rfl
@[simp, grind =] theorem convOpCirc1D_apply (m n : ℕ) [NeZero n] (kTilde : ℤ → ℝ)
    (u : ZMod n → ℝ) : convOpCirc1D m n kTilde u =
      toZModGrid1D n (discConvCirc1D m n kTilde (ofZModGrid1D n u)) := by rfl
theorem convOpCirc1D_apply_eq_sum (m n : ℕ) [NeZero n] (kTilde : ℤ → ℝ) (u : ZMod n → ℝ)
    (p : ZMod n) : convOpCirc1D m n kTilde u p =
      ∑ j ∈ centeredIndexFinset m, kTilde j * u (p - (j : ZMod n)) := by
  rw [convOpCirc1D_apply, toZModGrid1D_apply, discConvCirc1D_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [circPadGrid1D_eq_toZModGrid1D, toZModGrid1D_ofZModGrid1D, Int.cast_sub,
    intCast_centeredEquivZMod_symm_eq]
theorem convOpCirc1D_apply_eq_sum_zmod {m n : ℕ} [NeZero n] (hmn : m ≤ n) (kTilde : ℤ → ℝ)
    (u : ZMod n → ℝ) (p : ZMod n) : convOpCirc1D m n kTilde u p =
      ∑ q : ZMod n, toZModGrid1D n (zeroPadGrid1D m kTilde) q * u (p - q) := by
  rw [convOpCirc1D_apply, toZModGrid1D_discConvCirc1D hmn, toZModGrid1D_ofZModGrid1D]
theorem convOpCirc1D_sub_left (m n : ℕ) [NeZero n] (κ₁ κ₂ : ℤ → ℝ) (u : ZMod n → ℝ) :
    convOpCirc1D m n (κ₁ - κ₂) u = convOpCirc1D m n κ₁ u - convOpCirc1D m n κ₂ u := by
  ext p; simp only [Pi.sub_apply, convOpCirc1D_apply_eq_sum, sub_mul, Finset.sum_sub_distrib]
theorem convOpCirc1D_smul_left (m n : ℕ) [NeZero n] (r : ℝ) (κ : ℤ → ℝ) (u : ZMod n → ℝ) :
    convOpCirc1D m n (r • κ) u = r • convOpCirc1D m n κ u := by
  ext p; simp [convOpCirc1D_apply_eq_sum, mul_assoc, ← Finset.mul_sum]

/-- Exact 1D `ℓ²`-adjoint of `convOpCirc1D m n kTilde` for an arbitrary kernel `kTilde`. -/
def convOpCircAdjoint1D (m n : ℕ) (kTilde : ℤ → ℝ) : (ZMod n → ℝ) →ₗ[ℝ] (ZMod n → ℝ) where
  toFun v p := ∑ j ∈ centeredIndexFinset m, kTilde j * v (p + (j : ZMod n))
  map_add' u v := by ext p; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r u := by
    ext p; simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
theorem convOpCircAdjoint1D_def (m n : ℕ) (kTilde : ℤ → ℝ) :
    (convOpCircAdjoint1D m n kTilde : (ZMod n → ℝ) → (ZMod n → ℝ)) =
      fun v p ↦ ∑ j ∈ centeredIndexFinset m, kTilde j * v (p + (j : ZMod n)) := by rfl
@[simp, grind =] theorem convOpCircAdjoint1D_apply (m n : ℕ) (kTilde : ℤ → ℝ) (v : ZMod n → ℝ)
    (p : ZMod n) : convOpCircAdjoint1D m n kTilde v p =
      ∑ j ∈ centeredIndexFinset m, kTilde j * v (p + (j : ZMod n)) := by rfl

/-- General 1D `ℓ²`-adjoint identity for `convOpCirc1D` without any symmetry assumption. -/
theorem sum_mul_convOpCirc1D_eq (m n : ℕ) [NeZero n] (kTilde : ℤ → ℝ) (u v : ZMod n → ℝ) :
    ∑ p : ZMod n, convOpCirc1D m n kTilde u p * v p =
      ∑ p : ZMod n, u p * convOpCircAdjoint1D m n kTilde v p := by
  simp_rw [convOpCirc1D_apply_eq_sum, convOpCircAdjoint1D_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  refine Fintype.sum_equiv (Equiv.subRight (j : ZMod n)) _ _ fun p ↦ ?_
  simp only [Equiv.subRight_apply, sub_add_cancel]; ring

theorem convOpCircAdjoint1D_eq_convOpCirc1D_rev (m n : ℕ) [NeZero n] (kTilde : ℤ → ℝ) :
    convOpCircAdjoint1D m n kTilde =
      convOpCirc1D (m + 1) n (fun j ↦ zeroPadGrid1D m kTilde (-j)) := by
  refine LinearMap.ext fun v ↦ funext fun p ↦ ?_
  rw [convOpCircAdjoint1D_apply, convOpCirc1D_apply_eq_sum]; symm
  let img : Finset ℤ := (centeredIndexFinset m).map (Equiv.neg ℤ).toEmbedding
  have hsub : img ⊆ centeredIndexFinset (m + 1) := fun j hj ↦ by
    rcases Finset.mem_map.mp hj with ⟨j₀, hj₀, rfl⟩
    rw [mem_centeredIndexFinset] at hj₀
    simp only [Equiv.coe_toEmbedding, Equiv.neg_apply, mem_centeredIndexFinset]; omega
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_map]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Equiv.coe_toEmbedding, Equiv.neg_apply, neg_neg, zeroPadGrid1D_of_mem m kTilde hj,
      Int.cast_neg, sub_neg_eq_add]
  · intro j _ hj
    rw [zeroPadGrid1D_of_notMem m kTilde (fun hm ↦ hj (Finset.mem_map.mpr ⟨-j, hm, neg_neg j⟩)),
      zero_mul]

/-- Self-adjointness of `convOpCirc1D m n kTilde` when `zeroPadGrid1D m kTilde` is even. -/
theorem convOpCircAdjoint1D_eq_self_of_zeroPadGrid1D_neg (m n : ℕ) [NeZero n] (kTilde : ℤ → ℝ)
    (hSymm : ∀ j : ℤ, zeroPadGrid1D m kTilde (-j) = zeroPadGrid1D m kTilde j) :
    convOpCircAdjoint1D m n kTilde = convOpCirc1D m n kTilde := by
  rw [convOpCircAdjoint1D_eq_convOpCirc1D_rev]
  refine LinearMap.ext fun v ↦ funext fun p ↦ ?_
  rw [convOpCirc1D_apply_eq_sum, convOpCirc1D_apply_eq_sum]; simp_rw [hSymm]
  rw [← Finset.sum_subset (centeredIndexFinset_mono (Nat.le_succ m))]
  · exact Finset.sum_congr rfl fun j hj ↦ by rw [zeroPadGrid1D_of_mem m kTilde hj]
  · intro j _ hj; rw [zeroPadGrid1D_of_notMem m kTilde hj, zero_mul]

/-- For odd `m`, symmetry on `centeredIndexFinset m` implies `zeroPadGrid1D` symmetry on `ℤ`. -/
theorem forall_zeroPadGrid1D_neg_of_odd {m : ℕ} (hm : Odd m) {kTilde : ℤ → ℝ}
    (hSymm : ∀ j ∈ centeredIndexFinset m, kTilde (-j) = kTilde j) (j : ℤ) :
    zeroPadGrid1D m kTilde (-j) = zeroPadGrid1D m kTilde j := by
  have hbox : -j ∈ centeredIndexFinset m ↔ j ∈ centeredIndexFinset m := by
    obtain ⟨k, rfl⟩ := hm; simp only [mem_centeredIndexFinset]; omega
  by_cases hj : j ∈ centeredIndexFinset m
  · rw [zeroPadGrid1D_of_mem m kTilde (hbox.mpr hj), zeroPadGrid1D_of_mem m kTilde hj, hSymm j hj]
  · rw [zeroPadGrid1D_of_notMem m kTilde (fun h ↦ hj (hbox.mp h)),
      zeroPadGrid1D_of_notMem m kTilde hj]

theorem convOpCircAdjoint1D_eq_self_of_odd {m n : ℕ} [NeZero n] (hm : Odd m) {kTilde : ℤ → ℝ}
    (hSymm : ∀ j ∈ centeredIndexFinset m, kTilde (-j) = kTilde j) :
    convOpCircAdjoint1D m n kTilde = convOpCirc1D m n kTilde :=
  convOpCircAdjoint1D_eq_self_of_zeroPadGrid1D_neg m n kTilde
    (forall_zeroPadGrid1D_neg_of_odd hm hSymm)
theorem sum_mul_convOpCirc1D_symm (m n : ℕ) [NeZero n] (kTilde : ℤ → ℝ)
    (hSymm : ∀ j : ℤ, zeroPadGrid1D m kTilde (-j) = zeroPadGrid1D m kTilde j)
    (u v : ZMod n → ℝ) : ∑ p : ZMod n, convOpCirc1D m n kTilde u p * v p =
      ∑ p : ZMod n, u p * convOpCirc1D m n kTilde v p := by
  rw [sum_mul_convOpCirc1D_eq, convOpCircAdjoint1D_eq_self_of_zeroPadGrid1D_neg m n kTilde hSymm]

end ConvolutionOperator1D

/-! ### 7. 1D Nonnegative `ℓ¹`-Regularized Least-Squares Objective and Derivative -/

section LassoObjective1D

/-- 1D smooth objective `(1 / 2) * ∑ p, (A u p - f p)^2 + γ * ∑ p, u p` on `ℝ^n` (`ZMod n → ℝ`),
agreeing with `(1 / 2) * ‖A u - f‖₂^2 + γ * ‖u‖₁` (`main.tex:654`) on `{u | ∀ p, 0 ≤ u p}`. -/
noncomputable def lassoObjective1D (n : ℕ) [NeZero n]
    (A : (ZMod n → ℝ) →ₗ[ℝ] (ZMod n → ℝ)) (f : ZMod n → ℝ) (γ : ℝ) (u : ZMod n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ p : ZMod n, (A u p - f p) ^ 2 + γ * ∑ p : ZMod n, u p
theorem lassoObjective1D_def (n : ℕ) [NeZero n] (A : (ZMod n → ℝ) →ₗ[ℝ] (ZMod n → ℝ))
    (f : ZMod n → ℝ) (γ : ℝ) (u : ZMod n → ℝ) : lassoObjective1D n A f γ u =
      (1 / 2 : ℝ) * ∑ p : ZMod n, (A u p - f p) ^ 2 + γ * ∑ p : ZMod n, u p := by rfl
@[simp, grind =] theorem lassoObjective1D_apply (n : ℕ) [NeZero n]
    (A : (ZMod n → ℝ) →ₗ[ℝ] (ZMod n → ℝ)) (f : ZMod n → ℝ) (γ : ℝ) (u : ZMod n → ℝ) :
    lassoObjective1D n A f γ u =
      (1 / 2 : ℝ) * ∑ p : ZMod n, (A u p - f p) ^ 2 + γ * ∑ p : ZMod n, u p := by rfl

theorem lassoObjective1D_eq_norm_sq_add_l1_of_nonneg (n : ℕ) [NeZero n]
    (A : (ZMod n → ℝ) →ₗ[ℝ] (ZMod n → ℝ)) (f : ZMod n → ℝ) (γ : ℝ) {u : ZMod n → ℝ}
    (hu : ∀ p, 0 ≤ u p) :
    (1 / 2 : ℝ) * ‖WithLp.toLp 2 (A u - f)‖ ^ 2 + γ * ∑ p : ZMod n, |u p| =
      lassoObjective1D n A f γ u := by
  rw [EuclideanSpace.norm_sq_eq, lassoObjective1D_apply]
  have h1 : ∑ p : ZMod n, ‖(WithLp.toLp 2 (A u - f)) p‖ ^ 2 = ∑ p, (A u p - f p) ^ 2 :=
    Finset.sum_congr rfl fun p _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  have h2 : ∑ p : ZMod n, |u p| = ∑ p, u p := Finset.sum_congr rfl fun p _ ↦ abs_of_nonneg (hu p)
  rw [h1, h2]

/-- Exact quadratic expansion of `lassoObjective1D` around `u` in terms of an adjoint `Aadj`. -/
theorem lassoObjective1D_add_eq (n : ℕ) [NeZero n]
    (A Aadj : (ZMod n → ℝ) →ₗ[ℝ] (ZMod n → ℝ))
    (hAdj : ∀ x y : ZMod n → ℝ, ∑ p : ZMod n, A x p * y p = ∑ p : ZMod n, x p * Aadj y p)
    (f : ZMod n → ℝ) (γ : ℝ) (u h : ZMod n → ℝ) :
    lassoObjective1D n A f γ (u + h) =
      lassoObjective1D n A f γ u + ∑ p : ZMod n, (Aadj (A u - f) p + γ) * h p +
        (1 / 2 : ℝ) * ∑ p : ZMod n, (A h p) ^ 2 := by
  rw [lassoObjective1D_apply, lassoObjective1D_apply]
  have hsq : ∑ p : ZMod n, (A (u + h) p - f p) ^ 2 =
      ∑ p, (A u p - f p) ^ 2 + 2 * ∑ p, A h p * (A u p - f p) + ∑ p, (A h p) ^ 2 := by
    have ht : ∀ p, (A (u + h) p - f p) ^ 2 =
        (A u p - f p) ^ 2 + 2 * (A h p * (A u p - f p)) + (A h p) ^ 2 := fun p ↦ by
      simp only [map_add, Pi.add_apply]; ring
    simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hadj : ∑ p, A h p * (A u p - f p) = ∑ p, Aadj (A u - f) p * h p := by
    simpa only [Pi.sub_apply, mul_comm] using hAdj h (A u - f)
  have hlin : γ * ∑ p, (u + h) p = γ * ∑ p, u p + ∑ p, γ * h p := by
    simp only [Pi.add_apply, Finset.sum_add_distrib, mul_add, Finset.mul_sum]
  have hgrad : ∑ p, (Aadj (A u - f) p + γ) * h p =
      ∑ p, Aadj (A u - f) p * h p + ∑ p, γ * h p := by simp_rw [add_mul, Finset.sum_add_distrib]
  rw [hsq, hadj, hlin, hgrad]; ring

/-- Exact directional derivative of `lassoObjective1D` at `u` along `v`. -/
theorem hasDerivAt_lassoObjective1D_of_adjoint (n : ℕ) [NeZero n]
    (A Aadj : (ZMod n → ℝ) →ₗ[ℝ] (ZMod n → ℝ))
    (hAdj : ∀ x y : ZMod n → ℝ, ∑ p : ZMod n, A x p * y p = ∑ p : ZMod n, x p * Aadj y p)
    (f : ZMod n → ℝ) (γ : ℝ) (u v : ZMod n → ℝ) :
    HasDerivAt (fun t : ℝ ↦ lassoObjective1D n A f γ (u + t • v))
      (∑ p : ZMod n, (Aadj (A u - f) p + γ) * v p) 0 := by
  let c₀ : ℝ := lassoObjective1D n A f γ u
  let c₁ : ℝ := ∑ p : ZMod n, (Aadj (A u - f) p + γ) * v p
  let c₂ : ℝ := (1 / 2 : ℝ) * ∑ p : ZMod n, (A v p) ^ 2
  have hfun : (fun t : ℝ ↦ lassoObjective1D n A f γ (u + t • v)) =
      fun t : ℝ ↦ c₀ + c₁ * t + c₂ * t ^ 2 := by
    ext t; rw [lassoObjective1D_add_eq n A Aadj hAdj f γ u (t • v)]
    have hlin : ∑ p, (Aadj (A u - f) p + γ) * (t • v) p = c₁ * t := by
      simp only [c₁, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun p _ ↦ by ring
    have hquad : (1 / 2 : ℝ) * ∑ p, (A (t • v) p) ^ 2 = c₂ * t ^ 2 := by
      simp only [c₂, map_smul, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]; ring
    rw [hlin, hquad]
  rw [hfun]
  have hd1 := HasDerivAt.add (hasDerivAt_const (0 : ℝ) c₀)
    (HasDerivAt.const_mul c₁ (hasDerivAt_id (0 : ℝ)))
  have hd2 := HasDerivAt.const_mul c₂ (HasDerivAt.pow (hasDerivAt_id (0 : ℝ)) 2)
  have hd : HasDerivAt (fun t : ℝ ↦ c₀ + c₁ * t + c₂ * t ^ 2) c₁ 0 := by
    simpa [Pi.add_def] using hd1.add hd2
  exact hd

theorem hasDerivAt_lassoObjective1D_convOpCirc1D (m n : ℕ) [NeZero n] (kTilde : ℤ → ℝ)
    (f : ZMod n → ℝ) (γ : ℝ) (u v : ZMod n → ℝ) :
    HasDerivAt (fun t : ℝ ↦ lassoObjective1D n (convOpCirc1D m n kTilde) f γ (u + t • v))
      (∑ p : ZMod n,
        (convOpCircAdjoint1D m n kTilde (convOpCirc1D m n kTilde u - f) p + γ) * v p) 0 :=
  hasDerivAt_lassoObjective1D_of_adjoint n (convOpCirc1D m n kTilde)
    (convOpCircAdjoint1D m n kTilde) (sum_mul_convOpCirc1D_eq m n kTilde) f γ u v
theorem hasDerivAt_lassoObjective1D_convOpCirc1D_of_symm (m n : ℕ) [NeZero n] (kTilde : ℤ → ℝ)
    (hSymm : ∀ j : ℤ, zeroPadGrid1D m kTilde (-j) = zeroPadGrid1D m kTilde j)
    (f : ZMod n → ℝ) (γ : ℝ) (u v : ZMod n → ℝ) :
    HasDerivAt (fun t : ℝ ↦ lassoObjective1D n (convOpCirc1D m n kTilde) f γ (u + t • v))
      (∑ p : ZMod n,
        (convOpCirc1D m n kTilde (convOpCirc1D m n kTilde u - f) p + γ) * v p) 0 :=
  hasDerivAt_lassoObjective1D_of_adjoint n (convOpCirc1D m n kTilde) (convOpCirc1D m n kTilde)
    (sum_mul_convOpCirc1D_symm m n kTilde hSymm) f γ u v

end LassoObjective1D

/-! ### 8. 1D Nonnegative Orthant Projection Characterization -/

section NonnegProjection1D

/-- Componentwise projection onto `{w : ZMod n → ℝ | ∀ p, 0 ≤ w p}` via ReLU. -/
def projNonneg1D (n : ℕ) (v : ZMod n → ℝ) (p : ZMod n) : ℝ := NeuralNetwork.relu (v p)
theorem projNonneg1D_def (n : ℕ) (v : ZMod n → ℝ) :
    projNonneg1D n v = fun p ↦ NeuralNetwork.relu (v p) := by rfl
@[simp, grind =] theorem projNonneg1D_apply (n : ℕ) (v : ZMod n → ℝ) (p : ZMod n) :
    projNonneg1D n v p = NeuralNetwork.relu (v p) := by rfl
theorem projNonneg1D_nonneg (n : ℕ) (v : ZMod n → ℝ) (p : ZMod n) : 0 ≤ projNonneg1D n v p :=
  NeuralNetwork.relu_nonneg (v p)

/-- Variational inequality characterizing `projNonneg1D n v` on `{w | ∀ p, 0 ≤ w p}`. -/
theorem projNonneg1D_variational (n : ℕ) [NeZero n] (v w : ZMod n → ℝ) (hw : ∀ p, 0 ≤ w p) :
    0 ≤ ∑ p : ZMod n, (projNonneg1D n v p - v p) * (w p - projNonneg1D n v p) := by
  refine Finset.sum_nonneg fun p _ ↦ ?_
  rcases le_total 0 (v p) with hx | hx
  · rw [projNonneg1D_apply, NeuralNetwork.relu_eq_self_of_nonneg hx, sub_self, zero_mul]
  · rw [projNonneg1D_apply, NeuralNetwork.relu_eq_zero_of_nonpos hx, zero_sub, sub_zero]
    exact mul_nonneg (neg_nonneg.mpr hx) (hw p)

private lemma sum_sq_sub_expand_1D (n : ℕ) [NeZero n] (v u w : ZMod n → ℝ) :
    ∑ p : ZMod n, (v p - w p) ^ 2 = ∑ p : ZMod n, (v p - u p) ^ 2 +
      2 * ∑ p : ZMod n, (u p - v p) * (w p - u p) + ∑ p : ZMod n, (u p - w p) ^ 2 := by
  have ht : ∀ p, (v p - w p) ^ 2 =
      (v p - u p) ^ 2 + 2 * ((u p - v p) * (w p - u p)) + (u p - w p) ^ 2 := fun p ↦ by ring
  simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum]
private lemma norm_sq_toLp_sub_1D (n : ℕ) [NeZero n] (a b : ZMod n → ℝ) :
    ‖WithLp.toLp 2 a - WithLp.toLp 2 b‖ ^ 2 = ∑ p : ZMod n, (a p - b p) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun p _ ↦ by simp [Real.norm_eq_abs, sq_abs]

/-- `projNonneg1D n v` minimizes `EuclideanSpace ℝ (ZMod n)` norm over `{w | ∀ p, 0 ≤ w p}`. -/
theorem norm_sub_projNonneg1D_le (n : ℕ) [NeZero n] (v w : ZMod n → ℝ) (hw : ∀ p, 0 ≤ w p) :
    ‖WithLp.toLp 2 v - WithLp.toLp 2 (projNonneg1D n v)‖ ≤
      ‖WithLp.toLp 2 v - WithLp.toLp 2 w‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_sq_toLp_sub_1D, norm_sq_toLp_sub_1D, sum_sq_sub_expand_1D n v (projNonneg1D n v) w]
  have hvar := projNonneg1D_variational n v w hw
  have hsq : 0 ≤ ∑ p : ZMod n, (projNonneg1D n v p - w p) ^ 2 :=
    Finset.sum_nonneg fun p _ ↦ sq_nonneg _
  linarith

theorem eq_projNonneg1D_iff_norm_le (n : ℕ) [NeZero n] (v u : ZMod n → ℝ) :
    u = projNonneg1D n v ↔ (∀ p, 0 ≤ u p) ∧ ∀ w : ZMod n → ℝ, (∀ p, 0 ≤ w p) →
      ‖WithLp.toLp 2 v - WithLp.toLp 2 u‖ ≤ ‖WithLp.toLp 2 v - WithLp.toLp 2 w‖ := by
  refine ⟨fun h ↦ h ▸ ⟨projNonneg1D_nonneg n v, norm_sub_projNonneg1D_le n v⟩, fun ⟨hu, hmin⟩ ↦ ?_⟩
  have hsq : ‖WithLp.toLp 2 v - WithLp.toLp 2 u‖ ^ 2 ≤
      ‖WithLp.toLp 2 v - WithLp.toLp 2 (projNonneg1D n v)‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hmin (projNonneg1D n v) (projNonneg1D_nonneg n v)) 2
  rw [norm_sq_toLp_sub_1D, norm_sq_toLp_sub_1D,
    sum_sq_sub_expand_1D n v (projNonneg1D n v) u] at hsq
  have hvar := projNonneg1D_variational n v u hu
  have hzero : ∑ p : ZMod n, (projNonneg1D n v p - u p) ^ 2 = 0 :=
    le_antisymm (by linarith) (Finset.sum_nonneg fun p _ ↦ sq_nonneg _)
  ext p
  have hp : (projNonneg1D n v p - u p) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦ sq_nonneg _).mp hzero p (Finset.mem_univ p)
  exact (sub_eq_zero.mp (sq_eq_zero_iff.mp hp)).symm

end NonnegProjection1D

/-! ### 9. 1D Dirac Kernel, Projected Gradient Step, and CNN Formulations (Eqs. (22)-(24)) -/

section ProjectedGradientEquivalence1D

/-- 1D discrete Dirac delta kernel at `0` on `ℤ`. -/
def deltaZero1D (j : ℤ) : ℝ := if j = 0 then 1 else 0
theorem deltaZero1D_def : deltaZero1D = fun j : ℤ ↦ if j = 0 then (1 : ℝ) else 0 := by rfl
@[simp, grind =] theorem deltaZero1D_apply (j : ℤ) :
    deltaZero1D j = if j = 0 then 1 else 0 := by rfl

theorem discConvCirc1D_deltaZero1D {m n : ℕ} (hm : 0 < m) [NeZero n] (u : ℤ → ℝ) :
    discConvCirc1D m n deltaZero1D u = circPadGrid1D n u := by
  ext i; rw [discConvCirc1D_apply]
  have hterm : ∀ j ∈ centeredIndexFinset m,
      deltaZero1D j * circPadGrid1D n u (i - j) =
        if j = 0 then circPadGrid1D n u i else 0 := fun j _ ↦ by
    by_cases hj0 : j = 0 <;> simp [hj0]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp only [zero_mem_centeredIndexFinset hm, ↓reduceIte]
theorem convOpCirc1D_deltaZero1D_apply {m n : ℕ} (hm : 0 < m) [NeZero n] (u : ZMod n → ℝ) :
    convOpCirc1D m n deltaZero1D u = u := by
  rw [convOpCirc1D_apply, discConvCirc1D_deltaZero1D hm, toZModGrid1D_circPadGrid1D,
    toZModGrid1D_ofZModGrid1D]
theorem convOpCirc1D_deltaZero1D_sub_smul (n : ℕ) [NeZero n] (τ : ℝ) (k2 : ℤ → ℝ)
    (u : ZMod n → ℝ) :
    convOpCirc1D n n (deltaZero1D - τ • k2) u = u - τ • convOpCirc1D n n k2 u := by
  rw [convOpCirc1D_sub_left, convOpCirc1D_smul_left,
    convOpCirc1D_deltaZero1D_apply (NeZero.pos n)]

/-- Explicit 1D circular convolution kernel `kTilde * zeroPadGrid1D m kTilde` representing
`A ∘ A` on `ZMod n` when `m ≤ n`. -/
def circConvKernel1D (m n : ℕ) [NeZero n] (kTilde : ℤ → ℝ) : ℤ → ℝ :=
  discConvCirc1D m n kTilde (zeroPadGrid1D m kTilde)
theorem circConvKernel1D_def (m n : ℕ) [NeZero n] (kTilde : ℤ → ℝ) :
    circConvKernel1D m n kTilde = discConvCirc1D m n kTilde (zeroPadGrid1D m kTilde) := by rfl
@[simp, grind =] theorem circConvKernel1D_apply (m n : ℕ) [NeZero n] (kTilde : ℤ → ℝ) (i : ℤ) :
    circConvKernel1D m n kTilde i = discConvCirc1D m n kTilde (zeroPadGrid1D m kTilde) i := by rfl

theorem convOpCirc1D_circConvKernel1D {m n : ℕ} [NeZero n] (hmn : m ≤ n) (kTilde : ℤ → ℝ)
    (u : ZMod n → ℝ) :
    convOpCirc1D n n (circConvKernel1D m n kTilde) u =
      convOpCirc1D m n kTilde (convOpCirc1D m n kTilde u) := by
  ext p; rw [convOpCirc1D_apply_eq_sum_zmod (le_refl n), convOpCirc1D_apply_eq_sum_zmod hmn]
  let κ : ZMod n → ℝ := toZModGrid1D n (zeroPadGrid1D m kTilde)
  have hk2 : ∀ r, toZModGrid1D n (zeroPadGrid1D n (circConvKernel1D m n kTilde)) r =
      ∑ q, κ q * κ (r - q) := fun r ↦ by
    rw [toZModGrid1D_zeroPadGrid1D, circConvKernel1D_def, toZModGrid1D_discConvCirc1D hmn]
  simp_rw [hk2, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [convOpCirc1D_apply_eq_sum_zmod hmn, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.subRight q) _ _ fun r ↦ ?_
  simp only [Equiv.subRight_apply]; rw [show p - q - (r - q) = p - r by abel]; ring

/-- Combined 1D kernel `gKernel1D := deltaZero1D - τ • circConvKernel1D m n kTilde`
(`main.tex:665`). -/
def gKernel1D (m n : ℕ) [NeZero n] (kTilde : ℤ → ℝ) (τ : ℝ) : ℤ → ℝ :=
  deltaZero1D - τ • circConvKernel1D m n kTilde
theorem gKernel1D_def (m n : ℕ) [NeZero n] (kTilde : ℤ → ℝ) (τ : ℝ) :
    gKernel1D m n kTilde τ = deltaZero1D - τ • circConvKernel1D m n kTilde := by rfl
@[simp, grind =] theorem gKernel1D_apply (m n : ℕ) [NeZero n] (kTilde : ℤ → ℝ) (τ : ℝ) (j : ℤ) :
    gKernel1D m n kTilde τ j = deltaZero1D j - τ * circConvKernel1D m n kTilde j := by rfl
theorem convOpCirc1D_gKernel1D {m n : ℕ} [NeZero n] (hmn : m ≤ n) (kTilde : ℤ → ℝ) (τ : ℝ)
    (u : ZMod n → ℝ) : convOpCirc1D n n (gKernel1D m n kTilde τ) u =
      u - τ • convOpCirc1D m n kTilde (convOpCirc1D m n kTilde u) := by
  rw [gKernel1D_def, convOpCirc1D_deltaZero1D_sub_smul, convOpCirc1D_circConvKernel1D hmn]

/-- 1D convolution kernel `hKernel1D := -(τ • circConvKernel1D m n kTilde)` (`main.tex:665`). -/
def hKernel1D (m n : ℕ) [NeZero n] (kTilde : ℤ → ℝ) (τ : ℝ) : ℤ → ℝ :=
  -(τ • circConvKernel1D m n kTilde)
theorem hKernel1D_def (m n : ℕ) [NeZero n] (kTilde : ℤ → ℝ) (τ : ℝ) :
    hKernel1D m n kTilde τ = -(τ • circConvKernel1D m n kTilde) := by rfl
@[simp, grind =] theorem hKernel1D_apply (m n : ℕ) [NeZero n] (kTilde : ℤ → ℝ) (τ : ℝ) (j : ℤ) :
    hKernel1D m n kTilde τ j = -(τ * circConvKernel1D m n kTilde j) := by rfl
theorem convOpCirc1D_hKernel1D (m n : ℕ) [NeZero n] (kTilde : ℤ → ℝ) (τ : ℝ) (u : ZMod n → ℝ) :
    convOpCirc1D n n (hKernel1D m n kTilde τ) u =
      -(τ • convOpCirc1D n n (circConvKernel1D m n kTilde) u) := by
  rw [hKernel1D_def, show -(τ • circConvKernel1D m n kTilde) = (-τ) • circConvKernel1D m n kTilde
    from by ext j; simp, convOpCirc1D_smul_left, neg_smul]

/-- 1D projected gradient descent update for `lassoObjective1D` (Eq. (22), `main.tex:657-659`). -/
def projGradStep1D (m n : ℕ) [NeZero n] (kTilde : ℤ → ℝ) (f : ZMod n → ℝ) (γ τ : ℝ)
    (u : ZMod n → ℝ) : ZMod n → ℝ := projNonneg1D n fun p ↦
  u p - τ * (convOpCircAdjoint1D m n kTilde (convOpCirc1D m n kTilde u - f) p + γ)
theorem projGradStep1D_def (m n : ℕ) [NeZero n] (kTilde : ℤ → ℝ) (f : ZMod n → ℝ) (γ τ : ℝ)
    (u : ZMod n → ℝ) : projGradStep1D m n kTilde f γ τ u = projNonneg1D n (fun p ↦
      u p - τ * (convOpCircAdjoint1D m n kTilde (convOpCirc1D m n kTilde u - f) p + γ)) := by rfl
@[simp, grind =] theorem projGradStep1D_apply (m n : ℕ) [NeZero n] (kTilde : ℤ → ℝ)
    (f : ZMod n → ℝ) (γ τ : ℝ) (u : ZMod n → ℝ) (p : ZMod n) :
    projGradStep1D m n kTilde f γ τ u p = NeuralNetwork.relu
      (u p - τ * (convOpCircAdjoint1D m n kTilde (convOpCirc1D m n kTilde u - f) p + γ)) := by rfl

/-- First 1D CNN formulation with kernel `gKernel1D` (Eq. (23), `main.tex:660-661`). -/
def cnnNet1Step1D (m n : ℕ) [NeZero n] (kTilde : ℤ → ℝ) (f : ZMod n → ℝ) (γ τ : ℝ)
    (u : ZMod n → ℝ) : ZMod n → ℝ := fun p ↦ NeuralNetwork.relu
  (convOpCirc1D n n (gKernel1D m n kTilde τ) u p + (-τ * γ) + τ * convOpCirc1D m n kTilde f p)
theorem cnnNet1Step1D_def (m n : ℕ) [NeZero n] (kTilde : ℤ → ℝ) (f : ZMod n → ℝ) (γ τ : ℝ)
    (u : ZMod n → ℝ) : cnnNet1Step1D m n kTilde f γ τ u = fun p ↦ NeuralNetwork.relu (convOpCirc1D
      n n (gKernel1D m n kTilde τ) u p + (-τ * γ) + τ * convOpCirc1D m n kTilde f p) := by rfl
@[simp, grind =] theorem cnnNet1Step1D_apply (m n : ℕ) [NeZero n] (kTilde : ℤ → ℝ)
    (f : ZMod n → ℝ) (γ τ : ℝ) (u : ZMod n → ℝ) (p : ZMod n) :
    cnnNet1Step1D m n kTilde f γ τ u p = NeuralNetwork.relu (convOpCirc1D n n
      (gKernel1D m n kTilde τ) u p + (-τ * γ) + τ * convOpCirc1D m n kTilde f p) := by rfl

/-- Second 1D CNN formulation with skip `u` and `hKernel1D` (Eq. (24), `main.tex:662-664`). -/
def cnnNet2Step1D (m n : ℕ) [NeZero n] (kTilde : ℤ → ℝ) (f : ZMod n → ℝ) (γ τ : ℝ)
    (u : ZMod n → ℝ) : ZMod n → ℝ := fun p ↦ NeuralNetwork.relu
  (u p + convOpCirc1D n n (hKernel1D m n kTilde τ) u p + (-τ * γ) + τ * convOpCirc1D m n kTilde f p)
theorem cnnNet2Step1D_def (m n : ℕ) [NeZero n] (kTilde : ℤ → ℝ) (f : ZMod n → ℝ) (γ τ : ℝ)
    (u : ZMod n → ℝ) : cnnNet2Step1D m n kTilde f γ τ u = fun p ↦ NeuralNetwork.relu (u p +
      convOpCirc1D n n (hKernel1D m n kTilde τ) u p + (-τ * γ) +
        τ * convOpCirc1D m n kTilde f p) := by rfl
@[simp, grind =] theorem cnnNet2Step1D_apply (m n : ℕ) [NeZero n] (kTilde : ℤ → ℝ)
    (f : ZMod n → ℝ) (γ τ : ℝ) (u : ZMod n → ℝ) (p : ZMod n) :
    cnnNet2Step1D m n kTilde f γ τ u p = NeuralNetwork.relu (u p + convOpCirc1D n n
      (hKernel1D m n kTilde τ) u p + (-τ * γ) + τ * convOpCirc1D m n kTilde f p) := by rfl

/-- Exact equivalence of the two 1D CNN formulations (Eq. (23) = Eq. (24), `main.tex:660-664`). -/
theorem cnnNet1Step1D_eq_cnnNet2Step1D (m n : ℕ) [NeZero n] (kTilde : ℤ → ℝ)
    (f : ZMod n → ℝ) (γ τ : ℝ) (u : ZMod n → ℝ) :
    cnnNet1Step1D m n kTilde f γ τ u = cnnNet2Step1D m n kTilde f γ τ u := by
  ext p; rw [cnnNet1Step1D_apply, cnnNet2Step1D_apply, gKernel1D_def,
    convOpCirc1D_deltaZero1D_sub_smul, convOpCirc1D_hKernel1D]
  simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, sub_eq_add_neg]

/-- Exact equivalence Eq. (22) = Eq. (23) (`main.tex:657-661`) for `m ≤ n` and symmetric
zero-padded kernel `kTilde`. -/
theorem projGradStep1D_eq_cnnNet1Step1D {m n : ℕ} [NeZero n] (hmn : m ≤ n) (kTilde : ℤ → ℝ)
    (hSymm : ∀ j : ℤ, zeroPadGrid1D m kTilde (-j) = zeroPadGrid1D m kTilde j)
    (f : ZMod n → ℝ) (γ τ : ℝ) (u : ZMod n → ℝ) :
    projGradStep1D m n kTilde f γ τ u = cnnNet1Step1D m n kTilde f γ τ u := by
  ext p; rw [projGradStep1D_apply, cnnNet1Step1D_apply,
    convOpCircAdjoint1D_eq_self_of_zeroPadGrid1D_neg m n kTilde hSymm,
    convOpCirc1D_gKernel1D hmn, map_sub]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; congr 1; ring

/-- Exact equivalence Eq. (22) = Eq. (24) (`main.tex:657-664`) for `m ≤ n` and symmetric
zero-padded kernel `kTilde`. -/
theorem projGradStep1D_eq_cnnNet2Step1D {m n : ℕ} [NeZero n] (hmn : m ≤ n) (kTilde : ℤ → ℝ)
    (hSymm : ∀ j : ℤ, zeroPadGrid1D m kTilde (-j) = zeroPadGrid1D m kTilde j)
    (f : ZMod n → ℝ) (γ τ : ℝ) (u : ZMod n → ℝ) :
    projGradStep1D m n kTilde f γ τ u = cnnNet2Step1D m n kTilde f γ τ u :=
  (projGradStep1D_eq_cnnNet1Step1D hmn kTilde hSymm f γ τ u).trans
    (cnnNet1Step1D_eq_cnnNet2Step1D m n kTilde f γ τ u)

end ProjectedGradientEquivalence1D

/-! ### 10. 1D Concrete Non-Degenerate Witness (`n = 5`, `m = 3`) -/

section Witness1D

/-- Normalized symmetric 3-tap 1D discrete Gaussian-like kernel on `centeredIndexFinset 3`. -/
noncomputable def gaussianKernel1D3 (j : ℤ) : ℝ :=
  if j ∈ centeredIndexFinset 3 then if j = 0 then 1 / 2 else 1 / 4 else 0
theorem gaussianKernel1D3_def : gaussianKernel1D3 = fun j : ℤ ↦
    if j ∈ centeredIndexFinset 3 then if j = 0 then (1 / 2 : ℝ) else 1 / 4 else 0 := by rfl
@[simp, grind =] theorem gaussianKernel1D3_apply (j : ℤ) : gaussianKernel1D3 j =
    if j ∈ centeredIndexFinset 3 then if j = 0 then 1 / 2 else 1 / 4 else 0 := by rfl

/-- Sparse nonnegative impulse signal on `ℝ^5` (`ZMod 5 → ℝ`) for the 1D concrete witness. -/
def sparseImpulse1D (p : ZMod 5) : ℝ := if p = 0 then 1 else 0
theorem sparseImpulse1D_def :
    sparseImpulse1D = fun p : ZMod 5 ↦ if p = 0 then (1 : ℝ) else 0 := by rfl
@[simp, grind =] theorem sparseImpulse1D_apply (p : ZMod 5) :
    sparseImpulse1D p = if p = 0 then 1 else 0 := by rfl

/-- Scaled blurred 1D measurement `(1 / 2) • convOpCirc1D 3 5 gaussianKernel1D3 sparseImpulse1D`.
-/
noncomputable def sparseTargetData1D : ZMod 5 → ℝ :=
  (1 / 2 : ℝ) • convOpCirc1D 3 5 gaussianKernel1D3 sparseImpulse1D
theorem sparseTargetData1D_def : sparseTargetData1D =
    (1 / 2 : ℝ) • convOpCirc1D 3 5 gaussianKernel1D3 sparseImpulse1D := by rfl
@[simp, grind =] theorem sparseTargetData1D_apply (p : ZMod 5) : sparseTargetData1D p =
    (1 / 2 : ℝ) * convOpCirc1D 3 5 gaussianKernel1D3 sparseImpulse1D p := by rfl

theorem gaussianKernel1D3_nonneg (j : ℤ) : 0 ≤ gaussianKernel1D3 j := by
  rw [gaussianKernel1D3_apply]; split_ifs <;> norm_num
theorem gaussianKernel1D3_symm (j : ℤ) (hj : j ∈ centeredIndexFinset 3) :
    gaussianKernel1D3 (-j) = gaussianKernel1D3 j := by
  have hnj : -j ∈ centeredIndexFinset 3 := by simp only [mem_centeredIndexFinset] at hj ⊢; omega
  rw [gaussianKernel1D3_apply, gaussianKernel1D3_apply,
    ite_eq_left_iff.mpr fun h ↦ absurd hnj h, ite_eq_left_iff.mpr fun h ↦ absurd hj h]
  simp only [neg_eq_zero]
theorem zeroPadGrid1D_gaussianKernel1D3_symm (j : ℤ) :
    zeroPadGrid1D 3 gaussianKernel1D3 (-j) = zeroPadGrid1D 3 gaussianKernel1D3 j :=
  forall_zeroPadGrid1D_neg_of_odd (by decide) gaussianKernel1D3_symm j
theorem gaussianKernel1D3_sum : ∑ j ∈ centeredIndexFinset 3, gaussianKernel1D3 j = 1 := by
  rw [centeredIndexFinset_three]
  have hsum : ∀ f : ℤ → ℝ, ∑ x ∈ ({-1, 0, 1} : Finset ℤ), f x = f (-1) + f 0 + f 1 := fun f ↦ by
    rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]; ring
  simp only [hsum, gaussianKernel1D3_apply, centeredIndexFinset_three]; norm_num

private lemma convOpCirc1D_nonneg_of_nonneg {m n : ℕ} [NeZero n] {kTilde : ℤ → ℝ}
    (hk : ∀ j ∈ centeredIndexFinset m, 0 ≤ kTilde j) {u : ZMod n → ℝ}
    (hu : ∀ p, 0 ≤ u p) (p : ZMod n) : 0 ≤ convOpCirc1D m n kTilde u p := by
  rw [convOpCirc1D_apply_eq_sum]; exact Finset.sum_nonneg fun j hj ↦ mul_nonneg (hk j hj) (hu _)
private lemma convOpCirc1D_le_one_of_le_one {m n : ℕ} [NeZero n] {kTilde : ℤ → ℝ}
    (hk : ∀ j ∈ centeredIndexFinset m, 0 ≤ kTilde j)
    (hsum : ∑ j ∈ centeredIndexFinset m, kTilde j = 1) {u : ZMod n → ℝ}
    (hu : ∀ p, u p ≤ 1) (p : ZMod n) : convOpCirc1D m n kTilde u p ≤ 1 := by
  rw [convOpCirc1D_apply_eq_sum]
  calc ∑ j ∈ centeredIndexFinset m, kTilde j * u (p - (j : ZMod n))
      ≤ ∑ j ∈ centeredIndexFinset m, kTilde j * 1 :=
        Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (hu _) (hk j hj)
    _ = 1 := by simp [hsum]
private lemma convOpCirc1D_gaussian_impulse_at_zero :
    convOpCirc1D 3 5 gaussianKernel1D3 sparseImpulse1D 0 = 1 / 2 := by
  rw [convOpCirc1D_apply_eq_sum, centeredIndexFinset_three]
  have hsum : ∀ f : ℤ → ℝ, ∑ x ∈ ({-1, 0, 1} : Finset ℤ), f x = f (-1) + f 0 + f 1 := fun f ↦ by
    rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]; ring
  simp only [hsum, sparseImpulse1D_apply, gaussianKernel1D3_apply, centeredIndexFinset_three]
  norm_num [show (0 : ZMod 5) - (-1 : ℤ) = 1 by decide,
    show (0 : ZMod 5) - (1 : ℤ) = 4 by decide]
  simp only [show (1 : ZMod 5) ≠ 0 by decide, ↓reduceIte]; norm_num

/-- Concrete non-degenerate 1D `n = 5, m = 3` witness verifying `γ > 0`, `τ > 0`, `m ≤ n`,
both step equivalences (`projGradStep1D = cnnNet1Step1D = cnnNet2Step1D`), nontrivial residual,
and simultaneous positive and ReLU-clipped coordinates. -/
theorem witness_projGradStep1D_nondegenerate :
    (0 : ℝ) < 1 / 10 ∧ (0 : ℝ) < 1 / 2 ∧ 3 ≤ 5 ∧
      projGradStep1D 3 5 gaussianKernel1D3 sparseTargetData1D (1 / 10) (1 / 2) sparseImpulse1D =
        cnnNet1Step1D 3 5 gaussianKernel1D3 sparseTargetData1D (1 / 10) (1 / 2) sparseImpulse1D ∧
      cnnNet1Step1D 3 5 gaussianKernel1D3 sparseTargetData1D (1 / 10) (1 / 2) sparseImpulse1D =
        cnnNet2Step1D 3 5 gaussianKernel1D3 sparseTargetData1D (1 / 10) (1 / 2) sparseImpulse1D ∧
      0 < projGradStep1D 3 5 gaussianKernel1D3 sparseTargetData1D (1 / 10) (1 / 2)
        sparseImpulse1D 0 ∧
      projGradStep1D 3 5 gaussianKernel1D3 sparseTargetData1D (1 / 10) (1 / 2)
        sparseImpulse1D 2 = 0 ∧
      convOpCirc1D 3 5 gaussianKernel1D3 sparseImpulse1D - sparseTargetData1D ≠ 0 := by
  have hk : ∀ j ∈ centeredIndexFinset 3, 0 ≤ gaussianKernel1D3 j :=
    fun j _ ↦ gaussianKernel1D3_nonneg j
  have hu0 : ∀ p, 0 ≤ sparseImpulse1D p := fun p ↦ by
    rw [sparseImpulse1D_apply]; split_ifs <;> norm_num
  have hu1 : ∀ p, sparseImpulse1D p ≤ 1 := fun p ↦ by
    rw [sparseImpulse1D_apply]; split_ifs <;> norm_num
  have hAu0 := convOpCirc1D_nonneg_of_nonneg hk hu0
  have hAu1 := convOpCirc1D_le_one_of_le_one hk gaussianKernel1D3_sum hu1
  have hres : convOpCirc1D 3 5 gaussianKernel1D3 sparseImpulse1D - sparseTargetData1D =
      (1 / 2 : ℝ) • convOpCirc1D 3 5 gaussianKernel1D3 sparseImpulse1D := by
    ext p; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sparseTargetData1D_apply]; ring
  have hadj := convOpCircAdjoint1D_eq_self_of_odd (n := 5) (by decide) gaussianKernel1D3_symm
  have hAAu0 : ∀ p, 0 ≤ convOpCircAdjoint1D 3 5 gaussianKernel1D3
      (convOpCirc1D 3 5 gaussianKernel1D3 sparseImpulse1D - sparseTargetData1D) p := by
    rw [hadj, hres]; intro p; rw [map_smul, Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg (by norm_num) (convOpCirc1D_nonneg_of_nonneg hk hAu0 p)
  have hAAu1 : ∀ p, convOpCircAdjoint1D 3 5 gaussianKernel1D3
      (convOpCirc1D 3 5 gaussianKernel1D3 sparseImpulse1D - sparseTargetData1D) p ≤ 1 := by
    rw [hadj, hres]; intro p; rw [map_smul, Pi.smul_apply, smul_eq_mul]
    linarith [convOpCirc1D_le_one_of_le_one hk gaussianKernel1D3_sum hAu1 p]
  refine ⟨by norm_num, by norm_num, by decide,
    projGradStep1D_eq_cnnNet1Step1D (by decide) gaussianKernel1D3
      zeroPadGrid1D_gaussianKernel1D3_symm sparseTargetData1D (1 / 10) (1 / 2) sparseImpulse1D,
    cnnNet1Step1D_eq_cnnNet2Step1D 3 5 gaussianKernel1D3 sparseTargetData1D (1 / 10) (1 / 2)
      sparseImpulse1D, ?_, ?_, ?_⟩
  · rw [projGradStep1D_apply, sparseImpulse1D_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    have hpre : 0 < 1 - (1 / 2 : ℝ) * (convOpCircAdjoint1D 3 5 gaussianKernel1D3
        (convOpCirc1D 3 5 gaussianKernel1D3 sparseImpulse1D - sparseTargetData1D) 0 +
        1 / 10) := by linarith [hAAu1 0]
    rwa [NeuralNetwork.relu_eq_self_of_nonneg hpre.le]
  · rw [projGradStep1D_apply, sparseImpulse1D_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)]
    have hpre : 0 - (1 / 2 : ℝ) * (convOpCircAdjoint1D 3 5 gaussianKernel1D3
        (convOpCirc1D 3 5 gaussianKernel1D3 sparseImpulse1D - sparseTargetData1D) 2 +
        1 / 10) ≤ 0 := by linarith [hAAu0 2]
    exact NeuralNetwork.relu_eq_zero_of_nonpos hpre
  · intro hz; have h0 := congrFun hz 0
    simp only [hres, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      convOpCirc1D_gaussian_impulse_at_zero] at h0; norm_num at h0

end Witness1D

end Papers.arxiv_2608_05839
