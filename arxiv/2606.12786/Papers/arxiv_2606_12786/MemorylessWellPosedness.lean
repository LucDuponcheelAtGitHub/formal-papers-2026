module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Zhou, Jiamin He, "Well-posedness and
   Stability of Thermoelastic Suspension Bridges with Cattaneo Heat Conduction: The Role of
   Viscoelastic Memory", arXiv:2606.12786, https://arxiv.org/abs/2606.12786. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Semigroups.ApproxPointSpectrum
public import Papers.arxiv_2606_12786.MemorylessOp

/-!
# Maximality and Well-Posedness of the Memoryless Suspension Bridge Operator $\mathcal{A}_1$

This module establishes the maximality and semigroup generation foundation for the memoryless
($\delta = 0$) thermoelastic suspension bridge operator $\mathcal{A}_1$ on $\mathcal{H}_1$
(`arXiv:2606.12786`, Section 2.1):

1. **Injectivity and maximality (`memorylessOp_injective`, `zero_mem_resolventSet_memorylessOp`,
   `isMDissipative_memorylessOp`)**: proves $0 \in \rho(\mathcal{A}_1)$ by solving
   $\mathcal{A}_1 U = F$ via complex Lax--Milgram on $H_*^1 \times H_*^1 \times H_0^1 \times H_0^1$
   with the exact sesquilinear form $\mathcal{L}$ (eq. (26)) and Poincaré constant
   $c_p = L^2$, followed by weak-to-strong Sobolev regularity for $u_x, \varphi_x \in H_0^1$,
   $\psi_x \in H^1$, and $q \in H^1$.
2. **Semigroup generation and well-posedness (`memorylessSemigroup`,
   `wellPosedness_memoryless`)**: applies the complex Hilbert Lumer--Phillips theorem to obtain the
   unique complex-linear $C_0$-contraction semigroup $\{e^{t\mathcal{A}_1}\}_{t \ge 0}$ with
   generator $\mathcal{A}_1$, together with existence and uniqueness of mild solutions for
   $U_0 \in \mathcal{H}_1$ and classical solutions for $U_0 \in \mathcal{D}(\mathcal{A}_1)$.

## Main declarations

- `memorylessOp_injective`, `zero_mem_resolventSet_memorylessOp`, `isMDissipative_memorylessOp`
- `memorylessSemigroup`, `memorylessSemigroup_generator`, `memorylessSemigroup_isComplexLinear`,
  `memorylessSemigroup_complexGenerator`, `wellPosedness_memoryless`

## Source correspondence

* `Suspension-Bridge-Cattaneo-Heat3.tex` (`arXiv:2606.12786v2`):
  - `Lemma 2.6` (L269–456): `memorylessOp_injective`,
    `zero_mem_resolventSet_memorylessOp`, `isMDissipative_memorylessOp`.
  - `Theorem 2.1` (L216–218): `memorylessSemigroup`, `wellPosedness_memoryless`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace TauCeti
open scoped ComplexInnerProductSpace InnerProductSpace NNReal Topology

namespace Papers.arxiv_2606_12786

open scoped H1ZeroGrad H1ZeroMeanGrad MemorylessPhaseSpace

/-! ### 1. Auxiliary Four-Component Hilbert Space and Sesquilinear Form ($\mathcal{L}$, eq. (26)) -/

section LaxMilgramSpace

@[ext]
private structure LaxMilgramSpace (p : BridgeParameters) where
  u : H1ZeroMeanGrad p.L
  φ : H1ZeroMeanGrad p.L
  ψ : H1ZeroGrad p.L
  θ : H1ZeroGrad p.L

private instance instAddCommGroupLaxMilgramSpace (p : BridgeParameters) :
    AddCommGroup (LaxMilgramSpace p) where
  add x y := ⟨x.u + y.u, x.φ + y.φ, x.ψ + y.ψ, x.θ + y.θ⟩
  zero := ⟨0, 0, 0, 0⟩
  neg x := ⟨-x.u, -x.φ, -x.ψ, -x.θ⟩
  sub x y := ⟨x.u - y.u, x.φ - y.φ, x.ψ - y.ψ, x.θ - y.θ⟩
  nsmul n x := ⟨n • x.u, n • x.φ, n • x.ψ, n • x.θ⟩
  zsmul n x := ⟨n • x.u, n • x.φ, n • x.ψ, n • x.θ⟩
  add_assoc _ _ _ := by apply LaxMilgramSpace.ext <;> exact add_assoc _ _ _
  zero_add _ := by apply LaxMilgramSpace.ext <;> exact zero_add _
  add_zero _ := by apply LaxMilgramSpace.ext <;> exact add_zero _
  nsmul_zero _ := by apply LaxMilgramSpace.ext <;> exact zero_nsmul _
  nsmul_succ n _ := by apply LaxMilgramSpace.ext <;> exact succ_nsmul _ n
  sub_eq_add_neg _ _ := by apply LaxMilgramSpace.ext <;> exact sub_eq_add_neg _ _
  zsmul_zero' _ := by apply LaxMilgramSpace.ext <;> exact zero_zsmul _
  zsmul_succ' n _ := by apply LaxMilgramSpace.ext <;> exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n _ := by apply LaxMilgramSpace.ext <;> exact SubNegMonoid.zsmul_neg' n _
  neg_add_cancel _ := by apply LaxMilgramSpace.ext <;> exact neg_add_cancel _
  add_comm _ _ := by apply LaxMilgramSpace.ext <;> exact add_comm _ _

private instance instModuleLaxMilgramSpace (p : BridgeParameters) :
    Module ℂ (LaxMilgramSpace p) where
  smul c x := ⟨c • x.u, c • x.φ, c • x.ψ, c • x.θ⟩
  one_smul _ := by apply LaxMilgramSpace.ext <;> exact one_smul ℂ _
  mul_smul _ _ _ := by apply LaxMilgramSpace.ext <;> exact mul_smul _ _ _
  smul_zero _ := by apply LaxMilgramSpace.ext <;> exact smul_zero _
  smul_add _ _ _ := by apply LaxMilgramSpace.ext <;> exact smul_add _ _ _
  add_smul _ _ _ := by apply LaxMilgramSpace.ext <;> exact add_smul _ _ _
  zero_smul _ := by apply LaxMilgramSpace.ext <;> exact zero_smul ℂ _

@[instance_reducible]
private def laxMilgramCore (p : BridgeParameters) :
    InnerProductSpace.Core ℂ (LaxMilgramSpace p) where
  inner x y :=
    ⟪x.u.deriv, y.u.deriv⟫_ℂ + ⟪x.φ.deriv, y.φ.deriv⟫_ℂ +
    ⟪x.ψ.deriv, y.ψ.deriv⟫_ℂ + ⟪x.θ.deriv, y.θ.deriv⟫_ℂ
  conj_inner_symm x y := by simp only [map_add, inner_conj_symm]
  re_inner_nonneg x := by
    simp only [map_add, ← norm_sq_eq_re_inner (𝕜 := ℂ)]
    positivity
  definite x hx := by
    have hre : RCLike.re (⟪x.u.deriv, x.u.deriv⟫_ℂ + ⟪x.φ.deriv, x.φ.deriv⟫_ℂ +
        ⟪x.ψ.deriv, x.ψ.deriv⟫_ℂ + ⟪x.θ.deriv, x.θ.deriv⟫_ℂ) = 0 := by rw [hx, map_zero]
    simp only [map_add, ← norm_sq_eq_re_inner (𝕜 := ℂ)] at hre
    have hu : x.u.deriv = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by
      nlinarith [sq_nonneg ‖x.u.deriv‖, sq_nonneg ‖x.φ.deriv‖,
        sq_nonneg ‖x.ψ.deriv‖, sq_nonneg ‖x.θ.deriv‖]))
    have hφ : x.φ.deriv = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by
      nlinarith [sq_nonneg ‖x.u.deriv‖, sq_nonneg ‖x.φ.deriv‖,
        sq_nonneg ‖x.ψ.deriv‖, sq_nonneg ‖x.θ.deriv‖]))
    have hψ : x.ψ.deriv = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by
      nlinarith [sq_nonneg ‖x.u.deriv‖, sq_nonneg ‖x.φ.deriv‖,
        sq_nonneg ‖x.ψ.deriv‖, sq_nonneg ‖x.θ.deriv‖]))
    have hθ : x.θ.deriv = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by
      nlinarith [sq_nonneg ‖x.u.deriv‖, sq_nonneg ‖x.φ.deriv‖,
        sq_nonneg ‖x.ψ.deriv‖, sq_nonneg ‖x.θ.deriv‖]))
    exact LaxMilgramSpace.ext
      (H1ZeroMeanGrad.deriv_injective p.hL (hu.trans H1ZeroMeanGrad.deriv_zero.symm))
      (H1ZeroMeanGrad.deriv_injective p.hL (hφ.trans H1ZeroMeanGrad.deriv_zero.symm))
      (H1ZeroGrad.deriv_injective p.hL (hψ.trans H1ZeroGrad.deriv_zero.symm))
      (H1ZeroGrad.deriv_injective p.hL (hθ.trans H1ZeroGrad.deriv_zero.symm))
  add_left x y z := by
    change ⟪(x.u + y.u).deriv, z.u.deriv⟫_ℂ + ⟪(x.φ + y.φ).deriv, z.φ.deriv⟫_ℂ +
        ⟪(x.ψ + y.ψ).deriv, z.ψ.deriv⟫_ℂ + ⟪(x.θ + y.θ).deriv, z.θ.deriv⟫_ℂ = _
    simp only [H1ZeroMeanGrad.deriv_add, H1ZeroGrad.deriv_add, inner_add_left]; ring
  smul_left x y c := by
    change ⟪(c • x.u).deriv, y.u.deriv⟫_ℂ + ⟪(c • x.φ).deriv, y.φ.deriv⟫_ℂ +
        ⟪(c • x.ψ).deriv, y.ψ.deriv⟫_ℂ + ⟪(c • x.θ).deriv, y.θ.deriv⟫_ℂ = _
    simp only [H1ZeroMeanGrad.deriv_smul, H1ZeroGrad.deriv_smul, inner_smul_left]; ring

private instance instNormedAddCommGroupLaxMilgramSpace (p : BridgeParameters) :
    NormedAddCommGroup (LaxMilgramSpace p) :=
  (laxMilgramCore p).toNormedAddCommGroup

private instance instInnerProductSpaceLaxMilgramSpace (p : BridgeParameters) :
    InnerProductSpace ℂ (LaxMilgramSpace p) :=
  InnerProductSpace.ofCore (laxMilgramCore p).toCore

private lemma laxMilgram_norm_sq {p : BridgeParameters} (x : LaxMilgramSpace p) :
    ‖x‖ ^ 2 = ‖x.u.deriv‖ ^ 2 + ‖x.φ.deriv‖ ^ 2 + ‖x.ψ.deriv‖ ^ 2 + ‖x.θ.deriv‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
  change RCLike.re (⟪x.u.deriv, x.u.deriv⟫_ℂ + ⟪x.φ.deriv, x.φ.deriv⟫_ℂ +
      ⟪x.ψ.deriv, x.ψ.deriv⟫_ℂ + ⟪x.θ.deriv, x.θ.deriv⟫_ℂ) = _
  simp only [map_add, ← norm_sq_eq_re_inner (𝕜 := ℂ)]

private lemma laxMilgram_u_deriv_le {p : BridgeParameters} (x : LaxMilgramSpace p) :
    ‖x.u.deriv‖ ≤ ‖x‖ :=
  le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) (by
    rw [laxMilgram_norm_sq]; nlinarith [sq_nonneg ‖x.φ.deriv‖, sq_nonneg ‖x.ψ.deriv‖,
      sq_nonneg ‖x.θ.deriv‖])

private lemma laxMilgram_φ_deriv_le {p : BridgeParameters} (x : LaxMilgramSpace p) :
    ‖x.φ.deriv‖ ≤ ‖x‖ :=
  le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) (by
    rw [laxMilgram_norm_sq]; nlinarith [sq_nonneg ‖x.u.deriv‖, sq_nonneg ‖x.ψ.deriv‖,
      sq_nonneg ‖x.θ.deriv‖])

private lemma laxMilgram_ψ_deriv_le {p : BridgeParameters} (x : LaxMilgramSpace p) :
    ‖x.ψ.deriv‖ ≤ ‖x‖ :=
  le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) (by
    rw [laxMilgram_norm_sq]; nlinarith [sq_nonneg ‖x.u.deriv‖, sq_nonneg ‖x.φ.deriv‖,
      sq_nonneg ‖x.θ.deriv‖])

private lemma laxMilgram_θ_deriv_le {p : BridgeParameters} (x : LaxMilgramSpace p) :
    ‖x.θ.deriv‖ ≤ ‖x‖ :=
  le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) (by
    rw [laxMilgram_norm_sq]; nlinarith [sq_nonneg ‖x.u.deriv‖, sq_nonneg ‖x.φ.deriv‖,
      sq_nonneg ‖x.ψ.deriv‖])

private instance instCompleteSpaceLaxMilgramSpace (p : BridgeParameters) :
    CompleteSpace (LaxMilgramSpace p) := by
  have : Fact (0 < p.L) := ⟨p.hL⟩
  refine Metric.complete_of_cauchySeq_tendsto fun s hs ↦ ?_
  have lip_u : LipschitzWith 1 (fun x : LaxMilgramSpace p ↦ x.u) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, H1ZeroMeanGrad.norm_eq_norm_deriv]
      exact laxMilgram_u_deriv_le (x - y)
  have lip_φ : LipschitzWith 1 (fun x : LaxMilgramSpace p ↦ x.φ) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, H1ZeroMeanGrad.norm_eq_norm_deriv]
      exact laxMilgram_φ_deriv_le (x - y)
  have lip_ψ : LipschitzWith 1 (fun x : LaxMilgramSpace p ↦ x.ψ) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, H1ZeroGrad.norm_eq_norm_deriv]
      exact laxMilgram_ψ_deriv_le (x - y)
  have lip_θ : LipschitzWith 1 (fun x : LaxMilgramSpace p ↦ x.θ) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, H1ZeroGrad.norm_eq_norm_deriv]
      exact laxMilgram_θ_deriv_le (x - y)
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete (lip_u.uniformContinuous.comp_cauchySeq hs)
  obtain ⟨φ, hφ⟩ := cauchySeq_tendsto_of_complete (lip_φ.uniformContinuous.comp_cauchySeq hs)
  obtain ⟨ψ, hψ⟩ := cauchySeq_tendsto_of_complete (lip_ψ.uniformContinuous.comp_cauchySeq hs)
  obtain ⟨θ, hθ⟩ := cauchySeq_tendsto_of_complete (lip_θ.uniformContinuous.comp_cauchySeq hs)
  refine ⟨⟨u, φ, ψ, θ⟩, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero] at hu hφ hψ hθ ⊢
  have hsq : Tendsto (fun n ↦ ‖s n - ⟨u, φ, ψ, θ⟩‖ ^ 2) atTop (𝓝 0) := by
    have hsum : Tendsto (fun n ↦ ‖(s n).u - u‖ ^ 2 + ‖(s n).φ - φ‖ ^ 2 +
        ‖(s n).ψ - ψ‖ ^ 2 + ‖(s n).θ - θ‖ ^ 2) atTop (𝓝 0) := by
      have hu' : Tendsto (fun n ↦ ‖(s n).u - u‖) atTop (𝓝 0) := hu
      have hφ' : Tendsto (fun n ↦ ‖(s n).φ - φ‖) atTop (𝓝 0) := hφ
      have hψ' : Tendsto (fun n ↦ ‖(s n).ψ - ψ‖) atTop (𝓝 0) := hψ
      have hθ' : Tendsto (fun n ↦ ‖(s n).θ - θ‖) atTop (𝓝 0) := hθ
      simpa only [zero_pow two_ne_zero, add_zero] using
        (((hu'.pow 2).add (hφ'.pow 2)).add (hψ'.pow 2)).add (hθ'.pow 2)
    refine hsum.congr fun n ↦ ?_
    rw [laxMilgram_norm_sq, H1ZeroMeanGrad.norm_eq_norm_deriv, H1ZeroMeanGrad.norm_eq_norm_deriv,
      H1ZeroGrad.norm_eq_norm_deriv, H1ZeroGrad.norm_eq_norm_deriv]
    rfl
  have hsqrt : Tendsto (fun n ↦ Real.sqrt (‖s n - ⟨u, φ, ψ, θ⟩‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  simpa only [Real.sqrt_zero] using hsqrt.congr fun n ↦ Real.sqrt_sq (norm_nonneg _)

private def lmUDeriv (p : BridgeParameters) : LaxMilgramSpace p →L[ℂ] L2Interval p.L :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ x.u.deriv
      map_add' := fun _ _ ↦ H1ZeroMeanGrad.deriv_add _ _
      map_smul' := fun _ _ ↦ H1ZeroMeanGrad.deriv_smul _ _ }
    1 (fun x ↦ by
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, one_mul] using laxMilgram_u_deriv_le x)

private def lmUVal (p : BridgeParameters) : LaxMilgramSpace p →L[ℂ] L2Interval p.L :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ x.u.val
      map_add' := fun _ _ ↦ H1ZeroMeanGrad.val_add _ _
      map_smul' := fun _ _ ↦ H1ZeroMeanGrad.val_smul _ _ }
    p.L (fun x ↦ by
      have : Fact (0 < p.L) := ⟨p.hL⟩
      have h1 : ‖x.u.val‖ ≤ p.L * ‖x.u.deriv‖ := by
        simpa only [H1ZeroMeanGrad.norm_eq_norm_deriv] using H1ZeroMeanGrad.norm_val_le x.u
      exact h1.trans (mul_le_mul_of_nonneg_left (laxMilgram_u_deriv_le x) p.hL.le))

private def lmφDeriv (p : BridgeParameters) : LaxMilgramSpace p →L[ℂ] L2Interval p.L :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ x.φ.deriv
      map_add' := fun _ _ ↦ H1ZeroMeanGrad.deriv_add _ _
      map_smul' := fun _ _ ↦ H1ZeroMeanGrad.deriv_smul _ _ }
    1 (fun x ↦ by
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, one_mul] using laxMilgram_φ_deriv_le x)

private def lmφVal (p : BridgeParameters) : LaxMilgramSpace p →L[ℂ] L2Interval p.L :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ x.φ.val
      map_add' := fun _ _ ↦ H1ZeroMeanGrad.val_add _ _
      map_smul' := fun _ _ ↦ H1ZeroMeanGrad.val_smul _ _ }
    p.L (fun x ↦ by
      have : Fact (0 < p.L) := ⟨p.hL⟩
      have h1 : ‖x.φ.val‖ ≤ p.L * ‖x.φ.deriv‖ := by
        simpa only [H1ZeroMeanGrad.norm_eq_norm_deriv] using H1ZeroMeanGrad.norm_val_le x.φ
      exact h1.trans (mul_le_mul_of_nonneg_left (laxMilgram_φ_deriv_le x) p.hL.le))

private def lmψDeriv (p : BridgeParameters) : LaxMilgramSpace p →L[ℂ] L2Interval p.L :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ x.ψ.deriv
      map_add' := fun _ _ ↦ H1ZeroGrad.deriv_add _ _
      map_smul' := fun _ _ ↦ H1ZeroGrad.deriv_smul _ _ }
    1 (fun x ↦ by
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, one_mul] using laxMilgram_ψ_deriv_le x)

private def lmψVal (p : BridgeParameters) : LaxMilgramSpace p →L[ℂ] L2Interval p.L :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ x.ψ.val
      map_add' := fun _ _ ↦ H1ZeroGrad.val_add _ _
      map_smul' := fun _ _ ↦ H1ZeroGrad.val_smul _ _ }
    p.L (fun x ↦ by
      have : Fact (0 < p.L) := ⟨p.hL⟩
      have h1 : ‖x.ψ.val‖ ≤ p.L * ‖x.ψ.deriv‖ := by
        simpa only [H1ZeroGrad.norm_eq_norm_deriv] using H1ZeroGrad.norm_val_le x.ψ
      exact h1.trans (mul_le_mul_of_nonneg_left (laxMilgram_ψ_deriv_le x) p.hL.le))

private def lmθDeriv (p : BridgeParameters) : LaxMilgramSpace p →L[ℂ] L2Interval p.L :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ x.θ.deriv
      map_add' := fun _ _ ↦ H1ZeroGrad.deriv_add _ _
      map_smul' := fun _ _ ↦ H1ZeroGrad.deriv_smul _ _ }
    1 (fun x ↦ by
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, one_mul] using laxMilgram_θ_deriv_le x)

private def lmθVal (p : BridgeParameters) : LaxMilgramSpace p →L[ℂ] L2Interval p.L :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ x.θ.val
      map_add' := fun _ _ ↦ H1ZeroGrad.val_add _ _
      map_smul' := fun _ _ ↦ H1ZeroGrad.val_smul _ _ }
    p.L (fun x ↦ by
      have : Fact (0 < p.L) := ⟨p.hL⟩
      have h1 : ‖x.θ.val‖ ≤ p.L * ‖x.θ.deriv‖ := by
        simpa only [H1ZeroGrad.norm_eq_norm_deriv] using H1ZeroGrad.norm_val_le x.θ
      exact h1.trans (mul_le_mul_of_nonneg_left (laxMilgram_θ_deriv_le x) p.hL.le))

private def sesqOfCLM {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (T₁ T₂ : V →L[ℂ] H) :
    V →L⋆[ℂ] V →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (innerSL ℂ (T₁ u)).comp T₂
      map_add' := fun u₁ u₂ ↦ by ext v; simp [map_add]
      map_smul' := fun c u ↦ by ext v; simp [map_smul] }
    (‖T₁‖ * ‖T₂‖)
    (fun u ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ by
      change ‖⟪T₁ u, T₂ v⟫_ℂ‖ ≤ ‖T₁‖ * ‖T₂‖ * ‖u‖ * ‖v‖
      calc ‖⟪T₁ u, T₂ v⟫_ℂ‖ ≤ ‖T₁ u‖ * ‖T₂ v‖ := norm_inner_le_norm _ _
        _ ≤ (‖T₁‖ * ‖u‖) * (‖T₂‖ * ‖v‖) :=
          mul_le_mul (T₁.le_opNorm u) (T₂.le_opNorm v) (norm_nonneg _) (by positivity)
        _ = ‖T₁‖ * ‖T₂‖ * ‖u‖ * ‖v‖ := by ring)

private def lmWeightθ (p : BridgeParameters) : ℝ := p.m ^ 2 * p.L ^ 2 / p.κ

private lemma lmWeightθ_pos (p : BridgeParameters) : 0 < lmWeightθ p :=
  div_pos (mul_pos (sq_pos_of_ne_zero p.hm) (sq_pos_of_pos p.hL)) p.hκ

private def mlSesqForm (p : BridgeParameters) :
    LaxMilgramSpace p →L⋆[ℂ] LaxMilgramSpace p →L[ℂ] ℂ :=
  (p.α : ℂ) • sesqOfCLM (lmUDeriv p) (lmUDeriv p) +
  (p.β : ℂ) • sesqOfCLM (lmφVal p - lmUVal p) (lmφVal p - lmUVal p) +
  (p.κ : ℂ) • sesqOfCLM (lmφDeriv p + lmψVal p) (lmφDeriv p + lmψVal p) -
  (p.m : ℂ) • sesqOfCLM (lmθVal p) (lmφDeriv p + lmψVal p) +
  (p.b : ℂ) • sesqOfCLM (lmψDeriv p) (lmψDeriv p) +
  (lmWeightθ p : ℂ) • sesqOfCLM (lmθDeriv p) (lmθDeriv p)

private lemma mlSesqForm_apply (p : BridgeParameters) (x y : LaxMilgramSpace p) :
    mlSesqForm p x y =
      (p.α : ℂ) * ⟪x.u.deriv, y.u.deriv⟫_ℂ +
      (p.β : ℂ) * ⟪x.φ.val - x.u.val, y.φ.val - y.u.val⟫_ℂ +
      (p.κ : ℂ) * ⟪x.φ.deriv + x.ψ.val, y.φ.deriv + y.ψ.val⟫_ℂ -
      (p.m : ℂ) * ⟪x.θ.val, y.φ.deriv + y.ψ.val⟫_ℂ +
      (p.b : ℂ) * ⟪x.ψ.deriv, y.ψ.deriv⟫_ℂ +
      (lmWeightθ p : ℂ) * ⟪x.θ.deriv, y.θ.deriv⟫_ℂ := by
  rfl

private def mlCoerConst (p : BridgeParameters) : ℝ :=
  min (min p.α (min (min (p.κ / 4) (p.b / (4 * p.L ^ 2))) (p.b / 2))) (lmWeightθ p / 2)

private lemma mlCoerConst_pos (p : BridgeParameters) : 0 < mlCoerConst p := by
  have hL : 0 < p.L := p.hL
  have hκ : 0 < p.κ := p.hκ
  have hb : 0 < p.b := p.hb
  have hw : 0 < lmWeightθ p := lmWeightθ_pos p
  have hα : 0 < p.α := p.hα
  dsimp only [mlCoerConst]
  exact lt_min (lt_min hα (lt_min (lt_min (by positivity) (by positivity)) (by positivity)))
    (by positivity)

private lemma mlSesqForm_coercive (p : BridgeParameters) (x : LaxMilgramSpace p) :
    mlCoerConst p * ‖x‖ ^ 2 ≤ (mlSesqForm p x x).re := by
  have : Fact (0 < p.L) := ⟨p.hL⟩
  rw [mlSesqForm_apply, laxMilgram_norm_sq]
  simp only [Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul]
  have hn1 : (⟪x.u.deriv, x.u.deriv⟫_ℂ).re = ‖x.u.deriv‖ ^ 2 := by
    rw [← RCLike.re_eq_complex_re, ← norm_sq_eq_re_inner (𝕜 := ℂ)]
  have hn2 : (⟪x.φ.val - x.u.val, x.φ.val - x.u.val⟫_ℂ).re = ‖x.φ.val - x.u.val‖ ^ 2 := by
    rw [← RCLike.re_eq_complex_re, ← norm_sq_eq_re_inner (𝕜 := ℂ)]
  have hn3 : (⟪x.φ.deriv + x.ψ.val, x.φ.deriv + x.ψ.val⟫_ℂ).re = ‖x.φ.deriv + x.ψ.val‖ ^ 2 := by
    rw [← RCLike.re_eq_complex_re, ← norm_sq_eq_re_inner (𝕜 := ℂ)]
  have hn4 : (⟪x.ψ.deriv, x.ψ.deriv⟫_ℂ).re = ‖x.ψ.deriv‖ ^ 2 := by
    rw [← RCLike.re_eq_complex_re, ← norm_sq_eq_re_inner (𝕜 := ℂ)]
  have hn5 : (⟪x.θ.deriv, x.θ.deriv⟫_ℂ).re = ‖x.θ.deriv‖ ^ 2 := by
    rw [← RCLike.re_eq_complex_re, ← norm_sq_eq_re_inner (𝕜 := ℂ)]
  rw [hn1, hn2, hn3, hn4, hn5]
  have hcs : p.m * (⟪x.θ.val, x.φ.deriv + x.ψ.val⟫_ℂ).re ≤
      |p.m| * ‖x.θ.val‖ * ‖x.φ.deriv + x.ψ.val‖ := by
    calc p.m * (⟪x.θ.val, x.φ.deriv + x.ψ.val⟫_ℂ).re
        ≤ |p.m * (⟪x.θ.val, x.φ.deriv + x.ψ.val⟫_ℂ).re| := le_abs_self _
      _ = |p.m| * |(⟪x.θ.val, x.φ.deriv + x.ψ.val⟫_ℂ).re| := abs_mul _ _
      _ ≤ |p.m| * ‖⟪x.θ.val, x.φ.deriv + x.ψ.val⟫_ℂ‖ :=
          mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (abs_nonneg _)
      _ ≤ |p.m| * (‖x.θ.val‖ * ‖x.φ.deriv + x.ψ.val‖) :=
          mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (abs_nonneg _)
      _ = |p.m| * ‖x.θ.val‖ * ‖x.φ.deriv + x.ψ.val‖ := by ring
  have hyoung : |p.m| * ‖x.θ.val‖ * ‖x.φ.deriv + x.ψ.val‖ ≤
      (p.κ / 2) * ‖x.φ.deriv + x.ψ.val‖ ^ 2 + (p.m ^ 2 / (2 * p.κ)) * ‖x.θ.val‖ ^ 2 := by
    have hsq := sq_nonneg (Real.sqrt (p.κ / 2) * ‖x.φ.deriv + x.ψ.val‖ -
      (|p.m| / Real.sqrt (2 * p.κ)) * ‖x.θ.val‖)
    have h1 : (Real.sqrt (p.κ / 2)) ^ 2 = p.κ / 2 := Real.sq_sqrt (by positivity [p.hκ])
    have h2 : (|p.m| / Real.sqrt (2 * p.κ)) ^ 2 = p.m ^ 2 / (2 * p.κ) := by
      rw [div_pow, sq_abs, Real.sq_sqrt (by positivity [p.hκ])]
    have h3 : 2 * Real.sqrt (p.κ / 2) * (|p.m| / Real.sqrt (2 * p.κ)) = |p.m| := by
      have hne : Real.sqrt (2 * p.κ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity [p.hκ])).ne'
      have hrel : 2 * Real.sqrt (p.κ / 2) = Real.sqrt (2 * p.κ) := by
        refine (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp ?_
        rw [mul_pow, h1, Real.sq_sqrt (by positivity [p.hκ])]; ring
      rw [mul_div_assoc', hrel, mul_comm, mul_div_cancel_right₀ _ hne]
    have hexp : (Real.sqrt (p.κ / 2) * ‖x.φ.deriv + x.ψ.val‖ -
        (|p.m| / Real.sqrt (2 * p.κ)) * ‖x.θ.val‖) ^ 2 =
        (p.κ / 2) * ‖x.φ.deriv + x.ψ.val‖ ^ 2 + (p.m ^ 2 / (2 * p.κ)) * ‖x.θ.val‖ ^ 2 -
        |p.m| * ‖x.θ.val‖ * ‖x.φ.deriv + x.ψ.val‖ := by
      linear_combination ‖x.φ.deriv + x.ψ.val‖ ^ 2 * h1 + ‖x.θ.val‖ ^ 2 * h2 -
        ‖x.φ.deriv + x.ψ.val‖ * ‖x.θ.val‖ * h3
    linarith
  have hθp : ‖x.θ.val‖ ^ 2 ≤ p.L ^ 2 * ‖x.θ.deriv‖ ^ 2 := by
    have h := H1ZeroGrad.norm_val_le x.θ
    rw [H1ZeroGrad.norm_eq_norm_deriv] at h
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h 2
  have hθw : (p.m ^ 2 / (2 * p.κ)) * ‖x.θ.val‖ ^ 2 ≤ (lmWeightθ p / 2) * ‖x.θ.deriv‖ ^ 2 := by
    have hcoeff : p.m ^ 2 / (2 * p.κ) * p.L ^ 2 = lmWeightθ p / 2 := by
      dsimp only [lmWeightθ]; ring
    have hmul := mul_le_mul_of_nonneg_left hθp (by positivity [p.hκ] : 0 ≤ p.m ^ 2 / (2 * p.κ))
    calc (p.m ^ 2 / (2 * p.κ)) * ‖x.θ.val‖ ^ 2
        ≤ (p.m ^ 2 / (2 * p.κ)) * (p.L ^ 2 * ‖x.θ.deriv‖ ^ 2) := hmul
      _ = (lmWeightθ p / 2) * ‖x.θ.deriv‖ ^ 2 := by rw [← mul_assoc, hcoeff]
  have hφ_tri :
      ‖x.φ.deriv‖ ^ 2 ≤ 2 * ‖x.φ.deriv + x.ψ.val‖ ^ 2 + 2 * p.L ^ 2 * ‖x.ψ.deriv‖ ^ 2 := by
    have h1 : ‖x.φ.deriv‖ ≤ ‖x.φ.deriv + x.ψ.val‖ + ‖x.ψ.val‖ := by
      simpa only [add_sub_cancel_right] using norm_sub_le (x.φ.deriv + x.ψ.val) x.ψ.val
    have hψp : ‖x.ψ.val‖ ^ 2 ≤ p.L ^ 2 * ‖x.ψ.deriv‖ ^ 2 := by
      have h := H1ZeroGrad.norm_val_le x.ψ
      rw [H1ZeroGrad.norm_eq_norm_deriv] at h
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h 2
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) h1 2,
      sq_nonneg (‖x.φ.deriv + x.ψ.val‖ - ‖x.ψ.val‖)]
  let cφ : ℝ := min (p.κ / 4) (p.b / (4 * p.L ^ 2))
  have hcφ_nn : 0 ≤ cφ := le_min (by positivity [p.hκ]) (by positivity [p.hb, p.hL])
  have hcφ_1 : 2 * cφ ≤ p.κ / 2 := by linarith [min_le_left (p.κ / 4) (p.b / (4 * p.L ^ 2))]
  have hcφ_2 : 2 * cφ * p.L ^ 2 ≤ p.b / 2 := by
    have hle : cφ ≤ p.b / (4 * p.L ^ 2) := min_le_right _ _
    have hmul := mul_le_mul_of_nonneg_right hle (by positivity [p.hL] : 0 ≤ 2 * p.L ^ 2)
    have hsimp : p.b / (4 * p.L ^ 2) * (2 * p.L ^ 2) = p.b / 2 := by
      field_simp [p.hL.ne']; ring
    linarith
  have hφ_bound : cφ * ‖x.φ.deriv‖ ^ 2 ≤
      (p.κ / 2) * ‖x.φ.deriv + x.ψ.val‖ ^ 2 + (p.b / 2) * ‖x.ψ.deriv‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hφ_tri hcφ_nn
    have h2 := mul_le_mul_of_nonneg_right hcφ_1 (sq_nonneg ‖x.φ.deriv + x.ψ.val‖)
    have h3 := mul_le_mul_of_nonneg_right hcφ_2 (sq_nonneg ‖x.ψ.deriv‖)
    nlinarith
  have hc_u : mlCoerConst p ≤ p.α := (min_le_left _ _).trans (min_le_left _ _)
  have hc_φ : mlCoerConst p ≤ cφ :=
    (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hc_ψ : mlCoerConst p ≤ p.b / 2 :=
    (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hc_θ : mlCoerConst p ≤ lmWeightθ p / 2 := min_le_right _ _
  have hβ_nn : 0 ≤ p.β * ‖x.φ.val - x.u.val‖ ^ 2 := mul_nonneg p.hβ.le (sq_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_right hc_u (sq_nonneg ‖x.u.deriv‖),
    mul_le_mul_of_nonneg_right hc_φ (sq_nonneg ‖x.φ.deriv‖),
    mul_le_mul_of_nonneg_right hc_ψ (sq_nonneg ‖x.ψ.deriv‖),
    mul_le_mul_of_nonneg_right hc_θ (sq_nonneg ‖x.θ.deriv‖)]

private def mlRhsFunc (p : BridgeParameters) (F : MemorylessPhaseSpace p) :
    StrongDual ℂ (LaxMilgramSpace p) :=
  -(p.ρ : ℂ) • (innerSL ℂ (F.v : L2Interval p.L)).comp (lmUVal p) -
  (p.γ : ℂ) • (innerSL ℂ F.u.val).comp (lmUVal p) -
  (p.ρ₁ : ℂ) • (innerSL ℂ (F.Φ : L2Interval p.L)).comp (lmφVal p) -
  (p.ρ₂ : ℂ) • (innerSL ℂ F.Ψ).comp (lmψVal p) -
  ((lmWeightθ p * p.σ * p.m : ℝ) : ℂ) • (innerSL ℂ (F.φ.deriv + F.ψ.val)).comp (lmθVal p) -
  ((lmWeightθ p * p.σ * p.ρ₃ : ℝ) : ℂ) • (innerSL ℂ F.θ).comp (lmθVal p) -
  ((lmWeightθ p * p.τ : ℝ) : ℂ) • (innerSL ℂ F.q).comp (lmθDeriv p)

private lemma mlRhsFunc_apply (p : BridgeParameters) (F : MemorylessPhaseSpace p)
    (y : LaxMilgramSpace p) :
    mlRhsFunc p F y =
      -(p.ρ : ℂ) * ⟪(F.v : L2Interval p.L), y.u.val⟫_ℂ -
      (p.γ : ℂ) * ⟪F.u.val, y.u.val⟫_ℂ -
      (p.ρ₁ : ℂ) * ⟪(F.Φ : L2Interval p.L), y.φ.val⟫_ℂ -
      (p.ρ₂ : ℂ) * ⟪F.Ψ, y.ψ.val⟫_ℂ -
      ((lmWeightθ p * p.σ * p.m : ℝ) : ℂ) * ⟪F.φ.deriv + F.ψ.val, y.θ.val⟫_ℂ -
      ((lmWeightθ p * p.σ * p.ρ₃ : ℝ) : ℂ) * ⟪F.θ, y.θ.val⟫_ℂ -
      ((lmWeightθ p * p.τ : ℝ) : ℂ) * ⟪F.q, y.θ.deriv⟫_ℂ := by
  change (((((-(p.ρ : ℂ) * ⟪(F.v : L2Interval p.L), y.u.val⟫_ℂ -
      (p.γ : ℂ) * ⟪F.u.val, y.u.val⟫_ℂ) -
      (p.ρ₁ : ℂ) * ⟪(F.Φ : L2Interval p.L), y.φ.val⟫_ℂ) -
      (p.ρ₂ : ℂ) * ⟪F.Ψ, y.ψ.val⟫_ℂ) -
      ((lmWeightθ p * p.σ * p.m : ℝ) : ℂ) * ⟪F.φ.deriv + F.ψ.val, y.θ.val⟫_ℂ) -
      ((lmWeightθ p * p.σ * p.ρ₃ : ℝ) : ℂ) * ⟪F.θ, y.θ.val⟫_ℂ) -
      ((lmWeightθ p * p.τ : ℝ) : ℂ) * ⟪F.q, y.θ.deriv⟫_ℂ = _
  ring

private def mlRhsBoundConst (p : BridgeParameters) : ℝ :=
  p.ρ * (Real.sqrt p.ρ)⁻¹ * p.L +
  p.γ * (p.L * (Real.sqrt p.α)⁻¹) * p.L +
  p.ρ₁ * (Real.sqrt p.ρ₁)⁻¹ * p.L +
  p.ρ₂ * (Real.sqrt p.ρ₂)⁻¹ * p.L +
  |lmWeightθ p * p.σ * p.m| * (Real.sqrt p.κ)⁻¹ * p.L +
  (lmWeightθ p * p.σ * p.ρ₃) * (Real.sqrt p.ρ₃)⁻¹ * p.L +
  (lmWeightθ p * p.τ) * (Real.sqrt p.τ)⁻¹

private lemma mlRhsBoundConst_nonneg (p : BridgeParameters) : 0 ≤ mlRhsBoundConst p := by
  dsimp only [mlRhsBoundConst]
  have := p.hρ; have := p.hγ; have := p.hα; have := p.hρ₁; have := p.hρ₂
  have := p.hL; have := p.hκ; have := p.hσ; have := p.hρ₃; have := p.hτ
  have := lmWeightθ_pos p
  positivity

private lemma norm_mlRhsFunc_le (p : BridgeParameters) (F : MemorylessPhaseSpace p) :
    ‖mlRhsFunc p F‖ ≤ mlRhsBoundConst p * ‖F‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (mlRhsBoundConst_nonneg p) (norm_nonneg F)) fun y ↦ ?_
  rw [mlRhsFunc_apply]
  have hy_uv : ‖y.u.val‖ ≤ p.L * ‖y‖ := by
    have hL : ‖lmUVal p‖ ≤ p.L := LinearMap.mkContinuous_norm_le _ p.hL.le _
    exact ((lmUVal p).le_opNorm y).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg y))
  have hy_φv : ‖y.φ.val‖ ≤ p.L * ‖y‖ := by
    have hL : ‖lmφVal p‖ ≤ p.L := LinearMap.mkContinuous_norm_le _ p.hL.le _
    exact ((lmφVal p).le_opNorm y).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg y))
  have hy_ψv : ‖y.ψ.val‖ ≤ p.L * ‖y‖ := by
    have hL : ‖lmψVal p‖ ≤ p.L := LinearMap.mkContinuous_norm_le _ p.hL.le _
    exact ((lmψVal p).le_opNorm y).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg y))
  have hy_θv : ‖y.θ.val‖ ≤ p.L * ‖y‖ := by
    have hL : ‖lmθVal p‖ ≤ p.L := LinearMap.mkContinuous_norm_le _ p.hL.le _
    exact ((lmθVal p).le_opNorm y).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg y))
  have hy_θd : ‖y.θ.deriv‖ ≤ ‖y‖ := laxMilgram_θ_deriv_le y
  have hb1 : ‖-(p.ρ : ℂ) * ⟪(F.v : L2Interval p.L), y.u.val⟫_ℂ‖ ≤
      p.ρ * (Real.sqrt p.ρ)⁻¹ * p.L * ‖F‖ * ‖y‖ := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg p.hρ.le]
    have h := (norm_inner_le_norm (𝕜 := ℂ) (F.v : L2Interval p.L) y.u.val).trans
      (mul_le_mul (MemorylessPhaseSpace.norm_v_le F) hy_uv (norm_nonneg _)
        (by positivity [p.hρ]))
    nlinarith [p.hρ]
  have hb2 : ‖(p.γ : ℂ) * ⟪F.u.val, y.u.val⟫_ℂ‖ ≤
      p.γ * (p.L * (Real.sqrt p.α)⁻¹) * p.L * ‖F‖ * ‖y‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg p.hγ.le]
    have h := (norm_inner_le_norm (𝕜 := ℂ) F.u.val y.u.val).trans
      (mul_le_mul (MemorylessPhaseSpace.norm_u_val_le F) hy_uv (norm_nonneg _)
        (by positivity [p.hL, p.hα]))
    nlinarith [p.hγ]
  have hb3 : ‖(p.ρ₁ : ℂ) * ⟪(F.Φ : L2Interval p.L), y.φ.val⟫_ℂ‖ ≤
      p.ρ₁ * (Real.sqrt p.ρ₁)⁻¹ * p.L * ‖F‖ * ‖y‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg p.hρ₁.le]
    have h := (norm_inner_le_norm (𝕜 := ℂ) (F.Φ : L2Interval p.L) y.φ.val).trans
      (mul_le_mul (MemorylessPhaseSpace.norm_Φ_le F) hy_φv (norm_nonneg _)
        (by positivity [p.hρ₁]))
    nlinarith [p.hρ₁]
  have hb4 : ‖(p.ρ₂ : ℂ) * ⟪F.Ψ, y.ψ.val⟫_ℂ‖ ≤
      p.ρ₂ * (Real.sqrt p.ρ₂)⁻¹ * p.L * ‖F‖ * ‖y‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg p.hρ₂.le]
    have h := (norm_inner_le_norm (𝕜 := ℂ) F.Ψ y.ψ.val).trans
      (mul_le_mul (MemorylessPhaseSpace.norm_Ψ_le F) hy_ψv (norm_nonneg _)
        (by positivity [p.hρ₂]))
    nlinarith [p.hρ₂]
  have hb5 : ‖((lmWeightθ p * p.σ * p.m : ℝ) : ℂ) * ⟪F.φ.deriv + F.ψ.val, y.θ.val⟫_ℂ‖ ≤
      |lmWeightθ p * p.σ * p.m| * (Real.sqrt p.κ)⁻¹ * p.L * ‖F‖ * ‖y‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h := (norm_inner_le_norm (𝕜 := ℂ) (F.φ.deriv + F.ψ.val) y.θ.val).trans
      (mul_le_mul (MemorylessPhaseSpace.norm_φ_deriv_add_ψ_le F) hy_θv (norm_nonneg _)
        (by positivity [p.hκ]))
    nlinarith [abs_nonneg (lmWeightθ p * p.σ * p.m)]
  have hb6 : ‖((lmWeightθ p * p.σ * p.ρ₃ : ℝ) : ℂ) * ⟪F.θ, y.θ.val⟫_ℂ‖ ≤
      (lmWeightθ p * p.σ * p.ρ₃) * (Real.sqrt p.ρ₃)⁻¹ * p.L * ‖F‖ * ‖y‖ := by
    have hpos : 0 ≤ lmWeightθ p * p.σ * p.ρ₃ := by
      have := lmWeightθ_pos p; have := p.hσ; have := p.hρ₃; positivity
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos]
    have h := (norm_inner_le_norm (𝕜 := ℂ) F.θ y.θ.val).trans
      (mul_le_mul (MemorylessPhaseSpace.norm_θ_le F) hy_θv (norm_nonneg _)
        (by positivity [p.hρ₃]))
    nlinarith [hpos]
  have hb7 : ‖((lmWeightθ p * p.τ : ℝ) : ℂ) * ⟪F.q, y.θ.deriv⟫_ℂ‖ ≤
      (lmWeightθ p * p.τ) * (Real.sqrt p.τ)⁻¹ * ‖F‖ * ‖y‖ := by
    have hpos : 0 ≤ lmWeightθ p * p.τ := by
      have := lmWeightθ_pos p; have := p.hτ; positivity
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos]
    have h := (norm_inner_le_norm (𝕜 := ℂ) F.q y.θ.deriv).trans
      (mul_le_mul (MemorylessPhaseSpace.norm_q_le F) hy_θd (norm_nonneg _)
        (by positivity [p.hτ]))
    nlinarith [hpos]
  have htri : ∀ a b c d e f g : ℂ,
      ‖a - b - c - d - e - f - g‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ + ‖f‖ + ‖g‖ :=
    fun a b c d e f g ↦ by
      calc ‖a - b - c - d - e - f - g‖
          ≤ ‖a - b - c - d - e - f‖ + ‖g‖ := norm_sub_le _ _
        _ ≤ ‖a - b - c - d - e‖ + ‖f‖ + ‖g‖ := by linarith [norm_sub_le (a - b - c - d - e) f]
        _ ≤ ‖a - b - c - d‖ + ‖e‖ + ‖f‖ + ‖g‖ := by linarith [norm_sub_le (a - b - c - d) e]
        _ ≤ ‖a - b - c‖ + ‖d‖ + ‖e‖ + ‖f‖ + ‖g‖ := by linarith [norm_sub_le (a - b - c) d]
        _ ≤ ‖a - b‖ + ‖c‖ + ‖d‖ + ‖e‖ + ‖f‖ + ‖g‖ := by linarith [norm_sub_le (a - b) c]
        _ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ + ‖f‖ + ‖g‖ := by linarith [norm_sub_le a b]
  refine (htri _ _ _ _ _ _ _).trans ?_
  have hrhs : mlRhsBoundConst p * ‖F‖ * ‖y‖ =
      p.ρ * (Real.sqrt p.ρ)⁻¹ * p.L * ‖F‖ * ‖y‖ +
      p.γ * (p.L * (Real.sqrt p.α)⁻¹) * p.L * ‖F‖ * ‖y‖ +
      p.ρ₁ * (Real.sqrt p.ρ₁)⁻¹ * p.L * ‖F‖ * ‖y‖ +
      p.ρ₂ * (Real.sqrt p.ρ₂)⁻¹ * p.L * ‖F‖ * ‖y‖ +
      |lmWeightθ p * p.σ * p.m| * (Real.sqrt p.κ)⁻¹ * p.L * ‖F‖ * ‖y‖ +
      (lmWeightθ p * p.σ * p.ρ₃) * (Real.sqrt p.ρ₃)⁻¹ * p.L * ‖F‖ * ‖y‖ +
      (lmWeightθ p * p.τ) * (Real.sqrt p.τ)⁻¹ * ‖F‖ * ‖y‖ := by
    dsimp only [mlRhsBoundConst]; ring
  linarith

end LaxMilgramSpace

/-! ### 2. Injectivity, Surjectivity, and $0 \in \rho(\mathcal{A}_1)$ -/

section Maximality

private lemma wp_ibp_zeroGrad_zeroMean {L : ℝ} (u : H1ZeroGrad L) (v : H1ZeroMeanGrad L) :
    ⟪u.deriv, v.val⟫_ℂ = -⟪u.val, v.deriv⟫_ℂ := by
  simpa only [← H1ZeroGrad.deriv_def, ← H1ZeroGrad.val_def, ← H1ZeroMeanGrad.val_def,
    ← H1ZeroMeanGrad.deriv_def] using
    W12Complex.inner_deriv_value_eq_neg_of_mem_w12ZeroSubmodule_left u.toW12.2 v.toW12.1

private lemma wp_ibp_w12_zeroGrad {L : ℝ} (u : H1Interval L) (v : H1ZeroGrad L) :
    ⟪W12Complex.deriv u, v.val⟫_ℂ = -⟪W12Complex.value u, v.deriv⟫_ℂ := by
  simpa only [← H1ZeroGrad.val_def, ← H1ZeroGrad.deriv_def] using
    W12Complex.inner_deriv_value_eq_neg_of_mem_w12ZeroSubmodule_right u v.toW12.2

private lemma wp_h1ZeroGrad_deriv_mem_zeroMean {L : ℝ} (u : H1ZeroGrad L) :
    u.deriv ∈ zeroMeanL2Submodule 0 L := by
  rw [H1ZeroGrad.deriv_def]
  exact W12Complex.deriv_mem_zeroMeanL2Submodule_of_mem_w12ZeroSubmodule u.toW12.2

private lemma wp_h1ZeroMeanGrad_val_mem_zeroMean {L : ℝ} (u : H1ZeroMeanGrad L) :
    u.val ∈ zeroMeanL2Submodule 0 L := by
  rw [← H1ZeroMeanGrad.valZeroMean_coe]
  exact u.valZeroMean.2

private lemma eq_zero_of_smul_inv_eq_zero {E : Type*} [AddCommGroup E] [Module ℂ E]
    {r : ℝ} (hr : r ≠ 0) {x : E} (h : (r⁻¹ : ℂ) • x = 0) : x = 0 := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have h1 := congrArg (fun w : E ↦ (r : ℂ) • w) h
  simpa only [smul_smul, mul_inv_cancel₀ hrC, one_smul, smul_zero] using h1

/-- Injectivity of $\mathcal{A}_1 : \mathcal{D}(\mathcal{A}_1) \to \mathcal{H}_1$. -/
theorem memorylessOp_injective (p : BridgeParameters) :
    Function.Injective (memorylessOp p) := by
  suffices h0 : ∀ U : (memorylessOp p).domain, memorylessOp p U = 0 → U = 0 by
    intro U V hUV
    exact sub_eq_zero.mp (h0 (U - V) (by rw [LinearPMap.map_sub, hUV, sub_self]))
  intro U hU
  set Uv : MemorylessPhaseSpace p := (U : MemorylessPhaseSpace p)
  have hdiss : -p.γ * ‖(Uv.v : L2Interval p.L)‖ ^ 2 - p.σ * ‖Uv.q‖ ^ 2 = 0 := by
    rw [← re_inner_memorylessOp p U, hU, inner_zero_left, Complex.zero_re]
  have hv_norm0 : ‖(Uv.v : L2Interval p.L)‖ = 0 :=
    sq_eq_zero_iff.mp ((mul_eq_zero.mp (by
      nlinarith [p.hγ.le, p.hσ.le, sq_nonneg ‖(Uv.v : L2Interval p.L)‖,
        sq_nonneg ‖Uv.q‖])).resolve_left p.hγ.ne')
  have hq_norm0 : ‖Uv.q‖ = 0 :=
    sq_eq_zero_iff.mp ((mul_eq_zero.mp (by
      nlinarith [p.hγ.le, p.hσ.le, sq_nonneg ‖(Uv.v : L2Interval p.L)‖,
        sq_nonneg ‖Uv.q‖])).resolve_left p.hσ.ne')
  have hv0 : Uv.v = 0 := Subtype.ext (norm_eq_zero.mp hv_norm0)
  have hq0 : Uv.q = 0 := norm_eq_zero.mp hq_norm0
  have hΦ_dom : domΦH1 U = 0 := by
    simpa only [memorylessOp_φ, MemorylessPhaseSpace.zero_φ] using
      congrArg MemorylessPhaseSpace.φ hU
  have hΦ0 : Uv.Φ = 0 := by
    rw [← domΦH1_valZeroMean U, hΦ_dom]
    exact Subtype.ext (by rw [H1ZeroMeanGrad.valZeroMean_coe, H1ZeroMeanGrad.val_zero]; rfl)
  have hΨ_dom : domΨH1 U = 0 := by
    simpa only [memorylessOp_ψ, MemorylessPhaseSpace.zero_ψ] using
      congrArg MemorylessPhaseSpace.ψ hU
  have hΨ0 : Uv.Ψ = 0 := by rw [← domΨH1_val U, hΨ_dom, H1ZeroGrad.val_zero]
  have hθ_der0 : (domθH1 U).deriv = 0 := by
    have hq_raw : -(p.σ : ℂ) • Uv.q - (domθH1 U).deriv = 0 :=
      eq_zero_of_smul_inv_eq_zero p.hτ.ne'
        (by simpa only [memorylessOp_q, MemorylessPhaseSpace.zero_q] using
          congrArg MemorylessPhaseSpace.q hU)
    simpa only [hq0, smul_zero, zero_sub, neg_eq_zero] using hq_raw
  have hθ_dom : domθH1 U = 0 :=
    H1ZeroGrad.deriv_injective p.hL (hθ_der0.trans H1ZeroGrad.deriv_zero.symm)
  have hθ0 : Uv.θ = 0 := by rw [← domθH1_val U, hθ_dom, H1ZeroGrad.val_zero]
  have hv_raw : (p.α : ℂ) • (domUxH1 U).deriv + (p.β : ℂ) • (Uv.φ.val - Uv.u.val) = 0 := by
    have h := eq_zero_of_smul_inv_eq_zero p.hρ.ne'
      (by simpa only [memorylessOp_v, MemorylessPhaseSpace.zero_v, ZeroMemClass.coe_zero] using
        congrArg (fun x : MemorylessPhaseSpace p ↦ (x.v : L2Interval p.L)) hU)
    simpa only [Uv, hv0, ZeroMemClass.coe_zero, smul_zero, sub_zero] using h
  have hΦ_raw : (p.κ : ℂ) • ((domφxH1 U).deriv + Uv.ψ.deriv) -
      (p.β : ℂ) • (Uv.φ.val - Uv.u.val) = 0 := by
    have h := eq_zero_of_smul_inv_eq_zero p.hρ₁.ne'
      (by simpa only [memorylessOp_Φ, MemorylessPhaseSpace.zero_Φ, ZeroMemClass.coe_zero] using
        congrArg (fun x : MemorylessPhaseSpace p ↦ (x.Φ : L2Interval p.L)) hU)
    simpa only [Uv, hθ_der0, smul_zero, sub_zero] using h
  have hΨ_raw : (p.b : ℂ) • W12Complex.deriv (domψxW12 U) -
      (p.κ : ℂ) • (Uv.φ.deriv + Uv.ψ.val) = 0 := by
    have h := eq_zero_of_smul_inv_eq_zero p.hρ₂.ne'
      (by simpa only [memorylessOp_Ψ, MemorylessPhaseSpace.zero_Ψ] using
        congrArg MemorylessPhaseSpace.Ψ hU)
    simpa only [Uv, hθ0, smul_zero, add_zero] using h
  have hp1 : -(p.α : ℂ) * ⟪Uv.u.deriv, Uv.u.deriv⟫_ℂ +
      (p.β : ℂ) * ⟪Uv.φ.val - Uv.u.val, Uv.u.val⟫_ℂ = 0 := by
    have h0 : ⟪(p.α : ℂ) • (domUxH1 U).deriv + (p.β : ℂ) • (Uv.φ.val - Uv.u.val), Uv.u.val⟫_ℂ =
        0 := by rw [hv_raw, inner_zero_left]
    rw [inner_add_left, inner_smul_left, inner_smul_left, Complex.conj_ofReal, Complex.conj_ofReal,
      wp_ibp_zeroGrad_zeroMean, domUxH1_val] at h0
    linear_combination h0
  have hp2 : -(p.κ : ℂ) * ⟪Uv.φ.deriv + Uv.ψ.val, Uv.φ.deriv⟫_ℂ -
      (p.β : ℂ) * ⟪Uv.φ.val - Uv.u.val, Uv.φ.val⟫_ℂ = 0 := by
    have h0 : ⟪(p.κ : ℂ) • ((domφxH1 U).deriv + Uv.ψ.deriv) - (p.β : ℂ) • (Uv.φ.val - Uv.u.val),
        Uv.φ.val⟫_ℂ = 0 := by rw [hΦ_raw, inner_zero_left]
    rw [inner_sub_left, inner_smul_left, inner_add_left, inner_smul_left, Complex.conj_ofReal,
      Complex.conj_ofReal, wp_ibp_zeroGrad_zeroMean (domφxH1 U),
      wp_ibp_zeroGrad_zeroMean Uv.ψ, domφxH1_val] at h0
    rw [inner_add_left]
    linear_combination h0
  have hp3 : -(p.b : ℂ) * ⟪Uv.ψ.deriv, Uv.ψ.deriv⟫_ℂ -
      (p.κ : ℂ) * ⟪Uv.φ.deriv + Uv.ψ.val, Uv.ψ.val⟫_ℂ = 0 := by
    have h0 : ⟪(p.b : ℂ) • W12Complex.deriv (domψxW12 U) - (p.κ : ℂ) • (Uv.φ.deriv + Uv.ψ.val),
        Uv.ψ.val⟫_ℂ = 0 := by rw [hΨ_raw, inner_zero_left]
    rw [inner_sub_left, inner_smul_left, inner_smul_left, Complex.conj_ofReal, Complex.conj_ofReal,
      wp_ibp_w12_zeroGrad, domψxW12_value] at h0
    linear_combination h0
  have hsum : (p.α : ℂ) * ⟪Uv.u.deriv, Uv.u.deriv⟫_ℂ +
      (p.β : ℂ) * ⟪Uv.φ.val - Uv.u.val, Uv.φ.val - Uv.u.val⟫_ℂ +
      (p.κ : ℂ) * ⟪Uv.φ.deriv + Uv.ψ.val, Uv.φ.deriv + Uv.ψ.val⟫_ℂ +
      (p.b : ℂ) * ⟪Uv.ψ.deriv, Uv.ψ.deriv⟫_ℂ = 0 := by
    rw [inner_sub_right, inner_add_right]
    linear_combination -hp1 - hp2 - hp3
  have hre := congrArg Complex.re hsum
  simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.zero_re] at hre
  simp only [← RCLike.re_eq_complex_re, ← norm_sq_eq_re_inner (𝕜 := ℂ)] at hre
  have hnn1 : 0 ≤ p.α * ‖Uv.u.deriv‖ ^ 2 := mul_nonneg p.hα.le (sq_nonneg _)
  have hnn2 : 0 ≤ p.β * ‖Uv.φ.val - Uv.u.val‖ ^ 2 := mul_nonneg p.hβ.le (sq_nonneg _)
  have hnn3 : 0 ≤ p.κ * ‖Uv.φ.deriv + Uv.ψ.val‖ ^ 2 := mul_nonneg p.hκ.le (sq_nonneg _)
  have hnn4 : 0 ≤ p.b * ‖Uv.ψ.deriv‖ ^ 2 := mul_nonneg p.hb.le (sq_nonneg _)
  have hu_der0 : Uv.u.deriv = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp (by linarith)).resolve_left p.hα.ne'))
  have hψ_der0 : Uv.ψ.deriv = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp (by linarith)).resolve_left p.hb.ne'))
  have hφψ0 : Uv.φ.deriv + Uv.ψ.val = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp (by linarith)).resolve_left p.hκ.ne'))
  have hu0 : Uv.u = 0 :=
    H1ZeroMeanGrad.deriv_injective p.hL (hu_der0.trans H1ZeroMeanGrad.deriv_zero.symm)
  have hψ0 : Uv.ψ = 0 :=
    H1ZeroGrad.deriv_injective p.hL (hψ_der0.trans H1ZeroGrad.deriv_zero.symm)
  have hφ0 : Uv.φ = 0 :=
    H1ZeroMeanGrad.deriv_injective p.hL (by
      rw [hψ0, H1ZeroGrad.val_zero, add_zero] at hφψ0
      exact hφψ0.trans H1ZeroMeanGrad.deriv_zero.symm)
  exact Subtype.ext (MemorylessPhaseSpace.ext hu0 hv0 hφ0 hΦ0 hψ0 hΨ0 hθ0 hq0)

private lemma exists_memorylessOp_eq_with_bound (p : BridgeParameters) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ F : MemorylessPhaseSpace p,
      ∃ U : (memorylessOp p).domain, memorylessOp p U = F ∧
        ‖(U : MemorylessPhaseSpace p)‖ ≤ C * ‖F‖ := by
  let Cx : ℝ := mlRhsBoundConst p / mlCoerConst p
  let Cv : ℝ := p.L * (Real.sqrt p.α)⁻¹
  let CΦ : ℝ := p.L * Real.sqrt (2 / p.κ + 2 * p.L ^ 2 / p.b)
  let CΨ : ℝ := p.L * (Real.sqrt p.b)⁻¹
  let Cq : ℝ := p.σ⁻¹ * (Cx + p.τ * (Real.sqrt p.τ)⁻¹)
  let K : ℝ := p.ρ * Cv ^ 2 + (p.α + 2 * p.β * p.L ^ 2) * Cx ^ 2 + p.ρ₁ * CΦ ^ 2 +
    p.ρ₂ * CΨ ^ 2 + (p.b + 2 * p.κ * p.L ^ 2) * Cx ^ 2 +
    (2 * p.κ + 2 * p.β * p.L ^ 2) * Cx ^ 2 + p.ρ₃ * (p.L * Cx) ^ 2 + p.τ * Cq ^ 2
  have hCx_nn : 0 ≤ Cx := div_nonneg (mlRhsBoundConst_nonneg p) (mlCoerConst_pos p).le
  have hCv_nn : 0 ≤ Cv := by have := p.hL; have := p.hα; positivity
  have hCΦ_nn : 0 ≤ CΦ := by have := p.hL; positivity
  have hCΨ_nn : 0 ≤ CΨ := by have := p.hL; have := p.hb; positivity
  have hCq_nn : 0 ≤ Cq := by have := p.hσ; have := p.hτ; positivity
  have hK_nn : 0 ≤ K := by
    have := p.hρ; have := p.hα; have := p.hβ; have := p.hρ₁; have := p.hρ₂
    have := p.hb; have := p.hκ; have := p.hρ₃; have := p.hτ
    positivity
  refine ⟨Real.sqrt K, Real.sqrt_nonneg K, fun F ↦ ?_⟩
  obtain ⟨x, ⟨hx_sol, hx_bound⟩, -⟩ := existsUnique_of_coercive_sesquilinear
    (mlSesqForm p) (mlCoerConst_pos p) (mlSesqForm_coercive p) (mlRhsFunc p F)
  have hx_norm : ‖x‖ ≤ Cx * ‖F‖ := by
    have h1 : mlCoerConst p * ‖x‖ ≤ mlRhsBoundConst p * ‖F‖ :=
      hx_bound.trans (norm_mlRhsFunc_le p F)
    dsimp only [Cx]
    rw [div_mul_eq_mul_div, le_div_iff₀ (mlCoerConst_pos p)]
    linarith
  -- Step 1: recover `u_x ∈ H₀¹` with `α u_{xx} + β (φ - u) - γ F.u.val = ρ F.v`.
  let gu : L2Interval p.L := (p.α⁻¹ : ℂ) • ((p.β : ℂ) • (x.φ.val - x.u.val) -
    (p.ρ : ℂ) • (F.v : L2Interval p.L) - (p.γ : ℂ) • F.u.val)
  have hgu_mem : gu ∈ zeroMeanL2Submodule 0 p.L := by
    let S := zeroMeanL2Submodule 0 p.L
    exact S.smul_mem _ (S.sub_mem (S.sub_mem
      (S.smul_mem _ (S.sub_mem (wp_h1ZeroMeanGrad_val_mem_zeroMean x.φ)
        (wp_h1ZeroMeanGrad_val_mem_zeroMean x.u)))
      (S.smul_mem _ F.v.2))
      (S.smul_mem _ (wp_h1ZeroMeanGrad_val_mem_zeroMean F.u)))
  have hweak_u : ∀ w ∈ zeroMeanW12Submodule 0 p.L,
      ⟪W12Complex.deriv x.u.toW12.1, W12Complex.deriv w⟫_ℂ = ⟪gu, W12Complex.value w⟫_ℂ := by
    intro w hw
    let y : LaxMilgramSpace p := ⟨⟨⟨w, hw⟩⟩, 0, 0, 0⟩
    have hy := hx_sol y
    rw [mlSesqForm_apply, mlRhsFunc_apply] at hy
    simp only [y, H1ZeroMeanGrad.deriv_zero, H1ZeroMeanGrad.val_zero, H1ZeroGrad.deriv_zero,
      H1ZeroGrad.val_zero, zero_sub, inner_zero_right, mul_zero, add_zero, sub_zero,
      inner_neg_right] at hy
    have hαC : (p.α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.hα.ne'
    have hEq : (p.α : ℂ) * ⟪x.u.deriv, H1ZeroMeanGrad.deriv ⟨⟨w, hw⟩⟩⟫_ℂ =
        (p.β : ℂ) * ⟪x.φ.val - x.u.val, H1ZeroMeanGrad.val ⟨⟨w, hw⟩⟩⟫_ℂ -
        (p.ρ : ℂ) * ⟪(F.v : L2Interval p.L), H1ZeroMeanGrad.val ⟨⟨w, hw⟩⟩⟫_ℂ -
        (p.γ : ℂ) * ⟪F.u.val, H1ZeroMeanGrad.val ⟨⟨w, hw⟩⟩⟫_ℂ := by linear_combination hy
    have hgu_ip : ⟪gu, W12Complex.value w⟫_ℂ =
        (p.α⁻¹ : ℂ) * ((p.β : ℂ) * ⟪x.φ.val - x.u.val, W12Complex.value w⟫_ℂ -
          (p.ρ : ℂ) * ⟪(F.v : L2Interval p.L), W12Complex.value w⟫_ℂ -
          (p.γ : ℂ) * ⟪F.u.val, W12Complex.value w⟫_ℂ) := by
      simp only [gu, inner_smul_left, inner_sub_left, map_inv₀, Complex.conj_ofReal]
    rw [hgu_ip, ← H1ZeroMeanGrad.deriv_def x.u]
    have hd_w : W12Complex.deriv w = H1ZeroMeanGrad.deriv ⟨⟨w, hw⟩⟩ :=
      (H1ZeroMeanGrad.deriv_def ⟨⟨w, hw⟩⟩).symm
    have hv_w : W12Complex.value w = H1ZeroMeanGrad.val ⟨⟨w, hw⟩⟩ :=
      (H1ZeroMeanGrad.val_def ⟨⟨w, hw⟩⟩).symm
    rw [hd_w, hv_w, ← hEq, ← mul_assoc, inv_mul_cancel₀ hαC, one_mul]
  obtain ⟨uxW, huxW_mem, huxW_val, huxW_der⟩ :=
    W12Complex.exists_mem_w12Zero_value_deriv_eq_of_weak_zeroMean p.hL x.u.toW12.1 hgu_mem hweak_u
  -- Step 2: recover `φ_x ∈ H₀¹` with `κ (φ_{xx} + ψ_x) - β (φ - u) - m θ_x = ρ₁ F.Φ`.
  let gφ : L2Interval p.L := (p.κ⁻¹ : ℂ) • ((p.κ : ℂ) • x.ψ.deriv -
    (p.β : ℂ) • (x.φ.val - x.u.val) - (p.m : ℂ) • x.θ.deriv -
    (p.ρ₁ : ℂ) • (F.Φ : L2Interval p.L))
  have hgφ_mem : gφ ∈ zeroMeanL2Submodule 0 p.L := by
    let S := zeroMeanL2Submodule 0 p.L
    exact S.smul_mem _ (S.sub_mem (S.sub_mem (S.sub_mem
      (S.smul_mem _ (wp_h1ZeroGrad_deriv_mem_zeroMean x.ψ))
      (S.smul_mem _ (S.sub_mem (wp_h1ZeroMeanGrad_val_mem_zeroMean x.φ)
        (wp_h1ZeroMeanGrad_val_mem_zeroMean x.u))))
      (S.smul_mem _ (wp_h1ZeroGrad_deriv_mem_zeroMean x.θ)))
      (S.smul_mem _ F.Φ.2))
  have hweak_φ : ∀ w ∈ zeroMeanW12Submodule 0 p.L,
      ⟪W12Complex.deriv x.φ.toW12.1, W12Complex.deriv w⟫_ℂ = ⟪gφ, W12Complex.value w⟫_ℂ := by
    intro w hw
    let yφ : H1ZeroMeanGrad p.L := ⟨⟨w, hw⟩⟩
    let y : LaxMilgramSpace p := ⟨0, yφ, 0, 0⟩
    have hy := hx_sol y
    rw [mlSesqForm_apply, mlRhsFunc_apply] at hy
    simp only [y, H1ZeroMeanGrad.deriv_zero, H1ZeroMeanGrad.val_zero, H1ZeroGrad.deriv_zero,
      H1ZeroGrad.val_zero, sub_zero, add_zero, inner_zero_right, mul_zero, zero_add] at hy
    rw [inner_add_left] at hy
    have hψ_ibp : ⟪x.ψ.val, yφ.deriv⟫_ℂ = -⟪x.ψ.deriv, yφ.val⟫_ℂ := by
      rw [wp_ibp_zeroGrad_zeroMean, neg_neg]
    have hθ_ibp : ⟪x.θ.val, yφ.deriv⟫_ℂ = -⟪x.θ.deriv, yφ.val⟫_ℂ := by
      rw [wp_ibp_zeroGrad_zeroMean, neg_neg]
    rw [hψ_ibp, hθ_ibp] at hy
    have hκC : (p.κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.hκ.ne'
    have hEq : (p.κ : ℂ) * ⟪x.φ.deriv, yφ.deriv⟫_ℂ =
        (p.κ : ℂ) * ⟪x.ψ.deriv, yφ.val⟫_ℂ -
        (p.β : ℂ) * ⟪x.φ.val - x.u.val, yφ.val⟫_ℂ -
        (p.m : ℂ) * ⟪x.θ.deriv, yφ.val⟫_ℂ -
        (p.ρ₁ : ℂ) * ⟪(F.Φ : L2Interval p.L), yφ.val⟫_ℂ := by linear_combination hy
    have hgφ_ip : ⟪gφ, yφ.val⟫_ℂ =
        (p.κ⁻¹ : ℂ) * ((p.κ : ℂ) * ⟪x.ψ.deriv, yφ.val⟫_ℂ -
          (p.β : ℂ) * ⟪x.φ.val - x.u.val, yφ.val⟫_ℂ -
          (p.m : ℂ) * ⟪x.θ.deriv, yφ.val⟫_ℂ -
          (p.ρ₁ : ℂ) * ⟪(F.Φ : L2Interval p.L), yφ.val⟫_ℂ) := by
      simp only [gφ, inner_smul_left, inner_sub_left, map_inv₀, Complex.conj_ofReal]
    have hd_w : W12Complex.deriv w = yφ.deriv := (H1ZeroMeanGrad.deriv_def yφ).symm
    have hv_w : W12Complex.value w = yφ.val := (H1ZeroMeanGrad.val_def yφ).symm
    rw [← H1ZeroMeanGrad.deriv_def x.φ, hd_w, hv_w, hgφ_ip, ← hEq, ← mul_assoc,
      inv_mul_cancel₀ hκC, one_mul]
  obtain ⟨φxW, hφxW_mem, hφxW_val, hφxW_der⟩ :=
    W12Complex.exists_mem_w12Zero_value_deriv_eq_of_weak_zeroMean p.hL x.φ.toW12.1 hgφ_mem hweak_φ
  -- Step 3: recover `ψ_x ∈ H¹` with `b ψ_{xx} - κ (φ_x + ψ) + m θ = ρ₂ F.Ψ`.
  let gψ : L2Interval p.L := (p.b⁻¹ : ℂ) • (-(p.ρ₂ : ℂ) • F.Ψ -
    (p.κ : ℂ) • (x.φ.deriv + x.ψ.val) + (p.m : ℂ) • x.θ.val)
  have hweak_ψ : ∀ w ∈ w12ZeroSubmodule volume (intervalOpen 0 p.L),
      ⟪W12Complex.deriv x.ψ.toW12.1, W12Complex.deriv w⟫_ℂ = ⟪gψ, W12Complex.value w⟫_ℂ := by
    intro w hw
    let yψ : H1ZeroGrad p.L := ⟨⟨w, hw⟩⟩
    let y : LaxMilgramSpace p := ⟨0, 0, yψ, 0⟩
    have hy := hx_sol y
    rw [mlSesqForm_apply, mlRhsFunc_apply] at hy
    simp only [y, H1ZeroMeanGrad.deriv_zero, H1ZeroMeanGrad.val_zero, H1ZeroGrad.deriv_zero,
      H1ZeroGrad.val_zero, sub_zero, zero_add, add_zero, inner_zero_right, mul_zero] at hy
    have hbC : (p.b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.hb.ne'
    have hEq : (p.b : ℂ) * ⟪x.ψ.deriv, yψ.deriv⟫_ℂ =
        -(p.ρ₂ : ℂ) * ⟪F.Ψ, yψ.val⟫_ℂ - (p.κ : ℂ) * ⟪x.φ.deriv + x.ψ.val, yψ.val⟫_ℂ +
        (p.m : ℂ) * ⟪x.θ.val, yψ.val⟫_ℂ := by linear_combination hy
    have hgψ_ip : ⟪gψ, yψ.val⟫_ℂ =
        (p.b⁻¹ : ℂ) * (-(p.ρ₂ : ℂ) * ⟪F.Ψ, yψ.val⟫_ℂ -
          (p.κ : ℂ) * ⟪x.φ.deriv + x.ψ.val, yψ.val⟫_ℂ + (p.m : ℂ) * ⟪x.θ.val, yψ.val⟫_ℂ) := by
      simp only [gψ, inner_smul_left, inner_add_left, inner_sub_left, neg_smul, inner_neg_left,
        map_inv₀, Complex.conj_ofReal]
      ring
    have hd_w : W12Complex.deriv w = yψ.deriv := (H1ZeroGrad.deriv_def yψ).symm
    have hv_w : W12Complex.value w = yψ.val := (H1ZeroGrad.val_def yψ).symm
    rw [← H1ZeroGrad.deriv_def x.ψ, hd_w, hv_w, hgψ_ip, ← hEq, ← mul_assoc,
      inv_mul_cancel₀ hbC, one_mul]
  obtain ⟨ψxW, hψxW_val, hψxW_der⟩ :=
    W12Complex.exists_value_deriv_eq_of_weak_dirichlet x.ψ.toW12.1 gψ hweak_ψ
  -- Step 4: recover `q ∈ H¹` with `q = -σ⁻¹ (θ_x + τ F.q)` and `q_x = -m (F.φ_x + F.ψ) - ρ₃ F.θ`.
  let qVal : L2Interval p.L := -(p.σ⁻¹ : ℂ) • (x.θ.deriv + (p.τ : ℂ) • F.q)
  let qDer : L2Interval p.L := -(p.m : ℂ) • (F.φ.deriv + F.ψ.val) - (p.ρ₃ : ℂ) • F.θ
  have hweak_q : ∀ w ∈ w12ZeroSubmodule volume (intervalOpen 0 p.L),
      ⟪qVal, W12Complex.deriv w⟫_ℂ = -⟪qDer, W12Complex.value w⟫_ℂ := by
    intro w hw
    let yθ : H1ZeroGrad p.L := ⟨⟨w, hw⟩⟩
    let y : LaxMilgramSpace p := ⟨0, 0, 0, yθ⟩
    have hy := hx_sol y
    rw [mlSesqForm_apply, mlRhsFunc_apply] at hy
    simp only [y, H1ZeroMeanGrad.deriv_zero, H1ZeroMeanGrad.val_zero, H1ZeroGrad.deriv_zero,
      H1ZeroGrad.val_zero, sub_zero, add_zero, zero_add, inner_zero_right, mul_zero] at hy
    have hwC : (lmWeightθ p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (lmWeightθ_pos p).ne'
    have hσC : (p.σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.hσ.ne'
    have hθ_eq : ⟪x.θ.deriv, yθ.deriv⟫_ℂ + (p.τ : ℂ) * ⟪F.q, yθ.deriv⟫_ℂ =
        -(p.σ : ℂ) * ((p.m : ℂ) * ⟪F.φ.deriv + F.ψ.val, yθ.val⟫_ℂ +
          (p.ρ₃ : ℂ) * ⟪F.θ, yθ.val⟫_ℂ) := by
      have hmul : (lmWeightθ p : ℂ) * (⟪x.θ.deriv, yθ.deriv⟫_ℂ + (p.τ : ℂ) * ⟪F.q, yθ.deriv⟫_ℂ) =
          (lmWeightθ p : ℂ) * (-(p.σ : ℂ) * ((p.m : ℂ) * ⟪F.φ.deriv + F.ψ.val, yθ.val⟫_ℂ +
            (p.ρ₃ : ℂ) * ⟪F.θ, yθ.val⟫_ℂ)) := by
        simp only [Complex.ofReal_mul] at hy
        linear_combination hy
      exact mul_left_cancel₀ hwC hmul
    have hd_w : W12Complex.deriv w = yθ.deriv := (H1ZeroGrad.deriv_def yθ).symm
    have hv_w : W12Complex.value w = yθ.val := (H1ZeroGrad.val_def yθ).symm
    rw [hd_w, hv_w]
    simp only [qVal, qDer, neg_smul, inner_neg_left, inner_smul_left, inner_add_left,
      inner_sub_left, map_inv₀, Complex.conj_ofReal]
    rw [hθ_eq]
    have hinv : -((p.σ : ℂ)⁻¹ * (-(p.σ : ℂ) * ((p.m : ℂ) * ⟪F.φ.deriv + F.ψ.val, yθ.val⟫_ℂ +
        (p.ρ₃ : ℂ) * ⟪F.θ, yθ.val⟫_ℂ))) =
        (p.m : ℂ) * ⟪F.φ.deriv + F.ψ.val, yθ.val⟫_ℂ + (p.ρ₃ : ℂ) * ⟪F.θ, yθ.val⟫_ℂ := by
      field_simp [hσC]
    rw [hinv, inner_add_left]
    ring
  obtain ⟨qW, hqW_val, hqW_der⟩ := W12Complex.exists_value_deriv_eq_of_forall_w12Zero_inner hweak_q
  -- Step 5: assemble `U ∈ D(A₁)`, verify `A₁ U = F`, and prove `‖U‖ ≤ √K ‖F‖`.
  let U0 : MemorylessPhaseSpace p :=
    { u := x.u
      v := F.u.valZeroMean
      φ := x.φ
      Φ := F.φ.valZeroMean
      ψ := x.ψ
      Ψ := F.ψ.val
      θ := x.θ.val
      q := qVal }
  have hU0_mem : U0 ∈ (memorylessOp p).domain :=
    (mem_memorylessOp_domain_iff p U0).mpr
      ⟨⟨F.u.toW12.1, (H1ZeroMeanGrad.val_def F.u).symm.trans
          (H1ZeroMeanGrad.valZeroMean_coe F.u).symm⟩,
        ⟨F.φ.toW12.1, (H1ZeroMeanGrad.val_def F.φ).symm.trans
          (H1ZeroMeanGrad.valZeroMean_coe F.φ).symm⟩,
        ⟨uxW, huxW_mem, huxW_val.trans (H1ZeroMeanGrad.deriv_def x.u).symm⟩,
        ⟨φxW, hφxW_mem, hφxW_val.trans (H1ZeroMeanGrad.deriv_def x.φ).symm⟩,
        ⟨x.θ.toW12.1, x.θ.toW12.2, (H1ZeroGrad.val_def x.θ).symm⟩,
        ⟨F.ψ.toW12.1, F.ψ.toW12.2, (H1ZeroGrad.val_def F.ψ).symm⟩,
        ⟨ψxW, hψxW_val.trans (H1ZeroGrad.deriv_def x.ψ).symm⟩,
        ⟨qW, hqW_val⟩⟩
  let U : (memorylessOp p).domain := ⟨U0, hU0_mem⟩
  have h_vH1 : domVH1 U = F.u := domVH1_eq_of_val_eq (H1ZeroMeanGrad.valZeroMean_coe F.u).symm
  have h_ΦH1 : domΦH1 U = F.φ := domΦH1_eq_of_val_eq (H1ZeroMeanGrad.valZeroMean_coe F.φ).symm
  have h_ΨH1 : domΨH1 U = F.ψ := domΨH1_eq_of_val_eq rfl
  have h_θH1 : domθH1 U = x.θ := domθH1_eq_of_val_eq rfl
  have h_uxH1 : domUxH1 U = ⟨⟨uxW, huxW_mem⟩⟩ :=
    domUxH1_eq_of_val_eq (by
      rw [H1ZeroGrad.val_def, huxW_val, ← H1ZeroMeanGrad.deriv_def x.u])
  have h_φxH1 : domφxH1 U = ⟨⟨φxW, hφxW_mem⟩⟩ :=
    domφxH1_eq_of_val_eq (by
      rw [H1ZeroGrad.val_def, hφxW_val, ← H1ZeroMeanGrad.deriv_def x.φ])
  have h_ψxW : domψxW12 U = ψxW :=
    domψxW12_eq_of_value_eq (hψxW_val.trans (H1ZeroGrad.deriv_def x.ψ).symm)
  have h_qW : domQW12 U = qW := domQW12_eq_of_value_eq hqW_val
  have hAU : memorylessOp p U = F := by
    apply MemorylessPhaseSpace.ext
    · rw [memorylessOp_u, h_vH1]
    · apply Subtype.ext
      rw [memorylessOp_v, h_uxH1, H1ZeroGrad.deriv_def]
      have hUv : ((U : MemorylessPhaseSpace p).v : L2Interval p.L) = F.u.val :=
        H1ZeroMeanGrad.valZeroMean_coe F.u
      rw [hUv]
      change (p.ρ⁻¹ : ℂ) • ((p.α : ℂ) • W12Complex.deriv uxW +
        (p.β : ℂ) • (x.φ.val - x.u.val) - (p.γ : ℂ) • F.u.val) = (F.v : L2Interval p.L)
      have hαC : (p.α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.hα.ne'
      have hρC : (p.ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.hρ.ne'
      rw [huxW_der]
      dsimp only [gu]
      rw [smul_neg, smul_smul, mul_inv_cancel₀ hαC, one_smul]
      have hsimpl : -((p.β : ℂ) • (x.φ.val - x.u.val) - (p.ρ : ℂ) • (F.v : L2Interval p.L) -
          (p.γ : ℂ) • F.u.val) + (p.β : ℂ) • (x.φ.val - x.u.val) - (p.γ : ℂ) • F.u.val =
          (p.ρ : ℂ) • (F.v : L2Interval p.L) := by abel
      rw [hsimpl, smul_smul, inv_mul_cancel₀ hρC, one_smul]
    · rw [memorylessOp_φ, h_ΦH1]
    · apply Subtype.ext
      rw [memorylessOp_Φ, h_φxH1, h_θH1, H1ZeroGrad.deriv_def]
      change (p.ρ₁⁻¹ : ℂ) • ((p.κ : ℂ) • (W12Complex.deriv φxW + x.ψ.deriv) -
        (p.β : ℂ) • (x.φ.val - x.u.val) - (p.m : ℂ) • x.θ.deriv) = (F.Φ : L2Interval p.L)
      have hκC : (p.κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.hκ.ne'
      have hρ₁C : (p.ρ₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.hρ₁.ne'
      rw [hφxW_der]
      dsimp only [gφ]
      rw [smul_add, smul_neg, smul_smul, mul_inv_cancel₀ hκC, one_smul]
      have hsimpl : -((p.κ : ℂ) • x.ψ.deriv - (p.β : ℂ) • (x.φ.val - x.u.val) -
          (p.m : ℂ) • x.θ.deriv - (p.ρ₁ : ℂ) • (F.Φ : L2Interval p.L)) + (p.κ : ℂ) • x.ψ.deriv -
          (p.β : ℂ) • (x.φ.val - x.u.val) - (p.m : ℂ) • x.θ.deriv =
          (p.ρ₁ : ℂ) • (F.Φ : L2Interval p.L) := by abel
      rw [hsimpl, smul_smul, inv_mul_cancel₀ hρ₁C, one_smul]
    · rw [memorylessOp_ψ, h_ΨH1]
    · rw [memorylessOp_Ψ, h_ψxW, hψxW_der]
      change (p.ρ₂⁻¹ : ℂ) • ((p.b : ℂ) • (-gψ) -
        (p.κ : ℂ) • (x.φ.deriv + x.ψ.val) + (p.m : ℂ) • x.θ.val) = F.Ψ
      have hbC : (p.b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.hb.ne'
      have hρ₂C : (p.ρ₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.hρ₂.ne'
      dsimp only [gψ]
      rw [smul_neg, smul_smul, mul_inv_cancel₀ hbC, one_smul]
      have hsimpl : -(-(p.ρ₂ : ℂ) • F.Ψ - (p.κ : ℂ) • (x.φ.deriv + x.ψ.val) +
          (p.m : ℂ) • x.θ.val) - (p.κ : ℂ) • (x.φ.deriv + x.ψ.val) + (p.m : ℂ) • x.θ.val =
          (p.ρ₂ : ℂ) • F.Ψ := by
        simp only [neg_smul]; abel
      rw [hsimpl, smul_smul, inv_mul_cancel₀ hρ₂C, one_smul]
    · rw [memorylessOp_θ, h_qW, h_ΦH1, hqW_der]
      change (p.ρ₃⁻¹ : ℂ) • (-qDer - (p.m : ℂ) • (F.φ.deriv + F.ψ.val)) = F.θ
      have hρ₃C : (p.ρ₃ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.hρ₃.ne'
      dsimp only [qDer]
      have hsimpl : -(-(p.m : ℂ) • (F.φ.deriv + F.ψ.val) - (p.ρ₃ : ℂ) • F.θ) -
          (p.m : ℂ) • (F.φ.deriv + F.ψ.val) = (p.ρ₃ : ℂ) • F.θ := by
        simp only [neg_smul]; abel
      rw [hsimpl, smul_smul, inv_mul_cancel₀ hρ₃C, one_smul]
    · rw [memorylessOp_q, h_θH1]
      change (p.τ⁻¹ : ℂ) • (-(p.σ : ℂ) • qVal - x.θ.deriv) = F.q
      have hσC : (p.σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.hσ.ne'
      have hτC : (p.τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.hτ.ne'
      dsimp only [qVal]
      rw [neg_smul, neg_smul, smul_neg, neg_neg, smul_smul, mul_inv_cancel₀ hσC, one_smul,
        add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hτC, one_smul]
  have hU_bound : ‖(U : MemorylessPhaseSpace p)‖ ≤ Real.sqrt K * ‖F‖ := by
    have : Fact (0 < p.L) := ⟨p.hL⟩
    have hu_b : ‖U0.u.deriv‖ ≤ Cx * ‖F‖ := (laxMilgram_u_deriv_le x).trans hx_norm
    have hφ_b : ‖U0.φ.deriv‖ ≤ Cx * ‖F‖ := (laxMilgram_φ_deriv_le x).trans hx_norm
    have hψ_b : ‖U0.ψ.deriv‖ ≤ Cx * ‖F‖ := (laxMilgram_ψ_deriv_le x).trans hx_norm
    have hv_b : ‖(U0.v : L2Interval p.L)‖ ≤ Cv * ‖F‖ := by
      rw [show (U0.v : L2Interval p.L) = F.u.val from H1ZeroMeanGrad.valZeroMean_coe F.u]
      exact MemorylessPhaseSpace.norm_u_val_le F
    have hΦ_b : ‖(U0.Φ : L2Interval p.L)‖ ≤ CΦ * ‖F‖ := by
      rw [show (U0.Φ : L2Interval p.L) = F.φ.val from H1ZeroMeanGrad.valZeroMean_coe F.φ]
      exact MemorylessPhaseSpace.norm_φ_val_le F
    have hΨ_b : ‖U0.Ψ‖ ≤ CΨ * ‖F‖ := MemorylessPhaseSpace.norm_ψ_val_le F
    have hθ_b : ‖U0.θ‖ ≤ (p.L * Cx) * ‖F‖ := by
      have h1 : ‖x.θ.val‖ ≤ p.L * ‖x.θ.deriv‖ := by
        simpa only [H1ZeroGrad.norm_eq_norm_deriv] using H1ZeroGrad.norm_val_le x.θ
      calc ‖U0.θ‖ ≤ p.L * ‖x.θ.deriv‖ := h1
        _ ≤ p.L * (Cx * ‖F‖) :=
            mul_le_mul_of_nonneg_left ((laxMilgram_θ_deriv_le x).trans hx_norm) p.hL.le
        _ = (p.L * Cx) * ‖F‖ := by ring
    have hq_b : ‖U0.q‖ ≤ Cq * ‖F‖ := by
      change ‖-(p.σ⁻¹ : ℂ) • (x.θ.deriv + (p.τ : ℂ) • F.q)‖ ≤ Cq * ‖F‖
      rw [norm_smul, norm_neg, norm_inv, Complex.norm_real, Real.norm_of_nonneg p.hσ.le]
      have hadd : ‖x.θ.deriv + (p.τ : ℂ) • F.q‖ ≤ (Cx + p.τ * (Real.sqrt p.τ)⁻¹) * ‖F‖ := by
        calc ‖x.θ.deriv + (p.τ : ℂ) • F.q‖
            ≤ ‖x.θ.deriv‖ + ‖(p.τ : ℂ) • F.q‖ := norm_add_le _ _
          _ = ‖x.θ.deriv‖ + p.τ * ‖F.q‖ := by
              rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg p.hτ.le]
          _ ≤ Cx * ‖F‖ + p.τ * ((Real.sqrt p.τ)⁻¹ * ‖F‖) :=
              add_le_add ((laxMilgram_θ_deriv_le x).trans hx_norm)
                (mul_le_mul_of_nonneg_left (MemorylessPhaseSpace.norm_q_le F) p.hτ.le)
          _ = (Cx + p.τ * (Real.sqrt p.τ)⁻¹) * ‖F‖ := by ring
      calc p.σ⁻¹ * ‖x.θ.deriv + (p.τ : ℂ) • F.q‖
          ≤ p.σ⁻¹ * ((Cx + p.τ * (Real.sqrt p.τ)⁻¹) * ‖F‖) :=
            mul_le_mul_of_nonneg_left hadd (inv_nonneg.mpr p.hσ.le)
        _ = Cq * ‖F‖ := by dsimp only [Cq]; ring
    have hsq : ‖U0‖ ^ 2 ≤ (Real.sqrt K * ‖F‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hK_nn]
      have hc := MemorylessPhaseSpace.norm_sq_le_components U0
      have hαβ : 0 ≤ p.α + 2 * p.β * p.L ^ 2 := by have := p.hα; have := p.hβ; positivity
      have hbκ : 0 ≤ p.b + 2 * p.κ * p.L ^ 2 := by have := p.hb; have := p.hκ; positivity
      have hκβ : 0 ≤ 2 * p.κ + 2 * p.β * p.L ^ 2 := by have := p.hκ; have := p.hβ; positivity
      have m1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv_b 2) p.hρ.le
      have m2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu_b 2) hαβ
      have m3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hΦ_b 2) p.hρ₁.le
      have m4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hΨ_b 2) p.hρ₂.le
      have m5 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hψ_b 2) hbκ
      have m6 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hφ_b 2) hκβ
      have m7 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hθ_b 2) p.hρ₃.le
      have m8 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hq_b 2) p.hτ.le
      simp only [mul_pow] at m1 m2 m3 m4 m5 m6 m7 m8
      have hK_exp : K * ‖F‖ ^ 2 =
          p.ρ * (Cv ^ 2 * ‖F‖ ^ 2) + (p.α + 2 * p.β * p.L ^ 2) * (Cx ^ 2 * ‖F‖ ^ 2) +
          p.ρ₁ * (CΦ ^ 2 * ‖F‖ ^ 2) + p.ρ₂ * (CΨ ^ 2 * ‖F‖ ^ 2) +
          (p.b + 2 * p.κ * p.L ^ 2) * (Cx ^ 2 * ‖F‖ ^ 2) +
          (2 * p.κ + 2 * p.β * p.L ^ 2) * (Cx ^ 2 * ‖F‖ ^ 2) +
          p.ρ₃ * ((p.L * Cx) ^ 2 * ‖F‖ ^ 2) + p.τ * (Cq ^ 2 * ‖F‖ ^ 2) := by
        dsimp only [K]; ring
      linarith
    exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Real.sqrt_nonneg K) (norm_nonneg F)) hsq
  exact ⟨U, hAU, hU_bound⟩

/-- Zero belongs to the resolvent set of $\mathcal{A}_1$. -/
theorem zero_mem_resolventSet_memorylessOp (p : BridgeParameters) :
    (0 : ℂ) ∈ (memorylessOp p).resolventSet := by
  obtain ⟨C, _, hex⟩ := exists_memorylessOp_eq_with_bound p
  let sol : MemorylessPhaseSpace p → (memorylessOp p).domain := fun F ↦ (hex F).choose
  have hsol_eq : ∀ F, memorylessOp p (sol F) = F := fun F ↦ (hex F).choose_spec.1
  have hsol_bd : ∀ F, ‖(sol F : MemorylessPhaseSpace p)‖ ≤ C * ‖F‖ :=
    fun F ↦ (hex F).choose_spec.2
  let S : MemorylessPhaseSpace p →L[ℂ] MemorylessPhaseSpace p :=
    LinearMap.mkContinuous
      { toFun := fun F ↦ (sol F : MemorylessPhaseSpace p)
        map_add' := fun F₁ F₂ ↦ by
          have h : sol (F₁ + F₂) = sol F₁ + sol F₂ :=
            memorylessOp_injective p (by rw [LinearPMap.map_add, hsol_eq, hsol_eq, hsol_eq])
          exact congrArg Subtype.val h
        map_smul' := fun c F ↦ by
          have h : sol (c • F) = c • sol F :=
            memorylessOp_injective p (by rw [LinearPMap.map_smul, hsol_eq, hsol_eq])
          exact congrArg Subtype.val h }
      C hsol_bd
  let R : MemorylessPhaseSpace p →L[ℂ] MemorylessPhaseSpace p := -S
  have hR_mem : ∀ F, R F ∈ (memorylessOp p).domain := fun F ↦
    (memorylessOp p).domain.neg_mem (sol F).2
  have hres : (memorylessOp p).IsResolventAt 0 R := by
    refine ⟨hR_mem, fun F ↦ ?_, fun U ↦ ?_⟩
    · have hneg : (⟨R F, hR_mem F⟩ : (memorylessOp p).domain) = -sol F := Subtype.ext rfl
      rw [zero_smul, zero_sub, hneg, LinearPMap.map_neg, neg_neg, hsol_eq]
    · rw [zero_smul, zero_sub]
      change -(sol (-memorylessOp p U) : MemorylessPhaseSpace p) = (U : MemorylessPhaseSpace p)
      have heq : -sol (-memorylessOp p U) = U := memorylessOp_injective p (by
        rw [LinearPMap.map_neg, hsol_eq, neg_neg])
      exact congrArg Subtype.val heq
  exact hres.mem_resolventSet

/-- The real scalar restriction of $\mathcal{A}_1$ is $m$-dissipative on $\mathcal{H}_1$. -/
theorem isMDissipative_memorylessOp (p : BridgeParameters) :
    TauCeti.Semigroups.IsMDissipative ((memorylessOp p).restrictScalars ℝ) :=
  LinearPMap.isMDissipative_restrictScalars_of_re_inner_nonpos
    (re_inner_memorylessOp_nonpos p) (zero_mem_resolventSet_memorylessOp p)

end Maximality

/-! ### 3. Well-Posedness and Contraction Semigroup Generation -/

section WellPosedness

/-- The unique complex-linear $C_0$-contraction semigroup $\{e^{t\mathcal{A}_1}\}_{t \ge 0}$
generated by $\mathcal{A}_1$ on $\mathcal{H}_1$. -/
def memorylessSemigroup (p : BridgeParameters) :
    TauCeti.Semigroups.ContractionSemigroup (MemorylessPhaseSpace p) :=
  LinearPMap.contractionSemigroupOfReInnerNonpos
    (re_inner_memorylessOp_nonpos p) (zero_mem_resolventSet_memorylessOp p)
    (dense_memorylessOp_domain p)

/-- The real infinitesimal generator of `memorylessSemigroup p` is
`(memorylessOp p).restrictScalars ℝ`. -/
@[simp]
theorem memorylessSemigroup_generator (p : BridgeParameters) :
    (memorylessSemigroup p).toStronglyContinuousSemigroup.generator =
      (memorylessOp p).restrictScalars ℝ :=
  LinearPMap.contractionSemigroupOfReInnerNonpos_generator
    (re_inner_memorylessOp_nonpos p) (zero_mem_resolventSet_memorylessOp p)
    (dense_memorylessOp_domain p)

/-- The $C_0$-contraction semigroup `memorylessSemigroup p` is complex linear. -/
@[simp]
theorem memorylessSemigroup_isComplexLinear (p : BridgeParameters) :
    (memorylessSemigroup p).toStronglyContinuousSemigroup.IsComplexLinear :=
  LinearPMap.contractionSemigroupOfReInnerNonpos_isComplexLinear
    (re_inner_memorylessOp_nonpos p) (zero_mem_resolventSet_memorylessOp p)
    (dense_memorylessOp_domain p)

/-- The complex infinitesimal generator of `memorylessSemigroup p` is `memorylessOp p`. -/
@[simp]
theorem memorylessSemigroup_complexGenerator (p : BridgeParameters) :
    (memorylessSemigroup p).toStronglyContinuousSemigroup.complexGenerator
      (memorylessSemigroup_isComplexLinear p) = memorylessOp p :=
  LinearPMap.contractionSemigroupOfReInnerNonpos_complexGenerator
    (re_inner_memorylessOp_nonpos p) (zero_mem_resolventSet_memorylessOp p)
    (dense_memorylessOp_domain p)

/-- **Well-posedness of the memoryless thermoelastic suspension bridge system**: $\mathcal{A}_1$
generates a unique complex-linear $C_0$-contraction
semigroup `memorylessSemigroup p` on $\mathcal{H}_1$; for every $U_0 \in \mathcal{H}_1$ the orbit
$t \mapsto e^{t\mathcal{A}_1} U_0$ is the unique mild solution on $[0, \infty)$; and for every
$U_0 \in \mathcal{D}(\mathcal{A}_1)$ it is the unique classical solution on $[0, \infty)$. -/
theorem wellPosedness_memoryless (p : BridgeParameters) :
    (∃! S : TauCeti.Semigroups.ContractionSemigroup (MemorylessPhaseSpace p),
      S.toStronglyContinuousSemigroup.generator = (memorylessOp p).restrictScalars ℝ ∧
      ∃ hS : S.toStronglyContinuousSemigroup.IsComplexLinear,
        S.toStronglyContinuousSemigroup.complexGenerator hS = memorylessOp p) ∧
    (∀ U₀ : MemorylessPhaseSpace p,
      TauCeti.Semigroups.IsMildSolution ((memorylessOp p).restrictScalars ℝ) U₀
        (fun t ↦ (memorylessSemigroup p).toStronglyContinuousSemigroup.realOperator t U₀) ∧
      ∀ v : ℝ → MemorylessPhaseSpace p,
        TauCeti.Semigroups.IsMildSolution ((memorylessOp p).restrictScalars ℝ) U₀ v →
          Set.EqOn v
            (fun t ↦ (memorylessSemigroup p).toStronglyContinuousSemigroup.realOperator t U₀)
            (Set.Ici 0)) ∧
    (∀ U₀ : (memorylessOp p).domain,
      TauCeti.Semigroups.IsClassicalSolution ((memorylessOp p).restrictScalars ℝ)
        (U₀ : MemorylessPhaseSpace p)
        (fun t ↦ (memorylessSemigroup p).toStronglyContinuousSemigroup.realOperator t
          (U₀ : MemorylessPhaseSpace p)) ∧
      ∀ v : ℝ → MemorylessPhaseSpace p,
        TauCeti.Semigroups.IsClassicalSolution ((memorylessOp p).restrictScalars ℝ)
          (U₀ : MemorylessPhaseSpace p) v →
          Set.EqOn v
            (fun t ↦ (memorylessSemigroup p).toStronglyContinuousSemigroup.realOperator t
              (U₀ : MemorylessPhaseSpace p))
            (Set.Ici 0)) := by
  refine ⟨LinearPMap.existsUnique_contractionSemigroup_of_re_inner_nonpos
    (re_inner_memorylessOp_nonpos p) (zero_mem_resolventSet_memorylessOp p)
    (dense_memorylessOp_domain p), fun U₀ ↦ ?_, fun U₀ ↦ ?_⟩
  · have hmild := LinearPMap.isMildSolution_contractionSemigroupOfReInnerNonpos
      (re_inner_memorylessOp_nonpos p) (zero_mem_resolventSet_memorylessOp p)
      (dense_memorylessOp_domain p) U₀
    obtain ⟨u, -, huniq⟩ := LinearPMap.exists_uniqueOn_isMildSolution_of_re_inner_nonpos
      (re_inner_memorylessOp_nonpos p) (zero_mem_resolventSet_memorylessOp p)
      (dense_memorylessOp_domain p) U₀
    exact ⟨hmild, fun v hv ↦ (huniq v hv).trans (huniq _ hmild).symm⟩
  · have hclass := LinearPMap.isClassicalSolution_contractionSemigroupOfReInnerNonpos
      (re_inner_memorylessOp_nonpos p) (zero_mem_resolventSet_memorylessOp p)
      (dense_memorylessOp_domain p) U₀
    obtain ⟨u, -, huniq⟩ := LinearPMap.exists_uniqueOn_isClassicalSolution_of_re_inner_nonpos
      (re_inner_memorylessOp_nonpos p) (zero_mem_resolventSet_memorylessOp p)
      (dense_memorylessOp_domain p) U₀
    exact ⟨hclass, fun v hv ↦ (huniq v hv).trans (huniq _ hclass).symm⟩

end WellPosedness

end Papers.arxiv_2606_12786

end
