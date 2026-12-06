module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Christopher W. Curtis and David M. Bortz,
"Weak-form Extended Dynamic Mode Decomposition", arXiv:2607.25950 (v1),
https://arxiv.org/abs/2607.25950. Original paper copyright (c) 2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.InnerProductSpace.FiniteFrame
public import Papers.arxiv_2607_25950.Bump
public import Papers.arxiv_2607_25950.WeakKoopman

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Matrix.Normed

/-!
# Test-Function Frame Subspace, $L^2$ Bounds, and Rescaled Closure Residual Analysis

This module formalizes the $L^2([0, t_f])$ test-function frame theory, operator and Rayleigh
bounds, concrete bump-frame constants, and rescaled $[-1, 1]$ closure-residual asymptotics from
Sections 2.1 and 2.2 of Christopher W. Curtis and David M. Bortz, *Weak-form Extended Dynamic Mode
Decomposition* (`arXiv:2607.25950v1`):

1. **Test-function frame subspace $T(s)$ and orthogonal decompositions**: builds on the canonical
   finite-rank frame operator `FiniteFrame.frameOp` ($\mathbf{F}_s f =
   \sum_k \langle \psi_k, f \rangle \psi_k$, whose symmetry, positivity, and Hilbert-space
   self-adjointness are provided by `PaperLib.Analysis.InnerProductSpace.FiniteFrame`), defining
   the range subspace `wedmdFrameSubspace` ($T(s) = \mathrm{span}\{\psi_k\}$), kernel
   characterization $\ker(\mathbf{F}_s) = \{g : \forall k,\, \langle g, \psi_k \rangle = 0\} =
   T(s)^\perp$, orthogonal decompositions $H = T(s) \oplus T(s)^\perp$ and
   $H = \mathrm{rng}(\mathbf{F}_s) \oplus \ker(\mathbf{F}_s)$ specialized to $L^2([0, t_f])$, and
   the kernel bridge for `wedmdGramMatrix`.
2. **Integral Minkowski inequality, $C_K$ frame bound, and uniform rescaling**: continuous
   interval-integral Minkowski inequality `sqrt_sum_norm_integral_smul_sq_le`, quadratic form and
   operator-norm bounds for `FiniteFrame.frameOp`, nonemptiness and boundedness of the
   $L^2([0, t_f])$ unit-sphere Rayleigh quotient, concrete $L^2([0, t_f])$ lift `wedmdBumpLp`,
   frame constant `wedmdBumpFrameConst` ($C_K$), exact and general norm-square sum identities,
   uniform-in-$K$ rescaled bound via $\psi_k / \sqrt{K + 1}$, and standing-assumption
   counterexamples to both intermediate $L^1$ inequalities in Section 2.1.
3. **Rescaled $[-1, 1]$ closure residual and $r \to 0^+$ limit**: affine $[-1, 1]$ representation
   `wedmd_rescaled_residual_integral_eq`, rescaled Galerkin orthogonality
   `wedmd_galerkin_orthogonality_rescaled_iff`, sharp $r \to 0^+$ pointwise generator-residual limit
   `tendsto_inv_r_smul_wedmd_residual_integral` after dividing by $r$, vanishing of the unscaled
   residual integral as $r \to 0^+$, and a standing-assumption counterexample to the unscaled
   minus-sign formula and $r \to 0^+$ limit in Section 2.2.

## Main declarations

- `wedmdFrameSubspace`, `wedmdFrameSubspace_eq_span`, `isCompl_wedmdFrameSubspace_orthogonal`,
  `isCompl_wedmdFrameSubspace_Lp`, `mem_ker_frameOp_iff`, `ker_frameOp_eq_orthogonal`,
  `isOrtho_range_ker_frameOp`, `isCompl_range_ker_frameOp`, `isCompl_range_ker_frameOp_Lp`.
- `sqrt_sum_norm_integral_smul_sq_le`, `re_inner_frameOp_self_le`, `opNorm_frameOp_le`,
  `nonempty_sphere_Lp_Icc`, `bddAbove_re_inner_frameOp_sphere`,
  `csSup_re_inner_frameOp_sphere_Lp_le`.
- `wedmdBumpLp`, `coeFn_wedmdBumpLp`, `norm_wedmdBumpLp_sq_eq`, `wedmdBumpFrameConst`,
  `sum_norm_wedmdBumpLp_sq_eq`, `sum_norm_wedmdBumpLp_sq_le`, `inner_frameOp_wedmdBumpLp_le`,
  `csSup_inner_frameOp_wedmdBumpLp_sphere_le`, `inner_frameOp_rescaled_le`,
  `wedmdGramMatrix_mulVec_eq_zero_iff_mem_ker_wedmdBumpLp`,
  `wedmd_l1_sq_not_le_frameConst_counterexample`, `wedmd_frameSum_not_le_l1_sq_counterexample`.
- `wedmd_rescaled_residual_integral_eq`, `wedmd_galerkin_orthogonality_rescaled_iff`,
  `tendsto_inv_r_smul_wedmd_residual_integral`, `tendsto_wedmd_residual_integral_zero`,
  `wedmd_rescaled_residual_sign_and_limit_counterexample`.

## Source correspondence

Source file: `main.tex` (`arXiv:2607.25950v1`):
- Section 2.1, subspace $T(s)$, frame operator $\mathbf{F}_s$ (`FiniteFrame.frameOp`), positive
  semi-definiteness, kernel, $L^2([0, t_f]) = T(s) \oplus T(s)^\perp =
  \mathrm{rng}(\mathbf{F}_s) \oplus \ker(\mathbf{F}_s)$, and Gram-matrix nullspace
  $\mathbf{G}\mathbf{w} = 0$ (ll. 173–191, 212–225, 250–253): `wedmdFrameSubspace`,
  `wedmdFrameSubspace_eq_span`, `isCompl_wedmdFrameSubspace_orthogonal`,
  `isCompl_wedmdFrameSubspace_Lp`, `mem_ker_frameOp_iff`, `ker_frameOp_eq_orthogonal`,
  `isCompl_range_ker_frameOp`, `isCompl_range_ker_frameOp_Lp`,
  `wedmdGramMatrix_mulVec_eq_zero_iff_mem_ker_wedmdBumpLp`.
- Section 2.1, Minkowski inequality, Cauchy–Schwarz frame bound $C_K$, Rayleigh supremum
  $\sup_{\|f\|_2 = 1} \langle \mathbf{F}_s f, f \rangle \le C_K$, and $1/\sqrt{K+1}$ uniform
  rescaling (ll. 193–211): `sqrt_sum_norm_integral_smul_sq_le`, `re_inner_frameOp_self_le`,
  `opNorm_frameOp_le`, `csSup_re_inner_frameOp_sphere_Lp_le`, `wedmdBumpLp`,
  `wedmdBumpFrameConst`, `sum_norm_wedmdBumpLp_sq_eq`, `sum_norm_wedmdBumpLp_sq_le`,
  `inner_frameOp_wedmdBumpLp_le`, `csSup_inner_frameOp_wedmdBumpLp_sphere_le`,
  `inner_frameOp_rescaled_le`.
- Section 2.2, $[-1, 1]$ rescaled Galerkin orthogonality and fine-support $r \to 0^+$ residual
  limit (ll. 278–290): `wedmd_rescaled_residual_integral_eq`,
  `wedmd_galerkin_orthogonality_rescaled_iff`, `tendsto_inv_r_smul_wedmd_residual_integral`.

## Formalization Notes

- In `arXiv:2607.25950v1`, Section 2.1 (p. 5, l. 199), the outer frame inequality
  $\sum_{k=0}^K |\langle f, \psi_k \rangle|^2 \le C_K \|f\|_2^2$ holds
  (`inner_frameOp_wedmdBumpLp_le`), whereas both intermediate $L^1$ inequalities in
  $\sum_{k=0}^K |\langle f, \psi_k \rangle|^2 \le \|f\|_1^2 \le C_K \|f\|_2^2$ fail on admissible
  Section 2.1 bump grids (`wedmd_l1_sq_not_le_frameConst_counterexample`,
  `wedmd_frameSum_not_le_l1_sq_counterexample`).
- In `arXiv:2607.25950v1`, Section 2.2 (p. 6, ll. 280, 286–289), substituting
  $t = c_k + \frac{r}{2}\tau$ into $\int_0^{t_f} \mathbf{R}(t, \mathbf{x})
  (\boldsymbol{\Lambda}\psi_k(t) + \dot{\psi}_k(t))\,dt$ introduces a Jacobian factor $r/2$ on
  $\boldsymbol{\Lambda}\tilde{\psi}(\tau)$ while $(r/2)(2/r) = 1$ preserves the $+$ sign on
  $\dot{\tilde{\psi}}(\tau)$ (`wedmd_rescaled_residual_integral_eq`,
  `wedmd_galerkin_orthogonality_rescaled_iff`), rather than giving
  $\int_{-1}^1 \mathbf{R}(c_k + \frac{r}{2}\tau, \mathbf{x})(\boldsymbol{\Lambda}\tilde{\psi} -
  \dot{\tilde{\psi}})\,d\tau$. As $r \to 0^+$, the unscaled weak residual integral converges to $0$
  (`tendsto_wedmd_residual_integral_zero`), and dividing by $r$ yields
  $(\int_0^1 \tilde{\psi}_p(\tau)\,d\tau)\,\bigl((\mathbf{R}(c_k, \mathbf{x})\boldsymbol{\Lambda})_m
  - \partial_t \mathbf{R}(t, \mathbf{x})_m|_{t = c_k}\bigr)$
  (`tendsto_inv_r_smul_wedmd_residual_integral`,
  `wedmd_rescaled_residual_sign_and_limit_counterexample`).
-/

public section

namespace Papers.arxiv_2607_25950

open Filter FiniteFrame MeasureTheory Set
open scoped InnerProductSpace Matrix Topology

/-! ### 1. Finite-frame subspace $T(s)$ and orthogonal decompositions for `FiniteFrame.frameOp` -/

section FrameOperator

variable (𝕜 : Type*) {H κ : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [Fintype κ]

/-- Test-function frame subspace $T(s) = \mathrm{rng}(\mathbf{F}_s) =
\{\sum_{k \in \kappa} \langle \psi_k, f \rangle_{\mathbb{K}} \psi_k : f \in H\}$, defined as the
range of the canonical finite-rank frame operator `FiniteFrame.frameOp 𝕜 ψ`. -/
@[nolint defsWithUnderscore]
noncomputable def wedmdFrameSubspace (ψ : κ → H) : Submodule 𝕜 H :=
  LinearMap.range (FiniteFrame.frameOp 𝕜 ψ : H →ₗ[𝕜] H)

lemma wedmdFrameSubspace_def (ψ : κ → H) :
    wedmdFrameSubspace 𝕜 ψ = LinearMap.range (FiniteFrame.frameOp 𝕜 ψ : H →ₗ[𝕜] H) := by rfl

@[simp, grind =]
theorem mem_wedmdFrameSubspace_iff (ψ : κ → H) (g : H) :
    g ∈ wedmdFrameSubspace 𝕜 ψ ↔ ∃ f : H, FiniteFrame.frameOp 𝕜 ψ f = g :=
  LinearMap.mem_range

private lemma wedmdFrameSubspace_le_span (ψ : κ → H) :
    wedmdFrameSubspace 𝕜 ψ ≤ Submodule.span 𝕜 (Set.range ψ) := by
  intro g hg
  obtain ⟨f, rfl⟩ := (mem_wedmdFrameSubspace_iff 𝕜 ψ g).mp hg
  rw [FiniteFrame.frameOp_apply]
  exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

private lemma hasOrthogonalProjection_wedmdFrameSubspace (ψ : κ → H) :
    (wedmdFrameSubspace 𝕜 ψ).HasOrthogonalProjection := by
  have : FiniteDimensional 𝕜 (Submodule.span 𝕜 (Set.range ψ)) :=
    FiniteDimensional.span_of_finite 𝕜 (Set.finite_range ψ)
  have : FiniteDimensional 𝕜 (wedmdFrameSubspace 𝕜 ψ) :=
    Submodule.finiteDimensional_of_le (wedmdFrameSubspace_le_span 𝕜 ψ)
  exact @Submodule.HasOrthogonalProjection.ofCompleteSpace 𝕜 H _ _ _ (wedmdFrameSubspace 𝕜 ψ) _

/-- **Kernel characterization for `FiniteFrame.frameOp`.** A vector $g \in H$ lies in
$\ker(\mathbf{F}_s)$ if and only if $\langle g, \psi_k \rangle_{\mathbb{K}} = 0$ for every
$k \in \kappa$. -/
@[grind =]
theorem mem_ker_frameOp_iff (ψ : κ → H) (g : H) :
    g ∈ LinearMap.ker (FiniteFrame.frameOp 𝕜 ψ : H →ₗ[𝕜] H) ↔ ∀ k : κ, ⟪g, ψ k⟫_𝕜 = 0 := by
  rw [LinearMap.mem_ker]
  refine ⟨fun hg k ↦ ?_, fun h ↦ ?_⟩
  · change FiniteFrame.frameOp 𝕜 ψ g = 0 at hg
    have hsum : ∑ j : κ, ‖⟪ψ j, g⟫_𝕜‖ ^ 2 = 0 := by
      rw [← FiniteFrame.re_inner_frameOp_self (𝕜 := 𝕜) ψ g, hg, inner_zero_left, map_zero]
    have hk0 : ‖⟪ψ k, g⟫_𝕜‖ = 0 := sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hsum k (Finset.mem_univ k))
    exact norm_eq_zero.mp (by rwa [norm_inner_symm])
  · change FiniteFrame.frameOp 𝕜 ψ g = 0
    rw [FiniteFrame.frameOp_apply]
    exact Finset.sum_eq_zero fun k _ ↦ by
      rw [← inner_conj_symm (ψ k) g, h k, map_zero, zero_smul]

/-- **Range-span identity $T(s) = \mathrm{span}\{\psi_k : k \in \kappa\}$.** The range of the
finite-rank frame operator $\mathbf{F}_s$ coincides with the linear span of the test functions. -/
theorem wedmdFrameSubspace_eq_span (ψ : κ → H) :
    wedmdFrameSubspace 𝕜 ψ = Submodule.span 𝕜 (Set.range ψ) := by
  have : (wedmdFrameSubspace 𝕜 ψ).HasOrthogonalProjection :=
    hasOrthogonalProjection_wedmdFrameSubspace 𝕜 ψ
  refine le_antisymm (wedmdFrameSubspace_le_span 𝕜 ψ) fun v hv ↦ ?_
  obtain ⟨u, hu, w, hw, rfl⟩ := (wedmdFrameSubspace 𝕜 ψ).exists_add_mem_mem_orthogonal v
  have hw_span : w ∈ Submodule.span 𝕜 (Set.range ψ) := by
    simpa only [add_sub_cancel_left] using
      Submodule.sub_mem _ hv (wedmdFrameSubspace_le_span 𝕜 ψ hu)
  have hinner0 : ⟪FiniteFrame.frameOp 𝕜 ψ w, w⟫_𝕜 = 0 :=
    (Submodule.mem_orthogonal (wedmdFrameSubspace 𝕜 ψ) w).mp hw _
      ((mem_wedmdFrameSubspace_iff 𝕜 ψ _).mpr ⟨w, rfl⟩)
  have hsum0 : ∑ k : κ, ‖⟪ψ k, w⟫_𝕜‖ ^ 2 = 0 := by
    rw [← FiniteFrame.re_inner_frameOp_self (𝕜 := 𝕜) ψ w, hinner0, map_zero]
  have hker : ∀ k : κ, ⟪w, ψ k⟫_𝕜 = 0 := fun k ↦ by
    have hk0 : ‖⟪ψ k, w⟫_𝕜‖ = 0 := sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hsum0 k (Finset.mem_univ k))
    exact norm_eq_zero.mp (by rwa [norm_inner_symm])
  have hw_inner : ∀ z ∈ Submodule.span 𝕜 (Set.range ψ), ⟪w, z⟫_𝕜 = 0 := fun z hz ↦
    Submodule.span_induction (fun _ ⟨k, hk⟩ ↦ hk ▸ hker k) (inner_zero_right w)
      (fun _ _ _ _ hx hy ↦ by rw [inner_add_right, hx, hy, add_zero])
      (fun c _ _ hx ↦ by rw [inner_smul_right, hx, mul_zero]) hz
  have hw0 : w = 0 := inner_self_eq_zero.mp (hw_inner w hw_span)
  simpa only [hw0, add_zero] using hu

/-- **Orthogonal decomposition $H = T(s) \oplus T(s)^\perp$.** -/
theorem isCompl_wedmdFrameSubspace_orthogonal (ψ : κ → H) :
    IsCompl (wedmdFrameSubspace 𝕜 ψ) (wedmdFrameSubspace 𝕜 ψ)ᗮ := by
  have : (wedmdFrameSubspace 𝕜 ψ).HasOrthogonalProjection :=
    hasOrthogonalProjection_wedmdFrameSubspace 𝕜 ψ
  exact (wedmdFrameSubspace 𝕜 ψ).isCompl_orthogonal

/-- **Identity $\ker(\mathbf{F}_s) = T(s)^\perp$.** The kernel of `FiniteFrame.frameOp` equals the
orthogonal complement of its range $T(s)$. -/
theorem ker_frameOp_eq_orthogonal (ψ : κ → H) :
    LinearMap.ker (FiniteFrame.frameOp 𝕜 ψ : H →ₗ[𝕜] H) = (wedmdFrameSubspace 𝕜 ψ)ᗮ := by
  ext g
  rw [mem_ker_frameOp_iff, Submodule.mem_orthogonal]
  refine ⟨fun hg u hu ↦ ?_, fun hg k ↦ ?_⟩
  · obtain ⟨f, rfl⟩ := (mem_wedmdFrameSubspace_iff 𝕜 ψ u).mp hu
    rw [FiniteFrame.inner_frameOp_left]
    exact Finset.sum_eq_zero fun k _ ↦ by
      rw [← inner_conj_symm (ψ k) g, hg k, map_zero, mul_zero]
  · have hFg : ⟪FiniteFrame.frameOp 𝕜 ψ g, g⟫_𝕜 = 0 :=
      hg (FiniteFrame.frameOp 𝕜 ψ g) ((mem_wedmdFrameSubspace_iff 𝕜 ψ _).mpr ⟨g, rfl⟩)
    have hsum : ∑ j : κ, ‖⟪ψ j, g⟫_𝕜‖ ^ 2 = 0 := by
      rw [← FiniteFrame.re_inner_frameOp_self (𝕜 := 𝕜) ψ g, hFg, map_zero]
    have hk0 : ‖⟪ψ k, g⟫_𝕜‖ = 0 := sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hsum k (Finset.mem_univ k))
    exact norm_eq_zero.mp (by rwa [norm_inner_symm])

/-- The range and kernel of `FiniteFrame.frameOp` are mutually orthogonal subspaces of $H$. -/
theorem isOrtho_range_ker_frameOp (ψ : κ → H) :
    LinearMap.range (FiniteFrame.frameOp 𝕜 ψ : H →ₗ[𝕜] H) ⟂
      LinearMap.ker (FiniteFrame.frameOp 𝕜 ψ : H →ₗ[𝕜] H) :=
  (Submodule.isOrtho_iff_le.mpr
    (by rw [ker_frameOp_eq_orthogonal, wedmdFrameSubspace_def])).symm

/-- **Range–kernel orthogonal decomposition $H = \mathrm{rng}(\mathbf{F}_s) \oplus
\ker(\mathbf{F}_s)$.** -/
theorem isCompl_range_ker_frameOp (ψ : κ → H) :
    IsCompl (LinearMap.range (FiniteFrame.frameOp 𝕜 ψ : H →ₗ[𝕜] H))
      (LinearMap.ker (FiniteFrame.frameOp 𝕜 ψ : H →ₗ[𝕜] H)) := by
  rw [ker_frameOp_eq_orthogonal, ← wedmdFrameSubspace_def]
  exact isCompl_wedmdFrameSubspace_orthogonal 𝕜 ψ

end FrameOperator

section LpSpecialization

/-- Explicit $L^2([0, t_f])$ orthogonal decomposition
$L^2([0, t_f]) = T(s) \oplus T(s)^\perp$ for a finite family of test functions in
`Lp 𝕜 2 (volume.restrict (Set.Icc 0 tf))`. -/
theorem isCompl_wedmdFrameSubspace_Lp (𝕜 : Type*) {κ : Type*} [RCLike 𝕜] [Fintype κ] (tf : ℝ)
    (ψLp : κ → Lp 𝕜 2 (volume.restrict (Set.Icc 0 tf))) :
    IsCompl (wedmdFrameSubspace 𝕜 ψLp) (wedmdFrameSubspace 𝕜 ψLp)ᗮ :=
  isCompl_wedmdFrameSubspace_orthogonal 𝕜 ψLp

/-- Explicit $L^2([0, t_f])$ range–kernel decomposition
$L^2([0, t_f]) = \mathrm{rng}(\mathbf{F}_s) \oplus \ker(\mathbf{F}_s)$ for a finite family of test
functions in `Lp 𝕜 2 (volume.restrict (Set.Icc 0 tf))`. -/
theorem isCompl_range_ker_frameOp_Lp (𝕜 : Type*) {κ : Type*} [RCLike 𝕜] [Fintype κ] (tf : ℝ)
    (ψLp : κ → Lp 𝕜 2 (volume.restrict (Set.Icc 0 tf))) :
    IsCompl
      (LinearMap.range (FiniteFrame.frameOp 𝕜 ψLp :
        Lp 𝕜 2 (volume.restrict (Set.Icc 0 tf)) →ₗ[𝕜] Lp 𝕜 2 (volume.restrict (Set.Icc 0 tf))))
      (LinearMap.ker (FiniteFrame.frameOp 𝕜 ψLp :
        Lp 𝕜 2 (volume.restrict (Set.Icc 0 tf)) →ₗ[𝕜] Lp 𝕜 2 (volume.restrict (Set.Icc 0 tf)))) :=
  isCompl_range_ker_frameOp 𝕜 ψLp

end LpSpecialization

/-! ### 2. Minkowski inequality, frame bounds, concrete $C_K$ formula, and $L^1$ counterexamples -/

section MinkowskiAndFrameBounds

/-- **Continuous interval-integral Minkowski inequality.** For $0 \le t_f$, real test functions
$\psi : \kappa \to \mathbb{R} \to \mathbb{R}$ continuous on $[0, t_f]$, and a signal
$f : \mathbb{R} \to \mathbb{K}$ continuous on $[0, t_f]$,
$\bigl(\sum_{k \in \kappa} \|\int_0^{t_f} \psi_k(t)\,f(t)\,dt\|^2\bigr)^{1/2} \le
\int_0^{t_f} \|f(t)\|\,\bigl(\sum_{k \in \kappa} \psi_k(t)^2\bigr)^{1/2}\,dt$. -/
theorem sqrt_sum_norm_integral_smul_sq_le {κ 𝕜 : Type*} [Fintype κ] [RCLike 𝕜]
    {tf : ℝ} (htf : 0 ≤ tf) {ψ : κ → ℝ → ℝ}
    (hψ : ∀ k : κ, ContinuousOn (ψ k) (Set.Icc 0 tf))
    {f : ℝ → 𝕜} (hf : ContinuousOn f (Set.Icc 0 tf)) :
    Real.sqrt (∑ k : κ, ‖∫ t in (0 : ℝ)..tf, (ψ k t) • f t‖ ^ 2) ≤
      ∫ t in (0 : ℝ)..tf, ‖f t‖ * Real.sqrt (∑ k : κ, (ψ k t) ^ 2) := by
  let I : κ → 𝕜 := fun k ↦ ∫ t in (0 : ℝ)..tf, (ψ k t) • f t
  let S : ℝ := ∑ k : κ, ‖I k‖ ^ 2
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hS_nonneg with hS0 | hS_pos
  · change Real.sqrt S ≤ _
    rw [← hS0, Real.sqrt_zero]
    exact intervalIntegral.integral_nonneg htf fun _ _ ↦
      mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  · have hsqrt_pos : 0 < Real.sqrt S := Real.sqrt_pos.mpr hS_pos
    have hterm_eq : ∀ k : κ, ‖I k‖ ^ 2 =
        ∫ t in (0 : ℝ)..tf, RCLike.re (starRingEnd 𝕜 (I k) * ((ψ k t) • f t)) := by
      intro k
      have hmul_int : IntervalIntegrable (fun t ↦ starRingEnd 𝕜 (I k) * ((ψ k t) • f t))
          volume 0 tf := (((hψ k).smul hf).intervalIntegrable_of_Icc htf).const_mul _
      have hre := RCLike.reCLM.intervalIntegral_comp_comm hmul_int
      dsimp only [RCLike.reCLM_apply] at hre
      rw [hre, intervalIntegral.integral_const_mul]
      change ‖I k‖ ^ 2 = RCLike.re (starRingEnd 𝕜 (I k) * I k)
      rw [mul_comm, RCLike.mul_conj, ← RCLike.ofReal_pow, RCLike.ofReal_re]
    have hint_re : ∀ k ∈ (Finset.univ : Finset κ),
        IntervalIntegrable (fun t ↦ RCLike.re (starRingEnd 𝕜 (I k) * ((ψ k t) • f t)))
          volume 0 tf := fun k _ ↦
      (RCLike.continuous_re.comp_continuousOn
        (continuousOn_const.mul ((hψ k).smul hf))).intervalIntegrable_of_Icc htf
    have hlhs_int : IntervalIntegrable
        (fun t ↦ ∑ k : κ, RCLike.re (starRingEnd 𝕜 (I k) * ((ψ k t) • f t))) volume 0 tf :=
      (continuousOn_finsetSum _ fun k _ ↦ RCLike.continuous_re.comp_continuousOn
        (continuousOn_const.mul ((hψ k).smul hf))).intervalIntegrable_of_Icc htf
    have hrhs_cont : ContinuousOn
        (fun t ↦ ‖f t‖ * Real.sqrt (∑ k : κ, (ψ k t) ^ 2)) (Set.Icc 0 tf) :=
      hf.norm.mul (Real.continuous_sqrt.comp_continuousOn
        (continuousOn_finsetSum _ fun k _ ↦ (hψ k).pow 2))
    have hptwise : ∀ t ∈ Set.Icc 0 tf,
        (∑ k : κ, RCLike.re (starRingEnd 𝕜 (I k) * ((ψ k t) • f t))) ≤
          Real.sqrt S * (‖f t‖ * Real.sqrt (∑ k : κ, (ψ k t) ^ 2)) := fun t _ ↦
      calc
        ∑ k : κ, RCLike.re (starRingEnd 𝕜 (I k) * ((ψ k t) • f t))
            ≤ ∑ k : κ, ‖starRingEnd 𝕜 (I k) * ((ψ k t) • f t)‖ :=
          Finset.sum_le_sum fun k _ ↦ RCLike.re_le_norm _
        _ = ‖f t‖ * ∑ k : κ, ‖I k‖ * |ψ k t| := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [norm_mul, RCLike.norm_conj, norm_smul, Real.norm_eq_abs]; ring
        _ ≤ ‖f t‖ * (Real.sqrt S * Real.sqrt (∑ k : κ, (ψ k t) ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (by simpa only [S, sq_abs] using
              Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun k ↦ ‖I k‖) (fun k ↦ |ψ k t|))
            (norm_nonneg _)
        _ = Real.sqrt S * (‖f t‖ * Real.sqrt (∑ k : κ, (ψ k t) ^ 2)) := by ring
    have hint_le : S ≤ Real.sqrt S * ∫ t in (0 : ℝ)..tf,
        ‖f t‖ * Real.sqrt (∑ k : κ, (ψ k t) ^ 2) :=
      calc
        S = ∫ t in (0 : ℝ)..tf, ∑ k : κ, RCLike.re (starRingEnd 𝕜 (I k) * ((ψ k t) • f t)) := by
          change ∑ k : κ, ‖I k‖ ^ 2 = _
          simp_rw [hterm_eq]; exact (intervalIntegral.integral_finsetSum hint_re).symm
        _ ≤ ∫ t in (0 : ℝ)..tf, Real.sqrt S * (‖f t‖ * Real.sqrt (∑ k : κ, (ψ k t) ^ 2)) :=
          intervalIntegral.integral_mono_on htf hlhs_int
            ((continuousOn_const.mul hrhs_cont).intervalIntegrable_of_Icc (μ := volume) htf)
            hptwise
        _ = Real.sqrt S * ∫ t in (0 : ℝ)..tf, ‖f t‖ * Real.sqrt (∑ k : κ, (ψ k t) ^ 2) :=
          intervalIntegral.integral_const_mul _ _
    have hmul_le : Real.sqrt S * Real.sqrt S ≤
        Real.sqrt S * ∫ t in (0 : ℝ)..tf, ‖f t‖ * Real.sqrt (∑ k : κ, (ψ k t) ^ 2) := by
      rwa [Real.mul_self_sqrt hS_nonneg]
    exact le_of_mul_le_mul_left hmul_le hsqrt_pos

/-- **Quadratic-form upper frame bound.** For every finite family $\psi : \kappa \to H$ and
$f \in H$, $\mathrm{re}\langle \mathbf{F}_s f, f \rangle_{\mathbb{K}} \le
\bigl(\sum_{k \in \kappa} \|\psi_k\|^2\bigr)\,\|f\|^2$. -/
theorem re_inner_frameOp_self_le (𝕜 : Type*) {H κ : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [Fintype κ] (ψ : κ → H) (f : H) :
    RCLike.re ⟪FiniteFrame.frameOp 𝕜 ψ f, f⟫_𝕜 ≤ (∑ k : κ, ‖ψ k‖ ^ 2) * ‖f‖ ^ 2 := by
  rw [FiniteFrame.re_inner_frameOp_self, Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hcs : ‖⟪ψ k, f⟫_𝕜‖ ≤ ‖ψ k‖ * ‖f‖ := norm_inner_le_norm (ψ k) f
  calc
    ‖⟪ψ k, f⟫_𝕜‖ ^ 2 = ‖⟪ψ k, f⟫_𝕜‖ * ‖⟪ψ k, f⟫_𝕜‖ := sq _
    _ ≤ (‖ψ k‖ * ‖f‖) * (‖ψ k‖ * ‖f‖) := mul_self_le_mul_self (norm_nonneg _) hcs
    _ = ‖ψ k‖ ^ 2 * ‖f‖ ^ 2 := by ring

/-- **Operator-norm upper bound for `FiniteFrame.frameOp`.** We have
$\|\mathbf{F}_s\| \le \sum_{k \in \kappa} \|\psi_k\|^2$. -/
theorem opNorm_frameOp_le (𝕜 : Type*) {H κ : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [Fintype κ] (ψ : κ → H) :
    ‖FiniteFrame.frameOp 𝕜 ψ‖ ≤ ∑ k : κ, ‖ψ k‖ ^ 2 := by
  rw [FiniteFrame.frameOp_def]
  exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun k _ ↦ by
    rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, sq])

/-- On the unit sphere of any inner-product space $H$, the Rayleigh functional
$f \mapsto \mathrm{re}\langle \mathbf{F}_s f, f \rangle_{\mathbb{K}}$ is bounded above by
$\sum_{k \in \kappa} \|\psi_k\|^2$. -/
theorem bddAbove_re_inner_frameOp_sphere (𝕜 : Type*) {H κ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [Fintype κ] (ψ : κ → H) :
    BddAbove
      ((fun f : H ↦ RCLike.re ⟪FiniteFrame.frameOp 𝕜 ψ f, f⟫_𝕜) '' Metric.sphere (0 : H) 1) := by
  refine ⟨∑ k : κ, ‖ψ k‖ ^ 2, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  have hle := re_inner_frameOp_self_le 𝕜 ψ f
  rwa [mem_sphere_zero_iff_norm.mp hf, one_pow, mul_one] at hle

/-- For $0 < t_f$, the unit sphere of $L^2([0, t_f]) =
\mathrm{Lp}\;\mathbb{K}\;2\;(\mathrm{volume.restrict}(\mathrm{Icc}\;0\;t_f))$ is nonempty, witnessed
by the normalized constant $(1 / \sqrt{t_f})$. -/
theorem nonempty_sphere_Lp_Icc (𝕜 : Type*) [RCLike 𝕜] {tf : ℝ} (htf : 0 < tf) :
    (Metric.sphere (0 : Lp 𝕜 2 (volume.restrict (Set.Icc 0 tf))) 1).Nonempty := by
  let μ := volume.restrict (Set.Icc 0 tf)
  have hμ_univ : μ Set.univ ≠ ⊤ := by
    simp only [μ, Measure.restrict_apply_univ]; exact measure_Icc_lt_top.ne
  let g : Lp 𝕜 2 μ := indicatorConstLp 2 MeasurableSet.univ hμ_univ (1 : 𝕜)
  have hg_sq : ‖g‖ ^ 2 = tf := by
    have hinner := L2.inner_indicatorConstLp_one_indicatorConstLp_one (𝕜 := 𝕜) (μ := μ)
      MeasurableSet.univ MeasurableSet.univ hμ_univ hμ_univ
    rw [Set.univ_inter] at hinner
    have hreal : μ.real Set.univ = tf := by
      simp [μ, Measure.real_def, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal htf.le]
    have hre : RCLike.re ⟪g, g⟫_𝕜 = tf := by
      change RCLike.re ⟪indicatorConstLp 2 MeasurableSet.univ hμ_univ (1 : 𝕜),
        indicatorConstLp 2 MeasurableSet.univ hμ_univ (1 : 𝕜)⟫_𝕜 = tf
      rw [hinner, hreal, RCLike.ofReal_re]
    have hself : RCLike.re ⟪g, g⟫_𝕜 = ‖g‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]
    exact hself.symm.trans hre
  have hg_norm : ‖g‖ = Real.sqrt tf := by rw [← Real.sqrt_sq (norm_nonneg g), hg_sq]
  refine ⟨(Real.sqrt tf)⁻¹ • g, ?_⟩
  rw [mem_sphere_zero_iff_norm, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), hg_norm,
    inv_mul_cancel₀ (Real.sqrt_pos.mpr htf).ne']

/-- **Rayleigh-quotient supremum bound on $L^2([0, t_f])$.** For $0 < t_f$ and any finite test
family $\psi_{Lp} : \kappa \to L^2([0, t_f])$, the supremum of
$\mathrm{re}\langle \mathbf{F}_s f, f \rangle_{\mathbb{K}}$ over $\|f\|_2 = 1$ is nonnegative and at
most $\sum_{k \in \kappa} \|\psi_{Lp, k}\|_2^2$. -/
theorem csSup_re_inner_frameOp_sphere_Lp_le (𝕜 : Type*) {κ : Type*} [RCLike 𝕜] [Fintype κ]
    {tf : ℝ} (htf : 0 < tf)
    (ψLp : κ → Lp 𝕜 2 (volume.restrict (Set.Icc 0 tf))) :
    0 ≤ sSup ((fun f ↦ RCLike.re ⟪FiniteFrame.frameOp 𝕜 ψLp f, f⟫_𝕜) ''
        Metric.sphere (0 : Lp 𝕜 2 (volume.restrict (Set.Icc 0 tf))) 1) ∧
      sSup ((fun f ↦ RCLike.re ⟪FiniteFrame.frameOp 𝕜 ψLp f, f⟫_𝕜) ''
        Metric.sphere (0 : Lp 𝕜 2 (volume.restrict (Set.Icc 0 tf))) 1) ≤
        ∑ k : κ, ‖ψLp k‖ ^ 2 := by
  obtain ⟨u, hu⟩ := nonempty_sphere_Lp_Icc 𝕜 htf
  have hu_nn : 0 ≤ RCLike.re ⟪FiniteFrame.frameOp 𝕜 ψLp u, u⟫_𝕜 := by
    rw [FiniteFrame.re_inner_frameOp_self]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine ⟨hu_nn.trans (le_csSup (bddAbove_re_inner_frameOp_sphere 𝕜 ψLp) ⟨u, hu, rfl⟩),
    csSup_le ⟨_, ⟨u, hu, rfl⟩⟩ ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  have hle := re_inner_frameOp_self_le 𝕜 ψLp f
  rwa [mem_sphere_zero_iff_norm.mp hf, one_pow, mul_one] at hle

end MinkowskiAndFrameBounds

section ConcreteBumpFrame

/-- Every real-valued function continuous on $[0, t_f]$ belongs to $L^2([0, t_f])$. -/
theorem memLp_two_Icc_of_continuousOn {tf : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 tf)) :
    MemLp f 2 (volume.restrict (Set.Icc 0 tf)) := by
  rw [memLp_two_iff_integrable_sq (hf.aestronglyMeasurable measurableSet_Icc)]
  exact (hf.pow 2).integrableOn_compact isCompact_Icc

/-- Concrete $L^2([0, t_f])$ element representing the translated and rescaled polynomial bump test
function `wedmdTestFunc p r c` for $0 < p$ and $0 < r$. -/
@[nolint defsWithUnderscore]
noncomputable def wedmdBumpLp {p : ℝ} (hp : 0 < p) (tf r : ℝ) (hr : 0 < r) (c : ℝ) :
    Lp ℝ 2 (volume.restrict (Set.Icc 0 tf)) :=
  (memLp_two_Icc_of_continuousOn (continuous_wedmdTestFunc hp r hr c).continuousOn).toLp
    (wedmdTestFunc p r c)

lemma wedmdBumpLp_def {p : ℝ} (hp : 0 < p) (tf r : ℝ) (hr : 0 < r) (c : ℝ) :
    wedmdBumpLp hp tf r hr c =
      (memLp_two_Icc_of_continuousOn (continuous_wedmdTestFunc hp r hr c).continuousOn).toLp
        (wedmdTestFunc p r c) := by rfl

/-- Almost-everywhere evaluation of `wedmdBumpLp` as `wedmdTestFunc` on $[0, t_f]$. -/
theorem coeFn_wedmdBumpLp {p : ℝ} (hp : 0 < p) (tf r : ℝ) (hr : 0 < r) (c : ℝ) :
    (wedmdBumpLp hp tf r hr c : ℝ → ℝ) =ᵐ[volume.restrict (Set.Icc 0 tf)]
      wedmdTestFunc p r c := by
  rw [wedmdBumpLp_def]
  exact (memLp_two_Icc_of_continuousOn (continuous_wedmdTestFunc hp r hr c).continuousOn).coeFn_toLp

/-- For $0 < p$, $0 < r$, $0 \le t_f$, and any $f \in L^2([0, t_f])$, the $L^2$ inner product
$\langle f, \psi_{p,r,c} \rangle_{L^2([0, t_f])}$ equals the interval integral
$\int_0^{t_f} f(t)\,\psi_{p,r,c}(t)\,dt$. -/
theorem inner_wedmdBumpLp_right {p : ℝ} (hp : 0 < p) {tf : ℝ} (htf : 0 ≤ tf) (r : ℝ)
    (hr : 0 < r) (c : ℝ) (f : Lp ℝ 2 (volume.restrict (Set.Icc 0 tf))) :
    ⟪f, wedmdBumpLp hp tf r hr c⟫_ℝ = ∫ t in (0 : ℝ)..tf, f t * wedmdTestFunc p r c t := by
  rw [L2.inner_def]
  have hae : (fun t : ℝ ↦ ⟪f t, (wedmdBumpLp hp tf r hr c : ℝ → ℝ) t⟫_ℝ)
      =ᵐ[volume.restrict (Set.Icc 0 tf)] fun t : ℝ ↦ f t * wedmdTestFunc p r c t := by
    filter_upwards [coeFn_wedmdBumpLp hp tf r hr c] with t ht
    rw [ht, real_inner_eq_re_inner, RCLike.inner_apply, RCLike.conj_to_real, RCLike.re_to_real,
      mul_comm]
  rw [integral_congr_ae hae, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le htf]

/-- Squared $L^2([0, t_f])$ norm of `wedmdBumpLp` for $0 < p$, $0 < r$, and $0 \le t_f$. -/
theorem norm_wedmdBumpLp_sq_eq {p : ℝ} (hp : 0 < p) {tf : ℝ} (htf : 0 ≤ tf) (r : ℝ)
    (hr : 0 < r) (c : ℝ) :
    ‖wedmdBumpLp hp tf r hr c‖ ^ 2 = ∫ t in (0 : ℝ)..tf, (wedmdTestFunc p r c t) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq,
    inner_wedmdBumpLp_right hp htf r hr c (wedmdBumpLp hp tf r hr c),
    intervalIntegral.integral_of_le htf, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  have hae : (fun t : ℝ ↦ (wedmdBumpLp hp tf r hr c : ℝ → ℝ) t * wedmdTestFunc p r c t)
      =ᵐ[volume.restrict (Set.Icc 0 tf)] fun t : ℝ ↦ (wedmdTestFunc p r c t) ^ 2 := by
    filter_upwards [coeFn_wedmdBumpLp hp tf r hr c] with t ht
    rw [ht, sq]
  rw [integral_congr_ae hae, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le htf]

/-- **Continuous-time Gram-matrix nullspace characterization via `wedmdBumpLp`.** For $0 < p$,
$0 < r$, $0 \le t_f$, and a real observable dictionary $\theta$ continuous along $y$ on $[0, t_f]$,
a weight vector $w : \eta \to \mathbb{R}$ satisfies $G w = 0$ if and only if the $L^2([0, t_f])$
lift of $t \mapsto \sum_l w_l \theta_l(y(t))$ lies in $\ker(\mathbf{F}_s)$. -/
theorem wedmdGramMatrix_mulVec_eq_zero_iff_mem_ker_wedmdBumpLp
    {E κ η : Type*} [Fintype κ] [Fintype η] {p tf r : ℝ} (hp : 0 < p) (hr : 0 < r) (htf : 0 ≤ tf)
    (c : κ → ℝ) {θ : E → η → ℝ} {y : ℝ → E}
    (hθ : ContinuousOn (fun t ↦ θ (y t)) (Set.Icc 0 tf)) (w : η → ℝ) :
    wedmdGramMatrix tf (fun k ↦ wedmdTestFunc p r (c k)) θ y *ᵥ w = 0 ↔
      (memLp_two_Icc_of_continuousOn (f := fun t ↦ ∑ l : η, w l * θ (y t) l)
        (continuousOn_finsetSum _ fun l _ ↦
          continuousOn_const.mul ((continuous_apply l).comp_continuousOn hθ))).toLp _ ∈
        LinearMap.ker (FiniteFrame.frameOp ℝ (fun k : κ ↦ wedmdBumpLp hp tf r hr (c k)) :
          Lp ℝ 2 (volume.restrict (Set.Icc 0 tf)) →ₗ[ℝ]
            Lp ℝ 2 (volume.restrict (Set.Icc 0 tf))) := by
  let hφ := memLp_two_Icc_of_continuousOn (f := fun t ↦ ∑ l : η, w l * θ (y t) l)
    (continuousOn_finsetSum _ fun l _ ↦
      continuousOn_const.mul ((continuous_apply l).comp_continuousOn hθ))
  rw [funext_iff, mem_ker_frameOp_iff]
  refine forall_congr' fun k ↦ ?_
  rw [Pi.zero_apply, wedmdGramMatrix_mulVec_apply (ψ := fun k ↦ wedmdTestFunc p r (c k)) htf hθ
    (continuous_wedmdTestFunc hp r hr (c k)).continuousOn w,
    inner_wedmdBumpLp_right hp htf r hr (c k) (hφ.toLp _),
    intervalIntegral.integral_of_le htf, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  have hae : (fun t : ℝ ↦ (hφ.toLp _ : ℝ → ℝ) t * wedmdTestFunc p r (c k) t)
      =ᵐ[volume.restrict (Set.Icc 0 tf)]
        fun t : ℝ ↦ (wedmdTestFunc p r (c k) t) • ∑ l : η, w l * θ (y t) l := by
    filter_upwards [hφ.coeFn_toLp] with t ht
    rw [ht, smul_eq_mul, mul_comm]
  rw [← integral_congr_ae hae, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le htf, eq_comm]

/-- Paper frame-bound constant
$C_K = \frac{r}{2}(K + 1)\int_{-1}^1 (1 - \tau^2)^{2p}\,d\tau$ for $K + 1$ polynomial bumps of
width $r$ and exponent $p$. -/
@[nolint defsWithUnderscore]
noncomputable def wedmdBumpFrameConst (p r : ℝ) (K : ℕ) : ℝ :=
  (r / 2) * ((K : ℝ) + 1) * ∫ τ in (-1 : ℝ)..1, (1 - τ ^ 2) ^ (2 * p)

lemma wedmdBumpFrameConst_def (p r : ℝ) (K : ℕ) :
    wedmdBumpFrameConst p r K =
      (r / 2) * ((K : ℝ) + 1) * ∫ τ in (-1 : ℝ)..1, (1 - τ ^ 2) ^ (2 * p) := by rfl

/-- For $0 \le p$ and $0 < r$, the frame constant $C_K$ is strictly positive. -/
theorem wedmdBumpFrameConst_pos {p r : ℝ} (hp : 0 ≤ p) (hr : 0 < r) (K : ℕ) :
    0 < wedmdBumpFrameConst p r K := by
  rw [wedmdBumpFrameConst_def]
  have hint_eq : ∫ τ in (-1 : ℝ)..1, (1 - τ ^ 2) ^ (2 * p) =
      ∫ τ in (-1 : ℝ)..1, wedmdRefBump (2 * p) τ :=
    intervalIntegral.integral_congr fun τ hτ ↦
      (wedmdRefBump_of_mem_Icc (Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1) ▸ hτ)).symm
  rw [hint_eq]
  exact mul_pos (mul_pos (half_pos hr) (by positivity)) (integral_wedmdRefBump_pos (by linarith))

/-- **Exact $C_K$ norm-square sum formula.** When $0 < p$, $0 < r$, and every center
$c_k$ ($k \in \mathrm{Fin}(K + 1)$) satisfies $r / 2 \le c_k \le t_f - r / 2$,
$\sum_{k=0}^K \|\psi_k\|_{L^2([0, t_f])}^2 = C_K$. -/
theorem sum_norm_wedmdBumpLp_sq_eq {p tf r : ℝ} {K : ℕ} (hp : 0 < p) (hr : 0 < r)
    {c : Fin (K + 1) → ℝ} (hc : ∀ k : Fin (K + 1), r / 2 ≤ c k ∧ c k ≤ tf - r / 2) :
    ∑ k : Fin (K + 1), ‖wedmdBumpLp hp tf r hr (c k)‖ ^ 2 = wedmdBumpFrameConst p r K := by
  have htf : 0 ≤ tf := by linarith [(hc 0).1, (hc 0).2]
  have hterm : ∀ k : Fin (K + 1), ‖wedmdBumpLp hp tf r hr (c k)‖ ^ 2 =
      (r / 2) * ∫ τ in (-1 : ℝ)..1, (1 - τ ^ 2) ^ (2 * p) := fun k ↦ by
    rw [norm_wedmdBumpLp_sq_eq hp htf r hr (c k),
      integral_sq_wedmdTestFunc_eq hp hr (hc k).1 (hc k).2]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one, wedmdBumpFrameConst_def]
  ring

/-- **General $C_K$ norm-square sum upper bound.** For $0 < p$, $0 < r$, $0 \le t_f$, and arbitrary
centers $c : \mathrm{Fin}(K + 1) \to \mathbb{R}$,
$\sum_{k=0}^K \|\psi_k\|_{L^2([0, t_f])}^2 \le C_K$. -/
theorem sum_norm_wedmdBumpLp_sq_le {p tf r : ℝ} {K : ℕ} (hp : 0 < p) (hr : 0 < r) (htf : 0 ≤ tf)
    (c : Fin (K + 1) → ℝ) :
    ∑ k : Fin (K + 1), ‖wedmdBumpLp hp tf r hr (c k)‖ ^ 2 ≤ wedmdBumpFrameConst p r K := by
  calc
    ∑ k : Fin (K + 1), ‖wedmdBumpLp hp tf r hr (c k)‖ ^ 2
        ≤ ∑ _k : Fin (K + 1), (r / 2) * ∫ τ in (-1 : ℝ)..1, (1 - τ ^ 2) ^ (2 * p) :=
      Finset.sum_le_sum fun k _ ↦
        (norm_wedmdBumpLp_sq_eq hp htf r hr (c k)).le.trans
          (integral_sq_wedmdTestFunc_le hp.le hr htf (c k))
    _ = wedmdBumpFrameConst p r K := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
        Nat.cast_one, wedmdBumpFrameConst_def]; ring

/-- **Sharp $L^2([0, t_f])$ bump-frame bound.** For $0 < p$, $0 < r$, $0 \le t_f$, arbitrary centers
$c : \mathrm{Fin}(K + 1) \to \mathbb{R}$, and any $f \in L^2([0, t_f])$,
$\langle \mathbf{F}_s f, f \rangle_{L^2([0, t_f])} \le C_K \|f\|_{L^2([0, t_f])}^2$. -/
theorem inner_frameOp_wedmdBumpLp_le {p tf r : ℝ} {K : ℕ} (hp : 0 < p) (hr : 0 < r)
    (htf : 0 ≤ tf) (c : Fin (K + 1) → ℝ)
    (f : Lp ℝ 2 (volume.restrict (Set.Icc 0 tf))) :
    ⟪FiniteFrame.frameOp ℝ (fun k : Fin (K + 1) ↦ wedmdBumpLp hp tf r hr (c k)) f, f⟫_ℝ ≤
      wedmdBumpFrameConst p r K * ‖f‖ ^ 2 :=
  (re_inner_frameOp_self_le ℝ (fun k ↦ wedmdBumpLp hp tf r hr (c k)) f).trans
    (mul_le_mul_of_nonneg_right (sum_norm_wedmdBumpLp_sq_le hp hr htf c) (sq_nonneg ‖f‖))

/-- **Rayleigh supremum bound $\sup_{\|f\|_2 = 1} \langle \mathbf{F}_s f, f \rangle \le C_K$ on
$L^2([0, t_f])$.** -/
theorem csSup_inner_frameOp_wedmdBumpLp_sphere_le {p tf r : ℝ} {K : ℕ}
    (hp : 0 < p) (hr : 0 < r) (htf : 0 < tf) (c : Fin (K + 1) → ℝ) :
    sSup ((fun f ↦
          ⟪FiniteFrame.frameOp ℝ (fun k : Fin (K + 1) ↦ wedmdBumpLp hp tf r hr (c k)) f, f⟫_ℝ) ''
        Metric.sphere (0 : Lp ℝ 2 (volume.restrict (Set.Icc 0 tf))) 1) ≤
      wedmdBumpFrameConst p r K :=
  (csSup_re_inner_frameOp_sphere_Lp_le ℝ htf
    (fun k : Fin (K + 1) ↦ wedmdBumpLp hp tf r hr (c k))).2.trans
      (sum_norm_wedmdBumpLp_sq_le hp hr htf.le c)

/-- **Uniform-in-$K$ rescaled bump-frame bound.** Rescaling each bump test function by
$1 / \sqrt{K + 1}$ yields the $K$-independent upper bound
$\langle \mathbf{F}_s^{(K)} f, f \rangle_{L^2([0, t_f])} \le
\frac{r}{2}\bigl(\int_{-1}^1 (1 - \tau^2)^{2p}\,d\tau\bigr)\,\|f\|_{L^2([0, t_f])}^2$. -/
theorem inner_frameOp_rescaled_le {p tf r : ℝ} {K : ℕ} (hp : 0 < p) (hr : 0 < r)
    (htf : 0 ≤ tf) (c : Fin (K + 1) → ℝ)
    (f : Lp ℝ 2 (volume.restrict (Set.Icc 0 tf))) :
    ⟪FiniteFrame.frameOp ℝ
        (fun k : Fin (K + 1) ↦ (1 / Real.sqrt ((K : ℝ) + 1)) • wedmdBumpLp hp tf r hr (c k)) f,
      f⟫_ℝ ≤
      (r / 2) * (∫ τ in (-1 : ℝ)..1, (1 - τ ^ 2) ^ (2 * p)) * ‖f‖ ^ 2 := by
  have hK1_pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hsum_rescaled :
      ∑ k : Fin (K + 1),
          ‖(1 / Real.sqrt ((K : ℝ) + 1)) • wedmdBumpLp hp tf r hr (c k)‖ ^ 2 ≤
        (r / 2) * ∫ τ in (-1 : ℝ)..1, (1 - τ ^ 2) ^ (2 * p) := by
    have hnorm_smul : ∀ k : Fin (K + 1),
        ‖(1 / Real.sqrt ((K : ℝ) + 1)) • wedmdBumpLp hp tf r hr (c k)‖ ^ 2 =
          ((K : ℝ) + 1)⁻¹ * ‖wedmdBumpLp hp tf r hr (c k)‖ ^ 2 := fun k ↦ by
      rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr (Real.sqrt_nonneg _)),
        mul_pow, one_div, inv_pow, Real.sq_sqrt hK1_pos.le]
    simp_rw [hnorm_smul, ← Finset.mul_sum]
    calc
      ((K : ℝ) + 1)⁻¹ * ∑ k : Fin (K + 1), ‖wedmdBumpLp hp tf r hr (c k)‖ ^ 2
          ≤ ((K : ℝ) + 1)⁻¹ * wedmdBumpFrameConst p r K :=
        mul_le_mul_of_nonneg_left (sum_norm_wedmdBumpLp_sq_le hp hr htf c)
          (inv_nonneg.mpr hK1_pos.le)
      _ = (r / 2) * ∫ τ in (-1 : ℝ)..1, (1 - τ ^ 2) ^ (2 * p) := by
        rw [wedmdBumpFrameConst_def]; field_simp [hK1_pos.ne']
  exact (re_inner_frameOp_self_le ℝ
    (fun k ↦ (1 / Real.sqrt ((K : ℝ) + 1)) • wedmdBumpLp hp tf r hr (c k)) f).trans
      (mul_le_mul_of_nonneg_right hsum_rescaled (sq_nonneg ‖f‖))

end ConcreteBumpFrame

section Line199Counterexamples

private lemma admissible_grid_params :
    wedmdOverlapSpacing 1 (27 / 64) 3 = 1 / 4 ∧
      wedmdTestCount 2 1 (27 / 64) 3 = 4 := by
  have hcbrt : ((27 : ℝ) / 64) ^ ((1 : ℝ) / 3) = 3 / 4 := by
    have hpow : ((3 : ℝ) / 4) ^ (3 : ℝ) = 27 / 64 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
    rw [← hpow, ← Real.rpow_mul (by norm_num)]; norm_num
  have hsqrt : Real.sqrt (1 - ((27 : ℝ) / 64) ^ ((1 : ℝ) / 3)) = 1 / 2 := by
    rw [hcbrt, show (1 : ℝ) - 3 / 4 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨by rw [wedmdOverlapSpacing_def, hsqrt]; norm_num, ?_⟩
  rw [wedmdTestCount_def, hsqrt,
    show 2 * ((2 : ℝ) - 1) / (1 * (1 / 2)) = ((4 : ℕ) : ℝ) by norm_num, Nat.ceil_natCast]

private lemma integral_one_sub_sq_pow_six :
    ∫ τ in (-1 : ℝ)..1, (1 - τ ^ 2) ^ (2 * (3 : ℝ)) = 2048 / 3003 := by
  have hcongr : EqOn (fun τ : ℝ ↦ (1 - τ ^ 2) ^ (2 * (3 : ℝ)))
      (fun τ : ℝ ↦ (1 - τ ^ 2) ^ 6) (Set.uIcc (-1) 1) := fun τ _ ↦ by
    dsimp only; rw [show 2 * (3 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [intervalIntegral.integral_congr hcongr]
  let F : ℝ → ℝ := fun τ ↦ τ - 2 * τ ^ 3 + 3 * τ ^ 5 - (20 / 7) * τ ^ 7 +
    (5 / 3) * τ ^ 9 - (6 / 11) * τ ^ 11 + (1 / 13) * τ ^ 13
  have hderiv : ∀ τ ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt F ((1 - τ ^ 2) ^ 6) τ := fun τ _ ↦
    ((((((((hasDerivAt_id τ).sub ((hasDerivAt_pow 3 τ).const_mul 2)).add
      ((hasDerivAt_pow 5 τ).const_mul 3)).sub
      ((hasDerivAt_pow 7 τ).const_mul (20 / 7))).add
      ((hasDerivAt_pow 9 τ).const_mul (5 / 3))).sub
      ((hasDerivAt_pow 11 τ).const_mul (6 / 11))).add
      ((hasDerivAt_pow 13 τ).const_mul (1 / 13)))).congr_deriv (by push_cast; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (((continuous_const.sub (continuous_pow 2)).pow 6).intervalIntegrable (-1) 1)]
  dsimp only [F]; norm_num

/-- **Counterexample to $\|f\|_1^2 \le C_K \|f\|_2^2$ on admissible Section 2.1 parameters.**
For $t_f = 2$, $r = 1$, $p = 3 > 1$, and $s = 27/64 \in (0, 1)$, the covering count is
$K = \mathrm{wedmdTestCount}(2, 1, 27/64, 3) = 4$, the uniform centers $c_k = 1/2 + k/4$
($k \in \mathrm{Fin}\;5$) satisfy $c_0 = r/2$, $c_4 = t_f - r/2$, and cover $[0, 2]$, yet for
$f = 1$ on $[0, 2]$ one has
$\bigl(\int_0^2 |f(t)|\,dt\bigr)^2 = 4 > 10240 / 3003 = C_4 \int_0^2 |f(t)|^2\,dt$. -/
theorem wedmd_l1_sq_not_le_frameConst_counterexample :
    let tf : ℝ := 2; let r : ℝ := 1; let p : ℝ := 3; let s : ℝ := 27 / 64
    let K : ℕ := wedmdTestCount tf r s p
    let c : Fin (K + 1) → ℝ := fun k ↦ r / 2 + (k : ℝ) * wedmdOverlapSpacing r s p
    let f : ℝ → ℝ := fun _ ↦ 1
    0 < r ∧ r < tf ∧ 1 < p ∧ 0 < s ∧ s < 1 ∧ K = 4 ∧
      c 0 = r / 2 ∧ c ⟨K, Nat.lt_succ_self K⟩ = tf - r / 2 ∧
      (∀ k : Fin (K + 1), r / 2 ≤ c k ∧ c k ≤ tf - r / 2) ∧
      Set.Icc 0 tf ⊆ ⋃ k : Fin (K + 1), Set.Icc (c k - r / 2) (c k + r / 2) ∧
      ∑ k : Fin (K + 1),
          ‖wedmdBumpLp (by norm_num : (0 : ℝ) < 3) tf r (by norm_num : (0 : ℝ) < r) (c k)‖ ^ 2 =
        wedmdBumpFrameConst p r K ∧
      wedmdBumpFrameConst p r K * (∫ t in (0 : ℝ)..tf, |f t| ^ 2) <
        (∫ t in (0 : ℝ)..tf, |f t|) ^ 2 := by
  intro tf r p s K c f
  have hsp : wedmdOverlapSpacing r s p = 1 / 4 := admissible_grid_params.1
  have hK : K = 4 := admissible_grid_params.2
  have hc_eq : ∀ k : Fin (K + 1), c k = 1 / 2 + (k : ℝ) * (1 / 4) := fun k ↦ by
    dsimp only [c, r]; rw [hsp]
  have hc_bnds : ∀ k : Fin (K + 1), r / 2 ≤ c k ∧ c k ≤ tf - r / 2 := fun k ↦ by
    have hk_le : (k : ℝ) ≤ 4 := by exact_mod_cast (show (k : ℕ) ≤ 4 by omega)
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    rw [hc_eq k]; dsimp only [tf, r]; exact ⟨by linarith, by linarith⟩
  have hcov_base := (Icc_subset_biUnion_wedmdTestCount (tf := tf) (r := r) (s := s) (p := p)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2
  have hcov : Set.Icc 0 tf ⊆ ⋃ k : Fin (K + 1), Set.Icc (c k - r / 2) (c k + r / 2) := fun t ht ↦ by
    rcases Set.mem_iUnion₂.mp (hcov_base ht) with ⟨k, hk, htk⟩
    exact Set.mem_iUnion.mpr ⟨⟨k, Finset.mem_range.mp hk⟩, htk⟩
  have hC4 : wedmdBumpFrameConst p r K = 5120 / 3003 := by
    rw [wedmdBumpFrameConst_def, hK]; dsimp only [p, r]
    rw [integral_one_sub_sq_pow_six]; norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, hK,
    by rw [hc_eq 0]; norm_num [r],
    by rw [hc_eq ⟨K, Nat.lt_succ_self K⟩]; simp [hK, tf, r]; norm_num,
    hc_bnds, hcov,
    sum_norm_wedmdBumpLp_sq_eq (by norm_num : (0 : ℝ) < 3) (by norm_num : (0 : ℝ) < r) hc_bnds, ?_⟩
  rw [hC4, show ∫ t in (0 : ℝ)..tf, |f t| = 2 by simp [f, tf],
    show ∫ t in (0 : ℝ)..tf, |f t| ^ 2 = 2 by simp [f, tf]]
  norm_num

private lemma wedmdTestFunc_three_one_ge_on_Icc {center a : ℝ} (ha0 : 0 ≤ a)
    (hsq : ∀ t ∈ Set.Icc (15 / 16 : ℝ) (17 / 16), (2 * (t - center) / 1) ^ 2 ≤ 1 - a)
    {t : ℝ} (ht : t ∈ Set.Icc (15 / 16 : ℝ) (17 / 16)) :
    a ^ 3 ≤ wedmdTestFunc 3 1 center t := by
  have hsq_t := hsq t ht
  have hmem : 2 * (t - center) / 1 ∈ Set.Icc (-1 : ℝ) 1 :=
    abs_le_of_sq_le_sq' (by linarith : (2 * (t - center) / 1) ^ 2 ≤ 1 ^ 2) zero_le_one
  rw [wedmdTestFunc_apply, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, wedmdRefBump_natCast hmem]
  exact pow_le_pow_left₀ ha0 (by linarith) 3

/-- **Counterexample to $\sum_{k=0}^K |\langle f, \psi_k \rangle|^2 \le \|f\|_1^2$ on admissible
Section 2.1 parameters.** On the same Section 2.1 bump grid ($t_f = 2$, $r = 1$, $p = 3 > 1$,
$s = 27/64 \in (0, 1)$, $K = \mathrm{wedmdTestCount}(2, 1, 27/64, 3) = 4$,
$c_k = 1/2 + k\,\mathrm{wedmdOverlapSpacing}(1, 27/64, 3) = 1/2 + k/4$), the smooth nonnegative
signal $f = \mathrm{wedmdTestFunc}\;2\;(1/8)\;1$ concentrated near $c_2 = 1$ satisfies
$\int_0^2 |f(t)|\,dt > 0$ and
$\bigl(\int_0^2 |f(t)|\,dt\bigr)^2 <
\sum_{k=0}^4 \bigl(\int_0^2 f(t)\,\psi_k(t)\,dt\bigr)^2$. -/
theorem wedmd_frameSum_not_le_l1_sq_counterexample :
    let tf : ℝ := 2; let r : ℝ := 1; let p : ℝ := 3; let s : ℝ := 27 / 64
    let K : ℕ := wedmdTestCount tf r s p
    let c : Fin (K + 1) → ℝ := fun k ↦ r / 2 + (k : ℝ) * wedmdOverlapSpacing r s p
    let f : ℝ → ℝ := wedmdTestFunc 2 (1 / 8) 1
    0 < r ∧ r < tf ∧ 1 < p ∧ 0 < s ∧ s < 1 ∧ K = 4 ∧
      ContDiff ℝ 1 f ∧ 0 < (∫ t in (0 : ℝ)..tf, |f t|) ∧
      (∀ k : Fin (K + 1), r / 2 ≤ c k ∧ c k ≤ tf - r / 2) ∧
      Set.Icc 0 tf ⊆ ⋃ k : Fin (K + 1), Set.Icc (c k - r / 2) (c k + r / 2) ∧
      (∫ t in (0 : ℝ)..tf, |f t|) ^ 2 <
        ∑ k : Fin (K + 1), (∫ t in (0 : ℝ)..tf, f t * wedmdTestFunc p r (c k) t) ^ 2 := by
  intro tf r p s K c f
  have hsp : wedmdOverlapSpacing r s p = 1 / 4 := admissible_grid_params.1
  have hK : K = 4 := admissible_grid_params.2
  have hc_eq : ∀ k : Fin (K + 1), c k = 1 / 2 + (k : ℝ) * (1 / 4) := fun k ↦ by
    dsimp only [c, r]; rw [hsp]
  have hc_bnds : ∀ k : Fin (K + 1), r / 2 ≤ c k ∧ c k ≤ tf - r / 2 := fun k ↦ by
    have hk_le : (k : ℝ) ≤ 4 := by exact_mod_cast (show (k : ℕ) ≤ 4 by omega)
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    rw [hc_eq k]; dsimp only [tf, r]; exact ⟨by linarith, by linarith⟩
  have hcov_base := (Icc_subset_biUnion_wedmdTestCount (tf := tf) (r := r) (s := s) (p := p)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2
  have hcov : Set.Icc 0 tf ⊆ ⋃ k : Fin (K + 1), Set.Icc (c k - r / 2) (c k + r / 2) := fun t ht ↦ by
    rcases Set.mem_iUnion₂.mp (hcov_base ht) with ⟨k, hk, htk⟩
    exact Set.mem_iUnion.mpr ⟨⟨k, Finset.mem_range.mp hk⟩, htk⟩
  have hf_cd : ContDiff ℝ 1 f := contDiff_one_wedmdTestFunc (by norm_num) (1 / 8) (by norm_num) 1
  have hf_nn : ∀ t : ℝ, 0 ≤ f t := wedmdTestFunc_nonneg 2 (1 / 8) (by norm_num) (by norm_num) 1
  have habs_eq : (fun t ↦ |f t|) = f := funext fun t ↦ abs_of_nonneg (hf_nn t)
  let M : ℝ := ∫ t in (0 : ℝ)..tf, f t
  have hM_pos : 0 < M := by
    have h1 := integral_wedmdTestFunc_smul_eq (p := 2) (r := 1 / 8) (c := 1) (tf := tf)
      (h := fun _ : ℝ ↦ (1 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num [tf])
      continuousOn_const
    simp only [smul_eq_mul, mul_one] at h1
    change 0 < ∫ t in (0 : ℝ)..tf, wedmdTestFunc 2 (1 / 8) 1 t
    rw [h1]; exact mul_pos (by norm_num) (integral_wedmdRefBump_pos (by norm_num))
  have hsq_int : ∀ (center a : ℝ), 0 ≤ a →
      (∀ t ∈ Set.Icc (15 / 16 : ℝ) (17 / 16), (2 * (t - center) / 1) ^ 2 ≤ 1 - a) →
        a ^ 6 * M ^ 2 ≤ (∫ t in (0 : ℝ)..tf, f t * wedmdTestFunc p r center t) ^ 2 := by
    intro center a ha0 hsq_a
    have hpt : ∀ t ∈ Set.Icc 0 tf, a ^ 3 * f t ≤ f t * wedmdTestFunc p r center t := fun t _ ↦ by
      by_cases ht_s : t ∈ Set.Icc (15 / 16 : ℝ) (17 / 16)
      · rw [mul_comm (a ^ 3) (f t)]
        exact mul_le_mul_of_nonneg_left (wedmdTestFunc_three_one_ge_on_Icc ha0 hsq_a ht_s) (hf_nn t)
      · have hf0 : f t = 0 := wedmdTestFunc_eq_zero_of_notMem_Icc (by norm_num : (0 : ℝ) < 1 / 8)
          (by simpa only [show (1 : ℝ) - (1 / 8) / 2 = 15 / 16 by norm_num,
            show (1 : ℝ) + (1 / 8) / 2 = 17 / 16 by norm_num] using ht_s)
        rw [hf0, mul_zero, zero_mul]
    have hint_le : a ^ 3 * M ≤ ∫ t in (0 : ℝ)..tf, f t * wedmdTestFunc p r center t := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on (by norm_num [tf])
        ((continuous_const.mul hf_cd.continuous).intervalIntegrable (μ := volume) 0 tf)
        ((hf_cd.continuous.mul
          (continuous_wedmdTestFunc (by norm_num) r (by norm_num [r]) center)).intervalIntegrable
          (μ := volume) 0 tf) hpt
    calc
      a ^ 6 * M ^ 2 = (a ^ 3 * M) * (a ^ 3 * M) := by ring
      _ ≤ (∫ t in (0 : ℝ)..tf, f t * wedmdTestFunc p r center t) *
            (∫ t in (0 : ℝ)..tf, f t * wedmdTestFunc p r center t) :=
        mul_self_le_mul_self (mul_nonneg (pow_nonneg ha0 3) hM_pos.le) hint_le
      _ = (∫ t in (0 : ℝ)..tf, f t * wedmdTestFunc p r center t) ^ 2 := (sq _).symm
  let k1 : Fin (K + 1) := ⟨1, by omega⟩
  let k2 : Fin (K + 1) := ⟨2, by omega⟩
  let k3 : Fin (K + 1) := ⟨3, by omega⟩
  have hsq1 : ((39 : ℝ) / 64) ^ 6 * M ^ 2 ≤
      (∫ t in (0 : ℝ)..tf, f t * wedmdTestFunc p r (c k1) t) ^ 2 := by
    rw [show c k1 = 3 / 4 by rw [hc_eq k1]; simp [k1]; norm_num]
    exact hsq_int (3 / 4) (39 / 64) (by norm_num) fun t ht ↦ by nlinarith [ht.1, ht.2]
  have hsq2 : ((63 : ℝ) / 64) ^ 6 * M ^ 2 ≤
      (∫ t in (0 : ℝ)..tf, f t * wedmdTestFunc p r (c k2) t) ^ 2 := by
    rw [show c k2 = 1 by rw [hc_eq k2]; simp [k2]; norm_num]
    exact hsq_int 1 (63 / 64) (by norm_num) fun t ht ↦ by nlinarith [ht.1, ht.2]
  have hsq3 : ((39 : ℝ) / 64) ^ 6 * M ^ 2 ≤
      (∫ t in (0 : ℝ)..tf, f t * wedmdTestFunc p r (c k3) t) ^ 2 := by
    rw [show c k3 = 5 / 4 by rw [hc_eq k3]; simp [k3]; norm_num]
    exact hsq_int (5 / 4) (39 / 64) (by norm_num) fun t ht ↦ by nlinarith [ht.1, ht.2]
  let J : Fin (K + 1) → ℝ := fun k ↦ (∫ t in (0 : ℝ)..tf, f t * wedmdTestFunc p r (c k) t) ^ 2
  have hsub_sum : J k1 + J k2 + J k3 ≤ ∑ k : Fin (K + 1), J k := by
    have hs3_eq : ∑ k ∈ ({k1, k2, k3} : Finset (Fin (K + 1))), J k = J k1 + J k2 + J k3 := by
      rw [Finset.sum_insert (by simp [k1, k2, k3]), Finset.sum_insert (by simp [k2, k3]),
        Finset.sum_singleton, add_assoc]
    exact hs3_eq ▸ Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  have hcoeff : (1 : ℝ) < ((63 : ℝ) / 64) ^ 6 + 2 * ((39 : ℝ) / 64) ^ 6 := by norm_num
  have hstrict : M ^ 2 < ((39 : ℝ) / 64) ^ 6 * M ^ 2 + ((63 : ℝ) / 64) ^ 6 * M ^ 2 +
      ((39 : ℝ) / 64) ^ 6 * M ^ 2 :=
    calc
      M ^ 2 = 1 * M ^ 2 := (one_mul _).symm
      _ < (((63 : ℝ) / 64) ^ 6 + 2 * ((39 : ℝ) / 64) ^ 6) * M ^ 2 :=
        mul_lt_mul_of_pos_right hcoeff (sq_pos_of_pos hM_pos)
      _ = ((39 : ℝ) / 64) ^ 6 * M ^ 2 + ((63 : ℝ) / 64) ^ 6 * M ^ 2 +
            ((39 : ℝ) / 64) ^ 6 * M ^ 2 := by ring
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, hK, hf_cd,
    by rwa [habs_eq], hc_bnds, hcov, ?_⟩
  rw [habs_eq]; change M ^ 2 < ∑ k : Fin (K + 1), J k
  linarith [hstrict, hsq1, hsq2, hsq3, hsub_sum]

end Line199Counterexamples

/-! ### 3. Rescaled $[-1, 1]$ closure residual, $r \to 0^+$ limit, and Section 2.2 counterexample -/

section RescaledResidualAndLimit

private lemma continuousOn_wedmdClosureResidual {E η μ 𝕜 : Type*} [Fintype η] [Fintype μ]
    [DecidableEq μ] [RCLike 𝕜] {tf : ℝ} {θ : E → η → 𝕜} {y : ℝ → E}
    (hθ : ContinuousOn (fun t ↦ θ (y t)) (Set.Icc 0 tf))
    (W : Matrix η μ 𝕜) (Λ : Matrix μ μ 𝕜) (x : E) (n : μ) :
    ContinuousOn (fun t ↦ wedmdClosureResidual θ W Λ y t x n) (Set.Icc 0 tf) := by
  open scoped Matrix.Norms.Operator in
  rw [show (fun t ↦ wedmdClosureResidual θ W Λ y t x n) =
    fun t ↦ Matrix.vecMul (θ (y t)) W n -
      Matrix.vecMul (Matrix.vecMul (θ x) W) (NormedSpace.exp (t • Λ)) n from
    funext fun t ↦ wedmdClosureResidual_apply θ W Λ y t x n]
  have hu : ContinuousOn (fun t ↦ Matrix.vecMul (θ (y t)) W n) (Set.Icc 0 tf) :=
    continuousOn_finsetSum _ fun l _ ↦
      ((continuous_apply l).comp_continuousOn hθ).mul continuousOn_const
  have hexp : Continuous (fun t : ℝ ↦ NormedSpace.exp (t • Λ)) :=
    (differentiable_exp_smul_const ℝ Λ).continuous
  exact hu.sub (continuous_finsetSum _ fun j _ ↦
    continuous_const.mul (hexp.matrix_elem j n)).continuousOn

/-- **Rescaled $[-1, 1]$ weak closure-residual integral identity.** For $1 < p$, $0 < r$,
$[c - r/2, c + r/2] \subseteq [0, t_f]$, and $\theta \circ y$ continuous on $[0, t_f]$, changing
variables $t = c + \frac{r}{2}\tau$ transforms the weak residual integral against
$\psi_{p,r,c}$ into the $[-1, 1]$ integral with $(r/2)\tilde{\psi}_p(\tau)$ on $(R \Lambda)_m$ and
$+\dot{\tilde{\psi}}_p(\tau)$ on $R_m$. -/
theorem wedmd_rescaled_residual_integral_eq {E η μ 𝕜 : Type*} [Fintype η] [Fintype μ]
    [DecidableEq μ] [RCLike 𝕜] {p r c tf : ℝ} {θ : E → η → 𝕜} {y : ℝ → E}
    (hp : 1 < p) (hr : 0 < r) (hc_lo : r / 2 ≤ c) (hc_hi : c ≤ tf - r / 2)
    (hθ : ContinuousOn (fun t ↦ θ (y t)) (Set.Icc 0 tf))
    (W : Matrix η μ 𝕜) (Λ : Matrix μ μ 𝕜) (x : E) (m : μ) :
    ∫ t in (0 : ℝ)..tf,
        ((wedmdTestFunc p r c t) • Matrix.vecMul (wedmdClosureResidual θ W Λ y t x) Λ m +
          (deriv (wedmdTestFunc p r c) t) • wedmdClosureResidual θ W Λ y t x m) =
      ∫ τ in (-1 : ℝ)..1,
        (((r / 2) * wedmdRefBump p τ) •
            Matrix.vecMul (wedmdClosureResidual θ W Λ y (c + (r / 2) * τ) x) Λ m +
          (deriv (wedmdRefBump p) τ) •
            wedmdClosureResidual θ W Λ y (c + (r / 2) * τ) x m) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have htf : 0 ≤ tf := by linarith
  have hRm_cont : ContinuousOn (fun t ↦ wedmdClosureResidual θ W Λ y t x m) (Set.Icc 0 tf) :=
    continuousOn_wedmdClosureResidual hθ W Λ x m
  have hRΛ_cont : ContinuousOn
      (fun t ↦ Matrix.vecMul (wedmdClosureResidual θ W Λ y t x) Λ m) (Set.Icc 0 tf) :=
    continuousOn_finsetSum _ fun n _ ↦
      (continuousOn_wedmdClosureResidual hθ W Λ x n).mul continuousOn_const
  have hint1 : IntervalIntegrable
      (fun t ↦ (wedmdTestFunc p r c t) • Matrix.vecMul (wedmdClosureResidual θ W Λ y t x) Λ m)
      volume 0 tf :=
    ((continuous_wedmdTestFunc hp0 r hr c).continuousOn.smul hRΛ_cont).intervalIntegrable_of_Icc htf
  have hint2 : IntervalIntegrable
      (fun t ↦ (deriv (wedmdTestFunc p r c) t) • wedmdClosureResidual θ W Λ y t x m)
      volume 0 tf :=
    ((contDiff_one_wedmdTestFunc hp r hr c).continuous_deriv_one.continuousOn.smul
      hRm_cont).intervalIntegrable_of_Icc htf
  have haff : MapsTo (fun τ : ℝ ↦ c + (r / 2) * τ) (Set.Icc (-1) 1) (Set.Icc 0 tf) :=
    fun _ hτ ↦ ⟨by nlinarith [hτ.1], by nlinarith [hτ.2]⟩
  have hint1_tau : IntervalIntegrable
      (fun τ ↦ ((r / 2) * wedmdRefBump p τ) •
        Matrix.vecMul (wedmdClosureResidual θ W Λ y (c + (r / 2) * τ) x) Λ m) volume (-1) 1 :=
    (((continuous_const.mul (continuous_wedmdRefBump hp0)).continuousOn).smul
      (hRΛ_cont.comp (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
        haff)).intervalIntegrable_of_Icc (by norm_num)
  have hint2_tau : IntervalIntegrable
      (fun τ ↦ (deriv (wedmdRefBump p) τ) •
        wedmdClosureResidual θ W Λ y (c + (r / 2) * τ) x m) volume (-1) 1 :=
    (((contDiff_one_wedmdRefBump hp).continuous_deriv_one.continuousOn).smul
      (hRm_cont.comp (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
        haff)).intervalIntegrable_of_Icc (by norm_num)
  rw [intervalIntegral.integral_add hint1 hint2,
    integral_wedmdTestFunc_smul_eq hp0 hr hc_lo hc_hi hRΛ_cont,
    integral_deriv_wedmdTestFunc_smul_eq hp hr hc_lo hc_hi hRm_cont,
    ← intervalIntegral.integral_smul]
  simp_rw [smul_smul]
  exact (intervalIntegral.integral_add hint1_tau hint2_tau).symm

/-- **Rescaled $[-1, 1]$ WEDMD Galerkin orthogonality equivalence.** When $1 < p$, $0 < r$,
$0 \le t_f$, and every bump center satisfies $r / 2 \le c_k \le t_f - r / 2$, the WEDMD pencil
$(G W)\Lambda = -(D W)$ holds if and only if all rescaled $[-1, 1]$ weak closure-residual integrals
vanish. -/
theorem wedmd_galerkin_orthogonality_rescaled_iff {E κ η μ 𝕜 : Type*} [Fintype η] [Fintype μ]
    [DecidableEq μ] [RCLike 𝕜] {p r tf : ℝ} {c : κ → ℝ} {θ : E → η → 𝕜} {y : ℝ → E}
    (hp : 1 < p) (hr : 0 < r) (htf : 0 ≤ tf)
    (hc : ∀ k : κ, r / 2 ≤ c k ∧ c k ≤ tf - r / 2)
    (hθ : ContinuousOn (fun t ↦ θ (y t)) (Set.Icc 0 tf))
    (W : Matrix η μ 𝕜) (Λ : Matrix μ μ 𝕜) (x : E) :
    (wedmdGramMatrix tf (fun k ↦ wedmdTestFunc p r (c k)) θ y * W) * Λ =
        -(wedmdDerivMatrix tf (fun k ↦ wedmdTestFunc p r (c k)) θ y * W) ↔
      ∀ k : κ, ∀ m : μ,
        ∫ τ in (-1 : ℝ)..1,
          (((r / 2) * wedmdRefBump p τ) •
              Matrix.vecMul (wedmdClosureResidual θ W Λ y (c k + (r / 2) * τ) x) Λ m +
            (deriv (wedmdRefBump p) τ) •
              wedmdClosureResidual θ W Λ y (c k + (r / 2) * τ) x m) = 0 := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  rw [wedmd_galerkin_orthogonality_iff htf hθ W Λ x
    (fun k ↦ contDiff_one_wedmdTestFunc hp r hr (c k))
    (fun k ↦ wedmdTestFunc_zero_of_mem_Icc hp0 hr (hc k).1)
    (fun k ↦ wedmdTestFunc_tf_of_mem_Icc hp0 hr (hc k).2)]
  exact forall_congr' fun k ↦ forall_congr' fun m ↦ by
    rw [wedmd_rescaled_residual_integral_eq hp hr (hc k).1 (hc k).2 hθ W Λ x m]

private lemma tendsto_integral_wedmdRefBump_smul_comp {𝕜 : Type*} [RCLike 𝕜]
    {p c tf : ℝ} {g : ℝ → 𝕜} (hp : 0 < p) (hc0 : 0 < c) (hctf : c < tf)
    (hg_on : ContinuousOn g (Set.Icc 0 tf)) :
    Filter.Tendsto
      (fun r : ℝ ↦ ∫ τ in (-1 : ℝ)..1, (wedmdRefBump p τ) • g (c + (r / 2) * τ))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((∫ τ in (-1 : ℝ)..1, wedmdRefBump p τ) • g c)) := by
  have hg_at : ContinuousAt g c :=
    (hg_on c ⟨hc0.le, hctf.le⟩).continuousAt (Icc_mem_nhds hc0 hctf)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hg_at (ε / 3) (by positivity)
  let δ : ℝ := min (2 * δ₁) (min (2 * c) (2 * (tf - c)))
  have hδ_pos : 0 < δ := lt_min (by positivity) (lt_min (by linarith) (by linarith))
  filter_upwards [Ioo_mem_nhdsGT hδ_pos] with r hr
  have hr_pos : 0 < r := hr.1
  have hr_lt_2δ₁ : r < 2 * δ₁ := hr.2.trans_le (min_le_left _ _)
  have hr_lt_2c : r < 2 * c := hr.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hr_lt_2tfc : r < 2 * (tf - c) :=
    hr.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have haff : MapsTo (fun τ : ℝ ↦ c + (r / 2) * τ) (Set.Icc (-1) 1) (Set.Icc 0 tf) :=
    fun _ hτ ↦ ⟨by nlinarith [hτ.1], by nlinarith [hτ.2]⟩
  have hint_var : IntervalIntegrable
      (fun τ ↦ (wedmdRefBump p τ) • g (c + (r / 2) * τ)) volume (-1) 1 :=
    ((continuous_wedmdRefBump hp).continuousOn.smul
      (hg_on.comp (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
        haff)).intervalIntegrable_of_Icc (by norm_num)
  have hint_const : IntervalIntegrable (fun τ ↦ (wedmdRefBump p τ) • g c) volume (-1) 1 :=
    ((continuous_wedmdRefBump hp).smul continuous_const).intervalIntegrable (-1) 1
  rw [dist_eq_norm, ← intervalIntegral.integral_smul_const _ (g c),
    ← intervalIntegral.integral_sub hint_var hint_const]
  have hbound : ∀ τ ∈ Set.uIoc (-1 : ℝ) 1,
      ‖(wedmdRefBump p τ) • g (c + (r / 2) * τ) - (wedmdRefBump p τ) • g c‖ ≤ ε / 3 := by
    intro τ hτ
    rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hτ
    have hτ_abs : |τ| ≤ 1 := abs_le.mpr ⟨by linarith [hτ.1], hτ.2⟩
    have hdist_c : dist (c + (r / 2) * τ) c < δ₁ := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos (half_pos hr_pos)]
      exact (mul_le_mul_of_nonneg_left hτ_abs (half_pos hr_pos).le).trans_lt (by linarith)
    have hg_lt : ‖g (c + (r / 2) * τ) - g c‖ < ε / 3 := by
      simpa only [dist_eq_norm] using hδ₁ hdist_c
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (wedmdRefBump_nonneg p τ)]
    exact (mul_le_mul (wedmdRefBump_le_one hp.le τ) hg_lt.le (norm_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  have hint_norm := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [show |(1 : ℝ) - (-1)| = 2 by norm_num] at hint_norm
  linarith

private lemma integral_deriv_smul_eq_neg_integral_smul_deriv {𝕜 : Type*} [RCLike 𝕜]
    {a b : ℝ} {ψ : ℝ → ℝ} {q : ℝ → 𝕜}
    (hψa : ψ a = 0) (hψb : ψ b = 0) (hψ : ContDiff ℝ 1 ψ) (hq : ContDiff ℝ 1 q) :
    ∫ t in a..b, (deriv ψ t) • q t = -∫ t in a..b, (ψ t) • deriv q t := by
  have hprod : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun s ↦ (ψ s) • q s) ((deriv ψ t) • q t + (ψ t) • deriv q t) t := fun t _ ↦
    (((hψ.differentiable_one t).hasDerivAt.smul (hq.differentiable_one t).hasDerivAt).congr_deriv
      (add_comm _ _))
  have hint1 : IntervalIntegrable (fun t ↦ (deriv ψ t) • q t) volume a b :=
    (hψ.continuous_deriv_one.smul hq.continuous).intervalIntegrable a b
  have hint2 : IntervalIntegrable (fun t ↦ (ψ t) • deriv q t) volume a b :=
    (hψ.continuous.smul hq.continuous_deriv_one).intervalIntegrable a b
  have hsum := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod (hint1.add hint2)
  rw [hψb, hψa, zero_smul, zero_smul, sub_self, intervalIntegral.integral_add hint1 hint2] at hsum
  exact eq_neg_of_add_eq_zero_left hsum

/-- **Sharp $r \to 0^+$ pointwise generator-residual limit.** For $1 < p$, $0 < c < t_f$, a matrix
$\Lambda : \mathrm{Matrix}\;\mu\;\mu\;\mathbb{K}$, and a residual family
$R : \mathbb{R} \to \mu \to \mathbb{K}$ with $t \mapsto R(t)_n$ continuous on $[0, t_f]$ for all
$n \in \mu$ and $t \mapsto R(t)_m$ in $C^1(\mathbb{R})$, rescaling the weak residual integral by
$r^{-1}$ converges as $r \to 0^+$ to
$\bigl(\int_0^1 \tilde{\psi}_p(\tau)\,d\tau\bigr) \cdot \bigl((R(c)\Lambda)_m - \dot{R}_m(c)\bigr)$.
-/
theorem tendsto_inv_r_smul_wedmd_residual_integral {μ 𝕜 : Type*} [Fintype μ] [RCLike 𝕜]
    {p c tf : ℝ} (hp : 1 < p) (hc0 : 0 < c) (hctf : c < tf)
    (Λ : Matrix μ μ 𝕜) {R : ℝ → μ → 𝕜} {m : μ}
    (hRm : ContDiff ℝ 1 (fun t ↦ R t m))
    (hR : ∀ n : μ, ContinuousOn (fun t ↦ R t n) (Set.Icc 0 tf)) :
    Filter.Tendsto
      (fun r : ℝ ↦ r⁻¹ • ∫ t in (0 : ℝ)..tf,
        ((wedmdTestFunc p r c t) • Matrix.vecMul (R t) Λ m +
          (deriv (wedmdTestFunc p r c) t) • R t m))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((∫ τ in (0 : ℝ)..1, wedmdRefBump p τ) •
        (Matrix.vecMul (R c) Λ m - deriv (fun t ↦ R t m) c))) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have htf : 0 ≤ tf := (hc0.trans hctf).le
  let g : ℝ → 𝕜 := fun t ↦ Matrix.vecMul (R t) Λ m
  let q : ℝ → 𝕜 := fun t ↦ R t m
  have hg_on : ContinuousOn g (Set.Icc 0 tf) :=
    continuousOn_finsetSum _ fun n _ ↦ (hR n).mul continuousOn_const
  have hq'_on : ContinuousOn (deriv q) (Set.Icc 0 tf) := hRm.continuous_deriv_one.continuousOn
  have hlim_comb : Filter.Tendsto
      (fun r : ℝ ↦ (1 / 2 : ℝ) •
        ((∫ τ in (-1 : ℝ)..1, (wedmdRefBump p τ) • g (c + (r / 2) * τ)) -
          (∫ τ in (-1 : ℝ)..1, (wedmdRefBump p τ) • deriv q (c + (r / 2) * τ))))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((∫ τ in (0 : ℝ)..1, wedmdRefBump p τ) • (g c - deriv q c))) := by
    have htarget : (1 / 2 : ℝ) •
        (((∫ τ in (-1 : ℝ)..1, wedmdRefBump p τ) • g c) -
          ((∫ τ in (-1 : ℝ)..1, wedmdRefBump p τ) • deriv q c)) =
        (∫ τ in (0 : ℝ)..1, wedmdRefBump p τ) • (g c - deriv q c) := by
      rw [← smul_sub, smul_smul, integral_wedmdRefBump_eq_two_mul hp0.le]; congr 1; ring
    rw [← htarget]
    exact ((tendsto_integral_wedmdRefBump_smul_comp hp0 hc0 hctf hg_on).sub
      (tendsto_integral_wedmdRefBump_smul_comp hp0 hc0 hctf hq'_on)).const_smul (1 / 2 : ℝ)
  refine hlim_comb.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_min (by linarith : 0 < 2 * c)
    (by linarith : 0 < 2 * (tf - c)))] with r hr
  have hr_pos : 0 < r := hr.1
  have hc_lo : r / 2 ≤ c := by linarith [hr.2.trans_le (min_le_left _ _)]
  have hc_hi : c ≤ tf - r / 2 := by linarith [hr.2.trans_le (min_le_right _ _)]
  have hint1 : IntervalIntegrable (fun t ↦ (wedmdTestFunc p r c t) • g t) volume 0 tf :=
    ((continuous_wedmdTestFunc hp0 r hr_pos c).continuousOn.smul
      hg_on).intervalIntegrable_of_Icc htf
  have hint2 : IntervalIntegrable (fun t ↦ (deriv (wedmdTestFunc p r c) t) • q t) volume 0 tf :=
    ((contDiff_one_wedmdTestFunc hp r hr_pos c).continuous_deriv_one.smul
      hRm.continuous).intervalIntegrable 0 tf
  change (1 / 2 : ℝ) •
      ((∫ τ in (-1 : ℝ)..1, (wedmdRefBump p τ) • g (c + (r / 2) * τ)) -
        (∫ τ in (-1 : ℝ)..1, (wedmdRefBump p τ) • deriv q (c + (r / 2) * τ))) =
    r⁻¹ • ∫ t in (0 : ℝ)..tf,
      ((wedmdTestFunc p r c t) • g t + (deriv (wedmdTestFunc p r c) t) • q t)
  rw [intervalIntegral.integral_add hint1 hint2,
    integral_wedmdTestFunc_smul_eq hp0 hr_pos hc_lo hc_hi hg_on,
    integral_deriv_smul_eq_neg_integral_smul_deriv (wedmdTestFunc_zero_of_mem_Icc hp0 hr_pos hc_lo)
      (wedmdTestFunc_tf_of_mem_Icc hp0 hr_pos hc_hi)
      (contDiff_one_wedmdTestFunc hp r hr_pos c) hRm,
    integral_wedmdTestFunc_smul_eq hp0 hr_pos hc_lo hc_hi hq'_on,
    ← sub_eq_add_neg, ← smul_sub, smul_smul,
    show (1 / 2 : ℝ) = r⁻¹ * (r / 2) by field_simp [hr_pos.ne']]

/-- Without rescaling by $r^{-1}$, the weak residual integral against $\psi_{p,r,c}$ converges to
$0$ as $r \to 0^+$. -/
theorem tendsto_wedmd_residual_integral_zero {μ 𝕜 : Type*} [Fintype μ] [RCLike 𝕜]
    {p c tf : ℝ} (hp : 1 < p) (hc0 : 0 < c) (hctf : c < tf)
    (Λ : Matrix μ μ 𝕜) {R : ℝ → μ → 𝕜} {m : μ}
    (hRm : ContDiff ℝ 1 (fun t ↦ R t m))
    (hR : ∀ n : μ, ContinuousOn (fun t ↦ R t n) (Set.Icc 0 tf)) :
    Filter.Tendsto
      (fun r : ℝ ↦ ∫ t in (0 : ℝ)..tf,
        ((wedmdTestFunc p r c t) • Matrix.vecMul (R t) Λ m +
          (deriv (wedmdTestFunc p r c) t) • R t m))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hr0 : Filter.Tendsto (fun r : ℝ ↦ r) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hprod := hr0.smul (tendsto_inv_r_smul_wedmd_residual_integral hp hc0 hctf Λ hRm hR)
  rw [zero_smul] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [smul_smul, mul_inv_cancel₀ (Set.mem_Ioi.mp hr).ne', one_smul]

end RescaledResidualAndLimit

section Section22Counterexample

private lemma wedmdClosureResidual_fin_one_one_apply {E : Type*} (θ : E → Fin 1 → ℝ)
    (y : ℝ → E) (t : ℝ) (x : E) :
    wedmdClosureResidual θ (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
      y t x 0 = θ (y t) 0 - θ x 0 * Real.exp t := by
  have hdiag : t • (1 : Matrix (Fin 1) (Fin 1) ℝ) = Matrix.diagonal (fun _ : Fin 1 ↦ t) := by
    ext i j; fin_cases i; fin_cases j; simp
  rw [wedmdClosureResidual_apply, hdiag, Matrix.exp_diagonal]
  simp [Matrix.vecMul, dotProduct, Real.exp_eq_exp_ℝ]

private lemma ibp_true_weak_residual_scalar {p r c tf : ℝ} {R0 : ℝ → ℝ}
    (hp : 1 < p) (hr : 0 < r) (hc_lo : r / 2 ≤ c) (hc_hi : c ≤ tf - r / 2)
    (hR0 : ContDiff ℝ 1 R0) :
    ∫ t in (0 : ℝ)..tf,
        (wedmdTestFunc p r c t * R0 t + deriv (wedmdTestFunc p r c) t * R0 t) =
      ∫ t in (0 : ℝ)..tf, wedmdTestFunc p r c t * (R0 t - deriv R0 t) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hint1 : IntervalIntegrable (fun t ↦ wedmdTestFunc p r c t * R0 t) volume 0 tf :=
    ((continuous_wedmdTestFunc hp0 r hr c).mul hR0.continuous).intervalIntegrable 0 tf
  have hint2 : IntervalIntegrable (fun t ↦ deriv (wedmdTestFunc p r c) t * R0 t) volume 0 tf :=
    ((contDiff_one_wedmdTestFunc hp r hr c).continuous_deriv_one.mul
      hR0.continuous).intervalIntegrable 0 tf
  have hint3 : IntervalIntegrable (fun t ↦ wedmdTestFunc p r c t * deriv R0 t) volume 0 tf :=
    ((continuous_wedmdTestFunc hp0 r hr c).mul hR0.continuous_deriv_one).intervalIntegrable 0 tf
  have hibp := integral_deriv_smul_eq_neg_integral_smul_deriv
    (wedmdTestFunc_zero_of_mem_Icc hp0 hr hc_lo) (wedmdTestFunc_tf_of_mem_Icc hp0 hr hc_hi)
    (contDiff_one_wedmdTestFunc hp r hr c) hR0
  simp only [smul_eq_mul] at hibp
  rw [intervalIntegral.integral_add hint1 hint2, hibp, ← sub_eq_add_neg,
    ← intervalIntegral.integral_sub hint1 hint3]
  exact intervalIntegral.integral_congr fun _ _ ↦ (mul_sub _ _ _).symm

private lemma ibp_paper_minus_residual_scalar {p r c : ℝ} {R0 : ℝ → ℝ}
    (hp : 1 < p) (hR0 : ContDiff ℝ 1 R0) :
    ∫ τ in (-1 : ℝ)..1,
        R0 (c + (r / 2) * τ) * (wedmdRefBump p τ - deriv (wedmdRefBump p) τ) =
      ∫ τ in (-1 : ℝ)..1,
        wedmdRefBump p τ * (R0 (c + (r / 2) * τ) + (r / 2) * deriv R0 (c + (r / 2) * τ)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  let qτ : ℝ → ℝ := fun τ ↦ R0 (c + (r / 2) * τ)
  have hqτ_cd : ContDiff ℝ 1 qτ :=
    hR0.comp (contDiff_const.add (contDiff_const.mul contDiff_id))
  have hqτ_deriv : deriv qτ = fun τ ↦ (r / 2) * deriv R0 (c + (r / 2) * τ) := by
    ext τ
    have haff : HasDerivAt (fun s : ℝ ↦ c + (r / 2) * s) (r / 2) τ :=
      (((hasDerivAt_id τ).const_mul (r / 2)).const_add c).congr_deriv (mul_one _)
    exact (((hR0.differentiable_one _).hasDerivAt.comp τ haff).congr_deriv (mul_comm _ _)).deriv
  have hint1 : IntervalIntegrable (fun τ ↦ wedmdRefBump p τ * qτ τ) volume (-1) 1 :=
    ((continuous_wedmdRefBump hp0).mul hqτ_cd.continuous).intervalIntegrable (-1) 1
  have hint2 : IntervalIntegrable (fun τ ↦ deriv (wedmdRefBump p) τ * qτ τ) volume (-1) 1 :=
    ((contDiff_one_wedmdRefBump hp).continuous_deriv_one.mul hqτ_cd.continuous).intervalIntegrable
      (-1) 1
  have hint3 : IntervalIntegrable (fun τ ↦ wedmdRefBump p τ * deriv qτ τ) volume (-1) 1 :=
    ((continuous_wedmdRefBump hp0).mul hqτ_cd.continuous_deriv_one).intervalIntegrable (-1) 1
  have hibp := integral_deriv_smul_eq_neg_integral_smul_deriv
    (wedmdRefBump_neg_one hp0) (wedmdRefBump_one hp0) (contDiff_one_wedmdRefBump hp) hqτ_cd
  simp only [smul_eq_mul] at hibp
  have hsplit : ∀ τ : ℝ, qτ τ * (wedmdRefBump p τ - deriv (wedmdRefBump p) τ) =
      wedmdRefBump p τ * qτ τ - deriv (wedmdRefBump p) τ * qτ τ := fun _ ↦ by ring
  change ∫ τ in (-1 : ℝ)..1, qτ τ * (wedmdRefBump p τ - deriv (wedmdRefBump p) τ) = _
  simp_rw [hsplit]
  rw [intervalIntegral.integral_sub hint1 hint2, hibp, sub_neg_eq_add,
    ← intervalIntegral.integral_add hint1 hint3, hqτ_deriv]
  exact intervalIntegral.integral_congr fun _ _ ↦ (mul_add _ _ _).symm

/-- **Counterexample to the Section 2.2 unscaled minus-sign residual formula and $r \to 0^+$
limit.** For $E = \mathbb{R}$, $y(t) = 1 + t^2$, $x = 1 = y(0)$, $\theta(z)_0 = z$, $W = 1$,
$\Lambda = 1$, $t_f = 2$, $c = 1$, and $p = 2 > 1$:
1. At $r = 1$, the true weak residual integral
   $\int_0^2 \bigl(\psi_{2,1,1}(t)\,(R(t, 1)\Lambda)_0 + \dot{\psi}_{2,1,1}(t)\,R(t, 1)_0\bigr)\,dt$
   is strictly positive and does not equal the unscaled minus-sign expression
   $\int_{-1}^1 R(1 + \tau/2, 1)_0\,(\tilde{\psi}_2(\tau) - \dot{\tilde{\psi}}_2(\tau))\,d\tau$
   (which is nonpositive);
2. As $r \to 0^+$, the unscaled weak residual integral converges to $0$, whereas
   $(R(1, 1)\Lambda)_0 \int_0^1 \tilde{\psi}_2(\tau)\,d\tau \ne 0$. -/
theorem wedmd_rescaled_residual_sign_and_limit_counterexample :
    let y : ℝ → ℝ := fun t ↦ 1 + t ^ 2; let x : ℝ := 1
    let θ : ℝ → Fin 1 → ℝ := fun z _ ↦ z
    let W : Matrix (Fin 1) (Fin 1) ℝ := 1; let Λ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let tf : ℝ := 2; let c : ℝ := 1; let p : ℝ := 2
    y 0 = x ∧ 1 < p ∧ 0 < c ∧ c < tf ∧
      (∫ t in (0 : ℝ)..tf,
          ((wedmdTestFunc p 1 c t) • Matrix.vecMul (wedmdClosureResidual θ W Λ y t x) Λ 0 +
            (deriv (wedmdTestFunc p 1 c) t) • wedmdClosureResidual θ W Λ y t x 0)) ≠
        (∫ τ in (-1 : ℝ)..1,
          wedmdClosureResidual θ W Λ y (c + (1 / 2) * τ) x 0 *
            (wedmdRefBump p τ - deriv (wedmdRefBump p) τ)) ∧
      Filter.Tendsto
        (fun r : ℝ ↦ ∫ t in (0 : ℝ)..tf,
          ((wedmdTestFunc p r c t) • Matrix.vecMul (wedmdClosureResidual θ W Λ y t x) Λ 0 +
            (deriv (wedmdTestFunc p r c) t) • wedmdClosureResidual θ W Λ y t x 0))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
      Matrix.vecMul (wedmdClosureResidual θ W Λ y c x) Λ 0 *
          (∫ τ in (0 : ℝ)..1, wedmdRefBump p τ) ≠ 0 := by
  intro y x θ W Λ tf c p
  let R0 : ℝ → ℝ := fun t ↦ 1 + t ^ 2 - Real.exp t
  have hR_eq : ∀ t : ℝ, wedmdClosureResidual θ W Λ y t x 0 = R0 t := fun t ↦ by
    simpa only [θ, y, x, R0, one_mul] using wedmdClosureResidual_fin_one_one_apply θ y t x
  have hvecMul_one : ∀ v : Fin 1 → ℝ, Matrix.vecMul v Λ 0 = v 0 := fun v ↦ by
    simp [Λ, Matrix.vecMul, dotProduct]
  have hR0_deriv : ∀ t : ℝ, HasDerivAt R0 (2 * t - Real.exp t) t := fun t ↦
    (((hasDerivAt_pow 2 t).const_add 1).congr_deriv (by push_cast; ring)).sub
      (Real.hasDerivAt_exp t)
  have hderiv_R0 : deriv R0 = fun t ↦ 2 * t - Real.exp t := funext fun t ↦ (hR0_deriv t).deriv
  have hR0_cd : ContDiff ℝ 1 R0 := contDiff_one_iff_deriv.mpr
    ⟨fun t ↦ (hR0_deriv t).differentiableAt,
      hderiv_R0 ▸ (continuous_const.mul continuous_id).sub Real.continuous_exp⟩
  have htrue_pos : 0 < ∫ t in (0 : ℝ)..tf,
      ((wedmdTestFunc p 1 c t) • Matrix.vecMul (wedmdClosureResidual θ W Λ y t x) Λ 0 +
        (deriv (wedmdTestFunc p 1 c) t) • wedmdClosureResidual θ W Λ y t x 0) := by
    simp_rw [hvecMul_one, hR_eq, smul_eq_mul]
    rw [ibp_true_weak_residual_scalar (by norm_num [p]) (by norm_num) (by norm_num [c])
      (by norm_num [c, tf]) hR0_cd, hderiv_R0]
    have hcongr : ∀ t : ℝ, wedmdTestFunc p 1 c t * (R0 t - (2 * t - Real.exp t)) =
        wedmdTestFunc p 1 c t * (t - 1) ^ 2 := fun t ↦ by dsimp only [R0]; ring
    simp_rw [hcongr]
    refine intervalIntegral.integral_pos (by norm_num [tf])
      ((continuous_wedmdTestFunc (by norm_num [p]) 1 (by norm_num) c).mul
        ((continuous_id.sub continuous_const).pow 2)).continuousOn
      (fun t _ ↦ mul_nonneg (wedmdTestFunc_nonneg p 1 (by norm_num [p]) (by norm_num) c t)
        (sq_nonneg _))
      ⟨5 / 4, by norm_num [tf], mul_pos ?_ (by norm_num)⟩
    dsimp only [p, c]; rw [wedmdTestFunc_apply, wedmdRefBump_pos_iff (by norm_num)]; norm_num
  have hpaper_nonpos : (∫ τ in (-1 : ℝ)..1,
      wedmdClosureResidual θ W Λ y (c + (1 / 2) * τ) x 0 *
        (wedmdRefBump p τ - deriv (wedmdRefBump p) τ)) ≤ 0 := by
    simp_rw [hR_eq]
    rw [ibp_paper_minus_residual_scalar (by norm_num [p]) hR0_cd, hderiv_R0, ← neg_nonneg,
      ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_nonneg (by norm_num) fun τ hτ ↦ neg_nonneg.mpr ?_
    let t : ℝ := c + (1 / 2) * τ
    have ht_lo : 1 / 2 ≤ t := by dsimp only [t, c]; linarith [hτ.1]
    have ht_hi : t ≤ 3 / 2 := by dsimp only [t, c]; linarith [hτ.2]
    have hexp_ge : 1 + t + t ^ 2 / 2 ≤ Real.exp t := by
      simpa [Finset.sum_range_succ] using Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ t) 3
    exact mul_nonpos_of_nonneg_of_nonpos (wedmdRefBump_nonneg p τ)
      (by change (1 + t ^ 2 - Real.exp t) + (1 / 2) * (2 * t - Real.exp t) ≤ 0; nlinarith)
  have hlim0 : Filter.Tendsto
      (fun r : ℝ ↦ ∫ t in (0 : ℝ)..tf,
        ((wedmdTestFunc p r c t) • Matrix.vecMul (wedmdClosureResidual θ W Λ y t x) Λ 0 +
          (deriv (wedmdTestFunc p r c) t) • wedmdClosureResidual θ W Λ y t x 0))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    tendsto_wedmd_residual_integral_zero (by norm_num [p]) (by norm_num [c]) (by norm_num [c, tf]) Λ
      (funext hR_eq ▸ hR0_cd) (continuousOn_wedmdClosureResidual
        (continuousOn_pi.mpr fun _ ↦ (continuous_const.add (continuous_pow 2)).continuousOn) W Λ x)
  have hRc_ne : Matrix.vecMul (wedmdClosureResidual θ W Λ y c x) Λ 0 *
      (∫ τ in (0 : ℝ)..1, wedmdRefBump p τ) ≠ 0 := by
    rw [hvecMul_one, hR_eq]
    have hexp1 : (5 : ℝ) / 2 ≤ Real.exp 1 := by
      have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 3
      have hval : (∑ i ∈ Finset.range 3, (1 : ℝ) ^ i / (Nat.factorial i : ℝ)) = 5 / 2 := by
        simp [Finset.sum_range_succ]; norm_num
      linarith
    exact mul_ne_zero (show R0 c < 0 by dsimp only [R0, c]; linarith).ne
      (integral_wedmdRefBump_Icc_zero_one_pos (by norm_num [p])).ne'
  exact ⟨by simp [y, x], by norm_num [p], by norm_num [c], by norm_num [c, tf],
    by linarith [htrue_pos, hpaper_nonpos], hlim0, hRc_ne⟩

end Section22Counterexample

end Papers.arxiv_2607_25950
