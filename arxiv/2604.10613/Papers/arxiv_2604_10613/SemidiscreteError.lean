module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arushi Arushi, Naresh Kumar, "A High-Order
   Conformal FEM for Multidimensional Nonlinear Collisional Breakage Equations: Analysis and
   Computation", arXiv:2604.10613v1, https://arxiv.org/abs/2604.10613. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.LagrangeProjection
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2604_10613.SemidiscreteStability
public import TauCeti.Analysis.Sobolev.W1p.Zero

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Semidiscrete Galerkin A Priori Error Analysis for Nonlinear Collisional Breakage Equations

Establishes the test-space equivalence between $H^1_0(\mathcal{D})$ and $L^2(\mathcal{D})$
for the continuous weak formulation Eq. (6), together with optimal high-order
$O(h^{s+1})$ a priori $L^2(\mathcal{D})$ error estimates for the semidiscrete conforming finite
element Galerkin method on bounded hyperrectangles $\mathcal{D} = (0, x_{\max})$, verified under
standard Lean axioms.

## Main declarations
- Domain and $L^2(\mathcal{D})$ transport bridges: `isBounded_truncDomain`, `convex_truncDomain`,
  `truncL2Equiv`, `coeFn_truncL2Equiv`, `truncLagrangeL2Submodule`.
- Continuous weak-form test space and equivalence: `truncH10Submodule`,
  `dense_truncH10Submodule`, `isWeakSolutionOn_truncH10Submodule_iff_top`.
- Semidiscrete a priori $L^2(\mathcal{D})$ error bounds (Theorem 3.3):
  `semidiscrete_error_le_of_bound`, `semidiscrete_error_top_degree_le_of_bound`,
  `semidiscrete_error_le`, `semidiscrete_error_top_degree_le`.

## Source correspondence
- `arXiv:2604.10613v1` (`NCFE.tex`):
  - Section 2.1, Eq. (6) (lines 233–238): test-space equivalence between
    $H^1_0(\mathcal{D})$ and $L^2(\mathcal{D})$ via $L^2(\mathcal{D})$ continuity of
    $\mathcal{A}$ and $\mathcal{B}$ and density of $H^1_0(\mathcal{D})$.
  - Section 3, Theorem 3.3 (lines 638–805): optimal $O(h^{s+1})$ semidiscrete convergence
    using $L^2$-projection error decomposition $u - u_h = \eta + \theta$, orthogonality
    $\langle u_t - \Pi_h u_t, \theta \rangle = 0$, local Lipschitz bounds on $\mathcal{A}$ and
    $\mathcal{B}$, integrating-factor FTC, and
    `FiniteElement.SimplicialTriangulation.exists_lagrangeL2Proj_norm_error_le`.

## Formalization Notes
- `arXiv:2604.10613v1`, Section 3 (*A Priori Error Estimate for the Semidiscrete Scheme*),
  Theorem 3.3 (lines 638–643 and 798–805): Theorem 3.3
  states the time-integral term without squares whereas its derivation (lines 766–803) gives
  $\big(\int_0^t (\|u\|_{H^{s+1}}^2 + \|u_t\|_{H^{s+1}}^2)\, ds\big)^{1/2}$, and the local
  Lipschitz constants $C_{\mathcal{A}}, C_{\mathcal{B}}$ depend on uniform $L^2(\mathcal{D})$
  bounds on $u$ and $u_h$ (either assumed explicitly in `semidiscrete_error_le_of_bound` or
  supplied unconditionally on the Lemma 3.1 stability horizon $K T \|u_0\| < 1$ in
  `semidiscrete_error_le`); the degree range is extended from $r > 1$ to all $r \ge 1$.
- `arXiv:2604.10613v1`, Section 2.1 (Eq. (6), line 233): testing against
  $H^1_0(\mathcal{D})$ is equivalent to testing against all of $L^2(\mathcal{D})$
  (`isWeakSolutionOn_truncH10Submodule_iff_top`), including conforming spaces $V_h$ without
  boundary conditions. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2604_10613

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)

/-! ### 1. Domain Helpers, $L^2(\mathcal{D})$ Identification, and $H^1_0(\mathcal{D})$ Test Space -/

section SubspacesAndEquivalence
variable {d : ℕ}

/-- Boundedness of the truncated domain $\mathcal{D} = (0, x_{\max})$. -/
theorem isBounded_truncDomain (xMax : Fin d → ℝ) :
    Bornology.IsBounded (truncDomain xMax : Set Euc[d]) := by
  rw [truncDomain_def]; exact FiniteElement.isBounded_openBox 0 xMax

/-- Convexity of the truncated domain $\mathcal{D} = (0, x_{\max})$. -/
theorem convex_truncDomain (xMax : Fin d → ℝ) :
    Convex ℝ (truncDomain xMax : Set Euc[d]) := by
  rw [truncDomain_def]; exact FiniteElement.convex_openBox 0 xMax

/-- Canonical linear isometric equivalence between
$L^2(\mathcal{D}, \mathrm{vol}|_{\mathcal{D}})$ and `TruncL2 xMax`. -/
def truncL2Equiv (xMax : Fin d → ℝ) :
    Lp ℝ 2 (volume.restrict (truncDomain xMax : Set Euc[d])) ≃ₗᵢ[ℝ] TruncL2 xMax :=
  @Eq.ndrec (Measure Euc[d]) (volume.restrict (truncDomain xMax : Set Euc[d]))
    (fun μ ↦ Lp ℝ 2 (volume.restrict (truncDomain xMax : Set Euc[d])) ≃ₗᵢ[ℝ] Lp ℝ 2 μ)
    (LinearIsometryEquiv.refl ℝ _) (truncMeasure xMax) (truncMeasure_def xMax).symm

theorem truncL2Equiv_def (xMax : Fin d → ℝ) :
    truncL2Equiv xMax =
      @Eq.ndrec (Measure Euc[d]) (volume.restrict (truncDomain xMax : Set Euc[d]))
        (fun μ ↦ Lp ℝ 2 (volume.restrict (truncDomain xMax : Set Euc[d])) ≃ₗᵢ[ℝ] Lp ℝ 2 μ)
        (LinearIsometryEquiv.refl ℝ _) (truncMeasure xMax) (truncMeasure_def xMax).symm := by
  rfl

/-- Almost-everywhere equality of representatives under `truncL2Equiv`. -/
theorem coeFn_truncL2Equiv (xMax : Fin d → ℝ)
    (f : Lp ℝ 2 (volume.restrict (truncDomain xMax : Set Euc[d]))) :
    (truncL2Equiv xMax f : Euc[d] → ℝ) =ᵐ[truncMeasure xMax] (f : Euc[d] → ℝ) := by
  have hGen : ∀ {μ₁ μ₂ : Measure Euc[d]} (hμ : μ₁ = μ₂) (g : Lp ℝ 2 μ₁),
      ((@Eq.ndrec (Measure Euc[d]) μ₁ (fun μ ↦ Lp ℝ 2 μ₁ ≃ₗᵢ[ℝ] Lp ℝ 2 μ)
        (LinearIsometryEquiv.refl ℝ _) μ₂ hμ) g : Euc[d] → ℝ) =ᵐ[μ₂] (g : Euc[d] → ℝ) := by
    intro μ₁ μ₂ hμ g; subst hμ; rfl
  rw [truncL2Equiv_def]
  exact hGen (truncMeasure_def xMax).symm f

/-- Conforming Lagrange $L^2(\mathcal{D})$ submodule embedded in `TruncL2 xMax`. -/
def truncLagrangeL2Submodule {xMax : Fin d → ℝ}
    (T : FiniteElement.SimplicialTriangulation d (truncDomain xMax)) (r : ℕ) :
    Submodule ℝ (TruncL2 xMax) :=
  (T.lagrangeL2Submodule (isBounded_truncDomain xMax) r).map (truncL2Equiv xMax).toLinearMap

theorem truncLagrangeL2Submodule_def {xMax : Fin d → ℝ}
    (T : FiniteElement.SimplicialTriangulation d (truncDomain xMax)) (r : ℕ) :
    truncLagrangeL2Submodule T r =
      (T.lagrangeL2Submodule (isBounded_truncDomain xMax) r).map
        (truncL2Equiv xMax).toLinearMap := by rfl

@[simp, grind =]
theorem mem_truncLagrangeL2Submodule_iff {xMax : Fin d → ℝ}
    (T : FiniteElement.SimplicialTriangulation d (truncDomain xMax)) {r : ℕ}
    {φ : TruncL2 xMax} :
    φ ∈ truncLagrangeL2Submodule T r ↔
      (truncL2Equiv xMax).symm φ ∈ T.lagrangeL2Submodule (isBounded_truncDomain xMax) r := by
  rw [truncLagrangeL2Submodule_def, Submodule.mem_map]
  constructor
  · rintro ⟨w, hw, rfl⟩; simp [hw]
  · intro h; exact ⟨(truncL2Equiv xMax).symm φ, h, (truncL2Equiv xMax).apply_symm_apply φ⟩

instance instFiniteDimensionalTruncLagrangeL2Submodule {xMax : Fin d → ℝ}
    (T : FiniteElement.SimplicialTriangulation d (truncDomain xMax)) (r : ℕ) :
    FiniteDimensional ℝ (truncLagrangeL2Submodule T r) := by
  let e : T.lagrangeL2Submodule (isBounded_truncDomain xMax) r ≃ₗ[ℝ]
      truncLagrangeL2Submodule T r :=
    { toFun := fun v ↦ ⟨truncL2Equiv xMax v.1, (mem_truncLagrangeL2Submodule_iff T).mpr (by
        simp [v.2])⟩
      invFun := fun v ↦ ⟨(truncL2Equiv xMax).symm v.1,
        (mem_truncLagrangeL2Submodule_iff T).mp v.2⟩
      left_inv := fun v ↦ Subtype.ext ((truncL2Equiv xMax).symm_apply_apply v.1)
      right_inv := fun v ↦ Subtype.ext ((truncL2Equiv xMax).apply_symm_apply v.1)
      map_add' := fun u v ↦ Subtype.ext ((truncL2Equiv xMax).map_add u.1 v.1)
      map_smul' := fun c u ↦ Subtype.ext ((truncL2Equiv xMax).map_smul c u.1) }
  exact e.finiteDimensional

instance instCompleteSpaceTruncLagrangeL2Submodule {xMax : Fin d → ℝ}
    (T : FiniteElement.SimplicialTriangulation d (truncDomain xMax)) (r : ℕ) :
    CompleteSpace (truncLagrangeL2Submodule T r) :=
  FiniteDimensional.completeSpace ℝ (truncLagrangeL2Submodule T r)

private lemma starProjection_truncLagrangeL2Submodule {xMax : Fin d → ℝ}
    (T : FiniteElement.SimplicialTriangulation d (truncDomain xMax)) (r : ℕ)
    (v : Lp ℝ 2 (volume.restrict (truncDomain xMax : Set Euc[d]))) :
    (truncLagrangeL2Submodule T r).starProjection (truncL2Equiv xMax v) =
      truncL2Equiv xMax (T.lagrangeL2Proj (isBounded_truncDomain xMax) r v) := by
  let P := T.lagrangeL2Proj (isBounded_truncDomain xMax) r v
  have hMem : truncL2Equiv xMax P ∈ truncLagrangeL2Submodule T r :=
    (mem_truncLagrangeL2Submodule_iff T).mpr (by
      simpa using T.lagrangeL2Proj_mem (isBounded_truncDomain xMax) r v)
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (u := truncL2Equiv xMax v) hMem fun w hw ↦ ?_
  rw [mem_truncLagrangeL2Submodule_iff] at hw
  have hSub : truncL2Equiv xMax v - truncL2Equiv xMax P = truncL2Equiv xMax (v - P) :=
    ((truncL2Equiv xMax).map_sub v P).symm
  rw [hSub, ← (truncL2Equiv xMax).apply_symm_apply w, (truncL2Equiv xMax).inner_map_map]
  exact T.inner_sub_lagrangeL2Proj_eq_zero (isBounded_truncDomain xMax) r v hw

/-- Image of $H^1_0(\mathcal{D})$ in `TruncL2 xMax`. -/
def truncH10Submodule (xMax : Fin d → ℝ) : Submodule ℝ (TruncL2 xMax) :=
  (LinearMap.range
    (TauCeti.W1p0.valueL (mu := volume) (Omega := truncDomain xMax) (p := 2)).toLinearMap).map
    (truncL2Equiv xMax).toLinearMap

theorem truncH10Submodule_def (xMax : Fin d → ℝ) :
    truncH10Submodule xMax =
      (LinearMap.range
        (TauCeti.W1p0.valueL (mu := volume) (Omega := truncDomain xMax) (p := 2)).toLinearMap).map
        (truncL2Equiv xMax).toLinearMap := by rfl

@[grind =]
theorem mem_truncH10Submodule_iff {xMax : Fin d → ℝ} {φ : TruncL2 xMax} :
    φ ∈ truncH10Submodule xMax ↔
      ∃ w : TauCeti.W1p0 volume (truncDomain xMax) 2,
        truncL2Equiv xMax (TauCeti.W1p0.valueL w) = φ := by
  rw [truncH10Submodule_def, Submodule.mem_map]
  constructor
  · rintro ⟨_, ⟨w, rfl⟩, rfl⟩; exact ⟨w, rfl⟩
  · rintro ⟨w, rfl⟩; exact ⟨TauCeti.W1p0.valueL w, ⟨w, rfl⟩, rfl⟩

/-- Density of `truncH10Submodule xMax` in `TruncL2 xMax`. -/
theorem dense_truncH10Submodule (xMax : Fin d → ℝ) :
    Dense (truncH10Submodule xMax : Set (TruncL2 xMax)) := by
  have hDenseRange : DenseRange
      (fun w : TauCeti.W1p0 volume (truncDomain xMax) 2 ↦
        truncL2Equiv xMax (TauCeti.W1p0.valueL w)) :=
    (truncL2Equiv xMax).surjective.denseRange.comp
      (TauCeti.W1p0.denseRange_valueL_two (mu := volume) (Omega := truncDomain xMax))
      (truncL2Equiv xMax).continuous
  have hRangeEq : Set.range (fun w : TauCeti.W1p0 volume (truncDomain xMax) 2 ↦
        truncL2Equiv xMax (TauCeti.W1p0.valueL w)) =
      (truncH10Submodule xMax : Set (TruncL2 xMax)) := by
    ext φ; simp [mem_truncH10Submodule_iff]
  rw [← hRangeEq]
  exact dense_iff_closure_eq.mpr hDenseRange.closure_range

/-- Equivalence of continuous weak solutions tested on $H^1_0(\mathcal{D})$ and on all of
$L^2(\mathcal{D})$ (`⊤`). -/
theorem isWeakSolutionOn_truncH10Submodule_iff_top {xMax : Fin d → ℝ}
    {β : Euc[d] → Euc[d] → Euc[d] → ℝ} {Γ : Euc[d] → Euc[d] → ℝ} {b₀ C₀ : ℝ}
    (hx : ∀ i, 0 ≤ xMax i) (hβ : IsBoundedBreakageKernel xMax β b₀)
    (hΓ : IsBoundedCollisionKernel xMax Γ C₀)
    {u u_t : ℝ → TruncL2 xMax} {u₀ : TruncL2 xMax} {T : ℝ} :
    IsWeakSolutionOn xMax β Γ (truncH10Submodule xMax) u u_t u₀ T ↔
      IsWeakSolutionOn xMax β Γ ⊤ u u_t u₀ T := by
  constructor
  · intro hWeak
    rw [isWeakSolutionOn_iff] at hWeak ⊢
    refine ⟨hWeak.1, fun t ht φ _ ↦ ?_⟩
    let F : TruncL2 xMax → ℝ := fun ψ ↦
      inner ℝ (u_t t) ψ + aggForm xMax Γ (u t) (u t) ψ - breakForm xMax β Γ (u t) (u t) ψ
    have hC0 : 0 ≤ C₀ := (isBoundedCollisionKernel_iff.mp hΓ).1
    have hb0 : 0 ≤ b₀ := (isBoundedBreakageKernel_iff.mp hβ).1
    have hContAgg : Continuous fun ψ : TruncL2 xMax ↦ aggForm xMax Γ (u t) (u t) ψ := by
      rw [Metric.continuous_iff]
      intro ψ₀ ε hε
      let K_A := C₀ * (truncVol xMax) ^ ((1 : ℝ) / 2) * ‖u t‖ * ‖u t‖
      have hKA : 0 ≤ K_A := by have := truncVol_nonneg hx; positivity
      have hKA1 : 0 < K_A + 1 := add_pos_of_nonneg_of_pos hKA one_pos
      refine ⟨ε / (K_A + 1), div_pos hε hKA1, fun ψ hψ ↦ ?_⟩
      rw [Real.dist_eq, ← aggForm_sub_right hΓ]
      refine (abs_aggForm_le hx hΓ (u t) (u t) (ψ - ψ₀)).trans_lt ?_
      have hMul : C₀ * (truncVol xMax) ^ ((1 : ℝ) / 2) * ‖ψ - ψ₀‖ * ‖u t‖ * ‖u t‖ =
          K_A * dist ψ ψ₀ := by
        rw [dist_eq_norm]; dsimp only [K_A]; ring
      rw [hMul]
      calc K_A * dist ψ ψ₀ ≤ K_A * (ε / (K_A + 1)) := mul_le_mul_of_nonneg_left hψ.le hKA
        _ < (K_A + 1) * (ε / (K_A + 1)) :=
            mul_lt_mul_of_pos_right (lt_add_one K_A) (div_pos hε hKA1)
        _ = ε := mul_div_cancel₀ ε hKA1.ne'
    have hContBreak : Continuous fun ψ : TruncL2 xMax ↦ breakForm xMax β Γ (u t) (u t) ψ := by
      rw [Metric.continuous_iff]
      intro ψ₀ ε hε
      let K_B := C₀ * b₀ * (truncVol xMax) ^ ((3 : ℝ) / 2) * ‖u t‖ * ‖u t‖
      have hKB : 0 ≤ K_B := by have := truncVol_nonneg hx; positivity
      have hKB1 : 0 < K_B + 1 := add_pos_of_nonneg_of_pos hKB one_pos
      refine ⟨ε / (K_B + 1), div_pos hε hKB1, fun ψ hψ ↦ ?_⟩
      rw [Real.dist_eq, ← breakForm_sub_right hβ hΓ]
      refine (abs_breakForm_le hx hβ hΓ (u t) (u t) (ψ - ψ₀)).trans_lt ?_
      have hMul : C₀ * b₀ * (truncVol xMax) ^ ((3 : ℝ) / 2) * ‖ψ - ψ₀‖ * ‖u t‖ * ‖u t‖ =
          K_B * dist ψ ψ₀ := by
        rw [dist_eq_norm]; dsimp only [K_B]; ring
      rw [hMul]
      calc K_B * dist ψ ψ₀ ≤ K_B * (ε / (K_B + 1)) := mul_le_mul_of_nonneg_left hψ.le hKB
        _ < (K_B + 1) * (ε / (K_B + 1)) :=
            mul_lt_mul_of_pos_right (lt_add_one K_B) (div_pos hε hKB1)
        _ = ε := mul_div_cancel₀ ε hKB1.ne'
    have hContF : Continuous F :=
      ((continuous_const.inner continuous_id).add hContAgg).sub hContBreak
    have hClosed : IsClosed {ψ : TruncL2 xMax | F ψ = 0} := isClosed_eq hContF continuous_const
    have hSub : (truncH10Submodule xMax : Set (TruncL2 xMax)) ⊆ {ψ | F ψ = 0} :=
      fun ψ hψ ↦ sub_eq_zero.mpr (hWeak.2 t ht ψ hψ)
    have hUniv : Set.univ ⊆ {ψ : TruncL2 xMax | F ψ = 0} :=
      (dense_truncH10Submodule xMax).closure_eq ▸ closure_minimal hSub hClosed
    exact eq_of_sub_eq_zero (hUniv (Set.mem_univ φ))
  · exact fun hTop ↦ hTop.mono_submodule le_top

end SubspacesAndEquivalence

/-! ### 2. Semidiscrete A Priori $L^2(\mathcal{D})$ Error Estimates (Theorem 3.3) -/

section SemidiscreteErrorEstimates

private lemma continuousOn_trilinear_comp {d : ℕ} {xMax : Fin d → ℝ}
    (F : TruncL2 xMax → TruncL2 xMax → TruncL2 xMax → ℝ) (C_F : ℝ) (hCF : 0 ≤ C_F)
    (hSubL : ∀ u₁ u₂ v w, F (u₁ - u₂) v w = F u₁ v w - F u₂ v w)
    (hSubM : ∀ u v₁ v₂ w, F u (v₁ - v₂) w = F u v₁ w - F u v₂ w)
    (hSubR : ∀ u v w₁ w₂, F u v (w₁ - w₂) = F u v w₁ - F u v w₂)
    (hBd : ∀ u v w, |F u v w| ≤ C_F * ‖w‖ * ‖u‖ * ‖v‖)
    {s : Set ℝ} {f g h : ℝ → TruncL2 xMax}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) (hh : ContinuousOn h s) :
    ContinuousOn (fun t ↦ F (f t) (g t) (h t)) s := by
  intro t₀ ht₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let M_b := max 1 (max ‖f t₀‖ (max ‖g t₀‖ ‖h t₀‖) + 1)
  have hMb : 0 < M_b := by positivity
  let δ_val := min 1 (ε / (3 * (C_F + 1) * M_b ^ 2))
  have hδ : 0 < δ_val := lt_min one_pos (div_pos hε (by positivity))
  obtain ⟨δ₁, hδ₁, hF⟩ := Metric.continuousWithinAt_iff.mp (hf t₀ ht₀) δ_val hδ
  obtain ⟨δ₂, hδ₂, hG⟩ := Metric.continuousWithinAt_iff.mp (hg t₀ ht₀) δ_val hδ
  obtain ⟨δ₃, hδ₃, hH⟩ := Metric.continuousWithinAt_iff.mp (hh t₀ ht₀) δ_val hδ
  refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃), fun t ht hdt ↦ ?_⟩
  have hdt1 : dist (f t) (f t₀) < δ_val := hF ht (hdt.trans_le (min_le_left _ _))
  have hdt2 : dist (g t) (g t₀) < δ_val :=
    hG ht (hdt.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hdt3 : dist (h t) (h t₀) < δ_val :=
    hH ht (hdt.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have hf0_le : ‖f t₀‖ ≤ M_b :=
    (le_max_left ‖f t₀‖ (max ‖g t₀‖ ‖h t₀‖)).trans
      ((le_add_of_nonneg_right zero_le_one).trans (le_max_right 1 _))
  have hg0_le : ‖g t₀‖ ≤ M_b :=
    ((le_max_left ‖g t₀‖ ‖h t₀‖).trans (le_max_right ‖f t₀‖ _)).trans
      ((le_add_of_nonneg_right zero_le_one).trans (le_max_right 1 _))
  have hh0_le : ‖h t₀‖ ≤ M_b :=
    ((le_max_right ‖g t₀‖ ‖h t₀‖).trans (le_max_right ‖f t₀‖ _)).trans
      ((le_add_of_nonneg_right zero_le_one).trans (le_max_right 1 _))
  have hNormAdd : ∀ (u v : TruncL2 xMax), dist u v < δ_val → ‖v‖ + 1 ≤ M_b → ‖u‖ ≤ M_b := by
    intro u v huv hvM
    have hSub : ‖u - v‖ ≤ 1 := (dist_eq_norm u v ▸ huv.trans_le (min_le_left _ _)).le
    have hTri : ‖u‖ ≤ ‖v‖ + ‖u - v‖ := by
      calc ‖u‖ = ‖v + (u - v)‖ := by congr 1; abel
        _ ≤ ‖v‖ + ‖u - v‖ := norm_add_le _ _
    linarith
  have hMax1 : ‖f t₀‖ ≤ max ‖f t₀‖ (max ‖g t₀‖ ‖h t₀‖) := le_max_left _ _
  have hMax2 : ‖g t₀‖ ≤ max ‖f t₀‖ (max ‖g t₀‖ ‖h t₀‖) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hMax3 : ‖h t₀‖ ≤ max ‖f t₀‖ (max ‖g t₀‖ ‖h t₀‖) :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hMaxM : max ‖f t₀‖ (max ‖g t₀‖ ‖h t₀‖) + 1 ≤ M_b := le_max_right 1 _
  have hf_le : ‖f t‖ ≤ M_b := hNormAdd (f t) (f t₀) hdt1 (by linarith)
  have hg_le : ‖g t‖ ≤ M_b := hNormAdd (g t) (g t₀) hdt2 (by linarith)
  have hh_le : ‖h t‖ ≤ M_b := hNormAdd (h t) (h t₀) hdt3 (by linarith)
  have hSplit : F (f t) (g t) (h t) - F (f t₀) (g t₀) (h t₀) =
      F (f t - f t₀) (g t) (h t) + F (f t₀) (g t - g t₀) (h t) +
        F (f t₀) (g t₀) (h t - h t₀) := by
    rw [hSubL, hSubM, hSubR]; ring
  rw [Real.dist_eq, hSplit]
  have h1 : |F (f t - f t₀) (g t) (h t)| ≤ C_F * M_b ^ 2 * dist (f t) (f t₀) := by
    refine (hBd _ _ _).trans ?_
    rw [← dist_eq_norm]
    calc C_F * ‖h t‖ * dist (f t) (f t₀) * ‖g t‖ =
          C_F * (‖h t‖ * ‖g t‖) * dist (f t) (f t₀) := by ring
      _ ≤ C_F * (M_b * M_b) * dist (f t) (f t₀) := by gcongr
      _ = C_F * M_b ^ 2 * dist (f t) (f t₀) := by ring
  have h2 : |F (f t₀) (g t - g t₀) (h t)| ≤ C_F * M_b ^ 2 * dist (g t) (g t₀) := by
    refine (hBd _ _ _).trans ?_
    rw [← dist_eq_norm]
    calc C_F * ‖h t‖ * ‖f t₀‖ * dist (g t) (g t₀) =
          C_F * (‖h t‖ * ‖f t₀‖) * dist (g t) (g t₀) := by ring
      _ ≤ C_F * (M_b * M_b) * dist (g t) (g t₀) := by gcongr
      _ = C_F * M_b ^ 2 * dist (g t) (g t₀) := by ring
  have h3 : |F (f t₀) (g t₀) (h t - h t₀)| ≤ C_F * M_b ^ 2 * dist (h t) (h t₀) := by
    refine (hBd _ _ _).trans ?_
    rw [← dist_eq_norm]
    calc C_F * dist (h t) (h t₀) * ‖f t₀‖ * ‖g t₀‖ =
          C_F * (‖f t₀‖ * ‖g t₀‖) * dist (h t) (h t₀) := by ring
      _ ≤ C_F * (M_b * M_b) * dist (h t) (h t₀) := by gcongr
      _ = C_F * M_b ^ 2 * dist (h t) (h t₀) := by ring
  have hEach : ∀ d_val : ℝ, 0 ≤ d_val → d_val < δ_val → C_F * M_b ^ 2 * d_val < ε / 3 := by
    intro d_val hd_nn hd_val
    have hbound : d_val < ε / (3 * (C_F + 1) * M_b ^ 2) := hd_val.trans_le (min_le_right _ _)
    calc C_F * M_b ^ 2 * d_val ≤ (C_F + 1) * M_b ^ 2 * d_val := by gcongr; linarith
      _ < (C_F + 1) * M_b ^ 2 * (ε / (3 * (C_F + 1) * M_b ^ 2)) :=
          mul_lt_mul_of_pos_left hbound (by positivity)
      _ = ε / 3 := by field_simp
  refine (abs_add_le _ _).trans_lt ?_
  have h12 : |F (f t - f t₀) (g t) (h t) + F (f t₀) (g t - g t₀) (h t)| < 2 * (ε / 3) := by
    refine (abs_add_le _ _).trans_lt ?_
    linarith [h1.trans_lt (hEach _ dist_nonneg hdt1), h2.trans_lt (hEach _ dist_nonneg hdt2)]
  linarith [h3.trans_lt (hEach _ dist_nonneg hdt3)]

private lemma continuousOn_aggForm_comp {d : ℕ} {xMax : Fin d → ℝ}
    {Γ : Euc[d] → Euc[d] → ℝ} {C₀ : ℝ} (hx : ∀ i, 0 ≤ xMax i)
    (hΓ : IsBoundedCollisionKernel xMax Γ C₀) {s : Set ℝ} {f g h : ℝ → TruncL2 xMax}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) (hh : ContinuousOn h s) :
    ContinuousOn (fun t ↦ aggForm xMax Γ (f t) (g t) (h t)) s :=
  continuousOn_trilinear_comp (aggForm xMax Γ) (C₀ * (truncVol xMax) ^ ((1 : ℝ) / 2))
    (by have := truncVol_nonneg hx; have := (isBoundedCollisionKernel_iff.mp hΓ).1; positivity)
    (aggForm_sub_left hΓ) (aggForm_sub_middle hΓ) (aggForm_sub_right hΓ)
    (abs_aggForm_le hx hΓ) hf hg hh

private lemma continuousOn_breakForm_comp {d : ℕ} {xMax : Fin d → ℝ}
    {β : Euc[d] → Euc[d] → Euc[d] → ℝ} {Γ : Euc[d] → Euc[d] → ℝ} {b₀ C₀ : ℝ}
    (hx : ∀ i, 0 ≤ xMax i) (hβ : IsBoundedBreakageKernel xMax β b₀)
    (hΓ : IsBoundedCollisionKernel xMax Γ C₀) {s : Set ℝ} {f g h : ℝ → TruncL2 xMax}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) (hh : ContinuousOn h s) :
    ContinuousOn (fun t ↦ breakForm xMax β Γ (f t) (g t) (h t)) s :=
  continuousOn_trilinear_comp (breakForm xMax β Γ)
    (C₀ * b₀ * (truncVol xMax) ^ ((3 : ℝ) / 2))
    (by
      have := truncVol_nonneg hx
      have := (isBoundedCollisionKernel_iff.mp hΓ).1
      have := (isBoundedBreakageKernel_iff.mp hβ).1
      positivity)
    (breakForm_sub_left hβ hΓ) (breakForm_sub_middle hβ hΓ) (breakForm_sub_right hβ hΓ)
    (abs_breakForm_le hx hβ hΓ) hf hg hh

/-- Semidiscrete a priori $L^2(\mathcal{D})$ convergence estimate (Theorem 3.3) with an
$h$-independent constant depending on explicit uniform $L^2(\mathcal{D})$ bounds $R_u$ and
$R_h$ for $u$ and $u_h$ on $[0, T]$. -/
theorem semidiscrete_error_le_of_bound {d : ℕ} (hd : 0 < d) {xMax : Fin d → ℝ}
    (hx : ∀ i, 0 < xMax i) {β : Euc[d] → Euc[d] → Euc[d] → ℝ} {Γ : Euc[d] → Euc[d] → ℝ}
    {b₀ C₀ γ₁ γ₂ c_reg : ℝ} (hγ₁ : 0 < γ₁) (hγ₁₂ : γ₁ ≤ γ₂) (hcreg : 0 < c_reg)
    (r s : ℕ) (hr : 1 ≤ r) (hs : s ≤ r)
    (hβ : IsBoundedBreakageKernel xMax β b₀) (hΓ : IsBoundedCollisionKernel xMax Γ C₀)
    {T_time R_u R_h : ℝ} (hRu : 0 ≤ R_u) (hRh : 0 ≤ R_h) :
    ∃ C > 0, ∀ (T : FiniteElement.SimplicialTriangulation d (truncDomain xMax)),
      T.IsQuasiUniformShapeRegular γ₁ γ₂ c_reg →
      ∀ (u_wkp u_t_wkp : ℝ → TauCeti.Wkp volume (truncDomain xMax) 2 (s + 1))
        (u₀ : TruncL2 xMax) (u_h u_h_deriv : ℝ → TruncL2 xMax),
        IsWeakSolutionOn xMax β Γ (truncH10Submodule xMax)
          (fun t ↦ truncL2Equiv xMax (TauCeti.Wkp.value (s + 1) (u_wkp t)))
          (fun t ↦ truncL2Equiv xMax (TauCeti.Wkp.value (s + 1) (u_t_wkp t))) u₀ T_time →
        (∀ t ∈ Icc 0 T_time,
          HasDerivWithinAt (fun r' ↦ TauCeti.Wkp.value (s + 1) (u_wkp r'))
            (TauCeti.Wkp.value (s + 1) (u_t_wkp t)) (Icc 0 T_time) t) →
        (∀ t ∈ Icc 0 T_time, ‖TauCeti.Wkp.value (s + 1) (u_wkp t)‖ ≤ R_u) →
        IntervalIntegrable (fun t ↦ ‖u_wkp t‖ ^ 2) volume 0 T_time →
        IntervalIntegrable (fun t ↦ ‖u_t_wkp t‖ ^ 2) volume 0 T_time →
        IsSemidiscreteSolution xMax β Γ (truncLagrangeL2Submodule T r)
          u_h u_h_deriv u₀ T_time →
        (∀ t ∈ Icc 0 T_time, ‖u_h t‖ ≤ R_h) →
        ∀ t ∈ Icc 0 T_time,
          ‖truncL2Equiv xMax (TauCeti.Wkp.value (s + 1) (u_wkp t)) - u_h t‖ ≤
            C * T.meshSize ^ (s + 1) *
              (‖u_wkp t‖ +
                Real.sqrt (∫ s' in (0 : ℝ)..t, (‖u_wkp s'‖ ^ 2 + ‖u_t_wkp s'‖ ^ 2))) := by
  obtain ⟨C_proj, hC_proj, hProj⟩ :=
    FiniteElement.SimplicialTriangulation.exists_lagrangeL2Proj_norm_error_le
      hd hγ₁ hγ₁₂ hcreg r s hr hs
  have hx_le : ∀ i, 0 ≤ xMax i := fun i ↦ (hx i).le
  let K := stabilityConst xMax C₀ b₀
  have hK : 0 ≤ K :=
    stabilityConst_nonneg hx_le (isBoundedCollisionKernel_iff.mp hΓ).1
      (isBoundedBreakageKernel_iff.mp hβ).1
  let M := K * (R_u + R_h)
  have hM : 0 ≤ M := mul_nonneg hK (add_nonneg hRu hRh)
  let α := 3 * M
  have hα : 0 ≤ α := by positivity
  refine ⟨(1 + Real.sqrt (Real.exp (α * T_time) * M)) * C_proj, by positivity, ?_⟩
  intro T hReg u_wkp u_t_wkp u₀ u_h u_h_deriv hWeak hDerU hBoundU hIntU hIntUt hSemi hBoundH t ht
  have hWeakTop : IsWeakSolutionOn xMax β Γ ⊤
      (fun τ ↦ truncL2Equiv xMax (TauCeti.Wkp.value (s + 1) (u_wkp τ)))
      (fun τ ↦ truncL2Equiv xMax (TauCeti.Wkp.value (s + 1) (u_t_wkp τ))) u₀ T_time :=
    (isWeakSolutionOn_truncH10Submodule_iff_top hx_le hβ hΓ).mp hWeak
  rw [isWeakSolutionOn_iff] at hWeakTop
  rw [isSemidiscreteSolution_iff] at hSemi
  rcases hWeakTop with ⟨hu0, hVarU⟩
  rcases hSemi with ⟨hMemH, hDerH, huh0, hVarH⟩
  let u : ℝ → TruncL2 xMax := fun τ ↦ truncL2Equiv xMax (TauCeti.Wkp.value (s + 1) (u_wkp τ))
  let u_t : ℝ → TruncL2 xMax := fun τ ↦ truncL2Equiv xMax (TauCeti.Wkp.value (s + 1) (u_t_wkp τ))
  let P_h : TruncL2 xMax →L[ℝ] TruncL2 xMax := (truncLagrangeL2Submodule T r).starProjection
  let η : ℝ → TruncL2 xMax := fun τ ↦ u τ - P_h (u τ)
  let θ : ℝ → TruncL2 xMax := fun τ ↦ P_h (u τ) - u_h τ
  let θ' : ℝ → TruncL2 xMax := fun τ ↦ P_h (u_t τ) - u_h_deriv τ
  have hEtaBound : ∀ τ, ‖η τ‖ ≤ C_proj * T.meshSize ^ (s + 1) * ‖u_wkp τ‖ := by
    intro τ
    have hProjτ := hProj (truncDomain xMax) (isBounded_truncDomain xMax)
      (convex_truncDomain xMax) T hReg (u_wkp τ)
    have hEqP : P_h (u τ) =
        truncL2Equiv xMax (T.lagrangeL2Proj (isBounded_truncDomain xMax) r
          (TauCeti.Wkp.value (s + 1) (u_wkp τ))) :=
      starProjection_truncLagrangeL2Submodule T r (TauCeti.Wkp.value (s + 1) (u_wkp τ))
    dsimp only [η, u]
    rw [hEqP, ← (truncL2Equiv xMax).map_sub, (truncL2Equiv xMax).norm_map]
    exact hProjτ
  have hTheta0 : θ 0 = 0 := by
    dsimp only [θ, u]
    rw [hu0, huh0, sub_self]
  have hErrSplit : u t - u_h t = η t + θ t := by
    dsimp only [η, θ]; abel
  have hMeshNonneg : 0 ≤ T.meshSize := (T.meshSize_pos hd).le
  have hC1 : C_proj ≤ (1 + Real.sqrt (Real.exp (α * T_time) * M)) * C_proj := by
    calc C_proj = 1 * C_proj := (one_mul _).symm
      _ ≤ (1 + Real.sqrt (Real.exp (α * T_time) * M)) * C_proj := by
          gcongr; linarith [Real.sqrt_nonneg (Real.exp (α * T_time) * M)]
  have hEtaT : ‖η t‖ ≤ (1 + Real.sqrt (Real.exp (α * T_time) * M)) * C_proj *
      T.meshSize ^ (s + 1) * ‖u_wkp t‖ :=
    (hEtaBound t).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC1 (pow_nonneg hMeshNonneg _)) (norm_nonneg _))
  rcases ht.1.eq_or_lt with rfl | ht0
  · rw [hErrSplit, hTheta0, add_zero, intervalIntegral.integral_same, Real.sqrt_zero, add_zero]
    exact hEtaT
  have hDerU_L2 : ∀ τ ∈ Icc 0 T_time, HasDerivWithinAt u (u_t τ) (Icc 0 T_time) τ := by
    intro τ hτ
    exact (truncL2Equiv xMax).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
      |>.comp_hasDerivWithinAt τ (hDerU τ hτ)
  have hDerTheta : ∀ τ ∈ Icc 0 T_time, HasDerivWithinAt θ (θ' τ) (Icc 0 T_time) τ := fun τ hτ ↦
    (P_h.hasFDerivAt.comp_hasDerivWithinAt τ (hDerU_L2 τ hτ)).sub (hDerH τ hτ)
  have hContU : ContinuousOn u (Icc 0 T_time) := fun τ hτ ↦ (hDerU_L2 τ hτ).continuousWithinAt
  have hContH : ContinuousOn u_h (Icc 0 T_time) := fun τ hτ ↦ (hDerH τ hτ).continuousWithinAt
  have hContTheta : ContinuousOn θ (Icc 0 T_time) := fun τ hτ ↦ (hDerTheta τ hτ).continuousWithinAt
  let rhs : ℝ → ℝ := fun τ ↦
    (breakForm xMax β Γ (u τ) (u τ) (θ τ) - aggForm xMax Γ (u τ) (u τ) (θ τ)) -
      (breakForm xMax β Γ (u_h τ) (u_h τ) (θ τ) - aggForm xMax Γ (u_h τ) (u_h τ) (θ τ))
  have hContRhs : ContinuousOn rhs (Icc 0 T_time) := by
    have hBU := continuousOn_breakForm_comp hx_le hβ hΓ hContU hContU hContTheta
    have hAU := continuousOn_aggForm_comp hx_le hΓ hContU hContU hContTheta
    have hBH := continuousOn_breakForm_comp hx_le hβ hΓ hContH hContH hContTheta
    have hAH := continuousOn_aggForm_comp hx_le hΓ hContH hContH hContTheta
    exact (hBU.sub hAU).sub (hBH.sub hAH)
  have hInnerEq : ∀ τ ∈ Icc 0 T_time, inner ℝ (θ' τ) (θ τ) = rhs τ := by
    intro τ hτ
    have hθMem : θ τ ∈ truncLagrangeL2Submodule T r :=
      (truncLagrangeL2Submodule T r).sub_mem
        ((truncLagrangeL2Submodule T r).starProjection_apply_mem (u τ)) (hMemH τ hτ)
    have hOrtho : inner ℝ (u_t τ - P_h (u_t τ)) (θ τ) = 0 :=
      (truncLagrangeL2Submodule T r).starProjection_inner_eq_zero (u_t τ) (θ τ) hθMem
    have hWU := eq_sub_of_add_eq (hVarU τ hτ (θ τ) Submodule.mem_top)
    have hWH := eq_sub_of_add_eq (hVarH τ hτ (θ τ) hθMem)
    calc inner ℝ (θ' τ) (θ τ)
        = inner ℝ (u_t τ - u_h_deriv τ - (u_t τ - P_h (u_t τ))) (θ τ) := by
            congr 1; dsimp only [θ']; abel
      _ = inner ℝ (u_t τ - u_h_deriv τ) (θ τ) - inner ℝ (u_t τ - P_h (u_t τ)) (θ τ) :=
          inner_sub_left _ _ _
      _ = inner ℝ (u_t τ) (θ τ) - inner ℝ (u_h_deriv τ) (θ τ) := by
          rw [hOrtho, sub_zero, inner_sub_left]
      _ = rhs τ := by rw [hWU, hWH]
  have hRhsLe : ∀ τ ∈ Icc 0 T_time, 2 * rhs τ - α * ‖θ τ‖ ^ 2 ≤ M * ‖η τ‖ ^ 2 := by
    intro τ hτ
    have hSplit : rhs τ =
        (breakForm xMax β Γ (u τ - u_h τ) (u τ) (θ τ) +
          breakForm xMax β Γ (u_h τ) (u τ - u_h τ) (θ τ)) -
          (aggForm xMax Γ (u τ - u_h τ) (u τ) (θ τ) +
            aggForm xMax Γ (u_h τ) (u τ - u_h τ) (θ τ)) := by
      have hb := breakForm_diag_sub_diag hβ hΓ (u τ) (u_h τ) (θ τ)
      have ha := aggForm_diag_sub_diag hΓ (u τ) (u_h τ) (θ τ)
      dsimp only [rhs]; linarith
    have hUτ : ‖u τ‖ ≤ R_u := by
      dsimp only [u]; rw [(truncL2Equiv xMax).norm_map]; exact hBoundU τ hτ
    have hHτ : ‖u_h τ‖ ≤ R_h := hBoundH τ hτ
    have hRhsAbs : rhs τ ≤ M * ‖u τ - u_h τ‖ * ‖θ τ‖ := by
      rw [hSplit]
      refine (le_abs_self _).trans <| (abs_sub _ _).trans <|
        (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_breakForm_le hx_le hβ hΓ _ _ _)
          (abs_breakForm_le hx_le hβ hΓ _ _ _)))
          ((abs_add_le _ _).trans (add_le_add (abs_aggForm_le hx_le hΓ _ _ _)
            (abs_aggForm_le hx_le hΓ _ _ _)))).trans ?_
      have hFac : C₀ * b₀ * truncVol xMax ^ ((3 : ℝ) / 2) * ‖θ τ‖ * ‖u τ - u_h τ‖ * ‖u τ‖ +
            C₀ * b₀ * truncVol xMax ^ ((3 : ℝ) / 2) * ‖θ τ‖ * ‖u_h τ‖ * ‖u τ - u_h τ‖ +
            (C₀ * truncVol xMax ^ ((1 : ℝ) / 2) * ‖θ τ‖ * ‖u τ - u_h τ‖ * ‖u τ‖ +
              C₀ * truncVol xMax ^ ((1 : ℝ) / 2) * ‖θ τ‖ * ‖u_h τ‖ * ‖u τ - u_h τ‖) =
          K * (‖u τ‖ + ‖u_h τ‖) * ‖u τ - u_h τ‖ * ‖θ τ‖ := by
        dsimp only [K]; rw [stabilityConst_apply]; ring
      rw [hFac]
      refine mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add hUτ hHτ) hK)
          (norm_nonneg _)) (norm_nonneg _)
    have hSplitNorm : ‖u τ - u_h τ‖ ≤ ‖η τ‖ + ‖θ τ‖ := by
      rw [show u τ - u_h τ = η τ + θ τ by dsimp only [η, θ]; abel]
      exact norm_add_le _ _
    have hQuad : 2 * rhs τ ≤ 2 * M * ‖θ τ‖ ^ 2 + 2 * M * ‖η τ‖ * ‖θ τ‖ := by
      have h1 : 2 * rhs τ ≤ 2 * (M * (‖η τ‖ + ‖θ τ‖) * ‖θ τ‖) := by
        gcongr
        exact hRhsAbs.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hSplitNorm hM) (norm_nonneg (θ τ)))
      linarith
    have hYoung : 2 * M * ‖η τ‖ * ‖θ τ‖ ≤ M * ‖η τ‖ ^ 2 + M * ‖θ τ‖ ^ 2 := by
      have hsq : 0 ≤ M * (‖η τ‖ - ‖θ τ‖) ^ 2 := mul_nonneg hM (sq_nonneg _)
      linarith
    dsimp only [α]; linarith
  let g : ℝ → ℝ := fun τ ↦ Real.exp (-α * τ) * ‖θ τ‖ ^ 2
  let G' : ℝ → ℝ := fun τ ↦ Real.exp (-α * τ) * (2 * rhs τ - α * ‖θ τ‖ ^ 2)
  have hContG' : ContinuousOn G' (Icc 0 T_time) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
      ((continuousOn_const.mul hContRhs).sub
        (continuousOn_const.mul ((continuous_norm.comp_continuousOn hContTheta).pow 2)))
  have hDerG : ∀ τ ∈ Icc 0 T_time, HasDerivWithinAt g (G' τ) (Icc 0 T_time) τ := by
    intro τ hτ
    have hExp : HasDerivWithinAt (fun r' ↦ Real.exp (-α * r'))
        (-α * Real.exp (-α * τ)) (Icc 0 T_time) τ := by
      simpa [mul_comm] using (((hasDerivAt_id τ).const_mul (-α)).exp.hasDerivWithinAt)
    have hSq : HasDerivWithinAt (fun r' ↦ ‖θ r'‖ ^ 2) (2 * rhs τ) (Icc 0 T_time) τ := by
      have hd := (hDerTheta τ hτ).inner ℝ (hDerTheta τ hτ)
      have h1 := hd.congr (fun r' _ ↦ (real_inner_self_eq_norm_sq (θ r')).symm)
        (real_inner_self_eq_norm_sq (θ τ)).symm
      refine h1.congr_deriv ?_
      rw [show ⟪θ τ, θ' τ⟫_ℝ + ⟪θ' τ, θ τ⟫_ℝ = 2 * ⟪θ' τ, θ τ⟫_ℝ by
        rw [real_inner_comm (θ τ) (θ' τ)]; ring, hInnerEq τ hτ]
    refine (hExp.mul hSq).congr_deriv ?_
    dsimp only [G']; ring
  have hSubIcc : Icc 0 t ⊆ Icc 0 T_time := fun τ hτ ↦ ⟨hτ.1, hτ.2.trans ht.2⟩
  have hContG : ContinuousOn g (Icc 0 t) := fun τ hτ ↦
    ((hDerG τ (hSubIcc hτ)).continuousWithinAt).mono hSubIcc
  have hDerG_Ioo : ∀ τ ∈ Ioo 0 t, HasDerivAt g (G' τ) τ := fun τ hτ ↦
    (hDerG τ ⟨hτ.1.le, hτ.2.le.trans ht.2⟩).hasDerivAt
      (Icc_mem_nhds hτ.1 (hτ.2.trans_le ht.2))
  have hIntG' : IntervalIntegrable G' volume 0 t :=
    (hContG'.mono hSubIcc).intervalIntegrable_of_Icc ht0.le
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht0.le hContG hDerG_Ioo hIntG'
  have hg0 : g 0 = 0 := by simp [g, hTheta0]
  rw [hg0, sub_zero] at hFTC
  let B : ℝ → ℝ := fun τ ↦ M * C_proj ^ 2 * T.meshSize ^ (2 * (s + 1)) * ‖u_wkp τ‖ ^ 2
  have hIntB : IntervalIntegrable B volume 0 t :=
    (hIntU.mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le ht.1 ht.2))).const_mul _
  have hG'LeB : ∀ τ ∈ Icc 0 t, G' τ ≤ B τ := by
    intro τ hτ
    have hτT := hSubIcc hτ
    have hexp_le : Real.exp (-α * τ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hα, hτ.1])
    have h1 : G' τ ≤ Real.exp (-α * τ) * (M * ‖η τ‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (hRhsLe τ hτT) (Real.exp_pos _).le
    have h2 : Real.exp (-α * τ) * (M * ‖η τ‖ ^ 2) ≤ M * ‖η τ‖ ^ 2 :=
      mul_le_of_le_one_left (mul_nonneg hM (sq_nonneg _)) hexp_le
    have h3 : ‖η τ‖ ^ 2 ≤ (C_proj * T.meshSize ^ (s + 1) * ‖u_wkp τ‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hEtaBound τ) 2
    have h4 : (C_proj * T.meshSize ^ (s + 1) * ‖u_wkp τ‖) ^ 2 =
        C_proj ^ 2 * T.meshSize ^ (2 * (s + 1)) * ‖u_wkp τ‖ ^ 2 := by
      rw [mul_pow, mul_pow, ← pow_mul, mul_comm (s + 1) 2]
    refine h1.trans (h2.trans ?_)
    dsimp only [B]
    calc M * ‖η τ‖ ^ 2 ≤ M * (C_proj * T.meshSize ^ (s + 1) * ‖u_wkp τ‖) ^ 2 :=
          mul_le_mul_of_nonneg_left h3 hM
      _ = M * C_proj ^ 2 * T.meshSize ^ (2 * (s + 1)) * ‖u_wkp τ‖ ^ 2 := by rw [h4]; ring
  have hIntLe : (∫ τ in (0 : ℝ)..t, G' τ) ≤ ∫ τ in (0 : ℝ)..t, B τ :=
    intervalIntegral.integral_mono_on ht0.le hIntG' hIntB hG'LeB
  have hGLe :
      g t ≤ M * C_proj ^ 2 * T.meshSize ^ (2 * (s + 1)) * ∫ τ in (0 : ℝ)..t, ‖u_wkp τ‖ ^ 2 := by
    rw [← hFTC]
    exact hIntLe.trans_eq (intervalIntegral.integral_const_mul _ _)
  have hThetaSq : ‖θ t‖ ^ 2 ≤ Real.exp (α * T_time) * M * C_proj ^ 2 * T.meshSize ^ (2 * (s + 1)) *
      ∫ τ in (0 : ℝ)..t, ‖u_wkp τ‖ ^ 2 := by
    have hexp_pos : 0 < Real.exp (α * t) := Real.exp_pos _
    have hEq : ‖θ t‖ ^ 2 = Real.exp (α * t) * g t := by
      dsimp only [g]
      rw [← mul_assoc, ← Real.exp_add, show α * t + -α * t = 0 by ring, Real.exp_zero, one_mul]
    have hexp_mon : Real.exp (α * t) ≤ Real.exp (α * T_time) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hα)
    have hIntNonneg : 0 ≤ ∫ τ in (0 : ℝ)..t, ‖u_wkp τ‖ ^ 2 :=
      intervalIntegral.integral_nonneg ht0.le fun _ _ ↦ sq_nonneg _
    rw [hEq]
    calc Real.exp (α * t) * g t
        ≤ Real.exp (α * t) *
            (M * C_proj ^ 2 * T.meshSize ^ (2 * (s + 1)) * ∫ τ in (0 : ℝ)..t, ‖u_wkp τ‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hGLe hexp_pos.le
      _ ≤ Real.exp (α * T_time) *
            (M * C_proj ^ 2 * T.meshSize ^ (2 * (s + 1)) * ∫ τ in (0 : ℝ)..t, ‖u_wkp τ‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hexp_mon (by positivity)
      _ = Real.exp (α * T_time) * M * C_proj ^ 2 * T.meshSize ^ (2 * (s + 1)) *
            ∫ τ in (0 : ℝ)..t, ‖u_wkp τ‖ ^ 2 := by ring
  have hIntU_t : IntervalIntegrable (fun τ ↦ ‖u_wkp τ‖ ^ 2) volume 0 t :=
    hIntU.mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le ht.1 ht.2))
  have hIntUt_t : IntervalIntegrable (fun τ ↦ ‖u_t_wkp τ‖ ^ 2) volume 0 t :=
    hIntUt.mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le ht.1 ht.2))
  have hIntSumLe : (∫ τ in (0 : ℝ)..t, ‖u_wkp τ‖ ^ 2) ≤
      ∫ τ in (0 : ℝ)..t, (‖u_wkp τ‖ ^ 2 + ‖u_t_wkp τ‖ ^ 2) :=
    intervalIntegral.integral_mono_on ht0.le hIntU_t (hIntU_t.add hIntUt_t)
      fun τ _ ↦ le_add_of_nonneg_right (sq_nonneg _)
  have hThetaSq2 : ‖θ t‖ ^ 2 ≤
      (Real.sqrt (Real.exp (α * T_time) * M) * C_proj * T.meshSize ^ (s + 1)) ^ 2 *
        (∫ τ in (0 : ℝ)..t, (‖u_wkp τ‖ ^ 2 + ‖u_t_wkp τ‖ ^ 2)) := by
    have hCoef : (Real.sqrt (Real.exp (α * T_time) * M) * C_proj * T.meshSize ^ (s + 1)) ^ 2 =
        Real.exp (α * T_time) * M * C_proj ^ 2 * T.meshSize ^ (2 * (s + 1)) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm (s + 1) 2]
    rw [hCoef]
    exact hThetaSq.trans (mul_le_mul_of_nonneg_left hIntSumLe (by positivity))
  have hThetaNorm : ‖θ t‖ ≤
      Real.sqrt (Real.exp (α * T_time) * M) * C_proj * T.meshSize ^ (s + 1) *
        Real.sqrt (∫ τ in (0 : ℝ)..t, (‖u_wkp τ‖ ^ 2 + ‖u_t_wkp τ‖ ^ 2)) := by
    have hS := Real.sqrt_le_sqrt hThetaSq2
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (by positivity)] at hS
    exact hS
  have hC2 : Real.sqrt (Real.exp (α * T_time) * M) * C_proj ≤
      (1 + Real.sqrt (Real.exp (α * T_time) * M)) * C_proj :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hC_proj.le
  have hThetaT : ‖θ t‖ ≤ (1 + Real.sqrt (Real.exp (α * T_time) * M)) * C_proj *
      T.meshSize ^ (s + 1) *
        Real.sqrt (∫ τ in (0 : ℝ)..t, (‖u_wkp τ‖ ^ 2 + ‖u_t_wkp τ‖ ^ 2)) :=
    hThetaNorm.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC2 (pow_nonneg hMeshNonneg _)) (Real.sqrt_nonneg _))
  rw [hErrSplit]
  calc ‖η t + θ t‖ ≤ ‖η t‖ + ‖θ t‖ := norm_add_le _ _
    _ ≤ (1 + Real.sqrt (Real.exp (α * T_time) * M)) * C_proj * T.meshSize ^ (s + 1) *
          ‖u_wkp t‖ +
        (1 + Real.sqrt (Real.exp (α * T_time) * M)) * C_proj * T.meshSize ^ (s + 1) *
          Real.sqrt (∫ τ in (0 : ℝ)..t, (‖u_wkp τ‖ ^ 2 + ‖u_t_wkp τ‖ ^ 2)) :=
        add_le_add hEtaT hThetaT
    _ = (1 + Real.sqrt (Real.exp (α * T_time) * M)) * C_proj * T.meshSize ^ (s + 1) *
          (‖u_wkp t‖ +
            Real.sqrt (∫ τ in (0 : ℝ)..t, (‖u_wkp τ‖ ^ 2 + ‖u_t_wkp τ‖ ^ 2))) := by
        ring

/-- Top-degree specialization ($s = r$) of `semidiscrete_error_le_of_bound`. -/
theorem semidiscrete_error_top_degree_le_of_bound {d : ℕ} (hd : 0 < d) {xMax : Fin d → ℝ}
    (hx : ∀ i, 0 < xMax i) {β : Euc[d] → Euc[d] → Euc[d] → ℝ} {Γ : Euc[d] → Euc[d] → ℝ}
    {b₀ C₀ γ₁ γ₂ c_reg : ℝ} (hγ₁ : 0 < γ₁) (hγ₁₂ : γ₁ ≤ γ₂) (hcreg : 0 < c_reg)
    (r : ℕ) (hr : 1 ≤ r)
    (hβ : IsBoundedBreakageKernel xMax β b₀) (hΓ : IsBoundedCollisionKernel xMax Γ C₀)
    {T_time R_u R_h : ℝ} (hRu : 0 ≤ R_u) (hRh : 0 ≤ R_h) :
    ∃ C > 0, ∀ (T : FiniteElement.SimplicialTriangulation d (truncDomain xMax)),
      T.IsQuasiUniformShapeRegular γ₁ γ₂ c_reg →
      ∀ (u_wkp u_t_wkp : ℝ → TauCeti.Wkp volume (truncDomain xMax) 2 (r + 1))
        (u₀ : TruncL2 xMax) (u_h u_h_deriv : ℝ → TruncL2 xMax),
        IsWeakSolutionOn xMax β Γ (truncH10Submodule xMax)
          (fun t ↦ truncL2Equiv xMax (TauCeti.Wkp.value (r + 1) (u_wkp t)))
          (fun t ↦ truncL2Equiv xMax (TauCeti.Wkp.value (r + 1) (u_t_wkp t))) u₀ T_time →
        (∀ t ∈ Icc 0 T_time,
          HasDerivWithinAt (fun r' ↦ TauCeti.Wkp.value (r + 1) (u_wkp r'))
            (TauCeti.Wkp.value (r + 1) (u_t_wkp t)) (Icc 0 T_time) t) →
        (∀ t ∈ Icc 0 T_time, ‖TauCeti.Wkp.value (r + 1) (u_wkp t)‖ ≤ R_u) →
        IntervalIntegrable (fun t ↦ ‖u_wkp t‖ ^ 2) volume 0 T_time →
        IntervalIntegrable (fun t ↦ ‖u_t_wkp t‖ ^ 2) volume 0 T_time →
        IsSemidiscreteSolution xMax β Γ (truncLagrangeL2Submodule T r)
          u_h u_h_deriv u₀ T_time →
        (∀ t ∈ Icc 0 T_time, ‖u_h t‖ ≤ R_h) →
        ∀ t ∈ Icc 0 T_time,
          ‖truncL2Equiv xMax (TauCeti.Wkp.value (r + 1) (u_wkp t)) - u_h t‖ ≤
            C * T.meshSize ^ (r + 1) *
              (‖u_wkp t‖ +
                Real.sqrt (∫ s' in (0 : ℝ)..t, (‖u_wkp s'‖ ^ 2 + ‖u_t_wkp s'‖ ^ 2))) :=
  semidiscrete_error_le_of_bound hd hx hγ₁ hγ₁₂ hcreg r r hr le_rfl hβ hΓ hRu hRh

private lemma intervalIntegrable_norm_sq_of_memLp_top {E : Type*} [NormedAddCommGroup E]
    {T_time : ℝ} (hT : 0 ≤ T_time) {f : ℝ → E}
    (hf : MemLp f ⊤ (volume.restrict (Icc 0 T_time))) :
    IntervalIntegrable (fun t ↦ ‖f t‖ ^ 2) volume 0 T_time := by
  have : IsFiniteMeasure (volume.restrict (Icc 0 T_time)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  have h2 : MemLp f 2 (volume.restrict (Icc 0 T_time)) := hf.mono_exponent (by simp)
  have hInt : Integrable (fun t ↦ ‖f t‖ ^ 2) (volume.restrict (Icc 0 T_time)) :=
    h2.norm.integrable_sq
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
    (IntegrableOn.mono_set hInt Ioc_subset_Icc_self)

/-- Unconditional $h$-independent semidiscrete a priori $L^2(\mathcal{D})$ error estimate
(Theorem 3.3) on the Lemma 3.1 stability horizon $K T \|u_0\| < 1$. -/
theorem semidiscrete_error_le {d : ℕ} (hd : 0 < d) {xMax : Fin d → ℝ}
    (hx : ∀ i, 0 < xMax i) {β : Euc[d] → Euc[d] → Euc[d] → ℝ} {Γ : Euc[d] → Euc[d] → ℝ}
    {b₀ C₀ γ₁ γ₂ c_reg : ℝ} (hγ₁ : 0 < γ₁) (hγ₁₂ : γ₁ ≤ γ₂) (hcreg : 0 < c_reg)
    (r s : ℕ) (hr : 1 ≤ r) (hs : s ≤ r)
    (hβ : IsBoundedBreakageKernel xMax β b₀) (hΓ : IsBoundedCollisionKernel xMax Γ C₀)
    {T_time : ℝ} (hT : 0 ≤ T_time)
    {u_wkp u_t_wkp : ℝ → TauCeti.Wkp volume (truncDomain xMax) 2 (s + 1)}
    {u₀ : TruncL2 xMax}
    (hWeak : IsWeakSolutionOn xMax β Γ (truncH10Submodule xMax)
      (fun t ↦ truncL2Equiv xMax (TauCeti.Wkp.value (s + 1) (u_wkp t)))
      (fun t ↦ truncL2Equiv xMax (TauCeti.Wkp.value (s + 1) (u_t_wkp t))) u₀ T_time)
    (hDer : ∀ t ∈ Icc 0 T_time,
      HasDerivWithinAt (fun r' ↦ TauCeti.Wkp.value (s + 1) (u_wkp r'))
        (TauCeti.Wkp.value (s + 1) (u_t_wkp t)) (Icc 0 T_time) t)
    (hMemU : MemLp u_wkp ⊤ (volume.restrict (Icc 0 T_time)))
    (hMemUt : MemLp u_t_wkp ⊤ (volume.restrict (Icc 0 T_time)))
    (hHorizon : stabilityConst xMax C₀ b₀ * T_time * ‖u₀‖ < 1) :
    ∃ C > 0, ∀ (T : FiniteElement.SimplicialTriangulation d (truncDomain xMax)),
      T.IsQuasiUniformShapeRegular γ₁ γ₂ c_reg →
      ∀ (u_h u_h_deriv : ℝ → TruncL2 xMax),
        IsSemidiscreteSolution xMax β Γ (truncLagrangeL2Submodule T r)
          u_h u_h_deriv u₀ T_time →
        ∀ t ∈ Icc 0 T_time,
          ‖truncL2Equiv xMax (TauCeti.Wkp.value (s + 1) (u_wkp t)) - u_h t‖ ≤
            C * T.meshSize ^ (s + 1) *
              (‖u_wkp t‖ +
                Real.sqrt (∫ s' in (0 : ℝ)..t, (‖u_wkp s'‖ ^ 2 + ‖u_t_wkp s'‖ ^ 2))) := by
  have hx_le : ∀ i, 0 ≤ xMax i := fun i ↦ (hx i).le
  have hContU : ContinuousOn (fun t ↦ TauCeti.Wkp.value (s + 1) (u_wkp t)) (Icc 0 T_time) :=
    fun t ht ↦ (hDer t ht).continuousWithinAt
  obtain ⟨R_u₀, hRu₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hContU
  let R_u := max 0 R_u₀
  have hRu_nonneg : 0 ≤ R_u := le_max_left 0 R_u₀
  have hBoundU : ∀ t ∈ Icc 0 T_time, ‖TauCeti.Wkp.value (s + 1) (u_wkp t)‖ ≤ R_u := fun t ht ↦
    (hRu₀ t ht).trans (le_max_right 0 R_u₀)
  let K := stabilityConst xMax C₀ b₀
  have hK : 0 ≤ K :=
    stabilityConst_nonneg hx_le (isBoundedCollisionKernel_iff.mp hΓ).1
      (isBoundedBreakageKernel_iff.mp hβ).1
  have hDenPos : 0 < 1 - K * T_time * ‖u₀‖ := sub_pos.mpr hHorizon
  let R_h := ‖u₀‖ / (1 - K * T_time * ‖u₀‖)
  have hRh_nonneg : 0 ≤ R_h := div_nonneg (norm_nonneg _) hDenPos.le
  obtain ⟨C, hC, hBound⟩ := semidiscrete_error_le_of_bound hd hx hγ₁ hγ₁₂ hcreg r s hr hs
    hβ hΓ hRu_nonneg hRh_nonneg
  have hIntU := intervalIntegrable_norm_sq_of_memLp_top hT hMemU
  have hIntUt := intervalIntegrable_norm_sq_of_memLp_top hT hMemUt
  refine ⟨C, hC, fun T hReg u_h u_h_deriv hSemi t ht ↦ ?_⟩
  have hBoundH : ∀ τ ∈ Icc 0 T_time, ‖u_h τ‖ ≤ R_h := by
    intro τ hτ
    have huh0 : ‖u_h 0‖ ≤ ‖u₀‖ := by
      have h0 := (isSemidiscreteSolution_iff.mp hSemi).2.2.1
      rw [h0]
      exact (truncLagrangeL2Submodule T r).norm_starProjection_apply_le u₀
    have hKτ : K * τ * ‖u_h 0‖ < 1 := by
      calc K * τ * ‖u_h 0‖ ≤ K * T_time * ‖u₀‖ :=
            mul_le_mul (mul_le_mul_of_nonneg_left hτ.2 hK) huh0 (norm_nonneg _)
              (mul_nonneg hK hT)
        _ < 1 := hHorizon
    have hStab := semidiscrete_stability_le hx_le hβ hΓ hSemi hτ hKτ
    have hDenτ : 1 - K * T_time * ‖u₀‖ ≤ 1 - K * τ * ‖u_h 0‖ := by
      have h1 : K * τ * ‖u_h 0‖ ≤ K * T_time * ‖u₀‖ :=
        mul_le_mul (mul_le_mul_of_nonneg_left hτ.2 hK) huh0 (norm_nonneg _) (mul_nonneg hK hT)
      linarith
    exact hStab.trans ((div_le_div_of_nonneg_left (norm_nonneg _) hDenPos hDenτ).trans
      (div_le_div_of_nonneg_right huh0 hDenPos.le))
  exact hBound T hReg u_wkp u_t_wkp u₀ u_h u_h_deriv hWeak hDer hBoundU hIntU hIntUt
    hSemi hBoundH t ht

/-- Top-degree specialization ($s = r$) of `semidiscrete_error_le`. -/
theorem semidiscrete_error_top_degree_le {d : ℕ} (hd : 0 < d) {xMax : Fin d → ℝ}
    (hx : ∀ i, 0 < xMax i) {β : Euc[d] → Euc[d] → Euc[d] → ℝ} {Γ : Euc[d] → Euc[d] → ℝ}
    {b₀ C₀ γ₁ γ₂ c_reg : ℝ} (hγ₁ : 0 < γ₁) (hγ₁₂ : γ₁ ≤ γ₂) (hcreg : 0 < c_reg)
    (r : ℕ) (hr : 1 ≤ r)
    (hβ : IsBoundedBreakageKernel xMax β b₀) (hΓ : IsBoundedCollisionKernel xMax Γ C₀)
    {T_time : ℝ} (hT : 0 ≤ T_time)
    {u_wkp u_t_wkp : ℝ → TauCeti.Wkp volume (truncDomain xMax) 2 (r + 1)}
    {u₀ : TruncL2 xMax}
    (hWeak : IsWeakSolutionOn xMax β Γ (truncH10Submodule xMax)
      (fun t ↦ truncL2Equiv xMax (TauCeti.Wkp.value (r + 1) (u_wkp t)))
      (fun t ↦ truncL2Equiv xMax (TauCeti.Wkp.value (r + 1) (u_t_wkp t))) u₀ T_time)
    (hDer : ∀ t ∈ Icc 0 T_time,
      HasDerivWithinAt (fun r' ↦ TauCeti.Wkp.value (r + 1) (u_wkp r'))
        (TauCeti.Wkp.value (r + 1) (u_t_wkp t)) (Icc 0 T_time) t)
    (hMemU : MemLp u_wkp ⊤ (volume.restrict (Icc 0 T_time)))
    (hMemUt : MemLp u_t_wkp ⊤ (volume.restrict (Icc 0 T_time)))
    (hHorizon : stabilityConst xMax C₀ b₀ * T_time * ‖u₀‖ < 1) :
    ∃ C > 0, ∀ (T : FiniteElement.SimplicialTriangulation d (truncDomain xMax)),
      T.IsQuasiUniformShapeRegular γ₁ γ₂ c_reg →
      ∀ (u_h u_h_deriv : ℝ → TruncL2 xMax),
        IsSemidiscreteSolution xMax β Γ (truncLagrangeL2Submodule T r)
          u_h u_h_deriv u₀ T_time →
        ∀ t ∈ Icc 0 T_time,
          ‖truncL2Equiv xMax (TauCeti.Wkp.value (r + 1) (u_wkp t)) - u_h t‖ ≤
            C * T.meshSize ^ (r + 1) *
              (‖u_wkp t‖ +
                Real.sqrt (∫ s' in (0 : ℝ)..t, (‖u_wkp s'‖ ^ 2 + ‖u_t_wkp s'‖ ^ 2))) :=
  semidiscrete_error_le hd hx hγ₁ hγ₁₂ hcreg r r hr le_rfl hβ hΓ hT hWeak hDer
    hMemU hMemUt hHorizon

end SemidiscreteErrorEstimates

end

end Papers.arxiv_2604_10613
