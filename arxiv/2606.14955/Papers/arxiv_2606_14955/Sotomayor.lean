module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julie C. Blackwood, Katerina Nik, Simon
   Nik, "Dynamics of Coral-Macroalgae Interactions under Crowding", arXiv:2606.14955,
   https://arxiv.org/abs/2606.14955. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import Papers.arxiv_2606_14955.Boundary

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Bilinear
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Sotomayor Planar Bifurcation Criteria and Regularity Helpers

This module provides the planar Sotomayor predicates and higher-order calculus helpers used in
Section 5 and Appendix A of Blackwood, Nik, and Nik
(`arXiv:2606.14955`):

- `IsSimpleZeroEigenpair2x2`, `spatialJacobian2x2`, `IsSotomayorTranscritical`,
  and `IsSotomayorSaddleNode` (Eqs. (5.1)--(5.3)).
- Directional second-derivative (`second_fderiv_prod_apply`), mixed parametric derivative
  (`fderiv_deriv_param_apply`), and `Cⁿ` / `C²` regularity helpers
  (`contDiffAt_planarField_of_pos_order`, `contDiffAt_planarField_of_nat_order`,
  `contDiffAt_planarField_of_pos`, `contDiffAt_planarField_of_nat`).
-/

public section

open Filter Matrix Set Topology
open scoped ContDiff

namespace Papers.arxiv_2606_14955

noncomputable section

/-- A `2 × 2` real matrix `J` has a simple zero eigenvalue with right null eigenvector `U` and
left null eigenvector `W` (`J U = 0`, `Wᵀ J = 0`, `Wᵀ U ≠ 0`, `det J = 0`, `tr J ≠ 0`). -/
@[expose]
def IsSimpleZeroEigenpair2x2 (J : Matrix (Fin 2) (Fin 2) ℝ) (U W : Fin 2 → ℝ) : Prop :=
  J.mulVec U = 0 ∧ Matrix.vecMul W J = 0 ∧ dotProduct W U ≠ 0 ∧ J.det = 0 ∧ J.trace ≠ 0

theorem isSimpleZeroEigenpair2x2_def (J : Matrix (Fin 2) (Fin 2) ℝ) (U W : Fin 2 → ℝ) :
    IsSimpleZeroEigenpair2x2 J U W =
      (J.mulVec U = 0 ∧ Matrix.vecMul W J = 0 ∧ dotProduct W U ≠ 0 ∧ J.det = 0 ∧ J.trace ≠ 0) :=
  rfl

theorem isSimpleZeroEigenpair2x2_iff {J : Matrix (Fin 2) (Fin 2) ℝ} {U W : Fin 2 → ℝ} :
    IsSimpleZeroEigenpair2x2 J U W ↔
      J.mulVec U = 0 ∧ Matrix.vecMul W J = 0 ∧ dotProduct W U ≠ 0 ∧ J.det = 0 ∧ J.trace ≠ 0 :=
  Iff.rfl

/-- Spatial `2 × 2` Jacobian matrix of `F g₀` at `X₀` extracted from `fderiv ℝ (F g₀) X₀`. -/
@[expose]
def spatialJacobian2x2 (F : ℝ → ℝ × ℝ → ℝ × ℝ) (g₀ : ℝ) (X₀ : ℝ × ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  !![(fderiv ℝ (F g₀) X₀ (1, 0)).1, (fderiv ℝ (F g₀) X₀ (0, 1)).1;
     (fderiv ℝ (F g₀) X₀ (1, 0)).2, (fderiv ℝ (F g₀) X₀ (0, 1)).2]

theorem spatialJacobian2x2_def (F : ℝ → ℝ × ℝ → ℝ × ℝ) (g₀ : ℝ) (X₀ : ℝ × ℝ) :
    spatialJacobian2x2 F g₀ X₀ =
      !![(fderiv ℝ (F g₀) X₀ (1, 0)).1, (fderiv ℝ (F g₀) X₀ (0, 1)).1;
         (fderiv ℝ (F g₀) X₀ (1, 0)).2, (fderiv ℝ (F g₀) X₀ (0, 1)).2] :=
  rfl

theorem spatialJacobian2x2_eq_of_hasFDerivAt {F : ℝ → ℝ × ℝ → ℝ × ℝ} {g₀ : ℝ}
    {X₀ : ℝ × ℝ} {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hf : HasFDerivAt (F g₀) (ODE.prodMatrixCLM M) X₀) :
    spatialJacobian2x2 F g₀ X₀ = M := by
  rw [spatialJacobian2x2_def, hf.fderiv]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ODE.prodMatrixCLM_apply]

/-- Sotomayor's planar transcritical bifurcation conditions (Eq. (5.2)) for `ẋ = F(X, g)` at
`(X₀, g₀)` with right and left null eigenvectors `U, W` of `D_X F(X₀, g₀)`. -/
@[expose]
def IsSotomayorTranscritical (F : ℝ → ℝ × ℝ → ℝ × ℝ) (g₀ : ℝ) (X₀ : ℝ × ℝ)
    (U W : Fin 2 → ℝ) : Prop :=
  ContDiffAt ℝ 2 (Function.uncurry F) (g₀, X₀) ∧
    F g₀ X₀ = 0 ∧
    IsSimpleZeroEigenpair2x2 (spatialJacobian2x2 F g₀ X₀) U W ∧
    W 0 * (deriv (fun g' ↦ F g' X₀) g₀).1 + W 1 * (deriv (fun g' ↦ F g' X₀) g₀).2 = 0 ∧
    W 0 * (fderiv ℝ (fun x ↦ deriv (fun g' ↦ F g' x) g₀) X₀ (U 0, U 1)).1 +
      W 1 * (fderiv ℝ (fun x ↦ deriv (fun g' ↦ F g' x) g₀) X₀ (U 0, U 1)).2 ≠ 0 ∧
    W 0 * (fderiv ℝ (fderiv ℝ (F g₀)) X₀ (U 0, U 1) (U 0, U 1)).1 +
      W 1 * (fderiv ℝ (fderiv ℝ (F g₀)) X₀ (U 0, U 1) (U 0, U 1)).2 ≠ 0

theorem isSotomayorTranscritical_def (F : ℝ → ℝ × ℝ → ℝ × ℝ) (g₀ : ℝ) (X₀ : ℝ × ℝ)
    (U W : Fin 2 → ℝ) :
    IsSotomayorTranscritical F g₀ X₀ U W =
      (ContDiffAt ℝ 2 (Function.uncurry F) (g₀, X₀) ∧
        F g₀ X₀ = 0 ∧
        IsSimpleZeroEigenpair2x2 (spatialJacobian2x2 F g₀ X₀) U W ∧
        W 0 * (deriv (fun g' ↦ F g' X₀) g₀).1 + W 1 * (deriv (fun g' ↦ F g' X₀) g₀).2 = 0 ∧
        W 0 * (fderiv ℝ (fun x ↦ deriv (fun g' ↦ F g' x) g₀) X₀ (U 0, U 1)).1 +
          W 1 * (fderiv ℝ (fun x ↦ deriv (fun g' ↦ F g' x) g₀) X₀ (U 0, U 1)).2 ≠ 0 ∧
        W 0 * (fderiv ℝ (fderiv ℝ (F g₀)) X₀ (U 0, U 1) (U 0, U 1)).1 +
          W 1 * (fderiv ℝ (fderiv ℝ (F g₀)) X₀ (U 0, U 1) (U 0, U 1)).2 ≠ 0) :=
  rfl

theorem isSotomayorTranscritical_iff {F : ℝ → ℝ × ℝ → ℝ × ℝ} {g₀ : ℝ} {X₀ : ℝ × ℝ}
    {U W : Fin 2 → ℝ} :
    IsSotomayorTranscritical F g₀ X₀ U W ↔
      ContDiffAt ℝ 2 (Function.uncurry F) (g₀, X₀) ∧
        F g₀ X₀ = 0 ∧
        IsSimpleZeroEigenpair2x2 (spatialJacobian2x2 F g₀ X₀) U W ∧
        W 0 * (deriv (fun g' ↦ F g' X₀) g₀).1 + W 1 * (deriv (fun g' ↦ F g' X₀) g₀).2 = 0 ∧
        W 0 * (fderiv ℝ (fun x ↦ deriv (fun g' ↦ F g' x) g₀) X₀ (U 0, U 1)).1 +
          W 1 * (fderiv ℝ (fun x ↦ deriv (fun g' ↦ F g' x) g₀) X₀ (U 0, U 1)).2 ≠ 0 ∧
        W 0 * (fderiv ℝ (fderiv ℝ (F g₀)) X₀ (U 0, U 1) (U 0, U 1)).1 +
          W 1 * (fderiv ℝ (fderiv ℝ (F g₀)) X₀ (U 0, U 1) (U 0, U 1)).2 ≠ 0 :=
  Iff.rfl

/-- Sotomayor's planar saddle-node bifurcation conditions (Eq. (5.3)) for `ẋ = F(X, g)` at
`(X₀, g₀)` with right and left null eigenvectors `U, W` of `D_X F(X₀, g₀)`. -/
@[expose]
def IsSotomayorSaddleNode (F : ℝ → ℝ × ℝ → ℝ × ℝ) (g₀ : ℝ) (X₀ : ℝ × ℝ)
    (U W : Fin 2 → ℝ) : Prop :=
  ContDiffAt ℝ 2 (Function.uncurry F) (g₀, X₀) ∧
    F g₀ X₀ = 0 ∧
    IsSimpleZeroEigenpair2x2 (spatialJacobian2x2 F g₀ X₀) U W ∧
    W 0 * (deriv (fun g' ↦ F g' X₀) g₀).1 + W 1 * (deriv (fun g' ↦ F g' X₀) g₀).2 ≠ 0 ∧
    W 0 * (fderiv ℝ (fderiv ℝ (F g₀)) X₀ (U 0, U 1) (U 0, U 1)).1 +
      W 1 * (fderiv ℝ (fderiv ℝ (F g₀)) X₀ (U 0, U 1) (U 0, U 1)).2 ≠ 0

theorem isSotomayorSaddleNode_def (F : ℝ → ℝ × ℝ → ℝ × ℝ) (g₀ : ℝ) (X₀ : ℝ × ℝ)
    (U W : Fin 2 → ℝ) :
    IsSotomayorSaddleNode F g₀ X₀ U W =
      (ContDiffAt ℝ 2 (Function.uncurry F) (g₀, X₀) ∧
        F g₀ X₀ = 0 ∧
        IsSimpleZeroEigenpair2x2 (spatialJacobian2x2 F g₀ X₀) U W ∧
        W 0 * (deriv (fun g' ↦ F g' X₀) g₀).1 + W 1 * (deriv (fun g' ↦ F g' X₀) g₀).2 ≠ 0 ∧
        W 0 * (fderiv ℝ (fderiv ℝ (F g₀)) X₀ (U 0, U 1) (U 0, U 1)).1 +
          W 1 * (fderiv ℝ (fderiv ℝ (F g₀)) X₀ (U 0, U 1) (U 0, U 1)).2 ≠ 0) :=
  rfl

theorem isSotomayorSaddleNode_iff {F : ℝ → ℝ × ℝ → ℝ × ℝ} {g₀ : ℝ} {X₀ : ℝ × ℝ}
    {U W : Fin 2 → ℝ} :
    IsSotomayorSaddleNode F g₀ X₀ U W ↔
      ContDiffAt ℝ 2 (Function.uncurry F) (g₀, X₀) ∧
        F g₀ X₀ = 0 ∧
        IsSimpleZeroEigenpair2x2 (spatialJacobian2x2 F g₀ X₀) U W ∧
        W 0 * (deriv (fun g' ↦ F g' X₀) g₀).1 + W 1 * (deriv (fun g' ↦ F g' X₀) g₀).2 ≠ 0 ∧
        W 0 * (fderiv ℝ (fderiv ℝ (F g₀)) X₀ (U 0, U 1) (U 0, U 1)).1 +
          W 1 * (fderiv ℝ (fderiv ℝ (F g₀)) X₀ (U 0, U 1) (U 0, U 1)).2 ≠ 0 :=
  Iff.rfl

theorem second_fderiv_prod_apply {f : ℝ × ℝ → ℝ × ℝ} {x₀ u : ℝ × ℝ}
    {g₁ g₂ : ℝ × ℝ → ℝ} {d₁ d₂ : ℝ}
    (hf_c2 : ContDiffAt ℝ 2 f x₀)
    (hf_eq : ∀ᶠ x in 𝓝 x₀, fderiv ℝ f x u = (g₁ x, g₂ x))
    (hg₁ : HasDerivAt (fun t : ℝ ↦ g₁ (x₀ + t • u)) d₁ 0)
    (hg₂ : HasDerivAt (fun t : ℝ ↦ g₂ (x₀ + t • u)) d₂ 0) :
    fderiv ℝ (fderiv ℝ f) x₀ u u = (d₁, d₂) := by
  have hdiff : DifferentiableAt ℝ (fderiv ℝ f) x₀ :=
    (hf_c2.fderiv_right le_rfl).differentiableAt one_ne_zero
  have hφ : HasFDerivAt (fun x ↦ fderiv ℝ f x u)
      ((ContinuousLinearMap.apply ℝ (ℝ × ℝ) u).comp (fderiv ℝ (fderiv ℝ f) x₀))
      (x₀ + (0 : ℝ) • u) := by
    rw [zero_smul, add_zero]
    exact (ContinuousLinearMap.apply ℝ (ℝ × ℝ) u).hasFDerivAt.comp x₀ hdiff.hasFDerivAt
  have hγ : HasDerivAt (fun t : ℝ ↦ x₀ + t • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x₀
  have hcomp : HasDerivAt (fun t : ℝ ↦ fderiv ℝ f (x₀ + t • u) u)
      (fderiv ℝ (fderiv ℝ f) x₀ u u) 0 := by
    simpa [Function.comp_def] using hφ.comp_hasDerivAt (0 : ℝ) hγ
  have h1 : (fun t : ℝ ↦ fderiv ℝ f (x₀ + t • u) u) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ (g₁ (x₀ + t • u), g₂ (x₀ + t • u)) := by
    have hcont : Continuous (fun t : ℝ ↦ x₀ + t • u) :=
      continuous_const.add (continuous_id.smul continuous_const)
    exact (hcont.continuousAt.tendsto.eventually (by simpa using hf_eq)).mono fun _ ht ↦ ht
  exact hcomp.unique ((HasDerivAt.prodMk hg₁ hg₂).congr_of_eventuallyEq h1)

theorem fderiv_deriv_param_apply {F : ℝ → ℝ × ℝ → ℝ × ℝ} {g₀ : ℝ} {X₀ u : ℝ × ℝ}
    {p₁ p₂ : ℝ × ℝ → ℝ} {L₁ L₂ : ℝ × ℝ →L[ℝ] ℝ}
    (hFg : ∀ᶠ x in 𝓝 X₀, HasDerivAt (fun g' ↦ F g' x) (p₁ x, p₂ x) g₀)
    (hp₁ : HasFDerivAt p₁ L₁ X₀) (hp₂ : HasFDerivAt p₂ L₂ X₀) :
    fderiv ℝ (fun x ↦ deriv (fun g' ↦ F g' x) g₀) X₀ u = (L₁ u, L₂ u) := by
  have hev : (fun x ↦ deriv (fun g' ↦ F g' x) g₀) =ᶠ[𝓝 X₀] fun x ↦ (p₁ x, p₂ x) :=
    hFg.mono fun _ hx ↦ hx.deriv
  rw [hev.fderiv_eq, (hp₁.prodMk hp₂).fderiv]
  rfl

/-- `Cⁿ` regularity of `planarField p` at any `(x, y)` with `y ≠ 0` and `y ≠ 1`. -/
theorem contDiffAt_planarField_of_pos_order (n : ℕ) (p : ModelParams) {x y : ℝ}
    (hy0 : y ≠ 0) (hy1 : y ≠ 1) :
    ContDiffAt ℝ n (planarField p) (x, y) := by
  have h1y : 1 - y ≠ 0 := sub_ne_zero.mpr hy1.symm
  have hF : ContDiffAt ℝ n (fun q : ℝ × ℝ ↦ macroFactor p q.1 q.2) (x, y) := by
    have hlin : ContDiff ℝ n (fun q : ℝ × ℝ ↦ p.γ * (1 - q.1) - p.n + (p.a - p.γ) * q.2) :=
      ((contDiff_const.mul (contDiff_const.sub contDiff_fst)).sub contDiff_const).add
        (contDiff_const.mul contDiff_snd)
    have hfrac : ContDiffAt ℝ n (fun q : ℝ × ℝ ↦ p.g / (1 - q.2)) (x, y) :=
      contDiffAt_const.div (contDiff_const.sub contDiff_snd).contDiffAt h1y
    exact hlin.contDiffAt.sub hfrac
  have hrpow : ContDiffAt ℝ n (fun q : ℝ × ℝ ↦ q.2 ^ p.δ) (x, y) :=
    (Real.contDiffAt_rpow_const (Or.inl hy0)).comp (x, y) contDiff_snd.contDiffAt
  have hG : ContDiffAt ℝ n (fun q : ℝ × ℝ ↦ coralFactor p q.1 q.2) (x, y) := by
    have hlin : ContDiff ℝ n (fun q : ℝ × ℝ ↦ p.b - p.m₀ - (p.a + p.b) * q.1 - p.b * q.2) :=
      ((contDiff_const.sub (contDiff_const.mul contDiff_fst)).sub
        (contDiff_const.mul contDiff_snd))
    exact hlin.contDiffAt.sub (contDiffAt_const.mul hrpow)
  exact (contDiff_fst.contDiffAt.mul hF).prodMk (contDiff_snd.contDiffAt.mul hG)

/-- `Cⁿ` regularity of `planarField p` at any `(x, y)` with `y ≠ 1` when `δ = k ∈ ℕ`. -/
theorem contDiffAt_planarField_of_nat_order (n : ℕ) (p : ModelParams) {k : ℕ}
    (hδ : p.δ = (k : ℝ)) {x y : ℝ} (hy1 : y ≠ 1) :
    ContDiffAt ℝ n (planarField p) (x, y) := by
  have h1y : 1 - y ≠ 0 := sub_ne_zero.mpr hy1.symm
  have hF : ContDiffAt ℝ n (fun q : ℝ × ℝ ↦ macroFactor p q.1 q.2) (x, y) := by
    have hlin : ContDiff ℝ n (fun q : ℝ × ℝ ↦ p.γ * (1 - q.1) - p.n + (p.a - p.γ) * q.2) :=
      ((contDiff_const.mul (contDiff_const.sub contDiff_fst)).sub contDiff_const).add
        (contDiff_const.mul contDiff_snd)
    have hfrac : ContDiffAt ℝ n (fun q : ℝ × ℝ ↦ p.g / (1 - q.2)) (x, y) :=
      contDiffAt_const.div (contDiff_const.sub contDiff_snd).contDiffAt h1y
    exact hlin.contDiffAt.sub hfrac
  have hG_eq : (fun q : ℝ × ℝ ↦ coralFactor p q.1 q.2) =
      fun q : ℝ × ℝ ↦ p.b - p.m₀ - (p.a + p.b) * q.1 - p.b * q.2 - p.d * q.2 ^ k := by
    ext q
    simp only [coralFactor_apply, hδ, Real.rpow_natCast]
  have hG : ContDiff ℝ n (fun q : ℝ × ℝ ↦ coralFactor p q.1 q.2) := by
    rw [hG_eq]
    exact ((contDiff_const.sub (contDiff_const.mul contDiff_fst)).sub
      (contDiff_const.mul contDiff_snd)).sub (contDiff_const.mul (contDiff_snd.pow k))
  exact (contDiff_fst.contDiffAt.mul hF).prodMk (contDiff_snd.contDiffAt.mul hG.contDiffAt)

theorem contDiffAt_planarField_of_pos (p : ModelParams) {x y : ℝ}
    (hy0 : y ≠ 0) (hy1 : y ≠ 1) :
    ContDiffAt ℝ 2 (planarField p) (x, y) :=
  contDiffAt_planarField_of_pos_order 2 p hy0 hy1

theorem contDiffAt_planarField_of_nat (p : ModelParams) {k : ℕ} (hδ : p.δ = (k : ℝ))
    {x y : ℝ} (hy1 : y ≠ 1) :
    ContDiffAt ℝ 2 (planarField p) (x, y) :=
  contDiffAt_planarField_of_nat_order 2 p hδ hy1

/-- Joint `Cⁿ` regularity of `(g', X) ↦ planarField (p.withGrazing g') X` at any `(g₀, (x, y))`
with `y ≠ 0` and `y ≠ 1`. -/
theorem contDiffAt_uncurry_planarField_of_pos_order (n : ℕ) (p : ModelParams) {g₀ x y : ℝ}
    (hy0 : y ≠ 0) (hy1 : y ≠ 1) :
    ContDiffAt ℝ n (Function.uncurry fun g' X ↦ planarField (p.withGrazing g') X)
      (g₀, (x, y)) := by
  have h1y : 1 - y ≠ 0 := sub_ne_zero.mpr hy1.symm
  have hF : ContDiffAt ℝ n
      (fun q : ℝ × ℝ × ℝ ↦ macroFactor (p.withGrazing q.1) q.2.1 q.2.2) (g₀, (x, y)) := by
    have hlin : ContDiff ℝ n
        (fun q : ℝ × ℝ × ℝ ↦ p.γ * (1 - q.2.1) - p.n + (p.a - p.γ) * q.2.2) :=
      ((contDiff_const.mul (contDiff_const.sub (contDiff_fst.comp contDiff_snd))).sub
        contDiff_const).add (contDiff_const.mul (contDiff_snd.comp contDiff_snd))
    have hfrac : ContDiffAt ℝ n (fun q : ℝ × ℝ × ℝ ↦ q.1 / (1 - q.2.2)) (g₀, (x, y)) :=
      contDiff_fst.contDiffAt.div
        (contDiff_const.sub (contDiff_snd.comp contDiff_snd)).contDiffAt h1y
    exact hlin.contDiffAt.sub hfrac
  have hrpow : ContDiffAt ℝ n (fun q : ℝ × ℝ × ℝ ↦ q.2.2 ^ p.δ) (g₀, (x, y)) :=
    (Real.contDiffAt_rpow_const (Or.inl hy0)).comp (g₀, (x, y))
      (contDiff_snd.comp contDiff_snd).contDiffAt
  have hG : ContDiffAt ℝ n
      (fun q : ℝ × ℝ × ℝ ↦ coralFactor (p.withGrazing q.1) q.2.1 q.2.2) (g₀, (x, y)) := by
    have hlin : ContDiff ℝ n
        (fun q : ℝ × ℝ × ℝ ↦ p.b - p.m₀ - (p.a + p.b) * q.2.1 - p.b * q.2.2) :=
      ((contDiff_const.sub (contDiff_const.mul (contDiff_fst.comp contDiff_snd))).sub
        (contDiff_const.mul (contDiff_snd.comp contDiff_snd)))
    exact hlin.contDiffAt.sub (contDiffAt_const.mul hrpow)
  exact ((contDiff_fst.comp contDiff_snd).contDiffAt.mul hF).prodMk
    ((contDiff_snd.comp contDiff_snd).contDiffAt.mul hG)

/-- Joint `Cⁿ` regularity of `(g', X) ↦ planarField (p.withGrazing g') X` at any `(g₀, (x, y))`
with `y ≠ 1` when `δ = k ∈ ℕ`. -/
theorem contDiffAt_uncurry_planarField_of_nat_order (n : ℕ) (p : ModelParams) {k : ℕ}
    (hδ : p.δ = (k : ℝ)) {g₀ x y : ℝ} (hy1 : y ≠ 1) :
    ContDiffAt ℝ n (Function.uncurry fun g' X ↦ planarField (p.withGrazing g') X)
      (g₀, (x, y)) := by
  have h1y : 1 - y ≠ 0 := sub_ne_zero.mpr hy1.symm
  have hF : ContDiffAt ℝ n
      (fun q : ℝ × ℝ × ℝ ↦ macroFactor (p.withGrazing q.1) q.2.1 q.2.2) (g₀, (x, y)) := by
    have hlin : ContDiff ℝ n
        (fun q : ℝ × ℝ × ℝ ↦ p.γ * (1 - q.2.1) - p.n + (p.a - p.γ) * q.2.2) :=
      ((contDiff_const.mul (contDiff_const.sub (contDiff_fst.comp contDiff_snd))).sub
        contDiff_const).add (contDiff_const.mul (contDiff_snd.comp contDiff_snd))
    have hfrac : ContDiffAt ℝ n (fun q : ℝ × ℝ × ℝ ↦ q.1 / (1 - q.2.2)) (g₀, (x, y)) :=
      contDiff_fst.contDiffAt.div
        (contDiff_const.sub (contDiff_snd.comp contDiff_snd)).contDiffAt h1y
    exact hlin.contDiffAt.sub hfrac
  have hG_eq :
      (fun q : ℝ × ℝ × ℝ ↦ coralFactor (p.withGrazing q.1) q.2.1 q.2.2) =
        fun q : ℝ × ℝ × ℝ ↦
          p.b - p.m₀ - (p.a + p.b) * q.2.1 - p.b * q.2.2 - p.d * q.2.2 ^ k := by
    ext q
    simp only [coralFactor_apply, hδ, Real.rpow_natCast, ModelParams.withGrazing_b,
      ModelParams.withGrazing_m₀, ModelParams.withGrazing_a, ModelParams.withGrazing_d,
      ModelParams.withGrazing_δ]
  have hG : ContDiff ℝ n
      (fun q : ℝ × ℝ × ℝ ↦ coralFactor (p.withGrazing q.1) q.2.1 q.2.2) := by
    rw [hG_eq]
    exact ((contDiff_const.sub (contDiff_const.mul (contDiff_fst.comp contDiff_snd))).sub
      (contDiff_const.mul (contDiff_snd.comp contDiff_snd))).sub
      (contDiff_const.mul ((contDiff_snd.comp contDiff_snd).pow k))
  exact ((contDiff_fst.comp contDiff_snd).contDiffAt.mul hF).prodMk
    ((contDiff_snd.comp contDiff_snd).contDiffAt.mul hG.contDiffAt)

theorem contDiffAt_uncurry_planarField_of_pos (p : ModelParams) {g₀ x y : ℝ}
    (hy0 : y ≠ 0) (hy1 : y ≠ 1) :
    ContDiffAt ℝ 2 (Function.uncurry fun g' X ↦ planarField (p.withGrazing g') X)
      (g₀, (x, y)) :=
  contDiffAt_uncurry_planarField_of_pos_order 2 p hy0 hy1

theorem contDiffAt_uncurry_planarField_of_nat (p : ModelParams) {k : ℕ} (hδ : p.δ = (k : ℝ))
    {g₀ x y : ℝ} (hy1 : y ≠ 1) :
    ContDiffAt ℝ 2 (Function.uncurry fun g' X ↦ planarField (p.withGrazing g') X)
      (g₀, (x, y)) :=
  contDiffAt_uncurry_planarField_of_nat_order 2 p hδ hy1

end

end Papers.arxiv_2606_14955
