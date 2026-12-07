module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Collin Wittenstein, Vincent Marks, Mario
   Ricchiuto, Hendrik Ranocha, "GPU-Accelerated Energy-Conserving Methods for the
   Two-Dimensional Hyperbolized Serre-Green-Naghdi Equations", arXiv:2601.02540 (v2),
   https://arxiv.org/abs/2601.02540. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Block
public import Papers.arxiv_2601_02540.Defs
public import Papers.arxiv_2601_02540.SBPOperators

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Conservation Analysis for Weakly Enforced Reflecting Boundary Conditions

Formalization of Section 4.2 of `arXiv:2601.02540v2` (`Hyp_SGN_2D__arXiv.tex:752-879`) under
standard Lean axioms:

1. **SAT matrix cancellation and diagonal lifted boundary operator identities**:
   invertibility of positive-definite mass matrices (`posDef_mul_inv`), cancellation
   $M (M^{-1} R^T B N_j R \boldsymbol{f}) = R^T B N_j R \boldsymbol{f}$ (`mulVec_reflectingSAT`),
   discrete product-rule integration by parts (`sbp_one_dotProduct_mulVec_deriv_mul`), and
   symmetry/associativity and necessity/sufficiency of diagonal lifted boundary matrices
   (`isDiag_one_dotProduct_mulVec_mul_comm`, `one_dotProduct_mulVec_mul_comm_iff_isDiag`).
2. **Conservation of mass and energy with reflecting SATs**
   (`Hyp_SGN_2D__arXiv.tex:782-879`, Theorem 4.3):
   shallow-water plus SAT (`reflectingSWPart`) and non-hydrostatic plus SAT (`reflectingNHSPart`)
   decompositions (`reflecting_energy_rate_decomp`), multidimensional conservation
   (`conservation_reflecting_hasDerivAt`, `conservation_reflecting`), and unconditional 2D
   Kronecker tensor-product conservation (`conservation_reflecting_tensor_hasDerivAt`,
   `conservation_reflecting_tensor`).
3. **Local existence of smooth reflecting semidiscrete trajectories**:
   Picard--Lindelöf existence (`exists_reflecting_sgn_trajectory`) and combined existence plus
   conservation (`exists_conserving_reflecting_sgn_trajectory`,
   `exists_conserving_reflecting_sgn_trajectory_tensor`) for $\boldsymbol{h}_0 > 0$.

## Main declarations

- `Papers.arxiv_2601_02540.posDef_mul_inv`, `Papers.arxiv_2601_02540.mulVec_reflectingSAT`,
  `Papers.arxiv_2601_02540.isDiag_one_dotProduct_mulVec_mul_comm`,
  `Papers.arxiv_2601_02540.one_dotProduct_mulVec_mul_comm_iff_isDiag`,
  `Papers.arxiv_2601_02540.sbp_one_dotProduct_mulVec_deriv_mul`
- `Papers.arxiv_2601_02540.reflectingSWPart`, `Papers.arxiv_2601_02540.reflectingNHSPart`,
  `Papers.arxiv_2601_02540.reflectingSWPart_eq_zero`,
  `Papers.arxiv_2601_02540.reflectingNHSPart_eq_zero`,
  `Papers.arxiv_2601_02540.reflecting_energy_rate_decomp`
- `Papers.arxiv_2601_02540.conservation_reflecting_hasDerivAt`,
  `Papers.arxiv_2601_02540.conservation_reflecting`,
  `Papers.arxiv_2601_02540.tensor_lifted_boundary_general`,
  `Papers.arxiv_2601_02540.conservation_reflecting_tensor_hasDerivAt`,
  `Papers.arxiv_2601_02540.conservation_reflecting_tensor`
- `Papers.arxiv_2601_02540.exists_reflecting_sgn_trajectory`,
  `Papers.arxiv_2601_02540.exists_conserving_reflecting_sgn_trajectory`,
  `Papers.arxiv_2601_02540.exists_conserving_reflecting_sgn_trajectory_tensor`

## Source correspondence

- `Hyp_SGN_2D__arXiv.tex:758-775` (Eq. (4.5)): `mulVec_reflectingSAT`,
  `exists_reflecting_sgn_trajectory`, `exists_conserving_reflecting_sgn_trajectory`,
  `exists_conserving_reflecting_sgn_trajectory_tensor`.
- `Hyp_SGN_2D__arXiv.tex:782-879` (Theorem 4.3):
  `reflectingSWPart`, `reflectingNHSPart`, `reflectingSWPart_eq_zero`,
  `reflectingNHSPart_eq_zero`, `reflecting_energy_rate_decomp`,
  `conservation_reflecting_hasDerivAt`, `conservation_reflecting`,
  `conservation_reflecting_tensor_hasDerivAt`, `conservation_reflecting_tensor`.

Note: In `arXiv:2601.02540v2`, Theorem 4.3 invokes general multidimensional SBP operators
(Definition 2.3) with diagonal $M$ and rewrites
$\mathbf{1}^T R^T B N_j R (\boldsymbol{h}\boldsymbol{u}_j)$ as
$\boldsymbol{h}^T (R^T B N_j R) \boldsymbol{u}_j$; this pairing identity holds for all
$\boldsymbol{h}, \boldsymbol{u}_j$ if and only if $R^T B N_x R, R^T B N_y R$ are diagonal
(`one_dotProduct_mulVec_mul_comm_iff_isDiag`; in particular, unconditionally for all 2D Kronecker
SBP operators built from Definition 2.2), whereas `Papers.arxiv_2601_02540.ReflectingCounterexample`
exhibits a 2D interior-interpolating SBP operator with nonzero mass and energy rates. See
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2601_02540

open Matrix MeasureTheory
open scoped Kronecker
open NumericalAnalysis.SummationByParts (boundaryMatrix boundaryRestriction sbpBoundaryOp)

/-! ### SAT Matrix Cancellation and Diagonal Boundary Operator Identities -/

/-- A positive-definite real matrix $M$ satisfies $M M^{-1} = I$ and $M^{-1} M = I$. -/
theorem posDef_mul_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) : M * M⁻¹ = 1 ∧ M⁻¹ * M = 1 := by
  have hdet : IsUnit M.det := isUnit_iff_ne_zero.mpr hM.det_pos.ne'
  exact ⟨Matrix.mul_nonsing_inv M hdet, Matrix.nonsing_inv_mul M hdet⟩

/-- Left-multiplying the reflecting SAT penalty by a positive-definite mass matrix $M$ recovers
the lifted boundary flux $R^T B N_j R \boldsymbol{f}$. -/
theorem mulVec_reflectingSAT {ι ιB : Type*} [Fintype ι] [DecidableEq ι] [Fintype ιB]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) (R : Matrix ιB ι ℝ) (B NJ : Matrix ιB ιB ℝ)
    (flux : ι → ℝ) :
    M *ᵥ reflectingSAT M R B NJ flux = (Rᵀ * B * NJ * R) *ᵥ flux := by
  rw [reflectingSAT_def, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
    (posDef_mul_inv hM).1, Matrix.one_mul]

private lemma isDiag_mulVec_apply {ι : Type*} [Fintype ι]
    {E : Matrix ι ι ℝ} (hE : E.IsDiag) (x : ι → ℝ) (i : ι) :
    (E *ᵥ x) i = E i i * x i := by
  classical
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single i (fun j _ hj ↦ by rw [hE hj.symm, zero_mul])
    (fun hi ↦ absurd (Finset.mem_univ i) hi)]

/-- Symmetry $\boldsymbol{a}^T E \boldsymbol{b} = \boldsymbol{b}^T E \boldsymbol{a}$ for diagonal
$E$. -/
theorem isDiag_dotProduct_mulVec_comm {ι : Type*} [Fintype ι]
    {E : Matrix ι ι ℝ} (hE : E.IsDiag) (a b : ι → ℝ) :
    a ⬝ᵥ (E *ᵥ b) = b ⬝ᵥ (E *ᵥ a) := by
  simp only [dotProduct, isDiag_mulVec_apply hE]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Trilinear associativity $\boldsymbol{a}^T E (\boldsymbol{b}\boldsymbol{c}) =
(\boldsymbol{a}\boldsymbol{b})^T E \boldsymbol{c} =
(\boldsymbol{a}\boldsymbol{c})^T E \boldsymbol{b}$ for diagonal $E$. -/
theorem isDiag_dotProduct_mulVec_mul {ι : Type*} [Fintype ι]
    {E : Matrix ι ι ℝ} (hE : E.IsDiag) (a b c : ι → ℝ) :
    a ⬝ᵥ (E *ᵥ (b * c)) = (a * b) ⬝ᵥ (E *ᵥ c) ∧
      (a * b) ⬝ᵥ (E *ᵥ c) = (a * c) ⬝ᵥ (E *ᵥ b) := by
  simp only [dotProduct, isDiag_mulVec_apply hE, Pi.mul_apply]
  exact ⟨Finset.sum_congr rfl fun _ _ ↦ by ring, Finset.sum_congr rfl fun _ _ ↦ by ring⟩

/-- Boundary-flux pairing $\mathbf{1}^T E (\boldsymbol{h}\boldsymbol{u}) =
\boldsymbol{u}^T E \boldsymbol{h}$ for diagonal $E$. -/
theorem isDiag_one_dotProduct_mulVec_mul_comm {ι : Type*} [Fintype ι]
    {E : Matrix ι ι ℝ} (hE : E.IsDiag) (h u : ι → ℝ) :
    (1 : ι → ℝ) ⬝ᵥ (E *ᵥ (h * u)) = u ⬝ᵥ (E *ᵥ h) := by
  simp only [dotProduct, isDiag_mulVec_apply hE, Pi.one_apply, Pi.mul_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Necessity and sufficiency of diagonality of $E$ for the universal boundary-flux pairing
$\mathbf{1}^T E (\boldsymbol{h}\boldsymbol{u}) = \boldsymbol{u}^T E \boldsymbol{h}$. -/
theorem one_dotProduct_mulVec_mul_comm_iff_isDiag {ι : Type*} [Fintype ι]
    (E : Matrix ι ι ℝ) :
    (∀ h u : ι → ℝ, (1 : ι → ℝ) ⬝ᵥ (E *ᵥ (h * u)) = u ⬝ᵥ (E *ᵥ h)) ↔ E.IsDiag := by
  refine ⟨fun hcomm i j hij ↦ ?_, fun hE h u ↦ isDiag_one_dotProduct_mulVec_mul_comm hE h u⟩
  classical
  let hj : ι → ℝ := fun k ↦ if k = j then 1 else 0
  let hi : ι → ℝ := fun k ↦ if k = i then 1 else 0
  have heq := hcomm hj hi
  have hmul : hj * hi = 0 := by
    ext k
    simp only [hj, hi, Pi.mul_apply, Pi.zero_apply]
    split_ifs with hkj hki
    · exact False.elim (hij (hki.symm.trans hkj))
    · ring
    · ring
    · ring
  rw [hmul, Matrix.mulVec_zero, dotProduct_zero] at heq
  have hrhs : hi ⬝ᵥ (E *ᵥ hj) = E i j := by
    simp [hi, hj, dotProduct, Matrix.mulVec]
  linarith

private lemma sbp_dotProduct_add {ι : Type*} [Fintype ι]
    {M D E : Matrix ι ι ℝ} (hM : M.IsDiag) (hSBP : M * D + Dᵀ * M = E) (a c : ι → ℝ) :
    a ⬝ᵥ (M *ᵥ (D *ᵥ c)) + c ⬝ᵥ (M *ᵥ (D *ᵥ a)) = a ⬝ᵥ (E *ᵥ c) := by
  have hsymm : c ⬝ᵥ (M *ᵥ (D *ᵥ a)) = a ⬝ᵥ (Dᵀ *ᵥ (M *ᵥ c)) := by
    rw [isDiag_dotProduct_mulVec_comm hM c (D *ᵥ a), ← Matrix.vecMul_transpose,
      ← Matrix.dotProduct_mulVec]
  rw [hsymm, ← dotProduct_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    ← Matrix.add_mulVec, hSBP]

/-- Discrete SBP product-rule quadrature identity
$\mathbf{1}^T M (\boldsymbol{a} D \boldsymbol{c} + \boldsymbol{c} D \boldsymbol{a}) =
\boldsymbol{a}^T E \boldsymbol{c}$ when $M$ is diagonal and $M D + D^T M = E$. -/
theorem sbp_one_dotProduct_mulVec_deriv_mul {ι : Type*} [Fintype ι]
    {M D E : Matrix ι ι ℝ} (hM : M.IsDiag) (hSBP : M * D + Dᵀ * M = E) (a c : ι → ℝ) :
    (1 : ι → ℝ) ⬝ᵥ (M *ᵥ (a * (D *ᵥ c) + c * (D *ᵥ a))) = a ⬝ᵥ (E *ᵥ c) := by
  rw [Matrix.mulVec_add, dotProduct_add]
  have h1 : ∀ x y : ι → ℝ, (1 : ι → ℝ) ⬝ᵥ (M *ᵥ (x * y)) = x ⬝ᵥ (M *ᵥ y) := fun x y ↦ by
    simp only [dotProduct, isDiag_mulVec_apply hM, Pi.one_apply, Pi.mul_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1 a (D *ᵥ c), h1 c (D *ᵥ a), sbp_dotProduct_add hM hSBP]

/-! ### Shallow-Water and Non-Hydrostatic Decomposition & Multidimensional Conservation -/

/-- Shallow-water plus reflecting-SAT contribution to $-\partial_t(\mathbf{1}^T M \boldsymbol{E})$
for the 2D hyperbolic Serre--Green--Naghdi semidiscretization. -/
noncomputable def reflectingSWPart {ι ιB : Type*} [Fintype ι] [DecidableEq ι] [Fintype ιB]
    (g : ℝ) (Dx Dy M : Matrix ι ι ℝ) (R : Matrix ιB ι ℝ) (B Nx Ny : Matrix ιB ιB ℝ)
    (b h u v : ι → ℝ) : ℝ :=
  (1 : ι → ℝ) ⬝ᵥ (M *ᵥ (
    (fun i ↦ (1 / 2 : ℝ) * (u i) ^ 2 + (1 / 2 : ℝ) * (v i) ^ 2 + g * h i + g * b i) *
      reflectingContSplit Dx Dy M R B Nx Ny h u v +
    u * shallowWaterMomSplit g Dx Dy b h u v +
    v * shallowWaterMomSplit g Dy Dx b h v u))

theorem reflectingSWPart_def {ι ιB : Type*} [Fintype ι] [DecidableEq ι] [Fintype ιB]
    (g : ℝ) (Dx Dy M : Matrix ι ι ℝ) (R : Matrix ιB ι ℝ) (B Nx Ny : Matrix ιB ιB ℝ)
    (b h u v : ι → ℝ) :
    reflectingSWPart g Dx Dy M R B Nx Ny b h u v =
      (1 : ι → ℝ) ⬝ᵥ (M *ᵥ (
        (fun i ↦ (1 / 2 : ℝ) * (u i) ^ 2 + (1 / 2 : ℝ) * (v i) ^ 2 + g * h i + g * b i) *
          reflectingContSplit Dx Dy M R B Nx Ny h u v +
        u * shallowWaterMomSplit g Dx Dy b h u v +
        v * shallowWaterMomSplit g Dy Dx b h v u)) := by rfl

/-- Non-hydrostatic plus reflecting-SAT contribution to
$-\partial_t(\mathbf{1}^T M \boldsymbol{E})$ for the 2D hyperbolic Serre--Green--Naghdi
semidiscretization. -/
noncomputable def reflectingNHSPart {ι ιB : Type*} [Fintype ι] [DecidableEq ι] [Fintype ιB]
    (lam : ℝ) (Dx Dy M : Matrix ι ι ℝ) (R : Matrix ιB ι ℝ) (B Nx Ny : Matrix ιB ιB ℝ)
    (b h u v w η : ι → ℝ) : ℝ :=
  (1 : ι → ℝ) ⬝ᵥ (M *ᵥ (
    (fun i ↦ (1 / 6 : ℝ) * (w i) ^ 2 + (lam / 6) * (1 - (η i) ^ 2 / (h i) ^ 2)) *
      reflectingContSplit Dx Dy M R B Nx Ny h u v +
    u * nonHydrostaticMomSplit lam Dx b h η +
    v * nonHydrostaticMomSplit lam Dy b h η +
    (fun i ↦ (1 / 3 : ℝ) * w i) *
      (verticalMomSplit Dx Dy h u v w - fun i ↦ lam * (1 - η i / h i)) +
    dEdeta lam h η * (etaTransportSplit Dx Dy b u v η - w)))

theorem reflectingNHSPart_def {ι ιB : Type*} [Fintype ι] [DecidableEq ι] [Fintype ιB]
    (lam : ℝ) (Dx Dy M : Matrix ι ι ℝ) (R : Matrix ιB ι ℝ) (B Nx Ny : Matrix ιB ιB ℝ)
    (b h u v w η : ι → ℝ) :
    reflectingNHSPart lam Dx Dy M R B Nx Ny b h u v w η =
      (1 : ι → ℝ) ⬝ᵥ (M *ᵥ (
        (fun i ↦ (1 / 6 : ℝ) * (w i) ^ 2 + (lam / 6) * (1 - (η i) ^ 2 / (h i) ^ 2)) *
          reflectingContSplit Dx Dy M R B Nx Ny h u v +
        u * nonHydrostaticMomSplit lam Dx b h η +
        v * nonHydrostaticMomSplit lam Dy b h η +
        (fun i ↦ (1 / 3 : ℝ) * w i) *
          (verticalMomSplit Dx Dy h u v w - fun i ↦ lam * (1 - η i / h i)) +
        dEdeta lam h η * (etaTransportSplit Dx Dy b u v η - w))) := by rfl

/-- The shallow-water plus SAT part `reflectingSWPart` vanishes identically for any diagonal
positive-definite mass matrix $M$ and diagonal lifted boundary matrices
$R^T B N_x R, R^T B N_y R$ satisfying the SBP identities. -/
theorem reflectingSWPart_eq_zero {ι ιB : Type*} [Fintype ι] [DecidableEq ι] [Fintype ιB]
    (g : ℝ) {Dx Dy M : Matrix ι ι ℝ} {R : Matrix ιB ι ℝ} {B Nx Ny : Matrix ιB ιB ℝ}
    (hM_diag : M.IsDiag) (hM_pos : M.PosDef)
    (hDx : M * Dx + Dxᵀ * M = Rᵀ * B * Nx * R)
    (hDy : M * Dy + Dyᵀ * M = Rᵀ * B * Ny * R)
    (hEx : (Rᵀ * B * Nx * R).IsDiag) (hEy : (Rᵀ * B * Ny * R).IsDiag)
    (b h u v : ι → ℝ) :
    reflectingSWPart g Dx Dy M R B Nx Ny b h u v = 0 := by
  set Ex := Rᵀ * B * Nx * R with hEx_def
  set Ey := Rᵀ * B * Ny * R with hEy_def
  have hsatx : ∀ i, M i i * reflectingSAT M R B Nx (h * u) i = Ex i i * (h i * u i) := fun i ↦ by
    have h1 := congr_fun (mulVec_reflectingSAT hM_pos R B Nx (h * u)) i
    rw [← hEx_def] at h1
    simpa only [isDiag_mulVec_apply hM_diag, isDiag_mulVec_apply hEx, Pi.mul_apply] using h1
  have hsaty : ∀ i, M i i * reflectingSAT M R B Ny (h * v) i = Ey i i * (h i * v i) := fun i ↦ by
    have h1 := congr_fun (mulVec_reflectingSAT hM_pos R B Ny (h * v)) i
    rw [← hEy_def] at h1
    simpa only [isDiag_mulVec_apply hM_diag, isDiag_mulVec_apply hEy, Pi.mul_apply] using h1
  have hgx := sbp_dotProduct_add hM_diag hDx (h * (h + b)) u
  have hu1x := sbp_dotProduct_add hM_diag hDx (u ^ 2) (h * u)
  have hu2x := sbp_dotProduct_add hM_diag hDx (h * u * v) v
  have hgy := sbp_dotProduct_add hM_diag hDy (h * (h + b)) v
  have hv1y := sbp_dotProduct_add hM_diag hDy (v ^ 2) (h * v)
  have hv2y := sbp_dotProduct_add hM_diag hDy (h * u * v) u
  have huv_eq : h * v * u = h * u * v := by ext i; simp [mul_right_comm]
  have hcomb : reflectingSWPart g Dx Dy M R B Nx Ny b h u v -
      (g * ((h * (h + b)) ⬝ᵥ (M *ᵥ (Dx *ᵥ u)) + u ⬝ᵥ (M *ᵥ (Dx *ᵥ (h * (h + b)))) -
          (h * (h + b)) ⬝ᵥ (Ex *ᵥ u)) +
        (1 / 2 : ℝ) * ((u ^ 2) ⬝ᵥ (M *ᵥ (Dx *ᵥ (h * u))) + (h * u) ⬝ᵥ (M *ᵥ (Dx *ᵥ (u ^ 2))) -
          (u ^ 2) ⬝ᵥ (Ex *ᵥ (h * u))) +
        (1 / 2 : ℝ) * ((h * u * v) ⬝ᵥ (M *ᵥ (Dx *ᵥ v)) + v ⬝ᵥ (M *ᵥ (Dx *ᵥ (h * u * v))) -
          (h * u * v) ⬝ᵥ (Ex *ᵥ v)) +
        g * ((h * (h + b)) ⬝ᵥ (M *ᵥ (Dy *ᵥ v)) + v ⬝ᵥ (M *ᵥ (Dy *ᵥ (h * (h + b)))) -
          (h * (h + b)) ⬝ᵥ (Ey *ᵥ v)) +
        (1 / 2 : ℝ) * ((v ^ 2) ⬝ᵥ (M *ᵥ (Dy *ᵥ (h * v))) + (h * v) ⬝ᵥ (M *ᵥ (Dy *ᵥ (v ^ 2))) -
          (v ^ 2) ⬝ᵥ (Ey *ᵥ (h * v))) +
        (1 / 2 : ℝ) * ((h * u * v) ⬝ᵥ (M *ᵥ (Dy *ᵥ u)) + u ⬝ᵥ (M *ᵥ (Dy *ᵥ (h * u * v))) -
          (h * u * v) ⬝ᵥ (Ey *ᵥ u))) = 0 := by
    rw [reflectingSWPart_def, reflectingContSplit_def]
    simp only [dotProduct, isDiag_mulVec_apply hM_diag, isDiag_mulVec_apply hEx,
      isDiag_mulVec_apply hEy, periodicContSplit_apply, shallowWaterMomSplit_apply, huv_eq,
      Pi.one_apply, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, one_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hx_i := hsatx i
    have hy_i := hsaty i
    calc _ = ((1 / 2 : ℝ) * (u i) ^ 2 + (1 / 2 : ℝ) * (v i) ^ 2 + g * h i + g * b i) *
          (Ex i i * (h i * u i) - M i i * reflectingSAT M R B Nx (h * u) i) +
        ((1 / 2 : ℝ) * (u i) ^ 2 + (1 / 2 : ℝ) * (v i) ^ 2 + g * h i + g * b i) *
          (Ey i i * (h i * v i) - M i i * reflectingSAT M R B Ny (h * v) i) := by ring
      _ = 0 := by rw [hx_i, hy_i]; ring
  linear_combination hcomb + g * hgx + (1 / 2 : ℝ) * hu1x + (1 / 2 : ℝ) * hu2x +
    g * hgy + (1 / 2 : ℝ) * hv1y + (1 / 2 : ℝ) * hv2y

/-- The non-hydrostatic plus SAT part `reflectingNHSPart` vanishes identically when $h_i \ne 0$,
$M$ is diagonal and positive-definite, and the lifted boundary matrices
$R^T B N_x R, R^T B N_y R$ are diagonal and satisfy the SBP identities. -/
theorem reflectingNHSPart_eq_zero {ι ιB : Type*} [Fintype ι] [DecidableEq ι] [Fintype ιB]
    (lam : ℝ) {Dx Dy M : Matrix ι ι ℝ} {R : Matrix ιB ι ℝ} {B Nx Ny : Matrix ιB ιB ℝ}
    (hM_diag : M.IsDiag) (hM_pos : M.PosDef)
    (hDx : M * Dx + Dxᵀ * M = Rᵀ * B * Nx * R)
    (hDy : M * Dy + Dyᵀ * M = Rᵀ * B * Ny * R)
    (hEx : (Rᵀ * B * Nx * R).IsDiag) (hEy : (Rᵀ * B * Ny * R).IsDiag)
    (b h u v w η : ι → ℝ) (hh : ∀ i, h i ≠ 0) :
    reflectingNHSPart lam Dx Dy M R B Nx Ny b h u v w η = 0 := by
  set Ex := Rᵀ * B * Nx * R with hEx_def
  set Ey := Rᵀ * B * Ny * R with hEy_def
  have hsatx : ∀ i, M i i * reflectingSAT M R B Nx (h * u) i = Ex i i * (h i * u i) := fun i ↦ by
    have h1 := congr_fun (mulVec_reflectingSAT hM_pos R B Nx (h * u)) i
    rw [← hEx_def] at h1
    simpa only [isDiag_mulVec_apply hM_diag, isDiag_mulVec_apply hEx, Pi.mul_apply] using h1
  have hsaty : ∀ i, M i i * reflectingSAT M R B Ny (h * v) i = Ey i i * (h i * v i) := fun i ↦ by
    have h1 := congr_fun (mulVec_reflectingSAT hM_pos R B Ny (h * v)) i
    rw [← hEy_def] at h1
    simpa only [isDiag_mulVec_apply hM_diag, isDiag_mulVec_apply hEy, Pi.mul_apply] using h1
  have hwx := sbp_dotProduct_add hM_diag hDx w (h * u * w)
  have hhx := sbp_dotProduct_add hM_diag hDx u h
  have hetax := sbp_dotProduct_add hM_diag hDx (η ^ 2 / h) u
  have hwy := sbp_dotProduct_add hM_diag hDy w (h * v * w)
  have hhy := sbp_dotProduct_add hM_diag hDy v h
  have hetay := sbp_dotProduct_add hM_diag hDy (η ^ 2 / h) v
  have hcomb : reflectingNHSPart lam Dx Dy M R B Nx Ny b h u v w η -
      ((1 / 6 : ℝ) * (w ⬝ᵥ (M *ᵥ (Dx *ᵥ (h * u * w))) + (h * u * w) ⬝ᵥ (M *ᵥ (Dx *ᵥ w)) -
          w ⬝ᵥ (Ex *ᵥ (h * u * w))) +
        (lam / 6 : ℝ) * (u ⬝ᵥ (M *ᵥ (Dx *ᵥ h)) + h ⬝ᵥ (M *ᵥ (Dx *ᵥ u)) - u ⬝ᵥ (Ex *ᵥ h)) -
        (lam / 6 : ℝ) * ((η ^ 2 / h) ⬝ᵥ (M *ᵥ (Dx *ᵥ u)) + u ⬝ᵥ (M *ᵥ (Dx *ᵥ (η ^ 2 / h))) -
          (η ^ 2 / h) ⬝ᵥ (Ex *ᵥ u)) +
        (1 / 6 : ℝ) * (w ⬝ᵥ (M *ᵥ (Dy *ᵥ (h * v * w))) + (h * v * w) ⬝ᵥ (M *ᵥ (Dy *ᵥ w)) -
          w ⬝ᵥ (Ey *ᵥ (h * v * w))) +
        (lam / 6 : ℝ) * (v ⬝ᵥ (M *ᵥ (Dy *ᵥ h)) + h ⬝ᵥ (M *ᵥ (Dy *ᵥ v)) - v ⬝ᵥ (Ey *ᵥ h)) -
        (lam / 6 : ℝ) * ((η ^ 2 / h) ⬝ᵥ (M *ᵥ (Dy *ᵥ v)) + v ⬝ᵥ (M *ᵥ (Dy *ᵥ (η ^ 2 / h))) -
          (η ^ 2 / h) ⬝ᵥ (Ey *ᵥ v))) = 0 := by
    rw [reflectingNHSPart_def, reflectingContSplit_def]
    simp only [dotProduct, isDiag_mulVec_apply hM_diag, isDiag_mulVec_apply hEx,
      isDiag_mulVec_apply hEy, periodicContSplit_apply, nonHydrostaticMomSplit_apply,
      verticalMomSplit_apply, dEdeta_apply, etaTransportSplit_apply,
      Pi.one_apply, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply,
      one_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi : h i ≠ 0 := hh i
    have hx_i := hsatx i
    have hy_i := hsaty i
    calc _ = ((1 / 6 : ℝ) * (w i) ^ 2 + (lam / 6) * (1 - (η i) ^ 2 / (h i) ^ 2)) *
          (Ex i i * (h i * u i) - M i i * reflectingSAT M R B Nx (h * u) i) +
        ((1 / 6 : ℝ) * (w i) ^ 2 + (lam / 6) * (1 - (η i) ^ 2 / (h i) ^ 2)) *
          (Ey i i * (h i * v i) - M i i * reflectingSAT M R B Ny (h * v) i) +
        ((lam / 6 : ℝ) * ((1 - (η i) ^ 2 / (h i) ^ 2) * h i - (h i - (η i) ^ 2 / h i)) *
          (M i i * (Dx *ᵥ u) i - Ex i i * u i) +
         (lam / 6 : ℝ) * ((1 - (η i) ^ 2 / (h i) ^ 2) * h i - (h i - (η i) ^ 2 / h i)) *
          (M i i * (Dy *ᵥ v) i - Ey i i * v i)) := by ring
      _ = 0 := by
          rw [hx_i, hy_i]
          field_simp
          ring
  linear_combination hcomb + (1 / 6 : ℝ) * hwx + (lam / 6 : ℝ) * hhx - (lam / 6 : ℝ) * hetax +
    (1 / 6 : ℝ) * hwy + (lam / 6 : ℝ) * hhy - (lam / 6 : ℝ) * hetay

private lemma reflecting_mass_rate_eq_zero {ι ιB : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ιB] {Dx Dy M : Matrix ι ι ℝ} {R : Matrix ιB ι ℝ} {B Nx Ny : Matrix ιB ιB ℝ}
    (hM_diag : M.IsDiag) (hM_pos : M.PosDef)
    (hDx : M * Dx + Dxᵀ * M = Rᵀ * B * Nx * R)
    (hDy : M * Dy + Dyᵀ * M = Rᵀ * B * Ny * R)
    (hEx : (Rᵀ * B * Nx * R).IsDiag) (hEy : (Rᵀ * B * Ny * R).IsDiag)
    {h u v ht : ι → ℝ} (hcont : ht + reflectingContSplit Dx Dy M R B Nx Ny h u v = 0) :
    (1 : ι → ℝ) ⬝ᵥ (M *ᵥ ht) = 0 := by
  have hpc : periodicContSplit Dx Dy h u v =
      (u * (Dx *ᵥ h) + h * (Dx *ᵥ u)) + (v * (Dy *ᵥ h) + h * (Dy *ᵥ v)) := by
    ext i; simp only [periodicContSplit_apply, Pi.add_apply, Pi.mul_apply]; ring
  rw [eq_neg_of_add_eq_zero_left hcont, Matrix.mulVec_neg, dotProduct_neg,
    reflectingContSplit_def, Matrix.mulVec_sub, Matrix.mulVec_sub, dotProduct_sub, dotProduct_sub,
    mulVec_reflectingSAT hM_pos, mulVec_reflectingSAT hM_pos, hpc,
    Matrix.mulVec_add, dotProduct_add,
    sbp_one_dotProduct_mulVec_deriv_mul hM_diag hDx,
    sbp_one_dotProduct_mulVec_deriv_mul hM_diag hDy,
    isDiag_one_dotProduct_mulVec_mul_comm hEx, isDiag_one_dotProduct_mulVec_mul_comm hEy]
  ring

/-- Algebraic decomposition of the negative discrete energy rate
$-\mathbf{1}^T M (\partial_{\boldsymbol{h}}\boldsymbol{E}\,\boldsymbol{h}_t +
\partial_{\boldsymbol{u}}\boldsymbol{E}\,\boldsymbol{u}_t +
\partial_{\boldsymbol{v}}\boldsymbol{E}\,\boldsymbol{v}_t +
\partial_{\boldsymbol{w}}\boldsymbol{E}\,\boldsymbol{w}_t +
\partial_{\boldsymbol{\eta}}\boldsymbol{E}\,\boldsymbol{\eta}_t)$ into the shallow-water plus SAT
part `reflectingSWPart` and the non-hydrostatic plus SAT part `reflectingNHSPart`. -/
theorem reflecting_energy_rate_decomp {ι ιB : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ιB] {g lam : ℝ} {Dx Dy M : Matrix ι ι ℝ} {R : Matrix ιB ι ℝ}
    {B Nx Ny : Matrix ιB ιB ℝ} {b h u v w η ht ut vt wt ηt : ι → ℝ}
    (hsol : SatisfiesReflectingSGNAt g lam Dx Dy M R B Nx Ny b h u v w η ht ut vt wt ηt) :
    -((1 : ι → ℝ) ⬝ᵥ (M *ᵥ (dEdh g lam b h u v w η * ht + dEdu h u * ut +
        dEdv h v * vt + dEdw h w * wt + dEdeta lam h η * ηt))) =
      reflectingSWPart g Dx Dy M R B Nx Ny b h u v +
        reflectingNHSPart lam Dx Dy M R B Nx Ny b h u v w η := by
  rcases (satisfiesReflectingSGNAt_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hsol with
    ⟨h1, h2, h3, h4, h5⟩
  rw [reflectingSWPart_def, reflectingNHSPart_def, ← dotProduct_add, ← Matrix.mulVec_add,
    ← dotProduct_neg, ← Matrix.mulVec_neg]
  congr 2; ext i
  have hi1 : ht i = -reflectingContSplit Dx Dy M R B Nx Ny h u v i :=
    eq_neg_of_add_eq_zero_left (by simpa using congr_fun h1 i)
  have hi2 : h i * ut i = -momentumSplitX g lam Dx Dy b h u v η i :=
    eq_neg_of_add_eq_zero_left (by simpa using congr_fun h2 i)
  have hi3 : h i * vt i = -momentumSplitY g lam Dx Dy b h u v η i :=
    eq_neg_of_add_eq_zero_left (by simpa using congr_fun h3 i)
  have hi4 : h i * wt i = lam * (1 - η i / h i) - verticalMomSplit Dx Dy h u v w i :=
    eq_sub_of_add_eq (by simpa using congr_fun h4 i)
  have hi5 : ηt i = w i - etaTransportSplit Dx Dy b u v η i :=
    eq_sub_of_add_eq (by simpa using congr_fun h5 i)
  have hmx := congr_fun (momentumSplitX_def g lam Dx Dy b h u v η) i
  have hmy := congr_fun (momentumSplitY_def g lam Dx Dy b h u v η) i
  simp only [Pi.neg_apply, Pi.add_apply, Pi.sub_apply, Pi.mul_apply,
    dEdh_apply, dEdu_apply, dEdv_apply, dEdw_apply, dEdeta_apply] at hmx hmy ⊢
  linear_combination -(u i) * hi2 - v i * hi3 - (1 / 3 : ℝ) * w i * hi4 +
    (lam / 3 : ℝ) * (1 - η i / h i) * hi5 -
    ((1 / 2 : ℝ) * (u i) ^ 2 + (1 / 2 : ℝ) * (v i) ^ 2 + (1 / 6 : ℝ) * (w i) ^ 2 +
      g * h i + g * b i + (lam / 6) * (1 - (η i) ^ 2 / (h i) ^ 2)) * hi1 +
    u i * hmx + v i * hmy

private lemma hasDerivAt_discreteMass {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℝ) {h : ℝ → ι → ℝ} {ht : ι → ℝ} {t : ℝ}
    (hh : ∀ i, HasDerivAt (fun τ ↦ h τ i) (ht i) t) :
    HasDerivAt (fun τ ↦ discreteMass M (h τ)) ((1 : ι → ℝ) ⬝ᵥ (M *ᵥ ht)) t := by
  have heq : (fun τ ↦ discreteMass M (h τ)) = fun τ ↦ ∑ i : ι, ∑ j : ι, M i j * h τ j := by
    ext τ; simp [discreteMass_def, dotProduct, Matrix.mulVec]
  rw [heq]
  simp only [dotProduct, Matrix.mulVec, Pi.one_apply, one_mul]
  exact HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ (hh j).const_mul (M i j)

private lemma hasDerivAt_sgnPointEnergy (g lam bi : ℝ) {h u v w η : ℝ → ℝ}
    {ht ut vt wt ηt t : ℝ} (hh0 : h t ≠ 0)
    (hh : HasDerivAt h ht t) (hu : HasDerivAt u ut t) (hv : HasDerivAt v vt t)
    (hw : HasDerivAt w wt t) (hη : HasDerivAt η ηt t) :
    HasDerivAt (fun τ ↦ sgnPointEnergy g lam bi (h τ) (u τ) (v τ) (w τ) (η τ))
      (((1 / 2 : ℝ) * (u t) ^ 2 + (1 / 2 : ℝ) * (v t) ^ 2 + (1 / 6 : ℝ) * (w t) ^ 2 +
          g * h t + g * bi + (lam / 6) * (1 - (η t) ^ 2 / (h t) ^ 2)) * ht +
        (h t * u t) * ut + (h t * v t) * vt + ((1 / 3 : ℝ) * h t * w t) * wt +
        (-(lam / 3) * (1 - η t / h t)) * ηt) t := by
  have hfn : (fun τ ↦ sgnPointEnergy g lam bi (h τ) (u τ) (v τ) (w τ) (η τ)) =
      fun τ ↦ h τ * (((u τ) ^ 2 + (v τ) ^ 2) / 2 +
        ((1 / 6 : ℝ) * (w τ) ^ 2 + (g / 2) * (h τ + 2 * bi) +
          (lam / 6) * (η τ / h τ - 1) ^ 2)) := by
    ext τ; exact sgnPointEnergy_def g lam bi (h τ) (u τ) (v τ) (w τ) (η τ)
  rw [hfn]
  have hkin : HasDerivAt (fun τ ↦ ((u τ) ^ 2 + (v τ) ^ 2) / 2)
      ((2 * u t * ut + 2 * v t * vt) / 2) t := by
    simpa using ((hu.pow 2).fun_add (hv.pow 2)).div_const (2 : ℝ)
  have hw2 : HasDerivAt (fun τ ↦ (1 / 6 : ℝ) * (w τ) ^ 2)
      ((1 / 6 : ℝ) * (2 * w t * wt)) t := by simpa using (hw.pow 2).const_mul (1 / 6 : ℝ)
  have hgh : HasDerivAt (fun τ ↦ (g / 2) * (h τ + 2 * bi)) ((g / 2) * ht) t := by
    simpa using (hh.add_const (2 * bi)).const_mul (g / 2)
  have hquot : HasDerivAt (fun τ ↦ (lam / 6) * (η τ / h τ - 1) ^ 2)
      ((lam / 6) * (2 * (η t / h t - 1) * ((ηt * h t - η t * ht) / (h t) ^ 2))) t := by
    simpa using (((hη.div hh hh0).sub_const (1 : ℝ)).pow 2).const_mul (lam / 6)
  refine (hh.mul (hkin.fun_add ((hw2.fun_add hgh).fun_add hquot))).congr_deriv ?_
  field_simp; ring

private lemma hasDerivAt_discreteEnergy {ι : Type*} [Fintype ι]
    (g lam : ℝ) (M : Matrix ι ι ℝ) (b : ι → ℝ)
    {h u v w η : ℝ → ι → ℝ} {ht ut vt wt ηt : ι → ℝ} {t : ℝ}
    (hh0 : ∀ i, h t i ≠ 0)
    (hh : ∀ i, HasDerivAt (fun τ ↦ h τ i) (ht i) t)
    (hu : ∀ i, HasDerivAt (fun τ ↦ u τ i) (ut i) t)
    (hv : ∀ i, HasDerivAt (fun τ ↦ v τ i) (vt i) t)
    (hw : ∀ i, HasDerivAt (fun τ ↦ w τ i) (wt i) t)
    (hη : ∀ i, HasDerivAt (fun τ ↦ η τ i) (ηt i) t) :
    HasDerivAt (fun τ ↦ discreteEnergy g lam M b (h τ) (u τ) (v τ) (w τ) (η τ))
      ((1 : ι → ℝ) ⬝ᵥ (M *ᵥ (dEdh g lam b (h t) (u t) (v t) (w t) (η t) * ht +
        dEdu (h t) (u t) * ut + dEdv (h t) (v t) * vt +
        dEdw (h t) (w t) * wt + dEdeta lam (h t) (η t) * ηt))) t := by
  have heq : (fun τ ↦ discreteEnergy g lam M b (h τ) (u τ) (v τ) (w τ) (η τ)) =
      fun τ ↦ ∑ i : ι, ∑ j : ι,
        M i j * sgnPointEnergy g lam (b j) (h τ j) (u τ j) (v τ j) (w τ j) (η τ j) := by
    ext τ; simp [discreteEnergy_def, dotProduct, Matrix.mulVec, nodalEnergy_apply]
  rw [heq]
  simp only [dotProduct, Matrix.mulVec, Pi.one_apply, Pi.add_apply,
    Pi.mul_apply, dEdh_apply, dEdu_apply, dEdv_apply, dEdw_apply, dEdeta_apply, one_mul]
  exact HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
    (hasDerivAt_sgnPointEnergy g lam (b j) (hh0 j) (hh j) (hu j) (hv j) (hw j) (hη j)).const_mul
      (M i j)

private lemma eq_of_uIcc_hasDerivAt_zero {f : ℝ → ℝ} {t₁ t₂ : ℝ}
    (hf : ∀ t ∈ Set.uIcc t₁ t₂, HasDerivAt f 0 t) : f t₂ = f t₁ := by
  have hbound := (convex_uIcc t₁ t₂).norm_image_sub_le_of_norm_hasDerivWithin_le
    (C := 0) (fun t ht ↦ (hf t ht).hasDerivWithinAt)
    (fun _ _ ↦ by simp) Set.left_mem_uIcc Set.right_mem_uIcc
  rw [zero_mul] at hbound
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hbound)

/-- Instantaneous conservation of discrete water mass and discrete total energy for the 2D
hyperbolic SGN semidiscretization with weakly enforced reflecting SATs under a multidimensional
SBP operator with diagonal mass matrix $M$ and diagonal lifted boundary operators. -/
theorem conservation_reflecting_hasDerivAt {ι ιB : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ιB] [DecidableEq ιB]
    {Ω : Set (Fin 2 → ℝ)} {σ : Measure (Fin 2 → ℝ)} {nOut : (Fin 2 → ℝ) → Fin 2 → ℝ}
    {p : ℕ} {X : ι → Fin 2 → ℝ} {XB : ιB → Fin 2 → ℝ} {nB : ιB → Fin 2 → ℝ}
    {Dx Dy M : Matrix ι ι ℝ} {R : Matrix ιB ι ℝ} {B Nx Ny : Matrix ιB ιB ℝ}
    (hSBP : IsMultidimSBPOperator Ω σ nOut p X XB nB ![Dx, Dy] M R B ![Nx, Ny])
    (hM : M.IsDiag) (hEx : (Rᵀ * B * Nx * R).IsDiag) (hEy : (Rᵀ * B * Ny * R).IsDiag)
    (g lam : ℝ) (b : ι → ℝ) {h u v w η : ℝ → ι → ℝ} {ht ut vt wt ηt : ι → ℝ} {t : ℝ}
    (hh0 : ∀ i, h t i ≠ 0)
    (hh : ∀ i, HasDerivAt (fun τ ↦ h τ i) (ht i) t)
    (hu : ∀ i, HasDerivAt (fun τ ↦ u τ i) (ut i) t)
    (hv : ∀ i, HasDerivAt (fun τ ↦ v τ i) (vt i) t)
    (hw : ∀ i, HasDerivAt (fun τ ↦ w τ i) (wt i) t)
    (hη : ∀ i, HasDerivAt (fun τ ↦ η τ i) (ηt i) t)
    (hsol : SatisfiesReflectingSGNAt g lam Dx Dy M R B Nx Ny b
      (h t) (u t) (v t) (w t) (η t) ht ut vt wt ηt) :
    HasDerivAt (fun τ ↦ discreteMass M (h τ)) 0 t ∧
      HasDerivAt (fun τ ↦ discreteEnergy g lam M b (h τ) (u τ) (v τ) (w τ) (η τ)) 0 t := by
  have hDx : M * Dx + Dxᵀ * M = Rᵀ * B * Nx * R := by simpa using hSBP.sbp_eq 0
  have hDy : M * Dy + Dyᵀ * M = Rᵀ * B * Ny * R := by simpa using hSBP.sbp_eq 1
  have hMpos : M.PosDef := hSBP.posDef_M
  constructor
  · have hm := hasDerivAt_discreteMass M hh
    rwa [reflecting_mass_rate_eq_zero hM hMpos hDx hDy hEx hEy
      ((satisfiesReflectingSGNAt_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hsol).1] at hm
  · have he := hasDerivAt_discreteEnergy g lam M b hh0 hh hu hv hw hη
    have hdec := reflecting_energy_rate_decomp hsol
    rw [reflectingSWPart_eq_zero g hM hMpos hDx hDy hEx hEy,
      reflectingNHSPart_eq_zero lam hM hMpos hDx hDy hEx hEy b (h t) (u t) (v t) (w t) (η t) hh0,
      add_zero] at hdec
    rwa [neg_eq_zero.mp hdec] at he

/-- Interval conservation of discrete water mass $\mathbf{1}^T M \boldsymbol{h}$ and discrete
total energy $\mathbf{1}^T M \boldsymbol{E}$ for differentiable solutions of the reflecting 2D
hyperbolic SGN semidiscretization under diagonal $M$ and diagonal lifted boundary matrices. -/
theorem conservation_reflecting {ι ιB : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ιB] [DecidableEq ιB]
    {Ω : Set (Fin 2 → ℝ)} {σ : Measure (Fin 2 → ℝ)} {nOut : (Fin 2 → ℝ) → Fin 2 → ℝ}
    {p : ℕ} {X : ι → Fin 2 → ℝ} {XB : ιB → Fin 2 → ℝ} {nB : ιB → Fin 2 → ℝ}
    {Dx Dy M : Matrix ι ι ℝ} {R : Matrix ιB ι ℝ} {B Nx Ny : Matrix ιB ιB ℝ}
    (hSBP : IsMultidimSBPOperator Ω σ nOut p X XB nB ![Dx, Dy] M R B ![Nx, Ny])
    (hM : M.IsDiag) (hEx : (Rᵀ * B * Nx * R).IsDiag) (hEy : (Rᵀ * B * Ny * R).IsDiag)
    (g lam : ℝ) (b : ι → ℝ) {h u v w η ht ut vt wt ηt : ℝ → ι → ℝ} {t₁ t₂ : ℝ}
    (hh0 : ∀ t ∈ Set.uIcc t₁ t₂, ∀ i, h t i ≠ 0)
    (hh : ∀ t ∈ Set.uIcc t₁ t₂, ∀ i, HasDerivAt (fun τ ↦ h τ i) (ht t i) t)
    (hu : ∀ t ∈ Set.uIcc t₁ t₂, ∀ i, HasDerivAt (fun τ ↦ u τ i) (ut t i) t)
    (hv : ∀ t ∈ Set.uIcc t₁ t₂, ∀ i, HasDerivAt (fun τ ↦ v τ i) (vt t i) t)
    (hw : ∀ t ∈ Set.uIcc t₁ t₂, ∀ i, HasDerivAt (fun τ ↦ w τ i) (wt t i) t)
    (hη : ∀ t ∈ Set.uIcc t₁ t₂, ∀ i, HasDerivAt (fun τ ↦ η τ i) (ηt t i) t)
    (hsol : ∀ t ∈ Set.uIcc t₁ t₂, SatisfiesReflectingSGNAt g lam Dx Dy M R B Nx Ny b
      (h t) (u t) (v t) (w t) (η t) (ht t) (ut t) (vt t) (wt t) (ηt t)) :
    discreteMass M (h t₂) = discreteMass M (h t₁) ∧
      discreteEnergy g lam M b (h t₂) (u t₂) (v t₂) (w t₂) (η t₂) =
        discreteEnergy g lam M b (h t₁) (u t₁) (v t₁) (w t₁) (η t₁) := by
  have hpt := fun t ht ↦ conservation_reflecting_hasDerivAt hSBP hM hEx hEy g lam b
    (hh0 t ht) (hh t ht) (hu t ht) (hv t ht) (hw t ht) (hη t ht) (hsol t ht)
  exact ⟨eq_of_uIcc_hasDerivAt_zero (fun t ht ↦ (hpt t ht).1),
    eq_of_uIcc_hasDerivAt_zero (fun t ht ↦ (hpt t ht).2)⟩

/-- Positive-depth specialization (`0 < h t i`) of `conservation_reflecting`. -/
theorem conservation_reflecting_of_pos {ι ιB : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ιB] [DecidableEq ιB]
    {Ω : Set (Fin 2 → ℝ)} {σ : Measure (Fin 2 → ℝ)} {nOut : (Fin 2 → ℝ) → Fin 2 → ℝ}
    {p : ℕ} {X : ι → Fin 2 → ℝ} {XB : ιB → Fin 2 → ℝ} {nB : ιB → Fin 2 → ℝ}
    {Dx Dy M : Matrix ι ι ℝ} {R : Matrix ιB ι ℝ} {B Nx Ny : Matrix ιB ιB ℝ}
    (hSBP : IsMultidimSBPOperator Ω σ nOut p X XB nB ![Dx, Dy] M R B ![Nx, Ny])
    (hM : M.IsDiag) (hEx : (Rᵀ * B * Nx * R).IsDiag) (hEy : (Rᵀ * B * Ny * R).IsDiag)
    (g lam : ℝ) (b : ι → ℝ) {h u v w η ht ut vt wt ηt : ℝ → ι → ℝ} {t₁ t₂ : ℝ}
    (hh_pos : ∀ t ∈ Set.uIcc t₁ t₂, ∀ i, 0 < h t i)
    (hh : ∀ t ∈ Set.uIcc t₁ t₂, ∀ i, HasDerivAt (fun τ ↦ h τ i) (ht t i) t)
    (hu : ∀ t ∈ Set.uIcc t₁ t₂, ∀ i, HasDerivAt (fun τ ↦ u τ i) (ut t i) t)
    (hv : ∀ t ∈ Set.uIcc t₁ t₂, ∀ i, HasDerivAt (fun τ ↦ v τ i) (vt t i) t)
    (hw : ∀ t ∈ Set.uIcc t₁ t₂, ∀ i, HasDerivAt (fun τ ↦ w τ i) (wt t i) t)
    (hη : ∀ t ∈ Set.uIcc t₁ t₂, ∀ i, HasDerivAt (fun τ ↦ η τ i) (ηt t i) t)
    (hsol : ∀ t ∈ Set.uIcc t₁ t₂, SatisfiesReflectingSGNAt g lam Dx Dy M R B Nx Ny b
      (h t) (u t) (v t) (w t) (η t) (ht t) (ut t) (vt t) (wt t) (ηt t)) :
    discreteMass M (h t₂) = discreteMass M (h t₁) ∧
      discreteEnergy g lam M b (h t₂) (u t₂) (v t₂) (w t₂) (η t₂) =
        discreteEnergy g lam M b (h t₁) (u t₁) (v t₁) (w t₁) (η t₁) := by
  exact conservation_reflecting hSBP hM hEx hEy g lam b
    (fun t ht i ↦ (hh_pos t ht i).ne') hh hu hv hw hη hsol

/-! ### Unconditional 2D Kronecker Tensor-Product Conservation -/

/-- Canonical 2D tensor-product boundary restriction matrix stacking $R_x \otimes I_y$ on the
left/right faces and $I_x \otimes R_y$ on the bottom/top faces. -/
def tensorBoundaryRestriction (Nx Ny : ℕ) :
    Matrix ((Fin 2 × Fin Ny) ⊕ (Fin Nx × Fin 2)) (Fin Nx × Fin Ny) ℝ :=
  Matrix.of (Sum.elim (fun i ↦ (boundaryRestriction Nx ⊗ₖ (1 : Matrix (Fin Ny) (Fin Ny) ℝ)) i)
    (fun i ↦ ((1 : Matrix (Fin Nx) (Fin Nx) ℝ) ⊗ₖ boundaryRestriction Ny) i))

theorem tensorBoundaryRestriction_def (Nx Ny : ℕ) :
    tensorBoundaryRestriction Nx Ny =
      Matrix.of (Sum.elim (fun i ↦ (boundaryRestriction Nx ⊗ₖ (1 : Matrix (Fin Ny) (Fin Ny) ℝ)) i)
        (fun i ↦ ((1 : Matrix (Fin Nx) (Fin Nx) ℝ) ⊗ₖ boundaryRestriction Ny) i)) := by rfl

/-- Canonical 2D tensor-product boundary quadrature matrix
$\mathrm{diag}(I_2 \otimes M_y, M_x \otimes I_2)$. -/
def tensorBoundaryMass {Nx Ny : ℕ}
    (Mx : Matrix (Fin Nx) (Fin Nx) ℝ) (My : Matrix (Fin Ny) (Fin Ny) ℝ) :
    Matrix ((Fin 2 × Fin Ny) ⊕ (Fin Nx × Fin 2)) ((Fin 2 × Fin Ny) ⊕ (Fin Nx × Fin 2)) ℝ :=
  Matrix.fromBlocks ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ My) 0 0
    (Mx ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ))

theorem tensorBoundaryMass_def {Nx Ny : ℕ}
    (Mx : Matrix (Fin Nx) (Fin Nx) ℝ) (My : Matrix (Fin Ny) (Fin Ny) ℝ) :
    tensorBoundaryMass Mx My =
      Matrix.fromBlocks ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ My) 0 0
        (Mx ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by rfl

/-- Canonical 2D tensor-product $x$-normal boundary matrix. -/
def tensorNormalX (Nx Ny : ℕ) :
    Matrix ((Fin 2 × Fin Ny) ⊕ (Fin Nx × Fin 2)) ((Fin 2 × Fin Ny) ⊕ (Fin Nx × Fin 2)) ℝ :=
  Matrix.fromBlocks (boundaryMatrix ⊗ₖ (1 : Matrix (Fin Ny) (Fin Ny) ℝ)) 0 0 0

theorem tensorNormalX_def (Nx Ny : ℕ) :
    tensorNormalX Nx Ny =
      Matrix.fromBlocks (boundaryMatrix ⊗ₖ (1 : Matrix (Fin Ny) (Fin Ny) ℝ)) 0 0 0 := by rfl

/-- Canonical 2D tensor-product $y$-normal boundary matrix. -/
def tensorNormalY (Nx Ny : ℕ) :
    Matrix ((Fin 2 × Fin Ny) ⊕ (Fin Nx × Fin 2)) ((Fin 2 × Fin Ny) ⊕ (Fin Nx × Fin 2)) ℝ :=
  Matrix.fromBlocks 0 0 0 ((1 : Matrix (Fin Nx) (Fin Nx) ℝ) ⊗ₖ boundaryMatrix)

theorem tensorNormalY_def (Nx Ny : ℕ) :
    tensorNormalY Nx Ny =
      Matrix.fromBlocks 0 0 0 ((1 : Matrix (Fin Nx) (Fin Nx) ℝ) ⊗ₖ boundaryMatrix) := by rfl

private lemma stack_transpose_mul_fromBlocks_mul {α β γ : Type*}
    [Fintype α] [Fintype β] (R1 : Matrix α γ ℝ) (R2 : Matrix β γ ℝ)
    (A : Matrix α α ℝ) (D : Matrix β β ℝ) :
    (Matrix.of (Sum.elim (fun i ↦ R1 i) (fun i ↦ R2 i)))ᵀ * Matrix.fromBlocks A 0 0 D *
      Matrix.of (Sum.elim (fun i ↦ R1 i) (fun i ↦ R2 i)) = R1ᵀ * A * R1 + R2ᵀ * D * R2 := by
  ext i j
  simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks, Function.swap]

private lemma transpose_kronecker_eq {α β γ δ : Type*}
    (A : Matrix α β ℝ) (B : Matrix γ δ ℝ) : (A ⊗ₖ B)ᵀ = Aᵀ ⊗ₖ Bᵀ := by
  ext ⟨_, _⟩ ⟨_, _⟩; rfl

/-- General Kronecker factorization of the lifted 2D boundary operators $R^T B N_x R$ and
$R^T B N_y R$ for arbitrary 1D boundary restriction/interpolation matrices
$R_x \in \mathbb{R}^{2 \times N_x}$ and $R_y \in \mathbb{R}^{2 \times N_y}$. -/
theorem tensor_lifted_boundary_general {Nx Ny : ℕ}
    (Rx : Matrix (Fin 2) (Fin Nx) ℝ) (Ry : Matrix (Fin 2) (Fin Ny) ℝ)
    (Mx : Matrix (Fin Nx) (Fin Nx) ℝ) (My : Matrix (Fin Ny) (Fin Ny) ℝ) :
    let R := Matrix.of (Sum.elim (fun i ↦ (Rx ⊗ₖ (1 : Matrix (Fin Ny) (Fin Ny) ℝ)) i)
      (fun i ↦ ((1 : Matrix (Fin Nx) (Fin Nx) ℝ) ⊗ₖ Ry) i))
    Rᵀ * tensorBoundaryMass Mx My * tensorNormalX Nx Ny * R =
        (Rxᵀ * boundaryMatrix * Rx) ⊗ₖ My ∧
      Rᵀ * tensorBoundaryMass Mx My * tensorNormalY Nx Ny * R =
        Mx ⊗ₖ (Ryᵀ * boundaryMatrix * Ry) := by
  intro R
  have hBx : tensorBoundaryMass Mx My * tensorNormalX Nx Ny =
      Matrix.fromBlocks (boundaryMatrix ⊗ₖ My) 0 0 0 := by
    rw [tensorBoundaryMass_def, tensorNormalX_def, Matrix.fromBlocks_multiply]
    simp [← Matrix.mul_kronecker_mul]
  have hBy : tensorBoundaryMass Mx My * tensorNormalY Nx Ny =
      Matrix.fromBlocks 0 0 0 (Mx ⊗ₖ boundaryMatrix) := by
    rw [tensorBoundaryMass_def, tensorNormalY_def, Matrix.fromBlocks_multiply]
    simp [← Matrix.mul_kronecker_mul]
  constructor
  · rw [Matrix.mul_assoc (Rᵀ), hBx, stack_transpose_mul_fromBlocks_mul]
    simp [transpose_kronecker_eq, ← Matrix.mul_kronecker_mul]
  · rw [Matrix.mul_assoc (Rᵀ), hBy, stack_transpose_mul_fromBlocks_mul]
    simp [transpose_kronecker_eq, ← Matrix.mul_kronecker_mul]

/-- Exact factorization $R^T B N_x R = (\boldsymbol{e}_R \boldsymbol{e}_R^T -
\boldsymbol{e}_L \boldsymbol{e}_L^T) \otimes M_y$ and $R^T B N_y R = M_x \otimes
(\boldsymbol{e}_R \boldsymbol{e}_R^T - \boldsymbol{e}_L \boldsymbol{e}_L^T)$ for 2D Kronecker
boundary operators. -/
theorem tensor_lifted_boundary_eq {Nx Ny : ℕ}
    (Mx : Matrix (Fin Nx) (Fin Nx) ℝ) (My : Matrix (Fin Ny) (Fin Ny) ℝ) :
    (tensorBoundaryRestriction Nx Ny)ᵀ * tensorBoundaryMass Mx My * tensorNormalX Nx Ny *
        tensorBoundaryRestriction Nx Ny = sbpEndpointMatrix Nx ⊗ₖ My ∧
      (tensorBoundaryRestriction Nx Ny)ᵀ * tensorBoundaryMass Mx My * tensorNormalY Nx Ny *
        tensorBoundaryRestriction Nx Ny = Mx ⊗ₖ sbpEndpointMatrix Ny := by
  obtain ⟨hx, hy⟩ :=
    tensor_lifted_boundary_general (boundaryRestriction Nx) (boundaryRestriction Ny) Mx My
  rw [tensorBoundaryRestriction_def, sbpEndpointMatrix_eq_sbpBoundaryOp,
    sbpEndpointMatrix_eq_sbpBoundaryOp, NumericalAnalysis.SummationByParts.sbpBoundaryOp_def,
    NumericalAnalysis.SummationByParts.sbpBoundaryOp_def]
  exact ⟨hx, hy⟩

/-- Unconditional instantaneous conservation of discrete water mass and discrete total energy for
any 2D Kronecker tensor-product SBP operator built from two 1D non-periodic first-derivative SBP
operators with diagonal mass matrices $M_x, M_y$. -/
theorem conservation_reflecting_tensor_hasDerivAt {Nx Ny : ℕ}
    {x : Fin Nx → ℝ} {y : Fin Ny → ℝ}
    {Dx1 Mx : Matrix (Fin Nx) (Fin Nx) ℝ} {Dy1 My : Matrix (Fin Ny) (Fin Ny) ℝ}
    (hx : IsFirstDerivSBPOperator x Dx1 Mx) (hMx : Mx.IsDiag)
    (hy : IsFirstDerivSBPOperator y Dy1 My) (hMy : My.IsDiag)
    (g lam : ℝ) (b : Fin Nx × Fin Ny → ℝ)
    {h u v w η : ℝ → Fin Nx × Fin Ny → ℝ} {ht ut vt wt ηt : Fin Nx × Fin Ny → ℝ} {t : ℝ}
    (hh0 : ∀ i, h t i ≠ 0)
    (hh : ∀ i, HasDerivAt (fun τ ↦ h τ i) (ht i) t)
    (hu : ∀ i, HasDerivAt (fun τ ↦ u τ i) (ut i) t)
    (hv : ∀ i, HasDerivAt (fun τ ↦ v τ i) (vt i) t)
    (hw : ∀ i, HasDerivAt (fun τ ↦ w τ i) (wt i) t)
    (hη : ∀ i, HasDerivAt (fun τ ↦ η τ i) (ηt i) t)
    (hsol : SatisfiesReflectingSGNAt g lam
      (Dx1 ⊗ₖ (1 : Matrix (Fin Ny) (Fin Ny) ℝ)) ((1 : Matrix (Fin Nx) (Fin Nx) ℝ) ⊗ₖ Dy1)
      (Mx ⊗ₖ My) (tensorBoundaryRestriction Nx Ny) (tensorBoundaryMass Mx My)
      (tensorNormalX Nx Ny) (tensorNormalY Nx Ny)
      b (h t) (u t) (v t) (w t) (η t) ht ut vt wt ηt) :
    HasDerivAt (fun τ ↦ discreteMass (Mx ⊗ₖ My) (h τ)) 0 t ∧
      HasDerivAt
        (fun τ ↦ discreteEnergy g lam (Mx ⊗ₖ My) b (h τ) (u τ) (v τ) (w τ) (η τ)) 0 t := by
  obtain ⟨hlift_x, hlift_y⟩ := tensor_lifted_boundary_eq Mx My
  have hM_diag : (Mx ⊗ₖ My).IsDiag := hMx.kronecker hMy
  have hM_pos : (Mx ⊗ₖ My).PosDef := hx.posDef.kronecker hy.posDef
  have hDx : (Mx ⊗ₖ My) * (Dx1 ⊗ₖ (1 : Matrix (Fin Ny) (Fin Ny) ℝ)) +
      (Dx1 ⊗ₖ (1 : Matrix (Fin Ny) (Fin Ny) ℝ))ᵀ * (Mx ⊗ₖ My) =
      (tensorBoundaryRestriction Nx Ny)ᵀ * tensorBoundaryMass Mx My *
        tensorNormalX Nx Ny * tensorBoundaryRestriction Nx Ny := by
    rw [kronecker_sbp_first, hx.sbp_eq, hlift_x]
  have hDy : (Mx ⊗ₖ My) * ((1 : Matrix (Fin Nx) (Fin Nx) ℝ) ⊗ₖ Dy1) +
      ((1 : Matrix (Fin Nx) (Fin Nx) ℝ) ⊗ₖ Dy1)ᵀ * (Mx ⊗ₖ My) =
      (tensorBoundaryRestriction Nx Ny)ᵀ * tensorBoundaryMass Mx My *
        tensorNormalY Nx Ny * tensorBoundaryRestriction Nx Ny := by
    rw [kronecker_sbp_second, hy.sbp_eq, hlift_y]
  have hEx : ((tensorBoundaryRestriction Nx Ny)ᵀ * tensorBoundaryMass Mx My *
      tensorNormalX Nx Ny * tensorBoundaryRestriction Nx Ny).IsDiag := by
    rw [hlift_x]; exact (sbpEndpointMatrix_isDiag Nx).kronecker hMy
  have hEy : ((tensorBoundaryRestriction Nx Ny)ᵀ * tensorBoundaryMass Mx My *
      tensorNormalY Nx Ny * tensorBoundaryRestriction Nx Ny).IsDiag := by
    rw [hlift_y]; exact hMx.kronecker (sbpEndpointMatrix_isDiag Ny)
  refine ⟨?_, ?_⟩
  · have hm := hasDerivAt_discreteMass (Mx ⊗ₖ My) hh
    rwa [reflecting_mass_rate_eq_zero hM_diag hM_pos hDx hDy hEx hEy
      ((satisfiesReflectingSGNAt_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hsol).1] at hm
  · have he := hasDerivAt_discreteEnergy g lam (Mx ⊗ₖ My) b hh0 hh hu hv hw hη
    have hdec := reflecting_energy_rate_decomp hsol
    rw [reflectingSWPart_eq_zero g hM_diag hM_pos hDx hDy hEx hEy,
      reflectingNHSPart_eq_zero lam hM_diag hM_pos hDx hDy hEx hEy
        b (h t) (u t) (v t) (w t) (η t) hh0, add_zero] at hdec
    rwa [neg_eq_zero.mp hdec] at he

/-- Unconditional interval conservation of discrete water mass and discrete total energy for 2D
Kronecker tensor-product SBP operators built from 1D first-derivative SBP operators with diagonal
mass matrices $M_x, M_y$. -/
theorem conservation_reflecting_tensor {Nx Ny : ℕ}
    {x : Fin Nx → ℝ} {y : Fin Ny → ℝ}
    {Dx1 Mx : Matrix (Fin Nx) (Fin Nx) ℝ} {Dy1 My : Matrix (Fin Ny) (Fin Ny) ℝ}
    (hx : IsFirstDerivSBPOperator x Dx1 Mx) (hMx : Mx.IsDiag)
    (hy : IsFirstDerivSBPOperator y Dy1 My) (hMy : My.IsDiag)
    (g lam : ℝ) (b : Fin Nx × Fin Ny → ℝ)
    {h u v w η ht ut vt wt ηt : ℝ → Fin Nx × Fin Ny → ℝ} {t₁ t₂ : ℝ}
    (hh0 : ∀ t ∈ Set.uIcc t₁ t₂, ∀ i, h t i ≠ 0)
    (hh : ∀ t ∈ Set.uIcc t₁ t₂, ∀ i, HasDerivAt (fun τ ↦ h τ i) (ht t i) t)
    (hu : ∀ t ∈ Set.uIcc t₁ t₂, ∀ i, HasDerivAt (fun τ ↦ u τ i) (ut t i) t)
    (hv : ∀ t ∈ Set.uIcc t₁ t₂, ∀ i, HasDerivAt (fun τ ↦ v τ i) (vt t i) t)
    (hw : ∀ t ∈ Set.uIcc t₁ t₂, ∀ i, HasDerivAt (fun τ ↦ w τ i) (wt t i) t)
    (hη : ∀ t ∈ Set.uIcc t₁ t₂, ∀ i, HasDerivAt (fun τ ↦ η τ i) (ηt t i) t)
    (hsol : ∀ t ∈ Set.uIcc t₁ t₂, SatisfiesReflectingSGNAt g lam
      (Dx1 ⊗ₖ (1 : Matrix (Fin Ny) (Fin Ny) ℝ)) ((1 : Matrix (Fin Nx) (Fin Nx) ℝ) ⊗ₖ Dy1)
      (Mx ⊗ₖ My) (tensorBoundaryRestriction Nx Ny) (tensorBoundaryMass Mx My)
      (tensorNormalX Nx Ny) (tensorNormalY Nx Ny)
      b (h t) (u t) (v t) (w t) (η t) (ht t) (ut t) (vt t) (wt t) (ηt t)) :
    discreteMass (Mx ⊗ₖ My) (h t₂) = discreteMass (Mx ⊗ₖ My) (h t₁) ∧
      discreteEnergy g lam (Mx ⊗ₖ My) b (h t₂) (u t₂) (v t₂) (w t₂) (η t₂) =
        discreteEnergy g lam (Mx ⊗ₖ My) b (h t₁) (u t₁) (v t₁) (w t₁) (η t₁) := by
  have hpt := fun t ht ↦ conservation_reflecting_tensor_hasDerivAt hx hMx hy hMy g lam b
    (hh0 t ht) (hh t ht) (hu t ht) (hv t ht) (hw t ht) (hη t ht) (hsol t ht)
  exact ⟨eq_of_uIcc_hasDerivAt_zero (fun t ht ↦ (hpt t ht).1),
    eq_of_uIcc_hasDerivAt_zero (fun t ht ↦ (hpt t ht).2)⟩

/-- Positive-depth specialization (`0 < h t i`) of `conservation_reflecting_tensor`. -/
theorem conservation_reflecting_tensor_of_pos {Nx Ny : ℕ}
    {x : Fin Nx → ℝ} {y : Fin Ny → ℝ}
    {Dx1 Mx : Matrix (Fin Nx) (Fin Nx) ℝ} {Dy1 My : Matrix (Fin Ny) (Fin Ny) ℝ}
    (hx : IsFirstDerivSBPOperator x Dx1 Mx) (hMx : Mx.IsDiag)
    (hy : IsFirstDerivSBPOperator y Dy1 My) (hMy : My.IsDiag)
    (g lam : ℝ) (b : Fin Nx × Fin Ny → ℝ)
    {h u v w η ht ut vt wt ηt : ℝ → Fin Nx × Fin Ny → ℝ} {t₁ t₂ : ℝ}
    (hh_pos : ∀ t ∈ Set.uIcc t₁ t₂, ∀ i, 0 < h t i)
    (hh : ∀ t ∈ Set.uIcc t₁ t₂, ∀ i, HasDerivAt (fun τ ↦ h τ i) (ht t i) t)
    (hu : ∀ t ∈ Set.uIcc t₁ t₂, ∀ i, HasDerivAt (fun τ ↦ u τ i) (ut t i) t)
    (hv : ∀ t ∈ Set.uIcc t₁ t₂, ∀ i, HasDerivAt (fun τ ↦ v τ i) (vt t i) t)
    (hw : ∀ t ∈ Set.uIcc t₁ t₂, ∀ i, HasDerivAt (fun τ ↦ w τ i) (wt t i) t)
    (hη : ∀ t ∈ Set.uIcc t₁ t₂, ∀ i, HasDerivAt (fun τ ↦ η τ i) (ηt t i) t)
    (hsol : ∀ t ∈ Set.uIcc t₁ t₂, SatisfiesReflectingSGNAt g lam
      (Dx1 ⊗ₖ (1 : Matrix (Fin Ny) (Fin Ny) ℝ)) ((1 : Matrix (Fin Nx) (Fin Nx) ℝ) ⊗ₖ Dy1)
      (Mx ⊗ₖ My) (tensorBoundaryRestriction Nx Ny) (tensorBoundaryMass Mx My)
      (tensorNormalX Nx Ny) (tensorNormalY Nx Ny)
      b (h t) (u t) (v t) (w t) (η t) (ht t) (ut t) (vt t) (wt t) (ηt t)) :
    discreteMass (Mx ⊗ₖ My) (h t₂) = discreteMass (Mx ⊗ₖ My) (h t₁) ∧
      discreteEnergy g lam (Mx ⊗ₖ My) b (h t₂) (u t₂) (v t₂) (w t₂) (η t₂) =
        discreteEnergy g lam (Mx ⊗ₖ My) b (h t₁) (u t₁) (v t₁) (w t₁) (η t₁) := by
  exact conservation_reflecting_tensor hx hMx hy hMy g lam b
    (fun t ht i ↦ (hh_pos t ht i).ne') hh hu hv hw hη hsol

/-! ### Local Existence of Smooth Reflecting Semidiscrete Trajectories -/

private lemma contDiffAt_mulVec_coord {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] (A : Matrix ι ι ℝ) {v : E → ι → ℝ} {x₀ : E}
    (hv : ∀ j, ContDiffAt ℝ 1 (fun x ↦ v x j) x₀) (i : ι) :
    ContDiffAt ℝ 1 (fun x ↦ (A *ᵥ v x) i) x₀ := by
  have heq : (fun x ↦ (A *ᵥ v x) i) = fun x ↦ ∑ j : ι, A i j * v x j := by
    ext x; simp [Matrix.mulVec, dotProduct]
  rw [heq]
  exact ContDiffAt.sum fun j _ ↦ contDiffAt_const.mul (hv j)

/-- Local Picard--Lindelöf existence of a smooth positive-depth solution trajectory on
$[-\varepsilon, \varepsilon]$ for the reflecting 2D hyperbolic SGN semidiscretization starting
from any wet-bed initial state $\boldsymbol{h}_0 > 0$. -/
theorem exists_reflecting_sgn_trajectory {ι ιB : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ιB] (g lam : ℝ) (Dx Dy M : Matrix ι ι ℝ) (R : Matrix ιB ι ℝ)
    (B Nx Ny : Matrix ιB ιB ℝ) (b h₀ u₀ v₀ w₀ η₀ : ι → ℝ) (hh₀ : ∀ i, 0 < h₀ i) :
    ∃ (ε : ℝ) (_ : 0 < ε) (h u v w η ht ut vt wt ηt : ℝ → ι → ℝ),
      h 0 = h₀ ∧ u 0 = u₀ ∧ v 0 = v₀ ∧ w 0 = w₀ ∧ η 0 = η₀ ∧
      (∀ t ∈ Set.Icc (-ε) ε, ∀ i, 0 < h t i) ∧
      (∀ t ∈ Set.Icc (-ε) ε,
        (∀ i, HasDerivAt (fun τ ↦ h τ i) (ht t i) t) ∧
        (∀ i, HasDerivAt (fun τ ↦ u τ i) (ut t i) t) ∧
        (∀ i, HasDerivAt (fun τ ↦ v τ i) (vt t i) t) ∧
        (∀ i, HasDerivAt (fun τ ↦ w τ i) (wt t i) t) ∧
        (∀ i, HasDerivAt (fun τ ↦ η τ i) (ηt t i) t) ∧
        SatisfiesReflectingSGNAt g lam Dx Dy M R B Nx Ny b
          (h t) (u t) (v t) (w t) (η t) (ht t) (ut t) (vt t) (wt t) (ηt t)) := by
  let S := Fin 5 → (ι → ℝ)
  let x₀ : S := ![h₀, u₀, v₀, w₀, η₀]
  let f : S → S := fun x ↦
    ![-reflectingContSplit Dx Dy M R B Nx Ny (x 0) (x 1) (x 2),
      fun i ↦ -momentumSplitX g lam Dx Dy b (x 0) (x 1) (x 2) (x 4) i / x 0 i,
      fun i ↦ -momentumSplitY g lam Dx Dy b (x 0) (x 1) (x 2) (x 4) i / x 0 i,
      fun i ↦ (lam * (1 - x 4 i / x 0 i) - verticalMomSplit Dx Dy (x 0) (x 1) (x 2) (x 3) i) /
        x 0 i,
      x 3 - etaTransportSplit Dx Dy b (x 1) (x 2) (x 4)]
  have hp : ∀ (m : Fin 5) (j : ι), ContDiffAt ℝ 1 (fun x : S ↦ x m j) x₀ := fun m j ↦ by fun_prop
  have hx0 : ∀ j : ι, x₀ 0 j ≠ 0 := fun j ↦ (hh₀ j).ne'
  have hx0_sq : ∀ j : ι, (x₀ 0 j) ^ 2 ≠ 0 := fun j ↦ pow_ne_zero 2 (hx0 j)
  have hsw : ∀ (D1 D2 : Matrix ι ι ℝ) (m1 m2 : Fin 5) (i : ι),
      ContDiffAt ℝ 1 (fun x : S ↦ shallowWaterMomSplit g D1 D2 b (x 0) (x m1) (x m2) i) x₀ := by
    intro D1 D2 m1 m2 i
    have hfn : (fun x : S ↦ shallowWaterMomSplit g D1 D2 b (x 0) (x m1) (x m2) i) = fun x ↦
        g * (D1 *ᵥ (x 0 * (x 0 + b))) i - g * (x 0 i + b i) * (D1 *ᵥ x 0) i +
          (1 / 2 : ℝ) * x 0 i * (D1 *ᵥ ((x m1) ^ 2)) i -
          (1 / 2 : ℝ) * (x m1 i) ^ 2 * (D1 *ᵥ x 0) i +
          (1 / 2 : ℝ) * x m1 i * (D1 *ᵥ (x 0 * x m1)) i -
          (1 / 2 : ℝ) * x 0 i * x m1 i * (D1 *ᵥ x m1) i +
          (1 / 2 : ℝ) * (D2 *ᵥ (x 0 * x m1 * x m2)) i -
          (1 / 2 : ℝ) * x m1 i * x m2 i * (D2 *ᵥ x 0) i +
          (1 / 2 : ℝ) * x 0 i * x m2 i * (D2 *ᵥ x m1) i -
          (1 / 2 : ℝ) * x 0 i * x m1 i * (D2 *ᵥ x m2) i := by
      ext x; exact shallowWaterMomSplit_apply g D1 D2 b (x 0) (x m1) (x m2) i
    rw [hfn]
    have c1 := contDiffAt_mulVec_coord D1
      (fun j ↦ (hp 0 j).mul ((hp 0 j).add (contDiffAt_const (c := b j)))) i
    have c2 := contDiffAt_mulVec_coord D1 (fun j ↦ hp 0 j) i
    have c3 := contDiffAt_mulVec_coord D1 (fun j ↦ (hp m1 j).pow 2) i
    have c4 := contDiffAt_mulVec_coord D1 (fun j ↦ (hp 0 j).mul (hp m1 j)) i
    have c5 := contDiffAt_mulVec_coord D1 (fun j ↦ hp m1 j) i
    have c6 := contDiffAt_mulVec_coord D2
      (fun j ↦ ((hp 0 j).mul (hp m1 j)).mul (hp m2 j)) i
    have c7 := contDiffAt_mulVec_coord D2 (fun j ↦ hp 0 j) i
    have c8 := contDiffAt_mulVec_coord D2 (fun j ↦ hp m1 j) i
    have c9 := contDiffAt_mulVec_coord D2 (fun j ↦ hp m2 j) i
    fun_prop
  have hnhs : ∀ (D : Matrix ι ι ℝ) (i : ι),
      ContDiffAt ℝ 1 (fun x : S ↦ nonHydrostaticMomSplit lam D b (x 0) (x 4) i) x₀ := by
    intro D i
    have hfn : (fun x : S ↦ nonHydrostaticMomSplit lam D b (x 0) (x 4) i) = fun x ↦
        (lam / 6 : ℝ) * ((x 4 i) ^ 2 / (x 0 i) ^ 2) * (D *ᵥ x 0) i +
          (lam / 3 : ℝ) * (D *ᵥ x 4) i - (lam / 3 : ℝ) * (x 4 i / x 0 i) * (D *ᵥ x 4) i -
          (lam / 6 : ℝ) * (D *ᵥ ((x 4) ^ 2 / x 0)) i +
          (lam / 2 : ℝ) * (1 - x 4 i / x 0 i) * (D *ᵥ b) i := by
      ext x; exact nonHydrostaticMomSplit_apply lam D b (x 0) (x 4) i
    rw [hfn]
    have d0 := contDiffAt_mulVec_coord D (fun j ↦ hp 0 j) i
    have d4 := contDiffAt_mulVec_coord D (fun j ↦ hp 4 j) i
    have dq := contDiffAt_mulVec_coord D (fun j ↦ ((hp 4 j).pow 2).div (hp 0 j) (hx0 j)) i
    fun_prop (disch := solve | exact hx0 i | exact hx0_sq i)
  have hf_cd : ContDiffAt ℝ 1 f x₀ := by
    rw [contDiffAt_pi]; intro m; rw [contDiffAt_pi]; intro i
    fin_cases m
    · change ContDiffAt ℝ 1 (fun x : S ↦ f x 0 i) x₀
      have hfn : (fun x : S ↦ f x 0 i) = fun x ↦ -(
          (x 1 i * (Dx *ᵥ x 0) i + x 0 i * (Dx *ᵥ x 1) i +
            x 2 i * (Dy *ᵥ x 0) i + x 0 i * (Dy *ᵥ x 2) i) -
          ((M⁻¹ * (Rᵀ * B * Nx * R)) *ᵥ (x 0 * x 1)) i -
          ((M⁻¹ * (Rᵀ * B * Ny * R)) *ᵥ (x 0 * x 2)) i) := by
        ext x; simp [f, reflectingContSplit_def, reflectingSAT_def]
      rw [hfn]
      have d1 := contDiffAt_mulVec_coord Dx (fun j ↦ hp 0 j) i
      have d2 := contDiffAt_mulVec_coord Dx (fun j ↦ hp 1 j) i
      have d3 := contDiffAt_mulVec_coord Dy (fun j ↦ hp 0 j) i
      have d4 := contDiffAt_mulVec_coord Dy (fun j ↦ hp 2 j) i
      have d5 := contDiffAt_mulVec_coord (M⁻¹ * (Rᵀ * B * Nx * R))
        (fun j ↦ (hp 0 j).mul (hp 1 j)) i
      have d6 := contDiffAt_mulVec_coord (M⁻¹ * (Rᵀ * B * Ny * R))
        (fun j ↦ (hp 0 j).mul (hp 2 j)) i
      fun_prop
    · change ContDiffAt ℝ 1 (fun x : S ↦ f x 1 i) x₀
      have hfn : (fun x : S ↦ f x 1 i) = fun x ↦
          -(shallowWaterMomSplit g Dx Dy b (x 0) (x 1) (x 2) i +
            nonHydrostaticMomSplit lam Dx b (x 0) (x 4) i) / x 0 i := by
        ext x; simp [f, momentumSplitX_def]
      rw [hfn]; exact ((hsw Dx Dy 1 2 i).add (hnhs Dx i)).neg.div (hp 0 i) (hx0 i)
    · change ContDiffAt ℝ 1 (fun x : S ↦ f x 2 i) x₀
      have hfn : (fun x : S ↦ f x 2 i) = fun x ↦
          -(shallowWaterMomSplit g Dy Dx b (x 0) (x 2) (x 1) i +
            nonHydrostaticMomSplit lam Dy b (x 0) (x 4) i) / x 0 i := by
        ext x; simp [f, momentumSplitY_def]
      rw [hfn]; exact ((hsw Dy Dx 2 1 i).add (hnhs Dy i)).neg.div (hp 0 i) (hx0 i)
    · change ContDiffAt ℝ 1 (fun x : S ↦ f x 3 i) x₀
      have hfn : (fun x : S ↦ f x 3 i) = fun x ↦ (lam * (1 - x 4 i / x 0 i) -
          ((1 / 2 : ℝ) * (Dx *ᵥ (x 0 * x 1 * x 3)) i +
            (1 / 2 : ℝ) * x 0 i * x 1 i * (Dx *ᵥ x 3) i -
            (1 / 2 : ℝ) * x 1 i * x 3 i * (Dx *ᵥ x 0) i -
            (1 / 2 : ℝ) * x 0 i * x 3 i * (Dx *ᵥ x 1) i +
            (1 / 2 : ℝ) * (Dy *ᵥ (x 0 * x 2 * x 3)) i +
            (1 / 2 : ℝ) * x 0 i * x 2 i * (Dy *ᵥ x 3) i -
            (1 / 2 : ℝ) * x 2 i * x 3 i * (Dy *ᵥ x 0) i -
            (1 / 2 : ℝ) * x 0 i * x 3 i * (Dy *ᵥ x 2) i)) / x 0 i := by
        ext x; simp [f, verticalMomSplit_apply]
      rw [hfn]
      have w1 := contDiffAt_mulVec_coord Dx (fun j ↦ ((hp 0 j).mul (hp 1 j)).mul (hp 3 j)) i
      have w2 := contDiffAt_mulVec_coord Dx (fun j ↦ hp 3 j) i
      have w3 := contDiffAt_mulVec_coord Dx (fun j ↦ hp 0 j) i
      have w4 := contDiffAt_mulVec_coord Dx (fun j ↦ hp 1 j) i
      have w5 := contDiffAt_mulVec_coord Dy (fun j ↦ ((hp 0 j).mul (hp 2 j)).mul (hp 3 j)) i
      have w6 := contDiffAt_mulVec_coord Dy (fun j ↦ hp 3 j) i
      have w7 := contDiffAt_mulVec_coord Dy (fun j ↦ hp 0 j) i
      have w8 := contDiffAt_mulVec_coord Dy (fun j ↦ hp 2 j) i
      fun_prop (disch := exact hx0 i)
    · change ContDiffAt ℝ 1 (fun x : S ↦ f x 4 i) x₀
      have hfn : (fun x : S ↦ f x 4 i) = fun x ↦ x 3 i -
          (x 1 i * (Dx *ᵥ x 4) i + x 2 i * (Dy *ᵥ x 4) i +
            (3 / 2 : ℝ) * x 1 i * (Dx *ᵥ b) i + (3 / 2 : ℝ) * x 2 i * (Dy *ᵥ b) i) := by
        ext x; simp [f, etaTransportSplit_apply]
      rw [hfn]
      have e1 := contDiffAt_mulVec_coord Dx (fun j ↦ hp 4 j) i
      have e2 := contDiffAt_mulVec_coord Dy (fun j ↦ hp 4 j) i
      fun_prop
  obtain ⟨ε₁, hε₁, a, r, L, K, hr, hPL⟩ := IsPicardLindelof.of_contDiffAt_one hf_cd
  obtain ⟨α, hα0, hα_deriv⟩ :=
    (hPL 0).exists_eq_forall_mem_Icc_hasDerivWithinAt (Metric.mem_closedBall_self hr.le)
  have hα_cont0 : ContinuousAt α 0 :=
    ((hα_deriv 0 ⟨by linarith, by linarith⟩).hasDerivAt
      (Icc_mem_nhds (by linarith) (by linarith))).continuousAt
  have hopen_pos : IsOpen {x : S | ∀ i : ι, 0 < x 0 i} := by
    rw [show {x : S | ∀ i : ι, 0 < x 0 i} = ⋂ i : ι, {x : S | 0 < x 0 i} by ext; simp]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_lt continuous_const ((continuous_apply i).comp (continuous_apply 0))
  have hnhds : ({t : ℝ | ∀ i : ι, 0 < α t 0 i} ∩ Set.Ioo (-ε₁) ε₁) ∈ nhds (0 : ℝ) :=
    Filter.inter_mem (hα_cont0.preimage_mem_nhds (hopen_pos.mem_nhds (by rw [hα0]; exact hh₀)))
      (Ioo_mem_nhds (by linarith) (by linarith))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  have hmem_ball : ∀ t ∈ Set.Icc (-(δ / 2)) (δ / 2), t ∈ Metric.ball (0 : ℝ) δ := fun t ht ↦ by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨δ / 2, by linarith,
    fun t ↦ α t 0, fun t ↦ α t 1, fun t ↦ α t 2, fun t ↦ α t 3, fun t ↦ α t 4,
    fun t ↦ f (α t) 0, fun t ↦ f (α t) 1, fun t ↦ f (α t) 2,
    fun t ↦ f (α t) 3, fun t ↦ f (α t) 4,
    congr_fun hα0 0, congr_fun hα0 1, congr_fun hα0 2, congr_fun hα0 3, congr_fun hα0 4,
    fun t ht i ↦ (hball (hmem_ball t ht)).1 i, fun t ht ↦ ?_⟩
  obtain ⟨hpos_t, hIoo_t⟩ := hball (hmem_ball t ht)
  have hderiv_t : HasDerivAt α (f (α t)) t :=
    (hα_deriv t ⟨by linarith [hIoo_t.1], by linarith [hIoo_t.2]⟩).hasDerivAt
      (Icc_mem_nhds (by linarith [hIoo_t.1]) (by linarith [hIoo_t.2]))
  have hcoord : ∀ (m : Fin 5) (i : ι), HasDerivAt (fun τ ↦ α τ m i) (f (α t) m i) t :=
    fun m i ↦ by
      let L : S →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ι → ℝ) m)
      exact L.hasFDerivAt.comp_hasDerivAt t hderiv_t
  refine ⟨hcoord 0, hcoord 1, hcoord 2, hcoord 3, hcoord 4, ?_⟩
  rw [satisfiesReflectingSGNAt_iff]
  refine ⟨by ext i; simp [f], ?_, ?_, ?_, by ext i; simp [f]⟩
  · ext i; have := (hpos_t i).ne'
    change α t 0 i * (-momentumSplitX g lam Dx Dy b (α t 0) (α t 1) (α t 2) (α t 4) i /
      α t 0 i) + momentumSplitX g lam Dx Dy b (α t 0) (α t 1) (α t 2) (α t 4) i = 0
    field_simp; ring
  · ext i; have := (hpos_t i).ne'
    change α t 0 i * (-momentumSplitY g lam Dx Dy b (α t 0) (α t 1) (α t 2) (α t 4) i /
      α t 0 i) + momentumSplitY g lam Dx Dy b (α t 0) (α t 1) (α t 2) (α t 4) i = 0
    field_simp; ring
  · ext i; have := (hpos_t i).ne'
    change α t 0 i * ((lam * (1 - α t 4 i / α t 0 i) -
      verticalMomSplit Dx Dy (α t 0) (α t 1) (α t 2) (α t 3) i) / α t 0 i) +
      verticalMomSplit Dx Dy (α t 0) (α t 1) (α t 2) (α t 3) i =
      lam * (1 - α t 4 i / α t 0 i)
    field_simp; ring

/-- Local existence of a smooth positive-depth reflecting 2D hyperbolic SGN trajectory that
conserves discrete water mass and discrete total energy on $[-\varepsilon, \varepsilon]$ under a
multidimensional SBP operator with diagonal mass matrix $M$ and diagonal lifted boundary
operators. -/
theorem exists_conserving_reflecting_sgn_trajectory {ι ιB : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ιB] [DecidableEq ιB]
    {Ω : Set (Fin 2 → ℝ)} {σ : Measure (Fin 2 → ℝ)} {nOut : (Fin 2 → ℝ) → Fin 2 → ℝ}
    {p : ℕ} {X : ι → Fin 2 → ℝ} {XB : ιB → Fin 2 → ℝ} {nB : ιB → Fin 2 → ℝ}
    {Dx Dy M : Matrix ι ι ℝ} {R : Matrix ιB ι ℝ} {B Nx Ny : Matrix ιB ιB ℝ}
    (hSBP : IsMultidimSBPOperator Ω σ nOut p X XB nB ![Dx, Dy] M R B ![Nx, Ny])
    (hM : M.IsDiag) (hEx : (Rᵀ * B * Nx * R).IsDiag) (hEy : (Rᵀ * B * Ny * R).IsDiag)
    (g lam : ℝ) (b h₀ u₀ v₀ w₀ η₀ : ι → ℝ) (hh₀ : ∀ i, 0 < h₀ i) :
    ∃ (ε : ℝ) (_ : 0 < ε) (h u v w η ht ut vt wt ηt : ℝ → ι → ℝ),
      h 0 = h₀ ∧ u 0 = u₀ ∧ v 0 = v₀ ∧ w 0 = w₀ ∧ η 0 = η₀ ∧
      (∀ t ∈ Set.Icc (-ε) ε, ∀ i, 0 < h t i) ∧
      (∀ t ∈ Set.Icc (-ε) ε,
        (∀ i, HasDerivAt (fun τ ↦ h τ i) (ht t i) t) ∧
        (∀ i, HasDerivAt (fun τ ↦ u τ i) (ut t i) t) ∧
        (∀ i, HasDerivAt (fun τ ↦ v τ i) (vt t i) t) ∧
        (∀ i, HasDerivAt (fun τ ↦ w τ i) (wt t i) t) ∧
        (∀ i, HasDerivAt (fun τ ↦ η τ i) (ηt t i) t) ∧
        SatisfiesReflectingSGNAt g lam Dx Dy M R B Nx Ny b
          (h t) (u t) (v t) (w t) (η t) (ht t) (ut t) (vt t) (wt t) (ηt t)) ∧
      (∀ t ∈ Set.Icc (-ε) ε,
        discreteMass M (h t) = discreteMass M h₀ ∧
          discreteEnergy g lam M b (h t) (u t) (v t) (w t) (η t) =
            discreteEnergy g lam M b h₀ u₀ v₀ w₀ η₀) := by
  obtain ⟨ε, hε, h, u, v, w, η, ht, ut, vt, wt, ηt, hh0, hu0, hv0, hw0, hη0, hpos, htraj⟩ :=
    exists_reflecting_sgn_trajectory g lam Dx Dy M R B Nx Ny b h₀ u₀ v₀ w₀ η₀ hh₀
  refine ⟨ε, hε, h, u, v, w, η, ht, ut, vt, wt, ηt,
    hh0, hu0, hv0, hw0, hη0, hpos, htraj, fun t ht_mem ↦ ?_⟩
  have hsub : Set.uIcc 0 t ⊆ Set.Icc (-ε) ε := fun τ hτ ↦ by
    rcases Set.mem_uIcc.mp hτ with ⟨_, _⟩ | ⟨_, _⟩ <;>
      exact ⟨by linarith [ht_mem.1], by linarith [ht_mem.2]⟩
  have hcons := conservation_reflecting_of_pos hSBP hM hEx hEy g lam b
    (fun τ hτ ↦ hpos τ (hsub hτ)) (fun τ hτ ↦ (htraj τ (hsub hτ)).1)
    (fun τ hτ ↦ (htraj τ (hsub hτ)).2.1) (fun τ hτ ↦ (htraj τ (hsub hτ)).2.2.1)
    (fun τ hτ ↦ (htraj τ (hsub hτ)).2.2.2.1) (fun τ hτ ↦ (htraj τ (hsub hτ)).2.2.2.2.1)
    (fun τ hτ ↦ (htraj τ (hsub hτ)).2.2.2.2.2)
  rwa [hh0, hu0, hv0, hw0, hη0] at hcons

/-- Unconditional local existence of a smooth positive-depth reflecting 2D hyperbolic SGN
trajectory conserving discrete water mass and discrete total energy on
$[-\varepsilon, \varepsilon]$ for any 2D Kronecker tensor-product SBP operator with diagonal 1D
mass matrices $M_x, M_y$. -/
theorem exists_conserving_reflecting_sgn_trajectory_tensor {Nx Ny : ℕ}
    {x : Fin Nx → ℝ} {y : Fin Ny → ℝ}
    {Dx1 Mx : Matrix (Fin Nx) (Fin Nx) ℝ} {Dy1 My : Matrix (Fin Ny) (Fin Ny) ℝ}
    (hx : IsFirstDerivSBPOperator x Dx1 Mx) (hMx : Mx.IsDiag)
    (hy : IsFirstDerivSBPOperator y Dy1 My) (hMy : My.IsDiag)
    (g lam : ℝ) (b h₀ u₀ v₀ w₀ η₀ : Fin Nx × Fin Ny → ℝ) (hh₀ : ∀ i, 0 < h₀ i) :
    ∃ (ε : ℝ) (_ : 0 < ε) (h u v w η ht ut vt wt ηt : ℝ → Fin Nx × Fin Ny → ℝ),
      h 0 = h₀ ∧ u 0 = u₀ ∧ v 0 = v₀ ∧ w 0 = w₀ ∧ η 0 = η₀ ∧
      (∀ t ∈ Set.Icc (-ε) ε, ∀ i, 0 < h t i) ∧
      (∀ t ∈ Set.Icc (-ε) ε,
        (∀ i, HasDerivAt (fun τ ↦ h τ i) (ht t i) t) ∧
        (∀ i, HasDerivAt (fun τ ↦ u τ i) (ut t i) t) ∧
        (∀ i, HasDerivAt (fun τ ↦ v τ i) (vt t i) t) ∧
        (∀ i, HasDerivAt (fun τ ↦ w τ i) (wt t i) t) ∧
        (∀ i, HasDerivAt (fun τ ↦ η τ i) (ηt t i) t) ∧
        SatisfiesReflectingSGNAt g lam
          (Dx1 ⊗ₖ (1 : Matrix (Fin Ny) (Fin Ny) ℝ)) ((1 : Matrix (Fin Nx) (Fin Nx) ℝ) ⊗ₖ Dy1)
          (Mx ⊗ₖ My) (tensorBoundaryRestriction Nx Ny) (tensorBoundaryMass Mx My)
          (tensorNormalX Nx Ny) (tensorNormalY Nx Ny)
          b (h t) (u t) (v t) (w t) (η t) (ht t) (ut t) (vt t) (wt t) (ηt t)) ∧
      (∀ t ∈ Set.Icc (-ε) ε,
        discreteMass (Mx ⊗ₖ My) (h t) = discreteMass (Mx ⊗ₖ My) h₀ ∧
          discreteEnergy g lam (Mx ⊗ₖ My) b (h t) (u t) (v t) (w t) (η t) =
            discreteEnergy g lam (Mx ⊗ₖ My) b h₀ u₀ v₀ w₀ η₀) := by
  obtain ⟨ε, hε, h, u, v, w, η, ht, ut, vt, wt, ηt, hh0, hu0, hv0, hw0, hη0, hpos, htraj⟩ :=
    exists_reflecting_sgn_trajectory g lam
      (Dx1 ⊗ₖ (1 : Matrix (Fin Ny) (Fin Ny) ℝ)) ((1 : Matrix (Fin Nx) (Fin Nx) ℝ) ⊗ₖ Dy1)
      (Mx ⊗ₖ My) (tensorBoundaryRestriction Nx Ny) (tensorBoundaryMass Mx My)
      (tensorNormalX Nx Ny) (tensorNormalY Nx Ny) b h₀ u₀ v₀ w₀ η₀ hh₀
  refine ⟨ε, hε, h, u, v, w, η, ht, ut, vt, wt, ηt,
    hh0, hu0, hv0, hw0, hη0, hpos, htraj, fun t ht_mem ↦ ?_⟩
  have hsub : Set.uIcc 0 t ⊆ Set.Icc (-ε) ε := fun τ hτ ↦ by
    rcases Set.mem_uIcc.mp hτ with ⟨_, _⟩ | ⟨_, _⟩ <;>
      exact ⟨by linarith [ht_mem.1], by linarith [ht_mem.2]⟩
  have hcons := conservation_reflecting_tensor_of_pos hx hMx hy hMy g lam b
    (fun τ hτ ↦ hpos τ (hsub hτ)) (fun τ hτ ↦ (htraj τ (hsub hτ)).1)
    (fun τ hτ ↦ (htraj τ (hsub hτ)).2.1) (fun τ hτ ↦ (htraj τ (hsub hτ)).2.2.1)
    (fun τ hτ ↦ (htraj τ (hsub hτ)).2.2.2.1) (fun τ hτ ↦ (htraj τ (hsub hτ)).2.2.2.2.1)
    (fun τ hτ ↦ (htraj τ (hsub hτ)).2.2.2.2.2)
  rwa [hh0, hu0, hv0, hw0, hη0] at hcons

end Papers.arxiv_2601_02540
