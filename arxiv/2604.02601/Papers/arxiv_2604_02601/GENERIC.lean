module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Sur Richard Park, Auroni Huque Hashim,
   Siu Wun Cheung, Youngsoo Choi, Yeonjong Shin, "WGFINNs: Weak formulation-based GENERIC
   formalism informed neural networks", arXiv:2604.02601 (v2), https://arxiv.org/abs/2604.02601.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.FinCases

/-!
# GENERIC Formalism, GFINNs Degeneracy Theorem, and Thermodynamic Laws

Formalizes the GENERIC framework, Euclidean coordinate gradients, Fréchet chain-rule proofs of the
first and second laws of thermodynamics, affine calibration invariance, Theorem 2.2
(`Setup.tex:394-397`), the GFINNs architecture, and concrete 3D intended-domain non-vacuity
witnesses from Section 2.3 and Appendix B.1 of arXiv:2604.02601v2 under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2604_02601.coordGrad`, `Papers.arxiv_2604_02601.fderiv_eq_dotProduct_coordGrad`,
  `Papers.arxiv_2604_02601.hasDerivAt_comp_coordGrad`: coordinate gradient and chain rule.
- `Papers.arxiv_2604_02601.GENERICSystem`: canonical GENERIC system (`Matrix.PosSemidef`).
- `Papers.arxiv_2604_02601.GENERICSystem.firstLaw_hasDerivAt_energy`,
  `Papers.arxiv_2604_02601.GENERICSystem.firstLaw_energy_const`,
  `Papers.arxiv_2604_02601.GENERICSystem.secondLaw_hasDerivAt_entropy`,
  `Papers.arxiv_2604_02601.GENERICSystem.secondLaw_deriv_entropy_nonneg`,
  `Papers.arxiv_2604_02601.GENERICSystem.secondLaw_entropy_monotone`: first and second laws.
- `Papers.arxiv_2604_02601.GENERICSystem.affineScale`,
  `Papers.arxiv_2604_02601.GENERICSystem.affineScale_vectorField`: affine calibration invariance.
- `Papers.arxiv_2604_02601.skewQMatrix`, `Papers.arxiv_2604_02601.thm_skewQ`,
  `Papers.arxiv_2604_02601.gfinnPoissonMatrix`, `Papers.arxiv_2604_02601.gfinnFrictionMatrix`,
  `Papers.arxiv_2604_02601.gfinnGENERICSystem`: Theorem 2.2 and GFINN matrices.
- `Papers.arxiv_2604_02601.dampedOscillatorGENERICSystem`,
  `Papers.arxiv_2604_02601.dampedHarmonicGENERICSystem`,
  `Papers.arxiv_2604_02601.gfinnNonvacuityExample`: intended-domain non-vacuity witnesses for
  `GENERICSystem` and `gfinnGENERICSystem`.

## Source correspondence

- Section 2.3 (`Setup.tex:369-410`): `coordGrad`, `GENERICSystem`, thermodynamic laws, `thm_skewQ`,
  `gfinnPoissonMatrix`, `gfinnFrictionMatrix`, `gfinnGENERICSystem`, and non-vacuity witnesses.
- Appendix B.1 (`Appendix.tex:337-340`): `GENERICSystem.affineScale`, `affineScale_vectorField`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2604_02601

/-! ### 1. Euclidean Coordinate Gradient and Chain Rule -/

/-- Euclidean coordinate gradient $(\nabla h(\mathbf{x}))_j = D h(\mathbf{x})[e_j]$. -/
noncomputable def coordGrad {d : ℕ} (h : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  fun j ↦ fderiv ℝ h x (Pi.single j 1)

theorem coordGrad_def {d : ℕ} (h : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    coordGrad h x = fun j ↦ fderiv ℝ h x (Pi.single j 1) := by rfl

@[simp]
theorem coordGrad_apply {d : ℕ} (h : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) (j : Fin d) :
    coordGrad h x j = fderiv ℝ h x (Pi.single j 1) := by rfl

private theorem pi_eq_sum_single {d : ℕ} (v : Fin d → ℝ) :
    v = ∑ j : Fin d, v j • Pi.single j (1 : ℝ) := by
  ext k; simp [Finset.sum_apply, Pi.single_apply]

/-- The Fréchet derivative acts as the dot product $D h(\mathbf{x})[\mathbf{v}] =
\nabla h(\mathbf{x}) \cdot \mathbf{v}$. -/
theorem fderiv_eq_dotProduct_coordGrad {d : ℕ} (h : (Fin d → ℝ) → ℝ) (x v : Fin d → ℝ) :
    fderiv ℝ h x v = coordGrad h x ⬝ᵥ v := by
  conv_lhs => rw [pi_eq_sum_single v]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, dotProduct, coordGrad_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Fréchet chain rule in coordinate-gradient form along a differentiable curve. -/
theorem hasDerivAt_comp_coordGrad {d : ℕ} {h : (Fin d → ℝ) → ℝ} {x : ℝ → (Fin d → ℝ)}
    {v : Fin d → ℝ} {t : ℝ} (hh : DifferentiableAt ℝ h (x t)) (hx : HasDerivAt x v t) :
    HasDerivAt (fun s ↦ h (x s)) (coordGrad h (x t) ⬝ᵥ v) t := by
  have hcomp : HasDerivAt (h ∘ x) (fderiv ℝ h (x t) v) t := hh.hasFDerivAt.comp_hasDerivAt t hx
  rwa [fderiv_eq_dotProduct_coordGrad h (x t) v] at hcomp

/-- Coordinate gradient of an affine rescaling $a h + b$ of a differentiable function $h$. -/
theorem coordGrad_affine {d : ℕ} {h : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hh : DifferentiableAt ℝ h x) (a b : ℝ) :
    coordGrad (fun y ↦ a * h y + b) x = a • coordGrad h x := by
  ext j
  have hf : HasFDerivAt (fun y ↦ a * h y + b) (a • fderiv ℝ h x) x :=
    (hh.hasFDerivAt.const_mul a).add_const b
  simp [coordGrad_apply, hf.fderiv]

/-- Evaluating the coordinate gradient from an explicit Fréchet derivative. -/
theorem coordGrad_eq_of_hasFDerivAt {d : ℕ} {h : (Fin d → ℝ) → ℝ} {L : (Fin d → ℝ) →L[ℝ] ℝ}
    {x : Fin d → ℝ} (hL : HasFDerivAt h L x) :
    coordGrad h x = fun j ↦ L (Pi.single j 1) := by
  ext j; simp [coordGrad_apply, hL.fderiv]

/-! ### 2. Skew-Symmetric Quadratic Forms and Canonical GENERIC Structure -/

/-- A skew-symmetric matrix $A$ ($A^\top = -A$) satisfies $\mathbf{v}^\top A \mathbf{v} = 0$. -/
theorem dotProduct_mulVec_of_skewSymmetric {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.transpose = -A) (v : Fin d → ℝ) : v ⬝ᵥ A.mulVec v = 0 := by
  have h1 : v ⬝ᵥ A.mulVec v = -(v ⬝ᵥ A.mulVec v) := calc
    v ⬝ᵥ A.mulVec v = (v ᵥ* A) ⬝ᵥ v := Matrix.dotProduct_mulVec v A v
    _ = A.transpose.mulVec v ⬝ᵥ v := by rw [Matrix.mulVec_transpose]
    _ = -(v ⬝ᵥ A.mulVec v) := by rw [hA, Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm]
  linarith

/-- Canonical GENERIC system on $\mathbb{R}^d$ with differentiable scalar $E, S$, skew-symmetric
$L$, positive semi-definite $M$ (`Matrix.PosSemidef`), and degeneracy conditions. -/
@[ext]
structure GENERICSystem (d : ℕ) where
  /-- Total energy functional $E : \mathbb{R}^d \to \mathbb{R}$. -/
  E : (Fin d → ℝ) → ℝ
  /-- Entropy functional $S : \mathbb{R}^d \to \mathbb{R}$. -/
  S : (Fin d → ℝ) → ℝ
  /-- Global differentiability of the total energy $E$. -/
  E_diff : Differentiable ℝ E
  /-- Global differentiability of the entropy $S$. -/
  S_diff : Differentiable ℝ S
  /-- Poisson matrix field $L : \mathbb{R}^d \to \mathbb{R}^{d \times d}$. -/
  L : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ
  /-- Friction matrix field $M : \mathbb{R}^d \to \mathbb{R}^{d \times d}$. -/
  M : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ
  /-- Skew-symmetry of the Poisson matrix: $L(\mathbf{x})^\top = -L(\mathbf{x})$. -/
  L_skew : ∀ x, (L x).transpose = -L x
  /-- Positive semi-definiteness (and symmetry) of the friction matrix $M(\mathbf{x})$. -/
  M_psd : ∀ x, (M x).PosSemidef
  /-- Entropy degeneracy condition: $L(\mathbf{x})\nabla S(\mathbf{x}) = \mathbf{0}$. -/
  degeneracy_S : ∀ x, (L x).mulVec (coordGrad S x) = 0
  /-- Energy degeneracy condition: $M(\mathbf{x})\nabla E(\mathbf{x}) = \mathbf{0}$. -/
  degeneracy_E : ∀ x, (M x).mulVec (coordGrad E x) = 0

/-- Symmetry of the friction matrix $M(\mathbf{x})^\top = M(\mathbf{x})$. -/
theorem GENERICSystem.M_symm {d : ℕ} (sys : GENERICSystem d) (x : Fin d → ℝ) :
    (sys.M x).transpose = sys.M x := by
  simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (sys.M_psd x).isHermitian

/-- Nonnegativity of the friction quadratic form $\mathbf{v}^\top M(\mathbf{x}) \mathbf{v} \ge 0$.
-/
theorem GENERICSystem.M_quadForm_nonneg {d : ℕ} (sys : GENERICSystem d) (x v : Fin d → ℝ) :
    0 ≤ v ⬝ᵥ (sys.M x).mulVec v := by simpa using (sys.M_psd x).dotProduct_mulVec_nonneg v

/-- GENERIC vector field $\mathbf{f}(\mathbf{x}) = L(\mathbf{x})\nabla E(\mathbf{x}) +
M(\mathbf{x})\nabla S(\mathbf{x})$. -/
noncomputable def GENERICSystem.vectorField {d : ℕ} (sys : GENERICSystem d) (x : Fin d → ℝ) :
    Fin d → ℝ :=
  (sys.L x).mulVec (coordGrad sys.E x) + (sys.M x).mulVec (coordGrad sys.S x)

theorem GENERICSystem.vectorField_def {d : ℕ} (sys : GENERICSystem d) (x : Fin d → ℝ) :
    sys.vectorField x =
      (sys.L x).mulVec (coordGrad sys.E x) + (sys.M x).mulVec (coordGrad sys.S x) := by rfl

@[simp]
theorem GENERICSystem.vectorField_apply {d : ℕ} (sys : GENERICSystem d) (x : Fin d → ℝ)
    (i : Fin d) :
    sys.vectorField x i =
      (sys.L x).mulVec (coordGrad sys.E x) i + (sys.M x).mulVec (coordGrad sys.S x) i := by rfl

/-! ### 3. First and Second Laws of Thermodynamics and Affine Calibration Invariance -/

/-- First Law of Thermodynamics (algebraic): $\nabla E(\mathbf{x}) \cdot \mathbf{f}(\mathbf{x}) =
0$. -/
theorem GENERICSystem.firstLaw_orthogonality {d : ℕ} (sys : GENERICSystem d) (x : Fin d → ℝ) :
    coordGrad sys.E x ⬝ᵥ sys.vectorField x = 0 := by
  rw [GENERICSystem.vectorField_def, dotProduct_add]
  have h1 := dotProduct_mulVec_of_skewSymmetric (sys.L_skew x) (coordGrad sys.E x)
  have h2 : coordGrad sys.E x ⬝ᵥ (sys.M x).mulVec (coordGrad sys.S x) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, sys.M_symm x, sys.degeneracy_E x,
      zero_dotProduct]
  linarith

/-- First Law along trajectories (Fréchet chain rule): $\frac{d}{dt} E(\mathbf{x}(t)) = 0$. -/
theorem GENERICSystem.firstLaw_hasDerivAt_energy {d : ℕ} (sys : GENERICSystem d)
    {x : ℝ → (Fin d → ℝ)} {t : ℝ} (hx : HasDerivAt x (sys.vectorField (x t)) t) :
    HasDerivAt (fun s ↦ sys.E (x s)) 0 t := by
  have h := hasDerivAt_comp_coordGrad (sys.E_diff (x t)) hx
  rwa [sys.firstLaw_orthogonality (x t)] at h

/-- Energy conservation on $[0, T]$: $E(\mathbf{x}(t)) = E(\mathbf{x}(0))$ for $t \in [0, T]$. -/
theorem GENERICSystem.firstLaw_energy_const {d : ℕ} (sys : GENERICSystem d)
    {x : ℝ → (Fin d → ℝ)} {T : ℝ}
    (hx : ∀ s ∈ Set.Icc 0 T, HasDerivAt x (sys.vectorField (x s)) s)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) : sys.E (x t) = sys.E (x 0) := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rfl
  · have hcont : ContinuousOn (fun s ↦ sys.E (x s)) (Set.Icc 0 t) := fun s hs ↦
      (sys.firstLaw_hasDerivAt_energy
        (hx s ⟨hs.1, hs.2.trans ht.2⟩)).continuousAt.continuousWithinAt
    have hdiff : ∀ s ∈ Set.Ioo 0 t, HasDerivAt (fun u ↦ sys.E (x u)) ((fun _ : ℝ ↦ (0 : ℝ)) s) s :=
      fun s hs ↦ sys.firstLaw_hasDerivAt_energy (hx s ⟨hs.1.le, hs.2.le.trans ht.2⟩)
    obtain ⟨_, _, hc⟩ := exists_hasDerivAt_eq_slope (fun s ↦ sys.E (x s))
      (fun _ : ℝ ↦ (0 : ℝ)) ht_pos hcont hdiff
    rw [sub_zero, eq_comm, div_eq_zero_iff] at hc
    exact sub_eq_zero.mp (hc.resolve_right ht_pos.ne')

/-- Reduction $\nabla S(\mathbf{x}) \cdot \mathbf{f}(\mathbf{x}) = \nabla S(\mathbf{x})^\top
M(\mathbf{x}) \nabla S(\mathbf{x})$. -/
theorem GENERICSystem.gradS_dot_vectorField {d : ℕ} (sys : GENERICSystem d) (x : Fin d → ℝ) :
    coordGrad sys.S x ⬝ᵥ sys.vectorField x =
      coordGrad sys.S x ⬝ᵥ (sys.M x).mulVec (coordGrad sys.S x) := by
  rw [GENERICSystem.vectorField_def, dotProduct_add]
  have h1 : coordGrad sys.S x ⬝ᵥ (sys.L x).mulVec (coordGrad sys.E x) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, sys.L_skew x, Matrix.neg_mulVec,
      sys.degeneracy_S x, neg_zero, zero_dotProduct]
  linarith

/-- Second Law (algebraic): $\nabla S(\mathbf{x})^\top \mathbf{f}(\mathbf{x}) \ge 0$. -/
theorem GENERICSystem.secondLaw_nonneg {d : ℕ} (sys : GENERICSystem d) (x : Fin d → ℝ) :
    0 ≤ coordGrad sys.S x ⬝ᵥ sys.vectorField x := by
  rw [sys.gradS_dot_vectorField x]; exact sys.M_quadForm_nonneg x (coordGrad sys.S x)

/-- Second Law (Fréchet chain rule): $\frac{d}{dt} S(\mathbf{x}(t)) = \nabla S(\mathbf{x}(t))^\top
M(\mathbf{x}(t)) \nabla S(\mathbf{x}(t))$. -/
theorem GENERICSystem.secondLaw_hasDerivAt_entropy {d : ℕ} (sys : GENERICSystem d)
    {x : ℝ → (Fin d → ℝ)} {t : ℝ} (hx : HasDerivAt x (sys.vectorField (x t)) t) :
    HasDerivAt (fun s ↦ sys.S (x s))
      (coordGrad sys.S (x t) ⬝ᵥ (sys.M (x t)).mulVec (coordGrad sys.S (x t))) t := by
  have h := hasDerivAt_comp_coordGrad (sys.S_diff (x t)) hx
  rwa [sys.gradS_dot_vectorField (x t)] at h

/-- Second Law along trajectories: $\frac{d}{dt} S(\mathbf{x}(t)) \ge 0$. -/
theorem GENERICSystem.secondLaw_deriv_entropy_nonneg {d : ℕ} (sys : GENERICSystem d)
    {x : ℝ → (Fin d → ℝ)} {t : ℝ} (hx : HasDerivAt x (sys.vectorField (x t)) t) :
    0 ≤ deriv (fun s ↦ sys.S (x s)) t := by
  rw [(sys.secondLaw_hasDerivAt_entropy hx).deriv]
  exact sys.M_quadForm_nonneg (x t) (coordGrad sys.S (x t))

/-- Monotonicity of entropy on $[0, T]$: $S(\mathbf{x}(t_1)) \le S(\mathbf{x}(t_2))$ for
$t_1 \le t_2$. -/
theorem GENERICSystem.secondLaw_entropy_monotone {d : ℕ} (sys : GENERICSystem d)
    {x : ℝ → (Fin d → ℝ)} {T : ℝ}
    (hx : ∀ s ∈ Set.Icc 0 T, HasDerivAt x (sys.vectorField (x s)) s)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Icc 0 T) (ht₂ : t₂ ∈ Set.Icc 0 T) (hle : t₁ ≤ t₂) :
    sys.S (x t₁) ≤ sys.S (x t₂) := by
  have hmono : MonotoneOn (fun s ↦ sys.S (x s)) (Set.Icc 0 T) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 T)
      (fun s hs ↦ (sys.secondLaw_hasDerivAt_entropy (hx s hs)).continuousAt.continuousWithinAt)
      (fun s hs ↦ (sys.secondLaw_hasDerivAt_entropy
        (hx s (interior_subset hs))).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ sys.secondLaw_deriv_entropy_nonneg (hx s (interior_subset hs)))
  exact hmono ht₁ ht₂ hle

/-- Full affine calibration (Appendix B): $\tilde{E} = a E + b$, $\tilde{S} = c S +
d_{\mathrm{shift}}$ ($c > 0$), $\tilde{L} = a^{-1} L$, $\tilde{M} = c^{-1} M$. -/
noncomputable def GENERICSystem.affineScale {d : ℕ} (sys : GENERICSystem d)
    (a b c d_shift : ℝ) (hc : 0 < c) : GENERICSystem d where
  E := fun x ↦ a * sys.E x + b
  S := fun x ↦ c * sys.S x + d_shift
  E_diff := (sys.E_diff.const_mul a).add_const b
  S_diff := (sys.S_diff.const_mul c).add_const d_shift
  L := fun x ↦ a⁻¹ • sys.L x
  M := fun x ↦ c⁻¹ • sys.M x
  L_skew := fun x ↦ by rw [Matrix.transpose_smul, sys.L_skew x, smul_neg]
  M_psd := fun x ↦ by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_smul,
        sys.M_symm x]
    · simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, star_trivial]
      exact mul_nonneg (inv_nonneg.mpr hc.le) (sys.M_quadForm_nonneg x v)
  degeneracy_S := fun x ↦ by
    rw [coordGrad_affine (sys.S_diff x) c d_shift, Matrix.smul_mulVec, Matrix.mulVec_smul,
      sys.degeneracy_S x, smul_zero, smul_zero]
  degeneracy_E := fun x ↦ by
    rw [coordGrad_affine (sys.E_diff x) a b, Matrix.smul_mulVec, Matrix.mulVec_smul,
      sys.degeneracy_E x, smul_zero, smul_zero]

/-- Affine calibration invariance: for $a \ne 0$ and $c > 0$, the calibrated GENERIC system
generates the exact same vector field. -/
theorem GENERICSystem.affineScale_vectorField {d : ℕ} (sys : GENERICSystem d)
    {a c : ℝ} (b d_shift : ℝ) (ha : a ≠ 0) (hc : 0 < c) (x : Fin d → ℝ) :
    (sys.affineScale a b c d_shift hc).vectorField x = sys.vectorField x := by
  simp only [GENERICSystem.vectorField_def, GENERICSystem.affineScale]
  rw [coordGrad_affine (sys.E_diff x) a b, coordGrad_affine (sys.S_diff x) c d_shift]
  simp only [Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ ha,
    mul_inv_cancel₀ hc.ne', one_smul]

/-! ### 4. Theorem 2.2 (Skew-Symmetric Degeneracy) and GFINNs Architecture -/

/-- Matrix-valued function $Q_h(\mathbf{x})$ with $i$-th row $(A_i \nabla h(\mathbf{x}))^\top$. -/
noncomputable def skewQMatrix {M_dim d : ℕ} (A : Fin M_dim → Matrix (Fin d) (Fin d) ℝ)
    (h : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : Matrix (Fin M_dim) (Fin d) ℝ :=
  Matrix.of (fun i j ↦ (A i).mulVec (coordGrad h x) j)

theorem skewQMatrix_def {M_dim d : ℕ} (A : Fin M_dim → Matrix (Fin d) (Fin d) ℝ)
    (h : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    skewQMatrix A h x = Matrix.of (fun i j ↦ (A i).mulVec (coordGrad h x) j) := by rfl

@[simp]
theorem skewQMatrix_apply {M_dim d : ℕ} (A : Fin M_dim → Matrix (Fin d) (Fin d) ℝ)
    (h : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) (i : Fin M_dim) (j : Fin d) :
    skewQMatrix A h x i j = (A i).mulVec (coordGrad h x) j := by rfl

/-- Theorem 2.2 (`Setup.tex:394-397`): if each $A_i$ is skew-symmetric, then
$Q_h(\mathbf{x})\nabla h(\mathbf{x}) = \mathbf{0}$. -/
theorem thm_skewQ {M_dim d : ℕ} (A : Fin M_dim → Matrix (Fin d) (Fin d) ℝ)
    (h : (Fin d → ℝ) → ℝ) (hA : ∀ i : Fin M_dim, (A i).transpose = -A i) (x : Fin d → ℝ) :
    (skewQMatrix A h x).mulVec (coordGrad h x) = 0 := by
  ext i
  change (fun j ↦ (A i).mulVec (coordGrad h x) j) ⬝ᵥ coordGrad h x = 0
  rw [dotProduct_comm]
  exact dotProduct_mulVec_of_skewSymmetric (hA i) (coordGrad h x)

/-- GFINN Poisson matrix $L_{\mathrm{NN}}(\mathbf{x}) := Q_{S_{\mathrm{NN}}}(\mathbf{x})^\top
B_{\mathrm{NN}}(\mathbf{x}) Q_{S_{\mathrm{NN}}}(\mathbf{x})$. -/
noncomputable def gfinnPoissonMatrix {M_dim d : ℕ} (A_S : Fin M_dim → Matrix (Fin d) (Fin d) ℝ)
    (S_NN : (Fin d → ℝ) → ℝ) (B_NN : (Fin d → ℝ) → Matrix (Fin M_dim) (Fin M_dim) ℝ)
    (x : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (skewQMatrix A_S S_NN x).transpose * B_NN x * skewQMatrix A_S S_NN x

theorem gfinnPoissonMatrix_def {M_dim d : ℕ} (A_S : Fin M_dim → Matrix (Fin d) (Fin d) ℝ)
    (S_NN : (Fin d → ℝ) → ℝ) (B_NN : (Fin d → ℝ) → Matrix (Fin M_dim) (Fin M_dim) ℝ)
    (x : Fin d → ℝ) :
    gfinnPoissonMatrix A_S S_NN B_NN x =
      (skewQMatrix A_S S_NN x).transpose * B_NN x * skewQMatrix A_S S_NN x := by rfl

/-- GFINN friction matrix $M_{\mathrm{NN}}(\mathbf{x}) := Q_{E_{\mathrm{NN}}}(\mathbf{x})^\top
C_{\mathrm{NN}}(\mathbf{x}) Q_{E_{\mathrm{NN}}}(\mathbf{x})$. -/
noncomputable def gfinnFrictionMatrix {M_dim d : ℕ} (A_E : Fin M_dim → Matrix (Fin d) (Fin d) ℝ)
    (E_NN : (Fin d → ℝ) → ℝ) (C_NN : (Fin d → ℝ) → Matrix (Fin M_dim) (Fin M_dim) ℝ)
    (x : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (skewQMatrix A_E E_NN x).transpose * C_NN x * skewQMatrix A_E E_NN x

theorem gfinnFrictionMatrix_def {M_dim d : ℕ} (A_E : Fin M_dim → Matrix (Fin d) (Fin d) ℝ)
    (E_NN : (Fin d → ℝ) → ℝ) (C_NN : (Fin d → ℝ) → Matrix (Fin M_dim) (Fin M_dim) ℝ)
    (x : Fin d → ℝ) :
    gfinnFrictionMatrix A_E E_NN C_NN x =
      (skewQMatrix A_E E_NN x).transpose * C_NN x * skewQMatrix A_E E_NN x := by rfl

/-- Skew-symmetry of the GFINN Poisson matrix when $B_{\mathrm{NN}}$ is skew-symmetric. -/
theorem gfinnPoissonMatrix_skew {M_dim d : ℕ} (A_S : Fin M_dim → Matrix (Fin d) (Fin d) ℝ)
    (S_NN : (Fin d → ℝ) → ℝ) (B_NN : (Fin d → ℝ) → Matrix (Fin M_dim) (Fin M_dim) ℝ)
    (hB : ∀ x, (B_NN x).transpose = -B_NN x) (x : Fin d → ℝ) :
    (gfinnPoissonMatrix A_S S_NN B_NN x).transpose = -gfinnPoissonMatrix A_S S_NN B_NN x := by
  rw [gfinnPoissonMatrix_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hB x, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]

/-- Entropy degeneracy of the GFINN Poisson matrix. -/
theorem gfinnPoissonMatrix_degeneracy {M_dim d : ℕ}
    (A_S : Fin M_dim → Matrix (Fin d) (Fin d) ℝ) (S_NN : (Fin d → ℝ) → ℝ)
    (B_NN : (Fin d → ℝ) → Matrix (Fin M_dim) (Fin M_dim) ℝ)
    (hA_S : ∀ i, (A_S i).transpose = -A_S i) (x : Fin d → ℝ) :
    (gfinnPoissonMatrix A_S S_NN B_NN x).mulVec (coordGrad S_NN x) = 0 := by
  rw [gfinnPoissonMatrix_def, ← Matrix.mulVec_mulVec, thm_skewQ A_S S_NN hA_S x,
    Matrix.mulVec_zero]

/-- Positive semi-definiteness of the GFINN friction matrix when $C_{\mathrm{NN}}$ is PSD. -/
theorem gfinnFrictionMatrix_posSemidef {M_dim d : ℕ} (A_E : Fin M_dim → Matrix (Fin d) (Fin d) ℝ)
    (E_NN : (Fin d → ℝ) → ℝ) (C_NN : (Fin d → ℝ) → Matrix (Fin M_dim) (Fin M_dim) ℝ)
    (hC : ∀ x, (C_NN x).PosSemidef) (x : Fin d → ℝ) :
    (gfinnFrictionMatrix A_E E_NN C_NN x).PosSemidef := by
  rw [gfinnFrictionMatrix_def]
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (hC x).conjTranspose_mul_mul_same (skewQMatrix A_E E_NN x)

/-- Energy degeneracy of the GFINN friction matrix. -/
theorem gfinnFrictionMatrix_degeneracy {M_dim d : ℕ}
    (A_E : Fin M_dim → Matrix (Fin d) (Fin d) ℝ) (E_NN : (Fin d → ℝ) → ℝ)
    (C_NN : (Fin d → ℝ) → Matrix (Fin M_dim) (Fin M_dim) ℝ)
    (hA_E : ∀ i, (A_E i).transpose = -A_E i) (x : Fin d → ℝ) :
    (gfinnFrictionMatrix A_E E_NN C_NN x).mulVec (coordGrad E_NN x) = 0 := by
  rw [gfinnFrictionMatrix_def, ← Matrix.mulVec_mulVec, thm_skewQ A_E E_NN hA_E x,
    Matrix.mulVec_zero]

/-- A GFINN architecture assembled from differentiable $E_{\mathrm{NN}}, S_{\mathrm{NN}}$,
skew-symmetric $A_S, A_E, B_{\mathrm{NN}}$, and PSD $C_{\mathrm{NN}}$ forms a `GENERICSystem`. -/
noncomputable def gfinnGENERICSystem {M_dim d : ℕ} (E_NN S_NN : (Fin d → ℝ) → ℝ)
    (hE : Differentiable ℝ E_NN) (hS : Differentiable ℝ S_NN)
    (A_S A_E : Fin M_dim → Matrix (Fin d) (Fin d) ℝ)
    (B_NN C_NN : (Fin d → ℝ) → Matrix (Fin M_dim) (Fin M_dim) ℝ)
    (hA_S : ∀ i, (A_S i).transpose = -A_S i) (hA_E : ∀ i, (A_E i).transpose = -A_E i)
    (hB : ∀ x, (B_NN x).transpose = -B_NN x) (hC : ∀ x, (C_NN x).PosSemidef) :
    GENERICSystem d where
  E := E_NN
  S := S_NN
  E_diff := hE
  S_diff := hS
  L := gfinnPoissonMatrix A_S S_NN B_NN
  M := gfinnFrictionMatrix A_E E_NN C_NN
  L_skew := gfinnPoissonMatrix_skew A_S S_NN B_NN hB
  M_psd := gfinnFrictionMatrix_posSemidef A_E E_NN C_NN hC
  degeneracy_S := gfinnPoissonMatrix_degeneracy A_S S_NN B_NN hA_S
  degeneracy_E := gfinnFrictionMatrix_degeneracy A_E E_NN C_NN hA_E

/-! ### 5. Concrete Intended-Domain Non-Vacuity Witnesses for `GENERICSystem` and GFINNs -/

/-- Total energy $E(q, p, S) = \frac{p^2}{2m} + U(q) + T_0 S$ of a 3D damped oscillator
non-vacuity witness for `GENERICSystem 3`. -/
noncomputable def dampedOscillatorEnergy (m T₀ : ℝ) (U : ℝ → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  (x 1) ^ 2 / (2 * m) + U (x 0) + T₀ * x 2

theorem dampedOscillatorEnergy_def (m T₀ : ℝ) (U : ℝ → ℝ) (x : Fin 3 → ℝ) :
    dampedOscillatorEnergy m T₀ U x = (x 1) ^ 2 / (2 * m) + U (x 0) + T₀ * x 2 := by rfl

/-- Entropy $S(q, p, S) = S$ of the thermal reservoir in the 3D damped oscillator witness. -/
def dampedOscillatorEntropy (x : Fin 3 → ℝ) : ℝ := x 2

theorem dampedOscillatorEntropy_def (x : Fin 3 → ℝ) : dampedOscillatorEntropy x = x 2 := by rfl

private abbrev coordProj (i : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i

private theorem hasFDerivAt_dampedOscillatorEnergy {m T₀ : ℝ} {U U' : ℝ → ℝ}
    (hU : ∀ q, HasDerivAt U (U' q) q) (x : Fin 3 → ℝ) :
    HasFDerivAt (dampedOscillatorEnergy m T₀ U)
      (((2 * m)⁻¹ * (2 * x 1)) • coordProj 1 + U' (x 0) • coordProj 0 + T₀ • coordProj 2) x := by
  have hsq : HasFDerivAt (fun y : Fin 3 → ℝ ↦ (y 1) ^ 2) ((2 * x 1) • coordProj 1) x := by
    simpa [mul_comm] using (coordProj 1).hasFDerivAt.pow 2
  have hkin : HasFDerivAt (fun y : Fin 3 → ℝ ↦ (y 1) ^ 2 / (2 * m))
      (((2 * m)⁻¹ * (2 * x 1)) • coordProj 1) x := by
    simpa [div_eq_inv_mul, smul_smul] using hsq.const_mul (2 * m)⁻¹
  exact (hkin.add ((hU (x 0)).comp_hasFDerivAt x (coordProj 0).hasFDerivAt)).add
    ((coordProj 2).hasFDerivAt.const_mul T₀)

/-- Global differentiability of `dampedOscillatorEnergy` when $U$ is differentiable. -/
theorem differentiable_dampedOscillatorEnergy {m T₀ : ℝ} {U U' : ℝ → ℝ}
    (hU : ∀ q, HasDerivAt U (U' q) q) : Differentiable ℝ (dampedOscillatorEnergy m T₀ U) :=
  fun x ↦ (hasFDerivAt_dampedOscillatorEnergy hU x).differentiableAt

/-- Exact coordinate gradient $\nabla E(q, p, S) = (U'(q), p / m, T_0)^\top$. -/
theorem coordGrad_dampedOscillatorEnergy {m T₀ : ℝ} {U U' : ℝ → ℝ} (hm : m ≠ 0)
    (hU : ∀ q, HasDerivAt U (U' q) q) (x : Fin 3 → ℝ) :
    coordGrad (dampedOscillatorEnergy m T₀ U) x = ![U' (x 0), x 1 / m, T₀] := by
  rw [coordGrad_eq_of_hasFDerivAt (hasFDerivAt_dampedOscillatorEnergy hU x)]
  ext i
  fin_cases i
  · simp [coordProj]
  · simp only [coordProj, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero,
      add_apply, smul_apply, ContinuousLinearMap.proj_apply, Pi.single_apply, smul_eq_mul,
      ↓reduceIte, mul_one, mul_zero, add_zero, Fin.reduceEq]
    field_simp [hm]
  · simp [coordProj]

/-- Exact coordinate gradient $\nabla S(q, p, S) = (0, 0, 1)^\top$. -/
theorem coordGrad_dampedOscillatorEntropy (x : Fin 3 → ℝ) :
    coordGrad dampedOscillatorEntropy x = ![0, 0, 1] := by
  have h2 : HasFDerivAt dampedOscillatorEntropy (coordProj 2) x := (coordProj 2).hasFDerivAt
  rw [coordGrad_eq_of_hasFDerivAt h2]
  ext i; fin_cases i <;> simp [coordProj]

/-- Canonical symplectic Poisson matrix $L$ coupling position $q$ and momentum $p$. -/
def dampedOscillatorL : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; -1, 0, 0; 0, 0, 0]

/-- State-dependent friction matrix $M(q, p, S)$ for the 3D damped oscillator witness. -/
noncomputable def dampedOscillatorM (m T₀ γ : ℝ) (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, 0; 0, γ * T₀, -γ * (x 1 / m); 0, -γ * (x 1 / m), γ * (x 1 / m) ^ 2 / T₀]

/-- Concrete 3D `GENERICSystem` witness for a damped oscillator $(q, p, S)$ (Section 2.3). -/
noncomputable def dampedOscillatorGENERICSystem (m T₀ γ : ℝ) (U U' : ℝ → ℝ)
    (hm : m ≠ 0) (hT₀ : 0 < T₀) (hγ : 0 ≤ γ) (hU : ∀ q, HasDerivAt U (U' q) q) :
    GENERICSystem 3 where
  E := dampedOscillatorEnergy m T₀ U
  S := dampedOscillatorEntropy
  E_diff := differentiable_dampedOscillatorEnergy hU
  S_diff := by exact (coordProj 2).differentiable
  L := fun _ ↦ dampedOscillatorL
  M := dampedOscillatorM m T₀ γ
  L_skew := fun _ ↦ by ext i j; fin_cases i <;> fin_cases j <;> simp [dampedOscillatorL]
  M_psd := fun x ↦ by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      ext i j; fin_cases i <;> fin_cases j <;> simp [dampedOscillatorM]
    · have hEq : star v ⬝ᵥ (dampedOscillatorM m T₀ γ x).mulVec v =
          (γ / T₀) * (T₀ * v 1 - (x 1 / m) * v 2) ^ 2 := by
        unfold dampedOscillatorM; generalize x 1 / m = u
        simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three]; field_simp [hT₀.ne']; ring
      rw [hEq]; exact mul_nonneg (div_nonneg hγ hT₀.le) (sq_nonneg _)
  degeneracy_S := fun x ↦ by
    rw [coordGrad_dampedOscillatorEntropy]; ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, dampedOscillatorL]
  degeneracy_E := fun x ↦ by
    rw [coordGrad_dampedOscillatorEnergy hm hU]; ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, dampedOscillatorM]
    · ring
    · field_simp [hT₀.ne']; ring

/-- The damped oscillator GENERIC vector field recovers $\dot{q} = p / m$,
$\dot{p} = -U'(q) - \gamma p / m$, and $\dot{S} = \gamma (p / m)^2 / T_0$. -/
theorem dampedOscillatorGENERICSystem_vectorField (m T₀ γ : ℝ) (U U' : ℝ → ℝ)
    (hm : m ≠ 0) (hT₀ : 0 < T₀) (hγ : 0 ≤ γ) (hU : ∀ q, HasDerivAt U (U' q) q)
    (x : Fin 3 → ℝ) :
    (dampedOscillatorGENERICSystem m T₀ γ U U' hm hT₀ hγ hU).vectorField x =
      ![x 1 / m, -U' (x 0) - γ * (x 1 / m), γ * (x 1 / m) ^ 2 / T₀] := by
  rw [GENERICSystem.vectorField_def]
  simp only [dampedOscillatorGENERICSystem, coordGrad_dampedOscillatorEnergy hm hU,
    coordGrad_dampedOscillatorEntropy]
  ext i; fin_cases i <;> simp [dampedOscillatorL, dampedOscillatorM]; ring

/-- Concrete non-vacuity instance of `GENERICSystem 3` with harmonic potential
$U(q) = \frac{1}{2} k q^2$ (Section 2.3). -/
noncomputable def dampedHarmonicGENERICSystem (m T₀ γ k : ℝ)
    (hm : m ≠ 0) (hT₀ : 0 < T₀) (hγ : 0 ≤ γ) : GENERICSystem 3 :=
  dampedOscillatorGENERICSystem m T₀ γ (fun q ↦ (k / 2) * q ^ 2) (fun q ↦ k * q)
    hm hT₀ hγ fun q ↦ by
      have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * q) q := by simpa using hasDerivAt_pow 2 q
      convert hsq.const_mul (k / 2) using 1; ring

/-- Concrete non-vacuity instance of `gfinnGENERICSystem` in dimension $d = 3$ with $M = 2$
skew-symmetric basis matrices, demonstrating that the GFINN construction produces a non-degenerate
`GENERICSystem 3` satisfying Eq. (2.9) (Section 2.3). -/
noncomputable def gfinnNonvacuityExample : GENERICSystem 3 :=
  let A_S : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ :=
    ![!![0, 1, 0; -1, 0, 0; 0, 0, 0], !![0, 0, 1; 0, 0, 0; -1, 0, 0]]
  let A_E : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ :=
    ![!![0, 0, 0; 0, 0, 1; 0, -1, 0], !![0, 0, 1; 0, 0, 0; -1, 0, 0]]
  let B_NN : (Fin 3 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ !![0, 1; -1, 0]
  let C_NN : (Fin 3 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)
  gfinnGENERICSystem
    (dampedOscillatorEnergy 1 1 (fun q ↦ q ^ 2 / 2)) dampedOscillatorEntropy
    (differentiable_dampedOscillatorEnergy (U' := fun q ↦ q) fun q ↦ by
      convert (hasDerivAt_pow 2 q).div_const 2 using 1; ring)
    (coordProj 2).differentiable
    A_S A_E B_NN C_NN
    (fun i ↦ by fin_cases i <;> (ext r c; fin_cases r <;> fin_cases c <;> simp [A_S]))
    (fun i ↦ by fin_cases i <;> (ext r c; fin_cases r <;> fin_cases c <;> simp [A_E]))
    (fun _ ↦ by ext r c; fin_cases r <;> fin_cases c <;> simp [B_NN])
    (fun _ ↦ Matrix.PosSemidef.of_dotProduct_mulVec_nonneg Matrix.isHermitian_one fun v ↦ by
      simp only [C_NN, Matrix.one_mulVec, dotProduct, star_trivial, Fin.sum_univ_two]
      exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))

end Papers.arxiv_2604_02601
