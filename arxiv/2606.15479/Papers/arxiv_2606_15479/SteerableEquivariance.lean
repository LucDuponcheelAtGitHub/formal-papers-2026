module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhishek Keripale, Ponkrshnan Thiagarajan,
   Susanta Ghosh, "Bayesian 3D Steerable CNNs: Enabling Equivariance and Uncertainty
   Quantification Simultaneously", arXiv:2606.15479 (v1), https://arxiv.org/abs/2606.15479.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.RepresentationTheory.Basic

import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Equivariance of Stochastic G-Steerable Convolutions

Formalizes Section 3.1, Proposition 1 (Section 4.1), and Appendix C of
*Bayesian 3D Steerable CNNs: Enabling Equivariance and Uncertainty Quantification Simultaneously*
(`arXiv:2606.15479v1`).

## Main declarations

- `Papers.arxiv_2606_15479.inducedFieldAction`: induced left action
  $[\pi_\rho(g, t) f](x) = \rho(g)\, f(g^{-1} \cdot (x - t))$ of $G \ltimes V$ on feature fields.
- `Papers.arxiv_2606_15479.IsSteerableKernel`: the steerability (intertwiner) constraint
  $K(g \cdot x) = \rho_{\mathrm{out}}(g)\, K(x)\, \rho_{\mathrm{in}}(g)^{-1}$ (Eq. (2)).
- `Papers.arxiv_2606_15479.isSteerableKernel_iff_kronecker`: equivalence with the vectorized
  Kronecker product form $\mathrm{vec}(K(g \cdot x)) = (\rho_{\mathrm{in}}(g) \otimes_k
  \rho_{\mathrm{out}}(g))\, \mathrm{vec}(K(x))$ for orthogonal fiber representations.
- `Papers.arxiv_2606_15479.steerableConv_equivariant`: proof that a steerable kernel defines a
  $(G \ltimes V)$-equivariant convolution operator on feature fields.
- `Papers.arxiv_2606_15479.prop_equivariance` &
  `Papers.arxiv_2606_15479.prop_equivariance_prob`:
  **Proposition 1** (Section 4.1), proving that any linear combination
  $K(x; \mathbf{w}) = \sum_b w_b \kappa_b(x)$ of $G$-steerable basis kernels satisfies the
  steerability constraint for all $\mathbf{w} \in \mathbb{R}^B$ and hence almost surely (with
  probability $1$) under any probability distribution $q$ on $\mathbb{R}^B$.
- `Papers.arxiv_2606_15479.trivial_rep_pooling_invariant`: invariance under final $\ell = 0$
  trivial-representation pooling (Appendix C) and vanishing of `empiricalEquivarianceError`
  (Eq. (12)).

## Source correspondence

- `main.tex:162-166` (induced representation $\pi_\rho(g, t)$): `inducedFieldAction`,
  `inducedFieldAction_one_zero`, `inducedFieldAction_comp`.
- `main.tex:170-186` (Eq. (2) and Kronecker form): `IsSteerableKernel`,
  `isSteerableKernel_iff_kronecker`, `steerableConv_equivariant`.
- `main.tex:199-216` (Eqs. (3)–(5)): `clebschGordan_conjugation`, `steerableBasisKernel`.
- `main.tex:224-245` (Proposition 1): `prop_equivariance`, `prop_equivariance_prob`,
  `prop_equivariance_ae`.
- `main.tex:324-326` (Eq. (12)) and `appendix.tex:39-44` (Appendix C):
  `trivial_rep_pooling_invariant`, `empiricalEquivarianceError`,
  `empiricalEquivarianceError_eq_zero`.
-/

public section

namespace Papers.arxiv_2606_15479

open MeasureTheory
open scoped Kronecker Matrix

/-! ### Induced Representations on Feature Fields -/

section InducedAction

variable {G V W : Type*} [Group G] [AddCommGroup V] [DistribMulAction G V]
  [AddCommMonoid W] [Module ℝ W]

/-- The induced action $[\pi_\rho(g, t) f](x) = \rho(g)\, f(g^{-1} \cdot (x - t))$ of a
transformation $(g, t) \in G \ltimes V$ on a feature field $f : V \to W$ of geometric type
$\rho : \mathrm{Representation}\;\mathbb{R}\;G\;W$. -/
@[expose]
def inducedFieldAction (ρ : Representation ℝ G W) (g : G) (t : V) (f : V → W) (x : V) : W :=
  ρ g (f (g⁻¹ • (x - t)))

theorem inducedFieldAction_def (ρ : Representation ℝ G W) (g : G) (t : V) (f : V → W) :
    inducedFieldAction ρ g t f = fun x ↦ ρ g (f (g⁻¹ • (x - t))) :=
  rfl

@[simp]
theorem inducedFieldAction_apply (ρ : Representation ℝ G W) (g : G) (t : V) (f : V → W) (x : V) :
    inducedFieldAction ρ g t f x = ρ g (f (g⁻¹ • (x - t))) :=
  rfl

/-- Identity transformation $(1, 0)$ acts trivially on every feature field. -/
@[simp]
theorem inducedFieldAction_one_zero (ρ : Representation ℝ G W) (f : V → W) :
    inducedFieldAction ρ 1 0 f = f := by
  ext x
  simp [inducedFieldAction_apply]

/-- Semidirect product composition law:
$\pi_\rho(g_1, t_1) (\pi_\rho(g_2, t_2) f) = \pi_\rho(g_1 g_2, t_1 + g_1 \cdot t_2) f$. -/
theorem inducedFieldAction_comp (ρ : Representation ℝ G W) (g₁ g₂ : G) (t₁ t₂ : V) (f : V → W) :
    inducedFieldAction ρ g₁ t₁ (inducedFieldAction ρ g₂ t₂ f) =
      inducedFieldAction ρ (g₁ * g₂) (t₁ + g₁ • t₂) f := by
  ext x
  simp only [inducedFieldAction_apply, map_mul, mul_apply_eq_comp, mul_inv_rev, mul_smul]
  congr 1
  simp [sub_add_eq_sub_sub, smul_sub, smul_smul]

/-- For the trivial representation ($\rho(g) = \mathrm{id}$, e.g. scalar/RGB fields),
$\pi_\rho(g, t)$ acts purely by spatial coordinate pullback $x \mapsto g^{-1} \cdot (x - t)$. -/
@[simp]
theorem inducedFieldAction_trivial (g : G) (t : V) (f : V → W) (x : V) :
    inducedFieldAction (Representation.trivial ℝ G W) g t f x = f (g⁻¹ • (x - t)) :=
  rfl

end InducedAction

/-! ### Steerability Constraint, Kronecker Form, and Convolution Equivariance -/

section SteerableKernel

/-- Matrix representation action on fiber coordinates `d → ℝ` via left multiplication. -/
@[expose]
noncomputable def matrixRepOfHom {G d : Type*} [Group G] [Fintype d] [DecidableEq d]
    (ρ : G →* Matrix.GeneralLinearGroup d ℝ) : Representation ℝ G (d → ℝ) where
  toFun g := Matrix.mulVecLin (ρ g).val
  map_one' := by
    ext v i
    simp
  map_mul' g₁ g₂ := by
    ext v i
    simp

@[simp]
theorem matrixRepOfHom_apply {G d : Type*} [Group G] [Fintype d] [DecidableEq d]
    (ρ : G →* Matrix.GeneralLinearGroup d ℝ) (g : G) (v : d → ℝ) :
    matrixRepOfHom ρ g v = (ρ g).val.mulVec v :=
  rfl

/-- The steerability (intertwiner) constraint (`eq:kernel_constraint`):
$K(g \cdot x) = \rho_{\mathrm{out}}(g)\, K(x)\, \rho_{\mathrm{in}}(g)^{-1}$ for all $g \in G$
and $x \in X$. -/
@[expose]
def IsSteerableKernel {G X dIn dOut : Type*} [Group G] [MulAction G X]
    [Fintype dIn] [DecidableEq dIn] [Fintype dOut] [DecidableEq dOut]
    (ρIn : G →* Matrix.GeneralLinearGroup dIn ℝ)
    (ρOut : G →* Matrix.GeneralLinearGroup dOut ℝ)
    (K : X → Matrix dOut dIn ℝ) : Prop :=
  ∀ (g : G) (x : X), K (g • x) = (ρOut g).val * K x * (ρIn g⁻¹).val

theorem isSteerableKernel_def {G X dIn dOut : Type*} [Group G] [MulAction G X]
    [Fintype dIn] [DecidableEq dIn] [Fintype dOut] [DecidableEq dOut]
    (ρIn : G →* Matrix.GeneralLinearGroup dIn ℝ)
    (ρOut : G →* Matrix.GeneralLinearGroup dOut ℝ) (K : X → Matrix dOut dIn ℝ) :
    IsSteerableKernel ρIn ρOut K =
      ∀ (g : G) (x : X), K (g • x) = (ρOut g).val * K x * (ρIn g⁻¹).val :=
  rfl

/-- Column-major vectorization $\mathrm{vec}(M) : d_{\mathrm{in}} \times d_{\mathrm{out}} \to
\mathbb{R}$ mapping $(j, i) \mapsto M_{i, j}$. -/
@[expose]
def vecMatrix {dIn dOut : Type*} (M : Matrix dOut dIn ℝ) : dIn × dOut → ℝ :=
  fun p ↦ M p.2 p.1

@[simp]
theorem vecMatrix_apply {dIn dOut : Type*} (M : Matrix dOut dIn ℝ) (j : dIn) (i : dOut) :
    vecMatrix M (j, i) = M i j :=
  rfl

/-- Vectorized Kronecker product identity:
$\mathrm{vec}(B M A^T) = (A \otimes_k B)\,\mathrm{vec}(M)$. -/
theorem kronecker_mulVec_vecMatrix {dIn dOut : Type*} [Fintype dIn] [Fintype dOut]
    (A : Matrix dIn dIn ℝ) (B : Matrix dOut dOut ℝ) (M : Matrix dOut dIn ℝ) :
    (A ⊗ₖ B).mulVec (vecMatrix M) = vecMatrix (B * M * Aᵀ) := by
  ext ⟨j, i⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.kronecker_apply, vecMatrix_apply,
    Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j' _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i' _ ↦ ?_
  ring

/-- Equivalence between the matrix steerability constraint (`eq:kernel_constraint`) and the
vectorized Kronecker form $\mathrm{vec}(K(g \cdot x)) = (\rho_{\mathrm{in}}(g) \otimes_k
\rho_{\mathrm{out}}(g))\,\mathrm{vec}(K(x))$ when $\rho_{\mathrm{in}}$ is orthogonal
($\rho_{\mathrm{in}}(g)^T = \rho_{\mathrm{in}}(g)^{-1}$). -/
theorem isSteerableKernel_iff_kronecker {G X dIn dOut : Type*} [Group G] [MulAction G X]
    [Fintype dIn] [DecidableEq dIn] [Fintype dOut] [DecidableEq dOut]
    (ρIn : G →* Matrix.GeneralLinearGroup dIn ℝ)
    (ρOut : G →* Matrix.GeneralLinearGroup dOut ℝ)
    (hOrth : ∀ g : G, (ρIn g).valᵀ = (ρIn g⁻¹).val)
    (K : X → Matrix dOut dIn ℝ) :
    IsSteerableKernel ρIn ρOut K ↔
      ∀ (g : G) (x : X),
        vecMatrix (K (g • x)) = ((ρIn g).val ⊗ₖ (ρOut g).val).mulVec (vecMatrix (K x)) := by
  constructor
  · intro hK g x
    rw [kronecker_mulVec_vecMatrix, hOrth g, hK g x]
  · intro hVec g x
    have h := hVec g x
    rw [kronecker_mulVec_vecMatrix, hOrth g] at h
    ext i j
    exact congrFun h (j, i)

/-- Clebsch–Gordan block-diagonalization identity (`eq:cg_decompose`): if $\mathrm{CG}$ is an
orthogonal change-of-basis matrix intertwining $\rho_l \otimes_k \rho_J$ with a block-diagonal
direct sum $D(g)$, then $(\rho_l \otimes_k \rho_J)(g) = \mathrm{CG}^T D(g) \mathrm{CG}$. -/
theorem clebschGordan_conjugation {m k : Type*} [Fintype m] [DecidableEq m] [Fintype k]
    (T : Matrix m m ℝ) (D : Matrix k k ℝ) (CG : Matrix k m ℝ)
    (hOrth : CGᵀ * CG = 1) (hIntertwine : CG * T = D * CG) :
    T = CGᵀ * D * CG := by
  calc
    T = 1 * T := (Matrix.one_mul T).symm
    _ = (CGᵀ * CG) * T := by rw [hOrth]
    _ = CGᵀ * (CG * T) := Matrix.mul_assoc CGᵀ CG T
    _ = CGᵀ * (D * CG) := by rw [hIntertwine]
    _ = CGᵀ * D * CG := (Matrix.mul_assoc CGᵀ D CG).symm

end SteerableKernel

/-! ### Spatial Convolution and Equivariance on Translation-Invariant Domains -/

section ConvolutionEquivariance

attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace

/-- Continuous bilinear map `(M, v) ↦ M *ᵥ v` pairing a matrix kernel with a fiber vector. -/
@[expose]
noncomputable def matrixVecBilin {dIn dOut : Type*} [Fintype dIn] [Fintype dOut] :
    Matrix dOut dIn ℝ →L[ℝ] (dIn → ℝ) →L[ℝ] (dOut → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦
        LinearMap.toContinuousLinearMap
          { toFun := fun v ↦ M.mulVec v
            map_add' := fun u v ↦ Matrix.mulVec_add M u v
            map_smul' := fun c v ↦ Matrix.mulVec_smul M c v }
      map_add' := fun M N ↦ by
        ext v i
        simp [Matrix.add_mulVec]
      map_smul' := fun c M ↦ by
        ext v i
        simp [Matrix.smul_mulVec] }

/-- Spatial convolution $(K \star_\mu f)(x) = \int_V K(x - y)\, f(y)\, d\mu(y)$ of a
matrix-valued kernel $K : V \to \mathbb{R}^{d_{\mathrm{out}} \times d_{\mathrm{in}}}$
with a feature field $f : V \to \mathbb{R}^{d_{\mathrm{in}}}$, built directly on
`MeasureTheory.convolution`. -/
@[expose]
noncomputable def steerableConv {V dIn dOut : Type*} [AddCommGroup V] [MeasurableSpace V]
    [Fintype dIn] [Fintype dOut]
    (μ : Measure V) (K : V → Matrix dOut dIn ℝ) (f : V → (dIn → ℝ)) :
    V → (dOut → ℝ) :=
  MeasureTheory.convolution K f matrixVecBilin μ

theorem steerableConv_apply {V dIn dOut : Type*} [AddCommGroup V] [MeasurableSpace V]
    [MeasurableAdd₂ V] [MeasurableNeg V]
    [Fintype dIn] [Fintype dOut]
    (μ : Measure V) [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
    (K : V → Matrix dOut dIn ℝ) (f : V → (dIn → ℝ)) (x : V) :
    steerableConv μ K f x = ∫ y, K (x - y) *ᵥ f y ∂μ := by
  have h1 : steerableConv μ K f x = ∫ z, K z *ᵥ f (x - z) ∂μ := rfl
  rw [h1]
  simpa [sub_sub_cancel] using
    ((Measure.measurePreserving_sub_left μ x).integral_comp
      (MeasurableEquiv.subLeft x).measurableEmbedding (fun z ↦ K z *ᵥ f (x - z))).symm

private lemma mulVec_integral_comm {V d₁ d₂ : Type*} [MeasurableSpace V]
    [Fintype d₁] [Fintype d₂]
    (μ : Measure V) (M : Matrix d₁ d₂ ℝ)
    {φ : V → (d₂ → ℝ)} (hφ : Integrable φ μ) :
    M *ᵥ (∫ z, φ z ∂μ) = ∫ z, M *ᵥ φ z ∂μ := by
  have hcoord : ∀ j : d₂, Integrable (fun z ↦ φ z j) μ :=
    fun j ↦ (integrable_pi_iff.mp hφ) j
  have hrow : ∀ (i : d₁) (j : d₂), Integrable (fun z ↦ M i j * φ z j) μ :=
    fun i j ↦ (hcoord j).const_mul (M i j)
  have hint_all : ∀ i : d₁, Integrable (fun z ↦ (M *ᵥ φ z) i) μ := fun i ↦ by
    have hsum : Integrable (fun z ↦ ∑ j : d₂, M i j * φ z j) μ := by
      classical
      induction (Finset.univ : Finset d₂) using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (hrow i a).add ih
    simpa [Matrix.mulVec, dotProduct] using hsum
  funext i
  rw [MeasureTheory.eval_integral hint_all i]
  simp only [Matrix.mulVec, dotProduct]
  have hsum_int :
      (∑ j : d₂, M i j * (∫ z, φ z ∂μ) j) = ∫ z, (∑ j : d₂, M i j * φ z j) ∂μ := by
    classical
    induction (Finset.univ : Finset d₂) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [integral_add (hrow i a) (by
        clear ha ih
        induction s using Finset.induction_on with
        | empty => simp
        | insert b s' hb ih' =>
          simp_rw [Finset.sum_insert hb]
          exact (hrow i b).add ih')]
      rw [integral_const_mul, MeasureTheory.eval_integral hcoord a, ih]
  exact hsum_int

/-- **Equivariance of $G$-steerable convolutions** (`main.tex:170-175`): if $G$ acts on $V$ by
$\mu$-preserving linear maps and $K$ satisfies `IsSteerableKernel ρIn ρOut K`, then
$(K \star_\mu [\pi_{\rho_{\mathrm{in}}}(g, t)\, f])(x) =
[\pi_{\rho_{\mathrm{out}}}(g, t)\, (K \star_\mu f)](x)$. -/
theorem steerableConv_equivariant {G V dIn dOut : Type*} [Group G] [AddCommGroup V]
    [DistribMulAction G V] [MeasurableSpace V] [MeasurableAdd₂ V] [MeasurableNeg V]
    [MeasurableConstSMul G V]
    [Fintype dIn] [DecidableEq dIn] [Fintype dOut] [DecidableEq dOut]
    {μ : Measure V} [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
    (hMP : ∀ g : G, MeasurePreserving (fun z : V ↦ g • z) μ μ)
    (ρIn : G →* Matrix.GeneralLinearGroup dIn ℝ)
    (ρOut : G →* Matrix.GeneralLinearGroup dOut ℝ)
    {K : V → Matrix dOut dIn ℝ}
    (hK : IsSteerableKernel ρIn ρOut K)
    {f : V → (dIn → ℝ)}
    (hInt : ∀ x : V, Integrable (fun z ↦ K (x - z) *ᵥ f z) μ)
    (g : G) (t x : V) :
    steerableConv μ K (inducedFieldAction (matrixRepOfHom ρIn) g t f) x =
      inducedFieldAction (matrixRepOfHom ρOut) g t (steerableConv μ K f) x := by
  rw [steerableConv_apply, inducedFieldAction_apply, matrixRepOfHom_apply, steerableConv_apply]
  have hshift :
      (∫ y, K (x - y) *ᵥ inducedFieldAction (matrixRepOfHom ρIn) g t f y ∂μ) =
        ∫ u, K (x - (t + g • u)) *ᵥ ((ρIn g).val *ᵥ f u) ∂μ := by
    have htrans :=
      integral_add_left_eq_self (μ := μ)
        (fun y ↦ K (x - y) *ᵥ inducedFieldAction (matrixRepOfHom ρIn) g t f y) t
    rw [← htrans]
    have hrot := (hMP g).integral_comp (MeasurableEquiv.smul g).measurableEmbedding
      (fun v ↦ K (x - (t + v)) *ᵥ inducedFieldAction (matrixRepOfHom ρIn) g t f (t + v))
    rw [← hrot]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    simp [inducedFieldAction_apply]
  rw [hshift]
  have hpoint : ∀ u : V,
      K (x - (t + g • u)) *ᵥ ((ρIn g).val *ᵥ f u) =
        (ρOut g).val *ᵥ (K (g⁻¹ • (x - t) - u) *ᵥ f u) := fun u ↦ by
    have harg : x - (t + g • u) = g • (g⁻¹ • (x - t) - u) := by
      rw [smul_sub, smul_inv_smul, sub_add_eq_sub_sub]
    rw [harg, hK g (g⁻¹ • (x - t) - u), Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_assoc]
    have hinv : (ρIn g⁻¹).val * (ρIn g).val = 1 := by
      rw [map_inv]
      exact Units.inv_mul (ρIn g)
    rw [hinv, Matrix.mul_one]
  simp_rw [hpoint]
  exact (mulVec_integral_comm μ (ρOut g).val (hInt (g⁻¹ • (x - t)))).symm

end ConvolutionEquivariance

/-! ### Proposition 1: Preservation of Equivariance under Stochastic Basis Coefficients -/

section PropositionEquivariance

/-- Steerable basis expansion (`eq:kernel_expansion`):
$K(x; \mathbf{w}) = \sum_{b} w_b\, \kappa_b(x)$. -/
@[expose]
def steerableBasisKernel {X dIn dOut B : Type*} [Fintype B]
    (κ : B → X → Matrix dOut dIn ℝ) (w : B → ℝ) (x : X) :
    Matrix dOut dIn ℝ :=
  ∑ b, w b • κ b x

theorem steerableBasisKernel_def {X dIn dOut B : Type*} [Fintype B]
    (κ : B → X → Matrix dOut dIn ℝ) (w : B → ℝ) :
    steerableBasisKernel κ w = fun x ↦ ∑ b, w b • κ b x :=
  rfl

@[simp]
theorem steerableBasisKernel_apply {X dIn dOut B : Type*} [Fintype B]
    (κ : B → X → Matrix dOut dIn ℝ) (w : B → ℝ) (x : X) :
    steerableBasisKernel κ w x = ∑ b, w b • κ b x :=
  rfl

variable {G X dIn dOut B : Type*} [Group G] [MulAction G X]
  [Fintype dIn] [DecidableEq dIn] [Fintype dOut] [DecidableEq dOut]
  [Fintype B]

/-- **Proposition 1 (Preservation of Equivariance, pointwise realization)**: if
$\{\kappa_b\}_{b=1}^B$ is a $G$-steerable basis set satisfying
`IsSteerableKernel ρIn ρOut (κ b)` for every $b$, then for every coefficient vector
$\mathbf{w} \in \mathbb{R}^B$, the kernel $K(x; \mathbf{w}) = \sum_{b=1}^B w_b \kappa_b(x)$
satisfies the steerability constraint `eq:kernel_constraint`. -/
theorem prop_equivariance (ρIn : G →* Matrix.GeneralLinearGroup dIn ℝ)
    (ρOut : G →* Matrix.GeneralLinearGroup dOut ℝ)
    {κ : B → X → Matrix dOut dIn ℝ}
    (hκ : ∀ b : B, IsSteerableKernel ρIn ρOut (κ b))
    (w : B → ℝ) :
    IsSteerableKernel ρIn ρOut (steerableBasisKernel κ w) := by
  intro g x
  calc
    steerableBasisKernel κ w (g • x) =
        ∑ b, w b • ((ρOut g).val * κ b x * (ρIn g⁻¹).val) := by
          simp only [steerableBasisKernel_apply, hκ _ g x]
    _ = ∑ b, (ρOut g).val * (w b • κ b x) * (ρIn g⁻¹).val := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Matrix.mul_smul, Matrix.smul_mul]
    _ = (ρOut g).val * (steerableBasisKernel κ w x) * (ρIn g⁻¹).val := by
          simp only [steerableBasisKernel_apply, Matrix.mul_sum, Matrix.sum_mul]

/-- **Proposition 1 (Measure-theoretic / probabilistic form)**:
for **any** probability measure $q$ on the coefficient space $\mathbb{R}^B$, the set of
coefficient vectors $\mathbf{w}$ whose induced kernel $K(\cdot; \mathbf{w})$ satisfies the
steerability constraint has full measure $q(\{\mathbf{w} \mid \mathrm{IsSteerableKernel}\;
(K(\cdot; \mathbf{w}))\}) = 1$. -/
theorem prop_equivariance_prob [MeasurableSpace (B → ℝ)]
    (ρIn : G →* Matrix.GeneralLinearGroup dIn ℝ)
    (ρOut : G →* Matrix.GeneralLinearGroup dOut ℝ)
    {κ : B → X → Matrix dOut dIn ℝ}
    (hκ : ∀ b : B, IsSteerableKernel ρIn ρOut (κ b))
    (q : Measure (B → ℝ)) [IsProbabilityMeasure q] :
    q {w : B → ℝ | IsSteerableKernel ρIn ρOut (steerableBasisKernel κ w)} = 1 := by
  have huniv :
      {w : B → ℝ | IsSteerableKernel ρIn ρOut (steerableBasisKernel κ w)} = Set.univ :=
    Set.eq_univ_of_forall (prop_equivariance ρIn ρOut hκ)
  rw [huniv, measure_univ]

/-- Almost-sure form of Proposition 1: for any measure $q$ on
$\mathbb{R}^B$, $q$-almost every draw $\mathbf{w}^{(s)} \sim q$ yields a steerable kernel. -/
theorem prop_equivariance_ae [MeasurableSpace (B → ℝ)]
    (ρIn : G →* Matrix.GeneralLinearGroup dIn ℝ)
    (ρOut : G →* Matrix.GeneralLinearGroup dOut ℝ)
    {κ : B → X → Matrix dOut dIn ℝ}
    (hκ : ∀ b : B, IsSteerableKernel ρIn ρOut (κ b))
    (q : Measure (B → ℝ)) :
    ∀ᵐ w ∂q, IsSteerableKernel ρIn ρOut (steerableBasisKernel κ w) :=
  Filter.Eventually.of_forall (prop_equivariance ρIn ρOut hκ)

end PropositionEquivariance

/-! ### Multi-Layer Composition, Trivial-Representation Invariance, and Equivariance Error -/

section InvarianceAndComposition

/-- Composition of two $(G \ltimes V)$-equivariant feature-field layers is
$(G \ltimes V)$-equivariant. -/
theorem equivariantLayer_comp {G V W₁ W₂ W₃ : Type*} [Group G] [AddCommGroup V]
    [DistribMulAction G V] [AddCommMonoid W₁] [Module ℝ W₁] [AddCommMonoid W₂] [Module ℝ W₂]
    [AddCommMonoid W₃] [Module ℝ W₃]
    {ρ₁ : Representation ℝ G W₁} {ρ₂ : Representation ℝ G W₂}
    {ρ₃ : Representation ℝ G W₃}
    {Φ₁ : (V → W₁) → (V → W₂)} {Φ₂ : (V → W₂) → (V → W₃)}
    (h₁ : ∀ g t f, Φ₁ (inducedFieldAction ρ₁ g t f) = inducedFieldAction ρ₂ g t (Φ₁ f))
    (h₂ : ∀ g t f, Φ₂ (inducedFieldAction ρ₂ g t f) = inducedFieldAction ρ₃ g t (Φ₂ f))
    (g : G) (t : V) (f : V → W₁) :
    Φ₂ (Φ₁ (inducedFieldAction ρ₁ g t f)) = inducedFieldAction ρ₃ g t (Φ₂ (Φ₁ f)) := by
  rw [h₁, h₂]

/-- **Invariance under $\ell = 0$ trivial-representation pooling**: if a spatial pooling
operator $P : (V \to W_2) \to W_3$
is translation- and rotation-invariant ($P(f \circ \tau) = P(f)$ for coordinate shifts $\tau$) and
the backbone $\Phi$ is $(G \ltimes V)$-equivariant into the trivial representation
$\rho_{\mathrm{out}} = \mathrm{Representation.trivial}\;\mathbb{R}\;G\;W_2$, then $P \circ \Phi$
is strictly $(G \ltimes V)$-invariant:
$(P \circ \Phi)(\pi_{\rho_1}(g, t) f) = (P \circ \Phi)(f)$. -/
theorem trivial_rep_pooling_invariant {G V W₁ W₂ W₃ : Type*} [Group G] [AddCommGroup V]
    [DistribMulAction G V] [AddCommMonoid W₁] [Module ℝ W₁] [AddCommMonoid W₂] [Module ℝ W₂]
    {ρ₁ : Representation ℝ G W₁}
    {Φ : (V → W₁) → (V → W₂)}
    (hΦ : ∀ g t f,
      Φ (inducedFieldAction ρ₁ g t f) =
        inducedFieldAction (Representation.trivial ℝ G W₂) g t (Φ f))
    {P : (V → W₂) → W₃}
    (hP : ∀ (g : G) (t : V) (h : V → W₂), P (fun x ↦ h (g⁻¹ • (x - t))) = P h)
    (g : G) (t : V) (f : V → W₁) :
    P (Φ (inducedFieldAction ρ₁ g t f)) = P (Φ f) := by
  rw [hΦ]
  exact hP g t (Φ f)

/-- Empirical equivariance/invariance error (`eq:equiv_error`):
$\epsilon_{\mathrm{eq}} = \frac{1}{|\mathcal{R}|} \sum_{R_j \in \mathcal{R}}
\frac{1}{|\mathcal{D}|} \sum_{i \in \mathcal{D}} \|f(x_i) - f(R_j x_i)\|_2$. -/
@[expose]
noncomputable def empiricalEquivarianceError {ιR ιD E F : Type*}
    [SeminormedAddCommGroup F] (rotations : Finset ιR) (dataset : Finset ιD)
    (act : ιR → E → E) (model : E → F) (data : ιD → E) : ℝ :=
  (rotations.card : ℝ)⁻¹ * ∑ r ∈ rotations,
    (dataset.card : ℝ)⁻¹ * ∑ i ∈ dataset, ‖model (data i) - model (act r (data i))‖

/-- When the model is strictly invariant under every transformation in `rotations`, the
empirical equivariance error `eq:equiv_error` vanishes identically. -/
theorem empiricalEquivarianceError_eq_zero {ιR ιD E F : Type*}
    [SeminormedAddCommGroup F] (rotations : Finset ιR) (dataset : Finset ιD)
    (act : ιR → E → E) (model : E → F) (data : ιD → E)
    (hInv : ∀ r ∈ rotations, ∀ i ∈ dataset, model (act r (data i)) = model (data i)) :
    empiricalEquivarianceError rotations dataset act model data = 0 := by
  simp only [empiricalEquivarianceError]
  have hinner : ∀ r ∈ rotations,
      ∑ i ∈ dataset, ‖model (data i) - model (act r (data i))‖ = 0 := fun r hr ↦ by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [hInv r hr i hi, sub_self, norm_zero]
  rw [Finset.sum_congr rfl fun r hr ↦ by rw [hinner r hr, mul_zero]]
  simp

end InvarianceAndComposition

end Papers.arxiv_2606_15479
