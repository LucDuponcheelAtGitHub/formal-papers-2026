module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jiachen Lu, "Noncommutative algebraic sets are not generically nc manifolds", arXiv:2610.33425
(arXiv:2610.33425v1), https://arxiv.org/abs/2610.33425. Original paper copyright (c) 2026
Jiachen Lu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.AlgebraicGeometry.Variety.PolynomialImageDim

import PaperLib.AlgebraicGeometry.Variety.ModuleZariski
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.RingTheory.Derivation.Localization
import TauCeti.RingTheory.KrullDimension.FiniteType

/-!
# Algebraic Dimension Bounds for Rational Parametrizations and Jacobian Rank Strata

This module develops coordinate equivalences for matrix pairs, subspace dimension formulas in the
classical affine Zariski topology `AlgebraicGeometry.affineZariskiTopology`, formal partial
derivatives on `FractionRing (MvPolynomial σ K)`, and Jacobian rank upper bounds on the
topological Krull dimension of images (and Zariski closures of images) of regular rational and
polynomial parametrizations over characteristic-zero fields.

## Main declarations

* `matEquivFun`, `matPairEquivFun`: `K`-linear coordinate
  equivalences identifying `Matrix (Fin d) (Fin d) K` with `Fin d × Fin d → K` and pairs of
  `d × d` matrices with `Fin 2 × Fin d × Fin d → K`.
* `topologicalKrullDim_iUnion_le_zariskiClosure`,
  `topologicalKrullDim_affineZariski_image_linearEquiv`,
  `topologicalKrullDim_affineZariski_submodule`: finite cover upper bound via
  Zariski closures, invariance of subspace Zariski Krull dimension under `K`-linear equivalences,
  and exact equality `topologicalKrullDim W = Module.finrank K W` for linear subspaces over
  infinite fields.
* `fracPderiv`: formal partial derivative with respect to `k : σ` on
  `FractionRing (MvPolynomial σ K)`, accompanied by `fracPderiv_add`,
  `fracPderiv_mul`, `fracPderiv_div`,
  `fracPderiv_algebraMap`, `fracPderiv_C`,
  `fracPderiv_X`, and `fracPderiv_aeval`.
* `rank_fracPderiv_eq_of_algebraicIndependent`: over a characteristic-zero field `K`,
  any `K`-algebraically independent finite family `f : ι → FractionRing (MvPolynomial σ K)` has
  formal Jacobian matrix of full row rank `Fintype.card ι`.
* `ratJacobiMatrixAt`,
  `topologicalKrullDim_zariskiClosure_image_rat_le`,
  `topologicalKrullDim_image_rat_le`,
  `topologicalKrullDim_zariskiClosure_image_poly_le_of_rank_jacobi_le`,
  `topologicalKrullDim_image_poly_le_of_rank_jacobi_le`: point-evaluated
  rational Jacobian matrix and upper bounds on Zariski Krull dimension from pointwise Jacobian
  rank bounds on nonempty Zariski-open domains.

## Source correspondence

* Section 4 (proof of Lemma 1.1 and Theorem 4.1) of
  Jiachen Lu, *Noncommutative algebraic sets are not generically nc manifolds*,
  `arXiv:2610.33425v1`: algebraic dimension counting for rational and polynomial orbit/rank
  parametrizations of matrix solution strata in `𝕄_d² ≅ ℂ^{2d²}`.

## Formalization Notes

None.
-/

public section

open AlgebraicGeometry MvPolynomial Order Set TopologicalSpace Topology

namespace Papers.arxiv_2610_33425

/-! ### Matrix coordinate equivalences -/

section MatrixCoord

/-- Coordinate `K`-linear equivalence identifying `d × d` matrices over `K` with functions
`Fin d × Fin d → K` via `(i, j) ↦ A i j`. -/
@[expose]
def matEquivFun (K : Type*) (d : ℕ) [Semiring K] :
    Matrix (Fin d) (Fin d) K ≃ₗ[K] (Fin d × Fin d → K) where
  toFun A p := A p.1 p.2
  invFun f := Matrix.of fun i j ↦ f (i, j)
  left_inv _ := rfl
  right_inv _ := funext fun ⟨_, _⟩ ↦ rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem matEquivFun_def (K : Type*) (d : ℕ) [Semiring K]
    (A : Matrix (Fin d) (Fin d) K) :
    matEquivFun K d A = fun p : Fin d × Fin d ↦ A p.1 p.2 := by
  rfl

@[simp, grind =]
theorem matEquivFun_apply {K : Type*} {d : ℕ} [Semiring K]
    (A : Matrix (Fin d) (Fin d) K) (p : Fin d × Fin d) :
    matEquivFun K d A p = A p.1 p.2 := by
  rfl

@[simp, grind =]
theorem matEquivFun_symm_apply {K : Type*} {d : ℕ} [Semiring K]
    (f : Fin d × Fin d → K) (i j : Fin d) :
    (matEquivFun K d).symm f i j = f (i, j) := by
  rfl

/-- Coordinate `K`-linear equivalence identifying pairs of `d × d` matrices over `K` with
functions `Fin 2 × Fin d × Fin d → K`, sending index `0` to the first matrix and index `1` to
the second matrix. -/
def matPairEquivFun (K : Type*) (d : ℕ) [Semiring K] :
    (Matrix (Fin d) (Fin d) K × Matrix (Fin d) (Fin d) K) ≃ₗ[K]
      (Fin 2 × Fin d × Fin d → K) where
  toFun AB p := Fin.cases (AB.1 p.2.1 p.2.2) (fun _ ↦ AB.2 p.2.1 p.2.2) p.1
  invFun f := (Matrix.of fun i j ↦ f (0, i, j), Matrix.of fun i j ↦ f (1, i, j))
  left_inv _ := by
    ext _ _ <;> rfl
  right_inv _ := by
    funext ⟨k, _, _⟩
    fin_cases k <;> rfl
  map_add' _ _ := by
    funext ⟨k, _, _⟩
    fin_cases k <;> rfl
  map_smul' _ _ := by
    funext ⟨k, _, _⟩
    fin_cases k <;> rfl

theorem matPairEquivFun_def (K : Type*) (d : ℕ) [Semiring K]
    (AB : Matrix (Fin d) (Fin d) K × Matrix (Fin d) (Fin d) K) :
    matPairEquivFun K d AB =
      fun p : Fin 2 × Fin d × Fin d ↦
        Fin.cases (AB.1 p.2.1 p.2.2) (fun _ ↦ AB.2 p.2.1 p.2.2) p.1 := by
  rfl

@[simp, grind =]
theorem matPairEquivFun_apply_zero {K : Type*} {d : ℕ} [Semiring K]
    (AB : Matrix (Fin d) (Fin d) K × Matrix (Fin d) (Fin d) K) (i j : Fin d) :
    matPairEquivFun K d AB (0, i, j) = AB.1 i j := by
  rfl

@[simp, grind =]
theorem matPairEquivFun_apply_one {K : Type*} {d : ℕ} [Semiring K]
    (AB : Matrix (Fin d) (Fin d) K × Matrix (Fin d) (Fin d) K) (i j : Fin d) :
    matPairEquivFun K d AB (1, i, j) = AB.2 i j := by
  rfl

@[simp, grind =]
theorem matPairEquivFun_symm_fst_apply {K : Type*} {d : ℕ} [Semiring K]
    (f : Fin 2 × Fin d × Fin d → K) (i j : Fin d) :
    ((matPairEquivFun K d).symm f).1 i j = f (0, i, j) := by
  rfl

@[simp, grind =]
theorem matPairEquivFun_symm_snd_apply {K : Type*} {d : ℕ} [Semiring K]
    (f : Fin 2 × Fin d × Fin d → K) (i j : Fin d) :
    ((matPairEquivFun K d).symm f).2 i j = f (1, i, j) := by
  rfl

end MatrixCoord

/-! ### Zariski subspace and cover dimension helpers -/

section ZariskiSubspaceDim

/-- If `S ⊆ ⋃ i : α, Z i` for a finite index type `α`, then the subspace Zariski Krull dimension
of `S` is bounded above by the supremum of the subspace Zariski Krull dimensions of the Zariski
closures `MvPolynomial.zariskiClosure K (Z i)`. -/
theorem topologicalKrullDim_iUnion_le_zariskiClosure {K τ α : Type*} [Field K] [Finite α]
    {Z : α → Set (τ → K)} {S : Set (τ → K)} (hS : S ⊆ ⋃ i : α, Z i) :
    @topologicalKrullDim {y // y ∈ S}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K τ)) ≤
      ⨆ i, @topologicalKrullDim {y // y ∈ MvPolynomial.zariskiClosure K (Z i)}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K τ)) := by
  let _ : TopologicalSpace (τ → K) := affineZariskiTopology K τ
  refine topologicalKrullDim_iUnion_le (Z := fun i ↦ MvPolynomial.zariskiClosure K (Z i))
    (fun i ↦ ?_) (hS.trans (Set.iUnion_mono fun i ↦ (MvPolynomial.zariskiClosure K).le_closure _))
  rw [← closure_affineZariski_eq_zariskiClosure]
  exact isClosed_closure

/-- Every `K`-linear equivalence `e : (σ → K) ≃ₗ[K] (τ → K)` between finite-coordinate affine
spaces preserves the subspace Zariski Krull dimension of any subset `S ⊆ σ → K`. -/
theorem topologicalKrullDim_affineZariski_image_linearEquiv {K σ τ : Type*} [Field K]
    [Finite σ] [Finite τ] (e : (σ → K) ≃ₗ[K] (τ → K)) (S : Set (σ → K)) :
    @topologicalKrullDim {y // y ∈ e '' S}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K τ)) =
      @topologicalKrullDim {x // x ∈ S}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K σ)) := by
  let _ : TopologicalSpace (σ → K) := affineZariskiTopology K σ
  let _ : TopologicalSpace (τ → K) := affineZariskiTopology K τ
  have he_cont : Continuous e := LinearMap.continuous_affineZariski e.toLinearMap
  have he_symm_cont : Continuous e.symm := LinearMap.continuous_affineZariski e.symm.toLinearMap
  have hmem_symm (y : {y // y ∈ e '' S}) : e.symm y.1 ∈ S := by
    obtain ⟨x, hx, hxe⟩ := y.2
    simpa [← hxe] using hx
  have hmem_fwd (x : {x // x ∈ S}) : e x.1 ∈ e '' S := ⟨x.1, x.2, rfl⟩
  let hHomeo : {y // y ∈ e '' S} ≃ₜ {x // x ∈ S} :=
    { toFun := fun y ↦ ⟨e.symm y.1, hmem_symm y⟩
      invFun := fun x ↦ ⟨e x.1, hmem_fwd x⟩
      left_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
      right_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      continuous_toFun := (he_symm_cont.comp continuous_subtype_val).subtype_mk hmem_symm
      continuous_invFun := (he_cont.comp continuous_subtype_val).subtype_mk hmem_fwd }
  exact hHomeo.isHomeomorph.topologicalKrullDim_eq

/-- Over an infinite field `K` and finite coordinate type `σ`, the subspace Zariski Krull
dimension of any `K`-linear subspace `W : Submodule K (σ → K)` equals `Module.finrank K W`. -/
theorem topologicalKrullDim_affineZariski_submodule {K σ : Type*} [Field K] [Infinite K]
    [Finite σ] (W : Submodule K (σ → K)) :
    @topologicalKrullDim {x // x ∈ (W : Set (σ → K))}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K σ)) =
      (Module.finrank K W : WithBot ℕ∞) := by
  let _ : TopologicalSpace (σ → K) := affineZariskiTopology K σ
  let m : ℕ := Module.finrank K W
  let _ : TopologicalSpace (Fin m → K) := affineZariskiTopology K (Fin m)
  let b : Module.Basis (Fin m) K W := Module.finBasis K W
  obtain ⟨W', hWW'⟩ := Submodule.exists_isCompl W
  let fwdLin : (Fin m → K) →ₗ[K] (σ → K) := W.subtype ∘ₗ b.equivFun.symm.toLinearMap
  let bwdLin : (σ → K) →ₗ[K] (Fin m → K) := b.equivFun.toLinearMap ∘ₗ W.projectionOnto W' hWW'
  have hfwd_cont : Continuous fwdLin := LinearMap.continuous_affineZariski fwdLin
  have hbwd_cont : Continuous bwdLin := LinearMap.continuous_affineZariski bwdLin
  have hfwd_mem (u : Fin m → K) : fwdLin u ∈ (W : Set (σ → K)) := (b.equivFun.symm u).2
  let hHomeo : {x // x ∈ (W : Set (σ → K))} ≃ₜ (Fin m → K) :=
    { toFun := fun x ↦ bwdLin x.1
      invFun := fun u ↦ ⟨fwdLin u, hfwd_mem u⟩
      left_inv := fun x ↦ by
        apply Subtype.ext
        have hproj : W.projectionOnto W' hWW' x.1 = ⟨x.1, x.2⟩ :=
          Submodule.projectionOnto_apply_left hWW' ⟨x.1, x.2⟩
        change W.subtype (b.equivFun.symm (b.equivFun (W.projectionOnto W' hWW' x.1))) = x.1
        rw [hproj, b.equivFun.symm_apply_apply]
        rfl
      right_inv := fun u ↦ by
        change b.equivFun (W.projectionOnto W' hWW' (b.equivFun.symm u : σ → K)) = u
        rw [Submodule.projectionOnto_apply_left hWW' (b.equivFun.symm u),
          b.equivFun.apply_symm_apply]
      continuous_toFun := hbwd_cont.comp continuous_subtype_val
      continuous_invFun := hfwd_cont.subtype_mk hfwd_mem }
  rw [hHomeo.isHomeomorph.topologicalKrullDim_eq, topologicalKrullDim_affineZariski_eq]
  simp [m]

end ZariskiSubspaceDim

/-! ### Formal partial derivatives on `FractionRing (MvPolynomial σ K)` -/

section FracPDeriv

variable {K σ : Type*} [Field K]

/-- Bundled `K`-derivation extending `MvPolynomial.pderiv k` from `MvPolynomial σ K` to
`FractionRing (MvPolynomial σ K)`. -/
private noncomputable def fracPderivDerivation (k : σ) :
    Derivation K (FractionRing (MvPolynomial σ K)) (FractionRing (MvPolynomial σ K)) :=
  ((Algebra.linearMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K))).compDer
    (MvPolynomial.pderiv k)).extendOfIsLocalization (nonZeroDivisors (MvPolynomial σ K))

/-- Formal partial derivative with respect to variable `k : σ` on the rational function field
`FractionRing (MvPolynomial σ K)`. -/
noncomputable def fracPderiv (k : σ)
    (f : FractionRing (MvPolynomial σ K)) : FractionRing (MvPolynomial σ K) :=
  fracPderivDerivation k f

/-- `fracPderiv` agrees with `MvPolynomial.pderiv` on the image of
`MvPolynomial σ K` in `FractionRing (MvPolynomial σ K)`. -/
@[simp, grind =]
theorem fracPderiv_algebraMap (k : σ) (p : MvPolynomial σ K) :
    fracPderiv k (algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) p) =
      algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) (pderiv k p) := by
  simp [fracPderiv, fracPderivDerivation]

@[simp, grind =]
theorem fracPderiv_zero (k : σ) :
    fracPderiv k (0 : FractionRing (MvPolynomial σ K)) = 0 := by
  change fracPderivDerivation k 0 = 0
  exact map_zero (fracPderivDerivation k)

@[simp, grind =]
theorem fracPderiv_one (k : σ) :
    fracPderiv k (1 : FractionRing (MvPolynomial σ K)) = 0 := by
  change fracPderivDerivation k 1 = 0
  exact Derivation.map_one_eq_zero (fracPderivDerivation k)

/-- Additivity of `fracPderiv`. -/
@[simp, grind =]
theorem fracPderiv_add (k : σ) (f g : FractionRing (MvPolynomial σ K)) :
    fracPderiv k (f + g) = fracPderiv k f + fracPderiv k g :=
  map_add (fracPderivDerivation k) f g

@[simp, grind =]
theorem fracPderiv_neg (k : σ) (f : FractionRing (MvPolynomial σ K)) :
    fracPderiv k (-f) = -fracPderiv k f := by
  change fracPderivDerivation k (-f) = -fracPderivDerivation k f
  exact map_neg (fracPderivDerivation k) f

@[simp, grind =]
theorem fracPderiv_sub (k : σ) (f g : FractionRing (MvPolynomial σ K)) :
    fracPderiv k (f - g) = fracPderiv k f - fracPderiv k g := by
  change fracPderivDerivation k (f - g) = fracPderivDerivation k f - fracPderivDerivation k g
  exact map_sub (fracPderivDerivation k) f g

/-- Leibniz product rule for `fracPderiv`. -/
theorem fracPderiv_mul (k : σ) (f g : FractionRing (MvPolynomial σ K)) :
    fracPderiv k (f * g) = fracPderiv k f * g + f * fracPderiv k g := by
  have h := (fracPderivDerivation k).leibniz f g
  change fracPderiv k (f * g) = f • fracPderiv k g + g • fracPderiv k f at h
  rw [h, smul_eq_mul, smul_eq_mul]
  ring

private lemma fracPderiv_pow (k : σ) (f : FractionRing (MvPolynomial σ K)) (n : ℕ) :
    fracPderiv k (f ^ n) =
      (n : FractionRing (MvPolynomial σ K)) * f ^ (n - 1) * fracPderiv k f := by
  have h := (fracPderivDerivation k).leibniz_pow f n
  change fracPderiv k (f ^ n) = n • (f ^ (n - 1) • fracPderiv k f) at h
  rw [h, nsmul_eq_mul, smul_eq_mul, mul_assoc]

private lemma fracPderiv_sum {α : Type*} (k : σ) (s : Finset α)
    (g : α → FractionRing (MvPolynomial σ K)) :
    fracPderiv k (∑ a ∈ s, g a) = ∑ a ∈ s, fracPderiv k (g a) :=
  map_sum (fracPderivDerivation k) g s

/-- Quotient rule for `fracPderiv`. Holds unconditionally for all `f` and `g`
(including `g = 0`, where both sides vanish). -/
theorem fracPderiv_div (k : σ) (f g : FractionRing (MvPolynomial σ K)) :
    fracPderiv k (f / g) = (fracPderiv k f * g - f * fracPderiv k g) / g ^ 2 := by
  by_cases hg : g = 0
  · subst hg
    simp
  · have hmul : f / g * g = f := div_mul_cancel₀ f hg
    have hd := congrArg (fracPderiv k) hmul
    rw [fracPderiv_mul] at hd
    have hg2 : g ^ 2 ≠ 0 := pow_ne_zero 2 hg
    rw [eq_div_iff hg2]
    have hd' : fracPderiv k (f / g) * g ^ 2 + (f / g * g) * fracPderiv k g =
        fracPderiv k f * g := by
      linear_combination g * hd
    rw [hmul] at hd'
    linear_combination hd'

/-- Quotient-rule formula for `fracPderiv` on `Localization.mk n d`. -/
theorem fracPderiv_def (k : σ) (n : MvPolynomial σ K) (d : nonZeroDivisors (MvPolynomial σ K)) :
    fracPderiv k (Localization.mk n d) =
      (algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K))
          (pderiv k n * d.1 - n * pderiv k d.1)) /
        (algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) d.1) ^ 2 := by
  rw [FractionRing.mk_eq_div, fracPderiv_div, fracPderiv_algebraMap, fracPderiv_algebraMap,
    map_sub, map_mul, map_mul]

@[simp, grind =]
theorem fracPderiv_algebraMap_base (k : σ) (c : K) :
    fracPderiv k (algebraMap K (FractionRing (MvPolynomial σ K)) c) = 0 :=
  Derivation.map_algebraMap (fracPderivDerivation k) c

/-- Constant polynomials vanish under `fracPderiv`. -/
theorem fracPderiv_C (k : σ) (c : K) :
    fracPderiv k (algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) (C c)) = 0 := by
  rw [fracPderiv_algebraMap, pderiv_C, map_zero]

/-- Action of `fracPderiv` on coordinate generators `X j`. -/
theorem fracPderiv_X [DecidableEq σ] (k j : σ) :
    fracPderiv k (algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) (X j)) =
      if j = k then 1 else 0 := by
  rw [fracPderiv_algebraMap, pderiv_X, Pi.single_apply]
  split_ifs <;> simp

/-- `fracPderiv k` evaluates to `1` on the generator `X k`. -/
theorem fracPderiv_X_self (k : σ) :
    fracPderiv k (algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) (X k)) = 1 := by
  simp

/-- `fracPderiv k` vanishes on `X j` for `j ≠ k`. -/
theorem fracPderiv_X_of_ne {k j : σ} (h : j ≠ k) :
    fracPderiv k (algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) (X j)) = 0 := by
  simp [h]

/-- Chain rule for `fracPderiv` applied to `MvPolynomial.aeval b H` over a finite
variable type `τ`. -/
theorem fracPderiv_aeval {τ : Type*} [Fintype τ]
    (b : τ → FractionRing (MvPolynomial σ K)) (k : σ) (H : MvPolynomial τ K) :
    fracPderiv k (MvPolynomial.aeval b H) =
      ∑ i : τ, MvPolynomial.aeval b (pderiv i H) * fracPderiv k (b i) := by
  induction H using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C, fracPderiv_algebraMap_base]
    simp
  | add p q hp hq =>
    simp [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    classical
    rw [map_mul, aeval_X, fracPderiv_mul, hp, Finset.sum_mul]
    have hrhs (x : τ) :
        MvPolynomial.aeval b (pderiv x (p * X i)) * fracPderiv k (b x) =
          (if x = i then MvPolynomial.aeval b p * fracPderiv k (b i) else 0) +
            MvPolynomial.aeval b (pderiv x p) * fracPderiv k (b x) * b i := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, aeval_X]
      by_cases hxi : x = i
      · subst hxi
        rw [pderiv_X_self, map_one]
        simp only [↓reduceIte]
        ring
      · rw [pderiv_X_of_ne (Ne.symm hxi), map_zero]
        simp only [hxi, ↓reduceIte]
        ring
    simp_rw [hrhs]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i]
    simp only [Finset.mem_univ, ↓reduceIte]
    exact add_comm _ _

/-- Chain rule for `fracPderiv` over an arbitrary index type `τ`, summed over any
finite set `s` containing `H.vars`. -/
theorem fracPderiv_aeval_of_vars_subset {τ : Type*}
    (b : τ → FractionRing (MvPolynomial σ K)) (k : σ) {H : MvPolynomial τ K}
    {s : Finset τ} (hs : H.vars ⊆ s) :
    fracPderiv k (MvPolynomial.aeval b H) =
      ∑ i ∈ s, MvPolynomial.aeval b (pderiv i H) * fracPderiv k (b i) := by
  obtain ⟨q, rfl⟩ := exists_rename_eq_of_vars_subset_range H ((↑) : s → τ) Subtype.val_injective
    (by simpa using hs)
  rw [aeval_rename, fracPderiv_aeval, ← Finset.sum_coe_sort s]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pderiv_rename Subtype.val_injective, aeval_rename, Function.comp_apply]

end FracPDeriv

/-! ### Full Jacobian rank from algebraic independence in characteristic zero -/

section RankOfAlgebraicIndependent

private lemma isAlgebraic_fractionRing_over_vars {K σ : Type*} [Field K] :
    Algebra.IsAlgebraic
      (Algebra.adjoin K
        (Set.range fun j : σ ↦
          algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) (X j)))
      (FractionRing (MvPolynomial σ K)) := by
  let L := FractionRing (MvPolynomial σ K)
  let xStd : σ → L := fun j ↦ algebraMap (MvPolynomial σ K) L (X j)
  let A₀ : Subalgebra K L := Algebra.adjoin K (Set.range xStd)
  have halg_mem (p : MvPolynomial σ K) : algebraMap (MvPolynomial σ K) L p ∈ A₀ := by
    have heq : IsScalarTower.toAlgHom K (MvPolynomial σ K) L = MvPolynomial.aeval xStd :=
      MvPolynomial.algHom_ext fun j ↦ by simp [xStd]
    change IsScalarTower.toAlgHom K (MvPolynomial σ K) L p ∈ Algebra.adjoin K (Set.range xStd)
    rw [heq, ← MvPolynomial.aeval_range]
    exact ⟨p, rfl⟩
  refine ⟨fun z ↦ ?_⟩
  obtain ⟨⟨n, d⟩, hnd⟩ := IsLocalization.surj (nonZeroDivisors (MvPolynomial σ K)) z
  let d' : A₀ := ⟨algebraMap (MvPolynomial σ K) L d.1, halg_mem d.1⟩
  let n' : A₀ := ⟨algebraMap (MvPolynomial σ K) L n, halg_mem n⟩
  refine ⟨Polynomial.C d' * Polynomial.X - Polynomial.C n', ?_, ?_⟩
  · intro h0
    have hc1 := congrArg (fun q : Polynomial A₀ ↦ (q.coeff 1 : L)) h0
    simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
      Polynomial.coeff_C_of_ne_zero one_ne_zero, sub_zero, Polynomial.coeff_zero,
      ZeroMemClass.coe_zero, d'] at hc1
    have hd0 : d.1 ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.1 d.2
    exact hd0 ((IsFractionRing.to_map_eq_zero_iff (K := L)).1 hc1)
  · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
    change (d' : L) * z - (n' : L) = 0
    dsimp only [d', n']
    have hnd' : z * algebraMap (MvPolynomial σ K) L d.1 = algebraMap (MvPolynomial σ K) L n := hnd
    rw [mul_comm, hnd', sub_self]

private noncomputable def adjoinQuotSubfield {K L : Type*} [Field K] [Field L] [Algebra K L]
    {B : Set L} (hB : AlgebraicIndependent K ((↑) : B → L)) : Subfield L where
  carrier := {y : L | ∃ n d : MvPolynomial B K, d ≠ 0 ∧
    y = MvPolynomial.aeval ((↑) : B → L) n / MvPolynomial.aeval ((↑) : B → L) d}
  zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
  one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
  add_mem' := by
    rintro _ _ ⟨n₁, d₁, hd₁, rfl⟩ ⟨n₂, d₂, hd₂, rfl⟩
    have hd₁' : MvPolynomial.aeval ((↑) : B → L) d₁ ≠ 0 :=
      fun h0 ↦ hd₁ (hB.eq_zero_of_aeval_eq_zero _ h0)
    have hd₂' : MvPolynomial.aeval ((↑) : B → L) d₂ ≠ 0 :=
      fun h0 ↦ hd₂ (hB.eq_zero_of_aeval_eq_zero _ h0)
    refine ⟨n₁ * d₂ + d₁ * n₂, d₁ * d₂, mul_ne_zero hd₁ hd₂, ?_⟩
    simp only [map_add, map_mul]
    exact div_add_div _ _ hd₁' hd₂'
  neg_mem' := by
    rintro _ ⟨n, d, hd, rfl⟩
    exact ⟨-n, d, hd, by simp [neg_div]⟩
  mul_mem' := by
    rintro _ _ ⟨n₁, d₁, hd₁, rfl⟩ ⟨n₂, d₂, hd₂, rfl⟩
    exact ⟨n₁ * n₂, d₁ * d₂, mul_ne_zero hd₁ hd₂, by simp [map_mul, div_mul_div_comm]⟩
  inv_mem' := by
    rintro _ ⟨n, d, hd, rfl⟩
    by_cases hn : n = 0
    · exact ⟨0, 1, one_ne_zero, by simp [hn]⟩
    · exact ⟨d, n, hn, by rw [inv_div]⟩

/-- Over a characteristic-zero field `K`, if `f : ι → FractionRing (MvPolynomial σ K)` is
`K`-algebraically independent, then its formal Jacobian matrix
`Matrix.of fun i j ↦ fracPderiv j (f i)` has full row rank `Fintype.card ι`. -/
theorem rank_fracPderiv_eq_of_algebraicIndependent {K σ ι : Type*} [Field K] [CharZero K]
    [Fintype σ] [Fintype ι] {f : ι → FractionRing (MvPolynomial σ K)}
    (hf : AlgebraicIndependent K f) :
    (Matrix.of fun i j ↦ fracPderiv j (f i)).rank = Fintype.card ι := by
  classical
  let L := FractionRing (MvPolynomial σ K)
  let _ : CharZero L := charZero_of_inj_zero fun n hn ↦
    Nat.cast_eq_zero.1 ((algebraMap K L).injective (by simpa using hn))
  let xStd : σ → L := fun j ↦ algebraMap (MvPolynomial σ K) L (X j)
  obtain ⟨B, hfB, hB⟩ := exists_isTranscendenceBasis_superset (R := K) hf.coe_range
  have h_alg_vars : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range xStd)) L :=
    isAlgebraic_fractionRing_over_vars
  let sVars : Finset L := Finset.univ.image xStd
  have hsVars : (sVars : Set L) = Set.range xStd := by simp [sVars]
  have hcard_B_le : Cardinal.mk B ≤ (sVars.card : Cardinal) := by
    calc Cardinal.mk B = Algebra.trdeg K L := hB.cardinalMk_eq_trdeg
      _ ≤ Cardinal.mk (Set.range xStd) := Algebra.IsAlgebraic.trdeg_le_cardinalMk K (Set.range xStd)
      _ = Cardinal.mk (sVars : Set L) := by rw [hsVars]
      _ = (sVars.card : Cardinal) := Cardinal.mk_coe_finset
  have hB_fin : Finite B :=
    Cardinal.lt_aleph0_iff_finite.1 (hcard_B_le.trans_lt Cardinal.natCast_lt_aleph0)
  let _ : Fintype B := Fintype.ofFinite B
  have hcard_B_sigma : Fintype.card B ≤ Fintype.card σ := by
    have h1 : Fintype.card B ≤ sVars.card := by
      exact_mod_cast (Cardinal.mk_fintype B).symm.trans_le hcard_B_le
    exact h1.trans (by simpa [sVars] using Finset.card_image_le (f := xStd) (s := Finset.univ))
  let F : Subfield L := adjoinQuotSubfield hB.1
  let _ : CharZero F := charZero_of_inj_zero fun n hn ↦ by
    simpa using congrArg (fun x : F ↦ (x : L)) hn
  let φ : MvPolynomial B K →ₐ[K] L := MvPolynomial.aeval ((↑) : B → L)
  have hA_le_F (a : Algebra.adjoin K B) : a.1 ∈ F := by
    have hmem : a.1 ∈ φ.range := by
      rw [MvPolynomial.aeval_range, Subtype.range_coe]
      exact a.2
    obtain ⟨n, hn⟩ := hmem
    refine ⟨n, 1, one_ne_zero, ?_⟩
    rw [map_one, div_one]
    exact hn.symm
  have hx_int (k : σ) : IsIntegral F (xStd k) := by
    have halgA : IsAlgebraic (Algebra.adjoin K (Set.range ((↑) : B → L))) (xStd k) :=
      hB.isAlgebraic.1 (xStd k)
    rw [Subtype.range_coe] at halgA
    obtain ⟨q, hq0, hq_eval⟩ := halgA
    let ιAF : Algebra.adjoin K B →+* F :=
      { toFun := fun a ↦ ⟨a.1, hA_le_F a⟩
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl }
    have hι_inj : Function.Injective ιAF := fun a b hab ↦
      Subtype.ext (congrArg (fun x : F ↦ (x : L)) hab)
    have halgF : IsAlgebraic F (xStd k) :=
      ⟨q.map ιAF, (Polynomial.map_ne_zero_iff hι_inj).2 hq0, by
        rw [Polynomial.aeval_def, Polynomial.eval₂_map]
        exact hq_eval⟩
    exact halgF.isIntegral
  choose numY denY hdenY hy_eq using fun y : F ↦ y.2
  let αCoeff (y : F) (s : B) : L :=
    (φ (pderiv s (numY y)) * φ (denY y) - φ (numY y) * φ (pderiv s (denY y))) / (φ (denY y)) ^ 2
  have hderiv_F (y : F) (j : σ) :
      fracPderiv j (y : L) = ∑ s : B, αCoeff y s * fracPderiv j (s : L) := by
    conv_lhs => rw [hy_eq y]
    rw [fracPderiv_div, fracPderiv_aeval, fracPderiv_aeval]
    dsimp only [φ, αCoeff]
    simp_rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, div_eq_mul_inv]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    ring
  let pMin (k : σ) : Polynomial F := minpoly F (xStd k)
  let uVal (k : σ) : L := Polynomial.aeval (xStd k) (Polynomial.derivative (pMin k))
  have hu_ne (k : σ) : uVal k ≠ 0 :=
    (minpoly.irreducible (hx_int k)).separable.aeval_derivative_ne_zero (minpoly.aeval F (xStd k))
  let βCoeff (k : σ) (s : B) : L :=
    ∑ m ∈ (pMin k).support, αCoeff ((pMin k).coeff m) s * (xStd k) ^ m
  have hrel_k (k j : σ) :
      (∑ s : B, βCoeff k s * fracPderiv j (s : L)) + uVal k * fracPderiv j (xStd k) = 0 := by
    have hzero : Polynomial.aeval (xStd k) (pMin k) = 0 := minpoly.aeval F (xStd k)
    have hsum_eval : Polynomial.aeval (xStd k) (pMin k) =
        ∑ m ∈ (pMin k).support, (((pMin k).coeff m : F) : L) * (xStd k) ^ m := by
      conv_lhs => rw [(pMin k).as_sum_support_C_mul_X_pow, map_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
      rfl
    have hd0 : fracPderiv j (∑ m ∈ (pMin k).support, (((pMin k).coeff m : F) : L) * (xStd k) ^ m) =
        0 := by
      rw [← hsum_eval, hzero, fracPderiv_zero]
    rw [fracPderiv_sum] at hd0
    have hterm (m : ℕ) :
        fracPderiv j ((((pMin k).coeff m : F) : L) * (xStd k) ^ m) =
          (∑ s : B, αCoeff ((pMin k).coeff m) s * (xStd k) ^ m * fracPderiv j (s : L)) +
            (((pMin k).coeff m : F) : L) * (m : L) *
              (xStd k) ^ (m - 1) * fracPderiv j (xStd k) := by
      rw [fracPderiv_mul, hderiv_F, fracPderiv_pow, Finset.sum_mul]
      congr 1
      · refine Finset.sum_congr rfl fun s _ ↦ ?_
        ring
      · ring
    simp_rw [hterm] at hd0
    rw [Finset.sum_add_distrib, Finset.sum_comm] at hd0
    have hu_eq : uVal k =
        ∑ m ∈ (pMin k).support, (((pMin k).coeff m : F) : L) * (m : L) * (xStd k) ^ (m - 1) := by
      dsimp only [uVal]
      conv_lhs => rw [(pMin k).as_sum_support_C_mul_X_pow, map_sum, map_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Polynomial.derivative_C_mul_X_pow, map_mul, Polynomial.aeval_C, map_mul, map_natCast,
        map_pow, Polynomial.aeval_X]
      rfl
    rw [← hd0]
    congr 1
    · refine Finset.sum_congr rfl fun s _ ↦ ?_
      dsimp only [βCoeff]
      rw [Finset.sum_mul]
    · rw [hu_eq, Finset.sum_mul]
  let M : Matrix σ B L := Matrix.of fun k s ↦ -βCoeff k s / uVal k
  let JB : Matrix B σ L := Matrix.of fun s j ↦ fracPderiv j (s : L)
  have hMJB : M * JB = (1 : Matrix σ σ L) := by
    ext k j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum_s :
        ∑ s : B, M k s * JB s j =
          -(uVal k)⁻¹ * ∑ s : B, βCoeff k s * fracPderiv j (s : L) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      dsimp only [M, JB, Matrix.of_apply]
      ring
    rw [hsum_s]
    have hsub : ∑ s : B, βCoeff k s * fracPderiv j (s : L) = -uVal k * fracPderiv j (xStd k) := by
      linear_combination hrel_k k j
    rw [hsub, show -(uVal k)⁻¹ * (-uVal k * fracPderiv j (xStd k)) =
        ((uVal k)⁻¹ * uVal k) * fracPderiv j (xStd k) by ring,
      inv_mul_cancel₀ (hu_ne k), one_mul]
    dsimp only [xStd]
    rw [fracPderiv_X]
  have hrank_sigma : Fintype.card σ ≤ JB.rank := by
    calc Fintype.card σ = (1 : Matrix σ σ L).rank := (Matrix.rank_one).symm
      _ = (M * JB).rank := by rw [hMJB]
      _ ≤ JB.rank := Matrix.rank_mul_le_right M JB
  have hrank_JB_le : JB.rank ≤ Fintype.card B := JB.rank_le_card_height
  have hrank_JB : JB.rank = Fintype.card B := by omega
  have hli_JB : LinearIndependent L JB.row :=
    Matrix.vecMul_injective_iff.1 (JB.rank_eq_card_iff_vecMul_injective.1 hrank_JB)
  let emb : ι ↪ B :=
    ⟨fun i ↦ ⟨f i, hfB ⟨i, rfl⟩⟩, fun i₁ i₂ h ↦ hf.injective (congrArg Subtype.val h)⟩
  let Jf : Matrix ι σ L := Matrix.of fun i j ↦ fracPderiv j (f i)
  have hli_Jf : LinearIndependent L Jf.row := by
    have hrow : Jf.row = JB.row ∘ emb := rfl
    rw [hrow]
    exact hli_JB.comp emb emb.injective
  exact hli_Jf.rank_matrix

end RankOfAlgebraicIndependent

/-! ### Point-evaluated rational Jacobian and Zariski Krull dimension upper bounds -/

section RationalJacobianDim

/-- Point-evaluated Jacobian matrix of a rational map `x ↦ (fun i ↦ P i (x) / D i (x))` at
`v : σ → K`, with `(i, j)` entry `(∂_j(P i)(v) D i(v) - P i(v) ∂_j(D i)(v)) / D i(v)²`. -/
noncomputable def ratJacobiMatrixAt {K σ τ : Type*} [Field K]
    (P D : τ → MvPolynomial σ K) (v : σ → K) : Matrix τ σ K :=
  Matrix.of fun i j ↦
    (eval v (pderiv j (P i)) * eval v (D i) - eval v (P i) * eval v (pderiv j (D i))) /
      (eval v (D i)) ^ 2

theorem ratJacobiMatrixAt_def {K σ τ : Type*} [Field K]
    (P D : τ → MvPolynomial σ K) (v : σ → K) :
    ratJacobiMatrixAt P D v =
      Matrix.of fun i j ↦
        (eval v (pderiv j (P i)) * eval v (D i) - eval v (P i) * eval v (pderiv j (D i))) /
          (eval v (D i)) ^ 2 := by
  rfl

@[simp, grind =]
theorem ratJacobiMatrixAt_apply {K σ τ : Type*} [Field K]
    (P D : τ → MvPolynomial σ K) (v : σ → K) (i : τ) (j : σ) :
    ratJacobiMatrixAt P D v i j =
      (eval v (pderiv j (P i)) * eval v (D i) - eval v (P i) * eval v (pderiv j (D i))) /
        (eval v (D i)) ^ 2 := by
  rfl

/-- Entry formula for `ratJacobiMatrixAt` written with `MvPolynomial.aeval`. -/
theorem ratJacobiMatrixAt_apply_aeval {K σ τ : Type*} [Field K]
    (P D : τ → MvPolynomial σ K) (v : σ → K) (i : τ) (j : σ) :
    ratJacobiMatrixAt P D v i j =
      (aeval v (pderiv j (P i)) * aeval v (D i) - aeval v (P i) * aeval v (pderiv j (D i))) /
        (aeval v (D i)) ^ 2 := by
  simp [aeval_eq_eval]

@[simp]
theorem ratJacobiMatrixAt_const_one {K σ τ : Type*} [Field K]
    (P : τ → MvPolynomial σ K) (v : σ → K) :
    ratJacobiMatrixAt P (fun _ ↦ 1) v = TauCeti.jacobiMatrixAt P v := by
  ext i j
  simp

private lemma exists_clearDenom_submonoid {K σ τ : Type*} [Field K]
    (P D : τ → MvPolynomial σ K) {U : Set (σ → K)}
    (hU_ne : U.Nonempty) (hD : ∀ x ∈ U, ∀ i, MvPolynomial.aeval x (D i) ≠ 0)
    (q : MvPolynomial τ K) :
    ∃ (r : MvPolynomial σ K) (e : Submonoid.closure (Set.range D)),
      algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) e.1 *
          MvPolynomial.aeval
            (fun i ↦ algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) (P i) /
              algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) (D i)) q =
        algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) r ∧
      ∀ x ∈ U,
        MvPolynomial.aeval x e.1 *
          MvPolynomial.aeval (fun i ↦ MvPolynomial.aeval x (P i) / MvPolynomial.aeval x (D i)) q =
        MvPolynomial.aeval x r := by
  let L := FractionRing (MvPolynomial σ K)
  let g : τ → L := fun i ↦
    algebraMap (MvPolynomial σ K) L (P i) / algebraMap (MvPolynomial σ K) L (D i)
  let f (x : σ → K) (i : τ) : K := MvPolynomial.aeval x (P i) / MvPolynomial.aeval x (D i)
  obtain ⟨x₀, hx₀⟩ := hU_ne
  have hDi_ne (i : τ) : algebraMap (MvPolynomial σ K) L (D i) ≠ 0 := by
    rw [ne_eq, IsFractionRing.to_map_eq_zero_iff]
    intro h0
    exact hD x₀ hx₀ i (by simp [h0])
  induction q using MvPolynomial.induction_on with
  | C c =>
    refine ⟨C c, 1, ?_, fun x _ ↦ ?_⟩
    · rw [Submonoid.coe_one, map_one, one_mul, MvPolynomial.aeval_C,
        IsScalarTower.algebraMap_apply K (MvPolynomial σ K) L, MvPolynomial.algebraMap_eq]
    · simp
  | add q₁ q₂ ih₁ ih₂ =>
    obtain ⟨r₁, e₁, hg₁, hf₁⟩ := ih₁
    obtain ⟨r₂, e₂, hg₂, hf₂⟩ := ih₂
    refine ⟨e₂.1 * r₁ + e₁.1 * r₂, e₁ * e₂, ?_, fun x hx ↦ ?_⟩
    · calc algebraMap (MvPolynomial σ K) L (e₁ * e₂).1 * MvPolynomial.aeval g (q₁ + q₂)
          = algebraMap _ L e₂.1 * (algebraMap _ L e₁.1 * MvPolynomial.aeval g q₁) +
              algebraMap _ L e₁.1 * (algebraMap _ L e₂.1 * MvPolynomial.aeval g q₂) := by
            simp only [Submonoid.coe_mul, map_mul, map_add]
            ring
        _ = algebraMap (MvPolynomial σ K) L (e₂.1 * r₁ + e₁.1 * r₂) := by
            rw [hg₁, hg₂, map_add, map_mul, map_mul]
    · calc MvPolynomial.aeval x (e₁ * e₂).1 * MvPolynomial.aeval (f x) (q₁ + q₂)
          = MvPolynomial.aeval x e₂.1 * (MvPolynomial.aeval x e₁.1 * MvPolynomial.aeval (f x) q₁) +
              MvPolynomial.aeval x e₁.1 *
                (MvPolynomial.aeval x e₂.1 * MvPolynomial.aeval (f x) q₂) := by
            simp only [Submonoid.coe_mul, map_mul, map_add]
            ring
        _ = MvPolynomial.aeval x (e₂.1 * r₁ + e₁.1 * r₂) := by
            rw [hf₁ x hx, hf₂ x hx, map_add, map_mul, map_mul]
  | mul_X q₁ i ih =>
    obtain ⟨r₁, e₁, hg₁, hf₁⟩ := ih
    let dMem : Submonoid.closure (Set.range D) := ⟨D i, Submonoid.subset_closure ⟨i, rfl⟩⟩
    refine ⟨r₁ * P i, e₁ * dMem, ?_, fun x hx ↦ ?_⟩
    · calc algebraMap (MvPolynomial σ K) L (e₁ * dMem).1 * MvPolynomial.aeval g (q₁ * X i)
          = (algebraMap _ L e₁.1 * MvPolynomial.aeval g q₁) *
              (algebraMap _ L (D i) * g i) := by
            simp only [Submonoid.coe_mul, dMem, map_mul, aeval_X]
            ring
        _ = algebraMap (MvPolynomial σ K) L (r₁ * P i) := by
            rw [hg₁, mul_div_cancel₀ _ (hDi_ne i), map_mul]
    · calc MvPolynomial.aeval x (e₁ * dMem).1 * MvPolynomial.aeval (f x) (q₁ * X i)
          = (MvPolynomial.aeval x e₁.1 * MvPolynomial.aeval (f x) q₁) *
              (MvPolynomial.aeval x (D i) * f x i) := by
            simp only [Submonoid.coe_mul, dMem, map_mul, aeval_X]
            ring
        _ = MvPolynomial.aeval x (r₁ * P i) := by
            rw [hf₁ x hx, mul_div_cancel₀ _ (hD x hx i), map_mul]

/-- **Rational Jacobian dimension upper bound.** Over a characteristic-zero field `K`, for any
nonempty Zariski-open subset `U ⊆ σ → K` and rational map
`x ↦ (fun i ↦ MvPolynomial.aeval x (P i) / MvPolynomial.aeval x (D i))` regular on `U`
(`∀ x ∈ U, ∀ i, MvPolynomial.aeval x (D i) ≠ 0`), if `(ratJacobiMatrixAt P D x).rank ≤ r` for all
`x ∈ U`, then the Zariski closure of the image of `U` has topological Krull dimension `≤ r`. -/
theorem topologicalKrullDim_zariskiClosure_image_rat_le {K σ τ : Type*} [Field K] [CharZero K]
    [Fintype σ] [Finite τ] {U : Set (σ → K)}
    (hU_open : @IsOpen (σ → K) (affineZariskiTopology K σ) U) (hU_ne : U.Nonempty)
    (P D : τ → MvPolynomial σ K) (hD : ∀ x ∈ U, ∀ i, MvPolynomial.aeval x (D i) ≠ 0)
    {r : ℕ} (hrank : ∀ x ∈ U, (ratJacobiMatrixAt P D x).rank ≤ r) :
    @topologicalKrullDim
        {y // y ∈ MvPolynomial.zariskiClosure K
          ((fun x i ↦ MvPolynomial.aeval x (P i) / MvPolynomial.aeval x (D i)) '' U)}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K τ)) ≤
      (r : WithBot ℕ∞) := by
  classical
  let _ : TopologicalSpace (σ → K) := affineZariskiTopology K σ
  let f : (σ → K) → (τ → K) := fun x i ↦ MvPolynomial.aeval x (P i) / MvPolynomial.aeval x (D i)
  let I : Ideal (MvPolynomial τ K) := MvPolynomial.vanishingIdeal K (f '' U)
  let A := MvPolynomial τ K ⧸ I
  let L := FractionRing (MvPolynomial σ K)
  have hU_irr : @IsIrreducible (σ → K) (affineZariskiTopology K σ) U :=
    isIrreducible_affineZariski_open_nonempty hU_open hU_ne
  have hI_prime : I.IsPrime :=
    isIrreducible_affineZariski_iff_isPrime_vanishingIdeal.1
      (isIrreducible_affineZariski_image_rat P D hU_irr hD)
  let _ : IsDomain A := (Ideal.Quotient.isDomain_iff_prime I).2 hI_prime
  have hfg_A : Algebra.FiniteType K A :=
    Algebra.FiniteType.of_surjective _ (Ideal.Quotient.mkₐ_surjective K I)
  have hU_van : MvPolynomial.vanishingIdeal K U = ⊥ := by
    have : PreirreducibleSpace (σ → K) := ⟨isIrreducible_affineZariski_univ.isPreirreducible⟩
    exact dense_affineZariski_iff_vanishingIdeal_eq_bot.1 (hU_open.dense hU_ne)
  have he_ne_on_U {p : MvPolynomial σ K} (hp : p ∈ Submonoid.closure (Set.range D))
      {x : σ → K} (hx : x ∈ U) : MvPolynomial.aeval x p ≠ 0 := by
    induction hp using Submonoid.closure_induction with
    | mem _ hmem =>
      obtain ⟨i, rfl⟩ := hmem
      exact hD x hx i
    | one => simp
    | mul _ _ _ _ ih₁ ih₂ =>
      rw [map_mul]
      exact mul_ne_zero ih₁ ih₂
  obtain ⟨x₀, hx₀⟩ := hU_ne
  let g : τ → L := fun i ↦
    algebraMap (MvPolynomial σ K) L (P i) / algebraMap (MvPolynomial σ K) L (D i)
  have hg_ker (q : MvPolynomial τ K) : MvPolynomial.aeval g q = 0 ↔ q ∈ I := by
    obtain ⟨rPoly, eSub, hg_eq, hf_eq⟩ := exists_clearDenom_submonoid P D ⟨x₀, hx₀⟩ hD q
    have he_ne_L : algebraMap (MvPolynomial σ K) L eSub.1 ≠ 0 := by
      rw [ne_eq, IsFractionRing.to_map_eq_zero_iff]
      intro h0
      exact he_ne_on_U eSub.2 hx₀ (by simp [h0])
    calc MvPolynomial.aeval g q = 0
        ↔ algebraMap (MvPolynomial σ K) L eSub.1 * MvPolynomial.aeval g q = 0 :=
          (mul_eq_zero_iff_left he_ne_L).symm
      _ ↔ algebraMap (MvPolynomial σ K) L rPoly = 0 := by rw [hg_eq]
      _ ↔ rPoly = 0 := IsFractionRing.to_map_eq_zero_iff
      _ ↔ rPoly ∈ MvPolynomial.vanishingIdeal K U := by rw [hU_van, Ideal.mem_bot]
      _ ↔ ∀ x ∈ U, MvPolynomial.aeval x rPoly = 0 := MvPolynomial.mem_vanishingIdeal_iff
      _ ↔ ∀ x ∈ U, MvPolynomial.aeval x eSub.1 * MvPolynomial.aeval (f x) q = 0 :=
          forall₂_congr fun x hx ↦ by rw [hf_eq x hx]
      _ ↔ ∀ x ∈ U, MvPolynomial.aeval (f x) q = 0 :=
          forall₂_congr fun x hx ↦ mul_eq_zero_iff_left (he_ne_on_U eSub.2 hx)
      _ ↔ q ∈ I := by
          simp [I, MvPolynomial.mem_vanishingIdeal_iff]
  let ψ : A →ₐ[K] L := Ideal.Quotient.liftₐ I (MvPolynomial.aeval g) fun q hq ↦ (hg_ker q).2 hq
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact (Ideal.Quotient.eq_zero_iff_mem).2 ((hg_ker q).1 ha)
  let gen : τ → A := fun i ↦ Ideal.Quotient.mk I (MvPolynomial.X i)
  have hadj_gen : Algebra.adjoin K (Set.range gen) = ⊤ := by
    have hrange : ((Ideal.Quotient.mkₐ K I).comp (MvPolynomial.aeval MvPolynomial.X)).range =
        Algebra.adjoin K (Set.range gen) := by
      have heq : (Ideal.Quotient.mkₐ K I).comp (MvPolynomial.aeval MvPolynomial.X) =
          MvPolynomial.aeval gen :=
        MvPolynomial.algHom_ext fun i ↦ by simp [gen]
      rw [heq, MvPolynomial.aeval_range]
    rw [← hrange, MvPolynomial.aeval_X_left, AlgHom.comp_id, AlgHom.range_eq_top]
    exact Ideal.Quotient.mkₐ_surjective K I
  have halg_A : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range gen)) A := by
    refine ⟨fun a ↦ ?_⟩
    let aSub : Algebra.adjoin K (Set.range gen) := ⟨a, by rw [hadj_gen]; trivial⟩
    refine ⟨Polynomial.X - Polynomial.C aSub, ?_, ?_⟩
    · intro h0
      have hc1 := congrArg
        (fun p : Polynomial (Algebra.adjoin K (Set.range gen)) ↦ (p.coeff 1 : A)) h0
      simp at hc1
    · simp [aSub]
  obtain ⟨B₀, hB₀_sub, hB₀⟩ :=
    (isAlgebraic_iff_exists_isTranscendenceBasis_subset (R := K) (A := A)
      (s := Set.range gen)).1 halg_A
  have hB₀_fin : Finite B₀ := (Set.finite_range gen).subset hB₀_sub
  let _ : Fintype B₀ := Fintype.ofFinite B₀
  let s : ℕ := Fintype.card B₀
  have hs_trdeg : (Algebra.trdeg K A).toNat = s := by
    rw [← hB₀.cardinalMk_eq_trdeg, Cardinal.mk_fintype, Cardinal.toNat_natCast]
  let eB : Fin s ≃ B₀ := (Fintype.equivFin B₀).symm
  choose idx hidx using fun b : B₀ ↦ hB₀_sub b.2
  have hidx_inj : Function.Injective idx := fun b₁ b₂ h ↦
    Subtype.ext (by rw [← hidx b₁, ← hidx b₂, h])
  let rIdx : Fin s ↪ τ := eB.toEmbedding.trans ⟨idx, hidx_inj⟩
  have hgen_rIdx : AlgebraicIndependent K (gen ∘ rIdx) := by
    have heq : gen ∘ rIdx = ((↑) : B₀ → A) ∘ eB := funext fun a ↦ hidx (eB a)
    rw [heq]
    exact hB₀.1.comp eB eB.injective
  have hg_rIdx : AlgebraicIndependent K (g ∘ rIdx) := by
    refine algebraicIndependent_iff.2 fun q hq ↦ ?_
    have hcomp : MvPolynomial.aeval (g ∘ rIdx) q = ψ (MvPolynomial.aeval (gen ∘ rIdx) q) := by
      have heq : ψ.comp (MvPolynomial.aeval (gen ∘ rIdx)) = MvPolynomial.aeval (g ∘ rIdx) :=
        MvPolynomial.algHom_ext fun a ↦ by
          simp only [AlgHom.comp_apply, aeval_X, Function.comp_apply]
          change (MvPolynomial.aeval g) (X (rIdx a)) = g (rIdx a)
          exact aeval_X g (rIdx a)
      exact (DFunLike.congr_fun heq q).symm
    rw [hcomp] at hq
    exact hgen_rIdx.eq_zero_of_aeval_eq_zero q (hψ_inj (hq.trans (map_zero ψ).symm))
  have hrank_L : (Matrix.of fun (a : Fin s) (j : σ) ↦ fracPderiv j (g (rIdx a))).rank = s := by
    simpa [s] using rank_fracPderiv_eq_of_algebraicIndependent hg_rIdx
  obtain ⟨rEmb, cIdx, hdet_L⟩ :=
    Matrix.le_rank_iff_exists_det_submatrix_ne_zero.1 hrank_L.symm.le
  let rIdx' : Fin s ↪ τ := rEmb.trans rIdx
  let Npoly : Matrix (Fin s) (Fin s) (MvPolynomial σ K) :=
    Matrix.of fun a b ↦
      pderiv (cIdx b) (P (rIdx' a)) * D (rIdx' a) - P (rIdx' a) * pderiv (cIdx b) (D (rIdx' a))
  have hsub_eq :
      ((Matrix.of fun (a : Fin s) (j : σ) ↦ fracPderiv j (g (rIdx a))).submatrix rEmb cIdx) =
        Matrix.diagonal (fun a : Fin s ↦ (algebraMap (MvPolynomial σ K) L (D (rIdx' a) ^ 2))⁻¹) *
          (algebraMap (MvPolynomial σ K) L).mapMatrix Npoly := by
    ext a b
    rw [Matrix.submatrix_apply, Matrix.of_apply, Matrix.diagonal_mul, RingHom.mapMatrix_apply,
      Matrix.map_apply]
    change fracPderiv (cIdx b) (g (rIdx' a)) =
      (algebraMap (MvPolynomial σ K) L (D (rIdx' a) ^ 2))⁻¹ *
        algebraMap (MvPolynomial σ K) L (Npoly a b)
    dsimp only [g, Npoly, Matrix.of_apply]
    rw [fracPderiv_div, fracPderiv_algebraMap, fracPderiv_algebraMap, div_eq_inv_mul, map_pow,
      map_sub, map_mul, map_mul]
  have hN_det_ne : Npoly.det ≠ 0 := by
    intro h0
    apply hdet_L
    rw [hsub_eq, Matrix.det_mul, ← RingHom.map_det, h0, map_zero, mul_zero]
  let Vopen : Set (σ → K) := {x : σ → K | MvPolynomial.aeval x Npoly.det ≠ 0}
  have hV_open : @IsOpen (σ → K) (affineZariskiTopology K σ) Vopen :=
    isOpen_affineZariski_basicOpen Npoly.det
  have hV_ne : Vopen.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hmem : Npoly.det ∈ MvPolynomial.vanishingIdeal K (Set.univ : Set (σ → K)) := by
      intro x _
      by_contra hnx
      have hxV : x ∈ Vopen := hnx
      rw [hemp] at hxV
      exact hxV
    rw [MvPolynomial.vanishingIdeal_univ, Ideal.mem_bot] at hmem
    exact hN_det_ne hmem
  obtain ⟨v, _, hvU, hvV⟩ :=
    isIrreducible_affineZariski_univ.isPreirreducible U Vopen hU_open hV_open ⟨x₀, trivial, hx₀⟩
      (by obtain ⟨w, hw⟩ := hV_ne; exact ⟨w, trivial, hw⟩)
  have hsub_v :
      (ratJacobiMatrixAt P D v).submatrix rIdx' cIdx =
        Matrix.diagonal (fun a : Fin s ↦ ((eval v (D (rIdx' a))) ^ 2)⁻¹) *
          (MvPolynomial.eval v).mapMatrix Npoly := by
    ext a b
    rw [Matrix.submatrix_apply, ratJacobiMatrixAt_apply, Matrix.diagonal_mul,
      RingHom.mapMatrix_apply, Matrix.map_apply, div_eq_inv_mul]
    simp [Npoly, map_sub, map_mul]
  have hdet_v : ((ratJacobiMatrixAt P D v).submatrix rIdx' cIdx).det ≠ 0 := by
    rw [hsub_v, Matrix.det_mul, Matrix.det_diagonal, ← RingHom.map_det]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun a _ ↦ ?_) ?_
    · exact inv_ne_zero (pow_ne_zero 2 (by simpa [aeval_eq_eval] using hD v hvU (rIdx' a)))
    · simpa [Vopen, aeval_eq_eval] using hvV
  have hs_le_r : s ≤ r :=
    (Matrix.le_rank_iff_exists_det_submatrix_ne_zero.2 ⟨rIdx', cIdx, hdet_v⟩).trans (hrank v hvU)
  refine (topologicalKrullDim_subspace_le_ringKrullDim_quotient _).trans ?_
  rw [MvPolynomial.vanishingIdeal_zariskiClosure]
  change ringKrullDim A ≤ (r : WithBot ℕ∞)
  rw [TauCeti.ringKrullDim_eq_toNat_trdeg K A, hs_trdeg]
  exact_mod_cast hs_le_r

/-- Corollary of `topologicalKrullDim_zariskiClosure_image_rat_le` for the rational image itself. -/
theorem topologicalKrullDim_image_rat_le {K σ τ : Type*} [Field K] [CharZero K]
    [Fintype σ] [Finite τ] {U : Set (σ → K)}
    (hU_open : @IsOpen (σ → K) (affineZariskiTopology K σ) U) (hU_ne : U.Nonempty)
    (P D : τ → MvPolynomial σ K) (hD : ∀ x ∈ U, ∀ i, MvPolynomial.aeval x (D i) ≠ 0)
    {r : ℕ} (hrank : ∀ x ∈ U, (ratJacobiMatrixAt P D x).rank ≤ r) :
    @topologicalKrullDim
        {y // y ∈ (fun x i ↦ MvPolynomial.aeval x (P i) / MvPolynomial.aeval x (D i)) '' U}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K τ)) ≤
      (r : WithBot ℕ∞) := by
  let _ : TopologicalSpace (τ → K) := affineZariskiTopology K τ
  exact (topologicalKrullDim_subspace_mono ((MvPolynomial.zariskiClosure K).le_closure _)).trans
    (topologicalKrullDim_zariskiClosure_image_rat_le hU_open hU_ne P D hD hrank)

/-- Polynomial specialization of `topologicalKrullDim_zariskiClosure_image_rat_le`: over a
characteristic-zero field `K`, if `(TauCeti.jacobiMatrixAt P x).rank ≤ r` for every `x` in a
nonempty Zariski-open subset `U ⊆ σ → K`, then the Zariski closure of `P(U)` has topological Krull
dimension at most `r`. -/
theorem topologicalKrullDim_zariskiClosure_image_poly_le_of_rank_jacobi_le
    {K σ τ : Type*} [Field K] [CharZero K] [Fintype σ] [Finite τ] {U : Set (σ → K)}
    (hU_open : @IsOpen (σ → K) (affineZariskiTopology K σ) U) (hU_ne : U.Nonempty)
    (P : τ → MvPolynomial σ K)
    {r : ℕ} (hrank : ∀ x ∈ U, (TauCeti.jacobiMatrixAt P x).rank ≤ r) :
    @topologicalKrullDim
        {y // y ∈ MvPolynomial.zariskiClosure K ((fun x i ↦ MvPolynomial.aeval x (P i)) '' U)}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K τ)) ≤
      (r : WithBot ℕ∞) := by
  have hrat := topologicalKrullDim_zariskiClosure_image_rat_le hU_open hU_ne P
    (fun _ : τ ↦ (1 : MvPolynomial σ K))
    (fun (x : σ → K) _ (_ : τ) ↦ by simp) (r := r)
    (fun (x : σ → K) hx ↦ by simpa using hrank x hx)
  have heq :
      (fun (x : σ → K) (i : τ) ↦
        MvPolynomial.aeval x (P i) / MvPolynomial.aeval x (1 : MvPolynomial σ K)) =
      fun (x : σ → K) (i : τ) ↦ MvPolynomial.aeval x (P i) := by
    ext x i
    simp
  rwa [heq] at hrat

/-- Polynomial specialization of `topologicalKrullDim_image_rat_le` for the image `P(U)` itself. -/
theorem topologicalKrullDim_image_poly_le_of_rank_jacobi_le
    {K σ τ : Type*} [Field K] [CharZero K] [Fintype σ] [Finite τ] {U : Set (σ → K)}
    (hU_open : @IsOpen (σ → K) (affineZariskiTopology K σ) U) (hU_ne : U.Nonempty)
    (P : τ → MvPolynomial σ K)
    {r : ℕ} (hrank : ∀ x ∈ U, (TauCeti.jacobiMatrixAt P x).rank ≤ r) :
    @topologicalKrullDim
        {y // y ∈ (fun x i ↦ MvPolynomial.aeval x (P i)) '' U}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K τ)) ≤
      (r : WithBot ℕ∞) := by
  let _ : TopologicalSpace (τ → K) := affineZariskiTopology K τ
  exact (topologicalKrullDim_subspace_mono ((MvPolynomial.zariskiClosure K).le_closure _)).trans
    (topologicalKrullDim_zariskiClosure_image_poly_le_of_rank_jacobi_le hU_open hU_ne P hrank)

end RationalJacobianDim

attribute [nolint defsWithUnderscore] matEquivFun matPairEquivFun fracPderiv ratJacobiMatrixAt

end Papers.arxiv_2610_33425
