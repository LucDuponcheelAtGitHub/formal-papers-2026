module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandipan Dutta, Krishnendu Gongopadhyay,
   Rahul Mondal, "On the Product of Coninvolutory Affine Transformations", arXiv:2603.10719,
   https://arxiv.org/abs/2603.10719. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Affine Transformations over $\mathbb{C}^n$, $c$-Reversibility, and Consimilarity

This module formalizes the complex affine group $\mathrm{Aff}(n, \mathbb{C})$, its semidirect
product decomposition $\mathrm{GL}(n, \mathbb{C}) \ltimes \mathbb{C}^n$, entrywise complex
conjugation on $\mathrm{GL}(n, \mathbb{C})$ and $\mathrm{Aff}(n, \mathbb{C})$, coninvolutions,
$c$-reversibility, strong $c$-reversibility, consimilarity, $k$-fold coninvolution products,
conjugation invariance, and the characterization of strongly $c$-reversible elements as products
of two coninvolutions. All results are proved under standard Lean axioms.

## Main declarations

* `AffComplex`, `affOfPair`, `linearPart`, `linearPartHom`, `transPart`, `affAction`,
  `affEquivSemidirect`: canonical model `(Fin n → ℂ) ≃ᵃ[ℂ] (Fin n → ℂ)` of
  $\mathrm{Aff}(n, \mathbb{C})$, pair constructor `x ↦ A *ᵥ x + v`, linear and translation
  projections, and the group isomorphism to the semidirect product.
* `conjGL`, `conjAff`: entrywise complex conjugation automorphisms of $\mathrm{GL}(n, \mathbb{C})$
  and $\mathrm{Aff}(n, \mathbb{C})$.
* `IsConinvolution`, `IsCReversible`, `IsStronglyCReversible`, `IsConsimilar`,
  `IsProdConinvolutions`: coninvolutory, $c$-reversible, strongly $c$-reversible, consimilar
  affine transformations, and products of $k$ coninvolutions.
* `IsConinvolution.norm_det_linearPart`, `IsProdConinvolutions.norm_det_linearPart`,
  `equivalence_isConsimilar`: unit-modulus determinant necessary condition and equivalence relation
  for consimilarity.
* `isCReversible_conj_iff`, `isStronglyCReversible_conj_iff`: conjugation invariance of
  $c$-reversibility and strong $c$-reversibility in $\mathrm{Aff}(n, \mathbb{C})$.
* `isStronglyCReversible_iff_isProdConinvolutions_two`: characterization of strongly
  $c$-reversible affine transformations as products of two coninvolutions.

## Source correspondence

* `DGM-3.tex` (`arXiv:2603.10719v1`):
  - Section 1 (lines 269–281, 327–337, 349–350): $\mathrm{Aff}(n, \mathbb{C})$, semidirect
    product identification, $c$-reversibility, strong $c$-reversibility, coninvolutions,
    consimilarity equivalence relation, and unit-modulus determinant obstruction.
  - Section 2 (lines 409–453): conjugation invariance of $c$-reversibility and strong
    $c$-reversibility, and equivalence of strong $c$-reversibility with products of two
    coninvolutions.
-/

public section

namespace Papers.arxiv_2603_10719

open scoped Matrix

/-! ### The complex affine group $\mathrm{Aff}(n, \mathbb{C})$ -/

/-- The group $\mathrm{Aff}(n, \mathbb{C})$ of invertible complex affine transformations of
$\mathbb{C}^n$. -/
abbrev AffComplex (n : ℕ) := (Fin n → ℂ) ≃ᵃ[ℂ] (Fin n → ℂ)

/-- Construct an affine transformation `x ↦ A.1 *ᵥ x + v` in $\mathrm{Aff}(n, \mathbb{C})$ from
a linear part `A ∈ GL(n, ℂ)` and a translation vector `v ∈ ℂ^n`. -/
@[expose] def affOfPair {n : ℕ} (A : Matrix.GeneralLinearGroup (Fin n) ℂ) (v : Fin n → ℂ) :
    AffComplex n :=
  (Matrix.GeneralLinearGroup.toLin A).toLinearEquiv.toAffineEquiv.trans
    (AffineEquiv.vaddConst ℂ v)

@[simp, grind =]
theorem affOfPair_apply {n : ℕ} (A : Matrix.GeneralLinearGroup (Fin n) ℂ) (v x : Fin n → ℂ) :
    affOfPair A v x = A.1 *ᵥ x + v := by
  rfl

@[simp]
theorem affOfPair_one {n : ℕ} :
    affOfPair (1 : Matrix.GeneralLinearGroup (Fin n) ℂ) 0 = 1 := by
  ext x
  simp

@[simp]
theorem affOfPair_mul {n : ℕ} (A₁ A₂ : Matrix.GeneralLinearGroup (Fin n) ℂ)
    (v₁ v₂ : Fin n → ℂ) :
    affOfPair A₁ v₁ * affOfPair A₂ v₂ = affOfPair (A₁ * A₂) (A₁.1 *ᵥ v₂ + v₁) := by
  ext x
  simp [Matrix.mulVec_add, Matrix.mulVec_mulVec, add_assoc]

@[simp]
theorem affOfPair_inv {n : ℕ} (A : Matrix.GeneralLinearGroup (Fin n) ℂ) (v : Fin n → ℂ) :
    (affOfPair A v)⁻¹ = affOfPair A⁻¹ (-(A⁻¹.1 *ᵥ v)) := by
  rw [inv_eq_iff_mul_eq_one]
  simp [Matrix.mulVec_neg, Matrix.mulVec_mulVec]

/-- The linear part homomorphism $L : \mathrm{Aff}(n, \mathbb{C}) \to \mathrm{GL}(n, \mathbb{C})$.
-/
@[expose] def linearPartHom {n : ℕ} : AffComplex n →* Matrix.GeneralLinearGroup (Fin n) ℂ :=
  Matrix.GeneralLinearGroup.toLin.symm.toMonoidHom.comp
    ((LinearMap.GeneralLinearGroup.generalLinearEquiv ℂ (Fin n → ℂ)).symm.toMonoidHom.comp
      AffineEquiv.linearHom)

/-- The linear part $L(g) \in \mathrm{GL}(n, \mathbb{C})$ of an affine transformation
$g \in \mathrm{Aff}(n, \mathbb{C})$. -/
@[expose] def linearPart {n : ℕ} (g : AffComplex n) : Matrix.GeneralLinearGroup (Fin n) ℂ :=
  linearPartHom g

theorem linearPart_def {n : ℕ} (g : AffComplex n) :
    linearPart g = linearPartHom g := rfl

@[simp]
theorem linearPartHom_apply {n : ℕ} (g : AffComplex n) :
    linearPartHom g = linearPart g := rfl

@[simp]
theorem linearPart_one {n : ℕ} :
    linearPart (1 : AffComplex n) = 1 :=
  linearPartHom.map_one

@[simp]
theorem linearPart_mul {n : ℕ} (g h : AffComplex n) :
    linearPart (g * h) = linearPart g * linearPart h :=
  linearPartHom.map_mul g h

@[simp]
theorem linearPart_inv {n : ℕ} (g : AffComplex n) :
    linearPart g⁻¹ = (linearPart g)⁻¹ :=
  linearPartHom.map_inv g

@[simp]
theorem linearPart_affOfPair {n : ℕ} (A : Matrix.GeneralLinearGroup (Fin n) ℂ)
    (v : Fin n → ℂ) :
    linearPart (affOfPair A v) = A := by
  simp only [linearPart, linearPartHom, MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom,
    Function.comp_apply, AffineEquiv.linearHom_apply]
  have hlin : (affOfPair A v).linear =
      LinearMap.GeneralLinearGroup.generalLinearEquiv ℂ (Fin n → ℂ)
        (Matrix.GeneralLinearGroup.toLin A) := by
    ext x
    rfl
  rw [hlin, MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply]

/-- The translation part $g(0) \in \mathbb{C}^n$ of an affine transformation
$g \in \mathrm{Aff}(n, \mathbb{C})$. -/
@[expose] def transPart {n : ℕ} (g : AffComplex n) : Fin n → ℂ :=
  g 0

theorem transPart_def {n : ℕ} (g : AffComplex n) :
    transPart g = g 0 := rfl

@[simp]
theorem transPart_one {n : ℕ} :
    transPart (1 : AffComplex n) = 0 := rfl

@[simp]
theorem transPart_affOfPair {n : ℕ} (A : Matrix.GeneralLinearGroup (Fin n) ℂ)
    (v : Fin n → ℂ) :
    transPart (affOfPair A v) = v := by
  simp [transPart]

theorem apply_eq_linearPart_mulVec_add_transPart {n : ℕ} (g : AffComplex n) (x : Fin n → ℂ) :
    g x = (linearPart g).1 *ᵥ x + transPart g := by
  have hmul : (linearPart g).1 *ᵥ x = g.linear x := by
    have htoLin : Matrix.GeneralLinearGroup.toLin (linearPart g) =
        (LinearMap.GeneralLinearGroup.generalLinearEquiv ℂ (Fin n → ℂ)).symm g.linear := by
      simp [linearPart, linearPartHom]
    calc
      (linearPart g).1 *ᵥ x =
          ((Matrix.GeneralLinearGroup.toLin (linearPart g) :
            (Fin n → ℂ) →ₗ[ℂ] Fin n → ℂ) x) := by
        simp
      _ = g.linear x := by
        rw [htoLin]
        rfl
  calc
    g x = g (x +ᵥ (0 : Fin n → ℂ)) := by simp
    _ = g.linear x +ᵥ g 0 := g.map_vadd 0 x
    _ = (linearPart g).1 *ᵥ x + transPart g := by simp [hmul, transPart]

@[simp]
theorem affOfPair_linearPart_transPart {n : ℕ} (g : AffComplex n) :
    affOfPair (linearPart g) (transPart g) = g := by
  ext x
  rw [affOfPair_apply, ← apply_eq_linearPart_mulVec_add_transPart]

theorem transPart_mul {n : ℕ} (g h : AffComplex n) :
    transPart (g * h) = (linearPart g).1 *ᵥ transPart h + transPart g := by
  change g (h 0) = (linearPart g).1 *ᵥ transPart h + transPart g
  rw [apply_eq_linearPart_mulVec_add_transPart]
  rfl

theorem transPart_inv {n : ℕ} (g : AffComplex n) :
    transPart g⁻¹ = -((linearPart g)⁻¹.1 *ᵥ transPart g) := by
  have hmul := transPart_mul g⁻¹ g
  rw [inv_mul_cancel, transPart_one, linearPart_inv] at hmul
  exact eq_neg_of_add_eq_zero_right hmul.symm

@[simp]
theorem affOfPair_inj {n : ℕ} {A₁ A₂ : Matrix.GeneralLinearGroup (Fin n) ℂ}
    {v₁ v₂ : Fin n → ℂ} :
    affOfPair A₁ v₁ = affOfPair A₂ v₂ ↔ A₁ = A₂ ∧ v₁ = v₂ := by
  refine ⟨fun h => ⟨?_, ?_⟩, ?_⟩
  · simpa using congrArg linearPart h
  · simpa using congrArg transPart h
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The linear action of $\mathrm{GL}(n, \mathbb{C})$ on $\mathbb{C}^n$ as a homomorphism into
$\mathrm{Aut}(\mathrm{Multiplicative}(\mathbb{C}^n))$, defining the semidirect product
$\mathbb{C}^n \rtimes \mathrm{GL}(n, \mathbb{C})$. -/
@[expose] def affAction (n : ℕ) :
    Matrix.GeneralLinearGroup (Fin n) ℂ →* MulAut (Multiplicative (Fin n → ℂ)) where
  toFun A :=
    { toFun := fun u => Multiplicative.ofAdd (A.1 *ᵥ u.toAdd)
      invFun := fun u => Multiplicative.ofAdd (A⁻¹.1 *ᵥ u.toAdd)
      left_inv := fun u => by
        simp [Matrix.mulVec_mulVec]
      right_inv := fun u => by
        simp [Matrix.mulVec_mulVec]
      map_mul' := fun u v => by
        simp [Matrix.mulVec_add] }
  map_one' := by
    ext u
    simp
  map_mul' A B := by
    ext u
    simp [Matrix.mulVec_mulVec]

@[simp]
theorem affAction_apply {n : ℕ} (A : Matrix.GeneralLinearGroup (Fin n) ℂ)
    (u : Multiplicative (Fin n → ℂ)) :
    affAction n A u = Multiplicative.ofAdd (A.1 *ᵥ u.toAdd) := rfl

/-- The group isomorphism
$\mathrm{Aff}(n, \mathbb{C}) \cong \mathbb{C}^n \rtimes \mathrm{GL}(n, \mathbb{C})$. -/
@[expose] def affEquivSemidirect (n : ℕ) :
    AffComplex n ≃*
      Multiplicative (Fin n → ℂ) ⋊[affAction n] Matrix.GeneralLinearGroup (Fin n) ℂ where
  toFun g := ⟨Multiplicative.ofAdd (transPart g), linearPart g⟩
  invFun p := affOfPair p.right p.left.toAdd
  left_inv g := by simp
  right_inv p := by ext <;> simp
  map_mul' g h := by
    ext
    · simp [transPart_mul, add_comm]
    · simp

@[simp]
theorem affEquivSemidirect_apply {n : ℕ} (g : AffComplex n) :
    affEquivSemidirect n g = ⟨Multiplicative.ofAdd (transPart g), linearPart g⟩ := rfl

@[simp]
theorem affEquivSemidirect_symm_apply {n : ℕ}
    (p : Multiplicative (Fin n → ℂ) ⋊[affAction n] Matrix.GeneralLinearGroup (Fin n) ℂ) :
    (affEquivSemidirect n).symm p = affOfPair p.right p.left.toAdd := rfl

/-! ### Entrywise complex conjugation -/

/-- Entrywise complex conjugation on $\mathrm{GL}(n, \mathbb{C})$, distinct from conjugate
transpose `star`. -/
@[expose] def conjGL {n : ℕ} :
    Matrix.GeneralLinearGroup (Fin n) ℂ ≃* Matrix.GeneralLinearGroup (Fin n) ℂ where
  toFun := Matrix.GeneralLinearGroup.map (starRingEnd ℂ)
  invFun := Matrix.GeneralLinearGroup.map (starRingEnd ℂ)
  left_inv A := by ext i j; simp
  right_inv A := by ext i j; simp
  map_mul' A B := map_mul (Matrix.GeneralLinearGroup.map (starRingEnd ℂ)) A B

@[simp]
theorem conjGL_val {n : ℕ} (A : Matrix.GeneralLinearGroup (Fin n) ℂ) :
    (conjGL A).1 = A.1.map star := rfl

@[simp]
theorem conjGL_symm {n : ℕ} :
    (conjGL (n := n)).symm = conjGL := rfl

@[simp]
theorem conjGL_conjGL {n : ℕ} (A : Matrix.GeneralLinearGroup (Fin n) ℂ) :
    conjGL (conjGL A) = A := by
  ext i j
  simp

theorem conjGL_det {n : ℕ} (A : Matrix.GeneralLinearGroup (Fin n) ℂ) :
    (conjGL A).1.det = star A.1.det := by
  simpa [RingHom.mapMatrix_apply] using (RingHom.map_det (starRingEnd ℂ) A.1).symm

/-- Entrywise complex conjugation on $\mathrm{Aff}(n, \mathbb{C})$, sending $g$ to
$x \mapsto \overline{g(\overline{x})}$. -/
@[expose] def conjAff {n : ℕ} : AffComplex n ≃* AffComplex n :=
  let conjMap : AffComplex n → AffComplex n := fun g =>
    { toFun := fun x => star (g (star x))
      invFun := fun x => star (g.symm (star x))
      left_inv := fun x => by simp
      right_inv := fun x => by simp
      linear :=
        { toFun := fun x => star (g.linear (star x))
          invFun := fun x => star (g.linear.symm (star x))
          left_inv := fun x => by simp
          right_inv := fun x => by simp
          map_add' := fun x y => by simp
          map_smul' := fun c x => by
            have hsmul : star (c • x) = star c • star x := by
              ext i
              simp [star_mul']
            rw [hsmul, map_smul]
            ext i
            simp [star_mul'] }
      map_vadd' := fun p v => by
        change star (g (star (v +ᵥ p))) = star (g.linear (star v)) +ᵥ star (g (star p))
        have hv : g (star v +ᵥ star p) = g.linear (star v) +ᵥ g (star p) :=
          g.map_vadd (star p) (star v)
        simp only [vadd_eq_add, star_add] at hv ⊢
        rw [hv, star_add] }
  { toFun := conjMap
    invFun := conjMap
    left_inv := fun g => AffineEquiv.ext fun x => by
      change star (conjMap g (star x)) = g x
      simp [conjMap]
    right_inv := fun g => AffineEquiv.ext fun x => by
      change star (conjMap g (star x)) = g x
      simp [conjMap]
    map_mul' := fun g h => AffineEquiv.ext fun x => by
      change star ((g * h) (star x)) = star (g (star (star (h (star x)))))
      simp }

@[simp]
theorem conjAff_apply {n : ℕ} (g : AffComplex n) (x : Fin n → ℂ) :
    conjAff g x = star (g (star x)) := rfl

@[simp]
theorem conjAff_symm {n : ℕ} :
    (conjAff (n := n)).symm = conjAff :=
  MulEquiv.ext fun _ => AffineEquiv.ext fun _ => rfl

@[simp]
theorem conjAff_conjAff {n : ℕ} (g : AffComplex n) :
    conjAff (conjAff g) = g := by
  ext x
  simp

@[simp]
theorem conjAff_affOfPair {n : ℕ} (A : Matrix.GeneralLinearGroup (Fin n) ℂ) (v : Fin n → ℂ) :
    conjAff (affOfPair A v) = affOfPair (conjGL A) (star v) := by
  ext x i
  simp [Matrix.mulVec, dotProduct, star_sum, star_mul']

@[simp]
theorem linearPart_conjAff {n : ℕ} (g : AffComplex n) :
    linearPart (conjAff g) = conjGL (linearPart g) := by
  conv_lhs => rw [← affOfPair_linearPart_transPart g]
  rw [conjAff_affOfPair, linearPart_affOfPair]

@[simp]
theorem transPart_conjAff {n : ℕ} (g : AffComplex n) :
    transPart (conjAff g) = star (transPart g) := by
  simp [transPart]

/-! ### Coninvolutions, $c$-reversibility, consimilarity, and $k$-fold products -/

/-- An affine transformation $h \in \mathrm{Aff}(n, \mathbb{C})$ is a coninvolution if
$h \overline{h} = e$. -/
@[expose] def IsConinvolution {n : ℕ} (h : AffComplex n) : Prop :=
  h * conjAff h = 1

theorem isConinvolution_def {n : ℕ} (h : AffComplex n) :
    IsConinvolution h ↔ h * conjAff h = 1 := Iff.rfl

@[simp]
theorem isConinvolution_one {n : ℕ} : IsConinvolution (1 : AffComplex n) := by
  simp [IsConinvolution]

theorem IsConinvolution.conjAff_eq_inv {n : ℕ} {h : AffComplex n} (hh : IsConinvolution h) :
    conjAff h = h⁻¹ :=
  eq_inv_of_mul_eq_one_right hh

theorem IsConinvolution.conjAff_mul {n : ℕ} {h : AffComplex n} (hh : IsConinvolution h) :
    conjAff h * h = 1 := by
  rw [hh.conjAff_eq_inv, inv_mul_cancel]

theorem IsConinvolution.eq_inv_conjAff {n : ℕ} {h : AffComplex n} (hh : IsConinvolution h) :
    h = (conjAff h)⁻¹ := by
  rw [hh.conjAff_eq_inv, inv_inv]

theorem IsConinvolution.inv {n : ℕ} {h : AffComplex n} (hh : IsConinvolution h) :
    IsConinvolution h⁻¹ := by
  rw [IsConinvolution, map_inv, ← hh.conjAff_eq_inv, mul_inv_cancel]

theorem IsConinvolution.consimilar {n : ℕ} {a : AffComplex n} (ha : IsConinvolution a)
    (k : AffComplex n) :
    IsConinvolution (k * a * (conjAff k)⁻¹) := by
  rw [IsConinvolution, map_mul, map_mul, map_inv, conjAff_conjAff]
  calc
    k * a * (conjAff k)⁻¹ * (conjAff k * conjAff a * k⁻¹)
        = k * (a * conjAff a) * k⁻¹ := by group
    _ = 1 := by rw [ha, mul_one, mul_inv_cancel]

theorem IsConinvolution.conjAff {n : ℕ} {h : AffComplex n} (hh : IsConinvolution h) :
    IsConinvolution (conjAff h) := by
  rw [IsConinvolution, conjAff_conjAff]
  exact hh.conjAff_mul

@[simp]
theorem isConinvolution_inv_iff {n : ℕ} (h : AffComplex n) :
    IsConinvolution h⁻¹ ↔ IsConinvolution h :=
  ⟨fun hh => inv_inv h ▸ hh.inv, IsConinvolution.inv⟩

@[simp]
theorem isConinvolution_conjAff_iff {n : ℕ} (h : AffComplex n) :
    IsConinvolution (conjAff h) ↔ IsConinvolution h :=
  ⟨fun hh => conjAff_conjAff h ▸ hh.conjAff, IsConinvolution.conjAff⟩

theorem isConinvolution_affOfPair_iff {n : ℕ} (A : Matrix.GeneralLinearGroup (Fin n) ℂ)
    (v : Fin n → ℂ) :
    IsConinvolution (affOfPair A v) ↔ A.1 * A.1.map star = 1 ∧ A.1 *ᵥ star v + v = 0 := by
  rw [IsConinvolution, conjAff_affOfPair, affOfPair_mul, ← affOfPair_one, affOfPair_inj]
  rw [Units.ext_iff, Matrix.GeneralLinearGroup.coe_mul, conjGL_val,
    Matrix.GeneralLinearGroup.coe_one]

theorem IsConinvolution.norm_det_linearPart {n : ℕ} {h : AffComplex n} (hh : IsConinvolution h) :
    ‖(linearPart h).1.det‖ = 1 := by
  have hmul : linearPart h * conjGL (linearPart h) = 1 := by
    rw [← linearPart_conjAff, ← linearPart_mul, hh, linearPart_one]
  have hdet : (linearPart h).1.det * star (linearPart h).1.det = 1 := by
    have hcoe := congrArg (fun M : Matrix.GeneralLinearGroup (Fin n) ℂ => M.1.det) hmul
    rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.det_mul, conjGL_det,
      Matrix.GeneralLinearGroup.coe_one, Matrix.det_one] at hcoe
    exact hcoe
  have hnorm : ‖(linearPart h).1.det‖ * ‖(linearPart h).1.det‖ = 1 := by
    calc
      ‖(linearPart h).1.det‖ * ‖(linearPart h).1.det‖
          = ‖(linearPart h).1.det‖ * ‖star (linearPart h).1.det‖ := by rw [norm_star]
      _ = ‖(linearPart h).1.det * star (linearPart h).1.det‖ := (norm_mul _ _).symm
      _ = 1 := by rw [hdet, norm_one]
  nlinarith [norm_nonneg (linearPart h).1.det]

/-- An affine transformation $g \in \mathrm{Aff}(n, \mathbb{C})$ is $c$-reversible if there
exists $h \in \mathrm{Aff}(n, \mathbb{C})$ such that $h g h^{-1} = \overline{g}^{-1}$. -/
@[expose] def IsCReversible {n : ℕ} (g : AffComplex n) : Prop :=
  ∃ h : AffComplex n, h * g * h⁻¹ = (conjAff g)⁻¹

theorem isCReversible_def {n : ℕ} (g : AffComplex n) :
    IsCReversible g ↔ ∃ h : AffComplex n, h * g * h⁻¹ = (conjAff g)⁻¹ := Iff.rfl

/-- An affine transformation $g \in \mathrm{Aff}(n, \mathbb{C})$ is strongly $c$-reversible if
there exists a coninvolution $h \in \mathrm{Aff}(n, \mathbb{C})$ such that
$h g h^{-1} = \overline{g}^{-1}$. -/
@[expose] def IsStronglyCReversible {n : ℕ} (g : AffComplex n) : Prop :=
  ∃ h : AffComplex n, h * g * h⁻¹ = (conjAff g)⁻¹ ∧ IsConinvolution h

theorem isStronglyCReversible_def {n : ℕ} (g : AffComplex n) :
    IsStronglyCReversible g ↔
      ∃ h : AffComplex n, h * g * h⁻¹ = (conjAff g)⁻¹ ∧ IsConinvolution h := Iff.rfl

theorem IsStronglyCReversible.isCReversible {n : ℕ} {g : AffComplex n}
    (hg : IsStronglyCReversible g) :
    IsCReversible g :=
  let ⟨h, hrev, _⟩ := hg
  ⟨h, hrev⟩

/-- An affine transformation $g \in \mathrm{Aff}(n, \mathbb{C})$ is consimilar to
$h \in \mathrm{Aff}(n, \mathbb{C})$ if there exists $k \in \mathrm{Aff}(n, \mathbb{C})$ such
that $h = k g \overline{k}^{-1}$. -/
@[expose] def IsConsimilar {n : ℕ} (g h : AffComplex n) : Prop :=
  ∃ k : AffComplex n, h = k * g * (conjAff k)⁻¹

theorem isConsimilar_def {n : ℕ} (g h : AffComplex n) :
    IsConsimilar g h ↔ ∃ k : AffComplex n, h = k * g * (conjAff k)⁻¹ := Iff.rfl

/-- Consimilarity defines an equivalence relation on $\mathrm{Aff}(n, \mathbb{C})$. -/
theorem equivalence_isConsimilar (n : ℕ) : Equivalence (IsConsimilar (n := n)) where
  refl g := ⟨1, by simp⟩
  symm := by
    rintro g h ⟨k, rfl⟩
    refine ⟨k⁻¹, ?_⟩
    simp only [map_inv, inv_inv]
    group
  trans := by
    rintro g h m ⟨k₁, rfl⟩ ⟨k₂, rfl⟩
    refine ⟨k₂ * k₁, ?_⟩
    simp only [map_mul, mul_inv_rev]
    group

/-- An affine transformation $g \in \mathrm{Aff}(n, \mathbb{C})$ is a product of $k$
coninvolutions if it equals the product of a list of $k$ coninvolutions. -/
@[expose] def IsProdConinvolutions {n : ℕ} (k : ℕ) (g : AffComplex n) : Prop :=
  ∃ l : List (AffComplex n), l.length = k ∧ (∀ a ∈ l, IsConinvolution a) ∧ l.prod = g

theorem isProdConinvolutions_def {n : ℕ} (k : ℕ) (g : AffComplex n) :
    IsProdConinvolutions k g ↔
      ∃ l : List (AffComplex n), l.length = k ∧ (∀ a ∈ l, IsConinvolution a) ∧ l.prod = g :=
  Iff.rfl

@[simp]
theorem isProdConinvolutions_zero_iff {n : ℕ} (g : AffComplex n) :
    IsProdConinvolutions 0 g ↔ g = 1 := by
  constructor
  · rintro ⟨l, hlen, _, rfl⟩
    rw [List.length_eq_zero_iff.mp hlen, List.prod_nil]
  · rintro rfl
    exact ⟨[], rfl, fun _ h => by simp at h, List.prod_nil⟩

@[simp]
theorem isProdConinvolutions_one_iff {n : ℕ} (g : AffComplex n) :
    IsProdConinvolutions 1 g ↔ IsConinvolution g := by
  constructor
  · rintro ⟨l, hlen, hl, rfl⟩
    rw [List.length_eq_one_iff] at hlen
    rcases hlen with ⟨a, rfl⟩
    simpa using hl a List.mem_cons_self
  · intro hg
    exact ⟨[g], rfl, fun a ha => by simpa [List.mem_singleton.mp ha] using hg, List.prod_singleton⟩

theorem isProdConinvolutions_two_iff {n : ℕ} (g : AffComplex n) :
    IsProdConinvolutions 2 g ↔
      ∃ a b : AffComplex n, IsConinvolution a ∧ IsConinvolution b ∧ a * b = g := by
  constructor
  · rintro ⟨l, hlen, hl, rfl⟩
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l'⟩⟩⟩ <;> simp at hlen
    refine ⟨a, b, hl a ?_, hl b ?_, by simp⟩ <;> simp
  · rintro ⟨a, b, ha, hb, rfl⟩
    refine ⟨[a, b], rfl, ?_, by simp⟩
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> assumption

theorem isProdConinvolutions_three_iff {n : ℕ} (g : AffComplex n) :
    IsProdConinvolutions 3 g ↔
      ∃ a b c : AffComplex n,
        IsConinvolution a ∧ IsConinvolution b ∧ IsConinvolution c ∧ a * b * c = g := by
  constructor
  · rintro ⟨l, hlen, hl, rfl⟩
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, l'⟩⟩⟩⟩ <;> simp at hlen
    refine ⟨a, b, c, hl a ?_, hl b ?_, hl c ?_, by simp [mul_assoc]⟩ <;> simp
  · rintro ⟨a, b, c, ha, hb, hc, rfl⟩
    refine ⟨[a, b, c], rfl, ?_, by simp [mul_assoc]⟩
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> assumption

theorem isProdConinvolutions_four_iff {n : ℕ} (g : AffComplex n) :
    IsProdConinvolutions 4 g ↔
      ∃ a b c d : AffComplex n,
        IsConinvolution a ∧ IsConinvolution b ∧ IsConinvolution c ∧ IsConinvolution d ∧
          a * b * c * d = g := by
  constructor
  · rintro ⟨l, hlen, hl, rfl⟩
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, l'⟩⟩⟩⟩⟩ <;> simp at hlen
    refine ⟨a, b, c, d, hl a ?_, hl b ?_, hl c ?_, hl d ?_, by simp [mul_assoc]⟩ <;> simp
  · rintro ⟨a, b, c, d, ha, hb, hc, hd, rfl⟩
    refine ⟨[a, b, c, d], rfl, ?_, by simp [mul_assoc]⟩
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption

theorem isProdConinvolutions_succ_of_isProdConinvolutions {n k : ℕ} {g : AffComplex n}
    (hg : IsProdConinvolutions k g) :
    IsProdConinvolutions (k + 1) g := by
  rcases hg with ⟨l, hlen, hl, rfl⟩
  refine ⟨1 :: l, by simp [hlen], ?_, by simp⟩
  intro a ha
  rcases List.mem_cons.mp ha with rfl | ha'
  · exact isConinvolution_one
  · exact hl a ha'

theorem isProdConinvolutions_le {n k m : ℕ} {g : AffComplex n}
    (hkm : k ≤ m) (hg : IsProdConinvolutions k g) :
    IsProdConinvolutions m g := by
  induction m with
  | zero =>
      rw [Nat.le_zero.mp hkm] at hg
      exact hg
  | succ m ih =>
      rcases Nat.le_succ_iff.mp hkm with h | rfl
      · exact isProdConinvolutions_succ_of_isProdConinvolutions (ih h)
      · exact hg

theorem isProdConinvolutions_four_iff_exists_le_four {n : ℕ} (g : AffComplex n) :
    IsProdConinvolutions 4 g ↔ ∃ k ≤ 4, IsProdConinvolutions k g :=
  ⟨fun hg => ⟨4, le_rfl, hg⟩, fun ⟨_, hk, hg⟩ => isProdConinvolutions_le hk hg⟩

theorem isProdConinvolutions_mul {n k₁ k₂ : ℕ} {g₁ g₂ : AffComplex n}
    (hg₁ : IsProdConinvolutions k₁ g₁) (hg₂ : IsProdConinvolutions k₂ g₂) :
    IsProdConinvolutions (k₁ + k₂) (g₁ * g₂) := by
  rcases hg₁ with ⟨l₁, hlen₁, hl₁, rfl⟩
  rcases hg₂ with ⟨l₂, hlen₂, hl₂, rfl⟩
  refine ⟨l₁ ++ l₂, by simp [hlen₁, hlen₂], ?_, List.prod_append⟩
  intro a ha
  rcases List.mem_append.mp ha with ha₁ | ha₂
  · exact hl₁ a ha₁
  · exact hl₂ a ha₂

theorem IsProdConinvolutions.inv {n k : ℕ} {g : AffComplex n}
    (hg : IsProdConinvolutions k g) :
    IsProdConinvolutions k g⁻¹ := by
  rcases hg with ⟨l, hlen, hl, rfl⟩
  refine ⟨(l.map (·⁻¹)).reverse, by simp [hlen], ?_, ?_⟩
  · intro a ha
    rw [List.mem_reverse, List.mem_map] at ha
    rcases ha with ⟨b, hb, rfl⟩
    exact (hl b hb).inv
  · clear hlen
    induction l with
    | nil => simp
    | cons a t ih =>
        simp [mul_inv_rev, ih (fun b hb => hl b (List.mem_cons_of_mem a hb))]

theorem IsProdConinvolutions.conjAff {n k : ℕ} {g : AffComplex n}
    (hg : IsProdConinvolutions k g) :
    IsProdConinvolutions k (conjAff g) := by
  rcases hg with ⟨l, hlen, hl, rfl⟩
  refine ⟨l.map Papers.arxiv_2603_10719.conjAff, by simp [hlen], ?_, ?_⟩
  · intro a ha
    rw [List.mem_map] at ha
    rcases ha with ⟨b, hb, rfl⟩
    exact (hl b hb).conjAff
  · clear hlen
    induction l with
    | nil => simp
    | cons a t ih =>
        simp [ih (fun b hb => hl b (List.mem_cons_of_mem a hb))]

theorem IsProdConinvolutions.norm_det_linearPart {n k : ℕ} {g : AffComplex n}
    (hg : IsProdConinvolutions k g) :
    ‖(linearPart g).1.det‖ = 1 := by
  rcases hg with ⟨l, hlen, hl, rfl⟩
  clear hlen
  induction l with
  | nil => simp
  | cons a t ih =>
      have ha : ‖(linearPart a).1.det‖ = 1 :=
        (hl a List.mem_cons_self).norm_det_linearPart
      have ht : ‖(linearPart t.prod).1.det‖ = 1 :=
        ih (fun b hb => hl b (List.mem_cons_of_mem a hb))
      simp [Matrix.det_mul, ha, ht]

/-! ### Conjugation invariance and products of two coninvolutions -/

/-- If $g \in \mathrm{Aff}(n, \mathbb{C})$ is $c$-reversible, then any conjugate $k g k^{-1}$ is
also $c$-reversible. -/
theorem IsCReversible.conj {n : ℕ} {g : AffComplex n} (hg : IsCReversible g) (k : AffComplex n) :
    IsCReversible (k * g * k⁻¹) := by
  rcases hg with ⟨h, hrev⟩
  refine ⟨conjAff k * h * k⁻¹, ?_⟩
  simp only [map_mul, map_inv, mul_inv_rev, inv_inv]
  calc
    conjAff k * h * k⁻¹ * (k * g * k⁻¹) * (k * h⁻¹ * (conjAff k)⁻¹)
        = conjAff k * (h * g * h⁻¹) * (conjAff k)⁻¹ := by group
    _ = conjAff k * (conjAff g)⁻¹ * (conjAff k)⁻¹ := by rw [hrev]

/-- Being $c$-reversible is invariant under conjugation in $\mathrm{Aff}(n, \mathbb{C})$. -/
theorem isCReversible_conj_iff {n : ℕ} (k g : AffComplex n) :
    IsCReversible (k * g * k⁻¹) ↔ IsCReversible g := by
  refine ⟨fun h => ?_, fun h => h.conj k⟩
  have hback := h.conj k⁻¹
  simpa [mul_assoc] using hback

/-- If $g \in \mathrm{Aff}(n, \mathbb{C})$ is strongly $c$-reversible, then any conjugate
$k g k^{-1}$ is also strongly $c$-reversible. -/
theorem IsStronglyCReversible.conj {n : ℕ} {g : AffComplex n} (hg : IsStronglyCReversible g)
    (k : AffComplex n) :
    IsStronglyCReversible (k * g * k⁻¹) := by
  rcases hg with ⟨h, hrev, hcon⟩
  refine ⟨conjAff k * h * k⁻¹, ?_, ?_⟩
  · simp only [map_mul, map_inv, mul_inv_rev, inv_inv]
    calc
      conjAff k * h * k⁻¹ * (k * g * k⁻¹) * (k * h⁻¹ * (conjAff k)⁻¹)
          = conjAff k * (h * g * h⁻¹) * (conjAff k)⁻¹ := by group
      _ = conjAff k * (conjAff g)⁻¹ * (conjAff k)⁻¹ := by rw [hrev]
  · rw [IsConinvolution, map_mul, map_mul, map_inv, conjAff_conjAff]
    calc
      conjAff k * h * k⁻¹ * (k * conjAff h * (conjAff k)⁻¹)
          = conjAff k * (h * conjAff h) * (conjAff k)⁻¹ := by group
      _ = 1 := by rw [hcon, mul_one, mul_inv_cancel]

/-- Being strongly $c$-reversible is invariant under conjugation in $\mathrm{Aff}(n, \mathbb{C})$.
-/
theorem isStronglyCReversible_conj_iff {n : ℕ} (k g : AffComplex n) :
    IsStronglyCReversible (k * g * k⁻¹) ↔ IsStronglyCReversible g := by
  refine ⟨fun h => ?_, fun h => h.conj k⟩
  have hback := h.conj k⁻¹
  simpa [mul_assoc] using hback

/-- An affine transformation $g \in \mathrm{Aff}(n, \mathbb{C})$ is strongly $c$-reversible if
and only if it can be expressed as a product of two coninvolutions. -/
theorem isStronglyCReversible_iff_isProdConinvolutions_two {n : ℕ} (g : AffComplex n) :
    IsStronglyCReversible g ↔ IsProdConinvolutions 2 g := by
  rw [isProdConinvolutions_two_iff]
  constructor
  · rintro ⟨h, hrev, hcon⟩
    have hhg : (conjAff g)⁻¹ * h = h * g := by
      rw [← hrev]
      group
    refine ⟨h⁻¹, (conjAff g)⁻¹ * h, hcon.inv, ?_, ?_⟩
    · rw [IsConinvolution, map_mul, map_inv, conjAff_conjAff, hhg]
      calc
        h * g * (g⁻¹ * conjAff h) = h * (g * g⁻¹) * conjAff h := by group
        _ = h * conjAff h := by rw [mul_inv_cancel, mul_one]
        _ = 1 := hcon
    · rw [hhg, inv_mul_cancel_left]
  · rintro ⟨a, b, ha, hb, rfl⟩
    refine ⟨a⁻¹, ?_, ha.inv⟩
    rw [map_mul, ha.conjAff_eq_inv, hb.conjAff_eq_inv, mul_inv_rev, inv_inv, inv_inv]
    group

end Papers.arxiv_2603_10719
