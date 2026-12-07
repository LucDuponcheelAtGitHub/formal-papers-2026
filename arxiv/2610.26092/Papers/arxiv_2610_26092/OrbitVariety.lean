module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Gripaios, "Millicharged particles and
   the degree-3 Prouhet-Tarry-Escott problem", arXiv:2610.26092 (v2),
   https://arxiv.org/abs/2610.26092. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_26092.Defs
public import PaperLib.AlgebraicGeometry.Analytification.Projective
public import PaperLib.NumberTheory.ArithmeticGeometry.SingularCharSum

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Definition 1: The Projective Variety of Affine Orbits $X_m$

This module formalizes Definition 1 (`\label{eq:pteuv}`, lines 253–264) of Ben Gripaios,
*Millicharged particles and the degree-3 Prouhet-Tarry-Escott problem* (`arXiv:2610.26092v2`),
under standard Lean axioms:

* Homogeneous coordinates $[u_1 : \dots : u_m : v_1 : \dots : v_m]$ (`uCoord`, `vCoord`,
  `joinUV`, `projCoordEquiv`) on $\mathbb{P}^{2m-1}_K$.
* The four defining homogeneous forms `pteFormPoly` and `pteForm` of degrees $(1, 1, 2, 3)$
  (`pteDegree`, `isHomogeneous_pteFormPoly`, `isHomogeneous_pteForm`).
* The homogeneous ideal `affineOrbitIdeal K hm` and the closed projective subscheme
  `affineOrbitSchemeOver K hm` (with primary rational specialization `affineOrbitScheme hm`
  over $\mathrm{Spec}\,\mathbb{Q}$), equipped with its closed immersion `affineOrbitImmersion hm`
  into `AlgebraicGeometry.projectiveSpace ℚ (2 * m - 1)`.
* The projective rational-point locus `affineOrbitPointSet K m` in
  `Projectivization K (Fin (2 * m) → K)`, its representative-independent equivalence with
  `IsPTEUV` (`mem_affineOrbitPointSet_mk_iff`), and the explicit bijection
  `nonConstantPTEOrbitEquiv` between non-constant affine orbits of degree-3 PTE solutions and
  `affineOrbitPointSet K m` (Footnote 6 and Section 2 opening).

## Main declarations

* `Papers.«arxiv-2610.26092».uCoord`, `Papers.«arxiv-2610.26092».vCoord`,
  `Papers.«arxiv-2610.26092».joinUV`, `Papers.«arxiv-2610.26092».projCoordEquiv`: coordinate
  embeddings and vector splitting on $\mathrm{Fin}\,(2m)$.
* `Papers.«arxiv-2610.26092».pteDegree`, `Papers.«arxiv-2610.26092».pteFormPoly`,
  `Papers.«arxiv-2610.26092».pteForm`: homogeneous defining polynomials of $X_m$.
* `Papers.«arxiv-2610.26092».affineOrbitIdeal`, `Papers.«arxiv-2610.26092».affineOrbitSchemeOver`,
  `Papers.«arxiv-2610.26092».affineOrbitScheme`,
  `Papers.«arxiv-2610.26092».affineOrbitImmersion`: the projective scheme $X_m$ and its closed
  immersion into $\mathbb{P}^{2m-1}$.
* `Papers.«arxiv-2610.26092».affineOrbitPointSet`,
  `Papers.«arxiv-2610.26092».mem_affineOrbitPointSet_mk_iff`,
  `Papers.«arxiv-2610.26092».AffinePairEquiv`, `Papers.«arxiv-2610.26092».NonConstantPTEOrbit`,
  `Papers.«arxiv-2610.26092».PermAffinePairEquiv`, `Papers.«arxiv-2610.26092».NonPermPTEOrbit`,
  `Papers.«arxiv-2610.26092».nonConstantPTEOrbitEquiv`: $K$-rational point locus in projective
  space and its bijection with non-constant affine orbits.

## Source correspondence

* `millicharge.tex` (`arXiv:2610.26092v2`), Footnote 6 (line 251),
  Definition 1, `\label{eq:pteuv}` (`\label{eq:pteuva}`–`\label{eq:pteuvd}`, lines 253–264), and
  Section 2 opening (lines 281–285).

## Formalization notes

None.
-/

public section

universe u

namespace Papers.arxiv_2610_26092

open AlgebraicGeometry CategoryTheory MvPolynomial

/-! ### Definition 1: The projective variety $X_m \subset \mathbb{P}^{2m-1}_{\mathbb{Q}}$ -/

section AffineOrbitVariety

/-- Coordinate index `uCoord i : Fin (2 * m)` for $u_i$ ($0 \le i < m$) in homogeneous coordinates
$[u_1 : \dots : u_m : v_1 : \dots : v_m]$ on $\mathbb{P}^{2m-1}$. -/
def uCoord {m : ℕ} (i : Fin m) : Fin (2 * m) :=
  ⟨i.1, by omega⟩

@[simp, grind =]
theorem val_uCoord {m : ℕ} (i : Fin m) : (uCoord i).1 = i.1 := by
  rfl

/-- Coordinate index `vCoord i : Fin (2 * m)` for $v_i$ ($0 \le i < m$) in homogeneous coordinates
$[u_1 : \dots : u_m : v_1 : \dots : v_m]$ on $\mathbb{P}^{2m-1}$. -/
def vCoord {m : ℕ} (i : Fin m) : Fin (2 * m) :=
  ⟨m + i.1, by omega⟩

@[simp, grind =]
theorem val_vCoord {m : ℕ} (i : Fin m) : (vCoord i).1 = m + i.1 := by
  rfl

theorem uCoord_injective {m : ℕ} : Function.Injective (uCoord (m := m)) := by
  intro i j h
  have hv : (uCoord i).1 = (uCoord j).1 := congrArg Fin.val h
  simp only [val_uCoord] at hv
  exact Fin.ext hv

theorem vCoord_injective {m : ℕ} : Function.Injective (vCoord (m := m)) := by
  intro i j h
  have hv : (vCoord i).1 = (vCoord j).1 := congrArg Fin.val h
  simp only [val_vCoord] at hv
  exact Fin.ext (by omega)

theorem uCoord_ne_vCoord {m : ℕ} (i j : Fin m) : uCoord i ≠ vCoord j := by
  intro h
  have hv : (uCoord i).1 = (vCoord j).1 := congrArg Fin.val h
  simp only [val_uCoord, val_vCoord] at hv
  omega

/-- Combined vector `[u; v] : Fin (2 * m) → R` from `u, v : Fin m → R`. -/
def joinUV {R : Type*} {m : ℕ} (u v : Fin m → R) (k : Fin (2 * m)) : R :=
  if hk : k.1 < m then u ⟨k.1, hk⟩ else v ⟨k.1 - m, by omega⟩

/-- Unapplied definition of `joinUV`. -/
theorem joinUV_def {R : Type*} {m : ℕ} (u v : Fin m → R) :
    joinUV u v = fun k ↦ if hk : k.1 < m then u ⟨k.1, hk⟩ else v ⟨k.1 - m, by omega⟩ := by
  ext k; rfl

@[simp, grind =]
theorem joinUV_uCoord {R : Type*} {m : ℕ} (u v : Fin m → R) (i : Fin m) :
    joinUV u v (uCoord i) = u i := by
  simp [joinUV, uCoord, i.isLt]

@[simp, grind =]
theorem joinUV_vCoord {R : Type*} {m : ℕ} (u v : Fin m → R) (i : Fin m) :
    joinUV u v (vCoord i) = v i := by
  have hnot : ¬ (m + i.1 < m) := by omega
  simp [joinUV, vCoord, hnot]

/-- Splitting a vector `w : Fin (2 * m) → R` into its `u` and `v` halves reconstructs `w`. -/
@[simp]
theorem joinUV_split {R : Type*} {m : ℕ} (w : Fin (2 * m) → R) :
    joinUV (fun i ↦ w (uCoord i)) (fun i ↦ w (vCoord i)) = w := by
  ext k
  by_cases hk : k.1 < m
  · simp [joinUV, hk, uCoord]
  · simp only [joinUV, hk, dite_false, vCoord]
    congr 1
    ext
    dsimp
    omega

@[simp]
theorem joinUV_zero_zero {R : Type*} [Zero R] {m : ℕ} :
    joinUV (0 : Fin m → R) (0 : Fin m → R) = 0 := by
  ext k
  by_cases hk : k.1 < m <;> simp [joinUV, hk]

theorem joinUV_eq_zero_iff {R : Type*} [Zero R] {m : ℕ} {u v : Fin m → R} :
    joinUV u v = 0 ↔ u = 0 ∧ v = 0 := by
  constructor
  · intro h
    refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩
    · simpa using congrFun h (uCoord i)
    · simpa using congrFun h (vCoord i)
  · rintro ⟨rfl, rfl⟩
    exact joinUV_zero_zero

/-- Degrees $(1, 1, 2, 3)$ of the four defining homogeneous polynomials in `\label{eq:pteuv}`. -/
def pteDegree : Fin 4 → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 2
  | 3 => 3

@[simp] theorem pteDegree_zero : pteDegree 0 = 1 := by rfl
@[simp] theorem pteDegree_one : pteDegree 1 = 1 := by rfl
@[simp] theorem pteDegree_two : pteDegree 2 = 2 := by rfl
@[simp] theorem pteDegree_three : pteDegree 3 = 3 := by rfl

/-- The four defining homogeneous polynomials of $X_m$ (`\label{eq:pteuva}`–`\label{eq:pteuvd}`)
in `MvPolynomial (Fin (2 * m)) R`:
- `pteFormPoly m 0` = $\sum_i u_i$,
- `pteFormPoly m 1` = $\sum_i v_i$,
- `pteFormPoly m 2` = $\sum_i u_i v_i$,
- `pteFormPoly m 3` = $\sum_i (3 u_i^2 v_i + v_i^3)$. -/
noncomputable def pteFormPoly {R : Type*} [CommRing R] (m : ℕ) :
    Fin 4 → MvPolynomial (Fin (2 * m)) R
  | 0 => ∑ i : Fin m, X (uCoord i)
  | 1 => ∑ i : Fin m, X (vCoord i)
  | 2 => ∑ i : Fin m, X (uCoord i) * X (vCoord i)
  | 3 => ∑ i : Fin m, (C 3 * X (uCoord i) ^ 2 * X (vCoord i) + X (vCoord i) ^ 3)

@[simp]
theorem pteFormPoly_zero {R : Type*} [CommRing R] (m : ℕ) :
    pteFormPoly (R := R) m 0 = ∑ i : Fin m, X (uCoord i) := by
  rfl

@[simp]
theorem pteFormPoly_one {R : Type*} [CommRing R] (m : ℕ) :
    pteFormPoly (R := R) m 1 = ∑ i : Fin m, X (vCoord i) := by
  rfl

@[simp]
theorem pteFormPoly_two {R : Type*} [CommRing R] (m : ℕ) :
    pteFormPoly (R := R) m 2 = ∑ i : Fin m, X (uCoord i) * X (vCoord i) := by
  rfl

@[simp]
theorem pteFormPoly_three {R : Type*} [CommRing R] (m : ℕ) :
    pteFormPoly (R := R) m 3 =
      ∑ i : Fin m, (C 3 * X (uCoord i) ^ 2 * X (vCoord i) + X (vCoord i) ^ 3) := by
  rfl

/-- Each `pteFormPoly m j` is homogeneous of degree `pteDegree j`. -/
theorem isHomogeneous_pteFormPoly {R : Type*} [CommRing R] (m : ℕ) (j : Fin 4) :
    (pteFormPoly (R := R) m j).IsHomogeneous (pteDegree j) := by
  fin_cases j
  · simp only [Fin.zero_eta, pteFormPoly_zero, pteDegree_zero]
    exact IsHomogeneous.sum _ _ _ fun i _ ↦ isHomogeneous_X R (uCoord i)
  · simp only [Fin.mk_one, pteFormPoly_one, pteDegree_one]
    exact IsHomogeneous.sum _ _ _ fun i _ ↦ isHomogeneous_X R (vCoord i)
  · simp only [Fin.reduceFinMk, pteFormPoly_two, pteDegree_two]
    refine IsHomogeneous.sum _ _ _ fun i _ ↦ ?_
    simpa using (isHomogeneous_X R (uCoord i)).mul (isHomogeneous_X R (vCoord i))
  · simp only [Fin.reduceFinMk, pteFormPoly_three, pteDegree_three]
    refine IsHomogeneous.sum _ _ _ fun i _ ↦ ?_
    have h1 : (C (3 : R) * X (uCoord i) ^ 2 * X (vCoord i)).IsHomogeneous 3 := by
      have hu2 : ((X (uCoord i) : MvPolynomial (Fin (2 * m)) R) ^ 2).IsHomogeneous 2 := by
        simpa using (isHomogeneous_X R (uCoord i)).pow 2
      have h3u2 : (C (3 : R) * X (uCoord i) ^ 2).IsHomogeneous 2 := by
        simpa using (isHomogeneous_C (σ := Fin (2 * m)) (3 : R)).mul hu2
      simpa using h3u2.mul (isHomogeneous_X R (vCoord i))
    have h2 : ((X (vCoord i) : MvPolynomial (Fin (2 * m)) R) ^ 3).IsHomogeneous 3 := by
      simpa using (isHomogeneous_X R (vCoord i)).pow 3
    exact h1.add h2

/-- Evaluating all four `pteFormPoly m j` at `joinUV u v` vanishes if and only if `IsPTEUV u v`. -/
theorem forall_eval_pteFormPoly_eq_zero_iff {R : Type*} [CommRing R] {m : ℕ}
    (u v : Fin m → R) :
    (∀ j : Fin 4, MvPolynomial.eval (joinUV u v) (pteFormPoly m j) = 0) ↔ IsPTEUV u v := by
  rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ]
  simp [pteFormPoly, isPTEUV_iff]

/-- Canonical index cast `Fin (2 * m) ≃ Fin ((2 * m - 1) + 1)` for $m \ge 1$, aligning the
$2m$ homogeneous coordinates $[u_1 : \dots : u_m : v_1 : \dots : v_m]$ with the coordinate ring
of `AlgebraicGeometry.projectiveSpace K (2 * m - 1)`. -/
def projCoordEquiv {m : ℕ} (hm : 1 ≤ m) : Fin (2 * m) ≃ Fin (2 * m - 1 + 1) :=
  finCongr (by omega)

@[simp]
theorem val_projCoordEquiv {m : ℕ} (hm : 1 ≤ m) (k : Fin (2 * m)) :
    (projCoordEquiv hm k).1 = k.1 := by
  rfl

@[simp]
theorem val_projCoordEquiv_symm {m : ℕ} (hm : 1 ≤ m) (k : Fin (2 * m - 1 + 1)) :
    ((projCoordEquiv hm).symm k).1 = k.1 := by
  rfl

/-- The four defining homogeneous polynomials of $X_m$ in
`MvPolynomial (Fin (2 * m - 1 + 1)) K` for $m \ge 1$. -/
noncomputable def pteForm (K : Type*) [CommRing K] {m : ℕ} (hm : 1 ≤ m) (j : Fin 4) :
    MvPolynomial (Fin (2 * m - 1 + 1)) K :=
  MvPolynomial.rename (projCoordEquiv hm) (pteFormPoly m j)

/-- Unapplied definition of `pteForm`. -/
theorem pteForm_def (K : Type*) [CommRing K] {m : ℕ} (hm : 1 ≤ m) :
    pteForm K hm = fun j ↦ MvPolynomial.rename (projCoordEquiv hm) (pteFormPoly m j) := by
  ext j; rfl

@[simp]
theorem pteForm_apply (K : Type*) [CommRing K] {m : ℕ} (hm : 1 ≤ m) (j : Fin 4) :
    pteForm K hm j = MvPolynomial.rename (projCoordEquiv hm) (pteFormPoly m j) := by
  rfl

/-- Each `pteForm K hm j` is homogeneous of degree `pteDegree j`. -/
theorem isHomogeneous_pteForm (K : Type*) [CommRing K] {m : ℕ} (hm : 1 ≤ m) (j : Fin 4) :
    (pteForm K hm j).IsHomogeneous (pteDegree j) := by
  rw [pteForm_apply]
  exact IsHomogeneous.rename_isHomogeneous (isHomogeneous_pteFormPoly m j)

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- The homogeneous defining ideal $I_m \subset K[X_0, \dots, X_{2m-1}]$ generated by the four
homogeneous equations `\label{eq:pteuv}`. -/
noncomputable def affineOrbitIdeal (K : Type*) [CommRing K] {m : ℕ} (hm : 1 ≤ m) :
    HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (2 * m - 1 + 1)) K) :=
  MvPolynomial.homogeneousSpanIdeal (isHomogeneous_pteForm K hm)

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- Definitional unfolding of `affineOrbitIdeal`. -/
theorem affineOrbitIdeal_def (K : Type*) [CommRing K] {m : ℕ} (hm : 1 ≤ m) :
    affineOrbitIdeal K hm = MvPolynomial.homogeneousSpanIdeal (isHomogeneous_pteForm K hm) := by
  rfl

attribute [local instance] MvPolynomial.gradedAlgebra in
@[simp, grind =]
theorem toIdeal_affineOrbitIdeal (K : Type*) [CommRing K] {m : ℕ} (hm : 1 ≤ m) :
    (affineOrbitIdeal K hm).toIdeal = Ideal.span (Set.range (pteForm K hm)) := by
  rfl

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- **Definition 1 (`\label{eq:pteuv}`): The variety of affine orbits $X_m$ over $K$** (with
primary case $K = \mathbb{Q}$), realized as the closed projective subscheme
`Proj (K[u_1, …, u_m, v_1, …, v_m] ⧸ I_m)` over `Spec (.of K)`. -/
noncomputable def affineOrbitSchemeOver (K : Type u) [CommRing K] {m : ℕ} (hm : 1 ≤ m) :
    Scheme.{u} :=
  MvPolynomial.projectiveClosedSubscheme (isHomogeneous_pteForm K hm)

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- Definitional unfolding of `affineOrbitSchemeOver`. -/
theorem affineOrbitSchemeOver_def (K : Type u) [CommRing K] {m : ℕ} (hm : 1 ≤ m) :
    affineOrbitSchemeOver K hm = Proj (affineOrbitIdeal K hm).quotientGrading := by
  rfl

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- Canonical `Spec (.of K)`-scheme structure on `affineOrbitSchemeOver K hm`. -/
noncomputable instance instOverAffineOrbitSchemeOver (K : Type u) [CommRing K] {m : ℕ}
    (hm : 1 ≤ m) : (affineOrbitSchemeOver K hm).Over (Spec (.of K)) :=
  inferInstanceAs ((Proj (affineOrbitIdeal K hm).quotientGrading).Over (Spec (.of K)))

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- The structure morphism `affineOrbitSchemeOver K hm ↘ Spec (.of K)` coincides with
`Proj.toSpecCoeff` along `affineOrbitSchemeOver_def`. -/
theorem over_affineOrbitSchemeOver (K : Type u) [CommRing K] {m : ℕ} (hm : 1 ≤ m) :
    (affineOrbitSchemeOver K hm ↘ Spec (.of K)) =
      eqToHom (affineOrbitSchemeOver_def K hm) ≫
        Proj.toSpecCoeff (affineOrbitIdeal K hm).quotientGrading := by
  let Y := Proj (affineOrbitIdeal K hm).quotientGrading
  change (Y ↘ Spec (.of K)) =
    eqToHom (rfl : Y = Y) ≫ Proj.toSpecCoeff (affineOrbitIdeal K hm).quotientGrading
  rw [eqToHom_refl, Category.id_comp]
  rfl

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- `affineOrbitSchemeOver K hm` is proper over `Spec (.of K)`. -/
instance instIsProperAffineOrbitSchemeOver (K : Type u) [CommRing K] {m : ℕ} (hm : 1 ≤ m) :
    IsProper (affineOrbitSchemeOver K hm ↘ Spec (.of K)) :=
  inferInstanceAs (IsProper (Proj (affineOrbitIdeal K hm).quotientGrading ↘ Spec (.of K)))

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- Canonical closed immersion `affineOrbitSchemeOver K hm ⟶ projectiveSpace K (2 * m - 1)` over
`Spec (.of K)` embedding $X_m$ into $\mathbb{P}^{2m-1}_K$. -/
noncomputable def affineOrbitImmersionOver (K : Type u) [CommRing K] {m : ℕ} (hm : 1 ≤ m) :
    affineOrbitSchemeOver K hm ⟶ AlgebraicGeometry.projectiveSpace K (2 * m - 1) :=
  AlgebraicGeometry.projQuotientGradingι (affineOrbitIdeal K hm)

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- `affineOrbitImmersionOver K hm` is a closed immersion. -/
instance instIsClosedImmersionAffineOrbitImmersionOver (K : Type u) [CommRing K] {m : ℕ}
    (hm : 1 ≤ m) : IsClosedImmersion (affineOrbitImmersionOver K hm) :=
  AlgebraicGeometry.instIsClosedImmersionProjQuotientGradingι (affineOrbitIdeal K hm)

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- `affineOrbitImmersionOver K hm` is a morphism over `Spec (.of K)`. -/
instance instIsOverAffineOrbitImmersionOver (K : Type u) [CommRing K] {m : ℕ} (hm : 1 ≤ m) :
    Scheme.Hom.IsOver (affineOrbitImmersionOver K hm) (Spec (.of K)) :=
  AlgebraicGeometry.instIsOverProjQuotientGradingι (affineOrbitIdeal K hm)

/-- **Definition 1 (`\label{eq:pteuv}`): The variety of affine orbits $X_m \subset
\mathbb{P}^{2m-1}_{\mathbb{Q}}$** for $m \ge 1$. -/
noncomputable abbrev affineOrbitScheme {m : ℕ} (hm : 1 ≤ m) : Scheme.{0} :=
  affineOrbitSchemeOver ℚ hm

/-- Closed immersion $X_m \hookrightarrow \mathbb{P}^{2m-1}_{\mathbb{Q}}$ over
$\mathrm{Spec}\,\mathbb{Q}$. -/
noncomputable abbrev affineOrbitImmersion {m : ℕ} (hm : 1 ≤ m) :
    affineOrbitScheme hm ⟶ AlgebraicGeometry.projectiveSpace ℚ (2 * m - 1) :=
  affineOrbitImmersionOver ℚ hm

/-- Projective point set $X_m(K) \subseteq \mathbb{P}_K(K^{2m})$ cut out by `\label{eq:pteuv}` on
homogeneous coordinates $[u_1 : \dots : u_m : v_1 : \dots : v_m]$. -/
def affineOrbitPointSet (K : Type*) [Field K] (m : ℕ) :
    Set (Projectivization K (Fin (2 * m) → K)) :=
  {P | ∀ j : Fin 4, MvPolynomial.eval P.rep (pteFormPoly m j) = 0}

/-- Representative-independent membership characterization for `affineOrbitPointSet`: a nonzero
pair $(u, v) \in K^m \times K^m \setminus \{(0, 0)\}$ defines a point in `affineOrbitPointSet K m`
if and only if `IsPTEUV u v` holds. -/
@[simp, grind =]
theorem mem_affineOrbitPointSet_mk_iff {K : Type*} [Field K] {m : ℕ}
    (u v : Fin m → K) (huv : joinUV u v ≠ 0) :
    Projectivization.mk K (joinUV u v) huv ∈ affineOrbitPointSet K m ↔ IsPTEUV u v := by
  let P := Projectivization.mk K (joinUV u v) huv
  obtain ⟨c, hc⟩ :=
    (Projectivization.mk_eq_mk_iff K P.rep (joinUV u v) P.rep_ne_zero huv).mp
      (Projectivization.mk_rep P)
  have hrep : P.rep = c • joinUV u v := hc.symm
  change (∀ j : Fin 4, MvPolynomial.eval P.rep (pteFormPoly m j) = 0) ↔ IsPTEUV u v
  rw [← forall_eval_pteFormPoly_eq_zero_iff]
  refine forall_congr' fun j ↦ ?_
  rw [hrep, Units.smul_def, (isHomogeneous_pteFormPoly (R := K) m j).eval_smul]
  exact mul_eq_zero_iff_left (pow_ne_zero _ (Units.ne_zero c))

end AffineOrbitVariety

/-! ### Bijection between non-constant affine orbits and $X_m(K)$ -/

section AffineOrbitBijection

/-- Common affine equivalence $(x_i, y_i) \sim (a x_i + b, a y_i + b)$ with $a \in K^\times$ and
$b \in K$ (`millicharge.tex`, lines 246 and 282–284). -/
def AffinePairEquiv {K : Type*} [Field K] {m : ℕ}
    (p q : (Fin m → K) × (Fin m → K)) : Prop :=
  ∃ (a : Kˣ) (b : K),
    (∀ i, q.1 i = (a : K) * p.1 i + b) ∧ (∀ i, q.2 i = (a : K) * p.2 i + b)

/-- Unapplied definition of `AffinePairEquiv`. -/
theorem affinePairEquiv_def {K : Type*} [Field K] {m : ℕ}
    (p q : (Fin m → K) × (Fin m → K)) :
    AffinePairEquiv p q =
      ∃ (a : Kˣ) (b : K),
        (∀ i, q.1 i = (a : K) * p.1 i + b) ∧ (∀ i, q.2 i = (a : K) * p.2 i + b) := by
  rfl

@[simp]
theorem affinePairEquiv_iff {K : Type*} [Field K] {m : ℕ}
    {p q : (Fin m → K) × (Fin m → K)} :
    AffinePairEquiv p q ↔
      ∃ (a : Kˣ) (b : K),
        (∀ i, q.1 i = (a : K) * p.1 i + b) ∧ (∀ i, q.2 i = (a : K) * p.2 i + b) := by
  rfl

/-- Reflexivity of `AffinePairEquiv`. -/
theorem AffinePairEquiv.refl {K : Type*} [Field K] {m : ℕ}
    (p : (Fin m → K) × (Fin m → K)) : AffinePairEquiv p p :=
  ⟨1, 0, fun i ↦ by simp, fun i ↦ by simp⟩

/-- Symmetry of `AffinePairEquiv`. -/
theorem AffinePairEquiv.symm {K : Type*} [Field K] {m : ℕ}
    {p q : (Fin m → K) × (Fin m → K)} (h : AffinePairEquiv p q) : AffinePairEquiv q p := by
  rcases h with ⟨a, b, h1, h2⟩
  refine ⟨a⁻¹, -(a⁻¹ : K) * b, fun i ↦ ?_, fun i ↦ ?_⟩
  · have ha : (a : K) ≠ 0 := Units.ne_zero a
    rw [h1 i, Units.val_inv_eq_inv_val]
    field_simp [ha]
    ring
  · have ha : (a : K) ≠ 0 := Units.ne_zero a
    rw [h2 i, Units.val_inv_eq_inv_val]
    field_simp [ha]
    ring

/-- Transitivity of `AffinePairEquiv`. -/
theorem AffinePairEquiv.trans {K : Type*} [Field K] {m : ℕ}
    {p q r : (Fin m → K) × (Fin m → K)} (hpq : AffinePairEquiv p q)
    (hqr : AffinePairEquiv q r) : AffinePairEquiv p r := by
  rcases hpq with ⟨a₁, b₁, h1, h2⟩
  rcases hqr with ⟨a₂, b₂, g1, g2⟩
  refine ⟨a₂ * a₁, (a₂ : K) * b₁ + b₂, fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [g1 i, h1 i, Units.val_mul]; ring
  · rw [g2 i, h2 i, Units.val_mul]; ring

/-- Predicate for the single excluded affine orbit where all $x_i$ and $y_i$ equal a common
constant $b \in K$ (the affine orbit of $(0, 0)$, Footnote 6 of `millicharge.tex`). -/
def IsConstantPair {K : Type*} {m : ℕ} (p : (Fin m → K) × (Fin m → K)) : Prop :=
  ∃ b : K, (∀ i, p.1 i = b) ∧ (∀ i, p.2 i = b)

/-- `IsConstantPair` is invariant under `AffinePairEquiv`. -/
theorem AffinePairEquiv.isConstantPair_iff {K : Type*} [Field K] {m : ℕ}
    {p q : (Fin m → K) × (Fin m → K)} (h : AffinePairEquiv p q) :
    IsConstantPair p ↔ IsConstantPair q := by
  constructor
  · rintro ⟨c, hc1, hc2⟩
    rcases h with ⟨a, b, h1, h2⟩
    exact ⟨(a : K) * c + b, fun i ↦ by rw [h1 i, hc1 i], fun i ↦ by rw [h2 i, hc2 i]⟩
  · rintro ⟨c, hc1, hc2⟩
    rcases h.symm with ⟨a, b, h1, h2⟩
    exact ⟨(a : K) * c + b, fun i ↦ by rw [h1 i, hc1 i], fun i ↦ by rw [h2 i, hc2 i]⟩

/-- Subtype of non-constant degree-3 PTE solution pairs over $K$. -/
abbrev NonConstantPTEPair (K : Type*) [Field K] (m : ℕ) : Type _ :=
  {p : (Fin m → K) × (Fin m → K) // IsDegreeThreePTE p.1 p.2 ∧ ¬ IsConstantPair p}

/-- Affine-group equivalence setoid on `NonConstantPTEPair K m`. -/
@[expose] def nonConstantPTESetoid (K : Type*) [Field K] (m : ℕ) :
    Setoid (NonConstantPTEPair K m) where
  r p q := AffinePairEquiv p.1 q.1
  iseqv :=
    { refl := fun p ↦ AffinePairEquiv.refl p.1
      symm := AffinePairEquiv.symm
      trans := AffinePairEquiv.trans }

/-- Quotient of non-constant degree-3 PTE solutions over $K$ by the affine group $K^\times \ltimes
K$. -/
abbrev NonConstantPTEOrbit (K : Type*) [Field K] (m : ℕ) : Type _ :=
  Quotient (nonConstantPTESetoid K m)

/-- Combined permutation and affine equivalence $(x_i, y_i) \sim (a x_{\sigma(i)} + b,
a y_{\tau(i)} + b)$ with $\sigma, \tau \in S_m$, $a \in K^\times$, and $b \in K$
(`millicharge.tex`, line 246). -/
def PermAffinePairEquiv {K : Type*} [Field K] {m : ℕ}
    (p q : (Fin m → K) × (Fin m → K)) : Prop :=
  ∃ (σ τ : Equiv.Perm (Fin m)) (a : Kˣ) (b : K),
    (∀ i, q.1 i = (a : K) * p.1 (σ i) + b) ∧ (∀ i, q.2 i = (a : K) * p.2 (τ i) + b)

/-- Unapplied definition of `PermAffinePairEquiv`. -/
theorem permAffinePairEquiv_def {K : Type*} [Field K] {m : ℕ}
    (p q : (Fin m → K) × (Fin m → K)) :
    PermAffinePairEquiv p q =
      ∃ (σ τ : Equiv.Perm (Fin m)) (a : Kˣ) (b : K),
        (∀ i, q.1 i = (a : K) * p.1 (σ i) + b) ∧ (∀ i, q.2 i = (a : K) * p.2 (τ i) + b) := by
  rfl

@[simp]
theorem permAffinePairEquiv_iff {K : Type*} [Field K] {m : ℕ}
    {p q : (Fin m → K) × (Fin m → K)} :
    PermAffinePairEquiv p q ↔
      ∃ (σ τ : Equiv.Perm (Fin m)) (a : Kˣ) (b : K),
        (∀ i, q.1 i = (a : K) * p.1 (σ i) + b) ∧ (∀ i, q.2 i = (a : K) * p.2 (τ i) + b) := by
  rfl

/-- Reflexivity of `PermAffinePairEquiv`. -/
theorem PermAffinePairEquiv.refl {K : Type*} [Field K] {m : ℕ}
    (p : (Fin m → K) × (Fin m → K)) : PermAffinePairEquiv p p :=
  ⟨1, 1, 1, 0, fun i ↦ by simp, fun i ↦ by simp⟩

/-- Symmetry of `PermAffinePairEquiv`. -/
theorem PermAffinePairEquiv.symm {K : Type*} [Field K] {m : ℕ}
    {p q : (Fin m → K) × (Fin m → K)} (h : PermAffinePairEquiv p q) :
    PermAffinePairEquiv q p := by
  rcases h with ⟨σ, τ, a, b, h1, h2⟩
  refine ⟨σ⁻¹, τ⁻¹, a⁻¹, -(a⁻¹ : K) * b, fun i ↦ ?_, fun i ↦ ?_⟩
  · have ha : (a : K) ≠ 0 := Units.ne_zero a
    have h1i : q.1 (σ⁻¹ i) = (a : K) * p.1 i + b := by simpa using h1 (σ⁻¹ i)
    rw [h1i, Units.val_inv_eq_inv_val]
    field_simp [ha]
    ring
  · have ha : (a : K) ≠ 0 := Units.ne_zero a
    have h2i : q.2 (τ⁻¹ i) = (a : K) * p.2 i + b := by simpa using h2 (τ⁻¹ i)
    rw [h2i, Units.val_inv_eq_inv_val]
    field_simp [ha]
    ring

/-- Transitivity of `PermAffinePairEquiv`. -/
theorem PermAffinePairEquiv.trans {K : Type*} [Field K] {m : ℕ}
    {p q r : (Fin m → K) × (Fin m → K)} (hpq : PermAffinePairEquiv p q)
    (hqr : PermAffinePairEquiv q r) : PermAffinePairEquiv p r := by
  rcases hpq with ⟨σ₁, τ₁, a₁, b₁, h1, h2⟩
  rcases hqr with ⟨σ₂, τ₂, a₂, b₂, g1, g2⟩
  refine ⟨σ₁ * σ₂, τ₁ * τ₂, a₂ * a₁, (a₂ : K) * b₁ + b₂, fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [g1 i, h1 (σ₂ i), Units.val_mul, Equiv.Perm.mul_apply]; ring
  · rw [g2 i, h2 (τ₂ i), Units.val_mul, Equiv.Perm.mul_apply]; ring

/-- Subtype of degree-3 PTE solution pairs over $K$ after removing trivial permutation solutions
$y = x \circ \sigma$ (in particular $y = x$ and constant pairs). -/
abbrev NonPermPTEPair (K : Type*) [Field K] (m : ℕ) : Type _ :=
  {p : (Fin m → K) × (Fin m → K) //
    IsDegreeThreePTE p.1 p.2 ∧ ∀ σ : Equiv.Perm (Fin m), p.2 ≠ p.1 ∘ σ}

/-- Any `NonPermPTEPair` satisfies `x ≠ y`. -/
theorem NonPermPTEPair.ne {K : Type*} [Field K] {m : ℕ} (p : NonPermPTEPair K m) :
    p.1.1 ≠ p.1.2 :=
  fun h ↦ p.2.2 1 h.symm

/-- Any `NonPermPTEPair` is non-constant. -/
theorem NonPermPTEPair.not_isConstantPair {K : Type*} [Field K] {m : ℕ}
    (p : NonPermPTEPair K m) : ¬ IsConstantPair p.1 :=
  fun ⟨_, h1, h2⟩ ↦ p.2.2 1 (funext fun i ↦ (h2 i).trans (h1 i).symm)

/-- Inclusion of `NonPermPTEPair` into `NonConstantPTEPair`. -/
def NonPermPTEPair.toNonConstant {K : Type*} [Field K] {m : ℕ} (p : NonPermPTEPair K m) :
    NonConstantPTEPair K m :=
  ⟨p.1, p.2.1, p.not_isConstantPair⟩

/-- Permutation-and-affine equivalence setoid on `NonPermPTEPair K m`. -/
@[expose] def nonPermPTESetoid (K : Type*) [Field K] (m : ℕ) :
    Setoid (NonPermPTEPair K m) where
  r p q := PermAffinePairEquiv p.1 q.1
  iseqv :=
    { refl := fun p ↦ PermAffinePairEquiv.refl p.1
      symm := PermAffinePairEquiv.symm
      trans := PermAffinePairEquiv.trans }

/-- Quotient of non-permutation degree-3 PTE solutions over $K$ by the combined action of
$(S_m \times S_m)$ and the affine group $K^\times \ltimes K$ (`millicharge.tex`, line 246). -/
abbrev NonPermPTEOrbit (K : Type*) [Field K] (m : ℕ) : Type _ :=
  Quotient (nonPermPTESetoid K m)

private theorem joinUV_zeroSum_ne_zero {K : Type*} [Field K] [CharZero K] {m : ℕ}
    {p : (Fin m → K) × (Fin m → K)} (hnc : ¬ IsConstantPair p) :
    let b₀ : K := -(∑ i, p.1 i) / (m : K)
    joinUV (toU (fun i ↦ p.1 i + b₀) (fun i ↦ p.2 i + b₀))
      (toV (fun i ↦ p.1 i + b₀) (fun i ↦ p.2 i + b₀)) ≠ 0 := by
  intro b₀ hzero
  rw [joinUV_eq_zero_iff] at hzero
  rcases hzero with ⟨hu, hv⟩
  obtain ⟨hx0, hy0⟩ := fromUV_toUV (fun i ↦ p.1 i + b₀) (fun i ↦ p.2 i + b₀)
  rw [hu, hv] at hx0 hy0
  apply hnc
  refine ⟨-b₀, fun i ↦ ?_, fun i ↦ ?_⟩
  · have hi : p.1 i + b₀ = 0 := (congrFun hx0 i).symm.trans (by simp)
    linear_combination hi
  · have hi : p.2 i + b₀ = 0 := (congrFun hy0 i).symm.trans (by simp)
    linear_combination hi

private noncomputable def pairToPoint {K : Type*} [Field K] [CharZero K] {m : ℕ} (hm : 1 ≤ m)
    (p : NonConstantPTEPair K m) : affineOrbitPointSet K m :=
  let b₀ : K := -(∑ i, p.1.1 i) / (m : K)
  let x₀ : Fin m → K := fun i ↦ p.1.1 i + b₀
  let y₀ : Fin m → K := fun i ↦ p.1.2 i + b₀
  have hne : joinUV (toU x₀ y₀) (toV x₀ y₀) ≠ 0 := joinUV_zeroSum_ne_zero p.2.2
  ⟨Projectivization.mk K (joinUV (toU x₀ y₀) (toV x₀ y₀)) hne, by
    rw [mem_affineOrbitPointSet_mk_iff, ← isDegreeThreePTE_zeroSum_iff_uv]
    refine ⟨IsDegreeThreePTE.shift p.2.1 b₀, ?_⟩
    have hm0 : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [x₀, b₀, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp [hm0]
    ring⟩

private theorem pairToPoint_congr {K : Type*} [Field K] [CharZero K] {m : ℕ} (hm : 1 ≤ m)
    (p q : NonConstantPTEPair K m) (hpq : (nonConstantPTESetoid K m).r p q) :
    pairToPoint hm p = pairToPoint hm q := by
  rcases hpq with ⟨a, b, h1, h2⟩
  apply Subtype.ext
  change Projectivization.mk K _ _ = Projectivization.mk K _ _
  rw [Projectivization.mk_eq_mk_iff]
  refine ⟨a⁻¹, ?_⟩
  have hm0 : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have ha : (a : K) ≠ 0 := Units.ne_zero a
  set bp : K := -(∑ i, p.1.1 i) / (m : K)
  set bq : K := -(∑ i, q.1.1 i) / (m : K)
  have hsumq : ∑ i, q.1.1 i = (a : K) * (∑ i, p.1.1 i) + (m : K) * b := by
    calc
      ∑ i, q.1.1 i = ∑ i, ((a : K) * p.1.1 i + b) := Finset.sum_congr rfl fun i _ ↦ h1 i
      _ = (a : K) * (∑ i, p.1.1 i) + (m : K) * b := by
        simp [Finset.sum_add_distrib, Finset.mul_sum]
  have hbq : bq = (a : K) * bp - b := by
    dsimp [bp, bq]
    rw [hsumq]
    field_simp [hm0]
    ring
  have hainv : (a : K) * (a : K)⁻¹ = 1 := mul_inv_cancel₀ ha
  ext k
  by_cases hk : k.1 < m
  · simp only [Pi.smul_apply, Units.smul_def, Units.val_inv_eq_inv_val, joinUV, hk, dite_true,
      toU_apply, h1, h2, hbq]
    field_simp
    linear_combination (p.1.1 ⟨k.1, hk⟩ + 2 * bp + p.1.2 ⟨k.1, hk⟩) * hainv
  · simp only [Pi.smul_apply, Units.smul_def, Units.val_inv_eq_inv_val, joinUV, hk, dite_false,
      toV_apply, h1, h2, hbq]
    field_simp
    linear_combination (p.1.1 ⟨k.1 - m, by omega⟩ - p.1.2 ⟨k.1 - m, by omega⟩) * hainv

private noncomputable def pointToOrbit {K : Type*} [Field K] [CharZero K] {m : ℕ} (hm : 1 ≤ m)
    (P : affineOrbitPointSet K m) : NonConstantPTEOrbit K m :=
  let u : Fin m → K := fun i ↦ P.1.rep (uCoord i)
  let v : Fin m → K := fun i ↦ P.1.rep (vCoord i)
  have huv_eq : joinUV u v = P.1.rep := joinUV_split P.1.rep
  have huv_pte : IsPTEUV u v := by
    rw [← forall_eval_pteFormPoly_eq_zero_iff, huv_eq]
    exact P.2
  have hp_pte : IsDegreeThreePTE (fromUVX u v) (fromUVY u v) ∧ ∑ i, fromUVX u v i = 0 :=
    isPTEUV_iff_isDegreeThreePTE_fromUV.mp huv_pte
  have hnc : ¬ IsConstantPair (fromUVX u v, fromUVY u v) := by
    rintro ⟨c, hc1, hc2⟩
    have hm0 : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsum : ∑ i : Fin m, fromUVX u v i = (m : K) * c := by
      calc
        ∑ i : Fin m, fromUVX u v i = ∑ _i : Fin m, c := Finset.sum_congr rfl fun i _ ↦ hc1 i
        _ = (m : K) * c := by simp
    have hc0 : c = 0 := by
      have : (m : K) * c = 0 := hsum.symm.trans hp_pte.2
      exact (mul_eq_zero.mp this).resolve_left hm0
    have hux : fromUVX u v = 0 := funext fun i ↦ (hc1 i).trans hc0
    have huy : fromUVY u v = 0 := funext fun i ↦ (hc2 i).trans hc0
    obtain ⟨hu0, hv0⟩ := toUV_fromUV u v
    rw [hux, huy] at hu0 hv0
    have hu_zero : u = 0 := hu0.symm.trans (funext fun _ ↦ by simp)
    have hv_zero : v = 0 := hv0.symm.trans (funext fun _ ↦ by simp)
    have hrep0 : P.1.rep = 0 := by rw [← huv_eq, hu_zero, hv_zero, joinUV_zero_zero]
    exact P.1.rep_ne_zero hrep0
  Quotient.mk (nonConstantPTESetoid K m) ⟨(fromUVX u v, fromUVY u v), hp_pte.1, hnc⟩

/-- **Affine-orbit bijection (Footnote 6 & Section 2 opening of `millicharge.tex`)**:
for $m \ge 1$ over any characteristic-zero field $K$, the non-constant affine orbits of solutions
to the degree-3 PTE problem correspond bijectively to the projective rational points $X_m(K)$. -/
noncomputable def nonConstantPTEOrbitEquiv (K : Type*) [Field K] [CharZero K] {m : ℕ}
    (hm : 1 ≤ m) : NonConstantPTEOrbit K m ≃ affineOrbitPointSet K m where
  toFun := Quotient.lift (pairToPoint hm) (pairToPoint_congr hm)
  invFun := pointToOrbit hm
  left_inv := by
    refine Quotient.ind fun p ↦ ?_
    rw [Quotient.lift_mk]
    dsimp only [pointToOrbit]
    refine Quotient.sound ?_
    set b₀ : K := -(∑ i, p.1.1 i) / (m : K)
    set x₀ : Fin m → K := fun i ↦ p.1.1 i + b₀
    set y₀ : Fin m → K := fun i ↦ p.1.2 i + b₀
    set Q : Projectivization K (Fin (2 * m) → K) := (pairToPoint hm p).1
    have hQ : Q = Projectivization.mk K (joinUV (toU x₀ y₀) (toV x₀ y₀))
        (joinUV_zeroSum_ne_zero p.2.2) := rfl
    obtain ⟨c, hc⟩ :=
      (Projectivization.mk_eq_mk_iff K Q.rep (joinUV (toU x₀ y₀) (toV x₀ y₀))
        Q.rep_ne_zero (joinUV_zeroSum_ne_zero p.2.2)).mp
        ((Projectivization.mk_rep Q).trans hQ)
    have hrep : Q.rep = c • joinUV (toU x₀ y₀) (toV x₀ y₀) := hc.symm
    obtain ⟨hx0, hy0⟩ := fromUV_toUV x₀ y₀
    refine ⟨c⁻¹, -b₀, fun i ↦ ?_, fun i ↦ ?_⟩
    · have hu_i : Q.rep (uCoord i) = (c : K) * toU x₀ y₀ i := by
        simpa [Units.smul_def] using congrFun hrep (uCoord i)
      have hv_i : Q.rep (vCoord i) = (c : K) * toV x₀ y₀ i := by
        simpa [Units.smul_def] using congrFun hrep (vCoord i)
      have hx_i : toU x₀ y₀ i + toV x₀ y₀ i = x₀ i := by
        simpa [fromUVX_apply] using congrFun hx0 i
      dsimp only
      rw [Units.val_inv_eq_inv_val, fromUVX_apply, hu_i, hv_i]
      have hsum_i : (c : K) * toU x₀ y₀ i + (c : K) * toV x₀ y₀ i = (c : K) * x₀ i := by
        rw [← mul_add]; exact congrArg ((c : K) * ·) hx_i
      rw [hsum_i, inv_mul_cancel_left₀ (Units.ne_zero c)]
      dsimp [x₀]; ring
    · have hu_i : Q.rep (uCoord i) = (c : K) * toU x₀ y₀ i := by
        simpa [Units.smul_def] using congrFun hrep (uCoord i)
      have hv_i : Q.rep (vCoord i) = (c : K) * toV x₀ y₀ i := by
        simpa [Units.smul_def] using congrFun hrep (vCoord i)
      have hy_i : toU x₀ y₀ i - toV x₀ y₀ i = y₀ i := by
        simpa [fromUVY_apply] using congrFun hy0 i
      dsimp only
      rw [Units.val_inv_eq_inv_val, fromUVY_apply, hu_i, hv_i]
      have hsub_i : (c : K) * toU x₀ y₀ i - (c : K) * toV x₀ y₀ i = (c : K) * y₀ i := by
        rw [← mul_sub]; exact congrArg ((c : K) * ·) hy_i
      rw [hsub_i, inv_mul_cancel_left₀ (Units.ne_zero c)]
      dsimp [y₀]; ring
  right_inv := by
    intro P
    apply Subtype.ext
    dsimp only [pointToOrbit, Quotient.lift_mk, pairToPoint]
    set u : Fin m → K := fun i ↦ P.1.rep (uCoord i)
    set v : Fin m → K := fun i ↦ P.1.rep (vCoord i)
    have huv_eq : joinUV u v = P.1.rep := joinUV_split P.1.rep
    have huv_pte : IsPTEUV u v := by
      rw [← forall_eval_pteFormPoly_eq_zero_iff, huv_eq]
      exact P.2
    have hsum0 : ∑ i, fromUVX u v i = 0 := (isPTEUV_iff_isDegreeThreePTE_fromUV.mp huv_pte).2
    have hb0 : -(∑ i, fromUVX u v i) / (m : K) = 0 := by rw [hsum0, neg_zero, zero_div]
    obtain ⟨hu0, hv0⟩ := toUV_fromUV u v
    refine ((Projectivization.mk_eq_mk_iff K _ P.1.rep _ P.1.rep_ne_zero).mpr ⟨1, ?_⟩).trans
      (Projectivization.mk_rep P.1)
    ext k
    simp only [one_smul]
    have h1 : (fun i ↦ fromUVX u v i + -(∑ j, fromUVX u v j) / (m : K)) = fromUVX u v := by
      ext i; rw [hb0, add_zero]
    have h2 : (fun i ↦ fromUVY u v i + -(∑ j, fromUVX u v j) / (m : K)) = fromUVY u v := by
      ext i; rw [hb0, add_zero]
    exact (congrFun (by rw [h1, h2, hu0, hv0, huv_eq]) k).symm

/-- Mapping a zero-sum `(u, v)` pair via `nonConstantPTEOrbitEquiv` agrees with the canonical
projective point `Projectivization.mk K (joinUV u v) hne`. -/
theorem nonConstantPTEOrbitEquiv_mk_fromUV {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (hm : 1 ≤ m) {u v : Fin m → K} (huv : IsPTEUV u v)
    (hne : joinUV u v ≠ 0) (hnc : ¬ IsConstantPair (fromUVX u v, fromUVY u v)) :
    nonConstantPTEOrbitEquiv K hm
        (Quotient.mk (nonConstantPTESetoid K m)
          ⟨(fromUVX u v, fromUVY u v),
            (isPTEUV_iff_isDegreeThreePTE_fromUV.mp huv).1, hnc⟩) =
      ⟨Projectivization.mk K (joinUV u v) hne,
        (mem_affineOrbitPointSet_mk_iff u v hne).mpr huv⟩ := by
  apply Subtype.ext
  dsimp only [nonConstantPTEOrbitEquiv, Quotient.lift_mk, pairToPoint]
  have hsum0 : ∑ i, fromUVX u v i = 0 := (isPTEUV_iff_isDegreeThreePTE_fromUV.mp huv).2
  have hb0 : -(∑ i, fromUVX u v i) / (m : K) = 0 := by rw [hsum0, neg_zero, zero_div]
  obtain ⟨hu0, hv0⟩ := toUV_fromUV u v
  refine (Projectivization.mk_eq_mk_iff K _ _ _ _).mpr ⟨1, ?_⟩
  ext k; simp only [one_smul]
  have h1 : (fun i ↦ fromUVX u v i + -(∑ j, fromUVX u v j) / (m : K)) = fromUVX u v := by
    ext i; rw [hb0, add_zero]
  have h2 : (fun i ↦ fromUVY u v i + -(∑ j, fromUVX u v j) / (m : K)) = fromUVY u v := by
    ext i; rw [hb0, add_zero]
  exact (congrFun (by rw [h1, h2, hu0, hv0]) k).symm

end AffineOrbitBijection

end Papers.arxiv_2610_26092

end
