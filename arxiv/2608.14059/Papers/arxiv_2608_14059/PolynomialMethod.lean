module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thang Pham, Andrea Pinamonti, Dung The
   Tran, Boqing Xue, "Sharp refined-direction Kakeya estimates in finite Heisenberg groups",
   arXiv:2608.14059v1, https://arxiv.org/abs/2608.14059v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Papers.arxiv_2608_14059.Defs
public import TauCeti.RingTheory.MvPolynomial.HasseDeriv.Taylor

import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing

/-!
# Polynomial Multiplicity Method for Rich Horizontal Directions

This module formalizes the multivariate Hasse–Taylor horizontal multiplicity method on the finite
Heisenberg group $\mathbb{H}_n(\mathbb{F}_q)$ under standard Lean axioms, establishing the
affine-chart rich-direction bound for indicator sets and integer-weighted functions together with
their positive-proportion consequences.

## Main declarations

- `HorizontalVar`, `AmbientVar`, `horizontalCoordEquiv`, `ambientCoordEquiv`: formal variable
  index types and coordinate equivalences identifying $\mathbb{F}^n \times \mathbb{F}^n$ with
  $\mathbb{F}^{2n}$ and $\mathbb{H}_n(\mathbb{F})$ with $\mathbb{F}^{2n+1}$.
- `horizontalTangentMap`, `horizontalTangentSubspace`: the $2n$-dimensional horizontal tangent
  subspace $\mathcal{H}_p = \{(\xi, \sigma(z, \xi)) : \xi \in V\}$ at $p = (z, t)$.
- `hasseTaylorHomogeneous`, `horizontalHomogeneousRestriction`, `horizontalSlicePoly`,
  `HasHorizontalMultiplicity`: Hasse–Taylor homogeneous components $P_p^{(j)}$, their restrictions
  $P_p^{(j)} \circ \iota_p$ along horizontal directions, and horizontal multiplicity
  $\mathrm{mult}_p^{\mathrm{hor}}(P) \ge m$.
- `horizontalMultiplicityMap`, `mem_ker_horizontalMultiplicityMap`,
  `card_horizontalMultiplicityIndex`: linear condition map for horizontal multiplicity and the
  stars-and-bars bound $\binom{m + 2n - 1}{2n}$.
- `exists_horizontal_interpolating_poly`: parameter-counting construction of a nonzero polynomial
  vanishing to horizontal multiplicity at least $m$ on $E$ with degree
  $\lesssim_n |E|^{1/(2n+1)} m^{2n/(2n+1)}$.
- `lineRestriction`, `dvd_lineRestriction_of_hasHorizontalMultiplicity`, `leadingDirPoly`,
  `coeff_totalDegree_lineRestriction`, `leadingDirPoly_ne_zero`: univariate restriction
  $R_{\rho, w}(s) = P(\rho + s w, s)$ along normalized horizontal lines and extraction of the
  nonzero directional leading form $\Gamma_P(\mathbf{Z}) = P^{\mathrm{top}}(\mathbf{Z}, 1)$.
- `sum_rootMultiplicity_le_natDegree`, `polyZeroFinset`, `card_polyZeroFinset_le`,
  `polynomial_rich_line_bound`, `positive_proportion_directions_bound`: univariate multiplicity
  bound, Schwartz–Zippel zero-locus bound, affine rich-direction estimate for sets, and the
  positive-proportion lower bound $|E| \ge c_n q \lambda^{2n}$.
- `weightedEnergy`, `weightedNormalizedRichVectors`, `weighted_affine_rich_bound`,
  `weighted_positive_proportion_directions_bound`: integer-weighted energy $\mathcal{E}_{2n}(\nu)$,
  weighted rich vectors $\widetilde{\Omega}_\lambda(\nu)$, and weighted affine rich-direction and
  positive-proportion bounds.

## Source correspondence

- Section 4.2 (`eq:horizontal-tangent-space`, `def:horizontal-multiplicity`, `eq:Hasse-expansion`,
  `eq:hasse-taylor-at-p`, `eq:restricted-hasse-taylor`, `eq:horizontal-multiplicity-restriction`):
  `horizontalTangentMap`, `horizontalTangentSubspace`, `hasseTaylorHomogeneous`,
  `horizontalHomogeneousRestriction`, `horizontalSlicePoly`, `HasHorizontalMultiplicity`,
  `hasHorizontalMultiplicity_iff_coeff_horizontalSlicePoly`.
- Section 4.2, Lemma 4.3 (`lem:multiplicity-condition-count`): `horizontalMultiplicityMap`,
  `mem_ker_horizontalMultiplicityMap`, `card_horizontalMultiplicityIndex`.
- Section 4.2, Lemma 4.4 (`lem:horizontal-interpolation`): `finrank_restrictTotalDegree_ambientVar`,
  `exists_horizontal_interpolating_poly`.
- Section 4.2, Lemmas 4.5–4.6 (`lem:line-multiplicity`, `lem:leading-term-on-line`):
  `lineRestriction`, `dvd_lineRestriction_of_hasHorizontalMultiplicity`, `leadingDirPoly`,
  `coeff_totalDegree_lineRestriction`, `leadingDirPoly_ne_zero`, `totalDegree_leadingDirPoly_le`.
- Section 4.3, Proposition 4.7, Lemma 4.8, and Corollary 4.9 (`prop:polynomial-rich-line`,
  `lem:polynomial-zero-bounds`, `cor:positive-proportion-directions`):
  `sum_rootMultiplicity_le_natDegree`, `sum_le_natDegree_of_pow_dvd`, `card_polyZeroFinset_le`,
  `polynomial_rich_line_bound`, `positive_proportion_directions_bound`.
- Section 7, Proposition 7.1 (`eq:weighted-normalized-rich-vectors`, `prop:weighted-affine-rich`)
  and positive-proportion consequence used in Proposition 7.2 (`prop:integer-weighted-level`):
  `weightedEnergy`, `weightedNormalizedRichVectors`, `weightedNormalizedRichVectors_indicator`,
  `weighted_affine_rich_bound`, `weighted_positive_proportion_directions_bound`.
-/

public section

namespace Papers.arxiv_2608_14059

open scoped NNRat Polynomial

/-! ### Polynomial variable coordinates and horizontal tangent spaces -/

/-- Index type $\mathrm{Fin}(2n)$ for the horizontal polynomial variables
$Z_1, \ldots, Z_{2n}$. -/
abbrev HorizontalVar (n : ℕ) : Type := Fin (2 * n)

/-- Index type $\mathrm{Fin}(2n + 1)$ for the ambient polynomial variables
$(Z_1, \ldots, Z_{2n}, U)$, with `Fin.last (2 * n)` representing the central variable $U$. -/
abbrev AmbientVar (n : ℕ) : Type := Fin (2 * n + 1)

section Coords
variable {n : ℕ} {𝔽 : Type*}

/-- Canonical index equivalence $\mathrm{Fin}(n) \oplus \mathrm{Fin}(n) \simeq \mathrm{Fin}(2n)$
for horizontal coordinates. -/
def horizontalIndexEquiv (n : ℕ) : Fin n ⊕ Fin n ≃ HorizontalVar n :=
  finSumFinEquiv.trans (finCongr (two_mul n).symm)

private def horizontalPlainEquiv (n : ℕ) (𝔽 : Type*) :
    HorizontalSpace n 𝔽 ≃ (HorizontalVar n → 𝔽) where
  toFun z i := Sum.elim z.1 z.2 ((horizontalIndexEquiv n).symm i)
  invFun f := (fun j ↦ f (horizontalIndexEquiv n (Sum.inl j)),
    fun j ↦ f (horizontalIndexEquiv n (Sum.inr j)))
  left_inv z := Prod.ext (funext fun _ ↦ by simp) (funext fun _ ↦ by simp)
  right_inv f := funext fun i ↦ by
    obtain ⟨x, rfl⟩ := (horizontalIndexEquiv n).surjective i; cases x <;> simp

/-- Linear equivalence identifying `HorizontalSpace n 𝔽` with coordinate tuples
`HorizontalVar n → 𝔽`. -/
def horizontalCoordEquiv (n : ℕ) (𝔽 : Type*) [CommSemiring 𝔽] :
    HorizontalSpace n 𝔽 ≃ₗ[𝔽] (HorizontalVar n → 𝔽) where
  toEquiv := horizontalPlainEquiv n 𝔽
  map_add' _ _ := funext fun i ↦ by
    dsimp [horizontalPlainEquiv]; cases (horizontalIndexEquiv n).symm i <;> rfl
  map_smul' _ _ := funext fun i ↦ by
    dsimp [horizontalPlainEquiv]; cases (horizontalIndexEquiv n).symm i <;> rfl

/-- Evaluation of `horizontalCoordEquiv` on the first $n$ coordinates. -/
@[simp] theorem horizontalCoordEquiv_apply_inl [CommSemiring 𝔽] (z : HorizontalSpace n 𝔽)
    (j : Fin n) : horizontalCoordEquiv n 𝔽 z (horizontalIndexEquiv n (Sum.inl j)) = z.1 j := by
  change Sum.elim z.1 z.2 ((horizontalIndexEquiv n).symm (horizontalIndexEquiv n (Sum.inl j))) = _
  simp

/-- Evaluation of `horizontalCoordEquiv` on the second $n$ coordinates. -/
@[simp] theorem horizontalCoordEquiv_apply_inr [CommSemiring 𝔽] (z : HorizontalSpace n 𝔽)
    (j : Fin n) : horizontalCoordEquiv n 𝔽 z (horizontalIndexEquiv n (Sum.inr j)) = z.2 j := by
  change Sum.elim z.1 z.2 ((horizontalIndexEquiv n).symm (horizontalIndexEquiv n (Sum.inr j))) = _
  simp

/-- First $n$-block coordinate values of `(horizontalCoordEquiv n 𝔽).symm`. -/
@[simp] theorem horizontalCoordEquiv_symm_fst [CommSemiring 𝔽] (f : HorizontalVar n → 𝔽)
    (j : Fin n) :
    ((horizontalCoordEquiv n 𝔽).symm f).1 j = f (horizontalIndexEquiv n (Sum.inl j)) := by rfl

/-- Second $n$-block coordinate values of `(horizontalCoordEquiv n 𝔽).symm`. -/
@[simp] theorem horizontalCoordEquiv_symm_snd [CommSemiring 𝔽] (f : HorizontalVar n → 𝔽)
    (j : Fin n) :
    ((horizontalCoordEquiv n 𝔽).symm f).2 j = f (horizontalIndexEquiv n (Sum.inr j)) := by rfl

/-- Coordinate equivalence identifying `HeisenbergN n 𝔽` with `AmbientVar n → 𝔽`, placing the
horizontal coordinates in `Fin.castSucc i` and the central coordinate in `Fin.last (2 * n)`. -/
def ambientCoordEquiv (n : ℕ) (𝔽 : Type*) : HeisenbergN n 𝔽 ≃ (AmbientVar n → 𝔽) where
  toFun p := Fin.snoc (horizontalPlainEquiv n 𝔽 p.z) p.t
  invFun g := ⟨(horizontalPlainEquiv n 𝔽).symm (fun i ↦ g i.castSucc), g (Fin.last (2 * n))⟩
  left_inv p := by ext : 1 <;> simp [Fin.snoc_castSucc]
  right_inv g := funext fun k ↦ Fin.lastCases (by simp) (fun i ↦ by
    simpa only [Fin.snoc_castSucc] using
      congrFun ((horizontalPlainEquiv n 𝔽).apply_symm_apply (fun j ↦ g j.castSucc)) i) k

/-- Horizontal coordinate values of `ambientCoordEquiv`. -/
@[simp] theorem ambientCoordEquiv_castSucc [CommSemiring 𝔽] (p : HeisenbergN n 𝔽)
    (i : HorizontalVar n) :
    ambientCoordEquiv n 𝔽 p i.castSucc = horizontalCoordEquiv n 𝔽 p.z i := by
  dsimp [ambientCoordEquiv, horizontalCoordEquiv]; exact Fin.snoc_castSucc _ _ _

/-- Central coordinate value of `ambientCoordEquiv`. -/
@[simp] theorem ambientCoordEquiv_last (p : HeisenbergN n 𝔽) :
    ambientCoordEquiv n 𝔽 p (Fin.last (2 * n)) = p.t := by
  dsimp [ambientCoordEquiv]; exact Fin.snoc_last _ _

/-- Decomposition of `ambientCoordEquiv` as `Fin.snoc` of horizontal and central coordinates. -/
theorem ambientCoordEquiv_eq_snoc [CommSemiring 𝔽] (p : HeisenbergN n 𝔽) :
    ambientCoordEquiv n 𝔽 p = Fin.snoc (horizontalCoordEquiv n 𝔽 p.z) p.t := by rfl

/-- Horizontal part of `(ambientCoordEquiv n 𝔽).symm`. -/
@[simp] theorem ambientCoordEquiv_symm_z [CommSemiring 𝔽] (g : AmbientVar n → 𝔽) :
    ((ambientCoordEquiv n 𝔽).symm g).z =
      (horizontalCoordEquiv n 𝔽).symm (fun i ↦ g i.castSucc) := by rfl

/-- Central part of `(ambientCoordEquiv n 𝔽).symm`. -/
@[simp] theorem ambientCoordEquiv_symm_t (g : AmbientVar n → 𝔽) :
    ((ambientCoordEquiv n 𝔽).symm g).t = g (Fin.last (2 * n)) := by rfl

/-- Additive compatibility of `ambientCoordEquiv` with componentwise ambient translation. -/
theorem ambientCoordEquiv_mk_add [CommSemiring 𝔽] (z₁ z₂ : HorizontalSpace n 𝔽) (t₁ t₂ : 𝔽) :
    ambientCoordEquiv n 𝔽 ⟨z₁ + z₂, t₁ + t₂⟩ =
      ambientCoordEquiv n 𝔽 ⟨z₁, t₁⟩ + ambientCoordEquiv n 𝔽 ⟨z₂, t₂⟩ := by
  funext k; refine Fin.lastCases (by simp) (fun _ ↦ by simp) k

/-- Linear parametrization $\iota_p(\xi) = (\xi, \sigma(z, \xi))$ of horizontal directions at
$p = (z, t)$. -/
def horizontalTangentMap [CommRing 𝔽] (p : HeisenbergN n 𝔽) :
    HorizontalSpace n 𝔽 →ₗ[𝔽] HorizontalSpace n 𝔽 × 𝔽 :=
  LinearMap.prod LinearMap.id (symplecticForm n 𝔽 p.z)

/-- Evaluation formula for `horizontalTangentMap`. -/
@[simp] theorem horizontalTangentMap_apply [CommRing 𝔽] (p : HeisenbergN n 𝔽)
    (ξ : HorizontalSpace n 𝔽) :
    horizontalTangentMap p ξ = (ξ, symplecticForm n 𝔽 p.z ξ) := by rfl

/-- Horizontal tangent subspace $\mathcal{H}_p = \{(\xi, \sigma(z, \xi)) : \xi \in V\} \le
V \times \mathbb{F}$. -/
def horizontalTangentSubspace [CommRing 𝔽] (p : HeisenbergN n 𝔽) :
    Submodule 𝔽 (HorizontalSpace n 𝔽 × 𝔽) :=
  LinearMap.range (horizontalTangentMap p)

/-- Graph characterization of membership in `horizontalTangentSubspace p`. -/
@[simp] theorem mem_horizontalTangentSubspace_iff [CommRing 𝔽] {p : HeisenbergN n 𝔽}
    {h : HorizontalSpace n 𝔽 × 𝔽} :
    h ∈ horizontalTangentSubspace p ↔ h.2 = symplecticForm n 𝔽 p.z h.1 :=
  ⟨by rintro ⟨ξ, rfl⟩; rfl, fun hh ↦ ⟨h.1, Prod.ext rfl hh.symm⟩⟩

/-- The horizontal tangent map $\iota_p$ is injective. -/
theorem horizontalTangentMap_injective [CommRing 𝔽] (p : HeisenbergN n 𝔽) :
    Function.Injective (horizontalTangentMap p) := fun _ _ h ↦ congrArg Prod.fst h

/-- Over any field, the horizontal tangent subspace $\mathcal{H}_p$ has dimension $2n$. -/
theorem finrank_horizontalTangentSubspace [Field 𝔽] (p : HeisenbergN n 𝔽) :
    Module.finrank 𝔽 (horizontalTangentSubspace p) = 2 * n :=
  (LinearEquiv.ofInjective (horizontalTangentMap p)
    (horizontalTangentMap_injective p)).finrank_eq.symm.trans finrank_horizontalSpace

end Coords

/-! ### Hasse–Taylor expansion and horizontal multiplicity -/

private theorem eval_aeval_eq {σ τ R : Type*} [CommSemiring R]
    (x : τ → R) (g : σ → MvPolynomial τ R) (P : MvPolynomial σ R) :
    MvPolynomial.eval x (MvPolynomial.aeval g P) =
      MvPolynomial.eval (fun k ↦ MvPolynomial.eval x (g k)) P := by
  induction P using MvPolynomial.induction_on <;> simp_all

private theorem poly_eval_aeval_eq {σ R : Type*} [CommSemiring R]
    (s : R) (g : σ → R[X]) (P : MvPolynomial σ R) :
    (MvPolynomial.aeval g P).eval s = MvPolynomial.eval (fun k ↦ (g k).eval s) P := by
  induction P using MvPolynomial.induction_on <;> simp_all

private theorem poly_taylor_aeval_eq {σ R : Type*} [CommSemiring R]
    (s₀ : R) (g : σ → R[X]) (P : MvPolynomial σ R) :
    Polynomial.taylor s₀ (MvPolynomial.aeval g P) =
      MvPolynomial.aeval (fun k ↦ Polynomial.taylor s₀ (g k)) P := by
  induction P using MvPolynomial.induction_on <;> simp_all

section HasseTaylor
variable {n : ℕ} {𝔽 : Type*} [CommRing 𝔽]

/-- Degree-$j$ homogeneous part $P_p^{(j)}$ of the Hasse–Taylor shift $P(p + \cdot)$ at $p$. -/
noncomputable def hasseTaylorHomogeneous (P : MvPolynomial (AmbientVar n) 𝔽)
    (p : HeisenbergN n 𝔽) (j : ℕ) : MvPolynomial (AmbientVar n) 𝔽 :=
  (MvPolynomial.taylor (ambientCoordEquiv n 𝔽 p) P).homogeneousComponent j

/-- Unfolding formula for `hasseTaylorHomogeneous`. -/
theorem hasseTaylorHomogeneous_def (P : MvPolynomial (AmbientVar n) 𝔽)
    (p : HeisenbergN n 𝔽) (j : ℕ) :
    hasseTaylorHomogeneous P p j =
      (MvPolynomial.taylor (ambientCoordEquiv n 𝔽 p) P).homogeneousComponent j := by rfl

/-- `hasseTaylorHomogeneous P p j` is homogeneous of degree $j$. -/
theorem hasseTaylorHomogeneous_isHomogeneous (P : MvPolynomial (AmbientVar n) 𝔽)
    (p : HeisenbergN n 𝔽) (j : ℕ) : (hasseTaylorHomogeneous P p j).IsHomogeneous j :=
  MvPolynomial.homogeneousComponent_isHomogeneous j _

/-- Monomial coefficients of `hasseTaylorHomogeneous P p j` in terms of Hasse derivatives at $p$. -/
theorem coeff_hasseTaylorHomogeneous (P : MvPolynomial (AmbientVar n) 𝔽) (p : HeisenbergN n 𝔽)
    (j : ℕ) (d : AmbientVar n →₀ ℕ) :
    (hasseTaylorHomogeneous P p j).coeff d =
      if d.degree = j then
        MvPolynomial.eval (ambientCoordEquiv n 𝔽 p) (MvPolynomial.hasseDeriv d P)
      else 0 := by
  rw [hasseTaylorHomogeneous, MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_taylor]

/-- For multi-indices of total degree $j$, the $d$-th coefficient of `hasseTaylorHomogeneous P p j`
is $(\partial^{[d]} P)(p)$. -/
theorem coeff_hasseTaylorHomogeneous_of_degree_eq (P : MvPolynomial (AmbientVar n) 𝔽)
    (p : HeisenbergN n 𝔽) {j : ℕ} {d : AmbientVar n →₀ ℕ} (hd : d.degree = j) :
    (hasseTaylorHomogeneous P p j).coeff d =
      MvPolynomial.eval (ambientCoordEquiv n 𝔽 p) (MvPolynomial.hasseDeriv d P) := by
  rw [coeff_hasseTaylorHomogeneous, ite_eq_left hd]

/-- Formal Hasse–Taylor decomposition $P(p + h) = \sum_{j=0}^{\deg P} P_p^{(j)}(h)$. -/
theorem sum_hasseTaylorHomogeneous (P : MvPolynomial (AmbientVar n) 𝔽) (p : HeisenbergN n 𝔽) :
    ∑ j ∈ Finset.range (P.totalDegree + 1), hasseTaylorHomogeneous P p j =
      MvPolynomial.taylor (ambientCoordEquiv n 𝔽 p) P := by
  have hdeg := MvPolynomial.totalDegree_taylor (ambientCoordEquiv n 𝔽 p) P
  simpa only [hasseTaylorHomogeneous, hdeg] using
    MvPolynomial.sum_homogeneousComponent (MvPolynomial.taylor (ambientCoordEquiv n 𝔽 p) P)

/-- Homogeneous linear polynomial in `HorizontalVar n` representing $v \mapsto \sigma(z, v)$. -/
noncomputable def symplecticLinearPoly (z : HorizontalSpace n 𝔽) :
    MvPolynomial (HorizontalVar n) 𝔽 :=
  ∑ i : HorizontalVar n,
    MvPolynomial.C (symplecticForm n 𝔽 z ((horizontalCoordEquiv n 𝔽).symm (Pi.single i 1))) *
      MvPolynomial.X i

/-- `symplecticLinearPoly z` is homogeneous of degree $1$. -/
theorem symplecticLinearPoly_isHomogeneous (z : HorizontalSpace n 𝔽) :
    (symplecticLinearPoly z).IsHomogeneous 1 :=
  MvPolynomial.IsHomogeneous.sum _ _ 1 fun i _ ↦ MvPolynomial.isHomogeneous_C_mul_X _ i

/-- Evaluating `symplecticLinearPoly z` at `horizontalCoordEquiv n 𝔽 v` recovers $\sigma(z, v)$. -/
@[simp] theorem eval_symplecticLinearPoly (z v : HorizontalSpace n 𝔽) :
    MvPolynomial.eval (horizontalCoordEquiv n 𝔽 v) (symplecticLinearPoly z) =
      symplecticForm n 𝔽 z v := by
  classical
  rw [symplecticLinearPoly, map_sum]
  have hv : v = ∑ i : HorizontalVar n,
      (horizontalCoordEquiv n 𝔽 v i) • (horizontalCoordEquiv n 𝔽).symm (Pi.single i 1) := by
    apply (horizontalCoordEquiv n 𝔽).injective; rw [map_sum]
    conv_lhs => rw [← Finset.univ_sum_single (horizontalCoordEquiv n 𝔽 v)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ext j; by_cases hj : j = i <;> simp [hj]
  conv_rhs => rw [hv]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]

private noncomputable def horizontalSubstMap (p : HeisenbergN n 𝔽) :
    AmbientVar n → MvPolynomial (HorizontalVar n) 𝔽 :=
  Fin.snoc MvPolynomial.X (symplecticLinearPoly p.z)

private theorem horizontalSubstMap_isHomogeneous (p : HeisenbergN n 𝔽) (k : AmbientVar n) :
    (horizontalSubstMap p k).IsHomogeneous 1 :=
  Fin.lastCases (by simpa [horizontalSubstMap] using symplecticLinearPoly_isHomogeneous p.z)
    (fun i ↦ by simpa [horizontalSubstMap] using MvPolynomial.isHomogeneous_X 𝔽 i) k

private theorem eval_horizontalSubstMap (p : HeisenbergN n 𝔽) (v : HorizontalSpace n 𝔽) :
    (fun k ↦ MvPolynomial.eval (horizontalCoordEquiv n 𝔽 v) (horizontalSubstMap p k)) =
      ambientCoordEquiv n 𝔽 ⟨v, symplecticForm n 𝔽 p.z v⟩ := by
  funext k; refine Fin.lastCases (by simp [horizontalSubstMap])
    (fun _ ↦ by simp [horizontalSubstMap]) k

/-- Restriction $P_p^{(j)} \circ \iota_p$ of the $j$-th Hasse–Taylor homogeneous component of $P$
at $p$ to horizontal directions. -/
noncomputable def horizontalHomogeneousRestriction (P : MvPolynomial (AmbientVar n) 𝔽)
    (p : HeisenbergN n 𝔽) (j : ℕ) : MvPolynomial (HorizontalVar n) 𝔽 :=
  MvPolynomial.aeval (horizontalSubstMap p) (hasseTaylorHomogeneous P p j)

/-- Unfolding formula for `horizontalHomogeneousRestriction`. -/
theorem horizontalHomogeneousRestriction_def (P : MvPolynomial (AmbientVar n) 𝔽)
    (p : HeisenbergN n 𝔽) (j : ℕ) :
    horizontalHomogeneousRestriction P p j =
      MvPolynomial.aeval (Fin.snoc MvPolynomial.X (symplecticLinearPoly p.z))
        (hasseTaylorHomogeneous P p j) := by rfl

/-- `horizontalHomogeneousRestriction P p j` is homogeneous of degree $j$ in the $2n$ horizontal
variables. -/
theorem horizontalHomogeneousRestriction_isHomogeneous (P : MvPolynomial (AmbientVar n) 𝔽)
    (p : HeisenbergN n 𝔽) (j : ℕ) :
    (horizontalHomogeneousRestriction P p j).IsHomogeneous j := by
  rw [horizontalHomogeneousRestriction]
  simpa only [one_mul] using
    (hasseTaylorHomogeneous_isHomogeneous P p j).aeval (horizontalSubstMap p)
      (horizontalSubstMap_isHomogeneous p)

/-- Evaluating `horizontalHomogeneousRestriction P p j` at $v \in V$ evaluates $P_p^{(j)}$ at
$\iota_p(v) = (v, \sigma(p.z, v))$. -/
theorem eval_horizontalHomogeneousRestriction (P : MvPolynomial (AmbientVar n) 𝔽)
    (p : HeisenbergN n 𝔽) (j : ℕ) (v : HorizontalSpace n 𝔽) :
    MvPolynomial.eval (horizontalCoordEquiv n 𝔽 v) (horizontalHomogeneousRestriction P p j) =
      MvPolynomial.eval (ambientCoordEquiv n 𝔽 ⟨v, symplecticForm n 𝔽 p.z v⟩)
        (hasseTaylorHomogeneous P p j) := by
  rw [horizontalHomogeneousRestriction, eval_aeval_eq, eval_horizontalSubstMap]

/-- Formal restriction $\widetilde{P}_p(v) = P(p + \iota_p(v)) = P(z + v, t + \sigma(z, v))$ of $P$
to the affine horizontal tangent slice at $p$. -/
noncomputable def horizontalSlicePoly (P : MvPolynomial (AmbientVar n) 𝔽)
    (p : HeisenbergN n 𝔽) : MvPolynomial (HorizontalVar n) 𝔽 :=
  MvPolynomial.aeval
    (fun k ↦ horizontalSubstMap p k + MvPolynomial.C (ambientCoordEquiv n 𝔽 p k)) P

private theorem horizontalSlicePoly_eq_aeval_taylor (P : MvPolynomial (AmbientVar n) 𝔽)
    (p : HeisenbergN n 𝔽) :
    horizontalSlicePoly P p =
      MvPolynomial.aeval (horizontalSubstMap p)
        (MvPolynomial.taylor (ambientCoordEquiv n 𝔽 p) P) := by
  rw [horizontalSlicePoly, MvPolynomial.taylor_apply, ← AlgHom.comp_apply]; congr 1; ext k; simp

/-- Evaluating `horizontalSlicePoly P p` at $v$ yields $P(z + v, t + \sigma(z, v))$. -/
theorem eval_horizontalSlicePoly (P : MvPolynomial (AmbientVar n) 𝔽) (p : HeisenbergN n 𝔽)
    (v : HorizontalSpace n 𝔽) :
    MvPolynomial.eval (horizontalCoordEquiv n 𝔽 v) (horizontalSlicePoly P p) =
      MvPolynomial.eval
        (ambientCoordEquiv n 𝔽 ⟨p.z + v, p.t + symplecticForm n 𝔽 p.z v⟩) P := by
  rw [horizontalSlicePoly_eq_aeval_taylor, eval_aeval_eq, eval_horizontalSubstMap,
    MvPolynomial.eval_taylor, ← ambientCoordEquiv_mk_add, add_comm v p.z,
    add_comm (symplecticForm n 𝔽 p.z v) p.t]

/-- Formal restricted Hasse–Taylor expansion
$\widetilde{P}_p = \sum_{j=0}^{\deg P} (P_p^{(j)} \circ \iota_p)$. -/
theorem sum_horizontalHomogeneousRestriction (P : MvPolynomial (AmbientVar n) 𝔽)
    (p : HeisenbergN n 𝔽) :
    ∑ j ∈ Finset.range (P.totalDegree + 1), horizontalHomogeneousRestriction P p j =
      horizontalSlicePoly P p := by
  rw [horizontalSlicePoly_eq_aeval_taylor, ← sum_hasseTaylorHomogeneous, map_sum]; rfl

/-- The $j$-th homogeneous component of `horizontalSlicePoly P p` is
`horizontalHomogeneousRestriction P p j`. -/
@[simp] theorem homogeneousComponent_horizontalSlicePoly (P : MvPolynomial (AmbientVar n) 𝔽)
    (p : HeisenbergN n 𝔽) (j : ℕ) :
    (horizontalSlicePoly P p).homogeneousComponent j =
      horizontalHomogeneousRestriction P p j := by
  rw [← sum_horizontalHomogeneousRestriction, map_sum]
  by_cases hj : j ≤ P.totalDegree
  · rw [Finset.sum_eq_single j]
    · exact MvPolynomial.homogeneousComponent_eq_self
        (horizontalHomogeneousRestriction_isHomogeneous P p j)
    · intro i _ hij
      rw [MvPolynomial.homogeneousComponent_of_mem
        (horizontalHomogeneousRestriction_isHomogeneous P p i), ite_eq_right hij.symm]
    · exact fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) hnot
  · push Not at hj
    have hzero : horizontalHomogeneousRestriction P p j = 0 := by
      rw [horizontalHomogeneousRestriction, hasseTaylorHomogeneous,
        MvPolynomial.homogeneousComponent_eq_zero]
      · simp
      · rwa [MvPolynomial.totalDegree_taylor]
    rw [hzero]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hij : j ≠ i := ne_of_gt ((Finset.mem_range_succ_iff.mp hi).trans_lt hj)
    rw [MvPolynomial.homogeneousComponent_of_mem
      (horizontalHomogeneousRestriction_isHomogeneous P p i), ite_eq_right hij]

/-- Horizontal multiplicity predicate $\mathrm{mult}_p^{\mathrm{hor}}(P) \ge m$, requiring all
homogeneous components $P_p^{(j)} \circ \iota_p$ of degree $j < m$ to vanish as formal
polynomials. -/
def HasHorizontalMultiplicity (P : MvPolynomial (AmbientVar n) 𝔽) (p : HeisenbergN n 𝔽)
    (m : ℕ) : Prop :=
  ∀ j < m, horizontalHomogeneousRestriction P p j = 0

/-- Unfolding lemma for `HasHorizontalMultiplicity`. -/
theorem hasHorizontalMultiplicity_def (P : MvPolynomial (AmbientVar n) 𝔽) (p : HeisenbergN n 𝔽)
    (m : ℕ) :
    HasHorizontalMultiplicity P p m =
      (∀ j < m, horizontalHomogeneousRestriction P p j = 0) := by rfl

/-- Characterization of `HasHorizontalMultiplicity P p m`. -/
@[simp, grind =] theorem hasHorizontalMultiplicity_iff {P : MvPolynomial (AmbientVar n) 𝔽}
    {p : HeisenbergN n 𝔽} {m : ℕ} :
    HasHorizontalMultiplicity P p m ↔
      ∀ j < m, horizontalHomogeneousRestriction P p j = 0 := by rfl

/-- Every polynomial has horizontal multiplicity at least $0$ at every point. -/
theorem hasHorizontalMultiplicity_zero (P : MvPolynomial (AmbientVar n) 𝔽)
    (p : HeisenbergN n 𝔽) : HasHorizontalMultiplicity P p 0 :=
  fun _ hj ↦ absurd hj (Nat.not_lt_zero _)

/-- Monotonicity of `HasHorizontalMultiplicity` in the multiplicity order. -/
theorem hasHorizontalMultiplicity_mono {P : MvPolynomial (AmbientVar n) 𝔽} {p : HeisenbergN n 𝔽}
    {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) (hm : HasHorizontalMultiplicity P p m₂) :
    HasHorizontalMultiplicity P p m₁ :=
  fun j hj ↦ hm j (hj.trans_le hle)

/-- Equivalence of $\mathrm{mult}_p^{\mathrm{hor}}(P) \ge m$ with vanishing of all monomial
coefficients of total degree $< m$ in $\widetilde{P}_p(v) = P(p + \iota_p(v))$. -/
theorem hasHorizontalMultiplicity_iff_coeff_horizontalSlicePoly
    {P : MvPolynomial (AmbientVar n) 𝔽} {p : HeisenbergN n 𝔽} {m : ℕ} :
    HasHorizontalMultiplicity P p m ↔
      ∀ d : HorizontalVar n →₀ ℕ, d.degree < m → (horizontalSlicePoly P p).coeff d = 0 := by
  rw [hasHorizontalMultiplicity_iff]
  refine ⟨fun hm d hd ↦ ?_, fun hcoeff j hj ↦ ?_⟩
  · have hcomp := hm d.degree hd
    rw [← homogeneousComponent_horizontalSlicePoly] at hcomp
    have hcoeff := congrArg (fun Q : MvPolynomial (HorizontalVar n) 𝔽 ↦ Q.coeff d) hcomp
    rwa [MvPolynomial.coeff_homogeneousComponent, ite_eq_left rfl] at hcoeff
  · rw [← homogeneousComponent_horizontalSlicePoly]
    ext d; rw [MvPolynomial.coeff_homogeneousComponent]
    split_ifs with hd
    · simpa using hcoeff d (hd ▸ hj)
    · simp

end HasseTaylor

/-! ### Counting horizontal multiplicity conditions and polynomial interpolation -/

private theorem degree_eq_univ_sum {r : ℕ} (d : Fin r →₀ ℕ) : d.degree = ∑ i : Fin r, d i :=
  Finsupp.degree_eq_sum d

private noncomputable def boundedDegreeEquivSym (r k : ℕ) :
    {d : Fin r →₀ ℕ // d.degree ≤ k} ≃ Sym (Fin (r + 1)) k :=
  let e₁ : {d : Fin r →₀ ℕ // d.degree ≤ k} ≃ {f : Fin r → ℕ // ∑ i, f i ≤ k} :=
    Finsupp.equivFunOnFinite.subtypeEquiv fun d ↦ by rw [degree_eq_univ_sum]; rfl
  let e₂ : {f : Fin r → ℕ // ∑ i, f i ≤ k} ≃ {g : Fin (r + 1) → ℕ // ∑ i, g i = k} :=
    { toFun := fun f ↦ ⟨Fin.snoc f.1 (k - ∑ i, f.1 i), by
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        exact Nat.add_sub_of_le f.2⟩
      invFun := fun g ↦ ⟨fun i ↦ g.1 i.castSucc, by
        have hsum := g.2; rw [Fin.sum_univ_castSucc] at hsum; lia⟩
      left_inv := fun f ↦ Subtype.ext <| funext fun i ↦ by dsimp; exact Fin.snoc_castSucc _ _ i
      right_inv := fun g ↦ Subtype.ext <| funext fun j ↦ by
        have hsum := g.2; rw [Fin.sum_univ_castSucc] at hsum
        refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · simp only [Fin.snoc_last]; lia
        · simp only [Fin.snoc_castSucc] }
  (e₁.trans e₂).trans (Sym.equivNatSumOfFintype (Fin (r + 1)) k).symm

private noncomputable instance instFintypeBoundedDegree (r k : ℕ) :
    Fintype {d : Fin r →₀ ℕ // d.degree ≤ k} :=
  Fintype.ofEquiv (Sym (Fin (r + 1)) k) (boundedDegreeEquivSym r k).symm

private theorem card_boundedDegree (r k : ℕ) :
    Fintype.card {d : Fin r →₀ ℕ // d.degree ≤ k} = (k + r).choose r := by
  rw [Fintype.card_congr (boundedDegreeEquivSym r k), Sym.card_sym_eq_choose, Fintype.card_fin]
  have h1 : r + 1 + k - 1 = k + r := by lia
  rw [h1, Nat.choose_symm_add]

/-- Finite-type structure on multi-indices of degree strictly less than $m$ in $2n$ variables. -/
noncomputable scoped instance instFintypeHorizontalMultiplicityIndex (n m : ℕ) :
    Fintype {d : HorizontalVar n →₀ ℕ // d.degree < m} :=
  let f : {d : HorizontalVar n →₀ ℕ // d.degree < m} → (HorizontalVar n → Fin m) :=
    fun d i ↦ ⟨d.1 i, (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans_lt
      (Finsupp.degree_eq_sum d.1 ▸ d.2)⟩
  Fintype.ofInjective f fun _ _ h ↦ Subtype.ext <| Finsupp.ext fun i ↦
    congrArg Fin.val (congrFun h i)

/-- Homogeneous `𝔽`-linear map sending an ambient polynomial $P$ to the degree-$< m$ monomial
coefficients of $\widetilde{P}_p$. -/
noncomputable def horizontalMultiplicityMap {n : ℕ} {𝔽 : Type*} [CommRing 𝔽]
    (p : HeisenbergN n 𝔽) (m : ℕ) :
    MvPolynomial (AmbientVar n) 𝔽 →ₗ[𝔽] ({d : HorizontalVar n →₀ ℕ // d.degree < m} → 𝔽) :=
  LinearMap.pi fun d ↦
    (MvPolynomial.lcoeff 𝔽 d.1).comp
      (MvPolynomial.aeval
        (fun k ↦ horizontalSubstMap p k + MvPolynomial.C (ambientCoordEquiv n 𝔽 p k))).toLinearMap

/-- Coordinate evaluation of `horizontalMultiplicityMap`. -/
@[simp] theorem horizontalMultiplicityMap_apply {n : ℕ} {𝔽 : Type*} [CommRing 𝔽]
    (p : HeisenbergN n 𝔽) (m : ℕ) (P : MvPolynomial (AmbientVar n) 𝔽)
    (d : {d : HorizontalVar n →₀ ℕ // d.degree < m}) :
    horizontalMultiplicityMap p m P d = (horizontalSlicePoly P p).coeff d.1 := by rfl

/-- Kernel characterization: $P \in \ker(\mathrm{horizontalMultiplicityMap}\ p\ m)$ if and only if
$\mathrm{mult}_p^{\mathrm{hor}}(P) \ge m$. -/
theorem mem_ker_horizontalMultiplicityMap {n : ℕ} {𝔽 : Type*} [CommRing 𝔽]
    {P : MvPolynomial (AmbientVar n) 𝔽} {p : HeisenbergN n 𝔽} {m : ℕ} :
    P ∈ LinearMap.ker (horizontalMultiplicityMap p m) ↔ HasHorizontalMultiplicity P p m := by
  rw [LinearMap.mem_ker, funext_iff, hasHorizontalMultiplicity_iff_coeff_horizontalSlicePoly]
  exact ⟨fun h d hd ↦ h ⟨d, hd⟩, fun h d ↦ h d.1 d.2⟩

/-- Stars-and-bars count $\binom{m + 2n - 1}{2n}$ of the degree-$< m$ horizontal monomial
conditions at one point for $m \ge 1$. -/
theorem card_horizontalMultiplicityIndex {n m : ℕ} (hm : 1 ≤ m) :
    Fintype.card {d : HorizontalVar n →₀ ℕ // d.degree < m} = (m + 2 * n - 1).choose (2 * n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have heq : {d : HorizontalVar n →₀ ℕ // d.degree < k + 1} ≃
      {d : Fin (2 * n) →₀ ℕ // d.degree ≤ k} :=
    Equiv.subtypeEquivRight fun _ ↦ Nat.lt_succ_iff
  rw [Fintype.card_congr heq, card_boundedDegree]; congr 1; lia

/-- Vector-space dimension $\binom{D_0 + 2n + 1}{2n + 1}$ of ambient polynomials of total degree
at most $D_0$. -/
theorem finrank_restrictTotalDegree_ambientVar {n : ℕ} (𝔽 : Type*) [Field 𝔽] (D₀ : ℕ) :
    Module.finrank 𝔽 (MvPolynomial.restrictTotalDegree (AmbientVar n) 𝔽 D₀) =
      (D₀ + 2 * n + 1).choose (2 * n + 1) := by
  let s : Set (AmbientVar n →₀ ℕ) := {d | (d.sum fun _ e ↦ e) ≤ D₀}
  have heq : s ≃ {d : Fin (2 * n + 1) →₀ ℕ // d.degree ≤ D₀} :=
    Equiv.subtypeEquivRight fun _ ↦ Iff.rfl
  let : Fintype s := Fintype.ofEquiv _ heq.symm
  let b : Module.Basis s 𝔽 (MvPolynomial.restrictTotalDegree (AmbientVar n) 𝔽 D₀) :=
    MvPolynomial.basisRestrictSupport 𝔽 s
  rw [b.repr.finrank_eq, Module.finrank_finsupp_self, Fintype.card_congr heq,
    card_boundedDegree (2 * n + 1) D₀, add_assoc]

private theorem pow_add_one_le_choose_mul_factorial (D k : ℕ) :
    (D + 1) ^ k ≤ (D + k).choose k * k.factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hchoose := (Nat.add_one_mul_choose_eq (D + k) k).symm
    calc
      (D + 1) ^ (k + 1) = (D + 1) * (D + 1) ^ k := pow_succ' (D + 1) k
      _ ≤ (D + k + 1) * ((D + k).choose k * k.factorial) := Nat.mul_le_mul (by lia) ih
      _ = ((D + k + 1).choose (k + 1) * (k + 1)) * k.factorial := by rw [hchoose, mul_assoc]
      _ = (D + (k + 1)).choose (k + 1) * (k + 1).factorial := by
        rw [Nat.factorial_succ, ← add_assoc]; ring

private theorem choose_le_pow (b r : ℕ) : b.choose r ≤ b ^ r := by
  have hmul : ∀ c s : ℕ, c.choose s * s.factorial ≤ c ^ s := fun c s ↦ by
    induction s generalizing c with
    | zero => simp
    | succ s ih =>
      rcases c with _ | c
      · simp
      · have hch := (Nat.add_one_mul_choose_eq c s).symm
        calc
          (c + 1).choose (s + 1) * (s + 1).factorial
            = ((c + 1).choose (s + 1) * (s + 1)) * s.factorial := by rw [Nat.factorial_succ]; ring
          _ = (c + 1) * (c.choose s * s.factorial) := by rw [hch, mul_assoc]
          _ ≤ (c + 1) * c ^ s := Nat.mul_le_mul_left (c + 1) (ih c)
          _ ≤ (c + 1) * (c + 1) ^ s :=
            Nat.mul_le_mul_left (c + 1) (Nat.pow_le_pow_left (Nat.le_succ c) s)
          _ = (c + 1) ^ (s + 1) := (pow_succ' (c + 1) s).symm
  exact (Nat.le_mul_of_pos_right _ (Nat.factorial_pos r)).trans (hmul b r)

private theorem card_multiplicity_le_pow {n : ℕ} (hn : 1 ≤ n) (a : ℕ) :
    Fintype.card {d : HorizontalVar n →₀ ℕ // d.degree < a} ≤ (2 * n) ^ (2 * n) * a ^ (2 * n) := by
  rcases eq_or_ne a 0 with rfl | ha0
  · have : IsEmpty {d : HorizontalVar n →₀ ℕ // d.degree < 0} := ⟨fun d ↦ Nat.not_lt_zero _ d.2⟩
    rw [Fintype.card_eq_zero, zero_pow (by lia : 2 * n ≠ 0), mul_zero]
  · have ha1 : 1 ≤ a := Nat.one_le_iff_ne_zero.mpr ha0
    rw [card_horizontalMultiplicityIndex ha1]
    have hle : a + 2 * n - 1 ≤ 2 * n * a := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ha1
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      have hEq : k + 1 + 2 * (m + 1) - 1 = k + 2 * m + 2 := by lia
      rw [hEq]; nlinarith
    exact (choose_le_pow _ _).trans
      ((Nat.pow_le_pow_left hle (2 * n)).trans_eq (mul_pow (2 * n) a (2 * n)))

private theorem exists_poly_of_sum_conditions_lt {n : ℕ} {𝔽 : Type*} [Field 𝔽]
    (S : Finset (HeisenbergN n 𝔽)) (μ : HeisenbergN n 𝔽 → ℕ) (D₀ : ℕ)
    (hlt : ∑ p ∈ S, Fintype.card {d : HorizontalVar n →₀ ℕ // d.degree < μ p} <
      (D₀ + 2 * n + 1).choose (2 * n + 1)) :
    ∃ P : MvPolynomial (AmbientVar n) 𝔽,
      P ≠ 0 ∧ P.totalDegree ≤ D₀ ∧ ∀ p ∈ S, HasHorizontalMultiplicity P p (μ p) := by
  let Dom := MvPolynomial.restrictTotalDegree (AmbientVar n) 𝔽 D₀
  let Cod := ∀ p : S, {d : HorizontalVar n →₀ ℕ // d.degree < μ p.1} → 𝔽
  let L : Dom →ₗ[𝔽] Cod :=
    LinearMap.pi fun p ↦ (horizontalMultiplicityMap p.1 (μ p.1)).comp Dom.subtype
  have hDom := finrank_restrictTotalDegree_ambientVar (n := n) 𝔽 D₀
  have hCod : Module.finrank 𝔽 Cod =
      ∑ p ∈ S, Fintype.card {d : HorizontalVar n →₀ ℕ // d.degree < μ p} := by
    rw [Module.finrank_pi_fintype]; simp only [Module.finrank_pi]
    exact Finset.sum_attach S fun p ↦ Fintype.card {d : HorizontalVar n →₀ ℕ // d.degree < μ p}
  have hex : ∃ Q : Dom, Q ≠ 0 ∧ L Q = 0 := by
    by_contra! hker
    have hInj : Function.Injective L := (injective_iff_map_eq_zero L).mpr fun Q hLQ ↦ by
      by_contra hQ0; exact hker Q hQ0 hLQ
    have hle : Module.finrank 𝔽 Dom ≤ Module.finrank 𝔽 Cod :=
      (LinearEquiv.ofInjective L hInj).finrank_eq.trans_le
        (Submodule.finrank_le (LinearMap.range L))
    rw [hDom, hCod] at hle; lia
  rcases hex with ⟨⟨P, hPdeg⟩, hQne, hLP⟩
  refine ⟨P, fun h0 ↦ hQne (Subtype.ext h0),
    (MvPolynomial.mem_restrictTotalDegree _ _ _).mp hPdeg, fun p hp ↦ ?_⟩
  rw [← mem_ker_horizontalMultiplicityMap, LinearMap.mem_ker]; exact congrFun hLP ⟨p, hp⟩

private def interpConstNat (n : ℕ) : ℕ :=
  (2 * n) ^ (2 * n) * (2 * n + 1).factorial

private theorem one_le_interpConstNat (n : ℕ) : 1 ≤ interpConstNat n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [interpConstNat]
  · exact Nat.mul_pos (Nat.pow_pos (by lia)) (Nat.factorial_pos _)

private theorem rpow_inv_pow_2n1 {n : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (1 / (2 * (n : ℝ) + 1))) ^ (2 * n + 1) = x := by
  have hk0 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  have hkcast : ((2 * n + 1 : ℕ) : ℝ) = 2 * (n : ℝ) + 1 := by push_cast; ring
  rw [← Real.rpow_mul_natCast hx, hkcast, one_div_mul_cancel hk0, Real.rpow_one]

private theorem rpow_2n_div_pow_2n1 {n : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (2 * (n : ℝ) / (2 * (n : ℝ) + 1))) ^ (2 * n + 1) = x ^ (2 * n) := by
  have hk0 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  have hkcast : ((2 * n + 1 : ℕ) : ℝ) = 2 * (n : ℝ) + 1 := by push_cast; ring
  have h2ncast : ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) := by push_cast; ring
  rw [← Real.rpow_mul_natCast hx, hkcast, div_mul_cancel₀ _ hk0, ← h2ncast, Real.rpow_natCast]

private theorem exists_weighted_interpolating_poly_aux {n : ℕ} (hn : 1 ≤ n) {𝔽 : Type*} [Field 𝔽]
    (S : Finset (HeisenbergN n 𝔽)) (μ : HeisenbergN n 𝔽 → ℕ) (m ℰ : ℕ)
    (hsum : ∑ p ∈ S, μ p ^ (2 * n) ≤ m ^ (2 * n) * ℰ) :
    ∃ P : MvPolynomial (AmbientVar n) 𝔽,
      P ≠ 0 ∧ (∀ p ∈ S, HasHorizontalMultiplicity P p (μ p)) ∧
        (P.totalDegree : ℝ) ≤ (interpConstNat n : ℝ) *
          (ℰ : ℝ) ^ (1 / (2 * (n : ℝ) + 1)) * (m : ℝ) ^ (2 * (n : ℝ) / (2 * (n : ℝ) + 1)) := by
  have hC1 : (1 : ℝ) ≤ (interpConstNat n : ℝ) := by exact_mod_cast one_le_interpConstNat n
  set C : ℝ := (interpConstNat n : ℝ)
  set X : ℝ := C * (ℰ : ℝ) ^ (1 / (2 * (n : ℝ) + 1)) *
    (m : ℝ) ^ (2 * (n : ℝ) / (2 * (n : ℝ) + 1))
  have hX0 : 0 ≤ X := by positivity
  set D₀ : ℕ := ⌊X⌋₊
  have hD₀_le : (D₀ : ℝ) ≤ X := Nat.floor_le hX0
  have hM_le : ∑ p ∈ S, Fintype.card {d : HorizontalVar n →₀ ℕ // d.degree < μ p} ≤
      (2 * n) ^ (2 * n) * (m ^ (2 * n) * ℰ) :=
    (Finset.sum_le_sum fun p _ ↦ card_multiplicity_le_pow hn (μ p)).trans <|
      (Finset.mul_sum _ _ _).symm.trans_le (Nat.mul_le_mul_left _ hsum)
  have hXpow : ((∑ p ∈ S, Fintype.card {d : HorizontalVar n →₀ ℕ // d.degree < μ p}) *
      (2 * n + 1).factorial : ℝ) ≤ X ^ (2 * n + 1) := by
    have hCpow : C ≤ C ^ (2 * n + 1) := le_self_pow₀ hC1 (by lia)
    calc
      ((∑ p ∈ S, Fintype.card {d : HorizontalVar n →₀ ℕ // d.degree < μ p}) *
          (2 * n + 1).factorial : ℝ)
        ≤ (((2 * n) ^ (2 * n) * (m ^ (2 * n) * ℰ) * (2 * n + 1).factorial : ℕ) : ℝ) := by
          exact_mod_cast Nat.mul_le_mul_right _ hM_le
      _ = C * (ℰ : ℝ) * (m : ℝ) ^ (2 * n) := by
          simp only [C, interpConstNat]; push_cast; ring
      _ ≤ C ^ (2 * n + 1) * (ℰ : ℝ) * (m : ℝ) ^ (2 * n) := by gcongr
      _ = X ^ (2 * n + 1) := by
          simp only [X, mul_pow]
          rw [rpow_inv_pow_2n1 (Nat.cast_nonneg ℰ), rpow_2n_div_pow_2n1 (Nat.cast_nonneg m)]
  have hchoose_lt : ∑ p ∈ S, Fintype.card {d : HorizontalVar n →₀ ℕ // d.degree < μ p} <
      (D₀ + 2 * n + 1).choose (2 * n + 1) := by
    have hpow_lt : X ^ (2 * n + 1) < ((D₀ : ℝ) + 1) ^ (2 * n + 1) :=
      pow_lt_pow_left₀ (Nat.lt_floor_add_one X) hX0 (by lia)
    have hcast_lt :
        ((∑ p ∈ S, Fintype.card {d : HorizontalVar n →₀ ℕ // d.degree < μ p}) *
          (2 * n + 1).factorial : ℝ) <
        (((D₀ + (2 * n + 1)).choose (2 * n + 1) * (2 * n + 1).factorial : ℕ) : ℝ) :=
      (hXpow.trans_lt hpow_lt).trans_le
        (by exact_mod_cast pow_add_one_le_choose_mul_factorial D₀ (2 * n + 1))
    have hnat_lt :
        (∑ p ∈ S, Fintype.card {d : HorizontalVar n →₀ ℕ // d.degree < μ p}) *
          (2 * n + 1).factorial <
        (D₀ + 2 * n + 1).choose (2 * n + 1) * (2 * n + 1).factorial := by
      rw [add_assoc]; exact_mod_cast hcast_lt
    exact lt_of_mul_lt_mul_right hnat_lt (Nat.zero_le _)
  obtain ⟨P, hPne, hPdeg, hPmult⟩ := exists_poly_of_sum_conditions_lt S μ D₀ hchoose_lt
  exact ⟨P, hPne, hPmult, (Nat.cast_le.mpr hPdeg).trans hD₀_le⟩

/-- Parameter-counting interpolation: for every nonempty finite subset $E \subset
\mathbb{H}_n(\mathbb{F})$ and $m \ge 1$, there exists a nonzero ambient polynomial $P$ vanishing to
horizontal multiplicity at least $m$ at every point of $E$ with degree
$\le C_{\mathrm{int}} |E|^{1/(2n+1)} m^{2n/(2n+1)}$. -/
theorem exists_horizontal_interpolating_poly {n : ℕ} (hn : 1 ≤ n) :
    ∃ C_int : ℝ, 1 ≤ C_int ∧ ∀ {𝔽 : Type*} [Field 𝔽] (E : Finset (HeisenbergN n 𝔽)),
      E.Nonempty → ∀ m : ℕ, 1 ≤ m →
        ∃ P : MvPolynomial (AmbientVar n) 𝔽, P ≠ 0 ∧
          (∀ p ∈ E, HasHorizontalMultiplicity P p m) ∧
          (P.totalDegree : ℝ) ≤ C_int * (E.card : ℝ) ^ (1 / (2 * (n : ℝ) + 1)) *
            (m : ℝ) ^ (2 * (n : ℝ) / (2 * (n : ℝ) + 1)) := by
  refine ⟨(interpConstNat n : ℝ), by exact_mod_cast one_le_interpConstNat n,
    fun E _ m _ ↦ ?_⟩
  have hsum : ∑ _p ∈ E, m ^ (2 * n) ≤ m ^ (2 * n) * E.card := by
    rw [Finset.sum_const, smul_eq_mul, mul_comm]
  exact exists_weighted_interpolating_poly_aux hn E (fun _ ↦ m) m E.card hsum

/-! ### Restriction to normalized horizontal lines and directional leading form -/

section LineRestriction
variable {n : ℕ} {𝔽 : Type*} [CommRing 𝔽]

private noncomputable def lineSubstMap (ρ w : HorizontalSpace n 𝔽) : AmbientVar n → 𝔽[X] :=
  Fin.snoc
    (fun i ↦ Polynomial.C (horizontalCoordEquiv n 𝔽 ρ i) +
      Polynomial.C (horizontalCoordEquiv n 𝔽 w i) * Polynomial.X)
    Polynomial.X

private theorem natDegree_lineSubstMap_le (ρ w : HorizontalSpace n 𝔽) (k : AmbientVar n) :
    (lineSubstMap ρ w k).natDegree ≤ 1 := by
  refine Fin.lastCases (by simp [lineSubstMap, Polynomial.natDegree_X_le]) (fun i ↦ ?_) k
  simp only [lineSubstMap, Fin.snoc_castSucc]
  refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
  exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le

/-- Univariate polynomial restriction $R_{\rho, w}(s) = P(\rho + s w, s)$ along the normalized
horizontal line $L_w(\rho)$. -/
noncomputable def lineRestriction (P : MvPolynomial (AmbientVar n) 𝔽)
    (ρ w : HorizontalSpace n 𝔽) : 𝔽[X] :=
  MvPolynomial.aeval (lineSubstMap ρ w) P

/-- Unfolding formula for `lineRestriction`. -/
theorem lineRestriction_def (P : MvPolynomial (AmbientVar n) 𝔽) (ρ w : HorizontalSpace n 𝔽) :
    lineRestriction P ρ w =
      MvPolynomial.aeval
        (Fin.snoc
          (fun i ↦ Polynomial.C (horizontalCoordEquiv n 𝔽 ρ i) +
            Polynomial.C (horizontalCoordEquiv n 𝔽 w i) * Polynomial.X)
          Polynomial.X)
        P := by rfl

/-- Evaluating `lineRestriction P ρ w` at $s \in \mathbb{F}$ computes $P(\rho + s w, s)$. -/
@[simp] theorem eval_lineRestriction (P : MvPolynomial (AmbientVar n) 𝔽)
    (ρ w : HorizontalSpace n 𝔽) (s : 𝔽) :
    (lineRestriction P ρ w).eval s =
      MvPolynomial.eval (ambientCoordEquiv n 𝔽 ⟨ρ + s • w, s⟩) P := by
  rw [lineRestriction, poly_eval_aeval_eq]; congr 2; funext k
  refine Fin.lastCases (by simp [lineSubstMap]) (fun i ↦ ?_) k
  simp only [lineSubstMap, Fin.snoc_castSucc, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, ambientCoordEquiv_castSucc, map_add, map_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Restricting $P$ to any normalized line does not increase the degree:
$\deg R_{\rho, w} \le \deg P$. -/
theorem natDegree_lineRestriction_le (P : MvPolynomial (AmbientVar n) 𝔽)
    (ρ w : HorizontalSpace n 𝔽) : (lineRestriction P ρ w).natDegree ≤ P.totalDegree := by
  rw [lineRestriction]
  conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent P, map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
  exact ((MvPolynomial.homogeneousComponent_isHomogeneous j P).natDegree_aeval_le
    (natDegree_lineSubstMap_le ρ w)).trans (Finset.mem_range_succ_iff.mp hj)

private theorem taylor_lineRestriction_eq_sum (P : MvPolynomial (AmbientVar n) 𝔽)
    (ρ w : HorizontalSpace n 𝔽) (s₀ : 𝔽) :
    Polynomial.taylor s₀ (lineRestriction P ρ w) =
      ∑ j ∈ Finset.range (P.totalDegree + 1),
        Polynomial.monomial j
          (MvPolynomial.eval (ambientCoordEquiv n 𝔽 ⟨w, 1⟩)
            (hasseTaylorHomogeneous P ⟨ρ + s₀ • w, s₀⟩ j)) := by
  set p : HeisenbergN n 𝔽 := ⟨ρ + s₀ • w, s₀⟩
  let u : AmbientVar n → 𝔽[X] :=
    fun k ↦ Polynomial.X * Polynomial.C (ambientCoordEquiv n 𝔽 ⟨w, 1⟩ k)
  have hLHS : Polynomial.taylor s₀ (lineRestriction P ρ w) =
      MvPolynomial.aeval u (MvPolynomial.taylor (ambientCoordEquiv n 𝔽 p) P) := by
    rw [lineRestriction, poly_taylor_aeval_eq, MvPolynomial.taylor_apply, ← AlgHom.comp_apply]
    congr 1; apply MvPolynomial.algHom_ext; intro k
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, map_add, MvPolynomial.aeval_C,
      Polynomial.algebraMap_eq]
    refine Fin.lastCases (by simp [lineSubstMap, u, p]) (fun i ↦ ?_) k
    simp only [lineSubstMap, u, p, Fin.snoc_castSucc, ambientCoordEquiv_castSucc, map_add,
      map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Polynomial.taylor_apply,
      Polynomial.C_comp, Polynomial.mul_comp, Polynomial.X_comp, Polynomial.C_mul]
    ring
  rw [hLHS, ← sum_hasseTaylorHomogeneous P p, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hQ_eq : MvPolynomial.aeval u (hasseTaylorHomogeneous P p j) =
      Polynomial.C (MvPolynomial.eval (ambientCoordEquiv n 𝔽 ⟨w, 1⟩)
        (hasseTaylorHomogeneous P p j)) * Polynomial.X ^ j := by
    set Q := hasseTaylorHomogeneous P p j
    have hQ : Q.IsHomogeneous j := hasseTaylorHomogeneous_isHomogeneous P p j
    conv_lhs => rw [Q.as_sum, map_sum]
    rw [MvPolynomial.eval_eq, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd_deg : ∑ k ∈ d.support, d k = j :=
      (hQ.degree_eq_sum_deg_support hd).symm
    rw [MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq, Finsupp.prod,
      Finset.prod_congr rfl (fun k _ ↦ mul_pow (Polynomial.X : 𝔽[X]) _ (d k)),
      Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hd_deg, map_mul,
      map_prod]
    simp only [map_pow]
    ring
  rw [hQ_eq, Polynomial.C_mul_X_pow_eq_monomial]

/-- If $\sigma(\rho, w) = 1$ and $P$ has horizontal multiplicity at least $m$ at
$p = (\rho + s_0 w, s_0)$, then $(X - s_0)^m$ divides $R_{\rho, w}(X)$. -/
theorem dvd_lineRestriction_of_hasHorizontalMultiplicity {P : MvPolynomial (AmbientVar n) 𝔽}
    {ρ w : HorizontalSpace n 𝔽} (hσ : symplecticForm n 𝔽 ρ w = 1) {s₀ : 𝔽} {m : ℕ}
    (hm : HasHorizontalMultiplicity P ⟨ρ + s₀ • w, s₀⟩ m) :
    (Polynomial.X - Polynomial.C s₀) ^ m ∣ lineRestriction P ρ w := by
  set p : HeisenbergN n 𝔽 := ⟨ρ + s₀ • w, s₀⟩
  have hσp : symplecticForm n 𝔽 p.z w = 1 := by
    change symplecticForm n 𝔽 (ρ + s₀ • w) w = 1
    rw [LinearMap.BilinForm.add_left, LinearMap.BilinForm.smul_left, hσ, symplecticForm_self,
      mul_zero, add_zero]
  have hcoeff : ∀ j < m, (Polynomial.taylor s₀ (lineRestriction P ρ w)).coeff j = 0 := by
    intro j hj
    rw [taylor_lineRestriction_eq_sum, ← Polynomial.lcoeff_apply, map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply]
    split_ifs with hij
    · subst hij
      have heval := eval_horizontalHomogeneousRestriction P p i w
      rw [hσp, hm i hj, map_zero] at heval; exact heval.symm
    · rfl
  rw [← Polynomial.sum_taylor_eq (lineRestriction P ρ w) s₀, Polynomial.sum_def]
  refine Finset.dvd_sum fun j hj ↦ ?_
  have hmj : m ≤ j := by
    by_contra! hlt; exact Polynomial.mem_support_iff.mp hj (hcoeff j hlt)
  exact dvd_mul_of_dvd_right (pow_dvd_pow (Polynomial.X - Polynomial.C s₀) hmj) _

/-- Directional leading polynomial $\Gamma_P(\mathbf{Z}) = P^{\mathrm{top}}(\mathbf{Z}, 1)$,
evaluating the top homogeneous component of $P$ at $U = 1$. -/
noncomputable def leadingDirPoly (P : MvPolynomial (AmbientVar n) 𝔽) :
    MvPolynomial (HorizontalVar n) 𝔽 :=
  MvPolynomial.aeval (Fin.snoc MvPolynomial.X 1) (P.homogeneousComponent P.totalDegree)

/-- Unfolding formula for `leadingDirPoly`. -/
theorem leadingDirPoly_def (P : MvPolynomial (AmbientVar n) 𝔽) :
    leadingDirPoly P =
      MvPolynomial.aeval (Fin.snoc MvPolynomial.X 1)
        (P.homogeneousComponent P.totalDegree) := by rfl

private theorem coeff_mul_add_of_natDegree_le {R : Type*} [CommSemiring R]
    {f g : R[X]} {a b : ℕ} (hf : f.natDegree ≤ a) (hg : g.natDegree ≤ b) :
    (f * g).coeff (a + b) = f.coeff a * g.coeff b := by
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (a, b)]
  · rintro ⟨i, j⟩ hij hne
    rw [Finset.mem_antidiagonal] at hij
    by_cases hia : a < i
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hf.trans_lt hia), zero_mul]
    · have hjb : b < j := by
        have hne' : i ≠ a ∨ j ≠ b := by by_contra! hEq; exact hne (Prod.ext hEq.1 hEq.2)
        lia
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hg.trans_lt hjb), mul_zero]
  · intro hnot; simp at hnot

private theorem coeff_pow_linear_eq {R : Type*} [CommSemiring R] (α β : R) (e : ℕ) :
    ((Polynomial.C α + Polynomial.C β * Polynomial.X) ^ e).natDegree ≤ e ∧
      ((Polynomial.C α + Polynomial.C β * Polynomial.X) ^ e).coeff e = β ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
    have h1 : (Polynomial.C α + Polynomial.C β * Polynomial.X).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
      exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
    have hc1 : (Polynomial.C α + Polynomial.C β * Polynomial.X).coeff 1 = β := by simp
    exact ⟨by rw [pow_succ]; exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add ih.1 h1),
      by rw [pow_succ, coeff_mul_add_of_natDegree_le ih.1 h1, ih.2, hc1, pow_succ]⟩

private theorem coeff_prod_pow_linear_eq {ι R : Type*} [CommSemiring R]
    (s : Finset ι) (α β : ι → R) (d : ι → ℕ) :
    (∏ k ∈ s, (Polynomial.C (α k) + Polynomial.C (β k) * Polynomial.X) ^ d k).natDegree ≤
        ∑ k ∈ s, d k ∧
      (∏ k ∈ s, (Polynomial.C (α k) + Polynomial.C (β k) * Polynomial.X) ^ d k).coeff
        (∑ k ∈ s, d k) = ∏ k ∈ s, β k ^ d k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hks ih =>
    rw [Finset.prod_insert hks, Finset.sum_insert hks, Finset.prod_insert hks]
    have hk := coeff_pow_linear_eq (α k) (β k) (d k)
    exact ⟨Polynomial.natDegree_mul_le.trans (Nat.add_le_add hk.1 ih.1),
      (coeff_mul_add_of_natDegree_le hk.1 ih.1).trans (by rw [hk.2, ih.2])⟩

/-- The coefficient of $s^{\deg P}$ in $R_{\rho, w}(s)$ is $\Gamma_P(w)$, independent of $\rho$. -/
theorem coeff_totalDegree_lineRestriction (P : MvPolynomial (AmbientVar n) 𝔽)
    (ρ w : HorizontalSpace n 𝔽) :
    (lineRestriction P ρ w).coeff P.totalDegree =
      MvPolynomial.eval (horizontalCoordEquiv n 𝔽 w) (leadingDirPoly P) := by
  set D := P.totalDegree
  set Q := P.homogeneousComponent D
  have hsplit : lineRestriction P ρ w =
      (∑ j ∈ Finset.range D, MvPolynomial.aeval (lineSubstMap ρ w) (P.homogeneousComponent j)) +
        MvPolynomial.aeval (lineSubstMap ρ w) Q := by
    rw [lineRestriction]
    conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent P, map_sum, Finset.sum_range_succ]
  have hlow : (∑ j ∈ Finset.range D,
      MvPolynomial.aeval (lineSubstMap ρ w) (P.homogeneousComponent j)).coeff D = 0 := by
    rw [← Polynomial.lcoeff_apply, map_sum]
    refine Finset.sum_eq_zero fun j hj ↦ Polynomial.coeff_eq_zero_of_natDegree_lt ?_
    exact ((MvPolynomial.homogeneousComponent_isHomogeneous j P).natDegree_aeval_le
      (natDegree_lineSubstMap_le ρ w)).trans_lt (Finset.mem_range.mp hj)
  rw [hsplit, Polynomial.coeff_add, hlow, zero_add]
  let α : AmbientVar n → 𝔽 := Fin.snoc (horizontalCoordEquiv n 𝔽 ρ) 0
  let β : AmbientVar n → 𝔽 := Fin.snoc (horizontalCoordEquiv n 𝔽 w) 1
  have hmap : lineSubstMap ρ w =
      fun k ↦ Polynomial.C (α k) + Polynomial.C (β k) * Polynomial.X := by
    funext k; refine Fin.lastCases (by simp [lineSubstMap, α, β])
      (fun _ ↦ by simp [lineSubstMap, α, β]) k
  have heval_lead : MvPolynomial.eval (horizontalCoordEquiv n 𝔽 w) (leadingDirPoly P) =
      MvPolynomial.eval β Q := by
    rw [leadingDirPoly, eval_aeval_eq]
    congr 2; funext k; refine Fin.lastCases (by simp [β]) (fun _ ↦ by simp [β]) k
  rw [heval_lead, hmap]
  conv_lhs => rw [Q.as_sum, map_sum]
  rw [← Polynomial.lcoeff_apply, map_sum, MvPolynomial.eval_eq]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdD : ∑ k ∈ d.support, d k = D :=
    ((MvPolynomial.homogeneousComponent_isHomogeneous D P).degree_eq_sum_deg_support hd).symm
  rw [Polynomial.lcoeff_apply, MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq,
    Polynomial.coeff_C_mul, Finsupp.prod, ← hdD, (coeff_prod_pow_linear_eq d.support α β d).2]

private noncomputable def projHorizFinsupp (d : AmbientVar n →₀ ℕ) : HorizontalVar n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i ↦ d i.castSucc

private theorem degree_projHorizFinsupp_add_last (d : AmbientVar n →₀ ℕ) :
    (projHorizFinsupp d).degree + d (Fin.last (2 * n)) = d.degree := by
  rw [degree_eq_univ_sum, degree_eq_univ_sum, Fin.sum_univ_castSucc]; rfl

private theorem aeval_snoc_X_one_monomial (d : AmbientVar n →₀ ℕ) (c : 𝔽) :
    MvPolynomial.aeval (Fin.snoc MvPolynomial.X 1) (MvPolynomial.monomial d c) =
      MvPolynomial.monomial (projHorizFinsupp d) c := by
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
    Finsupp.prod_of_support_subset d (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
    Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, one_pow, mul_one]
  rw [MvPolynomial.monomial_eq,
    Finsupp.prod_of_support_subset (projHorizFinsupp d) (Finset.subset_univ _) _
      (fun _ _ ↦ pow_zero _)]
  rfl

private theorem leadingDirPoly_eq_sum_monomial (P : MvPolynomial (AmbientVar n) 𝔽) :
    leadingDirPoly P = ∑ d ∈ (P.homogeneousComponent P.totalDegree).support,
      MvPolynomial.monomial (projHorizFinsupp d)
        ((P.homogeneousComponent P.totalDegree).coeff d) := by
  change MvPolynomial.aeval (Fin.snoc MvPolynomial.X 1)
    (P.homogeneousComponent P.totalDegree) = _
  conv_lhs => rw [(P.homogeneousComponent P.totalDegree).as_sum, map_sum]
  exact Finset.sum_congr rfl fun d _ ↦ aeval_snoc_X_one_monomial d _

/-- For every nonzero polynomial $P$, the directional leading polynomial $\Gamma_P$ is nonzero. -/
theorem leadingDirPoly_ne_zero {P : MvPolynomial (AmbientVar n) 𝔽} (hP : P ≠ 0) :
    leadingDirPoly P ≠ 0 := by
  set D := P.totalDegree
  set Q := P.homogeneousComponent D
  have hQ : Q ≠ 0 := MvPolynomial.homogeneousComponent_totalDegree_ne_zero P hP
  obtain ⟨d₀, hd₀⟩ := MvPolynomial.support_nonempty.mpr hQ
  intro hzero
  have hc0 : (leadingDirPoly P).coeff (projHorizFinsupp d₀) = 0 := by rw [hzero]; simp
  rw [leadingDirPoly_eq_sum_monomial, MvPolynomial.coeff_sum, Finset.sum_eq_single d₀] at hc0
  · simp only [MvPolynomial.coeff_monomial, ↓reduceIte] at hc0
    exact MvPolynomial.mem_support_iff.mp hd₀ hc0
  · intro d hd hne
    rw [MvPolynomial.coeff_monomial, ite_eq_right_iff]; intro hproj; exfalso; apply hne
    have hdegQ := MvPolynomial.homogeneousComponent_isHomogeneous D P
    have hdD : d.degree = D := by
      rw [Finsupp.degree_eq_weight_one]; exact hdegQ (MvPolynomial.mem_support_iff.mp hd)
    have hd₀D : d₀.degree = D := by
      rw [Finsupp.degree_eq_weight_one]; exact hdegQ (MvPolynomial.mem_support_iff.mp hd₀)
    have hlast : d (Fin.last (2 * n)) = d₀ (Fin.last (2 * n)) := by
      have h1 := degree_projHorizFinsupp_add_last d
      have h2 := degree_projHorizFinsupp_add_last d₀
      rw [hproj, hdD] at h1; rw [hd₀D] at h2; lia
    ext k; refine Fin.lastCases hlast (fun i ↦ congrFun (congrArg DFunLike.coe hproj) i) k
  · intro hnot; exact absurd hd₀ hnot

/-- Total degree bound $\deg \Gamma_P \le \deg P$. -/
theorem totalDegree_leadingDirPoly_le (P : MvPolynomial (AmbientVar n) 𝔽) :
    (leadingDirPoly P).totalDegree ≤ P.totalDegree := by
  rw [leadingDirPoly_eq_sum_monomial]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd ↦ ?_)
  have hdD : d.degree = P.totalDegree := by
    rw [Finsupp.degree_eq_weight_one]
    exact (MvPolynomial.homogeneousComponent_isHomogeneous P.totalDegree P)
      (MvPolynomial.mem_support_iff.mp hd)
  have hproj_le : (projHorizFinsupp d).degree ≤ P.totalDegree := by
    have h := degree_projHorizFinsupp_add_last d; lia
  exact (MvPolynomial.totalDegree_monomial_le (projHorizFinsupp d) _).trans hproj_le

end LineRestriction

/-! ### Polynomial zero bounds, weighted energy, and rich-direction estimates -/

/-- Over any field, the sum of root multiplicities of a univariate polynomial $f$ over a finite
set $A$ is at most $\deg f$. -/
theorem sum_rootMultiplicity_le_natDegree {𝕂 : Type*} [Field 𝕂] (f : 𝕂[X]) (A : Finset 𝕂) :
    ∑ a ∈ A, f.rootMultiplicity a ≤ f.natDegree := by
  classical
  calc
    ∑ a ∈ A, f.rootMultiplicity a
      = ∑ a ∈ A, f.roots.count a := by simp only [Polynomial.count_roots]
    _ = ∑ a ∈ A ∩ f.roots.toFinset, f.roots.count a := by
      refine (Finset.sum_subset Finset.inter_subset_left fun a ha hnot ↦ ?_).symm
      rw [Finset.mem_inter, Multiset.mem_toFinset] at hnot
      exact Multiset.count_eq_zero.mpr fun hm ↦ hnot ⟨ha, hm⟩
    _ ≤ ∑ a ∈ f.roots.toFinset, f.roots.count a :=
      Finset.sum_le_sum_of_subset Finset.inter_subset_right
    _ = Multiset.card f.roots := Multiset.toFinset_sum_count_eq f.roots
    _ ≤ f.natDegree := f.card_roots'

/-- Divisibility form of the univariate multiplicity bound: if $f \neq 0$ and
$(X - a)^{\mu(a)} \mid f$ for every $a \in A$, then $\sum_{a \in A} \mu(a) \le \deg f$. -/
theorem sum_le_natDegree_of_pow_dvd {𝕂 : Type*} [Field 𝕂] {f : 𝕂[X]} (hf : f ≠ 0)
    (A : Finset 𝕂) (μ : 𝕂 → ℕ) (hdvd : ∀ a ∈ A, (Polynomial.X - Polynomial.C a) ^ μ a ∣ f) :
    ∑ a ∈ A, μ a ≤ f.natDegree :=
  (Finset.sum_le_sum fun a ha ↦ (Polynomial.le_rootMultiplicity_iff hf).mpr (hdvd a ha)).trans
    (sum_rootMultiplicity_le_natDegree f A)

/-- Finite zero locus $\{x \in \mathbb{F}^d : H(x) = 0\}$ of a multivariate polynomial $H$. -/
noncomputable def polyZeroFinset {d : ℕ} {𝔽 : Type*} [CommSemiring 𝔽] [Fintype 𝔽]
    (H : MvPolynomial (Fin d) 𝔽) : Finset (Fin d → 𝔽) := by
  classical exact Finset.univ.filter fun x ↦ MvPolynomial.eval x H = 0

/-- Membership characterization for `polyZeroFinset`. -/
@[simp] theorem mem_polyZeroFinset_iff {d : ℕ} {𝔽 : Type*} [CommSemiring 𝔽] [Fintype 𝔽]
    {H : MvPolynomial (Fin d) 𝔽} {x : Fin d → 𝔽} :
    x ∈ polyZeroFinset H ↔ MvPolynomial.eval x H = 0 := by
  classical simp [polyZeroFinset]

/-- Schwartz–Zippel zero-locus bound $|\{x \in \mathbb{F}^d : H(x) = 0\}| \le D |\mathbb{F}|^{d-1}$
for any nonzero polynomial $H$ in $d \ge 1$ variables of total degree at most $D$. -/
theorem card_polyZeroFinset_le {d D : ℕ} {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] (hd : 1 ≤ d)
    {H : MvPolynomial (Fin d) 𝔽} (hH : H ≠ 0) (hdeg : H.totalDegree ≤ D) :
    (polyZeroFinset H).card ≤ D * Fintype.card 𝔽 ^ (d - 1) := by
  classical
  have hsz := MvPolynomial.schwartz_zippel_totalDegree hH (Finset.univ : Finset 𝔽)
  have hfilter :
      (Finset.filter (fun f : Fin d → 𝔽 ↦ MvPolynomial.eval f H = 0)
        (Fintype.piFinset fun _ : Fin d ↦ (Finset.univ : Finset 𝔽))) = polyZeroFinset H := by
    rw [Fintype.piFinset_univ]; rfl
  rw [hfilter, Finset.card_univ] at hsz
  set q : ℕ := Fintype.card 𝔽
  have hq0 : (q : ℚ≥0) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  have hqd : (q : ℚ≥0) ^ d = (q : ℚ≥0) ^ (d - 1) * (q : ℚ≥0) := by
    rw [← pow_succ, Nat.sub_add_cancel hd]
  have hmul : ((polyZeroFinset H).card : ℚ≥0) ≤ (D : ℚ≥0) * (q : ℚ≥0) ^ (d - 1) := by
    have h1 := (div_le_iff₀ (pow_pos (by positivity) d : (0 : ℚ≥0) < (q : ℚ≥0) ^ d)).mp hsz
    have h2 : (H.totalDegree : ℚ≥0) / (q : ℚ≥0) * (q : ℚ≥0) ^ d =
        (H.totalDegree : ℚ≥0) * (q : ℚ≥0) ^ (d - 1) := by
      rw [hqd, div_mul_eq_mul_div, ← mul_assoc, mul_div_cancel_right₀ _ hq0]
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hdeg) (by positivity))
  exact_mod_cast hmul

/-- Integer-weighted energy $\mathcal{E}_{2n}(\nu) = \sum_{p \in \mathbb{H}_n(\mathbb{F})}
\nu(p)^{2n}$. -/
def weightedEnergy (n : ℕ) {𝔽 : Type*} [Fintype 𝔽] (ν : HeisenbergN n 𝔽 → ℕ) : ℕ :=
  ∑ p, ν p ^ (2 * n)

/-- Unfolding formula for `weightedEnergy`. -/
theorem weightedEnergy_def (n : ℕ) {𝔽 : Type*} [Fintype 𝔽] (ν : HeisenbergN n 𝔽 → ℕ) :
    weightedEnergy n ν = ∑ p, ν p ^ (2 * n) := by rfl

/-- Weighted normalized rich-vector set $\widetilde{\Omega}_\lambda(\nu)$ consisting of nonzero
$w \in V$ admitting $\rho \in V$ with $\sigma(\rho, w) = 1$ and
$\sum_{p \in L_w(\rho)} \nu(p) \ge \lambda$. -/
noncomputable def weightedNormalizedRichVectors {n : ℕ} {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽]
    (ν : HeisenbergN n 𝔽 → ℕ) (lam : ℝ) : Finset (HorizontalSpace n 𝔽) := by
  classical
  exact Finset.univ.filter fun w ↦ w ≠ 0 ∧ ∃ ρ : HorizontalSpace n 𝔽,
    symplecticForm n 𝔽 ρ w = 1 ∧ lam ≤ ∑ p ∈ normalizedLinePts w ρ, (ν p : ℝ)

/-- Membership characterization for `weightedNormalizedRichVectors`. -/
@[simp] theorem mem_weightedNormalizedRichVectors_iff {n : ℕ} {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽]
    {ν : HeisenbergN n 𝔽 → ℕ} {lam : ℝ} {w : HorizontalSpace n 𝔽} :
    w ∈ weightedNormalizedRichVectors ν lam ↔
      w ≠ 0 ∧ ∃ ρ : HorizontalSpace n 𝔽,
        symplecticForm n 𝔽 ρ w = 1 ∧ lam ≤ ∑ p ∈ normalizedLinePts w ρ, (ν p : ℝ) := by
  classical simp [weightedNormalizedRichVectors]

private theorem mem_normalizedRichVectors_iff_exists {n : ℕ} {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽]
    [DecidableEq 𝔽] {E : Finset (HeisenbergN n 𝔽)} {lam : ℝ} {w : HorizontalSpace n 𝔽} :
    w ∈ normalizedRichVectors E lam ↔ w ≠ 0 ∧ ∃ ρ : HorizontalSpace n 𝔽,
      symplecticForm n 𝔽 ρ w = 1 ∧ lam ≤ ((normalizedLinePts w ρ ∩ E).card : ℝ) := by
  rw [mem_normalizedRichVectors_iff_richDirections]
  constructor
  · rintro ⟨hw, hrich⟩
    rw [mem_richDirections_iff, le_refinedMaximalOp_iff] at hrich
    rcases hrich with ⟨L, hL, hlam⟩
    obtain ⟨⟨ρ, hρ⟩, hEq⟩ := (normalizedLineEquiv hw).surjective ⟨L, hL⟩
    have hpts : L.1 = normalizedLinePts w ρ := by
      rw [← congrArg (fun x ↦ x.1.1) hEq, normalizedLineEquiv_pts]
    rw [hpts, sum_norm_charFun_eq_card_inter] at hlam
    exact ⟨hw, ρ, hρ, hlam⟩
  · rintro ⟨hw, ρ, hρ, hlam⟩
    refine ⟨hw, ?_⟩
    rw [mem_richDirections_iff, le_refinedMaximalOp_iff]
    refine ⟨(normalizedLineEquiv hw ⟨ρ, hρ⟩).1, (normalizedLineEquiv hw ⟨ρ, hρ⟩).2, ?_⟩
    simpa only [normalizedLineEquiv_pts, sum_norm_charFun_eq_card_inter] using hlam

/-- Specializing `weightedNormalizedRichVectors` to the $\{0, 1\}$-valued indicator
$\mathbf{1}_E$ of $E$ recovers `normalizedRichVectors E lam`. -/
theorem weightedNormalizedRichVectors_indicator {n : ℕ} {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽]
    (E : Finset (HeisenbergN n 𝔽)) (lam : ℝ) :
    weightedNormalizedRichVectors ((E : Set (HeisenbergN n 𝔽)).indicator 1) lam =
      normalizedRichVectors E lam := by
  classical
  let indNat : HeisenbergN n 𝔽 → ℕ := (E : Set (HeisenbergN n 𝔽)).indicator 1
  change weightedNormalizedRichVectors indNat lam = _
  ext w; rw [mem_weightedNormalizedRichVectors_iff, mem_normalizedRichVectors_iff_exists]
  refine and_congr_right fun _ ↦ exists_congr fun ρ ↦ and_congr_right fun _ ↦ ?_
  have hpt : ∀ p : HeisenbergN n 𝔽, (indNat p : ℝ) = if p ∈ E then 1 else 0 :=
    fun p ↦ by by_cases hp : p ∈ E <;> simp [indNat, hp]
  simp [hpt]

/-- Weighted energy of the $\{0, 1\}$-valued indicator $\mathbf{1}_E$ equals $|E|$ for $n \ge 1$. -/
theorem weightedEnergy_indicator {n : ℕ} (hn : 1 ≤ n) {𝔽 : Type*} [Fintype 𝔽]
    (E : Finset (HeisenbergN n 𝔽)) :
    weightedEnergy n ((E : Set (HeisenbergN n 𝔽)).indicator 1) = E.card := by
  classical
  rw [weightedEnergy_def]
  have hpt : ∀ p : HeisenbergN n 𝔽,
      ((E : Set (HeisenbergN n 𝔽)).indicator (1 : HeisenbergN n 𝔽 → ℕ) p) ^ (2 * n) =
        if p ∈ E then 1 else 0 := fun p ↦ by
    by_cases hp : p ∈ E <;> simp [hp, zero_pow (by lia : 2 * n ≠ 0)]
  simp [hpt]

private theorem choose_gap_multiplicity_bounds {n : ℕ} {C_int : ℝ} (hC : 1 ≤ C_int)
    {ℰ : ℕ} (hℰ : 1 ≤ ℰ) {lam : ℝ} (hlam : 1 ≤ lam) :
    let C_gap : ℝ := (2 * C_int) ^ (2 * n + 1)
    let m₀ : ℝ := max 1 ((ℰ : ℝ) / lam ^ (2 * n + 1))
    let m : ℕ := ⌈C_gap * m₀⌉₊
    1 ≤ m ∧ ∀ D : ℕ,
      (D : ℝ) ≤ C_int * (ℰ : ℝ) ^ (1 / (2 * (n : ℝ) + 1)) *
        (m : ℝ) ^ (2 * (n : ℝ) / (2 * (n : ℝ) + 1)) →
      (D : ℝ) < (m : ℝ) * lam ∧
        (D : ℝ) ≤ C_int * (C_gap + 1) *
          max ((ℰ : ℝ) ^ (1 / (2 * (n : ℝ) + 1))) ((ℰ : ℝ) / lam ^ (2 * n)) := by
  intro C_gap m₀ m
  have hCgap1 : 1 ≤ C_gap := one_le_pow₀ (by linarith)
  have hm1_real : 1 ≤ (m : ℝ) :=
    (one_le_mul_of_one_le_of_one_le hCgap1 (le_max_left _ _)).trans (Nat.le_ceil _)
  refine ⟨by exact_mod_cast hm1_real, fun D hD ↦ ?_⟩
  have hDpow : (D : ℝ) ^ (2 * n + 1) ≤ C_int ^ (2 * n + 1) * (ℰ : ℝ) * (m : ℝ) ^ (2 * n) :=
    (pow_le_pow_left₀ (Nat.cast_nonneg D) hD (2 * n + 1)).trans_eq <| by
      rw [mul_pow, mul_pow, rpow_inv_pow_2n1 (Nat.cast_nonneg ℰ),
        rpow_2n_div_pow_2n1 (Nat.cast_nonneg m)]
  refine ⟨?_, ?_⟩
  · have hm_ge : C_gap * ((ℰ : ℝ) / lam ^ (2 * n + 1)) ≤ (m : ℝ) :=
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)).trans (Nat.le_ceil _)
    have hlam_pos : 0 < lam ^ (2 * n + 1) := by positivity
    have hmul_ge : 2 ^ (2 * n + 1) * (C_int ^ (2 * n + 1) * (ℰ : ℝ)) ≤
        (m : ℝ) * lam ^ (2 * n + 1) := by
      have h1 := mul_le_mul_of_nonneg_right hm_ge hlam_pos.le
      have h2 : C_gap * ((ℰ : ℝ) / lam ^ (2 * n + 1)) * lam ^ (2 * n + 1) =
          2 ^ (2 * n + 1) * (C_int ^ (2 * n + 1) * (ℰ : ℝ)) := by
        simp only [C_gap, mul_pow]; rw [mul_assoc, div_mul_cancel₀ _ hlam_pos.ne']; ring
      rwa [h2] at h1
    have hℰ1 : (1 : ℝ) ≤ (ℰ : ℝ) := by exact_mod_cast hℰ
    have hstrict : C_int ^ (2 * n + 1) * (ℰ : ℝ) < (m : ℝ) * lam ^ (2 * n + 1) :=
      (lt_mul_of_one_lt_left (by positivity) (one_lt_pow₀ (by norm_num) (by lia))).trans_le hmul_ge
    refine lt_of_pow_lt_pow_left₀ (2 * n + 1) (by positivity) ?_
    calc
      (D : ℝ) ^ (2 * n + 1) ≤ C_int ^ (2 * n + 1) * (ℰ : ℝ) * (m : ℝ) ^ (2 * n) := hDpow
      _ < ((m : ℝ) * lam ^ (2 * n + 1)) * (m : ℝ) ^ (2 * n) :=
        mul_lt_mul_of_pos_right hstrict (by positivity)
      _ = ((m : ℝ) * lam) ^ (2 * n + 1) := by rw [mul_pow, pow_succ]; ring
  · set M : ℝ := max ((ℰ : ℝ) ^ (1 / (2 * (n : ℝ) + 1))) ((ℰ : ℝ) / lam ^ (2 * n))
    have hM0 : 0 ≤ M := le_trans (by positivity) (le_max_left _ _)
    have hm_le : (m : ℝ) ≤ (C_gap + 1) * m₀ := by
      have := Nat.ceil_lt_add_one (by positivity : 0 ≤ C_gap * m₀)
      have : 1 ≤ m₀ := le_max_left _ _; nlinarith
    have hℰm₀ : (ℰ : ℝ) * m₀ ^ (2 * n) ≤ M ^ (2 * n + 1) := by
      dsimp only [m₀]
      by_cases hcase : (ℰ : ℝ) / lam ^ (2 * n + 1) ≤ 1
      · rw [max_eq_left hcase, one_pow, mul_one, ← rpow_inv_pow_2n1 (n := n) (Nat.cast_nonneg ℰ)]
        exact pow_le_pow_left₀ (by positivity) (le_max_left _ _) (2 * n + 1)
      · push Not at hcase
        have hident : (ℰ : ℝ) * ((ℰ : ℝ) / lam ^ (2 * n + 1)) ^ (2 * n) =
            ((ℰ : ℝ) / lam ^ (2 * n)) ^ (2 * n + 1) := by
          rw [div_pow, div_pow, ← pow_mul, ← pow_mul, mul_comm (2 * n + 1) (2 * n),
            mul_div_assoc', ← pow_succ']
        rw [max_eq_right hcase.le, hident]
        exact pow_le_pow_left₀ (by positivity) (le_max_right _ _) (2 * n + 1)
    have hCgap_pow : (C_gap + 1) ^ (2 * n) ≤ (C_gap + 1) ^ (2 * n + 1) :=
      pow_le_pow_right₀ (by linarith) (Nat.le_succ _)
    refine le_of_pow_le_pow_left₀ (by lia : 2 * n + 1 ≠ 0) (by positivity) ?_
    calc
      (D : ℝ) ^ (2 * n + 1) ≤ C_int ^ (2 * n + 1) * (ℰ : ℝ) * (m : ℝ) ^ (2 * n) := hDpow
      _ ≤ C_int ^ (2 * n + 1) * (ℰ : ℝ) * ((C_gap + 1) * m₀) ^ (2 * n) := by gcongr
      _ = C_int ^ (2 * n + 1) * (C_gap + 1) ^ (2 * n) * ((ℰ : ℝ) * m₀ ^ (2 * n)) := by
          rw [mul_pow]; ring
      _ ≤ C_int ^ (2 * n + 1) * (C_gap + 1) ^ (2 * n + 1) * M ^ (2 * n + 1) := by gcongr
      _ = (C_int * (C_gap + 1) * M) ^ (2 * n + 1) := by rw [mul_pow, mul_pow]

private theorem normalizedLineParam_injective {n : ℕ} {𝔽 : Type*} [CommRing 𝔽]
    (w ρ : HorizontalSpace n 𝔽) :
    Function.Injective (fun s : 𝔽 ↦ (⟨ρ + s • w, s⟩ : HeisenbergN n 𝔽)) :=
  fun _ _ h ↦ congrArg HeisenbergN.t h

private theorem normalizedLinePts_eq_image {n : ℕ} {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽]
    [DecidableEq 𝔽] (w ρ : HorizontalSpace n 𝔽) :
    normalizedLinePts w ρ = Finset.univ.image fun s : 𝔽 ↦ (⟨ρ + s • w, s⟩ : HeisenbergN n 𝔽) := by
  ext q; simp [mem_normalizedLinePts_iff, eq_comm]

/-- Weighted affine rich-direction bound: for $n \ge 1$, every $\nu : \mathbb{H}_n(\mathbb{F}) \to
\mathbb{N}$ and $\lambda \ge 1$ satisfy
$|\widetilde{\Omega}_\lambda(\nu)| \le C_w |\mathbb{F}|^{2n-1}
\max\{\mathcal{E}_{2n}(\nu)^{1/(2n+1)}, \mathcal{E}_{2n}(\nu) / \lambda^{2n}\}$. -/
theorem weighted_affine_rich_bound {n : ℕ} (hn : 1 ≤ n) :
    ∃ C_w : ℝ, 0 < C_w ∧
      ∀ {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] (ν : HeisenbergN n 𝔽 → ℕ) {lam : ℝ}, 1 ≤ lam →
        ((weightedNormalizedRichVectors ν lam).card : ℝ) ≤
          C_w * (Fintype.card 𝔽 : ℝ) ^ (2 * n - 1) *
            max ((weightedEnergy n ν : ℝ) ^ (1 / (2 * (n : ℝ) + 1)))
              ((weightedEnergy n ν : ℝ) / lam ^ (2 * n)) := by
  have hCint : (1 : ℝ) ≤ (interpConstNat n : ℝ) := by exact_mod_cast one_le_interpConstNat n
  set C_int : ℝ := (interpConstNat n : ℝ)
  set C_gap : ℝ := (2 * C_int) ^ (2 * n + 1)
  set C_w : ℝ := C_int * (C_gap + 1)
  refine ⟨C_w, by positivity, fun {𝔽} _ _ ν {lam} hlam ↦ ?_⟩
  classical
  rcases eq_or_ne (weightedEnergy n ν) 0 with hE0 | hEpos
  · have hν0 : ∀ p, ν p = 0 := fun p ↦ eq_zero_of_pow_eq_zero <|
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Nat.zero_le _).mp hE0 p (Finset.mem_univ p)
    have hempty : weightedNormalizedRichVectors ν lam = ∅ := by
      ext w
      simp only [mem_weightedNormalizedRichVectors_iff, hν0, Nat.cast_zero, Finset.sum_const_zero,
        Finset.notMem_empty, iff_false, not_and, not_exists]
      intro _ _ _; linarith
    rw [hempty, Finset.card_empty, Nat.cast_zero]
    have hmax0 : (0 : ℝ) ≤ max ((weightedEnergy n ν : ℝ) ^ (1 / (2 * (n : ℝ) + 1)))
        ((weightedEnergy n ν : ℝ) / lam ^ (2 * n)) := le_trans (by positivity) (le_max_left _ _)
    positivity
  · obtain ⟨hm1, hGap⟩ :=
      choose_gap_multiplicity_bounds (n := n) hCint (Nat.one_le_iff_ne_zero.mpr hEpos) hlam
    set m : ℕ := ⌈C_gap * max 1 ((weightedEnergy n ν : ℝ) / lam ^ (2 * n + 1))⌉₊
    have hsum_mult : ∑ p ∈ (Finset.univ : Finset (HeisenbergN n 𝔽)), (m * ν p) ^ (2 * n) ≤
        m ^ (2 * n) * weightedEnergy n ν := by
      simp_rw [mul_pow, ← Finset.mul_sum, weightedEnergy]; exact le_rfl
    obtain ⟨P, hPne, hPmult, hPdeg⟩ := exists_weighted_interpolating_poly_aux hn Finset.univ
      (fun p ↦ m * ν p) m (weightedEnergy n ν) hsum_mult
    obtain ⟨hD_lt, hD_le⟩ := hGap P.totalDegree hPdeg
    have hsub : (weightedNormalizedRichVectors ν lam).image (horizontalCoordEquiv n 𝔽) ⊆
        polyZeroFinset (leadingDirPoly P) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨w, hwRich, rfl⟩
      obtain ⟨_, ρ, hρ, hsum_lam⟩ := mem_weightedNormalizedRichVectors_iff.mp hwRich
      rw [mem_polyZeroFinset_iff, ← coeff_totalDegree_lineRestriction P ρ w]
      have hRzero : lineRestriction P ρ w = 0 := by
        by_contra hRne
        have hdvd : ∀ s ∈ (Finset.univ : Finset 𝔽),
            (Polynomial.X - Polynomial.C s) ^ (m * ν ⟨ρ + s • w, s⟩) ∣ lineRestriction P ρ w :=
          fun s _ ↦ dvd_lineRestriction_of_hasHorizontalMultiplicity hρ
            (hPmult ⟨ρ + s • w, s⟩ (Finset.mem_univ _))
        have hle := (sum_le_natDegree_of_pow_dvd hRne Finset.univ
          (fun s ↦ m * ν ⟨ρ + s • w, s⟩) hdvd).trans (natDegree_lineRestriction_le P ρ w)
        have hline_sum : ∑ s : 𝔽, (ν ⟨ρ + s • w, s⟩ : ℝ) =
            ∑ p ∈ normalizedLinePts w ρ, (ν p : ℝ) := by
          rw [normalizedLinePts_eq_image,
            Finset.sum_image fun _ _ _ _ h ↦ normalizedLineParam_injective w ρ h]
        have hlt_real : (P.totalDegree : ℝ) < ((∑ s : 𝔽, m * ν ⟨ρ + s • w, s⟩ : ℕ) : ℝ) :=
          hD_lt.trans_le <|
            (mul_le_mul_of_nonneg_left hsum_lam (Nat.cast_nonneg m)).trans_eq <| by
              rw [← hline_sum, Finset.mul_sum]; push_cast; rfl
        exact not_lt_of_ge hle (by exact_mod_cast hlt_real)
      simp [hRzero]
    have hcard_le : (weightedNormalizedRichVectors ν lam).card ≤
        P.totalDegree * Fintype.card 𝔽 ^ (2 * n - 1) :=
      (Finset.card_image_of_injective _ (horizontalCoordEquiv n 𝔽).injective).symm.trans_le <|
        (Finset.card_le_card hsub).trans <|
          card_polyZeroFinset_le (by lia) (leadingDirPoly_ne_zero hPne)
            (totalDegree_leadingDirPoly_le P)
    calc
      ((weightedNormalizedRichVectors ν lam).card : ℝ)
        ≤ (P.totalDegree : ℝ) * (Fintype.card 𝔽 : ℝ) ^ (2 * n - 1) := by exact_mod_cast hcard_le
      _ ≤ (C_w * max ((weightedEnergy n ν : ℝ) ^ (1 / (2 * (n : ℝ) + 1)))
            ((weightedEnergy n ν : ℝ) / lam ^ (2 * n))) * (Fintype.card 𝔽 : ℝ) ^ (2 * n - 1) :=
          mul_le_mul_of_nonneg_right hD_le (by positivity)
      _ = C_w * (Fintype.card 𝔽 : ℝ) ^ (2 * n - 1) *
            max ((weightedEnergy n ν : ℝ) ^ (1 / (2 * (n : ℝ) + 1)))
              ((weightedEnergy n ν : ℝ) / lam ^ (2 * n)) := by ring

/-- Polynomial rich-direction bound in the affine chart: for $n \ge 1$, every finite subset
$E \subset \mathbb{H}_n(\mathbb{F})$ and $\lambda \ge 1$ satisfy
$|\widetilde{\Omega}_\lambda(E)| \le C_{\mathrm{rich}} |\mathbb{F}|^{2n-1}
\max\{|E|^{1/(2n+1)}, |E| / \lambda^{2n}\}$. -/
theorem polynomial_rich_line_bound {n : ℕ} (hn : 1 ≤ n) :
    ∃ C_rich : ℝ, 0 < C_rich ∧
      ∀ {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] (E : Finset (HeisenbergN n 𝔽)) {lam : ℝ}, 1 ≤ lam →
        ((normalizedRichVectors E lam).card : ℝ) ≤
          C_rich * (Fintype.card 𝔽 : ℝ) ^ (2 * n - 1) *
            max ((E.card : ℝ) ^ (1 / (2 * (n : ℝ) + 1))) ((E.card : ℝ) / lam ^ (2 * n)) := by
  obtain ⟨C_w, hCw, hBound⟩ := weighted_affine_rich_bound hn
  refine ⟨C_w, hCw, fun {𝔽} _ _ E {lam} hlam ↦ ?_⟩
  simpa only [weightedNormalizedRichVectors_indicator, weightedEnergy_indicator hn] using
    hBound ((E : Set (HeisenbergN n 𝔽)).indicator 1) hlam

private theorem positive_proportion_from_rich_bound {n : ℕ} (hn : 1 ≤ n) (C : ℝ) :
    let C' : ℝ := max 1 C
    let c_n : ℝ := (2 * C')⁻¹ ^ (2 * n + 1)
    0 < c_n ∧ ∀ (q ℰ : ℕ) {lam : ℝ}, 1 ≤ q → 1 ≤ lam → lam ≤ (q : ℝ) →
      ((q : ℝ) ^ (2 * n)) / 2 ≤
        C * (q : ℝ) ^ (2 * n - 1) *
          max ((ℰ : ℝ) ^ (1 / (2 * (n : ℝ) + 1))) ((ℰ : ℝ) / lam ^ (2 * n)) →
      c_n * (q : ℝ) * lam ^ (2 * n) ≤ (ℰ : ℝ) := by
  intro C' c_n
  have hC'1 : 1 ≤ C' := le_max_left 1 C
  have h2C'_pos : 0 < 2 * C' := by positivity
  refine ⟨by positivity, fun q ℰ {lam} hq1 hlam1 hlamq hBound ↦ ?_⟩
  have hq_pos : 0 < (q : ℝ) := by exact_mod_cast hq1
  have hqpow_pos : 0 < (q : ℝ) ^ (2 * n - 1) := by positivity
  have hBound' : ((q : ℝ) ^ (2 * n)) / 2 ≤
      C' * (q : ℝ) ^ (2 * n - 1) *
        max ((ℰ : ℝ) ^ (1 / (2 * (n : ℝ) + 1))) ((ℰ : ℝ) / lam ^ (2 * n)) :=
    hBound.trans <| mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right 1 C) hqpow_pos.le)
      (le_trans (by positivity) (le_max_left _ _))
  have hq_split : (q : ℝ) ^ (2 * n) = (q : ℝ) ^ (2 * n - 1) * (q : ℝ) := by
    rw [← pow_succ, Nat.sub_add_cancel (by lia)]
  have hmax : (q : ℝ) / (2 * C') ≤
      max ((ℰ : ℝ) ^ (1 / (2 * (n : ℝ) + 1))) ((ℰ : ℝ) / lam ^ (2 * n)) := by
    rw [div_le_iff₀ h2C'_pos]
    refine le_of_mul_le_mul_left ?_ hqpow_pos
    nlinarith [hq_split, hBound']
  rcases le_max_iff.mp hmax with h1 | h2
  · have hpow := pow_le_pow_left₀ (by positivity) h1 (2 * n + 1)
    rw [rpow_inv_pow_2n1 (Nat.cast_nonneg ℰ), div_pow] at hpow
    have hlam_pow : lam ^ (2 * n) ≤ (q : ℝ) ^ (2 * n) :=
      pow_le_pow_left₀ (by positivity) hlamq (2 * n)
    calc
      c_n * (q : ℝ) * lam ^ (2 * n) ≤ c_n * (q : ℝ) * (q : ℝ) ^ (2 * n) := by gcongr
      _ = (q : ℝ) ^ (2 * n + 1) / (2 * C') ^ (2 * n + 1) := by
          simp only [c_n, pow_succ', inv_pow]; ring
      _ ≤ (ℰ : ℝ) := hpow
  · have hmul := (div_le_div_iff₀ h2C'_pos (by positivity : 0 < lam ^ (2 * n))).mp h2
    have hinv_le : c_n ≤ (2 * C')⁻¹ :=
      pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by linarith)) (by lia)
    calc
      c_n * (q : ℝ) * lam ^ (2 * n) ≤ (2 * C')⁻¹ * (q : ℝ) * lam ^ (2 * n) := by gcongr
      _ ≤ (ℰ : ℝ) := by rw [inv_mul_eq_div, div_mul_eq_mul_div, div_le_iff₀ h2C'_pos]; exact hmul

/-- Positive-proportion corollary: if $1 \le \lambda \le |\mathbb{F}|$ and
$|\widetilde{\Omega}_\lambda(E)| \ge \frac{1}{2} |\mathbb{F}|^{2n}$, then
$|E| \ge c_n |\mathbb{F}| \lambda^{2n}$. -/
theorem positive_proportion_directions_bound {n : ℕ} (hn : 1 ≤ n) :
    ∃ c_n : ℝ, 0 < c_n ∧
      ∀ {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] (E : Finset (HeisenbergN n 𝔽)) {lam : ℝ},
        1 ≤ lam → lam ≤ (Fintype.card 𝔽 : ℝ) →
          ((Fintype.card 𝔽 : ℝ) ^ (2 * n)) / 2 ≤ ((normalizedRichVectors E lam).card : ℝ) →
            c_n * (Fintype.card 𝔽 : ℝ) * lam ^ (2 * n) ≤ (E.card : ℝ) := by
  obtain ⟨C_rich, _, hRichBound⟩ := polynomial_rich_line_bound hn
  obtain ⟨hc_pos, hDed⟩ := positive_proportion_from_rich_bound hn C_rich
  exact ⟨_, hc_pos, fun {𝔽} _ _ E {lam} hlam1 hlamq hhalf ↦
    hDed (Fintype.card 𝔽) E.card Fintype.card_pos hlam1 hlamq
      (hhalf.trans (hRichBound E hlam1))⟩

/-- Weighted positive-proportion consequence: if $1 \le \lambda \le |\mathbb{F}|$ and
$|\widetilde{\Omega}_\lambda(\nu)| \ge \frac{1}{2} |\mathbb{F}|^{2n}$, then
$\mathcal{E}_{2n}(\nu) \ge c_n |\mathbb{F}| \lambda^{2n}$. -/
theorem weighted_positive_proportion_directions_bound {n : ℕ} (hn : 1 ≤ n) :
    ∃ c_n : ℝ, 0 < c_n ∧
      ∀ {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] (ν : HeisenbergN n 𝔽 → ℕ) {lam : ℝ},
        1 ≤ lam → lam ≤ (Fintype.card 𝔽 : ℝ) →
          ((Fintype.card 𝔽 : ℝ) ^ (2 * n)) / 2 ≤
            ((weightedNormalizedRichVectors ν lam).card : ℝ) →
            c_n * (Fintype.card 𝔽 : ℝ) * lam ^ (2 * n) ≤ (weightedEnergy n ν : ℝ) := by
  obtain ⟨C_w, _, hWeightedBound⟩ := weighted_affine_rich_bound hn
  obtain ⟨hc_pos, hDed⟩ := positive_proportion_from_rich_bound hn C_w
  exact ⟨_, hc_pos, fun {𝔽} _ _ ν {lam} hlam1 hlamq hhalf ↦
    hDed (Fintype.card 𝔽) (weightedEnergy n ν) Fintype.card_pos hlam1 hlamq
      (hhalf.trans (hWeightedBound ν hlam1))⟩

end Papers.arxiv_2608_14059
