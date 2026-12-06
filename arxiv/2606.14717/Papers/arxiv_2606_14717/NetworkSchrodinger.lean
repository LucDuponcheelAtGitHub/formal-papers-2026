module

public import PaperLib.Combinatorics.SpectralGraph.GeneralizedLaplacian
public import PaperLib.LinearAlgebra.Matrix.GroupInverse
public import PaperLib.LinearAlgebra.Matrix.MMatrix
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Symmetric M-Matrices, Discrete Schrödinger Operators, and Green Functions

Formalization of Sections 1–3 of Carmona, Encinas, Patra, and Sivakumar,
*The $M$-matrix group inverse problem for recoverable complete networks* (`arXiv:2606.14717v1`):

1. **Symmetric M-matrix characterization**: a real symmetric matrix is an M-matrix if and only if
   it is a positive-semidefinite Z-matrix (`isMMatrix_iff_isZMatrix_and_posSemidef`), and a
   singular M-matrix if and only if it is additionally singular
   (`isSingularMMatrix_iff_isZMatrix_and_posSemidef_and_det_eq_zero`).
2. **Connected weighted networks, Laplacians, and Doob potentials**: finite connected simple
   networks `Network V`, combinatorial Laplacian `Network.laplacianOp`, discrete Schrödinger
   operator `Network.schrodingerOp`, Doob potential `Network.doobPotential`, and Proposition 2.1
   (`Network.existsUnique_isWeight_schrodinger_iff`) characterizing singular positive-semidefinite
   Schrödinger operators via a unique normalized weight `ω`.
3. **Green operator, Green function, and the M-property**: orthogonal weight projection
   `Network.weightProj`, group-inverse Green operator `Network.greenOp` and Green function
   `Network.greenFn`, Remark 3.1 for unnormalized positive functions, Definition 3.2
   (`Network.HasMProperty`), Theorem 3.3 (`Network.hasMProperty_iff_forall_adj`) via the discrete
   maximum principle, and equivalence with `IsMMatrix` on the group inverse
   (`Network.hasMProperty_iff_isMMatrix_greenMatrix`).

## Main declarations

* `Papers.arxiv_2606_14717.isMMatrix_iff_isZMatrix_and_posSemidef`
* `Papers.arxiv_2606_14717.isSingularMMatrix_iff_isZMatrix_and_posSemidef_and_det_eq_zero`
* `Papers.arxiv_2606_14717.Network`
* `Papers.arxiv_2606_14717.IsPosFn`, `Papers.arxiv_2606_14717.IsWeight`
* `Papers.arxiv_2606_14717.Network.laplacianOp`, `Papers.arxiv_2606_14717.Network.schrodingerOp`
* `Papers.arxiv_2606_14717.Network.doobPotential`
* `Papers.arxiv_2606_14717.Network.existsUnique_isWeight_schrodinger_iff`
* `Papers.arxiv_2606_14717.Network.greenOp`, `Papers.arxiv_2606_14717.Network.greenFn`
* `Papers.arxiv_2606_14717.Network.HasMProperty`
* `Papers.arxiv_2606_14717.Network.hasMProperty_iff_forall_adj`
* `Papers.arxiv_2606_14717.Network.hasMProperty_iff_isMMatrix_greenMatrix`

## Source correspondence

Corresponds to `complete.tex` (`arXiv:2606.14717v1`):
* Section 1 (`sec:intro`): `isMMatrix_iff_isZMatrix_and_posSemidef`,
  `isSingularMMatrix_iff_isZMatrix_and_posSemidef_and_det_eq_zero`.
* Section 2 (`\eqref{laplaciano}`, `\eqref{potencial}`): `Network`,
  `Network.degreeFn`, `Network.laplacianOp`, `Network.schrodingerOp`, `Network.doobPotential`,
  `Network.doobPotential_eq_neg_degreeFn_add`, `Network.existsUnique_isWeight_schrodinger_iff`.
* Section 3 (`\eqref{grupo}`, Remark 3.1, Definition 3.2, Theorem 3.3): `Network.weightProj`,
  `Network.greenOp`, `Network.greenFn`, `Network.schrodingerOp_comp_greenOp`,
  `Network.greenOp_comp_schrodingerOp`, `Network.greenFn_self_pos`,
  `Network.schrodingerOp_greenFn_unnormalized`, `Network.HasMProperty`,
  `Network.hasMProperty_iff_forall_adj`, `Network.hasMProperty_iff_isMMatrix_greenMatrix`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix Topology
open Filter Finset

namespace Papers.arxiv_2606_14717

/-! ### 1. Symmetric M-matrix characterization -/

section SymmetricMMatrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A real symmetric matrix is an M-matrix if and only if it is a positive-semidefinite
Z-matrix. -/
theorem isMMatrix_iff_isZMatrix_and_posSemidef {A : Matrix ι ι ℝ} (hSymm : A.IsSymm) :
    A.IsMMatrix ↔ A.IsZMatrix ∧ A.PosSemidef := by
  have hHerm : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hSymm
  constructor
  · intro hM
    refine ⟨hM.isZMatrix, Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun x ↦ ?_⟩
    have hshift := (Matrix.isMMatrix_iff_isZMatrix_and_forall_add_smul_one.mp hM).2
    have hcont : Continuous fun t : ℝ ↦ star x ⬝ᵥ ((A + t • (1 : Matrix ι ι ℝ)) *ᵥ x) := by
      fun_prop
    have hlim : Tendsto (fun t : ℝ ↦ star x ⬝ᵥ ((A + t • (1 : Matrix ι ι ℝ)) *ᵥ x))
        (𝓝[>] (0 : ℝ)) (𝓝 (star x ⬝ᵥ (A *ᵥ x))) := by
      simpa using (hcont.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hP : (A + t • (1 : Matrix ι ι ℝ)).IsPMatrix := (hshift t ht).isPMatrix
    have hHerm_t : (A + t • (1 : Matrix ι ι ℝ)).IsHermitian := by
      rw [Matrix.isHermitian_iff_isSymm]
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij, hSymm.apply i j]
    have hPD : (A + t • (1 : Matrix ι ι ℝ)).PosDef := by
      rw [hHerm_t.posDef_iff_eigenvalues_pos]
      intro k
      set v : ι → ℝ := ⇑(hHerm_t.eigenvectorBasis k)
      have hnorm : hHerm_t.eigenvectorBasis k ≠ 0 :=
        hHerm_t.eigenvectorBasis.orthonormal.ne_zero k
      have hv_ne : v ≠ 0 := fun h0 ↦ hnorm (PiLp.ext fun i ↦ congrFun h0 i)
      have heig : (A + t • (1 : Matrix ι ι ℝ)) *ᵥ v = hHerm_t.eigenvalues k • v :=
        hHerm_t.mulVec_eigenvectorBasis k
      obtain ⟨i, hi⟩ := hP.exists_mul_mulVec_pos hv_ne
      rw [heig, Pi.smul_apply, smul_eq_mul] at hi
      have hmul : 0 < hHerm_t.eigenvalues k * v i ^ 2 := by
        have hsq : v i * (hHerm_t.eigenvalues k * v i) = hHerm_t.eigenvalues k * v i ^ 2 := by ring
        linarith
      exact pos_of_mul_pos_left hmul (sq_nonneg (v i))
    exact hPD.posSemidef.dotProduct_mulVec_nonneg x
  · rintro ⟨hZ, hPSD⟩
    rw [Matrix.isMMatrix_iff_isZMatrix_and_forall_add_smul_one]
    refine ⟨hZ, fun ε hε ↦ ?_⟩
    rw [Matrix.isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix]
    have hZε : (A + ε • (1 : Matrix ι ι ℝ)).IsZMatrix := by
      rw [Matrix.isZMatrix_iff]; intro i j hij
      simpa [hij] using hZ.offDiag_nonpos hij
    have hPDε : (A + ε • (1 : Matrix ι ι ℝ)).PosDef := by
      refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
      · rw [Matrix.isHermitian_iff_isSymm]
        ext i j; by_cases hij : i = j
        · subst hij; simp
        · simp [hij, Ne.symm hij, hSymm.apply i j]
      · rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec,
          dotProduct_smul, smul_eq_mul]
        have h1 := hPSD.dotProduct_mulVec_nonneg x
        have h2 := (Matrix.PosDef.one (R := ℝ) (n := ι)).dotProduct_mulVec_pos hx
        rw [Matrix.one_mulVec] at h2
        nlinarith
    exact ⟨hZε, Matrix.isPMatrix_of_posDef hPDε⟩

/-- A real symmetric matrix is a singular M-matrix if and only if it is a positive-semidefinite
Z-matrix with determinant zero. -/
theorem isSingularMMatrix_iff_isZMatrix_and_posSemidef_and_det_eq_zero
    {A : Matrix ι ι ℝ} (hSymm : A.IsSymm) :
    A.IsSingularMMatrix ↔ A.IsZMatrix ∧ A.PosSemidef ∧ A.det = 0 := by
  rw [Matrix.isSingularMMatrix_iff, isMMatrix_iff_isZMatrix_and_posSemidef hSymm, and_assoc]

end SymmetricMMatrix

/-! ### 2. Connected weighted networks, Laplacians, and Doob potentials -/

section NetworkDefs

/-- A finite connected weighted network `(V, E, c)` whose edge set is induced by strict positivity
of the symmetric nonnegative conductance `c : V → V → ℝ`. -/
structure Network (V : Type*) where
  /-- Underlying simple graph on `V`. -/
  graph : SimpleGraph V
  /-- Connectedness of the underlying graph. -/
  connected : graph.Connected
  /-- Edge conductance function `c : V → V → ℝ`. -/
  conductance : V → V → ℝ
  /-- Symmetry of the conductance function. -/
  conductance_symm : ∀ x y : V, conductance x y = conductance y x
  /-- Nonnegativity of the conductance function. -/
  conductance_nonneg : ∀ x y : V, 0 ≤ conductance x y
  /-- Strict positivity of conductance characterizes adjacency. -/
  conductance_pos_iff_adj : ∀ x y : V, 0 < conductance x y ↔ graph.Adj x y

/-- Diagonal conductances vanish on any `Network`. -/
@[simp, grind =]
theorem Network.conductance_self {V : Type*} (Γ : Network V) (x : V) :
    Γ.conductance x x = 0 := by
  by_contra hne
  have hpos : 0 < Γ.conductance x x := lt_of_le_of_ne (Γ.conductance_nonneg x x) (Ne.symm hne)
  exact Γ.graph.loopless.irrefl x ((Γ.conductance_pos_iff_adj x x).mp hpos)

/-- Conductance vanishes on non-adjacent vertex pairs. -/
theorem Network.conductance_eq_zero_of_not_adj {V : Type*} (Γ : Network V) {x y : V}
    (hnadj : ¬ Γ.graph.Adj x y) : Γ.conductance x y = 0 := by
  by_contra hne
  have hpos : 0 < Γ.conductance x y := lt_of_le_of_ne (Γ.conductance_nonneg x y) (Ne.symm hne)
  exact hnadj ((Γ.conductance_pos_iff_adj x y).mp hpos)

/-- Conductance is strictly positive on adjacent vertex pairs. -/
theorem Network.conductance_pos_of_adj {V : Type*} (Γ : Network V) {x y : V}
    (hadj : Γ.graph.Adj x y) : 0 < Γ.conductance x y :=
  (Γ.conductance_pos_iff_adj x y).mpr hadj

/-- Construct a `Network` directly from a symmetric nonnegative conductance function `c` with
`c x x = 0` whose support graph `fun x y ↦ 0 < c x y` is connected. -/
def Network.ofConductance {V : Type*} (c : V → V → ℝ)
    (hsymm : ∀ x y, c x y = c y x) (hnonneg : ∀ x y, 0 ≤ c x y) (hdiag : ∀ x, c x x = 0)
    (hconn : (SimpleGraph.mk (fun x y ↦ 0 < c x y)
      (symm := ⟨fun x y h ↦ by rwa [hsymm]⟩)
      (loopless := ⟨fun x h ↦ by rw [hdiag] at h; exact lt_irrefl 0 h⟩)).Connected) :
    Network V where
  graph := SimpleGraph.mk (fun x y ↦ 0 < c x y)
    (symm := ⟨fun x y h ↦ by rwa [hsymm]⟩)
    (loopless := ⟨fun x h ↦ by rw [hdiag] at h; exact lt_irrefl 0 h⟩)
  connected := hconn
  conductance := c
  conductance_symm := hsymm
  conductance_nonneg := hnonneg
  conductance_pos_iff_adj _ _ := Iff.rfl

/-- Conductance function of `Network.ofConductance`. -/
@[simp, grind =]
theorem Network.ofConductance_conductance {V : Type*} (c : V → V → ℝ)
    (hsymm : ∀ x y, c x y = c y x) (hnonneg : ∀ x y, 0 ≤ c x y) (hdiag : ∀ x, c x x = 0)
    (hconn : (SimpleGraph.mk (fun x y ↦ 0 < c x y)
      (symm := ⟨fun x y h ↦ by rwa [hsymm]⟩)
      (loopless := ⟨fun x h ↦ by rw [hdiag] at h; exact lt_irrefl 0 h⟩)).Connected) :
    (Network.ofConductance c hsymm hnonneg hdiag hconn).conductance = c := rfl

/-- A real-valued vertex function `u : V → ℝ` is positive if `0 < u x` for every `x : V`. -/
def IsPosFn {V : Type*} (u : V → ℝ) : Prop :=
  ∀ x : V, 0 < u x

/-- Definitional expansion of `IsPosFn`. -/
theorem isPosFn_def {V : Type*} (u : V → ℝ) : IsPosFn u ↔ ∀ x : V, 0 < u x := Iff.rfl

/-- `IsPosFn u` holds iff `0 < u x` for all `x`. -/
@[simp, grind =]
theorem isPosFn_iff {V : Type*} {u : V → ℝ} : IsPosFn u ↔ ∀ x : V, 0 < u x := Iff.rfl

/-- Extract strict positivity at `x` from `IsPosFn u`. -/
theorem IsPosFn.apply {V : Type*} {u : V → ℝ} (hu : IsPosFn u) (x : V) : 0 < u x := hu x

/-- Squared Euclidean norm `∑ x, u x ^ 2` on `V → ℝ`. -/
def vecNormSq {V : Type*} [Fintype V] (u : V → ℝ) : ℝ :=
  ∑ x : V, u x ^ 2

/-- Definitional expansion of `vecNormSq`. -/
theorem vecNormSq_def {V : Type*} [Fintype V] (u : V → ℝ) :
    vecNormSq u = ∑ x : V, u x ^ 2 := rfl

/-- `vecNormSq u` is nonnegative. -/
theorem vecNormSq_nonneg {V : Type*} [Fintype V] (u : V → ℝ) : 0 ≤ vecNormSq u :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `vecNormSq u` equals `u ⬝ᵥ u`. -/
theorem vecNormSq_eq_dotProduct {V : Type*} [Fintype V] (u : V → ℝ) :
    vecNormSq u = u ⬝ᵥ u := by
  simp [vecNormSq_def, dotProduct, sq]

/-- `vecNormSq u` is strictly positive whenever `u` is positive on a nonempty vertex set. -/
theorem IsPosFn.vecNormSq_pos {V : Type*} [Fintype V] [Nonempty V] {u : V → ℝ} (hu : IsPosFn u) :
    0 < vecNormSq u := by
  obtain ⟨x₀⟩ := ‹Nonempty V›
  exact Finset.sum_pos (fun x _ ↦ sq_pos_of_pos (hu x)) ⟨x₀, Finset.mem_univ x₀⟩

/-- Euclidean norm `‖u‖ = √(∑ x, u x ^ 2)` on `V → ℝ`. -/
noncomputable def vecNorm {V : Type*} [Fintype V] (u : V → ℝ) : ℝ :=
  Real.sqrt (vecNormSq u)

/-- Definitional expansion of `vecNorm`. -/
theorem vecNorm_def {V : Type*} [Fintype V] (u : V → ℝ) :
    vecNorm u = Real.sqrt (vecNormSq u) := rfl

/-- `(vecNorm u) ^ 2 = vecNormSq u`. -/
@[simp, grind =]
theorem sq_vecNorm {V : Type*} [Fintype V] (u : V → ℝ) :
    vecNorm u ^ 2 = vecNormSq u :=
  Real.sq_sqrt (vecNormSq_nonneg u)

/-- A positive function `ω : V → ℝ` is a normalized *weight* (`ω ∈ Ω(V)`) if `∑ x, ω x ^ 2 = 1`. -/
def IsWeight {V : Type*} [Fintype V] (ω : V → ℝ) : Prop :=
  IsPosFn ω ∧ vecNormSq ω = 1

/-- Definitional expansion of `IsWeight`. -/
theorem isWeight_def {V : Type*} [Fintype V] (ω : V → ℝ) :
    IsWeight ω ↔ IsPosFn ω ∧ vecNormSq ω = 1 := Iff.rfl

/-- `IsWeight ω` holds iff `ω` is positive and has Euclidean norm `1`. -/
theorem isWeight_iff_vecNorm_eq_one {V : Type*} [Fintype V] {ω : V → ℝ} :
    IsWeight ω ↔ IsPosFn ω ∧ vecNorm ω = 1 := by
  refine and_congr_right fun _ ↦ ⟨fun h ↦ by simp [vecNorm_def, h], fun h ↦ ?_⟩
  rw [← sq_vecNorm, h, one_pow]

/-- Normalizing a positive function `σ` by `‖σ‖⁻¹` produces a weight in `Ω(V)`. -/
theorem IsPosFn.isWeight_normalize {V : Type*} [Fintype V] [Nonempty V] {σ : V → ℝ}
    (hσ : IsPosFn σ) : IsWeight ((vecNorm σ)⁻¹ • σ) := by
  have hsq : 0 < vecNormSq σ := hσ.vecNormSq_pos
  have hnorm : 0 < vecNorm σ := Real.sqrt_pos.mpr hsq
  refine ⟨fun x ↦ mul_pos (inv_pos.mpr hnorm) (hσ x), ?_⟩
  simp only [vecNormSq_def, Pi.smul_apply, smul_eq_mul]
  have hsum : ∑ x : V, ((vecNorm σ)⁻¹ * σ x) ^ 2 = ((vecNorm σ) ^ 2)⁻¹ * vecNormSq σ := by
    simp_rw [mul_pow, inv_pow, ← Finset.mul_sum, vecNormSq_def]
  rw [hsum, sq_vecNorm, inv_mul_cancel₀ hsq.ne']

end NetworkDefs

section LaplacianAndSchrodinger

variable {V : Type*} [Fintype V]

/-- Weighted degree function `κ(x) = ∑ y, c(x, y)` of a network `Γ`. -/
def Network.degreeFn (Γ : Network V) (x : V) : ℝ :=
  ∑ y : V, Γ.conductance x y

/-- Definitional expansion of `Network.degreeFn`. -/
theorem Network.degreeFn_def (Γ : Network V) (x : V) :
    Γ.degreeFn x = ∑ y : V, Γ.conductance x y := rfl

/-- Degree of every vertex in a connected network on at least two vertices is positive. -/
theorem Network.degreeFn_pos (Γ : Network V) (hcard : 2 ≤ Fintype.card V) (x : V) :
    0 < Γ.degreeFn x := by
  obtain ⟨y, hy⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card V) x
  obtain ⟨w⟩ := Γ.connected x y
  cases w with
  | nil => exact absurd rfl hy
  | @cons _ z _ hadj _ =>
    exact Finset.sum_pos' (fun v _ ↦ Γ.conductance_nonneg x v)
      ⟨z, Finset.mem_univ z, Γ.conductance_pos_of_adj hadj⟩

/-- Combinatorial Laplacian endomorphism `ℒ(u)(x) = ∑ y, c(x, y) (u(x) - u(y))` on `V → ℝ`. -/
def Network.laplacianOp (Γ : Network V) : (V → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun u x := ∑ y : V, Γ.conductance x y * (u x - u y)
  map_add' u v := by
    ext x; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_; ring
  map_smul' a u := by
    ext x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_; ring

/-- Pointwise formula \eqref{laplaciano} for `Network.laplacianOp`. -/
@[simp, grind =]
theorem Network.laplacianOp_apply (Γ : Network V) (u : V → ℝ) (x : V) :
    Γ.laplacianOp u x = ∑ y : V, Γ.conductance x y * (u x - u y) := rfl

/-- Expanded formula `ℒ(u)(x) = κ(x) u(x) - ∑ y, c(x, y) u(y)` from \eqref{laplaciano}. -/
theorem Network.laplacianOp_apply_eq_degreeFn_sub (Γ : Network V) (u : V → ℝ) (x : V) :
    Γ.laplacianOp u x = Γ.degreeFn x * u x - ∑ y : V, Γ.conductance x y * u y := by
  rw [Network.laplacianOp_apply, Network.degreeFn_def, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ by ring

/-- Quadratic form identity `⟨ℒ u, v⟩ = (1 / 2) ∑_{x, y} c(x, y) (u(x) - u(y))(v(x) - v(y))`. -/
theorem Network.dotProduct_laplacianOp (Γ : Network V) (u v : V → ℝ) :
    u ⬝ᵥ Γ.laplacianOp v =
      (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, Γ.conductance x y * (u x - u y) * (v x - v y) := by
  have hdot : u ⬝ᵥ Γ.laplacianOp v =
      ∑ x : V, ∑ y : V, u x * (Γ.conductance x y * (v x - v y)) := by
    simp only [dotProduct, Network.laplacianOp_apply, Finset.mul_sum]
  rw [hdot]
  have hswap : ∑ x : V, ∑ y : V, u x * (Γ.conductance x y * (v x - v y)) =
      ∑ x : V, ∑ y : V, u y * (Γ.conductance x y * (v y - v x)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Γ.conductance_symm y x]
  have hsum : (2 : ℝ) * ∑ x : V, ∑ y : V, u x * (Γ.conductance x y * (v x - v y)) =
      ∑ x : V, ∑ y : V, Γ.conductance x y * (u x - u y) * (v x - v y) := by
    calc (2 : ℝ) * ∑ x : V, ∑ y : V, u x * (Γ.conductance x y * (v x - v y))
        = (∑ x : V, ∑ y : V, u x * (Γ.conductance x y * (v x - v y))) +
            (∑ x : V, ∑ y : V, u y * (Γ.conductance x y * (v y - v x))) := by
              rw [← hswap]; ring
      _ = ∑ x : V, ∑ y : V, Γ.conductance x y * (u x - u y) * (v x - v y) := by
            simp_rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
  linarith

/-- Self-adjointness of `Network.laplacianOp` with respect to the standard inner product. -/
theorem Network.laplacianOp_selfAdjoint (Γ : Network V) (u v : V → ℝ) :
    Γ.laplacianOp u ⬝ᵥ v = u ⬝ᵥ Γ.laplacianOp v := by
  rw [dotProduct_comm, Γ.dotProduct_laplacianOp, Γ.dotProduct_laplacianOp]
  congr 1; refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring

/-- Positive semidefiniteness of `Network.laplacianOp`. -/
theorem Network.laplacianOp_posSemidef (Γ : Network V) (u : V → ℝ) :
    0 ≤ u ⬝ᵥ Γ.laplacianOp u := by
  rw [Γ.dotProduct_laplacianOp]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦ ?_)
  have hsq : (u x - u y) * (u x - u y) = (u x - u y) ^ 2 := (sq (u x - u y)).symm
  rw [mul_assoc, hsq]
  exact mul_nonneg (Γ.conductance_nonneg x y) (sq_nonneg _)

/-- The Laplacian annihilates constant functions. -/
theorem Network.laplacianOp_const (Γ : Network V) (a : ℝ) :
    Γ.laplacianOp (fun _ ↦ a) = 0 := by
  ext x; simp

/-- `ℒ(u) = 0` on a connected network if and only if `u` is constant. -/
theorem Network.laplacianOp_eq_zero_iff_const (Γ : Network V) (u : V → ℝ) :
    Γ.laplacianOp u = 0 ↔ ∃ a : ℝ, ∀ x : V, u x = a := by
  constructor
  · intro hu
    have hq : u ⬝ᵥ Γ.laplacianOp u = 0 := by rw [hu, dotProduct_zero]
    rw [Γ.dotProduct_laplacianOp] at hq
    have hsum0 : ∑ x : V, ∑ y : V, Γ.conductance x y * (u x - u y) * (u x - u y) = 0 := by
      linarith
    have hterm_nonneg : ∀ x ∈ (Finset.univ : Finset V),
        0 ≤ ∑ y : V, Γ.conductance x y * (u x - u y) * (u x - u y) := fun x _ ↦
      Finset.sum_nonneg fun y _ ↦ by
        have hsq : (u x - u y) * (u x - u y) = (u x - u y) ^ 2 := (sq (u x - u y)).symm
        rw [mul_assoc, hsq]
        exact mul_nonneg (Γ.conductance_nonneg x y) (sq_nonneg _)
    have hrow0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hsum0
    have hadj_eq : ∀ x y : V, Γ.graph.Adj x y → u x = u y := by
      intro x y hadj
      have hinner := (Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦ by
        have hsq : (u x - u z) * (u x - u z) = (u x - u z) ^ 2 := (sq (u x - u z)).symm
        rw [mul_assoc, hsq]
        exact mul_nonneg (Γ.conductance_nonneg x z) (sq_nonneg _)).mp
        (hrow0 x (Finset.mem_univ x)) y (Finset.mem_univ y)
      have hsq : (u x - u y) ^ 2 = 0 := by
        have h1 : Γ.conductance x y * (u x - u y) ^ 2 = 0 := by linarith [sq (u x - u y)]
        exact (mul_eq_zero.mp h1).resolve_left (Γ.conductance_pos_of_adj hadj).ne'
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    obtain ⟨x₀⟩ := Γ.connected.nonempty
    refine ⟨u x₀, fun x ↦ ?_⟩
    obtain ⟨w⟩ := Γ.connected x x₀
    induction w with
    | nil => rfl
    | cons hadj _ ih => exact (hadj_eq _ _ hadj).trans ih
  · rintro ⟨a, ha⟩
    have hfun : u = fun _ ↦ a := funext ha
    rw [hfun, Γ.laplacianOp_const]

/-- Discrete Schrödinger operator `ℒ_q(u) = ℒ(u) + q * u` with potential `q : V → ℝ`. -/
def Network.schrodingerOp (Γ : Network V) (q : V → ℝ) : (V → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun u x := Γ.laplacianOp u x + q x * u x
  map_add' u v := by
    ext x; simp only [map_add, Pi.add_apply]; ring
  map_smul' a u := by
    ext x; simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- Pointwise evaluation of `Network.schrodingerOp`. -/
@[simp, grind =]
theorem Network.schrodingerOp_apply (Γ : Network V) (q u : V → ℝ) (x : V) :
    Γ.schrodingerOp q u x = Γ.laplacianOp u x + q x * u x := rfl

/-- Doob potential `q_σ(x) = -ℒ(σ)(x) / σ(x)` determined by a function `σ : V → ℝ`. -/
noncomputable def Network.doobPotential (Γ : Network V) (σ : V → ℝ) (x : V) : ℝ :=
  -(Γ.laplacianOp σ x) / σ x

/-- Definitional expansion of `Network.doobPotential`. -/
theorem Network.doobPotential_def (Γ : Network V) (σ : V → ℝ) (x : V) :
    Γ.doobPotential σ x = -(Γ.laplacianOp σ x) / σ x := rfl

/-- Identity \eqref{potencial}: `q_σ(x) = -κ(x) + σ(x)⁻¹ ∑ y, c(x, y) σ(y)`. -/
theorem Network.doobPotential_eq_neg_degreeFn_add (Γ : Network V) {σ : V → ℝ}
    (hσ : IsPosFn σ) (x : V) :
    Γ.doobPotential σ x = -Γ.degreeFn x + (σ x)⁻¹ * ∑ y : V, Γ.conductance x y * σ y := by
  rw [Network.doobPotential_def, Γ.laplacianOp_apply_eq_degreeFn_sub]
  have hx : σ x ≠ 0 := (hσ x).ne'
  field_simp [hx]
  ring

/-- Orthogonality `⟨σ, q_σ⟩ = 0` for every positive function `σ`. -/
theorem Network.dotProduct_doobPotential_eq_zero (Γ : Network V) {σ : V → ℝ} (hσ : IsPosFn σ) :
    σ ⬝ᵥ Γ.doobPotential σ = 0 := by
  simp only [dotProduct, Network.doobPotential_def]
  have hsum :
      ∑ x : V, σ x * (-(Γ.laplacianOp σ x) / σ x) = -((fun _ ↦ (1 : ℝ)) ⬝ᵥ Γ.laplacianOp σ) := by
    simp only [dotProduct, one_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hx : σ x ≠ 0 := (hσ x).ne'
    field_simp [hx]
  rw [hsum, dotProduct_comm, Γ.laplacianOp_selfAdjoint, Γ.laplacianOp_const,
    dotProduct_zero, neg_zero]

/-- Positive scalar invariance `q_{t • σ} = q_σ` for `t ≠ 0` (Remark 3.1). -/
theorem Network.doobPotential_smul (Γ : Network V) {σ : V → ℝ} {t : ℝ} (ht : t ≠ 0) :
    Γ.doobPotential (t • σ) = Γ.doobPotential σ := by
  ext x
  simp only [Network.doobPotential_def, map_smul, Pi.smul_apply, smul_eq_mul]
  have hneg : -(t * Γ.laplacianOp σ x) = t * -(Γ.laplacianOp σ x) := by ring
  rw [hneg, mul_div_mul_left _ _ ht]

/-- `q_σ = 0` for positive `σ` if and only if `σ` is constant. -/
theorem Network.doobPotential_eq_zero_iff_const (Γ : Network V) {σ : V → ℝ} (hσ : IsPosFn σ) :
    Γ.doobPotential σ = 0 ↔ ∃ a : ℝ, ∀ x : V, σ x = a := by
  rw [← Γ.laplacianOp_eq_zero_iff_const σ]
  constructor
  · intro hq
    ext x
    have hx := congrFun hq x
    simp only [Network.doobPotential_def, Pi.zero_apply, div_eq_zero_iff, neg_eq_zero] at hx
    exact hx.resolve_right (hσ x).ne'
  · intro hL; ext x; simp [Network.doobPotential_def, congrFun hL x]

/-- Ground-state factorization identity `ℒ_{q_σ}(u)(x) = ∑ y, c(x, y) σ(y) (u(x)/σ(x) - u(y)/σ(y))`
for any positive function `σ`. -/
theorem Network.schrodingerOp_doobPotential_apply_div (Γ : Network V) {σ : V → ℝ}
    (hσ : IsPosFn σ) (u : V → ℝ) (x : V) :
    Γ.schrodingerOp (Γ.doobPotential σ) u x =
      ∑ y : V, Γ.conductance x y * σ y * (u x / σ x - u y / σ y) := by
  rw [Network.schrodingerOp_apply, Γ.laplacianOp_apply_eq_degreeFn_sub,
    Γ.doobPotential_eq_neg_degreeFn_add hσ, Network.degreeFn_def]
  have hx : σ x ≠ 0 := (hσ x).ne'
  have h1 : (-∑ y : V, Γ.conductance x y + (σ x)⁻¹ * ∑ y : V, Γ.conductance x y * σ y) * u x =
      ∑ y : V, Γ.conductance x y * (σ y * (u x / σ x) - u x) := by
    calc (-∑ y : V, Γ.conductance x y + (σ x)⁻¹ * ∑ y : V, Γ.conductance x y * σ y) * u x
        = -(∑ y : V, Γ.conductance x y * u x) +
            ∑ y : V, (σ x)⁻¹ * (Γ.conductance x y * σ y) * u x := by
              rw [add_mul, neg_mul, Finset.sum_mul, mul_assoc, Finset.sum_mul, Finset.mul_sum]
              congr 1
              refine Finset.sum_congr rfl fun y _ ↦ by ring
      _ = ∑ y : V, Γ.conductance x y * (σ y * (u x / σ x) - u x) := by
              rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun y _ ↦ ?_
              field_simp [hx]
              ring
  rw [h1]
  have h2 : (∑ y : V, Γ.conductance x y) * u x - ∑ y : V, Γ.conductance x y * u y =
      ∑ y : V, Γ.conductance x y * (u x - u y) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ by ring
  rw [h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hy : σ y = 0
  · exact absurd hy (hσ y).ne'
  · field_simp [hx, hy]
    ring

/-- Ground-state quadratic form identity: for positive `σ`,
`⟨u, ℒ_{q_σ}(u)⟩ = (1 / 2) ∑_{x, y} c(x, y) σ(x) σ(y) (u(x)/σ(x) - u(y)/σ(y))^2`. -/
theorem Network.dotProduct_schrodingerOp_doobPotential (Γ : Network V) {σ : V → ℝ}
    (hσ : IsPosFn σ) (u : V → ℝ) :
    u ⬝ᵥ Γ.schrodingerOp (Γ.doobPotential σ) u =
      (1 / 2 : ℝ) * ∑ x : V, ∑ y : V,
        Γ.conductance x y * σ x * σ y * (u x / σ x - u y / σ y) ^ 2 := by
  have hdot : u ⬝ᵥ Γ.schrodingerOp (Γ.doobPotential σ) u =
      ∑ x : V, ∑ y : V, u x * (Γ.conductance x y * σ y * (u x / σ x - u y / σ y)) := by
    simp only [dotProduct, Γ.schrodingerOp_doobPotential_apply_div hσ, Finset.mul_sum]
  rw [hdot]
  have hswap : ∑ x : V, ∑ y : V, u x * (Γ.conductance x y * σ y * (u x / σ x - u y / σ y)) =
      ∑ x : V, ∑ y : V, u y * (Γ.conductance x y * σ x * (u y / σ y - u x / σ x)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Γ.conductance_symm y x]
  have hsum :
      (2 : ℝ) * ∑ x : V, ∑ y : V, u x * (Γ.conductance x y * σ y * (u x / σ x - u y / σ y)) =
        ∑ x : V, ∑ y : V, Γ.conductance x y * σ x * σ y * (u x / σ x - u y / σ y) ^ 2 := by
    calc (2 : ℝ) * ∑ x : V, ∑ y : V, u x * (Γ.conductance x y * σ y * (u x / σ x - u y / σ y))
        = (∑ x : V, ∑ y : V, u x * (Γ.conductance x y * σ y * (u x / σ x - u y / σ y))) +
            (∑ x : V, ∑ y : V, u y * (Γ.conductance x y * σ x * (u y / σ y - u x / σ x))) := by
              rw [← hswap]; ring
      _ = ∑ x : V, ∑ y : V, Γ.conductance x y * σ x * σ y * (u x / σ x - u y / σ y) ^ 2 := by
            simp_rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
            have hx : σ x ≠ 0 := (hσ x).ne'
            have hy : σ y ≠ 0 := (hσ y).ne'
            field_simp [hx, hy]
            ring
  linarith

/-- Kernel characterization in Proposition 2.1: for positive `σ`, `ℒ_{q_σ}(u) = 0` iff
`u = a • σ`. -/
theorem Network.schrodingerOp_doobPotential_eq_zero_iff (Γ : Network V) {σ : V → ℝ}
    (hσ : IsPosFn σ) (u : V → ℝ) :
    Γ.schrodingerOp (Γ.doobPotential σ) u = 0 ↔ ∃ a : ℝ, u = a • σ := by
  constructor
  · intro hu
    have hq : u ⬝ᵥ Γ.schrodingerOp (Γ.doobPotential σ) u = 0 := by rw [hu, dotProduct_zero]
    rw [Γ.dotProduct_schrodingerOp_doobPotential hσ] at hq
    have hsum0 : ∑ x : V, ∑ y : V,
        Γ.conductance x y * σ x * σ y * (u x / σ x - u y / σ y) ^ 2 = 0 := by linarith
    have hnonneg : ∀ x ∈ (Finset.univ : Finset V),
        0 ≤ ∑ y : V, Γ.conductance x y * σ x * σ y * (u x / σ x - u y / σ y) ^ 2 := fun x _ ↦
      Finset.sum_nonneg fun y _ ↦ by
        have h1 : 0 ≤ Γ.conductance x y * σ x * σ y :=
          mul_nonneg (mul_nonneg (Γ.conductance_nonneg x y) (hσ x).le) (hσ y).le
        exact mul_nonneg h1 (sq_nonneg _)
    have hrow0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0
    have hadj_eq : ∀ x y : V, Γ.graph.Adj x y → u x / σ x = u y / σ y := by
      intro x y hadj
      have hinner := (Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦ by
        have h1 : 0 ≤ Γ.conductance x z * σ x * σ z :=
          mul_nonneg (mul_nonneg (Γ.conductance_nonneg x z) (hσ x).le) (hσ z).le
        exact mul_nonneg h1 (sq_nonneg _)).mp (hrow0 x (Finset.mem_univ x)) y (Finset.mem_univ y)
      have hcpos : 0 < Γ.conductance x y * σ x * σ y :=
        mul_pos (mul_pos (Γ.conductance_pos_of_adj hadj) (hσ x)) (hσ y)
      have hsq : (u x / σ x - u y / σ y) ^ 2 = 0 :=
        (mul_eq_zero.mp hinner).resolve_left hcpos.ne'
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    obtain ⟨x₀⟩ := Γ.connected.nonempty
    refine ⟨u x₀ / σ x₀, funext fun x ↦ ?_⟩
    obtain ⟨w⟩ := Γ.connected x x₀
    have hdiv : u x / σ x = u x₀ / σ x₀ := by
      induction w with
      | nil => rfl
      | cons hadj _ ih => exact (hadj_eq _ _ hadj).trans ih
    simp only [Pi.smul_apply, smul_eq_mul]
    exact (div_eq_iff (hσ x).ne').mp hdiv
  · rintro ⟨a, rfl⟩
    ext x
    simp only [Network.schrodingerOp_doobPotential_apply_div Γ hσ, Pi.smul_apply,
      smul_eq_mul, Pi.zero_apply]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    rw [mul_div_cancel_right₀ _ (hσ x).ne', mul_div_cancel_right₀ _ (hσ y).ne', sub_self, mul_zero]

section MatrixRepresentation

variable [DecidableEq V]

/-- Matrix `𝐋_q` associated with the discrete Schrödinger operator `ℒ_q` on `Γ`. -/
def Network.schrodingerMatrix (Γ : Network V) (q : V → ℝ) : Matrix V V ℝ :=
  Matrix.of fun x y ↦ if x = y then Γ.degreeFn x + q x else -Γ.conductance x y

/-- Entry formula for `Network.schrodingerMatrix`. -/
@[simp, grind =]
theorem Network.schrodingerMatrix_apply (Γ : Network V) (q : V → ℝ) (x y : V) :
    Γ.schrodingerMatrix q x y = if x = y then Γ.degreeFn x + q x else -Γ.conductance x y := rfl

/-- `Network.schrodingerMatrix q` represents `Network.schrodingerOp q`. -/
theorem Network.schrodingerMatrix_mulVec (Γ : Network V) (q u : V → ℝ) :
    (Γ.schrodingerMatrix q) *ᵥ u = Γ.schrodingerOp q u := by
  ext x
  simp only [Matrix.mulVec, dotProduct, Network.schrodingerMatrix_apply,
    Network.schrodingerOp_apply, Γ.laplacianOp_apply_eq_degreeFn_sub]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
  have hdiag : (if x = x then Γ.degreeFn x + q x else -Γ.conductance x x) * u x =
      Γ.degreeFn x * u x + q x * u x := by simp; ring
  have hoff : ∑ y ∈ Finset.univ.erase x,
      (if x = y then Γ.degreeFn x + q x else -Γ.conductance x y) * u y =
      -∑ y : V, Γ.conductance x y * u y := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
    simp only [Γ.conductance_self, zero_mul, zero_add, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hxy : x ≠ y := (Finset.ne_of_mem_erase hy).symm
    simp [hxy]
  rw [hdiag, hoff]
  ring

/-- `Network.schrodingerMatrix q` is symmetric. -/
theorem Network.schrodingerMatrix_isSymm (Γ : Network V) (q : V → ℝ) :
    (Γ.schrodingerMatrix q).IsSymm := by
  ext x y
  by_cases hxy : x = y
  · subst hxy; simp
  · have hyx : y ≠ x := Ne.symm hxy
    simp [hxy, hyx, Γ.conductance_symm y x]

/-- `Network.schrodingerMatrix q` is a Z-matrix. -/
theorem Network.schrodingerMatrix_isZMatrix (Γ : Network V) (q : V → ℝ) :
    (Γ.schrodingerMatrix q).IsZMatrix := by
  rw [Matrix.isZMatrix_iff]; intro x y hxy
  simp [hxy, Γ.conductance_nonneg x y]

/-- `Network.schrodingerMatrix q` is a generalized Laplacian of `Γ.graph`. -/
theorem Network.schrodingerMatrix_isGeneralizedLaplacian (Γ : Network V) (q : V → ℝ) :
    Γ.graph.IsGeneralizedLaplacian (Γ.schrodingerMatrix q) := by
  rw [SimpleGraph.isGeneralizedLaplacian_iff_adj]
  refine ⟨Γ.schrodingerMatrix_isSymm q, ?_, ?_⟩
  · intro x y hxy hnadj
    simp [hxy, Γ.conductance_eq_zero_of_not_adj hnadj]
  · intro x y hadj
    have hxy : x ≠ y := Γ.graph.ne_of_adj hadj
    simp [hxy, Γ.conductance_pos_of_adj hadj]

/-- `Network.schrodingerMatrix q` is block-irreducible on any connected network `Γ`. -/
theorem Network.schrodingerMatrix_isBlockIrreducible (Γ : Network V) (q : V → ℝ) :
    (Γ.schrodingerMatrix q).IsBlockIrreducible := by
  refine ⟨Γ.connected.nonempty, ?_⟩
  rintro ⟨s, ⟨x₀, hx₀⟩, hs_ne, hzero⟩
  obtain ⟨y₀, hy₀⟩ : ∃ y : V, y ∉ s := by
    by_contra hall; push Not at hall; exact hs_ne (Finset.eq_univ_iff_forall.mpr hall)
  obtain ⟨w⟩ := Γ.connected y₀ x₀
  have hreach : ∀ {a b : V} (p : Γ.graph.Walk a b), b ∈ s → a ∈ s := by
    intro a b p
    induction p with
    | nil => exact id
    | @cons u v c hadj _ ih =>
      intro hc
      have hv : v ∈ s := ih hc
      by_contra hu
      have huv : u ≠ v := Γ.graph.ne_of_adj hadj
      have h0 : Γ.schrodingerMatrix q u v = 0 := hzero u hu v hv
      simp only [Network.schrodingerMatrix_apply, huv, ↓reduceIte, neg_eq_zero] at h0
      exact (Γ.conductance_pos_of_adj hadj).ne' h0
  exact hy₀ (hreach w hx₀)

/-- `Network.schrodingerMatrix (Γ.doobPotential σ)` is positive semidefinite for any positive
function `σ`. -/
theorem Network.schrodingerMatrix_doobPotential_posSemidef (Γ : Network V) {σ : V → ℝ}
    (hσ : IsPosFn σ) :
    (Γ.schrodingerMatrix (Γ.doobPotential σ)).PosSemidef := by
  have hHerm : (Γ.schrodingerMatrix (Γ.doobPotential σ)).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (Γ.schrodingerMatrix_isSymm _)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun u ↦ ?_
  rw [star_trivial, Γ.schrodingerMatrix_mulVec, Γ.dotProduct_schrodingerOp_doobPotential hσ]
  exact mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦
      mul_nonneg (mul_nonneg (mul_nonneg (Γ.conductance_nonneg x y) (hσ x).le) (hσ y).le)
        (sq_nonneg _))

/-- **Proposition 2.1**: for `q : V → ℝ`, the Schrödinger matrix `𝐋_q` is
singular and positive semidefinite if and only if there exists a unique normalized weight
`ω ∈ Ω(V)` such that `q = q_ω`. -/
theorem Network.existsUnique_isWeight_schrodinger_iff (Γ : Network V) (q : V → ℝ) :
    ((Γ.schrodingerMatrix q).PosSemidef ∧ (Γ.schrodingerMatrix q).det = 0) ↔
      ∃! ω : V → ℝ, IsWeight ω ∧ q = Γ.doobPotential ω := by
  have hGL : Γ.graph.IsGeneralizedLaplacian (Γ.schrodingerMatrix q) :=
    Γ.schrodingerMatrix_isGeneralizedLaplacian q
  constructor
  · rintro ⟨hPSD, hdet⟩
    let _ : Nonempty V := Γ.connected.nonempty
    set z₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos_iff.mpr Γ.connected.nonempty⟩
    have hge : 0 ≤ hGL.isHermitian.eigenvaluesInc z₀ := hPSD.eigenvaluesInc_nonneg z₀
    obtain ⟨v, hv_ne, hLv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hmem : (0 : ℝ) ∈ spectrum ℝ (Γ.schrodingerMatrix q) :=
      Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv_ne, by simpa using hLv⟩
    rw [hGL.isHermitian.spectrum_real_eq_range_eigenvalues] at hmem
    obtain ⟨w, hw⟩ := hmem
    let j := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))).symm w
    have hj : hGL.isHermitian.eigenvaluesInc j.rev = 0 := by
      simpa [Matrix.IsHermitian.eigenvalues, j] using hw
    have hle : hGL.isHermitian.eigenvaluesInc z₀ ≤ 0 := by
      rw [← hj]
      exact hGL.isHermitian.eigenvaluesInc_mono (Fin.zero_le _)
    have hlam0 : hGL.isHermitian.eigenvaluesInc z₀ = 0 := le_antisymm hle hge
    obtain ⟨ω, hω_pos, hω_norm, hLω⟩ :=
      Γ.connected.exists_unit_pos_eigenvector_eigenvaluesInc_zero hGL
    rw [hlam0, zero_smul] at hLω
    have hω_weight : IsWeight ω := ⟨hω_pos, (vecNormSq_eq_dotProduct ω).trans hω_norm⟩
    have hq_eq : q = Γ.doobPotential ω := by
      ext x
      have hx := congrFun (Γ.schrodingerMatrix_mulVec q ω ▸ hLω) x
      simp only [Network.schrodingerOp_apply, Pi.zero_apply] at hx
      rw [Network.doobPotential_def]
      have hωx : ω x ≠ 0 := (hω_pos x).ne'
      field_simp [hωx]
      linarith
    refine ⟨ω, ⟨hω_weight, hq_eq⟩, ?_⟩
    rintro ω' ⟨hω', hq'⟩
    have hLω' : Γ.schrodingerOp (Γ.doobPotential ω) ω' = 0 := by
      rw [← hq_eq, hq']
      exact (Γ.schrodingerOp_doobPotential_eq_zero_iff hω'.1 ω').mpr ⟨1, by simp⟩
    obtain ⟨a, rfl⟩ := (Γ.schrodingerOp_doobPotential_eq_zero_iff hω_pos ω').mp hLω'
    obtain ⟨x₀⟩ := Γ.connected.nonempty
    have ha_pos : 0 < a := pos_of_mul_pos_left (hω'.1 x₀) (hω_pos x₀).le
    have ha_sq : a ^ 2 = 1 := by
      have h1 := hω'.2
      simp only [vecNormSq_def, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum] at h1
      rw [← vecNormSq_def, hω_weight.2, mul_one] at h1
      exact h1
    have ha_one : a = 1 := by nlinarith
    simp [ha_one]
  · rintro ⟨ω, ⟨hω, rfl⟩, _⟩
    have hPSD := Γ.schrodingerMatrix_doobPotential_posSemidef hω.1
    have hker : Γ.schrodingerMatrix (Γ.doobPotential ω) *ᵥ ω = 0 := by
      rw [Γ.schrodingerMatrix_mulVec]
      exact (Γ.schrodingerOp_doobPotential_eq_zero_iff hω.1 ω).mpr ⟨1, by simp⟩
    obtain ⟨x₀⟩ := Γ.connected.nonempty
    have hdet : (Γ.schrodingerMatrix (Γ.doobPotential ω)).det = 0 :=
      Matrix.exists_mulVec_eq_zero_iff.mp ⟨ω, Function.ne_iff.mpr ⟨x₀, (hω.1 x₀).ne'⟩, hker⟩
    exact ⟨hPSD, hdet⟩

/-- Singular M-matrix reformulation of Proposition 2.1. -/
theorem Network.isSingularMMatrix_schrodinger_iff (Γ : Network V) (q : V → ℝ) :
    (Γ.schrodingerMatrix q).IsSingularMMatrix ↔
      ∃! ω : V → ℝ, IsWeight ω ∧ q = Γ.doobPotential ω := by
  rw [isSingularMMatrix_iff_isZMatrix_and_posSemidef_and_det_eq_zero (Γ.schrodingerMatrix_isSymm q),
    ← Γ.existsUnique_isWeight_schrodinger_iff q]
  exact ⟨fun ⟨_, hPSD, hdet⟩ ↦ ⟨hPSD, hdet⟩,
    fun ⟨hPSD, hdet⟩ ↦ ⟨Γ.schrodingerMatrix_isZMatrix q, hPSD, hdet⟩⟩

end MatrixRepresentation

end LaplacianAndSchrodinger

/-! ### 3. Green operator, Green function, and the M-property -/

section GreenOperator

/-- Orthogonal projection `𝒫_ω(f) = ⟨f, ω⟩ • ω` onto `span{ω}`. -/
def Network.weightProj {V : Type*} [Fintype V] (ω : V → ℝ) : (V → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun f := (f ⬝ᵥ ω) • ω
  map_add' f g := by rw [add_dotProduct, add_smul]
  map_smul' a f := by rw [smul_dotProduct, smul_eq_mul, RingHom.id_apply, smul_smul]

/-- Pointwise evaluation of `Network.weightProj`. -/
@[simp, grind =]
theorem Network.weightProj_apply {V : Type*} [Fintype V] (ω f : V → ℝ) (x : V) :
    Network.weightProj ω f x = (f ⬝ᵥ ω) * ω x := rfl

/-- Group-inverse matrix `𝐆_ω = (𝐋_{q_ω})^\#` associated with the Green operator on `Γ`. -/
noncomputable def Network.greenMatrix {V : Type*} [Fintype V]
    (Γ : Network V) (ω : V → ℝ) : Matrix V V ℝ := by
  classical
  exact drazinInverse (Γ.schrodingerMatrix (Γ.doobPotential ω))

/-- Definitional expansion of `Network.greenMatrix`. -/
theorem Network.greenMatrix_def {V : Type*} [Fintype V]
    (Γ : Network V) (ω : V → ℝ) :
    Γ.greenMatrix ω = by
      classical
      exact drazinInverse (Γ.schrodingerMatrix (Γ.doobPotential ω)) := rfl

/-- Green operator `𝒢_ω : (V → ℝ) →ₗ[ℝ] (V → ℝ)` with respect to `ω`. -/
noncomputable def Network.greenOp {V : Type*} [Fintype V]
    (Γ : Network V) (ω : V → ℝ) : (V → ℝ) →ₗ[ℝ] (V → ℝ) :=
  (Γ.greenMatrix ω).mulVecLin

/-- Definitional expansion of `Network.greenOp`. -/
theorem Network.greenOp_def {V : Type*} [Fintype V]
    (Γ : Network V) (ω : V → ℝ) :
    Γ.greenOp ω = (Γ.greenMatrix ω).mulVecLin := rfl

/-- Green function `G_ω(x, y) = ⟨𝒢_ω(ε_y), ε_x⟩` with respect to `ω`. -/
noncomputable def Network.greenFn {V : Type*} [Fintype V]
    (Γ : Network V) (ω : V → ℝ) (x y : V) : ℝ :=
  Γ.greenMatrix ω x y

/-- Definitional expansion of `Network.greenFn`. -/
theorem Network.greenFn_def {V : Type*} [Fintype V]
    (Γ : Network V) (ω : V → ℝ) (x y : V) :
    Γ.greenFn ω x y = Γ.greenMatrix ω x y := rfl

/-- `G_ω(x, y) = ⟨𝒢_ω(ε_y), ε_x⟩`. -/
theorem Network.greenFn_eq_dotProduct_dirac {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : Network V) (ω : V → ℝ) (x y : V) :
    Γ.greenFn ω x y = Γ.greenOp ω (Pi.single y 1) ⬝ᵥ Pi.single x 1 := by
  rw [Network.greenFn_def, Network.greenOp_def, Matrix.mulVecLin_apply,
    Matrix.mulVec_single_one, dotProduct_single_one]
  rfl

/-- `Network.greenMatrix ω` is symmetric. -/
theorem Network.greenMatrix_isSymm {V : Type*} [Fintype V]
    (Γ : Network V) (ω : V → ℝ) :
    (Γ.greenMatrix ω).IsSymm := by
  classical
  have hHerm : (Γ.schrodingerMatrix (Γ.doobPotential ω)).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (Γ.schrodingerMatrix_isSymm _)
  rw [Network.greenMatrix_def]
  exact Matrix.isHermitian_iff_isSymm.mp hHerm.isHermitian_drazinInverse

/-- `Network.greenMatrix ω` is positive semidefinite for any positive function `ω`. -/
theorem Network.greenMatrix_posSemidef {V : Type*} [Fintype V]
    (Γ : Network V) {ω : V → ℝ} (hω : IsPosFn ω) :
    (Γ.greenMatrix ω).PosSemidef := by
  classical
  rw [Network.greenMatrix_def]
  exact (Γ.schrodingerMatrix_doobPotential_posSemidef hω).posSemidef_drazinInverse

/-- `Network.greenMatrix ω` annihilates `ω`. -/
theorem Network.greenMatrix_mulVec_weight {V : Type*} [Fintype V]
    (Γ : Network V) {ω : V → ℝ} (hω : IsPosFn ω) :
    Γ.greenMatrix ω *ᵥ ω = 0 := by
  classical
  let L := Γ.schrodingerMatrix (Γ.doobPotential ω)
  have hHerm : L.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr (Γ.schrodingerMatrix_isSymm _)
  have hGrp := hHerm.isGroupInvertible
  have hLω : L *ᵥ ω = 0 := by
    rw [Γ.schrodingerMatrix_mulVec]
    exact (Γ.schrodingerOp_doobPotential_eq_zero_iff hω ω).mpr ⟨1, by simp⟩
  have hGω : drazinInverse L *ᵥ ω =
      (drazinInverse L * drazinInverse L) *ᵥ (L *ᵥ ω) := by
    have h1 := (Matrix.IsGroupInvertible.isReflexiveInverse_drazinInverse hGrp).2
    have hcomm := (Matrix.isDrazinInverseOf_one_iff_mul_and_comm.mp
      (Matrix.IsGroupInvertible.isDrazinInverseOf_drazinInverse hGrp)).2.2
    calc drazinInverse L *ᵥ ω
        = (drazinInverse L * L * drazinInverse L) *ᵥ ω := by rw [h1]
      _ = (drazinInverse L * (L * drazinInverse L)) *ᵥ ω := by rw [Matrix.mul_assoc]
      _ = (drazinInverse L * (drazinInverse L * L)) *ᵥ ω := by rw [hcomm]
      _ = ((drazinInverse L * drazinInverse L) * L) *ᵥ ω := by rw [Matrix.mul_assoc]
      _ = (drazinInverse L * drazinInverse L) *ᵥ (L *ᵥ ω) := by rw [Matrix.mulVec_mulVec]
  rw [Network.greenMatrix_def]
  change drazinInverse L *ᵥ ω = 0
  rw [hGω, hLω, Matrix.mulVec_zero]

/-- Range characterization of `𝐋_{q_ω}`: `u ∈ Set.range 𝐋_{q_ω}.mulVec` iff `u ⬝ᵥ ω = 0`. -/
theorem Network.mem_range_schrodingerMatrix_iff_dotProduct_eq_zero {V : Type*} [Fintype V]
    [DecidableEq V] (Γ : Network V) {ω : V → ℝ} (hω : IsPosFn ω) (u : V → ℝ) :
    u ∈ Set.range (Γ.schrodingerMatrix (Γ.doobPotential ω)).mulVec ↔ u ⬝ᵥ ω = 0 := by
  let L := Γ.schrodingerMatrix (Γ.doobPotential ω)
  have hZ : L.IsZMatrix := Γ.schrodingerMatrix_isZMatrix _
  have hIrr : L.IsBlockIrreducible := Γ.schrodingerMatrix_isBlockIrreducible _
  have hLω : L *ᵥ ω = 0 := by
    rw [Γ.schrodingerMatrix_mulVec]
    exact (Γ.schrodingerOp_doobPotential_eq_zero_iff hω ω).mpr ⟨1, by simp⟩
  let φ : (V → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ v ⬝ᵥ ω
      map_add' := fun v₁ v₂ ↦ add_dotProduct v₁ v₂ ω
      map_smul' := fun a v ↦ by simp [smul_dotProduct] }
  have hle : LinearMap.range L.mulVecLin ≤ LinearMap.ker φ := by
    rintro _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker]
    change (L *ᵥ v) ⬝ᵥ ω = 0
    rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec,
      (Γ.schrodingerMatrix_isSymm _).eq, hLω, dotProduct_zero]
  have hsurj : Function.Surjective φ := by
    intro r
    have _ : Nonempty V := Γ.connected.nonempty
    have hnorm_ne : ω ⬝ᵥ ω ≠ 0 := by
      rw [← vecNormSq_eq_dotProduct]
      exact hω.vecNormSq_pos.ne'
    refine ⟨(r / (ω ⬝ᵥ ω)) • ω, ?_⟩
    change ((r / (ω ⬝ᵥ ω)) • ω) ⬝ᵥ ω = r
    rw [smul_dotProduct, smul_eq_mul, div_mul_cancel₀ _ hnorm_ne]
  have hfin_ker : Module.finrank ℝ (LinearMap.ker φ) + 1 = Fintype.card V := by
    have h1 := LinearMap.finrank_range_add_finrank_ker φ
    have hrange : LinearMap.range φ = ⊤ := LinearMap.range_eq_top.mpr hsurj
    rw [hrange, finrank_top, Module.finrank_self, Module.finrank_pi, add_comm] at h1
    exact h1
  have hfin_rng : Module.finrank ℝ (LinearMap.range L.mulVecLin) = Fintype.card V - 1 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker L.mulVecLin
    have hker := hZ.finrank_ker_mulVecLin_of_isBlockIrreducible_of_mulVec_eq_zero hIrr hω hLω
    rw [Module.finrank_pi, hker] at h1
    omega
  have heq : LinearMap.range L.mulVecLin = LinearMap.ker φ :=
    Submodule.eq_of_le_of_finrank_eq hle (by omega)
  have hmem : u ∈ LinearMap.range L.mulVecLin ↔ u ∈ LinearMap.ker φ := by rw [heq]
  exact hmem

/-- Identity \eqref{grupo}: `ℒ_{q_ω} ∘ 𝒢_ω = id - 𝒫_ω` for any normalized weight `ω ∈ Ω(V)`. -/
theorem Network.schrodingerOp_comp_greenOp {V : Type*} [Fintype V]
    (Γ : Network V) {ω : V → ℝ} (hω : IsWeight ω) (f : V → ℝ) :
    Γ.schrodingerOp (Γ.doobPotential ω) (Γ.greenOp ω f) = f - Network.weightProj ω f := by
  classical
  let L := Γ.schrodingerMatrix (Γ.doobPotential ω)
  have hHerm : L.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr (Γ.schrodingerMatrix_isSymm _)
  have horth : (f - Network.weightProj ω f) ⬝ᵥ ω = 0 := by
    rw [sub_dotProduct]
    change f ⬝ᵥ ω - ((f ⬝ᵥ ω) • ω) ⬝ᵥ ω = 0
    rw [smul_dotProduct, smul_eq_mul, ← vecNormSq_eq_dotProduct, hω.2, mul_one, sub_self]
  have hmem : f - Network.weightProj ω f ∈ Set.range L.mulVec :=
    (Γ.mem_range_schrodingerMatrix_iff_dotProduct_eq_zero hω.1 _).mpr horth
  have h1 := hHerm.mulVec_drazinInverse_mulVec_of_mem_range hmem
  have hproj_ker : drazinInverse L *ᵥ Network.weightProj ω f = 0 := by
    change drazinInverse L *ᵥ ((f ⬝ᵥ ω) • ω) = 0
    rw [Matrix.mulVec_smul, ← Γ.greenMatrix_def, Γ.greenMatrix_mulVec_weight hω.1, smul_zero]
  rw [Matrix.mulVec_sub, hproj_ker, sub_zero] at h1
  rw [← Γ.schrodingerMatrix_mulVec, Network.greenOp_def, Matrix.mulVecLin_apply, Γ.greenMatrix_def]
  exact h1

/-- Identity \eqref{grupo}: `𝒢_ω ∘ ℒ_{q_ω} = id - 𝒫_ω` for any normalized weight `ω ∈ Ω(V)`. -/
theorem Network.greenOp_comp_schrodingerOp {V : Type*} [Fintype V]
    (Γ : Network V) {ω : V → ℝ} (hω : IsWeight ω) (f : V → ℝ) :
    Γ.greenOp ω (Γ.schrodingerOp (Γ.doobPotential ω) f) = f - Network.weightProj ω f := by
  classical
  let L := Γ.schrodingerMatrix (Γ.doobPotential ω)
  have hHerm : L.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr (Γ.schrodingerMatrix_isSymm _)
  have hcomm := (Matrix.isDrazinInverseOf_one_iff_mul_and_comm.mp
    (Matrix.IsGroupInvertible.isDrazinInverseOf_drazinInverse hHerm.isGroupInvertible)).2.2
  have h1 := Γ.schrodingerOp_comp_greenOp hω f
  rw [← Γ.schrodingerMatrix_mulVec, Network.greenOp_def, Matrix.mulVecLin_apply,
    Γ.greenMatrix_def, Matrix.mulVec_mulVec] at h1
  rw [Network.greenOp_def, Matrix.mulVecLin_apply, Γ.greenMatrix_def,
    ← Γ.schrodingerMatrix_mulVec, Matrix.mulVec_mulVec, ← hcomm]
  exact h1

/-- `𝒢_ω(u) = 0` if and only if `u = a • ω`. -/
theorem Network.greenOp_eq_zero_iff {V : Type*} [Fintype V]
    (Γ : Network V) {ω : V → ℝ} (hω : IsWeight ω) (u : V → ℝ) :
    Γ.greenOp ω u = 0 ↔ ∃ a : ℝ, u = a • ω := by
  constructor
  · intro hu
    have h1 := Γ.schrodingerOp_comp_greenOp hω u
    rw [hu, map_zero] at h1
    refine ⟨u ⬝ᵥ ω, ?_⟩
    exact sub_eq_zero.mp h1.symm
  · rintro ⟨a, rfl⟩
    rw [Network.greenOp_def, Matrix.mulVecLin_apply, Matrix.mulVec_smul,
      Γ.greenMatrix_mulVec_weight hω.1, smul_zero]

/-- Unique solvability of the Poisson equation `ℒ_{q_ω}(u) = f` on `ω⊥`. -/
theorem Network.existsUnique_poisson_sol_of_orth {V : Type*} [Fintype V]
    (Γ : Network V) {ω : V → ℝ} (hω : IsWeight ω) {f : V → ℝ} (hf : f ⬝ᵥ ω = 0) :
    ∃! u : V → ℝ, u ⬝ᵥ ω = 0 ∧ Γ.schrodingerOp (Γ.doobPotential ω) u = f := by
  refine ⟨Γ.greenOp ω f, ⟨?_, ?_⟩, ?_⟩
  · rw [Network.greenOp_def, Matrix.mulVecLin_apply, ← Matrix.vecMul_transpose,
      ← Matrix.dotProduct_mulVec, (Γ.greenMatrix_isSymm ω).eq,
      Γ.greenMatrix_mulVec_weight hω.1, dotProduct_zero]
  · have h1 := Γ.schrodingerOp_comp_greenOp hω f
    have hp : Network.weightProj ω f = 0 := by ext x; simp [hf]
    rwa [hp, sub_zero] at h1
  · rintro u ⟨hu_orth, hu_eq⟩
    have h1 := Γ.greenOp_comp_schrodingerOp hω u
    have hp : Network.weightProj ω u = 0 := by ext x; simp [hu_orth]
    rw [hu_eq, hp, sub_zero] at h1
    exact h1.symm

/-- Column equation `ℒ_{q_ω}(G_ω(·, y)) = ε_y - ω(y) ω`. -/
theorem Network.schrodingerOp_greenFn_col {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : Network V) {ω : V → ℝ} (hω : IsWeight ω) (y : V) :
    Γ.schrodingerOp (Γ.doobPotential ω) (fun x ↦ Γ.greenFn ω x y) =
      Pi.single y 1 - ω y • ω := by
  have hcol : (fun x ↦ Γ.greenFn ω x y) = Γ.greenOp ω (Pi.single y 1) := by
    ext x
    rw [Network.greenFn_def, Network.greenOp_def, Matrix.mulVecLin_apply,
      Matrix.mulVec_single_one]
    rfl
  rw [hcol, Γ.schrodingerOp_comp_greenOp hω]
  ext x
  simp [Network.weightProj_apply, single_dotProduct, mul_comm]

/-- Diagonal positivity `0 < G_ω(x, x)` on any network with at least two vertices. -/
theorem Network.greenFn_self_pos {V : Type*} [Fintype V]
    (Γ : Network V) {ω : V → ℝ} (hω : IsWeight ω) (hcard : 2 ≤ Fintype.card V) (x : V) :
    0 < Γ.greenFn ω x x := by
  classical
  let L := Γ.schrodingerMatrix (Γ.doobPotential ω)
  let b : V → ℝ := Pi.single x 1 - ω x • ω
  have horth : b ⬝ᵥ ω = 0 := by
    simp only [b, sub_dotProduct, single_dotProduct, one_mul, smul_dotProduct, smul_eq_mul,
      ← vecNormSq_eq_dotProduct, hω.2, mul_one, sub_self]
  have hmem : b ∈ Set.range L.mulVec :=
    (Γ.mem_range_schrodingerMatrix_iff_dotProduct_eq_zero hω.1 b).mpr horth
  obtain ⟨y, hy⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card V) x
  have hbne : b ≠ 0 := by
    intro h0
    have hyval := congrFun h0 y
    simp only [b, Pi.sub_apply, Pi.single_eq_of_ne hy, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply, zero_sub, neg_eq_zero, mul_eq_zero] at hyval
    rcases hyval with h1 | h2
    · exact (hω.1 x).ne' h1
    · exact (hω.1 y).ne' h2
  have hGω : drazinInverse L *ᵥ ω = 0 := by
    simpa [L, Network.greenMatrix_def] using Γ.greenMatrix_mulVec_weight hω.1
  have hGb : drazinInverse L *ᵥ b = drazinInverse L *ᵥ Pi.single x 1 := by
    simp only [b, Matrix.mulVec_sub, Matrix.mulVec_smul, hGω, smul_zero, sub_zero]
  have hPSD := Γ.schrodingerMatrix_doobPotential_posSemidef hω.1
  have hpos := hPSD.dotProduct_drazinInverse_mulVec_pos_of_mem_range hmem hbne
  rw [hGb] at hpos
  have hdot : b ⬝ᵥ (drazinInverse L *ᵥ Pi.single x 1) = Γ.greenFn ω x x := by
    simp only [b, sub_dotProduct, single_dotProduct, one_mul, smul_dotProduct, smul_eq_mul]
    have horth2 : ω ⬝ᵥ (drazinInverse L *ᵥ Pi.single x 1) = 0 := by
      have hsymm : (drazinInverse L)ᵀ = drazinInverse L := by
        simpa [L, Network.greenMatrix_def] using (Γ.greenMatrix_isSymm ω).eq
      calc ω ⬝ᵥ (drazinInverse L *ᵥ Pi.single x 1)
          = (ω ᵥ* drazinInverse L) ⬝ᵥ Pi.single x 1 := by rw [Matrix.dotProduct_mulVec]
        _ = (ω ᵥ* (drazinInverse L)ᵀ) ⬝ᵥ Pi.single x 1 := by rw [hsymm]
        _ = ((drazinInverse L) *ᵥ ω) ⬝ᵥ Pi.single x 1 := by rw [Matrix.vecMul_transpose]
        _ = 0 := by rw [hGω, zero_dotProduct]
    rw [horth2, mul_zero, sub_zero, Network.greenFn_def, Network.greenMatrix_def,
      Matrix.mulVec_single_one]
    simp [L]
  rwa [hdot] at hpos

/-- **Remark 3.1**: for any unnormalized positive function `σ`, normalizing `ω = ‖σ‖⁻¹ • σ` gives
`ℒ_{q_σ}(G_ω(·, y)) = ε_y - ‖σ‖⁻² σ(y) σ`. -/
theorem Network.schrodingerOp_greenFn_unnormalized {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : Network V) {σ : V → ℝ} (hσ : IsPosFn σ) (y : V) :
    let ω := (vecNorm σ)⁻¹ • σ
    Γ.schrodingerOp (Γ.doobPotential σ) (fun x ↦ Γ.greenFn ω x y) =
      Pi.single y 1 - ((vecNormSq σ)⁻¹ * σ y) • σ := by
  intro ω
  have _ : Nonempty V := Γ.connected.nonempty
  have hω : IsWeight ω := hσ.isWeight_normalize
  have hsq : 0 < vecNormSq σ := hσ.vecNormSq_pos
  have hnorm : vecNorm σ ≠ 0 := (Real.sqrt_pos.mpr hsq).ne'
  have hpot : Γ.doobPotential σ = Γ.doobPotential ω :=
    (Γ.doobPotential_smul (inv_ne_zero hnorm)).symm
  rw [hpot, Γ.schrodingerOp_greenFn_col hω y]
  ext x
  simp only [ω, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hinv : (vecNorm σ)⁻¹ * (vecNorm σ)⁻¹ = (vecNormSq σ)⁻¹ := by
    rw [← sq, inv_pow, sq_vecNorm]
  have hterm : (vecNorm σ)⁻¹ * σ y * ((vecNorm σ)⁻¹ * σ x) = (vecNormSq σ)⁻¹ * σ y * σ x := by
    calc (vecNorm σ)⁻¹ * σ y * ((vecNorm σ)⁻¹ * σ x)
        = ((vecNorm σ)⁻¹ * (vecNorm σ)⁻¹) * σ y * σ x := by ring
      _ = (vecNormSq σ)⁻¹ * σ y * σ x := by rw [hinv]
  rw [hterm]

/-- **Definition 3.2**: `Γ` has the *M-property* with respect to `ω` if `G_ω(x, y) ≤ 0` for all
distinct vertices `x ≠ y`. -/
def Network.HasMProperty {V : Type*} [Fintype V]
    (Γ : Network V) (ω : V → ℝ) : Prop :=
  ∀ x y : V, x ≠ y → Γ.greenFn ω x y ≤ 0

/-- Definitional expansion of `Network.HasMProperty`. -/
theorem Network.hasMProperty_def {V : Type*} [Fintype V]
    (Γ : Network V) (ω : V → ℝ) :
    Γ.HasMProperty ω ↔ ∀ x y : V, x ≠ y → Γ.greenFn ω x y ≤ 0 := Iff.rfl

/-- **Theorem 3.3**: `Γ` has the M-property with respect to a weight `ω ∈ Ω(V)` if and only if
`G_ω(x, y) ≤ 0` for all adjacent pairs `x ~ y`. -/
theorem Network.hasMProperty_iff_forall_adj {V : Type*} [Fintype V]
    (Γ : Network V) {ω : V → ℝ} (hω : IsWeight ω) :
    Γ.HasMProperty ω ↔ ∀ x y : V, Γ.graph.Adj x y → Γ.greenFn ω x y ≤ 0 := by
  classical
  constructor
  · intro hM x y hadj
    exact hM x y (Γ.graph.ne_of_adj hadj)
  · intro hadj x y hxy
    let S := {z : V // z ≠ y}
    have hS : Nonempty S := ⟨⟨x, hxy⟩⟩
    let v : V → ℝ := fun z ↦ Γ.greenFn ω z y / ω z
    obtain ⟨z₀, _, hz₀_max⟩ :=
      Finset.exists_max_image (Finset.univ : Finset S) (fun s : S ↦ v s.1) Finset.univ_nonempty
    have hv_le_max : ∀ z : V, z ≠ y → v z ≤ v z₀.1 := fun z hz ↦
      hz₀_max ⟨z, hz⟩ (Finset.mem_univ _)
    have hz₀_le_zero : v z₀.1 ≤ 0 := by
      by_contra hgt
      push Not at hgt
      have heq := congrFun (Γ.schrodingerOp_greenFn_col hω y) z₀.1
      rw [Γ.schrodingerOp_doobPotential_apply_div hω.1] at heq
      simp only [Pi.sub_apply, Pi.single_eq_of_ne z₀.2, Pi.smul_apply, smul_eq_mul, zero_sub] at heq
      have hneg : ∑ z : V, Γ.conductance z₀.1 z * ω z * (v z₀.1 - v z) < 0 := by
        rw [heq]
        exact neg_lt_zero.mpr (mul_pos (hω.1 y) (hω.1 z₀.1))
      have hadj_z₀_y : Γ.graph.Adj z₀.1 y := by
        by_contra hnadj
        have hnonneg : 0 ≤ ∑ z : V, Γ.conductance z₀.1 z * ω z * (v z₀.1 - v z) := by
          refine Finset.sum_nonneg fun z _ ↦ ?_
          by_cases hzy : z = y
          · subst hzy
            rw [Γ.conductance_eq_zero_of_not_adj hnadj, zero_mul, zero_mul]
          · exact mul_nonneg (mul_nonneg (Γ.conductance_nonneg z₀.1 z) (hω.1 z).le)
              (sub_nonneg.mpr (hv_le_max z hzy))
        linarith
      have hG_le : Γ.greenFn ω z₀.1 y ≤ 0 := hadj z₀.1 y hadj_z₀_y
      have hv_le : v z₀.1 ≤ 0 := div_nonpos_of_nonpos_of_nonneg hG_le (hω.1 z₀.1).le
      linarith
    have hvx : v x ≤ 0 := (hv_le_max x hxy).trans hz₀_le_zero
    have hGx : Γ.greenFn ω x y = v x * ω x := (div_mul_cancel₀ _ (hω.1 x).ne').symm
    rw [hGx]
    exact mul_nonpos_of_nonpos_of_nonneg hvx (hω.1 x).le

/-- Matrix characterization of Section 3: `Γ` has the M-property with respect to `ω ∈ Ω(V)` if
and only if the group inverse `𝐆_ω = (𝐋_{q_ω})^\#` is an M-matrix. -/
theorem Network.hasMProperty_iff_isMMatrix_greenMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : Network V) {ω : V → ℝ} (hω : IsWeight ω) :
    Γ.HasMProperty ω ↔ (Γ.greenMatrix ω).IsMMatrix := by
  rw [isMMatrix_iff_isZMatrix_and_posSemidef (Γ.greenMatrix_isSymm ω), Matrix.isZMatrix_def,
    Network.hasMProperty_def]
  exact ⟨fun hM ↦ ⟨hM, Γ.greenMatrix_posSemidef hω.1⟩, fun ⟨hZ, _⟩ ↦ hZ⟩

end GreenOperator

end Papers.arxiv_2606_14717
