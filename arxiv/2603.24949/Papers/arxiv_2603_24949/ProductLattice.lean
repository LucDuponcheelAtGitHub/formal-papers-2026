module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Sinclair, "An operator-theory
   construction on geometric lattices", arXiv:2603.24949 (v2), https://arxiv.org/abs/2603.24949.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_24949.DiamondProduct
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Support

import Mathlib.MeasureTheory.Group.IntegralConvolution
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Order.Cover
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Products of Geometric Lattices, Shuffle Formula, and Convolution of Vacuum Measures

This module formalizes Section 6 ("Products of Lattices") of Thomas Sinclair,
"An operator-theory construction on geometric lattices" (`arXiv:2603.24949v2`) in Lean with
standard axioms:

1. **Product of geometric lattices**: characterization of atoms in $L' \times L''$, preservation of
   atomisticity (`IsAtomistic`) and upper modularity (`IsUpperModularLattice`), and rank
   additivity `rk (x', x'') = rk x' + rk x''` and `latticeRank (L' × L'')`.
2. **Tensor product identification and Kronecker sum**: unitary linear isometry equivalence
   `prodTensorIso L' L'' : EuclideanSpace ℝ (L' × L'') ≃ₗᵢ[ℝ] EuclideanSpace ℝ L' ⊗[ℝ] ...`,
   Kronecker factorization of creation operators and atom Hamiltonians, and the Kronecker sum
   decomposition $H_{L' \times L''} = H_{L'} \otimes I + I \otimes H_{L''}$.
3. **Shuffle formula**: commutativity of $H_{L'} \otimes I$ and $I \otimes H_{L''}$, general
   binomial moment expansion for $\langle e_x, H_{L' \times L''}^n e_y \rangle$, and collapse of
   the sum at $d = (\mathrm{rk}(y') - \mathrm{rk}(x')) + (\mathrm{rk}(y'') - \mathrm{rk}(x''))$
   for $x \le y$.
4. **Vacuum spectral measure and convolution**: construction of `vacuumSpectralMeasure` and
   `latticeVacuumMeasure` as compactly supported Borel probability measures on $\mathbb{R}$
   realizing all moments $\int t^k \, d\mu(t) = \langle e_\bot, T^k e_\bot \rangle$, polynomial
   uniqueness via Weierstrass approximation (`eq_vacuumSpectralMeasure_of_moments`), the
   convolution theorem $\mu_{L' \times L''} = \mu_{L'} \ast \mu_{L''}$, and explicit evaluation on
   the rank-$1$ Boolean lattice `Bool` and its square `Bool × Bool`.

## Main declarations

- `isAtom_prod_iff`, `sum_atomsFinset_prod`, `instIsAtomisticProd`,
  `instIsUpperModularLatticeProd`, `rk_prod`, `latticeRank_prod`
- `prodTensorIso`, `prodTensorIso_basisVec`, `prodTensorIso_symm_tmul_basisVec`,
  `conj_creationOp_fst`, `conj_creationOp_snd`, `conj_atomHamiltonian_fst`,
  `conj_atomHamiltonian_snd`, `hamiltonian_prod_kroneckerSum`, `prodTensorIso_hamiltonian_apply`
- `commute_map_hamiltonian_id_id_hamiltonian`, `inner_hamiltonian_prod_pow`, `shuffle_formula`
- `vacuumSpectralMeasure`, `latticeVacuumMeasure`,
  `instIsProbabilityMeasureVacuumSpectralMeasure`,
  `exists_isCompact_compl_null_vacuumSpectralMeasure`,
  `isCompact_support_vacuumSpectralMeasure`, `integrable_pow_vacuumSpectralMeasure`,
  `integral_pow_vacuumSpectralMeasure`, `eq_vacuumSpectralMeasure_of_moments`,
  `latticeVacuumMeasure_prod_eq_conv`
- `latticeVacuumMeasure_bool`, `latticeVacuumMeasure_bool_prod`

## Source correspondence

- Product lattice atoms, atomisticity, semimodularity, and rank (`jacobi-v1.tex`, lines 813-852):
  `isAtom_prod_iff`, `instIsAtomisticProd`, `instIsUpperModularLatticeProd`, `rk_prod`,
  `latticeRank_prod`.
- Proposition 6.1 (`\label{prop:product}`, `jacobi-v1.tex`, lines 800-841):
  `prodTensorIso`, `prodTensorIso_basisVec`, `prodTensorIso_symm_tmul_basisVec`,
  `conj_creationOp_fst`, `conj_creationOp_snd`, `conj_atomHamiltonian_fst`,
  `conj_atomHamiltonian_snd`, `hamiltonian_prod_kroneckerSum`, `prodTensorIso_hamiltonian_apply`.
- Corollary 6.2 (`\label{cor:shuffle}`, `jacobi-v1.tex`, lines 843-875):
  `commute_map_hamiltonian_id_id_hamiltonian`, `inner_hamiltonian_prod_pow`, `shuffle_formula`.
- Vacuum spectral measure & Proposition 6.4 (`\label{thm:conv}`, `jacobi-v1.tex`,
  lines 881-905): `vacuumSpectralMeasure`, `latticeVacuumMeasure`,
  `instIsProbabilityMeasureVacuumSpectralMeasure`,
  `exists_isCompact_compl_null_vacuumSpectralMeasure`,
  `isCompact_support_vacuumSpectralMeasure`, `integrable_pow_vacuumSpectralMeasure`,
  `integral_pow_vacuumSpectralMeasure`, `eq_vacuumSpectralMeasure_of_moments`,
  `latticeVacuumMeasure_prod_eq_conv`.
- Remark 6.5 (`jacobi-v1.tex`, lines 907-909):
  `latticeVacuumMeasure_bool`, `latticeVacuumMeasure_bool_prod`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_24949

open scoped TensorProduct MeasureTheory

/-! ### 1. Product of Geometric Lattices -/

section ProductOrder

/-- A pair `p` in a product `L' × L''` is an atom iff either `p.1` is an atom and `p.2 = ⊥`, or
`p.1 = ⊥` and `p.2` is an atom. -/
theorem isAtom_prod_iff {L' L'' : Type*} [PartialOrder L'] [OrderBot L']
    [PartialOrder L''] [OrderBot L''] {p : L' × L''} :
    IsAtom p ↔ (IsAtom p.1 ∧ p.2 = ⊥) ∨ (p.1 = ⊥ ∧ IsAtom p.2) := by
  rw [← bot_covBy_iff, Prod.covBy_iff, Prod.fst_bot, Prod.snd_bot, bot_covBy_iff, bot_covBy_iff]
  simp only [eq_comm]
  tauto

/-- Atoms of a product `L' × L''` are precisely `(a, ⊥)` for atoms `a : L'` and `(⊥, b)` for
atoms `b : L''`, so sums over `atomsFinset (L' × L'')` split into two disjoint sums. -/
theorem sum_atomsFinset_prod {L' L'' M : Type*} [PartialOrder L'] [OrderBot L'] [Fintype L']
    [PartialOrder L''] [OrderBot L''] [Fintype L''] [AddCommMonoid M] (f : L' × L'' → M) :
    ∑ p ∈ atomsFinset (L' × L''), f p =
      (∑ a ∈ atomsFinset L', f (a, ⊥)) + ∑ b ∈ atomsFinset L'', f (⊥, b) := by
  classical
  let s₁ : Finset (L' × L'') := (atomsFinset L').image (fun a : L' ↦ (a, (⊥ : L'')))
  let s₂ : Finset (L' × L'') := (atomsFinset L'').image (fun b : L'' ↦ ((⊥ : L'), b))
  have hmem : atomsFinset (L' × L'') = s₁ ∪ s₂ := by
    ext ⟨x', x''⟩
    simp only [mem_atomsFinset, isAtom_prod_iff, Finset.mem_union, Finset.mem_image,
      Prod.mk.injEq, s₁, s₂]
    constructor
    · rintro (⟨hx', rfl⟩ | ⟨rfl, hx''⟩)
      · left; exact ⟨x', hx', rfl, rfl⟩
      · right; exact ⟨x'', hx'', rfl, rfl⟩
    · rintro (⟨a, ha, rfl, rfl⟩ | ⟨b, hb, rfl, rfl⟩)
      · left; exact ⟨ha, rfl⟩
      · right; exact ⟨rfl, hb⟩
  have hdisj : Disjoint s₁ s₂ := by
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [Finset.mem_image, mem_atomsFinset, s₁, s₂] at hp₁ hp₂
    obtain ⟨a, ha, rfl⟩ := hp₁
    obtain ⟨b, _, hb⟩ := hp₂
    exact ha.ne_bot (Prod.ext_iff.mp hb).1.symm
  have hinj₁ : Function.Injective (fun a : L' ↦ (a, (⊥ : L''))) := fun _ _ h ↦ (Prod.ext_iff.mp h).1
  have hinj₂ : Function.Injective (fun b : L'' ↦ ((⊥ : L'), b)) := fun _ _ h ↦ (Prod.ext_iff.mp h).2
  rw [hmem, Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h ↦ hinj₁ h),
    Finset.sum_image (fun _ _ _ _ h ↦ hinj₂ h)]

/-- Scoped `IsAtomistic` instance on a product `L' × L''` of atomistic lattices. -/
scoped instance instIsAtomisticProd {L' L'' : Type*} [Lattice L'] [OrderBot L'] [IsAtomistic L']
    [Lattice L''] [OrderBot L''] [IsAtomistic L''] : IsAtomistic (L' × L'') where
  isLUB_atoms p := by
    refine ⟨{q : L' × L'' | IsAtom q ∧ q ≤ p}, ⟨fun _ hq ↦ hq.2, fun u hu ↦ ?_⟩, fun _ hq ↦ hq.1⟩
    refine ⟨(isLUB_atoms_le p.1).2 fun a ⟨ha, hap⟩ ↦ ?_,
      (isLUB_atoms_le p.2).2 fun b ⟨hb, hbp⟩ ↦ ?_⟩
    · have hmem : (a, (⊥ : L'')) ∈ {q : L' × L'' | IsAtom q ∧ q ≤ p} :=
        ⟨isAtom_prod_iff.mpr (Or.inl ⟨ha, rfl⟩), ⟨hap, bot_le⟩⟩
      exact (hu hmem).1
    · have hmem : ((⊥ : L'), b) ∈ {q : L' × L'' | IsAtom q ∧ q ≤ p} :=
        ⟨isAtom_prod_iff.mpr (Or.inr ⟨rfl, hb⟩), ⟨bot_le, hbp⟩⟩
      exact (hu hmem).2

/-- Scoped `IsUpperModularLattice` instance on a product `L' × L''` of upper-modular lattices. -/
scoped instance instIsUpperModularLatticeProd {L' L'' : Type*} [Lattice L']
    [IsUpperModularLattice L'] [Lattice L''] [IsUpperModularLattice L''] :
    IsUpperModularLattice (L' × L'') where
  covBy_sup_of_inf_covBy {a b} hcov := by
    rw [Prod.covBy_iff] at hcov ⊢
    rcases hcov with ⟨hcov₁, heq₂⟩ | ⟨hcov₂, heq₁⟩
    · left
      have hsup₂ : a.2 ⊔ b.2 = b.2 := sup_of_le_right (inf_eq_left.mp heq₂)
      exact ⟨covBy_sup_of_inf_covBy_left hcov₁, hsup₂.symm⟩
    · right
      have hsup₁ : a.1 ⊔ b.1 = b.1 := sup_of_le_right (inf_eq_left.mp heq₁)
      exact ⟨covBy_sup_of_inf_covBy_left hcov₂, hsup₁.symm⟩

private lemma exists_covBy_of_ne_bot {L : Type*} [PartialOrder L] [OrderBot L] [Finite L]
    {x : L} (hx : x ≠ ⊥) : ∃ y : L, y ⋖ x := by
  let _ : WellFoundedGT L := Finite.wellFounded_of_trans_of_irrefl _
  obtain ⟨y, _, hy⟩ := exists_le_covBy_of_lt (bot_lt_iff_ne_bot.mpr hx)
  exact ⟨y, hy⟩

private lemma rk_prod_bot_left {L' L'' : Type*} [Lattice L'] [BoundedOrder L'] [Finite L']
    [IsUpperModularLattice L'] [Lattice L''] [BoundedOrder L''] [Finite L'']
    [IsUpperModularLattice L''] : ∀ (n : ℕ) (x'' : L''), rk x'' = n → rk ((⊥ : L'), x'') = n := by
  intro n
  induction n with
  | zero =>
    intro x'' hx''
    obtain rfl : x'' = ⊥ := rk_eq_zero_iff.mp hx''
    exact rk_bot
  | succ k ih =>
    intro x'' hx''
    have hne : x'' ≠ ⊥ := fun h ↦ by simp [h] at hx''
    obtain ⟨y'', hy''⟩ := exists_covBy_of_ne_bot hne
    have hrk_y'' : rk y'' = k := by
      have hcov := rk_covBy hy''
      omega
    have hcov_prod : ((⊥ : L'), y'') ⋖ ((⊥ : L'), x'') :=
      Prod.covBy_iff.mpr (Or.inr ⟨hy'', rfl⟩)
    rw [rk_covBy hcov_prod, ih y'' hrk_y'']

private lemma rk_prod_aux {L' L'' : Type*} [Lattice L'] [BoundedOrder L'] [Finite L']
    [IsUpperModularLattice L'] [Lattice L''] [BoundedOrder L''] [Finite L'']
    [IsUpperModularLattice L''] :
    ∀ (m : ℕ) (x' : L') (x'' : L''), rk x' = m → rk (x', x'') = m + rk x'' := by
  intro m
  induction m with
  | zero =>
    intro x' x'' hx'
    obtain rfl : x' = ⊥ := rk_eq_zero_iff.mp hx'
    rw [zero_add]
    exact rk_prod_bot_left (rk x'') x'' rfl
  | succ k ih =>
    intro x' x'' hx'
    have hne : x' ≠ ⊥ := fun h ↦ by simp [h] at hx'
    obtain ⟨y', hy'⟩ := exists_covBy_of_ne_bot hne
    have hrk_y' : rk y' = k := by
      have hcov := rk_covBy hy'
      omega
    have hcov_prod : (y', x'') ⋖ (x', x'') := Prod.covBy_iff.mpr (Or.inl ⟨hy', rfl⟩)
    rw [rk_covBy hcov_prod, ih y' x'' hrk_y']
    omega

/-- Rank additivity on products of finite bounded upper-modular lattices:
$\mathrm{rk}(x', x'') = \mathrm{rk}(x') + \mathrm{rk}(x'')$. -/
@[simp, grind =]
theorem rk_prod {L' L'' : Type*} [Lattice L'] [BoundedOrder L'] [Finite L']
    [IsUpperModularLattice L'] [Lattice L''] [BoundedOrder L''] [Finite L'']
    [IsUpperModularLattice L''] (x' : L') (x'' : L'') :
    rk (x', x'') = rk x' + rk x'' :=
  rk_prod_aux (rk x') x' x'' rfl

/-- Variant of `rk_prod` for a pair `x : L' × L''`. -/
lemma rk_prod_eq {L' L'' : Type*} [Lattice L'] [BoundedOrder L'] [Finite L']
    [IsUpperModularLattice L'] [Lattice L''] [BoundedOrder L''] [Finite L'']
    [IsUpperModularLattice L''] (x : L' × L'') :
    rk x = rk x.1 + rk x.2 :=
  rk_prod x.1 x.2

/-- Total rank additivity on products of finite bounded upper-modular lattices:
$\mathrm{rk}(L' \times L'') = \mathrm{rk}(L') + \mathrm{rk}(L'')$. -/
theorem latticeRank_prod (L' L'' : Type*) [Lattice L'] [BoundedOrder L'] [Finite L']
    [IsUpperModularLattice L'] [Lattice L''] [BoundedOrder L''] [Finite L'']
    [IsUpperModularLattice L''] :
    latticeRank (L' × L'') = latticeRank L' + latticeRank L'' := by
  rw [latticeRank_def, latticeRank_def, latticeRank_def]
  change rk ((⊤ : L'), (⊤ : L'')) = rk (⊤ : L') + rk (⊤ : L'')
  exact rk_prod ⊤ ⊤

end ProductOrder

/-! ### 2. Tensor Product Identification and Kronecker Sum -/

section KroneckerSum

/-- Canonical unitary linear isometry equivalence identifying $\mathbb{R}[L' \times L'']$ with
$\mathbb{R}[L'] \otimes \mathbb{R}[L'']$ via $e_{(x', x'')} \leftrightarrow e_{x'} \otimes e_{x''}$.
-/
noncomputable def prodTensorIso (L' L'' : Type*) [Fintype L'] [Fintype L''] :
    EuclideanSpace ℝ (L' × L'') ≃ₗᵢ[ℝ] (EuclideanSpace ℝ L' ⊗[ℝ] EuclideanSpace ℝ L'') :=
  (EuclideanSpace.basisFun (L' × L'') ℝ).equiv
    ((EuclideanSpace.basisFun L' ℝ).tensorProduct (EuclideanSpace.basisFun L'' ℝ))
    (Equiv.refl (L' × L''))

/-- On basis vectors, `prodTensorIso L' L''` sends `basisVec (x', x'')` to
`basisVec x' ⊗ₜ[ℝ] basisVec x''`. -/
@[simp, grind =]
theorem prodTensorIso_basisVec {L' L'' : Type*} [Fintype L'] [Fintype L'']
    (x' : L') (x'' : L'') :
    prodTensorIso L' L'' (basisVec (x', x'')) = basisVec x' ⊗ₜ[ℝ] basisVec x'' := by
  have h1 : (let _ := Classical.decEq L'; EuclideanSpace.single x' (1 : ℝ)) =
      EuclideanSpace.basisFun L' ℝ x' := by
    let _ := Classical.decEq L'
    exact (EuclideanSpace.basisFun_apply L' ℝ x').symm
  have h2 : (let _ := Classical.decEq L''; EuclideanSpace.single x'' (1 : ℝ)) =
      EuclideanSpace.basisFun L'' ℝ x'' := by
    let _ := Classical.decEq L''
    exact (EuclideanSpace.basisFun_apply L'' ℝ x'').symm
  have h12 : (let _ := Classical.decEq (L' × L'');
      EuclideanSpace.single (x', x'') (1 : ℝ)) =
      EuclideanSpace.basisFun (L' × L'') ℝ (x', x'') := by
    let _ := Classical.decEq (L' × L'')
    exact (EuclideanSpace.basisFun_apply (L' × L'') ℝ (x', x'')).symm
  rw [prodTensorIso, basisVec_def, basisVec_def, basisVec_def, h12, h1, h2]
  simp only [OrthonormalBasis.equiv_apply_basis, Equiv.refl_apply,
    OrthonormalBasis.tensorProduct_apply]

/-- On pure tensor basis vectors, `(prodTensorIso L' L'').symm` maps
`basisVec x' ⊗ₜ[ℝ] basisVec x''` to `basisVec (x', x'')`. -/
@[simp, grind =]
theorem prodTensorIso_symm_tmul_basisVec {L' L'' : Type*} [Fintype L'] [Fintype L'']
    (x' : L') (x'' : L'') :
    (prodTensorIso L' L'').symm (basisVec x' ⊗ₜ[ℝ] basisVec x'') = basisVec (x', x'') := by
  rw [← prodTensorIso_basisVec x' x'', LinearIsometryEquiv.symm_apply_apply]

private lemma tensor_linearMap_ext_basisVec {L' L'' E : Type*} [Fintype L'] [Fintype L'']
    [AddCommGroup E] [Module ℝ E]
    {f g : (EuclideanSpace ℝ L' ⊗[ℝ] EuclideanSpace ℝ L'') →ₗ[ℝ] E}
    (h : ∀ x' : L', ∀ x'' : L'',
      f (basisVec x' ⊗ₜ[ℝ] basisVec x'') = g (basisVec x' ⊗ₜ[ℝ] basisVec x'')) :
    f = g := by
  refine LinearMap.ext fun w ↦ ?_
  let v : EuclideanSpace ℝ (L' × L'') := (prodTensorIso L' L'').symm w
  have hw : w = ∑ p : L' × L'', inner ℝ (basisVec p) v • (basisVec p.1 ⊗ₜ[ℝ] basisVec p.2) := by
    have hv : v = ∑ p : L' × L'', inner ℝ (basisVec p) v • basisVec p := (sum_inner_basisVec v).symm
    calc
      w = prodTensorIso L' L'' v := ((prodTensorIso L' L'').apply_symm_apply w).symm
      _ = ∑ p : L' × L'', inner ℝ (basisVec p) v • prodTensorIso L' L'' (basisVec p) := by
          nth_rw 1 [hv]
          rw [map_sum]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [map_smul]
      _ = ∑ p : L' × L'', inner ℝ (basisVec p) v • (basisVec p.1 ⊗ₜ[ℝ] basisVec p.2) := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [← Prod.mk.eta (p := p), prodTensorIso_basisVec]
  rw [hw, map_sum, map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [map_smul, map_smul, h p.1 p.2]

private lemma linearIsometryEquiv_conj_adjoint {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) (T : E →ₗ[ℝ] E) :
    e.toLinearEquiv.conj (LinearMap.adjoint T) = LinearMap.adjoint (e.toLinearEquiv.conj T) := by
  refine LinearMap.ext fun v ↦ ext_inner_left ℝ fun u ↦ ?_
  rw [LinearEquiv.conj_apply_apply, LinearMap.adjoint_inner_right]
  calc
    inner ℝ u (e (LinearMap.adjoint T (e.symm v)))
      = inner ℝ (e (e.symm u)) (e (LinearMap.adjoint T (e.symm v))) := by rw [e.apply_symm_apply]
    _ = inner ℝ (e.symm u) (LinearMap.adjoint T (e.symm v)) := e.inner_map_map _ _
    _ = inner ℝ (T (e.symm u)) (e.symm v) := LinearMap.adjoint_inner_right T _ _
    _ = inner ℝ (e (T (e.symm u))) (e (e.symm v)) := (e.inner_map_map _ _).symm
    _ = inner ℝ (e.toLinearEquiv.conj T u) v := by rw [e.apply_symm_apply]; rfl

private lemma adjoint_id_euclideanSpace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    LinearMap.adjoint (LinearMap.id : E →ₗ[ℝ] E) = LinearMap.id := by
  refine LinearMap.ext fun v ↦ ext_inner_left ℝ fun u ↦ ?_
  rw [LinearMap.adjoint_inner_right, LinearMap.id_apply, LinearMap.id_apply]

/-- Kronecker factorization of first-factor creation operators:
$L_{(a, \bot)} \cong L_a \otimes I$ under `prodTensorIso`. -/
theorem conj_creationOp_fst {L' L'' : Type*} [Lattice L'] [BoundedOrder L'] [Fintype L']
    [Lattice L''] [BoundedOrder L''] [Fintype L''] (a : L') :
    (prodTensorIso L' L'').toLinearEquiv.conj (creationOp (a, (⊥ : L''))) =
      TensorProduct.map (creationOp a)
        (LinearMap.id : EuclideanSpace ℝ L'' →ₗ[ℝ] EuclideanSpace ℝ L'') := by
  classical
  refine tensor_linearMap_ext_basisVec fun x' x'' ↦ ?_
  rw [LinearEquiv.conj_apply_apply]
  change prodTensorIso L' L'' (creationOp (a, (⊥ : L''))
    ((prodTensorIso L' L'').symm (basisVec x' ⊗ₜ[ℝ] basisVec x''))) = _
  rw [prodTensorIso_symm_tmul_basisVec, creationOp_basisVec, TensorProduct.map_tmul,
    creationOp_basisVec, LinearMap.id_apply]
  have hinf : (a, (⊥ : L'')) ⊓ (x', x'') = ⊥ ↔ a ⊓ x' = ⊥ := by
    simp [Prod.inf_def, Prod.ext_iff]
  by_cases h : a ⊓ x' = ⊥
  · have h' : (a, (⊥ : L'')) ⊓ (x', x'') = ⊥ := hinf.mpr h
    rw [ite_eq_left_of_eq_true _ _ (eq_true h'), ite_eq_left_of_eq_true _ _ (eq_true h)]
    simp [Prod.sup_def]
  · have h' : (a, (⊥ : L'')) ⊓ (x', x'') ≠ ⊥ := fun h0 ↦ h (hinf.mp h0)
    rw [ite_eq_right_of_eq_false _ _ (eq_false h'), ite_eq_right_of_eq_false _ _ (eq_false h)]
    simp

/-- Kronecker factorization of second-factor creation operators:
$L_{(\bot, b)} \cong I \otimes L_b$ under `prodTensorIso`. -/
theorem conj_creationOp_snd {L' L'' : Type*} [Lattice L'] [BoundedOrder L'] [Fintype L']
    [Lattice L''] [BoundedOrder L''] [Fintype L''] (b : L'') :
    (prodTensorIso L' L'').toLinearEquiv.conj (creationOp ((⊥ : L'), b)) =
      TensorProduct.map
        (LinearMap.id : EuclideanSpace ℝ L' →ₗ[ℝ] EuclideanSpace ℝ L') (creationOp b) := by
  classical
  refine tensor_linearMap_ext_basisVec fun x' x'' ↦ ?_
  rw [LinearEquiv.conj_apply_apply]
  change prodTensorIso L' L'' (creationOp ((⊥ : L'), b)
    ((prodTensorIso L' L'').symm (basisVec x' ⊗ₜ[ℝ] basisVec x''))) = _
  rw [prodTensorIso_symm_tmul_basisVec, creationOp_basisVec, TensorProduct.map_tmul,
    creationOp_basisVec, LinearMap.id_apply]
  have hinf : ((⊥ : L'), b) ⊓ (x', x'') = ⊥ ↔ b ⊓ x'' = ⊥ := by
    simp [Prod.inf_def, Prod.ext_iff]
  by_cases h : b ⊓ x'' = ⊥
  · have h' : ((⊥ : L'), b) ⊓ (x', x'') = ⊥ := hinf.mpr h
    rw [ite_eq_left_of_eq_true _ _ (eq_true h'), ite_eq_left_of_eq_true _ _ (eq_true h)]
    simp [Prod.sup_def]
  · have h' : ((⊥ : L'), b) ⊓ (x', x'') ≠ ⊥ := fun h0 ↦ h (hinf.mp h0)
    rw [ite_eq_right_of_eq_false _ _ (eq_false h'), ite_eq_right_of_eq_false _ _ (eq_false h)]
    simp

/-- Kronecker factorization of first-factor atom Hamiltonians:
$H_{(a, \bot)} \cong H_a \otimes I$ under `prodTensorIso`. -/
theorem conj_atomHamiltonian_fst {L' L'' : Type*} [Lattice L'] [BoundedOrder L'] [Fintype L']
    [Lattice L''] [BoundedOrder L''] [Fintype L''] (a : L') :
    (prodTensorIso L' L'').toLinearEquiv.conj (atomHamiltonian (a, (⊥ : L''))) =
      TensorProduct.map (atomHamiltonian a)
        (LinearMap.id : EuclideanSpace ℝ L'' →ₗ[ℝ] EuclideanSpace ℝ L'') := by
  rw [atomHamiltonian_def, map_smul, map_add, conj_creationOp_fst,
    linearIsometryEquiv_conj_adjoint, conj_creationOp_fst, TensorProduct.adjoint_map,
    adjoint_id_euclideanSpace, ← TensorProduct.map_add_left, ← TensorProduct.map_smul_left,
    ← atomHamiltonian_def]

/-- Kronecker factorization of second-factor atom Hamiltonians:
$H_{(\bot, b)} \cong I \otimes H_b$ under `prodTensorIso`. -/
theorem conj_atomHamiltonian_snd {L' L'' : Type*} [Lattice L'] [BoundedOrder L'] [Fintype L']
    [Lattice L''] [BoundedOrder L''] [Fintype L''] (b : L'') :
    (prodTensorIso L' L'').toLinearEquiv.conj (atomHamiltonian ((⊥ : L'), b)) =
      TensorProduct.map
        (LinearMap.id : EuclideanSpace ℝ L' →ₗ[ℝ] EuclideanSpace ℝ L') (atomHamiltonian b) := by
  rw [atomHamiltonian_def, map_smul, map_add, conj_creationOp_snd,
    linearIsometryEquiv_conj_adjoint, conj_creationOp_snd, TensorProduct.adjoint_map,
    adjoint_id_euclideanSpace, ← TensorProduct.map_add_right, ← TensorProduct.map_smul_right,
    ← atomHamiltonian_def]

/-- Under `prodTensorIso L' L''`, the lattice Hamiltonian on $L' \times L''$ decomposes as the
Kronecker sum $H_{L'} \otimes I + I \otimes H_{L''}$. -/
theorem hamiltonian_prod_kroneckerSum (L' L'' : Type*) [Lattice L'] [BoundedOrder L'] [Fintype L']
    [Lattice L''] [BoundedOrder L''] [Fintype L''] :
    (prodTensorIso L' L'').toLinearEquiv.conj (hamiltonian (L' × L'')) =
      TensorProduct.map (hamiltonian L') LinearMap.id +
        TensorProduct.map LinearMap.id (hamiltonian L'') := by
  rw [hamiltonian_def, map_sum, sum_atomsFinset_prod]
  have h1 : ∑ a ∈ atomsFinset L',
      (prodTensorIso L' L'').toLinearEquiv.conj (atomHamiltonian (a, (⊥ : L''))) =
      TensorProduct.map (hamiltonian L') LinearMap.id := by
    simp_rw [conj_atomHamiltonian_fst]
    let Φ := (TensorProduct.mapBilinear (RingHom.id ℝ) (EuclideanSpace ℝ L')
      (EuclideanSpace ℝ L'') (EuclideanSpace ℝ L') (EuclideanSpace ℝ L'')).flip
      (LinearMap.id : EuclideanSpace ℝ L'' →ₗ[ℝ] EuclideanSpace ℝ L'')
    change ∑ a ∈ atomsFinset L', Φ (atomHamiltonian a) = Φ (hamiltonian L')
    rw [← map_sum, hamiltonian_def]
  have h2 : ∑ b ∈ atomsFinset L'',
      (prodTensorIso L' L'').toLinearEquiv.conj (atomHamiltonian ((⊥ : L'), b)) =
      TensorProduct.map LinearMap.id (hamiltonian L'') := by
    simp_rw [conj_atomHamiltonian_snd]
    let Ψ := (TensorProduct.mapBilinear (RingHom.id ℝ) (EuclideanSpace ℝ L')
      (EuclideanSpace ℝ L'') (EuclideanSpace ℝ L') (EuclideanSpace ℝ L''))
      (LinearMap.id : EuclideanSpace ℝ L' →ₗ[ℝ] EuclideanSpace ℝ L')
    change ∑ b ∈ atomsFinset L'', Ψ (atomHamiltonian b) = Ψ (hamiltonian L'')
    rw [← map_sum, hamiltonian_def]
  rw [h1, h2]

/-- Pointwise evaluation of the Kronecker sum decomposition on an arbitrary vector in
$\mathbb{R}[L' \times L'']$. -/
theorem prodTensorIso_hamiltonian_apply {L' L'' : Type*} [Lattice L'] [BoundedOrder L']
    [Fintype L'] [Lattice L''] [BoundedOrder L''] [Fintype L'']
    (v : EuclideanSpace ℝ (L' × L'')) :
    prodTensorIso L' L'' (hamiltonian (L' × L'') v) =
      TensorProduct.map (hamiltonian L')
        (LinearMap.id : EuclideanSpace ℝ L'' →ₗ[ℝ] EuclideanSpace ℝ L'')
        (prodTensorIso L' L'' v) +
      TensorProduct.map
        (LinearMap.id : EuclideanSpace ℝ L' →ₗ[ℝ] EuclideanSpace ℝ L')
        (hamiltonian L'') (prodTensorIso L' L'' v) := by
  have h := congrArg (fun F ↦ F (prodTensorIso L' L'' v))
    (hamiltonian_prod_kroneckerSum L' L'')
  simpa [LinearEquiv.conj_apply_apply, LinearMap.add_apply] using h

/-- Pointwise evaluation of the product Hamiltonian on a pure tensor
`u ⊗ₜ[ℝ] v` under `prodTensorIso`. -/
theorem prodTensorIso_hamiltonian_symm_tmul {L' L'' : Type*} [Lattice L'] [BoundedOrder L']
    [Fintype L'] [Lattice L''] [BoundedOrder L''] [Fintype L'']
    (u : EuclideanSpace ℝ L') (v : EuclideanSpace ℝ L'') :
    prodTensorIso L' L'' (hamiltonian (L' × L'') ((prodTensorIso L' L'').symm (u ⊗ₜ[ℝ] v))) =
      hamiltonian L' u ⊗ₜ[ℝ] v + u ⊗ₜ[ℝ] hamiltonian L'' v := by
  rw [prodTensorIso_hamiltonian_apply, LinearIsometryEquiv.apply_symm_apply]
  simp [TensorProduct.map_tmul]

end KroneckerSum

/-! ### 3. Powers of the Product Hamiltonian and Shuffle Formula -/

section ShuffleFormula

/-- The two Kronecker summands $H_{L'} \otimes I$ and $I \otimes H_{L''}$ commute. -/
theorem commute_map_hamiltonian_id_id_hamiltonian (L' L'' : Type*) [Lattice L'] [BoundedOrder L']
    [Fintype L'] [Lattice L''] [BoundedOrder L''] [Fintype L''] :
    Commute
      (TensorProduct.map (hamiltonian L')
        (LinearMap.id : EuclideanSpace ℝ L'' →ₗ[ℝ] EuclideanSpace ℝ L''))
      (TensorProduct.map
        (LinearMap.id : EuclideanSpace ℝ L' →ₗ[ℝ] EuclideanSpace ℝ L') (hamiltonian L'')) := by
  rw [Commute, SemiconjBy, ← TensorProduct.map_mul, ← TensorProduct.map_mul]
  have hid₁ : (LinearMap.id : EuclideanSpace ℝ L' →ₗ[ℝ] EuclideanSpace ℝ L') = 1 := rfl
  have hid₂ : (LinearMap.id : EuclideanSpace ℝ L'' →ₗ[ℝ] EuclideanSpace ℝ L'') = 1 := rfl
  rw [hid₁, hid₂, mul_one, one_mul, mul_one, one_mul]

/-- Binomial expansion of the matrix entries of $(H_{L' \times L''})^n$ on basis vectors. -/
theorem inner_hamiltonian_prod_pow {L' L'' : Type*} [Lattice L'] [BoundedOrder L'] [Fintype L']
    [Lattice L''] [BoundedOrder L''] [Fintype L''] (x y : L' × L'') (n : ℕ) :
    inner ℝ (basisVec x) ((hamiltonian (L' × L'') ^ n) (basisVec y)) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) *
          inner ℝ (basisVec x.1) ((hamiltonian L' ^ k) (basisVec y.1)) *
          inner ℝ (basisVec x.2) ((hamiltonian L'' ^ (n - k)) (basisVec y.2)) := by
  let e := (prodTensorIso L' L'').toLinearEquiv
  let A : Module.End ℝ (EuclideanSpace ℝ L' ⊗[ℝ] EuclideanSpace ℝ L'') :=
    TensorProduct.map (hamiltonian L') LinearMap.id
  let B : Module.End ℝ (EuclideanSpace ℝ L' ⊗[ℝ] EuclideanSpace ℝ L'') :=
    TensorProduct.map LinearMap.id (hamiltonian L'')
  have hcomm : Commute A B := commute_map_hamiltonian_id_id_hamiltonian L' L''
  have hconj_pow : e.conj (hamiltonian (L' × L'') ^ n) = (A + B) ^ n := by
    have hr := e.conjRingEquiv.map_pow (hamiltonian (L' × L'')) n
    change e.conj (hamiltonian (L' × L'') ^ n) = (e.conj (hamiltonian (L' × L''))) ^ n at hr
    rw [hr, hamiltonian_prod_kroneckerSum]
  have hpow : (A + B) ^ n = ∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℝ) • TensorProduct.map (hamiltonian L' ^ k) (hamiltonian L'' ^ (n - k)) := by
    rw [hcomm.add_pow n]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hA : A ^ k = TensorProduct.map (hamiltonian L' ^ k) LinearMap.id := by
      dsimp [A]
      rw [TensorProduct.map_pow, Module.End.id_pow]
    have hB : B ^ (n - k) = TensorProduct.map LinearMap.id (hamiltonian L'' ^ (n - k)) := by
      dsimp [B]
      rw [TensorProduct.map_pow, Module.End.id_pow]
    have hAB : A ^ k * B ^ (n - k) =
        TensorProduct.map (hamiltonian L' ^ k) (hamiltonian L'' ^ (n - k)) := by
      rw [hA, hB, ← TensorProduct.map_mul]
      change TensorProduct.map (hamiltonian L' ^ k * 1) (1 * hamiltonian L'' ^ (n - k)) = _
      rw [mul_one, one_mul]
    rw [hAB, (Nat.commute_cast _ (n.choose k)).eq, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℝ]
  have hiso : inner ℝ (basisVec x) ((hamiltonian (L' × L'') ^ n) (basisVec y)) =
      inner ℝ (basisVec x.1 ⊗ₜ[ℝ] basisVec x.2)
        (((A + B) ^ n) (basisVec y.1 ⊗ₜ[ℝ] basisVec y.2)) := by
    have hlhs : prodTensorIso L' L'' (basisVec x) = basisVec x.1 ⊗ₜ[ℝ] basisVec x.2 := by
      simpa [Prod.mk.eta] using prodTensorIso_basisVec x.1 x.2
    have hrhs : prodTensorIso L' L'' ((hamiltonian (L' × L'') ^ n) (basisVec y)) =
        ((A + B) ^ n) (basisVec y.1 ⊗ₜ[ℝ] basisVec y.2) := by
      rw [← hconj_pow, LinearEquiv.conj_apply_apply]
      have hy : e.symm (basisVec y.1 ⊗ₜ[ℝ] basisVec y.2) = basisVec y := by
        change (prodTensorIso L' L'').symm (basisVec y.1 ⊗ₜ[ℝ] basisVec y.2) = basisVec y
        rw [prodTensorIso_symm_tmul_basisVec, Prod.mk.eta]
      rw [hy]
      rfl
    rw [← (prodTensorIso L' L'').inner_map_map, hlhs, hrhs]
  rw [hiso, hpow, LinearMap.sum_apply, inner_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [LinearMap.smul_apply, TensorProduct.map_tmul, inner_smul_right, TensorProduct.inner_tmul]
  ring

/-- **Shuffle formula**: for $x \le y$ in a product $L' \times L''$ of finite geometric lattices,
with $d_1 = \mathrm{rk}(y') - \mathrm{rk}(x')$, $d_2 = \mathrm{rk}(y'') - \mathrm{rk}(x'')$, and
$d = d_1 + d_2$,
$$\langle e_x, H_{L' \times L''}^d e_y \rangle
= \binom{d}{d_1} \langle e_{x'}, H_{L'}^{d_1} e_{y'} \rangle
  \langle e_{x''}, H_{L''}^{d_2} e_{y''} \rangle.$$ -/
theorem shuffle_formula {L' L'' : Type*} [Lattice L'] [BoundedOrder L'] [Fintype L']
    [IsUpperModularLattice L'] [Lattice L''] [BoundedOrder L''] [Fintype L'']
    [IsUpperModularLattice L''] {x y : L' × L''} (hxy : x ≤ y) :
    let d₁ := rk y.1 - rk x.1
    let d₂ := rk y.2 - rk x.2
    let d := d₁ + d₂
    inner ℝ (basisVec x) ((hamiltonian (L' × L'') ^ d) (basisVec y)) =
      (d.choose d₁ : ℝ) *
        inner ℝ (basisVec x.1) ((hamiltonian L' ^ d₁) (basisVec y.1)) *
        inner ℝ (basisVec x.2) ((hamiltonian L'' ^ d₂) (basisVec y.2)) := by
  intro d₁ d₂ d
  have hrk₁ : rk x.1 ≤ rk y.1 := rk_mono hxy.1
  have hrk₂ : rk x.2 ≤ rk y.2 := rk_mono hxy.2
  have hnat₁ : ((rk y.1 : ℤ) - (rk x.1 : ℤ)).natAbs = d₁ := by omega
  have hnat₂ : ((rk y.2 : ℤ) - (rk x.2 : ℤ)).natAbs = d₂ := by omega
  rw [inner_hamiltonian_prod_pow x y d, Finset.sum_eq_single d₁]
  · have hd : d - d₁ = d₂ := by dsimp [d]; omega
    rw [hd]
  · intro k hk hne
    have hkle : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h0 : inner ℝ (basisVec x.1) ((hamiltonian L' ^ k) (basisVec y.1)) = 0 :=
        inner_hamiltonian_pow_eq_zero_of_natAbs_gt (hnat₁ ▸ hlt)
      simp [h0]
    · have hlt₂ : d - k < ((rk y.2 : ℤ) - (rk x.2 : ℤ)).natAbs := by
        rw [hnat₂]
        dsimp [d] at hkle ⊢
        omega
      have h0 : inner ℝ (basisVec x.2) ((hamiltonian L'' ^ (d - k)) (basisVec y.2)) = 0 :=
        inner_hamiltonian_pow_eq_zero_of_natAbs_gt hlt₂
      simp [h0]
  · intro hnot
    exact (hnot (Finset.mem_range.mpr (by dsimp [d]; omega))).elim

end ShuffleFormula

/-! ### 4. Vacuum Spectral Measure and Convolution Identity -/

section VacuumSpectralMeasure

/-- The vacuum spectral measure of a symmetric operator $T$ on $\mathbb{R}[L]$, defined as the
weighted sum of Dirac masses at the eigenvalues of $T$ with weights
$|\langle e_\bot, v_i \rangle|^2$ from an orthonormal eigenbasis $\{v_i\}$. -/
noncomputable def vacuumSpectralMeasure {L : Type*} [PartialOrder L] [OrderBot L] [Fintype L]
    {T : EuclideanSpace ℝ L →ₗ[ℝ] EuclideanSpace ℝ L} (hT : T.IsSymmetric) :
    MeasureTheory.Measure ℝ :=
  ∑ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ L)),
    ENNReal.ofReal (inner ℝ (basisVec (⊥ : L)) (hT.eigenvectorBasis rfl i) ^ 2) •
      MeasureTheory.Measure.dirac (hT.eigenvalues rfl i)

/-- Definitional formula for `vacuumSpectralMeasure`. -/
lemma vacuumSpectralMeasure_def {L : Type*} [PartialOrder L] [OrderBot L] [Fintype L]
    {T : EuclideanSpace ℝ L →ₗ[ℝ] EuclideanSpace ℝ L} (hT : T.IsSymmetric) :
    vacuumSpectralMeasure hT = ∑ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ L)),
      ENNReal.ofReal (inner ℝ (basisVec (⊥ : L)) (hT.eigenvectorBasis rfl i) ^ 2) •
        MeasureTheory.Measure.dirac (hT.eigenvalues rfl i) :=
  rfl

/-- The vacuum spectral measure $\mu_L$ of the lattice Hamiltonian $H_L$. -/
noncomputable def latticeVacuumMeasure (L : Type*) [Lattice L] [BoundedOrder L] [Fintype L] :
    MeasureTheory.Measure ℝ :=
  vacuumSpectralMeasure (isSymmetric_hamiltonian L)

/-- Definitional formula for `latticeVacuumMeasure`. -/
lemma latticeVacuumMeasure_def (L : Type*) [Lattice L] [BoundedOrder L] [Fintype L] :
    latticeVacuumMeasure L = vacuumSpectralMeasure (isSymmetric_hamiltonian L) :=
  rfl

/-- `vacuumSpectralMeasure hT` is a probability measure on $\mathbb{R}$. -/
scoped instance instIsProbabilityMeasureVacuumSpectralMeasure {L : Type*} [PartialOrder L]
    [OrderBot L] [Fintype L] {T : EuclideanSpace ℝ L →ₗ[ℝ] EuclideanSpace ℝ L}
    (hT : T.IsSymmetric) :
    MeasureTheory.IsProbabilityMeasure (vacuumSpectralMeasure hT) where
  measure_univ := by
    rw [vacuumSpectralMeasure_def, FunLike.coe_sum, Finset.sum_apply]
    have hparseval :
        ∑ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ L)),
          inner ℝ (basisVec (⊥ : L)) (hT.eigenvectorBasis rfl i) ^ 2 = 1 := by
      have h := (hT.eigenvectorBasis rfl).sum_sq_norm_inner_right (basisVec (⊥ : L))
      simp only [norm_basisVec, one_pow, real_inner_comm (basisVec (⊥ : L)),
        Real.norm_eq_abs, sq_abs] at h
      exact h
    simp only [smul_apply, MeasureTheory.measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ sq_nonneg _), hparseval, ENNReal.ofReal_one]

/-- `vacuumSpectralMeasure hT` vanishes outside a compact subset of $\mathbb{R}$ (namely the
finite range of eigenvalues of $T$). -/
theorem exists_isCompact_compl_null_vacuumSpectralMeasure {L : Type*} [PartialOrder L]
    [OrderBot L] [Fintype L] {T : EuclideanSpace ℝ L →ₗ[ℝ] EuclideanSpace ℝ L}
    (hT : T.IsSymmetric) :
    ∃ K : Set ℝ, IsCompact K ∧ vacuumSpectralMeasure hT Kᶜ = 0 := by
  refine ⟨Set.range (hT.eigenvalues rfl), (Set.finite_range _).isCompact, ?_⟩
  rw [vacuumSpectralMeasure_def, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hmem : hT.eigenvalues rfl i ∉ (Set.range (hT.eigenvalues rfl))ᶜ :=
    Set.notMem_compl_iff.mpr (Set.mem_range_self i)
  simp [MeasureTheory.Measure.dirac_apply, hmem]

/-- The support of `vacuumSpectralMeasure hT` is compact. -/
theorem isCompact_support_vacuumSpectralMeasure {L : Type*} [PartialOrder L] [OrderBot L]
    [Fintype L] {T : EuclideanSpace ℝ L →ₗ[ℝ] EuclideanSpace ℝ L} (hT : T.IsSymmetric) :
    IsCompact (MeasureTheory.Measure.support (vacuumSpectralMeasure hT)) := by
  obtain ⟨K, hK, hK0⟩ := exists_isCompact_compl_null_vacuumSpectralMeasure hT
  have hsub : MeasureTheory.Measure.support (vacuumSpectralMeasure hT) ⊆ K :=
    MeasureTheory.Measure.support_subset_of_isClosed hK.isClosed
      (MeasureTheory.mem_ae_iff.mpr hK0)
  exact hK.of_isClosed_subset MeasureTheory.Measure.isClosed_support hsub

private lemma integrable_continuous_of_isCompact_compl_null {μ : MeasureTheory.Measure ℝ}
    [MeasureTheory.IsFiniteMeasure μ] {K : Set ℝ} (hK : IsCompact K) (hK0 : μ Kᶜ = 0)
    {g : ℝ → ℝ} (hg : Continuous g) :
    MeasureTheory.Integrable g μ := by
  obtain ⟨M, _, hKM⟩ := (hK.image hg).isBounded.subset_closedBall_lt 0 (0 : ℝ)
  refine MeasureTheory.Integrable.of_bound hg.aestronglyMeasurable M ?_
  filter_upwards [MeasureTheory.mem_ae_iff.mpr hK0] with x hx
  have hmem : g x ∈ Metric.closedBall (0 : ℝ) M := hKM ⟨x, hx, rfl⟩
  simpa [Real.norm_eq_abs, dist_zero_right] using hmem

/-- Every monomial $t \mapsto t^k$ is integrable with respect to `vacuumSpectralMeasure hT`. -/
theorem integrable_pow_vacuumSpectralMeasure {L : Type*} [PartialOrder L] [OrderBot L] [Fintype L]
    {T : EuclideanSpace ℝ L →ₗ[ℝ] EuclideanSpace ℝ L} (hT : T.IsSymmetric) (k : ℕ) :
    MeasureTheory.Integrable (fun t : ℝ ↦ t ^ k) (vacuumSpectralMeasure hT) := by
  obtain ⟨K, hK, hK0⟩ := exists_isCompact_compl_null_vacuumSpectralMeasure hT
  exact integrable_continuous_of_isCompact_compl_null hK hK0 (continuous_pow k)

/-- Moment identity: for every $k \in \mathbb{N}$,
$\int t^k \, d\mu(t) = \langle e_\bot, T^k e_\bot \rangle$. -/
theorem integral_pow_vacuumSpectralMeasure {L : Type*} [PartialOrder L] [OrderBot L] [Fintype L]
    {T : EuclideanSpace ℝ L →ₗ[ℝ] EuclideanSpace ℝ L} (hT : T.IsSymmetric) (k : ℕ) :
    ∫ t, t ^ k ∂(vacuumSpectralMeasure hT) =
      inner ℝ (basisVec (⊥ : L)) ((T ^ k) (basisVec (⊥ : L))) := by
  let b := hT.eigenvectorBasis rfl
  let l := hT.eigenvalues rfl
  have hpow_b : ∀ (m : ℕ) (i : Fin (Module.finrank ℝ (EuclideanSpace ℝ L))),
      (T ^ m) (b i) = (l i) ^ m • b i := by
    intro m i
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hT.apply_eigenvectorBasis rfl i,
        smul_smul]
      dsimp only [l, b]
      simp [pow_succ', mul_comm]
  have hint : ∀ i ∈ Finset.univ, MeasureTheory.Integrable (fun t : ℝ ↦ t ^ k)
      (ENNReal.ofReal (inner ℝ (basisVec (⊥ : L)) (b i) ^ 2) •
        MeasureTheory.Measure.dirac (l i)) := fun i _ ↦
    (MeasureTheory.integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  have hlhs : ∫ t, t ^ k ∂(vacuumSpectralMeasure hT) =
      ∑ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ L)),
        inner ℝ (basisVec (⊥ : L)) (b i) ^ 2 * l i ^ k := by
    rw [vacuumSpectralMeasure_def, MeasureTheory.integral_finsetSum_measure hint]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [MeasureTheory.integral_smul_measure, MeasureTheory.integral_dirac, smul_eq_mul,
      ENNReal.toReal_ofReal (sq_nonneg _)]
  have hrhs : inner ℝ (basisVec (⊥ : L)) ((T ^ k) (basisVec (⊥ : L))) =
      ∑ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ L)),
        inner ℝ (basisVec (⊥ : L)) (b i) ^ 2 * l i ^ k := by
    nth_rw 2 [← b.sum_repr' (basisVec (⊥ : L))]
    rw [map_sum]
    simp_rw [map_smul, hpow_b k, smul_smul]
    rw [inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_right, real_inner_comm (b i) (basisVec (⊥ : L))]
    ring
  rw [hlhs, hrhs]

/-- Uniqueness of the vacuum spectral measure from moments on compactly supported finite Borel
measures via Weierstrass polynomial approximation. -/
theorem eq_vacuumSpectralMeasure_of_moments {L : Type*} [PartialOrder L] [OrderBot L] [Fintype L]
    {T : EuclideanSpace ℝ L →ₗ[ℝ] EuclideanSpace ℝ L} (hT : T.IsSymmetric)
    {μ : MeasureTheory.Measure ℝ} [MeasureTheory.IsFiniteMeasure μ]
    (hcomp : ∃ K : Set ℝ, IsCompact K ∧ μ Kᶜ = 0)
    (hmom : ∀ k : ℕ, ∫ t, t ^ k ∂μ = inner ℝ (basisVec (⊥ : L)) ((T ^ k) (basisVec (⊥ : L)))) :
    μ = vacuumSpectralMeasure hT := by
  let ν := vacuumSpectralMeasure hT
  let _ : MeasureTheory.IsProbabilityMeasure ν := instIsProbabilityMeasureVacuumSpectralMeasure hT
  obtain ⟨K₁, hK₁, hK₁0⟩ := hcomp
  obtain ⟨K₂, hK₂, hK₂0⟩ := exists_isCompact_compl_null_vacuumSpectralMeasure hT
  obtain ⟨M, _, hKM⟩ := (hK₁.union hK₂).isBounded.subset_closedBall_lt 0 (0 : ℝ)
  rw [Real.closedBall_eq_Icc, zero_sub, zero_add] at hKM
  let S : Set ℝ := Set.Icc (-M) M
  have hμS : μ Sᶜ = 0 :=
    MeasureTheory.measure_mono_null (Set.compl_subset_compl.mpr
      (Set.subset_union_left.trans hKM)) hK₁0
  have hνS : ν Sᶜ = 0 :=
    MeasureTheory.measure_mono_null (Set.compl_subset_compl.mpr
      (Set.subset_union_right.trans hKM)) hK₂0
  have hS_comp : IsCompact S := isCompact_Icc
  refine MeasureTheory.Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_
  have hpoly_eq : ∀ p : Polynomial ℝ, ∫ x, p.eval x ∂μ = ∫ x, p.eval x ∂ν := by
    intro p
    have hint_μ : ∀ k ∈ Finset.range (p.natDegree + 1),
        MeasureTheory.Integrable (fun x : ℝ ↦ p.coeff k * x ^ k) μ := fun k _ ↦
      (integrable_continuous_of_isCompact_compl_null hS_comp hμS (continuous_pow k)).const_mul _
    have hint_ν : ∀ k ∈ Finset.range (p.natDegree + 1),
        MeasureTheory.Integrable (fun x : ℝ ↦ p.coeff k * x ^ k) ν := fun k _ ↦
      (integrable_continuous_of_isCompact_compl_null hS_comp hνS (continuous_pow k)).const_mul _
    have hp_eq : (fun x : ℝ ↦ p.eval x) =
        fun x : ℝ ↦ ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * x ^ k := by
      ext x
      simp [Polynomial.eval_eq_sum_range, mul_comm]
    rw [hp_eq, MeasureTheory.integral_finsetSum _ hint_μ,
      MeasureTheory.integral_finsetSum _ hint_ν]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      hmom k, integral_pow_vacuumSpectralMeasure hT k]
  have hclose : ∀ δ > 0, |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ δ := by
    intro δ hδ
    have hC_pos : 0 < μ.real Set.univ + ν.real Set.univ + 1 := by positivity
    let ε := δ / (μ.real Set.univ + ν.real Set.univ + 1)
    have hε : 0 < ε := div_pos hδ hC_pos
    obtain ⟨p, hp⟩ :=
      exists_polynomial_near_of_continuousOn (-M) M f f.continuous.continuousOn ε hε
    have hp_int_μ : MeasureTheory.Integrable (fun x : ℝ ↦ p.eval x) μ :=
      integrable_continuous_of_isCompact_compl_null hS_comp hμS p.continuous
    have hp_int_ν : MeasureTheory.Integrable (fun x : ℝ ↦ p.eval x) ν :=
      integrable_continuous_of_isCompact_compl_null hS_comp hνS p.continuous
    have hf_μ : |∫ x, f x ∂μ - ∫ x, p.eval x ∂μ| ≤ ε * μ.real Set.univ := by
      rw [← MeasureTheory.integral_sub f.integrable hp_int_μ, ← Real.norm_eq_abs]
      refine MeasureTheory.norm_integral_le_of_norm_le_const ?_
      filter_upwards [MeasureTheory.mem_ae_iff.mpr hμS] with x hx
      simpa [Real.norm_eq_abs, abs_sub_comm] using (hp x hx).le
    have hf_ν : |∫ x, f x ∂ν - ∫ x, p.eval x ∂ν| ≤ ε * ν.real Set.univ := by
      rw [← MeasureTheory.integral_sub f.integrable hp_int_ν, ← Real.norm_eq_abs]
      refine MeasureTheory.norm_integral_le_of_norm_le_const ?_
      filter_upwards [MeasureTheory.mem_ae_iff.mpr hνS] with x hx
      simpa [Real.norm_eq_abs, abs_sub_comm] using (hp x hx).le
    calc
      |∫ x, f x ∂μ - ∫ x, f x ∂ν|
        = |(∫ x, f x ∂μ - ∫ x, p.eval x ∂μ) - (∫ x, f x ∂ν - ∫ x, p.eval x ∂ν)| := by
          rw [hpoly_eq p]; ring_nf
      _ ≤ |∫ x, f x ∂μ - ∫ x, p.eval x ∂μ| + |∫ x, f x ∂ν - ∫ x, p.eval x ∂ν| :=
          abs_sub _ _
      _ ≤ ε * μ.real Set.univ + ε * ν.real Set.univ := add_le_add hf_μ hf_ν
      _ ≤ ε * (μ.real Set.univ + ν.real Set.univ + 1) := by nlinarith [hε.le]
      _ = δ := div_mul_cancel₀ δ hC_pos.ne'
  refine le_antisymm ?_ ?_
  · refine le_iff_forall_pos_le_add.mpr fun δ hδ ↦ ?_
    linarith [(abs_le.mp (hclose δ hδ)).2]
  · refine le_iff_forall_pos_le_add.mpr fun δ hδ ↦ ?_
    linarith [(abs_le.mp (hclose δ hδ)).1]

private lemma exists_isCompact_compl_null_conv {μ ν : MeasureTheory.Measure ℝ}
    [MeasureTheory.IsFiniteMeasure ν]
    (hμ : ∃ K : Set ℝ, IsCompact K ∧ μ Kᶜ = 0)
    (hν : ∃ K : Set ℝ, IsCompact K ∧ ν Kᶜ = 0) :
    ∃ K : Set ℝ, IsCompact K ∧ (μ ∗ ν) Kᶜ = 0 := by
  obtain ⟨K₁, hK₁, hK₁0⟩ := hμ
  obtain ⟨K₂, hK₂, hK₂0⟩ := hν
  let K : Set ℝ := (fun p : ℝ × ℝ ↦ p.1 + p.2) '' (K₁ ×ˢ K₂)
  refine ⟨K, (hK₁.prod hK₂).image continuous_add, ?_⟩
  rw [MeasureTheory.Measure.conv, MeasureTheory.Measure.map_apply continuous_add.measurable
    ((hK₁.prod hK₂).image continuous_add).isClosed.measurableSet.compl]
  have hsub : (fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' Kᶜ ⊆
      (K₁ᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ K₂ᶜ) := by
    rintro ⟨x, y⟩ hxy
    by_contra hnot
    simp only [Set.mem_union, Set.mem_prod, Set.mem_compl_iff, Set.mem_univ, and_true, true_and,
      not_or, not_not] at hnot
    exact hxy ⟨(x, y), hnot, rfl⟩
  refine MeasureTheory.measure_mono_null hsub (MeasureTheory.measure_union_null ?_ ?_)
  · rw [MeasureTheory.Measure.prod_prod, hK₁0, zero_mul]
  · rw [MeasureTheory.Measure.prod_prod, hK₂0, mul_zero]

private lemma integral_pow_conv {μ ν : MeasureTheory.Measure ℝ}
    [MeasureTheory.IsFiniteMeasure μ] [MeasureTheory.IsFiniteMeasure ν]
    (hμ : ∃ K : Set ℝ, IsCompact K ∧ μ Kᶜ = 0)
    (hν : ∃ K : Set ℝ, IsCompact K ∧ ν Kᶜ = 0) (k : ℕ) :
    ∫ t, t ^ k ∂(μ ∗ ν) =
      ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) * (∫ x, x ^ j ∂μ) * (∫ y, y ^ (k - j) ∂ν) := by
  obtain ⟨K₁, hK₁, hK₁0⟩ := hμ
  obtain ⟨K₂, hK₂, hK₂0⟩ := hν
  obtain ⟨K, hK, hK0⟩ := exists_isCompact_compl_null_conv ⟨K₁, hK₁, hK₁0⟩ ⟨K₂, hK₂, hK₂0⟩
  have hint_conv : MeasureTheory.Integrable (fun t : ℝ ↦ t ^ k) (μ ∗ ν) :=
    integrable_continuous_of_isCompact_compl_null hK hK0 (continuous_pow k)
  rw [MeasureTheory.integral_conv hint_conv]
  have hy_int : ∀ (x : ℝ) (j : ℕ), MeasureTheory.Integrable
      (fun y : ℝ ↦ x ^ j * y ^ (k - j) * (k.choose j : ℝ)) ν := fun x j ↦
    ((integrable_continuous_of_isCompact_compl_null hK₂ hK₂0
      (continuous_pow (k - j))).const_mul (x ^ j)).mul_const _
  have hinner : (fun x : ℝ ↦ ∫ y, (x + y) ^ k ∂ν) =
      fun x : ℝ ↦ ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) * (∫ y, y ^ (k - j) ∂ν) * x ^ j := by
    ext x
    simp_rw [add_pow]
    rw [MeasureTheory.integral_finsetSum _ (fun j _ ↦ hy_int x j)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [MeasureTheory.integral_mul_const, MeasureTheory.integral_const_mul]
    ring
  rw [hinner]
  have hx_int : ∀ j ∈ Finset.range (k + 1), MeasureTheory.Integrable
      (fun x : ℝ ↦ (k.choose j : ℝ) * (∫ y, y ^ (k - j) ∂ν) * x ^ j) μ := fun j _ ↦
    (integrable_continuous_of_isCompact_compl_null hK₁ hK₁0 (continuous_pow j)).const_mul _
  rw [MeasureTheory.integral_finsetSum _ hx_int]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [MeasureTheory.integral_const_mul]
  ring

/-- The vacuum spectral measure of the Hamiltonian on $L' \times L''$ is the convolution of the
vacuum spectral measures of $L'$ and $L''$:
$\mu_{L' \times L''} = \mu_{L'} \ast \mu_{L''}$. -/
theorem latticeVacuumMeasure_prod_eq_conv (L' L'' : Type*)
    [Lattice L'] [BoundedOrder L'] [Fintype L']
    [Lattice L''] [BoundedOrder L''] [Fintype L''] :
    latticeVacuumMeasure (L' × L'') =
      MeasureTheory.Measure.conv (latticeVacuumMeasure L') (latticeVacuumMeasure L'') := by
  have hK' := exists_isCompact_compl_null_vacuumSpectralMeasure (isSymmetric_hamiltonian L')
  have hK'' := exists_isCompact_compl_null_vacuumSpectralMeasure (isSymmetric_hamiltonian L'')
  refine (eq_vacuumSpectralMeasure_of_moments (isSymmetric_hamiltonian (L' × L''))
    (exists_isCompact_compl_null_conv hK' hK'') fun k ↦ ?_).symm
  rw [integral_pow_conv hK' hK'' k]
  have hbot : (⊥ : L' × L'') = ((⊥ : L'), (⊥ : L'')) := rfl
  rw [hbot, inner_hamiltonian_prod_pow]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_pow_vacuumSpectralMeasure (isSymmetric_hamiltonian L') j,
    integral_pow_vacuumSpectralMeasure (isSymmetric_hamiltonian L'') (k - j)]

end VacuumSpectralMeasure

/-! ### 5. Rank-One Boolean Benchmark and Convolution Check -/

section BooleanBenchmark

private lemma hamiltonian_bool_false :
    hamiltonian Bool (basisVec false) = (1 / 2 : ℝ) • basisVec true := by
  have hatoms : atomsFinset Bool = {true} := by
    ext a
    cases a <;> simp [mem_atomsFinset, IsAtom]
  have hL_false : creationOp true (basisVec false) = basisVec true := by
    classical
    simp
  have hL_adj_false : LinearMap.adjoint (creationOp true) (basisVec false) = 0 := by
    rw [← sum_inner_basisVec (LinearMap.adjoint (creationOp true) (basisVec false))]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    rw [LinearMap.adjoint_inner_right, creationOp_basisVec]
    cases x <;> simp
  rw [hamiltonian_def, hatoms, Finset.sum_singleton, atomHamiltonian_def,
    LinearMap.smul_apply, LinearMap.add_apply, hL_false, hL_adj_false, add_zero]

private lemma hamiltonian_bool_true :
    hamiltonian Bool (basisVec true) = (1 / 2 : ℝ) • basisVec false := by
  have hatoms : atomsFinset Bool = {true} := by
    ext a
    cases a <;> simp [mem_atomsFinset, IsAtom]
  have hL_true : creationOp true (basisVec true) = 0 := by
    classical
    simp
  have hL_adj_true : LinearMap.adjoint (creationOp true) (basisVec true) = basisVec false := by
    rw [← sum_inner_basisVec (LinearMap.adjoint (creationOp true) (basisVec true))]
    rw [Finset.sum_eq_single false]
    · rw [LinearMap.adjoint_inner_right, creationOp_basisVec]
      simp
    · intro x _ hx
      cases x
      · exact (hx rfl).elim
      · rw [LinearMap.adjoint_inner_right, creationOp_basisVec]
        simp
    · simp
  rw [hamiltonian_def, hatoms, Finset.sum_singleton, atomHamiltonian_def,
    LinearMap.smul_apply, LinearMap.add_apply, hL_true, hL_adj_true, zero_add]

private lemma hamiltonian_bool_pow (k : ℕ) :
    (hamiltonian Bool ^ k) (basisVec false) =
      if Even k then (1 / 2 : ℝ) ^ k • basisVec false else (1 / 2 : ℝ) ^ k • basisVec true := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, ih]
    by_cases hm : Even m
    · have hodd : ¬ Even (m + 1) := by simpa [Nat.even_add_one] using hm
      simp only [hm, ↓reduceIte, hodd, map_smul, hamiltonian_bool_false, smul_smul, pow_succ',
        mul_comm]
    · have heven : Even (m + 1) := by simpa [Nat.even_add_one] using hm
      simp only [hm, ↓reduceIte, heven, map_smul, hamiltonian_bool_true, smul_smul, pow_succ',
        mul_comm]

/-- On the rank-$1$ Boolean lattice `Bool`, the vacuum spectral measure is the symmetric Bernoulli
measure $\frac{1}{2}\delta_{-1/2} + \frac{1}{2}\delta_{1/2}$. -/
theorem latticeVacuumMeasure_bool :
    latticeVacuumMeasure Bool =
      (ENNReal.ofReal (1 / 2 : ℝ)) • MeasureTheory.Measure.dirac (-1 / 2 : ℝ) +
        (ENNReal.ofReal (1 / 2 : ℝ)) • MeasureTheory.Measure.dirac (1 / 2 : ℝ) := by
  let μ : MeasureTheory.Measure ℝ :=
    (ENNReal.ofReal (1 / 2 : ℝ)) • MeasureTheory.Measure.dirac (-1 / 2 : ℝ) +
      (ENNReal.ofReal (1 / 2 : ℝ)) • MeasureTheory.Measure.dirac (1 / 2 : ℝ)
  have hfin : MeasureTheory.IsFiniteMeasure μ := by
    refine ⟨?_⟩
    simp [μ, ENNReal.add_lt_top]
  have hcomp : ∃ K : Set ℝ, IsCompact K ∧ μ Kᶜ = 0 := by
    refine ⟨{-1 / 2, 1 / 2}, Set.Finite.isCompact (by simp), ?_⟩
    simp [μ]
  refine (eq_vacuumSpectralMeasure_of_moments (isSymmetric_hamiltonian Bool) hcomp fun k ↦ ?_).symm
  have hint₁ : MeasureTheory.Integrable (fun t : ℝ ↦ t ^ k)
      ((ENNReal.ofReal (1 / 2 : ℝ)) • MeasureTheory.Measure.dirac (-1 / 2 : ℝ)) :=
    (MeasureTheory.integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  have hint₂ : MeasureTheory.Integrable (fun t : ℝ ↦ t ^ k)
      ((ENNReal.ofReal (1 / 2 : ℝ)) • MeasureTheory.Measure.dirac (1 / 2 : ℝ)) :=
    (MeasureTheory.integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  have hlhs : ∫ t, t ^ k ∂μ = (1 / 2 : ℝ) * ((-1 / 2 : ℝ) ^ k + (1 / 2 : ℝ) ^ k) := by
    simp only [μ, MeasureTheory.integral_add_measure hint₁ hint₂,
      MeasureTheory.integral_smul_measure, MeasureTheory.integral_dirac, smul_eq_mul,
      ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 1 / 2)]
    ring
  have hrhs : inner ℝ (basisVec (⊥ : Bool)) ((hamiltonian Bool ^ k) (basisVec (⊥ : Bool))) =
      if Even k then (1 / 2 : ℝ) ^ k else 0 := by
    change inner ℝ (basisVec false) ((hamiltonian Bool ^ k) (basisVec false)) = _
    rw [hamiltonian_bool_pow k]
    split_ifs <;> simp [inner_smul_right, inner_basisVec]
  rw [hlhs, hrhs]
  by_cases hk : Even k
  · obtain ⟨m, rfl⟩ := hk
    have hpow : (-1 / 2 : ℝ) ^ (m + m) = (1 / 2 : ℝ) ^ (m + m) := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, neg_pow,
        Even.neg_one_pow ⟨m, rfl⟩, one_mul]
    simp [hpow, Even.add_self]
    ring
  · have hodd : Odd k := Nat.not_even_iff_odd.mp hk
    have hpow : (-1 / 2 : ℝ) ^ k = -((1 / 2 : ℝ) ^ k) := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Odd.neg_pow hodd]
    simp [hk, hpow]

/-- On `Bool × Bool` ($B_2 = B_1 \times B_1$), the vacuum spectral measure is the binomial
convolution $\frac{1}{4}\delta_{-1} + \frac{1}{2}\delta_0 + \frac{1}{4}\delta_1$. -/
theorem latticeVacuumMeasure_bool_prod :
    latticeVacuumMeasure (Bool × Bool) =
      (ENNReal.ofReal (1 / 4 : ℝ)) • MeasureTheory.Measure.dirac (-1 : ℝ) +
        (ENNReal.ofReal (1 / 2 : ℝ)) • MeasureTheory.Measure.dirac (0 : ℝ) +
        (ENNReal.ofReal (1 / 4 : ℝ)) • MeasureTheory.Measure.dirac (1 : ℝ) := by
  rw [latticeVacuumMeasure_prod_eq_conv, latticeVacuumMeasure_bool]
  rw [MeasureTheory.Measure.add_conv, MeasureTheory.Measure.conv_add,
    MeasureTheory.Measure.conv_add]
  simp only [MeasureTheory.Measure.conv_smul_left, MeasureTheory.Measure.conv_smul_right,
    MeasureTheory.Measure.dirac_conv_dirac, smul_smul,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  norm_num
  have h1 : (ENNReal.ofReal (1 / 4 : ℝ)) • MeasureTheory.Measure.dirac (0 : ℝ) +
      (ENNReal.ofReal (1 / 4 : ℝ)) • MeasureTheory.Measure.dirac (0 : ℝ) =
      (ENNReal.ofReal (1 / 2 : ℝ)) • MeasureTheory.Measure.dirac (0 : ℝ) := by
    rw [← add_smul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  rw [add_assoc, add_assoc]
  conv_lhs =>
    arg 2
    rw [← add_assoc, h1]

end BooleanBenchmark

end Papers.arxiv_2603_24949
