module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trajano Pires da Nóbrega Neto, Antonio
   Aparecido de Andrade, Jéfferson Luiz Rocha Bastos, Robson Ricardo de Araujo, José Carmelo
   Interlando, "Algebraic Lattices Arising from Congruence Submodules in Subfields of $p$-th
   Cyclotomic Fields", arXiv:2608.17056 (v1), https://arxiv.org/abs/2608.17056v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Geometry.SpherePacking.LowDimOptimality
public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Papers.arxiv_2608_17056.TraceForm

import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.RingTheory.Trace.Basic
import TauCeti.Algebra.Module.ZLattice.Basic

/-!
# Canonical Embeddings and Center Density of Algebraic Lattices

This module formalizes the first part of Section 4 of *Algebraic Lattices
Arising from Congruence Submodules in Subfields of $p$-th Cyclotomic Fields* (`arXiv:2608.17056v1`),
covering the real/complex dichotomy, the canonical Euclidean embedding, discreteness, covolume,
and the general center density identity. Exact cyclotomic subfield
discriminants and coordinate quadratic forms follow in `SubfieldDiscriminant`.

## Main declarations

- `Papers.arxiv_2608_17056.isTotallyReal_of_even`,
  `Papers.arxiv_2608_17056.even_finrank_of_odd`,
  `Papers.arxiv_2608_17056.isTotallyComplex_of_odd`,
  `Papers.arxiv_2608_17056.isTotallyReal_or_isTotallyComplex`,
  `Papers.arxiv_2608_17056.isTotallyReal_or_isTotallyComplex_of_conj`,
  `Papers.arxiv_2608_17056.nrComplexPlaces_subfield_eq_zero`,
  `Papers.arxiv_2608_17056.two_mul_nrComplexPlaces_subfield`.
- `Papers.arxiv_2608_17056.canonicalEmbedding`,
  `Papers.arxiv_2608_17056.canonicalEmbedding_injective`,
  `Papers.arxiv_2608_17056.canonicalLattice`,
  `Papers.arxiv_2608_17056.canonicalLattice_def`,
  `Papers.arxiv_2608_17056.mem_canonicalLattice_iff`,
  `Papers.arxiv_2608_17056.inner_canonicalEmbedding_of_isTotallyReal`,
  `Papers.arxiv_2608_17056.norm_sq_canonicalEmbedding_of_isTotallyReal`,
  `Papers.arxiv_2608_17056.inner_canonicalEmbedding_of_isTotallyComplex`,
  `Papers.arxiv_2608_17056.norm_sq_canonicalEmbedding_of_isTotallyComplex`,
  `Papers.arxiv_2608_17056.exists_linearIsometryEquiv_of_isTotallyReal`,
  `Papers.arxiv_2608_17056.exists_linearIsometryEquiv_of_fin_two_complex`.
- `Papers.arxiv_2608_17056.discreteTopology_canonicalLattice`,
  `Papers.arxiv_2608_17056.isZLattice_canonicalLattice`,
  `Papers.arxiv_2608_17056.covolume_canonicalLattice`,
  `Papers.arxiv_2608_17056.generalTraceFormMin`,
  `Papers.arxiv_2608_17056.generalTraceFormMin_def`,
  `Papers.arxiv_2608_17056.generalTraceFormMin_pos`,
  `Papers.arxiv_2608_17056.le_generalTraceFormMin_iff`,
  `Papers.arxiv_2608_17056.minNorm_sq_canonicalLattice_of_isTotallyReal`,
  `Papers.arxiv_2608_17056.minNorm_sq_canonicalLattice_of_isTotallyComplex`,
  `Papers.arxiv_2608_17056.centerDensity_canonicalLattice_eq`,
  `Papers.arxiv_2608_17056.traceFormMin`,
  `Papers.arxiv_2608_17056.traceFormMin_def`,
  `Papers.arxiv_2608_17056.traceFormMin_pos`,
  `Papers.arxiv_2608_17056.le_traceFormMin_iff`,
  `Papers.arxiv_2608_17056.centerDensity_canonicalLattice_subfield_eq`.

## Source correspondence

Corresponds to Section 4 of `first-paper_versao_17_ago.tex`
(`arXiv:2608.17056v1`):
- Real and complex embeddings and dichotomy: `isTotallyReal_or_isTotallyComplex_of_conj`,
  `isTotallyReal_of_even`, `isTotallyComplex_of_odd`, `isTotallyReal_or_isTotallyComplex`.
- Canonical Euclidean embedding and norm squared: `canonicalEmbedding`, `canonicalLattice`,
  `norm_sq_canonicalEmbedding_of_isTotallyReal`, `norm_sq_canonicalEmbedding_of_isTotallyComplex`,
  `inner_canonicalEmbedding_of_isTotallyReal`, `inner_canonicalEmbedding_of_isTotallyComplex`.
- Equation (3) (`first-paper_versao_17_ago.tex:223`): `covolume_canonicalLattice`,
  `generalTraceFormMin`, `centerDensity_canonicalLattice_eq`, `traceFormMin`,
  `centerDensity_canonicalLattice_subfield_eq`.

## Formalization Notes

None.
-/

public section

open Algebra IntermediateField IsCyclotomicExtension MeasureTheory Module NumberField
open scoped RealInnerProductSpace

namespace Papers.arxiv_2608_17056

section SignatureDichotomy

variable {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] [NumberField L]
  [hL : IsCyclotomicExtension {p} ℚ L]

private lemma exists_primitive_root_mod' (q : ℕ) [Fact q.Prime] :
    ∃ u : ℕ, orderOf (u : ZMod q) = q - 1 := by
  obtain ⟨u0, hu0⟩ := (@ZMod.isCyclic_units_prime q Fact.out).exists_generator
  refine ⟨(u0 : ZMod q).val, ?_⟩
  rw [ZMod.natCast_zmod_val, ← Units.coeHom_apply u0,
    orderOf_injective (Units.coeHom (ZMod q)) Units.coeHom_injective,
    (ZMod.orderOf_eq_pred_iff_zpowers_eq_top u0).mpr]
  ext x; simpa using hu0 x

include hL in
/-- If $p = 2$ or $[L : K] = (p - 1) / [K : \mathbb{Q}]$ is even, then $K \subseteq L$ is totally
real. -/
theorem isTotallyReal_of_even (K : IntermediateField ℚ L)
    (heven : p = 2 ∨ Even ((p - 1) / Module.finrank ℚ K)) : IsTotallyReal K := by
  refine ⟨fun w ↦ ?_⟩
  rw [InfinitePlace.isReal_iff, ComplexEmbedding.isReal_iff]
  ext x
  rw [ComplexEmbedding.conjugate_coe_eq, ← complexEmbedding_conjSubfield p K w.embedding x,
    conjSubfield_eq_one_of_even p K heven, AlgEquiv.one_apply]

include hL in
/-- If $p \ne 2$ and $[L : K] = (p - 1) / [K : \mathbb{Q}]$ is odd, then $[K : \mathbb{Q}]$ is
even. -/
theorem even_finrank_of_odd (K : IntermediateField ℚ L) (hp2 : p ≠ 2)
    (hodd : Odd ((p - 1) / Module.finrank ℚ K)) : Even (Module.finrank ℚ K) := by
  have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp2
  have hrs : (p - 1) / Module.finrank ℚ K * Module.finrank ℚ K = p - 1 :=
    Nat.div_mul_cancel (finrank_subfield_dvd (p := p) K)
  rcases Nat.even_or_odd (Module.finrank ℚ K) with hs | hs
  · exact hs
  · exfalso
    have hmul : Odd ((p - 1) / Module.finrank ℚ K * Module.finrank ℚ K) := hodd.mul hs
    rw [hrs] at hmul
    obtain ⟨m, hm⟩ := hp_odd
    exact (Nat.not_even_iff_odd.mpr hmul) ⟨m, by omega⟩

include hL in
/-- If $p \ne 2$ and $[L : K] = (p - 1) / [K : \mathbb{Q}]$ is odd, then $K \subseteq L$ is totally
complex. -/
theorem isTotallyComplex_of_odd (K : IntermediateField ℚ L) (hp2 : p ≠ 2)
    (hodd : Odd ((p - 1) / Module.finrank ℚ K)) : IsTotallyComplex K := by
  have : FiniteDimensional ℚ L := IsCyclotomicExtension.finiteDimensional {p} ℚ L
  have : FiniteDimensional ℚ K := Module.Finite.left ℚ K L
  obtain ⟨u, hu⟩ := exists_primitive_root_mod' p
  have hs_even := even_finrank_of_odd K hp2 hodd
  obtain ⟨h, hh⟩ := hs_even
  have hs_pos : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hh_pos : 0 < h := by omega
  have hlt : Module.finrank ℚ K / 2 < Module.finrank ℚ K := by omega
  have hhalf_pos : 0 < Module.finrank ℚ K / 2 := by omega
  have hne_one : thetaGen K u hu ^ (Module.finrank ℚ K / 2) ≠ 1 := by
    intro h1
    have hdvd := orderOf_dvd_iff_pow_eq_one.mpr h1
    rw [orderOf_thetaGen K u hu] at hdvd
    exact Nat.not_dvd_of_pos_of_lt hhalf_pos hlt hdvd
  refine ⟨fun w ↦ ?_⟩
  rw [InfinitePlace.isComplex_iff, ComplexEmbedding.isReal_iff]
  intro hreal
  apply hne_one
  rw [← conjSubfield_eq_thetaGen_pow_of_odd p K hp2 hodd u hu]
  refine AlgEquiv.ext fun x ↦ ?_
  rw [AlgEquiv.one_apply]
  apply w.embedding.injective
  have hc := congrArg (fun f : K →+* ℂ ↦ f x) hreal
  dsimp only [ComplexEmbedding.conjugate_coe_eq] at hc
  rw [complexEmbedding_conjSubfield p K w.embedding x]
  exact hc

end SignatureDichotomy

/-- Every intermediate field $K \subseteq L$ of a $p$-th cyclotomic field is either totally real
or totally complex. -/
theorem isTotallyReal_or_isTotallyComplex (p : ℕ) [Fact p.Prime] {L : Type*} [Field L]
    [NumberField L] [IsCyclotomicExtension {p} ℚ L] (K : IntermediateField ℚ L) :
    IsTotallyReal K ∨ IsTotallyComplex K := by
  by_cases hp2 : p = 2
  · exact Or.inl (isTotallyReal_of_even K (Or.inl hp2))
  · rcases Nat.even_or_odd ((p - 1) / Module.finrank ℚ K) with heven | hodd
    · exact Or.inl (isTotallyReal_of_even K (Or.inr heven))
    · exact Or.inr (isTotallyComplex_of_odd K hp2 hodd)

section SignatureCounts

variable {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] [NumberField L]
  [hL : IsCyclotomicExtension {p} ℚ L]

include hL in
/-- When $p = 2$ or $[L : K]$ is even, $K$ has zero complex places. -/
theorem nrComplexPlaces_subfield_eq_zero (K : IntermediateField ℚ L)
    (heven : p = 2 ∨ Even ((p - 1) / Module.finrank ℚ K)) :
    InfinitePlace.nrComplexPlaces K = 0 := by
  have := isTotallyReal_of_even K heven
  exact IsTotallyReal.nrComplexPlaces_eq_zero K

include hL in
/-- When $p \ne 2$ and $[L : K]$ is odd, $2 \cdot r_2(K) = [K : \mathbb{Q}]$. -/
theorem two_mul_nrComplexPlaces_subfield (K : IntermediateField ℚ L) (hp2 : p ≠ 2)
    (hodd : Odd ((p - 1) / Module.finrank ℚ K)) :
    2 * InfinitePlace.nrComplexPlaces K = Module.finrank ℚ K := by
  have := isTotallyComplex_of_odd K hp2 hodd
  exact (IsTotallyComplex.finrank K).symm

end SignatureCounts

section CanonicalEmbeddingSection

@[instance_reducible] private noncomputable def decPredIsReal (K : Type*) [Field K] :
    DecidablePred (InfinitePlace.IsReal (K := K)) :=
  Classical.decPred _

@[instance_reducible] private noncomputable def decPredIsComplex (K : Type*) [Field K] :
    DecidablePred (InfinitePlace.IsComplex (K := K)) :=
  Classical.decPred _

@[instance_reducible] private noncomputable def decEqMixedIndex (K : Type*) [Field K] :
    DecidableEq (mixedEmbedding.index K) :=
  Classical.decEq _

attribute [local instance] decPredIsReal decPredIsComplex decEqMixedIndex

private lemma finrank_mixedIndex (K : Type*) [Field K] [NumberField K] :
    Fintype.card (mixedEmbedding.index K) = Module.finrank ℚ K := by
  rw [← Module.finrank_eq_card_basis (mixedEmbedding.stdBasis K), mixedEmbedding.finrank]

private noncomputable def indexEquivFin (K : Type*) [Field K] [NumberField K] :
    mixedEmbedding.index K ≃ Fin (Module.finrank ℚ K) :=
  Fintype.equivFinOfCardEq (finrank_mixedIndex K)

/-- The canonical Euclidean embedding $\sigma : K \to \mathbb{R}^n$ of a number field $K$ of degree
$n = [K : \mathbb{Q}]$, sending $x \in K$ to its real embeddings and real/imaginary parts of its
complex embeddings in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def canonicalEmbedding (K : Type*) [Field K] [NumberField K] :
    K →ₗ[ℚ] EuclideanSpace ℝ (Fin (Module.finrank ℚ K)) :=
  let b := (mixedEmbedding.euclidean.stdOrthonormalBasis K).reindex (indexEquivFin K)
  (b.repr.toLinearMap.restrictScalars ℚ).comp
    (((mixedEmbedding.euclidean.toMixed K).symm.toLinearMap.restrictScalars ℚ).comp
      (mixedEmbedding K).toRatAlgHom.toLinearMap)

private lemma canonicalEmbedding_apply (K : Type*) [Field K] [NumberField K] (x : K) :
    canonicalEmbedding K x =
      ((mixedEmbedding.euclidean.stdOrthonormalBasis K).reindex (indexEquivFin K)).repr
        ((mixedEmbedding.euclidean.toMixed K).symm (mixedEmbedding K x)) :=
  rfl

/-- `canonicalEmbedding K` is injective. -/
theorem canonicalEmbedding_injective (K : Type*) [Field K] [NumberField K] :
    Function.Injective (canonicalEmbedding K) := by
  intro x y hxy
  have h1 : (mixedEmbedding.euclidean.toMixed K).symm (mixedEmbedding K x) =
      (mixedEmbedding.euclidean.toMixed K).symm (mixedEmbedding K y) :=
    ((mixedEmbedding.euclidean.stdOrthonormalBasis K).reindex (indexEquivFin K)).repr.injective
      hxy
  have h2 := (mixedEmbedding.euclidean.toMixed K).symm.injective h1
  exact mixedEmbedding_injective K h2

/-- The algebraic lattice $\sigma(\mathcal{M}) \le \mathbb{R}^n$ obtained as the image of a
$\mathbb{Z}$-submodule $\mathcal{M} \le \mathcal{O}_K$ under `canonicalEmbedding`. -/
@[expose] noncomputable def canonicalLattice (K : Type*) [Field K] [NumberField K]
    (M : Submodule ℤ (𝓞 K)) : Submodule ℤ (EuclideanSpace ℝ (Fin (Module.finrank ℚ K))) :=
  M.map ((canonicalEmbedding K).restrictScalars ℤ ∘ₗ
    (IsScalarTower.toAlgHom ℤ (𝓞 K) K).toLinearMap)

/-- Unfolding identity for `canonicalLattice`. -/
theorem canonicalLattice_def (K : Type*) [Field K] [NumberField K] (M : Submodule ℤ (𝓞 K)) :
    canonicalLattice K M = M.map ((canonicalEmbedding K).restrictScalars ℤ ∘ₗ
      (IsScalarTower.toAlgHom ℤ (𝓞 K) K).toLinearMap) := rfl

/-- Membership characterization for `canonicalLattice`. -/
@[simp]
theorem mem_canonicalLattice_iff {K : Type*} [Field K] [NumberField K]
    (M : Submodule ℤ (𝓞 K)) {v : EuclideanSpace ℝ (Fin (Module.finrank ℚ K))} :
    v ∈ canonicalLattice K M ↔ ∃ x ∈ M, canonicalEmbedding K (x : K) = v :=
  Submodule.mem_map

private lemma canonicalEmbedding_coord_eq_stdBasis_repr (K : Type*) [Field K] [NumberField K]
    (x : K) (c : mixedEmbedding.index K) :
    canonicalEmbedding K x (indexEquivFin K c) =
      (mixedEmbedding.stdBasis K).repr (mixedEmbedding K x) c := by
  rw [canonicalEmbedding_apply]
  have hreindex : ∀ (v : mixedEmbedding.euclidean.mixedSpace K),
      ((mixedEmbedding.euclidean.stdOrthonormalBasis K).reindex (indexEquivFin K)).repr v
        (indexEquivFin K c) =
      (mixedEmbedding.euclidean.stdOrthonormalBasis K).repr v c := fun v ↦ by
    rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply,
      OrthonormalBasis.reindex_apply, Equiv.symm_apply_apply]
  rw [hreindex]
  have hmap : ((mixedEmbedding.euclidean.stdOrthonormalBasis K).toBasis.map
      (mixedEmbedding.euclidean.toMixed K).toLinearEquiv).repr (mixedEmbedding K x) c =
      (mixedEmbedding.euclidean.stdOrthonormalBasis K).toBasis.repr
        ((mixedEmbedding.euclidean.toMixed K).symm (mixedEmbedding K x)) c := by
    rw [Basis.map_repr]
    rfl
  rw [mixedEmbedding.euclidean.stdOrthonormalBasis_map_eq K] at hmap
  exact hmap.symm

private lemma inner_canonicalEmbedding_eq_sum_places (K : Type*) [Field K] [NumberField K]
    (x y : K) :
    inner ℝ (canonicalEmbedding K x) (canonicalEmbedding K y) =
      (∑ w : {w : InfinitePlace K // InfinitePlace.IsReal w},
          InfinitePlace.embedding_of_isReal w.prop x *
            InfinitePlace.embedding_of_isReal w.prop y) +
        (∑ w : {w : InfinitePlace K // InfinitePlace.IsComplex w},
          ((w.val.embedding x).re * (w.val.embedding y).re +
            (w.val.embedding x).im * (w.val.embedding y).im)) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  simp only [Pi.star_apply, star_trivial]
  have hsum : (∑ i : Fin (Module.finrank ℚ K),
        canonicalEmbedding K y i * canonicalEmbedding K x i) =
      ∑ c : mixedEmbedding.index K,
        (mixedEmbedding.stdBasis K).repr (mixedEmbedding K x) c *
          (mixedEmbedding.stdBasis K).repr (mixedEmbedding K y) c := by
    rw [Fintype.sum_equiv (indexEquivFin K).symm
      (fun i ↦ canonicalEmbedding K y i * canonicalEmbedding K x i)
      (fun c ↦ (mixedEmbedding.stdBasis K).repr (mixedEmbedding K x) c *
        (mixedEmbedding.stdBasis K).repr (mixedEmbedding K y) c)
      (fun i ↦ by
        obtain ⟨c, rfl⟩ := (indexEquivFin K).surjective i
        rw [Equiv.symm_apply_apply, mul_comm,
          canonicalEmbedding_coord_eq_stdBasis_repr, canonicalEmbedding_coord_eq_stdBasis_repr])]
  rw [hsum, Fintype.sum_sum_type]
  congr 1
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [Fin.sum_univ_two]
  simp only [mixedEmbedding.stdBasis_apply_isComplex_fst,
    mixedEmbedding.stdBasis_apply_isComplex_snd,
    mixedEmbedding.mixedEmbedding_apply_isComplex]

private lemma trace_eq_sum_complexEmbeddings (K : Type*) [Field K] [NumberField K] (z : K) :
    ((Algebra.trace ℚ K z : ℚ) : ℂ) = ∑ φ : K →+* ℂ, φ z := by
  rw [← _root_.eq_ratCast (algebraMap ℚ ℂ), _root_.trace_eq_sum_embeddings (K := ℚ) (L := K) ℂ]
  exact Fintype.sum_equiv (RingHom.equivRatAlgHom K ℂ).symm _ _ fun _ ↦ rfl

/-- Inner product of canonical embeddings for a totally real number field $K$:
$\langle \sigma(x), \sigma(y) \rangle = \mathrm{Tr}_{K/\mathbb{Q}}(x y)$. -/
theorem inner_canonicalEmbedding_of_isTotallyReal (K : Type*) [Field K] [NumberField K]
    [IsTotallyReal K] (x y : K) :
    inner ℝ (canonicalEmbedding K x) (canonicalEmbedding K y) =
      (Algebra.trace ℚ K (x * y) : ℝ) := by
  have hinner := inner_canonicalEmbedding_eq_sum_places K x y
  have hempty : IsEmpty {w : InfinitePlace K // InfinitePlace.IsComplex w} :=
    ⟨fun w ↦ (InfinitePlace.not_isReal_iff_isComplex.mpr w.2) (IsTotallyReal.isReal w.1)⟩
  rw [Fintype.sum_empty (ι := {w : InfinitePlace K // InfinitePlace.IsComplex w}), add_zero]
    at hinner
  apply Complex.ofReal_injective
  rw [hinner, Complex.ofReal_sum]
  have htr := trace_eq_sum_complexEmbeddings K (x * y)
  have hcast : ((Algebra.trace ℚ K (x * y) : ℚ) : ℂ) =
      ((Algebra.trace ℚ K (x * y) : ℝ) : ℂ) := by simp
  rw [← hcast, htr]
  have heq : (∑ c : mixedEmbedding.index K, mixedEmbedding.indexEquiv K c (x * y)) =
      ∑ φ : K →+* ℂ, φ (x * y) :=
    Fintype.sum_equiv (mixedEmbedding.indexEquiv K) _ _ fun _ ↦ rfl
  rw [← heq, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Fintype.sum_empty (ι := {w : InfinitePlace K // InfinitePlace.IsComplex w}), add_zero]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [mixedEmbedding.indexEquiv_apply_isReal, map_mul, Complex.ofReal_mul,
    InfinitePlace.embedding_of_isReal_apply w.prop,
    InfinitePlace.embedding_of_isReal_apply w.prop]

/-- Squared norm of `canonicalEmbedding K x` when $K$ is totally real:
$\|\sigma(x)\|^2 = \mathrm{Tr}_{K/\mathbb{Q}}(x^2)$. -/
theorem norm_sq_canonicalEmbedding_of_isTotallyReal (K : Type*) [Field K] [NumberField K]
    [IsTotallyReal K] (x : K) :
    ‖canonicalEmbedding K x‖ ^ 2 = (Algebra.trace ℚ K (x ^ 2) : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, inner_canonicalEmbedding_of_isTotallyReal K x x, sq]

/-- Any algebraic number field $K$ admitting a ring endomorphism $\tau : K \to K$ satisfying
$\varphi(\tau(x)) = \overline{\varphi(x)}$ for every complex embedding $\varphi : K \to \mathbb{C}$
is either totally real or totally complex. -/
theorem isTotallyReal_or_isTotallyComplex_of_conj (K : Type*) [Field K] [NumberField K]
    (conj : K →+* K) (hconj : ∀ (φ : K →+* ℂ) (x : K), φ (conj x) = starRingEnd ℂ (φ x)) :
    IsTotallyReal K ∨ IsTotallyComplex K := by
  by_cases h : ∃ w : InfinitePlace K, InfinitePlace.IsReal w
  · obtain ⟨w₀, hw₀⟩ := h
    have hw₀_eq := ComplexEmbedding.isReal_iff.mp (InfinitePlace.isReal_iff.mp hw₀)
    have hfix : ∀ x : K, conj x = x := fun x ↦ w₀.embedding.injective <| by
      have hc := congrArg (fun f : K →+* ℂ ↦ f x) hw₀_eq
      dsimp only [ComplexEmbedding.conjugate_coe_eq] at hc
      rw [hconj w₀.embedding x, hc]
    refine Or.inl ⟨fun w ↦ InfinitePlace.isReal_iff.mpr (ComplexEmbedding.isReal_iff.mpr ?_)⟩
    ext x
    rw [ComplexEmbedding.conjugate_coe_eq, ← hconj w.embedding x, hfix x]
  · refine Or.inr ⟨fun w ↦ InfinitePlace.not_isReal_iff_isComplex.mp fun hw ↦ h ⟨w, hw⟩⟩

/-- Inner product of canonical embeddings for a totally complex number field $K$ equipped with a
conjugation endomorphism $\tau : K \to K$ commuting with every complex embedding:
$\langle \sigma(x), \sigma(y) \rangle = \frac{1}{2} \mathrm{Tr}_{K/\mathbb{Q}}(x \tau(y))$. -/
theorem inner_canonicalEmbedding_of_isTotallyComplex (K : Type*) [Field K] [NumberField K]
    [IsTotallyComplex K] (conj : K →+* K)
    (hconj : ∀ (φ : K →+* ℂ) (x : K), φ (conj x) = starRingEnd ℂ (φ x)) (x y : K) :
    inner ℝ (canonicalEmbedding K x) (canonicalEmbedding K y) =
      (1 / 2 : ℝ) * (Algebra.trace ℚ K (x * conj y) : ℝ) := by
  have hinner := inner_canonicalEmbedding_eq_sum_places K x y
  have hempty : IsEmpty {w : InfinitePlace K // InfinitePlace.IsReal w} :=
    ⟨fun w ↦ (InfinitePlace.not_isComplex_iff_isReal.mpr w.2) (IsTotallyComplex.isComplex w.1)⟩
  rw [Fintype.sum_empty (ι := {w : InfinitePlace K // InfinitePlace.IsReal w}), zero_add] at hinner
  apply Complex.ofReal_injective
  have h2 : (2 : ℂ) * (inner ℝ (canonicalEmbedding K x) (canonicalEmbedding K y) : ℂ) =
      ((Algebra.trace ℚ K (x * conj y) : ℝ) : ℂ) := by
    have htr := trace_eq_sum_complexEmbeddings K (x * conj y)
    have hcast : ((Algebra.trace ℚ K (x * conj y) : ℚ) : ℂ) =
        ((Algebra.trace ℚ K (x * conj y) : ℝ) : ℂ) := by simp
    rw [← hcast, htr]
    have heq : (∑ c : mixedEmbedding.index K,
          mixedEmbedding.indexEquiv K c (x * conj y)) =
        ∑ φ : K →+* ℂ, φ (x * conj y) :=
      Fintype.sum_equiv (mixedEmbedding.indexEquiv K) _ _ fun _ ↦ rfl
    rw [← heq, Fintype.sum_sum_type,
      Fintype.sum_empty (ι := {w : InfinitePlace K // InfinitePlace.IsReal w}), zero_add,
      Fintype.sum_prod_type, hinner, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Fin.sum_univ_two, mixedEmbedding.indexEquiv_apply_isComplex_fst,
      mixedEmbedding.indexEquiv_apply_isComplex_snd,
      ComplexEmbedding.conjugate_coe_eq, map_mul, hconj w.val.embedding]
    have hmul : w.val.embedding x * starRingEnd ℂ (w.val.embedding y) +
        starRingEnd ℂ (w.val.embedding x * starRingEnd ℂ (w.val.embedding y)) =
        (2 : ℂ) * ((w.val.embedding x).re * (w.val.embedding y).re +
          (w.val.embedding x).im * (w.val.embedding y).im : ℝ) := by
      apply Complex.ext <;> simp <;> ring
    exact hmul.symm
  calc (inner ℝ (canonicalEmbedding K x) (canonicalEmbedding K y) : ℂ)
      = (1 / 2 : ℂ) * ((2 : ℂ) *
          (inner ℝ (canonicalEmbedding K x) (canonicalEmbedding K y) : ℂ)) := by ring
    _ = (1 / 2 : ℂ) * ((Algebra.trace ℚ K (x * conj y) : ℝ) : ℂ) := by rw [h2]
    _ = (((1 / 2 : ℝ) * (Algebra.trace ℚ K (x * conj y) : ℝ) : ℝ) : ℂ) := by
        push_cast; ring

/-- Squared norm of `canonicalEmbedding K x` for a totally complex number field $K$ equipped with
a conjugation endomorphism $\tau : K \to K$ commuting with every complex embedding:
$\|\sigma(x)\|^2 = \frac{1}{2} \mathrm{Tr}_{K/\mathbb{Q}}(x \tau(x))$. -/
theorem norm_sq_canonicalEmbedding_of_isTotallyComplex (K : Type*) [Field K] [NumberField K]
    [IsTotallyComplex K] (conj : K →+* K)
    (hconj : ∀ (φ : K →+* ℂ) (x : K), φ (conj x) = starRingEnd ℂ (φ x)) (x : K) :
    ‖canonicalEmbedding K x‖ ^ 2 =
      (1 / 2 : ℝ) * (Algebra.trace ℚ K (x * conj x) : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, inner_canonicalEmbedding_of_isTotallyComplex K conj hconj x x]

private noncomputable def permuteEuclid {n : ℕ} (π : Fin n ≃ Fin n) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun v := WithLp.toLp 2 (fun i ↦ v (π i))
  invFun v := WithLp.toLp 2 (fun i ↦ v (π.symm i))
  left_inv v := by ext i; simp
  right_inv v := by ext i; simp
  map_add' u v := by ext i; simp
  map_smul' c v := by ext i; simp
  norm_map' v := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    exact Fintype.sum_equiv π (fun i ↦ ‖v (π i)‖ ^ 2) (fun j ↦ ‖v j‖ ^ 2) fun _ ↦ rfl

private lemma permuteEuclid_apply {n : ℕ} (π : Fin n ≃ Fin n)
    (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    permuteEuclid π v i = v (π i) := rfl

/-- Given any enumeration $\sigma : \mathrm{Fin}\,n \simeq (K \to+* \mathbb{C})$ of the embeddings
of a totally real number field $K$, there is a linear isometry equivalence of $\mathbb{R}^n$
intertwining `canonicalEmbedding K` with $x \mapsto (\mathfrak{R}(\sigma_i(x)))_i$. -/
theorem exists_linearIsometryEquiv_of_isTotallyReal (K : Type*) [Field K] [NumberField K]
    [IsTotallyReal K] (σ : Fin (Module.finrank ℚ K) ≃ (K →+* ℂ)) :
    ∃ U : EuclideanSpace ℝ (Fin (Module.finrank ℚ K)) ≃ₗᵢ[ℝ]
        EuclideanSpace ℝ (Fin (Module.finrank ℚ K)),
      ∀ x : K, U (canonicalEmbedding K x) = WithLp.toLp 2 (fun i ↦ (σ i x).re) := by
  let e := indexEquivFin K
  let embEquiv : mixedEmbedding.index K ≃ Fin (Module.finrank ℚ K) :=
    (mixedEmbedding.indexEquiv K).trans σ.symm
  let π : Fin (Module.finrank ℚ K) ≃ Fin (Module.finrank ℚ K) :=
    embEquiv.symm.trans e
  refine ⟨permuteEuclid π, fun x ↦ ?_⟩
  ext i
  rw [permuteEuclid_apply]
  have hpi : π i = e (embEquiv.symm i) := rfl
  rw [hpi, canonicalEmbedding_coord_eq_stdBasis_repr]
  cases hc : embEquiv.symm i with
  | inl w =>
    rw [mixedEmbedding.stdBasis_apply_isReal]
    have hσ : σ i = w.val.embedding := by
      have h1 : embEquiv (Sum.inl w) = i := by rw [← hc, Equiv.apply_symm_apply]
      have h2 := congrArg σ h1
      dsimp only [embEquiv, Equiv.trans_apply] at h2
      rw [Equiv.apply_symm_apply] at h2
      exact h2.symm
    dsimp only
    rw [hσ, mixedEmbedding.mixedEmbedding_apply_isReal,
      ← Complex.ofReal_re (InfinitePlace.embedding_of_isReal w.prop x),
      InfinitePlace.embedding_of_isReal_apply w.prop x]
  | inr wj =>
    exact absurd (IsTotallyReal.isReal wj.1.1) (InfinitePlace.not_isReal_iff_isComplex.mpr wj.1.2)

/-- For a totally complex number field $K$ of degree $2$, any complex embedding
$\varphi : K \to \mathbb{C}$ induces an isometric coordinate representation
$x \mapsto (\mathfrak{R}(\varphi(x)), \mathfrak{I}(\varphi(x)))$ of `canonicalEmbedding K`. -/
theorem exists_linearIsometryEquiv_of_fin_two_complex (K : Type*) [Field K] [NumberField K]
    [IsTotallyComplex K] (hdeg : Module.finrank ℚ K = 2) (φ : K →+* ℂ) :
    ∃ U : EuclideanSpace ℝ (Fin (Module.finrank ℚ K)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2),
      ∀ x : K, U (canonicalEmbedding K x) = WithLp.toLp 2 ![ (φ x).re, (φ x).im ] := by
  have hr2 : InfinitePlace.nrComplexPlaces K = 1 := by
    have h2 := IsTotallyComplex.finrank K
    omega
  have huniq : Unique {w : InfinitePlace K // InfinitePlace.IsComplex w} :=
    (Fintype.card_eq_one_iff_nonempty_unique.mp hr2).some
  let w0 : {w : InfinitePlace K // InfinitePlace.IsComplex w} := default
  let e0 : Fin 2 ≃ mixedEmbedding.index K :=
    { toFun := fun j ↦ Sum.inr (w0, j)
      invFun := fun c ↦ match c with
        | Sum.inl r => absurd (IsTotallyComplex.isComplex r.1)
            (InfinitePlace.not_isComplex_iff_isReal.mpr r.2)
        | Sum.inr (_, j) => j
      left_inv := fun _ ↦ rfl
      right_inv := fun c ↦ match c with
        | Sum.inl r => absurd (IsTotallyComplex.isComplex r.1)
            (InfinitePlace.not_isComplex_iff_isReal.mpr r.2)
        | Sum.inr (w, j) => by rw [Subsingleton.elim w w0] }
  let π : Fin 2 ≃ Fin (Module.finrank ℚ K) := e0.trans (indexEquivFin K)
  have hmk : InfinitePlace.mk φ = w0.1 :=
    congrArg Subtype.val (Subsingleton.elim ⟨InfinitePlace.mk φ, IsTotallyComplex.isComplex _⟩ w0)
  have hcases : w0.1.embedding = φ ∨ w0.1.embedding = ComplexEmbedding.conjugate φ := by
    rw [← hmk]
    exact InfinitePlace.embedding_mk_eq φ
  rcases hcases with hpos | hconj
  · refine ⟨⟨{ toFun := fun v ↦ WithLp.toLp 2 (fun j ↦ v (π j))
               invFun := fun v ↦ WithLp.toLp 2 (fun i ↦ v (π.symm i))
               left_inv := fun v ↦ by ext i; simp
               right_inv := fun v ↦ by ext j; simp
               map_add' := fun u v ↦ by ext j; simp
               map_smul' := fun c v ↦ by ext j; simp },
      fun v ↦ by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        congr 1
        exact Fintype.sum_equiv π (fun j ↦ ‖v (π j)‖ ^ 2) (fun i ↦ ‖v i‖ ^ 2) fun _ ↦ rfl⟩,
      fun x ↦ ?_⟩
    ext j
    have hpi : π j = indexEquivFin K (Sum.inr (w0, j)) := rfl
    dsimp
    rw [hpi, canonicalEmbedding_coord_eq_stdBasis_repr]
    fin_cases j
    · simp [hpos]
    · simp [hpos]
  · refine ⟨⟨{ toFun := fun v ↦ WithLp.toLp 2 (fun j ↦ if j = 0 then v (π 0) else -v (π 1))
               invFun := fun v ↦
                 WithLp.toLp 2 (fun i ↦ if π.symm i = 0 then v 0 else -v 1)
               left_inv := fun v ↦ by
                 ext i
                 dsimp
                 obtain ⟨j, rfl⟩ := π.surjective i
                 rw [Equiv.symm_apply_apply]
                 fin_cases j <;> simp
               right_inv := fun v ↦ by
                 ext j
                 fin_cases j <;> simp [Equiv.symm_apply_apply]
               map_add' := fun u v ↦ by
                 ext j
                 fin_cases j
                 · simp
                 · simp
                   ring
               map_smul' := fun c v ↦ by
                 ext j
                 fin_cases j <;> simp },
      fun v ↦ by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        congr 1
        rw [Fin.sum_univ_two]
        dsimp
        have hsum : (∑ i : Fin (Module.finrank ℚ K), ‖v i‖ ^ 2) =
            ‖v (π 0)‖ ^ 2 + ‖v (π 1)‖ ^ 2 := by
          rw [← Fintype.sum_equiv π (fun j ↦ ‖v (π j)‖ ^ 2) (fun i ↦ ‖v i‖ ^ 2) fun _ ↦ rfl,
            Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, abs_neg, sq_abs] at hsum ⊢
        exact hsum.symm⟩,
      fun x ↦ ?_⟩
    have h0 : canonicalEmbedding K x (π 0) = (φ x).re := by
      have hpi0 : π 0 = indexEquivFin K (Sum.inr (w0, 0)) := rfl
      rw [hpi0, canonicalEmbedding_coord_eq_stdBasis_repr,
        mixedEmbedding.stdBasis_apply_isComplex_fst,
        mixedEmbedding.mixedEmbedding_apply_isComplex, hconj, ComplexEmbedding.conjugate_coe_eq,
        Complex.conj_re]
    have h1 : -canonicalEmbedding K x (π 1) = (φ x).im := by
      have hpi1 : π 1 = indexEquivFin K (Sum.inr (w0, 1)) := rfl
      rw [hpi1, canonicalEmbedding_coord_eq_stdBasis_repr,
        mixedEmbedding.stdBasis_apply_isComplex_snd,
        mixedEmbedding.mixedEmbedding_apply_isComplex, hconj, ComplexEmbedding.conjugate_coe_eq,
        Complex.conj_im, neg_neg]
    ext j
    fin_cases j
    · dsimp; exact h0
    · dsimp; exact h1

private noncomputable def mixedToEuclidEquiv (K : Type*) [Field K] [NumberField K] :
    EuclideanSpace ℝ (Fin (Module.finrank ℚ K)) ≃L[ℝ] mixedEmbedding.mixedSpace K :=
  let b := (mixedEmbedding.euclidean.stdOrthonormalBasis K).reindex (indexEquivFin K)
  b.repr.symm.toContinuousLinearEquiv.trans (mixedEmbedding.euclidean.toMixed K)

private lemma volumePreserving_mixedToEuclidEquiv (K : Type*) [Field K] [NumberField K] :
    MeasurePreserving (mixedToEuclidEquiv K) := by
  let b := (mixedEmbedding.euclidean.stdOrthonormalBasis K).reindex (indexEquivFin K)
  have h1 : MeasurePreserving b.repr.symm := b.measurePreserving_repr_symm
  have h2 := mixedEmbedding.euclidean.volumePreserving_toMixed K
  exact h2.comp h1

private lemma canonicalLattice_top_eq_comap (K : Type*) [Field K] [NumberField K] :
    canonicalLattice K ⊤ =
      ZLattice.comap ℝ (mixedEmbedding.integerLattice K) (mixedToEuclidEquiv K).toLinearMap := by
  ext v
  simp only [mem_canonicalLattice_iff, Submodule.mem_top, true_and, ZLattice.mem_comap]
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨x, ?_⟩
    change mixedEmbedding K (x : K) = mixedToEuclidEquiv K (canonicalEmbedding K (x : K))
    dsimp only [mixedToEuclidEquiv, canonicalEmbedding_apply]
    rw [ContinuousLinearEquiv.trans_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      LinearIsometryEquiv.symm_apply_apply, ContinuousLinearEquiv.apply_symm_apply]
  · rintro ⟨x, hx⟩
    refine ⟨x, ?_⟩
    rw [canonicalEmbedding_apply]
    have hfx : mixedEmbedding K (x : K) = (mixedToEuclidEquiv K) v := hx
    have h1 := congrArg (mixedEmbedding.euclidean.toMixed K).symm hfx
    rw [mixedToEuclidEquiv, ContinuousLinearEquiv.trans_apply,
      ContinuousLinearEquiv.symm_apply_apply] at h1
    exact (congrArg
      ((mixedEmbedding.euclidean.stdOrthonormalBasis K).reindex (indexEquivFin K)).repr h1).trans
      (LinearIsometryEquiv.apply_symm_apply _ v)

private lemma discreteTopology_canonicalLattice_top (K : Type*) [Field K] [NumberField K] :
    DiscreteTopology (canonicalLattice K ⊤) := by
  rw [canonicalLattice_top_eq_comap K]
  infer_instance

end CanonicalEmbeddingSection

section LatticePropertiesAndDensity

private lemma nontrivial_euclid_finrank (K : Type*) [Field K] [NumberField K] :
    Nontrivial (EuclideanSpace ℝ (Fin (Module.finrank ℚ K))) :=
  ⟨0, EuclideanSpace.single ⟨0, Module.finrank_pos⟩ 1, fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin (Module.finrank ℚ K)) ↦
      v.ofLp ⟨0, Module.finrank_pos⟩) h
    simp at h0⟩

/-- For any $\mathbb{Z}$-submodule $\mathcal{M} \le \mathcal{O}_K$, $\sigma(\mathcal{M})$ is a
discrete additive subgroup of $\mathbb{R}^n$. -/
instance discreteTopology_canonicalLattice (K : Type*) [Field K] [NumberField K]
    (M : Submodule ℤ (𝓞 K)) : DiscreteTopology (canonicalLattice K M) := by
  have hle : canonicalLattice K M ≤ canonicalLattice K ⊤ :=
    Submodule.map_mono le_top
  have htop : DiscreteTopology (canonicalLattice K ⊤) := discreteTopology_canonicalLattice_top K
  exact DiscreteTopology.of_continuous_injective
    (continuous_inclusion (SetLike.coe_subset_coe.mpr hle))
    (Set.inclusion_injective (SetLike.coe_subset_coe.mpr hle))

section TopLatticeHelpers

attribute [local instance] decPredIsReal decPredIsComplex decEqMixedIndex

private lemma isZLattice_canonicalLattice_top (K : Type*) [Field K] [NumberField K] :
    IsZLattice ℝ (canonicalLattice K ⊤) := by
  refine ⟨?_⟩
  rw [canonicalLattice_top_eq_comap K]
  exact ZLattice.comap_span_top ℝ (mixedEmbedding.integerLattice K)
    (IsZLattice.span_top (K := ℝ) (L := mixedEmbedding.integerLattice K))
    (e := (mixedToEuclidEquiv K).toLinearMap)
    (fun x _ ↦ ⟨(mixedToEuclidEquiv K).symm x, (mixedToEuclidEquiv K).apply_symm_apply x⟩)

private lemma covolume_canonicalLattice_top (K : Type*) [Field K] [NumberField K] :
    ZLattice.covolume (canonicalLattice K ⊤) volume =
      (2⁻¹ : ℝ) ^ InfinitePlace.nrComplexPlaces K * Real.sqrt |(NumberField.discr K : ℝ)| := by
  have := discreteTopology_canonicalLattice_top K
  rw [canonicalLattice_top_eq_comap K]
  have hcov := ZLattice.covolume_comap (mixedEmbedding.integerLattice K)
    volume volume (e := mixedToEuclidEquiv K) (volumePreserving_mixedToEuclidEquiv K)
  exact hcov.trans (mixedEmbedding.covolume_integerLattice K)

end TopLatticeHelpers

/-- When $[\mathcal{O}_K : \mathcal{M}] < \infty$, $\sigma(\mathcal{M})$ is a full-rank
$\mathbb{Z}$-lattice in $\mathbb{R}^n$. -/
instance isZLattice_canonicalLattice (K : Type*) [Field K] [NumberField K]
    (M : Submodule ℤ (𝓞 K)) [Finite (𝓞 K ⧸ M)] : IsZLattice ℝ (canonicalLattice K M) := by
  have htop : IsZLattice ℝ (canonicalLattice K ⊤) := isZLattice_canonicalLattice_top K
  refine ⟨_root_.eq_top_iff.mpr ?_⟩
  rw [← IsZLattice.span_top (K := ℝ) (L := canonicalLattice K ⊤)]
  refine Submodule.span_le.mpr fun v hv ↦ ?_
  rw [SetLike.mem_coe, mem_canonicalLattice_iff] at hv
  obtain ⟨x, -, rfl⟩ := hv
  let q : ℕ := M.cardQuot
  have : Finite (𝓞 K ⧸ M.toAddSubgroup) := ‹Finite (𝓞 K ⧸ M)›
  have hq : 0 < q := Nat.card_pos_iff.mpr ⟨(inferInstance : Nonempty (𝓞 K ⧸ M)), inferInstance⟩
  have hmem : (q : ℤ) • x ∈ M := by
    have hidx := AddSubgroup.nsmul_index_mem M.toAddSubgroup x
    simpa [q, Submodule.cardQuot] using hidx
  have hv_mem : (q : ℝ) • canonicalEmbedding K (x : K) ∈ canonicalLattice K M := by
    rw [mem_canonicalLattice_iff]
    refine ⟨(q : ℤ) • x, hmem, ?_⟩
    rw [show (((q : ℤ) • x : 𝓞 K) : K) = (q : ℤ) • (x : K) from
        map_zsmul (algebraMap (𝓞 K) K) (q : ℤ) x,
      map_zsmul, ← Int.cast_smul_eq_zsmul ℝ, Int.cast_natCast]
  have hsmul : canonicalEmbedding K (x : K) =
      (q : ℝ)⁻¹ • ((q : ℝ) • canonicalEmbedding K (x : K)) := by
    rw [smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hq.ne'), one_smul]
  rw [hsmul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span hv_mem)

/-- Covolume of $\sigma(\mathcal{M})$ for a finite-index submodule $\mathcal{M} \le \mathcal{O}_K$:
$\mathrm{covol}(\sigma(\mathcal{M})) =
[\mathcal{O}_K : \mathcal{M}] \cdot 2^{-r_2} \sqrt{|D(K)|}$. -/
theorem covolume_canonicalLattice (K : Type*) [Field K] [NumberField K]
    (M : Submodule ℤ (𝓞 K)) [Finite (𝓞 K ⧸ M)] :
    ZLattice.covolume (canonicalLattice K M) volume =
      (M.cardQuot : ℝ) * ((2⁻¹ : ℝ) ^ InfinitePlace.nrComplexPlaces K *
        Real.sqrt |(NumberField.discr K : ℝ)|) := by
  have hdtM : DiscreteTopology (canonicalLattice K M) := discreteTopology_canonicalLattice K M
  have hlatM : IsZLattice ℝ (canonicalLattice K M) := isZLattice_canonicalLattice K M
  have hlatTop : IsZLattice ℝ (canonicalLattice K ⊤) := isZLattice_canonicalLattice_top K
  have hle : canonicalLattice K M ≤ canonicalLattice K ⊤ := Submodule.map_mono le_top
  have hdiv := ZLattice.covolume_div_covolume_eq_relIndex'
    (canonicalLattice K M) (canonicalLattice K ⊤) hle
  have hcov_top := covolume_canonicalLattice_top K
  have hrel : (canonicalLattice K M).toAddSubgroup.relIndex (canonicalLattice K ⊤).toAddSubgroup =
      M.cardQuot := by
    let f : 𝓞 K →+ EuclideanSpace ℝ (Fin (Module.finrank ℚ K)) :=
      ((canonicalEmbedding K).restrictScalars ℤ ∘ₗ
        (IsScalarTower.toAlgHom ℤ (𝓞 K) K).toLinearMap).toAddMonoidHom
    have hf_inj : Function.Injective f := fun x y hxy ↦
      FaithfulSMul.algebraMap_injective (𝓞 K) K (canonicalEmbedding_injective K hxy)
    have hM_eq : (canonicalLattice K M).toAddSubgroup = M.toAddSubgroup.map f := by
      ext v
      simp only [Submodule.mem_toAddSubgroup, mem_canonicalLattice_iff, AddSubgroup.mem_map, f]
      rfl
    have hTop_eq : (canonicalLattice K ⊤).toAddSubgroup = (⊤ : AddSubgroup (𝓞 K)).map f := by
      ext v
      simp only [Submodule.mem_toAddSubgroup, mem_canonicalLattice_iff, Submodule.mem_top, true_and,
        AddSubgroup.mem_map, AddSubgroup.mem_top, f]
      rfl
    rw [hM_eq, hTop_eq, AddSubgroup.relIndex_map_map_of_injective _ _ hf_inj,
      AddSubgroup.relIndex_top_right]
    rfl
  rw [hrel] at hdiv
  have hcov_top_pos : 0 < ZLattice.covolume (canonicalLattice K ⊤) volume :=
    ZLattice.covolume_pos (canonicalLattice K ⊤) volume
  calc ZLattice.covolume (canonicalLattice K M) volume
      = (ZLattice.covolume (canonicalLattice K M) volume /
          ZLattice.covolume (canonicalLattice K ⊤) volume) *
          ZLattice.covolume (canonicalLattice K ⊤) volume :=
        (div_mul_cancel₀ _ hcov_top_pos.ne').symm
    _ = (M.cardQuot : ℝ) * ((2⁻¹ : ℝ) ^ InfinitePlace.nrComplexPlaces K *
          Real.sqrt |(NumberField.discr K : ℝ)|) := by
        rw [hdiv, hcov_top]

section GeneralTraceFormMin

/-- The minimum nonzero value $\rho = \min\{\mathrm{Tr}_{K/\mathbb{Q}}(x \tau(x)) :
x \in \mathcal{M} \setminus \{0\}\}$ of the trace form associated to $\tau : K \to K$ on a
submodule $\mathcal{M} \le \mathcal{O}_K$. -/
@[expose] noncomputable def generalTraceFormMin (K : Type*) [Field K] [NumberField K]
    (conj : K →+* K) (M : Submodule ℤ (𝓞 K)) : ℝ :=
  sInf ((fun x : 𝓞 K ↦ (Algebra.trace ℚ K ((x : K) * conj (x : K)) : ℝ)) ''
    ((M : Set (𝓞 K)) \ {0}))

/-- Unfolding identity for `generalTraceFormMin`. -/
theorem generalTraceFormMin_def (K : Type*) [Field K] [NumberField K] (conj : K →+* K)
    (M : Submodule ℤ (𝓞 K)) :
    generalTraceFormMin K conj M =
      sInf ((fun x : 𝓞 K ↦ (Algebra.trace ℚ K ((x : K) * conj (x : K)) : ℝ)) ''
        ((M : Set (𝓞 K)) \ {0})) := rfl

private lemma generalTraceFormMin_eq_mul_minNorm_sq_of_scale (K : Type*) [Field K] [NumberField K]
    (conj : K →+* K) (M : Submodule ℤ (𝓞 K)) [Finite (𝓞 K ⧸ M)] {c : ℝ} (hc_pos : 0 < c)
    (hval : ∀ x : 𝓞 K, c * ‖canonicalEmbedding K (x : K)‖ ^ 2 =
      (Algebra.trace ℚ K ((x : K) * conj (x : K)) : ℝ)) :
    c * ZLattice.minNorm (canonicalLattice K M) ^ 2 = generalTraceFormMin K conj M := by
  have hdt : DiscreteTopology (canonicalLattice K M) := discreteTopology_canonicalLattice K M
  have hlat : IsZLattice ℝ (canonicalLattice K M) := isZLattice_canonicalLattice K M
  have := nontrivial_euclid_finrank K
  obtain ⟨v₀, hv₀M, hv₀0, hv₀_norm⟩ := ZLattice.exists_mem_ne_zero_norm_eq_minNorm
    (canonicalLattice K M)
  obtain ⟨x₀, hx₀M, rfl⟩ := (mem_canonicalLattice_iff M).mp hv₀M
  have hx₀0 : x₀ ≠ 0 := fun h0 ↦ hv₀0 (by simp [h0])
  refine le_antisymm ?_ ?_
  · have hm_le : ZLattice.minNorm (canonicalLattice K M) ^ 2 ≤
        c⁻¹ * generalTraceFormMin K conj M := by
      rw [← div_eq_inv_mul, le_div_iff₀ hc_pos, mul_comm _ c]
      refine le_csInf ⟨_, ⟨x₀, ⟨hx₀M, hx₀0⟩, rfl⟩⟩ ?_
      rintro r ⟨x, ⟨hxM, hx0⟩, rfl⟩
      dsimp only
      rw [← hval x]
      refine mul_le_mul_of_nonneg_left ?_ hc_pos.le
      have hne : canonicalEmbedding K (x : K) ≠ 0 := fun h0 ↦
        hx0 (FaithfulSMul.algebraMap_injective (𝓞 K) K
          (canonicalEmbedding_injective K (by simpa using h0)))
      exact pow_le_pow_left₀ (ZLattice.minNorm_nonneg _)
        (ZLattice.minNorm_le_norm ((mem_canonicalLattice_iff M).mpr ⟨x, hxM, rfl⟩) hne) 2
    calc c * ZLattice.minNorm (canonicalLattice K M) ^ 2
        ≤ c * (c⁻¹ * generalTraceFormMin K conj M) := mul_le_mul_of_nonneg_left hm_le hc_pos.le
      _ = generalTraceFormMin K conj M := by rw [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul]
  · rw [generalTraceFormMin_def]
    refine csInf_le ⟨0, fun _ ⟨x, _, hx_eq⟩ ↦ by
      dsimp only at hx_eq
      rw [← hx_eq, ← hval x]
      positivity⟩ ?_
    refine ⟨x₀, ⟨hx₀M, hx₀0⟩, ?_⟩
    dsimp only
    rw [← hval x₀, hv₀_norm]

private lemma conj_eq_self_of_isTotallyReal (K : Type*) [Field K] [NumberField K]
    [IsTotallyReal K] (conj : K →+* K)
    (hconj : ∀ (φ : K →+* ℂ) (x : K), φ (conj x) = starRingEnd ℂ (φ x)) (x : K) :
    conj x = x := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  have hw_eq := ComplexEmbedding.isReal_iff.mp
    (InfinitePlace.isReal_iff.mp (IsTotallyReal.isReal w))
  refine w.embedding.injective ?_
  have hc := congrArg (fun f : K →+* ℂ ↦ f x) hw_eq
  dsimp only [ComplexEmbedding.conjugate_coe_eq] at hc
  rw [hconj w.embedding x, hc]

private lemma trace_mul_conj_nonneg_of_conj (K : Type*) [Field K] [NumberField K]
    (conj : K →+* K) (hconj : ∀ (φ : K →+* ℂ) (x : K), φ (conj x) = starRingEnd ℂ (φ x))
    (z : K) : 0 ≤ (Algebra.trace ℚ K (z * conj z) : ℝ) := by
  rcases isTotallyReal_or_isTotallyComplex_of_conj K conj hconj with hR | hC
  · rw [conj_eq_self_of_isTotallyReal K conj hconj z, ← sq,
      ← norm_sq_canonicalEmbedding_of_isTotallyReal K z]
    positivity
  · have h := norm_sq_canonicalEmbedding_of_isTotallyComplex K conj hconj z
    have hnn : 0 ≤ ‖canonicalEmbedding K z‖ ^ 2 := by positivity
    linarith

/-- When $K$ is totally real, $\mathrm{minNorm}(\sigma(\mathcal{M}))^2 =
\mathrm{generalTraceFormMin}(K, \tau, \mathcal{M})$. -/
theorem minNorm_sq_canonicalLattice_of_isTotallyReal (K : Type*) [Field K] [NumberField K]
    [IsTotallyReal K] (conj : K →+* K)
    (hconj : ∀ (φ : K →+* ℂ) (x : K), φ (conj x) = starRingEnd ℂ (φ x))
    (M : Submodule ℤ (𝓞 K)) [Finite (𝓞 K ⧸ M)] :
    ZLattice.minNorm (canonicalLattice K M) ^ 2 = generalTraceFormMin K conj M := by
  have h := generalTraceFormMin_eq_mul_minNorm_sq_of_scale K conj M (c := 1) one_pos fun x ↦ by
    rw [one_mul, norm_sq_canonicalEmbedding_of_isTotallyReal K (x : K),
      conj_eq_self_of_isTotallyReal K conj hconj (x : K), sq]
  rwa [one_mul] at h

/-- When $K$ is totally complex, $\mathrm{minNorm}(\sigma(\mathcal{M}))^2 =
\frac{1}{2} \mathrm{generalTraceFormMin}(K, \tau, \mathcal{M})$. -/
theorem minNorm_sq_canonicalLattice_of_isTotallyComplex (K : Type*) [Field K] [NumberField K]
    [IsTotallyComplex K] (conj : K →+* K)
    (hconj : ∀ (φ : K →+* ℂ) (x : K), φ (conj x) = starRingEnd ℂ (φ x))
    (M : Submodule ℤ (𝓞 K)) [Finite (𝓞 K ⧸ M)] :
    ZLattice.minNorm (canonicalLattice K M) ^ 2 = (1 / 2 : ℝ) * generalTraceFormMin K conj M := by
  have h := generalTraceFormMin_eq_mul_minNorm_sq_of_scale K conj M (c := 2) zero_lt_two fun x ↦ by
    rw [norm_sq_canonicalEmbedding_of_isTotallyComplex K conj hconj (x : K)]
    ring
  linarith

/-- `generalTraceFormMin K conj M` is strictly positive whenever $\mathcal{M} \le \mathcal{O}_K$
has finite index and `conj` commutes with complex conjugation under every embedding. -/
theorem generalTraceFormMin_pos (K : Type*) [Field K] [NumberField K] (conj : K →+* K)
    (hconj : ∀ (φ : K →+* ℂ) (x : K), φ (conj x) = starRingEnd ℂ (φ x))
    (M : Submodule ℤ (𝓞 K)) [Finite (𝓞 K ⧸ M)] : 0 < generalTraceFormMin K conj M := by
  have hdt : DiscreteTopology (canonicalLattice K M) := discreteTopology_canonicalLattice K M
  have hlat : IsZLattice ℝ (canonicalLattice K M) := isZLattice_canonicalLattice K M
  have := nontrivial_euclid_finrank K
  have hmn : 0 < ZLattice.minNorm (canonicalLattice K M) ^ 2 :=
    pow_pos (ZLattice.minNorm_pos _) 2
  rcases isTotallyReal_or_isTotallyComplex_of_conj K conj hconj with hR | hC
  · rw [← minNorm_sq_canonicalLattice_of_isTotallyReal K conj hconj M]
    exact hmn
  · have h := minNorm_sq_canonicalLattice_of_isTotallyComplex K conj hconj M
    linarith

/-- Characterization of lower bounds on `generalTraceFormMin`:
$r \le \mathrm{generalTraceFormMin}(K, \tau, M)$ iff
$r \le \mathrm{Tr}_{K/\mathbb{Q}}(x \tau(x))$ for all nonzero $x \in \mathcal{M}$. -/
theorem le_generalTraceFormMin_iff (K : Type*) [Field K] [NumberField K] (conj : K →+* K)
    (hconj : ∀ (φ : K →+* ℂ) (x : K), φ (conj x) = starRingEnd ℂ (φ x))
    (M : Submodule ℤ (𝓞 K)) [Finite (𝓞 K ⧸ M)] {r : ℝ} :
    r ≤ generalTraceFormMin K conj M ↔
      ∀ x ∈ M, x ≠ 0 → r ≤ (Algebra.trace ℚ K ((x : K) * conj (x : K)) : ℝ) := by
  have hdt : DiscreteTopology (canonicalLattice K M) := discreteTopology_canonicalLattice K M
  have hlat : IsZLattice ℝ (canonicalLattice K M) := isZLattice_canonicalLattice K M
  have := nontrivial_euclid_finrank K
  constructor
  · intro hr x hxM hx0
    refine hr.trans (csInf_le ⟨0, ?_⟩ ⟨x, ⟨hxM, hx0⟩, rfl⟩)
    rintro _ ⟨y, ⟨_, _⟩, rfl⟩
    dsimp only
    exact trace_mul_conj_nonneg_of_conj K conj hconj (y : K)
  · intro h
    obtain ⟨v₀, hv₀M, hv₀0, hv₀_norm⟩ := ZLattice.exists_mem_ne_zero_norm_eq_minNorm
      (canonicalLattice K M)
    obtain ⟨x₀, hx₀M, rfl⟩ := (mem_canonicalLattice_iff M).mp hv₀M
    have hx₀0 : x₀ ≠ 0 := fun h0 ↦ hv₀0 (by simp [h0])
    rcases isTotallyReal_or_isTotallyComplex_of_conj K conj hconj with hR | hC
    · have hmin := minNorm_sq_canonicalLattice_of_isTotallyReal K conj hconj M
      rw [← hmin, ← hv₀_norm, norm_sq_canonicalEmbedding_of_isTotallyReal K (x₀ : K), sq,
        show (x₀ : K) * (x₀ : K) = (x₀ : K) * conj (x₀ : K) from by
          rw [conj_eq_self_of_isTotallyReal K conj hconj (x₀ : K)]]
      exact h x₀ hx₀M hx₀0
    · have hmin := minNorm_sq_canonicalLattice_of_isTotallyComplex K conj hconj M
      have hnorm := norm_sq_canonicalEmbedding_of_isTotallyComplex K conj hconj (x₀ : K)
      rw [hv₀_norm, hmin] at hnorm
      have htr : generalTraceFormMin K conj M =
          (Algebra.trace ℚ K ((x₀ : K) * conj (x₀ : K)) : ℝ) := by linarith
      rw [htr]
      exact h x₀ hx₀M hx₀0

/-- General center density formula for a finite-index submodule
$\mathcal{M} \le \mathcal{O}_K$ of an algebraic number field $K$ of degree $n = [K : \mathbb{Q}]$
equipped with a conjugation endomorphism $\tau : K \to K$ commuting with every complex embedding:
$\delta(\sigma(\mathcal{M})) =
\frac{\rho^{n/2}}{2^n \sqrt{|D(K)|} [\mathcal{O}_K : \mathcal{M}]}$. -/
theorem centerDensity_canonicalLattice_eq (K : Type*) [Field K] [NumberField K]
    (conj : K →+* K) (hconj : ∀ (φ : K →+* ℂ) (x : K), φ (conj x) = starRingEnd ℂ (φ x))
    (M : Submodule ℤ (𝓞 K)) [Finite (𝓞 K ⧸ M)] :
    ZLattice.centerDensity (canonicalLattice K M) =
      (generalTraceFormMin K conj M) ^ ((Module.finrank ℚ K : ℝ) / 2) /
        ((2 : ℝ) ^ Module.finrank ℚ K * Real.sqrt |(NumberField.discr K : ℝ)| *
          (M.cardQuot : ℝ)) := by
  have hdt : DiscreteTopology (canonicalLattice K M) := discreteTopology_canonicalLattice K M
  have hlat : IsZLattice ℝ (canonicalLattice K M) := isZLattice_canonicalLattice K M
  let n : ℕ := Module.finrank ℚ K
  have hmin_nn : 0 ≤ ZLattice.minNorm (canonicalLattice K M) := ZLattice.minNorm_nonneg _
  have hrho_pos : 0 < generalTraceFormMin K conj M := generalTraceFormMin_pos K conj hconj M
  have hnum_sq : ZLattice.minNorm (canonicalLattice K M) ^ n =
      (ZLattice.minNorm (canonicalLattice K M) ^ 2) ^ ((n : ℝ) / 2) := by
    rw [← Real.rpow_natCast (ZLattice.minNorm (canonicalLattice K M)) n,
      ← Real.rpow_natCast (ZLattice.minNorm (canonicalLattice K M)) 2,
      ← Real.rpow_mul hmin_nn]
    congr 1
    ring
  rw [ZLattice.centerDensity_def, div_pow, covolume_canonicalLattice K M, hnum_sq]
  rcases isTotallyReal_or_isTotallyComplex_of_conj K conj hconj with hR | hC
  · have hr2 : InfinitePlace.nrComplexPlaces K = 0 := IsTotallyReal.nrComplexPlaces_eq_zero K
    rw [minNorm_sq_canonicalLattice_of_isTotallyReal K conj hconj M, hr2, pow_zero, one_mul]
    ring
  · have hn_even : 2 * InfinitePlace.nrComplexPlaces K = n := (IsTotallyComplex.finrank K).symm
    rw [minNorm_sq_canonicalLattice_of_isTotallyComplex K conj hconj M,
      Real.mul_rpow (by positivity) hrho_pos.le]
    have hhalf_pow : (1 / 2 : ℝ) ^ ((n : ℝ) / 2) = (2⁻¹ : ℝ) ^ InfinitePlace.nrComplexPlaces K := by
      have hn_r : (n : ℝ) / 2 = (InfinitePlace.nrComplexPlaces K : ℝ) := by
        have h : (2 : ℝ) * (InfinitePlace.nrComplexPlaces K : ℝ) = (n : ℝ) := by
          exact_mod_cast hn_even
        linarith
      rw [hn_r, Real.rpow_natCast, one_div]
    rw [hhalf_pow]
    have h2r_ne : (2⁻¹ : ℝ) ^ InfinitePlace.nrComplexPlaces K ≠ 0 := by positivity
    field_simp [h2r_ne]
    rfl

end GeneralTraceFormMin

section CyclotomicTraceFormMin

variable (p : ℕ) [Fact p.Prime] {L : Type*} [Field L] [NumberField L]
  [hL : IsCyclotomicExtension {p} ℚ L]

/-- Specialization of `generalTraceFormMin` to a cyclotomic subfield $K \subseteq L$ with its
canonical conjugation `conjSubfield p K`. -/
@[expose] noncomputable def traceFormMin (K : IntermediateField ℚ L)
    (M : Submodule ℤ (𝓞 K)) : ℝ :=
  generalTraceFormMin K (conjSubfield p K).toRingHom M

/-- Unfolding identity for `traceFormMin`. -/
theorem traceFormMin_def (K : IntermediateField ℚ L) (M : Submodule ℤ (𝓞 K)) :
    traceFormMin p K M =
      sInf ((fun x : 𝓞 K ↦ (Algebra.trace ℚ K ((x : K) * conjSubfield p K (x : K)) : ℝ)) ''
        ((M : Set (𝓞 K)) \ {0})) := rfl

include hL in
/-- `traceFormMin p K M` is strictly positive whenever $\mathcal{M} \le \mathcal{O}_K$ has finite
index. -/
theorem traceFormMin_pos (K : IntermediateField ℚ L) (M : Submodule ℤ (𝓞 K))
    [Finite (𝓞 K ⧸ M)] : 0 < traceFormMin p K M :=
  generalTraceFormMin_pos K (conjSubfield p K).toRingHom (complexEmbedding_conjSubfield p K) M

include hL in
/-- Characterization of lower bounds on `traceFormMin`: $r \le \mathrm{traceFormMin}(p, K, M)$ iff
$r \le \mathrm{Tr}_{K/\mathbb{Q}}(x \overline{x})$ for all nonzero $x \in \mathcal{M}$. -/
theorem le_traceFormMin_iff (K : IntermediateField ℚ L) (M : Submodule ℤ (𝓞 K))
    [Finite (𝓞 K ⧸ M)] {r : ℝ} :
    r ≤ traceFormMin p K M ↔
      ∀ x ∈ M, x ≠ 0 → r ≤ (Algebra.trace ℚ K ((x : K) * conjSubfield p K (x : K)) : ℝ) :=
  le_generalTraceFormMin_iff K (conjSubfield p K).toRingHom (complexEmbedding_conjSubfield p K) M

include hL in
/-- Specialization of `centerDensity_canonicalLattice_eq` to a cyclotomic
subfield $K \subseteq L$. -/
theorem centerDensity_canonicalLattice_subfield_eq (K : IntermediateField ℚ L)
    (M : Submodule ℤ (𝓞 K)) [Finite (𝓞 K ⧸ M)] :
    ZLattice.centerDensity (canonicalLattice K M) =
      (traceFormMin p K M) ^ ((Module.finrank ℚ K : ℝ) / 2) /
        ((2 : ℝ) ^ Module.finrank ℚ K * Real.sqrt |(NumberField.discr K : ℝ)| *
          (M.cardQuot : ℝ)) :=
  centerDensity_canonicalLattice_eq K (conjSubfield p K).toRingHom
    (complexEmbedding_conjSubfield p K) M

end CyclotomicTraceFormMin

end LatticePropertiesAndDensity

end Papers.arxiv_2608_17056
