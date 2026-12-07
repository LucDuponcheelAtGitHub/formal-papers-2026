module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Run Zheng, "Minimum distances of primitive narrow-sense BCH codes via good zero-sets",
arXiv:2609.21994 (v2), https://arxiv.org/abs/2609.21994v2. Original paper copyright (c) 2026 Run
Zheng, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import PaperLib.InformationTheory.Coding.BCHCode
public import Mathlib.Algebra.Field.ZMod

import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# $\mathbb{F}_q$-Good Zero-Sets, Euler--Jacobi Vanishing, and the Minimum-Distance Criterion

This module formalizes the foundational definitions and criterion of Run Zheng,
*"Minimum distances of primitive narrow-sense BCH codes via good zero-sets"* (`arXiv:2609.21994v2`,
Sections I and III):

1. **$\mathbb{F}_q$-good zero-sets and strict $\mathbb{F}_q$-good zero-sets
   (`Papers.arxiv_2609_21994.IsGoodZeroSet`, `Papers.arxiv_2609_21994.IsStrictGoodZeroSet`)**:
   a finite subset `A : Finset K` of a field extension `K / F` is an `F`-good zero-set if `0 ∈ A`
   and there exists `lam : K` (`lam ≠ 0`) such that
   `(Polynomial.vanishingPoly A).derivative.eval a` lies in
   `lam * (algebraMap F K '' {c : F | c ≠ 0})` for every `a ∈ A`; it is strict if `lam = 1`.
2. **Functoriality and Euler--Jacobi vanishing (`IsGoodZeroSet.map`, `eulerJacobi_vanishing`)**:
   preservation of good zero-sets along `F`-algebra homomorphisms between fields and the
   Euler--Jacobi vanishing identity on finite subsets of cardinality at least `2`.
3. **Minimum-distance criterion (`hammingMinDist_bchCode_eq_iff_exists_isGoodZeroSet`)**: for a
   primitive narrow-sense BCH code `bchCode F α δ` of length `n = Fintype.card K - 1` and designed
   distance `2 ≤ δ ≤ n`, the minimum Hamming distance equals `δ` if and only if there exists an
   `F`-good zero-set `A : Finset K` of cardinality `δ + 1`.

## Main declarations

* `Papers.arxiv_2609_21994.IsGoodZeroSet`, `Papers.arxiv_2609_21994.IsStrictGoodZeroSet`,
  `Papers.arxiv_2609_21994.isGoodZeroSet_iff`,
  `Papers.arxiv_2609_21994.isStrictGoodZeroSet_iff`,
  `Papers.arxiv_2609_21994.IsStrictGoodZeroSet.isGoodZeroSet`,
  `Papers.arxiv_2609_21994.IsGoodZeroSet.map`,
  `Papers.arxiv_2609_21994.IsStrictGoodZeroSet.map`: good zero-sets and strict good zero-sets
  in field extensions.
* `Papers.arxiv_2609_21994.eulerJacobi_vanishing`: the Euler--Jacobi vanishing identity for
  finite subsets of size at least `2`.
* `Papers.arxiv_2609_21994.hammingMinDist_bchCode_eq_iff_exists_isGoodZeroSet`: characterization
  of when the minimum distance of a primitive narrow-sense BCH code attains its designed distance
  `δ`.

## Source correspondence

* `submission_version.tex` (`arXiv:2609.21994v2`):
  * Definition 1: `IsGoodZeroSet`, `IsStrictGoodZeroSet`.
  * Lemma 1: `eulerJacobi_vanishing`.
  * Theorem 1: `hammingMinDist_bchCode_eq_iff_exists_isGoodZeroSet`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2609_21994

open Finset Polynomial InformationTheory TauCeti

section GoodZeroSetDefs

variable (F : Type*) {K : Type*} [Field F] [Field K] [Algebra F K]

/-- A finite subset `A : Finset K` of a field extension `K / F` is an **`F`-good zero-set** if
`0 ∈ A` and there exists `lam : K` with `lam ≠ 0` such that
`(Polynomial.vanishingPoly A).derivative.eval a ∈ lam * algebraMap F K '' {c : F | c ≠ 0}` for
all `a ∈ A`. -/
def IsGoodZeroSet (A : Finset K) : Prop :=
  (0 : K) ∈ A ∧ ∃ lam : K, lam ≠ 0 ∧ ∀ a ∈ A, ∃ c : F, c ≠ 0 ∧
    (Polynomial.vanishingPoly A).derivative.eval a = lam * algebraMap F K c

/-- A finite subset `A : Finset K` of a field extension `K / F` is a **strict `F`-good zero-set**
if `0 ∈ A` and `(Polynomial.vanishingPoly A).derivative.eval a ∈ algebraMap F K '' {c : F | c ≠ 0}`
for all `a ∈ A`. -/
def IsStrictGoodZeroSet (A : Finset K) : Prop :=
  (0 : K) ∈ A ∧ ∀ a ∈ A, ∃ c : F, c ≠ 0 ∧
    (Polynomial.vanishingPoly A).derivative.eval a = algebraMap F K c

variable {F}

/-- Unfolding characterization of `IsGoodZeroSet`. -/
theorem isGoodZeroSet_iff (A : Finset K) :
    IsGoodZeroSet F A ↔ (0 : K) ∈ A ∧ ∃ lam : K, lam ≠ 0 ∧ ∀ a ∈ A, ∃ c : F, c ≠ 0 ∧
      (Polynomial.vanishingPoly A).derivative.eval a = lam * algebraMap F K c :=
  Iff.rfl

/-- Unfolding characterization of `IsStrictGoodZeroSet`. -/
theorem isStrictGoodZeroSet_iff (A : Finset K) :
    IsStrictGoodZeroSet F A ↔ (0 : K) ∈ A ∧ ∀ a ∈ A, ∃ c : F, c ≠ 0 ∧
      (Polynomial.vanishingPoly A).derivative.eval a = algebraMap F K c :=
  Iff.rfl

/-- Every strict `F`-good zero-set is an `F`-good zero-set (taking `lam = 1`). -/
theorem IsStrictGoodZeroSet.isGoodZeroSet {A : Finset K} (hA : IsStrictGoodZeroSet F A) :
    IsGoodZeroSet F A :=
  ⟨hA.1, 1, one_ne_zero, fun a ha ↦ by simpa only [one_mul] using hA.2 a ha⟩

/-- An `F`-good zero-set contains `0`. -/
theorem IsGoodZeroSet.zero_mem {A : Finset K} (hA : IsGoodZeroSet F A) : (0 : K) ∈ A :=
  hA.1

/-- A strict `F`-good zero-set contains `0`. -/
theorem IsStrictGoodZeroSet.zero_mem {A : Finset K} (hA : IsStrictGoodZeroSet F A) : (0 : K) ∈ A :=
  hA.1

/-- The singleton `{0}` is a strict `F`-good zero-set in any field extension `K / F`. -/
theorem isStrictGoodZeroSet_singleton_zero : IsStrictGoodZeroSet F ({0} : Finset K) := by
  classical
  refine ⟨Finset.mem_singleton_self 0, fun a ha ↦ ?_⟩
  rw [Finset.mem_singleton.mp ha, show ({0} : Finset K) = insert (0 : K) (∅ : Finset K) from rfl,
    Polynomial.vanishingPoly_insert (Finset.notMem_empty 0), Polynomial.vanishingPoly_empty,
    mul_one, C_0, sub_zero, derivative_X, eval_one]
  exact ⟨1, one_ne_zero, (map_one (algebraMap F K)).symm⟩

private lemma erase_image_algHom {L : Type*} [Field L] [Algebra F L] [DecidableEq K]
    [DecidableEq L] (φ : K →ₐ[F] L) (A : Finset K) (a : K) :
    (A.image φ).erase (φ a) = (A.erase a).image φ := by
  ext y
  simp only [Finset.mem_erase, Finset.mem_image]
  constructor
  · rintro ⟨hy, x, hx, rfl⟩
    exact ⟨x, ⟨fun h ↦ hy (h ▸ rfl), hx⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hxA⟩, rfl⟩
    exact ⟨fun h ↦ hx (φ.injective h), x, hxA, rfl⟩

private lemma derivative_vanishingPoly_image_eval {L : Type*} [Field L] [Algebra F L]
    [DecidableEq L] (φ : K →ₐ[F] L) {A : Finset K} {a : K} (ha : a ∈ A) :
    (Polynomial.vanishingPoly (A.image φ)).derivative.eval (φ a) =
      φ ((Polynomial.vanishingPoly A).derivative.eval a) := by
  classical
  have hmem : φ a ∈ A.image φ := Finset.mem_image_of_mem φ ha
  rw [Polynomial.derivative_vanishingPoly_eval hmem, erase_image_algHom φ A a,
    Finset.prod_image (f := fun x : L ↦ φ a - x) (g := (φ : K → L))
      fun _ _ _ _ h ↦ φ.injective h,
    Polynomial.derivative_vanishingPoly_eval ha, map_prod]
  refine Finset.prod_congr rfl fun x _ ↦ (map_sub φ a x).symm

/-- Mapping an `F`-good zero-set along an `F`-algebra homomorphism `φ : K →ₐ[F] L` between fields
yields an `F`-good zero-set in `L`. -/
theorem IsGoodZeroSet.map {L : Type*} [Field L] [DecidableEq L] [Algebra F L]
    (φ : K →ₐ[F] L) {A : Finset K} (hA : IsGoodZeroSet F A) :
    IsGoodZeroSet F (A.image φ) := by
  let _ := Classical.decEq K
  rcases hA with ⟨h0, lam, hlam0, hderiv⟩
  refine ⟨Finset.mem_image.mpr ⟨0, h0, map_zero φ⟩, φ lam,
    fun h ↦ hlam0 (φ.injective (h.trans (map_zero φ).symm)), fun b hb ↦ ?_⟩
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨c, hc0, hca⟩ := hderiv a ha
  refine ⟨c, hc0, ?_⟩
  rw [derivative_vanishingPoly_image_eval φ ha, hca, map_mul, φ.commutes]

/-- Mapping a strict `F`-good zero-set along an `F`-algebra homomorphism `φ : K →ₐ[F] L` between
fields yields a strict `F`-good zero-set in `L`. -/
theorem IsStrictGoodZeroSet.map {L : Type*} [Field L] [DecidableEq L] [Algebra F L]
    (φ : K →ₐ[F] L) {A : Finset K} (hA : IsStrictGoodZeroSet F A) :
    IsStrictGoodZeroSet F (A.image φ) := by
  let _ := Classical.decEq K
  rcases hA with ⟨h0, hderiv⟩
  refine ⟨Finset.mem_image.mpr ⟨0, h0, map_zero φ⟩, fun b hb ↦ ?_⟩
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨c, hc0, hca⟩ := hderiv a ha
  refine ⟨c, hc0, ?_⟩
  rw [derivative_vanishingPoly_image_eval φ ha, hca, φ.commutes]

end GoodZeroSetDefs

section Criterion

/-- **Euler--Jacobi Vanishing Identity**: for any field `K`, any finite subset `D : Finset K` with
`2 ≤ D.card`, and any `j ≤ D.card - 2`,
`∑ β ∈ D, β ^ j / (Polynomial.vanishingPoly D).derivative.eval β = 0`. -/
theorem eulerJacobi_vanishing {K : Type*} [Field K] {D : Finset K} (hD : 2 ≤ D.card)
    {j : ℕ} (hj : j ≤ D.card - 2) :
    ∑ β ∈ D, β ^ j / (Polynomial.vanishingPoly D).derivative.eval β = 0 :=
  Polynomial.sum_pow_div_eval_derivative_vanishingPoly_eq_zero hD hj

/-- **Good Zero-Set Criterion for Primitive Narrow-Sense BCH Codes**: for a field `F`, a finite
extension field `K / F`, a primitive `(Fintype.card K - 1)`-th root of unity `α : K`, and
`2 ≤ δ ≤ Fintype.card K - 1`, the minimum Hamming distance of `bchCode F α δ` equals `δ` if and
only if there exists an `F`-good zero-set `A : Finset K` of cardinality `δ + 1`. -/
theorem hammingMinDist_bchCode_eq_iff_exists_isGoodZeroSet
    {F K : Type*} [Field F] [DecidableEq F] [Field K] [Fintype K] [Algebra F K]
    {α : K} (hα : IsPrimitiveRoot α (Fintype.card K - 1))
    {δ : ℕ} (hδ2 : 2 ≤ δ) (hδn : δ ≤ Fintype.card K - 1) :
    (bchCode F α δ : Set (Fin (Fintype.card K - 1) → F)).hammingMinDist = δ ↔
      ∃ A : Finset K, IsGoodZeroSet F A ∧ A.card = δ + 1 := by
  classical
  have hK : 2 ≤ Fintype.card K := by omega
  have hn_pos : 0 < Fintype.card K - 1 := by omega
  have hα0 : α ≠ 0 := hα.ne_zero hn_pos.ne'
  constructor
  · intro hmin
    have hne_bot : (bchCode F α δ).toAddSubgroup ≠ ⊥ := fun h ↦
      bchCode_ne_bot hK hα hδn (Submodule.ext fun x ↦ by
        simpa using AddSubgroup.ext_iff.mp h x)
    obtain ⟨w, hw, hw0, hw_norm⟩ := Set.exists_hammingNorm_eq_hammingMinDist hne_bot
    change hammingNorm w =
      (bchCode F α δ : Set (Fin (Fintype.card K - 1) → F)).hammingMinDist at hw_norm
    rw [hmin] at hw_norm
    let supp : Finset (Fin (Fintype.card K - 1)) := Finset.univ.filter fun j ↦ w j ≠ 0
    have hsupp_card : supp.card = δ := hw_norm
    let S : Finset K := supp.image fun j : Fin (Fintype.card K - 1) ↦ α ^ (j : ℕ)
    have hinj : Function.Injective (fun j : Fin (Fintype.card K - 1) ↦ α ^ (j : ℕ)) :=
      fun j₁ j₂ hj ↦ Fin.ext (hα.injOn_pow
        (Finset.mem_range.mpr j₁.2) (Finset.mem_range.mpr j₂.2) hj)
    have hS_card : S.card = δ := (Finset.card_image_of_injective supp hinj).trans hsupp_card
    have h0S : (0 : K) ∉ S := by
      rw [Finset.mem_image]
      rintro ⟨j, _, hj⟩
      exact pow_ne_zero _ hα0 hj
    let A : Finset K := insert 0 S
    have hA_card : A.card = δ + 1 := by
      rw [Finset.card_insert_of_notMem h0S, hS_card]
    let cγ : K → F := fun γ ↦
      if hγ : γ ≠ 0 then w ((primRootEquivNonzero hα).symm ⟨γ, hγ⟩) else 0
    have hcγ_pow : ∀ j : Fin (Fintype.card K - 1), cγ (α ^ (j : ℕ)) = w j := fun j ↦ by
      have hj0 : α ^ (j : ℕ) ≠ 0 := pow_ne_zero _ hα0
      dsimp only [cγ]
      split_ifs
      congr 1
      exact (primRootEquivNonzero hα).symm_apply_apply j
    have hcγ_ne : ∀ γ ∈ S, cγ γ ≠ 0 := fun γ hγ ↦ by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hγ
      rw [hcγ_pow j]
      exact (Finset.mem_filter.mp hj).2
    have hsum_pow : ∀ i : ℕ, 1 ≤ i → i < δ →
        ∑ γ ∈ S, algebraMap F K (cγ γ) * γ ^ i = 0 := fun i hi1 hiδ ↦ by
      have hcode := (mem_bchCode_iff_sum_pow_eq_zero α δ w).mp hw i hi1 hiδ
      have hbij : ∑ γ ∈ S, algebraMap F K (cγ γ) * γ ^ i =
          ∑ j ∈ supp, algebraMap F K (w j) * (α ^ (j : ℕ)) ^ i := by
        rw [Finset.sum_image fun j₁ _ j₂ _ hj ↦ hinj hj]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hcγ_pow j]
      rw [hbij]
      refine Eq.trans ?_ hcode
      refine Finset.sum_subset (Finset.filter_subset _ Finset.univ) fun j _ hj ↦ ?_
      have hwj : w j = 0 := by
        by_contra hne
        exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
      rw [hwj, map_zero, zero_mul]
    have hpoly_sum : ∀ f : K[X], f.natDegree ≤ δ - 1 →
        ∑ γ ∈ S, algebraMap F K (cγ γ) * f.eval γ =
          f.eval 0 * ∑ γ ∈ S, algebraMap F K (cγ γ) := fun f hf ↦ by
      have hlt : f.natDegree < δ := by omega
      have heval_sum : ∀ x : K, f.eval x = ∑ i ∈ Finset.range δ, f.coeff i * x ^ i := fun x ↦ by
        conv_lhs => rw [Polynomial.as_sum_range' f δ hlt]
        change evalRingHom x (∑ i ∈ Finset.range δ, Polynomial.monomial i (f.coeff i)) = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ eval_monomial
      simp_rw [heval_sum]
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      have hrange : Finset.range δ = insert 0 (Finset.Ico 1 δ) := by
        ext k
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
        omega
      have h0Ico : (0 : ℕ) ∉ Finset.Ico 1 δ := by simp
      rw [hrange]
      simp_rw [Finset.sum_insert h0Ico]
      have htail1 : ∑ k ∈ Finset.Ico 1 δ, ∑ γ ∈ S,
          algebraMap F K (cγ γ) * (f.coeff k * γ ^ k) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        rw [Finset.mem_Ico] at hk
        have hfact : ∑ γ ∈ S, algebraMap F K (cγ γ) * (f.coeff k * γ ^ k) =
            f.coeff k * ∑ γ ∈ S, algebraMap F K (cγ γ) * γ ^ k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun γ _ ↦ ?_
          ring
        rw [hfact, hsum_pow k hk.1 hk.2, mul_zero]
      have htail2 : ∑ k ∈ Finset.Ico 1 δ, ∑ γ ∈ S,
          f.coeff k * (0 : K) ^ k * algebraMap F K (cγ γ) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun γ _ ↦ ?_
        rw [Finset.mem_Ico] at hk
        rw [zero_pow (by omega), mul_zero, zero_mul]
      rw [Finset.sum_add_distrib]
      conv_rhs => rw [Finset.sum_comm]
      rw [htail1, htail2, add_zero, add_zero]
      simp only [pow_zero, mul_one]
      refine Finset.sum_congr rfl fun γ _ ↦ mul_comm _ _
    have hA_erase_zero : A.erase 0 = S := Finset.erase_insert h0S
    have hderiv0_ne : (Polynomial.vanishingPoly A).derivative.eval 0 ≠ 0 :=
      Polynomial.derivative_vanishingPoly_eval_ne_zero (Finset.mem_insert_self 0 S)
    let lam : K := -(Polynomial.vanishingPoly A).derivative.eval 0 *
      ∑ γ ∈ S, algebraMap F K (cγ γ)
    have hrel_S : ∀ β ∈ S,
        algebraMap F K (cγ β) * (Polynomial.vanishingPoly A).derivative.eval β = lam :=
      fun β hβ ↦ by
        let fβ : K[X] := Polynomial.vanishingPoly (S.erase β)
        have hfβ_deg : fβ.natDegree = δ - 1 := by
          rw [Polynomial.natDegree_vanishingPoly, Finset.card_erase_of_mem hβ, hS_card]
        have hsum_fβ : ∑ γ ∈ S, algebraMap F K (cγ γ) * fβ.eval γ =
            algebraMap F K (cγ β) * fβ.eval β := by
          refine Finset.sum_eq_single β (fun γ hγ hγβ ↦ ?_) (fun h ↦ absurd hβ h)
          have hev0 : fβ.eval γ = 0 := by
            rw [Polynomial.vanishingPoly_eval]
            exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hγβ, hγ⟩) (sub_self γ)
          rw [hev0, mul_zero]
        have hβ0 : β ≠ 0 := fun h ↦ h0S (h ▸ hβ)
        have hA_erase_β : A.erase β = insert 0 (S.erase β) := by
          ext x
          simp only [A, Finset.mem_erase, Finset.mem_insert]
          by_cases hx0 : x = 0
          · simp [hx0, hβ0.symm]
          · simp [hx0]
        have h0_notMem_erase : (0 : K) ∉ S.erase β := fun h ↦ h0S (Finset.mem_of_mem_erase h)
        have hdA_β : (Polynomial.vanishingPoly A).derivative.eval β = β * fβ.eval β := by
          rw [Polynomial.derivative_vanishingPoly_eval (Finset.mem_insert_of_mem hβ), hA_erase_β,
            Finset.prod_insert h0_notMem_erase, sub_zero, Polynomial.vanishingPoly_eval]
        have hS_ins : insert β (S.erase β) = S := Finset.insert_erase hβ
        have hdA_0 : (Polynomial.vanishingPoly A).derivative.eval 0 = -β * fβ.eval 0 := by
          rw [Polynomial.derivative_vanishingPoly_eval (Finset.mem_insert_self 0 S), hA_erase_zero]
          conv_lhs => rw [← hS_ins]
          rw [Finset.prod_insert (Finset.notMem_erase β S), zero_sub, Polynomial.vanishingPoly_eval]
        have hmain := congrArg (β * ·) (hpoly_sum fβ (le_of_eq hfβ_deg))
        rw [hsum_fβ] at hmain
        calc
          algebraMap F K (cγ β) * (Polynomial.vanishingPoly A).derivative.eval β
              = algebraMap F K (cγ β) * (β * fβ.eval β) := by rw [hdA_β]
          _ = β * (algebraMap F K (cγ β) * fβ.eval β) := by ring
          _ = β * (fβ.eval 0 * ∑ γ ∈ S, algebraMap F K (cγ γ)) := hmain
          _ = (-(-β * fβ.eval 0)) * ∑ γ ∈ S, algebraMap F K (cγ γ) := by ring
          _ = lam := by rw [← hdA_0]
    have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨β₀, hβ₀⟩ := hS_ne
    have hlam0 : lam ≠ 0 := by
      rw [← hrel_S β₀ hβ₀]
      exact mul_ne_zero (fun h ↦ hcγ_ne β₀ hβ₀ ((algebraMap F K).injective
        (h.trans (map_zero (algebraMap F K)).symm)))
        (Polynomial.derivative_vanishingPoly_eval_ne_zero (Finset.mem_insert_of_mem hβ₀))
    refine ⟨A, ⟨Finset.mem_insert_self 0 S, lam, hlam0, fun a ha ↦ ?_⟩, hA_card⟩
    rcases Finset.mem_insert.mp ha with rfl | haS
    · have hsum_F0 : ∑ γ ∈ S, cγ γ ≠ 0 := fun h ↦ hlam0 (by
        have hsum_K0 : ∑ γ ∈ S, algebraMap F K (cγ γ) = 0 := by
          rw [← map_sum, h, map_zero]
        dsimp [lam]
        rw [hsum_K0, mul_zero])
      refine ⟨-(∑ γ ∈ S, cγ γ)⁻¹, neg_ne_zero.mpr (inv_ne_zero hsum_F0), ?_⟩
      rw [map_neg, map_inv₀, map_sum]
      have hlam_eq : lam = -(Polynomial.vanishingPoly A).derivative.eval 0 *
          ∑ γ ∈ S, algebraMap F K (cγ γ) := rfl
      have hsum_K_ne : ∑ γ ∈ S, algebraMap F K (cγ γ) ≠ 0 := fun h ↦ hlam0 (by
        rw [hlam_eq, h, mul_zero])
      field_simp [hsum_K_ne]
      rw [hlam_eq]
      ring
    · have hc_ne : cγ a ≠ 0 := hcγ_ne a haS
      refine ⟨(cγ a)⁻¹, inv_ne_zero hc_ne, ?_⟩
      rw [map_inv₀, ← hrel_S a haS]
      have hcK_ne : algebraMap F K (cγ a) ≠ 0 := fun h ↦ hc_ne
        ((algebraMap F K).injective (h.trans (map_zero (algebraMap F K)).symm))
      field_simp [hcK_ne]
  · rintro ⟨A, ⟨h0A, lam, hlam0, hderiv⟩, hA_card⟩
    let S : Finset K := A.erase 0
    have h0S : (0 : K) ∉ S := Finset.notMem_erase 0 A
    have hS_card : S.card = δ := by
      rw [Finset.card_erase_of_mem h0A, hA_card, Nat.add_sub_cancel]
    have hPA_eq : Polynomial.vanishingPoly A = X * Polynomial.vanishingPoly S := by
      conv_lhs => rw [← Finset.insert_erase h0A, Polynomial.vanishingPoly_insert h0S, C_0, sub_zero]
    have hdPA : ∀ β ∈ S, (Polynomial.vanishingPoly A).derivative.eval β =
        β * (Polynomial.vanishingPoly S).derivative.eval β := fun β hβ ↦ by
      have hevS : (Polynomial.vanishingPoly S).eval β = 0 := by
        rw [Polynomial.vanishingPoly_eval]
        exact Finset.prod_eq_zero hβ (sub_self β)
      rw [hPA_eq, derivative_mul, derivative_X, one_mul, eval_add, eval_mul, eval_X,
        hevS, zero_add]
    let invCoeff : K → F := fun β ↦
      if h : ∃ c : F, c ≠ 0 ∧ (Polynomial.vanishingPoly A).derivative.eval β =
          lam * algebraMap F K c then
        (Classical.choose h)⁻¹
      else 0
    have hinvCoeff_spec : ∀ β ∈ S, invCoeff β ≠ 0 ∧ β ≠ 0 ∧
        (Polynomial.vanishingPoly S).derivative.eval β ≠ 0 ∧
        algebraMap F K (invCoeff β) =
          lam / (β * (Polynomial.vanishingPoly S).derivative.eval β) := fun β hβ ↦ by
      have hex : ∃ c : F, c ≠ 0 ∧ (Polynomial.vanishingPoly A).derivative.eval β =
          lam * algebraMap F K c := hderiv β (Finset.mem_erase.mp hβ).2
      have hinv_eq : invCoeff β = (Classical.choose hex)⁻¹ := by
        dsimp only [invCoeff]
        split_ifs
        rfl
      obtain ⟨hc0, hceq⟩ := Classical.choose_spec hex
      have hprod_eq : β * (Polynomial.vanishingPoly S).derivative.eval β =
          lam * algebraMap F K (Classical.choose hex) := (hdPA β hβ).symm.trans hceq
      have hcK0 : algebraMap F K (Classical.choose hex) ≠ 0 := fun h ↦ hc0
        ((algebraMap F K).injective (h.trans (map_zero (algebraMap F K)).symm))
      have hprod_ne : β * (Polynomial.vanishingPoly S).derivative.eval β ≠ 0 := by
        rw [hprod_eq]
        exact mul_ne_zero hlam0 hcK0
      rw [hinv_eq]
      refine ⟨inv_ne_zero hc0, left_ne_zero_of_mul hprod_ne, right_ne_zero_of_mul hprod_ne, ?_⟩
      rw [map_inv₀, hprod_eq]
      field_simp [hlam0, hcK0]
    let w : Fin (Fintype.card K - 1) → F := fun j ↦
      if α ^ (j : ℕ) ∈ S then invCoeff (α ^ (j : ℕ)) else 0
    have hinj : Function.Injective (fun j : Fin (Fintype.card K - 1) ↦ α ^ (j : ℕ)) :=
      fun j₁ j₂ hj ↦ Fin.ext (hα.injOn_pow
        (Finset.mem_range.mpr j₁.2) (Finset.mem_range.mpr j₂.2) hj)
    have hsupp_eq : (Finset.univ.filter fun j : Fin (Fintype.card K - 1) ↦ w j ≠ 0) =
        Finset.univ.filter fun j : Fin (Fintype.card K - 1) ↦ α ^ (j : ℕ) ∈ S := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, w]
      split_ifs with hj
      · exact iff_of_true (hinvCoeff_spec _ hj).1 hj
      · exact iff_of_false (not_not.mpr rfl) hj
    have hsupp_card : (Finset.univ.filter fun j : Fin (Fintype.card K - 1) ↦ w j ≠ 0).card =
        δ := by
      rw [hsupp_eq, ← hS_card]
      refine Finset.card_bij (fun j _ ↦ α ^ (j : ℕ))
        (fun _ hj ↦ (Finset.mem_filter.mp hj).2) (fun j₁ _ j₂ _ hj ↦ hinj hj)
        (fun β hβ ↦ ?_)
      have hβ0 : β ≠ 0 := (hinvCoeff_spec β hβ).2.1
      obtain ⟨j, hj⟩ := (primRootEquivNonzero hα).surjective ⟨β, hβ0⟩
      have hj_pow : α ^ (j : ℕ) = β :=
        (coe_primRootEquivNonzero_apply hα j).symm.trans (congrArg Subtype.val hj)
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_pow ▸ hβ⟩, hj_pow⟩
    have hw0 : w ≠ 0 := fun h ↦ by
      have hzero : (Finset.univ.filter fun j : Fin (Fintype.card K - 1) ↦ w j ≠ 0) = ∅ := by
        ext j
        simp [h]
      rw [hzero, Finset.card_empty] at hsupp_card
      omega
    have hw_mem : w ∈ bchCode F α δ := by
      rw [mem_bchCode_iff_sum_pow_eq_zero]
      intro i hi1 hiδ
      have hite : ∀ j : Fin (Fintype.card K - 1),
          algebraMap F K (w j) * (α ^ (j : ℕ)) ^ i =
            if α ^ (j : ℕ) ∈ S then
              algebraMap F K (invCoeff (α ^ (j : ℕ))) * (α ^ (j : ℕ)) ^ i
            else 0 := fun j ↦ by
        dsimp only [w]
        split_ifs
        · rfl
        · rw [map_zero, zero_mul]
      have hsum1 : ∑ j : Fin (Fintype.card K - 1), algebraMap F K (w j) * (α ^ (j : ℕ)) ^ i =
          ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card K - 1) ↦ α ^ (j : ℕ) ∈ S),
            algebraMap F K (invCoeff (α ^ (j : ℕ))) * (α ^ (j : ℕ)) ^ i := by
        simp_rw [hite, ← Finset.sum_filter]
      have hsum2 : (∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card K - 1) ↦
            α ^ (j : ℕ) ∈ S),
            algebraMap F K (invCoeff (α ^ (j : ℕ))) * (α ^ (j : ℕ)) ^ i) =
          ∑ β ∈ S, (lam / (β * (Polynomial.vanishingPoly S).derivative.eval β)) * β ^ i := by
        refine Finset.sum_bij (fun j _ ↦ α ^ (j : ℕ))
          (fun _ hj ↦ (Finset.mem_filter.mp hj).2) (fun j₁ _ j₂ _ hj ↦ hinj hj)
          (fun β hβ ↦ ?_) (fun j hj ↦ ?_)
        · have hβ0 : β ≠ 0 := (hinvCoeff_spec β hβ).2.1
          obtain ⟨j, hj⟩ := (primRootEquivNonzero hα).surjective ⟨β, hβ0⟩
          have hj_pow : α ^ (j : ℕ) = β :=
            (coe_primRootEquivNonzero_apply hα j).symm.trans (congrArg Subtype.val hj)
          exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_pow ▸ hβ⟩, hj_pow⟩
        · rw [(hinvCoeff_spec _ (Finset.mem_filter.mp hj).2).2.2.2]
      have hsum3 : (∑ β ∈ S, (lam / (β * (Polynomial.vanishingPoly S).derivative.eval β)) *
            β ^ i) =
          lam * ∑ β ∈ S, β ^ (i - 1) / (Polynomial.vanishingPoly S).derivative.eval β := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun β hβ ↦ ?_
        have hβ0 : β ≠ 0 := (hinvCoeff_spec β hβ).2.1
        have hd0 : (Polynomial.vanishingPoly S).derivative.eval β ≠ 0 :=
          (hinvCoeff_spec β hβ).2.2.1
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
        rw [Nat.succ_sub_one, pow_succ]
        field_simp [hβ0, hd0]
      rw [hsum1, hsum2, hsum3, eulerJacobi_vanishing (by omega : 2 ≤ S.card) (by omega), mul_zero]
    have hle : (bchCode F α δ : Set (Fin (Fintype.card K - 1) → F)).hammingMinDist ≤ δ := by
      calc
        (bchCode F α δ : Set (Fin (Fintype.card K - 1) → F)).hammingMinDist
            ≤ hammingNorm w := Set.hammingMinDist_le_hammingNorm (bchCode F α δ).zero_mem hw_mem hw0
        _ = δ := hsupp_card
    exact le_antisymm hle (le_hammingMinDist_bchCode hK hα (by omega) hδn)

end Criterion

section SharedHelpers

/-- Characteristic `p` (prime), `ZMod p`-algebra structures, and prime-power cardinality
`Fintype.card F = p ^ e` with `0 < e` for any finite field extension `K / F`. -/
theorem exists_char_finrank_eq (F K : Type*) [Field F] [Fintype F] [Field K] [Algebra F K] :
    ∃ (p : ℕ) (_ : Fact p.Prime) (_ : Algebra (ZMod p) F) (_ : Algebra (ZMod p) K),
      0 < Module.finrank (ZMod p) F ∧
        Fintype.card F = p ^ Module.finrank (ZMod p) F := by
  let p := ringChar F
  have hp : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  have instCharF : CharP F p := ringChar.charP F
  have instCharK : CharP K p := charP_of_injective_algebraMap (algebraMap F K).injective p
  let instAlgF : Algebra (ZMod p) F := ZMod.algebra F p
  let instAlgK : Algebra (ZMod p) K := ZMod.algebra K p
  have hF_card : Fintype.card F = p ^ Module.finrank (ZMod p) F := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod p) (V := F),
      Nat.card_zmod]
  exact ⟨p, hp, instAlgF, instAlgK, Module.finrank_pos, hF_card⟩

/-- Any element `w : L` of a field extension `L / K` (with `K` finite) fixed by `x ↦ x ^ |K|`
lies in the image of `algebraMap K L`. -/
theorem mem_range_algebraMap_of_pow_card_eq {K L : Type*} [Field K] [Fintype K]
    [Field L] [Algebra K L] {w : L} (hw : w ^ Fintype.card K = w) :
    w ∈ Set.range (algebraMap K L) := by
  classical
  set N := Fintype.card K
  have hN1 : 1 < N := Fintype.one_lt_card
  have hpoly_ne : (X ^ N - X : L[X]) ≠ 0 := by
    have hdeg_lt : (X : L[X]).natDegree < (X ^ N : L[X]).natDegree := by
      rw [natDegree_X, natDegree_X_pow]
      exact hN1
    exact ((monic_X_pow N).sub_of_left (degree_lt_degree hdeg_lt)).ne_zero
  let SF : Finset L := Finset.univ.image (algebraMap K L)
  have hSF_sub : SF ⊆ (X ^ N - X : L[X]).roots.toFinset := by
    intro x hx
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hx
    rw [Multiset.mem_toFinset, mem_roots hpoly_ne, IsRoot.def, eval_sub, eval_pow, eval_X,
      ← map_pow, FiniteField.pow_card c, sub_self]
  have hSF_card : SF.card = N := by
    rw [Finset.card_image_of_injective _ (algebraMap K L).injective, Finset.card_univ]
  have hroots_le : (X ^ N - X : L[X]).roots.toFinset.card ≤ N := by
    refine (Multiset.toFinset_card_le _).trans ((card_roots' _).trans_eq ?_)
    have hdeg_lt : (X : L[X]).natDegree < (X ^ N : L[X]).natDegree := by
      rw [natDegree_X, natDegree_X_pow]
      exact hN1
    rw [natDegree_sub_eq_left_of_natDegree_lt hdeg_lt, natDegree_X_pow]
  have hSF_eq : SF = (X ^ N - X : L[X]).roots.toFinset :=
    Finset.eq_of_subset_of_card_le hSF_sub (hSF_card ▸ hroots_le)
  have hw_mem : w ∈ SF := by
    rw [hSF_eq, Multiset.mem_toFinset, mem_roots hpoly_ne, IsRoot.def, eval_sub, eval_pow, eval_X,
      hw, sub_self]
  obtain ⟨c, _, hc⟩ := Finset.mem_image.mp hw_mem
  exact ⟨c, hc⟩

/-- If `w ^ a = w` in a monoid and `0 < c`, then `w ^ (a ^ c) = w`. -/
theorem pow_pow_eq_self {L : Type*} [Monoid L] {w : L} {a c : ℕ}
    (hc : 0 < c) (hw : w ^ a = w) : w ^ (a ^ c) = w := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  clear hc
  induction m with
  | zero => simpa using hw
  | succ m ih => rw [pow_succ, pow_mul, ih, hw]

end SharedHelpers

end Papers.arxiv_2609_21994
