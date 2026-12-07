module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Thu Hang, Nguyen Thi Thanh Tam,
   Thanh Vu, "Ordered alternating paths and the depth of symbolic powers of cover ideals of
   graphs", arXiv:2607.04231v1, https://arxiv.org/abs/2607.04231v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.MvPolynomial.MonomialIdeal
public import PaperLib.RingTheory.StanleyReisner.EdgeIdeal
public import Papers.arxiv_2607_04231.ChainComplexKoszul

import PaperLib.RingTheory.GradedResolution.BettiSplitting
import PaperLib.RingTheory.GradedResolution.DisjointSum

/-!
# Multigraded Koszul Strands for Monomial Ideals

This module decomposes the degree-`j` Koszul strand `(K_•(S / I))_j` of a monomial ideal `I`
into multidegree strands `(K_•(S / I))_b` (`b : V →₀ ℕ`, `b.degree = j`) and characterizes
non-vanishing graded Betti numbers `polyBetti (S / I) i j ≠ 0` in terms of multidegree Koszul
strand homology, proved in Lean with standard Lean axioms.

## Main declarations

- **Squarefree indicator exponents**: `indicatorFinsupp`, `indicatorFinsupp_apply`,
  `indicatorFinsupp_degree`, `support_indicatorFinsupp`.
- **Multigraded Koszul strands**: `koszulSign`, `koszulSign_def`, `koszulSign_comp_eq_zero`,
  `ValidKoszulSubset`, `multidegKoszulD`, `multidegKoszulD_apply`, `multidegKoszulD_comp`,
  `multidegKoszulStrand`, `polyBetti_quotientIdealObj_ne_zero_iff_exists_multideg`.

## Source correspondence

Supports Section 2.1 and Section 2.2 of
`Depth_Powers_Cover_Tree.tex` (`arXiv:2607.04231v1`).

## Formalization Notes

None.
-/

public section

open scoped BigOperators DirectSum

namespace Papers.arxiv_2607_04231

open CategoryTheory CategoryTheory.Abelian TauCeti

/-! ### 1. Squarefree indicator exponents and degree arithmetic -/

section IndicatorFinsupp

variable {V : Type*}

/-- Squarefree exponent vector `1_s : V →₀ ℕ` supported on `s : Finset V`. -/
@[expose] noncomputable def indicatorFinsupp (s : Finset V) : V →₀ ℕ :=
  ∑ v ∈ s, Finsupp.single v 1

@[simp]
theorem indicatorFinsupp_empty : indicatorFinsupp (∅ : Finset V) = 0 := by
  simp [indicatorFinsupp]

theorem indicatorFinsupp_apply [DecidableEq V] (s : Finset V) (v : V) :
    indicatorFinsupp s v = if v ∈ s then 1 else 0 := by
  simp only [indicatorFinsupp]
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih =>
      rw [Finset.sum_insert ha, Finsupp.add_apply, ih]
      by_cases hva : v = a
      · subst hva; simp [ha]
      · simp [hva]

theorem degree_add_eq (a b : V →₀ ℕ) : (a + b).degree = a.degree + b.degree :=
  map_add Finsupp.degree a b

@[simp]
theorem indicatorFinsupp_degree (s : Finset V) : (indicatorFinsupp s).degree = s.card := by
  classical
  simp only [indicatorFinsupp, map_sum, Finsupp.degree_single, Finset.sum_const, smul_eq_mul,
    mul_one]

@[simp]
theorem support_indicatorFinsupp (s : Finset V) :
    (indicatorFinsupp s).support = s := by
  classical
  ext v
  simp [Finsupp.mem_support_iff, indicatorFinsupp_apply]

end IndicatorFinsupp

/-! ### 2. Multidegree Koszul strand decomposition for monomial ideals -/

section KoszulMatrixSign

universe u

variable {V k : Type u} [Field k] [Finite V]

/-- Scalar-action reformulation of `koszulMatrix_eq` over `k`. -/
theorem koszulMatrix_eq_koszulSign_smul_X [LinearOrder V] (q : ℕ)
    (s : Set.powersetCard V (q + 1)) (t : Set.powersetCard V q) :
    koszulMatrix (k := k) q s t =
      ∑ v ∈ s.val, if t.val = s.val.erase v then
        ((ExteriorAlgebra.basisEraseSign v s.val : ℤ) : k) • (MvPolynomial.X v : MvPolynomial V k)
      else 0 := by
  exact (koszulMatrix_eq (V := V) (k := k) q s t).trans
    (Finset.sum_congr rfl fun v _ ↦ by
      split_ifs
      · let n : ℤ := (ExteriorAlgebra.basisEraseSign v s.val : ℤ)
        exact (Int.cast_smul_eq_zsmul k n (MvPolynomial.X v)).symm
      · rfl)

end KoszulMatrixSign

section MultidegreeStrand

universe u

variable {V k : Type u} [Field k] [Fintype V] [LinearOrder V]

attribute [local instance] mvPolynomialGradedAlgebra

/-- Scalar deletion sign `(s, t) ↦ (-1)^{#{w ∈ s | w < v}}` when `t = s \ {v}`, and `0`
otherwise. -/
@[expose] noncomputable def koszulSign (q : ℕ) (s : Set.powersetCard V (q + 1))
    (t : Set.powersetCard V q) : k :=
  ∑ v ∈ s.val, if t.val = s.val.erase v then
    ((ExteriorAlgebra.basisEraseSign v s.val : ℤ) : k)
  else 0

omit [Fintype V] in
theorem koszulSign_def (q : ℕ) (s : Set.powersetCard V (q + 1))
    (t : Set.powersetCard V q) :
    koszulSign (k := k) q s t =
      ∑ v ∈ s.val, if t.val = s.val.erase v then
        ((ExteriorAlgebra.basisEraseSign v s.val : ℤ) : k)
      else 0 := rfl

/-- Consecutive `koszulSign` matrices multiply to zero. -/
theorem koszulSign_comp_eq_zero (q : ℕ) (s : Set.powersetCard V (q + 2))
    (u : Set.powersetCard V q) :
    ∑ t : Set.powersetCard V (q + 1),
      koszulSign (k := k) q t u * koszulSign (k := k) (q + 1) s t = 0 := by
  classical
  have hmat := congrArg (MvPolynomial.eval (fun _ : V ↦ (1 : k)))
    (koszulMatrix_comp_eq_zero (k := k) q s u)
  rw [map_sum, map_zero] at hmat
  rw [← hmat]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [map_mul, mul_comm]
  have heval : ∀ (m : ℕ) (a : Set.powersetCard V (m + 1)) (b : Set.powersetCard V m),
      (MvPolynomial.eval (fun _ : V ↦ (1 : k))) (koszulMatrix (k := k) m a b) =
        koszulSign (k := k) m a b := by
    intro m a b
    rw [koszulMatrix_eq_koszulSign_smul_X, koszulSign, map_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs <;> simp [Algebra.smul_def]
  rw [heval q t u, heval (q + 1) s t]; ring

/-- Subsets `s ⊆ b.support` of cardinality `q` such that `b - 1_s ∉ monomialUpperSet I`. -/
abbrev ValidKoszulSubset (b : V →₀ ℕ) (I : Ideal (MvPolynomial V k)) (q : ℕ) : Type u :=
  {s : Set.powersetCard V q //
    (s.val : Set V) ⊆ (b.support : Set V) ∧
      b - indicatorFinsupp s.val ∉ MvPolynomial.monomialUpperSet I}

/-- Differential of the multidegree-`b` Koszul strand of `S / I`. -/
@[expose] noncomputable def multidegKoszulD (b : V →₀ ℕ) (I : Ideal (MvPolynomial V k)) (q : ℕ) :
    (ValidKoszulSubset b I (q + 1) → k) →ₗ[k] (ValidKoszulSubset b I q → k) where
  toFun c t := by
    classical
    exact ∑ s : ValidKoszulSubset b I (q + 1), koszulSign (k := k) q s.1 t.1 * c s
  map_add' _ _ := funext fun _ ↦ by
    classical
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := funext fun _ ↦ by
    classical
    simp [mul_left_comm, Finset.mul_sum]

@[simp]
theorem multidegKoszulD_apply (b : V →₀ ℕ) (I : Ideal (MvPolynomial V k)) (q : ℕ)
    (c : ValidKoszulSubset b I (q + 1) → k) (t : ValidKoszulSubset b I q) :
    multidegKoszulD b I q c t =
      by
        classical
        exact ∑ s : ValidKoszulSubset b I (q + 1), koszulSign (k := k) q s.1 t.1 * c s := rfl

/-- Successive multidegree Koszul differentials compose to zero. -/
theorem multidegKoszulD_comp (b : V →₀ ℕ) (I : Ideal (MvPolynomial V k)) (q : ℕ) :
    (multidegKoszulD b I q).comp (multidegKoszulD b I (q + 1)) = 0 := by
  classical
  apply LinearMap.ext; intro c; funext u
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Pi.zero_apply, multidegKoszulD,
    LinearMap.coe_mk, AddHom.coe_mk]
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  rw [← Finset.sum_mul]
  suffices hsum : (∑ t : ValidKoszulSubset b I (q + 1),
      koszulSign (k := k) q t.1 u.1 * koszulSign (k := k) (q + 1) s.1 t.1) = 0 by
    rw [hsum, zero_mul]
  have hsub_sum : (∑ t : Set.powersetCard V (q + 1),
      if (t.val : Set V) ⊆ (b.support : Set V) ∧
          b - indicatorFinsupp t.val ∉ MvPolynomial.monomialUpperSet I then
        koszulSign (k := k) q t u.1 * koszulSign (k := k) (q + 1) s.1 t
      else 0) =
      ∑ t : Set.powersetCard V (q + 1),
        koszulSign (k := k) q t u.1 * koszulSign (k := k) (q + 1) s.1 t := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    split_ifs with ht
    · rfl
    · by_cases hts : ∃ v ∈ s.1.val, t.val = s.1.val.erase v
      · obtain ⟨v, hv, hteq⟩ := hts
        by_cases hut : ∃ w ∈ t.val, u.1.val = t.val.erase w
        · obtain ⟨w, hw, hueq⟩ := hut
          exfalso; apply ht; refine ⟨?_, ?_⟩
          · rw [hteq]; exact (Finset.coe_subset.mpr (Finset.erase_subset v _)).trans s.2.1
          · intro hmem
            apply u.2.2
            refine (MvPolynomial.monomialUpperSet I).upper ?_ hmem
            intro z
            simp only [Finsupp.tsub_apply, indicatorFinsupp_apply, hueq]
            by_cases hzw : z = w
            · subst hzw; simp [hw]
            · simp [Finset.mem_erase, hzw]
        · have hzero : koszulSign (k := k) q t u.1 = 0 := by
            simp only [koszulSign]
            refine Finset.sum_eq_zero fun w hw ↦ ite_eq_right_iff.mpr fun hueq ↦
              absurd ⟨w, hw, hueq⟩ hut
          rw [hzero, zero_mul]
      · have hzero : koszulSign (k := k) (q + 1) s.1 t = 0 := by
          simp only [koszulSign]
          refine Finset.sum_eq_zero fun v hv ↦ ite_eq_right_iff.mpr fun hteq ↦
            absurd ⟨v, hv, hteq⟩ hts
        rw [hzero, mul_zero]
  have hsub_eq : (∑ t : ValidKoszulSubset b I (q + 1),
      koszulSign (k := k) q t.1 u.1 * koszulSign (k := k) (q + 1) s.1 t.1) =
    ∑ t : Set.powersetCard V (q + 1),
      if (t.val : Set V) ⊆ (b.support : Set V) ∧
          b - indicatorFinsupp t.val ∉ MvPolynomial.monomialUpperSet I then
        koszulSign (k := k) q t u.1 * koszulSign (k := k) (q + 1) s.1 t
      else 0 := by
    rw [← Finset.sum_subtype (Finset.univ.filter fun t : Set.powersetCard V (q + 1) ↦
      (t.val : Set V) ⊆ (b.support : Set V) ∧
        b - indicatorFinsupp t.val ∉ MvPolynomial.monomialUpperSet I)
      (fun _ ↦ by simp)
      (fun t ↦ koszulSign (k := k) q t u.1 * koszulSign (k := k) (q + 1) s.1 t),
      Finset.sum_filter]
  rw [hsub_eq, hsub_sum]
  exact koszulSign_comp_eq_zero q s.1 u.1

/-- The multidegree-`b` Koszul strand chain complex `(K_•(S / I))_b` over `k`. -/
@[expose] noncomputable def multidegKoszulStrand (b : V →₀ ℕ) (I : Ideal (MvPolynomial V k)) :
    ChainComplex (ModuleCat.{u} k) ℕ :=
  ChainComplex.of (fun q ↦ ModuleCat.of k (ValidKoszulSubset b I q → k))
    (fun q ↦ ModuleCat.ofHom (multidegKoszulD b I q))
    fun q ↦ ModuleCat.hom_ext (multidegKoszulD_comp b I q)

@[simp]
theorem multidegKoszulStrand_X (b : V →₀ ℕ) (I : Ideal (MvPolynomial V k)) (q : ℕ) :
    (multidegKoszulStrand b I).X q = ModuleCat.of k (ValidKoszulSubset b I q → k) := rfl

@[simp]
theorem multidegKoszulStrand_d (b : V →₀ ℕ) (I : Ideal (MvPolynomial V k)) (q : ℕ) :
    (multidegKoszulStrand b I).d (q + 1) q = ModuleCat.ofHom (multidegKoszulD b I q) := by
  simp [multidegKoszulStrand]

omit [Fintype V] [LinearOrder V] in
private theorem monomial_mem_grade_degree (m : V →₀ ℕ) (c : k) :
    MvPolynomial.monomial m c ∈ mvPolynomialGrade V k (m.degree : ℤ) := by
  rw [mvPolynomialGrade_natCast, MvPolynomial.mem_homogeneousSubmodule, MvPolynomial.IsHomogeneous]
  intro d hd
  have hdm : d = m := Finset.mem_singleton.mp
    (MvPolynomial.support_monomial_subset (MvPolynomial.mem_support_iff.mpr hd))
  subst hdm
  simp only [Finsupp.weight_apply, smul_eq_mul, Pi.one_apply, mul_one]; rfl

omit [Fintype V] [LinearOrder V] in
private theorem coeff_mk_lift_eq_of_isMonomialIdeal {I : Ideal (MvPolynomial V k)}
    (hI : MvPolynomial.IsMonomialIdeal I) {f g : MvPolynomial V k}
    (hfg : Ideal.Quotient.mk I f = Ideal.Quotient.mk I g)
    {m : V →₀ ℕ} (hm : m ∉ MvPolynomial.monomialUpperSet I) :
    f.coeff m = g.coeff m := by
  rw [Ideal.Quotient.eq] at hfg
  have hsub := hI.mem_iff.mp hfg m
  by_cases hsupp : m ∈ (f - g).support
  · exact absurd (hsub hsupp) hm
  · rw [MvPolynomial.notMem_support_iff, MvPolynomial.coeff_sub, sub_eq_zero] at hsupp
    exact hsupp

omit [Fintype V] [LinearOrder V] in
private noncomputable def quotientCoeff (I : Ideal (MvPolynomial V k))
    (y : MvPolynomial V k ⧸ I) (m : V →₀ ℕ) : k := by
  classical
  exact if m ∈ MvPolynomial.monomialUpperSet I then 0 else (Quotient.out y).coeff m

omit [Fintype V] [LinearOrder V] in
private theorem quotientCoeff_mk_of_notMem {I : Ideal (MvPolynomial V k)}
    (hI : MvPolynomial.IsMonomialIdeal I) (f : MvPolynomial V k)
    {m : V →₀ ℕ} (hm : m ∉ MvPolynomial.monomialUpperSet I) :
    quotientCoeff I (Ideal.Quotient.mk I f) m = f.coeff m := by
  classical
  simp only [quotientCoeff, ite_eq_right_iff.mpr (fun h ↦ absurd h hm)]
  exact coeff_mk_lift_eq_of_isMonomialIdeal hI (Quotient.out_eq (Ideal.Quotient.mk I f)) hm

omit [Fintype V] [LinearOrder V] in
private theorem quotientCoeff_add {I : Ideal (MvPolynomial V k)}
    (hI : MvPolynomial.IsMonomialIdeal I) (y₁ y₂ : MvPolynomial V k ⧸ I) (m : V →₀ ℕ) :
    quotientCoeff I (y₁ + y₂) m = quotientCoeff I y₁ m + quotientCoeff I y₂ m := by
  classical
  by_cases hm : m ∈ MvPolynomial.monomialUpperSet I
  · simp [quotientCoeff, hm]
  · simp only [quotientCoeff, ite_eq_right_iff.mpr (fun h ↦ absurd h hm)]
    have heq : Ideal.Quotient.mk I (Quotient.out (y₁ + y₂)) =
        Ideal.Quotient.mk I (Quotient.out y₁ + Quotient.out y₂) := by
      rw [map_add]
      exact (Quotient.out_eq (y₁ + y₂)).trans
        (congrArg₂ (· + ·) (Quotient.out_eq y₁).symm (Quotient.out_eq y₂).symm)
    rw [coeff_mk_lift_eq_of_isMonomialIdeal hI heq hm]
    change (Quotient.out y₁ + Quotient.out y₂).coeff m =
      (Quotient.out y₁).coeff m + (Quotient.out y₂).coeff m
    exact Finsupp.add_apply _ _ m

omit [Fintype V] [LinearOrder V] in
private theorem quotientCoeff_smul {I : Ideal (MvPolynomial V k)}
    (hI : MvPolynomial.IsMonomialIdeal I) (r : k) (y : MvPolynomial V k ⧸ I) (m : V →₀ ℕ) :
    quotientCoeff I (r • y) m = r * quotientCoeff I y m := by
  classical
  by_cases hm : m ∈ MvPolynomial.monomialUpperSet I
  · simp [quotientCoeff, hm]
  · simp only [quotientCoeff, ite_eq_right_iff.mpr (fun h ↦ absurd h hm)]
    have heq : Ideal.Quotient.mk I (Quotient.out (r • y)) =
        Ideal.Quotient.mk I (MvPolynomial.C r * Quotient.out y) := by
      rw [map_mul, ← MvPolynomial.algebraMap_eq]
      change Ideal.Quotient.mk I (Quotient.out (r • y)) =
        algebraMap k (MvPolynomial V k ⧸ I) r * Ideal.Quotient.mk I (Quotient.out y)
      rw [← Algebra.smul_def]
      exact (Quotient.out_eq (r • y)).trans
        (congrArg (fun x : MvPolynomial V k ⧸ I ↦ r • x) (Quotient.out_eq y).symm)
    rw [coeff_mk_lift_eq_of_isMonomialIdeal hI heq hm, MvPolynomial.coeff_C_mul]

private noncomputable def multidegKoszulInclMap (b : V →₀ ℕ)
    {I : Ideal (MvPolynomial V k)} (hI_hom : I.IsHomogeneous (mvPolynomialGrade V k))
    (j : ℤ) (hb : (b.degree : ℤ) = j) (q : ℕ) :
    (ValidKoszulSubset b I q → k) →ₗ[k]
      KoszulStrandSpace (quotientIdealObj V k I hI_hom) j q where
  toFun c t := by
    classical
    exact if ht : (t.val : Set V) ⊆ (b.support : Set V) ∧
        b - indicatorFinsupp t.val ∉ MvPolynomial.monomialUpperSet I then
      ⟨Ideal.Quotient.mk I (MvPolynomial.monomial (b - indicatorFinsupp t.val) (c ⟨t, ht⟩)),
        (TauCeti.mem_quotientIdealGrading_piece_iff V k hI_hom).mpr
          ⟨MvPolynomial.monomial (b - indicatorFinsupp t.val) (c ⟨t, ht⟩), by
            have hdeg : ((b - indicatorFinsupp t.val).degree : ℤ) = j - q := by
              have hle : indicatorFinsupp t.val ≤ b := by
                intro v
                simp only [indicatorFinsupp_apply]
                split_ifs with hv
                · exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (ht.1 hv))
                · exact Nat.zero_le _
              have hadd := degree_add_eq (b - indicatorFinsupp t.val) (indicatorFinsupp t.val)
              rw [tsub_add_cancel_of_le hle, indicatorFinsupp_degree, t.2] at hadd
              omega
            rw [← hdeg]
            exact monomial_mem_grade_degree _ _, rfl⟩⟩
    else 0
  map_add' c₁ c₂ := funext fun t ↦ Subtype.ext (by
    classical
    simp only [Pi.add_apply, Submodule.coe_add]
    split_ifs with ht
    · change Ideal.Quotient.mk I (AddMonoidAlgebra.single _ _) = _
      rw [AddMonoidAlgebra.single_add, map_add]; rfl
    · exact (add_zero 0).symm)
  map_smul' r c := funext fun t ↦ Subtype.ext (by
    classical
    simp only [Pi.smul_apply, RingHom.id_apply, SetLike.val_smul]
    split_ifs with ht
    · change Ideal.Quotient.mk I (AddMonoidAlgebra.single _ _) = _
      rw [← AddMonoidAlgebra.smul_single]
      exact Submodule.Quotient.mk_smul I r _
    · exact (smul_zero r).symm)

omit [Fintype V] in
private theorem multidegKoszulInclMap_apply (b : V →₀ ℕ)
    {I : Ideal (MvPolynomial V k)} (hI_hom : I.IsHomogeneous (mvPolynomialGrade V k))
    (j : ℤ) (hb : (b.degree : ℤ) = j) (q : ℕ)
    (c : ValidKoszulSubset b I q → k) (t : Set.powersetCard V q)
    [Decidable ((t.val : Set V) ⊆ (b.support : Set V) ∧
      b - indicatorFinsupp t.val ∉ MvPolynomial.monomialUpperSet I)] :
    (multidegKoszulInclMap b hI_hom j hb q c t : MvPolynomial V k ⧸ I) =
      if ht : (t.val : Set V) ⊆ (b.support : Set V) ∧
          b - indicatorFinsupp t.val ∉ MvPolynomial.monomialUpperSet I then
        Ideal.Quotient.mk I (MvPolynomial.monomial (b - indicatorFinsupp t.val) (c ⟨t, ht⟩))
      else 0 := by
  dsimp only [multidegKoszulInclMap, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs with ht <;> rfl

private theorem multidegKoszulInclMap_comm (b : V →₀ ℕ)
    {I : Ideal (MvPolynomial V k)} (hI_hom : I.IsHomogeneous (mvPolynomialGrade V k))
    (j : ℤ) (hb : (b.degree : ℤ) = j) (q : ℕ) :
    (koszulStrandD (quotientIdealObj V k I hI_hom) j q).comp
        (multidegKoszulInclMap b hI_hom j hb (q + 1)) =
      (multidegKoszulInclMap b hI_hom j hb q).comp (multidegKoszulD b I q) := by
  classical
  apply LinearMap.ext; intro c; funext t; apply Subtype.ext
  simp only [LinearMap.comp_apply, koszulStrandD_coe_apply, multidegKoszulInclMap_apply]
  dsimp only [multidegKoszulD, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases ht : (t.val : Set V) ⊆ (b.support : Set V) ∧
      b - indicatorFinsupp t.val ∉ MvPolynomial.monomialUpperSet I
  · rw [dite_eq_left ht]
    have hterm : ∀ s : Set.powersetCard V (q + 1),
        koszulMatrix (k := k) q s t •
          (if hs : (s.val : Set V) ⊆ (b.support : Set V) ∧
              b - indicatorFinsupp s.val ∉ MvPolynomial.monomialUpperSet I then
            (Ideal.Quotient.mk I (MvPolynomial.monomial (b - indicatorFinsupp s.val) (c ⟨s, hs⟩)) :
              MvPolynomial V k ⧸ I)
          else 0) =
        if hs : (s.val : Set V) ⊆ (b.support : Set V) ∧
            b - indicatorFinsupp s.val ∉ MvPolynomial.monomialUpperSet I then
          Ideal.Quotient.mk I (MvPolynomial.monomial (b - indicatorFinsupp t.val)
            (koszulSign (k := k) q s t * c ⟨s, hs⟩))
        else 0 := fun s ↦ by
      split_ifs with hs
      · simp only [koszulMatrix_eq_koszulSign_smul_X (k := k), koszulSign]
        rw [Algebra.smul_def]
        change Ideal.Quotient.mk I _ * Ideal.Quotient.mk I _ = _
        rw [← map_mul]
        congr 1
        rw [Finset.sum_mul, ← MvPolynomial.C_mul_monomial, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        split_ifs with hteq
        · rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, mul_assoc, MvPolynomial.X,
            MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.C_mul_monomial,
            ← MvPolynomial.C_mul_monomial]
          refine congrArg (fun e ↦ MvPolynomial.C _ * MvPolynomial.monomial e (c ⟨s, hs⟩)) ?_
          ext w
          simp only [Finsupp.add_apply, Finsupp.tsub_apply, indicatorFinsupp_apply, hteq]
          by_cases hvw : w = v
          · subst hvw
            have hw_b : 1 ≤ b w :=
              Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (hs.1 hv))
            simp [hv, Finsupp.single_eq_same]; omega
          · simp [Finset.mem_erase, hvw]
        · simp
      · simp
    simp_rw [hterm]
    let p : Set.powersetCard V (q + 1) → Prop := fun s ↦
      (s.val : Set V) ⊆ (b.support : Set V) ∧
        b - indicatorFinsupp s.val ∉ MvPolynomial.monomialUpperSet I
    let g : Set.powersetCard V (q + 1) → MvPolynomial V k ⧸ I := fun s ↦
      if hs : p s then
        Ideal.Quotient.mk I (MvPolynomial.monomial (b - indicatorFinsupp t.val)
          (koszulSign (k := k) q s t * c ⟨s, hs⟩))
      else 0
    have hsum_eq : (∑ x ∈ Finset.univ.filter p, g x) =
      ∑ s : ValidKoszulSubset b I (q + 1),
        (Ideal.Quotient.mk I (MvPolynomial.monomial (b - indicatorFinsupp t.val)
          (koszulSign (k := k) q s.1 t * c s)) : MvPolynomial V k ⧸ I) := by
      refine Finset.sum_bij (fun x hx ↦ ⟨x, (Finset.mem_filter.mp hx).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun a₁ _ a₂ _ h ↦ congrArg Subtype.val h)
        (fun b' _ ↦ ⟨b'.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b'.2⟩, Subtype.ext rfl⟩)
        (fun x hx ↦ by dsimp only [g]; rw [dite_eq_left (Finset.mem_filter.mp hx).2])
    calc
      _ = ∑ x ∈ Finset.univ, if p x then g x else 0 := by
        refine Finset.sum_congr (Finset.ext fun _ ↦ by simp) fun x _ ↦ ?_
        dsimp only [g, p]; split_ifs <;> rfl
      _ = ∑ x ∈ Finset.univ.filter p, g x := (Finset.sum_filter _ _).symm
      _ = ∑ s : ValidKoszulSubset b I (q + 1),
            (Ideal.Quotient.mk I (MvPolynomial.monomial (b - indicatorFinsupp t.val)
              (koszulSign (k := k) q s.1 t * c s)) : MvPolynomial V k ⧸ I) := hsum_eq
      _ = (Ideal.Quotient.mk I) ((MvPolynomial.monomial (b - indicatorFinsupp t.val))
            (∑ s : ValidKoszulSubset b I (q + 1), koszulSign (k := k) q s.1 t * c s)) := by
        rw [← map_sum, ← map_sum (MvPolynomial.monomial (b - indicatorFinsupp t.val))]
  · rw [dite_eq_right ht]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    split_ifs with hs
    · by_cases hts : ∃ v ∈ s.val, t.val = s.val.erase v
      · obtain ⟨v, hv, hteq⟩ := hts
        have ht1 : (t.val : Set V) ⊆ (b.support : Set V) := by
          rw [hteq]; exact (Finset.coe_subset.mpr (Finset.erase_subset v _)).trans hs.1
        have ht2 : b - indicatorFinsupp t.val ∈ MvPolynomial.monomialUpperSet I :=
          by_contra fun hnot ↦ ht ⟨ht1, hnot⟩
        have hmul_mem : koszulMatrix (k := k) q s t *
            MvPolynomial.monomial (b - indicatorFinsupp s.val) (c ⟨s, hs⟩) ∈ I := by
          simp only [koszulMatrix_eq_koszulSign_smul_X, Finset.sum_mul]
          refine I.sum_mem fun w hw ↦ ?_
          split_ifs with hteq'
          · rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, mul_assoc, MvPolynomial.X,
              MvPolynomial.monomial_mul_monomial, one_mul, ← mul_one (c ⟨s, hs⟩),
              ← MvPolynomial.C_mul_monomial, ← mul_assoc]
            refine I.mul_mem_left _ ?_
            have hexp : Finsupp.single w 1 + (b - indicatorFinsupp s.val) =
                b - indicatorFinsupp t.val := by
              ext z
              simp only [Finsupp.add_apply, Finsupp.tsub_apply, indicatorFinsupp_apply, hteq']
              by_cases hwz : z = w
              · subst hwz
                have hz_b : 1 ≤ b z :=
                  Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (hs.1 hw))
                simp [hw, Finsupp.single_eq_same]; omega
              · simp [Finset.mem_erase, hwz]
            rw [hexp]
            exact MvPolynomial.mem_monomialUpperSet_iff.mp ht2
          · simp
        exact (Ideal.Quotient.eq_zero_iff_mem).mpr hmul_mem
      · have hzero : koszulMatrix (k := k) q s t = 0 := by
          simp only [koszulMatrix_eq_koszulSign_smul_X]
          refine Finset.sum_eq_zero fun v hv ↦ ite_eq_right_iff.mpr fun hteq ↦
            absurd ⟨v, hv, hteq⟩ hts
        rw [hzero, zero_smul]
    · simp

private noncomputable def multidegKoszulIncl (b : V →₀ ℕ)
    {I : Ideal (MvPolynomial V k)} (hI_hom : I.IsHomogeneous (mvPolynomialGrade V k))
    (j : ℤ) (hb : (b.degree : ℤ) = j) :
    multidegKoszulStrand b I ⟶ koszulStrand (quotientIdealObj V k I hI_hom) j where
  f q := ModuleCat.ofHom (multidegKoszulInclMap b hI_hom j hb q)
  comm' := by
    rintro _ q rfl
    simp only [multidegKoszulStrand_d, koszulStrand_d]
    refine ModuleCat.hom_ext (LinearMap.ext fun c ↦ funext fun t ↦ ?_)
    exact congrFun (LinearMap.congr_fun (multidegKoszulInclMap_comm b hI_hom j hb q) c) t

private noncomputable def multidegKoszulProjMap (b : V →₀ ℕ)
    {I : Ideal (MvPolynomial V k)} (hI : MvPolynomial.IsMonomialIdeal I)
    (hI_hom : I.IsHomogeneous (mvPolynomialGrade V k)) (j : ℤ) (q : ℕ) :
    KoszulStrandSpace (quotientIdealObj V k I hI_hom) j q →ₗ[k]
      (ValidKoszulSubset b I q → k) where
  toFun z s := quotientCoeff I (z s.1 : MvPolynomial V k ⧸ I)
    (b - indicatorFinsupp s.1.val)
  map_add' _ _ := funext fun _ ↦ quotientCoeff_add hI _ _ _
  map_smul' r _ := funext fun _ ↦ quotientCoeff_smul hI r _ _

private theorem multidegKoszulProjMap_comm (b : V →₀ ℕ)
    {I : Ideal (MvPolynomial V k)} (hI : MvPolynomial.IsMonomialIdeal I)
    (hI_hom : I.IsHomogeneous (mvPolynomialGrade V k)) (j : ℤ) (q : ℕ) :
    (multidegKoszulD b I q).comp (multidegKoszulProjMap b hI hI_hom j (q + 1)) =
      (multidegKoszulProjMap b hI hI_hom j q).comp
        (koszulStrandD (quotientIdealObj V k I hI_hom) j q) := by
  classical
  apply LinearMap.ext; intro z; funext t
  simp only [LinearMap.comp_apply, multidegKoszulProjMap, LinearMap.coe_mk, AddHom.coe_mk]
  dsimp only [multidegKoszulD, LinearMap.coe_mk, AddHom.coe_mk]
  have hcoeff_lift : ∀ (s : Set.powersetCard V (q + 1)),
      ∃ f_s ∈ mvPolynomialGrade V k (j - (q + 1 : ℕ)),
        Ideal.Quotient.mk I f_s = (z s : MvPolynomial V k ⧸ I) := fun s ↦
    (TauCeti.mem_quotientIdealGrading_piece_iff V k hI_hom).mp (z s).2
  choose f _ hfeq using hcoeff_lift
  have hsum_mk : ((koszulStrandD (quotientIdealObj V k I hI_hom) j q z) t.1 :
      MvPolynomial V k ⧸ I) =
    Ideal.Quotient.mk I (∑ s : Set.powersetCard V (q + 1),
      koszulMatrix (k := k) q s t.1 * f s) := by
    rw [koszulStrandD_coe_apply, map_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← hfeq s]; rfl
  rw [hsum_mk, quotientCoeff_mk_of_notMem hI _ t.2.2, MvPolynomial.coeff_sum]
  have hterm : ∀ s : Set.powersetCard V (q + 1),
      (koszulMatrix (k := k) q s t.1 * f s).coeff (b - indicatorFinsupp t.1.val) =
      if hs : (s.val : Set V) ⊆ (b.support : Set V) ∧
          b - indicatorFinsupp s.val ∉ MvPolynomial.monomialUpperSet I then
        koszulSign (k := k) q s t.1 *
          quotientCoeff I (z s : MvPolynomial V k ⧸ I) (b - indicatorFinsupp s.val)
      else 0 := fun s ↦ by
    simp only [koszulMatrix_eq_koszulSign_smul_X, koszulSign, Finset.sum_mul,
      MvPolynomial.coeff_sum]
    by_cases hs : (s.val : Set V) ⊆ (b.support : Set V) ∧
        b - indicatorFinsupp s.val ∉ MvPolynomial.monomialUpperSet I
    · rw [dite_eq_left hs, ← hfeq s, quotientCoeff_mk_of_notMem hI _ hs.2]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      split_ifs with hteq
      · have hexp : Finsupp.single v 1 + (b - indicatorFinsupp s.val) =
            b - indicatorFinsupp t.1.val := by
          ext w
          simp only [Finsupp.add_apply, Finsupp.tsub_apply, indicatorFinsupp_apply, hteq]
          by_cases hvw : w = v
          · subst hvw
            have hw_b : 1 ≤ b w :=
              Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (hs.1 hv))
            simp [hv, Finsupp.single_eq_same]; omega
          · simp [Finset.mem_erase, hvw]
        rw [smul_mul_assoc, MvPolynomial.coeff_smul, MvPolynomial.X, ← hexp,
          MvPolynomial.coeff_monomial_mul, one_mul, smul_eq_mul]
      · simp
    · rw [dite_eq_right hs]
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      split_ifs with hteq
      · rw [smul_mul_assoc, MvPolynomial.coeff_smul, MvPolynomial.X]
        by_cases hle : Finsupp.single v 1 ≤ b - indicatorFinsupp t.1.val
        · exfalso; apply hs
          have hs_sub : (s.val : Set V) ⊆ (b.support : Set V) := by
            intro w hw
            by_cases hvw : w = v
            · subst hvw
              have h1 := hle w
              simp only [Finsupp.tsub_apply, Finsupp.single_eq_same] at h1
              exact Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr (by omega))
            · exact t.2.1 (by rw [hteq]; exact Finset.mem_erase.mpr ⟨hvw, hw⟩)
          refine ⟨hs_sub, fun hmem ↦ t.2.2 ?_⟩
          have hexp : Finsupp.single v 1 + (b - indicatorFinsupp s.val) =
              b - indicatorFinsupp t.1.val := by
            ext w
            simp only [Finsupp.add_apply, Finsupp.tsub_apply, indicatorFinsupp_apply, hteq]
            by_cases hvw : w = v
            · subst hvw
              have hw_b : 1 ≤ b w :=
                Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (hs_sub hv))
              simp [hv, Finsupp.single_eq_same]; omega
            · simp [Finset.mem_erase, hvw]
          have hmul : MvPolynomial.monomial (b - indicatorFinsupp t.1.val) (1 : k) =
              MvPolynomial.monomial (Finsupp.single v 1) 1 *
                MvPolynomial.monomial (b - indicatorFinsupp s.val) 1 := by
            rw [MvPolynomial.monomial_mul_monomial, one_mul, hexp]
          rw [MvPolynomial.mem_monomialUpperSet_iff, hmul]
          exact I.mul_mem_left _ (MvPolynomial.mem_monomialUpperSet_iff.mp hmem)
        · have has : f s = ∑ m ∈ (f s).support, MvPolynomial.monomial m ((f s).coeff m) :=
            MvPolynomial.as_sum (f s)
          rw [has, Finset.mul_sum, MvPolynomial.coeff_sum]
          have hzero_sum : (∑ m ∈ (f s).support,
              (MvPolynomial.monomial (Finsupp.single v 1) (1 : k) *
                MvPolynomial.monomial m ((f s).coeff m)).coeff
                (b - indicatorFinsupp t.1.val)) = 0 := by
            refine Finset.sum_eq_zero fun m _ ↦ ?_
            rw [MvPolynomial.monomial_mul_monomial, MvPolynomial.coeff_monomial]
            exact ite_eq_right_iff.mpr fun heq ↦
              absurd (heq ▸ le_self_add) hle
          rw [hzero_sum, smul_zero]
      · simp
  simp_rw [hterm]
  rw [← Finset.sum_subtype (Finset.univ.filter fun s : Set.powersetCard V (q + 1) ↦
    (s.val : Set V) ⊆ (b.support : Set V) ∧
      b - indicatorFinsupp s.val ∉ MvPolynomial.monomialUpperSet I)
    (fun _ ↦ by simp)
    (fun s ↦ koszulSign (k := k) q s t.1 *
      quotientCoeff I (z s : MvPolynomial V k ⧸ I) (b - indicatorFinsupp s.val)),
    Finset.sum_filter]
  simp only [dite_eq_ite]

private noncomputable def multidegKoszulProj (b : V →₀ ℕ)
    {I : Ideal (MvPolynomial V k)} (hI : MvPolynomial.IsMonomialIdeal I)
    (hI_hom : I.IsHomogeneous (mvPolynomialGrade V k)) (j : ℤ) :
    koszulStrand (quotientIdealObj V k I hI_hom) j ⟶ multidegKoszulStrand b I where
  f q := ModuleCat.ofHom (multidegKoszulProjMap b hI hI_hom j q)
  comm' := by
    rintro _ q rfl
    simp only [koszulStrand_d, multidegKoszulStrand_d]
    refine ModuleCat.hom_ext (LinearMap.ext fun z ↦ funext fun t ↦ ?_)
    exact congrFun (LinearMap.congr_fun (multidegKoszulProjMap_comm b hI hI_hom j q) z) t

private theorem multidegKoszulIncl_comp_proj (b : V →₀ ℕ)
    {I : Ideal (MvPolynomial V k)} (hI : MvPolynomial.IsMonomialIdeal I)
    (hI_hom : I.IsHomogeneous (mvPolynomialGrade V k))
    (j : ℤ) (hb : (b.degree : ℤ) = j) :
    multidegKoszulIncl b hI_hom j hb ≫ multidegKoszulProj b hI hI_hom j = 𝟙 _ := by
  classical
  refine HomologicalComplex.hom_ext _ _ fun q ↦
    ModuleCat.hom_ext (LinearMap.ext fun c ↦ funext fun s ↦ ?_)
  simp only [multidegKoszulStrand_X] at c
  change quotientCoeff I (multidegKoszulInclMap b hI_hom j hb q c s.1 : MvPolynomial V k ⧸ I)
    (b - indicatorFinsupp s.1.val) = c s
  rw [multidegKoszulInclMap_apply, dite_eq_left s.2,
    quotientCoeff_mk_of_notMem hI _ s.2.2, MvPolynomial.coeff_monomial]
  simp

private theorem sum_multidegKoszulIncl_proj_apply
    {I : Ideal (MvPolynomial V k)} (hI : MvPolynomial.IsMonomialIdeal I)
    (hI_hom : I.IsHomogeneous (mvPolynomialGrade V k)) (j : ℤ) (q : ℕ)
    (z : KoszulStrandSpace (quotientIdealObj V k I hI_hom) j q) :
    z = ∑ b : multidegFinset V j,
      ((multidegKoszulIncl b.1 hI_hom j ((mem_multidegFinset_iff V).mp b.2)).f q).hom
        (((multidegKoszulProj b.1 hI hI_hom j).f q).hom z) := by
  classical
  funext t; apply Subtype.ext
  have hsum_val : ∀ (S : Finset (multidegFinset V j))
      (F : multidegFinset V j → ↑((koszulStrand (quotientIdealObj V k I hI_hom) j).X q)),
      (((∑ b ∈ S, F b : ↑((koszulStrand (quotientIdealObj V k I hI_hom) j).X q)) :
        KoszulStrandSpace (quotientIdealObj V k I hI_hom) j q) t : MvPolynomial V k ⧸ I) =
      ∑ b ∈ S, ((F b : KoszulStrandSpace (quotientIdealObj V k I hI_hom) j q) t :
        MvPolynomial V k ⧸ I) := by
    intro S F
    induction S using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty]
        change ((0 : ↑((koszulStrand (quotientIdealObj V k I hI_hom) j).X q)) t :
          MvPolynomial V k ⧸ I) = 0
        rfl
    | @insert a S ha ih =>
        simp only [Finset.sum_insert ha, ← ih]
        change (((F a + ∑ b ∈ S, F b :
          ↑((koszulStrand (quotientIdealObj V k I hI_hom) j).X q)) :
          KoszulStrandSpace (quotientIdealObj V k I hI_hom) j q) t : MvPolynomial V k ⧸ I) = _
        simp only [koszulStrand_X]
        rfl
  rw [hsum_val Finset.univ]
  have hcomp_eq : ∀ b : multidegFinset V j,
      ((((multidegKoszulIncl b.1 hI_hom j ((mem_multidegFinset_iff V).mp b.2)).f q).hom
        (((multidegKoszulProj b.1 hI hI_hom j).f q).hom z) :
          KoszulStrandSpace (quotientIdealObj V k I hI_hom) j q) t : MvPolynomial V k ⧸ I) =
      (multidegKoszulInclMap b.1 hI_hom j ((mem_multidegFinset_iff V).mp b.2) q
        (multidegKoszulProjMap b.1 hI hI_hom j q z) t : MvPolynomial V k ⧸ I) := fun _ ↦ rfl
  simp_rw [hcomp_eq]
  obtain ⟨f, hfh, hfeq⟩ :=
    (TauCeti.mem_quotientIdealGrading_piece_iff V k hI_hom).mp (z t).2
  rw [← hfeq]
  conv_lhs => enter [2]; rw [MvPolynomial.as_sum f]
  rw [map_sum]
  have hsub : f.support.image (· + indicatorFinsupp t.val) ⊆ multidegFinset V j := by
    intro b hb
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hb
    rw [mem_multidegFinset_iff, degree_add_eq, indicatorFinsupp_degree, t.2]
    by_cases hjq : 0 ≤ j - q
    · obtain ⟨n, hnq⟩ := Int.eq_ofNat_of_zero_le hjq
      rw [hnq, mvPolynomialGrade_natCast, MvPolynomial.mem_homogeneousSubmodule,
        MvPolynomial.IsHomogeneous] at hfh
      have hwt := hfh (MvPolynomial.mem_support_iff.mp hm)
      simp only [Finsupp.weight_apply, smul_eq_mul, Pi.one_apply, mul_one] at hwt
      change m.degree = n at hwt; omega
    · rw [mvPolynomialGrade_of_neg V k (not_le.mp hjq), Submodule.mem_bot] at hfh
      subst hfh; simp at hm
  let g' : (V →₀ ℕ) → MvPolynomial V k ⧸ I := fun b ↦
    if hb : b ∈ multidegFinset V j then
      (multidegKoszulInclMap b hI_hom j ((mem_multidegFinset_iff V).mp hb) q
        (multidegKoszulProjMap b hI hI_hom j q z) t : MvPolynomial V k ⧸ I)
    else 0
  have hattach : (∑ b : multidegFinset V j,
      (multidegKoszulInclMap b.1 hI_hom j ((mem_multidegFinset_iff V).mp b.2) q
        (multidegKoszulProjMap b.1 hI hI_hom j q z) t : MvPolynomial V k ⧸ I)) =
      ∑ b ∈ multidegFinset V j, g' b := by
    rw [← Finset.sum_coe_sort (multidegFinset V j) g']
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    dsimp only [g']
    rw [dite_eq_left b.2]
  rw [hattach, ← Finset.sum_subset hsub]
  · rw [Finset.sum_image (fun _ _ _ _ h ↦ add_right_cancel h)]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmem_deg : m + indicatorFinsupp t.val ∈ multidegFinset V j :=
      hsub (Finset.mem_image_of_mem _ hm)
    dsimp only [g']
    rw [dite_eq_left hmem_deg, multidegKoszulInclMap_apply]
    dsimp only [multidegKoszulProjMap, LinearMap.coe_mk, AddHom.coe_mk]
    have hsub_supp : (t.val : Set V) ⊆ ((m + indicatorFinsupp t.val).support : Set V) := by
      intro v hv
      apply Finset.mem_coe.mpr
      have hv_mem : v ∈ t.val := Finset.mem_coe.mp hv
      rw [Finsupp.mem_support_iff, Finsupp.add_apply, indicatorFinsupp_apply]
      simp [hv_mem]
    by_cases hmem : m ∈ MvPolynomial.monomialUpperSet I
    · rw [dite_eq_right (fun h ↦ h.2 (by simpa [add_tsub_cancel_right] using hmem)),
        Ideal.Quotient.eq_zero_iff_mem]
      have hmon1 : MvPolynomial.monomial m (1 : k) ∈ I :=
        MvPolynomial.mem_monomialUpperSet_iff.mp hmem
      have hmon_eq : MvPolynomial.monomial m (f.coeff m) =
          MvPolynomial.monomial m (1 : k) * MvPolynomial.C (f.coeff m) := by
        rw [mul_comm, MvPolynomial.C_mul_monomial, mul_one]
      rw [hmon_eq]
      exact I.mul_mem_right _ hmon1
    · have hvalid : (t.val : Set V) ⊆ ((m + indicatorFinsupp t.val).support : Set V) ∧
          (m + indicatorFinsupp t.val) - indicatorFinsupp t.val ∉ MvPolynomial.monomialUpperSet I :=
        ⟨hsub_supp, by simpa [add_tsub_cancel_right] using hmem⟩
      rw [dite_eq_left hvalid]
      simp only [add_tsub_cancel_right]
      rw [← hfeq, quotientCoeff_mk_of_notMem hI _ hmem]
  · intro b hb hnot
    dsimp only [g']
    rw [dite_eq_left hb, multidegKoszulInclMap_apply]
    split_ifs with ht
    · have hnot_supp : b - indicatorFinsupp t.val ∉ f.support := fun hmem ↦ hnot
        (Finset.mem_image.mpr ⟨b - indicatorFinsupp t.val, hmem, tsub_add_cancel_of_le (by
          intro v
          simp only [indicatorFinsupp_apply]
          split_ifs with hv
          · exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (ht.1 hv))
          · exact Nat.zero_le _)⟩)
      dsimp only [multidegKoszulProjMap, LinearMap.coe_mk, AddHom.coe_mk]
      rw [← hfeq, quotientCoeff_mk_of_notMem hI _ ht.2,
        MvPolynomial.notMem_support_iff.mp hnot_supp, MvPolynomial.monomial_zero, map_zero]
    · rfl

/-- For any monomial ideal `I`, `polyBetti (S / I) i j ≠ 0` if and only if some multidegree
`b ∈ multidegFinset V j` has nontrivial `i`-th Koszul strand homology. -/
theorem polyBetti_quotientIdealObj_ne_zero_iff_exists_multideg
    {I : Ideal (MvPolynomial V k)} (hI : MvPolynomial.IsMonomialIdeal I)
    (hI_hom : I.IsHomogeneous (mvPolynomialGrade V k)) (i : ℕ) (j : ℤ) :
    polyBetti (quotientIdealObj V k I hI_hom) i j ≠ 0 ↔
      ∃ b ∈ multidegFinset V j, Nontrivial ((multidegKoszulStrand b I).homology i) := by
  classical
  rw [polyBetti_eq_finrank_koszulStrand_homology]
  constructor
  · intro hne
    cases i with
    | zero =>
        rw [(chainHomologyZeroEquiv
          (koszulStrand (quotientIdealObj V k I hI_hom) j)).finrank_eq] at hne
        have hntQ : LinearMap.range
            ((koszulStrand (quotientIdealObj V k I hI_hom) j).d 1 0).hom ≠ ⊤ := fun htop ↦ by
          have : Subsingleton ((koszulStrand (quotientIdealObj V k I hI_hom) j).X 0 ⧸
              LinearMap.range ((koszulStrand (quotientIdealObj V k I hI_hom) j).d 1 0).hom) :=
            Submodule.Quotient.subsingleton_iff.mpr htop
          exact hne Module.finrank_zero_of_subsingleton
        by_contra hall; push Not at hall
        apply hntQ; rw [eq_top_iff]; intro z _
        have hmem_b : ∀ b : multidegFinset V j,
            ((multidegKoszulProj b.1 hI hI_hom j).f 0).hom z ∈
              LinearMap.range ((multidegKoszulStrand b.1 I).d 1 0).hom := by
          intro b
          have : Subsingleton ((multidegKoszulStrand b.1 I).homology 0) := hall b.1 b.2
          have : Subsingleton ((multidegKoszulStrand b.1 I).X 0 ⧸
              LinearMap.range ((multidegKoszulStrand b.1 I).d 1 0).hom) :=
            (chainHomologyZeroEquiv (multidegKoszulStrand b.1 I)).symm.subsingleton
          exact (Submodule.Quotient.mk_eq_zero _).mp (Subsingleton.elim _ 0)
        choose w hw using hmem_b
        refine ⟨∑ b : multidegFinset V j,
          ((multidegKoszulIncl b.1 hI_hom j ((mem_multidegFinset_iff V).mp b.2)).f 1).hom
            (w b), ?_⟩
        rw [map_sum]
        conv_rhs => rw [sum_multidegKoszulIncl_proj_apply hI hI_hom j 0 z]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [← hw b]
        have hcomm := congrArg (fun f ↦ f.hom (w b))
          ((multidegKoszulIncl b.1 hI_hom j ((mem_multidegFinset_iff V).mp b.2)).comm 1 0)
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hcomm
        exact hcomm
    | succ m =>
        rw [(chainHomologySuccEquiv
          (koszulStrand (quotientIdealObj V k I hI_hom) j) m).finrank_eq] at hne
        have hntQ : (LinearMap.range
            ((koszulStrand (quotientIdealObj V k I hI_hom) j).d (m + 2) (m + 1)).hom).comap
            (LinearMap.ker ((koszulStrand (quotientIdealObj V k I hI_hom) j).d
              (m + 1) m).hom).subtype ≠ ⊤ := fun htop ↦ by
          have : Subsingleton (LinearMap.ker
              ((koszulStrand (quotientIdealObj V k I hI_hom) j).d (m + 1) m).hom ⧸
            (LinearMap.range ((koszulStrand (quotientIdealObj V k I hI_hom) j).d (m + 2)
              (m + 1)).hom).comap
              (LinearMap.ker ((koszulStrand (quotientIdealObj V k I hI_hom) j).d
                (m + 1) m).hom).subtype) :=
            Submodule.Quotient.subsingleton_iff.mpr htop
          exact hne Module.finrank_zero_of_subsingleton
        by_contra hall; push Not at hall
        apply hntQ; rw [eq_top_iff]; rintro ⟨z, hz⟩ _
        rw [Submodule.mem_comap, Submodule.coe_subtype]
        have hmem_b : ∀ b : multidegFinset V j,
            ((multidegKoszulProj b.1 hI hI_hom j).f (m + 1)).hom z ∈
              LinearMap.range ((multidegKoszulStrand b.1 I).d (m + 2) (m + 1)).hom := by
          intro b
          have hker_b : ((multidegKoszulProj b.1 hI hI_hom j).f (m + 1)).hom z ∈
              LinearMap.ker ((multidegKoszulStrand b.1 I).d (m + 1) m).hom := by
            rw [LinearMap.mem_ker]
            have hcomm := congrArg (fun f ↦ f.hom z)
              ((multidegKoszulProj b.1 hI hI_hom j).comm (m + 1) m)
            simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hcomm
            rw [hcomm, LinearMap.mem_ker.mp hz, map_zero]
          have : Subsingleton ((multidegKoszulStrand b.1 I).homology (m + 1)) := hall b.1 b.2
          have : Subsingleton
              (LinearMap.ker ((multidegKoszulStrand b.1 I).d (m + 1) m).hom ⧸
                (LinearMap.range ((multidegKoszulStrand b.1 I).d (m + 2) (m + 1)).hom).comap
                  (LinearMap.ker ((multidegKoszulStrand b.1 I).d (m + 1) m).hom).subtype) :=
            (chainHomologySuccEquiv (multidegKoszulStrand b.1 I) m).symm.subsingleton
          exact (Submodule.Quotient.mk_eq_zero
            ((LinearMap.range ((multidegKoszulStrand b.1 I).d (m + 2) (m + 1)).hom).comap
              (LinearMap.ker ((multidegKoszulStrand b.1 I).d (m + 1) m).hom).subtype)).mp
            (Subsingleton.elim
              (Submodule.Quotient.mk
                (⟨((multidegKoszulProj b.1 hI hI_hom j).f (m + 1)).hom z, hker_b⟩ :
                  LinearMap.ker ((multidegKoszulStrand b.1 I).d (m + 1) m).hom))
              0)
        choose w hw using hmem_b
        refine ⟨∑ b : multidegFinset V j,
          ((multidegKoszulIncl b.1 hI_hom j ((mem_multidegFinset_iff V).mp b.2)).f (m + 2)).hom
            (w b), ?_⟩
        rw [map_sum]
        conv_rhs => enter [1, 1]; rw [sum_multidegKoszulIncl_proj_apply hI hI_hom j (m + 1) z]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [← hw b]
        have hcomm := congrArg (fun f ↦ f.hom (w b))
          ((multidegKoszulIncl b.1 hI_hom j ((mem_multidegFinset_iff V).mp b.2)).comm
            (m + 2) (m + 1))
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hcomm
        exact hcomm
  · rintro ⟨b, hb, hnt⟩
    have hdeg := (mem_multidegFinset_iff V).mp hb
    have hcomp := congrArg (fun φ ↦ HomologicalComplex.homologyMap φ i)
      (multidegKoszulIncl_comp_proj b hI hI_hom j hdeg)
    rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_id] at hcomp
    obtain ⟨x, y, hxy⟩ := hnt
    have hnt_big : Nontrivial ((koszulStrand (quotientIdealObj V k I hI_hom) j).homology i) := by
      refine ⟨(HomologicalComplex.homologyMap (multidegKoszulIncl b hI_hom j hdeg) i).hom x,
        (HomologicalComplex.homologyMap (multidegKoszulIncl b hI_hom j hdeg) i).hom y, fun h ↦ ?_⟩
      apply hxy
      have hx := congrArg (fun f : (multidegKoszulStrand b I).homology i ⟶
          (multidegKoszulStrand b I).homology i ↦ f.hom x) hcomp
      have hy := congrArg (fun f : (multidegKoszulStrand b I).homology i ⟶
          (multidegKoszulStrand b I).homology i ↦ f.hom y) hcomp
      simp only [ModuleCat.hom_id, LinearMap.id_apply] at hx hy
      rw [← hx, ← hy]
      change (HomologicalComplex.homologyMap (multidegKoszulProj b hI hI_hom j) i).hom
          ((HomologicalComplex.homologyMap (multidegKoszulIncl b hI_hom j hdeg) i).hom x) =
        (HomologicalComplex.homologyMap (multidegKoszulProj b hI hI_hom j) i).hom
          ((HomologicalComplex.homologyMap (multidegKoszulIncl b hI_hom j hdeg) i).hom y)
      rw [h]
    let π : ((b : multidegFinset V j) → (ValidKoszulSubset b.1 I i → k)) →ₗ[k]
        ((koszulStrand (quotientIdealObj V k I hI_hom) j).X i) :=
      { toFun := fun c ↦ ∑ b : multidegFinset V j,
          ((multidegKoszulIncl b.1 hI_hom j ((mem_multidegFinset_iff V).mp b.2)).f i).hom (c b)
        map_add' := fun c₁ c₂ ↦ by
          simp only [Pi.add_apply]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun b _ ↦ map_add _ _ _
        map_smul' := fun r c ↦ by
          simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ map_smul _ _ _ }
    have hπ_surj : Function.Surjective π := fun z ↦
      ⟨fun b ↦ ((multidegKoszulProj b.1 hI hI_hom j).f i).hom z,
        (sum_multidegKoszulIncl_proj_apply hI hI_hom j i z).symm⟩
    have : Module.Finite k ((koszulStrand (quotientIdealObj V k I hI_hom) j).X i) :=
      Module.Finite.of_surjective π hπ_surj
    cases i with
    | zero =>
        rw [(chainHomologyZeroEquiv
          (koszulStrand (quotientIdealObj V k I hI_hom) j)).finrank_eq]
        have : Nontrivial ((koszulStrand (quotientIdealObj V k I hI_hom) j).X 0 ⧸
            LinearMap.range ((koszulStrand (quotientIdealObj V k I hI_hom) j).d 1 0).hom) :=
          (chainHomologyZeroEquiv (koszulStrand (quotientIdealObj V k I hI_hom) j)).symm.nontrivial
        exact (Module.finrank_pos (R := k)).ne'
    | succ m =>
        rw [(chainHomologySuccEquiv
          (koszulStrand (quotientIdealObj V k I hI_hom) j) m).finrank_eq]
        have : Nontrivial (LinearMap.ker
            ((koszulStrand (quotientIdealObj V k I hI_hom) j).d (m + 1) m).hom ⧸
          (LinearMap.range ((koszulStrand (quotientIdealObj V k I hI_hom) j).d (m + 2)
            (m + 1)).hom).comap
            (LinearMap.ker ((koszulStrand (quotientIdealObj V k I hI_hom) j).d
              (m + 1) m).hom).subtype) :=
          (chainHomologySuccEquiv
            (koszulStrand (quotientIdealObj V k I hI_hom) j) m).symm.nontrivial
        exact (Module.finrank_pos (R := k)).ne'

end MultidegreeStrand

end Papers.arxiv_2607_04231

end
