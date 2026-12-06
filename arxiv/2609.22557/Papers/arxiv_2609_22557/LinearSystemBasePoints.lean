module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cesar Hilario, Rodrigo Salomão, Renato Vidal
   Martins, "Maximal singular curves over finite fields from elliptic and hyperelliptic curves",
   arXiv:2609.22557 (v3), https://arxiv.org/abs/2609.22557. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_22557.EllipticAndCone
public import Papers.arxiv_2609_22557.LinearSystems

/-!
# Non-Removable Base Points and Singularity Criterion (Section 4.1)

This module completes the Section 4.1 linear-system characterization from Hilario, Salomão, and
Martins (arXiv:2609.22557v3):

* `isNonRemovableBasePoint_iff_not_principal`: a codimension-one point `Q` is a non-removable
  base point of `(D, V)` iff the generated stalk `E_Q = 𝒪_{X,Q} · V` is not principal;
* `mem_singularLocus_of_isNonRemovableBasePoint`: non-removable base points are necessarily
  singular;
* `isBasePointFree_iff_isFree_and_principal`: `(D, V)` is base-point-free iff it is free (`E = D`)
  and every generated stalk `E_Q` is principal;
* `isFree_adjoinOneDivisor`, `isNonRemovableBasePoint_adjoinOneDivisor_iff`, and
  `cone_rulings_isFree_and_not_isBasePointFree`: on the cone curve `C'` of Theorem 3.5(d), the
  pencil `(𝒪⟨1, x⟩, k + k x)` is free (`IsFree`) yet has the vertex `Q'` as its unique (and
  non-removable) base point, hence is not base-point-free (`¬ IsBasePointFree`).

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry Polynomial TauCeti TauCeti.AlgebraicGeometry
open scoped IntermediateField

namespace Papers.arxiv_2609_22557

universe u u₂

section LinearSystemBasePoints

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [X.IsCurveOver k]

variable (k X) in
/-- A base point `Q` of `(D, V)` is **non-removable** if it remains a base point of `(E, V)`. -/
def IsNonRemovableBasePoint (D : ByProductDivisor k X)
    (V : Submodule k X.functionField) (Q : CodimensionOnePoint X) : Prop :=
  IsBasePoint k X D V Q ∧ ∀ s ∈ V, s ≠ 0 →
    (1 : Submodule (localSubring k X Q) X.functionField) <
      Submodule.span (localSubring k X Q) (V : Set X.functionField) *
        ByProductDivisor.principalStalk (k := k) Q s

theorem isNonRemovableBasePoint_iff (D : ByProductDivisor k X)
    (V : Submodule k X.functionField) (Q : CodimensionOnePoint X) :
    IsNonRemovableBasePoint k X D V Q ↔
      IsBasePoint k X D V Q ∧ ∀ s ∈ V, s ≠ 0 →
        (1 : Submodule (localSubring k X Q) X.functionField) <
          Submodule.span (localSubring k X Q) (V : Set X.functionField) *
            ByProductDivisor.principalStalk (k := k) Q s := by cases D; rfl

variable (k X) in
/-- A base point `Q` of `(D, V)` is **removable** if it is not non-removable. -/
def IsRemovableBasePoint (D : ByProductDivisor k X)
    (V : Submodule k X.functionField) (Q : CodimensionOnePoint X) : Prop :=
  IsBasePoint k X D V Q ∧ ¬ IsNonRemovableBasePoint k X D V Q

theorem isRemovableBasePoint_iff (D : ByProductDivisor k X)
    (V : Submodule k X.functionField) (Q : CodimensionOnePoint X) :
    IsRemovableBasePoint k X D V Q ↔
      IsBasePoint k X D V Q ∧ ¬ IsNonRemovableBasePoint k X D V Q := by rfl

/-- A codimension-one point `Q` is a non-removable base point of `(D, V)` iff the generated
stalk `E_Q = 𝒪_{X,Q} · V` is not principal (Section 4.1). -/
theorem isNonRemovableBasePoint_iff_not_principal {D : ByProductDivisor k X}
    {V : Submodule k X.functionField} (hVne : V ≠ ⊥) (hVfin : FiniteDimensional k V)
    (hVD : V ≤ D.globalSections) (Q : CodimensionOnePoint X) :
    IsNonRemovableBasePoint k X D V Q ↔
      ¬ ∃ a : X.functionField, a ≠ 0 ∧
        (generatedDivisor k X V hVne hVfin).stalk Q =
          Submodule.span (localSubring k X Q) {a} := by
  classical
  constructor
  · rintro ⟨_, hnr⟩ ⟨a, ha0, ha⟩
    let b := Module.finBasis k V
    have hVspan : (generatedDivisor k X V hVne hVfin).stalk Q =
        Submodule.span (localSubring k X Q) (Set.range fun i ↦ (b i : X.functionField)) := by
      rw [stalk_generatedDivisor]
      refine le_antisymm (Submodule.span_le.mpr fun v hv ↦ ?_)
        (Submodule.span_le.mpr (Set.range_subset_iff.mpr fun i ↦ Submodule.subset_span (b i).2))
      rw [SetLike.mem_coe, show v = ∑ i, algebraMap k _ (b.repr ⟨v, hv⟩ i) *
          (b i : X.functionField) by
        simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Algebra.smul_def] using
          (congrArg Subtype.val (b.sum_repr ⟨v, hv⟩)).symm]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _
        (⟨_, (localSubring k X Q).algebraMap_mem _⟩ : localSubring k X Q)
        (Submodule.subset_span ⟨i, rfl⟩)
    have ha_mem : a ∈ (generatedDivisor k X V hVne hVfin).stalk Q :=
      ha ▸ Submodule.subset_span rfl
    rw [hVspan, Finsupp.mem_span_range_iff_exists_finsupp] at ha_mem
    obtain ⟨c, hc⟩ := ha_mem
    have hri : ∀ i, ∃ r : localSubring k X Q, (r : X.functionField) * a = b i := fun i ↦
      Submodule.mem_span_singleton.mp (ha ▸
        (show (b i : X.functionField) ∈ (generatedDivisor k X V hVne hVfin).stalk Q from by
          rw [stalk_generatedDivisor]; exact Submodule.subset_span (b i).2))
    choose r hr using hri
    have hsum1 : ∑ i, c i * r i = 1 := Subtype.ext (mul_right_cancel₀ ha0 (by
      push_cast; simp_rw [Finset.sum_mul, mul_assoc, hr]
      rw [one_mul, ← hc, Finsupp.sum_fintype c (fun i a ↦ a • (b i : X.functionField))
        (fun _ ↦ zero_smul _ _)]
      rfl))
    let e := stalkEquivLocalSubring k X Q
    have hunit : ∃ i, IsUnit (r i) := by
      by_contra hnot; push Not at hnot
      have hmem : (1 : X.presheaf.stalk (Q : X)) ∈ IsLocalRing.maximalIdeal _ := by
        rw [← map_one e.symm, ← hsum1]
        simp only [map_sum, map_mul]
        exact Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_left _ _
          ((IsLocalRing.mem_maximalIdeal _).mpr fun hu ↦
            hnot i (e.apply_symm_apply (r i) ▸ hu.map e.toRingHom))
      exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top
        (Ideal.eq_top_of_isUnit_mem _ hmem isUnit_one)
    obtain ⟨i, hi⟩ := hunit
    have hbi0 : (b i : X.functionField) ≠ 0 := fun h0 ↦ b.ne_zero i (Subtype.ext h0)
    have hsp : Submodule.span (localSubring k X Q) {(b i : X.functionField)} =
        Submodule.span (localSubring k X Q) (V : Set X.functionField) := by
      rw [← stalk_generatedDivisor V hVne hVfin Q, ha]
      refine le_antisymm (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
        (Submodule.mem_span_singleton.mpr ⟨r i, hr i⟩)))
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
          (Submodule.mem_span_singleton.mpr ⟨(hi.unit⁻¹ : (localSubring k X Q)ˣ).1, by
            change ((hi.unit⁻¹ : (localSubring k X Q)ˣ) : localSubring k X Q).1 *
                (b i : X.functionField) = a
            rw [← hr i, show (r i : X.functionField) = (hi.unit : localSubring k X Q).1 from
              congrArg Subtype.val hi.unit_spec.symm, ← mul_assoc, ← Subalgebra.coe_mul,
              Units.inv_mul, OneMemClass.coe_one, one_mul]⟩)))
    exact (ByProductDivisor.one_lt_mul_principalStalk_iff Q hbi0
      (Submodule.subset_span (b i).2)).mp (hnr (b i : X.functionField) (b i).2 hbi0) hsp.symm
  · intro hnot
    refine ⟨(isBasePoint_def D V Q).mpr fun s hsV hs0 ↦ ?_, fun s hsV hs0 ↦ ?_⟩
    · rw [ByProductDivisor.one_lt_mul_principalStalk_iff Q hs0
        ((ByProductDivisor.mem_globalSections_iff D s).mp (hVD hsV) Q)]
      intro hDs; apply hnot; refine ⟨s, hs0, le_antisymm ?_
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
          (by rw [stalk_generatedDivisor]; exact Submodule.subset_span hsV)))⟩
      rw [stalk_generatedDivisor, ← hDs]
      exact Submodule.span_le.mpr fun _ hv ↦
        (ByProductDivisor.mem_globalSections_iff D _).mp (hVD hv) Q
    · rw [ByProductDivisor.one_lt_mul_principalStalk_iff Q hs0 (Submodule.subset_span hsV)]
      exact fun hEq ↦ hnot ⟨s, hs0, by rw [stalk_generatedDivisor, hEq]⟩

/-- Non-removable base points are necessarily singular (Section 4.1). -/
theorem mem_singularLocus_of_isNonRemovableBasePoint {D : ByProductDivisor k X}
    {V : Submodule k X.functionField} (hVne : V ≠ ⊥) (hVfin : FiniteDimensional k V)
    (hVD : V ≤ D.globalSections) {Q : CodimensionOnePoint X}
    (hnr : IsNonRemovableBasePoint k X D V Q) : Q ∈ singularLocus k X := by
  by_contra hQ
  obtain ⟨P, hP⟩ := branches_nonempty (k := k) Q
  have hδ := Nat.eq_zero_of_not_pos ((mem_singularLocus_iff Q).not.mp hQ)
  have huni := (branches_of_singularityDegree_eq_zero Q hδ).1
  have hmem_R : ∀ z : X.functionField, 0 ≤ P.ord z → z ∈ localSubring k X Q := fun z hz ↦ by
    change z ∈ (localSubring k X Q : Set X.functionField)
    rw [(singularityDegree_eq_zero_iff Q).mp hδ]
    exact (mem_integralClosureLocal_iff_forall_branches Q z).mpr fun P' hP' ↦
      ((isUnibranch_def Q).mp huni).1 hP' hP ▸ P.mem_integers_iff_ord_nonneg.mpr hz
  let b := Module.finBasis k V
  have : Nontrivial V := Submodule.nontrivial_iff_ne_bot.mpr hVne
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ
    (fun i : Fin (Module.finrank k V) ↦ P.ord (b i : X.functionField))
    ⟨⟨0, Module.finrank_pos⟩, Finset.mem_univ _⟩
  have hbi₀0 : (b i₀ : X.functionField) ≠ 0 := fun h0 ↦ b.ne_zero i₀ (Subtype.ext h0)
  refine (isNonRemovableBasePoint_iff_not_principal hVne hVfin hVD Q).mp hnr
    ⟨(b i₀ : X.functionField), hbi₀0, le_antisymm ?_
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
        (by rw [stalk_generatedDivisor]; exact Submodule.subset_span (b i₀).2)))⟩
  rw [stalk_generatedDivisor]
  refine Submodule.span_le.mpr fun v hv ↦ ?_
  rw [SetLike.mem_coe, show v = ∑ i, (algebraMap k _ (b.repr ⟨v, hv⟩ i) *
      ((b i : X.functionField) / (b i₀ : X.functionField))) * (b i₀ : X.functionField) by
    simp_rw [mul_assoc, div_mul_cancel₀ _ hbi₀0]
    simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Algebra.smul_def] using
      (congrArg Subtype.val (b.sum_repr ⟨v, hv⟩)).symm]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  have hbi0 : (b i : X.functionField) ≠ 0 := fun h0 ↦ b.ne_zero i (Subtype.ext h0)
  have hqR : (b i : X.functionField) / (b i₀ : X.functionField) ∈ localSubring k X Q :=
    hmem_R _ (by rw [P.ord_div hbi0 hbi₀0]; have := hi₀ i (Finset.mem_univ i); omega)
  exact Submodule.smul_mem _
    (⟨_, (localSubring k X Q).mul_mem ((localSubring k X Q).algebraMap_mem _) hqR⟩ :
      localSubring k X Q) (Submodule.subset_span rfl)

/-- A linear system `(D, V)` is base-point-free iff it is free and every generated stalk `E_Q`
is principal (Section 4.1). -/
theorem isBasePointFree_iff_isFree_and_principal {D : ByProductDivisor k X}
    {V : Submodule k X.functionField} (hVne : V ≠ ⊥) (hVfin : FiniteDimensional k V)
    (hVD : V ≤ D.globalSections) :
    IsBasePointFree k X D V ↔ IsFree k X D V ∧ ∀ Q, ∃ a : X.functionField, a ≠ 0 ∧
      (generatedDivisor k X V hVne hVfin).stalk Q = Submodule.span (localSubring k X Q) {a} :=
  ⟨fun hbpf ↦ ⟨isFree_of_isBasePointFree hVD hbpf, fun Q ↦ by
    by_contra hnot
    exact (isBasePointFree_iff_forall_not_isBasePoint.mp hbpf) Q
      ((isNonRemovableBasePoint_iff_not_principal hVne hVfin hVD Q).mpr hnot).1⟩,
  fun ⟨hfree, hprin⟩ ↦ isBasePointFree_iff_forall_not_isBasePoint.mpr fun Q hbp ↦
    (isNonRemovableBasePoint_iff_not_principal hVne hVfin hVD Q).mp
      ⟨hbp, fun s hsV hs0 ↦ by
        rw [(isFree_def D V).mp hfree Q]
        exact (isBasePoint_def D V Q).mp hbp s hsV hs0⟩ (hprin Q)⟩

/-- Connection between `IsNonRemovableBasePoint` of the pencil `(𝒪⟨1, f⟩, k + k f)` and
`IsPrincipalPencilStalk`: `𝒪⟨1, f⟩` is always free, and `Q` is a non-removable base point of
`(𝒪⟨1, f⟩, k + k f)` iff `¬ IsPrincipalPencilStalk k X f Q`. -/
theorem isFree_adjoinOneDivisor (f : X.functionField) :
    IsFree k X (adjoinOneDivisor k X f) (Submodule.span k ({1, f} : Set X.functionField)) := by
  rw [isFree_def]; intro Q; rw [stalk_adjoinOneDivisor]
  refine le_antisymm (Submodule.span_le.mpr fun v hv ↦ ?_)
    (Submodule.span_mono (Submodule.subset_span (R := k)))
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hv
  exact Submodule.add_mem _
    (Submodule.smul_mem _ (⟨algebraMap k _ a, (localSubring k X Q).algebraMap_mem a⟩ :
      localSubring k X Q) (Submodule.subset_span (Set.mem_insert _ _)))
    (Submodule.smul_mem _ (⟨algebraMap k _ b, (localSubring k X Q).algebraMap_mem b⟩ :
      localSubring k X Q) (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))

theorem isNonRemovableBasePoint_adjoinOneDivisor_iff (f : X.functionField)
    (Q : CodimensionOnePoint X) :
    IsNonRemovableBasePoint k X (adjoinOneDivisor k X f)
        (Submodule.span k ({1, f} : Set X.functionField)) Q ↔
      ¬ IsPrincipalPencilStalk k X f Q := by
  have hst : ∀ w : X.functionField,
      w ∈ (adjoinOneDivisor k X f).stalk Q ↔ w ∈ pencilStalk k X f Q := fun w ↦ by
    rw [stalk_adjoinOneDivisor, Submodule.mem_span_pair, mem_pencilStalk_iff]
    exact ⟨fun ⟨a, b, hab⟩ ↦ ⟨a.1, b.1, a.2, b.2, by
        simpa [Algebra.smul_def, mul_comm] using hab.symm⟩,
      fun ⟨a, b, ha, hb, hw⟩ ↦ ⟨⟨a, ha⟩, ⟨b, hb⟩, by
        simpa [Algebra.smul_def, mul_comm] using hw.symm⟩⟩
  have hVne : Submodule.span k ({1, f} : Set X.functionField) ≠ ⊥ := fun hbot ↦
    one_ne_zero ((Submodule.mem_bot k).mp
      (hbot ▸ Submodule.subset_span (Set.mem_insert (1 : X.functionField) {f})))
  have hVfin : FiniteDimensional k (Submodule.span k ({1, f} : Set X.functionField)) :=
    FiniteDimensional.span_of_finite k (Set.toFinite ({1, f} : Set X.functionField))
  have hfree_eq := (isFree_def _ _).mp (isFree_adjoinOneDivisor (k := k) f) Q
  rw [isNonRemovableBasePoint_iff_not_principal hVne hVfin
    (span_pair_le_globalSections_adjoinOneDivisor f) Q, isPrincipalPencilStalk_iff]
  refine not_congr ⟨fun ⟨a, ha0, ha⟩ ↦ ⟨a, ha0, fun w ↦ ?_⟩,
      fun ⟨u, hu0, hu⟩ ↦ ⟨u, hu0, le_antisymm ?_ ?_⟩⟩
  · rw [← hst, ← hfree_eq, ← stalk_generatedDivisor _ hVne hVfin Q, ha,
      Submodule.mem_span_singleton]
    exact ⟨fun ⟨r, hr⟩ ↦ ⟨r.1, r.2, by simpa [Algebra.smul_def, mul_comm] using hr.symm⟩,
      fun ⟨r, hrR, hw⟩ ↦ ⟨⟨r, hrR⟩, by simpa [Algebra.smul_def, mul_comm] using hw.symm⟩⟩
  · intro w hw
    rw [stalk_generatedDivisor, hfree_eq, hst, hu] at hw
    obtain ⟨r, hrR, rfl⟩ := hw
    exact Submodule.mem_span_singleton.mpr ⟨⟨r, hrR⟩, by simp [Algebra.smul_def, mul_comm]⟩
  · refine Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_)
    rw [SetLike.mem_coe, stalk_generatedDivisor, hfree_eq, hst, hu]
    exact ⟨1, (localSubring k X Q).one_mem, (mul_one u).symm⟩

end LinearSystemBasePoints

section ConeRulings

/-- On the Rosa–Stöhr cone curve `C'` of Theorem 3.5(d), the pencil `(𝒪⟨1, x⟩, k + k x)` cut out
by the cone rulings is **free**, yet has the vertex `Q'` as its unique, non-removable base point,
hence is **not** base-point-free. -/
theorem cone_rulings_isFree_and_not_isBasePointFree {k F : Type u} {k₂ : Type u₂} [Field k]
    [Finite k] [Field k₂] [Algebra k k₂] [Field F] [Algebra k F] [Algebra (RatFunc k) F]
    [IsScalarTower k (RatFunc k) F] [FiniteDimensional (RatFunc k) F]
    (hfin : Module.finrank k k₂ = 2) {α : k₂} (hα : α ∉ Set.range (algebraMap k k₂))
    {g : ℕ} (hg : 4 ≤ g) {f : k[X]} (hdeg : f.natDegree = 2 * g + 1) (β : k₂) {y : F}
    (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f))
    (h2 : (2 : k) ≠ 0) (hf : Squarefree f) (hβ : β ^ 2 = Polynomial.aeval α f)
    (hfα : Polynomial.aeval α f ≠ 0) {P : Place k F}
    (hP : P.restrict k (RatFunc k) = Place.adicOfIrreducible (irreducible_minpoly_quad hfin α))
    (ht : 1 ≤ P.ord (shiftedY hfin hα β y)) :
    let hodd := odd_of_eq_two_mul_add_one hdeg
    let hF := isFunctionField_of_oddModel hodd hgen hy
    let C := coneCurve hfin hα hdeg β hgen hy
    let _ : C.IsCurveOver k := isCurveOver_coneCurve hfin hα hg hdeg β hgen hy
    let Q' := coneVertex hfin hα hg hdeg β hgen hy P
    let hs0 : coneTuple hfin hα g β y 0 ≠ 0 := by
      rw [coneTuple_zero hfin hα (by omega)]; exact one_ne_zero
    let eC := imageCurveFunctionFieldEquiv hF (coordX_ne_zero (k := k)) transcendental_coordX
      (coneTuple hfin hα g β y) hs0 hs0 (cone_birational_chart0 hfin hα hg β hgen)
    let xC := eC.symm (coordX k F)
    let V := Submodule.span k ({1, xC} : Set C.functionField)
    IsFree k C (adjoinOneDivisor k C xC) V ∧
      IsNonRemovableBasePoint k C (adjoinOneDivisor k C xC) V Q' ∧
      (∀ Q : CodimensionOnePoint C, IsBasePoint k C (adjoinOneDivisor k C xC) V Q ↔ Q = Q') ∧
      (∀ Q : CodimensionOnePoint C,
        IsNonRemovableBasePoint k C (adjoinOneDivisor k C xC) V Q ↔ Q = Q') ∧
      ¬ IsBasePointFree k C (adjoinOneDivisor k C xC) V := by
  intro hodd hF C _ Q' hs0 eC xC V
  have hthm := theorem_cone hfin hα hg hdeg β hgen hy h2 hf hβ hfα hP ht
  have hprin_iff : ∀ Q : CodimensionOnePoint C, IsPrincipalPencilStalk k C xC Q ↔ Q ≠ Q' :=
    hthm.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hfree : IsFree k C (adjoinOneDivisor k C xC) V := isFree_adjoinOneDivisor xC
  have hnr_iff : ∀ Q : CodimensionOnePoint C,
      IsNonRemovableBasePoint k C (adjoinOneDivisor k C xC) V Q ↔ Q = Q' := fun Q ↦
    (isNonRemovableBasePoint_adjoinOneDivisor_iff xC Q).trans
      (by rw [hprin_iff Q, not_not])
  have hbp_iff : ∀ Q : CodimensionOnePoint C,
      IsBasePoint k C (adjoinOneDivisor k C xC) V Q ↔ Q = Q' := fun Q ↦
    ⟨fun hbp ↦ (hnr_iff Q).mp ⟨hbp, fun s hsV hs0 ↦ by
        rw [(isFree_def _ _).mp hfree Q]
        exact (isBasePoint_def _ _ Q).mp hbp s hsV hs0⟩,
      fun hEq ↦ ((hnr_iff Q).mpr hEq).1⟩
  have hnr : IsNonRemovableBasePoint k C (adjoinOneDivisor k C xC) V Q' := (hnr_iff Q').mpr rfl
  exact ⟨hfree, hnr, hbp_iff, hnr_iff,
    fun hbpf ↦ (isBasePointFree_iff_forall_not_isBasePoint.mp hbpf) Q' hnr.1⟩

end ConeRulings

attribute [nolint defsWithUnderscore] IsNonRemovableBasePoint IsRemovableBasePoint
end Papers.arxiv_2609_22557
