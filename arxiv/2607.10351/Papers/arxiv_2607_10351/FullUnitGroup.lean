module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huynh Viet Khanh, Vo Hoang Thanh, "Matrix
   generators for the unit groups of $L_K(1,d)$", arXiv:2607.10351v1,
   https://arxiv.org/abs/2607.10351v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.KTheory.LeavittPathAlgebra.RoseKTheory
public import PaperLib.RingTheory.SimpleRing.PurelyInfiniteK1
public import Papers.arxiv_2607_10351.FinitenessAndCentralExt
public import Papers.arxiv_2607_10351.LeafMatrix
public import Papers.arxiv_2607_10351.TreeExpansions

import Mathlib.Algebra.Field.ZMod

/-!
# Matrix Generators, Full Unit Groups, and Finite Generation for $L_K(1, d)^\times$

This module formalizes the full unit group identifications and finite-generation criteria from
Sections 3, 4, 5, and 7 of Huynh Viet Khanh and Vo Hoang Thanh, *Matrix generators for the unit
groups of $L_K(1,d)$* (`arXiv:2607.10351v1`). The diagonal subalgebra
$\mathcal{D} \simeq_K C_{\mathrm{lc}}(\{0,1\}^{\mathbb{N}}, K)$ is formalized in
`Papers.arxiv_2607_10351.DiagonalSubalgebra`.

## Main declarations

* `Papers.arxiv_2607_10351.freelandSet`, `Papers.arxiv_2607_10351.freelandGL`,
  `Papers.arxiv_2607_10351.freelandGL_eq_leavittGL`: Freeland's single-leaf-set copies of
  $\mathrm{GL}_n(K)$ generate $\mathrm{LGL}_d(K)$ (Section 3).
* `Papers.arxiv_2607_10351.subsingleton_algebraicK1_leavittAlgebra_two`,
  `Papers.arxiv_2607_10351.isPerfect_units_leavittAlgebra_two`,
  `Papers.arxiv_2607_10351.elementarySubgroup_leavittAlgebra_two_eq_top`: $K_1(L_K(1, 2)) = 1$,
  perfection of $L_K(1, 2)^\times$, and $\mathrm{GL}_n = E_n$ for $n \ge 2$ (`prop:Kone-binary`).
* `Papers.arxiv_2607_10351.leavittGL_two_eq_top`,
  `Papers.arxiv_2607_10351.leafMatrixSet_two_ssubset_univ`: $\mathrm{LGL}_2(K) = L_K(1, 2)^\times$
  with $\mathrm{LM}_2(K) \subsetneq L_K(1, 2)^\times$ (`thm:all-units`).
* `Papers.arxiv_2607_10351.map_elementarySubgroup_thetaUnitsEquiv_two_eq_top`,
  `Papers.arxiv_2607_10351.closure_cornerTransvectionUnit_two_eq_top`,
  `Papers.arxiv_2607_10351.closure_petal_cornerTransvectionUnit_two_eq_top`: generation of
  $L_K(1, 2)^\times$ by corner transvections (`cor:fixed-corner-generation`).
* `Papers.arxiv_2607_10351.algebraicK1LeavittEquivQuotientPow`,
  `Papers.arxiv_2607_10351.leavittAlgebraAbelianizationEquiv`,
  `Papers.arxiv_2607_10351.exists_mul_mem_elementarySubgroup_map_diagonalSubgroup_leavittAlgebra`,
  `Papers.arxiv_2607_10351.leavittGL_eq_top`: $K_1(L_K(1, d)) \cong K^\times / (K^\times)^{d-1}$,
  $\mathrm{GL}_n(L_d) = E_n(L_d) D_n(K)$, and $\mathrm{LGL}_d(K) = L_K(1, d)^\times$ for $d \ge 2$
  (`thm:d-ary-all-units`).
* `Papers.arxiv_2607_10351.fg_elementarySubgroup_of_fg_ring`,
  `Papers.arxiv_2607_10351.fg_units_leavittAlgebra_iff_finite`,
  `Papers.arxiv_2607_10351.fg_units_leavittAlgebra_two_iff_finite`: finite generation of
  $L_K(1, d)^\times$ iff $K$ is finite (`thm:finite-generation`, `cor:d-ary-finite-generation`).
* `Papers.arxiv_2607_10351.witness_fullUnitGroup`: non-vacuity witness over $\mathbb{F}_2$ and
  $\mathbb{Q}$.

## Source correspondence

* Section 3 (`freelandGL_eq_leavittGL`), Section 4 (`prop:Kone-binary`, `thm:all-units`,
  `cor:fixed-corner-generation`), Section 5 (`thm:finite-generation`), and Section 7
  (`thm:d-ary-all-units`, `cor:d-ary-finite-generation`) of `arXiv:2607.10351v1`.

## Formalization Notes

None.
-/

public section

open scoped commutatorElement
open TauCeti TauCeti.LeavittPathAlgebra

universe u

namespace Papers.arxiv_2607_10351

/-! ### 1. Freeland's single-leaf-set copies of $\mathrm{GL}_n(K)$ -/

/-- The subset of units of $L_R(1, d)$ of the single-leaf-set form $u(C, U, C)$ for an ordered
$d$-ary leaf set $C$ and $U \in \mathrm{GL}_n(R)$ (Freeland's copies of $\mathrm{GL}_n(R)$,
Section 3 of `arXiv:2607.10351v1`). -/
noncomputable def freelandSet (R : Type*) [CommRing R] (d : ℕ) [NeZero d] :
    Set (leavittAlgebra R d)ˣ :=
  {u | ∃ (n : ℕ) (C : OrderedLeafSet d n) (U : GL (Fin n) R), leafMatrixUnit R C U C = u}

/-- Definitional expansion of `freelandSet`. -/
theorem freelandSet_def (R : Type*) [CommRing R] (d : ℕ) [NeZero d] :
    freelandSet R d =
      {u | ∃ (n : ℕ) (C : OrderedLeafSet d n) (U : GL (Fin n) R), leafMatrixUnit R C U C = u} := by
  rw [freelandSet]

/-- Membership characterization for `freelandSet`. -/
@[simp]
theorem mem_freelandSet_iff (R : Type*) [CommRing R] {d : ℕ} [NeZero d]
    {u : (leavittAlgebra R d)ˣ} :
    u ∈ freelandSet R d ↔
      ∃ (n : ℕ) (C : OrderedLeafSet d n) (U : GL (Fin n) R), leafMatrixUnit R C U C = u :=
  Iff.rfl

/-- The subgroup of $L_R(1, d)^\times$ generated by `freelandSet R d`. -/
noncomputable def freelandGL (R : Type*) [CommRing R] (d : ℕ) [NeZero d] :
    Subgroup (leavittAlgebra R d)ˣ :=
  Subgroup.closure (freelandSet R d)

/-- Definitional expansion of `freelandGL`. -/
theorem freelandGL_def (R : Type*) [CommRing R] (d : ℕ) [NeZero d] :
    freelandGL R d = Subgroup.closure (freelandSet R d) := by
  rw [freelandGL]

/-- Every single-leaf-set presentation belongs to $\mathrm{LM}_d(R)$. -/
theorem freelandSet_subset_leafMatrixSet (R : Type*) [CommRing R] (d : ℕ) [NeZero d] :
    freelandSet R d ⊆ leafMatrixSet R d := by
  rintro _ ⟨n, C, U, rfl⟩
  exact (mem_leafMatrixSet_iff R).mpr ⟨n, C, C, U, rfl⟩

/-- Freeland's subgroup is contained in $\mathrm{LGL}_d(R)$. -/
theorem freelandGL_le_leavittGL (R : Type*) [CommRing R] (d : ℕ) [NeZero d] :
    freelandGL R d ≤ leavittGL R d := by
  rw [freelandGL_def, leavittGL_def]
  exact Subgroup.closure_mono (freelandSet_subset_leafMatrixSet R d)

private theorem exists_freelandSet_eq_one_add_smul_realWord_mul_ghostWord (R : Type*) [CommRing R]
    {d : ℕ} [NeZero d] {α β : Word d} (h : PrefixIncomparable α β) (r : R) :
    ∃ u ∈ freelandSet R d,
      (u : leavittAlgebra R d) =
        1 + algebraMap R (leavittAlgebra R d) r * realWord R d α * ghostWord R d β := by
  let f : Fin 2 → Word d := ![α, β]
  have hf_inj : Function.Injective f := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [f, h.ne, h.ne.symm]
  have hf_incomp : ∀ i j : Fin 2, i ≠ j → PrefixIncomparable (f i) (f j) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [f]
  obtain ⟨n, C, ι, hι⟩ := OrderedLeafSet.exists_extension f hf_inj hf_incomp
  have h01 : ι 0 ≠ ι 1 := ι.injective.ne (by decide)
  let U : GL (Fin n) R := TauCeti.transvectionUnit h01 r
  refine ⟨leafMatrixUnit R C U C, ⟨n, C, U, rfl⟩, ?_⟩
  rw [coe_leafMatrixUnit, TauCeti.coe_transvectionUnit_eq_one_add_single, leafMatrix_add,
    leafMatrix_one, leafMatrix_single, hι 0, hι 1]
  rfl

private theorem cornerTransvectionUnit_mem_freelandGL (K : Type*) [CommRing K] {d : ℕ} [NeZero d]
    {ρ σ : Word d} (h : PrefixIncomparable ρ σ) (a : leavittAlgebra K d) :
    cornerTransvectionUnit K h a ∈ freelandGL K d := by
  by_cases hd : 2 ≤ d
  · have ha : a ∈ Submodule.span K (Set.range (lopatkinNamMonomial K d)) :=
      span_lopatkinNamMonomial_eq_top K hd ▸ Submodule.mem_top
    have hgen : ∀ z ∈ Submodule.span K (Set.range (lopatkinNamMonomial K d)),
        ∀ r : K, cornerTransvectionUnit K h (r • z) ∈ freelandGL K d := by
      intro z hz
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨p, rfl⟩ r
        rw [lopatkinNamMonomial_apply]
        have hincomp := prefixIncomparable_append_left h p.1.1 p.1.2
        obtain ⟨u, hu_mem, hu_val⟩ :=
          exists_freelandSet_eq_one_add_smul_realWord_mul_ghostWord K hincomp r
        have heq : cornerTransvectionUnit K h
            (r • (realWord K d p.1.1 * ghostWord K d p.1.2)) = u := by
          ext
          rw [coe_cornerTransvectionUnit, hu_val, Algebra.smul_def, realWord_append,
            ghostWord_append, ← mul_assoc (realWord K d ρ), ← Algebra.commutes]
          simp only [mul_assoc]
        rw [heq]
        exact Subgroup.subset_closure hu_mem
      · intro r; simp
      · intro x y _ _ hx hy r; rw [smul_add,
        cornerTransvectionUnit_add]; exact mul_mem (hx r) (hy r)
      · intro c x _ hx r; rw [smul_smul]; exact hx (r * c)
    simpa using hgen a ha 1
  · exfalso
    have _ : Subsingleton (Fin d) := ⟨fun x y ↦ Fin.ext (by omega)⟩
    rcases le_total ρ.length σ.length with hle | hle
    · exact (prefixIncomparable_iff.mp h).1
        (List.prefix_iff_getElem.mpr ⟨hle, fun _ _ ↦ Subsingleton.elim _ _⟩)
    · exact (prefixIncomparable_iff.mp h).2
        (List.prefix_iff_getElem.mpr ⟨hle, fun _ _ ↦ Subsingleton.elim _ _⟩)

private theorem map_elementarySubgroup_thetaUnitsEquiv_le_freelandGL (K : Type*) [Field K]
    {d n : ℕ} [NeZero d] (C : OrderedLeafSet d n) :
    (TauCeti.elementarySubgroup (Fin n) (leavittAlgebra K d)).map
      (thetaUnitsEquiv K C).toMonoidHom ≤ freelandGL K d := by
  rw [Subgroup.map_le_iff_le_comap, TauCeti.elementarySubgroup_le_iff]
  intro i j hij a
  rw [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, thetaUnitsEquiv_transvectionUnit]
  exact cornerTransvectionUnit_mem_freelandGL K (C.prefixIncomparable hij) a

/-! ### 2. Binary full unit group
(`prop:Kone-binary`, `thm:all-units`, `cor:fixed-corner-generation`) -/

/-- `prop:Kone-binary` (part 1): for every field $K$, $K_1(L_K(1, 2)) = 1$. -/
theorem subsingleton_algebraicK1_leavittAlgebra_two (K : Type u) [Field K] :
    Subsingleton (TauCeti.AlgebraicK1 (leavittAlgebra K 2)) :=
  PaperLib.Algebra.KTheory.subsingleton_roseAlgebraicK1_two K

/-- `prop:Kone-binary` (part 2): for every field $K$, the unit group $L_K(1, 2)^\times$ is
perfect. -/
theorem isPerfect_units_leavittAlgebra_two (K : Type u) [Field K] :
    Group.IsPerfect (leavittAlgebra K 2)ˣ := by
  have hker := (Ring.isPurelyInfiniteSimple_leavittAlgebra K (le_refl 2)).ker_ofUnits_eq_commutator
  refine ⟨eq_top_iff.mpr fun u _ ↦ ?_⟩
  rw [← hker, MonoidHom.mem_ker]
  exact (subsingleton_algebraicK1_leavittAlgebra_two K).elim _ _

/-- `prop:Kone-binary` (part 3): for every field $K$ and every $n \ge 2$,
$\mathrm{GL}_n(L_K(1, 2)) = E_n(L_K(1, 2))$. -/
theorem elementarySubgroup_leavittAlgebra_two_eq_top (K : Type u) [Field K] {n : ℕ}
    (hn : 2 ≤ n) :
    TauCeti.elementarySubgroup (Fin n) (leavittAlgebra K 2) = ⊤ := by
  have := isPerfect_units_leavittAlgebra_two K
  exact elementarySubgroup_eq_top_of_isGERing_of_isPerfect
    (Ring.isGERing_leavittAlgebra K (le_refl 2)) hn

/-- `thm:all-units`: for every field $K$, the Leavitt general linear group equals the full unit
group of $L_K(1, 2)$: $\mathrm{LGL}_2(K) = L_K(1, 2)^\times$. -/
theorem leavittGL_two_eq_top (K : Type u) [Field K] :
    leavittGL K 2 = ⊤ := by
  let C : OrderedLeafSet 2 2 := OrderedLeafSet.petals 2
  rw [eq_top_iff]
  intro u _
  have hU : (thetaUnitsEquiv K C).symm u ∈
      TauCeti.elementarySubgroup (Fin 2) (leavittAlgebra K 2) :=
    elementarySubgroup_leavittAlgebra_two_eq_top K (le_refl 2) ▸ Subgroup.mem_top _
  exact map_elementarySubgroup_thetaUnitsEquiv_le_leavittGL K C
    ⟨_, hU, (thetaUnitsEquiv K C).apply_symm_apply u⟩

/-- Single-leaf-set presentations are a strict subset of $L_K(1, 2)^\times$ while generating all
units (`prop:single-leaf-not-exhaustive` + `thm:all-units`). -/
theorem leafMatrixSet_two_ssubset_univ (K : Type u) [Field K] :
    leafMatrixSet K 2 ⊂ Set.univ := by
  refine Set.ssubset_univ_iff.mpr fun h ↦
    singleLeafCounterexampleUnit_notMem_leafMatrixSet K ?_
  rw [h]
  trivial

/-- `cor:fixed-corner-generation` (part 1): for every ordered binary leaf set $C$ of cardinality
$n \ge 2$, $\Theta_C(E_n(L_K(1, 2))) = L_K(1, 2)^\times$. -/
theorem map_elementarySubgroup_thetaUnitsEquiv_two_eq_top (K : Type u) [Field K] {n : ℕ}
    (hn : 2 ≤ n) (C : OrderedLeafSet 2 n) :
    (TauCeti.elementarySubgroup (Fin n) (leavittAlgebra K 2)).map
      (thetaUnitsEquiv K C).toMonoidHom = ⊤ := by
  rw [elementarySubgroup_leavittAlgebra_two_eq_top K hn]
  exact Subgroup.map_top_of_surjective _ (thetaUnitsEquiv K C).surjective

/-- `cor:fixed-corner-generation` (part 2): for every ordered binary leaf set
$C = (\gamma_1, \dots, \gamma_n)$ with $n \ge 2$,
$L_K(1, 2)^\times = \langle 1 + \gamma_i a \gamma_j^* : a \in L_K(1, 2),\; i \ne j \rangle$. -/
theorem closure_cornerTransvectionUnit_two_eq_top (K : Type u) [Field K] {n : ℕ} (hn : 2 ≤ n)
    (C : OrderedLeafSet 2 n) :
    Subgroup.closure {u : (leavittAlgebra K 2)ˣ |
      ∃ (i j : Fin n) (hij : i ≠ j) (a : leavittAlgebra K 2),
        cornerTransvectionUnit K (C.prefixIncomparable hij) a = u} = ⊤ := by
  rw [eq_top_iff, ← map_elementarySubgroup_thetaUnitsEquiv_two_eq_top K hn C,
    Subgroup.map_le_iff_le_comap, TauCeti.elementarySubgroup_le_iff]
  intro i j hij a
  rw [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, thetaUnitsEquiv_transvectionUnit]
  exact Subgroup.subset_closure ⟨i, j, hij, a, rfl⟩

/-- The binary petals `[0]` and `[1]` are prefix-incomparable. -/
theorem prefixIncomparable_zero_one : PrefixIncomparable ([0] : Word 2) [1] := by
  simp

/-- The binary petals `[1]` and `[0]` are prefix-incomparable. -/
theorem prefixIncomparable_one_zero : PrefixIncomparable ([1] : Word 2) [0] := by
  simp

/-- `cor:fixed-corner-generation` (part 3): in particular,
$L_K(1, 2)^\times = \langle 1 + e a f^*,\; 1 + f b e^* : a, b \in L_K(1, 2) \rangle$. -/
theorem closure_petal_cornerTransvectionUnit_two_eq_top (K : Type u) [Field K] :
    Subgroup.closure
      ({u : (leavittAlgebra K 2)ˣ |
          ∃ a : leavittAlgebra K 2,
            cornerTransvectionUnit K prefixIncomparable_zero_one a = u} ∪
        {u : (leavittAlgebra K 2)ˣ |
          ∃ b : leavittAlgebra K 2,
            cornerTransvectionUnit K prefixIncomparable_one_zero b = u}) =
      ⊤ := by
  let C : OrderedLeafSet 2 2 := OrderedLeafSet.petals 2
  rw [eq_top_iff, ← closure_cornerTransvectionUnit_two_eq_top K (le_refl 2) C]
  refine Subgroup.closure_mono ?_
  rintro _ ⟨i, j, hij, a, rfl⟩
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact Or.inl ⟨a, by ext; simp [C]⟩
  · exact Or.inr ⟨a, by ext; simp [C]⟩
  · exact absurd rfl hij

/-! ### 3. Higher-arity full unit group and $K_1(L_K(1, d))$
(`thm:d-ary-all-units` and Freeland subgroup equality) -/

/-- Explicit group isomorphism $K_1(L_K(1, d)) \simeq^* K^\times / (K^\times)^{d - 1}$ for a
field $K$ and $d \ge 2$ (`thm:d-ary-all-units`, proof step). -/
noncomputable def algebraicK1LeavittEquivQuotientPow (K : Type u) [Field K] {d : ℕ}
    (hd : 2 ≤ d) :
    TauCeti.AlgebraicK1 (leavittAlgebra K d) ≃*
      (Kˣ ⧸ (powMonoidHom (α := Kˣ) (d - 1)).range) :=
  (PaperLib.Algebra.KTheory.roseAlgebraicK1EquivQuotientPow K hd).symm

/-- Explicit abelianization isomorphism
$(L_K(1, d)^\times)_{\mathrm{ab}} \simeq^* K^\times / (K^\times)^{d - 1}$ for a field $K$ and
$d \ge 2$ (`thm:d-ary-all-units`, proof step). -/
noncomputable def leavittAlgebraAbelianizationEquiv (K : Type u) [Field K] {d : ℕ}
    (hd : 2 ≤ d) :
    Group.Abelianization (leavittAlgebra K d)ˣ ≃*
      (Kˣ ⧸ (powMonoidHom (α := Kˣ) (d - 1)).range) :=
  (Ring.unitsAbelianizationEquivLeavittAlgebra K hd).trans
    (algebraicK1LeavittEquivQuotientPow K hd)

/-- Surjectivity of the scalar unit map $K^\times \to (L_K(1, d)^\times)_{\mathrm{ab}}$ for
$d \ge 2$ (`thm:d-ary-all-units`, proof step combining Ara–Goodearl–Pardo and
Ara–Brustenga–Cortiñas). -/
theorem surjective_abelianization_scalar_leavittAlgebra (K : Type u) [Field K] {d : ℕ}
    (hd : 2 ≤ d) :
    Function.Surjective
      ((Group.Abelianization.of (G := (leavittAlgebra K d)ˣ)).comp
        (Units.map (algebraMap K (leavittAlgebra K d)).toMonoidHom)) := by
  let e := (Ring.isPurelyInfiniteSimple_leavittAlgebra K hd).unitsAbelianizationEquiv
  have hcomp : e.toMonoidHom.comp
      ((Group.Abelianization.of (G := (leavittAlgebra K d)ˣ)).comp
        (Units.map (algebraMap K (leavittAlgebra K d)).toMonoidHom)) =
      PaperLib.Algebra.KTheory.roseScalarK1Hom K d := by
    ext u
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, e,
      Ring.IsPurelyInfiniteSimple.unitsAbelianizationEquiv_of,
      PaperLib.Algebra.KTheory.roseScalarK1Hom_apply]
  intro y
  obtain ⟨u, hu⟩ := PaperLib.Algebra.KTheory.surjective_roseScalarK1Hom K hd (e y)
  exact ⟨u, e.injective ((DFunLike.congr_fun hcomp u).trans hu)⟩

/-- Matrix factorization $\mathrm{GL}_n(L_K(1, d)) = E_n(L_K(1, d)) \cdot D_n(K)$ for every field
$K$, every $d \ge 2$, and every $n \ge 2$ (`thm:d-ary-all-units`, proof step). -/
theorem exists_mul_mem_elementarySubgroup_map_diagonalSubgroup_leavittAlgebra (K : Type u)
    [Field K] {d : ℕ} (hd : 2 ≤ d) {n : ℕ} (hn : 2 ≤ n)
    (U : GL (Fin n) (leavittAlgebra K d)) :
    ∃ E ∈ TauCeti.elementarySubgroup (Fin n) (leavittAlgebra K d),
      ∃ D ∈ (diagonalSubgroup n K).map
          (Units.map (RingHom.mapMatrix (algebraMap K (leavittAlgebra K d))).toMonoidHom),
        U = E * D :=
  exists_mul_mem_elementarySubgroup_map_diagonalSubgroup
    (Ring.isGERing_leavittAlgebra K hd)
    (algebraMap K (leavittAlgebra K d))
    (fun c ↦ Subring.mem_center_iff.mpr fun a ↦ (Algebra.commutes c a).symm)
    (surjective_abelianization_scalar_leavittAlgebra K hd) hn U

private theorem thetaUnitsEquiv_map_matrix_eq_leafMatrixUnit (R : Type*) [CommRing R] {d n : ℕ}
    [NeZero d] (C : OrderedLeafSet d n) (M : GL (Fin n) R) :
    thetaUnitsEquiv R C
        (Units.map (RingHom.mapMatrix (algebraMap R (leavittAlgebra R d))).toMonoidHom M) =
      leafMatrixUnit R C M C := by
  ext
  rw [coe_thetaUnitsEquiv_apply, Units.coe_map, coe_leafMatrixUnit, leafMatrix_eq_thetaAlgEquiv]
  rfl

/-- Freeland's single-leaf-set subgroup equals the full unit group $L_K(1, d)^\times$ for every
field $K$ and every $d \ge 2$. -/
theorem freelandGL_eq_top (K : Type u) [Field K] {d : ℕ} [NeZero d] (hd : 2 ≤ d) :
    freelandGL K d = ⊤ := by
  let C : OrderedLeafSet d d := OrderedLeafSet.petals d
  rw [eq_top_iff]
  intro u _
  obtain ⟨E, hE, D, ⟨D₀, _, rfl⟩, hU_eq⟩ :=
    exists_mul_mem_elementarySubgroup_map_diagonalSubgroup_leavittAlgebra K hd hd
      ((thetaUnitsEquiv K C).symm u)
  have hu_eq : u = thetaUnitsEquiv K C E *
      thetaUnitsEquiv K C
        (Units.map (RingHom.mapMatrix (algebraMap K (leavittAlgebra K d))).toMonoidHom D₀) := by
    rw [← map_mul, ← hU_eq, (thetaUnitsEquiv K C).apply_symm_apply]
  rw [hu_eq, thetaUnitsEquiv_map_matrix_eq_leafMatrixUnit]
  exact mul_mem
    (map_elementarySubgroup_thetaUnitsEquiv_le_freelandGL K C ⟨E, hE, rfl⟩)
    (Subgroup.subset_closure ⟨d, C, D₀, rfl⟩)

/-- `thm:d-ary-all-units`: for every field $K$ and every $d \ge 2$,
$\mathrm{LGL}_d(K) = L_K(1, d)^\times$. -/
theorem leavittGL_eq_top (K : Type u) [Field K] {d : ℕ} [NeZero d] (hd : 2 ≤ d) :
    leavittGL K d = ⊤ :=
  eq_top_iff.mpr ((freelandGL_eq_top K hd) ▸ freelandGL_le_leavittGL K d)

/-- Freeland's single-leaf-set subgroup coincides with $\mathrm{LGL}_d(K)$ for every field $K$ and
every $d \ge 2$ (Section 3 of `arXiv:2607.10351v1`). -/
theorem freelandGL_eq_leavittGL (K : Type u) [Field K] {d : ℕ} [NeZero d] (hd : 2 ≤ d) :
    freelandGL K d = leavittGL K d := by
  rw [freelandGL_eq_top K hd, leavittGL_eq_top K hd]

/-! ### 4. Finite generation of $L_K(1, d)^\times$
(`thm:finite-generation`, `cor:d-ary-finite-generation`) -/

/-- If an associative unital ring `R` is generated as a unital ring by a finite subset `S`, then
for every `n ≥ 3`, the elementary matrix subgroup `TauCeti.elementarySubgroup (Fin n) R` is
finitely generated (`thm:finite-generation` and `cor:d-ary-finite-generation`, commutator subring
argument). -/
theorem fg_elementarySubgroup_of_fg_ring {R : Type u} [Ring R] {S : Set R} (hS_fin : S.Finite)
    (hS_cl : Subring.closure S = ⊤) {n : ℕ} (hn : 3 ≤ n) :
    Group.FG ↥(TauCeti.elementarySubgroup (Fin n) R) := by
  let P2 := {p : Fin n × Fin n // p.1 ≠ p.2}
  let S₁ : Set R := insert 1 S
  have hS₁_fin : S₁.Finite := hS_fin.insert 1
  have : Finite S₁ := hS₁_fin.to_subtype
  let el (i j : Fin n) (hij : i ≠ j) (a : R) : ↥(TauCeti.elementarySubgroup (Fin n) R) :=
    ⟨TauCeti.transvectionUnit hij a, TauCeti.transvectionUnit_mem_elementarySubgroup hij a⟩
  let genSet : Set ↥(TauCeti.elementarySubgroup (Fin n) R) :=
    Set.range fun q : P2 × S₁ ↦ el q.1.1.1 q.1.1.2 q.1.2 q.2.1
  have hgen_fin : genSet.Finite := Set.finite_range _
  let H : Subgroup ↥(TauCeti.elementarySubgroup (Fin n) R) := Subgroup.closure genSet
  let T : Subring R :=
    { carrier := {a : R | ∀ (i j : Fin n) (hij : i ≠ j), el i j hij a ∈ H}
      zero_mem' := fun i j hij ↦
        (Subtype.ext (TauCeti.transvectionUnit_zero hij) : el i j hij 0 = 1) ▸ H.one_mem
      one_mem' := fun i j hij ↦
        Subgroup.subset_closure ⟨(⟨(i, j), hij⟩, ⟨1, Set.mem_insert 1 S⟩), rfl⟩
      add_mem' := fun {a b} ha hb i j hij ↦
        (Subtype.ext (TauCeti.transvectionUnit_add hij a b) :
          el i j hij (a + b) = el i j hij a * el i j hij b) ▸
          H.mul_mem (ha i j hij) (hb i j hij)
      neg_mem' := fun {a} ha i j hij ↦
        (inv_eq_of_mul_eq_one_right (Subtype.ext (by
          simp [el, ← TauCeti.transvectionUnit_add])) :
          (el i j hij a)⁻¹ = el i j hij (-a)) ▸ H.inv_mem (ha i j hij)
      mul_mem' := fun {a b} ha hb i j hij ↦ by
        have ⟨k, hik, hkj⟩ : ∃ k : Fin n, i ≠ k ∧ k ≠ j := by
          let a₀ : Fin n := ⟨0, by omega⟩
          let b₀ : Fin n := ⟨1, by omega⟩
          let c₀ : Fin n := ⟨2, by omega⟩
          have hab : a₀ ≠ b₀ := Fin.ne_of_val_ne (show (0 : ℕ) ≠ 1 by decide)
          have hbc : b₀ ≠ c₀ := Fin.ne_of_val_ne (show (1 : ℕ) ≠ 2 by decide)
          have hac : a₀ ≠ c₀ := Fin.ne_of_val_ne (show (0 : ℕ) ≠ 2 by decide)
          by_cases hia : i = a₀
          · subst hia
            exact if hjb : j = b₀ then ⟨c₀, hac, hjb ▸ hbc.symm⟩ else ⟨b₀, hab, Ne.symm hjb⟩
          · by_cases hja : j = a₀
            · subst hja
              exact if hib : i = b₀ then ⟨c₀, hib ▸ hbc, hac.symm⟩ else ⟨b₀, hib, hab.symm⟩
            · exact ⟨a₀, hia, Ne.symm hja⟩
        have hcomm : el i j hij (a * b) = ⁅el i k hik a, el k j hkj b⁆ :=
          Subtype.ext (TauCeti.commutatorElement_transvectionUnit hik hkj hij a b).symm
        rw [hcomm, commutatorElement_def]
        exact H.mul_mem
          (H.mul_mem (H.mul_mem (ha i k hik) (hb k j hkj)) (H.inv_mem (ha i k hik)))
          (H.inv_mem (hb k j hkj)) }
  have hT_top : T = ⊤ := by
    rw [eq_top_iff, ← hS_cl, Subring.closure_le]
    exact fun s hs i j hij ↦
      Subgroup.subset_closure ⟨(⟨(i, j), hij⟩, ⟨s, Set.mem_insert_of_mem 1 hs⟩), rfl⟩
  have hH_top : H = ⊤ := by
    rw [eq_top_iff]
    have hle : TauCeti.elementarySubgroup (Fin n) R ≤
        H.map (TauCeti.elementarySubgroup (Fin n) R).subtype := by
      rw [TauCeti.elementarySubgroup_le_iff]
      intro i j hij a
      exact ⟨el i j hij a, (hT_top ▸ Subring.mem_top a) i j hij, rfl⟩
    rintro ⟨g, hg⟩ _
    obtain ⟨⟨h, hh⟩, hhH, hval⟩ := hle hg
    exact (Subtype.ext hval.symm :
      (⟨g, hg⟩ : ↥(TauCeti.elementarySubgroup (Fin n) R)) = ⟨h, hh⟩) ▸ hhH
  have : Finite genSet := hgen_fin.to_subtype
  have hH_fg : Group.FG H := inferInstance
  rw [hH_top] at hH_fg
  have := hH_fg
  exact Group.fg_of_surjective
    (show Function.Surjective Subgroup.topEquiv.toMonoidHom from Subgroup.topEquiv.surjective)

private theorem exists_finite_ring_generators_leavittAlgebra (K : Type u) [CommRing K] [Finite K]
    (d : ℕ) :
    ∃ S : Set (leavittAlgebra K d), S.Finite ∧ Subring.closure S = ⊤ := by
  let S : Set (leavittAlgebra K d) :=
    Set.range (algebraMap K (leavittAlgebra K d)) ∪
      Set.range (fun i : Fin d ↦ realArrow K (RoseQuiver.petal i)) ∪
      Set.range (fun i : Fin d ↦ ghostArrow K (RoseQuiver.petal i))
  refine ⟨S, ((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _),
    eq_top_iff.mpr ?_⟩
  let A : Subalgebra K (leavittAlgebra K d) :=
    { Subring.closure S with
      algebraMap_mem' := fun c ↦ Subring.subset_closure (Or.inl (Or.inl ⟨c, rfl⟩)) }
  have hA_top : A = ⊤ := by
    rw [eq_top_iff, ← TauCeti.LeavittPathAlgebra.adjoin_generators K (RoseQuiver d),
      Algebra.adjoin_le_iff]
    rintro z ((⟨u, rfl⟩ | ⟨⟨u, v, e⟩, rfl⟩) | ⟨⟨u, v, e⟩, rfl⟩)
    · cases u; rw [vertex_roseQuiver_eq_one]; exact A.one_mem
    · cases u; cases v
      change realArrow K e ∈ Subring.closure S
      rw [← RoseQuiver.petal_def e]
      exact Subring.subset_closure (Or.inl (Or.inr ⟨e, rfl⟩))
    · cases u; cases v
      change ghostArrow K e ∈ Subring.closure S
      rw [← RoseQuiver.petal_def e]
      exact Subring.subset_closure (Or.inr ⟨e, rfl⟩)
  intro x _
  have hxA : x ∈ A := by rw [hA_top]; exact Algebra.mem_top
  exact hxA

/-- Sufficiency direction of `thm:finite-generation` and `cor:d-ary-finite-generation`: if $K$ is a
finite field and $d \ge 2$, then $L_K(1, d)^\times$ is finitely generated. -/
theorem fg_units_leavittAlgebra_of_finite (K : Type u) [Field K] [Finite K] {d : ℕ}
    (hd : 2 ≤ d) :
    Group.FG (leavittAlgebra K d)ˣ := by
  let _ : NeZero d := ⟨by omega⟩
  let n : ℕ := 1 + 2 * (d - 1)
  have hn3 : 3 ≤ n := by omega
  let C : OrderedLeafSet d n := iteratedLeafSet d 2
  obtain ⟨S, hS_fin, hS_cl⟩ := exists_finite_ring_generators_leavittAlgebra K d
  have hE_fg : Group.FG ↥(TauCeti.elementarySubgroup (Fin n) (leavittAlgebra K d)) :=
    fg_elementarySubgroup_of_fg_ring hS_fin hS_cl hn3
  obtain ⟨FE, hFE⟩ := Group.fg_iff.mp hE_fg
  let mapGL : GL (Fin n) K →* GL (Fin n) (leavittAlgebra K d) :=
    Units.map (RingHom.mapMatrix (algebraMap K (leavittAlgebra K d))).toMonoidHom
  let genE : Set (GL (Fin n) (leavittAlgebra K d)) :=
    (TauCeti.elementarySubgroup (Fin n) (leavittAlgebra K d)).subtype '' FE
  let genD : Set (GL (Fin n) (leavittAlgebra K d)) :=
    Set.range fun t : Fin n → Kˣ ↦ mapGL (TauCeti.diagGL t)
  have hcl_top : Subgroup.closure (genE ∪ genD) = ⊤ := by
    rw [eq_top_iff]
    intro U _
    obtain ⟨E, hE, D, ⟨D₀, hD₀, rfl⟩, rfl⟩ :=
      exists_mul_mem_elementarySubgroup_map_diagonalSubgroup_leavittAlgebra K hd (by omega) U
    obtain ⟨t, rfl⟩ := mem_diagonalSubgroup_iff_exists_diagGL.mp hD₀
    have hE_mem : E ∈ Subgroup.closure (genE ∪ genD) := by
      have hmap : (Subgroup.closure FE).map
          (TauCeti.elementarySubgroup (Fin n) (leavittAlgebra K d)).subtype ≤
          Subgroup.closure (genE ∪ genD) := by
        rw [MonoidHom.map_closure]
        exact Subgroup.closure_mono Set.subset_union_left
      exact hmap ⟨⟨E, hE⟩, hFE.1 ▸ Subgroup.mem_top _, rfl⟩
    exact Subgroup.mul_mem _ hE_mem (Subgroup.subset_closure (Or.inr ⟨t, rfl⟩))
  have : Group.FG (GL (Fin n) (leavittAlgebra K d)) :=
    Group.fg_iff.mpr ⟨genE ∪ genD, hcl_top, (hFE.2.image _).union (Set.finite_range _)⟩
  exact Group.fg_of_surjective
    (show Function.Surjective (thetaUnitsEquiv K C).toMonoidHom
      from (thetaUnitsEquiv K C).surjective)

/-- `cor:d-ary-finite-generation`: for every field $K$ and every $d \ge 2$, the unit group
$L_K(1, d)^\times$ is finitely generated if and only if $K$ is finite. -/
theorem fg_units_leavittAlgebra_iff_finite (K : Type u) [Field K] {d : ℕ} (hd : 2 ≤ d) :
    Group.FG (leavittAlgebra K d)ˣ ↔ Finite K :=
  ⟨fun hfg ↦ finite_of_fg_units_leavittAlgebra K hd hfg,
    fun hfin ↦ @fg_units_leavittAlgebra_of_finite K _ hfin d hd⟩

/-- `thm:finite-generation`: for every field $K$, the unit group $L_K(1, 2)^\times$ is finitely
generated if and only if $K$ is finite. -/
theorem fg_units_leavittAlgebra_two_iff_finite (K : Type u) [Field K] :
    Group.FG (leavittAlgebra K 2)ˣ ↔ Finite K :=
  fg_units_leavittAlgebra_iff_finite K (le_refl 2)

/-! ### 5. Non-vacuity witness -/

/-- Non-vacuity witness instantiating finite generation of $L_{\mathbb{F}_2}(1, 2)^\times$,
$\mathrm{LGL}_3(\mathbb{F}_2) = L_{\mathbb{F}_2}(1, 3)^\times$,
`freelandGL (ZMod 2) 2 = leavittGL (ZMod 2) 2`, the abelianization isomorphism
$(L_{\mathbb{Q}}(1, 3)^\times)_{\mathrm{ab}} \simeq^* \mathbb{Q}^\times / (\mathbb{Q}^\times)^2$,
and non-finite generation of $L_{\mathbb{Q}}(1, 2)^\times$. -/
theorem witness_fullUnitGroup :
    Group.FG (leavittAlgebra (ZMod 2) 2)ˣ ∧
      leavittGL (ZMod 2) 3 = ⊤ ∧
      freelandGL (ZMod 2) 2 = leavittGL (ZMod 2) 2 ∧
      Nonempty
        (Group.Abelianization (leavittAlgebra ℚ 3)ˣ ≃*
          (ℚˣ ⧸ (powMonoidHom (α := ℚˣ) (3 - 1)).range)) ∧
      ¬ Group.FG (leavittAlgebra ℚ 2)ˣ := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨(fg_units_leavittAlgebra_two_iff_finite (ZMod 2)).mpr inferInstance,
    leavittGL_eq_top (ZMod 2) (by decide : 2 ≤ 3),
    freelandGL_eq_leavittGL (ZMod 2) (le_refl 2),
    ⟨leavittAlgebraAbelianizationEquiv ℚ (by decide : 2 ≤ 3)⟩,
    fun hfg ↦ @not_finite ℚ inferInstance ((fg_units_leavittAlgebra_two_iff_finite ℚ).mp hfg)⟩

end Papers.arxiv_2607_10351

end
