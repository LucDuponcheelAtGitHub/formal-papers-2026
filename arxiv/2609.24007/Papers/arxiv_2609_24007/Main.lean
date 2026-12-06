module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weiheng Xia, "The Auslander--Reiten
   conjecture for quantum complete intersections", arXiv:2609.24007 (v1),
   https://arxiv.org/abs/2609.24007. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.ArtinAlgebra.IgusaTodorov.Basic
public import PaperLib.RepresentationTheory.ArtinAlgebra.IgusaTodorov.TachikawaConjecture
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Papers.arxiv_2609_24007.IntermediateTwist

import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.Tactic.FinCases
import TauCeti.RingTheory.KrullSchmidt.DirectSum
import TauCeti.RingTheory.KrullSchmidt.Indecomposable

/-!
# Main Projectivity Criterion, Auslander--Reiten Conjecture, and Liu--Schulz Algebras

This module completes the formalization of the main theorem and corollaries of Weiheng Xia,
*"The Auslander--Reiten conjecture for quantum complete intersections"*, `arXiv:2609.24007v1`
(`Theorem A` in Section 1, lines 94--116, and `thm:main`, `cor:ARC`, `cor:LS` in Section 4,
lines 474--645):

1. **Main projectivity criterion** (`Theorem A` / `\label{thm:main}`, lines 105--112 & 474--588):
   over an algebraically closed field `k`, finite-step backward induction along the intermediate
   quantum complete intersections `B_j` (`QCIStepAlg`) via graded Zhang twists and Amiot--Oppermann
   gradability reduces vanishing of $\mathrm{Ext}^1$ and $\mathrm{Ext}^2$ to the commutative
   truncated polynomial base case (`TruncPoly`), yielding projectivity; over an arbitrary field `k`,
   scalar extension to `AlgebraicClosure k` descends projectivity (`projective_of_ext_one_two_zero`)
   and freeness (`free_of_ext_one_two_zero`). Variants without `[NeZero c]` and phrased via
   `FiniteDimensional k` are also provided.
2. **Auslander--Reiten conjecture and Tachikawa's second conjecture** (`\label{cor:ARC}`,
   lines 81--84 & 590--598): automatic vanishing of $\mathrm{Ext}_A^{>0}(M, A)$ from two-sided
   self-injectivity (`subsingleton_ext_qciAlg_self`), equivalence of ARC and TC2 on
   `QCIAlg k a q`, and unconditional proofs of `PaperLib.Algebra.TachikawaSecondConjectureFor` and
   `PaperLib.Algebra.AuslanderReitenConjectureFor`.
3. **Liu--Schulz algebras** (`\label{cor:LS}`, lines 600--645): direct quotient presentation of
   $\Lambda_q = k\langle x, y, z \rangle / (x^2, y^2, z^2, yx + q xy, zy + q yz, xz + q zx)$
   (`LiuSchulzAlg`), explicit isomorphism with `QCIAlg k ![2, 2, 2] (liuSchulzQCIParam q)` where
   $(q_{12}, q_{13}, q_{23}) = (-q^{-1}, -q, -q^{-1})$, dimension `8`, explicit monomial basis,
   locality, degree-three commutation relations, symmetry of the Frobenius functional extracting
   the coefficient of `xyz` (`isSymmetricFrobeniusFunctional_liuSchulzFrobeniusFunctional`),
   the $\mathrm{Ext}^1 = \mathrm{Ext}^2 = 0 \Rightarrow \text{projective}$ criterion, ARC, TC2,
   and intended-domain positive and non-projective negative witnesses over `ℚ` at `q = 2`.

All declarations are proved under standard Lean axioms together with the allowlisted
Avramov--Buchweitz pillar inherited from `IntermediateTwist`.

## Source correspondence

* Section 1 `Theorem A` & Section 4.1 `\label{thm:main}` (L105--112 & L474--588):
  `projective_qciStepAlg_of_ext_one_two_zero_isAlgClosed`,
  `projective_of_ext_one_two_zero_isAlgClosed`, `projective_of_ext_one_two_zero`,
  `free_of_projective_qciAlg`, `free_of_ext_one_two_zero`,
  `projective_of_ext_one_two_zero_any_c`, `projective_of_ext_one_two_zero_of_finiteDimensional`.
* Section 4.1 `\label{cor:ARC}` (L81--84 & L590--598): `subsingleton_ext_qciAlg_self`,
  `isLeftOrthogonalToSelf_qciAlg`, `qci_auslanderReitenConjectureFor_iff_tachikawaSecondConjecture`,
  `qci_tachikawaSecondConjecture`, `qci_auslanderReitenConjectureFor`.
* Section 4.1 `\label{cor:LS}` (L600--645): `LiuSchulzAlg`, `liuSchulzEquivQCI`,
  `liuSchulzBasis`, `finrank_liuSchulzAlg`, `isLocalRing_liuSchulzAlg`,
  `liuSchulzFrobeniusFunctional`, `isSymmetricFrobeniusFunctional_liuSchulzFrobeniusFunctional`,
  `nakayamaAut_liuSchulzAlg_eq_refl`, `liuSchulz_projective_of_ext_one_two_zero`,
  `liuSchulz_projective_of_ext_one_two_zero_of_finiteDimensional`,
  `liuSchulz_tachikawaSecondConjecture`, `liuSchulz_auslanderReitenConjectureFor`,
  `liuSchulz_rat_two_nonvacuity_witness`,
  `liuSchulz_rat_two_augmentation_nonprojective_witness`.

## Formalization notes

None.
-/

public section

open scoped DirectSum TensorProduct

namespace Papers.arxiv_2609_24007

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

universe u

/-! ### 1. Main Projectivity Criterion (`Theorem A` / `thm:main`, L105--112 & L474--588) -/

section MainTheorem

/-- Over a finite-dimensional `k`-algebra `A`, finite generation of a left `A`-module `M` is
equivalent to finite-dimensionality of its underlying `k`-vector space. -/
theorem finite_iff_finiteDimensional_restrictScalars (k : Type u) [Field k]
    (A : Type u) [Ring A] [Algebra k A] [FiniteDimensional k A] (M : ModuleCat.{u} A) :
    Module.Finite A M ↔
      FiniteDimensional k ((ModuleCat.restrictScalars (algebraMap k A)).obj M) := by
  let V := (ModuleCat.restrictScalars (algebraMap k A)).obj M
  have : IsScalarTower k A V :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
  · have : Module.Finite A V := ‹Module.Finite A M›
    exact Module.Finite.trans A V
  · exact Module.Finite.of_restrictScalars_finite k A V

private lemma exists_isUnit_of_sum_eq_one {R : Type*} [Ring R] [IsLocalRing R] {ι : Type*}
    (s : Finset ι) (f : ι → R) (hsum : ∑ i ∈ s, f i = 1) :
    ∃ i ∈ s, IsUnit (f i) := by
  by_contra hall
  push Not at hall
  have hnonunit : ∀ t : Finset ι, (∀ i ∈ t, ¬ IsUnit (f i)) → ∑ i ∈ t, f i ∈ nonunits R := by
    classical
    intro t ht
    induction t using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, mem_nonunits_iff]
      exact not_isUnit_zero
    | insert a t hat ih =>
      rw [Finset.sum_insert hat]
      refine IsLocalRing.nonunits_add ?_ (ih fun i hi ↦ ht i (Finset.mem_insert_of_mem hi))
      rw [mem_nonunits_iff]
      exact ht a (Finset.mem_insert_self a t)
  have h1 : (1 : R) ∈ nonunits R := hsum ▸ hnonunit s hall
  exact (mem_nonunits_iff.mp h1) isUnit_one

/-- Every finitely generated projective left module over a finite-dimensional local `k`-algebra is
free. -/
theorem free_of_projective_of_isLocalRing_of_finiteDimensional (k : Type u) [Field k]
    (A : Type u) [Ring A] [Algebra k A] [FiniteDimensional k A] [IsLocalRing A]
    (P : ModuleCat.{u} A) [Module.Finite A P] [Projective P] :
    Module.Free A P := by
  have : IsNoetherianRing A := IsNoetherianRing.of_finite k A
  have : IsArtinianRing A := isArtinian_of_tower k inferInstance
  have : IsArtinian A P := inferInstance
  have : Module.Projective A P := (IsProjective.iff_projective (P := P)).mpr inferInstance
  obtain ⟨s, hs_ind, ⟨eP⟩⟩ := TauCeti.exists_linearEquiv_directSum_isIndecomposableModule
    (A := A) (M := P)
  have hA_ind : TauCeti.IsIndecomposableModule A A := TauCeti.isIndecomposableModule_self A
  have hsummand_equiv : ∀ N : s, Nonempty ((N : Submodule A P) ≃ₗ[A] A) := by
    intro ⟨N, hN⟩
    have hN_ind : TauCeti.IsIndecomposableModule A N := hs_ind N hN
    let _ : Nontrivial N := hN_ind.nontrivial
    let projN : P →ₗ[A] N :=
      (DirectSum.component A s (fun Q : s ↦ (Q : Submodule A P)) ⟨N, hN⟩).comp eP.toLinearMap
    let inclN : N →ₗ[A] P :=
      eP.symm.toLinearMap.comp (DirectSum.lof A s (fun Q : s ↦ (Q : Submodule A P)) ⟨N, hN⟩)
    have hretr : projN.comp inclN = LinearMap.id := by
      ext x
      simp [projN, inclN]
    have hprojN_surj : Function.Surjective projN := fun x ↦
      ⟨inclN x, LinearMap.congr_fun hretr x⟩
    have : Module.Finite A N := Module.Finite.of_surjective projN hprojN_surj
    have : IsNoetherian A N := isNoetherian_of_isNoetherianRing_of_finite A N
    have : IsArtinian A N := inferInstance
    have hN_proj : Module.Projective A N :=
      Module.Projective.of_split inclN projN hretr
    have hN_fl : IsFiniteLength A N :=
      isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩
    let _ : IsLocalRing (Module.End A N) :=
      TauCeti.isLocalRing_end_of_isIndecomposable hN_fl hN_ind
    obtain ⟨m, f, hf⟩ := Module.Finite.exists_fin' (R := A) (M := N)
    obtain ⟨g, hg⟩ := Module.projective_lifting_property f LinearMap.id hf
    have hsum_id : (∑ i : Fin m,
        (f.comp (LinearMap.single A (fun _ : Fin m ↦ A) i)).comp
          ((LinearMap.proj i).comp g) : Module.End A N) = 1 := by
      apply LinearMap.ext
      intro x
      rw [one_apply_eq_self]
      have hx : g x = ∑ i : Fin m, LinearMap.single A (fun _ : Fin m ↦ A) i (g x i) := by
        ext j
        simp [Finset.sum_apply, LinearMap.single_apply]
      calc
        (∑ i : Fin m, (f.comp (LinearMap.single A (fun _ : Fin m ↦ A) i)).comp
            ((LinearMap.proj i).comp g)) x
          = ∑ i : Fin m, f (LinearMap.single A (fun _ : Fin m ↦ A) i (g x i)) := by
              simp [LinearMap.sum_apply]
        _ = f (∑ i : Fin m, LinearMap.single A (fun _ : Fin m ↦ A) i (g x i)) :=
              (map_sum f _ _).symm
        _ = f (g x) := by rw [← hx]
        _ = x := LinearMap.congr_fun hg x
    obtain ⟨i, _, ⟨u, hu⟩⟩ := exists_isUnit_of_sum_eq_one Finset.univ _ hsum_id
    have hbij_comp : Function.Bijective
        ((f.comp (LinearMap.single A (fun _ : Fin m ↦ A) i)).comp
          ((LinearMap.proj i).comp g)) := by
      rw [← hu]
      refine ⟨fun x y hxy ↦ ?_, fun y ↦ ⟨(u.inv : Module.End A N) y, ?_⟩⟩
      · have hmul := congrArg (u.inv : Module.End A N) hxy
        have h1 : ((u.inv * u.val : Module.End A N)) x =
            ((u.inv * u.val : Module.End A N)) y := by
          simpa only [mul_apply_eq_comp] using hmul
        simpa only [u.inv_val, one_apply_eq_self] using h1
      · have h2 := LinearMap.congr_fun (u.val_inv : u.val * u.inv = 1) y
        simpa only [mul_apply_eq_comp, one_apply_eq_self] using h2
    have hbij_proj : Function.Bijective ((LinearMap.proj i).comp g : N →ₗ[A] A) :=
      hA_ind.bijective_of_bijective_comp hbij_comp
    exact ⟨LinearEquiv.ofBijective ((LinearMap.proj i).comp g) hbij_proj⟩
  classical
  let eSummand : ∀ Q : s, (Q : Submodule A P) ≃ₗ[A] A := fun Q ↦
    Classical.choice (hsummand_equiv Q)
  let eDS : (⨁ Q : s, (Q : Submodule A P)) ≃ₗ[A] (⨁ _ : s, A) :=
    LinearEquiv.ofLinearMap
      (DirectSum.toModule A s _ fun Q ↦
        (DirectSum.lof A s (fun _ : s ↦ A) Q).comp (eSummand Q).toLinearMap)
      (DirectSum.toModule A s _ fun Q ↦
        (DirectSum.lof A s (fun R : s ↦ (R : Submodule A P)) Q).comp
          (eSummand Q).symm.toLinearMap)
      (by ext Q a; simp)
      (by ext Q x; simp)
  let eSum : (⨁ Q : s, (Q : Submodule A P)) ≃ₗ[A] (s → A) :=
    eDS.trans (DirectSum.linearEquivFunOnFintype A s (fun _ ↦ A))
  exact Module.Free.of_equiv (eP.trans eSum).symm

/-- Stage-`m` induction over an algebraically closed field `k`: for every `m < c` and every
finitely generated left module `M_m` over the intermediate quantum complete intersection
`QCIStepAlg k a q ⟨m, hm⟩` with vanishing first and second self-extensions, `M_m` is projective. -/
theorem projective_qciStepAlg_of_ext_one_two_zero_isAlgClosed (k : Type u) [Field k]
    [IsAlgClosed k] {c : ℕ} (a : Fin c → ℕ) (q : Fin c → Fin c → kˣ) (ha : ∀ i : Fin c, 2 ≤ a i) :
    ∀ (m : ℕ) (hm : m < c) (M_m : ModuleCat.{u} (QCIStepAlg k a q ⟨m, hm⟩))
      [Module.Finite (QCIStepAlg k a q ⟨m, hm⟩) M_m],
      Subsingleton (Ext.{u} M_m M_m 1) → Subsingleton (Ext.{u} M_m M_m 2) → Projective M_m
  | 0, hm, M_0, _, _, hExt2 => by
      let φ := (qciStepZeroEquivTruncPoly k a q hm).symm
      let L := (ModuleCat.restrictScalars φ.toRingHom).obj M_0
      have : Module.Finite (TruncPoly k a) L :=
        (finite_restrictScalarsAlgEquiv_iff φ M_0).mpr inferInstance
      have hExt2_L : Subsingleton (Ext.{u} L L 2) :=
        (subsingleton_ext_restrictScalarsAlgEquiv_iff φ M_0 M_0 2).mpr hExt2
      have hProj_L : Projective L := projective_of_ext_two_zero_truncPoly k a ha L hExt2_L
      exact (projective_restrictScalarsAlgEquiv_iff φ M_0).mp hProj_L
  | m + 1, hm, M_succ, _, hExt1, hExt2 => by
      obtain ⟨M_prev, hM_prev_fin, _, hExt1_prev, hExt2_prev, hProj_iff⟩ :=
        exists_step_module_transport k a q ha hm M_succ hExt1 hExt2
      have hProj_prev : Projective M_prev :=
        @projective_qciStepAlg_of_ext_one_two_zero_isAlgClosed k _ _ c a q ha
          m (Nat.lt_of_succ_lt hm) M_prev hM_prev_fin hExt1_prev hExt2_prev
      exact hProj_iff.mp hProj_prev

/-- Over an algebraically closed field `k`, every finitely generated left module `M` over a
quantum complete intersection `QCIAlg k a q` (`c ≥ 1`, `a_i ≥ 2`) satisfying
$\mathrm{Ext}_A^1(M, M) = 0$ and $\mathrm{Ext}_A^2(M, M) = 0$ is projective. -/
theorem projective_of_ext_one_two_zero_isAlgClosed (k : Type u) [Field k] [IsAlgClosed k]
    {c : ℕ} [NeZero c] (a : Fin c → ℕ) (q : Fin c → Fin c → kˣ) (ha : ∀ i : Fin c, 2 ≤ a i)
    (M : ModuleCat.{u} (QCIAlg k a q)) [Module.Finite (QCIAlg k a q) M]
    (hExt1 : Subsingleton (Ext.{u} M M 1)) (hExt2 : Subsingleton (Ext.{u} M M 2)) :
    Projective M := by
  have hc : 0 < c := NeZero.pos c
  let φ := qciStepLastEquiv k a q hc
  let M_last := (ModuleCat.restrictScalars φ.toRingHom).obj M
  have : Module.Finite (QCIStepAlg k a q ⟨c - 1, Nat.sub_lt hc zero_lt_one⟩) M_last :=
    (finite_restrictScalarsAlgEquiv_iff φ M).mpr inferInstance
  have h1 : Subsingleton (Ext.{u} M_last M_last 1) :=
    (subsingleton_ext_restrictScalarsAlgEquiv_iff φ M M 1).mpr hExt1
  have h2 : Subsingleton (Ext.{u} M_last M_last 2) :=
    (subsingleton_ext_restrictScalarsAlgEquiv_iff φ M M 2).mpr hExt2
  have hProj_last : Projective M_last :=
    projective_qciStepAlg_of_ext_one_two_zero_isAlgClosed k a q ha
      (c - 1) (Nat.sub_lt hc zero_lt_one) M_last h1 h2
  exact (projective_restrictScalarsAlgEquiv_iff φ M).mp hProj_last

/-- Over any field `k`, every finitely generated left module `M` over a quantum complete
intersection `QCIAlg k a q` (`c ≥ 1`, `a_i ≥ 2`) satisfying $\mathrm{Ext}_A^1(M, M) = 0$ and
$\mathrm{Ext}_A^2(M, M) = 0$ is projective. -/
theorem projective_of_ext_one_two_zero (k : Type u) [Field k] {c : ℕ} [NeZero c]
    (a : Fin c → ℕ) (q : Fin c → Fin c → kˣ) (ha : ∀ i : Fin c, 2 ≤ a i)
    (M : ModuleCat.{u} (QCIAlg k a q)) [Module.Finite (QCIAlg k a q) M]
    (hExt1 : Subsingleton (Ext.{u} M M 1)) (hExt2 : Subsingleton (Ext.{u} M M 2)) :
    Projective M := by
  have : FiniteDimensional k (QCIAlg k a q) := finiteDimensional_qciAlg k a q ha
  let K : Type u := AlgebraicClosure k
  let M_K : ModuleCat.{u} (K ⊗[k] QCIAlg k a q) := (scalarExtFunctor k K).obj M
  have hExt1_MK : Subsingleton (Ext.{u} M_K M_K 1) :=
    (subsingleton_ext_scalarExt_iff k K M M 1).mpr hExt1
  have hExt2_MK : Subsingleton (Ext.{u} M_K M_K 2) :=
    (subsingleton_ext_scalarExt_iff k K M M 2).mpr hExt2
  let ψ := (qciBaseChangeAlgEquiv k K a q).symm
  let N_K := (ModuleCat.restrictScalars ψ.toRingHom).obj M_K
  have : Module.Finite (QCIAlg K a (qciBaseChangeParam k K q)) N_K :=
    (finite_restrictScalarsAlgEquiv_iff ψ M_K).mpr inferInstance
  have hExt1_NK : Subsingleton (Ext.{u} N_K N_K 1) :=
    (subsingleton_ext_restrictScalarsAlgEquiv_iff ψ M_K M_K 1).mpr hExt1_MK
  have hExt2_NK : Subsingleton (Ext.{u} N_K N_K 2) :=
    (subsingleton_ext_restrictScalarsAlgEquiv_iff ψ M_K M_K 2).mpr hExt2_MK
  have hProj_NK : Projective N_K :=
    projective_of_ext_one_two_zero_isAlgClosed K a (qciBaseChangeParam k K q) ha
      N_K hExt1_NK hExt2_NK
  have hProj_MK : Projective M_K :=
    (projective_restrictScalarsAlgEquiv_iff ψ M_K).mp hProj_NK
  exact (projective_scalarExt_iff k K M).mp hProj_MK

/-- Over any field `k`, every finitely generated projective left module over `QCIAlg k a q`
(`a_i ≥ 2`) is free. -/
theorem free_of_projective_qciAlg (k : Type u) [Field k] {c : ℕ}
    (a : Fin c → ℕ) (q : Fin c → Fin c → kˣ) (ha : ∀ i : Fin c, 2 ≤ a i)
    (M : ModuleCat.{u} (QCIAlg k a q)) [Module.Finite (QCIAlg k a q) M] [Projective M] :
    Module.Free (QCIAlg k a q) M := by
  have : FiniteDimensional k (QCIAlg k a q) := finiteDimensional_qciAlg k a q ha
  let _ : IsLocalRing (QCIAlg k a q) := isLocalRing_qciAlg k a q ha
  exact free_of_projective_of_isLocalRing_of_finiteDimensional k (QCIAlg k a q) M

/-- Over any field `k`, every finitely generated left module `M` over `QCIAlg k a q` (`c ≥ 1`,
`a_i ≥ 2`) satisfying $\mathrm{Ext}_A^1(M, M) = 0$ and $\mathrm{Ext}_A^2(M, M) = 0$ is free. -/
theorem free_of_ext_one_two_zero (k : Type u) [Field k] {c : ℕ} [NeZero c]
    (a : Fin c → ℕ) (q : Fin c → Fin c → kˣ) (ha : ∀ i : Fin c, 2 ≤ a i)
    (M : ModuleCat.{u} (QCIAlg k a q)) [Module.Finite (QCIAlg k a q) M]
    (hExt1 : Subsingleton (Ext.{u} M M 1)) (hExt2 : Subsingleton (Ext.{u} M M 2)) :
    Module.Free (QCIAlg k a q) M := by
  have : Projective M := projective_of_ext_one_two_zero k a q ha M hExt1 hExt2
  exact free_of_projective_qciAlg k a q ha M

/-- Over any field `k` and any number of generators `c : ℕ` (including the degenerate `c = 0` case
where `QCIAlg k a q ≃ₐ[k] k`), vanishing of $\mathrm{Ext}_A^1(M, M)$ and
$\mathrm{Ext}_A^2(M, M)$ implies projectivity of every finitely generated left module `M`. -/
theorem projective_of_ext_one_two_zero_any_c (k : Type u) [Field k] {c : ℕ}
    (a : Fin c → ℕ) (q : Fin c → Fin c → kˣ) (ha : ∀ i : Fin c, 2 ≤ a i)
    (M : ModuleCat.{u} (QCIAlg k a q)) [Module.Finite (QCIAlg k a q) M]
    (hExt1 : Subsingleton (Ext.{u} M M 1)) (hExt2 : Subsingleton (Ext.{u} M M 2)) :
    Projective M := by
  by_cases hc : c = 0
  · subst hc
    have : FiniteDimensional k (QCIAlg k a q) := finiteDimensional_qciAlg k a q ha
    have : Nontrivial (QCIAlg k a q) := nontrivial_qciAlg k a q ha
    have hfr : Module.finrank k (QCIAlg k a q) = 1 := by
      rw [finrank_qciAlg k a q ha]
      simp
    have hinj : Function.Injective (Algebra.ofId k (QCIAlg k a q)) :=
      (algebraMap k (QCIAlg k a q)).injective
    have hsurj : Function.Surjective (Algebra.ofId k (QCIAlg k a q)).toLinearMap :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by rw [Module.finrank_self k, hfr])).mp hinj
    let φ₀ : k ≃ₐ[k] QCIAlg k a q :=
      AlgEquiv.ofBijective (Algebra.ofId k (QCIAlg k a q)) ⟨hinj, hsurj⟩
    let V := (ModuleCat.restrictScalars φ₀.toRingHom).obj M
    have : Module.Free k V := Module.Free.of_divisionRing k V
    have : Module.Projective k V := Module.Projective.of_free
    have hprojV : Projective V :=
      (IsProjective.iff_projective (R := k) (P := V)).mp inferInstance
    exact (projective_restrictScalarsAlgEquiv_iff φ₀ M).mp hprojV
  · have : NeZero c := ⟨hc⟩
    exact projective_of_ext_one_two_zero k a q ha M hExt1 hExt2

/-- Finite-dimensional `k`-vector space formulation of the main projectivity criterion: every left
`QCIAlg k a q`-module `M` (`c ≥ 1`, `a_i ≥ 2`) that is finite-dimensional over `k` and satisfies
$\mathrm{Ext}_A^1(M, M) = 0$ and $\mathrm{Ext}_A^2(M, M) = 0$ is projective. -/
theorem projective_of_ext_one_two_zero_of_finiteDimensional (k : Type u) [Field k] {c : ℕ}
    [NeZero c] (a : Fin c → ℕ) (q : Fin c → Fin c → kˣ) (ha : ∀ i : Fin c, 2 ≤ a i)
    (M : ModuleCat.{u} (QCIAlg k a q))
    [FiniteDimensional k ((ModuleCat.restrictScalars (algebraMap k (QCIAlg k a q))).obj M)]
    (hExt1 : Subsingleton (Ext.{u} M M 1)) (hExt2 : Subsingleton (Ext.{u} M M 2)) :
    Projective M := by
  have : FiniteDimensional k (QCIAlg k a q) := finiteDimensional_qciAlg k a q ha
  have : Module.Finite (QCIAlg k a q) M :=
    (finite_iff_finiteDimensional_restrictScalars k (QCIAlg k a q) M).mpr inferInstance
  exact projective_of_ext_one_two_zero k a q ha M hExt1 hExt2

end MainTheorem

/-! ### 2. Auslander--Reiten Conjecture and Tachikawa's Second Conjecture
(`cor:ARC`, L81--84 & L590--598) -/

section ARCAndTachikawa

/-- Because `QCIAlg k a q` (`a_i ≥ 2`) is self-injective, $\mathrm{Ext}_A^i(M, A) = 0$ holds
automatically for every left `QCIAlg k a q`-module `M` and every $i > 0$. -/
theorem subsingleton_ext_qciAlg_self (k : Type u) [Field k] {c : ℕ}
    (a : Fin c → ℕ) (q : Fin c → Fin c → kˣ) (ha : ∀ i : Fin c, 2 ≤ a i)
    (M : ModuleCat.{u} (QCIAlg k a q)) (i : ℕ) (hi : 0 < i) :
    Subsingleton (Ext.{u} M (ModuleCat.of (QCIAlg k a q) (QCIAlg k a q)) i) := by
  have hself : Ring.IsSelfInjective (QCIAlg k a q) := isSelfInjective_qciAlg k a q ha
  have : Module.Injective (QCIAlg k a q) (QCIAlg k a q) :=
    (Ring.isSelfInjective_iff_moduleInjective.mp hself).1
  have : Injective (ModuleCat.of (QCIAlg k a q) (QCIAlg k a q)) :=
    Module.injective_object_of_injective_module (QCIAlg k a q) (QCIAlg k a q)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
  exact Ext.subsingleton_of_injective M (ModuleCat.of (QCIAlg k a q) (QCIAlg k a q)) n

/-- Every left `QCIAlg k a q`-module (`a_i ≥ 2`) is left $\mathrm{Ext}$-orthogonal to the regular
module. -/
theorem isLeftOrthogonalToSelf_qciAlg (k : Type u) [Field k] {c : ℕ}
    (a : Fin c → ℕ) (q : Fin c → Fin c → kˣ) (ha : ∀ i : Fin c, 2 ≤ a i)
    (M : ModuleCat.{u} (QCIAlg k a q)) :
    PaperLib.ModuleCat.IsLeftOrthogonalToSelf M := by
  rw [PaperLib.ModuleCat.isLeftOrthogonalToSelf_iff]
  exact subsingleton_ext_qciAlg_self k a q ha M

/-- Over the self-injective algebra `QCIAlg k a q` (`a_i ≥ 2`), the Auslander--Reiten conjecture is
equivalent to Tachikawa's second conjecture. -/
theorem qci_auslanderReitenConjectureFor_iff_tachikawaSecondConjecture (k : Type u) [Field k]
    {c : ℕ} (a : Fin c → ℕ) (q : Fin c → Fin c → kˣ) (ha : ∀ i : Fin c, 2 ≤ a i) :
    PaperLib.Algebra.AuslanderReitenConjectureFor (QCIAlg k a q) ↔
      PaperLib.Algebra.TachikawaSecondConjectureFor (QCIAlg k a q) := by
  let _ : Ring.IsSelfInjective (QCIAlg k a q) := isSelfInjective_qciAlg k a q ha
  exact PaperLib.Algebra.auslanderReitenConjectureFor_iff_tachikawaSecondConjectureFor
    (QCIAlg k a q)

/-- Tachikawa's second conjecture holds for every quantum complete intersection `QCIAlg k a q`
(`c ≥ 1`, `a_i ≥ 2`) over any field `k`. -/
theorem qci_tachikawaSecondConjecture (k : Type u) [Field k] {c : ℕ} [NeZero c]
    (a : Fin c → ℕ) (q : Fin c → Fin c → kˣ) (ha : ∀ i : Fin c, 2 ≤ a i) :
    PaperLib.Algebra.TachikawaSecondConjectureFor (QCIAlg k a q) := by
  rw [PaperLib.Algebra.tachikawaSecondConjectureFor_iff]
  intro M hfin hso
  rw [PaperLib.ModuleCat.isSelfOrthogonal_iff] at hso
  exact projective_of_ext_one_two_zero k a q ha M (hso 1 zero_lt_one) (hso 2 zero_lt_two)

/-- The Auslander--Reiten conjecture (`PaperLib.Algebra.AuslanderReitenConjectureFor`) holds for
every quantum complete intersection `QCIAlg k a q` (`c ≥ 1`, `a_i ≥ 2`) over any field `k`. -/
theorem qci_auslanderReitenConjectureFor (k : Type u) [Field k] {c : ℕ} [NeZero c]
    (a : Fin c → ℕ) (q : Fin c → Fin c → kˣ) (ha : ∀ i : Fin c, 2 ≤ a i) :
    PaperLib.Algebra.AuslanderReitenConjectureFor (QCIAlg k a q) := by
  rw [qci_auslanderReitenConjectureFor_iff_tachikawaSecondConjecture k a q ha]
  exact qci_tachikawaSecondConjecture k a q ha

end ARCAndTachikawa

/-! ### 3. Liu--Schulz Algebras (`cor:LS`, L600--645) and Non-Vacuity Witness -/

section LiuSchulz

/-- First generator `x` in `FreeAlgebra k (Fin 3)` for the Liu--Schulz presentation. -/
def lsFreeX (k : Type u) [Field k] : FreeAlgebra k (Fin 3) :=
  FreeAlgebra.ι k 0

/-- Second generator `y` in `FreeAlgebra k (Fin 3)` for the Liu--Schulz presentation. -/
def lsFreeY (k : Type u) [Field k] : FreeAlgebra k (Fin 3) :=
  FreeAlgebra.ι k 1

/-- Third generator `z` in `FreeAlgebra k (Fin 3)` for the Liu--Schulz presentation. -/
def lsFreeZ (k : Type u) [Field k] : FreeAlgebra k (Fin 3) :=
  FreeAlgebra.ι k 2

/-- Defining relation set `{x^2, y^2, z^2, yx + q xy, zy + q yz, xz + q zx}` in
`FreeAlgebra k (Fin 3)` for the Liu--Schulz algebra $\Lambda_q$. -/
def liuSchulzRelSet (k : Type u) [Field k] (q : kˣ) : Set (FreeAlgebra k (Fin 3)) :=
  {lsFreeX k ^ 2, lsFreeY k ^ 2, lsFreeZ k ^ 2,
    lsFreeY k * lsFreeX k + (q : k) • (lsFreeX k * lsFreeY k),
    lsFreeZ k * lsFreeY k + (q : k) • (lsFreeY k * lsFreeZ k),
    lsFreeX k * lsFreeZ k + (q : k) • (lsFreeZ k * lsFreeX k)}

/-- Defining two-sided ideal in `FreeAlgebra k (Fin 3)` for the Liu--Schulz algebra $\Lambda_q$. -/
def liuSchulzIdeal (k : Type u) [Field k] (q : kˣ) : TwoSidedIdeal (FreeAlgebra k (Fin 3)) :=
  TwoSidedIdeal.span (liuSchulzRelSet k q)

/-- The Liu--Schulz `k`-algebra
$\Lambda_q = k\langle x, y, z \rangle / (x^2, y^2, z^2, yx + q xy, zy + q yz, xz + q zx)$
for a field `k` and nonzero parameter `q : kˣ`. -/
abbrev LiuSchulzAlg (k : Type u) [Field k] (q : kˣ) : Type u :=
  FreeAlgebra k (Fin 3) ⧸ liuSchulzIdeal k q

/-- Canonical surjective `k`-algebra quotient homomorphism
`FreeAlgebra k (Fin 3) →ₐ[k] LiuSchulzAlg k q`. -/
def liuSchulzMkAlgHom (k : Type u) [Field k] (q : kˣ) :
    FreeAlgebra k (Fin 3) →ₐ[k] LiuSchulzAlg k q :=
  TwoSidedIdeal.Quotient.mkAlgHom k (liuSchulzIdeal k q)

/-- Canonical generator `x` of `LiuSchulzAlg k q`. -/
def lsGenX (k : Type u) [Field k] (q : kˣ) : LiuSchulzAlg k q :=
  liuSchulzMkAlgHom k q (lsFreeX k)

/-- Canonical generator `y` of `LiuSchulzAlg k q`. -/
def lsGenY (k : Type u) [Field k] (q : kˣ) : LiuSchulzAlg k q :=
  liuSchulzMkAlgHom k q (lsFreeY k)

/-- Canonical generator `z` of `LiuSchulzAlg k q`. -/
def lsGenZ (k : Type u) [Field k] (q : kˣ) : LiuSchulzAlg k q :=
  liuSchulzMkAlgHom k q (lsFreeZ k)

/-- Square-zero relation $x^2 = 0$ in `LiuSchulzAlg k q`. -/
@[simp]
theorem lsGenX_sq (k : Type u) [Field k] (q : kˣ) : lsGenX k q ^ 2 = 0 := by
  rw [lsGenX, ← map_pow, liuSchulzMkAlgHom, TwoSidedIdeal.Quotient.coe_mkAlgHom,
    TwoSidedIdeal.Quotient.eq_zero_iff_mem]
  exact TwoSidedIdeal.subset_span (by simp [liuSchulzRelSet])

/-- Square-zero relation $y^2 = 0$ in `LiuSchulzAlg k q`. -/
@[simp]
theorem lsGenY_sq (k : Type u) [Field k] (q : kˣ) : lsGenY k q ^ 2 = 0 := by
  rw [lsGenY, ← map_pow, liuSchulzMkAlgHom, TwoSidedIdeal.Quotient.coe_mkAlgHom,
    TwoSidedIdeal.Quotient.eq_zero_iff_mem]
  exact TwoSidedIdeal.subset_span (by simp [liuSchulzRelSet])

/-- Square-zero relation $z^2 = 0$ in `LiuSchulzAlg k q`. -/
@[simp]
theorem lsGenZ_sq (k : Type u) [Field k] (q : kˣ) : lsGenZ k q ^ 2 = 0 := by
  rw [lsGenZ, ← map_pow, liuSchulzMkAlgHom, TwoSidedIdeal.Quotient.coe_mkAlgHom,
    TwoSidedIdeal.Quotient.eq_zero_iff_mem]
  exact TwoSidedIdeal.subset_span (by simp [liuSchulzRelSet])

/-- Defining relation $yx + q xy = 0$ in `LiuSchulzAlg k q`. -/
theorem lsGenY_mul_lsGenX_add (k : Type u) [Field k] (q : kˣ) :
    lsGenY k q * lsGenX k q + (q : k) • (lsGenX k q * lsGenY k q) = 0 := by
  rw [lsGenY, lsGenX, ← map_mul, ← map_mul, ← map_smul, ← map_add, liuSchulzMkAlgHom,
    TwoSidedIdeal.Quotient.coe_mkAlgHom, TwoSidedIdeal.Quotient.eq_zero_iff_mem]
  exact TwoSidedIdeal.subset_span (by simp [liuSchulzRelSet])

/-- Defining relation $zy + q yz = 0$ in `LiuSchulzAlg k q`. -/
theorem lsGenZ_mul_lsGenY_add (k : Type u) [Field k] (q : kˣ) :
    lsGenZ k q * lsGenY k q + (q : k) • (lsGenY k q * lsGenZ k q) = 0 := by
  rw [lsGenZ, lsGenY, ← map_mul, ← map_mul, ← map_smul, ← map_add, liuSchulzMkAlgHom,
    TwoSidedIdeal.Quotient.coe_mkAlgHom, TwoSidedIdeal.Quotient.eq_zero_iff_mem]
  exact TwoSidedIdeal.subset_span (by simp [liuSchulzRelSet])

/-- Defining relation $xz + q zx = 0$ in `LiuSchulzAlg k q`. -/
theorem lsGenX_mul_lsGenZ_add (k : Type u) [Field k] (q : kˣ) :
    lsGenX k q * lsGenZ k q + (q : k) • (lsGenZ k q * lsGenX k q) = 0 := by
  rw [lsGenX, lsGenZ, ← map_mul, ← map_mul, ← map_smul, ← map_add, liuSchulzMkAlgHom,
    TwoSidedIdeal.Quotient.coe_mkAlgHom, TwoSidedIdeal.Quotient.eq_zero_iff_mem]
  exact TwoSidedIdeal.subset_span (by simp [liuSchulzRelSet])

/-- Reordered skew-commutation $yx = -q xy$ in `LiuSchulzAlg k q`. -/
theorem lsGenY_mul_lsGenX (k : Type u) [Field k] (q : kˣ) :
    lsGenY k q * lsGenX k q = -((q : k) • (lsGenX k q * lsGenY k q)) :=
  eq_neg_of_add_eq_zero_left (lsGenY_mul_lsGenX_add k q)

/-- Reordered skew-commutation $xy = -q^{-1} yx$ in `LiuSchulzAlg k q`. -/
theorem lsGenX_mul_lsGenY (k : Type u) [Field k] (q : kˣ) :
    lsGenX k q * lsGenY k q = ((-q⁻¹ : kˣ) : k) • (lsGenY k q * lsGenX k q) := by
  rw [lsGenY_mul_lsGenX, smul_neg, smul_smul, Units.val_neg, Units.val_inv_eq_inv_val,
    neg_mul, inv_mul_cancel₀ q.ne_zero, neg_smul, neg_neg, one_smul]

/-- Reordered skew-commutation $zy = -q yz$ in `LiuSchulzAlg k q`. -/
theorem lsGenZ_mul_lsGenY (k : Type u) [Field k] (q : kˣ) :
    lsGenZ k q * lsGenY k q = -((q : k) • (lsGenY k q * lsGenZ k q)) :=
  eq_neg_of_add_eq_zero_left (lsGenZ_mul_lsGenY_add k q)

/-- Reordered skew-commutation $yz = -q^{-1} zy$ in `LiuSchulzAlg k q`. -/
theorem lsGenY_mul_lsGenZ (k : Type u) [Field k] (q : kˣ) :
    lsGenY k q * lsGenZ k q = ((-q⁻¹ : kˣ) : k) • (lsGenZ k q * lsGenY k q) := by
  rw [lsGenZ_mul_lsGenY, smul_neg, smul_smul, Units.val_neg, Units.val_inv_eq_inv_val,
    neg_mul, inv_mul_cancel₀ q.ne_zero, neg_smul, neg_neg, one_smul]

/-- Reordered skew-commutation $xz = -q zx$ in `LiuSchulzAlg k q`. -/
theorem lsGenX_mul_lsGenZ (k : Type u) [Field k] (q : kˣ) :
    lsGenX k q * lsGenZ k q = ((-q : kˣ) : k) • (lsGenZ k q * lsGenX k q) := by
  rw [Units.val_neg, neg_smul]
  exact eq_neg_of_add_eq_zero_left (lsGenX_mul_lsGenZ_add k q)

/-- Reordered skew-commutation $zx = -q^{-1} xz$ in `LiuSchulzAlg k q`. -/
theorem lsGenZ_mul_lsGenX (k : Type u) [Field k] (q : kˣ) :
    lsGenZ k q * lsGenX k q = ((-q⁻¹ : kˣ) : k) • (lsGenX k q * lsGenZ k q) := by
  rw [lsGenX_mul_lsGenZ, smul_smul, Units.val_neg, Units.val_inv_eq_inv_val, Units.val_neg,
    neg_mul_neg, inv_mul_cancel₀ q.ne_zero, one_smul]

/-- Degree-three relation $(xz)y = -q (xyz)$ in `LiuSchulzAlg k q`. -/
theorem lsGen_mul_xzy (k : Type u) [Field k] (q : kˣ) :
    (lsGenX k q * lsGenZ k q) * lsGenY k q =
      -((q : k) • (lsGenX k q * lsGenY k q * lsGenZ k q)) := by
  rw [mul_assoc, lsGenZ_mul_lsGenY, mul_neg, mul_smul_comm, mul_assoc]

/-- Degree-three relation $y(xz) = -q (xyz)$ in `LiuSchulzAlg k q`. -/
theorem lsGen_mul_yxz (k : Type u) [Field k] (q : kˣ) :
    lsGenY k q * (lsGenX k q * lsGenZ k q) =
      -((q : k) • (lsGenX k q * lsGenY k q * lsGenZ k q)) := by
  rw [← mul_assoc, lsGenY_mul_lsGenX, neg_mul, smul_mul_assoc]

/-- Cyclic degree-three commutation identity $zxy = xyz$ in `LiuSchulzAlg k q`. -/
theorem lsGen_mul_zxy (k : Type u) [Field k] (q : kˣ) :
    lsGenZ k q * lsGenX k q * lsGenY k q = lsGenX k q * lsGenY k q * lsGenZ k q := by
  rw [lsGenZ_mul_lsGenX, smul_mul_assoc, lsGen_mul_xzy, smul_neg, smul_smul, Units.val_neg,
    Units.val_inv_eq_inv_val, neg_mul, inv_mul_cancel₀ q.ne_zero, neg_smul, neg_neg, one_smul]

/-- Cyclic degree-three commutation identity $yzx = xyz$ in `LiuSchulzAlg k q`. -/
theorem lsGen_mul_yzx (k : Type u) [Field k] (q : kˣ) :
    lsGenY k q * lsGenZ k q * lsGenX k q = lsGenX k q * lsGenY k q * lsGenZ k q := by
  rw [mul_assoc, lsGenZ_mul_lsGenX, mul_smul_comm, lsGen_mul_yxz, smul_neg, smul_smul,
    Units.val_neg, Units.val_inv_eq_inv_val, neg_mul, inv_mul_cancel₀ q.ne_zero, neg_smul,
    neg_neg, one_smul]

/-- Truncation exponent tuple `(2, 2, 2)` realizing `LiuSchulzAlg k q` as a three-generator quantum
complete intersection. -/
def liuSchulzExp : Fin 3 → ℕ :=
  ![2, 2, 2]

/-- Definitional equation for `liuSchulzExp`. -/
theorem liuSchulzExp_def : liuSchulzExp = ![2, 2, 2] := by
  rfl

/-- Every entry of `liuSchulzExp` equals `2`. -/
@[simp, grind =]
theorem liuSchulzExp_apply (i : Fin 3) : liuSchulzExp i = 2 := by
  fin_cases i <;> rfl

/-- Exponent bound `2 ≤ liuSchulzExp i` for all `i : Fin 3`. -/
theorem ha_liuSchulzExp (i : Fin 3) : 2 ≤ liuSchulzExp i := by
  rw [liuSchulzExp_apply]

/-- Quantum complete intersection commutation parameter matrix for `LiuSchulzAlg k q`, assigning
$(q_{01}, q_{02}, q_{12}) = (-q^{-1}, -q, -q^{-1})$. -/
def liuSchulzQCIParam {k : Type u} [Field k] (q : kˣ) (u v : Fin 3) : kˣ :=
  if u = 0 ∧ v = 1 then -q⁻¹
  else if u = 0 ∧ v = 2 then -q
  else if u = 1 ∧ v = 2 then -q⁻¹
  else 1

/-- Definitional equation for `liuSchulzQCIParam`. -/
theorem liuSchulzQCIParam_def {k : Type u} [Field k] (q : kˣ) :
    liuSchulzQCIParam q = fun u v ↦
      if u = 0 ∧ v = 1 then -q⁻¹
      else if u = 0 ∧ v = 2 then -q
      else if u = 1 ∧ v = 2 then -q⁻¹
      else 1 := by
  rfl

@[simp, grind =]
theorem liuSchulzQCIParam_zero_one {k : Type u} [Field k] (q : kˣ) :
    liuSchulzQCIParam q 0 1 = -q⁻¹ := by
  rfl

@[simp, grind =]
theorem liuSchulzQCIParam_zero_two {k : Type u} [Field k] (q : kˣ) :
    liuSchulzQCIParam q 0 2 = -q := by
  rfl

@[simp, grind =]
theorem liuSchulzQCIParam_one_two {k : Type u} [Field k] (q : kˣ) :
    liuSchulzQCIParam q 1 2 = -q⁻¹ := by
  rfl

private noncomputable def liuSchulzToQCI (k : Type u) [Field k] (q : kˣ) :
    LiuSchulzAlg k q →ₐ[k] QCIAlg k liuSchulzExp (liuSchulzQCIParam q) :=
  let g := qciGen k liuSchulzExp (liuSchulzQCIParam q)
  TwoSidedIdeal.Quotient.liftAlgHom (liuSchulzIdeal k q) (FreeAlgebra.lift k g) fun r hr ↦ by
    refine TwoSidedIdeal.span_induction
      (p := fun x _ ↦ FreeAlgebra.lift k g x = 0) ?_
      (map_zero _)
      (fun _ _ _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
      (fun _ _ hx ↦ by rw [map_neg, hx, neg_zero])
      (fun _ _ _ hy ↦ by rw [map_mul, hy, mul_zero])
      (fun _ _ _ hx ↦ by rw [map_mul, hx, zero_mul]) hr
    rintro x (rfl | rfl | rfl | rfl | rfl | rfl)
    · simpa [lsFreeX, g] using qciGen_pow_eq_zero (k := k) (a := liuSchulzExp)
        (q := liuSchulzQCIParam q) 0
    · simpa [lsFreeY, g] using qciGen_pow_eq_zero (k := k) (a := liuSchulzExp)
        (q := liuSchulzQCIParam q) 1
    · simpa [lsFreeZ, g] using qciGen_pow_eq_zero (k := k) (a := liuSchulzExp)
        (q := liuSchulzQCIParam q) 2
    · simp only [lsFreeX, lsFreeY, map_add, map_mul, map_smul, FreeAlgebra.lift_ι_apply, g]
      rw [qciGen_mul_of_lt (show (0 : Fin 3) < 1 by decide), liuSchulzQCIParam_zero_one,
        smul_smul, Units.val_neg, Units.val_inv_eq_inv_val, mul_neg, mul_inv_cancel₀ q.ne_zero,
        neg_one_smul, add_neg_cancel]
    · simp only [lsFreeY, lsFreeZ, map_add, map_mul, map_smul, FreeAlgebra.lift_ι_apply, g]
      rw [qciGen_mul_of_lt (show (1 : Fin 3) < 2 by decide), liuSchulzQCIParam_one_two,
        smul_smul, Units.val_neg, Units.val_inv_eq_inv_val, mul_neg, mul_inv_cancel₀ q.ne_zero,
        neg_one_smul, add_neg_cancel]
    · simp only [lsFreeX, lsFreeZ, map_add, map_mul, map_smul, FreeAlgebra.lift_ι_apply, g]
      rw [qciGen_mul_of_lt (show (0 : Fin 3) < 2 by decide), liuSchulzQCIParam_zero_two,
        Units.val_neg, neg_smul, neg_add_cancel]

private noncomputable def qciToLiuSchulz (k : Type u) [Field k] (q : kˣ) :
    QCIAlg k liuSchulzExp (liuSchulzQCIParam q) →ₐ[k] LiuSchulzAlg k q :=
  qciLift ![lsGenX k q, lsGenY k q, lsGenZ k q]
    (fun i ↦ by
      fin_cases i
      · exact lsGenX_sq k q
      · exact lsGenY_sq k q
      · exact lsGenZ_sq k q)
    (fun u v huv ↦ by
      fin_cases u <;> fin_cases v
      · exact absurd huv (lt_irrefl _)
      · simpa using lsGenX_mul_lsGenY k q
      · simpa using lsGenX_mul_lsGenZ k q
      · exact absurd huv (by decide)
      · exact absurd huv (lt_irrefl _)
      · simpa using lsGenY_mul_lsGenZ k q
      · exact absurd huv (by decide)
      · exact absurd huv (by decide)
      · exact absurd huv (lt_irrefl _))

/-- Canonical `k`-algebra isomorphism identifying the Liu--Schulz algebra `LiuSchulzAlg k q` with
the quantum complete intersection `QCIAlg k liuSchulzExp (liuSchulzQCIParam q)` via
$(x, y, z) \leftrightarrow (x_0, x_1, x_2)$. -/
noncomputable def liuSchulzEquivQCI (k : Type u) [Field k] (q : kˣ) :
    LiuSchulzAlg k q ≃ₐ[k] QCIAlg k liuSchulzExp (liuSchulzQCIParam q) :=
  AlgEquiv.ofAlgHom (liuSchulzToQCI k q) (qciToLiuSchulz k q)
    (by
      ext i
      fin_cases i <;>
        simp [qciToLiuSchulz, liuSchulzToQCI, lsGenX, lsGenY, lsGenZ, lsFreeX, lsFreeY, lsFreeZ,
          liuSchulzMkAlgHom])
    (by
      apply TwoSidedIdeal.Quotient.algHom_ext
      apply FreeAlgebra.hom_ext
      ext i
      fin_cases i <;>
        simp [qciToLiuSchulz, liuSchulzToQCI, lsGenX, lsGenY, lsGenZ, lsFreeX, lsFreeY, lsFreeZ,
          liuSchulzMkAlgHom])

@[simp]
theorem liuSchulzEquivQCI_lsGenX (k : Type u) [Field k] (q : kˣ) :
    liuSchulzEquivQCI k q (lsGenX k q) = qciGen k liuSchulzExp (liuSchulzQCIParam q) 0 := by
  change liuSchulzToQCI k q (lsGenX k q) = _
  simp [liuSchulzToQCI, lsGenX, lsFreeX, liuSchulzMkAlgHom]

@[simp]
theorem liuSchulzEquivQCI_lsGenY (k : Type u) [Field k] (q : kˣ) :
    liuSchulzEquivQCI k q (lsGenY k q) = qciGen k liuSchulzExp (liuSchulzQCIParam q) 1 := by
  change liuSchulzToQCI k q (lsGenY k q) = _
  simp [liuSchulzToQCI, lsGenY, lsFreeY, liuSchulzMkAlgHom]

@[simp]
theorem liuSchulzEquivQCI_lsGenZ (k : Type u) [Field k] (q : kˣ) :
    liuSchulzEquivQCI k q (lsGenZ k q) = qciGen k liuSchulzExp (liuSchulzQCIParam q) 2 := by
  change liuSchulzToQCI k q (lsGenZ k q) = _
  simp [liuSchulzToQCI, lsGenZ, lsFreeZ, liuSchulzMkAlgHom]

@[simp]
theorem liuSchulzEquivQCI_symm_gen_zero (k : Type u) [Field k] (q : kˣ) :
    (liuSchulzEquivQCI k q).symm (qciGen k liuSchulzExp (liuSchulzQCIParam q) 0) =
      lsGenX k q := by
  apply (liuSchulzEquivQCI k q).injective
  rw [AlgEquiv.apply_symm_apply, liuSchulzEquivQCI_lsGenX]

@[simp]
theorem liuSchulzEquivQCI_symm_gen_one (k : Type u) [Field k] (q : kˣ) :
    (liuSchulzEquivQCI k q).symm (qciGen k liuSchulzExp (liuSchulzQCIParam q) 1) =
      lsGenY k q := by
  apply (liuSchulzEquivQCI k q).injective
  rw [AlgEquiv.apply_symm_apply, liuSchulzEquivQCI_lsGenY]

@[simp]
theorem liuSchulzEquivQCI_symm_gen_two (k : Type u) [Field k] (q : kˣ) :
    (liuSchulzEquivQCI k q).symm (qciGen k liuSchulzExp (liuSchulzQCIParam q) 2) =
      lsGenZ k q := by
  apply (liuSchulzEquivQCI k q).injective
  rw [AlgEquiv.apply_symm_apply, liuSchulzEquivQCI_lsGenZ]

/-- Ordered monomial `k`-basis `{1, x, y, z, xy, xz, yz, xyz}` of `LiuSchulzAlg k q`. -/
noncomputable def liuSchulzBasis (k : Type u) [Field k] (q : kˣ) :
    Module.Basis (QCIExp liuSchulzExp) k (LiuSchulzAlg k q) :=
  (qciBasis k liuSchulzExp (liuSchulzQCIParam q) ha_liuSchulzExp).map
    (liuSchulzEquivQCI k q).symm.toLinearEquiv

@[simp]
theorem liuSchulzBasis_apply (k : Type u) [Field k] (q : kˣ) (α : QCIExp liuSchulzExp) :
    liuSchulzBasis k q α =
      (liuSchulzEquivQCI k q).symm
        (qciMonomial k liuSchulzExp (liuSchulzQCIParam q) α.1) := by
  rw [liuSchulzBasis, Module.Basis.map_apply, AlgEquiv.toLinearEquiv_apply, qciBasis_apply]

/-- Evaluation of `(liuSchulzEquivQCI k q).symm` on any ordered monomial in the three generators,
exhibiting `liuSchulzBasis` as $x^{\alpha_0} y^{\alpha_1} z^{\alpha_2}$
($1, x, y, z, xy, xz, yz, xyz$). -/
theorem liuSchulzBasis_apply_eq_pow_mul (k : Type u) [Field k] (q : kˣ)
    (α : QCIExp liuSchulzExp) :
    liuSchulzBasis k q α =
      lsGenX k q ^ α.1 0 * lsGenY k q ^ α.1 1 * lsGenZ k q ^ α.1 2 := by
  rw [liuSchulzBasis_apply, qciMonomial_def]
  have hfr : List.finRange 3 = [0, 1, 2] := by decide
  rw [hfr, List.map_cons, List.map_cons, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_cons, List.prod_cons, List.prod_nil, mul_one, ← mul_assoc,
    map_mul, map_mul, map_pow, map_pow, map_pow, liuSchulzEquivQCI_symm_gen_zero,
    liuSchulzEquivQCI_symm_gen_one, liuSchulzEquivQCI_symm_gen_two]

/-- `LiuSchulzAlg k q` is finite-dimensional over `k`. -/
theorem finiteDimensional_liuSchulzAlg (k : Type u) [Field k] (q : kˣ) :
    FiniteDimensional k (LiuSchulzAlg k q) :=
  Module.Finite.of_basis (liuSchulzBasis k q)

/-- Scoped `FiniteDimensional` instance on `LiuSchulzAlg k q`. -/
scoped instance instFiniteDimensionalLiuSchulzAlg (k : Type u) [Field k] (q : kˣ) :
    FiniteDimensional k (LiuSchulzAlg k q) :=
  finiteDimensional_liuSchulzAlg k q

/-- `LiuSchulzAlg k q` has `k`-vector space dimension `8`. -/
theorem finrank_liuSchulzAlg (k : Type u) [Field k] (q : kˣ) :
    Module.finrank k (LiuSchulzAlg k q) = 8 := by
  rw [Module.finrank_eq_card_basis (liuSchulzBasis k q), card_qciExp]
  decide

/-- `LiuSchulzAlg k q` is nontrivial. -/
theorem nontrivial_liuSchulzAlg (k : Type u) [Field k] (q : kˣ) :
    Nontrivial (LiuSchulzAlg k q) := by
  have : Nontrivial (QCIAlg k liuSchulzExp (liuSchulzQCIParam q)) :=
    nontrivial_qciAlg k liuSchulzExp (liuSchulzQCIParam q) ha_liuSchulzExp
  exact (liuSchulzEquivQCI k q).toEquiv.nontrivial

/-- `LiuSchulzAlg k q` is a local ring. -/
theorem isLocalRing_liuSchulzAlg (k : Type u) [Field k] (q : kˣ) :
    IsLocalRing (LiuSchulzAlg k q) := by
  have : IsLocalRing (QCIAlg k liuSchulzExp (liuSchulzQCIParam q)) :=
    isLocalRing_qciAlg k liuSchulzExp (liuSchulzQCIParam q) ha_liuSchulzExp
  exact (liuSchulzEquivQCI k q).symm.toRingEquiv.isLocalRing

/-- `LiuSchulzAlg k q` is two-sided self-injective. -/
theorem isSelfInjective_liuSchulzAlg (k : Type u) [Field k] (q : kˣ) :
    Ring.IsSelfInjective (LiuSchulzAlg k q) := by
  have : Ring.IsSelfInjective (QCIAlg k liuSchulzExp (liuSchulzQCIParam q)) :=
    isSelfInjective_qciAlg k liuSchulzExp (liuSchulzQCIParam q) ha_liuSchulzExp
  exact (liuSchulzEquivQCI k q).symm.toRingEquiv.isSelfInjective

/-- Linear functional $\ell : \Lambda_q \to k$ extracting the coefficient of the top basis monomial
`xyz`. -/
noncomputable def liuSchulzFrobeniusFunctional (k : Type u) [Field k] (q : kˣ) :
    LiuSchulzAlg k q →ₗ[k] k :=
  (qciFrobeniusFunctional k liuSchulzExp (liuSchulzQCIParam q) ha_liuSchulzExp).comp
    (liuSchulzEquivQCI k q).toLinearMap

/-- Definitional equation for `liuSchulzFrobeniusFunctional`. -/
theorem liuSchulzFrobeniusFunctional_def (k : Type u) [Field k] (q : kˣ) :
    liuSchulzFrobeniusFunctional k q =
      (qciFrobeniusFunctional k liuSchulzExp (liuSchulzQCIParam q) ha_liuSchulzExp).comp
        (liuSchulzEquivQCI k q).toLinearMap := by
  rfl

/-- `liuSchulzFrobeniusFunctional` evaluates to `1` on the top monomial `xyz`. -/
@[simp]
theorem liuSchulzFrobeniusFunctional_xyz (k : Type u) [Field k] (q : kˣ) :
    liuSchulzFrobeniusFunctional k q (lsGenX k q * lsGenY k q * lsGenZ k q) = 1 := by
  have ha0 : ∀ i : Fin 3, 0 < liuSchulzExp i := fun i ↦
    lt_of_lt_of_le zero_lt_two (ha_liuSchulzExp i)
  let ω := qciTopExp liuSchulzExp ha0
  have hxyz : lsGenX k q * lsGenY k q * lsGenZ k q = liuSchulzBasis k q ω := by
    rw [liuSchulzBasis_apply_eq_pow_mul]
    simp [ω]
  rw [hxyz, liuSchulzBasis_apply, liuSchulzFrobeniusFunctional_def, LinearMap.comp_apply,
    AlgEquiv.toLinearMap_apply, AlgEquiv.apply_symm_apply, qciFrobeniusFunctional_monomial,
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

private lemma qciKappa_liuSchulz_comp_symm {k : Type u} [Field k] (q : kˣ)
    (α : QCIExp liuSchulzExp) :
    qciKappa (liuSchulzQCIParam q) α.1 (qciCompExp α).1 =
      qciKappa (liuSchulzQCIParam q) (qciCompExp α).1 α.1 := by
  have hpairs : qciLtPairs 3 = {(0, 1), (0, 2), (1, 2)} := by
    ext ⟨u, v⟩
    fin_cases u <;> fin_cases v <;> simp [mem_qciLtPairs]
  have hni1 : ((0, 1) : Fin 3 × Fin 3) ∉ ({(0, 2), (1, 2)} : Finset (Fin 3 × Fin 3)) := by
    decide
  have hni2 : ((0, 2) : Fin 3 × Fin 3) ∉ ({(1, 2)} : Finset (Fin 3 × Fin 3)) := by
    decide
  have hf0 : α.1 0 = 0 ∨ α.1 0 = 1 := by
    have h := α.2 0; rw [liuSchulzExp_apply] at h; omega
  have hf1 : α.1 1 = 0 ∨ α.1 1 = 1 := by
    have h := α.2 1; rw [liuSchulzExp_apply] at h; omega
  have hf2 : α.1 2 = 0 ∨ α.1 2 = 1 := by
    have h := α.2 2; rw [liuSchulzExp_apply] at h; omega
  rw [qciKappa_def, qciKappa_def, hpairs, Finset.prod_insert hni1, Finset.prod_insert hni2,
    Finset.prod_singleton, Finset.prod_insert hni1, Finset.prod_insert hni2,
    Finset.prod_singleton, liuSchulzQCIParam_zero_one, liuSchulzQCIParam_zero_two,
    liuSchulzQCIParam_one_two]
  ext
  rcases hf0 with h0 | h0 <;> rcases hf1 with h1 | h1 <;> rcases hf2 with h2 | h2 <;>
    simp [coe_qciCompExp, liuSchulzExp_apply, h0, h1, h2]

/-- `liuSchulzFrobeniusFunctional` is a symmetric Frobenius functional on `LiuSchulzAlg k q`,
exhibiting $\Lambda_q$ as a symmetric `k`-algebra. -/
theorem isSymmetricFrobeniusFunctional_liuSchulzFrobeniusFunctional
    (k : Type u) [Field k] (q : kˣ) :
    (liuSchulzFrobeniusFunctional k q).IsSymmetricFrobeniusFunctional where
  isFrobeniusFunctional := by
    have hFrob := isFrobeniusFunctional_qciFrobeniusFunctional k liuSchulzExp
      (liuSchulzQCIParam q) ha_liuSchulzExp
    refine LinearMap.IsFrobeniusFunctional.of_left fun a ha ↦ ?_
    apply (liuSchulzEquivQCI k q).injective
    rw [map_zero]
    refine hFrob.eq_zero_of_forall_left fun b ↦ ?_
    have hab := ha ((liuSchulzEquivQCI k q).symm b)
    rwa [liuSchulzFrobeniusFunctional_def, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
      map_mul (liuSchulzEquivQCI k q), AlgEquiv.apply_symm_apply] at hab
  apply_mul_comm a b := by
    classical
    let φ := qciFrobeniusFunctional k liuSchulzExp (liuSchulzQCIParam q) ha_liuSchulzExp
    let B := qciBasis k liuSchulzExp (liuSchulzQCIParam q) ha_liuSchulzExp
    let u := liuSchulzEquivQCI k q a
    let v := liuSchulzEquivQCI k q b
    rw [liuSchulzFrobeniusFunctional_def, LinearMap.comp_apply, LinearMap.comp_apply,
      AlgEquiv.toLinearMap_apply, AlgEquiv.toLinearMap_apply,
      map_mul (liuSchulzEquivQCI k q), map_mul (liuSchulzEquivQCI k q)]
    change φ (u * v) = φ (v * u)
    have hcomp_inv : ∀ γ : QCIExp liuSchulzExp, qciCompExp (qciCompExp γ) = γ := by
      intro γ
      ext i
      have hi := γ.2 i
      rw [liuSchulzExp_apply] at hi
      rw [coe_qciCompExp, coe_qciCompExp, liuSchulzExp_apply]
      omega
    have hmon : ∀ α β : QCIExp liuSchulzExp,
        φ (B α * B β) = φ (B β * B α) := by
      intro α β
      have hβ : β = qciCompExp (qciCompExp β) := (hcomp_inv β).symm
      have hα : α = qciCompExp (qciCompExp α) := (hcomp_inv α).symm
      dsimp only [B, φ]
      rw [qciBasis_apply, qciBasis_apply]
      conv_lhs => rw [hβ, qciFrobeniusFunctional_monomial_mul_comp]
      conv_rhs => rw [hα, qciFrobeniusFunctional_monomial_mul_comp]
      by_cases h : α = qciCompExp β
      · have h' : β = qciCompExp α := by
          rw [h, hcomp_inv]
        rw [ite_eq_left_iff.mpr fun hn ↦ absurd h hn,
          ite_eq_left_iff.mpr fun hn ↦ absurd h' hn, h', hcomp_inv,
          qciKappa_liuSchulz_comp_symm q α]
      · have h' : β ≠ qciCompExp α := fun heq ↦ h (by rw [heq, hcomp_inv])
        rw [ite_eq_right_iff.mpr fun hy ↦ absurd hy h,
          ite_eq_right_iff.mpr fun hy ↦ absurd hy h']
    rw [← B.sum_repr u, ← B.sum_repr v]
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_sum, map_smul,
      Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    rw [hmon β α, mul_comm]

/-- The Nakayama automorphism of `LiuSchulzAlg k q` associated to `liuSchulzFrobeniusFunctional`
is the identity. -/
theorem nakayamaAut_liuSchulzAlg_eq_refl (k : Type u) [Field k] (q : kˣ) :
    (isSymmetricFrobeniusFunctional_liuSchulzFrobeniusFunctional
        k q).isFrobeniusFunctional.nakayamaAut =
      AlgEquiv.refl :=
  (isSymmetricFrobeniusFunctional_liuSchulzFrobeniusFunctional k q).nakayamaAut_eq_refl

/-- Over any field `k` and any nonzero parameter `q : kˣ`, every finitely generated left module `M`
over the Liu--Schulz algebra `LiuSchulzAlg k q` satisfying
$\mathrm{Ext}_{\Lambda_q}^1(M, M) = 0$ and $\mathrm{Ext}_{\Lambda_q}^2(M, M) = 0$ is projective. -/
theorem liuSchulz_projective_of_ext_one_two_zero (k : Type u) [Field k] (q : kˣ)
    (M : ModuleCat.{u} (LiuSchulzAlg k q)) [Module.Finite (LiuSchulzAlg k q) M]
    (hExt1 : Subsingleton (Ext.{u} M M 1)) (hExt2 : Subsingleton (Ext.{u} M M 2)) :
    Projective M := by
  let φ := (liuSchulzEquivQCI k q).symm
  let N := (ModuleCat.restrictScalars φ.toRingHom).obj M
  have : Module.Finite (QCIAlg k liuSchulzExp (liuSchulzQCIParam q)) N :=
    (finite_restrictScalarsAlgEquiv_iff φ M).mpr inferInstance
  have h1 : Subsingleton (Ext.{u} N N 1) :=
    (subsingleton_ext_restrictScalarsAlgEquiv_iff φ M M 1).mpr hExt1
  have h2 : Subsingleton (Ext.{u} N N 2) :=
    (subsingleton_ext_restrictScalarsAlgEquiv_iff φ M M 2).mpr hExt2
  have hProjN : Projective N :=
    projective_of_ext_one_two_zero k liuSchulzExp (liuSchulzQCIParam q) ha_liuSchulzExp N h1 h2
  exact (projective_restrictScalarsAlgEquiv_iff φ M).mp hProjN

/-- Finite-dimensional `k`-vector space formulation of the projectivity criterion for left modules
over `LiuSchulzAlg k q`. -/
theorem liuSchulz_projective_of_ext_one_two_zero_of_finiteDimensional
    (k : Type u) [Field k] (q : kˣ) (M : ModuleCat.{u} (LiuSchulzAlg k q))
    [FiniteDimensional k ((ModuleCat.restrictScalars (algebraMap k (LiuSchulzAlg k q))).obj M)]
    (hExt1 : Subsingleton (Ext.{u} M M 1)) (hExt2 : Subsingleton (Ext.{u} M M 2)) :
    Projective M := by
  have : FiniteDimensional k (LiuSchulzAlg k q) := finiteDimensional_liuSchulzAlg k q
  have : Module.Finite (LiuSchulzAlg k q) M :=
    (finite_iff_finiteDimensional_restrictScalars k (LiuSchulzAlg k q) M).mpr inferInstance
  exact liuSchulz_projective_of_ext_one_two_zero k q M hExt1 hExt2

/-- Tachikawa's second conjecture holds for every Liu--Schulz algebra `LiuSchulzAlg k q`. -/
theorem liuSchulz_tachikawaSecondConjecture (k : Type u) [Field k] (q : kˣ) :
    PaperLib.Algebra.TachikawaSecondConjectureFor (LiuSchulzAlg k q) := by
  rw [PaperLib.Algebra.tachikawaSecondConjectureFor_iff]
  intro M hfin hso
  rw [PaperLib.ModuleCat.isSelfOrthogonal_iff] at hso
  exact liuSchulz_projective_of_ext_one_two_zero k q M (hso 1 zero_lt_one) (hso 2 zero_lt_two)

/-- The Auslander--Reiten conjecture (`PaperLib.Algebra.AuslanderReitenConjectureFor`) holds for
every Liu--Schulz algebra `LiuSchulzAlg k q`. -/
theorem liuSchulz_auslanderReitenConjectureFor (k : Type u) [Field k] (q : kˣ) :
    PaperLib.Algebra.AuslanderReitenConjectureFor (LiuSchulzAlg k q) := by
  rw [PaperLib.Algebra.auslanderReitenConjectureFor_iff_leftOrthogonal]
  intro M hfin _ hso
  exact liuSchulz_projective_of_ext_one_two_zero k q M (hso 1 zero_lt_one) (hso 2 zero_lt_two)

/-- Intended-domain joint non-vacuity witness over the non-algebraically-closed field `ℚ` at the
infinite-multiplicative-order parameter `q = 2 : ℚˣ`, verifying nontriviality, eight-dimensionality,
locality, symmetric Frobenius structure, joint satisfiability of the main theorem's hypotheses on
the regular module, and validity of both ARC and TC2. -/
theorem liuSchulz_rat_two_nonvacuity_witness :
    let q2 : ℚˣ := Units.mk0 (2 : ℚ) (by norm_num)
    let M : ModuleCat.{0} (LiuSchulzAlg ℚ q2) :=
      ModuleCat.of (LiuSchulzAlg ℚ q2) (LiuSchulzAlg ℚ q2)
    (∀ n : ℕ, 0 < n → q2 ^ n ≠ 1) ∧
      Nontrivial (LiuSchulzAlg ℚ q2) ∧
      Module.finrank ℚ (LiuSchulzAlg ℚ q2) = 8 ∧
      IsLocalRing (LiuSchulzAlg ℚ q2) ∧
      (liuSchulzFrobeniusFunctional ℚ q2).IsSymmetricFrobeniusFunctional ∧
      Module.Finite (LiuSchulzAlg ℚ q2) M ∧
      Nontrivial M ∧
      Subsingleton (Ext.{0} M M 1) ∧
      Subsingleton (Ext.{0} M M 2) ∧
      Projective M ∧
      PaperLib.Algebra.AuslanderReitenConjectureFor (LiuSchulzAlg ℚ q2) ∧
      PaperLib.Algebra.TachikawaSecondConjectureFor (LiuSchulzAlg ℚ q2) := by
  intro q2 M
  have hinf : ∀ n : ℕ, 0 < n → q2 ^ n ≠ 1 := by
    intro n hn hpow
    have hval : ((q2 ^ n : ℚˣ) : ℚ) = 1 := congrArg Units.val hpow
    rw [Units.val_pow_eq_pow_val, Units.val_mk0] at hval
    have hgt : (1 : ℚ) < (2 : ℚ) ^ n := one_lt_pow₀ (by norm_num) (Nat.ne_of_gt hn)
    linarith
  have hnontriv : Nontrivial (LiuSchulzAlg ℚ q2) := nontrivial_liuSchulzAlg ℚ q2
  have hprojM : Projective M :=
    (IsProjective.iff_projective (R := LiuSchulzAlg ℚ q2) (P := M)).mp
      (inferInstanceAs (Module.Projective (LiuSchulzAlg ℚ q2) (LiuSchulzAlg ℚ q2)))
  have hExt1 : Subsingleton (Ext.{0} M M 1) := Ext.subsingleton_of_projective M M 0
  have hExt2 : Subsingleton (Ext.{0} M M 2) := Ext.subsingleton_of_projective M M 1
  exact ⟨hinf, hnontriv, finrank_liuSchulzAlg ℚ q2, isLocalRing_liuSchulzAlg ℚ q2,
    isSymmetricFrobeniusFunctional_liuSchulzFrobeniusFunctional ℚ q2,
    inferInstanceAs (Module.Finite (LiuSchulzAlg ℚ q2) (LiuSchulzAlg ℚ q2)),
    hnontriv, hExt1, hExt2, hprojM,
    liuSchulz_auslanderReitenConjectureFor ℚ q2,
    liuSchulz_tachikawaSecondConjecture ℚ q2⟩

/-- Negative intended-domain non-vacuity benchmark over `LiuSchulzAlg ℚ q2` (`q2 = 2`): the
one-dimensional augmentation module `S` (pulled back from `qciAugmentation`) is finitely generated
and nontrivial, fails projectivity (`¬ Projective S`, since every finitely generated projective
module over the `8`-dimensional local ring `LiuSchulzAlg ℚ q2` is free of dimension a multiple of
`8`), and therefore falsifies `Ext^1(S, S) = 0 ∧ Ext^2(S, S) = 0`, showing `LiuSchulzAlg ℚ q2`
is genuinely non-semisimple. -/
theorem liuSchulz_rat_two_augmentation_nonprojective_witness :
    let q2 : ℚˣ := Units.mk0 (2 : ℚ) (by norm_num)
    let Λ := LiuSchulzAlg ℚ q2
    let ε : Λ →ₐ[ℚ] ℚ :=
      (qciAugmentation ℚ liuSchulzExp (liuSchulzQCIParam q2) ha_liuSchulzExp).comp
        (liuSchulzEquivQCI ℚ q2).toAlgHom
    let _ : Module Λ ℚ := Module.compHom ℚ ε.toRingHom
    let S : ModuleCat.{0} Λ := ModuleCat.of Λ ℚ
    Module.Finite Λ S ∧ Nontrivial S ∧ ¬ Projective S ∧
      ¬ (Subsingleton (Ext.{0} S S 1) ∧ Subsingleton (Ext.{0} S S 2)) := by
  intro q2 Λ ε _ S
  have hscalar : IsScalarTower ℚ Λ S :=
    ⟨fun r b x ↦ by
      change ε (r • b) • x = r • (ε b • x)
      rw [map_smul, smul_assoc]⟩
  have hfinℚ_equiv : ℚ ≃ₗ[ℚ] ((ModuleCat.restrictScalars (algebraMap ℚ Λ)).obj S) :=
    { toFun := id
      invFun := id
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun r x ↦ by
        change r • x = (algebraMap ℚ Λ r) • (show S from x)
        change r * x = ε (algebraMap ℚ Λ r) * x
        rw [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply] }
  have hfinℚ : FiniteDimensional ℚ ((ModuleCat.restrictScalars (algebraMap ℚ Λ)).obj S) :=
    LinearEquiv.finiteDimensional hfinℚ_equiv
  have hfin : Module.Finite Λ S :=
    (finite_iff_finiteDimensional_restrictScalars ℚ Λ S).mpr hfinℚ
  have hnotproj : ¬ Projective S := by
    intro hproj
    have hloc : IsLocalRing Λ := isLocalRing_liuSchulzAlg ℚ q2
    have hfree : Module.Free Λ S :=
      free_of_projective_of_isLocalRing_of_finiteDimensional ℚ Λ S
    let ι := Module.Free.ChooseBasisIndex Λ S
    let b : Module.Basis ι Λ S := Module.Free.chooseBasis Λ S
    let _ : Fintype ι := Module.Free.ChooseBasisIndex.fintype Λ S
    have hdimS :
        Module.finrank ℚ ((ModuleCat.restrictScalars (algebraMap ℚ Λ)).obj S) = 1 := by
      rw [← hfinℚ_equiv.finrank_eq, Module.finrank_self]
    have hlin : S ≃ₗ[Λ] (ι → Λ) := b.equivFun
    have hlinℚ : ((ModuleCat.restrictScalars (algebraMap ℚ Λ)).obj S) ≃ₗ[ℚ] (ι → Λ) :=
      { toFun := hlin
        invFun := hlin.symm
        left_inv := hlin.left_inv
        right_inv := hlin.right_inv
        map_add' := hlin.map_add
        map_smul' := fun r x ↦ by
          change hlin (algebraMap ℚ Λ r • (show S from x)) = r • hlin x
          rw [hlin.map_smul, algebraMap_smul] }
    have hdimProd :
        Module.finrank ℚ ((ModuleCat.restrictScalars (algebraMap ℚ Λ)).obj S) =
          Fintype.card ι * Module.finrank ℚ Λ := by
      rw [hlinℚ.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
        smul_eq_mul]
    rw [hdimS, finrank_liuSchulzAlg ℚ q2] at hdimProd
    have hdvd : 8 ∣ 1 := ⟨Fintype.card ι, by omega⟩
    norm_num at hdvd
  have hnotext : ¬ (Subsingleton (Ext.{0} S S 1) ∧ Subsingleton (Ext.{0} S S 2)) := by
    rintro ⟨h1, h2⟩
    exact hnotproj (liuSchulz_projective_of_ext_one_two_zero ℚ q2 S h1 h2)
  exact ⟨hfin, inferInstanceAs (Nontrivial ℚ), hnotproj, hnotext⟩

end LiuSchulz

end Papers.arxiv_2609_24007
