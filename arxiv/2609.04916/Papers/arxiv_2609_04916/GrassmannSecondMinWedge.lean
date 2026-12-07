module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muskan Khaneja, Prasant Singh, "Minimum
   Schubert Codewords and Second-Minimum Grassmann Codewords", arXiv:2609.04916 (v2),
   https://arxiv.org/abs/2609.04916v2. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2609_04916.SchubertClassification
public import Papers.arxiv_2609_04916.GrassmannSecondMinHelpers

import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Projection
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
import TauCeti.LinearAlgebra.LinearIndependent.Fin

/-!
# Kernel of $\mathrm{Ev}_\theta$, Theorem 4.1 (`2a`), and Counterexamples for Theorem 4.3

This module formalizes the kernel characterization of $\mathrm{Ev}_\theta$, the projection-wedge
and bivector-rank invariance lemmas, Theorem 4.1 (`2a`, sharp form), and the counterexamples
to the unguarded form of Theorem 4.3 (`2b`) from Section 4 of Muskan Khaneja and Prasant
Singh, *Minimum Schubert Codewords and Second-Minimum Grassmann Codewords*
(`arXiv:2609.04916v2`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_04916.mem_ker_schubertEval_secondMinSeq_iff`,
  `Papers.arxiv_2609_04916.finrank_ker_schubertEval_secondMinSeq`:
  full characterization and dimension $\ell + 1$ of $\ker(\mathrm{Ev}_\theta)$.
- `Papers.arxiv_2609_04916.wedge_ιMulti_map_projectionOnto`,
  `Papers.arxiv_2609_04916.bivectorSupport_map_subtype_comp_le`,
  `Papers.arxiv_2609_04916.bivectorRank_map_of_disjoint_ker`:
  projection invariance of wedges and bivector rank preservation under maps disjoint on support.
- `Papers.arxiv_2609_04916.exists_wedge_bivectorRank_four_of_second_min`:
  Theorem 4.1 (`2a`, sharp form) classifying second-minimum weight codewords of $C(\ell, m)$.
- `Papers.arxiv_2609_04916.counterexample_theorem43_unguarded_decomposable`,
  `Papers.arxiv_2609_04916.counterexample_theorem43_unguarded_zero`:
  counterexamples showing the necessity of the support-disjointness hypothesis in Theorem 4.3.

## Source correspondence

- Section 4 (`main.tex`, lines 518–658):
  $\ker(\mathrm{Ev}_\theta)$ characterization, Theorem 4.1 (`2a`), and Theorem 4.3 (`2b`).

## Formalization Notes

- Theorem 4.3 (`2b`, `main.tex` lines 649–655, plus abstract/introduction lines 58, 90–96):
  omits the disjointness hypothesis $\mathrm{span}(v_1, \dots, v_{m-\ell-2}) \cap S(\xi) = \{0\}$;
  without it, $v_1 \wedge \dots \wedge v_{m-\ell-2} \wedge \xi$ can be completely decomposable or
  zero even when $v_i$ are linearly independent and $\mathrm{rank}(\xi) = 4$.
-/

public section

namespace Papers.arxiv_2609_04916

open scoped BigOperators Papers.arxiv_2609_04916

section Helpers

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

private lemma coe_linearEquiv_ofEq_exteriorPower {k₁ k₂ : ℕ} (hk : k₁ = k₂) (w : ⋀[F]^k₁ V) :
    ((LinearEquiv.ofEq (⋀[F]^k₁ V) (⋀[F]^k₂ V) (congrArg (⋀[F]^· V) hk) w : ⋀[F]^k₂ V) :
      ExteriorAlgebra F V) = (w : ExteriorAlgebra F V) := by
  subst hk; rfl

private lemma isDecomposable_of_ofEq {k₁ k₂ : ℕ} (hk : k₁ = k₂) {w : ⋀[F]^k₁ V}
    (hw : IsDecomposable (LinearEquiv.ofEq (⋀[F]^k₁ V) (⋀[F]^k₂ V)
      (congrArg (⋀[F]^· V) hk) w)) : IsDecomposable w := by
  subst hk; exact hw

private lemma ιMulti_two_coe (u v : V) :
    (exteriorPower.ιMulti F 2 ![u, v] : ExteriorAlgebra F V) =
      ExteriorAlgebra.ι F u * ExteriorAlgebra.ι F v := by
  rw [exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_apply]
  simp

private lemma linearIndependent_snoc_of_notMem_span {k : ℕ} {u : Fin k → V}
    (hu : LinearIndependent F u) {x : V} (hx : x ∉ Submodule.span F (Set.range u)) :
    LinearIndependent F (Fin.snoc u x) := by
  let σ : Fin (k + 1) → Fin (k + 1) := Fin.lastCases 0 Fin.succ
  have hσ_inj : Function.Injective σ := by
    intro a b hab
    dsimp only [σ] at hab
    induction a using Fin.lastCases <;> induction b using Fin.lastCases
    · rfl
    · simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at hab
      exact ((Fin.succ_ne_zero _).symm hab).elim
    · simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at hab
      exact (Fin.succ_ne_zero _ hab).elim
    · simp only [Fin.lastCases_castSucc, Fin.succ_inj] at hab
      exact congrArg Fin.castSucc hab
  have hcomp : Fin.cons x u ∘ σ = Fin.snoc u x := by
    ext i; induction i using Fin.lastCases <;> simp [σ]
  rw [← hcomp]
  exact (linearIndependent_finCons.mpr ⟨hu, hx⟩).comp σ hσ_inj

end Helpers

section KernelSecondMin

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- Full characterization of $\ker(\mathrm{Ev}_\theta)$: for a partial flag $A$ adapted to
`DimensionSeq.secondMinSeq ℓ m hℓ hm` and any basis $v_1, \dots, v_{m-\ell-1}$ of $A_1$, an
element $h \in \bigwedge^{m-\ell} V$ lies in $\ker(\mathrm{Ev}_\theta)$ if and only if
$h = v_1 \wedge \dots \wedge v_{m-\ell-1} \wedge y$ for some $y \in V$. -/
theorem mem_ker_schubertEval_secondMinSeq_iff [FiniteDimensional F V]
    {ℓ m : ℕ} (hℓ : 2 ≤ ℓ) (hm : ℓ + 2 ≤ m)
    (A : PartialFlag F V (DimensionSeq.secondMinSeq ℓ m hℓ hm))
    (b : Module.Basis (Fin m) F V) {v : Fin (m - ℓ - 1) → V} (hv : LinearIndependent F v)
    (hvA : ∀ i : Fin (m - ℓ - 1), v i ∈ A.subspace ⟨0, by omega⟩) (h : ⋀[F]^(m - ℓ) V) :
    h ∈ LinearMap.ker (schubertEval A b (by omega)) ↔
      ∃ y : V,
        h = LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· V) (by omega : m - ℓ - 1 + 1 = m - ℓ))
          (wedgeVec (exteriorPower.ιMulti F (m - ℓ - 1) v) y) := by
  refine ⟨fun hh ↦ exists_wedge_eq_of_schubertEval_secondMinSeq_eq_zero hℓ hm A b hh hv hvA, ?_⟩
  rintro ⟨y, rfl⟩
  rw [LinearMap.mem_ker]
  ext ⟨L, hL⟩
  rw [schubertEval_apply, Pi.zero_apply]
  have hdimV : Module.finrank F V = m := by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  have hdimA₀ : Module.finrank F (A.subspace ⟨0, by omega⟩) = m - ℓ - 1 := by
    rw [A.finrank_subspace, DimensionSeq.secondMinSeq_apply]; simp
  have hspan_v : Submodule.span F (Set.range v) = A.subspace ⟨0, by omega⟩ := by
    refine Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.range_subset_iff.mpr hvA)) ?_
    rw [finrank_span_eq_card hv, Fintype.card_fin, hdimA₀]
  have hinf_ne : L.submodule ⊓ Submodule.span F (Set.range v) ≠ ⊥ := by
    rw [hspan_v]
    exact (mem_schubertVariety_secondMinSeq_iff hℓ hm hdimV A L).mp hL
  obtain ⟨z, ⟨hzL, hz_span⟩, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf_ne
  let Lz : Submodule F L.submodule := Submodule.span F {(⟨z, hzL⟩ : L.submodule)}
  obtain ⟨CL, hCL⟩ := Submodule.exists_isCompl Lz
  have hdim_Lz : Module.finrank F Lz = 1 :=
    finrank_span_singleton (fun h0 ↦ hz0 (congrArg Subtype.val h0))
  have hdim_CL : Module.finrank F CL = ℓ - 1 := by
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq Lz CL
    rw [hCL.sup_eq_top, hCL.inf_eq_bot, finrank_top, finrank_bot, add_zero,
      L.finrank_submodule, hdim_Lz] at hmod
    omega
  let bCL := Module.finBasisOfFinrankEq F CL hdim_CL
  let u' : Fin (ℓ - 1) → V := L.submodule.subtype ∘ CL.subtype ∘ bCL
  have hu'_li : LinearIndependent F u' :=
    (bCL.linearIndependent.map' CL.subtype CL.ker_subtype).map'
      L.submodule.subtype L.submodule.ker_subtype
  have hz_not : z ∉ Submodule.span F (Set.range u') := by
    intro hmem
    rw [Set.range_comp, Set.range_comp, ← Submodule.map_span, ← Submodule.map_span,
      bCL.span_eq, Submodule.map_top, Submodule.range_subtype] at hmem
    obtain ⟨w, hwCL, hwz⟩ := hmem
    rw [Submodule.coe_subtype] at hwz
    have hmem_Lz : (⟨z, hzL⟩ : L.submodule) ∈ Lz := Submodule.subset_span (Set.mem_singleton _)
    have hzw : (⟨z, hzL⟩ : L.submodule) = w := Subtype.ext hwz.symm
    have hmem_CL : (⟨z, hzL⟩ : L.submodule) ∈ CL := hzw ▸ hwCL
    have hmem_inf : (⟨z, hzL⟩ : L.submodule) ∈ Lz ⊓ CL := ⟨hmem_Lz, hmem_CL⟩
    rw [hCL.disjoint.eq_bot] at hmem_inf
    exact hz0 (congrArg Subtype.val ((Submodule.mem_bot F).mp hmem_inf))
  have hdegL : ℓ = ℓ - 1 + 1 := by omega
  let w : Fin ℓ → V := Fin.cons z u' ∘ Fin.cast hdegL
  have hw_li : LinearIndependent F w :=
    (linearIndependent_finCons.mpr ⟨hu'_li, hz_not⟩).comp _ (Fin.cast_injective _)
  have hw_mem : ∀ i : Fin ℓ, w i ∈ L.submodule := fun i ↦ by
    dsimp only [w, Function.comp_apply]
    refine (Fin.cast hdegL i).cases hzL (fun j ↦ ?_)
    exact (CL.subtype (bCL j)).2
  obtain ⟨c, hc_eq, hc_ne⟩ := exists_smul_pluckerRep_of_mem L hw_mem
  have hc0 : c ≠ 0 := hc_ne hw_li
  have hv_z : (exteriorPower.ιMulti F (m - ℓ - 1) v : ExteriorAlgebra F V) *
      ExteriorAlgebra.ι F z = 0 := by
    rw [← mem_annihilatorSubspace_iff_mul_ι_eq_zero, annihilatorSubspace_ιMulti hv]
    exact hz_span
  have hyz : ExteriorAlgebra.ι F y * ExteriorAlgebra.ι F z =
      -(ExteriorAlgebra.ι F z * ExteriorAlgebra.ι F y) :=
    eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap y z)
  have hmul0 : c • ((LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· V) (by omega : m - ℓ - 1 + 1 = m - ℓ))
      (wedgeVec (exteriorPower.ιMulti F (m - ℓ - 1) v) y) : ExteriorAlgebra F V) *
        (pluckerRep L : ExteriorAlgebra F V)) = 0 := by
    rw [← mul_smul_comm, ← SetLike.val_smul, ← hc_eq,
      coe_linearEquiv_ofEq_exteriorPower (by omega : m - ℓ - 1 + 1 = m - ℓ), coe_wedgeVec_apply,
      ← exteriorPower.ofEq_ιMulti hdegL.symm, coe_linearEquiv_ofEq_exteriorPower hdegL.symm]
    rw [← TauCeti.ExteriorAlgebra.wedgeLeft_ιMulti, TauCeti.ExteriorAlgebra.coe_wedgeLeft_apply]
    rw [mul_assoc, ← mul_assoc (ExteriorAlgebra.ι F y), hyz, neg_mul, mul_neg,
      ← mul_assoc, ← mul_assoc, hv_z, zero_mul, zero_mul, neg_zero]
  rw [evalOnBasis_eq_zero_iff_coe_mul_eq_zero]
  exact (smul_eq_zero.mp hmul0).resolve_left hc0

/-- The kernel $\ker(\mathrm{Ev}_\theta)$ of the Schubert evaluation map for
`DimensionSeq.secondMinSeq ℓ m hℓ hm` has dimension $\ell + 1$. -/
theorem finrank_ker_schubertEval_secondMinSeq [FiniteDimensional F V]
    {ℓ m : ℕ} (hℓ : 2 ≤ ℓ) (hm : ℓ + 2 ≤ m) (hdim : Module.finrank F V = m)
    (A : PartialFlag F V (DimensionSeq.secondMinSeq ℓ m hℓ hm))
    (b : Module.Basis (Fin m) F V) :
    Module.finrank F (LinearMap.ker (schubertEval A b (by omega))) = ℓ + 1 := by
  have hdimA₀ : Module.finrank F (A.subspace ⟨0, by omega⟩) = m - ℓ - 1 := by
    rw [A.finrank_subspace, DimensionSeq.secondMinSeq_apply]; simp
  let bA₀ := Module.finBasisOfFinrankEq F (A.subspace ⟨0, by omega⟩) hdimA₀
  let v : Fin (m - ℓ - 1) → V := (A.subspace ⟨0, by omega⟩).subtype ∘ bA₀
  have hv : LinearIndependent F v :=
    bA₀.linearIndependent.map' (A.subspace ⟨0, by omega⟩).subtype
      (A.subspace ⟨0, by omega⟩).ker_subtype
  have hvA : ∀ i : Fin (m - ℓ - 1), v i ∈ A.subspace ⟨0, by omega⟩ := fun i ↦ (bA₀ i).2
  have hspan_v : Submodule.span F (Set.range v) = A.subspace ⟨0, by omega⟩ := by
    rw [Set.range_comp, ← Submodule.map_span, bA₀.span_eq, Submodule.map_top,
      Submodule.range_subtype]
  let T : V →ₗ[F] ⋀[F]^(m - ℓ) V :=
    (LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· V) (by omega : m - ℓ - 1 + 1 = m - ℓ))).toLinearMap ∘ₗ
      wedgeVec (exteriorPower.ιMulti F (m - ℓ - 1) v)
  have hker : LinearMap.ker T = A.subspace ⟨0, by omega⟩ := by
    ext y
    rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.map_eq_zero_iff, ← mem_annihilatorSubspace_iff, annihilatorSubspace_ιMulti hv,
      hspan_v]
  have hrange : LinearMap.range T = LinearMap.ker (schubertEval A b (by omega)) := by
    ext h
    rw [LinearMap.mem_range, mem_ker_schubertEval_secondMinSeq_iff hℓ hm A b hv hvA h]
    exact exists_congr fun y ↦ eq_comm
  have hfr := LinearMap.finrank_range_add_finrank_ker T
  rw [hrange, hker, hdimA₀, hdim] at hfr
  omega

end KernelSecondMin

section ProjectionWedgeAndRank

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- **Projection-wedge invariance**: projecting a bivector $\xi \in \bigwedge^2 V$ onto a
complement $C$ of $S = \mathrm{span}(v_1, \dots, v_k)$ does not change
$(v_1 \wedge \dots \wedge v_k) \wedge \xi$. -/
theorem wedge_ιMulti_map_projectionOnto {k : ℕ} {v : Fin k → V} (hv : LinearIndependent F v)
    {C : Submodule F V} (hSC : IsCompl (Submodule.span F (Set.range v)) C) (ξ : ⋀[F]^2 V) :
    exteriorPower.wedge F V k 2 (exteriorPower.ιMulti F k v)
        (exteriorPower.map 2 (C.subtype.comp (Submodule.projectionOnto C _ hSC.symm)) ξ) =
      exteriorPower.wedge F V k 2 (exteriorPower.ιMulti F k v) ξ := by
  let S := Submodule.span F (Set.range v)
  let p : V →ₗ[F] V := C.subtype.comp (Submodule.projectionOnto C S hSC.symm)
  let s : V →ₗ[F] V := S.subtype.comp (Submodule.projectionOnto S C hSC)
  have hs_mem : ∀ x : V, s x ∈ S := fun x ↦ (Submodule.projectionOnto S C hSC x).2
  have hsp : ∀ x : V, x = s x + p x := fun x ↦ by
    have h1 := LinearMap.congr_fun (Submodule.subtype_comp_projectionOnto_add_eq_id hSC) x
    simpa [s, p] using h1.symm
  have hmul_S : ∀ x ∈ S,
      (exteriorPower.ιMulti F k v : ExteriorAlgebra F V) * ExteriorAlgebra.ι F x = 0 := by
    intro x hx
    rwa [← mem_annihilatorSubspace_iff_mul_ι_eq_zero, annihilatorSubspace_ιMulti hv]
  have hmul_swap_S : ∀ (y : V) {x : V}, x ∈ S →
      (exteriorPower.ιMulti F k v : ExteriorAlgebra F V) *
        (ExteriorAlgebra.ι F y * ExteriorAlgebra.ι F x) = 0 := by
    intro y x hx
    rw [eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap y x), mul_neg, ← mul_assoc,
      hmul_S x hx, zero_mul, neg_zero]
  have hL : (exteriorPower.wedge F V k 2 (exteriorPower.ιMulti F k v)).comp
      (exteriorPower.map 2 p) = exteriorPower.wedge F V k 2 (exteriorPower.ιMulti F k v) :=
    exteriorPower.linearMap_ext (AlternatingMap.ext fun w ↦ Subtype.ext <| by
      dsimp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply]
      rw [exteriorPower.coe_wedge, exteriorPower.coe_wedge, exteriorPower.map_apply_ιMulti]
      have hw_eq : w = ![w 0, w 1] := by ext i; fin_cases i <;> rfl
      have hpw_eq : p ∘ w = ![p (w 0), p (w 1)] := by ext i; fin_cases i <;> rfl
      conv_lhs => rw [hpw_eq, ιMulti_two_coe]
      conv_rhs => rw [hw_eq, ιMulti_two_coe, hsp (w 0), hsp (w 1)]
      simp only [map_add, add_mul, mul_add]
      rw [← mul_assoc _ (ExteriorAlgebra.ι F (s (w 0))),
        ← mul_assoc _ (ExteriorAlgebra.ι F (s (w 0))),
        hmul_S _ (hs_mem (w 0)), zero_mul, zero_mul,
        hmul_swap_S (p (w 0)) (hs_mem (w 1)), zero_add, zero_add, zero_add])
  exact LinearMap.congr_fun hL ξ

/-- The bivector support of $\bigwedge^2 (\iota_C \circ f)(\xi)$ is contained in $C$. -/
theorem bivectorSupport_map_subtype_comp_le {W : Type*} [FiniteDimensional F V]
    [AddCommGroup W] [Module F W] (C : Submodule F V) (f : W →ₗ[F] C) (ξ : ⋀[F]^2 W) :
    bivectorSupport (exteriorPower.map 2 (C.subtype.comp f) ξ) ≤ C := by
  rw [exteriorPower.map_comp, LinearMap.comp_apply, bivectorSupport_map_subtype]
  exact Submodule.map_subtype_le C _

/-- Any linear map $f : V \to W$ whose kernel is disjoint from `bivectorSupport ξ` preserves
`bivectorRank ξ`. -/
theorem bivectorRank_map_of_disjoint_ker {W : Type*} [FiniteDimensional F V]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W] (f : V →ₗ[F] W) (ξ : ⋀[F]^2 V)
    (hdisj : Disjoint (LinearMap.ker f) (bivectorSupport ξ)) :
    bivectorRank (exteriorPower.map 2 f ξ) = bivectorRank ξ := by
  let S := bivectorSupport ξ
  let g : S →ₗ[F] W := f.domRestrict S
  have hg_inj : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    have hx_bot : (x : V) ∈ (⊥ : Submodule F V) := by
      rw [← hdisj.eq_bot]; exact ⟨hx, x.2⟩
    exact Subtype.ext ((Submodule.mem_bot F).mp hx_bot)
  have hsupp : bivectorSupport (exteriorPower.map 2 f ξ) = S.map f := by
    apply le_antisymm
    · intro w hw
      rw [mem_bivectorSupport_iff] at hw
      obtain ⟨γ, rfl⟩ := hw
      rw [bivectorContract_map]
      exact Submodule.mem_map_of_mem ((mem_bivectorSupport_iff ξ _).mpr ⟨γ.comp f, rfl⟩)
    · rintro _ ⟨x, hx, rfl⟩
      change x ∈ bivectorSupport ξ at hx
      rw [mem_bivectorSupport_iff] at hx
      obtain ⟨β, rfl⟩ := hx
      obtain ⟨ξS, hξS⟩ := exists_map_subtype_of_bivectorSupport_le (le_rfl : S ≤ S)
      obtain ⟨γ, hγ⟩ := LinearMap.dualMap_surjective_of_injective hg_inj (β.comp S.subtype)
      rw [mem_bivectorSupport_iff]
      refine ⟨γ, ?_⟩
      rw [bivectorContract_map]
      congr 1
      have hcomp : (γ.comp f).comp S.subtype = β.comp S.subtype := by
        ext y; exact LinearMap.congr_fun hγ y
      rw [← hξS, bivectorContract_map, bivectorContract_map, hcomp]
  have hrange : LinearMap.range g = S.map f := by
    ext w
    simp only [LinearMap.mem_range, Submodule.mem_map, Subtype.exists, exists_prop, g,
      LinearMap.domRestrict_apply]
  rw [bivectorRank_def, hsupp, ← hrange, LinearMap.finrank_range_of_inj hg_inj, bivectorRank_def]

end ProjectionWedgeAndRank

section TheoremTwoA

universe u v

private lemma exists_wedge_bivectorRank_four_of_second_min_aux {F : Type u}
    [Field F] [Fintype F] [DecidableEq F] :
    ∀ N : ℕ, ∀ {U : Type v} [AddCommGroup U] [Module F U] [FiniteDimensional F U]
      {ℓ m : ℕ} (_hN : m + ℓ = N) (hℓ : 2 ≤ ℓ) (hm : ℓ + 2 ≤ m)
      (b : Module.Basis (Fin m) F U) {f : ⋀[F]^(m - ℓ) U},
      hammingNorm (grassmannEval b (by omega : ℓ ≤ m) f) =
        Fintype.card F ^ (ℓ * (m - ℓ) - 2) * (Fintype.card F ^ 2 + 1) →
      ∃ (v : Fin (m - ℓ - 2) → U) (ξ : ⋀[F]^2 U),
        LinearIndependent F v ∧ bivectorRank ξ = 4 ∧
          Disjoint (Submodule.span F (Set.range v)) (bivectorSupport ξ) ∧
          f = LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· U) (by omega : m - ℓ - 2 + 2 = m - ℓ))
            (exteriorPower.wedge F U (m - ℓ - 2) 2 (exteriorPower.ιMulti F (m - ℓ - 2) v) ξ) := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro U _ _ _ ℓ m hN hℓ hm b f hwt
    classical
    set q := Fintype.card F
    have hq : 2 ≤ q := Fintype.one_lt_card
    have hdimU : Module.finrank F U = m := by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
    have hf_ne : f ≠ 0 := by
      intro h0
      rw [h0, map_zero, hammingNorm_zero] at hwt
      have hpos : 0 < q ^ (ℓ * (m - ℓ) - 2) * (q ^ 2 + 1) :=
        Nat.mul_pos (pow_pos (by omega) _) (by positivity)
      omega
    by_cases hmℓ : m = 4 ∧ ℓ = 2
    · obtain ⟨rfl, rfl⟩ := hmℓ
      have hr4 : bivectorRank f = 4 := bivectorRank_eq_four_of_second_min_dim_four b hwt
      have : IsEmpty (Fin (4 - 2 - 2)) := Fin.isEmpty
      refine ⟨Fin.elim0, f, linearIndependent_empty_type, hr4, ?_, ?_⟩
      · rw [Set.range_eq_empty, Submodule.span_empty]
        exact disjoint_bot_left
      · apply Subtype.ext
        rw [coe_linearEquiv_ofEq_exteriorPower (by decide : 4 - 2 - 2 + 2 = 4 - 2),
          exteriorPower.coe_wedge, exteriorPower.ιMulti_apply_coe,
          ExteriorAlgebra.ιMulti_zero_apply, one_mul]
    · by_cases hcase1 : ∃ W : Submodule F U, Module.finrank F W = m - 1 ∧
          ∀ L : Grassmannian F ℓ W,
            evalOnBasis b (by omega) f (pluckerRep (L.map W.subtype W.injective_subtype)) = 0
      · obtain ⟨W, hdimW, hvan⟩ := hcase1
        obtain ⟨f₂, rfl⟩ := exists_map_of_forall_grassmannian_eval_eq_zero (by omega) (by omega)
          b W hdimW hvan
        have hf₂ : f₂ ≠ 0 := fun h0 ↦ hf_ne (by simp [h0])
        let bW : Module.Basis (Fin (m - 1)) F W := Module.finBasisOfFinrankEq F W hdimW
        let f₂' : ⋀[F]^((m - 1) - (ℓ - 1)) W :=
          LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· W) (by omega : m - ℓ = (m - 1) - (ℓ - 1))) f₂
        have hf₂' : f₂' ≠ 0 := fun h0 ↦ hf₂ (Subtype.coe_injective <| by
          simpa [f₂', coe_linearEquiv_ofEq_exteriorPower] using
            congrArg (fun x : ⋀[F]^((m - 1) - (ℓ - 1)) W ↦ (x : ExteriorAlgebra F W)) h0)
        rw [hammingNorm_grassmannEval_hyperplane_lift (by omega) (by omega) b W bW f₂] at hwt
        change q ^ (m - ℓ) * hammingNorm (grassmannEval bW (by omega) f₂') =
          q ^ (ℓ * (m - ℓ) - 2) * (q ^ 2 + 1) at hwt
        rcases eq_or_lt_of_le hℓ with rfl | hℓ3
        · exfalso
          have hdec : IsDecomposable f₂' :=
            isDecomposable_of_succ_eq_finrank
              (by rw [Module.finrank_eq_card_basis bW, Fintype.card_fin]; omega) hf₂'
          rw [hammingNorm_grassmannEval_of_isDecomposable bW (by omega) hdec,
            show m - 1 - (2 - 1) = m - 2 from by omega, show 2 - 1 = 1 from rfl, one_mul,
            ← pow_add, show (m - 2) + (m - 2) = 2 * (m - 2) from by ring] at hwt
          have hpow : q ^ (2 * (m - 2) - 2) * (q ^ 2 + 1) =
              q ^ (2 * (m - 2)) + q ^ (2 * (m - 2) - 2) := by
            rw [mul_add, mul_one, ← pow_add, Nat.sub_add_cancel (by omega : 2 ≤ 2 * (m - 2))]
          rw [hpow] at hwt
          have hpos : 0 < q ^ (2 * (m - 2) - 2) := pow_pos (by omega) _
          omega
        · have h1 : m - 1 - (ℓ - 1) = m - ℓ := by omega
          have h2le : 2 ≤ (ℓ - 1) * (m - ℓ) := by
            have := Nat.mul_le_mul (by omega : 2 ≤ ℓ - 1) (by omega : 2 ≤ m - ℓ); omega
          have hmul_sum : ℓ * (m - ℓ) - 2 =
              (m - ℓ) + ((ℓ - 1) * ((m - 1) - (ℓ - 1)) - 2) := by
            have hmul' : ℓ * (m - ℓ) = (m - ℓ) + (ℓ - 1) * (m - ℓ) := by
              calc ℓ * (m - ℓ) = (1 + (ℓ - 1)) * (m - ℓ) := by rw [Nat.add_sub_of_le (by omega)]
                _ = (m - ℓ) + (ℓ - 1) * (m - ℓ) := by ring
            rw [hmul', h1]; omega
          have hwt_sub : hammingNorm (grassmannEval bW (by omega) f₂') =
              q ^ ((ℓ - 1) * ((m - 1) - (ℓ - 1)) - 2) * (q ^ 2 + 1) := by
            refine Nat.eq_of_mul_eq_mul_left (pow_pos (by omega : 0 < q) (m - ℓ)) ?_
            rw [hwt, ← mul_assoc, ← pow_add, ← hmul_sum]
          obtain ⟨vW, ξW, hvW, hξW, hdisjW, hf₂'_eq⟩ :=
            @ih (m - 1 + (ℓ - 1)) (by omega) W _ _ _ (ℓ - 1) (m - 1) rfl
              (by omega) (by omega) bW f₂' hwt_sub
          have hdeg_cast : m - ℓ - 2 = m - 1 - (ℓ - 1) - 2 := by omega
          let v : Fin (m - ℓ - 2) → U := W.subtype ∘ vW ∘ Fin.cast hdeg_cast
          let ξ : ⋀[F]^2 U := exteriorPower.map 2 W.subtype ξW
          refine ⟨v, ξ, (hvW.comp _ (Fin.cast_injective _)).map' W.subtype W.ker_subtype,
            by rw [bivectorRank_map_subtype, hξW], ?_, ?_⟩
          · have hrange_v : Set.range v = Set.range (W.subtype ∘ vW) := by
              ext x; simp only [Set.mem_range, v, Function.comp_apply]
              exact ⟨fun ⟨i, hi⟩ ↦ ⟨Fin.cast hdeg_cast i, hi⟩,
                fun ⟨i, hi⟩ ↦ ⟨Fin.cast hdeg_cast.symm i, by simpa using hi⟩⟩
            have hspan_v : Submodule.span F (Set.range v) =
                (Submodule.span F (Set.range vW)).map W.subtype := by
              rw [hrange_v, Set.range_comp, ← Submodule.map_span]
            rw [hspan_v, bivectorSupport_map_subtype]
            exact Submodule.disjoint_map W.injective_subtype hdisjW
          · apply Subtype.ext
            rw [coe_linearEquiv_ofEq_exteriorPower (by omega : m - ℓ - 2 + 2 = m - ℓ),
              exteriorPower.coe_wedge, exteriorPower.coe_map, exteriorPower.coe_map]
            have hcast_eq : v ∘ Fin.cast hdeg_cast.symm = W.subtype ∘ vW := by
              ext i; simp [v]
            have hcoe_v : (exteriorPower.ιMulti F (m - ℓ - 2) v : ExteriorAlgebra F U) =
                (exteriorPower.map (m - 1 - (ℓ - 1) - 2) W.subtype
                  (exteriorPower.ιMulti F _ vW) : ExteriorAlgebra F U) := by
              rw [exteriorPower.map_apply_ιMulti, ← hcast_eq, exteriorPower.ιMulti_apply_coe,
                exteriorPower.ιMulti_apply_coe, TauCeti.ExteriorAlgebra.ιMulti_comp_cast]
            have hcoe_f₂ : (f₂ : ExteriorAlgebra F W) =
                (exteriorPower.ιMulti F (m - 1 - (ℓ - 1) - 2) vW : ExteriorAlgebra F W) *
                  (ξW : ExteriorAlgebra F W) := by
              have h1' := congrArg (fun x : ⋀[F]^((m - 1) - (ℓ - 1)) W ↦ (x : ExteriorAlgebra F W))
                hf₂'_eq
              dsimp only [f₂'] at h1'
              rwa [coe_linearEquiv_ofEq_exteriorPower h1.symm,
                coe_linearEquiv_ofEq_exteriorPower
                  (by omega : m - 1 - (ℓ - 1) - 2 + 2 = m - 1 - (ℓ - 1)),
                exteriorPower.coe_wedge] at h1'
            rw [hcoe_v, exteriorPower.coe_map, ← map_mul, ← hcoe_f₂]
      · push Not at hcase1
        obtain ⟨W, hdimW, bW, e_m, f₁, f₂, he_m, hf_eq, hwt_f₁⟩ :=
          exists_hyperplane_min_weight_of_second_min hℓ hm b hwt hcase1
        have hf₁ : IsDecomposable f₁ := isDecomposable_of_ofEq (by omega : m - ℓ - 1 = m - 1 - ℓ)
          (isDecomposable_of_hammingNorm_grassmannEval_eq_min bW (by omega) hwt_f₁)
        obtain ⟨A, hA0⟩ := exists_partialFlag_secondMinSeq_zero_eq (F := F) (V := U) hℓ hm hdimU
          ((annihilatorSubspace f₁).map W.subtype)
          (by rw [Submodule.finrank_map_subtype_eq, hf₁.finrank_annihilatorSubspace])
        have hmin_sch := hammingNorm_schubertEval_secondMinSeq_of_hyperplane_min hℓ hm b W hdimW
          he_m hf₁ f₂ hf_eq A hA0 hwt
        obtain ⟨g, hg_schub, hfg_eval⟩ :=
          exists_isSchubertDecomposable_schubertEval_eq_of_minimum_weight A b hmin_sch
        have hg_dec : IsDecomposable g := hg_schub.isDecomposable
        have hbp0 : (DimensionSeq.secondMinSeq ℓ m hℓ hm).IsBlockEndpoint ⟨0, by omega⟩ := by
          rw [DimensionSeq.isBlockEndpoint_iff]
          intro hlt
          simp only [DimensionSeq.secondMinSeq_apply, ↓reduceIte,
            Nat.add_eq_zero_iff, one_ne_zero, and_false]
          omega
        set K₀ := annihilatorSubspace g ⊓ A.subspace ⟨0, by omega⟩
        have hdim_K₀ : Module.finrank F K₀ = m - ℓ - 2 := by
          rw [((isSchubertDecomposable_iff A g).mp hg_schub).2 ⟨0, by omega⟩ hbp0,
            DimensionSeq.secondMinSeq_apply]
          simp only [↓reduceIte]; omega
        let bK₀ := Module.finBasisOfFinrankEq F K₀ hdim_K₀
        let v₀ : Fin (m - ℓ - 2) → U := K₀.subtype ∘ bK₀
        have hv₀ : LinearIndependent F v₀ :=
          bK₀.linearIndependent.map' K₀.subtype K₀.ker_subtype
        have hspan_v₀ : Submodule.span F (Set.range v₀) = K₀ := by
          rw [Set.range_comp, ← Submodule.map_span, bK₀.span_eq, Submodule.map_top,
            Submodule.range_subtype]
        have hdimA₀ : Module.finrank F (A.subspace ⟨0, by omega⟩) = m - ℓ - 1 := by
          rw [A.finrank_subspace, DimensionSeq.secondMinSeq_apply]; simp
        have hnot_le_A₀ : ¬ A.subspace ⟨0, by omega⟩ ≤ K₀ := fun hle ↦ by
          have := Submodule.finrank_mono hle; omega
        obtain ⟨v_last, hv_last_A, hv_last_not⟩ := IsConcreteLE.not_le_iff_exists.mp hnot_le_A₀
        have hdegA : m - ℓ - 2 + 1 = m - ℓ - 1 := by omega
        let vA : Fin (m - ℓ - 1) → U := Fin.snoc v₀ v_last ∘ Fin.cast hdegA.symm
        have hvA_li : LinearIndependent F vA :=
          (linearIndependent_snoc_of_notMem_span hv₀ (by rwa [hspan_v₀])).comp _
            (Fin.cast_injective _)
        have hvA_mem : ∀ i : Fin (m - ℓ - 1), vA i ∈ A.subspace ⟨0, by omega⟩ := fun i ↦ by
          dsimp only [vA, Function.comp_apply]
          generalize Fin.cast hdegA.symm i = p
          induction p using Fin.lastCases with
          | last => simpa using hv_last_A
          | cast j => simp only [Fin.snoc_castSucc]; exact (bK₀ j).2.2
        let K₀_g : Submodule F (annihilatorSubspace g) :=
          K₀.comap (annihilatorSubspace g).subtype
        have hdim_K₀g : Module.finrank F K₀_g = m - ℓ - 2 :=
          ((Submodule.comapSubtypeEquivOfLe (inf_le_left : K₀ ≤ annihilatorSubspace g)).finrank_eq
            ).trans hdim_K₀
        obtain ⟨Cg, hCg⟩ := Submodule.exists_isCompl K₀_g
        have hdim_Cg : Module.finrank F Cg = 2 := by
          have hmod := Submodule.finrank_sup_add_finrank_inf_eq K₀_g Cg
          rw [hCg.sup_eq_top, hCg.inf_eq_bot, finrank_top, finrank_bot, add_zero,
            hg_dec.finrank_annihilatorSubspace, hdim_K₀g] at hmod
          omega
        let bCg := Module.finBasisOfFinrankEq F Cg hdim_Cg
        let u : Fin 2 → U := (annihilatorSubspace g).subtype ∘ Cg.subtype ∘ bCg
        have hu_li : LinearIndependent F u :=
          (bCg.linearIndependent.map' Cg.subtype Cg.ker_subtype).map'
            (annihilatorSubspace g).subtype (annihilatorSubspace g).ker_subtype
        have hK₀_map : K₀_g.map (annihilatorSubspace g).subtype = K₀ := by
          rw [Submodule.map_comap_subtype, inf_of_le_right inf_le_left]
        have hspan_u : Submodule.span F (Set.range u) = Cg.map (annihilatorSubspace g).subtype := by
          rw [Set.range_comp, Set.range_comp, ← Submodule.map_span, ← Submodule.map_span,
            bCg.span_eq, Submodule.map_top, Submodule.range_subtype]
        have hdisj_v₀u : Disjoint (Submodule.span F (Set.range v₀))
            (Submodule.span F (Set.range u)) := by
          rw [hspan_v₀, ← hK₀_map, hspan_u]
          exact Submodule.disjoint_map (annihilatorSubspace g).injective_subtype hCg.disjoint
        have hdeg_g : m - ℓ - 2 + 2 = m - ℓ := by omega
        let w_g : Fin (m - ℓ) → U := Fin.append v₀ u ∘ Fin.cast hdeg_g.symm
        have hw_g_li : LinearIndependent F w_g :=
          (TauCeti.linearIndependent_fin_append.mpr ⟨hv₀, hu_li, hdisj_v₀u⟩).comp _
            (Fin.cast_injective _)
        have hw_g_mem : ∀ i : Fin (m - ℓ), w_g i ∈ annihilatorSubspace g := fun i ↦ by
          dsimp only [w_g, Function.comp_apply]
          generalize Fin.cast hdeg_g.symm i = p
          induction p using Fin.addCases with
          | left j => simp only [Fin.append_left]; exact (bK₀ j).2.1
          | right j => simp only [Fin.append_right]; exact (Cg.subtype (bCg j)).2
        let w_g' : Fin (m - ℓ) → annihilatorSubspace g := fun i ↦ ⟨w_g i, hw_g_mem i⟩
        have hw_g'_li : LinearIndependent F w_g' := hw_g_li.of_comp (annihilatorSubspace g).subtype
        have hw_g'_span : ⊤ ≤ Submodule.span F (Set.range w_g') := by
          rw [Submodule.eq_top_of_finrank_eq
            ((finrank_span_eq_card hw_g'_li).trans
              (by rw [Fintype.card_fin, hg_dec.finrank_annihilatorSubspace]))]
        let bg : Module.Basis (Fin (m - ℓ)) F (annihilatorSubspace g) :=
          Module.Basis.mk hw_g'_li hw_g'_span
        have hbg_coe : ∀ i, (bg i : U) = w_g i := fun i ↦ by rw [Module.Basis.mk_apply]
        obtain ⟨c, hc0, hc_g⟩ := exists_smul_ιMulti_of_basis_annihilatorSubspace
          hg_dec.ne_zero hg_dec.finrank_annihilatorSubspace bg
        have hsch_sub : schubertEval A b (by omega) (f - g) = 0 := by
          rw [map_sub, hfg_eval, sub_self]
        obtain ⟨y, hy_eq⟩ := exists_wedge_eq_of_schubertEval_secondMinSeq_eq_zero hℓ hm A b
          hsch_sub hvA_li hvA_mem
        let η : ⋀[F]^2 U := c • exteriorPower.ιMulti F 2 u
        let ξ₀ : ⋀[F]^2 U := η + exteriorPower.ιMulti F 2 ![v_last, y]
        have hf_ξ₀ : (f : ExteriorAlgebra F U) =
            (exteriorPower.ιMulti F (m - ℓ - 2) v₀ : ExteriorAlgebra F U) *
              (ξ₀ : ExteriorAlgebra F U) := by
          have hg_coe : (g : ExteriorAlgebra F U) =
              (exteriorPower.ιMulti F (m - ℓ - 2) v₀ : ExteriorAlgebra F U) *
                (η : ExteriorAlgebra F U) := by
            have hbg_eq : (fun i ↦ (bg i : U)) = w_g := funext hbg_coe
            rw [← hc_g, hbg_eq, SetLike.val_smul, exteriorPower.ιMulti_apply_coe]
            dsimp only [w_g]
            rw [TauCeti.ExteriorAlgebra.ιMulti_comp_cast hdeg_g.symm (Fin.append v₀ u),
              ← exteriorPower.ιMulti_apply_coe, ← exteriorPower.wedge_ιMulti,
              exteriorPower.coe_wedge, ← mul_smul_comm, ← SetLike.val_smul]
          have hfg_coe : ((f - g : ⋀[F]^(m - ℓ) U) : ExteriorAlgebra F U) =
              (exteriorPower.ιMulti F (m - ℓ - 2) v₀ : ExteriorAlgebra F U) *
                (exteriorPower.ιMulti F 2 ![v_last, y] : ExteriorAlgebra F U) := by
            have h1 := congrArg (fun z : ⋀[F]^(m - ℓ) U ↦ (z : ExteriorAlgebra F U)) hy_eq
            rw [coe_linearEquiv_ofEq_exteriorPower (by omega : m - ℓ - 1 + 1 = m - ℓ),
              coe_wedgeVec_apply, exteriorPower.ιMulti_apply_coe] at h1
            dsimp only [vA] at h1
            rw [TauCeti.ExteriorAlgebra.ιMulti_comp_cast hdegA.symm (Fin.snoc v₀ v_last),
              ← exteriorPower.ιMulti_apply_coe, ← wedgeVec_ιMulti, coe_wedgeVec_apply, mul_assoc,
              ← ιMulti_two_coe] at h1
            exact h1
          have hf_add : (f : ExteriorAlgebra F U) =
              (g : ExteriorAlgebra F U) + ((f - g : ⋀[F]^(m - ℓ) U) : ExteriorAlgebra F U) := by
            rw [Submodule.coe_sub, add_sub_cancel]
          rw [hf_add, hg_coe, hfg_coe, ← mul_add, ← Submodule.coe_add]
        obtain ⟨C, hSC⟩ := Submodule.exists_isCompl (Submodule.span F (Set.range v₀))
        let p : U →ₗ[F] U :=
          C.subtype.comp (Submodule.projectionOnto C (Submodule.span F (Set.range v₀)) hSC.symm)
        let ξ : ⋀[F]^2 U := exteriorPower.map 2 p ξ₀
        have hf_ξ : f = LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· U) hdeg_g)
            (exteriorPower.wedge F U (m - ℓ - 2) 2 (exteriorPower.ιMulti F (m - ℓ - 2) v₀) ξ) := by
          apply Subtype.ext
          rw [coe_linearEquiv_ofEq_exteriorPower hdeg_g,
            wedge_ιMulti_map_projectionOnto hv₀ hSC ξ₀, exteriorPower.coe_wedge, hf_ξ₀]
        have hdisj_C : Disjoint (Submodule.span F (Set.range v₀)) (bivectorSupport ξ) :=
          hSC.disjoint.mono_right (bivectorSupport_map_subtype_comp_le C _ ξ₀)
        have hξ_ne : ξ ≠ 0 := fun h0 ↦ by rw [h0, map_zero, map_zero] at hf_ξ; exact hf_ne hf_ξ
        have hξ_not_dec : ¬ IsDecomposable ξ := by
          intro hξ_dec
          obtain ⟨w, hw_li, hw_eq⟩ :=
            (isDecomposable_iff_exists_linearIndependent_of_one_le (by decide) ξ).mp hξ_dec
          have hdisj_v₀w : Disjoint (Submodule.span F (Set.range v₀))
              (Submodule.span F (Set.range w)) := by
            rwa [← bivectorSupport_ιMulti_eq_span_range hw_li, hw_eq]
          have hli_app : LinearIndependent F (Fin.append v₀ w ∘ Fin.cast hdeg_g.symm) :=
            (TauCeti.linearIndependent_fin_append.mpr ⟨hv₀, hw_li, hdisj_v₀w⟩).comp _
              (Fin.cast_injective _)
          have hf_dec : IsDecomposable f := by
            rw [hf_ξ, ← hw_eq, exteriorPower.wedge_ιMulti, exteriorPower.ofEq_ιMulti hdeg_g]
            exact isDecomposable_ιMulti_of_linearIndependent hli_app
          have hmin_wt := hammingNorm_grassmannEval_of_isDecomposable b (by omega : ℓ ≤ m) hf_dec
          rw [hwt] at hmin_wt
          change _ = q ^ (ℓ * (m - ℓ)) at hmin_wt
          have h2le : 2 ≤ ℓ * (m - ℓ) := by
            have := Nat.mul_le_mul hℓ (by omega : 2 ≤ m - ℓ); omega
          have hpow : q ^ (ℓ * (m - ℓ) - 2) * (q ^ 2 + 1) =
              q ^ (ℓ * (m - ℓ)) + q ^ (ℓ * (m - ℓ) - 2) := by
            rw [mul_add, mul_one, ← pow_add, Nat.sub_add_cancel h2le]
          rw [hpow] at hmin_wt
          have hpos : 0 < q ^ (ℓ * (m - ℓ) - 2) := pow_pos (by omega) _
          omega
        have hker_p : LinearMap.ker p = Submodule.span F (Set.range v₀) := by
          ext x
          rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype,
            ZeroMemClass.coe_eq_zero, Submodule.projectionOnto_apply_eq_zero_iff]
        have hpu_li : LinearIndependent F (p ∘ u) :=
          hu_li.map (by rw [hker_p]; exact hdisj_v₀u.symm)
        have hη'_dec : IsDecomposable (exteriorPower.map 2 p η) := by
          dsimp only [η]
          rw [map_smul, exteriorPower.map_apply_ιMulti]
          exact (isDecomposable_ιMulti_of_linearIndependent hpu_li).smul hc0
        have hξ_sum : ξ = exteriorPower.map 2 p η + exteriorPower.ιMulti F 2 ![p v_last, p y] := by
          dsimp only [ξ, ξ₀]
          rw [map_add, exteriorPower.map_apply_ιMulti]
          congr 2; ext j; fin_cases j <;> rfl
        have hr4 : bivectorRank ξ = 4 := by
          rw [hξ_sum]
          exact bivectorRank_eq_four_of_wedge_not_isDecomposable hη'_dec (p v_last) (p y)
            (hξ_sum ▸ hξ_ne) (hξ_sum ▸ hξ_not_dec)
        exact ⟨v₀, ξ, hv₀, hr4, hdisj_C, hf_ξ⟩

/-- **Theorem 4.1 (`2a`, sharp form)**: for $2 \le \ell$ and $\ell + 2 \le m$, if
$f \in \bigwedge^{m-\ell} V$ yields a codeword $c_f \in C(\ell, m)$ of second-minimum weight
$q^{\ell(m-\ell) - 2}(q^2 + 1)$, then there exist linearly independent vectors
$v_1, \dots, v_{m-\ell-2} \in V$ and a bivector $\xi \in \bigwedge^2 V$ of rank $4$ with
$\mathrm{span}(v_1, \dots, v_{m-\ell-2}) \cap S(\xi) = \{0\}$ such that
$f = v_1 \wedge \dots \wedge v_{m-\ell-2} \wedge \xi$. -/
theorem exists_wedge_bivectorRank_four_of_second_min
    {F : Type u} {V : Type v} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {ℓ m : ℕ} (hℓ : 2 ≤ ℓ) (hm : ℓ + 2 ≤ m)
    (b : Module.Basis (Fin m) F V) {f : ⋀[F]^(m - ℓ) V}
    (hwt : hammingNorm (grassmannEval b (by omega : ℓ ≤ m) f) =
      Fintype.card F ^ (ℓ * (m - ℓ) - 2) * (Fintype.card F ^ 2 + 1)) :
    ∃ (v : Fin (m - ℓ - 2) → V) (ξ : ⋀[F]^2 V),
      LinearIndependent F v ∧ bivectorRank ξ = 4 ∧
        Disjoint (Submodule.span F (Set.range v)) (bivectorSupport ξ) ∧
        f = LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· V) (by omega : m - ℓ - 2 + 2 = m - ℓ))
          (exteriorPower.wedge F V (m - ℓ - 2) 2 (exteriorPower.ιMulti F (m - ℓ - 2) v) ξ) :=
  exists_wedge_bivectorRank_four_of_second_min_aux (m + ℓ) rfl hℓ hm b hwt

end TheoremTwoA

section CounterexamplesTheoremFourThree

universe u v

/-- **Counterexample 1 for unguarded Theorem 4.3 (`2b`)**: over any finite field
$\mathbb{F}_q$ with $\ell = 2, m = 5$, taking $v_1 = b_0$ and
$\xi = b_0 \wedge b_1 + b_2 \wedge b_3$ (rank $4$) yields a completely decomposable nonzero form
$f = v_1 \wedge \xi = b_0 \wedge b_2 \wedge b_3 \in \bigwedge^3 V$ whose codeword has minimum weight
$q^6 \ne q^4(q^2 + 1)$. -/
theorem counterexample_theorem43_unguarded_decomposable
    {F : Type u} {V : Type v} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] (b : Module.Basis (Fin 5) F V) :
    ∃ (v : Fin (5 - 2 - 2) → V) (ξ : ⋀[F]^2 V),
      LinearIndependent F v ∧ bivectorRank ξ = 4 ∧
        let f := LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· V) (by decide : 5 - 2 - 2 + 2 = 5 - 2))
          (exteriorPower.wedge F V (5 - 2 - 2) 2 (exteriorPower.ιMulti F (5 - 2 - 2) v) ξ)
        IsDecomposable f ∧
          hammingNorm (grassmannEval b (by decide : 2 ≤ 5) f) = Fintype.card F ^ (2 * (5 - 2)) ∧
          hammingNorm (grassmannEval b (by decide : 2 ≤ 5) f) ≠
            Fintype.card F ^ (2 * (5 - 2) - 2) * (Fintype.card F ^ 2 + 1) := by
  let v : Fin (5 - 2 - 2) → V := b ∘ fun _ ↦ (0 : Fin 5)
  let w4 : Fin 4 → V := fun i ↦ b ⟨i.1, by omega⟩
  let ξ : ⋀[F]^2 V :=
    exteriorPower.ιMulti F 2 ![b 0, b 1] + exteriorPower.ιMulti F 2 ![b 2, b 3]
  have hv : LinearIndependent F v :=
    b.linearIndependent.comp _ (fun _ _ _ ↦ Fin.ext (by omega))
  have hw4 : LinearIndependent F w4 :=
    b.linearIndependent.comp (fun i : Fin 4 ↦ ⟨i.1, by omega⟩)
      (fun _ _ h ↦ Fin.ext (Fin.mk.inj h))
  have hξ : bivectorRank ξ = 4 := (bivectorRank_eq_four_iff ξ).mpr ⟨w4, hw4, rfl⟩
  let f := LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· V) (by decide : 5 - 2 - 2 + 2 = 5 - 2))
    (exteriorPower.wedge F V (5 - 2 - 2) 2 (exteriorPower.ιMulti F (5 - 2 - 2) v) ξ)
  let idx3 : Fin 3 → Fin 5 := ![0, 2, 3]
  have hidx3_inj : Function.Injective idx3 := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [idx3]
  have hf_eq : f = exteriorPower.ιMulti F (5 - 2) (b ∘ idx3) := by
    apply Subtype.ext
    rw [coe_linearEquiv_ofEq_exteriorPower (by decide : 5 - 2 - 2 + 2 = 5 - 2),
      exteriorPower.coe_wedge, exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_succ_apply,
      ExteriorAlgebra.ιMulti_zero_apply, mul_one]
    change ExteriorAlgebra.ι F (b 0) * ((exteriorPower.ιMulti F 2 ![b 0, b 1] +
        exteriorPower.ιMulti F 2 ![b 2, b 3] : ⋀[F]^2 V) : ExteriorAlgebra F V) =
      (exteriorPower.ιMulti F 3 ![b 0, b 2, b 3] : ExteriorAlgebra F V)
    rw [Submodule.coe_add, ιMulti_two_coe, ιMulti_two_coe, mul_add, ← mul_assoc,
      ExteriorAlgebra.ι_sq_zero, zero_mul, zero_add, exteriorPower.ιMulti_apply_coe,
      ExteriorAlgebra.ιMulti_succ_apply, ← ιMulti_two_coe, exteriorPower.ιMulti_apply_coe]
    rfl
  have hf_dec : IsDecomposable f := by
    rw [hf_eq]
    exact isDecomposable_ιMulti_of_linearIndependent (b.linearIndependent.comp idx3 hidx3_inj)
  have hwt_f :
      hammingNorm (grassmannEval b (by decide : 2 ≤ 5) f) = Fintype.card F ^ (2 * (5 - 2)) :=
    hammingNorm_grassmannEval_of_isDecomposable b (by decide : 2 ≤ 5) hf_dec
  have hne : hammingNorm (grassmannEval b (by decide : 2 ≤ 5) f) ≠
      Fintype.card F ^ (2 * (5 - 2) - 2) * (Fintype.card F ^ 2 + 1) := by
    rw [hwt_f]
    have hpos : 0 < Fintype.card F ^ 4 := pow_pos Fintype.card_pos 4
    have hcalc : Fintype.card F ^ (2 * (5 - 2) - 2) * (Fintype.card F ^ 2 + 1) =
        Fintype.card F ^ (2 * (5 - 2)) + Fintype.card F ^ 4 := by ring
    rw [hcalc]
    omega
  exact ⟨v, ξ, hv, hξ, hf_dec, hwt_f, hne⟩

/-- **Counterexample 2 for unguarded Theorem 4.3 (`2b`)**: over any finite field
$\mathbb{F}_q$ with $\ell = 2, m = 6$, taking $v_1 = b_0, v_2 = b_2$ and
$\xi = b_0 \wedge b_1 + b_2 \wedge b_3$ (rank $4$) yields $f = v_1 \wedge v_2 \wedge \xi = 0$,
whose codeword has weight $0 \ne q^6(q^2 + 1)$. -/
theorem counterexample_theorem43_unguarded_zero
    {F : Type u} {V : Type v} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] (b : Module.Basis (Fin 6) F V) :
    ∃ (v : Fin (6 - 2 - 2) → V) (ξ : ⋀[F]^2 V),
      LinearIndependent F v ∧ bivectorRank ξ = 4 ∧
        let f := LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· V) (by decide : 6 - 2 - 2 + 2 = 6 - 2))
          (exteriorPower.wedge F V (6 - 2 - 2) 2 (exteriorPower.ιMulti F (6 - 2 - 2) v) ξ)
        f = 0 ∧
          hammingNorm (grassmannEval b (by decide : 2 ≤ 6) f) = 0 ∧
          hammingNorm (grassmannEval b (by decide : 2 ≤ 6) f) ≠
            Fintype.card F ^ (2 * (6 - 2) - 2) * (Fintype.card F ^ 2 + 1) := by
  let idx2 : Fin 2 → Fin 6 := ![0, 2]
  have hidx2_inj : Function.Injective idx2 := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [idx2]
  let v : Fin (6 - 2 - 2) → V := b ∘ idx2
  let w4 : Fin 4 → V := fun i ↦ b ⟨i.1, by omega⟩
  let ξ : ⋀[F]^2 V :=
    exteriorPower.ιMulti F 2 ![b 0, b 1] + exteriorPower.ιMulti F 2 ![b 2, b 3]
  have hv : LinearIndependent F v := b.linearIndependent.comp idx2 hidx2_inj
  have hw4 : LinearIndependent F w4 :=
    b.linearIndependent.comp (fun i : Fin 4 ↦ ⟨i.1, by omega⟩)
      (fun _ _ h ↦ Fin.ext (Fin.mk.inj h))
  have hξ : bivectorRank ξ = 4 := (bivectorRank_eq_four_iff ξ).mpr ⟨w4, hw4, rfl⟩
  let f := LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· V) (by decide : 6 - 2 - 2 + 2 = 6 - 2))
    (exteriorPower.wedge F V (6 - 2 - 2) 2 (exteriorPower.ιMulti F (6 - 2 - 2) v) ξ)
  have hf_zero : f = 0 := by
    apply Subtype.ext
    rw [coe_linearEquiv_ofEq_exteriorPower (by decide : 6 - 2 - 2 + 2 = 6 - 2),
      exteriorPower.coe_wedge, ZeroMemClass.coe_zero]
    have hv_coe : (exteriorPower.ιMulti F (6 - 2 - 2) v : ExteriorAlgebra F V) =
        ExteriorAlgebra.ι F (b 0) * ExteriorAlgebra.ι F (b 2) := by
      have hv_eq : v = ![b 0, b 2] := by ext i; fin_cases i <;> rfl
      rw [hv_eq, ιMulti_two_coe]
    have hξ_coe : (ξ : ExteriorAlgebra F V) =
        ExteriorAlgebra.ι F (b 0) * ExteriorAlgebra.ι F (b 1) +
        ExteriorAlgebra.ι F (b 2) * ExteriorAlgebra.ι F (b 3) := by
      dsimp only [ξ]; rw [Submodule.coe_add, ιMulti_two_coe, ιMulti_two_coe]
    rw [hv_coe, hξ_coe, mul_add]
    have hswap : ExteriorAlgebra.ι F (b 2) * ExteriorAlgebra.ι F (b 0) =
        -(ExteriorAlgebra.ι F (b 0) * ExteriorAlgebra.ι F (b 2)) :=
      eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (b 2) (b 0))
    have h1 : (ExteriorAlgebra.ι F (b 0) * ExteriorAlgebra.ι F (b 2)) *
        (ExteriorAlgebra.ι F (b 0) * ExteriorAlgebra.ι F (b 1)) = 0 := by
      rw [mul_assoc, ← mul_assoc (ExteriorAlgebra.ι F (b 2)), hswap, neg_mul, mul_neg,
        ← mul_assoc, ← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul, zero_mul, neg_zero]
    have h2 : (ExteriorAlgebra.ι F (b 0) * ExteriorAlgebra.ι F (b 2)) *
        (ExteriorAlgebra.ι F (b 2) * ExteriorAlgebra.ι F (b 3)) = 0 := by
      rw [mul_assoc, ← mul_assoc (ExteriorAlgebra.ι F (b 2)), ExteriorAlgebra.ι_sq_zero,
        zero_mul, mul_zero]
    rw [h1, h2, add_zero]
  have hwt_f : hammingNorm (grassmannEval b (by decide : 2 ≤ 6) f) = 0 := by
    rw [hf_zero, map_zero, hammingNorm_zero]
  have hne : hammingNorm (grassmannEval b (by decide : 2 ≤ 6) f) ≠
      Fintype.card F ^ (2 * (6 - 2) - 2) * (Fintype.card F ^ 2 + 1) := by
    rw [hwt_f]
    have hpos : 0 < Fintype.card F ^ (2 * (6 - 2) - 2) * (Fintype.card F ^ 2 + 1) :=
      Nat.mul_pos (pow_pos Fintype.card_pos _) (by positivity)
    exact hpos.ne
  exact ⟨v, ξ, hv, hξ, hf_zero, hwt_f, hne⟩

end CounterexamplesTheoremFourThree

end Papers.arxiv_2609_04916
