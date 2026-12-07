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

public import Papers.arxiv_2609_04916.GrassmannSecondMinHelpers

import Mathlib.FieldTheory.Finiteness
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
import TauCeti.LinearAlgebra.LinearIndependent.Fin

/-!
# Converse of the Second-Minimum Weight Characterization for Grassmann Codes

This module proves the converse characterization of second-minimum weight codewords of the
Grassmann code $C(\ell, m)$ over $\mathbb{F}_q$ from Section 4 of Muskan Khaneja and Prasant
Singh, *Minimum Schubert Codewords and Second-Minimum Grassmann Codewords* (`arXiv:2609.04916v2`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Specifically, if $2 \le \ell$, $\ell + 2 \le m$, $v_1, \dots, v_{m - \ell - 2} \in V$ are linearly
independent, and $\xi \in \bigwedge^2 V$ has rank $4$ with support disjoint from
$\langle v_1, \dots, v_{m - \ell - 2}\rangle$, then
$$f = v_1 \wedge \dots \wedge v_{m - \ell - 2} \wedge \xi \in \bigwedge^{m-\ell} V$$
evaluates to a codeword of Hamming weight $q^{\ell(m-\ell) - 2}(q^2 + 1)$.

## Main declarations

- `Papers.arxiv_2609_04916.hammingNorm_wedge_bivectorRank_four_of_linearIndependent`
- `Papers.arxiv_2609_04916.hammingNorm_wedge_bivectorRank_four`

## Source correspondence

- Section 4 (`main.tex`, lines 649–693): Theorem `2b` (repaired
  for the sharp assumption $\mathrm{span}(v_1, \dots, v_{m - \ell - 2}) \cap S(\xi) = \{0\}$).

## Formalization Notes

- Section 4 (`main.tex`, lines 649–655, Theorem `2b`): requires $2 \le \ell$, $\ell + 2 \le m$, and
  disjointness $\mathrm{span}(v_1, \dots, v_{m - \ell - 2}) \cap S(\xi) = \{0\}$ (implicitly used
  at line 658 to extend $\{v_1, \dots, v_{m - \ell - 2}\}$ by a symplectic basis of $S(\xi)$).
-/

public section

namespace Papers.arxiv_2609_04916

open scoped BigOperators Papers.arxiv_2609_04916

section ConverseWeight

universe u v

private def mkGrassmannian {F : Type u} {V : Type v} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {ℓ : ℕ} (U : Submodule F V) (h : Module.finrank F U = ℓ) :
    Grassmannian F ℓ V :=
  ⟨U, inferInstance, h⟩

@[simp]
private lemma submodule_mkGrassmannian {F : Type u} {V : Type v} [Field F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {ℓ : ℕ} (U : Submodule F V)
    (h : Module.finrank F U = ℓ) :
    (mkGrassmannian U h).submodule = U :=
  rfl

private lemma coe_linearEquiv_ofEq_exteriorPower {F : Type u} {V : Type v} [Field F]
    [AddCommGroup V] [Module F V] {k₁ k₂ : ℕ} (hk : k₁ = k₂) (w : ⋀[F]^k₁ V) :
    ((LinearEquiv.ofEq (⋀[F]^k₁ V) (⋀[F]^k₂ V) (congrArg (⋀[F]^· V) hk) w : ⋀[F]^k₂ V) :
      ExteriorAlgebra F V) = (w : ExteriorAlgebra F V) := by
  subst hk; rfl

private lemma ofEq_wedgeVec_ofEq {F : Type u} {V : Type v} [Field F] [AddCommGroup V]
    [Module F V] {k₁ k₂ k₃ : ℕ} (h₁₂ : k₁ = k₂) (h₂₃ : k₂ + 1 = k₃) (h₁₃ : k₁ + 1 = k₃)
    (g : ⋀[F]^k₁ V) (x : V) :
    LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· V) h₂₃)
      (wedgeVec (LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· V) h₁₂) g) x) =
      LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· V) h₁₃) (wedgeVec g x) := by
  subst h₁₂; rfl

private lemma isDecomposable_to_ofEq {F : Type u} {V : Type v} [Field F] [AddCommGroup V]
    [Module F V] {k₁ k₂ : ℕ} (hk : k₁ = k₂) {w : ⋀[F]^k₁ V} (hw : IsDecomposable w) :
    IsDecomposable (LinearEquiv.ofEq (⋀[F]^k₁ V) (⋀[F]^k₂ V)
      (congrArg (⋀[F]^· V) hk) w) := by
  subst hk; exact hw

private lemma hammingNorm_smul {F : Type u} {ι : Type*} [Field F] [Fintype ι] [DecidableEq F]
    {c : F} (hc : c ≠ 0) (g : ι → F) :
    hammingNorm (c • g) = hammingNorm g := by
  simp only [hammingNorm, Pi.smul_apply, smul_eq_mul, mul_ne_zero_iff, ne_eq, hc,
    not_false_eq_true, true_and]

private lemma notMem_of_evalOnBasis_wedgeVec_ne_zero {F : Type u} {V : Type v} [Field F]
    [AddCommGroup V] [Module F V] {ℓ₀ m : ℕ} (hℓ₀ : ℓ₀ ≤ m) (hdeg : m - (ℓ₀ + 1) + 1 = m - ℓ₀)
    (b : Module.Basis (Fin m) F V) (f : ⋀[F]^(m - (ℓ₀ + 1)) V) (L' : Grassmannian F ℓ₀ V)
    {x : V}
    (h : evalOnBasis b hℓ₀
      (LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· V) hdeg) (wedgeVec f x)) (pluckerRep L') ≠ 0) :
    x ∉ L'.submodule := by
  intro hx
  apply h
  rw [evalOnBasis_eq_zero_iff_coe_mul_eq_zero, coe_linearEquiv_ofEq_exteriorPower hdeg,
    coe_wedgeVec_apply, mul_assoc]
  have hmem : x ∈ annihilatorSubspace (pluckerRep L') := by rwa [annihilatorSubspace_pluckerRep]
  have h0 : ExteriorAlgebra.ι F x * (pluckerRep L' : ExteriorAlgebra F V) = 0 := by
    rw [ExteriorAlgebra.ι_mul_eq_neg_one_pow_smul_mul (pluckerRep L').2 x, ← coe_wedgeVec_apply,
      (mem_annihilatorSubspace_iff _ _).mp hmem, ZeroMemClass.coe_zero, smul_zero]
  rw [h0, mul_zero]

private lemma evalOnBasis_wedgeVec_eq_zero_iff {F : Type u} {V : Type v} [Field F]
    [AddCommGroup V] [Module F V] {ℓ₀ m : ℕ} (hm : ℓ₀ + 1 ≤ m)
    (hdeg : m - (ℓ₀ + 1) + 1 = m - ℓ₀) (b : Module.Basis (Fin m) F V)
    (f : ⋀[F]^(m - (ℓ₀ + 1)) V) (L' : Grassmannian F ℓ₀ V) {x : V} (hx : x ∉ L'.submodule)
    (L : Grassmannian F (ℓ₀ + 1) V) (hL : L.submodule = L'.submodule ⊔ Submodule.span F {x}) :
    evalOnBasis b (by omega : ℓ₀ ≤ m)
        (LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· V) hdeg) (wedgeVec f x)) (pluckerRep L') = 0 ↔
      evalOnBasis b hm f (pluckerRep L) = 0 := by
  let bL' := Module.finBasisOfFinrankEq F L'.submodule L'.finrank_submodule
  let u' : Fin ℓ₀ → V := L'.submodule.subtype ∘ bL'
  have hu' : LinearIndependent F u' :=
    bL'.linearIndependent.map' L'.submodule.subtype L'.submodule.ker_subtype
  have hspan_u' : Submodule.span F (Set.range u') = L'.submodule := by
    rw [Set.range_comp, ← Submodule.map_span, bL'.span_eq, Submodule.map_top,
      Submodule.range_subtype]
  let u : Fin (ℓ₀ + 1) → V := Fin.snoc u' x
  have hu : LinearIndependent F u :=
    linearIndependent_finSnoc.mpr ⟨hu', by rwa [hspan_u']⟩
  have hu_mem : ∀ i : Fin (ℓ₀ + 1), u i ∈ L.submodule := fun i ↦ by
    rw [hL]
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa [u] using Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)
    · simp only [u, Fin.snoc_castSucc]; exact Submodule.mem_sup_left (bL' j).2
  obtain ⟨c, hc_eq, hc_ne⟩ := exists_smul_pluckerRep_of_mem L hu_mem
  have hne : (-1 : F) ^ ℓ₀ * c ≠ 0 :=
    mul_ne_zero (pow_ne_zero ℓ₀ (neg_ne_zero.mpr one_ne_zero)) (hc_ne hu)
  rw [evalOnBasis_eq_zero_iff_coe_mul_eq_zero, evalOnBasis_eq_zero_iff_coe_mul_eq_zero]
  have hprod :
      ((LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· V) hdeg) (wedgeVec f x) : ⋀[F]^(m - ℓ₀) V) :
          ExteriorAlgebra F V) *
        (pluckerRep L' : ExteriorAlgebra F V) =
      ((-1 : F) ^ ℓ₀ * c) •
        ((f : ExteriorAlgebra F V) * (pluckerRep L : ExteriorAlgebra F V)) := by
    rw [coe_linearEquiv_ofEq_exteriorPower hdeg, coe_wedgeVec_apply, mul_assoc,
      ExteriorAlgebra.ι_mul_eq_neg_one_pow_smul_mul (pluckerRep L').2 x, ← coe_wedgeVec_apply,
      pluckerRep_def, wedgeVec_ιMulti, hc_eq, Submodule.coe_smul, mul_smul_comm, mul_smul_comm,
      smul_smul]
  rw [hprod, smul_eq_zero, or_iff_right hne]

private lemma sum_hammingNorm_wedgeVec_eq {F : Type u} {V : Type v} [Field F] [Fintype F]
    [DecidableEq F] [AddCommGroup V] [Module F V] [FiniteDimensional F V] [Fintype V]
    {ℓ₀ m : ℕ} (hm : ℓ₀ + 1 ≤ m) (b : Module.Basis (Fin m) F V)
    (f : ⋀[F]^(m - (ℓ₀ + 1)) V) :
    (∑ x : V, hammingNorm (grassmannEval b (by omega : ℓ₀ ≤ m)
      (LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· V) (by omega : m - (ℓ₀ + 1) + 1 = m - ℓ₀))
        (wedgeVec f x)))) =
      hammingNorm (grassmannEval b hm f) *
        ((Fintype.card F ^ (ℓ₀ + 1) - 1) * Fintype.card F ^ ℓ₀) := by
  classical
  have hdeg : m - (ℓ₀ + 1) + 1 = m - ℓ₀ := by omega
  have hℓ₀ : ℓ₀ ≤ m := by omega
  let Z := {p : Grassmannian F ℓ₀ V × V //
    evalOnBasis b hℓ₀
      (LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· V) hdeg) (wedgeVec f p.2))
      (pluckerRep p.1) ≠ 0}
  let Supp := {L : Grassmannian F (ℓ₀ + 1) V // grassmannEval b hm f L ≠ 0}
  let proj : Z → Supp := fun p ↦
    have hxL' : p.1.2 ∉ p.1.1.submodule :=
      notMem_of_evalOnBasis_wedgeVec_ne_zero hℓ₀ hdeg b f p.1.1 p.2
    let L : Grassmannian F (ℓ₀ + 1) V :=
      mkGrassmannian (p.1.1.submodule ⊔ Submodule.span F {p.1.2})
        ((Submodule.finrank_sup_span_singleton hxL').trans
          (congrArg (· + 1) p.1.1.finrank_submodule))
    ⟨L, fun h0 ↦ p.2 ((evalOnBasis_wedgeVec_eq_zero_iff hm hdeg b f p.1.1 hxL' L rfl).mpr
      (by simpa [grassmannEval_apply] using h0))⟩
  have hway1 : Fintype.card Z =
      ∑ x : V, hammingNorm (grassmannEval b hℓ₀
        (LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· V) hdeg) (wedgeVec f x))) := by
    rw [Fintype.card_congr (Equiv.sigmaFiberEquiv (fun p : Z ↦ p.1.2)).symm, Fintype.card_sigma]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    let ex : {p : Z // p.1.2 = x} ≃
        {L' : Grassmannian F ℓ₀ V //
          grassmannEval b hℓ₀
            (LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· V) hdeg) (wedgeVec f x)) L' ≠ 0} :=
      { toFun := fun p ↦ ⟨p.1.1.1, by simpa [grassmannEval_apply, p.2] using p.1.2⟩
        invFun := fun q ↦ ⟨⟨(q.1, x), by simpa [grassmannEval_apply] using q.2⟩, rfl⟩
        left_inv := fun ⟨⟨⟨_, _⟩, _⟩, rfl⟩ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr ex, Fintype.card_subtype, hammingNorm, Finset.filter_congr_decidable]
  have hway2 : Fintype.card Z =
      hammingNorm (grassmannEval b hm f) *
        ((Fintype.card F ^ (ℓ₀ + 1) - 1) * Fintype.card F ^ ℓ₀) := by
    rw [Fintype.card_congr (Equiv.sigmaFiberEquiv proj).symm, Fintype.card_sigma]
    have hfib : ∀ L : Supp, Fintype.card {p : Z // proj p = L} =
        (Fintype.card F ^ (ℓ₀ + 1) - 1) * Fintype.card F ^ ℓ₀ := fun L ↦ by
      let FibPair :=
        {q : Grassmannian F ℓ₀ L.1.submodule × L.1.submodule // q.2 ∉ q.1.submodule}
      let e₁ : {p : Z // proj p = L} ≃ FibPair :=
        { toFun := fun ⟨⟨(L', x), hne⟩, hproj⟩ ↦
            have hsup : L'.submodule ⊔ Submodule.span F {x} = L.1.submodule :=
              congrArg (fun q : Supp ↦ q.1.submodule) hproj
            have hL'le : L'.submodule ≤ L.1.submodule := hsup ▸ le_sup_left
            have hxL : x ∈ L.1.submodule :=
              hsup ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)
            have hxL' : x ∉ L'.submodule :=
              notMem_of_evalOnBasis_wedgeVec_ne_zero hℓ₀ hdeg b f L' hne
            let L'' : Grassmannian F ℓ₀ L.1.submodule :=
              ⟨L'.submodule.comap L.1.submodule.subtype, inferInstance,
                (Submodule.comapSubtypeEquivOfLe hL'le).finrank_eq.trans L'.finrank_submodule⟩
            ⟨(L'', ⟨x, hxL⟩), fun hmem ↦ hxL' hmem⟩
          invFun := fun ⟨(L'', x''), hx''⟩ ↦
            let L' : Grassmannian F ℓ₀ V :=
              L''.map L.1.submodule.subtype L.1.submodule.injective_subtype
            have hxL' : (x'' : V) ∉ L'.submodule := fun hmem ↦ by
              rw [Grassmannian.mem_submodule_iff, Grassmannian.mem_map] at hmem
              obtain ⟨y, hy, hyx⟩ := hmem
              exact hx'' (Subtype.ext hyx ▸ hy)
            have hsup : L.1.submodule = L'.submodule ⊔ Submodule.span F {(x'' : V)} := by
              refine (Submodule.eq_of_le_of_finrank_eq
                (sup_le (by rw [Grassmannian.map_submodule]; exact Submodule.map_subtype_le _ _)
                  (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr x''.2))) ?_).symm
              rw [Submodule.finrank_sup_span_singleton hxL', L'.finrank_submodule,
                L.1.finrank_submodule]
            have hne : evalOnBasis b hℓ₀
                (LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· V) hdeg) (wedgeVec f (x'' : V)))
                (pluckerRep L') ≠ 0 := fun h0 ↦ L.2 <| by
              rw [grassmannEval_apply]
              exact (evalOnBasis_wedgeVec_eq_zero_iff hm hdeg b f L' hxL' L.1 hsup).mp h0
            ⟨⟨(L', (x'' : V)), hne⟩, Subtype.ext (Grassmannian.ext hsup.symm)⟩
          left_inv := fun ⟨⟨(L', x), hne⟩, hproj⟩ ↦ by
            have hsup : L'.submodule ⊔ Submodule.span F {x} = L.1.submodule :=
              congrArg (fun q : Supp ↦ q.1.submodule) hproj
            apply Subtype.ext; apply Subtype.ext; ext1
            · apply Grassmannian.ext
              change (L'.submodule.comap L.1.submodule.subtype).map L.1.submodule.subtype =
                L'.submodule
              rw [Submodule.map_comap_subtype, inf_of_le_right (le_sup_left.trans hsup.le)]
            · rfl
          right_inv := fun ⟨(L'', x''), hx''⟩ ↦ by
            apply Subtype.ext; ext1
            · apply Grassmannian.ext
              change
                (L''.map L.1.submodule.subtype L.1.submodule.injective_subtype).submodule.comap
                  L.1.submodule.subtype = L''.submodule
              rw [Grassmannian.map_submodule,
                Submodule.comap_map_eq_of_injective L.1.submodule.injective_subtype]
            · rfl }
      let e₂ : FibPair ≃
          (L'' : Grassmannian F ℓ₀ L.1.submodule) × {x : L.1.submodule // x ∉ L''.submodule} :=
        { toFun := fun ⟨(L'', x''), hx''⟩ ↦ ⟨L'', ⟨x'', hx''⟩⟩
          invFun := fun ⟨L'', ⟨x'', hx''⟩⟩ ↦ ⟨(L'', x''), hx''⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [Fintype.card_congr (e₁.trans e₂), Fintype.card_sigma]
      have hfib_L'' : ∀ L'' : Grassmannian F ℓ₀ L.1.submodule,
          Fintype.card {x : L.1.submodule // x ∉ L''.submodule} =
            Fintype.card F ^ (ℓ₀ + 1) - Fintype.card F ^ ℓ₀ := fun L'' ↦ by
        have htot := Fintype.card_subtype_compl (fun x : L.1.submodule ↦ x ∈ L''.submodule)
        have hin : Fintype.card {x : L.1.submodule // x ∈ L''.submodule} =
            Fintype.card F ^ ℓ₀ := by
          let eSub : {x : L.1.submodule // x ∈ L''.submodule} ≃ L''.submodule :=
            { toFun := fun x ↦ ⟨x.1, x.2⟩
              invFun := fun y ↦ ⟨y.1, y.2⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
          rw [Fintype.card_congr eSub, Module.card_eq_pow_finrank (K := F) (V := L''.submodule),
            L''.finrank_submodule]
        have hLcard : Fintype.card L.1.submodule = Fintype.card F ^ (ℓ₀ + 1) := by
          rw [Module.card_eq_pow_finrank (K := F) (V := L.1.submodule), L.1.finrank_submodule]
        rw [hin, hLcard] at htot
        exact htot
      rw [Finset.sum_congr rfl (fun L'' _ ↦ by convert hfib_L'' L''), Finset.sum_const,
        Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
        natCard_grassmannian L.1.finrank_submodule]
      have hsub_pow : Fintype.card F ^ (ℓ₀ + 1) - Fintype.card F ^ ℓ₀ =
          Fintype.card F ^ ℓ₀ * (Fintype.card F - 1) := by
        rw [pow_succ, Nat.mul_sub_left_distrib, mul_one]
      rw [hsub_pow, ← mul_assoc, mul_comm (qBinom (Fintype.card F) (ℓ₀ + 1) ℓ₀), mul_assoc,
        qBinom_succ_self_mul_sub_one, mul_comm]
    rw [Finset.sum_congr rfl fun L _ ↦ hfib L, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have hsupp : Fintype.card Supp = hammingNorm (grassmannEval b hm f) := by
      rw [Fintype.card_subtype, hammingNorm, Finset.filter_congr_decidable]
    rw [hsupp]
  exact hway1.symm.trans hway2

private lemma span_head_sup_tail_eq_span {F : Type u} {V : Type v} [Field F] [AddCommGroup V]
    [Module F V] {k : ℕ} (w : Fin (k + 4) → V) :
    Submodule.span F (Set.range (fun i : Fin k ↦ w ⟨i.1, by omega⟩)) ⊔
        Submodule.span F
          {w ⟨k, by omega⟩, w ⟨k + 1, by omega⟩, w ⟨k + 2, by omega⟩, w ⟨k + 3, by omega⟩} =
      Submodule.span F (Set.range w) := by
  rw [← Submodule.span_union]
  congr 1; ext y
  simp only [Set.mem_union, Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (⟨i, rfl⟩ | rfl | rfl | rfl | rfl) <;> exact Set.mem_range_self _
  · rintro ⟨i, rfl⟩
    by_cases hi : i.1 < k
    · exact Or.inl ⟨⟨i.1, hi⟩, rfl⟩
    · have hcases : i.1 = k ∨ i.1 = k + 1 ∨ i.1 = k + 2 ∨ i.1 = k + 3 := by omega
      rcases hcases with h | h | h | h
      · exact Or.inr (Or.inl (congrArg w (Fin.ext h)))
      · exact Or.inr (Or.inr (Or.inl (congrArg w (Fin.ext h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (congrArg w (Fin.ext h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (congrArg w (Fin.ext h)))))

private lemma wedge_bivectorRank_four_cons_eq {F : Type u} {V : Type v} [Field F]
    [AddCommGroup V] [Module F V] {k k' d : ℕ} (hk : k' = k + 1) (hd₁ : k' + 2 = d)
    (hd₂ : k + 2 + 1 = d) (w : Fin (k + 4) → V) (x : V) :
    let u' : Fin (k' + 4) → V :=
      Fin.cons x w ∘ Fin.cast (by omega : k' + 4 = (k + 1) + 4)
    LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· V) hd₁)
      (exteriorPower.wedge F V k' 2
        (exteriorPower.ιMulti F k' (fun i : Fin k' ↦ u' ⟨i.1, by omega⟩))
        (exteriorPower.ιMulti F 2 ![u' ⟨k', by omega⟩, u' ⟨k' + 1, by omega⟩] +
          exteriorPower.ιMulti F 2 ![u' ⟨k' + 2, by omega⟩, u' ⟨k' + 3, by omega⟩])) =
      (-1 : F) ^ (k + 2) • LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· V) hd₂)
        (wedgeVec (exteriorPower.wedge F V k 2
          (exteriorPower.ιMulti F k (fun i : Fin k ↦ w ⟨i.1, by omega⟩))
          (exteriorPower.ιMulti F 2 ![w ⟨k, by omega⟩, w ⟨k + 1, by omega⟩] +
            exteriorPower.ιMulti F 2 ![w ⟨k + 2, by omega⟩, w ⟨k + 3, by omega⟩])) x) := by
  subst hk
  intro u'
  let u : Fin ((k + 1) + 4) → V := Fin.cons x w
  let f₀ : ⋀[F]^(k + 2) V := exteriorPower.wedge F V k 2
    (exteriorPower.ιMulti F k (fun i : Fin k ↦ w ⟨i.1, by omega⟩))
    (exteriorPower.ιMulti F 2 ![w ⟨k, by omega⟩, w ⟨k + 1, by omega⟩] +
      exteriorPower.ιMulti F 2 ![w ⟨k + 2, by omega⟩, w ⟨k + 3, by omega⟩])
  let g₀ : ⋀[F]^((k + 1) + 2) V := exteriorPower.wedge F V (k + 1) 2
    (exteriorPower.ιMulti F (k + 1) (fun i : Fin (k + 1) ↦ u ⟨i.1, by omega⟩))
    (exteriorPower.ιMulti F 2 ![u ⟨k + 1, by omega⟩, u ⟨k + 2, by omega⟩] +
      exteriorPower.ιMulti F 2 ![u ⟨k + 3, by omega⟩, u ⟨k + 4, by omega⟩])
  have hhead : (fun i : Fin (k + 1) ↦ u ⟨i.1, by omega⟩) =
      Fin.cons x (fun i : Fin k ↦ w ⟨i.1, by omega⟩) := by
    ext i; induction i using Fin.cases <;> rfl
  have hp₁ : ![u ⟨k + 1, by omega⟩, u ⟨k + 2, by omega⟩] =
      ![w ⟨k, by omega⟩, w ⟨k + 1, by omega⟩] := by
    ext j; fin_cases j <;> rfl
  have hp₂ : ![u ⟨k + 3, by omega⟩, u ⟨k + 4, by omega⟩] =
      ![w ⟨k + 2, by omega⟩, w ⟨k + 3, by omega⟩] := by
    ext j; fin_cases j <;> rfl
  have hg_mul :
      (g₀ : ExteriorAlgebra F V) = ExteriorAlgebra.ι F x * (f₀ : ExteriorAlgebra F V) := by
    dsimp only [g₀, f₀]
    rw [hp₁, hp₂, hhead, ← TauCeti.ExteriorAlgebra.wedgeLeft_ιMulti,
      exteriorPower.coe_wedge, TauCeti.ExteriorAlgebra.coe_wedgeLeft_apply,
      mul_assoc, ← exteriorPower.coe_wedge]
  apply Subtype.ext
  rw [coe_linearEquiv_ofEq_exteriorPower hd₁, SetLike.val_smul,
    coe_linearEquiv_ofEq_exteriorPower hd₂, coe_wedgeVec_apply,
    ← ExteriorAlgebra.ι_mul_eq_neg_one_pow_smul_mul f₀.2 x]
  exact hg_mul

private lemma card_filter_submodule_mem_eq {F : Type u} {V : Type v} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [Fintype V] (S : Submodule F V)
    [DecidablePred (· ∈ S)] :
    (Finset.univ.filter (· ∈ S)).card = Fintype.card F ^ Module.finrank F S := by
  rw [Finset.filter_congr_decidable, ← Fintype.card_subtype, Module.card_eq_pow_finrank (K := F)]

/-- Any exterior form $v_1 \wedge \dots \wedge v_{m-\ell-2} \wedge (v_{m-\ell-1} \wedge v_{m-\ell}
+ v_{m-\ell+1} \wedge v_{m-\ell+2}) \in \bigwedge^{m-\ell} V$ built from $m - \ell + 2$ linearly
independent vectors evaluates to a Grassmann codeword of weight
$q^{\ell(m-\ell) - 2}(q^2 + 1)$. -/
theorem hammingNorm_wedge_bivectorRank_four_of_linearIndependent {F : Type u} {V : Type v}
    [Field F] [Fintype F] [DecidableEq F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {ℓ m : ℕ} (hℓ : 2 ≤ ℓ) (hm : ℓ + 2 ≤ m) (b : Module.Basis (Fin m) F V)
    {w : Fin (m - ℓ - 2 + 4) → V} (hw : LinearIndependent F w) :
    hammingNorm (grassmannEval b (by omega : ℓ ≤ m)
      (LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· V) (by omega : m - ℓ - 2 + 2 = m - ℓ))
        (exteriorPower.wedge F V (m - ℓ - 2) 2
          (exteriorPower.ιMulti F (m - ℓ - 2) (fun i : Fin (m - ℓ - 2) ↦ w ⟨i.1, by omega⟩))
          (exteriorPower.ιMulti F 2 ![w ⟨m - ℓ - 2, by omega⟩, w ⟨m - ℓ - 2 + 1, by omega⟩] +
            exteriorPower.ιMulti F 2
              ![w ⟨m - ℓ - 2 + 2, by omega⟩, w ⟨m - ℓ - 2 + 3, by omega⟩])))) =
      Fintype.card F ^ (ℓ * (m - ℓ) - 2) * (Fintype.card F ^ 2 + 1) := by
  classical
  have : Finite V := Module.finite_of_finite F
  cases nonempty_fintype V
  set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hdimV : Module.finrank F V = m := by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  revert hm w hw
  induction ℓ, hℓ using Nat.le_induction with
  | base =>
    intro hm w hw
    let k := m - 2 - 2
    let f₀ : ⋀[F]^(k + 2) V := exteriorPower.wedge F V k 2
      (exteriorPower.ιMulti F k (fun i : Fin k ↦ w ⟨i.1, by omega⟩))
      (exteriorPower.ιMulti F 2 ![w ⟨k, by omega⟩, w ⟨k + 1, by omega⟩] +
        exteriorPower.ιMulti F 2 ![w ⟨k + 2, by omega⟩, w ⟨k + 3, by omega⟩])
    let f : ⋀[F]^(m - 2) V :=
      LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· V) (by omega : k + 2 = m - 2)) f₀
    have hdc := sum_hammingNorm_wedgeVec_eq (by omega : 1 + 1 ≤ m) b f
    let S₁ : Submodule F V := annihilatorSubspace f₀
    have hS₁_eq : S₁ = Submodule.span F (Set.range (fun i : Fin k ↦ w ⟨i.1, by omega⟩)) :=
      annihilatorSubspace_wedge_bivectorRank_four hw rfl
    have hS₁_dim : Module.finrank F S₁ = k := by
      rw [hS₁_eq]
      change Module.finrank F
        (Submodule.span F (Set.range (w ∘ fun i : Fin k ↦ ⟨i.1, by omega⟩))) = k
      rw [finrank_span_eq_card (hw.comp _ (fun _ _ h ↦ Fin.ext (Fin.mk.inj h))), Fintype.card_fin]
    have hspan_top : Submodule.span F (Set.range w) = ⊤ := by
      refine Submodule.eq_top_of_finrank_eq ?_
      rw [finrank_span_eq_card hw, Fintype.card_fin, hdimV]; omega
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset V) (· ∈ S₁)
      (fun x ↦ hammingNorm (grassmannEval b (by omega : 1 ≤ m)
        (LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· V) (by omega : m - (1 + 1) + 1 = m - 1))
          (wedgeVec f x))))
    have hzero :
        (∑ x ∈ Finset.univ.filter (· ∈ S₁),
          hammingNorm (grassmannEval b (by omega : 1 ≤ m)
            (LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· V) (by omega : m - (1 + 1) + 1 = m - 1))
              (wedgeVec f x)))) = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hx0 : wedgeVec f₀ x = 0 :=
        (mem_annihilatorSubspace_iff f₀ x).mp (Finset.mem_filter.mp hx).2
      rw [ofEq_wedgeVec_ofEq (by omega : k + 2 = m - 2) (by omega : m - (1 + 1) + 1 = m - 1)
        (by omega : k + 2 + 1 = m - 1) f₀ x, hx0, map_zero, map_zero, hammingNorm_zero]
    have hnz :
        (∑ x ∈ Finset.univ.filter (· ∉ S₁),
          hammingNorm (grassmannEval b (by omega : 1 ≤ m)
            (LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· V) (by omega : m - (1 + 1) + 1 = m - 1))
              (wedgeVec f x)))) =
          (q ^ m - q ^ (m - 4)) * q ^ (m - 1) := by
      have hterm : ∀ x ∈ Finset.univ.filter (· ∉ S₁),
          hammingNorm (grassmannEval b (by omega : 1 ≤ m)
            (LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· V) (by omega : m - (1 + 1) + 1 = m - 1))
              (wedgeVec f x))) = q ^ (m - 1) := fun x hx ↦ by
        have hxS₁ : x ∉ annihilatorSubspace f₀ := (Finset.mem_filter.mp hx).2
        have hx_mem : x ∈ annihilatorSubspace f₀ ⊔
            Submodule.span F
              {w ⟨k, by omega⟩, w ⟨k + 1, by omega⟩, w ⟨k + 2, by omega⟩,
                w ⟨k + 3, by omega⟩} := by
          change x ∈ S₁ ⊔ _
          rw [hS₁_eq, span_head_sup_tail_eq_span, hspan_top]; trivial
        have hdec : IsDecomposable (wedgeVec f₀ x) :=
          (isDecomposable_wedgeVec_of_bivectorRank_four_iff hw rfl x).mpr ⟨hx_mem, hxS₁⟩
        rw [ofEq_wedgeVec_ofEq (by omega : k + 2 = m - 2) (by omega : m - (1 + 1) + 1 = m - 1)
          (by omega : k + 2 + 1 = m - 1) f₀ x,
          hammingNorm_grassmannEval_of_isDecomposable b (by omega)
            (isDecomposable_to_ofEq (by omega : k + 2 + 1 = m - 1) hdec), one_mul]
      have hcard : (Finset.univ.filter (· ∉ S₁)).card = q ^ m - q ^ (m - 4) := by
        have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
          (p := (· ∈ S₁))
        rw [Finset.card_univ, card_filter_submodule_mem_eq, hS₁_dim,
          Module.card_eq_pow_finrank (K := F) (V := V), hdimV] at h1
        change q ^ k + (Finset.univ.filter (· ∉ S₁)).card = q ^ m at h1
        rw [show k = m - 4 from by omega] at h1; omega
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard, smul_eq_mul]
    rw [hzero, zero_add, hnz] at hsplit
    rw [← hsplit] at hdc
    set wt := hammingNorm (grassmannEval b (by omega : 2 ≤ m) f)
    have hdc_eq : (q ^ m - q ^ (m - 4)) * q ^ (m - 1) = wt * ((q ^ 2 - 1) * q ^ 1) := by
      simpa [wt, q] using hdc
    have hdc_z : ((q ^ m - q ^ (m - 4)) * q ^ (m - 1) : ℤ) =
        (wt : ℤ) * (((q : ℤ) ^ 2 - 1) * (q : ℤ) ^ 1) := by
      have hsub1 : ((q ^ m - q ^ (m - 4) : ℕ) : ℤ) = (q : ℤ) ^ m - (q : ℤ) ^ (m - 4) :=
        Nat.cast_sub (Nat.pow_le_pow_right (by omega) (by omega))
      have hsub2 : ((q ^ 2 - 1 : ℕ) : ℤ) = (q : ℤ) ^ 2 - 1 :=
        Nat.cast_sub (Nat.one_le_pow 2 q (by omega))
      have hdc' := congrArg (Nat.cast (R := ℤ)) hdc_eq
      push_cast at hdc'
      rw [hsub1, hsub2] at hdc'
      exact hdc'
    have hpow1 : (q : ℤ) ^ m = (q : ℤ) ^ (m - 4) * (q : ℤ) ^ 4 := by
      rw [← pow_add, show m - 4 + 4 = m from by omega]
    have hpow2 : (q : ℤ) ^ (m - 4) * (q : ℤ) ^ (m - 1) =
        (q : ℤ) ^ (2 * (m - 2) - 2) * (q : ℤ) := by
      rw [← pow_add, ← pow_succ]; congr 1; omega
    have hfac : (wt : ℤ) * (((q : ℤ) ^ 2 - 1) * (q : ℤ) ^ 1) =
        ((q : ℤ) ^ (2 * (m - 2) - 2) * ((q : ℤ) ^ 2 + 1)) *
          (((q : ℤ) ^ 2 - 1) * (q : ℤ) ^ 1) := by
      rw [← hdc_z, hpow1]
      linear_combination ((q : ℤ) ^ 2 - 1) * ((q : ℤ) ^ 2 + 1) * hpow2
    have hne : ((q : ℤ) ^ 2 - 1) * (q : ℤ) ^ 1 ≠ 0 := by
      have h2 : (4 : ℤ) ≤ (q : ℤ) ^ 2 := by nlinarith [show (2 : ℤ) ≤ q from by exact_mod_cast hq]
      nlinarith [show (2 : ℤ) ≤ q from by exact_mod_cast hq]
    have hw_z : (wt : ℤ) = (q : ℤ) ^ (2 * (m - 2) - 2) * ((q : ℤ) ^ 2 + 1) :=
      mul_right_cancel₀ hne hfac
    exact Int.ofNat.inj (by simpa using hw_z)
  | succ ℓ' hℓ' ih =>
    intro hm w hw
    let k := m - (ℓ' + 1) - 2
    let f₀ : ⋀[F]^(k + 2) V := exteriorPower.wedge F V k 2
      (exteriorPower.ιMulti F k (fun i : Fin k ↦ w ⟨i.1, by omega⟩))
      (exteriorPower.ιMulti F 2 ![w ⟨k, by omega⟩, w ⟨k + 1, by omega⟩] +
        exteriorPower.ιMulti F 2 ![w ⟨k + 2, by omega⟩, w ⟨k + 3, by omega⟩])
    let f : ⋀[F]^(m - (ℓ' + 1)) V :=
      LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· V) (by omega : k + 2 = m - (ℓ' + 1))) f₀
    have hdc := sum_hammingNorm_wedgeVec_eq (by omega : ℓ' + 1 ≤ m) b f
    let S₁ : Submodule F V := annihilatorSubspace f₀
    let S₂ : Submodule F V := Submodule.span F (Set.range w)
    have hS₁_eq : S₁ = Submodule.span F (Set.range (fun i : Fin k ↦ w ⟨i.1, by omega⟩)) :=
      annihilatorSubspace_wedge_bivectorRank_four hw rfl
    have hS₁_le : S₁ ≤ S₂ := by
      rw [hS₁_eq, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨⟨i.1, by omega⟩, rfl⟩
    have hS₁_dim : Module.finrank F S₁ = k := by
      rw [hS₁_eq]
      change Module.finrank F
        (Submodule.span F (Set.range (w ∘ fun i : Fin k ↦ ⟨i.1, by omega⟩))) = k
      rw [finrank_span_eq_card (hw.comp _ (fun _ _ h ↦ Fin.ext (Fin.mk.inj h))), Fintype.card_fin]
    have hS₂_dim : Module.finrank F S₂ = k + 4 := by
      rw [finrank_span_eq_card hw, Fintype.card_fin]
    let g : V → ℕ := fun x ↦ hammingNorm (grassmannEval b (by omega : ℓ' ≤ m)
      (LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· V) (by omega : m - (ℓ' + 1) + 1 = m - ℓ'))
        (wedgeVec f x)))
    have hsplit1 := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset V) (· ∈ S₂) g
    have hsplit2 := Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (· ∈ S₂)) (· ∈ S₁) g
    rw [Finset.filter_filter, Finset.filter_filter] at hsplit2
    have hzero : (∑ x ∈ Finset.univ.filter (fun x ↦ x ∈ S₂ ∧ x ∈ S₁), g x) = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hx0 : wedgeVec f₀ x = 0 :=
        (mem_annihilatorSubspace_iff f₀ x).mp (Finset.mem_filter.mp hx).2.2
      dsimp only [g]
      rw [ofEq_wedgeVec_ofEq (by omega : k + 2 = m - (ℓ' + 1))
        (by omega : m - (ℓ' + 1) + 1 = m - ℓ') (by omega : k + 2 + 1 = m - ℓ') f₀ x,
        hx0, map_zero, map_zero, hammingNorm_zero]
    have hmid :
        (∑ x ∈ Finset.univ.filter (fun x ↦ x ∈ S₂ ∧ x ∉ S₁), g x) =
          (q ^ (k + 4) - q ^ k) * q ^ (ℓ' * (m - ℓ')) := by
      have hterm : ∀ x ∈ Finset.univ.filter (fun x ↦ x ∈ S₂ ∧ x ∉ S₁),
          g x = q ^ (ℓ' * (m - ℓ')) := fun x hx ↦ by
        obtain ⟨hxS₂, hxS₁⟩ := (Finset.mem_filter.mp hx).2
        have hx_mem : x ∈ annihilatorSubspace f₀ ⊔
            Submodule.span F
              {w ⟨k, by omega⟩, w ⟨k + 1, by omega⟩, w ⟨k + 2, by omega⟩,
                w ⟨k + 3, by omega⟩} := by
          change x ∈ S₁ ⊔ _
          rwa [hS₁_eq, span_head_sup_tail_eq_span]
        have hdec : IsDecomposable (wedgeVec f₀ x) :=
          (isDecomposable_wedgeVec_of_bivectorRank_four_iff hw rfl x).mpr ⟨hx_mem, hxS₁⟩
        dsimp only [g]
        rw [ofEq_wedgeVec_ofEq (by omega : k + 2 = m - (ℓ' + 1))
          (by omega : m - (ℓ' + 1) + 1 = m - ℓ') (by omega : k + 2 + 1 = m - ℓ') f₀ x,
          hammingNorm_grassmannEval_of_isDecomposable b (by omega)
            (isDecomposable_to_ofEq (by omega : k + 2 + 1 = m - ℓ') hdec)]
      have hcard :
          (Finset.univ.filter (fun x ↦ x ∈ S₂ ∧ x ∉ S₁)).card = q ^ (k + 4) - q ^ k := by
        have h1 := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter (· ∈ S₂))
          (p := (· ∈ S₁))
        rw [Finset.filter_filter, Finset.filter_filter] at h1
        have heq1 :
            Finset.univ.filter (fun x ↦ x ∈ S₂ ∧ x ∈ S₁) = Finset.univ.filter (· ∈ S₁) := by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨hS₁_le h, h⟩⟩
        rw [heq1, card_filter_submodule_mem_eq, card_filter_submodule_mem_eq,
          hS₁_dim, hS₂_dim] at h1
        change q ^ k + _ = q ^ (k + 4) at h1; omega
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard, smul_eq_mul]
    have hout :
        (∑ x ∈ Finset.univ.filter (· ∉ S₂), g x) =
          (q ^ m - q ^ (k + 4)) * (q ^ (ℓ' * (m - ℓ') - 2) * (q ^ 2 + 1)) := by
      have hterm : ∀ x ∈ Finset.univ.filter (· ∉ S₂),
          g x = q ^ (ℓ' * (m - ℓ') - 2) * (q ^ 2 + 1) := fun x hx ↦ by
        have hxS₂ : x ∉ Submodule.span F (Set.range w) := (Finset.mem_filter.mp hx).2
        have hux : LinearIndependent F (Fin.cons x w) := linearIndependent_finCons.mpr ⟨hw, hxS₂⟩
        let w' : Fin (m - ℓ' - 2 + 4) → V :=
          Fin.cons x w ∘ Fin.cast (by omega : m - ℓ' - 2 + 4 = (k + 1) + 4)
        have hw' : LinearIndependent F w' := hux.comp _ (Fin.cast_injective _)
        have hih := ih (by omega : ℓ' + 2 ≤ m) hw'
        have hwedge := wedge_bivectorRank_four_cons_eq (F := F) (V := V)
          (by omega : m - ℓ' - 2 = k + 1) (by omega : m - ℓ' - 2 + 2 = m - ℓ')
          (by omega : k + 2 + 1 = m - ℓ') w x
        dsimp only [g]
        rw [ofEq_wedgeVec_ofEq (by omega : k + 2 = m - (ℓ' + 1))
          (by omega : m - (ℓ' + 1) + 1 = m - ℓ') (by omega : k + 2 + 1 = m - ℓ') f₀ x]
        have hsmul : (-1 : F) ^ (k + 2) • LinearEquiv.ofEq _ _
              (congrArg (⋀[F]^· V) (by omega : k + 2 + 1 = m - ℓ')) (wedgeVec f₀ x) =
            LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· V) (by omega : m - ℓ' - 2 + 2 = m - ℓ'))
              (exteriorPower.wedge F V (m - ℓ' - 2) 2
                (exteriorPower.ιMulti F (m - ℓ' - 2)
                  (fun i : Fin (m - ℓ' - 2) ↦ w' ⟨i.1, by omega⟩))
                (exteriorPower.ιMulti F 2
                    ![w' ⟨m - ℓ' - 2, by omega⟩, w' ⟨m - ℓ' - 2 + 1, by omega⟩] +
                  exteriorPower.ιMulti F 2
                    ![w' ⟨m - ℓ' - 2 + 2, by omega⟩, w' ⟨m - ℓ' - 2 + 3, by omega⟩])) :=
          hwedge.symm
        have hne_sign : (-1 : F) ^ (k + 2) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
        rw [← hih, ← hsmul, map_smul, hammingNorm_smul hne_sign]
      have hcard : (Finset.univ.filter (· ∉ S₂)).card = q ^ m - q ^ (k + 4) := by
        have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
          (p := (· ∈ S₂))
        rw [Finset.card_univ, card_filter_submodule_mem_eq, hS₂_dim,
          Module.card_eq_pow_finrank (K := F) (V := V), hdimV] at h1
        change q ^ (k + 4) + _ = q ^ m at h1; omega
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard, smul_eq_mul]
    rw [hzero, zero_add, hmid] at hsplit2
    rw [← hsplit2, hout] at hsplit1
    have hsum_eq : (∑ x : V, g x) =
        (q ^ (k + 4) - q ^ k) * q ^ (ℓ' * (m - ℓ')) +
          (q ^ m - q ^ (k + 4)) * (q ^ (ℓ' * (m - ℓ') - 2) * (q ^ 2 + 1)) := hsplit1.symm
    change (∑ x : V, g x) = _ at hdc
    rw [hsum_eq] at hdc
    let d := m - (ℓ' + 1)
    let wt := hammingNorm (grassmannEval b (by omega : ℓ' + 1 ≤ m) f)
    have h2d : 2 ≤ d := by omega
    have h2lm : 2 ≤ ℓ' * (m - ℓ') := by
      have := Nat.mul_le_mul hℓ' (by omega : 2 ≤ m - ℓ'); omega
    have h2ld : 2 ≤ (ℓ' + 1) * d := by
      have := Nat.mul_le_mul (by omega : 2 ≤ ℓ' + 1) h2d; omega
    have hdc_z :
        (((q : ℤ) ^ (k + 4) - (q : ℤ) ^ k) * (q : ℤ) ^ (ℓ' * (m - ℓ')) +
          ((q : ℤ) ^ m - (q : ℤ) ^ (k + 4)) *
            ((q : ℤ) ^ (ℓ' * (m - ℓ') - 2) * ((q : ℤ) ^ 2 + 1))) =
          (wt : ℤ) * (((q : ℤ) ^ (ℓ' + 1) - 1) * (q : ℤ) ^ ℓ') := by
      have hsub1 : ((q ^ (k + 4) - q ^ k : ℕ) : ℤ) = (q : ℤ) ^ (k + 4) - (q : ℤ) ^ k :=
        Nat.cast_sub (Nat.pow_le_pow_right (by omega) (by omega))
      have hsub2 : ((q ^ m - q ^ (k + 4) : ℕ) : ℤ) = (q : ℤ) ^ m - (q : ℤ) ^ (k + 4) :=
        Nat.cast_sub (Nat.pow_le_pow_right (by omega) (by omega))
      have hsub3 : ((q ^ (ℓ' + 1) - 1 : ℕ) : ℤ) = (q : ℤ) ^ (ℓ' + 1) - 1 :=
        Nat.cast_sub (Nat.one_le_pow (ℓ' + 1) q (by omega))
      have hdc' := congrArg (Nat.cast (R := ℤ)) hdc
      push_cast at hdc'
      rw [hsub1, hsub2, hsub3] at hdc'
      exact hdc'
    have h1 : (q : ℤ) ^ (k + 4) = (q : ℤ) ^ k * (q : ℤ) ^ 4 := by rw [← pow_add]
    have h2 : (q : ℤ) ^ m = (q : ℤ) ^ d * (q : ℤ) ^ (ℓ' + 1) := by
      rw [← pow_add]; congr 1; omega
    have h3 : (q : ℤ) ^ k * (q : ℤ) ^ 2 = (q : ℤ) ^ d := by
      rw [← pow_add]; congr 1; omega
    have h4 : (q : ℤ) ^ (ℓ' * (m - ℓ')) = (q : ℤ) ^ (ℓ' * (m - ℓ') - 2) * (q : ℤ) ^ 2 := by
      rw [← pow_add, Nat.sub_add_cancel h2lm]
    have h5 : (q : ℤ) ^ (ℓ' * (m - ℓ') - 2) * (q : ℤ) ^ d =
        (q : ℤ) ^ ((ℓ' + 1) * d - 2) * (q : ℤ) ^ ℓ' := by
      rw [← pow_add, ← pow_add]; congr 1
      have hmul : (ℓ' + 1) * d = ℓ' * d + d := by ring
      have hmul2 : ℓ' * (m - ℓ') = ℓ' * d + ℓ' := by
        rw [show m - ℓ' = d + 1 from by omega]; ring
      omega
    have hfac : (wt : ℤ) * (((q : ℤ) ^ (ℓ' + 1) - 1) * (q : ℤ) ^ ℓ') =
        ((q : ℤ) ^ ((ℓ' + 1) * d - 2) * ((q : ℤ) ^ 2 + 1)) *
          (((q : ℤ) ^ (ℓ' + 1) - 1) * (q : ℤ) ^ ℓ') := by
      rw [← hdc_z, h1, h2, h4]
      linear_combination ((q : ℤ) ^ 2 + 1) * ((q : ℤ) ^ (ℓ' + 1) - 1) * h5 -
        ((q : ℤ) ^ 2 + 1) * (q : ℤ) ^ (ℓ' * (m - ℓ') - 2) * h3
    have hne : ((q : ℤ) ^ (ℓ' + 1) - 1) * (q : ℤ) ^ ℓ' ≠ 0 := by
      have hpow_gt : (1 : ℤ) < (q : ℤ) ^ (ℓ' + 1) :=
        one_lt_pow₀ (by exact_mod_cast (by omega : 1 < q)) (Nat.succ_ne_zero ℓ')
      have hpow_pos : (0 : ℤ) < (q : ℤ) ^ ℓ' := by positivity
      exact mul_ne_zero (sub_ne_zero.mpr hpow_gt.ne') hpow_pos.ne'
    have hw_z : (wt : ℤ) = (q : ℤ) ^ ((ℓ' + 1) * d - 2) * ((q : ℤ) ^ 2 + 1) :=
      mul_right_cancel₀ hne hfac
    exact Int.ofNat.inj hw_z

/-- **Converse characterization of second-minimum weight Grassmann codewords**: for
$2 \le \ell$ and $\ell + 2 \le m$, if $v_1, \dots, v_{m-\ell-2} \in V$ are linearly independent
and $\xi \in \bigwedge^2 V$ has rank $4$ with support disjoint from
$\langle v_1, \dots, v_{m-\ell-2}\rangle$, then the codeword of
$v_1 \wedge \dots \wedge v_{m-\ell-2} \wedge \xi \in \bigwedge^{m-\ell} V$ has Hamming weight
$q^{\ell(m-\ell) - 2}(q^2 + 1)$. -/
theorem hammingNorm_wedge_bivectorRank_four {F : Type u} {V : Type v} [Field F] [Fintype F]
    [DecidableEq F] [AddCommGroup V] [Module F V] [FiniteDimensional F V] {ℓ m : ℕ}
    (hℓ : 2 ≤ ℓ) (hm : ℓ + 2 ≤ m) (b : Module.Basis (Fin m) F V)
    {v : Fin (m - ℓ - 2) → V} (hv : LinearIndependent F v) {ξ : ⋀[F]^2 V}
    (hξ : bivectorRank ξ = 4)
    (hdisj : Disjoint (Submodule.span F (Set.range v)) (bivectorSupport ξ)) :
    hammingNorm (grassmannEval b (by omega : ℓ ≤ m)
      (LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· V) (by omega : m - ℓ - 2 + 2 = m - ℓ))
        (exteriorPower.wedge F V (m - ℓ - 2) 2 (exteriorPower.ιMulti F (m - ℓ - 2) v) ξ))) =
      Fintype.card F ^ (ℓ * (m - ℓ) - 2) * (Fintype.card F ^ 2 + 1) := by
  obtain ⟨r, u', hu', hspan', hsum'⟩ := exists_darboux_of_bivector ξ
  have h2r : 2 * r = 4 := by
    rw [bivectorRank_def, ← hspan', finrank_span_eq_card hu', Fintype.card_fin] at hξ
    exact hξ
  obtain rfl : r = 2 := by omega
  let u : Fin 4 → V := u'
  have hu : LinearIndependent F u := hu'
  have hspan_u : Submodule.span F (Set.range u) = bivectorSupport ξ := hspan'
  have hξ_eq : ξ = exteriorPower.ιMulti F 2 ![u 0, u 1] +
      exteriorPower.ιMulti F 2 ![u 2, u 3] := by
    rw [hsum', Fin.sum_univ_two]; rfl
  let w : Fin (m - ℓ - 2 + 4) → V := Fin.append v u
  have hw : LinearIndependent F w :=
    TauCeti.linearIndependent_fin_append.mpr ⟨hv, hu, by rwa [hspan_u]⟩
  have hhead : (fun i : Fin (m - ℓ - 2) ↦ w ⟨i.1, by omega⟩) = v := by
    ext i; exact Fin.append_left v u i
  have hw0 : w ⟨m - ℓ - 2, by omega⟩ = u 0 := Fin.append_right v u (0 : Fin 4)
  have hw1 : w ⟨m - ℓ - 2 + 1, by omega⟩ = u 1 := Fin.append_right v u (1 : Fin 4)
  have hw2 : w ⟨m - ℓ - 2 + 2, by omega⟩ = u 2 := Fin.append_right v u (2 : Fin 4)
  have hw3 : w ⟨m - ℓ - 2 + 3, by omega⟩ = u 3 := Fin.append_right v u (3 : Fin 4)
  rw [hξ_eq, ← hhead, ← hw0, ← hw1, ← hw2, ← hw3]
  exact hammingNorm_wedge_bivectorRank_four_of_linearIndependent hℓ hm b hw

end ConverseWeight

end Papers.arxiv_2609_04916
