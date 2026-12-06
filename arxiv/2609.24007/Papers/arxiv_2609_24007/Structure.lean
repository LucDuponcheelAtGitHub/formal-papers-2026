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

public import PaperLib.RingTheory.QuasiFrobenius.Defs
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.RingTheory.LocalRing.Defs
public import Papers.arxiv_2609_24007.PBWBasis
public import TauCeti.Algebra.Algebra.Frobenius.Basic

import Mathlib.RingTheory.Nilpotent.Basic
import TauCeti.RingTheory.Jacobson.Basic

/-!
# Algebraic Structure of Quantum Complete Intersections

This module formalizes the remaining assertions of `lem:structure` in Section 2.1 of Weiheng Xia,
*"The Auslander--Reiten conjecture for quantum complete intersections"*, `arXiv:2609.24007v1`:
locality, the Frobenius functional extracting the top PBW monomial `x^ω`, two-sided
self-injectivity, the `j`-th coordinate `ℤ`-grading `deg_j(x_i) = δ_{ij}`, and diagonal `k`-algebra
automorphisms `δ_λ(x_i) = λ_i x_i` preserving every coordinate grading.

## Main declarations

* `Papers.arxiv_2609_24007.qciAugmentation`, `Papers.arxiv_2609_24007.isUnit_qciAlg_iff`,
  `Papers.arxiv_2609_24007.isLocalRing_qciAlg`: augmentation `A →ₐ[k] k`, characterization of
  units, and locality of `QCIAlg k a q` (`lem:structure`).
* `Papers.arxiv_2609_24007.qciFrobeniusFunctional`,
  `Papers.arxiv_2609_24007.isFrobeniusFunctional_qciFrobeniusFunctional`,
  `Papers.arxiv_2609_24007.isQuasiFrobenius_qciAlg`,
  `Papers.arxiv_2609_24007.isSelfInjective_qciAlg`: Frobenius functional extracting `x^ω`,
  nondegeneracy, and two-sided self-injectivity (`lem:structure`).
* `Papers.arxiv_2609_24007.qciCoordPiece`, `Papers.arxiv_2609_24007.qciCoordGradedAlgebra`:
  the `j`-th coordinate `ℤ`-grading `deg_j(x_i) = δ_{ij}` (`lem:structure`).
* `Papers.arxiv_2609_24007.qciDiagAut`, `Papers.arxiv_2609_24007.qciDiagAut_mem_coordPiece`,
  `Papers.arxiv_2609_24007.qciDiagAut_single_apply_of_mem_coordPiece`: diagonal `k`-algebra
  automorphisms `δ_λ` preserving every coordinate grading (`lem:structure`).

## Source correspondence

* Section 2.1 (`\label{lem:structure}`, L145--149 & L173--184): `qciAugmentation`,
  `isUnit_qciAlg_iff`, `isLocalRing_qciAlg`, `qciFrobeniusFunctional`,
  `isFrobeniusFunctional_qciFrobeniusFunctional`, `isQuasiFrobenius_qciAlg`,
  `isSelfInjective_qciAlg`, `qciCoordPiece`, `qciGen_mem_coordPiece`, `qciCoordGradedAlgebra`,
  `qciDiagAut`, `qciDiagAut_mem_coordPiece`.

## Formalization notes

None.
-/

public section

open scoped DirectSum

namespace Papers.arxiv_2609_24007

universe u

/-! ### 1. Locality, Frobenius Functional, and Self-Injectivity (`lem:structure`) -/

section LocalAndFrobenius

/-- Total degree `∑ i, α i` of an exponent multi-index `α : Fin c → ℕ`. -/
def qciTotalDeg {c : ℕ} (α : Fin c → ℕ) : ℕ :=
  ∑ i : Fin c, α i

/-- Complementary exponent `ω - α ∈ I` (`(ω - α)_i = a_i - 1 - α_i`) for `α ∈ I`. -/
def qciCompExp {c : ℕ} {a : Fin c → ℕ} (α : QCIExp a) : QCIExp a :=
  ⟨fun i ↦ a i - 1 - α.1 i, fun i ↦ by
    have hlt : α.1 i < a i := α.2 i
    dsimp only
    omega⟩

@[simp]
theorem coe_qciCompExp {c : ℕ} {a : Fin c → ℕ} (α : QCIExp a) (i : Fin c) :
    (qciCompExp α).1 i = a i - 1 - α.1 i := by
  rfl

variable (k : Type u) [Field k] {c : ℕ} (a : Fin c → ℕ) (q : Fin c → Fin c → kˣ)

/-- Augmentation homomorphism `ε : QCIAlg k a q →ₐ[k] k` sending every generator `x_i` to `0`
(`A / J ≅ k` in `lem:structure`). -/
noncomputable def qciAugmentation (ha : ∀ i : Fin c, 2 ≤ a i) : QCIAlg k a q →ₐ[k] k :=
  qciLift (fun _ ↦ 0)
    (fun i ↦ zero_pow (Nat.ne_of_gt (lt_of_lt_of_le zero_lt_two (ha i))))
    (fun _ _ _ ↦ by simp)

@[simp]
theorem qciAugmentation_gen (ha : ∀ i : Fin c, 2 ≤ a i) (i : Fin c) :
    qciAugmentation k a q ha (qciGen k a q i) = 0 := by
  exact qciLift_gen _ _ _ i

theorem qciAugmentation_monomial (ha : ∀ i : Fin c, 2 ≤ a i) (α : Fin c → ℕ) :
    qciAugmentation k a q ha (qciMonomial k a q α) = if α = 0 then 1 else 0 := by
  by_cases hα : α = 0
  · subst hα
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, qciMonomial_zero, map_one]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hα]
    have hex : ∃ i : Fin c, α i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hα (funext hall)
    obtain ⟨i, hi⟩ := hex
    rw [qciMonomial_def, map_list_prod]
    refine List.prod_eq_zero ?_
    rw [List.mem_map]
    refine ⟨qciGen k a q i ^ α i, List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩, ?_⟩
    rw [map_pow, qciAugmentation_gen, zero_pow hi]

private lemma mem_span_pos_deg_of_augmentation_eq_zero (ha : ∀ i : Fin c, 2 ≤ a i)
    {x : QCIAlg k a q} (hx : qciAugmentation k a q ha x = 0) :
    x ∈ Submodule.span k
      {m : QCIAlg k a q | ∃ α : QCIExp a, 1 ≤ qciTotalDeg α.1 ∧ m = qciMonomial k a q α.1} := by
  let b := qciBasis k a q ha
  have hrepr := b.sum_repr x
  rw [← hrepr] at hx ⊢
  rw [map_sum] at hx
  have ha0 : ∀ i : Fin c, 0 < a i := fun i ↦ lt_of_lt_of_le zero_lt_two (ha i)
  let z0 : QCIExp a := qciZeroExp a ha0
  have hsum0 : b.repr x z0 = 0 := by
    have hval : ∑ α : QCIExp a,
        qciAugmentation k a q ha (b.repr x α • b α) = b.repr x z0 := by
      rw [Finset.sum_eq_single z0]
      · rw [map_smul, smul_eq_mul]
        change b.repr x z0 * qciAugmentation k a q ha (qciBasis k a q ha z0) = _
        rw [qciBasis_apply, show z0.1 = 0 from coe_qciZeroExp a ha0, qciAugmentation_monomial,
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one]
      · intro α _ hne
        have hne0 : α.1 ≠ 0 := fun h0 ↦ hne (Subtype.ext (h0.trans (coe_qciZeroExp a ha0).symm))
        rw [map_smul, smul_eq_mul]
        change b.repr x α * qciAugmentation k a q ha (qciBasis k a q ha α) = 0
        rw [qciBasis_apply, qciAugmentation_monomial,
          ite_eq_right_iff.mpr fun h ↦ absurd h hne0, mul_zero]
      · intro hnot
        exact absurd (Finset.mem_univ z0) hnot
    exact hval.symm.trans hx
  refine Submodule.sum_mem _ fun α _ ↦ ?_
  by_cases hα : α = z0
  · subst hα
    rw [hsum0, zero_smul]
    exact Submodule.zero_mem _
  · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, ?_, qciBasis_apply k a q ha α⟩)
    have hne0 : α.1 ≠ 0 := fun h0 ↦ hα (Subtype.ext (h0.trans (coe_qciZeroExp a ha0).symm))
    have hex : ∃ i : Fin c, 0 < α.1 i := by
      by_contra hall
      push Not at hall
      exact hne0 (funext fun i ↦ Nat.eq_zero_of_le_zero (hall i))
    obtain ⟨i, hi⟩ := hex
    unfold qciTotalDeg
    exact le_trans hi (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))

private lemma pow_eq_zero_of_augmentation_eq_zero (ha : ∀ i : Fin c, 2 ≤ a i)
    {x : QCIAlg k a q} (hx : qciAugmentation k a q ha x = 0) :
    x ^ (1 + ∑ i : Fin c, (a i - 1)) = 0 := by
  let S : ℕ → Submodule k (QCIAlg k a q) := fun d ↦
    Submodule.span k
      {m : QCIAlg k a q | ∃ α : QCIExp a, d ≤ qciTotalDeg α.1 ∧ m = qciMonomial k a q α.1}
  have hmul_S : ∀ {d₁ d₂ : ℕ} {u v : QCIAlg k a q},
      u ∈ S d₁ → v ∈ S d₂ → u * v ∈ S (d₁ + d₂) := by
    intro d₁ d₂ u v hu hv
    refine Submodule.span_induction
      (p := fun w _ ↦ w * v ∈ S (d₁ + d₂)) ?_ (by simp)
      (fun w₁ w₂ _ _ h₁ h₂ ↦ by rw [add_mul]; exact (S _).add_mem h₁ h₂)
      (fun r w₁ _ h₁ ↦ by rw [smul_mul_assoc]; exact (S _).smul_mem r h₁) hu
    rintro _ ⟨α, hα, rfl⟩
    refine Submodule.span_induction
      (p := fun z _ ↦ qciMonomial k a q α.1 * z ∈ S (d₁ + d₂)) ?_ (by simp)
      (fun z₁ z₂ _ _ h₁ h₂ ↦ by rw [mul_add]; exact (S _).add_mem h₁ h₂)
      (fun r z₁ _ h₁ ↦ by rw [mul_smul_comm]; exact (S _).smul_mem r h₁) hv
    rintro _ ⟨β, hβ, rfl⟩
    rw [qciMonomial_mul]
    split_ifs with hbd
    · refine (S _).smul_mem _ (Submodule.subset_span ⟨⟨α.1 + β.1, hbd⟩, ?_, rfl⟩)
      have hdeg : qciTotalDeg (α.1 + β.1) = qciTotalDeg α.1 + qciTotalDeg β.1 := by
        simp [qciTotalDeg, Pi.add_apply, Finset.sum_add_distrib]
      rw [hdeg]
      exact Nat.add_le_add hα hβ
    · exact (S _).zero_mem
  have hx1 : x ∈ S 1 := mem_span_pos_deg_of_augmentation_eq_zero k a q ha hx
  have hpow : ∀ n : ℕ, 1 ≤ n → x ^ n ∈ S n := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hpos
      · simpa using hx1
      · rw [pow_succ]
        exact hmul_S (ih hpos) hx1
  let N := 1 + ∑ i : Fin c, (a i - 1)
  have hSN : S N = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro y hy
    refine Submodule.span_induction
      (p := fun z _ ↦ z = 0) ?_ rfl
      (fun _ _ _ _ h₁ h₂ ↦ by rw [h₁, h₂, add_zero])
      (fun r _ _ h₁ ↦ by rw [h₁, smul_zero]) hy
    rintro _ ⟨α, hα, rfl⟩
    have hmax : qciTotalDeg α.1 ≤ ∑ i : Fin c, (a i - 1) := by
      unfold qciTotalDeg
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hlt := α.2 i
      omega
    omega
  have hmem := hpow N (by omega)
  rwa [hSN, Submodule.mem_bot] at hmem

/-- Every element of `QCIAlg k a q` is a unit iff its augmentation is nonzero. -/
theorem isUnit_qciAlg_iff (ha : ∀ i : Fin c, 2 ≤ a i) (x : QCIAlg k a q) :
    IsUnit x ↔ qciAugmentation k a q ha x ≠ 0 := by
  refine ⟨fun hx h0 ↦ ?_, fun hne ↦ ?_⟩
  · have hu : IsUnit (qciAugmentation k a q ha x) := hx.map (qciAugmentation k a q ha).toMonoidHom
    exact not_isUnit_zero (h0 ▸ hu)
  · let r : k := qciAugmentation k a q ha x
    let u : kˣ := Units.mk0 r hne
    let n : QCIAlg k a q := (u⁻¹ : kˣ) • x - 1
    have hn0 : qciAugmentation k a q ha n = 0 := by
      rw [map_sub, Units.smul_def, map_smul, map_one, smul_eq_mul, Units.val_inv_eq_inv_val,
        Units.val_mk0, inv_mul_cancel₀ hne, sub_self]
    have hnil : IsNilpotent n :=
      ⟨1 + ∑ i : Fin c, (a i - 1), pow_eq_zero_of_augmentation_eq_zero k a q ha hn0⟩
    have hunit1 : IsUnit (1 + n) := hnil.isUnit_one_add
    have heq : x = algebraMap k (QCIAlg k a q) (u : k) * (1 + n) := by
      rw [← Algebra.smul_def]
      simp [n, Units.smul_def, smul_smul]
    rw [heq]
    exact (u.isUnit.map (algebraMap k (QCIAlg k a q))).mul hunit1

/-- **Locality of `QCIAlg k a q`** (`lem:structure`): `A(a, q)` is a local ring. -/
theorem isLocalRing_qciAlg (ha : ∀ i : Fin c, 2 ≤ a i) : IsLocalRing (QCIAlg k a q) := by
  have : Nontrivial (QCIAlg k a q) := nontrivial_qciAlg k a q ha
  refine IsLocalRing.of_nonunits_add fun x y hx hy ↦ ?_
  rw [mem_nonunits_iff, isUnit_qciAlg_iff k a q ha, not_not] at hx hy ⊢
  rw [map_add, hx, hy, add_zero]

/-- **Frobenius Functional on `QCIAlg k a q`** (`lem:structure`): the linear map `ℓ : A →ₗ[k] k`
extracting the coordinate of the top PBW monomial `x^ω` (`ω_i = a_i - 1`). -/
noncomputable def qciFrobeniusFunctional (ha : ∀ i : Fin c, 2 ≤ a i) :
    QCIAlg k a q →ₗ[k] k :=
  (qciBasis k a q ha).coord (qciTopExp a fun i ↦ lt_of_lt_of_le zero_lt_two (ha i))

theorem qciFrobeniusFunctional_monomial (ha : ∀ i : Fin c, 2 ≤ a i) (α : QCIExp a) :
    qciFrobeniusFunctional k a q ha (qciMonomial k a q α.1) =
      if α = qciTopExp a (fun i ↦ lt_of_lt_of_le zero_lt_two (ha i)) then 1 else 0 := by
  classical
  rw [qciFrobeniusFunctional, ← qciBasis_apply k a q ha α, Module.Basis.coord_apply,
    Module.Basis.repr_self, Finsupp.single_apply, eq_comm]

/-- Diagonal pairing identity `(x^α * x^{ω - β}) ℓ = κ(α, ω - α) δ_{α, β}` from the proof of
`lem:structure`. -/
theorem qciFrobeniusFunctional_monomial_mul_comp (ha : ∀ i : Fin c, 2 ≤ a i) (α β : QCIExp a) :
    qciFrobeniusFunctional k a q ha
        (qciMonomial k a q α.1 * qciMonomial k a q (qciCompExp β).1) =
      if α = β then ((qciKappa q α.1 (qciCompExp α).1 : kˣ) : k) else 0 := by
  classical
  have ha0 : ∀ i : Fin c, 0 < a i := fun i ↦ lt_of_lt_of_le zero_lt_two (ha i)
  rw [qciMonomial_mul]
  by_cases hαβ : α = β
  · subst hαβ
    have hsum : α.1 + (qciCompExp α).1 = (qciTopExp a ha0).1 := by
      ext i
      have hi := α.2 i
      simp only [Pi.add_apply, coe_qciCompExp, coe_qciTopExp]
      omega
    have hbd : IsBoundedExp a (α.1 + (qciCompExp α).1) := by
      rw [hsum]
      exact (qciTopExp a ha0).2
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hbd h, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      Units.smul_def, map_smul,
      show qciMonomial k a q (α.1 + (qciCompExp α).1) =
        qciMonomial k a q (qciTopExp a ha0).1 from congrArg _ hsum,
      qciFrobeniusFunctional_monomial, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, smul_eq_mul,
      mul_one]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hαβ]
    split_ifs with hbd
    · have hnot : (⟨α.1 + (qciCompExp β).1, hbd⟩ : QCIExp a) ≠ qciTopExp a ha0 := by
        intro htop
        apply hαβ
        ext i
        have h1 : α.1 i + (a i - 1 - β.1 i) = a i - 1 := by
          simpa using congrFun (congrArg Subtype.val htop) i
        have h2 : α.1 i < a i := α.2 i
        have h3 : β.1 i < a i := β.2 i
        omega
      rw [Units.smul_def, map_smul,
        show qciMonomial k a q (α.1 + (qciCompExp β).1) =
          qciMonomial k a q (⟨α.1 + (qciCompExp β).1, hbd⟩ : QCIExp a).1 from rfl,
        qciFrobeniusFunctional_monomial, ite_eq_right_iff.mpr fun h ↦ absurd h hnot, smul_zero]
    · simp

/-- **`qciFrobeniusFunctional` is a Frobenius functional** (`lem:structure`). -/
theorem isFrobeniusFunctional_qciFrobeniusFunctional (ha : ∀ i : Fin c, 2 ≤ a i) :
    (qciFrobeniusFunctional k a q ha).IsFrobeniusFunctional := by
  classical
  have : FiniteDimensional k (QCIAlg k a q) := finiteDimensional_qciAlg k a q ha
  refine LinearMap.IsFrobeniusFunctional.of_left fun x hx ↦ ?_
  let b := qciBasis k a q ha
  apply b.ext_elem
  intro α
  rw [map_zero, Finsupp.zero_apply]
  have hval := hx (qciMonomial k a q (qciCompExp α).1)
  rw [← b.sum_repr x, Finset.sum_mul, map_sum] at hval
  have hsingle : ∑ γ : QCIExp a,
      qciFrobeniusFunctional k a q ha
        (b.repr x γ • b γ * qciMonomial k a q (qciCompExp α).1) =
      b.repr x α * ((qciKappa q α.1 (qciCompExp α).1 : kˣ) : k) := by
    rw [Finset.sum_eq_single α]
    · rw [smul_mul_assoc, map_smul, qciBasis_apply, qciFrobeniusFunctional_monomial_mul_comp,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h, smul_eq_mul]
    · intro γ _ hγ
      rw [smul_mul_assoc, map_smul, qciBasis_apply, qciFrobeniusFunctional_monomial_mul_comp,
        ite_eq_right_iff.mpr fun h ↦ absurd h hγ, smul_zero]
    · intro hnot
      exact absurd (Finset.mem_univ α) hnot
  rw [hsingle, mul_eq_zero] at hval
  exact hval.resolve_right (Units.ne_zero _)

/-- **Quasi-Frobenius / Self-Injective Structure** (`lem:structure`): `QCIAlg k a q` is
quasi-Frobenius and in particular two-sided self-injective. -/
theorem isQuasiFrobenius_qciAlg (ha : ∀ i : Fin c, 2 ≤ a i) :
    Ring.IsQuasiFrobenius (QCIAlg k a q) := by
  have : FiniteDimensional k (QCIAlg k a q) := finiteDimensional_qciAlg k a q ha
  exact (isFrobeniusFunctional_qciFrobeniusFunctional k a q ha).isQuasiFrobenius

/-- Two-sided self-injectivity of `QCIAlg k a q` (`lem:structure`). -/
theorem isSelfInjective_qciAlg (ha : ∀ i : Fin c, 2 ≤ a i) :
    Ring.IsSelfInjective (QCIAlg k a q) := by
  exact (isQuasiFrobenius_qciAlg k a q ha).toIsSelfInjective

end LocalAndFrobenius

/-! ### 2. Coordinate `ℤ`-Gradings and Diagonal Automorphisms (`lem:structure`) -/

section GradingsAndDiagAut

variable (k : Type u) [Field k] {c : ℕ} (a : Fin c → ℕ) (q : Fin c → Fin c → kˣ)

/-- Homogeneous piece `B_d^{[j]}` of degree `d : ℤ` for the `j`-th coordinate grading
`deg_j(x_i) = δ_{ij}` on `QCIAlg k a q`: spanned by PBW monomials `x^α` (`α ∈ I`) with `α_j = d`. -/
def qciCoordPiece (j : Fin c) (d : ℤ) : Submodule k (QCIAlg k a q) :=
  Submodule.span k
    {m : QCIAlg k a q | ∃ α : QCIExp a, (α.1 j : ℤ) = d ∧ m = qciMonomial k a q α.1}

/-- Every ordered PBW monomial `x^α` (`α ∈ I`) lies in degree `α_j` of the `j`-th coordinate
grading. -/
theorem qciMonomial_mem_coordPiece (j : Fin c) (α : QCIExp a) :
    qciMonomial k a q α.1 ∈ qciCoordPiece k a q j (α.1 j : ℤ) := by
  exact Submodule.subset_span ⟨α, rfl, rfl⟩

/-- The multiplicative identity `1` lies in degree `0` of every coordinate grading. -/
theorem one_mem_qciCoordPiece_zero (ha : ∀ i : Fin c, 0 < a i) (j : Fin c) :
    (1 : QCIAlg k a q) ∈ qciCoordPiece k a q j 0 := by
  have h0 : qciMonomial k a q (qciZeroExp a ha).1 = 1 := by simp
  have hd : ((qciZeroExp a ha).1 j : ℤ) = 0 := by simp
  exact h0 ▸ Submodule.subset_span ⟨qciZeroExp a ha, hd, rfl⟩

/-- Degree assignment `deg_j(x_i) = δ_{ij}` for canonical generators in the `j`-th coordinate
grading (`lem:structure`). -/
theorem qciGen_mem_coordPiece (ha : ∀ i : Fin c, 2 ≤ a i) (j i : Fin c) :
    qciGen k a q i ∈ qciCoordPiece k a q j (if i = j then 1 else 0) := by
  have h1 : qciMonomial k a q (qciSingleExp a ha i).1 = qciGen k a q i := by simp
  rw [← h1]
  refine Submodule.subset_span ⟨qciSingleExp a ha i, ?_, rfl⟩
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- Multiplication in `QCIAlg k a q` respects the `j`-th coordinate `ℤ`-grading. -/
theorem mul_mem_qciCoordPiece (j : Fin c) {d₁ d₂ : ℤ} {x y : QCIAlg k a q}
    (hx : x ∈ qciCoordPiece k a q j d₁) (hy : y ∈ qciCoordPiece k a q j d₂) :
    x * y ∈ qciCoordPiece k a q j (d₁ + d₂) := by
  refine Submodule.span_induction
    (p := fun u _ ↦ u * y ∈ qciCoordPiece k a q j (d₁ + d₂)) ?_ (by simp)
    (fun u₁ u₂ _ _ h₁ h₂ ↦ by rw [add_mul]; exact Submodule.add_mem _ h₁ h₂)
    (fun r u₁ _ h₁ ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ r h₁) hx
  rintro _ ⟨α, rfl, rfl⟩
  refine Submodule.span_induction
    (p := fun v _ ↦ qciMonomial k a q α.1 * v ∈ qciCoordPiece k a q j ((α.1 j : ℤ) + d₂)) ?_
    (by simp)
    (fun v₁ v₂ _ _ h₁ h₂ ↦ by rw [mul_add]; exact Submodule.add_mem _ h₁ h₂)
    (fun r v₁ _ h₁ ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ r h₁) hy
  rintro _ ⟨β, rfl, rfl⟩
  rw [qciMonomial_mul]
  split_ifs with hbd
  · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨α.1 + β.1, hbd⟩, ?_, rfl⟩)
    simp [Pi.add_apply]
  · exact Submodule.zero_mem _

/-- Projection map sending `x ∈ QCIAlg k a q` to its `d`-th homogeneous component in the `j`-th
coordinate grading. -/
noncomputable def qciCoordDecomposeAux (ha : ∀ i : Fin c, 2 ≤ a i) (j : Fin c) :
    QCIAlg k a q →ₗ[k] ⨁ d : ℤ, qciCoordPiece k a q j d :=
  (qciBasis k a q ha).constr k fun α ↦
    DirectSum.lof k ℤ (fun d ↦ qciCoordPiece k a q j d) (α.1 j : ℤ)
      ⟨qciMonomial k a q α.1, qciMonomial_mem_coordPiece k a q j α⟩

/-- Internal direct-sum decomposition of `QCIAlg k a q` for the `j`-th coordinate grading. -/
@[instance_reducible]
noncomputable def qciCoordDecomposition (ha : ∀ i : Fin c, 2 ≤ a i) (j : Fin c) :
    DirectSum.Decomposition (qciCoordPiece k a q j) where
  decompose' := qciCoordDecomposeAux k a q ha j
  left_inv x := by
    let b := qciBasis k a q ha
    have hcomp :
        (DirectSum.coeLinearMap (qciCoordPiece k a q j)).comp
          (qciCoordDecomposeAux k a q ha j) = LinearMap.id := by
      apply b.ext
      intro α
      rw [LinearMap.comp_apply, LinearMap.id_apply, qciCoordDecomposeAux,
        Module.Basis.constr_basis, DirectSum.lof_eq_of, DirectSum.coeLinearMap_of,
        qciBasis_apply]
    exact LinearMap.congr_fun hcomp x
  right_inv y := by
    refine DirectSum.induction_on y (by simp) (fun d ⟨m, hm⟩ ↦ ?_) (fun u v hu hv ↦ by
      rw [map_add, map_add, hu, hv])
    simp only [DirectSum.coeAddMonoidHom_of]
    refine Submodule.span_induction
      (p := fun z hz ↦ qciCoordDecomposeAux k a q ha j z =
        DirectSum.of (fun t ↦ qciCoordPiece k a q j t) d ⟨z, hz⟩) ?_
      (by
        rw [map_zero]
        exact (map_zero (DirectSum.of (fun t ↦ qciCoordPiece k a q j t) d)).symm)
      (fun z₁ z₂ hz₁ hz₂ h₁ h₂ ↦ by
        rw [map_add, h₁, h₂, ← map_add]
        rfl)
      (fun r z₁ hz₁ h₁ ↦ by
        have hsmul : qciCoordDecomposeAux k a q ha j (r • z₁) =
            r • DirectSum.of (fun t ↦ qciCoordPiece k a q j t) d ⟨z₁, hz₁⟩ := by
          rw [map_smul, h₁]
        rw [hsmul, ← DirectSum.lof_eq_of k ℤ (fun t ↦ qciCoordPiece k a q j t), ← map_smul,
          DirectSum.lof_eq_of]
        rfl) hm
    rintro _ ⟨α, rfl, rfl⟩
    have hb : qciMonomial k a q α.1 = qciBasis k a q ha α := (qciBasis_apply k a q ha α).symm
    conv_lhs => rw [hb, qciCoordDecomposeAux, Module.Basis.constr_basis]
    rw [DirectSum.lof_eq_of]

/-- **Coordinate `ℤ`-Grading Structure** (`lem:structure`): for every generator index `j : Fin c`,
`qciCoordPiece k a q j` makes `QCIAlg k a q` an internally `ℤ`-graded `k`-algebra. -/
@[instance_reducible]
noncomputable def qciCoordGradedAlgebra (ha : ∀ i : Fin c, 2 ≤ a i) (j : Fin c) :
    GradedAlgebra (qciCoordPiece k a q j) where
  __ := qciCoordDecomposition k a q ha j
  one_mem := one_mem_qciCoordPiece_zero k a q (fun i ↦ lt_of_lt_of_le zero_lt_two (ha i)) j
  mul_mem := fun _ _ _ _ hx hy ↦ mul_mem_qciCoordPiece k a q j hx hy

/-- Diagonal `k`-algebra endomorphism sending `x_i ↦ λ_i x_i` (`λ : Fin c → kˣ`). -/
noncomputable def qciDiagAlgHom (lam : Fin c → kˣ) :
    QCIAlg k a q →ₐ[k] QCIAlg k a q :=
  qciLift (fun i ↦ (lam i : k) • qciGen k a q i)
    (fun i ↦ by
      rw [smul_pow, qciGen_pow_eq_zero, smul_zero])
    (fun i j hij ↦ by
      simp only [smul_mul_assoc, mul_smul_comm, qciGen_mul_of_lt hij, smul_smul]
      congr 1
      ring)

@[simp]
theorem qciDiagAlgHom_gen (lam : Fin c → kˣ) (i : Fin c) :
    qciDiagAlgHom k a q lam (qciGen k a q i) = (lam i : k) • qciGen k a q i := by
  exact qciLift_gen _ _ _ i

@[simp]
theorem qciDiagAlgHom_one :
    qciDiagAlgHom k a q (1 : Fin c → kˣ) = AlgHom.id k (QCIAlg k a q) := by
  ext i
  simp

@[simp]
theorem qciDiagAlgHom_comp (lam mu : Fin c → kˣ) :
    (qciDiagAlgHom k a q lam).comp (qciDiagAlgHom k a q mu) = qciDiagAlgHom k a q (lam * mu) := by
  ext i
  simp [smul_smul, Pi.mul_apply, mul_comm]

/-- **Diagonal `k`-Algebra Automorphism** `δ_λ : QCIAlg k a q ≃ₐ[k] QCIAlg k a q` sending
`x_i ↦ λ_i x_i` (`lem:structure`). -/
noncomputable def qciDiagAut (lam : Fin c → kˣ) :
    QCIAlg k a q ≃ₐ[k] QCIAlg k a q :=
  AlgEquiv.ofAlgHom
    (qciDiagAlgHom k a q lam)
    (qciDiagAlgHom k a q lam⁻¹)
    (by rw [qciDiagAlgHom_comp, mul_inv_cancel, qciDiagAlgHom_one])
    (by rw [qciDiagAlgHom_comp, inv_mul_cancel, qciDiagAlgHom_one])

@[simp]
theorem qciDiagAut_gen (lam : Fin c → kˣ) (i : Fin c) :
    qciDiagAut k a q lam (qciGen k a q i) = (lam i : k) • qciGen k a q i := by
  exact qciDiagAlgHom_gen k a q lam i

@[simp]
theorem qciDiagAut_one :
    qciDiagAut k a q (1 : Fin c → kˣ) = AlgEquiv.refl := by
  apply AlgEquiv.ext
  intro x
  change qciDiagAlgHom k a q 1 x = x
  rw [qciDiagAlgHom_one, AlgHom.id_apply]

@[simp]
theorem qciDiagAut_mul (lam mu : Fin c → kˣ) :
    qciDiagAut k a q (lam * mu) = (qciDiagAut k a q mu).trans (qciDiagAut k a q lam) := by
  apply AlgEquiv.ext
  intro x
  change qciDiagAlgHom k a q (lam * mu) x =
    (qciDiagAlgHom k a q lam).comp (qciDiagAlgHom k a q mu) x
  rw [qciDiagAlgHom_comp]

@[simp]
theorem qciDiagAut_symm (lam : Fin c → kˣ) :
    (qciDiagAut k a q lam).symm = qciDiagAut k a q lam⁻¹ := by
  apply AlgEquiv.ext
  intro x
  exact AlgEquiv.ofAlgHom_symm_apply _ _ _ _ x

theorem qciDiagAut_zpow (lam : Fin c → kˣ) (d : ℤ) :
    (qciDiagAut k a q lam) ^ d = qciDiagAut k a q (lam ^ d) := by
  have hnat : ∀ m : ℕ, (qciDiagAut k a q lam) ^ m = qciDiagAut k a q (lam ^ m) := by
    intro m
    induction m with
    | zero =>
      rw [pow_zero, pow_zero, qciDiagAut_one]
      rfl
    | succ m ihm =>
      rw [pow_succ, pow_succ, ihm, qciDiagAut_mul]
      rfl
  cases d with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast, hnat n]
  | negSucc n =>
    rw [zpow_negSucc, zpow_negSucc, hnat (n + 1), ← inv_pow]
    exact qciDiagAut_symm k a q (lam ^ (n + 1))

theorem qciDiagAut_monomial (lam : Fin c → kˣ) (α : Fin c → ℕ) :
    qciDiagAut k a q lam (qciMonomial k a q α) =
      (∏ i : Fin c, (lam i) ^ (α i)) • qciMonomial k a q α := by
  rw [qciMonomial_def]
  have hprod : ∀ L : List (Fin c), L.Nodup →
      qciDiagAut k a q lam ((L.map fun i ↦ (qciGen k a q i) ^ (α i)).prod) =
        ((L.map fun i ↦ (lam i) ^ (α i)).prod : kˣ) •
          (L.map fun i ↦ (qciGen k a q i) ^ (α i)).prod := by
    intro L hnd
    induction L with
    | nil => simp
    | cons i is ih =>
      rw [List.nodup_cons] at hnd
      rw [List.map_cons, List.prod_cons, map_mul, ih hnd.2, map_pow, qciDiagAut_gen, smul_pow,
        List.map_cons, List.prod_cons, Units.smul_def, Units.smul_def, Units.val_mul,
        Units.val_pow_eq_pow_val, smul_mul_smul_comm]
  rw [hprod (List.finRange c) (List.nodup_finRange c), Fin.prod_univ_def]

/-- **Coordinate Grading Preservation by Diagonal Automorphisms** (`lem:structure`): every diagonal
automorphism `δ_λ` preserves every coordinate grading `qciCoordPiece k a q j`. -/
theorem qciDiagAut_mem_coordPiece (lam : Fin c → kˣ) (j : Fin c) {d : ℤ} {x : QCIAlg k a q}
    (hx : x ∈ qciCoordPiece k a q j d) :
    qciDiagAut k a q lam x ∈ qciCoordPiece k a q j d := by
  refine Submodule.span_induction
    (p := fun y _ ↦ qciDiagAut k a q lam y ∈ qciCoordPiece k a q j d) ?_
    (by simp)
    (fun y₁ y₂ _ _ h₁ h₂ ↦ by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)
    (fun r y₁ _ h₁ ↦ by rw [map_smul]; exact Submodule.smul_mem _ r h₁) hx
  rintro _ ⟨α, rfl, rfl⟩
  rw [qciDiagAut_monomial]
  exact Submodule.smul_mem _ _ (qciMonomial_mem_coordPiece k a q j α)

@[simp]
theorem qciDiagAut_mem_coordPiece_iff (lam : Fin c → kˣ) (j : Fin c) {d : ℤ} {x : QCIAlg k a q} :
    qciDiagAut k a q lam x ∈ qciCoordPiece k a q j d ↔ x ∈ qciCoordPiece k a q j d := by
  refine ⟨fun h ↦ ?_, qciDiagAut_mem_coordPiece k a q lam j⟩
  have h' := qciDiagAut_mem_coordPiece k a q lam⁻¹ j h
  rwa [← qciDiagAut_symm, AlgEquiv.symm_apply_apply] at h'

/-- Single-coordinate diagonal scaling `δ_{j, t}` (`t ∈ kˣ`) acts on `qciCoordPiece k a q j d` as
scalar multiplication by `t^d` (used in the proof of `prop:diagonal`). -/
theorem qciDiagAut_single_apply_of_mem_coordPiece
    (j : Fin c) (t : kˣ) {d : ℤ} {b : QCIAlg k a q} (hb : b ∈ qciCoordPiece k a q j d) :
    qciDiagAut k a q (Function.update 1 j t) b = (t ^ d : kˣ) • b := by
  refine Submodule.span_induction
    (p := fun y _ ↦ qciDiagAut k a q (Function.update 1 j t) y = (t ^ d : kˣ) • y) ?_
    (by simp)
    (fun y₁ y₂ _ _ h₁ h₂ ↦ by rw [map_add, h₁, h₂, smul_add])
    (fun r y₁ _ h₁ ↦ by rw [map_smul, h₁, smul_comm]) hb
  rintro _ ⟨α, rfl, rfl⟩
  rw [qciDiagAut_monomial, zpow_natCast]
  congr 1
  rw [Finset.prod_eq_single j]
  · simp
  · intro i _ hij
    simp [Function.update_of_ne hij]
  · intro hnot
    exact absurd (Finset.mem_univ j) hnot

end GradingsAndDiagAut

end Papers.arxiv_2609_24007
