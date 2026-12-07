module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Gripaios, "Millicharged particles and
   the degree-3 Prouhet-Tarry-Escott problem", arXiv:2610.26092 (v2),
   https://arxiv.org/abs/2610.26092. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Regular.IsSMulRegular
public import Papers.arxiv_2610_26092.ConeIdeal

import Mathlib.FieldTheory.FinTrdeg
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.KrullDimension.FiniteType

/-!
# Section 3: Associated-Prime Avoidance and Regularity on the Smooth Cone Locus ($m \ge 4$)

This module proves that the discriminant element $D \cdot T_1 \cdot Q_T$ (`coneRegElem K hm2`)
avoids all associated primes of `MvPolynomial (coneVar m) K ⧸ coneIdeal K m` for $m \ge 4$ over
any characteristic-zero field $K$, by combining height-unmixedness (`isHeightUnmixed_coneIdeal`)
with transcendence-degree upper bounds on minimal primes containing $D$, $T_1$, or $Q_T$. It
concludes that `Ideal.Quotient.mk (coneIdeal K m) (coneRegElem K hm2)` is a nonzerodivisor
(`IsSMulRegular`).

## Main declarations

* `Papers.«arxiv-2610.26092».isSMulRegular_coneRegElem`: the smooth-locus element
  `Ideal.Quotient.mk (coneIdeal K m) (coneRegElem K hm2)` is `IsSMulRegular` on the reduced cone
  quotient `MvPolynomial (coneVar m) K ⧸ coneIdeal K m` for $m \ge 4$ over any
  characteristic-zero field $K$.

## Source correspondence

* `millicharge.tex` (`arXiv:2610.26092v2`), lines 265–323.
-/

public section

universe u

namespace Papers.arxiv_2610_26092

open MvPolynomial

section ConeRegularity

private theorem aeval_mem_adjoin {K F : Type u} [Field K] [Field F] [Algebra K F] {n : ℕ}
    (v : Fin n → F) (P : MvPolynomial (Fin n) K) :
    aeval v P ∈ IntermediateField.adjoin K (Set.range v) :=
  (show aeval v P ∈ (IntermediateField.adjoin K (Set.range v)).toSubalgebra from by
    rw [aeval_def]; exact eval₂_mem (fun _ _ ↦ algebraMap_mem _ _) fun j ↦
      IntermediateField.subset_adjoin K _ ⟨j, rfl⟩)

private theorem mem_adjoin_coneS (K : Type u) [Field K] {F : Type u} [Field F] [Algebra K F]
    {m : ℕ} (φ : MvPolynomial (coneVar m) K →ₐ[K] F) (i : Fin m) :
    φ (coneS K m i) ∈ Algebra.adjoin K (Set.range fun j : Fin (m - 1) ↦ φ (X (Sum.inr j))) := by
  let S := Algebra.adjoin K (Set.range fun j : Fin (m - 1) ↦ φ (X (Sum.inr j)))
  have hV : ∀ k : Fin m, φ (coneV K m k) ∈ S := fun k ↦ by
    by_cases hk : k.1 < m - 1
    · rw [coneV_lt K hk]; exact Algebra.subset_adjoin ⟨⟨k.1, hk⟩, rfl⟩
    · rw [coneV_def, dite_eq_right hk, map_neg, map_sum]
      exact neg_mem (sum_mem fun j _ ↦ Algebra.subset_adjoin ⟨j, rfl⟩)
  rw [coneS_def, ← AlgHom.comp_apply,
    show φ.comp (aeval (coneV K m)) = aeval (fun k ↦ φ (coneV K m k)) from
      algHom_ext fun _ ↦ by simp,
    MvPolynomial.aeval_def]
  exact MvPolynomial.eval₂_mem (fun _ _ ↦ algebraMap_mem S _) hV

private theorem mem_adjoin_of_sum_zero {K F : Type u} [Field K] [Field F] [Algebra K F]
    {m : ℕ} (hm1 : 1 ≤ m) {v : Fin m → F} (hv : ∑ i, v i = 0) (i : Fin m) :
    v i ∈ IntermediateField.adjoin K (Set.range fun j : Fin (m - 1) ↦ v ⟨j.1, by omega⟩) := by
  by_cases hi : i.1 < m - 1; · exact IntermediateField.subset_adjoin K _ ⟨⟨i.1, hi⟩, rfl⟩
  rw [← (finCongr (by omega) : Fin (m - 1 + 1) ≃ Fin m).sum_comp, Fin.sum_univ_castSucc,
    show finCongr (by omega : m - 1 + 1 = m) (Fin.last (m - 1)) = ⟨m - 1, by omega⟩ from
      Fin.ext (by simp)] at hv
  rw [show i = ⟨m - 1, by omega⟩ from Fin.ext (show i.1 = m - 1 by have := i.2; omega),
    eq_neg_of_add_eq_zero_right hv]
  exact neg_mem (sum_mem fun j _ ↦ IntermediateField.subset_adjoin K _ ⟨j, rfl⟩)

private theorem isAlgebraic_of_eq_top {E F : Type u} [Field E] [Field F] [Algebra E F]
    {M : IntermediateField E F} (hM : M = ⊤) : Algebra.IsAlgebraic M F :=
  ⟨fun y ↦ isAlgebraic_algebraMap (⟨y, hM.symm ▸ trivial⟩ : M)⟩

private theorem trdeg_le_of_isAlgebraic_adjoin {K F : Type u} [Field K] [Field F] [Algebra K F]
    {S : Finset F} (hAlg : Algebra.IsAlgebraic (IntermediateField.adjoin K (S : Set F)) F)
    {n : ℕ} (hn : S.card ≤ n) : Algebra.trdeg K F ≤ (n : Cardinal.{u}) := by
  have _ : Algebra.IsAlgebraic (Algebra.adjoin K (S : Set F)) F :=
    IntermediateField.isAlgebraic_adjoin_iff_top.mp hAlg
  exact (Algebra.IsAlgebraic.trdeg_le_cardinalMk K (S : Set F)).trans <| by
    rw [Finset.coe_sort_coe, Cardinal.mk_coe_finset]; exact_mod_cast hn

private theorem isAlgebraic_of_quad {E F : Type u} [Field E] [Field F] [Algebra E F]
    {a b c x : F} (ha : a ≠ 0) (haE : a ∈ Set.range (algebraMap E F))
    (hbE : b ∈ Set.range (algebraMap E F)) (hcE : c ∈ Set.range (algebraMap E F))
    (hx : a * x ^ 2 + b * x + c = 0) : IsAlgebraic E x := by
  rcases haE with ⟨a', rfl⟩; rcases hbE with ⟨b', rfl⟩; rcases hcE with ⟨c', rfl⟩
  let P : Polynomial E :=
    Polynomial.C a' * Polynomial.X ^ 2 + Polynomial.C b' * Polynomial.X + Polynomial.C c'
  refine ⟨P, fun h0 ↦ ha ?_, by simp [P, hx]⟩
  have ha0 : a' = 0 := (show P.coeff 2 = a' by simp [P, Polynomial.coeff_X_pow]).symm.trans
    (by rw [h0, Polynomial.coeff_zero])
  rw [ha0, map_zero]

private theorem exists_subset_card_lt_of_isAlgebraic_range {K E F : Type u} [Field K] [Field E]
    [Algebra K E] [Field F] [Algebra K F] (φ : E →ₐ[K] F) {n : ℕ} (x : Fin n → E)
    (hx_inj : Function.Injective x) (htop : IntermediateField.adjoin K (Set.range x) = ⊤)
    (hnot : ¬ AlgebraicIndependent K (φ ∘ x)) :
    ∃ S : Finset F, S.card < n ∧
      ∀ j : Fin n, IsAlgebraic (IntermediateField.adjoin K (S : Set F)) (φ (x j)) := by
  classical
  have _ : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range x)) E :=
    IntermediateField.isAlgebraic_adjoin_iff_top.mp (isAlgebraic_of_eq_top htop)
  obtain ⟨t, htx, ht_basis⟩ := exists_isTranscendenceBasis_subset (R := K) (A := E) (Set.range x)
  have ht_ne : t ≠ Set.range x := fun ht_eq ↦ hnot <|
    (AlgHom.algebraicIndependent_iff φ φ.injective).mpr <| ht_basis.1.comp
      (fun j ↦ ⟨x j, ht_eq.symm ▸ ⟨j, rfl⟩⟩) fun _ _ h ↦ hx_inj (congrArg Subtype.val h)
  have ht_fin : t.Finite := (Set.finite_range x).subset htx
  have hcard_lt : ht_fin.toFinset.card < n := by
    refine (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨fun y hy ↦ (Set.finite_range x).mem_toFinset.mpr (htx (ht_fin.mem_toFinset.mp hy)),
       fun heq ↦ ht_ne <| Set.ext fun y ↦ by
         simpa [Set.Finite.mem_toFinset] using Finset.ext_iff.mp heq y⟩)).trans_le ?_
    exact (Finset.card_le_card fun y hy ↦ by
      obtain ⟨j, rfl⟩ := (Set.finite_range x).mem_toFinset.mp hy
      exact Finset.mem_image_of_mem _ (Finset.mem_univ j)).trans
      (Finset.card_image_le.trans (Finset.card_fin n).le)
  let S : Finset F := ht_fin.toFinset.image φ
  refine ⟨S, Finset.card_image_le.trans_lt hcard_lt, fun j ↦ ?_⟩
  let T₀ := IntermediateField.adjoin K (Set.range ((↑) : t → E))
  let E_sub := IntermediateField.adjoin K (S : Set F)
  have hmap_le : T₀.map φ ≤ E_sub := by
    rw [IntermediateField.adjoin_map, IntermediateField.adjoin_le_iff]
    rintro _ ⟨_, ⟨⟨w, rfl⟩, rfl⟩⟩
    exact IntermediateField.subset_adjoin K _ (Finset.mem_coe.mpr
      (Finset.mem_image_of_mem _ (ht_fin.mem_toFinset.mpr w.2)))
  let f : T₀ →+* E_sub :=
    ((IntermediateField.inclusion hmap_le).comp (T₀.equivMap φ).toAlgHom).toRingHom
  exact (ht_basis.isAlgebraic_field.1 (x j)).ringHom_of_comp_eq f φ.toRingHom
    ((IntermediateField.inclusion hmap_le).injective.comp (T₀.equivMap φ).injective) rfl

private theorem trdeg_le_of_not_algIndep {K F : Type u} [Field K] [Field F] [Algebra K F]
    {n : ℕ} (v : Fin n → F) (hnot : ¬ AlgebraicIndependent K v) :
    ∃ S : Finset F, S.card < n ∧
      ∀ j : Fin n, IsAlgebraic (IntermediateField.adjoin K (S : Set F)) (v j) := by
  classical
  by_cases hv_inj : Function.Injective v
  · let E_V := IntermediateField.adjoin K (Set.range v)
    let x : Fin n → E_V := fun j ↦ ⟨v j, IntermediateField.subset_adjoin K _ ⟨j, rfl⟩⟩
    have htop : IntermediateField.adjoin K (Set.range x) = ⊤ := eq_top_iff.mpr fun z _ ↦ by
      have hle : E_V ≤ (IntermediateField.adjoin K (Set.range x)).map E_V.val :=
        IntermediateField.adjoin_le_iff.mpr (Set.range_subset_iff.mpr fun j ↦
          ⟨x j, IntermediateField.subset_adjoin K _ ⟨j, rfl⟩, rfl⟩)
      obtain ⟨w, hw, hwz⟩ := hle z.2; exact Subtype.ext hwz.symm ▸ hw
    exact exists_subset_card_lt_of_isAlgebraic_range E_V.val x
      (fun _ _ h ↦ hv_inj (congrArg Subtype.val h)) htop hnot
  · let S : Finset F := Finset.univ.image v
    have hcard_lt : S.card < n := lt_of_le_of_ne (Finset.card_image_le.trans (by simp))
      fun heq ↦ hv_inj fun a b hab ↦ (Finset.card_image_iff.mp
        (by simpa [S] using heq)) (Finset.mem_univ a) (Finset.mem_univ b) hab
    exact ⟨S, hcard_lt, fun j ↦ isAlgebraic_algebraMap (⟨v j, IntermediateField.subset_adjoin K _
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ j)))⟩ :
        IntermediateField.adjoin K (S : Set F))⟩

private theorem exists_nonisotropic_of_nondegenerate {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] [Nontrivial V] {B : LinearMap.BilinForm K V}
    (hB : B.Nondegenerate) (hSymm : B.IsSymm) : ∃ w : V, B w w ≠ 0 := by
  by_contra h0; push Not at h0; obtain ⟨u, hu⟩ := exists_ne (0 : V)
  refine hu (hB.1 u fun w ↦ ?_)
  have hpol : B (u + w) (u + w) = B u u + 2 * B u w + B w w := by
    simp only [map_add, LinearMap.add_apply, hSymm.eq w u]; ring
  rw [h0 (u + w), h0 u, h0 w, zero_add, add_zero] at hpol
  exact (mul_eq_zero.mp hpol.symm).resolve_left (by norm_num)

private theorem trdeg_le_of_vSupport_le_two {K F : Type u} [Field K] [Field F]
    [CharZero F] [Algebra K F] [DecidableEq F] {m : ℕ} (hm4 : 4 ≤ m) (v t : Fin m → F)
    (hv_sum : ∑ i, v i = 0) (ht_sum : ∑ i, t i = 0) (ht_quad : ∑ i, t i * v i = 0)
    (hgen : IntermediateField.adjoin K (Set.range (fun j : Fin (m - 1) ↦ v ⟨j.1, by omega⟩) ∪
        Set.range (fun j : Fin (m - 1) ↦ t ⟨j.1, by omega⟩)) = ⊤)
    (hcard : (Finset.univ.filter fun i : Fin m ↦ v i ≠ 0).card ≤ 2) :
    Algebra.trdeg K F ≤ ((2 * m - 5 : ℕ) : Cardinal.{u}) := by
  let S₀ := Finset.univ.filter fun i : Fin m ↦ v i ≠ 0
  have hv_all : ∀ i, i ∉ S₀ → v i = 0 := fun i hi ↦ by simpa [S₀] using hi
  by_cases h0 : S₀.card = 0
  · have hv0 : ∀ i, v i = 0 := fun i ↦ hv_all i (Finset.card_eq_zero.mp h0 ▸ Finset.notMem_empty i)
    let T_init := Finset.univ.image fun j : Fin (m - 1) ↦ t ⟨j.1, by omega⟩
    have hE : IntermediateField.adjoin K (T_init : Set F) = ⊤ := by
      rw [eq_top_iff, ← hgen, IntermediateField.adjoin_le_iff]
      rintro x (⟨j, rfl⟩ | ⟨j, rfl⟩) <;> dsimp only
      · rw [hv0]; exact zero_mem _
      · exact IntermediateField.subset_adjoin K _ (Finset.mem_coe.mpr
          (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
    exact trdeg_le_of_isAlgebraic_adjoin (isAlgebraic_of_eq_top hE)
      ((Finset.card_image_le.trans (by simp)).trans (by omega : m - 1 ≤ 2 * m - 5))
  · have hne1 : S₀.card ≠ 1 := fun h1 ↦ by
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
      have ha' : a ∈ S₀ := ha ▸ Finset.mem_singleton_self a; dsimp only [S₀] at ha'
      rw [sum_eq_single_univ a v fun i hi ↦ hv_all i (by simp [ha, hi])] at hv_sum
      exact (Finset.mem_filter.mp ha').2 hv_sum
    obtain ⟨a, b, hab, hS₀⟩ := Finset.card_eq_two.mp
      (Nat.le_antisymm hcard (Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨h0, hne1⟩))
    have hv_supp : ∀ i, i ∈ S₀ ↔ i = a ∨ i = b := fun i ↦ by dsimp only [S₀]; rw [hS₀]; simp
    have hva : v a ≠ 0 := (Finset.mem_filter.mp ((hv_supp a).mpr (Or.inl rfl))).2
    have hvb : v b = -v a := eq_neg_of_add_eq_zero_right <| by
      rwa [sum_eq_pair a b hab v fun i ha' hb' ↦
        hv_all i (fun hi ↦ ((hv_supp i).mp hi).elim ha' hb')] at hv_sum
    have hta_tb : t a = t b := by
      rw [sum_eq_pair a b hab (fun i ↦ t i * v i) fun i ha' hb' ↦ by
          rw [hv_all i (fun hi ↦ ((hv_supp i).mp hi).elim ha' hb'), mul_zero], hvb] at ht_quad
      exact sub_eq_zero.mp ((mul_eq_zero.mp (show (t a - t b) * v a = 0 by
        linear_combination ht_quad)).resolve_right hva)
    let rem := (Finset.univ.erase a).erase b
    have hrem_card : rem.card = m - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
        Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_fin]; omega
    let S_gen : Finset F := insert (v a) (rem.image t)
    let E := IntermediateField.adjoin K (S_gen : Set F)
    have ht_rem : ∀ i ∈ rem, t i ∈ E := fun i hi ↦ IntermediateField.subset_adjoin K _
      (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_image_of_mem t hi)))
    have htaE : t a ∈ E := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
        ← hta_tb] at ht_sum
      rw [show t a = (-∑ r ∈ rem, t r) / 2 from
        eq_div_of_mul_eq (by norm_num) (by linear_combination ht_sum)]
      exact div_mem (neg_mem (sum_mem ht_rem)) (by norm_num)
    have hE_top : E = ⊤ := by
      rw [eq_top_iff, ← hgen, IntermediateField.adjoin_le_iff]
      rintro x (⟨j, rfl⟩ | ⟨j, rfl⟩) <;> dsimp only
      · by_cases hi : ⟨j.1, by omega⟩ ∈ S₀
        · have hvaE : v a ∈ E := IntermediateField.subset_adjoin K _
            (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
          rcases (hv_supp _).mp hi with h | h; · rw [h]; exact hvaE
          rw [h, hvb]; exact neg_mem hvaE
        · rw [hv_all _ hi]; exact zero_mem E
      · by_cases ha' : (⟨j.1, by omega⟩ : Fin m) = a; · rw [ha']; exact htaE
        by_cases hb' : (⟨j.1, by omega⟩ : Fin m) = b; · rw [hb', ← hta_tb]; exact htaE
        exact ht_rem _ (Finset.mem_erase.mpr ⟨hb', Finset.mem_erase.mpr ⟨ha', Finset.mem_univ _⟩⟩)
    exact trdeg_le_of_isAlgebraic_adjoin (isAlgebraic_of_eq_top hE_top)
      ((Finset.card_insert_le _ _).trans <|
        (Nat.add_le_add_right Finset.card_image_le 1).trans (by omega))

private theorem solve_two_of_sum_quad {K F : Type u} [Field K] [Field F] [Algebra K F]
    {m : ℕ} (M : IntermediateField K F) (v t' : Fin m → F) (a b : Fin m)
    (hab : a ≠ b) (hvab : v a ≠ v b) (ht'_sum : ∑ i, t' i = 0) (ht'_quad : ∑ i, t' i * v i = 0)
    (hvi : ∀ i, v i ∈ M) (hrem : ∀ i, i ≠ a → i ≠ b → t' i ∈ M) : ∀ i, t' i ∈ M := by
  let R := (Finset.univ.erase a).erase b
  have hmem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  have hA : t' a + t' b = -∑ r ∈ R, t' r := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← Finset.add_sum_erase _ _ hmem] at ht'_sum
    linear_combination ht'_sum
  have hB : t' a * v a + t' b * v b = -∑ r ∈ R, t' r * v r := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
      ← Finset.add_sum_erase _ _ hmem] at ht'_quad; linear_combination ht'_quad
  have hR : ∀ r ∈ R, t' r ∈ M := fun r hr ↦
    hrem r (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1 (Finset.mem_erase.mp hr).1
  have hAE : -∑ r ∈ R, t' r ∈ M := neg_mem (sum_mem hR)
  have hBE : -∑ r ∈ R, t' r * v r ∈ M := neg_mem (sum_mem fun r hr ↦ mul_mem (hR r hr) (hvi r))
  have hta : t' a ∈ M := by
    rw [show t' a = ((-∑ r ∈ R, t' r * v r) - (-∑ r ∈ R, t' r) * v b) / (v a - v b) from
      eq_div_of_mul_eq (sub_ne_zero.mpr hvab) (by linear_combination hB - v b * hA)]
    exact div_mem (sub_mem hBE (mul_mem hAE (hvi b))) (sub_mem (hvi a) (hvi b))
  have htb : t' b ∈ M := by
    rw [show t' b = (-∑ r ∈ R, t' r) - t' a from by linear_combination hA]; exact sub_mem hAE hta
  exact fun i ↦ if ha' : i = a then ha' ▸ hta else if hb' : i = b then hb' ▸ htb else hrem i ha' hb'

private def triVec {R : Type*} [Ring R] {m : ℕ} (a b c : Fin m) (v : Fin m → R) (i : Fin m) : R :=
  if i = a then v b - v c else if i = b then v c - v a else if i = c then v a - v b else 0

private theorem sum_triVec {R : Type*} [Ring R] {m : ℕ} {a b c : Fin m}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (v : Fin m → R) : ∑ i, triVec a b c v i = 0 := by
  rw [sum_eq_triple a b c hab hac hbc _ fun r hr1 hr2 hr3 ↦ by simp [triVec, hr1, hr2, hr3]]
  simp [triVec, hab.symm, hac.symm, hbc.symm]

private theorem sum_triVec_mul {R : Type*} [CommRing R] {m : ℕ} {a b c : Fin m}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (v : Fin m → R) :
    ∑ i, triVec a b c v i * v i = 0 := by
  rw [sum_eq_triple a b c hab hac hbc _ fun r hr1 hr2 hr3 ↦ by simp [triVec, hr1, hr2, hr3]]
  simp [triVec, hab.symm, hac.symm, hbc.symm]; ring

private def fourIdx {m : ℕ} (hm4 : 4 ≤ m) : Finset (Fin m) :=
  {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨m - 1, by omega⟩}

private theorem mem_sdiff_fourIdx {m : ℕ} (hm4 : 4 ≤ m) {r : Fin m}
    (h0 : r ≠ ⟨0, by omega⟩) (h1 : r ≠ ⟨1, by omega⟩) (h2 : r ≠ ⟨2, by omega⟩)
    (hL : r ≠ ⟨m - 1, by omega⟩) : r ∈ Finset.univ \ fourIdx hm4 :=
  Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, by simp [fourIdx, h0, h1, h2, hL]⟩

private theorem card_image_add_sdiff_fourIdx {F : Type u} [DecidableEq F] {m : ℕ} (hm4 : 4 ≤ m)
    (f : Fin (m - 1) → F) :
    (((Finset.univ.image f).card + (Finset.univ \ fourIdx hm4).card : ℕ) : Cardinal.{u}) ≤
      ((2 * m - 5 : ℕ) : Cardinal.{u}) := by
  have hc : (fourIdx hm4).card = 4 := by
    rw [fourIdx, Finset.card_insert_of_notMem (by simp [Fin.ext_iff]; omega),
      Finset.card_insert_of_notMem (by simp [Fin.ext_iff]; omega),
      Finset.card_insert_of_notMem (by simp [Fin.ext_iff]; omega), Finset.card_singleton]
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hc]
  exact_mod_cast Nat.le_trans (Nat.add_le_add_right (Finset.card_image_le.trans (by simp)) _)
    (by omega : m - 1 + (m - 4) ≤ 2 * m - 5)

private theorem sum_sdiff_fourIdx {M : Type*} [AddCommMonoid M] {m : ℕ} (hm4 : 4 ≤ m)
    (f : Fin m → M) (h1 : f ⟨1, by omega⟩ = 0) :
    ∑ i, f i = f ⟨0, by omega⟩ + f ⟨2, by omega⟩ + f ⟨m - 1, by omega⟩ +
      ∑ r ∈ Finset.univ \ fourIdx hm4, f r := by
  rw [← Finset.sum_sdiff (Finset.subset_univ (fourIdx hm4)), fourIdx,
    Finset.sum_insert (by simp [Fin.ext_iff]; omega),
    Finset.sum_insert (by simp [Fin.ext_iff]; omega),
    Finset.sum_insert (by simp [Fin.ext_iff]; omega), Finset.sum_singleton, h1, zero_add]; abel

private theorem solve_three_of_sum_quad_sec {K F : Type u} [Field K] [Field F] [Algebra K F]
    {m : ℕ} (hm4 : 4 ≤ m) (M : IntermediateField K F) (v s t' : Fin m → F)
    (ht'_sum : ∑ i, t' i = 0) (ht'_quad : ∑ i, t' i * v i = 0) (ht'_sec : ∑ i, s i * t' i * v i = 0)
    (ht'1 : t' ⟨1, by omega⟩ = 0) (hv0L : v ⟨0, by omega⟩ ≠ v ⟨m - 1, by omega⟩)
    (hse₂ : s ⟨0, by omega⟩ * (v ⟨2, by omega⟩ - v ⟨m - 1, by omega⟩) * v ⟨0, by omega⟩ +
      s ⟨2, by omega⟩ * (v ⟨m - 1, by omega⟩ - v ⟨0, by omega⟩) * v ⟨2, by omega⟩ +
      s ⟨m - 1, by omega⟩ * (v ⟨0, by omega⟩ - v ⟨2, by omega⟩) * v ⟨m - 1, by omega⟩ ≠ 0)
    (hvi : ∀ i, v i ∈ M) (hsi : ∀ i, s i ∈ M)
    (hrem : ∀ r ∈ Finset.univ \ fourIdx hm4, t' r ∈ M) : ∀ i, t' i ∈ M := by
  let i₀ : Fin m := ⟨0, by omega⟩; let i₁ : Fin m := ⟨1, by omega⟩
  let i₂ : Fin m := ⟨2, by omega⟩; let iL : Fin m := ⟨m - 1, by omega⟩
  let R := Finset.univ \ fourIdx hm4
  let A := -∑ r ∈ R, t' r; let B := -∑ r ∈ R, t' r * v r; let C := -∑ r ∈ R, s r * t' r * v r
  have hAE : A ∈ M := neg_mem (sum_mem hrem)
  have hBE : B ∈ M := neg_mem (sum_mem fun r hr ↦ mul_mem (hrem r hr) (hvi r))
  have hCE : C ∈ M := neg_mem (sum_mem fun r hr ↦ mul_mem (mul_mem (hsi r) (hrem r hr)) (hvi r))
  have hA : t' i₀ + t' i₂ + t' iL = A := by
    rw [sum_sdiff_fourIdx hm4 t' ht'1] at ht'_sum; linear_combination ht'_sum
  have hB : t' i₀ * v i₀ + t' i₂ * v i₂ + t' iL * v iL = B := by
    rw [sum_sdiff_fourIdx hm4 (fun i ↦ t' i * v i) (by simp [ht'1])] at ht'_quad
    linear_combination ht'_quad
  have hC : s i₀ * t' i₀ * v i₀ + s i₂ * t' i₂ * v i₂ + s iL * t' iL * v iL = C := by
    rw [sum_sdiff_fourIdx hm4 (fun i ↦ s i * t' i * v i) (by simp [ht'1])] at ht'_sec
    linear_combination ht'_sec
  have ht'2 : t' i₂ ∈ M := by
    let den := s i₀ * (v i₂ - v iL) * v i₀ + s i₂ * (v iL - v i₀) * v i₂ +
      s iL * (v i₀ - v i₂) * v iL
    let num := (v i₀ - v iL) * C - s i₀ * v i₀ * (B - v iL * A) - s iL * v iL * (v i₀ * A - B)
    have hid : -den * t' i₂ = num := by
      have h0 : (v i₀ - v iL) * t' i₀ = B - v iL * A - (v i₂ - v iL) * t' i₂ := by
        linear_combination hB - v iL * hA
      have hL : (v i₀ - v iL) * t' iL = v i₀ * A - B + (v i₂ - v i₀) * t' i₂ := by
        linear_combination v i₀ * hA - hB
      linear_combination (v i₀ - v iL) * hC - s i₀ * v i₀ * h0 - s iL * v iL * hL
    rw [show t' i₂ = (-num) / den from eq_div_of_mul_eq hse₂ (by linear_combination -hid)]
    exact div_mem (neg_mem (sub_mem (sub_mem (mul_mem (sub_mem (hvi i₀) (hvi iL)) hCE)
      (mul_mem (mul_mem (hsi i₀) (hvi i₀)) (sub_mem hBE (mul_mem (hvi iL) hAE))))
      (mul_mem (mul_mem (hsi iL) (hvi iL)) (sub_mem (mul_mem (hvi i₀) hAE) hBE))))
      (add_mem (add_mem (mul_mem (mul_mem (hsi i₀) (sub_mem (hvi i₂) (hvi iL))) (hvi i₀))
        (mul_mem (mul_mem (hsi i₂) (sub_mem (hvi iL) (hvi i₀))) (hvi i₂)))
        (mul_mem (mul_mem (hsi iL) (sub_mem (hvi i₀) (hvi i₂))) (hvi iL)))
  refine solve_two_of_sum_quad M v t' i₀ iL (by simp [i₀, iL, Fin.ext_iff]; omega)
    hv0L ht'_sum ht'_quad hvi fun i hi0 hiL ↦ ?_
  by_cases hi1 : i = i₁; · exact hi1 ▸ ht'1 ▸ zero_mem M
  by_cases hi2 : i = i₂; · exact hi2 ▸ ht'2
  exact hrem i (mem_sdiff_fourIdx hm4 hi0 hi1 hi2 hiL)

private theorem trdeg_le_of_quad_elim {K F : Type u} [Field K] [Field F] [Algebra K F]
    {m : ℕ} (hm1 : 1 ≤ m) (v s t w : Fin m → F) (S_V : Finset F) (S_rem : Finset (Fin m))
    (i₀ : Fin m) (hw_sq : ∑ i, w i ^ 2 * v i ≠ 0) (hv_sum : ∑ i, v i = 0)
    (hcubic : 2 * ∑ i, s i * t i * v i + ∑ i, t i ^ 2 * v i = 0)
    (hs_mem : ∀ i,
      s i ∈ IntermediateField.adjoin K (Set.range fun j : Fin (m - 1) ↦ v ⟨j.1, by omega⟩))
    (hw_mem : ∀ i,
      w i ∈ IntermediateField.adjoin K (Set.range fun j : Fin (m - 1) ↦ v ⟨j.1, by omega⟩))
    (hV_alg : ∀ j : Fin (m - 1),
      IsAlgebraic (IntermediateField.adjoin K (S_V : Set F)) (v ⟨j.1, by omega⟩))
    (hgen : IntermediateField.adjoin K (Set.range (fun j : Fin (m - 1) ↦ v ⟨j.1, by omega⟩) ∪
        Set.range (fun j : Fin (m - 1) ↦ t ⟨j.1, by omega⟩)) = ⊤)
    (ht'_solve : ∀ (M : IntermediateField K F), (∀ j : Fin (m - 1), v ⟨j.1, by omega⟩ ∈ M) →
      (∀ r ∈ S_rem, t r - (t i₀ / w i₀) * w r ∈ M) → ∀ i, t i - (t i₀ / w i₀) * w i ∈ M) :
    Algebra.trdeg K F ≤ ((S_V.card + S_rem.card : ℕ) : Cardinal.{u}) := by
  classical
  let v_init : Fin (m - 1) → F := fun j ↦ v ⟨j.1, by omega⟩
  let μ : F := t i₀ / w i₀; let t' : Fin m → F := fun i ↦ t i - μ * w i
  let S_T := S_rem.image t'; let E := IntermediateField.adjoin K ((S_V ∪ S_T : Finset F) : Set F)
  let E' := IntermediateField.adjoin E (Set.range v_init)
  have hL_le : IntermediateField.adjoin K (S_V : Set F) ≤ E := IntermediateField.adjoin_le_iff.mpr
    fun _ hx ↦ IntermediateField.subset_adjoin K _ (Finset.mem_coe.mpr (Finset.mem_union_left _ hx))
  have _ : Algebra.IsAlgebraic E E' := IntermediateField.isAlgebraic_adjoin fun z ⟨j, hz⟩ ↦ by
    obtain ⟨P, hP0, hPx⟩ := hV_alg j
    let f : IntermediateField.adjoin K (S_V : Set F) →+* E :=
      (IntermediateField.inclusion hL_le).toRingHom
    refine IsAlgebraic.isIntegral ⟨P.map f, fun h ↦ hP0 (Polynomial.map_injective f
      (IntermediateField.inclusion hL_le).injective (by rw [h, Polynomial.map_zero])), ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, ← hz]; exact hPx
  have hEV_le : IntermediateField.adjoin K (Set.range v_init) ≤ E'.restrictScalars K :=
    IntermediateField.adjoin_le_iff.mpr (Set.range_subset_iff.mpr fun j ↦
      IntermediateField.subset_adjoin E _ ⟨j, rfl⟩)
  have hviE : ∀ i, v i ∈ E' := fun i ↦ hEV_le (mem_adjoin_of_sum_zero hm1 hv_sum i)
  have hwiE : ∀ i, w i ∈ E' := fun i ↦ hEV_le (hw_mem i)
  have hsiE : ∀ i, s i ∈ E' := fun i ↦ hEV_le (hs_mem i)
  have ht'_mem : ∀ i, t' i ∈ E' := ht'_solve (E'.restrictScalars K)
    (fun j ↦ IntermediateField.subset_adjoin E _ ⟨j, rfl⟩)
    (fun r hr ↦ E'.algebraMap_mem ⟨t' r, IntermediateField.subset_adjoin K _
      (Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem t' hr)))⟩)
  let Q₂ := ∑ i, w i ^ 2 * v i; let L₁ := 2 * ∑ i, (s i + t' i) * w i * v i
  let C₀ := 2 * ∑ i, s i * t' i * v i + ∑ i, t' i ^ 2 * v i
  have hquad_eq : Q₂ * μ ^ 2 + L₁ * μ + C₀ = 0 := by
    have ht_eq : ∀ i, t i = μ * w i + t' i := fun i ↦ by simp [t']
    rw [show Q₂ * μ ^ 2 + L₁ * μ + C₀ = 2 * ∑ i, s i * t i * v i + ∑ i, t i ^ 2 * v i by
      simp only [Q₂, L₁, C₀, ht_eq, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring]; exact hcubic
  have hμ_alg : IsAlgebraic E' μ := isAlgebraic_of_quad hw_sq
    ⟨⟨Q₂, sum_mem fun i _ ↦ mul_mem (pow_mem (hwiE i) 2) (hviE i)⟩, rfl⟩
    ⟨⟨L₁, mul_mem (by norm_num) (sum_mem fun i _ ↦
      mul_mem (mul_mem (add_mem (hsiE i) (ht'_mem i)) (hwiE i)) (hviE i))⟩, rfl⟩
    ⟨⟨C₀, add_mem (mul_mem (by norm_num) (sum_mem fun i _ ↦
      mul_mem (mul_mem (hsiE i) (ht'_mem i)) (hviE i)))
      (sum_mem fun i _ ↦ mul_mem (pow_mem (ht'_mem i) 2) (hviE i))⟩, rfl⟩ hquad_eq
  let E'' := IntermediateField.adjoin E' ({μ} : Set F)
  have _ : Algebra.IsAlgebraic E' E'' :=
    IntermediateField.isAlgebraic_adjoin fun _ hz ↦ Set.mem_singleton_iff.mp hz ▸ hμ_alg.isIntegral
  have hE''_top : E'' = ⊤ := eq_top_iff.mpr fun y _ ↦ by
    have hle : IntermediateField.adjoin K
        (Set.range v_init ∪ Set.range (fun j : Fin (m - 1) ↦ t ⟨j.1, by omega⟩)) ≤
        (E''.restrictScalars E).restrictScalars K := by
      refine IntermediateField.adjoin_le_iff.mpr (Set.union_subset
        (fun _ ⟨j, hj⟩ ↦ hj ▸ E''.algebraMap_mem ⟨v_init j, hviE ⟨j.1, by omega⟩⟩) ?_)
      rintro _ ⟨j, rfl⟩; change t ⟨j.1, by omega⟩ ∈ E''
      rw [show t ⟨j.1, by omega⟩ = μ * w ⟨j.1, by omega⟩ + t' ⟨j.1, by omega⟩ by simp [t']]
      exact add_mem (mul_mem (IntermediateField.subset_adjoin E' _ (Set.mem_singleton μ))
        (E''.algebraMap_mem ⟨w ⟨j.1, by omega⟩, hwiE _⟩))
        (E''.algebraMap_mem ⟨t' ⟨j.1, by omega⟩, ht'_mem _⟩)
    exact hle (by rw [hgen]; trivial)
  have _ : Algebra.IsAlgebraic E'' F := isAlgebraic_of_eq_top hE''_top
  have _ : Algebra.IsAlgebraic E' F := Algebra.IsAlgebraic.trans E' E'' F
  exact trdeg_le_of_isAlgebraic_adjoin (Algebra.IsAlgebraic.trans E E' F)
    ((Finset.card_union_le S_V S_T).trans (Nat.add_le_add_left Finset.card_image_le S_V.card))

private theorem sum_filter_equiv {α M : Type*} [Fintype α] [AddCommMonoid M]
    (S₀ : Finset α) (g : α → M) (hg : ∀ i ∉ S₀, g i = 0) :
    ∑ i, g i = ∑ j : Fin S₀.card, g (S₀.equivFin.symm j).1 := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ S₀) fun i _ hi ↦ hg i hi,
    ← Finset.sum_coe_sort S₀ g, ← S₀.equivFin.symm.sum_comp]

private theorem trdeg_le_of_three_le_vSupport {K F : Type u} [Field K] [CharZero K] [Field F]
    [CharZero F] [Algebra K F] [DecidableEq F] {m : ℕ} (hm4 : 4 ≤ m) (v s t : Fin m → F)
    (hv_sum : ∑ i, v i = 0) (ht_sum : ∑ i, t i = 0) (ht_quad : ∑ i, t i * v i = 0)
    (hcubic : 2 * ∑ i, s i * t i * v i + ∑ i, t i ^ 2 * v i = 0)
    (hs_mem : ∀ i,
      s i ∈ IntermediateField.adjoin K (Set.range fun j : Fin (m - 1) ↦ v ⟨j.1, by omega⟩))
    (hgen : IntermediateField.adjoin K (Set.range (fun j : Fin (m - 1) ↦ v ⟨j.1, by omega⟩) ∪
        Set.range (fun j : Fin (m - 1) ↦ t ⟨j.1, by omega⟩)) = ⊤)
    (S_V : Finset F) (hV_alg : ∀ j : Fin (m - 1),
      IsAlgebraic (IntermediateField.adjoin K (S_V : Set F)) (v ⟨j.1, by omega⟩))
    (h3 : 3 ≤ (Finset.univ.filter fun i : Fin m ↦ v i ≠ 0).card) :
    Algebra.trdeg K F ≤ ((S_V.card + (m - 3) : ℕ) : Cardinal.{u}) := by
  let E_V := IntermediateField.adjoin K (Set.range fun j : Fin (m - 1) ↦ v ⟨j.1, by omega⟩)
  have hvE : ∀ i : Fin m, v i ∈ E_V := mem_adjoin_of_sum_zero (by omega) hv_sum
  let S₀ := Finset.univ.filter fun i : Fin m ↦ v i ≠ 0; let k₀ := S₀.card
  let e := S₀.equivFin.symm; let vS : Fin k₀ → E_V := fun j ↦ ⟨v (e j).1, hvE _⟩
  have hvS_ne : ∀ j, vS j ≠ 0 :=
    fun j h0 ↦ (Finset.mem_filter.mp (e j).2).2 (congrArg Subtype.val h0)
  have hvS_sum : ∑ j : Fin k₀, vS j = 0 := Subtype.ext <| by
    rw [IntermediateField.coe_sum, ZeroMemClass.coe_zero]
    exact (sum_filter_equiv S₀ v fun i hi ↦ by simpa [S₀] using hi).symm.trans hv_sum
  have hvS_nonzero : vS ≠ 0 := fun h0 ↦ hvS_ne ⟨0, by have : 3 ≤ k₀ := h3; omega⟩ (congrFun h0 _)
  have _ : Nontrivial (fiberSubspace vS) := Module.nontrivial_of_finrank_pos <| by
    rw [finrank_fiberSubspace_eq hvS_sum hvS_nonzero]; have : 3 ≤ k₀ := h3; omega
  obtain ⟨wS, hwS⟩ := exists_nonisotropic_of_nondegenerate
    (nondegenerate_fiberSubspaceBilinForm (by have : 3 ≤ k₀ := h3; omega) hvS_sum hvS_ne)
    ⟨fun _ _ ↦ by
      simp only [fiberSubspaceBilinForm_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by ring⟩
  let wE : Fin m → E_V := fun i ↦ if hi : i ∈ S₀ then wS.1 (S₀.equivFin ⟨i, hi⟩) else 0
  let w : Fin m → F := fun i ↦ (wE i).1
  have hwE_at : ∀ j : Fin k₀, wE (e j).1 = wS.1 j := fun j ↦ by
    dsimp only [wE]; rw [dite_eq_left (e j).2]; simp [e]
  have hw_sum : ∑ i, w i = 0 := by
    have hsub : ∑ i, wE i = ∑ j : Fin k₀, wS.1 j :=
      (sum_filter_equiv S₀ wE fun i hi ↦ by simp [wE, hi]).trans
        (Finset.sum_congr rfl fun j _ ↦ hwE_at j)
    simpa [IntermediateField.coe_sum, w] using
      congrArg Subtype.val (hsub.trans (mem_fiberSubspace_iff.mp wS.2).1)
  have hw_quad : ∑ i, w i * v i = 0 := by
    have hsub : ∑ i, wE i * ⟨v i, hvE i⟩ = ∑ j : Fin k₀, wS.1 j * vS j :=
      (sum_filter_equiv S₀ _ fun i hi ↦ by simp [wE, hi]).trans
        (Finset.sum_congr rfl fun j _ ↦ by rw [hwE_at j])
    simpa [IntermediateField.coe_sum, MulMemClass.coe_mul, w] using
      congrArg Subtype.val (hsub.trans (mem_fiberSubspace_iff.mp wS.2).2)
  have hw_sq : ∑ i, w i ^ 2 * v i ≠ 0 := fun h0 ↦ hwS <| Subtype.ext <| by
    have hsub : ∑ i, wE i ^ 2 * ⟨v i, hvE i⟩ = fiberSubspaceBilinForm vS wS wS := by
      rw [fiberSubspaceBilinForm_apply]
      exact (sum_filter_equiv S₀ _ fun i hi ↦ by simp [wE, hi]).trans
        (Finset.sum_congr rfl fun j _ ↦ by rw [hwE_at j]; change _ = vS j * _ * _; ring)
    rw [← hsub]; simpa [IntermediateField.coe_sum, MulMemClass.coe_mul, w] using h0
  obtain ⟨x, y, hxy⟩ := exists_ne_of_sum_zero_of_ne_zero hv_sum
    fun h0 ↦ hvS_ne ⟨0, by have : 3 ≤ k₀ := h3; omega⟩ (Subtype.ext (congrFun h0 _))
  have htriple : ∃ i₀ a b : Fin m, w i₀ ≠ 0 ∧ v a ≠ v b ∧ i₀ ≠ a ∧ i₀ ≠ b ∧ a ≠ b := by
    by_cases hwx : ∃ i₀, w i₀ ≠ 0 ∧ i₀ ≠ x ∧ i₀ ≠ y
    · obtain ⟨i₀, hi₀, hx', hy'⟩ := hwx
      exact ⟨i₀, x, y, hi₀, hxy, hx', hy', fun h ↦ hxy (congrArg v h)⟩
    · push Not at hwx
      have hw_ne : ∃ i₀, w i₀ ≠ 0 := by
        by_contra! h0; exact hw_sq (Finset.sum_eq_zero fun i _ ↦ by simp [h0 i])
      have hwx_ne : w x ≠ 0 := fun hx0 ↦ by
        obtain ⟨i₀, hi₀⟩ := hw_ne; by_cases h1 : i₀ = x; · exact hi₀ (h1 ▸ hx0)
        have hsum_xy : w x + w y = 0 := by
          rwa [sum_eq_pair x y (fun h ↦ hxy (congrArg v h)) w fun i hix hiy ↦
            by_contra fun hw0 ↦ hiy (hwx i hw0 hix)] at hw_sum
        rw [hx0, zero_add] at hsum_xy; exact hi₀ (hwx i₀ hi₀ h1 ▸ hsum_xy)
      have hwy_ne : w y ≠ 0 := fun hy0 ↦ hwx_ne <|
        (sum_eq_single_univ x w fun i hix ↦ by_contra fun hw0 ↦
          absurd hy0 (hwx i hw0 hix ▸ hw0)).symm.trans hw_sum
      have hrem_ne : ((S₀.erase x).erase y).Nonempty := by
        rw [← Finset.card_pos]
        have := Finset.pred_card_le_card_erase (s := S₀) (a := x)
        have := Finset.pred_card_le_card_erase (s := S₀.erase x) (a := y)
        have : 3 ≤ S₀.card := h3; omega
      obtain ⟨z, hz⟩ := hrem_ne; obtain ⟨hz_ne_y, hz_erase⟩ := Finset.mem_erase.mp hz
      obtain ⟨hz_ne_x, _⟩ := Finset.mem_erase.mp hz_erase
      by_cases hzx : v z = v x
      · exact ⟨x, z, y, hwx_ne, hzx.symm ▸ hxy, hz_ne_x.symm, fun h ↦ hxy (congrArg v h), hz_ne_y⟩
      · exact ⟨y, z, x, hwy_ne, fun h ↦ hzx h, hz_ne_y.symm,
          fun h ↦ hxy (congrArg v h.symm), hz_ne_x⟩
  obtain ⟨i₀, a, b, hwi₀, hvab, hi₀a, hi₀b, hab⟩ := htriple
  let S_rem := ((Finset.univ.erase i₀).erase a).erase b
  have hS_rem_card : S_rem.card = m - 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_erase.mpr
      ⟨hi₀b.symm, Finset.mem_univ b⟩⟩),
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hi₀a.symm, Finset.mem_univ a⟩),
      Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin]; omega
  rw [← hS_rem_card]
  refine trdeg_le_of_quad_elim (by omega) v s t w S_V S_rem i₀ hw_sq hv_sum hcubic hs_mem
    (fun i ↦ (wE i).2) hV_alg hgen fun M hvM hremM ↦ ?_
  let t' : Fin m → F := fun i ↦ t i - (t i₀ / w i₀) * w i
  exact solve_two_of_sum_quad M v t' a b hab hvab
    (by simp [t', Finset.sum_sub_distrib, ← Finset.mul_sum, ht_sum, hw_sum])
    (by simp [t', sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum, ht_quad, hw_quad])
    (fun i ↦ IntermediateField.adjoin_le_iff.mpr (Set.range_subset_iff.mpr fun j ↦ hvM j) (hvE i))
    fun i hia hib ↦ if hi₀ : i = i₀ then by
      rw [hi₀, show t' i₀ = 0 by simp [t', div_mul_cancel₀ _ hwi₀]]; exact zero_mem M
    else hremM i (Finset.mem_erase.mpr ⟨hib,
      Finset.mem_erase.mpr ⟨hia, Finset.mem_erase.mpr ⟨hi₀, Finset.mem_univ i⟩⟩⟩)

private theorem eval_ne_zero_of_algIndep {K F : Type u} [Field K] [Field F] [Algebra K F]
    {n : ℕ} {v : Fin n → F} (hind : AlgebraicIndependent K v) (p : Fin n → K)
    {P : MvPolynomial (Fin n) K} (hP : MvPolynomial.eval p P ≠ 0) : aeval v P ≠ 0 :=
  fun h0 ↦ hP (by
    rw [algebraicIndependent_iff_injective_aeval.mp hind (h0.trans (map_zero _).symm), map_zero])

private theorem trdeg_le_of_coneT1_zero {K F : Type u} [Field K] [CharZero K] [Field F]
    [Algebra K F] {m : ℕ} (hm4 : 4 ≤ m) (v s t : Fin m → F)
    (hv_eq : ∀ i, v i = aeval (fun j : Fin (m - 1) ↦ v ⟨j.1, by omega⟩) (baseV K m i))
    (hv_sum : ∑ i, v i = 0) (ht_sum : ∑ i, t i = 0) (ht_quad : ∑ i, t i * v i = 0)
    (hcubic : 2 * ∑ i, s i * t i * v i + ∑ i, t i ^ 2 * v i = 0) (ht1 : t ⟨1, by omega⟩ = 0)
    (hs_mem : ∀ i,
      s i ∈ IntermediateField.adjoin K (Set.range fun j : Fin (m - 1) ↦ v ⟨j.1, by omega⟩))
    (hgen : IntermediateField.adjoin K (Set.range (fun j : Fin (m - 1) ↦ v ⟨j.1, by omega⟩) ∪
        Set.range (fun j : Fin (m - 1) ↦ t ⟨j.1, by omega⟩)) = ⊤)
    (hind : AlgebraicIndependent K (fun j : Fin (m - 1) ↦ v ⟨j.1, by omega⟩)) :
    Algebra.trdeg K F ≤ ((2 * m - 5 : ℕ) : Cardinal.{u}) := by
  classical
  let v_init : Fin (m - 1) → F := fun j ↦ v ⟨j.1, by omega⟩
  let i₀ : Fin m := ⟨0, by omega⟩; let i₁ : Fin m := ⟨1, by omega⟩
  let i₂ : Fin m := ⟨2, by omega⟩; let iL : Fin m := ⟨m - 1, by omega⟩
  have h02 : i₀ ≠ i₂ := by simp [i₀, i₂, Fin.ext_iff]
  have h0L : i₀ ≠ iL := by simp [i₀, iL, Fin.ext_iff]; omega
  have h2L : i₂ ≠ iL := by simp [i₂, iL, Fin.ext_iff]; omega
  have hv_eq' : ∀ i, aeval v_init (baseV K m i) = v i := fun i ↦ (hv_eq i).symm
  obtain ⟨hpV0, -, hpV2, hpVL⟩ := eval_baseV_testPt3_pts K hm4
  let wP := triVec i₀ i₂ iL (baseV K m); let w : Fin m → F := fun i ↦ aeval v_init (wP i)
  have hw_tri : w = triVec i₀ i₂ iL v := funext fun i ↦ by
    dsimp only [w, wP, triVec]; split_ifs <;> simp only [map_sub, map_zero, hv_eq']
  have hw1 : w i₁ = 0 := by simp [hw_tri, triVec, i₁, i₀, i₂, iL, Fin.ext_iff]; omega
  have hv2L : v i₂ ≠ v iL := sub_ne_zero.mp <| by
    rw [hv_eq i₂, hv_eq iL, ← map_sub]
    exact eval_ne_zero_of_algIndep hind (testPt3 K m) (by rw [map_sub, hpV2, hpVL]; norm_num)
  have hwi₀ : w i₀ ≠ 0 := by simp only [hw_tri, triVec, ↓reduceIte]; exact sub_ne_zero.mpr hv2L
  have hw_sq : ∑ i, w i ^ 2 * v i ≠ 0 := by
    rw [show ∑ i, w i ^ 2 * v i = aeval v_init (∑ i, wP i ^ 2 * baseV K m i) from by
      rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, map_pow, hv_eq' i]]
    refine eval_ne_zero_of_algIndep hind (testPt3 K m) ?_
    rw [map_sum, sum_eq_triple i₀ i₂ iL h02 h0L h2L _ fun r hr0 hr2 hrL ↦ by
      simp [wP, triVec, hr0, hr2, hrL]]
    simp only [map_mul, map_pow, wP, triVec, h02.symm, h0L.symm, h2L.symm, ↓reduceIte]
    rw [map_sub, map_sub, map_sub, hpV0, hpV2, hpVL]; norm_num
  have hEv := mem_adjoin_of_sum_zero (K := K) (by omega) hv_sum
  refine (trdeg_le_of_quad_elim (by omega) v s t w (Finset.univ.image v_init)
    (Finset.univ \ fourIdx hm4) i₀ hw_sq hv_sum hcubic hs_mem
    (fun i ↦ aeval_mem_adjoin v_init (wP i))
    (fun j ↦ isAlgebraic_algebraMap (⟨v_init j, IntermediateField.subset_adjoin K _
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ j)))⟩ :
        IntermediateField.adjoin K ((Finset.univ.image v_init : Finset F) : Set F)))
    hgen fun M hvM hremM ↦ ?_).trans (card_image_add_sdiff_fourIdx hm4 v_init)
  let t' : Fin m → F := fun j ↦ t j - (t i₀ / w i₀) * w j
  have hw_sum : ∑ i, w i = 0 := hw_tri ▸ sum_triVec h02 h0L h2L v
  have hw_quad : ∑ i, w i * v i = 0 := hw_tri ▸ sum_triVec_mul h02 h0L h2L v
  exact solve_two_of_sum_quad M v t' i₂ iL h2L hv2L
    (by simp [t', Finset.sum_sub_distrib, ← Finset.mul_sum, ht_sum, hw_sum])
    (by simp [t', sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum, ht_quad, hw_quad])
    (fun i ↦ IntermediateField.adjoin_le_iff.mpr (Set.range_subset_iff.mpr fun j ↦ hvM j) (hEv i))
    fun j hj2 hjL ↦
      if hj0 : j = i₀ then by
        rw [hj0, show t' i₀ = 0 by simp [t', div_mul_cancel₀ _ hwi₀]]; exact zero_mem _
      else if hj1 : j = i₁ then by
        rw [hj1, show t' i₁ = 0 by simp [t', show t i₁ = 0 from ht1, hw1]]; exact zero_mem _
      else hremM j (mem_sdiff_fourIdx hm4 hj0 hj1 hj2 hjL)

private theorem trdeg_le_of_coneQT_zero {K F : Type u} [Field K] [CharZero K] [Field F]
    [CharZero F] [Algebra K F] {m : ℕ} (hm4 : 4 ≤ m) (v s t : Fin m → F)
    (hv_eq : ∀ i, v i = aeval (fun j : Fin (m - 1) ↦ v ⟨j.1, by omega⟩) (baseV K m i))
    (hs_eq : ∀ i, s i = aeval (fun j : Fin (m - 1) ↦ v ⟨j.1, by omega⟩) (baseS K m i))
    (hv_sum : ∑ i, v i = 0) (ht_sum : ∑ i, t i = 0) (ht_quad : ∑ i, t i * v i = 0)
    (hcubic : 2 * ∑ i, s i * t i * v i + ∑ i, t i ^ 2 * v i = 0) (hqt : ∑ i, t i ^ 2 * v i = 0)
    (hs_mem : ∀ i,
      s i ∈ IntermediateField.adjoin K (Set.range fun j : Fin (m - 1) ↦ v ⟨j.1, by omega⟩))
    (hgen : IntermediateField.adjoin K (Set.range (fun j : Fin (m - 1) ↦ v ⟨j.1, by omega⟩) ∪
        Set.range (fun j : Fin (m - 1) ↦ t ⟨j.1, by omega⟩)) = ⊤)
    (hind : AlgebraicIndependent K (fun j : Fin (m - 1) ↦ v ⟨j.1, by omega⟩)) :
    Algebra.trdeg K F ≤ ((2 * m - 5 : ℕ) : Cardinal.{u}) := by
  classical
  have hstv : ∑ i, s i * t i * v i = 0 := by
    rw [hqt, add_zero] at hcubic; exact (mul_eq_zero.mp hcubic).resolve_left (by norm_num)
  let v_init : Fin (m - 1) → F := fun j ↦ v ⟨j.1, by omega⟩
  let i₀ : Fin m := ⟨0, by omega⟩; let i₁ : Fin m := ⟨1, by omega⟩
  let i₂ : Fin m := ⟨2, by omega⟩; let iL : Fin m := ⟨m - 1, by omega⟩
  have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have h02 : i₀ ≠ i₂ := by simp [i₀, i₂, Fin.ext_iff]
  have h12 : i₁ ≠ i₂ := by simp [i₁, i₂, Fin.ext_iff]
  have h0L : i₀ ≠ iL := by simp [i₀, iL, Fin.ext_iff]; omega
  have h1L : i₁ ≠ iL := by simp [i₁, iL, Fin.ext_iff]; omega
  have h2L : i₂ ≠ iL := by simp [i₂, iL, Fin.ext_iff]; omega
  have hv_eq' : ∀ i, aeval v_init (baseV K m i) = v i := fun i ↦ (hv_eq i).symm
  have hs_eq' : ∀ i, aeval v_init (baseS K m i) = s i := fun i ↦ (hs_eq i).symm
  let e₁P := triVec i₀ i₁ iL (baseV K m); let e₂P := triVec i₀ i₂ iL (baseV K m)
  let b₁P := ∑ i, baseS K m i * e₁P i * baseV K m i
  let b₂P := ∑ i, baseS K m i * e₂P i * baseV K m i
  let wP : Fin m → MvPolynomial (Fin (m - 1)) K := fun i ↦ b₁P * e₂P i - b₂P * e₁P i
  let e₁ := triVec i₀ i₁ iL v; let e₂ := triVec i₀ i₂ iL v
  let b₁ := aeval v_init b₁P; let b₂ := aeval v_init b₂P
  let w : Fin m → F := fun i ↦ aeval v_init (wP i)
  have he₁_eq : ∀ i, aeval v_init (e₁P i) = e₁ i := fun i ↦ by
    dsimp only [e₁P, e₁, triVec]; split_ifs <;> simp only [map_sub, map_zero, hv_eq']
  have he₂_eq : ∀ i, aeval v_init (e₂P i) = e₂ i := fun i ↦ by
    dsimp only [e₂P, e₂, triVec]; split_ifs <;> simp only [map_sub, map_zero, hv_eq']
  have hb₁_sum : b₁ = ∑ i, s i * e₁ i * v i := by
    simp only [b₁, b₁P, map_sum, map_mul, hs_eq', he₁_eq, hv_eq']
  have hb₂_sum : b₂ = ∑ i, s i * e₂ i * v i := by
    simp only [b₂, b₂P, map_sum, map_mul, hs_eq', he₂_eq, hv_eq']
  have hw_eq : ∀ i, w i = b₁ * e₂ i - b₂ * e₁ i := fun i ↦ by
    simp only [w, wP, map_sub, map_mul, he₁_eq, he₂_eq, b₁, b₂]
  have hw_sum : ∑ i, w i = 0 := by
    simp only [hw_eq, Finset.sum_sub_distrib, ← Finset.mul_sum, e₁, e₂,
      sum_triVec h01 h0L h1L v, sum_triVec h02 h0L h2L v, mul_zero, sub_zero]
  have hw_quad : ∑ i, w i * v i = 0 := by
    simp only [hw_eq, sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum, e₁, e₂,
      sum_triVec_mul h01 h0L h1L v, sum_triVec_mul h02 h0L h2L v, mul_zero, sub_zero]
  have hsw_zero : ∑ i, s i * w i * v i = 0 := by
    simp only [hw_eq, mul_sub, sub_mul, Finset.sum_sub_distrib]
    rw [show ∑ i, s i * (b₁ * e₂ i) * v i = b₁ * b₂ by
        rw [hb₂_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      show ∑ i, s i * (b₂ * e₁ i) * v i = b₂ * b₁ by
        rw [hb₁_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]; ring
  let p₂ := testPt3 K m; obtain ⟨hpV0, hpV1, hpV2, hpVL⟩ := eval_baseV_testPt3_pts K hm4
  change MvPolynomial.eval p₂ (baseV K m i₀) = 1 at hpV0
  change MvPolynomial.eval p₂ (baseV K m i₁) = 1 at hpV1
  change MvPolynomial.eval p₂ (baseV K m i₂) = 1 at hpV2
  change MvPolynomial.eval p₂ (baseV K m iL) = -3 at hpVL
  have hp₂S10 : MvPolynomial.eval p₂ (baseS K m i₁) - MvPolynomial.eval p₂ (baseS K m i₀) = 2 := by
    rw [baseS_def, baseS_def]
    have h := eval_aeval_sectionLinearPoly_succ_sub (baseV K m) p₂ (k := 0) (by omega)
    rw [show (⟨0, by omega⟩ : Fin m) = i₀ from rfl, show (⟨1, by omega⟩ : Fin m) = i₁ from rfl,
      hpV0, hpV1] at h; norm_num at h; exact h
  have hp₂S21 : MvPolynomial.eval p₂ (baseS K m i₂) - MvPolynomial.eval p₂ (baseS K m i₁) = 2 := by
    rw [baseS_def, baseS_def]
    have h := eval_aeval_sectionLinearPoly_succ_sub (baseV K m) p₂ (k := 1) (by omega)
    rw [show (⟨1, by omega⟩ : Fin m) = i₁ from rfl, show (⟨2, by omega⟩ : Fin m) = i₂ from rfl,
      hpV1, hpV2] at h; norm_num at h; exact h
  have hp₂e₁ : ∀ i, MvPolynomial.eval p₂ (e₁P i) =
      if i = i₀ then (4 : K) else if i = i₁ then -4 else 0 := fun i ↦ by
    dsimp only [e₁P, triVec]; split_ifs <;>
      simp only [map_sub, map_zero, hpV0, hpV1, hpVL] <;> norm_num
  have hp₂e₂ : ∀ i, MvPolynomial.eval p₂ (e₂P i) =
      if i = i₀ then (4 : K) else if i = i₂ then -4 else 0 := fun i ↦ by
    dsimp only [e₂P, triVec]; split_ifs <;>
      simp only [map_sub, map_zero, hpV0, hpV2, hpVL] <;> norm_num
  have hp₂b₁ : MvPolynomial.eval p₂ b₁P = -8 := by
    rw [map_sum, sum_eq_triple i₀ i₁ iL h01 h0L h1L _ fun r hr0 hr1 _ ↦ by simp [hp₂e₁, hr0, hr1]]
    simp only [map_mul, hp₂e₁, h01.symm, h0L.symm, h1L.symm, ↓reduceIte, hpV0, hpV1, hpVL]
    linear_combination -4 * hp₂S10
  have hp₂b₂ : MvPolynomial.eval p₂ b₂P = -16 := by
    rw [map_sum, sum_eq_triple i₀ i₂ iL h02 h0L h2L _ fun r hr0 hr2 _ ↦ by simp [hp₂e₂, hr0, hr2]]
    simp only [map_mul, hp₂e₂, h02.symm, h0L.symm, h2L.symm, ↓reduceIte, hpV0, hpV2, hpVL]
    linear_combination -4 * (hp₂S10 + hp₂S21)
  have hp₂w : ∀ i, MvPolynomial.eval p₂ (wP i) =
      if i = i₀ then (32 : K) else if i = i₁ then -64 else if i = i₂ then 32 else 0 := fun i ↦ by
    simp only [wP, map_sub, map_mul, hp₂b₁, hp₂b₂, hp₂e₁, hp₂e₂]
    by_cases h0' : i = i₀; · simp [h0']; norm_num
    by_cases h1' : i = i₁; · simp [h1', h01.symm, h12]; norm_num
    by_cases h2' : i = i₂; · simp [h2', h02.symm, h12.symm]; norm_num
    simp [h0', h1', h2']
  have hv0L : v i₀ ≠ v iL := sub_ne_zero.mp <| by
    rw [hv_eq i₀, hv_eq iL, ← map_sub]
    exact eval_ne_zero_of_algIndep hind p₂ (by rw [map_sub, hpV0, hpVL]; norm_num)
  have hb₂_ne : b₂ ≠ 0 := eval_ne_zero_of_algIndep hind p₂ (by rw [hp₂b₂]; norm_num)
  have hwi₁ : w i₁ ≠ 0 := eval_ne_zero_of_algIndep hind p₂ (by simp [hp₂w, h01.symm])
  have hw_sq : ∑ i, w i ^ 2 * v i ≠ 0 := by
    rw [show ∑ i, w i ^ 2 * v i = aeval v_init (∑ i, wP i ^ 2 * baseV K m i) from by
      rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, map_pow, hv_eq' i]]
    refine eval_ne_zero_of_algIndep hind p₂ ?_
    rw [map_sum, sum_eq_triple i₀ i₁ i₂ h01 h02 h12 _ fun r hr0 hr1 hr2 ↦ by
      simp [hp₂w, hr0, hr1, hr2]]
    simp only [map_mul, map_pow, hp₂w, h01.symm, h02.symm, h12.symm, ↓reduceIte, hpV0, hpV1, hpV2]
    norm_num
  have hEv := mem_adjoin_of_sum_zero (K := K) (by omega) hv_sum
  refine (trdeg_le_of_quad_elim (by omega) v s t w (Finset.univ.image v_init)
    (Finset.univ \ fourIdx hm4) i₁ hw_sq hv_sum hcubic hs_mem
    (fun i ↦ aeval_mem_adjoin v_init (wP i))
    (fun j ↦ isAlgebraic_algebraMap (⟨v_init j, IntermediateField.subset_adjoin K _
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ j)))⟩ :
        IntermediateField.adjoin K ((Finset.univ.image v_init : Finset F) : Set F)))
    hgen fun M hvM hremM ↦ ?_).trans (card_image_add_sdiff_fourIdx hm4 v_init)
  let t' : Fin m → F := fun j ↦ t j - (t i₁ / w i₁) * w j
  have hse₂ : s i₀ * (v i₂ - v iL) * v i₀ + s i₂ * (v iL - v i₀) * v i₂ +
      s iL * (v i₀ - v i₂) * v iL ≠ 0 := by
    have hsum_b₂ : b₂ = s i₀ * (v i₂ - v iL) * v i₀ + s i₂ * (v iL - v i₀) * v i₂ +
        s iL * (v i₀ - v i₂) * v iL := by
      rw [hb₂_sum, sum_eq_triple i₀ i₂ iL h02 h0L h2L _ fun r hr0 hr2 hrL ↦ by
        simp [e₂, triVec, hr0, hr2, hrL]]; simp [e₂, triVec, h02.symm, h0L.symm, h2L.symm]
    exact hsum_b₂ ▸ hb₂_ne
  have hM_le : IntermediateField.adjoin K (Set.range v_init) ≤ M :=
    IntermediateField.adjoin_le_iff.mpr (Set.range_subset_iff.mpr fun j ↦ hvM j)
  exact solve_three_of_sum_quad_sec hm4 M v s t'
    (by simp [t', Finset.sum_sub_distrib, ← Finset.mul_sum, ht_sum, hw_sum])
    (by simp [t', sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum, ht_quad, hw_quad])
    (by
      have h1 : ∑ x, s x * t' x * v x =
          (∑ x, s x * t x * v x) - (t i₁ / w i₁) * (∑ x, s x * w x * v x) := by
        simp only [t', mul_sub, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [h1, hstv, hsw_zero, mul_zero, sub_zero])
    (by dsimp only [t']; rw [show (⟨1, by omega⟩ : Fin m) = i₁ from rfl, div_mul_cancel₀ _ hwi₁,
      sub_self])
    hv0L hse₂ (fun j ↦ hM_le (hEv j)) (fun j ↦ hM_le (hs_mem j)) hremM

private theorem coneRegElem_not_mem_associatedPrimes (K : Type u) [Field K] [CharZero K]
    {m : ℕ} (hm4 : 4 ≤ m) : ∀ p ∈ associatedPrimes (MvPolynomial (coneVar m) K)
      (MvPolynomial (coneVar m) K ⧸ coneIdeal K m), coneRegElem K (by omega : 2 ≤ m) ∉ p := by
  classical
  intro p hp_mem hreg
  have hp_min : p ∈ (coneIdeal K m).minimalPrimes :=
    (isHeightUnmixed_coneIdeal K hm4).isUnmixed.associatedPrimes_eq ▸ hp_mem
  have hp_prime : p.IsPrime := hp_min.1.1; have hle : coneIdeal K m ≤ p := hp_min.1.2
  have hdim_sum := Ideal.height_add_ringKrullDim_quotient_of_finiteType K p
  rw [(isHeightUnmixed_coneIdeal K hm4).height_eq_of_mem_associatedPrimes hp_mem,
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite (R := K) (ι := coneVar m),
    ringKrullDim_eq_zero_of_field, zero_add,
    show Nat.card (coneVar m) = 2 * m - 2 by
      change Nat.card (Fin (m - 1) ⊕ Fin (m - 1)) = 2 * m - 2; simp; omega,
    Ideal.ringKrullDim_quotient_eq_toNat_trdeg_residueField K p] at hdim_sum
  have htrdeg_eq : (Algebra.trdeg K p.ResidueField).toNat = 2 * m - 4 := by
    have hnat : ((2 + (Algebra.trdeg K p.ResidueField).toNat : ℕ) : WithBot ℕ∞) =
        ((2 * m - 2 : ℕ) : WithBot ℕ∞) := by simpa [Nat.cast_add] using hdim_sum
    have : 2 + (Algebra.trdeg K p.ResidueField).toNat = 2 * m - 2 := by exact_mod_cast hnat
    omega
  have hcontra : Algebra.trdeg K p.ResidueField ≤ ((2 * m - 5 : ℕ) : Cardinal.{u}) → False :=
    fun h ↦ by have := Cardinal.toNat_le_toNat h Cardinal.natCast_lt_aleph0; simp at this; omega
  let F := p.ResidueField
  have _ : CharZero F :=
    ⟨fun a b h ↦ Nat.cast_injective ((algebraMap K F).injective (by simpa using h))⟩
  let φ : MvPolynomial (coneVar m) K →ₐ[K] F := Algebra.algHom K _ F
  have hφ_mem : ∀ q, φ q = 0 ↔ q ∈ p := fun _ ↦ Ideal.algebraMap_residueField_eq_zero
  have hQ0 : φ (coneQ K m) = 0 := (hφ_mem _).mpr (hle (coneQ_mem_coneIdeal K m))
  have hC0 : φ (coneC K m) = 0 := (hφ_mem _).mpr (hle (coneC_mem_coneIdeal K m))
  let v := fun i ↦ φ (coneV K m i); let s := fun i ↦ φ (coneS K m i)
  let t := fun i ↦ φ (coneT K m i)
  let v_init : Fin (m - 1) → F := fun j ↦ v ⟨j.1, by omega⟩
  let t_init : Fin (m - 1) → F := fun j ↦ t ⟨j.1, by omega⟩
  have hv_sum : ∑ i, v i = 0 := by rw [← map_sum, sum_coneV K (by omega), map_zero]
  have ht_sum : ∑ i, t i = 0 := by rw [← map_sum, sum_coneT_eq_zero K (by omega), map_zero]
  have ht_quad : ∑ i, t i * v i = 0 := by
    have h := congrArg φ (coneQ_eq_sum_coneT K (by omega : 1 ≤ m))
    rw [hQ0, map_sum] at h; simpa [t, v] using h.symm
  have hcubic : 2 * ∑ i, s i * t i * v i + ∑ i, t i ^ 2 * v i = 0 := by
    have h := congrArg φ (coneC_eq_coneT K (by omega : 1 ≤ m))
    rw [hC0, map_add, map_mul, map_mul, map_ofNat, map_ofNat, map_sum, coneQT_def, map_sum] at h
    have h3 : (3 : F) * (2 * ∑ i, s i * t i * v i + ∑ i, t i ^ 2 * v i) = 0 := by
      rw [show ∑ x, φ (coneS K m x * coneT K m x * coneV K m x) = ∑ i, s i * t i * v i from
          Finset.sum_congr rfl fun _ _ ↦ by simp [s, t, v],
        show ∑ x, φ (coneT K m x ^ 2 * coneV K m x) = ∑ i, t i ^ 2 * v i from
          Finset.sum_congr rfl fun _ _ ↦ by simp [t, v]] at h
      linear_combination -h
    exact (mul_eq_zero.mp h3).resolve_left (by norm_num)
  have hs_mem : ∀ i, s i ∈ IntermediateField.adjoin K (Set.range v_init) := fun i ↦
    (Algebra.adjoin_le (Set.range_subset_iff.mpr fun j ↦ by
      rw [show φ (X (Sum.inr j)) = v_init j by simp [v_init, v]]
      exact IntermediateField.subset_adjoin K _ ⟨j, rfl⟩) :
      Algebra.adjoin K (Set.range fun j : Fin (m - 1) ↦ φ (X (Sum.inr j))) ≤
        (IntermediateField.adjoin K (Set.range v_init)).toSubalgebra) (mem_adjoin_coneS K φ i)
  have hv_eq : ∀ i, v i = aeval v_init (baseV K m i) := fun i ↦ by
    by_cases hi : i.1 < m - 1
    · simp [baseV_def, hi, v_init, v, coneV_lt]
    · rw [show i = ⟨m - 1, by omega⟩ from Fin.ext (show i.1 = m - 1 by have := i.2; omega)]
      simp only [baseV_def, lt_irrefl, ↓reduceDIte, map_neg, map_sum, aeval_X, v_init]
      dsimp only [v]; rw [coneV_last K (by omega), map_neg, map_sum]; simp [coneV_lt]
  have hs_eq : ∀ i, s i = aeval v_init (baseS K m i) := fun i ↦ by
    rw [baseS_def]; dsimp only [s]; rw [coneS_def]
    have h1 : (aeval v_init).comp (aeval (baseV K m)) = aeval v :=
      algHom_ext fun _ ↦ by simp [hv_eq]
    have h2 : φ.comp (aeval (coneV K m)) = aeval v := algHom_ext fun _ ↦ by simp [v]
    exact (AlgHom.congr_fun h2 _).trans (AlgHom.congr_fun h1 _).symm
  have hgen : IntermediateField.adjoin K (Set.range v_init ∪ Set.range t_init) = ⊤ := by
    let E := IntermediateField.adjoin K (Set.range v_init ∪ Set.range t_init)
    have hφ_E : ∀ q : MvPolynomial (coneVar m) K, φ q ∈ E := fun q ↦ by
      induction q using MvPolynomial.induction_on with
      | C a => simp
      | add _ _ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
      | mul_X _ x hp₁ =>
        rw [map_mul]; refine mul_mem hp₁ ?_
        rcases x with j | j
        · rw [show φ (X (Sum.inl j)) = s ⟨j.1, by omega⟩ + t ⟨j.1, by omega⟩ by
            have hx : (X (Sum.inl j) : MvPolynomial (coneVar m) K) =
                coneS K m ⟨j.1, by omega⟩ + coneT K m ⟨j.1, by omega⟩ := by
              rw [coneT_def, coneU_lt K j.isLt]; ring
            rw [hx, map_add]]
          exact add_mem ((IntermediateField.adjoin_le_iff.mpr (Set.subset_union_left.trans
            (IntermediateField.subset_adjoin K _))) (hs_mem _))
            ((IntermediateField.adjoin_le_iff.mpr (Set.subset_union_right.trans
              (IntermediateField.subset_adjoin K _))) (mem_adjoin_of_sum_zero (by omega) ht_sum _))
        · rw [show φ (X (Sum.inr j)) = v ⟨j.1, by omega⟩ by simp [v, j.isLt]]
          exact (IntermediateField.adjoin_le_iff.mpr (Set.subset_union_left.trans
            (IntermediateField.subset_adjoin K _))) (mem_adjoin_of_sum_zero (by omega) hv_sum _)
    refine eq_top_iff.mpr fun z _ ↦ ?_
    obtain ⟨⟨x, y⟩, hxy⟩ := IsLocalization.surj (nonZeroDivisors (MvPolynomial (coneVar m) K ⧸ p)) z
    obtain ⟨qx, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨qy, hqy⟩ := Ideal.Quotient.mk_surjective y.1
    have hφ_mk : ∀ q, φ q = algebraMap (MvPolynomial (coneVar m) K ⧸ p) F
        (Ideal.Quotient.mk p q) := fun q ↦
      IsScalarTower.algebraMap_apply (MvPolynomial (coneVar m) K) _ F q
    have hqy0 : φ qy ≠ 0 := by
      rw [hφ_mk, hqy]; exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors y.2
    have hz_eq : z = φ qx / φ qy := eq_div_of_mul_eq hqy0 (by rw [hφ_mk, hφ_mk, hqy]; exact hxy)
    rw [hz_eq]; exact div_mem (hφ_E qx) (hφ_E qy)
  by_cases hsup : (Finset.univ.filter fun i : Fin m ↦ v i ≠ 0).card ≤ 2
  · exact hcontra (trdeg_le_of_vSupport_le_two hm4 v t hv_sum ht_sum ht_quad hgen hsup)
  · have h3 : 3 ≤ (Finset.univ.filter fun i : Fin m ↦ v i ≠ 0).card := by omega
    by_cases hnot_ind : ¬ AlgebraicIndependent K v_init
    · obtain ⟨S_V, _, hS_V_alg⟩ := trdeg_le_of_not_algIndep v_init hnot_ind
      exact hcontra ((trdeg_le_of_three_le_vSupport hm4 v s t hv_sum ht_sum ht_quad hcubic
        hs_mem hgen S_V hS_V_alg h3).trans
        (by exact_mod_cast (by omega : S_V.card + (m - 3) ≤ 2 * m - 5)))
    · rw [not_not] at hnot_ind
      rw [coneRegElem_def] at hreg
      rcases hp_prime.mem_or_mem hreg with hDT | hQT
      · rcases hp_prime.mem_or_mem hDT with hD | hT1
        · have hD0 : v ⟨0, by omega⟩ = v ⟨m - 1, by omega⟩ :=
            sub_eq_zero.mp (by simpa [v, coneD_def] using (hφ_mem _).mpr hD)
          let j₀ : Fin (m - 1) := ⟨0, by omega⟩; let S_V := (Finset.univ.erase j₀).image v_init
          have hv0_mem : v_init j₀ ∈ IntermediateField.adjoin K (S_V : Set F) := by
            rw [show v ⟨m - 1, by omega⟩ = -∑ j : Fin (m - 1), v_init j by
                dsimp only [v]; rw [coneV_last K (by omega), map_neg, map_sum]
                simp [v_init, v, coneV_lt],
              ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)] at hD0
            rw [show v_init j₀ = (-∑ j ∈ Finset.univ.erase j₀, v_init j) / 2 from
              eq_div_of_mul_eq (by norm_num) (by change v_init j₀ * 2 = _; linear_combination hD0)]
            exact div_mem (neg_mem (sum_mem fun j hj ↦ IntermediateField.subset_adjoin K _
              (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hj)))) (by norm_num)
          have hS_V_alg : ∀ j : Fin (m - 1), IsAlgebraic
              (IntermediateField.adjoin K (S_V : Set F)) (v ⟨j.1, by omega⟩) := fun j ↦
            isAlgebraic_algebraMap (⟨v ⟨j.1, by omega⟩, by
              by_cases hj0 : j = j₀; · exact hj0 ▸ hv0_mem
              exact IntermediateField.subset_adjoin K _ (Finset.mem_coe.mpr
                (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hj0, Finset.mem_univ j⟩)))⟩ :
              IntermediateField.adjoin K (S_V : Set F))
          have hcard_le : S_V.card ≤ m - 2 := Finset.card_image_le.trans <| by
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]; omega
          exact hcontra ((trdeg_le_of_three_le_vSupport hm4 v s t hv_sum ht_sum ht_quad hcubic
            hs_mem hgen S_V hS_V_alg h3).trans
            (by exact_mod_cast (by omega : S_V.card + (m - 3) ≤ 2 * m - 5)))
        · exact hcontra (trdeg_le_of_coneT1_zero hm4 v s t hv_eq hv_sum ht_sum ht_quad hcubic
            ((hφ_mem _).mpr hT1) hs_mem hgen hnot_ind)
      · have hqt : ∑ i, t i ^ 2 * v i = 0 := by
          have h := (hφ_mem _).mpr hQT; rw [coneQT_def, map_sum] at h; simpa [t, v] using h
        exact hcontra (trdeg_le_of_coneQT_zero hm4 v s t hv_eq hs_eq hv_sum ht_sum ht_quad
          hcubic hqt hs_mem hgen hnot_ind)

/-- For $m \ge 4$ over any characteristic-zero field $K$, the smooth-locus discriminant element
`Ideal.Quotient.mk (coneIdeal K m) (coneRegElem K (by omega : 2 ≤ m))` is `IsSMulRegular` on
`MvPolynomial (coneVar m) K ⧸ coneIdeal K m`. -/
theorem isSMulRegular_coneRegElem (K : Type u) [Field K] [CharZero K] {m : ℕ}
    (hm4 : 4 ≤ m) : IsSMulRegular (MvPolynomial (coneVar m) K ⧸ coneIdeal K m)
      (Ideal.Quotient.mk (coneIdeal K m) (coneRegElem K (by omega : 2 ≤ m))) := by
  have hnot : coneRegElem K (by omega : 2 ≤ m) ∉
      ⋃ p ∈ associatedPrimes (MvPolynomial (coneVar m) K)
        (MvPolynomial (coneVar m) K ⧸ coneIdeal K m), (p : Set (MvPolynomial (coneVar m) K)) := by
    simp only [Set.mem_iUnion, SetLike.mem_coe, exists_prop, not_exists, not_and]
    exact coneRegElem_not_mem_associatedPrimes K hm4
  rw [biUnion_associatedPrimes_eq_compl_regular, Set.mem_compl_iff, Set.mem_ofPred_eq,
    not_not] at hnot
  intro _ _ hab; exact hnot hab

end ConeRegularity

end Papers.arxiv_2610_26092

end
