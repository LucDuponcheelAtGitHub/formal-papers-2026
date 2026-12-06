module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gessica Alecci, Ihsane Hadeg, Franziska
   Jahnke, Margarete Ketelsen, Isabella Negrini, "Definability via the tilting correspondence",
   arXiv:2605.23466, https://arxiv.org/abs/2605.23466. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_23466.Defect
public import Papers.arxiv_2605_23466.NonDivisible
public import Papers.arxiv_2605_23466.ResidueField

import Mathlib.FieldTheory.Finite.Basic

/-!
# Non-Definability, Main Theorem, Tilting, and Uniformity (`arXiv:2605.23466v1`, §§3.4–4)

This module completes Section 3 and formalizes Section 4 of `arXiv:2605.23466v1`:

1. Non-definability of proper nontrivial coarsenings of tame valuations with divisible value group
   (Fact 3.11, `wine.tex:805-810`).
2. Non-definability (even with parameters) of nontrivial tame valuations with divisible value group
   whose residue field is $t$-henselian of divisible-tame type (Proposition 3.12,
   `wine.tex:813-826`).
3. Explicit positive-characteristic and mixed-characteristic examples of perfectoid fields with
   non-algebraically-closed residue fields whose valuations are not $\mathcal{L}_{\mathrm{ring}}$-
   definable (Examples 3.13 & 3.14, `wine.tex:830-876`).
4. **Main Theorem** (Theorem 3.15, `wine.tex:111-119, 880-901`): for any perfectoid field
   $(K, v)$, parameter-definability of $v$, $\emptyset$-definability of $v$, and the three-way
   disjunction (defect, non-divisible value group, or residue field not $t$-henselian of
   divisible-tame type) are pairwise equivalent.
5. **Tilting equivalence for definability** (Corollary 3.16,
   `wine.tex:123-134, 906-910`): four-way equivalence of definability and $\emptyset$-definability
   between a perfectoid field $(K, v)$ and its tilt $(K^\flat, v^\flat)$.
6. **Producing and avoiding uniformity** (Proposition 4.1, `wine.tex:928-958`): separating or
   unifying defining formulas between a mixed-characteristic perfectoid field and its tilt using
   the characteristic-$p$ sentence $1 + \cdots + 1 = 0$.

## Main declarations

- `not_isValDefinable_proper_coarsening`, `not_isRingDefinable_proper_coarsening`.
- `not_isRingDefinable_of_isTame_divisible_isTHenselianDivisibleTame`.
- `ringElemEquiv_hahnSeries_rat_of_divisible`,
  `not_isRingDefinable_rankOneHahn_rat_hahnSeries`,
  `exists_charZero_perfectoid_not_isRingDefinable_not_isAlgClosed`.
- `main_theorem_tfae`, `isRingDefinable_perfectoid_iff_isZeroDefinable`,
  `isZeroDefinable_perfectoid_iff`.
- `tilt_definable_tfae`, `isRingDefinable_tilt_iff`, `isZeroDefinable_tilt_iff`.
- `uniformity_separation_and_combination`, `exists_formula_definable_not_tilt`,
  `exists_formula_tilt_definable_not_untilt`, `exists_common_formula_definable_and_tilt`.

## Source correspondence

- `wine.tex` (`arXiv:2605.23466v1`):
  - Fact 3.11 (`wine.tex:805-810`):
    `not_isValDefinable_proper_coarsening`, `not_isRingDefinable_proper_coarsening`.
  - Proposition 3.12 (`wine.tex:813-826`):
    `not_isRingDefinable_of_isTame_divisible_isTHenselianDivisibleTame`.
  - Examples 3.13 & 3.14 (`wine.tex:830-876`):
    `ringElemEquiv_hahnSeries_rat_of_divisible`,
    `not_isRingDefinable_rankOneHahn_rat_hahnSeries`,
    `exists_charZero_perfectoid_not_isRingDefinable_not_isAlgClosed`.
  - Theorem 3.15 & unnumbered Introduction Theorem (`wine.tex:111-119, 880-901`):
    `main_theorem_tfae`, `isRingDefinable_perfectoid_iff_isZeroDefinable`,
    `isZeroDefinable_perfectoid_iff`.
  - Corollary 3.16 & unnumbered Introduction Corollary
    (`wine.tex:123-134, 906-910`): `tilt_definable_tfae`, `isRingDefinable_tilt_iff`,
    `isZeroDefinable_tilt_iff`.
  - Proposition 4.1 (parts (1), (2), (3), `wine.tex:928-958`):
    `exists_formula_definable_not_tilt`, `exists_formula_tilt_definable_not_untilt`,
    `exists_common_formula_definable_and_tilt`, `uniformity_separation_and_combination`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_23466

open Filter FirstOrder FirstOrder.Language FirstOrder.Ring FirstOrder.ValuedField IsLocalRing
open PaperLib PaperLib.FirstOrder.ValuedField PaperLib.PerfectoidField PerfectoidField Polynomial
open TauCeti.Perfectoid
open scoped HahnSeries

universe u

/-! ### 1. Non-Definability When `(K, v)` Is Divisible Tame and `Kv` Is of Divisible-Tame Type -/

/-- In a tame valued field `(K, A)` with divisible value group, no proper nontrivial coarsening `W`
(`A < W` and `W ≠ ⊤`) is $\mathcal{L}_{\mathrm{val}}$-definable in `(K, A)`. -/
theorem not_isValDefinable_proper_coarsening {K : Type u} [Field K] {A W : ValuationSubring K}
    (hTame : A.IsTame) (hDiv : A.IsDivisibleValueGroup) (hAW : A < W) (hW_top : W ≠ ⊤) :
    ¬ A.IsValDefinable W :=
  ValuationSubring.not_isValDefinable_coarsening_of_isTame_divisible hTame hDiv hAW hW_top

/-- In a tame valued field `(K, A)` with divisible value group, no proper nontrivial coarsening `W`
(`A < W` and `W ≠ ⊤`) is $\mathcal{L}_{\mathrm{ring}}$-definable in `K`. -/
theorem not_isRingDefinable_proper_coarsening {K : Type u} [Field K] {A W : ValuationSubring K}
    (hTame : A.IsTame) (hDiv : A.IsDivisibleValueGroup) (hAW : A < W) (hW_top : W ≠ ⊤) :
    ¬ W.IsRingDefinable :=
  ValuationSubring.not_isRingDefinable_coarsening_of_isTame_divisible hTame hDiv hAW hW_top

/-- **Non-definability criterion**: if `(K, A)` is a nontrivial (`A ≠ ⊤`) tame valued field with
divisible value group and `ResidueField A` is $t$-henselian of divisible-tame type, then `A` is not
$\mathcal{L}_{\mathrm{ring}}$-definable in `K` (even with parameters). -/
theorem not_isRingDefinable_of_isTame_divisible_isTHenselianDivisibleTame {K : Type u} [Field K]
    {A : ValuationSubring K} (hA_ne : A ≠ ⊤) (hTame : A.IsTame) (hDiv : A.IsDivisibleValueGroup)
    (hDTT : IsTHenselianDivisibleTame (ResidueField A)) :
    ¬ A.IsRingDefinable := by
  intro hDef
  obtain ⟨I, U, u₀, hu₀_ne, hu₀_tame, hu₀_div⟩ :=
    exists_ultrapowerField_tame_divisible_of_isTHenselianDivisibleTame hDTT
  let v_U : ValuationSubring (UltrapowerField U K) := ultrapower U A
  have hvU_equiv : ValElemEquiv A v_U := valElemEquiv_ultrapower U A
  have hvU_ne : v_U ≠ ⊤ := (ultrapower_ne_top_iff U A).mpr hA_ne
  have hvU_tame : v_U.IsTame := ValElemEquiv.isTame hvU_equiv hTame
  have hvU_div : v_U.IsDivisibleValueGroup := divisible_valueGroup_of_valElemEquiv hvU_equiv hDiv
  let eRes : ResidueField v_U ≃+* UltrapowerField U (ResidueField A) :=
    residueFieldUltrapowerEquiv U A
  let u : ValuationSubring (ResidueField v_U) := u₀.comap eRes.toRingHom
  have hu_ne : u ≠ ⊤ := by
    intro htop
    apply hu₀_ne
    ext y
    simp only [ValuationSubring.mem_top, iff_true]
    have hmem : eRes.symm y ∈ u := htop ▸ ValuationSubring.mem_top _
    change eRes (eRes.symm y) ∈ u₀ at hmem
    rwa [eRes.apply_symm_apply] at hmem
  have hu_tame : u.IsTame :=
    (ValuationSubring.isTame_iff_of_ringEquiv eRes
      (rfl : u₀.comap eRes.toRingHom = u)).mpr hu₀_tame
  have hu_div : u.IsDivisibleValueGroup :=
    (ValuationSubring.isDivisibleValueGroup_iff_of_ringEquiv eRes
      (rfl : u₀.comap eRes.toRingHom = u)).mpr hu₀_div
  let w : ValuationSubring (UltrapowerField U K) := v_U.comapResidue u
  have hw_tame_div : w.IsTame ∧ w.IsDivisibleValueGroup :=
    (isTame_and_isDivisibleValueGroup_comapResidue_iff' v_U u).mpr
      ⟨⟨hvU_tame, hvU_div⟩, ⟨hu_tame, hu_div⟩⟩
  have hw_lt : w < v_U := by
    refine lt_of_le_of_ne (v_U.comapResidue_le u) fun heq ↦ hu_ne ?_
    ext r
    simp only [ValuationSubring.mem_top, iff_true]
    obtain ⟨a, rfl⟩ := residue_surjective r
    have ha_mem : (a : UltrapowerField U K) ∈ w := heq.symm ▸ a.2
    obtain ⟨_, hr_mem⟩ := (v_U.mem_comapResidue_iff).mp ha_mem
    exact hr_mem
  have hvU_def : v_U.IsRingDefinable := isRingDefinable_ultrapower_of_isRingDefinable U hDef
  exact not_isRingDefinable_proper_coarsening hw_tame_div.1 hw_tame_div.2 hw_lt hvU_ne hvU_def

/-! ### 2. Positive- and Mixed-Characteristic Non-Definability Examples -/

private lemma ringChar_eq_of_injective' {R S : Type*} [NonAssocSemiring R] [NonAssocSemiring S]
    (f : R →+* S) (hf : Function.Injective f) : ringChar R = ringChar S := by
  let p := ringChar S
  have hcS : CharP S p := ringChar.charP S
  have hcR : CharP R p :=
    ⟨fun n ↦ (map_eq_zero_iff f hf).symm.trans
      ((iff_of_eq (congrArg (· = 0) (map_natCast f n))).trans
        (@CharP.cast_eq_zero_iff S _ p hcS n))⟩
  exact @ringChar.eq R _ p hcR

/-- For any perfect field `l` of prime characteristic `p` and any nontrivial divisible ordered
abelian group `Γ`, the Hahn series field `k = l⟦Γ⟧` satisfies `RingElemEquiv k (k⟦ℚ⟧)` via the
equal-characteristic Ax–Kochen/Ershov theorem on the composite valuation `w = ν ∘ v`. -/
theorem ringElemEquiv_hahnSeries_rat_of_divisible {p : ℕ} [Fact p.Prime]
    (Γ : Type) [LinearOrder Γ] [AddCommGroup Γ] [IsOrderedAddMonoid Γ] [Nontrivial Γ]
    [DivisibleBy Γ ℕ] (l : Type) [Field l] [CharP l p] [PerfectField l] :
    RingElemEquiv (HahnSeries Γ l) (HahnSeries ℚ (HahnSeries Γ l)) := by
  have _ : DivisibleBy ℚ ℕ :=
    ⟨fun q n ↦ q / n, fun q ↦ by simp, fun {n} q hn ↦ by
      rw [nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn)]⟩
  let k : Type := HahnSeries Γ l
  have hdivΓ : ∀ g : Γ, ∃ h : Γ, p • h = g := fun g ↦
    ⟨DivisibleBy.div g p, DivisibleBy.div_cancel g (Fact.out : p.Prime).ne_zero⟩
  have _ : CharP k p :=
    ⟨fun n ↦ by
      rw [← map_natCast (HahnSeries.C : l →+* k), map_eq_zero_iff _ HahnSeries.C_injective,
        CharP.cast_eq_zero_iff l p]⟩
  have _ : PerfectField k := HahnSeries.perfectField_of_divisible hdivΓ
  let ν : ValuationSubring k := (HahnSeries.valuation Γ l).valuationSubring
  have hν_ne : ν ≠ ⊤ := HahnSeries.ne_top_valuationSubring_of_nontrivial Γ l
  have hν_tame : ν.IsTame := isTame_hahnSeries Γ l hdivΓ
  have hν_div : ν.IsDivisibleValueGroup := HahnSeries.isDivisibleValueGroup_valuationSubring Γ l
  let L : Type := HahnSeries ℚ k
  let v : ValuationSubring L := (HahnSeries.valuation ℚ k).valuationSubring
  have hv_tame : v.IsTame :=
    isTame_hahnSeries ℚ k fun q ↦
      ⟨q / p, by
        rw [nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)]⟩
  have hv_div : v.IsDivisibleValueGroup := HahnSeries.isDivisibleValueGroup_valuationSubring ℚ k
  let eResV : ResidueField v ≃+* k := HahnSeries.residueFieldValuationSubringEquiv ℚ k
  let ν' : ValuationSubring (ResidueField v) := ν.comap eResV.toRingHom
  have hν'_tame : ν'.IsTame :=
    (ValuationSubring.isTame_iff_of_ringEquiv eResV
      (rfl : ν.comap eResV.toRingHom = ν')).mpr hν_tame
  have hν'_div : ν'.IsDivisibleValueGroup :=
    (ValuationSubring.isDivisibleValueGroup_iff_of_ringEquiv eResV
      (rfl : ν.comap eResV.toRingHom = ν')).mpr hν_div
  let w : ValuationSubring L := v.comapResidue ν'
  have hw_ne : w ≠ ⊤ := by
    intro htop
    have hw_le : w ≤ v := v.comapResidue_le ν'
    rw [htop] at hw_le
    exact HahnSeries.ne_top_valuationSubring_of_nontrivial ℚ k (top_unique hw_le)
  have hw_tame_div : w.IsTame ∧ w.IsDivisibleValueGroup :=
    (isTame_and_isDivisibleValueGroup_comapResidue_iff' v ν').mpr
      ⟨⟨hv_tame, hv_div⟩, ⟨hν'_tame, hν'_div⟩⟩
  let eResNu : ResidueField ν ≃+* l := HahnSeries.residueFieldValuationSubringEquiv Γ l
  let eResNu' : ResidueField ν' ≃+* ResidueField ν :=
    ResidueField.mapEquiv (ValuationSubring.ringEquivOfComap eResV rfl)
  let eResW : ResidueField w ≃+* l :=
    (v.residueFieldComapResidueEquiv ν').trans (eResNu'.trans eResNu)
  have hchar_k : ringChar k = ringChar (ResidueField ν) := by
    have h1 : ringChar l = ringChar k :=
      ringChar_eq_of_injective' (HahnSeries.C : l →+* k) HahnSeries.C_injective
    have h2 : ringChar (ResidueField ν) = ringChar l :=
      ringChar_eq_of_injective' eResNu.toRingHom eResNu.injective
    exact h1.symm.trans h2.symm
  have hchar_L : ringChar L = ringChar (ResidueField w) := by
    have h1 := ringChar_eq_of_injective' (HahnSeries.C : k →+* L) HahnSeries.C_injective
    have h2 := ringChar_eq_of_injective' (HahnSeries.C : l →+* k) HahnSeries.C_injective
    have h3 := ringChar_eq_of_injective' eResW.toRingHom eResW.injective
    exact h1.symm.trans (h2.symm.trans h3.symm)
  have hResEquiv : RingElemEquiv (ResidueField ν) (ResidueField w) :=
    RingElemEquiv.of_ringEquiv (eResNu.trans eResW.symm)
  exact (valElemEquiv_of_isTame_divisible_equalChar hν_ne hw_ne hν_tame hw_tame_div.1 hν_div
    hw_tame_div.2 hchar_k hchar_L hResEquiv).ringElemEquiv

/-- **Explicit positive-characteristic non-definability example**: for `k = (ZMod p)⟦ℚ⟧`, the
residue field of `RankOneHahn ℚ k` is isomorphic to `k` (which is not algebraically closed),
`RankOneHahn ℚ k` is a characteristic-`p` perfectoid field, and its valuation subring is not
$\mathcal{L}_{\mathrm{ring}}$-definable (even with parameters). -/
theorem not_isRingDefinable_rankOneHahn_rat_hahnSeries (p : ℕ) [Fact p.Prime] :
    have _ : CharP (HahnSeries ℚ (ZMod p)) p :=
      ⟨fun n ↦ by
        rw [← map_natCast (HahnSeries.C : ZMod p →+* HahnSeries ℚ (ZMod p)),
          map_eq_zero_iff _ HahnSeries.C_injective, CharP.cast_eq_zero_iff (ZMod p) p]⟩
    have _ : PerfectField (HahnSeries ℚ (ZMod p)) :=
      HahnSeries.perfectField_of_divisible fun q : ℚ ↦
        ⟨q / p, by
          rw [nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)]⟩
    ¬ IsAlgClosed (ResidueField (valuationSubring (RankOneHahn ℚ (HahnSeries ℚ (ZMod p))))) ∧
      ¬ (valuationSubring (RankOneHahn ℚ (HahnSeries ℚ (ZMod p)))).IsRingDefinable := by
  have _ : DivisibleBy ℚ ℕ :=
    ⟨fun q n ↦ q / n, fun q ↦ by simp, fun {n} q hn ↦ by
      rw [nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn)]⟩
  let k := HahnSeries ℚ (ZMod p)
  have _ : CharP k p :=
    ⟨fun n ↦ by
      rw [← map_natCast (HahnSeries.C : ZMod p →+* k),
        map_eq_zero_iff _ HahnSeries.C_injective, CharP.cast_eq_zero_iff (ZMod p) p]⟩
  have _ : PerfectField k :=
    HahnSeries.perfectField_of_divisible fun q : ℚ ↦
      ⟨q / p, by
        rw [nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)]⟩
  let F := RankOneHahn ℚ k
  let eRes : ResidueField (valuationSubring F) ≃+* k := RankOneHahn.residueFieldEquiv
  have hk_not_alg : ¬ IsAlgClosed k := by
    intro hAlg
    let _ : IsAlgClosed k := hAlg
    let _ : IsAlgClosed (ResidueField (HahnSeries.valuation ℚ (ZMod p)).valuationSubring) :=
      isAlgClosed_residueField_of_isAlgClosed _
    let _ : IsAlgClosed (ZMod p) :=
      IsAlgClosed.of_ringEquiv _ (ZMod p) (HahnSeries.residueFieldValuationSubringEquiv ℚ (ZMod p))
    let P : (ZMod p)[X] := X ^ p - X + 1
    have hdeg_sub : (X ^ p - X : (ZMod p)[X]).degree = (p : WithBot ℕ) := by
      have hlt : (X : (ZMod p)[X]).degree < (X ^ p : (ZMod p)[X]).degree := by
        rw [degree_X, degree_X_pow]
        exact WithBot.coe_lt_coe.mpr (Fact.out : p.Prime).one_lt
      rw [degree_sub_eq_left_of_degree_lt hlt, degree_X_pow]
    have hdeg : P.degree ≠ 0 := by
      dsimp only [P]
      have hlt : (1 : (ZMod p)[X]).degree < (X ^ p - X : (ZMod p)[X]).degree := by
        rw [degree_one, hdeg_sub]
        exact WithBot.coe_lt_coe.mpr (Fact.out : p.Prime).pos
      rw [degree_add_eq_left_of_degree_lt hlt, hdeg_sub]
      exact WithBot.coe_eq_coe.not.mpr (Fact.out : p.Prime).ne_zero
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root P hdeg
    rw [IsRoot.def] at hc
    dsimp only [P] at hc
    rw [eval_add, eval_sub, eval_pow, eval_X, eval_one, ZMod.pow_card, sub_self, zero_add] at hc
    exact one_ne_zero hc
  have hRes_not_alg : ¬ IsAlgClosed (ResidueField (valuationSubring F)) := fun hAlg ↦ by
    let _ : IsAlgClosed (ResidueField (valuationSubring F)) := hAlg
    exact hk_not_alg (IsAlgClosed.of_ringEquiv _ k eRes)
  have hk_dtt : IsTHenselianDivisibleTame k := by
    refine ⟨HahnSeries ℚ k, inferInstance, (HahnSeries.valuation ℚ k).valuationSubring,
      ringElemEquiv_hahnSeries_rat_of_divisible (p := p) ℚ (ZMod p),
      HahnSeries.ne_top_valuationSubring_of_nontrivial ℚ k, ?_,
      HahnSeries.isDivisibleValueGroup_valuationSubring ℚ k⟩
    exact isTame_hahnSeries ℚ k fun q : ℚ ↦
      ⟨q / p, by
        rw [nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)]⟩
  have hRes_dtt : IsTHenselianDivisibleTame (ResidueField (valuationSubring F)) :=
    (isTHenselianDivisibleTame_iff_of_ringEquiv eRes).mpr hk_dtt
  have hcomapF : ((HahnSeries.valuation ℚ k).valuationSubring).comap
      (RankOneHahn.equivHahn (Γ := ℚ) (k := k)).toRingHom = valuationSubring F := by
    ext x
    change x.toHahn ∈ (HahnSeries.valuation ℚ k).valuationSubring ↔ x ∈ valuationSubring F
    rw [RankOneHahn.mem_valuationSubring_iff_orderTop,
      HahnSeries.mem_valuation_valuationSubring_iff]
  have hF_def : (valuationSubring F).IsDefectless :=
    (ValuationSubring.isDefectless_iff_of_ringEquiv
      (RankOneHahn.equivHahn (Γ := ℚ) (k := k)) hcomapF).mpr
      (HahnSeries.isDefectless_valuationSubring ℚ k)
  have hF_tame : (valuationSubring F).IsTame :=
    (isTame_valuationSubring_iff_isDefectless p F).mpr hF_def
  have hF_div : (valuationSubring F).IsDivisibleValueGroup := RankOneHahn.isDivisibleValueGroup_rat
  have hF_ne : valuationSubring F ≠ ⊤ :=
    ((ValuationSubring.hasRankOne_iff_ne_top_and_mulArchimedean (valuationSubring F)).mp
      (hasRankOne_and_isNonDiscrete_perfectoid p F).1).1
  exact ⟨hRes_not_alg,
    not_isRingDefinable_of_isTame_divisible_isTHenselianDivisibleTame hF_ne hF_tame hF_div hRes_dtt⟩

/-- **Mixed-characteristic non-definability example**: for every prime `p`, there exists a
characteristic-zero perfectoid field `K` at `p` whose residue field is not algebraically closed
(so `K` itself is not algebraically closed) and whose valuation subring is not
$\mathcal{L}_{\mathrm{ring}}$-definable (even with parameters). -/
theorem exists_charZero_perfectoid_not_isRingDefinable_not_isAlgClosed (p : ℕ) [Fact p.Prime] :
    ∃ (K : Type) (_ : NontriviallyNormedField K) (_ : IsUltrametricDist K)
      (_ : CompleteSpace K) (_ : CharZero K) (_ : IsPerfectoidField p K),
      ¬ IsAlgClosed (ResidueField (valuationSubring K)) ∧
      ¬ IsAlgClosed K ∧
      ¬ (valuationSubring K).IsRingDefinable := by
  let k := HahnSeries ℚ (ZMod p)
  have _ : CharP k p :=
    ⟨fun n ↦ by
      rw [← map_natCast (HahnSeries.C : ZMod p →+* k),
        map_eq_zero_iff _ HahnSeries.C_injective, CharP.cast_eq_zero_iff (ZMod p) p]⟩
  have _ : PerfectField k :=
    HahnSeries.perfectField_of_divisible fun q : ℚ ↦
      ⟨q / p, by
        rw [nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)]⟩
  let F := RankOneHahn ℚ k
  obtain ⟨hResF_not_alg, hF_not_def⟩ := not_isRingDefinable_rankOneHahn_rat_hahnSeries p
  obtain ⟨K, _, _, _, _, _, e, he_comap⟩ := Tilt.exists_charZero_untilt p F
  let eResTiltF :
      ResidueField (valuationSubring (Tilt p K)) ≃+* ResidueField (valuationSubring F) :=
    ResidueField.mapEquiv (ValuationSubring.ringEquivOfComap e he_comap)
  let eResKF : ResidueField (valuationSubring K) ≃+* ResidueField (valuationSubring F) :=
    (Tilt.residueFieldEquiv p K).symm.trans eResTiltF
  have hResK_not_alg : ¬ IsAlgClosed (ResidueField (valuationSubring K)) := fun hAlg ↦ by
    let _ : IsAlgClosed (ResidueField (valuationSubring K)) := hAlg
    exact hResF_not_alg (IsAlgClosed.of_ringEquiv _ _ eResKF)
  have hK_not_alg : ¬ IsAlgClosed K := fun hAlg ↦ by
    let _ : IsAlgClosed K := hAlg
    exact hResK_not_alg (isAlgClosed_residueField_of_isAlgClosed (valuationSubring K))
  have hF_def : (valuationSubring F).IsDefectless := by
    by_contra hNot
    exact hF_not_def (isRingDefinable_of_perfectoid_not_isDefectless p F hNot)
  have hF_div : (valuationSubring F).IsDivisibleValueGroup := RankOneHahn.isDivisibleValueGroup_rat
  have hF_dtt : IsTHenselianDivisibleTame (ResidueField (valuationSubring F)) := by
    by_contra hNot
    have hF_tame : (valuationSubring F).IsTame :=
      (isTame_valuationSubring_iff_isDefectless p F).mpr hF_def
    exact hF_not_def
      (isZeroDefinable_of_isTame_divisible_not_isTHenselianDivisibleTame
        (valuationSubring F) hF_tame hF_div hNot).isRingDefinable
  have hTilt_def : (valuationSubring (Tilt p K)).IsDefectless :=
    (ValuationSubring.isDefectless_iff_of_ringEquiv e he_comap).mpr hF_def
  have hK_def : (valuationSubring K).IsDefectless := (tilt_isDefectless_iff p K).mp hTilt_def
  have hK_tame : (valuationSubring K).IsTame :=
    (isTame_valuationSubring_iff_isDefectless p K).mpr hK_def
  have hTilt_div : (valuationSubring (Tilt p K)).IsDivisibleValueGroup :=
    (ValuationSubring.isDivisibleValueGroup_iff_of_ringEquiv e he_comap).mpr hF_div
  have hK_div : (valuationSubring K).IsDivisibleValueGroup :=
    (tilt_isDivisibleValueGroup_iff p K).mp hTilt_div
  have hK_dtt : IsTHenselianDivisibleTame (ResidueField (valuationSubring K)) :=
    (isTHenselianDivisibleTame_iff_of_ringEquiv eResKF).mpr hF_dtt
  have hK_ne : valuationSubring K ≠ ⊤ :=
    ((ValuationSubring.hasRankOne_iff_ne_top_and_mulArchimedean (valuationSubring K)).mp
      (hasRankOne_and_isNonDiscrete_perfectoid p K).1).1
  exact ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    hResK_not_alg, hK_not_alg,
    not_isRingDefinable_of_isTame_divisible_isTHenselianDivisibleTame hK_ne hK_tame hK_div hK_dtt⟩

/-! ### 3. Main Theorem and Tilting Equivalence -/

/-- **Main Theorem**: for any perfectoid field `K` at `p`, the following three conditions are
equivalent:
1. `valuationSubring K` is $\mathcal{L}_{\mathrm{ring}}$-definable (possibly with parameters);
2. `valuationSubring K` is $\emptyset$-definable in $\mathcal{L}_{\mathrm{ring}}$;
3. at least one of the following holds: `valuationSubring K` is not defectless, its value group is
   not divisible, or its residue field is not $t$-henselian of divisible-tame type. -/
theorem main_theorem_tfae (p : ℕ) [Fact p.Prime] (K : Type u)
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsPerfectoidField p K] :
    List.TFAE [
      (valuationSubring K).IsRingDefinable,
      (valuationSubring K).IsZeroDefinable,
      ¬ (valuationSubring K).IsDefectless ∨
        ¬ (valuationSubring K).IsDivisibleValueGroup ∨
        ¬ IsTHenselianDivisibleTame (ResidueField (valuationSubring K))] := by
  tfae_have 2 → 1 := fun h ↦ h.isRingDefinable
  tfae_have 3 → 2 := by
    rintro (hNotDef | hNotDiv | hNotDTT)
    · exact isZeroDefinable_of_perfectoid_not_isDefectless p K hNotDef
    · exact isZeroDefinable_of_perfectoid_not_isDivisibleValueGroup p K hNotDiv
    · by_cases hDef : (valuationSubring K).IsDefectless
      · by_cases hDiv : (valuationSubring K).IsDivisibleValueGroup
        · have hTame : (valuationSubring K).IsTame :=
            (isTame_valuationSubring_iff_isDefectless p K).mpr hDef
          exact isZeroDefinable_of_isTame_divisible_not_isTHenselianDivisibleTame
            (valuationSubring K) hTame hDiv hNotDTT
        · exact isZeroDefinable_of_perfectoid_not_isDivisibleValueGroup p K hDiv
      · exact isZeroDefinable_of_perfectoid_not_isDefectless p K hDef
  tfae_have 1 → 3 := by
    intro hRingDef
    by_contra hNor
    push Not at hNor
    rcases hNor with ⟨hDef, hDiv, hDTT⟩
    have hTame : (valuationSubring K).IsTame :=
      (isTame_valuationSubring_iff_isDefectless p K).mpr hDef
    have hne : valuationSubring K ≠ ⊤ :=
      ((ValuationSubring.hasRankOne_iff_ne_top_and_mulArchimedean (valuationSubring K)).mp
        (hasRankOne_and_isNonDiscrete_perfectoid p K).1).1
    exact not_isRingDefinable_of_isTame_divisible_isTHenselianDivisibleTame hne hTame hDiv hDTT
      hRingDef
  tfae_finish

/-- A perfectoid valuation is $\mathcal{L}_{\mathrm{ring}}$-definable with parameters if and only
if it is $\emptyset$-definable without parameters. -/
theorem isRingDefinable_perfectoid_iff_isZeroDefinable (p : ℕ) [Fact p.Prime] (K : Type u)
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsPerfectoidField p K] :
    (valuationSubring K).IsRingDefinable ↔ (valuationSubring K).IsZeroDefinable :=
  (main_theorem_tfae p K).out 1 2

/-- Classification of $\emptyset$-definable perfectoid valuations. -/
theorem isZeroDefinable_perfectoid_iff (p : ℕ) [Fact p.Prime] (K : Type u)
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsPerfectoidField p K] :
    (valuationSubring K).IsZeroDefinable ↔
      (¬ (valuationSubring K).IsDefectless ∨
        ¬ (valuationSubring K).IsDivisibleValueGroup ∨
        ¬ IsTHenselianDivisibleTame (ResidueField (valuationSubring K))) :=
  (main_theorem_tfae p K).out 2 3

/-- **Tilting Equivalence for Arithmetic Definability**: for any perfectoid field `K` at `p`,
definability and $\emptyset$-definability of `valuationSubring K` and of
`valuationSubring (Tilt p K)` are all pairwise equivalent. -/
theorem tilt_definable_tfae (p : ℕ) [Fact p.Prime] (K : Type u)
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsPerfectoidField p K] :
    List.TFAE [
      (valuationSubring K).IsRingDefinable,
      (valuationSubring K).IsZeroDefinable,
      (valuationSubring (Tilt p K)).IsRingDefinable,
      (valuationSubring (Tilt p K)).IsZeroDefinable] := by
  have hCondEq :
      (¬ (valuationSubring (Tilt p K)).IsDefectless ∨
        ¬ (valuationSubring (Tilt p K)).IsDivisibleValueGroup ∨
        ¬ IsTHenselianDivisibleTame (ResidueField (valuationSubring (Tilt p K)))) ↔
      (¬ (valuationSubring K).IsDefectless ∨
        ¬ (valuationSubring K).IsDivisibleValueGroup ∨
        ¬ IsTHenselianDivisibleTame (ResidueField (valuationSubring K))) := by
    rw [tilt_isDefectless_iff p K, tilt_isDivisibleValueGroup_iff p K,
      tilt_isTHenselianDivisibleTame_residueField_iff p K]
  have h12 := isRingDefinable_perfectoid_iff_isZeroDefinable p K
  have h34 := isRingDefinable_perfectoid_iff_isZeroDefinable p (Tilt p K)
  have h24 : (valuationSubring K).IsZeroDefinable ↔
      (valuationSubring (Tilt p K)).IsZeroDefinable := by
    rw [isZeroDefinable_perfectoid_iff p K, isZeroDefinable_perfectoid_iff p (Tilt p K), hCondEq]
  tfae_have 1 ↔ 2 := h12
  tfae_have 3 ↔ 4 := h34
  tfae_have 2 ↔ 4 := h24
  tfae_finish

/-- Parameter-definability of `valuationSubring K` is equivalent to parameter-definability of
`valuationSubring (Tilt p K)`. -/
theorem isRingDefinable_tilt_iff (p : ℕ) [Fact p.Prime] (K : Type u)
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsPerfectoidField p K] :
    (valuationSubring (Tilt p K)).IsRingDefinable ↔ (valuationSubring K).IsRingDefinable :=
  ((tilt_definable_tfae p K).out 3 1)

/-- Parameter-free definability of `valuationSubring K` is equivalent to parameter-free
definability of `valuationSubring (Tilt p K)`. -/
theorem isZeroDefinable_tilt_iff (p : ℕ) [Fact p.Prime] (K : Type u)
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsPerfectoidField p K] :
    (valuationSubring (Tilt p K)).IsZeroDefinable ↔ (valuationSubring K).IsZeroDefinable :=
  ((tilt_definable_tfae p K).out 4 2)

/-! ### 4. Producing and Avoiding Uniformity (`\label{uniform}`, §4) -/

/-- Closed numeral term `1 + ... + 1` (`m` times) in $\mathcal{L}_{\mathrm{ring}}$. -/
private def charTermNat {α : Type*} : ℕ → Language.ring.Term α
  | 0 => 0
  | m + 1 => charTermNat m + 1

private lemma realize_charTermNat {R : Type*} [CommRing R] {α : Type*} (v : α → R) (m : ℕ) :
    @Term.realize Language.ring R (compatibleRingOfRing R).toStructure _ v (charTermNat m) =
      (m : R) := by
  let _ := compatibleRingOfRing R
  have h0 : @Term.realize Language.ring R (compatibleRingOfRing R).toStructure _ v 0 = 0 := by
    simp
  have h1 : @Term.realize Language.ring R (compatibleRingOfRing R).toStructure _ v 1 = 1 := by
    simp
  induction m with
  | zero => rw [charTermNat, h0, Nat.cast_zero]
  | succ m ih =>
    dsimp only [charTermNat]
    have hadd :
        @Term.realize Language.ring R (compatibleRingOfRing R).toStructure _ v
          (charTermNat m + 1) =
        @Term.realize Language.ring R (compatibleRingOfRing R).toStructure _ v (charTermNat m) +
          @Term.realize Language.ring R (compatibleRingOfRing R).toStructure _ v 1 := by
      simp
    rw [hadd, ih, h1, Nat.cast_succ]

/-- Closed quantifier-free $\mathcal{L}_{\mathrm{ring}}$-formula asserting `p = 0`
(`1 + ... + 1 = 0`, `p` times). -/
private def charPFormula (p : ℕ) {α : Type*} : Language.ring.Formula α :=
  BoundedFormula.equal (charTermNat p) 0

private lemma realize_charPFormula_iff {R : Type*} [CommRing R] (p : ℕ) {α : Type*} (v : α → R) :
    @Formula.Realize Language.ring R (compatibleRingOfRing R).toStructure _ (charPFormula p) v ↔
      (p : R) = 0 := by
  let _ := compatibleRingOfRing R
  dsimp only [charPFormula, Formula.Realize, BoundedFormula.Realize]
  have h0 : @Term.realize Language.ring R (compatibleRingOfRing R).toStructure _
      (Sum.elim v (default : Fin 0 → R)) 0 = 0 := by
    simp
  rw [realize_charTermNat, h0]

/-- **Dispelling uniformity from `K` to `Tilt p K`**: for any definable mixed-characteristic
perfectoid field `K` at `p`, there exists an $\mathcal{L}_{\mathrm{ring}}$-formula defining
`valuationSubring K` for some parameter tuple in `K`, while for *every* parameter tuple in
`Tilt p K` it fails to define `valuationSubring (Tilt p K)`. -/
theorem exists_formula_definable_not_tilt (p : ℕ) [Fact p.Prime] (K : Type u)
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsPerfectoidField p K]
    [CharZero K] (hDef : (valuationSubring K).IsRingDefinable) :
    ∃ (n : ℕ) (φ : Language.ring.Formula (Fin 1 ⊕ Fin n)) (c : Fin n → K),
      (∀ x : K, x ∈ valuationSubring K ↔
        @Formula.Realize Language.ring K (compatibleRingOfRing K).toStructure _ φ
          (Sum.elim ![x] c)) ∧
      ∀ c' : Fin n → Tilt p K,
        ¬ (∀ y : Tilt p K, y ∈ valuationSubring (Tilt p K) ↔
          @Formula.Realize Language.ring (Tilt p K) (compatibleRingOfRing (Tilt p K)).toStructure _
            φ (Sum.elim ![y] c')) := by
  rw [ValuationSubring.isRingDefinable_def] at hDef
  obtain ⟨n, ψ, c, hψ⟩ := hDef
  let φ : Language.ring.Formula (Fin 1 ⊕ Fin n) := (charPFormula p).not ⊓ ψ
  have hpK : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hpTilt : (p : Tilt p K) = 0 := CharP.cast_eq_zero (Tilt p K) p
  refine ⟨n, φ, c, fun x ↦ ?_, fun c' hall ↦ ?_⟩
  · let _ := compatibleRingOfRing K
    dsimp only [φ]
    rw [Formula.realize_inf, Formula.realize_not, realize_charPFormula_iff]
    exact ⟨fun hx ↦ ⟨hpK, (hψ x).mp hx⟩, fun h ↦ (hψ x).mpr h.2⟩
  · let _ := compatibleRingOfRing (Tilt p K)
    have h0 := hall 0
    dsimp only [φ] at h0
    rw [Formula.realize_inf, Formula.realize_not, realize_charPFormula_iff] at h0
    exact (h0.mp (valuationSubring (Tilt p K)).zero_mem).1 hpTilt

/-- **Dispelling uniformity from `Tilt p K` to `K`**: for any definable mixed-characteristic
perfectoid field `K` at `p`, there exists an $\mathcal{L}_{\mathrm{ring}}$-formula defining
`valuationSubring (Tilt p K)` for some parameter tuple in `Tilt p K`, while for *every* parameter
tuple in `K` it fails to define `valuationSubring K`. -/
theorem exists_formula_tilt_definable_not_untilt (p : ℕ) [Fact p.Prime] (K : Type u)
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsPerfectoidField p K]
    [CharZero K] (hDef : (valuationSubring K).IsRingDefinable) :
    ∃ (n : ℕ) (φ : Language.ring.Formula (Fin 1 ⊕ Fin n)) (c' : Fin n → Tilt p K),
      (∀ y : Tilt p K, y ∈ valuationSubring (Tilt p K) ↔
        @Formula.Realize Language.ring (Tilt p K) (compatibleRingOfRing (Tilt p K)).toStructure _ φ
          (Sum.elim ![y] c')) ∧
      ∀ c : Fin n → K,
        ¬ (∀ x : K, x ∈ valuationSubring K ↔
          @Formula.Realize Language.ring K (compatibleRingOfRing K).toStructure _ φ
            (Sum.elim ![x] c)) := by
  have hTiltDef : (valuationSubring (Tilt p K)).IsRingDefinable :=
    (isRingDefinable_tilt_iff p K).mpr hDef
  rw [ValuationSubring.isRingDefinable_def] at hTiltDef
  obtain ⟨n, ψ, c', hψ⟩ := hTiltDef
  let φ : Language.ring.Formula (Fin 1 ⊕ Fin n) := charPFormula p ⊓ ψ
  have hpK : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hpTilt : (p : Tilt p K) = 0 := CharP.cast_eq_zero (Tilt p K) p
  refine ⟨n, φ, c', fun y ↦ ?_, fun c hall ↦ ?_⟩
  · let _ := compatibleRingOfRing (Tilt p K)
    dsimp only [φ]
    rw [Formula.realize_inf, realize_charPFormula_iff]
    exact ⟨fun hy ↦ ⟨hpTilt, (hψ y).mp hy⟩, fun h ↦ (hψ y).mpr h.2⟩
  · let _ := compatibleRingOfRing K
    have h0 := hall 0
    dsimp only [φ] at h0
    rw [Formula.realize_inf, realize_charPFormula_iff] at h0
    exact hpK (h0.mp (valuationSubring K).zero_mem).1

/-- **Producing uniformity across `K` and `Tilt p K`**: for any definable mixed-characteristic
perfectoid field `K` at `p`, there exists a single $\mathcal{L}_{\mathrm{ring}}$-formula (in fact
parameter-free, `n = 0`) that simultaneously defines `valuationSubring K` in `K` and
`valuationSubring (Tilt p K)` in `Tilt p K`. -/
theorem exists_common_formula_definable_and_tilt (p : ℕ) [Fact p.Prime] (K : Type u)
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsPerfectoidField p K]
    [CharZero K] (hDef : (valuationSubring K).IsRingDefinable) :
    ∃ (n : ℕ) (φ : Language.ring.Formula (Fin 1 ⊕ Fin n))
      (c : Fin n → K) (c' : Fin n → Tilt p K),
      (∀ x : K, x ∈ valuationSubring K ↔
        @Formula.Realize Language.ring K (compatibleRingOfRing K).toStructure _ φ
          (Sum.elim ![x] c)) ∧
      (∀ y : Tilt p K, y ∈ valuationSubring (Tilt p K) ↔
        @Formula.Realize Language.ring (Tilt p K) (compatibleRingOfRing (Tilt p K)).toStructure _ φ
          (Sum.elim ![y] c')) := by
  have hZeroK : (valuationSubring K).IsZeroDefinable :=
    (isRingDefinable_perfectoid_iff_isZeroDefinable p K).mp hDef
  have hZeroTilt : (valuationSubring (Tilt p K)).IsZeroDefinable :=
    (isZeroDefinable_tilt_iff p K).mpr hZeroK
  rw [ValuationSubring.isZeroDefinable_def] at hZeroK hZeroTilt
  obtain ⟨ψ₁, hψ₁⟩ := hZeroK
  obtain ⟨ψ₂, hψ₂⟩ := hZeroTilt
  let φ : Language.ring.Formula (Fin 1 ⊕ Fin 0) :=
    ((charPFormula p).not ⊓ ψ₁.relabel Sum.inl) ⊔ (charPFormula p ⊓ ψ₂.relabel Sum.inl)
  have hpK : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hpTilt : (p : Tilt p K) = 0 := CharP.cast_eq_zero (Tilt p K) p
  refine ⟨0, φ, Fin.elim0, Fin.elim0, fun x ↦ ?_, fun y ↦ ?_⟩
  · let _ := compatibleRingOfRing K
    dsimp only [φ]
    rw [Formula.realize_sup, Formula.realize_inf, Formula.realize_inf, Formula.realize_not,
      realize_charPFormula_iff, Formula.realize_relabel, Formula.realize_relabel]
    have hcomp : Sum.elim ![x] Fin.elim0 ∘ Sum.inl = ![x] := rfl
    rw [hcomp, ← hψ₁ x]
    exact ⟨fun hx ↦ Or.inl ⟨hpK, hx⟩, fun h ↦ h.elim And.right (fun hbad ↦ False.elim (hpK hbad.1))⟩
  · let _ := compatibleRingOfRing (Tilt p K)
    dsimp only [φ]
    rw [Formula.realize_sup, Formula.realize_inf, Formula.realize_inf, Formula.realize_not,
      realize_charPFormula_iff, Formula.realize_relabel, Formula.realize_relabel]
    have hcomp : Sum.elim ![y] Fin.elim0 ∘ Sum.inl = ![y] := rfl
    rw [hcomp, ← hψ₂ y]
    exact ⟨fun hy ↦ Or.inr ⟨hpTilt, hy⟩,
      fun h ↦ h.elim (fun hbad ↦ False.elim (hbad.1 hpTilt)) And.right⟩

/-- Combined three-part statement on producing and dispelling uniformity between a definable
mixed-characteristic perfectoid field `K` and its tilt `Tilt p K`. -/
theorem uniformity_separation_and_combination (p : ℕ) [Fact p.Prime] (K : Type u)
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsPerfectoidField p K]
    [CharZero K] (hDef : (valuationSubring K).IsRingDefinable) :
    (∃ (n : ℕ) (φ : Language.ring.Formula (Fin 1 ⊕ Fin n)) (c : Fin n → K),
      (∀ x : K, x ∈ valuationSubring K ↔
        @Formula.Realize Language.ring K (compatibleRingOfRing K).toStructure _ φ
          (Sum.elim ![x] c)) ∧
      ∀ c' : Fin n → Tilt p K,
        ¬ (∀ y : Tilt p K, y ∈ valuationSubring (Tilt p K) ↔
          @Formula.Realize Language.ring (Tilt p K) (compatibleRingOfRing (Tilt p K)).toStructure _
            φ (Sum.elim ![y] c'))) ∧
    (∃ (n : ℕ) (φ : Language.ring.Formula (Fin 1 ⊕ Fin n)) (c' : Fin n → Tilt p K),
      (∀ y : Tilt p K, y ∈ valuationSubring (Tilt p K) ↔
        @Formula.Realize Language.ring (Tilt p K) (compatibleRingOfRing (Tilt p K)).toStructure _ φ
          (Sum.elim ![y] c')) ∧
      ∀ c : Fin n → K,
        ¬ (∀ x : K, x ∈ valuationSubring K ↔
          @Formula.Realize Language.ring K (compatibleRingOfRing K).toStructure _ φ
            (Sum.elim ![x] c))) ∧
    (∃ (n : ℕ) (φ : Language.ring.Formula (Fin 1 ⊕ Fin n))
      (c : Fin n → K) (c' : Fin n → Tilt p K),
      (∀ x : K, x ∈ valuationSubring K ↔
        @Formula.Realize Language.ring K (compatibleRingOfRing K).toStructure _ φ
          (Sum.elim ![x] c)) ∧
      (∀ y : Tilt p K, y ∈ valuationSubring (Tilt p K) ↔
        @Formula.Realize Language.ring (Tilt p K) (compatibleRingOfRing (Tilt p K)).toStructure _ φ
          (Sum.elim ![y] c'))) :=
  ⟨exists_formula_definable_not_tilt p K hDef,
    exists_formula_tilt_definable_not_untilt p K hDef,
    exists_common_formula_definable_and_tilt p K hDef⟩

end Papers.arxiv_2605_23466

end
