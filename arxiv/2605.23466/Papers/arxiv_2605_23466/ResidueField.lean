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

public import PaperLib.ModelTheory.Algebra.TameValuedField
public import PaperLib.ModelTheory.Semantics.FirstOrderBeth
public import PaperLib.RingTheory.Henselian.Comparability
public import Papers.arxiv_2605_23466.Defs

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.PurelyInseparable.Basic

/-!
# Definability via Residue Fields (`arXiv:2605.23466v1`, §3.2)

This module formalizes Section 3.2 of `arXiv:2605.23466v1`:

1. Every algebraically closed field is $t$-henselian of divisible-tame type.
2. Ultrapower realization of $t$-henselian fields of divisible-tame type via Keisler–Shelah and
   Łoś (`wine.tex:528-534`).
3. Composition and decomposition stability of tame valuations with divisible value group
   (`\label{lem:dtame-decompose}`, `wine.tex:536-551`).
4. Beth's definability criterion for valued-field theories (`\label{Beth}`, `wine.tex:555-565`).
5. Parameter-free definability of tame valuations with divisible value group whose residue field is
   not $t$-henselian of divisible-tame type (`\label{prop:defnotdtt}`, `wine.tex:568-611`).

## Main declarations

- `isAlgClosed_residueField_of_isAlgClosed`, `isDivisibleValueGroup_of_isAlgClosed`,
  `isTame_of_isAlgClosed`, `isTHenselianDivisibleTame_of_isAlgClosed`.
- `exists_ultrapowerField_tame_divisible_of_isTHenselianDivisibleTame`.
- `isTame_and_isDivisibleValueGroup_comapResidue_iff'`,
  `isTame_and_isDivisibleValueGroup_of_le_iff`.
- `beth_definability_valuedField_iff`.
- `isZeroDefinable_of_isTame_divisible_not_isTHenselianDivisibleTame`.

## Source correspondence

- `wine.tex` (`arXiv:2605.23466v1`):
  - Example 3.3 (`\label{ex:alg-cl->t-hens-dtt}`, `wine.tex:522-526`):
    `isTHenselianDivisibleTame_of_isAlgClosed`.
  - Remark 3.4 (`wine.tex:528-534`):
    `exists_ultrapowerField_tame_divisible_of_isTHenselianDivisibleTame`.
  - Lemma 3.5 (`\label{lem:dtame-decompose}`, `wine.tex:536-551`):
    `isTame_and_isDivisibleValueGroup_comapResidue_iff'`,
    `isTame_and_isDivisibleValueGroup_of_le_iff`.
  - Fact 3.6 (`\label{Beth}`, `wine.tex:555-565`): `beth_definability_valuedField_iff`.
  - Proposition 3.7 (`\label{prop:defnotdtt}`, `wine.tex:568-611`):
    `isZeroDefinable_of_isTame_divisible_not_isTHenselianDivisibleTame`.

## Formalization Notes

None in Section 3.2 (in `Example \ref{ex:alg-cl->t-hens-dtt}`, the statement holds unconditionally
for every algebraically closed field $K$ of arbitrary characteristic; in positive characteristic we
witness $L \equiv K$ via $\mathrm{AlgCl}(K(\!(\mathbb{Z})\!))$ rather than $K(\!(\mathbb{Q})\!)$,
since $K(\!(\mathbb{Q})\!)$ is not Artin–Schreier closed).
-/

public section

noncomputable section

namespace Papers.arxiv_2605_23466

open Filter FirstOrder FirstOrder.Language FirstOrder.ValuedField IsLocalRing Polynomial
open PaperLib.FirstOrder.ValuedField

universe u

/-! ### 1. Valuation Subrings of Algebraically Closed Fields and Example 3.3 -/

/-- Every valuation subring `A` of an algebraically closed field `L` is Henselian. -/
theorem henselianLocalRing_of_isAlgClosed {L : Type u} [Field L] [IsAlgClosed L]
    (A : ValuationSubring L) : HenselianLocalRing A := by
  refine A.henselianLocalRing_of_forall_finite_comap_eq fun M _ _ _ O₁ O₂ h₁ h₂ ↦ ?_
  have hsurj : Function.Surjective (algebraMap L M) :=
    ValuationSubring.algebraMap_surjective_of_isAlgClosed (K := L) (L := M)
  ext y
  obtain ⟨x, rfl⟩ := hsurj y
  change x ∈ O₁.comap (algebraMap L M) ↔ x ∈ O₂.comap (algebraMap L M)
  rw [h₁, h₂]

/-- Every valuation subring `A` of an algebraically closed field `L` has an algebraically closed
residue field. -/
theorem isAlgClosed_residueField_of_isAlgClosed {L : Type u} [Field L] [IsAlgClosed L]
    (A : ValuationSubring L) : IsAlgClosed (ResidueField A) := by
  refine IsAlgClosed.of_exists_root _ fun p hmon hirr ↦ ?_
  have hp_deg_pos : 0 < p.natDegree := hirr.natDegree_pos
  let coeffLift : ℕ → A := fun i ↦ (residue_surjective (p.coeff i)).choose
  have hcoeff : ∀ i : ℕ, residue A (coeffLift i) = p.coeff i :=
    fun i ↦ (residue_surjective (p.coeff i)).choose_spec
  let d := p.natDegree
  let g : A[X] := X ^ d + ∑ i ∈ Finset.range d, C (coeffLift i) * X ^ i
  have hg_deg_lt : (∑ i ∈ Finset.range d, C (coeffLift i) * X ^ i : A[X]).degree <
      (X ^ d : A[X]).degree := by
    rw [degree_X_pow]
    refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe d)).mpr ?_)
    intro i hi
    have hi_lt : i < d := Finset.mem_range.mp hi
    exact (degree_C_mul_X_pow_le i (coeffLift i)).trans_lt (WithBot.coe_lt_coe.mpr hi_lt)
  have hg_mon : g.Monic := (monic_X_pow d).add_of_left hg_deg_lt
  have hg_deg : g.natDegree = d := by
    apply natDegree_eq_of_degree_eq_some
    dsimp only [g]
    rw [degree_add_eq_left_of_degree_lt hg_deg_lt, degree_X_pow]
  have hg_map_res : g.map (residue A) = p := by
    have hp_sum : p = X ^ d + ∑ i ∈ Finset.range d, C (p.coeff i) * X ^ i := by
      conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
      rw [Finset.sum_range_succ, show p.coeff d = 1 from hmon.coeff_natDegree, map_one, one_mul,
        add_comm]
    conv_rhs => rw [hp_sum]
    dsimp only [g]
    rw [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, hcoeff]
  let gL : L[X] := g.map A.subtype
  have hgL_mon : gL.Monic := hg_mon.map A.subtype
  have hgL_deg : gL.degree ≠ 0 := by
    rw [degree_eq_natDegree hgL_mon.ne_zero, hg_mon.natDegree_map, hg_deg]
    exact WithBot.coe_eq_coe.not.mpr hp_deg_pos.ne'
  obtain ⟨x, hx_root⟩ := IsAlgClosed.exists_root gL hgL_deg
  rw [IsRoot.def] at hx_root
  have hxA : x ∈ A := by
    by_contra hx_not
    have hx0 : x ≠ 0 := fun h0 ↦ hx_not (h0 ▸ A.zero_mem)
    have hxi : x⁻¹ ∈ A := (A.mem_or_inv_mem x).resolve_left hx_not
    have hx_gt1 : 1 < A.valuation x := not_le.mp (mt (A.valuation_le_one_iff x).mp hx_not)
    have hxi_lt1 : A.valuation x⁻¹ < 1 := by
      rw [map_inv₀]
      exact (inv_lt_one₀ (zero_lt_one.trans hx_gt1)).mpr hx_gt1
    have hsum : x ^ d + ∑ i ∈ Finset.range d, (coeffLift i : L) * x ^ i = 0 := by
      have hgL_eq : gL = X ^ d + ∑ i ∈ Finset.range d, C (coeffLift i : L) * X ^ i := by
        dsimp only [gL, g]
        rw [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
        rfl
      have heval_sum : ∀ m : ℕ,
          (∑ i ∈ Finset.range m, C (coeffLift i : L) * X ^ i : L[X]).eval x =
            ∑ i ∈ Finset.range m, (coeffLift i : L) * x ^ i := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [Finset.sum_range_succ, eval_add, ihm, eval_mul, eval_C, eval_pow, eval_X,
            Finset.sum_range_succ]
      have hr := hx_root
      rw [hgL_eq, eval_add, eval_pow, eval_X, heval_sum d] at hr
      exact hr
    have h1 : (1 : L) =
        (-∑ i ∈ Finset.range d, (coeffLift i : L) * (x⁻¹) ^ (d - 1 - i)) * x⁻¹ := by
      have hmul := congrArg (fun z : L ↦ z * (x⁻¹) ^ d) hsum
      simp only [zero_mul, add_mul, Finset.sum_mul] at hmul
      have hxd : x ^ d * (x⁻¹) ^ d = 1 := by rw [← mul_pow, mul_inv_cancel₀ hx0, one_pow]
      have hterm : ∀ i ∈ Finset.range d,
          (coeffLift i : L) * x ^ i * (x⁻¹) ^ d =
            (coeffLift i : L) * (x⁻¹) ^ (d - 1 - i) * x⁻¹ := fun i hi ↦ by
        have hid : i + (d - 1 - i) + 1 = d := by have := Finset.mem_range.mp hi; omega
        conv_lhs => rw [← hid, pow_succ, pow_add]
        have hxi_pow : x ^ i * (x⁻¹) ^ i = 1 := by rw [← mul_pow, mul_inv_cancel₀ hx0, one_pow]
        calc
          (coeffLift i : L) * x ^ i * ((x⁻¹) ^ i * (x⁻¹) ^ (d - 1 - i) * x⁻¹)
              = (coeffLift i : L) * (x ^ i * (x⁻¹) ^ i) * (x⁻¹) ^ (d - 1 - i) * x⁻¹ := by ring
          _ = (coeffLift i : L) * (x⁻¹) ^ (d - 1 - i) * x⁻¹ := by rw [hxi_pow, mul_one]
      rw [hxd, Finset.sum_congr rfl hterm, ← Finset.sum_mul] at hmul
      exact (eq_neg_of_add_eq_zero_left hmul).trans (neg_mul _ _).symm
    have hq_mem : (-∑ i ∈ Finset.range d, (coeffLift i : L) * (x⁻¹) ^ (d - 1 - i)) ∈ A :=
      A.toSubring.neg_mem (A.toSubring.sum_mem fun i _ ↦
        A.toSubring.mul_mem (coeffLift i).2 (A.toSubring.pow_mem hxi _))
    have hval1 : A.valuation (1 : L) < 1 := by
      rw [h1, map_mul]
      exact (mul_le_of_le_one_left zero_le ((A.valuation_le_one_iff _).mpr hq_mem)).trans_lt
        hxi_lt1
    rw [map_one] at hval1
    exact lt_irrefl 1 hval1
  let xA : A := ⟨x, hxA⟩
  have hgxA : g.eval xA = 0 := by
    apply Subtype.ext
    have hmap_ev : (g.map A.subtype).eval (A.subtype xA) = A.subtype (g.eval xA) :=
      eval_map_apply A.subtype xA
    exact hmap_ev.symm.trans hx_root
  refine ⟨residue A xA, ?_⟩
  rw [← hg_map_res, eval_map_apply, hgxA, map_zero]

/-- Every valuation subring `A` of an algebraically closed field `L` has a divisible value group. -/
theorem isDivisibleValueGroup_of_isAlgClosed {L : Type u} [Field L] [IsAlgClosed L]
    (A : ValuationSubring L) : A.IsDivisibleValueGroup := by
  rw [ValuationSubring.isDivisibleValueGroup_iff]
  intro n hn g
  obtain ⟨x, hx⟩ := A.valuation_surjective (g : A.ValueGroup)
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [map_zero] at hx
    exact Units.ne_zero g hx.symm
  let P : L[X] := X ^ n - C x
  have hdeg : P.degree ≠ 0 := by
    have hlt : (C x : L[X]).degree < (X ^ n : L[X]).degree := by
      rw [degree_X_pow]
      exact degree_C_le.trans_lt (WithBot.coe_lt_coe.mpr (Nat.pos_of_ne_zero hn))
    dsimp only [P]
    rw [degree_sub_eq_left_of_degree_lt hlt, degree_X_pow]
    exact WithBot.coe_eq_coe.not.mpr hn
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root P hdeg
  have hyn : y ^ n = x := by
    rw [IsRoot.def] at hy
    dsimp only [P] at hy
    rw [eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hy
    exact hy
  have hy0 : y ≠ 0 := fun h0 ↦ hx0 (by rw [← hyn, h0, zero_pow hn])
  refine ⟨Units.mk0 (A.valuation y) (A.valuation.ne_zero_iff.mpr hy0), Units.ext ?_⟩
  rw [Units.val_pow_eq_pow_val, Units.val_mk0, ← map_pow, hyn, hx]

/-- Every valuation subring `A` of an algebraically closed field `L` is tame. -/
theorem isTame_of_isAlgClosed {L : Type u} [Field L] [IsAlgClosed L]
    (A : ValuationSubring L) : A.IsTame := by
  let _ : HenselianLocalRing A := henselianLocalRing_of_isAlgClosed A
  let _ : IsAlgClosed (ResidueField A) := isAlgClosed_residueField_of_isAlgClosed A
  have hdiv : A.IsDivisibleValueGroup := isDivisibleValueGroup_of_isAlgClosed A
  exact ⟨inferInstance, ValuationSubring.isDefectless_of_isAlgClosed A, inferInstance,
    fun p hp _ ↦ hdiv.isPDivisibleValueGroup hp.ne_zero⟩

/-- Every algebraically closed field `K` (of arbitrary characteristic) is $t$-henselian of
divisible-tame type. -/
theorem isTHenselianDivisibleTame_of_isAlgClosed (K : Type u) [Field K] [IsAlgClosed K] :
    IsTHenselianDivisibleTame K := by
  let p := ringChar K
  have _ : CharP K p := ringChar.charP K
  let K₀ : Type u := HahnSeries ℤ K
  let A₀ : ValuationSubring K₀ := (HahnSeries.valuation ℤ K).valuationSubring
  let L : Type u := AlgebraicClosure K₀
  let A : ValuationSubring L := A₀.algebraicExtension L
  have _ : CharP K₀ p :=
    ⟨fun n ↦ by
      rw [← map_natCast (HahnSeries.C : K →+* K₀), map_eq_zero_iff _ HahnSeries.C_injective,
        CharP.cast_eq_zero_iff K p]⟩
  have _ : CharP L p :=
    charP_of_injective_ringHom (algebraMap K₀ L).injective p
  have hKL : RingElemEquiv K L := RingElemEquiv.of_isAlgClosed_same_char p
  have hA_ne : A ≠ ⊤ := by
    intro htop
    have hA₀_ne : A₀ ≠ ⊤ := by
      intro htop₀
      have hmem : HahnSeries.single (-1 : ℤ) (1 : K) ∈ A₀ :=
        htop₀ ▸ ValuationSubring.mem_top _
      have hord : (0 : WithTop ℤ) ≤ (HahnSeries.single (-1 : ℤ) (1 : K)).orderTop :=
        (HahnSeries.mem_valuation_valuationSubring_iff _).mp hmem
      rw [HahnSeries.orderTop_single one_ne_zero] at hord
      have hle : (0 : ℤ) ≤ -1 := WithTop.coe_le_coe.mp hord
      omega
    apply hA₀_ne
    have hcom : A.comap (algebraMap K₀ L) = A₀ := A₀.comap_algebraicExtension (L := L)
    rw [htop] at hcom
    refine hcom.symm.trans ?_
    ext z
    simp
  exact ⟨L, inferInstance, A, hKL, hA_ne, isTame_of_isAlgClosed A,
    isDivisibleValueGroup_of_isAlgClosed A⟩

/-! ### 2. Ultrapower Realization, Composition Stability, and Beth Definability -/

/-- If a field `K` is $t$-henselian of divisible-tame type, then there exists an ultrafilter `U`
such that the ultrapower `UltrapowerField U K` admits a nontrivial tame valuation subring with
divisible value group. -/
theorem exists_ultrapowerField_tame_divisible_of_isTHenselianDivisibleTame
    {K : Type u} [Field K] (h : IsTHenselianDivisibleTame K) :
    ∃ (I : Type u) (U : Ultrafilter I) (W : ValuationSubring (UltrapowerField U K)),
      W ≠ ⊤ ∧ W.IsTame ∧ W.IsDivisibleValueGroup := by
  rcases h with ⟨L, _, B, hKL, hB_ne, hB_tame, hB_div⟩
  obtain ⟨I, U, ⟨φ⟩⟩ :=
    PaperLib.FirstOrder.ValuedField.RingElemEquiv.exists_ultrapowerField_ringEquiv hKL
  let B_U : ValuationSubring (UltrapowerField U L) := ultrapower U B
  have hValEq : ValElemEquiv B B_U := valElemEquiv_ultrapower U B
  have hBU_ne : B_U ≠ ⊤ := (ultrapower_ne_top_iff U B).mpr hB_ne
  have hBU_tame : B_U.IsTame := ValElemEquiv.isTame hValEq hB_tame
  have hBU_div : B_U.IsDivisibleValueGroup := divisible_valueGroup_of_valElemEquiv hValEq hB_div
  let W : ValuationSubring (UltrapowerField U K) := B_U.comap φ.toRingHom
  have hW_ne : W ≠ ⊤ := by
    intro htop
    apply hBU_ne
    ext y
    simp only [ValuationSubring.mem_top, iff_true]
    have hmem : φ.symm y ∈ W := htop ▸ ValuationSubring.mem_top _
    change φ (φ.symm y) ∈ B_U at hmem
    rwa [φ.apply_symm_apply] at hmem
  have hW_tame : W.IsTame :=
    (ValuationSubring.isTame_iff_of_ringEquiv φ (rfl : B_U.comap φ.toRingHom = W)).mpr hBU_tame
  have hW_div : W.IsDivisibleValueGroup :=
    (ValuationSubring.isDivisibleValueGroup_iff_of_ringEquiv φ
      (rfl : B_U.comap φ.toRingHom = W)).mpr hBU_div
  exact ⟨I, U, W, hW_ne, hW_tame, hW_div⟩

/-- Composition stability of tameness with divisible value group: `A.comapResidue B` is tame with
divisible value group if and only if both `A` and `B` are tame with divisible value groups. -/
theorem isTame_and_isDivisibleValueGroup_comapResidue_iff' {K : Type u} [Field K]
    (A : ValuationSubring K) (B : ValuationSubring (ResidueField A)) :
    ((A.comapResidue B).IsTame ∧ (A.comapResidue B).IsDivisibleValueGroup) ↔
      (A.IsTame ∧ A.IsDivisibleValueGroup) ∧ (B.IsTame ∧ B.IsDivisibleValueGroup) :=
  ValuationSubring.isTame_and_isDivisibleValueGroup_comapResidue_iff A B

/-- Decomposition form of composition stability: given a refinement `C ≤ A` (`A` is a coarsening of
`C`), `C` is tame with divisible value group if and only if both `A` and the induced valuation
subring `A.mapResidue C hCA` on `ResidueField A` are tame with divisible value groups. -/
theorem isTame_and_isDivisibleValueGroup_of_le_iff {K : Type u} [Field K]
    {C A : ValuationSubring K} (hCA : C ≤ A) :
    (C.IsTame ∧ C.IsDivisibleValueGroup) ↔
      (A.IsTame ∧ A.IsDivisibleValueGroup) ∧
        ((A.mapResidue C hCA).IsTame ∧ (A.mapResidue C hCA).IsDivisibleValueGroup) := by
  have hcomp : A.comapResidue (A.mapResidue C hCA) = C := A.comapResidue_mapResidue C hCA
  rw [← isTame_and_isDivisibleValueGroup_comapResidue_iff' A (A.mapResidue C hCA), hcomp]

/-- **Beth's definability theorem for valued fields**: for any $\mathcal{L}_{\mathrm{val}}$-theory
`T` extending `Theory.valuedField`, uniqueness of the valuation subring on models of `T` in
`Type u` is equivalent to the existence of a parameter-free $\mathcal{L}_{\mathrm{ring}}$-formula
defining the valuation subring across all models of `T` in `Type u`. -/
theorem beth_definability_valuedField_iff {T : Language.valuedRing.Theory}
    (hvf : Theory.valuedField ⊆ T) :
    (∀ (F : Type u) [Field F] (u₁ u₂ : ValuationSubring F),
      @Theory.Model _ F (valStructure u₁) T →
      @Theory.Model _ F (valStructure u₂) T → u₁ = u₂) ↔
    ∃ ψ : Language.ring.Formula (Fin 1),
      ∀ (F : Type u) [Field F] (u : ValuationSubring F),
        @Theory.Model _ F (valStructure u) T →
        ∀ x : F, x ∈ u ↔
          @Formula.Realize Language.ring F
            (FirstOrder.Ring.compatibleRingOfRing F).toStructure _ ψ ![x] :=
  beth_definability_valuedField hvf

/-! ### 3. Parameter-Free Definability When `Kv` Is Not of Divisible-Tame Type -/

private lemma isAlgClosed_of_perfectField_of_isSepClosed (F : Type u) [Field F] [PerfectField F]
    [IsSepClosed F] : IsAlgClosed F := by
  refine IsAlgClosed.of_exists_root F fun f _ hirr ↦ ?_
  have hsep : f.Separable := PerfectField.separable_of_irreducible hirr
  exact IsSepClosed.exists_root f (degree_pos_of_irreducible hirr).ne' hsep

private lemma eq_of_le_of_tame_divisible_not_dtt {F : Type u} [Field F]
    {u₂ u₁ : ValuationSubring F} (hle : u₂ ≤ u₁)
    (hu₂_tame : u₂.IsTame) (hu₂_div : u₂.IsDivisibleValueGroup)
    (hNotDTT : ¬ IsTHenselianDivisibleTame (ResidueField u₁)) :
    u₁ = u₂ := by
  have hBar :=
    ((isTame_and_isDivisibleValueGroup_of_le_iff hle).mp ⟨hu₂_tame, hu₂_div⟩).2
  let uBar : ValuationSubring (ResidueField u₁) := u₁.mapResidue u₂ hle
  have huBar_top : uBar = ⊤ := by
    by_contra hne
    exact hNotDTT ⟨ResidueField u₁, inferInstance, uBar, RingElemEquiv.refl _, hne, hBar.1, hBar.2⟩
  have hcomp : u₁.comapResidue uBar = u₂ := u₁.comapResidue_mapResidue u₂ hle
  rw [huBar_top, u₁.comapResidue_top] at hcomp
  exact hcomp

/-- **Parameter-free definability from the residue field**: if `(K, A)` is tame with divisible value
group and `ResidueField A` is not $t$-henselian of divisible-tame type, then `A` is
$\emptyset$-definable in $\mathcal{L}_{\mathrm{ring}}$. -/
theorem isZeroDefinable_of_isTame_divisible_not_isTHenselianDivisibleTame {K : Type u} [Field K]
    (A : ValuationSubring K) (hTame : A.IsTame) (hDiv : A.IsDivisibleValueGroup)
    (hNotDTT : ¬ IsTHenselianDivisibleTame (ResidueField A)) :
    A.IsZeroDefinable := by
  refine A.isZeroDefinable_of_unique_valElemEquiv fun F _ u₁ u₂ h₁ h₂ ↦ ?_
  have hu₁_tame : u₁.IsTame := ValElemEquiv.isTame h₁ hTame
  have hu₂_tame : u₂.IsTame := ValElemEquiv.isTame h₂ hTame
  have hu₁_div : u₁.IsDivisibleValueGroup := divisible_valueGroup_of_valElemEquiv h₁ hDiv
  have hu₂_div : u₂.IsDivisibleValueGroup := divisible_valueGroup_of_valElemEquiv h₂ hDiv
  have hRes₁ : RingElemEquiv (ResidueField A) (ResidueField u₁) :=
    residueField_ringElemEquiv_of_valElemEquiv h₁
  have hRes₂ : RingElemEquiv (ResidueField A) (ResidueField u₂) :=
    residueField_ringElemEquiv_of_valElemEquiv h₂
  have hNotDTT₁ : ¬ IsTHenselianDivisibleTame (ResidueField u₁) :=
    fun h ↦ hNotDTT ((isTHenselianDivisibleTame_iff_of_ringElemEquiv hRes₁).mpr h)
  have hNotDTT₂ : ¬ IsTHenselianDivisibleTame (ResidueField u₂) :=
    fun h ↦ hNotDTT ((isTHenselianDivisibleTame_iff_of_ringElemEquiv hRes₂).mpr h)
  let _ : HenselianLocalRing u₁ := hu₁_tame.1
  let _ : HenselianLocalRing u₂ := hu₂_tame.1
  let _ : PerfectField (ResidueField u₁) := hu₁_tame.2.2.1
  have hNotSep₁ : ¬ IsSepClosed (ResidueField u₁) := fun hSep ↦ by
    let _ : IsSepClosed (ResidueField u₁) := hSep
    let _ : IsAlgClosed (ResidueField u₁) :=
      isAlgClosed_of_perfectField_of_isSepClosed (ResidueField u₁)
    exact hNotDTT₁ (isTHenselianDivisibleTame_of_isAlgClosed (ResidueField u₁))
  rcases ValuationSubring.comparable_of_henselian_of_not_isSepClosed_residueField u₁ u₂ hNotSep₁
    with h12 | h21
  · exact (eq_of_le_of_tame_divisible_not_dtt h12 hu₁_tame hu₁_div hNotDTT₂).symm
  · exact eq_of_le_of_tame_divisible_not_dtt h21 hu₂_tame hu₂_div hNotDTT₁

end Papers.arxiv_2605_23466

end
