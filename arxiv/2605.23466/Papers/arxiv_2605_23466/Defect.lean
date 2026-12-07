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

public import PaperLib.ModelTheory.Algebra.DefectDefinability
public import PaperLib.RingTheory.Perfectoid.TiltField

import PaperLib.ModelTheory.Algebra.FiniteExtensionInterpretation
import Papers.arxiv_2605_23466.Defs
import Mathlib.FieldTheory.PrimitiveElement

/-!
# Definability via Defect (`arXiv:2605.23466v1`, §3.3)

Formalization of Section 3.3 of `arXiv:2605.23466v1`: definable Henselian coarsenings from
independent defect (`exists_coarsening_of_isIndependentDefect`, Theorem 3.9), canonical
$p$-Henselian refinement (`canonicalPHenselian_le_of_rank_le_one'`, Claim 1), and $\emptyset$-
and parameter-definability of non-defectless rank-one / perfectoid valuations
(`isZeroDefinable_of_not_isDefectless_rankOne`, `isZeroDefinable_of_perfectoid_not_isDefectless`,
`isRingDefinable_of_perfectoid_not_isDefectless`, Theorem 3.10 and Corollary 3.8),
eliminating parameters directly via
`PaperLib.ValuationSubring.isZeroDefinable_of_finiteExt_coarsening`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_23466

open FirstOrder FirstOrder.Language FirstOrder.Ring FirstOrder.ValuedField IsLocalRing
open PaperLib PerfectoidField Polynomial TauCeti.Perfectoid
open scoped IntermediateField

universe u

/-- **Definable Henselian coarsening from independent defect**: if `(K, A)` is a Henselian valued
field admitting a degree-`p` Galois extension `L = K(θ)` with independent defect, then `K`
admits a nontrivial Henselian coarsening `W` of `A` defined by a formula evaluated at the
coefficients of `minpoly K θ` (strengthening Theorem 3.9 by omitting the redundant residue
characteristic and `p`-th root-of-unity assumptions). -/
theorem exists_coarsening_of_isIndependentDefect {p : ℕ} [Fact p.Prime] {K L : Type u}
    [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    (A : ValuationSubring K) [HenselianLocalRing A]
    (hIndep : A.IsIndependentDefect (A.algebraicExtension L)
      (A.comap_algebraicExtension (L := L)) p)
    {θ : L} (hPrim : IntermediateField.adjoin K ({θ} : Set L) = ⊤) :
    ∃ (φ : Language.ring.Formula (Fin 1 ⊕ Fin p)) (W : ValuationSubring K),
      A ≤ W ∧ W ≠ ⊤ ∧ HenselianLocalRing W ∧
      ∀ x : K, x ∈ W ↔
        @Formula.Realize Language.ring K (compatibleRingOfRing K).toStructure _ φ
          (Sum.elim ![x] (fun i : Fin p ↦ (minpoly K θ).coeff (i : ℕ))) :=
  PaperLib.ValuationSubring.exists_formula_coarsening_of_isIndependentDefect A hIndep hPrim

/-- If `F` admits a degree-`p` Galois extension (`ValuationSubring.HasDegreePGaloisExt F p`), `U`
is a Henselian valuation subring of `F` with `U = ⊤ ∨ U.HasRankOne`, and `V` is a canonical
`p`-Henselian valuation subring of `F`, then `V ≤ U`. -/
theorem canonicalPHenselian_le_of_rank_le_one' {F : Type u} [Field F] {p : ℕ}
    {V U : ValuationSubring F} [HenselianLocalRing U]
    (hGal : _root_.ValuationSubring.HasDegreePGaloisExt F p) (hRank : U = ⊤ ∨ U.HasRankOne)
    (hCanon : V.IsCanonicalPHenselian p) :
    V ≤ U :=
  PaperLib.ValuationSubring.canonicalPHenselian_le_of_rank_le_one hGal hRank hCanon

/-- **Parameter-free definability of non-defectless rank-one valuations**: let `(K, A)` be a
non-defectless rank-one Henselian valued field with `CharP (ResidueField A) p` (`p` prime) such
that either `K` is perfect of characteristic `p` or `K` has characteristic `0` with `A / (p)`
semi-perfect. Then `A` is $\emptyset$-definable in $\mathcal{L}_{\mathrm{ring}}$. -/
theorem isZeroDefinable_of_not_isDefectless_rankOne {p : ℕ} [Fact p.Prime] {K : Type u} [Field K]
    (A : ValuationSubring K) [HenselianLocalRing A] [CharP (ResidueField A) p]
    (hRank : A.HasRankOne) (hNotDef : ¬ A.IsDefectless)
    (hDeep : (CharP K p ∧ PerfectField K) ∨
      (CharZero K ∧ ∀ a : A, ∃ b : A, (p : A) ∣ a - b ^ p)) :
    A.IsZeroDefinable := by
  by_cases hAlg : IsAlgClosed (ResidueField A)
  · let _ : IsAlgClosed (ResidueField A) := hAlg
    exact PaperLib.ValuationSubring.isZeroDefinable_of_not_isDefectless_isAlgClosed
      A hRank hNotDef hDeep
  · obtain ⟨K', _, _, _, _, hRootZeta, _, L, _, _, _, _, hIndep⟩ :=
      PaperLib.ValuationSubring.exists_finite_indepDefect_degP_extension A hRank hNotDef hDeep
    obtain ⟨α, hPrimK'⟩ := Field.exists_primitive_element K K'
    let A' : ValuationSubring K' := A.algebraicExtension K'
    have hA'_comap : A'.comap (algebraMap K K') = A := A.comap_algebraicExtension (L := K')
    let _ : HenselianLocalRing A' := A.henselianLocalRing_of_comap_eq hA'_comap
    have _ : A.valuation.HasExtension A'.valuation :=
      _root_.ValuationSubring.hasExtension_of_comap_eq hA'_comap
    let _ : CharP (ResidueField A') p :=
      charP_of_injective_ringHom (algebraMap (ResidueField A) (ResidueField A')).injective p
    have hGalK' : _root_.ValuationSubring.HasDegreePGaloisExt K' p :=
      ⟨L, inferInstance, inferInstance, inferInstance, inferInstance,
        ((_root_.ValuationSubring.isIndependentDefect_iff).mp hIndep).2.1⟩
    have _ : Algebra.IsSeparable K' L := IsGalois.to_isSeparable
    obtain ⟨θ, hPrimL⟩ := Field.exists_primitive_element K' L
    obtain ⟨φ, W', hA'W', hW'_ne, _, hφW'⟩ :=
      PaperLib.ValuationSubring.exists_formula_coarsening_of_isIndependentDefect
        A' hIndep hPrimL
    let c' : Fin p → K' := fun i ↦ (minpoly K' θ).coeff (i : ℕ)
    have hCharOrRoots : CharP K p ∨ ∃ ζ : K', IsPrimitiveRoot ζ p :=
      hDeep.imp (fun h ↦ h.1) (fun h ↦ hRootZeta h.1)
    exact PaperLib.ValuationSubring.isZeroDefinable_of_finiteExt_coarsening
      A hRank hPrimK' hGalK' hCharOrRoots W' hA'W' hW'_ne ⟨p, φ, c', hφW'⟩

private lemma deep_ramification_dichotomy_perfectoid (p : ℕ) [Fact p.Prime] (K : Type u)
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsPerfectoidField p K] :
    (CharP K p ∧ PerfectField K) ∨
      (CharZero K ∧ ∀ a : valuationSubring K,
        ∃ b : valuationSubring K, (p : valuationSubring K) ∣ a - b ^ p) := by
  have hp : p.Prime := Fact.out
  by_cases hp0 : (p : K) = 0
  · left
    let _ : CharP K p := (CharP.charP_iff_prime_eq_zero hp).mpr hp0
    have hpV : (p : valuationSubring K) = 0 := Subtype.ext (by change (p : K) = 0; exact hp0)
    have hpow (y : K) (hy : y ∈ valuationSubring K) : ∃ b : K, b ^ p = y := by
      obtain ⟨b, _, hbc⟩ := exists_dvd_sub_pow_valuationSubring p K ⟨y, hy⟩
      rw [hpV, zero_mul, sub_eq_zero] at hbc; exact ⟨(b : K), (congrArg Subtype.val hbc).symm⟩
    have hsurj : Function.Surjective (fun x : K ↦ x ^ p) := fun x ↦ by
      by_cases hx0 : x = 0
      · exact ⟨0, by dsimp only; rw [hx0, zero_pow hp.ne_zero]⟩
      · rcases (valuationSubring K).mem_or_inv_mem x with hx | hxi
        · exact hpow x hx
        · obtain ⟨b, hbp⟩ := hpow x⁻¹ hxi
          exact ⟨b⁻¹, by dsimp only; rw [inv_pow, hbp, inv_inv]⟩
    let _ : PerfectRing K p := PerfectRing.ofSurjective K p hsurj
    exact ⟨inferInstance, PerfectRing.toPerfectField K p⟩
  · right
    let q := ringChar K
    have hqK : CharP K q := ringChar.charP K
    rcases CharP.char_is_prime_or_zero K q with hq_prime | hq0
    · exfalso
      have hqV : (q : valuationSubring K) = 0 :=
        Subtype.ext (by change (q : K) = 0; exact CharP.cast_eq_zero K q)
      have hqRes : (q : ResidueField (valuationSubring K)) = 0 := by
        simpa [hqV] using (map_natCast (residue (valuationSubring K)) q).symm
      have _ : CharP (ResidueField (valuationSubring K)) p := charP_residueField p K
      have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_prime).mp
        ((CharP.cast_eq_zero_iff (ResidueField (valuationSubring K)) p q).mp hqRes)
      exact hp0 (hpq ▸ CharP.cast_eq_zero K q)
    · have _ : CharP K 0 := hq0 ▸ hqK; have _ : CharZero K := CharP.charP_to_charZero K
      exact ⟨inferInstance, exists_dvd_sub_pow_valuationSubring p K⟩

/-- **Parameter-free definability of non-defectless perfectoid valuations**: if `K` is a perfectoid
field at `p` that is not defectless, then `valuationSubring K` is $\emptyset$-definable in
$\mathcal{L}_{\mathrm{ring}}$. -/
theorem isZeroDefinable_of_perfectoid_not_isDefectless (p : ℕ) [Fact p.Prime] (K : Type u)
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsPerfectoidField p K]
    (hNotDef : ¬ (valuationSubring K).IsDefectless) : (valuationSubring K).IsZeroDefinable := by
  let _ : HenselianLocalRing (valuationSubring K) := henselianLocalRing_valuationSubring K
  let _ : CharP (ResidueField (valuationSubring K)) p := charP_residueField p K
  exact isZeroDefinable_of_not_isDefectless_rankOne (valuationSubring K)
    (ValuationSubring.hasRankOne_iff.mpr (rankOne_valuationSubring K)) hNotDef
    (deep_ramification_dichotomy_perfectoid p K)

/-- **Definability of non-defectless perfectoid valuations**: if `K` is a perfectoid field at `p`
that is not defectless, then `valuationSubring K` is $\mathcal{L}_{\mathrm{ring}}$-definable. -/
theorem isRingDefinable_of_perfectoid_not_isDefectless (p : ℕ) [Fact p.Prime] (K : Type u)
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsPerfectoidField p K]
    (hNotDef : ¬ (valuationSubring K).IsDefectless) : (valuationSubring K).IsRingDefinable :=
  (isZeroDefinable_of_perfectoid_not_isDefectless p K hNotDef).isRingDefinable

end Papers.arxiv_2605_23466

end
