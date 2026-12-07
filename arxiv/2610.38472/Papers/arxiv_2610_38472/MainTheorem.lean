module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jiaqi Liao, "EKR Results for Cuspidal
Representations of GL_2(q)" ("EKR Results for Some Cuspidal Representations"),
arXiv:2610.38472 (v3), https://arxiv.org/abs/2610.38472. Original paper copyright (c) 2026
Jiaqi Liao, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.RepresentationTheory.Character
public import Papers.arxiv_2610_38472.Case4Spectrum
public import Papers.arxiv_2610_38472.CuspidalModel
public import Papers.arxiv_2610_38472.IntersectingFamilies
public import TauCeti.RepresentationTheory.CharacterTable.GL2.Cuspidal.Irreducible

import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.FieldTheory.Finite.Card
import TauCeti.NumberTheory.LegendreSymbol.AddCharacter

/-!
# Main Erdős–Ko–Rado Theorem for Cuspidal Representations of `GL₂(𝔽_q)`

This module formalizes `Theorem \ref{main}` (`EKR06.tex`, lines
163–172) and provides concrete intended-domain non-vacuity witnesses across all parameter regimes:

1. **Extremal formula `mainMaxSize`**: realizes the three-branch piecewise maximum size
   * `|GL₂(q)| / ℓ` when `2 ∤ ℓ` and `t = 1`;
   * `|GL₂(q)| / (2ℓ)` when `χ(-1) = 1` and either `t = 2` or (`t = 1` and `2 ∣ ℓ`);
   * `|GL₂(q)| / (kℓ(q + 1))` when `χ(-1) = -1`.
2. **Main theorem (`Theorem \ref{main}`)**: proved both via `IsGreatest` and `sSup` on the set of
   cardinalities of `t`-intersecting families (`1 ≤ t < p`, `q = p ^ f` with `p` an odd prime and
   `f ≥ 2`), for any complex representation having cuspidal character
   `TauCeti.GL2CuspidalVirtualCharacter F K χ ψ`, and specialized directly to both
   `cuspidalFuncRep` (`Theorem \ref{cusp}`) and `TauCeti.GL2Cuspidal`.
3. **Intended-domain non-vacuity**: concrete realizations on prime-square fields of order `25`
   (`p = 5`, `f = 2`) and `49` (`p = 7`, `f = 2`) with quadratic extensions and explicit cuspidal
   characters covering all three regimes (including `2 ∤ ℓ` with `ℓ = 3`, `χ(-1) = 1` with
   `t ∈ {1, 2}` and `2 ∣ ℓ`, and `χ(-1) = -1` with `t = 5` and `k = 6 > t`).

## Main declarations

* `Papers.arxiv_2610_38472.mainMaxSize`
* `Papers.arxiv_2610_38472.isGreatest_ncard_isIntersectingFamily_case1`
* `Papers.arxiv_2610_38472.isGreatest_ncard_isIntersectingFamily_case2`
* `Papers.arxiv_2610_38472.isGreatest_ncard_isIntersectingFamily_case3`
* `Papers.arxiv_2610_38472.isGreatest_ncard_isIntersectingFamily`
* `Papers.arxiv_2610_38472.sSup_ncard_isIntersectingFamily`
* `Papers.arxiv_2610_38472.main_theorem_cuspidalFuncRep`
* `Papers.arxiv_2610_38472.main_theorem_gl2Cuspidal`
* `Papers.arxiv_2610_38472.nonVacuity_case1_odd_ell`
* `Papers.arxiv_2610_38472.nonVacuity_case2_even_ell_one`
* `Papers.arxiv_2610_38472.nonVacuity_case2_two`
* `Papers.arxiv_2610_38472.nonVacuity_case3_neg_one`

## Source correspondence

Corresponds to `EKR06.tex` (`arXiv:2610.38472v3`):
* Section 1 (`Theorem \ref{main}`, lines 163–172): all branch upper bounds, matching subgroup
  constructions, and extremal equality.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_38472

/-! ### 1. Piecewise Maximum Formula `mainMaxSize` -/

section MainMaxSizeDefs

/-- Piecewise maximum cardinality formula of `Theorem \ref{main}`:
* `|GL₂(q)| / ℓ` if `¬ Even ℓ` and `t = 1`;
* `|GL₂(q)| / (2ℓ)` if `χ(-1) = 1` and (`t = 2` or (`t = 1` and `Even ℓ`));
* `|GL₂(q)| / (kℓ(q + 1))` if `χ(-1) = -1`. -/
noncomputable def mainMaxSize (F K : Type*) [Field F] [Fintype F] [Field K] [Algebra F K]
    (χ : Kˣ →* ℂˣ) (t : ℕ) : ℕ :=
  if χ (-1) = -1 then
    Nat.card (GL (Fin 2) F) /
      (minDvdThreshold (Fintype.card F) t * charImgCard F K χ * (Fintype.card F + 1))
  else if ¬ Even (charImgCard F K χ) ∧ t = 1 then
    Nat.card (GL (Fin 2) F) / charImgCard F K χ
  else
    Nat.card (GL (Fin 2) F) / (2 * charImgCard F K χ)

/-- Definitional expansion of `mainMaxSize`. -/
theorem mainMaxSize_def (F K : Type*) [Field F] [Fintype F] [Field K] [Algebra F K]
    (χ : Kˣ →* ℂˣ) (t : ℕ) :
    mainMaxSize F K χ t =
      if χ (-1) = -1 then
        Nat.card (GL (Fin 2) F) /
          (minDvdThreshold (Fintype.card F) t * charImgCard F K χ * (Fintype.card F + 1))
      else if ¬ Even (charImgCard F K χ) ∧ t = 1 then
        Nat.card (GL (Fin 2) F) / charImgCard F K χ
      else
        Nat.card (GL (Fin 2) F) / (2 * charImgCard F K χ) := by
  rw [mainMaxSize]

variable {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]

/-- Branch 1 of `mainMaxSize`: `|GL₂(q)| / ℓ` when `2 ∤ ℓ` and `t = 1`. -/
theorem mainMaxSize_of_not_even {χ : Kˣ →* ℂˣ} (hℓ : ¬ Even (charImgCard F K χ))
    {t : ℕ} (ht : t = 1) :
    mainMaxSize F K χ t = Nat.card (GL (Fin 2) F) / charImgCard F K χ := by
  have hne : χ (-1) ≠ -1 := fun hneg ↦ hℓ (even_charImgCard_of_apply_neg_one hneg)
  rw [mainMaxSize_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
    ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hℓ, ht⟩ h)]

/-- Branch 2 of `mainMaxSize`: `|GL₂(q)| / (2ℓ)` when `χ(-1) = 1` and either `t = 2` or
(`t = 1` and `2 ∣ ℓ`). -/
theorem mainMaxSize_of_apply_neg_one_eq_one {χ : Kˣ →* ℂˣ} (hpos : χ (-1) = 1) {t : ℕ}
    (ht : t = 2 ∨ (t = 1 ∧ Even (charImgCard F K χ))) :
    mainMaxSize F K χ t = Nat.card (GL (Fin 2) F) / (2 * charImgCard F K χ) := by
  have hne : χ (-1) ≠ -1 := by
    rw [hpos]; intro h; have := congrArg Units.val h; norm_num at this
  have hnot : ¬ (¬ Even (charImgCard F K χ) ∧ t = 1) := by
    rintro ⟨hℓ, rfl⟩
    rcases ht with h2 | ⟨_, hev⟩
    · exact absurd h2 (by decide)
    · exact hℓ hev
  rw [mainMaxSize_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]

/-- Branch 3 of `mainMaxSize`: `|GL₂(q)| / (kℓ(q + 1))` when `χ(-1) = -1`. -/
theorem mainMaxSize_of_apply_neg_one_eq_neg_one {χ : Kˣ →* ℂˣ} (hneg : χ (-1) = -1) (t : ℕ) :
    mainMaxSize F K χ t = Nat.card (GL (Fin 2) F) /
      (minDvdThreshold (Fintype.card F) t * charImgCard F K χ * (Fintype.card F + 1)) := by
  rw [mainMaxSize_def, ite_eq_left_iff.mpr (fun h ↦ absurd hneg h)]

end MainMaxSizeDefs

/-! ### 2. Branch Extremal Theorems and Main Theorem (`Theorem \ref{main}`) -/

section MainTheoremProofs

private lemma apply_neg_one_eq_one_or_neg_one {K : Type*} [Field K] (χ : Kˣ →* ℂˣ) :
    χ (-1) = 1 ∨ χ (-1) = -1 := by
  have hsq : (χ (-1 : Kˣ) : ℂ) ^ 2 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, neg_one_sq, map_one, Units.val_one]
  exact (sq_eq_one_iff.mp hsq).imp Units.ext Units.ext

private lemma odd_card_and_bounds {F : Type*} [Field F] [Fintype F] {p f t : ℕ}
    (hp : Nat.Prime p) (hp_odd : Odd p) (hf : 2 ≤ f) (hq : Fintype.card F = p ^ f)
    (_ht1 : 1 ≤ t) (htp : t < p) :
    Odd (Fintype.card F) ∧ 3 ≤ p ∧ 2 ≤ Fintype.card F / ringChar F - 1 ∧
      t ≤ Fintype.card F / ringChar F - 1 ∧ 2 ≤ Fintype.card F - 1 ∧ t ≤ Fintype.card F - 1 := by
  have hodd : Odd (Fintype.card F) := hq ▸ hp_odd.pow
  have h2_ne_p : p ≠ 2 := fun h ↦ by subst h; exact Nat.not_odd_iff_even.mpr even_two hp_odd
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hrc : ringChar F = p := ringChar_eq_of_card_eq_pow hp hq
  have hdiv : Fintype.card F / ringChar F = p ^ (f - 1) := by
    conv_lhs => rw [hrc, hq, show f = (f - 1) + 1 by omega, pow_succ, Nat.mul_div_cancel _ hp.pos]
  have hp_le_div : p ≤ Fintype.card F / ringChar F := by
    rw [hdiv]; exact le_self_pow₀ hp.one_lt.le (by omega)
  have hdiv_le : Fintype.card F / ringChar F ≤ Fintype.card F := Nat.div_le_self _ _
  refine ⟨hodd, hp3, by omega, by omega, by omega, by omega⟩

private lemma set_ncard_subgroup_eq {G : Type*} [Group G] (H : Subgroup G) :
    (H : Set G).ncard = Nat.card H :=
  Set.ncard_def (H : Set G)

variable {F K V : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]
  [Algebra.IsQuadraticExtension F K] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- **Branch 1 of `Theorem \ref{main}`**: for `q = p ^ f` (`p` odd prime, `f ≥ 2`), `2 ∤ ℓ`,
`t = 1`, and a cuspidal representation `ρ`, the maximum cardinality of a `1`-intersecting subset
of `GL₂(q)` is `|GL₂(q)| / ℓ` (attained by `subgroupK1`). -/
theorem isGreatest_ncard_isIntersectingFamily_case1 {p f : ℕ} (hp : Nat.Prime p)
    (hp_odd : Odd p) (hf : 2 ≤ f) (hq : Fintype.card F = p ^ f)
    {χ : Kˣ →* ℂˣ} (hχ : IsCuspidalChar F K χ) (hℓ : ¬ Even (charImgCard F K χ))
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {ρ : Representation ℂ (GL (Fin 2) F) V}
    (hchar : ρ.character = (TauCeti.GL2CuspidalVirtualCharacter F K χ ψ).1) :
    IsGreatest {n : ℕ | ∃ S : Set (GL (Fin 2) F), IsIntersectingFamily ρ 1 S ∧ S.ncard = n}
      (Nat.card (GL (Fin 2) F) / charImgCard F K χ) := by
  let _ : DecidableEq F := Classical.decEq F
  rw [Nat.card_eq_fintype_card (α := GL (Fin 2) F)]
  obtain ⟨hodd, _, hq_div2, _, _, _⟩ :=
    odd_card_and_bounds hp hp_odd hf hq le_rfl (lt_of_lt_of_le (by decide : 1 < 2) hp.two_le)
  have hq_div1 : 1 ≤ Fintype.card F / ringChar F - 1 := by omega
  refine ⟨⟨(subgroupK1 F K χ : Set (GL (Fin 2) F)),
    isIntersectingFamily_subgroupK1 hodd hℓ hχ hq_div1 hψ hchar, ?_⟩, ?_⟩
  · rw [set_ncard_subgroup_eq, card_subgroupK1]
  · rintro _ ⟨S, hS, rfl⟩
    exact card_le_case1 hchar hS

/-- **Branch 2 of `Theorem \ref{main}`**: for `q = p ^ f` (`p` odd prime, `f ≥ 2`),
`χ(-1) = 1`, either `t = 2` or (`t = 1` and `2 ∣ ℓ`), and a cuspidal representation `ρ`, the
maximum cardinality of a `t`-intersecting subset of `GL₂(q)` is `|GL₂(q)| / (2ℓ)` (attained by
`subgroupK2`). -/
theorem isGreatest_ncard_isIntersectingFamily_case2 {p f t : ℕ} (hp : Nat.Prime p)
    (hp_odd : Odd p) (hf : 2 ≤ f) (hq : Fintype.card F = p ^ f)
    {χ : Kˣ →* ℂˣ} (hχ : IsCuspidalChar F K χ) (hpos : χ (-1) = 1)
    (ht : t = 2 ∨ (t = 1 ∧ Even (charImgCard F K χ)))
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {ρ : Representation ℂ (GL (Fin 2) F) V}
    (hchar : ρ.character = (TauCeti.GL2CuspidalVirtualCharacter F K χ ψ).1) :
    IsGreatest {n : ℕ | ∃ S : Set (GL (Fin 2) F), IsIntersectingFamily ρ t S ∧ S.ncard = n}
      (Nat.card (GL (Fin 2) F) / (2 * charImgCard F K χ)) := by
  let _ : DecidableEq F := Classical.decEq F
  rw [Nat.card_eq_fintype_card (α := GL (Fin 2) F)]
  have ht1 : 1 ≤ t := by rcases ht with rfl | ⟨rfl, _⟩ <;> decide
  have htp : t < p := by
    have h2 : p ≠ 2 := fun h ↦ by subst h; exact Nat.not_odd_iff_even.mpr even_two hp_odd
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    rcases ht with rfl | ⟨rfl, _⟩ <;> omega
  obtain ⟨hodd, _, hq_div2, _, hqm1_2, _⟩ :=
    odd_card_and_bounds hp hp_odd hf hq ht1 htp
  have hK2 : IsIntersectingFamily ρ 2 (subgroupK2 F K χ : Set (GL (Fin 2) F)) :=
    isIntersectingFamily_subgroupK2 hodd hpos hχ hq_div2 hψ hchar
  rcases ht with rfl | ⟨rfl, hℓ_even⟩
  · refine ⟨⟨(subgroupK2 F K χ : Set (GL (Fin 2) F)), hK2, ?_⟩, ?_⟩
    · rw [set_ncard_subgroup_eq, card_subgroupK2 hodd hpos]
    · rintro _ ⟨S, hS, rfl⟩
      exact card_le_case3 hqm1_2 hchar hS
  · refine ⟨⟨(subgroupK2 F K χ : Set (GL (Fin 2) F)),
      isIntersectingFamily_one_of_two hK2, ?_⟩, ?_⟩
    · rw [set_ncard_subgroup_eq, card_subgroupK2 hodd hpos]
    · rintro _ ⟨S, hS, rfl⟩
      exact card_le_case2 hodd hℓ_even hχ hchar hS

/-- **Branch 3 of `Theorem \ref{main}`**: for `q = p ^ f` (`p` odd prime, `f ≥ 2`), `1 ≤ t < p`,
`χ(-1) = -1`, and a cuspidal representation `ρ`, the maximum cardinality of a `t`-intersecting
subset of `GL₂(q)` is `|GL₂(q)| / (kℓ(q + 1))` (attained by `subgroupBorelInter`). -/
theorem isGreatest_ncard_isIntersectingFamily_case3 {p f t : ℕ} (hp : Nat.Prime p)
    (hp_odd : Odd p) (hf : 2 ≤ f) (hq : Fintype.card F = p ^ f) (ht1 : 1 ≤ t) (htp : t < p)
    {χ : Kˣ →* ℂˣ} (hneg : χ (-1) = -1)
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {ρ : Representation ℂ (GL (Fin 2) F) V}
    (hchar : ρ.character = (TauCeti.GL2CuspidalVirtualCharacter F K χ ψ).1) :
    IsGreatest {n : ℕ | ∃ S : Set (GL (Fin 2) F), IsIntersectingFamily ρ t S ∧ S.ncard = n}
      (Nat.card (GL (Fin 2) F) /
        (minDvdThreshold (Fintype.card F) t * charImgCard F K χ * (Fintype.card F + 1))) := by
  let _ : DecidableEq F := Classical.decEq F
  rw [Nat.card_eq_fintype_card (α := GL (Fin 2) F)]
  obtain ⟨hodd, _, _, ht_div, _, ht_qm1⟩ :=
    odd_card_and_bounds hp hp_odd hf hq ht1 htp
  obtain ⟨htk, hk_dvd⟩ := minDvdThreshold_mem (Fintype.card F) t ht_qm1
  refine ⟨⟨(subgroupBorelInter F K χ (minDvdThreshold (Fintype.card F) t) : Set (GL (Fin 2) F)),
    isIntersectingFamily_subgroupBorelInter htk hk_dvd ht_div hψ hchar, ?_⟩, ?_⟩
  · rw [set_ncard_subgroup_eq, card_subgroupBorelInter χ hk_dvd]
  · rintro _ ⟨S, hS, rfl⟩
    exact card_le_case4 hodd hneg ht1 ht_qm1 hψ hchar hS

/-- **Main theorem (`Theorem \ref{main}`)**: unified `IsGreatest` formulation for any complex
representation `ρ` with cuspidal character `TauCeti.GL2CuspidalVirtualCharacter F K χ ψ`, under
the paper's parameter regimes `χ(-1) = -1` or `t ≤ 2`. -/
theorem isGreatest_ncard_isIntersectingFamily {p f t : ℕ} (hp : Nat.Prime p)
    (hp_odd : Odd p) (hf : 2 ≤ f) (hq : Fintype.card F = p ^ f) (ht1 : 1 ≤ t) (htp : t < p)
    {χ : Kˣ →* ℂˣ} (hχ : IsCuspidalChar F K χ) (hreg : χ (-1) = -1 ∨ t ≤ 2)
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {ρ : Representation ℂ (GL (Fin 2) F) V}
    (hchar : ρ.character = (TauCeti.GL2CuspidalVirtualCharacter F K χ ψ).1) :
    IsGreatest {n : ℕ | ∃ S : Set (GL (Fin 2) F), IsIntersectingFamily ρ t S ∧ S.ncard = n}
      (mainMaxSize F K χ t) := by
  rcases apply_neg_one_eq_one_or_neg_one χ with hpos | hneg
  · have ht12 : t = 1 ∨ t = 2 := by
      rcases hreg with hneg | ht2
      · exfalso
        have : (1 : ℂ) = -1 := by
          simpa using congrArg Units.val (hpos.symm.trans hneg)
        norm_num at this
      · omega
    rcases ht12 with rfl | rfl
    · by_cases hℓ : Even (charImgCard F K χ)
      · rw [mainMaxSize_of_apply_neg_one_eq_one hpos (Or.inr ⟨rfl, hℓ⟩)]
        exact isGreatest_ncard_isIntersectingFamily_case2 hp hp_odd hf hq hχ hpos
          (Or.inr ⟨rfl, hℓ⟩) hψ hchar
      · rw [mainMaxSize_of_not_even hℓ rfl]
        exact isGreatest_ncard_isIntersectingFamily_case1 hp hp_odd hf hq hχ hℓ hψ hchar
    · rw [mainMaxSize_of_apply_neg_one_eq_one hpos (Or.inl rfl)]
      exact isGreatest_ncard_isIntersectingFamily_case2 hp hp_odd hf hq hχ hpos
        (Or.inl rfl) hψ hchar
  · rw [mainMaxSize_of_apply_neg_one_eq_neg_one hneg t]
    exact isGreatest_ncard_isIntersectingFamily_case3 hp hp_odd hf hq ht1 htp hneg hψ hchar

/-- **Main theorem (`Theorem \ref{main}`, `sSup` form)**: `sSup` of cardinalities of
`t`-intersecting families equals `mainMaxSize F K χ t`. -/
theorem sSup_ncard_isIntersectingFamily {p f t : ℕ} (hp : Nat.Prime p)
    (hp_odd : Odd p) (hf : 2 ≤ f) (hq : Fintype.card F = p ^ f) (ht1 : 1 ≤ t) (htp : t < p)
    {χ : Kˣ →* ℂˣ} (hχ : IsCuspidalChar F K χ) (hreg : χ (-1) = -1 ∨ t ≤ 2)
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {ρ : Representation ℂ (GL (Fin 2) F) V}
    (hchar : ρ.character = (TauCeti.GL2CuspidalVirtualCharacter F K χ ψ).1) :
    sSup {n : ℕ | ∃ S : Set (GL (Fin 2) F), IsIntersectingFamily ρ t S ∧ S.ncard = n} =
      mainMaxSize F K χ t :=
  (isGreatest_ncard_isIntersectingFamily hp hp_odd hf hq ht1 htp hχ hreg hψ hchar).csSup_eq

/-- **Main theorem (`Theorem \ref{main}`) for `cuspidalFuncRep`**: exact maximum size of a
`t`-intersecting subset of `GL₂(q)` acting on the explicit function-space cuspidal representation
`cuspidalFuncRep F K ψ χ hψ` (`Theorem \ref{cusp}`). -/
theorem main_theorem_cuspidalFuncRep {p f t : ℕ} (hp : Nat.Prime p)
    (hp_odd : Odd p) (hf : 2 ≤ f) (hq : Fintype.card F = p ^ f) (ht1 : 1 ≤ t) (htp : t < p)
    {χ : Kˣ →* ℂˣ} (hχ : IsCuspidalChar F K χ) (hreg : χ (-1) = -1 ∨ t ≤ 2)
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) :
    IsGreatest
      {n : ℕ | ∃ S : Set (GL (Fin 2) F),
        IsIntersectingFamily (cuspidalFuncRep F K ψ χ hψ) t S ∧ S.ncard = n}
      (mainMaxSize F K χ t) :=
  isGreatest_ncard_isIntersectingFamily hp hp_odd hf hq ht1 htp hχ hreg hψ
    (character_cuspidalFuncRep hψ hχ)

/-- **Main theorem (`Theorem \ref{main}`) for `TauCeti.GL2Cuspidal`**: exact maximum size of a
`t`-intersecting subset of `GL₂(q)` acting on `TauCeti.GL2Cuspidal`. -/
theorem main_theorem_gl2Cuspidal {p f t : ℕ} (hp : Nat.Prime p)
    (hp_odd : Odd p) (hf : 2 ≤ f) (hq : Fintype.card F = p ^ f) (ht1 : 1 ≤ t) (htp : t < p)
    {χ : Kˣ →* ℂˣ} (hχ : IsCuspidalChar F K χ) (hreg : χ (-1) = -1 ∨ t ≤ 2) :
    IsGreatest
      {n : ℕ | ∃ S : Set (GL (Fin 2) F),
        IsIntersectingFamily
          (TauCeti.GL2Cuspidal (F := F) (E := K) χ
            ((isCuspidalChar_iff_pow_card_ne χ).mp hχ)).ρ t S ∧
        S.ncard = n}
      (mainMaxSize F K χ t) :=
  isGreatest_ncard_isIntersectingFamily hp hp_odd hf hq ht1 htp hχ hreg
    (AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive F).ne_one
    (TauCeti.character_GL2Cuspidal χ ((isCuspidalChar_iff_pow_card_ne χ).mp hχ))

end MainTheoremProofs

/-! ### 3. Intended-Domain Joint Non-Vacuity Witnesses -/

section NonVacuity

private lemma irreducible_X_sq_sub_C {F : Type*} [Field F] {a : F} (ha : ¬ IsSquare a) :
    Irreducible (Polynomial.X ^ 2 - Polynomial.C a) := by
  have hnat : (Polynomial.X ^ 2 - Polynomial.C a).natDegree = 2 := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt] <;> simp
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    (by rw [hnat]; decide) fun x hx ↦ ?_
  rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, sub_eq_zero] at hx
  exact ha ⟨x, by simpa [sq, eq_comm] using hx⟩

private lemma exists_quadratic_extension_of_odd.{u} {F : Type u} [Field F] [Fintype F]
    (hodd : Odd (Fintype.card F)) :
    ∃ (K : Type u) (_ : Field K) (_ : Algebra F K), Algebra.IsQuadraticExtension F K := by
  have hchar : ringChar F ≠ 2 := TauCeti.FiniteField.ringChar_ne_two_of_odd_card
    ((Nat.card_eq_fintype_card (α := F)).symm ▸ hodd)
  obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare hchar
  have : Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C a)) := ⟨irreducible_X_sq_sub_C ha⟩
  let f : Polynomial F := Polynomial.X ^ 2 - Polynomial.C a
  have hf_monic : f.Monic := by
    refine Polynomial.monic_X_pow_sub_C a (by decide : 2 ≠ 0)
  let K := AdjoinRoot f
  have hdeg : f.natDegree = 2 := by
    dsimp only [f]; rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt] <;> simp
  have hfin : Module.finrank F K = 2 := by
    rw [(AdjoinRoot.powerBasis hf_monic.ne_zero).finrank, AdjoinRoot.powerBasis_dim, hdeg]
  exact ⟨K, inferInstance, inferInstance, ⟨hfin⟩⟩

private lemma exists_cuspidal_char_of_param {F K : Type*} [Field F] [Fintype F]
    [Field K] [Algebra F K] [Algebra.IsQuadraticExtension F K]
    (hodd : Odd (Fintype.card F)) (r : ℕ) (hr : ¬ Fintype.card F + 1 ∣ r) :
    ∃ χ : Kˣ →* ℂˣ,
      IsCuspidalChar F K χ ∧
      charImgCard F K χ = (Fintype.card F - 1) / Nat.gcd r (Fintype.card F - 1) ∧
      χ (-1) = if Even r then 1 else -1 := by
  classical
  have : Finite K := Module.finite_of_finite F
  obtain ⟨ω, ε, hω, hε, hωε⟩ := exists_compatible_gens (F := F) (K := K)
  have hq1 : 1 < Fintype.card F := Fintype.one_lt_card
  have hq_pos : 0 < Fintype.card F := Fintype.card_pos
  let N := Fintype.card F ^ 2 - 1
  have hN_pos : 0 < N := Nat.sub_pos_of_lt (by nlinarith)
  have hω_ord : orderOf ω = N := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hω, Nat.card_units, natCard_quadratic_eq_sq F K]
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))
  have hζ_prim : IsPrimitiveRoot ζ N := Complex.isPrimitiveRoot_exp N hN_pos.ne'
  have hζ_ne0 : ζ ≠ 0 := Complex.exp_ne_zero _
  let u : ℂˣ := Units.mk0 ζ hζ_ne0
  have hu_prim : IsPrimitiveRoot u N := by
    rw [IsPrimitiveRoot.iff_def] at hζ_prim ⊢
    exact ⟨Units.ext (by simpa [u] using hζ_prim.1),
      fun l hl ↦ hζ_prim.2 l (by simpa [u] using congrArg Units.val hl)⟩
  have hu_ord : orderOf u = N := hu_prim.eq_orderOf.symm
  have hu_N : u ^ N = 1 := hu_prim.pow_eq_one
  let χ : Kˣ →* ℂˣ :=
    { toFun := fun z ↦ u ^ (r * TauCeti.cyclicLog ω hω z)
      map_one' := by
        have hlog1 : TauCeti.cyclicLog ω hω 1 = 0 := by
          simpa using TauCeti.cyclicLog_pow ω hω 0
        rw [hlog1, mul_zero, pow_zero]
      map_mul' := fun x y ↦ by
        rw [TauCeti.cyclicLog_mul, hω_ord, ← pow_add, ← mul_add]
        conv_lhs => rw [← pow_mod_orderOf, hu_ord, Nat.mul_mod_mod, ← hu_ord, pow_mod_orderOf] }
  have hχ_pow : ∀ k : ℕ, χ (ω ^ k) = u ^ (r * k) := fun k ↦ by
    dsimp only [χ]
    rw [MonoidHom.coe_mk, OneHom.coe_mk, TauCeti.cyclicLog_pow, hω_ord]
    conv_lhs => rw [← pow_mod_orderOf, hu_ord, Nat.mul_mod_mod, ← hu_ord, pow_mod_orderOf]
  have hcusp : IsCuspidalChar F K χ := by
    rw [isCuspidalChar_iff_pow_card_ne]
    intro heq
    have hωq := DFunLike.congr_fun heq ω
    rw [MonoidHom.comp_apply, powMonoidHom_apply] at hωq
    conv_rhs at hωq => rw [← pow_one ω]
    rw [hχ_pow (Fintype.card F), hχ_pow 1, mul_one] at hωq
    have hmul_eq : u ^ r * u ^ (r * (Fintype.card F - 1)) = u ^ r * 1 := by
      rw [← pow_add, show r + r * (Fintype.card F - 1) = r * Fintype.card F by
        rw [← mul_one_add, add_comm, Nat.sub_add_cancel hq1.le], hωq, mul_one]
    have hpow1 : u ^ (r * (Fintype.card F - 1)) = 1 := mul_left_cancel hmul_eq
    have hdvd : N ∣ r * (Fintype.card F - 1) := by
      rw [← hu_ord]; exact orderOf_dvd_iff_pow_eq_one.mpr hpow1
    have hN_eq : N = (Fintype.card F + 1) * (Fintype.card F - 1) := by
      dsimp only [N]; zify [hq1.le, Nat.one_le_pow 2 _ hq_pos]; ring
    rw [hN_eq] at hdvd
    exact hr (Nat.dvd_of_mul_dvd_mul_right (Nat.sub_pos_of_lt hq1) hdvd)
  have hℓ_eq : charImgCard F K χ = (Fintype.card F - 1) / Nat.gcd r (Fintype.card F - 1) := by
    let ψ := χ.comp (Units.map (algebraMap F K : F →* K))
    have hrange : ψ.range = Subgroup.zpowers (ψ ε) := le_antisymm
      (fun _ ⟨y, hy⟩ ↦ let ⟨k, hk⟩ := hε y; ⟨k, by rw [← hy, ← hk, map_zpow]⟩)
      (Subgroup.zpowers_le.mpr ⟨ε, rfl⟩)
    rw [charImgCard_def, hrange, Nat.card_zpowers]
    change orderOf (χ (Units.map (algebraMap F K : F →* K) ε)) = _
    rw [hωε, hχ_pow, orderOf_pow' u (fun h ↦ by
      rcases mul_eq_zero.mp h with rfl | hq0
      · exact hr (dvd_zero _)
      · omega), hu_ord]
    have hN_eq : N = (Fintype.card F - 1) * (Fintype.card F + 1) := by
      dsimp only [N]; zify [hq1.le, Nat.one_le_pow 2 _ hq_pos]; ring
    rw [hN_eq, Nat.gcd_mul_right, Nat.gcd_comm]
    exact Nat.mul_div_mul_right _ _ (Nat.succ_pos _)
  have hneg1_eq : χ (-1) = if Even r then 1 else -1 := by
    have h2N : 2 ∣ N := by
      have h2q1 : 2 ∣ Fintype.card F + 1 := by obtain ⟨k, hk⟩ := hodd; exact ⟨k + 1, by omega⟩
      have hN_eq : N = (Fintype.card F - 1) * (Fintype.card F + 1) := by
        dsimp only [N]; zify [hq1.le, Nat.one_le_pow 2 _ hq_pos]; ring
      exact hN_eq ▸ dvd_mul_of_dvd_right h2q1 _
    have hω_half : ω ^ (N / 2) = -1 := by
      have hne : ω ^ (N / 2) ≠ 1 := fun h1 ↦ by
        have hd : orderOf ω ∣ N / 2 := orderOf_dvd_iff_pow_eq_one.mpr h1
        rw [hω_ord] at hd
        have := Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hN_pos h2N) two_pos) hd
        omega
      have hsq : (ω ^ (N / 2) : K) ^ 2 = 1 := by
        simpa [Units.val_pow_eq_pow_val] using congrArg Units.val
          (by rw [← pow_mul, Nat.div_mul_cancel h2N, ← hω_ord, pow_orderOf_eq_one] :
            (ω ^ (N / 2)) ^ 2 = 1)
      exact (sq_eq_one_iff.mp hsq).resolve_left (fun h ↦ hne (Units.ext h)) |> Units.ext
    have hu_half : u ^ (N / 2) = -1 := by
      have hne : u ^ (N / 2) ≠ 1 := fun h1 ↦ by
        have hd : orderOf u ∣ N / 2 := orderOf_dvd_iff_pow_eq_one.mpr h1
        rw [hu_ord] at hd
        have := Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hN_pos h2N) two_pos) hd
        omega
      have hsq : (u ^ (N / 2) : ℂ) ^ 2 = 1 := by
        simpa [Units.val_pow_eq_pow_val] using congrArg Units.val
          (by rw [← pow_mul, Nat.div_mul_cancel h2N, hu_N] : (u ^ (N / 2)) ^ 2 = 1)
      exact (sq_eq_one_iff.mp hsq).resolve_left (fun h ↦ hne (Units.ext h)) |> Units.ext
    rw [← hω_half, hχ_pow, mul_comm r (N / 2), pow_mul, hu_half, neg_one_pow_eq_ite]
  exact ⟨χ, hcusp, hℓ_eq, hneg1_eq⟩

private lemma exists_prime_sq_cuspidal_char {p : ℕ} (hp : Nat.Prime p) (hp_odd : Odd p)
    (r : ℕ) (hr : ¬ p ^ 2 + 1 ∣ r) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (K : Type) (_ : Field K) (_ : Algebra F K)
      (_ : Algebra.IsQuadraticExtension F K) (χ : Kˣ →* ℂˣ) (hχ : IsCuspidalChar F K χ)
      (ψ : AddChar F ℂ) (hψ : ψ ≠ 1),
      Fintype.card F = p ^ 2 ∧
      charImgCard F K χ = (p ^ 2 - 1) / Nat.gcd r (p ^ 2 - 1) ∧
      χ (-1) = (if Even r then 1 else -1) ∧
      ∀ {t : ℕ}, 1 ≤ t → t < p → (χ (-1) = -1 ∨ t ≤ 2) →
        IsGreatest {n : ℕ | ∃ S : Set (GL (Fin 2) F),
          IsIntersectingFamily (cuspidalFuncRep F K ψ χ hψ) t S ∧ S.ncard = n}
          (mainMaxSize F K χ t) ∧
        IsGreatest {n : ℕ | ∃ S : Set (GL (Fin 2) F),
          IsIntersectingFamily
            (TauCeti.GL2Cuspidal (F := F) (E := K) χ
              ((isCuspidalChar_iff_pow_card_ne χ).mp hχ)).ρ t S ∧ S.ncard = n}
          (mainMaxSize F K χ t) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fintype (GaloisField p 2) := Fintype.ofFinite (GaloisField p 2)
  have hcard : Fintype.card (GaloisField p 2) = p ^ 2 := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p 2 (by decide)
  have hodd : Odd (Fintype.card (GaloisField p 2)) := hcard ▸ hp_odd.pow
  obtain ⟨K, _, _, hqext⟩ := exists_quadratic_extension_of_odd hodd
  obtain ⟨χ, hcusp, hℓ_eq, hneg1⟩ :=
    exists_cuspidal_char_of_param (F := GaloisField p 2) (K := K) hodd r (hcard ▸ hr)
  let ψ := AddChar.FiniteField.primitiveChar_to_Complex (GaloisField p 2)
  have hψ : ψ ≠ 1 := (AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive _).ne_one
  refine ⟨GaloisField p 2, inferInstance, inferInstance, K, inferInstance, inferInstance, hqext,
    χ, hcusp, ψ, hψ, hcard, hcard ▸ hℓ_eq, hneg1, fun ht1 htp hreg ↦ ⟨?_, ?_⟩⟩
  · exact main_theorem_cuspidalFuncRep hp hp_odd le_rfl hcard ht1 htp hcusp hreg hψ
  · exact main_theorem_gl2Cuspidal hp hp_odd le_rfl hcard ht1 htp hcusp hreg

/-- **Intended-domain non-vacuity (Case 1, `2 ∤ ℓ`, `t = 1`, `ℓ = 3 > 1`)**: `Theorem \ref{main}`
is inhabited on a field `F` of cardinality `5 ^ 2 = 25` with `ℓ = 3` (`¬ Even ℓ`) and
`mainMaxSize = |GL₂(25)| / 3` on `cuspidalFuncRep`. -/
theorem nonVacuity_case1_odd_ell :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (K : Type) (_ : Field K) (_ : Algebra F K)
      (_ : Algebra.IsQuadraticExtension F K) (χ : Kˣ →* ℂˣ) (_ : IsCuspidalChar F K χ)
      (ψ : AddChar F ℂ) (hψ : ψ ≠ 1),
      Fintype.card F = 5 ^ 2 ∧
      ¬ Even (charImgCard F K χ) ∧
      charImgCard F K χ = 3 ∧
      mainMaxSize F K χ 1 = Nat.card (GL (Fin 2) F) / 3 ∧
      IsGreatest {n : ℕ | ∃ S : Set (GL (Fin 2) F),
        IsIntersectingFamily (cuspidalFuncRep F K ψ χ hψ) 1 S ∧ S.ncard = n}
        (Nat.card (GL (Fin 2) F) / 3) := by
  obtain ⟨F, _, _, K, _, _, hqext, χ, hcusp, ψ, hψ, hcard, hℓ_eq, _, hmain⟩ :=
    exists_prime_sq_cuspidal_char (by decide : Nat.Prime 5) (by decide : Odd 5) 8 (by decide)
  have hℓ3 : charImgCard F K χ = 3 := by rw [hℓ_eq]; decide
  have hℓ_not_even : ¬ Even (charImgCard F K χ) := by rw [hℓ3]; decide
  have hsz : mainMaxSize F K χ 1 = Nat.card (GL (Fin 2) F) / 3 := by
    rw [mainMaxSize_of_not_even hℓ_not_even rfl, hℓ3]
  refine ⟨F, inferInstance, inferInstance, K, inferInstance, inferInstance, hqext,
    χ, hcusp, ψ, hψ, hcard, hℓ_not_even, hℓ3, hsz, ?_⟩
  rw [← hsz]
  exact (hmain le_rfl (by decide) (Or.inr (by decide))).1

/-- **Intended-domain non-vacuity (Case 2a, `χ(-1) = 1`, `t = 1`, `2 ∣ ℓ`, `ℓ = 12`)**:
inhabited on a field `F` of cardinality `5 ^ 2 = 25` with `ℓ = 12` and
`mainMaxSize = |GL₂(25)| / 24`. -/
theorem nonVacuity_case2_even_ell_one :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (K : Type) (_ : Field K) (_ : Algebra F K)
      (_ : Algebra.IsQuadraticExtension F K) (χ : Kˣ →* ℂˣ) (_ : IsCuspidalChar F K χ)
      (ψ : AddChar F ℂ) (hψ : ψ ≠ 1),
      Fintype.card F = 5 ^ 2 ∧
      χ (-1) = 1 ∧
      Even (charImgCard F K χ) ∧
      charImgCard F K χ = 12 ∧
      mainMaxSize F K χ 1 = Nat.card (GL (Fin 2) F) / 24 ∧
      IsGreatest {n : ℕ | ∃ S : Set (GL (Fin 2) F),
        IsIntersectingFamily (cuspidalFuncRep F K ψ χ hψ) 1 S ∧ S.ncard = n}
        (Nat.card (GL (Fin 2) F) / 24) := by
  obtain ⟨F, _, _, K, _, _, hqext, χ, hcusp, ψ, hψ, hcard, hℓ_eq, hneg1, hmain⟩ :=
    exists_prime_sq_cuspidal_char (by decide : Nat.Prime 5) (by decide : Odd 5) 2 (by decide)
  have hℓ12 : charImgCard F K χ = 12 := by rw [hℓ_eq]; decide
  have hℓ_even : Even (charImgCard F K χ) := by rw [hℓ12]; decide
  have hpos : χ (-1) = 1 := by simpa [show Even 2 by decide] using hneg1
  have hsz : mainMaxSize F K χ 1 = Nat.card (GL (Fin 2) F) / 24 := by
    rw [mainMaxSize_of_apply_neg_one_eq_one hpos (Or.inr ⟨rfl, hℓ_even⟩), hℓ12]
  refine ⟨F, inferInstance, inferInstance, K, inferInstance, inferInstance, hqext,
    χ, hcusp, ψ, hψ, hcard, hpos, hℓ_even, hℓ12, hsz, ?_⟩
  rw [← hsz]
  exact (hmain le_rfl (by decide) (Or.inr (by decide))).1

/-- **Intended-domain non-vacuity (Case 2b, `χ(-1) = 1`, `t = 2`)**: inhabited on a field `F`
of cardinality `5 ^ 2 = 25` with `ℓ = 12` and `mainMaxSize = |GL₂(25)| / 24`. -/
theorem nonVacuity_case2_two :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (K : Type) (_ : Field K) (_ : Algebra F K)
      (_ : Algebra.IsQuadraticExtension F K) (χ : Kˣ →* ℂˣ) (_ : IsCuspidalChar F K χ)
      (ψ : AddChar F ℂ) (hψ : ψ ≠ 1),
      Fintype.card F = 5 ^ 2 ∧
      χ (-1) = 1 ∧
      charImgCard F K χ = 12 ∧
      mainMaxSize F K χ 2 = Nat.card (GL (Fin 2) F) / 24 ∧
      IsGreatest {n : ℕ | ∃ S : Set (GL (Fin 2) F),
        IsIntersectingFamily (cuspidalFuncRep F K ψ χ hψ) 2 S ∧ S.ncard = n}
        (Nat.card (GL (Fin 2) F) / 24) := by
  obtain ⟨F, _, _, K, _, _, hqext, χ, hcusp, ψ, hψ, hcard, hℓ_eq, hneg1, hmain⟩ :=
    exists_prime_sq_cuspidal_char (by decide : Nat.Prime 5) (by decide : Odd 5) 2 (by decide)
  have hℓ12 : charImgCard F K χ = 12 := by rw [hℓ_eq]; decide
  have hpos : χ (-1) = 1 := by simpa [show Even 2 by decide] using hneg1
  have hsz : mainMaxSize F K χ 2 = Nat.card (GL (Fin 2) F) / 24 := by
    rw [mainMaxSize_of_apply_neg_one_eq_one hpos (Or.inl rfl), hℓ12]
  refine ⟨F, inferInstance, inferInstance, K, inferInstance, inferInstance, hqext,
    χ, hcusp, ψ, hψ, hcard, hpos, hℓ12, hsz, ?_⟩
  rw [← hsz]
  exact (hmain (by decide) (by decide) (Or.inr (by decide))).1

/-- **Intended-domain non-vacuity (Case 3, `χ(-1) = -1`, `t = 5 < 7`, `k = 6 > t`)**: inhabited
on a field `F` of cardinality `7 ^ 2 = 49` with `ℓ = 48`, `minDvdThreshold 49 5 = 6`, and
`mainMaxSize = |GL₂(49)| / (6 * 48 * 50)` on `TauCeti.GL2Cuspidal`. -/
theorem nonVacuity_case3_neg_one :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (K : Type) (_ : Field K) (_ : Algebra F K)
      (_ : Algebra.IsQuadraticExtension F K) (χ : Kˣ →* ℂˣ) (hχ : IsCuspidalChar F K χ),
      Fintype.card F = 7 ^ 2 ∧
      χ (-1) = -1 ∧
      charImgCard F K χ = 48 ∧
      minDvdThreshold (Fintype.card F) 5 = 6 ∧
      mainMaxSize F K χ 5 = Nat.card (GL (Fin 2) F) / (6 * 48 * 50) ∧
      IsGreatest {n : ℕ | ∃ S : Set (GL (Fin 2) F),
        IsIntersectingFamily
          (TauCeti.GL2Cuspidal (F := F) (E := K) χ
            ((isCuspidalChar_iff_pow_card_ne χ).mp hχ)).ρ 5 S ∧ S.ncard = n}
        (Nat.card (GL (Fin 2) F) / (6 * 48 * 50)) := by
  obtain ⟨F, _, _, K, _, _, hqext, χ, hcusp, _, _, hcard, hℓ_eq, hneg1, hmain⟩ :=
    exists_prime_sq_cuspidal_char (by decide : Nat.Prime 7) (by decide : Odd 7) 1 (by decide)
  have hℓ48 : charImgCard F K χ = 48 := by rw [hℓ_eq]; decide
  have hneg : χ (-1) = -1 := by simpa [show ¬ Even 1 by decide] using hneg1
  have hk6 : minDvdThreshold (Fintype.card F) 5 = 6 := by
    rw [hcard, minDvdThreshold_def]
    apply le_antisymm
    · exact Nat.sInf_le ⟨by decide, by decide⟩
    · refine le_csInf ⟨6, by decide, by decide⟩ ?_
      rintro k' ⟨hk5, hk_dvd⟩
      by_contra hlt
      have hk5_eq : k' = 5 := by omega
      subst hk5_eq
      exact absurd hk_dvd (by decide)
  have hsz : mainMaxSize F K χ 5 = Nat.card (GL (Fin 2) F) / (6 * 48 * 50) := by
    rw [mainMaxSize_of_apply_neg_one_eq_neg_one hneg 5, hk6, hℓ48, hcard,
      show 7 ^ 2 + 1 = 50 by decide]
  refine ⟨F, inferInstance, inferInstance, K, inferInstance, inferInstance, hqext,
    χ, hcusp, hcard, hneg, hℓ48, hk6, hsz, ?_⟩
  rw [← hsz]
  exact (hmain (by decide) (by decide) (Or.inl hneg)).2

end NonVacuity

end Papers.arxiv_2610_38472
