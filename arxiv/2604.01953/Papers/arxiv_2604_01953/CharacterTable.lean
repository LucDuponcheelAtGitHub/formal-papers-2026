module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jiaqi Liao, Guiying Yan, "An Erdős-Ko-Rado result for some principal series representations",
arXiv:2604.01953 (v2), https://arxiv.org/abs/2604.01953. Original paper copyright (c) 2026 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2604_01953.Conjugacy
public import Papers.arxiv_2604_01953.Derangements
public import TauCeti.RepresentationTheory.CharacterTable.GL2.Table

import TauCeti.Algebra.Group.Units.Basic
import TauCeti.NumberTheory.LegendreSymbol.AddCharacter
import TauCeti.RepresentationTheory.CharacterTable.GL2.Boundary
import TauCeti.RepresentationTheory.CharacterTable.GL2.CharacterValues
import TauCeti.RepresentationTheory.CharacterTable.GL2.Cuspidal.Basic
import TauCeti.RepresentationTheory.CharacterTable.GL2.Linear
import TauCeti.RepresentationTheory.CharacterTable.GL2.PrincipalSeries.CharacterValues

/-!
# Character Table, Derangement Classes, and Sum Domains of $\mathrm{GL}_2(q)$

This module formalizes the character-table parametrization, character-sum domains, and
derangement conjugacy classes from Section 4.3 of the paper:

1. **Exhaustion and character table of $\mathrm{GL}_2(q)$**: parametrization of every
   `TauCeti.GL2CharacterParam F (Kq F ε)` by integer parameters `(r, s)` with `muChar` and
   `lambdaChar`, together with Table 12.5(I)–(IV) on the four normal forms `c1`, `c2`, `c3`, `c4`.
2. **Character-sum domains and sums (`Definition \ref{derangement_conjugacy_class}`)**: the sets
   `cSet` ($C$), `dSet` ($D$), `eSet` ($E$) and sums `sigmaC` ($\sigma_C$), `sigmaD` ($\sigma_D$),
   `sigmaE1` ($\sigma_E^{(1)}$), and `sigmaE2` ($\sigma_E^{(2)}$).
3. **Derangement conjugacy classes $\mathfrak{C}_1, \mathfrak{C}_2, \mathfrak{C}_3,
   \mathfrak{C}_4$**: `derangementClass1`..`derangementClass4`, their conjugation invariance,
   inverse closure, avoidance of `1`, pairwise disjointness, and exact partition of
   `derangementSet (principalSeriesRep F hε (m : ℤ) 0) 1`.

## Main declarations

- `Papers.«arxiv-2604.01953».exists_eq_muChar`, `Papers.«arxiv-2604.01953».exists_eq_lambdaChar`,
  `Papers.«arxiv-2604.01953».lambdaChar_comp_pow_ne_iff`,
  `Papers.«arxiv-2604.01953».exists_gl2CharacterParam_eq`.
- `Papers.«arxiv-2604.01953».classFunction_linear_c1`..`classFunction_cuspidal_c4`.
- `Papers.«arxiv-2604.01953».cFinset`, `Papers.«arxiv-2604.01953».cSet`,
  `Papers.«arxiv-2604.01953».dFinset`, `Papers.«arxiv-2604.01953».dSet`,
  `Papers.«arxiv-2604.01953».eFinset`, `Papers.«arxiv-2604.01953».eSet`,
  `Papers.«arxiv-2604.01953».sigmaC`, `Papers.«arxiv-2604.01953».sigmaD`,
  `Papers.«arxiv-2604.01953».sigmaD_symm`, `Papers.«arxiv-2604.01953».sigmaE1`,
  `Papers.«arxiv-2604.01953».sigmaE2`.
- `Papers.«arxiv-2604.01953».derangementClass1`,
  `Papers.«arxiv-2604.01953».derangementClass2`,
  `Papers.«arxiv-2604.01953».derangementClass3`,
  `Papers.«arxiv-2604.01953».derangementClass4`,
  `Papers.«arxiv-2604.01953».derangementClass_union_eq_derangementSet`.

## Source correspondence

- `EPS260402.tex` (`arXiv:2604.01953v2`):
  - Section 4.3, unnumbered Theorem (Table 12.5(I)–(IV) character table, lines 519–542).
  - Section 4.3, Definition `\label{derangement_conjugacy_class}` and families $\mathfrak{C}_i$
    (lines 544–565).
-/

@[expose] public section

namespace Papers.arxiv_2604_01953

open scoped BigOperators

section CharacterTableAndExhaustion

private lemma exists_pow_eq_of_cyclic_root {G : Type*} [Group G] [Finite G]
    {g : G} (hg : ∀ x : G, x ∈ Subgroup.zpowers g) {n : ℕ} (hn_pos : 0 < n)
    (hord : orderOf g = n) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) (χ : G →* ℂˣ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧
      ∀ x : G, (χ x : ℂ) = ζ ^ ((k : ℤ) * (TauCeti.cyclicLog g hg x : ℤ)) := by
  have hg_pow : (χ g : ℂ) ^ n = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, ← hord, pow_orderOf_eq_one, map_one, Units.val_one]
  have : NeZero n := ⟨hn_pos.ne'⟩
  obtain ⟨i, hi_lt, hi_eq⟩ := hζ.eq_pow_of_pow_eq_one hg_pow
  let k := if i = 0 then n else i
  have hk_ge : 1 ≤ k := by dsimp [k]; split_ifs <;> omega
  have hk_le : k ≤ n := by dsimp [k]; split_ifs <;> omega
  have hk_val : (χ g : ℂ) = ζ ^ k := by
    dsimp [k]
    split_ifs with hi0
    · subst hi0; rw [pow_zero] at hi_eq; rw [← hi_eq, hζ.pow_eq_one]
    · exact hi_eq.symm
  refine ⟨k, hk_ge, hk_le, fun x ↦ ?_⟩
  conv_lhs => rw [← TauCeti.pow_cyclicLog g hg x, map_pow, Units.val_pow_eq_pow_val, hk_val,
    ← pow_mul]
  rw [← zpow_natCast]
  push_cast
  rfl

/-- Every multiplicative character `α : Fˣ →* ℂˣ` equals `muChar F hε r` for some integer `r`
with `1 ≤ r ≤ |F| - 1`. -/
theorem exists_eq_muChar {F : Type*} [Field F] [Fintype F] {ε : Fˣ}
    (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) (α : Fˣ →* ℂˣ) :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ Fintype.card F - 1 ∧ α = muChar F hε r := by
  have h1 : 1 < Fintype.card F := Fintype.one_lt_card
  obtain ⟨r, hr1, hr2, hr_eq⟩ := exists_pow_eq_of_cyclic_root hε (by omega)
    (orderOf_generator_units hε) (isPrimitiveRoot_zeta F) α
  refine ⟨r, hr1, hr2, MonoidHom.ext fun x ↦ Units.ext ?_⟩
  rw [hr_eq x, coe_muChar_apply]

/-- Every multiplicative character `θ : (Kq F ε)ˣ →* ℂˣ` equals `lambdaChar F ε hω r` for some
integer `r` with `1 ≤ r ≤ |F|² - 1`. -/
theorem exists_eq_lambdaChar {F : Type*} [Field F] [Fintype F] {ε : Fˣ}
    {ω : (Kq F ε)ˣ} (hω : ∀ z : (Kq F ε)ˣ, z ∈ Subgroup.zpowers ω)
    [Fact (¬ IsSquare (ε : F))] (θ : (Kq F ε)ˣ →* ℂˣ) :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ Fintype.card F ^ 2 - 1 ∧ θ = lambdaChar F ε hω r := by
  have h1 : 1 < Fintype.card F := Fintype.one_lt_card
  have hsq : 1 < Fintype.card F ^ 2 := by nlinarith
  have hpos : 0 < Fintype.card F ^ 2 - 1 := by omega
  obtain ⟨r, hr1, hr2, hr_eq⟩ := exists_pow_eq_of_cyclic_root hω hpos
    (orderOf_generator_kq_units hω) (isPrimitiveRoot_xi F) θ
  refine ⟨r, hr1, hr2, MonoidHom.ext fun z ↦ Units.ext ?_⟩
  rw [hr_eq z, coe_lambdaChar_apply]

/-- Compatibility characterization of cuspidal characters: `(λ_r)^q ≠ λ_r` if and only if
`¬ (q + 1) ∣ r`. -/
theorem lambdaChar_comp_pow_ne_iff {F : Type*} [Field F] [Fintype F] {ε : Fˣ}
    {ω : (Kq F ε)ˣ} (hω : ∀ z : (Kq F ε)ˣ, z ∈ Subgroup.zpowers ω)
    [Fact (¬ IsSquare (ε : F))] (r : ℤ) :
    (lambdaChar F ε hω r).comp (powMonoidHom (Fintype.card F)) ≠ lambdaChar F ε hω r ↔
      ¬ ((Fintype.card F : ℤ) + 1 ∣ r) := by
  have h1 : 1 < Fintype.card F := Fintype.one_lt_card
  have hq1_pos : (0 : ℤ) < (Fintype.card F : ℤ) - 1 := by omega
  have heq : (lambdaChar F ε hω r).comp (powMonoidHom (Fintype.card F)) =
      lambdaChar F ε hω r ↔ ((Fintype.card F : ℤ) + 1 ∣ r) := by
    constructor
    · intro h
      have hω_eq := congrArg (fun χ : (Kq F ε)ˣ →* ℂˣ ↦ (χ ω : ℂ)) h
      simp only [MonoidHom.comp_apply, powMonoidHom_apply, coe_lambdaChar_generator] at hω_eq
      rw [← zpow_natCast, coe_lambdaChar_zpow] at hω_eq
      have hdiv_pow : xi F ^ (r * ((Fintype.card F : ℤ) - 1)) = 1 := by
        have hnz : xi F ^ r ≠ 0 := zpow_ne_zero r (xi_ne_zero F)
        rw [mul_sub, mul_one, zpow_sub₀ (xi_ne_zero F), hω_eq, div_self hnz]
      rw [(isPrimitiveRoot_xi F).zpow_eq_one_iff_dvd] at hdiv_pow
      have hsq : ((Fintype.card F ^ 2 - 1 : ℕ) : ℤ) =
          ((Fintype.card F : ℤ) - 1) * ((Fintype.card F : ℤ) + 1) := by
        zify [show 1 ≤ Fintype.card F ^ 2 by nlinarith]
        ring
      rw [hsq, mul_comm r] at hdiv_pow
      exact (Int.mul_dvd_mul_iff_left hq1_pos.ne').mp hdiv_pow
    · rintro ⟨k, hk⟩
      ext z
      rw [MonoidHom.comp_apply, powMonoidHom_apply, map_pow, Units.val_pow_eq_pow_val,
        coe_lambdaChar_apply, ← zpow_natCast, ← zpow_mul]
      have hsq : ((Fintype.card F ^ 2 - 1 : ℕ) : ℤ) =
          ((Fintype.card F : ℤ) - 1) * ((Fintype.card F : ℤ) + 1) := by
        zify [show 1 ≤ Fintype.card F ^ 2 by nlinarith]
        ring
      have hexp : r * (TauCeti.cyclicLog ω hω z : ℤ) * (Fintype.card F : ℤ) =
          r * (TauCeti.cyclicLog ω hω z : ℤ) +
            ((Fintype.card F ^ 2 - 1 : ℕ) : ℤ) * (k * (TauCeti.cyclicLog ω hω z : ℤ)) := by
        rw [hsq]
        linear_combination ((Fintype.card F : ℤ) - 1) * (TauCeti.cyclicLog ω hω z : ℤ) * hk
      rw [hexp, zpow_add₀ (xi_ne_zero F), zpow_mul (xi F) ((Fintype.card F ^ 2 - 1 : ℕ) : ℤ),
        zpow_natCast, (isPrimitiveRoot_xi F).pow_eq_one, one_zpow, mul_one]
  exact heq.not

/-- Complete exhaustion of `TauCeti.GL2CharacterParam F (Kq F ε)` by integer parameters `(r, s)` in
the canonical linear, Steinberg-twist, principal-series, and cuspidal index ranges. -/
theorem exists_gl2CharacterParam_eq (F : Type) [Field F] [Fintype F] {ε : Fˣ}
    [Fact (¬ IsSquare (ε : F))] (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε)
    {ω : (Kq F ε)ˣ} (hω : ∀ z : (Kq F ε)ˣ, z ∈ Subgroup.zpowers ω)
    (p : TauCeti.GL2CharacterParam F (Kq F ε)) :
    (∃ r : ℕ, 1 ≤ r ∧ r ≤ Fintype.card F - 1 ∧
        p = TauCeti.GL2CharacterParam.linear (muChar F hε r)) ∨
      (∃ r : ℕ, 1 ≤ r ∧ r ≤ Fintype.card F - 1 ∧
        p = TauCeti.GL2CharacterParam.steinbergTwist (muChar F hε r)) ∨
      (∃ (r s : ℕ) (h : ¬ s(muChar F hε (r : ℤ), muChar F hε (s : ℤ)).IsDiag),
        1 ≤ r ∧ r < s ∧ s ≤ Fintype.card F - 1 ∧
        p = TauCeti.GL2CharacterParam.principalSeries
          s(muChar F hε (r : ℤ), muChar F hε (s : ℤ)) h) ∨
      (∃ (r : ℕ)
        (hr : (lambdaChar F ε hω (r : ℤ)).comp (powMonoidHom (Fintype.card F)) ≠
          lambdaChar F ε hω (r : ℤ)),
        1 ≤ r ∧ r ≤ Fintype.card F ^ 2 - 1 ∧ ¬ (Fintype.card F + 1 ∣ r) ∧
        p = TauCeti.GL2CharacterParam.cuspidal ⟦⟨lambdaChar F ε hω (r : ℤ), hr⟩⟧) := by
  rcases p with α | α | ⟨s, hs⟩ | o
  · obtain ⟨r, hr1, hr2, rfl⟩ := exists_eq_muChar hε α
    exact Or.inl ⟨r, hr1, hr2, rfl⟩
  · obtain ⟨r, hr1, hr2, rfl⟩ := exists_eq_muChar hε α
    exact Or.inr (Or.inl ⟨r, hr1, hr2, rfl⟩)
  · induction s using Sym2.ind with
    | _ α β =>
      obtain ⟨r₁, hr₁1, hr₁2, rfl⟩ := exists_eq_muChar hε α
      obtain ⟨s₁, hs₁1, hs₁2, rfl⟩ := exists_eq_muChar hε β
      have hne : r₁ ≠ s₁ := by
        rintro rfl
        exact hs (by simp)
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact Or.inr (Or.inr (Or.inl ⟨r₁, s₁, hs, hr₁1, hlt, hs₁2, rfl⟩))
      · have hs' : ¬ s(muChar F hε (s₁ : ℤ), muChar F hε (r₁ : ℤ)).IsDiag := by
          rwa [Sym2.eq_swap]
        refine Or.inr (Or.inr (Or.inl ⟨s₁, r₁, hs', hs₁1, hlt, hr₁2, ?_⟩))
        congr 1
        exact Sym2.eq_swap
  · induction o using Quotient.ind with
    | _ θ =>
      obtain ⟨θ₀, hθ₀⟩ := θ
      obtain ⟨r, hr1, hr2, hr_eq⟩ := exists_eq_lambdaChar hω θ₀
      have hr_cusp : (lambdaChar F ε hω (r : ℤ)).comp (powMonoidHom (Fintype.card F)) ≠
          lambdaChar F ε hω (r : ℤ) := hr_eq ▸ hθ₀
      have hnot_dvd : ¬ (Fintype.card F + 1 ∣ r) := by
        intro hdvd
        exact absurd hr_cusp ((lambdaChar_comp_pow_ne_iff hω (r : ℤ)).not.mpr
          (not_not.mpr (Int.natCast_dvd_natCast.mpr hdvd)))
      refine Or.inr (Or.inr (Or.inr ⟨r, hr_cusp, hr1, hr2, hnot_dvd, ?_⟩))
      congr 1
      exact Quotient.sound (TauCeti.gl2CuspidalSetoid_apply.mpr (Or.inl hr_eq.symm))

section Table12_5

variable (F : Type) [Field F] [Fintype F] {ε : Fˣ} [Fact (¬ IsSquare (ε : F))]
  (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) {ω : (Kq F ε)ˣ}
  (hω : ∀ z : (Kq F ε)ˣ, z ∈ Subgroup.zpowers ω)

/-- Character value of the linear representation `μ_r ∘ det` on `c1 x`: `μ_{2r}(x)`. -/
theorem classFunction_linear_c1 (r : ℤ) (x : Fˣ) :
    ((TauCeti.GL2CharacterParam.linear (E := Kq F ε) (muChar F hε r)).classFunction :
      GL (Fin 2) F → ℂ) (c1 x) = (muChar F hε (2 * r) x : ℂ) := by
  rw [TauCeti.GL2CharacterParam.coe_classFunction_linear, c1_def,
    TauCeti.character_GL2Linear_scalar, map_pow, Units.val_pow_eq_pow_val, two_mul, muChar_add,
    MonoidHom.mul_apply, Units.val_mul, sq]

/-- Character value of the linear representation `μ_r ∘ det` on `c2 x`: `μ_{2r}(x)`. -/
theorem classFunction_linear_c2 (r : ℤ) (x : Fˣ) :
    ((TauCeti.GL2CharacterParam.linear (E := Kq F ε) (muChar F hε r)).classFunction :
      GL (Fin 2) F → ℂ) (c2 x) = (muChar F hε (2 * r) x : ℂ) := by
  rw [TauCeti.GL2CharacterParam.coe_classFunction_linear,
    TauCeti.character_GL2Linear, det_c2, map_pow, Units.val_pow_eq_pow_val, two_mul, muChar_add,
    MonoidHom.mul_apply, Units.val_mul, sq]

/-- Character value of the linear representation `μ_r ∘ det` on `c3 x y`: `μ_r(x * y)`. -/
theorem classFunction_linear_c3 (r : ℤ) (x y : Fˣ) :
    ((TauCeti.GL2CharacterParam.linear (E := Kq F ε) (muChar F hε r)).classFunction :
      GL (Fin 2) F → ℂ) (c3 x y) = (muChar F hε r (x * y) : ℂ) := by
  rw [TauCeti.GL2CharacterParam.coe_classFunction_linear, c3_def,
    TauCeti.character_GL2Linear_diagGL]

/-- Character value of the linear representation `μ_r ∘ det` on `c4 ε z`: `μ_r(N z)`. -/
theorem classFunction_linear_c4 (r : ℤ) (z : (Kq F ε)ˣ) :
    ((TauCeti.GL2CharacterParam.linear (E := Kq F ε) (muChar F hε r)).classFunction :
      GL (Fin 2) F → ℂ) (c4 ε z) = (muChar F hε r (TauCeti.Algebra.normUnits F z) : ℂ) := by
  rw [TauCeti.GL2CharacterParam.coe_classFunction_linear, TauCeti.character_GL2Linear, det_c4]

/-- Character value of the twisted Steinberg representation `(μ_r ∘ det) ⊗ St` on `c1 x`:
`q * μ_{2r}(x)`. -/
theorem classFunction_steinbergTwist_c1 (r : ℤ) (x : Fˣ) :
    ((TauCeti.GL2CharacterParam.steinbergTwist (E := Kq F ε) (muChar F hε r)).classFunction :
      GL (Fin 2) F → ℂ) (c1 x) = (Fintype.card F : ℂ) * (muChar F hε (2 * r) x : ℂ) := by
  rw [TauCeti.GL2CharacterParam.coe_classFunction_steinbergTwist, c1_def,
    TauCeti.character_GL2SteinbergTwist_scalar, map_pow, Units.val_pow_eq_pow_val, two_mul,
    muChar_add, MonoidHom.mul_apply, Units.val_mul, sq]

/-- Character value of the twisted Steinberg representation `(μ_r ∘ det) ⊗ St` on `c2 x`: `0`. -/
theorem classFunction_steinbergTwist_c2 (r : ℤ) (x : Fˣ) :
    ((TauCeti.GL2CharacterParam.steinbergTwist (E := Kq F ε) (muChar F hε r)).classFunction :
      GL (Fin 2) F → ℂ) (c2 x) = 0 := by
  obtain ⟨c, hc⟩ := isConj_iff.mp (isConj_c2_jordanGL x).symm
  rw [TauCeti.GL2CharacterParam.coe_classFunction_steinbergTwist, ← hc, FDRep.char_conj,
    TauCeti.character_GL2SteinbergTwist_jordanGL _ x one_ne_zero]

/-- Character value of the twisted Steinberg representation `(μ_r ∘ det) ⊗ St` on `c3 x y`
(`x ≠ y`): `μ_r(x * y)`. -/
theorem classFunction_steinbergTwist_c3 (r : ℤ) {x y : Fˣ} (hxy : x ≠ y) :
    ((TauCeti.GL2CharacterParam.steinbergTwist (E := Kq F ε) (muChar F hε r)).classFunction :
      GL (Fin 2) F → ℂ) (c3 x y) = (muChar F hε r (x * y) : ℂ) := by
  rw [TauCeti.GL2CharacterParam.coe_classFunction_steinbergTwist, c3_def,
    TauCeti.character_GL2SteinbergTwist_diagGL _ hxy]

/-- Character value of the twisted Steinberg representation `(μ_r ∘ det) ⊗ St` on `c4 ε z`
(`z ∉ F`): `-μ_r(N z)`. -/
theorem classFunction_steinbergTwist_c4 (r : ℤ) {z : (Kq F ε)ˣ}
    (hz : (z : Kq F ε) ∉ Set.range (algebraMap F (Kq F ε))) :
    ((TauCeti.GL2CharacterParam.steinbergTwist (E := Kq F ε) (muChar F hε r)).classFunction :
      GL (Fin 2) F → ℂ) (c4 ε z) = -(muChar F hε r (TauCeti.Algebra.normUnits F z) : ℂ) := by
  obtain ⟨c, hc⟩ := isConj_iff.mp (isConj_thetaHom_gl2NonSplitTorusHom hz).symm
  rw [TauCeti.GL2CharacterParam.coe_classFunction_steinbergTwist, c4_def, ← hc, FDRep.char_conj,
    TauCeti.character_GL2SteinbergTwist_gl2NonSplitTorusHom _ hz]

/-- Character value of the principal series representation `Ind(μ_r ⊗ μ_s)` on `c1 x`:
`(q + 1) * μ_{r + s}(x)`. -/
theorem classFunction_principalSeries_c1 (r s : ℤ)
    (hrs : ¬ s(muChar F hε r, muChar F hε s).IsDiag) (x : Fˣ) :
    ((TauCeti.GL2CharacterParam.principalSeries (E := Kq F ε)
        s(muChar F hε r, muChar F hε s) hrs).classFunction : GL (Fin 2) F → ℂ) (c1 x) =
      ((Fintype.card F : ℂ) + 1) * (muChar F hε (r + s) x : ℂ) := by
  rw [TauCeti.GL2CharacterParam.coe_classFunction_principalSeries_mk, c1_def,
    TauCeti.character_GL2PrincipalSeries_scalar, muChar_add, MonoidHom.mul_apply, Units.val_mul]

/-- Character value of the principal series representation `Ind(μ_r ⊗ μ_s)` on `c2 x`:
`μ_{r + s}(x)`. -/
theorem classFunction_principalSeries_c2 (r s : ℤ)
    (hrs : ¬ s(muChar F hε r, muChar F hε s).IsDiag) (x : Fˣ) :
    ((TauCeti.GL2CharacterParam.principalSeries (E := Kq F ε)
        s(muChar F hε r, muChar F hε s) hrs).classFunction : GL (Fin 2) F → ℂ) (c2 x) =
      (muChar F hε (r + s) x : ℂ) := by
  obtain ⟨c, hc⟩ := isConj_iff.mp (isConj_c2_jordanGL x).symm
  rw [TauCeti.GL2CharacterParam.coe_classFunction_principalSeries_mk, ← hc, FDRep.char_conj,
    TauCeti.character_GL2PrincipalSeries_jordanGL _ _ x one_ne_zero, muChar_add,
    MonoidHom.mul_apply, Units.val_mul]

/-- Character value of the principal series representation `Ind(μ_r ⊗ μ_s)` on `c3 x y` (`x ≠ y`):
`μ_r(x) * μ_s(y) + μ_r(y) * μ_s(x)`. -/
theorem classFunction_principalSeries_c3 (r s : ℤ)
    (hrs : ¬ s(muChar F hε r, muChar F hε s).IsDiag) {x y : Fˣ} (hxy : x ≠ y) :
    ((TauCeti.GL2CharacterParam.principalSeries (E := Kq F ε)
        s(muChar F hε r, muChar F hε s) hrs).classFunction : GL (Fin 2) F → ℂ) (c3 x y) =
      (muChar F hε r x : ℂ) * (muChar F hε s y : ℂ) +
        (muChar F hε r y : ℂ) * (muChar F hε s x : ℂ) := by
  rw [TauCeti.GL2CharacterParam.coe_classFunction_principalSeries_mk, c3_def,
    TauCeti.character_GL2PrincipalSeries_diagGL _ _ hxy]

/-- Character value of the principal series representation `Ind(μ_r ⊗ μ_s)` on `c4 ε z` (`z ∉ F`):
`0`. -/
theorem classFunction_principalSeries_c4 (r s : ℤ)
    (hrs : ¬ s(muChar F hε r, muChar F hε s).IsDiag) {z : (Kq F ε)ˣ}
    (hz : (z : Kq F ε) ∉ Set.range (algebraMap F (Kq F ε))) :
    ((TauCeti.GL2CharacterParam.principalSeries (E := Kq F ε)
        s(muChar F hε r, muChar F hε s) hrs).classFunction : GL (Fin 2) F → ℂ) (c4 ε z) = 0 := by
  obtain ⟨c, hc⟩ := isConj_iff.mp (isConj_thetaHom_gl2NonSplitTorusHom hz).symm
  rw [TauCeti.GL2CharacterParam.coe_classFunction_principalSeries_mk, c4_def, ← hc, FDRep.char_conj,
    TauCeti.character_GL2PrincipalSeries_gl2NonSplitTorusHom _ _ hz]

/-- Character value of the cuspidal representation attached to `λ_r` on `c1 x`:
`(q - 1) * λ_r(ι x)`. -/
theorem classFunction_cuspidal_c1 (r : ℤ)
    (hr : (lambdaChar F ε hω r).comp (powMonoidHom (Fintype.card F)) ≠ lambdaChar F ε hω r)
    (x : Fˣ) :
    ((TauCeti.GL2CharacterParam.cuspidal
        (⟦⟨lambdaChar F ε hω r, hr⟩⟧ :
          Quotient (TauCeti.gl2CuspidalSetoid F (Kq F ε)))).classFunction :
        GL (Fin 2) F → ℂ) (c1 x) =
      ((Fintype.card F : ℂ) - 1) *
        (lambdaChar F ε hω r (Units.map (algebraMap F (Kq F ε) : F →* Kq F ε) x) : ℂ) := by
  rw [TauCeti.GL2CharacterParam.coe_classFunction_cuspidal_mk, c1_def,
    TauCeti.character_GL2Cuspidal, TauCeti.GL2CuspidalVirtualCharacter_apply_scalar]

/-- Character value of the cuspidal representation attached to `λ_r` on `c2 x`: `-λ_r(ι x)`. -/
theorem classFunction_cuspidal_c2 (r : ℤ)
    (hr : (lambdaChar F ε hω r).comp (powMonoidHom (Fintype.card F)) ≠ lambdaChar F ε hω r)
    (x : Fˣ) :
    ((TauCeti.GL2CharacterParam.cuspidal
        (⟦⟨lambdaChar F ε hω r, hr⟩⟧ :
          Quotient (TauCeti.gl2CuspidalSetoid F (Kq F ε)))).classFunction :
        GL (Fin 2) F → ℂ) (c2 x) =
      -(lambdaChar F ε hω r (Units.map (algebraMap F (Kq F ε) : F →* Kq F ε) x) : ℂ) := by
  obtain ⟨c, hc⟩ := isConj_iff.mp (isConj_c2_jordanGL x).symm
  have hψ := (AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive F).ne_one
  rw [TauCeti.GL2CharacterParam.coe_classFunction_cuspidal_mk, ← hc, FDRep.char_conj,
    TauCeti.character_GL2Cuspidal, TauCeti.GL2CuspidalVirtualCharacter_apply_jordanGL _ hψ x
      one_ne_zero]

/-- Character value of the cuspidal representation attached to `λ_r` on `c3 x y` (`x ≠ y`): `0`. -/
theorem classFunction_cuspidal_c3 (r : ℤ)
    (hr : (lambdaChar F ε hω r).comp (powMonoidHom (Fintype.card F)) ≠ lambdaChar F ε hω r)
    {x y : Fˣ} (hxy : x ≠ y) :
    ((TauCeti.GL2CharacterParam.cuspidal
        (⟦⟨lambdaChar F ε hω r, hr⟩⟧ :
          Quotient (TauCeti.gl2CuspidalSetoid F (Kq F ε)))).classFunction :
        GL (Fin 2) F → ℂ) (c3 x y) = 0 := by
  rw [TauCeti.GL2CharacterParam.coe_classFunction_cuspidal_mk, c3_def,
    TauCeti.character_GL2Cuspidal,
    TauCeti.GL2CuspidalVirtualCharacter_apply_diagGL _ _ (by simpa using hxy)]

/-- Character value of the cuspidal representation attached to `λ_r` on `c4 ε z` (`z ∉ F`):
`-(λ_r(z) + λ_r(z^q))`. -/
theorem classFunction_cuspidal_c4 (r : ℤ)
    (hr : (lambdaChar F ε hω r).comp (powMonoidHom (Fintype.card F)) ≠ lambdaChar F ε hω r)
    {z : (Kq F ε)ˣ} (hz : (z : Kq F ε) ∉ Set.range (algebraMap F (Kq F ε))) :
    ((TauCeti.GL2CharacterParam.cuspidal
        (⟦⟨lambdaChar F ε hω r, hr⟩⟧ :
          Quotient (TauCeti.gl2CuspidalSetoid F (Kq F ε)))).classFunction :
        GL (Fin 2) F → ℂ) (c4 ε z) =
      -(lambdaChar F ε hω r z : ℂ) - (lambdaChar F ε hω r (z ^ Fintype.card F) : ℂ) := by
  obtain ⟨c, hc⟩ := isConj_iff.mp (isConj_thetaHom_gl2NonSplitTorusHom hz).symm
  rw [TauCeti.GL2CharacterParam.coe_classFunction_cuspidal_mk, c4_def, ← hc, FDRep.char_conj,
    TauCeti.character_GL2Cuspidal,
    TauCeti.GL2CuspidalVirtualCharacter_apply_gl2NonSplitTorusHom _ _ hz]
  ring

end Table12_5

end CharacterTableAndExhaustion

section SumDomainsAndSums

variable (F : Type*) [Field F] [Fintype F] {ε : Fˣ}

/-- Subset `C = {x ∈ Fˣ | ¬ ℓ ∣ log_ε(x)}` as a `Finset`. -/
noncomputable def cFinset (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) (ℓ : ℕ) : Finset Fˣ := by
  classical exact Finset.univ.filter fun x ↦ ¬ ℓ ∣ TauCeti.cyclicLog ε hε x

/-- Subset `C = {x ∈ Fˣ | ¬ ℓ ∣ log_ε(x)}` as a `Set`. -/
def cSet (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) (ℓ : ℕ) : Set Fˣ :=
  {x | ¬ ℓ ∣ TauCeti.cyclicLog ε hε x}

@[simp]
theorem mem_cFinset_iff (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) (ℓ : ℕ) (x : Fˣ) :
    x ∈ cFinset F hε ℓ ↔ ¬ ℓ ∣ TauCeti.cyclicLog ε hε x := by
  classical simp [cFinset]

@[simp]
theorem mem_cSet_iff (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) (ℓ : ℕ) (x : Fˣ) :
    x ∈ cSet F hε ℓ ↔ ¬ ℓ ∣ TauCeti.cyclicLog ε hε x :=
  Iff.rfl

@[simp]
theorem coe_cFinset (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) (ℓ : ℕ) :
    (cFinset F hε ℓ : Set Fˣ) = cSet F hε ℓ := by
  ext x; simp

/-- Subset `D = {(x, y) ∈ Fˣ × Fˣ | x ≠ y ∧ log_ε(x) ≡ log_ε(y) [MOD ℓ] ∧ ¬ ℓ ∣ log_ε(x)}`
as a `Finset`. -/
noncomputable def dFinset (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) (ℓ : ℕ) :
    Finset (Fˣ × Fˣ) := by
  classical
  exact Finset.univ.filter fun p ↦
    p.1 ≠ p.2 ∧ TauCeti.cyclicLog ε hε p.1 ≡ TauCeti.cyclicLog ε hε p.2 [MOD ℓ] ∧
      ¬ ℓ ∣ TauCeti.cyclicLog ε hε p.1

/-- Subset `D = {(x, y) ∈ Fˣ × Fˣ | x ≠ y ∧ log_ε(x) ≡ log_ε(y) [MOD ℓ] ∧ ¬ ℓ ∣ log_ε(x)}`
as a `Set`. -/
def dSet (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) (ℓ : ℕ) : Set (Fˣ × Fˣ) :=
  {p | p.1 ≠ p.2 ∧ TauCeti.cyclicLog ε hε p.1 ≡ TauCeti.cyclicLog ε hε p.2 [MOD ℓ] ∧
    ¬ ℓ ∣ TauCeti.cyclicLog ε hε p.1}

@[simp]
theorem mem_dFinset_iff (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) (ℓ : ℕ) (p : Fˣ × Fˣ) :
    p ∈ dFinset F hε ℓ ↔
      p.1 ≠ p.2 ∧ TauCeti.cyclicLog ε hε p.1 ≡ TauCeti.cyclicLog ε hε p.2 [MOD ℓ] ∧
        ¬ ℓ ∣ TauCeti.cyclicLog ε hε p.1 := by
  classical simp [dFinset]

@[simp]
theorem mem_dSet_iff (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) (ℓ : ℕ) (p : Fˣ × Fˣ) :
    p ∈ dSet F hε ℓ ↔
      p.1 ≠ p.2 ∧ TauCeti.cyclicLog ε hε p.1 ≡ TauCeti.cyclicLog ε hε p.2 [MOD ℓ] ∧
        ¬ ℓ ∣ TauCeti.cyclicLog ε hε p.1 :=
  Iff.rfl

@[simp]
theorem coe_dFinset (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) (ℓ : ℕ) :
    (dFinset F hε ℓ : Set (Fˣ × Fˣ)) = dSet F hε ℓ := by
  ext p; simp

/-- Subset `E = {z ∈ (Kq F ε)ˣ | z ∉ F ∧ ¬ ℓ ∣ log_ω(z)}` as a `Finset`. -/
noncomputable def eFinset (ε : Fˣ) {ω : (Kq F ε)ˣ}
    (hω : ∀ z : (Kq F ε)ˣ, z ∈ Subgroup.zpowers ω) (ℓ : ℕ) : Finset (Kq F ε)ˣ := by
  classical
  exact Finset.univ.filter fun z ↦
    (z : Kq F ε) ∉ Set.range (algebraMap F (Kq F ε)) ∧ ¬ ℓ ∣ TauCeti.cyclicLog ω hω z

/-- Subset `E = {z ∈ (Kq F ε)ˣ | z ∉ F ∧ ¬ ℓ ∣ log_ω(z)}` as a `Set`. -/
def eSet (ε : Fˣ) {ω : (Kq F ε)ˣ} (hω : ∀ z : (Kq F ε)ˣ, z ∈ Subgroup.zpowers ω) (ℓ : ℕ) :
    Set (Kq F ε)ˣ :=
  {z | (z : Kq F ε) ∉ Set.range (algebraMap F (Kq F ε)) ∧ ¬ ℓ ∣ TauCeti.cyclicLog ω hω z}

@[simp]
theorem mem_eFinset_iff (ε : Fˣ) {ω : (Kq F ε)ˣ}
    (hω : ∀ z : (Kq F ε)ˣ, z ∈ Subgroup.zpowers ω) (ℓ : ℕ) (z : (Kq F ε)ˣ) :
    z ∈ eFinset F ε hω ℓ ↔
      (z : Kq F ε) ∉ Set.range (algebraMap F (Kq F ε)) ∧ ¬ ℓ ∣ TauCeti.cyclicLog ω hω z := by
  classical simp [eFinset]

@[simp]
theorem mem_eSet_iff (ε : Fˣ) {ω : (Kq F ε)ˣ}
    (hω : ∀ z : (Kq F ε)ˣ, z ∈ Subgroup.zpowers ω) (ℓ : ℕ) (z : (Kq F ε)ˣ) :
    z ∈ eSet F ε hω ℓ ↔
      (z : Kq F ε) ∉ Set.range (algebraMap F (Kq F ε)) ∧ ¬ ℓ ∣ TauCeti.cyclicLog ω hω z :=
  Iff.rfl

@[simp]
theorem coe_eFinset (ε : Fˣ) {ω : (Kq F ε)ˣ}
    (hω : ∀ z : (Kq F ε)ˣ, z ∈ Subgroup.zpowers ω) (ℓ : ℕ) :
    (eFinset F ε hω ℓ : Set (Kq F ε)ˣ) = eSet F ε hω ℓ := by
  ext z; simp

/-- Character sum `σ_C(r) = ∑_{x ∈ C} μ_r(x)`. -/
noncomputable def sigmaC (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) (ℓ : ℕ) (r : ℤ) : ℂ :=
  ∑ x ∈ cFinset F hε ℓ, (muChar F hε r x : ℂ)

theorem sigmaC_def (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) (ℓ : ℕ) (r : ℤ) :
    sigmaC F hε ℓ r = ∑ x ∈ cFinset F hε ℓ, (muChar F hε r x : ℂ) :=
  rfl

/-- Character sum `σ_D(r, s) = ∑_{(x, y) ∈ D} μ_r(x) * μ_s(y)`. -/
noncomputable def sigmaD (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) (ℓ : ℕ) (r s : ℤ) : ℂ :=
  ∑ p ∈ dFinset F hε ℓ, (muChar F hε r p.1 : ℂ) * (muChar F hε s p.2 : ℂ)

theorem sigmaD_def (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) (ℓ : ℕ) (r s : ℤ) :
    sigmaD F hε ℓ r s =
      ∑ p ∈ dFinset F hε ℓ, (muChar F hε r p.1 : ℂ) * (muChar F hε s p.2 : ℂ) :=
  rfl

/-- Symmetry of `sigmaD` under swapping `(r, s)`: `σ_D(r, s) = σ_D(s, r)`. -/
theorem sigmaD_symm (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) (ℓ : ℕ) (r s : ℤ) :
    sigmaD F hε ℓ r s = sigmaD F hε ℓ s r := by
  rw [sigmaD_def, sigmaD_def]
  refine Finset.sum_equiv (Equiv.prodComm Fˣ Fˣ) (fun ⟨x, y⟩ ↦ ?_) fun ⟨x, y⟩ _ ↦ ?_
  · simp only [mem_dFinset_iff, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, ne_comm]
    refine and_congr_right fun _ ↦ ⟨fun ⟨hmod, hnx⟩ ↦ ⟨hmod.symm, fun hy ↦ hnx ?_⟩,
      fun ⟨hmod, hny⟩ ↦ ⟨hmod.symm, fun hx ↦ hny ?_⟩⟩
    · exact Nat.dvd_iff_mod_eq_zero.mpr (hmod.trans (Nat.modEq_zero_iff_dvd.mpr hy))
    · exact Nat.dvd_iff_mod_eq_zero.mpr (hmod.trans (Nat.modEq_zero_iff_dvd.mpr hx))
  · simp [mul_comm]

/-- Character sum `σ_E^{(1)}(r) = ∑_{z ∈ E} λ_r(z)`. -/
noncomputable def sigmaE1 (ε : Fˣ) [Fact (¬ IsSquare (ε : F))] {ω : (Kq F ε)ˣ}
    (hω : ∀ z : (Kq F ε)ˣ, z ∈ Subgroup.zpowers ω) (ℓ : ℕ) (r : ℤ) : ℂ :=
  ∑ z ∈ eFinset F ε hω ℓ, (lambdaChar F ε hω r z : ℂ)

theorem sigmaE1_def (ε : Fˣ) [Fact (¬ IsSquare (ε : F))] {ω : (Kq F ε)ˣ}
    (hω : ∀ z : (Kq F ε)ˣ, z ∈ Subgroup.zpowers ω) (ℓ : ℕ) (r : ℤ) :
    sigmaE1 F ε hω ℓ r = ∑ z ∈ eFinset F ε hω ℓ, (lambdaChar F ε hω r z : ℂ) :=
  rfl

/-- Character sum `σ_E^{(2)}(r) = ∑_{z ∈ E} μ_r(N z)`. -/
noncomputable def sigmaE2 {ε : Fˣ} (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) {ω : (Kq F ε)ˣ}
    (hω : ∀ z : (Kq F ε)ˣ, z ∈ Subgroup.zpowers ω) (ℓ : ℕ) (r : ℤ) : ℂ :=
  ∑ z ∈ eFinset F ε hω ℓ, (muChar F hε r (TauCeti.Algebra.normUnits F z) : ℂ)

theorem sigmaE2_def {ε : Fˣ} (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) {ω : (Kq F ε)ˣ}
    (hω : ∀ z : (Kq F ε)ˣ, z ∈ Subgroup.zpowers ω) (ℓ : ℕ) (r : ℤ) :
    sigmaE2 F hε hω ℓ r =
      ∑ z ∈ eFinset F ε hω ℓ, (muChar F hε r (TauCeti.Algebra.normUnits F z) : ℂ) :=
  rfl

end SumDomainsAndSums

section DerangementClasses

variable (F : Type*) [Field F] [Fintype F]

/-- First derangement conjugacy family `C₁ = {g ~ c₁(x) | ¬ ℓ ∣ log_ε(x)}`. -/
def derangementClass1 {ε : Fˣ} (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) (ℓ : ℕ) :
    Set (GL (Fin 2) F) :=
  {g | ∃ x : Fˣ, ¬ ℓ ∣ TauCeti.cyclicLog ε hε x ∧ IsConj g (c1 x)}

/-- Second derangement conjugacy family `C₂ = {g ~ c₂(x) | ¬ ℓ ∣ log_ε(x)}`. -/
def derangementClass2 {ε : Fˣ} (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) (ℓ : ℕ) :
    Set (GL (Fin 2) F) :=
  {g | ∃ x : Fˣ, ¬ ℓ ∣ TauCeti.cyclicLog ε hε x ∧ IsConj g (c2 x)}

/-- Third derangement conjugacy family
`C₃ = {g ~ c₃(x, y) | x ≠ y, log_ε(x) ≡ log_ε(y) [MOD ℓ], ¬ ℓ ∣ log_ε(x)}`. -/
def derangementClass3 {ε : Fˣ} (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) (ℓ : ℕ) :
    Set (GL (Fin 2) F) :=
  {g | ∃ x y : Fˣ, x ≠ y ∧
    TauCeti.cyclicLog ε hε x ≡ TauCeti.cyclicLog ε hε y [MOD ℓ] ∧
    ¬ ℓ ∣ TauCeti.cyclicLog ε hε x ∧ IsConj g (c3 x y)}

/-- Fourth derangement conjugacy family
`C₄ = {g ~ c₄(ε, z) | z ∉ F, ¬ ℓ ∣ log_ω(z)}`. -/
def derangementClass4 (ε : Fˣ) {ω : (Kq F ε)ˣ}
    (hω : ∀ z : (Kq F ε)ˣ, z ∈ Subgroup.zpowers ω) (ℓ : ℕ) : Set (GL (Fin 2) F) :=
  {g | ∃ z : (Kq F ε)ˣ, (z : Kq F ε) ∉ Set.range (algebraMap F (Kq F ε)) ∧
    ¬ ℓ ∣ TauCeti.cyclicLog ω hω z ∧ IsConj g (c4 ε z)}

/-- Characterization of membership in `derangementClass1`. -/
theorem mem_derangementClass1_iff {ε : Fˣ} (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) (ℓ : ℕ)
    (g : GL (Fin 2) F) :
    g ∈ derangementClass1 F hε ℓ ↔
      ∃ x : Fˣ, ¬ ℓ ∣ TauCeti.cyclicLog ε hε x ∧ g = c1 x := by
  refine ⟨fun ⟨x, hx, hconj⟩ ↦ ⟨x, hx, ?_⟩, fun ⟨x, hx, heq⟩ ↦ ⟨x, hx, heq ▸ IsConj.refl _⟩⟩
  have hc : IsConj (c1 x) g := hconj.symm
  rw [c1_def] at hc ⊢
  obtain ⟨u, hu⟩ := isConj_iff.mp hc
  rw [← hu, ← Matrix.GeneralLinearGroup.scalar_commute, mul_inv_cancel_right]

/-- Characterization of membership in `derangementClass2`. -/
theorem mem_derangementClass2_iff {ε : Fˣ} (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) (ℓ : ℕ)
    (g : GL (Fin 2) F) :
    g ∈ derangementClass2 F hε ℓ ↔
      ∃ x : Fˣ, ¬ ℓ ∣ TauCeti.cyclicLog ε hε x ∧ IsConj g (c2 x) :=
  Iff.rfl

/-- Characterization of membership in `derangementClass3`. -/
theorem mem_derangementClass3_iff {ε : Fˣ} (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) (ℓ : ℕ)
    (g : GL (Fin 2) F) :
    g ∈ derangementClass3 F hε ℓ ↔
      ∃ x y : Fˣ, x ≠ y ∧
        TauCeti.cyclicLog ε hε x ≡ TauCeti.cyclicLog ε hε y [MOD ℓ] ∧
        ¬ ℓ ∣ TauCeti.cyclicLog ε hε x ∧ IsConj g (c3 x y) :=
  Iff.rfl

/-- Characterization of membership in `derangementClass4`. -/
theorem mem_derangementClass4_iff (ε : Fˣ) {ω : (Kq F ε)ˣ}
    (hω : ∀ z : (Kq F ε)ˣ, z ∈ Subgroup.zpowers ω) (ℓ : ℕ) (g : GL (Fin 2) F) :
    g ∈ derangementClass4 F ε hω ℓ ↔
      ∃ z : (Kq F ε)ˣ, (z : Kq F ε) ∉ Set.range (algebraMap F (Kq F ε)) ∧
        ¬ ℓ ∣ TauCeti.cyclicLog ω hω z ∧ IsConj g (c4 ε z) :=
  Iff.rfl

private lemma isConj_inv_of_isConj {G : Type*} [Group G] {a b : G} (h : IsConj a b) :
    IsConj a⁻¹ b⁻¹ := by
  obtain ⟨c, rfl⟩ := isConj_iff.mp h
  refine isConj_iff.mpr ⟨c, ?_⟩
  group

private lemma not_dvd_cyclicLog_inv {G : Type*} [Group G] [Finite G] {g : G}
    (hg : ∀ x : G, x ∈ Subgroup.zpowers g) {ℓ : ℕ} (hℓ : ℓ ∣ orderOf g) {x : G}
    (hx : ¬ ℓ ∣ TauCeti.cyclicLog g hg x) :
    ¬ ℓ ∣ TauCeti.cyclicLog g hg x⁻¹ := by
  intro hinv
  have hsum : (TauCeti.cyclicLog g hg x + TauCeti.cyclicLog g hg x⁻¹) % orderOf g = 0 := by
    rw [← TauCeti.cyclicLog_mul, mul_inv_cancel, cyclicLog_one]
  exact hx ((Nat.dvd_add_left hinv).mp (hℓ.trans (Nat.dvd_of_mod_eq_zero hsum)))

/-- Conjugation invariance of `derangementClass1`. -/
theorem conj_mem_derangementClass1 {ε : Fˣ} (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) (ℓ : ℕ)
    (c g : GL (Fin 2) F) (hg : g ∈ derangementClass1 F hε ℓ) :
    c * g * c⁻¹ ∈ derangementClass1 F hε ℓ := by
  rcases hg with ⟨x, hx, hconj⟩
  exact ⟨x, hx, (isConj_iff.mpr ⟨c, rfl⟩).symm.trans hconj⟩

/-- Conjugation invariance of `derangementClass2`. -/
theorem conj_mem_derangementClass2 {ε : Fˣ} (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) (ℓ : ℕ)
    (c g : GL (Fin 2) F) (hg : g ∈ derangementClass2 F hε ℓ) :
    c * g * c⁻¹ ∈ derangementClass2 F hε ℓ := by
  rcases hg with ⟨x, hx, hconj⟩
  exact ⟨x, hx, (isConj_iff.mpr ⟨c, rfl⟩).symm.trans hconj⟩

/-- Conjugation invariance of `derangementClass3`. -/
theorem conj_mem_derangementClass3 {ε : Fˣ} (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) (ℓ : ℕ)
    (c g : GL (Fin 2) F) (hg : g ∈ derangementClass3 F hε ℓ) :
    c * g * c⁻¹ ∈ derangementClass3 F hε ℓ := by
  rcases hg with ⟨x, y, hxy, hmod, hx, hconj⟩
  exact ⟨x, y, hxy, hmod, hx, (isConj_iff.mpr ⟨c, rfl⟩).symm.trans hconj⟩

/-- Conjugation invariance of `derangementClass4`. -/
theorem conj_mem_derangementClass4 (ε : Fˣ) {ω : (Kq F ε)ˣ}
    (hω : ∀ z : (Kq F ε)ˣ, z ∈ Subgroup.zpowers ω) (ℓ : ℕ)
    (c g : GL (Fin 2) F) (hg : g ∈ derangementClass4 F ε hω ℓ) :
    c * g * c⁻¹ ∈ derangementClass4 F ε hω ℓ := by
  rcases hg with ⟨z, hz, hlog, hconj⟩
  exact ⟨z, hz, hlog, (isConj_iff.mpr ⟨c, rfl⟩).symm.trans hconj⟩

/-- Inverse closure of `derangementClass1` when `ℓ ∣ |F| - 1`. -/
theorem inv_mem_derangementClass1 {ε : Fˣ} (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) {ℓ : ℕ}
    (hℓ : ℓ ∣ Fintype.card F - 1) {g : GL (Fin 2) F} (hg : g ∈ derangementClass1 F hε ℓ) :
    g⁻¹ ∈ derangementClass1 F hε ℓ := by
  rw [mem_derangementClass1_iff] at hg ⊢
  rcases hg with ⟨x, hx, rfl⟩
  refine ⟨x⁻¹, not_dvd_cyclicLog_inv hε ((orderOf_generator_units hε).symm ▸ hℓ) hx, ?_⟩
  rw [c1_def, c1_def, map_inv]

/-- Inverse closure of `derangementClass2` when `ℓ ∣ |F| - 1`. -/
theorem inv_mem_derangementClass2 {ε : Fˣ} (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) {ℓ : ℕ}
    (hℓ : ℓ ∣ Fintype.card F - 1) {g : GL (Fin 2) F} (hg : g ∈ derangementClass2 F hε ℓ) :
    g⁻¹ ∈ derangementClass2 F hε ℓ := by
  rcases hg with ⟨x, hx, hconj⟩
  refine ⟨x⁻¹, not_dvd_cyclicLog_inv hε ((orderOf_generator_units hε).symm ▸ hℓ) hx, ?_⟩
  have hinv_mat : (((c2 x)⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) =
      Matrix.of ![![((x⁻¹ : Fˣ) : F), 0], ![-(x⁻¹ * x⁻¹ : Fˣ), ((x⁻¹ : Fˣ) : F)]] :=
    rfl
  have hc2_inv : IsConj (c2 x)⁻¹ (c2 x⁻¹) := by
    have hnot_scal :
        (((c2 x)⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) ∉
          Set.range (Matrix.scalar (Fin 2)) := by
      rintro ⟨c, hc⟩
      have h10 := congrFun₂ hc 1 0
      rw [hinv_mat] at h10
      simp [Matrix.scalar_apply, Units.ne_zero] at h10
    have htr :
        (((c2 x)⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F).trace =
          2 * ((x⁻¹ : Fˣ) : F) := by
      rw [hinv_mat, Matrix.trace_fin_two]
      simp [two_mul]
    have hdet :
        (((c2 x)⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F).det =
          ((x⁻¹ : Fˣ) : F) * ((x⁻¹ : Fˣ) : F) := by
      rw [← Matrix.GeneralLinearGroup.val_det_apply, map_inv, det_c2, ← inv_pow]
      simp [sq]
    exact (TauCeti.isConj_jordanGL_one_of_trace_of_det hnot_scal htr hdet).trans
      (isConj_c2_jordanGL x⁻¹).symm
  exact (isConj_inv_of_isConj hconj).trans hc2_inv

/-- Inverse closure of `derangementClass3` when `ℓ ∣ |F| - 1`. -/
theorem inv_mem_derangementClass3 {ε : Fˣ} (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) {ℓ : ℕ}
    (hℓ : ℓ ∣ Fintype.card F - 1) {g : GL (Fin 2) F} (hg : g ∈ derangementClass3 F hε ℓ) :
    g⁻¹ ∈ derangementClass3 F hε ℓ := by
  rcases hg with ⟨x, y, hxy, hmod, hx, hconj⟩
  have hord : ℓ ∣ orderOf ε := (orderOf_generator_units hε).symm ▸ hℓ
  have hsum_x : TauCeti.cyclicLog ε hε x + TauCeti.cyclicLog ε hε x⁻¹ ≡ 0 [MOD ℓ] :=
    Nat.modEq_zero_iff_dvd.mpr (hord.trans (Nat.dvd_of_mod_eq_zero (by
      rw [← TauCeti.cyclicLog_mul, mul_inv_cancel, cyclicLog_one])))
  have hsum_y : TauCeti.cyclicLog ε hε y + TauCeti.cyclicLog ε hε y⁻¹ ≡ 0 [MOD ℓ] :=
    Nat.modEq_zero_iff_dvd.mpr (hord.trans (Nat.dvd_of_mod_eq_zero (by
      rw [← TauCeti.cyclicLog_mul, mul_inv_cancel, cyclicLog_one])))
  have hmod_inv : TauCeti.cyclicLog ε hε x⁻¹ ≡ TauCeti.cyclicLog ε hε y⁻¹ [MOD ℓ] := by
    have h1 : TauCeti.cyclicLog ε hε x + TauCeti.cyclicLog ε hε x⁻¹ ≡
        TauCeti.cyclicLog ε hε x + TauCeti.cyclicLog ε hε y⁻¹ [MOD ℓ] :=
      hsum_x.trans (hsum_y.symm.trans (hmod.symm.add_right _))
    exact Nat.ModEq.add_left_cancel' (TauCeti.cyclicLog ε hε x) h1
  have hinv_c3 : (c3 x y)⁻¹ = c3 x⁻¹ y⁻¹ := by
    apply inv_eq_of_mul_eq_one_left
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [coe_c3, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨x⁻¹, y⁻¹, inv_injective.ne hxy, hmod_inv,
    not_dvd_cyclicLog_inv hε hord hx, ?_⟩
  rw [← hinv_c3]
  exact isConj_inv_of_isConj hconj

/-- Inverse closure of `derangementClass4` when `ℓ ∣ |F| - 1`. -/
theorem inv_mem_derangementClass4 (ε : Fˣ) [Fact (¬ IsSquare (ε : F))] {ω : (Kq F ε)ˣ}
    (hω : ∀ z : (Kq F ε)ˣ, z ∈ Subgroup.zpowers ω) {ℓ : ℕ} (hℓ : ℓ ∣ Fintype.card F - 1)
    {g : GL (Fin 2) F} (hg : g ∈ derangementClass4 F ε hω ℓ) :
    g⁻¹ ∈ derangementClass4 F ε hω ℓ := by
  rcases hg with ⟨z, hz, hlog, hconj⟩
  have hz_inv : ((z⁻¹ : (Kq F ε)ˣ) : Kq F ε) ∉ Set.range (algebraMap F (Kq F ε)) := by
    intro hmem
    obtain ⟨a, ha⟩ := (TauCeti.mem_range_iff_exists_units_map_eq
      (algebraMap F (Kq F ε)) z⁻¹).mp hmem
    have hz_eq : z = Units.map (algebraMap F (Kq F ε) : F →* Kq F ε) a⁻¹ := by
      rw [map_inv, ha, inv_inv]
    exact hz ⟨(a⁻¹ : Fˣ), by simpa using congrArg Units.val hz_eq |>.symm⟩
  have hord : ℓ ∣ orderOf ω := by
    rw [orderOf_generator_kq_units hω, sq, mul_self_tsub_one]
    exact dvd_mul_of_dvd_right hℓ _
  refine ⟨z⁻¹, hz_inv, not_dvd_cyclicLog_inv hω hord hlog, ?_⟩
  have hc4_inv : (c4 ε z)⁻¹ = c4 ε z⁻¹ := by rw [c4_def, c4_def, map_inv]
  rw [← hc4_inv]
  exact isConj_inv_of_isConj hconj

/-- The identity `1` does not belong to `derangementClass1`. -/
theorem one_notMem_derangementClass1 {ε : Fˣ} (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε)
    (ℓ : ℕ) : (1 : GL (Fin 2) F) ∉ derangementClass1 F hε ℓ := by
  rw [mem_derangementClass1_iff]
  rintro ⟨x, hx, h1⟩
  have hx1 : x = 1 := by
    rw [c1_def] at h1
    have h00 : ((1 : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 0 =
        (Matrix.GeneralLinearGroup.scalar (Fin 2) x : Matrix (Fin 2) (Fin 2) F) 0 0 :=
      congrArg (fun M : GL (Fin 2) F ↦ (M : Matrix (Fin 2) (Fin 2) F) 0 0) h1
    exact Units.ext (by simpa [Matrix.scalar_apply] using h00.symm)
  subst hx1
  simp [cyclicLog_one] at hx

/-- The identity `1` does not belong to `derangementClass2`. -/
theorem one_notMem_derangementClass2 {ε : Fˣ} (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) (ℓ : ℕ) :
    (1 : GL (Fin 2) F) ∉ derangementClass2 F hε ℓ := by
  rintro ⟨x, _, hconj⟩
  have h1 : (1 : GL (Fin 2) F) = c1 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [coe_c1, Matrix.scalar_apply]
  rw [h1] at hconj
  exact not_isConj_c1_c2 1 x hconj

/-- The identity `1` does not belong to `derangementClass3`. -/
theorem one_notMem_derangementClass3 {ε : Fˣ} (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) (ℓ : ℕ) :
    (1 : GL (Fin 2) F) ∉ derangementClass3 F hε ℓ := by
  rintro ⟨x, y, hxy, _, _, hconj⟩
  have h1 : (1 : GL (Fin 2) F) = c1 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [coe_c1, Matrix.scalar_apply]
  rw [h1] at hconj
  exact not_isConj_c1_c3 1 hxy hconj

/-- The identity `1` does not belong to `derangementClass4`. -/
theorem one_notMem_derangementClass4 (ε : Fˣ) [Fact (¬ IsSquare (ε : F))] {ω : (Kq F ε)ˣ}
    (hω : ∀ z : (Kq F ε)ˣ, z ∈ Subgroup.zpowers ω) (ℓ : ℕ) :
    (1 : GL (Fin 2) F) ∉ derangementClass4 F ε hω ℓ := by
  rintro ⟨z, hz, _, hconj⟩
  have h1 : (1 : GL (Fin 2) F) = c1 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [coe_c1, Matrix.scalar_apply]
  rw [h1] at hconj
  exact not_isConj_c1_c4 1 hz hconj

/-- Disjointness of `derangementClass1` and `derangementClass2`. -/
theorem disjoint_derangementClass1_2 {ε : Fˣ} (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) (ℓ : ℕ) :
    Disjoint (derangementClass1 F hε ℓ) (derangementClass2 F hε ℓ) :=
  Set.disjoint_left.mpr fun _ ⟨x, _, h1⟩ ⟨y, _, h2⟩ ↦ not_isConj_c1_c2 x y (h1.symm.trans h2)

/-- Disjointness of `derangementClass1` and `derangementClass3`. -/
theorem disjoint_derangementClass1_3 {ε : Fˣ} (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) (ℓ : ℕ) :
    Disjoint (derangementClass1 F hε ℓ) (derangementClass3 F hε ℓ) :=
  Set.disjoint_left.mpr fun _ ⟨x, _, h1⟩ ⟨_, _, hyz, _, _, h3⟩ ↦
    not_isConj_c1_c3 x hyz (h1.symm.trans h3)

/-- Disjointness of `derangementClass1` and `derangementClass4`. -/
theorem disjoint_derangementClass1_4 (ε : Fˣ) [Fact (¬ IsSquare (ε : F))]
    (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) {ω : (Kq F ε)ˣ}
    (hω : ∀ z : (Kq F ε)ˣ, z ∈ Subgroup.zpowers ω) (ℓ : ℕ) :
    Disjoint (derangementClass1 F hε ℓ) (derangementClass4 F ε hω ℓ) :=
  Set.disjoint_left.mpr fun _ ⟨x, _, h1⟩ ⟨_, hz, _, h4⟩ ↦
    not_isConj_c1_c4 x hz (h1.symm.trans h4)

/-- Disjointness of `derangementClass2` and `derangementClass3`. -/
theorem disjoint_derangementClass2_3 {ε : Fˣ} (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) (ℓ : ℕ) :
    Disjoint (derangementClass2 F hε ℓ) (derangementClass3 F hε ℓ) :=
  Set.disjoint_left.mpr fun _ ⟨x, _, h2⟩ ⟨y, z, _, _, _, h3⟩ ↦
    not_isConj_c2_c3 x y z (h2.symm.trans h3)

/-- Disjointness of `derangementClass2` and `derangementClass4`. -/
theorem disjoint_derangementClass2_4 (ε : Fˣ) [Fact (¬ IsSquare (ε : F))]
    (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) {ω : (Kq F ε)ˣ}
    (hω : ∀ z : (Kq F ε)ˣ, z ∈ Subgroup.zpowers ω) (ℓ : ℕ) :
    Disjoint (derangementClass2 F hε ℓ) (derangementClass4 F ε hω ℓ) :=
  Set.disjoint_left.mpr fun _ ⟨x, _, h2⟩ ⟨z, _, _, h4⟩ ↦
    not_isConj_c2_c4 x z (h2.symm.trans h4)

/-- Disjointness of `derangementClass3` and `derangementClass4`. -/
theorem disjoint_derangementClass3_4 (ε : Fˣ) [Fact (¬ IsSquare (ε : F))]
    (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) {ω : (Kq F ε)ˣ}
    (hω : ∀ z : (Kq F ε)ˣ, z ∈ Subgroup.zpowers ω) (ℓ : ℕ) :
    Disjoint (derangementClass3 F hε ℓ) (derangementClass4 F ε hω ℓ) :=
  Set.disjoint_left.mpr fun _ ⟨x, y, _, _, _, h3⟩ ⟨_, hz, _, h4⟩ ↦
    not_isConj_c3_c4 x y hz (h3.symm.trans h4)

end DerangementClasses

/-- Partition of the derangement set `{g | η(g) = 0}` into the four disjoint conjugacy families
`C₁ ∪ C₂ ∪ C₃ ∪ C₄`. -/
theorem derangementClass_union_eq_derangementSet (F : Type) [Field F] [Fintype F] {ε : Fˣ}
    [Fact (¬ IsSquare (ε : F))] (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε)
    {ω : (Kq F ε)ˣ} (hω : ∀ z : (Kq F ε)ˣ, z ∈ Subgroup.zpowers ω)
    (hωε : ω ^ (Fintype.card F + 1) = Units.map (algebraMap F (Kq F ε) : F →* Kq F ε) ε)
    {ℓ m : ℕ} (hℓ_prime : Nat.Prime ℓ) (hℓ_odd : Odd ℓ) (hℓm_not : ¬ ℓ ∣ m)
    (hfactor : Fintype.card F - 1 = ℓ * m) :
    derangementClass1 F hε ℓ ∪ derangementClass2 F hε ℓ ∪
        derangementClass3 F hε ℓ ∪ derangementClass4 F ε hω ℓ =
      derangementSet (principalSeriesRep F hε (m : ℤ) 0) 1 := by
  ext g
  rw [Set.mem_union, Set.mem_union, Set.mem_union, mem_derangementSet_iff, Nat.lt_one_iff]
  constructor
  · rintro (((⟨x, hx, hconj⟩ | ⟨x, hx, hconj⟩) | ⟨x, y, _, hmod, hx, hconj⟩) |
        ⟨z, _, hlog, hconj⟩)
    · rw [eta_of_isConj _ hconj, eta_c1_eq_zero_iff F hε hℓm_not hfactor x]; exact hx
    · rw [eta_of_isConj _ hconj, eta_c2_eq_zero_iff F hε hℓm_not hfactor x]; exact hx
    · rw [eta_of_isConj _ hconj, eta_c3_eq_zero_iff F hε hℓ_prime hℓm_not hfactor x y]
      exact ⟨hmod, hx⟩
    · rw [eta_of_isConj _ hconj, eta_c4_eq_zero_iff F hε hω hωε hℓ_prime hℓ_odd hℓm_not hfactor z]
      exact hlog
  · intro hg0
    rcases exists_isConj_paperNormalForm ε g with
      ⟨x, hconj⟩ | ⟨x, hconj⟩ | ⟨x, y, hxy, hconj⟩ | ⟨z, hz, hconj⟩
    · rw [eta_of_isConj _ hconj, eta_c1_eq_zero_iff F hε hℓm_not hfactor x] at hg0
      exact Or.inl (Or.inl (Or.inl ⟨x, hg0, hconj⟩))
    · rw [eta_of_isConj _ hconj, eta_c2_eq_zero_iff F hε hℓm_not hfactor x] at hg0
      exact Or.inl (Or.inl (Or.inr ⟨x, hg0, hconj⟩))
    · rw [eta_of_isConj _ hconj, eta_c3_eq_zero_iff F hε hℓ_prime hℓm_not hfactor x y] at hg0
      exact Or.inl (Or.inr ⟨x, y, hxy, hg0.1, hg0.2, hconj⟩)
    · rw [eta_of_isConj _ hconj, eta_c4_eq_zero_iff F hε hω hωε hℓ_prime hℓ_odd hℓm_not hfactor z]
        at hg0
      exact Or.inr ⟨z, hz, hg0, hconj⟩

end Papers.arxiv_2604_01953
