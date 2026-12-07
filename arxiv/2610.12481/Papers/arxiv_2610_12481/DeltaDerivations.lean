module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ivan Kaygorodov, Abror Khudoyberdiyev, Zarina
Shermatova,
"Quasi-derivations of Block Lie algebras $\mathcal{B}(q)$",
arXiv:2610.12481 (v2), https://arxiv.org/abs/2610.12481.
Original paper copyright (c) 2026 the author(s), licensed under CC0 1.0
(https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
(see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2610_12481.QuasiDerivations

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Derivations and $\delta$-Derivations of Block Lie Algebras $\mathcal{B}(q)$

This module formalizes Proposition 5 (`QdBq.tex:161-187`), Corollaries 11 and 12
(`QdBq.tex:599-606`), and the Abstract's strict inclusion
$\mathfrak{Der}_{[\delta]}(\mathcal{B}(q)) \subsetneq \mathfrak{QDer}(\mathcal{B}(q))$
(`QdBq.tex:88`) of `arXiv:2610.12481v2`, deriving all cases of $\mathfrak{Der}(\mathcal{B}(q))$,
$\mathfrak{Der}_{1/2}(\mathcal{B}(q))$, and $\mathfrak{Der}_{\delta}(\mathcal{B}(q))$
($\delta \neq 0$)
directly from the Main Theorem (`qder_blockLie_eq_directSum`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_12481.der_blockLie_zero_eq_directSum`,
  `Papers.arxiv_2610_12481.der_blockLie_int_ne_zero_eq_directSum`,
  `Papers.arxiv_2610_12481.der_blockLie_not_int_eq_directSum`,
  `Papers.arxiv_2610_12481.linearIndependent_D1_D2_D5`,
  `Papers.arxiv_2610_12481.linearIndependent_D1_D3_D4_D5`
* `Papers.arxiv_2610_12481.half_deltaDerivation_blockLie_not_int`,
  `Papers.arxiv_2610_12481.half_deltaDerivation_blockLie_int`,
  `Papers.arxiv_2610_12481.linearIndependent_id_D5`,
  `Papers.arxiv_2610_12481.deltaDerivation_blockLie_not_int_of_ne`,
  `Papers.arxiv_2610_12481.deltaDerivation_blockLie_int_of_ne`
* `Papers.arxiv_2610_12481.not_isNontrivialDeltaDerivation_of_not_int`,
  `Papers.arxiv_2610_12481.mem_span_mapD5_of_isNontrivialDeltaDerivation`,
  `Papers.arxiv_2610_12481.mem_span_id_mapD5_of_isNontrivialDeltaDerivation`,
  `Papers.arxiv_2610_12481.isNontrivialDeltaDerivation_mapD5`,
  `Papers.arxiv_2610_12481.witness_nontrivialDeltaDerivation`
* `Papers.arxiv_2610_12481.not_isDeltaDerivation_mapH_two_zero`,
  `Papers.arxiv_2610_12481.mapH_two_zero_not_mem_derLieSubalgebra`,
  `Papers.arxiv_2610_12481.mapH_two_zero_not_mem_deltaDerivationSpan`,
  `Papers.arxiv_2610_12481.deltaDerivationSpan_lt_qder_blockLie`

## Source correspondence

* `QdBq.tex` (`arXiv:2610.12481v2`):
  - Abstract (`QdBq.tex:88`): `deltaDerivationSpan_lt_qder_blockLie`.
  - Proposition (`QdBq.tex:161-187`): `der_blockLie_zero_eq_directSum`,
    `der_blockLie_int_ne_zero_eq_directSum`, `der_blockLie_not_int_eq_directSum`,
    `half_deltaDerivation_blockLie_not_int`, `half_deltaDerivation_blockLie_int`.
  - Corollary (`QdBq.tex:599-601`):
    `not_isNontrivialDeltaDerivation_of_not_int`.
  - Corollary (`QdBq.tex:603-606`):
    `mem_span_mapD5_of_isNontrivialDeltaDerivation`,
    `mem_span_id_mapD5_of_isNontrivialDeltaDerivation`,
    `isNontrivialDeltaDerivation_mapD5`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_12481

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Unified $\delta$-derivation engine (`δ ≠ 0`), Proposition 5, and Corollaries 11–12 -/

section DeltaDerivationsAndProp5

private theorem exists_finsupp_of_mem_span_range' {ι : Type*} {M : Type*} [AddCommGroup M]
    [Module ℂ M] {v : ι → M} {x : M} (hx : x ∈ Submodule.span ℂ (Set.range v)) :
    ∃ c : ι →₀ ℂ, x = ∑ i ∈ c.support, c i • v i := by
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hx
  rcases hx with ⟨c, rfl⟩
  exact ⟨c, rfl⟩

private theorem isQuasiDerivationWith_finset_sum {R L ι : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] (s : Finset ι) (F F' : ι → Module.End R L)
    (h : ∀ x ∈ s, IsQuasiDerivationWith (F x) (F' x)) :
    IsQuasiDerivationWith (∑ x ∈ s, F x) (∑ x ∈ s, F' x) := by
  classical
  induction s using Finset.cons_induction with
  | empty => exact isQuasiDerivationWith_iff.mpr fun _ _ ↦ by simp
  | cons a s _ ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    exact (h a (Finset.mem_cons_self a s)).add
      (ih fun x hx ↦ h x (Finset.mem_cons_of_mem hx))

/-- `mapD1 ℂ q` is a derivation of `BlockLie ℂ q`. -/
theorem mapD1_mem_derLieSubalgebra (q : ℂ) :
    mapD1 ℂ q ∈ derLieSubalgebra ℂ (BlockLie ℂ q) := by
  have heq : mapD1 ℂ q = mapP ℂ q 1 - q • LinearMap.id := by
    rw [mapP_one_eq]; abel
  have hrel_eq : mapPPrime ℂ q 1 - (q • ((2 : ℂ) • LinearMap.id)) = mapD1 ℂ q := by
    refine ext_basisL fun m i ↦ ?_
    have hidx : (1 : ℤ) + i - 1 = i := by omega
    simp only [LinearMap.sub_apply, mapPPrime_basisL, hidx, LinearMap.smul_apply,
      LinearMap.id_apply, mapD1_basisL, smul_smul, ← sub_smul]
    congr 1
    push_cast
    ring
  have hqd := (isQuasiDerivationWith_mapP q 1).sub (isQuasiDerivationWith_id.smul q)
  rw [← heq, hrel_eq] at hqd
  exact mem_derLieSubalgebra_iff.mpr fun x y ↦ ((isQuasiDerivationWith_iff.mp hqd) x y).symm

/-- `mapD2 ℂ q` is a derivation of `BlockLie ℂ q`. -/
theorem mapD2_mem_derLieSubalgebra (q : ℂ) :
    mapD2 ℂ q ∈ derLieSubalgebra ℂ (BlockLie ℂ q) := by
  have hrel_eq : mapHPrime ℂ q 1 0 = mapD2 ℂ q := by
    refine ext_basisL fun m i ↦ ?_
    have hidx : (1 : ℤ) + m - 1 = m := by omega
    simp [hidx]
  have hqd := isQuasiDerivationWith_mapH (R := ℂ) q 1 0
  rw [mapH_one_zero_eq_mapD2, hrel_eq] at hqd
  exact mem_derLieSubalgebra_iff.mpr fun x y ↦ ((isQuasiDerivationWith_iff.mp hqd) x y).symm

/-- `mapD3 ℂ q₀` is a derivation of `BlockLie ℂ (q₀ : ℂ)`. -/
theorem mapD3_mem_derLieSubalgebra (q₀ : ℤ) :
    mapD3 ℂ q₀ ∈ derLieSubalgebra ℂ (BlockLie ℂ (q₀ : ℂ)) := by
  have hrel_eq : mapHPrime ℂ (q₀ : ℂ) 1 (-q₀) = mapD3 ℂ q₀ := by
    refine ext_basisL fun m i ↦ ?_
    have hidx1 : (1 : ℤ) + m - 1 = m := by omega
    have hidx2 : -q₀ + i = i - q₀ := by omega
    simp [hidx1, hidx2]
  have hqd := isQuasiDerivationWith_mapH (R := ℂ) (q₀ : ℂ) 1 (-q₀)
  rw [mapH_one_neg_eq_mapD3, hrel_eq] at hqd
  exact mem_derLieSubalgebra_iff.mpr fun x y ↦ ((isQuasiDerivationWith_iff.mp hqd) x y).symm

/-- `mapD4 ℂ q₀` is a derivation of `BlockLie ℂ (q₀ : ℂ)`. -/
theorem mapD4_mem_derLieSubalgebra (q₀ : ℤ) :
    mapD4 ℂ q₀ ∈ derLieSubalgebra ℂ (BlockLie ℂ (q₀ : ℂ)) := by
  have hrel_eq : mapPPrime ℂ (q₀ : ℂ) (1 - q₀) = mapD4 ℂ q₀ := by
    refine ext_basisL fun m i ↦ ?_
    have hidx : 1 - q₀ + i - 1 = i - q₀ := by omega
    simp only [mapPPrime_basisL, hidx, mapD4_basisL]
    congr 1
    push_cast
    ring
  have hqd := isQuasiDerivationWith_mapP (R := ℂ) (q₀ : ℂ) (1 - q₀)
  rw [mapP_one_sub_eq_mapD4, hrel_eq] at hqd
  exact mem_derLieSubalgebra_iff.mpr fun x y ↦ ((isQuasiDerivationWith_iff.mp hqd) x y).symm

/-- `mapD5 ℂ q₀` is a derivation of `BlockLie ℂ (q₀ : ℂ)`. -/
theorem mapD5_mem_derLieSubalgebra (q₀ : ℤ) :
    mapD5 ℂ q₀ ∈ derLieSubalgebra ℂ (BlockLie ℂ (q₀ : ℂ)) := by
  change mapD5 ℂ q₀ ∈ (derLieSubalgebra ℂ (BlockLie ℂ (q₀ : ℂ))).toSubmodule
  rw [derLieSubalgebra_toSubmodule_eq_deltaDerivationSubmodule_one]
  exact isDeltaDerivation_mapD5 q₀ 1

/-- Any `g ∈ annQSubmodule ℂ (BlockLie ℂ (q₀ : ℂ))` is a `δ`-derivation (for any `δ : ℂ`) if and
only if `g ∈ Submodule.span ℂ {mapD5 ℂ q₀}`. -/
theorem mem_span_mapD5_iff_of_mem_annQ {q₀ : ℤ} {δ : ℂ}
    {g : Module.End ℂ (BlockLie ℂ (q₀ : ℂ))}
    (hg : g ∈ annQSubmodule ℂ (BlockLie ℂ (q₀ : ℂ))) :
    LieAlgebra.IsDeltaDerivation δ g ↔ g ∈ Submodule.span ℂ {mapD5 ℂ q₀} := by
  constructor
  · intro hδg
    rcases (mem_annQ_blockLie_iff_exists_coeff q₀ g).mp hg with ⟨σ, rfl⟩
    rw [Submodule.mem_span_singleton]
    refine ⟨σ (0, -(2 * q₀)), ?_⟩
    refine ext_basisL fun m i ↦ ?_
    simp only [LinearMap.smul_apply, mapD5_basisL, annQFromCoeff_basisL]
    by_cases hmi : m = 0 ∧ i = -(2 * q₀)
    · rcases hmi with ⟨rfl, rfl⟩
      simp
    · simp only [hmi, ↓reduceIte, smul_zero]
      have hor : m ≠ 0 ∨ (i : ℂ) + 2 * (q₀ : ℂ) ≠ 0 := by
        by_cases hm : m = 0
        · right
          intro hi0
          apply hmi
          refine ⟨hm, Int.cast_injective (α := ℂ) ?_⟩
          push_cast
          linear_combination hi0
        · exact Or.inl hm
      rcases exists_lie_eq_basisL_of_ne hor with ⟨x, y, hxy⟩
      have hbr := (LieAlgebra.isDeltaDerivation_iff.mp hδg) x y
      have hqd0 := (isQuasiDerivationWith_iff.mp
        (isQuasiDerivationWith_zero_of_mem_annQSubmodule hg)) x y
      simp only [LinearMap.zero_apply] at hqd0
      rw [hqd0, smul_zero, hxy, annQFromCoeff_basisL] at hbr
      exact hbr.symm
  · intro hspan
    rw [Submodule.mem_span_singleton] at hspan
    rcases hspan with ⟨c, rfl⟩
    exact (LieAlgebra.deltaDerivationSubmodule ℂ (BlockLie ℂ (q₀ : ℂ)) δ).smul_mem c
      (isDeltaDerivation_mapD5 q₀ δ)

/-- Core coefficient constraints for any `δ`-derivation `φ` of `BlockLie ℂ q` with `δ ≠ 0`:
decomposing `φ` along `qder_blockLie_eq_directSum`, if `δ ≠ 1` then `φ` lies in
`idSpan q ⊔ annQSubmodule` (and in `annQSubmodule` when `δ ≠ 1 / 2`), whereas if `δ = 1` then `φ`
lies in `innLieSubalgebra ⊔ outerSpan ⊔ annQSubmodule`. -/
private theorem deltaDerivation_summand_constraints {q δ : ℂ} (hδ0 : δ ≠ 0)
    {φ : Module.End ℂ (BlockLie ℂ q)} (hφ : LieAlgebra.IsDeltaDerivation δ φ) :
    ∃ (β : {p : ℤ × ℤ // p.1 ≠ 0} →₀ ℂ) (γ : ℂ) (lam : ℤ →₀ ℂ) (μ : ℤ × ℤ →₀ ℂ)
      (f₄ : Module.End ℂ (BlockLie ℂ q)),
      f₄ ∈ annQSubmodule ℂ (BlockLie ℂ q) ∧
      φ = (∑ p ∈ β.support, β p • LieAlgebra.ad ℂ (BlockLie ℂ q) (basisL ℂ q p.1.1 p.1.2)) +
          γ • LinearMap.id +
          (∑ k ∈ lam.support, lam k • mapP ℂ q k) +
          (∑ p ∈ μ.support, μ p • mapH ℂ q p.1 p.2) + f₄ ∧
      ((δ - 1) * (2 * δ - 1) = 0 ∨ γ = 0) ∧
      (∀ p, (δ - 1) * β p = 0) ∧
      (∀ k : ℤ, (δ - 1) * lam k = 0 ∧ (δ = 1 → ((k - 1 : ℤ) : ℂ) + q ≠ 0 → k ≠ 1 → lam k = 0)) ∧
      (δ = 1 → γ + q * lam 1 = 0) ∧
      (∀ d b : ℤ, d ≠ 1 → μ (d, b) = 0) ∧
      (∀ b : ℤ, (δ - 1) * μ (1, b) = 0) := by
  have hqder : φ ∈ (qderLieSubalgebra ℂ (BlockLie ℂ q)).toSubmodule :=
    mem_qderLieSubalgebra_iff.mpr (isQuasiDerivation_iff.mpr
      ⟨δ⁻¹ • φ, isQuasiDerivationWith_inv_smul_of_isDeltaDerivation hδ0 hφ⟩)
  rw [(qder_blockLie_eq_directSum q).1] at hqder
  rcases Submodule.mem_sup.mp hqder with ⟨u0123, hu0123, f₄, hf₄, rfl⟩
  rcases Submodule.mem_sup.mp hu0123 with ⟨u012, hu012, f₃, hf₃, rfl⟩
  rcases Submodule.mem_sup.mp hu012 with ⟨u01, hu01, f₂, hf₂, rfl⟩
  rcases Submodule.mem_sup.mp hu01 with ⟨f₀, hf₀, f₁, hf₁, rfl⟩
  rw [adNonzeroSpan_def] at hf₀
  rcases exists_finsupp_of_mem_span_range' hf₀ with ⟨β, rfl⟩
  rw [idSpan_def, Submodule.mem_span_singleton] at hf₁
  rcases hf₁ with ⟨γ, rfl⟩
  rw [pSpan_def] at hf₂
  rcases exists_finsupp_of_mem_span_range' hf₂ with ⟨lam, rfl⟩
  rw [hSpan_def] at hf₃
  rcases exists_finsupp_of_mem_span_range' hf₃ with ⟨μ, rfl⟩
  set f_ad := ∑ p ∈ β.support, β p • LieAlgebra.ad ℂ (BlockLie ℂ q) (basisL ℂ q p.1.1 p.1.2)
  set f_p := ∑ k ∈ lam.support, lam k • mapP ℂ q k
  set f_h := ∑ p ∈ μ.support, μ p • mapH ℂ q p.1 p.2
  set f_p' := ∑ k ∈ lam.support, lam k • mapPPrime ℂ q k
  set f_h' := ∑ p ∈ μ.support, μ p • mapHPrime ℂ q p.1 p.2
  set φ_sum := f_ad + γ • LinearMap.id + f_p + f_h + f₄
  set φ_rel := f_ad + (2 * γ) • LinearMap.id + f_p' + f_h'
  have hqd_ad : IsQuasiDerivationWith f_ad f_ad := by
    refine isQuasiDerivationWith_finset_sum β.support _ _ fun p _ ↦ ?_
    have hder := innLieSubalgebra_le_derLieSubalgebra (R := ℂ)
      (ad_mem_innLieSubalgebra (basisL ℂ q p.1.1 p.1.2))
    exact ((isQuasiDerivationWith_iff (R := ℂ)).mpr fun x y ↦
      ((mem_derLieSubalgebra_iff.mp hder) x y).symm).smul (β p)
  have hqd_id : IsQuasiDerivationWith (γ • (LinearMap.id : Module.End ℂ (BlockLie ℂ q)))
      ((2 * γ) • LinearMap.id) := by
    have h := (isQuasiDerivationWith_id (R := ℂ) (L := BlockLie ℂ q)).smul γ
    rwa [smul_smul, mul_comm] at h
  have hqd_p : IsQuasiDerivationWith f_p f_p' :=
    isQuasiDerivationWith_finset_sum lam.support _ _ fun k _ ↦
      (isQuasiDerivationWith_mapP q k).smul (lam k)
  have hqd_h : IsQuasiDerivationWith f_h f_h' :=
    isQuasiDerivationWith_finset_sum μ.support _ _ fun p _ ↦
      (isQuasiDerivationWith_mapH q p.1 p.2).smul (μ p)
  have hqd_ann : IsQuasiDerivationWith f₄ 0 :=
    isQuasiDerivationWith_zero_of_mem_annQSubmodule hf₄
  have hqd_rel : IsQuasiDerivationWith φ_sum φ_rel := by
    have h := (((hqd_ad.add hqd_id).add hqd_p).add hqd_h).add hqd_ann
    simpa [φ_sum, φ_rel] using h
  have hqd_inv : IsQuasiDerivationWith φ_sum (δ⁻¹ • φ_sum) :=
    isQuasiDerivationWith_inv_smul_of_isDeltaDerivation hδ0 hφ
  have hrel_on_m : ∀ (a b m i : ℤ), m ≠ 0 → m + a ≠ 0 →
      δ * shiftCoeff φ_rel a b m i = shiftCoeff φ_sum a b m i := by
    intro a b m i hm _
    rcases exists_lie_eq_basisL_of_ne (q := q) (m := m) (i := i) (Or.inl hm) with ⟨x, y, hxy⟩
    have e1 := (isQuasiDerivationWith_iff.mp hqd_rel) x y
    have e2 := (isQuasiDerivationWith_iff.mp hqd_inv) x y
    have heq : φ_rel (basisL ℂ q m i) = δ⁻¹ • φ_sum (basisL ℂ q m i) := by
      rw [← hxy, ← e1, e2, LinearMap.smul_apply]
    have hsmul : (δ • φ_rel) (basisL ℂ q m i) = φ_sum (basisL ℂ q m i) := by
      rw [LinearMap.smul_apply, heq, smul_inv_smul₀ hδ0]
    have hc := congr_arg (fun z ↦ coord z (m + a) (i + b)) hsmul
    simpa only [← shiftCoeff_eq_coord, shiftCoeff_smul] using hc
  -- Shift evaluations
  have hβ_sc : ∀ a b m i : ℤ,
      shiftCoeff f_ad a b m i =
        if ha : a ≠ 0 then
          β ⟨(a, b), ha⟩ * ((m : ℂ) * ((b : ℂ) + q) - (a : ℂ) * ((i : ℂ) + q))
        else 0 := by
    intro a b m i
    dsimp [f_ad]
    rw [shiftCoeff_finset_sum]
    by_cases ha : a ≠ 0
    · rw [dite_eq_left_of_eq_true (eq_true ha)]
      let tgt : {p : ℤ × ℤ // p.1 ≠ 0} := ⟨(a, b), ha⟩
      by_cases hmem : tgt ∈ β.support
      · rw [← Finset.add_sum_erase _ _ hmem]
        have hhead : shiftCoeff (β tgt • LieAlgebra.ad ℂ (BlockLie ℂ q) (basisL ℂ q a b))
            a b m i = β tgt * ((m : ℂ) * ((b : ℂ) + q) - (a : ℂ) * ((i : ℂ) + q)) := by
          simp only [shiftCoeff_smul, shiftCoeff_ad_basisL, and_self, ↓reduceIte]
        have htail : ∑ p ∈ β.support.erase tgt,
            shiftCoeff (β p • LieAlgebra.ad ℂ (BlockLie ℂ q) (basisL ℂ q p.1.1 p.1.2)) a b m i =
              0 := by
          refine Finset.sum_eq_zero fun p hp ↦ ?_
          have hpair : ¬(p.1.1 = a ∧ p.1.2 = b) := fun ⟨h1, h2⟩ ↦
            (Finset.mem_erase.mp hp).1 (Subtype.ext (Prod.ext h1 h2))
          simp only [shiftCoeff_smul, shiftCoeff_ad_basisL, hpair, ↓reduceIte, mul_zero]
        rw [hhead, htail, add_zero]
      · rw [Finsupp.notMem_support_iff.mp hmem, zero_mul]
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        have hpair : ¬(p.1.1 = a ∧ p.1.2 = b) := by
          rintro ⟨h1, h2⟩
          have hp_eq : p = tgt := Subtype.ext (Prod.ext h1 h2)
          exact hmem (hp_eq ▸ hp)
        simp only [shiftCoeff_smul, shiftCoeff_ad_basisL, hpair, ↓reduceIte, mul_zero]
    · push Not at ha; subst ha
      simp only [not_true_eq_false, ↓reduceDIte]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      have hpair : ¬(p.1.1 = 0 ∧ p.1.2 = b) := fun ⟨h1, _⟩ ↦ p.2 h1
      simp only [shiftCoeff_smul, shiftCoeff_ad_basisL, hpair, ↓reduceIte, mul_zero]
  have hp_sc : ∀ a b m i : ℤ,
      shiftCoeff f_p a b m i = if a = 0 then lam (b + 1) * ((i : ℂ) + q) else 0 := by
    intro a b m i
    dsimp [f_p]; rw [shiftCoeff_finset_sum]
    by_cases ha : a = 0
    · subst ha; simp only [↓reduceIte]
      by_cases hmem : b + 1 ∈ lam.support
      · rw [← Finset.add_sum_erase _ _ hmem]
        have hhead : shiftCoeff (lam (b + 1) • mapP ℂ q (b + 1)) 0 b m i =
            lam (b + 1) * ((i : ℂ) + q) := by
          simp only [shiftCoeff_smul, shiftCoeff_mapP, and_self, ↓reduceIte]
        have htail : ∑ k ∈ lam.support.erase (b + 1),
            shiftCoeff (lam k • mapP ℂ q k) 0 b m i = 0 := by
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          have hne : k ≠ b + 1 := (Finset.mem_erase.mp hk).1
          simp only [shiftCoeff_smul, shiftCoeff_mapP, true_and, hne, ↓reduceIte, mul_zero]
        rw [hhead, htail, add_zero]
      · rw [Finsupp.notMem_support_iff.mp hmem, zero_mul]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        by_cases hk : k = b + 1
        · subst hk; rw [Finsupp.notMem_support_iff.mp hmem, zero_smul, shiftCoeff_zero]
        · simp only [shiftCoeff_smul, shiftCoeff_mapP, true_and, hk, ↓reduceIte, mul_zero]
    · simp only [ha, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp only [shiftCoeff_smul, shiftCoeff_mapP, ha, false_and, ↓reduceIte, mul_zero]
  have hp'_sc : ∀ a b m i : ℤ,
      shiftCoeff f_p' a b m i =
        if a = 0 then lam (b + 1) * ((b : ℂ) + (i : ℂ) + 2 * q) else 0 := by
    intro a b m i
    dsimp [f_p']; rw [shiftCoeff_finset_sum]
    by_cases ha : a = 0
    · subst ha; simp only [↓reduceIte]
      by_cases hmem : b + 1 ∈ lam.support
      · rw [← Finset.add_sum_erase _ _ hmem]
        have hhead : shiftCoeff (lam (b + 1) • mapPPrime ℂ q (b + 1)) 0 b m i =
            lam (b + 1) * ((b : ℂ) + (i : ℂ) + 2 * q) := by
          simp only [shiftCoeff_smul, shiftCoeff_mapPPrime, and_self, ↓reduceIte]
        have htail : ∑ k ∈ lam.support.erase (b + 1),
            shiftCoeff (lam k • mapPPrime ℂ q k) 0 b m i = 0 := by
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          have hne : k ≠ b + 1 := (Finset.mem_erase.mp hk).1
          simp only [shiftCoeff_smul, shiftCoeff_mapPPrime, true_and, hne, ↓reduceIte, mul_zero]
        rw [hhead, htail, add_zero]
      · rw [Finsupp.notMem_support_iff.mp hmem, zero_mul]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        by_cases hk : k = b + 1
        · subst hk; rw [Finsupp.notMem_support_iff.mp hmem, zero_smul, shiftCoeff_zero]
        · simp only [shiftCoeff_smul, shiftCoeff_mapPPrime, true_and, hk, ↓reduceIte, mul_zero]
    · simp only [ha, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp only [shiftCoeff_smul, shiftCoeff_mapPPrime, ha, false_and, ↓reduceIte, mul_zero]
  have hh_sc : ∀ a b m i : ℤ, shiftCoeff f_h a b m i = μ (a + 1, b) * (m : ℂ) := by
    intro a b m i
    dsimp [f_h]; rw [shiftCoeff_finset_sum]
    by_cases hmem : (a + 1, b) ∈ μ.support
    · rw [← Finset.add_sum_erase _ _ hmem]
      have hhead : shiftCoeff (μ (a + 1, b) • mapH ℂ q (a + 1) b) a b m i =
          μ (a + 1, b) * (m : ℂ) := by
        simp only [shiftCoeff_smul, shiftCoeff_mapH, and_self, ↓reduceIte]
      have htail : ∑ p ∈ μ.support.erase (a + 1, b),
          shiftCoeff (μ p • mapH ℂ q p.1 p.2) a b m i = 0 := by
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        have hne : ¬(p.1 = a + 1 ∧ p.2 = b) := fun ⟨h1, h2⟩ ↦
          (Finset.mem_erase.mp hp).1 (Prod.ext h1 h2)
        simp only [shiftCoeff_smul, shiftCoeff_mapH, hne, ↓reduceIte, mul_zero]
      rw [hhead, htail, add_zero]
    · rw [Finsupp.notMem_support_iff.mp hmem, zero_mul]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hne : ¬(p.1 = a + 1 ∧ p.2 = b) := by
        rintro ⟨h1, h2⟩
        have hp_eq : p = (a + 1, b) := Prod.ext h1 h2
        exact hmem (hp_eq ▸ hp)
      simp only [shiftCoeff_smul, shiftCoeff_mapH, hne, ↓reduceIte, mul_zero]
  have hh'_sc : ∀ a b m i : ℤ, shiftCoeff f_h' a b m i = μ (a + 1, b) * ((m : ℂ) + (a : ℂ)) := by
    intro a b m i
    dsimp [f_h']; rw [shiftCoeff_finset_sum]
    by_cases hmem : (a + 1, b) ∈ μ.support
    · rw [← Finset.add_sum_erase _ _ hmem]
      have hhead : shiftCoeff (μ (a + 1, b) • mapHPrime ℂ q (a + 1) b) a b m i =
          μ (a + 1, b) * ((m : ℂ) + (a : ℂ)) := by
        simp only [shiftCoeff_smul, shiftCoeff_mapHPrime, and_self, ↓reduceIte]
      have htail : ∑ p ∈ μ.support.erase (a + 1, b),
          shiftCoeff (μ p • mapHPrime ℂ q p.1 p.2) a b m i = 0 := by
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        have hne : ¬(p.1 = a + 1 ∧ p.2 = b) := fun ⟨h1, h2⟩ ↦
          (Finset.mem_erase.mp hp).1 (Prod.ext h1 h2)
        simp only [shiftCoeff_smul, shiftCoeff_mapHPrime, hne, ↓reduceIte, mul_zero]
      rw [hhead, htail, add_zero]
    · rw [Finsupp.notMem_support_iff.mp hmem, zero_mul]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hne : ¬(p.1 = a + 1 ∧ p.2 = b) := by
        rintro ⟨h1, h2⟩
        have hp_eq : p = (a + 1, b) := Prod.ext h1 h2
        exact hmem (hp_eq ▸ hp)
      simp only [shiftCoeff_smul, shiftCoeff_mapHPrime, hne, ↓reduceIte, mul_zero]
  have hf₄_sc : ∀ a b m i : ℤ, m + a ≠ 0 → shiftCoeff f₄ a b m i = 0 := by
    intro a b m i hma
    rw [shiftCoeff_eq_coord]
    exact coord_eq_zero_of_mem_center (mem_annQSubmodule_iff.mp hf₄ _) (Or.inl hma)
  have hmaster : ∀ a b m i : ℤ, m ≠ 0 → m + a ≠ 0 →
      δ * ((if ha : a ≠ 0 then
            β ⟨(a, b), ha⟩ * ((m : ℂ) * ((b : ℂ) + q) - (a : ℂ) * ((i : ℂ) + q))
          else 0) +
          (2 * γ) * (if a = 0 ∧ b = 0 then 1 else 0) +
          (if a = 0 then lam (b + 1) * ((b : ℂ) + (i : ℂ) + 2 * q) else 0) +
          μ (a + 1, b) * ((m : ℂ) + (a : ℂ))) =
        (if ha : a ≠ 0 then
            β ⟨(a, b), ha⟩ * ((m : ℂ) * ((b : ℂ) + q) - (a : ℂ) * ((i : ℂ) + q))
          else 0) +
          γ * (if a = 0 ∧ b = 0 then 1 else 0) +
          (if a = 0 then lam (b + 1) * ((i : ℂ) + q) else 0) +
          μ (a + 1, b) * (m : ℂ) := by
    intro a b m i hm hma
    have h := hrel_on_m a b m i hm hma
    dsimp [φ_rel, φ_sum] at h
    simp only [shiftCoeff_add, shiftCoeff_smul, shiftCoeff_id, hβ_sc, hp_sc, hp'_sc,
      hh_sc, hh'_sc, hf₄_sc a b m i hma, add_zero] at h
    exact h
  refine ⟨β, γ, lam, μ, f₄, hf₄, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- γ constraint
    by_cases hδ_poly : (δ - 1) * (2 * δ - 1) = 0
    · exact Or.inl hδ_poly
    · right
      have hδ1 : δ - 1 ≠ 0 := fun h0 ↦ hδ_poly (by rw [h0, zero_mul])
      have h2δ1 : 2 * δ - 1 ≠ 0 := fun h0 ↦ hδ_poly (by rw [h0, mul_zero])
      have e10 := hmaster 0 0 1 0 (by omega) (by omega)
      have e11 := hmaster 0 0 1 1 (by omega) (by omega)
      have e20 := hmaster 0 0 2 0 (by omega) (by omega)
      simp only [ne_eq, not_true_eq_false, ↓reduceDIte, and_self, ↓reduceIte] at e10 e11 e20
      have hlam1 : (δ - 1) * lam 1 = 0 := by
        push_cast at e10 e11
        linear_combination e11 - e10
      have hlam1_0 : lam 1 = 0 := (mul_eq_zero.mp hlam1).resolve_left hδ1
      have hμ10 : (δ - 1) * μ (1, 0) = 0 := by
        push_cast at e10 e20
        linear_combination e20 - e10
      have hμ10_0 : μ (1, 0) = 0 := (mul_eq_zero.mp hμ10).resolve_left hδ1
      have hγ_eq : (2 * δ - 1) * γ = 0 := by
        simp only [zero_add] at e10
        rw [hlam1_0, hμ10_0] at e10
        push_cast at e10
        linear_combination e10
      exact (mul_eq_zero.mp hγ_eq).resolve_left h2δ1
  · -- ∀ p, (δ - 1) * β p = 0
    rintro ⟨⟨a, b⟩, ha⟩
    dsimp at ha
    let m₀ : ℤ := (a.natAbs : ℤ) + 1
    have hm₀_ne : m₀ ≠ 0 := by omega
    have hm₀_add : m₀ + a ≠ 0 := by omega
    have e0 := hmaster a b m₀ 0 hm₀_ne hm₀_add
    have e1 := hmaster a b m₀ 1 hm₀_ne hm₀_add
    simp only [ne_eq, ha, not_false_eq_true, ↓reduceDIte, false_and, ↓reduceIte, mul_zero,
      add_zero] at e0 e1
    have hprod : (a : ℂ) * ((δ - 1) * β ⟨(a, b), ha⟩) = 0 := by
      push_cast at e0 e1
      linear_combination e0 - e1
    exact (mul_eq_zero.mp hprod).resolve_left (Int.cast_ne_zero.mpr ha)
  · -- ∀ k, (δ - 1) * lam k = 0 ∧ (δ = 1 → (k - 1) + q ≠ 0 → k ≠ 1 → lam k = 0)
    intro k
    have e10 := hmaster 0 (k - 1) 1 0 (by omega) (by omega)
    have e11 := hmaster 0 (k - 1) 1 1 (by omega) (by omega)
    have hk : k - 1 + 1 = k := by omega
    simp only [ne_eq, not_true_eq_false, ↓reduceDIte, true_and, ↓reduceIte, hk] at e10 e11
    refine ⟨?_, fun hδ1 hkq hk1 ↦ ?_⟩
    · push_cast at e10 e11
      linear_combination e11 - e10
    · have hk0 : k - 1 ≠ 0 := by omega
      simp only [hδ1, hk0, ↓reduceIte, mul_zero, zero_add, one_mul] at e10
      have hprod : (((k - 1 : ℤ) : ℂ) + q) * lam k = 0 := by
        push_cast at e10 ⊢
        linear_combination e10
      exact (mul_eq_zero.mp hprod).resolve_left hkq
  · -- δ = 1 → γ + q * lam 1 = 0
    intro hδ1
    have e10 := hmaster 0 0 1 0 (by omega) (by omega)
    simp only [hδ1, ne_eq, not_true_eq_false, ↓reduceDIte, and_self, ↓reduceIte, one_mul] at e10
    push_cast at e10
    linear_combination e10
  · -- ∀ d b, d ≠ 1 → μ (d, b) = 0
    intro d b hd
    let a : ℤ := d - 1
    have ha : a ≠ 0 := by omega
    have ha1 : a + 1 = d := by omega
    let m₁ : ℤ := (a.natAbs : ℤ) + 1
    let m₂ : ℤ := (a.natAbs : ℤ) + 2
    have e10 := hmaster a b m₁ 0 (by omega) (by omega)
    have e11 := hmaster a b m₁ 1 (by omega) (by omega)
    have e20 := hmaster a b m₂ 0 (by omega) (by omega)
    simp only [ne_eq, ha, not_false_eq_true, ↓reduceDIte, false_and, ↓reduceIte, mul_zero,
      add_zero, ha1] at e10 e11 e20
    have hβ_eq : (a : ℂ) * ((δ - 1) * β ⟨(a, b), ha⟩) = 0 := by
      push_cast at e10 e11
      linear_combination e10 - e11
    have hβ_d : (δ - 1) * β ⟨(a, b), ha⟩ = 0 :=
      (mul_eq_zero.mp hβ_eq).resolve_left (Int.cast_ne_zero.mpr ha)
    by_cases hδ1 : δ = 1
    · subst hδ1
      have hprod : (a : ℂ) * μ (d, b) = 0 := by
        push_cast at e10
        linear_combination e10
      exact (mul_eq_zero.mp hprod).resolve_left (Int.cast_ne_zero.mpr ha)
    · have hβ0 : β ⟨(a, b), ha⟩ = 0 :=
        (mul_eq_zero.mp hβ_d).resolve_left (sub_ne_zero.mpr hδ1)
      rw [hβ0, zero_mul, zero_add] at e10 e20
      have hm_diff : (m₂ : ℂ) - (m₁ : ℂ) = 1 := by
        dsimp [m₁, m₂]; push_cast; ring
      have hprod : (δ - 1) * μ (d, b) = 0 := by
        linear_combination (e20 - e10) - (δ * μ (d, b) - μ (d, b)) * hm_diff
      exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hδ1)
  · -- ∀ b, (δ - 1) * μ (1, b) = 0
    intro b
    have e10 := hmaster 0 b 1 0 (by omega) (by omega)
    have e20 := hmaster 0 b 2 0 (by omega) (by omega)
    simp only [ne_eq, not_true_eq_false, ↓reduceDIte, zero_add] at e10 e20
    push_cast at e10 e20
    linear_combination e20 - e10

/-- Direct-sum decomposition of derivations at $q = 0$:
$\mathfrak{Der}(\mathcal{B}(0)) = \mathrm{Inn}(\mathcal{B}(0)) \oplus
\langle D_1, D_2, D_5 \rangle$. -/
theorem der_blockLie_zero_eq_directSum :
    (derLieSubalgebra ℂ (BlockLie ℂ ((0 : ℤ) : ℂ))).toSubmodule =
        (innLieSubalgebra ℂ (BlockLie ℂ ((0 : ℤ) : ℂ))).toSubmodule ⊔
          Submodule.span ℂ {mapD1 ℂ ((0 : ℤ) : ℂ), mapD2 ℂ ((0 : ℤ) : ℂ), mapD5 ℂ 0} ∧
      Disjoint (innLieSubalgebra ℂ (BlockLie ℂ ((0 : ℤ) : ℂ))).toSubmodule
        (Submodule.span ℂ {mapD1 ℂ ((0 : ℤ) : ℂ), mapD2 ℂ ((0 : ℤ) : ℂ), mapD5 ℂ 0}) := by
  set q : ℂ := ((0 : ℤ) : ℂ)
  have hq0 : q = 0 := Int.cast_zero
  refine ⟨le_antisymm ?_ ?_, ?_⟩
  · intro φ hφ
    have hδ1 : LieAlgebra.IsDeltaDerivation (1 : ℂ) φ := by
      rw [derLieSubalgebra_toSubmodule_eq_deltaDerivationSubmodule_one] at hφ
      exact hφ
    rcases deltaDerivation_summand_constraints one_ne_zero hδ1 with
      ⟨β, γ, lam, μ, f₄, hf₄, rfl, _, _, hlam, hγ1, hμ_d, _⟩
    have hγ0 : γ = 0 := by
      have h := hγ1 rfl
      push_cast at h
      linear_combination h
    have hlam_supp : ∀ k ∈ lam.support, k = 1 := by
      intro k hk
      by_contra hk1
      have hkq : ((k - 1 : ℤ) : ℂ) + q ≠ 0 := by
        rw [hq0, add_zero]; exact Int.cast_ne_zero.mpr (by omega)
      exact (Finsupp.mem_support_iff.mp hk) ((hlam k).2 rfl hkq hk1)
    have hfp_eq : (∑ k ∈ lam.support, lam k • mapP ℂ q k) = lam 1 • mapD1 ℂ q := by
      have hp1 : mapP ℂ q 1 = mapD1 ℂ q := by
        rw [mapP_one_eq, hq0, zero_smul, add_zero]
      by_cases h1 : (1 : ℤ) ∈ lam.support
      · have hsub : lam.support = {1} := Finset.ext fun k ↦
          ⟨fun hk ↦ Finset.mem_singleton.mpr (hlam_supp k hk),
            fun hk ↦ (Finset.mem_singleton.mp hk) ▸ h1⟩
        rw [hsub, Finset.sum_singleton, hp1]
      · have hemp : lam.support = ∅ := Finset.eq_empty_of_forall_notMem fun k hk ↦
          h1 ((hlam_supp k hk) ▸ hk)
        rw [hemp, Finset.sum_empty, Finsupp.notMem_support_iff.mp h1, zero_smul]
    have hfh_decomp : (∑ p ∈ μ.support, μ p • mapH ℂ q p.1 p.2) - μ (1, 0) • mapD2 ℂ q ∈
        (innLieSubalgebra ℂ (BlockLie ℂ q)).toSubmodule := by
      have hsum_eq : ∑ p ∈ μ.support, μ p • mapH ℂ q p.1 p.2 =
          μ (1, 0) • mapD2 ℂ q +
            ∑ p ∈ μ.support.erase (1, 0), μ p • mapH ℂ q p.1 p.2 := by
        by_cases hm : ((1 : ℤ), (0 : ℤ)) ∈ μ.support
        · rw [← Finset.add_sum_erase _ _ hm, mapH_one_zero_eq_mapD2]
        · rw [Finset.erase_eq_of_notMem hm, Finsupp.notMem_support_iff.mp hm, zero_smul, zero_add]
      rw [hsum_eq, add_sub_cancel_left]
      refine Submodule.sum_mem _ fun p hp ↦ ?_
      rcases Finset.mem_erase.mp hp with ⟨hp_ne, hp_mem⟩
      by_cases hd1 : p.1 = 1
      · have hb0 : p.2 ≠ 0 := fun hb ↦ hp_ne (Prod.ext hd1 hb)
        have hbp : (p.2 : ℂ) + q ≠ 0 := by rw [hq0, add_zero]; exact Int.cast_ne_zero.mpr hb0
        rcases p with ⟨d, b⟩
        dsimp at hd1 hb0 hbp
        subst hd1
        rw [mapH_one_eq_inv_smul_ad hbp]
        exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (ad_mem_innLieSubalgebra _))
      · exfalso
        exact (Finsupp.mem_support_iff.mp hp_mem) (hμ_d p.1 p.2 hd1)
    set g_inn := (∑ p ∈ β.support, β p • LieAlgebra.ad ℂ (BlockLie ℂ q) (basisL ℂ q p.1.1 p.1.2)) +
      ((∑ p ∈ μ.support, μ p • mapH ℂ q p.1 p.2) - μ (1, 0) • mapD2 ℂ q)
    have hginn_mem : g_inn ∈ (innLieSubalgebra ℂ (BlockLie ℂ q)).toSubmodule :=
      add_mem (Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ (ad_mem_innLieSubalgebra _))
        hfh_decomp
    have hf₄_in_der : f₄ ∈ (derLieSubalgebra ℂ (BlockLie ℂ q)).toSubmodule := by
      have hf₄_eq : f₄ = ((∑ p ∈ β.support,
            β p • LieAlgebra.ad ℂ (BlockLie ℂ q) (basisL ℂ q p.1.1 p.1.2)) +
          γ • LinearMap.id +
          (∑ k ∈ lam.support, lam k • mapP ℂ q k) +
          (∑ p ∈ μ.support, μ p • mapH ℂ q p.1 p.2) + f₄) -
          (g_inn + lam 1 • mapD1 ℂ q + μ (1, 0) • mapD2 ℂ q) := by
        rw [hγ0, zero_smul, hfp_eq]; dsimp [g_inn]; abel
      rw [hf₄_eq]
      exact sub_mem hφ (add_mem (add_mem (innLieSubalgebra_le_derLieSubalgebra hginn_mem)
        (Submodule.smul_mem _ _ (mapD1_mem_derLieSubalgebra q)))
        (Submodule.smul_mem _ _ (mapD2_mem_derLieSubalgebra q)))
    have hf₄_δ : LieAlgebra.IsDeltaDerivation (1 : ℂ) f₄ := by
      rw [derLieSubalgebra_toSubmodule_eq_deltaDerivationSubmodule_one] at hf₄_in_der
      exact hf₄_in_der
    have hf₄_span : f₄ ∈ Submodule.span ℂ {mapD5 ℂ 0} :=
      (mem_span_mapD5_iff_of_mem_annQ hf₄).mp hf₄_δ
    rw [Submodule.mem_span_singleton] at hf₄_span
    rcases hf₄_span with ⟨c₅, hc₅⟩
    have htot : (∑ p ∈ β.support,
          β p • LieAlgebra.ad ℂ (BlockLie ℂ q) (basisL ℂ q p.1.1 p.1.2)) +
        γ • LinearMap.id +
        (∑ k ∈ lam.support, lam k • mapP ℂ q k) +
        (∑ p ∈ μ.support, μ p • mapH ℂ q p.1 p.2) + f₄ =
        g_inn + (lam 1 • mapD1 ℂ q + μ (1, 0) • mapD2 ℂ q + c₅ • mapD5 ℂ 0) := by
      rw [hγ0, zero_smul, hfp_eq, ← hc₅]; dsimp [g_inn]; abel
    rw [htot]
    refine add_mem (Submodule.mem_sup_left hginn_mem) (Submodule.mem_sup_right ?_)
    refine add_mem (add_mem ?_ ?_) ?_
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr (Or.inl rfl)))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr (Or.inr rfl)))
  · refine sup_le innLieSubalgebra_le_derLieSubalgebra ?_
    rw [Submodule.span_le]
    rintro f (rfl | rfl | rfl)
    · exact mapD1_mem_derLieSubalgebra q
    · exact mapD2_mem_derLieSubalgebra q
    · exact mapD5_mem_derLieSubalgebra 0
  · rw [disjoint_iff]
    ext f
    simp only [Submodule.mem_inf, Submodule.mem_bot]
    refine ⟨fun ⟨hinn, hout⟩ ↦ ?_, fun hf ↦ by simp [hf]⟩
    rw [(inn_blockLie_eq_directSum q).1] at hinn
    rcases Submodule.mem_sup.mp hinn with ⟨f₀, hf₀, fh1, hfh1, rfl⟩
    rw [Submodule.mem_span_insert] at hout
    rcases hout with ⟨c₁, z₁, hz₁, heq₁⟩
    rw [Submodule.mem_span_insert] at hz₁
    rcases hz₁ with ⟨c₂, z₂, hz₂, rfl⟩
    rw [Submodule.mem_span_singleton] at hz₂
    rcases hz₂ with ⟨c₅, rfl⟩
    have hp1 : mapD1 ℂ q = mapP ℂ q 1 := by
      rw [mapP_one_eq, hq0, zero_smul, add_zero]
    have hh1 : mapD2 ℂ q = mapH ℂ q 1 0 := (mapH_one_zero_eq_mapD2 (q := q)).symm
    have hd5_ann : c₅ • mapD5 ℂ 0 ∈ annQSubmodule ℂ (BlockLie ℂ q) := by
      refine Submodule.smul_mem _ _ ?_
      rw [mem_annQ_blockLie_iff_exists_coeff]
      refine ⟨fun p ↦ if p.1 = 0 ∧ p.2 = 0 then 1 else 0, ?_⟩
      refine ext_basisL fun m i ↦ ?_
      simp only [mapD5_basisL, mul_zero, neg_zero, annQFromCoeff_basisL]
      split_ifs <;> simp
    have hfh_mem : fh1 - c₂ • mapH ℂ q 1 0 ∈ hSpan q := by
      refine sub_mem ?_ ?_
      · have hle : hOneNonCentralSpan q ≤ hSpan q := by
          rw [hOneNonCentralSpan_def, hSpan_def, Submodule.span_le]
          rintro _ ⟨k, rfl⟩
          exact Submodule.subset_span ⟨(1, k.1), rfl⟩
        exact hle hfh1
      · rw [hSpan_def]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(1, 0), rfl⟩)
    have hp_mem : -(c₁ • mapP ℂ q 1) ∈ pSpan q := by
      rw [pSpan_def]
      exact neg_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    have hsum0 : f₀ + 0 + (-(c₁ • mapP ℂ q 1)) + (fh1 - c₂ • mapH ℂ q 1 0) +
        (-(c₅ • mapD5 ℂ 0)) = 0 := by
      rw [hp1, hh1] at heq₁
      have hsub := sub_eq_zero.mpr heq₁
      calc f₀ + 0 + (-(c₁ • mapP ℂ q 1)) + (fh1 - c₂ • mapH ℂ q 1 0) + (-(c₅ • mapD5 ℂ 0))
          = (f₀ + fh1) - (c₁ • mapP ℂ q 1 + (c₂ • mapH ℂ q 1 0 + c₅ • mapD5 ℂ 0)) := by abel
        _ = 0 := hsub
    have h5 := qderSummands_eq_zero_of_sum_eq_zero hf₀ (zero_mem _)
      hp_mem hfh_mem (neg_mem hd5_ann) hsum0
    have hc₁0 : c₁ • mapD1 ℂ q = 0 := by
      rw [hp1]; exact neg_eq_zero.mp h5.2.2.1
    have hc₅0 : c₅ • mapD5 ℂ 0 = 0 := neg_eq_zero.mp h5.2.2.2.2
    have hfh_eq : fh1 = c₂ • mapH ℂ q 1 0 := sub_eq_zero.mp h5.2.2.2.1
    have hsc_fh1 : shiftCoeff fh1 0 0 1 0 = 0 := by
      rw [hOneNonCentralSpan_def] at hfh1
      rcases exists_finsupp_of_mem_span_range' hfh1 with ⟨κ, rfl⟩
      rw [shiftCoeff_finset_sum]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hk0 : k.1 ≠ 0 := fun h0 ↦ k.2 (by rw [h0, hq0, Int.cast_zero, add_zero])
      rw [shiftCoeff_smul, shiftCoeff_mapH]
      simp only [zero_add, true_and, hk0, ↓reduceIte, mul_zero]
    have hsc_rhs := congr_arg (fun g ↦ shiftCoeff g 0 0 1 0) hfh_eq
    rw [hsc_fh1, shiftCoeff_smul, shiftCoeff_mapH] at hsc_rhs
    simp only [zero_add, and_self, ↓reduceIte, Int.cast_one, mul_one] at hsc_rhs
    have hc₂0 : c₂ = 0 := hsc_rhs.symm
    rw [heq₁, hc₁0, hc₂0, zero_smul, hc₅0, add_zero, add_zero]

/-- Direct-sum decomposition of derivations for `q₀ : ℤ` with `q₀ ≠ 0`:
$\mathfrak{Der}(\mathcal{B}(q_0)) = \mathrm{Inn}(\mathcal{B}(q_0)) \oplus
\langle D_1, D_3, D_4, D_5 \rangle$. -/
theorem der_blockLie_int_ne_zero_eq_directSum {q₀ : ℤ} (hq₀ : q₀ ≠ 0) :
    (derLieSubalgebra ℂ (BlockLie ℂ (q₀ : ℂ))).toSubmodule =
        (innLieSubalgebra ℂ (BlockLie ℂ (q₀ : ℂ))).toSubmodule ⊔
          Submodule.span ℂ {mapD1 ℂ (q₀ : ℂ), mapD3 ℂ q₀, mapD4 ℂ q₀, mapD5 ℂ q₀} ∧
      Disjoint (innLieSubalgebra ℂ (BlockLie ℂ (q₀ : ℂ))).toSubmodule
        (Submodule.span ℂ {mapD1 ℂ (q₀ : ℂ), mapD3 ℂ q₀, mapD4 ℂ q₀, mapD5 ℂ q₀}) := by
  set q : ℂ := (q₀ : ℂ)
  refine ⟨le_antisymm ?_ ?_, ?_⟩
  · intro φ hφ
    have hδ1 : LieAlgebra.IsDeltaDerivation (1 : ℂ) φ := by
      have hm : φ ∈ LieAlgebra.deltaDerivationSubmodule ℂ (BlockLie ℂ q) 1 := by
        rwa [← derLieSubalgebra_toSubmodule_eq_deltaDerivationSubmodule_one]
      exact hm
    rcases deltaDerivation_summand_constraints one_ne_zero hδ1 with
      ⟨β, γ, lam, μ, f₄, hf₄, rfl, _, _, hlam, hγ1, hμ_d, _⟩
    have hγ_eq : γ = -q * lam 1 := by linear_combination hγ1 rfl
    have hlam_supp : ∀ k ∈ lam.support, k = 1 ∨ k = 1 - q₀ := by
      intro k hk
      by_cases hk1 : k = 1
      · exact Or.inl hk1
      · right
        by_contra hkne
        have hkq : ((k - 1 : ℤ) : ℂ) + q ≠ 0 := by
          intro h0
          apply hkne
          have hcast : ((k - 1 + q₀ : ℤ) : ℂ) = 0 := by
            dsimp [q] at h0; push_cast at h0 ⊢; exact h0
          have hz := Int.cast_eq_zero.mp hcast
          omega
        exact (Finsupp.mem_support_iff.mp hk) ((hlam k).2 rfl hkq hk1)
    have h1_ne_1sub : (1 : ℤ) ≠ 1 - q₀ := by omega
    have hfp_eq : γ • (LinearMap.id : Module.End ℂ (BlockLie ℂ q)) +
        (∑ k ∈ lam.support, lam k • mapP ℂ q k) =
        lam 1 • mapD1 ℂ q + lam (1 - q₀) • mapD4 ℂ q₀ := by
      have hsub : lam.support ⊆ ({1, 1 - q₀} : Finset ℤ) := fun k hk ↦ by
        rcases hlam_supp k hk with rfl | rfl <;> simp
      have hsum_sub : (∑ k ∈ lam.support, lam k • mapP ℂ q k) =
          ∑ k ∈ ({1, 1 - q₀} : Finset ℤ), lam k • mapP ℂ q k :=
        Finset.sum_subset hsub fun k _ hnot ↦ by
          rw [Finsupp.notMem_support_iff.mp hnot, zero_smul]
      rw [hsum_sub, Finset.sum_pair h1_ne_1sub, mapP_one_eq, mapP_one_sub_eq_mapD4, hγ_eq]
      simp only [smul_add, smul_smul]
      have hcancel : (-q * lam 1) • (LinearMap.id : Module.End ℂ (BlockLie ℂ q)) +
          (lam 1 • mapD1 ℂ q + (lam 1 * q) • LinearMap.id) = lam 1 • mapD1 ℂ q := by
        have hcomm : -q * lam 1 + lam 1 * q = 0 := by ring
        calc (-q * lam 1) • (LinearMap.id : Module.End ℂ (BlockLie ℂ q)) +
              (lam 1 • mapD1 ℂ q + (lam 1 * q) • LinearMap.id)
            = lam 1 • mapD1 ℂ q + ((-q * lam 1 + lam 1 * q) • LinearMap.id) := by
              rw [add_smul]; abel
          _ = lam 1 • mapD1 ℂ q := by rw [hcomm, zero_smul, add_zero]
      rw [← add_assoc, hcancel]
    have hfh_decomp : (∑ p ∈ μ.support, μ p • mapH ℂ q p.1 p.2) - μ (1, -q₀) • mapD3 ℂ q₀ ∈
        (innLieSubalgebra ℂ (BlockLie ℂ q)).toSubmodule := by
      have hsum_eq : ∑ p ∈ μ.support, μ p • mapH ℂ q p.1 p.2 =
          μ (1, -q₀) • mapD3 ℂ q₀ +
            ∑ p ∈ μ.support.erase (1, -q₀), μ p • mapH ℂ q p.1 p.2 := by
        by_cases hm : ((1 : ℤ), -q₀) ∈ μ.support
        · rw [← Finset.add_sum_erase _ _ hm, mapH_one_neg_eq_mapD3]
        · rw [Finset.erase_eq_of_notMem hm, Finsupp.notMem_support_iff.mp hm, zero_smul, zero_add]
      rw [hsum_eq, add_sub_cancel_left]
      refine Submodule.sum_mem _ fun p hp ↦ ?_
      rcases Finset.mem_erase.mp hp with ⟨hp_ne, hp_mem⟩
      by_cases hd1 : p.1 = 1
      · have hb_ne : p.2 ≠ -q₀ := fun hb ↦ hp_ne (Prod.ext hd1 hb)
        have hbp : (p.2 : ℂ) + q ≠ 0 := by
          intro h0
          apply hb_ne
          have hcast : ((p.2 + q₀ : ℤ) : ℂ) = 0 := by
            dsimp [q] at h0; push_cast at h0 ⊢; exact h0
          have hz := Int.cast_eq_zero.mp hcast
          omega
        rcases p with ⟨d, b⟩
        dsimp at hd1 hbp
        subst hd1
        rw [mapH_one_eq_inv_smul_ad hbp]
        exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (ad_mem_innLieSubalgebra _))
      · exfalso
        exact (Finsupp.mem_support_iff.mp hp_mem) (hμ_d p.1 p.2 hd1)
    set g_inn := (∑ p ∈ β.support, β p • LieAlgebra.ad ℂ (BlockLie ℂ q) (basisL ℂ q p.1.1 p.1.2)) +
      ((∑ p ∈ μ.support, μ p • mapH ℂ q p.1 p.2) - μ (1, -q₀) • mapD3 ℂ q₀)
    have hginn_mem : g_inn ∈ (innLieSubalgebra ℂ (BlockLie ℂ q)).toSubmodule :=
      add_mem (Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ (ad_mem_innLieSubalgebra _))
        hfh_decomp
    have hf₄_in_der : f₄ ∈ (derLieSubalgebra ℂ (BlockLie ℂ q)).toSubmodule := by
      have hf₄_eq : f₄ = ((∑ p ∈ β.support,
            β p • LieAlgebra.ad ℂ (BlockLie ℂ q) (basisL ℂ q p.1.1 p.1.2)) +
          γ • LinearMap.id +
          (∑ k ∈ lam.support, lam k • mapP ℂ q k) +
          (∑ p ∈ μ.support, μ p • mapH ℂ q p.1 p.2) + f₄) -
          (g_inn + lam 1 • mapD1 ℂ q + μ (1, -q₀) • mapD3 ℂ q₀ +
            lam (1 - q₀) • mapD4 ℂ q₀) := by
        have h12 : (∑ p ∈ β.support,
              β p • LieAlgebra.ad ℂ (BlockLie ℂ q) (basisL ℂ q p.1.1 p.1.2)) +
            γ • LinearMap.id +
            (∑ k ∈ lam.support, lam k • mapP ℂ q k) =
            (∑ p ∈ β.support,
              β p • LieAlgebra.ad ℂ (BlockLie ℂ q) (basisL ℂ q p.1.1 p.1.2)) +
            (lam 1 • mapD1 ℂ q + lam (1 - q₀) • mapD4 ℂ q₀) := by
          rw [add_assoc, hfp_eq]
        rw [h12]; dsimp [g_inn]; abel
      rw [hf₄_eq]
      exact sub_mem hφ (add_mem (add_mem (add_mem
        (innLieSubalgebra_le_derLieSubalgebra hginn_mem)
        (Submodule.smul_mem _ _ (mapD1_mem_derLieSubalgebra q)))
        (Submodule.smul_mem _ _ (mapD3_mem_derLieSubalgebra q₀)))
        (Submodule.smul_mem _ _ (mapD4_mem_derLieSubalgebra q₀)))
    rw [derLieSubalgebra_toSubmodule_eq_deltaDerivationSubmodule_one] at hf₄_in_der
    have hf₄_span : f₄ ∈ Submodule.span ℂ {mapD5 ℂ q₀} :=
      (mem_span_mapD5_iff_of_mem_annQ hf₄).mp hf₄_in_der
    rw [Submodule.mem_span_singleton] at hf₄_span
    rcases hf₄_span with ⟨c₅, hc₅⟩
    have htot : (∑ p ∈ β.support,
          β p • LieAlgebra.ad ℂ (BlockLie ℂ q) (basisL ℂ q p.1.1 p.1.2)) +
        γ • LinearMap.id +
        (∑ k ∈ lam.support, lam k • mapP ℂ q k) +
        (∑ p ∈ μ.support, μ p • mapH ℂ q p.1 p.2) + f₄ =
        g_inn + (lam 1 • mapD1 ℂ q + μ (1, -q₀) • mapD3 ℂ q₀ +
          lam (1 - q₀) • mapD4 ℂ q₀ + c₅ • mapD5 ℂ q₀) := by
      have h12 : (∑ p ∈ β.support,
            β p • LieAlgebra.ad ℂ (BlockLie ℂ q) (basisL ℂ q p.1.1 p.1.2)) +
          γ • LinearMap.id +
          (∑ k ∈ lam.support, lam k • mapP ℂ q k) =
          (∑ p ∈ β.support,
            β p • LieAlgebra.ad ℂ (BlockLie ℂ q) (basisL ℂ q p.1.1 p.1.2)) +
          (lam 1 • mapD1 ℂ q + lam (1 - q₀) • mapD4 ℂ q₀) := by
        rw [add_assoc, hfp_eq]
      rw [h12, ← hc₅]; dsimp [g_inn]; abel
    rw [htot]
    refine add_mem (Submodule.mem_sup_left hginn_mem) (Submodule.mem_sup_right ?_)
    refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr (Or.inl rfl)))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr (Or.inr (Or.inl rfl))))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr (Or.inr (Or.inr rfl))))
  · refine sup_le innLieSubalgebra_le_derLieSubalgebra ?_
    rw [Submodule.span_le]
    rintro f (rfl | rfl | rfl | rfl)
    · exact mapD1_mem_derLieSubalgebra q
    · exact mapD3_mem_derLieSubalgebra q₀
    · exact mapD4_mem_derLieSubalgebra q₀
    · exact mapD5_mem_derLieSubalgebra q₀
  · rw [disjoint_iff]
    ext f
    simp only [Submodule.mem_inf, Submodule.mem_bot]
    refine ⟨fun ⟨hinn, hout⟩ ↦ ?_, fun hf ↦ by simp [hf]⟩
    rw [(inn_blockLie_eq_directSum q).1] at hinn
    rcases Submodule.mem_sup.mp hinn with ⟨f₀, hf₀, fh1, hfh1, rfl⟩
    rw [Submodule.mem_span_insert] at hout
    rcases hout with ⟨c₁, z₁, hz₁, heq₁⟩
    rw [Submodule.mem_span_insert] at hz₁
    rcases hz₁ with ⟨c₃, z₂, hz₂, rfl⟩
    rw [Submodule.mem_span_insert] at hz₂
    rcases hz₂ with ⟨c₄, z₃, hz₃, rfl⟩
    rw [Submodule.mem_span_singleton] at hz₃
    rcases hz₃ with ⟨c₅, rfl⟩
    have hd1_eq : mapD1 ℂ q = mapP ℂ q 1 - q • LinearMap.id := by rw [mapP_one_eq]; abel
    have hd3_eq : mapD3 ℂ q₀ = mapH ℂ q 1 (-q₀) := (mapH_one_neg_eq_mapD3 (R := ℂ) q₀).symm
    have hd4_eq : mapD4 ℂ q₀ = mapP ℂ q (1 - q₀) := (mapP_one_sub_eq_mapD4 (R := ℂ) q₀).symm
    have hd5_ann : c₅ • mapD5 ℂ q₀ ∈ annQSubmodule ℂ (BlockLie ℂ q) := by
      refine Submodule.smul_mem _ _ ?_
      rw [mem_annQ_blockLie_iff_exists_coeff]
      refine ⟨fun p ↦ if p.1 = 0 ∧ p.2 = -(2 * q₀) then 1 else 0, ?_⟩
      refine ext_basisL fun m i ↦ ?_
      simp only [mapD5_basisL, annQFromCoeff_basisL]
      split_ifs <;> simp
    have hfh_mem : fh1 - c₃ • mapH ℂ q 1 (-q₀) ∈ hSpan q := by
      refine sub_mem ?_ ?_
      · have hle : hOneNonCentralSpan q ≤ hSpan q := by
          rw [hOneNonCentralSpan_def, hSpan_def, Submodule.span_le]
          rintro _ ⟨k, rfl⟩
          exact Submodule.subset_span ⟨(1, k.1), rfl⟩
        exact hle hfh1
      · rw [hSpan_def]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(1, -q₀), rfl⟩)
    have hp_mem : -(c₁ • mapP ℂ q 1 + c₄ • mapP ℂ q (1 - q₀)) ∈ pSpan q := by
      rw [pSpan_def]
      exact neg_mem (add_mem
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1 - q₀, rfl⟩)))
    have hid_mem : (c₁ * q) • (LinearMap.id : Module.End ℂ (BlockLie ℂ q)) ∈ idSpan q := by
      rw [idSpan_def]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    have hsum0 : f₀ + (c₁ * q) • LinearMap.id +
        (-(c₁ • mapP ℂ q 1 + c₄ • mapP ℂ q (1 - q₀))) +
        (fh1 - c₃ • mapH ℂ q 1 (-q₀)) + (-(c₅ • mapD5 ℂ q₀)) = 0 := by
      rw [hd1_eq, hd3_eq, hd4_eq, smul_sub, smul_smul] at heq₁
      have hsub := sub_eq_zero.mpr heq₁
      calc f₀ + (c₁ * q) • LinearMap.id +
            (-(c₁ • mapP ℂ q 1 + c₄ • mapP ℂ q (1 - q₀))) +
            (fh1 - c₃ • mapH ℂ q 1 (-q₀)) + (-(c₅ • mapD5 ℂ q₀))
          = (f₀ + fh1) - ((c₁ • mapP ℂ q 1 - (c₁ * q) • LinearMap.id) +
              (c₃ • mapH ℂ q 1 (-q₀) + (c₄ • mapP ℂ q (1 - q₀) + c₅ • mapD5 ℂ q₀))) := by abel
        _ = 0 := hsub
    have h5 := qderSummands_eq_zero_of_sum_eq_zero hf₀ hid_mem hp_mem hfh_mem
      (neg_mem hd5_ann) hsum0
    have hc₁0 : c₁ = 0 := by
      have hid0 := h5.2.1
      have hsc := congr_arg (fun g ↦ shiftCoeff g 0 0 1 0) hid0
      simp only [shiftCoeff_smul, shiftCoeff_id, and_self, ↓reduceIte, mul_one,
        shiftCoeff_zero] at hsc
      exact (mul_eq_zero.mp hsc).resolve_right (Int.cast_ne_zero.mpr hq₀)
    have hc₄0 : c₄ • mapD4 ℂ q₀ = 0 := by
      have hp0 := neg_eq_zero.mp h5.2.2.1
      rw [hc₁0, zero_smul, zero_add, ← hd4_eq] at hp0
      exact hp0
    have hc₅0 : c₅ • mapD5 ℂ q₀ = 0 := neg_eq_zero.mp h5.2.2.2.2
    have hfh_eq : fh1 = c₃ • mapH ℂ q 1 (-q₀) := sub_eq_zero.mp h5.2.2.2.1
    have hsc_fh1 : shiftCoeff fh1 0 (-q₀) 1 0 = 0 := by
      rw [hOneNonCentralSpan_def] at hfh1
      rcases exists_finsupp_of_mem_span_range' hfh1 with ⟨κ, rfl⟩
      rw [shiftCoeff_finset_sum]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hkne : k.1 ≠ -q₀ := fun hk ↦ k.2 (by dsimp [q]; rw [hk]; push_cast; ring)
      rw [shiftCoeff_smul, shiftCoeff_mapH]
      simp only [zero_add, true_and, hkne, ↓reduceIte, mul_zero]
    have hsc_rhs := congr_arg (fun g ↦ shiftCoeff g 0 (-q₀) 1 0) hfh_eq
    rw [hsc_fh1, shiftCoeff_smul, shiftCoeff_mapH] at hsc_rhs
    simp only [zero_add, and_self, ↓reduceIte, Int.cast_one, mul_one] at hsc_rhs
    have hc₃0 : c₃ = 0 := hsc_rhs.symm
    rw [heq₁, hc₁0, zero_smul, hc₃0, zero_smul, hc₄0, hc₅0, add_zero, add_zero, add_zero]

/-- Direct-sum decomposition of derivations for non-integer `q ∉ ℤ`:
$\mathfrak{Der}(\mathcal{B}(q)) = \mathrm{Inn}(\mathcal{B}(q)) \oplus \langle D_1 \rangle$. -/
theorem der_blockLie_not_int_eq_directSum {q : ℂ} (hq : ∀ n : ℤ, q ≠ (n : ℂ)) :
    (derLieSubalgebra ℂ (BlockLie ℂ q)).toSubmodule =
        (innLieSubalgebra ℂ (BlockLie ℂ q)).toSubmodule ⊔ Submodule.span ℂ {mapD1 ℂ q} ∧
      Disjoint (innLieSubalgebra ℂ (BlockLie ℂ q)).toSubmodule (Submodule.span ℂ {mapD1 ℂ q}) := by
  refine ⟨le_antisymm ?_ ?_, ?_⟩
  · intro φ hφ
    have hδ1 : LieAlgebra.IsDeltaDerivation (1 : ℂ) φ := by
      have hm : φ ∈ LieAlgebra.deltaDerivationSubmodule ℂ (BlockLie ℂ q) 1 := by
        rwa [← derLieSubalgebra_toSubmodule_eq_deltaDerivationSubmodule_one]
      exact hm
    rcases deltaDerivation_summand_constraints one_ne_zero hδ1 with
      ⟨β, γ, lam, μ, f₄, hf₄, rfl, _, _, hlam, hγ1, hμ_d, _⟩
    rw [annQ_blockLie_eq_bot_of_not_int hq, Submodule.mem_bot] at hf₄
    subst hf₄
    have hγ_eq : γ = -q * lam 1 := by linear_combination hγ1 rfl
    have hlam_supp : ∀ k ∈ lam.support, k = 1 := by
      intro k hk
      by_contra hk1
      have hkq : ((k - 1 : ℤ) : ℂ) + q ≠ 0 := by
        intro h0; exact hq (1 - k) (by push_cast at h0 ⊢; linear_combination h0)
      exact (Finsupp.mem_support_iff.mp hk) ((hlam k).2 rfl hkq hk1)
    have hfp_eq : γ • (LinearMap.id : Module.End ℂ (BlockLie ℂ q)) +
        (∑ k ∈ lam.support, lam k • mapP ℂ q k) = lam 1 • mapD1 ℂ q := by
      have hsub : lam.support ⊆ ({1} : Finset ℤ) := fun k hk ↦
        Finset.mem_singleton.mpr (hlam_supp k hk)
      have hsum_sub : (∑ k ∈ lam.support, lam k • mapP ℂ q k) =
          ∑ k ∈ ({1} : Finset ℤ), lam k • mapP ℂ q k :=
        Finset.sum_subset hsub fun k _ hnot ↦ by
          rw [Finsupp.notMem_support_iff.mp hnot, zero_smul]
      rw [hsum_sub, Finset.sum_singleton, mapP_one_eq, hγ_eq, smul_add, smul_smul]
      have hcomm : -q * lam 1 + lam 1 * q = 0 := by ring
      calc (-q * lam 1) • (LinearMap.id : Module.End ℂ (BlockLie ℂ q)) +
            (lam 1 • mapD1 ℂ q + (lam 1 * q) • LinearMap.id)
          = lam 1 • mapD1 ℂ q + ((-q * lam 1 + lam 1 * q) • LinearMap.id) := by
            rw [add_smul]; abel
        _ = lam 1 • mapD1 ℂ q := by rw [hcomm, zero_smul, add_zero]
    have hfh_inn : (∑ p ∈ μ.support, μ p • mapH ℂ q p.1 p.2) ∈
        (innLieSubalgebra ℂ (BlockLie ℂ q)).toSubmodule := by
      refine Submodule.sum_mem _ fun p hp ↦ ?_
      by_cases hd1 : p.1 = 1
      · rcases p with ⟨d, b⟩
        dsimp at hd1; subst hd1
        have hbq : (b : ℂ) + q ≠ 0 := fun h0 ↦ hq (-b) (by push_cast; linear_combination h0)
        rw [mapH_one_eq_inv_smul_ad hbq]
        exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (ad_mem_innLieSubalgebra _))
      · exfalso
        exact (Finsupp.mem_support_iff.mp hp) (hμ_d p.1 p.2 hd1)
    have htot : (∑ p ∈ β.support,
          β p • LieAlgebra.ad ℂ (BlockLie ℂ q) (basisL ℂ q p.1.1 p.1.2)) +
        γ • LinearMap.id +
        (∑ k ∈ lam.support, lam k • mapP ℂ q k) +
        (∑ p ∈ μ.support, μ p • mapH ℂ q p.1 p.2) + 0 =
        ((∑ p ∈ β.support,
            β p • LieAlgebra.ad ℂ (BlockLie ℂ q) (basisL ℂ q p.1.1 p.1.2)) +
          (∑ p ∈ μ.support, μ p • mapH ℂ q p.1 p.2)) + lam 1 • mapD1 ℂ q := by
      have h12 : (∑ p ∈ β.support,
            β p • LieAlgebra.ad ℂ (BlockLie ℂ q) (basisL ℂ q p.1.1 p.1.2)) +
          γ • LinearMap.id +
          (∑ k ∈ lam.support, lam k • mapP ℂ q k) =
          (∑ p ∈ β.support,
            β p • LieAlgebra.ad ℂ (BlockLie ℂ q) (basisL ℂ q p.1.1 p.1.2)) +
          lam 1 • mapD1 ℂ q := by
        rw [add_assoc, hfp_eq]
      rw [h12]; abel
    rw [htot]
    refine add_mem (Submodule.mem_sup_left (add_mem ?_ hfh_inn))
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
    exact Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ (ad_mem_innLieSubalgebra _)
  · refine sup_le innLieSubalgebra_le_derLieSubalgebra ?_
    rw [Submodule.span_singleton_le_iff_mem]
    exact mapD1_mem_derLieSubalgebra q
  · rw [disjoint_iff]
    ext f
    simp only [Submodule.mem_inf, Submodule.mem_bot]
    refine ⟨fun ⟨hinn, hout⟩ ↦ ?_, fun hf ↦ by simp [hf]⟩
    rw [(inn_blockLie_eq_directSum q).1] at hinn
    rcases Submodule.mem_sup.mp hinn with ⟨f₀, hf₀, fh1, hfh1, rfl⟩
    rw [Submodule.mem_span_singleton] at hout
    rcases hout with ⟨c₁, heq₁⟩
    have hd1_eq : mapD1 ℂ q = mapP ℂ q 1 - q • LinearMap.id := by rw [mapP_one_eq]; abel
    have hle : hOneNonCentralSpan q ≤ hSpan q := by
      rw [hOneNonCentralSpan_def, hSpan_def, Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact Submodule.subset_span ⟨(1, k.1), rfl⟩
    have hid_mem : (c₁ * q) • (LinearMap.id : Module.End ℂ (BlockLie ℂ q)) ∈ idSpan q := by
      rw [idSpan_def]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    have hp_mem : -(c₁ • mapP ℂ q 1) ∈ pSpan q := by
      rw [pSpan_def]
      exact neg_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    have hsum0 : f₀ + (c₁ * q) • LinearMap.id + (-(c₁ • mapP ℂ q 1)) + fh1 + 0 = 0 := by
      rw [hd1_eq, smul_sub, smul_smul] at heq₁
      have hsub := sub_eq_zero.mpr heq₁.symm
      calc f₀ + (c₁ * q) • LinearMap.id + (-(c₁ • mapP ℂ q 1)) + fh1 + 0
          = (f₀ + fh1) - (c₁ • mapP ℂ q 1 - (c₁ * q) • LinearMap.id) := by abel
        _ = 0 := hsub
    have h5 := qderSummands_eq_zero_of_sum_eq_zero hf₀ hid_mem hp_mem (hle hfh1) (zero_mem _) hsum0
    have hp0 := neg_eq_zero.mp h5.2.2.1
    have hsc := congr_arg (fun g ↦ shiftCoeff g 0 0 1 0) hp0
    simp only [shiftCoeff_smul, shiftCoeff_mapP, and_self, ↓reduceIte, Int.cast_zero, zero_add,
      shiftCoeff_zero] at hsc
    have hq0 : q ≠ 0 := by simpa using hq 0
    have hc₁0 : c₁ = 0 := (mul_eq_zero.mp hsc).resolve_right hq0
    rw [← heq₁, hc₁0, zero_smul]

/-- For `δ ∉ {0, 1}`, every `δ`-derivation of `BlockLie ℂ q` lies in `idSpan q ⊔ annQSubmodule`
(and in `annQSubmodule` when `δ ≠ 1 / 2`). -/
private theorem deltaDerivation_eq_id_add_annQ {q δ : ℂ} (hδ0 : δ ≠ 0) (hδ1 : δ ≠ 1)
    {φ : Module.End ℂ (BlockLie ℂ q)} (hφ : LieAlgebra.IsDeltaDerivation δ φ) :
    ∃ (γ : ℂ) (f₄ : Module.End ℂ (BlockLie ℂ q)),
      f₄ ∈ annQSubmodule ℂ (BlockLie ℂ q) ∧
      φ = γ • LinearMap.id + f₄ ∧
      (δ ≠ (1 / 2 : ℂ) → γ = 0) := by
  rcases deltaDerivation_summand_constraints hδ0 hφ with
    ⟨β, γ, lam, μ, f₄, hf₄, rfl, hγ_or, hβ, hlam, _, hμ_d, hμ1⟩
  have hδ1' : δ - 1 ≠ 0 := sub_ne_zero.mpr hδ1
  have hβ0 : β = 0 := by
    ext p; exact (mul_eq_zero.mp (hβ p)).resolve_left hδ1'
  have hlam0 : lam = 0 := by
    ext k; exact (mul_eq_zero.mp (hlam k).1).resolve_left hδ1'
  have hμ0 : μ = 0 := by
    ext ⟨d, b⟩
    by_cases hd : d = 1
    · subst hd; exact (mul_eq_zero.mp (hμ1 b)).resolve_left hδ1'
    · exact hμ_d d b hd
  refine ⟨γ, f₄, hf₄, ?_, fun hδh ↦ ?_⟩
  · simp [hβ0, hlam0, hμ0]
  · rcases hγ_or with hpoly | hγ0
    · exfalso
      have h2 : 2 * δ - 1 ≠ 0 := by
        intro h0
        apply hδh
        linear_combination h0 / 2
      exact mul_ne_zero hδ1' h2 hpoly
    · exact hγ0

/-- `LinearMap.id` is a `(1 / 2)`-derivation on any Lie algebra over `ℂ`. -/
theorem isDeltaDerivation_half_id (q : ℂ) :
    LieAlgebra.IsDeltaDerivation (1 / 2 : ℂ) (LinearMap.id : Module.End ℂ (BlockLie ℂ q)) := by
  rw [LieAlgebra.isDeltaDerivation_iff]
  intro x y
  simp only [LinearMap.id_apply, ← two_smul ℂ ⁅x, y⁆, smul_smul]
  norm_num

/-- If `q ∉ ℤ`, then $\mathfrak{Der}_{1/2}(\mathcal{B}(q)) = \langle \mathrm{id} \rangle$. -/
theorem half_deltaDerivation_blockLie_not_int {q : ℂ} (hq : ∀ n : ℤ, q ≠ (n : ℂ)) :
    LieAlgebra.deltaDerivationSubmodule ℂ (BlockLie ℂ q) (1 / 2 : ℂ) = idSpan q := by
  refine le_antisymm ?_ ?_
  · intro φ hφ
    rcases deltaDerivation_eq_id_add_annQ (by norm_num) (by norm_num) hφ with ⟨γ, f₄, hf₄, rfl, _⟩
    rw [annQ_blockLie_eq_bot_of_not_int hq, Submodule.mem_bot] at hf₄
    rw [hf₄, add_zero, idSpan_def, Submodule.mem_span_singleton]
    exact ⟨γ, rfl⟩
  · rw [idSpan_def, Submodule.span_singleton_le_iff_mem]
    exact isDeltaDerivation_half_id q

/-- For `q₀ : ℤ`, $\mathfrak{Der}_{1/2}(\mathcal{B}(q_0)) = \langle \mathrm{id}, D_5 \rangle$. -/
theorem half_deltaDerivation_blockLie_int (q₀ : ℤ) :
    LieAlgebra.deltaDerivationSubmodule ℂ (BlockLie ℂ (q₀ : ℂ)) (1 / 2 : ℂ) =
      Submodule.span ℂ {(LinearMap.id : Module.End ℂ (BlockLie ℂ (q₀ : ℂ))), mapD5 ℂ q₀} := by
  refine le_antisymm ?_ ?_
  · intro φ hφ
    rcases deltaDerivation_eq_id_add_annQ (by norm_num) (by norm_num) hφ with ⟨γ, f₄, hf₄, rfl, _⟩
    have hf₄_half : LieAlgebra.IsDeltaDerivation (1 / 2 : ℂ) f₄ := by
      have hid_mem : γ • (LinearMap.id : Module.End ℂ (BlockLie ℂ (q₀ : ℂ))) ∈
          LieAlgebra.deltaDerivationSubmodule ℂ (BlockLie ℂ (q₀ : ℂ)) (1 / 2) :=
        Submodule.smul_mem _ _ (isDeltaDerivation_half_id (q₀ : ℂ))
      have hsub := sub_mem hφ hid_mem
      rwa [add_sub_cancel_left] at hsub
    have hf₄_span := (mem_span_mapD5_iff_of_mem_annQ hf₄).mp hf₄_half
    rw [Submodule.mem_span_singleton] at hf₄_span
    rcases hf₄_span with ⟨c₅, rfl⟩
    exact add_mem
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · rw [Submodule.span_le]
    rintro f (rfl | rfl)
    · exact isDeltaDerivation_half_id (q₀ : ℂ)
    · exact isDeltaDerivation_mapD5 q₀ (1 / 2)

/-- Complete classification of $\mathfrak{Der}_{\delta}(\mathcal{B}(q))$ for `q ∉ ℤ` and
`δ ∉ {0, 1, 1/2}`: the space of `δ`-derivations is zero. -/
theorem deltaDerivation_blockLie_not_int_of_ne {q δ : ℂ} (hq : ∀ n : ℤ, q ≠ (n : ℂ))
    (hδ0 : δ ≠ 0) (hδ1 : δ ≠ 1) (hδh : δ ≠ (1 / 2 : ℂ)) :
    LieAlgebra.deltaDerivationSubmodule ℂ (BlockLie ℂ q) δ = ⊥ := by
  rw [eq_bot_iff]
  intro φ hφ
  rcases deltaDerivation_eq_id_add_annQ hδ0 hδ1 hφ with ⟨γ, f₄, hf₄, rfl, hγ⟩
  rw [annQ_blockLie_eq_bot_of_not_int hq, Submodule.mem_bot] at hf₄
  rw [hγ hδh, zero_smul, hf₄, add_zero]
  exact zero_mem ⊥

/-- Complete classification of $\mathfrak{Der}_{\delta}(\mathcal{B}(q_0))$ for `q₀ : ℤ` and
`δ ∉ {0, 1, 1/2}`: $\mathfrak{Der}_{\delta}(\mathcal{B}(q_0)) = \langle D_5 \rangle$. -/
theorem deltaDerivation_blockLie_int_of_ne (q₀ : ℤ) {δ : ℂ}
    (hδ0 : δ ≠ 0) (hδ1 : δ ≠ 1) (hδh : δ ≠ (1 / 2 : ℂ)) :
    LieAlgebra.deltaDerivationSubmodule ℂ (BlockLie ℂ (q₀ : ℂ)) δ =
      Submodule.span ℂ {mapD5 ℂ q₀} := by
  refine le_antisymm ?_ ?_
  · intro φ hφ
    rcases deltaDerivation_eq_id_add_annQ hδ0 hδ1 hφ with ⟨γ, f₄, hf₄, rfl, hγ⟩
    rw [hγ hδh, zero_smul, zero_add] at hφ ⊢
    exact (mem_span_mapD5_iff_of_mem_annQ hf₄).mp hφ
  · rw [Submodule.span_singleton_le_iff_mem]
    exact isDeltaDerivation_mapD5 q₀ δ

/-- If `q ∉ ℤ`, then $\mathcal{B}(q)$ does not admit nontrivial $\delta$-derivations. -/
theorem not_isNontrivialDeltaDerivation_of_not_int {q δ : ℂ} (hq : ∀ n : ℤ, q ≠ (n : ℂ))
    (φ : Module.End ℂ (BlockLie ℂ q)) :
    ¬ IsNontrivialDeltaDerivation δ φ := by
  intro hnt
  rcases isNontrivialDeltaDerivation_iff.mp hnt with ⟨hδφ, hφ_ne, hδ0, hδ1, hnot_id⟩
  by_cases hδh : δ = (1 / 2 : ℂ)
  · subst hδh
    have hmem : φ ∈ LieAlgebra.deltaDerivationSubmodule ℂ (BlockLie ℂ q) (1 / 2) := hδφ
    rw [half_deltaDerivation_blockLie_not_int hq, idSpan_def] at hmem
    exact hnot_id hmem
  · have hmem : φ ∈ LieAlgebra.deltaDerivationSubmodule ℂ (BlockLie ℂ q) δ := hδφ
    rw [deltaDerivation_blockLie_not_int_of_ne hq hδ0 hδ1 hδh, Submodule.mem_bot] at hmem
    exact hφ_ne hmem

/-- If `q₀ : ℤ`, `δ ≠ 1 / 2`, and `φ` is a nontrivial `δ`-derivation of $\mathcal{B}(q_0)$, then
`φ ∈ ⟨D_5⟩`. -/
theorem mem_span_mapD5_of_isNontrivialDeltaDerivation {q₀ : ℤ} {δ : ℂ} (hδh : δ ≠ (1 / 2 : ℂ))
    {φ : Module.End ℂ (BlockLie ℂ (q₀ : ℂ))} (hnt : IsNontrivialDeltaDerivation δ φ) :
    φ ∈ Submodule.span ℂ {mapD5 ℂ q₀} := by
  rcases isNontrivialDeltaDerivation_iff.mp hnt with ⟨hδφ, _, hδ0, hδ1, _⟩
  rw [← deltaDerivation_blockLie_int_of_ne q₀ hδ0 hδ1 hδh]
  exact hδφ

/-- If `q₀ : ℤ`, `δ = 1 / 2`, and `φ` is a nontrivial `δ`-derivation of $\mathcal{B}(q_0)$, then
`φ ∈ ⟨id, D_5⟩`. -/
theorem mem_span_id_mapD5_of_isNontrivialDeltaDerivation {q₀ : ℤ} {δ : ℂ} (hδh : δ = (1 / 2 : ℂ))
    {φ : Module.End ℂ (BlockLie ℂ (q₀ : ℂ))} (hnt : IsNontrivialDeltaDerivation δ φ) :
    φ ∈ Submodule.span ℂ {(LinearMap.id : Module.End ℂ (BlockLie ℂ (q₀ : ℂ))), mapD5 ℂ q₀} := by
  subst hδh
  rw [← half_deltaDerivation_blockLie_int q₀]
  exact (isNontrivialDeltaDerivation_iff.mp hnt).1

/-- For every `q₀ : ℤ` and every `δ ∉ {0, 1}`, `mapD5 ℂ q₀` is a nontrivial `δ`-derivation of
$\mathcal{B}(q_0)$. -/
theorem isNontrivialDeltaDerivation_mapD5 (q₀ : ℤ) {δ : ℂ} (hδ0 : δ ≠ 0) (hδ1 : δ ≠ 1) :
    IsNontrivialDeltaDerivation δ (mapD5 ℂ q₀) := by
  refine isNontrivialDeltaDerivation_iff.mpr ⟨isDeltaDerivation_mapD5 q₀ δ, ?_, hδ0, hδ1, ?_⟩
  · intro h0
    have hc := congr_arg (fun g ↦ coord (g (basisL ℂ (q₀ : ℂ) 0 (-(2 * q₀)))) 0 (-q₀)) h0
    simp at hc
  · intro hspan
    rw [Submodule.mem_span_singleton] at hspan
    rcases hspan with ⟨c, hc⟩
    have h10 := congr_arg (fun g ↦ coord (g (basisL ℂ (q₀ : ℂ) 1 0)) 1 0) hc
    simp only [LinearMap.smul_apply, LinearMap.id_apply, coord_smul, coord_basisL, and_self,
      ↓reduceIte, mul_one, mapD5_basisL, one_ne_zero, false_and, coord_zero] at h10
    subst h10
    have h00 := congr_arg (fun g ↦ coord (g (basisL ℂ (q₀ : ℂ) 0 (-(2 * q₀)))) 0 (-q₀)) hc
    simp at h00

/-- Linear independence of the outer derivation generators $\{D_1, D_2, D_5\}$ of
$\mathcal{B}(0)$. -/
theorem linearIndependent_D1_D2_D5 :
    LinearIndependent ℂ ![mapD1 ℂ ((0 : ℤ) : ℂ), mapD2 ℂ ((0 : ℤ) : ℂ), mapD5 ℂ 0] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_three] at hc
  change c 0 • mapD1 ℂ ((0 : ℤ) : ℂ) + c 1 • mapD2 ℂ ((0 : ℤ) : ℂ) + c 2 • mapD5 ℂ 0 = 0 at hc
  have h01 := congr_arg (fun g ↦ coord (g (basisL ℂ ((0 : ℤ) : ℂ) 0 1)) 0 1) hc
  simp only [LinearMap.add_apply, LinearMap.smul_apply, mapD1_basisL, mapD2_basisL,
    mapD5_basisL, coord_add, coord_smul, coord_basisL, coord_zero, LinearMap.zero_apply] at h01
  norm_num at h01
  have h10 := congr_arg (fun g ↦ coord (g (basisL ℂ ((0 : ℤ) : ℂ) 1 0)) 1 0) hc
  simp only [LinearMap.add_apply, LinearMap.smul_apply, mapD1_basisL, mapD2_basisL,
    mapD5_basisL, coord_add, coord_smul, coord_basisL, coord_zero, LinearMap.zero_apply] at h10
  norm_num at h10
  have h00 := congr_arg (fun g ↦ coord (g (basisL ℂ ((0 : ℤ) : ℂ) 0 0)) 0 0) hc
  simp only [LinearMap.add_apply, LinearMap.smul_apply, mapD1_basisL, mapD2_basisL,
    mapD5_basisL, coord_add, coord_smul, coord_basisL, coord_zero, LinearMap.zero_apply] at h00
  norm_num at h00
  intro i
  fin_cases i <;> assumption

/-- Linear independence of the outer derivation generators $\{D_1, D_3, D_4, D_5\}$ of
$\mathcal{B}(q_0)$ for `q₀ : ℤ` with `q₀ ≠ 0`. -/
theorem linearIndependent_D1_D3_D4_D5 {q₀ : ℤ} (hq₀ : q₀ ≠ 0) :
    LinearIndependent ℂ ![mapD1 ℂ (q₀ : ℂ), mapD3 ℂ q₀, mapD4 ℂ q₀, mapD5 ℂ q₀] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_four] at hc
  change c 0 • mapD1 ℂ (q₀ : ℂ) + c 1 • mapD3 ℂ q₀ +
    c 2 • mapD4 ℂ q₀ + c 3 • mapD5 ℂ q₀ = 0 at hc
  have hne1 : -(2 * q₀) - q₀ ≠ -(2 * q₀) := by omega
  have hne2 : -q₀ ≠ -(2 * q₀) := by omega
  have hne3 : -(2 * q₀) ≠ -(3 * q₀) := by omega
  have heq4 : -(2 * q₀) - q₀ = -(3 * q₀) := by omega
  have hne5 : -q₀ ≠ -(3 * q₀) := by omega
  have hne6 : -(2 * q₀) ≠ -q₀ := by omega
  have hne7 : -(2 * q₀) - q₀ ≠ -q₀ := by omega
  have hc0 : c 0 = 0 := by
    have h := congr_arg (fun g ↦ coord (g (basisL ℂ (q₀ : ℂ) 0 (-(2 * q₀)))) 0 (-(2 * q₀))) hc
    simp only [LinearMap.add_apply, LinearMap.smul_apply, mapD1_basisL, mapD3_basisL,
      mapD4_basisL, mapD5_basisL, coord_add, coord_smul, coord_basisL, coord_zero,
      LinearMap.zero_apply, Int.cast_zero, zero_smul, and_self, true_and, ↓reduceIte,
      hne1, hne2, mul_zero, mul_one, add_zero] at h
    have hnz : ((-(2 * q₀) : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
    exact (mul_eq_zero.mp h).resolve_right hnz
  have hc2 : c 2 = 0 := by
    have h := congr_arg (fun g ↦ coord (g (basisL ℂ (q₀ : ℂ) 0 (-(2 * q₀)))) 0 (-(3 * q₀))) hc
    simp only [LinearMap.add_apply, LinearMap.smul_apply, mapD1_basisL, mapD3_basisL,
      mapD4_basisL, mapD5_basisL, coord_add, coord_smul, coord_basisL, coord_zero,
      LinearMap.zero_apply, Int.cast_zero, zero_smul, and_self, true_and, ↓reduceIte,
      hne3, heq4, hne5, mul_zero, mul_one, add_zero, zero_add] at h
    have hnz : (((q₀ + -(2 * q₀) : ℤ) : ℂ)) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
    exact (mul_eq_zero.mp h).resolve_right hnz
  have hc3 : c 3 = 0 := by
    have h := congr_arg (fun g ↦ coord (g (basisL ℂ (q₀ : ℂ) 0 (-(2 * q₀)))) 0 (-q₀)) hc
    simp only [LinearMap.add_apply, LinearMap.smul_apply, mapD1_basisL, mapD3_basisL,
      mapD4_basisL, mapD5_basisL, coord_add, coord_smul, coord_basisL, coord_zero,
      LinearMap.zero_apply, Int.cast_zero, zero_smul, and_self, true_and, ↓reduceIte,
      hne6, hne7, mul_zero, mul_one, add_zero, zero_add] at h
    exact h
  have hc1 : c 1 = 0 := by
    have h := congr_arg (fun g ↦ coord (g (basisL ℂ (q₀ : ℂ) 1 0)) 1 (-q₀)) hc
    simp only [hc0, hc2, hc3, zero_smul, zero_add, add_zero, LinearMap.smul_apply,
      mapD3_basisL, coord_smul, coord_basisL, zero_sub, and_self, ↓reduceIte, Int.cast_one,
      mul_one, coord_zero, LinearMap.zero_apply] at h
    exact h
  intro i
  fin_cases i <;> assumption

/-- Linear independence of $\{\mathrm{id}, D_5\}$ in $\mathfrak{Der}_{1/2}(\mathcal{B}(q_0))$
for `q₀ : ℤ`. -/
theorem linearIndependent_id_D5 (q₀ : ℤ) :
    LinearIndependent ℂ ![(LinearMap.id : Module.End ℂ (BlockLie ℂ (q₀ : ℂ))), mapD5 ℂ q₀] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_two] at hc
  change c 0 • (LinearMap.id : Module.End ℂ (BlockLie ℂ (q₀ : ℂ))) + c 1 • mapD5 ℂ q₀ = 0 at hc
  have hc0 : c 0 = 0 := by
    have h := congr_arg (fun g ↦ coord (g (basisL ℂ (q₀ : ℂ) 1 0)) 1 0) hc
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, mapD5_basisL,
      one_ne_zero, false_and, ↓reduceIte, coord_add, coord_smul, coord_basisL, and_self,
      mul_one, coord_zero, mul_zero, add_zero, LinearMap.zero_apply] at h
    exact h
  have hc1 : c 1 = 0 := by
    have h := congr_arg (fun g ↦ coord (g (basisL ℂ (q₀ : ℂ) 0 (-(2 * q₀)))) 0 (-q₀)) hc
    simp only [hc0, zero_smul, zero_add, LinearMap.smul_apply, mapD5_basisL, and_self,
      ↓reduceIte, coord_smul, coord_basisL, mul_one, coord_zero, LinearMap.zero_apply] at h
    exact h
  intro i
  fin_cases i <;> assumption

/-- Concrete witness showing that nontrivial `δ`-derivations of $\mathcal{B}(q_0)$ exist
(Corollary 12): $D_5$ is a nontrivial $2$-derivation of $\mathcal{B}(1)$. -/
theorem witness_nontrivialDeltaDerivation :
    IsNontrivialDeltaDerivation (2 : ℂ) (mapD5 ℂ 1) :=
  isNontrivialDeltaDerivation_mapD5 1 (by norm_num) (by norm_num)

end DeltaDerivationsAndProp5

/-! ### 2. Abstract claim: $\mathfrak{Der}_{[\delta]}(\mathcal{B}(q)) \subsetneq
\mathfrak{QDer}(\mathcal{B}(q))$ (`QdBq.tex:88`) -/

section NontrivialQuasiDerivations

/-- For every `q : ℂ`, `mapH ℂ q 2 0` is a quasi-derivation of $\mathcal{B}(q)$ that does not lie
in $\mathfrak{Der}_{[\delta]}(\mathcal{B}(q))$. -/
theorem mapH_two_zero_not_mem_deltaDerivationSpan (q : ℂ) :
    mapH ℂ q 2 0 ∉ deltaDerivationSpanSubmodule ℂ (BlockLie ℂ q) := by
  let h1Span : Submodule ℂ (Module.End ℂ (BlockLie ℂ q)) :=
    Submodule.span ℂ (Set.range fun b : ℤ ↦ mapH ℂ q 1 b)
  have h1_le_h : h1Span ≤ hSpan q := by
    rw [hSpan_def, Submodule.span_le]
    rintro _ ⟨b, rfl⟩
    exact Submodule.subset_span ⟨(1, b), rfl⟩
  have hle : deltaDerivationSpanSubmodule ℂ (BlockLie ℂ q) ≤
      adNonzeroSpan q ⊔ idSpan q ⊔ pSpan q ⊔ h1Span ⊔ annQSubmodule ℂ (BlockLie ℂ q) := by
    rw [deltaDerivationSpanSubmodule_def]
    refine iSup₂_le fun δ hδ0 φ hφ ↦ ?_
    rcases deltaDerivation_summand_constraints hδ0 hφ with
      ⟨β, γ, lam, μ, f₄, hf₄, rfl, _, _, _, _, hμ_d, _⟩
    have hf₀ : (∑ p ∈ β.support,
        β p • LieAlgebra.ad ℂ (BlockLie ℂ q) (basisL ℂ q p.1.1 p.1.2)) ∈ adNonzeroSpan q := by
      rw [adNonzeroSpan_def]
      exact Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
    have hf₁ : γ • (LinearMap.id : Module.End ℂ (BlockLie ℂ q)) ∈ idSpan q := by
      rw [idSpan_def]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    have hf₂ : (∑ k ∈ lam.support, lam k • mapP ℂ q k) ∈ pSpan q := by
      rw [pSpan_def]
      exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    have hf₃ : (∑ p ∈ μ.support, μ p • mapH ℂ q p.1 p.2) ∈ h1Span := by
      refine Submodule.sum_mem _ fun p hp ↦ ?_
      by_cases hd1 : p.1 = 1
      · rcases p with ⟨d, b⟩
        dsimp at hd1; subst hd1
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)
      · exfalso
        exact (Finsupp.mem_support_iff.mp hp) (hμ_d p.1 p.2 hd1)
    exact add_mem (add_mem (add_mem (add_mem
      (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_left
        (Submodule.mem_sup_left hf₀))))
      (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_left
        (Submodule.mem_sup_right hf₁)))))
      (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_right hf₂))))
      (Submodule.mem_sup_left (Submodule.mem_sup_right hf₃)))
      (Submodule.mem_sup_right hf₄)
  intro hmem
  have hsup := hle hmem
  rcases Submodule.mem_sup.mp hsup with ⟨u0123, hu0123, f₄, hf₄, heq⟩
  rcases Submodule.mem_sup.mp hu0123 with ⟨u012, hu012, f₃, hf₃, rfl⟩
  rcases Submodule.mem_sup.mp hu012 with ⟨u01, hu01, f₂, hf₂, rfl⟩
  rcases Submodule.mem_sup.mp hu01 with ⟨f₀, hf₀, f₁, hf₁, rfl⟩
  have hf₃_diff : f₃ - mapH ℂ q 2 0 ∈ hSpan q := by
    refine sub_mem (h1_le_h hf₃) ?_
    rw [hSpan_def]
    exact Submodule.subset_span ⟨(2, 0), rfl⟩
  have hsum0 : f₀ + f₁ + f₂ + (f₃ - mapH ℂ q 2 0) + f₄ = 0 := by
    have hsub := sub_eq_zero.mpr heq
    calc f₀ + f₁ + f₂ + (f₃ - mapH ℂ q 2 0) + f₄
        = (f₀ + f₁ + f₂ + f₃ + f₄) - mapH ℂ q 2 0 := by abel
      _ = 0 := hsub
  have hf₃_eq : f₃ = mapH ℂ q 2 0 :=
    sub_eq_zero.mp (qderSummands_eq_zero_of_sum_eq_zero hf₀ hf₁ hf₂ hf₃_diff hf₄ hsum0).2.2.2.1
  have hsc_lhs : shiftCoeff f₃ 1 0 1 0 = 0 := by
    rcases exists_finsupp_of_mem_span_range' hf₃ with ⟨κ, rfl⟩
    rw [shiftCoeff_finset_sum]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    have hne : ¬((1 : ℤ) = 1 + 1 ∧ b = 0) := by omega
    simp only [shiftCoeff_smul, shiftCoeff_mapH, hne, ↓reduceIte, mul_zero]
  have hsc_rhs := congr_arg (fun g ↦ shiftCoeff g 1 0 1 0) hf₃_eq
  rw [hsc_lhs, shiftCoeff_mapH] at hsc_rhs
  simp only [Int.cast_one] at hsc_rhs
  exact one_ne_zero hsc_rhs.symm

/-- For every `q : ℂ`, $\mathcal{B}(q)$ admits quasi-derivations outside the span
$\mathfrak{Der}_{[\delta]}(\mathcal{B}(q))$ of all $\delta$-derivations ($\delta \neq 0$). -/
theorem deltaDerivationSpan_lt_qder_blockLie (q : ℂ) :
    deltaDerivationSpanSubmodule ℂ (BlockLie ℂ q) <
      (qderLieSubalgebra ℂ (BlockLie ℂ q)).toSubmodule :=
  lt_of_le_not_ge deltaDerivationSpan_le_qder fun hge ↦
    mapH_two_zero_not_mem_deltaDerivationSpan q
      (hge (mem_qderLieSubalgebra_iff.mpr (isQuasiDerivation_mapH q 2 0)))

/-- For every `q : ℂ` and every `δ : ℂ`, the quasi-derivation `mapH ℂ q 2 0` is not a
`δ`-derivation of $\mathcal{B}(q)$. -/
theorem not_isDeltaDerivation_mapH_two_zero (q δ : ℂ) :
    ¬ LieAlgebra.IsDeltaDerivation δ (mapH ℂ q 2 0) := by
  intro h
  have hbr := LieAlgebra.isDeltaDerivation_iff.mp h
  have e1 := congr_arg (fun z ↦ coord z 0 0) (hbr (basisL ℂ q 1 0) (basisL ℂ q (-2) 0))
  simp only [lie_basisL, mapH_basisL, map_smul, smul_lie, lie_smul, smul_add, coord_smul,
    coord_add, coord_basisL] at e1
  norm_num at e1
  have e2 := congr_arg (fun z ↦ coord z 0 1) (hbr (basisL ℂ q 1 1) (basisL ℂ q (-2) 0))
  simp only [lie_basisL, mapH_basisL, map_smul, smul_lie, lie_smul, smul_add, coord_smul,
    coord_add, coord_basisL] at e2
  norm_num at e2
  have hbad : (2 : ℂ) = 0 := by linear_combination e2 - e1
  norm_num at hbad

/-- For every `q : ℂ`, `mapH ℂ q 2 0` is not a derivation of $\mathcal{B}(q)$. -/
theorem mapH_two_zero_not_mem_derLieSubalgebra (q : ℂ) :
    mapH ℂ q 2 0 ∉ derLieSubalgebra ℂ (BlockLie ℂ q) :=
  fun h ↦ mapH_two_zero_not_mem_deltaDerivationSpan q (der_le_deltaDerivationSpan h)

end NontrivialQuasiDerivations


end Papers.arxiv_2610_12481
