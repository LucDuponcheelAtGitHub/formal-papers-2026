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

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Papers.arxiv_2610_12481.DeltaDerivations

import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# $\delta$-Biderivations and Transposed $\delta$-Poisson Structures on $\mathcal{B}(q)$

This module formalizes Corollaries 14 and 15 (`QdBq.tex:617-628`) and Remark 16 (`QdBq.tex:630-632`)
of `arXiv:2610.12481v2`, classifying all nontrivial $\delta$-biderivations and nontrivial
transposed $\delta$-Poisson structures ($\delta \notin \{0, 1\}$) on the Block Lie algebras
$\mathcal{B}(q)$ up to isomorphism (`LieAlgebra.TransposedPoissonEquiv`), together with explicit
counterexamples at $\delta = 0$ demonstrating sharpness of $\delta \neq 0$.

## Main declarations

* `Papers.arxiv_2610_12481.canonicalTPMul`
* `Papers.arxiv_2610_12481.not_isNontrivialDeltaBiderivation_of_not_int`,
  `Papers.arxiv_2610_12481.eq_smul_canonicalTPMul_of_isNontrivialDeltaBiderivation`,
  `Papers.arxiv_2610_12481.nontrivialDeltaBiderivation_classification`,
  `Papers.arxiv_2610_12481.isNontrivialDeltaBiderivation_smul_canonicalTPMul`
* `Papers.arxiv_2610_12481.not_isNontrivialTransposedDeltaPoissonMul_of_not_int`,
  `Papers.arxiv_2610_12481.eq_smul_canonicalTPMul_of_isNontrivialTransposedDeltaPoissonMul`,
  `Papers.arxiv_2610_12481.nontrivialTransposedDeltaPoisson_classification`,
  `Papers.arxiv_2610_12481.isNontrivialTransposedDeltaPoissonMul_smul_canonicalTPMul`,
  `Papers.arxiv_2610_12481.nonempty_transposedPoissonEquiv_canonical`
* `Papers.arxiv_2610_12481.deltaZeroIdempotentMul`,
  `Papers.arxiv_2610_12481.isNontrivialTransposedDeltaPoissonMul_zero_idempotent`,
  `Papers.arxiv_2610_12481.remark_delta_zero_half_not_int`,
  `Papers.arxiv_2610_12481.remark_delta_zero_int_ne_zero_not_canonical`

## Source correspondence

* `QdBq.tex` (`arXiv:2610.12481v2`):
  - Corollary (`QdBq.tex:617-621`): `nontrivialDeltaBiderivation_classification`,
    `isNontrivialDeltaBiderivation_smul_canonicalTPMul`.
  - Corollary (`QdBq.tex:623-628`):
    `nontrivialTransposedDeltaPoisson_classification`,
    `isNontrivialTransposedDeltaPoissonMul_smul_canonicalTPMul`,
    `nonempty_transposedPoissonEquiv_canonical`.
  - Remark (`QdBq.tex:630-632`): `remark_delta_zero_half_not_int`,
    `remark_delta_zero_int_ne_zero_not_canonical`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_12481

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Classification of nontrivial $\delta$-biderivations on $\mathcal{B}(q)$ -/

section DeltaBiderivations

private noncomputable def rankOneSymBilin (q : ℂ) (m₀ i₀ : ℤ) (v : BlockLie ℂ q) :
    BlockLie ℂ q →ₗ[ℂ] BlockLie ℂ q →ₗ[ℂ] BlockLie ℂ q where
  toFun x :=
    { toFun := fun y ↦ (coord x m₀ i₀ * coord y m₀ i₀) • v
      map_add' := fun y₁ y₂ ↦ by rw [coord_add, mul_add, add_smul]
      map_smul' := fun r y ↦ by rw [coord_smul, RingHom.id_apply, smul_smul]; congr 1; ring }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ by dsimp; rw [coord_add, add_mul, add_smul]
  map_smul' r x := LinearMap.ext fun y ↦ by
    dsimp; rw [coord_smul, smul_smul, mul_assoc]

private theorem mkBilin_ite_eq_rankOneSymBilin (q : ℂ) (m₀ i₀ : ℤ) (v : BlockLie ℂ q) :
    (mkBilin ℂ q fun m i n j ↦ if m = m₀ ∧ i = i₀ ∧ n = m₀ ∧ j = i₀ then v else 0) =
      rankOneSymBilin q m₀ i₀ v := by
  refine ext_basisL₂ fun m i n j ↦ ?_
  change (mkBilin ℂ q fun m i n j ↦ if m = m₀ ∧ i = i₀ ∧ n = m₀ ∧ j = i₀ then v else 0)
      (basisL ℂ q m i) (basisL ℂ q n j) =
    (coord (basisL ℂ q m i) m₀ i₀ * coord (basisL ℂ q n j) m₀ i₀) • v
  rw [mkBilin_basisL, coord_basisL, coord_basisL]
  by_cases hm : m = m₀
  · subst m
    by_cases hi : i = i₀
    · subst i
      by_cases hn : n = m₀
      · subst n
        by_cases hj : j = i₀
        · subst j; simp
        · simp [hj]
      · simp [hn]
    · simp [hi]
  · simp [hm]

/-- Canonical bilinear product on $\mathcal{B}(q_0)$ (`q₀ : ℤ`) sending
$(L_{0, -2q_0}, L_{0, -2q_0}) \mapsto L_{0, -q_0}$ and vanishing on all other basis pairs. -/
noncomputable def canonicalTPMul (q₀ : ℤ) :
    BlockLie ℂ (q₀ : ℂ) →ₗ[ℂ] BlockLie ℂ (q₀ : ℂ) →ₗ[ℂ] BlockLie ℂ (q₀ : ℂ) :=
  mkBilin ℂ (q₀ : ℂ) fun m i n j ↦
    if m = 0 ∧ i = -(2 * q₀) ∧ n = 0 ∧ j = -(2 * q₀) then
      basisL ℂ (q₀ : ℂ) 0 (-q₀)
    else 0

@[simp]
theorem canonicalTPMul_basisL (q₀ m i n j : ℤ) :
    canonicalTPMul q₀ (basisL ℂ (q₀ : ℂ) m i) (basisL ℂ (q₀ : ℂ) n j) =
      if m = 0 ∧ i = -(2 * q₀) ∧ n = 0 ∧ j = -(2 * q₀) then
        basisL ℂ (q₀ : ℂ) 0 (-q₀)
      else 0 := by
  unfold canonicalTPMul
  simp

/-- Explicit coordinate formula for `canonicalTPMul q₀` on arbitrary elements. -/
theorem canonicalTPMul_apply (q₀ : ℤ) (x y : BlockLie ℂ (q₀ : ℂ)) :
    canonicalTPMul q₀ x y =
      (coord x 0 (-(2 * q₀)) * coord y 0 (-(2 * q₀))) • basisL ℂ (q₀ : ℂ) 0 (-q₀) := by
  have h : canonicalTPMul q₀ =
      rankOneSymBilin (q₀ : ℂ) 0 (-(2 * q₀)) (basisL ℂ (q₀ : ℂ) 0 (-q₀)) :=
    mkBilin_ite_eq_rankOneSymBilin (q₀ : ℂ) 0 (-(2 * q₀)) (basisL ℂ (q₀ : ℂ) 0 (-q₀))
  exact LinearMap.congr_fun (LinearMap.congr_fun h x) y

/-- Canonical bilinear product `canonicalTPMul q₀` is nonzero for every `q₀ : ℤ`. -/
theorem canonicalTPMul_ne_zero (q₀ : ℤ) : canonicalTPMul q₀ ≠ 0 := by
  intro h0
  have hc := congr_arg
    (fun B ↦ coord (B (basisL ℂ (q₀ : ℂ) 0 (-(2 * q₀))) (basisL ℂ (q₀ : ℂ) 0 (-(2 * q₀)))) 0 (-q₀))
    h0
  simp at hc

private theorem mapD5_apply_coord (q₀ : ℤ) (y : BlockLie ℂ (q₀ : ℂ)) :
    mapD5 ℂ q₀ y = coord y 0 (-(2 * q₀)) • basisL ℂ (q₀ : ℂ) 0 (-q₀) := by
  let g : BlockLie ℂ (q₀ : ℂ) →ₗ[ℂ] BlockLie ℂ (q₀ : ℂ) :=
    { toFun := fun u ↦ coord u 0 (-(2 * q₀)) • basisL ℂ (q₀ : ℂ) 0 (-q₀)
      map_add' := fun u₁ u₂ ↦ by rw [coord_add, add_smul]
      map_smul' := fun r u ↦ by rw [coord_smul, RingHom.id_apply, smul_smul] }
  have hg : mapD5 ℂ q₀ = g := ext_basisL fun m i ↦ by
    change mapD5 ℂ q₀ (basisL ℂ (q₀ : ℂ) m i) =
      coord (basisL ℂ (q₀ : ℂ) m i) 0 (-(2 * q₀)) • basisL ℂ (q₀ : ℂ) 0 (-q₀)
    rw [mapD5_basisL, coord_basisL]
    by_cases h : m = 0 ∧ i = -(2 * q₀)
    · rcases h with ⟨rfl, rfl⟩; simp
    · simp [h]
  exact LinearMap.congr_fun hg y

private theorem eq_zero_of_slices_mem_idSpan {q : ℂ}
    {φ : BlockLie ℂ q →ₗ[ℂ] BlockLie ℂ q →ₗ[ℂ] BlockLie ℂ q}
    (hleft : ∀ x, φ x ∈ idSpan q) (hright : ∀ y, φ.flip y ∈ idSpan q) :
    φ = 0 := by
  refine ext_basisL₂ fun m i n j ↦ ?_
  have hlu := hleft (basisL ℂ q m i)
  rw [idSpan_def, Submodule.mem_span_singleton] at hlu
  rcases hlu with ⟨α, hα⟩
  let m' : ℤ := (m.natAbs : ℤ) + 1
  have hrv := hright (basisL ℂ q m' 0)
  rw [idSpan_def, Submodule.mem_span_singleton] at hrv
  rcases hrv with ⟨β, hβ⟩
  have heq1 : φ (basisL ℂ q m i) (basisL ℂ q m' 0) = α • basisL ℂ q m' 0 := by
    simpa using (LinearMap.congr_fun hα (basisL ℂ q m' 0)).symm
  have heq2 : φ (basisL ℂ q m i) (basisL ℂ q m' 0) = β • basisL ℂ q m i := by
    simpa using (LinearMap.congr_fun hβ (basisL ℂ q m i)).symm
  have hc := congr_arg (fun z ↦ coord z m' 0) (heq1.symm.trans heq2)
  have hne : m ≠ m' := by omega
  simp only [coord_smul, coord_basisL, and_self, ↓reduceIte, mul_one, hne, false_and, mul_zero]
    at hc
  subst hc
  have h0 : φ (basisL ℂ q m i) = 0 := by rw [← hα, zero_smul]
  simp [h0]

private theorem exists_eq_smul_canonicalTPMul_of_slices {q₀ : ℤ}
    {φ : BlockLie ℂ (q₀ : ℂ) →ₗ[ℂ] BlockLie ℂ (q₀ : ℂ) →ₗ[ℂ] BlockLie ℂ (q₀ : ℂ)}
    (hleft : ∀ x, φ x ∈ Submodule.span ℂ
      {(LinearMap.id : Module.End ℂ (BlockLie ℂ (q₀ : ℂ))), mapD5 ℂ q₀})
    (hright : ∀ y, φ.flip y ∈ Submodule.span ℂ
      {(LinearMap.id : Module.End ℂ (BlockLie ℂ (q₀ : ℂ))), mapD5 ℂ q₀}) :
    ∃ μ : ℂ, φ = μ • canonicalTPMul q₀ := by
  have hleft_d5 : ∀ m i : ℤ, ∃ γ : ℂ, φ (basisL ℂ (q₀ : ℂ) m i) = γ • mapD5 ℂ q₀ := by
    intro m i
    have hl := hleft (basisL ℂ (q₀ : ℂ) m i)
    rw [Submodule.mem_span_insert] at hl
    rcases hl with ⟨α, z, hz, heq⟩
    rw [Submodule.mem_span_singleton] at hz
    rcases hz with ⟨γ, rfl⟩
    let m' : ℤ := (m.natAbs : ℤ) + 1
    have hr := hright (basisL ℂ (q₀ : ℂ) m' 0)
    rw [Submodule.mem_span_insert] at hr
    rcases hr with ⟨β, w, hw, heq_r⟩
    rw [Submodule.mem_span_singleton] at hw
    rcases hw with ⟨η, rfl⟩
    have hm'_ne0 : m' ≠ 0 := by omega
    have hm_ne_m' : m ≠ m' := by omega
    have eval_l : φ (basisL ℂ (q₀ : ℂ) m i) (basisL ℂ (q₀ : ℂ) m' 0) =
        α • basisL ℂ (q₀ : ℂ) m' 0 := by
      rw [heq]
      simp [hm'_ne0]
    have eval_r : φ (basisL ℂ (q₀ : ℂ) m i) (basisL ℂ (q₀ : ℂ) m' 0) =
        β • basisL ℂ (q₀ : ℂ) m i + η • mapD5 ℂ q₀ (basisL ℂ (q₀ : ℂ) m i) := by
      have h := LinearMap.congr_fun heq_r (basisL ℂ (q₀ : ℂ) m i)
      simpa using h
    have hc := congr_arg (fun u ↦ coord u m' 0) (eval_l.symm.trans eval_r)
    have hd5_coord : coord (mapD5 ℂ q₀ (basisL ℂ (q₀ : ℂ) m i)) m' 0 = 0 := by
      rw [mapD5_basisL]
      split_ifs
      · simp [hm'_ne0.symm]
      · simp
    simp only [coord_add, coord_smul, coord_basisL, and_self, ↓reduceIte, mul_one,
      hm_ne_m', false_and, mul_zero, hd5_coord, add_zero] at hc
    subst hc
    exact ⟨γ, by simpa using heq⟩
  have hright_d5 : ∀ n j : ℤ, ∃ η : ℂ, φ.flip (basisL ℂ (q₀ : ℂ) n j) = η • mapD5 ℂ q₀ := by
    intro n j
    have hr := hright (basisL ℂ (q₀ : ℂ) n j)
    rw [Submodule.mem_span_insert] at hr
    rcases hr with ⟨β, w, hw, heq_r⟩
    rw [Submodule.mem_span_singleton] at hw
    rcases hw with ⟨η, rfl⟩
    let n' : ℤ := (n.natAbs : ℤ) + 1
    rcases hleft_d5 n' 0 with ⟨γ, hγ⟩
    have hn'_ne0 : n' ≠ 0 := by omega
    have eval_r : φ (basisL ℂ (q₀ : ℂ) n' 0) (basisL ℂ (q₀ : ℂ) n j) =
        β • basisL ℂ (q₀ : ℂ) n' 0 := by
      have h := LinearMap.congr_fun heq_r (basisL ℂ (q₀ : ℂ) n' 0)
      simpa [hn'_ne0] using h
    have eval_l : φ (basisL ℂ (q₀ : ℂ) n' 0) (basisL ℂ (q₀ : ℂ) n j) =
        γ • mapD5 ℂ q₀ (basisL ℂ (q₀ : ℂ) n j) := by
      rw [hγ, LinearMap.smul_apply]
    have hc := congr_arg (fun u ↦ coord u n' 0) (eval_r.symm.trans eval_l)
    have hd5_coord : coord (mapD5 ℂ q₀ (basisL ℂ (q₀ : ℂ) n j)) n' 0 = 0 := by
      rw [mapD5_basisL]
      split_ifs
      · simp [hn'_ne0.symm]
      · simp
    simp only [coord_smul, coord_basisL, and_self, ↓reduceIte, mul_one, hd5_coord, mul_zero] at hc
    subst hc
    exact ⟨η, by simpa using heq_r⟩
  rcases hleft_d5 0 (-(2 * q₀)) with ⟨μ, hμ⟩
  refine ⟨μ, ext_basisL₂ fun m i n j ↦ ?_⟩
  simp only [LinearMap.smul_apply, canonicalTPMul_basisL]
  by_cases h1 : m = 0 ∧ i = -(2 * q₀)
  · rcases h1 with ⟨rfl, rfl⟩
    rw [hμ, LinearMap.smul_apply, mapD5_basisL]
    by_cases hn : n = 0
    · subst hn
      by_cases hj : j = -(2 * q₀)
      · subst hj; simp
      · simp [hj]
    · simp [hn]
  · have hcomb : ¬(m = 0 ∧ i = -(2 * q₀) ∧ n = 0 ∧ j = -(2 * q₀)) :=
      fun ⟨hm, hi, _, _⟩ ↦ h1 ⟨hm, hi⟩
    simp only [hcomb, ↓reduceIte, smul_zero]
    rcases hright_d5 n j with ⟨η, hη⟩
    have hval := LinearMap.congr_fun hη (basisL ℂ (q₀ : ℂ) m i)
    simpa [h1] using hval

/-- For non-integer `q ∉ ℤ`, $\mathcal{B}(q)$ admits no nontrivial $\delta$-biderivations. -/
theorem not_isNontrivialDeltaBiderivation_of_not_int {q δ : ℂ} (hq : ∀ n : ℤ, q ≠ (n : ℂ))
    (φ : BlockLie ℂ q →ₗ[ℂ] BlockLie ℂ q →ₗ[ℂ] BlockLie ℂ q) :
    ¬ IsNontrivialDeltaBiderivation δ φ := by
  intro hnt
  rcases isNontrivialDeltaBiderivation_iff.mp hnt with ⟨hbi, hφ_ne, hδ0, hδ1, _⟩
  have hle : LieAlgebra.deltaDerivationSubmodule ℂ (BlockLie ℂ q) δ ≤ idSpan q := by
    by_cases hδh : δ = (1 / 2 : ℂ)
    · subst hδh; exact (half_deltaDerivation_blockLie_not_int hq).le
    · rw [deltaDerivation_blockLie_not_int_of_ne hq hδ0 hδ1 hδh]
      exact bot_le
  exact hφ_ne (eq_zero_of_slices_mem_idSpan
    (fun x ↦ hle (hbi.isDeltaDerivation_left x))
    (fun y ↦ hle (hbi.isDeltaDerivation_right y)))

/-- For `q₀ : ℤ`, every nontrivial $\delta$-biderivation on $\mathcal{B}(q_0)$ equals
`μ • canonicalTPMul q₀` for some `μ ≠ 0`. -/
theorem eq_smul_canonicalTPMul_of_isNontrivialDeltaBiderivation {q₀ : ℤ} {δ : ℂ}
    {φ : BlockLie ℂ (q₀ : ℂ) →ₗ[ℂ] BlockLie ℂ (q₀ : ℂ) →ₗ[ℂ] BlockLie ℂ (q₀ : ℂ)}
    (hnt : IsNontrivialDeltaBiderivation δ φ) :
    ∃ μ : ℂ, μ ≠ 0 ∧ φ = μ • canonicalTPMul q₀ := by
  rcases isNontrivialDeltaBiderivation_iff.mp hnt with ⟨hbi, hφ_ne, hδ0, hδ1, _⟩
  have hle : LieAlgebra.deltaDerivationSubmodule ℂ (BlockLie ℂ (q₀ : ℂ)) δ ≤
      Submodule.span ℂ {(LinearMap.id : Module.End ℂ (BlockLie ℂ (q₀ : ℂ))), mapD5 ℂ q₀} := by
    by_cases hδh : δ = (1 / 2 : ℂ)
    · subst hδh; exact (half_deltaDerivation_blockLie_int q₀).le
    · rw [deltaDerivation_blockLie_int_of_ne q₀ hδ0 hδ1 hδh, Submodule.span_singleton_le_iff_mem]
      exact Submodule.subset_span (by simp)
  rcases exists_eq_smul_canonicalTPMul_of_slices
    (fun x ↦ hle (hbi.isDeltaDerivation_left x))
    (fun y ↦ hle (hbi.isDeltaDerivation_right y)) with ⟨μ, rfl⟩
  refine ⟨μ, ?_, rfl⟩
  rintro rfl
  exact hφ_ne (zero_smul _ _)

/-- Classification of nontrivial $\delta$-biderivations on $\mathcal{B}(q)$: if `φ` is a nontrivial
`δ`-biderivation on $\mathcal{B}(q)$, then `q ∈ ℤ` and there exists `μ ≠ 0` such that
`φ(L_{0,-2q}, L_{0,-2q}) = μ L_{0,-q}` and `φ` vanishes on all other pairs of basis elements. -/
theorem nontrivialDeltaBiderivation_classification {q δ : ℂ}
    {φ : BlockLie ℂ q →ₗ[ℂ] BlockLie ℂ q →ₗ[ℂ] BlockLie ℂ q}
    (hnt : IsNontrivialDeltaBiderivation δ φ) :
    (∃ q₀ : ℤ, q = (q₀ : ℂ)) ∧
      ∀ q₀ : ℤ, q = (q₀ : ℂ) → ∃ μ : ℂ, μ ≠ 0 ∧
        ∀ m i n j : ℤ,
          φ (basisL ℂ q m i) (basisL ℂ q n j) =
            if m = 0 ∧ i = -(2 * q₀) ∧ n = 0 ∧ j = -(2 * q₀) then
              μ • basisL ℂ q 0 (-q₀)
            else 0 := by
  have hint : ∃ q₀ : ℤ, q = (q₀ : ℂ) := by
    by_contra hnot
    push Not at hnot
    exact not_isNontrivialDeltaBiderivation_of_not_int hnot φ hnt
  refine ⟨hint, fun q₀ hq₀ ↦ ?_⟩
  subst hq₀
  rcases eq_smul_canonicalTPMul_of_isNontrivialDeltaBiderivation hnt with ⟨μ, hμ, rfl⟩
  refine ⟨μ, hμ, fun m i n j ↦ ?_⟩
  simp only [LinearMap.smul_apply, canonicalTPMul_basisL]
  split_ifs <;> simp

/-- `canonicalTPMul q₀` is commutative. -/
theorem canonicalTPMul_comm (q₀ : ℤ) (x y : BlockLie ℂ (q₀ : ℂ)) :
    canonicalTPMul q₀ x y = canonicalTPMul q₀ y x := by
  rw [canonicalTPMul_apply, canonicalTPMul_apply, mul_comm]

/-- For every `q₀ : ℤ` and `δ : ℂ`, `canonicalTPMul q₀` is a `δ`-biderivation on $\mathcal{B}(q_0)$.
-/
theorem isDeltaBiderivation_canonicalTPMul (q₀ : ℤ) (δ : ℂ) :
    IsDeltaBiderivation δ (canonicalTPMul q₀) := by
  have hleft : ∀ x : BlockLie ℂ (q₀ : ℂ),
      canonicalTPMul q₀ x = coord x 0 (-(2 * q₀)) • mapD5 ℂ q₀ := fun x ↦
    LinearMap.ext fun y ↦ by
      rw [canonicalTPMul_apply, LinearMap.smul_apply, mapD5_apply_coord, smul_smul]
  rw [isDeltaBiderivation_iff_forall_left_right]
  refine ⟨fun x ↦ ?_, fun z ↦ ?_⟩
  · rw [hleft x]
    exact (LieAlgebra.deltaDerivationSubmodule ℂ (BlockLie ℂ (q₀ : ℂ)) δ).smul_mem _
      (isDeltaDerivation_mapD5 q₀ δ)
  · have hflip : (canonicalTPMul q₀).flip z = canonicalTPMul q₀ z :=
      LinearMap.ext fun x ↦ canonicalTPMul_comm q₀ x z
    rw [hflip, hleft z]
    exact (LieAlgebra.deltaDerivationSubmodule ℂ (BlockLie ℂ (q₀ : ℂ)) δ).smul_mem _
      (isDeltaDerivation_mapD5 q₀ δ)

/-- For `q₀ : ℤ`, `μ ≠ 0`, and `δ ∉ {0, 1}`, `μ • canonicalTPMul q₀` is a nontrivial
`δ`-biderivation on $\mathcal{B}(q_0)$. -/
theorem isNontrivialDeltaBiderivation_smul_canonicalTPMul (q₀ : ℤ) {μ δ : ℂ}
    (hμ : μ ≠ 0) (hδ0 : δ ≠ 0) (hδ1 : δ ≠ 1) :
    IsNontrivialDeltaBiderivation δ (μ • canonicalTPMul q₀) := by
  refine isNontrivialDeltaBiderivation_iff.mpr ⟨?_, ?_, hδ0, hδ1, ?_⟩
  · rw [isDeltaBiderivation_iff_forall_left_right]
    refine ⟨fun x ↦ ?_, fun z ↦ ?_⟩
    · exact (LieAlgebra.deltaDerivationSubmodule ℂ (BlockLie ℂ (q₀ : ℂ)) δ).smul_mem μ
        ((isDeltaBiderivation_canonicalTPMul q₀ δ).isDeltaDerivation_left x)
    · have hfl : (μ • canonicalTPMul q₀).flip z = μ • ((canonicalTPMul q₀).flip z) :=
        LinearMap.ext fun _ ↦ rfl
      rw [hfl]
      exact (LieAlgebra.deltaDerivationSubmodule ℂ (BlockLie ℂ (q₀ : ℂ)) δ).smul_mem μ
        ((isDeltaBiderivation_canonicalTPMul q₀ δ).isDeltaDerivation_right z)
  · exact smul_ne_zero hμ (canonicalTPMul_ne_zero q₀)
  · intro c hc
    have hval := congr_arg
      (fun B ↦ coord (B (basisL ℂ (q₀ : ℂ) 0 (-(2 * q₀))) (basisL ℂ (q₀ : ℂ) 0 (-(2 * q₀))))
        0 (-q₀)) hc
    simp only [LinearMap.smul_apply, canonicalTPMul_basisL, and_self, ↓reduceIte,
      lieBracketBilin_apply, lie_self, smul_zero, coord_smul, coord_basisL, mul_one,
      coord_zero] at hval
    exact hμ hval

end DeltaBiderivations

/-! ### 2. Transposed $\delta$-Poisson structures on $\mathcal{B}(q)$ -/

section TransposedDeltaPoisson

/-- If `q ∉ ℤ` and `δ ∉ {0, 1}`, then $\mathcal{B}(q)$ admits no nontrivial transposed
$\delta$-Poisson structures. -/
theorem not_isNontrivialTransposedDeltaPoissonMul_of_not_int {q δ : ℂ}
    (hq : ∀ n : ℤ, q ≠ (n : ℂ)) (hδ0 : δ ≠ 0) (hδ1 : δ ≠ 1)
    (mul : BlockLie ℂ q →ₗ[ℂ] BlockLie ℂ q →ₗ[ℂ] BlockLie ℂ q) :
    ¬ IsNontrivialTransposedDeltaPoissonMul δ mul := by
  have hle : LieAlgebra.deltaDerivationSubmodule ℂ (BlockLie ℂ q) δ ≤
      Submodule.span ℂ {(LinearMap.id : Module.End ℂ (BlockLie ℂ q))} := by
    by_cases hδh : δ = (1 / 2 : ℂ)
    · subst hδh
      rw [← idSpan_def]
      exact (half_deltaDerivation_blockLie_not_int hq).le
    · rw [deltaDerivation_blockLie_not_int_of_ne hq hδ0 hδ1 hδh]
      exact bot_le
  exact not_isNontrivialTransposedDeltaPoissonMul_of_deltaDerivation_le_span_id hle mul

/-- If `q₀ : ℤ` and `δ ∉ {0, 1}`, every nontrivial transposed $\delta$-Poisson multiplication on
$\mathcal{B}(q_0)$ equals `μ • canonicalTPMul q₀` for some `μ ≠ 0`. -/
theorem eq_smul_canonicalTPMul_of_isNontrivialTransposedDeltaPoissonMul {q₀ : ℤ} {δ : ℂ}
    (hδ0 : δ ≠ 0) (hδ1 : δ ≠ 1)
    {mul : BlockLie ℂ (q₀ : ℂ) →ₗ[ℂ] BlockLie ℂ (q₀ : ℂ) →ₗ[ℂ] BlockLie ℂ (q₀ : ℂ)}
    (hnt : IsNontrivialTransposedDeltaPoissonMul δ mul) :
    ∃ μ : ℂ, μ ≠ 0 ∧ mul = μ • canonicalTPMul q₀ := by
  rcases isNontrivialTransposedDeltaPoissonMul_iff.mp hnt with ⟨hTP, hmul_ne, _⟩
  have hle : LieAlgebra.deltaDerivationSubmodule ℂ (BlockLie ℂ (q₀ : ℂ)) δ ≤
      Submodule.span ℂ {(LinearMap.id : Module.End ℂ (BlockLie ℂ (q₀ : ℂ))), mapD5 ℂ q₀} := by
    by_cases hδh : δ = (1 / 2 : ℂ)
    · subst hδh; exact (half_deltaDerivation_blockLie_int q₀).le
    · rw [deltaDerivation_blockLie_int_of_ne q₀ hδ0 hδ1 hδh, Submodule.span_singleton_le_iff_mem]
      exact Submodule.subset_span (by simp)
  have hright : ∀ z, mul.flip z ∈
      Submodule.span ℂ {(LinearMap.id : Module.End ℂ (BlockLie ℂ (q₀ : ℂ))), mapD5 ℂ q₀} :=
    fun z ↦ hle (hTP.isDeltaDerivation_mulRight z)
  have hleft : ∀ x, mul x ∈
      Submodule.span ℂ {(LinearMap.id : Module.End ℂ (BlockLie ℂ (q₀ : ℂ))), mapD5 ℂ q₀} := by
    intro x
    have hfl : mul x = mul.flip x :=
      LinearMap.ext fun y ↦ (isTransposedDeltaPoissonMul_iff.mp hTP).1 x y
    rw [hfl]
    exact hright x
  rcases exists_eq_smul_canonicalTPMul_of_slices hleft hright with ⟨μ, rfl⟩
  refine ⟨μ, ?_, rfl⟩
  rintro rfl
  exact hmul_ne (zero_smul _ _)

/-- For any `q, δ : ℂ` with `δ ∉ {0, 1}`, if `mul` is a nontrivial transposed `δ`-Poisson structure
on $\mathcal{B}(q)$, then `q ∈ ℤ` and `mul` sends $(L_{0,-2q}, L_{0,-2q}) \mapsto \mu L_{0,-q}$ for
some `μ ≠ 0` while vanishing on all other basis pairs. -/
theorem nontrivialTransposedDeltaPoisson_classification {q δ : ℂ} (hδ0 : δ ≠ 0) (hδ1 : δ ≠ 1)
    {mul : BlockLie ℂ q →ₗ[ℂ] BlockLie ℂ q →ₗ[ℂ] BlockLie ℂ q}
    (hnt : IsNontrivialTransposedDeltaPoissonMul δ mul) :
    (∃ q₀ : ℤ, q = (q₀ : ℂ)) ∧
      ∀ q₀ : ℤ, q = (q₀ : ℂ) → ∃ μ : ℂ, μ ≠ 0 ∧
        ∀ m i n j : ℤ,
          mul (basisL ℂ q m i) (basisL ℂ q n j) =
            if m = 0 ∧ i = -(2 * q₀) ∧ n = 0 ∧ j = -(2 * q₀) then
              μ • basisL ℂ q 0 (-q₀)
            else 0 := by
  have hint : ∃ q₀ : ℤ, q = (q₀ : ℂ) := by
    by_contra hnot
    push Not at hnot
    exact not_isNontrivialTransposedDeltaPoissonMul_of_not_int hnot hδ0 hδ1 mul hnt
  refine ⟨hint, fun q₀ hq₀ ↦ ?_⟩
  subst hq₀
  rcases eq_smul_canonicalTPMul_of_isNontrivialTransposedDeltaPoissonMul hδ0 hδ1 hnt with
    ⟨μ, hμ, rfl⟩
  refine ⟨μ, hμ, fun m i n j ↦ ?_⟩
  simp only [LinearMap.smul_apply, canonicalTPMul_basisL]
  split_ifs <;> simp

/-- `canonicalTPMul q₀` is associative for every `q₀ : ℤ`. -/
theorem canonicalTPMul_assoc (q₀ : ℤ) (x y z : BlockLie ℂ (q₀ : ℂ)) :
    canonicalTPMul q₀ (canonicalTPMul q₀ x y) z =
      canonicalTPMul q₀ x (canonicalTPMul q₀ y z) := by
  rw [canonicalTPMul_apply q₀ (canonicalTPMul q₀ x y) z,
    canonicalTPMul_apply q₀ x (canonicalTPMul q₀ y z),
    canonicalTPMul_apply q₀ x y, canonicalTPMul_apply q₀ y z, coord_smul, coord_smul]
  congr 1
  ring

/-- For every `q₀ : ℤ`, `δ : ℂ`, and `μ ≠ 0`, `μ • canonicalTPMul q₀` is a nontrivial transposed
`δ`-Poisson structure on $\mathcal{B}(q_0)$. -/
theorem isNontrivialTransposedDeltaPoissonMul_smul_canonicalTPMul (q₀ : ℤ) (δ : ℂ)
    {μ : ℂ} (hμ : μ ≠ 0) :
    IsNontrivialTransposedDeltaPoissonMul δ (μ • canonicalTPMul q₀) := by
  refine isNontrivialTransposedDeltaPoissonMul_iff.mpr
    ⟨isTransposedDeltaPoissonMul_iff.mpr ⟨?_, ?_, ?_⟩,
      smul_ne_zero hμ (canonicalTPMul_ne_zero q₀), exists_lie_ne_zero_blockLie (q₀ : ℂ)⟩
  · intro x y
    simp [canonicalTPMul_comm q₀ x y]
  · intro x y z
    simp [canonicalTPMul_assoc q₀ x y z]
  · intro x y z
    have h := (isDeltaBiderivation_iff.mp (isDeltaBiderivation_canonicalTPMul q₀ δ)).1 x y z
    simp only [LinearMap.smul_apply, h, smul_lie, lie_smul, ← smul_add, smul_comm δ μ]

/-- Diagonal Lie algebra automorphism $L_{m,i} \mapsto b^i L_{m,i}$ of $\mathcal{B}(q)$ for
`b ≠ 0`. -/
noncomputable def blockDiagLieEquiv (q : ℂ) {b : ℂ} (hb : b ≠ 0) :
    BlockLie ℂ q ≃ₗ⁅ℂ⁆ BlockLie ℂ q :=
  let f : BlockLie ℂ q →ₗ[ℂ] BlockLie ℂ q :=
    mkLinear ℂ q fun m i ↦ (b ^ i) • basisL ℂ q m i
  let g : BlockLie ℂ q →ₗ[ℂ] BlockLie ℂ q :=
    mkLinear ℂ q fun m i ↦ (b⁻¹ ^ i) • basisL ℂ q m i
  { toLinearMap := f
    invFun := g
    left_inv := fun x ↦ by
      have hg : g.comp f = LinearMap.id := ext_basisL fun m i ↦ by
        simp only [f, g, LinearMap.comp_apply, mkLinear_basisL, map_smul, smul_smul,
          ← mul_zpow, mul_inv_cancel₀ hb, one_zpow, one_smul, LinearMap.id_apply]
      exact LinearMap.congr_fun hg x
    right_inv := fun y ↦ by
      have hf : f.comp g = LinearMap.id := ext_basisL fun m i ↦ by
        simp only [f, g, LinearMap.comp_apply, mkLinear_basisL, map_smul, smul_smul,
          ← mul_zpow, inv_mul_cancel₀ hb, one_zpow, one_smul, LinearMap.id_apply]
      exact LinearMap.congr_fun hf y
    map_lie' := fun {x y} ↦ sub_eq_zero.mp <|
      eq_of_bilinear_on_basisL (fun u v ↦ f ⁅u, v⁆ - ⁅f u, f v⁆)
        (fun _ ↦ by simp) (fun _ ↦ by simp)
        (fun a c _ ↦ by simp only [add_lie, map_add]; abel)
        (fun _ a c ↦ by simp only [lie_add, map_add]; abel)
        (fun r a _ ↦ by simp only [smul_lie, map_smul, smul_sub])
        (fun r _ a ↦ by simp only [lie_smul, map_smul, smul_sub])
        (fun m i n j ↦ by
          simp only [f, lie_basisL, map_smul, mkLinear_basisL, smul_lie, lie_smul, smul_smul,
            zpow_add₀ hb, ← sub_smul]
          refine smul_eq_zero_of_left ?_ _
          ring)
        x y }

@[simp]
theorem blockDiagLieEquiv_basisL (q : ℂ) {b : ℂ} (hb : b ≠ 0) (m i : ℤ) :
    blockDiagLieEquiv q hb (basisL ℂ q m i) = (b ^ i) • basisL ℂ q m i := by
  change (mkLinear ℂ q fun m i ↦ (b ^ i) • basisL ℂ q m i) (basisL ℂ q m i) = _
  simp

/-- Center-rescaling Lie algebra automorphism of $\mathcal{B}(q)$ when `q = 0`, sending
$L_{0,0} \mapsto \mu L_{0,0}$ and fixing $L_{m,i}$ for $(m, i) \neq (0, 0)$. -/
noncomputable def blockZeroScaleLieEquiv {q : ℂ} (hq : q = 0) {μ : ℂ} (hμ : μ ≠ 0) :
    BlockLie ℂ q ≃ₗ⁅ℂ⁆ BlockLie ℂ q :=
  let f : BlockLie ℂ q →ₗ[ℂ] BlockLie ℂ q :=
    mkLinear ℂ q fun m i ↦ (if m = 0 ∧ i = 0 then μ else 1) • basisL ℂ q m i
  let g : BlockLie ℂ q →ₗ[ℂ] BlockLie ℂ q :=
    mkLinear ℂ q fun m i ↦ (if m = 0 ∧ i = 0 then μ⁻¹ else 1) • basisL ℂ q m i
  { toLinearMap := f
    invFun := g
    left_inv := fun x ↦ by
      have hg : g.comp f = LinearMap.id := ext_basisL fun m i ↦ by
        by_cases h : m = 0 ∧ i = 0
        · rcases h with ⟨rfl, rfl⟩
          simp [f, g, smul_smul, mul_inv_cancel₀ hμ]
        · simp [f, g, h]
      exact LinearMap.congr_fun hg x
    right_inv := fun y ↦ by
      have hf : f.comp g = LinearMap.id := ext_basisL fun m i ↦ by
        by_cases h : m = 0 ∧ i = 0
        · rcases h with ⟨rfl, rfl⟩
          simp [f, g, smul_smul, inv_mul_cancel₀ hμ]
        · simp [f, g, h]
      exact LinearMap.congr_fun hf y
    map_lie' := fun {x y} ↦ sub_eq_zero.mp <|
      eq_of_bilinear_on_basisL (fun u v ↦ f ⁅u, v⁆ - ⁅f u, f v⁆)
        (fun _ ↦ by simp) (fun _ ↦ by simp)
        (fun a c _ ↦ by simp only [add_lie, map_add]; abel)
        (fun _ a c ↦ by simp only [lie_add, map_add]; abel)
        (fun r a _ ↦ by simp only [smul_lie, map_smul, smul_sub])
        (fun r _ a ↦ by simp only [lie_smul, map_smul, smul_sub])
        (fun m i n j ↦ by
          simp only [f, lie_basisL, hq, add_zero, map_smul, mkLinear_basisL, smul_lie, lie_smul,
            smul_smul]
          by_cases hm : m = 0 ∧ i = 0
          · rcases hm with ⟨rfl, rfl⟩; simp
          · by_cases hn : n = 0 ∧ j = 0
            · rcases hn with ⟨rfl, rfl⟩; simp
            · simp only [hm, hn, ↓reduceIte, one_mul]
              by_cases hsum : m + n = 0 ∧ i + j = 0
              · have hn_eq : n = -m := by omega
                have hj_eq : j = -i := by omega
                subst hn_eq hj_eq
                simp
              · simp [hsum])
        x y }

@[simp]
theorem blockZeroScaleLieEquiv_basisL {q : ℂ} (hq : q = 0) {μ : ℂ} (hμ : μ ≠ 0) (m i : ℤ) :
    blockZeroScaleLieEquiv hq hμ (basisL ℂ q m i) =
      (if m = 0 ∧ i = 0 then μ else 1) • basisL ℂ q m i := by
  change (mkLinear ℂ q fun m i ↦ (if m = 0 ∧ i = 0 then μ else 1) • basisL ℂ q m i)
    (basisL ℂ q m i) = _
  simp

/-- For every `q₀ : ℤ` and `μ ≠ 0`, `μ • canonicalTPMul q₀` is isomorphic to `canonicalTPMul q₀`
via a `LieAlgebra.TransposedPoissonEquiv`. -/
theorem nonempty_transposedPoissonEquiv_smul_canonical (q₀ : ℤ) {μ : ℂ} (hμ : μ ≠ 0) :
    Nonempty (LieAlgebra.TransposedPoissonEquiv (μ • canonicalTPMul q₀) (canonicalTPMul q₀)) := by
  by_cases hq₀ : q₀ = 0
  · subst hq₀
    let e : BlockLie ℂ ((0 : ℤ) : ℂ) ≃ₗ⁅ℂ⁆ BlockLie ℂ ((0 : ℤ) : ℂ) :=
      blockZeroScaleLieEquiv Int.cast_zero hμ
    refine ⟨⟨e, fun x y ↦ ?_⟩⟩
    refine sub_eq_zero.mp <|
      eq_of_bilinear_on_basisL
        (fun u v ↦ e ((μ • canonicalTPMul 0) u v) - canonicalTPMul 0 (e u) (e v))
        (fun _ ↦ by simp) (fun _ ↦ by simp)
        (fun a c _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
        (fun _ a c ↦ by simp only [map_add]; abel)
        (fun r a _ ↦ by simp [smul_sub])
        (fun r _ a ↦ by simp [smul_sub])
        (fun m i n j ↦ ?_) x y
    simp only [e, LinearMap.smul_apply, canonicalTPMul_basisL, mul_zero, neg_zero,
      blockZeroScaleLieEquiv_basisL, map_smul]
    by_cases h : m = 0 ∧ i = 0 ∧ n = 0 ∧ j = 0
    · rcases h with ⟨rfl, rfl, rfl, rfl⟩
      simp [smul_smul]
    · simp only [h, ↓reduceIte, smul_zero, map_zero, zero_sub, neg_eq_zero]
  · let N : ℕ := 3 * q₀.natAbs
    have hN : 0 < N := by
      dsimp [N]
      exact Nat.mul_pos (by decide) (Int.natAbs_pos.mpr hq₀)
    let tgt : ℂ := if 0 < q₀ then μ⁻¹ else μ
    have htgt : tgt ≠ 0 := by
      dsimp [tgt]; split_ifs
      · exact inv_ne_zero hμ
      · exact hμ
    rcases IsAlgClosed.exists_pow_nat_eq tgt hN with ⟨b, hb_pow⟩
    have hb : b ≠ 0 := by
      rintro rfl
      rw [zero_pow hN.ne'] at hb_pow
      exact htgt hb_pow.symm
    have hb_3q : b ^ (3 * q₀) = μ⁻¹ := by
      by_cases hpos : 0 < q₀
      · have h3q : 3 * q₀ = (N : ℤ) := by
          dsimp [N]; omega
        have ht : tgt = μ⁻¹ := by dsimp [tgt]; simp [hpos]
        rw [h3q, zpow_natCast, hb_pow, ht]
      · have h3q : 3 * q₀ = -(N : ℤ) := by
          dsimp [N]; omega
        have ht : tgt = μ := by dsimp [tgt]; simp [hpos]
        rw [h3q, zpow_neg, zpow_natCast, hb_pow, ht]
    refine ⟨⟨blockDiagLieEquiv (q₀ : ℂ) hb, fun x y ↦ ?_⟩⟩
    refine sub_eq_zero.mp <|
      eq_of_bilinear_on_basisL
        (fun u v ↦ blockDiagLieEquiv (q₀ : ℂ) hb ((μ • canonicalTPMul q₀) u v) -
          canonicalTPMul q₀ (blockDiagLieEquiv (q₀ : ℂ) hb u)
            (blockDiagLieEquiv (q₀ : ℂ) hb v))
        (fun _ ↦ by simp) (fun _ ↦ by simp)
        (fun a c _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
        (fun _ a c ↦ by simp only [map_add]; abel)
        (fun r a _ ↦ by simp [smul_sub])
        (fun r _ a ↦ by simp [smul_sub])
        (fun m i n j ↦ ?_) x y
    simp only [LinearMap.smul_apply, canonicalTPMul_basisL, blockDiagLieEquiv_basisL, map_smul]
    by_cases h : m = 0 ∧ i = -(2 * q₀) ∧ n = 0 ∧ j = -(2 * q₀)
    · rcases h with ⟨rfl, rfl, rfl, rfl⟩
      simp only [and_self, ↓reduceIte, blockDiagLieEquiv_basisL, smul_smul, ← sub_smul]
      have hexp : -q₀ = -(2 * q₀) + -(2 * q₀) + 3 * q₀ := by omega
      have hsc : μ * b ^ (-q₀) - b ^ (-(2 * q₀)) * b ^ (-(2 * q₀)) = 0 := by
        rw [hexp, zpow_add₀ hb, zpow_add₀ hb, hb_3q]
        calc μ * (b ^ (-(2 * q₀)) * b ^ (-(2 * q₀)) * μ⁻¹) - b ^ (-(2 * q₀)) * b ^ (-(2 * q₀))
            = (μ * μ⁻¹) * (b ^ (-(2 * q₀)) * b ^ (-(2 * q₀))) -
                b ^ (-(2 * q₀)) * b ^ (-(2 * q₀)) := by ring
          _ = 0 := by rw [mul_inv_cancel₀ hμ, one_mul, sub_self]
      rw [hsc, zero_smul]
    · simp only [h, ↓reduceIte, smul_zero, map_zero, sub_self]

/-- For any `q₀ : ℤ` and `δ ∉ {0, 1}`, every nontrivial transposed `δ`-Poisson structure on
$\mathcal{B}(q_0)$ is isomorphic (`LieAlgebra.TransposedPoissonEquiv`) to `canonicalTPMul q₀`. -/
theorem nonempty_transposedPoissonEquiv_canonical {q₀ : ℤ} {δ : ℂ} (hδ0 : δ ≠ 0) (hδ1 : δ ≠ 1)
    {mul : BlockLie ℂ (q₀ : ℂ) →ₗ[ℂ] BlockLie ℂ (q₀ : ℂ) →ₗ[ℂ] BlockLie ℂ (q₀ : ℂ)}
    (hnt : IsNontrivialTransposedDeltaPoissonMul δ mul) :
    Nonempty (LieAlgebra.TransposedPoissonEquiv mul (canonicalTPMul q₀)) := by
  rcases eq_smul_canonicalTPMul_of_isNontrivialTransposedDeltaPoissonMul hδ0 hδ1 hnt with
    ⟨μ, hμ, rfl⟩
  exact nonempty_transposedPoissonEquiv_smul_canonical q₀ hμ

/-! ### 3. Sharpness of $\delta \neq 0$ at $\delta = 0$ -/

/-- Idempotent bilinear multiplication $e \cdot e = e$ for $e = L_{0, -n_0}$ on $\mathcal{B}(q)$,
vanishing on all other basis pairs. -/
noncomputable def deltaZeroIdempotentMul (q : ℂ) (n₀ : ℤ) :
    BlockLie ℂ q →ₗ[ℂ] BlockLie ℂ q →ₗ[ℂ] BlockLie ℂ q :=
  mkBilin ℂ q fun m i n j ↦
    if m = 0 ∧ i = -n₀ ∧ n = 0 ∧ j = -n₀ then basisL ℂ q 0 (-n₀) else 0

@[simp]
theorem deltaZeroIdempotentMul_basisL (q : ℂ) (n₀ m i n j : ℤ) :
    deltaZeroIdempotentMul q n₀ (basisL ℂ q m i) (basisL ℂ q n j) =
      if m = 0 ∧ i = -n₀ ∧ n = 0 ∧ j = -n₀ then basisL ℂ q 0 (-n₀) else 0 := by
  unfold deltaZeroIdempotentMul
  simp

/-- Explicit coordinate formula for `deltaZeroIdempotentMul q n₀` on arbitrary elements. -/
theorem deltaZeroIdempotentMul_apply (q : ℂ) (n₀ : ℤ) (x y : BlockLie ℂ q) :
    deltaZeroIdempotentMul q n₀ x y =
      (coord x 0 (-n₀) * coord y 0 (-n₀)) • basisL ℂ q 0 (-n₀) := by
  have h : deltaZeroIdempotentMul q n₀ = rankOneSymBilin q 0 (-n₀) (basisL ℂ q 0 (-n₀)) :=
    mkBilin_ite_eq_rankOneSymBilin q 0 (-n₀) (basisL ℂ q 0 (-n₀))
  exact LinearMap.congr_fun (LinearMap.congr_fun h x) y

/-- Whenever `2 * q = (n₀ : ℂ)` for `n₀ : ℤ`, `deltaZeroIdempotentMul q n₀` is a nontrivial
transposed `0`-Poisson structure on $\mathcal{B}(q)$. -/
theorem isNontrivialTransposedDeltaPoissonMul_zero_idempotent {q : ℂ} {n₀ : ℤ}
    (hn₀ : 2 * q = (n₀ : ℂ)) :
    IsNontrivialTransposedDeltaPoissonMul 0 (deltaZeroIdempotentMul q n₀) := by
  refine isNontrivialTransposedDeltaPoissonMul_iff.mpr
    ⟨isTransposedDeltaPoissonMul_iff.mpr ⟨?_, ?_, ?_⟩, ?_, exists_lie_ne_zero_blockLie q⟩
  · intro x y
    rw [deltaZeroIdempotentMul_apply, deltaZeroIdempotentMul_apply, mul_comm]
  · intro x y z
    rw [deltaZeroIdempotentMul_apply q n₀ (deltaZeroIdempotentMul q n₀ x y) z,
      deltaZeroIdempotentMul_apply q n₀ x (deltaZeroIdempotentMul q n₀ y z),
      deltaZeroIdempotentMul_apply q n₀ x y, deltaZeroIdempotentMul_apply q n₀ y z,
      coord_smul, coord_smul]
    congr 1
    ring
  · intro x y z
    rw [zero_smul, deltaZeroIdempotentMul_apply, coord_lie_zero_neg_two_eq_zero hn₀ y z,
      mul_zero, zero_smul]
  · intro h0
    have hc := congr_arg
      (fun B ↦ coord (B (basisL ℂ q 0 (-n₀)) (basisL ℂ q 0 (-n₀))) 0 (-n₀)) h0
    simp at hc

/-- For `δ = 0` and `q = 1 / 2 ∉ ℤ`, $\mathcal{B}(1/2)$ admits a nontrivial transposed `0`-Poisson
structure, demonstrating that the assumption `δ ≠ 0` cannot be omitted in the non-integer rigidity
of transposed $\delta$-Poisson structures. -/
theorem remark_delta_zero_half_not_int :
    (∀ n : ℤ, (1 / 2 : ℂ) ≠ (n : ℂ)) ∧
      IsNontrivialTransposedDeltaPoissonMul 0 (deltaZeroIdempotentMul (1 / 2) 1) := by
  refine ⟨fun n hn ↦ ?_, isNontrivialTransposedDeltaPoissonMul_zero_idempotent (by norm_num)⟩
  have h2 : ((1 : ℤ) : ℂ) = ((2 * n : ℤ) : ℂ) := by
    push_cast
    linear_combination 2 * hn
  have hz : (1 : ℤ) = 2 * n := Int.cast_injective h2
  omega

/-- For `δ = 0` and any nonzero integer `q₀ ≠ 0`, `deltaZeroIdempotentMul (q₀ : ℂ) (2 * q₀)` is a
nontrivial transposed `0`-Poisson structure on $\mathcal{B}(q_0)$ that is not a scalar multiple of
`canonicalTPMul q₀`. -/
theorem remark_delta_zero_int_ne_zero_not_canonical {q₀ : ℤ} (hq₀ : q₀ ≠ 0) :
    IsNontrivialTransposedDeltaPoissonMul 0 (deltaZeroIdempotentMul (q₀ : ℂ) (2 * q₀)) ∧
      ∀ μ : ℂ, deltaZeroIdempotentMul (q₀ : ℂ) (2 * q₀) ≠ μ • canonicalTPMul q₀ := by
  refine ⟨isNontrivialTransposedDeltaPoissonMul_zero_idempotent (by push_cast; ring), fun μ h ↦ ?_⟩
  have hc := congr_arg
    (fun B ↦ coord (B (basisL ℂ (q₀ : ℂ) 0 (-(2 * q₀))) (basisL ℂ (q₀ : ℂ) 0 (-(2 * q₀))))
      0 (-(2 * q₀))) h
  have hne : -q₀ ≠ -(2 * q₀) := by omega
  simp only [deltaZeroIdempotentMul_basisL, LinearMap.smul_apply, canonicalTPMul_basisL, and_self,
    ↓reduceIte, coord_basisL, coord_smul, hne, and_false, mul_zero] at hc
  exact one_ne_zero hc

/-- For every `q₀ : ℤ` and `δ : ℂ`, `canonicalTPMul q₀` is a nontrivial transposed
`δ`-Poisson structure on $\mathcal{B}(q_0)$. -/
theorem isNontrivialTransposedDeltaPoissonMul_canonicalTPMul (q₀ : ℤ) (δ : ℂ) :
    IsNontrivialTransposedDeltaPoissonMul δ (canonicalTPMul q₀) := by
  simpa using isNontrivialTransposedDeltaPoissonMul_smul_canonicalTPMul q₀ δ one_ne_zero

/-- Up to `LieAlgebra.TransposedPoissonEquiv`, any two nontrivial transposed `δ`-Poisson
structures (`δ ∉ {0, 1}`) on `BlockLie ℂ (q₀ : ℂ)` are isomorphic. -/
theorem nonempty_transposedPoissonEquiv_of_isNontrivialTransposedDeltaPoissonMul
    {q₀ : ℤ} {δ : ℂ} (hδ0 : δ ≠ 0) (hδ1 : δ ≠ 1)
    {mul₁ mul₂ : BlockLie ℂ (q₀ : ℂ) →ₗ[ℂ] BlockLie ℂ (q₀ : ℂ) →ₗ[ℂ] BlockLie ℂ (q₀ : ℂ)}
    (h₁ : IsNontrivialTransposedDeltaPoissonMul δ mul₁)
    (h₂ : IsNontrivialTransposedDeltaPoissonMul δ mul₂) :
    Nonempty (LieAlgebra.TransposedPoissonEquiv mul₁ mul₂) := by
  rcases nonempty_transposedPoissonEquiv_canonical hδ0 hδ1 h₁ with ⟨e₁⟩
  rcases nonempty_transposedPoissonEquiv_canonical hδ0 hδ1 h₂ with ⟨e₂⟩
  exact ⟨e₁.trans e₂.symm⟩

/-- For `q₀ ≠ 0` and any `μ : ℂ`, the idempotent transposed `0`-Poisson multiplication
`deltaZeroIdempotentMul (q₀ : ℂ) (2 * q₀)` is not isomorphic
(`LieAlgebra.TransposedPoissonEquiv`) to `μ • canonicalTPMul q₀`. -/
theorem isEmpty_transposedPoissonEquiv_zero_idempotent_canonical {q₀ : ℤ} (hq₀ : q₀ ≠ 0)
    (μ : ℂ) :
    IsEmpty (LieAlgebra.TransposedPoissonEquiv
      (deltaZeroIdempotentMul (q₀ : ℂ) (2 * q₀)) (μ • canonicalTPMul q₀)) := by
  refine ⟨fun e ↦ ?_⟩
  set e0 := basisL ℂ (q₀ : ℂ) 0 (-(2 * q₀))
  have hidem : deltaZeroIdempotentMul (q₀ : ℂ) (2 * q₀) e0 e0 = e0 := by
    simp [e0]
  have hmap : (μ • canonicalTPMul q₀) (e e0) (e e0) = e e0 := by
    rw [← e.map_mul, hidem]
  have hne : -q₀ ≠ -(2 * q₀) := by omega
  have hnil : (μ • canonicalTPMul q₀) ((μ • canonicalTPMul q₀) (e e0) (e e0)) (e e0) = 0 := by
    simp only [LinearMap.smul_apply, canonicalTPMul_apply, coord_smul, coord_basisL,
      hne, and_false, ↓reduceIte, mul_zero, zero_mul, zero_smul, smul_zero]
  rw [hmap, hmap] at hnil
  have he0_ne : e0 ≠ 0 := basisL_ne_zero 0 (-(2 * q₀))
  exact he0_ne (e.toLieEquiv.injective (hnil.trans e.map_zero.symm))

/-- Non-vacuity witness for Corollaries 14 and 15 at `q₀ = 1` and `δ = 2`. -/
theorem witness_corollaries :
    IsNontrivialDeltaBiderivation (2 : ℂ) (canonicalTPMul 1) ∧
      IsNontrivialTransposedDeltaPoissonMul (2 : ℂ) (canonicalTPMul 1) :=
  ⟨by
    have h21 : (2 : ℂ) ≠ 1 := by
      intro h
      have h1 : (1 : ℂ) = 0 := by linear_combination h
      exact one_ne_zero h1
    simpa using isNontrivialDeltaBiderivation_smul_canonicalTPMul 1 (μ := 1) (δ := 2)
      one_ne_zero two_ne_zero h21,
    isNontrivialTransposedDeltaPoissonMul_canonicalTPMul 1 2⟩

end TransposedDeltaPoisson

end Papers.arxiv_2610_12481
