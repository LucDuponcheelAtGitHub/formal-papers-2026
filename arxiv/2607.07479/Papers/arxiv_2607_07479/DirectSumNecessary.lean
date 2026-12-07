module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gianira N. Alfarano, Alessandro Neri,
   Beatrice Toesca, "Combinatorial constructions of Schubert subspace codes", arXiv:2607.07479,
   https://arxiv.org/abs/2607.07479. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_07479.DirectSumSufficient

import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomialBounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.FieldTheory.Finite.Basic

/-!
# Necessary Conditions and Comparison for Direct-Sum Schubert Subspace Codes

This module formalizes Sections 3.2 (`Necessary conditions`) and 3.3 (`Comparison between
necessary and sufficient conditions`) of Gianira N. Alfarano, Alessandro Neri, and Beatrice Toesca,
*Combinatorial constructions of Schubert subspace codes* (`arXiv:2607.07479`):

1. **Fiber intersection & injectivity**:
   bounds on $\dim_F(A_1 \cap A_2)$ for colliding fibers and forced injectivity of $\varphi$ with
   $|\mathcal{A}| \le \binom{n - u}{k - \ell}_q$ when $\ell + t < k$.
2. **Independent sets & chromatic bounds**:
   fibers $\varphi^{-1}(B)$ are independent sets in $J_q(U, \ell)^{k - t - 1}$, yielding
   $\chi(J_q(U, \ell)^{k - t - 1}[\mathcal{A}_0]) \le \binom{n - u}{k - \ell}_q$ and complete-power
   injectivity.
3. **Asymptotic bounds at $t = \ell - 1$**:
   sharp parameter bounds for all finite fields with $q \ge 3$ (via $C_q < q$) and threshold form.
4. **Clique-spread & clique upper conditions**:
   bijective correspondence between cliques in $J_q(U, \ell)^{\ell - t}[\mathcal{A}_0]$ and partial
   $(k - \ell)$-spreads for $\ell + 1 \le k$, unconditional sunflower bound
   $2u \le 2\ell + n - k$, repaired bound under $\ell < u$ over every finite field, and an explicit
   counterexample at $(n, k, u, \ell, t) = (4, 3, 2, 2, 1)$ when $u = \ell$.
5. **Section 3.3 comparison and Example 3.21**:
   exponent comparison, Beutelspacher partial-$2$-spread arithmetic bounds and failure witnesses at
   $(2, 16)$ and $(9, 15)$, optimality corollaries for $(5, 6, 3, 2)$, and necessity/chromatic
   thresholds at $n \ge 11$ and $n > 11$, plus a binary witness at $n = 17$.

## Main declarations

- `finrank_inf_add_le_of_isLTIntersectingSet_directSumCode`,
  `finrank_inf_int_le_of_isLTIntersectingSet_directSumCode`,
  `injOn_and_ncard_le_qBinom_of_isLTIntersectingSet_directSumCode`,
  `injOn_and_maxCodeCard_le_qBinom_of_isLTIntersectingSet_directSumCode`
- `isIndepSet_grassmannGraph_graphPower_preimage_directSumCode`,
  `injOn_of_graphPower_eq_top_of_isLTIntersectingSet_directSumCode`,
  `chromaticNumber_induce_graphPower_le_qBinom_of_directSumCode`,
  `chromaticNumber_graphPower_le_qBinom_of_directSumCode`,
  `maxCodeCard_le_qBinom_of_le_of_isLTIntersectingSet_directSumCode`
- `parameter_bounds_of_isLTIntersectingSet_directSumCode_of_three_le_card`,
  `exists_threshold_parameter_bounds_of_isLTIntersectingSet_directSumCode`
- `exists_isPartialSpread_ncard_eq_cliqueNum_of_isLTIntersectingSet_directSumCode`,
  `exists_isPartialSpread_ncard_eq_cliqueNum_grassmannGraph`,
  `two_mul_le_two_mul_add_sub_of_isLTIntersectingSet_directSumCode`,
  `le_sub_and_two_mul_le_of_lt_of_isLTIntersectingSet_directSumCode`,
  `exists_counterexample_prop_clique_upper_cond`,
  `parameter_bounds_of_isLTIntersectingSet_directSumCode_of_clique_nonComplete`
- `nonComplete_necessary_of_sufficient`,
  `beutelspacher_fin_six_ge_ten_mul_pow_six_of_even`,
  `beutelspacher_fin_six_ge_ten_mul_pow_six_of_odd`,
  `beutelspacher_fin_six_ge_ten_mul_pow_six_of_fifteen`,
  `beutelspacher_fin_six_two_sixteen_lt`,
  `beutelspacher_fin_six_nine_fifteen_lt`,
  `maxLTIntersectingCard_example_5_6_3_2_of_even`,
  `maxLTIntersectingCard_example_5_6_3_2_of_odd`,
  `maxLTIntersectingCard_example_5_6_3_2_of_fifteen`,
  `example_5_6_3_2_necessary_eleven_le`,
  `example_5_6_3_2_chromatic_le_qBinom_of_eleven_lt`,
  `maxLTIntersectingCard_zmod_two_fin_seventeen_five_six_three_two`

## Source correspondence

- `combinatorial_constructions_Schubert.tex`
  (Sections 3.2–3.3):
  - Lemma 3.12 (lines 929–934): `finrank_inf_add_le_of_isLTIntersectingSet_directSumCode`,
    `finrank_inf_int_le_of_isLTIntersectingSet_directSumCode`.
  - Corollary 3.13 (lines 952–958):
    `injOn_and_ncard_le_qBinom_of_isLTIntersectingSet_directSumCode`,
    `injOn_and_maxCodeCard_le_qBinom_of_isLTIntersectingSet_directSumCode`.
  - Proposition 3.14 (lines 978–981) & complete-graph remark (lines 998–999):
    `isIndepSet_grassmannGraph_graphPower_preimage_directSumCode`,
    `injOn_of_graphPower_eq_top_of_isLTIntersectingSet_directSumCode`.
  - Corollary 3.15 (lines 1003–1008) & Remark 3.17 (lines 1076–1087):
    `chromaticNumber_induce_graphPower_le_qBinom_of_directSumCode`,
    `chromaticNumber_graphPower_le_qBinom_of_directSumCode`,
    `maxCodeCard_le_qBinom_of_le_of_isLTIntersectingSet_directSumCode`.
  - Corollary 3.16 (lines 1030–1039):
    `parameter_bounds_of_isLTIntersectingSet_directSumCode_of_three_le_card`,
    `exists_threshold_parameter_bounds_of_isLTIntersectingSet_directSumCode`.
  - Proposition 3.18 (lines 1093–1096):
    `exists_isPartialSpread_ncard_eq_cliqueNum_of_isLTIntersectingSet_directSumCode`,
    `exists_isPartialSpread_ncard_eq_cliqueNum_grassmannGraph`.
  - Proposition 3.19 (lines 1133–1180) & Remark 3.20 (lines 1182–1202):
    `two_mul_le_two_mul_add_sub_of_isLTIntersectingSet_directSumCode`,
    `le_sub_and_two_mul_le_of_lt_of_isLTIntersectingSet_directSumCode`,
    `exists_counterexample_prop_clique_upper_cond`,
    `parameter_bounds_of_isLTIntersectingSet_directSumCode_of_clique_nonComplete`.
  - Section 3.3 & Example 3.21 (lines 1259–1297): `nonComplete_necessary_of_sufficient`,
    `beutelspacher_fin_six_ge_ten_mul_pow_six_of_*`, `beutelspacher_fin_six_*_lt`,
    `maxLTIntersectingCard_example_5_6_3_2_of_*`, `example_5_6_3_2_necessary_eleven_le`,
    `example_5_6_3_2_chromatic_le_qBinom_of_eleven_lt`,
    `maxLTIntersectingCard_zmod_two_fin_seventeen_five_six_three_two`.

## Formalization Notes

- **Formalization note on Proposition 3.19 (Section 3.2, lines 1133–1180)**:
  at $u = \ell$ (so $U$ contains no $(\ell + 1)$-subspace), Type (ii) cliques in $J_q(u, \ell)$ do
  not exist and $u \le n - k$ need not hold; `exists_counterexample_prop_clique_upper_cond` gives
  an explicit witness at $(n, k, u, \ell, t) = (4, 3, 2, 2, 1)$ over every finite field where
  $2 \not\le 4 - 3$. The bound $2u \le 2\ell + n - k$ holds unconditionally
  (`two_mul_le_two_mul_add_sub_*`), while adding $\ell < u$ restores both bounds
  (`le_sub_and_two_mul_le_of_lt_*`).
- **Formalization note on Example 3.21 (Section 3.3, lines 1283–1286, $n > 11$ vs $n \ge 11$)**: for
  $(k, u, \ell, t) = (5, 6, 3, 2)$, Corollary 3.16 yields $11 \le n$
  (`example_5_6_3_2_necessary_eleven_le`), while strict exponent dominance $6 < 2(n - 8)$ gives
  $11 < n$ and guarantees $\chi(J_q(6, 3)^2) \le \binom{n - 6}{2}_q$ for every finite field
  (`example_5_6_3_2_chromatic_le_qBinom_of_eleven_lt`).
-/

public section

namespace Papers.arxiv_2607_07479

open SubspaceCode

private lemma finite_submodule_aux {F V : Type*} [DivisionRing F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] :
    Finite (Submodule F V) := by
  have _ : Finite V := Module.finite_of_finite F
  exact Finite.of_injective (SetLike.coe : Submodule F V → Set V) SetLike.coe_injective

private lemma finrank_compl_eq_sub {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {n u : ℕ} {U V' : Submodule F V} (hn : Module.finrank F V = n)
    (hU : Module.finrank F U = u) (hUV : IsCompl U V') :
    Module.finrank F V' = n - u := by
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq U V'
  rw [hUV.sup_eq_top, hUV.inf_eq_bot, finrank_top, finrank_bot, add_zero, hn, hU] at hmod
  omega

private lemma liftU_spec_of_isConstantDimCode {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] {ℓ : ℕ} {U : Submodule F V} {𝒜₀ : Set (Submodule F U)}
    (h𝒜 : IsConstantDimCode ℓ 𝒜₀) :
    ∀ A ∈ Submodule.map U.subtype '' 𝒜₀, A ≤ U ∧ Module.finrank F A = ℓ := by
  rintro _ ⟨A₀, hA₀, rfl⟩
  refine ⟨Submodule.map_subtype_le U A₀, ?_⟩
  rw [(Submodule.equivMapOfInjective U.subtype U.injective_subtype A₀).symm.finrank_eq]
  exact h𝒜 A₀ hA₀

private lemma map_subtype_image_finrank_eq {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] (U : Submodule F V) (ℓ : ℕ) :
    Submodule.map U.subtype '' {W : Submodule F U | Module.finrank F W = ℓ} =
      {W : Submodule F V | W ≤ U ∧ Module.finrank F W = ℓ} := by
  ext W
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨?_, fun ⟨hWU, hWdim⟩ ↦ ⟨W.comap U.subtype, ?_, ?_⟩⟩
  · rintro ⟨A₀, hA₀, rfl⟩
    exact ⟨Submodule.map_subtype_le U A₀,
      (Submodule.equivMapOfInjective U.subtype U.injective_subtype A₀).symm.finrank_eq.trans hA₀⟩
  · rwa [(Submodule.comapSubtypeEquivOfLe hWU).finrank_eq]
  · rw [Submodule.map_comap_subtype, inf_eq_right.mpr hWU]

private lemma real_le_two_mul_add_sub_div_two {u ℓ n k : ℕ} (hk : k ≤ 2 * ℓ + n)
    (h : 2 * u ≤ 2 * ℓ + n - k) : (u : ℝ) ≤ (2 * (ℓ : ℝ) + n - k) / 2 := by
  have hcast : ((2 * u : ℕ) : ℝ) ≤ ((2 * ℓ + n - k : ℕ) : ℝ) := Nat.cast_le.mpr h
  push_cast [hk] at hcast
  linarith

/-! ### 1. Fiber Intersection Bound -/

section FiberIntersectionBound

variable {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- **Fiber intersection bound**: if `U` and `V'` are complementary subspaces
of a finite-dimensional space `V`, `𝒜` consists of `ℓ`-subspaces of `U`, `φ` maps `𝒜` into
`(k - ℓ)`-subspaces of `V'` with `ℓ ≤ k`, and `directSumCode 𝒜 φ` is an $(\ell, t)$-intersecting
set, then any two distinct `A₁, A₂ ∈ 𝒜` with `φ A₁ = φ A₂` satisfy
`Module.finrank F ↥(A₁ ⊓ A₂) + k ≤ ℓ + t`. -/
theorem finrank_inf_add_le_of_isLTIntersectingSet_directSumCode
    {k ℓ t : ℕ} {U V' : Submodule F V} (hUV : IsCompl U V')
    {𝒜 : Set (Submodule F V)} {φ : Submodule F V → Submodule F V}
    (h𝒜 : ∀ A ∈ 𝒜, A ≤ U ∧ Module.finrank F A = ℓ)
    (hφ : ∀ A ∈ 𝒜, φ A ≤ V' ∧ Module.finrank F (φ A) = k - ℓ) (hℓk : ℓ ≤ k)
    (hS : IsLTIntersectingSet k U ℓ t (directSumCode 𝒜 φ))
    {A₁ A₂ : Submodule F V} (h₁ : A₁ ∈ 𝒜) (h₂ : A₂ ∈ 𝒜) (hne : A₁ ≠ A₂)
    (hφ_eq : φ A₁ = φ A₂) :
    Module.finrank F ↥(A₁ ⊓ A₂) + k ≤ ℓ + t := by
  have hinter := (isLTIntersectingSet_directSumCode_iff hUV h𝒜 hφ hℓk).mp hS A₁ h₁ A₂ h₂ hne
  rw [← hφ_eq, inf_idem, (hφ A₁ h₁).2] at hinter
  omega

/-- **Signed fiber intersection bound**: under the hypotheses of
`finrank_inf_add_le_of_isLTIntersectingSet_directSumCode`, the integer inequality
`(Module.finrank F ↥(A₁ ⊓ A₂) : ℤ) ≤ (ℓ : ℤ) + t - k` holds unconditionally, even when
`ℓ + t < k`. -/
theorem finrank_inf_int_le_of_isLTIntersectingSet_directSumCode
    {k ℓ t : ℕ} {U V' : Submodule F V} (hUV : IsCompl U V')
    {𝒜 : Set (Submodule F V)} {φ : Submodule F V → Submodule F V}
    (h𝒜 : ∀ A ∈ 𝒜, A ≤ U ∧ Module.finrank F A = ℓ)
    (hφ : ∀ A ∈ 𝒜, φ A ≤ V' ∧ Module.finrank F (φ A) = k - ℓ) (hℓk : ℓ ≤ k)
    (hS : IsLTIntersectingSet k U ℓ t (directSumCode 𝒜 φ))
    {A₁ A₂ : Submodule F V} (h₁ : A₁ ∈ 𝒜) (h₂ : A₂ ∈ 𝒜) (hne : A₁ ≠ A₂)
    (hφ_eq : φ A₁ = φ A₂) :
    (Module.finrank F ↥(A₁ ⊓ A₂) : ℤ) ≤ (ℓ : ℤ) + t - k := by
  have hnat := finrank_inf_add_le_of_isLTIntersectingSet_directSumCode
    hUV h𝒜 hφ hℓk hS h₁ h₂ hne hφ_eq
  omega

end FiberIntersectionBound

/-! ### 2. Injectivity Necessary Condition -/

section InjectivityNecessary

/-- **Injectivity necessary condition**: if `ℓ + t < k` and
`directSumCode 𝒜 φ` is an $(\ell, t)$-intersecting set, then `φ` is injective on `𝒜` and
`𝒜.ncard ≤ qBinom (Nat.card F) (Module.finrank F V') (k - ℓ)`. -/
theorem injOn_and_ncard_le_qBinom_of_isLTIntersectingSet_directSumCode
    {F V : Type*} [DivisionRing F] [Finite F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {k ℓ t : ℕ} {U V' : Submodule F V} (hUV : IsCompl U V')
    {𝒜 : Set (Submodule F V)} {φ : Submodule F V → Submodule F V}
    (h𝒜 : ∀ A ∈ 𝒜, A ≤ U ∧ Module.finrank F A = ℓ)
    (hφ : ∀ A ∈ 𝒜, φ A ≤ V' ∧ Module.finrank F (φ A) = k - ℓ) (hℓk : ℓ ≤ k)
    (hS : IsLTIntersectingSet k U ℓ t (directSumCode 𝒜 φ)) (hlt : ℓ + t < k) :
    Set.InjOn φ 𝒜 ∧ 𝒜.ncard ≤ qBinom (Nat.card F) (Module.finrank F V') (k - ℓ) := by
  have hinj : Set.InjOn φ 𝒜 := by
    intro A₁ h₁ A₂ h₂ heq
    by_contra hne
    have hbd := finrank_inf_add_le_of_isLTIntersectingSet_directSumCode
      hUV h𝒜 hφ hℓk hS h₁ h₂ hne heq
    omega
  refine ⟨hinj, ?_⟩
  have _ : Finite (Submodule F V) := finite_submodule_aux
  let target : Set (Submodule F V) := {W : Submodule F V | W ≤ V' ∧ Module.finrank F W = k - ℓ}
  have hsub : φ '' 𝒜 ⊆ target := by
    rintro _ ⟨A, hA, rfl⟩
    exact hφ A hA
  have htarget : target.ncard = qBinom (Nat.card F) (Module.finrank F V') (k - ℓ) := by
    rw [Set.ncard_def, ← Submodule.natCard_le_and_finrank_eq V' (k - ℓ)]
    rfl
  calc 𝒜.ncard = (φ '' 𝒜).ncard := hinj.ncard_image.symm
    _ ≤ target.ncard := Set.ncard_le_ncard hsub (Set.toFinite target)
    _ = qBinom (Nat.card F) (Module.finrank F V') (k - ℓ) := htarget

/-- **Injectivity necessary condition for optimal codes**:
when `𝒜₀` is a constant-dimension `ℓ` subspace code in `U` attaining
`maxCodeCard F U ℓ (2 * (ℓ - t))`, `ℓ + t < k`, and
`directSumCode (Submodule.map U.subtype '' 𝒜₀) φ` is an $(\ell, t)$-intersecting set, `φ` is
injective on `Submodule.map U.subtype '' 𝒜₀` and
`maxCodeCard F (Fin u → F) ℓ (2 * (ℓ - t)) ≤ qBinom (Nat.card F) (n - u) (k - ℓ)`. -/
theorem injOn_and_maxCodeCard_le_qBinom_of_isLTIntersectingSet_directSumCode
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {n k u ℓ t : ℕ} (hn : Module.finrank F V = n) {U V' : Submodule F V}
    (hU : Module.finrank F U = u) (hUV : IsCompl U V')
    {𝒜₀ : Set (Submodule F U)} (h𝒜_dim : IsConstantDimCode ℓ 𝒜₀)
    (h𝒜_card : 𝒜₀.ncard = maxCodeCard F U ℓ (2 * (ℓ - t)))
    {φ : Submodule F V → Submodule F V}
    (hφ : ∀ A ∈ Submodule.map U.subtype '' 𝒜₀, φ A ≤ V' ∧ Module.finrank F (φ A) = k - ℓ)
    (hS : IsLTIntersectingSet k U ℓ t (directSumCode (Submodule.map U.subtype '' 𝒜₀) φ))
    (hlt : ℓ + t < k) :
    Set.InjOn φ (Submodule.map U.subtype '' 𝒜₀) ∧
      maxCodeCard F (Fin u → F) ℓ (2 * (ℓ - t)) ≤ qBinom (Nat.card F) (n - u) (k - ℓ) := by
  have h𝒜_V := liftU_spec_of_isConstantDimCode h𝒜_dim
  obtain ⟨hinj, hcard⟩ := injOn_and_ncard_le_qBinom_of_isLTIntersectingSet_directSumCode
    hUV h𝒜_V hφ (by omega : ℓ ≤ k) hS hlt
  have hV' : Module.finrank F V' = n - u := finrank_compl_eq_sub hn hU hUV
  have himg : (Submodule.map U.subtype '' 𝒜₀).ncard = 𝒜₀.ncard :=
    Set.ncard_image_of_injective 𝒜₀ (Submodule.map_injective_of_injective U.injective_subtype)
  have hmax : maxCodeCard F (Fin u → F) ℓ (2 * (ℓ - t)) = maxCodeCard F U ℓ (2 * (ℓ - t)) :=
    maxCodeCard_eq_of_card_eq_of_finrank_eq rfl (by rw [hU, Module.finrank_fin_fun]) _ _
  rw [himg, h𝒜_card, ← hmax, hV'] at hcard
  exact ⟨hinj, hcard⟩

end InjectivityNecessary

/-! ### 3. Independent Sets, Chromatic Bounds, and Complete Powers -/

section IndepAndChromaticNecessary

/-- **Fiber independence**: for every `B : Submodule F V`, the preimage of
`B` under `φ` inside `{A : {W : Submodule F U // Module.finrank F W = ℓ} | A.1 ∈ 𝒜₀}` is an
independent set of `(SimpleGraph.grassmannGraph F U ℓ).graphPower (k - t - 1)`. -/
theorem isIndepSet_grassmannGraph_graphPower_preimage_directSumCode
    {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {k ℓ t : ℕ} {U V' : Submodule F V} (hUV : IsCompl U V')
    {𝒜₀ : Set (Submodule F U)} {φ : Submodule F V → Submodule F V}
    (hφ : ∀ A ∈ Submodule.map U.subtype '' 𝒜₀, φ A ≤ V' ∧ Module.finrank F (φ A) = k - ℓ)
    (hS : IsLTIntersectingSet k U ℓ t (directSumCode (Submodule.map U.subtype '' 𝒜₀) φ))
    (B : Submodule F V) :
    ((SimpleGraph.grassmannGraph F U ℓ).graphPower (k - t - 1)).IsIndepSet
      {A : {W : Submodule F U // Module.finrank F W = ℓ} |
        A.1 ∈ 𝒜₀ ∧ φ (A.1.map U.subtype) = B} := by
  rw [SimpleGraph.isIndepSet_iff]
  rintro A₁ ⟨hA₁, hφ₁⟩ A₂ ⟨hA₂, hφ₂⟩ hne hadj
  rw [SimpleGraph.graphPower_grassmannGraph_adj_iff] at hadj
  let A₁' : Submodule F V := A₁.1.map U.subtype
  let A₂' : Submodule F V := A₂.1.map U.subtype
  have hmem₁ : A₁' ∈ Submodule.map U.subtype '' 𝒜₀ := ⟨A₁.1, hA₁, rfl⟩
  have hmem₂ : A₂' ∈ Submodule.map U.subtype '' 𝒜₀ := ⟨A₂.1, hA₂, rfl⟩
  have hA₁_le : A₁' ≤ U := Submodule.map_subtype_le U A₁.1
  have hA₂_le : A₂' ≤ U := Submodule.map_subtype_le U A₂.1
  have hφ₁_spec := hφ A₁' hmem₁
  have hφ₂_spec := hφ A₂' hmem₂
  have hneU : A₁.1 ≠ A₂.1 := fun h ↦ hne (Subtype.ext h)
  have hne' : A₁' ≠ A₂' := fun h ↦
    hneU (Submodule.map_injective_of_injective U.injective_subtype h)
  have hneS : A₁' ⊔ φ A₁' ≠ A₂' ⊔ φ A₂' := fun heq ↦ hne' <| by
    calc A₁' = (A₁' ⊔ φ A₁') ⊓ U := (sup_inf_left_eq_of_isCompl hUV hA₁_le hφ₁_spec.1).symm
      _ = (A₂' ⊔ φ A₂') ⊓ U := by rw [heq]
      _ = A₂' := sup_inf_left_eq_of_isCompl hUV hA₂_le hφ₂_spec.1
  have hle_t := (isLTIntersectingSet_iff.mp hS).2 _ (mem_directSumCode_iff.mpr ⟨A₁', hmem₁, rfl⟩)
    _ (mem_directSumCode_iff.mpr ⟨A₂', hmem₂, rfl⟩) hneS
  rw [finrank_sup_inf_sup_eq_of_isCompl hUV hA₁_le hA₂_le hφ₁_spec.1 hφ₂_spec.1] at hle_t
  have hφ_eq : φ A₁' = φ A₂' := hφ₁.trans hφ₂.symm
  have hinf_B : Module.finrank F ↥(φ A₁' ⊓ φ A₂') = k - ℓ := by
    rw [← hφ_eq, inf_idem, hφ₁_spec.2]
  have hinf_A : Module.finrank F ↥(A₁' ⊓ A₂') = Module.finrank F ↥(A₁.1 ⊓ A₂.1) := by
    rw [← Submodule.map_inf U.subtype U.injective_subtype,
      (Submodule.equivMapOfInjective U.subtype U.injective_subtype (A₁.1 ⊓ A₂.1)).symm.finrank_eq]
  have hlt_inf : Module.finrank F ↥(A₁.1 ⊓ A₂.1) < ℓ := by
    refine lt_of_le_of_ne ((Submodule.finrank_mono inf_le_left).trans_eq A₁.2) fun heq ↦ hneU ?_
    exact (Submodule.eq_of_le_of_finrank_eq inf_le_left (heq.trans A₁.2.symm)).symm.trans
      (Submodule.eq_of_le_of_finrank_eq inf_le_right (heq.trans A₂.2.symm))
  omega

/-- **Complete-power injectivity remark**: when `(SimpleGraph.grassmannGraph F U ℓ).graphPower
(k - t - 1) = ⊤`, every independent set has cardinality at most `1`, so `φ` must be injective on
`Submodule.map U.subtype '' 𝒜₀`. -/
theorem injOn_of_graphPower_eq_top_of_isLTIntersectingSet_directSumCode
    {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {k ℓ t : ℕ} {U V' : Submodule F V} (hUV : IsCompl U V')
    {𝒜₀ : Set (Submodule F U)} (h𝒜 : IsConstantDimCode ℓ 𝒜₀)
    {φ : Submodule F V → Submodule F V}
    (hφ : ∀ A ∈ Submodule.map U.subtype '' 𝒜₀, φ A ≤ V' ∧ Module.finrank F (φ A) = k - ℓ)
    (hS : IsLTIntersectingSet k U ℓ t (directSumCode (Submodule.map U.subtype '' 𝒜₀) φ))
    (htop : (SimpleGraph.grassmannGraph F U ℓ).graphPower (k - t - 1) = ⊤) :
    Set.InjOn φ (Submodule.map U.subtype '' 𝒜₀) := by
  rintro _ ⟨A₁, h₁, rfl⟩ _ ⟨A₂, h₂, rfl⟩ heq
  let v₁ : {W : Submodule F U // Module.finrank F W = ℓ} := ⟨A₁, h𝒜 A₁ h₁⟩
  let v₂ : {W : Submodule F U // Module.finrank F W = ℓ} := ⟨A₂, h𝒜 A₂ h₂⟩
  have hindep := isIndepSet_grassmannGraph_graphPower_preimage_directSumCode
    hUV hφ hS (φ (A₁.map U.subtype))
  rw [SimpleGraph.isIndepSet_iff] at hindep
  have hveq : v₁ = v₂ := by
    by_contra hne
    have hadj : (SimpleGraph.grassmannGraph F U ℓ).graphPower (k - t - 1) |>.Adj v₁ v₂ := by
      rw [htop]
      exact hne
    exact hindep ⟨h₁, rfl⟩ ⟨h₂, heq.symm⟩ hne hadj
  exact congrArg (fun v : {W : Submodule F U // Module.finrank F W = ℓ} ↦ v.1.map U.subtype) hveq

/-- **Chromatic necessary condition**: grouping vertices of
`((SimpleGraph.grassmannGraph F U ℓ).graphPower (k - t - 1)).induce {A | A.1 ∈ 𝒜₀}` by their
image under `φ` gives a proper coloring with at most `qBinom (Nat.card F) (n - u) (k - ℓ)`
colors. -/
theorem chromaticNumber_induce_graphPower_le_qBinom_of_directSumCode
    {F V : Type*} [DivisionRing F] [Finite F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {n k u ℓ t : ℕ} (hn : Module.finrank F V = n)
    {U V' : Submodule F V} (hU : Module.finrank F U = u) (hUV : IsCompl U V')
    {𝒜₀ : Set (Submodule F U)} {φ : Submodule F V → Submodule F V}
    (hφ : ∀ A ∈ Submodule.map U.subtype '' 𝒜₀, φ A ≤ V' ∧ Module.finrank F (φ A) = k - ℓ)
    (hS : IsLTIntersectingSet k U ℓ t (directSumCode (Submodule.map U.subtype '' 𝒜₀) φ)) :
    (((SimpleGraph.grassmannGraph F U ℓ).graphPower (k - t - 1)).induce
      {A : {W : Submodule F U // Module.finrank F W = ℓ} | A.1 ∈ 𝒜₀}).chromaticNumber ≤
        (qBinom (Nat.card F) (n - u) (k - ℓ) : ℕ) := by
  classical
  have _ : Finite (Submodule F V) := finite_submodule_aux
  let 𝒞 := {B : Submodule F V // B ≤ V' ∧ Module.finrank F B = k - ℓ}
  let _ : Fintype 𝒞 := Fintype.ofFinite 𝒞
  let G := ((SimpleGraph.grassmannGraph F U ℓ).graphPower (k - t - 1)).induce
    {A : {W : Submodule F U // Module.finrank F W = ℓ} | A.1 ∈ 𝒜₀}
  let col : G.Coloring 𝒞 := SimpleGraph.Coloring.mk
    (fun A ↦ ⟨φ (A.1.1.map U.subtype), hφ _ ⟨A.1.1, A.2, rfl⟩⟩)
    (fun {A₁ A₂} hadj heq ↦ by
      have hindep := isIndepSet_grassmannGraph_graphPower_preimage_directSumCode
        hUV hφ hS (φ (A₁.1.1.map U.subtype))
      rw [SimpleGraph.isIndepSet_iff] at hindep
      have hφ_eq : φ (A₂.1.1.map U.subtype) = φ (A₁.1.1.map U.subtype) :=
        (congrArg Subtype.val heq).symm
      have hne : A₁.1 ≠ A₂.1 := fun h ↦ hadj.ne (Subtype.ext h)
      exact hindep ⟨A₁.2, rfl⟩ ⟨A₂.2, hφ_eq⟩ hne hadj)
  have hcard : Fintype.card 𝒞 = qBinom (Nat.card F) (n - u) (k - ℓ) := by
    rw [← Nat.card_eq_fintype_card, Submodule.natCard_le_and_finrank_eq V' (k - ℓ),
      finrank_compl_eq_sub hn hU hUV]
  exact hcard ▸ col.colorable.chromaticNumber_le

/-- **Full-graph chromatic necessary condition at `t = ℓ - 1`**: when `1 ≤ ℓ` and
`𝒜 = {W ≤ U | finrank F W = ℓ}`, any direct-sum $(\ell, \ell - 1)$-intersecting set yields
`((SimpleGraph.grassmannGraph F U ℓ).graphPower (k - ℓ)).chromaticNumber ≤
qBinom (Nat.card F) (n - u) (k - ℓ)`. -/
theorem chromaticNumber_graphPower_le_qBinom_of_directSumCode
    {F V : Type*} [DivisionRing F] [Finite F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {n k u ℓ : ℕ} (hn : Module.finrank F V = n)
    {U V' : Submodule F V} (hU : Module.finrank F U = u) (hUV : IsCompl U V') (hℓ1 : 1 ≤ ℓ)
    {φ : Submodule F V → Submodule F V}
    (hφ : ∀ A ∈ {W : Submodule F V | W ≤ U ∧ Module.finrank F W = ℓ},
      φ A ≤ V' ∧ Module.finrank F (φ A) = k - ℓ)
    (hS : IsLTIntersectingSet k U ℓ (ℓ - 1)
      (directSumCode {W : Submodule F V | W ≤ U ∧ Module.finrank F W = ℓ} φ)) :
    ((SimpleGraph.grassmannGraph F U ℓ).graphPower (k - ℓ)).chromaticNumber ≤
      (qBinom (Nat.card F) (n - u) (k - ℓ) : ℕ) := by
  let 𝒜₀ : Set (Submodule F U) := {W : Submodule F U | Module.finrank F W = ℓ}
  rw [← map_subtype_image_finrank_eq U ℓ] at hφ hS
  have hle := chromaticNumber_induce_graphPower_le_qBinom_of_directSumCode
    (t := ℓ - 1) hn hU hUV hφ hS
  rw [show k - (ℓ - 1) - 1 = k - ℓ by omega] at hle
  let G := (SimpleGraph.grassmannGraph F U ℓ).graphPower (k - ℓ)
  let S : Set {W : Submodule F U // Module.finrank F W = ℓ} := {A | A.1 ∈ 𝒜₀}
  let iso : G.induce S ≃g G :=
    { toFun := fun A ↦ A.1
      invFun := fun A ↦ ⟨A, by simp [S, 𝒜₀]⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  rwa [SimpleGraph.chromaticNumber_congr iso] at hle

/-- **Complete-range chromatic reduction**: when
`min ℓ (u - ℓ) ≤ k - t - 1` and `𝒜₀` is an optimal constant-dimension `ℓ` code in `U` of minimum
distance `2 * (ℓ - t)`, a direct-sum $(\ell, t)$-intersecting set forces
`maxCodeCard F (Fin u → F) ℓ (2 * (ℓ - t)) ≤ qBinom (Nat.card F) (n - u) (k - ℓ)` and
`Set.InjOn φ (Submodule.map U.subtype '' 𝒜₀)`. -/
theorem maxCodeCard_le_qBinom_of_le_of_isLTIntersectingSet_directSumCode
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {n k u ℓ t : ℕ} (hn : Module.finrank F V = n) {U V' : Submodule F V}
    (hU : Module.finrank F U = u) (hUV : IsCompl U V') (hle : min ℓ (u - ℓ) ≤ k - t - 1)
    {𝒜₀ : Set (Submodule F U)} (h𝒜_dim : IsConstantDimCode ℓ 𝒜₀)
    (h𝒜_card : 𝒜₀.ncard = maxCodeCard F U ℓ (2 * (ℓ - t)))
    {φ : Submodule F V → Submodule F V}
    (hφ : ∀ A ∈ Submodule.map U.subtype '' 𝒜₀, φ A ≤ V' ∧ Module.finrank F (φ A) = k - ℓ)
    (hS : IsLTIntersectingSet k U ℓ t (directSumCode (Submodule.map U.subtype '' 𝒜₀) φ)) :
    maxCodeCard F (Fin u → F) ℓ (2 * (ℓ - t)) ≤ qBinom (Nat.card F) (n - u) (k - ℓ) ∧
      Set.InjOn φ (Submodule.map U.subtype '' 𝒜₀) := by
  have hle_U : min ℓ (Module.finrank F U - ℓ) ≤ k - t - 1 := hU.symm ▸ hle
  have htop : (SimpleGraph.grassmannGraph F U ℓ).graphPower (k - t - 1) = ⊤ :=
    SimpleGraph.graphPower_grassmannGraph_eq_top_of_le hle_U
  have hinj := injOn_of_graphPower_eq_top_of_isLTIntersectingSet_directSumCode
    hUV h𝒜_dim hφ hS htop
  have hχ_eq := chromaticNumber_induce_grassmannGraph_graphPower_eq_maxCodeCard_of_le
    (F := F) (U := U) (k := k) (ℓ := ℓ) (t := t) hle_U h𝒜_dim h𝒜_card
  have hχ_le := chromaticNumber_induce_graphPower_le_qBinom_of_directSumCode hn hU hUV hφ hS
  rw [hχ_eq, Nat.cast_le] at hχ_le
  have hmax : maxCodeCard F (Fin u → F) ℓ (2 * (ℓ - t)) = maxCodeCard F U ℓ (2 * (ℓ - t)) :=
    maxCodeCard_eq_of_card_eq_of_finrank_eq rfl (by rw [hU, Module.finrank_fin_fun]) _ _
  exact ⟨hmax ▸ hχ_le, hinj⟩

end IndepAndChromaticNecessary

/-! ### 4. Asymptotic Necessary Conditions at `t = ℓ - 1` -/

section AsymptoticNecessary

private lemma qBinomConst_lt_of_three_le {q : ℕ} (hq : 3 ≤ q) :
    qBinomConst (q : ℝ) < (q : ℝ) := by
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hdiv : (q : ℝ) / ((q : ℝ) - 1) ^ 2 ≤ 1 := by
    rw [div_le_one (by nlinarith)]
    nlinarith
  calc qBinomConst (q : ℝ)
      ≤ Real.exp ((q : ℝ) / ((q : ℝ) - 1) ^ 2) := qBinomConst_le_exp hq1
    _ ≤ Real.exp 1 := Real.exp_le_exp.mpr hdiv
    _ < 2.7182818286 := Real.exp_one_lt_d9
    _ < 3 := by norm_num
    _ ≤ (q : ℝ) := hq3

/-- **Finite-field parameter bounds at `t = ℓ - 1`**: for every finite field
`F` of cardinality `3 ≤ Nat.card F` (where `qBinomConst q < q`), in the non-complete range
`k - ℓ < min ℓ (u - ℓ)` (`1 ≤ ℓ`, `ℓ + 1 ≤ k`), existence of an $(\ell, \ell - 1)$-intersecting
direct-sum code on all $\ell$-subspaces of `U` implies `u ≤ n - k` when `u ≤ 2 * ℓ` and
`2 * u ≤ 2 * ℓ + n - k` (hence `(u : ℝ) ≤ (2 * (ℓ : ℝ) + n - k) / 2`) when `2 * ℓ < u`. -/
theorem parameter_bounds_of_isLTIntersectingSet_directSumCode_of_three_le_card
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {n k u ℓ : ℕ} (hq : 3 ≤ Nat.card F) (hn : Module.finrank F V = n)
    {U V' : Submodule F V} (hU : Module.finrank F U = u) (hUV : IsCompl U V')
    (hℓ1 : 1 ≤ ℓ) (hℓk : ℓ + 1 ≤ k) (hnc : k - ℓ < min ℓ (u - ℓ))
    {φ : Submodule F V → Submodule F V}
    (hφ : ∀ A ∈ {W : Submodule F V | W ≤ U ∧ Module.finrank F W = ℓ},
      φ A ≤ V' ∧ Module.finrank F (φ A) = k - ℓ)
    (hS : IsLTIntersectingSet k U ℓ (ℓ - 1)
      (directSumCode {W : Submodule F V | W ≤ U ∧ Module.finrank F W = ℓ} φ)) :
    (u ≤ 2 * ℓ → u ≤ n - k) ∧
      (2 * ℓ < u → 2 * u ≤ 2 * ℓ + n - k ∧ (u : ℝ) ≤ (2 * (ℓ : ℝ) + n - k) / 2) := by
  let q := Nat.card F
  have hq2 : 2 ≤ q := by omega
  have hq1_real : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hq_nn : (0 : ℝ) ≤ (q : ℝ) := by positivity
  have hχ_ub := chromaticNumber_graphPower_le_qBinom_of_directSumCode hn hU hUV hℓ1 hφ hS
  have hχ_lb := SimpleGraph.le_chromaticNumber_grassmannGraph_graphPower (F := F) (V := U)
    (k := ℓ) (s := k - ℓ) (hU ▸ hnc)
  have hqbin_le : qBinom q (max ℓ (u - ℓ) + (k - ℓ)) (k - ℓ) ≤ qBinom q (n - u) (k - ℓ) := by
    have h := hχ_lb.trans hχ_ub
    rw [hU] at h
    exact Nat.cast_le.mp h
  have hkℓ_le_nu : k - ℓ ≤ n - u := by
    by_contra! hlt
    rw [qBinom_eq_zero_of_lt q hlt] at hqbin_le
    have hpos : 0 < qBinom q (max ℓ (u - ℓ) + (k - ℓ)) (k - ℓ) :=
      Nat.qBinom_pos q (Nat.le_add_left _ _)
    omega
  have hpow_lb := natCast_pow_mul_sub_le_qBinom hq2
    (n := max ℓ (u - ℓ) + (k - ℓ)) (r := k - ℓ) (Nat.le_add_left _ _)
  rw [Nat.add_sub_cancel] at hpow_lb
  have hpow_lb' : (q : ℝ) ^ ((k - ℓ) * max (u - ℓ) ℓ) ≤
      ((qBinom q (max ℓ (u - ℓ) + (k - ℓ)) (k - ℓ) : ℕ) : ℝ) := by
    simpa only [max_comm (u - ℓ) ℓ] using hpow_lb
  have hpow_ub := natCast_qBinom_le_qBinomConst_mul_pow hq2 hkℓ_le_nu
  have hreal_lt : (q : ℝ) ^ ((k - ℓ) * max (u - ℓ) ℓ) <
      (q : ℝ) ^ ((k - ℓ) * (n - u - (k - ℓ)) + 1) := by
    calc (q : ℝ) ^ ((k - ℓ) * max (u - ℓ) ℓ)
        ≤ ((qBinom q (max ℓ (u - ℓ) + (k - ℓ)) (k - ℓ) : ℕ) : ℝ) := hpow_lb'
      _ ≤ ((qBinom q (n - u) (k - ℓ) : ℕ) : ℝ) := Nat.cast_le.mpr hqbin_le
      _ ≤ qBinomConst (q : ℝ) * (q : ℝ) ^ ((k - ℓ) * (n - u - (k - ℓ))) := hpow_ub
      _ < (q : ℝ) * (q : ℝ) ^ ((k - ℓ) * (n - u - (k - ℓ))) :=
          mul_lt_mul_of_pos_right (qBinomConst_lt_of_three_le hq) (pow_pos (by positivity) _)
      _ = (q : ℝ) ^ ((k - ℓ) * (n - u - (k - ℓ)) + 1) := by rw [pow_succ']
  have hexp_lt : (k - ℓ) * max (u - ℓ) ℓ < (k - ℓ) * (n - u - (k - ℓ)) + 1 :=
    (pow_lt_pow_iff_right₀ hq1_real).mp hreal_lt
  have hkm_pos : 0 < k - ℓ := by omega
  have hmax_le : max (u - ℓ) ℓ ≤ n - u - (k - ℓ) :=
    Nat.le_of_mul_le_mul_left (Nat.lt_succ_iff.mp hexp_lt) hkm_pos
  have hun : u ≤ n := hn ▸ hU ▸ Submodule.finrank_le U
  have hℓu : ℓ < u := by
    have : 1 < u - ℓ := lt_of_le_of_lt (by omega : 1 ≤ k - ℓ)
      (lt_of_lt_of_le hnc (min_le_right _ _))
    omega
  have hkn : k ≤ n := by omega
  refine ⟨fun hu2ℓ ↦ ?_, fun h2ℓu ↦ ?_⟩
  · rw [max_eq_right (by omega)] at hmax_le
    omega
  · rw [max_eq_left (by omega)] at hmax_le
    have hnat : 2 * u ≤ 2 * ℓ + n - k := by omega
    exact ⟨hnat, real_le_two_mul_add_sub_div_two (by omega) hnat⟩

/-- **Asymptotic necessary conditions at `t = ℓ - 1`**: for fixed `n, k, u, ℓ`
with `1 ≤ ℓ`, `ℓ + 1 ≤ k`, and `k - ℓ < min ℓ (u - ℓ)`, there exists `Q ≥ 3` (namely `Q = 3`) such
that whenever `Q ≤ Nat.card F` and `directSumCode {W ≤ U | finrank F W = ℓ} φ` is an
$(\ell, \ell - 1)$-intersecting set, `u ≤ n - k` if `u ≤ 2 * ℓ` and
`(u : ℝ) ≤ (2 * (ℓ : ℝ) + n - k) / 2` if `2 * ℓ < u`. -/
theorem exists_threshold_parameter_bounds_of_isLTIntersectingSet_directSumCode
    {n k u ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓk : ℓ + 1 ≤ k) (hnc : k - ℓ < min ℓ (u - ℓ)) :
    ∃ Q : ℕ, 3 ≤ Q ∧ ∀ (F V : Type*) [Field F] [Finite F] [AddCommGroup V] [Module F V]
      [FiniteDimensional F V] (U V' : Submodule F V) (φ : Submodule F V → Submodule F V),
      Q ≤ Nat.card F → Module.finrank F V = n → Module.finrank F U = u → IsCompl U V' →
      (∀ A ∈ {W : Submodule F V | W ≤ U ∧ Module.finrank F W = ℓ},
        φ A ≤ V' ∧ Module.finrank F (φ A) = k - ℓ) →
      IsLTIntersectingSet k U ℓ (ℓ - 1)
        (directSumCode {W : Submodule F V | W ≤ U ∧ Module.finrank F W = ℓ} φ) →
      (u ≤ 2 * ℓ → u ≤ n - k) ∧ (2 * ℓ < u → (u : ℝ) ≤ (2 * (ℓ : ℝ) + n - k) / 2) :=
  ⟨3, le_rfl, fun _ _ _ _ _ _ _ _ _ _ hQ hn hU hUV hφ hS ↦
    let h := parameter_bounds_of_isLTIntersectingSet_directSumCode_of_three_le_card
      hQ hn hU hUV hℓ1 hℓk hnc hφ hS
    ⟨h.1, fun hgt ↦ (h.2 hgt).2⟩⟩

end AsymptoticNecessary

/-! ### 5. Clique-Spread Correspondence -/

section CliqueSpreadCorrespondence

/-- **Clique-spread correspondence**: if `U` and `V'` are complementary
subspaces of `V`, `ℓ + 1 ≤ k`, `t + 1 ≤ ℓ`, `𝒜₀` is a constant-dimension `ℓ` code in `U`, and
`directSumCode (Submodule.map U.subtype '' 𝒜₀) φ` is an $(\ell, t)$-intersecting set, then there
exists a partial `(k - ℓ)`-spread `P` in `V'` whose cardinality equals the clique number of the
induced subgraph `((SimpleGraph.grassmannGraph F U ℓ).graphPower (ℓ - t)).induce {A | A.1 ∈ 𝒜₀}`.
-/
theorem exists_isPartialSpread_ncard_eq_cliqueNum_of_isLTIntersectingSet_directSumCode
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {k ℓ t : ℕ} {U V' : Submodule F V} (hUV : IsCompl U V') (hℓk : ℓ + 1 ≤ k)
    (htl : t + 1 ≤ ℓ) {𝒜₀ : Set (Submodule F U)} (h𝒜 : IsConstantDimCode ℓ 𝒜₀)
    {φ : Submodule F V → Submodule F V}
    (hφ : ∀ A ∈ Submodule.map U.subtype '' 𝒜₀, φ A ≤ V' ∧ Module.finrank F (φ A) = k - ℓ)
    (hS : IsLTIntersectingSet k U ℓ t (directSumCode (Submodule.map U.subtype '' 𝒜₀) φ)) :
    ∃ P : Set (Submodule F V'),
      Projectivization.IsPartialSpread (k - ℓ) P ∧
        (((SimpleGraph.grassmannGraph F U ℓ).graphPower (ℓ - t)).induce
          {A : {W : Submodule F U // Module.finrank F W = ℓ} | A.1 ∈ 𝒜₀}).cliqueNum =
            P.ncard := by
  classical
  have _ : Finite (Submodule F U) := finite_submodule_aux
  have _ : Finite {W : Submodule F U // Module.finrank F W = ℓ} := Subtype.finite
  let S : Set {W : Submodule F U // Module.finrank F W = ℓ} := {A | A.1 ∈ 𝒜₀}
  let G := ((SimpleGraph.grassmannGraph F U ℓ).graphPower (ℓ - t)).induce S
  obtain ⟨K, hK⟩ := G.exists_isNClique_cliqueNum
  have h𝒜_V := liftU_spec_of_isConstantDimCode h𝒜
  have hinter := (isLTIntersectingSet_directSumCode_iff hUV h𝒜_V hφ (by omega : ℓ ≤ k)).mp hS
  have htl' : t ≤ ℓ := Nat.le_of_succ_le htl
  let mapV' : S → Submodule F V' := fun A ↦ (φ (A.1.1.map U.subtype)).comap V'.subtype
  have hdim_mapV' : ∀ A ∈ K, Module.finrank F (mapV' A) = k - ℓ := fun A _ ↦ by
    have hmem : A.1.1.map U.subtype ∈ Submodule.map U.subtype '' 𝒜₀ := ⟨A.1.1, A.2, rfl⟩
    have hφA := hφ _ hmem
    dsimp only [mapV']
    rw [(Submodule.comapSubtypeEquivOfLe hφA.1).finrank_eq, hφA.2]
  have hdisj_pair : ∀ A₁ ∈ K, ∀ A₂ ∈ K, A₁ ≠ A₂ → Disjoint (mapV' A₁) (mapV' A₂) := by
    intro A₁ h₁ A₂ h₂ hne
    have hadj : ((SimpleGraph.grassmannGraph F U ℓ).graphPower (ℓ - t)).Adj A₁.1 A₂.1 :=
      hK.1 h₁ h₂ hne
    rw [SimpleGraph.graphPower_grassmannGraph_adj_iff] at hadj
    have ht_le : t ≤ Module.finrank F ↥(A₁.1.1 ⊓ A₂.1.1) := by
      calc t = ℓ - (ℓ - t) := (Nat.sub_sub_self htl').symm
        _ ≤ Module.finrank F ↥(A₁.1.1 ⊓ A₂.1.1) := Nat.sub_le_of_le_add hadj.2
    have hmem₁ : A₁.1.1.map U.subtype ∈ Submodule.map U.subtype '' 𝒜₀ := ⟨A₁.1.1, A₁.2, rfl⟩
    have hmem₂ : A₂.1.1.map U.subtype ∈ Submodule.map U.subtype '' 𝒜₀ := ⟨A₂.1.1, A₂.2, rfl⟩
    have hne_V : A₁.1.1.map U.subtype ≠ A₂.1.1.map U.subtype := fun heq ↦
      hne (Subtype.ext (Subtype.ext
        (Submodule.map_injective_of_injective U.injective_subtype heq)))
    have hle_t := hinter _ hmem₁ _ hmem₂ hne_V
    have hinf_eq : Module.finrank F ↥(A₁.1.1.map U.subtype ⊓ A₂.1.1.map U.subtype) =
        Module.finrank F ↥(A₁.1.1 ⊓ A₂.1.1) := by
      rw [← Submodule.map_inf U.subtype U.injective_subtype,
        (Submodule.equivMapOfInjective U.subtype U.injective_subtype
          (A₁.1.1 ⊓ A₂.1.1)).symm.finrank_eq]
    rw [hinf_eq] at hle_t
    have hinf_bot : φ (A₁.1.1.map U.subtype) ⊓ φ (A₂.1.1.map U.subtype) = ⊥ :=
      Submodule.finrank_eq_zero.mp (by omega)
    rw [Submodule.disjoint_def]
    intro x hx₁ hx₂
    have hx_inf : (x : V) ∈ φ (A₁.1.1.map U.subtype) ⊓ φ (A₂.1.1.map U.subtype) := ⟨hx₁, hx₂⟩
    rw [hinf_bot, Submodule.mem_bot] at hx_inf
    exact Subtype.ext hx_inf
  have hinj : Set.InjOn mapV' (K : Set S) := by
    intro A₁ h₁ A₂ h₂ heq
    by_contra hne
    have hdisj := hdisj_pair A₁ h₁ A₂ h₂ hne
    rw [heq, disjoint_self] at hdisj
    have hdim0 : Module.finrank F (mapV' A₂) = 0 := by rw [hdisj, finrank_bot]
    have hdim_pos := hdim_mapV' A₂ h₂
    omega
  refine ⟨mapV' '' (K : Set S), ⟨?_, ?_⟩, ?_⟩
  · rintro _ ⟨A, hA, rfl⟩
    exact hdim_mapV' A hA
  · rintro _ ⟨A₁, h₁, rfl⟩ _ ⟨A₂, h₂, rfl⟩ hne
    exact hdisj_pair A₁ h₁ A₂ h₂ fun heq ↦ hne (congrArg mapV' heq)
  · rw [hinj.ncard_image, Set.ncard_coe_finset, hK.2]

/-- **Full-graph clique-spread correspondence at `t = ℓ - 1`**: when
`1 ≤ ℓ`, `ℓ + 1 ≤ k`, and `directSumCode {W ≤ U | finrank F W = ℓ} φ` is an
$(\ell, \ell - 1)$-intersecting set, there exists a partial `(k - ℓ)`-spread `P` in `V'` with
`(SimpleGraph.grassmannGraph F U ℓ).cliqueNum = P.ncard`. -/
theorem exists_isPartialSpread_ncard_eq_cliqueNum_grassmannGraph
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {k ℓ : ℕ} {U V' : Submodule F V} (hUV : IsCompl U V') (hℓ1 : 1 ≤ ℓ) (hℓk : ℓ + 1 ≤ k)
    {φ : Submodule F V → Submodule F V}
    (hφ : ∀ A ∈ {W : Submodule F V | W ≤ U ∧ Module.finrank F W = ℓ},
      φ A ≤ V' ∧ Module.finrank F (φ A) = k - ℓ)
    (hS : IsLTIntersectingSet k U ℓ (ℓ - 1)
      (directSumCode {W : Submodule F V | W ≤ U ∧ Module.finrank F W = ℓ} φ)) :
    ∃ P : Set (Submodule F V'),
      Projectivization.IsPartialSpread (k - ℓ) P ∧
        (SimpleGraph.grassmannGraph F U ℓ).cliqueNum = P.ncard := by
  classical
  have _ : Finite (Submodule F U) := finite_submodule_aux
  have _ : Finite {W : Submodule F U // Module.finrank F W = ℓ} := Subtype.finite
  let 𝒜₀ : Set (Submodule F U) := {W : Submodule F U | Module.finrank F W = ℓ}
  have himg : Submodule.map U.subtype '' 𝒜₀ =
      {W : Submodule F V | W ≤ U ∧ Module.finrank F W = ℓ} := by
    ext W
    simp only [Set.mem_image, Set.mem_ofPred_eq, 𝒜₀]
    constructor
    · rintro ⟨A₀, hA₀, rfl⟩
      refine ⟨Submodule.map_subtype_le U A₀, ?_⟩
      rw [(Submodule.equivMapOfInjective U.subtype U.injective_subtype A₀).symm.finrank_eq]
      exact hA₀
    · rintro ⟨hWU, hWdim⟩
      refine ⟨W.comap U.subtype, ?_, ?_⟩
      · rwa [(Submodule.comapSubtypeEquivOfLe hWU).finrank_eq]
      · rw [Submodule.map_comap_subtype, inf_eq_right.mpr hWU]
  rw [← himg] at hφ hS
  obtain ⟨P, hP, hcard⟩ :=
    exists_isPartialSpread_ncard_eq_cliqueNum_of_isLTIntersectingSet_directSumCode
      (t := ℓ - 1) hUV hℓk (by omega) (fun _ h ↦ h) hφ hS
  have hsub1 : ℓ - (ℓ - 1) = 1 := by omega
  let G := SimpleGraph.grassmannGraph F U ℓ
  let S : Set {W : Submodule F U // Module.finrank F W = ℓ} := {A | A.1 ∈ 𝒜₀}
  have hclique_eq : (G.induce S).cliqueNum = G.cliqueNum := by
    refine le_antisymm ?_ ?_
    · obtain ⟨T, hT⟩ := (G.induce S).exists_isNClique_cliqueNum
      let T' : Finset {W : Submodule F U // Module.finrank F W = ℓ} := T.image Subtype.val
      have hinj : Set.InjOn (Subtype.val : S → {W : Submodule F U // Module.finrank F W = ℓ})
          (T : Set S) := fun _ _ _ _ ↦ Subtype.ext
      have hT'_card : T'.card = (G.induce S).cliqueNum := by
        rw [Finset.card_image_of_injOn hinj, hT.2]
      have hT'_clique : G.IsClique (T' : Set {W : Submodule F U // Module.finrank F W = ℓ}) := by
        rintro _ hx₁ _ hx₂ hne
        simp only [T', Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx₁ hx₂
        obtain ⟨a₁, ha₁, rfl⟩ := hx₁
        obtain ⟨a₂, ha₂, rfl⟩ := hx₂
        exact hT.1 ha₁ ha₂ fun h ↦ hne (congrArg Subtype.val h)
      exact hT'_card ▸ hT'_clique.card_le_cliqueNum
    · obtain ⟨T, hT⟩ := G.exists_isNClique_cliqueNum
      let f : {W : Submodule F U // Module.finrank F W = ℓ} → S := fun A ↦ ⟨A, A.2⟩
      let T' : Finset S := T.image f
      have hinj : Set.InjOn f (T : Set {W : Submodule F U // Module.finrank F W = ℓ}) :=
        fun _ _ _ _ h ↦ congrArg Subtype.val h
      have hT'_card : T'.card = G.cliqueNum := by
        rw [Finset.card_image_of_injOn hinj, hT.2]
      have hT'_clique : (G.induce S).IsClique (T' : Set S) := by
        rintro _ hx₁ _ hx₂ hne
        simp only [T', Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx₁ hx₂
        obtain ⟨a₁, ha₁, rfl⟩ := hx₁
        obtain ⟨a₂, ha₂, rfl⟩ := hx₂
        exact hT.1 ha₁ ha₂ fun h ↦ hne (congrArg f h)
      exact hT'_card ▸ hT'_clique.card_le_cliqueNum
  rw [hsub1, SimpleGraph.graphPower_one, hclique_eq] at hcard
  exact ⟨P, hP, hcard⟩

end CliqueSpreadCorrespondence

/-! ### 6. Clique Upper Condition, Counterexample, and Repair -/

section CliqueUpperCondition

private lemma le_sub_of_qBinom_one_mul_sub_one_le {q d m r : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m)
    (hle : qBinom q (d + 1) 1 * (q ^ m - 1) ≤ q ^ r - 1) : d + m ≤ r := by
  by_contra! hlt
  have hr : r ≤ d + m - 1 := by omega
  have hpow_le_qbin : q ^ d ≤ qBinom q (d + 1) 1 := by
    rw [qBinom_one_right]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_self d))
  have h1m : 1 ≤ q ^ m := Nat.one_le_pow m q (by omega)
  have h1r : 1 ≤ q ^ r := Nat.one_le_pow r q (by omega)
  have h1dm1 : 1 ≤ q ^ (d + m - 1) := Nat.one_le_pow (d + m - 1) q (by omega)
  have hmul_le : q ^ (d + m) - q ^ d ≤ q ^ (d + m - 1) - 1 := by
    calc q ^ (d + m) - q ^ d
        = q ^ d * (q ^ m - 1) := by rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add]
      _ ≤ qBinom q (d + 1) 1 * (q ^ m - 1) := Nat.mul_le_mul_right _ hpow_le_qbin
      _ ≤ q ^ r - 1 := hle
      _ ≤ q ^ (d + m - 1) - 1 := Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) hr) 1
  have hdm_eq : q ^ (d + m) = q * q ^ (d + m - 1) := by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega)]
  have hd_le_dm1 : q ^ d ≤ q ^ (d + m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2_le : 2 * q ^ (d + m - 1) ≤ q * q ^ (d + m - 1) := Nat.mul_le_mul_right _ hq
  omega

/-- **Unconditional sunflower clique bound**: for every finite field `F` (`2 ≤ Nat.card F`),
whenever `1 ≤ ℓ`, `ℓ + 1 ≤ k`, `ℓ ≤ u`, and `directSumCode {W ≤ U | finrank F W = ℓ} φ` is an
$(\ell, \ell - 1)$-intersecting set, sunflower cliques in `grassmannGraph F U ℓ` force
`2 * u ≤ 2 * ℓ + n - k` and `k - ℓ ≤ n - u` (hence `(u : ℝ) ≤ (2 * (ℓ : ℝ) + n - k) / 2`). -/
theorem two_mul_le_two_mul_add_sub_of_isLTIntersectingSet_directSumCode
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {n k u ℓ : ℕ} (hn : Module.finrank F V = n) {U V' : Submodule F V}
    (hU : Module.finrank F U = u) (hUV : IsCompl U V') (hℓ1 : 1 ≤ ℓ) (hℓk : ℓ + 1 ≤ k)
    (hℓu : ℓ ≤ u) {φ : Submodule F V → Submodule F V}
    (hφ : ∀ A ∈ {W : Submodule F V | W ≤ U ∧ Module.finrank F W = ℓ},
      φ A ≤ V' ∧ Module.finrank F (φ A) = k - ℓ)
    (hS : IsLTIntersectingSet k U ℓ (ℓ - 1)
      (directSumCode {W : Submodule F V | W ≤ U ∧ Module.finrank F W = ℓ} φ)) :
    2 * u ≤ 2 * ℓ + n - k ∧ k - ℓ ≤ n - u ∧ (u : ℝ) ≤ (2 * (ℓ : ℝ) + n - k) / 2 := by
  have _ : Fintype F := Fintype.ofFinite F
  have _ : FiniteDimensional F V' := Module.Finite.of_injective V'.subtype V'.injective_subtype
  obtain ⟨P, hP, hclique⟩ :=
    exists_isPartialSpread_ncard_eq_cliqueNum_grassmannGraph hUV hℓ1 hℓk hφ hS
  have hsun := SimpleGraph.le_cliqueNum_grassmannGraph_sunflower (F := F) (V := U) hℓ1 (hU ▸ hℓu)
  rw [hU, hclique] at hsun
  have hpack := hP.ncard_mul_le
  rw [← Nat.card_eq_fintype_card, finrank_compl_eq_sub hn hU hUV] at hpack
  have hmul_le : qBinom (Nat.card F) (u - ℓ + 1) 1 * (Nat.card F ^ (k - ℓ) - 1) ≤
      Nat.card F ^ (n - u) - 1 :=
    (Nat.mul_le_mul_right _ hsun).trans hpack
  have hadd_le := le_sub_of_qBinom_one_mul_sub_one_le (Finite.one_lt_card (α := F))
    (by omega : 1 ≤ k - ℓ) hmul_le
  have hun : u ≤ n := hn ▸ hU ▸ Submodule.finrank_le U
  have hkn : k ≤ n := by omega
  have h2u : 2 * u ≤ 2 * ℓ + n - k := by omega
  exact ⟨h2u, by omega, real_le_two_mul_add_sub_div_two (by omega) h2u⟩

/-- **Clique upper condition under `ℓ < u`**: when `ℓ < u` (so `U` contains $(\ell + 1)$-subspaces
forming subspace-containment cliques in `grassmannGraph F U ℓ`), every finite field `F`
(`2 ≤ Nat.card F`) satisfies `u ≤ n - k` and `2 * u ≤ 2 * ℓ + n - k` (i.e.,
`(u : ℝ) ≤ min ((n : ℝ) - k) ((2 * (ℓ : ℝ) + n - k) / 2)`). -/
theorem le_sub_and_two_mul_le_of_lt_of_isLTIntersectingSet_directSumCode
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {n k u ℓ : ℕ} (hn : Module.finrank F V = n) {U V' : Submodule F V}
    (hU : Module.finrank F U = u) (hUV : IsCompl U V') (hℓ1 : 1 ≤ ℓ) (hℓk : ℓ + 1 ≤ k)
    (hℓu : ℓ < u) {φ : Submodule F V → Submodule F V}
    (hφ : ∀ A ∈ {W : Submodule F V | W ≤ U ∧ Module.finrank F W = ℓ},
      φ A ≤ V' ∧ Module.finrank F (φ A) = k - ℓ)
    (hS : IsLTIntersectingSet k U ℓ (ℓ - 1)
      (directSumCode {W : Submodule F V | W ≤ U ∧ Module.finrank F W = ℓ} φ)) :
    u ≤ n - k ∧ 2 * u ≤ 2 * ℓ + n - k ∧
      (u : ℝ) ≤ min ((n : ℝ) - k) ((2 * (ℓ : ℝ) + n - k) / 2) := by
  have _ : Fintype F := Fintype.ofFinite F
  have _ : FiniteDimensional F V' := Module.Finite.of_injective V'.subtype V'.injective_subtype
  obtain ⟨h2u, hkm_nu, hreal_u⟩ := two_mul_le_two_mul_add_sub_of_isLTIntersectingSet_directSumCode
    hn hU hUV hℓ1 hℓk hℓu.le hφ hS
  obtain ⟨P, hP, hclique⟩ :=
    exists_isPartialSpread_ncard_eq_cliqueNum_grassmannGraph hUV hℓ1 hℓk hφ hS
  have hsub := SimpleGraph.le_cliqueNum_grassmannGraph_subspace (F := F) (V := U) (hU ▸ hℓu)
  rw [hclique] at hsub
  have hpack := hP.ncard_mul_le
  rw [← Nat.card_eq_fintype_card, finrank_compl_eq_sub hn hU hUV] at hpack
  have hmul_le : qBinom (Nat.card F) (ℓ + 1) 1 * (Nat.card F ^ (k - ℓ) - 1) ≤
      Nat.card F ^ (n - u) - 1 :=
    (Nat.mul_le_mul_right _ hsub).trans hpack
  have hadd_le := le_sub_of_qBinom_one_mul_sub_one_le (Finite.one_lt_card (α := F))
    (by omega : 1 ≤ k - ℓ) hmul_le
  have hun : u ≤ n := hn ▸ hU ▸ Submodule.finrank_le U
  have hkn : k ≤ n := by omega
  have hunk : u ≤ n - k := by omega
  refine ⟨hunk, h2u, le_min ?_ hreal_u⟩
  have hcast : (u : ℝ) ≤ ((n - k : ℕ) : ℝ) := Nat.cast_le.mpr hunk
  push_cast [hkn] at hcast
  exact hcast

private lemma isCompl_fin_four_two_add_two (F : Type*) [Field F] :
    let e : Fin 4 → Fin 4 → F := fun i ↦ Pi.single i 1
    let U : Submodule F (Fin 4 → F) := Submodule.span F {e 0, e 1}
    let V' : Submodule F (Fin 4 → F) := Submodule.span F {e 2, e 3}
    IsCompl U V' := by
  let e : Fin 4 → Fin 4 → F := fun i ↦ Pi.single i 1
  let U : Submodule F (Fin 4 → F) := Submodule.span F {e 0, e 1}
  let V' : Submodule F (Fin 4 → F) := Submodule.span F {e 2, e 3}
  have hmemU : ∀ x ∈ U, x 2 = 0 ∧ x 3 = 0 := fun x hx ↦ by
    induction hx using Submodule.span_induction with
    | mem z hz => rcases hz with rfl | rfl <;> simp [e]
    | zero => simp
    | add _ _ _ _ hu hv => simp [hu, hv]
    | smul c _ _ hu => simp [hu]
  have hmemV' : ∀ x ∈ V', x 0 = 0 ∧ x 1 = 0 := fun x hx ↦ by
    induction hx using Submodule.span_induction with
    | mem z hz => rcases hz with rfl | rfl <;> simp [e]
    | zero => simp
    | add _ _ _ _ hu hv => simp [hu, hv]
    | smul c _ _ hu => simp [hu]
  refine IsCompl.of_eq ?_ ?_
  · rw [eq_bot_iff]
    intro x ⟨hxU, hxV'⟩
    have hU0 := hmemU x hxU
    have hV0 := hmemV' x hxV'
    ext i
    fin_cases i <;> simp [hU0, hV0]
  · rw [eq_top_iff]
    intro x _
    have hx_eq : x = (x 0 • e 0 + x 1 • e 1) + (x 2 • e 2 + x 3 • e 3) := by
      ext i
      fin_cases i <;> simp [e]
    rw [hx_eq]
    refine Submodule.add_mem_sup ?_ ?_
    · exact U.add_mem (U.smul_mem _ (Submodule.subset_span (by simp)))
        (U.smul_mem _ (Submodule.subset_span (by simp)))
    · exact V'.add_mem (V'.smul_mem _ (Submodule.subset_span (by simp)))
        (V'.smul_mem _ (Submodule.subset_span (by simp)))

private lemma finrank_span_pair_of_ne_fin_four {F : Type*} [Field F] {a b : Fin 4 → F}
    (ha : a ≠ 0) (hb : b ∉ Submodule.span F {a}) :
    Module.finrank F (Submodule.span F ({a, b} : Set (Fin 4 → F))) = 2 := by
  have hli : LinearIndependent F ![a, b] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : c 0 • a + c 1 • b = 0 := by simpa [Fin.sum_univ_two] using hc
    have hc1 : c 1 = 0 := by
      by_contra h1
      have hba : b = (-((c 1)⁻¹ * c 0)) • a := by
        have h1' : c 1 • b = -(c 0 • a) := eq_neg_of_add_eq_zero_right hsum
        rw [← one_smul F b, ← inv_mul_cancel₀ h1, mul_smul, h1', smul_neg, smul_smul, neg_smul]
      exact hb (hba ▸ Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton a)))
    have hc0 : c 0 = 0 := by
      have hc0a : c 0 • a = 0 := by simpa [hc1] using hsum
      exact (smul_eq_zero.mp hc0a).resolve_right ha
    intro i
    fin_cases i <;> assumption
  have hrange : Set.range ![a, b] = ({a, b} : Set (Fin 4 → F)) := by
    ext x
    simp [or_comm]
  rw [← hrange, finrank_span_eq_card hli, Fintype.card_fin]

/-- **Counterexample to `u ≤ n - k` at the boundary `u = ℓ`**: for every finite field `F`, at
`(n, k, u, ℓ, t) = (4, 3, 2, 2, 1)` (with `u = ℓ = 2` and `k - ℓ = 1 ≤ 2 = n - u`), taking
`U = span {e₀, e₁}`, `V' = span {e₂, e₃}`, `𝒜 = {W ≤ U | finrank F W = 2} = {U}`, and
`φ _ = span {e₂}` produces an optimal direct-sum `(2, 1)`-intersecting set of size
`1 = maxLTIntersectingCard F (Fin 4 → F) 3 2 2 1 = maxCodeCard F (Fin 2 → F) 2 2`, even though
`¬ (2 ≤ 4 - 3)`. -/
theorem exists_counterexample_prop_clique_upper_cond (F : Type*) [Field F] [Finite F] :
    ∃ (U V' : Submodule F (Fin 4 → F)) (φ : Submodule F (Fin 4 → F) → Submodule F (Fin 4 → F)),
      let 𝒜 : Set (Submodule F (Fin 4 → F)) :=
        {W : Submodule F (Fin 4 → F) | W ≤ U ∧ Module.finrank F W = 2}
      Module.finrank F U = 2 ∧
      IsCompl U V' ∧
      (∀ A ∈ 𝒜, φ A ≤ V' ∧ Module.finrank F (φ A) = 3 - 2) ∧
      IsLTIntersectingSet 3 U 2 1 (directSumCode 𝒜 φ) ∧
      (directSumCode 𝒜 φ).ncard = 1 ∧
      maxLTIntersectingCard F (Fin 4 → F) 3 2 2 1 = 1 ∧
      maxCodeCard F (Fin 2 → F) 2 2 = 1 ∧
      ¬ (2 ≤ 4 - 3) := by
  let e : Fin 4 → Fin 4 → F := fun i ↦ Pi.single i 1
  let U : Submodule F (Fin 4 → F) := Submodule.span F {e 0, e 1}
  let V' : Submodule F (Fin 4 → F) := Submodule.span F {e 2, e 3}
  let φ : Submodule F (Fin 4 → F) → Submodule F (Fin 4 → F) := fun _ ↦ Submodule.span F {e 2}
  let 𝒜 : Set (Submodule F (Fin 4 → F)) :=
    {W : Submodule F (Fin 4 → F) | W ≤ U ∧ Module.finrank F W = 2}
  have hUV : IsCompl U V' := isCompl_fin_four_two_add_two F
  have he0 : e 0 ≠ 0 := fun h ↦ by have := congrFun h 0; simp [e] at this
  have he2 : e 2 ≠ 0 := fun h ↦ by have := congrFun h 2; simp [e] at this
  have he1_notin : e 1 ∉ Submodule.span F {e 0} := fun h ↦ by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h
    have := congrFun hc 1
    simp [e] at this
  have hU_dim : Module.finrank F U = 2 := finrank_span_pair_of_ne_fin_four he0 he1_notin
  have h𝒜_eq : 𝒜 = {U} := by
    ext W
    simp only [𝒜, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun ⟨hWU, hWdim⟩ ↦ Submodule.eq_of_le_of_finrank_eq hWU (hWdim.trans hU_dim.symm),
      fun h ↦ ?_⟩
    rw [h]
    exact ⟨le_rfl, hU_dim⟩
  have h𝒜_spec : ∀ A ∈ 𝒜, A ≤ U ∧ Module.finrank F A = 2 := fun A hA ↦ hA
  have hφ_spec : ∀ A ∈ 𝒜, φ A ≤ V' ∧ Module.finrank F (φ A) = 3 - 2 := fun A _ ↦ by
    refine ⟨Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
      (Submodule.subset_span (Set.mem_insert _ _))), ?_⟩
    rw [finrank_span_singleton he2]
  have hS : IsLTIntersectingSet 3 U 2 1 (directSumCode 𝒜 φ) := by
    rw [isLTIntersectingSet_directSumCode_iff hUV h𝒜_spec hφ_spec (by decide)]
    intro A₁ h₁ A₂ h₂ hne
    rw [h𝒜_eq] at h₁ h₂
    exact absurd ((Set.mem_singleton_iff.mp h₁).trans (Set.mem_singleton_iff.mp h₂).symm) hne
  have hcard : (directSumCode 𝒜 φ).ncard = 1 := by
    rw [ncard_directSumCode hUV (fun A hA ↦ (h𝒜_spec A hA).1) (fun A hA ↦ (hφ_spec A hA).1),
      h𝒜_eq, Set.ncard_singleton]
  have hmaxCode : maxCodeCard F (Fin 2 → F) 2 2 = 1 := by
    rw [maxCodeCard_eq_qBinom_of_le_two F (Fin 2 → F) 2 le_rfl, Module.finrank_fin_fun, qBinom_self]
  have hmaxLT : maxLTIntersectingCard F (Fin 4 → F) 3 2 2 1 = 1 := by
    refine le_antisymm ?_ ?_
    · have hle := maxLTIntersectingCard_le_maxCodeCard (F := F) (V := Fin 4 → F) 3 2
        (ℓ := 2) (t := 1) (by decide)
      simpa [hmaxCode] using hle
    · rw [maxLTIntersectingCard_eq_maxLTIntersectingCardWith hU_dim]
      exact hcard ▸ hS.ncard_le_maxLTIntersectingCardWith
  exact ⟨U, V', φ, hU_dim, hUV, hφ_spec, hS, hcard, hmaxLT, hmaxCode, by decide⟩

/-- **Clique-vs-chromatic comparison in the non-complete range**: when
`k - ℓ < min ℓ (u - ℓ)` (`ℓ + 1 ≤ k`), `ℓ < u` holds automatically, so the clique upper
condition `le_sub_and_two_mul_le_of_lt_of_isLTIntersectingSet_directSumCode` applies over every
finite field (`2 ≤ Nat.card F`) and implies both branches of
`parameter_bounds_of_isLTIntersectingSet_directSumCode_of_three_le_card`. -/
theorem parameter_bounds_of_isLTIntersectingSet_directSumCode_of_clique_nonComplete
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {n k u ℓ : ℕ} (hn : Module.finrank F V = n) {U V' : Submodule F V}
    (hU : Module.finrank F U = u) (hUV : IsCompl U V') (hℓ1 : 1 ≤ ℓ) (hℓk : ℓ + 1 ≤ k)
    (hnc : k - ℓ < min ℓ (u - ℓ)) {φ : Submodule F V → Submodule F V}
    (hφ : ∀ A ∈ {W : Submodule F V | W ≤ U ∧ Module.finrank F W = ℓ},
      φ A ≤ V' ∧ Module.finrank F (φ A) = k - ℓ)
    (hS : IsLTIntersectingSet k U ℓ (ℓ - 1)
      (directSumCode {W : Submodule F V | W ≤ U ∧ Module.finrank F W = ℓ} φ)) :
    (u ≤ n - k ∧ 2 * u ≤ 2 * ℓ + n - k) ∧
      (u ≤ 2 * ℓ → u ≤ n - k) ∧ (2 * ℓ < u → (u : ℝ) ≤ (2 * (ℓ : ℝ) + n - k) / 2) := by
  have hℓu : ℓ < u := by
    have : 1 < u - ℓ := lt_of_le_of_lt (by omega : 1 ≤ k - ℓ)
      (lt_of_lt_of_le hnc (min_le_right _ _))
    omega
  obtain ⟨hunk, h2u, hmin⟩ :=
    le_sub_and_two_mul_le_of_lt_of_isLTIntersectingSet_directSumCode
      hn hU hUV hℓ1 hℓk hℓu hφ hS
  exact ⟨⟨hunk, h2u⟩, fun _ ↦ hunk, fun _ ↦ hmin.trans (min_le_right _ _)⟩

end CliqueUpperCondition

/-! ### 7. Section 3.3 Comparison and Example 3.21 -/

section ComparisonAndExample321

/-- **Exponent comparison between sufficient and necessary conditions**: whenever `1 ≤ k - ℓ`, the
asymptotic sufficient inequality `(k - ℓ) * max (u - ℓ) ℓ < n - u - (k - ℓ)` implies the necessary
inequality `max (u - ℓ) ℓ ≤ n - u - (k - ℓ)` and both parameter bounds. -/
theorem nonComplete_necessary_of_sufficient {n k u ℓ : ℕ} (hkℓ : 1 ≤ k - ℓ)
    (hsuff : (k - ℓ) * max (u - ℓ) ℓ < n - u - (k - ℓ)) :
    max (u - ℓ) ℓ ≤ n - u - (k - ℓ) ∧
      (u ≤ 2 * ℓ → u ≤ n - k) ∧
      (2 * ℓ < u → 2 * u ≤ 2 * ℓ + n - k ∧ (u : ℝ) ≤ (2 * (ℓ : ℝ) + n - k) / 2) := by
  have hle_mul : max (u - ℓ) ℓ ≤ (k - ℓ) * max (u - ℓ) ℓ := Nat.le_mul_of_pos_left _ hkℓ
  have hmax : max (u - ℓ) ℓ ≤ n - u - (k - ℓ) := hle_mul.trans hsuff.le
  have hnu_pos : 0 < n - u - (k - ℓ) := Nat.zero_lt_of_lt hsuff
  have hkn : k ≤ n := by omega
  refine ⟨hmax, fun hu2ℓ ↦ ?_, fun h2ℓu ↦ ?_⟩
  · rw [max_eq_right (by omega)] at hmax
    omega
  · rw [max_eq_left (by omega)] at hmax
    have hnat : 2 * u ≤ 2 * ℓ + n - k := by omega
    exact ⟨hnat, real_le_two_mul_add_sub_div_two (by omega) hnat⟩

private lemma beutelspacher_fin_six_sub_mul {q m : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m) :
    (∑ i ∈ Finset.Ico 1 m, q ^ (2 * i)) * (q ^ 2 - 1) = q ^ (2 * m) - q ^ 2 := by
  let S : ℕ := ∑ i ∈ Finset.range m, q ^ (2 * i)
  have hS_split : S = 1 + ∑ i ∈ Finset.Ico 1 m, q ^ (2 * i) := by
    dsimp only [S]
    rw [← Finset.sum_range_add_sum_Ico (fun i ↦ q ^ (2 * i)) hm, Finset.sum_range_one]
    simp
  have hS_qbin : S = qBinom (q ^ 2) m 1 := by
    rw [qBinom_one_right]
    exact Finset.sum_congr rfl fun i _ ↦ pow_mul q 2 i
  have hS_mul : S * (q ^ 2 - 1) = q ^ (2 * m) - 1 := by
    rw [hS_qbin, qBinom_one_right_mul_sub_one, ← pow_mul]
  have h1_le_q2 : 1 ≤ q ^ 2 := Nat.one_le_pow 2 q (by omega)
  have hq2_le : q ^ 2 ≤ q ^ (2 * m) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [hS_split, add_mul, one_mul] at hS_mul
  omega

private lemma beutelspacher_fin_six_even_sum {q m : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m) :
    (q ^ (2 * m) - q ^ 2) / (q ^ 2 - 1) + 1 = ∑ i ∈ Finset.range m, q ^ (2 * i) := by
  have hq2_pos : 0 < q ^ 2 - 1 := by
    have : 4 ≤ q ^ 2 := by nlinarith
    omega
  rw [← beutelspacher_fin_six_sub_mul hq hm, Nat.mul_div_cancel _ hq2_pos, add_comm,
    ← Finset.sum_range_add_sum_Ico (fun i ↦ q ^ (2 * i)) hm, Finset.sum_range_one]
  simp

private lemma beutelspacher_fin_six_odd_sum {q m : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m) :
    (q ^ (2 * m + 1) - q ^ 3) / (q ^ 2 - 1) + 1 =
      1 + q * ∑ i ∈ Finset.Ico 1 m, q ^ (2 * i) := by
  have hq2_pos : 0 < q ^ 2 - 1 := by
    have : 4 ≤ q ^ 2 := by nlinarith
    omega
  have hnum : q ^ (2 * m + 1) - q ^ 3 = (q * ∑ i ∈ Finset.Ico 1 m, q ^ (2 * i)) * (q ^ 2 - 1) := by
    calc q ^ (2 * m + 1) - q ^ 3 = q * q ^ (2 * m) - q * q ^ 2 := by
          rw [pow_succ', show q ^ 3 = q * q ^ 2 by ring]
      _ = q * (q ^ (2 * m) - q ^ 2) := (Nat.mul_sub_left_distrib q _ _).symm
      _ = q * ((∑ i ∈ Finset.Ico 1 m, q ^ (2 * i)) * (q ^ 2 - 1)) := by
          rw [beutelspacher_fin_six_sub_mul hq hm]
      _ = (q * ∑ i ∈ Finset.Ico 1 m, q ^ (2 * i)) * (q ^ 2 - 1) := by ring
  rw [hnum, Nat.mul_div_cancel _ hq2_pos, add_comm]

/-- **Beutelspacher partial-$2$-spread inequality for `(k, u, ℓ, t) = (5, 6, 3, 2)` (even `n ≥ 16`,
excluding `(2, 16)`)**: for `2 ≤ q`, `Even n`, `16 ≤ n`, and `(q, n) ≠ (2, 16)`,
`10 * q ^ 6 ≤ (q ^ (n - 6) - q ^ (2 + (n - 6) % 2)) / (q ^ 2 - 1) + 1`. -/
theorem beutelspacher_fin_six_ge_ten_mul_pow_six_of_even {q n : ℕ} (hq : 2 ≤ q) (heven : Even n)
    (hn : 16 ≤ n) (hne : (q, n) ≠ (2, 16)) :
    10 * q ^ 6 ≤ (q ^ (n - 6) - q ^ (2 + (n - 6) % 2)) / (q ^ 2 - 1) + 1 := by
  rcases heven with ⟨k, hk⟩
  let m := k - 3
  have hnm : n - 6 = 2 * m := by dsimp [m]; omega
  have hm5 : 5 ≤ m := by dsimp [m]; omega
  rw [hnm, Nat.mul_mod_right, add_zero, beutelspacher_fin_six_even_sum hq (by omega : 1 ≤ m)]
  rcases eq_or_lt_of_le hn with rfl | hn17
  · have hq3 : 3 ≤ q := by
      by_contra hlt
      exact hne (Prod.ext (by omega) rfl)
    have h4 : 4 < m := by omega
    have h3 : 3 < m := by omega
    have hadd : q ^ (2 * 3) + q ^ (2 * 4) ≤ ∑ i ∈ Finset.range m, q ^ (2 * i) :=
      Finset.add_le_sum (f := fun i ↦ q ^ (2 * i)) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_range.mpr h3) (Finset.mem_range.mpr h4) (by decide)
    have hpow : 10 * q ^ 6 ≤ q ^ (2 * 3) + q ^ (2 * 4) := by
      have h10 : 10 ≤ 1 + q ^ 2 := by nlinarith
      calc 10 * q ^ 6 ≤ (1 + q ^ 2) * q ^ 6 := Nat.mul_le_mul_right _ h10
        _ = q ^ (2 * 3) + q ^ (2 * 4) := by ring
    exact hpow.trans hadd
  · have hm6 : 6 ≤ m := by dsimp [m]; omega
    have h4 : 4 < m := by omega
    have h5 : 5 < m := by omega
    have hadd : q ^ (2 * 4) + q ^ (2 * 5) ≤ ∑ i ∈ Finset.range m, q ^ (2 * i) :=
      Finset.add_le_sum (f := fun i ↦ q ^ (2 * i)) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_range.mpr h4) (Finset.mem_range.mpr h5) (by decide)
    have hpow : 10 * q ^ 6 ≤ q ^ (2 * 4) + q ^ (2 * 5) := by
      have h2 : 4 ≤ q ^ 2 := by nlinarith
      have h4' : 16 ≤ q ^ 4 := by nlinarith
      have h10 : 10 ≤ q ^ 2 + q ^ 4 := by omega
      calc 10 * q ^ 6 ≤ (q ^ 2 + q ^ 4) * q ^ 6 := Nat.mul_le_mul_right _ h10
        _ = q ^ (2 * 4) + q ^ (2 * 5) := by ring
    exact hpow.trans hadd

/-- **Beutelspacher partial-$2$-spread inequality for `(k, u, ℓ, t) = (5, 6, 3, 2)`
(odd `n ≥ 17`)**: for `2 ≤ q`, `Odd n`, and `17 ≤ n`,
`10 * q ^ 6 ≤ (q ^ (n - 6) - q ^ (2 + (n - 6) % 2)) / (q ^ 2 - 1) + 1`. -/
theorem beutelspacher_fin_six_ge_ten_mul_pow_six_of_odd {q n : ℕ} (hq : 2 ≤ q) (hodd : Odd n)
    (hn : 17 ≤ n) :
    10 * q ^ 6 ≤ (q ^ (n - 6) - q ^ (2 + (n - 6) % 2)) / (q ^ 2 - 1) + 1 := by
  rcases hodd with ⟨k, hk⟩
  let m := k - 3
  have hnm : n - 6 = 2 * m + 1 := by dsimp [m]; omega
  have hm5 : 5 ≤ m := by dsimp [m]; omega
  have hmod : (2 * m + 1) % 2 = 1 := by omega
  rw [hnm, hmod, show 2 + 1 = 3 by rfl, beutelspacher_fin_six_odd_sum hq (by omega : 1 ≤ m)]
  have hadd : q ^ (2 * 3) + q ^ (2 * 4) ≤ ∑ i ∈ Finset.Ico 1 m, q ^ (2 * i) :=
    Finset.add_le_sum (f := fun i ↦ q ^ (2 * i)) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_Ico.mpr ⟨by decide, by omega⟩)
      (Finset.mem_Ico.mpr ⟨by decide, by omega⟩) (by decide)
  have h10 : 10 ≤ q + q ^ 3 := by
    have : 2 ^ 3 ≤ q ^ 3 := Nat.pow_le_pow_left hq 3
    omega
  calc 10 * q ^ 6 ≤ (q + q ^ 3) * q ^ 6 := Nat.mul_le_mul_right _ h10
    _ = q * (q ^ (2 * 3) + q ^ (2 * 4)) := by ring
    _ ≤ q * ∑ i ∈ Finset.Ico 1 m, q ^ (2 * i) := Nat.mul_le_mul_left q hadd
    _ ≤ 1 + q * ∑ i ∈ Finset.Ico 1 m, q ^ (2 * i) := Nat.le_add_left _ 1

/-- **Beutelspacher partial-$2$-spread inequality for `(k, u, ℓ, t) = (5, 6, 3, 2)`
(`n = 15, 11 ≤ q`)**: for `11 ≤ q`,
`10 * q ^ 6 ≤ (q ^ (15 - 6) - q ^ (2 + (15 - 6) % 2)) / (q ^ 2 - 1) + 1`. -/
theorem beutelspacher_fin_six_ge_ten_mul_pow_six_of_fifteen {q : ℕ} (hq : 11 ≤ q) :
    10 * q ^ 6 ≤ (q ^ (15 - 6) - q ^ (2 + (15 - 6) % 2)) / (q ^ 2 - 1) + 1 := by
  have hq2 : 2 ≤ q := by omega
  rw [show 15 - 6 = 2 * 4 + 1 by decide, show (2 * 4 + 1) % 2 = 1 by decide,
    show 2 + 1 = 3 by rfl, beutelspacher_fin_six_odd_sum hq2 (by decide)]
  have hterm : q ^ (2 * 3) ≤ ∑ i ∈ Finset.Ico 1 4, q ^ (2 * i) :=
    Finset.single_le_sum (f := fun i ↦ q ^ (2 * i))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Ico.mpr (by decide))
  calc 10 * q ^ 6 ≤ q * q ^ 6 := Nat.mul_le_mul_right _ (by omega)
    _ = q * q ^ (2 * 3) := by ring
    _ ≤ q * ∑ i ∈ Finset.Ico 1 4, q ^ (2 * i) := Nat.mul_le_mul_left q hterm
    _ ≤ 1 + q * ∑ i ∈ Finset.Ico 1 4, q ^ (2 * i) := Nat.le_add_left _ 1

/-- **Failure of the `10 * q ^ 6` Beutelspacher threshold at `(q, n) = (2, 16)`**: Beutelspacher's
partial-$2$-spread bound evaluates to `341 < 640 = 10 * 2 ^ 6`. -/
theorem beutelspacher_fin_six_two_sixteen_lt :
    (2 ^ (16 - 6) - 2 ^ (2 + (16 - 6) % 2)) / (2 ^ 2 - 1) + 1 = 341 ∧
      341 < 10 * 2 ^ 6 := by
  norm_num

/-- **Failure of the `10 * q ^ 6` Beutelspacher threshold at `(q, n) = (9, 15)`**: Beutelspacher's
partial-$2$-spread bound evaluates to `4842748 < 5314410 = 10 * 9 ^ 6`. -/
theorem beutelspacher_fin_six_nine_fifteen_lt :
    (9 ^ (15 - 6) - 9 ^ (2 + (15 - 6) % 2)) / (9 ^ 2 - 1) + 1 = 4842748 ∧
      4842748 < 10 * 9 ^ 6 := by
  norm_num

private lemma maxLTIntersectingCard_example_5_6_3_2_of_bound
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V] {n : ℕ}
    (hn : Module.finrank F V = n) (hn15 : 15 ≤ n)
    (hbeut : 10 * Nat.card F ^ 6 ≤
      (Nat.card F ^ (n - 6) - Nat.card F ^ (2 + (n - 6) % 2)) /
        (Nat.card F ^ 2 - 1) + 1) :
    maxLTIntersectingCard F V 5 6 3 2 = qBinom (Nat.card F) 6 3 := by
  have _ : FiniteDimensional F V := Module.finite_of_finrank_pos (by omega)
  have hχ : ((SimpleGraph.grassmannGraph F (Fin 6 → F) 3).graphPower (5 - 2 - 1)).chromaticNumber ≤
      (((Nat.card F ^ (n - 6) - Nat.card F ^ (5 - 3 + (n - 6) % (5 - 3))) /
        (Nat.card F ^ (5 - 3) - 1) + 1 : ℕ) : ℕ∞) := by
    have h10 := SimpleGraph.chromaticNumber_grassmannGraph_fin_six_three_graphPower_two_le
      (F := F) (V := Fin 6 → F) (Module.finrank_fin_fun F)
    refine h10.trans ?_
    exact Nat.cast_le.mpr hbeut
  have hmain := maxLTIntersectingCard_eq_maxCodeCard_of_chromaticNumber_le_beutelspacher
    hn (by omega : 6 ≤ n) (by decide : 3 + 1 ≤ 5) (by decide : 2 + 1 ≤ 3)
    (by omega : 5 - 3 ≤ n - 6) hχ
  rw [hmain, show 2 * (3 - 2) = 2 by decide,
    maxCodeCard_eq_qBinom_of_le_two F (Fin 6 → F) 3 le_rfl, Module.finrank_fin_fun]

/-- **Exact evaluation `m_q(n, 5, 6, 3, 2) = qBinom q 6 3` (even `n ≥ 16`,
`(Nat.card F, n) ≠ (2, 16)`)**:
`maxLTIntersectingCard F V 5 6 3 2 = qBinom (Nat.card F) 6 3`. -/
theorem maxLTIntersectingCard_example_5_6_3_2_of_even
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V] {n : ℕ}
    (hn : Module.finrank F V = n) (heven : Even n) (hn16 : 16 ≤ n)
    (hne : (Nat.card F, n) ≠ (2, 16)) :
    maxLTIntersectingCard F V 5 6 3 2 = qBinom (Nat.card F) 6 3 :=
  maxLTIntersectingCard_example_5_6_3_2_of_bound hn (by omega)
    (beutelspacher_fin_six_ge_ten_mul_pow_six_of_even Finite.one_lt_card heven hn16 hne)

/-- **Exact evaluation `m_q(n, 5, 6, 3, 2) = qBinom q 6 3` (odd `n ≥ 17`)**:
`maxLTIntersectingCard F V 5 6 3 2 = qBinom (Nat.card F) 6 3`. -/
theorem maxLTIntersectingCard_example_5_6_3_2_of_odd
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V] {n : ℕ}
    (hn : Module.finrank F V = n) (hodd : Odd n) (hn17 : 17 ≤ n) :
    maxLTIntersectingCard F V 5 6 3 2 = qBinom (Nat.card F) 6 3 :=
  maxLTIntersectingCard_example_5_6_3_2_of_bound hn (by omega)
    (beutelspacher_fin_six_ge_ten_mul_pow_six_of_odd Finite.one_lt_card hodd hn17)

/-- **Exact evaluation `m_q(15, 5, 6, 3, 2) = qBinom q 6 3` (`11 ≤ Nat.card F`)**:
`maxLTIntersectingCard F V 5 6 3 2 = qBinom (Nat.card F) 6 3`. -/
theorem maxLTIntersectingCard_example_5_6_3_2_of_fifteen
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    (hn : Module.finrank F V = 15) (hq : 11 ≤ Nat.card F) :
    maxLTIntersectingCard F V 5 6 3 2 = qBinom (Nat.card F) 6 3 :=
  maxLTIntersectingCard_example_5_6_3_2_of_bound hn le_rfl
    (beutelspacher_fin_six_ge_ten_mul_pow_six_of_fifteen hq)

/-- **Necessary dimension bound `11 ≤ n` for `(k, u, ℓ, t) = (5, 6, 3, 2)`**: for any finite field
`F` with `3 ≤ Nat.card F`, existence of a direct-sum `(3, 2)`-intersecting set on all `3`-subspaces
of `U` (`dim_F U = 6`, `k = 5`) implies `11 ≤ n` via
`parameter_bounds_of_isLTIntersectingSet_directSumCode_of_three_le_card`. -/
theorem example_5_6_3_2_necessary_eleven_le
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {n : ℕ} (hq : 3 ≤ Nat.card F) (hn : Module.finrank F V = n) {U V' : Submodule F V}
    (hU : Module.finrank F U = 6) (hUV : IsCompl U V') {φ : Submodule F V → Submodule F V}
    (hφ : ∀ A ∈ {W : Submodule F V | W ≤ U ∧ Module.finrank F W = 3},
      φ A ≤ V' ∧ Module.finrank F (φ A) = 5 - 3)
    (hS : IsLTIntersectingSet 5 U 3 2
      (directSumCode {W : Submodule F V | W ≤ U ∧ Module.finrank F W = 3} φ)) :
    11 ≤ n := by
  have h := (parameter_bounds_of_isLTIntersectingSet_directSumCode_of_three_le_card
    hq hn hU hUV (by decide : 1 ≤ 3) (by decide : 3 + 1 ≤ 5) (by decide : 5 - 3 < min 3 (6 - 3))
    hφ hS).1 (by decide : 6 ≤ 2 * 3)
  omega

private lemma qBinom_mono_left {q r : ℕ} (hq : 1 ≤ q) : Monotone (fun m ↦ qBinom q m r) := by
  intro m₁ m₂ hm
  induction hm with
  | refl => exact le_rfl
  | @step m _ ih =>
    cases r with
    | zero => simp
    | succ r =>
      dsimp only
      rw [qBinom_succ_succ]
      have hpow : 1 ≤ q ^ (r + 1) := Nat.one_le_pow (r + 1) q hq
      have hstep : qBinom q m (r + 1) ≤ q ^ (r + 1) * qBinom q m (r + 1) + qBinom q m r :=
        (Nat.le_mul_of_pos_left _ hpow).trans (Nat.le_add_right _ _)
      exact ih.trans hstep

private lemma ten_mul_pow_six_le_qBinom_six_two {q : ℕ} (hq : 2 ≤ q) :
    10 * q ^ 6 ≤ qBinom q 6 2 := by
  have hpoly : qBinom q 6 2 = q ^ 8 + q ^ 7 + 2 * q ^ 6 + 2 * q ^ 5 + 3 * q ^ 4 +
      2 * q ^ 3 + 2 * q ^ 2 + q + 1 := by
    simp only [qBinom_succ_succ, qBinom_zero_right, qBinom_zero_left_succ]
    ring
  rw [hpoly]
  rcases eq_or_lt_of_le hq with rfl | hq3
  · decide
  · have hq2_ge : 10 ≤ q ^ 2 + q + 2 := by nlinarith
    have hmul : 10 * q ^ 6 ≤ (q ^ 2 + q + 2) * q ^ 6 := Nat.mul_le_mul_right _ hq2_ge
    have heq : (q ^ 2 + q + 2) * q ^ 6 = q ^ 8 + q ^ 7 + 2 * q ^ 6 := by ring
    omega

/-- **Chromatic upper-bound threshold `11 < n` (`6 < 2 * (n - 8)`) for `J_q(6, 3)^2`**: for every
finite field `F` (`2 ≤ Nat.card F`) and every `11 < n`,
`((SimpleGraph.grassmannGraph F (Fin 6 → F) 3).graphPower 2).chromaticNumber ≤
(qBinom (Nat.card F) (n - 6) 2 : ℕ)`. -/
theorem example_5_6_3_2_chromatic_le_qBinom_of_eleven_lt
    (F : Type*) [Field F] [Finite F] {n : ℕ} (hn : 11 < n) :
    ((SimpleGraph.grassmannGraph F (Fin 6 → F) 3).graphPower 2).chromaticNumber ≤
      (qBinom (Nat.card F) (n - 6) 2 : ℕ) := by
  have h10 := SimpleGraph.chromaticNumber_grassmannGraph_fin_six_three_graphPower_two_le
    (F := F) (V := Fin 6 → F) (Module.finrank_fin_fun F)
  have hq2 : 2 ≤ Nat.card F := Finite.one_lt_card
  have hle6 : 10 * Nat.card F ^ 6 ≤ qBinom (Nat.card F) 6 2 := ten_mul_pow_six_le_qBinom_six_two hq2
  have hmono : qBinom (Nat.card F) 6 2 ≤ qBinom (Nat.card F) (n - 6) 2 :=
    qBinom_mono_left (by omega : 1 ≤ Nat.card F) (by omega : 6 ≤ n - 6)
  exact h10.trans (Nat.cast_le.mpr (hle6.trans hmono))

/-- **Concrete binary witness at `(n, k, u, ℓ, t) = (17, 5, 6, 3, 2)`**: over `ZMod 2`,
`maxLTIntersectingCard (ZMod 2) (Fin 17 → ZMod 2) 5 6 3 2 = qBinom 2 6 3 = 1395`. -/
theorem maxLTIntersectingCard_zmod_two_fin_seventeen_five_six_three_two :
    maxLTIntersectingCard (ZMod 2) (Fin 17 → ZMod 2) 5 6 3 2 = 1395 := by
  rw [maxLTIntersectingCard_example_5_6_3_2_of_odd (Module.finrank_fin_fun (ZMod 2))
    (by decide) (by decide), Nat.card_zmod]
  decide

end ComparisonAndExample321

end Papers.arxiv_2607_07479
