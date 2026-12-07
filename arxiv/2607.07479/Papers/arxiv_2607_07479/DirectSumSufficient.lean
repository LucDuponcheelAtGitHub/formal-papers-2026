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

public import PaperLib.LinearAlgebra.Projectivization.Spread
public import Papers.arxiv_2607_07479.Preliminaries

import Mathlib.FieldTheory.Finite.Basic

/-!
# Direct-Sum Construction and Sufficient Conditions for Schubert Subspace Codes

This module formalizes Section 3.0 and Section 3.1 (sufficient conditions) of Gianira N. Alfarano,
Alessandro Neri, and Beatrice Toesca, *Combinatorial constructions of Schubert subspace codes*
(`arXiv:2607.07479`):

1. **Direct-sum construction and intersection formula**:
   the direct-sum code `directSumCode 𝒜 φ = {A ⊔ φ A | A ∈ 𝒜}` with respect to a direct-sum
   decomposition `U ⊕ V' = V`, lattice intersection identities `sup_inf_left_eq_of_isCompl`,
   `sup_inf_right_eq_of_isCompl`, and `sup_inf_sup_eq_of_isCompl`, dimension and cardinality
   formulas `finrank_mem_directSumCode`, `directSumCode_subset_omegaSubspace`,
   `ncard_directSumCode`, `finrank_sup_inf_sup_eq_of_isCompl`, and the $(\ell, t)$-intersecting
   equivalence `isLTIntersectingSet_directSumCode_iff`.
2. **Beutelspacher's partial spread theorem**:
   `exists_isPartialSpread_beutelspacher_card_eq` producing a partial $m$-spread of exact
   cardinality $(q^n - q^{m + r}) / (q^m - 1) + 1$ ($r = n \bmod m$) in any finite $n$-dimensional
   vector space for $1 \le m \le n$, together with Segre's divisibility specialization
   `isSpread_of_isPartialSpread_beutelspacher_of_dvd` and
   `exists_isSpread_beutelspacher_card_eq_of_dvd`.
3. **Sufficient conditions via partial spreads and graph-power colorings**:
   the induced-subgraph coloring sufficiency theorem
   `maxLTIntersectingCardWith_eq_maxCodeCard_of_induce_chromaticNumber_le`, the simple
   partial-spread construction `maxLTIntersectingCardWith_eq_maxCodeCard_of_isPartialSpread` and
   `maxLTIntersectingCard_eq_maxCodeCard_of_isPartialSpread`, the full $q$-Johnson power coloring
   theorems `maxLTIntersectingCardWith_eq_maxCodeCard_of_chromaticNumber_le` and
   `maxLTIntersectingCard_eq_maxCodeCard_of_chromaticNumber_le`, Beutelspacher specialization
   `maxLTIntersectingCard_eq_maxCodeCard_of_chromaticNumber_le_beutelspacher`, the $\ell = k - 1$
   optimality theorem `maxLTIntersectingCard_eq_qBinom_of_ell_eq_sub_one`, and the general
   asymptotic sufficiency theorem `exists_maxLTIntersectingCard_eq_maxCodeCard_of_lt`.
4. **Complete-power reductions, algebraic parameter equivalences, and concrete witnesses**:
   exact chromatic numbers in the complete regime `min ℓ (u - ℓ) ≤ k - t - 1`, algebraic
   equivalences of the non-complete and complete parameter inequalities, and concrete optimality and
   direct-sum witnesses over `ZMod 2`.

## Main declarations

- `directSumCode`, `directSumCode_def`, `mem_directSumCode_iff`, `sup_inf_left_eq_of_isCompl`,
  `sup_inf_right_eq_of_isCompl`, `ncard_directSumCode`, `finrank_mem_directSumCode`,
  `directSumCode_subset_omegaSubspace`, `sup_inf_sup_eq_of_isCompl`,
  `finrank_sup_inf_sup_eq_of_isCompl`, `isLTIntersectingSet_directSumCode_iff`: direct-sum subspace
  codes and intersection dimensions.
- `exists_isPartialSpread_beutelspacher_card_eq`,
  `isSpread_of_isPartialSpread_beutelspacher_of_dvd`,
  `exists_isSpread_beutelspacher_card_eq_of_dvd`: Beutelspacher's partial spread theorem and
  complete-spread divisibility reduction.
- `maxLTIntersectingCardWith_eq_maxCodeCard_of_induce_chromaticNumber_le`,
  `maxLTIntersectingCardWith_eq_maxCodeCard_of_isPartialSpread`,
  `maxLTIntersectingCard_eq_maxCodeCard_of_isPartialSpread`,
  `maxLTIntersectingCardWith_eq_maxCodeCard_of_chromaticNumber_le`,
  `maxLTIntersectingCard_eq_maxCodeCard_of_chromaticNumber_le`,
  `maxLTIntersectingCard_eq_maxCodeCard_of_chromaticNumber_le_beutelspacher`,
  `maxLTIntersectingCard_eq_qBinom_of_ell_eq_sub_one`,
  `exists_maxLTIntersectingCard_eq_maxCodeCard_of_lt`: sufficient conditions for
  $m_q(n, k, u, \ell, t) = A_q(u, \ell, 2(\ell - t))$.
- `chromaticNumber_grassmannGraph_graphPower_of_le`,
  `chromaticNumber_grassmannGraph_graphPower_eq_maxCodeCard_of_le_of_eq_sub_one`,
  `chromaticNumber_induce_grassmannGraph_graphPower_of_le`,
  `chromaticNumber_induce_grassmannGraph_graphPower_eq_maxCodeCard_of_le`:
  complete-power chromatic reductions.
- `lt_sub_sub_iff_lt_add_div`, `lt_sub_sub_iff_lt_sub_sub_mul`,
  `complete_exponent_lt_iff_mul_lt`, `complete_exponent_lt_iff_lt_add_div`: algebraic parameter
  equivalences.
- `maxLTIntersectingCard_zmod_two_fin_six_three_three_two_one`,
  `exists_isPartialSpread_beutelspacher_zmod_two_fin_five_two`,
  `directSumCode_zmod_two_fin_five_three_two_two_one_witness`,
  `directSumCode_zmod_two_fin_five_two_two_one_zero_witness`: concrete witnesses over `ZMod 2`.

## Source correspondence

- `combinatorial_constructions_Schubert.tex`
  (Section 3, and Subsection 3.1):
  - Section 3.0 (Direct-sum construction, lines 514–552): `directSumCode`,
    `sup_inf_left_eq_of_isCompl`, `ncard_directSumCode`, `finrank_mem_directSumCode`,
    `directSumCode_subset_omegaSubspace`, `isLTIntersectingSet_directSumCode_iff`.
  - Lemma 3.1 (lines 556–561): `sup_inf_sup_eq_of_isCompl`, `finrank_sup_inf_sup_eq_of_isCompl`.
  - Theorem 3.2 (lines 611–617) and Remark 3.3 (lines 619–629, $m \mid n$):
    `exists_isPartialSpread_beutelspacher_card_eq`,
    `isSpread_of_isPartialSpread_beutelspacher_of_dvd`,
    `exists_isSpread_beutelspacher_card_eq_of_dvd`.
  - Proposition 3.4 (lines 634–640):
    `maxLTIntersectingCardWith_eq_maxCodeCard_of_isPartialSpread`,
    `maxLTIntersectingCard_eq_maxCodeCard_of_isPartialSpread`.
  - Theorem 3.5 (lines 690–696):
    `maxLTIntersectingCardWith_eq_maxCodeCard_of_chromaticNumber_le`,
    `maxLTIntersectingCard_eq_maxCodeCard_of_chromaticNumber_le`.
  - Remark 3.6 (lines 744–747):
    `maxLTIntersectingCardWith_eq_maxCodeCard_of_induce_chromaticNumber_le`.
  - Corollary 3.7 (lines 751–762):
    `maxLTIntersectingCard_eq_maxCodeCard_of_chromaticNumber_le_beutelspacher`.
  - Corollary 3.8 (lines 778–783): `maxLTIntersectingCard_eq_qBinom_of_ell_eq_sub_one`.
  - Theorem 3.9 (lines 798–808): `exists_maxLTIntersectingCard_eq_maxCodeCard_of_lt`.
  - Remarks 3.10–3.11 (lines 844–898, complete powers and parameter inequalities):
    `chromaticNumber_grassmannGraph_graphPower_of_le`,
    `chromaticNumber_grassmannGraph_graphPower_eq_maxCodeCard_of_le_of_eq_sub_one`,
    `chromaticNumber_induce_grassmannGraph_graphPower_of_le`,
    `chromaticNumber_induce_grassmannGraph_graphPower_eq_maxCodeCard_of_le`,
    `lt_sub_sub_iff_lt_add_div`, `lt_sub_sub_iff_lt_sub_sub_mul`,
    `complete_exponent_lt_iff_mul_lt`, `complete_exponent_lt_iff_lt_add_div`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_07479

open SubspaceCode

/-! ### 1. Direct-Sum Construction and Intersection Formula -/

section DirectSumConstruction

variable {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]

/-- The **direct-sum code** $\mathcal{S}_\varphi = \{A \sqcup \varphi(A) \mid A \in \mathcal{A}\}$
associated with a family of subspaces `𝒜` and a map `φ : Submodule F V → Submodule F V`. -/
@[expose] def directSumCode (𝒜 : Set (Submodule F V)) (φ : Submodule F V → Submodule F V) :
    Set (Submodule F V) :=
  (fun A ↦ A ⊔ φ A) '' 𝒜

/-- Definitional expansion of `directSumCode`. -/
theorem directSumCode_def (𝒜 : Set (Submodule F V)) (φ : Submodule F V → Submodule F V) :
    directSumCode 𝒜 φ = (fun A ↦ A ⊔ φ A) '' 𝒜 :=
  rfl

/-- Membership characterization for `directSumCode`. -/
@[simp, grind =]
theorem mem_directSumCode_iff {𝒜 : Set (Submodule F V)} {φ : Submodule F V → Submodule F V}
    {S : Submodule F V} :
    S ∈ directSumCode 𝒜 φ ↔ ∃ A ∈ 𝒜, A ⊔ φ A = S :=
  Iff.rfl

/-- If `U` and `V'` are complementary subspaces with `A ≤ U` and `B ≤ V'`, then
`(A ⊔ B) ⊓ U = A`. -/
theorem sup_inf_left_eq_of_isCompl {U V' A B : Submodule F V} (hUV : IsCompl U V')
    (hA : A ≤ U) (hB : B ≤ V') : (A ⊔ B) ⊓ U = A := by
  refine le_antisymm ?_ (le_inf le_sup_left hA)
  intro x ⟨hxAB, hxU⟩
  rcases Submodule.mem_sup.mp hxAB with ⟨a, ha, b, hb, rfl⟩
  have hbU : b ∈ U := by
    simpa only [add_sub_cancel_left] using U.sub_mem hxU (hA ha)
  have hb0 : b = 0 := (Submodule.eq_bot_iff _).mp hUV.inf_eq_bot b ⟨hbU, hB hb⟩
  simpa [hb0] using ha

/-- If `U` and `V'` are complementary subspaces with `A ≤ U` and `B ≤ V'`, then
`(A ⊔ B) ⊓ V' = B`. -/
theorem sup_inf_right_eq_of_isCompl {U V' A B : Submodule F V} (hUV : IsCompl U V')
    (hA : A ≤ U) (hB : B ≤ V') : (A ⊔ B) ⊓ V' = B := by
  rw [sup_comm]
  exact sup_inf_left_eq_of_isCompl hUV.symm hB hA

/-- When `U` and `V'` are complementary, `𝒜` consists of subspaces of `U`, and `φ` maps `𝒜`
into subspaces of `V'`, the assignment `A ↦ A ⊔ φ A` is injective on `𝒜`, so
`(directSumCode 𝒜 φ).ncard = 𝒜.ncard`. -/
theorem ncard_directSumCode {U V' : Submodule F V} (hUV : IsCompl U V')
    {𝒜 : Set (Submodule F V)} {φ : Submodule F V → Submodule F V}
    (h𝒜 : ∀ A ∈ 𝒜, A ≤ U) (hφ : ∀ A ∈ 𝒜, φ A ≤ V') :
    (directSumCode 𝒜 φ).ncard = 𝒜.ncard := by
  refine Set.InjOn.ncard_image (f := fun A ↦ A ⊔ φ A) ?_
  intro A₁ h₁ A₂ h₂ heq
  change A₁ ⊔ φ A₁ = A₂ ⊔ φ A₂ at heq
  calc A₁ = (A₁ ⊔ φ A₁) ⊓ U := (sup_inf_left_eq_of_isCompl hUV (h𝒜 A₁ h₁) (hφ A₁ h₁)).symm
    _ = (A₂ ⊔ φ A₂) ⊓ U := by rw [heq]
    _ = A₂ := sup_inf_left_eq_of_isCompl hUV (h𝒜 A₂ h₂) (hφ A₂ h₂)

private lemma finrank_sup_eq_add_of_isCompl [FiniteDimensional F V] {U V' A B : Submodule F V}
    (hUV : IsCompl U V') (hA : A ≤ U) (hB : B ≤ V') :
    Module.finrank F ↥(A ⊔ B) = Module.finrank F A + Module.finrank F B := by
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq A B
  have hinf : A ⊓ B = ⊥ :=
    le_bot_iff.mp ((inf_le_inf hA hB).trans hUV.inf_eq_bot.le)
  rw [hinf, finrank_bot, add_zero] at hmod
  exact hmod

/-- For complementary `U, V' ≤ V` in a finite-dimensional space `V` and `ℓ ≤ k`, if `A ≤ U` has
dimension `ℓ` and `φ A ≤ V'` has dimension `k - ℓ`, then `A ⊔ φ A` has dimension `k` and
`(A ⊔ φ A) ⊓ U = A`. -/
theorem finrank_mem_directSumCode [FiniteDimensional F V] {k ℓ : ℕ} {U V' : Submodule F V}
    (hUV : IsCompl U V') {𝒜 : Set (Submodule F V)} {φ : Submodule F V → Submodule F V}
    (h𝒜 : ∀ A ∈ 𝒜, A ≤ U ∧ Module.finrank F A = ℓ)
    (hφ : ∀ A ∈ 𝒜, φ A ≤ V' ∧ Module.finrank F (φ A) = k - ℓ) (hℓk : ℓ ≤ k)
    {A : Submodule F V} (hA : A ∈ 𝒜) :
    Module.finrank F ↥(A ⊔ φ A) = k ∧ (A ⊔ φ A) ⊓ U = A := by
  have hA' := h𝒜 A hA
  have hφ' := hφ A hA
  refine ⟨?_, sup_inf_left_eq_of_isCompl hUV hA'.1 hφ'.1⟩
  rw [finrank_sup_eq_add_of_isCompl hUV hA'.1 hφ'.1, hA'.2, hφ'.2]
  exact Nat.add_sub_of_le hℓk

/-- Under complementary subspaces `U, V' ≤ V`, if `𝒜` consists of `ℓ`-subspaces of `U` and `φ` maps
`𝒜` to `(k - ℓ)`-subspaces of `V'` with `ℓ ≤ k`, then `directSumCode 𝒜 φ ⊆ omegaSubspace k U ℓ`. -/
theorem directSumCode_subset_omegaSubspace [FiniteDimensional F V] {k ℓ : ℕ}
    {U V' : Submodule F V} (hUV : IsCompl U V') {𝒜 : Set (Submodule F V)}
    {φ : Submodule F V → Submodule F V}
    (h𝒜 : ∀ A ∈ 𝒜, A ≤ U ∧ Module.finrank F A = ℓ)
    (hφ : ∀ A ∈ 𝒜, φ A ≤ V' ∧ Module.finrank F (φ A) = k - ℓ) (hℓk : ℓ ≤ k) :
    directSumCode 𝒜 φ ⊆ omegaSubspace k U ℓ := by
  rintro S hS
  obtain ⟨A, hA, rfl⟩ := mem_directSumCode_iff.mp hS
  obtain ⟨hdim, hinf⟩ := finrank_mem_directSumCode hUV h𝒜 hφ hℓk hA
  rw [mem_omegaSubspace_iff, hinf, (h𝒜 A hA).2]
  exact ⟨inferInstance, hdim, le_rfl⟩

/-- **Modular direct-sum intersection identity**: if `U` and `V'` are
complementary subspaces of `V`, `A₁, A₂ ≤ U`, and `B₁, B₂ ≤ V'`, then
`(A₁ ⊔ B₁) ⊓ (A₂ ⊔ B₂) = (A₁ ⊓ A₂) ⊔ (B₁ ⊓ B₂)`. -/
theorem sup_inf_sup_eq_of_isCompl {U V' A₁ A₂ B₁ B₂ : Submodule F V} (hUV : IsCompl U V')
    (hA₁ : A₁ ≤ U) (hA₂ : A₂ ≤ U) (hB₁ : B₁ ≤ V') (hB₂ : B₂ ≤ V') :
    (A₁ ⊔ B₁) ⊓ (A₂ ⊔ B₂) = (A₁ ⊓ A₂) ⊔ (B₁ ⊓ B₂) := by
  refine le_antisymm ?_ (sup_le (inf_le_inf le_sup_left le_sup_left)
    (inf_le_inf le_sup_right le_sup_right))
  intro x ⟨hx₁, hx₂⟩
  rcases Submodule.mem_sup.mp hx₁ with ⟨a₁, ha₁, b₁, hb₁, rfl⟩
  rcases Submodule.mem_sup.mp hx₂ with ⟨a₂, ha₂, b₂, hb₂, hsum⟩
  have heq : a₁ - a₂ = b₂ - b₁ :=
    sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm b₂ a₂, hsum])
  have hmemU : a₁ - a₂ ∈ U := U.sub_mem (hA₁ ha₁) (hA₂ ha₂)
  have hmemV : a₁ - a₂ ∈ V' := heq ▸ V'.sub_mem (hB₂ hb₂) (hB₁ hb₁)
  have h0 : a₁ - a₂ = 0 := (Submodule.eq_bot_iff _).mp hUV.inf_eq_bot _ ⟨hmemU, hmemV⟩
  have ha_eq : a₁ = a₂ := sub_eq_zero.mp h0
  have hb_eq : b₁ = b₂ := (sub_eq_zero.mp (heq.symm.trans h0)).symm
  exact Submodule.mem_sup.mpr ⟨a₁, ⟨ha₁, ha_eq ▸ ha₂⟩, b₁, ⟨hb₁, hb_eq ▸ hb₂⟩, rfl⟩

/-- **Direct-sum intersection dimension formula**: if `U` and `V'` are
complementary subspaces of a finite-dimensional space `V`, `A₁, A₂ ≤ U`, and `B₁, B₂ ≤ V'`, then
`Module.finrank F ↥((A₁ ⊔ B₁) ⊓ (A₂ ⊔ B₂)) = Module.finrank F ↥(A₁ ⊓ A₂) +
Module.finrank F ↥(B₁ ⊓ B₂)`. -/
theorem finrank_sup_inf_sup_eq_of_isCompl [FiniteDimensional F V]
    {U V' A₁ A₂ B₁ B₂ : Submodule F V} (hUV : IsCompl U V')
    (hA₁ : A₁ ≤ U) (hA₂ : A₂ ≤ U) (hB₁ : B₁ ≤ V') (hB₂ : B₂ ≤ V') :
    Module.finrank F ↥((A₁ ⊔ B₁) ⊓ (A₂ ⊔ B₂)) =
      Module.finrank F ↥(A₁ ⊓ A₂) + Module.finrank F ↥(B₁ ⊓ B₂) := by
  rw [sup_inf_sup_eq_of_isCompl hUV hA₁ hA₂ hB₁ hB₂]
  exact finrank_sup_eq_add_of_isCompl hUV (inf_le_left.trans hA₁) (inf_le_left.trans hB₁)

/-- Characterization of when a direct-sum code `directSumCode 𝒜 φ` is an $(\ell, t)$-intersecting
set with respect to `U`. -/
theorem isLTIntersectingSet_directSumCode_iff [FiniteDimensional F V] {k ℓ t : ℕ}
    {U V' : Submodule F V} (hUV : IsCompl U V') {𝒜 : Set (Submodule F V)}
    {φ : Submodule F V → Submodule F V}
    (h𝒜 : ∀ A ∈ 𝒜, A ≤ U ∧ Module.finrank F A = ℓ)
    (hφ : ∀ A ∈ 𝒜, φ A ≤ V' ∧ Module.finrank F (φ A) = k - ℓ) (hℓk : ℓ ≤ k) :
    IsLTIntersectingSet k U ℓ t (directSumCode 𝒜 φ) ↔
      ∀ A₁ ∈ 𝒜, ∀ A₂ ∈ 𝒜, A₁ ≠ A₂ →
        Module.finrank F ↥(A₁ ⊓ A₂) + Module.finrank F ↥(φ A₁ ⊓ φ A₂) ≤ t := by
  rw [isLTIntersectingSet_iff]
  have hsub := directSumCode_subset_omegaSubspace hUV h𝒜 hφ hℓk
  refine ⟨fun ⟨_, hinter⟩ A₁ h₁ A₂ h₂ hne ↦ ?_, fun h ↦ ⟨hsub, ?_⟩⟩
  · have hneS : A₁ ⊔ φ A₁ ≠ A₂ ⊔ φ A₂ := fun heq ↦ hne <| by
      calc A₁ = (A₁ ⊔ φ A₁) ⊓ U := (sup_inf_left_eq_of_isCompl hUV (h𝒜 A₁ h₁).1 (hφ A₁ h₁).1).symm
        _ = (A₂ ⊔ φ A₂) ⊓ U := by rw [heq]
        _ = A₂ := sup_inf_left_eq_of_isCompl hUV (h𝒜 A₂ h₂).1 (hφ A₂ h₂).1
    have hd := hinter _ ⟨A₁, h₁, rfl⟩ _ ⟨A₂, h₂, rfl⟩ hneS
    rwa [finrank_sup_inf_sup_eq_of_isCompl hUV (h𝒜 A₁ h₁).1 (h𝒜 A₂ h₂).1
      (hφ A₁ h₁).1 (hφ A₂ h₂).1] at hd
  · rintro _ ⟨A₁, h₁, rfl⟩ _ ⟨A₂, h₂, rfl⟩ hneS
    have hneA : A₁ ≠ A₂ := fun heq ↦ hneS (by rw [heq])
    rw [finrank_sup_inf_sup_eq_of_isCompl hUV (h𝒜 A₁ h₁).1 (h𝒜 A₂ h₂).1
      (hφ A₁ h₁).1 (hφ A₂ h₂).1]
    exact h A₁ h₁ A₂ h₂ hneA

end DirectSumConstruction

/-! ### 2. Beutelspacher's Partial Spread Theorem -/

section BeutelspacherPartialSpread

/-- **Beutelspacher's partial spread theorem**: for any
finite field `F` of cardinality `q := Nat.card F`, any finite-dimensional `F`-vector space `V` of
dimension `n`, and any `1 ≤ m ≤ n` with remainder `r := n % m`, `V` contains a partial
`m`-spread (`Projectivization.IsPartialSpread m P`) of exact cardinality
`(q ^ n - q ^ (m + r)) / (q ^ m - 1) + 1`. -/
theorem exists_isPartialSpread_beutelspacher_card_eq (F V : Type*) [Field F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {n m : ℕ}
    (hn : Module.finrank F V = n) (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    ∃ P : Set (Submodule F V),
      Projectivization.IsPartialSpread m P ∧
        P.ncard = (Nat.card F ^ n - Nat.card F ^ (m + n % m)) / (Nat.card F ^ m - 1) + 1 := by
  have _ : Fintype F := Fintype.ofFinite F
  let q := Nat.card F
  have hq : 1 < q := Finite.one_lt_card
  rcases lt_or_ge n (2 * m) with hlt | hge
  · have hm_top : m ≤ Module.finrank F (⊤ : Submodule F V) := by simpa [hn] using hmn
    obtain ⟨W, -, hW⟩ := Submodule.exists_le_and_finrank_eq (⊤ : Submodule F V) hm_top
    have hmod : n % m = n - m := by
      have hdvd : n / m = 1 := by
        refine Nat.div_eq_of_lt_le ?_ ?_
        · simpa [one_mul] using hmn
        · simpa [two_mul] using hlt
      have hdiv := Nat.div_add_mod n m
      rw [hdvd, mul_one] at hdiv
      omega
    have hsub : q ^ n - q ^ (m + n % m) = 0 := by
      rw [hmod, Nat.add_sub_cancel' hmn, Nat.sub_self]
    refine ⟨{W}, ⟨fun U hU ↦ ?_, Set.pairwise_singleton _ _⟩, ?_⟩
    · rw [Set.mem_singleton_iff.mp hU, hW]
    · rw [Set.ncard_singleton, hsub, Nat.zero_div, zero_add]
  · let a := n / m
    let r := n % m
    have ha2 : 2 ≤ a := Nat.le_div_iff_mul_le (by omega) |>.mpr hge
    have hn_eq : n = a * m + r := by rw [mul_comm]; exact (Nat.div_add_mod n m).symm
    obtain ⟨S, hS, hcard⟩ :=
      Projectivization.exists_isPartialSpread_beutelspacher F hm1 ha2 hn_eq
    have hq_eq : Fintype.card F = q := (Nat.card_eq_fintype_card (α := F)).symm
    rw [hq_eq] at hcard
    have hexp : (m + r) + (a - 1) * m = n := by
      have ha1 : (a - 1) * m + m = a * m := by
        calc (a - 1) * m + m = (a - 1 + 1) * m := by ring
          _ = a * m := by rw [Nat.sub_add_cancel (by omega)]
      omega
    have hmul_rhs : q ^ (m + r) * (q ^ ((a - 1) * m) - 1) = q ^ n - q ^ (m + r) := by
      rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, hexp]
    rw [hmul_rhs] at hcard
    have hqm_pos : 0 < q ^ m - 1 := Nat.sub_pos_of_lt (one_lt_pow₀ hq (by omega))
    have hS_pos : 1 ≤ S.ncard := by
      by_contra h0
      have hS0 : S.ncard = 0 := by omega
      rw [hS0, zero_mul] at hcard
      omega
    have hsub_mul : (S.ncard - 1) * (q ^ m - 1) = q ^ n - q ^ (m + r) := by
      have h1 : S.ncard * (q ^ m - 1) = (S.ncard - 1) * (q ^ m - 1) + (q ^ m - 1) := by
        calc S.ncard * (q ^ m - 1) = (S.ncard - 1 + 1) * (q ^ m - 1) := by
              rw [Nat.sub_add_cancel hS_pos]
          _ = (S.ncard - 1) * (q ^ m - 1) + (q ^ m - 1) := by ring
      omega
    have hS_card : S.ncard = (q ^ n - q ^ (m + r)) / (q ^ m - 1) + 1 := by
      rw [← hsub_mul, Nat.mul_div_cancel _ hqm_pos, Nat.sub_add_cancel hS_pos]
    let e : (Fin n → F) ≃ₗ[F] V :=
      LinearEquiv.ofFinrankEq (Fin n → F) V (by rw [Module.finrank_fin_fun, hn])
    refine ⟨(Submodule.map e.toLinearMap) '' S, hS.map e, ?_⟩
    rw [Projectivization.ncard_image_map_linearEquiv, hS_card]

/-- When `m ∣ n` (`1 ≤ m ≤ n`), any partial `m`-spread attaining Beutelspacher's bound has
exact cardinality `(q ^ n - 1) / (q ^ m - 1)` and is a complete `m`-spread of `V`. -/
theorem isSpread_of_isPartialSpread_beutelspacher_of_dvd {F V : Type*} [Field F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {n m : ℕ}
    (hn : Module.finrank F V = n) (hm1 : 1 ≤ m) (hmn : m ≤ n) (hdvd : m ∣ n)
    {P : Set (Submodule F V)} (hP : Projectivization.IsPartialSpread m P)
    (hcard : P.ncard =
      (Nat.card F ^ n - Nat.card F ^ (m + n % m)) / (Nat.card F ^ m - 1) + 1) :
    P.ncard = (Nat.card F ^ n - 1) / (Nat.card F ^ m - 1) ∧ Projectivization.IsSpread m P := by
  have _ : Fintype F := Fintype.ofFinite F
  let q := Nat.card F
  have hq : 1 < q := Finite.one_lt_card
  have hrem : n % m = 0 := Nat.mod_eq_zero_of_dvd hdvd
  have hqm_pos : 0 < q ^ m - 1 := Nat.sub_pos_of_lt (one_lt_pow₀ hq (by omega))
  have hle_pow : q ^ m ≤ q ^ n := Nat.pow_le_pow_right (by omega) hmn
  have h1_le_qm : 1 ≤ q ^ m := Nat.one_le_pow m q (by omega)
  have h1_le_qn : 1 ≤ q ^ n := Nat.one_le_pow n q (by omega)
  have hpow_dvd : q ^ m - 1 ∣ q ^ n - 1 := by
    rcases hdvd with ⟨a, rfl⟩
    simpa [pow_mul] using Nat.sub_one_dvd_pow_sub_one (q ^ m) a
  rcases hpow_dvd with ⟨c, hc⟩
  have hc_ge : 1 ≤ c := by
    by_contra h0
    have hc0 : c = 0 := by omega
    rw [hc0, mul_zero] at hc
    have hqn1 : 1 < q ^ n := one_lt_pow₀ hq (by omega)
    omega
  have hsub_eq : q ^ n - q ^ m = (c - 1) * (q ^ m - 1) := by
    have hdiff : (q ^ m - 1) * c - (q ^ m - 1) = (c - 1) * (q ^ m - 1) := by
      have hmul : (q ^ m - 1) * c = (c - 1) * (q ^ m - 1) + (q ^ m - 1) := by
        calc (q ^ m - 1) * c = c * (q ^ m - 1) := mul_comm _ _
          _ = (c - 1 + 1) * (q ^ m - 1) := by rw [Nat.sub_add_cancel hc_ge]
          _ = (c - 1) * (q ^ m - 1) + (q ^ m - 1) := by ring
      rw [hmul, Nat.add_sub_cancel]
    have hq_diff : q ^ n - q ^ m = (q ^ n - 1) - (q ^ m - 1) := by omega
    rw [hq_diff, hc, hdiff]
  have hcard_eq : P.ncard = (q ^ n - 1) / (q ^ m - 1) := by
    rw [hcard, hrem, add_zero]
    change (q ^ n - q ^ m) / (q ^ m - 1) + 1 = (q ^ n - 1) / (q ^ m - 1)
    rw [hsub_eq, Nat.mul_div_cancel _ hqm_pos, hc, mul_comm, Nat.mul_div_cancel _ hqm_pos,
      Nat.sub_add_cancel hc_ge]
  refine ⟨hcard_eq, ?_⟩
  rw [Projectivization.isSpread_iff_ncard_mul_eq hP, hn, ← Nat.card_eq_fintype_card]
  change P.ncard * (q ^ m - 1) = q ^ n - 1
  rw [hcard_eq, hc, mul_comm (q ^ m - 1) c, Nat.mul_div_cancel _ hqm_pos, mul_comm]

/-- When `m ∣ n` (`1 ≤ m ≤ n`), Beutelspacher's construction recovers a complete `m`-spread
of `V` of cardinality `(q ^ n - 1) / (q ^ m - 1)`. -/
theorem exists_isSpread_beutelspacher_card_eq_of_dvd (F V : Type*) [Field F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {n m : ℕ}
    (hn : Module.finrank F V = n) (hm1 : 1 ≤ m) (hmn : m ≤ n) (hdvd : m ∣ n) :
    ∃ P : Set (Submodule F V),
      Projectivization.IsSpread m P ∧
        P.ncard = (Nat.card F ^ n - 1) / (Nat.card F ^ m - 1) := by
  obtain ⟨P, hP, hcard⟩ := exists_isPartialSpread_beutelspacher_card_eq F V hn hm1 hmn
  obtain ⟨hcard_eq, hsp⟩ :=
    isSpread_of_isPartialSpread_beutelspacher_of_dvd hn hm1 hmn hdvd hP hcard
  exact ⟨P, hsp, hcard_eq⟩

end BeutelspacherPartialSpread

/-! ### 3. Sufficient Conditions via Partial Spreads and Graph-Power Colorings -/

section SufficientConditions

private lemma finite_submodule_aux {F V : Type*} [Field F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] :
    Finite (Submodule F V) := by
  have _ : Finite V := Module.finite_of_finite F
  exact Finite.of_injective (SetLike.coe : Submodule F V → Set V) SetLike.coe_injective

private lemma chromaticNumber_ne_top_of_finite {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.chromaticNumber ≠ ⊤ := by
  let _ : Fintype V := Fintype.ofFinite V
  have hcol : G.Colorable (Fintype.card V) :=
    ⟨SimpleGraph.Coloring.mk (Fintype.equivFin V)
      fun hadj heq ↦ hadj.ne ((Fintype.equivFin V).injective heq)⟩
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) hcol.chromaticNumber_le

/-- **Induced-subgraph coloring sufficiency**: if `U` and `V'`
are complementary subspaces of `V`, `ℓ ≤ k`, `t + 1 ≤ ℓ`, `𝒜` is an optimal constant-dimension
`ℓ` subspace code in `U` of minimum distance `2 * (ℓ - t)`, and `P` is a partial
`(k - ℓ)`-spread (`Projectivization.IsPartialSpread (k - ℓ) P`) in `V'` with size at least the
chromatic number of the induced subgraph `J_q(U, ℓ)^{k - t - 1}[𝒜]`, then
`maxLTIntersectingCardWith F V k U ℓ t = maxCodeCard F U ℓ (2 * (ℓ - t))`. -/
theorem maxLTIntersectingCardWith_eq_maxCodeCard_of_induce_chromaticNumber_le
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {k ℓ t : ℕ} {U V' : Submodule F V} (hUV : IsCompl U V') (hℓk : ℓ ≤ k) (htl : t + 1 ≤ ℓ)
    {𝒜 : Set (Submodule F U)} (h𝒜_dim : IsConstantDimCode ℓ 𝒜)
    (h𝒜_dist : IsMinDistCode (2 * (ℓ - t)) 𝒜)
    (h𝒜_card : 𝒜.ncard = maxCodeCard F U ℓ (2 * (ℓ - t)))
    {P : Set (Submodule F V')} (hP : Projectivization.IsPartialSpread (k - ℓ) P)
    (hχ : (((SimpleGraph.grassmannGraph F U ℓ).graphPower (k - t - 1)).induce
      {A : {W : Submodule F U // Module.finrank F W = ℓ} | A.1 ∈ 𝒜}).chromaticNumber ≤
        (P.ncard : ℕ∞)) :
    maxLTIntersectingCardWith F V k U ℓ t = maxCodeCard F U ℓ (2 * (ℓ - t)) := by
  classical
  refine le_antisymm (maxLTIntersectingCardWith_le_maxCodeCard k U htl) ?_
  have hcol :
      (((SimpleGraph.grassmannGraph F U ℓ).graphPower (k - t - 1)).induce
        {A : {W : Submodule F U // Module.finrank F W = ℓ} | A.1 ∈ 𝒜}).Colorable P.ncard :=
    SimpleGraph.chromaticNumber_le_iff_colorable.mp hχ
  let col := hcol.some
  have _ : Finite (Submodule F V') := finite_submodule_aux
  have hP_fin : P.Finite := Set.toFinite P
  let _ : Fintype P := hP_fin.fintype
  have hcardP : Fintype.card P = P.ncard := by
    rw [← Nat.card_eq_fintype_card, Set.ncard_def]
    rfl
  let eP : Fin P.ncard ≃ P := (Fintype.equivFinOfCardEq hcardP).symm
  let liftU : Submodule F U → Submodule F V := Submodule.map U.subtype
  let liftV : Submodule F V' → Submodule F V := Submodule.map V'.subtype
  let 𝒜_V : Set (Submodule F V) := liftU '' 𝒜
  let φ : Submodule F V → Submodule F V := fun A ↦
    let A₀ : Submodule F U := A.comap U.subtype
    if hA : A₀ ∈ 𝒜 then
      liftV (eP (col ⟨⟨A₀, h𝒜_dim A₀ hA⟩, hA⟩)).1
    else ⊥
  have h𝒜V_spec : ∀ A ∈ 𝒜_V, A ≤ U ∧ Module.finrank F A = ℓ := by
    rintro _ ⟨A₀, hA₀, rfl⟩
    refine ⟨Submodule.map_subtype_le U A₀, ?_⟩
    rw [(Submodule.equivMapOfInjective U.subtype U.injective_subtype A₀).symm.finrank_eq]
    exact h𝒜_dim A₀ hA₀
  have hφ_apply : ∀ {A₀ : Submodule F U} (hA₀ : A₀ ∈ 𝒜),
      φ (liftU A₀) = liftV (eP (col ⟨⟨A₀, h𝒜_dim A₀ hA₀⟩, hA₀⟩)).1 := by
    intro A₀ hA₀
    have hcomap : (liftU A₀).comap U.subtype = A₀ :=
      Submodule.comap_map_eq_of_injective U.injective_subtype A₀
    dsimp only [φ]
    split_ifs with hnot
    · simp only [hcomap]
    · exact False.elim (hnot (hcomap.symm ▸ hA₀))
  have hφ_spec : ∀ A ∈ 𝒜_V, φ A ≤ V' ∧ Module.finrank F (φ A) = k - ℓ := by
    rintro _ ⟨A₀, hA₀, rfl⟩
    rw [hφ_apply hA₀]
    let B : Submodule F V' := (eP (col ⟨⟨A₀, h𝒜_dim A₀ hA₀⟩, hA₀⟩)).1
    have hB : B ∈ P := (eP _).2
    refine ⟨Submodule.map_subtype_le V' B, ?_⟩
    rw [(Submodule.equivMapOfInjective V'.subtype V'.injective_subtype B).symm.finrank_eq]
    exact hP.1 B hB
  have hS_lt : IsLTIntersectingSet k U ℓ t (directSumCode 𝒜_V φ) := by
    rw [isLTIntersectingSet_directSumCode_iff hUV h𝒜V_spec hφ_spec hℓk]
    rintro _ ⟨A₁, h₁, rfl⟩ _ ⟨A₂, h₂, rfl⟩ hneV
    have hneU : A₁ ≠ A₂ := fun h ↦ hneV (congrArg liftU h)
    have hinf_U : Module.finrank F ↥(liftU A₁ ⊓ liftU A₂) = Module.finrank F ↥(A₁ ⊓ A₂) := by
      rw [← Submodule.map_inf U.subtype U.injective_subtype,
        (Submodule.equivMapOfInjective U.subtype U.injective_subtype (A₁ ⊓ A₂)).symm.finrank_eq]
    rw [hφ_apply h₁, hφ_apply h₂, hinf_U]
    let B₁ : P := eP (col ⟨⟨A₁, h𝒜_dim A₁ h₁⟩, h₁⟩)
    let B₂ : P := eP (col ⟨⟨A₂, h𝒜_dim A₂ h₂⟩, h₂⟩)
    by_cases hB : B₁.1 = B₂.1
    · have hcol_eq : col ⟨⟨A₁, h𝒜_dim A₁ h₁⟩, h₁⟩ = col ⟨⟨A₂, h𝒜_dim A₂ h₂⟩, h₂⟩ :=
        eP.injective (Subtype.ext hB)
      have hnadj : ¬ (((SimpleGraph.grassmannGraph F U ℓ).graphPower (k - t - 1)).induce
          {A : {W : Submodule F U // Module.finrank F W = ℓ} | A.1 ∈ 𝒜}).Adj
          ⟨⟨A₁, h𝒜_dim A₁ h₁⟩, h₁⟩ ⟨⟨A₂, h𝒜_dim A₂ h₂⟩, h₂⟩ :=
        fun hadj ↦ col.valid hadj hcol_eq
      change ¬ ((SimpleGraph.grassmannGraph F U ℓ).graphPower (k - t - 1)).Adj
        ⟨A₁, h𝒜_dim A₁ h₁⟩ ⟨A₂, h𝒜_dim A₂ h₂⟩ at hnadj
      rw [SimpleGraph.graphPower_grassmannGraph_adj_iff] at hnadj
      have hne_v : (⟨A₁, h𝒜_dim A₁ h₁⟩ : {W : Submodule F U // Module.finrank F W = ℓ}) ≠
          ⟨A₂, h𝒜_dim A₂ h₂⟩ := fun h ↦ hneU (congrArg Subtype.val h)
      have hlt_dim : Module.finrank F ↥(A₁ ⊓ A₂) + (k - t - 1) < ℓ := by
        by_contra! hge
        exact hnadj ⟨hne_v, hge⟩
      have hinf_B : Module.finrank F ↥(liftV B₁.1 ⊓ liftV B₂.1) = k - ℓ := by
        rw [← hB, inf_idem,
          (Submodule.equivMapOfInjective V'.subtype V'.injective_subtype B₁.1).symm.finrank_eq,
          hP.1 B₁.1 B₁.2]
      change Module.finrank F ↥(A₁ ⊓ A₂) + Module.finrank F ↥(liftV B₁.1 ⊓ liftV B₂.1) ≤ t
      rw [hinf_B]
      omega
    · have hdisj : Disjoint B₁.1 B₂.1 := hP.2 B₁.2 B₂.2 hB
      have hinf_B : liftV B₁.1 ⊓ liftV B₂.1 = ⊥ := by
        rw [← Submodule.map_inf V'.subtype V'.injective_subtype, disjoint_iff.mp hdisj,
          Submodule.map_bot]
      change Module.finrank F ↥(A₁ ⊓ A₂) + Module.finrank F ↥(liftV B₁.1 ⊓ liftV B₂.1) ≤ t
      rw [hinf_B, finrank_bot, add_zero]
      exact (isMinDistCode_two_mul_sub_iff_finrank_inf_le h𝒜_dim (by omega)).mp h𝒜_dist
        A₁ h₁ A₂ h₂ hneU
  have hS_card : (directSumCode 𝒜_V φ).ncard = maxCodeCard F U ℓ (2 * (ℓ - t)) := by
    rw [ncard_directSumCode hUV (fun A hA ↦ (h𝒜V_spec A hA).1) (fun A hA ↦ (hφ_spec A hA).1),
      Set.ncard_image_of_injective 𝒜 (Submodule.map_injective_of_injective U.injective_subtype),
      h𝒜_card]
  exact hS_card ▸ hS_lt.ncard_le_maxLTIntersectingCardWith

/-- **Simple partial-spread construction**: if `U` and `V'` are
complementary subspaces of `V`, `ℓ ≤ k`, `t + 1 ≤ ℓ`, and `V'` contains a partial
`(k - ℓ)`-spread `P` (`Projectivization.IsPartialSpread (k - ℓ) P`) of size at least
`maxCodeCard F U ℓ (2 * (ℓ - t))`, then
`maxLTIntersectingCardWith F V k U ℓ t = maxCodeCard F U ℓ (2 * (ℓ - t))`. -/
theorem maxLTIntersectingCardWith_eq_maxCodeCard_of_isPartialSpread
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {k ℓ t : ℕ} {U V' : Submodule F V} (hUV : IsCompl U V') (hℓk : ℓ ≤ k) (htl : t + 1 ≤ ℓ)
    {P : Set (Submodule F V')} (hP : Projectivization.IsPartialSpread (k - ℓ) P)
    (hcard : maxCodeCard F U ℓ (2 * (ℓ - t)) ≤ P.ncard) :
    maxLTIntersectingCardWith F V k U ℓ t = maxCodeCard F U ℓ (2 * (ℓ - t)) := by
  classical
  obtain ⟨𝒜, h𝒜_dim, h𝒜_dist, h𝒜_card⟩ :=
    exists_isConstantDimCode_and_isMinDistCode_ncard_eq_maxCodeCard F U ℓ (2 * (ℓ - t))
  let S : Set {W : Submodule F U // Module.finrank F W = ℓ} := {A | A.1 ∈ 𝒜}
  have _ : Finite (Submodule F U) := finite_submodule_aux
  let _ : Fintype S := (Set.toFinite S).fintype
  have hS_card : Fintype.card S = 𝒜.ncard := by
    have _ : Fintype 𝒜 := (Set.toFinite 𝒜).fintype
    let e : S ≃ 𝒜 :=
      { toFun := fun A ↦ ⟨A.1.1, A.2⟩
        invFun := fun A ↦ ⟨⟨A.1, h𝒜_dim A.1 A.2⟩, A.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr e, ← Nat.card_eq_fintype_card, Set.ncard_def]
    rfl
  have hχ : (((SimpleGraph.grassmannGraph F U ℓ).graphPower (k - t - 1)).induce S).chromaticNumber ≤
      (P.ncard : ℕ∞) := by
    have hcol : (((SimpleGraph.grassmannGraph F U ℓ).graphPower (k - t - 1)).induce S).Colorable
        (Fintype.card S) :=
      ⟨SimpleGraph.Coloring.mk (Fintype.equivFin S)
        fun hadj heq ↦ hadj.ne ((Fintype.equivFin S).injective heq)⟩
    refine hcol.chromaticNumber_le.trans ?_
    rw [hS_card, h𝒜_card]
    exact Nat.cast_le.mpr hcard
  exact maxLTIntersectingCardWith_eq_maxCodeCard_of_induce_chromaticNumber_le
    hUV hℓk htl h𝒜_dim h𝒜_dist h𝒜_card hP hχ

private lemma exists_isCompl_of_finrank_le {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {u : ℕ} (hu : u ≤ Module.finrank F V) :
    ∃ (U V' : Submodule F V),
      IsCompl U V' ∧ Module.finrank F U = u ∧ Module.finrank F V' = Module.finrank F V - u := by
  have hu_top : u ≤ Module.finrank F (⊤ : Submodule F V) := by simpa using hu
  obtain ⟨U, -, hU⟩ := Submodule.exists_le_and_finrank_eq (⊤ : Submodule F V) hu_top
  obtain ⟨V', hUV⟩ := Submodule.exists_isCompl U
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq U V'
  rw [hUV.sup_eq_top, hUV.inf_eq_bot, finrank_top, finrank_bot, add_zero, hU] at hmod
  exact ⟨U, V', hUV, hU, by omega⟩

/-- **Simple partial-spread construction** for
`maxLTIntersectingCard`: if `u ≤ Module.finrank F V`, `ℓ ≤ k`, `t + 1 ≤ ℓ`, and a space `W` of
dimension `Module.finrank F V - u` contains a partial `(k - ℓ)`-spread `P` of size at least
`maxCodeCard F (Fin u → F) ℓ (2 * (ℓ - t))`, then
`maxLTIntersectingCard F V k u ℓ t = maxCodeCard F (Fin u → F) ℓ (2 * (ℓ - t))`. -/
theorem maxLTIntersectingCard_eq_maxCodeCard_of_isPartialSpread
    {F V W : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W] {k u ℓ t : ℕ}
    (hu : u ≤ Module.finrank F V) (hℓk : ℓ ≤ k) (htl : t + 1 ≤ ℓ)
    (hW : Module.finrank F W = Module.finrank F V - u) {P : Set (Submodule F W)}
    (hP : Projectivization.IsPartialSpread (k - ℓ) P)
    (hcard : maxCodeCard F (Fin u → F) ℓ (2 * (ℓ - t)) ≤ P.ncard) :
    maxLTIntersectingCard F V k u ℓ t = maxCodeCard F (Fin u → F) ℓ (2 * (ℓ - t)) := by
  obtain ⟨U, V', hUV, hU_dim, hV'_dim⟩ := exists_isCompl_of_finrank_le hu
  let e : W ≃ₗ[F] V' := LinearEquiv.ofFinrankEq W V' (hW.trans hV'_dim.symm)
  let P' : Set (Submodule F V') := (Submodule.map e.toLinearMap) '' P
  have hP' : Projectivization.IsPartialSpread (k - ℓ) P' := hP.map e
  have hcardU : maxCodeCard F U ℓ (2 * (ℓ - t)) ≤ P'.ncard := by
    rw [Projectivization.ncard_image_map_linearEquiv,
      maxCodeCard_eq_of_card_eq_of_finrank_eq (F₁ := F) (V₁ := U) (F₂ := F) (V₂ := Fin u → F)
        rfl (by rw [hU_dim, Module.finrank_fin_fun]) ℓ (2 * (ℓ - t))]
    exact hcard
  rw [maxLTIntersectingCard_eq_maxLTIntersectingCardWith hU_dim,
    maxLTIntersectingCardWith_eq_maxCodeCard_of_isPartialSpread hUV hℓk htl hP' hcardU]
  exact maxCodeCard_eq_of_card_eq_of_finrank_eq (F₁ := F) (V₁ := U) (F₂ := F) (V₂ := Fin u → F)
    rfl (by rw [hU_dim, Module.finrank_fin_fun]) ℓ (2 * (ℓ - t))

/-- **Graph-power coloring sufficiency**: if `U` and `V'` are
complementary subspaces of `V`, `ℓ ≤ k`, `t + 1 ≤ ℓ`, and `V'` contains a partial
`(k - ℓ)`-spread `P` with
`((SimpleGraph.grassmannGraph F U ℓ).graphPower (k - t - 1)).chromaticNumber ≤ P.ncard`, then
`maxLTIntersectingCardWith F V k U ℓ t = maxCodeCard F U ℓ (2 * (ℓ - t))`. -/
theorem maxLTIntersectingCardWith_eq_maxCodeCard_of_chromaticNumber_le
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {k ℓ t : ℕ} {U V' : Submodule F V} (hUV : IsCompl U V') (hℓk : ℓ ≤ k) (htl : t + 1 ≤ ℓ)
    {P : Set (Submodule F V')} (hP : Projectivization.IsPartialSpread (k - ℓ) P)
    (hχ : ((SimpleGraph.grassmannGraph F U ℓ).graphPower (k - t - 1)).chromaticNumber ≤
      (P.ncard : ℕ∞)) :
    maxLTIntersectingCardWith F V k U ℓ t = maxCodeCard F U ℓ (2 * (ℓ - t)) := by
  obtain ⟨𝒜, h𝒜_dim, h𝒜_dist, h𝒜_card⟩ :=
    exists_isConstantDimCode_and_isMinDistCode_ncard_eq_maxCodeCard F U ℓ (2 * (ℓ - t))
  have hcol := SimpleGraph.chromaticNumber_le_iff_colorable.mp hχ
  let col := hcol.some
  let S : Set {W : Submodule F U // Module.finrank F W = ℓ} := {A | A.1 ∈ 𝒜}
  have hcol_ind :
      (((SimpleGraph.grassmannGraph F U ℓ).graphPower (k - t - 1)).induce S).Colorable P.ncard :=
    ⟨SimpleGraph.Coloring.mk (fun A ↦ col A.1) fun hadj ↦ col.valid hadj⟩
  exact maxLTIntersectingCardWith_eq_maxCodeCard_of_induce_chromaticNumber_le
    hUV hℓk htl h𝒜_dim h𝒜_dist h𝒜_card hP hcol_ind.chromaticNumber_le

/-- **Graph-power coloring sufficiency** for
`maxLTIntersectingCard`: if `u ≤ Module.finrank F V`, `ℓ ≤ k`, `t + 1 ≤ ℓ`, and a space `W` of
dimension `Module.finrank F V - u` contains a partial `(k - ℓ)`-spread `P` with
`((SimpleGraph.grassmannGraph F (Fin u → F) ℓ).graphPower (k - t - 1)).chromaticNumber ≤ P.ncard`,
then `maxLTIntersectingCard F V k u ℓ t = maxCodeCard F (Fin u → F) ℓ (2 * (ℓ - t))`. -/
theorem maxLTIntersectingCard_eq_maxCodeCard_of_chromaticNumber_le
    {F V W : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W] {k u ℓ t : ℕ}
    (hu : u ≤ Module.finrank F V) (hℓk : ℓ ≤ k) (htl : t + 1 ≤ ℓ)
    (hW : Module.finrank F W = Module.finrank F V - u) {P : Set (Submodule F W)}
    (hP : Projectivization.IsPartialSpread (k - ℓ) P)
    (hχ :
      ((SimpleGraph.grassmannGraph F (Fin u → F) ℓ).graphPower (k - t - 1)).chromaticNumber ≤
        (P.ncard : ℕ∞)) :
    maxLTIntersectingCard F V k u ℓ t = maxCodeCard F (Fin u → F) ℓ (2 * (ℓ - t)) := by
  obtain ⟨U, V', hUV, hU_dim, hV'_dim⟩ := exists_isCompl_of_finrank_le hu
  let eU : (Fin u → F) ≃ₗ[F] U :=
    LinearEquiv.ofFinrankEq (Fin u → F) U (by rw [Module.finrank_fin_fun, hU_dim])
  let iso :
      (SimpleGraph.grassmannGraph F (Fin u → F) ℓ).graphPower (k - t - 1) ≃g
        (SimpleGraph.grassmannGraph F U ℓ).graphPower (k - t - 1) :=
    (eU.grassmannGraphIso ℓ).graphPower (k - t - 1)
  let eV : W ≃ₗ[F] V' := LinearEquiv.ofFinrankEq W V' (hW.trans hV'_dim.symm)
  let P' : Set (Submodule F V') := (Submodule.map eV.toLinearMap) '' P
  have hP' : Projectivization.IsPartialSpread (k - ℓ) P' := hP.map eV
  have hχU :
      ((SimpleGraph.grassmannGraph F U ℓ).graphPower (k - t - 1)).chromaticNumber ≤
        (P'.ncard : ℕ∞) := by
    rw [← SimpleGraph.chromaticNumber_congr iso, Projectivization.ncard_image_map_linearEquiv]
    exact hχ
  rw [maxLTIntersectingCard_eq_maxLTIntersectingCardWith hU_dim,
    maxLTIntersectingCardWith_eq_maxCodeCard_of_chromaticNumber_le hUV hℓk htl hP' hχU]
  exact maxCodeCard_eq_of_card_eq_of_finrank_eq rfl
    (by rw [hU_dim, Module.finrank_fin_fun]) ℓ (2 * (ℓ - t))

/-- **Beutelspacher partial-spread chromatic criterion**:
if `Module.finrank F V = n`, `u ≤ n`, `ℓ + 1 ≤ k`, `t + 1 ≤ ℓ`, `k - ℓ ≤ n - u`, and
`χ(J_q(u, ℓ)^{k - t - 1}) ≤ (q^{n - u} - q^{k - ℓ + r}) / (q^{k - ℓ} - 1) + 1` where
`r = (n - u) % (k - ℓ)`, then
`maxLTIntersectingCard F V k u ℓ t = maxCodeCard F (Fin u → F) ℓ (2 * (ℓ - t))`. -/
theorem maxLTIntersectingCard_eq_maxCodeCard_of_chromaticNumber_le_beutelspacher
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {n k u ℓ t : ℕ} (hn : Module.finrank F V = n) (hu : u ≤ n) (hℓk : ℓ + 1 ≤ k)
    (htl : t + 1 ≤ ℓ) (hkℓ : k - ℓ ≤ n - u)
    (hχ :
      ((SimpleGraph.grassmannGraph F (Fin u → F) ℓ).graphPower (k - t - 1)).chromaticNumber ≤
        (((Nat.card F ^ (n - u) -
              Nat.card F ^ (k - ℓ + (n - u) % (k - ℓ))) /
            (Nat.card F ^ (k - ℓ) - 1) + 1 : ℕ) : ℕ∞)) :
    maxLTIntersectingCard F V k u ℓ t = maxCodeCard F (Fin u → F) ℓ (2 * (ℓ - t)) := by
  obtain ⟨P, hP, hcard⟩ := exists_isPartialSpread_beutelspacher_card_eq
    F (Fin (n - u) → F) (Module.finrank_fin_fun F) (by omega : 1 ≤ k - ℓ) hkℓ
  rw [← hcard] at hχ
  exact maxLTIntersectingCard_eq_maxCodeCard_of_chromaticNumber_le
    (hn ▸ hu) (by omega) htl (by rw [Module.finrank_fin_fun, hn]) hP hχ

/-- **Optimal construction for `ℓ = k - 1`, `t = k - 2`**: if `2 ≤ k`, `1 ≤ u`,
`2 * u ≤ n`, and `Module.finrank F V = n`, then
`maxLTIntersectingCard F V k u (k - 1) (k - 2) = qBinom (Nat.card F) u (k - 1)`. -/
theorem maxLTIntersectingCard_eq_qBinom_of_ell_eq_sub_one
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    {n k u : ℕ} (hk : 2 ≤ k) (hu : 1 ≤ u) (h2u : 2 * u ≤ n) (hn : Module.finrank F V = n) :
    maxLTIntersectingCard F V k u (k - 1) (k - 2) = qBinom (Nat.card F) u (k - 1) := by
  have _ : FiniteDimensional F V := Module.finite_of_finrank_pos (by omega)
  rcases lt_or_ge u (k - 1) with hlt | hle
  · rw [qBinom_eq_zero_of_lt (Nat.card F) hlt]
    refine le_antisymm ?_ (Nat.zero_le _)
    have hle_max := maxLTIntersectingCard_le_maxCodeCard (F := F) (V := V) k u
      (ℓ := k - 1) (t := k - 2) (by omega)
    rwa [maxCodeCard_eq_zero_of_lt F (Fin u → F) (by rw [Module.finrank_fin_fun]; exact hlt) _]
      at hle_max
  · let P : Set (Submodule F (Fin (n - u) → F)) :=
      {L : Submodule F (Fin (n - u) → F) | Module.finrank F L = 1}
    have hP : Projectivization.IsPartialSpread (k - (k - 1)) P := by
      rw [show k - (k - 1) = 1 by omega]
      refine ⟨fun L hL ↦ hL, fun L₁ h₁ L₂ h₂ hne ↦ ?_⟩
      rw [Submodule.disjoint_def]
      intro v hv₁ hv₂
      by_contra hv0
      have hspan₁ : Submodule.span F {v} = L₁ :=
        Submodule.eq_of_le_of_finrank_eq
          (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv₁))
          (by rw [finrank_span_singleton hv0, h₁])
      have hspan₂ : Submodule.span F {v} = L₂ :=
        Submodule.eq_of_le_of_finrank_eq
          (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv₂))
          (by rw [finrank_span_singleton hv0, h₂])
      exact hne (hspan₁.symm.trans hspan₂)
    have hP_card : P.ncard = qBinom (Nat.card F) (n - u) 1 := by
      have hnat := Submodule.natCard_finrank_eq (F := F) (V := Fin (n - u) → F) 1
      rw [Module.finrank_fin_fun] at hnat
      rw [← Nat.card_coe_set_eq]
      exact hnat
    have hqbin_le : qBinom (Nat.card F) u 1 ≤ qBinom (Nat.card F) (n - u) 1 := by
      rw [qBinom_one_right, qBinom_one_right]
      exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega : u ≤ n - u))
    have hχ :
        ((SimpleGraph.grassmannGraph F (Fin u → F) (k - 1)).graphPower
          (k - (k - 2) - 1)).chromaticNumber ≤ (P.ncard : ℕ∞) := by
      rw [show k - (k - 2) - 1 = 1 by omega, SimpleGraph.graphPower_one, hP_card]
      refine (chromaticNumber_grassmannGraph_le_qBinom_one_of_finrank_eq F (Fin u → F)
        (Module.finrank_fin_fun F) (by omega) hle).trans ?_
      exact Nat.cast_le.mpr hqbin_le
    have hmain := maxLTIntersectingCard_eq_maxCodeCard_of_chromaticNumber_le
      (F := F) (V := V) (W := Fin (n - u) → F) (k := k) (u := u) (ℓ := k - 1) (t := k - 2)
      (by omega) (by omega) (by omega) (by rw [Module.finrank_fin_fun, hn]) hP hχ
    have htwo : 2 * ((k - 1) - (k - 2)) = 2 := by omega
    rw [hmain, htwo, maxCodeCard_eq_qBinom_of_le_two F (Fin u → F) (k - 1) le_rfl,
      Module.finrank_fin_fun]

/-- **Asymptotic sufficient condition for general `ℓ`**:
for fixed `n, k, u, ℓ, t : ℕ` with `1 ≤ ℓ`, `ℓ + 1 ≤ k`, `t + 1 ≤ ℓ`, `u ≤ n`,
`k - t - 1 < min ℓ (u - ℓ)`, and `(k - t - 1) * max (u - ℓ) ℓ < n - u - (k - ℓ)`, there exists
`Q : ℕ` such that for every finite field `F` of size at least `Q` and every `n`-dimensional
`F`-vector space `V`,
`maxLTIntersectingCard F V k u ℓ t = maxCodeCard F (Fin u → F) ℓ (2 * (ℓ - t))`. -/
theorem exists_maxLTIntersectingCard_eq_maxCodeCard_of_lt {n k u ℓ t : ℕ}
    (hℓ1 : 1 ≤ ℓ) (hℓk : ℓ + 1 ≤ k) (htl : t + 1 ≤ ℓ) (hun : u ≤ n)
    (hnc : k - t - 1 < min ℓ (u - ℓ))
    (hlt : (k - t - 1) * max (u - ℓ) ℓ < n - u - (k - ℓ)) :
    ∃ Q : ℕ, ∀ (F V : Type*) [Field F] [Finite F] [AddCommGroup V] [Module F V],
      Q ≤ Nat.card F → Module.finrank F V = n →
      maxLTIntersectingCard F V k u ℓ t = maxCodeCard F (Fin u → F) ℓ (2 * (ℓ - t)) := by
  let s := k - t - 1
  have h1_le_k : 1 ≤ k := hℓ1.trans (Nat.le_of_succ_le hℓk)
  have hs1 : 1 ≤ s := by dsimp [s]; omega
  have hℓ2 : 2 ≤ ℓ := by
    have := lt_of_le_of_lt hs1 (lt_of_lt_of_le hnc (min_le_left _ _))
    omega
  have hmax2 : 2 ≤ max (u - ℓ) ℓ := hℓ2.trans (le_max_right _ _)
  have hkm_le_s : k - ℓ ≤ k - t - 1 := by omega
  have h2km_le_nu : 2 * (k - ℓ) ≤ n - u := by
    have h1 : (k - ℓ) * 2 ≤ (k - t - 1) * max (u - ℓ) ℓ := Nat.mul_le_mul hkm_le_s hmax2
    omega
  have hkm_le_nu : k - ℓ ≤ n - u := by omega
  obtain ⟨c₁, c₂, hc₁, hc₁₂, htheta⟩ :=
    chromaticNumber_grassmannGraph_graphPower_asymptotic_theta (n := u) (k := ℓ) (s := s)
      hs1 hnc
  refine ⟨max 2 ⌈c₂⌉₊, fun F V _ _ _ _ hQ hn ↦ ?_⟩
  have hn_pos : 0 < n := by
    have : 0 ≤ s * max (u - ℓ) ℓ := Nat.zero_le _
    omega
  have _ : FiniteDimensional F V := Module.finite_of_finrank_pos (hn ▸ hn_pos)
  let q := Nat.card F
  have hq2 : 2 ≤ q := (le_max_left 2 ⌈c₂⌉₊).trans hQ
  have hqc₂ : c₂ ≤ (q : ℝ) :=
    (Nat.le_ceil c₂).trans (by exact_mod_cast (le_max_right 2 ⌈c₂⌉₊).trans hQ)
  have hq_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg _
  have h1_le_q : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
  have hχ_theta := (htheta F (Fin u → F) (Module.finrank_fin_fun F)).2
  have hmax_eq : max ℓ (u - ℓ) = max (u - ℓ) ℓ := max_comm _ _
  rw [hmax_eq] at hχ_theta
  have hexp_le : s * max (u - ℓ) ℓ + 1 ≤ n - u - (k - ℓ) := hlt
  have hχ_pow :
      (((SimpleGraph.grassmannGraph F (Fin u → F) ℓ).graphPower s).chromaticNumber.toNat : ℝ) ≤
        (q : ℝ) ^ (n - u - (k - ℓ)) := by
    calc (((SimpleGraph.grassmannGraph F (Fin u → F) ℓ).graphPower s).chromaticNumber.toNat : ℝ)
        ≤ c₂ * (q : ℝ) ^ (s * max (u - ℓ) ℓ) := hχ_theta
      _ ≤ (q : ℝ) * (q : ℝ) ^ (s * max (u - ℓ) ℓ) :=
          mul_le_mul_of_nonneg_right hqc₂ (pow_nonneg hq_nn _)
      _ = (q : ℝ) ^ (s * max (u - ℓ) ℓ + 1) := by rw [pow_succ']
      _ ≤ (q : ℝ) ^ (n - u - (k - ℓ)) := pow_le_pow_right₀ h1_le_q hexp_le
  have hχ_nat :
      ((SimpleGraph.grassmannGraph F (Fin u → F) ℓ).graphPower s).chromaticNumber.toNat ≤
        q ^ (n - u - (k - ℓ)) := by
    exact_mod_cast hχ_pow
  have _ : Finite {W : Submodule F (Fin u → F) // Module.finrank F W = ℓ} := by
    have _ : Finite (Submodule F (Fin u → F)) := finite_submodule_aux
    exact Subtype.finite
  have hχ_ne_top :
      ((SimpleGraph.grassmannGraph F (Fin u → F) ℓ).graphPower s).chromaticNumber ≠ ⊤ :=
    chromaticNumber_ne_top_of_finite _
  have hχ_enat :
      ((SimpleGraph.grassmannGraph F (Fin u → F) ℓ).graphPower s).chromaticNumber ≤
        (q ^ (n - u - (k - ℓ)) : ℕ) := by
    rw [← ENat.natCast_toNat hχ_ne_top]
    exact Nat.cast_le.mpr hχ_nat
  have _ : Fintype F := Fintype.ofFinite F
  obtain ⟨P, hP, hP_pow⟩ :=
    Projectivization.exists_isPartialSpread_pow_sub_add_one F (n := n - u) (r := k - ℓ)
      (by omega) h2km_le_nu
  have hpow_le_P : q ^ (n - u - (k - ℓ)) ≤ P.ncard := by
    rw [← Nat.card_eq_fintype_card] at hP_pow
    dsimp only [q]
    omega
  exact maxLTIntersectingCard_eq_maxCodeCard_of_chromaticNumber_le
    (hn ▸ hun) (by omega) htl (by rw [Module.finrank_fin_fun, hn]) hP
    (hχ_enat.trans (Nat.cast_le.mpr hpow_le_P))

end SufficientConditions

/-! ### 4. Complete-Power Reductions, Parameter Equivalences, and Concrete Witnesses -/

section CompleteCaseAndEquivalences

/-- In the complete regime `min ℓ (Module.finrank F U - ℓ) ≤ k - t - 1`, the distance power
`J_q(U, ℓ)^{k - t - 1}` is the complete graph, so its chromatic number equals
`qBinom (Nat.card F) (Module.finrank F U) ℓ`. -/
theorem chromaticNumber_grassmannGraph_graphPower_of_le
    {F U : Type*} [Field F] [Finite F] [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    {k ℓ t : ℕ} (hle : min ℓ (Module.finrank F U - ℓ) ≤ k - t - 1) :
    ((SimpleGraph.grassmannGraph F U ℓ).graphPower (k - t - 1)).chromaticNumber =
      (qBinom (Nat.card F) (Module.finrank F U) ℓ : ℕ) := by
  classical
  have _ : Finite (Submodule F U) := finite_submodule_aux
  let _ : Fintype {W : Submodule F U // Module.finrank F W = ℓ} := Fintype.ofFinite _
  rw [SimpleGraph.graphPower_grassmannGraph_eq_top_of_le hle, SimpleGraph.chromaticNumber_top,
    ← Nat.card_eq_fintype_card, Submodule.natCard_finrank_eq]

/-- In the complete regime at `t = ℓ - 1` (`1 ≤ ℓ`), the chromatic number of
`J_q(U, ℓ)^{k - (ℓ - 1) - 1}` coincides with `maxCodeCard F U ℓ (2 * (ℓ - (ℓ - 1)))`, so
the graph-coloring criterion reduces to the simple partial-spread criterion. -/
theorem chromaticNumber_grassmannGraph_graphPower_eq_maxCodeCard_of_le_of_eq_sub_one
    {F U : Type*} [Field F] [Finite F] [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    {k ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hle : min ℓ (Module.finrank F U - ℓ) ≤ k - (ℓ - 1) - 1) :
    ((SimpleGraph.grassmannGraph F U ℓ).graphPower (k - (ℓ - 1) - 1)).chromaticNumber =
      (maxCodeCard F U ℓ (2 * (ℓ - (ℓ - 1))) : ℕ) := by
  rw [chromaticNumber_grassmannGraph_graphPower_of_le hle,
    show 2 * (ℓ - (ℓ - 1)) = 2 by omega, maxCodeCard_eq_qBinom_of_le_two F U ℓ le_rfl]

/-- In the complete regime `min ℓ (Module.finrank F U - ℓ) ≤ k - t - 1`, any constant-dimension `ℓ`
subspace code `𝒜` in `U` induces a complete subgraph of `J_q(U, ℓ)^{k - t - 1}` of chromatic
number `𝒜.ncard`. -/
theorem chromaticNumber_induce_grassmannGraph_graphPower_of_le
    {F U : Type*} [Field F] [Finite F] [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    {k ℓ t : ℕ} (hle : min ℓ (Module.finrank F U - ℓ) ≤ k - t - 1)
    {𝒜 : Set (Submodule F U)} (h𝒜 : IsConstantDimCode ℓ 𝒜) :
    (((SimpleGraph.grassmannGraph F U ℓ).graphPower (k - t - 1)).induce
      {A : {W : Submodule F U // Module.finrank F W = ℓ} | A.1 ∈ 𝒜}).chromaticNumber =
        (𝒜.ncard : ℕ) := by
  classical
  have _ : Finite (Submodule F U) := finite_submodule_aux
  let S : Set {W : Submodule F U // Module.finrank F W = ℓ} := {A | A.1 ∈ 𝒜}
  let _ : Fintype S := (Set.toFinite S).fintype
  have hind : ((SimpleGraph.grassmannGraph F U ℓ).graphPower (k - t - 1)).induce S = ⊤ := by
    rw [SimpleGraph.graphPower_grassmannGraph_eq_top_of_le hle]
    ext ⟨A₁, _⟩ ⟨A₂, _⟩
    simp [Subtype.ext_iff]
  have hS_card : Fintype.card S = 𝒜.ncard := by
    have _ : Fintype 𝒜 := (Set.toFinite 𝒜).fintype
    let e : S ≃ 𝒜 :=
      { toFun := fun A ↦ ⟨A.1.1, A.2⟩
        invFun := fun A ↦ ⟨⟨A.1, h𝒜 A.1 A.2⟩, A.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr e, ← Nat.card_eq_fintype_card, Set.ncard_def]
    rfl
  rw [hind, SimpleGraph.chromaticNumber_top, hS_card]

/-- In the complete regime `min ℓ (Module.finrank F U - ℓ) ≤ k - t - 1`, any optimal
constant-dimension `ℓ` code `𝒜` in `U` of minimum distance `2 * (ℓ - t)` induces a complete
subgraph of chromatic number `maxCodeCard F U ℓ (2 * (ℓ - t))`, reducing the induced-subgraph
coloring condition to the simple partial-spread condition. -/
theorem chromaticNumber_induce_grassmannGraph_graphPower_eq_maxCodeCard_of_le
    {F U : Type*} [Field F] [Finite F] [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    {k ℓ t : ℕ} (hle : min ℓ (Module.finrank F U - ℓ) ≤ k - t - 1)
    {𝒜 : Set (Submodule F U)} (h𝒜 : IsConstantDimCode ℓ 𝒜)
    (h𝒜_card : 𝒜.ncard = maxCodeCard F U ℓ (2 * (ℓ - t))) :
    (((SimpleGraph.grassmannGraph F U ℓ).graphPower (k - t - 1)).induce
      {A : {W : Submodule F U // Module.finrank F W = ℓ} | A.1 ∈ 𝒜}).chromaticNumber =
        (maxCodeCard F U ℓ (2 * (ℓ - t)) : ℕ) := by
  rw [chromaticNumber_induce_grassmannGraph_graphPower_of_le hle h𝒜, h𝒜_card]

/-- Non-complete parameter equivalence for `2 * ℓ ≤ u`:
`(k - t - 1) * max (u - ℓ) ℓ < n - u - (k - ℓ) ↔ u < ℓ + (n - k) / (k - t)` in `ℝ`. -/
theorem lt_sub_sub_iff_lt_add_div {n k u ℓ t : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓk : ℓ + 1 ≤ k)
    (htl : t + 1 ≤ ℓ) (h2ℓu : 2 * ℓ ≤ u) :
    (k - t - 1) * max (u - ℓ) ℓ < n - u - (k - ℓ) ↔
      (u : ℝ) < (ℓ : ℝ) + ((n : ℝ) - k) / ((k : ℝ) - t) := by
  have hmax : max (u - ℓ) ℓ = u - ℓ := max_eq_left (by omega)
  rw [hmax]
  have hkt_pos : (0 : ℝ) < (k : ℝ) - t := by
    have : t < k := by omega
    exact sub_pos.mpr (Nat.cast_lt.mpr this)
  by_cases hknu : u + (k - ℓ) ≤ n
  · have hun : u ≤ n := by omega
    have hknu' : k - ℓ ≤ n - u := by omega
    have hℓu : ℓ ≤ u := by omega
    have htk : t ≤ k := by omega
    have h1kt : 1 ≤ k - t := by omega
    have hℓk' : ℓ ≤ k := by omega
    have hnat : (k - t - 1) * (u - ℓ) < n - u - (k - ℓ) ↔
        (k - t) * u + k < n + ℓ * (k - t) := by
      zify [hknu', hun, hℓu, htk, h1kt, hℓk']
      constructor <;> intro h <;> nlinarith
    rw [hnat]
    have hreal : (u : ℝ) < (ℓ : ℝ) + ((n : ℝ) - k) / ((k : ℝ) - t) ↔
        ((k : ℝ) - t) * u + k < n + ℓ * ((k : ℝ) - t) := by
      rw [← sub_lt_iff_lt_add', lt_div_iff₀' hkt_pos]
      constructor <;> intro h <;> linarith
    rw [hreal]
    have heq1 : (((k - t) * u + k : ℕ) : ℝ) = ((k : ℝ) - t) * u + k := by
      push_cast [htk]; rfl
    have heq2 : ((n + ℓ * (k - t) : ℕ) : ℝ) = n + ℓ * ((k : ℝ) - t) := by
      push_cast [htk]; rfl
    rw [← Nat.cast_lt (α := ℝ), heq1, heq2]
  · have hzero : n - u - (k - ℓ) = 0 := by omega
    rw [hzero]
    constructor
    · intro h; exact absurd h (Nat.not_lt_zero _)
    · intro h
      have hkt2 : (2 : ℝ) ≤ (k : ℝ) - t := by
        have h1 : ((t + 2 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (by omega)
        push_cast at h1
        linarith
      have hnk_lt : (n : ℝ) - k < (u : ℝ) - ℓ := by
        have h1 : (n : ℝ) < (u : ℝ) + ((k - ℓ : ℕ) : ℝ) := by
          exact_mod_cast (Nat.lt_of_not_ge hknu)
        have hℓk' : ℓ ≤ k := by omega
        push_cast [hℓk'] at h1
        linarith
      have hdiv_lt : ((n : ℝ) - k) / ((k : ℝ) - t) < (u : ℝ) - ℓ := by
        have h1 : (ℓ : ℝ) < (u : ℝ) := Nat.cast_lt.mpr (by omega)
        rw [div_lt_iff₀ hkt_pos]
        nlinarith
      linarith

/-- Non-complete parameter equivalence for `u ≤ 2 * ℓ`:
`(k - t - 1) * max (u - ℓ) ℓ < n - u - (k - ℓ) ↔ u < n - (k - ℓ) - (k - t - 1) * ℓ`. -/
theorem lt_sub_sub_iff_lt_sub_sub_mul {n k u ℓ t : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓk : ℓ + 1 ≤ k)
    (htl : t + 1 ≤ ℓ) (hu2ℓ : u ≤ 2 * ℓ) :
    (k - t - 1) * max (u - ℓ) ℓ < n - u - (k - ℓ) ↔
      u < n - (k - ℓ) - (k - t - 1) * ℓ := by
  have hmax : max (u - ℓ) ℓ = ℓ := max_eq_right (by omega)
  rw [hmax]
  have hpos : 1 ≤ (k - t - 1) * ℓ := by
    have h1 : 1 ≤ k - t - 1 := by omega
    exact Nat.mul_pos h1 hℓ1
  omega

/-- Complete-range exponent equivalence for `u ≤ 2 * ℓ`:
`max (u - ℓ) ℓ * (min (u - ℓ) ℓ - (ℓ - t) + 1) < n - u - (k - ℓ) ↔
(ℓ + 1) * u < n - k + 2 * ℓ ^ 2 - ℓ * t`. -/
theorem complete_exponent_lt_iff_mul_lt {n k u ℓ t : ℕ} (hℓu : ℓ ≤ u) (hu2ℓ : u ≤ 2 * ℓ)
    (htl : t ≤ ℓ) (hdt : ℓ - t ≤ u - ℓ) (hℓk : ℓ ≤ k) (hun : u ≤ n) (hknu : k - ℓ ≤ n - u) :
    max (u - ℓ) ℓ * (min (u - ℓ) ℓ - (ℓ - t) + 1) < n - u - (k - ℓ) ↔
      (ℓ + 1) * u < n - k + 2 * ℓ ^ 2 - ℓ * t := by
  have hmax : max (u - ℓ) ℓ = ℓ := max_eq_right (by omega)
  have hmin : min (u - ℓ) ℓ = u - ℓ := min_eq_left (by omega)
  rw [hmax, hmin]
  have hkn : k ≤ n := by omega
  have hlt_sq : ℓ * t ≤ 2 * ℓ ^ 2 := by nlinarith
  have hlt_sq' : ℓ * t ≤ n - k + 2 * ℓ ^ 2 := by
    calc ℓ * t ≤ 2 * ℓ ^ 2 := hlt_sq
      _ ≤ n - k + 2 * ℓ ^ 2 := Nat.le_add_left _ _
  have hdt_sub : ℓ - t ≤ (u - ℓ : ℕ) := hdt
  rw [show u - ℓ - (ℓ - t) + 1 = (u - ℓ + 1) - (ℓ - t) by omega]
  zify [hℓu, htl, show ℓ - t ≤ u - ℓ + 1 by omega, hℓk, hknu, hun, hkn, hlt_sq']
  constructor <;> intro h <;> nlinarith

/-- Complete-range exponent equivalence for `2 * ℓ ≤ u`:
`max (u - ℓ) ℓ * (min (u - ℓ) ℓ - (ℓ - t) + 1) < n - u - (k - ℓ) ↔
u < ℓ + (n - k) / (t + 2)` in `ℝ`. -/
theorem complete_exponent_lt_iff_lt_add_div {n k u ℓ t : ℕ} (hℓ1 : 1 ≤ ℓ) (h2ℓu : 2 * ℓ ≤ u)
    (htl : t ≤ ℓ) (hℓk : ℓ ≤ k) :
    max (u - ℓ) ℓ * (min (u - ℓ) ℓ - (ℓ - t) + 1) < n - u - (k - ℓ) ↔
      (u : ℝ) < (ℓ : ℝ) + ((n : ℝ) - k) / ((t : ℝ) + 2) := by
  have hmax : max (u - ℓ) ℓ = u - ℓ := max_eq_left (by omega)
  have hmin : min (u - ℓ) ℓ = ℓ := min_eq_right (by omega)
  rw [hmax, hmin, show ℓ - (ℓ - t) + 1 = t + 1 by omega]
  have ht2_pos : (0 : ℝ) < (t : ℝ) + 2 := by positivity
  by_cases hknu : u + (k - ℓ) ≤ n
  · have hun : u ≤ n := by omega
    have hknu' : k - ℓ ≤ n - u := by omega
    have hℓu : ℓ ≤ u := by omega
    have hnat : (u - ℓ) * (t + 1) < n - u - (k - ℓ) ↔
        (t + 2) * u + k < n + ℓ * (t + 2) := by
      zify [hknu', hun, hℓu, hℓk]
      constructor <;> intro h <;> nlinarith
    rw [hnat]
    have hreal : (u : ℝ) < (ℓ : ℝ) + ((n : ℝ) - k) / ((t : ℝ) + 2) ↔
        ((t : ℝ) + 2) * u + k < n + ℓ * ((t : ℝ) + 2) := by
      rw [← sub_lt_iff_lt_add', lt_div_iff₀' ht2_pos]
      constructor <;> intro h <;> linarith
    rw [hreal]
    exact_mod_cast Iff.rfl
  · have hzero : n - u - (k - ℓ) = 0 := by omega
    rw [hzero]
    constructor
    · intro h; exact absurd h (Nat.not_lt_zero _)
    · intro h
      have hnk_lt : (n : ℝ) - k < (u : ℝ) - ℓ := by
        have h1 : (n : ℝ) < (u : ℝ) + ((k - ℓ : ℕ) : ℝ) := by
          exact_mod_cast (Nat.lt_of_not_ge hknu)
        push_cast [hℓk] at h1
        linarith
      have h1 : (ℓ : ℝ) < (u : ℝ) := Nat.cast_lt.mpr (by omega)
      have ht2_ge : (2 : ℝ) ≤ (t : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) t]
      have hdiv_lt : ((n : ℝ) - k) / ((t : ℝ) + 2) < (u : ℝ) - ℓ := by
        rw [div_lt_iff₀ ht2_pos]
        nlinarith
      linarith

end CompleteCaseAndEquivalences

/-! ### 5. Concrete Non-Degenerate Witnesses on `ZMod 2` -/

section ConcreteWitnesses

/-- Concrete optimality witness on `Fin 6 → ZMod 2` (`k = 3, u = 3 ≤ 6 / 2`):
`maxLTIntersectingCard (ZMod 2) (Fin 6 → ZMod 2) 3 3 2 1 = 7`. -/
theorem maxLTIntersectingCard_zmod_two_fin_six_three_three_two_one :
    maxLTIntersectingCard (ZMod 2) (Fin 6 → ZMod 2) 3 3 2 1 = 7 := by
  have h := maxLTIntersectingCard_eq_qBinom_of_ell_eq_sub_one
    (F := ZMod 2) (V := Fin 6 → ZMod 2) (n := 6) (k := 3) (u := 3)
    (by decide) (by decide) (by decide) (Module.finrank_fin_fun (ZMod 2))
  simpa [Nat.card_zmod, show qBinom 2 3 2 = 7 by decide] using h

/-- Concrete Beutelspacher partial-spread witness on `Fin 5 → ZMod 2` (`m = 2`):
existence of a partial `2`-spread (`Projectivization.IsPartialSpread 2 P`) of size
`(2^5 - 2^(2 + 1)) / (2^2 - 1) + 1 = 9`. -/
theorem exists_isPartialSpread_beutelspacher_zmod_two_fin_five_two :
    ∃ P : Set (Submodule (ZMod 2) (Fin 5 → ZMod 2)),
      Projectivization.IsPartialSpread 2 P ∧ P.ncard = 9 := by
  obtain ⟨P, hP, hcard⟩ := exists_isPartialSpread_beutelspacher_card_eq
    (ZMod 2) (Fin 5 → ZMod 2) (Module.finrank_fin_fun (ZMod 2)) (by decide : 1 ≤ 2) (by decide)
  rw [Nat.card_zmod] at hcard
  norm_num at hcard
  exact ⟨P, hP, hcard⟩

private lemma isCompl_fin_two_add_three_zmod_two :
    let e : Fin 5 → Fin 5 → ZMod 2 := fun i ↦ Pi.single i 1
    let U : Submodule (ZMod 2) (Fin 5 → ZMod 2) := Submodule.span (ZMod 2) {e 0, e 1}
    let V' : Submodule (ZMod 2) (Fin 5 → ZMod 2) := Submodule.span (ZMod 2) {e 2, e 3, e 4}
    IsCompl U V' := by
  let e : Fin 5 → Fin 5 → ZMod 2 := fun i ↦ Pi.single i 1
  let U : Submodule (ZMod 2) (Fin 5 → ZMod 2) := Submodule.span (ZMod 2) {e 0, e 1}
  let V' : Submodule (ZMod 2) (Fin 5 → ZMod 2) := Submodule.span (ZMod 2) {e 2, e 3, e 4}
  have hmemU : ∀ x ∈ U, x 2 = 0 ∧ x 3 = 0 ∧ x 4 = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem z hz =>
      rcases hz with rfl | rfl <;> simp [e]
    | zero => simp
    | add _ _ _ _ hu hv => simp [hu, hv]
    | smul c _ _ hu => simp [hu]
  have hmemV' : ∀ x ∈ V', x 0 = 0 ∧ x 1 = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem z hz =>
      rcases hz with rfl | rfl | rfl <;> simp [e]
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
    have hx_eq : x = (x 0 • e 0 + x 1 • e 1) + (x 2 • e 2 + x 3 • e 3 + x 4 • e 4) := by
      ext i
      fin_cases i <;> simp [e]
    rw [hx_eq]
    refine Submodule.add_mem_sup ?_ ?_
    · exact U.add_mem (U.smul_mem _ (Submodule.subset_span (by simp)))
        (U.smul_mem _ (Submodule.subset_span (by simp)))
    · exact V'.add_mem (V'.add_mem (V'.smul_mem _ (Submodule.subset_span (by simp)))
        (V'.smul_mem _ (Submodule.subset_span (by simp))))
        (V'.smul_mem _ (Submodule.subset_span (by simp)))

private lemma finrank_span_single_pi_single_zmod_two (i : Fin 5) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {(Pi.single i 1 : Fin 5 → ZMod 2)}) = 1 :=
  finrank_span_singleton (fun h ↦ by have := congrFun h i; simp at this)

private lemma finrank_span_pair_zmod_two_fin_five {a b : Fin 5 → ZMod 2}
    (ha : a ≠ 0) (hb : b ∉ Submodule.span (ZMod 2) {a}) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({a, b} : Set (Fin 5 → ZMod 2))) = 2 := by
  have hli : LinearIndependent (ZMod 2) ![a, b] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : c 0 • a + c 1 • b = 0 := by simpa [Fin.sum_univ_two] using hc
    have hc1 : c 1 = 0 := by
      by_contra h1
      have hba : b = (-((c 1)⁻¹ * c 0)) • a := by
        have h1' : c 1 • b = -(c 0 • a) := eq_neg_of_add_eq_zero_right hsum
        rw [← one_smul (ZMod 2) b, ← inv_mul_cancel₀ h1, mul_smul, h1', smul_neg, smul_smul,
          neg_smul]
      exact hb (hba ▸ Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton a)))
    have hc0 : c 0 = 0 := by
      have hc0a : c 0 • a = 0 := by simpa [hc1] using hsum
      exact (smul_eq_zero.mp hc0a).resolve_right ha
    intro i
    fin_cases i <;> assumption
  have hrange : Set.range ![a, b] = ({a, b} : Set (Fin 5 → ZMod 2)) := by
    ext x
    simp [or_comm]
  rw [← hrange, finrank_span_eq_card hli, Fintype.card_fin]

/-- Concrete `directSumCode` witness in `Fin 5 → ZMod 2` with `(k, u, ℓ, t) = (3, 2, 2, 1)`:
`directSumCode 𝒜 φ` lies in `omegaSubspace 3 U 2`, is a `(2, 1)`-intersecting set of size `1`,
and attains `maxLTIntersectingCard (ZMod 2) (Fin 5 → ZMod 2) 3 2 2 1 = 1`. -/
theorem directSumCode_zmod_two_fin_five_three_two_two_one_witness :
    let e : Fin 5 → Fin 5 → ZMod 2 := fun i ↦ Pi.single i 1
    let U : Submodule (ZMod 2) (Fin 5 → ZMod 2) := Submodule.span (ZMod 2) {e 0, e 1}
    let 𝒜 : Set (Submodule (ZMod 2) (Fin 5 → ZMod 2)) := {U}
    let φ : Submodule (ZMod 2) (Fin 5 → ZMod 2) → Submodule (ZMod 2) (Fin 5 → ZMod 2) :=
      fun _ ↦ Submodule.span (ZMod 2) {e 2}
    Module.finrank (ZMod 2) U = 2 ∧
      directSumCode 𝒜 φ ⊆ omegaSubspace 3 U 2 ∧
      IsLTIntersectingSet 3 U 2 1 (directSumCode 𝒜 φ) ∧
      (directSumCode 𝒜 φ).ncard = 1 ∧
      maxLTIntersectingCard (ZMod 2) (Fin 5 → ZMod 2) 3 2 2 1 = 1 := by
  let e : Fin 5 → Fin 5 → ZMod 2 := fun i ↦ Pi.single i 1
  let U : Submodule (ZMod 2) (Fin 5 → ZMod 2) := Submodule.span (ZMod 2) {e 0, e 1}
  let V' : Submodule (ZMod 2) (Fin 5 → ZMod 2) := Submodule.span (ZMod 2) {e 2, e 3, e 4}
  let 𝒜 : Set (Submodule (ZMod 2) (Fin 5 → ZMod 2)) := {U}
  let φ : Submodule (ZMod 2) (Fin 5 → ZMod 2) → Submodule (ZMod 2) (Fin 5 → ZMod 2) :=
    fun _ ↦ Submodule.span (ZMod 2) {e 2}
  have hUV : IsCompl U V' := isCompl_fin_two_add_three_zmod_two
  have he0 : e 0 ≠ 0 := fun h ↦ by have := congrFun h 0; simp [e] at this
  have he1_notin : e 1 ∉ Submodule.span (ZMod 2) {e 0} := fun h ↦ by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h
    have := congrFun hc 1
    simp [e] at this
  have hU_dim : Module.finrank (ZMod 2) U = 2 :=
    finrank_span_pair_zmod_two_fin_five he0 he1_notin
  have h𝒜_spec : ∀ A ∈ 𝒜, A ≤ U ∧ Module.finrank (ZMod 2) A = 2 := by
    intro A hA
    rw [Set.mem_singleton_iff.mp hA]
    exact ⟨le_rfl, hU_dim⟩
  have hφ_spec : ∀ A ∈ 𝒜, φ A ≤ V' ∧ Module.finrank (ZMod 2) (φ A) = 3 - 2 := by
    intro A _
    refine ⟨Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
      (Submodule.subset_span (Set.mem_insert _ _))), ?_⟩
    exact finrank_span_single_pi_single_zmod_two 2
  have hsub := directSumCode_subset_omegaSubspace (k := 3) (ℓ := 2) hUV h𝒜_spec hφ_spec (by decide)
  have hlt : IsLTIntersectingSet 3 U 2 1 (directSumCode 𝒜 φ) := by
    rw [isLTIntersectingSet_directSumCode_iff hUV h𝒜_spec hφ_spec (by decide)]
    intro A₁ h₁ A₂ h₂ hne
    exact absurd ((Set.mem_singleton_iff.mp h₁).trans (Set.mem_singleton_iff.mp h₂).symm) hne
  have hcard : (directSumCode 𝒜 φ).ncard = 1 := by
    rw [ncard_directSumCode hUV (fun A hA ↦ (h𝒜_spec A hA).1) (fun A hA ↦ (hφ_spec A hA).1),
      Set.ncard_singleton]
  have hmax : maxLTIntersectingCard (ZMod 2) (Fin 5 → ZMod 2) 3 2 2 1 = 1 := by
    refine le_antisymm ?_ ?_
    · have hle := maxLTIntersectingCard_le_maxCodeCard (F := ZMod 2) (V := Fin 5 → ZMod 2)
        3 2 (ℓ := 2) (t := 1) (by decide)
      rw [show 2 * (2 - 1) = 2 by decide,
        maxCodeCard_eq_qBinom_of_le_two (ZMod 2) (Fin 2 → ZMod 2) 2 le_rfl,
        Module.finrank_fin_fun, qBinom_self] at hle
      exact hle
    · rw [maxLTIntersectingCard_eq_maxLTIntersectingCardWith hU_dim]
      exact hcard ▸ hlt.ncard_le_maxLTIntersectingCardWith
  exact ⟨hU_dim, hsub, hlt, hcard, hmax⟩

/-- Multi-codeword `directSumCode` witness in `Fin 5 → ZMod 2` with `(k, u, ℓ, t) = (2, 2, 1, 0)`:
pairing the `3` lines of `U = span {e₀, e₁}` with the `3` pairwise disjoint coordinate lines
`span {e₂}, span {e₃}, span {e₄}` in `V'` produces an optimal `(1, 0)`-intersecting set of size
`3 = maxLTIntersectingCard (ZMod 2) (Fin 5 → ZMod 2) 2 2 1 0`. -/
theorem directSumCode_zmod_two_fin_five_two_two_one_zero_witness :
    let e : Fin 5 → Fin 5 → ZMod 2 := fun i ↦ Pi.single i 1
    let U : Submodule (ZMod 2) (Fin 5 → ZMod 2) := Submodule.span (ZMod 2) {e 0, e 1}
    let L₀ : Submodule (ZMod 2) (Fin 5 → ZMod 2) := Submodule.span (ZMod 2) {e 0}
    let L₁ : Submodule (ZMod 2) (Fin 5 → ZMod 2) := Submodule.span (ZMod 2) {e 1}
    let L₂ : Submodule (ZMod 2) (Fin 5 → ZMod 2) := Submodule.span (ZMod 2) {e 0 + e 1}
    let 𝒜 : Set (Submodule (ZMod 2) (Fin 5 → ZMod 2)) := {L₀, L₁, L₂}
    let φ : Submodule (ZMod 2) (Fin 5 → ZMod 2) → Submodule (ZMod 2) (Fin 5 → ZMod 2) :=
      fun A ↦
        if A = L₀ then Submodule.span (ZMod 2) {e 2}
        else if A = L₁ then Submodule.span (ZMod 2) {e 3}
        else Submodule.span (ZMod 2) {e 4}
    directSumCode 𝒜 φ ⊆ omegaSubspace 2 U 1 ∧
      IsLTIntersectingSet 2 U 1 0 (directSumCode 𝒜 φ) ∧
      (directSumCode 𝒜 φ).ncard = 3 ∧
      maxLTIntersectingCard (ZMod 2) (Fin 5 → ZMod 2) 2 2 1 0 = 3 := by
  classical
  let e : Fin 5 → Fin 5 → ZMod 2 := fun i ↦ Pi.single i 1
  let U : Submodule (ZMod 2) (Fin 5 → ZMod 2) := Submodule.span (ZMod 2) {e 0, e 1}
  let V' : Submodule (ZMod 2) (Fin 5 → ZMod 2) := Submodule.span (ZMod 2) {e 2, e 3, e 4}
  let L₀ : Submodule (ZMod 2) (Fin 5 → ZMod 2) := Submodule.span (ZMod 2) {e 0}
  let L₁ : Submodule (ZMod 2) (Fin 5 → ZMod 2) := Submodule.span (ZMod 2) {e 1}
  let L₂ : Submodule (ZMod 2) (Fin 5 → ZMod 2) := Submodule.span (ZMod 2) {e 0 + e 1}
  let 𝒜 : Set (Submodule (ZMod 2) (Fin 5 → ZMod 2)) := {L₀, L₁, L₂}
  let φ : Submodule (ZMod 2) (Fin 5 → ZMod 2) → Submodule (ZMod 2) (Fin 5 → ZMod 2) :=
    fun A ↦
      if A = L₀ then Submodule.span (ZMod 2) {e 2}
      else if A = L₁ then Submodule.span (ZMod 2) {e 3}
      else Submodule.span (ZMod 2) {e 4}
  have hUV : IsCompl U V' := isCompl_fin_two_add_three_zmod_two
  have he01 : e 0 + e 1 ≠ 0 := fun h ↦ by have := congrFun h 0; simp [e] at this
  have hne01 : L₀ ≠ L₁ := fun h ↦ by
    have hmem : e 0 ∈ L₁ := h ▸ Submodule.subset_span (Set.mem_singleton _)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have := congrFun hc 0
    simp [e] at this
  have hne02 : L₀ ≠ L₂ := fun h ↦ by
    have hmem : e 0 ∈ L₂ := h ▸ Submodule.subset_span (Set.mem_singleton _)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have h0 := congrFun hc 0
    have h1 := congrFun hc 1
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, e, Pi.single_apply, Fin.isValue,
      ↓reduceIte, Fin.reduceEq, add_zero, mul_one, zero_add] at h0 h1
    exact absurd (h0.symm.trans h1) (by decide)
  have hne12 : L₁ ≠ L₂ := fun h ↦ by
    have hmem : e 1 ∈ L₂ := h ▸ Submodule.subset_span (Set.mem_singleton _)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have h0 := congrFun hc 0
    have h1 := congrFun hc 1
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, e, Pi.single_apply, Fin.isValue,
      ↓reduceIte, Fin.reduceEq, add_zero, mul_one, zero_add] at h0 h1
    exact absurd (h1.symm.trans h0) (by decide)
  have hdisj_lines : ∀ {i j : Fin 5}, i ≠ j →
      Submodule.span (ZMod 2) {e i} ⊓ Submodule.span (ZMod 2) {e j} = ⊥ := by
    intro i j hij
    rw [eq_bot_iff]
    intro x ⟨hi, hj⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hi
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hj
    have hcoord := congrFun hb i
    simp [e, hij.symm] at hcoord
    simp [hcoord]
  have hdisj_Ulines : ∀ {A B : Submodule (ZMod 2) (Fin 5 → ZMod 2)},
      A ∈ 𝒜 → B ∈ 𝒜 → A ≠ B → A ⊓ B = ⊥ := by
    intro A B hA hB hne
    have hdim1 : ∀ C ∈ 𝒜, Module.finrank (ZMod 2) C = 1 := fun C hC ↦ by
      rcases hC with rfl | rfl | rfl
      · exact finrank_span_single_pi_single_zmod_two 0
      · exact finrank_span_single_pi_single_zmod_two 1
      · exact finrank_span_singleton he01
    rw [← Submodule.finrank_eq_zero]
    by_contra hpos
    have hleA : A ⊓ B = A := Submodule.eq_of_le_of_finrank_eq inf_le_left
      (by
        have := Submodule.finrank_mono (inf_le_left : A ⊓ B ≤ A)
        rw [hdim1 A hA] at this ⊢
        omega)
    have hleB : A ⊓ B = B := Submodule.eq_of_le_of_finrank_eq inf_le_right
      (by
        have := Submodule.finrank_mono (inf_le_right : A ⊓ B ≤ B)
        rw [hdim1 B hB] at this ⊢
        omega)
    exact hne (hleA.symm.trans hleB)
  have h𝒜_spec : ∀ A ∈ 𝒜, A ≤ U ∧ Module.finrank (ZMod 2) A = 1 := by
    intro A hA
    rcases hA with rfl | rfl | rfl
    · exact ⟨Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
        (Submodule.subset_span (Set.mem_insert _ _))), finrank_span_single_pi_single_zmod_two 0⟩
    · exact ⟨Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
        (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))),
        finrank_span_single_pi_single_zmod_two 1⟩
    · refine ⟨Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (U.add_mem
        (Submodule.subset_span (Set.mem_insert _ _))
        (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))), ?_⟩
      exact finrank_span_singleton he01
  have hφ0 : φ L₀ = Submodule.span (ZMod 2) {e 2} := by simp [φ]
  have hφ1 : φ L₁ = Submodule.span (ZMod 2) {e 3} := by simp [φ, hne01.symm]
  have hφ2 : φ L₂ = Submodule.span (ZMod 2) {e 4} := by simp [φ, hne02.symm, hne12.symm]
  have hφ_spec : ∀ A ∈ 𝒜, φ A ≤ V' ∧ Module.finrank (ZMod 2) (φ A) = 2 - 1 := by
    intro A hA
    rcases hA with rfl | rfl | rfl
    · exact ⟨hφ0 ▸ Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
        (Submodule.subset_span (by simp))),
        hφ0 ▸ finrank_span_single_pi_single_zmod_two 2⟩
    · exact ⟨hφ1 ▸ Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
        (Submodule.subset_span (by simp))),
        hφ1 ▸ finrank_span_single_pi_single_zmod_two 3⟩
    · exact ⟨hφ2 ▸ Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
        (Submodule.subset_span (by simp))),
        hφ2 ▸ finrank_span_single_pi_single_zmod_two 4⟩
  have hsub := directSumCode_subset_omegaSubspace (k := 2) (ℓ := 1) hUV h𝒜_spec hφ_spec (by decide)
  have hlt : IsLTIntersectingSet 2 U 1 0 (directSumCode 𝒜 φ) := by
    rw [isLTIntersectingSet_directSumCode_iff hUV h𝒜_spec hφ_spec (by decide)]
    intro A₁ h₁ A₂ h₂ hne
    have hU0 : A₁ ⊓ A₂ = ⊥ := hdisj_Ulines h₁ h₂ hne
    have hV0 : φ A₁ ⊓ φ A₂ = ⊥ := by
      rcases h₁ with rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl
      · exact absurd rfl hne
      · simp only [hφ0, hφ1]; exact hdisj_lines (by decide)
      · simp only [hφ0, hφ2]; exact hdisj_lines (by decide)
      · simp only [hφ1, hφ0]; exact hdisj_lines (by decide)
      · exact absurd rfl hne
      · simp only [hφ1, hφ2]; exact hdisj_lines (by decide)
      · simp only [hφ2, hφ0]; exact hdisj_lines (by decide)
      · simp only [hφ2, hφ1]; exact hdisj_lines (by decide)
      · exact absurd rfl hne
    rw [hU0, hV0, finrank_bot, add_zero]
  have hcard : (directSumCode 𝒜 φ).ncard = 3 := by
    rw [ncard_directSumCode hUV (fun A hA ↦ (h𝒜_spec A hA).1) (fun A hA ↦ (hφ_spec A hA).1)]
    have hnot0 : L₀ ∉ ({L₁, L₂} : Set _) := by
      simp [Set.mem_insert_iff, Set.mem_singleton_iff, hne01, hne02]
    rw [Set.ncard_insert_of_notMem hnot0 (Set.toFinite _), Set.ncard_pair hne12]
  have hmax : maxLTIntersectingCard (ZMod 2) (Fin 5 → ZMod 2) 2 2 1 0 = 3 := by
    have h := maxLTIntersectingCard_eq_qBinom_of_ell_eq_sub_one
      (F := ZMod 2) (V := Fin 5 → ZMod 2) (n := 5) (k := 2) (u := 2)
      (by decide) (by decide) (by decide) (Module.finrank_fin_fun (ZMod 2))
    simpa [Nat.card_zmod, show qBinom 2 2 1 = 3 by decide] using h
  exact ⟨hsub, hlt, hcard, hmax⟩

end ConcreteWitnesses

end Papers.arxiv_2607_07479
