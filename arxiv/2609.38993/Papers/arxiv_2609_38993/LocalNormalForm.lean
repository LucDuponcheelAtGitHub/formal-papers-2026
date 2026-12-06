module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saman Farhat, Mehrak Shirkhani,
   "Pair-Defensive Silver Colourings of Hypercubes", arXiv:2609.38993,
   https://arxiv.org/abs/2609.38993. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_38993.Constructions
public import Papers.arxiv_2609_38993.LocalDefect
public import Papers.arxiv_2609_38993.OddPartition

import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases

/-!
# Local Normal Form, Homogeneous Extremal Colourings, and Constant-Defect Reduction

Formalizes the defender-side local normal form, the local
matching field and homogeneous extremal colourings, and the constant-defect coordinate-deletion
reduction from Section 5 of
*Pair-Defensive Silver Colourings of Hypercubes* (`arXiv:2609.38993v1`) under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2609_38993.defenderColoringLink`,
  `Papers.arxiv_2609_38993.IsLocalNormalForm`,
  `Papers.arxiv_2609_38993.isLocalNormalForm_restrictOdd`,
  `Papers.arxiv_2609_38993.isOddExtremalPartition_preimage_of_isLocalNormalForm`,
  `Papers.arxiv_2609_38993.localNormalFormEquiv`,
  `Papers.arxiv_2609_38993.localNormalFormDefectEquiv`: local normal form for extremal
  pair-defensive `q`-colourings of `Q_{2q-3}` and forced extension and defect bijection.
- `Papers.arxiv_2609_38993.localMatchingField`,
  `Papers.arxiv_2609_38993.IsHomogeneousExtremal`,
  `Papers.arxiv_2609_38993.HasConstantDefect`,
  `Papers.arxiv_2609_38993.hasConstantDefect_iff_defectCoord_eq`,
  `Papers.arxiv_2609_38993.exists_hasConstantDefect_of_isHomogeneousExtremal`,
  `Papers.arxiv_2609_38993.isHomogeneousExtremal_binaryLinearColoring`: local matching field,
  homogeneity, constant defect, and binary-linear instantiation.
- `Papers.arxiv_2609_38993.eq_coord_of_reachable_of_hasConstantDefect`,
  `Papers.arxiv_2609_38993.insertCoordIdx`,
  `Papers.arxiv_2609_38993.deleteOddCoord`,
  `Papers.arxiv_2609_38993.reducedLinkGraph`,
  `Papers.arxiv_2609_38993.IsConstantDefectReduced`,
  `Papers.arxiv_2609_38993.constantDefectEquiv`: fibre containment on halved-cube components,
  coordinate deletion on `oddParity (2q - 3)`, and the constant-defect reduction bijection.

## Source correspondence

- Corollary 5.4: `defenderColoringLink`, `IsLocalNormalForm`,
  `isLocalNormalForm_restrictOdd`, `isOddExtremalPartition_preimage_of_isLocalNormalForm`,
  `localNormalFormEquiv`, `localNormalFormEquiv_symm_apply_even_iff`,
  `eq_localNormalFormEquiv_symm_of_restrictOdd_eq`, `localDefectCoord`,
  `localNormalFormDefectEquiv`, `coe_localNormalFormDefectEquiv`.
- Local matching field and homogeneous colourings (`main.tex` L1826–1834):
  `localMatchingField`, `IsHomogeneousExtremal`, `HasConstantDefect`,
  `hasConstantDefect_iff_defectCoord_eq`, `exists_hasConstantDefect_of_isHomogeneousExtremal`,
  `localMatchingField_binaryLinearColoring_adj`, `isHomogeneousExtremal_binaryLinearColoring`,
  `isHomogeneousExtremal_q5LinearLabels`.
- Proposition 5.5: `eq_coord_of_reachable_of_hasConstantDefect`,
  `insertCoordIdx`, `insertCoordEquiv`, `deleteOddCoord`, `deleteOddCoord_symm_flipCoord`,
  `deleteOddCoord_symm_flipCoord_flipCoord`, `reducedLinkGraph`, `IsConstantDefectReduced`,
  `isConstantDefectReduced_of_hasConstantDefect`,
  `isLocalNormalForm_of_isConstantDefectReduced`, `constantDefectEquiv`.

## Formalization Notes

None.
-/

public section

open Finset Function SimpleGraph

namespace Papers.arxiv_2609_38993

section LocalNormalForm

variable {α : Type*}

/-- Defender-side link graph at `b : oddParity d` induced by a defender colouring
`cD : oddParity d → α`, whose edges `{j, ℓ}` satisfy `j ≠ ℓ` and
`cD (flipPairOdd j ℓ b) = cD b`. -/
def defenderColoringLink {d : ℕ} (cD : oddParity d → α) (b : oddParity d) :
    SimpleGraph (Fin d) :=
  linkGraph (cD ⁻¹' {cD b}) b

/-- Unapplied unfolding equation for `defenderColoringLink`. -/
theorem defenderColoringLink_def {d : ℕ} (cD : oddParity d → α) (b : oddParity d) :
    defenderColoringLink cD b = linkGraph (cD ⁻¹' {cD b}) b := by rfl

/-- Adjacency characterization for `defenderColoringLink`. -/
@[simp, grind =]
theorem defenderColoringLink_adj {d : ℕ} (cD : oddParity d → α) (b : oddParity d)
    (j ℓ : Fin d) :
    (defenderColoringLink cD b).Adj j ℓ ↔ j ≠ ℓ ∧ cD (flipPairOdd j ℓ b) = cD b := by
  rw [defenderColoringLink_def, linkGraph_adj, Set.mem_preimage, Set.mem_singleton_iff]

/-- Every `defenderColoringLink cD b` is locally finite. -/
noncomputable instance instLocallyFiniteDefenderColoringLink {d : ℕ}
    (cD : oddParity d → α) (b : oddParity d) :
    (defenderColoringLink cD b).LocallyFinite :=
  fun _ ↦ Fintype.ofFinite _

/-- Local normal form predicate on a defender-side colouring `cD : oddParity (2q - 3) → α`:
at every `b ∈ oddParity (2q - 3)`, `defenderColoringLink cD b` is a near-perfect matching of
`Fin (2q - 3)`. -/
def IsLocalNormalForm (q : ℕ) (cD : oddParity (2 * q - 3) → α) : Prop :=
  ∀ b : oddParity (2 * q - 3), IsNearPerfectMatching (defenderColoringLink cD b)

/-- Unapplied unfolding equation for `IsLocalNormalForm`. -/
theorem isLocalNormalForm_def (q : ℕ) (cD : oddParity (2 * q - 3) → α) :
    IsLocalNormalForm q cD =
      ∀ b : oddParity (2 * q - 3), IsNearPerfectMatching (defenderColoringLink cD b) := by rfl

/-- Equivalence characterization for `IsLocalNormalForm`. -/
@[simp, grind =]
theorem isLocalNormalForm_iff (q : ℕ) (cD : oddParity (2 * q - 3) → α) :
    IsLocalNormalForm q cD ↔
      ∀ b : oddParity (2 * q - 3), IsNearPerfectMatching (defenderColoringLink cD b) := by rfl

/-- Restricting any extremal pair-defensive `q`-colouring of `Q_{2q-3}` (`2 ≤ q`) to
`oddParity (2q - 3)` satisfies `IsLocalNormalForm`. -/
theorem isLocalNormalForm_restrictOdd {q : ℕ} (hq : 2 ≤ q) [Fintype α]
    (hα : Fintype.card α = q) {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c) :
    IsLocalNormalForm q (fun b : oddParity (2 * q - 3) ↦ c b.1) := by
  have hB := isOddExtremalPartition_defenderBlock hq hα hc
  intro b
  have hb : b ∈ defenderBlock c (c b.1) := mem_defenderBlock.mpr rfl
  have hnpm := isNearPerfectMatching_linkGraph hq (hB.cliqueFree ⟨b, hb⟩)
    (hB.isRegularOfDegree ⟨b, hb⟩) ⟨b, hb⟩
  have hlink : defenderColoringLink (fun u : oddParity (2 * q - 3) ↦ c u.1) b =
      linkGraph (defenderBlock c (c b.1)) b := by
    ext j ℓ
    simp only [defenderColoringLink_adj, linkGraph_adj, mem_defenderBlock]
  rwa [hlink]

/-- Every defender-side map `cD : oddParity (2q - 3) → α` satisfying `IsLocalNormalForm q cD`
(`2 ≤ q`) induces an odd extremal partition `i ↦ cD ⁻¹' {i}` of `oddParity (2q - 3)`. -/
theorem isOddExtremalPartition_preimage_of_isLocalNormalForm {q : ℕ} (hq : 2 ≤ q)
    {cD : oddParity (2 * q - 3) → α} (hcD : IsLocalNormalForm q cD) :
    IsOddExtremalPartition q (fun i : α ↦ cD ⁻¹' {i}) := by
  rw [isOddExtremalPartition_iff]
  refine ⟨?_, fun i _ ↦ ⟨?_, ?_⟩⟩
  · rw [isOrderedNearPartition_iff]
    refine ⟨fun i₁ i₂ hne ↦ Set.disjoint_left.mpr fun u hu₁ hu₂ ↦
      hne (hu₁.symm.trans hu₂), ?_⟩
    ext u
    simp
  · intro t ht
    obtain ⟨b, u, v, hbu, hbv, huv, _⟩ := is3Clique_iff.mp ht
    obtain ⟨j₁, ℓ₁, hj₁, hu_eq⟩ :=
      hammingDist_eq_two_iff_exists_flipCoord.mp ((halvedOddCube_adj b.1 u.1).mp hbu)
    obtain ⟨j₂, ℓ₂, hj₂, hv_eq⟩ :=
      hammingDist_eq_two_iff_exists_flipCoord.mp ((halvedOddCube_adj b.1 v.1).mp hbv)
    have hu_pair : u.1 = flipPairOdd j₁ ℓ₁ b.1 := Subtype.ext (by
      rw [coe_flipPairOdd, hu_eq])
    have hv_pair : v.1 = flipPairOdd j₂ ℓ₂ b.1 := Subtype.ext (by
      rw [coe_flipPairOdd, hv_eq])
    have hadj₁ : (defenderColoringLink cD b.1).Adj j₁ ℓ₁ := by
      rw [defenderColoringLink_adj]
      exact ⟨hj₁, by rw [← hu_pair]; exact u.2.trans b.2.symm⟩
    have hadj₂ : (defenderColoringLink cD b.1).Adj j₂ ℓ₂ := by
      rw [defenderColoringLink_adj]
      exact ⟨hj₂, by rw [← hv_pair]; exact v.2.trans b.2.symm⟩
    have hmatch := ((isNearPerfectMatching_iff _).mp (hcD b.1)).1
    by_cases h1 : j₁ = j₂
    · subst h1
      have hℓ : ℓ₁ = ℓ₂ := hmatch j₁ ℓ₁ ℓ₂ hadj₁ hadj₂
      subst hℓ
      exact huv.ne (Subtype.ext (hu_pair.trans hv_pair.symm))
    · by_cases h2 : j₁ = ℓ₂
      · subst h2
        have hℓ : ℓ₁ = j₂ := hmatch j₁ ℓ₁ j₂ hadj₁ hadj₂.symm
        subst hℓ
        exact huv.ne (Subtype.ext (hu_pair.trans ((flipPairOdd_comm _ _ b.1).trans hv_pair.symm)))
      · by_cases h3 : ℓ₁ = j₂
        · subst h3
          have hj : j₁ = ℓ₂ := hmatch ℓ₁ j₁ ℓ₂ hadj₁.symm hadj₂
          subst hj
          exact huv.ne
            (Subtype.ext (hu_pair.trans ((flipPairOdd_comm _ _ b.1).trans hv_pair.symm)))
        · by_cases h4 : ℓ₁ = ℓ₂
          · subst h4
            have hj : j₁ = j₂ := hmatch ℓ₁ j₁ j₂ hadj₁.symm hadj₂.symm
            subst hj
            exact huv.ne (Subtype.ext (hu_pair.trans hv_pair.symm))
          · have hsub : ({j₁, ℓ₁, j₂} : Finset (Fin (2 * q - 3))) ⊆
                Finset.univ.filter (fun r ↦ u.1.1 r ≠ v.1.1 r) := by
              intro r hr
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ r, ?_⟩
              rw [hu_eq, hv_eq]
              rcases Finset.mem_insert.mp hr with rfl | hr
              · rw [@flipCoord_apply_ne _ ℓ₁ r hj₁, flipCoord_apply_self,
                  @flipCoord_apply_ne _ ℓ₂ r h2, @flipCoord_apply_ne _ j₂ r h1]
                exact Bool.not_ne_self _
              · rcases Finset.mem_insert.mp hr with rfl | hr
                · rw [flipCoord_apply_self, @flipCoord_apply_ne _ j₁ r hj₁.symm,
                    @flipCoord_apply_ne _ ℓ₂ r h4, @flipCoord_apply_ne _ j₂ r h3]
                  exact Bool.not_ne_self _
                · have hr' : r = j₂ := Finset.mem_singleton.mp hr
                  subst hr'
                  rw [@flipCoord_apply_ne _ ℓ₁ r (Ne.symm h3),
                    @flipCoord_apply_ne _ j₁ r (Ne.symm h1),
                    @flipCoord_apply_ne _ ℓ₂ r hj₂, flipCoord_apply_self]
                  exact (Bool.not_ne_self _).symm
            have hcard3 : ({j₁, ℓ₁, j₂} : Finset (Fin (2 * q - 3))).card = 3 := by
              have hnot : j₁ ∉ ({ℓ₁, j₂} : Finset (Fin (2 * q - 3))) := by simp [hj₁, h1]
              rw [Finset.card_insert_of_notMem hnot, Finset.card_pair h3]
            have hle : 3 ≤ hammingDist u.1.1 v.1.1 := by
              change 3 ≤ (Finset.univ.filter (fun r ↦ u.1.1 r ≠ v.1.1 r)).card
              have hcardle : ({j₁, ℓ₁, j₂} : Finset (Fin (2 * q - 3))).card ≤
                  (Finset.univ.filter (fun r ↦ u.1.1 r ≠ v.1.1 r)).card :=
                Finset.card_le_card hsub
              omega
            have hd2 : hammingDist u.1.1 v.1.1 = 2 := (halvedOddCube_adj u.1 v.1).mp huv
            omega
  · intro z
    have hlink : defenderColoringLink cD z.1 = linkGraph (cD ⁻¹' {i}) z.1 := by
      rw [defenderColoringLink_def, show cD z.1 = i from z.2]
    have h2deg := two_mul_card_edgeSet_of_isNearPerfectMatching (hcD z.1)
    rw [hlink, card_linkGraph_edgeSet_eq_degree (cD ⁻¹' {i}) z, Nat.card_eq_fintype_card,
      Fintype.card_fin] at h2deg
    omega

/-- Canonical local-normal-form bijection between extremal pair-defensive `q`-colourings of
`Q_{2q-3}` (`2 ≤ q`) and defender-side colourings `cD : oddParity (2q - 3) → α` whose local
links are near-perfect matchings. -/
noncomputable def localNormalFormEquiv {q : ℕ} (hq : 2 ≤ q) [Fintype α]
    (hα : Fintype.card α = q) :
    {c : (Fin (2 * q - 3) → Bool) → α //
      IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c} ≃
    {cD : oddParity (2 * q - 3) → α // IsLocalNormalForm q cD} where
  toFun c := ⟨fun b ↦ c.1 b.1, isLocalNormalForm_restrictOdd hq hα c.2⟩
  invFun cD :=
    ⟨extendOddPartition hq hα (fun i ↦ cD.1 ⁻¹' {i})
        (isOddExtremalPartition_preimage_of_isLocalNormalForm hq cD.2),
      isDefensiveSilver_extendOddPartition hq hα
        (isOddExtremalPartition_preimage_of_isLocalNormalForm hq cD.2)⟩
  left_inv c := by
    apply Subtype.ext
    refine (eq_extendOddPartition_of_defenderBlock_eq hq hα c.2
      (isOddExtremalPartition_preimage_of_isLocalNormalForm hq
        (isLocalNormalForm_restrictOdd hq hα c.2)) ?_).symm
    ext i u
    simp [mem_defenderBlock]
  right_inv cD := by
    apply Subtype.ext
    funext b
    exact (extendOddPartition_eq_iff_of_mem_oddParity hq hα
      (isOddExtremalPartition_preimage_of_isLocalNormalForm hq cD.2) b.2 (cD.1 b)).mpr rfl

/-- Unapplied forward action of `localNormalFormEquiv`. -/
theorem localNormalFormEquiv_def {q : ℕ} (hq : 2 ≤ q) [Fintype α]
    (hα : Fintype.card α = q) :
    (localNormalFormEquiv hq hα).toFun =
      fun c ↦ ⟨fun b ↦ c.1 b.1, isLocalNormalForm_restrictOdd hq hα c.2⟩ := by
  funext c
  rfl

/-- Pointwise evaluation of `localNormalFormEquiv` on `oddParity (2q - 3)`. -/
@[simp, grind =]
theorem localNormalFormEquiv_apply {q : ℕ} (hq : 2 ≤ q) [Fintype α]
    (hα : Fintype.card α = q)
    (c : {c : (Fin (2 * q - 3) → Bool) → α //
      IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c})
    (b : oddParity (2 * q - 3)) :
    (localNormalFormEquiv hq hα c).1 b = c.1 b.1 := by
  change ((localNormalFormEquiv hq hα).toFun c).1 b = c.1 b.1
  rw [localNormalFormEquiv_def]

/-- On `oddParity (2q - 3)`, `(localNormalFormEquiv hq hα).symm cD` recovers `cD`. -/
@[simp, grind =]
theorem localNormalFormEquiv_symm_apply_odd {q : ℕ} (hq : 2 ≤ q) [Fintype α]
    (hα : Fintype.card α = q)
    (cD : {cD : oddParity (2 * q - 3) → α // IsLocalNormalForm q cD})
    (b : oddParity (2 * q - 3)) :
    ((localNormalFormEquiv hq hα).symm cD).1 b.1 = cD.1 b := by
  have h := congrFun (congrArg Subtype.val ((localNormalFormEquiv hq hα).apply_symm_apply cD)) b
  simpa only [localNormalFormEquiv_apply] using h

/-- Forced colour rule on `evenParity (2q - 3)`: under `(localNormalFormEquiv hq hα).symm cD`,
each attacked vertex `x ∈ evenParity (2q - 3)` receives colour `i` if and only if no adjacent
defender `b : oddParity (2q - 3)` has `cD b = i` (`openBlockCount (cD ⁻¹' {i}) x = 0`). -/
theorem localNormalFormEquiv_symm_apply_even_iff {q : ℕ} (hq : 2 ≤ q) [Fintype α]
    (hα : Fintype.card α = q)
    (cD : {cD : oddParity (2 * q - 3) → α // IsLocalNormalForm q cD})
    {x : Fin (2 * q - 3) → Bool} (hx : x ∈ evenParity (2 * q - 3)) (i : α) :
    ((localNormalFormEquiv hq hα).symm cD).1 x = i ↔
      openBlockCount (cD.1 ⁻¹' {i}) x = 0 := by
  change extendOddPartition hq hα (fun i ↦ cD.1 ⁻¹' {i})
      (isOddExtremalPartition_preimage_of_isLocalNormalForm hq cD.2) x = i ↔
    openBlockCount (cD.1 ⁻¹' {i}) x = 0
  exact extendOddPartition_eq_iff_of_mem_evenParity hq hα
    (isOddExtremalPartition_preimage_of_isLocalNormalForm hq cD.2) hx i

/-- Uniqueness of extension from `oddParity (2q - 3)`: any extremal pair-defensive `q`-colouring
agreeing with `cD` on `oddParity (2q - 3)` equals `((localNormalFormEquiv hq hα).symm cD).1`. -/
theorem eq_localNormalFormEquiv_symm_of_restrictOdd_eq {q : ℕ} (hq : 2 ≤ q) [Fintype α]
    (hα : Fintype.card α = q) {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c)
    (cD : {cD : oddParity (2 * q - 3) → α // IsLocalNormalForm q cD})
    (hodd : ∀ b : oddParity (2 * q - 3), c b.1 = cD.1 b) :
    c = ((localNormalFormEquiv hq hα).symm cD).1 := by
  have heq : localNormalFormEquiv hq hα ⟨c, hc⟩ = cD := by
    apply Subtype.ext
    funext b
    rw [localNormalFormEquiv_apply]
    exact hodd b
  exact congrArg Subtype.val (((localNormalFormEquiv hq hα).symm_apply_eq.mpr heq.symm).symm)

/-- Unique uncovered coordinate `δ(b)` of `defenderColoringLink cD b` for a defender-side
colouring `cD` satisfying `IsLocalNormalForm q cD`. -/
noncomputable def localDefectCoord {q : ℕ} {cD : oddParity (2 * q - 3) → α}
    (hcD : IsLocalNormalForm q cD) (b : oddParity (2 * q - 3)) : Fin (2 * q - 3) :=
  ((isNearPerfectMatching_iff _).mp (hcD b)).2.choose

/-- Unapplied unfolding equation for `localDefectCoord`. -/
theorem localDefectCoord_def {q : ℕ} {cD : oddParity (2 * q - 3) → α}
    (hcD : IsLocalNormalForm q cD) (b : oddParity (2 * q - 3)) :
    localDefectCoord hcD b =
      ((isNearPerfectMatching_iff _).mp ((isLocalNormalForm_iff q cD).mp hcD b)).2.choose := by
  rfl

/-- Characterization of `localDefectCoord hcD b` as the unique isolated vertex of
`defenderColoringLink cD b`. -/
theorem eq_localDefectCoord_iff_forall_not_adj {q : ℕ} {cD : oddParity (2 * q - 3) → α}
    (hcD : IsLocalNormalForm q cD) (b : oddParity (2 * q - 3)) (j : Fin (2 * q - 3)) :
    j = localDefectCoord hcD b ↔
      ∀ ℓ : Fin (2 * q - 3), ¬ (defenderColoringLink cD b).Adj j ℓ := by
  rw [localDefectCoord_def]
  have hspec :=
    ((isNearPerfectMatching_iff _).mp ((isLocalNormalForm_iff q cD).mp hcD b)).2.choose_spec
  exact ⟨fun h ↦ h ▸ hspec.1, fun h ↦ hspec.2 j h⟩

/-- Forced defect matching bijection `oddParity (2q - 3) ≃ evenParity (2q - 3)` associated with a
defender-side colouring `cD` in local normal form. -/
noncomputable def localNormalFormDefectEquiv {q : ℕ} (hq : 2 ≤ q) [Fintype α]
    (hα : Fintype.card α = q)
    (cD : {cD : oddParity (2 * q - 3) → α // IsLocalNormalForm q cD}) :
    oddParity (2 * q - 3) ≃ evenParity (2 * q - 3) :=
  (singletonDefenderEquiv hq hα ((localNormalFormEquiv hq hα).symm cD).2).symm

/-- Unapplied definition of `localNormalFormDefectEquiv`. -/
theorem localNormalFormDefectEquiv_def {q : ℕ} (hq : 2 ≤ q) [Fintype α]
    (hα : Fintype.card α = q)
    (cD : {cD : oddParity (2 * q - 3) → α // IsLocalNormalForm q cD}) :
    localNormalFormDefectEquiv hq hα cD =
      (singletonDefenderEquiv hq hα ((localNormalFormEquiv hq hα).symm cD).2).symm := by rfl

/-- Explicit local formula for the forced defect bijection: `localNormalFormDefectEquiv` flips
the unique uncovered link coordinate `localDefectCoord cD.2 b` of `b`. -/
@[simp, grind =]
theorem coe_localNormalFormDefectEquiv {q : ℕ} (hq : 2 ≤ q) [Fintype α]
    (hα : Fintype.card α = q)
    (cD : {cD : oddParity (2 * q - 3) → α // IsLocalNormalForm q cD})
    (b : oddParity (2 * q - 3)) :
    (localNormalFormDefectEquiv hq hα cD b : Fin (2 * q - 3) → Bool) =
      flipCoord (localDefectCoord cD.2 b) b.1 := by
  let cExt := (localNormalFormEquiv hq hα).symm cD
  have hB := isOddExtremalPartition_defenderBlock hq hα cExt.2
  have hbB : b ∈ defenderBlock cExt.1 (cExt.1 b.1) := mem_defenderBlock.mpr rfl
  have hcf := hB.cliqueFree ⟨b, hbB⟩
  have hreg := hB.isRegularOfDegree ⟨b, hbB⟩
  have hdef_eq : defenderBlock cExt.1 (cExt.1 b.1) = cD.1 ⁻¹' {cD.1 b} := by
    ext u
    simp [cExt]
  have hlink_eq : linkGraph (defenderBlock cExt.1 (cExt.1 b.1)) b =
      defenderColoringLink cD.1 b := by
    rw [defenderColoringLink_def, hdef_eq]
  have hj_eq : localDefectCoord cD.2 b = defectCoord hq hcf hreg ⟨b, hbB⟩ := by
    rw [eq_defectCoord_iff_forall_not_adj, hlink_eq]
    exact (eq_localDefectCoord_iff_forall_not_adj cD.2 b _).mp rfl
  set j := localDefectCoord cD.2 b
  have hxe : flipCoord j b.1 ∈ evenParity (2 * q - 3) :=
    mem_evenParity.mpr ((even_hammingDist_flipCoord_iff j b.1).mpr (mem_oddParity.mp b.2))
  have hop : openProfileCount cExt.1 (flipCoord j b.1) (cExt.1 b.1) = 1 := by
    rw [openProfileCount_apply, openBlockCount_def,
      ncard_adj_flipCoord_eq_one_iff_eq_defectCoord hq hcf hreg ⟨b, hbB⟩ j]
    exact hj_eq
  have hsymm : (singletonDefenderEquiv hq hα cExt.2).symm b = ⟨flipCoord j b.1, hxe⟩ := by
    rw [Equiv.symm_apply_eq, eq_comm, singletonDefenderEquiv_apply_eq_iff_openProfileCount]
    exact ⟨(adj_flipCoord b.1 j).symm, hop⟩
  exact congrArg Subtype.val hsymm

end LocalNormalForm

section LocalMatchingFieldAndHomogeneity

variable {α : Type*}

/-- Local matching field `b ↦ L_b` of a hypercube colouring `c : (Fin d → Bool) → α` on the
defender parity class `oddParity d`. -/
def localMatchingField {d : ℕ} (c : (Fin d → Bool) → α) (b : oddParity d) :
    SimpleGraph (Fin d) :=
  defenderColoringLink (fun u ↦ c u.1) b

/-- Unapplied unfolding equation for `localMatchingField`. -/
theorem localMatchingField_def {d : ℕ} (c : (Fin d → Bool) → α) (b : oddParity d) :
    localMatchingField c b = defenderColoringLink (fun u ↦ c u.1) b := by rfl

/-- Adjacency characterization for `localMatchingField`. -/
@[simp, grind =]
theorem localMatchingField_adj {d : ℕ} (c : (Fin d → Bool) → α) (b : oddParity d)
    (j ℓ : Fin d) :
    (localMatchingField c b).Adj j ℓ ↔ j ≠ ℓ ∧ c (flipPairOdd j ℓ b).1 = c b.1 := by
  rw [localMatchingField_def, defenderColoringLink_adj]

/-- `localMatchingField c b` agrees with `linkGraph (defenderBlock c (c b.1)) b`. -/
theorem localMatchingField_eq_linkGraph_defenderBlock {d : ℕ} (c : (Fin d → Bool) → α)
    (b : oddParity d) :
    localMatchingField c b = linkGraph (defenderBlock c (c b.1)) b := by
  ext j ℓ
  simp only [localMatchingField_adj, linkGraph_adj, mem_defenderBlock]

/-- Every `localMatchingField c b` is locally finite. -/
noncomputable instance instLocallyFiniteLocalMatchingField {d : ℕ}
    (c : (Fin d → Bool) → α) (b : oddParity d) :
    (localMatchingField c b).LocallyFinite :=
  fun _ ↦ Fintype.ofFinite _

/-- An extremal pair-defensive colouring of `Q_{2q-3}` is homogeneous if its local matching field
`localMatchingField c b` is independent of `b ∈ oddParity (2q - 3)`. -/
def IsHomogeneousExtremal (q : ℕ) (c : (Fin (2 * q - 3) → Bool) → α) : Prop :=
  IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c ∧
    ∀ b₁ b₂ : oddParity (2 * q - 3), localMatchingField c b₁ = localMatchingField c b₂

/-- Unapplied unfolding equation for `IsHomogeneousExtremal`. -/
theorem isHomogeneousExtremal_def (q : ℕ) (c : (Fin (2 * q - 3) → Bool) → α) :
    IsHomogeneousExtremal q c =
      (IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c ∧
        ∀ b₁ b₂ : oddParity (2 * q - 3),
          localMatchingField c b₁ = localMatchingField c b₂) := by rfl

/-- Equivalence characterization for `IsHomogeneousExtremal`. -/
@[simp, grind =]
theorem isHomogeneousExtremal_iff (q : ℕ) (c : (Fin (2 * q - 3) → Bool) → α) :
    IsHomogeneousExtremal q c ↔
      IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c ∧
        ∀ b₁ b₂ : oddParity (2 * q - 3),
          localMatchingField c b₁ = localMatchingField c b₂ := by rfl

/-- An extremal pair-defensive colouring of `Q_{2q-3}` has constant defect coordinate `j₀` if `j₀`
is uncovered in `localMatchingField c b` for every `b ∈ oddParity (2q - 3)`. -/
def HasConstantDefect (q : ℕ) (j₀ : Fin (2 * q - 3))
    (c : (Fin (2 * q - 3) → Bool) → α) : Prop :=
  IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c ∧
    ∀ (b : oddParity (2 * q - 3)) (j : Fin (2 * q - 3)),
      ¬ (localMatchingField c b).Adj j₀ j

/-- Unapplied unfolding equation for `HasConstantDefect`. -/
theorem hasConstantDefect_def (q : ℕ) (j₀ : Fin (2 * q - 3))
    (c : (Fin (2 * q - 3) → Bool) → α) :
    HasConstantDefect q j₀ c =
      (IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c ∧
        ∀ (b : oddParity (2 * q - 3)) (j : Fin (2 * q - 3)),
          ¬ (localMatchingField c b).Adj j₀ j) := by rfl

/-- Equivalence characterization for `HasConstantDefect`. -/
@[simp, grind =]
theorem hasConstantDefect_iff (q : ℕ) (j₀ : Fin (2 * q - 3))
    (c : (Fin (2 * q - 3) → Bool) → α) :
    HasConstantDefect q j₀ c ↔
      IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c ∧
        ∀ (b : oddParity (2 * q - 3)) (j : Fin (2 * q - 3)),
          ¬ (localMatchingField c b).Adj j₀ j := by rfl

/-- Exact equivalence between `HasConstantDefect q j₀ c` and `LocalDefect.defectCoord` being
identically `j₀` on every defender block (`2 ≤ q`, `|α| = q`). -/
theorem hasConstantDefect_iff_defectCoord_eq {q : ℕ} (hq : 2 ≤ q) [Fintype α]
    (hα : Fintype.card α = q) (j₀ : Fin (2 * q - 3))
    (c : (Fin (2 * q - 3) → Bool) → α) :
    HasConstantDefect q j₀ c ↔
      ∃ hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c,
        ∀ (i : α) (b : defenderBlock c i),
          defectCoord hq
            ((isOddExtremalPartition_defenderBlock hq hα hc).cliqueFree ⟨b.1, b.2⟩)
            ((isOddExtremalPartition_defenderBlock hq hα hc).isRegularOfDegree ⟨b.1, b.2⟩)
            b = j₀ := by
  rw [hasConstantDefect_iff]
  constructor
  · rintro ⟨hc, hnot⟩
    refine ⟨hc, fun i b ↦ ?_⟩
    symm
    rw [eq_defectCoord_iff_forall_not_adj]
    intro ℓ
    have hlink : linkGraph (defenderBlock c i) b.1 = localMatchingField c b.1 := by
      ext r s
      simp only [linkGraph_adj, localMatchingField_adj, mem_defenderBlock,
        mem_defenderBlock.mp b.2]
    rw [hlink]
    exact hnot b.1 ℓ
  · rintro ⟨hc, hdef⟩
    refine ⟨hc, fun b j ↦ ?_⟩
    have hb : b ∈ defenderBlock c (c b.1) := mem_defenderBlock.mpr rfl
    have heq := (hdef (c b.1) ⟨b, hb⟩).symm
    rw [eq_defectCoord_iff_forall_not_adj] at heq
    rw [localMatchingField_eq_linkGraph_defenderBlock]
    exact heq j

/-- Every homogeneous extremal `q`-colouring of `Q_{2q-3}` (`2 ≤ q`, `|α| = q`) has a constant
defect coordinate `j₀`. -/
theorem exists_hasConstantDefect_of_isHomogeneousExtremal {q : ℕ} (hq : 2 ≤ q) [Fintype α]
    (hα : Fintype.card α = q) {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsHomogeneousExtremal q c) :
    ∃ j₀ : Fin (2 * q - 3), HasConstantDefect q j₀ c := by
  let b₀ : oddParity (2 * q - 3) :=
    ⟨flipCoord ⟨0, by omega⟩ (fun _ ↦ false),
      mem_oddParity.mpr ((odd_hammingDist_flipCoord_iff _ _).mpr (by simp))⟩
  have hnpm := isLocalNormalForm_restrictOdd hq hα hc.1 b₀
  obtain ⟨j₀, hj₀, _⟩ := ((isNearPerfectMatching_iff _).mp hnpm).2
  refine ⟨j₀, hc.1, fun b j ↦ ?_⟩
  rw [hc.2 b b₀, localMatchingField_def]
  exact hj₀ j

private lemma zmod2_vec_add_self {h : ℕ} (v : Fin h → ZMod 2) : v + v = 0 := by
  ext k
  change v k + v k = 0
  have : ∀ x : ZMod 2, x + x = 0 := by decide
  exact this (v k)

/-- For any binary-linear colouring `binaryLinearColoring lam`, the link graph
`localMatchingField (binaryLinearColoring lam) b` has edges `{j, ℓ}` (`j ≠ ℓ`) precisely where
`lam j = lam ℓ`, independent of `b`. -/
theorem localMatchingField_binaryLinearColoring_adj {d h : ℕ}
    (lam : Fin d → (Fin h → ZMod 2)) (b : oddParity d) (j ℓ : Fin d) :
    (localMatchingField (binaryLinearColoring lam) b).Adj j ℓ ↔ j ≠ ℓ ∧ lam j = lam ℓ := by
  rw [localMatchingField_adj, coe_flipPairOdd, binaryLinearColoring_flipCoord,
    binaryLinearColoring_flipCoord]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro heq
    have hsum : lam j + lam ℓ = 0 := by
      have h1 : binaryLinearColoring lam b.1 + (lam j + lam ℓ) =
          binaryLinearColoring lam b.1 + 0 := by
        rw [← add_assoc, heq, add_zero]
      exact add_left_cancel h1
    calc lam j = lam j + (lam j + lam ℓ) := by rw [hsum, add_zero]
      _ = lam ℓ := by rw [← add_assoc, zmod2_vec_add_self, zero_add]
  · intro hlam
    rw [hlam, add_assoc, zmod2_vec_add_self, add_zero]

/-- Every extremal binary-linear colouring of `Q_{2 * 2^h - 3}` with coordinate labels
`lam : Fin (2 * 2^h - 3) → (Fin h → ZMod 2)` is homogeneous (`IsHomogeneousExtremal (2^h)`). -/
theorem isHomogeneousExtremal_binaryLinearColoring {h : ℕ}
    {lam : Fin (2 * 2 ^ h - 3) → (Fin h → ZMod 2)}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * 2 ^ h - 3))
      (evenParity (2 * 2 ^ h - 3)) 2 (binaryLinearColoring lam)) :
    IsHomogeneousExtremal (2 ^ h) (binaryLinearColoring lam) := by
  refine ⟨hc, fun b₁ b₂ ↦ ?_⟩
  ext j ℓ
  rw [localMatchingField_binaryLinearColoring_adj, localMatchingField_binaryLinearColoring_adj]

/-- Concrete non-degenerate instantiation on `Q_5`: the `4`-colour binary-linear construction
`binaryLinearColoring q5LinearLabels` satisfies `IsHomogeneousExtremal 4`. -/
theorem isHomogeneousExtremal_q5LinearLabels :
    IsHomogeneousExtremal 4 (binaryLinearColoring q5LinearLabels) :=
  isHomogeneousExtremal_binaryLinearColoring (h := 2) isDefensiveSilver_q5LinearLabels_evenParity

/-- For every `h ≥ 1`, `Q_{2 * 2^h - 3}` admits a homogeneous extremal `2^h`-colouring. -/
theorem exists_isHomogeneousExtremal_two_pow {h : ℕ} (hh : 1 ≤ h) :
    ∃ c : (Fin (2 * 2 ^ h - 3) → Bool) → (Fin h → ZMod 2),
      IsHomogeneousExtremal (2 ^ h) c := by
  obtain ⟨lam, hc, _⟩ := exists_binaryLinearLabels_two_mul_two_pow_sub_three hh
  exact ⟨binaryLinearColoring lam, isHomogeneousExtremal_binaryLinearColoring hc⟩

end LocalMatchingFieldAndHomogeneity

section ConstantDefectReduction

variable {α : Type*}

/-- Fibre-containment property for constant-defect extremal colourings: if
`HasConstantDefect q j₀ c`, every connected component of any defender block in
`halvedOddCube (2q - 3)` lies inside a single `j₀`-coordinate fibre. -/
theorem eq_coord_of_reachable_of_hasConstantDefect {q : ℕ}
    {j₀ : Fin (2 * q - 3)} {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : HasConstantDefect q j₀ c) (i : α) {u v : defenderBlock c i}
    (hreach : ((halvedOddCube (2 * q - 3)).induce (defenderBlock c i)).Reachable u v) :
    u.1.1 j₀ = v.1.1 j₀ := by
  obtain ⟨p⟩ := hreach
  induction p with
  | nil => rfl
  | @cons a b w hab _ ih =>
    refine (?_ : a.1.1 j₀ = b.1.1 j₀).trans ih
    obtain ⟨j, ℓ, hjℓ, hb_eq⟩ :=
      hammingDist_eq_two_iff_exists_flipCoord.mp ((halvedOddCube_adj a.1 b.1).mp hab)
    have hb_pair : b.1 = flipPairOdd j ℓ a.1 := Subtype.ext (by
      rw [coe_flipPairOdd, hb_eq])
    have hadj_link : (localMatchingField c a.1).Adj j ℓ := by
      rw [localMatchingField_adj]
      refine ⟨hjℓ, ?_⟩
      rw [← hb_pair, mem_defenderBlock.mp b.2, mem_defenderBlock.mp a.2]
    have hj₀_ne_j : j₀ ≠ j := fun h ↦ hc.2 a.1 ℓ (h ▸ hadj_link)
    have hj₀_ne_ℓ : j₀ ≠ ℓ := fun h ↦ hc.2 a.1 j (h ▸ hadj_link.symm)
    rw [hb_eq, @flipCoord_apply_ne _ ℓ j₀ hj₀_ne_ℓ, @flipCoord_apply_ne _ j j₀ hj₀_ne_j]

/-- Order-preserving coordinate embedding `Fin (2q - 4) → Fin (2q - 3)` skipping `j₀` (`2 ≤ q`). -/
def insertCoordIdx {q : ℕ} (hq : 2 ≤ q) (j₀ : Fin (2 * q - 3))
    (k : Fin (2 * q - 4)) : Fin (2 * q - 3) :=
  if k.1 < j₀.1 then ⟨k.1, by omega⟩ else ⟨k.1 + 1, by omega⟩

/-- Unapplied unfolding equation for `insertCoordIdx`. -/
theorem insertCoordIdx_def {q : ℕ} (hq : 2 ≤ q) (j₀ : Fin (2 * q - 3))
    (k : Fin (2 * q - 4)) :
    insertCoordIdx hq j₀ k =
      if k.1 < j₀.1 then ⟨k.1, by omega⟩ else ⟨k.1 + 1, by omega⟩ := by rfl

/-- `insertCoordIdx hq j₀ k` never hits the omitted coordinate `j₀`. -/
theorem insertCoordIdx_ne {q : ℕ} (hq : 2 ≤ q) (j₀ : Fin (2 * q - 3))
    (k : Fin (2 * q - 4)) :
    insertCoordIdx hq j₀ k ≠ j₀ := by
  intro h
  have hv := congrArg Fin.val h
  simp only [insertCoordIdx] at hv
  split_ifs at hv with hlt
  · exact Nat.ne_of_lt hlt hv
  · dsimp at hv; omega

/-- `insertCoordIdx hq j₀` is injective. -/
theorem insertCoordIdx_injective {q : ℕ} (hq : 2 ≤ q) (j₀ : Fin (2 * q - 3)) :
    Injective (insertCoordIdx hq j₀) := by
  intro k₁ k₂ h
  have hv := congrArg Fin.val h
  simp only [insertCoordIdx] at hv
  ext
  split_ifs at hv with h1 h2 <;> dsimp at hv <;> omega

/-- Bijection between `Fin (2q - 4)` and `{i : Fin (2q - 3) | i ≠ j₀}` induced by
`insertCoordIdx hq j₀`. -/
def insertCoordEquiv {q : ℕ} (hq : 2 ≤ q) (j₀ : Fin (2 * q - 3)) :
    Fin (2 * q - 4) ≃ {i : Fin (2 * q - 3) | i ≠ j₀} where
  toFun k := ⟨insertCoordIdx hq j₀ k, insertCoordIdx_ne hq j₀ k⟩
  invFun i :=
    if hlt : i.1.1 < j₀.1 then ⟨i.1.1, by have h0 := j₀.2; omega⟩
    else ⟨i.1.1 - 1, by
      have hne : i.1.1 ≠ j₀.1 := fun h ↦ i.2 (Fin.ext h)
      have h0 := i.1.2
      omega⟩
  left_inv k := by
    ext
    dsimp only
    by_cases hlt : k.1 < j₀.1
    · have h1 : (insertCoordIdx hq j₀ k).1 = k.1 := by simp [insertCoordIdx, hlt]
      split_ifs with h2
      · exact h1
      · exfalso; exact h2 (h1 ▸ hlt)
    · have h1 : (insertCoordIdx hq j₀ k).1 = k.1 + 1 := by simp [insertCoordIdx, hlt]
      split_ifs with h2
      · exfalso; rw [h1] at h2; omega
      · change (insertCoordIdx hq j₀ k).1 - 1 = k.1
        rw [h1]; omega
  right_inv i := by
    ext
    have hne : i.1.1 ≠ j₀.1 := fun h ↦ i.2 (Fin.ext h)
    dsimp only [insertCoordIdx]
    split_ifs with h1 h2 <;> dsimp at * <;> omega

/-- Every coordinate `i ≠ j₀` in `Fin (2q - 3)` is `insertCoordIdx hq j₀ k` for a unique
`k : Fin (2q - 4)`. -/
theorem existsUnique_insertCoordIdx_eq {q : ℕ} (hq : 2 ≤ q) (j₀ : Fin (2 * q - 3))
    {i : Fin (2 * q - 3)} (hi : i ≠ j₀) :
    ∃! k : Fin (2 * q - 4), insertCoordIdx hq j₀ k = i := by
  refine ⟨(insertCoordEquiv hq j₀).symm ⟨i, hi⟩,
    congrArg Subtype.val ((insertCoordEquiv hq j₀).apply_symm_apply ⟨i, hi⟩), fun k hk ↦ ?_⟩
  apply (insertCoordEquiv hq j₀).injective
  rw [(insertCoordEquiv hq j₀).apply_symm_apply]
  exact Subtype.ext hk

private lemma hammingDist_false_eq_add_ite_coord {q : ℕ} (hq : 2 ≤ q)
    (j₀ : Fin (2 * q - 3)) (w : Fin (2 * q - 3) → Bool) :
    hammingDist w (fun _ ↦ false) =
      hammingDist (fun k ↦ w (insertCoordIdx hq j₀ k)) (fun _ ↦ false) +
        if w j₀ then 1 else 0 := by
  change (Finset.univ.filter (fun i : Fin (2 * q - 3) ↦ w i ≠ false)).card =
    (Finset.univ.filter (fun k : Fin (2 * q - 4) ↦
      w (insertCoordIdx hq j₀ k) ≠ false)).card + if w j₀ then 1 else 0
  set S := Finset.univ.filter (fun i : Fin (2 * q - 3) ↦ w i ≠ false)
  have hpart : S.card = (S.filter (· ≠ j₀)).card + (S.filter (· = j₀)).card := by
    rw [add_comm]
    exact (Finset.card_filter_add_card_filter_not (· = j₀)).symm
  have hcard_j₀ : (S.filter (· = j₀)).card = if w j₀ then 1 else 0 := by
    cases hw : w j₀
    · have hempty : S.filter (· = j₀) = ∅ := by
        ext i
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_and]
        rintro hwi rfl
        exact hwi hw
      rw [hempty, Finset.card_empty]
      simp
    · have hsing : S.filter (· = j₀) = {j₀} := by
        ext i
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ by simp [hw], h⟩⟩
      rw [hsing, Finset.card_singleton]
      simp
  have hcard_rest : (S.filter (· ≠ j₀)).card =
      (Finset.univ.filter (fun k : Fin (2 * q - 4) ↦ w (insertCoordIdx hq j₀ k) ≠ false)).card := by
    symm
    refine Finset.card_bij (fun k _ ↦ insertCoordIdx hq j₀ k) (fun k hk ↦ ?_)
      (fun _ _ _ _ h ↦ insertCoordIdx_injective hq j₀ h) (fun i hi ↦ ?_)
    · rw [Finset.mem_filter] at hk ⊢
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.2⟩, insertCoordIdx_ne hq j₀ k⟩
    · obtain ⟨hiS, hij₀⟩ := Finset.mem_filter.mp hi
      let k := (insertCoordEquiv hq j₀).symm ⟨i, hij₀⟩
      have hk_eq : insertCoordIdx hq j₀ k = i :=
        congrArg Subtype.val ((insertCoordEquiv hq j₀).apply_symm_apply ⟨i, hij₀⟩)
      refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, ?_⟩, hk_eq⟩
      rw [hk_eq]
      exact (Finset.mem_filter.mp hiS).2
  rw [hpart, hcard_rest, hcard_j₀]

private def insertOddCoordFun {q : ℕ} (hq : 2 ≤ q) (j₀ : Fin (2 * q - 3))
    (v : Fin (2 * q - 4) → Bool) (i : Fin (2 * q - 3)) : Bool :=
  if hi : i = j₀ then decide (Even (hammingDist v (fun _ ↦ false)))
  else v ((insertCoordEquiv hq j₀).symm ⟨i, hi⟩)

private lemma insertOddCoordFun_j₀ {q : ℕ} (hq : 2 ≤ q) (j₀ : Fin (2 * q - 3))
    (v : Fin (2 * q - 4) → Bool) :
    insertOddCoordFun hq j₀ v j₀ = decide (Even (hammingDist v (fun _ ↦ false))) := by
  simp [insertOddCoordFun]

private lemma insertOddCoordFun_insertCoordIdx {q : ℕ} (hq : 2 ≤ q) (j₀ : Fin (2 * q - 3))
    (v : Fin (2 * q - 4) → Bool) (k : Fin (2 * q - 4)) :
    insertOddCoordFun hq j₀ v (insertCoordIdx hq j₀ k) = v k := by
  have hne := insertCoordIdx_ne hq j₀ k
  simp only [insertOddCoordFun, hne, ↓reduceDIte]
  exact congrArg v ((insertCoordEquiv hq j₀).symm_apply_apply k)

private lemma insertOddCoordFun_mem_oddParity {q : ℕ} (hq : 2 ≤ q) (j₀ : Fin (2 * q - 3))
    (v : Fin (2 * q - 4) → Bool) :
    insertOddCoordFun hq j₀ v ∈ oddParity (2 * q - 3) := by
  rw [mem_oddParity, hammingDist_false_eq_add_ite_coord hq j₀, insertOddCoordFun_j₀]
  have hfun : (fun k ↦ insertOddCoordFun hq j₀ v (insertCoordIdx hq j₀ k)) = v :=
    funext (insertOddCoordFun_insertCoordIdx hq j₀ v)
  rw [hfun]
  rcases Nat.even_or_odd (hammingDist v (fun _ ↦ false)) with hev | hodd
  · simp only [hev, decide_true, ↓reduceIte]
    exact hev.add_one
  · have hnev : ¬ Even (hammingDist v (fun _ ↦ false)) := Nat.not_even_iff_odd.mpr hodd
    simp only [hnev, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero]
    exact hodd

/-- Coordinate-deletion equivalence `oddParity (2q - 3) ≃ (Fin (2q - 4) → Bool)` omitting
coordinate `j₀` (`2 ≤ q`), whose inverse restores odd Hamming weight at `j₀`. -/
def deleteOddCoord {q : ℕ} (hq : 2 ≤ q) (j₀ : Fin (2 * q - 3)) :
    oddParity (2 * q - 3) ≃ (Fin (2 * q - 4) → Bool) where
  toFun b k := b.1 (insertCoordIdx hq j₀ k)
  invFun v := ⟨insertOddCoordFun hq j₀ v, insertOddCoordFun_mem_oddParity hq j₀ v⟩
  left_inv b := by
    apply Subtype.ext
    funext i
    by_cases hi : i = j₀
    · subst hi
      change insertOddCoordFun hq i (fun k ↦ b.1 (insertCoordIdx hq i k)) i = b.1 i
      rw [insertOddCoordFun_j₀]
      have hdist := hammingDist_false_eq_add_ite_coord hq i b.1
      have hodd : Odd (hammingDist b.1 (fun _ ↦ false)) := mem_oddParity.mp b.2
      cases hbi : b.1 i
      · simp only [hbi, Bool.false_eq_true, ↓reduceIte, add_zero] at hdist
        have hnev : ¬ Even (hammingDist (fun k ↦ b.1 (insertCoordIdx hq i k)) (fun _ ↦ false)) :=
          Nat.not_even_iff_odd.mpr (hdist ▸ hodd)
        simp [hnev]
      · simp only [hbi, ↓reduceIte] at hdist
        have hev : Even (hammingDist (fun k ↦ b.1 (insertCoordIdx hq i k)) (fun _ ↦ false)) := by
          rw [hdist, Nat.odd_add_one, Nat.not_odd_iff_even] at hodd
          exact hodd
        simp [hev]
    · simp only [insertOddCoordFun, hi, ↓reduceDIte]
      have hk : insertCoordIdx hq j₀ ((insertCoordEquiv hq j₀).symm ⟨i, hi⟩) = i :=
        congrArg Subtype.val ((insertCoordEquiv hq j₀).apply_symm_apply ⟨i, hi⟩)
      exact congrArg b.1 hk
  right_inv v := funext (insertOddCoordFun_insertCoordIdx hq j₀ v)

/-- Unapplied forward action of `deleteOddCoord`. -/
theorem deleteOddCoord_def {q : ℕ} (hq : 2 ≤ q) (j₀ : Fin (2 * q - 3)) :
    (deleteOddCoord hq j₀).toFun = fun b k ↦ b.1 (insertCoordIdx hq j₀ k) := by rfl

/-- Pointwise evaluation of `deleteOddCoord`. -/
@[simp, grind =]
theorem deleteOddCoord_apply {q : ℕ} (hq : 2 ≤ q) (j₀ : Fin (2 * q - 3))
    (b : oddParity (2 * q - 3)) (k : Fin (2 * q - 4)) :
    deleteOddCoord hq j₀ b k = b.1 (insertCoordIdx hq j₀ k) := by rfl

/-- Coordinate `j₀` of `(deleteOddCoord hq j₀).symm v` records parity of `v`. -/
@[simp, grind =]
theorem coe_deleteOddCoord_symm_j₀ {q : ℕ} (hq : 2 ≤ q) (j₀ : Fin (2 * q - 3))
    (v : Fin (2 * q - 4) → Bool) :
    ((deleteOddCoord hq j₀).symm v : Fin (2 * q - 3) → Bool) j₀ =
      decide (Even (hammingDist v (fun _ ↦ false))) :=
  insertOddCoordFun_j₀ hq j₀ v

/-- Remaining coordinates `insertCoordIdx hq j₀ k` of `(deleteOddCoord hq j₀).symm v` equal
`v k`. -/
@[simp, grind =]
theorem coe_deleteOddCoord_symm_insertCoordIdx {q : ℕ} (hq : 2 ≤ q) (j₀ : Fin (2 * q - 3))
    (v : Fin (2 * q - 4) → Bool) (k : Fin (2 * q - 4)) :
    ((deleteOddCoord hq j₀).symm v : Fin (2 * q - 3) → Bool) (insertCoordIdx hq j₀ k) = v k :=
  insertOddCoordFun_insertCoordIdx hq j₀ v k

/-- Single-coordinate flip transport across `deleteOddCoord`: flipping coordinate `k` in
`Fin (2q - 4) → Bool` corresponds to flipping the pair `{j₀, insertCoordIdx hq j₀ k}` in
`oddParity (2q - 3)`. -/
theorem deleteOddCoord_symm_flipCoord {q : ℕ} (hq : 2 ≤ q) (j₀ : Fin (2 * q - 3))
    (k : Fin (2 * q - 4)) (v : Fin (2 * q - 4) → Bool) :
    (deleteOddCoord hq j₀).symm (flipCoord k v) =
      flipPairOdd j₀ (insertCoordIdx hq j₀ k) ((deleteOddCoord hq j₀).symm v) := by
  rw [Equiv.symm_apply_eq]
  funext r
  rw [deleteOddCoord_apply, coe_flipPairOdd]
  by_cases hrk : r = k
  · subst hrk
    rw [flipCoord_apply_self, flipCoord_apply_self,
      @flipCoord_apply_ne _ j₀ (insertCoordIdx hq j₀ r) (insertCoordIdx_ne hq j₀ r),
      coe_deleteOddCoord_symm_insertCoordIdx]
  · have hne_idx : insertCoordIdx hq j₀ r ≠ insertCoordIdx hq j₀ k :=
      (insertCoordIdx_injective hq j₀).ne hrk
    rw [@flipCoord_apply_ne _ k r hrk,
      @flipCoord_apply_ne _ (insertCoordIdx hq j₀ k) (insertCoordIdx hq j₀ r) hne_idx,
      @flipCoord_apply_ne _ j₀ (insertCoordIdx hq j₀ r) (insertCoordIdx_ne hq j₀ r),
      coe_deleteOddCoord_symm_insertCoordIdx]

/-- Pair-flip transport across `deleteOddCoord`: flipping coordinates `k` and `m` in
`Fin (2q - 4) → Bool` corresponds to flipping `{insertCoordIdx hq j₀ k, insertCoordIdx hq j₀ m}`
in `oddParity (2q - 3)`. -/
theorem deleteOddCoord_symm_flipCoord_flipCoord {q : ℕ} (hq : 2 ≤ q) (j₀ : Fin (2 * q - 3))
    (k m : Fin (2 * q - 4)) (v : Fin (2 * q - 4) → Bool) :
    (deleteOddCoord hq j₀).symm (flipCoord m (flipCoord k v)) =
      flipPairOdd (insertCoordIdx hq j₀ k) (insertCoordIdx hq j₀ m)
        ((deleteOddCoord hq j₀).symm v) := by
  rw [Equiv.symm_apply_eq]
  funext r
  rw [deleteOddCoord_apply, coe_flipPairOdd]
  by_cases hrm : r = m
  · subst hrm
    rw [flipCoord_apply_self, flipCoord_apply_self]
    by_cases hrk : r = k
    · subst hrk
      rw [flipCoord_apply_self, flipCoord_apply_self, coe_deleteOddCoord_symm_insertCoordIdx]
    · have hne : insertCoordIdx hq j₀ r ≠ insertCoordIdx hq j₀ k :=
        (insertCoordIdx_injective hq j₀).ne hrk
      rw [@flipCoord_apply_ne _ k r hrk,
        @flipCoord_apply_ne _ (insertCoordIdx hq j₀ k) (insertCoordIdx hq j₀ r) hne,
        coe_deleteOddCoord_symm_insertCoordIdx]
  · have hne_m : insertCoordIdx hq j₀ r ≠ insertCoordIdx hq j₀ m :=
      (insertCoordIdx_injective hq j₀).ne hrm
    rw [@flipCoord_apply_ne _ m r hrm,
      @flipCoord_apply_ne _ (insertCoordIdx hq j₀ m) (insertCoordIdx hq j₀ r) hne_m]
    by_cases hrk : r = k
    · subst hrk
      rw [flipCoord_apply_self, flipCoord_apply_self, coe_deleteOddCoord_symm_insertCoordIdx]
    · have hne_k : insertCoordIdx hq j₀ r ≠ insertCoordIdx hq j₀ k :=
        (insertCoordIdx_injective hq j₀).ne hrk
      rw [@flipCoord_apply_ne _ k r hrk,
        @flipCoord_apply_ne _ (insertCoordIdx hq j₀ k) (insertCoordIdx hq j₀ r) hne_k,
        coe_deleteOddCoord_symm_insertCoordIdx]

/-- Reduced distance-two link graph on `Fin m` for a colouring `γ : (Fin m → Bool) → α` at
`v : Fin m → Bool`, with edges `{k, ℓ}` where `k ≠ ℓ` and
`γ (flipCoord ℓ (flipCoord k v)) = γ v`. -/
def reducedLinkGraph {m : ℕ} (γ : (Fin m → Bool) → α) (v : Fin m → Bool) :
    SimpleGraph (Fin m) where
  Adj k ℓ := k ≠ ℓ ∧ γ (flipCoord ℓ (flipCoord k v)) = γ v
  symm := ⟨fun k ℓ ⟨hkℓ, heq⟩ ↦ ⟨hkℓ.symm, by rwa [flipCoord_comm]⟩⟩
  loopless := ⟨fun _ ⟨hkk, _⟩ ↦ hkk rfl⟩

/-- Unapplied unfolding equation for `reducedLinkGraph`. -/
theorem reducedLinkGraph_def {m : ℕ} (γ : (Fin m → Bool) → α) (v : Fin m → Bool) :
    reducedLinkGraph γ v =
      { Adj := fun k ℓ ↦ k ≠ ℓ ∧ γ (flipCoord ℓ (flipCoord k v)) = γ v
        symm := ⟨fun k ℓ ⟨hkℓ, heq⟩ ↦ ⟨hkℓ.symm, by rwa [flipCoord_comm]⟩⟩
        loopless := ⟨fun _ ⟨hkk, _⟩ ↦ hkk rfl⟩ } := by rfl

/-- Adjacency characterization for `reducedLinkGraph`. -/
@[simp, grind =]
theorem reducedLinkGraph_adj {m : ℕ} (γ : (Fin m → Bool) → α) (v : Fin m → Bool)
    (k ℓ : Fin m) :
    (reducedLinkGraph γ v).Adj k ℓ ↔ k ≠ ℓ ∧ γ (flipCoord ℓ (flipCoord k v)) = γ v := by rfl

/-- Reduced normal-form predicate on `γ : (Fin (2q - 4) → Bool) → α` corresponding to extremal
colourings of `Q_{2q-3}` with constant defect coordinate: at every `v`, all single-coordinate
flips change the colour and `reducedLinkGraph γ v` is a perfect matching of `Fin (2q - 4)`. -/
def IsConstantDefectReduced (q : ℕ) (γ : (Fin (2 * q - 4) → Bool) → α) : Prop :=
  ∀ v : Fin (2 * q - 4) → Bool,
    (∀ k : Fin (2 * q - 4), γ (flipCoord k v) ≠ γ v) ∧
      (⊤ : (reducedLinkGraph γ v).Subgraph).IsPerfectMatching

/-- Unapplied unfolding equation for `IsConstantDefectReduced`. -/
theorem isConstantDefectReduced_def (q : ℕ) (γ : (Fin (2 * q - 4) → Bool) → α) :
    IsConstantDefectReduced q γ =
      ∀ v : Fin (2 * q - 4) → Bool,
        (∀ k : Fin (2 * q - 4), γ (flipCoord k v) ≠ γ v) ∧
          (⊤ : (reducedLinkGraph γ v).Subgraph).IsPerfectMatching := by rfl

/-- Equivalence characterization for `IsConstantDefectReduced`. -/
@[simp, grind =]
theorem isConstantDefectReduced_iff (q : ℕ) (γ : (Fin (2 * q - 4) → Bool) → α) :
    IsConstantDefectReduced q γ ↔
      ∀ v : Fin (2 * q - 4) → Bool,
        (∀ k : Fin (2 * q - 4), γ (flipCoord k v) ≠ γ v) ∧
          (⊤ : (reducedLinkGraph γ v).Subgraph).IsPerfectMatching := by rfl

/-- Condition (i) of `IsConstantDefectReduced q γ` implies that `γ` is a proper colouring of
the `(2q - 4)`-cube `hypercubeGraph (2 * q - 4)`. -/
theorem IsConstantDefectReduced.isProperColoring {q : ℕ}
    {γ : (Fin (2 * q - 4) → Bool) → α} (hγ : IsConstantDefectReduced q γ) :
    (hypercubeGraph (2 * q - 4)).IsProperColoring γ := by
  intro u w hadj heq
  obtain ⟨k, rfl⟩ := hypercubeGraph_adj_iff_exists_update_not.mp hadj
  exact (hγ u).1 k heq.symm

private def reducedLinkGraphIso {q : ℕ} (hq : 2 ≤ q) (j₀ : Fin (2 * q - 3))
    (γ : (Fin (2 * q - 4) → Bool) → α) (v : Fin (2 * q - 4) → Bool) :
    reducedLinkGraph γ v ≃g
      (defenderColoringLink (fun b ↦ γ (deleteOddCoord hq j₀ b))
        ((deleteOddCoord hq j₀).symm v)).induce
        {i : Fin (2 * q - 3) | i ≠ j₀} where
  toEquiv := insertCoordEquiv hq j₀
  map_rel_iff' {k m} := by
    change (defenderColoringLink (fun b ↦ γ (deleteOddCoord hq j₀ b))
        ((deleteOddCoord hq j₀).symm v)).Adj (insertCoordIdx hq j₀ k) (insertCoordIdx hq j₀ m) ↔
      (reducedLinkGraph γ v).Adj k m
    rw [defenderColoringLink_adj, ← deleteOddCoord_symm_flipCoord_flipCoord,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply, reducedLinkGraph_adj,
      (insertCoordIdx_injective hq j₀).ne_iff]

private lemma isPerfectMatching_top_iff_of_iso {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    (⊤ : G.Subgraph).IsPerfectMatching ↔ (⊤ : H.Subgraph).IsPerfectMatching := by
  simp only [Subgraph.isPerfectMatching_iff, Subgraph.top_adj]
  constructor
  · intro h w
    obtain ⟨u, hadj, huniq⟩ := h (e.symm w)
    refine ⟨e u, ?_, fun w' hw' ↦ ?_⟩
    · have hadj' := e.map_adj_iff.mpr hadj
      rwa [e.apply_symm_apply] at hadj'
    · have hw'' : H.Adj (e (e.symm w)) w' := by rwa [e.apply_symm_apply]
      have hu' := huniq (e.symm w') (e.map_adj_iff.mp (by simpa using hw''))
      simpa using congrArg e hu'
  · intro h u
    obtain ⟨w, hadj, huniq⟩ := h (e u)
    refine ⟨e.symm w, ?_, fun u' hu' ↦ ?_⟩
    · have hadj' := e.symm.map_adj_iff.mpr hadj
      rwa [e.symm_apply_apply] at hadj'
    · have hw' := huniq (e u') (e.map_adj_iff.mpr hu')
      simpa using congrArg e.symm hw'

private lemma not_defenderColoringLink_adj_iff_forall_flipCoord_ne {q : ℕ} (hq : 2 ≤ q)
    (j₀ : Fin (2 * q - 3)) (γ : (Fin (2 * q - 4) → Bool) → α)
    (v : Fin (2 * q - 4) → Bool) :
    (∀ j : Fin (2 * q - 3),
      ¬ (defenderColoringLink (fun b ↦ γ (deleteOddCoord hq j₀ b))
          ((deleteOddCoord hq j₀).symm v)).Adj j₀ j) ↔
      ∀ k : Fin (2 * q - 4), γ (flipCoord k v) ≠ γ v := by
  constructor
  · intro hnot k heq
    apply hnot (insertCoordIdx hq j₀ k)
    rw [defenderColoringLink_adj]
    refine ⟨(insertCoordIdx_ne hq j₀ k).symm, ?_⟩
    rw [← deleteOddCoord_symm_flipCoord, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact heq
  · intro hne j hadj
    rw [defenderColoringLink_adj] at hadj
    obtain ⟨hj₀j, heq⟩ := hadj
    obtain ⟨k, hk, _⟩ := existsUnique_insertCoordIdx_eq hq j₀ hj₀j.symm
    subst hk
    rw [← deleteOddCoord_symm_flipCoord, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at heq
    exact hne k heq

/-- Forward direction of the constant-defect reduction: deleting coordinate `j₀` from any
constant-defect extremal `q`-colouring `c` of `Q_{2q-3}` (`2 ≤ q`, `|α| = q`) yields a colouring
on `Fin (2q - 4) → Bool` satisfying `IsConstantDefectReduced q`. -/
theorem isConstantDefectReduced_of_hasConstantDefect {q : ℕ} (hq : 2 ≤ q) [Fintype α]
    (hα : Fintype.card α = q) {j₀ : Fin (2 * q - 3)}
    {c : (Fin (2 * q - 3) → Bool) → α} (hc : HasConstantDefect q j₀ c) :
    IsConstantDefectReduced q (fun v ↦ c ((deleteOddCoord hq j₀).symm v).1) := by
  let γ : (Fin (2 * q - 4) → Bool) → α := fun v ↦ c ((deleteOddCoord hq j₀).symm v).1
  have hcD_eq : (fun b : oddParity (2 * q - 3) ↦ γ (deleteOddCoord hq j₀ b)) =
      fun b ↦ c b.1 := by
    funext b
    simp [γ]
  have hlnf : IsLocalNormalForm q (fun b ↦ γ (deleteOddCoord hq j₀ b)) := by
    rw [hcD_eq]
    exact isLocalNormalForm_restrictOdd hq hα hc.1
  intro v
  let b := (deleteOddCoord hq j₀).symm v
  have hnot_b : ∀ j : Fin (2 * q - 3),
      ¬ (defenderColoringLink (fun u ↦ γ (deleteOddCoord hq j₀ u)) b).Adj j₀ j := by
    rw [hcD_eq]
    exact hc.2 b
  refine ⟨(not_defenderColoringLink_adj_iff_forall_flipCoord_ne hq j₀ γ v).mp hnot_b, ?_⟩
  rw [isPerfectMatching_top_iff_of_iso (reducedLinkGraphIso hq j₀ γ v)]
  obtain ⟨δ, ⟨hδ_iso, hpm⟩, _⟩ :=
    (isNearPerfectMatching_iff_existsUnique_isPerfectMatching _).mp (hlnf b)
  obtain ⟨hmatch, δ', _, hδ'_uniq⟩ := (isNearPerfectMatching_iff _).mp (hlnf b)
  have hj₀_eq : j₀ = δ := (hδ'_uniq j₀ hnot_b).trans (hδ'_uniq δ hδ_iso).symm
  subst hj₀_eq
  exact hpm

/-- Converse direction on `oddParity (2q - 3)`: reinserting coordinate `j₀` into any
`γ : (Fin (2q - 4) → Bool) → α` satisfying `IsConstantDefectReduced q γ` (`2 ≤ q`) yields a
defender-side colouring in local normal form. -/
theorem isLocalNormalForm_of_isConstantDefectReduced {q : ℕ} (hq : 2 ≤ q)
    (j₀ : Fin (2 * q - 3)) {γ : (Fin (2 * q - 4) → Bool) → α}
    (hγ : IsConstantDefectReduced q γ) :
    IsLocalNormalForm q (fun b ↦ γ (deleteOddCoord hq j₀ b)) := by
  intro b
  let v := deleteOddCoord hq j₀ b
  have hb : (deleteOddCoord hq j₀).symm v = b := (deleteOddCoord hq j₀).symm_apply_apply b
  have hnot : ∀ j : Fin (2 * q - 3),
      ¬ (defenderColoringLink (fun u ↦ γ (deleteOddCoord hq j₀ u)) b).Adj j₀ j := by
    rw [← hb]
    exact (not_defenderColoringLink_adj_iff_forall_flipCoord_ne hq j₀ γ v).mpr (hγ v).1
  have hpm : (⊤ : ((defenderColoringLink (fun u ↦ γ (deleteOddCoord hq j₀ u)) b).induce
      {i : Fin (2 * q - 3) | i ≠ j₀}).Subgraph).IsPerfectMatching := by
    rw [← hb]
    exact (isPerfectMatching_top_iff_of_iso (reducedLinkGraphIso hq j₀ γ v)).mp (hγ v).2
  rw [isNearPerfectMatching_iff_existsUnique_isPerfectMatching]
  refine ⟨j₀, ⟨hnot, hpm⟩, fun δ ⟨hδ_iso, _⟩ ↦ ?_⟩
  by_contra hne
  rw [Subgraph.isPerfectMatching_iff] at hpm
  obtain ⟨w, hw, _⟩ := hpm ⟨δ, hne⟩
  exact hδ_iso w.1 (by simpa using hw)

/-- Extending `b ↦ γ (deleteOddCoord hq j₀ b)` (`IsConstantDefectReduced q γ`) across
`localNormalFormEquiv.symm` produces an extremal colouring of `Q_{2q-3}` with constant defect
coordinate `j₀`. -/
theorem hasConstantDefect_localNormalFormEquiv_symm_of_isConstantDefectReduced {q : ℕ}
    (hq : 2 ≤ q) [Fintype α] (hα : Fintype.card α = q) (j₀ : Fin (2 * q - 3))
    {γ : (Fin (2 * q - 4) → Bool) → α} (hγ : IsConstantDefectReduced q γ) :
    HasConstantDefect q j₀
      ((localNormalFormEquiv hq hα).symm
        ⟨fun b ↦ γ (deleteOddCoord hq j₀ b),
          isLocalNormalForm_of_isConstantDefectReduced hq j₀ hγ⟩).1 := by
  let cD : {cD : oddParity (2 * q - 3) → α // IsLocalNormalForm q cD} :=
    ⟨fun b ↦ γ (deleteOddCoord hq j₀ b),
      isLocalNormalForm_of_isConstantDefectReduced hq j₀ hγ⟩
  refine ⟨((localNormalFormEquiv hq hα).symm cD).2, fun b j ↦ ?_⟩
  have hlink : localMatchingField ((localNormalFormEquiv hq hα).symm cD).1 b =
      defenderColoringLink cD.1 b := by
    ext r s
    simp only [localMatchingField_adj, defenderColoringLink_adj]
    refine and_congr_right fun _ ↦ ?_
    rw [localNormalFormEquiv_symm_apply_odd, localNormalFormEquiv_symm_apply_odd]
  rw [hlink]
  let v := deleteOddCoord hq j₀ b
  have hb : (deleteOddCoord hq j₀).symm v = b := (deleteOddCoord hq j₀).symm_apply_apply b
  rw [← hb]
  exact (not_defenderColoringLink_adj_iff_forall_flipCoord_ne hq j₀ γ v).mpr (hγ v).1 j

/-- Canonical constant-defect reduction bijection (`2 ≤ q`, `|α| = q`) between extremal
pair-defensive `q`-colourings of `Q_{2q-3}` with constant defect coordinate `j₀` and reduced
colourings `γ : (Fin (2q - 4) → Bool) → α` satisfying `IsConstantDefectReduced q γ`. -/
noncomputable def constantDefectEquiv {q : ℕ} (hq : 2 ≤ q) [Fintype α]
    (hα : Fintype.card α = q) (j₀ : Fin (2 * q - 3)) :
    {c : (Fin (2 * q - 3) → Bool) → α // HasConstantDefect q j₀ c} ≃
    {γ : (Fin (2 * q - 4) → Bool) → α // IsConstantDefectReduced q γ} where
  toFun c :=
    ⟨fun v ↦ c.1 ((deleteOddCoord hq j₀).symm v).1,
      isConstantDefectReduced_of_hasConstantDefect hq hα c.2⟩
  invFun γ :=
    ⟨((localNormalFormEquiv hq hα).symm
        ⟨fun b ↦ γ.1 (deleteOddCoord hq j₀ b),
          isLocalNormalForm_of_isConstantDefectReduced hq j₀ γ.2⟩).1,
      hasConstantDefect_localNormalFormEquiv_symm_of_isConstantDefectReduced hq hα j₀ γ.2⟩
  left_inv c := by
    apply Subtype.ext
    refine (eq_localNormalFormEquiv_symm_of_restrictOdd_eq hq hα c.2.1 _ fun b ↦ ?_).symm
    simp
  right_inv γ := by
    apply Subtype.ext
    funext v
    simp

/-- Unapplied forward action of `constantDefectEquiv`. -/
theorem constantDefectEquiv_def {q : ℕ} (hq : 2 ≤ q) [Fintype α]
    (hα : Fintype.card α = q) (j₀ : Fin (2 * q - 3)) :
    (constantDefectEquiv hq hα j₀).toFun =
      fun c ↦ ⟨fun v ↦ c.1 ((deleteOddCoord hq j₀).symm v).1,
        isConstantDefectReduced_of_hasConstantDefect hq hα c.2⟩ := by
  funext c
  rfl

/-- Pointwise evaluation of `constantDefectEquiv`. -/
@[simp, grind =]
theorem constantDefectEquiv_apply {q : ℕ} (hq : 2 ≤ q) [Fintype α]
    (hα : Fintype.card α = q) (j₀ : Fin (2 * q - 3))
    (c : {c : (Fin (2 * q - 3) → Bool) → α // HasConstantDefect q j₀ c})
    (v : Fin (2 * q - 4) → Bool) :
    (constantDefectEquiv hq hα j₀ c).1 v = c.1 ((deleteOddCoord hq j₀).symm v).1 := by
  change ((constantDefectEquiv hq hα j₀).toFun c).1 v = _
  rw [constantDefectEquiv_def]

/-- Pointwise evaluation of `(constantDefectEquiv hq hα j₀).symm` on `oddParity (2q - 3)`. -/
@[simp, grind =]
theorem constantDefectEquiv_symm_apply_odd {q : ℕ} (hq : 2 ≤ q) [Fintype α]
    (hα : Fintype.card α = q) (j₀ : Fin (2 * q - 3))
    (γ : {γ : (Fin (2 * q - 4) → Bool) → α // IsConstantDefectReduced q γ})
    (b : oddParity (2 * q - 3)) :
    ((constantDefectEquiv hq hα j₀).symm γ).1 b.1 = γ.1 (deleteOddCoord hq j₀ b) := by
  exact localNormalFormEquiv_symm_apply_odd hq hα _ b

end ConstantDefectReduction

end Papers.arxiv_2609_38993

end
