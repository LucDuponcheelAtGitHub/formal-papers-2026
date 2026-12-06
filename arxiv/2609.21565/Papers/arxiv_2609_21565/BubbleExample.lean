module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lei Li, Jialiang Yan, "Logics of Filter
   Bubbles", arXiv:2609.21565 (v1), https://arxiv.org/abs/2609.21565. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.Hamming
public import Papers.arxiv_2609_21565.DynamicSemantics

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Normalized Hamming Distance and Six-Agent Bubble Formation Example

This module formalizes the normalized Hamming pseudometric $\delta_{\mathrm{H}}$ and the
six-agent filter-bubble formation example (including Figure 1) from Section 4.3 of Li and Yan's
*Logics of Filter Bubbles* (`arXiv:2609.21565v1`), using standard Lean axioms:

- **Normalized Hamming pseudometric**: `hammingProfileDist`
  ($\delta_{\mathrm{H}}(S, T) = (|S \setminus T| + |T \setminus S|) / |P|$), its bridge
  `hammingProfileDist_eq_hammingDist` to Mathlib's `hammingDist`, `hammingProfileDist_finset`,
  and its `IsNormalizedPseudometric` instance `instIsNormalizedPseudometricHamming`.
- **Six-agent initial network model**: `exampleValAtom`, `exampleModel`,
  `exampleModel_isNetworkModel`, `exampleModel_isStaticNetworkModel`, exact distance
  $d_M(a_1, a_2) = 2/3$ (`exampleModel_dist_zero_one`), and initial non-bubble failure
  (`not_exampleModel_isBubble`, `not_exampleModel_modelValid_bubbleFormula`).
- **Four-event feed model**: `exampleFeedSpec`, `exampleFeed_isFeedModel`, and `exampleFeed`.
- **Post-update bubble formation**: verified updated profiles (`100` for $a_1, a_2, a_3$ and `011`
  for $a_4, a_5, a_6$), internal distances $d_{\mathrm{in}} = 0$, cross-boundary distances
  $d_{\mathrm{cross}} = 1$, post-update bubble satisfaction (`exampleModel_feedUpdate_isBubble`),
  and global validity of $\mathbb{F}_{\mathcal{F}}(I; \frac{1}{3}, \frac{2}{3})$
  (`exampleModel_dynModelValid_bubbleFormation`).

## Main declarations

- `Papers.arxiv_2609_21565.hammingProfileDist`,
  `Papers.arxiv_2609_21565.hammingProfileDist_eq_hammingDist`,
  `Papers.arxiv_2609_21565.hammingProfileDist_finset`,
  `Papers.arxiv_2609_21565.instIsNormalizedPseudometricHamming`
- `Papers.arxiv_2609_21565.exampleModel`,
  `Papers.arxiv_2609_21565.exampleModel_dist_zero_one`,
  `Papers.arxiv_2609_21565.not_exampleModel_isBubble`,
  `Papers.arxiv_2609_21565.not_exampleModel_modelValid_bubbleFormula`
- `Papers.arxiv_2609_21565.exampleFeedSpec`,
  `Papers.arxiv_2609_21565.exampleFeed_isFeedModel`,
  `Papers.arxiv_2609_21565.exampleFeed`
- `Papers.arxiv_2609_21565.exampleModel_feedUpdate_isBubble`,
  `Papers.arxiv_2609_21565.exampleModel_dynModelValid_bubbleFormation`

## Source correspondence

- `main.tex`:
  - Section 4.3 (Eq. (4.8), Figure 1)

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_21565

universe uP

/-! ### Normalized Hamming Pseudometric on Attitude Profiles -/

section HammingProfileDist

/-- Normalized Hamming distance
$\delta_{\mathrm{H}}(S, T) = \frac{|S \setminus T| + |T \setminus S|}{|P|}$
on attitude profiles $S, T \subseteq P$ for a finite proposition set $P$ (normalized over nonempty
$P$). -/
@[expose] noncomputable def hammingProfileDist {P : Type uP} [Fintype P]
    (S T : Set P) : ℝ := by
  classical
  exact (((S.toFinset \ T.toFinset).card + (T.toFinset \ S.toFinset).card : ℕ) : ℝ) /
    (Fintype.card P : ℝ)

/-- Definitional expansion of `hammingProfileDist`. -/
lemma hammingProfileDist_def {P : Type uP} [Fintype P] (S T : Set P) :
    hammingProfileDist S T = by
      classical
      exact (((S.toFinset \ T.toFinset).card + (T.toFinset \ S.toFinset).card : ℕ) : ℝ) /
        (Fintype.card P : ℝ) :=
  rfl

/-- Bridge between `hammingProfileDist` on sets and Mathlib's `hammingDist` on Boolean
indicator vectors. -/
theorem hammingProfileDist_eq_hammingDist {P : Type uP} [Fintype P]
    (S T : Set P) :
    hammingProfileDist S T =
      (hammingDist (fun p : P ↦ @decide (p ∈ S) (Classical.propDecidable _))
        (fun p : P ↦ @decide (p ∈ T) (Classical.propDecidable _)) : ℝ) /
        (Fintype.card P : ℝ) := by
  classical
  rw [hammingProfileDist_def]
  congr 1
  norm_cast
  let S₀ : Finset P := S.toFinset
  let T₀ : Finset P := T.toFinset
  let x : P → Bool := fun p ↦ @decide (p ∈ S) (Classical.propDecidable _)
  let y : P → Bool := fun p ↦ @decide (p ∈ T) (Classical.propDecidable _)
  have hcard : (S₀ \ T₀).card + (T₀ \ S₀).card = ((S₀ \ T₀) ∪ (T₀ \ S₀)).card :=
    (Finset.card_union_of_disjoint disjoint_sdiff_sdiff).symm
  rw [hcard, hammingDist]
  congr 1
  ext p
  by_cases hpS : p ∈ S <;> by_cases hpT : p ∈ T <;>
    simp [S₀, T₀, hpS, hpT]

/-- Normalized Hamming distance evaluated on `Finset P` attitude profiles. -/
theorem hammingProfileDist_finset {P : Type uP} [Fintype P] [DecidableEq P]
    (S T : Finset P) :
    hammingProfileDist (S : Set P) (T : Set P) =
      (((S \ T).card + (T \ S).card : ℕ) : ℝ) / (Fintype.card P : ℝ) := by
  classical
  rw [hammingProfileDist_def]
  congr 3
  · congr 1
    ext p
    simp
  · congr 1
    ext p
    simp

/-- The normalized Hamming distance `hammingProfileDist` is a normalized pseudometric on
$\wp(P)$ for every nonempty finite set $P$. -/
instance instIsNormalizedPseudometricHamming {P : Type uP} [Fintype P] [Nonempty P] :
    IsNormalizedPseudometric (hammingProfileDist (P := P)) where
  le_one S T := by
    rw [hammingProfileDist_eq_hammingDist]
    have hpos : (0 : ℝ) < (Fintype.card P : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    rw [div_le_one hpos]
    exact Nat.cast_le.mpr hammingDist_le_card_fintype
  self S := by
    rw [hammingProfileDist_eq_hammingDist, hammingDist_self, Nat.cast_zero, zero_div]
  symm S T := by
    rw [hammingProfileDist_eq_hammingDist, hammingProfileDist_eq_hammingDist, hammingDist_comm]
  triangle S T U := by
    rw [hammingProfileDist_eq_hammingDist, hammingProfileDist_eq_hammingDist,
      hammingProfileDist_eq_hammingDist, ← add_div]
    have hpos : (0 : ℝ) < (Fintype.card P : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    rw [div_le_div_iff_of_pos_right hpos, ← Nat.cast_add]
    exact Nat.cast_le.mpr (hammingDist_triangle _ _ _)

end HammingProfileDist

/-! ### Concrete Six-Agent Setup and Initial Non-Bubble Failure -/

section InitialSixAgentModel

/-- Bubble nominal set $I = \{i_1, i_2, i_3\}$ encoded as $\{0, 1, 2\} \subseteq \mathrm{Fin}\ 6$.
-/
@[expose] def exampleGroup : Finset (Fin 6) := {0, 1, 2}

/-- Definitional expansion of `exampleGroup`. -/
lemma exampleGroup_def : exampleGroup = ({0, 1, 2} : Finset (Fin 6)) := rfl

/-- Cohesion threshold $\varepsilon = \frac{1}{3} \in G$ for resolution $m = 3$. -/
@[expose] def exampleEps : ThresholdGrid 3 := ThresholdGrid.ofNatLe 3 1 (by decide)

/-- Definitional expansion of `exampleEps`. -/
lemma exampleEps_def : exampleEps = ThresholdGrid.ofNatLe 3 1 (by decide) := rfl

/-- Separation threshold $\eta = \frac{2}{3} \in G$ for resolution $m = 3$. -/
@[expose] def exampleEta : ThresholdGrid 3 := ThresholdGrid.ofNatLe 3 2 (by decide)

/-- Definitional expansion of `exampleEta`. -/
lemma exampleEta_def : exampleEta = ThresholdGrid.ofNatLe 3 2 (by decide) := rfl

/-- The group $I = \{0, 1, 2\}$ is nonempty. -/
theorem exampleGroup_nonempty : exampleGroup.Nonempty := ⟨0, by decide⟩

/-- The threshold parameters satisfy $\varepsilon < \eta$. -/
theorem exampleEps_lt_exampleEta : exampleEps < exampleEta := by
  rw [ThresholdGrid.lt_iff_toRat_lt, exampleEps_def, exampleEta_def,
    ThresholdGrid.toRat_ofNatLe, ThresholdGrid.toRat_ofNatLe]
  norm_num

/-- Initial atomic valuation $V$ assigning profiles $100, 010, 001, 110, 101, 011$ (in order
$p_1, p_2, p_3$) to agents $a_1, \dots, a_6$. -/
@[expose] def exampleValAtom : Fin 3 → Set (Fin 6)
  | 0 => {0, 3, 4}
  | 1 => {1, 3, 5}
  | 2 => {2, 4, 5}

/-- Atomic valuation of $p_1$. -/
@[simp] theorem exampleValAtom_zero : exampleValAtom 0 = ({0, 3, 4} : Set (Fin 6)) := rfl

/-- Atomic valuation of $p_2$. -/
@[simp] theorem exampleValAtom_one : exampleValAtom 1 = ({1, 3, 5} : Set (Fin 6)) := rfl

/-- Atomic valuation of $p_3$. -/
@[simp] theorem exampleValAtom_two : exampleValAtom 2 = ({2, 4, 5} : Set (Fin 6)) := rfl

/-- Initial network model $M$ for the six-agent example under the normalized Hamming distance
$\delta_{\mathrm{H}}$. -/
@[expose] noncomputable def exampleModel : StaticModel (Fin 3) (Fin 6) 3 :=
  StaticModel.ofAttitude (Fin 6) (Equiv.refl _) exampleValAtom hammingProfileDist

/-- Definitional expansion of `exampleModel`. -/
lemma exampleModel_def :
    exampleModel =
      StaticModel.ofAttitude (Fin 6) (Equiv.refl _) exampleValAtom hammingProfileDist :=
  rfl

/-- `exampleModel` is a network model relative to `hammingProfileDist`. -/
instance exampleModel_isNetworkModel : IsNetworkModel hammingProfileDist exampleModel :=
  StaticModel.isNetworkModel_ofAttitude (Fin 6) (Equiv.refl _) exampleValAtom hammingProfileDist

/-- `exampleModel` is a static network model. -/
instance exampleModel_isStaticNetworkModel : IsStaticNetworkModel exampleModel :=
  isStaticNetworkModel_of_isNetworkModel hammingProfileDist exampleModel

@[simp]
private theorem exampleModel_satisfies_atom (a : Fin 6) (p : Fin 3) :
    exampleModel.Satisfies a (.atom p) ↔ a ∈ exampleValAtom p :=
  Iff.rfl

@[simp]
private theorem exampleModel_satisfies_nom (a i : Fin 6) :
    exampleModel.Satisfies a (.nom i) ↔ a = i :=
  Iff.rfl

@[simp]
private theorem exampleModel_satisfies_neg (a : Fin 6) (φ : StaticFormula (Fin 3) (Fin 6) 3) :
    exampleModel.Satisfies a (.neg φ) ↔ ¬ exampleModel.Satisfies a φ :=
  Iff.rfl

@[simp]
private theorem exampleModel_satisfies_and (a : Fin 6)
    (φ ψ : StaticFormula (Fin 3) (Fin 6) 3) :
    exampleModel.Satisfies a (.and φ ψ) ↔
      exampleModel.Satisfies a φ ∧ exampleModel.Satisfies a ψ :=
  Iff.rfl

@[simp]
private theorem exampleModel_satisfies_or (a : Fin 6)
    (φ ψ : StaticFormula (Fin 3) (Fin 6) 3) :
    exampleModel.Satisfies a (φ.or ψ) ↔
      exampleModel.Satisfies a φ ∨ exampleModel.Satisfies a ψ :=
  StaticModel.satisfies_or exampleModel a φ ψ

@[simp]
private theorem exampleModel_satisfies_top (a : Fin 6) :
    exampleModel.Satisfies a StaticFormula.top :=
  StaticModel.satisfies_top exampleModel a

@[simp]
private theorem exampleModel_not_satisfies_bot (a : Fin 6) :
    ¬ exampleModel.Satisfies a StaticFormula.bot :=
  StaticModel.not_satisfies_bot exampleModel a

@[simp]
private theorem exampleModel_mem_attitudeSet (a : Fin 6) (p : Fin 3) :
    p ∈ exampleModel.attitudeSet a ↔ a ∈ exampleValAtom p :=
  Iff.rfl

private theorem exampleModel_attitudeSet_zero :
    exampleModel.attitudeSet (0 : Fin 6) = (({0} : Finset (Fin 3)) : Set (Fin 3)) := by
  ext p
  fin_cases p <;> simp

private theorem exampleModel_attitudeSet_one :
    exampleModel.attitudeSet (1 : Fin 6) = (({1} : Finset (Fin 3)) : Set (Fin 3)) := by
  ext p
  fin_cases p <;> simp

/-- Exact initial distance $d_M(a_1, a_2) = \frac{2}{3} = \eta$ between agents `0` and `1`. -/
theorem exampleModel_dist_zero_one : exampleModel.dist (0 : Fin 6) (1 : Fin 6) = exampleEta := by
  rw [StaticModel.dist_of_isNetworkModel hammingProfileDist exampleModel (0 : Fin 6) (1 : Fin 6),
    exampleModel_attitudeSet_zero, exampleModel_attitudeSet_one, hammingProfileDist_finset]
  have hcard : ({0} \ {1} : Finset (Fin 3)).card + ({1} \ {0} : Finset (Fin 3)).card = 2 := by
    decide
  rw [hcard, Fintype.card_fin]
  ext
  have hle : ((2 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) ≤ 1 := by norm_num
  have hceil : (gridCeil 3 (((2 : ℕ) : ℝ) / ((3 : ℕ) : ℝ))).toReal =
      (Nat.ceil ((3 : ℝ) * (((2 : ℕ) : ℝ) / ((3 : ℕ) : ℝ))) : ℝ) / 3 :=
    gridCeil_toReal_eq_ceil_div 3 hle
  apply Rat.cast_injective (α := ℝ)
  rw [← ThresholdGrid.toReal_def, ← ThresholdGrid.toReal_def, hceil, exampleEta_def,
    ThresholdGrid.toReal_ofNatLe]
  have hmul : (3 : ℝ) * (((2 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) = 2 := by norm_num
  rw [hmul]
  have hnat : Nat.ceil ((2 : ℝ)) = 2 := by norm_num
  rw [hnat]
  norm_num

/-- Initial distance $d_M(a_1, a_2) > 0$ in `exampleModel`. -/
theorem exampleModel_dist_zero_one_pos :
    (0 : ThresholdGrid 3) < exampleModel.dist (0 : Fin 6) (1 : Fin 6) := by
  rw [exampleModel_dist_zero_one, ThresholdGrid.lt_iff_toRat_lt, exampleEta_def,
    ThresholdGrid.toRat_zero, ThresholdGrid.toRat_ofNatLe]
  norm_num

/-- Initially $F_I^M$ fails to be a $(\frac{1}{3}, \frac{2}{3})$-bubble because
$d_M(a_1, a_2) = \frac{2}{3} > \frac{1}{3}$. -/
theorem not_exampleModel_isBubble :
    ¬ exampleModel.IsBubble exampleGroup exampleEps exampleEta := by
  intro hbub
  have h0 : (0 : Fin 6) ∈ exampleModel.groupAgents exampleGroup :=
    (exampleModel.mem_groupAgents_iff exampleGroup (0 : Fin 6)).mpr ⟨0, by decide, rfl⟩
  have h1 : (1 : Fin 6) ∈ exampleModel.groupAgents exampleGroup :=
    (exampleModel.mem_groupAgents_iff exampleGroup (1 : Fin 6)).mpr ⟨1, by decide, rfl⟩
  have hle : exampleModel.dist (0 : Fin 6) (1 : Fin 6) ≤ exampleEps :=
    hbub.2.2.1 (0 : Fin 6) h0 (1 : Fin 6) h1
  rw [exampleModel_dist_zero_one, ThresholdGrid.le_iff_toRat_le, exampleEta_def, exampleEps_def,
    ThresholdGrid.toRat_ofNatLe, ThresholdGrid.toRat_ofNatLe] at hle
  norm_num at hle

/-- Consequently, $M \not\models B_I^{\frac{1}{3}, \frac{2}{3}}$. -/
theorem not_exampleModel_modelValid_bubbleFormula :
    ¬ exampleModel.ModelValid (StaticFormula.bubbleFormula exampleGroup exampleEps exampleEta) :=
  (modelValid_bubbleFormula_iff exampleModel exampleGroup_nonempty
    exampleEps_lt_exampleEta).not.mpr not_exampleModel_isBubble

end InitialSixAgentModel

/-! ### Concrete Four-Event Feed Model -/

section ExampleFeedModel

/-- Preconditions for the concrete four-event feed model $\mathcal{F}$. -/
@[expose] def examplePre : Fin 4 → StaticFormula (Fin 3) (Fin 6) 3
  | 0 => .nom 0
  | 1 => .nom 1
  | 2 => .nom 2
  | 3 => ((StaticFormula.nom 3).or (.nom 4)).or (.nom 5)

/-- Postconditions for the concrete four-event feed model $\mathcal{F}$. -/
@[expose] noncomputable def examplePost : Fin 4 → Fin 3 → StaticFormula (Fin 3) (Fin 6) 3
  | 0, 0 => StaticFormula.top
  | 0, 1 => StaticFormula.bot
  | 0, 2 => .atom 2
  | 1, 0 => .atom 1
  | 1, 1 => .neg (.atom 1)
  | 1, 2 => .and (.atom 0) (.atom 2)
  | 2, 0 => (StaticFormula.atom 0).or (.atom 2)
  | 2, 1 => .and (.atom 0) (.atom 1)
  | 2, 2 => .neg (.atom 2)
  | 3, 0 => .and (.atom 0) (.and (.atom 1) (.atom 2))
  | 3, 1 => (StaticFormula.atom 0).or ((StaticFormula.atom 1).or (.atom 2))
  | 3, 2 =>
    (StaticFormula.and (.atom 0) (.atom 1)).or
      ((StaticFormula.and (.atom 0) (.atom 2)).or (.and (.atom 1) (.atom 2)))

/-- Feed specification $\mathcal{F} = (E, \pre, \post)$ with four events $e_0, e_1, e_2, e_3$. -/
@[expose] noncomputable def exampleFeedSpec : FeedSpec (Fin 3) (Fin 6) 3 where
  Event := Fin 4
  fintypeEvent := inferInstance
  defaultEvent := 0
  pre := examplePre
  post := examplePost

/-- Definitional expansion of `exampleFeedSpec.pre`. -/
lemma exampleFeedSpec_pre_def : exampleFeedSpec.pre = examplePre := rfl

/-- Definitional expansion of `exampleFeedSpec.post`. -/
lemma exampleFeedSpec_post_def : exampleFeedSpec.post = examplePost := rfl

/-- `exampleFeedSpec` satisfies joint exhaustivity and pairwise incompatibility, so it defines a
valid feed model. -/
theorem exampleFeed_isFeedModel : IsFeedModel exampleFeedSpec where
  exhaustive := by
    intro M _ a _
    rw [StaticModel.satisfies_bigOr]
    obtain ⟨k, rfl⟩ := M.denote.surjective a
    fin_cases k
    · exact ⟨(0 : Fin 4), Finset.mem_univ _, by simp [exampleFeedSpec_pre_def, examplePre]⟩
    · exact ⟨(1 : Fin 4), Finset.mem_univ _, by simp [exampleFeedSpec_pre_def, examplePre]⟩
    · exact ⟨(2 : Fin 4), Finset.mem_univ _, by simp [exampleFeedSpec_pre_def, examplePre]⟩
    · exact ⟨(3 : Fin 4), Finset.mem_univ _, by simp [exampleFeedSpec_pre_def, examplePre]⟩
    · exact ⟨(3 : Fin 4), Finset.mem_univ _, by simp [exampleFeedSpec_pre_def, examplePre]⟩
    · exact ⟨(3 : Fin 4), Finset.mem_univ _, by simp [exampleFeedSpec_pre_def, examplePre]⟩
  exclusive := by
    intro e₁ e₂ hne M _ a _
    rw [StaticModel.satisfies_neg, StaticModel.satisfies_and]
    rintro ⟨h₁, h₂⟩
    obtain ⟨k, rfl⟩ := M.denote.surjective a
    fin_cases e₁ <;> fin_cases e₂
    all_goals try exact hne rfl
    all_goals
      fin_cases k <;> simp [exampleFeedSpec_pre_def, examplePre] at h₁ h₂

/-- The concrete four-event feed model $\mathcal{F}$. -/
@[expose] noncomputable def exampleFeed : FeedModel (Fin 3) (Fin 6) 3 :=
  ⟨exampleFeedSpec, exampleFeed_isFeedModel⟩

/-- Definitional expansion of `exampleFeed`. -/
lemma exampleFeed_def : exampleFeed = ⟨exampleFeedSpec, exampleFeed_isFeedModel⟩ := rfl

end ExampleFeedModel

/-! ### Post-Update Profiles, Distances, and Filter-Bubble Formation (Figure 1) -/

section PostUpdateVerification

/-- Unique event selected by `exampleFeed` at each agent $a_1, \dots, a_6$ in `exampleModel`. -/
theorem exampleFeed_selectedEvent (a : Fin 6) :
    exampleFeed.selectedEvent exampleModel a =
      match a with
      | 0 => (0 : Fin 4)
      | 1 => (1 : Fin 4)
      | 2 => (2 : Fin 4)
      | 3 => (3 : Fin 4)
      | 4 => (3 : Fin 4)
      | 5 => (3 : Fin 4) := by
  symm
  apply exampleFeed.eq_selectedEvent_of_satisfies exampleModel a
  change exampleModel.Satisfies a
    (examplePre (match a with
      | 0 => (0 : Fin 4)
      | 1 => (1 : Fin 4)
      | 2 => (2 : Fin 4)
      | 3 => (3 : Fin 4)
      | 4 => (3 : Fin 4)
      | 5 => (3 : Fin 4)))
  fin_cases a <;> simp [examplePre]

/-- Updated attitude profile of every agent $a \in \mathrm{Fin}\ 6$ in $M \otimes \mathcal{F}$. -/
theorem exampleModel_feedUpdate_attitudeSet (a : Fin 6) :
    (exampleModel.feedUpdate exampleFeed hammingProfileDist).attitudeSet a =
      match a with
      | 0 | 1 | 2 => (({0} : Finset (Fin 3)) : Set (Fin 3))
      | 3 | 4 | 5 => (({1, 2} : Finset (Fin 3)) : Set (Fin 3)) := by
  ext p
  change exampleModel.Satisfies a (examplePost (exampleFeed.selectedEvent exampleModel a) p) ↔ _
  rw [exampleFeed_selectedEvent a]
  fin_cases a <;> fin_cases p <;> simp [examplePost]

/-- Every member $a \in F_I^{M \otimes \mathcal{F}}$ ($a_1, a_2, a_3$) receives updated attitude
profile `100`, i.e. $\{p_1\}$. -/
theorem exampleModel_feedUpdate_attitudeSet_mem_group {a : Fin 6}
    (ha : a ∈ (exampleModel.feedUpdate exampleFeed hammingProfileDist).groupAgents exampleGroup) :
    (exampleModel.feedUpdate exampleFeed hammingProfileDist).attitudeSet a =
      (({0} : Finset (Fin 3)) : Set (Fin 3)) := by
  rcases (StaticModel.mem_groupAgents_iff
    (exampleModel.feedUpdate exampleFeed hammingProfileDist) exampleGroup a).mp ha with
    ⟨i, hi, heq⟩
  have hai : a = i := heq
  subst hai
  rw [exampleModel_feedUpdate_attitudeSet]
  fin_cases a <;> simp [exampleGroup_def] at hi ⊢

/-- Every outsider $a \notin F_I^{M \otimes \mathcal{F}}$ ($a_4, a_5, a_6$) receives updated
attitude profile `011`, i.e. $\{p_2, p_3\}$. -/
theorem exampleModel_feedUpdate_attitudeSet_notMem_group {a : Fin 6}
    (ha : a ∉ (exampleModel.feedUpdate exampleFeed hammingProfileDist).groupAgents exampleGroup) :
    (exampleModel.feedUpdate exampleFeed hammingProfileDist).attitudeSet a =
      (({1, 2} : Finset (Fin 3)) : Set (Fin 3)) := by
  have ha' : a ∉ exampleGroup := by
    intro hmem
    exact ha ((StaticModel.mem_groupAgents_iff
      (exampleModel.feedUpdate exampleFeed hammingProfileDist) exampleGroup a).mpr ⟨a, hmem, rfl⟩)
  rw [exampleModel_feedUpdate_attitudeSet]
  fin_cases a <;> simp [exampleGroup_def] at ha' ⊢

/-- Explicit updated profile `100` for agents `0, 1, 2` ($a_1, a_2, a_3$). -/
theorem exampleModel_feedUpdate_attitudeSet_group_agents :
    (exampleModel.feedUpdate exampleFeed hammingProfileDist).attitudeSet (0 : Fin 6) =
        (({0} : Finset (Fin 3)) : Set (Fin 3)) ∧
      (exampleModel.feedUpdate exampleFeed hammingProfileDist).attitudeSet (1 : Fin 6) =
        (({0} : Finset (Fin 3)) : Set (Fin 3)) ∧
      (exampleModel.feedUpdate exampleFeed hammingProfileDist).attitudeSet (2 : Fin 6) =
        (({0} : Finset (Fin 3)) : Set (Fin 3)) :=
  ⟨exampleModel_feedUpdate_attitudeSet 0,
    exampleModel_feedUpdate_attitudeSet 1,
    exampleModel_feedUpdate_attitudeSet 2⟩

/-- Explicit updated profile `011` for agents `3, 4, 5` ($a_4, a_5, a_6$). -/
theorem exampleModel_feedUpdate_attitudeSet_outsider_agents :
    (exampleModel.feedUpdate exampleFeed hammingProfileDist).attitudeSet (3 : Fin 6) =
        (({1, 2} : Finset (Fin 3)) : Set (Fin 3)) ∧
      (exampleModel.feedUpdate exampleFeed hammingProfileDist).attitudeSet (4 : Fin 6) =
        (({1, 2} : Finset (Fin 3)) : Set (Fin 3)) ∧
      (exampleModel.feedUpdate exampleFeed hammingProfileDist).attitudeSet (5 : Fin 6) =
        (({1, 2} : Finset (Fin 3)) : Set (Fin 3)) :=
  ⟨exampleModel_feedUpdate_attitudeSet 3,
    exampleModel_feedUpdate_attitudeSet 4,
    exampleModel_feedUpdate_attitudeSet 5⟩

/-- The updated model $M \otimes \mathcal{F}$ is a network model relative to `hammingProfileDist`.
-/
instance exampleModelUpdated_isNetworkModel :
    IsNetworkModel hammingProfileDist
      (exampleModel.feedUpdate exampleFeed hammingProfileDist) :=
  isNetworkModel_feedUpdate hammingProfileDist exampleModel exampleFeed

/-- The updated model $M \otimes \mathcal{F}$ is a static network model. -/
instance exampleModelUpdated_isStaticNetworkModel :
    IsStaticNetworkModel (exampleModel.feedUpdate exampleFeed hammingProfileDist) :=
  isStaticNetworkModel_feedUpdate hammingProfileDist exampleModel exampleFeed

/-- All internal distances within $F_I^{M \otimes \mathcal{F}}$ equal $0$ ($d_{\mathrm{in}} = 0$).
-/
theorem exampleModel_feedUpdate_dist_in {a b : Fin 6}
    (ha : a ∈ (exampleModel.feedUpdate exampleFeed hammingProfileDist).groupAgents exampleGroup)
    (hb : b ∈ (exampleModel.feedUpdate exampleFeed hammingProfileDist).groupAgents exampleGroup) :
    (exampleModel.feedUpdate exampleFeed hammingProfileDist).dist a b = 0 := by
  rw [StaticModel.dist_of_isNetworkModel hammingProfileDist
    (exampleModel.feedUpdate exampleFeed hammingProfileDist) a b,
    exampleModel_feedUpdate_attitudeSet_mem_group ha,
    exampleModel_feedUpdate_attitudeSet_mem_group hb,
    IsNormalizedPseudometric.self (δ := hammingProfileDist), gridCeil_zero]

/-- All cross-boundary distances between $F_I^{M \otimes \mathcal{F}}$ and
$A \setminus F_I^{M \otimes \mathcal{F}}$ equal $1$ ($d_{\mathrm{cross}} = 1$). -/
theorem exampleModel_feedUpdate_dist_cross {a c : Fin 6}
    (ha : a ∈ (exampleModel.feedUpdate exampleFeed hammingProfileDist).groupAgents exampleGroup)
    (hc : c ∉ (exampleModel.feedUpdate exampleFeed hammingProfileDist).groupAgents exampleGroup) :
    (exampleModel.feedUpdate exampleFeed hammingProfileDist).dist a c = 1 := by
  rw [StaticModel.dist_of_isNetworkModel hammingProfileDist
    (exampleModel.feedUpdate exampleFeed hammingProfileDist) a c,
    exampleModel_feedUpdate_attitudeSet_mem_group ha,
    exampleModel_feedUpdate_attitudeSet_notMem_group hc,
    hammingProfileDist_finset]
  have hcard : ({0} \ {1, 2} : Finset (Fin 3)).card +
      ({1, 2} \ {0} : Finset (Fin 3)).card = 3 := by
    decide
  rw [hcard, Fintype.card_fin]
  have hdiv : ((3 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) = 1 := by norm_num
  rw [hdiv]
  ext
  apply Rat.cast_injective (α := ℝ)
  rw [← ThresholdGrid.toReal_def, ← ThresholdGrid.toReal_def, ThresholdGrid.toReal_one,
    gridCeil_toReal_eq_ceil_div 3 (le_rfl : (1 : ℝ) ≤ 1)]
  have hnat : Nat.ceil (((3 : ℕ) : ℝ) * 1) = 3 := by norm_num
  rw [hnat]
  norm_num

/-- In $M \otimes \mathcal{F}$, $F_I^{M \otimes \mathcal{F}}$ forms a
$(\frac{1}{3}, \frac{2}{3})$-filter bubble. -/
theorem exampleModel_feedUpdate_isBubble :
    (exampleModel.feedUpdate exampleFeed hammingProfileDist).IsBubble
      exampleGroup exampleEps exampleEta := by
  refine ⟨exampleGroup_nonempty, exampleEps_lt_exampleEta, fun a ha b hb ↦ ?_, fun a ha c hc ↦ ?_⟩
  · rw [exampleModel_feedUpdate_dist_in ha hb]
    exact ThresholdGrid.zero_le exampleEps
  · rw [exampleModel_feedUpdate_dist_cross ha hc, ThresholdGrid.lt_iff_toRat_lt, exampleEta_def,
      ThresholdGrid.toRat_ofNatLe, ThresholdGrid.toRat_one]
    norm_num

/-- The initial six-agent network model globally satisfies the bubble-formation formula
$M \models \mathbb{F}_{\mathcal{F}}(I; \frac{1}{3}, \frac{2}{3})$. -/
theorem exampleModel_dynModelValid_bubbleFormation :
    exampleModel.DynModelValid hammingProfileDist
      (DynamicFormula.bubbleFormation ⟨exampleFeed, Set.mem_singleton _⟩
        exampleGroup exampleEps exampleEta) :=
  (dynModelValid_bubbleFormation_iff exampleModel hammingProfileDist
    ⟨exampleFeed, Set.mem_singleton _⟩ exampleGroup_nonempty exampleEps_lt_exampleEta).mpr
    ⟨not_exampleModel_isBubble, exampleModel_feedUpdate_isBubble⟩

end PostUpdateVerification

end Papers.arxiv_2609_21565
