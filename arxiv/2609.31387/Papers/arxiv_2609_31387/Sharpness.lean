module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ilya Gorshkov, "On the order of a finite group with trivial centre and bounded conjugacy classes",
arXiv:2609.31387 (arXiv:2609.31387v1), https://arxiv.org/abs/2609.31387. Original paper copyright
(c) 2026 Ilya Gorshkov, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.GroupTheory.BoundedConjugacy.Basic
public import PaperLib.GroupTheory.SpecificGroups.Affine
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.GroupTheory.Solvable

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.Algebra.Group.ULift
import Mathlib.Tactic.NormNum.Prime
import Papers.arxiv_2609_31387.MainTheorem
import Papers.arxiv_2609_31387.Preliminaries
import TauCeti.Algebra.Group.Conj

/-!
# Extremal Affine Groups, Log Ratios, Conjecture Reductions, and Open Questions

This module formalizes the centerless BFC conjectures and Grün reduction, the extremal affine
family $\mathrm{AGL}(1, q) = \mathbb{F}_q \rtimes \mathbb{F}_q^\times$ attaining $|G| = n^2 - n$,
its solvability and non-perfection, the asymptotic limit $\log |\mathrm{AGL}(1, q)| / \log q \to 2$,
the concrete verification of the extremal table entries $\mathrm{AGL}(1, 19)$ and
$\mathrm{AGL}(1, 32)$, intended-domain non-vacuity checks for the main theorem, and the open
questions of Ilya Gorshkov's preprint *"On the order of a finite group with trivial centre and
bounded conjugacy classes"* (`arXiv:2609.31387v1`, `centerless-bfc-en_1.tex`), strictly inside
`namespace Papers.arxiv_2609_31387`.

Note on axiom dependencies and scope: every declaration in this module except the intended-domain
instantiations of the main $n^{64 (\log_2 n)^5}$ theorem
(`main_theorem_witness_affine_zmod_three`, `main_theorem_witness_affine_galoisField_two_two`) is
proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). The
exhaustive GAP computer search across all centerless finite groups of order at most $1000$ in
Section 4 is outside the scope of this formalization; the two extremal table entries
$\mathrm{AGL}(1, 19)$ ($|G| = 342$, $n = 19$, ratio $\approx 1.9816$) and $\mathrm{AGL}(1, 32)$
($|G| = 992$, $n = 32$, ratio $\approx 1.9908$) are verified formally.

## Main declarations

- **Centerless BFC conjectures and Grün reduction (Conjectures 5–6, Corollaries 7 and 17)**:
  `Papers.arxiv_2609_31387.neumannVaughanLeeConjecture_iff`,
  `Papers.arxiv_2609_31387.CenterlessBFCConjecture`,
  `Papers.arxiv_2609_31387.centerlessBFCConjecture_def`,
  `Papers.arxiv_2609_31387.centerlessBFCConjecture_iff`,
  `Papers.arxiv_2609_31387.natCard_le_sq_sub_of_subsingleton`,
  `Papers.arxiv_2609_31387.not_natCard_le_sq_sub_punit_one`,
  `Papers.arxiv_2609_31387.centerlessBFCConjecture_iff_two_le`,
  `Papers.arxiv_2609_31387.centerlessBFCConjecture_iff_bfcNumber`,
  `Papers.arxiv_2609_31387.centerlessBFCConjecture_univ_iff`,
  `Papers.arxiv_2609_31387.index_center_le_sq_sub_of_centerlessBFCConjecture`,
  `Papers.arxiv_2609_31387.natCard_le_sq_of_centerlessBFCConjecture`,
  `Papers.arxiv_2609_31387.centerlessBFCConjecture_implies_neumannVaughanLee`.
- **Extremal affine series $\mathrm{AGL}(1, q)$ (Proposition 16, Remark 18, non-vacuity)**:
  `Papers.arxiv_2609_31387.conj_left_toAdd_affineGroup`,
  `Papers.arxiv_2609_31387.conj_right_affineGroup`,
  `Papers.arxiv_2609_31387.carrier_conjClass_affineGroup_of_right_eq_one`,
  `Papers.arxiv_2609_31387.carrier_conjClass_affineGroup_of_right_ne_one`,
  `Papers.arxiv_2609_31387.ncard_conjClass_affineGroup_of_eq_one`,
  `Papers.arxiv_2609_31387.ncard_conjClass_affineGroup_of_right_eq_one`,
  `Papers.arxiv_2609_31387.ncard_conjClass_affineGroup_of_right_ne_one`,
  `Papers.arxiv_2609_31387.nontrivial_affineGroup`,
  `Papers.arxiv_2609_31387.center_eq_bot_affineGroup`,
  `Papers.arxiv_2609_31387.isNBFC_card_affineGroup`,
  `Papers.arxiv_2609_31387.bfcNumber_affineGroup`,
  `Papers.arxiv_2609_31387.prop_agl`,
  `Papers.arxiv_2609_31387.prop_agl_prime_pow`,
  `Papers.arxiv_2609_31387.isSolvable_affineGroup`,
  `Papers.arxiv_2609_31387.not_isPerfect_affineGroup`,
  `Papers.arxiv_2609_31387.main_theorem_witness_affine_zmod_three`,
  `Papers.arxiv_2609_31387.main_theorem_witness_affine_galoisField_two_two`.
- **Logarithmic ratio limit and table checks (Section 4)**:
  `Papers.arxiv_2609_31387.logb_ratio_eq_log_ratio`,
  `Papers.arxiv_2609_31387.log_ratio_affineGroup`,
  `Papers.arxiv_2609_31387.log_ratio_affineGroup_tendsto_two`,
  `Papers.arxiv_2609_31387.exists_prime_pow_affineGroup_log_ratio_gt`,
  `Papers.arxiv_2609_31387.agl_nineteen_spec`,
  `Papers.arxiv_2609_31387.agl_nineteen_log_ratio_bounds`,
  `Papers.arxiv_2609_31387.agl_thirtyTwo_spec`,
  `Papers.arxiv_2609_31387.agl_thirtyTwo_log_ratio_bounds`.
- **Open questions (Section 5, Questions 19–21)**:
  `Papers.arxiv_2609_31387.PolynomialOrderBoundQuestion`,
  `Papers.arxiv_2609_31387.polynomialOrderBoundQuestion_def`,
  `Papers.arxiv_2609_31387.polynomialOrderBoundQuestion_iff`,
  `Papers.arxiv_2609_31387.polynomialOrderBoundQuestion_univ_iff`,
  `Papers.arxiv_2609_31387.centerlessBFCConjecture_implies_polynomialQuestion`,
  `Papers.arxiv_2609_31387.SolubleCenterlessBFCQuestion`,
  `Papers.arxiv_2609_31387.solubleCenterlessBFCQuestion_def`,
  `Papers.arxiv_2609_31387.solubleCenterlessBFCQuestion_iff`,
  `Papers.arxiv_2609_31387.solubleCenterlessBFCQuestion_univ_iff`,
  `Papers.arxiv_2609_31387.centerlessBFCConjecture_implies_solubleQuestion`,
  `Papers.arxiv_2609_31387.LinearRankLogBFCQuestion`,
  `Papers.arxiv_2609_31387.linearRankLogBFCQuestion_def`,
  `Papers.arxiv_2609_31387.linearRankLogBFCQuestion_iff`,
  `Papers.arxiv_2609_31387.linearRankLogBFCQuestion_univ_iff`.

## Source correspondence

- `centerless-bfc-en_1.tex` (`arXiv:2609.31387v1`):
  - Conjecture 5: `Papers.arxiv_2609_31387.neumannVaughanLeeConjecture_iff`.
  - Conjecture 6:
    `Papers.arxiv_2609_31387.CenterlessBFCConjecture`,
    `Papers.arxiv_2609_31387.centerlessBFCConjecture_def`,
    `Papers.arxiv_2609_31387.centerlessBFCConjecture_iff`,
    `Papers.arxiv_2609_31387.natCard_le_sq_sub_of_subsingleton`,
    `Papers.arxiv_2609_31387.not_natCard_le_sq_sub_punit_one`,
    `Papers.arxiv_2609_31387.centerlessBFCConjecture_iff_two_le`,
    `Papers.arxiv_2609_31387.centerlessBFCConjecture_iff_bfcNumber`,
    `Papers.arxiv_2609_31387.centerlessBFCConjecture_univ_iff`.
  - Corollaries 7 and 17:
    `Papers.arxiv_2609_31387.index_center_le_sq_sub_of_centerlessBFCConjecture`,
    `Papers.arxiv_2609_31387.natCard_le_sq_of_centerlessBFCConjecture`,
    `Papers.arxiv_2609_31387.centerlessBFCConjecture_implies_neumannVaughanLee`.
  - Proposition 16 and Remark 18 (solvability vs. perfection):
    `Papers.arxiv_2609_31387.conj_left_toAdd_affineGroup`,
    `Papers.arxiv_2609_31387.conj_right_affineGroup`,
    `Papers.arxiv_2609_31387.carrier_conjClass_affineGroup_of_right_eq_one`,
    `Papers.arxiv_2609_31387.carrier_conjClass_affineGroup_of_right_ne_one`,
    `Papers.arxiv_2609_31387.ncard_conjClass_affineGroup_of_eq_one`,
    `Papers.arxiv_2609_31387.ncard_conjClass_affineGroup_of_right_eq_one`,
    `Papers.arxiv_2609_31387.ncard_conjClass_affineGroup_of_right_ne_one`,
    `Papers.arxiv_2609_31387.nontrivial_affineGroup`,
    `Papers.arxiv_2609_31387.center_eq_bot_affineGroup`,
    `Papers.arxiv_2609_31387.isNBFC_card_affineGroup`,
    `Papers.arxiv_2609_31387.bfcNumber_affineGroup`,
    `Papers.arxiv_2609_31387.prop_agl`,
    `Papers.arxiv_2609_31387.prop_agl_prime_pow`,
    `Papers.arxiv_2609_31387.isSolvable_affineGroup`,
    `Papers.arxiv_2609_31387.not_isPerfect_affineGroup`,
    `Papers.arxiv_2609_31387.main_theorem_witness_affine_zmod_three`,
    `Papers.arxiv_2609_31387.main_theorem_witness_affine_galoisField_two_two`,
    `Papers.arxiv_2609_31387.logb_ratio_eq_log_ratio`,
    `Papers.arxiv_2609_31387.log_ratio_affineGroup`,
    `Papers.arxiv_2609_31387.log_ratio_affineGroup_tendsto_two`,
    `Papers.arxiv_2609_31387.exists_prime_pow_affineGroup_log_ratio_gt`.
  - Section 4 computational-check table entries ($\mathrm{AGL}(1, 19)$ and $\mathrm{AGL}(1, 32)$):
    `Papers.arxiv_2609_31387.agl_nineteen_spec`,
    `Papers.arxiv_2609_31387.agl_nineteen_log_ratio_bounds`,
    `Papers.arxiv_2609_31387.agl_thirtyTwo_spec`,
    `Papers.arxiv_2609_31387.agl_thirtyTwo_log_ratio_bounds`.
  - Section 5, Questions 19–21 (polynomial bound, soluble case, linear rank bound):
    `Papers.arxiv_2609_31387.PolynomialOrderBoundQuestion`,
    `Papers.arxiv_2609_31387.polynomialOrderBoundQuestion_def`,
    `Papers.arxiv_2609_31387.polynomialOrderBoundQuestion_iff`,
    `Papers.arxiv_2609_31387.polynomialOrderBoundQuestion_univ_iff`,
    `Papers.arxiv_2609_31387.centerlessBFCConjecture_implies_polynomialQuestion`,
    `Papers.arxiv_2609_31387.SolubleCenterlessBFCQuestion`,
    `Papers.arxiv_2609_31387.solubleCenterlessBFCQuestion_def`,
    `Papers.arxiv_2609_31387.solubleCenterlessBFCQuestion_iff`,
    `Papers.arxiv_2609_31387.solubleCenterlessBFCQuestion_univ_iff`,
    `Papers.arxiv_2609_31387.centerlessBFCConjecture_implies_solubleQuestion`,
    `Papers.arxiv_2609_31387.LinearRankLogBFCQuestion`,
    `Papers.arxiv_2609_31387.linearRankLogBFCQuestion_def`,
    `Papers.arxiv_2609_31387.linearRankLogBFCQuestion_iff`,
    `Papers.arxiv_2609_31387.linearRankLogBFCQuestion_univ_iff`.

## Formalization notes

- Conjecture 6 and its soluble restriction in Question 20 (Section 5) omit the non-degeneracy
  hypothesis $G \ne 1$ (equivalently $n \ge 2$) in the source text, where the trivial $1$-BFC group
  fails $|G| = 1 \le 1^2 - 1 = 0$ (`not_natCard_le_sq_sub_punit_one`). Both
  `CenterlessBFCConjecture` and `SolubleCenterlessBFCQuestion` include `[Nontrivial G]`, proved
  equivalent to `2 ≤ n` in `centerlessBFCConjecture_iff_two_le`.
-/

public section

namespace Papers.arxiv_2609_31387

open TauCeti

/-! ### 1. Open Conjectures and Grün Reduction -/

section ConjecturesAndReduction

private lemma mulEquiv_center_eq_bot {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (hz : Subgroup.center G = ⊥) : Subgroup.center H = ⊥ := by
  rw [eq_bot_iff]
  intro y hy
  rw [Subgroup.mem_bot]
  apply e.symm.injective
  rw [map_one, ← Subgroup.mem_bot, ← hz, Subgroup.mem_center_iff]
  intro g
  apply e.injective
  rw [map_mul, map_mul, e.apply_symm_apply]
  exact Subgroup.mem_center_iff.mp hy (e g)

/-- Universe-polymorphic characterization of the Neumann–Vaughan-Lee conjecture (Kourovka Notebook
Problem 20.30): every finite perfect group $G$ with $Z(G) = \bot$ satisfies
$|G| \le \mathrm{bfc}(G)^2$. -/
theorem neumannVaughanLeeConjecture_iff.{u} :
    Group.NeumannVaughanLeeConjecture ↔
      ∀ (G : Type u) [Group G] [Finite G] [Group.IsPerfect G],
        Subgroup.center G = ⊥ → Nat.card G ≤ Group.bfcNumber G ^ 2 :=
  Group.neumannVaughanLeeConjecture_univ_iff

/-- Sharp centerless BFC conjecture: every nontrivial finite $n$-BFC group $G$ with trivial center
$Z(G) = \bot$ satisfies $|G| \le n^2 - n$.

Nontriviality (`G ≠ 1`, equivalently `2 ≤ n` via `centerlessBFCConjecture_iff_two_le`) excludes
the degenerate trivial group at $n = 1$ where $|G| = 1$ and $1^2 - 1 = 0$. -/
def CenterlessBFCConjecture : Prop :=
  ∀ (G : Type) [Group G] [Finite G] [Nontrivial G] (n : ℕ) [Group.IsNBFC G n],
    Subgroup.center G = ⊥ → Nat.card G ≤ n ^ 2 - n

/-- Unfolding identity for `CenterlessBFCConjecture`. -/
theorem centerlessBFCConjecture_def :
    CenterlessBFCConjecture =
      ∀ (G : Type) [Group G] [Finite G] [Nontrivial G] (n : ℕ) [Group.IsNBFC G n],
        Subgroup.center G = ⊥ → Nat.card G ≤ n ^ 2 - n := by
  rw [CenterlessBFCConjecture]

/-- Characterization of `CenterlessBFCConjecture`. -/
@[simp, grind =]
theorem centerlessBFCConjecture_iff :
    CenterlessBFCConjecture ↔
      ∀ (G : Type) [Group G] [Finite G] [Nontrivial G] (n : ℕ) [Group.IsNBFC G n],
        Subgroup.center G = ⊥ → Nat.card G ≤ n ^ 2 - n := by
  rw [CenterlessBFCConjecture]

/-- Every subsingleton group satisfies $|G| = 1 \le n^2 - n$ whenever $2 \le n$. -/
theorem natCard_le_sq_sub_of_subsingleton {G : Type*} [Group G] [Subsingleton G] {n : ℕ}
    (hn : 2 ≤ n) : Nat.card G ≤ n ^ 2 - n := by
  rw [Nat.card_unique]
  have hsq : n ^ 2 - n = n * (n - 1) := by rw [sq, ← Nat.mul_sub_one]
  rw [hsq]
  calc
    1 ≤ 2 * 1 := by decide
    _ ≤ n * (n - 1) := Nat.mul_le_mul hn (by omega)

/-- At $n = 1$, the trivial group `PUnit` has $|PUnit| = 1 > 0 = 1^2 - 1$, showing why the
non-degeneracy condition `Nontrivial G` (or `2 ≤ n`) is required in `CenterlessBFCConjecture`. -/
theorem not_natCard_le_sq_sub_punit_one : ¬ (Nat.card PUnit ≤ 1 ^ 2 - 1) := by
  rw [Nat.card_unique]
  decide

/-- Equivalence between `CenterlessBFCConjecture` and the threshold form requiring $2 \le n$
without `Nontrivial G`. -/
theorem centerlessBFCConjecture_iff_two_le :
    CenterlessBFCConjecture ↔
      ∀ (G : Type) [Group G] [Finite G] (n : ℕ) [Group.IsNBFC G n],
        2 ≤ n → Subgroup.center G = ⊥ → Nat.card G ≤ n ^ 2 - n := by
  rw [centerlessBFCConjecture_def]
  refine ⟨fun hG G _ _ n _ hn hz ↦ ?_, fun h2 G _ _ _ n _ hz ↦ ?_⟩
  · rcases subsingleton_or_nontrivial G with hsub | hnontriv
    · exact natCard_le_sq_sub_of_subsingleton hn
    · exact hG G n hz
  · exact h2 G n (Group.IsNBFC.two_le_of_center_eq_bot hz) hz

/-- Equivalence between `CenterlessBFCConjecture` and its specialization at
$n = \mathrm{bfc}(G)$. -/
theorem centerlessBFCConjecture_iff_bfcNumber :
    CenterlessBFCConjecture ↔
      ∀ (G : Type) [Group G] [Finite G] [Nontrivial G],
        Subgroup.center G = ⊥ →
          Nat.card G ≤ Group.bfcNumber G ^ 2 - Group.bfcNumber G := by
  rw [centerlessBFCConjecture_def]
  refine ⟨fun hG G _ _ _ hz ↦ hG G (Group.bfcNumber G) hz, fun hb G _ _ _ n _ hz ↦ ?_⟩
  have hle : Group.bfcNumber G ≤ n := Group.bfcNumber_le_iff.mpr ‹_›
  have hmono : Group.bfcNumber G ^ 2 - Group.bfcNumber G ≤ n ^ 2 - n := by
    rw [sq, ← Nat.mul_sub_one, sq, ← Nat.mul_sub_one]
    exact Nat.mul_le_mul hle (Nat.sub_le_sub_right hle 1)
  exact (hb G hz).trans hmono

/-- Universe-polymorphic characterization of `CenterlessBFCConjecture`. -/
theorem centerlessBFCConjecture_univ_iff.{u} :
    CenterlessBFCConjecture ↔
      ∀ (G : Type u) [Group G] [Finite G] [Nontrivial G] (n : ℕ) [Group.IsNBFC G n],
        Subgroup.center G = ⊥ → Nat.card G ≤ n ^ 2 - n := by
  rw [centerlessBFCConjecture_def]
  refine ⟨fun hG G _ _ _ n _ hz ↦ ?_, fun hU G _ _ _ n _ hz ↦ ?_⟩
  · obtain ⟨G', _, _, ⟨φ⟩⟩ := Finite.exists_type_univ_nonempty_mulEquiv.{u, 0} G
    have _ : Nontrivial G' := φ.symm.toEquiv.nontrivial
    have _ : Group.IsNBFC G' n := (φ.isNBFC_iff).mp ‹_›
    have hz' : Subgroup.center G' = ⊥ := mulEquiv_center_eq_bot φ hz
    rw [Nat.card_congr φ.toEquiv]
    exact hG G' n hz'
  · let φ : ULift.{u} G ≃* G := MulEquiv.ulift
    have _ : Finite (ULift.{u} G) := Finite.of_equiv G Equiv.ulift.symm
    have _ : Group.IsNBFC (ULift.{u} G) n := (φ.symm.isNBFC_iff).mp ‹_›
    have hzU : Subgroup.center (ULift.{u} G) = ⊥ := mulEquiv_center_eq_bot φ.symm hz
    rw [Nat.card_congr φ.symm.toEquiv]
    exact hU (ULift.{u} G) n hzU

/-- Conditional on `CenterlessBFCConjecture`, for every nontrivial finite perfect $n$-BFC group
$G$, passing to $\bar{G} = G / Z(G)$ and applying Grün's lemma yields
$|G : Z(G)| = |\bar{G}| \le n^2 - n < n^2$. -/
theorem index_center_le_sq_sub_of_centerlessBFCConjecture
    {G : Type*} [Group G] [Finite G] [Nontrivial G] [Group.IsPerfect G] (n : ℕ)
    [Group.IsNBFC G n] (hG : CenterlessBFCConjecture) :
    (Subgroup.center G).index ≤ n ^ 2 - n ∧ (Subgroup.center G).index < n ^ 2 := by
  let Q := G ⧸ Subgroup.center G
  have hzQ : Subgroup.center Q = ⊥ := grun_center_quotient_center_eq_bot G
  have hntQ : Nontrivial Q := by
    by_contra hnot
    rw [not_nontrivial_iff_subsingleton] at hnot
    have htop : Subgroup.center G = ⊤ := by
      rw [eq_top_iff]
      intro g _
      rw [← QuotientGroup.eq_one_iff]
      exact Subsingleton.elim _ _
    have _ : IsMulCommutative G := Subgroup.center_eq_top_iff.mp htop
    have _ : Subsingleton G := Group.IsPerfect.subsingleton_of_isMulCommutative
    exact false_of_nontrivial_of_subsingleton G
  let nbar : ℕ := Group.bfcNumber Q
  have hnbar_le : nbar ≤ n := Group.bfcNumber_le_iff.mpr inferInstance
  have hn2 : 2 ≤ n := Group.IsNBFC.two_le_of_center_eq_bot (G := Q) hzQ
  have hcardQ : Nat.card Q ≤ nbar ^ 2 - nbar :=
    centerlessBFCConjecture_univ_iff.mp hG Q nbar hzQ
  have hmono : nbar ^ 2 - nbar ≤ n ^ 2 - n := by
    rw [sq, ← Nat.mul_sub_one, sq, ← Nat.mul_sub_one]
    exact Nat.mul_le_mul hnbar_le (Nat.sub_le_sub_right hnbar_le 1)
  have hQ_le : Nat.card Q ≤ n ^ 2 - n := hcardQ.trans hmono
  rw [Subgroup.index_eq_card]
  refine ⟨hQ_le, ?_⟩
  have hlt : n ^ 2 - n < n ^ 2 := by
    have hpos : n ≤ n ^ 2 := by rw [sq]; exact Nat.le_mul_self n
    exact Nat.sub_lt (by positivity) (by omega)
  exact hQ_le.trans_lt hlt

/-- Conditional on `CenterlessBFCConjecture`, every finite perfect $n$-BFC group $G$ with
$Z(G) = \bot$ satisfies $|G| \le n^2$ (and $|G| \le n^2 - n < n^2$ whenever $G$ is nontrivial). -/
theorem natCard_le_sq_of_centerlessBFCConjecture {G : Type*} [Group G] [Finite G]
    [Group.IsPerfect G] (n : ℕ) [Group.IsNBFC G n]
    (hG : CenterlessBFCConjecture) (hz : Subgroup.center G = ⊥) :
    Nat.card G ≤ n ^ 2 ∧ (Nontrivial G → Nat.card G ≤ n ^ 2 - n ∧ Nat.card G < n ^ 2) := by
  refine ⟨?_, fun _ ↦ ?_⟩
  · rcases subsingleton_or_nontrivial G with hsub | hnt
    · rw [Nat.card_unique]
      exact Nat.one_le_pow 2 _ (Group.IsNBFC.one_le (G := G))
    · have h := (index_center_le_sq_sub_of_centerlessBFCConjecture (G := G) n hG).2
      rw [hz, Subgroup.index_bot] at h
      exact h.le
  · have h := index_center_le_sq_sub_of_centerlessBFCConjecture (G := G) n hG
    rwa [hz, Subgroup.index_bot] at h

/-- `CenterlessBFCConjecture` implies `Group.NeumannVaughanLeeConjecture`. -/
theorem centerlessBFCConjecture_implies_neumannVaughanLee :
    CenterlessBFCConjecture → Group.NeumannVaughanLeeConjecture := by
  intro hG
  rw [Group.neumannVaughanLeeConjecture_iff]
  intro G _ _ _ hz
  exact (natCard_le_sq_of_centerlessBFCConjecture (Group.bfcNumber G) hG hz).1

end ConjecturesAndReduction

/-! ### 2. Extremal Affine Family $\mathrm{AGL}(1, q)$ and Intended-Domain Witnesses -/

section AffineExtremal

/-- Translation coordinate of a conjugate $c g c^{-1}$ in `TauCeti.AffineGroup F` over a field
$F$. -/
theorem conj_left_toAdd_affineGroup {F : Type*} [Field F] (c g : AffineGroup F) :
    (c * g * c⁻¹).left.toAdd =
      (c.right : F) * g.left.toAdd + (1 - (g.right : F)) * c.left.toAdd := by
  simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right,
    SemidirectProduct.inv_left, toAdd_mul, toAdd_inv,
    TauCeti.affineAction_apply_toAdd, Units.val_mul]
  have hc : ((c.right⁻¹ : Fˣ) : F) * (c.right : F) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  calc
    c.left.toAdd + (c.right : F) * g.left.toAdd +
        (c.right : F) * (g.right : F) * (((c.right⁻¹ : Fˣ) : F) * -c.left.toAdd)
      = c.left.toAdd + (c.right : F) * g.left.toAdd -
          (g.right : F) * (((c.right⁻¹ : Fˣ) : F) * (c.right : F)) * c.left.toAdd := by ring
    _ = (c.right : F) * g.left.toAdd + (1 - (g.right : F)) * c.left.toAdd := by
        rw [hc]
        ring

/-- Linear coordinate of a conjugate $c g c^{-1}$ in `TauCeti.AffineGroup F` over a field $F$. -/
theorem conj_right_affineGroup {F : Type*} [Field F] (c g : AffineGroup F) :
    (c * g * c⁻¹).right = g.right := by
  simp only [SemidirectProduct.mul_right, SemidirectProduct.inv_right]
  rw [mul_comm c.right g.right, mul_inv_cancel_right]

/-- Conjugacy class of a nontrivial pure translation in `TauCeti.AffineGroup F`: it consists of
all nontrivial pure translations. -/
theorem carrier_conjClass_affineGroup_of_right_eq_one {F : Type*} [Field F]
    {g : AffineGroup F} (hr : g.right = 1) (hl : g.left ≠ 1) :
    (ConjClasses.mk g).carrier = {y : AffineGroup F | y.left ≠ 1 ∧ y.right = 1} := by
  ext y
  rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj, isConj_comm, isConj_iff]
  simp only [Set.mem_ofPred_eq]
  have hlb : g.left.toAdd ≠ 0 := fun h ↦ hl (Multiplicative.toAdd.injective (by simpa using h))
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨?_, by rw [conj_right_affineGroup, hr]⟩
    intro h1
    have hzero : (c * g * c⁻¹).left.toAdd = 0 := by rw [h1, toAdd_one]
    rw [conj_left_toAdd_affineGroup, hr, Units.val_one, sub_self, zero_mul, add_zero] at hzero
    exact (mul_eq_zero.mp hzero).elim c.right.ne_zero hlb
  · rintro ⟨hyl, hyr⟩
    have hyb : y.left.toAdd ≠ 0 := fun h ↦ hyl (Multiplicative.toAdd.injective (by simpa using h))
    let u : Fˣ := Units.mk0 (y.left.toAdd * g.left.toAdd⁻¹) (mul_ne_zero hyb (inv_ne_zero hlb))
    refine ⟨SemidirectProduct.inr u, SemidirectProduct.ext ?_ ?_⟩
    · apply Multiplicative.toAdd.injective
      rw [conj_left_toAdd_affineGroup, SemidirectProduct.right_inr, SemidirectProduct.left_inr,
        toAdd_one, mul_zero, add_zero]
      change (y.left.toAdd * g.left.toAdd⁻¹) * g.left.toAdd = y.left.toAdd
      rw [mul_assoc, inv_mul_cancel₀ hlb, mul_one]
    · rw [conj_right_affineGroup, hr, hyr]

/-- Conjugacy class of an element with nonidentity linear part in `TauCeti.AffineGroup F`: it is
the entire fiber over its linear coordinate. -/
theorem carrier_conjClass_affineGroup_of_right_ne_one {F : Type*} [Field F]
    {g : AffineGroup F} (hr : g.right ≠ 1) :
    (ConjClasses.mk g).carrier = {y : AffineGroup F | y.right = g.right} := by
  ext y
  rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj, isConj_comm, isConj_iff]
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨c, rfl⟩
    exact conj_right_affineGroup c g
  · intro hyr
    have h1g : (1 : F) - (g.right : F) ≠ 0 := sub_ne_zero.mpr fun h ↦ hr (Units.ext h.symm)
    let d : F := (1 - (g.right : F))⁻¹ * (y.left.toAdd - g.left.toAdd)
    refine ⟨SemidirectProduct.inl (Multiplicative.ofAdd d), SemidirectProduct.ext ?_ ?_⟩
    · apply Multiplicative.toAdd.injective
      rw [conj_left_toAdd_affineGroup, SemidirectProduct.right_inl, SemidirectProduct.left_inl,
        Units.val_one, one_mul, toAdd_ofAdd]
      dsimp only [d]
      rw [← mul_assoc, mul_inv_cancel₀ h1g, one_mul]
      ring
    · rw [conj_right_affineGroup, hyr]

/-- Cardinality of the conjugacy class of `1` in `TauCeti.AffineGroup F`. -/
theorem ncard_conjClass_affineGroup_of_eq_one {F : Type*} [Field F] {g : AffineGroup F}
    (hg : g = 1) : (ConjClasses.mk g).carrier.ncard = 1 := by
  subst hg
  exact ConjClasses.ncard_carrier_mk_of_mem_center (Submonoid.one_mem _)

/-- Exact cardinality $|F| - 1$ of the conjugacy class of a nontrivial pure translation in
`TauCeti.AffineGroup F`. -/
theorem ncard_conjClass_affineGroup_of_right_eq_one {F : Type*} [Field F]
    {g : AffineGroup F} (hr : g.right = 1) (hl : g.left ≠ 1) :
    (ConjClasses.mk g).carrier.ncard = Nat.card F - 1 := by
  rw [carrier_conjClass_affineGroup_of_right_eq_one hr hl, ← Nat.card_coe_set_eq,
    ← Nat.card_units F]
  refine Nat.card_congr
    { toFun := fun y ↦ Units.mk0 y.1.left.toAdd
        (fun h ↦ y.2.1 (Multiplicative.toAdd.injective (by simpa using h)))
      invFun := fun u ↦ ⟨SemidirectProduct.inl (Multiplicative.ofAdd (u : F)),
        ⟨fun h ↦ u.ne_zero (by simpa using congrArg Multiplicative.toAdd h), rfl⟩⟩
      left_inv := fun y ↦ Subtype.ext (SemidirectProduct.ext
        (Multiplicative.toAdd.injective (by simp)) y.2.2.symm)
      right_inv := fun u ↦ Units.ext rfl }

/-- Exact cardinality $|F|$ of the conjugacy class of an element with nonidentity linear factor in
`TauCeti.AffineGroup F`. -/
theorem ncard_conjClass_affineGroup_of_right_ne_one {F : Type*} [Field F]
    {g : AffineGroup F} (hr : g.right ≠ 1) :
    (ConjClasses.mk g).carrier.ncard = Nat.card F := by
  rw [carrier_conjClass_affineGroup_of_right_ne_one hr, ← Nat.card_coe_set_eq]
  refine Nat.card_congr
    { toFun := fun y ↦ y.1.left.toAdd
      invFun := fun x ↦ ⟨⟨Multiplicative.ofAdd x, g.right⟩, rfl⟩
      left_inv := fun y ↦ Subtype.ext (SemidirectProduct.ext (by simp) y.2.symm)
      right_inv := fun _ ↦ rfl }

/-- For any field $F$, `TauCeti.AffineGroup F` is nontrivial. -/
theorem nontrivial_affineGroup (F : Type*) [Field F] : Nontrivial (AffineGroup F) :=
  inferInstance

/-- For any field $F$ with $|F| \ge 3$, `TauCeti.AffineGroup F` has trivial center. -/
theorem center_eq_bot_affineGroup {F : Type*} [Field F]
    (hF : 3 ≤ Nat.card F) : Subgroup.center (AffineGroup F) = ⊥ := by
  have _ : Finite F := Nat.finite_of_card_ne_zero (by omega)
  have hU : 1 < Nat.card Fˣ := by
    rw [Nat.card_units]
    omega
  have _ : Nontrivial Fˣ := Finite.one_lt_card_iff_nontrivial.mp hU
  exact AffineGroup.center_eq_bot_of_nontrivial_units F

/-- For any finite field $F$, `TauCeti.AffineGroup F` is $|F|$-BFC. -/
theorem isNBFC_card_affineGroup (F : Type*) [Field F] [Finite F] :
    Group.IsNBFC (AffineGroup F) (Nat.card F) := by
  rw [Group.isNBFC_iff]
  intro g
  refine ⟨Set.toFinite _, ?_⟩
  by_cases hr : g.right = 1
  · by_cases hl : g.left = 1
    · rw [ncard_conjClass_affineGroup_of_eq_one (SemidirectProduct.ext hl hr)]
      exact Nat.card_pos (α := F)
    · rw [ncard_conjClass_affineGroup_of_right_eq_one hr hl]
      exact Nat.sub_le _ _
  · rw [ncard_conjClass_affineGroup_of_right_ne_one hr]

/-- For any finite field $F$ with $|F| \ge 3$, the BFC-number of `TauCeti.AffineGroup F` equals
$|F|$. -/
theorem bfcNumber_affineGroup {F : Type*} [Field F] [Finite F] (hF : 3 ≤ Nat.card F) :
    Group.bfcNumber (AffineGroup F) = Nat.card F := by
  refine le_antisymm (Group.bfcNumber_le_iff.mpr (isNBFC_card_affineGroup F)) ?_
  have hU : 1 < Nat.card Fˣ := by
    rw [Nat.card_units]
    omega
  have _ : Nontrivial Fˣ := Finite.one_lt_card_iff_nontrivial.mp hU
  obtain ⟨u, hu⟩ := exists_ne (1 : Fˣ)
  have hr : (SemidirectProduct.inr u : AffineGroup F).right ≠ 1 := hu
  have hnc := ncard_conjClass_affineGroup_of_right_ne_one hr
  exact hnc ▸ Group.ncard_conjClass_le_bfcNumber (SemidirectProduct.inr u : AffineGroup F)

/-- Extremal affine group properties: for any finite field $F$ with $|F| > 2$, the group
$\mathrm{AGL}(1, F) = F \rtimes F^\times$ is nontrivial and centerless, has BFC-number
$n = \mathrm{bfc}(\mathrm{AGL}(1, F)) = |F|$, and has order $|F|(|F| - 1) = n^2 - n$. -/
theorem prop_agl (F : Type*) [Field F] [Finite F] (hF : 2 < Nat.card F) :
    Nontrivial (AffineGroup F) ∧
      Subgroup.center (AffineGroup F) = ⊥ ∧
      Group.bfcNumber (AffineGroup F) = Nat.card F ∧
      Nat.card (AffineGroup F) = Nat.card F * (Nat.card F - 1) ∧
      Nat.card (AffineGroup F) =
        Group.bfcNumber (AffineGroup F) ^ 2 - Group.bfcNumber (AffineGroup F) := by
  have hF3 : 3 ≤ Nat.card F := hF
  refine ⟨nontrivial_affineGroup F, center_eq_bot_affineGroup hF3, bfcNumber_affineGroup hF3,
    TauCeti.card_affineGroup F, ?_⟩
  rw [TauCeti.card_affineGroup, bfcNumber_affineGroup hF3, sq, ← Nat.mul_sub_one]

/-- Prime-power formulation of the extremal affine series: for every prime power $q > 2$, there
exists a finite field $F$ of cardinality $q$ such that $\mathrm{AGL}(1, F)$ is nontrivial and
centerless with $\mathrm{bfc}(\mathrm{AGL}(1, F)) = q$ and $|\mathrm{AGL}(1, F)| = q^2 - q$. -/
theorem prop_agl_prime_pow {q : ℕ} (hq2 : 2 < q) (hq : IsPrimePow q) :
    ∃ (F : Type) (_ : Field F) (_ : Finite F),
      Nat.card F = q ∧
      Nontrivial (AffineGroup F) ∧
      Subgroup.center (AffineGroup F) = ⊥ ∧
      Group.bfcNumber (AffineGroup F) = q ∧
      Nat.card (AffineGroup F) = q ^ 2 - q := by
  rw [isPrimePow_nat_iff] at hq
  obtain ⟨p, k, hp, hk, rfl⟩ := hq
  have _ : Fact p.Prime := ⟨hp⟩
  refine ⟨GaloisField p k, inferInstance, inferInstance, ?_⟩
  have hcard : Nat.card (GaloisField p k) = p ^ k := GaloisField.card p k hk.ne'
  obtain ⟨hnt, hz, hbfc, hord, _⟩ := prop_agl (GaloisField p k) (hcard.symm ▸ hq2)
  refine ⟨hcard, hnt, hz, hbfc.trans hcard, ?_⟩
  rw [hord, hcard, sq, Nat.mul_sub_one]

/-- Every one-dimensional affine group $\mathrm{AGL}(1, F)$ over a field $F$ is soluble. -/
theorem isSolvable_affineGroup (F : Type*) [Field F] : Group.IsSolvable (AffineGroup F) :=
  inferInstance

/-- Because `TauCeti.AffineGroup F` is nontrivial and soluble, no extremal affine group
$\mathrm{AGL}(1, F)$ over a field $F$ is perfect. -/
theorem not_isPerfect_affineGroup (F : Type*) [Field F] : ¬ Group.IsPerfect (AffineGroup F) :=
  fun _ ↦ Group.IsPerfect.not_isSolvable (AffineGroup F) inferInstance

/-- Concrete intended-domain witness on $\mathbb{F}_3$: `TauCeti.AffineGroup (ZMod 3)` satisfies
all hypotheses of the main centerless $n$-BFC theorem with $n = 3$ and $|G| = 6 = 3^2 - 3$. -/
theorem main_theorem_witness_affine_zmod_three :
    Nontrivial (AffineGroup (ZMod 3)) ∧
      Group.IsNBFC (AffineGroup (ZMod 3)) 3 ∧
      Subgroup.center (AffineGroup (ZMod 3)) = ⊥ ∧
      Nat.card (AffineGroup (ZMod 3)) = 6 ∧
      (Nat.card (AffineGroup (ZMod 3)) : ℝ) <
        ((3 : ℕ) : ℝ) ^ (64 * Real.logb 2 ((3 : ℕ) : ℝ) ^ 5) := by
  have _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hcard : Nat.card (ZMod 3) = 3 := Nat.card_zmod 3
  obtain ⟨hnt, hz, hbfc, hord, _⟩ := prop_agl (ZMod 3) (hcard.symm ▸ by decide)
  have hnb : Group.IsNBFC (AffineGroup (ZMod 3)) 3 :=
    Group.bfcNumber_le_iff.mp (hbfc.trans hcard).le
  have _ : Group.IsNBFC (AffineGroup (ZMod 3)) 3 := hnb
  exact ⟨hnt, hnb, hz, by rw [hord, hcard],
    (finite_and_natCard_lt_of_center_eq_bot (n := 3) hz).2⟩

/-- Concrete non-prime-field intended-domain witness on $\mathbb{F}_4$:
`TauCeti.AffineGroup (GaloisField 2 2)` satisfies all hypotheses of the main centerless $n$-BFC
theorem with $n = 4$ and $|G| = 12 = 4^2 - 4$. -/
theorem main_theorem_witness_affine_galoisField_two_two :
    Nontrivial (AffineGroup (GaloisField 2 2)) ∧
      Group.IsNBFC (AffineGroup (GaloisField 2 2)) 4 ∧
      Subgroup.center (AffineGroup (GaloisField 2 2)) = ⊥ ∧
      Nat.card (AffineGroup (GaloisField 2 2)) = 12 ∧
      (Nat.card (AffineGroup (GaloisField 2 2)) : ℝ) <
        ((4 : ℕ) : ℝ) ^ (64 * Real.logb 2 ((4 : ℕ) : ℝ) ^ 5) := by
  have hcard : Nat.card (GaloisField 2 2) = 4 := GaloisField.card 2 2 (by decide)
  obtain ⟨hnt, hz, hbfc, hord, _⟩ := prop_agl (GaloisField 2 2) (hcard.symm ▸ by decide)
  have hnb : Group.IsNBFC (AffineGroup (GaloisField 2 2)) 4 :=
    Group.bfcNumber_le_iff.mp (hbfc.trans hcard).le
  have _ : Group.IsNBFC (AffineGroup (GaloisField 2 2)) 4 := hnb
  exact ⟨hnt, hnb, hz, by rw [hord, hcard],
    (finite_and_natCard_lt_of_center_eq_bot (n := 4) hz).2⟩

end AffineExtremal

/-! ### 3. Asymptotic Ratio Limit and Extremal Table Verification -/

section LogRatiosAndTable

/-- Identity between base-$2$ and base-$e$ logarithmic ratios $\log |G| / \log n$. -/
theorem logb_ratio_eq_log_ratio (a b : ℝ) :
    Real.logb 2 a / Real.logb 2 b = Real.log a / Real.log b := by
  simp only [Real.logb]
  exact div_div_div_cancel_right₀ (Real.log_pos one_lt_two).ne' (Real.log a) (Real.log b)

/-- Exact identity for $\log |\mathrm{AGL}(1, F)| / \log \mathrm{bfc}(\mathrm{AGL}(1, F))$ when
$|F| \ge 3$: it equals $2 - \log(|F| / (|F| - 1)) / \log |F|$. -/
theorem log_ratio_affineGroup (F : Type*) [Field F] [Finite F] (hF : 3 ≤ Nat.card F) :
    Real.log (Nat.card (AffineGroup F) : ℝ) /
        Real.log (Group.bfcNumber (AffineGroup F) : ℝ) =
      2 - Real.log ((Nat.card F : ℝ) / ((Nat.card F : ℝ) - 1)) /
        Real.log (Nat.card F : ℝ) := by
  have hq3 : (3 : ℝ) ≤ (Nat.card F : ℝ) := by exact_mod_cast hF
  have hq0 : (0 : ℝ) < (Nat.card F : ℝ) := by linarith
  have hqm1_pos : (0 : ℝ) < (Nat.card F : ℝ) - 1 := by linarith
  have hlogq_ne : Real.log (Nat.card F : ℝ) ≠ 0 := (Real.log_pos (by linarith)).ne'
  rw [TauCeti.card_affineGroup, bfcNumber_affineGroup hF, Nat.cast_mul,
    Nat.cast_sub (by omega : 1 ≤ Nat.card F), Nat.cast_one]
  have hmul :
      (Nat.card F : ℝ) * ((Nat.card F : ℝ) - 1) =
        (Nat.card F : ℝ) ^ 2 / ((Nat.card F : ℝ) / ((Nat.card F : ℝ) - 1)) := by
    field_simp
  rw [hmul, Real.log_div (pow_ne_zero 2 hq0.ne') (div_ne_zero hq0.ne' hqm1_pos.ne'),
    Real.log_pow, Nat.cast_ofNat, sub_div]
  congr 1
  field_simp

/-- Two-sided asymptotic convergence of the logarithmic ratio on $\mathrm{AGL}(1, F)$: as
$|F| \to \infty$ over finite fields $F$, the ratio
$\log |\mathrm{AGL}(1, F)| / \log \mathrm{bfc}(\mathrm{AGL}(1, F))$ tends to $2$ from below. -/
theorem log_ratio_affineGroup_tendsto_two.{u} :
    ∀ ε > (0 : ℝ), ∃ Q : ℕ, 3 ≤ Q ∧
      ∀ (F : Type u) [Field F] [Finite F], Q ≤ Nat.card F →
        2 - ε < Real.log (Nat.card (AffineGroup F) : ℝ) /
            Real.log (Group.bfcNumber (AffineGroup F) : ℝ) ∧
          Real.log (Nat.card (AffineGroup F) : ℝ) /
            Real.log (Group.bfcNumber (AffineGroup F) : ℝ) < 2 := by
  intro ε hε
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / (ε * Real.log 2) + 2)
  refine ⟨max N 3, le_max_right N 3, fun F _ _ hQF ↦ ?_⟩
  have hF3 : 3 ≤ Nat.card F := (le_max_right N 3).trans hQF
  have hFN : N ≤ Nat.card F := (le_max_left N 3).trans hQF
  rw [log_ratio_affineGroup F hF3]
  have hqR : 2 / (ε * Real.log 2) + 2 < (Nat.card F : ℝ) :=
    lt_of_lt_of_le hN (by exact_mod_cast hFN)
  have hq_ge3 : (3 : ℝ) ≤ (Nat.card F : ℝ) := by exact_mod_cast hF3
  set q : ℝ := (Nat.card F : ℝ)
  have hqm1_pos : 0 < q - 1 := by linarith
  have hfrac_gt1 : 1 < q / (q - 1) := (one_lt_div hqm1_pos).mpr (by linarith)
  have hlog_num_pos : 0 < Real.log (q / (q - 1)) := Real.log_pos hfrac_gt1
  have hlogq_pos : 0 < Real.log q := Real.log_pos (by linarith)
  have hfrac_eq : q / (q - 1) = 1 + 1 / (q - 1) := by
    field_simp
    ring
  have hlog_sub_le : Real.log (q / (q - 1)) ≤ 1 / (q - 1) := by
    rw [hfrac_eq]
    calc Real.log (1 + 1 / (q - 1))
        ≤ 1 + 1 / (q - 1) - 1 := Real.log_le_sub_one_of_pos (by positivity)
      _ = 1 / (q - 1) := by ring
  have hlogq_ge : Real.log 2 ≤ Real.log q := Real.log_le_log zero_lt_two (by linarith)
  have hdiv_lt : Real.log (q / (q - 1)) / Real.log q < ε := by
    calc Real.log (q / (q - 1)) / Real.log q
        ≤ (1 / (q - 1)) / Real.log q :=
          div_le_div_of_nonneg_right hlog_sub_le hlogq_pos.le
      _ ≤ (1 / (q - 1)) / Real.log 2 :=
          div_le_div_of_nonneg_left (by positivity) hlog2 hlogq_ge
      _ = 1 / ((q - 1) * Real.log 2) := by rw [div_div]
      _ < ε := by
          rw [div_lt_iff₀ (mul_pos hqm1_pos hlog2)]
          have h1 : 2 < ε * Real.log 2 * (q - 2) := by
            have := mul_lt_mul_of_pos_left (show 2 / (ε * Real.log 2) < q - 2 by linarith)
              (mul_pos hε hlog2)
            rwa [mul_div_cancel₀ _ (mul_pos hε hlog2).ne'] at this
          nlinarith
  have hdiv_pos : 0 < Real.log (q / (q - 1)) / Real.log q := div_pos hlog_num_pos hlogq_pos
  exact ⟨by linarith, by linarith⟩

/-- Arbitrarily large prime-power witnesses on $\mathrm{AGL}(1, q)$: for every $\varepsilon > 0$
and every threshold $M \in \mathbb{N}$, there exist a prime power $q \ge \max(M, 3)$ and a finite
field $F$ of cardinality $q$ whose affine group satisfies
$2 - \varepsilon < \log |\mathrm{AGL}(1, F)| / \log \mathrm{bfc}(\mathrm{AGL}(1, F)) < 2$, showing
that the exponent $2$ in `CenterlessBFCConjecture` cannot be reduced. -/
theorem exists_prime_pow_affineGroup_log_ratio_gt :
    ∀ (ε : ℝ), 0 < ε → ∀ (M : ℕ),
      ∃ (q : ℕ) (F : Type) (_ : Field F) (_ : Finite F),
        M ≤ q ∧ 3 ≤ q ∧ IsPrimePow q ∧ Nat.card F = q ∧
        2 - ε < Real.log (Nat.card (AffineGroup F) : ℝ) /
            Real.log (Group.bfcNumber (AffineGroup F) : ℝ) ∧
          Real.log (Nat.card (AffineGroup F) : ℝ) /
            Real.log (Group.bfcNumber (AffineGroup F) : ℝ) < 2 := by
  intro ε hε M
  obtain ⟨Q, hQ3, hlim⟩ := log_ratio_affineGroup_tendsto_two.{0} ε hε
  obtain ⟨p, hMp, hp⟩ := Nat.exists_infinite_primes (max Q M)
  have hpQ : Q ≤ p := (le_max_left Q M).trans hMp
  have hpM : M ≤ p := (le_max_right Q M).trans hMp
  have _ : Fact p.Prime := ⟨hp⟩
  have hcard : Nat.card (ZMod p) = p := Nat.card_zmod p
  obtain ⟨hlo, hhi⟩ := hlim (ZMod p) (hcard.symm ▸ hpQ)
  exact ⟨p, ZMod p, inferInstance, inferInstance, hpM, hQ3.trans hpQ, hp.isPrimePow, hcard,
    hlo, hhi⟩

private lemma log_one_sub_bounds {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    -(x + x ^ 2 / 2 + x ^ 3 / 3 + x ^ 4 / 4 + x ^ 5 / (1 - x)) ≤ Real.log (1 - x) ∧
      Real.log (1 - x) ≤ -(x + x ^ 2 / 2 + x ^ 3 / 3 + x ^ 4 / 4) + x ^ 5 / (1 - x) := by
  have hx_abs : |x| < 1 := by rwa [abs_of_pos hx0]
  have h := Real.abs_log_sub_add_sum_range_le hx_abs 4
  have hsum : (∑ i ∈ Finset.range 4, x ^ (i + 1) / (i + 1 : ℝ)) =
      x + x ^ 2 / 2 + x ^ 3 / 3 + x ^ 4 / 4 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    push_cast
    ring
  rw [hsum, abs_of_pos hx0] at h
  have hpow : (4 + 1 : ℕ) = 5 := rfl
  rw [hpow] at h
  obtain ⟨hl, hu⟩ := abs_le.mp h
  constructor <;> linarith

private lemma agl_nineteen_log_den_bounds :
    2.944438 < Real.log 19 ∧ Real.log 19 < 2.944440 := by
  have h19 : (19 : ℝ) = 2 ^ 2 * 5 * (1 - 1 / 20) := by norm_num
  have hlog19 : Real.log 19 = 2 * Real.log 2 + Real.log 5 + Real.log (1 - 1 / 20) := by
    rw [h19, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast
    ring
  obtain ⟨hl, hu⟩ := log_one_sub_bounds (x := 1 / 20) (by norm_num) (by norm_num)
  have h2_lo := Real.log_two_gt_d9
  have h2_hi := Real.log_two_lt_d9
  have h5_lo := Real.log_five_gt_d9
  have h5_hi := Real.log_five_lt_d9
  norm_num at hl hu
  constructor <;> linarith

private lemma agl_thirtyTwo_log_one_sub_bounds :
    -0.031749 < Real.log (1 - 1 / 32) ∧ Real.log (1 - 1 / 32) < -0.031748 := by
  obtain ⟨hl, hu⟩ := log_one_sub_bounds (x := 1 / 32) (by norm_num) (by norm_num)
  norm_num at hl hu
  constructor <;> linarith

/-- Extremal table entry $\mathrm{AGL}(1, 19)$: `TauCeti.AffineGroup (ZMod 19)` is nontrivial and
centerless with order $342$ and BFC-number $19$. -/
theorem agl_nineteen_spec :
    Nontrivial (AffineGroup (ZMod 19)) ∧
      Subgroup.center (AffineGroup (ZMod 19)) = ⊥ ∧
      Nat.card (AffineGroup (ZMod 19)) = 342 ∧
      Group.bfcNumber (AffineGroup (ZMod 19)) = 19 := by
  have _ : Fact (Nat.Prime 19) := ⟨by decide⟩
  have hcard : Nat.card (ZMod 19) = 19 := Nat.card_zmod 19
  obtain ⟨hnt, hz, hbfc, hord, _⟩ := prop_agl (ZMod 19) (hcard.symm ▸ by decide)
  exact ⟨hnt, hz, by rw [hord, hcard], hbfc.trans hcard⟩

/-- Logarithmic ratio bounds for $\mathrm{AGL}(1, 19)$: $\log_2 342 / \log_2 19$ lies strictly in
$(1.98155, 1.98165)$, rounding to $1.9816$. -/
theorem agl_nineteen_log_ratio_bounds :
    1.98155 < Real.logb 2 (Nat.card (AffineGroup (ZMod 19)) : ℝ) /
        Real.logb 2 (Group.bfcNumber (AffineGroup (ZMod 19)) : ℝ) ∧
      Real.logb 2 (Nat.card (AffineGroup (ZMod 19)) : ℝ) /
          Real.logb 2 (Group.bfcNumber (AffineGroup (ZMod 19)) : ℝ) < 1.98165 := by
  rw [logb_ratio_eq_log_ratio]
  obtain ⟨_, _, hord, hbfc⟩ := agl_nineteen_spec
  rw [hord, hbfc]
  have h342 : ((342 : ℕ) : ℝ) = 2 * 3 ^ 2 * 19 := by norm_num
  have hnum : Real.log ((342 : ℕ) : ℝ) =
      Real.log 2 + 2 * Real.log 3 + Real.log 19 := by
    rw [h342, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast
    ring
  have hden : Real.log ((19 : ℕ) : ℝ) = Real.log 19 := by norm_num
  rw [hnum, hden]
  obtain ⟨h19_lo, h19_hi⟩ := agl_nineteen_log_den_bounds
  have h2_lo := Real.log_two_gt_d9
  have h2_hi := Real.log_two_lt_d9
  have h3_lo := Real.log_three_gt_d9
  have h3_hi := Real.log_three_lt_d9
  have h19_pos : (0 : ℝ) < Real.log 19 := by linarith
  constructor
  · rw [lt_div_iff₀ h19_pos]
    linarith
  · rw [div_lt_iff₀ h19_pos]
    linarith

/-- Extremal table entry $\mathrm{AGL}(1, 32)$: `TauCeti.AffineGroup (GaloisField 2 5)` is
nontrivial and centerless with order $992$ and BFC-number $32$. -/
theorem agl_thirtyTwo_spec :
    Nontrivial (AffineGroup (GaloisField 2 5)) ∧
      Subgroup.center (AffineGroup (GaloisField 2 5)) = ⊥ ∧
      Nat.card (AffineGroup (GaloisField 2 5)) = 992 ∧
      Group.bfcNumber (AffineGroup (GaloisField 2 5)) = 32 := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcard : Nat.card (GaloisField 2 5) = 32 := GaloisField.card 2 5 (by decide)
  obtain ⟨hnt, hz, hbfc, hord, _⟩ := prop_agl (GaloisField 2 5) (hcard.symm ▸ by decide)
  exact ⟨hnt, hz, by rw [hord, hcard], hbfc.trans hcard⟩

/-- Logarithmic ratio bounds for $\mathrm{AGL}(1, 32)$: $\log_2 992 / \log_2 32$ lies strictly in
$(1.99075, 1.99085)$, rounding to $1.9908$. -/
theorem agl_thirtyTwo_log_ratio_bounds :
    1.99075 < Real.logb 2 (Nat.card (AffineGroup (GaloisField 2 5)) : ℝ) /
        Real.logb 2 (Group.bfcNumber (AffineGroup (GaloisField 2 5)) : ℝ) ∧
      Real.logb 2 (Nat.card (AffineGroup (GaloisField 2 5)) : ℝ) /
          Real.logb 2 (Group.bfcNumber (AffineGroup (GaloisField 2 5)) : ℝ) < 1.99085 := by
  rw [logb_ratio_eq_log_ratio]
  obtain ⟨_, _, hord, hbfc⟩ := agl_thirtyTwo_spec
  rw [hord, hbfc]
  have h32 : ((32 : ℕ) : ℝ) = 2 ^ 5 := by norm_num
  have h992 : ((992 : ℕ) : ℝ) = 2 ^ 10 * (1 - 1 / 32) := by norm_num
  have hden : Real.log ((32 : ℕ) : ℝ) = 5 * Real.log 2 := by
    rw [h32, Real.log_pow]
    norm_num
  have hnum : Real.log ((992 : ℕ) : ℝ) = 10 * Real.log 2 + Real.log (1 - 1 / 32) := by
    rw [h992, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [hnum, hden]
  obtain ⟨hs_lo, hs_hi⟩ := agl_thirtyTwo_log_one_sub_bounds
  have h2_lo := Real.log_two_gt_d9
  have h2_hi := Real.log_two_lt_d9
  have hden_pos : 0 < 5 * Real.log 2 := by linarith
  constructor
  · rw [lt_div_iff₀ hden_pos]
    linarith
  · rw [div_lt_iff₀ hden_pos]
    linarith

end LogRatiosAndTable

/-! ### 4. Open Questions -/

section OpenQuestions

/-- Open question on polynomial order bounds: does there exist a polynomial bound $C n^d$ for the
order of every $n$-BFC group $G$ with trivial center? -/
def PolynomialOrderBoundQuestion : Prop :=
  ∃ (C d : ℕ), ∀ (G : Type) [Group G] (n : ℕ) [Group.IsNBFC G n],
    Subgroup.center G = ⊥ → Finite G ∧ Nat.card G ≤ C * n ^ d

/-- Unfolding identity for `PolynomialOrderBoundQuestion`. -/
theorem polynomialOrderBoundQuestion_def :
    PolynomialOrderBoundQuestion =
      ∃ (C d : ℕ), ∀ (G : Type) [Group G] (n : ℕ) [Group.IsNBFC G n],
        Subgroup.center G = ⊥ → Finite G ∧ Nat.card G ≤ C * n ^ d := by
  rw [PolynomialOrderBoundQuestion]

/-- Characterization of `PolynomialOrderBoundQuestion`. -/
@[simp, grind =]
theorem polynomialOrderBoundQuestion_iff :
    PolynomialOrderBoundQuestion ↔
      ∃ (C d : ℕ), ∀ (G : Type) [Group G] (n : ℕ) [Group.IsNBFC G n],
        Subgroup.center G = ⊥ → Finite G ∧ Nat.card G ≤ C * n ^ d := by
  rw [PolynomialOrderBoundQuestion]

/-- Universe-polymorphic characterization of `PolynomialOrderBoundQuestion`. -/
theorem polynomialOrderBoundQuestion_univ_iff.{u} :
    PolynomialOrderBoundQuestion ↔
      ∃ (C d : ℕ), ∀ (G : Type u) [Group G] (n : ℕ) [Group.IsNBFC G n],
        Subgroup.center G = ⊥ → Finite G ∧ Nat.card G ≤ C * n ^ d := by
  rw [polynomialOrderBoundQuestion_def]
  constructor
  · rintro ⟨C, d, hCd⟩
    refine ⟨C, d, fun G _ n _ hz ↦ ?_⟩
    have hfin : Finite G := finite_of_center_eq_bot (n := n) hz
    obtain ⟨G', _, _, ⟨φ⟩⟩ := Finite.exists_type_univ_nonempty_mulEquiv.{u, 0} G
    have _ : Group.IsNBFC G' n := (φ.isNBFC_iff).mp ‹_›
    have hz' : Subgroup.center G' = ⊥ := mulEquiv_center_eq_bot φ hz
    refine ⟨hfin, ?_⟩
    rw [Nat.card_congr φ.toEquiv]
    exact (hCd G' n hz').2
  · rintro ⟨C, d, hCd⟩
    refine ⟨C, d, fun G _ n _ hz ↦ ?_⟩
    let φ : ULift.{u} G ≃* G := MulEquiv.ulift
    have _ : Group.IsNBFC (ULift.{u} G) n := (φ.symm.isNBFC_iff).mp ‹_›
    have hzU : Subgroup.center (ULift.{u} G) = ⊥ := mulEquiv_center_eq_bot φ.symm hz
    obtain ⟨hfinU, hleU⟩ := hCd (ULift.{u} G) n hzU
    exact ⟨Finite.of_equiv (ULift.{u} G) Equiv.ulift,
      (Nat.card_congr φ.symm.toEquiv).trans_le hleU⟩

/-- `CenterlessBFCConjecture` implies `PolynomialOrderBoundQuestion` with $C = 1$ and $d = 2$. -/
theorem centerlessBFCConjecture_implies_polynomialQuestion :
    CenterlessBFCConjecture → PolynomialOrderBoundQuestion := by
  intro hG
  refine ⟨1, 2, fun G _ n _ hz ↦ ?_⟩
  have hfin : Finite G := finite_of_center_eq_bot (n := n) hz
  refine ⟨hfin, ?_⟩
  rw [one_mul]
  rcases subsingleton_or_nontrivial G with hsub | hnt
  · rw [Nat.card_unique]
    exact Nat.one_le_pow 2 _ (Group.IsNBFC.one_le (G := G))
  · exact (hG G n hz).trans (Nat.sub_le _ _)

/-- Open question on soluble centerless BFC groups: does every nontrivial finite soluble $n$-BFC
group $G$ with trivial center satisfy $|G| \le n^2 - n$? -/
def SolubleCenterlessBFCQuestion : Prop :=
  ∀ (G : Type) [Group G] [Finite G] [Nontrivial G] [Group.IsSolvable G] (n : ℕ)
    [Group.IsNBFC G n], Subgroup.center G = ⊥ → Nat.card G ≤ n ^ 2 - n

/-- Unfolding identity for `SolubleCenterlessBFCQuestion`. -/
theorem solubleCenterlessBFCQuestion_def :
    SolubleCenterlessBFCQuestion =
      ∀ (G : Type) [Group G] [Finite G] [Nontrivial G] [Group.IsSolvable G] (n : ℕ)
        [Group.IsNBFC G n], Subgroup.center G = ⊥ → Nat.card G ≤ n ^ 2 - n := by
  rw [SolubleCenterlessBFCQuestion]

/-- Characterization of `SolubleCenterlessBFCQuestion`. -/
@[simp, grind =]
theorem solubleCenterlessBFCQuestion_iff :
    SolubleCenterlessBFCQuestion ↔
      ∀ (G : Type) [Group G] [Finite G] [Nontrivial G] [Group.IsSolvable G] (n : ℕ)
        [Group.IsNBFC G n], Subgroup.center G = ⊥ → Nat.card G ≤ n ^ 2 - n := by
  rw [SolubleCenterlessBFCQuestion]

/-- Universe-polymorphic characterization of `SolubleCenterlessBFCQuestion`. -/
theorem solubleCenterlessBFCQuestion_univ_iff.{u} :
    SolubleCenterlessBFCQuestion ↔
      ∀ (G : Type u) [Group G] [Finite G] [Nontrivial G] [Group.IsSolvable G] (n : ℕ)
        [Group.IsNBFC G n], Subgroup.center G = ⊥ → Nat.card G ≤ n ^ 2 - n := by
  rw [solubleCenterlessBFCQuestion_def]
  refine ⟨fun hS G _ _ _ _ n _ hz ↦ ?_, fun hU G _ _ _ _ n _ hz ↦ ?_⟩
  · obtain ⟨G', _, _, ⟨φ⟩⟩ := Finite.exists_type_univ_nonempty_mulEquiv.{u, 0} G
    have _ : Nontrivial G' := φ.symm.toEquiv.nontrivial
    have _ : Group.IsSolvable G' :=
      Group.isSolvable_of_surjective (f := (φ : G →* G')) φ.surjective
    have _ : Group.IsNBFC G' n := (φ.isNBFC_iff).mp ‹_›
    have hz' : Subgroup.center G' = ⊥ := mulEquiv_center_eq_bot φ hz
    rw [Nat.card_congr φ.toEquiv]
    exact hS G' n hz'
  · let φ : ULift.{u} G ≃* G := MulEquiv.ulift
    have _ : Finite (ULift.{u} G) := Finite.of_equiv G Equiv.ulift.symm
    have _ : Group.IsSolvable (ULift.{u} G) :=
      Group.isSolvable_of_surjective (f := (φ.symm : G →* ULift.{u} G)) φ.symm.surjective
    have _ : Group.IsNBFC (ULift.{u} G) n := (φ.symm.isNBFC_iff).mp ‹_›
    have hzU : Subgroup.center (ULift.{u} G) = ⊥ := mulEquiv_center_eq_bot φ.symm hz
    rw [Nat.card_congr φ.symm.toEquiv]
    exact hU (ULift.{u} G) n hzU

/-- `CenterlessBFCConjecture` implies its restriction `SolubleCenterlessBFCQuestion` to soluble
groups. -/
theorem centerlessBFCConjecture_implies_solubleQuestion :
    CenterlessBFCConjecture → SolubleCenterlessBFCQuestion := by
  rw [centerlessBFCConjecture_def, solubleCenterlessBFCQuestion_iff]
  intro h G _ _ _ _ n _ hz
  exact h G n hz

/-- Open question on linear generator-rank bounds: does there exist a linear function
$f(t) = c t + b$ such that $\mathrm{rank}(G) \le f(\log_2 \mathrm{bfc}(G))$ for every finite group
$G$ with trivial center? -/
def LinearRankLogBFCQuestion : Prop :=
  ∃ c b : ℝ, ∀ (G : Type) [Group G] [Finite G],
    Subgroup.center G = ⊥ → (Group.rank G : ℝ) ≤ c * Real.logb 2 (Group.bfcNumber G : ℝ) + b

/-- Unfolding identity for `LinearRankLogBFCQuestion`. -/
theorem linearRankLogBFCQuestion_def :
    LinearRankLogBFCQuestion =
      ∃ c b : ℝ, ∀ (G : Type) [Group G] [Finite G],
        Subgroup.center G = ⊥ →
          (Group.rank G : ℝ) ≤ c * Real.logb 2 (Group.bfcNumber G : ℝ) + b := by
  rw [LinearRankLogBFCQuestion]

/-- Characterization of `LinearRankLogBFCQuestion`. -/
@[simp, grind =]
theorem linearRankLogBFCQuestion_iff :
    LinearRankLogBFCQuestion ↔
      ∃ c b : ℝ, ∀ (G : Type) [Group G] [Finite G],
        Subgroup.center G = ⊥ →
          (Group.rank G : ℝ) ≤ c * Real.logb 2 (Group.bfcNumber G : ℝ) + b := by
  rw [LinearRankLogBFCQuestion]

/-- Universe-polymorphic characterization of `LinearRankLogBFCQuestion`. -/
theorem linearRankLogBFCQuestion_univ_iff.{u} :
    LinearRankLogBFCQuestion ↔
      ∃ c b : ℝ, ∀ (G : Type u) [Group G] [Finite G],
        Subgroup.center G = ⊥ →
          (Group.rank G : ℝ) ≤ c * Real.logb 2 (Group.bfcNumber G : ℝ) + b := by
  rw [linearRankLogBFCQuestion_def]
  constructor
  · rintro ⟨c, b, hcb⟩
    refine ⟨c, b, fun G _ _ hz ↦ ?_⟩
    obtain ⟨G', _, _, ⟨φ⟩⟩ := Finite.exists_type_univ_nonempty_mulEquiv.{u, 0} G
    have hz' : Subgroup.center G' = ⊥ := mulEquiv_center_eq_bot φ hz
    have hrank : Group.rank G = Group.rank G' := Group.rank_congr φ
    rw [hrank, MulEquiv.bfcNumber_eq φ]
    exact hcb G' hz'
  · rintro ⟨c, b, hcb⟩
    refine ⟨c, b, fun G _ _ hz ↦ ?_⟩
    let φ : ULift.{u} G ≃* G := MulEquiv.ulift
    have _ : Finite (ULift.{u} G) := Finite.of_equiv G Equiv.ulift.symm
    have hzU : Subgroup.center (ULift.{u} G) = ⊥ := mulEquiv_center_eq_bot φ.symm hz
    have hrank : Group.rank G = Group.rank (ULift.{u} G) := Group.rank_congr φ.symm
    rw [hrank, MulEquiv.bfcNumber_eq φ.symm]
    exact hcb (ULift.{u} G) hzU

end OpenQuestions

end Papers.arxiv_2609_31387

end
