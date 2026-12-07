module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shisheng Li, Yong Su, "Solutions to several
   problems on infinite sumset configurations", arXiv:2610.39637 (v1),
   https://arxiv.org/abs/2610.39637. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Data.Fintype.Pi
public import Papers.arxiv_2610_39637.FibreDensityN2
public import TauCeti.GroupTheory.Amenable.DiscreteFoelner

import Mathlib.Algebra.Group.Action.Pointwise.Finset
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Card
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Corners in $G^2$ and $G^d$ and Negative Answers to Question 5.23 and Question §5.4(b)

This module formalizes Section 5 (`sections/groups.tex`) of Shisheng Li and
Yong Su, *Solutions to several problems on infinite sumset configurations* (`arXiv:2610.39637v1`),
under standard Lean axioms:

* **General group Følner properties**: a left Følner sequence (`IsLeftFolnerSeq`) in a group $G$
  generates $G$ (`subgroup_closure_iUnion_eq_top_of_isLeftFolnerSeq`), forcing `Countable G`
  (`countable_of_exists_isLeftFolnerSeq`), `TauCeti.Amenable G` (`amenable_of_isLeftFolnerSeq`,
  `exists_isLeftFolnerSeq_of_amenable`), and $|\Phi_M| \to \infty$ when $G$ is infinite
  (`lem_folnergrow`).
* **Literal Question 5.23 and Question §5.4(b)**: for $e : \mathbb{N} \simeq G$, $d \ge 2$, and
  left Følner $\Phi$, $E_d = \{x \in G^d : e^{-1}(x_1) < e^{-1}(x_d)\}$
  (`literalCornerCounterexample`) has fibre densities $1$, cube density $1/2$, and finite
  first-axis intersections (`thm_q523literal`), refuting Question 5.23 (`question_5_23_negative`)
  and Question §5.4(b) (`question_5_4b_negative`, `question_5_4b_negative_amenable`).
* **Repaired Question (a) on $\mathbb{N}$, $\mathbb{Z}^2$, and $\mathbb{Z}^d$**: the square-block
  transfers $\tilde{A} \subseteq \mathbb{Z}^2$ (`intTransferSet`) and $\tilde{A}^{(d)} \subseteq
  \mathbb{Z}^d$ (`intTransferSetDim`) have fibre densities $1/4$ along $\Phi_M = [1, M]$ while
  avoiding all shifted top corners along injective $b : \mathbb{N} \to \mathbb{Z}$
  (`lem_Ztransfer`, `thm_repairA`, `repairA_posNat_negative`, `repairA_int_negative`).

## Main declarations

* `Papers.arxiv_2610_39637.IsLeftFolnerSeq`, `Papers.arxiv_2610_39637.lem_folnergrow`,
  `Papers.arxiv_2610_39637.countable_of_exists_isLeftFolnerSeq`,
  `Papers.arxiv_2610_39637.amenable_of_isLeftFolnerSeq`,
  `Papers.arxiv_2610_39637.exists_isLeftFolnerSeq_of_amenable`.
* `Papers.arxiv_2610_39637.groupRowFibre`, `Papers.arxiv_2610_39637.groupColFibre`,
  `Papers.arxiv_2610_39637.SatisfiesRowFibrePosLiminf`,
  `Papers.arxiv_2610_39637.ContainsGroupCorner2D`,
  `Papers.arxiv_2610_39637.SatisfiesLastFibrePosLiminf`,
  `Papers.arxiv_2610_39637.SatisfiesFirstFibrePosLiminf`,
  `Papers.arxiv_2610_39637.ContainsGroupCorner`.
* `Papers.arxiv_2610_39637.literalCornerCounterexample`,
  `Papers.arxiv_2610_39637.thm_q523literal`, `Papers.arxiv_2610_39637.question_5_23_negative`,
  `Papers.arxiv_2610_39637.question_5_4b_negative`, `Papers.arxiv_2610_39637.posAbsInt`,
  `Papers.arxiv_2610_39637.intTransferSet`, `Papers.arxiv_2610_39637.intTransferSetDim`,
  `Papers.arxiv_2610_39637.lem_Ztransfer`, `Papers.arxiv_2610_39637.thm_repairA`,
  `Papers.arxiv_2610_39637.repairA_int_negative`.

## Source correspondence

* `sections/groups.tex` (Section 5, lines 486–728):
  §5.1 & Lemma 5.1 (lines 499–545), §5.2 & Theorem 5.2 (lines
  547–617), §5.3, & Theorem 5.5 (lines 652–718).

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped Pointwise Topology symmDiff

namespace Papers.arxiv_2610_39637

/-! ### Subsection 5.1: Left Følner sequences, countability, amenability, and growth -/

/-- A left Følner sequence in a group $G$: nonempty finite subsets $\Phi_M \subseteq G$ with
$|\Phi_M \cap g \Phi_M| / |\Phi_M| \to 1$ as $M \to \infty$ for every $g \in G$. -/
@[expose]
def IsLeftFolnerSeq {G : Type*} [Group G] (Φ : ℕ → Finset G) : Prop :=
  (∀ M : ℕ, (Φ M).Nonempty) ∧ ∀ g : G, Tendsto (fun M : ℕ ↦
    ((((Φ M : Set G) ∩ ((g * ·) '' (Φ M : Set G))).ncard : ℝ) / ((Φ M).card : ℝ))) atTop (𝓝 1)

theorem isLeftFolnerSeq_def {G : Type*} [Group G] (Φ : ℕ → Finset G) :
    IsLeftFolnerSeq Φ = ((∀ M : ℕ, (Φ M).Nonempty) ∧ ∀ g : G, Tendsto (fun M : ℕ ↦
      ((((Φ M : Set G) ∩ ((g * ·) '' (Φ M : Set G))).ncard : ℝ) / ((Φ M).card : ℝ)))
      atTop (𝓝 1)) := rfl

@[grind =] lemma isLeftFolnerSeq_iff {G : Type*} [Group G] {Φ : ℕ → Finset G} :
    IsLeftFolnerSeq Φ ↔ (∀ M : ℕ, (Φ M).Nonempty) ∧ ∀ g : G, Tendsto (fun M : ℕ ↦
      ((((Φ M : Set G) ∩ ((g * ·) '' (Φ M : Set G))).ncard : ℝ) / ((Φ M).card : ℝ)))
      atTop (𝓝 1) := Iff.rfl

/-- `Finset`-cardinality characterization of `IsLeftFolnerSeq` under `DecidableEq G`. -/
theorem isLeftFolnerSeq_iff_card_inter_image {G : Type*} [Group G] [DecidableEq G]
    {Φ : ℕ → Finset G} :
    IsLeftFolnerSeq Φ ↔ (∀ M : ℕ, (Φ M).Nonempty) ∧ ∀ g : G, Tendsto (fun M : ℕ ↦
      (((Φ M ∩ (Φ M).image (g * ·)).card : ℝ) / ((Φ M).card : ℝ))) atTop (𝓝 1) := by
  simp_rw [isLeftFolnerSeq_iff, ← Finset.coe_image, ← Finset.coe_inter, Set.ncard_coe_finset]

private lemma card_image_mul_symmDiff {G : Type*} [Group G] [DecidableEq G] (g : G)
    (F : Finset G) :
    (((F.image (g * ·)) ∆ F).card : ℕ) + 2 * (F ∩ F.image (g * ·)).card = 2 * F.card := by
  have hT : (F.image (g * ·)).card = F.card :=
    Finset.card_image_of_injective _ (mul_right_injective g)
  rw [Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
  have h1 := Finset.card_sdiff_add_card_inter (F.image (g * ·)) F
  have h2 := Finset.card_sdiff_add_card_inter F (F.image (g * ·))
  rw [Finset.inter_comm] at h1; omega

/-- Symmetric-difference characterization $|g \Phi_M \triangle \Phi_M| / |\Phi_M| \to 0$ of a left
Følner sequence. -/
theorem isLeftFolnerSeq_iff_symmDiff {G : Type*} [Group G] [DecidableEq G] {Φ : ℕ → Finset G} :
    IsLeftFolnerSeq Φ ↔ (∀ M : ℕ, (Φ M).Nonempty) ∧ ∀ g : G, Tendsto (fun M : ℕ ↦
      ((((Φ M).image (g * ·)) ∆ Φ M).card : ℝ) / ((Φ M).card : ℝ)) atTop (𝓝 0) := by
  rw [isLeftFolnerSeq_iff_card_inter_image]
  have key : ∀ (g : G) (M : ℕ), (Φ M).Nonempty →
      ((((Φ M).image (g * ·)) ∆ Φ M).card : ℝ) / ((Φ M).card : ℝ) =
        2 - 2 * (((Φ M ∩ (Φ M).image (g * ·)).card : ℝ) / ((Φ M).card : ℝ)) := fun g M hM ↦ by
    have hp : (0 : ℝ) < ((Φ M).card : ℝ) := by exact_mod_cast hM.card_pos
    have h : ((((Φ M).image (g * ·)) ∆ Φ M).card : ℝ) +
        2 * ((Φ M ∩ (Φ M).image (g * ·)).card : ℝ) = 2 * ((Φ M).card : ℝ) := by
      exact_mod_cast card_image_mul_symmDiff g (Φ M)
    field_simp; linarith
  refine ⟨fun ⟨hne, hg⟩ ↦ ⟨hne, fun g ↦ ?_⟩, fun ⟨hne, hg⟩ ↦ ⟨hne, fun g ↦ ?_⟩⟩
  · have hlim := (tendsto_const_nhds (x := (2 : ℝ))).sub ((hg g).const_mul (2 : ℝ))
    rw [show (2 : ℝ) - 2 * 1 = 0 by norm_num] at hlim
    exact hlim.congr fun M ↦ (key g M (hne M)).symm
  · have hlim := ((tendsto_const_nhds (x := (2 : ℝ))).sub (hg g)).div_const (2 : ℝ)
    rw [show ((2 : ℝ) - 0) / 2 = 1 by norm_num] at hlim
    exact hlim.congr fun M ↦ by rw [key g M (hne M)]; ring

private lemma exists_mem_inter_image_of_isLeftFolnerSeq {G : Type*} [Group G]
    {Φ : ℕ → Finset G} (hΦ : IsLeftFolnerSeq Φ) (g : G) :
    ∃ M : ℕ, ∃ x ∈ Φ M, g * x ∈ Φ M := by
  obtain ⟨M, hM⟩ := ((hΦ.2 g).eventually (lt_mem_nhds (zero_lt_one' ℝ))).exists
  by_contra hnone; push Not at hnone
  have hemp : (Φ M : Set G) ∩ ((g * ·) '' (Φ M : Set G)) = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr (by rintro _ ⟨hz, x, hx, rfl⟩; exact hnone M x hx hz)
  rw [hemp, Set.ncard_empty, Nat.cast_zero, zero_div] at hM
  exact lt_irrefl (0 : ℝ) hM

/-- For any left Følner sequence $\Phi$ in $G$, the subgroup generated by $\bigcup_M \Phi_M$ is
$G$. -/
theorem subgroup_closure_iUnion_eq_top_of_isLeftFolnerSeq {G : Type*} [Group G]
    {Φ : ℕ → Finset G} (hΦ : IsLeftFolnerSeq Φ) :
    Subgroup.closure (⋃ M : ℕ, (Φ M : Set G)) = ⊤ := by
  rw [Subgroup.eq_top_iff']; intro g
  obtain ⟨M, x, hx, hgx⟩ := exists_mem_inter_image_of_isLeftFolnerSeq hΦ g
  have hxH : x ∈ Subgroup.closure (⋃ N : ℕ, (Φ N : Set G)) :=
    Subgroup.subset_closure (Set.mem_iUnion.mpr ⟨M, hx⟩)
  have hgxH : g * x ∈ Subgroup.closure (⋃ N : ℕ, (Φ N : Set G)) :=
    Subgroup.subset_closure (Set.mem_iUnion.mpr ⟨M, hgx⟩)
  simpa [mul_assoc] using mul_mem hgxH (inv_mem hxH)

/-- Any group admitting a left Følner sequence is countable. -/
theorem countable_of_isLeftFolnerSeq {G : Type*} [Group G] {Φ : ℕ → Finset G}
    (hΦ : IsLeftFolnerSeq Φ) : Countable G := by
  classical
  let T : Set G := ⋃ M : ℕ, (((Φ M ×ˢ Φ M).image (fun p : G × G ↦ p.1 * p.2⁻¹) : Finset G) : Set G)
  have hT : T.Countable := Set.countable_iUnion fun M ↦ Finset.countable_toSet _
  refine Set.countable_univ_iff.mp (hT.mono fun g _ ↦ ?_)
  obtain ⟨M, x, hx, hgx⟩ := exists_mem_inter_image_of_isLeftFolnerSeq hΦ g
  refine Set.mem_iUnion.mpr ⟨M, ?_⟩
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_product]
  exact ⟨(g * x, x), ⟨hgx, hx⟩, by simp⟩

/-- Existence of a left Følner sequence in a group $G$ implies `Countable G`. -/
theorem countable_of_exists_isLeftFolnerSeq {G : Type*} [Group G]
    (h : ∃ Φ : ℕ → Finset G, IsLeftFolnerSeq Φ) : Countable G :=
  let ⟨_, hΦ⟩ := h; countable_of_isLeftFolnerSeq hΦ

private lemma smul_finset_eq_image_mul {G : Type*} [Group G] [DecidableEq G] (g : G)
    (F : Finset G) : g • F = F.image (g * ·) := by
  ext z; simp only [Finset.mem_smul_finset, Finset.mem_image]; rfl

/-- Any topological group admitting a left Følner sequence is amenable (`TauCeti.Amenable`). -/
theorem amenable_of_isLeftFolnerSeq {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {Φ : ℕ → Finset G} (hΦ : IsLeftFolnerSeq Φ) : TauCeti.Amenable G := by
  classical
  obtain ⟨hne, hsym⟩ := isLeftFolnerSeq_iff_symmDiff.mp hΦ
  exact TauCeti.Amenable.of_tendsto_card_smul_symmDiff_div_card
    (Filter.Eventually.of_forall hne) fun g ↦
    (hsym g).congr fun M ↦ by rw [smul_finset_eq_image_mul]

/-- Every countable discrete amenable group (`TauCeti.Amenable G`) admits a left Følner
sequence. -/
theorem exists_isLeftFolnerSeq_of_amenable (G : Type*) [Group G] [Countable G]
    [TopologicalSpace G] [DiscreteTopology G] [TauCeti.Amenable G] :
    ∃ Φ : ℕ → Finset G, IsLeftFolnerSeq Φ := by
  classical
  obtain ⟨enum, henum⟩ := exists_surjective_nat G
  let K : ℕ → Finset G := fun M ↦ (Finset.range (M + 1)).image enum
  have hex : ∀ M : ℕ, ∃ F : Finset G, F.Nonempty ∧
      ∀ g ∈ K M, (((g • F) ∆ F).card : ℝ) < (1 / ((M : ℝ) + 1)) * (F.card : ℝ) :=
    fun M ↦ (TauCeti.amenable_iff_exists_finset.mp inferInstance) (K M) (1 / ((M : ℝ) + 1))
      (by positivity)
  choose Φ hΦ using hex
  refine ⟨Φ, isLeftFolnerSeq_iff_symmDiff.mpr ⟨fun M ↦ (hΦ M).1, fun g ↦ ?_⟩⟩
  obtain ⟨m₀, rfl⟩ := henum g
  refine squeeze_zero_norm' ?_ tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [eventually_ge_atTop m₀] with M hM
  have hgK : enum m₀ ∈ K M := Finset.mem_image.mpr ⟨m₀, Finset.mem_range.mpr (by omega), rfl⟩
  have hp : (0 : ℝ) < ((Φ M).card : ℝ) := by exact_mod_cast (hΦ M).1.card_pos
  have hlt := (hΦ M).2 (enum m₀) hgK
  rw [smul_finset_eq_image_mul] at hlt
  rw [Real.norm_of_nonneg (by positivity), div_le_iff₀ hp]; exact hlt.le

/-- In an infinite group $G$, any left Følner sequence $\Phi$ satisfies $|\Phi_M| \to \infty$. -/
theorem lem_folnergrow {G : Type*} [Group G] [Infinite G] {Φ : ℕ → Finset G}
    (hΦ : IsLeftFolnerSeq Φ) : Tendsto (fun M : ℕ ↦ (Φ M).card) atTop atTop := by
  classical
  obtain ⟨hne, hsym⟩ := isLeftFolnerSeq_iff_symmDiff.mp hΦ
  rw [tendsto_atTop]; intro K; by_contra h; rw [not_eventually] at h; simp only [not_le] at h
  obtain ⟨S, hS⟩ := Infinite.exists_subset_card_eq G K
  have hK : (0 : ℝ) < 1 / (K : ℝ) := by
    obtain ⟨M, hM⟩ := h.exists; have : 0 < K := lt_of_le_of_lt (Nat.zero_le _) hM; positivity
  have hev : ∀ᶠ M : ℕ in atTop, ∀ x ∈ S,
      ((((Φ M).image (x * ·)) ∆ Φ M).card : ℝ) / ((Φ M).card : ℝ) < 1 / (K : ℝ) := by
    rw [eventually_all_finset]; exact fun x _ ↦ (hsym x).eventually (gt_mem_nhds hK)
  obtain ⟨M, hM, hN'⟩ := (h.and_eventually hev).exists
  have hpos : 0 < (Φ M).card := (hne M).card_pos
  have hfix : ∀ x ∈ S, (Φ M).image (x * ·) = Φ M := fun x hx ↦ by
    by_contra hne_eq
    have hc : 1 ≤ (((Φ M).image (x * ·)) ∆ Φ M).card := by
      rw [Nat.one_le_iff_ne_zero, Ne, Finset.card_eq_zero]
      exact fun h0 ↦ hne_eq (symmDiff_eq_bot.mp h0)
    have hge : (1 : ℝ) / (K : ℝ) ≤
        ((((Φ M).image (x * ·)) ∆ Φ M).card : ℝ) / ((Φ M).card : ℝ) := by
      rw [div_le_div_iff₀ (by exact_mod_cast lt_trans hpos hM) (by exact_mod_cast hpos)]
      have : ((Φ M).card : ℝ) ≤ (K : ℝ) := by exact_mod_cast hM.le
      have : (1 : ℝ) ≤ ((((Φ M).image (x * ·)) ∆ Φ M).card : ℝ) := by exact_mod_cast hc
      nlinarith
    linarith [hN' x hx]
  obtain ⟨y, hy⟩ := hne M
  have hsub : S.image (· * y) ⊆ Φ M := fun z hz ↦ by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    rw [← hfix x hx]; exact Finset.mem_image_of_mem _ hy
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (mul_left_injective y), hS] at hle; omega

/-! ### Row/column fibres in `G^2`, coordinate fibres in `G^d`, and corner configurations -/

/-- Row fibre $A_g = \{h \in G : (g, h) \in A\}$ of $A \subseteq G \times G$ over $g \in G$. -/
@[expose]
def groupRowFibre {G : Type*} (A : Set (G × G)) (g : G) : Set G := {h : G | (g, h) ∈ A}
theorem groupRowFibre_def {G : Type*} (A : Set (G × G)) (g : G) :
    groupRowFibre A g = {h : G | (g, h) ∈ A} := rfl
@[simp, grind =] lemma mem_groupRowFibre_iff {G : Type*} {A : Set (G × G)} {g h : G} :
    h ∈ groupRowFibre A g ↔ (g, h) ∈ A := Iff.rfl

/-- Column fibre $A^h = \{g \in G : (g, h) \in A\}$ of $A \subseteq G \times G$ over $h \in G$. -/
@[expose]
def groupColFibre {G : Type*} (A : Set (G × G)) (h : G) : Set G := {g : G | (g, h) ∈ A}
theorem groupColFibre_def {G : Type*} (A : Set (G × G)) (h : G) :
    groupColFibre A h = {g : G | (g, h) ∈ A} := rfl
@[simp, grind =] lemma mem_groupColFibre_iff {G : Type*} {A : Set (G × G)} {g h : G} :
    g ∈ groupColFibre A h ↔ (g, h) ∈ A := Iff.rfl

/-- Cofinite lower density $\liminf_{g \to \infty} \underline{d}_\Phi(A_g)$ of row fibres of
$A \subseteq G \times G$. -/
@[expose]
noncomputable def rowFibreLiminf {G : Type*} (Φ : ℕ → Finset G) (A : Set (G × G)) : ℝ :=
  Filter.liminf (fun g : G ↦ folnerLowerDensity Φ (groupRowFibre A g)) Filter.cofinite
theorem rowFibreLiminf_def {G : Type*} (Φ : ℕ → Finset G) (A : Set (G × G)) :
    rowFibreLiminf Φ A =
      Filter.liminf (fun g : G ↦ folnerLowerDensity Φ (groupRowFibre A g)) Filter.cofinite := rfl

/-- Positivity of the cofinite lower row-fibre density `0 < rowFibreLiminf Φ A`. -/
@[expose]
def SatisfiesRowFibrePosLiminf {G : Type*} (Φ : ℕ → Finset G) (A : Set (G × G)) : Prop :=
  0 < rowFibreLiminf Φ A
theorem satisfiesRowFibrePosLiminf_def {G : Type*} (Φ : ℕ → Finset G) (A : Set (G × G)) :
    SatisfiesRowFibrePosLiminf Φ A = (0 < rowFibreLiminf Φ A) := rfl
@[simp, grind =] lemma satisfiesRowFibrePosLiminf_iff {G : Type*} {Φ : ℕ → Finset G}
    {A : Set (G × G)} : SatisfiesRowFibrePosLiminf Φ A ↔ 0 < rowFibreLiminf Φ A := Iff.rfl

/-- Corner containment $\{(t, s), (b(i) t, s), (b(i) t, b(j) s) : i < j\} \subseteq A$. -/
@[expose]
def ContainsGroupCorner2D {G : Type*} [Mul G] (A : Set (G × G)) (p : G × G) (b : ℕ → G) : Prop :=
  p ∈ A ∧ (∀ i : ℕ, (b i * p.1, p.2) ∈ A) ∧ ∀ i j : ℕ, i < j → (b i * p.1, b j * p.2) ∈ A
theorem containsGroupCorner2D_def {G : Type*} [Mul G] (A : Set (G × G)) (p : G × G) (b : ℕ → G) :
    ContainsGroupCorner2D A p b = (p ∈ A ∧ (∀ i : ℕ, (b i * p.1, p.2) ∈ A) ∧
      ∀ i j : ℕ, i < j → (b i * p.1, b j * p.2) ∈ A) := rfl
@[grind =] lemma containsGroupCorner2D_iff {G : Type*} [Mul G] {A : Set (G × G)} {p : G × G}
    {b : ℕ → G} : ContainsGroupCorner2D A p b ↔ p ∈ A ∧ (∀ i : ℕ, (b i * p.1, p.2) ∈ A) ∧
      ∀ i j : ℕ, i < j → (b i * p.1, b j * p.2) ∈ A := Iff.rfl

/-- The Cartesian cube $F^d = \mathrm{Fin}\, d \to F$ as a `Finset (Fin d → α)`. -/
@[expose]
def tupleCube {α : Type*} (d : ℕ) (F : Finset α) : Finset (Fin d → α) :=
  Fintype.piFinset fun _ : Fin d ↦ F
theorem tupleCube_def {α : Type*} (d : ℕ) (F : Finset α) :
    tupleCube d F = Fintype.piFinset fun _ : Fin d ↦ F := rfl
@[simp, grind =] lemma mem_tupleCube_iff {α : Type*} {d : ℕ} {F : Finset α} {x : Fin d → α} :
    x ∈ tupleCube d F ↔ ∀ r : Fin d, x r ∈ F := Fintype.mem_piFinset
@[simp] theorem card_tupleCube {α : Type*} (d : ℕ) (F : Finset α) :
    (tupleCube d F).card = F.card ^ d := by simp [tupleCube_def, Fintype.card_piFinset]

/-- Appends $h \in \alpha$ to $y : \mathrm{Fin}\, (d - 1) \to \alpha$ as the last coordinate. -/
@[expose]
def appendLast {α : Type*} {d : ℕ} (y : Fin (d - 1) → α) (h : α) : Fin d → α :=
  fun r ↦ if hr : (r : ℕ) < d - 1 then y ⟨r, hr⟩ else h
theorem appendLast_def {α : Type*} {d : ℕ} (y : Fin (d - 1) → α) (h : α) :
    appendLast y h = fun r : Fin d ↦ if hr : (r : ℕ) < d - 1 then y ⟨r, hr⟩ else h := rfl
@[simp] theorem appendLast_apply {α : Type*} {d : ℕ} (y : Fin (d - 1) → α) (h : α) (r : Fin d) :
    appendLast y h r = if hr : (r : ℕ) < d - 1 then y ⟨r, hr⟩ else h := rfl

/-- Prepends $x_1 \in \alpha$ to $y : \mathrm{Fin}\, (d - 1) \to \alpha$ as the first coordinate. -/
@[expose]
def prependFirst {α : Type*} {d : ℕ} (x₁ : α) (y : Fin (d - 1) → α) : Fin d → α :=
  fun r ↦ if hr : (r : ℕ) = 0 then x₁ else y ⟨(r : ℕ) - 1, by omega⟩
theorem prependFirst_def {α : Type*} {d : ℕ} (x₁ : α) (y : Fin (d - 1) → α) :
    prependFirst x₁ y =
      fun r : Fin d ↦ if hr : (r : ℕ) = 0 then x₁ else y ⟨(r : ℕ) - 1, by omega⟩ := rfl
@[simp] theorem prependFirst_apply {α : Type*} {d : ℕ} (x₁ : α) (y : Fin (d - 1) → α) (r : Fin d) :
    prependFirst x₁ y r = if hr : (r : ℕ) = 0 then x₁ else y ⟨(r : ℕ) - 1, by omega⟩ := rfl

/-- The last-coordinate fibre $\{h \in \alpha : (y_1, \dots, y_{d - 1}, h) \in A\}$ over $y$. -/
@[expose]
def lastCoordFibre {α : Type*} {d : ℕ} (A : Set (Fin d → α)) (y : Fin (d - 1) → α) : Set α :=
  {h : α | appendLast y h ∈ A}
theorem lastCoordFibre_def {α : Type*} {d : ℕ} (A : Set (Fin d → α)) (y : Fin (d - 1) → α) :
    lastCoordFibre A y = {h : α | appendLast y h ∈ A} := rfl
@[simp, grind =] lemma mem_lastCoordFibre_iff {α : Type*} {d : ℕ} {A : Set (Fin d → α)}
    {y : Fin (d - 1) → α} {h : α} : h ∈ lastCoordFibre A y ↔ appendLast y h ∈ A := Iff.rfl

/-- The first-coordinate fibre $\{y \in \alpha^{d - 1} : (x_1, y) \in A\}$ over $x_1$. -/
@[expose]
def firstCoordFibre {α : Type*} {d : ℕ} (A : Set (Fin d → α)) (x₁ : α) : Set (Fin (d - 1) → α) :=
  {y : Fin (d - 1) → α | prependFirst x₁ y ∈ A}
theorem firstCoordFibre_def {α : Type*} {d : ℕ} (A : Set (Fin d → α)) (x₁ : α) :
    firstCoordFibre A x₁ = {y : Fin (d - 1) → α | prependFirst x₁ y ∈ A} := rfl
@[simp, grind =] lemma mem_firstCoordFibre_iff {α : Type*} {d : ℕ} {A : Set (Fin d → α)} {x₁ : α}
    {y : Fin (d - 1) → α} : y ∈ firstCoordFibre A x₁ ↔ prependFirst x₁ y ∈ A := Iff.rfl

/-- Cofinite lower density of last-coordinate fibres of $A \subseteq \alpha^d$. -/
@[expose]
noncomputable def lastFibreLiminf {α : Type*} {d : ℕ} (Φ : ℕ → Finset α)
    (A : Set (Fin d → α)) : ℝ :=
  Filter.liminf (fun y : Fin (d - 1) → α ↦ folnerLowerDensity Φ (lastCoordFibre A y))
    Filter.cofinite
theorem lastFibreLiminf_def {α : Type*} {d : ℕ} (Φ : ℕ → Finset α) (A : Set (Fin d → α)) :
    lastFibreLiminf Φ A = Filter.liminf
      (fun y : Fin (d - 1) → α ↦ folnerLowerDensity Φ (lastCoordFibre A y)) Filter.cofinite := rfl

/-- Positivity condition `0 < lastFibreLiminf Φ A` on last-coordinate fibres of $A$. -/
@[expose]
def SatisfiesLastFibrePosLiminf {α : Type*} {d : ℕ} (Φ : ℕ → Finset α)
    (A : Set (Fin d → α)) : Prop := 0 < lastFibreLiminf Φ A
theorem satisfiesLastFibrePosLiminf_def {α : Type*} {d : ℕ} (Φ : ℕ → Finset α)
    (A : Set (Fin d → α)) : SatisfiesLastFibrePosLiminf Φ A = (0 < lastFibreLiminf Φ A) := rfl
@[simp, grind =] lemma satisfiesLastFibrePosLiminf_iff {α : Type*} {d : ℕ} {Φ : ℕ → Finset α}
    {A : Set (Fin d → α)} : SatisfiesLastFibrePosLiminf Φ A ↔ 0 < lastFibreLiminf Φ A := Iff.rfl

/-- Cofinite lower density of first-coordinate fibres of $A \subseteq \alpha^d$. -/
@[expose]
noncomputable def firstFibreLiminf {α : Type*} {d : ℕ} (Φ : ℕ → Finset α)
    (A : Set (Fin d → α)) : ℝ :=
  Filter.liminf
    (fun x₁ : α ↦ folnerLowerDensity (fun M ↦ tupleCube (d - 1) (Φ M)) (firstCoordFibre A x₁))
    Filter.cofinite
theorem firstFibreLiminf_def {α : Type*} {d : ℕ} (Φ : ℕ → Finset α) (A : Set (Fin d → α)) :
    firstFibreLiminf Φ A = Filter.liminf
      (fun x₁ : α ↦ folnerLowerDensity (fun M ↦ tupleCube (d - 1) (Φ M)) (firstCoordFibre A x₁))
      Filter.cofinite := rfl

/-- Positivity condition `0 < firstFibreLiminf Φ A` on first-coordinate fibres of $A$. -/
@[expose]
def SatisfiesFirstFibrePosLiminf {α : Type*} {d : ℕ} (Φ : ℕ → Finset α)
    (A : Set (Fin d → α)) : Prop := 0 < firstFibreLiminf Φ A
theorem satisfiesFirstFibrePosLiminf_def {α : Type*} {d : ℕ} (Φ : ℕ → Finset α)
    (A : Set (Fin d → α)) : SatisfiesFirstFibrePosLiminf Φ A = (0 < firstFibreLiminf Φ A) := rfl
@[simp, grind =] lemma satisfiesFirstFibrePosLiminf_iff {α : Type*} {d : ℕ} {Φ : ℕ → Finset α}
    {A : Set (Fin d → α)} : SatisfiesFirstFibrePosLiminf Φ A ↔ 0 < firstFibreLiminf Φ A := Iff.rfl

/-- The $j$-th vertex ($0 \le j \le d$) of the $d$-dimensional multiplicative corner with base $t$
and sequence $b$ along $i_1 < \dots < i_d$. -/
@[expose]
def groupCornerPoint {G : Type*} [Mul G] {d : ℕ} (t : Fin d → G) (b : ℕ → G) (i : Fin d → ℕ)
    (j : Fin (d + 1)) : Fin d → G :=
  fun r ↦ if (r : ℕ) < (j : ℕ) then b (i r) * t r else t r
theorem groupCornerPoint_def {G : Type*} [Mul G] {d : ℕ} (t : Fin d → G) (b : ℕ → G)
    (i : Fin d → ℕ) (j : Fin (d + 1)) :
    groupCornerPoint t b i j =
      fun r : Fin d ↦ if (r : ℕ) < (j : ℕ) then b (i r) * t r else t r := rfl
@[simp] theorem groupCornerPoint_apply {G : Type*} [Mul G] {d : ℕ} (t : Fin d → G) (b : ℕ → G)
    (i : Fin d → ℕ) (j : Fin (d + 1)) (r : Fin d) :
    groupCornerPoint t b i j r = if (r : ℕ) < (j : ℕ) then b (i r) * t r else t r := rfl

/-- Containment of the $(d + 1)$-point multiplicative corner configuration in $A \subseteq G^d$. -/
@[expose]
def ContainsGroupCorner {G : Type*} [Mul G] {d : ℕ} (A : Set (Fin d → G)) (t : Fin d → G)
    (b : ℕ → G) : Prop :=
  ∀ i : Fin d → ℕ, StrictMono i → ∀ j : Fin (d + 1), groupCornerPoint t b i j ∈ A
theorem containsGroupCorner_def {G : Type*} [Mul G] {d : ℕ} (A : Set (Fin d → G)) (t : Fin d → G)
    (b : ℕ → G) : ContainsGroupCorner A t b =
      (∀ i : Fin d → ℕ, StrictMono i → ∀ j : Fin (d + 1), groupCornerPoint t b i j ∈ A) := rfl
@[grind =] lemma containsGroupCorner_iff {G : Type*} [Mul G] {d : ℕ} {A : Set (Fin d → G)}
    {t : Fin d → G} {b : ℕ → G} : ContainsGroupCorner A t b ↔
      ∀ i : Fin d → ℕ, StrictMono i → ∀ j : Fin (d + 1), groupCornerPoint t b i j ∈ A := Iff.rfl

/-! ### Subsection 5.2: Counting helpers, $d = 2$ specialization, and Theorem `thm_q523literal` -/

private lemma hasFolnerDensity_one_of_compl_finite {G : Type*} [Group G] [Infinite G]
    {Φ : ℕ → Finset G} (hΦ : IsLeftFolnerSeq Φ) {S : Set G} (hS : Sᶜ.Finite) :
    HasFolnerDensity Φ S 1 := by
  classical
  rw [hasFolnerDensity_iff]
  have hc : Tendsto (fun M : ℕ ↦ ((Φ M).card : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp (lem_folnergrow hΦ)
  set c : ℕ := hS.toFinset.card
  have hlow : Tendsto (fun M : ℕ ↦ (1 : ℝ) - (c : ℝ) / ((Φ M).card : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (c : ℝ))).div_atTop hc)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
    (fun M ↦ ?_) (fun M ↦ AddCommGroup.folnerRelDensity_le_one (Φ M) S)
  rw [AddCommGroup.folnerRelDensity_eq_card_filter_div]
  have hp : (0 : ℝ) < ((Φ M).card : ℝ) := by exact_mod_cast (hΦ.1 M).card_pos
  have hsplit := Finset.card_filter_add_card_filter_not (s := Φ M) (fun x ↦ x ∈ S)
  have hle : ((Φ M).filter (fun x ↦ x ∉ S)).card ≤ c :=
    Finset.card_le_card fun x hx ↦ hS.mem_toFinset.mpr (Finset.mem_filter.mp hx).2
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add', one_sub_div hp.ne',
    div_le_div_iff_of_pos_right hp]
  have hsplit' : (((Φ M).filter (· ∈ S)).card : ℝ) +
      (((Φ M).filter (fun x ↦ x ∉ S)).card : ℝ) = ((Φ M).card : ℝ) := by exact_mod_cast hsplit
  have hle' : (((Φ M).filter (fun x ↦ x ∉ S)).card : ℝ) ≤ (c : ℝ) := by exact_mod_cast hle
  linarith

private lemma card_filter_tupleCube_last {α : Type*} (s : Finset α) (P : α → Prop)
    [DecidablePred P] {m : ℕ} (hm : 1 ≤ m) :
    ((tupleCube m s).filter (fun y : Fin m → α ↦ P (y ⟨m - 1, by omega⟩))).card =
      (s.filter P).card * s.card ^ (m - 1) := by
  rw [← card_tupleCube (m - 1) s, ← Finset.card_product]
  refine Finset.card_nbij'
    (fun y : Fin m → α ↦ (y ⟨m - 1, by omega⟩, fun j : Fin (m - 1) ↦ y ⟨j.1, by omega⟩))
    (fun p : α × (Fin (m - 1) → α) ↦ appendLast p.2 p.1) ?_ ?_ ?_ ?_
  · intro y hy
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_tupleCube_iff] at hy
    simp only [Finset.coe_product, Set.mem_prod, Finset.coe_filter, Set.mem_ofPred_eq,
      Finset.mem_coe, mem_tupleCube_iff]
    exact ⟨⟨hy.1 _, hy.2⟩, fun j ↦ hy.1 _⟩
  · intro p hp
    simp only [Finset.coe_product, Set.mem_prod, Finset.coe_filter, Set.mem_ofPred_eq,
      Finset.mem_coe, mem_tupleCube_iff] at hp
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_tupleCube_iff]
    refine ⟨fun r ↦ ?_, ?_⟩
    · rw [appendLast_apply]; split_ifs with hr
      · exact hp.2 ⟨r, hr⟩
      · exact hp.1.1
    · rw [appendLast_apply]; split_ifs with hr
      · dsimp at hr; omega
      · exact hp.1.2
  · intro y _
    funext r; dsimp only; rw [appendLast_apply]; split_ifs with hr
    · exact congrArg y (Fin.ext rfl)
    · exact congrArg y (Fin.ext (by dsimp; omega))
  · intro p _
    ext
    · dsimp only; rw [appendLast_apply]; split_ifs with hr
      · dsimp at hr; omega
      · rfl
    · rename_i j; dsimp only; rw [appendLast_apply]; split_ifs with hr
      · exact congrArg p.2 (Fin.ext rfl)
      · exact absurd j.isLt hr

private lemma folnerRelDensity_tupleCube_last {α : Type*} {s : Finset α} (hs : s.Nonempty)
    (S : Set α) {m : ℕ} (hm : 1 ≤ m) :
    AddCommGroup.folnerRelDensity (tupleCube m s) {y : Fin m → α | y ⟨m - 1, by omega⟩ ∈ S} =
      AddCommGroup.folnerRelDensity s S := by
  classical
  rw [AddCommGroup.folnerRelDensity_eq_card_filter_div,
    AddCommGroup.folnerRelDensity_eq_card_filter_div]
  have h1 := card_filter_tupleCube_last s (· ∈ S) hm
  have h2 : (tupleCube m s).card = s.card * s.card ^ (m - 1) := by
    rw [card_tupleCube, ← pow_succ', Nat.sub_add_cancel hm]
  have hp : (0 : ℝ) < (s.card : ℝ) := by exact_mod_cast hs.card_pos
  simp only [Set.mem_ofPred_eq] at h1 ⊢
  rw [h1, h2]; push_cast
  exact mul_div_mul_right _ _ (pow_ne_zero _ hp.ne')

private lemma card_filter_tupleCube_zero_last {α : Type*} (s : Finset α) (P : α → α → Prop)
    [∀ a b, Decidable (P a b)] {d : ℕ} (hd : 2 ≤ d) :
    ((tupleCube d s).filter
        (fun x : Fin d → α ↦ P (x ⟨0, by omega⟩) (x ⟨d - 1, by omega⟩))).card =
      ((s ×ˢ s).filter (fun q : α × α ↦ P q.1 q.2)).card * s.card ^ (d - 2) := by
  rw [← card_tupleCube (d - 2) s, ← Finset.card_product]
  refine Finset.card_nbij'
    (fun x : Fin d → α ↦
      ((x ⟨0, by omega⟩, x ⟨d - 1, by omega⟩), fun j : Fin (d - 2) ↦ x ⟨j.1 + 1, by omega⟩))
    (fun p : (α × α) × (Fin (d - 2) → α) ↦ fun r : Fin d ↦
      if h0 : (r : ℕ) = 0 then p.1.1 else if hl : (r : ℕ) = d - 1 then p.1.2
      else p.2 ⟨(r : ℕ) - 1, by omega⟩) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_tupleCube_iff] at hx
    simp only [Finset.coe_product, Set.mem_prod, Finset.coe_filter, Set.mem_ofPred_eq,
      Finset.mem_coe, mem_tupleCube_iff, Finset.mem_product]
    exact ⟨⟨⟨hx.1 _, hx.1 _⟩, hx.2⟩, fun j ↦ hx.1 _⟩
  · intro p hp
    simp only [Finset.coe_product, Set.mem_prod, Finset.coe_filter, Set.mem_ofPred_eq,
      Finset.mem_coe, mem_tupleCube_iff, Finset.mem_product] at hp
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_tupleCube_iff]
    refine ⟨fun r ↦ ?_, ?_⟩
    · split_ifs
      · exact hp.1.1.1
      · exact hp.1.1.2
      · exact hp.2 _
    · have hlast_ne : d - 1 ≠ 0 := by omega
      simp only [↓reduceDIte, hlast_ne]; exact hp.1.2
  · intro x _
    funext r; dsimp only; split_ifs with h0 hl
    · exact congrArg x (Fin.ext (by dsimp; omega))
    · exact congrArg x (Fin.ext (by dsimp; omega))
    · exact congrArg x (Fin.ext (by dsimp; omega))
  · intro p _
    have hlast_ne : d - 1 ≠ 0 := by omega
    ext
    · simp
    · simp [hlast_ne]
    · rename_i j
      have hj0 : j.1 + 1 ≠ 0 := by omega
      have hjl : j.1 + 1 ≠ d - 1 := by omega
      dsimp only; simp only [hj0, ↓reduceDIte, hjl]
      exact congrArg p.2 (Fin.ext rfl)

private lemma two_mul_card_lt_add_card {G : Type*} (e : ℕ ≃ G) (s : Finset G) :
    2 * ((s ×ˢ s).filter (fun p : G × G ↦ e.symm p.1 < e.symm p.2)).card + s.card =
      s.card ^ 2 := by
  have h1 := Finset.card_filter_add_card_filter_not (s := s ×ˢ s)
    (fun p : G × G ↦ e.symm p.1 < e.symm p.2)
  have h2 := Finset.card_filter_add_card_filter_not
    (s := (s ×ˢ s).filter (fun p : G × G ↦ ¬ e.symm p.1 < e.symm p.2))
    (fun p : G × G ↦ e.symm p.2 < e.symm p.1)
  rw [Finset.filter_filter, Finset.filter_filter] at h2
  have hR : ((s ×ˢ s).filter
        (fun p : G × G ↦ ¬ e.symm p.1 < e.symm p.2 ∧ e.symm p.2 < e.symm p.1)).card =
      ((s ×ˢ s).filter (fun p : G × G ↦ e.symm p.1 < e.symm p.2)).card := by
    refine Finset.card_nbij' Prod.swap Prod.swap ?_ ?_ (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
    · intro p hp
      simp only [Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.2⟩
    · intro p hp
      simp only [Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, not_lt.mpr hp.2.le, hp.2⟩
  have hD : ((s ×ˢ s).filter
        (fun p : G × G ↦ ¬ e.symm p.1 < e.symm p.2 ∧ ¬ e.symm p.2 < e.symm p.1)).card =
      s.card := by
    refine Finset.card_nbij' Prod.fst (fun x : G ↦ (x, x)) ?_ ?_ ?_ (fun _ _ ↦ by simp)
    · intro p hp
      simp only [Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq] at hp; exact hp.1.1
    · intro x hx; simp only [Finset.mem_coe] at hx; simp [hx]
    · intro p hp
      simp only [Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq] at hp
      have heq : p.1 = p.2 := e.symm.injective (le_antisymm (not_lt.mp hp.2.2) (not_lt.mp hp.2.1))
      ext <;> simp [heq]
  rw [hR, hD] at h2; rw [Finset.card_product] at h1; rw [sq]; omega

/-- Two-dimensional specialization equivalence between $A_2 \subseteq G \times G$ and its lift
$\{x \in G^2 : (x_0, x_1) \in A_2\} \subseteq \mathrm{Fin}\, 2 \to G$. -/
theorem twoDim_fibre_and_corner_equiv {G : Type*} [Mul G] (Φ : ℕ → Finset G)
    (A₂ : Set (G × G)) :
    let A : Set (Fin 2 → G) := {x : Fin 2 → G | (x 0, x 1) ∈ A₂}
    lastFibreLiminf Φ A = rowFibreLiminf Φ A₂ ∧ firstFibreLiminf Φ A = rowFibreLiminf Φ A₂ ∧
      ∀ (t : Fin 2 → G) (b : ℕ → G),
        ContainsGroupCorner A t b ↔ ContainsGroupCorner2D A₂ (t 0, t 1) b := by
  intro A
  have heq_last : ∀ y : Fin 1 → G, lastCoordFibre A y = groupRowFibre A₂ (y 0) :=
    fun y ↦ by ext h; simp [A]
  have heq_first : ∀ x₁ : G,
      folnerLowerDensity (fun M ↦ tupleCube 1 (Φ M)) (firstCoordFibre A x₁) =
        folnerLowerDensity Φ (groupRowFibre A₂ x₁) := fun x₁ ↦ by
    have hset : firstCoordFibre A x₁ = {y : Fin 1 → G | y ⟨0, by omega⟩ ∈ groupRowFibre A₂ x₁} := by
      ext y; rw [mem_firstCoordFibre_iff]; simp [A]
    rw [hset, folnerLowerDensity_def, folnerLowerDensity_def]; congr 1; funext M
    rcases (Φ M).eq_empty_or_nonempty with hemp | hne
    · rw [hemp, AddCommGroup.folnerRelDensity_def, AddCommGroup.folnerRelDensity_def]
      have hc0 : (tupleCube 1 (∅ : Finset G)).card = 0 := by simp
      simp [hc0]
    · exact folnerRelDensity_tupleCube_last hne (groupRowFibre A₂ x₁) (by omega)
  let e1 : (Fin 1 → G) ≃ G := ⟨fun y ↦ y 0, fun g _ ↦ g,
    fun y ↦ funext fun r ↦ congrArg y (Subsingleton.elim 0 r), fun _ ↦ rfl⟩
  have hcof : Filter.map e1 Filter.cofinite = Filter.cofinite := by
    ext S; simp only [Filter.mem_map, Filter.mem_cofinite]
    refine ⟨fun h ↦ (h.image e1).subset fun g hg ↦
      ⟨e1.symm g, by simpa using hg, e1.apply_symm_apply g⟩,
      fun h ↦ by rw [← Set.preimage_compl]; exact h.preimage e1.injective.injOn⟩
  refine ⟨?_, ?_, fun t b ↦ ?_⟩
  · rw [lastFibreLiminf_def, rowFibreLiminf_def]; simp_rw [heq_last]
    change Filter.liminf ((fun g : G ↦ folnerLowerDensity Φ (groupRowFibre A₂ g)) ∘ e1)
        Filter.cofinite = _
    rw [Filter.liminf_comp, hcof]
  · rw [firstFibreLiminf_def, rowFibreLiminf_def]; simp_rw [heq_first]
  · constructor
    · intro hc
      have hm01 : StrictMono (![0, 1] : Fin 2 → ℕ) := fun r₁ r₂ hr ↦ by
        fin_cases r₁ <;> fin_cases r₂ <;> simp at hr ⊢
      refine ⟨by simpa [A] using hc ![0, 1] hm01 0, fun k ↦ ?_, fun k l hkl ↦ ?_⟩
      · have hmk : StrictMono (![k, k + 1] : Fin 2 → ℕ) := fun r₁ r₂ hr ↦ by
          fin_cases r₁ <;> fin_cases r₂ <;> simp at hr ⊢
        simpa [A] using hc ![k, k + 1] hmk 1
      · have hmkl : StrictMono (![k, l] : Fin 2 → ℕ) := fun r₁ r₂ hr ↦ by
          fin_cases r₁ <;> fin_cases r₂ <;> simp [hkl] at hr ⊢
        simpa [A] using hc ![k, l] hmkl 2
    · rintro ⟨hp0, hp1, hp2⟩ idx hmono j
      fin_cases j
      · simpa [A] using hp0
      · simpa [A] using hp1 (idx 0)
      · simpa [A] using hp2 (idx 0) (idx 1) (hmono (by decide))

/-- The enumeration counterexample $E_d = \{x \in G^d : e^{-1}(x_1) < e^{-1}(x_d)\}$ for a
bijection $e : \mathbb{N} \simeq G$ and dimension $d \ge 2$. -/
@[expose]
def literalCornerCounterexample {G : Type*} (e : ℕ ≃ G) (d : ℕ) (hd : 2 ≤ d) : Set (Fin d → G) :=
  {x : Fin d → G | e.symm (x ⟨0, by omega⟩) < e.symm (x ⟨d - 1, by omega⟩)}
theorem literalCornerCounterexample_def {G : Type*} (e : ℕ ≃ G) (d : ℕ) (hd : 2 ≤ d) :
    literalCornerCounterexample e d hd =
      {x : Fin d → G | e.symm (x ⟨0, by omega⟩) < e.symm (x ⟨d - 1, by omega⟩)} := rfl
@[simp, grind =] lemma mem_literalCornerCounterexample_iff {G : Type*} {e : ℕ ≃ G} {d : ℕ}
    {hd : 2 ≤ d} {x : Fin d → G} :
    x ∈ literalCornerCounterexample e d hd ↔
      e.symm (x ⟨0, by omega⟩) < e.symm (x ⟨d - 1, by omega⟩) := Iff.rfl

private lemma compl_finite_gt_enum {G : Type*} (e : ℕ ≃ G) (n : ℕ) :
    ({h : G | n < e.symm h})ᶜ.Finite := by
  have heq : ({h : G | n < e.symm h})ᶜ = e.symm ⁻¹' Set.Iic n := by ext h; simp
  rw [heq]; exact (Set.finite_Iic n).preimage e.symm.injective.injOn

private lemma groupCornerPoint_one {G : Type*} [Mul G] {d : ℕ} (hd : 2 ≤ d) (t : Fin d → G)
    (b : ℕ → G) (i : Fin d → ℕ) :
    groupCornerPoint t b i ⟨1, by omega⟩ =
      Function.update t ⟨0, by omega⟩ (b (i ⟨0, by omega⟩) * t ⟨0, by omega⟩) := by
  funext r; by_cases hr : r = ⟨0, by omega⟩
  · subst hr; simp
  · have hnotlt : ¬ (r : ℕ) < 1 := fun hlt ↦ hr (Fin.ext (by dsimp; omega))
    simp [hr, hnotlt]

private lemma not_containsGroupCorner_of_finite {G : Type*} [Mul G] {d : ℕ} (hd : 2 ≤ d)
    {A : Set (Fin d → G)} (hA : ∀ t : Fin d → G,
      {g : G | Function.update t ⟨0, by omega⟩ (g * t ⟨0, by omega⟩) ∈ A}.Finite)
    (t : Fin d → G) (b : ℕ → G) (hb : Function.Injective b) : ¬ ContainsGroupCorner A t b := by
  intro hc
  have hall : ∀ m : ℕ,
      b m ∈ {g : G | Function.update t ⟨0, by omega⟩ (g * t ⟨0, by omega⟩) ∈ A} := fun m ↦ by
    have hmono : StrictMono (fun r : Fin d ↦ m + (r : ℕ)) := fun r₁ r₂ hr ↦ by
      simp only [Fin.lt_def] at hr; dsimp only; omega
    have h1 := hc (fun r : Fin d ↦ m + (r : ℕ)) hmono ⟨1, by omega⟩
    rw [groupCornerPoint_one hd] at h1; simpa using h1
  exact (Set.infinite_range_of_injective hb)
    ((hA t).subset (by rintro _ ⟨m, rfl⟩; exact hall m))

/-- Properties (i)–(iv) of $E_d = \mathrm{literalCornerCounterexample}\, e\, d\, hd$ for a
countably infinite group $G$ enumerated by $e : \mathbb{N} \simeq G$, $d \ge 2$, and any left
Følner sequence $\Phi$, together with fibre lower densities $1$ and avoidance of all corners along
injective $b : \mathbb{N} \to G$. -/
theorem thm_q523literal {G : Type*} [Group G] (e : ℕ ≃ G) {d : ℕ} (hd : 2 ≤ d)
    {Φ : ℕ → Finset G} (hΦ : IsLeftFolnerSeq Φ) :
    let E := literalCornerCounterexample e d hd
    (∀ y : Fin (d - 1) → G, (lastCoordFibre E y)ᶜ.Finite ∧
      HasFolnerDensity Φ (lastCoordFibre E y) 1) ∧
    (∀ x₁ : G, HasFolnerDensity (fun M ↦ tupleCube (d - 1) (Φ M)) (firstCoordFibre E x₁) 1) ∧
    HasFolnerDensity (fun M ↦ tupleCube d (Φ M)) E (1 / 2) ∧
    (∀ t : Fin d → G,
      {g : G | Function.update t ⟨0, by omega⟩ (g * t ⟨0, by omega⟩) ∈ E}.Finite) ∧
    lastFibreLiminf Φ E = 1 ∧ firstFibreLiminf Φ E = 1 ∧
    (∀ (t : Fin d → G) (b : ℕ → G), Function.Injective b →
      {i : ℕ | Function.update t ⟨0, by omega⟩ (b i * t ⟨0, by omega⟩) ∈ E}.Finite) ∧
    ∀ (t : Fin d → G) (b : ℕ → G), Function.Injective b → ¬ ContainsGroupCorner E t b := by
  classical
  intro E
  have hInfG : Infinite G := Infinite.of_injective e e.injective
  have hNonemptyFin : Nonempty (Fin (d - 1)) := ⟨⟨0, by omega⟩⟩
  have hcard := lem_folnergrow hΦ
  have hlast_eq : ∀ y : Fin (d - 1) → G,
      lastCoordFibre E y = {h : G | e.symm (y ⟨0, by omega⟩) < e.symm h} := fun y ↦ by
    ext h; have h0 : (0 : ℕ) < d - 1 := by omega
    simp [E, h0]
  have hfirst_eq : ∀ x₁ : G,
      firstCoordFibre E x₁ =
        {y : Fin (d - 1) → G | e.symm x₁ < e.symm (y ⟨(d - 1) - 1, by omega⟩)} := fun x₁ ↦ by
    ext y; have hl : d - 1 ≠ 0 := by omega
    simp [E, hl]
  have hi : ∀ y : Fin (d - 1) → G, (lastCoordFibre E y)ᶜ.Finite ∧
      HasFolnerDensity Φ (lastCoordFibre E y) 1 := fun y ↦ by
    rw [hlast_eq y]
    exact ⟨compl_finite_gt_enum e _,
      hasFolnerDensity_one_of_compl_finite hΦ (compl_finite_gt_enum e _)⟩
  have hii : ∀ x₁ : G,
      HasFolnerDensity (fun M ↦ tupleCube (d - 1) (Φ M)) (firstCoordFibre E x₁) 1 := fun x₁ ↦ by
    rw [hfirst_eq x₁, hasFolnerDensity_iff]
    exact (hasFolnerDensity_one_of_compl_finite hΦ
      (compl_finite_gt_enum e (e.symm x₁))).congr fun M ↦
        (folnerRelDensity_tupleCube_last (hΦ.1 M) {h : G | e.symm x₁ < e.symm h} (by omega)).symm
  have hiii : HasFolnerDensity (fun M ↦ tupleCube d (Φ M)) E (1 / 2) := by
    rw [hasFolnerDensity_iff]
    have hlim : Tendsto (fun M : ℕ ↦ ((1 : ℝ) - (((Φ M).card : ℝ))⁻¹) / 2)
        atTop (𝓝 (1 / 2)) := by
      have hinv := tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hcard)
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).div_const (2 : ℝ)
    refine hlim.congr fun M ↦ ?_
    rw [AddCommGroup.folnerRelDensity_eq_card_filter_div]
    have hp : (0 : ℝ) < ((Φ M).card : ℝ) := by exact_mod_cast (hΦ.1 M).card_pos
    have h1 := card_filter_tupleCube_zero_last (Φ M) (fun a b : G ↦ e.symm a < e.symm b) hd
    have h2 : (tupleCube d (Φ M)).card = (Φ M).card ^ (d - 2) * (Φ M).card ^ 2 := by
      rw [card_tupleCube, ← pow_add, show d - 2 + 2 = d by omega]
    have h3 := two_mul_card_lt_add_card e (Φ M)
    simp only [E, mem_literalCornerCounterexample_iff]; rw [h1, h2]
    set L := ((Φ M ×ˢ Φ M).filter (fun q : G × G ↦ e.symm q.1 < e.symm q.2)).card
    set n := (Φ M).card
    have h3' : (2 : ℝ) * (L : ℝ) + (n : ℝ) = (n : ℝ) ^ 2 := by exact_mod_cast h3
    push_cast
    have hk : (0 : ℝ) < (n : ℝ) ^ (d - 2) := pow_pos hp (d - 2)
    rw [mul_comm ((n : ℝ) ^ (d - 2)) _, mul_div_mul_right _ _ hk.ne',
      eq_div_iff (by positivity)]
    have h4 : (1 - (n : ℝ)⁻¹) / 2 * (n : ℝ) ^ 2 = ((n : ℝ) ^ 2 - (n : ℝ)) / 2 := by field_simp
    rw [h4]; linarith
  have hiv : ∀ t : Fin d → G,
      {g : G | Function.update t ⟨0, by omega⟩ (g * t ⟨0, by omega⟩) ∈ E}.Finite := fun t ↦ by
    have hne : (⟨d - 1, by omega⟩ : Fin d) ≠ ⟨0, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    have hset : {g : G | Function.update t ⟨0, by omega⟩ (g * t ⟨0, by omega⟩) ∈ E} =
        (fun g : G ↦ g * t ⟨0, by omega⟩) ⁻¹'
          (e.symm ⁻¹' Set.Iio (e.symm (t ⟨d - 1, by omega⟩))) := by ext g; simp [E, hne]
    rw [hset]
    exact ((Set.finite_Iio _).preimage e.symm.injective.injOn).preimage
      (mul_left_injective (t ⟨0, by omega⟩)).injOn
  have hlimI : lastFibreLiminf Φ E = 1 := by
    rw [lastFibreLiminf_def, show (fun y : Fin (d - 1) → G ↦
      folnerLowerDensity Φ (lastCoordFibre E y)) = fun _ ↦ (1 : ℝ) from
      funext fun y ↦ (hi y).2.upper_and_lower_eq.2, liminf_const]
  have hlimII : firstFibreLiminf Φ E = 1 := by
    rw [firstFibreLiminf_def, show (fun x₁ : G ↦
      folnerLowerDensity (fun M ↦ tupleCube (d - 1) (Φ M)) (firstCoordFibre E x₁)) =
      fun _ ↦ (1 : ℝ) from funext fun x₁ ↦ (hii x₁).upper_and_lower_eq.2, liminf_const]
  refine ⟨hi, hii, hiii, hiv, hlimI, hlimII, fun t b hb ↦ ?_,
    not_containsGroupCorner_of_finite hd hiv⟩
  change (b ⁻¹' {g : G | Function.update t ⟨0, by omega⟩ (g * t ⟨0, by omega⟩) ∈ E}).Finite
  exact (hiv t).preimage hb.injOn

/-- **Negative Answer to Question §5.4(b)** (in both formulations, for all $d \ge 2$). -/
theorem question_5_4b_negative {G : Type*} [Group G] [Infinite G] {Φ : ℕ → Finset G}
    (hΦ : IsLeftFolnerSeq Φ) {d : ℕ} (hd : 2 ≤ d) :
    ∃ A : Set (Fin d → G), SatisfiesLastFibrePosLiminf Φ A ∧ SatisfiesFirstFibrePosLiminf Φ A ∧
      lastFibreLiminf Φ A = 1 ∧ firstFibreLiminf Φ A = 1 ∧
      ∀ (t : Fin d → G) (b : ℕ → G), Function.Injective b → ¬ ContainsGroupCorner A t b := by
  have : Countable G := countable_of_isLeftFolnerSeq hΦ
  obtain ⟨_⟩ := nonempty_denumerable G
  let e : ℕ ≃ G := (Denumerable.eqv G).symm
  obtain ⟨-, -, -, -, hI, hII, -, hno⟩ := thm_q523literal e hd hΦ
  exact ⟨literalCornerCounterexample e d hd, by rw [satisfiesLastFibrePosLiminf_iff, hI]; norm_num,
    by rw [satisfiesFirstFibrePosLiminf_iff, hII]; norm_num, hI, hII, hno⟩

/-- **Negative Answer to Question 5.23**: positive cofinite lower row-fibre density fails to force
$2$-dimensional corners along injective $b : \mathbb{N} \to G$. -/
theorem question_5_23_negative {G : Type*} [Group G] [Infinite G] {Φ : ℕ → Finset G}
    (hΦ : IsLeftFolnerSeq Φ) :
    ∃ A₂ : Set (G × G), SatisfiesRowFibrePosLiminf Φ A₂ ∧ rowFibreLiminf Φ A₂ = 1 ∧
      ∀ (p : G × G) (b : ℕ → G), Function.Injective b → ¬ ContainsGroupCorner2D A₂ p b := by
  have : Countable G := countable_of_isLeftFolnerSeq hΦ
  obtain ⟨_⟩ := nonempty_denumerable G
  let e : ℕ ≃ G := (Denumerable.eqv G).symm
  let A₂ : Set (G × G) := {p : G × G | e.symm p.1 < e.symm p.2}
  have hEq : literalCornerCounterexample e 2 (by norm_num) =
      {x : Fin 2 → G | (x 0, x 1) ∈ A₂} := rfl
  obtain ⟨-, -, -, -, hI, -, -, hno⟩ := thm_q523literal e (d := 2) (by norm_num) hΦ
  obtain ⟨hlast2, -, hcorner2⟩ := twoDim_fibre_and_corner_equiv Φ A₂
  rw [hEq, hlast2] at hI
  refine ⟨A₂, by rw [satisfiesRowFibrePosLiminf_iff, hI]; norm_num, hI, fun p b hb hc ↦ ?_⟩
  have hc' : ContainsGroupCorner {x : Fin 2 → G | (x 0, x 1) ∈ A₂} ![p.1, p.2] b :=
    (hcorner2 ![p.1, p.2] b).mpr (by simpa using hc)
  exact hno ![p.1, p.2] b hb (by rwa [hEq])

/-- Explicit formulation on countably infinite discrete amenable groups (`TauCeti.Amenable G`). -/
theorem question_5_4b_negative_amenable (G : Type*) [Group G] [Countable G] [Infinite G]
    [TopologicalSpace G] [DiscreteTopology G] [TauCeti.Amenable G] :
    (∃ Φ : ℕ → Finset G, IsLeftFolnerSeq Φ) ∧ ∀ (Φ : ℕ → Finset G), IsLeftFolnerSeq Φ →
      (∃ A₂ : Set (G × G), SatisfiesRowFibrePosLiminf Φ A₂ ∧
        ∀ (p : G × G) (b : ℕ → G), Function.Injective b → ¬ ContainsGroupCorner2D A₂ p b) ∧
      ∀ (d : ℕ), 2 ≤ d → ∃ A : Set (Fin d → G),
        SatisfiesLastFibrePosLiminf Φ A ∧ SatisfiesFirstFibrePosLiminf Φ A ∧
        ∀ (t : Fin d → G) (b : ℕ → G), Function.Injective b → ¬ ContainsGroupCorner A t b := by
  refine ⟨exists_isLeftFolnerSeq_of_amenable G, fun Φ hΦ ↦ ⟨?_, fun d hd ↦ ?_⟩⟩
  · obtain ⟨A₂, hpos, -, hno⟩ := question_5_23_negative hΦ; exact ⟨A₂, hpos, hno⟩
  · obtain ⟨A, hI, hII, -, -, hno⟩ := question_5_4b_negative hΦ hd; exact ⟨A, hI, hII, hno⟩

/-! ### Subsection 5.3: Repaired Question (a) on `\mathbb{N}`, `\mathbb{Z}^2`, and `\mathbb{Z}^d` -/

private lemma exists_strictMono_subseq_of_injOn {I : Set ℕ} (hI : I.Infinite) {f : ℕ → ℕ}
    (hf : Set.InjOn f I) (M₀ : ℕ) :
    ∃ idx : ℕ → ℕ, (∀ k : ℕ, idx k ∈ I) ∧ StrictMono idx ∧ StrictMono (f ∘ idx) ∧
      ∀ k : ℕ, M₀ < f (idx k) := by
  classical
  have hstep : ∀ (i_bound f_bound : ℕ), ∃ i ∈ I, i_bound < i ∧ f_bound < f i := fun ib fb ↦ by
    have hfin₁ : (I ∩ Set.Iic ib).Finite := (Set.finite_Iic ib).subset Set.inter_subset_right
    have hfin₂ : (I ∩ f ⁻¹' Set.Iic fb).Finite := Set.Finite.of_finite_image
      ((Set.finite_Iic fb).subset (by rintro _ ⟨x, ⟨_, hx⟩, rfl⟩; exact hx))
      (hf.mono Set.inter_subset_left)
    obtain ⟨i, hiI, hnot⟩ := (hI.sdiff (hfin₁.union hfin₂)).nonempty
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Iic, Set.mem_preimage, not_or, not_and,
      not_le] at hnot
    exact ⟨i, hiI, hnot.1 hiI, hnot.2 hiI⟩
  obtain ⟨i₀, hi₀I, -, hi₀M⟩ := hstep 0 M₀
  choose nxt hnxtI hnxt_idx hnxt_f using fun p : ℕ × ℕ ↦ hstep p.1 p.2
  let idx : ℕ → ℕ := fun k ↦ Nat.rec i₀ (fun _ cur ↦ nxt (cur, f cur)) k
  have hmem : ∀ k : ℕ, idx k ∈ I := fun k ↦ by
    induction k with | zero => exact hi₀I | succ k _ => exact hnxtI (idx k, f (idx k))
  have hmono_idx : StrictMono idx :=
    strictMono_nat_of_lt_succ fun k ↦ hnxt_idx (idx k, f (idx k))
  have hmono_f : StrictMono (f ∘ idx) :=
    strictMono_nat_of_lt_succ fun k ↦ hnxt_f (idx k, f (idx k))
  exact ⟨idx, hmem, hmono_idx, hmono_f,
    fun k ↦ lt_of_lt_of_le hi₀M (hmono_f.monotone (Nat.zero_le k))⟩

/-- Negative answer to repaired Question (a) in the semigroup $\mathbb{N}$ via
`exampleBlocksSet`. -/
theorem repairA_posNat_negative :
    exampleBlocksSet ⊆ posNatSet ×ˢ posNatSet ∧ IsPosNatFolnerSeq (fun M ↦ Finset.Icc 1 M) ∧
      (∀ n ∈ posNatSet, HasFolnerDensity (fun M ↦ Finset.Icc 1 M)
        (rowFibre exampleBlocksSet n) (1 / 4)) ∧
      ¬ ∃ (t s : ℕ) (b : ℕ → ℕ), Function.Injective b ∧
        ∀ i j : ℕ, i < j → (b i + t, b j + s) ∈ exampleBlocksSet := by
  obtain ⟨hsub, hfol, hfib, -, havoid⟩ := thm_q510_blocks
  refine ⟨hsub, hfol, hfib, fun ⟨t, s, b, hb, hpair⟩ ↦ ?_⟩
  obtain ⟨idx, -, hmono_idx, hmono_b, -⟩ :=
    exists_strictMono_subseq_of_injOn Set.infinite_univ hb.injOn 0
  refine havoid ⟨Set.range (b ∘ idx), ((t : ℤ), (s : ℤ)),
    Set.infinite_range_of_injective hmono_b.injective,
    containsOrderedPairTranslate_natCast_iff.mpr ?_⟩
  rintro _ ⟨k, rfl⟩ _ ⟨l, rfl⟩ hlt
  exact hpair (idx k) (idx l) (hmono_idx (hmono_b.lt_iff_lt.mp hlt))

/-- Clamped positive absolute value $|x|_+ = \max(|x|, 1)$ for $x \in \mathbb{Z}$. -/
@[expose]
def posAbsInt (x : ℤ) : ℕ := max x.natAbs 1
theorem posAbsInt_def (x : ℤ) : posAbsInt x = max x.natAbs 1 := rfl
@[simp] theorem one_le_posAbsInt (x : ℤ) : 1 ≤ posAbsInt x := le_max_right x.natAbs 1
theorem posAbsInt_mem_posNatSet (x : ℤ) : posAbsInt x ∈ posNatSet := one_le_posAbsInt x

/-- Transferred square-block set $\tilde{A} = \{(g, h) \in \mathbb{Z}^2 : h \ne 0,\; (|g|_+, |h|)
\in A'\}$ in $\mathbb{Z} \times \mathbb{Z}$. -/
@[expose]
def intTransferSet : Set (ℤ × ℤ) :=
  {p : ℤ × ℤ | p.2 ≠ 0 ∧ (posAbsInt p.1, p.2.natAbs) ∈ exampleBlocksSet}
theorem intTransferSet_def :
    intTransferSet = {p : ℤ × ℤ | p.2 ≠ 0 ∧ (posAbsInt p.1, p.2.natAbs) ∈ exampleBlocksSet} := rfl
@[simp, grind =] lemma mem_intTransferSet_iff {p : ℤ × ℤ} :
    p ∈ intTransferSet ↔ p.2 ≠ 0 ∧ (posAbsInt p.1, p.2.natAbs) ∈ exampleBlocksSet := Iff.rfl

private lemma groupRowFibre_intTransferSet_eq {g : ℤ} {c : ℕ} (hg : posAbsInt g ∈ sqBlocksRow c)
    (hc : c = 0 ∨ c = 1) :
    groupRowFibre intTransferSet g = {h : ℤ | h ≠ 0 ∧ h.natAbs ∈ sqBlocksCol c} := by
  ext h; simp only [mem_groupRowFibre_iff, mem_intTransferSet_iff, Set.mem_ofPred_eq]
  refine and_congr_right fun _ ↦ ?_
  rw [← mem_rowFibre_iff, exampleBlocksSet_def]
  rcases hc with rfl | rfl
  · rw [fibre_eq_left sqBlocksRow_partition.1 hg]
  · rw [fibre_eq_right sqBlocksRow_partition.1 hg]

/-- Transfer from $\mathbb{N}_{>0}^2$ to $\mathbb{Z}^2$: row-fibre block classification, exact
intersection counts on $[1, M]$, row-fibre density $1 / 4$, and avoidance of shifted pairs along
injective $b : \mathbb{N} \to \mathbb{Z}$. -/
theorem lem_Ztransfer :
    (∀ g : ℤ, ∃ c : ℕ, (c = 0 ∨ c = 1) ∧ posAbsInt g ∈ sqBlocksRow c) ∧
    (∀ (g : ℤ) (c : ℕ), (c = 0 ∨ c = 1) → posAbsInt g ∈ sqBlocksRow c →
      ∀ M : ℕ, (groupRowFibre intTransferSet g ∩ Set.Icc (1 : ℤ) (M : ℤ)).ncard =
        (sqBlocksCol c ∩ Set.Icc 1 M).ncard) ∧
    (∀ g : ℤ, HasFolnerDensity (fun M : ℕ ↦ Finset.Icc (1 : ℤ) (M : ℤ))
      (groupRowFibre intTransferSet g) (1 / 4)) ∧
    ¬ ∃ (p : ℤ × ℤ) (b : ℕ → ℤ), Function.Injective b ∧
      ∀ i j : ℕ, i < j → (b i + p.1, b j + p.2) ∈ intTransferSet := by
  have hclass : ∀ g : ℤ, ∃ c : ℕ, (c = 0 ∨ c = 1) ∧ posAbsInt g ∈ sqBlocksRow c := fun g ↦ by
    have hmem : posAbsInt g ∈ sqBlocksRow 0 ∪ sqBlocksRow 1 := by
      rw [sqBlocksRow_partition.2]; exact posAbsInt_mem_posNatSet g
    rcases hmem with h0 | h1; · exact ⟨0, Or.inl rfl, h0⟩
    exact ⟨1, Or.inr rfl, h1⟩
  have hncard : ∀ (g : ℤ) (c : ℕ), (c = 0 ∨ c = 1) → posAbsInt g ∈ sqBlocksRow c →
      ∀ M : ℕ, (groupRowFibre intTransferSet g ∩ Set.Icc (1 : ℤ) (M : ℤ)).ncard =
        (sqBlocksCol c ∩ Set.Icc 1 M).ncard := fun g c hc hg M ↦ by
    have himg : groupRowFibre intTransferSet g ∩ Set.Icc (1 : ℤ) (M : ℤ) =
        ((↑) : ℕ → ℤ) '' (sqBlocksCol c ∩ Set.Icc 1 M) := by
      rw [groupRowFibre_intTransferSet_eq hg hc]
      ext h; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_image]
      exact ⟨fun ⟨⟨_, hcol⟩, _, _⟩ ↦ ⟨h.natAbs, ⟨hcol, by omega, by omega⟩, by omega⟩,
        by rintro ⟨m, ⟨hmcol, hm1, hmM⟩, rfl⟩
           exact ⟨⟨by omega, by simpa using hmcol⟩, by exact_mod_cast hm1, by exact_mod_cast hmM⟩⟩
    rw [himg, Set.ncard_image_of_injective _ Nat.cast_injective]
  have hdens : ∀ g : ℤ, HasFolnerDensity (fun M : ℕ ↦ Finset.Icc (1 : ℤ) (M : ℤ))
      (groupRowFibre intTransferSet g) (1 / 4) := fun g ↦ by
    obtain ⟨c, hc, hg⟩ := hclass g
    have hc_le : c ≤ 1 := by rcases hc with rfl | rfl <;> omega
    rw [hasFolnerDensity_iff]
    refine (hasFolnerDensity_sqBlocksCol hc_le).congr fun M ↦ ?_
    rw [AddCommGroup.folnerRelDensity_def, AddCommGroup.folnerRelDensity_def, Finset.coe_Icc,
      Finset.coe_Icc, hncard g c hc hg M, Nat.card_Icc, Int.card_Icc,
      show ((M : ℤ) + 1 - 1).toNat = M + 1 - 1 by omega]
  refine ⟨hclass, hncard, hdens, fun ⟨⟨t, s⟩, b, hb, hpair⟩ ↦ ?_⟩
  have hex_eps : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ {i : ℕ | 0 < ε * b i}.Infinite := by
    let I0 : Set ℕ := {i | b i = 0}; let Ip : Set ℕ := {i | 0 < (1 : ℤ) * b i}
    let Im : Set ℕ := {i | 0 < (-1 : ℤ) * b i}
    have hI0_fin : I0.Finite := (Set.finite_singleton (0 : ℤ)).preimage hb.injOn
    have hcov : (Set.univ : Set ℕ) ⊆ I0 ∪ (Ip ∪ Im) := fun i _ ↦ by
      simp only [I0, Ip, Im, Set.mem_union, Set.mem_ofPred_eq]; omega
    have hinf_pm : (Ip ∪ Im).Infinite := ((Set.infinite_univ.mono hcov).sdiff hI0_fin).mono
      (by rintro x hx; exact hx.1.resolve_left hx.2)
    rcases Set.infinite_union.mp hinf_pm with hIp | hIm
    · exact ⟨1, Or.inl rfl, hIp⟩
    · exact ⟨-1, Or.inr rfl, hIm⟩
  obtain ⟨ε, hε, hI_inf⟩ := hex_eps
  have hε_sq : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hε_abs : ∀ z : ℤ, (ε * z).natAbs = z.natAbs := fun z ↦ by rcases hε with rfl | rfl <;> simp
  let f : ℕ → ℕ := fun i ↦ (ε * b i).toNat
  have hf_inj : Set.InjOn f {i : ℕ | 0 < ε * b i} := fun i hi j hj heq ↦ by
    simp only [Set.mem_ofPred_eq] at hi hj
    have heqZ : ε * b i = ε * b j := by dsimp [f] at heq; omega
    exact hb (by linear_combination ε * heqZ - b i * hε_sq + b j * hε_sq)
  obtain ⟨idx, hidxI, hmono_idx, hmono_β, hgt⟩ :=
    exists_strictMono_subseq_of_injOn hI_inf hf_inj (t.natAbs + s.natAbs + 1)
  let β : ℕ → ℕ := f ∘ idx
  have hβ_eq : ∀ k : ℕ, b (idx k) = ε * (β k : ℤ) := fun k ↦ by
    have hkpos : 0 < ε * b (idx k) := hidxI k
    have hcast : (β k : ℤ) = ε * b (idx k) := by dsimp [β, f]; omega
    linear_combination -ε * hcast - b (idx k) * hε_sq
  refine thm_q510_blocks.2.2.2.2 ⟨Set.range β, (ε * t, ε * s),
    Set.infinite_range_of_injective hmono_β.injective, containsOrderedPairTranslate_iff.mpr ?_⟩
  rintro _ ⟨k, rfl⟩ _ ⟨l, rfl⟩ hlt
  have hmem := (hpair (idx k) (idx l) (hmono_idx (hmono_β.lt_iff_lt.mp hlt))).2
  have hgt_k : t.natAbs + s.natAbs + 1 < β k := hgt k
  have hgt_l : t.natAbs + s.natAbs + 1 < β l := hgt l
  have ht_le : -(t.natAbs : ℤ) ≤ ε * t := by
    have := neg_abs_le (ε * t); have habs : |ε * t| = (t.natAbs : ℤ) := by
      rw [← Int.natCast_natAbs, hε_abs]
    linarith
  have hs_le : -(s.natAbs : ℤ) ≤ ε * s := by
    have := neg_abs_le (ε * s); have habs : |ε * s| = (s.natAbs : ℤ) := by
      rw [← Int.natCast_natAbs, hε_abs]
    linarith
  have hk_pos : 1 ≤ (β k : ℤ) + ε * t := by omega
  have hl_pos : 1 ≤ (β l : ℤ) + ε * s := by omega
  have h1_eq : (posAbsInt (b (idx k) + t) : ℤ) = (β k : ℤ) + ε * t := by
    have hfactor : b (idx k) + t = ε * ((β k : ℤ) + ε * t) := by
      rw [hβ_eq k]; linear_combination -t * hε_sq
    rw [posAbsInt_def, hfactor, hε_abs, max_eq_left (by omega)]; omega
  have h2_eq : ((b (idx l) + s).natAbs : ℤ) = (β l : ℤ) + ε * s := by
    have hfactor : b (idx l) + s = ε * ((β l : ℤ) + ε * s) := by
      rw [hβ_eq l]; linear_combination -s * hε_sq
    rw [hfactor, hε_abs]; omega
  exact ⟨(posAbsInt (b (idx k) + t), (b (idx l) + s).natAbs), hmem, h1_eq, h2_eq⟩

/-- The $d$-dimensional integer transfer set
$\tilde{A}^{(d)} = \{x \in \mathbb{Z}^d : (x_1, x_d) \in \tilde{A}\}$ for $d \ge 2$. -/
@[expose]
def intTransferSetDim (d : ℕ) (hd : 2 ≤ d) : Set (Fin d → ℤ) :=
  {x : Fin d → ℤ | (x ⟨0, by omega⟩, x ⟨d - 1, by omega⟩) ∈ intTransferSet}
theorem intTransferSetDim_def (d : ℕ) (hd : 2 ≤ d) :
    intTransferSetDim d hd =
      {x : Fin d → ℤ | (x ⟨0, by omega⟩, x ⟨d - 1, by omega⟩) ∈ intTransferSet} := rfl
@[simp, grind =] lemma mem_intTransferSetDim_iff {d : ℕ} {hd : 2 ≤ d} {x : Fin d → ℤ} :
    x ∈ intTransferSetDim d hd ↔ (x ⟨0, by omega⟩, x ⟨d - 1, by omega⟩) ∈ intTransferSet := Iff.rfl

/-- Containment of the additive top-corner points $(b(i_1) + t_1, \dots, b(i_d) + t_d)$ in
$A \subseteq G^d$ for all strictly increasing index tuples $i_1 < \dots < i_d$. -/
@[expose]
def ContainsAddTopCorner {G : Type*} [Add G] {d : ℕ} (A : Set (Fin d → G)) (t : Fin d → G)
    (b : ℕ → G) : Prop :=
  ∀ i : Fin d → ℕ, StrictMono i → (fun r : Fin d ↦ b (i r) + t r) ∈ A
theorem containsAddTopCorner_def {G : Type*} [Add G] {d : ℕ} (A : Set (Fin d → G)) (t : Fin d → G)
    (b : ℕ → G) : ContainsAddTopCorner A t b =
      (∀ i : Fin d → ℕ, StrictMono i → (fun r : Fin d ↦ b (i r) + t r) ∈ A) := rfl
@[simp, grind =] lemma containsAddTopCorner_iff {G : Type*} [Add G] {d : ℕ} {A : Set (Fin d → G)}
    {t : Fin d → G} {b : ℕ → G} : ContainsAddTopCorner A t b ↔
      ∀ i : Fin d → ℕ, StrictMono i → (fun r : Fin d ↦ b (i r) + t r) ∈ A := Iff.rfl

/-- The nonempty integer intervals $\Phi_M = [1, M + 1]$ ($M \in \mathbb{N}$) form an additive
Følner sequence in $\mathbb{Z}$ (`AddCommGroup.IsFolnerSeq`). -/
theorem isFolnerSeq_intIntervalFolner :
    AddCommGroup.IsFolnerSeq (fun M : ℕ ↦ Finset.Icc (1 : ℤ) ((M + 1 : ℕ) : ℤ)) := by
  rw [AddCommGroup.isFolnerSeq_iff_card_inter_image]
  refine ⟨fun M ↦ ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩, fun g ↦ ?_⟩
  have hlim : Tendsto (fun M : ℕ ↦ (1 : ℝ) - (g.natAbs : ℝ) / ((M : ℝ) + 1)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun M : ℕ ↦ (g.natAbs : ℝ) * (1 / ((M : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (g.natAbs : ℝ))).mul
        tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop g.natAbs] with M hM
  set L : ℤ := ((M + 1 : ℕ) : ℤ)
  have hcard_base : (Finset.Icc (1 : ℤ) L).card = M + 1 := by rw [Int.card_Icc]; omega
  have hcard_inter :
      (Finset.Icc (1 : ℤ) L ∩ (Finset.Icc (1 : ℤ) L).image (g + ·)).card = M + 1 - g.natAbs := by
    have himg : Finset.Icc (1 : ℤ) L ∩ (Finset.Icc (1 : ℤ) L).image (g + ·) =
        Finset.Icc (max 1 (1 + g)) (min L (L + g)) := by
      ext x; simp only [Finset.mem_inter, Finset.mem_Icc, Finset.mem_image, le_min_iff, max_le_iff]
      exact ⟨by rintro ⟨⟨hx1, hxL⟩, y, ⟨hy1, hyL⟩, rfl⟩; exact ⟨⟨hx1, by omega⟩, ⟨hxL, by omega⟩⟩,
        by rintro ⟨⟨hx1, hxg⟩, ⟨hxL, hxLg⟩⟩; exact ⟨⟨hx1, hxL⟩, x - g, ⟨by omega, by omega⟩,
          by omega⟩⟩
    rw [himg, Int.card_Icc]
    rcases le_or_gt 0 g with hg0 | hg0
    · rw [max_eq_right (by omega), min_eq_left (by omega)]; omega
    · rw [max_eq_left (by omega), min_eq_right (by omega)]; omega
  rw [hcard_inter, hcard_base, Nat.cast_sub (by omega)]
  have hp : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  push_cast; field_simp

/-- **Properties of $\tilde{A}^{(d)}$ on $\mathbb{Z}^d$ and Negative Answer to Repaired Question
(a)**: fibre densities $1 / 4$ along $\Phi_M = [1, M]$ and avoidance of all shifted top corners
along injective $b : \mathbb{N} \to \mathbb{Z}$. -/
theorem thm_repairA (d : ℕ) (hd : 2 ≤ d) :
    let Φ : ℕ → Finset ℤ := fun M ↦ Finset.Icc (1 : ℤ) (M : ℤ)
    let A := intTransferSetDim d hd
    (∀ y : Fin (d - 1) → ℤ, HasFolnerDensity Φ (lastCoordFibre A y) (1 / 4)) ∧
    (∀ x₁ : ℤ, HasFolnerDensity (fun M ↦ tupleCube (d - 1) (Φ M)) (firstCoordFibre A x₁) (1 / 4)) ∧
    lastFibreLiminf Φ A = 1 / 4 ∧ firstFibreLiminf Φ A = 1 / 4 ∧
    SatisfiesLastFibrePosLiminf Φ A ∧ SatisfiesFirstFibrePosLiminf Φ A ∧
    rowFibreLiminf Φ intTransferSet = 1 / 4 ∧ SatisfiesRowFibrePosLiminf Φ intTransferSet ∧
    ¬ ∃ (t : Fin d → ℤ) (b : ℕ → ℤ), Function.Injective b ∧
      ∀ i : Fin d → ℕ, StrictMono i → (fun r : Fin d ↦ b (i r) + t r) ∈ A := by
  intro Φ A
  have hNonemptyFin : Nonempty (Fin (d - 1)) := ⟨⟨0, by omega⟩⟩
  obtain ⟨-, -, hZdens, hZavoid⟩ := lem_Ztransfer
  have hlast_eq : ∀ y : Fin (d - 1) → ℤ,
      lastCoordFibre A y = groupRowFibre intTransferSet (y ⟨0, by omega⟩) := fun y ↦ by
    ext h; have h0 : (0 : ℕ) < d - 1 := by omega
    simp [A, h0]
  have hfirst_eq : ∀ x₁ : ℤ,
      firstCoordFibre A x₁ =
        {y : Fin (d - 1) → ℤ | y ⟨(d - 1) - 1, by omega⟩ ∈ groupRowFibre intTransferSet x₁} :=
    fun x₁ ↦ by
      ext y; have hl : d - 1 ≠ 0 := by omega
      simp [A, hl]
  have hi_last : ∀ y : Fin (d - 1) → ℤ, HasFolnerDensity Φ (lastCoordFibre A y) (1 / 4) :=
    fun y ↦ by rw [hlast_eq y]; exact hZdens (y ⟨0, by omega⟩)
  have hi_first : ∀ x₁ : ℤ,
      HasFolnerDensity (fun M ↦ tupleCube (d - 1) (Φ M)) (firstCoordFibre A x₁) (1 / 4) :=
    fun x₁ ↦ by
      rw [hfirst_eq x₁, hasFolnerDensity_iff]; refine (hZdens x₁).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with M hM
      have hne : (Φ M).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by exact_mod_cast hM⟩⟩
      exact (folnerRelDensity_tupleCube_last hne
        (groupRowFibre intTransferSet x₁) (by omega)).symm
  have hlimI : lastFibreLiminf Φ A = 1 / 4 := by
    rw [lastFibreLiminf_def, show (fun y : Fin (d - 1) → ℤ ↦
      folnerLowerDensity Φ (lastCoordFibre A y)) = fun _ ↦ (1 / 4 : ℝ) from
      funext fun y ↦ (hi_last y).upper_and_lower_eq.2, liminf_const]
  have hlimII : firstFibreLiminf Φ A = 1 / 4 := by
    rw [firstFibreLiminf_def, show (fun x₁ : ℤ ↦
      folnerLowerDensity (fun M ↦ tupleCube (d - 1) (Φ M)) (firstCoordFibre A x₁)) =
      fun _ ↦ (1 / 4 : ℝ) from funext fun x₁ ↦ (hi_first x₁).upper_and_lower_eq.2, liminf_const]
  have hlim23 : rowFibreLiminf Φ intTransferSet = 1 / 4 := by
    rw [rowFibreLiminf_def, show (fun g : ℤ ↦
      folnerLowerDensity Φ (groupRowFibre intTransferSet g)) = fun _ ↦ (1 / 4 : ℝ) from
      funext fun g ↦ (hZdens g).upper_and_lower_eq.2, liminf_const]
  refine ⟨hi_last, hi_first, hlimI, hlimII,
    by rw [satisfiesLastFibrePosLiminf_iff, hlimI]; norm_num,
    by rw [satisfiesFirstFibrePosLiminf_iff, hlimII]; norm_num,
    hlim23, by rw [satisfiesRowFibrePosLiminf_iff, hlim23]; norm_num, fun ⟨t, b, hb, htop⟩ ↦ ?_⟩
  let b' : ℕ → ℤ := fun k ↦ b ((d - 1) * k)
  have hb' : Function.Injective b' := hb.comp (mul_right_injective₀ (by omega : d - 1 ≠ 0))
  refine hZavoid ⟨(t ⟨0, by omega⟩, t ⟨d - 1, by omega⟩), b', hb', fun k l hkl ↦ ?_⟩
  let idx : Fin d → ℕ := fun r ↦ if (r : ℕ) = d - 1 then (d - 1) * l else (d - 1) * k + (r : ℕ)
  have hmono : StrictMono idx := fun r₁ r₂ hr ↦ by
    simp only [Fin.lt_def] at hr; dsimp only [idx]
    have hmul : (d - 1) * (k + 1) ≤ (d - 1) * l := Nat.mul_le_mul_left (d - 1) (by omega)
    have hmul' : (d - 1) * k + (d - 1) ≤ (d - 1) * l := by linarith
    split_ifs with h1 h2 h2 <;> omega
  have hmem := htop idx hmono; rw [mem_intTransferSetDim_iff] at hmem
  have hidx0 : idx ⟨0, by omega⟩ = (d - 1) * k := by simp [idx, show (0 : ℕ) ≠ d - 1 by omega]
  have hidxl : idx ⟨d - 1, by omega⟩ = (d - 1) * l := by simp [idx]
  rwa [hidx0, hidxl] at hmem

private lemma hasFolnerDensity_add_one {α : Type*} {Ψ : ℕ → Finset α} {S : Set α} {δ : ℝ}
    (h : HasFolnerDensity Ψ S δ) : HasFolnerDensity (fun M : ℕ ↦ Ψ (M + 1)) S δ :=
  (Filter.tendsto_add_atTop_iff_nat 1).mpr h

/-- Existential summary of the negative answer to repaired Question (a) on $\mathbb{Z}^2$ and
$\mathbb{Z}^d$ ($d \ge 2$) along $\Phi_M = [1, M + 1]$ (`AddCommGroup.IsFolnerSeq Φ`). -/
theorem repairA_int_negative (d : ℕ) (hd : 2 ≤ d) :
    ∃ Φ : ℕ → Finset ℤ, AddCommGroup.IsFolnerSeq Φ ∧
      (∃ A₂ : Set (ℤ × ℤ), SatisfiesRowFibrePosLiminf Φ A₂ ∧
        ∀ (p : ℤ × ℤ) (b : ℕ → ℤ), Function.Injective b →
          ¬ ∀ i j : ℕ, i < j → (b i + p.1, b j + p.2) ∈ A₂) ∧
      ∃ A : Set (Fin d → ℤ), SatisfiesLastFibrePosLiminf Φ A ∧ SatisfiesFirstFibrePosLiminf Φ A ∧
        ∀ (t : Fin d → ℤ) (b : ℕ → ℤ), Function.Injective b → ¬ ContainsAddTopCorner A t b := by
  let Φ : ℕ → Finset ℤ := fun M ↦ Finset.Icc (1 : ℤ) ((M + 1 : ℕ) : ℤ)
  have hNonemptyFin : Nonempty (Fin (d - 1)) := ⟨⟨0, by omega⟩⟩
  obtain ⟨hi_last, hi_first, -, -, -, -, -, -, hno_d⟩ := thm_repairA d hd
  obtain ⟨-, -, hZdens, hZavoid⟩ := lem_Ztransfer
  have hpos2 : SatisfiesRowFibrePosLiminf Φ intTransferSet := by
    rw [satisfiesRowFibrePosLiminf_iff, rowFibreLiminf_def]
    have hfn : (fun g : ℤ ↦ folnerLowerDensity Φ (groupRowFibre intTransferSet g)) =
        fun _ ↦ (1 / 4 : ℝ) := funext fun g ↦
      (hasFolnerDensity_add_one (hZdens g)).upper_and_lower_eq.2
    rw [hfn, liminf_const]; norm_num
  have hposI : SatisfiesLastFibrePosLiminf Φ (intTransferSetDim d hd) := by
    rw [satisfiesLastFibrePosLiminf_iff, lastFibreLiminf_def]
    have hfn : (fun y : Fin (d - 1) → ℤ ↦
          folnerLowerDensity Φ (lastCoordFibre (intTransferSetDim d hd) y)) =
        fun _ ↦ (1 / 4 : ℝ) := funext fun y ↦
      (hasFolnerDensity_add_one (hi_last y)).upper_and_lower_eq.2
    rw [hfn, liminf_const]; norm_num
  have hposII : SatisfiesFirstFibrePosLiminf Φ (intTransferSetDim d hd) := by
    rw [satisfiesFirstFibrePosLiminf_iff, firstFibreLiminf_def]
    have hfn : (fun x₁ : ℤ ↦ folnerLowerDensity (fun M ↦ tupleCube (d - 1) (Φ M))
          (firstCoordFibre (intTransferSetDim d hd) x₁)) = fun _ ↦ (1 / 4 : ℝ) := funext fun x₁ ↦
      (hasFolnerDensity_add_one (hi_first x₁)).upper_and_lower_eq.2
    rw [hfn, liminf_const]; norm_num
  exact ⟨Φ, isFolnerSeq_intIntervalFolner,
    ⟨intTransferSet, hpos2, fun p b hb hpair ↦ hZavoid ⟨p, b, hb, hpair⟩⟩,
    ⟨intTransferSetDim d hd, hposI, hposII,
      fun t b hb htop ↦ hno_d ⟨t, b, hb, containsAddTopCorner_iff.mp htop⟩⟩⟩

end Papers.arxiv_2610_39637
