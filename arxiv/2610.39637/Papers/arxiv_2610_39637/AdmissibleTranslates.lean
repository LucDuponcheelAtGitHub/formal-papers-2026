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

public import PaperLib.Combinatorics.Additive.AbelianFolnerDensity
public import PaperLib.Combinatorics.Additive.RestrictedSumsetTranslate
public import Mathlib.Order.Minimal
public import Papers.arxiv_2610_39637.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.ZMod.QuotientGroup

/-!
# Admissible Translates for $B \oplus B + t$ in Abelian Groups

This module formalizes Subsections 3.1–3.3 of Section 3 (`sections/groups.tex`) of Shisheng Li and
Yong Su, *Solutions to several problems on infinite sumset configurations* (`arXiv:2610.39637v1`),
answering Question 5.16 and Question §5.3(a) of Kra, Moreira, Richter, and Robertson on canonical
`PaperLib` carriers (`Set.restrictedAdd`,
`AddCommGroup.IsFolnerSeq`, `AddCommGroup.folnerRelDensity`, `AddCommGroup.folnerUpperDensity`,
`AddCommGroup.upperBanachDensity`, and `AddCommGroup.twoSubgroup`).

For a countably infinite abelian group $G$ in which the doubling subgroup $2G$ has finite index:
* The set $T(A)$ (`admissibleTranslates A`) of admissible shifts $t \in G$ satisfying
  $(B \oplus B) + t \subseteq A$ for some infinite $B \subseteq G$ is always a union of cosets of
  $2G$, sandwiched between the positive-density coset union $R(A)$ (`posDensityCosets A`) and
  $A + 2G$.
* Whenever $d^*(A) > 0$, $R(A)$ is nonempty and $T(A)$ contains a full coset of $2G$; moreover, the
  family $\{T(A) : A \subseteq G,\; d^*(A) > 0\}$ is precisely the family of nonempty unions of
  cosets of $2G$.
* A set $T \subseteq G$ of translates suffices for all sets of positive upper Banach density if and
  only if $T$ meets every coset of $2G$, and the minimal sufficient sets are precisely the
  transversals of $2G$ in $G$, each of cardinality $[G : 2G]$.

Results using the Charamaras–Mountakis restricted sumset translate theorem invoke the canonical
pillar `AddCommGroup.charamaras_mountakis_restricted_sumset_translate` directly, while Ackelsberg's
infinite-index counterexample (`thm_Ack`) and all algebraic and Følner-density lemmas hold under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_39637.thm_CM`, `Papers.arxiv_2610_39637.thm_Ack`:
  Charamaras–Mountakis existence of restricted-sumset translates when $[G : 2G] < \infty$ and
  Ackelsberg's dense restricted-sumset-avoiding sets when $[\Gamma : 2\Gamma] = \infty$.
* `Papers.arxiv_2610_39637.admissibleTranslates`, `Papers.arxiv_2610_39637.posDensityCosets`,
  `Papers.arxiv_2610_39637.SufficesTranslates`, `Papers.arxiv_2610_39637.MeetsAllTwoCosets`,
  `Papers.arxiv_2610_39637.IsTwoTransversal`, `Papers.arxiv_2610_39637.IsUnionOfTwoCosets`:
  sets of admissible translates $T(A)$, positive-density coset unions $R(A)$, sufficient shift sets,
  coset-meeting sets, transversals, and unions of cosets of $2G$.
* `Papers.arxiv_2610_39637.lem_density_coset`, `Papers.arxiv_2610_39637.lem_density_ubd_coset`,
  `Papers.arxiv_2610_39637.lem_density_union_le`: coset density $1 / [G : H]$ along Følner
  sequences, coset upper Banach density, and binary subadditivity of upper Banach density.
* `Papers.arxiv_2610_39637.lem_pigeon`, `Papers.arxiv_2610_39637.lem_pigeon_mem`,
  `Papers.arxiv_2610_39637.lem_pigeon_coset`, `Papers.arxiv_2610_39637.lem_move_restrictedAdd`,
  `Papers.arxiv_2610_39637.lem_move_admissibleTranslates`: pigeonhole intersection with $2G$,
  coset localization, and shift invariance of $T(A)$ under $2G$.
* `Papers.arxiv_2610_39637.thm_translates_union`,
  `Papers.arxiv_2610_39637.thm_translates_sandwich`,
  `Papers.arxiv_2610_39637.thm_translates_realise`,
  `Papers.arxiv_2610_39637.thm_translates_family`,
  `Papers.arxiv_2610_39637.thm_translates_suffice_iff`,
  `Papers.arxiv_2610_39637.thm_translates_minimal_suffice_iff`,
  `Papers.arxiv_2610_39637.IsTwoTransversal.ncard_eq`,
  `Papers.arxiv_2610_39637.thm_translates_suffice`,
  `Papers.arxiv_2610_39637.thm_translates`,
  `Papers.arxiv_2610_39637.mem_admissibleTranslates_iff_exists_subset_coset`:
  characterization of admissible translates, realizable coset unions, sufficient and minimal shift
  sets, transversal cardinality, and single-coset reduction.

## Source correspondence

* `sections/groups.tex`:
  * Theorem `\label{G:thm:CM}` (lines 56–61): `thm_CM`.
  * Theorem `\label{G:thm:Ack}` (lines 67–73): `thm_Ack`.
  * Definitions of $T(A)$ and sufficient shift sets (lines 82–87): `admissibleTranslates`,
    `SufficesTranslates`.
  * Lemma `\label{G:lem:density}` (lines 90–114): `lem_density_coset`, `lem_density_ubd_coset`,
    `lem_density_union_le`.
  * Lemma `\label{G:lem:pigeon}` (lines 116–128): `lem_pigeon`, `lem_pigeon_mem`,
    `lem_pigeon_coset`.
  * Lemma `\label{G:lem:move}` (lines 130–140): `lem_move_restrictedAdd`,
    `lem_move_admissibleTranslates`.
  * Theorem `\label{G:thm:translates}` (lines 144–188):
    * Part (a) `\label{G:it:union}`: `thm_translates_union`.
    * Part (b) `\label{G:it:sandwich}`: `posDensityCosets_subset_admissibleTranslates`,
      `admissibleTranslates_subset_add_twoSubgroup`, `posDensityCosets_nonempty`,
      `exists_coset_subset_admissibleTranslates`, `thm_translates_sandwich`.
    * Part (c) `\label{G:it:realise}`: `thm_translates_realise`, `thm_translates_family`.
    * Part (d) `\label{G:it:suffice}`: `thm_translates_suffice_iff`,
      `thm_translates_minimal_suffice_iff`, `IsTwoTransversal.ncard_eq`,
      `thm_translates_suffice`, and combined `thm_translates`.
  * Single-coset reduction remark (lines 198–202):
    `mem_admissibleTranslates_iff_exists_subset_coset`.
  * Remark `\label{G:rem:examples}`(1) (lines 253–259): `isTwoTransversal_zero_one_int`,
    `sufficesTranslates_zero_one_int`, `zero_mem_admissibleTranslates_of_pos_twoSubgroup`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Pointwise Topology

namespace Papers.arxiv_2610_39637

/-! ### Subsection 3.1: Setting, external pillars, and admissible-translate definitions -/

section SettingAndPillars

/-- Equivalence between $(B \oplus B) + t \subseteq A$ and $B \oplus B \subseteq A - t$ in any
additive group. -/
theorem image_add_right_restrictedAdd_subset_iff {G : Type*} [AddGroup G] {B A : Set G} {t : G} :
    (· + t) '' Set.restrictedAdd B B ⊆ A ↔ Set.restrictedAdd B B ⊆ (· - t) '' A := by
  constructor
  · intro h x hx
    exact ⟨x + t, h ⟨x, hx, rfl⟩, add_sub_cancel_right x t⟩
  · rintro h _ ⟨x, hx, rfl⟩
    obtain ⟨a, ha, hxa⟩ := h hx
    dsimp only at hxa ⊢
    rwa [← hxa, sub_add_cancel]

/-- **Charamaras–Mountakis Theorem**: in any countably infinite abelian group $G$ whose doubling
subgroup $2G$ has finite index, every subset $A \subseteq G$ of positive upper Banach density
contains an infinite subset $B \subseteq A$ and a shift $t \in G$ such that
$B \oplus B \subseteq A - t$ (equivalently $(B \oplus B) + t \subseteq A$). -/
theorem thm_CM {G : Type*} [AddCommGroup G] [Countable G] [Infinite G]
    [(AddCommGroup.twoSubgroup G).FiniteIndex] {A : Set G}
    (hA : 0 < AddCommGroup.upperBanachDensity A) :
    ∃ B : Set G, B ⊆ A ∧ B.Infinite ∧
      ∃ t : G, Set.restrictedAdd B B ⊆ (· - t) '' A := by
  obtain ⟨B, hBA, hB, t, ht⟩ :=
    AddCommGroup.charamaras_mountakis_restricted_sumset_translate hA
  exact ⟨B, hBA, hB, t, image_add_right_restrictedAdd_subset_iff.mp ht⟩

/-- **Ackelsberg's Counterexample Theorem**: in any countable abelian group $\Gamma$ whose doubling
subgroup $2\Gamma$ has infinite index, for every $\varepsilon > 0$ there exists $A \subseteq \Gamma$
with $d^*(A) > 1 - \varepsilon$ such that every subset $B \subseteq \Gamma$ satisfying
$(B \oplus B) + t \subseteq A$ for some $t \in \Gamma$ is finite. -/
theorem thm_Ack {Γ : Type*} [AddCommGroup Γ] [Countable Γ]
    (hinf : ¬ (AddCommGroup.twoSubgroup Γ).FiniteIndex) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : Set Γ, 1 - ε < AddCommGroup.upperBanachDensity A ∧
      ∀ (B : Set Γ) (t : Γ), (· + t) '' Set.restrictedAdd B B ⊆ A → B.Finite :=
  AddCommGroup.ackelsberg_exists_avoiding_restrictedAdd hinf hε

end SettingAndPillars

section Definitions

variable {G : Type*} [AddCommGroup G]

/-- The set $T(A) = \{t \in G : (B \oplus B) + t \subseteq A \text{ for some infinite } B\}$ of
admissible translates for a subset $A \subseteq G$. -/
def admissibleTranslates (A : Set G) : Set G :=
  {t : G | ∃ B : Set G, B.Infinite ∧ (· + t) '' Set.restrictedAdd B B ⊆ A}

theorem admissibleTranslates_def (A : Set G) :
    admissibleTranslates A =
      {t : G | ∃ B : Set G, B.Infinite ∧ (· + t) '' Set.restrictedAdd B B ⊆ A} :=
  rfl

@[simp, grind =]
lemma mem_admissibleTranslates_iff {A : Set G} {t : G} :
    t ∈ admissibleTranslates A ↔
      ∃ B : Set G, B.Infinite ∧ (· + t) '' Set.restrictedAdd B B ⊆ A :=
  Iff.rfl

/-- The set $R(A) = \{r \in G : d^*(A \cap (r + 2G)) > 0\}$ of elements whose $2G$-coset meets $A$
in a set of positive upper Banach density. -/
def posDensityCosets (A : Set G) : Set G :=
  {r : G |
    0 < AddCommGroup.upperBanachDensity
      (A ∩ (r + ·) '' (AddCommGroup.twoSubgroup G : Set G))}

theorem posDensityCosets_def (A : Set G) :
    posDensityCosets A =
      {r : G |
        0 < AddCommGroup.upperBanachDensity
          (A ∩ (r + ·) '' (AddCommGroup.twoSubgroup G : Set G))} :=
  rfl

@[simp, grind =]
lemma mem_posDensityCosets_iff {A : Set G} {r : G} :
    r ∈ posDensityCosets A ↔
      0 < AddCommGroup.upperBanachDensity
        (A ∩ (r + ·) '' (AddCommGroup.twoSubgroup G : Set G)) :=
  Iff.rfl

/-- A set $T \subseteq G$ of translates *suffices* if $T(A) \cap T \neq \emptyset$ for every
subset $A \subseteq G$ with positive upper Banach density. -/
def SufficesTranslates (T : Set G) : Prop :=
  ∀ A : Set G, 0 < AddCommGroup.upperBanachDensity A → (admissibleTranslates A ∩ T).Nonempty

theorem sufficesTranslates_def (T : Set G) :
    SufficesTranslates T =
      (∀ A : Set G, 0 < AddCommGroup.upperBanachDensity A →
        (admissibleTranslates A ∩ T).Nonempty) :=
  rfl

@[grind =]
lemma sufficesTranslates_iff {T : Set G} :
    SufficesTranslates T ↔
      ∀ A : Set G, 0 < AddCommGroup.upperBanachDensity A →
        (admissibleTranslates A ∩ T).Nonempty :=
  Iff.rfl

/-- A subset $T \subseteq G$ meets every coset $r + 2G$ of the doubling subgroup $2G$. -/
def MeetsAllTwoCosets (T : Set G) : Prop :=
  ∀ r : G, (T ∩ (r + ·) '' (AddCommGroup.twoSubgroup G : Set G)).Nonempty

theorem meetsAllTwoCosets_def (T : Set G) :
    MeetsAllTwoCosets T =
      ∀ r : G, (T ∩ (r + ·) '' (AddCommGroup.twoSubgroup G : Set G)).Nonempty :=
  rfl

@[grind =]
lemma meetsAllTwoCosets_iff {T : Set G} :
    MeetsAllTwoCosets T ↔
      ∀ r : G, (T ∩ (r + ·) '' (AddCommGroup.twoSubgroup G : Set G)).Nonempty :=
  Iff.rfl

/-- A subset $T \subseteq G$ is a transversal of $2G$ in $G$ if it intersects every coset $r + 2G$
in a unique element. -/
def IsTwoTransversal (T : Set G) : Prop :=
  ∀ r : G, ∃! t : G, t ∈ T ∧ t ∈ (r + ·) '' (AddCommGroup.twoSubgroup G : Set G)

theorem isTwoTransversal_def (T : Set G) :
    IsTwoTransversal T =
      ∀ r : G, ∃! t : G, t ∈ T ∧ t ∈ (r + ·) '' (AddCommGroup.twoSubgroup G : Set G) :=
  rfl

@[grind =]
lemma isTwoTransversal_iff {T : Set G} :
    IsTwoTransversal T ↔
      ∀ r : G, ∃! t : G, t ∈ T ∧ t ∈ (r + ·) '' (AddCommGroup.twoSubgroup G : Set G) :=
  Iff.rfl

/-- A subset $U \subseteq G$ is a union of cosets of $2G$ if $U = \bigcup_{r \in I} (r + 2G)$ for
some indexing set $I \subseteq G$. -/
def IsUnionOfTwoCosets (U : Set G) : Prop :=
  ∃ I : Set G, U = ⋃ r ∈ I, (r + ·) '' (AddCommGroup.twoSubgroup G : Set G)

theorem isUnionOfTwoCosets_def (U : Set G) :
    IsUnionOfTwoCosets U =
      ∃ I : Set G, U = ⋃ r ∈ I, (r + ·) '' (AddCommGroup.twoSubgroup G : Set G) :=
  rfl

@[grind =]
lemma isUnionOfTwoCosets_iff {U : Set G} :
    IsUnionOfTwoCosets U ↔
      ∃ I : Set G, U = ⋃ r ∈ I, (r + ·) '' (AddCommGroup.twoSubgroup G : Set G) :=
  Iff.rfl

private lemma mem_coset_iff_sub_mem {H : AddSubgroup G} {r g : G} :
    g ∈ (r + ·) '' (H : Set G) ↔ g - r ∈ H := by
  simp only [Set.mem_image, SetLike.mem_coe]
  exact ⟨by rintro ⟨h, hh, rfl⟩; simpa using hh, fun h ↦ ⟨g - r, h, by abel⟩⟩

private lemma mem_self_coset (H : AddSubgroup G) (r : G) : r ∈ (r + ·) '' (H : Set G) :=
  ⟨0, H.zero_mem, add_zero r⟩

private lemma coset_eq_of_mem {H : AddSubgroup G} {r s : G} (hs : s ∈ (r + ·) '' (H : Set G)) :
    (s + ·) '' (H : Set G) = (r + ·) '' (H : Set G) := by
  have hsr : s - r ∈ H := mem_coset_iff_sub_mem.mp hs
  ext g
  rw [mem_coset_iff_sub_mem, mem_coset_iff_sub_mem]
  constructor
  · intro hg
    have heq : g - r = (g - s) + (s - r) := by abel
    rw [heq]
    exact H.add_mem hg hsr
  · intro hg
    have heq : g - s = (g - r) - (s - r) := by abel
    rw [heq]
    exact H.sub_mem hg hsr

/-- A subset $U \subseteq G$ is a union of cosets of $2G$ if and only if $U + 2G = U$. -/
theorem isUnionOfTwoCosets_iff_add_eq {U : Set G} :
    IsUnionOfTwoCosets U ↔ U + (AddCommGroup.twoSubgroup G : Set G) = U := by
  constructor
  · rintro ⟨I, rfl⟩
    refine Set.Subset.antisymm ?_ fun u hu ↦
      ⟨u, hu, 0, (AddCommGroup.twoSubgroup G).zero_mem, add_zero u⟩
    rintro _ ⟨_, hmem, h, hh, rfl⟩
    simp only [Set.mem_iUnion] at hmem ⊢
    obtain ⟨r, hrI, h', hh', rfl⟩ := hmem
    exact ⟨r, hrI, h' + h, (AddCommGroup.twoSubgroup G).add_mem hh' hh, (add_assoc r h' h).symm⟩
  · intro hU
    refine ⟨U, Set.Subset.antisymm ?_ ?_⟩
    · intro u hu
      exact Set.mem_iUnion₂.mpr ⟨u, hu, mem_self_coset (AddCommGroup.twoSubgroup G) u⟩
    · intro x hx
      obtain ⟨r, hrU, h, hh, rfl⟩ := Set.mem_iUnion₂.mp hx
      rw [← hU]
      exact ⟨r, hrU, h, hh, rfl⟩

/-- If $U$ is a union of cosets of $2G$ and $u \in U$, then the entire coset $u + 2G$ lies in
$U$. -/
theorem IsUnionOfTwoCosets.coset_subset {U : Set G} (hU : IsUnionOfTwoCosets U) {u : G}
    (hu : u ∈ U) : (u + ·) '' (AddCommGroup.twoSubgroup G : Set G) ⊆ U := by
  have hadd : U + (AddCommGroup.twoSubgroup G : Set G) = U :=
    isUnionOfTwoCosets_iff_add_eq.mp hU
  rintro _ ⟨h, hh, rfl⟩
  rw [← hadd]
  exact ⟨u, hu, h, hh, rfl⟩

/-- Every single coset $r + 2G$ is a union of cosets of $2G$. -/
theorem isUnionOfTwoCosets_coset (r : G) :
    IsUnionOfTwoCosets ((r + ·) '' (AddCommGroup.twoSubgroup G : Set G)) :=
  ⟨{r}, by simp⟩

end Definitions

/-! ### Subsection 3.2: Three elementary lemmas -/

section ElementaryLemmas

variable {G : Type*} [AddCommGroup G]

/-- Along any Følner sequence $\Phi$ in an abelian group $G$, the relative density of any coset
$r + H$ of a finite-index subgroup $H \le G$ converges to $1 / [G : H]$. -/
theorem lem_density_coset (H : AddSubgroup G) [H.FiniteIndex] {Φ : ℕ → Finset G}
    (hΦ : AddCommGroup.IsFolnerSeq Φ) (r : G) :
    Tendsto (fun N ↦ AddCommGroup.folnerRelDensity (Φ N) ((r + ·) '' (H : Set G)))
      atTop (𝓝 (1 / (H.index : ℝ))) :=
  hΦ.tendsto_folnerRelDensity_coset H r

/-- In a countable abelian group $G$, every coset $r + H$ of a finite-index subgroup $H \le G$ has
upper Banach density $1 / [G : H] > 0$. -/
theorem lem_density_ubd_coset [Countable G] (H : AddSubgroup G) [H.FiniteIndex] (r : G) :
    AddCommGroup.upperBanachDensity ((r + ·) '' (H : Set G)) = 1 / (H.index : ℝ) ∧
      0 < AddCommGroup.upperBanachDensity ((r + ·) '' (H : Set G)) := by
  have heq := AddCommGroup.upperBanachDensity_coset H r
  have hpos : 0 < H.index := Nat.pos_of_ne_zero AddSubgroup.FiniteIndex.index_ne_zero
  exact ⟨heq, by rw [heq]; positivity⟩

/-- Binary subadditivity of upper Banach density: $d^*(X \cup Y) \le d^*(X) + d^*(Y)$. -/
theorem lem_density_union_le (X Y : Set G) :
    AddCommGroup.upperBanachDensity (X ∪ Y) ≤
      AddCommGroup.upperBanachDensity X + AddCommGroup.upperBanachDensity Y :=
  AddCommGroup.upperBanachDensity_union_le X Y

/-- Pigeonhole intersection with $2G$: if $[G : 2G] < \infty$ and $B \subseteq G$ is infinite, then
$(B \oplus B) \cap 2G \neq \emptyset$. -/
theorem lem_pigeon [(AddCommGroup.twoSubgroup G).FiniteIndex] {B : Set G} (hB : B.Infinite) :
    (Set.restrictedAdd B B ∩ (AddCommGroup.twoSubgroup G : Set G)).Nonempty :=
  AddCommGroup.exists_mem_restrictedAdd_inter_twoSubgroup hB

/-- Pigeonhole shift localization: if $[G : 2G] < \infty$, $B \subseteq G$ is infinite, and
$(B \oplus B) + t \subseteq A$, then $t \in A + 2G$. -/
theorem lem_pigeon_mem [(AddCommGroup.twoSubgroup G).FiniteIndex] {A B : Set G} {t : G}
    (hB : B.Infinite) (hsub : (· + t) '' Set.restrictedAdd B B ⊆ A) :
    t ∈ A + (AddCommGroup.twoSubgroup G : Set G) :=
  AddCommGroup.mem_add_twoSubgroup_of_restrictedAdd_translate_subset hB hsub

/-- Pigeonhole single-coset localization: if $[G : 2G] < \infty$, $B \subseteq G$ is infinite, and
$(B \oplus B) + t \subseteq r + 2G$, then $t \in r + 2G$. -/
theorem lem_pigeon_coset [(AddCommGroup.twoSubgroup G).FiniteIndex] {B : Set G} {t r : G}
    (hB : B.Infinite)
    (hsub : (· + t) '' Set.restrictedAdd B B ⊆
      (r + ·) '' (AddCommGroup.twoSubgroup G : Set G)) :
    t ∈ (r + ·) '' (AddCommGroup.twoSubgroup G : Set G) := by
  obtain ⟨x, hxB, hx2⟩ := lem_pigeon hB
  have hxt : x + t ∈ (r + ·) '' (AddCommGroup.twoSubgroup G : Set G) := hsub ⟨x, hxB, rfl⟩
  rw [mem_coset_iff_sub_mem] at hxt ⊢
  have heq : t - r = (x + t - r) - x := by abel
  rw [heq]
  exact (AddCommGroup.twoSubgroup G).sub_mem hxt hx2

/-- Moving the translate on restricted sumsets: $(B - s) \oplus (B - s) = (B \oplus B) - 2s$ for
all $B \subseteq G$ and $s \in G$. -/
theorem lem_move_restrictedAdd (B : Set G) (s : G) :
    Set.restrictedAdd ((· - s) '' B) ((· - s) '' B) =
      (· - (2 • s)) '' Set.restrictedAdd B B := by
  rw [two_nsmul]
  exact Set.restrictedAdd_image_sub_self B s

/-- Moving the translate on $T(A)$: for every $A \subseteq G$, $T(A) + 2G = T(A)$, so $T(A)$ is a
union of cosets of $2G$. -/
theorem lem_move_admissibleTranslates (A : Set G) :
    admissibleTranslates A + (AddCommGroup.twoSubgroup G : Set G) = admissibleTranslates A ∧
      IsUnionOfTwoCosets (admissibleTranslates A) := by
  have hadd : admissibleTranslates A + (AddCommGroup.twoSubgroup G : Set G) =
      admissibleTranslates A := by
    refine Set.Subset.antisymm ?_ fun t ht ↦
      ⟨t, ht, 0, (AddCommGroup.twoSubgroup G).zero_mem, add_zero t⟩
    rintro _ ⟨t, ⟨B, hB, hBt⟩, _, hmem2, rfl⟩
    obtain ⟨s, rfl⟩ := AddCommGroup.mem_twoSubgroup_iff.mp hmem2
    refine ⟨(· - s) '' B, hB.image (sub_left_injective.injOn), ?_⟩
    rw [Set.restrictedAdd_image_sub_self]
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    dsimp only
    have heq : x - (s + s) + (t + (s + s)) = x + t := by abel
    rw [heq]
    exact hBt ⟨x, hx, rfl⟩
  exact ⟨hadd, isUnionOfTwoCosets_iff_add_eq.mpr hadd⟩

end ElementaryLemmas

/-! ### Subsection 3.3: Characterization of admissible translates and sufficient sets -/

section MainTheorem

/-- For every subset $A \subseteq G$ of an abelian group, the set $T(A)$ of admissible translates
is a union of cosets of $2G$. -/
theorem thm_translates_union {G : Type*} [AddCommGroup G] (A : Set G) :
    IsUnionOfTwoCosets (admissibleTranslates A) :=
  (lem_move_admissibleTranslates A).2

/-- Upper bound $T(A) \subseteq A + 2G$ for any abelian group $G$ with $[G : 2G] < \infty$. -/
theorem admissibleTranslates_subset_add_twoSubgroup {G : Type*} [AddCommGroup G]
    [(AddCommGroup.twoSubgroup G).FiniteIndex] (A : Set G) :
    admissibleTranslates A ⊆ A + (AddCommGroup.twoSubgroup G : Set G) := by
  rintro t ⟨B, hB, hBt⟩
  exact lem_pigeon_mem hB hBt

/-- Lower bound $R(A) \subseteq T(A)$ for any countably infinite abelian group $G$ with
$[G : 2G] < \infty$. -/
theorem posDensityCosets_subset_admissibleTranslates {G : Type*} [AddCommGroup G] [Countable G]
    [Infinite G] [(AddCommGroup.twoSubgroup G).FiniteIndex] (A : Set G) :
    posDensityCosets A ⊆ admissibleTranslates A := by
  intro r hr
  obtain ⟨B, hB, t, hBt⟩ := AddCommGroup.exists_infinite_restrictedAdd_translate_subset hr
  have htA : t ∈ admissibleTranslates A :=
    ⟨B, hB, hBt.trans Set.inter_subset_left⟩
  have htr : t ∈ (r + ·) '' (AddCommGroup.twoSubgroup G : Set G) :=
    lem_pigeon_coset hB (hBt.trans Set.inter_subset_right)
  have hrt : r ∈ (t + ·) '' (AddCommGroup.twoSubgroup G : Set G) := by
    rw [coset_eq_of_mem htr]
    exact mem_self_coset (AddCommGroup.twoSubgroup G) r
  exact (thm_translates_union A).coset_subset htA hrt

/-- If $[G : 2G] < \infty$ and $d^*(A) > 0$, then $R(A) \neq \emptyset$. -/
theorem posDensityCosets_nonempty {G : Type*} [AddCommGroup G]
    [(AddCommGroup.twoSubgroup G).FiniteIndex] {A : Set G}
    (hA : 0 < AddCommGroup.upperBanachDensity A) :
    (posDensityCosets A).Nonempty := by
  classical
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  let Q := G ⧸ AddCommGroup.twoSubgroup G
  let instFQ : Fintype Q := Fintype.ofFinite Q
  choose rep hrep using (QuotientAddGroup.mk_surjective (s := AddCommGroup.twoSubgroup G))
  have hcov : A ⊆ ⋃ q ∈ (Finset.univ : Finset Q),
      A ∩ (rep q + ·) '' (AddCommGroup.twoSubgroup G : Set G) := by
    intro a ha
    refine Set.mem_iUnion₂.mpr ⟨(a : Q), Finset.mem_univ _, ha, ?_⟩
    rw [mem_coset_iff_sub_mem]
    have hq : -(rep (a : Q)) + a ∈ AddCommGroup.twoSubgroup G :=
      QuotientAddGroup.eq.mp (hrep (a : Q))
    simpa [sub_eq_add_neg, add_comm] using hq
  have hle := (AddCommGroup.upperBanachDensity_mono hcov).trans
    (AddCommGroup.upperBanachDensity_biUnion_le Finset.univ
      fun q ↦ A ∩ (rep q + ·) '' (AddCommGroup.twoSubgroup G : Set G))
  have hsum : ∑ q ∈ (Finset.univ : Finset Q),
      AddCommGroup.upperBanachDensity
        (A ∩ (rep q + ·) '' (AddCommGroup.twoSubgroup G : Set G)) ≤ 0 := by
    refine Finset.sum_nonpos fun q _ ↦ ?_
    by_contra! hpos
    have hmem : rep q ∈ posDensityCosets A := hpos
    rw [hemp] at hmem
    exact hmem
  linarith

/-- For every subset $A \subseteq G$ of positive upper Banach density in a countably infinite
abelian group with $[G : 2G] < \infty$, $T(A)$ contains a full coset $r + 2G$. -/
theorem exists_coset_subset_admissibleTranslates {G : Type*} [AddCommGroup G] [Countable G]
    [Infinite G] [(AddCommGroup.twoSubgroup G).FiniteIndex] {A : Set G}
    (hA : 0 < AddCommGroup.upperBanachDensity A) :
    ∃ r : G, (r + ·) '' (AddCommGroup.twoSubgroup G : Set G) ⊆ admissibleTranslates A := by
  obtain ⟨r, hr⟩ := posDensityCosets_nonempty hA
  exact ⟨r, (thm_translates_union A).coset_subset
    (posDensityCosets_subset_admissibleTranslates A hr)⟩

/-- Two-sided sandwich $R(A) \subseteq T(A) \subseteq A + 2G$ and nonemptiness of $R(A)$ (hence
containment of a full coset in $T(A)$) whenever $d^*(A) > 0$. -/
theorem thm_translates_sandwich {G : Type*} [AddCommGroup G] [Countable G] [Infinite G]
    [(AddCommGroup.twoSubgroup G).FiniteIndex] (A : Set G) :
    (posDensityCosets A ⊆ admissibleTranslates A ∧
      admissibleTranslates A ⊆ A + (AddCommGroup.twoSubgroup G : Set G)) ∧
      (0 < AddCommGroup.upperBanachDensity A →
        (posDensityCosets A).Nonempty ∧
          ∃ r : G, (r + ·) '' (AddCommGroup.twoSubgroup G : Set G) ⊆ admissibleTranslates A) :=
  ⟨⟨posDensityCosets_subset_admissibleTranslates A,
    admissibleTranslates_subset_add_twoSubgroup A⟩,
    fun hA ↦ ⟨posDensityCosets_nonempty hA, exists_coset_subset_admissibleTranslates hA⟩⟩

/-- Every nonempty union $U$ of cosets of $2G$ in a countably infinite abelian group with
$[G : 2G] < \infty$ satisfies $d^*(U) > 0$ and $T(U) = U$. -/
theorem thm_translates_realise {G : Type*} [AddCommGroup G] [Countable G] [Infinite G]
    [(AddCommGroup.twoSubgroup G).FiniteIndex] {U : Set G} (hne : U.Nonempty)
    (hU : IsUnionOfTwoCosets U) :
    0 < AddCommGroup.upperBanachDensity U ∧ admissibleTranslates U = U := by
  obtain ⟨u, hu⟩ := hne
  have hpos : 0 < AddCommGroup.upperBanachDensity U :=
    (lem_density_ubd_coset (AddCommGroup.twoSubgroup G) u).2.trans_le
      (AddCommGroup.upperBanachDensity_mono (hU.coset_subset hu))
  refine ⟨hpos, Set.Subset.antisymm ?_ ?_⟩
  · exact (admissibleTranslates_subset_add_twoSubgroup U).trans
      (isUnionOfTwoCosets_iff_add_eq.mp hU).le
  · refine Set.Subset.trans (fun v hv ↦ ?_) (posDensityCosets_subset_admissibleTranslates U)
    rw [mem_posDensityCosets_iff, Set.inter_eq_right.mpr (hU.coset_subset hv)]
    exact (lem_density_ubd_coset (AddCommGroup.twoSubgroup G) v).2

/-- In a countably infinite abelian group $G$ with $[G : 2G] < \infty$, the family
$\{T(A) : A \subseteq G,\; d^*(A) > 0\}$ is precisely the family of nonempty unions of cosets of
$2G$. -/
theorem thm_translates_family {G : Type*} [AddCommGroup G] [Countable G] [Infinite G]
    [(AddCommGroup.twoSubgroup G).FiniteIndex] :
    {S : Set G | ∃ A : Set G, 0 < AddCommGroup.upperBanachDensity A ∧
      admissibleTranslates A = S} =
      {U : Set G | U.Nonempty ∧ IsUnionOfTwoCosets U} := by
  ext S
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨A, hA, rfl⟩
    obtain ⟨r, hr⟩ := exists_coset_subset_admissibleTranslates hA
    exact ⟨⟨r, hr (mem_self_coset (AddCommGroup.twoSubgroup G) r)⟩, thm_translates_union A⟩
  · rintro ⟨hne, hS⟩
    obtain ⟨hpos, hadm⟩ := thm_translates_realise hne hS
    exact ⟨S, hpos, hadm⟩

/-- A set $T \subseteq G$ of translates suffices if and only if $T$ meets every coset of $2G$. -/
theorem thm_translates_suffice_iff {G : Type*} [AddCommGroup G] [Countable G] [Infinite G]
    [(AddCommGroup.twoSubgroup G).FiniteIndex] (T : Set G) :
    SufficesTranslates T ↔ MeetsAllTwoCosets T := by
  constructor
  · intro hT r
    have hcos_ne : ((r + ·) '' (AddCommGroup.twoSubgroup G : Set G)).Nonempty :=
      ⟨r, mem_self_coset (AddCommGroup.twoSubgroup G) r⟩
    obtain ⟨hpos, hadm⟩ := thm_translates_realise hcos_ne (isUnionOfTwoCosets_coset r)
    obtain ⟨t, htA, htT⟩ := hT _ hpos
    rw [hadm] at htA
    exact ⟨t, htT, htA⟩
  · intro hT A hA
    obtain ⟨r, hr⟩ := exists_coset_subset_admissibleTranslates hA
    obtain ⟨t, htT, htr⟩ := hT r
    exact ⟨t, hr htr, htT⟩

private lemma IsTwoTransversal.meetsAllTwoCosets {G : Type*} [AddCommGroup G] {T : Set G}
    (hT : IsTwoTransversal T) : MeetsAllTwoCosets T :=
  fun r ↦ let ⟨t, ht, _⟩ := hT r; ⟨t, ht⟩

private lemma IsTwoTransversal.eq_of_mem_same_coset {G : Type*} [AddCommGroup G] {T : Set G}
    (hT : IsTwoTransversal T) {t t' : G} (ht : t ∈ T) (ht' : t' ∈ T)
    (hcos : t' ∈ (t + ·) '' (AddCommGroup.twoSubgroup G : Set G)) : t' = t :=
  (hT t).unique ⟨ht', hcos⟩ ⟨ht, mem_self_coset (AddCommGroup.twoSubgroup G) t⟩

/-- The minimal sets of translates that suffice are precisely the transversals of $2G$ in $G$. -/
theorem thm_translates_minimal_suffice_iff {G : Type*} [AddCommGroup G] [Countable G] [Infinite G]
    [(AddCommGroup.twoSubgroup G).FiniteIndex] (T : Set G) :
    Minimal SufficesTranslates T ↔ IsTwoTransversal T := by
  simp only [Minimal, thm_translates_suffice_iff]
  constructor
  · rintro ⟨hT, hmin⟩ r
    obtain ⟨t, htT, htr⟩ := hT r
    refine ⟨t, ⟨htT, htr⟩, ?_⟩
    rintro t' ⟨ht'T, ht'r⟩
    by_contra hne
    have hT' : MeetsAllTwoCosets (T \ {t'}) := fun r' ↦ by
      obtain ⟨s, hsT, hsr'⟩ := hT r'
      by_cases hst' : s = t'
      · subst hst'
        refine ⟨t, ⟨htT, fun h ↦ hne h.symm⟩, ?_⟩
        rw [← coset_eq_of_mem hsr', coset_eq_of_mem ht'r]
        exact htr
      · exact ⟨s, ⟨hsT, hst'⟩, hsr'⟩
    have hmem := hmin hT' Set.sdiff_subset ht'T
    exact hmem.2 rfl
  · intro hT
    refine ⟨hT.meetsAllTwoCosets, fun T' hT' hsub t ht ↦ ?_⟩
    obtain ⟨t', ht'T', ht't⟩ := hT' t
    have heq := hT.eq_of_mem_same_coset ht (hsub ht'T') ht't
    rwa [heq] at ht'T'

/-- Every transversal $T$ of $2G$ in $G$ is finite when $[G : 2G] < \infty$. -/
theorem IsTwoTransversal.finite {G : Type*} [AddCommGroup G]
    [(AddCommGroup.twoSubgroup G).FiniteIndex] {T : Set G} (hT : IsTwoTransversal T) :
    T.Finite := by
  have hQ : Finite (G ⧸ AddCommGroup.twoSubgroup G) := AddSubgroup.finite_quotient_of_finiteIndex
  have hinj : Function.Injective
      (fun t : T ↦ ((t.1 : G) : G ⧸ AddCommGroup.twoSubgroup G)) := by
    rintro ⟨t, ht⟩ ⟨t', ht'⟩ hq
    have hsub : -t + t' ∈ AddCommGroup.twoSubgroup G := QuotientAddGroup.eq.mp hq
    have hcos : t' ∈ (t + ·) '' (AddCommGroup.twoSubgroup G : Set G) := by
      rw [mem_coset_iff_sub_mem]
      simpa [sub_eq_add_neg, add_comm] using hsub
    exact Subtype.ext (hT.eq_of_mem_same_coset ht ht' hcos).symm
  exact Set.finite_coe_iff.mp (Finite.of_injective _ hinj)

/-- Every transversal $T$ of $2G$ in $G$ has cardinality $[G : 2G]$. -/
theorem IsTwoTransversal.ncard_eq {G : Type*} [AddCommGroup G] {T : Set G}
    (hT : IsTwoTransversal T) :
    T.ncard = (AddCommGroup.twoSubgroup G).index := by
  rw [AddSubgroup.index_eq_card, ← Nat.card_coe_set_eq]
  refine Nat.card_eq_of_bijective
    (fun t : T ↦ ((t.1 : G) : G ⧸ AddCommGroup.twoSubgroup G)) ⟨?_, ?_⟩
  · rintro ⟨t, ht⟩ ⟨t', ht'⟩ hq
    have hsub : -t + t' ∈ AddCommGroup.twoSubgroup G := QuotientAddGroup.eq.mp hq
    have hcos : t' ∈ (t + ·) '' (AddCommGroup.twoSubgroup G : Set G) := by
      rw [mem_coset_iff_sub_mem]
      simpa [sub_eq_add_neg, add_comm] using hsub
    exact Subtype.ext (hT.eq_of_mem_same_coset ht ht' hcos).symm
  · intro q
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective q
    obtain ⟨t, ⟨htT, htr⟩, -⟩ := hT r
    refine ⟨⟨t, htT⟩, ?_⟩
    rw [QuotientAddGroup.eq]
    have hsub : t - r ∈ AddCommGroup.twoSubgroup G := mem_coset_iff_sub_mem.mp htr
    simpa [sub_eq_add_neg, add_comm] using (AddCommGroup.twoSubgroup G).neg_mem hsub

/-- Characterization of sufficient shift sets, minimal sufficient shift sets, and transversal
cardinalities in a countably infinite abelian group $G$ with $[G : 2G] < \infty$. -/
theorem thm_translates_suffice {G : Type*} [AddCommGroup G] [Countable G] [Infinite G]
    [(AddCommGroup.twoSubgroup G).FiniteIndex] :
    (∀ T : Set G, SufficesTranslates T ↔ MeetsAllTwoCosets T) ∧
      (∀ T : Set G, Minimal SufficesTranslates T ↔ IsTwoTransversal T) ∧
      (∀ T : Set G, IsTwoTransversal T → T.ncard = (AddCommGroup.twoSubgroup G).index) :=
  ⟨thm_translates_suffice_iff, thm_translates_minimal_suffice_iff, fun _ hT ↦ hT.ncard_eq⟩

/-- **Complete Characterization of Admissible Translates**: for any countably infinite abelian
group $G$ with $[G : 2G] < \infty$:
(a) $T(A)$ is a union of cosets of $2G$;
(b) $R(A) \subseteq T(A) \subseteq A + 2G$, and if $d^*(A) > 0$ then $R(A) \neq \emptyset$ and
    $T(A)$ contains a full coset of $2G$;
(c) every nonempty union $U$ of cosets of $2G$ satisfies $d^*(U) > 0$ and $T(U) = U$, and
    $\{T(A) : A \subseteq G,\; d^*(A) > 0\}$ is precisely the family of nonempty unions of cosets
    of $2G$;
(d) $T \subseteq G$ suffices if and only if $T$ meets every coset of $2G$, the minimal sufficient
    sets are precisely the transversals of $2G$ in $G$, and every transversal has cardinality
    $[G : 2G]$. -/
theorem thm_translates {G : Type*} [AddCommGroup G] [Countable G] [Infinite G]
    [(AddCommGroup.twoSubgroup G).FiniteIndex] :
    (∀ A : Set G, IsUnionOfTwoCosets (admissibleTranslates A)) ∧
      (∀ A : Set G, posDensityCosets A ⊆ admissibleTranslates A ∧
        admissibleTranslates A ⊆ A + (AddCommGroup.twoSubgroup G : Set G)) ∧
      (∀ A : Set G, 0 < AddCommGroup.upperBanachDensity A →
        (posDensityCosets A).Nonempty ∧
          ∃ r : G, (r + ·) '' (AddCommGroup.twoSubgroup G : Set G) ⊆ admissibleTranslates A) ∧
      (∀ U : Set G, U.Nonempty → IsUnionOfTwoCosets U →
        0 < AddCommGroup.upperBanachDensity U ∧ admissibleTranslates U = U) ∧
      ({S : Set G | ∃ A : Set G, 0 < AddCommGroup.upperBanachDensity A ∧
          admissibleTranslates A = S} =
        {U : Set G | U.Nonempty ∧ IsUnionOfTwoCosets U}) ∧
      (∀ T : Set G, SufficesTranslates T ↔ MeetsAllTwoCosets T) ∧
      (∀ T : Set G, Minimal SufficesTranslates T ↔ IsTwoTransversal T) ∧
      (∀ T : Set G, IsTwoTransversal T → T.ncard = (AddCommGroup.twoSubgroup G).index) :=
  ⟨thm_translates_union,
    fun A ↦ (thm_translates_sandwich A).1,
    fun A hA ↦ (thm_translates_sandwich A).2 hA,
    fun _ hne hU ↦ thm_translates_realise hne hU,
    thm_translates_family,
    thm_translates_suffice_iff,
    thm_translates_minimal_suffice_iff,
    fun _ hT ↦ hT.ncard_eq⟩

/-- Single-coset reduction for $T(A)$: if $[G : 2G] < \infty$, then $r \in T(A)$ if and only if
$A \cap (r + 2G)$ contains $(B \oplus B) + t$ for some infinite $B \subseteq G$ and some
$t \in G$. -/
theorem mem_admissibleTranslates_iff_exists_subset_coset {G : Type*} [AddCommGroup G]
    [(AddCommGroup.twoSubgroup G).FiniteIndex] {A : Set G} {r : G} :
    r ∈ admissibleTranslates A ↔
      ∃ B : Set G, B.Infinite ∧ ∃ t : G,
        (· + t) '' Set.restrictedAdd B B ⊆
          A ∩ (r + ·) '' (AddCommGroup.twoSubgroup G : Set G) := by
  constructor
  · rintro ⟨B, hB, hBr⟩
    let Q := G ⧸ AddCommGroup.twoSubgroup G
    have hQ_fin : Finite Q := AddSubgroup.finite_quotient_of_finiteIndex
    have hcov : (⋃ q : Q, B ∩ {b : G | (b : Q) = q}) = B := by
      ext b
      simp
    have hex_q : ∃ q : Q, (B ∩ {b : G | (b : Q) = q}).Infinite := by
      by_contra! hall
      exact hB (by rw [← hcov]; exact Set.finite_iUnion hall)
    obtain ⟨q, hB'_inf⟩ := hex_q
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    refine ⟨B ∩ {b : G | (b : Q) = (x : Q)}, hB'_inf, r, ?_⟩
    rintro _ ⟨_, ⟨b₁, ⟨hb₁B, hb₁q⟩, b₂, ⟨hb₂B, hb₂q⟩, hne, rfl⟩, rfl⟩
    refine ⟨hBr ⟨b₁ + b₂, ⟨b₁, hb₁B, b₂, hb₂B, hne, rfl⟩, rfl⟩, ?_⟩
    have h1 : -x + b₁ ∈ AddCommGroup.twoSubgroup G := QuotientAddGroup.eq.mp hb₁q.symm
    have h2 : -x + b₂ ∈ AddCommGroup.twoSubgroup G := QuotientAddGroup.eq.mp hb₂q.symm
    have hsum : b₁ + b₂ ∈ AddCommGroup.twoSubgroup G := by
      have heq : b₁ + b₂ = (-x + b₁) + (-x + b₂) + (x + x) := by abel
      rw [heq]
      exact (AddCommGroup.twoSubgroup G).add_mem
        ((AddCommGroup.twoSubgroup G).add_mem h1 h2)
        (AddCommGroup.add_self_mem_twoSubgroup x)
    exact ⟨b₁ + b₂, hsum, add_comm r (b₁ + b₂)⟩
  · rintro ⟨B, hB, t, hBt⟩
    have htA : t ∈ admissibleTranslates A := ⟨B, hB, hBt.trans Set.inter_subset_left⟩
    have htr : t ∈ (r + ·) '' (AddCommGroup.twoSubgroup G : Set G) :=
      lem_pigeon_coset hB (hBt.trans Set.inter_subset_right)
    have hrt : r ∈ (t + ·) '' (AddCommGroup.twoSubgroup G : Set G) := by
      rw [coset_eq_of_mem htr]
      exact mem_self_coset (AddCommGroup.twoSubgroup G) r
    exact (thm_translates_union A).coset_subset htA hrt

/-- Taking $r = 0$ in the positive-density coset bound: in any countably infinite abelian group $G$
with $[G : 2G] < \infty$, if $d^*(A \cap 2G) > 0$, then $0 \in T(A)$. -/
theorem zero_mem_admissibleTranslates_of_pos_twoSubgroup {G : Type*} [AddCommGroup G] [Countable G]
    [Infinite G] [(AddCommGroup.twoSubgroup G).FiniteIndex] {A : Set G}
    (hA : 0 < AddCommGroup.upperBanachDensity (A ∩ (AddCommGroup.twoSubgroup G : Set G))) :
    (0 : G) ∈ admissibleTranslates A := by
  apply posDensityCosets_subset_admissibleTranslates A
  rw [mem_posDensityCosets_iff]
  have h0 : ((0 : G) + ·) '' (AddCommGroup.twoSubgroup G : Set G) =
      (AddCommGroup.twoSubgroup G : Set G) := by
    ext x
    simp
  rwa [h0]

end MainTheorem

/-! ### Doubling subgroup of `ℤ` and the transversal `{0, 1}` -/

section IntSpecialization

/-- Membership in `AddCommGroup.twoSubgroup ℤ` coincides with `Even`. -/
theorem mem_twoSubgroup_int_iff {x : ℤ} : x ∈ AddCommGroup.twoSubgroup ℤ ↔ Even x := by
  rw [AddCommGroup.mem_twoSubgroup_iff]
  exact ⟨fun ⟨g, h⟩ ↦ ⟨g, h.symm⟩, fun ⟨g, h⟩ ↦ ⟨g, h.symm⟩⟩

/-- `AddCommGroup.twoSubgroup ℤ` equals `AddSubgroup.zmultiples 2`. -/
theorem twoSubgroup_int_eq_zmultiples :
    AddCommGroup.twoSubgroup ℤ = AddSubgroup.zmultiples (2 : ℤ) := by
  ext x
  rw [mem_twoSubgroup_int_iff, Int.mem_zmultiples_iff, even_iff_two_dvd]

/-- The doubling subgroup $2\mathbb{Z}$ has finite index ($2$) in $\mathbb{Z}$. -/
scoped instance instFiniteIndexTwoSubgroupInt : (AddCommGroup.twoSubgroup ℤ).FiniteIndex :=
  ⟨by rw [twoSubgroup_int_eq_zmultiples, Int.index_zmultiples]; norm_num⟩

/-- On $\mathbb{Z}$, the pair $\{0, 1\}$ is a transversal of $2\mathbb{Z}$. -/
theorem isTwoTransversal_zero_one_int : IsTwoTransversal ({0, 1} : Set ℤ) := by
  intro r
  rcases Int.even_or_odd r with hr | hr
  · refine ⟨0, ⟨by simp, ?_⟩, ?_⟩
    · rw [mem_coset_iff_sub_mem, mem_twoSubgroup_int_iff]
      simpa using hr.neg
    · rintro t ⟨ht01, htr⟩
      rw [mem_coset_iff_sub_mem, mem_twoSubgroup_int_iff] at htr
      rcases ht01 with rfl | rfl
      · rfl
      · exfalso
        have h1 : Even ((1 - r) + r) := htr.add hr
        norm_num at h1
  · refine ⟨1, ⟨by simp, ?_⟩, ?_⟩
    · rw [mem_coset_iff_sub_mem, mem_twoSubgroup_int_iff]
      exact odd_one.sub_odd hr
    · rintro t ⟨ht01, htr⟩
      rw [mem_coset_iff_sub_mem, mem_twoSubgroup_int_iff] at htr
      rcases ht01 with rfl | rfl
      · exfalso
        have h0 : Even (-r) := by simpa using htr
        exact Int.not_even_iff_odd.mpr hr (even_neg.mp h0)
      · rfl

/-- On $\mathbb{Z}$, the two-element set $\{0, 1\}$ suffices for admissible translates of infinite
restricted sumsets. -/
theorem sufficesTranslates_zero_one_int : SufficesTranslates ({0, 1} : Set ℤ) :=
  (thm_translates_suffice_iff ({0, 1} : Set ℤ)).mpr
    isTwoTransversal_zero_one_int.meetsAllTwoCosets

end IntSpecialization

end Papers.arxiv_2610_39637
