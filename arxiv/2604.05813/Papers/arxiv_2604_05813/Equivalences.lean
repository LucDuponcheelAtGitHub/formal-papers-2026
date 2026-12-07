module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Judyta Bąk, Joanna Garbulińska-Węgrzyn,
   and Michał Popławski, "Topological size of the set of universal and ultrahomogeneous
   retractions on the Urysohn space", arXiv:2604.05813 (v1),
   https://arxiv.org/abs/2604.05813v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors or copyright holders is implied.
   See README.md. -/

public import Papers.arxiv_2604_05813.Defs
import Mathlib.Tactic.Linarith

/-!
# Equivalent Characterizations of Universal and Ultrahomogeneous Retractions

This module formalizes Section 2 of `arXiv:2604.05813v1`, establishing the equivalence between the
exact one-point retraction extension property $(\mathrm{UR})$ (`HasOnePointRetractionExt`) and
being both universal (`IsUniversalRetraction`) and ultrahomogeneous
(`IsUltrahomogeneousRetraction`) for $1$-Lipschitz retractions on `Metric.CompleteUrysohn`, together
with the autoisometric conjugation characterization of $\mathcal{U}(\mathbb{U})$ and the
counterexample demonstrating the necessity of Doucha's bound $d(x, r(x)) \le 2 p(x)$, under
standard Lean axioms.

## Main declarations

- `HasOnePointRetractionExt.exists_finite_extension`,
  `HasOnePointRetractionExt.exists_finset_extension`: finite multi-point retraction extension from
  condition $(\mathrm{UR})$.
- `exists_isometryEquiv_intertwine_of_hasOnePointRetractionExt`: back-and-forth construction of a
  surjective autoisometry `CompleteUrysohn ≃ᵢ CompleteUrysohn` intertwining two $1$-Lipschitz
  retractions satisfying $(\mathrm{UR})$.
- `exists_retractDist_realization_of_finite_triple`: isometric realization of any finite retraction
  triple `(B, r, p)` inside a finite $1$-Lipschitz retraction `(X, R)` with `retractDist R ∘ e = p`.
- `hasOnePointRetractionExt_iff_universal_and_ultrahomogeneous`,
  `hasOnePointRetractionExt_iff_universal_and_ultrahomogeneous_of_isLipschitzRetraction`,
  `mem_universalRetractionSet_iff_hasOnePointRetractionExt`: $(\mathrm{UR})$ holds if and only if
  `U` is universal and ultrahomogeneous.
- `universal_ultrahomogeneous_conjugation_tfae`,
  `universal_ultrahomogeneous_conjugation_tfae_of_isLipschitzRetraction`,
  `mem_universalRetractionSet_iff_exists_isometryEquiv_comm`,
  `mem_universalRetractionSet_iff_exists_isometryEquiv_comm_and_retractDist`: characterization of
  universal and ultrahomogeneous retractions up to conjugation by autoisometries of
  `CompleteUrysohn`.
- `image_range_eq_of_isometryEquiv_comm`, `image_range_eq_of_retractDist_eq`,
  `not_isBounded_range_of_mem_universalRetractionSet`: equality of conjugated retracts and
  unboundedness of universal retracts.
- `HasUnconstrainedOnePointRetractionExt`, `not_hasUnconstrainedOnePointRetractionExt`:
  counterexample on a two-point space showing that omitting $d(x, r(x)) \le 2 p(x)$ makes the
  one-point extension property false for every $1$-Lipschitz retraction on `CompleteUrysohn`.

## Source correspondence

`main.tex` (`arXiv:2604.05813v1`):
- Section 2, Theorem 2.1 (lines 557–665):
  `hasOnePointRetractionExt_iff_universal_and_ultrahomogeneous`,
  `hasOnePointRetractionExt_iff_universal_and_ultrahomogeneous_of_isLipschitzRetraction`.
- Section 2, Theorem 2.2 (lines 668–731):
  `universal_ultrahomogeneous_conjugation_tfae`,
  `universal_ultrahomogeneous_conjugation_tfae_of_isLipschitzRetraction`.
- Section 2, Remark 2.3 (lines 733–740):
  `image_range_eq_of_isometryEquiv_comm`, `image_range_eq_of_retractDist_eq`.
- Section 1, unconstrained retraction triple counterexample (lines 460–469):
  `HasUnconstrainedOnePointRetractionExt`, `not_hasUnconstrainedOnePointRetractionExt`.

## Formalization notes

As documented in `Papers/arxiv_2604_05813/Defs.lean` and `Papers/arxiv_2604_05813/README.md`,
omitting Doucha's bound $d(x, r(x)) \le 2 p(x)$ from the prose definition of a retraction triple on
line 460 of `arXiv:2604.05813v1` refutes condition $(\mathrm{UR})$ for every
$U \in \mathcal{R}(\mathbb{U})$; `not_hasUnconstrainedOnePointRetractionExt` formalizes the
explicit two-point counterexample. In the `(ii) ⇒ (i)` proof of Theorem 2.1 (line 654), a finite
retraction triple `(B, r, p)` is first realized inside a finite $1$-Lipschitz retraction `(X, R)`
satisfying `retractDist R (e x) = p x` (`exists_retractDist_realization_of_finite_triple`) before
invoking universality of `U`.
-/

public section

namespace Papers.arxiv_2604_05813

open Set Filter Topology Metric

universe u

/-! ### Finite Multi-Point Extension from Condition `(UR)` -/

/-- In any finite type `X` with an idempotent map `r : X → X` and a proper `r`-invariant finset
`S`, there exists `b ∉ S` such that `insert b S` remains `r`-invariant: either `Finset.univ \ S`
contains a fixed point of `r`, or every `b ∉ S` already satisfies `r b ∈ S`. -/
private lemma exists_notMem_insert_invariant {X : Type*} [Fintype X] [DecidableEq X]
    {r : X → X} (hidem : ∀ x, r (r x) = r x) {S : Finset X}
    (hS : ∀ x ∈ S, r x ∈ S) (hne : (Finset.univ \ S).Nonempty) :
    ∃ b : X, b ∈ Finset.univ \ S ∧ ∀ x ∈ insert b S, r x ∈ insert b S := by
  by_cases hfix : ∃ b ∈ Finset.univ \ S, r b = b
  · obtain ⟨b, hb, hrb⟩ := hfix
    refine ⟨b, hb, fun x hx ↦ ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hxS
    · rw [hrb]; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (hS x hxS)
  · push Not at hfix
    obtain ⟨b, hb⟩ := hne
    have hrb_mem : r b ∈ S := by
      by_contra hrb_not
      have hrb_sdiff : r b ∈ Finset.univ \ S :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hrb_not⟩
      exact hfix (r b) hrb_sdiff (hidem b)
    refine ⟨b, hb, fun x hx ↦ ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hxS
    · exact Finset.mem_insert_of_mem hrb_mem
    · exact Finset.mem_insert_of_mem (hS x hxS)

private lemma exists_finset_extension_aux {U : CompleteUrysohn → CompleteUrysohn}
    (hU : HasOnePointRetractionExt U) {X : Type*} [MetricSpace X] [Fintype X] [DecidableEq X]
    {r : X → X} {p : X → ℝ} (hrp : IsRetractionTriple r p) :
    ∀ (k : ℕ) (S : Finset X), (Finset.univ \ S).card = k →
      ∀ (hS : ∀ x ∈ S, r x ∈ S) (g : S → CompleteUrysohn), Isometry g →
        (∀ x : S, U (g x) = g ⟨r x.1, hS x.1 x.2⟩) →
        (∀ x : S, retractDist U (g x) = p x.1) →
        ∃ i' : X → CompleteUrysohn, Isometry i' ∧ (∀ x : S, i' x.1 = g x) ∧
          (∀ x : X, U (i' x) = i' (r x)) ∧ (∀ x : X, retractDist U (i' x) = p x)
  | 0, S, hcard, hS, g, hg, hcomm, hdist => by
    have hmem : ∀ x : X, x ∈ S := by
      intro x
      by_contra hx
      have hne : (Finset.univ \ S).Nonempty :=
        ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩
      exact absurd hcard (Finset.Nonempty.card_ne_zero hne)
    refine ⟨fun x ↦ g ⟨x, hmem x⟩, ?_, fun x ↦ rfl, fun x ↦ hcomm ⟨x, hmem x⟩,
      fun x ↦ hdist ⟨x, hmem x⟩⟩
    rw [isometry_iff_dist_eq]
    intro x y
    exact hg.dist_eq ⟨x, hmem x⟩ ⟨y, hmem y⟩
  | k + 1, S, hcard, hS, g, hg, hcomm, hdist => by
    have hne : (Finset.univ \ S).Nonempty :=
      Finset.card_pos.mp (by omega)
    obtain ⟨b, hb_sdiff, hS'⟩ := exists_notMem_insert_invariant hrp.r_idem hS hne
    have hb_not : b ∉ S := (Finset.mem_sdiff.mp hb_sdiff).2
    let S' : Finset X := insert b S
    let B := {x : X // x ∈ S'}
    let A_B : Set B := {y : B | y.1 ∈ S}
    let b_B : B := ⟨b, Finset.mem_insert_self b S⟩
    have hb_B : b_B ∉ A_B := hb_not
    have hB_univ : A_B ∪ {b_B} = Set.univ := by
      ext y
      simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_univ, iff_true]
      rcases Finset.mem_insert.mp y.2 with hyb | hyS
      · exact Or.inr (Subtype.ext hyb)
      · exact Or.inl hyS
    let r_B : B → B := fun y ↦ ⟨r y.1, hS' y.1 y.2⟩
    let p_B : B → ℝ := fun y ↦ p y.1
    have hrp_B : IsRetractionTriple r_B p_B :=
      hrp.restrict (A := (S' : Set X)) hS'
    have hA_B : ∀ a ∈ A_B, r_B a ∈ A_B := fun a ha ↦ hS a.1 ha
    let g_A : A_B → CompleteUrysohn := fun a ↦ g ⟨a.1, a.2⟩
    have hg_A : Isometry g_A := by
      rw [isometry_iff_dist_eq]
      intro a₁ a₂
      exact hg.dist_eq ⟨a₁.1, a₁.2⟩ ⟨a₂.1, a₂.2⟩
    obtain ⟨g', hg', hg'_agr, hg'_comm, hg'_dist⟩ :=
      hU.exists_extension B A_B b_B hb_B hB_univ r_B p_B hrp_B hA_B g_A hg_A
        (fun a ↦ hcomm ⟨a.1, a.2⟩) (fun a ↦ hdist ⟨a.1, a.2⟩)
    have hsdiff_eq : Finset.univ \ S' = (Finset.univ \ S).erase b := by
      ext x
      simp only [S', Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_erase]
      tauto
    have hcard' : (Finset.univ \ S').card = k := by
      rw [hsdiff_eq, Finset.card_erase_of_mem hb_sdiff, hcard]
      omega
    obtain ⟨i', hi', hi'_agr, hi'_comm, hi'_dist⟩ :=
      exists_finset_extension_aux hU hrp k S' hcard' hS' g' hg' hg'_comm hg'_dist
    refine ⟨i', hi', fun x ↦ ?_, hi'_comm, hi'_dist⟩
    have hx' : x.1 ∈ S' := Finset.mem_insert_of_mem x.2
    exact (hi'_agr ⟨x.1, hx'⟩).trans (hg'_agr ⟨⟨x.1, hx'⟩, x.2⟩)

/-- **Finite multi-point retraction extension** (finset form): if `U` satisfies
`HasOnePointRetractionExt`, then any partial embedding on an `r`-invariant `S : Finset X` of a
finite retraction triple `(X, r, p)` extends to all of `X`. -/
theorem HasOnePointRetractionExt.exists_finset_extension {U : CompleteUrysohn → CompleteUrysohn}
    (hU : HasOnePointRetractionExt U) (X : Type*) [MetricSpace X] [Finite X]
    (S : Finset X) (r : X → X) (p : X → ℝ) (hrp : IsRetractionTriple r p)
    (hS : ∀ x ∈ S, r x ∈ S) (i : S → CompleteUrysohn) (hi : Isometry i)
    (hcomm : ∀ x : S, U (i x) = i ⟨r x.1, hS x.1 x.2⟩)
    (hdist : ∀ x : S, retractDist U (i x) = p x.1) :
    ∃ i' : X → CompleteUrysohn, Isometry i' ∧ (∀ x : S, i' x.1 = i x) ∧
      (∀ x : X, U (i' x) = i' (r x)) ∧ (∀ x : X, retractDist U (i' x) = p x) := by
  classical
  have : Fintype X := Fintype.ofFinite X
  exact exists_finset_extension_aux hU hrp (Finset.univ \ S).card S rfl hS i hi hcomm hdist

/-- **Finite multi-point retraction extension** (set form): if `U` satisfies
`HasOnePointRetractionExt`, then for every finite metric space `X`, every retraction triple
`(r, p)` on `X`, every `r`-invariant subset `X₀ : Set X`, and every isometric embedding
`i : X₀ → CompleteUrysohn` intertwining `(r, p)` with `(U, retractDist U)`, there exists an
isometric embedding `i' : X → CompleteUrysohn` extending `i` and intertwining `(r, p)` with
`(U, retractDist U)`. -/
theorem HasOnePointRetractionExt.exists_finite_extension {U : CompleteUrysohn → CompleteUrysohn}
    (hU : HasOnePointRetractionExt U) (X : Type*) [MetricSpace X] [Finite X]
    (X₀ : Set X) (r : X → X) (p : X → ℝ) (hrp : IsRetractionTriple r p)
    (hX₀ : ∀ x ∈ X₀, r x ∈ X₀) (i : X₀ → CompleteUrysohn) (hi : Isometry i)
    (hcomm : ∀ x : X₀, U (i x) = i ⟨r x.1, hX₀ x.1 x.2⟩)
    (hdist : ∀ x : X₀, retractDist U (i x) = p x.1) :
    ∃ i' : X → CompleteUrysohn, Isometry i' ∧ (∀ x : X₀, i' x.1 = i x) ∧
      (∀ x : X, U (i' x) = i' (r x)) ∧ (∀ x : X, retractDist U (i' x) = p x) := by
  classical
  have : Fintype X := Fintype.ofFinite X
  let S : Finset X := X₀.toFinset
  have hS : ∀ x ∈ S, r x ∈ S := fun x hx ↦ Set.mem_toFinset.mpr (hX₀ x (Set.mem_toFinset.mp hx))
  let g : S → CompleteUrysohn := fun x ↦ i ⟨x.1, Set.mem_toFinset.mp x.2⟩
  have hg : Isometry g := by
    rw [isometry_iff_dist_eq]
    intro x y
    exact hi.dist_eq ⟨x.1, Set.mem_toFinset.mp x.2⟩ ⟨y.1, Set.mem_toFinset.mp y.2⟩
  obtain ⟨i', hi', hi'_agr, hi'_comm, hi'_dist⟩ :=
    hU.exists_finset_extension X S r p hrp hS g hg
      (fun x ↦ hcomm ⟨x.1, Set.mem_toFinset.mp x.2⟩)
      (fun x ↦ hdist ⟨x.1, Set.mem_toFinset.mp x.2⟩)
  exact ⟨i', hi', fun x ↦ hi'_agr ⟨x.1, Set.mem_toFinset.mpr x.2⟩, hi'_comm, hi'_dist⟩

/-! ### Dense Isometry Extensions and Back-and-Forth Intertwining -/

/-- Extend an isometry `φ₀ : D → Y` defined on a dense subset `D ⊆ X` into a complete metric space
`Y` to a global isometry `I : X → Y`. -/
private lemma exists_isometry_extend_dense {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [CompleteSpace Y] {D : Set X} (hD : Dense D) (φ₀ : D → Y) (hφ₀ : Isometry φ₀) :
    ∃ I : X → Y, Isometry I ∧ ∀ x : D, I x.1 = φ₀ x := by
  let I : X → Y := hD.isDenseInducing_val.extend φ₀
  have hI_uc : UniformContinuous I := hD.uniformContinuous_extend hφ₀.uniformContinuous
  have hI_on_D : ∀ x : D, I x.1 = φ₀ x := fun x ↦
    hD.isDenseInducing_val.extend_eq hφ₀.continuous x
  refine ⟨I, ?_, hI_on_D⟩
  rw [isometry_iff_dist_eq]
  have heq_on : Set.EqOn (fun p : X × X ↦ dist (I p.1) (I p.2))
      (fun p : X × X ↦ dist p.1 p.2) (D ×ˢ D) := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    simp only [hI_on_D ⟨x, hx⟩, hI_on_D ⟨y, hy⟩]
    exact hφ₀.dist_eq ⟨x, hx⟩ ⟨y, hy⟩
  have hcont1 : Continuous (fun p : X × X ↦ dist (I p.1) (I p.2)) :=
    (hI_uc.continuous.comp continuous_fst).dist (hI_uc.continuous.comp continuous_snd)
  intro x y
  exact congrFun (hcont1.ext_on (hD.prod hD) continuous_dist heq_on) (x, y)

/-- Finite partial isometric state intertwining `(T, retractDist T)` with `(U, retractDist U)`. -/
private structure PartialRetractIso (T U : CompleteUrysohn → CompleteUrysohn) where
  S : Finset CompleteUrysohn
  hS : ∀ x ∈ S, T x ∈ S
  φ : S → CompleteUrysohn
  hφ_iso : Isometry φ
  hφ_comm : ∀ x : S, U (φ x) = φ ⟨T x.1, hS x.1 x.2⟩
  hφ_dist : ∀ x : S, retractDist U (φ x) = retractDist T x.1

/-- Forward back-and-forth step: adjoin `{x₀, T x₀}` to the domain using `(UR)` for `U`. -/
private lemma extendRetractIsoFwd {T U : CompleteUrysohn → CompleteUrysohn}
    (hTLip : IsLipschitzRetraction T) (hU : HasOnePointRetractionExt U)
    (st : PartialRetractIso T U) (x₀ : CompleteUrysohn) :
    ∃ st' : PartialRetractIso T U, st.S ⊆ st'.S ∧ x₀ ∈ st'.S ∧
      ∀ (a : st.S) (ha : a.1 ∈ st'.S), st'.φ ⟨a.1, ha⟩ = st.φ a := by
  classical
  let S' : Finset CompleteUrysohn := insert x₀ (insert (T x₀) st.S)
  have hS' : ∀ x ∈ S', T x ∈ S' := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx1
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · rcases Finset.mem_insert.mp hx1 with rfl | hxS
      · rw [hTLip.idem x₀]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (st.hS x hxS))
  have hsub : st.S ⊆ S' := fun x hx ↦ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)
  let r' : S' → S' := fun z ↦ ⟨T z.1, hS' z.1 z.2⟩
  let p' : S' → ℝ := fun z ↦ retractDist T z.1
  have hrp' : IsRetractionTriple r' p' :=
    (isRetractionTriple_retractDist hTLip.lipschitz hTLip.idem).restrict (A := (S' : Set _)) hS'
  let X₀ : Set S' := {z : S' | z.1 ∈ st.S}
  have hX₀ : ∀ z ∈ X₀, r' z ∈ X₀ := fun z hz ↦ st.hS z.1 hz
  let i₀ : X₀ → CompleteUrysohn := fun z ↦ st.φ ⟨z.1, z.2⟩
  have hi₀ : Isometry i₀ := by
    rw [isometry_iff_dist_eq]
    intro z₁ z₂
    exact st.hφ_iso.dist_eq ⟨z₁.1, z₁.2⟩ ⟨z₂.1, z₂.2⟩
  obtain ⟨φ', hφ'_iso, hφ'_agr, hφ'_comm, hφ'_dist⟩ :=
    hU.exists_finite_extension S' X₀ r' p' hrp' hX₀ i₀ hi₀
      (fun z ↦ st.hφ_comm ⟨z.1, z.2⟩) (fun z ↦ st.hφ_dist ⟨z.1, z.2⟩)
  refine ⟨⟨S', hS', φ', hφ'_iso, hφ'_comm, hφ'_dist⟩, hsub, Finset.mem_insert_self _ _, ?_⟩
  intro a ha
  exact hφ'_agr ⟨⟨a.1, ha⟩, a.2⟩

/-- Backward back-and-forth step: adjoin `{y₀, U y₀}` to the range using `(UR)` for `T`. -/
private lemma extendRetractIsoBwd {T U : CompleteUrysohn → CompleteUrysohn}
    (hULip : IsLipschitzRetraction U) (hT : HasOnePointRetractionExt T)
    (st : PartialRetractIso T U) (y₀ : CompleteUrysohn) :
    ∃ st' : PartialRetractIso T U, st.S ⊆ st'.S ∧ (∃ a : st'.S, st'.φ a = y₀) ∧
      ∀ (a : st.S) (ha : a.1 ∈ st'.S), st'.φ ⟨a.1, ha⟩ = st.φ a := by
  classical
  let Z : Finset CompleteUrysohn := st.S.attach.image st.φ
  have hZ : ∀ z ∈ Z, U z ∈ Z := by
    intro z hz
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hz
    rw [st.hφ_comm a]
    exact Finset.mem_image.mpr ⟨⟨T a.1, st.hS a.1 a.2⟩, Finset.mem_attach _ _, rfl⟩
  let Y : Finset CompleteUrysohn := insert y₀ (insert (U y₀) Z)
  have hY : ∀ y ∈ Y, U y ∈ Y := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy1
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · rcases Finset.mem_insert.mp hy1 with rfl | hyZ
      · rw [hULip.idem y₀]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hZ y hyZ))
  have hZ_sub_Y : Z ⊆ Y := fun z hz ↦ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz)
  let rY : Y → Y := fun y ↦ ⟨U y.1, hY y.1 y.2⟩
  let pY : Y → ℝ := fun y ↦ retractDist U y.1
  have hrpY : IsRetractionTriple rY pY :=
    (isRetractionTriple_retractDist hULip.lipschitz hULip.idem).restrict (A := (Y : Set _)) hY
  let Y₀ : Set Y := {y : Y | y.1 ∈ Z}
  have hY₀ : ∀ y ∈ Y₀, rY y ∈ Y₀ := fun y hy ↦ hZ y.1 hy
  let preZ : ∀ z ∈ Z, st.S := fun z hz ↦ (Finset.mem_image.mp hz).choose
  have hpreZ : ∀ z (hz : z ∈ Z), st.φ (preZ z hz) = z := fun z hz ↦
    (Finset.mem_image.mp hz).choose_spec.2
  let inv₀ : Y₀ → CompleteUrysohn := fun y ↦ (preZ y.1 y.2).1
  have hinv₀_iso : Isometry inv₀ := by
    rw [isometry_iff_dist_eq]
    intro y₁ y₂
    have h := st.hφ_iso.dist_eq (preZ y₁.1 y₁.2) (preZ y₂.1 y₂.2)
    rw [hpreZ y₁.1 y₁.2, hpreZ y₂.1 y₂.2] at h
    exact h.symm
  have hinv₀_comm : ∀ y : Y₀, T (inv₀ y) = inv₀ ⟨rY y.1, hY₀ y.1 y.2⟩ := by
    intro y
    set a := preZ y.1 y.2
    set a' := preZ (U y.1) (hY₀ y.1 y.2)
    have hEq : st.φ ⟨T a.1, st.hS a.1 a.2⟩ = st.φ a' := by
      rw [← st.hφ_comm a, hpreZ y.1 y.2, hpreZ (U y.1) (hY₀ y.1 y.2)]
    exact congrArg Subtype.val (st.hφ_iso.injective hEq)
  have hinv₀_dist : ∀ y : Y₀, retractDist T (inv₀ y) = pY y.1 := by
    intro y
    change retractDist T (preZ y.1 y.2).1 = retractDist U y.1
    rw [← st.hφ_dist (preZ y.1 y.2), hpreZ y.1 y.2]
  obtain ⟨g, hg_iso, hg_agr, hg_comm, hg_dist⟩ :=
    hT.exists_finite_extension Y Y₀ rY pY hrpY hY₀ inv₀ hinv₀_iso hinv₀_comm hinv₀_dist
  let S' : Finset CompleteUrysohn := Y.attach.image g
  have hS' : ∀ x ∈ S', T x ∈ S' := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
    rw [hg_comm y]
    exact Finset.mem_image.mpr ⟨rY y, Finset.mem_attach _ _, rfl⟩
  let preY : S' → Y := fun x ↦ (Finset.mem_image.mp x.2).choose
  have hpreY : ∀ x : S', g (preY x) = x.1 := fun x ↦
    (Finset.mem_image.mp x.2).choose_spec.2
  let φ' : S' → CompleteUrysohn := fun x ↦ (preY x).1
  have hφ'_iso : Isometry φ' := by
    rw [isometry_iff_dist_eq]
    intro x₁ x₂
    have h := hg_iso.dist_eq (preY x₁) (preY x₂)
    rw [hpreY x₁, hpreY x₂] at h
    exact h.symm
  have hφ'_comm : ∀ x : S', U (φ' x) = φ' ⟨T x.1, hS' x.1 x.2⟩ := by
    intro x
    set y := preY x
    set y' := preY ⟨T x.1, hS' x.1 x.2⟩
    have hEq : g (rY y) = g y' := by
      rw [← hg_comm y, hpreY x, hpreY ⟨T x.1, hS' x.1 x.2⟩]
    exact congrArg Subtype.val (hg_iso.injective hEq)
  have hφ'_dist : ∀ x : S', retractDist U (φ' x) = retractDist T x.1 := by
    intro x
    change pY (preY x) = retractDist T x.1
    rw [← hg_dist (preY x), hpreY x]
  have hga_eq : ∀ a : st.S,
      g ⟨st.φ a, hZ_sub_Y (Finset.mem_image.mpr ⟨a, Finset.mem_attach _ _, rfl⟩)⟩ = a.1 := by
    intro a
    have hz : st.φ a ∈ Z := Finset.mem_image.mpr ⟨a, Finset.mem_attach _ _, rfl⟩
    have ha := hg_agr ⟨⟨st.φ a, hZ_sub_Y hz⟩, hz⟩
    change g _ = (preZ (st.φ a) hz).1 at ha
    rw [ha]
    exact congrArg Subtype.val (st.hφ_iso.injective (hpreZ (st.φ a) hz))
  have hsub : st.S ⊆ S' := by
    intro x hx
    let a : st.S := ⟨x, hx⟩
    let ya : Y := ⟨st.φ a, hZ_sub_Y (Finset.mem_image.mpr ⟨a, Finset.mem_attach _ _, rfl⟩)⟩
    have hgy : g ya = x := hga_eq a
    exact Finset.mem_image.mpr ⟨ya, Finset.mem_attach _ _, hgy⟩
  let y_0 : Y := ⟨y₀, Finset.mem_insert_self _ _⟩
  let x_0 : S' := ⟨g y_0, Finset.mem_image.mpr ⟨y_0, Finset.mem_attach _ _, rfl⟩⟩
  have hx_0 : φ' x_0 = y₀ := by
    have hEq : preY x_0 = y_0 := hg_iso.injective (hpreY x_0)
    exact congrArg Subtype.val hEq
  refine ⟨⟨S', hS', φ', hφ'_iso, hφ'_comm, hφ'_dist⟩, hsub, ⟨x_0, hx_0⟩, ?_⟩
  intro a ha
  let ya : Y := ⟨st.φ a, hZ_sub_Y (Finset.mem_image.mpr ⟨a, Finset.mem_attach _ _, rfl⟩)⟩
  have hEq : preY ⟨a.1, ha⟩ = ya := hg_iso.injective ((hpreY ⟨a.1, ha⟩).trans (hga_eq a).symm)
  exact congrArg Subtype.val hEq

/-- **Back-and-forth intertwining theorem**: if `T` and `U` are $1$-Lipschitz retractions on
`CompleteUrysohn` that both satisfy `HasOnePointRetractionExt`, then every isometric embedding
`i : A → CompleteUrysohn` from a finite `T`-invariant subset `A ⊆ CompleteUrysohn` intertwining
`(T, retractDist T)` with `(U, retractDist U)` extends to a surjective autoisometry
`I : CompleteUrysohn ≃ᵢ CompleteUrysohn` satisfying `I (T x) = U (I x)` and
`retractDist T x = retractDist U (I x)` for all `x : CompleteUrysohn`. -/
theorem exists_isometryEquiv_intertwine_of_hasOnePointRetractionExt
    {T U : CompleteUrysohn → CompleteUrysohn}
    (hTLip : IsLipschitzRetraction T) (hULip : IsLipschitzRetraction U)
    (hT : HasOnePointRetractionExt T) (hU : HasOnePointRetractionExt U)
    (A : Set CompleteUrysohn) (hAfin : A.Finite) (hA : ∀ x ∈ A, T x ∈ A)
    (i : A → CompleteUrysohn) (hi : Isometry i)
    (hcomm : ∀ x : A, i ⟨T x.1, hA x.1 x.2⟩ = U (i x))
    (hdist : ∀ x : A, retractDist T x.1 = retractDist U (i x)) :
    ∃ I : CompleteUrysohn ≃ᵢ CompleteUrysohn, (∀ x : A, I x.1 = i x) ∧
      (∀ x : CompleteUrysohn, I (T x) = U (I x)) ∧
      (∀ x : CompleteUrysohn, retractDist T x = retractDist U (I x)) := by
  classical
  let sU : ℕ → CompleteUrysohn := fun n ↦ CompleteUrysohn.coeRat ⟨n⟩
  have hsU : DenseRange sU := by
    refine CompleteUrysohn.denseRange_coeRat.mono ?_
    rintro _ ⟨⟨n⟩, rfl⟩
    exact ⟨n, rfl⟩
  let S₀ : Finset CompleteUrysohn := hAfin.toFinset
  have hS₀ : ∀ x ∈ S₀, T x ∈ S₀ := fun x hx ↦
    hAfin.mem_toFinset.mpr (hA x (hAfin.mem_toFinset.mp hx))
  let φ_init : S₀ → CompleteUrysohn := fun x ↦ i ⟨x.1, hAfin.mem_toFinset.mp x.2⟩
  have hφ_init_iso : Isometry φ_init := by
    rw [isometry_iff_dist_eq]
    intro x y
    exact hi.dist_eq ⟨x.1, hAfin.mem_toFinset.mp x.2⟩ ⟨y.1, hAfin.mem_toFinset.mp y.2⟩
  let st₀ : PartialRetractIso T U :=
    { S := S₀
      hS := hS₀
      φ := φ_init
      hφ_iso := hφ_init_iso
      hφ_comm := fun x ↦ (hcomm ⟨x.1, hAfin.mem_toFinset.mp x.2⟩).symm
      hφ_dist := fun x ↦ (hdist ⟨x.1, hAfin.mem_toFinset.mp x.2⟩).symm }
  have step_both : ∀ (st : PartialRetractIso T U) (n : ℕ),
      ∃ st' : PartialRetractIso T U, st.S ⊆ st'.S ∧ sU n ∈ st'.S ∧
        (∃ a : st'.S, st'.φ a = sU n) ∧
        ∀ (a : st.S) (ha : a.1 ∈ st'.S), st'.φ ⟨a.1, ha⟩ = st.φ a := by
    intro st n
    obtain ⟨st1, hsub1, he1, hagr1⟩ := extendRetractIsoFwd hTLip hU st (sU n)
    obtain ⟨st2, hsub2, he2, hagr2⟩ := extendRetractIsoBwd hULip hT st1 (sU n)
    refine ⟨st2, hsub1.trans hsub2, hsub2 he1, he2, fun a ha ↦ ?_⟩
    rw [hagr2 ⟨a.1, hsub1 a.2⟩ ha, hagr1 a (hsub1 a.2)]
  let chain : ℕ → PartialRetractIso T U :=
    Nat.rec st₀ (fun n st ↦ (step_both st n).choose)
  have hsub : ∀ n, (chain n).S ⊆ (chain (n + 1)).S :=
    fun n ↦ (step_both (chain n) n).choose_spec.1
  have hdom : ∀ n, sU n ∈ (chain (n + 1)).S :=
    fun n ↦ (step_both (chain n) n).choose_spec.2.1
  have hran : ∀ n, ∃ a : (chain (n + 1)).S, (chain (n + 1)).φ a = sU n :=
    fun n ↦ (step_both (chain n) n).choose_spec.2.2.1
  have hagr : ∀ (n : ℕ) (a : (chain n).S) (ha : a.1 ∈ (chain (n + 1)).S),
      (chain (n + 1)).φ ⟨a.1, ha⟩ = (chain n).φ a :=
    fun n ↦ (step_both (chain n) n).choose_spec.2.2.2
  have hmono : ∀ {m n : ℕ}, m ≤ n → (chain m).S ⊆ (chain n).S := by
    intro m n hmn
    induction hmn with
    | refl => exact Finset.Subset.rfl
    | @step k _ ih => exact ih.trans (hsub k)
  have hagr_le : ∀ {m n : ℕ} (hmn : m ≤ n) (a : (chain m).S) (ha : a.1 ∈ (chain n).S),
      (chain n).φ ⟨a.1, ha⟩ = (chain m).φ a := by
    intro m n hmn
    induction hmn with
    | refl => intro _ _; rfl
    | @step k hmk ih => intro a ha; rw [hagr k ⟨a.1, hmono hmk a.2⟩ ha, ih a (hmono hmk a.2)]
  let D : Set CompleteUrysohn := ⋃ n : ℕ, ((chain n).S : Set CompleteUrysohn)
  have hD_dense : Dense D := by
    refine hsU.mono ?_
    rintro _ ⟨n, rfl⟩
    exact Set.mem_iUnion.mpr ⟨n + 1, hdom n⟩
  have hD_inv : ∀ x ∈ D, T x ∈ D := by
    intro x hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨n, (chain n).hS x hn⟩
  let φ₀ : D → CompleteUrysohn := fun x ↦
    let n := (Set.mem_iUnion.mp x.2).choose
    (chain n).φ ⟨x.1, (Set.mem_iUnion.mp x.2).choose_spec⟩
  have hφ₀_eq : ∀ (n : ℕ) (a : (chain n).S),
      φ₀ ⟨a.1, Set.mem_iUnion.mpr ⟨n, a.2⟩⟩ = (chain n).φ a := by
    intro n a
    dsimp only [φ₀]
    set m := (Set.mem_iUnion.mp (Set.mem_iUnion.mpr ⟨n, a.2⟩ : a.1 ∈ D)).choose
    have hm := (Set.mem_iUnion.mp (Set.mem_iUnion.mpr ⟨n, a.2⟩ : a.1 ∈ D)).choose_spec
    rcases le_total m n with hmn | hnm
    · exact (hagr_le hmn ⟨a.1, hm⟩ a.2).symm
    · exact hagr_le hnm a hm
  have hφ₀_iso : Isometry φ₀ := by
    rw [isometry_iff_dist_eq]
    intro x y
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp x.2
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp y.2
    let k := max m n
    have hxk := hmono (le_max_left m n) hm
    have hyk := hmono (le_max_right m n) hn
    rw [show φ₀ x = (chain k).φ ⟨x.1, hxk⟩ from hφ₀_eq k ⟨x.1, hxk⟩,
      show φ₀ y = (chain k).φ ⟨y.1, hyk⟩ from hφ₀_eq k ⟨y.1, hyk⟩]
    exact (chain k).hφ_iso.dist_eq ⟨x.1, hxk⟩ ⟨y.1, hyk⟩
  obtain ⟨I_fun, hI_iso, hI_on_D⟩ := exists_isometry_extend_dense hD_dense φ₀ hφ₀_iso
  have hI_surj : Function.Surjective I_fun := by
    have hclosed : IsClosed (Set.range I_fun) := hI_iso.isClosedEmbedding.isClosed_range
    have hdense_ran : Dense (Set.range I_fun) := by
      refine hsU.mono ?_
      rintro _ ⟨n, rfl⟩
      obtain ⟨a, ha⟩ := hran n
      refine ⟨a.1, ?_⟩
      rw [hI_on_D ⟨a.1, Set.mem_iUnion.mpr ⟨n + 1, a.2⟩⟩, hφ₀_eq (n + 1) a, ha]
    rw [← Set.range_eq_univ, ← hclosed.closure_eq, hdense_ran.closure_eq]
  have hI_comm : ∀ x : CompleteUrysohn, I_fun (T x) = U (I_fun x) := by
    have heq : Set.EqOn (fun x ↦ I_fun (T x)) (fun x ↦ U (I_fun x)) D := by
      intro x hx
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
      have hTn : T x ∈ (chain n).S := (chain n).hS x hn
      change I_fun (T x) = U (I_fun x)
      rw [hI_on_D ⟨T x, hD_inv x hx⟩, hφ₀_eq n ⟨T x, hTn⟩,
        hI_on_D ⟨x, hx⟩, hφ₀_eq n ⟨x, hn⟩, (chain n).hφ_comm ⟨x, hn⟩]
    exact congrFun ((hI_iso.continuous.comp hTLip.continuous).ext_on hD_dense
      (hULip.continuous.comp hI_iso.continuous) heq)
  have hI_dist : ∀ x : CompleteUrysohn, retractDist T x = retractDist U (I_fun x) := by
    have heq : Set.EqOn (retractDist T) (fun x ↦ retractDist U (I_fun x)) D := by
      intro x hx
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
      change retractDist T x = retractDist U (I_fun x)
      rw [hI_on_D ⟨x, hx⟩, hφ₀_eq n ⟨x, hn⟩, (chain n).hφ_dist ⟨x, hn⟩]
    exact congrFun ((lipschitzWith_one_retractDist T).continuous.ext_on hD_dense
      ((lipschitzWith_one_retractDist U).continuous.comp hI_iso.continuous) heq)
  refine ⟨⟨Equiv.ofBijective I_fun ⟨hI_iso.injective, hI_surj⟩, hI_iso⟩, fun x ↦ ?_,
    hI_comm, hI_dist⟩
  have hxS₀ : x.1 ∈ S₀ := hAfin.mem_toFinset.mpr x.2
  change I_fun x.1 = i x
  rw [hI_on_D ⟨x.1, Set.mem_iUnion.mpr ⟨0, hxS₀⟩⟩, hφ₀_eq 0 ⟨x.1, hxS₀⟩]
  rfl

/-! ### Isometric Realization of Finite Retraction Triples -/

/-- Katětov distance profile `F x = p y + min (dist x y) (dist x (r y))` for attaching a new fixed
point `none` to `Option B` at exact distance `p y` from `y` when `0 < p y`. -/
private def attachFixedPointDist {B : Type*} [MetricSpace B] (r : B → B) (p : B → ℝ)
    (y : B) (x : B) : ℝ :=
  p y + min (dist x y) (dist x (r y))

private lemma attachFixedPointDist_pos {B : Type*} [MetricSpace B] {r : B → B} {p : B → ℝ}
    {y : B} (hy : 0 < p y) (x : B) : 0 < attachFixedPointDist r p y x := by
  have hmin : 0 ≤ min (dist x y) (dist x (r y)) := le_min dist_nonneg dist_nonneg
  dsimp only [attachFixedPointDist]
  linarith

private lemma attachFixedPointDist_self {B : Type*} [MetricSpace B] (r : B → B) (p : B → ℝ)
    (y : B) : attachFixedPointDist r p y y = p y := by
  simp [attachFixedPointDist, dist_nonneg]

private lemma attachFixedPointDist_sub_le {B : Type*} [MetricSpace B] (r : B → B) (p : B → ℝ)
    (y x₁ x₂ : B) :
    attachFixedPointDist r p y x₁ - attachFixedPointDist r p y x₂ ≤ dist x₁ x₂ := by
  dsimp only [attachFixedPointDist]
  rcases min_cases (dist x₂ y) (dist x₂ (r y)) with ⟨h2, _⟩ | ⟨h2, _⟩
  · linarith [min_le_left (dist x₁ y) (dist x₁ (r y)), dist_triangle x₁ x₂ y]
  · linarith [min_le_right (dist x₁ y) (dist x₁ (r y)), dist_triangle x₁ x₂ (r y)]

private lemma dist_le_add_attachFixedPointDist {B : Type*} [MetricSpace B] {r : B → B}
    {p : B → ℝ} (hrp : IsRetractionTriple r p) {y : B} (hy : 0 < p y) (x₁ x₂ : B) :
    dist x₁ x₂ ≤ attachFixedPointDist r p y x₁ + attachFixedPointDist r p y x₂ := by
  dsimp only [attachFixedPointDist]
  have h2p : dist y (r y) ≤ 2 * p y := hrp.dist_r_le_two_mul_p y
  rcases min_cases (dist x₁ y) (dist x₁ (r y)) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
    rcases min_cases (dist x₂ y) (dist x₂ (r y)) with ⟨h2, _⟩ | ⟨h2, _⟩
  · have ht := dist_triangle x₁ y x₂
    rw [dist_comm y x₂] at ht
    linarith
  · have ht1 := dist_triangle x₁ y (r y)
    have ht2 := dist_triangle x₁ (r y) x₂
    rw [dist_comm (r y) x₂] at ht2
    linarith
  · have ht1 := dist_triangle x₁ (r y) y
    have ht2 := dist_triangle x₁ y x₂
    rw [dist_comm (r y) y] at ht1
    rw [dist_comm y x₂] at ht2
    linarith
  · have ht := dist_triangle x₁ (r y) x₂
    rw [dist_comm (r y) x₂] at ht
    linarith

/-- Explicit metric on `Option B` attaching a single new fixed point `none` via
`attachFixedPointDist`. -/
private def attachFixedPointMetricFun {B : Type*} [MetricSpace B] {r : B → B} {p : B → ℝ}
    (hrp : IsRetractionTriple r p) {y : B} (hy : 0 < p y) : MetricFun (Option B) where
  d u v :=
    match u, v with
    | some x₁, some x₂ => dist x₁ x₂
    | some x, none => attachFixedPointDist r p y x
    | none, some x => attachFixedPointDist r p y x
    | none, none => 0
  dist_self u := by cases u <;> simp
  eq_of_dist_eq_zero {u v} h := by
    cases u with
    | none =>
      cases v with
      | none => rfl
      | some x => linarith [attachFixedPointDist_pos (r := r) hy x]
    | some x₁ =>
      cases v with
      | none => linarith [attachFixedPointDist_pos (r := r) hy x₁]
      | some x₂ => exact congrArg some (dist_eq_zero.mp h)
  dist_comm u v := by
    cases u <;> cases v <;> simp [dist_comm]
  dist_triangle u v w := by
    rcases u with _ | x₁ <;> rcases v with _ | x₂ <;> rcases w with _ | x₃ <;> dsimp only
    · linarith
    · linarith
    · linarith [attachFixedPointDist_pos (r := r) hy x₂]
    · have h := attachFixedPointDist_sub_le r p y x₃ x₂
      rw [dist_comm] at h
      linarith
    · linarith
    · exact dist_le_add_attachFixedPointDist hrp hy x₁ x₃
    · linarith [attachFixedPointDist_sub_le r p y x₁ x₂]
    · exact dist_triangle x₁ x₂ x₃

private lemma isTriple_attachFixedPoint {B : Type*} [MetricSpace B] {r : B → B} {p : B → ℝ}
    (hrp : IsRetractionTriple r p) {y : B} (hy : 0 < p y) :
    (attachFixedPointMetricFun hrp hy).IsTriple (Option.map r) (Option.elim · 0 p) where
  r_lip u v := by
    have hr_le : ∀ x : B, attachFixedPointDist r p y (r x) ≤ attachFixedPointDist r p y x := by
      intro x
      dsimp only [attachFixedPointDist]
      have hmin_r : min (dist (r x) y) (dist (r x) (r y)) ≤ dist (r x) (r y) := min_le_right _ _
      have h1 : dist (r x) (r y) ≤ dist x y := by simpa using hrp.r_lipschitz.dist_le_mul x y
      have h2 : dist (r x) (r y) ≤ dist x (r y) := by
        have h := hrp.r_lipschitz.dist_le_mul x (r y)
        rw [hrp.r_idem y] at h
        simpa using h
      linarith [le_min h1 h2]
    cases u <;> cases v
    · simp [attachFixedPointMetricFun]
    · exact hr_le _
    · exact hr_le _
    · simpa [attachFixedPointMetricFun] using hrp.r_lipschitz.dist_le_mul _ _
  r_idem u := by cases u <;> simp [hrp.r_idem]
  p_lip u v := by
    have hp_le : ∀ x : B, p x ≤ attachFixedPointDist r p y x := by
      intro x
      dsimp only [attachFixedPointDist]
      have h1 : p x - p y ≤ dist x y := by
        have h := hrp.p_lipschitz.dist_le_mul x y
        rw [Real.dist_eq, NNReal.coe_one, one_mul] at h
        exact (le_abs_self _).trans h
      have h2 : p x ≤ dist x (r y) := by
        have h := hrp.p_lipschitz.dist_le_mul x (r y)
        rw [Real.dist_eq, hrp.p_r_eq_zero y, sub_zero, abs_of_nonneg (hrp.p_nonneg x),
          NNReal.coe_one, one_mul] at h
        exact h
      rcases min_cases (dist x y) (dist x (r y)) with ⟨hm, _⟩ | ⟨hm, _⟩ <;> linarith
    cases u <;> cases v
    · simp [attachFixedPointMetricFun]
    · simp only [Option.elim_none, Option.elim_some, zero_sub, abs_neg,
        abs_of_nonneg (hrp.p_nonneg _)]
      exact hp_le _
    · simp only [Option.elim_some, Option.elim_none, sub_zero, abs_of_nonneg (hrp.p_nonneg _)]
      exact hp_le _
    · simpa [attachFixedPointMetricFun, Real.dist_eq] using hrp.p_lipschitz.dist_le_mul _ _
  p_nonneg u := by
    cases u
    · exact le_rfl
    · exact hrp.p_nonneg _
  p_zero_iff u := by
    cases u
    · simp
    · simp [hrp.p_eq_zero_iff]
  dist_r_le_two_mul_p u := by
    cases u
    · simp [attachFixedPointMetricFun]
    · exact hrp.dist_r_le_two_mul_p _

private lemma exists_fixedPoint_witnesses_of_list {B : Type u} [MetricSpace B] [Finite B]
    {r : B → B} {p : B → ℝ} (hrp : IsRetractionTriple r p) :
    ∀ L : List B, ∃ (X : Type u) (_ : MetricSpace X) (_ : Finite X)
      (r_X : X → X) (p_X : X → ℝ), IsRetractionTriple r_X p_X ∧
      ∃ e : B → X, Isometry e ∧ (∀ x : B, e (r x) = r_X (e x)) ∧
        (∀ x : B, p_X (e x) = p x) ∧
        (∀ y ∈ L, 0 < p y → ∃ w : X, r_X w = w ∧ dist (e y) w = p y)
  | [] =>
    ⟨B, inferInstance, inferInstance, r, p, hrp, id, isometry_id, fun _ ↦ rfl, fun _ ↦ rfl,
      fun _ hy ↦ absurd hy List.not_mem_nil⟩
  | y :: L => by
    obtain ⟨X', msX', finX', r', p', hrp', e', he'_iso, he'_comm, he'_p, hwit⟩ :=
      exists_fixedPoint_witnesses_of_list hrp L
    let _ : MetricSpace X' := msX'
    let _ : Finite X' := finX'
    by_cases hy : 0 < p y
    · have hy' : 0 < p' (e' y) := by rwa [he'_p y]
      let M := attachFixedPointMetricFun hrp' hy'
      let msOpt : MetricSpace (Option X') := M.toMetricSpace
      have hrpOpt : @IsRetractionTriple (Option X') msOpt (Option.map r') (Option.elim · 0 p') :=
        (M.isTriple_toMetricSpace_iff).mpr (isTriple_attachFixedPoint hrp' hy')
      refine ⟨Option X', msOpt, inferInstance, Option.map r', (Option.elim · 0 p'), hrpOpt,
        fun x ↦ some (e' x), ?_, fun x ↦ congrArg some (he'_comm x), fun x ↦ he'_p x, ?_⟩
      · let _ : MetricSpace (Option X') := msOpt
        rw [isometry_iff_dist_eq]
        intro x₁ x₂
        exact he'_iso.dist_eq x₁ x₂
      · intro z hz hz_pos
        rcases List.mem_cons.mp hz with rfl | hzL
        · refine ⟨none, rfl, ?_⟩
          change attachFixedPointDist r' p' (e' z) (e' z) = p z
          rw [attachFixedPointDist_self, he'_p z]
        · obtain ⟨w', hw'_fix, hw'_dist⟩ := hwit z hzL hz_pos
          exact ⟨some w', congrArg some hw'_fix, hw'_dist⟩
    · refine ⟨X', msX', finX', r', p', hrp', e', he'_iso, he'_comm, he'_p, ?_⟩
      intro z hz hz_pos
      rcases List.mem_cons.mp hz with rfl | hzL
      · exact absurd hz_pos hy
      · exact hwit z hzL hz_pos

/-- **Finite retraction triple realization**: every finite retraction triple `(B, r, p)` embeds
isometrically into a finite metric space `X` equipped with a $1$-Lipschitz retraction `R : X → X`
such that `e (r x) = R (e x)` and `retractDist R (e x) = p x` for all `x : B`. -/
theorem exists_retractDist_realization_of_finite_triple {B : Type u} [MetricSpace B] [Finite B]
    {r : B → B} {p : B → ℝ} (hrp : IsRetractionTriple r p) :
    ∃ (X : Type u) (_ : MetricSpace X) (_ : Finite X) (R : X → X),
      IsLipschitzRetraction R ∧
      ∃ e : B → X, Isometry e ∧ (∀ x : B, e (r x) = R (e x)) ∧
        (∀ x : B, retractDist R (e x) = p x) := by
  classical
  have : Fintype B := Fintype.ofFinite B
  obtain ⟨X, msX, finX, R, p_X, hrp_X, e, he_iso, he_comm, he_p, hwit⟩ :=
    exists_fixedPoint_witnesses_of_list hrp (Finset.univ : Finset B).toList
  let _ : MetricSpace X := msX
  refine ⟨X, msX, finX, R, hrp_X.isLipschitzRetraction, e, he_iso, he_comm, fun x ↦ ?_⟩
  apply le_antisymm
  · rcases eq_or_lt_of_le (hrp.p_nonneg x) with hp0 | hp_pos
    · have hrx : r x = x := (hrp.p_eq_zero_iff x).mp hp0.symm
      have hmem : e x ∈ Set.range R := ⟨e x, by rw [← he_comm x, hrx]⟩
      rw [← hp0, retractDist_eq_zero_of_mem_range hmem]
    · obtain ⟨w, hw_fix, hw_dist⟩ := hwit x (Finset.mem_toList.mpr (Finset.mem_univ x)) hp_pos
      calc retractDist R (e x) ≤ dist (e x) (R w) := retractDist_le_dist_apply R (e x) w
        _ = dist (e x) w := by rw [hw_fix]
        _ = p x := hw_dist
  · have hne : (Set.range R).Nonempty := ⟨R (e x), Set.mem_range_self (e x)⟩
    rw [retractDist_def, Metric.le_infDist hne]
    rintro _ ⟨u, rfl⟩
    have hlip := hrp_X.p_lipschitz.dist_le_mul (e x) (R u)
    rw [Real.dist_eq, hrp_X.p_r_eq_zero u, sub_zero, he_p x, abs_of_nonneg (hrp.p_nonneg x),
      NNReal.coe_one, one_mul] at hlip
    exact hlip

/-! ### Equivalence of `(UR)` with Universality and Ultrahomogeneity -/

private def invChainSet {X : Type*} (R : X → X) (s : ℕ → X) : ℕ → Set X
  | 0 => ∅
  | n + 1 => insert (s n) (insert (R (s n)) (invChainSet R s n))

private lemma invChainSet_finite {X : Type*} (R : X → X) (s : ℕ → X) :
    ∀ n : ℕ, (invChainSet R s n).Finite
  | 0 => Set.finite_empty
  | n + 1 => ((invChainSet_finite R s n).insert (R (s n))).insert (s n)

private lemma invChainSet_inv {X : Type*} {R : X → X} (hidem : ∀ x, R (R x) = R x) (s : ℕ → X) :
    ∀ (n : ℕ) {x : X}, x ∈ invChainSet R s n → R x ∈ invChainSet R s n
  | 0, _, hx => absurd hx (Set.notMem_empty _)
  | n + 1, _, hx => by
    rcases Set.mem_insert_iff.mp hx with rfl | hx1
    · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    · rcases Set.mem_insert_iff.mp hx1 with rfl | hxS
      · rw [hidem (s n)]; exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
      · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (invChainSet_inv hidem s n hxS))

private lemma invChainSet_sub {X : Type*} (R : X → X) (s : ℕ → X) (n : ℕ) :
    invChainSet R s n ⊆ invChainSet R s (n + 1) :=
  fun _ hx ↦ Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hx)

/-- Condition `(UR)` implies universality (`IsUniversalRetraction`) for any $1$-Lipschitz
retraction `U` on `CompleteUrysohn`. -/
theorem isUniversalRetraction_of_hasOnePointRetractionExt {U : CompleteUrysohn → CompleteUrysohn}
    (hULip : IsLipschitzRetraction U) (hU : HasOnePointRetractionExt U) :
    IsUniversalRetraction U := by
  classical
  refine ⟨hULip, fun X _ _ R hR ↦ ?_⟩
  rcases isEmpty_or_nonempty X with hEmpty | hNonempty
  · exact ⟨IsEmpty.elim hEmpty, by rw [isometry_iff_dist_eq]; intro x; exact hEmpty.elim x,
      fun x ↦ hEmpty.elim x, fun x ↦ hEmpty.elim x⟩
  obtain ⟨s, hs⟩ := TopologicalSpace.exists_dense_seq X
  have hS_mono : ∀ {m n : ℕ}, m ≤ n → invChainSet R s m ⊆ invChainSet R s n := by
    intro m n hmn
    induction hmn with
    | refl => exact Subset.rfl
    | @step k _ ih => exact ih.trans (invChainSet_sub R s k)
  let State (n : ℕ) :=
    {f : invChainSet R s n → CompleteUrysohn // Isometry f ∧
      (∀ x : invChainSet R s n, U (f x) = f ⟨R x.1, invChainSet_inv hR.idem s n x.2⟩) ∧
      (∀ x : invChainSet R s n, retractDist U (f x) = retractDist R x.1)}
  have hstep : ∀ (n : ℕ) (st : State n),
      ∃ st' : State (n + 1),
        ∀ x : invChainSet R s n, st'.1 ⟨x.1, invChainSet_sub R s n x.2⟩ = st.1 x := by
    intro n st
    have : Finite (invChainSet R s (n + 1)) := (invChainSet_finite R s (n + 1)).to_subtype
    let r_next : invChainSet R s (n + 1) → invChainSet R s (n + 1) :=
      fun z ↦ ⟨R z.1, invChainSet_inv hR.idem s (n + 1) z.2⟩
    let p_next : invChainSet R s (n + 1) → ℝ := fun z ↦ retractDist R z.1
    have hrp_next : IsRetractionTriple r_next p_next :=
      (isRetractionTriple_retractDist hR.lipschitz hR.idem).restrict
        (fun _ hz ↦ invChainSet_inv hR.idem s (n + 1) hz)
    let X₀ : Set (invChainSet R s (n + 1)) := {z | z.1 ∈ invChainSet R s n}
    have hX₀ : ∀ z ∈ X₀, r_next z ∈ X₀ := fun _ hz ↦ invChainSet_inv hR.idem s n hz
    let g₀ : X₀ → CompleteUrysohn := fun z ↦ st.1 ⟨z.1, z.2⟩
    have hg₀ : Isometry g₀ := by
      rw [isometry_iff_dist_eq]
      intro z₁ z₂
      exact st.2.1.dist_eq ⟨z₁.1, z₁.2⟩ ⟨z₂.1, z₂.2⟩
    obtain ⟨f', hf'_iso, hf'_agr, hf'_comm, hf'_dist⟩ :=
      hU.exists_finite_extension (invChainSet R s (n + 1)) X₀ r_next p_next hrp_next hX₀ g₀ hg₀
        (fun z ↦ st.2.2.1 ⟨z.1, z.2⟩) (fun z ↦ st.2.2.2 ⟨z.1, z.2⟩)
    exact ⟨⟨f', hf'_iso, hf'_comm, hf'_dist⟩,
      fun x ↦ hf'_agr ⟨⟨x.1, invChainSet_sub R s n x.2⟩, x.2⟩⟩
  let st₀ : State 0 :=
    ⟨fun x ↦ absurd x.2 (Set.notMem_empty _),
     by rw [isometry_iff_dist_eq]; intro x; exact absurd x.2 (Set.notMem_empty _),
     fun x ↦ absurd x.2 (Set.notMem_empty _),
     fun x ↦ absurd x.2 (Set.notMem_empty _)⟩
  let chain : (n : ℕ) → State n := Nat.rec st₀ (fun n st ↦ (hstep n st).choose)
  have hagr : ∀ (n : ℕ) (x : invChainSet R s n),
      (chain (n + 1)).1 ⟨x.1, invChainSet_sub R s n x.2⟩ = (chain n).1 x :=
    fun n ↦ (hstep n (chain n)).choose_spec
  have hagr_le : ∀ {m n : ℕ} (hmn : m ≤ n) (x : invChainSet R s m),
      (chain n).1 ⟨x.1, hS_mono hmn x.2⟩ = (chain m).1 x := by
    intro m n hmn
    induction hmn with
    | refl => intro _; rfl
    | @step k hmk ih => intro x; rw [hagr k ⟨x.1, hS_mono hmk x.2⟩, ih x]
  let D : Set X := ⋃ n : ℕ, invChainSet R s n
  have hD_dense : Dense D := by
    refine hs.mono ?_
    rintro _ ⟨n, rfl⟩
    exact Set.mem_iUnion.mpr ⟨n + 1, Set.mem_insert _ _⟩
  have hD_inv : ∀ x ∈ D, R x ∈ D := by
    intro x hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨n, invChainSet_inv hR.idem s n hn⟩
  let φ₀ : D → CompleteUrysohn := fun x ↦
    let n := (Set.mem_iUnion.mp x.2).choose
    (chain n).1 ⟨x.1, (Set.mem_iUnion.mp x.2).choose_spec⟩
  have hφ₀_eq : ∀ (n : ℕ) (x : invChainSet R s n),
      φ₀ ⟨x.1, Set.mem_iUnion.mpr ⟨n, x.2⟩⟩ = (chain n).1 x := by
    intro n x
    dsimp only [φ₀]
    set m := (Set.mem_iUnion.mp (Set.mem_iUnion.mpr ⟨n, x.2⟩ : x.1 ∈ D)).choose
    have hm := (Set.mem_iUnion.mp (Set.mem_iUnion.mpr ⟨n, x.2⟩ : x.1 ∈ D)).choose_spec
    rcases le_total m n with hmn | hnm
    · exact (hagr_le hmn ⟨x.1, hm⟩).symm
    · exact hagr_le hnm x
  have hφ₀_iso : Isometry φ₀ := by
    rw [isometry_iff_dist_eq]
    intro x y
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp x.2
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp y.2
    let k := max m n
    have hxk := hS_mono (le_max_left m n) hm
    have hyk := hS_mono (le_max_right m n) hn
    rw [show φ₀ x = (chain k).1 ⟨x.1, hxk⟩ from hφ₀_eq k ⟨x.1, hxk⟩,
      show φ₀ y = (chain k).1 ⟨y.1, hyk⟩ from hφ₀_eq k ⟨y.1, hyk⟩]
    exact (chain k).2.1.dist_eq ⟨x.1, hxk⟩ ⟨y.1, hyk⟩
  obtain ⟨i, hi_iso, hi_on_D⟩ := exists_isometry_extend_dense hD_dense φ₀ hφ₀_iso
  refine ⟨i, hi_iso, ?_, ?_⟩
  · have heq : Set.EqOn (fun x ↦ i (R x)) (fun x ↦ U (i x)) D := by
      intro x hx
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
      have hRn : R x ∈ invChainSet R s n := invChainSet_inv hR.idem s n hn
      change i (R x) = U (i x)
      rw [hi_on_D ⟨R x, hD_inv x hx⟩, hφ₀_eq n ⟨R x, hRn⟩,
        hi_on_D ⟨x, hx⟩, hφ₀_eq n ⟨x, hn⟩, (chain n).2.2.1 ⟨x, hn⟩]
    exact congrFun ((hi_iso.continuous.comp hR.continuous).ext_on hD_dense
      (hULip.continuous.comp hi_iso.continuous) heq)
  · have heq : Set.EqOn (retractDist R) (fun x ↦ retractDist U (i x)) D := by
      intro x hx
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
      change retractDist R x = retractDist U (i x)
      rw [hi_on_D ⟨x, hx⟩, hφ₀_eq n ⟨x, hn⟩, (chain n).2.2.2 ⟨x, hn⟩]
    exact congrFun ((lipschitzWith_one_retractDist R).continuous.ext_on hD_dense
      ((lipschitzWith_one_retractDist U).continuous.comp hi_iso.continuous) heq)

/-- Condition `(UR)` implies ultrahomogeneity (`IsUltrahomogeneousRetraction`) for any
$1$-Lipschitz retraction `U` on `CompleteUrysohn`. -/
theorem isUltrahomogeneousRetraction_of_hasOnePointRetractionExt {U : CompleteUrysohn →
    CompleteUrysohn}
    (hULip : IsLipschitzRetraction U) (hU : HasOnePointRetractionExt U) :
    IsUltrahomogeneousRetraction U :=
  isUltrahomogeneousRetraction_iff_forall_isometry.mpr
    ⟨hULip, fun A hAfin hA i hi hcomm hdist ↦
      exists_isometryEquiv_intertwine_of_hasOnePointRetractionExt
        hULip hULip hU hU A hAfin hA i hi hcomm hdist⟩

/-- Universality together with ultrahomogeneity implies the one-point retraction extension
property `(UR)`. -/
theorem hasOnePointRetractionExt_of_universal_and_ultrahomogeneous
    {U : CompleteUrysohn → CompleteUrysohn}
    (hUniv : IsUniversalRetraction U) (hUltra : IsUltrahomogeneousRetraction U) :
    HasOnePointRetractionExt U := by
  classical
  intro B _ _ A b _ _ r p hrp hA i hi hcomm hdist
  obtain ⟨X, msX, finX, R, hR, e, he_iso, he_comm, he_dist⟩ :=
    exists_retractDist_realization_of_finite_triple hrp
  let _ : MetricSpace X := msX
  let _ : Finite X := finX
  have : Countable X := Finite.to_countable
  obtain ⟨j₀, hj₀_iso, hj₀_comm, hj₀_dist⟩ := hUniv.exists_isometry X R hR
  let j : B → CompleteUrysohn := fun x ↦ j₀ (e x)
  have hj_iso : Isometry j := hj₀_iso.comp he_iso
  have hj_comm : ∀ x : B, U (j x) = j (r x) := fun x ↦ by
    dsimp only [j]
    rw [← hj₀_comm (e x), he_comm x]
  have hj_dist : ∀ x : B, retractDist U (j x) = p x := fun x ↦ by
    dsimp only [j]
    rw [← hj₀_dist (e x), he_dist x]
  let JA : Set CompleteUrysohn := j '' A
  have hJA_fin : JA.Finite := A.toFinite.image j
  have hJA_inv : ∀ z ∈ JA, U z ∈ JA := by
    rintro _ ⟨a, ha, rfl⟩
    rw [hj_comm a]
    exact ⟨r a, hA a ha, rfl⟩
  let preA : JA → A := fun z ↦ ⟨z.2.choose, z.2.choose_spec.1⟩
  have hpreA : ∀ z : JA, j (preA z).1 = z.1 := fun z ↦ z.2.choose_spec.2
  have hpreA_eq : ∀ a : A, preA ⟨j a.1, ⟨a.1, a.2, rfl⟩⟩ = a := fun a ↦
    Subtype.ext (hj_iso.injective (hpreA ⟨j a.1, ⟨a.1, a.2, rfl⟩⟩))
  let k : JA → CompleteUrysohn := fun z ↦ i (preA z)
  have hk_iso : Isometry k := by
    rw [isometry_iff_dist_eq]
    intro z₁ z₂
    rw [hi.dist_eq (preA z₁) (preA z₂), Subtype.dist_eq, ← hj_iso.dist_eq, hpreA z₁, hpreA z₂]
    rfl
  have hk_comm : ∀ z : JA, k ⟨U z.1, hJA_inv z.1 z.2⟩ = U (k z) := by
    intro z
    set a := preA z
    have hUz : U z.1 = j (r a.1) := by rw [← hpreA z, hj_comm a.1]
    have hmem : j (r a.1) ∈ JA := ⟨r a.1, hA a.1 a.2, rfl⟩
    have hsub : (⟨U z.1, hJA_inv z.1 z.2⟩ : JA) = ⟨j (r a.1), hmem⟩ := Subtype.ext hUz
    rw [hsub]
    change i (preA ⟨j (r a.1), hmem⟩) = U (i a)
    rw [hpreA_eq ⟨r a.1, hA a.1 a.2⟩, hcomm a]
  have hk_dist : ∀ z : JA, retractDist U z.1 = retractDist U (k z) := by
    intro z
    rw [← hpreA z, hj_dist (preA z).1, ← hdist (preA z)]
  obtain ⟨K, hK_ext, hK_comm, hK_dist⟩ :=
    (isUltrahomogeneousRetraction_iff_forall_isometry.mp hUltra).2
      JA hJA_fin hJA_inv k hk_iso hk_comm hk_dist
  refine ⟨fun x ↦ K (j x), K.isometry.comp hj_iso, fun a ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · dsimp only
    rw [hK_ext ⟨j a.1, ⟨a.1, a.2, rfl⟩⟩]
    change i (preA ⟨j a.1, ⟨a.1, a.2, rfl⟩⟩) = i a
    rw [hpreA_eq a]
  · dsimp only
    rw [← hK_comm (j x), hj_comm x]
  · dsimp only
    rw [← hK_dist (j x), hj_dist x]

/-- For a $1$-Lipschitz retraction `U : CompleteUrysohn → CompleteUrysohn`, condition `(UR)` holds
if and only if `U` is both universal and ultrahomogeneous. -/
theorem hasOnePointRetractionExt_iff_universal_and_ultrahomogeneous_of_isLipschitzRetraction
    {U : CompleteUrysohn → CompleteUrysohn} (hU : IsLipschitzRetraction U) :
    HasOnePointRetractionExt U ↔ IsUniversalRetraction U ∧ IsUltrahomogeneousRetraction U :=
  ⟨fun hExt ↦ ⟨isUniversalRetraction_of_hasOnePointRetractionExt hU hExt,
      isUltrahomogeneousRetraction_of_hasOnePointRetractionExt hU hExt⟩,
   fun ⟨hUniv, hUltra⟩ ↦ hasOnePointRetractionExt_of_universal_and_ultrahomogeneous hUniv hUltra⟩

/-- For any bundled $1$-Lipschitz retraction `U : LipschitzRetraction`, condition `(UR)` holds if
and only if `U` is both universal and ultrahomogeneous. -/
theorem hasOnePointRetractionExt_iff_universal_and_ultrahomogeneous (U : LipschitzRetraction) :
    HasOnePointRetractionExt U ↔ IsUniversalRetraction U ∧ IsUltrahomogeneousRetraction U :=
  hasOnePointRetractionExt_iff_universal_and_ultrahomogeneous_of_isLipschitzRetraction
    U.isLipschitzRetraction

/-- Membership in `UniversalRetractionSet` is equivalent to `HasOnePointRetractionExt`. -/
theorem mem_universalRetractionSet_iff_hasOnePointRetractionExt {U : LipschitzRetraction} :
    U ∈ UniversalRetractionSet ↔ HasOnePointRetractionExt U :=
  (hasOnePointRetractionExt_iff_universal_and_ultrahomogeneous U).symm

/-! ### Autoisometric Conjugation of Universal Ultrahomogeneous Retractions -/

/-- If a surjective autoisometry `I : CompleteUrysohn ≃ᵢ CompleteUrysohn` satisfies
`U (I x) = I (T x)` for all `x`, then `HasOnePointRetractionExt U` transfers to
`HasOnePointRetractionExt T`. -/
theorem hasOnePointRetractionExt_of_isometryEquiv_comm {U T : CompleteUrysohn → CompleteUrysohn}
    (hU : HasOnePointRetractionExt U) (I : CompleteUrysohn ≃ᵢ CompleteUrysohn)
    (hcommI : ∀ x : CompleteUrysohn, U (I x) = I (T x)) :
    HasOnePointRetractionExt T := by
  have hdistI : ∀ x : CompleteUrysohn, retractDist U (I x) = retractDist T x :=
    retractDist_isometry_conj I hcommI
  have hcomm_symm : ∀ y : CompleteUrysohn, T (I.symm y) = I.symm (U y) := by
    intro y
    apply I.injective
    rw [I.apply_symm_apply, ← hcommI (I.symm y), I.apply_symm_apply]
  intro B _ _ A b hb hB r p hrp hA J hJ_iso hJ_comm hJ_dist
  let j : A → CompleteUrysohn := fun a ↦ I (J a)
  have hj_iso : Isometry j := I.isometry.comp hJ_iso
  have hj_comm : ∀ a : A, U (j a) = j ⟨r a.1, hA a.1 a.2⟩ := fun a ↦ by
    dsimp only [j]
    rw [hcommI (J a), hJ_comm a]
  have hj_dist : ∀ a : A, retractDist U (j a) = p a.1 := fun a ↦ by
    dsimp only [j]
    rw [hdistI (J a), hJ_dist a]
  obtain ⟨j', hj'_iso, hj'_agr, hj'_comm, hj'_dist⟩ :=
    hU B A b hb hB r p hrp hA j hj_iso hj_comm hj_dist
  refine ⟨fun x ↦ I.symm (j' x), I.symm.isometry.comp hj'_iso, fun a ↦ ?_, fun x ↦ ?_,
    fun x ↦ ?_⟩
  · dsimp only
    rw [hj'_agr a, I.symm_apply_apply]
  · rw [hcomm_symm (j' x), hj'_comm x]
  · rw [← hdistI (I.symm (j' x)), I.apply_symm_apply, hj'_dist x]

/-- Equivalence `(ii) ↔ (iii)` for any maps `U, T : CompleteUrysohn → CompleteUrysohn`:
intertwining by a surjective autoisometry automatically preserves `retractDist`. -/
theorem exists_isometryEquiv_comm_and_retractDist_iff_exists_isometryEquiv_comm
    (U T : CompleteUrysohn → CompleteUrysohn) :
    (∃ I : CompleteUrysohn ≃ᵢ CompleteUrysohn,
      (∀ x : CompleteUrysohn, U (I x) = I (T x)) ∧
      (∀ x : CompleteUrysohn, retractDist T x = retractDist U (I x))) ↔
      ∃ I : CompleteUrysohn ≃ᵢ CompleteUrysohn, ∀ x : CompleteUrysohn, U (I x) = I (T x) :=
  ⟨fun ⟨I, hcomm, _⟩ ↦ ⟨I, hcomm⟩,
   fun ⟨I, hcomm⟩ ↦ ⟨I, hcomm, fun x ↦ (retractDist_isometry_conj I hcomm x).symm⟩⟩

/-- Unbundled equivalence `(i) ↔ (ii)` of the autoisometric conjugation theorem. -/
theorem universal_and_ultrahomogeneous_iff_exists_isometryEquiv_comm_and_retractDist
    {U T : CompleteUrysohn → CompleteUrysohn}
    (hUUniv : IsUniversalRetraction U) (hUUltra : IsUltrahomogeneousRetraction U)
    (hTLip : IsLipschitzRetraction T) :
    (IsUniversalRetraction T ∧ IsUltrahomogeneousRetraction T) ↔
      ∃ I : CompleteUrysohn ≃ᵢ CompleteUrysohn,
        (∀ x : CompleteUrysohn, U (I x) = I (T x)) ∧
        (∀ x : CompleteUrysohn, retractDist T x = retractDist U (I x)) := by
  have hU_ext : HasOnePointRetractionExt U :=
    hasOnePointRetractionExt_of_universal_and_ultrahomogeneous hUUniv hUUltra
  constructor
  · rintro ⟨hTUniv, hTUltra⟩
    have hT_ext : HasOnePointRetractionExt T :=
      hasOnePointRetractionExt_of_universal_and_ultrahomogeneous hTUniv hTUltra
    obtain ⟨I, _, hcomm, hdist⟩ :=
      exists_isometryEquiv_intertwine_of_hasOnePointRetractionExt
        hTLip hUUniv.1 hT_ext hU_ext ∅ Set.finite_empty
        (fun _ hx ↦ absurd hx (Set.notMem_empty _))
        (fun x ↦ absurd x.2 (Set.notMem_empty _))
        (by rw [isometry_iff_dist_eq]; intro x; exact absurd x.2 (Set.notMem_empty _))
        (fun x ↦ absurd x.2 (Set.notMem_empty _))
        (fun x ↦ absurd x.2 (Set.notMem_empty _))
    exact ⟨I, fun x ↦ (hcomm x).symm, hdist⟩
  · rintro ⟨I, hcomm, _⟩
    have hT_ext : HasOnePointRetractionExt T :=
      hasOnePointRetractionExt_of_isometryEquiv_comm hU_ext I hcomm
    exact (hasOnePointRetractionExt_iff_universal_and_ultrahomogeneous_of_isLipschitzRetraction
      hTLip).mp hT_ext

/-- **Autoisometric conjugation characterization** (unbundled form): given a universal and
ultrahomogeneous $1$-Lipschitz retraction `U` and any $1$-Lipschitz retraction `T` on
`CompleteUrysohn`, the following are equivalent:
1. `T` is universal and ultrahomogeneous;
2. `T` and `U` are intertwined by an autoisometry `I` preserving `retractDist`;
3. `T` and `U` are intertwined by an autoisometry `I` (`U ∘ I = I ∘ T`). -/
theorem universal_ultrahomogeneous_conjugation_tfae_of_isLipschitzRetraction
    {U T : CompleteUrysohn → CompleteUrysohn}
    (hUUniv : IsUniversalRetraction U) (hUUltra : IsUltrahomogeneousRetraction U)
    (hTLip : IsLipschitzRetraction T) :
    List.TFAE
      [ IsUniversalRetraction T ∧ IsUltrahomogeneousRetraction T,
        ∃ I : CompleteUrysohn ≃ᵢ CompleteUrysohn,
          (∀ x : CompleteUrysohn, U (I x) = I (T x)) ∧
          (∀ x : CompleteUrysohn, retractDist T x = retractDist U (I x)),
        ∃ I : CompleteUrysohn ≃ᵢ CompleteUrysohn,
          ∀ x : CompleteUrysohn, U (I x) = I (T x) ] := by
  rw [List.tfae_cons_cons]
  refine ⟨universal_and_ultrahomogeneous_iff_exists_isometryEquiv_comm_and_retractDist
    hUUniv hUUltra hTLip, ?_⟩
  rw [List.tfae_cons_cons]
  exact ⟨exists_isometryEquiv_comm_and_retractDist_iff_exists_isometryEquiv_comm U T,
    by simp [List.tfae_iff_pairwise]⟩

/-- **Autoisometric conjugation characterization** (bundled form): given
`U ∈ UniversalRetractionSet` and `T : LipschitzRetraction`, the following are equivalent:
1. `T ∈ UniversalRetractionSet`;
2. there exists `I : CompleteUrysohn ≃ᵢ CompleteUrysohn` with `U (I x) = I (T x)` and
   `retractDist T x = retractDist U (I x)` for all `x`;
3. there exists `I : CompleteUrysohn ≃ᵢ CompleteUrysohn` with `U (I x) = I (T x)` for all `x`. -/
theorem universal_ultrahomogeneous_conjugation_tfae
    {U : LipschitzRetraction} (hU : U ∈ UniversalRetractionSet) (T : LipschitzRetraction) :
    List.TFAE
      [ T ∈ UniversalRetractionSet,
        ∃ I : CompleteUrysohn ≃ᵢ CompleteUrysohn,
          (∀ x : CompleteUrysohn, U (I x) = I (T x)) ∧
          (∀ x : CompleteUrysohn, retractDist T x = retractDist U (I x)),
        ∃ I : CompleteUrysohn ≃ᵢ CompleteUrysohn,
          ∀ x : CompleteUrysohn, U (I x) = I (T x) ] :=
  universal_ultrahomogeneous_conjugation_tfae_of_isLipschitzRetraction
    hU.1 hU.2 T.isLipschitzRetraction

/-- Equivalence `(i) ↔ (ii)` of the conjugation theorem for `UniversalRetractionSet`. -/
theorem mem_universalRetractionSet_iff_exists_isometryEquiv_comm_and_retractDist
    {U : LipschitzRetraction} (hU : U ∈ UniversalRetractionSet) (T : LipschitzRetraction) :
    T ∈ UniversalRetractionSet ↔
      ∃ I : CompleteUrysohn ≃ᵢ CompleteUrysohn,
        (∀ x : CompleteUrysohn, U (I x) = I (T x)) ∧
        (∀ x : CompleteUrysohn, retractDist T x = retractDist U (I x)) :=
  universal_and_ultrahomogeneous_iff_exists_isometryEquiv_comm_and_retractDist
    hU.1 hU.2 T.isLipschitzRetraction

/-- Equivalence `(i) ↔ (iii)` of the conjugation theorem for `UniversalRetractionSet`. -/
theorem mem_universalRetractionSet_iff_exists_isometryEquiv_comm
    {U : LipschitzRetraction} (hU : U ∈ UniversalRetractionSet) (T : LipschitzRetraction) :
    T ∈ UniversalRetractionSet ↔
      ∃ I : CompleteUrysohn ≃ᵢ CompleteUrysohn, ∀ x : CompleteUrysohn, U (I x) = I (T x) :=
  (mem_universalRetractionSet_iff_exists_isometryEquiv_comm_and_retractDist hU T).trans
    (exists_isometryEquiv_comm_and_retractDist_iff_exists_isometryEquiv_comm U T)

/-- If a surjective isometry `I : X ≃ᵢ Y` satisfies `U (I x) = I (T x)` for all `x`, then
`I '' Set.range T = Set.range U`. -/
theorem image_range_eq_of_isometryEquiv_comm {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (I : X ≃ᵢ Y) {U : Y → Y} {T : X → X}
    (hcomm : ∀ x, U (I x) = I (T x)) :
    I '' Set.range T = Set.range U :=
  (range_eq_image_of_isometryEquiv_comm I hcomm).symm

/-- For continuous retractions `T : X → X` and `U : Y → Y` on metric spaces, equality of
`retractDist` along a surjective isometry `I : X ≃ᵢ Y` (`retractDist T x = retractDist U (I x)`)
alone implies `I '' Set.range T = Set.range U` via closedness of retracts. -/
theorem image_range_eq_of_retractDist_eq {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (I : X ≃ᵢ Y) {T : X → X} {U : Y → Y}
    (hTcont : Continuous T) (hTidem : ∀ x, T (T x) = T x)
    (hUcont : Continuous U) (hUidem : ∀ y, U (U y) = U y)
    (hdist : ∀ x : X, retractDist T x = retractDist U (I x)) :
    I '' Set.range T = Set.range U := by
  ext y
  obtain ⟨x, rfl⟩ := I.surjective y
  rw [(I.injective.mem_set_image : I x ∈ I '' Set.range T ↔ x ∈ Set.range T),
    ← retractDist_eq_zero_iff_mem_range hTcont hTidem x,
    ← retractDist_eq_zero_iff_mem_range hUcont hUidem (I x), hdist x]

/-- Every universal $1$-Lipschitz retraction `U : CompleteUrysohn → CompleteUrysohn` has unbounded
retract `Set.range U`. -/
theorem IsUniversalRetraction.not_isBounded_range {U : CompleteUrysohn → CompleteUrysohn}
    (hU : IsUniversalRetraction U) :
    ¬ Bornology.IsBounded (Set.range U) := by
  intro hbd
  obtain ⟨i, hi_iso, hi_comm, _⟩ := hU.2 CompleteUrysohn id isLipschitzRetraction_id
  have hsub : Set.range i ⊆ Set.range U := by
    rintro _ ⟨x, rfl⟩
    exact ⟨i x, (hi_comm x).symm⟩
  have hbd_i : Bornology.IsBounded (Set.range i) := hbd.subset hsub
  let x₀ : CompleteUrysohn := CompleteUrysohn.coeRat ⟨0⟩
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (i x₀)).mp hbd_i
  obtain ⟨y, hy⟩ := CompleteUrysohn.exists_dist_gt x₀ R
  have hmem : i y ∈ Metric.closedBall (i x₀) R := hR (Set.mem_range_self y)
  rw [Metric.mem_closedBall, dist_comm, hi_iso.dist_eq] at hmem
  linarith

/-- Every `U ∈ UniversalRetractionSet` has unbounded range `Set.range U`. -/
theorem not_isBounded_range_of_mem_universalRetractionSet {U : LipschitzRetraction}
    (hU : U ∈ UniversalRetractionSet) :
    ¬ Bornology.IsBounded (Set.range U) :=
  hU.1.not_isBounded_range

/-! ### Counterexample for Unconstrained Retraction Triples -/

/-- Literal unconstrained counterpart of `HasOnePointRetractionExt` replacing `IsRetractionTriple`
by `IsUnconstrainedRetractionTriple` (omitting `dist x (r x) ≤ 2 * p x`). As shown below, this
property fails for every $1$-Lipschitz retraction on `CompleteUrysohn`. -/
@[expose] def HasUnconstrainedOnePointRetractionExt
    (U : CompleteUrysohn → CompleteUrysohn) : Prop :=
  ∀ (B : Type) [MetricSpace B] [Finite B] (A : Set B) (b : B),
    b ∉ A → A ∪ {b} = Set.univ →
    ∀ (r : B → B) (p : B → ℝ), IsUnconstrainedRetractionTriple r p →
      ∀ (hA : ∀ a ∈ A, r a ∈ A) (i : A → CompleteUrysohn), Isometry i →
        (∀ a : A, U (i a) = i ⟨r a.1, hA a.1 a.2⟩) →
        (∀ a : A, retractDist U (i a) = p a.1) →
        ∃ i' : B → CompleteUrysohn, Isometry i' ∧ (∀ a : A, i' a.1 = i a) ∧
          (∀ x : B, U (i' x) = i' (r x)) ∧ (∀ x : B, retractDist U (i' x) = p x)

lemma hasUnconstrainedOnePointRetractionExt_def (U : CompleteUrysohn → CompleteUrysohn) :
    HasUnconstrainedOnePointRetractionExt U =
      ∀ (B : Type) [MetricSpace B] [Finite B] (A : Set B) (b : B),
        b ∉ A → A ∪ {b} = Set.univ →
        ∀ (r : B → B) (p : B → ℝ), IsUnconstrainedRetractionTriple r p →
          ∀ (hA : ∀ a ∈ A, r a ∈ A) (i : A → CompleteUrysohn), Isometry i →
            (∀ a : A, U (i a) = i ⟨r a.1, hA a.1 a.2⟩) →
            (∀ a : A, retractDist U (i a) = p a.1) →
            ∃ i' : B → CompleteUrysohn, Isometry i' ∧ (∀ a : A, i' a.1 = i a) ∧
              (∀ x : B, U (i' x) = i' (r x)) ∧ (∀ x : B, retractDist U (i' x) = p x) := rfl

@[simp, grind =]
lemma hasUnconstrainedOnePointRetractionExt_iff {U : CompleteUrysohn → CompleteUrysohn} :
    HasUnconstrainedOnePointRetractionExt U ↔
      ∀ (B : Type) [MetricSpace B] [Finite B] (A : Set B) (b : B),
        b ∉ A → A ∪ {b} = Set.univ →
        ∀ (r : B → B) (p : B → ℝ), IsUnconstrainedRetractionTriple r p →
          ∀ (hA : ∀ a ∈ A, r a ∈ A) (i : A → CompleteUrysohn), Isometry i →
            (∀ a : A, U (i a) = i ⟨r a.1, hA a.1 a.2⟩) →
            (∀ a : A, retractDist U (i a) = p a.1) →
            ∃ i' : B → CompleteUrysohn, Isometry i' ∧ (∀ a : A, i' a.1 = i a) ∧
              (∀ x : B, U (i' x) = i' (r x)) ∧ (∀ x : B, retractDist U (i' x) = p x) := Iff.rfl

/-- Two-point metric on `Bool` with `dist false true = 10`, used for the unconstrained retraction
triple counterexample. -/
private def erratumBoolMetricFun : MetricFun Bool where
  d x y := if x = y then 0 else 10
  dist_self x := by simp
  eq_of_dist_eq_zero {x y} h := by
    cases x <;> cases y
    · rfl
    · norm_num at h
    · norm_num at h
    · rfl
  dist_comm x y := by cases x <;> cases y <;> norm_num
  dist_triangle x y z := by cases x <;> cases y <;> cases z <;> norm_num

/-- **Counterexample to unconstrained `(UR)`** (unbundled form): on the two-point space `Bool`
with `dist false true = 10`, `A = {false}`, `b = true`, `r _ = false`, `p false = 0`, and
`p true = 1`, `(r, p)` satisfies `IsUnconstrainedRetractionTriple`, yet no $1$-Lipschitz retraction
`U` on `CompleteUrysohn` can extend `false ↦ U (CompleteUrysohn.coeRat ⟨0⟩)` to `Bool` while
preserving `U` and `retractDist U`. -/
theorem not_hasUnconstrainedOnePointRetractionExt_of_isLipschitzRetraction
    {U : CompleteUrysohn → CompleteUrysohn} (hU : IsLipschitzRetraction U) :
    ¬ HasUnconstrainedOnePointRetractionExt U := by
  intro hExt
  let msBool : MetricSpace Bool := erratumBoolMetricFun.toMetricSpace
  let _ : MetricSpace Bool := msBool
  let A : Set Bool := {false}
  let r : Bool → Bool := fun _ ↦ false
  let p : Bool → ℝ := fun x ↦ if x then 1 else 0
  have hrp : IsUnconstrainedRetractionTriple r p := by
    refine ⟨LipschitzWith.of_dist_le_mul fun x y ↦ ?_, fun _ ↦ rfl,
      LipschitzWith.of_dist_le_mul fun x y ↦ ?_, fun x ↦ ?_, ?_⟩
    · simp [r, dist_nonneg]
    · rw [Real.dist_eq, NNReal.coe_one, one_mul, MetricFun.toMetricSpace_dist]
      cases x <;> cases y <;> norm_num [p, erratumBoolMetricFun]
    · cases x <;> norm_num [p]
    · ext x; cases x <;> simp [r, p]
  have hb : true ∉ A := by simp [A]
  have hB : A ∪ {true} = Set.univ := by ext x; cases x <;> simp [A]
  have hA : ∀ a ∈ A, r a ∈ A := by simp [A, r]
  let y₀ : CompleteUrysohn := U (CompleteUrysohn.coeRat ⟨0⟩)
  let i : A → CompleteUrysohn := fun _ ↦ y₀
  have hi : Isometry i := by
    rw [isometry_iff_dist_eq]
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    simp only [A, Set.mem_singleton_iff] at hx hy
    subst hx hy
    simp [i]
  have hcomm : ∀ a : A, U (i a) = i ⟨r a.1, hA a.1 a.2⟩ := fun _ ↦ hU.idem _
  have hdist : ∀ a : A, retractDist U (i a) = p a.1 := by
    rintro ⟨x, hx⟩
    simp only [A, Set.mem_singleton_iff] at hx
    subst hx
    simp [i, y₀, p, retractDist_apply_self]
  obtain ⟨i', hi', _, hi'_comm, hi'_dist⟩ :=
    @hExt Bool msBool inferInstance A true hb hB r p hrp hA i hi hcomm hdist
  have hd10 : dist (i' true) (U (i' true)) = 10 := by
    rw [hi'_comm true]
    change dist (i' true) (i' false) = 10
    rw [hi'.dist_eq true false]
    rfl
  have hd_le : dist (i' true) (U (i' true)) ≤ 2 * retractDist U (i' true) :=
    dist_r_le_two_mul_retractDist hU.lipschitz hU.idem (i' true)
  have hp1 : retractDist U (i' true) = 1 := hi'_dist true
  linarith

/-- **Counterexample to unconstrained `(UR)`** (bundled form): no `U : LipschitzRetraction`
satisfies `HasUnconstrainedOnePointRetractionExt U`. -/
theorem not_hasUnconstrainedOnePointRetractionExt (U : LipschitzRetraction) :
    ¬ HasUnconstrainedOnePointRetractionExt U :=
  not_hasUnconstrainedOnePointRetractionExt_of_isLipschitzRetraction U.isLipschitzRetraction

end Papers.arxiv_2604_05813
