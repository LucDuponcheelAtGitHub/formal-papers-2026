module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Leproult, Maria Eulália Vares,
   "Critical oriented percolation enhanced along random supercritical horizontal lines",
   arXiv:2610.18312, https://arxiv.org/abs/2610.18312. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_18312.Model

import Mathlib.Algebra.Order.Floor.Ring

/-!
# Planar Path Splicing, Renormalized Lattice Geometry, and Region Overlap Bounds

Deterministic geometric foundations for the multi-scale renormalization scheme on the even
space-time lattice $\widetilde{\mathbb{Z}}^2_+$, formalized in Lean with standard axioms:

1. **Parameterized open oriented paths and planar splicing**: height-indexed open paths
   `IsOpenPathOn`, ambient-restricted paths `IsOpenPathInOn`, infinite paths
   `IsInfiniteOpenPathFrom`, equivalence bridges to `HasOrientedSitePath` / `HasOrientedSitePathIn`
   and infinite `orientedSiteCluster`, plus discrete planar crossing, splicing, and trapping.
2. **Renormalized lattice, transport boxes, corridors, ladders, and open vertices/edges**:
   slab height `slabHeight` ($\ell = 12L$), retained slabs `retainedSlab` ($\tau_n$), discarded
   runs `discardedRun` ($\kappa_n$), even column spacing `colSpacing` ($g$) and rounding
   `colRounding` ($\Delta = 10\beta - g$), floor heights `floorBottomHeight` ($h_n$) and
   `floorTopHeight` ($\tilde h_n$), vertex midpoints and regions (`vertexBottomMid`,
   `vertexTopMid`, `vertexRegion`), transport and truncated transport boxes (`transportBoxPos`,
   `transportBoxNeg`, `truncTransportBoxPos`, `truncTransportBoxNeg`, `transportBox`,
   `truncTransportBox`, `vertexTransportBox`, `vertexTruncTransportBox`, `doubleTransportEvent`),
   arrival intervals (`arrivalIntervalPos`, `arrivalIntervalNeg`, `arrivalInterval`), corridors and
   ladders (`corridorBox`, `ladderRail`, `ladderRung`, `ladderSet`, `ladderEvent`, `vertexLadder`),
   and renormalized openness (`renormVertexOpen`, `renormEdgeOpen`, `HasInfiniteRenormOpenPath`).
3. **Overlap and separation bounds for renormalization regions**: corridor regions
   `corridorRegion` ($D_{i,n}$), edge regions `edgeRegion` ($E^d_{i,n}$), and extended edge regions
   `extEdgeRegion` ($\widehat{E}^d_{i,n}$), together with pairwise disjointness of corridors,
   endpoint-only edge–corridor overlap, and finite-range disjointness of extended edge regions.

## Main declarations

- `Papers.arxiv_2610_18312.IsOpenPathOn`, `Papers.arxiv_2610_18312.IsOpenPathInOn`,
  `Papers.arxiv_2610_18312.IsInfiniteOpenPathFrom`,
  `Papers.arxiv_2610_18312.hasOrientedSitePath_iff_exists_isOpenPathOn`,
  `Papers.arxiv_2610_18312.hasOrientedSitePathIn_iff_exists_isOpenPathInOn`,
  `Papers.arxiv_2610_18312.infinite_orientedSiteCluster_of_isInfiniteOpenPathFrom`,
  `Papers.arxiv_2610_18312.planar_crossing_eq_and_splice`,
  `Papers.arxiv_2610_18312.planar_crossing_eq_and_splice_in`,
  `Papers.arxiv_2610_18312.planar_middle_path_meets`.
- `Papers.arxiv_2610_18312.slabHeight`, `Papers.arxiv_2610_18312.retainedSlab`,
  `Papers.arxiv_2610_18312.discardedRun`, `Papers.arxiv_2610_18312.colSpacing`,
  `Papers.arxiv_2610_18312.colRounding`, `Papers.arxiv_2610_18312.floorBottomHeight`,
  `Papers.arxiv_2610_18312.floorTopHeight`, `Papers.arxiv_2610_18312.vertexBottomMid`,
  `Papers.arxiv_2610_18312.vertexTopMid`, `Papers.arxiv_2610_18312.vertexRegion`,
  `Papers.arxiv_2610_18312.transportBox`, `Papers.arxiv_2610_18312.truncTransportBox`,
  `Papers.arxiv_2610_18312.vertexTransportBox`,
  `Papers.arxiv_2610_18312.vertexTruncTransportBox`,
  `Papers.arxiv_2610_18312.doubleTransportEvent`,
  `Papers.arxiv_2610_18312.vertCrossEvent_transportBox_subset_truncTransportBox`,
  `Papers.arxiv_2610_18312.arrivalInterval`, `Papers.arxiv_2610_18312.corridorBox`,
  `Papers.arxiv_2610_18312.ladderRail`, `Papers.arxiv_2610_18312.ladderRung`,
  `Papers.arxiv_2610_18312.ladderSet`, `Papers.arxiv_2610_18312.ladderEvent`,
  `Papers.arxiv_2610_18312.vertexLadder`, `Papers.arxiv_2610_18312.renormVertexOpen`,
  `Papers.arxiv_2610_18312.renormEdgeOpen`,
  `Papers.arxiv_2610_18312.HasInfiniteRenormOpenPath`.
- `Papers.arxiv_2610_18312.corridorRegion`, `Papers.arxiv_2610_18312.edgeRegion`,
  `Papers.arxiv_2610_18312.extEdgeRegion`,
  `Papers.arxiv_2610_18312.pairwise_disjoint_corridorRegion`,
  `Papers.arxiv_2610_18312.disjoint_edgeRegion_corridorRegion_of_ne`,
  `Papers.arxiv_2610_18312.disjoint_extEdgeRegion_of_sep`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2610.18312`):
- Lemma 7.1 (lines 836–873): `IsOpenPathOn`, `IsOpenPathInOn`,
  `IsInfiniteOpenPathFrom`, `hasOrientedSitePath_iff_exists_isOpenPathOn`,
  `hasOrientedSitePathIn_iff_exists_isOpenPathInOn`,
  `infinite_orientedSiteCluster_of_isInfiniteOpenPathFrom`, `planar_crossing_eq_and_splice`,
  `planar_crossing_eq_and_splice_in`, `planar_middle_path_meets`.
- Section 7.2.1, Equations (10)–(25), Definition 7.3
  (lines 909–1260): `slabHeight`, `retainedSlab`, `discardedRun`, `colSpacing`, `colRounding`,
  `floorBottomHeight`, `floorTopHeight`, `vertexBottomMid`, `vertexTopMid`, `vertexRegion`,
  `transportBoxPos`, `transportBoxNeg`, `truncTransportBoxPos`, `truncTransportBoxNeg`,
  `transportBox`, `truncTransportBox`, `vertexTransportBox`, `vertexTruncTransportBox`,
  `doubleTransportEvent`, `vertCrossEvent_transportBox_subset_truncTransportBox`,
  `arrivalIntervalPos`, `arrivalIntervalNeg`, `arrivalInterval`, `corridorBox`, `ladderRail`,
  `ladderRung`, `ladderSet`, `ladderEvent`, `vertexLadder`, `vertexLadder_subset_corridorBox`,
  `renormVertexOpen`, `renormEdgeOpen`, `HasInfiniteRenormOpenPath`.
- Lemma 7.8 (lines 1534–1626): `corridorRegion`, `edgeRegion`, `extEdgeRegion`,
  `pairwise_disjoint_corridorRegion`, `disjoint_edgeRegion_corridorRegion_of_ne`,
  `disjoint_extEdgeRegion_of_sep`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_18312

open ProbabilityTheory

/-! ### Section 1: Parameterized Open Oriented Paths and Planar Splicing -/

section PlanarPaths

/-- A height-parameterized open oriented path $\gamma : \mathbb{N} \to \mathbb{Z}$ on $[h_0, h_1]$
in configuration $\eta$: sites at heights in $[h_0, h_1]$ lie in $\widetilde{\mathbb{Z}}^2_+$,
consecutive steps move by $\pm 1$, and every site at height in $(h_0, h_1]$ is open. -/
@[expose]
def IsOpenPathOn (η : EvenLatticeSite → Bool) (h₀ h₁ : ℕ) (γ : ℕ → ℤ) : Prop :=
  h₀ ≤ h₁ ∧
    (∀ h ∈ Set.Icc h₀ h₁, Even (γ h + (h : ℤ))) ∧
    (∀ h, h₀ ≤ h → h < h₁ → γ (h + 1) = γ h + 1 ∨ γ (h + 1) = γ h - 1) ∧
    (∀ h, h₀ < h → h ≤ h₁ → ∀ hev : Even (γ h + (h : ℤ)), η ⟨(γ h, h), hev⟩ = true)

/-- Definitional expansion of `IsOpenPathOn`. -/
theorem isOpenPathOn_def (η : EvenLatticeSite → Bool) (h₀ h₁ : ℕ) (γ : ℕ → ℤ) :
    IsOpenPathOn η h₀ h₁ γ ↔
      h₀ ≤ h₁ ∧ (∀ h ∈ Set.Icc h₀ h₁, Even (γ h + (h : ℤ))) ∧
        (∀ h, h₀ ≤ h → h < h₁ → γ (h + 1) = γ h + 1 ∨ γ (h + 1) = γ h - 1) ∧
        (∀ h, h₀ < h → h ≤ h₁ → ∀ hev : Even (γ h + (h : ℤ)), η ⟨(γ h, h), hev⟩ = true) :=
  Iff.rfl

/-- Characterization of `IsOpenPathOn`. -/
@[simp]
theorem isOpenPathOn_iff {η : EvenLatticeSite → Bool} {h₀ h₁ : ℕ} {γ : ℕ → ℤ} :
    IsOpenPathOn η h₀ h₁ γ ↔
      h₀ ≤ h₁ ∧ (∀ h ∈ Set.Icc h₀ h₁, Even (γ h + (h : ℤ))) ∧
        (∀ h, h₀ ≤ h → h < h₁ → γ (h + 1) = γ h + 1 ∨ γ (h + 1) = γ h - 1) ∧
        (∀ h, h₀ < h → h ≤ h₁ → ∀ hev : Even (γ h + (h : ℤ)), η ⟨(γ h, h), hev⟩ = true) :=
  Iff.rfl

/-- A height-parameterized open oriented path on $[h_0, h_1]$ contained in $B$. -/
@[expose]
def IsOpenPathInOn (η : EvenLatticeSite → Bool) (B : Set EvenLatticeSite) (h₀ h₁ : ℕ)
    (γ : ℕ → ℤ) : Prop :=
  IsOpenPathOn η h₀ h₁ γ ∧
    ∀ h, h ∈ Set.Icc h₀ h₁ → ∀ hev : Even (γ h + (h : ℤ)), ⟨(γ h, h), hev⟩ ∈ B

/-- Definitional expansion of `IsOpenPathInOn`. -/
theorem isOpenPathInOn_def (η : EvenLatticeSite → Bool) (B : Set EvenLatticeSite) (h₀ h₁ : ℕ)
    (γ : ℕ → ℤ) :
    IsOpenPathInOn η B h₀ h₁ γ ↔
      IsOpenPathOn η h₀ h₁ γ ∧
        ∀ h, h ∈ Set.Icc h₀ h₁ → ∀ hev : Even (γ h + (h : ℤ)), ⟨(γ h, h), hev⟩ ∈ B :=
  Iff.rfl

/-- Characterization of `IsOpenPathInOn`. -/
@[simp]
theorem isOpenPathInOn_iff {η : EvenLatticeSite → Bool} {B : Set EvenLatticeSite} {h₀ h₁ : ℕ}
    {γ : ℕ → ℤ} :
    IsOpenPathInOn η B h₀ h₁ γ ↔
      IsOpenPathOn η h₀ h₁ γ ∧
        ∀ h, h ∈ Set.Icc h₀ h₁ → ∀ hev : Even (γ h + (h : ℤ)), ⟨(γ h, h), hev⟩ ∈ B :=
  Iff.rfl

/-- An infinite height-parameterized open oriented path starting at height $h_0$ in $\eta$. -/
@[expose]
def IsInfiniteOpenPathFrom (η : EvenLatticeSite → Bool) (h₀ : ℕ) (γ : ℕ → ℤ) : Prop :=
  (∀ h, h₀ ≤ h → Even (γ h + (h : ℤ))) ∧
    (∀ h, h₀ ≤ h → γ (h + 1) = γ h + 1 ∨ γ (h + 1) = γ h - 1) ∧
    (∀ h, h₀ < h → ∀ hev : Even (γ h + (h : ℤ)), η ⟨(γ h, h), hev⟩ = true)

/-- Definitional expansion of `IsInfiniteOpenPathFrom`. -/
theorem isInfiniteOpenPathFrom_def (η : EvenLatticeSite → Bool) (h₀ : ℕ) (γ : ℕ → ℤ) :
    IsInfiniteOpenPathFrom η h₀ γ ↔
      (∀ h, h₀ ≤ h → Even (γ h + (h : ℤ))) ∧
        (∀ h, h₀ ≤ h → γ (h + 1) = γ h + 1 ∨ γ (h + 1) = γ h - 1) ∧
        (∀ h, h₀ < h → ∀ hev : Even (γ h + (h : ℤ)), η ⟨(γ h, h), hev⟩ = true) :=
  Iff.rfl

/-- Characterization of `IsInfiniteOpenPathFrom`. -/
@[simp]
theorem isInfiniteOpenPathFrom_iff {η : EvenLatticeSite → Bool} {h₀ : ℕ} {γ : ℕ → ℤ} :
    IsInfiniteOpenPathFrom η h₀ γ ↔
      (∀ h, h₀ ≤ h → Even (γ h + (h : ℤ))) ∧
        (∀ h, h₀ ≤ h → γ (h + 1) = γ h + 1 ∨ γ (h + 1) = γ h - 1) ∧
        (∀ h, h₀ < h → ∀ hev : Even (γ h + (h : ℤ)), η ⟨(γ h, h), hev⟩ = true) :=
  Iff.rfl

/-- Restricting an `IsOpenPathOn` to any subinterval $[a, b] \subseteq [h_0, h_1]$. -/
theorem IsOpenPathOn.restrict {η : EvenLatticeSite → Bool} {h₀ h₁ a b : ℕ} {γ : ℕ → ℤ}
    (hγ : IsOpenPathOn η h₀ h₁ γ) (ha : h₀ ≤ a) (hab : a ≤ b) (hb : b ≤ h₁) :
    IsOpenPathOn η a b γ :=
  ⟨hab, fun h hh ↦ hγ.2.1 h ⟨ha.trans hh.1, hh.2.trans hb⟩,
    fun h h1 h2 ↦ hγ.2.2.1 h (ha.trans h1) (lt_of_lt_of_le h2 hb),
    fun h h1 h2 hev ↦ hγ.2.2.2 h (lt_of_le_of_lt ha h1) (h2.trans hb) hev⟩

/-- Restricting an `IsOpenPathInOn` to any subinterval $[a, b] \subseteq [h_0, h_1]$. -/
theorem IsOpenPathInOn.restrict {η : EvenLatticeSite → Bool} {B : Set EvenLatticeSite}
    {h₀ h₁ a b : ℕ} {γ : ℕ → ℤ} (hγ : IsOpenPathInOn η B h₀ h₁ γ)
    (ha : h₀ ≤ a) (hab : a ≤ b) (hb : b ≤ h₁) :
    IsOpenPathInOn η B a b γ :=
  ⟨hγ.1.restrict ha hab hb, fun h hh hev ↦ hγ.2 h ⟨ha.trans hh.1, hh.2.trans hb⟩ hev⟩

/-- Enlarging the ambient set $B$ preserves `IsOpenPathInOn`. -/
theorem IsOpenPathInOn.mono_set {η : EvenLatticeSite → Bool} {B B' : Set EvenLatticeSite}
    (hBB' : B ⊆ B') {h₀ h₁ : ℕ} {γ : ℕ → ℤ} (hγ : IsOpenPathInOn η B h₀ h₁ γ) :
    IsOpenPathInOn η B' h₀ h₁ γ :=
  ⟨hγ.1, fun h hh hev ↦ hBB' (hγ.2 h hh hev)⟩

/-- Monotonicity of `IsOpenPathOn` in the configuration $\eta$. -/
theorem IsOpenPathOn.mono_config {η η' : EvenLatticeSite → Bool} (hle : η ≤ η')
    {h₀ h₁ : ℕ} {γ : ℕ → ℤ} (hγ : IsOpenPathOn η h₀ h₁ γ) :
    IsOpenPathOn η' h₀ h₁ γ :=
  ⟨hγ.1, hγ.2.1, hγ.2.2.1, fun h h1 h2 hev ↦ Bool.le_iff_imp.mp (hle _) (hγ.2.2.2 h h1 h2 hev)⟩

/-- Restricting an `IsInfiniteOpenPathFrom` to any finite interval $[h_0, h_1]$. -/
theorem IsInfiniteOpenPathFrom.toIsOpenPathOn {η : EvenLatticeSite → Bool} {h₀ h₁ : ℕ}
    {γ : ℕ → ℤ} (hγ : IsInfiniteOpenPathFrom η h₀ γ) (hle : h₀ ≤ h₁) :
    IsOpenPathOn η h₀ h₁ γ :=
  ⟨hle, fun h hh ↦ hγ.1 h hh.1, fun h h1 _ ↦ hγ.2.1 h h1, fun h h1 _ hev ↦ hγ.2.2 h h1 hev⟩

private lemma hasOrientedSitePathIn_of_isOpenPathInOn_step {η : EvenLatticeSite → Bool}
    {B : Set EvenLatticeSite} {γ : ℕ → ℤ} :
    ∀ (d h₀ : ℕ), IsOpenPathInOn η B h₀ (h₀ + d) γ →
      ∀ (hev₀ : Even (γ h₀ + (h₀ : ℤ))) (hev₁ : Even (γ (h₀ + d) + ((h₀ + d : ℕ) : ℤ))),
        HasOrientedSitePathIn η B ⟨(γ h₀, h₀), hev₀⟩ ⟨(γ (h₀ + d), h₀ + d), hev₁⟩
  | 0, h₀, hγ, hev₀, hev₁ => by
      have heq : (⟨(γ h₀, h₀), hev₀⟩ : EvenLatticeSite) = ⟨(γ (h₀ + 0), h₀ + 0), hev₁⟩ := by
        ext <;> simp
      rw [← heq]; exact .refl (hγ.2 h₀ ⟨le_rfl, le_rfl⟩ hev₀)
  | d + 1, h₀, hγ, hev₀, hev₁ => by
      have hev_next := hγ.1.2.1 (h₀ + 1) ⟨Nat.le_succ _, by omega⟩
      have htail_in := hγ.restrict (Nat.le_succ h₀) (by omega)
        (by omega : (h₀ + 1) + d ≤ h₀ + (d + 1))
      have hev_end : Even (γ ((h₀ + 1) + d) + (((h₀ + 1) + d : ℕ) : ℤ)) := by
        simpa [Nat.add_assoc, Nat.add_comm 1 d] using hev₁
      have htail := hasOrientedSitePathIn_of_isOpenPathInOn_step d (h₀ + 1) htail_in
        hev_next hev_end
      have hend_eq : (⟨(γ ((h₀ + 1) + d), (h₀ + 1) + d), hev_end⟩ : EvenLatticeSite) =
          ⟨(γ (h₀ + (d + 1)), h₀ + (d + 1)), hev₁⟩ := by
        ext <;> simp [Nat.add_assoc, Nat.add_comm 1 d]
      rw [hend_eq] at htail
      exact .step (hγ.2 h₀ ⟨le_rfl, Nat.le_add_right _ _⟩ hev₀)
        ⟨rfl, hγ.1.2.2.1 h₀ le_rfl (by omega)⟩
        (hγ.1.2.2.2 (h₀ + 1) (Nat.lt_succ_self _) (by omega) hev_next) htail

/-- Equivalence between inductive ambient-restricted paths `HasOrientedSitePathIn` and
height-parameterized open paths `IsOpenPathInOn`. -/
theorem hasOrientedSitePathIn_iff_exists_isOpenPathInOn {η : EvenLatticeSite → Bool}
    {B : Set EvenLatticeSite} {a c : EvenLatticeSite} :
    HasOrientedSitePathIn η B a c ↔
      ∃ γ : ℕ → ℤ, IsOpenPathInOn η B a.1.2 c.1.2 γ ∧ γ a.1.2 = a.1.1 ∧ γ c.1.2 = c.1.1 := by
  refine ⟨fun hp ↦ ?_, fun ⟨γ, hγ, ha, hc⟩ ↦ ?_⟩
  · induction hp with
    | @refl z hz =>
      refine ⟨fun _ ↦ z.1.1, ⟨⟨le_rfl, fun h hh ↦ ?_, fun _ h1 h2 ↦ by omega,
        fun _ h1 h2 ↦ by omega⟩, fun h hh _ ↦ ?_⟩, rfl, rfl⟩
      · have hhz : h = z.1.2 := le_antisymm hh.2 hh.1; subst hhz; exact z.2
      · have hhz : h = z.1.2 := le_antisymm hh.2 hh.1; subst hhz; exact hz
    | @step z u w hz hs hu hr ih =>
      obtain ⟨γ, hγ, hγu, hγw⟩ := ih
      have hu2 : u.1.2 = z.1.2 + 1 := hs.snd_eq
      have huw : u.1.2 ≤ w.1.2 := hr.toHasOrientedSitePath.snd_le
      let γ' : ℕ → ℤ := fun h ↦ if h = z.1.2 then z.1.1 else γ h
      refine ⟨γ', ⟨⟨by omega, fun h ⟨hh1, hh2⟩ ↦ ?_, fun h h1 h2 ↦ ?_,
        fun h h1 h2 hev ↦ ?_⟩, fun h ⟨hh1, hh2⟩ hev ↦ ?_⟩, by simp [γ'], ?_⟩
      · dsimp [γ']; split_ifs with hhz
        · subst hhz; exact z.2
        · exact hγ.1.2.1 h ⟨by omega, hh2⟩
      · dsimp [γ']
        by_cases hhz : h = z.1.2
        · subst hhz
          have hne : z.1.2 + 1 ≠ z.1.2 := by omega
          simp only [↓reduceIte, hne]; rw [← hu2, hγu]; exact hs.2
        · have hne : h + 1 ≠ z.1.2 := by omega
          simp only [hhz, hne, ↓reduceIte]; exact hγ.1.2.2.1 h (by omega) h2
      · have hne : h ≠ z.1.2 := by omega
        have heq : (⟨(γ' h, h), hev⟩ : EvenLatticeSite) =
            ⟨(γ h, h), by simpa [γ', hne] using hev⟩ := by ext <;> simp [γ', hne]
        rw [heq]
        by_cases hhu : h = u.1.2
        · subst hhu
          have hu_eq : (⟨(γ u.1.2, u.1.2), by simpa [γ', hne] using hev⟩ : EvenLatticeSite) = u :=
            EvenLatticeSite.ext hγu rfl
          rwa [hu_eq]
        · exact hγ.1.2.2.2 h (by omega) h2 _
      · by_cases hhz : h = z.1.2
        · subst hhz
          have hz_eq : (⟨(γ' z.1.2, z.1.2), hev⟩ : EvenLatticeSite) = z := by ext <;> simp [γ']
          rwa [hz_eq]
        · have heq : (⟨(γ' h, h), hev⟩ : EvenLatticeSite) =
              ⟨(γ h, h), by simpa [γ', hhz] using hev⟩ := by ext <;> simp [γ', hhz]
          rw [heq]; exact hγ.2 h ⟨by omega, hh2⟩ _
      · have hne : w.1.2 ≠ z.1.2 := by omega
        simp [γ', hne, hγw]
  · let d : ℕ := c.1.2 - a.1.2
    have hd : a.1.2 + d = c.1.2 := Nat.add_sub_of_le hγ.1.1
    have hγ' : IsOpenPathInOn η B a.1.2 (a.1.2 + d) γ := hd ▸ hγ
    have hev₀ : Even (γ a.1.2 + (a.1.2 : ℤ)) := ha ▸ a.2
    have hev₁ : Even (γ (a.1.2 + d) + ((a.1.2 + d : ℕ) : ℤ)) := by rw [hd, hc]; exact c.2
    have hp := hasOrientedSitePathIn_of_isOpenPathInOn_step d a.1.2 hγ' hev₀ hev₁
    have ha_eq : (⟨(γ a.1.2, a.1.2), hev₀⟩ : EvenLatticeSite) = a := EvenLatticeSite.ext ha rfl
    have hc1 : γ (a.1.2 + d) = c.1.1 := by rw [hd, hc]
    have hc_eq : (⟨(γ (a.1.2 + d), a.1.2 + d), hev₁⟩ : EvenLatticeSite) = c :=
      EvenLatticeSite.ext hc1 hd
    rwa [ha_eq, hc_eq] at hp

/-- Equivalence between inductive oriented site paths `HasOrientedSitePath` and
height-parameterized open paths `IsOpenPathOn`. -/
theorem hasOrientedSitePath_iff_exists_isOpenPathOn {η : EvenLatticeSite → Bool}
    {a c : EvenLatticeSite} :
    HasOrientedSitePath η a c ↔
      ∃ γ : ℕ → ℤ, IsOpenPathOn η a.1.2 c.1.2 γ ∧ γ a.1.2 = a.1.1 ∧ γ c.1.2 = c.1.1 := by
  rw [← hasOrientedSitePathIn_univ_iff, hasOrientedSitePathIn_iff_exists_isOpenPathInOn]
  exact exists_congr fun γ ↦ ⟨fun ⟨h, ha, hc⟩ ↦ ⟨h.1, ha, hc⟩,
    fun ⟨h, ha, hc⟩ ↦ ⟨⟨h, fun _ _ _ ↦ Set.mem_univ _⟩, ha, hc⟩⟩

/-- An infinite height-parameterized open path starting at height $h_0$ witnesses that the forward
cluster `orientedSiteCluster η ⟨(γ h₀, h₀), hev₀⟩` is infinite. -/
theorem infinite_orientedSiteCluster_of_isInfiniteOpenPathFrom {η : EvenLatticeSite → Bool}
    {h₀ : ℕ} {γ : ℕ → ℤ} (hγ : IsInfiniteOpenPathFrom η h₀ γ)
    (hev₀ : Even (γ h₀ + (h₀ : ℤ))) :
    (orientedSiteCluster η ⟨(γ h₀, h₀), hev₀⟩).Infinite := by
  let f : ℕ → EvenLatticeSite := fun k ↦
    ⟨(γ (h₀ + k), h₀ + k), hγ.1 (h₀ + k) (Nat.le_add_right _ _)⟩
  have hf_inj : Function.Injective f := fun k₁ k₂ hk ↦ by
    have h2 := congrArg (fun z : EvenLatticeSite ↦ z.1.2) hk; dsimp [f] at h2; omega
  refine (Set.infinite_range_of_injective hf_inj).mono ?_
  rintro _ ⟨k, rfl⟩
  exact hasOrientedSitePath_iff_exists_isOpenPathOn.mpr
    ⟨γ, hγ.toIsOpenPathOn (Nat.le_add_right h₀ k), rfl, rfl⟩

private lemma even_sub_of_even_add {x y : ℤ} {h : ℕ} (hx : Even (x + (h : ℤ)))
    (hy : Even (y + (h : ℤ))) : Even (x - y) := by
  obtain ⟨k₁, hk₁⟩ := hx; obtain ⟨k₂, hk₂⟩ := hy; exact ⟨k₁ - k₂, by omega⟩

/-- Discrete planar intersection and path splicing: if two open oriented paths $\gamma_1, \gamma_2$
are defined on $[h, h']$ with $\gamma_1(h) \le \gamma_2(h)$ and $\gamma_2(h') \le \gamma_1(h')$,
then $s := \inf\{l \ge h \mid \gamma_2(l) \le \gamma_1(l)\}$ satisfies $h \le s \le h'$ and
$\gamma_1(s) = \gamma_2(s)$, and both spliced paths are open oriented paths. -/
theorem planar_crossing_eq_and_splice {η : EvenLatticeSite → Bool}
    {h₀₁ h₁₁ h₀₂ h₁₂ h h' : ℕ} {γ₁ γ₂ : ℕ → ℤ}
    (hγ₁ : IsOpenPathOn η h₀₁ h₁₁ γ₁) (hγ₂ : IsOpenPathOn η h₀₂ h₁₂ γ₂)
    (hh₀₁ : h₀₁ ≤ h) (hhh' : h ≤ h') (hh₁₁ : h' ≤ h₁₁) (hh₀₂ : h₀₂ ≤ h) (hh₁₂ : h' ≤ h₁₂)
    (hlo : γ₁ h ≤ γ₂ h) (hhi : γ₂ h' ≤ γ₁ h') :
    let s := sInf {l : ℕ | h ≤ l ∧ γ₂ l ≤ γ₁ l}
    h ≤ s ∧ s ≤ h' ∧ γ₁ s = γ₂ s ∧
      IsOpenPathOn η h₀₁ h₁₂ (fun l ↦ if l ≤ s then γ₁ l else γ₂ l) ∧
      IsOpenPathOn η h₀₂ h₁₁ (fun l ↦ if l ≤ s then γ₂ l else γ₁ l) := by
  intro s
  have hmem_h' : h' ∈ {l : ℕ | h ≤ l ∧ γ₂ l ≤ γ₁ l} := ⟨hhh', hhi⟩
  have hs_mem : s ∈ {l : ℕ | h ≤ l ∧ γ₂ l ≤ γ₁ l} := Nat.sInf_mem ⟨h', hmem_h'⟩
  have hs_le : s ≤ h' := Nat.sInf_le hmem_h'
  have hs_ge : h ≤ s := hs_mem.1
  have hs_eq : γ₁ s = γ₂ s := by
    rcases eq_or_lt_of_le hs_ge with hs_eq_h | hlt
    · rw [← hs_eq_h]; exact le_antisymm hlo (hs_eq_h ▸ hs_mem.2)
    · have hnot : s - 1 ∉ {l : ℕ | h ≤ l ∧ γ₂ l ≤ γ₁ l} := fun hm ↦ by
        have := Nat.sInf_le hm; omega
      have hlt_prev : γ₁ (s - 1) < γ₂ (s - 1) := by
        have : ¬ (h ≤ s - 1 ∧ γ₂ (s - 1) ≤ γ₁ (s - 1)) := hnot
        omega
      obtain ⟨k, hk⟩ := even_sub_of_even_add
        (hγ₁.2.1 (s - 1) ⟨by omega, by omega⟩) (hγ₂.2.1 (s - 1) ⟨by omega, by omega⟩)
      have hstep1 : γ₁ s = γ₁ (s - 1) + 1 ∨ γ₁ s = γ₁ (s - 1) - 1 := by
        have hstep := hγ₁.2.2.1 (s - 1) (by omega) (by omega)
        rwa [Nat.sub_add_cancel (by omega : 1 ≤ s)] at hstep
      have hstep2 : γ₂ s = γ₂ (s - 1) + 1 ∨ γ₂ s = γ₂ (s - 1) - 1 := by
        have hstep := hγ₂.2.2.1 (s - 1) (by omega) (by omega)
        rwa [Nat.sub_add_cancel (by omega : 1 ≤ s)] at hstep
      have hge := hs_mem.2
      rcases hstep1 with h1 | h1 <;> rcases hstep2 with h2 | h2 <;> omega
  have hsplice : ∀ {a₀ a₁ b₀ b₁ : ℕ} {α β : ℕ → ℤ},
      IsOpenPathOn η a₀ a₁ α → IsOpenPathOn η b₀ b₁ β →
      a₀ ≤ s → s ≤ a₁ → b₀ ≤ s → s ≤ b₁ → α s = β s →
      IsOpenPathOn η a₀ b₁ (fun l ↦ if l ≤ s then α l else β l) := by
    intro a₀ a₁ b₀ b₁ α β hα hβ ha₀ ha₁ hb₀ hb₁ heq_s
    refine ⟨by omega, fun l hl ↦ ?_, fun l hl1 hl2 ↦ ?_, fun l hl1 hl2 hev ↦ ?_⟩
    · dsimp only; split_ifs with hls
      · exact hα.2.1 l ⟨hl.1, hls.trans ha₁⟩
      · exact hβ.2.1 l ⟨by omega, hl.2⟩
    · dsimp only
      by_cases hls : l < s
      · have hls1 : l + 1 ≤ s := hls
        simp only [hls.le, hls1, ↓reduceIte]; exact hα.2.2.1 l hl1 (lt_of_lt_of_le hls ha₁)
      · by_cases hls_eq : l = s
        · rw [hls_eq]
          have hnot : ¬ (s + 1 ≤ s) := by omega
          simp only [le_rfl, hnot, ↓reduceIte, heq_s]; exact hβ.2.2.1 s hb₀ (hls_eq ▸ hl2)
        · have hnot1 : ¬ (l ≤ s) := by omega
          have hnot2 : ¬ (l + 1 ≤ s) := by omega
          simp only [hnot1, hnot2, ↓reduceIte]; exact hβ.2.2.1 l (by omega) hl2
    · by_cases hls : l ≤ s
      · have hcast : (⟨(if l ≤ s then α l else β l, l), hev⟩ : EvenLatticeSite) =
            ⟨(α l, l), by simpa [hls] using hev⟩ := by ext <;> simp [hls]
        rw [hcast]; exact hα.2.2.2 l hl1 (hls.trans ha₁) _
      · have hcast : (⟨(if l ≤ s then α l else β l, l), hev⟩ : EvenLatticeSite) =
            ⟨(β l, l), by simpa [hls] using hev⟩ := by ext <;> simp [hls]
        rw [hcast]; exact hβ.2.2.2 l (by omega) hl2 _
  exact ⟨hs_ge, hs_le, hs_eq,
    hsplice hγ₁ hγ₂ (hh₀₁.trans hs_ge) (hs_le.trans hh₁₁) (hh₀₂.trans hs_ge) (hs_le.trans hh₁₂)
      hs_eq,
    hsplice hγ₂ hγ₁ (hh₀₂.trans hs_ge) (hs_le.trans hh₁₂) (hh₀₁.trans hs_ge) (hs_le.trans hh₁₁)
      hs_eq.symm⟩

/-- Ambient-set version of `planar_crossing_eq_and_splice`: both spliced paths stay inside
$B_1 \cup B_2$. -/
theorem planar_crossing_eq_and_splice_in {η : EvenLatticeSite → Bool}
    {B₁ B₂ : Set EvenLatticeSite} {h₀₁ h₁₁ h₀₂ h₁₂ h h' : ℕ} {γ₁ γ₂ : ℕ → ℤ}
    (hγ₁ : IsOpenPathInOn η B₁ h₀₁ h₁₁ γ₁) (hγ₂ : IsOpenPathInOn η B₂ h₀₂ h₁₂ γ₂)
    (hh₀₁ : h₀₁ ≤ h) (hhh' : h ≤ h') (hh₁₁ : h' ≤ h₁₁) (hh₀₂ : h₀₂ ≤ h) (hh₁₂ : h' ≤ h₁₂)
    (hlo : γ₁ h ≤ γ₂ h) (hhi : γ₂ h' ≤ γ₁ h') :
    let s := sInf {l : ℕ | h ≤ l ∧ γ₂ l ≤ γ₁ l}
    h ≤ s ∧ s ≤ h' ∧ γ₁ s = γ₂ s ∧
      IsOpenPathInOn η (B₁ ∪ B₂) h₀₁ h₁₂ (fun l ↦ if l ≤ s then γ₁ l else γ₂ l) ∧
      IsOpenPathInOn η (B₁ ∪ B₂) h₀₂ h₁₁ (fun l ↦ if l ≤ s then γ₂ l else γ₁ l) := by
  intro s
  obtain ⟨h1, h2, h3, h4, h5⟩ :=
    planar_crossing_eq_and_splice hγ₁.1 hγ₂.1 hh₀₁ hhh' hh₁₁ hh₀₂ hh₁₂ hlo hhi
  refine ⟨h1, h2, h3, ⟨h4, fun l hl hev ↦ ?_⟩, ⟨h5, fun l hl hev ↦ ?_⟩⟩
  · by_cases hls : l ≤ s
    · left
      have hcast : (⟨(if l ≤ s then γ₁ l else γ₂ l, l), hev⟩ : EvenLatticeSite) =
          ⟨(γ₁ l, l), by simpa [hls] using hev⟩ := by ext <;> simp [hls]
      rw [hcast]; exact hγ₁.2 l ⟨hl.1, (hls.trans h2).trans hh₁₁⟩ _
    · right
      have hcast : (⟨(if l ≤ s then γ₁ l else γ₂ l, l), hev⟩ : EvenLatticeSite) =
          ⟨(γ₂ l, l), by simpa [hls] using hev⟩ := by ext <;> simp [hls]
      rw [hcast]; exact hγ₂.2 l ⟨by omega, hl.2⟩ _
  · by_cases hls : l ≤ s
    · right
      have hcast : (⟨(if l ≤ s then γ₂ l else γ₁ l, l), hev⟩ : EvenLatticeSite) =
          ⟨(γ₂ l, l), by simpa [hls] using hev⟩ := by ext <;> simp [hls]
      rw [hcast]; exact hγ₂.2 l ⟨hl.1, (hls.trans h2).trans hh₁₂⟩ _
    · left
      have hcast : (⟨(if l ≤ s then γ₂ l else γ₁ l, l), hev⟩ : EvenLatticeSite) =
          ⟨(γ₁ l, l), by simpa [hls] using hev⟩ := by ext <;> simp [hls]
      rw [hcast]; exact hγ₁.2 l ⟨by omega, hl.2⟩ _

/-- Discrete planar trapping lemma: if three open oriented paths $\gamma_1, \gamma_2, \pi$ are
defined on $[h, h']$ with $\gamma_1(h) < \pi(h) < \gamma_2(h)$ and $\gamma_1(h') = \gamma_2(h')$,
then $\pi$ meets $\gamma_1$ or $\gamma_2$ at some height $s \in (h, h']$. -/
theorem planar_middle_path_meets {η : EvenLatticeSite → Bool}
    {h₀₁ h₁₁ h₀₂ h₁₂ h₀π h₁π h h' : ℕ} {γ₁ γ₂ π : ℕ → ℤ}
    (hγ₁ : IsOpenPathOn η h₀₁ h₁₁ γ₁) (hγ₂ : IsOpenPathOn η h₀₂ h₁₂ γ₂)
    (hπ : IsOpenPathOn η h₀π h₁π π)
    (hh₀₁ : h₀₁ ≤ h) (hhh' : h ≤ h') (hh₁₁ : h' ≤ h₁₁)
    (hh₀₂ : h₀₂ ≤ h) (hh₁₂ : h' ≤ h₁₂)
    (hh₀π : h₀π ≤ h) (hh₁π : h' ≤ h₁π)
    (hlt₁ : γ₁ h < π h) (hlt₂ : π h < γ₂ h) (heq : γ₁ h' = γ₂ h') :
    ∃ s ∈ Set.Ioc h h', π s = γ₁ s ∨ π s = γ₂ s := by
  by_cases h1 : π h' ≤ γ₁ h'
  · obtain ⟨hs1, hs2, hseq, _, _⟩ :=
      planar_crossing_eq_and_splice hγ₁ hπ hh₀₁ hhh' hh₁₁ hh₀π hh₁π hlt₁.le h1
    exact ⟨_, ⟨lt_of_le_of_ne hs1 fun h0 ↦ by rw [← h0] at hseq; omega, hs2⟩, .inl hseq.symm⟩
  · obtain ⟨hs1, hs2, hseq, _, _⟩ :=
      planar_crossing_eq_and_splice hπ hγ₂ hh₀π hhh' hh₁π hh₀₂ hh₁₂ hlt₂.le (by omega)
    exact ⟨_, ⟨lt_of_le_of_ne hs1 fun h0 ↦ by rw [← h0] at hseq; omega, hs2⟩, .inr hseq⟩

end PlanarPaths

/-! ### Section 2: Renormalized Lattice, Transport Boxes, Corridors, and Ladders -/

section RenormLatticeDefs

/-- Slab height $\ell = 12L$ of each horizontal slab in the renormalization grid. -/
@[expose]
def slabHeight (L : ℕ) : ℕ := 12 * L

/-- Definitional expansion of `slabHeight`. -/
@[simp, grind =]
theorem slabHeight_def (L : ℕ) : slabHeight L = 12 * L := by rfl

/-- Index $\tau_n$ of the $n$-th retained slab (`X k = true`) for a slab-selection sequence
$X : \mathbb{N} \to \mathrm{Bool}$. -/
noncomputable def retainedSlab (X : ℕ → Bool) : ℕ → ℕ
  | 0 => sInf {k : ℕ | X k = true}
  | n + 1 => sInf {k : ℕ | retainedSlab X n < k ∧ X k = true}

/-- Definitional expansion of `retainedSlab` at `0`. -/
theorem retainedSlab_zero (X : ℕ → Bool) : retainedSlab X 0 = sInf {k : ℕ | X k = true} := by rfl

/-- Definitional expansion of `retainedSlab` at `n + 1`. -/
theorem retainedSlab_succ (X : ℕ → Bool) (n : ℕ) :
    retainedSlab X (n + 1) = sInf {k : ℕ | retainedSlab X n < k ∧ X k = true} := by rfl

/-- Length $\kappa_n$ of the run of discarded slabs immediately below $\tau_n$. -/
noncomputable def discardedRun (X : ℕ → Bool) : ℕ → ℕ
  | 0 => retainedSlab X 0
  | n + 1 => retainedSlab X (n + 1) - retainedSlab X n - 1

/-- Evaluation of `discardedRun` at `0`. -/
@[simp, grind =]
theorem discardedRun_zero (X : ℕ → Bool) : discardedRun X 0 = retainedSlab X 0 := by rfl

/-- Evaluation of `discardedRun` at `n + 1`. -/
@[simp, grind =]
theorem discardedRun_succ (X : ℕ → Bool) (n : ℕ) :
    discardedRun X (n + 1) = retainedSlab X (n + 1) - retainedSlab X n - 1 := by rfl

/-- When `X` has infinitely many `true` entries, `X (retainedSlab X n) = true` for all $n$. -/
theorem retainedSlab_eq_true {X : ℕ → Bool} (hX : {k : ℕ | X k = true}.Infinite) (n : ℕ) :
    X (retainedSlab X n) = true := by
  cases n with
  | zero => exact Nat.sInf_mem hX.nonempty
  | succ n =>
    obtain ⟨m, hm, hgt⟩ := hX.exists_gt (retainedSlab X n)
    exact (Nat.sInf_mem (⟨m, hgt, hm⟩ : {k : ℕ | retainedSlab X n < k ∧ X k = true}.Nonempty)).2

/-- When `X` has infinitely many `true` entries, $\tau_n < \tau_{n+1}$ for all $n$. -/
theorem retainedSlab_lt_succ {X : ℕ → Bool} (hX : {k : ℕ | X k = true}.Infinite) (n : ℕ) :
    retainedSlab X n < retainedSlab X (n + 1) := by
  obtain ⟨m, hm, hgt⟩ := hX.exists_gt (retainedSlab X n)
  exact (Nat.sInf_mem (⟨m, hgt, hm⟩ : {k : ℕ | retainedSlab X n < k ∧ X k = true}.Nonempty)).1

/-- When `X` has infinitely many `true` entries, `retainedSlab X` is strictly increasing. -/
theorem strictMono_retainedSlab {X : ℕ → Bool} (hX : {k : ℕ | X k = true}.Infinite) :
    StrictMono (retainedSlab X) :=
  strictMono_nat_of_lt_succ (retainedSlab_lt_succ hX)

/-- Every slab strictly below $\tau_0$ is discarded (`X k = false`). -/
theorem retainedSlab_zero_false_of_lt {X : ℕ → Bool} {k : ℕ} (hk : k < retainedSlab X 0) :
    X k = false := by
  by_contra h
  have hle : retainedSlab X 0 ≤ k := Nat.sInf_le (Bool.eq_true_of_not_eq_false h)
  omega

/-- Every slab strictly between $\tau_n$ and $\tau_{n+1}$ is discarded (`X k = false`). -/
theorem retainedSlab_false_of_lt {X : ℕ → Bool} {n k : ℕ}
    (h1 : retainedSlab X n < k) (h2 : k < retainedSlab X (n + 1)) :
    X k = false := by
  by_contra h
  have hle : retainedSlab X (n + 1) ≤ k := Nat.sInf_le ⟨h1, Bool.eq_true_of_not_eq_false h⟩
  omega

/-- Identity $\tau_{n+1} = \tau_n + \kappa_{n+1} + 1$. -/
theorem retainedSlab_succ_eq_add_discardedRun {X : ℕ → Bool}
    (hX : {k : ℕ | X k = true}.Infinite) (n : ℕ) :
    retainedSlab X (n + 1) = retainedSlab X n + discardedRun X (n + 1) + 1 := by
  have hlt := retainedSlab_lt_succ hX n; rw [discardedRun_succ]; omega

/-- Even column spacing $g = 2 \lfloor 5\beta \rfloor$, the largest even integer $\le 10\beta$. -/
noncomputable def colSpacing (β : ℝ) : ℤ := 2 * ⌊5 * β⌋

/-- Definitional expansion of `colSpacing`. -/
theorem colSpacing_def (β : ℝ) : colSpacing β = 2 * ⌊5 * β⌋ := by rfl

/-- `colSpacing β` is always even. -/
@[simp]
theorem even_colSpacing (β : ℝ) : Even (colSpacing β) := ⟨⌊5 * β⌋, by rw [colSpacing_def]; omega⟩

/-- Upper bound $(g : \mathbb{R}) \le 10\beta$. -/
theorem colSpacing_le (β : ℝ) : (colSpacing β : ℝ) ≤ 10 * β := by
  rw [colSpacing_def, Int.cast_mul, Int.cast_ofNat]; linarith [Int.floor_le (5 * β)]

/-- Lower bound $10\beta - 2 < (g : \mathbb{R})$. -/
theorem sub_two_lt_colSpacing (β : ℝ) : 10 * β - 2 < (colSpacing β : ℝ) := by
  rw [colSpacing_def, Int.cast_mul, Int.cast_ofNat]; linarith [Int.lt_floor_add_one (5 * β)]

/-- Column rounding error $\Delta = 10\beta - g \in [0, 2)$. -/
noncomputable def colRounding (β : ℝ) : ℝ := 10 * β - (colSpacing β : ℝ)

/-- Definitional expansion of `colRounding`. -/
theorem colRounding_def (β : ℝ) : colRounding β = 10 * β - (colSpacing β : ℝ) := by rfl

/-- Nonnegativity $0 \le \Delta$. -/
theorem colRounding_nonneg (β : ℝ) : 0 ≤ colRounding β := by
  rw [colRounding_def]; linarith [colSpacing_le β]

/-- Strict upper bound $\Delta < 2$. -/
theorem colRounding_lt_two (β : ℝ) : colRounding β < 2 := by
  rw [colRounding_def]; linarith [sub_two_lt_colSpacing β]

/-- Bottom height $h_n$ of floor $n$: $h_0 = 0$ and $h_{n+1} = (\tau_n + 1)\ell$. -/
noncomputable def floorBottomHeight (L : ℕ) (X : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => (retainedSlab X n + 1) * slabHeight L

/-- Evaluation of `floorBottomHeight` at `0`. -/
@[simp, grind =]
theorem floorBottomHeight_zero (L : ℕ) (X : ℕ → Bool) : floorBottomHeight L X 0 = 0 := by rfl

/-- Evaluation of `floorBottomHeight` at `n + 1`. -/
@[simp, grind =]
theorem floorBottomHeight_succ (L : ℕ) (X : ℕ → Bool) (n : ℕ) :
    floorBottomHeight L X (n + 1) = (retainedSlab X n + 1) * slabHeight L := by rfl

/-- Top height $\tilde h_n = \tau_n \ell$ of floor $n$. -/
noncomputable def floorTopHeight (L : ℕ) (X : ℕ → Bool) (n : ℕ) : ℕ :=
  retainedSlab X n * slabHeight L

/-- Definitional expansion of `floorTopHeight`. -/
@[simp, grind =]
theorem floorTopHeight_def (L : ℕ) (X : ℕ → Bool) (n : ℕ) :
    floorTopHeight L X n = retainedSlab X n * slabHeight L := by rfl

/-- Order $h_n \le \tilde h_n$ for every floor $n$. -/
theorem floorBottomHeight_le_floorTopHeight (L : ℕ) {X : ℕ → Bool}
    (hX : {k : ℕ | X k = true}.Infinite) (n : ℕ) :
    floorBottomHeight L X n ≤ floorTopHeight L X n := by
  cases n with
  | zero => simp
  | succ n => exact Nat.mul_le_mul_right _ (retainedSlab_lt_succ hX n)

/-- Height gap $\tilde h_n - h_n = \kappa_n \ell$. -/
theorem floorTopHeight_sub_floorBottomHeight (L : ℕ) (X : ℕ → Bool) (n : ℕ) :
    floorTopHeight L X n - floorBottomHeight L X n = discardedRun X n * slabHeight L := by
  cases n with
  | zero => simp
  | succ n =>
    simp only [floorTopHeight_def, floorBottomHeight_succ, discardedRun_succ, ← Nat.sub_mul,
      Nat.sub_add_eq]

/-- Additive form $\tilde h_n = h_n + \kappa_n \ell$. -/
theorem floorTopHeight_eq_floorBottomHeight_add (L : ℕ) {X : ℕ → Bool}
    (hX : {k : ℕ | X k = true}.Infinite) (n : ℕ) :
    floorTopHeight L X n = floorBottomHeight L X n + discardedRun X n * slabHeight L := by
  have h1 := floorBottomHeight_le_floorTopHeight L hX n
  have h2 := floorTopHeight_sub_floorBottomHeight L X n; omega

/-- Next floor bottom height $h_{n+1} = \tilde h_n + \ell$. -/
theorem floorBottomHeight_succ_eq_floorTopHeight_add (L : ℕ) (X : ℕ → Bool) (n : ℕ) :
    floorBottomHeight L X (n + 1) = floorTopHeight L X n + slabHeight L := by
  simp [floorBottomHeight_succ, floorTopHeight_def, Nat.add_mul]

/-- Bottom reference midpoint $z_{i,n} = (i g, h_n) \in \mathbb{R}^2$ of vertex $v = (i, n)$. -/
@[expose]
noncomputable def vertexBottomMid (β : ℝ) (L : ℕ) (X : ℕ → Bool) (v : EvenLatticeSite) : ℝ × ℝ :=
  (((v.1.1 * colSpacing β : ℤ) : ℝ), (floorBottomHeight L X v.1.2 : ℝ))

/-- Definitional expansion of `vertexBottomMid`. -/
theorem vertexBottomMid_def (β : ℝ) (L : ℕ) (X : ℕ → Bool) (v : EvenLatticeSite) :
    vertexBottomMid β L X v =
      (((v.1.1 * colSpacing β : ℤ) : ℝ), (floorBottomHeight L X v.1.2 : ℝ)) := by rfl

/-- First coordinate of `vertexBottomMid`. -/
@[simp, grind =]
theorem vertexBottomMid_fst (β : ℝ) (L : ℕ) (X : ℕ → Bool) (v : EvenLatticeSite) :
    (vertexBottomMid β L X v).1 = (v.1.1 : ℝ) * (colSpacing β : ℝ) := by simp [vertexBottomMid_def]

/-- Second coordinate of `vertexBottomMid`. -/
@[simp, grind =]
theorem vertexBottomMid_snd (β : ℝ) (L : ℕ) (X : ℕ → Bool) (v : EvenLatticeSite) :
    (vertexBottomMid β L X v).2 = (floorBottomHeight L X v.1.2 : ℝ) := by rfl

/-- Top reference midpoint $\tilde z_{i,n} = (i g, \tilde h_n) \in \mathbb{R}^2$ of $v = (i, n)$. -/
noncomputable def vertexTopMid (β : ℝ) (L : ℕ) (X : ℕ → Bool) (v : EvenLatticeSite) : ℝ × ℝ :=
  (((v.1.1 * colSpacing β : ℤ) : ℝ), (floorTopHeight L X v.1.2 : ℝ))

/-- Definitional expansion of `vertexTopMid`. -/
theorem vertexTopMid_def (β : ℝ) (L : ℕ) (X : ℕ → Bool) (v : EvenLatticeSite) :
    vertexTopMid β L X v =
      (((v.1.1 * colSpacing β : ℤ) : ℝ), (floorTopHeight L X v.1.2 : ℝ)) := by rfl

/-- First coordinate of `vertexTopMid`. -/
@[simp, grind =]
theorem vertexTopMid_fst (β : ℝ) (L : ℕ) (X : ℕ → Bool) (v : EvenLatticeSite) :
    (vertexTopMid β L X v).1 = (v.1.1 : ℝ) * (colSpacing β : ℝ) := by simp [vertexTopMid_def]

/-- Second coordinate of `vertexTopMid`. -/
@[simp, grind =]
theorem vertexTopMid_snd (β : ℝ) (L : ℕ) (X : ℕ → Bool) (v : EvenLatticeSite) :
    (vertexTopMid β L X v).2 = (floorTopHeight L X v.1.2 : ℝ) := by rfl

/-- Vertex region $V_{i,n} = (i g - 5\beta, h_n) + R((10\beta, 0), (0, \kappa_n \ell + 1))$. -/
noncomputable def vertexRegion (β : ℝ) (L : ℕ) (X : ℕ → Bool) (v : EvenLatticeSite) :
    Set EvenLatticeSite :=
  parallelogramBox ((vertexBottomMid β L X v).1 - 5 * β, (vertexBottomMid β L X v).2)
    (10 * β, 0) (0, ((discardedRun X v.1.2 * slabHeight L + 1 : ℕ) : ℝ))

/-- Definitional expansion of `vertexRegion`. -/
theorem vertexRegion_def (β : ℝ) (L : ℕ) (X : ℕ → Bool) (v : EvenLatticeSite) :
    vertexRegion β L X v =
      parallelogramBox ((vertexBottomMid β L X v).1 - 5 * β, (vertexBottomMid β L X v).2)
        (10 * β, 0) (0, ((discardedRun X v.1.2 * slabHeight L + 1 : ℕ) : ℝ)) := by rfl

/-- Rightward transport box $B^+(z) = z + (-5\beta, 0) + R((2\beta, 0), (18\beta, 18L))$. -/
def transportBoxPos (β : ℝ) (L : ℕ) (z : ℝ × ℝ) : Set EvenLatticeSite :=
  parallelogramBox (z.1 - 5 * β, z.2) (2 * β, 0) (18 * β, ((18 * L : ℕ) : ℝ))

/-- Definitional expansion of `transportBoxPos`. -/
theorem transportBoxPos_def (β : ℝ) (L : ℕ) (z : ℝ × ℝ) :
    transportBoxPos β L z =
      parallelogramBox (z.1 - 5 * β, z.2) (2 * β, 0) (18 * β, ((18 * L : ℕ) : ℝ)) := by rfl

/-- Leftward transport box $B^-(z) = z + (3\beta, 0) + R((2\beta, 0), (-18\beta, 18L))$. -/
def transportBoxNeg (β : ℝ) (L : ℕ) (z : ℝ × ℝ) : Set EvenLatticeSite :=
  parallelogramBox (z.1 + 3 * β, z.2) (2 * β, 0) (-(18 * β), ((18 * L : ℕ) : ℝ))

/-- Definitional expansion of `transportBoxNeg`. -/
theorem transportBoxNeg_def (β : ℝ) (L : ℕ) (z : ℝ × ℝ) :
    transportBoxNeg β L z =
      parallelogramBox (z.1 + 3 * β, z.2) (2 * β, 0) (-(18 * β), ((18 * L : ℕ) : ℝ)) := by rfl

/-- Truncated rightward box $B^{+, t}(z) = z + (-5\beta, 0) + R((2\beta, 0), (6\beta, 6L))$. -/
def truncTransportBoxPos (β : ℝ) (L : ℕ) (z : ℝ × ℝ) : Set EvenLatticeSite :=
  parallelogramBox (z.1 - 5 * β, z.2) (2 * β, 0) (6 * β, ((6 * L : ℕ) : ℝ))

/-- Definitional expansion of `truncTransportBoxPos`. -/
theorem truncTransportBoxPos_def (β : ℝ) (L : ℕ) (z : ℝ × ℝ) :
    truncTransportBoxPos β L z =
      parallelogramBox (z.1 - 5 * β, z.2) (2 * β, 0) (6 * β, ((6 * L : ℕ) : ℝ)) := by rfl

/-- Truncated leftward box $B^{-, t}(z) = z + (3\beta, 0) + R((2\beta, 0), (-6\beta, 6L))$. -/
def truncTransportBoxNeg (β : ℝ) (L : ℕ) (z : ℝ × ℝ) : Set EvenLatticeSite :=
  parallelogramBox (z.1 + 3 * β, z.2) (2 * β, 0) (-(6 * β), ((6 * L : ℕ) : ℝ))

/-- Definitional expansion of `truncTransportBoxNeg`. -/
theorem truncTransportBoxNeg_def (β : ℝ) (L : ℕ) (z : ℝ × ℝ) :
    truncTransportBoxNeg β L z =
      parallelogramBox (z.1 + 3 * β, z.2) (2 * β, 0) (-(6 * β), ((6 * L : ℕ) : ℝ)) := by rfl

/-- Direction-indexed transport box $B^d(z)$ (`true` for $+$, `false` for $-$). -/
def transportBox (β : ℝ) (L : ℕ) (d : Bool) (z : ℝ × ℝ) : Set EvenLatticeSite :=
  if d then transportBoxPos β L z else transportBoxNeg β L z

/-- Definitional expansion of `transportBox`. -/
theorem transportBox_def (β : ℝ) (L : ℕ) (d : Bool) (z : ℝ × ℝ) :
    transportBox β L d z = if d then transportBoxPos β L z else transportBoxNeg β L z := by rfl

/-- Evaluation of `transportBox` in direction `true`. -/
@[simp, grind =]
theorem transportBox_true (β : ℝ) (L : ℕ) (z : ℝ × ℝ) :
    transportBox β L true z = transportBoxPos β L z := by rfl

/-- Evaluation of `transportBox` in direction `false`. -/
@[simp, grind =]
theorem transportBox_false (β : ℝ) (L : ℕ) (z : ℝ × ℝ) :
    transportBox β L false z = transportBoxNeg β L z := by rfl

/-- Direction-indexed truncated transport box $B^{d, t}(z)$ (`true` for $+$, `false` for $-$). -/
def truncTransportBox (β : ℝ) (L : ℕ) (d : Bool) (z : ℝ × ℝ) : Set EvenLatticeSite :=
  if d then truncTransportBoxPos β L z else truncTransportBoxNeg β L z

/-- Definitional expansion of `truncTransportBox`. -/
theorem truncTransportBox_def (β : ℝ) (L : ℕ) (d : Bool) (z : ℝ × ℝ) :
    truncTransportBox β L d z =
      if d then truncTransportBoxPos β L z else truncTransportBoxNeg β L z := by rfl

/-- Evaluation of `truncTransportBox` in direction `true`. -/
@[simp, grind =]
theorem truncTransportBox_true (β : ℝ) (L : ℕ) (z : ℝ × ℝ) :
    truncTransportBox β L true z = truncTransportBoxPos β L z := by rfl

/-- Evaluation of `truncTransportBox` in direction `false`. -/
@[simp, grind =]
theorem truncTransportBox_false (β : ℝ) (L : ℕ) (z : ℝ × ℝ) :
    truncTransportBox β L false z = truncTransportBoxNeg β L z := by rfl

/-- Vertex-indexed transport box $B^d_{i,n} = B^d(\tilde z_{i,n})$. -/
noncomputable def vertexTransportBox (β : ℝ) (L : ℕ) (X : ℕ → Bool) (d : Bool)
    (v : EvenLatticeSite) : Set EvenLatticeSite :=
  transportBox β L d (vertexTopMid β L X v)

/-- Definitional expansion of `vertexTransportBox`. -/
@[simp, grind =]
theorem vertexTransportBox_def (β : ℝ) (L : ℕ) (X : ℕ → Bool) (d : Bool) (v : EvenLatticeSite) :
    vertexTransportBox β L X d v = transportBox β L d (vertexTopMid β L X v) := by rfl

/-- Vertex-indexed truncated transport box $B^{d, t}_{i,n} = B^{d, t}(\tilde z_{i,n})$. -/
noncomputable def vertexTruncTransportBox (β : ℝ) (L : ℕ) (X : ℕ → Bool) (d : Bool)
    (v : EvenLatticeSite) : Set EvenLatticeSite :=
  truncTransportBox β L d (vertexTopMid β L X v)

/-- Definitional expansion of `vertexTruncTransportBox`. -/
@[simp, grind =]
theorem vertexTruncTransportBox_def (β : ℝ) (L : ℕ) (X : ℕ → Bool) (d : Bool)
    (v : EvenLatticeSite) :
    vertexTruncTransportBox β L X d v = truncTransportBox β L d (vertexTopMid β L X v) := by rfl

/-- Double-transport event $C^{\upuparrows}(z) = C^\uparrow(B^+(z)) \cap C^\uparrow(B^-(z))$. -/
def doubleTransportEvent (β : ℝ) (L : ℕ) (z : ℝ × ℝ) : Set (EvenLatticeSite → Bool) :=
  vertCrossEvent (transportBoxPos β L z) ∩ vertCrossEvent (transportBoxNeg β L z)

/-- Definitional expansion of `doubleTransportEvent`. -/
theorem doubleTransportEvent_def (β : ℝ) (L : ℕ) (z : ℝ × ℝ) :
    doubleTransportEvent β L z =
      vertCrossEvent (transportBoxPos β L z) ∩ vertCrossEvent (transportBoxNeg β L z) := by rfl

/-- Membership characterization of `doubleTransportEvent`. -/
@[simp, grind =]
theorem mem_doubleTransportEvent_iff {β : ℝ} {L : ℕ} {z : ℝ × ℝ} {η : EvenLatticeSite → Bool} :
    η ∈ doubleTransportEvent β L z ↔
      η ∈ vertCrossEvent (transportBoxPos β L z) ∧ η ∈ vertCrossEvent (transportBoxNeg β L z) :=
  Iff.rfl

/-- Every truncated transport box is a subset of the corresponding full transport box. -/
theorem truncTransportBox_subset_transportBox (β : ℝ) (L : ℕ) (d : Bool) (z : ℝ × ℝ) :
    truncTransportBox β L d z ⊆ transportBox β L d z := by
  intro w hw
  cases d <;> simp only [truncTransportBox_true, truncTransportBox_false,
    transportBox_true, transportBox_false, truncTransportBoxPos_def, truncTransportBoxNeg_def,
    transportBoxPos_def, transportBoxNeg_def, mem_parallelogramBox_iff] at hw ⊢ <;>
  · obtain ⟨s, hs, t, ⟨ht0, ht1⟩, hw1, hw2⟩ := hw
    refine ⟨s, hs, t / 3, ⟨by linarith, by linarith⟩, by linarith, ?_⟩
    push_cast at hw2 ⊢; linarith

/-- Every site of `transportBox β L d z` with time coordinate strictly below $z_2 + 6L$ lies in
`truncTransportBox β L d z`. -/
theorem mem_truncTransportBox_of_mem_transportBox {β : ℝ} {L : ℕ} {d : Bool} {z : ℝ × ℝ}
    {w : EvenLatticeSite} (hw : w ∈ transportBox β L d z)
    (hlt : (w.1.2 : ℝ) < z.2 + ((6 * L : ℕ) : ℝ)) :
    w ∈ truncTransportBox β L d z := by
  cases d <;> simp only [truncTransportBox_true, truncTransportBox_false,
    transportBox_true, transportBox_false, truncTransportBoxPos_def, truncTransportBoxNeg_def,
    transportBoxPos_def, transportBoxNeg_def, mem_parallelogramBox_iff] at hw ⊢ <;>
  · obtain ⟨s, hs, t, ⟨ht0, _⟩, hw1, hw2⟩ := hw
    have hL : 0 < ((6 * L : ℕ) : ℝ) := by
      by_contra h0; push Not at h0
      have hL0 : ((6 * L : ℕ) : ℝ) = 0 := le_antisymm h0 (Nat.cast_nonneg _)
      have h18 : ((18 * L : ℕ) : ℝ) = 0 := by push_cast at hL0 ⊢; linarith
      rw [h18, mul_zero, add_zero] at hw2; linarith
    have ht3 : 3 * t < 1 := by push_cast at hw2 hlt ⊢; nlinarith
    refine ⟨s, hs, 3 * t, ⟨by linarith, ht3⟩, by linarith, ?_⟩
    push_cast at hw2 ⊢; linarith

private lemma vertCrossEvent_subset_of_lower_cut {R Rt : Set EvenLatticeSite} {y : ℝ}
    (hRt_fin : Rt.Finite) (hRt_ne : Rt.Nonempty) (hsub : Rt ⊆ R)
    (hiff : ∀ w ∈ R, (w.1.2 : ℝ) < y ↔ w ∈ Rt) :
    vertCrossEvent R ⊆ vertCrossEvent Rt := by
  intro η ⟨a, ha_bot, c, hc_top, hp⟩
  obtain ⟨γ, hγ, ha_eq, _⟩ := hasOrientedSitePathIn_iff_exists_isOpenPathInOn.mp hp
  have hfin_ne : hRt_fin.toFinset.Nonempty := by
    obtain ⟨w₀, hw₀⟩ := hRt_ne; exact ⟨w₀, hRt_fin.mem_toFinset.mpr hw₀⟩
  obtain ⟨w_max, hw_max_mem, hw_max_ge⟩ :=
    hRt_fin.toFinset.exists_max_image (fun w : EvenLatticeSite ↦ w.1.2) hfin_ne
  have hw_max_Rt : w_max ∈ Rt := hRt_fin.mem_toFinset.mp hw_max_mem
  have hm_lt : (w_max.1.2 : ℝ) < y := (hiff w_max (hsub hw_max_Rt)).mpr hw_max_Rt
  have ham : a.1.2 ≤ w_max.1.2 := ha_bot.2 w_max (hsub hw_max_Rt)
  have hmc : w_max.1.2 ≤ c.1.2 := hc_top.2 w_max (hsub hw_max_Rt)
  have hγ_res : IsOpenPathInOn η Rt a.1.2 w_max.1.2 γ :=
    ⟨hγ.1.restrict le_rfl ham hmc, fun h hh hev ↦
      (hiff _ (hγ.2 h ⟨hh.1, hh.2.trans hmc⟩ hev)).mp
        (lt_of_le_of_lt (Nat.cast_le.mpr hh.2) hm_lt)⟩
  have hevm : Even (γ w_max.1.2 + (w_max.1.2 : ℤ)) := hγ_res.1.2.1 w_max.1.2 ⟨ham, le_rfl⟩
  let cm : EvenLatticeSite := ⟨(γ w_max.1.2, w_max.1.2), hevm⟩
  exact ⟨a, ⟨(hiff a ha_bot.1).mp (lt_of_le_of_lt (Nat.cast_le.mpr ham) hm_lt),
      fun w' hw' ↦ ha_bot.2 w' (hsub hw')⟩,
    cm, ⟨hγ_res.2 w_max.1.2 ⟨ham, le_rfl⟩ hevm,
      fun w' hw' ↦ hw_max_ge w' (hRt_fin.mem_toFinset.mpr hw')⟩,
    hasOrientedSitePathIn_iff_exists_isOpenPathInOn.mpr ⟨γ, hγ_res, ha_eq, rfl⟩⟩

/-- Truncation inclusion for transport boxes: when $1 \le \beta$, $1 \le L$, and $0 \le z_2$,
any vertical crossing of $B^d(z)$ restricts to a vertical crossing of $B^{d, t}(z)$. -/
theorem vertCrossEvent_transportBox_subset_truncTransportBox {β : ℝ} (hβ : 1 ≤ β) {L : ℕ}
    (hL : 1 ≤ L) (d : Bool) {z : ℝ × ℝ} (hz : 0 ≤ z.2) :
    vertCrossEvent (transportBox β L d z) ⊆ vertCrossEvent (truncTransportBox β L d z) := by
  have hfin : (truncTransportBox β L d z).Finite := by
    cases d <;> exact finite_parallelogramBox _ _ _
  have hne : (truncTransportBox β L d z).Nonempty := by
    have himg : (fun w : EvenLatticeSite ↦ w.1.2) '' truncTransportBox β L d z =
        {h : ℕ | ⌈z.2⌉₊ ≤ h ∧ h ≤ ⌈z.2⌉₊ + 6 * L - 1} := by
      cases d
      · exact image_snd_parallelogramBox_int_height (z := (z.1 + 3 * β, z.2)) hz
          (by linarith) (by omega)
      · exact image_snd_parallelogramBox_int_height (z := (z.1 - 5 * β, z.2)) hz
          (by linarith) (by omega)
    have hmem : ⌈z.2⌉₊ ∈ {h : ℕ | ⌈z.2⌉₊ ≤ h ∧ h ≤ ⌈z.2⌉₊ + 6 * L - 1} := ⟨le_rfl, by omega⟩
    rw [← himg] at hmem; obtain ⟨w, hw, _⟩ := hmem; exact ⟨w, hw⟩
  refine vertCrossEvent_subset_of_lower_cut hfin hne
    (truncTransportBox_subset_transportBox β L d z) fun w hw ↦
      ⟨mem_truncTransportBox_of_mem_transportBox hw, fun hwt ↦ ?_⟩
  have h6_pos : (0 : ℝ) < ((6 * L : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  cases d <;> (obtain ⟨_, _, t, ⟨_, ht1⟩, _, hw2⟩ := hwt; dsimp at hw2; nlinarith)

/-- Rightward arrival interval $S^+_{i,n} = [ig + \Delta - 3\beta, ig + \Delta - \beta)$. -/
noncomputable def arrivalIntervalPos (β : ℝ) (i : ℤ) : Set ℝ :=
  Set.Ico ((i : ℝ) * (colSpacing β : ℝ) + colRounding β - 3 * β)
    ((i : ℝ) * (colSpacing β : ℝ) + colRounding β - β)

/-- Definitional expansion of `arrivalIntervalPos`. -/
theorem arrivalIntervalPos_def (β : ℝ) (i : ℤ) :
    arrivalIntervalPos β i =
      Set.Ico ((i : ℝ) * (colSpacing β : ℝ) + colRounding β - 3 * β)
        ((i : ℝ) * (colSpacing β : ℝ) + colRounding β - β) := by rfl

/-- Membership characterization for `arrivalIntervalPos`. -/
@[simp, grind =]
theorem mem_arrivalIntervalPos_iff {β : ℝ} {i : ℤ} {x : ℝ} :
    x ∈ arrivalIntervalPos β i ↔
      (i : ℝ) * (colSpacing β : ℝ) + colRounding β - 3 * β ≤ x ∧
        x < (i : ℝ) * (colSpacing β : ℝ) + colRounding β - β := by exact Iff.rfl

/-- Leftward arrival interval $S^-_{i,n} = [ig + \beta - \Delta, ig + 3\beta - \Delta)$. -/
noncomputable def arrivalIntervalNeg (β : ℝ) (i : ℤ) : Set ℝ :=
  Set.Ico ((i : ℝ) * (colSpacing β : ℝ) + β - colRounding β)
    ((i : ℝ) * (colSpacing β : ℝ) + 3 * β - colRounding β)

/-- Definitional expansion of `arrivalIntervalNeg`. -/
theorem arrivalIntervalNeg_def (β : ℝ) (i : ℤ) :
    arrivalIntervalNeg β i =
      Set.Ico ((i : ℝ) * (colSpacing β : ℝ) + β - colRounding β)
        ((i : ℝ) * (colSpacing β : ℝ) + 3 * β - colRounding β) := by rfl

/-- Membership characterization for `arrivalIntervalNeg`. -/
@[simp, grind =]
theorem mem_arrivalIntervalNeg_iff {β : ℝ} {i : ℤ} {x : ℝ} :
    x ∈ arrivalIntervalNeg β i ↔
      (i : ℝ) * (colSpacing β : ℝ) + β - colRounding β ≤ x ∧
        x < (i : ℝ) * (colSpacing β : ℝ) + 3 * β - colRounding β := by exact Iff.rfl

/-- Direction-indexed arrival interval $S^d_{i,n}$ (`true` for $+$, `false` for $-$). -/
noncomputable def arrivalInterval (β : ℝ) (d : Bool) (i : ℤ) : Set ℝ :=
  if d then arrivalIntervalPos β i else arrivalIntervalNeg β i

/-- Definitional expansion of `arrivalInterval`. -/
theorem arrivalInterval_def (β : ℝ) (d : Bool) (i : ℤ) :
    arrivalInterval β d i = if d then arrivalIntervalPos β i else arrivalIntervalNeg β i := by rfl

/-- Evaluation of `arrivalInterval` in direction `true`. -/
@[simp, grind =]
theorem arrivalInterval_true (β : ℝ) (i : ℤ) :
    arrivalInterval β true i = arrivalIntervalPos β i := by rfl

/-- Evaluation of `arrivalInterval` in direction `false`. -/
@[simp, grind =]
theorem arrivalInterval_false (β : ℝ) (i : ℤ) :
    arrivalInterval β false i = arrivalIntervalNeg β i := by rfl

/-- Corridor box
$B^0_{i,n} = z_{i,n} - (3w / 2, 0) + R((3w, 0), (0, (2\kappa_n + 1) \cdot 6L))$. -/
noncomputable def corridorBox (β : ℝ) (L : ℕ) (w : ℤ) (X : ℕ → Bool) (v : EvenLatticeSite) :
    Set EvenLatticeSite :=
  parallelogramBox
    ((vertexBottomMid β L X v).1 - (3 : ℝ) / 2 * (w : ℝ), (vertexBottomMid β L X v).2)
    (3 * (w : ℝ), 0) (0, (((2 * discardedRun X v.1.2 + 1) * (6 * L) : ℕ) : ℝ))

/-- Definitional expansion of `corridorBox`. -/
theorem corridorBox_def (β : ℝ) (L : ℕ) (w : ℤ) (X : ℕ → Bool) (v : EvenLatticeSite) :
    corridorBox β L w X v =
      parallelogramBox
        ((vertexBottomMid β L X v).1 - (3 : ℝ) / 2 * (w : ℝ), (vertexBottomMid β L X v).2)
        (3 * (w : ℝ), 0) (0, (((2 * discardedRun X v.1.2 + 1) * (6 * L) : ℕ) : ℝ)) := by rfl

/-- Ladder rail
$T_j = z + (2w \cdot \mathbf{1}\{j \text{ odd}\}, 12Lj) + R((w, 0), (0, 18L))$. -/
def ladderRail (L : ℕ) (w : ℤ) (z : ℝ × ℝ) (j : ℕ) : Set EvenLatticeSite :=
  parallelogramBox
    (z.1 + (if Odd j then 2 * (w : ℝ) else 0), z.2 + ((12 * L * j : ℕ) : ℝ))
    ((w : ℝ), 0) (0, ((18 * L : ℕ) : ℝ))

/-- Definitional expansion of `ladderRail`. -/
theorem ladderRail_def (L : ℕ) (w : ℤ) (z : ℝ × ℝ) (j : ℕ) :
    ladderRail L w z j =
      parallelogramBox
        (z.1 + (if Odd j then 2 * (w : ℝ) else 0), z.2 + ((12 * L * j : ℕ) : ℝ))
        ((w : ℝ), 0) (0, ((18 * L : ℕ) : ℝ)) := by rfl

/-- Ladder rung $W_j = z + (0, 12L(j + 1)) + R((3w, 0), (0, 6L))$. -/
def ladderRung (L : ℕ) (w : ℤ) (z : ℝ × ℝ) (j : ℕ) : Set EvenLatticeSite :=
  parallelogramBox
    (z.1, z.2 + ((12 * L * (j + 1) : ℕ) : ℝ)) (3 * (w : ℝ), 0) (0, ((6 * L : ℕ) : ℝ))

/-- Definitional expansion of `ladderRung`. -/
theorem ladderRung_def (L : ℕ) (w : ℤ) (z : ℝ × ℝ) (j : ℕ) :
    ladderRung L w z j =
      parallelogramBox
        (z.1, z.2 + ((12 * L * (j + 1) : ℕ) : ℝ)) (3 * (w : ℝ), 0) (0, ((6 * L : ℕ) : ℝ)) := by rfl

/-- Ladder subset $\Lambda_{2k + 1}(z) = \bigcup_{j < k} T_j \cup \bigcup_{j < k - 1} W_j$. -/
def ladderSet (L : ℕ) (w : ℤ) (k : ℕ) (z : ℝ × ℝ) : Set EvenLatticeSite :=
  (⋃ j < k, ladderRail L w z j) ∪ (⋃ j < k - 1, ladderRung L w z j)

/-- Definitional expansion of `ladderSet`. -/
theorem ladderSet_def (L : ℕ) (w : ℤ) (k : ℕ) (z : ℝ × ℝ) :
    ladderSet L w k z =
      (⋃ j < k, ladderRail L w z j) ∪ (⋃ j < k - 1, ladderRung L w z j) := by rfl

/-- At $k = 1$, `ladderSet L w 1 z` coincides with `parallelogramBox z (w, 0) (0, 18 * L)`. -/
theorem ladderSet_one (L : ℕ) (w : ℤ) (z : ℝ × ℝ) :
    ladderSet L w 1 z = parallelogramBox z ((w : ℝ), 0) (0, ((18 * L : ℕ) : ℝ)) := by
  ext u
  simp only [ladderSet_def, Nat.sub_self, Nat.not_lt_zero, Set.iUnion_of_empty, Set.iUnion_empty,
    Set.union_empty, Set.mem_iUnion, Nat.lt_one_iff, ladderRail_def]
  have hnot : ¬ Odd (0 : ℕ) := by decide
  simp [hnot]

/-- Ladder-climbing event $\mathrm{Lad}(\Lambda_{2k + 1}(z))$: every rail $T_j$ ($j < k$) is
crossed vertically, every even rung $W_j$ ($j < k - 1$) rightward, and every odd rung leftward. -/
def ladderEvent (L : ℕ) (w : ℤ) (k : ℕ) (z : ℝ × ℝ) : Set (EvenLatticeSite → Bool) :=
  (⋂ j < k, vertCrossEvent (ladderRail L w z j)) ∩
    (⋂ j < k - 1, if Even j then rightCrossEvent (ladderRung L w z j)
      else leftCrossEvent (ladderRung L w z j))

/-- Definitional expansion of `ladderEvent`. -/
theorem ladderEvent_def (L : ℕ) (w : ℤ) (k : ℕ) (z : ℝ × ℝ) :
    ladderEvent L w k z =
      (⋂ j < k, vertCrossEvent (ladderRail L w z j)) ∩
        (⋂ j < k - 1, if Even j then rightCrossEvent (ladderRung L w z j)
          else leftCrossEvent (ladderRung L w z j)) := by rfl

/-- Membership characterization for `ladderEvent`. -/
@[simp]
theorem mem_ladderEvent_iff {L : ℕ} {w : ℤ} {k : ℕ} {z : ℝ × ℝ} {η : EvenLatticeSite → Bool} :
    η ∈ ladderEvent L w k z ↔
      (∀ j < k, η ∈ vertCrossEvent (ladderRail L w z j)) ∧
        (∀ j < k - 1, if Even j then η ∈ rightCrossEvent (ladderRung L w z j)
          else η ∈ leftCrossEvent (ladderRung L w z j)) := by
  simp only [ladderEvent_def, Set.mem_inter_iff, Set.mem_iInter]
  exact and_congr_right fun _ ↦ forall_congr' fun j ↦ forall_congr' fun _ ↦ by split_ifs <;> rfl

/-- At $k = 1$, `ladderEvent L w 1 z` coincides with `vertCrossEvent (ladderSet L w 1 z)`. -/
theorem ladderEvent_one (L : ℕ) (w : ℤ) (z : ℝ × ℝ) :
    ladderEvent L w 1 z = vertCrossEvent (ladderSet L w 1 z) := by
  ext η
  rw [mem_ladderEvent_iff, ladderSet_one]
  simp only [Nat.lt_one_iff, forall_eq, Nat.sub_self, Nat.not_lt_zero, IsEmpty.forall_iff,
    implies_true, and_true, ladderRail_def]
  have hnot : ¬ Odd (0 : ℕ) := by decide
  simp [hnot]

/-- Every ladder $\Lambda_{2k + 1}(z)$ is contained in
$z + R((3w, 0), (0, (2k + 1) \cdot 6L))$. -/
theorem ladderSet_subset_rectBox (L : ℕ) (w : ℤ) (k : ℕ) (z : ℝ × ℝ) :
    ladderSet L w k z ⊆
      parallelogramBox z (3 * (w : ℝ), 0) (0, (((2 * k + 1) * (6 * L) : ℕ) : ℝ)) := by
  intro u hu
  have htime : ∀ {a b : ℕ} {t : ℝ}, 0 ≤ t → t < 1 →
      ((u.1.2 : ℕ) : ℝ) = z.2 + (a : ℝ) + t * (b : ℝ) →
      (L = 0 → a = 0 ∧ b = 0) →
      (L ≠ 0 → 0 < b ∧ (a : ℝ) + (b : ℝ) ≤ (((2 * k + 1) * (6 * L) : ℕ) : ℝ)) →
      ∃ t' ∈ Set.Ico (0 : ℝ) 1,
        ((u.1.2 : ℕ) : ℝ) = z.2 + t' * (((2 * k + 1) * (6 * L) : ℕ) : ℝ) := by
    intro a b t ht0 ht1 hu2 hzero hpos
    by_cases hL0 : L = 0
    · obtain ⟨ha, hb⟩ := hzero hL0; subst hL0; subst ha; subst hb
      exact ⟨0, ⟨le_rfl, zero_lt_one⟩, by simpa using hu2⟩
    · have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hL0)
      have hden_pos : (0 : ℝ) < (((2 * k + 1) * (6 * L) : ℕ) : ℝ) := by positivity
      obtain ⟨hb_pos_nat, hle⟩ := hpos hL0
      have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb_pos_nat
      refine ⟨((a : ℝ) + t * (b : ℝ)) / (((2 * k + 1) * (6 * L) : ℕ) : ℝ),
        ⟨div_nonneg (by positivity) hden_pos.le, (div_lt_one hden_pos).mpr (by nlinarith)⟩,
        by rw [div_mul_cancel₀ _ hden_pos.ne']; linarith⟩
  rcases hu with hu_rail | hu_rung
  · obtain ⟨j, hj, hu_j⟩ := Set.mem_iUnion₂.mp hu_rail
    rw [ladderRail_def, mem_parallelogramBox_iff] at hu_j
    obtain ⟨s, ⟨hs0, hs1⟩, t, ⟨ht0, ht1⟩, hu1, hu2⟩ := hu_j
    dsimp at hu1 hu2
    have hx : ∃ s' ∈ Set.Ico (0 : ℝ) 1, (u.1.1 : ℝ) = z.1 + s' * (3 * (w : ℝ)) := by
      by_cases hjodd : Odd j
      · simp only [hjodd, ↓reduceIte] at hu1
        exact ⟨(2 + s) / 3, ⟨by linarith, by linarith⟩, by linarith⟩
      · simp only [hjodd, ↓reduceIte, add_zero] at hu1
        exact ⟨s / 3, ⟨by linarith, by linarith⟩, by linarith⟩
    obtain ⟨s', hs', hu1'⟩ := hx
    have hbound : L ≠ 0 → 0 < 18 * L ∧
        ((12 * L * j : ℕ) : ℝ) + ((18 * L : ℕ) : ℝ) ≤ (((2 * k + 1) * (6 * L) : ℕ) : ℝ) := by
      intro hL0
      have hcast : ((j + 1 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hj
      exact ⟨by omega, by push_cast at hcast ⊢; nlinarith [Nat.cast_nonneg (α := ℝ) L]⟩
    obtain ⟨t', ht', hu2'⟩ := htime ht0 ht1 hu2 (fun h ↦ by simp [h]) hbound
    exact ⟨s', hs', t', ht', by dsimp; linarith, hu2'⟩
  · obtain ⟨j, hj, hu_j⟩ := Set.mem_iUnion₂.mp hu_rung
    rw [ladderRung_def, mem_parallelogramBox_iff] at hu_j
    obtain ⟨s, hs, t, ⟨ht0, ht1⟩, hu1, hu2⟩ := hu_j
    dsimp at hu1 hu2
    have hbound : L ≠ 0 → 0 < 6 * L ∧
        ((12 * L * (j + 1) : ℕ) : ℝ) + ((6 * L : ℕ) : ℝ) ≤ (((2 * k + 1) * (6 * L) : ℕ) : ℝ) := by
      intro hL0
      have hcast : ((j + 2 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (by omega)
      exact ⟨by omega, by push_cast at hcast ⊢; nlinarith [Nat.cast_nonneg (α := ℝ) L]⟩
    obtain ⟨t', ht', hu2'⟩ := htime ht0 ht1 hu2 (fun h ↦ by simp [h]) hbound
    exact ⟨s, hs, t', ht', by dsimp; linarith, hu2'⟩

/-- Vertex ladder $\Lambda_{i,n} = \Lambda_{2\kappa_n + 1}(z_{i,n} - (3w / 2, 0))$. -/
noncomputable def vertexLadder (β : ℝ) (L : ℕ) (w : ℤ) (X : ℕ → Bool) (v : EvenLatticeSite) :
    Set EvenLatticeSite :=
  ladderSet L w (discardedRun X v.1.2)
    ((vertexBottomMid β L X v).1 - (3 : ℝ) / 2 * (w : ℝ), (vertexBottomMid β L X v).2)

/-- Definitional expansion of `vertexLadder`. -/
theorem vertexLadder_def (β : ℝ) (L : ℕ) (w : ℤ) (X : ℕ → Bool) (v : EvenLatticeSite) :
    vertexLadder β L w X v =
      ladderSet L w (discardedRun X v.1.2)
        ((vertexBottomMid β L X v).1 - (3 : ℝ) / 2 * (w : ℝ), (vertexBottomMid β L X v).2) := by rfl

/-- The vertex ladder $\Lambda_{i,n}$ is always contained in the corridor box $B^0_{i,n}$. -/
theorem vertexLadder_subset_corridorBox (β : ℝ) (L : ℕ) (w : ℤ) (X : ℕ → Bool)
    (v : EvenLatticeSite) :
    vertexLadder β L w X v ⊆ corridorBox β L w X v :=
  ladderSet_subset_rectBox L w _ _

/-- Renormalized vertex-open event $\{Y_{i,n} = 1\}$: `Set.univ` when $\kappa_n = 0$, and
$\mathrm{Lad}(\Lambda_{i,n})$ when $\kappa_n \ge 1$. -/
noncomputable def renormVertexOpen (β : ℝ) (L : ℕ) (w : ℤ) (X : ℕ → Bool) (v : EvenLatticeSite) :
    Set (EvenLatticeSite → Bool) :=
  if discardedRun X v.1.2 = 0 then Set.univ
  else ladderEvent L w (discardedRun X v.1.2)
    ((vertexBottomMid β L X v).1 - (3 : ℝ) / 2 * (w : ℝ), (vertexBottomMid β L X v).2)

/-- Definitional expansion of `renormVertexOpen`. -/
theorem renormVertexOpen_def (β : ℝ) (L : ℕ) (w : ℤ) (X : ℕ → Bool) (v : EvenLatticeSite) :
    renormVertexOpen β L w X v =
      if discardedRun X v.1.2 = 0 then Set.univ
      else ladderEvent L w (discardedRun X v.1.2)
        ((vertexBottomMid β L X v).1 - (3 : ℝ) / 2 * (w : ℝ), (vertexBottomMid β L X v).2) := by rfl

/-- When $\kappa_n = 0$, every configuration makes vertex $v$ open. -/
theorem renormVertexOpen_of_discardedRun_eq_zero (β : ℝ) (L : ℕ) (w : ℤ) (X : ℕ → Bool)
    {v : EvenLatticeSite} (hk : discardedRun X v.1.2 = 0) :
    renormVertexOpen β L w X v = Set.univ := by
  simp [renormVertexOpen_def, hk]

/-- When $\kappa_n \ge 1$, vertex $v$ is open iff its ladder event holds. -/
theorem renormVertexOpen_of_discardedRun_pos (β : ℝ) (L : ℕ) (w : ℤ) (X : ℕ → Bool)
    {v : EvenLatticeSite} (hk : 0 < discardedRun X v.1.2) :
    renormVertexOpen β L w X v =
      ladderEvent L w (discardedRun X v.1.2)
        ((vertexBottomMid β L X v).1 - (3 : ℝ) / 2 * (w : ℝ), (vertexBottomMid β L X v).2) := by
  simp [renormVertexOpen_def, Nat.ne_of_gt hk]

/-- Renormalized edge-open event $\{Z^d_{i,n} = 1\} = C^\uparrow(B^d_{i,n}) \cap
C^\uparrow(B^{\neg d, t}_{i,n})$ for the directed edge `(v, d)` on $\mathbb{V}$. -/
noncomputable def renormEdgeOpen (β : ℝ) (L : ℕ) (X : ℕ → Bool) (v : EvenLatticeSite) (d : Bool) :
    Set (EvenLatticeSite → Bool) :=
  vertCrossEvent (vertexTransportBox β L X d v) ∩
    vertCrossEvent (vertexTruncTransportBox β L X (!d) v)

/-- Definitional expansion of `renormEdgeOpen`. -/
theorem renormEdgeOpen_def (β : ℝ) (L : ℕ) (X : ℕ → Bool) (v : EvenLatticeSite) (d : Bool) :
    renormEdgeOpen β L X v d =
      vertCrossEvent (vertexTransportBox β L X d v) ∩
        vertCrossEvent (vertexTruncTransportBox β L X (!d) v) := by rfl

/-- Membership characterization for `renormEdgeOpen`. -/
@[simp, grind =]
theorem mem_renormEdgeOpen_iff {β : ℝ} {L : ℕ} {X : ℕ → Bool} {v : EvenLatticeSite} {d : Bool}
    {η : EvenLatticeSite → Bool} :
    η ∈ renormEdgeOpen β L X v d ↔
      η ∈ vertCrossEvent (vertexTransportBox β L X d v) ∧
        η ∈ vertCrossEvent (vertexTruncTransportBox β L X (!d) v) := by exact Iff.rfl

/-- Whenever $1 \le \beta$ and $1 \le L$, the double-transport event $C^{\upuparrows}(\tilde z_v)$
implies that both outgoing renormalized edges from $v$ are open. -/
theorem doubleTransportEvent_subset_renormEdgeOpen {β : ℝ} (hβ : 1 ≤ β) {L : ℕ} (hL : 1 ≤ L)
    (X : ℕ → Bool) (v : EvenLatticeSite) (d : Bool) :
    doubleTransportEvent β L (vertexTopMid β L X v) ⊆ renormEdgeOpen β L X v d := by
  intro η ⟨hpos, hneg⟩
  have hz0 : 0 ≤ (vertexTopMid β L X v).2 := Nat.cast_nonneg _
  cases d
  · exact ⟨hneg, vertCrossEvent_transportBox_subset_truncTransportBox hβ hL true hz0 hpos⟩
  · exact ⟨hpos, vertCrossEvent_transportBox_subset_truncTransportBox hβ hL false hz0 hneg⟩

/-- Existence of an infinite open oriented path on the renormalized lattice $\mathbb{V}$ starting
at vertex $v_0 \in \mathbb{V}$. -/
@[expose]
def HasInfiniteRenormOpenPath (β : ℝ) (L : ℕ) (w : ℤ) (X : ℕ → Bool)
    (η : EvenLatticeSite → Bool) (v₀ : EvenLatticeSite) : Prop :=
  ∃ γ : ℕ → EvenLatticeSite,
    γ 0 = v₀ ∧
      (∀ n : ℕ, η ∈ renormVertexOpen β L w X (γ n)) ∧
      (∀ n : ℕ, ∃ d : Bool, γ (n + 1) = stepTarget (γ n) d ∧ η ∈ renormEdgeOpen β L X (γ n) d)

/-- Definitional expansion of `HasInfiniteRenormOpenPath`. -/
theorem hasInfiniteRenormOpenPath_def (β : ℝ) (L : ℕ) (w : ℤ) (X : ℕ → Bool)
    (η : EvenLatticeSite → Bool) (v₀ : EvenLatticeSite) :
    HasInfiniteRenormOpenPath β L w X η v₀ ↔
      ∃ γ : ℕ → EvenLatticeSite,
        γ 0 = v₀ ∧
          (∀ n : ℕ, η ∈ renormVertexOpen β L w X (γ n)) ∧
          (∀ n : ℕ, ∃ d : Bool,
            γ (n + 1) = stepTarget (γ n) d ∧ η ∈ renormEdgeOpen β L X (γ n) d) := by exact Iff.rfl

end RenormLatticeDefs

/-! ### Section 3: Region Overlap and Separation Bounds -/

section RegionOverlap

/-- Corridor support region $D_{i,n}$: empty if $\kappa_n = 0$, else $B^0_{i,n}$. -/
noncomputable def corridorRegion (β : ℝ) (L : ℕ) (w : ℤ) (X : ℕ → Bool) (v : EvenLatticeSite) :
    Set EvenLatticeSite :=
  if discardedRun X v.1.2 = 0 then ∅ else corridorBox β L w X v

/-- Definitional expansion of `corridorRegion`. -/
theorem corridorRegion_def (β : ℝ) (L : ℕ) (w : ℤ) (X : ℕ → Bool) (v : EvenLatticeSite) :
    corridorRegion β L w X v =
      if discardedRun X v.1.2 = 0 then ∅ else corridorBox β L w X v := by rfl

/-- When $\kappa_n = 0$, `corridorRegion` is empty. -/
theorem corridorRegion_of_discardedRun_eq_zero (β : ℝ) (L : ℕ) (w : ℤ) (X : ℕ → Bool)
    {v : EvenLatticeSite} (hk : discardedRun X v.1.2 = 0) :
    corridorRegion β L w X v = ∅ := by simp [corridorRegion_def, hk]

/-- When $\kappa_n \ge 1$, `corridorRegion` equals `corridorBox`. -/
theorem corridorRegion_of_discardedRun_pos (β : ℝ) (L : ℕ) (w : ℤ) (X : ℕ → Bool)
    {v : EvenLatticeSite} (hk : 0 < discardedRun X v.1.2) :
    corridorRegion β L w X v = corridorBox β L w X v := by
  simp [corridorRegion_def, Nat.ne_of_gt hk]

/-- Edge support region $E^d_{i,n} = B^d_{i,n} \cup B^{\neg d, t}_{i,n}$. -/
noncomputable def edgeRegion (β : ℝ) (L : ℕ) (X : ℕ → Bool) (v : EvenLatticeSite) (d : Bool) :
    Set EvenLatticeSite :=
  vertexTransportBox β L X d v ∪ vertexTruncTransportBox β L X (!d) v

/-- Definitional expansion of `edgeRegion`. -/
theorem edgeRegion_def (β : ℝ) (L : ℕ) (X : ℕ → Bool) (v : EvenLatticeSite) (d : Bool) :
    edgeRegion β L X v d =
      vertexTransportBox β L X d v ∪ vertexTruncTransportBox β L X (!d) v := by rfl

/-- Extended edge support region
$\widehat{E}^d_{i,n} = E^d_{i,n} \cup D_v \cup D_{\mathrm{stepTarget}\ v\ d}$. -/
noncomputable def extEdgeRegion (β : ℝ) (L : ℕ) (w : ℤ) (X : ℕ → Bool) (v : EvenLatticeSite)
    (d : Bool) : Set EvenLatticeSite :=
  edgeRegion β L X v d ∪ corridorRegion β L w X v ∪ corridorRegion β L w X (stepTarget v d)

/-- Definitional expansion of `extEdgeRegion`. -/
theorem extEdgeRegion_def (β : ℝ) (L : ℕ) (w : ℤ) (X : ℕ → Bool) (v : EvenLatticeSite)
    (d : Bool) :
    extEdgeRegion β L w X v d =
      edgeRegion β L X v d ∪ corridorRegion β L w X v ∪
        corridorRegion β L w X (stepTarget v d) := by rfl

private lemma corridorRegion_bounds {β : ℝ} {L : ℕ} {w : ℤ} {X : ℕ → Bool}
    (hL : 1 ≤ L) (hw : 2 ≤ w) (hwβ : 3 * (w : ℝ) + 4 ≤ 2 * β)
    (hX : {k : ℕ | X k = true}.Infinite) {v u : EvenLatticeSite}
    (hu : u ∈ corridorRegion β L w X v) :
    (v.1.1 : ℝ) * (colSpacing β : ℝ) - β < (u.1.1 : ℝ) ∧
      (u.1.1 : ℝ) < (v.1.1 : ℝ) * (colSpacing β : ℝ) + β ∧
      floorBottomHeight L X v.1.2 ≤ u.1.2 ∧ u.1.2 < floorTopHeight L X v.1.2 + 6 * L := by
  have hk_pos : 0 < discardedRun X v.1.2 := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [corridorRegion_of_discardedRun_eq_zero _ _ _ _ h0] at hu; exact hu
  rw [corridorRegion_of_discardedRun_pos _ _ _ _ hk_pos, corridorBox_def,
    mem_parallelogramBox_iff] at hu
  obtain ⟨s, ⟨hs0, hs1⟩, t, ⟨ht0, ht1⟩, hu1, hu2⟩ := hu
  simp only [vertexBottomMid_fst, vertexBottomMid_snd] at hu1 hu2
  have hw_r : (2 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
  have hheight : floorBottomHeight L X v.1.2 + (2 * discardedRun X v.1.2 + 1) * (6 * L) =
      floorTopHeight L X v.1.2 + 6 * L := by
    have hgap := floorTopHeight_eq_floorBottomHeight_add L hX v.1.2
    rw [hgap, slabHeight_def]; ring
  have hpos : (0 : ℝ) < (((2 * discardedRun X v.1.2 + 1) * (6 * L) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (by nlinarith)
  have hlo_r : (floorBottomHeight L X v.1.2 : ℝ) ≤ (u.1.2 : ℝ) := by nlinarith
  have hhi_r : (u.1.2 : ℝ) < ((floorTopHeight L X v.1.2 + 6 * L : ℕ) : ℝ) := by
    rw [← hheight, Nat.cast_add]; nlinarith
  exact ⟨by nlinarith, by nlinarith, Nat.cast_le.mp hlo_r, Nat.cast_lt.mp hhi_r⟩

private lemma transport_height_param {L h₀ u₂ : ℕ} (hL : 1 ≤ L) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hu2 : (u₂ : ℝ) = (h₀ : ℝ) + t * ((18 * L : ℕ) : ℝ)) :
    h₀ ≤ u₂ ∧ u₂ < h₀ + 18 * L ∧ (u₂ < h₀ + 12 * L → t < 2 / 3) ∧
      (h₀ + 12 * L ≤ u₂ → 2 / 3 ≤ t) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have h18_pos : (0 : ℝ) < ((18 * L : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlo : (h₀ : ℝ) ≤ (u₂ : ℝ) := by nlinarith
  have hhi : (u₂ : ℝ) < ((h₀ + 18 * L : ℕ) : ℝ) := by rw [Nat.cast_add]; nlinarith
  refine ⟨Nat.cast_le.mp hlo, Nat.cast_lt.mp hhi, fun hlt ↦ ?_, fun hge ↦ ?_⟩
  · have hlt_r : (u₂ : ℝ) < (h₀ : ℝ) + ((12 * L : ℕ) : ℝ) := by
      have := Nat.cast_lt (α := ℝ).mpr hlt; rwa [Nat.cast_add] at this
    push_cast at hlt_r hu2; nlinarith
  · have hge_r : (h₀ : ℝ) + ((12 * L : ℕ) : ℝ) ≤ (u₂ : ℝ) := by
      have := Nat.cast_le (α := ℝ).mpr hge; rwa [Nat.cast_add] at this
    push_cast at hge_r hu2; nlinarith

private lemma transportBoxPos_bounds {β : ℝ} (hβ : 0 < β) {L : ℕ} (hL : 1 ≤ L)
    {X : ℕ → Bool} {v u : EvenLatticeSite} (hu : u ∈ vertexTransportBox β L X true v) :
    floorTopHeight L X v.1.2 ≤ u.1.2 ∧ u.1.2 < floorTopHeight L X v.1.2 + 18 * L ∧
      (v.1.1 : ℝ) * (colSpacing β : ℝ) - 5 * β ≤ (u.1.1 : ℝ) ∧
      (u.1.1 : ℝ) < (v.1.1 : ℝ) * (colSpacing β : ℝ) + 15 * β ∧
      (u.1.2 < floorTopHeight L X v.1.2 + 12 * L →
        (u.1.1 : ℝ) < (v.1.1 : ℝ) * (colSpacing β : ℝ) + 9 * β) ∧
      (floorTopHeight L X v.1.2 + 12 * L ≤ u.1.2 →
        (v.1.1 : ℝ) * (colSpacing β : ℝ) + 7 * β ≤ (u.1.1 : ℝ)) := by
  rw [vertexTransportBox_def, transportBox_true, transportBoxPos_def,
    mem_parallelogramBox_iff] at hu
  obtain ⟨s, ⟨hs0, hs1⟩, t, ⟨ht0, ht1⟩, hu1, hu2⟩ := hu
  simp only [vertexTopMid_fst, vertexTopMid_snd] at hu1 hu2
  obtain ⟨h1, h2, h3, h4⟩ := transport_height_param hL ht0 ht1 hu2
  exact ⟨h1, h2, by nlinarith, by nlinarith, fun h ↦ by have := h3 h; nlinarith,
    fun h ↦ by have := h4 h; nlinarith⟩

private lemma transportBoxNeg_bounds {β : ℝ} (hβ : 0 < β) {L : ℕ} (hL : 1 ≤ L)
    {X : ℕ → Bool} {v u : EvenLatticeSite} (hu : u ∈ vertexTransportBox β L X false v) :
    floorTopHeight L X v.1.2 ≤ u.1.2 ∧ u.1.2 < floorTopHeight L X v.1.2 + 18 * L ∧
      (v.1.1 : ℝ) * (colSpacing β : ℝ) - 15 * β < (u.1.1 : ℝ) ∧
      (u.1.1 : ℝ) < (v.1.1 : ℝ) * (colSpacing β : ℝ) + 5 * β ∧
      (u.1.2 < floorTopHeight L X v.1.2 + 12 * L →
        (v.1.1 : ℝ) * (colSpacing β : ℝ) - 9 * β < (u.1.1 : ℝ)) ∧
      (floorTopHeight L X v.1.2 + 12 * L ≤ u.1.2 →
        (u.1.1 : ℝ) < (v.1.1 : ℝ) * (colSpacing β : ℝ) - 7 * β) := by
  rw [vertexTransportBox_def, transportBox_false, transportBoxNeg_def,
    mem_parallelogramBox_iff] at hu
  obtain ⟨s, ⟨hs0, hs1⟩, t, ⟨ht0, ht1⟩, hu1, hu2⟩ := hu
  simp only [vertexTopMid_fst, vertexTopMid_snd] at hu1 hu2
  obtain ⟨h1, h2, h3, h4⟩ := transport_height_param hL ht0 ht1 hu2
  exact ⟨h1, h2, by nlinarith, by nlinarith, fun h ↦ by have := h3 h; nlinarith,
    fun h ↦ by have := h4 h; nlinarith⟩

private lemma truncTransportBox_bounds {β : ℝ} (hβ : 0 < β) {L : ℕ} (hL : 1 ≤ L)
    {X : ℕ → Bool} {v u : EvenLatticeSite} {d : Bool}
    (hu : u ∈ vertexTruncTransportBox β L X d v) :
    floorTopHeight L X v.1.2 ≤ u.1.2 ∧ u.1.2 < floorTopHeight L X v.1.2 + 6 * L ∧
      (v.1.1 : ℝ) * (colSpacing β : ℝ) - 5 * β ≤ (u.1.1 : ℝ) ∧
      (u.1.1 : ℝ) < (v.1.1 : ℝ) * (colSpacing β : ℝ) + 5 * β := by
  have h6_pos : (0 : ℝ) < ((6 * L : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  cases d <;> simp only [vertexTruncTransportBox_def, truncTransportBox_true,
    truncTransportBox_false, truncTransportBoxPos_def, truncTransportBoxNeg_def,
    mem_parallelogramBox_iff] at hu <;>
  · obtain ⟨s, ⟨hs0, hs1⟩, t, ⟨ht0, ht1⟩, hu1, hu2⟩ := hu
    simp only [vertexTopMid_fst, vertexTopMid_snd] at hu1 hu2
    have hlo : (floorTopHeight L X v.1.2 : ℝ) ≤ (u.1.2 : ℝ) := by nlinarith
    have hhi : (u.1.2 : ℝ) < ((floorTopHeight L X v.1.2 + 6 * L : ℕ) : ℝ) := by
      rw [Nat.cast_add]; nlinarith
    exact ⟨Nat.cast_le.mp hlo, Nat.cast_lt.mp hhi, by nlinarith, by nlinarith⟩

private lemma floor_sep_le {L : ℕ} {X : ℕ → Bool} (hX : {k : ℕ | X k = true}.Infinite)
    {n l : ℕ} (hnl : n < l) :
    floorTopHeight L X n + slabHeight L ≤ floorBottomHeight L X l := by
  cases l with
  | zero => omega
  | succ l' =>
    rw [floorBottomHeight_succ, floorTopHeight_def, ← Nat.add_one_mul]
    exact Nat.mul_le_mul_right _
      (Nat.add_le_add_right ((strictMono_retainedSlab hX).monotone (by omega : n ≤ l')) 1)

/-- Pairwise disjointness of corridor regions $D_{i,n}$ across distinct vertices of $\mathbb{V}$.
-/
theorem pairwise_disjoint_corridorRegion {β : ℝ} {L : ℕ} {w : ℤ} {X : ℕ → Bool}
    (hL : 1 ≤ L) (hw : 2 ≤ w) (hwβ : 3 * (w : ℝ) + 4 ≤ 2 * β)
    (hX : {k : ℕ | X k = true}.Infinite) :
    Pairwise fun v₁ v₂ : EvenLatticeSite ↦
      Disjoint (corridorRegion β L w X v₁) (corridorRegion β L w X v₂) := by
  intro v₁ v₂ hne
  rw [Set.disjoint_left]
  intro u hu₁ hu₂
  obtain ⟨hx1_lo, hx1_hi, ht1_lo, ht1_hi⟩ := corridorRegion_bounds hL hw hwβ hX hu₁
  obtain ⟨hx2_lo, hx2_hi, ht2_lo, ht2_hi⟩ := corridorRegion_bounds hL hw hwβ hX hu₂
  have hw_r : (2 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
  have hβ5 : 5 ≤ β := by linarith
  have hg_lo : 10 * β - 2 < (colSpacing β : ℝ) := sub_two_lt_colSpacing β
  rcases lt_trichotomy v₁.1.2 v₂.1.2 with hlt | heq | hgt
  · have hsep := floor_sep_le (L := L) hX hlt; rw [slabHeight_def] at hsep; omega
  · have hne1 : v₁.1.1 ≠ v₂.1.1 := fun h1 ↦ hne (EvenLatticeSite.ext h1 heq)
    obtain ⟨k, hk⟩ := even_sub_of_even_add v₁.2 (heq ▸ v₂.2)
    have hcases : (v₁.1.1 : ℝ) + 2 ≤ (v₂.1.1 : ℝ) ∨ (v₂.1.1 : ℝ) + 2 ≤ (v₁.1.1 : ℝ) := by
      rcases (show v₁.1.1 + 2 ≤ v₂.1.1 ∨ v₂.1.1 + 2 ≤ v₁.1.1 by omega) with h | h
      · left; exact_mod_cast h
      · right; exact_mod_cast h
    rcases hcases with hge | hge <;> nlinarith
  · have hsep := floor_sep_le (L := L) hX hgt; rw [slabHeight_def] at hsep; omega

/-- An edge region $E^d_v$ is disjoint from every corridor region $D_u$ other than its two
endpoints $u = v$ and $u = \mathrm{stepTarget}\ v\ d$. -/
theorem disjoint_edgeRegion_corridorRegion_of_ne {β : ℝ} {L : ℕ} {w : ℤ} {X : ℕ → Bool}
    (hL : 1 ≤ L) (hw : 2 ≤ w) (hwβ : 3 * (w : ℝ) + 4 ≤ 2 * β)
    (hX : {k : ℕ | X k = true}.Infinite) {v u : EvenLatticeSite} {d : Bool}
    (huv : u ≠ v) (hut : u ≠ stepTarget v d) :
    Disjoint (edgeRegion β L X v d) (corridorRegion β L w X u) := by
  rw [Set.disjoint_left]
  intro z hzE hzD
  obtain ⟨hDx_lo, hDx_hi, hDt_lo, hDt_hi⟩ := corridorRegion_bounds hL hw hwβ hX hzD
  have hw_r : (2 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
  have hβ5 : 5 ≤ β := by linarith
  have hβ0 : 0 < β := by linarith
  have hg_lo : 10 * β - 2 < (colSpacing β : ℝ) := sub_two_lt_colSpacing β
  have hg_hi : (colSpacing β : ℝ) ≤ 10 * β := colSpacing_le β
  have hEt_bounds :
      floorTopHeight L X v.1.2 ≤ z.1.2 ∧ z.1.2 < floorTopHeight L X v.1.2 + 18 * L := by
    rcases hzE with hzB | hzT
    · cases d
      · have h := transportBoxNeg_bounds hβ0 hL hzB; exact ⟨h.1, h.2.1⟩
      · have h := transportBoxPos_bounds hβ0 hL hzB; exact ⟨h.1, h.2.1⟩
    · have h := truncTransportBox_bounds hβ0 hL hzT; exact ⟨h.1, by omega⟩
  have hu_floor : u.1.2 = v.1.2 ∨ u.1.2 = v.1.2 + 1 := by
    by_contra hnot; push Not at hnot
    rcases lt_or_gt_of_ne hnot.1 with hlt | hgt
    · have hsep := floor_sep_le (L := L) hX hlt
      have hle := floorBottomHeight_le_floorTopHeight L hX v.1.2
      rw [slabHeight_def] at hsep; omega
    · have hsep := floor_sep_le (L := L) hX (by omega : v.1.2 + 1 < u.1.2)
      have h_bot := floorBottomHeight_le_floorTopHeight L hX (v.1.2 + 1)
      have h_next := floorBottomHeight_succ_eq_floorTopHeight_add L X v.1.2
      rw [slabHeight_def] at hsep h_next; omega
  rcases hu_floor with hsame | hsucc
  · have hlt12 : z.1.2 < floorTopHeight L X v.1.2 + 12 * L := by rw [← hsame]; omega
    have hne1 : u.1.1 ≠ v.1.1 := fun h1 ↦ huv (EvenLatticeSite.ext h1 hsame)
    obtain ⟨k, hk⟩ := even_sub_of_even_add u.2 (hsame ▸ v.2)
    have hcases : (v.1.1 : ℝ) + 2 ≤ (u.1.1 : ℝ) ∨ (u.1.1 : ℝ) ≤ (v.1.1 : ℝ) - 2 := by
      rcases (show v.1.1 + 2 ≤ u.1.1 ∨ u.1.1 ≤ v.1.1 - 2 by omega) with h | h
      · left; exact_mod_cast h
      · right; exact_mod_cast h
    have hEx : (v.1.1 : ℝ) * (colSpacing β : ℝ) - 9 * β < (z.1.1 : ℝ) ∧
        (z.1.1 : ℝ) < (v.1.1 : ℝ) * (colSpacing β : ℝ) + 9 * β := by
      rcases hzE with hzB | hzT
      · cases d
        · have h := transportBoxNeg_bounds hβ0 hL hzB
          exact ⟨h.2.2.2.2.1 hlt12, by linarith [h.2.2.2.1]⟩
        · have h := transportBoxPos_bounds hβ0 hL hzB
          exact ⟨by linarith [h.2.2.1], h.2.2.2.2.1 hlt12⟩
      · have h := truncTransportBox_bounds hβ0 hL hzT
        exact ⟨by linarith [h.2.2.1], by linarith [h.2.2.2]⟩
    rcases hcases with hge | hle <;> nlinarith
  · have hge12 : floorTopHeight L X v.1.2 + 12 * L ≤ z.1.2 := by
      have h_next := floorBottomHeight_succ_eq_floorTopHeight_add L X v.1.2
      rw [slabHeight_def] at h_next; rw [hsucc] at hDt_lo; omega
    have hzB : z ∈ vertexTransportBox β L X d v := hzE.resolve_right fun h ↦ by
      have hT := truncTransportBox_bounds hβ0 hL h; omega
    cases d
    · have hB := transportBoxNeg_bounds hβ0 hL hzB
      have hEx_lo := hB.2.2.1; have hEx_hi := hB.2.2.2.2.2 hge12
      have hne1 : u.1.1 ≠ v.1.1 - 1 := fun h1 ↦ hut (EvenLatticeSite.ext h1 (by simpa using hsucc))
      have hstep := (stepTarget v false).2; simp only [stepTarget_false_val] at hstep
      obtain ⟨k, hk⟩ := even_sub_of_even_add u.2 (hsucc ▸ hstep)
      have hcases : (v.1.1 : ℝ) + 1 ≤ (u.1.1 : ℝ) ∨ (u.1.1 : ℝ) ≤ (v.1.1 : ℝ) - 3 := by
        rcases (show v.1.1 + 1 ≤ u.1.1 ∨ u.1.1 ≤ v.1.1 - 3 by omega) with h | h
        · left; exact_mod_cast h
        · right; exact_mod_cast h
      rcases hcases with hge | hle <;> nlinarith
    · have hB := transportBoxPos_bounds hβ0 hL hzB
      have hEx_lo := hB.2.2.2.2.2 hge12; have hEx_hi := hB.2.2.2.1
      have hne1 : u.1.1 ≠ v.1.1 + 1 := fun h1 ↦ hut (EvenLatticeSite.ext h1 (by simpa using hsucc))
      have hstep := (stepTarget v true).2; simp only [stepTarget_true_val] at hstep
      obtain ⟨k, hk⟩ := even_sub_of_even_add u.2 (hsucc ▸ hstep)
      have hcases : (v.1.1 : ℝ) + 3 ≤ (u.1.1 : ℝ) ∨ (u.1.1 : ℝ) ≤ (v.1.1 : ℝ) - 1 := by
        rcases (show v.1.1 + 3 ≤ u.1.1 ∨ u.1.1 ≤ v.1.1 - 1 by omega) with h | h
        · left; exact_mod_cast h
        · right; exact_mod_cast h
      rcases hcases with hge | hle <;> nlinarith

private lemma extEdgeRegion_bounds {β : ℝ} {L : ℕ} {w : ℤ} {X : ℕ → Bool}
    (hL : 1 ≤ L) (hw : 2 ≤ w) (hwβ : 3 * (w : ℝ) + 4 ≤ 2 * β)
    (hX : {k : ℕ | X k = true}.Infinite) {v z : EvenLatticeSite} {d : Bool}
    (hz : z ∈ extEdgeRegion β L w X v d) :
    floorBottomHeight L X v.1.2 ≤ z.1.2 ∧ z.1.2 < floorTopHeight L X (v.1.2 + 1) + 6 * L ∧
      (v.1.1 : ℝ) * (colSpacing β : ℝ) - 15 * β < (z.1.1 : ℝ) ∧
      (z.1.1 : ℝ) < (v.1.1 : ℝ) * (colSpacing β : ℝ) + 15 * β := by
  have hw_r : (2 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
  have hβ5 : 5 ≤ β := by linarith
  have hβ0 : 0 < β := by linarith
  have hg_lo : 10 * β - 2 < (colSpacing β : ℝ) := sub_two_lt_colSpacing β
  have hg_hi : (colSpacing β : ℝ) ≤ 10 * β := colSpacing_le β
  have hbot_le_top := floorBottomHeight_le_floorTopHeight L hX v.1.2
  have htop_le_next : floorTopHeight L X v.1.2 + 12 * L ≤ floorTopHeight L X (v.1.2 + 1) := by
    have h1 := floorBottomHeight_succ_eq_floorTopHeight_add L X v.1.2
    have h2 := floorBottomHeight_le_floorTopHeight L hX (v.1.2 + 1)
    rw [slabHeight_def] at h1; omega
  rcases hz with (hzE | hzDv) | hzDt
  · rcases hzE with hzB | hzT
    · cases d
      · have h := transportBoxNeg_bounds hβ0 hL hzB
        exact ⟨by omega, by omega, h.2.2.1, by linarith [h.2.2.2.1]⟩
      · have h := transportBoxPos_bounds hβ0 hL hzB
        exact ⟨by omega, by omega, by linarith [h.2.2.1], h.2.2.2.1⟩
    · have h := truncTransportBox_bounds hβ0 hL hzT
      exact ⟨by omega, by omega, by linarith [h.2.2.1], by linarith [h.2.2.2]⟩
  · obtain ⟨hx_lo, hx_hi, ht_lo, ht_hi⟩ := corridorRegion_bounds hL hw hwβ hX hzDv
    exact ⟨ht_lo, by omega, by linarith, by linarith⟩
  · obtain ⟨hx_lo, hx_hi, ht_lo, ht_hi⟩ := corridorRegion_bounds hL hw hwβ hX hzDt
    have ht_lo' : floorBottomHeight L X v.1.2 ≤ z.1.2 := by
      have h_next := floorBottomHeight_succ_eq_floorTopHeight_add L X v.1.2
      rw [stepTarget_snd] at ht_lo; omega
    have ht_hi' : z.1.2 < floorTopHeight L X (v.1.2 + 1) + 6 * L := by rwa [stepTarget_snd] at ht_hi
    cases d
    · simp only [stepTarget_false_val, Int.cast_sub, Int.cast_one] at hx_lo hx_hi
      exact ⟨ht_lo', ht_hi', by nlinarith, by nlinarith⟩
    · simp only [stepTarget_true_val, Int.cast_add, Int.cast_one] at hx_lo hx_hi
      exact ⟨ht_lo', ht_hi', by nlinarith, by nlinarith⟩

/-- Finite-range separation of extended edge regions: $\widehat{E}^{d_1}_v$ and
$\widehat{E}^{d_2}_u$ are disjoint whenever $|v_2 - u_2| \ge 2$ or $|v_1 - u_1| \ge 4$. -/
theorem disjoint_extEdgeRegion_of_sep {β : ℝ} {L : ℕ} {w : ℤ} {X : ℕ → Bool}
    (hL : 1 ≤ L) (hw : 2 ≤ w) (hwβ : 3 * (w : ℝ) + 4 ≤ 2 * β)
    (hX : {k : ℕ | X k = true}.Infinite) {v u : EvenLatticeSite} (d₁ d₂ : Bool)
    (hsep : 2 ≤ |(v.1.2 : ℤ) - (u.1.2 : ℤ)| ∨ 4 ≤ |v.1.1 - u.1.1|) :
    Disjoint (extEdgeRegion β L w X v d₁) (extEdgeRegion β L w X u d₂) := by
  rw [Set.disjoint_left]
  intro z hz₁ hz₂
  obtain ⟨ht1_lo, ht1_hi, hx1_lo, hx1_hi⟩ := extEdgeRegion_bounds hL hw hwβ hX hz₁
  obtain ⟨ht2_lo, ht2_hi, hx2_lo, hx2_hi⟩ := extEdgeRegion_bounds hL hw hwβ hX hz₂
  have hw_r : (2 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
  have hβ5 : 5 ≤ β := by linarith
  have hg_lo : 10 * β - 2 < (colSpacing β : ℝ) := sub_two_lt_colSpacing β
  rcases hsep with ht_sep | hx_sep
  · have hcases : v.1.2 + 1 < u.1.2 ∨ u.1.2 + 1 < v.1.2 := by
      rcases le_or_gt (v.1.2 : ℤ) (u.1.2 : ℤ) with hle | hgt
      · left; rw [abs_of_nonpos (by omega)] at ht_sep; omega
      · right; rw [abs_of_pos (by omega)] at ht_sep; omega
    rcases hcases with hlt | hlt
    · have hf := floor_sep_le (L := L) hX hlt; rw [slabHeight_def] at hf; omega
    · have hf := floor_sep_le (L := L) hX hlt; rw [slabHeight_def] at hf; omega
  · have hcases : (v.1.1 : ℝ) + 4 ≤ (u.1.1 : ℝ) ∨ (u.1.1 : ℝ) + 4 ≤ (v.1.1 : ℝ) := by
      have : v.1.1 + 4 ≤ u.1.1 ∨ u.1.1 + 4 ≤ v.1.1 := by
        rcases le_or_gt v.1.1 u.1.1 with hle | hgt
        · left; rw [abs_of_nonpos (by omega)] at hx_sep; omega
        · right; rw [abs_of_pos (by omega)] at hx_sep; omega
      rcases this with h | h
      · left; exact_mod_cast h
      · right; exact_mod_cast h
    rcases hcases with hge | hge <;> nlinarith

end RegionOverlap

end Papers.arxiv_2610_18312
