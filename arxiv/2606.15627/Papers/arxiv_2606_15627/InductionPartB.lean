module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Su Gao, Tianhao Wang, "Strong Marker Sets for Arbitrary Generating Sets", arXiv:2606.15627,
https://arxiv.org/abs/2606.15627. Original paper copyright (c) 2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2606_15627.InductionPartA

/-!
# Inductive Package Construction: Higher-Level Part B and Full Round Induction

Formalization of the Part-B inductive construction (`SMLAG.tex`, Section 4.3, lines 1259–1340)
and the complete round induction `0 → P.Q - 1` in Su Gao and Tianhao Wang, *Strong Marker Sets for
Arbitrary Generating Sets* (`arXiv:2606.15627`) in Lean 4 with standard Lean axioms:

1. **Part-B intermediate state and transitions**: `PartBState`, `initPartBFromPartA`,
   `advancePartBSubstep`, `finishPartB`, and `advanceRoundHigherLevel`, removing the oblique
   shadows of nearby Part-A bases from both `i`-th faces of `F.reg z` via
   `exists_face_shadow_division` and placing the remaining face-piece packages via
   `exists_disjoint_shifted_packages_one_dir_real`.
2. **Full round induction**: `exists_final_roundState`, constructing a completed terminal state
   `RoundState P F (P.Q - 1) _ F.K le_rfl` for arbitrary `P` and `F`.

## Main declarations

- `Papers.arxiv_2606_15627.PartBState`,
  `Papers.arxiv_2606_15627.initPartBFromPartA`,
  `Papers.arxiv_2606_15627.advancePartBSubstep`,
  `Papers.arxiv_2606_15627.finishPartB`,
  `Papers.arxiv_2606_15627.advanceRoundHigherLevel`.
- `Papers.arxiv_2606_15627.exists_final_roundState`.

## Source correspondence

- `SMLAG.tex` (Section 4.3, lines 1259–1340):
  `PartBState`, `initPartBFromPartA`, `advancePartBSubstep`, `finishPartB`,
  `advanceRoundHigherLevel`, `exists_final_roundState`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_15627

open Set Metric Filter Topology Descriptive
open scoped RealInnerProductSpace ENNReal BigOperators

/-! ### 1. Local Snapshots, Translation Geometry, and Substep Iteration -/

section Helpers

private abbrev PartBSnap (n t D : ℕ) :=
  Combinatorics.Grid.GenIntRect n ×
    (supBallFinset n ((2 * t + 3) * (D + 1)) →
      Bool × Combinatorics.Grid.GenIntRect n × Finset (PkgData n) × Finset (PkgData n))

private noncomputable def partBSnapOf {n D delta : ℕ} (F : ClopenFramework n D delta) (t : ℕ)
    (partAPkgs partBPkgs : addFreePart Bool (Fin n → ℤ) → Finset (PkgData n))
    (z : addFreePart Bool (Fin n → ℤ)) : PartBSnap n t D :=
  let _ := Classical.propDecidable
  (F.reg z, fun g : supBallFinset n ((2 * t + 3) * (D + 1)) ↦
    (decide (freeShift g.1 z ∈ F.cornerSet), F.reg (freeShift g.1 z),
      partAPkgs (freeShift g.1 z), partBPkgs (freeShift g.1 z)))

private lemma isLocallyConstant_ite_clopen {X Y : Type*} [TopologicalSpace X] {S : Set X}
    [DecidablePred (· ∈ S)] (hS : IsClopen S) {f g : X → Y}
    (hf : IsLocallyConstant f) (hg : IsLocallyConstant g) :
    IsLocallyConstant (fun z : X ↦ if z ∈ S then f z else g z) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  by_cases hx : x ∈ S
  · filter_upwards [hS.isOpen.mem_nhds hx, hf.eventually_eq x] with y hy hfy
    simp [hx, hy, hfy]
  · filter_upwards [hS.isClosed.isOpen_compl.mem_nhds hx, hg.eventually_eq x] with y hy hgy
    have hy' : y ∉ S := hy
    simp [hx, hy', hgy]

private lemma isLocallyConstant_pi_finset {X ι Y : Type*} [TopologicalSpace X] [Finite ι]
    {f : ι → X → Y} (hf : ∀ i : ι, IsLocallyConstant (f i)) :
    IsLocallyConstant (fun x : X ↦ fun i : ι ↦ f i x) := by
  classical
  let _ := Fintype.ofFinite ι
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have hfin : ∀ᶠ y in 𝓝 x, ∀ i : ι, f i y = f i x :=
    Filter.eventually_all.mpr fun i ↦ (hf i).eventually_eq x
  filter_upwards [hfin] with y hy
  exact funext hy

private lemma isLocallyConstant_partBSnapOf {n D delta : ℕ} (F : ClopenFramework n D delta) (t : ℕ)
    {partAPkgs partBPkgs : addFreePart Bool (Fin n → ℤ) → Finset (PkgData n)}
    (hA : IsLocallyConstant partAPkgs) (hB : IsLocallyConstant partBPkgs) :
    IsLocallyConstant (partBSnapOf F t partAPkgs partBPkgs) := by
  classical
  have hmem : IsLocallyConstant (fun z : addFreePart Bool (Fin n → ℤ) ↦
      decide (z ∈ F.cornerSet)) := by
    rw [IsLocallyConstant.iff_eventually_eq]; intro x
    by_cases hx : x ∈ F.cornerSet
    · filter_upwards [F.isClopen_cornerSet.isOpen.mem_nhds hx] with y hy; simp [hx, hy]
    · filter_upwards [F.isClopen_cornerSet.isClosed.isOpen_compl.mem_nhds hx] with y hy
      have hy' : y ∉ F.cornerSet := hy
      simp [hx, hy']
  have hcoord : ∀ g : supBallFinset n ((2 * t + 3) * (D + 1)),
      IsLocallyConstant (fun z : addFreePart Bool (Fin n → ℤ) ↦
        (decide (freeShift g.1 z ∈ F.cornerSet), F.reg (freeShift g.1 z),
          partAPkgs (freeShift g.1 z), partBPkgs (freeShift g.1 z))) := fun g ↦
    (hmem.comp_continuous (continuous_freeShift g.1)).prodMk
      ((F.reg_locallyConstant.comp_continuous (continuous_freeShift g.1)).prodMk
        ((hA.comp_continuous (continuous_freeShift g.1)).prodMk
          (hB.comp_continuous (continuous_freeShift g.1))))
  exact F.reg_locallyConstant.prodMk (isLocallyConstant_pi_finset hcoord)

private lemma vectorSpan_translate_partB {n : ℕ} (B : Set (EuclideanSpace ℝ (Fin n)))
    (w : EuclideanSpace ℝ (Fin n)) :
    vectorSpan ℝ ((fun y ↦ y + w) '' B) = vectorSpan ℝ B := by
  rw [vectorSpan_def, vectorSpan_def]; congr 1; ext d
  simp only [Set.mem_vsub, Set.mem_image, vsub_eq_sub]
  exact ⟨by rintro ⟨_, ⟨y₁, hy₁, rfl⟩, _, ⟨y₂, hy₂, rfl⟩, rfl⟩; exact ⟨y₁, hy₁, y₂, hy₂, by abel⟩,
    by rintro ⟨y₁, hy₁, y₂, hy₂, rfl⟩; exact ⟨y₁ + w, ⟨y₁, hy₁, rfl⟩, y₂ + w, ⟨y₂, hy₂, rfl⟩,
      by abel⟩⟩

private lemma isPolyhedronDim_translate_partB {n k : ℕ} {B : Set (EuclideanSpace ℝ (Fin n))}
    (hB : IsPolyhedronDim k B) (w : EuclideanSpace ℝ (Fin n)) :
    IsPolyhedronDim k ((fun y ↦ y + w) '' B) := by
  rw [isPolyhedronDim_iff] at hB ⊢
  obtain ⟨⟨m, hm⟩, hdim⟩ := hB
  refine ⟨⟨m, ?_⟩, by rw [vectorSpan_translate_partB, hdim]⟩
  rw [isLeMHedron_iff] at hm ⊢
  obtain ⟨hne, hbd, specs, rfl⟩ := hm
  refine ⟨hne.image _, ?_,
    ⟨fun j ↦ ⟨(specs j).point + w, (specs j).normal, (specs j).normal_ne⟩, ?_⟩⟩
  · obtain ⟨R, hR⟩ :=
      (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin n))).mp hbd
    refine (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin n))).mpr
      ⟨R + ‖w‖, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have hyR : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hy
    simpa [Metric.mem_closedBall, dist_zero_right] using (norm_add_le y w).trans (by linarith)
  · ext x; simp only [Set.mem_image, mem_polyhedronOfSpecs]
    refine ⟨?_, fun hx ↦ ⟨x - w, fun j ↦ ?_, sub_add_cancel x w⟩⟩
    · rintro ⟨y, hy, rfl⟩ j
      have heq : y + w - ((specs j).point + w) = y - (specs j).point := by abel
      rw [heq]; exact hy j
    · have heq : x - w - (specs j).point = x - ((specs j).point + w) := by abel
      rw [heq]; exact hx j

private noncomputable def iterSubsteps {M : ℕ} (α : ∀ s : ℕ, s ≤ M → Type*)
    (step : ∀ (s : ℕ) (hs : s ≤ M) (hs1 : s < M), α s hs → α (s + 1) hs1) :
    ∀ (s : ℕ) (hs : s ≤ M), α 0 (Nat.zero_le M) → α s hs
  | 0, _, x0 => x0
  | s + 1, hs, x0 =>
      step s (Nat.le_of_succ_le hs) hs (iterSubsteps α step s (Nat.le_of_succ_le hs) x0)

end Helpers

/-! ### 2. Higher-Level Part-B State and Substep/Round Transitions -/

section PartBStep

/-- Intermediate state during Part B of round `r + 1` (`P.stepLevel ⟨r + 1, hr⟩ ≠ ⟨0, P.hn⟩`,
`2 ≤ n`) after substeps `0, ..., s - 1` (`s ≤ F.K`), wrapping the Part-A state `pa` and the
accumulated Part-B packages `partBPkgs` (`SMLAG.tex`, Section 4.3, Part B). -/
structure PartBState {n d₀ : ℕ} {S₀ : Set (Fin n → ℤ)}
    (P : ConstructionParams n d₀ S₀) (F : ClopenFramework n P.D P.delta)
    (r : ℕ) (hr : r + 1 < P.Q) (hlev : P.stepLevel ⟨r + 1, hr⟩ ≠ ⟨0, P.hn⟩)
    (s : ℕ) (hs : s ≤ F.K) where
  /-- Completed Part-A state for round `r + 1`. -/
  pa : PartAState P F r hr hlev
  /-- Locally constant map assigning each canonical corner its accumulated Part-B packages. -/
  partBPkgs : addFreePart Bool (Fin n → ℤ) → Finset (PkgData n)
  partB_locConst : IsLocallyConstant partBPkgs
  partB_empty_outside : ∀ z, z ∉ F.cornerSet → partBPkgs z = ∅
  partB_empty_later : ∀ z ∈ F.cornerSet, ∀ s' : Fin F.K, z ∈ F.X s' → s ≤ s'.1 →
    partBPkgs z = ∅
  partB_card_le : ∀ z ∈ F.cornerSet,
    (partBPkgs z).card ≤ 2 ^ (1 + P.N₀ * P.a * P.bPrimeSeq (r + 1))
  partB_valid : ∀ z ∈ F.cornerSet, ∀ pkg ∈ partBPkgs z,
    pkg.roundIdx = r + 1 ∧
    pkg.level = P.stepLevel ⟨r + 1, hr⟩ ∧
    pkg.vec = P.stepVec ⟨r + 1, hr⟩ ∧
    pkg.H = P.H ∧
    IsPolyhedronDim (n - 1) pkg.base ∧
    (∀ x ∈ pkg.base, x pkg.level = pkg.baseCoord) ∧
    IsNDimLeMHedron P.a pkg.euclidSet ∧
    ∃ specs : Fin P.a → HalfSpaceSpec n,
      pkg.euclidSet = polyhedronOfSpecs specs ∧
      ∀ j : Fin P.a, ∃ u ∈ P.wFin (2 * (r + 2)), (specs j).normal = intToEuclid u
  partB_diam_le : ∀ z ∈ F.cornerSet, ∀ pkg ∈ partBPkgs z, ∀ i' : Fin n,
    Metric.diam ((fun y : EuclideanSpace ℝ (Fin n) ↦ y i') '' pkg.euclidSet) ≤
      P.lSeq (r + 1) * ((P.D : ℝ) + 1)
  partB_prox : ∀ z ∈ F.cornerSet, ∀ pkg ∈ partBPkgs z, ∀ x ∈ pkg.euclidSet,
    ∃ y ∈ rectHull (F.reg z), ∀ i' : Fin n,
      |x i' - y i'| ≤ (P.t : ℝ) * ((P.D : ℝ) + 1) + driftBound n P.D (r + 1)
  partB_cover : ∀ z ∈ F.cornerSet, (∃ s' : Fin F.K, s'.1 < s ∧ z ∈ F.X s') →
    ∀ x : EuclideanSpace ℝ (Fin n),
      (Crosses (rectUpperFaceHull (F.reg z) (P.stepLevel ⟨r + 1, hr⟩))
          (intToEuclid (P.stepVec ⟨r + 1, hr⟩)) x ∨
        Crosses (rectLowerFaceHull (F.reg z) (P.stepLevel ⟨r + 1, hr⟩))
          (intToEuclid (P.stepVec ⟨r + 1, hr⟩)) x) →
      ∃ g ∈ F.nearbyFinset P.t z, ∃ pkg : PkgData n,
        (pkg ∈ pa.partAPkgs (freeShift g z) ∨ pkg ∈ partBPkgs (freeShift g z)) ∧
        pkg.roundIdx = r + 1 ∧
        Crosses ((fun y ↦ y + intToEuclid g) '' pkg.base)
          (intToEuclid (P.stepVec ⟨r + 1, hr⟩)) x
  partB_sep : ∀ z₁ ∈ F.cornerSet, ∀ z₂ ∈ F.cornerSet, ∀ g : Fin n → ℤ,
    freeShift g z₁ = z₂ →
    ∀ pkg₁ : PkgData n,
      (pkg₁ ∈ pa.prevState.pkgs z₁ ∨ pkg₁ ∈ pa.partAPkgs z₁ ∨ pkg₁ ∈ partBPkgs z₁) →
    ∀ pkg₂ : PkgData n,
      (pkg₂ ∈ pa.prevState.pkgs z₂ ∨ pkg₂ ∈ pa.partAPkgs z₂ ∨ pkg₂ ∈ partBPkgs z₂) →
    (z₁ ≠ z₂ ∨ pkg₁ ≠ pkg₂) →
    ENNReal.ofReal ((P.D : ℝ) / (P.cSeq (r + 1) : ℝ)) ≤
      setEuclidDist pkg₁.euclidSet ((fun y ↦ y + intToEuclid g) '' pkg₂.euclidSet)

/-- Initialize `PartBState` at substep `0` from a completed `PartAState` with empty `partBPkgs`. -/
def initPartBFromPartA {n d₀ : ℕ} {S₀ : Set (Fin n → ℤ)}
    {P : ConstructionParams n d₀ S₀} {F : ClopenFramework n P.D P.delta}
    {r : ℕ} {hr : r + 1 < P.Q} {hlev : P.stepLevel ⟨r + 1, hr⟩ ≠ ⟨0, P.hn⟩}
    (pa : PartAState P F r hr hlev) :
    PartBState P F r hr hlev 0 (Nat.zero_le F.K) where
  pa := pa
  partBPkgs := fun _ ↦ ∅
  partB_locConst := IsLocallyConstant.const ∅
  partB_empty_outside := fun _ _ ↦ rfl
  partB_empty_later := fun _ _ _ _ _ ↦ rfl
  partB_card_le := fun _ _ ↦ by simp
  partB_valid := fun _ _ _ h ↦ by simp at h
  partB_diam_le := fun _ _ _ h ↦ by simp at h
  partB_prox := fun _ _ _ h ↦ by simp at h
  partB_cover := fun _ _ ⟨_, hs', _⟩ ↦ by omega
  partB_sep := fun z₁ hz₁ z₂ hz₂ g hg pkg₁ h₁ pkg₂ h₂ hne ↦ by
    classical
    simp only [Finset.notMem_empty, or_false] at h₁ h₂
    exact pa.partA_sep z₁ hz₁ z₂ hz₂ g hg pkg₁ (Finset.mem_union.mpr h₁)
      pkg₂ (Finset.mem_union.mpr h₂) hne

private def isNearbyInSnap {n t D : ℕ} (snap : PartBSnap n t D)
    (g : supBallFinset n ((2 * t + 3) * (D + 1))) : Prop :=
  (snap.2 g).1 = true ∧
    ∃ u ∈ snap.1.toSet, ∃ w ∈ (snap.2 g).2.1.toSet,
      Combinatorics.Grid.intLInfDist u (g.1 + w) ≤ (2 * t + 1) * (D + 1)

private def CrossesAnySnapA {n t D : ℕ} (snap : PartBSnap n t D)
    (v : Fin n → ℤ) (y : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ g : supBallFinset n ((2 * t + 3) * (D + 1)), isNearbyInSnap snap g ∧
    ∃ pkg ∈ (snap.2 g).2.2.1,
      Crosses ((fun u ↦ u + intToEuclid g.1) '' pkg.base) (intToEuclid v) y

private def ValidPartBOutput {n d₀ : ℕ} {S₀ : Set (Fin n → ℤ)}
    (P : ConstructionParams n d₀ S₀) (r : ℕ) (hr : r + 1 < P.Q)
    (snap : PartBSnap n P.t P.D) (out : Finset (PkgData n)) : Prop :=
  let R := snap.1
  let k₁ : Fin P.Q := ⟨r + 1, hr⟩
  let i₁ : Fin n := P.stepLevel k₁
  let v₁ : Fin n → ℤ := P.stepVec k₁
  out.card ≤ 2 ^ (1 + P.N₀ * P.a * P.bPrimeSeq (r + 1)) ∧
  (∀ pkg ∈ out,
    pkg.roundIdx = r + 1 ∧ pkg.level = i₁ ∧ pkg.vec = v₁ ∧ pkg.H = P.H ∧
    ∃ (O : Set (EuclideanSpace ℝ (Fin n))) (c_O : ℝ) (a_O : ℤ),
      IsPolyhedronDim (n - 1) O ∧ O ⊆ rectHull R ∧ (∀ y ∈ O, y i₁ = c_O) ∧
      (c_O = (R.upper i₁ : ℝ) ∨ c_O = (R.lower i₁ : ℝ)) ∧
      (∃ (m_O : ℕ) (specs_O : Fin m_O → HalfSpaceSpec n),
        O = polyhedronOfSpecs specs_O ∧
        ∀ j : Fin m_O, ∃ u ∈ P.wFin (2 * r + 3), (specs_O j).normal = intToEuclid u) ∧
      O ⊆ closure {y ∈ O | ¬ CrossesAnySnapA snap v₁ y} ∧
      pkg.base = (fun y ↦ y + (a_O : ℝ) • intToEuclid v₁) '' O ∧
      pkg.baseCoord = c_O + (a_O : ℝ) * (v₁ i₁ : ℝ) ∧
      ∀ x ∈ pkg.euclidSet, (R.lower i₁ : ℝ) ≤ x i₁ ∧ x i₁ ≤ (R.upper i₁ : ℝ)) ∧
  (∀ pkg₁ ∈ out, ∀ pkg₂ ∈ out, pkg₁ ≠ pkg₂ →
    ENNReal.ofReal ((P.D : ℝ) / (P.cSeq (r + 1) : ℝ)) ≤
      setEuclidDist pkg₁.euclidSet pkg₂.euclidSet) ∧
  (∀ pkg ∈ out, ∀ g : supBallFinset n ((2 * P.t + 3) * (P.D + 1)), isNearbyInSnap snap g →
    ∀ prev : PkgData n, (prev ∈ (snap.2 g).2.2.1 ∨ prev ∈ (snap.2 g).2.2.2) →
      ENNReal.ofReal ((P.D : ℝ) / (P.cSeq (r + 1) : ℝ)) ≤
        setEuclidDist pkg.euclidSet ((fun y ↦ y + intToEuclid g.1) '' prev.euclidSet)) ∧
  (∀ x : EuclideanSpace ℝ (Fin n),
    (Crosses (rectUpperFaceHull R i₁) (intToEuclid v₁) x ∨
      Crosses (rectLowerFaceHull R i₁) (intToEuclid v₁) x) →
    CrossesAnySnapA snap v₁ x ∨
      ∃ pkg ∈ out, Crosses pkg.base (intToEuclid v₁) x)

private noncomputable def partBNewPkgs {n d₀ : ℕ} {S₀ : Set (Fin n → ℤ)}
    (P : ConstructionParams n d₀ S₀) (r : ℕ) (hr : r + 1 < P.Q)
    (snap : PartBSnap n P.t P.D) : Finset (PkgData n) :=
  let _ := Classical.propDecidable
  if h : ∃ out, ValidPartBOutput P r hr snap out then h.choose else ∅

private lemma exists_validPartBOutput {n d₀ : ℕ} {S₀ : Set (Fin n → ℤ)}
    {P : ConstructionParams n d₀ S₀} {F : ClopenFramework n P.D P.delta}
    {r : ℕ} {hr : r + 1 < P.Q} {hlev : P.stepLevel ⟨r + 1, hr⟩ ≠ ⟨0, P.hn⟩}
    {s : ℕ} {hs : s ≤ F.K} (st : PartBState P F r hr hlev s hs)
    {z : addFreePart Bool (Fin n → ℤ)} (hz : z ∈ F.cornerSet) :
    ∃ out, ValidPartBOutput P r hr
      (partBSnapOf F P.t st.pa.partAPkgs st.partBPkgs z) out := by
  classical
  let snap := partBSnapOf F P.t st.pa.partAPkgs st.partBPkgs z
  let R := F.reg z
  let k₁ : Fin P.Q := ⟨r + 1, hr⟩
  let i₁ : Fin n := P.stepLevel k₁
  let v₁ : Fin n → ℤ := P.stepVec k₁
  have hn2 : 2 ≤ n := by
    have h1 := P.hn
    have hne0 : (P.stepLevel k₁).1 ≠ 0 := fun h ↦ hlev (Fin.ext h)
    omega
  have hvi₁ : v₁ i₁ ≠ 0 := P.stepVec_coord_ne_zero k₁
  have hR : R.IsNondegen := F.reg_nondegen z
  have hnearby_iff : ∀ g : supBallFinset n ((2 * P.t + 3) * (P.D + 1)),
      isNearbyInSnap snap g ↔ g.1 ∈ F.nearbyFinset P.t z := fun g ↦ by
    simp only [isNearbyInSnap, snap, partBSnapOf, F.mem_nearbyFinset_iff, decide_eq_true_eq]
    exact ⟨fun ⟨hc, u, hu, w, hw, hd⟩ ↦ ⟨mem_supBallFinset_iff.mp g.2, hc, u, hu, w, hw, hd⟩,
      fun ⟨_, hc, u, hu, w, hw, hd⟩ ↦ ⟨hc, u, hu, w, hw, hd⟩⟩
  let nbBall := Finset.univ.filter fun g : supBallFinset n ((2 * P.t + 3) * (P.D + 1)) ↦
    g.1 ∈ F.nearbyFinset P.t z
  have hnbBall_card : nbBall.card ≤ P.N₀ := by
    have hmap : nbBall.card ≤ (F.nearbyFinset P.t z).card :=
      Finset.card_le_card_of_injOn (fun g ↦ g.1)
        (fun g hg ↦ (Finset.mem_filter.mp hg).2) (fun _ _ _ _ h ↦ Subtype.ext h)
    exact hmap.trans (P.N₀_eq ▸ F.card_nearby_corners_le P.t P.vol_D_le hz)
  let obsA : Finset (Σ _g : supBallFinset n ((2 * P.t + 3) * (P.D + 1)), PkgData n) :=
    nbBall.sigma fun g ↦ st.pa.partAPkgs (freeShift g.1 z)
  have hobsA_card : obsA.card ≤ P.N₀ * P.bPrimeSeq (r + 1) := by
    rw [Finset.card_sigma]
    calc ∑ g ∈ nbBall, (st.pa.partAPkgs (freeShift g.1 z)).card
        ≤ ∑ _g ∈ nbBall, P.bPrimeSeq (r + 1) := Finset.sum_le_sum fun g hg ↦ by
          have hgc : freeShift g.1 z ∈ F.cornerSet :=
            (F.mem_nearbyFinset_iff.mp (Finset.mem_filter.mp hg).2).2.1
          exact (st.pa.partA_card_le _ hgc).trans (Nat.sub_le _ _)
      _ = nbBall.card * P.bPrimeSeq (r + 1) := by simp
      _ ≤ P.N₀ * P.bPrimeSeq (r + 1) := Nat.mul_le_mul_right _ hnbBall_card
  let eA : Fin obsA.card ≃ obsA := obsA.equivFin.symm
  let B_list : Fin obsA.card → Set (EuclideanSpace ℝ (Fin n)) := fun ℓ ↦
    (fun y ↦ y + intToEuclid (eA ℓ).1.1.1) '' (eA ℓ).1.2.base
  have hW_neg : ∀ u ∈ P.wFin (2 * r + 3), -u ∈ P.wFin (2 * r + 3) := fun u hu ↦ by
    rw [← Finset.mem_coe, P.coe_W_fin] at hu ⊢; exact neg_mem_normalsStep_of_mem hu
  have hW_basis : ∀ j : Fin n, Combinatorics.Grid.stdBasisVec n j ∈ P.wFin (2 * r + 3) :=
    fun j ↦ by rw [← Finset.mem_coe, P.coe_W_fin]; exact stdBasisVec_mem_normalsStep _ _ j
  have hW_card : (P.wFin (2 * r + 3)).card ≤ P.a := by
    rw [P.a_eq, P.A_fin_eq]
    refine Finset.card_le_card fun u hu ↦ ?_
    rw [← Finset.mem_coe, P.coe_W_fin] at hu ⊢
    exact normalsStep_mono _ (by omega : 2 * r + 3 ≤ 2 * P.Q) hu
  have hB_props : ∀ ℓ : Fin obsA.card,
      IsPolyhedronDim (n - 1) (B_list ℓ) ∧
      (∃ c_ℓ : ℝ, ∀ x ∈ B_list ℓ, x i₁ = c_ℓ) ∧
      ∃ (m_ℓ : ℕ) (specs_ℓ : Fin m_ℓ → HalfSpaceSpec n),
        B_list ℓ = polyhedronOfSpecs specs_ℓ ∧
        ∀ j : Fin m_ℓ, ∃ u ∈ P.wFin (2 * r + 3), (specs_ℓ j).normal = intToEuclid u := by
    intro ℓ
    let p := (eA ℓ).1
    have hp_mem : p ∈ obsA := (eA ℓ).2
    have hgc : freeShift p.1.1 z ∈ F.cornerSet :=
      (F.mem_nearbyFinset_iff.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hp_mem).1).2).2.1
    obtain ⟨_, hl_eq, _, _, hdimB, hcoordB, ⟨m_B, specs_B, hB_eq, hB_W⟩, _, _⟩ :=
      st.pa.partA_valid _ hgc p.2 (Finset.mem_sigma.mp hp_mem).2
    refine ⟨isPolyhedronDim_translate_partB hdimB _,
      ⟨p.2.baseCoord + (p.1.1 i₁ : ℝ), ?_⟩,
      m_B, fun j ↦ ⟨(specs_B j).point + intToEuclid p.1.1,
        (specs_B j).normal, (specs_B j).normal_ne⟩, ?_, hB_W⟩
    · rintro _ ⟨y, hy, rfl⟩
      simp only [PiLp.add_apply, intToEuclid_apply]
      have hcb := hcoordB y hy
      rw [hl_eq] at hcb
      rw [hcb]
    · change (fun y ↦ y + intToEuclid p.1.1) '' p.2.base = _
      rw [hB_eq]; ext x; simp only [Set.mem_image, mem_polyhedronOfSpecs]
      refine ⟨?_, fun hx ↦ ⟨x - intToEuclid p.1.1, fun j ↦ ?_, sub_add_cancel x _⟩⟩
      · rintro ⟨y, hy, rfl⟩ j
        have heq : y + intToEuclid p.1.1 - ((specs_B j).point + intToEuclid p.1.1) =
            y - (specs_B j).point := by abel
        rw [heq]; exact hy j
      · have heq : x - intToEuclid p.1.1 - (specs_B j).point =
            x - ((specs_B j).point + intToEuclid p.1.1) := by abel
        rw [heq]; exact hx j
  obtain ⟨𝒪_up, h𝒪up_card, h𝒪up_props, h𝒪up_cov, h𝒪up_clos⟩ :=
    exists_face_shadow_division hn2 R hR i₁ (R.upper i₁ : ℝ) (Or.inr rfl) hvi₁
      hW_neg hW_basis (fun ℓ ↦ (hB_props ℓ).1) (fun ℓ ↦ (hB_props ℓ).2.1)
      (fun ℓ ↦ (hB_props ℓ).2.2)
  obtain ⟨𝒪_lo, h𝒪lo_card, h𝒪lo_props, h𝒪lo_cov, h𝒪lo_clos⟩ :=
    exists_face_shadow_division hn2 R hR i₁ (R.lower i₁ : ℝ) (Or.inl rfl) hvi₁
      hW_neg hW_basis (fun ℓ ↦ (hB_props ℓ).1) (fun ℓ ↦ (hB_props ℓ).2.1)
      (fun ℓ ↦ (hB_props ℓ).2.2)
  have hk_bound : 𝒪_up.card + 𝒪_lo.card ≤ 2 ^ (1 + P.N₀ * P.a * P.bPrimeSeq (r + 1)) := by
    have hexp : (P.wFin (2 * r + 3)).card * obsA.card ≤ P.N₀ * P.a * P.bPrimeSeq (r + 1) := by
      calc (P.wFin (2 * r + 3)).card * obsA.card
          ≤ P.a * (P.N₀ * P.bPrimeSeq (r + 1)) := Nat.mul_le_mul hW_card hobsA_card
        _ = P.N₀ * P.a * P.bPrimeSeq (r + 1) := by ring
    have hpow : 2 ^ ((P.wFin (2 * r + 3)).card * obsA.card) ≤
        2 ^ (P.N₀ * P.a * P.bPrimeSeq (r + 1)) := Nat.pow_le_pow_right (by omega) hexp
    calc 𝒪_up.card + 𝒪_lo.card
        ≤ 2 ^ ((P.wFin (2 * r + 3)).card * obsA.card) +
          2 ^ ((P.wFin (2 * r + 3)).card * obsA.card) := Nat.add_le_add h𝒪up_card h𝒪lo_card
      _ ≤ 2 ^ (P.N₀ * P.a * P.bPrimeSeq (r + 1)) +
          2 ^ (P.N₀ * P.a * P.bPrimeSeq (r + 1)) := Nat.add_le_add hpow hpow
      _ = 2 ^ (1 + P.N₀ * P.a * P.bPrimeSeq (r + 1)) := by rw [add_comm 1, pow_succ']; ring
  have hshadow_eq : ∀ (F_face : Set (EuclideanSpace ℝ (Fin n)))
    (O : Set (EuclideanSpace ℝ (Fin n))),
      O ⊆ F_face →
      O \ (⋃ ℓ : Fin obsA.card, obliqueShadow F_face v₁ (B_list ℓ)) =
        {y ∈ O | ¬ CrossesAnySnapA snap v₁ y} := fun F_face O hOF ↦ by
    ext y
    simp only [Set.mem_sdiff, Set.mem_iUnion, mem_obliqueShadow_iff, not_exists, not_and,
      Set.mem_ofPred_eq, CrossesAnySnapA]
    refine and_congr_right fun hyO ↦ ⟨fun h g hg pkg hpkg ↦ ?_, fun h ℓ _ ↦ ?_⟩
    · have hg' : g ∈ nbBall := Finset.mem_filter.mpr ⟨Finset.mem_univ g, (hnearby_iff g).mp hg⟩
      have hp' : (⟨g, pkg⟩ : Σ _g : supBallFinset n ((2 * P.t + 3) * (P.D + 1)), PkgData n) ∈
          obsA :=
        Finset.mem_sigma.mpr ⟨hg', hpkg⟩
      let ℓ := eA.symm ⟨⟨g, pkg⟩, hp'⟩
      have hB_eq : B_list ℓ = (fun u ↦ u + intToEuclid g.1) '' pkg.base := by
        simp [B_list, ℓ]
      rw [← hB_eq]
      exact h ℓ (hOF hyO)
    · let p := (eA ℓ).1
      have hp_mem : p ∈ obsA := (eA ℓ).2
      have hg_snap : isNearbyInSnap snap p.1 :=
        (hnearby_iff p.1).mpr (Finset.mem_filter.mp (Finset.mem_sigma.mp hp_mem).1).2
      exact h p.1 hg_snap p.2 (Finset.mem_sigma.mp hp_mem).2
  have hcross_shadow : ∀ (F_face : Set (EuclideanSpace ℝ (Fin n)))
      (𝒪_f : Finset (Set (EuclideanSpace ℝ (Fin n)))),
      F_face \ (⋃ ℓ : Fin obsA.card, obliqueShadow F_face v₁ (B_list ℓ)) ⊆ ⋃ O ∈ 𝒪_f, O →
      ∀ x : EuclideanSpace ℝ (Fin n), Crosses F_face (intToEuclid v₁) x →
      CrossesAnySnapA snap v₁ x ∨ ∃ O ∈ 𝒪_f, Crosses O (intToEuclid v₁) x := by
    intro F_face 𝒪_f hcov x hx
    obtain ⟨a, haF⟩ := crosses_iff.mp hx
    by_cases hsh : CrossesAnySnapA snap v₁ (x + a • intToEuclid v₁)
    · obtain ⟨g, hg, pkg, hpkg, hcr⟩ := hsh
      exact Or.inl ⟨g, hg, pkg, hpkg, (crosses_add_smul _ (intToEuclid v₁) x a).mp hcr⟩
    · right
      have hy_diff : x + a • intToEuclid v₁ ∈
          F_face \ ⋃ ℓ : Fin obsA.card, obliqueShadow F_face v₁ (B_list ℓ) := by
        refine ⟨haF, ?_⟩
        rw [Set.mem_iUnion]; rintro ⟨ℓ, hℓ⟩
        obtain ⟨_, hcr⟩ := mem_obliqueShadow_iff.mp hℓ
        let p := (eA ℓ).1
        have hp_mem : p ∈ obsA := (eA ℓ).2
        have hg_snap : isNearbyInSnap snap p.1 :=
          (hnearby_iff p.1).mpr (Finset.mem_filter.mp (Finset.mem_sigma.mp hp_mem).1).2
        exact hsh ⟨p.1, hg_snap, p.2, (Finset.mem_sigma.mp hp_mem).2, hcr⟩
      obtain ⟨O, hO, hyO⟩ := Set.mem_iUnion₂.mp (hcov hy_diff)
      exact ⟨O, hO, crosses_iff.mpr ⟨a, hyO⟩⟩
  by_cases hk0 : 𝒪_up.card + 𝒪_lo.card = 0
  · have hup0 : 𝒪_up = ∅ := Finset.card_eq_zero.mp (by omega)
    have hlo0 : 𝒪_lo = ∅ := Finset.card_eq_zero.mp (by omega)
    refine ⟨∅, by simp, fun _ h ↦ by simp at h, fun _ h ↦ by simp at h,
      fun _ h ↦ by simp at h, fun x hx ↦ ?_⟩
    rcases hx with hU | hL
    · change Crosses (rectUpperFaceHull R i₁) (intToEuclid v₁) x at hU
      rw [rectUpperFaceHull_eq R i₁] at hU
      rcases hcross_shadow {y ∈ rectHull R | y i₁ = (R.upper i₁ : ℝ)} 𝒪_up h𝒪up_cov x hU with
        hA | ⟨O, hO, _⟩
      · exact Or.inl hA
      · simp [hup0] at hO
    · change Crosses (rectLowerFaceHull R i₁) (intToEuclid v₁) x at hL
      rw [rectLowerFaceHull_eq R i₁] at hL
      rcases hcross_shadow {y ∈ rectHull R | y i₁ = (R.lower i₁ : ℝ)} 𝒪_lo h𝒪lo_cov x hL with
        hA | ⟨O, hO, _⟩
      · exact Or.inl hA
      · simp [hlo0] at hO
  · have hk_pos : 1 ≤ 𝒪_up.card + 𝒪_lo.card := Nat.pos_of_ne_zero hk0
    let eUp : Fin 𝒪_up.card ≃ 𝒪_up := 𝒪_up.equivFin.symm
    let eLo : Fin 𝒪_lo.card ≃ 𝒪_lo := 𝒪_lo.equivFin.symm
    let k_O := 𝒪_up.card + 𝒪_lo.card
    let Q : Fin k_O → Set (EuclideanSpace ℝ (Fin n)) :=
      Fin.append (fun q ↦ (eUp q).1) (fun q ↦ (eLo q).1)
    let cQ : Fin k_O → ℝ :=
      Fin.append (fun _ ↦ (R.upper i₁ : ℝ)) (fun _ ↦ (R.lower i₁ : ℝ))
    have hQ_props : ∀ q : Fin k_O,
        IsPolyhedronDim (n - 1) (Q q) ∧ Q q ⊆ rectHull R ∧ (∀ y ∈ Q q, y i₁ = cQ q) ∧
        cQ q ∈ Icc (R.lower i₁ : ℝ) (R.upper i₁ : ℝ) ∧
        (cQ q = (R.upper i₁ : ℝ) ∨ cQ q = (R.lower i₁ : ℝ)) ∧
        (∃ (m_O : ℕ) (specs_O : Fin m_O → HalfSpaceSpec n),
          Q q = polyhedronOfSpecs specs_O ∧
          ∀ j : Fin m_O, ∃ u ∈ P.wFin (2 * r + 3), (specs_O j).normal = intToEuclid u) ∧
        Q q ⊆ closure {y ∈ Q q | ¬ CrossesAnySnapA snap v₁ y} := fun q ↦ by
      refine Fin.addCases (fun q₁ ↦ ?_) (fun q₂ ↦ ?_) q
      · obtain ⟨hdim, hsub, hcoord, hspecs⟩ := h𝒪up_props (eUp q₁).1 (eUp q₁).2
        have hclos := h𝒪up_clos (eUp q₁).1 (eUp q₁).2
        rw [hshadow_eq {x ∈ rectHull R | x i₁ = (R.upper i₁ : ℝ)} (eUp q₁).1 hsub] at hclos
        refine ⟨by simpa [Q] using hdim, by simpa [Q] using hsub.trans (fun _ h ↦ h.1),
          by simpa [Q, cQ] using hcoord,
          by simp only [cQ, Fin.append_left, Set.mem_Icc]; exact ⟨Int.cast_le.mpr (hR i₁).le,
            le_rfl⟩,
          Or.inl (by simp [cQ]),
          by simpa [Q] using hspecs, by simpa [Q] using hclos⟩
      · obtain ⟨hdim, hsub, hcoord, hspecs⟩ := h𝒪lo_props (eLo q₂).1 (eLo q₂).2
        have hclos := h𝒪lo_clos (eLo q₂).1 (eLo q₂).2
        rw [hshadow_eq {x ∈ rectHull R | x i₁ = (R.lower i₁ : ℝ)} (eLo q₂).1 hsub] at hclos
        refine ⟨by simpa [Q] using hdim, by simpa [Q] using hsub.trans (fun _ h ↦ h.1),
          by simpa [Q, cQ] using hcoord,
          by simp only [cQ, Fin.append_right, Set.mem_Icc]; exact ⟨le_rfl,
            Int.cast_le.mpr (hR i₁).le⟩,
          Or.inr (by simp [cQ]),
          by simpa [Q] using hspecs, by simpa [Q] using hclos⟩
    let obsAB : Finset (Σ _g : supBallFinset n ((2 * P.t + 3) * (P.D + 1)), PkgData n) :=
      nbBall.sigma fun g ↦ st.pa.partAPkgs (freeShift g.1 z) ∪ st.partBPkgs (freeShift g.1 z)
    have hobsAB_card : obsAB.card ≤ P.N₀ * P.bSeq (r + 1) := by
      rw [Finset.card_sigma]
      calc ∑ g ∈ nbBall, (st.pa.partAPkgs (freeShift g.1 z) ∪ st.partBPkgs (freeShift g.1 z)).card
          ≤ ∑ _g ∈ nbBall, P.bSeq (r + 1) := Finset.sum_le_sum fun g hg ↦ by
            have hgc : freeShift g.1 z ∈ F.cornerSet :=
              (F.mem_nearbyFinset_iff.mp (Finset.mem_filter.mp hg).2).2.1
            have hA := (st.pa.partA_card_le _ hgc).trans (Nat.sub_le _ _)
            have hB := st.partB_card_le _ hgc
            calc (st.pa.partAPkgs _ ∪ st.partBPkgs _).card
                ≤ (st.pa.partAPkgs _).card + (st.partBPkgs _).card := Finset.card_union_le _ _
              _ ≤ P.bPrimeSeq (r + 1) + 2 ^ (1 + P.N₀ * P.a * P.bPrimeSeq (r + 1)) :=
                Nat.add_le_add hA hB
              _ = P.bSeq (r + 1) := (P.bSeq_succ r).symm
        _ = nbBall.card * P.bSeq (r + 1) := by simp
        _ ≤ P.N₀ * P.bSeq (r + 1) := Nat.mul_le_mul_right _ hnbBall_card
    let eAB : Fin obsAB.card ≃ obsAB := obsAB.equivFin.symm
    let J : Fin obsAB.card → ℝ × ℝ := fun idx ↦
      let p := (eAB idx).1
      let lo := if 0 < p.2.vec p.2.level then p.2.baseCoord else p.2.baseCoord - (p.2.H : ℝ)
      let hi := if 0 < p.2.vec p.2.level then p.2.baseCoord + (p.2.H : ℝ) else p.2.baseCoord
      (lo + (p.1.1 i₁ : ℝ), hi + (p.1.1 i₁ : ℝ))
    have hpkg_r1 : ∀ (g : supBallFinset n ((2 * P.t + 3) * (P.D + 1))) (pkg : PkgData n),
        g ∈ nbBall → pkg ∈ st.pa.partAPkgs (freeShift g.1 z) ∪ st.partBPkgs (freeShift g.1 z) →
        pkg.level = i₁ ∧ pkg.vec = v₁ ∧ pkg.H = P.H ∧
        (∀ x ∈ pkg.base, x pkg.level = pkg.baseCoord) := fun g pkg hg hp ↦ by
      have hgc : freeShift g.1 z ∈ F.cornerSet :=
        (F.mem_nearbyFinset_iff.mp (Finset.mem_filter.mp hg).2).2.1
      rcases Finset.mem_union.mp hp with hpA | hpB
      · obtain ⟨_, h2, h3, h4, _, h6, _⟩ := st.pa.partA_valid _ hgc pkg hpA
        exact ⟨h2, h3, h4, h6⟩
      · obtain ⟨_, h2, h3, h4, _, h6, _⟩ := st.partB_valid _ hgc pkg hpB
        exact ⟨h2, h3, h4, h6⟩
    have hJ : ∀ idx : Fin obsAB.card,
        (J idx).1 ≤ (J idx).2 ∧ (J idx).2 - (J idx).1 ≤ (P.D : ℝ) / (P.cSeq (r + 1) : ℝ) := by
      intro idx
      let p := (eAB idx).1
      have hp_mem : p ∈ obsAB := (eAB idx).2
      obtain ⟨hl, hv, hH, hbase⟩ := hpkg_r1 p.1 p.2 (Finset.mem_sigma.mp hp_mem).1
        (Finset.mem_sigma.mp hp_mem).2
      have hint := p.2.coord_mem_interval (by rw [hl, hv]; exact hvi₁) hbase
      have hdH : (p.2.H : ℝ) ≤ (P.D : ℝ) / (P.cSeq (r + 1) : ℝ) := by
        rw [hH]
        have h1 := P.one_dir_height_cond hr (P.stepVec_mem k₁)
        have h2 : 0 ≤ 2 * euclidNorm v₁ := mul_nonneg (by norm_num) (euclidNorm_nonneg _)
        linarith
      dsimp only [J, p]; exact ⟨by linarith [hint.1], by linarith [hint.2.1]⟩
    have hside : 3 * ((P.D : ℝ) / (P.cSeq (r + 1) : ℝ)) *
        (2 * (obsAB.card : ℝ) + (k_O : ℝ) + 1) ≤ (R.upper i₁ : ℝ) - (R.lower i₁ : ℝ) := by
      have hR_len : (P.D : ℝ) ≤ (R.upper i₁ : ℝ) - (R.lower i₁ : ℝ) := by
        have h1 : (R.sideLen i₁ : ℝ) = (R.upper i₁ : ℝ) - (R.lower i₁ : ℝ) := by
          exact_mod_cast R.natCast_sideLen i₁
        rcases F.reg_sideLen z i₁ with h | h <;> rw [h] at h1 <;> push_cast at h1 <;> linarith
      have hm_le : (obsAB.card : ℝ) ≤ (P.N₀ : ℝ) * (P.bSeq (r + 1) : ℝ) := by
        exact_mod_cast hobsAB_card
      have hk_le : (k_O : ℝ) ≤ (2 ^ (1 + P.N₀ * P.a * P.bPrimeSeq (r + 1)) : ℝ) := by
        exact_mod_cast hk_bound
      have hd_nn : 0 ≤ (P.D : ℝ) / (P.cSeq (r + 1) : ℝ) := by positivity
      have h1 : 3 * ((P.D : ℝ) / (P.cSeq (r + 1) : ℝ)) *
            (2 * (obsAB.card : ℝ) + (k_O : ℝ) + 1) ≤
          3 * ((P.D : ℝ) / (P.cSeq (r + 1) : ℝ)) *
            (2 * ((P.N₀ * P.bSeq (r + 1) + 2 : ℕ) : ℝ) +
              (2 ^ (1 + P.N₀ * P.a * P.bPrimeSeq (r + 1)) : ℝ) + 1) := by
        push_cast; gcongr; linarith
      exact (h1.trans (P.succ_side_cond hr)).trans hR_len
    obtain ⟨a_vec, hP_strip, hP_sep, hPJ_sep⟩ :=
      exists_disjoint_shifted_packages_one_dir_real P.hn hk_pos i₁
        (div_pos (Nat.cast_pos.mpr P.one_le_D) (Nat.cast_pos.mpr (P.one_le_cSeq (r + 1))))
        (Nat.cast_nonneg P.H) R hvi₁ (P.one_dir_height_cond hr (P.stepVec_mem k₁)) Q
        (fun q ↦ ⟨cQ q, (hQ_props q).2.2.2.1, (hQ_props q).2.2.1⟩) J hJ hside
    let pkgOf : Fin k_O → PkgData n := fun q ↦
      ⟨i₁, r + 1, v₁, (fun y ↦ y + (a_vec q : ℝ) • intToEuclid v₁) '' Q q,
        cQ q + (a_vec q : ℝ) * (v₁ i₁ : ℝ), P.H⟩
    let out : Finset (PkgData n) := Finset.univ.image pkgOf
    refine ⟨out, (Finset.card_image_le.trans (by simp [k_O])).trans hk_bound, ?_, ?_, ?_, ?_⟩
    · intro pkg hpkg
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hpkg
      obtain ⟨hdim, hsub, hcoord, _, hc_or, hspecs, hclos⟩ := hQ_props q
      refine ⟨rfl, rfl, rfl, rfl, Q q, cQ q, a_vec q,
        hdim, hsub, hcoord, hc_or, hspecs, hclos, rfl, rfl, fun x hx ↦ ?_⟩
      rw [PkgData.euclidSet_def] at hx
      exact hP_strip q x hx
    · intro pkg₁ hpkg₁ pkg₂ hpkg₂ hne
      obtain ⟨q₁, _, rfl⟩ := Finset.mem_image.mp hpkg₁
      obtain ⟨q₂, _, rfl⟩ := Finset.mem_image.mp hpkg₂
      have hq_ne : q₁ ≠ q₂ := fun h ↦ hne (congrArg pkgOf h)
      rw [PkgData.euclidSet_def, PkgData.euclidSet_def]
      exact hP_sep q₁ q₂ hq_ne
    · intro pkg hpkg g hg_snap prev hprev
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hpkg
      have hg_nb : g ∈ nbBall :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ g, (hnearby_iff g).mp hg_snap⟩
      have hprevU : prev ∈ st.pa.partAPkgs (freeShift g.1 z) ∪ st.partBPkgs (freeShift g.1 z) :=
        hprev.elim (Finset.mem_union_left _) (Finset.mem_union_right _)
      have hp_mem : (⟨g, prev⟩ : Σ _g : supBallFinset n ((2 * P.t + 3) * (P.D + 1)), PkgData n) ∈
          obsAB := Finset.mem_sigma.mpr ⟨hg_nb, hprevU⟩
      let idx : Fin obsAB.card := eAB.symm ⟨⟨g, prev⟩, hp_mem⟩
      have hidx_eq : (eAB idx).1 = ⟨g, prev⟩ := by simp [idx]
      obtain ⟨hl, hv, _, hbase⟩ := hpkg_r1 g prev hg_nb hprevU
      have hint := (prev.coord_mem_interval (by rw [hl, hv]; exact hvi₁) hbase).2.2
      have hsub_slab : (fun y ↦ y + intToEuclid g.1) '' prev.euclidSet ⊆
          {x : EuclideanSpace ℝ (Fin n) | (J idx).1 ≤ x i₁ ∧ x i₁ ≤ (J idx).2} := by
        rintro _ ⟨x, hx, rfl⟩
        have hx_int := hint x hx
        rw [hl] at hx_int
        dsimp only [J]; rw [hidx_eq]
        simp only [PiLp.add_apply, intToEuclid_apply, Set.mem_ofPred_eq, hl]
        exact ⟨by linarith [hx_int.1], by linarith [hx_int.2]⟩
      rw [PkgData.euclidSet_def]
      exact (hPJ_sep idx q).trans (setEuclidDist_mono subset_rfl hsub_slab)
    · intro x hx
      rcases hx with hU | hL
      · change Crosses (rectUpperFaceHull R i₁) (intToEuclid v₁) x at hU
        rw [rectUpperFaceHull_eq R i₁] at hU
        rcases hcross_shadow {y ∈ rectHull R | y i₁ = (R.upper i₁ : ℝ)} 𝒪_up h𝒪up_cov x hU with
          hA | ⟨O, hO, hcr⟩
        · exact Or.inl hA
        · right
          let q : Fin k_O := (eUp.symm ⟨O, hO⟩).castAdd 𝒪_lo.card
          refine ⟨pkgOf q, Finset.mem_image.mpr ⟨q, Finset.mem_univ q, rfl⟩, ?_⟩
          have hQq : Q q = O := by simp [Q, q]
          rw [← hQq] at hcr
          exact (crosses_translate_image (Q q) (intToEuclid v₁) x (a_vec q : ℝ)).mpr hcr
      · change Crosses (rectLowerFaceHull R i₁) (intToEuclid v₁) x at hL
        rw [rectLowerFaceHull_eq R i₁] at hL
        rcases hcross_shadow {y ∈ rectHull R | y i₁ = (R.lower i₁ : ℝ)} 𝒪_lo h𝒪lo_cov x hL with
          hA | ⟨O, hO, hcr⟩
        · exact Or.inl hA
        · right
          let q : Fin k_O := (eLo.symm ⟨O, hO⟩).natAdd 𝒪_up.card
          refine ⟨pkgOf q, Finset.mem_image.mpr ⟨q, Finset.mem_univ q, rfl⟩, ?_⟩
          have hQq : Q q = O := by simp [Q, q]
          rw [← hQq] at hcr
          exact (crosses_translate_image (Q q) (intToEuclid v₁) x (a_vec q : ℝ)).mpr hcr

private lemma partBPkg_props {n d₀ : ℕ} {S₀ : Set (Fin n → ℤ)}
    (P : ConstructionParams n d₀ S₀) (F : ClopenFramework n P.D P.delta)
    {r : ℕ} (hr : r + 1 < P.Q) {z : addFreePart Bool (Fin n → ℤ)} (hz : z ∈ F.cornerSet)
    {O : Set (EuclideanSpace ℝ (Fin n))} (c_O : ℝ) (a_O : ℤ)
    (hO_dim : IsPolyhedronDim (n - 1) O) (hO_sub : O ⊆ rectHull (F.reg z))
    (hO_coord : ∀ y ∈ O, y (P.stepLevel ⟨r + 1, hr⟩) = c_O)
    {m_O : ℕ} {specs_O : Fin m_O → HalfSpaceSpec n} (hO_eq : O = polyhedronOfSpecs specs_O)
    (hO_W : ∀ j : Fin m_O, ∃ u ∈ P.wFin (2 * r + 3), (specs_O j).normal = intToEuclid u)
    (pkg : PkgData n)
    (hp_l : pkg.level = P.stepLevel ⟨r + 1, hr⟩)
    (hp_v : pkg.vec = P.stepVec ⟨r + 1, hr⟩)
    (hp_H : pkg.H = P.H)
    (hp_base : pkg.base = (fun y ↦ y + (a_O : ℝ) • intToEuclid (P.stepVec ⟨r + 1, hr⟩)) '' O)
    (hp_bc : pkg.baseCoord =
      c_O + (a_O : ℝ) * (P.stepVec ⟨r + 1, hr⟩ (P.stepLevel ⟨r + 1, hr⟩) : ℝ))
    (hp_strip : ∀ x ∈ pkg.euclidSet, ((F.reg z).lower (P.stepLevel ⟨r + 1, hr⟩) : ℝ) ≤
        x (P.stepLevel ⟨r + 1, hr⟩) ∧
      x (P.stepLevel ⟨r + 1, hr⟩) ≤ ((F.reg z).upper (P.stepLevel ⟨r + 1, hr⟩) : ℝ)) :
    IsPolyhedronDim (n - 1) pkg.base ∧
    (∀ x ∈ pkg.base, x pkg.level = pkg.baseCoord) ∧
    IsNDimLeMHedron P.a pkg.euclidSet ∧
    (∃ specs : Fin P.a → HalfSpaceSpec n,
      pkg.euclidSet = polyhedronOfSpecs specs ∧
      ∀ j : Fin P.a, ∃ u ∈ P.wFin (2 * (r + 2)), (specs j).normal = intToEuclid u) ∧
    (∀ i' : Fin n,
      Metric.diam ((fun y : EuclideanSpace ℝ (Fin n) ↦ y i') '' pkg.euclidSet) ≤
        P.lSeq (r + 1) * ((P.D : ℝ) + 1)) ∧
    (∀ x ∈ pkg.euclidSet, ∃ y ∈ rectHull (F.reg z), ∀ i' : Fin n,
      |x i' - y i'| ≤ (P.t : ℝ) * ((P.D : ℝ) + 1) + driftBound n P.D (r + 1)) := by
  let k₁ : Fin P.Q := ⟨r + 1, hr⟩
  let i₁ : Fin n := P.stepLevel k₁
  let v₁ : Fin n → ℤ := P.stepVec k₁
  have hvi₁ : v₁ i₁ ≠ 0 := P.stepVec_coord_ne_zero k₁
  have hdimB : IsPolyhedronDim (n - 1) pkg.base := by
    rw [hp_base]; exact isPolyhedronDim_translate_partB hO_dim _
  have hbase_coord : ∀ x ∈ pkg.base, x pkg.level = pkg.baseCoord := by
    rw [hp_base, hp_l, hp_bc]
    rintro _ ⟨y, hy, rfl⟩
    simp [hO_coord y hy, intToEuclid_apply]
  let w_shift : EuclideanSpace ℝ (Fin n) := (a_O : ℝ) • intToEuclid v₁
  let specs_B : Fin m_O → HalfSpaceSpec n := fun j ↦
    ⟨(specs_O j).point + w_shift, (specs_O j).normal, (specs_O j).normal_ne⟩
  have hB_eq : pkg.base = polyhedronOfSpecs specs_B := by
    rw [hp_base, hO_eq]; ext x; simp only [Set.mem_image, mem_polyhedronOfSpecs]
    refine ⟨?_, fun hx ↦ ⟨x - w_shift, fun j ↦ ?_, sub_add_cancel x w_shift⟩⟩
    · rintro ⟨y, hy, rfl⟩ j
      have heq : y + w_shift - ((specs_O j).point + w_shift) = y - (specs_O j).point := by abel
      rw [heq]; exact hy j
    · have heq : x - w_shift - (specs_O j).point = x - ((specs_O j).point + w_shift) := by abel
      rw [heq]; exact hx j
  have hS0_zero : (0 : Fin n → ℤ) ∉ (P.sFin : Set (Fin n → ℤ)) := fun h0 ↦
    zero_notMem_symGenSet P.hS₀_zero (P.coe_S_fin ▸ h0)
  have hA_zero : (0 : Fin n → ℤ) ∉ P.aFin := fun h0 ↦ by
    have h0' : (0 : Fin n → ℤ) ∈ (P.wFin (2 * P.Q) : Set (Fin n → ℤ)) :=
      P.A_fin_eq ▸ Finset.mem_coe.mpr h0
    rw [P.coe_W_fin] at h0'
    exact zero_notMem_normalsStep hS0_zero (2 * P.Q) h0'
  have he_pos : Combinatorics.Grid.stdBasisVec n i₁ ∈ P.aFin := by
    rw [P.A_fin_eq, ← Finset.mem_coe, P.coe_W_fin]; exact stdBasisVec_mem_normalsStep _ _ i₁
  have he_neg : -Combinatorics.Grid.stdBasisVec n i₁ ∈ P.aFin := by
    rw [P.A_fin_eq, ← Finset.mem_coe, P.coe_W_fin]
    exact neg_mem_normalsStep_of_mem (stdBasisVec_mem_normalsStep _ _ i₁)
  have hcand_W2 : candidatePrimitiveNormals {v₁}
      ((P.wFin (2 * r + 3) : Set (Fin n → ℤ)) ∪
        {Combinatorics.Grid.stdBasisVec n i₁, -Combinatorics.Grid.stdBasisVec n i₁}) ⊆
      normalsStep (P.sFin : Set (Fin n → ℤ)) (2 * (r + 2)) := by
    intro u hu
    rw [show 2 * (r + 2) = (2 * r + 3) + 1 by omega, normalsStep_succ]; right
    rcases (candidatePrimitiveNormals_def _ _ ▸ hu) with ⟨hprim, w₁, hw₁, w₂, hw₂, v, hv, hrest⟩
    rw [candidatePrimitiveNormals_def]
    have hmem : ∀ w ∈ (P.wFin (2 * r + 3) : Set (Fin n → ℤ)) ∪
        {Combinatorics.Grid.stdBasisVec n i₁, -Combinatorics.Grid.stdBasisVec n i₁},
        w ∈ normalsStep (P.sFin : Set (Fin n → ℤ)) (2 * r + 3) := fun w hw ↦ by
      rcases hw with h | h
      · rwa [P.coe_W_fin] at h
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
        rcases h with rfl | rfl
        · exact stdBasisVec_mem_normalsStep _ (2 * r + 3) i₁
        · exact neg_mem_normalsStep_of_mem (stdBasisVec_mem_normalsStep _ (2 * r + 3) i₁)
    have hv' : v ∈ (P.sFin : Set (Fin n → ℤ)) := by
      rw [Set.mem_singleton_iff] at hv; subst hv; exact Finset.mem_coe.mpr (P.stepVec_mem k₁)
    exact ⟨hprim, w₁, hmem w₁ hw₁, w₂, hmem w₂ hw₂, v, hv', hrest⟩
  have hcand_sub : candidatePrimitiveNormals {v₁}
      ((P.wFin (2 * r + 3) : Set (Fin n → ℤ)) ∪
        {Combinatorics.Grid.stdBasisVec n i₁, -Combinatorics.Grid.stdBasisVec n i₁}) ⊆
      (P.aFin : Set (Fin n → ℤ)) := fun u hu ↦ by
    rw [P.A_fin_eq, P.coe_W_fin]
    exact normalsStep_mono _ (by omega : 2 * (r + 2) ≤ 2 * P.Q) (hcand_W2 hu)
  obtain ⟨hP_ndim_card, specs_P, hP_eq_specs, _, hP_cases⟩ :=
    polyPackage_isNDimLeMHedron_normals P.hn i₁ pkg.baseCoord
      (fun j ↦ by obtain ⟨u, hu, hju⟩ := hO_W j; exact ⟨u, Finset.mem_coe.mpr hu, hju⟩)
      (hB_eq ▸ hdimB) (hB_eq ▸ fun x hx ↦ by have hb := hbase_coord x hx; rwa [hp_l] at hb)
      hvi₁ (Nat.cast_pos.mpr P.one_le_H) hA_zero he_pos he_neg hcand_sub
  let eCard : Fin P.a ≃ Fin P.aFin.card := finCongr P.a_eq
  let specs_P' : Fin P.a → HalfSpaceSpec n := fun j ↦ specs_P (eCard j)
  have hP_eq_euclid : pkg.euclidSet =
      polyPackage (polyhedronOfSpecs specs_B) (intToEuclid v₁) i₁ (P.H : ℝ) := by
    rw [PkgData.euclidSet_def, hp_l, hp_v, hp_H, hB_eq]
  have hP_eq_specs' : pkg.euclidSet = polyhedronOfSpecs specs_P' := by
    rw [hP_eq_euclid, hP_eq_specs]; ext x; simp only [mem_polyhedronOfSpecs, specs_P']
    exact ⟨fun hx j ↦ hx (eCard j), fun hx j ↦ by simpa using hx (eCard.symm j)⟩
  refine ⟨hdimB, hbase_coord, P.a_eq ▸ (hP_eq_euclid ▸ hP_ndim_card),
    ⟨specs_P', hP_eq_specs', fun j ↦ ?_⟩, fun i' ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨u, hu_eq, hu_c⟩ := hP_cases (eCard j)
    refine ⟨u, ?_, hu_eq⟩
    rw [← Finset.mem_coe, P.coe_W_fin]
    rcases hu_c with rfl | rfl | hcand
    · exact stdBasisVec_mem_normalsStep _ (2 * (r + 2)) i₁
    · exact neg_mem_normalsStep_of_mem (stdBasisVec_mem_normalsStep _ (2 * (r + 2)) i₁)
    · exact hcand_W2 hcand
  · have hdiam_B : Metric.diam ((fun y : EuclideanSpace ℝ (Fin n) ↦ y i') '' pkg.base) ≤
        (P.D : ℝ) + 1 := by
      refine Metric.diam_le_of_forall_dist_le (by positivity) ?_
      rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩
      rw [hp_base] at hy₁ hy₂
      obtain ⟨u₁, hu₁, rfl⟩ := hy₁
      obtain ⟨u₂, hu₂, rfl⟩ := hy₂
      rw [Real.dist_eq]; simp only [PiLp.add_apply, add_sub_add_right_eq_sub, abs_le]
      have h1 := mem_rectHull_iff.mp (hO_sub hu₁) i'
      have h2 := mem_rectHull_iff.mp (hO_sub hu₂) i'
      have hloR : ((F.reg z).lower i' : ℝ) = 0 := by
        exact_mod_cast F.reg_lower_of_mem_cornerSet hz i'
      have hupR : ((F.reg z).upper i' : ℝ) ≤ (P.D : ℝ) + 1 := by
        exact_mod_cast (F.reg_upper_le_of_mem_cornerSet hz i').2
      exact ⟨by linarith, by linarith⟩
    have hdiam_pkg := polyPackage_coord_diam_le hdimB.nonempty hdimB.isBounded
      (fun x hx ↦ by have hb := hbase_coord x hx; rwa [hp_l] at hb) hvi₁ (Nat.cast_nonneg P.H) i'
    have h2 : (P.H : ℝ) * (intVecSupNorm v₁ : ℝ) ≤ (P.H : ℝ) * (P.t : ℝ) :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (P.supNorm_le_t v₁ (P.stepVec_mem k₁)))
        (Nat.cast_nonneg P.H)
    have h1Ht : 1 + (P.H : ℝ) * (P.t : ℝ) ≤ P.lSeq (r + 1) := by
      rw [P.lSeq_succ r, P.lPrimeSeq_succ r]
      have := P.one_le_lSeq r
      have : 0 ≤ 2 * (P.lam : ℝ) / (P.cPrimeSeq (r + 1) : ℝ) := by positivity
      have : 0 ≤ (P.lam : ℝ) / (8 * (P.a : ℝ) * (P.cPrimeSeq (r + 1) : ℝ)) := by positivity
      linarith
    have hD_le : (P.D : ℝ) ≤ P.lSeq (r + 1) * (P.D : ℝ) :=
      le_mul_of_one_le_left (Nat.cast_nonneg P.D) (P.one_le_lSeq (r + 1))
    have hl_split : P.lSeq (r + 1) * ((P.D : ℝ) + 1) =
        P.lSeq (r + 1) * (P.D : ℝ) + P.lSeq (r + 1) := by ring
    rw [PkgData.euclidSet_def, hp_l, hp_v, hp_H]
    linarith
  · have hp_strip' : ∀ y ∈ polyPackage ((fun u ↦ u + (a_O : ℝ) • intToEuclid v₁) '' O)
        (intToEuclid v₁) i₁ (P.H : ℝ),
        ((F.reg z).lower i₁ : ℝ) ≤ y i₁ ∧ y i₁ ≤ ((F.reg z).upper i₁ : ℝ) := fun y hy ↦
      hp_strip y (by rwa [PkgData.euclidSet_def, hp_l, hp_v, hp_H, hp_base])
    have hx' : x ∈ polyPackage ((fun u ↦ u + (a_O : ℝ) • intToEuclid v₁) '' O)
        (intToEuclid v₁) i₁ (P.H : ℝ) := by
      rwa [PkgData.euclidSet_def, hp_l, hp_v, hp_H, hp_base] at hx
    obtain ⟨y, hyR, hxy⟩ := polyPackage_linf_dist_le_rectHull (F.reg z) hO_sub hO_coord
      hvi₁ a_O (P.H : ℝ) hp_strip' x hx'
    refine ⟨y, hyR, fun i' ↦ (hxy i').trans ?_⟩
    have hv_sup : (intVecSupNorm v₁ : ℝ) ≤ (P.t : ℝ) :=
      Nat.cast_le.mpr (P.supNorm_le_t v₁ (P.stepVec_mem k₁))
    have hside_le : ((F.reg z).upper i₁ : ℝ) - ((F.reg z).lower i₁ : ℝ) ≤ (P.D : ℝ) + 1 := by
      have h1 : ((F.reg z).sideLen i₁ : ℝ) =
        ((F.reg z).upper i₁ : ℝ) - ((F.reg z).lower i₁ : ℝ) := by
        exact_mod_cast (F.reg z).natCast_sideLen i₁
      rcases F.reg_sideLen z i₁ with h | h <;> rw [h] at h1 <;> push_cast at h1 <;> linarith
    have hdr_nn : 0 ≤ driftBound n P.D (r + 1) := driftBound_nonneg n P.D (r + 1)
    have hmul : (intVecSupNorm v₁ : ℝ) *
        (((F.reg z).upper i₁ : ℝ) - ((F.reg z).lower i₁ : ℝ)) ≤
        (P.t : ℝ) * ((P.D : ℝ) + 1) :=
      mul_le_mul hv_sup hside_le (sub_nonneg.mpr (Int.cast_le.mpr (F.reg_nondegen z i₁).le))
        (Nat.cast_nonneg P.t)
    linarith

private lemma sep_newPartB_prev {n d₀ : ℕ} {S₀ : Set (Fin n → ℤ)}
    {P : ConstructionParams n d₀ S₀} {F : ClopenFramework n P.D P.delta}
    {r : ℕ} {hr : r + 1 < P.Q} {hlev : P.stepLevel ⟨r + 1, hr⟩ ≠ ⟨0, P.hn⟩}
    (pa : PartAState P F r hr hlev)
    (curPartBPkgs : addFreePart Bool (Fin n → ℤ) → Finset (PkgData n))
    {z₁ z₂ : addFreePart Bool (Fin n → ℤ)} (hz₂ : z₂ ∈ F.cornerSet)
    {g : Fin n → ℤ} (hg : freeShift g z₁ = z₂) (hg_nb : g ∈ F.nearbyFinset P.t z₁)
    {pkg₁ : PkgData n} {O : Set (EuclideanSpace ℝ (Fin n))} {a_O : ℤ}
    (hp_l : pkg₁.level = P.stepLevel ⟨r + 1, hr⟩)
    (hp_v : pkg₁.vec = P.stepVec ⟨r + 1, hr⟩)
    (hp_H : pkg₁.H = P.H)
    (hp_base : pkg₁.base =
      (fun y ↦ y + (a_O : ℝ) • intToEuclid (P.stepVec ⟨r + 1, hr⟩)) '' O)
    (hO_clos : O ⊆ closure {y ∈ O | ¬ CrossesAnySnapA
      (partBSnapOf F P.t pa.partAPkgs curPartBPkgs z₁) (P.stepVec ⟨r + 1, hr⟩) y})
    {prev : PkgData n} (hprev : prev ∈ pa.prevState.pkgs z₂) :
    ENNReal.ofReal ((P.D : ℝ) / (P.cSeq (r + 1) : ℝ)) ≤
      setEuclidDist pkg₁.euclidSet ((fun y ↦ y + intToEuclid g) '' prev.euclidSet) := by
  classical
  let v₁ : Fin n → ℤ := P.stepVec ⟨r + 1, hr⟩
  let snap₁ := partBSnapOf F P.t pa.partAPkgs curPartBPkgs z₁
  have hg_ball : g ∈ supBallFinset n ((2 * P.t + 3) * (P.D + 1)) :=
    mem_supBallFinset_iff.mpr (F.mem_nearbyFinset_iff.mp hg_nb).1
  have hg_snap : isNearbyInSnap snap₁ ⟨g, hg_ball⟩ := by
    obtain ⟨_, hc, u, hu, w, hw, hd⟩ := F.mem_nearbyFinset_iff.mp hg_nb
    exact ⟨decide_eq_true hc, u, hu, w, hw, hd⟩
  obtain ⟨specs, hprev_eq, _, hcov⟩ := pa.partA_cover z₂ hz₂ prev hprev
  have hc_le : (P.D : ℝ) / (P.cSeq (r + 1) : ℝ) ≤ (P.D : ℝ) / (P.cPrimeSeq (r + 1) : ℝ) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg P.D)
      (Nat.cast_pos.mpr (P.one_le_cPrimeSeq_succ r))
      (Nat.cast_le.mpr (P.cPrimeSeq_lt_cSeq r).le)
  rw [ofReal_le_setEuclidDist_iff]
  rintro x hx _ ⟨w, hw, rfl⟩
  rw [PkgData.euclidSet_def, hp_l, hp_v, hp_H, hp_base, mem_polyPackage] at hx
  obtain ⟨t, _, _, ⟨y, hyO, rfl⟩, rfl⟩ := hx
  let s_shift : ℝ := (a_O : ℝ) + t
  have hx_eq : y + (a_O : ℝ) • intToEuclid v₁ + t • intToEuclid v₁ =
      y + s_shift • intToEuclid v₁ := by
    simp only [s_shift, add_smul, add_assoc]
  rw [hx_eq]
  have hge_c' : ∀ u ∈ closure {y₀ ∈ O | ¬ CrossesAnySnapA snap₁ v₁ y₀},
      (P.D : ℝ) / (P.cPrimeSeq (r + 1) : ℝ) ≤
        dist (u + s_shift • intToEuclid v₁) (w + intToEuclid g) := by
    have hclosed : IsClosed {u : EuclideanSpace ℝ (Fin n) |
        (P.D : ℝ) / (P.cPrimeSeq (r + 1) : ℝ) ≤
          dist (u + s_shift • intToEuclid v₁) (w + intToEuclid g)} :=
      isClosed_le continuous_const ((continuous_id.add continuous_const).dist continuous_const)
    refine closure_minimal ?_ hclosed
    rintro y₀ ⟨_, hy₀_not⟩
    by_contra hlt
    rw [Set.mem_ofPred_eq, not_le] at hlt
    have hdist_sub : dist ((y₀ + s_shift • intToEuclid v₁) - intToEuclid g) w ≤
        (P.D : ℝ) / (P.cPrimeSeq (r + 1) : ℝ) := by
      have heq : dist ((y₀ + s_shift • intToEuclid v₁) - intToEuclid g) w =
          dist (y₀ + s_shift • intToEuclid v₁) (w + intToEuclid g) := by
        simp only [dist_eq_norm]; congr 1; abel
      rw [heq]; exact hlt.le
    have hext : (y₀ + s_shift • intToEuclid v₁) - intToEuclid g ∈
        polyExtension ((P.D : ℝ) / (P.cPrimeSeq (r + 1) : ℝ)) specs :=
      mem_polyExtension_of_dist_le (hprev_eq ▸ hw) hdist_sub
    have hcr_ext : Crosses (polyExtension ((P.D : ℝ) / (P.cPrimeSeq (r + 1) : ℝ)) specs)
        (intToEuclid v₁) (y₀ - intToEuclid g) := by
      refine crosses_iff.mpr ⟨s_shift, ?_⟩
      have heq : (y₀ - intToEuclid g) + s_shift • intToEuclid v₁ =
          (y₀ + s_shift • intToEuclid v₁) - intToEuclid g := by abel
      rwa [heq]
    obtain ⟨pkgA, hpkgA, hcr⟩ := hcov (y₀ - intToEuclid g) hcr_ext
    obtain ⟨t', ht'⟩ := crosses_iff.mp hcr
    have hcr_img : Crosses ((fun p ↦ p + intToEuclid g) '' pkgA.base) (intToEuclid v₁) y₀ := by
      refine crosses_iff.mpr ⟨t', (y₀ - intToEuclid g) + t' • intToEuclid v₁, ht', ?_⟩
      abel
    have hpkgA_snap : pkgA ∈ (snap₁.2 ⟨g, hg_ball⟩).2.2.1 := by
      simpa [snap₁, partBSnapOf, hg] using hpkgA
    exact hy₀_not ⟨⟨g, hg_ball⟩, hg_snap, pkgA, hpkgA_snap, hcr_img⟩
  exact hc_le.trans (hge_c' y (hO_clos hyO))

/-- Advance one substep `s → s + 1` in Part B of round `r + 1`. -/
noncomputable def advancePartBSubstep {n d₀ : ℕ} {S₀ : Set (Fin n → ℤ)}
    {P : ConstructionParams n d₀ S₀} {F : ClopenFramework n P.D P.delta}
    {r : ℕ} {hr : r + 1 < P.Q} {hlev : P.stepLevel ⟨r + 1, hr⟩ ≠ ⟨0, P.hn⟩}
    {s : ℕ} {hs : s ≤ F.K}
    (st : PartBState P F r hr hlev s hs) (hs_lt : s < F.K) :
    PartBState P F r hr hlev (s + 1) hs_lt := by
  classical
  let s₀ : Fin F.K := ⟨s, hs_lt⟩
  let k₁ : Fin P.Q := ⟨r + 1, hr⟩
  let snapFn : addFreePart Bool (Fin n → ℤ) → PartBSnap n P.t P.D :=
    partBSnapOf F P.t st.pa.partAPkgs st.partBPkgs
  let newFn : PartBSnap n P.t P.D → Finset (PkgData n) := partBNewPkgs P r hr
  let nextPartBPkgs : addFreePart Bool (Fin n → ℤ) → Finset (PkgData n) :=
    fun z ↦ if z ∈ F.X s₀ then st.partBPkgs z ∪ newFn (snapFn z) else st.partBPkgs z
  have hvalid_at : ∀ z ∈ F.X s₀, ValidPartBOutput P r hr (snapFn z) (newFn (snapFn z)) :=
    fun z hzX ↦ by
      have hz : z ∈ F.cornerSet := by rw [F.cornerSet_def]; exact F.X_subset s₀ hzX
      have hex := exists_validPartBOutput st hz
      dsimp only [newFn, partBNewPkgs]
      rw [dite_eq_left hex]
      exact hex.choose_spec
  have hnew_prop : ∀ z ∈ F.X s₀, ∀ pkg ∈ newFn (snapFn z),
      pkg.roundIdx = r + 1 ∧ pkg.level = P.stepLevel k₁ ∧ pkg.vec = P.stepVec k₁ ∧
      pkg.H = P.H ∧ IsPolyhedronDim (n - 1) pkg.base ∧
      (∀ x ∈ pkg.base, x pkg.level = pkg.baseCoord) ∧
      IsNDimLeMHedron P.a pkg.euclidSet ∧
      (∃ specs : Fin P.a → HalfSpaceSpec n,
        pkg.euclidSet = polyhedronOfSpecs specs ∧
        ∀ j : Fin P.a, ∃ u ∈ P.wFin (2 * (r + 2)), (specs j).normal = intToEuclid u) ∧
      (∀ i' : Fin n,
        Metric.diam ((fun y : EuclideanSpace ℝ (Fin n) ↦ y i') '' pkg.euclidSet) ≤
          P.lSeq (r + 1) * ((P.D : ℝ) + 1)) ∧
      (∀ x ∈ pkg.euclidSet, ∃ y ∈ rectHull (F.reg z), ∀ i' : Fin n,
        |x i' - y i'| ≤ (P.t : ℝ) * ((P.D : ℝ) + 1) + driftBound n P.D (r + 1)) := by
    intro z hzX pkg hpkg
    have hz : z ∈ F.cornerSet := by rw [F.cornerSet_def]; exact F.X_subset s₀ hzX
    obtain ⟨hr_eq, hl_eq, hv_eq, hH_eq, O, c_O, a_O, hO_dim, hO_sub, hO_coord, _,
      ⟨m_O, specs_O, hO_eq, hO_W⟩, _, hp_base, hp_bc, hp_strip⟩ :=
      (hvalid_at z hzX).2.1 pkg hpkg
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
      partBPkg_props P F hr hz c_O a_O hO_dim hO_sub hO_coord hO_eq hO_W pkg
        hl_eq hv_eq hH_eq hp_base hp_bc hp_strip
    exact ⟨hr_eq, hl_eq, hv_eq, hH_eq, h1, h2, h3, h4, h5, h6⟩
  have hloc : IsLocallyConstant nextPartBPkgs := by
    have hsnap_lc : IsLocallyConstant snapFn :=
      isLocallyConstant_partBSnapOf F P.t st.pa.partA_locConst st.partB_locConst
    have hunion_lc : IsLocallyConstant (fun z ↦ st.partBPkgs z ∪ newFn (snapFn z)) :=
      (st.partB_locConst.prodMk (hsnap_lc.comp newFn)).comp (fun p ↦ p.1 ∪ p.2)
    exact isLocallyConstant_ite_clopen (F.X_clopen s₀) hunion_lc st.partB_locConst
  refine
    { pa := st.pa
      partBPkgs := nextPartBPkgs
      partB_locConst := hloc
      partB_empty_outside := fun z hz ↦ by
        have hnotX : z ∉ F.X s₀ := fun h ↦ hz (by rw [F.cornerSet_def]; exact F.X_subset s₀ h)
        dsimp only [nextPartBPkgs]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnotX)]
        exact st.partB_empty_outside z hz
      partB_empty_later := fun z hz s' hs' hs_le ↦ by
        have hne : s' ≠ s₀ := fun h ↦ by subst h; change s + 1 ≤ s at hs_le; omega
        have hnotX : z ∉ F.X s₀ := Set.disjoint_left.mp (F.X_disjoint hne) hs'
        dsimp only [nextPartBPkgs]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnotX)]
        exact st.partB_empty_later z hz s' hs' (by omega)
      partB_card_le := fun z hz ↦ by
        dsimp only [nextPartBPkgs]
        split_ifs with hzX
        · rw [st.partB_empty_later z hz s₀ hzX le_rfl, Finset.empty_union]
          exact (hvalid_at z hzX).1
        · exact st.partB_card_le z hz
      partB_valid := fun z hz pkg hpkg ↦ by
        dsimp only [nextPartBPkgs] at hpkg
        split_ifs at hpkg with hzX
        · rcases Finset.mem_union.mp hpkg with hold | hnew
          · exact st.partB_valid z hz pkg hold
          · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, _, _⟩ := hnew_prop z hzX pkg hnew
            exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
        · exact st.partB_valid z hz pkg hpkg
      partB_diam_le := fun z hz pkg hpkg i' ↦ by
        dsimp only [nextPartBPkgs] at hpkg
        split_ifs at hpkg with hzX
        · rcases Finset.mem_union.mp hpkg with hold | hnew
          · exact st.partB_diam_le z hz pkg hold i'
          · exact (hnew_prop z hzX pkg hnew).2.2.2.2.2.2.2.2.1 i'
        · exact st.partB_diam_le z hz pkg hpkg i'
      partB_prox := fun z hz pkg hpkg x hx ↦ by
        dsimp only [nextPartBPkgs] at hpkg
        split_ifs at hpkg with hzX
        · rcases Finset.mem_union.mp hpkg with hold | hnew
          · exact st.partB_prox z hz pkg hold x hx
          · exact (hnew_prop z hzX pkg hnew).2.2.2.2.2.2.2.2.2 x hx
        · exact st.partB_prox z hz pkg hpkg x hx
      partB_cover := fun z hz ⟨s', hs', hzs'⟩ x hcross ↦ ?_
      partB_sep := fun z₁ hz₁ z₂ hz₂ g hg pkg₁ hpkg₁ pkg₂ hpkg₂ hne ↦ ?_ }
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hs' with hlt | heq
    · obtain ⟨g, hg, pkg, hpkg, hpr, hcr⟩ := st.partB_cover z hz ⟨s', hlt, hzs'⟩ x hcross
      refine ⟨g, hg, pkg, ?_, hpr, hcr⟩
      rcases hpkg with hA | hB
      · exact Or.inl hA
      · refine Or.inr ?_
        dsimp only [nextPartBPkgs]; split_ifs
        · exact Finset.mem_union_left _ hB
        · exact hB
    · have hs_eq : s' = s₀ := Fin.ext heq
      subst hs_eq
      rcases (hvalid_at z hzs').2.2.2.2 x hcross with hA | ⟨pkg, hpkg, hcr⟩
      · obtain ⟨g, hg_snap, pkg, hpkg, hcr⟩ := hA
        have hg_nb : g.1 ∈ F.nearbyFinset P.t z := by
          simp only [isNearbyInSnap, snapFn, partBSnapOf, F.mem_nearbyFinset_iff,
            decide_eq_true_eq] at hg_snap ⊢
          exact ⟨mem_supBallFinset_iff.mp g.2, hg_snap⟩
        have hgc : freeShift g.1 z ∈ F.cornerSet := (F.mem_nearbyFinset_iff.mp hg_nb).2.1
        have hpkgA : pkg ∈ st.pa.partAPkgs (freeShift g.1 z) := by
          simpa [snapFn, partBSnapOf] using hpkg
        exact ⟨g.1, hg_nb, pkg, Or.inl hpkgA,
          (st.pa.partA_valid _ hgc pkg hpkgA).1, hcr⟩
      · have h0_nb : (0 : Fin n → ℤ) ∈ F.nearbyFinset P.t z :=
          F.mem_nearbyFinset_of_dist_le (u := 0) (w := 0) hz (by simpa [freeShift_zero] using hz)
            (F.zero_mem_reg z) (by simpa [freeShift_zero] using F.zero_mem_reg z) (by simp)
        have hpkg_mem : pkg ∈ nextPartBPkgs (freeShift (0 : Fin n → ℤ) z) := by
          dsimp only [nextPartBPkgs]
          rw [freeShift_zero, ite_eq_left_iff.mpr (fun h ↦ absurd hzs' h)]
          exact Finset.mem_union_right _ hpkg
        refine ⟨0, h0_nb, pkg, Or.inr hpkg_mem, (hnew_prop z hzs' pkg hpkg).1, ?_⟩
        simpa [intToEuclid_zero] using hcr
  · have hprox_next : ∀ z ∈ F.cornerSet, ∀ pkg : PkgData n,
        (pkg ∈ st.pa.prevState.pkgs z ∨ pkg ∈ st.pa.partAPkgs z ∨ pkg ∈ nextPartBPkgs z) →
        ∀ x ∈ pkg.euclidSet, ∃ y ∈ rectHull (F.reg z), ∀ i' : Fin n,
          |x i' - y i'| ≤ (P.t : ℝ) * ((P.D : ℝ) + 1) + (3 / 200 : ℝ) * (P.D : ℝ) := by
      intro z hz pkg hpkg x hx
      have hdr_le : ∀ d : ℕ, driftBound n P.D d ≤ (3 / 200 : ℝ) * (P.D : ℝ) := fun d ↦ by
        refine (driftBound_le n P.D d).trans ?_; split_ifs <;> [positivity; exact le_rfl]
      rcases hpkg with hprev | hA | hB'
      · exact st.pa.prevState.prox_le_global hz hprev hx
      · obtain ⟨y, hyR, hxy⟩ := st.pa.partA_prox z hz pkg hA x hx
        exact ⟨y, hyR, fun i' ↦ (hxy i').trans (by linarith [hdr_le (r + 1)])⟩
      · dsimp only [nextPartBPkgs] at hB'
        split_ifs at hB' with hzX
        · rcases Finset.mem_union.mp hB' with hB | hnew
          · obtain ⟨y, hyR, hxy⟩ := st.partB_prox z hz pkg hB x hx
            exact ⟨y, hyR, fun i' ↦ (hxy i').trans (by linarith [hdr_le (r + 1)])⟩
          · obtain ⟨y, hyR, hxy⟩ := (hnew_prop z hzX pkg hnew).2.2.2.2.2.2.2.2.2 x hx
            exact ⟨y, hyR, fun i' ↦ (hxy i').trans (by linarith [hdr_le (r + 1)])⟩
        · obtain ⟨y, hyR, hxy⟩ := st.partB_prox z hz pkg hB' x hx
          exact ⟨y, hyR, fun i' ↦ (hxy i').trans (by linarith [hdr_le (r + 1)])⟩
    have hsep_new_any : ∀ z₁ ∈ F.cornerSet, ∀ z₂ ∈ F.cornerSet, ∀ g : Fin n → ℤ,
        freeShift g z₁ = z₂ → z₁ ∈ F.X s₀ →
        ∀ pkg₁ ∈ newFn (snapFn z₁),
        ∀ pkg₂ : PkgData n,
        (pkg₂ ∈ st.pa.prevState.pkgs z₂ ∨ pkg₂ ∈ st.pa.partAPkgs z₂ ∨
          pkg₂ ∈ nextPartBPkgs z₂) →
        (z₁ ≠ z₂ ∨ pkg₁ ≠ pkg₂) →
        ENNReal.ofReal ((P.D : ℝ) / (P.cSeq (r + 1) : ℝ)) ≤
          setEuclidDist pkg₁.euclidSet ((fun y ↦ y + intToEuclid g) '' pkg₂.euclidSet) := by
      intro z₁ hz₁ z₂ hz₂ g hg hz₁X pkg₁ hpkg₁ pkg₂ hpkg₂ hne
      by_cases hg_nb : g ∈ F.nearbyFinset P.t z₁
      · obtain ⟨_, h_prop, h_pair, h_slab, _⟩ := hvalid_at z₁ hz₁X
        have hg_ball : g ∈ supBallFinset n ((2 * P.t + 3) * (P.D + 1)) :=
          mem_supBallFinset_iff.mpr (F.mem_nearbyFinset_iff.mp hg_nb).1
        have hg_snap : isNearbyInSnap (snapFn z₁) ⟨g, hg_ball⟩ := by
          obtain ⟨_, hc, u, hu, w, hw, hd⟩ := F.mem_nearbyFinset_iff.mp hg_nb
          exact ⟨decide_eq_true hc, u, hu, w, hw, hd⟩
        have hsep_prev : ∀ prev ∈ st.pa.prevState.pkgs z₂,
            ENNReal.ofReal ((P.D : ℝ) / (P.cSeq (r + 1) : ℝ)) ≤
              setEuclidDist pkg₁.euclidSet ((fun y ↦ y + intToEuclid g) '' prev.euclidSet) := by
          intro prev hprev
          obtain ⟨_, hl, hv, hH, O, _, a_O, _, _, _, _, _, hO_clos, hp_base, _, _⟩ :=
            h_prop pkg₁ hpkg₁
          exact sep_newPartB_prev st.pa st.partBPkgs hz₂ hg hg_nb hl hv hH hp_base
            hO_clos hprev
        by_cases hz_eq : z₁ = z₂
        · subst hz_eq
          have hg0 : g = 0 := eq_zero_of_freeShift_eq hg
          subst hg0
          have hsim : (fun y ↦ y + intToEuclid (0 : Fin n → ℤ)) '' pkg₂.euclidSet =
              pkg₂.euclidSet := by simp [intToEuclid_zero]
          rw [hsim]
          rcases hpkg₂ with hprev₂ | hA₂ | hB₂
          · rw [← hsim]; exact hsep_prev pkg₂ hprev₂
          · have hsnap_mem : pkg₂ ∈ (snapFn z₁ |>.2 ⟨0, hg_ball⟩).2.2.1 := by
              simpa [snapFn, partBSnapOf, freeShift_zero] using hA₂
            have hsl := h_slab pkg₁ hpkg₁ ⟨0, hg_ball⟩ hg_snap pkg₂ (Or.inl hsnap_mem)
            rwa [hsim] at hsl
          · have hnew₂ : pkg₂ ∈ newFn (snapFn z₁) := by
              dsimp only [nextPartBPkgs] at hB₂
              rwa [ite_eq_left_iff.mpr (fun h ↦ absurd hz₁X h),
                st.partB_empty_later z₁ hz₁ s₀ hz₁X le_rfl, Finset.empty_union] at hB₂
            exact h_pair pkg₁ hpkg₁ pkg₂ hnew₂ (hne.resolve_left (fun h ↦ h rfl))
        · have hz₂_notX : z₂ ∉ F.X s₀ := fun h ↦
            not_mem_nearbyFinset_of_mem_X P F hz₁X h hz_eq hg hg_nb
          have hnext₂ : nextPartBPkgs z₂ = st.partBPkgs z₂ := by
            dsimp only [nextPartBPkgs]; exact ite_eq_right_iff.mpr (fun h ↦ absurd h hz₂_notX)
          rw [hnext₂] at hpkg₂
          rcases hpkg₂ with hprev₂ | hA₂ | hB₂
          · exact hsep_prev pkg₂ hprev₂
          · have hsnap_mem : pkg₂ ∈ (snapFn z₁ |>.2 ⟨g, hg_ball⟩).2.2.1 := by
              simpa [snapFn, partBSnapOf, hg] using hA₂
            exact h_slab pkg₁ hpkg₁ ⟨g, hg_ball⟩ hg_snap pkg₂ (Or.inl hsnap_mem)
          · have hsnap_mem : pkg₂ ∈ (snapFn z₁ |>.2 ⟨g, hg_ball⟩).2.2.2 := by
              simpa [snapFn, partBSnapOf, hg] using hB₂
            exact h_slab pkg₁ hpkg₁ ⟨g, hg_ball⟩ hg_snap pkg₂ (Or.inr hsnap_mem)
      · have hdist0 := setEuclidDist_gt_of_not_mem_nearbyFinset P F hz₁ hz₂ hg hg_nb
          (fun x hx ↦ hprox_next z₁ hz₁ pkg₁
            (Or.inr (Or.inr (by
              dsimp only [nextPartBPkgs]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hz₁X h)]
              exact Finset.mem_union_right _ hpkg₁))) x hx)
          (fun x hx ↦ hprox_next z₂ hz₂ pkg₂ hpkg₂ x hx)
        have hc_le : (P.D : ℝ) / (P.cSeq (r + 1) : ℝ) ≤ (P.D : ℝ) / (P.cSeq 0 : ℝ) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg P.D)
            (Nat.cast_pos.mpr P.one_le_cSeq_zero)
            (Nat.cast_le.mpr (P.cSeq_mono (Nat.zero_le (r + 1))))
        exact (ENNReal.ofReal_le_ofReal hc_le).trans hdist0
    have hsplit_mem : ∀ z (pkg : PkgData n),
        (pkg ∈ st.pa.prevState.pkgs z ∨ pkg ∈ st.pa.partAPkgs z ∨ pkg ∈ nextPartBPkgs z) →
        (z ∈ F.X s₀ ∧ pkg ∈ newFn (snapFn z)) ∨
        (pkg ∈ st.pa.prevState.pkgs z ∨ pkg ∈ st.pa.partAPkgs z ∨ pkg ∈ st.partBPkgs z) :=
      fun z pkg hp ↦ by
        rcases hp with hprev | hA | hB'
        · exact Or.inr (Or.inl hprev)
        · exact Or.inr (Or.inr (Or.inl hA))
        · dsimp only [nextPartBPkgs] at hB'
          split_ifs at hB' with hzX
          · rcases Finset.mem_union.mp hB' with hB | hnew
            · exact Or.inr (Or.inr (Or.inr hB))
            · exact Or.inl ⟨hzX, hnew⟩
          · exact Or.inr (Or.inr (Or.inr hB'))
    rcases hsplit_mem z₁ pkg₁ hpkg₁ with ⟨hz₁X, hnew₁⟩ | hold₁
    · exact hsep_new_any z₁ hz₁ z₂ hz₂ g hg hz₁X pkg₁ hnew₁ pkg₂ hpkg₂ hne
    · rcases hsplit_mem z₂ pkg₂ hpkg₂ with ⟨hz₂X, hnew₂⟩ | hold₂
      · rw [← setEuclidDist_shift_symm]
        exact hsep_new_any z₂ hz₂ z₁ hz₁ (-g) (by rw [← hg, freeShift_neg_add])
          hz₂X pkg₂ hnew₂ pkg₁ hpkg₁ (hne.imp Ne.symm Ne.symm)
      · exact st.partB_sep z₁ hz₁ z₂ hz₂ g hg pkg₁ hold₁ pkg₂ hold₂ hne

/-- Convert a completed `PartBState P F r hr hlev F.K le_rfl` into a completed `RoundState` at
round `r + 1`. -/
noncomputable def finishPartB {n d₀ : ℕ} {S₀ : Set (Fin n → ℤ)}
    {P : ConstructionParams n d₀ S₀} {F : ClopenFramework n P.D P.delta}
    {r : ℕ} {hr : r + 1 < P.Q} {hlev : P.stepLevel ⟨r + 1, hr⟩ ≠ ⟨0, P.hn⟩}
    (st : PartBState P F r hr hlev F.K le_rfl) :
    RoundState P F (r + 1) hr F.K le_rfl := by
  classical
  refine
    { pkgs := fun z ↦ st.pa.prevState.pkgs z ∪ st.pa.partAPkgs z ∪ st.partBPkgs z
      locConst := ((st.pa.prevState.locConst.prodMk st.pa.partA_locConst).prodMk
        st.partB_locConst).comp (fun p ↦ p.1.1 ∪ p.1.2 ∪ p.2)
      empty_outside := fun z hz ↦ by
        simp [st.pa.prevState.empty_outside z hz, st.pa.partA_empty_outside z hz,
          st.partB_empty_outside z hz]
      valid := fun z hz pkg hpkg ↦ by
        have hnot_later : ∀ s' : Fin F.K, z ∈ F.X s' → F.K ≤ s'.1 → pkg.roundIdx < r + 1 :=
          fun s' _ hs' ↦ by have := s'.isLt; omega
        rcases Finset.mem_union.mp hpkg with hAB | hB
        · rcases Finset.mem_union.mp hAB with hprev | hA
          · obtain ⟨h1, _, h3, h4, h5, h6, h7, h8⟩ := st.pa.prevState.valid z hz pkg hprev
            exact ⟨Nat.le_succ_of_le h1, hnot_later, h3, h4, h5, h6, h7, h8⟩
          · obtain ⟨h1, h2, h3, h4, h5, h6, _, h8, ⟨specs, hsp1, hsp2⟩⟩ :=
              st.pa.partA_valid z hz pkg hA
            exact ⟨h1.le, hnot_later, h4, ⟨⟨r + 1, hr⟩, h1, h2, h3⟩, h5, h6, h8,
              specs, hsp1, fun j ↦ by rw [h1]; exact hsp2 j⟩
        · obtain ⟨h1, h2, h3, h4, h5, h6, h7, ⟨specs, hsp1, hsp2⟩⟩ :=
            st.partB_valid z hz pkg hB
          exact ⟨h1.le, hnot_later, h4, ⟨⟨r + 1, hr⟩, h1, h2, h3⟩, h5, h6, h7,
            specs, hsp1, fun j ↦ by rw [h1]; exact hsp2 j⟩
      cover := fun k z hz hcase x hcross ↦ by
        have hk_le : k.1 ≤ r + 1 := by rcases hcase with h1 | ⟨h1, _⟩ <;> omega
        rcases Nat.lt_or_eq_of_le hk_le with hlt | heq
        · have hcase' : k.1 < r ∨ (k.1 = r ∧ ∃ s' : Fin F.K, s'.1 < F.K ∧ z ∈ F.X s') := by
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with h1 | h2
            · exact Or.inl h1
            · have hz_mem : z ∈ {w | (F.reg w).lower = 0} := by rwa [F.cornerSet_def] at hz
              rw [← F.iUnion_X_eq, Set.mem_iUnion] at hz_mem
              obtain ⟨s', hs'⟩ := hz_mem
              exact Or.inr ⟨h2, s', s'.2, hs'⟩
          obtain ⟨g, hg, pkg, hpkg, hpr, hcr⟩ := st.pa.prevState.cover k z hz hcase' x hcross
          exact ⟨g, hg, pkg, Finset.mem_union_left _ (Finset.mem_union_left _ hpkg), hpr, hcr⟩
        · have hk_eq : k = ⟨r + 1, hr⟩ := Fin.ext heq
          subst hk_eq
          have hz_mem : z ∈ {w | (F.reg w).lower = 0} := by rwa [F.cornerSet_def] at hz
          rw [← F.iUnion_X_eq, Set.mem_iUnion] at hz_mem
          obtain ⟨s', hs'⟩ := hz_mem
          obtain ⟨g, hg, pkg, hpkg, hpr, hcr⟩ := st.partB_cover z hz ⟨s', s'.2, hs'⟩ x hcross
          refine ⟨g, hg, pkg, ?_, hpr, hcr⟩
          rcases hpkg with hA | hB
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ hA)
          · exact Finset.mem_union_right _ hB
      diam_le := fun z hz pkg hpkg i' ↦ by
        rcases Finset.mem_union.mp hpkg with hAB | hB
        · rcases Finset.mem_union.mp hAB with hprev | hA
          · exact st.pa.prevState.diam_le z hz pkg hprev i'
          · have h1 := (st.pa.partA_valid z hz pkg hA).1
            have hd := st.pa.partA_diam_le z hz pkg hA i'
            rw [h1, ite_eq_right_iff.mpr (by omega), add_zero]
            exact hd
        · have h1 := (st.partB_valid z hz pkg hB).1
          have hd := st.partB_diam_le z hz pkg hB i'
          rw [h1, ite_eq_right_iff.mpr (by omega), add_zero]
          exact hd
      card_le := fun z hz ↦ by
        refine ⟨?_, fun _ _ s' _ hs' ↦ by have := s'.isLt; omega⟩
        have hprev := (st.pa.prevState.card_le z hz).1
        have hA := st.pa.partA_card_le z hz
        have hB := st.partB_card_le z hz
        have hbp : P.bSeq r ≤ P.bPrimeSeq (r + 1) := by
          rw [P.bPrimeSeq_succ r]; exact Nat.le_add_left _ _
        calc (st.pa.prevState.pkgs z ∪ st.pa.partAPkgs z ∪ st.partBPkgs z).card
            ≤ (st.pa.prevState.pkgs z ∪ st.pa.partAPkgs z).card + (st.partBPkgs z).card :=
              Finset.card_union_le _ _
          _ ≤ (st.pa.prevState.pkgs z).card + (st.pa.partAPkgs z).card + (st.partBPkgs z).card :=
              Nat.add_le_add_right (Finset.card_union_le _ _) _
          _ ≤ P.bSeq r + (P.bPrimeSeq (r + 1) - P.bSeq r) +
              2 ^ (1 + P.N₀ * P.a * P.bPrimeSeq (r + 1)) :=
              Nat.add_le_add (Nat.add_le_add hprev hA) hB
          _ = P.bSeq (r + 1) := by rw [P.bSeq_succ r, Nat.add_sub_of_le hbp]
      sep := fun z₁ hz₁ z₂ hz₂ g hg pkg₁ h₁ pkg₂ h₂ hne ↦
        st.partB_sep z₁ hz₁ z₂ hz₂ g hg pkg₁
          (by simpa only [Finset.mem_union, or_assoc] using h₁)
          pkg₂ (by simpa only [Finset.mem_union, or_assoc] using h₂) hne
      prox := fun z hz pkg hpkg x hx ↦ by
        rcases Finset.mem_union.mp hpkg with hAB | hB
        · rcases Finset.mem_union.mp hAB with hprev | hA
          · exact st.pa.prevState.prox z hz pkg hprev x hx
          · have h1 := (st.pa.partA_valid z hz pkg hA).1
            rw [h1]; exact st.pa.partA_prox z hz pkg hA x hx
        · have h1 := (st.partB_valid z hz pkg hB).1
          rw [h1]; exact st.partB_prox z hz pkg hB x hx }

/-- Advance a completed round-`r` state `RoundState P F r _ F.K le_rfl` through Part A and all
`F.K` Part-B substeps to a completed round-`(r + 1)` state when
`P.stepLevel ⟨r + 1, hr⟩ ≠ ⟨0, P.hn⟩`. -/
noncomputable def advanceRoundHigherLevel {n d₀ : ℕ} {S₀ : Set (Fin n → ℤ)}
    {P : ConstructionParams n d₀ S₀} {F : ClopenFramework n P.D P.delta}
    {r : ℕ} (hr : r + 1 < P.Q)
    (st : RoundState P F r (Nat.lt_of_succ_lt hr) F.K le_rfl)
    (hlev : P.stepLevel ⟨r + 1, hr⟩ ≠ ⟨0, P.hn⟩) :
    RoundState P F (r + 1) hr F.K le_rfl :=
  let pa := applyPartA hr st hlev
  let b0 := initPartBFromPartA pa
  let bK := iterSubsteps (fun s hs ↦ PartBState P F r hr hlev s hs)
    (fun _ _ hs_lt stB ↦ advancePartBSubstep stB hs_lt) F.K le_rfl b0
  finishPartB bK

end PartBStep

/-! ### 3. Full Round Induction -/

section FullRoundInduction

private lemma stepLevel_zero_eq {n d₀ : ℕ} {S₀ : Set (Fin n → ℤ)}
    (P : ConstructionParams n d₀ S₀) (h0 : 0 < P.Q) :
    P.stepLevel ⟨0, h0⟩ = ⟨0, P.hn⟩ := by
  have hm0 : 0 < P.m ⟨0, P.hn⟩ := by have := P.two_le_m ⟨0, P.hn⟩; omega
  let k' : Fin P.Q := P.roundEquiv ⟨⟨0, P.hn⟩, ⟨0, hm0⟩⟩
  have hk'_val : k'.1 = 0 := by
    rw [P.roundEquiv_val, roundEquiv_val]
    simp
  have hk'_eq : k' = ⟨0, h0⟩ := Fin.ext hk'_val
  rw [← hk'_eq]
  exact P.stepLevel_roundEquiv ⟨0, P.hn⟩ ⟨0, hm0⟩

private noncomputable def buildRoundState {n d₀ : ℕ} {S₀ : Set (Fin n → ℤ)}
    (P : ConstructionParams n d₀ S₀) (F : ClopenFramework n P.D P.delta) :
    ∀ (r : ℕ) (hr : r < P.Q), RoundState P F r hr F.K le_rfl
  | 0, hr =>
    let h0 : P.stepLevel ⟨0, hr⟩ = ⟨0, P.hn⟩ := stepLevel_zero_eq P hr
    iterSubsteps (fun s hs ↦ RoundState P F 0 hr s hs)
      (fun _ _ hs_lt st ↦ advanceLevelZeroSubstep st hs_lt h0) F.K le_rfl (initRoundZero P F)
  | r + 1, hr1 =>
    let stPrev := buildRoundState P F r (Nat.lt_of_succ_lt hr1)
    if h0 : P.stepLevel ⟨r + 1, hr1⟩ = ⟨0, P.hn⟩ then
      let st0 := advanceRoundLevelZero stPrev hr1 h0
      iterSubsteps (fun s hs ↦ RoundState P F (r + 1) hr1 s hs)
        (fun _ _ hs_lt st ↦ advanceLevelZeroSubstep st hs_lt h0) F.K le_rfl st0
    else
      advanceRoundHigherLevel hr1 stPrev h0

/-- Existence of a completed terminal inductive state `RoundState` at the final global round
`P.Q - 1` for arbitrary `P : ConstructionParams n d₀ S₀` and
`F : ClopenFramework n P.D P.delta`. -/
theorem exists_final_roundState {n d₀ : ℕ} {S₀ : Set (Fin n → ℤ)}
    (P : ConstructionParams n d₀ S₀) (F : ClopenFramework n P.D P.delta) :
    Nonempty (RoundState P F (P.Q - 1) (by have := P.two_le_Q; omega) F.K le_rfl) :=
  ⟨buildRoundState P F (P.Q - 1) (by have := P.two_le_Q; omega)⟩

end FullRoundInduction

end Papers.arxiv_2606_15627
