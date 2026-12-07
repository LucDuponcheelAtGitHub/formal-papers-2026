module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Su Gao, Tianhao Wang, "Strong Marker Sets for Arbitrary Generating Sets", arXiv:2606.15627,
https://arxiv.org/abs/2606.15627. Original paper copyright (c) 2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2606_15627.ClopenFramework
public import Papers.arxiv_2606_15627.PackageGeometry

/-!
# Inductive Package Construction Steps (State and Level 0)

Formalization of the inductive state and Level-0 step transitions of Section 4.3 in Su Gao and
Tianhao Wang, *Strong Marker Sets for Arbitrary Generating Sets* (`arXiv:2606.15627`) in Lean 4
with standard Lean axioms:

1. **Package data, geometric drift bound, and corner-separation helpers**: `PkgData`,
   `PkgData.euclidSet`, `driftBound`, `setEuclidDist_gt_of_not_mem_nearbyFinset`, and
   `not_mem_nearbyFinset_of_mem_X`.
2. **Locally constant local-snapshot updates**: `snapshotBall`, `LocalSnapshot`, `localSnapshot`,
   `isLocallyConstant_localSnapshot`, and `isLocallyConstant_update_on_X`.
3. **Inductive state `(I1)–(I6)`**: `RoundState` and `RoundState.pkgs_eq_empty_at_zero`.
4. **Initial state and Level-0 induction**: `initRoundZero`, `advanceLevelZeroSubstep`, and
   `advanceRoundLevelZero`.

## Main declarations

- `Papers.arxiv_2606_15627.PkgData`, `Papers.arxiv_2606_15627.PkgData.euclidSet`,
  `Papers.arxiv_2606_15627.driftBound`,
  `Papers.arxiv_2606_15627.setEuclidDist_gt_of_not_mem_nearbyFinset`,
  `Papers.arxiv_2606_15627.not_mem_nearbyFinset_of_mem_X`.
- `Papers.arxiv_2606_15627.snapshotBall`, `Papers.arxiv_2606_15627.LocalSnapshot`,
  `Papers.arxiv_2606_15627.localSnapshot`,
  `Papers.arxiv_2606_15627.isLocallyConstant_localSnapshot`,
  `Papers.arxiv_2606_15627.isLocallyConstant_update_on_X`.
- `Papers.arxiv_2606_15627.RoundState`, `Papers.arxiv_2606_15627.initRoundZero`,
  `Papers.arxiv_2606_15627.advanceLevelZeroSubstep`,
  `Papers.arxiv_2606_15627.advanceRoundLevelZero`.

## Source correspondence

- `SMLAG.tex` (Section 4.3, lines 1061–1215):
  - Inductive invariants `(I1)–(I6)` (lines 1085–1115): `RoundState`.
  - First level, round `1` and inner rounds `j + 1` (lines 1117–1215): `initRoundZero`,
    `advanceLevelZeroSubstep`, `advanceRoundLevelZero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_15627

open Set Metric Filter Topology Descriptive
open scoped RealInnerProductSpace ENNReal BigOperators

/-! ### 1. Package Data, Drift Bound, and Proximity Separation Helpers -/

section PackageDataAndProximity

/-- Data representing a single polyhedral package constructed during the induction of
Section 4.3 (`SMLAG.tex`). -/
structure PkgData (n : ℕ) where
  /-- Coordinate level `i` of the package base hyperplane. -/
  level : Fin n
  /-- Global inductive round index at which the package was constructed. -/
  roundIdx : ℕ
  /-- Generating vector `v ∈ S` along which the package extends. -/
  vec : Fin n → ℤ
  /-- `(n - 1)`-dimensional polyhedral base `B` in `ℝ^n`. -/
  base : Set (EuclideanSpace ℝ (Fin n))
  /-- Constant `level`-th coordinate of all points in `base`. -/
  baseCoord : ℝ
  /-- Package `e_level`-height `H`. -/
  H : ℕ

/-- The closed Euclidean polyhedral package associated to `pkg : PkgData n`. -/
def PkgData.euclidSet {n : ℕ} (pkg : PkgData n) : Set (EuclideanSpace ℝ (Fin n)) :=
  polyPackage pkg.base (intToEuclid pkg.vec) pkg.level (pkg.H : ℝ)

lemma PkgData.euclidSet_def {n : ℕ} (pkg : PkgData n) :
    pkg.euclidSet = polyPackage pkg.base (intToEuclid pkg.vec) pkg.level (pkg.H : ℝ) := by
  unfold PkgData.euclidSet; rfl

lemma PkgData.coord_mem_interval {n : ℕ} (pkg : PkgData n)
    (hvi : pkg.vec pkg.level ≠ 0) (hbase : ∀ y ∈ pkg.base, y pkg.level = pkg.baseCoord) :
    let lo := if 0 < pkg.vec pkg.level then pkg.baseCoord else pkg.baseCoord - (pkg.H : ℝ)
    let hi := if 0 < pkg.vec pkg.level then pkg.baseCoord + (pkg.H : ℝ) else pkg.baseCoord
    lo ≤ hi ∧ hi - lo ≤ (pkg.H : ℝ) ∧
      ∀ x ∈ pkg.euclidSet, lo ≤ x pkg.level ∧ x pkg.level ≤ hi := by
  intro lo hi
  have hH_nn : (0 : ℝ) ≤ (pkg.H : ℝ) := Nat.cast_nonneg pkg.H
  have hbounds : lo ≤ hi ∧ hi - lo ≤ (pkg.H : ℝ) := by
    dsimp only [lo, hi]; split_ifs <;> constructor <;> linarith
  refine ⟨hbounds.1, hbounds.2, fun x hx ↦ ?_⟩
  rw [PkgData.euclidSet_def, mem_polyPackage] at hx
  obtain ⟨t, ⟨ht0, htH⟩, b, hb, rfl⟩ := hx
  have hxi : (b + t • intToEuclid pkg.vec) pkg.level =
      pkg.baseCoord + t * (pkg.vec pkg.level : ℝ) := by
    simp [hbase b hb, intToEuclid_apply]
  rw [hxi]; dsimp only [lo, hi]
  rcases lt_or_gt_of_ne hvi with hneg | hpos
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hneg.le)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hneg.le))]
    have hvR : (pkg.vec pkg.level : ℝ) < 0 := Int.cast_lt_zero.mpr hneg
    rw [intToEuclid_apply, abs_of_neg hvR] at htH
    have hmul : t * (-(pkg.vec pkg.level : ℝ)) ≤ (pkg.H : ℝ) :=
      (le_div_iff₀ (by linarith)).mp htH
    have htv0 : t * (pkg.vec pkg.level : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0 hvR.le
    constructor <;> linarith
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpos h), ite_eq_left_iff.mpr (fun h ↦ absurd hpos h)]
    have hvR : (0 : ℝ) < (pkg.vec pkg.level : ℝ) := Int.cast_pos.mpr hpos
    rw [intToEuclid_apply, abs_of_pos hvR] at htH
    have hmul : t * (pkg.vec pkg.level : ℝ) ≤ (pkg.H : ℝ) := (le_div_iff₀ hvR).mp htH
    have htv0 : 0 ≤ t * (pkg.vec pkg.level : ℝ) := mul_nonneg ht0 hvR.le
    constructor <;> linarith

/-- Cumulative $\ell^\infty$ drift budget after `r` rounds (`0` when `n = 1`, and
`D * (3 / 200 - 3 / (200 * 3 ^ r))` when `n ≥ 2`). -/
noncomputable def driftBound (n D r : ℕ) : ℝ :=
  if n = 1 then 0 else (D : ℝ) * (3 / 200 - 3 / (200 * (3 : ℝ) ^ r))

lemma driftBound_def (n D r : ℕ) :
    driftBound n D r =
      if n = 1 then 0 else (D : ℝ) * (3 / 200 - 3 / (200 * (3 : ℝ) ^ r)) := by
  unfold driftBound; rfl

@[simp, grind =] lemma driftBound_zero (n D : ℕ) : driftBound n D 0 = 0 := by
  rw [driftBound_def]; split_ifs <;> norm_num

lemma driftBound_nonneg (n D r : ℕ) : 0 ≤ driftBound n D r := by
  rw [driftBound_def]; split_ifs
  · exact le_rfl
  · have hpow : (1 : ℝ) ≤ (3 : ℝ) ^ r := one_le_pow₀ (by norm_num)
    have hfrac : 3 / (200 * (3 : ℝ) ^ r) ≤ 3 / 200 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    exact mul_nonneg (Nat.cast_nonneg D) (sub_nonneg.mpr hfrac)

lemma driftBound_mono (n D : ℕ) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    driftBound n D r₁ ≤ driftBound n D r₂ := by
  rw [driftBound_def, driftBound_def]; split_ifs
  · exact le_rfl
  · refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg D)
    have hpow : (3 : ℝ) ^ r₁ ≤ (3 : ℝ) ^ r₂ := pow_le_pow_right₀ (by norm_num) hr
    have hfrac : 3 / (200 * (3 : ℝ) ^ r₂) ≤ 3 / (200 * (3 : ℝ) ^ r₁) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    linarith

lemma driftBound_le (n D r : ℕ) :
    driftBound n D r ≤ if n = 1 then 0 else (3 / 200 : ℝ) * D := by
  rw [driftBound_def]; split_ifs
  · exact le_rfl
  · have hnn : 0 ≤ 3 / (200 * (3 : ℝ) ^ r) := by positivity
    nlinarith [Nat.cast_nonneg (α := ℝ) D]

lemma driftBound_add_partA_step {n d₀ : ℕ} {S₀ : Set (Fin n → ℤ)}
    (P : ConstructionParams n d₀ S₀) (hn2 : 2 ≤ n) (r : ℕ) :
    driftBound n P.D r + (4 / 3 : ℝ) * ((P.lam : ℝ) * (P.D : ℝ) / (P.cPrimeSeq (r + 1) : ℝ)) ≤
      driftBound n P.D (r + 1) := by
  have hne1 : n ≠ 1 := by omega
  rw [driftBound_def, driftBound_def,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hne1), ite_eq_right_iff.mpr (fun h ↦ absurd h hne1)]
  linarith [P.partA_drift_step r]

private lemma exists_int_mem_reg_approx {n : ℕ} (R : Combinatorics.Grid.GenIntRect n)
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ rectHull R) :
    ∃ u' ∈ R.toSet, ∀ i' : Fin n, |u i' - (u' i' : ℝ)| ≤ 1 / 2 := by
  rw [mem_rectHull_iff] at hu
  refine ⟨fun i' ↦ round (u i'), fun i' ↦ ?_, fun i' ↦ abs_sub_round (u i')⟩
  obtain ⟨hlo, hhi⟩ := hu i'
  dsimp only
  rw [round_eq]
  refine ⟨Int.le_floor.mpr (by linarith), ?_⟩
  have hreal : u i' + 1 / 2 < ((R.upper i' + 1 : ℤ) : ℝ) := by push_cast; linarith
  have hlt : ⌊u i' + 1 / 2⌋ < R.upper i' + 1 := Int.floor_lt.mpr hreal
  omega

/-- Sets satisfying `(I6)` around canonical corners `z₁` and `z₂ = freeShift g z₁` with
`g ∉ F.nearbyFinset P.t z₁` are separated in Euclidean distance by at least `D / cSeq 0`. -/
theorem setEuclidDist_gt_of_not_mem_nearbyFinset {n d₀ : ℕ} {S₀ : Set (Fin n → ℤ)}
    (P : ConstructionParams n d₀ S₀) (F : ClopenFramework n P.D P.delta)
    {z₁ z₂ : addFreePart Bool (Fin n → ℤ)} (hz₁ : z₁ ∈ F.cornerSet) (hz₂ : z₂ ∈ F.cornerSet)
    {g : Fin n → ℤ} (hg : freeShift g z₁ = z₂) (hg_not : g ∉ F.nearbyFinset P.t z₁)
    {A B : Set (EuclideanSpace ℝ (Fin n))}
    (hA : ∀ x ∈ A, ∃ y ∈ rectHull (F.reg z₁), ∀ i' : Fin n,
      |x i' - y i'| ≤ (P.t : ℝ) * ((P.D : ℝ) + 1) + (3 / 200 : ℝ) * (P.D : ℝ))
    (hB : ∀ x ∈ B, ∃ y ∈ rectHull (F.reg z₂), ∀ i' : Fin n,
      |x i' - y i'| ≤ (P.t : ℝ) * ((P.D : ℝ) + 1) + (3 / 200 : ℝ) * (P.D : ℝ)) :
    ENNReal.ofReal ((P.D : ℝ) / (P.cSeq 0 : ℝ)) ≤
      setEuclidDist A ((fun y ↦ y + intToEuclid g) '' B) := by
  rw [ofReal_le_setEuclidDist_iff]
  rintro x hxA _ ⟨y, hyB, rfl⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨u, huR, hxu⟩ := hA x hxA
  obtain ⟨w, hwR, hyw⟩ := hB y hyB
  obtain ⟨u', hu', huu'⟩ := exists_int_mem_reg_approx (F.reg z₁) huR
  obtain ⟨w', hw', hww'⟩ := exists_int_mem_reg_approx (F.reg z₂) hwR
  have hc0 : (129 : ℝ) ≤ (P.cSeq 0 : ℝ) := by
    have := P.cSeq_ge_pow_mul 0; simp only [pow_zero, one_mul] at this; exact_mod_cast this
  have hdiv_le : (P.D : ℝ) / (P.cSeq 0 : ℝ) ≤ (P.D : ℝ) / 129 :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg P.D) (by positivity) hc0
  have hdist_int : Combinatorics.Grid.intLInfDist u' (g + w') ≤ (2 * P.t + 1) * (P.D + 1) := by
    rw [Combinatorics.Grid.intLInfDist_le_iff]
    intro i'
    have hxy_coord : |x i' - (y + intToEuclid g) i'| ≤ dist x (y + intToEuclid g) := by
      rw [← Real.dist_eq]; exact PiLp.dist_apply_le x (y + intToEuclid g) i'
    have hxy_lt : |x i' - (y i' + (g i' : ℝ))| < (P.D : ℝ) / 129 := by
      have : (y + intToEuclid g) i' = y i' + (g i' : ℝ) := by simp [intToEuclid_apply]
      rw [← this]; exact hxy_coord.trans_lt (hlt.trans_le hdiv_le)
    have htri : |(u' i' : ℝ) - ((g i' : ℝ) + (w' i' : ℝ))| ≤
        |(u' i' : ℝ) - u i'| + |u i' - x i'| + |x i' - (y i' + (g i' : ℝ))| +
          |y i' - w i'| + |w i' - (w' i' : ℝ)| := by
      have h1 := abs_add_le ((u' i' : ℝ) - u i') (u i' - x i')
      have h2 := abs_add_le ((u' i' : ℝ) - x i') (x i' - (y i' + (g i' : ℝ)))
      have h3 := abs_add_le ((u' i' : ℝ) - (y i' + (g i' : ℝ))) (y i' - w i')
      have h4 := abs_add_le ((u' i' : ℝ) - (w i' + (g i' : ℝ))) (w i' - (w' i' : ℝ))
      have heq1 : ((u' i' : ℝ) - u i') + (u i' - x i') = (u' i' : ℝ) - x i' := by ring
      have heq2 : ((u' i' : ℝ) - x i') + (x i' - (y i' + (g i' : ℝ))) =
          (u' i' : ℝ) - (y i' + (g i' : ℝ)) := by ring
      have heq3 : ((u' i' : ℝ) - (y i' + (g i' : ℝ))) + (y i' - w i') =
          (u' i' : ℝ) - (w i' + (g i' : ℝ)) := by ring
      have heq4 : ((u' i' : ℝ) - (w i' + (g i' : ℝ))) + (w i' - (w' i' : ℝ)) =
          (u' i' : ℝ) - ((g i' : ℝ) + (w' i' : ℝ)) := by ring
      rw [heq1] at h1; rw [heq2] at h2; rw [heq3] at h3; rw [heq4] at h4; linarith
    have huu'_symm : |(u' i' : ℝ) - u i'| ≤ 1 / 2 := by rw [abs_sub_comm]; exact huu' i'
    have hux_symm : |u i' - x i'| ≤ (P.t : ℝ) * ((P.D : ℝ) + 1) + (3 / 200 : ℝ) * (P.D : ℝ) := by
      rw [abs_sub_comm]; exact hxu i'
    have hsum_le : |(u' i' : ℝ) - ((g i' : ℝ) + (w' i' : ℝ))| ≤
        (((2 * P.t + 1) * (P.D + 1) : ℕ) : ℝ) := by push_cast; linarith [hyw i', hww' i']
    have hcast_eq : (((u' i' - (g + w') i').natAbs : ℕ) : ℝ) =
        |(u' i' : ℝ) - ((g i' : ℝ) + (w' i' : ℝ))| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, Pi.add_apply, Int.cast_sub,
        Int.cast_add]
    exact Nat.cast_le.mp (hcast_eq.le.trans hsum_le)
  exact hg_not (F.mem_nearbyFinset_of_dist_le hz₁ (hg ▸ hz₂) hu' (hg ▸ hw') hdist_int)

/-- Distinct corners in the same slice `F.X s` are never within `F.nearbyFinset P.t` of each
other. -/
theorem not_mem_nearbyFinset_of_mem_X {n d₀ : ℕ} {S₀ : Set (Fin n → ℤ)}
    (P : ConstructionParams n d₀ S₀) (F : ClopenFramework n P.D P.delta)
    {s : Fin F.K} {z₁ z₂ : addFreePart Bool (Fin n → ℤ)}
    (hz₁ : z₁ ∈ F.X s) (hz₂ : z₂ ∈ F.X s) (hne : z₁ ≠ z₂)
    {g : Fin n → ℤ} (hg : freeShift g z₁ = z₂) :
    g ∉ F.nearbyFinset P.t z₁ := by
  intro hg_mem
  obtain ⟨_, _, u, hu, w, hw, hdist⟩ := F.mem_nearbyFinset_iff.mp hg_mem
  rw [hg] at hw
  have hgt := (F.disjoint_nbhd_of_mem_X P.delta_gt hz₁ hz₂ hne hg).1 u hu w hw
  have hle : (2 * P.t + 1) * (P.D + 1) ≤ (6 * P.t + 4) * (P.D + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  omega

/-- Shifting the second set by `g` has the same Euclidean set distance as shifting the first set
by `-g`. -/
lemma setEuclidDist_shift_symm {n : ℕ} (A B : Set (EuclideanSpace ℝ (Fin n)))
    (g : Fin n → ℤ) :
    setEuclidDist B ((fun y ↦ y + intToEuclid (-g)) '' A) =
      setEuclidDist A ((fun y ↦ y + intToEuclid g) '' B) := by
  rw [setEuclidDist_symm]
  simp only [setEuclidDist_def]
  refine le_antisymm ?_ ?_
  · refine le_iInf fun a ↦ le_iInf fun ha ↦ le_iInf fun _ ↦ le_iInf ?_
    rintro ⟨b, hb, rfl⟩
    have h1 : (⨅ x ∈ (fun y ↦ y + intToEuclid (-g)) '' A, ⨅ y ∈ B, edist x y) ≤
        ⨅ y ∈ B, edist (a + intToEuclid (-g)) y :=
      iInf₂_le (a + intToEuclid (-g)) (Set.mem_image_of_mem (fun y ↦ y + intToEuclid (-g)) ha)
    have h2 : (⨅ y ∈ B, edist (a + intToEuclid (-g)) y) ≤ edist (a + intToEuclid (-g)) b :=
      iInf₂_le b hb
    have heq : edist (a + intToEuclid (-g)) b = edist a (b + intToEuclid g) := by
      simp only [edist_dist, dist_eq_norm, intToEuclid_neg]
      congr 1; have hvec : a + -intToEuclid g - b = a - (b + intToEuclid g) := by abel
      rw [hvec]
    exact (h1.trans h2).trans_eq heq
  · refine le_iInf fun _ ↦ le_iInf ?_
    rintro ⟨a, ha, rfl⟩
    refine le_iInf fun b ↦ le_iInf fun hb ↦ ?_
    have h1 : (⨅ x ∈ A, ⨅ y ∈ (fun y ↦ y + intToEuclid g) '' B, edist x y) ≤
        ⨅ y ∈ (fun y ↦ y + intToEuclid g) '' B, edist a y :=
      iInf₂_le a ha
    have h2 : (⨅ y ∈ (fun y ↦ y + intToEuclid g) '' B, edist a y) ≤
        edist a (b + intToEuclid g) :=
      iInf₂_le (b + intToEuclid g) (Set.mem_image_of_mem (fun y ↦ y + intToEuclid g) hb)
    have heq : edist a (b + intToEuclid g) = edist (a + intToEuclid (-g)) b := by
      simp only [edist_dist, dist_eq_norm, intToEuclid_neg]
      congr 1; have hvec : a - (b + intToEuclid g) = a + -intToEuclid g - b := by abel
      rw [hvec]
    exact (h1.trans h2).trans_eq heq

end PackageDataAndProximity

/-! ### 2. `IsLocallyConstant` Local-Snapshot Update Machinery -/

section LocalSnapshotUpdate

/-- Finite $\ell^\infty$ ball of radius `(2 * t + 3) * (D + 1)` covering `F.nearbyFinset t z`. -/
def snapshotBall (n t D : ℕ) : Finset (Fin n → ℤ) :=
  supBallFinset n ((2 * t + 3) * (D + 1))

/-- Local neighborhood snapshot around `z` recording `F.reg z` and, for every offset
`g ∈ snapshotBall n t D`, whether `freeShift g z ∈ F.cornerSet`, `F.reg (freeShift g z)`, and the
package finset `prev (freeShift g z)`. -/
abbrev LocalSnapshot (n t D : ℕ) :=
  Combinatorics.Grid.GenIntRect n ×
    (snapshotBall n t D → Bool × Combinatorics.Grid.GenIntRect n × Finset (PkgData n))

/-- Evaluate the local snapshot of `prev` around `z`. -/
noncomputable def localSnapshot {n D delta : ℕ} (F : ClopenFramework n D delta) (t : ℕ)
    (prev : addFreePart Bool (Fin n → ℤ) → Finset (PkgData n))
    (z : addFreePart Bool (Fin n → ℤ)) : LocalSnapshot n t D :=
  let _ := Classical.propDecidable
  (F.reg z, fun g : snapshotBall n t D ↦
    (decide (freeShift g.1 z ∈ F.cornerSet), F.reg (freeShift g.1 z), prev (freeShift g.1 z)))

private lemma isLocallyConstant_decide_mem {X : Type*} [TopologicalSpace X] {S : Set X}
    [DecidablePred (· ∈ S)] (hS : IsClopen S) :
    IsLocallyConstant (fun z : X ↦ decide (z ∈ S)) := by
  rw [IsLocallyConstant]; intro U
  by_cases ht : true ∈ U <;> by_cases hf : false ∈ U
  · have heq : (fun z : X ↦ decide (z ∈ S)) ⁻¹' U = Set.univ := by
      ext z; simp only [Set.mem_preimage, Set.mem_univ, iff_true]
      cases decide (z ∈ S) <;> simp [ht, hf]
    rw [heq]; exact isOpen_univ
  · have heq : (fun z : X ↦ decide (z ∈ S)) ⁻¹' U = S := by
      ext z; simp only [Set.mem_preimage]; by_cases hz : z ∈ S <;> simp [hz, ht, hf]
    rw [heq]; exact hS.isOpen
  · have heq : (fun z : X ↦ decide (z ∈ S)) ⁻¹' U = Sᶜ := by
      ext z; simp only [Set.mem_preimage, Set.mem_compl_iff]
      by_cases hz : z ∈ S <;> simp [hz, ht, hf]
    rw [heq]; exact hS.isClosed.isOpen_compl
  · have heq : (fun z : X ↦ decide (z ∈ S)) ⁻¹' U = ∅ := by
      ext z; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
      cases decide (z ∈ S) <;> simp [ht, hf]
    rw [heq]; exact isOpen_empty

private lemma isLocallyConstant_ite_mem {X Y : Type*} [TopologicalSpace X] {S : Set X}
    [DecidablePred (· ∈ S)] (hS : IsClopen S) {f g : X → Y}
    (hf : IsLocallyConstant f) (hg : IsLocallyConstant g) :
    IsLocallyConstant (fun z : X ↦ if z ∈ S then f z else g z) := by
  have htriple : IsLocallyConstant (fun z : X ↦ (decide (z ∈ S), f z, g z)) :=
    (isLocallyConstant_decide_mem hS).prodMk (hf.prodMk hg)
  have hcomp := htriple.comp (fun p : Bool × Y × Y ↦ if p.1 then p.2.1 else p.2.2)
  convert hcomp using 1; ext z; by_cases hz : z ∈ S <;> simp [hz]

private lemma isLocallyConstant_pi_fintype {X ι Y : Type*} [TopologicalSpace X] [Finite ι]
    {f : ι → X → Y} (hf : ∀ i : ι, IsLocallyConstant (f i)) :
    IsLocallyConstant (fun x : X ↦ fun i : ι ↦ f i x) := by
  classical
  let _ := Fintype.ofFinite ι
  have hfin : ∀ s : Finset ι, IsLocallyConstant (fun x : X ↦ fun i : s ↦ f i.1 x) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact IsLocallyConstant.of_constant (fun x (i : (∅ : Finset ι)) ↦ f i.1 x)
        fun _ _ ↦ funext fun i ↦ (Finset.notMem_empty _ i.2).elim
    | @insert a s _ ih =>
      have hcomp := ((hf a).prodMk ih).comp fun (p : Y × (s → Y)) (i : (insert a s : Finset ι)) ↦
        if hi : i.1 = a then p.1 else p.2 ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left hi⟩
      convert hcomp using 1; ext x ⟨i, hi⟩; by_cases hia : i = a <;> simp [hia]
  exact (hfin Finset.univ).comp fun g (i : ι) ↦ g ⟨i, Finset.mem_univ i⟩

/-- If `prev` is locally constant, then `localSnapshot F t prev` is locally constant. -/
theorem isLocallyConstant_localSnapshot {n D delta : ℕ} (F : ClopenFramework n D delta) (t : ℕ)
    {prev : addFreePart Bool (Fin n → ℤ) → Finset (PkgData n)}
    (hprev : IsLocallyConstant prev) :
    IsLocallyConstant (localSnapshot F t prev) := by
  classical
  have hcoord : ∀ g : snapshotBall n t D,
      IsLocallyConstant (fun z : addFreePart Bool (Fin n → ℤ) ↦
        (decide (freeShift g.1 z ∈ F.cornerSet),
          F.reg (freeShift g.1 z), prev (freeShift g.1 z))) := fun g ↦
    ((isLocallyConstant_decide_mem F.isClopen_cornerSet).comp_continuous
        (continuous_freeShift g.1)).prodMk
      ((F.reg_locallyConstant.comp_continuous (continuous_freeShift g.1)).prodMk
        (hprev.comp_continuous (continuous_freeShift g.1)))
  exact F.reg_locallyConstant.prodMk (isLocallyConstant_pi_fintype hcoord)

/-- Updating `prev` on `F.X s` (or on `F.cornerSet`) by any deterministic function of
`localSnapshot F t prev` preserves `IsLocallyConstant`. -/
theorem isLocallyConstant_update_on_X {n D delta : ℕ} (F : ClopenFramework n D delta) (t : ℕ)
    {prev : addFreePart Bool (Fin n → ℤ) → Finset (PkgData n)}
    (hprev : IsLocallyConstant prev)
    (f : LocalSnapshot n t D → Finset (PkgData n)) (s : Fin F.K) :
    let _ := Classical.propDecidable
    let _ := Classical.decEq (PkgData n)
    IsLocallyConstant (fun z ↦
      if z ∈ F.X s then prev z ∪ f (localSnapshot F t prev z) else prev z) ∧
    IsLocallyConstant (fun z ↦
      if z ∈ F.cornerSet then prev z ∪ f (localSnapshot F t prev z) else ∅) := by
  classical
  have hf_lc : IsLocallyConstant (fun z ↦ prev z ∪ f (localSnapshot F t prev z)) :=
    (hprev.prodMk ((isLocallyConstant_localSnapshot F t hprev).comp f)).comp (fun p ↦ p.1 ∪ p.2)
  exact ⟨isLocallyConstant_ite_mem (F.X_clopen s) hf_lc hprev,
    isLocallyConstant_ite_mem F.isClopen_cornerSet hf_lc (IsLocallyConstant.const ∅)⟩

end LocalSnapshotUpdate

/-! ### 3. Inductive State `(I1)–(I6)` -/

section InductiveState

/-- Inductive state of the polyhedral marker construction at global round `r < P.Q` after
substeps `0, ..., s - 1` (`s ≤ F.K`) of round `r` (`SMLAG.tex`, Section 4.3, (I1)–(I6)). -/
structure RoundState {n d₀ : ℕ} {S₀ : Set (Fin n → ℤ)}
    (P : ConstructionParams n d₀ S₀) (F : ClopenFramework n P.D P.delta)
    (r : ℕ) (hr : r < P.Q) (s : ℕ) (hs : s ≤ F.K) where
  /-- Locally constant map assigning each canonical corner its accumulated packages. -/
  pkgs : addFreePart Bool (Fin n → ℤ) → Finset (PkgData n)
  locConst : IsLocallyConstant pkgs
  empty_outside : ∀ z, z ∉ F.cornerSet → pkgs z = ∅
  valid : ∀ z ∈ F.cornerSet, ∀ pkg ∈ pkgs z,
    pkg.roundIdx ≤ r ∧
    (∀ s' : Fin F.K, z ∈ F.X s' → s ≤ s'.1 → pkg.roundIdx < r) ∧
    pkg.H = P.H ∧
    (∃ k : Fin P.Q, pkg.roundIdx = k.1 ∧ pkg.level = P.stepLevel k ∧
      pkg.vec = P.stepVec k) ∧
    IsPolyhedronDim (n - 1) pkg.base ∧
    (∀ x ∈ pkg.base, x pkg.level = pkg.baseCoord) ∧
    IsNDimLeMHedron P.a pkg.euclidSet ∧
    ∃ specs : Fin P.a → HalfSpaceSpec n,
      pkg.euclidSet = polyhedronOfSpecs specs ∧
      ∀ j : Fin P.a, ∃ u ∈ P.wFin (2 * (pkg.roundIdx + 1)),
        (specs j).normal = intToEuclid u
  cover : ∀ (k : Fin P.Q) (z : addFreePart Bool (Fin n → ℤ)),
    z ∈ F.cornerSet →
    (k.1 < r ∨ (k.1 = r ∧ ∃ s' : Fin F.K, s'.1 < s ∧ z ∈ F.X s')) →
    ∀ x : EuclideanSpace ℝ (Fin n),
      (Crosses (rectUpperFaceHull (F.reg z) (P.stepLevel k))
          (intToEuclid (P.stepVec k)) x ∨
        Crosses (rectLowerFaceHull (F.reg z) (P.stepLevel k))
          (intToEuclid (P.stepVec k)) x) →
      ∃ g ∈ F.nearbyFinset P.t z, ∃ pkg ∈ pkgs (freeShift g z),
        pkg.roundIdx = k.1 ∧
        Crosses ((fun y ↦ y + intToEuclid g) '' pkg.base) (intToEuclid (P.stepVec k)) x
  diam_le : ∀ z ∈ F.cornerSet, ∀ pkg ∈ pkgs z, ∀ i' : Fin n,
    Metric.diam ((fun y : EuclideanSpace ℝ (Fin n) ↦ y i') '' pkg.euclidSet) ≤
      P.lSeq pkg.roundIdx * ((P.D : ℝ) + 1) +
        if pkg.roundIdx = 0 then (P.H : ℝ) * (P.t : ℝ) else 0
  card_le : ∀ z ∈ F.cornerSet,
    (pkgs z).card ≤ P.bSeq r ∧
    (∀ (r' : ℕ), r = r' + 1 → ∀ s' : Fin F.K, z ∈ F.X s' → s ≤ s'.1 →
      (pkgs z).card ≤ P.bSeq r')
  sep : ∀ z₁ ∈ F.cornerSet, ∀ z₂ ∈ F.cornerSet, ∀ g : Fin n → ℤ,
    freeShift g z₁ = z₂ →
    ∀ pkg₁ ∈ pkgs z₁, ∀ pkg₂ ∈ pkgs z₂,
    (z₁ ≠ z₂ ∨ pkg₁ ≠ pkg₂) →
    ENNReal.ofReal ((P.D : ℝ) / (P.cSeq r : ℝ)) ≤
      setEuclidDist pkg₁.euclidSet ((fun y ↦ y + intToEuclid g) '' pkg₂.euclidSet)
  prox : ∀ z ∈ F.cornerSet, ∀ pkg ∈ pkgs z, ∀ x ∈ pkg.euclidSet,
    ∃ y ∈ rectHull (F.reg z), ∀ i' : Fin n,
      |x i' - y i'| ≤ (P.t : ℝ) * ((P.D : ℝ) + 1) + driftBound n P.D pkg.roundIdx

/-- At global round `0`, `RoundState P F 0 hr 0 hs` has empty package sets everywhere. -/
theorem RoundState.pkgs_eq_empty_at_zero {n d₀ : ℕ} {S₀ : Set (Fin n → ℤ)}
    {P : ConstructionParams n d₀ S₀} {F : ClopenFramework n P.D P.delta}
    {hr : 0 < P.Q} {hs : 0 ≤ F.K} (st : RoundState P F 0 hr 0 hs)
    (z : addFreePart Bool (Fin n → ℤ)) : st.pkgs z = ∅ := by
  by_cases hz : z ∈ F.cornerSet
  · ext pkg; simp only [Finset.notMem_empty, iff_false]; intro hpkg
    have hz_mem : z ∈ {w | (F.reg w).lower = 0} := by rwa [F.cornerSet_def] at hz
    rw [← F.iUnion_X_eq, Set.mem_iUnion] at hz_mem
    obtain ⟨s', hs'⟩ := hz_mem
    have hlt := (st.valid z hz pkg hpkg).2.1 s' hs' (Nat.zero_le s'.1)
    omega
  · exact st.empty_outside z hz

lemma RoundState.prox_le_global {n d₀ : ℕ} {S₀ : Set (Fin n → ℤ)}
    {P : ConstructionParams n d₀ S₀} {F : ClopenFramework n P.D P.delta}
    {r : ℕ} {hr : r < P.Q} {s : ℕ} {hs : s ≤ F.K}
    (st : RoundState P F r hr s hs) {z : addFreePart Bool (Fin n → ℤ)}
    (hz : z ∈ F.cornerSet) {pkg : PkgData n} (hpkg : pkg ∈ st.pkgs z)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ pkg.euclidSet) :
    ∃ y ∈ rectHull (F.reg z), ∀ i' : Fin n,
      |x i' - y i'| ≤ (P.t : ℝ) * ((P.D : ℝ) + 1) + (3 / 200 : ℝ) * (P.D : ℝ) := by
  obtain ⟨y, hyR, hxy⟩ := st.prox z hz pkg hpkg x hx
  refine ⟨y, hyR, fun i' ↦ (hxy i').trans ?_⟩
  have hle : driftBound n P.D pkg.roundIdx ≤ (3 / 200 : ℝ) * (P.D : ℝ) := by
    refine (driftBound_le n P.D pkg.roundIdx).trans ?_
    split_ifs
    · positivity
    · exact le_rfl
  linarith

end InductiveState

/-! ### 4. Initial State and Level-0 Induction -/

section LevelZeroInduction

lemma ConstructionParams.stepLevel_mono {n d₀ : ℕ} {S₀ : Set (Fin n → ℤ)}
    (P : ConstructionParams n d₀ S₀) {k₁ k₂ : Fin P.Q} (hk : k₁.1 ≤ k₂.1) :
    P.stepLevel k₁ ≤ P.stepLevel k₂ := by
  by_contra hnot; push Not at hnot
  have hlt := (P.roundEquiv_lt_iff (P.stepLevel k₂) (P.stepLevel k₁)
    (P.stepRound k₂) (P.stepRound k₁)).mpr (Or.inl hnot)
  rw [P.roundEquiv_stepLevel_stepRound, P.roundEquiv_stepLevel_stepRound] at hlt
  omega

/-- Initial inductive state `RoundState P F 0 hr 0 hs` with empty package sets everywhere. -/
def initRoundZero {n d₀ : ℕ} {S₀ : Set (Fin n → ℤ)}
    (P : ConstructionParams n d₀ S₀) (F : ClopenFramework n P.D P.delta) :
    RoundState P F 0 (by have := P.two_le_Q; omega) 0 (Nat.zero_le F.K) where
  pkgs := fun _ ↦ ∅
  locConst := IsLocallyConstant.const ∅
  empty_outside := fun _ _ ↦ rfl
  valid := fun _ _ _ h ↦ by simp at h
  cover := fun k _ _ hcase _ _ ↦ by rcases hcase with h1 | ⟨_, s', hs', _⟩ <;> omega
  diam_le := fun _ _ _ h ↦ by simp at h
  card_le := fun _ _ ↦ ⟨by simp, fun _ h ↦ by omega⟩
  sep := fun _ _ _ _ _ _ _ h ↦ by simp at h
  prox := fun _ _ _ h ↦ by simp at h

private lemma vectorSpan_translate {n : ℕ} (B : Set (EuclideanSpace ℝ (Fin n)))
    (w : EuclideanSpace ℝ (Fin n)) :
    vectorSpan ℝ ((fun y ↦ y + w) '' B) = vectorSpan ℝ B := by
  rw [vectorSpan_def, vectorSpan_def]; congr 1; ext d
  simp only [Set.mem_vsub, Set.mem_image, vsub_eq_sub]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨y₁, hy₁, rfl⟩, _, ⟨y₂, hy₂, rfl⟩, rfl⟩
    exact ⟨y₁, hy₁, y₂, hy₂, by abel⟩
  · rintro ⟨y₁, hy₁, y₂, hy₂, rfl⟩
    exact ⟨y₁ + w, ⟨y₁, hy₁, rfl⟩, y₂ + w, ⟨y₂, hy₂, rfl⟩, by abel⟩

private lemma isPolyhedronDim_translate {n k : ℕ} {B : Set (EuclideanSpace ℝ (Fin n))}
    (hB : IsPolyhedronDim k B) (w : EuclideanSpace ℝ (Fin n)) :
    IsPolyhedronDim k ((fun y ↦ y + w) '' B) := by
  rw [isPolyhedronDim_iff] at hB ⊢
  obtain ⟨⟨m, hm⟩, hdim⟩ := hB
  refine ⟨⟨m, ?_⟩, by rw [vectorSpan_translate, hdim]⟩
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

private noncomputable def localBoxSpecs {n : ℕ} (R : Combinatorics.Grid.GenIntRect n) :
    Fin (n + n) → HalfSpaceSpec n :=
  Fin.append
    (fun j : Fin n ↦
      { point := (R.upper j : ℝ) • EuclideanSpace.single j (1 : ℝ)
        normal := intToEuclid (Combinatorics.Grid.stdBasisVec n j)
        normal_ne := by rw [intToEuclid_stdBasisVec]; simp })
    (fun j : Fin n ↦
      { point := (R.lower j : ℝ) • EuclideanSpace.single j (1 : ℝ)
        normal := intToEuclid (-Combinatorics.Grid.stdBasisVec n j)
        normal_ne := by rw [intToEuclid_neg, intToEuclid_stdBasisVec]; simp })

private lemma rectHull_eq_localBoxSpecs {n : ℕ} (R : Combinatorics.Grid.GenIntRect n) :
    rectHull R = polyhedronOfSpecs (localBoxSpecs R) := by
  ext y
  have hsingle : ∀ (j : Fin n) (z : EuclideanSpace ℝ (Fin n)),
      ⟪z, EuclideanSpace.single j (1 : ℝ)⟫ = z j := fun j z ↦ by
    simpa using EuclideanSpace.inner_single_right (𝕜 := ℝ) j (1 : ℝ) z
  have hsub : ∀ (j : Fin n) (c : ℝ),
      ⟪y - c • EuclideanSpace.single j (1 : ℝ), EuclideanSpace.single j (1 : ℝ)⟫ = y j - c :=
    fun j c ↦ by
      rw [inner_sub_left, real_inner_smul_left, hsingle, hsingle]
      simp
  simp only [localBoxSpecs, mem_rectHull_iff, mem_polyhedronOfSpecs, Fin.forall_fin_add,
    Fin.append_left, Fin.append_right, intToEuclid_neg, intToEuclid_stdBasisVec,
    inner_neg_right, hsub, sub_nonpos]
  exact ⟨fun hy ↦ ⟨fun j ↦ (hy j).2, fun j ↦ neg_nonpos.mpr (sub_nonneg.mpr (hy j).1)⟩,
    fun ⟨h1, h2⟩ j ↦ ⟨sub_nonneg.mp (neg_nonpos.mp (h2 j)), h1 j⟩⟩

private lemma finrank_vectorSpan_slice_eq {n : ℕ} (i : Fin n) (c : ℝ)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS_sub : S ⊆ {x | x i = c})
    {p₀ : EuclideanSpace ℝ (Fin n)} (hp₀ : p₀ ∈ S)
    (hstep : ∀ j : Fin n, j ≠ i → p₀ + EuclideanSpace.single j (1 : ℝ) ∈ S) :
    Module.finrank ℝ (vectorSpan ℝ S) = n - 1 := by
  let h₀ : HalfSpaceSpec n :=
    ⟨EuclideanSpace.single i c, EuclideanSpace.single i 1, fun h0 ↦ by
      have := congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) h0; simp at this⟩
  have hS_hyp : S ⊆ h₀.hyperplane := fun x hx ↦ by
    rw [HalfSpaceSpec.mem_hyperplane]
    have heq : ⟪x - EuclideanSpace.single i c, EuclideanSpace.single i (1 : ℝ)⟫ =
        (x - EuclideanSpace.single i c) i := by
      simpa using EuclideanSpace.inner_single_right (𝕜 := ℝ) i (1 : ℝ)
        (x - EuclideanSpace.single i c)
    have hxi : x i = c := hS_sub hx
    rw [heq]; simp [hxi]
  have hle : Module.finrank ℝ (vectorSpan ℝ S) ≤ n - 1 :=
    (Submodule.finrank_mono (vectorSpan_mono ℝ hS_hyp)).trans
      (HalfSpaceSpec.finrank_vectorSpan_hyperplane h₀).le
  let idxType := {j : Fin n // j ≠ i}
  let v : idxType → EuclideanSpace ℝ (Fin n) := fun j ↦ EuclideanSpace.single j.1 (1 : ℝ)
  have hv_mem : ∀ j : idxType, v j ∈ vectorSpan ℝ S := fun j ↦ by
    have hsub := vsub_mem_vectorSpan ℝ (hstep j.1 j.2) hp₀
    simpa [v] using hsub
  have hv_li : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]; intro g hg k
    have hk := congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x k.1) hg
    have hsum : (∑ j : idxType, g j • v j) k.1 = ∑ j : idxType, g j * (v j) k.1 := by
      rw [WithLp.ofLp_sum, Finset.sum_apply]; simp [smul_eq_mul]
    rw [hsum, Finset.sum_eq_single k] at hk
    · simpa [v] using hk
    · intro j _ hjk
      have hne : j.1 ≠ k.1 := fun h ↦ hjk (Subtype.ext h)
      simp [v, hne]
    · intro hk_mem; exact absurd (Finset.mem_univ k) hk_mem
  have hv_sub_li : LinearIndependent ℝ (fun j : idxType ↦ (⟨v j, hv_mem j⟩ : vectorSpan ℝ S)) :=
    hv_li.of_comp (vectorSpan ℝ S).subtype
  have hge : n - 1 ≤ Module.finrank ℝ (vectorSpan ℝ S) := by
    have hcard : Fintype.card idxType = n - 1 := by simp [idxType, Fintype.card_subtype_compl]
    simpa [hcard] using hv_sub_li.fintype_card_le_finrank
  exact le_antisymm hle hge

private lemma rectFaceHull_specs_and_dim {n : ℕ}
    (R : Combinatorics.Grid.GenIntRect n) (hR : R.IsNondegen) (i : Fin n) (isUpper : Bool)
    (w : EuclideanSpace ℝ (Fin n)) :
    let F₀ := if isUpper then rectUpperFaceHull R i else rectLowerFaceHull R i
    let B := (fun y ↦ y + w) '' F₀
    IsPolyhedronDim (n - 1) B ∧
    ∃ specs_B : Fin (n + n + 2) → HalfSpaceSpec n,
      B = polyhedronOfSpecs specs_B ∧
      ∀ r : Fin (n + n + 2), ∃ u : Fin n → ℤ,
        (specs_B r).normal = intToEuclid u ∧
        (u = Combinatorics.Grid.stdBasisVec n i ∨
          u = -Combinatorics.Grid.stdBasisVec n i ∨
          ∃ j : Fin n, u = Combinatorics.Grid.stdBasisVec n j ∨
            u = -Combinatorics.Grid.stdBasisVec n j) := by
  intro F₀ B
  let c : ℝ := if isUpper then (R.upper i : ℝ) else (R.lower i : ℝ)
  have hF₀_eq : F₀ = {x ∈ rectHull R | x i = c} := by
    dsimp only [F₀, c]; cases isUpper <;> simp [rectUpperFaceHull_eq, rectLowerFaceHull_eq]
  let h_pos : HalfSpaceSpec n :=
    ⟨EuclideanSpace.single i c, intToEuclid (Combinatorics.Grid.stdBasisVec n i), by
      rw [intToEuclid_stdBasisVec]; intro h0
      have := congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) h0; simp at this⟩
  let h_neg : HalfSpaceSpec n :=
    ⟨EuclideanSpace.single i c, intToEuclid (-Combinatorics.Grid.stdBasisVec n i), by
      rw [intToEuclid_neg, intToEuclid_stdBasisVec]; intro h0
      have := congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) h0; simp at this⟩
  let specs_F : Fin (n + n + 2) → HalfSpaceSpec n :=
    Fin.append (localBoxSpecs R) ![h_pos, h_neg]
  have hF_poly : F₀ = polyhedronOfSpecs specs_F := by
    rw [hF₀_eq, rectHull_eq_localBoxSpecs]; ext x
    simp only [Set.mem_ofPred_eq, mem_polyhedronOfSpecs, specs_F, Fin.forall_fin_add,
      Fin.append_left, Fin.append_right, Fin.forall_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, h_pos, h_neg, intToEuclid_neg, intToEuclid_stdBasisVec]
    have hipos : ⟪x - EuclideanSpace.single i c, EuclideanSpace.single i (1 : ℝ)⟫ = x i - c := by
      have h1 : ⟪x - EuclideanSpace.single i c, EuclideanSpace.single i (1 : ℝ)⟫ =
          (x - EuclideanSpace.single i c) i := by
        simpa using EuclideanSpace.inner_single_right (𝕜 := ℝ) i (1 : ℝ)
          (x - EuclideanSpace.single i c)
      rw [h1]; simp
    have hineg : ⟪x - EuclideanSpace.single i c, -EuclideanSpace.single i (1 : ℝ)⟫ = c - x i := by
      rw [inner_neg_right, hipos]; ring
    rw [hipos, hineg]
    exact ⟨fun ⟨hxR, hxi⟩ ↦ ⟨hxR, by linarith, by linarith⟩,
      fun ⟨hxR, h1, h2⟩ ↦ ⟨hxR, by linarith⟩⟩
  let p₀ : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (fun j : Fin n ↦ if j = i then c else (R.lower j : ℝ))
  have hp₀_mem : p₀ ∈ F₀ := by
    rw [hF₀_eq, Set.mem_ofPred_eq, mem_rectHull_iff]
    refine ⟨fun j ↦ ?_, by simp [p₀]⟩
    dsimp only [p₀]; split_ifs with hji
    · subst hji; dsimp only [c]; cases isUpper <;> simp [Int.cast_le.mpr (hR j).le]
    · simp [Int.cast_le.mpr (hR j).le]
  have hp₀_step : ∀ j : Fin n, j ≠ i → p₀ + EuclideanSpace.single j (1 : ℝ) ∈ F₀ := by
    intro j hji
    rw [hF₀_eq, Set.mem_ofPred_eq, mem_rectHull_iff]
    refine ⟨fun k ↦ ?_, by simp [p₀, hji.symm]⟩
    simp only [PiLp.add_apply, PiLp.single_apply, p₀]
    by_cases hki : k = i
    · subst hki; simp [hji.symm]; dsimp only [c]; cases isUpper <;> simp [Int.cast_le.mpr (hR k).le]
    · by_cases hkj : k = j
      · subst hkj; simp [hki]
        have hcast : ((R.lower k + 1 : ℤ) : ℝ) ≤ (R.upper k : ℝ) := Int.cast_le.mpr (hR k)
        push_cast at hcast
        simpa using hcast
      · simp [hki, hkj, Int.cast_le.mpr (hR k).le]
  have hF_dim : IsPolyhedronDim (n - 1) F₀ := by
    rw [isPolyhedronDim_iff]
    refine ⟨⟨n + n + 2, isLeMHedron_iff.mpr ⟨⟨p₀, hp₀_mem⟩,
      (isCompact_rectHull R).isBounded.subset (hF₀_eq ▸ fun _ hx ↦ hx.1),
      specs_F, hF_poly⟩⟩, ?_⟩
    exact finrank_vectorSpan_slice_eq i c (fun x hx ↦ (hF₀_eq ▸ hx).2) hp₀_mem hp₀_step
  refine ⟨isPolyhedronDim_translate hF_dim w,
    fun r ↦ ⟨(specs_F r).point + w, (specs_F r).normal, (specs_F r).normal_ne⟩, ?_, ?_⟩
  · change (fun y ↦ y + w) '' F₀ = _
    rw [hF_poly]; ext x; simp only [Set.mem_image, mem_polyhedronOfSpecs]
    refine ⟨?_, fun hx ↦ ⟨x - w, fun r ↦ ?_, sub_add_cancel x w⟩⟩
    · rintro ⟨y, hy, rfl⟩ r
      have heq : y + w - ((specs_F r).point + w) = y - (specs_F r).point := by abel
      rw [heq]; exact hy r
    · have heq : x - w - (specs_F r).point = x - ((specs_F r).point + w) := by abel
      rw [heq]; exact hx r
  · intro r; dsimp only [specs_F]
    refine Fin.addCases (fun r₁ ↦ ?_) (fun r₂ ↦ ?_) r
    · simp only [Fin.append_left]
      refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) r₁
      · exact ⟨Combinatorics.Grid.stdBasisVec n j,
          by simp only [localBoxSpecs, Fin.append_left, intToEuclid_stdBasisVec],
          Or.inr (Or.inr ⟨j, Or.inl rfl⟩)⟩
      · exact ⟨-Combinatorics.Grid.stdBasisVec n j,
          by simp only [localBoxSpecs, Fin.append_right, intToEuclid_neg, intToEuclid_stdBasisVec],
          Or.inr (Or.inr ⟨j, Or.inr rfl⟩)⟩
    · simp only [Fin.append_right]; fin_cases r₂
      · exact ⟨Combinatorics.Grid.stdBasisVec n i, rfl, Or.inl rfl⟩
      · exact ⟨-Combinatorics.Grid.stdBasisVec n i, rfl, Or.inr (Or.inl rfl)⟩

private def isNearbyInSnapshot {n t D : ℕ} (snap : LocalSnapshot n t D)
    (g : snapshotBall n t D) : Prop :=
  (snap.2 g).1 = true ∧
    ∃ u ∈ snap.1.toSet, ∃ w ∈ (snap.2 g).2.1.toSet,
      Combinatorics.Grid.intLInfDist u (g.1 + w) ≤ (2 * t + 1) * (D + 1)

private def ValidL0Output {n d₀ : ℕ} {S₀ : Set (Fin n → ℤ)}
    (P : ConstructionParams n d₀ S₀) (r : ℕ) (hr : r < P.Q)
    (snap : LocalSnapshot n P.t P.D) (out : Finset (PkgData n)) : Prop :=
  let _ := Classical.decEq (PkgData n)
  ∃ (aU aL : ℤ),
    let R := snap.1
    let k₀ : Fin P.Q := ⟨r, hr⟩
    let v₀ : Fin n → ℤ := P.stepVec k₀
    let i₀ : Fin n := P.stepLevel k₀
    let baseU := (fun y ↦ y + (aU : ℝ) • intToEuclid v₀) '' rectUpperFaceHull R i₀
    let baseL := (fun y ↦ y + (aL : ℝ) • intToEuclid v₀) '' rectLowerFaceHull R i₀
    let pkgU : PkgData n := ⟨i₀, r, v₀, baseU, (R.upper i₀ : ℝ) + (aU : ℝ) * (v₀ i₀ : ℝ), P.H⟩
    let pkgL : PkgData n := ⟨i₀, r, v₀, baseL, (R.lower i₀ : ℝ) + (aL : ℝ) * (v₀ i₀ : ℝ), P.H⟩
    out = {pkgU, pkgL} ∧
    (∀ x ∈ pkgU.euclidSet, (R.lower i₀ : ℝ) ≤ x i₀ ∧ x i₀ ≤ (R.upper i₀ : ℝ)) ∧
    (∀ x ∈ pkgL.euclidSet, (R.lower i₀ : ℝ) ≤ x i₀ ∧ x i₀ ≤ (R.upper i₀ : ℝ)) ∧
    ENNReal.ofReal ((P.D : ℝ) / (P.cSeq r : ℝ)) ≤
      setEuclidDist pkgU.euclidSet pkgL.euclidSet ∧
    ∀ (g : snapshotBall n P.t P.D), isNearbyInSnapshot snap g →
      ∀ pkg ∈ (snap.2 g).2.2,
        ENNReal.ofReal ((P.D : ℝ) / (P.cSeq r : ℝ)) ≤
          setEuclidDist pkgU.euclidSet ((fun y ↦ y + intToEuclid g.1) '' pkg.euclidSet) ∧
        ENNReal.ofReal ((P.D : ℝ) / (P.cSeq r : ℝ)) ≤
          setEuclidDist pkgL.euclidSet ((fun y ↦ y + intToEuclid g.1) '' pkg.euclidSet)

private noncomputable def levelZeroNewPkgs {n d₀ : ℕ} {S₀ : Set (Fin n → ℤ)}
    (P : ConstructionParams n d₀ S₀) (r : ℕ) (hr : r < P.Q)
    (snap : LocalSnapshot n P.t P.D) : Finset (PkgData n) :=
  let _ := Classical.propDecidable
  if h : ∃ out, ValidL0Output P r hr snap out then h.choose else ∅

private lemma exists_validL0Output {n d₀ : ℕ} {S₀ : Set (Fin n → ℤ)}
    {P : ConstructionParams n d₀ S₀} {F : ClopenFramework n P.D P.delta}
    {r : ℕ} {hr : r < P.Q} {s : ℕ} {hs : s ≤ F.K}
    (st : RoundState P F r hr s hs) (hlev : P.stepLevel ⟨r, hr⟩ = ⟨0, P.hn⟩)
    {z : addFreePart Bool (Fin n → ℤ)} (hz : z ∈ F.cornerSet) :
    ∃ out, ValidL0Output P r hr (localSnapshot F P.t st.pkgs z) out := by
  classical
  let snap := localSnapshot F P.t st.pkgs z
  let R := F.reg z
  let k₀ : Fin P.Q := ⟨r, hr⟩
  let v₀ : Fin n → ℤ := P.stepVec k₀
  let i₀ : Fin n := P.stepLevel k₀
  have hvi₀ : v₀ i₀ ≠ 0 := P.stepVec_coord_ne_zero k₀
  have hnearby_iff : ∀ g : snapshotBall n P.t P.D,
      isNearbyInSnapshot snap g ↔ g.1 ∈ F.nearbyFinset P.t z := fun g ↦ by
    simp only [isNearbyInSnapshot, snap, localSnapshot, F.mem_nearbyFinset_iff,
      decide_eq_true_eq]
    exact ⟨fun ⟨hc, u, hu, w, hw, hd⟩ ↦ ⟨mem_supBallFinset_iff.mp g.2, hc, u, hu, w, hw, hd⟩,
      fun ⟨_, hc, u, hu, w, hw, hd⟩ ↦ ⟨hc, u, hu, w, hw, hd⟩⟩
  let obsFinset : Finset (Σ _g : snapshotBall n P.t P.D, PkgData n) :=
    (Finset.univ.filter fun g : snapshotBall n P.t P.D ↦ g.1 ∈ F.nearbyFinset P.t z).sigma
      fun g ↦ st.pkgs (freeShift g.1 z)
  have hobs_card : obsFinset.card ≤ P.N₀ * P.bSeq r := by
    rw [Finset.card_sigma]
    have hmap : (Finset.univ.filter fun g : snapshotBall n P.t P.D ↦
        g.1 ∈ F.nearbyFinset P.t z).card ≤ (F.nearbyFinset P.t z).card :=
      Finset.card_le_card_of_injOn (fun g ↦ g.1)
        (fun g hg ↦ (Finset.mem_filter.mp hg).2) (fun _ _ _ _ h ↦ Subtype.ext h)
    calc ∑ g ∈ Finset.univ.filter (fun g : snapshotBall n P.t P.D ↦
            g.1 ∈ F.nearbyFinset P.t z), (st.pkgs (freeShift g.1 z)).card
        ≤ ∑ _g ∈ Finset.univ.filter (fun g : snapshotBall n P.t P.D ↦
            g.1 ∈ F.nearbyFinset P.t z), P.bSeq r :=
          Finset.sum_le_sum fun g hg ↦ (st.card_le (freeShift g.1 z)
            (F.mem_nearbyFinset_iff.mp (Finset.mem_filter.mp hg).2).2.1).1
      _ ≤ (F.nearbyFinset P.t z).card * P.bSeq r := by
          simpa using Nat.mul_le_mul_right (P.bSeq r) hmap
      _ ≤ P.N₀ * P.bSeq r :=
          P.N₀_eq ▸ Nat.mul_le_mul_right _ (F.card_nearby_corners_le P.t P.vol_D_le hz)
  let eObs : Fin obsFinset.card ≃ obsFinset := obsFinset.equivFin.symm
  let J : Fin obsFinset.card → ℝ × ℝ := fun idx ↦
    let p := (eObs idx).1
    let lo := if 0 < p.2.vec p.2.level then p.2.baseCoord else p.2.baseCoord - (p.2.H : ℝ)
    let hi := if 0 < p.2.vec p.2.level then p.2.baseCoord + (p.2.H : ℝ) else p.2.baseCoord
    (lo + (p.1.1 i₀ : ℝ), hi + (p.1.1 i₀ : ℝ))
  have hJ : ∀ idx : Fin obsFinset.card,
      (J idx).1 ≤ (J idx).2 ∧ (J idx).2 - (J idx).1 ≤ (P.D : ℝ) / (P.cSeq r : ℝ) := by
    intro idx
    let p := (eObs idx).1
    have hp_mem : p ∈ obsFinset := (eObs idx).2
    have hgc : freeShift p.1.1 z ∈ F.cornerSet :=
      (F.mem_nearbyFinset_iff.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hp_mem).1).2).2.1
    have hval := st.valid (freeShift p.1.1 z) hgc p.2 (Finset.mem_sigma.mp hp_mem).2
    obtain ⟨k', hk'r, hk'l, hk'v⟩ := hval.2.2.2.1
    have hlev_eq : p.2.level = i₀ := by
      have hle_lev : (P.stepLevel k').1 ≤ (P.stepLevel k₀).1 :=
        P.stepLevel_mono (hk'r ▸ hval.1)
      have h0 : (P.stepLevel k₀).1 = 0 := congrArg Fin.val hlev
      rw [← hk'l] at hle_lev
      exact Fin.ext (by omega)
    have hint := p.2.coord_mem_interval (by rw [hk'v, hk'l]; exact P.stepVec_coord_ne_zero k')
      hval.2.2.2.2.2.1
    have hdH : (p.2.H : ℝ) ≤ (P.D : ℝ) / (P.cSeq r : ℝ) := by
      rw [hval.2.2.1]
      have h1 := P.one_dir_height_cond hr (P.stepVec_mem k₀)
      have h2 : 0 ≤ 2 * euclidNorm v₀ := mul_nonneg (by norm_num) (euclidNorm_nonneg _)
      linarith
    dsimp only [J, p]; exact ⟨by linarith [hint.1], by linarith [hint.2.1]⟩
  have hside : 3 * ((P.D : ℝ) / (P.cSeq r : ℝ)) *
      (2 * (obsFinset.card : ℝ) + (2 : ℝ) + 1) ≤ (R.upper i₀ : ℝ) - (R.lower i₀ : ℝ) := by
    have hR_len : (P.D : ℝ) ≤ (R.upper i₀ : ℝ) - (R.lower i₀ : ℝ) := by
      have h1 : (R.sideLen i₀ : ℝ) = (R.upper i₀ : ℝ) - (R.lower i₀ : ℝ) := by
        exact_mod_cast R.natCast_sideLen i₀
      rcases F.reg_sideLen z i₀ with h | h <;> rw [h] at h1 <;> push_cast at h1 <;> linarith
    have hm_le : (obsFinset.card : ℝ) ≤ (P.N₀ : ℝ) * (P.bSeq r : ℝ) := by exact_mod_cast hobs_card
    rcases Nat.eq_zero_or_pos r with rfl | hr_pos
    · have h1 : 3 * ((P.D : ℝ) / (P.cSeq 0 : ℝ)) * (2 * (obsFinset.card : ℝ) + 2 + 1) ≤
          3 * ((P.D : ℝ) / (P.cSeq 0 : ℝ)) *
            (2 * ((P.N₀ * P.bSeq 0 + 2 : ℕ) : ℝ) + 2 + 1) := by push_cast; gcongr; linarith
      exact (h1.trans P.step0_side_cond).trans hR_len
    · obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr_pos.ne'
      have h2_le_pow : (2 : ℝ) ≤ (2 ^ (1 + P.N₀ * P.a * P.bPrimeSeq (r' + 1)) : ℝ) := by
        have hnat : 2 ≤ 2 ^ (1 + P.N₀ * P.a * P.bPrimeSeq (r' + 1)) :=
          (pow_one 2).symm.trans_le (Nat.pow_le_pow_right (by omega) (Nat.le_add_right 1 _))
        exact_mod_cast hnat
      have h1 : 3 * ((P.D : ℝ) / (P.cSeq (r' + 1) : ℝ)) *
            (2 * (obsFinset.card : ℝ) + 2 + 1) ≤
          3 * ((P.D : ℝ) / (P.cSeq (r' + 1) : ℝ)) *
            (2 * ((P.N₀ * P.bSeq (r' + 1) + 2 : ℕ) : ℝ) +
              (2 ^ (1 + P.N₀ * P.a * P.bPrimeSeq (r' + 1)) : ℝ) + 1) := by
                push_cast; gcongr; linarith
      exact (h1.trans (P.succ_side_cond hr)).trans hR_len
  let Q : Fin 2 → Set (EuclideanSpace ℝ (Fin n)) :=
    ![rectUpperFaceHull R i₀, rectLowerFaceHull R i₀]
  have hQ_const : ∀ q : Fin 2, ∃ c : ℝ,
      c ∈ Icc (R.lower i₀ : ℝ) (R.upper i₀ : ℝ) ∧ ∀ y ∈ Q q, y i₀ = c := fun q ↦ by
    fin_cases q
    · exact ⟨(R.upper i₀ : ℝ), ⟨Int.cast_le.mpr (F.reg_nondegen z i₀).le, le_rfl⟩,
        fun y hy ↦ (mem_rectUpperFaceHull_iff.mp hy).2⟩
    · exact ⟨(R.lower i₀ : ℝ), ⟨le_rfl, Int.cast_le.mpr (F.reg_nondegen z i₀).le⟩,
        fun y hy ↦ (mem_rectLowerFaceHull_iff.mp hy).2⟩
  obtain ⟨a_vec, hP_strip, hP_sep, hPJ_sep⟩ :=
    exists_disjoint_shifted_packages_one_dir_real P.hn (by omega : 1 ≤ 2) i₀
      (div_pos (Nat.cast_pos.mpr P.one_le_D) (Nat.cast_pos.mpr (P.one_le_cSeq r)))
      (Nat.cast_nonneg P.H) R hvi₀
      (P.one_dir_height_cond hr (P.stepVec_mem k₀)) Q hQ_const J hJ hside
  refine ⟨_, a_vec 0, a_vec 1, rfl, hP_strip 0, hP_strip 1, hP_sep 0 1 (by decide),
    fun g hg_snap pkg hpkg ↦ ?_⟩
  have hg_nb : g.1 ∈ F.nearbyFinset P.t z := (hnearby_iff g).mp hg_snap
  have hp_mem : (⟨g, pkg⟩ : Σ _g : snapshotBall n P.t P.D, PkgData n) ∈ obsFinset :=
    Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ g, hg_nb⟩, hpkg⟩
  let idx : Fin obsFinset.card := eObs.symm ⟨⟨g, pkg⟩, hp_mem⟩
  have hidx_eq : (eObs idx).1 = ⟨g, pkg⟩ := by simp [idx]
  have hval := st.valid (freeShift g.1 z) (F.mem_nearbyFinset_iff.mp hg_nb).2.1 pkg hpkg
  obtain ⟨k', hk'r, hk'l, hk'v⟩ := hval.2.2.2.1
  have hlev_eq : pkg.level = i₀ := by
    have hle_lev : (P.stepLevel k').1 ≤ (P.stepLevel k₀).1 :=
      P.stepLevel_mono (hk'r ▸ hval.1)
    have h0 : (P.stepLevel k₀).1 = 0 := congrArg Fin.val hlev
    rw [← hk'l] at hle_lev
    exact Fin.ext (by omega)
  have hint := (pkg.coord_mem_interval (by rw [hk'v, hk'l]; exact P.stepVec_coord_ne_zero k')
    hval.2.2.2.2.2.1).2.2
  have hsub_slab : (fun y ↦ y + intToEuclid g.1) '' pkg.euclidSet ⊆
      {x : EuclideanSpace ℝ (Fin n) | (J idx).1 ≤ x i₀ ∧ x i₀ ≤ (J idx).2} := by
    rintro _ ⟨x, hx, rfl⟩
    have hx_int := hint x hx
    rw [hlev_eq] at hx_int
    dsimp only [J]; rw [hidx_eq]
    simp only [PiLp.add_apply, intToEuclid_apply, Set.mem_ofPred_eq, hlev_eq]
    exact ⟨by linarith [hx_int.1], by linarith [hx_int.2]⟩
  exact ⟨(hPJ_sep idx 0).trans (setEuclidDist_mono subset_rfl hsub_slab),
    (hPJ_sep idx 1).trans (setEuclidDist_mono subset_rfl hsub_slab)⟩

private lemma levelZeroFacePkg_props {n d₀ : ℕ} {S₀ : Set (Fin n → ℤ)}
    (P : ConstructionParams n d₀ S₀) (F : ClopenFramework n P.D P.delta)
    {r : ℕ} (hr : r < P.Q) {z : addFreePart Bool (Fin n → ℤ)} (hz : z ∈ F.cornerSet)
    (isUpper : Bool) (a : ℤ)
    (hp_strip : ∀ x ∈ (⟨P.stepLevel ⟨r, hr⟩, r, P.stepVec ⟨r, hr⟩,
      (fun y ↦ y + (a : ℝ) • intToEuclid (P.stepVec ⟨r, hr⟩)) ''
        (if isUpper then rectUpperFaceHull (F.reg z) (P.stepLevel ⟨r, hr⟩)
          else rectLowerFaceHull (F.reg z) (P.stepLevel ⟨r, hr⟩)),
      (if isUpper then ((F.reg z).upper (P.stepLevel ⟨r, hr⟩) : ℝ)
        else ((F.reg z).lower (P.stepLevel ⟨r, hr⟩) : ℝ)) +
        (a : ℝ) * (P.stepVec ⟨r, hr⟩ (P.stepLevel ⟨r, hr⟩) : ℝ), P.H⟩ : PkgData n).euclidSet,
      ((F.reg z).lower (P.stepLevel ⟨r, hr⟩) : ℝ) ≤ x (P.stepLevel ⟨r, hr⟩) ∧
      x (P.stepLevel ⟨r, hr⟩) ≤ ((F.reg z).upper (P.stepLevel ⟨r, hr⟩) : ℝ)) :
    let k₀ : Fin P.Q := ⟨r, hr⟩
    let v₀ := P.stepVec k₀
    let i₀ := P.stepLevel k₀
    let p : PkgData n := ⟨i₀, r, v₀,
      (fun y ↦ y + (a : ℝ) • intToEuclid v₀) ''
        (if isUpper then rectUpperFaceHull (F.reg z) i₀ else rectLowerFaceHull (F.reg z) i₀),
      (if isUpper then ((F.reg z).upper i₀ : ℝ) else ((F.reg z).lower i₀ : ℝ)) +
        (a : ℝ) * (v₀ i₀ : ℝ), P.H⟩
    IsPolyhedronDim (n - 1) p.base ∧
    (∀ x ∈ p.base, x p.level = p.baseCoord) ∧
    IsNDimLeMHedron P.a p.euclidSet ∧
    (∃ specs : Fin P.a → HalfSpaceSpec n,
      p.euclidSet = polyhedronOfSpecs specs ∧
      ∀ j : Fin P.a, ∃ u ∈ P.wFin (2 * (r + 1)), (specs j).normal = intToEuclid u) ∧
    (∀ i' : Fin n,
      Metric.diam ((fun y : EuclideanSpace ℝ (Fin n) ↦ y i') '' p.euclidSet) ≤
        P.lSeq r * ((P.D : ℝ) + 1) + if r = 0 then (P.H : ℝ) * (P.t : ℝ) else 0) ∧
    (∀ x ∈ p.euclidSet, ∃ y ∈ rectHull (F.reg z), ∀ i' : Fin n,
      |x i' - y i'| ≤ (P.t : ℝ) * ((P.D : ℝ) + 1) + driftBound n P.D r) := by
  intro k₀ v₀ i₀ p
  have hvi₀ : v₀ i₀ ≠ 0 := P.stepVec_coord_ne_zero k₀
  obtain ⟨hdimB, specs_B, hB_eq, hB_norms⟩ :=
    rectFaceHull_specs_and_dim (F.reg z) (F.reg_nondegen z) i₀ isUpper
      ((a : ℝ) • intToEuclid v₀)
  have hbase_coord : ∀ x ∈ p.base, x p.level = p.baseCoord := by
    rintro _ ⟨y, hy, rfl⟩; dsimp only [p]
    have hyi : y i₀ = if isUpper then ((F.reg z).upper i₀ : ℝ) else ((F.reg z).lower i₀ : ℝ) := by
      cases isUpper
      · exact (mem_rectLowerFaceHull_iff.mp hy).2
      · exact (mem_rectUpperFaceHull_iff.mp hy).2
    simp [hyi, intToEuclid_apply]
  have hA_zero : (0 : Fin n → ℤ) ∉ P.aFin := fun h0 ↦ by
    have h0' : (0 : Fin n → ℤ) ∈ (P.wFin (2 * P.Q) : Set (Fin n → ℤ)) :=
      P.A_fin_eq ▸ Finset.mem_coe.mpr h0
    rw [P.coe_W_fin] at h0'
    exact zero_notMem_normalsStep
      (fun hs0 ↦ zero_notMem_symGenSet P.hS₀_zero (P.coe_S_fin ▸ hs0)) (2 * P.Q) h0'
  have he_pos : Combinatorics.Grid.stdBasisVec n i₀ ∈ P.aFin := by
    rw [P.A_fin_eq, ← Finset.mem_coe, P.coe_W_fin]; exact stdBasisVec_mem_normalsStep _ _ i₀
  have he_neg : -Combinatorics.Grid.stdBasisVec n i₀ ∈ P.aFin := by
    rw [P.A_fin_eq, ← Finset.mem_coe, P.coe_W_fin]
    exact neg_mem_normalsStep_of_mem (stdBasisVec_mem_normalsStep _ _ i₀)
  have hW0 : ∀ r' : Fin (n + n + 2),
      ∃ w ∈ normalsStep (P.sFin : Set (Fin n → ℤ)) 0, (specs_B r').normal = intToEuclid w := by
    intro r'; obtain ⟨u, hu_eq, hu_c⟩ := hB_norms r'; refine ⟨u, ?_, hu_eq⟩
    rcases hu_c with rfl | rfl | ⟨j, rfl | rfl⟩
    · exact stdBasisVec_mem_normalsStep _ 0 i₀
    · exact neg_mem_normalsStep_of_mem (stdBasisVec_mem_normalsStep _ 0 i₀)
    · exact stdBasisVec_mem_normalsStep _ 0 j
    · exact neg_mem_normalsStep_of_mem (stdBasisVec_mem_normalsStep _ 0 j)
  have hcand_W1 : candidatePrimitiveNormals {v₀}
      (normalsStep (P.sFin : Set (Fin n → ℤ)) 0 ∪
        {Combinatorics.Grid.stdBasisVec n i₀, -Combinatorics.Grid.stdBasisVec n i₀}) ⊆
      normalsStep (P.sFin : Set (Fin n → ℤ)) 1 := by
    intro u hu; rw [normalsStep_succ]; right
    rcases (candidatePrimitiveNormals_def _ _ ▸ hu) with ⟨hprim, w₁, hw₁, w₂, hw₂, v, hv, hrest⟩
    rw [candidatePrimitiveNormals_def]
    have hmem0 : ∀ w ∈ normalsStep (P.sFin : Set (Fin n → ℤ)) 0 ∪
        {Combinatorics.Grid.stdBasisVec n i₀, -Combinatorics.Grid.stdBasisVec n i₀},
        w ∈ normalsStep (P.sFin : Set (Fin n → ℤ)) 0 := fun w hw ↦ by
      rcases hw with h | h
      · exact h
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
        rcases h with rfl | rfl
        · exact stdBasisVec_mem_normalsStep _ 0 i₀
        · exact neg_mem_normalsStep_of_mem (stdBasisVec_mem_normalsStep _ 0 i₀)
    have hv' : v ∈ (P.sFin : Set (Fin n → ℤ)) := by
      rw [Set.mem_singleton_iff] at hv; subst hv; exact Finset.mem_coe.mpr (P.stepVec_mem k₀)
    exact ⟨hprim, w₁, hmem0 w₁ hw₁, w₂, hmem0 w₂ hw₂, v, hv', hrest⟩
  have hcand_sub : candidatePrimitiveNormals {v₀}
      (normalsStep (P.sFin : Set (Fin n → ℤ)) 0 ∪
        {Combinatorics.Grid.stdBasisVec n i₀, -Combinatorics.Grid.stdBasisVec n i₀}) ⊆
      (P.aFin : Set (Fin n → ℤ)) := fun u hu ↦ by
    rw [P.A_fin_eq, P.coe_W_fin]
    exact normalsStep_mono _ (by omega : 1 ≤ 2 * P.Q) (hcand_W1 hu)
  obtain ⟨hP_ndim_card, specs_P, hP_eq_specs, _, hP_cases⟩ :=
    polyPackage_isNDimLeMHedron_normals P.hn i₀
      ((if isUpper then ((F.reg z).upper i₀ : ℝ) else ((F.reg z).lower i₀ : ℝ)) +
        (a : ℝ) * (v₀ i₀ : ℝ))
      hW0 (hB_eq ▸ hdimB) (hB_eq ▸ hbase_coord) hvi₀
      (Nat.cast_pos.mpr P.one_le_H) hA_zero he_pos he_neg hcand_sub
  let eCard : Fin P.a ≃ Fin P.aFin.card := finCongr P.a_eq
  let specs_P' : Fin P.a → HalfSpaceSpec n := fun j ↦ specs_P (eCard j)
  have hP_eq_specs' : polyPackage (polyhedronOfSpecs specs_B) (intToEuclid v₀) i₀ (P.H : ℝ) =
      polyhedronOfSpecs specs_P' := by
    rw [hP_eq_specs]; ext x; simp only [mem_polyhedronOfSpecs, specs_P']
    exact ⟨fun hx j ↦ hx (eCard j), fun hx j ↦ by simpa using hx (eCard.symm j)⟩
  have hP_eq_euclid : p.euclidSet =
      polyPackage (polyhedronOfSpecs specs_B) (intToEuclid v₀) i₀ (P.H : ℝ) := by
    rw [PkgData.euclidSet_def]; dsimp only [p]; rw [hB_eq]
  refine ⟨hdimB, hbase_coord, P.a_eq ▸ (hP_eq_euclid ▸ hP_ndim_card),
    ⟨specs_P', hP_eq_euclid.trans hP_eq_specs', fun j ↦ ?_⟩, fun i' ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨u, hu_eq, hu_c⟩ := hP_cases (eCard j)
    refine ⟨u, ?_, hu_eq⟩
    rw [← Finset.mem_coe, P.coe_W_fin]
    have hu1 : u ∈ normalsStep (P.sFin : Set (Fin n → ℤ)) 1 := by
      rcases hu_c with rfl | rfl | hcand
      · exact stdBasisVec_mem_normalsStep _ 1 i₀
      · exact neg_mem_normalsStep_of_mem (stdBasisVec_mem_normalsStep _ 1 i₀)
      · exact hcand_W1 hcand
    exact normalsStep_mono _ (by omega : 1 ≤ 2 * (r + 1)) hu1
  · have hB_sub_R : p.base ⊆ (fun y ↦ y + (a : ℝ) • intToEuclid v₀) '' rectHull (F.reg z) := by
      refine Set.image_mono ?_; cases isUpper
      · exact rectLowerFaceHull_subset _ _
      · exact rectUpperFaceHull_subset _ _
    have hdiam_B : Metric.diam ((fun y : EuclideanSpace ℝ (Fin n) ↦ y i') '' p.base) ≤
        (P.D : ℝ) + 1 := by
      refine Metric.diam_le_of_forall_dist_le (by positivity) ?_
      rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩
      obtain ⟨u₁, hu₁, rfl⟩ := hB_sub_R hy₁
      obtain ⟨u₂, hu₂, rfl⟩ := hB_sub_R hy₂
      rw [Real.dist_eq]; simp only [PiLp.add_apply, add_sub_add_right_eq_sub, abs_le]
      have h1 := mem_rectHull_iff.mp hu₁ i'
      have h2 := mem_rectHull_iff.mp hu₂ i'
      have hloR : ((F.reg z).lower i' : ℝ) = 0 := by
        exact_mod_cast F.reg_lower_of_mem_cornerSet hz i'
      have hupR : ((F.reg z).upper i' : ℝ) ≤ (P.D : ℝ) + 1 := by
        exact_mod_cast (F.reg_upper_le_of_mem_cornerSet hz i').2
      exact ⟨by linarith, by linarith⟩
    have hdiam_pkg := polyPackage_coord_diam_le hdimB.nonempty hdimB.isBounded hbase_coord
      hvi₀ (Nat.cast_nonneg P.H) i'
    have h2 : (P.H : ℝ) * (intVecSupNorm v₀ : ℝ) ≤ (P.H : ℝ) * (P.t : ℝ) :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (P.supNorm_le_t v₀ (P.stepVec_mem k₀)))
        (Nat.cast_nonneg P.H)
    rw [PkgData.euclidSet_def]
    rcases Nat.eq_zero_or_pos r with rfl | hr_pos
    · simp only [↓reduceIte]
      have h1 : (P.D : ℝ) + 1 ≤ P.lSeq 0 * ((P.D : ℝ) + 1) :=
        le_mul_of_one_le_left (by positivity) (P.one_le_lSeq 0)
      linarith
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hr_pos.ne'), add_zero]
      obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr_pos.ne'
      rw [Nat.succ_eq_add_one]
      have h1Ht : 1 + (P.H : ℝ) * (P.t : ℝ) ≤ P.lSeq (r' + 1) := by
        rw [P.lSeq_succ r', P.lPrimeSeq_succ r']
        have := P.one_le_lSeq r'
        have : 0 ≤ 2 * (P.lam : ℝ) / (P.cPrimeSeq (r' + 1) : ℝ) := by positivity
        have : 0 ≤ (P.lam : ℝ) / (8 * (P.a : ℝ) * (P.cPrimeSeq (r' + 1) : ℝ)) := by positivity
        linarith
      have hD_le : (P.D : ℝ) ≤ P.lSeq (r' + 1) * (P.D : ℝ) :=
        le_mul_of_one_le_left (Nat.cast_nonneg P.D) (P.one_le_lSeq (r' + 1))
      have hl_split : P.lSeq (r' + 1) * ((P.D : ℝ) + 1) =
          P.lSeq (r' + 1) * (P.D : ℝ) + P.lSeq (r' + 1) := by ring
      have hpi : p.level = i₀ := rfl
      rw [hpi] at hdiam_pkg
      dsimp only [p]
      linarith
  · let F₀ := if isUpper then rectUpperFaceHull (F.reg z) i₀ else rectLowerFaceHull (F.reg z) i₀
    have hF₀_sub : F₀ ⊆ rectHull (F.reg z) := by
      dsimp only [F₀]; cases isUpper
      · exact rectLowerFaceHull_subset _ _
      · exact rectUpperFaceHull_subset _ _
    have hF₀_coord : ∀ y ∈ F₀, y i₀ =
        if isUpper then ((F.reg z).upper i₀ : ℝ) else ((F.reg z).lower i₀ : ℝ) := fun y hy ↦ by
      dsimp only [F₀]; cases isUpper
      · exact (mem_rectLowerFaceHull_iff.mp hy).2
      · exact (mem_rectUpperFaceHull_iff.mp hy).2
    obtain ⟨y, hyR, hxy⟩ := polyPackage_linf_dist_le_rectHull (F.reg z) hF₀_sub hF₀_coord
      hvi₀ a (P.H : ℝ) hp_strip x hx
    refine ⟨y, hyR, fun i' ↦ (hxy i').trans ?_⟩
    have hv_sup : (intVecSupNorm v₀ : ℝ) ≤ (P.t : ℝ) :=
      Nat.cast_le.mpr (P.supNorm_le_t v₀ (P.stepVec_mem k₀))
    have hside_le : ((F.reg z).upper i₀ : ℝ) - ((F.reg z).lower i₀ : ℝ) ≤ (P.D : ℝ) + 1 := by
      have h1 : ((F.reg z).sideLen i₀ : ℝ) =
        ((F.reg z).upper i₀ : ℝ) - ((F.reg z).lower i₀ : ℝ) := by
        exact_mod_cast (F.reg z).natCast_sideLen i₀
      rcases F.reg_sideLen z i₀ with h | h <;> rw [h] at h1 <;> push_cast at h1 <;> linarith
    have hdr_nn : 0 ≤ driftBound n P.D r := driftBound_nonneg n P.D r
    have hmul : (intVecSupNorm v₀ : ℝ) *
        (((F.reg z).upper i₀ : ℝ) - ((F.reg z).lower i₀ : ℝ)) ≤
        (P.t : ℝ) * ((P.D : ℝ) + 1) :=
      mul_le_mul hv_sup hside_le (sub_nonneg.mpr (Int.cast_le.mpr (F.reg_nondegen z i₀).le))
        (Nat.cast_nonneg P.t)
    linarith

/-- Advance one substep `s → s + 1` at global round `r` when `P.stepLevel ⟨r, hr⟩ = ⟨0, P.hn⟩`. -/
noncomputable def advanceLevelZeroSubstep {n d₀ : ℕ} {S₀ : Set (Fin n → ℤ)}
    {P : ConstructionParams n d₀ S₀} {F : ClopenFramework n P.D P.delta}
    {r : ℕ} {hr : r < P.Q} {s : ℕ} {hs : s ≤ F.K}
    (st : RoundState P F r hr s hs) (hs_lt : s < F.K)
    (hlev : P.stepLevel ⟨r, hr⟩ = ⟨0, P.hn⟩) :
    RoundState P F r hr (s + 1) hs_lt := by
  classical
  let s₀ : Fin F.K := ⟨s, hs_lt⟩
  let k₀ : Fin P.Q := ⟨r, hr⟩
  let newFn : LocalSnapshot n P.t P.D → Finset (PkgData n) := levelZeroNewPkgs P r hr
  let nextPkgs : addFreePart Bool (Fin n → ℤ) → Finset (PkgData n) :=
    fun z ↦ if z ∈ F.X s₀ then st.pkgs z ∪ newFn (localSnapshot F P.t st.pkgs z) else st.pkgs z
  have hvalid_at : ∀ z ∈ F.X s₀,
      ValidL0Output P r hr (localSnapshot F P.t st.pkgs z)
        (newFn (localSnapshot F P.t st.pkgs z)) := fun z hzX ↦ by
    have hz : z ∈ F.cornerSet := by rw [F.cornerSet_def]; exact F.X_subset s₀ hzX
    have hex := exists_validL0Output st hlev hz
    dsimp only [newFn, levelZeroNewPkgs]
    rw [dite_eq_left hex]
    exact hex.choose_spec
  have hnew_prop : ∀ z ∈ F.X s₀, ∀ pkg ∈ newFn (localSnapshot F P.t st.pkgs z),
      pkg.roundIdx = r ∧ pkg.level = P.stepLevel k₀ ∧ pkg.vec = P.stepVec k₀ ∧ pkg.H = P.H ∧
      IsPolyhedronDim (n - 1) pkg.base ∧
      (∀ x ∈ pkg.base, x pkg.level = pkg.baseCoord) ∧
      IsNDimLeMHedron P.a pkg.euclidSet ∧
      (∃ specs : Fin P.a → HalfSpaceSpec n,
        pkg.euclidSet = polyhedronOfSpecs specs ∧
        ∀ j : Fin P.a, ∃ u ∈ P.wFin (2 * (pkg.roundIdx + 1)),
          (specs j).normal = intToEuclid u) ∧
      (∀ i' : Fin n,
        Metric.diam ((fun y : EuclideanSpace ℝ (Fin n) ↦ y i') '' pkg.euclidSet) ≤
          P.lSeq pkg.roundIdx * ((P.D : ℝ) + 1) +
            if pkg.roundIdx = 0 then (P.H : ℝ) * (P.t : ℝ) else 0) ∧
      (∀ x ∈ pkg.euclidSet, ∃ y ∈ rectHull (F.reg z), ∀ i' : Fin n,
        |x i' - y i'| ≤ (P.t : ℝ) * ((P.D : ℝ) + 1) + driftBound n P.D pkg.roundIdx) := by
    intro z hzX pkg hpkg
    have hz : z ∈ F.cornerSet := by rw [F.cornerSet_def]; exact F.X_subset s₀ hzX
    obtain ⟨aU, aL, hout, hstripU, hstripL, _, _⟩ := hvalid_at z hzX
    dsimp only at hout hstripU hstripL
    rw [hout, Finset.mem_insert, Finset.mem_singleton] at hpkg
    rcases hpkg with rfl | rfl
    · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := levelZeroFacePkg_props P F hr hz true aU hstripU
      exact ⟨rfl, rfl, rfl, rfl, h1, h2, h3, h4, h5, h6⟩
    · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := levelZeroFacePkg_props P F hr hz false aL hstripL
      exact ⟨rfl, rfl, rfl, rfl, h1, h2, h3, h4, h5, h6⟩
  refine
    { pkgs := nextPkgs
      locConst := (isLocallyConstant_update_on_X F P.t st.locConst newFn s₀).1
      empty_outside := fun z hz ↦ by
        have hnotX : z ∉ F.X s₀ := fun h ↦ hz (by rw [F.cornerSet_def]; exact F.X_subset s₀ h)
        dsimp only [nextPkgs]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnotX)]
        exact st.empty_outside z hz
      valid := fun z hz pkg hpkg ↦ ?_
      cover := fun k z hz hcase x hcross ↦ ?_
      diam_le := fun z hz pkg hpkg i' ↦ ?_
      card_le := fun z hz ↦ ?_
      sep := fun z₁ hz₁ z₂ hz₂ g hg pkg₁ hpkg₁ pkg₂ hpkg₂ hne ↦ ?_
      prox := fun z hz pkg hpkg x hx ↦ ?_ }
  · dsimp only [nextPkgs] at hpkg
    split_ifs at hpkg with hzX
    · have hnot_later : ∀ s' : Fin F.K, z ∈ F.X s' → s + 1 ≤ s'.1 → False := fun s' hs' hs_le ↦ by
        have hs_eq : s' = s₀ := by
          by_contra hne; exact Set.disjoint_left.mp (F.X_disjoint hne) hs' hzX
        subst hs_eq; change s + 1 ≤ s at hs_le; omega
      rcases Finset.mem_union.mp hpkg with hold | hnew
      · obtain ⟨h1, _, h3, h4, h5, h6, h7, h8⟩ := st.valid z hz pkg hold
        exact ⟨h1, fun s' hs' hs_le ↦ (hnot_later s' hs' hs_le).elim, h3, h4, h5, h6, h7, h8⟩
      · obtain ⟨hr_eq, hl_eq, hv_eq, hH_eq, hdimB, hcoordB, hndim, hspecs, _, _⟩ :=
          hnew_prop z hzX pkg hnew
        exact ⟨hr_eq.le, fun s' hs' hs_le ↦ (hnot_later s' hs' hs_le).elim,
          hH_eq, ⟨k₀, hr_eq, hl_eq, hv_eq⟩, hdimB, hcoordB, hndim, hspecs⟩
    · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := st.valid z hz pkg hpkg
      exact ⟨h1, fun s' hs' hs_le ↦ h2 s' hs' (by omega), h3, h4, h5, h6, h7, h8⟩
  · have hcase_split : (k.1 < r ∨ (k.1 = r ∧ ∃ s' : Fin F.K, s'.1 < s ∧ z ∈ F.X s')) ∨
        (k.1 = r ∧ z ∈ F.X s₀) := by
      rcases hcase with hlt | ⟨heq, s', hs'lt, hz_s'⟩
      · exact Or.inl (Or.inl hlt)
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hs'lt with h1 | h2
        · exact Or.inl (Or.inr ⟨heq, s', h1, hz_s'⟩)
        · have hs'_eq : s' = s₀ := Fin.ext h2
          subst hs'_eq; exact Or.inr ⟨heq, hz_s'⟩
    rcases hcase_split with hold_case | ⟨hkr, hzX⟩
    · obtain ⟨g, hg, pkg, hpkg, hpkg_r, hpkg_c⟩ := st.cover k z hz hold_case x hcross
      refine ⟨g, hg, pkg, ?_, hpkg_r, hpkg_c⟩
      dsimp only [nextPkgs]; split_ifs
      · exact Finset.mem_union_left _ hpkg
      · exact hpkg
    · have hk_eq : k = k₀ := Fin.ext hkr
      subst hk_eq
      obtain ⟨aU, aL, hout, _, _, _, _⟩ := hvalid_at z hzX
      have h0_nb : (0 : Fin n → ℤ) ∈ F.nearbyFinset P.t z :=
        F.mem_nearbyFinset_of_dist_le (u := 0) (w := 0) hz (by simpa [freeShift_zero] using hz)
          (F.zero_mem_reg z) (by simpa [freeShift_zero] using F.zero_mem_reg z) (by simp)
      have hnext0 : nextPkgs (freeShift (0 : Fin n → ℤ) z) =
          st.pkgs z ∪ newFn (localSnapshot F P.t st.pkgs z) := by
        dsimp only [nextPkgs]
        rw [freeShift_zero, ite_eq_left_iff.mpr (fun h ↦ absurd hzX h)]
      have h0_img : ∀ B : Set (EuclideanSpace ℝ (Fin n)),
          (fun y ↦ y + intToEuclid (0 : Fin n → ℤ)) '' B = B := fun B ↦ by
        simp [intToEuclid_zero]
      rcases hcross with hU | hL
      · have hmemU : (⟨P.stepLevel ⟨r, hr⟩, r, P.stepVec ⟨r, hr⟩,
            (fun y ↦ y + (aU : ℝ) • intToEuclid (P.stepVec ⟨r, hr⟩)) ''
              rectUpperFaceHull (localSnapshot F P.t st.pkgs z).1 (P.stepLevel ⟨r, hr⟩),
            ((localSnapshot F P.t st.pkgs z).1.upper (P.stepLevel ⟨r, hr⟩) : ℝ) +
              (aU : ℝ) * (P.stepVec ⟨r, hr⟩ (P.stepLevel ⟨r, hr⟩) : ℝ), P.H⟩ : PkgData n) ∈
            nextPkgs (freeShift (0 : Fin n → ℤ) z) := by
          rw [hnext0, hout]; exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
        refine ⟨0, h0_nb, _, hmemU, rfl, ?_⟩
        rw [h0_img]
        exact (crosses_translate_image (rectUpperFaceHull (F.reg z) (P.stepLevel k₀))
          (intToEuclid (P.stepVec k₀)) x (aU : ℝ)).mpr hU
      · have hmemL : (⟨P.stepLevel ⟨r, hr⟩, r, P.stepVec ⟨r, hr⟩,
            (fun y ↦ y + (aL : ℝ) • intToEuclid (P.stepVec ⟨r, hr⟩)) ''
              rectLowerFaceHull (localSnapshot F P.t st.pkgs z).1 (P.stepLevel ⟨r, hr⟩),
            ((localSnapshot F P.t st.pkgs z).1.lower (P.stepLevel ⟨r, hr⟩) : ℝ) +
              (aL : ℝ) * (P.stepVec ⟨r, hr⟩ (P.stepLevel ⟨r, hr⟩) : ℝ), P.H⟩ : PkgData n) ∈
            nextPkgs (freeShift (0 : Fin n → ℤ) z) := by
          rw [hnext0, hout]
          exact Finset.mem_union_right _
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        refine ⟨0, h0_nb, _, hmemL, rfl, ?_⟩
        rw [h0_img]
        exact (crosses_translate_image (rectLowerFaceHull (F.reg z) (P.stepLevel k₀))
          (intToEuclid (P.stepVec k₀)) x (aL : ℝ)).mpr hL
  · dsimp only [nextPkgs] at hpkg
    split_ifs at hpkg with hzX
    · rcases Finset.mem_union.mp hpkg with hold | hnew
      · exact st.diam_le z hz pkg hold i'
      · exact (hnew_prop z hzX pkg hnew).2.2.2.2.2.2.2.2.1 i'
    · exact st.diam_le z hz pkg hpkg i'
  · dsimp only [nextPkgs]
    split_ifs with hzX
    · obtain ⟨_, _, hout, _, _, _, _⟩ := hvalid_at z hzX
      have hnew_card : (newFn (localSnapshot F P.t st.pkgs z)).card ≤ 2 := by
        rw [hout]; exact (Finset.card_insert_le _ _).trans (by simp)
      refine ⟨?_, fun _ _ s' hs' hs_le ↦ ?_⟩
      · rcases Nat.eq_zero_or_pos r with rfl | hr_pos
        · have hemp : st.pkgs z = ∅ := by
            ext pkg; simp only [Finset.notMem_empty, iff_false]; intro hp
            have hlt := (st.valid z hz pkg hp).2.1 s₀ hzX le_rfl
            omega
          rw [hemp, Finset.empty_union, P.bSeq_zero]; exact hnew_card
        · obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr_pos.ne'
          have hold_le : (st.pkgs z).card ≤ P.bSeq r' := (st.card_le z hz).2 r' rfl s₀ hzX le_rfl
          have h2 : 2 ≤ 2 ^ (1 + P.N₀ * P.a * P.bPrimeSeq (r' + 1)) :=
            (pow_one 2).symm.trans_le (Nat.pow_le_pow_right (by omega) (Nat.le_add_right 1 _))
          have hb_diff : P.bSeq r' + 2 ≤ P.bSeq (r' + 1) := by
            have hbp : P.bSeq r' ≤ P.bPrimeSeq (r' + 1) := by
              rw [P.bPrimeSeq_succ r']; exact Nat.le_add_left _ _
            rw [P.bSeq_succ r']
            omega
          change (st.pkgs z ∪ newFn (localSnapshot F P.t st.pkgs z)).card ≤ P.bSeq (r' + 1)
          calc (st.pkgs z ∪ newFn (localSnapshot F P.t st.pkgs z)).card
              ≤ (st.pkgs z).card + (newFn (localSnapshot F P.t st.pkgs z)).card :=
                Finset.card_union_le _ _
            _ ≤ P.bSeq r' + 2 := Nat.add_le_add hold_le hnew_card
            _ ≤ P.bSeq (r' + 1) := hb_diff
      · exfalso
        have hs_eq : s' = s₀ := by
          by_contra hne; exact Set.disjoint_left.mp (F.X_disjoint hne) hs' hzX
        subst hs_eq; change s + 1 ≤ s at hs_le; omega
    · refine ⟨(st.card_le z hz).1, fun r' hr_eq s' hs' hs_le ↦
        (st.card_le z hz).2 r' hr_eq s' hs' (by omega)⟩
  · have hprox_next : ∀ z ∈ F.cornerSet, ∀ pkg ∈ nextPkgs z, ∀ x ∈ pkg.euclidSet,
        ∃ y ∈ rectHull (F.reg z), ∀ i' : Fin n,
          |x i' - y i'| ≤ (P.t : ℝ) * ((P.D : ℝ) + 1) + (3 / 200 : ℝ) * (P.D : ℝ) := by
      intro z hz pkg hpkg x hx
      dsimp only [nextPkgs] at hpkg
      split_ifs at hpkg with hzX
      · rcases Finset.mem_union.mp hpkg with hold | hnew
        · exact st.prox_le_global hz hold hx
        · obtain ⟨_, _, _, _, _, _, _, _, _, hpr⟩ := hnew_prop z hzX pkg hnew
          obtain ⟨y, hyR, hxy⟩ := hpr x hx
          refine ⟨y, hyR, fun i' ↦ (hxy i').trans ?_⟩
          have hle : driftBound n P.D pkg.roundIdx ≤ (3 / 200 : ℝ) * (P.D : ℝ) := by
            refine (driftBound_le n P.D pkg.roundIdx).trans ?_
            split_ifs
            · positivity
            · exact le_rfl
          linarith
      · exact st.prox_le_global hz hpkg hx
    have hsep_new_any : ∀ z₁ ∈ F.cornerSet, ∀ z₂ ∈ F.cornerSet, ∀ g : Fin n → ℤ,
        freeShift g z₁ = z₂ → z₁ ∈ F.X s₀ →
        ∀ pkg₁ ∈ newFn (localSnapshot F P.t st.pkgs z₁),
        ∀ pkg₂ ∈ nextPkgs z₂, (z₁ ≠ z₂ ∨ pkg₁ ≠ pkg₂) →
        ENNReal.ofReal ((P.D : ℝ) / (P.cSeq r : ℝ)) ≤
          setEuclidDist pkg₁.euclidSet ((fun y ↦ y + intToEuclid g) '' pkg₂.euclidSet) := by
      intro z₁ hz₁ z₂ hz₂ g hg hz₁X pkg₁ hpkg₁ pkg₂ hpkg₂ hne
      by_cases hg_nb : g ∈ F.nearbyFinset P.t z₁
      · obtain ⟨aU, aL, hout, _, _, hUL, hobs⟩ := hvalid_at z₁ hz₁X
        have hg_ball : g ∈ snapshotBall n P.t P.D :=
          mem_supBallFinset_iff.mpr (F.mem_nearbyFinset_iff.mp hg_nb).1
        have hg_snap : isNearbyInSnapshot (localSnapshot F P.t st.pkgs z₁) ⟨g, hg_ball⟩ := by
          obtain ⟨_, hc, u, hu, w, hw, hd⟩ := F.mem_nearbyFinset_iff.mp hg_nb
          exact ⟨decide_eq_true hc, u, hu, w, hw, hd⟩
        by_cases hz_eq : z₁ = z₂
        · subst hz_eq
          have hg0 : g = 0 := eq_zero_of_freeShift_eq hg
          subst hg0
          have hsim : (fun y ↦ y + intToEuclid (0 : Fin n → ℤ)) '' pkg₂.euclidSet =
              pkg₂.euclidSet := by simp [intToEuclid_zero]
          rw [hsim]
          dsimp only [nextPkgs] at hpkg₂
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hz₁X h)] at hpkg₂
          rcases Finset.mem_union.mp hpkg₂ with hold₂ | hnew₂
          · have h0_snap : isNearbyInSnapshot (localSnapshot F P.t st.pkgs z₁)
                ⟨0, mem_supBallFinset_iff.mpr (by simp)⟩ := by
              obtain ⟨_, hc, u, hu, w, hw, hd⟩ := F.mem_nearbyFinset_iff.mp hg_nb
              exact ⟨decide_eq_true hc, u, hu, w, hw, hd⟩
            have hobs0 := hobs ⟨0, mem_supBallFinset_iff.mpr (by simp)⟩ h0_snap pkg₂
              (by simpa [localSnapshot, freeShift_zero] using hold₂)
            have hsim0 : (fun y ↦ y + intToEuclid (0 : Fin n → ℤ)) '' pkg₂.euclidSet =
                pkg₂.euclidSet := by simp [intToEuclid_zero]
            rw [hsim0] at hobs0
            rw [hout, Finset.mem_insert, Finset.mem_singleton] at hpkg₁
            rcases hpkg₁ with rfl | rfl
            · exact hobs0.1
            · exact hobs0.2
          · have hne_pkg : pkg₁ ≠ pkg₂ := hne.resolve_left (fun h ↦ h rfl)
            rw [hout, Finset.mem_insert, Finset.mem_singleton] at hpkg₁ hnew₂
            rcases hpkg₁ with rfl | rfl <;> rcases hnew₂ with rfl | rfl
            · exact absurd rfl hne_pkg
            · exact hUL
            · rw [setEuclidDist_symm]; exact hUL
            · exact absurd rfl hne_pkg
        · have hz₂_notX : z₂ ∉ F.X s₀ := fun h ↦
            not_mem_nearbyFinset_of_mem_X P F hz₁X h hz_eq hg hg_nb
          have hold₂ : pkg₂ ∈ st.pkgs z₂ := by
            dsimp only [nextPkgs] at hpkg₂
            rwa [ite_eq_right_iff.mpr (fun h ↦ absurd h hz₂_notX)] at hpkg₂
          have hobsg := hobs ⟨g, hg_ball⟩ hg_snap pkg₂
            (by simpa [localSnapshot, hg] using hold₂)
          rw [hout, Finset.mem_insert, Finset.mem_singleton] at hpkg₁
          rcases hpkg₁ with rfl | rfl
          · exact hobsg.1
          · exact hobsg.2
      · have hdist0 := setEuclidDist_gt_of_not_mem_nearbyFinset P F hz₁ hz₂ hg hg_nb
          (fun x hx ↦ hprox_next z₁ hz₁ pkg₁
            (by dsimp only [nextPkgs]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hz₁X h)];
                exact Finset.mem_union_right _ hpkg₁) x hx)
          (fun x hx ↦ hprox_next z₂ hz₂ pkg₂ hpkg₂ x hx)
        have hc_le : (P.D : ℝ) / (P.cSeq r : ℝ) ≤ (P.D : ℝ) / (P.cSeq 0 : ℝ) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg P.D)
            (Nat.cast_pos.mpr P.one_le_cSeq_zero)
            (Nat.cast_le.mpr (P.cSeq_mono (Nat.zero_le r)))
        exact (ENNReal.ofReal_le_ofReal hc_le).trans hdist0
    have h1_cases : (z₁ ∈ F.X s₀ ∧ pkg₁ ∈ newFn (localSnapshot F P.t st.pkgs z₁)) ∨
        pkg₁ ∈ st.pkgs z₁ := by
      dsimp only [nextPkgs] at hpkg₁
      split_ifs at hpkg₁ with hz₁X
      · rcases Finset.mem_union.mp hpkg₁ with hold₁ | hnew₁
        · exact Or.inr hold₁
        · exact Or.inl ⟨hz₁X, hnew₁⟩
      · exact Or.inr hpkg₁
    rcases h1_cases with ⟨hz₁X, hnew₁⟩ | hold₁
    · exact hsep_new_any z₁ hz₁ z₂ hz₂ g hg hz₁X pkg₁ hnew₁ pkg₂ hpkg₂ hne
    · have h2_cases : (z₂ ∈ F.X s₀ ∧ pkg₂ ∈ newFn (localSnapshot F P.t st.pkgs z₂)) ∨
          pkg₂ ∈ st.pkgs z₂ := by
        dsimp only [nextPkgs] at hpkg₂
        split_ifs at hpkg₂ with hz₂X
        · rcases Finset.mem_union.mp hpkg₂ with hold₂ | hnew₂
          · exact Or.inr hold₂
          · exact Or.inl ⟨hz₂X, hnew₂⟩
        · exact Or.inr hpkg₂
      rcases h2_cases with ⟨hz₂X, hnew₂⟩ | hold₂
      · rw [← setEuclidDist_shift_symm]
        exact hsep_new_any z₂ hz₂ z₁ hz₁ (-g) (by rw [← hg, freeShift_neg_add])
          hz₂X pkg₂ hnew₂ pkg₁ hpkg₁ (hne.imp Ne.symm Ne.symm)
      · exact st.sep z₁ hz₁ z₂ hz₂ g hg pkg₁ hold₁ pkg₂ hold₂ hne
  · dsimp only [nextPkgs] at hpkg
    split_ifs at hpkg with hzX
    · rcases Finset.mem_union.mp hpkg with hold | hnew
      · exact st.prox z hz pkg hold x hx
      · exact (hnew_prop z hzX pkg hnew).2.2.2.2.2.2.2.2.2 x hx
    · exact st.prox z hz pkg hpkg x hx

/-- Advance a completed Level-0 round `RoundState P F r hr F.K le_rfl` to round `r + 1` at substep
`0` when `P.stepLevel ⟨r + 1, hr1⟩ = ⟨0, P.hn⟩`. -/
def advanceRoundLevelZero {n d₀ : ℕ} {S₀ : Set (Fin n → ℤ)}
    {P : ConstructionParams n d₀ S₀} {F : ClopenFramework n P.D P.delta}
    {r : ℕ} {hr : r < P.Q} (st : RoundState P F r hr F.K le_rfl)
    (hr1 : r + 1 < P.Q) (_ : P.stepLevel ⟨r + 1, hr1⟩ = ⟨0, P.hn⟩) :
    RoundState P F (r + 1) hr1 0 (Nat.zero_le F.K) where
  pkgs := st.pkgs
  locConst := st.locConst
  empty_outside := st.empty_outside
  valid := fun z hz pkg hpkg ↦ by
    obtain ⟨h1, _, h3, h4, h5, h6, h7, h8⟩ := st.valid z hz pkg hpkg
    exact ⟨Nat.le_succ_of_le h1, fun _ _ _ ↦ Nat.lt_succ_of_le h1, h3, h4, h5, h6, h7, h8⟩
  cover := fun k z hz hcase x hcross ↦ by
    have hk_le : k.1 ≤ r := by rcases hcase with h1 | ⟨_, s', hs', _⟩ <;> omega
    have hcase' : k.1 < r ∨ (k.1 = r ∧ ∃ s' : Fin F.K, s'.1 < F.K ∧ z ∈ F.X s') := by
      rcases Nat.lt_or_eq_of_le hk_le with hlt | heq
      · exact Or.inl hlt
      · have hz_mem : z ∈ {w | (F.reg w).lower = 0} := by rwa [F.cornerSet_def] at hz
        rw [← F.iUnion_X_eq, Set.mem_iUnion] at hz_mem
        obtain ⟨s', hs'⟩ := hz_mem
        exact Or.inr ⟨heq, s', s'.2, hs'⟩
    exact st.cover k z hz hcase' x hcross
  diam_le := st.diam_le
  card_le := fun z hz ↦
    ⟨(st.card_le z hz).1.trans (P.bSeq_le_succ r), fun r' hr_eq _ _ _ ↦ by
      have : r' = r := Nat.succ.inj hr_eq.symm
      subst this
      exact (st.card_le z hz).1⟩
  sep := fun z₁ hz₁ z₂ hz₂ g hg pkg₁ hpkg₁ pkg₂ hpkg₂ hne ↦ by
    have hc_le : (P.D : ℝ) / (P.cSeq (r + 1) : ℝ) ≤ (P.D : ℝ) / (P.cSeq r : ℝ) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg P.D)
        (Nat.cast_pos.mpr (P.one_le_cSeq r))
        (Nat.cast_le.mpr (P.cSeq_le_succ r))
    exact (ENNReal.ofReal_le_ofReal hc_le).trans
      (st.sep z₁ hz₁ z₂ hz₂ g hg pkg₁ hpkg₁ pkg₂ hpkg₂ hne)
  prox := st.prox

end LevelZeroInduction

end Papers.arxiv_2606_15627
