module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Su Gao, Tianhao Wang, "Strong Marker Sets for Arbitrary Generating Sets", arXiv:2606.15627,
https://arxiv.org/abs/2606.15627. Original paper copyright (c) 2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2606_15627.InductionSteps

/-!
# Marker Set Construction, Supremum-Norm Reduction, and Zero-Generator Counterexample

Formalization of Section 4.4, the Remark after Theorem 1.2, and zero-generator counterexamples
for literal Theorem 1.2 and the Remark after Theorem 1.2 in Su Gao and Tianhao Wang, *Strong
Marker Sets for Arbitrary Generating Sets* (`arXiv:2606.15627`) in Lean 4 with standard Lean
axioms:

1. **Final marker set construction (Section 4.4)**: `exists_strong_marker_set_of_roundState`,
   assembling per-package lattice markers from the terminal inductive state `RoundState` into a
   clopen strong marker set `M` with Euclidean spacing `d₀` and uniform bidirectional reachability
   bound `Δ`.
2. **Zero-generator counterexamples**: `not_thm_main_of_zero_mem` and
   `not_rem_infinity_of_zero_mem`, proving that if `0 ∈ S`, `1 ≤ n`, and `2 ≤ d₀`, then no clopen
   strong marker set with Euclidean or supremum-norm spacing `d₀` exists.
3. **Supremum-norm metric reduction (Remark after Theorem 1.2)**:
   `exists_strong_marker_set_supNorm_of_euclid`, transferring Euclidean strong marker sets with
   parameter `⌈√n · d₀⌉` to supremum-norm spacing `d₀`.

## Main declarations

- `Papers.arxiv_2606_15627.exists_strong_marker_set_of_roundState`
- `Papers.arxiv_2606_15627.not_thm_main_of_zero_mem`
- `Papers.arxiv_2606_15627.not_rem_infinity_of_zero_mem`
- `Papers.arxiv_2606_15627.exists_strong_marker_set_supNorm_of_euclid`

## Source correspondence

- `SMLAG.tex`:
  - Section 4.4 (lines 1342–1405): `exists_strong_marker_set_of_roundState`.
  - Theorem 1.2 (lines 154–161, 921): `not_thm_main_of_zero_mem`.
  - Remark after Theorem 1.2 (lines 163–174): `not_rem_infinity_of_zero_mem`,
    `exists_strong_marker_set_supNorm_of_euclid`.

## Formalization Notes

Theorem 1.2 (`SMLAG.tex:154–161`) and the Remark after Theorem 1.2 (`SMLAG.tex:163–174`) omit the
standing hypothesis `0 ∉ S` (which is assumed in Section 4.1 at line 921);
`not_thm_main_of_zero_mem` and `not_rem_infinity_of_zero_mem` refute the literal statements
whenever `0 ∈ S`, `1 ≤ n`, and `2 ≤ d₀`.
-/

public section

namespace Papers.arxiv_2606_15627

open Set Metric Filter Topology Descriptive
open scoped RealInnerProductSpace ENNReal BigOperators

/-! ### 1. Per-Package Marker Sets and Clopen Assembly (Section 4.4) -/

section MarkerAssembly

private noncomputable def pkgMarker {n d₀ : ℕ} {S₀ : Set (Fin n → ℤ)}
    (P : ConstructionParams n d₀ S₀) (pkg : PkgData n) : Set (Fin n → ℤ) :=
  let _ := Classical.propDecidable
  if h : pkg.H = P.H ∧ pkg.vec ∈ P.sFin ∧ pkg.vec pkg.level ≠ 0 ∧
      (∀ y ∈ pkg.base, y pkg.level = pkg.baseCoord) then
    Classical.choose (exists_polyPackage_marker_set_of_const_coord P.hn P.hd₀
      pkg.level h.2.2.1 pkg.base pkg.baseCoord h.2.2.2 (H := (pkg.H : ℝ))
      (by
        rw [h.1]
        exact Nat.cast_le.mpr (P.stripMarkerHeight_le_H pkg.level pkg.vec h.2.1 h.2.2.1)))
  else ∅

private lemma pkgMarker_spec {n d₀ : ℕ} {S₀ : Set (Fin n → ℤ)}
    (P : ConstructionParams n d₀ S₀) (pkg : PkgData n)
    (hH : pkg.H = P.H) (hmem : pkg.vec ∈ P.sFin) (hvi : pkg.vec pkg.level ≠ 0)
    (hbase : ∀ y ∈ pkg.base, y pkg.level = pkg.baseCoord) :
    (∀ u ∈ pkgMarker P pkg, intToEuclid u ∈ pkg.euclidSet) ∧
    (∀ u ∈ pkgMarker P pkg, ∀ w ∈ pkgMarker P pkg, u ≠ w → (d₀ : ℝ) ≤ euclidDist u w) ∧
    (∀ u : Fin n → ℤ, Crosses pkg.base (intToEuclid pkg.vec) (intToEuclid u) →
      ∃ a : ℤ, u + a • pkg.vec ∈ pkgMarker P pkg) := by
  have h : pkg.H = P.H ∧ pkg.vec ∈ P.sFin ∧ pkg.vec pkg.level ≠ 0 ∧
      (∀ y ∈ pkg.base, y pkg.level = pkg.baseCoord) := ⟨hH, hmem, hvi, hbase⟩
  have hspec := Classical.choose_spec (exists_polyPackage_marker_set_of_const_coord P.hn P.hd₀
    pkg.level h.2.2.1 pkg.base pkg.baseCoord h.2.2.2 (H := (pkg.H : ℝ))
    (by
      rw [h.1]
      exact Nat.cast_le.mpr (P.stripMarkerHeight_le_H pkg.level pkg.vec h.2.1 h.2.2.1)))
  have hEq : pkgMarker P pkg = Classical.choose (exists_polyPackage_marker_set_of_const_coord
      P.hn P.hd₀ pkg.level h.2.2.1 pkg.base pkg.baseCoord h.2.2.2 (H := (pkg.H : ℝ))
      (by
        rw [h.1]
        exact Nat.cast_le.mpr (P.stripMarkerHeight_le_H pkg.level pkg.vec h.2.1 h.2.2.1))) := by
    unfold pkgMarker
    exact dite_eq_left h
  rw [hEq, PkgData.euclidSet_def]
  exact hspec

private lemma valid_pkg_cond {n d₀ : ℕ} {S₀ : Set (Fin n → ℤ)}
    {P : ConstructionParams n d₀ S₀} {F : ClopenFramework n P.D P.delta}
    {r : ℕ} {hr : r < P.Q} {s : ℕ} {hs : s ≤ F.K}
    (st : RoundState P F r hr s hs) {z : addFreePart Bool (Fin n → ℤ)}
    (hz : z ∈ F.cornerSet) {pkg : PkgData n} (hpkg : pkg ∈ st.pkgs z) :
    pkg.H = P.H ∧ pkg.vec ∈ P.sFin ∧ pkg.vec pkg.level ≠ 0 ∧
      (∀ y ∈ pkg.base, y pkg.level = pkg.baseCoord) := by
  have hv := st.valid z hz pkg hpkg
  obtain ⟨k, _, hlev, hvec⟩ := hv.2.2.2.1
  exact ⟨hv.2.2.1, hvec ▸ P.stepVec_mem k, hlev ▸ hvec ▸ P.stepVec_coord_ne_zero k,
    hv.2.2.2.2.2.1⟩

private lemma continuous_cornerOf {n D delta : ℕ} (F : ClopenFramework n D delta) :
    Continuous F.cornerOf := by
  rw [continuous_iff_continuousAt]
  intro x
  have hlo : IsLocallyConstant (fun y ↦ (F.reg y).lower) :=
    F.reg_locallyConstant.comp Combinatorics.Grid.GenIntRect.lower
  have hU : IsOpen {y | (F.reg y).lower = (F.reg x).lower} := hlo.isOpen_fiber _
  have hEq : F.cornerOf =ᶠ[𝓝 x] freeShift (F.reg x).lower := by
    filter_upwards [hU.mem_nhds rfl] with y hy
    rw [F.cornerOf_def, hy]
  exact (continuous_freeShift (F.reg x).lower).continuousAt.congr hEq.symm

private lemma isClopen_preimage_of_isLocallyConstant {X Y : Type*} [TopologicalSpace X]
    {f : X → Y} (hf : IsLocallyConstant f) (A : Set Y) : IsClopen (f ⁻¹' A) :=
  ⟨isOpen_compl_iff.mp (hf Aᶜ), hf A⟩

private lemma neg_reg_lower_mem_cornerOf {n D delta : ℕ} (F : ClopenFramework n D delta)
    (x : addFreePart Bool (Fin n → ℤ)) :
    freeShift (-(F.reg x).lower) (F.cornerOf x) = x ∧
      -(F.reg x).lower ∈ (F.reg (F.cornerOf x)).toSet := by
  have hshift : freeShift (-(F.reg x).lower) (F.cornerOf x) = x := by
    rw [F.cornerOf_def, ← freeShift_add, neg_add_cancel, freeShift_zero]
  refine ⟨hshift, ?_⟩
  have hE : F.E (F.cornerOf x) (freeShift (-(F.reg x).lower) (F.cornerOf x)) := by
    rw [hshift]
    exact F.E_equiv.symm (F.E_cornerOf x)
  exact (F.E_freeShift_iff (F.cornerOf x) (-(F.reg x).lower)).mp hE

private lemma rectHull_coord_bounds_of_corner {n D delta : ℕ} (F : ClopenFramework n D delta)
    {z : addFreePart Bool (Fin n → ℤ)} (hz : z ∈ F.cornerSet)
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ rectHull (F.reg z)) (i : Fin n) :
    0 ≤ w i ∧ w i ≤ (D : ℝ) + 1 := by
  have hwi := (mem_rectHull_iff.mp hw) i
  have hlo : (F.reg z).lower i = 0 := F.reg_lower_of_mem_cornerSet hz i
  have hup : (F.reg z).upper i ≤ (D : ℤ) + 1 := (F.reg_upper_le_of_mem_cornerSet hz i).2
  have hupR : ((F.reg z).upper i : ℝ) ≤ (D : ℝ) + 1 := by exact_mod_cast hup
  rw [hlo, Int.cast_zero] at hwi
  exact ⟨hwi.1, hwi.2.trans hupR⟩

private lemma crosses_translate_sub {n : ℕ} {B : Set (EuclideanSpace ℝ (Fin n))}
    {v g u : Fin n → ℤ}
    (h : Crosses ((fun y ↦ y + intToEuclid g) '' B) (intToEuclid v) (intToEuclid u)) :
    Crosses B (intToEuclid v) (intToEuclid (u - g)) := by
  rw [crosses_iff] at h ⊢
  obtain ⟨a, y, hyB, hyEq⟩ := h
  refine ⟨a, ?_⟩
  have hEq : intToEuclid (u - g) + a • intToEuclid v = y := by
    rw [intToEuclid_sub]
    have h1 : intToEuclid u - intToEuclid g + a • intToEuclid v =
        (intToEuclid u + a • intToEuclid v) - intToEuclid g := by abel
    rw [h1, ← hyEq, add_sub_cancel_right]
  rwa [hEq]

private lemma d0_le_D_div_cSeq {n d₀ : ℕ} {S₀ : Set (Fin n → ℤ)}
    (P : ConstructionParams n d₀ S₀) :
    (d₀ : ℝ) ≤ (P.D : ℝ) / (P.cSeq (P.Q - 1) : ℝ) := by
  have hc_pos : (0 : ℝ) < (P.cSeq (P.Q - 1) : ℝ) :=
    Nat.cast_pos.mpr (P.one_le_cSeq (P.Q - 1))
  rw [le_div_iff₀ hc_pos]
  have ha : (1 : ℝ) ≤ (P.a : ℝ) := Nat.one_le_cast.mpr P.one_le_a
  have hl : (1 : ℝ) ≤ P.lSeq (P.Q - 1) := P.one_le_lSeq (P.Q - 1)
  have ht : (1 : ℝ) ≤ (P.t : ℝ) := Nat.one_le_cast.mpr P.one_le_t
  have hd : (0 : ℝ) ≤ (d₀ : ℝ) := Nat.cast_nonneg d₀
  have h1 : (1 : ℝ) ≤ 8 * (P.a : ℝ) * P.lSeq (P.Q - 1) * (P.t : ℝ) := by
    have h2 : (1 : ℝ) ≤ (P.a : ℝ) * P.lSeq (P.Q - 1) := by nlinarith
    have h3 : (1 : ℝ) ≤ (P.a : ℝ) * P.lSeq (P.Q - 1) * (P.t : ℝ) := by nlinarith
    linarith
  have hprod : (d₀ : ℝ) * (P.cSeq (P.Q - 1) : ℝ) ≤
      8 * (P.a : ℝ) * (P.cSeq (P.Q - 1) : ℝ) * P.lSeq (P.Q - 1) * (d₀ : ℝ) * (P.t : ℝ) := by
    have hnn : 0 ≤ (d₀ : ℝ) * (P.cSeq (P.Q - 1) : ℝ) := mul_nonneg hd hc_pos.le
    calc (d₀ : ℝ) * (P.cSeq (P.Q - 1) : ℝ)
        = ((d₀ : ℝ) * (P.cSeq (P.Q - 1) : ℝ)) * 1 := by ring
      _ ≤ ((d₀ : ℝ) * (P.cSeq (P.Q - 1) : ℝ)) *
            (8 * (P.a : ℝ) * P.lSeq (P.Q - 1) * (P.t : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 hnn
      _ = 8 * (P.a : ℝ) * (P.cSeq (P.Q - 1) : ℝ) * P.lSeq (P.Q - 1) * (d₀ : ℝ) * (P.t : ℝ) := by
          ring
  exact hprod.trans P.D_gt.le

private lemma exists_step_eq_of_mem {n d₀ : ℕ} {S₀ : Set (Fin n → ℤ)}
    (P : ConstructionParams n d₀ S₀) (i : Fin n) {v : Fin n → ℤ}
    (hv : v ∈ P.sFin) (hvi : v i ≠ 0) :
    ∃ k : Fin P.Q, P.stepLevel k = i ∧ P.stepVec k = v := by
  obtain ⟨j, hj⟩ := P.vVec_surj i v hv hvi
  refine ⟨P.roundEquiv ⟨i, j⟩, P.stepLevel_roundEquiv i j, ?_⟩
  rw [P.stepVec_roundEquiv, hj]

/-- **Section 4.4 marker construction**: given a terminal inductive state
`RoundState P F (P.Q - 1) _ F.K le_rfl`, assembling the per-package lattice markers produces a
clopen strong marker set `M` with Euclidean spacing `d₀` and uniform bidirectional reachability
bound `Δ`. -/
theorem exists_strong_marker_set_of_roundState {n d₀ : ℕ} {S₀ : Set (Fin n → ℤ)}
    (P : ConstructionParams n d₀ S₀) (F : ClopenFramework n P.D P.delta)
    (st : RoundState P F (P.Q - 1) (by have := P.two_le_Q; omega) F.K le_rfl) :
    ∃ (Δ : ℕ) (M : Set (addFreePart Bool (Fin n → ℤ))),
      1 ≤ Δ ∧ IsClopen M ∧
      (∀ x ∈ M, ∀ y ∈ M, x ≠ y → SameOrbit x y → (d₀ : ℝ≥0∞) ≤ orbitEuclidDist x y) ∧
      (∀ v ∈ S₀, ∀ x : addFreePart Bool (Fin n → ℤ),
        (∃ a : ℕ, a ≤ Δ ∧ freeShift ((a : ℤ) • v) x ∈ M) ∧
        (∃ b : ℕ, b ≤ Δ ∧ freeShift (-((b : ℤ) • v)) x ∈ M)) := by
  let B : Finset (Fin n → ℤ) := supBallFinset n ((2 * P.t + 3) * (P.D + 1))
  let M : Set (addFreePart Bool (Fin n → ℤ)) :=
    {x | ∃ g ∈ B, ∃ pkg ∈ st.pkgs (freeShift g (F.cornerOf x)),
      (-(F.reg x).lower - g) ∈ pkgMarker P pkg}
  let Δ₀ : ℕ := (3 * P.t + 6) * (P.D + 1)
  let Δ : ℕ := 2 * Δ₀
  have hΔ : 1 ≤ Δ := by
    have : 1 ≤ P.D + 1 := Nat.le_add_left 1 P.D
    have : 1 ≤ 3 * P.t + 6 := by omega
    have hΔ₀ : 1 ≤ Δ₀ := Nat.mul_pos (by omega) (by omega)
    omega
  have hM_clopen : IsClopen M := by
    have hEq : M = ⋃ g ∈ (B : Set (Fin n → ℤ)),
        {x | ∃ pkg ∈ st.pkgs (freeShift g (F.cornerOf x)),
          (-(F.reg x).lower - g) ∈ pkgMarker P pkg} := by
      ext x; simp [M]
    rw [hEq]
    refine B.finite_toSet.isClopen_biUnion fun g _ ↦ ?_
    let f : addFreePart Bool (Fin n → ℤ) → (Fin n → ℤ) × Finset (PkgData n) :=
      fun x ↦ ((F.reg x).lower, st.pkgs (freeShift g (F.cornerOf x)))
    have hf_lc : IsLocallyConstant f :=
      (F.reg_locallyConstant.comp Combinatorics.Grid.GenIntRect.lower).prodMk
        (st.locConst.comp_continuous ((continuous_freeShift g).comp (continuous_cornerOf F)))
    exact isClopen_preimage_of_isLocallyConstant hf_lc
      {p : (Fin n → ℤ) × Finset (PkgData n) | ∃ pkg ∈ p.2, (-p.1 - g) ∈ pkgMarker P pkg}
  have hM_orbit_iff : ∀ x : addFreePart Bool (Fin n → ℤ),
      x ∈ M ↔ ∃ z ∈ F.cornerSet, ∃ u : Fin n → ℤ, freeShift u z = x ∧
        ∃ pkg ∈ st.pkgs z, u ∈ pkgMarker P pkg := by
    intro x
    constructor
    · rintro ⟨g, _, pkg, hpkg, hu⟩
      have hzc : freeShift g (F.cornerOf x) ∈ F.cornerSet := by
        by_contra hnot
        rw [st.empty_outside _ hnot] at hpkg
        exact Finset.notMem_empty pkg hpkg
      refine ⟨freeShift g (F.cornerOf x), hzc, -(F.reg x).lower - g, ?_, pkg, hpkg, hu⟩
      rw [F.cornerOf_def, ← freeShift_add, ← freeShift_add]
      have hsum : -(F.reg x).lower - g + g + (F.reg x).lower = 0 := by abel
      rw [hsum, freeShift_zero]
    · rintro ⟨z, hzc, u, rfl, pkg, hpkg, hu⟩
      let x₀ := freeShift u z
      let z₀ := F.cornerOf x₀
      let u₀ := -(F.reg x₀).lower
      have hz₀ : z₀ ∈ F.cornerSet := F.cornerOf_mem_cornerSet x₀
      obtain ⟨hu₀_shift, hu₀_mem⟩ := neg_reg_lower_mem_cornerOf F x₀
      let g := u₀ - u
      have hg_shift : freeShift g z₀ = z := by
        have h1 : freeShift u (freeShift g z₀) = freeShift u z := by
          rw [← freeShift_add, show u + g = u₀ by simp [g], hu₀_shift]
        exact freeShift_injective u h1
      have hg_mem : g ∈ B := by
        rw [mem_supBallFinset_iff, intVecSupNorm_def, Finset.sup_le_iff]
        intro i _
        have hcond := valid_pkg_cond st hzc hpkg
        have hu_euc : intToEuclid u ∈ pkg.euclidSet :=
          (pkgMarker_spec P pkg hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2).1 u hu
        obtain ⟨w, hwR, huw⟩ := st.prox_le_global hzc hpkg hu_euc
        have hw_bd := rectHull_coord_bounds_of_corner F hzc hwR i
        have hu₀_bd := F.mem_reg_toSet_bounds hz₀ hu₀_mem i
        have hu₀R : (0 : ℝ) ≤ (u₀ i : ℝ) ∧ (u₀ i : ℝ) ≤ (P.D : ℝ) + 1 := by
          exact_mod_cast hu₀_bd
        have huwi : |(u i : ℝ) - w i| ≤
            (P.t : ℝ) * ((P.D : ℝ) + 1) + (3 / 200 : ℝ) * (P.D : ℝ) := by
          simpa [intToEuclid_apply] using huw i
        have habs_u : |(u i : ℝ)| ≤
            (P.t : ℝ) * ((P.D : ℝ) + 1) + (3 / 200 : ℝ) * (P.D : ℝ) + ((P.D : ℝ) + 1) := by
          have htri := abs_add_le ((u i : ℝ) - w i) (w i)
          rw [sub_add_cancel] at htri
          have hwa : |w i| ≤ (P.D : ℝ) + 1 := abs_le.mpr ⟨by linarith, hw_bd.2⟩
          linarith
        have habs_g : |(g i : ℝ)| ≤ (((2 * P.t + 3) * (P.D + 1) : ℕ) : ℝ) := by
          have hgEq : (g i : ℝ) = (u₀ i : ℝ) - (u i : ℝ) := by simp [g]
          rw [hgEq]
          have htri := abs_sub (u₀ i : ℝ) (u i : ℝ)
          have hu₀a : |(u₀ i : ℝ)| ≤ (P.D : ℝ) + 1 := abs_le.mpr ⟨by linarith, hu₀R.2⟩
          have hDnn : (0 : ℝ) ≤ (P.D : ℝ) := Nat.cast_nonneg P.D
          have htnn : (0 : ℝ) ≤ (P.t : ℝ) := Nat.cast_nonneg P.t
          push_cast
          nlinarith
        have hcast : (((g i).natAbs : ℕ) : ℝ) = |(g i : ℝ)| := by
          rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
        exact Nat.cast_le.mp (hcast.le.trans habs_g)
      refine ⟨g, hg_mem, pkg, ?_, ?_⟩
      · simpa [x₀, z₀, hg_shift] using hpkg
      · simpa [x₀, u₀, g] using hu
  have hsep : ∀ x ∈ M, ∀ y ∈ M, x ≠ y → SameOrbit x y → (d₀ : ℝ≥0∞) ≤ orbitEuclidDist x y := by
    intro x hx y hy hne horb
    obtain ⟨z₁, hz₁, u₁, rfl, pkg₁, hpkg₁, hu₁⟩ := (hM_orbit_iff x).mp hx
    obtain ⟨z₂, hz₂, u₂, rfl, pkg₂, hpkg₂, hu₂⟩ := (hM_orbit_iff y).mp hy
    have hc₁ := valid_pkg_cond st hz₁ hpkg₁
    have hc₂ := valid_pkg_cond st hz₂ hpkg₂
    have hsp₁ := pkgMarker_spec P pkg₁ hc₁.1 hc₁.2.1 hc₁.2.2.1 hc₁.2.2.2
    have hsp₂ := pkgMarker_spec P pkg₂ hc₂.1 hc₂.2.1 hc₂.2.2.1 hc₂.2.2.2
    by_cases hsame : z₁ = z₂ ∧ pkg₁ = pkg₂
    · rcases hsame with ⟨rfl, rfl⟩
      have hu_ne : u₁ ≠ u₂ := fun h ↦ hne (by rw [h])
      rw [orbitEuclidDist_freeShift_freeShift, ← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (hsp₁.2.1 u₁ hu₁ u₂ hu₂ hu_ne)
    · have hdiff : z₁ ≠ z₂ ∨ pkg₁ ≠ pkg₂ := not_and_or.mp hsame
      obtain ⟨g₀, hg₀⟩ := horb
      let g : Fin n → ℤ := g₀ + u₁ - u₂
      have hg : freeShift g z₁ = z₂ := by
        have h1 : freeShift u₂ (freeShift g z₁) = freeShift u₂ z₂ := by
          rw [← freeShift_add, show u₂ + g = g₀ + u₁ by simp [g], freeShift_add, hg₀]
        exact freeShift_injective u₂ h1
      have hy_eq : freeShift u₂ z₂ = freeShift (u₂ + g) z₁ := by
        rw [← hg, freeShift_add]
      rw [hy_eq, orbitEuclidDist_freeShift_freeShift, euclidDist_def, intToEuclid_add]
      have hpkg_sep := st.sep z₁ hz₁ z₂ hz₂ g hg pkg₁ hpkg₁ pkg₂ hpkg₂ hdiff
      have hdist_ge : ENNReal.ofReal ((P.D : ℝ) / (P.cSeq (P.Q - 1) : ℝ)) ≤
          ENNReal.ofReal (dist (intToEuclid u₁) (intToEuclid u₂ + intToEuclid g)) :=
        hpkg_sep.trans (setEuclidDist_le_ofReal_dist_of_mem (hsp₁.1 u₁ hu₁)
          (Set.mem_image_of_mem _ (hsp₂.1 u₂ hu₂)))
      rw [← ENNReal.ofReal_natCast]
      exact (ENNReal.ofReal_le_ofReal (d0_le_D_div_cSeq P)).trans hdist_ge
  have hsigned : ∀ v ∈ S₀, ∀ y : addFreePart Bool (Fin n → ℤ),
      ∃ c : ℤ, |c| ≤ (Δ₀ : ℤ) ∧ freeShift (c • v) y ∈ M := by
    intro v hv y
    have hv_fin : v ∈ P.sFin := by
      rw [← Finset.mem_coe, P.coe_S_fin, mem_symGenSet_iff]
      exact Or.inl hv
    have hv_ne : v ≠ 0 := fun h0 ↦ P.hS₀_zero (h0 ▸ hv)
    let z := F.cornerOf y
    let u₀ := -(F.reg y).lower
    have hz : z ∈ F.cornerSet := F.cornerOf_mem_cornerSet y
    obtain ⟨hu₀_shift, hu₀_mem⟩ := neg_reg_lower_mem_cornerOf F y
    have hu₀_hull : intToEuclid u₀ ∈ rectHull (F.reg z) := by
      rw [mem_rectHull_iff]
      intro i
      have hi := hu₀_mem i
      simp only [intToEuclid_apply]
      exact ⟨Int.cast_le.mpr hi.1, Int.cast_le.mpr hi.2⟩
    obtain ⟨i, hvi, hcross⟩ := exists_face_cross_of_mem_rectHull P.hn (F.reg z) hu₀_hull hv_ne
    obtain ⟨k, hk_lev, hk_vec⟩ := exists_step_eq_of_mem P i hv_fin hvi
    have hcov_cond : k.1 < P.Q - 1 ∨
        (k.1 = P.Q - 1 ∧ ∃ s' : Fin F.K, s'.1 < F.K ∧ z ∈ F.X s') := by
      by_cases hlt : k.1 < P.Q - 1
      · exact Or.inl hlt
      · right
        have hkeq : k.1 = P.Q - 1 := by have := k.isLt; omega
        have hz_union : z ∈ ⋃ s' : Fin F.K, F.X s' := by
          rw [F.iUnion_X_eq]; exact F.mem_cornerSet_iff.mp hz
        obtain ⟨s', hs'⟩ := Set.mem_iUnion.mp hz_union
        exact ⟨hkeq, s', s'.isLt, hs'⟩
    have hcross_k :
        Crosses (rectUpperFaceHull (F.reg z) (P.stepLevel k))
            (intToEuclid (P.stepVec k)) (intToEuclid u₀) ∨
          Crosses (rectLowerFaceHull (F.reg z) (P.stepLevel k))
            (intToEuclid (P.stepVec k)) (intToEuclid u₀) := by
      rwa [hk_lev, hk_vec]
    obtain ⟨g, hg_near, pkg, hpkg, hpkg_idx, hcross_pkg⟩ :=
      st.cover k z hz hcov_cond (intToEuclid u₀) hcross_k
    have hzc : freeShift g z ∈ F.cornerSet := (F.mem_nearbyFinset_iff.mp hg_near).2.1
    have hvalid := st.valid (freeShift g z) hzc pkg hpkg
    obtain ⟨k', hk'_idx, hk'_lev, hk'_vec⟩ := hvalid.2.2.2.1
    have hk'eq : k' = k := Fin.ext (by omega)
    have hpkg_vec : pkg.vec = v := by rw [hk'_vec, hk'eq, hk_vec]
    have hcross_sub : Crosses pkg.base (intToEuclid pkg.vec) (intToEuclid (u₀ - g)) := by
      rw [hpkg_vec]
      exact crosses_translate_sub (by rwa [hk_vec] at hcross_pkg)
    have hcond := valid_pkg_cond st hzc hpkg
    have hsp := pkgMarker_spec P pkg hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2
    obtain ⟨c, hc_mem⟩ := hsp.2.2 (u₀ - g) hcross_sub
    rw [hpkg_vec] at hc_mem
    let u₁ : Fin n → ℤ := u₀ - g + c • v
    have hshift_eq : freeShift u₁ (freeShift g z) = freeShift (c • v) y := by
      rw [← freeShift_add, show u₁ + g = c • v + u₀ by simp [u₁]; abel, freeShift_add, hu₀_shift]
    have hmem_M : freeShift (c • v) y ∈ M :=
      (hM_orbit_iff _).mpr ⟨freeShift g z, hzc, u₁, hshift_eq, pkg, hpkg, hc_mem⟩
    have hc_bd : |c| ≤ (Δ₀ : ℤ) := by
      have hu₁_euc : intToEuclid u₁ ∈ pkg.euclidSet := hsp.1 u₁ hc_mem
      obtain ⟨w, hwR, huw⟩ := st.prox_le_global hzc hpkg hu₁_euc
      have hw_bd := rectHull_coord_bounds_of_corner F hzc hwR i
      have hu₀_bd := F.mem_reg_toSet_bounds hz hu₀_mem i
      have hu₀R : (0 : ℝ) ≤ (u₀ i : ℝ) ∧ (u₀ i : ℝ) ≤ (P.D : ℝ) + 1 := by
        exact_mod_cast hu₀_bd
      have hg_sup : intVecSupNorm g ≤ (2 * P.t + 3) * (P.D + 1) :=
        (F.mem_nearbyFinset_iff.mp hg_near).1
      have hg_abs : |(g i : ℝ)| ≤ (((2 * P.t + 3) * (P.D + 1) : ℕ) : ℝ) := by
        have h1 : (g i).natAbs ≤ (2 * P.t + 3) * (P.D + 1) :=
          (natAbs_le_intVecSupNorm g i).trans hg_sup
        have hcast : (((g i).natAbs : ℕ) : ℝ) = |(g i : ℝ)| := by
          rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
        exact hcast ▸ Nat.cast_le.mpr h1
      have hvi_ge : (1 : ℝ) ≤ |(v i : ℝ)| := by
        have h1 : (1 : ℤ) ≤ |v i| := Int.one_le_abs hvi
        exact_mod_cast h1
      have hcv_eq : (c : ℝ) * (v i : ℝ) = ((u₁ i : ℝ) - w i) + w i + (g i : ℝ) - (u₀ i : ℝ) := by
        have h1 : u₁ i = u₀ i - g i + c * v i := by simp [u₁]
        have h1R : (u₁ i : ℝ) = (u₀ i : ℝ) - (g i : ℝ) + (c : ℝ) * (v i : ℝ) := by
          exact_mod_cast h1
        linarith
      have hcv_abs : |(c : ℝ)| ≤ |(c : ℝ) * (v i : ℝ)| := by
        rw [abs_mul]
        exact le_mul_of_one_le_right (abs_nonneg _) hvi_ge
      have htri : |((u₁ i : ℝ) - w i) + w i + (g i : ℝ) - (u₀ i : ℝ)| ≤
          |(u₁ i : ℝ) - w i| + |w i| + |(g i : ℝ)| + |(u₀ i : ℝ)| := by
        have h1 := abs_sub (((u₁ i : ℝ) - w i) + w i + (g i : ℝ)) (u₀ i : ℝ)
        have h2 := abs_add_le (((u₁ i : ℝ) - w i) + w i) (g i : ℝ)
        have h3 := abs_add_le ((u₁ i : ℝ) - w i) (w i)
        linarith
      have huwi : |(u₁ i : ℝ) - w i| ≤
          (P.t : ℝ) * ((P.D : ℝ) + 1) + (3 / 200 : ℝ) * (P.D : ℝ) := by
        simpa [intToEuclid_apply] using huw i
      have hwa : |w i| ≤ (P.D : ℝ) + 1 := abs_le.mpr ⟨by linarith, hw_bd.2⟩
      have hu₀a : |(u₀ i : ℝ)| ≤ (P.D : ℝ) + 1 := abs_le.mpr ⟨by linarith, hu₀R.2⟩
      have hcR : |(c : ℝ)| ≤ (Δ₀ : ℝ) := by
        have hDnn : (0 : ℝ) ≤ (P.D : ℝ) := Nat.cast_nonneg P.D
        dsimp only [Δ₀]
        push_cast at hg_abs ⊢
        linarith [hcv_abs, hcv_eq ▸ htri, huwi, hwa, hg_abs, hu₀a]
      exact_mod_cast hcR
    exact ⟨c, hc_bd, hmem_M⟩
  refine ⟨Δ, M, hΔ, hM_clopen, hsep, fun v hv x ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨c, hc_bd, hc_mem⟩ := hsigned v hv (freeShift ((Δ₀ : ℤ) • v) x)
    have hlo : 0 ≤ (Δ₀ : ℤ) + c := by linarith [(abs_le.mp hc_bd).1]
    have hhi : (Δ₀ : ℤ) + c ≤ (Δ : ℤ) := by
      have : (Δ : ℤ) = 2 * (Δ₀ : ℤ) := by simp [Δ]
      linarith [(abs_le.mp hc_bd).2]
    let a : ℕ := ((Δ₀ : ℤ) + c).toNat
    have ha_eq : (a : ℤ) = (Δ₀ : ℤ) + c := Int.toNat_of_nonneg hlo
    have ha_le : a ≤ Δ := by omega
    refine ⟨a, ha_le, ?_⟩
    rw [← freeShift_add, ← add_smul, add_comm c (Δ₀ : ℤ), ← ha_eq] at hc_mem
    exact hc_mem
  · obtain ⟨c, hc_bd, hc_mem⟩ := hsigned v hv (freeShift (-((Δ₀ : ℤ) • v)) x)
    have hlo : 0 ≤ (Δ₀ : ℤ) - c := by linarith [(abs_le.mp hc_bd).2]
    have hhi : (Δ₀ : ℤ) - c ≤ (Δ : ℤ) := by
      have : (Δ : ℤ) = 2 * (Δ₀ : ℤ) := by simp [Δ]
      linarith [(abs_le.mp hc_bd).1]
    let b : ℕ := ((Δ₀ : ℤ) - c).toNat
    have hb_eq : (b : ℤ) = (Δ₀ : ℤ) - c := Int.toNat_of_nonneg hlo
    have hb_le : b ≤ Δ := by omega
    refine ⟨b, hb_le, ?_⟩
    rw [← freeShift_add, ← neg_smul, ← add_smul,
      show c + -(Δ₀ : ℤ) = -(b : ℤ) by omega, neg_smul] at hc_mem
    exact hc_mem

end MarkerAssembly

/-! ### 2. Zero-Generator Counterexamples to Literal Theorem 1.2 and Its Remark -/

section ZeroGeneratorCounterexample

/-- **Counterexample to literal Theorem 1.2 (`SMLAG.tex:154–161`)**: when `0 ∈ S`, `1 ≤ n`,
and `2 ≤ d₀`, every point of `addFreePart Bool (Fin n → ℤ)` would be forced into `M` by
reachability along `v = 0`, contradicting Euclidean spacing `d₀ ≥ 2` between adjacent orbit
points. -/
theorem not_thm_main_of_zero_mem {n d₀ : ℕ} (hn : 1 ≤ n) (hd₀ : 2 ≤ d₀)
    {S : Set (Fin n → ℤ)} (h0 : (0 : Fin n → ℤ) ∈ S) :
    ¬ ∃ (Δ : ℕ) (M : Set (addFreePart Bool (Fin n → ℤ))),
      1 ≤ Δ ∧ IsClopen M ∧
      (∀ x ∈ M, ∀ y ∈ M, x ≠ y → SameOrbit x y → (d₀ : ℝ≥0∞) ≤ orbitEuclidDist x y) ∧
      (∀ v ∈ S, ∀ x : addFreePart Bool (Fin n → ℤ),
        (∃ a : ℕ, a ≤ Δ ∧ freeShift ((a : ℤ) • v) x ∈ M) ∧
        (∃ b : ℕ, b ≤ Δ ∧ freeShift (-((b : ℤ) • v)) x ∈ M)) := by
  rintro ⟨Δ, M, _, _, hsep, hreach⟩
  have := nontrivial_addFreePart_bool_intVec n
  obtain ⟨x⟩ := (inferInstance : Nonempty (addFreePart Bool (Fin n → ℤ)))
  let e₀ : Fin n → ℤ := Combinatorics.Grid.stdBasisVec n ⟨0, hn⟩
  let y : addFreePart Bool (Fin n → ℤ) := freeShift e₀ x
  have hxM : x ∈ M := by
    obtain ⟨a, _, haM⟩ := (hreach 0 h0 x).1
    simpa [smul_zero, freeShift_zero] using haM
  have hyM : y ∈ M := by
    obtain ⟨a, _, haM⟩ := (hreach 0 h0 y).1
    simpa [smul_zero, freeShift_zero] using haM
  have hne : x ≠ y := by
    intro hxy
    have hshift : freeShift (0 : Fin n → ℤ) x = freeShift e₀ x := by
      simpa [freeShift_zero, y] using hxy
    have h0e : (0 : Fin n → ℤ) = e₀ := freeShift_eq_iff_eq.mp hshift
    have hcoord := congrFun h0e ⟨0, hn⟩
    simp [e₀, Combinatorics.Grid.stdBasisVec_self] at hcoord
  have hdist := hsep x hxM y hyM hne ⟨e₀, rfl⟩
  have h1 : orbitEuclidDist x y = 1 := by
    simp [y, e₀, orbitEuclidDist_freeShift_eq, euclidNorm_stdBasisVec]
  rw [h1] at hdist
  have hd_le : d₀ ≤ 1 := by exact_mod_cast hdist
  omega

/-- **Counterexample to the literal Remark after Theorem 1.2 (`SMLAG.tex:163–174`)**: when
`0 ∈ S`, `1 ≤ n`, and `2 ≤ d₀`, every point of `addFreePart Bool (Fin n → ℤ)` would be forced into
`M` by reachability along `v = 0`, contradicting supremum-norm spacing `d₀ ≥ 2` between adjacent
orbit points. -/
theorem not_rem_infinity_of_zero_mem {n d₀ : ℕ} (hn : 1 ≤ n) (hd₀ : 2 ≤ d₀)
    {S : Set (Fin n → ℤ)} (h0 : (0 : Fin n → ℤ) ∈ S) :
    ¬ ∃ (Δ : ℕ) (M : Set (addFreePart Bool (Fin n → ℤ))),
      1 ≤ Δ ∧ IsClopen M ∧
      (∀ x ∈ M, ∀ y ∈ M, x ≠ y → SameOrbit x y → (d₀ : ℕ∞) ≤ Descriptive.orbitDist x y) ∧
      (∀ v ∈ S, ∀ x : addFreePart Bool (Fin n → ℤ),
        (∃ a : ℕ, a ≤ Δ ∧ freeShift ((a : ℤ) • v) x ∈ M) ∧
        (∃ b : ℕ, b ≤ Δ ∧ freeShift (-((b : ℤ) • v)) x ∈ M)) := by
  rintro ⟨Δ, M, hΔ, hM, hsep, hreach⟩
  refine not_thm_main_of_zero_mem hn hd₀ h0 ⟨Δ, M, hΔ, hM, ?_, hreach⟩
  intro x hx y hy hne horb
  rcases horb with ⟨g, rfl⟩
  have hdist := hsep x hx (freeShift g x) hy hne ⟨g, rfl⟩
  rw [Descriptive.orbitDist_freeShift_eq] at hdist
  have hd_le : d₀ ≤ intVecSupNorm g := Nat.cast_le.mp hdist
  rw [orbitEuclidDist_freeShift_eq, ← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal
    ((Nat.cast_le.mpr hd_le).trans (intVecSupNorm_le_euclidNorm g))

end ZeroGeneratorCounterexample

/-! ### 3. Supremum-Norm Metric Reduction (`rem:infinity`) -/

section SupNormReduction

/-- **Remark `rem:infinity` (`SMLAG.tex:163–174`)**: Euclidean strong marker sets for all
parameters `d ≥ 1` immediately yield supremum-norm strong marker sets with spacing `d₀` by
applying the Euclidean result to `⌈√n · d₀⌉`. -/
theorem exists_strong_marker_set_supNorm_of_euclid {n d₀ : ℕ} (hn : 1 ≤ n) (hd₀ : 1 ≤ d₀)
    {S : Set (Fin n → ℤ)}
    (heuclid : ∀ d : ℕ, 1 ≤ d →
      ∃ (Δ : ℕ) (M : Set (addFreePart Bool (Fin n → ℤ))),
        1 ≤ Δ ∧ IsClopen M ∧
        (∀ x ∈ M, ∀ y ∈ M, x ≠ y → SameOrbit x y → (d : ℝ≥0∞) ≤ orbitEuclidDist x y) ∧
        (∀ v ∈ S, ∀ x : addFreePart Bool (Fin n → ℤ),
          (∃ a : ℕ, a ≤ Δ ∧ freeShift ((a : ℤ) • v) x ∈ M) ∧
          (∃ b : ℕ, b ≤ Δ ∧ freeShift (-((b : ℤ) • v)) x ∈ M))) :
    ∃ (Δ : ℕ) (M : Set (addFreePart Bool (Fin n → ℤ))),
      1 ≤ Δ ∧ IsClopen M ∧
      (∀ x ∈ M, ∀ y ∈ M, x ≠ y → SameOrbit x y → (d₀ : ℕ∞) ≤ Descriptive.orbitDist x y) ∧
      (∀ v ∈ S, ∀ x : addFreePart Bool (Fin n → ℤ),
        (∃ a : ℕ, a ≤ Δ ∧ freeShift ((a : ℤ) • v) x ∈ M) ∧
        (∃ b : ℕ, b ≤ Δ ∧ freeShift (-((b : ℤ) • v)) x ∈ M)) := by
  let d : ℕ := Nat.ceil (Real.sqrt n * (d₀ : ℝ))
  have hsqrt_pos : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt n := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (Nat.one_le_cast.mpr hn)
  have hd_ge : 1 ≤ d := by
    have h1 : (1 : ℝ) ≤ Real.sqrt n * (d₀ : ℝ) := by
      have hd₀R : (1 : ℝ) ≤ (d₀ : ℝ) := Nat.one_le_cast.mpr hd₀
      nlinarith
    exact Nat.one_le_cast.mp (h1.trans (Nat.le_ceil _))
  obtain ⟨Δ, M, hΔ, hM, hsep, hreach⟩ := heuclid d hd_ge
  refine ⟨Δ, M, hΔ, hM, ?_, hreach⟩
  intro x hx y hy hne horb
  rcases horb with ⟨g, rfl⟩
  have hdist := hsep x hx (freeShift g x) hy hne ⟨g, rfl⟩
  rw [orbitEuclidDist_freeShift_eq, ← ENNReal.ofReal_natCast,
    ENNReal.ofReal_le_ofReal_iff (euclidNorm_nonneg g)] at hdist
  have hchain : Real.sqrt n * (d₀ : ℝ) ≤ Real.sqrt n * (intVecSupNorm g : ℝ) :=
    (Nat.le_ceil _).trans (hdist.trans (euclidNorm_le_sqrt_mul_intVecSupNorm g))
  have hd₀_le : d₀ ≤ intVecSupNorm g :=
    Nat.cast_le.mp (le_of_mul_le_mul_left hchain hsqrt_pos)
  rw [Descriptive.orbitDist_freeShift_eq]
  exact Nat.cast_le.mpr hd₀_le

end SupNormReduction

end Papers.arxiv_2606_15627
