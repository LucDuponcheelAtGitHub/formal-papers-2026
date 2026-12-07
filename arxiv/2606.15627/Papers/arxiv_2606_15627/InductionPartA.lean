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
# Inductive Package Construction: Higher-Level Part A

Formalization of the Part-A intermediate state and simultaneous polyhedral expansion step of
Section 4.3 in Su Gao and Tianhao Wang, *Strong Marker Sets for Arbitrary Generating Sets*
(`arXiv:2606.15627`) in Lean 4 with standard Lean axioms:

- **Part-A intermediate state**: `PartAState`, recording the completed round-`≤ r` packages
  `prevState.pkgs` alongside the newly constructed Part-A packages `partAPkgs` at round
  `r + 1 < P.Q` when `P.stepLevel ⟨r + 1, hr⟩ ≠ ⟨0, P.hn⟩`.
- **Simultaneous Part-A transition**: `applyPartA`, constructing `PartAState` from a completed
  round-`r` state `RoundState P F r _ F.K le_rfl`.

## Main declarations

- `Papers.arxiv_2606_15627.PartAState`
- `Papers.arxiv_2606_15627.applyPartA`

## Source correspondence

- `SMLAG.tex` (Section 4.3, lines 1216–1258, 1330–1340):
  `PartAState`, `applyPartA`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_15627

open Set Metric Filter Topology Descriptive
open scoped RealInnerProductSpace ENNReal BigOperators

/-! ### Higher-Level Part-A Intermediate State and Simultaneous Step -/

section PartAStep

/-- Intermediate state after Part A of round `r + 1` (`P.stepLevel ⟨r + 1, hr⟩ ≠ ⟨0, P.hn⟩`,
`2 ≤ n`), containing the completed round-`≤ r` packages `prevState.pkgs` together with the newly
generated Part-A packages `partAPkgs` (`SMLAG.tex`, Section 4.3, Part A). -/
structure PartAState {n d₀ : ℕ} {S₀ : Set (Fin n → ℤ)}
    (P : ConstructionParams n d₀ S₀) (F : ClopenFramework n P.D P.delta)
    (r : ℕ) (hr : r + 1 < P.Q) (hlev : P.stepLevel ⟨r + 1, hr⟩ ≠ ⟨0, P.hn⟩) where
  /-- Completed round-`r` inductive state preceding Part A of round `r + 1`. -/
  prevState : RoundState P F r (Nat.lt_of_succ_lt hr) F.K le_rfl
  /-- Locally constant map assigning each canonical corner its newly generated Part-A packages. -/
  partAPkgs : addFreePart Bool (Fin n → ℤ) → Finset (PkgData n)
  partA_locConst : IsLocallyConstant partAPkgs
  partA_empty_outside : ∀ z, z ∉ F.cornerSet → partAPkgs z = ∅
  partA_disjoint_prev : ∀ z, Disjoint (prevState.pkgs z) (partAPkgs z)
  partA_card_le : ∀ z ∈ F.cornerSet, (partAPkgs z).card ≤ P.bPrimeSeq (r + 1) - P.bSeq r
  partA_valid : ∀ z ∈ F.cornerSet, ∀ pkg ∈ partAPkgs z,
    pkg.roundIdx = r + 1 ∧
    pkg.level = P.stepLevel ⟨r + 1, hr⟩ ∧
    pkg.vec = P.stepVec ⟨r + 1, hr⟩ ∧
    pkg.H = P.H ∧
    IsPolyhedronDim (n - 1) pkg.base ∧
    (∀ x ∈ pkg.base, x pkg.level = pkg.baseCoord) ∧
    (∃ (m_B : ℕ) (specs_B : Fin m_B → HalfSpaceSpec n),
      pkg.base = polyhedronOfSpecs specs_B ∧
      ∀ j : Fin m_B, ∃ u ∈ P.wFin (2 * r + 3), (specs_B j).normal = intToEuclid u) ∧
    IsNDimLeMHedron P.a pkg.euclidSet ∧
    ∃ specs : Fin P.a → HalfSpaceSpec n,
      pkg.euclidSet = polyhedronOfSpecs specs ∧
      ∀ j : Fin P.a, ∃ u ∈ P.wFin (2 * (r + 2)), (specs j).normal = intToEuclid u
  partA_diam_le : ∀ z ∈ F.cornerSet, ∀ pkg ∈ partAPkgs z, ∀ i' : Fin n,
    Metric.diam ((fun y : EuclideanSpace ℝ (Fin n) ↦ y i') '' pkg.euclidSet) ≤
      P.lSeq (r + 1) * ((P.D : ℝ) + 1)
  partA_prox : ∀ z ∈ F.cornerSet, ∀ pkg ∈ partAPkgs z, ∀ x ∈ pkg.euclidSet,
    ∃ y ∈ rectHull (F.reg z), ∀ i' : Fin n,
      |x i' - y i'| ≤ (P.t : ℝ) * ((P.D : ℝ) + 1) + driftBound n P.D (r + 1)
  partA_sep : let _ := Classical.decEq (PkgData n)
    ∀ z₁ ∈ F.cornerSet, ∀ z₂ ∈ F.cornerSet, ∀ g : Fin n → ℤ,
    freeShift g z₁ = z₂ →
    ∀ pkg₁ ∈ prevState.pkgs z₁ ∪ partAPkgs z₁,
    ∀ pkg₂ ∈ prevState.pkgs z₂ ∪ partAPkgs z₂,
    (z₁ ≠ z₂ ∨ pkg₁ ≠ pkg₂) →
    ENNReal.ofReal ((P.D : ℝ) / (P.cSeq (r + 1) : ℝ)) ≤
      setEuclidDist pkg₁.euclidSet ((fun y ↦ y + intToEuclid g) '' pkg₂.euclidSet)
  partA_cover : ∀ z ∈ F.cornerSet, ∀ prev ∈ prevState.pkgs z,
    ∃ specs : Fin P.a → HalfSpaceSpec n,
      prev.euclidSet = polyhedronOfSpecs specs ∧
      (∀ j : Fin P.a, ∃ u ∈ P.wFin (2 * (r + 1)), (specs j).normal = intToEuclid u) ∧
      ∀ x : EuclideanSpace ℝ (Fin n),
        Crosses (polyExtension ((P.D : ℝ) / (P.cPrimeSeq (r + 1) : ℝ)) specs)
          (intToEuclid (P.stepVec ⟨r + 1, hr⟩)) x →
        ∃ pkg ∈ partAPkgs z, Crosses pkg.base (intToEuclid (P.stepVec ⟨r + 1, hr⟩)) x

private lemma exists_mem_of_setEuclidDist_singleton_le {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hne : S.Nonempty) (hcpt : IsCompact S)
    {x : EuclideanSpace ℝ (Fin n)} {d : ℝ} (hd : 0 ≤ d)
    (hdist : setEuclidDist {x} S ≤ ENNReal.ofReal d) :
    ∃ y ∈ S, dist x y ≤ d := by
  obtain ⟨y₀, hy₀S, hy₀_min⟩ :=
    hcpt.exists_isMinOn hne (continuous_const.dist continuous_id).continuousOn
  refine ⟨y₀, hy₀S, ?_⟩
  have hle_all : ENNReal.ofReal (dist x y₀) ≤ setEuclidDist {x} S := by
    rw [ofReal_le_setEuclidDist_iff]; rintro _ rfl y hy; exact hy₀_min hy
  exact (ENNReal.ofReal_le_ofReal_iff hd).mp (hle_all.trans hdist)

private def ValidPrevPkg {n d₀ : ℕ} {S₀ : Set (Fin n → ℤ)}
    (P : ConstructionParams n d₀ S₀) (r : ℕ) (prev : PkgData n) : Prop :=
  prev.roundIdx ≤ r ∧
  prev.H = P.H ∧
  IsNDimLeMHedron P.a prev.euclidSet ∧
  (∃ specs : Fin P.a → HalfSpaceSpec n,
    prev.euclidSet = polyhedronOfSpecs specs ∧
    ∀ j : Fin P.a, ∃ u ∈ P.wFin (2 * (prev.roundIdx + 1)),
      (specs j).normal = intToEuclid u) ∧
  ∀ i' : Fin n,
    Metric.diam ((fun y : EuclideanSpace ℝ (Fin n) ↦ y i') '' prev.euclidSet) ≤
      P.lSeq prev.roundIdx * ((P.D : ℝ) + 1) +
        if prev.roundIdx = 0 then (P.H : ℝ) * (P.t : ℝ) else 0

private def ValidPartABranch {n d₀ : ℕ} {S₀ : Set (Fin n → ℤ)}
    (P : ConstructionParams n d₀ S₀) (r : ℕ) (hr : r + 1 < P.Q)
    (prev : PkgData n) (branch : Finset (PkgData n)) : Prop :=
  let k₁ : Fin P.Q := ⟨r + 1, hr⟩
  let v₁ : Fin n → ℤ := P.stepVec k₁
  let i₁ : Fin n := P.stepLevel k₁
  let d_main : ℝ := (P.lam : ℝ) * (P.D : ℝ) / (P.cPrimeSeq (r + 1) : ℝ)
  branch.card ≤ P.a * Nat.ceil
    (8 * (P.a : ℝ) * (P.cPrimeSeq (r + 1) : ℝ) * P.lPrimeSeq (r + 1) *
      Real.sqrt n * (P.t : ℝ) / (P.lam : ℝ) + 2) ∧
  (∀ pkg ∈ branch,
    pkg.roundIdx = r + 1 ∧ pkg.level = i₁ ∧ pkg.vec = v₁ ∧ pkg.H = P.H ∧
    IsPolyhedronDim (n - 1) pkg.base ∧
    (∀ x ∈ pkg.base, x pkg.level = pkg.baseCoord) ∧
    (∃ (m_B : ℕ) (specs_B : Fin m_B → HalfSpaceSpec n),
      pkg.base = polyhedronOfSpecs specs_B ∧
      ∀ j : Fin m_B, ∃ u ∈ P.wFin (2 * r + 3), (specs_B j).normal = intToEuclid u) ∧
    IsNDimLeMHedron P.a pkg.euclidSet ∧
    (∃ specs : Fin P.a → HalfSpaceSpec n,
      pkg.euclidSet = polyhedronOfSpecs specs ∧
      ∀ j : Fin P.a, ∃ u ∈ P.wFin (2 * (r + 2)), (specs j).normal = intToEuclid u) ∧
    (∀ i' : Fin n,
      Metric.diam ((fun y : EuclideanSpace ℝ (Fin n) ↦ y i') '' pkg.euclidSet) ≤
        P.lSeq (r + 1) * ((P.D : ℝ) + 1)) ∧
    (∀ x ∈ pkg.euclidSet,
      ∃ y₀ ∈ prev.euclidSet, dist x y₀ ≤ (4 / 3 : ℝ) * d_main)) ∧
  (∀ pkg₁ ∈ branch, ∀ pkg₂ ∈ branch, pkg₁ ≠ pkg₂ →
    ENNReal.ofReal ((P.D : ℝ) / (P.cSeq (r + 1) : ℝ)) ≤
      setEuclidDist pkg₁.euclidSet pkg₂.euclidSet) ∧
  (∃ specs : Fin P.a → HalfSpaceSpec n,
    prev.euclidSet = polyhedronOfSpecs specs ∧
    (∀ j : Fin P.a, ∃ u ∈ P.wFin (2 * (r + 1)), (specs j).normal = intToEuclid u) ∧
    (∀ pkg ∈ branch,
      ENNReal.ofReal ((P.D : ℝ) / (P.cSeq (r + 1) : ℝ)) ≤
        setEuclidDist pkg.euclidSet prev.euclidSet) ∧
    ∀ x : EuclideanSpace ℝ (Fin n),
      Crosses (polyExtension ((P.D : ℝ) / (P.cPrimeSeq (r + 1) : ℝ)) specs)
        (intToEuclid v₁) x →
      ∃ pkg ∈ branch, Crosses pkg.base (intToEuclid v₁) x)

private lemma ceil_bound_partA {n d₀ : ℕ} {S₀ : Set (Fin n → ℤ)}
    (P : ConstructionParams n d₀ S₀) {r : ℕ} (hr : r + 1 < P.Q)
    (prev_round : ℕ) {diam_ext : ℝ}
    (hdiam_le : diam_ext ≤ P.lPrimeSeq (r + 1) * ((P.D : ℝ) + 1) +
      if prev_round = 0 then (P.H : ℝ) * (P.t : ℝ) else 0)
    (v₁ : Fin n → ℤ) (hv₁ : v₁ ∈ P.sFin) :
    Nat.ceil (8 * (P.a : ℝ) * diam_ext * euclidNorm v₁ /
        ((P.lam : ℝ) * (P.D : ℝ) / (P.cPrimeSeq (r + 1) : ℝ)) + 1) ≤
      Nat.ceil (8 * (P.a : ℝ) * (P.cPrimeSeq (r + 1) : ℝ) * P.lPrimeSeq (r + 1) *
        Real.sqrt n * (P.t : ℝ) / (P.lam : ℝ) + 2) := by
  have ha_ge : (1 : ℝ) ≤ (P.a : ℝ) := Nat.one_le_cast.mpr P.one_le_a
  have hlam_pos : (0 : ℝ) < (P.lam : ℝ) := Nat.cast_pos.mpr P.one_le_lam
  have hD_pos : (0 : ℝ) < (P.D : ℝ) := Nat.cast_pos.mpr P.one_le_D
  have hc'_pos : (0 : ℝ) < (P.cPrimeSeq (r + 1) : ℝ) :=
    Nat.cast_pos.mpr (P.one_le_cPrimeSeq_succ r)
  have ht_ge : (1 : ℝ) ≤ (P.t : ℝ) := Nat.one_le_cast.mpr P.one_le_t
  have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt n := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (Nat.one_le_cast.mpr P.hn)
  have hlp_ge : (1 : ℝ) ≤ P.lPrimeSeq (r + 1) := by
    have := P.one_le_lSeq r; rw [P.lPrimeSeq_succ r]
    have : 0 ≤ 2 * (P.lam : ℝ) / (P.cPrimeSeq (r + 1) : ℝ) := by positivity
    linarith
  have hv_le : euclidNorm v₁ ≤ Real.sqrt n * (P.t : ℝ) :=
    (euclidNorm_le_sqrt_mul_intVecSupNorm v₁).trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (P.supNorm_le_t v₁ hv₁)) (Real.sqrt_nonneg _))
  let X : ℝ := 8 * (P.a : ℝ) * (P.cPrimeSeq (r + 1) : ℝ) * P.lPrimeSeq (r + 1) *
    Real.sqrt n * (P.t : ℝ) / (P.lam : ℝ)
  have hnum_bound : ∀ B : ℝ, 0 ≤ B → diam_ext ≤ B →
      8 * (P.a : ℝ) * diam_ext * euclidNorm v₁ /
          ((P.lam : ℝ) * (P.D : ℝ) / (P.cPrimeSeq (r + 1) : ℝ)) ≤
        8 * (P.a : ℝ) * (P.cPrimeSeq (r + 1) : ℝ) * B *
          Real.sqrt n * (P.t : ℝ) / ((P.lam : ℝ) * (P.D : ℝ)) := by
    intro B hB hdiamB
    have hnum : 8 * (P.a : ℝ) * diam_ext * euclidNorm v₁ ≤
        8 * (P.a : ℝ) * B * (Real.sqrt n * (P.t : ℝ)) := by
      have hv_nn : 0 ≤ euclidNorm v₁ := euclidNorm_nonneg v₁
      rcases le_total 0 diam_ext with hnn | hneg
      · gcongr
      · have h1 : 8 * (P.a : ℝ) * diam_ext * euclidNorm v₁ ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by nlinarith) hv_nn
        have h2 : 0 ≤ 8 * (P.a : ℝ) * B * (Real.sqrt n * (P.t : ℝ)) := by positivity
        linarith
    have hdiv := div_le_div_of_nonneg_right hnum
      (div_pos (mul_pos hlam_pos hD_pos) hc'_pos).le
    have heq : 8 * (P.a : ℝ) * B * (Real.sqrt n * (P.t : ℝ)) /
        ((P.lam : ℝ) * (P.D : ℝ) / (P.cPrimeSeq (r + 1) : ℝ)) =
        8 * (P.a : ℝ) * (P.cPrimeSeq (r + 1) : ℝ) * B *
          Real.sqrt n * (P.t : ℝ) / ((P.lam : ℝ) * (P.D : ℝ)) := by
      field_simp [hlam_pos.ne', hD_pos.ne', hc'_pos.ne']
    linarith
  by_cases h0 : prev_round = 0
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h0 h)] at hdiam_le
    have hrQ : r + 1 ≤ P.Q - 1 := by omega
    have hsum_l : P.lPrimeSeq (r + 1) + (P.H : ℝ) * (P.t : ℝ) ≤ P.lSeq (P.Q - 1) := by
      have h1 : P.lPrimeSeq (r + 1) + (P.H : ℝ) * (P.t : ℝ) ≤ P.lSeq (r + 1) := by
        rw [P.lSeq_succ r]; have : 0 ≤
          (P.lam : ℝ) / (8 * (P.a : ℝ) * (P.cPrimeSeq (r + 1) : ℝ)) := by
          positivity
        linarith
      exact h1.trans (P.lSeq_mono hrQ)
    have hc_lt : (P.cPrimeSeq (r + 1) : ℝ) * Real.sqrt n / (P.lam : ℝ) ≤
        (P.cSeq (P.Q - 1) : ℝ) := by
      have hgt : 10 * (P.a : ℝ) * (P.cPrimeSeq (r + 1) : ℝ) * Real.sqrt n * (P.t : ℝ) /
          ((P.lam : ℝ) * P.t₀) ≤ (P.cSeq (P.Q - 1) : ℝ) := by
        refine le_trans ?_ (Nat.cast_le.mpr (P.cSeq_mono hrQ))
        have hcs := P.cSeq_succ_gt r
        have : 0 ≤ 3 * (2 * (P.N₀ : ℝ) * (P.bSeq (r + 1) : ℝ) + (P.bSeq (r + 1) : ℝ) + 5) +
            (P.cPrimeSeq (r + 1) : ℝ) + 3 * (P.cPrimeSeq (r + 1) : ℝ) / (P.lam : ℝ) := by
          have := P.t₀_pos; positivity
        linarith
      have hsc : (1 : ℝ) ≤ 10 * (P.a : ℝ) * (P.t : ℝ) / P.t₀ := by
        rw [one_le_div P.t₀_pos]; have := P.t₀_lt_one; nlinarith
      calc (P.cPrimeSeq (r + 1) : ℝ) * Real.sqrt n / (P.lam : ℝ)
          ≤ ((P.cPrimeSeq (r + 1) : ℝ) * Real.sqrt n / (P.lam : ℝ)) *
              (10 * (P.a : ℝ) * (P.t : ℝ) / P.t₀) := le_mul_of_one_le_right (by positivity) hsc
        _ = 10 * (P.a : ℝ) * (P.cPrimeSeq (r + 1) : ℝ) * Real.sqrt n * (P.t : ℝ) /
              ((P.lam : ℝ) * P.t₀) := by ring
        _ ≤ (P.cSeq (P.Q - 1) : ℝ) := hgt
    have hd₀_ge : (1 : ℝ) ≤ (d₀ : ℝ) := Nat.one_le_cast.mpr P.hd₀
    have hlQ_nn : 0 ≤ P.lSeq (P.Q - 1) := by linarith [P.one_le_lSeq (P.Q - 1)]
    have hprod_lt_D : 8 * (P.a : ℝ) * (P.cPrimeSeq (r + 1) : ℝ) *
        (P.lPrimeSeq (r + 1) + (P.H : ℝ) * (P.t : ℝ)) * Real.sqrt n * (P.t : ℝ) /
        (P.lam : ℝ) < (P.D : ℝ) := by
      have hle : 8 * (P.a : ℝ) * (P.cPrimeSeq (r + 1) : ℝ) *
          (P.lPrimeSeq (r + 1) + (P.H : ℝ) * (P.t : ℝ)) * Real.sqrt n * (P.t : ℝ) /
          (P.lam : ℝ) ≤
          8 * (P.a : ℝ) * (P.cSeq (P.Q - 1) : ℝ) * P.lSeq (P.Q - 1) * (d₀ : ℝ) * (P.t : ℝ) := by
        calc 8 * (P.a : ℝ) * (P.cPrimeSeq (r + 1) : ℝ) *
              (P.lPrimeSeq (r + 1) + (P.H : ℝ) * (P.t : ℝ)) * Real.sqrt n * (P.t : ℝ) /
              (P.lam : ℝ)
            = 8 * (P.a : ℝ) * ((P.cPrimeSeq (r + 1) : ℝ) * Real.sqrt n / (P.lam : ℝ)) *
                (P.lPrimeSeq (r + 1) + (P.H : ℝ) * (P.t : ℝ)) * 1 * (P.t : ℝ) := by ring
          _ ≤ 8 * (P.a : ℝ) * (P.cSeq (P.Q - 1) : ℝ) * P.lSeq (P.Q - 1) * (d₀ : ℝ) * (P.t : ℝ) := by
              gcongr
      exact hle.trans_lt P.D_gt
    have hb1 := hnum_bound (P.lPrimeSeq (r + 1) * ((P.D : ℝ) + 1) + (P.H : ℝ) * (P.t : ℝ))
      (by positivity) hdiam_le
    have heq_split : 8 * (P.a : ℝ) * (P.cPrimeSeq (r + 1) : ℝ) *
        (P.lPrimeSeq (r + 1) * ((P.D : ℝ) + 1) + (P.H : ℝ) * (P.t : ℝ)) *
        Real.sqrt n * (P.t : ℝ) / ((P.lam : ℝ) * (P.D : ℝ)) =
        X + (8 * (P.a : ℝ) * (P.cPrimeSeq (r + 1) : ℝ) *
          (P.lPrimeSeq (r + 1) + (P.H : ℝ) * (P.t : ℝ)) * Real.sqrt n * (P.t : ℝ) /
          (P.lam : ℝ)) / (P.D : ℝ) := by
      dsimp only [X]; field_simp [hlam_pos.ne', hD_pos.ne']; ring
    have hfrac_lt : (8 * (P.a : ℝ) * (P.cPrimeSeq (r + 1) : ℝ) *
        (P.lPrimeSeq (r + 1) + (P.H : ℝ) * (P.t : ℝ)) * Real.sqrt n * (P.t : ℝ) /
        (P.lam : ℝ)) / (P.D : ℝ) < 1 := (div_lt_one hD_pos).mpr hprod_lt_D
    exact Nat.ceil_mono (by linarith)
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0), add_zero] at hdiam_le
    have hb1 := hnum_bound (P.lPrimeSeq (r + 1) * ((P.D : ℝ) + 1)) (by positivity) hdiam_le
    have heq_rewrite : 8 * (P.a : ℝ) * (P.cPrimeSeq (r + 1) : ℝ) *
        (P.lPrimeSeq (r + 1) * ((P.D : ℝ) + 1)) * Real.sqrt n * (P.t : ℝ) /
        ((P.lam : ℝ) * (P.D : ℝ)) + 1 =
        8 * (P.a : ℝ) * (P.cPrimeSeq (r + 1) : ℝ) * P.lPrimeSeq (r + 1) *
          (((P.D : ℝ) + 1) / (P.D : ℝ)) * Real.sqrt n * (P.t : ℝ) / (P.lam : ℝ) + 1 := by
      field_simp [hlam_pos.ne', hD_pos.ne']
    exact (Nat.ceil_mono (by linarith)).trans (P.b_ceil_with_D_add_one hr)

private lemma exists_validPartABranch {n d₀ : ℕ} {S₀ : Set (Fin n → ℤ)}
    (P : ConstructionParams n d₀ S₀) {r : ℕ} (hr : r + 1 < P.Q)
    {prev : PkgData n} (hprev : ValidPrevPkg P r prev) :
    ∃ branch : Finset (PkgData n), ValidPartABranch P r hr prev branch := by
  classical
  obtain ⟨hprev_r, hprev_H, hprev_ndim, ⟨specs, hprev_eq, hprev_norms⟩, hprev_diam⟩ := hprev
  let k₁ : Fin P.Q := ⟨r + 1, hr⟩
  let v₁ : Fin n → ℤ := P.stepVec k₁
  let i₁ : Fin n := P.stepLevel k₁
  let δ : ℝ := (P.D : ℝ) / (P.cPrimeSeq (r + 1) : ℝ)
  let d_main : ℝ := (P.lam : ℝ) * (P.D : ℝ) / (P.cPrimeSeq (r + 1) : ℝ)
  have hD_pos : (0 : ℝ) < (P.D : ℝ) := Nat.cast_pos.mpr P.one_le_D
  have hlam_pos : (0 : ℝ) < (P.lam : ℝ) := Nat.cast_pos.mpr P.one_le_lam
  have hc'_pos : (0 : ℝ) < (P.cPrimeSeq (r + 1) : ℝ) :=
    Nat.cast_pos.mpr (P.one_le_cPrimeSeq_succ r)
  have hδ_pos : 0 < δ := div_pos hD_pos hc'_pos
  have hd_main_pos : 0 < d_main := div_pos (mul_pos hlam_pos hD_pos) hc'_pos
  have hspecs_W : ∀ j : Fin P.a, ∃ u ∈ P.wFin (2 * (r + 1)), (specs j).normal = intToEuclid u := by
    intro j; obtain ⟨u, hu, hju⟩ := hprev_norms j
    refine ⟨u, ?_, hju⟩
    rw [← Finset.mem_coe, P.coe_W_fin] at hu ⊢
    exact normalsStep_mono _ (by omega : 2 * (prev.roundIdx + 1) ≤ 2 * (r + 1)) hu
  have hspecs_A : ∀ j : Fin P.a,
      ∃ u ∈ (P.aFin : Set (Fin n → ℤ)), (specs j).normal = intToEuclid u := by
    intro j; obtain ⟨u, hu, hju⟩ := hspecs_W j
    refine ⟨u, ?_, hju⟩
    rw [P.A_fin_eq, P.coe_W_fin]; rw [← Finset.mem_coe, P.coe_W_fin] at hu
    exact normalsStep_mono _ (by omega : 2 * (r + 1) ≤ 2 * P.Q) hu
  have hprev_specs_ndim : IsNDimLeMHedron P.a (polyhedronOfSpecs specs) := hprev_eq ▸ hprev_ndim
  have hbd_ext : polyExtension δ specs ⊆
      {x : EuclideanSpace ℝ (Fin n) | ∃ y ∈ polyhedronOfSpecs specs, dist x y ≤ d_main} := by
    intro x hx
    have hlam := P.lam_spec δ hδ_pos specs hspecs_A hprev_specs_ndim hx
    simpa [d_main, δ, mul_div_assoc] using hlam
  obtain ⟨hExt_ndim, hExt_eq, hExt_norms⟩ :=
    polyExtension_isNDimLeMHedron_of_normals hprev_specs_ndim hδ_pos hbd_ext
  let specs_ext : Fin P.a → HalfSpaceSpec n := fun j ↦ (specs j).translateOutward δ
  have hExt_int : ∀ j : Fin P.a, (specs_ext j).IsIntNormal := fun j ↦ by
    obtain ⟨u, _, hju⟩ := hspecs_A j
    exact HalfSpaceSpec.isIntNormal_iff_eq_intToEuclid.mpr ⟨u, (hExt_norms j).trans hju⟩
  have hExt_t₀ : ∀ j : Fin P.a, 0 < ⟪intToEuclid v₁, (specs_ext j).normal⟫ →
      P.t₀ ≤ ⟪intToEuclid v₁, (specs_ext j).normal⟫ / ‖(specs_ext j).normal‖ ^ 2 := by
    intro j hpos
    obtain ⟨u, huA, hju⟩ := hspecs_A j
    have heq : (specs_ext j).normal = intToEuclid u := (hExt_norms j).trans hju
    rw [heq] at hpos ⊢
    exact P.t₀_le_proj v₁ (P.stepVec_mem k₁) u (Finset.mem_coe.mp huA) hpos
  obtain ⟨K, B, _, hK_card, hB_dim, hB_coord, hB_specs, hB_sep, hB_ext_dist, hB_diam, hB_cross⟩ :=
    exists_mainpoly_packages P.hn P.one_le_a P.one_le_H hd_main_pos
      ⟨P.t₀_pos, P.t₀_lt_one⟩ i₁ (P.stepVec_coord_ne_zero k₁) (specs := specs_ext) hExt_int
      hExt_t₀ (hExt_eq ▸ hExt_ndim) (P.mainpoly_height_cond hr (P.stepVec_mem k₁))
  choose c_B hc_B using hB_coord
  let pkgOf : Fin K → PkgData n := fun k ↦ ⟨i₁, r + 1, v₁, B k, c_B k, P.H⟩
  let branch : Finset (PkgData n) := Finset.univ.image pkgOf
  have hExt_diam : ∀ i' : Fin n,
      Metric.diam ((fun y : EuclideanSpace ℝ (Fin n) ↦ y i') '' polyhedronOfSpecs specs_ext) ≤
        P.lPrimeSeq (r + 1) * ((P.D : ℝ) + 1) +
          if prev.roundIdx = 0 then (P.H : ℝ) * (P.t : ℝ) else 0 := by
    intro i'
    have hdiam_le : Metric.diam ((fun y : EuclideanSpace ℝ (Fin n) ↦ y i') ''
        polyhedronOfSpecs specs_ext) ≤
        Metric.diam ((fun y : EuclideanSpace ℝ (Fin n) ↦ y i') '' prev.euclidSet) + 2 * d_main := by
      refine Metric.diam_le_of_forall_dist_le (by positivity) ?_
      rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩
      obtain ⟨y₁, hy₁, hxy₁⟩ := hbd_ext (hExt_eq ▸ hx₁)
      obtain ⟨y₂, hy₂, hxy₂⟩ := hbd_ext (hExt_eq ▸ hx₂)
      rw [hprev_eq] at hprev_diam
      have hy_dist : |y₁ i' - y₂ i'| ≤
          Metric.diam ((fun y : EuclideanSpace ℝ (Fin n) ↦ y i') '' polyhedronOfSpecs specs) := by
        rw [← Real.dist_eq]
        refine Metric.dist_le_diam_of_mem ?_ ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, rfl⟩
        obtain ⟨R₀, hR₀⟩ :=
          (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin n))).mp
            hprev_specs_ndim.isBounded
        refine (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mpr ⟨R₀, ?_⟩
        rintro _ ⟨y, hy, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
        exact (PiLp.norm_apply_le y i').trans
          (by simpa [Metric.mem_closedBall, dist_zero_right] using hR₀ hy)
      have hc1 : |x₁ i' - y₁ i'| ≤ d_main :=
        (Real.dist_eq (x₁ i') (y₁ i') ▸ PiLp.dist_apply_le x₁ y₁ i').trans hxy₁
      have hc2 : |y₂ i' - x₂ i'| ≤ d_main := by
        rw [abs_sub_comm]
        exact (Real.dist_eq (x₂ i') (y₂ i') ▸ PiLp.dist_apply_le x₂ y₂ i').trans hxy₂
      have htri : |x₁ i' - x₂ i'| ≤ |x₁ i' - y₁ i'| + |y₁ i' - y₂ i'| + |y₂ i' - x₂ i'| := by
        have h1 := abs_add_le (x₁ i' - y₁ i') (y₁ i' - y₂ i')
        have h2 := abs_add_le (x₁ i' - y₂ i') (y₂ i' - x₂ i')
        have heq1 : (x₁ i' - y₁ i') + (y₁ i' - y₂ i') = x₁ i' - y₂ i' := by ring
        have heq2 : (x₁ i' - y₂ i') + (y₂ i' - x₂ i') = x₁ i' - x₂ i' := by ring
        rw [heq1] at h1; rw [heq2] at h2; linarith
      rw [Real.dist_eq, hprev_eq]
      linarith
    have h2d : 2 * d_main ≤ (2 * (P.lam : ℝ) / (P.cPrimeSeq (r + 1) : ℝ)) * ((P.D : ℝ) + 1) := by
      have : 2 * d_main = (2 * (P.lam : ℝ) / (P.cPrimeSeq (r + 1) : ℝ)) * (P.D : ℝ) := by
        dsimp only [d_main]; ring
      rw [this]; gcongr; linarith
    have hl_mono : P.lSeq prev.roundIdx ≤ P.lSeq r := P.lSeq_mono hprev_r
    have hlp_eq : P.lPrimeSeq (r + 1) * ((P.D : ℝ) + 1) =
        P.lSeq r * ((P.D : ℝ) + 1) +
          (2 * (P.lam : ℝ) / (P.cPrimeSeq (r + 1) : ℝ)) * ((P.D : ℝ) + 1) := by
      rw [P.lPrimeSeq_succ r]; ring
    have hl_prod : P.lSeq prev.roundIdx * ((P.D : ℝ) + 1) ≤ P.lSeq r * ((P.D : ℝ) + 1) := by
      gcongr
    linarith [hprev_diam i']
  have hbranch_card : branch.card ≤ P.a * Nat.ceil
      (8 * (P.a : ℝ) * (P.cPrimeSeq (r + 1) : ℝ) * P.lPrimeSeq (r + 1) *
        Real.sqrt n * (P.t : ℝ) / (P.lam : ℝ) + 2) := by
    have h1 : (branch.card : ℝ) ≤ (K : ℝ) :=
      Nat.cast_le.mpr (Finset.card_image_le.trans (by simp))
    have hceil := ceil_bound_partA P hr prev.roundIdx (hExt_diam i₁) v₁ (P.stepVec_mem k₁)
    dsimp only [v₁, d_main] at hceil
    have h2 : (K : ℝ) ≤ ((P.a * Nat.ceil (8 * (P.a : ℝ) * (P.cPrimeSeq (r + 1) : ℝ) *
        P.lPrimeSeq (r + 1) * Real.sqrt n * (P.t : ℝ) / (P.lam : ℝ) + 2) : ℕ) : ℝ) := by
      push_cast
      exact hK_card.trans (mul_le_mul_of_nonneg_left ((Nat.cast_le (α := ℝ)).mpr hceil)
        (Nat.cast_nonneg P.a))
    exact Nat.cast_le.mp (h1.trans h2)
  have hS0_zero : (0 : Fin n → ℤ) ∉ (P.sFin : Set (Fin n → ℤ)) := fun h0 ↦
    zero_notMem_symGenSet P.hS₀_zero (P.coe_S_fin ▸ h0)
  have hA_zero : (0 : Fin n → ℤ) ∉ P.aFin := fun h0 ↦ by
    have h0' : (0 : Fin n → ℤ) ∈ (P.wFin (2 * P.Q) : Set (Fin n → ℤ)) :=
      P.A_fin_eq ▸ Finset.mem_coe.mpr h0
    rw [P.coe_W_fin] at h0'
    exact zero_notMem_normalsStep hS0_zero (2 * P.Q) h0'
  have hsep_thresh : (P.D : ℝ) / (P.cSeq (r + 1) : ℝ) ≤
      d_main * P.t₀ / (10 * (P.a : ℝ) * euclidNorm v₁) :=
    (P.mainpoly_sep_gt_D_div_cSeq hr (P.stepVec_mem k₁)).le
  refine ⟨branch, hbranch_card, ?_, ?_, specs, hprev_eq, hspecs_W, ?_, ?_⟩
  · intro pkg hpkg
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hpkg
    obtain ⟨m_k, sk, hBk_eq, hsk_norms⟩ := hB_specs k
    have hBk_W : ∀ r' : Fin m_k, ∃ u ∈ P.wFin (2 * r + 3), (sk r').normal = intToEuclid u := by
      intro r'
      obtain ⟨u, hu_eq, hu_c⟩ := hsk_norms r'
      refine ⟨u, ?_, hu_eq⟩
      rw [← Finset.mem_coe, P.coe_W_fin]
      rcases hu_c with rfl | rfl | ⟨w, ⟨j, hjw⟩, rfl | rfl⟩ | hcand
      · exact stdBasisVec_mem_normalsStep _ (2 * r + 3) i₁
      · exact neg_mem_normalsStep_of_mem (stdBasisVec_mem_normalsStep _ (2 * r + 3) i₁)
      · obtain ⟨u₀, hu₀W, hju₀⟩ := hspecs_W j
        rw [← Finset.mem_coe, P.coe_W_fin] at hu₀W
        have hw_eq : w = u₀ :=
          intToEuclid_injective n (((hExt_norms j).symm.trans hjw).symm.trans hju₀)
        subst hw_eq
        have hprim : IsPrimitiveIntVec w := isPrimitiveIntVec_of_mem_normalsStep hS0_zero hu₀W
        rw [hprim.normalizeIntVec_eq]
        exact normalsStep_mono _ (by omega : 2 * (r + 1) ≤ 2 * r + 3) hu₀W
      · obtain ⟨u₀, hu₀W, hju₀⟩ := hspecs_W j
        rw [← Finset.mem_coe, P.coe_W_fin] at hu₀W
        have hw_eq : w = u₀ :=
          intToEuclid_injective n (((hExt_norms j).symm.trans hjw).symm.trans hju₀)
        subst hw_eq
        have hprim : IsPrimitiveIntVec w := isPrimitiveIntVec_of_mem_normalsStep hS0_zero hu₀W
        rw [hprim.normalizeIntVec_eq]
        exact neg_mem_normalsStep_of_mem
          (normalsStep_mono _ (by omega : 2 * (r + 1) ≤ 2 * r + 3) hu₀W)
      · rw [show 2 * r + 3 = (2 * r + 2) + 1 by omega, normalsStep_succ]
        right
        rcases (candidatePrimitiveNormals_def _ _ ▸ hcand) with
          ⟨hprim, w₁, ⟨j₁, hj₁⟩, w₂, ⟨j₂, hj₂⟩, v, hv, hrest⟩
        rw [candidatePrimitiveNormals_def]
        have hw₁' : w₁ ∈ normalsStep (P.sFin : Set (Fin n → ℤ)) (2 * r + 2) := by
          obtain ⟨u₁, hu₁W, hju₁⟩ := hspecs_W j₁
          rw [← Finset.mem_coe, P.coe_W_fin] at hu₁W
          have : w₁ = u₁ :=
            intToEuclid_injective n (((hExt_norms j₁).symm.trans hj₁).symm.trans hju₁)
          subst this; exact hu₁W
        have hw₂' : w₂ ∈ normalsStep (P.sFin : Set (Fin n → ℤ)) (2 * r + 2) := by
          obtain ⟨u₂, hu₂W, hju₂⟩ := hspecs_W j₂
          rw [← Finset.mem_coe, P.coe_W_fin] at hu₂W
          have : w₂ = u₂ :=
            intToEuclid_injective n (((hExt_norms j₂).symm.trans hj₂).symm.trans hju₂)
          subst this; exact hu₂W
        have hv' : v ∈ (P.sFin : Set (Fin n → ℤ)) := by
          rw [Set.mem_singleton_iff] at hv; subst hv; exact Finset.mem_coe.mpr (P.stepVec_mem k₁)
        exact ⟨hprim, w₁, hw₁', w₂, hw₂', v, hv', hrest⟩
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
      polyPackage_isNDimLeMHedron_normals P.hn i₁ (c_B k)
        (fun r' ↦ by obtain ⟨u, hu, hru⟩ := hBk_W r'; exact ⟨u, Finset.mem_coe.mpr hu, hru⟩)
        (hBk_eq ▸ hB_dim k) (hBk_eq ▸ hc_B k)
        (P.stepVec_coord_ne_zero k₁) (Nat.cast_pos.mpr P.one_le_H) hA_zero he_pos he_neg hcand_sub
    let eCard : Fin P.a ≃ Fin P.aFin.card := finCongr P.a_eq
    let specs_P' : Fin P.a → HalfSpaceSpec n := fun j ↦ specs_P (eCard j)
    have hP_eq_specs' : polyPackage (polyhedronOfSpecs sk) (intToEuclid v₁) i₁ (P.H : ℝ) =
        polyhedronOfSpecs specs_P' := by
      rw [hP_eq_specs]; ext x; simp only [mem_polyhedronOfSpecs, specs_P']
      exact ⟨fun hx j ↦ hx (eCard j), fun hx j ↦ by simpa using hx (eCard.symm j)⟩
    have hP_eq_euclid : (pkgOf k).euclidSet =
        polyPackage (polyhedronOfSpecs sk) (intToEuclid v₁) i₁ (P.H : ℝ) := by
      rw [PkgData.euclidSet_def]; dsimp only [pkgOf]; rw [hBk_eq]
    refine ⟨rfl, rfl, rfl, rfl, hB_dim k, hc_B k, ⟨m_k, sk, hBk_eq, hBk_W⟩,
      P.a_eq ▸ (hP_eq_euclid ▸ hP_ndim_card),
      ⟨specs_P', hP_eq_euclid.trans hP_eq_specs', fun j ↦ ?_⟩, fun i' ↦ ?_, fun x hx ↦ ?_⟩
    · obtain ⟨u, hu_eq, hu_c⟩ := hP_cases (eCard j)
      refine ⟨u, ?_, hu_eq⟩
      rw [← Finset.mem_coe, P.coe_W_fin]
      rcases hu_c with rfl | rfl | hcand
      · exact stdBasisVec_mem_normalsStep _ (2 * (r + 2)) i₁
      · exact neg_mem_normalsStep_of_mem (stdBasisVec_mem_normalsStep _ (2 * (r + 2)) i₁)
      · exact hcand_W2 hcand
    · have hdiam_pkg := polyPackage_coord_diam_le (hB_dim k).nonempty (hB_dim k).isBounded
        (hc_B k) (P.stepVec_coord_ne_zero k₁) (Nat.cast_nonneg P.H) i'
      have hdiam_Bk := hB_diam k i'
      have hv_sup : (P.H : ℝ) * (intVecSupNorm v₁ : ℝ) ≤ (P.H : ℝ) * (P.t : ℝ) :=
        mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (P.supNorm_le_t v₁ (P.stepVec_mem k₁)))
          (Nat.cast_nonneg P.H)
      have hd_div : d_main / (8 * (P.a : ℝ)) ≤
          ((P.lam : ℝ) / (8 * (P.a : ℝ) * (P.cPrimeSeq (r + 1) : ℝ))) * ((P.D : ℝ) + 1) := by
        have heq : d_main / (8 * (P.a : ℝ)) =
            ((P.lam : ℝ) / (8 * (P.a : ℝ) * (P.cPrimeSeq (r + 1) : ℝ))) * (P.D : ℝ) := by
          dsimp only [d_main]; field_simp [hc'_pos.ne']
        rw [heq]; gcongr; linarith
      have hl_succ_mul : P.lSeq (r + 1) * ((P.D : ℝ) + 1) =
          P.lPrimeSeq (r + 1) * ((P.D : ℝ) + 1) +
            ((P.lam : ℝ) / (8 * (P.a : ℝ) * (P.cPrimeSeq (r + 1) : ℝ))) * ((P.D : ℝ) + 1) +
            (P.H : ℝ) * (P.t : ℝ) * ((P.D : ℝ) + 1) := by
        rw [P.lSeq_succ r]; ring
      by_cases h0 : prev.roundIdx = 0
      · have hExt_i' := hExt_diam i'
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd h0 h)] at hExt_i'
        have hD_ge1 : (1 : ℝ) ≤ (P.D : ℝ) := Nat.one_le_cast.mpr P.one_le_D
        have hHt_2 : 2 * ((P.H : ℝ) * (P.t : ℝ)) ≤
            (P.H : ℝ) * (P.t : ℝ) * ((P.D : ℝ) + 1) := by
          have : 0 ≤ (P.H : ℝ) * (P.t : ℝ) := by positivity
          nlinarith
        rw [PkgData.euclidSet_def]; dsimp only [pkgOf]; linarith
      · have hExt_i' := hExt_diam i'
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0), add_zero] at hExt_i'
        have hHt_1 : (P.H : ℝ) * (P.t : ℝ) ≤ (P.H : ℝ) * (P.t : ℝ) * ((P.D : ℝ) + 1) :=
          le_mul_of_one_le_right (by positivity)
            (by linarith [(Nat.one_le_cast (α := ℝ)).mpr P.one_le_D])
        rw [PkgData.euclidSet_def]; dsimp only [pkgOf]; linarith
    · rw [PkgData.euclidSet_def] at hx; dsimp only [pkgOf] at hx
      obtain ⟨p_ext, hp_ext, hxp⟩ := exists_mem_of_setEuclidDist_singleton_le
        (hExt_eq ▸ hExt_ndim).nonempty (hExt_eq ▸ hExt_ndim).isCompact (by positivity)
        ((hB_ext_dist k).2 x hx)
      obtain ⟨y₀, hy₀, hpy₀⟩ := hbd_ext (hExt_eq ▸ hp_ext)
      refine ⟨y₀, hprev_eq ▸ hy₀, ?_⟩
      calc dist x y₀ ≤ dist x p_ext + dist p_ext y₀ := dist_triangle x p_ext y₀
        _ ≤ d_main / 3 + d_main := add_le_add hxp hpy₀
        _ = (4 / 3 : ℝ) * d_main := by ring
  · intro pkg₁ hpkg₁ pkg₂ hpkg₂ hne
    obtain ⟨k₁', _, rfl⟩ := Finset.mem_image.mp hpkg₁
    obtain ⟨k₂', _, rfl⟩ := Finset.mem_image.mp hpkg₂
    have hk_ne : k₁' ≠ k₂' := fun h ↦ hne (congrArg pkgOf h)
    rw [PkgData.euclidSet_def, PkgData.euclidSet_def]; dsimp only [pkgOf, v₁]
    exact (ENNReal.ofReal_le_ofReal hsep_thresh).trans (hB_sep k₁' k₂' hk_ne)
  · intro pkg hpkg
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hpkg
    have hsub : prev.euclidSet ⊆ polyhedronOfSpecs specs_ext := by
      rw [← hExt_eq, hprev_eq]
      exact polyhedronOfSpecs_subset_polyExtension hδ_pos.le specs
    rw [PkgData.euclidSet_def]; dsimp only [pkgOf, v₁]
    exact (ENNReal.ofReal_le_ofReal hsep_thresh).trans
      ((hB_ext_dist k).1.trans (setEuclidDist_mono subset_rfl hsub))
  · intro x hx_cross
    obtain ⟨k, hk_cross⟩ := hB_cross x (hExt_eq ▸ hx_cross)
    exact ⟨pkgOf k, Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩, hk_cross⟩

private noncomputable def partAPkgsForPrevSet {n d₀ : ℕ} {S₀ : Set (Fin n → ℤ)}
    (P : ConstructionParams n d₀ S₀) (r : ℕ) (hr : r + 1 < P.Q)
    (prevSet : Finset (PkgData n)) : Finset (PkgData n) :=
  let _ := Classical.decEq (PkgData n)
  let _ := Classical.propDecidable
  prevSet.biUnion fun prev ↦
    if h : ∃ branch, ValidPartABranch P r hr prev branch then h.choose else ∅

/-- Execute Part A simultaneously across all canonical corners at round `r + 1 < P.Q` when
`P.stepLevel ⟨r + 1, hr⟩ ≠ ⟨0, P.hn⟩`. -/
noncomputable def applyPartA {n d₀ : ℕ} {S₀ : Set (Fin n → ℤ)}
    {P : ConstructionParams n d₀ S₀} {F : ClopenFramework n P.D P.delta}
    {r : ℕ} (hr : r + 1 < P.Q)
    (st : RoundState P F r (Nat.lt_of_succ_lt hr) F.K le_rfl)
    (hlev : P.stepLevel ⟨r + 1, hr⟩ ≠ ⟨0, P.hn⟩) :
    PartAState P F r hr hlev := by
  classical
  have hn2 : 2 ≤ n := by
    have h1 := P.hn
    have hne0 : (P.stepLevel ⟨r + 1, hr⟩).1 ≠ 0 := fun h ↦ hlev (Fin.ext h)
    omega
  let d_main : ℝ := (P.lam : ℝ) * (P.D : ℝ) / (P.cPrimeSeq (r + 1) : ℝ)
  have hbranch_of : ∀ z ∈ F.cornerSet, ∀ prev ∈ st.pkgs z,
      ValidPartABranch P r hr prev
        (if h : ∃ branch, ValidPartABranch P r hr prev branch then h.choose else ∅) := by
    intro z hz prev hprev
    obtain ⟨h1, _, h3, h4, _, _, h7, h8⟩ := st.valid z hz prev hprev
    have hex := exists_validPartABranch P hr
      ⟨h1, h3, h7, h8, fun i' ↦ st.diam_le z hz prev hprev i'⟩
    rw [dite_eq_left hex]
    exact hex.choose_spec
  refine
    { prevState := st
      partAPkgs := fun z ↦ partAPkgsForPrevSet P r hr (st.pkgs z)
      partA_locConst := st.locConst.comp (partAPkgsForPrevSet P r hr)
      partA_empty_outside := fun z hz ↦ by
        simp [partAPkgsForPrevSet, st.empty_outside z hz]
      partA_disjoint_prev := fun z ↦ by
        rw [Finset.disjoint_left]
        intro pkg hpkg_prev hpkg_A
        by_cases hz : z ∈ F.cornerSet
        · obtain ⟨prev, hprev, hpkg_br⟩ := Finset.mem_biUnion.mp hpkg_A
          have hpkg_r := ((hbranch_of z hz prev hprev).2.1 pkg hpkg_br).1
          have hprev_r := (st.valid z hz pkg hpkg_prev).1
          omega
        · rw [st.empty_outside z hz] at hpkg_prev; simp at hpkg_prev
      partA_card_le := fun z hz ↦ ?_
      partA_valid := fun z hz pkg hpkg ↦ ?_
      partA_diam_le := fun z hz pkg hpkg i' ↦ ?_
      partA_prox := fun z hz pkg hpkg x hx ↦ ?_
      partA_sep := fun z₁ hz₁ z₂ hz₂ g hg pkg₁ hpkg₁ pkg₂ hpkg₂ hne ↦ ?_
      partA_cover := fun z hz prev hprev ↦ ?_ }
  · calc (partAPkgsForPrevSet P r hr (st.pkgs z)).card
        ≤ ∑ prev ∈ st.pkgs z,
            (if h : ∃ branch, ValidPartABranch P r hr prev branch then h.choose else ∅).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _prev ∈ st.pkgs z, P.a * Nat.ceil
            (8 * (P.a : ℝ) * (P.cPrimeSeq (r + 1) : ℝ) * P.lPrimeSeq (r + 1) *
              Real.sqrt n * (P.t : ℝ) / (P.lam : ℝ) + 2) :=
          Finset.sum_le_sum fun prev hprev ↦ (hbranch_of z hz prev hprev).1
      _ ≤ P.bSeq r * (P.a * Nat.ceil
            (8 * (P.a : ℝ) * (P.cPrimeSeq (r + 1) : ℝ) * P.lPrimeSeq (r + 1) *
              Real.sqrt n * (P.t : ℝ) / (P.lam : ℝ) + 2)) := by
          simpa using Nat.mul_le_mul_right _ (st.card_le z hz).1
      _ = P.bPrimeSeq (r + 1) - P.bSeq r := by
          rw [P.bPrimeSeq_succ r, Nat.add_sub_cancel]; ring
  · obtain ⟨prev, hprev, hpkg_br⟩ := Finset.mem_biUnion.mp hpkg
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, _, _⟩ :=
      (hbranch_of z hz prev hprev).2.1 pkg hpkg_br
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  · obtain ⟨prev, hprev, hpkg_br⟩ := Finset.mem_biUnion.mp hpkg
    exact ((hbranch_of z hz prev hprev).2.1 pkg hpkg_br).2.2.2.2.2.2.2.2.2.1 i'
  · obtain ⟨prev, hprev, hpkg_br⟩ := Finset.mem_biUnion.mp hpkg
    obtain ⟨y₀, hy₀, hxy₀⟩ :=
      ((hbranch_of z hz prev hprev).2.1 pkg hpkg_br).2.2.2.2.2.2.2.2.2.2 x hx
    obtain ⟨y, hyR, hy₀y⟩ := st.prox z hz prev hprev y₀ hy₀
    have hprev_r := (st.valid z hz prev hprev).1
    refine ⟨y, hyR, fun i' ↦ ?_⟩
    have hc_i' : |x i' - y₀ i'| ≤ (4 / 3 : ℝ) * d_main :=
      (Real.dist_eq (x i') (y₀ i') ▸ PiLp.dist_apply_le x y₀ i').trans hxy₀
    have htri : |x i' - y i'| ≤ |x i' - y₀ i'| + |y₀ i' - y i'| := by
      have h1 := abs_add_le (x i' - y₀ i') (y₀ i' - y i')
      have heq : (x i' - y₀ i') + (y₀ i' - y i') = x i' - y i' := by ring
      rwa [heq] at h1
    have hmono := driftBound_mono n P.D hprev_r
    have hstep := driftBound_add_partA_step P hn2 r
    linarith [hy₀y i']
  · have hc_mono : (P.D : ℝ) / (P.cSeq (r + 1) : ℝ) ≤ (P.D : ℝ) / (P.cSeq r : ℝ) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg P.D)
        (Nat.cast_pos.mpr (P.one_le_cSeq r)) (Nat.cast_le.mpr (P.cSeq_le_succ r))
    have hsep_A_prev : ∀ (w₁ w₂ : addFreePart Bool (Fin n → ℤ)),
        w₁ ∈ F.cornerSet → w₂ ∈ F.cornerSet → ∀ (g' : Fin n → ℤ),
        freeShift g' w₁ = w₂ →
        ∀ p₁ ∈ partAPkgsForPrevSet P r hr (st.pkgs w₁), ∀ p₂ ∈ st.pkgs w₂,
        ENNReal.ofReal ((P.D : ℝ) / (P.cSeq (r + 1) : ℝ)) ≤
          setEuclidDist p₁.euclidSet ((fun y ↦ y + intToEuclid g') '' p₂.euclidSet) := by
      intro w₁ w₂ hw₁ hw₂ g' hg' p₁ hp₁ p₂ hp₂
      obtain ⟨prev₁, hprev₁, hp₁_br⟩ := Finset.mem_biUnion.mp hp₁
      have hbr₁ := hbranch_of w₁ hw₁ prev₁ hprev₁
      by_cases hsame : w₁ = w₂ ∧ prev₁ = p₂
      · obtain ⟨rfl, rfl⟩ := hsame
        have hg0 : g' = 0 := eq_zero_of_freeShift_eq hg'
        subst hg0
        have hsim : (fun y ↦ y + intToEuclid (0 : Fin n → ℤ)) '' prev₁.euclidSet =
            prev₁.euclidSet := by simp [intToEuclid_zero]
        rw [hsim]
        obtain ⟨_, _, _, hsep_prev, _⟩ := hbr₁.2.2.2
        exact hsep_prev p₁ hp₁_br
      · have hne' : w₁ ≠ w₂ ∨ prev₁ ≠ p₂ := by
          by_cases hw_eq : w₁ = w₂
          · exact Or.inr fun hp_eq ↦ hsame ⟨hw_eq, hp_eq⟩
          · exact Or.inl hw_eq
        rw [ofReal_le_setEuclidDist_iff]
        rintro x hx _ ⟨w, hw, rfl⟩
        obtain ⟨y₀, hy₀, hxy₀⟩ := (hbr₁.2.1 p₁ hp₁_br).2.2.2.2.2.2.2.2.2.2 x hx
        have hst_sep := (ofReal_le_setEuclidDist_iff.mp
          (st.sep w₁ hw₁ w₂ hw₂ g' hg' prev₁ hprev₁ p₂ hp₂ hne'))
          y₀ hy₀ (w + intToEuclid g') (Set.mem_image_of_mem _ hw)
        have htri := dist_triangle y₀ x (w + intToEuclid g')
        rw [dist_comm y₀ x] at htri
        linarith [P.partA_inter_sep_gt_D_div_cSeq (r := r)]
    rcases Finset.mem_union.mp hpkg₁ with hp₁_old | hp₁_A <;>
      rcases Finset.mem_union.mp hpkg₂ with hp₂_old | hp₂_A
    · exact (ENNReal.ofReal_le_ofReal hc_mono).trans
        (st.sep z₁ hz₁ z₂ hz₂ g hg pkg₁ hp₁_old pkg₂ hp₂_old hne)
    · rw [← setEuclidDist_shift_symm]
      exact hsep_A_prev z₂ z₁ hz₂ hz₁ (-g) (by rw [← hg, freeShift_neg_add]) pkg₂ hp₂_A pkg₁ hp₁_old
    · exact hsep_A_prev z₁ z₂ hz₁ hz₂ g hg pkg₁ hp₁_A pkg₂ hp₂_old
    · obtain ⟨prev₁, hprev₁, hp₁_br⟩ := Finset.mem_biUnion.mp hp₁_A
      obtain ⟨prev₂, hprev₂, hp₂_br⟩ := Finset.mem_biUnion.mp hp₂_A
      have hbr₁ := hbranch_of z₁ hz₁ prev₁ hprev₁
      have hbr₂ := hbranch_of z₂ hz₂ prev₂ hprev₂
      by_cases hsame : z₁ = z₂ ∧ prev₁ = prev₂
      · obtain ⟨rfl, rfl⟩ := hsame
        have hg0 : g = 0 := eq_zero_of_freeShift_eq hg
        subst hg0
        have hne_pkg : pkg₁ ≠ pkg₂ := hne.resolve_left (fun h ↦ h rfl)
        have hsim : (fun y ↦ y + intToEuclid (0 : Fin n → ℤ)) '' pkg₂.euclidSet =
            pkg₂.euclidSet := by simp [intToEuclid_zero]
        rw [hsim]
        exact hbr₁.2.2.1 pkg₁ hp₁_br pkg₂ hp₂_br hne_pkg
      · have hne' : z₁ ≠ z₂ ∨ prev₁ ≠ prev₂ := by
          by_cases hz_eq : z₁ = z₂
          · exact Or.inr fun hp_eq ↦ hsame ⟨hz_eq, hp_eq⟩
          · exact Or.inl hz_eq
        rw [ofReal_le_setEuclidDist_iff]
        rintro x hx _ ⟨w, hw, rfl⟩
        obtain ⟨y₁, hy₁, hxy₁⟩ := (hbr₁.2.1 pkg₁ hp₁_br).2.2.2.2.2.2.2.2.2.2 x hx
        obtain ⟨y₂, hy₂, hwy₂⟩ := (hbr₂.2.1 pkg₂ hp₂_br).2.2.2.2.2.2.2.2.2.2 w hw
        have hst_sep := (ofReal_le_setEuclidDist_iff.mp
          (st.sep z₁ hz₁ z₂ hz₂ g hg prev₁ hprev₁ prev₂ hprev₂ hne'))
          y₁ hy₁ (y₂ + intToEuclid g) (Set.mem_image_of_mem _ hy₂)
        have hshift_eq : dist (w + intToEuclid g) (y₂ + intToEuclid g) = dist w y₂ :=
          dist_add_right w y₂ (intToEuclid g)
        have htri1 := dist_triangle y₁ x (w + intToEuclid g)
        have htri2 := dist_triangle y₁ (w + intToEuclid g) (y₂ + intToEuclid g)
        rw [dist_comm y₁ x] at htri1
        linarith [P.partA_inter_sep_gt_D_div_cSeq (r := r)]
  · obtain ⟨specs, hprev_eq, hspecs_W, _, hcross⟩ := (hbranch_of z hz prev hprev).2.2.2
    refine ⟨specs, hprev_eq, hspecs_W, fun x hx ↦ ?_⟩
    obtain ⟨pkg, hpkg_br, hpkg_cross⟩ := hcross x hx
    exact ⟨pkg, Finset.mem_biUnion.mpr ⟨prev, hprev, hpkg_br⟩, hpkg_cross⟩

end PartAStep

end Papers.arxiv_2606_15627
