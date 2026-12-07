module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anubhab Ghosal, Dmitry Tsarev, "On the
   largest size of sum-free sets in symmetric regions", arXiv:2607.07991v1,
   https://arxiv.org/abs/2607.07991v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_07991.Defs

import TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Basic

/-!
# Extremal Sum-Free Subsets of Symmetric Hypercubes

This module proves that the maximal volume density of a measurable sum-free subset of the centered
symmetric cube $[-1, 1]^d \subset \mathbb{R}^d$ equals $1 / 2$ for every positive dimension
$1 \le d$, together with the $d = 0$ degenerate boundary value and the contrasting $3 / 5$ lower
bound on the uncentered unit square $[0, 1]^2$:

1. **Explicit half-volume sum-free slice in $[-1, 1]^d$**:
   `symmCubeHalfConstruction d hd` consists of all points $x \in [-1, 1]^d$ whose first coordinate
   satisfies $1 / 2 < |x_0|$. It is Borel measurable, sum-free (same-sign pairs exceed norm $1$ in
   the first coordinate, while opposite-sign pairs have first-coordinate magnitude at most $1 / 2$),
   and occupies exact Lebesgue volume $(1 / 2) \cdot 2^d$, establishing
   `half_le_regionSumFreeDensity_symmUnitCube`.
2. **Orthant decomposition and Brunn–Minkowski upper bound**:
   The closed orthants `cubeOrthant d ε` ($ε : \mathrm{Fin}\, d \to \mathrm{Bool}$) cover
   $[-1, 1]^d$ and satisfy the self-similarity identity `Q - Q = [-1, 1]^d`. For any measurable
   sum-free subset $S \subseteq [-1, 1]^d$, pigeonholing selects an orthant slice $S' = S \cap Q$
   with $\mathrm{vol}(S') \ge 2^{-d} \mathrm{vol}(S)$, the Brunn–Minkowski inequality yields outer
   measure $\mathrm{vol}(S' - S') \ge 2^d \mathrm{vol}(S')$, and sum-freeness makes $S$ disjoint
   from $S' - S' \subseteq [-1, 1]^d$. Carathéodory additivity against the measurable set $S$ then
   forces $2 \cdot \mathrm{vol}(S) \le \mathrm{vol}([-1, 1]^d)$, establishing
   `regionSumFreeDensity_symmUnitCube_le_half` without requiring analytic-set measurability of
   $S' - S'$.
3. **Exact cube density, dimension-zero contrast, and $[0, 1]^2$ benchmark**:
   Combining both bounds yields `regionSumFreeDensity_symmUnitCube` ($\sigma([-1, 1]^d) = 1 / 2$
   for $1 \le d$), contrasted with `regionSumFreeDensity_symmUnitCube_zero` ($\sigma([-1, 1]^0) =
   0$) and the Aydinian–Cameron diagonal strip `unitSquareConstruction` inside $[0, 1]^2$, which
   is Borel, sum-free, and has exact area $3 / 5 > 1 / 2$
   (`three_fifths_le_regionSumFreeDensity_unitSquare`).

## Main declarations

- `symmCubeHalfConstruction`, `symmCubeHalfConstruction_def`, `mem_symmCubeHalfConstruction_iff`,
  `symmCubeHalfConstruction_subset`, `measurableSet_symmCubeHalfConstruction`,
  `isSumFree_symmCubeHalfConstruction`, `volume_symmCubeHalfConstruction`,
  `volumeReal_symmCubeHalfConstruction`, `half_le_regionSumFreeDensity_symmUnitCube`
- `cubeOrthant`, `cubeOrthant_def`, `mem_cubeOrthant_iff`, `cubeOrthant_subset_symmUnitCube`,
  `isClosed_cubeOrthant`, `measurableSet_cubeOrthant`, `iUnion_cubeOrthant`,
  `cubeOrthant_sub_cubeOrthant`, `exists_cubeOrthant_volumeReal_inter_ge`,
  `disjoint_sub_self_inter_of_isSumFree`, `two_mul_volumeReal_le_of_subset_symmUnitCube_isSumFree`,
  `regionSumFreeDensity_symmUnitCube_le_half`
- `regionSumFreeDensity_symmUnitCube`, `regionSumFreeDensity_symmUnitCube_zero`
- `unitSquareConstruction`, `unitSquareConstruction_def`, `mem_unitSquareConstruction_iff`,
  `unitSquareConstruction_subset`, `measurableSet_unitSquareConstruction`,
  `isSumFree_unitSquareConstruction`, `volumeReal_unitSquareConstruction`,
  `three_fifths_le_regionSumFreeDensity_unitSquare`

## Source correspondence

Corresponds to `arXiv:2607.07991` (`main.tex`):
- Section 1 (`\section{Introduction}`): asymmetric unit-square construction
  `unitSquareConstruction` and `three_fifths_le_regionSumFreeDensity_unitSquare`; lifted
  symmetric-cube lower-bound construction `symmCubeHalfConstruction` and
  `half_le_regionSumFreeDensity_symmUnitCube`; main symmetric-cube evaluation
  (`\label{thm: sum-free cube}`): `regionSumFreeDensity_symmUnitCube`.
- Section 2.1 (`\subsection{Sum-free subsets of symmetric cubes}`): orthant pigeonhole estimate
  (`\label{eq: lowerbd sharp eq1}`: `exists_cubeOrthant_volumeReal_inter_ge`), Brunn–Minkowski
  and self-similar orthant difference step (`\label{eq: lowerbd sharp eq2}`,
  `\label{eq: lowerbd sharp eq3}`: `cubeOrthant_sub_cubeOrthant`,
  `two_mul_volumeReal_le_of_subset_symmUnitCube_isSumFree`), and upper bound
  `regionSumFreeDensity_symmUnitCube_le_half`.

-/

@[expose] public section

namespace Papers.arxiv_2607_07991

open Convex MeasureTheory Set
open scoped ENNReal Finset Pointwise

/-! ### 1. Explicit half-volume sum-free construction in `[-1, 1]^d` -/

section LowerBound

/-- Explicit sum-free subset `({x₀ : ℝ | 1 / 2 < |x₀| ≤ 1}) × [-1, 1]^{d-1}` of the symmetric unit
cube `[-1, 1]^d` for `1 ≤ d`, occupying half the volume of `[-1, 1]^d`. -/
def symmCubeHalfConstruction (d : ℕ) (hd : 1 ≤ d) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x ∈ symmUnitCube d | (1 / 2 : ℝ) < |x ⟨0, hd⟩|}

theorem symmCubeHalfConstruction_def (d : ℕ) (hd : 1 ≤ d) :
    symmCubeHalfConstruction d hd = {x ∈ symmUnitCube d | (1 / 2 : ℝ) < |x ⟨0, hd⟩|} := rfl

@[simp, grind =]
theorem mem_symmCubeHalfConstruction_iff {d : ℕ} {hd : 1 ≤ d} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ symmCubeHalfConstruction d hd ↔ x ∈ symmUnitCube d ∧ (1 / 2 : ℝ) < |x ⟨0, hd⟩| := Iff.rfl

/-- `symmCubeHalfConstruction d hd` is contained in `symmUnitCube d`. -/
theorem symmCubeHalfConstruction_subset {d : ℕ} (hd : 1 ≤ d) :
    symmCubeHalfConstruction d hd ⊆ symmUnitCube d :=
  fun _ hx ↦ hx.1

/-- `symmCubeHalfConstruction d hd` is Borel measurable. -/
theorem measurableSet_symmCubeHalfConstruction {d : ℕ} (hd : 1 ≤ d) :
    MeasurableSet (symmCubeHalfConstruction d hd) := by
  let i₀ : Fin d := ⟨0, hd⟩
  have hopen : IsOpen {x : EuclideanSpace ℝ (Fin d) | (1 / 2 : ℝ) < |x i₀|} :=
    isOpen_lt continuous_const (continuous_abs.comp (EuclideanSpace.proj i₀).continuous)
  exact (isConvexBody_symmUnitCube d).measurableSet.inter hopen.measurableSet

/-- `symmCubeHalfConstruction d hd` is sum-free in `ℝ^d`: for any `a, b` with first coordinates in
`[-1, -1/2) ∪ (1/2, 1]`, same-sign first coordinates sum to magnitude strictly greater than `1`,
while opposite-sign first coordinates sum to magnitude at most `1 / 2`. -/
theorem isSumFree_symmCubeHalfConstruction {d : ℕ} (hd : 1 ≤ d) :
    (symmCubeHalfConstruction d hd).IsSumFree := by
  intro a ha b hb hab
  let i₀ : Fin d := ⟨0, hd⟩
  have ha1 : |a i₀| ≤ 1 := ha.1 i₀
  have ha2 : (1 / 2 : ℝ) < |a i₀| := ha.2
  have hb1 : |b i₀| ≤ 1 := hb.1 i₀
  have hb2 : (1 / 2 : ℝ) < |b i₀| := hb.2
  have hab1 : |(a + b) i₀| ≤ 1 := hab.1 i₀
  have hab2 : (1 / 2 : ℝ) < |(a + b) i₀| := hab.2
  change |(a i₀) + (b i₀)| ≤ 1 at hab1
  change (1 / 2 : ℝ) < |(a i₀) + (b i₀)| at hab2
  rcases le_or_gt 0 (a i₀) with hapos | haneg <;> rcases le_or_gt 0 (b i₀) with hbpos | hbneg
  · rw [abs_of_nonneg hapos] at ha1 ha2
    rw [abs_of_nonneg hbpos] at hb1 hb2
    rw [abs_of_nonneg (by linarith)] at hab1
    linarith
  · rw [abs_of_nonneg hapos] at ha1 ha2
    rw [abs_of_neg hbneg] at hb1 hb2
    rcases abs_cases (a i₀ + b i₀) with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
  · rw [abs_of_neg haneg] at ha1 ha2
    rw [abs_of_nonneg hbpos] at hb1 hb2
    rcases abs_cases (a i₀ + b i₀) with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
  · rw [abs_of_neg haneg] at ha1 ha2
    rw [abs_of_neg hbneg] at hb1 hb2
    rw [abs_of_neg (by linarith)] at hab1
    linarith

private lemma volume_first_coord_slice :
    (volume : Measure ℝ) {t : ℝ | |t| ≤ 1 ∧ (1 / 2 : ℝ) < |t|} = 1 := by
  have heq : {t : ℝ | |t| ≤ 1 ∧ (1 / 2 : ℝ) < |t|} =
      Set.Ico (-1 : ℝ) (-1 / 2) ∪ Set.Ioc (1 / 2 : ℝ) 1 := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ico, Set.mem_Ioc, abs_le, lt_abs]
    constructor
    · rintro ⟨⟨hlo, hhi⟩, hpos | hneg⟩
      · exact Or.inr ⟨hpos, hhi⟩
      · exact Or.inl ⟨hlo, by linarith⟩
    · rintro (⟨hlo, hhi⟩ | ⟨hlo, hhi⟩)
      · exact ⟨⟨hlo, by linarith⟩, Or.inr (by linarith)⟩
      · exact ⟨⟨by linarith, hhi⟩, Or.inl hlo⟩
  have hdisj : Disjoint (Set.Ico (-1 : ℝ) (-1 / 2)) (Set.Ioc (1 / 2 : ℝ) 1) :=
    Set.disjoint_left.mpr fun _ hx1 hx2 ↦ by linarith [hx1.2, hx2.1]
  rw [heq, measure_union hdisj measurableSet_Ioc, Real.volume_Ico, Real.volume_Ioc,
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

/-- For `1 ≤ d`, the Lebesgue measure of `symmCubeHalfConstruction d hd` is `2 ^ (d - 1)`. -/
theorem volume_symmCubeHalfConstruction {d : ℕ} (hd : 1 ≤ d) :
    volume (symmCubeHalfConstruction d hd) = (2 : ℝ≥0∞) ^ (d - 1) := by
  let i₀ : Fin d := ⟨0, hd⟩
  let F : Fin d → Set ℝ := fun i ↦
    if i = i₀ then {t : ℝ | |t| ≤ 1 ∧ (1 / 2 : ℝ) < |t|} else Set.Icc (-1 : ℝ) 1
  have hF_meas : ∀ i : Fin d, MeasurableSet (F i) := fun i ↦ by
    dsimp only [F]
    split_ifs
    · exact (isClosed_le continuous_abs continuous_const).measurableSet.inter
        (isOpen_lt continuous_const continuous_abs).measurableSet
    · exact measurableSet_Icc
  have hpre : symmCubeHalfConstruction d hd =
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹' Set.univ.pi F := by
    ext x
    simp only [mem_symmCubeHalfConstruction_iff, mem_symmUnitCube_iff, Set.mem_preimage,
      Set.mem_univ_pi, F]
    change ((∀ j, |x j| ≤ 1) ∧ (1 / 2 : ℝ) < |x i₀|) ↔
      ∀ j : Fin d, x j ∈ if j = i₀ then {t : ℝ | |t| ≤ 1 ∧ (1 / 2 : ℝ) < |t|} else Set.Icc (-1) 1
    constructor
    · rintro ⟨hc, h0⟩ j
      split_ifs with hj
      · subst hj; exact ⟨hc i₀, h0⟩
      · exact abs_le.mp (hc j)
    · intro h
      refine ⟨fun j ↦ ?_, ?_⟩
      · specialize h j
        split_ifs at h with hj
        · exact h.1
        · exact abs_le.mpr h
      · have h0 := h i₀
        simp only [↓reduceIte, Set.mem_ofPred_eq] at h0
        exact h0.2
  rw [hpre, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun i ↦ hF_meas i).nullMeasurableSet, volume_pi, Measure.pi_pi]
  have hprod : (∏ i : Fin d, (volume : Measure ℝ) (F i)) =
      (volume : Measure ℝ) (F i₀) * ∏ i ∈ Finset.univ.erase i₀, (volume : Measure ℝ) (F i) :=
    (Finset.mul_prod_erase Finset.univ (fun i ↦ (volume : Measure ℝ) (F i))
      (Finset.mem_univ i₀)).symm
  rw [hprod]
  have hFi₀ : (volume : Measure ℝ) (F i₀) = 1 := by
    simpa [F] using volume_first_coord_slice
  have hrest : ∀ i ∈ Finset.univ.erase i₀, (volume : Measure ℝ) (F i) = 2 := by
    intro i hi
    have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
    simp only [F, hne, ↓reduceIte, Real.volume_Icc]
    norm_num
  rw [hFi₀, one_mul, Finset.prod_congr rfl hrest, Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]

/-- For `1 ≤ d`, the real Lebesgue volume of `symmCubeHalfConstruction d hd` equals half the real
volume of `symmUnitCube d`. -/
theorem volumeReal_symmCubeHalfConstruction {d : ℕ} (hd : 1 ≤ d) :
    volume.real (symmCubeHalfConstruction d hd) =
      (1 / 2 : ℝ) * volume.real (symmUnitCube d) := by
  rw [measureReal_def, volume_symmCubeHalfConstruction hd, ENNReal.toReal_pow,
    ENNReal.toReal_ofNat, volumeReal_symmUnitCube]
  have hd_eq : d = (d - 1) + 1 := (Nat.sub_add_cancel hd).symm
  conv_rhs => rw [hd_eq, pow_succ]
  ring

/-- For `1 ≤ d`, the maximal sum-free density of the symmetric unit cube `[-1, 1]^d` is at least
`1 / 2`. -/
theorem half_le_regionSumFreeDensity_symmUnitCube {d : ℕ} (hd : 1 ≤ d) :
    (1 / 2 : ℝ) ≤ regionSumFreeDensity d (symmUnitCube d) := by
  have hK := isConvexBody_symmUnitCube d
  have : IsProbabilityMeasure (uniformRegionMeasure d (symmUnitCube d)) :=
    isProbabilityMeasure_uniformRegionMeasure_of_isConvexBody hK
  have hle := measureReal_le_maxSumFreeDensity
    (μ := uniformRegionMeasure d (symmUnitCube d))
    (measurableSet_symmCubeHalfConstruction hd)
    (isSumFree_symmCubeHalfConstruction hd)
  have hval : (uniformRegionMeasure d (symmUnitCube d)).real (symmCubeHalfConstruction d hd) =
      1 / 2 := by
    rw [uniformRegionMeasure_def, ProbabilityTheory.cond, measureReal_ennreal_smul_apply,
      measureReal_restrict_apply (measurableSet_symmCubeHalfConstruction hd),
      Set.inter_eq_self_of_subset_left (symmCubeHalfConstruction_subset hd),
      volumeReal_symmCubeHalfConstruction hd, ENNReal.toReal_inv, ← measureReal_def,
      mul_comm (1 / 2 : ℝ), inv_mul_cancel_left₀ hK.volumeReal_pos.ne']
  rwa [hval, ← regionSumFreeDensity_def] at hle

end LowerBound

/-! ### 2. Orthant decomposition and Brunn--Minkowski upper bound -/

section UpperBound

/-- The closed orthant of the symmetric unit cube `[-1, 1]^d` indexed by a sign vector
`ε : Fin d → Bool`: coordinates with `ε i = true` lie in `[0, 1]`, and coordinates with
`ε i = false` lie in `[-1, 0]`. -/
def cubeOrthant (d : ℕ) (ε : Fin d → Bool) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x ∈ symmUnitCube d | ∀ i : Fin d, if ε i then 0 ≤ x i else x i ≤ 0}

theorem cubeOrthant_def (d : ℕ) (ε : Fin d → Bool) :
    cubeOrthant d ε =
      {x ∈ symmUnitCube d | ∀ i : Fin d, if ε i then 0 ≤ x i else x i ≤ 0} := rfl

@[simp, grind =]
theorem mem_cubeOrthant_iff {d : ℕ} {ε : Fin d → Bool} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ cubeOrthant d ε ↔
      x ∈ symmUnitCube d ∧ ∀ i : Fin d, if ε i then 0 ≤ x i else x i ≤ 0 := Iff.rfl

/-- Every cube orthant is contained in `symmUnitCube d`. -/
theorem cubeOrthant_subset_symmUnitCube (d : ℕ) (ε : Fin d → Bool) :
    cubeOrthant d ε ⊆ symmUnitCube d :=
  fun _ hx ↦ hx.1

/-- Every cube orthant `cubeOrthant d ε` is closed. -/
theorem isClosed_cubeOrthant (d : ℕ) (ε : Fin d → Bool) : IsClosed (cubeOrthant d ε) := by
  have heq : cubeOrthant d ε = symmUnitCube d ∩
      ⋂ i : Fin d, {x : EuclideanSpace ℝ (Fin d) | if ε i then 0 ≤ x i else x i ≤ 0} := by
    ext x; simp [cubeOrthant]
  rw [heq]
  refine (isConvexBody_symmUnitCube d).isClosed.inter (isClosed_iInter fun i ↦ ?_)
  cases ε i <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact isClosed_le (EuclideanSpace.proj i).continuous continuous_const
  · exact isClosed_le continuous_const (EuclideanSpace.proj i).continuous

/-- Every cube orthant `cubeOrthant d ε` is Borel measurable. -/
theorem measurableSet_cubeOrthant (d : ℕ) (ε : Fin d → Bool) :
    MeasurableSet (cubeOrthant d ε) :=
  (isClosed_cubeOrthant d ε).measurableSet

/-- The `2 ^ d` closed cube orthants cover `symmUnitCube d`. -/
theorem iUnion_cubeOrthant (d : ℕ) :
    (⋃ ε : Fin d → Bool, cubeOrthant d ε) = symmUnitCube d := by
  ext x
  simp only [Set.mem_iUnion, mem_cubeOrthant_iff]
  refine ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ⟨fun i ↦ decide (0 ≤ x i), hx, fun i ↦ ?_⟩⟩
  by_cases h0 : 0 ≤ x i
  · simp [h0]
  · simp [h0, le_of_lt (lt_of_not_ge h0)]

/-- Self-similarity difference identity: for every sign vector `ε : Fin d → Bool`, the difference
set `cubeOrthant d ε - cubeOrthant d ε` equals `symmUnitCube d`. -/
theorem cubeOrthant_sub_cubeOrthant (d : ℕ) (ε : Fin d → Bool) :
    cubeOrthant d ε - cubeOrthant d ε = symmUnitCube d := by
  ext z
  simp only [Set.mem_sub, mem_cubeOrthant_iff, mem_symmUnitCube_iff]
  constructor
  · rintro ⟨x, ⟨hx1, hx2⟩, y, ⟨hy1, hy2⟩, rfl⟩ i
    specialize hx1 i; specialize hx2 i; specialize hy1 i; specialize hy2 i
    rcases abs_le.mp hx1 with ⟨hxlo, hxhi⟩
    rcases abs_le.mp hy1 with ⟨hylo, hyhi⟩
    change |x i - y i| ≤ 1
    cases hε : ε i <;> simp only [hε, Bool.false_eq_true, ↓reduceIte] at hx2 hy2
    · exact abs_le.mpr ⟨by linarith, by linarith⟩
    · exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro hz
    let x : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i ↦
      if ε i then max (z i) 0 else min (z i) 0
    let y : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i ↦
      if ε i then max (-z i) 0 else min (-z i) 0
    refine ⟨x, ⟨fun i ↦ ?_, fun i ↦ ?_⟩, y, ⟨fun i ↦ ?_, fun i ↦ ?_⟩, ?_⟩
    · rcases abs_le.mp (hz i) with ⟨hlo, hhi⟩
      change |if ε i then max (z i) 0 else min (z i) 0| ≤ 1
      cases ε i <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact abs_le.mpr ⟨le_min hlo (by norm_num), (min_le_right _ _).trans (by norm_num)⟩
      · exact abs_le.mpr ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans (le_max_right _ _),
          max_le hhi (by norm_num)⟩
    · change if ε i then 0 ≤ (if ε i then max (z i) 0 else min (z i) 0)
        else (if ε i then max (z i) 0 else min (z i) 0) ≤ 0
      cases ε i <;> simp
    · rcases abs_le.mp (hz i) with ⟨hlo, hhi⟩
      change |if ε i then max (-z i) 0 else min (-z i) 0| ≤ 1
      cases ε i <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact abs_le.mpr ⟨le_min (by linarith) (by norm_num),
          (min_le_right _ _).trans (by norm_num)⟩
      · exact abs_le.mpr ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans (le_max_right _ _),
          max_le (by linarith) (by norm_num)⟩
    · change if ε i then 0 ≤ (if ε i then max (-z i) 0 else min (-z i) 0)
        else (if ε i then max (-z i) 0 else min (-z i) 0) ≤ 0
      cases ε i <;> simp
    · ext i
      change (if ε i then max (z i) 0 else min (z i) 0) -
        (if ε i then max (-z i) 0 else min (-z i) 0) = z i
      cases ε i <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · rcases le_total (z i) 0 with h | h
        · rw [min_eq_left h, min_eq_right (by linarith)]; ring
        · rw [min_eq_right h, min_eq_left (by linarith)]; ring
      · rcases le_total 0 (z i) with h | h
        · rw [max_eq_left h, max_eq_right (by linarith)]; ring
        · rw [max_eq_right h, max_eq_left (by linarith)]; ring

/-- **Pigeonhole orthant slice**: for every subset `S ⊆ symmUnitCube d`, there exists an orthant
`cubeOrthant d ε` such that
`(2 : ℝ) ^ (-(d : ℝ)) * volume.real S ≤ volume.real (S ∩ cubeOrthant d ε)`. -/
theorem exists_cubeOrthant_volumeReal_inter_ge {d : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hSC : S ⊆ symmUnitCube d) :
    ∃ ε : Fin d → Bool,
      (2 : ℝ) ^ (-(d : ℝ)) * volume.real S ≤ volume.real (S ∩ cubeOrthant d ε) := by
  have hcover : S = ⋃ ε : Fin d → Bool, S ∩ cubeOrthant d ε := by
    rw [← Set.inter_iUnion, iUnion_cubeOrthant, Set.inter_eq_self_of_subset_left hSC]
  have hsum : volume.real S ≤ ∑ ε : Fin d → Bool, volume.real (S ∩ cubeOrthant d ε) := by
    conv_lhs => rw [hcover]
    exact measureReal_iUnion_fintype_le fun ε ↦ S ∩ cubeOrthant d ε
  have hcard : (Finset.univ : Finset (Fin d → Bool)).card = 2 ^ d := by simp
  have hne : (Finset.univ : Finset (Fin d → Bool)).Nonempty := Finset.univ_nonempty
  obtain ⟨ε, _, hε⟩ := Finset.exists_le_of_sum_le hne (by
    calc ∑ _ε ∈ (Finset.univ : Finset (Fin d → Bool)),
          (2 : ℝ) ^ (-(d : ℝ)) * volume.real S
        = (2 ^ d : ℝ) * ((2 : ℝ) ^ (-(d : ℝ)) * volume.real S) := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]; norm_cast
      _ = ((2 : ℝ) ^ (d : ℝ) * (2 : ℝ) ^ (-(d : ℝ))) * volume.real S := by
          rw [Real.rpow_natCast, mul_assoc]
      _ = volume.real S := by
          rw [← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero, one_mul]
      _ ≤ ∑ ε ∈ Finset.univ, volume.real (S ∩ cubeOrthant d ε) := hsum)
  exact ⟨ε, hε⟩

/-- If `S` is sum-free in an additive commutative group, then `S` is disjoint from
`(S ∩ Q) - (S ∩ Q)` for any subset `Q`. -/
theorem disjoint_sub_self_inter_of_isSumFree {G : Type*} [AddCommGroup G]
    {S Q : Set G} (hS : S.IsSumFree) :
    Disjoint S ((S ∩ Q) - (S ∩ Q)) := by
  rw [Set.disjoint_left]
  rintro z hzS ⟨x, ⟨hxS, _⟩, y, ⟨hyS, _⟩, rfl⟩
  exact hS hzS hyS (by simpa [sub_add_cancel] using hxS)

/-- **Core Brunn--Minkowski upper bound on `[-1, 1]^d`**: for `1 ≤ d`, every measurable sum-free
subset `S ⊆ symmUnitCube d` satisfies `2 * volume.real S ≤ volume.real (symmUnitCube d)`. -/
theorem two_mul_volumeReal_le_of_subset_symmUnitCube_isSumFree {d : ℕ} (hd : 1 ≤ d)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hSC : S ⊆ symmUnitCube d)
    (hSm : MeasurableSet S) (hS : S.IsSumFree) :
    2 * volume.real S ≤ volume.real (symmUnitCube d) := by
  obtain ⟨ε, hε⟩ := exists_cubeOrthant_volumeReal_inter_ge hSC
  let S' : Set (EuclideanSpace ℝ (Fin d)) := S ∩ cubeOrthant d ε
  have hS'_meas : MeasurableSet S' := hSm.inter (measurableSet_cubeOrthant d ε)
  rcases S'.eq_empty_or_nonempty with hemp | hne
  · have hzero : volume.real S ≤ 0 := by
      have h0 : (2 : ℝ) ^ (-(d : ℝ)) * volume.real S ≤ 0 := by simpa [S', hemp] using hε
      exact nonpos_of_mul_nonpos_right h0 (Real.rpow_pos_of_pos two_pos _)
    have hvol0 : volume.real S = 0 := le_antisymm hzero measureReal_nonneg
    rw [hvol0, mul_zero]
    exact measureReal_nonneg
  · have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) ≠ 0 := by
      rw [finrank_euclideanSpace_fin]; omega
    have hdiff_sub : S' - S' ⊆ symmUnitCube d := by
      calc S' - S' ⊆ cubeOrthant d ε - cubeOrthant d ε :=
            Set.sub_subset_sub Set.inter_subset_right Set.inter_subset_right
        _ = symmUnitCube d := cubeOrthant_sub_cubeOrthant d ε
    have hcube_top : volume (symmUnitCube d) ≠ ∞ := (isConvexBody_symmUnitCube d).volume_ne_top
    have hdiff_top : volume (S' - S') ≠ ∞ :=
      ne_top_of_le_ne_top hcube_top (measure_mono hdiff_sub)
    have hS'_neg_meas : NullMeasurableSet (-S') volume := by
      have hneg_eq : (-S' : Set (EuclideanSpace ℝ (Fin d))) = (-1 : ℝ) • S' := by ext x; simp
      rw [hneg_eq]
      exact Measure.NullMeasurableSet.const_smul hS'_meas.nullMeasurableSet (-1)
    have hbm_rpow := TauCeti.volume_real_rpow_add_volume_real_rpow_le hn hne hne.neg
      hS'_neg_meas (by rwa [← sub_eq_add_neg])
    rw [← sub_eq_add_neg, volumeReal_neg, finrank_euclideanSpace_fin] at hbm_rpow
    have hpow := pow_le_pow_left₀ (by positivity)
      (by linarith : 2 * volume.real S' ^ (d : ℝ)⁻¹ ≤ volume.real (S' - S') ^ (d : ℝ)⁻¹) d
    have hd_ne : d ≠ 0 := by omega
    rw [mul_pow, Real.rpow_inv_natCast_pow measureReal_nonneg hd_ne,
      Real.rpow_inv_natCast_pow measureReal_nonneg hd_ne] at hpow
    have hS_le_diff : volume.real S ≤ volume.real (S' - S') := by
      calc volume.real S
          = (2 : ℝ) ^ d * ((2 : ℝ) ^ (-(d : ℝ)) * volume.real S) := by
              rw [← mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add two_pos,
                add_neg_cancel, Real.rpow_zero, one_mul]
        _ ≤ (2 : ℝ) ^ d * volume.real S' := by gcongr
        _ ≤ volume.real (S' - S') := hpow
    have hdisj : Disjoint S (S' - S') := disjoint_sub_self_inter_of_isSumFree hS
    have hunion_sub : S ∪ (S' - S') ⊆ symmUnitCube d := Set.union_subset hSC hdiff_sub
    have hS_top : volume S ≠ ∞ := ne_top_of_le_ne_top hcube_top (measure_mono hSC)
    have hadd_enn : volume S + volume (S' - S') ≤ volume (symmUnitCube d) := by
      rw [← measure_union' hdisj hSm]
      exact measure_mono hunion_sub
    have hadd_real : volume.real S + volume.real (S' - S') ≤ volume.real (symmUnitCube d) := by
      rw [measureReal_def, measureReal_def, ← ENNReal.toReal_add hS_top hdiff_top,
        measureReal_def]
      exact ENNReal.toReal_mono hcube_top hadd_enn
    linarith

/-- For every dimension `d : ℕ`, the maximal sum-free density of the symmetric unit cube
`[-1, 1]^d` is at most `1 / 2`. -/
theorem regionSumFreeDensity_symmUnitCube_le_half (d : ℕ) :
    regionSumFreeDensity d (symmUnitCube d) ≤ 1 / 2 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have : Subsingleton (EuclideanSpace ℝ (Fin 0)) := inferInstance
    rw [regionSumFreeDensity_def, maxSumFreeDensity_eq_zero_of_subsingleton]
    norm_num
  · have hK := isConvexBody_symmUnitCube d
    rw [regionSumFreeDensity_le_iff_subset hK.measurableSet hK.volume_ne_zero hK.volume_ne_top
      (by norm_num)]
    intro S hSC hSm hS
    have h2 := two_mul_volumeReal_le_of_subset_symmUnitCube_isSumFree hd hSC hSm hS
    linarith

end UpperBound

/-! ### 3. Main symmetric-cube theorem, dimension-zero contrast, and `[0, 1]^2` benchmark -/

section MainTheoremAndBenchmarks

/-- **Extremal sum-free density of the symmetric cube**: for every positive dimension `1 ≤ d`, the
maximal volume proportion of `[-1, 1]^d` occupied by a measurable sum-free subset equals `1 / 2`. -/
theorem regionSumFreeDensity_symmUnitCube {d : ℕ} (hd : 1 ≤ d) :
    regionSumFreeDensity d (symmUnitCube d) = 1 / 2 :=
  le_antisymm (regionSumFreeDensity_symmUnitCube_le_half d)
    (half_le_regionSumFreeDensity_symmUnitCube hd)

/-- Dimension-zero boundary contrast: in `ℝ^0`, `[-1, 1]^0 = {0}` contains no nonempty sum-free
subset, so `regionSumFreeDensity 0 (symmUnitCube 0) = 0`. -/
theorem regionSumFreeDensity_symmUnitCube_zero :
    regionSumFreeDensity 0 (symmUnitCube 0) = 0 := by
  have : Subsingleton (EuclideanSpace ℝ (Fin 0)) := inferInstance
  rw [regionSumFreeDensity_def, maxSumFreeDensity_eq_zero_of_subsingleton]

/-- The Aydinian--Cameron diagonal strip `{(x, y) ∈ [0, 1]^2 : 4 / 5 ≤ x + y < 8 / 5}` in the
uncentered unit square `[0, 1]^2`. -/
def unitSquareConstruction : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1 ∧
    (4 / 5 : ℝ) ≤ x 0 + x 1 ∧ x 0 + x 1 < 8 / 5}

theorem unitSquareConstruction_def :
    unitSquareConstruction =
      {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1 ∧
        (4 / 5 : ℝ) ≤ x 0 + x 1 ∧ x 0 + x 1 < 8 / 5} := rfl

@[simp, grind =]
theorem mem_unitSquareConstruction_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ unitSquareConstruction ↔
      x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1 ∧
        (4 / 5 : ℝ) ≤ x 0 + x 1 ∧ x 0 + x 1 < 8 / 5 := Iff.rfl

/-- `unitSquareConstruction` is contained in the unit square `[0, 1]^2`. -/
theorem unitSquareConstruction_subset :
    unitSquareConstruction ⊆
      {x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, x i ∈ Set.Icc (0 : ℝ) 1} := by
  intro x hx i
  fin_cases i
  · exact hx.1
  · exact hx.2.1

/-- `unitSquareConstruction` is Borel measurable in `ℝ^2`. -/
theorem measurableSet_unitSquareConstruction : MeasurableSet unitSquareConstruction := by
  have hc0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous
  have hc1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous
  have hcsum : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 + x 1 := hc0.add hc1
  have heq : unitSquareConstruction =
      ((fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) ⁻¹' Set.Icc (0 : ℝ) 1 ∩
       (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) ⁻¹' Set.Icc (0 : ℝ) 1) ∩
      ({x : EuclideanSpace ℝ (Fin 2) | (4 / 5 : ℝ) ≤ x 0 + x 1} ∩
       {x : EuclideanSpace ℝ (Fin 2) | x 0 + x 1 < 8 / 5}) := by
    ext x
    simp [unitSquareConstruction, and_assoc]
  rw [heq]
  exact ((isClosed_Icc.preimage hc0).measurableSet.inter
    (isClosed_Icc.preimage hc1).measurableSet).inter
    ((isClosed_le continuous_const hcsum).measurableSet.inter
      (isOpen_lt hcsum continuous_const).measurableSet)

/-- `unitSquareConstruction` is sum-free in `ℝ^2`: if `a₀ + a₁ ≥ 4 / 5` and `b₀ + b₁ ≥ 4 / 5`,
then `(a + b)₀ + (a + b)₁ ≥ 8 / 5`. -/
theorem isSumFree_unitSquareConstruction : unitSquareConstruction.IsSumFree := by
  intro a ha b hb hab
  have ha_lo : (4 / 5 : ℝ) ≤ a 0 + a 1 := ha.2.2.1
  have hb_lo : (4 / 5 : ℝ) ≤ b 0 + b 1 := hb.2.2.1
  have hab_hi : (a + b) 0 + (a + b) 1 < 8 / 5 := hab.2.2.2
  change (a 0 + b 0) + (a 1 + b 1) < 8 / 5 at hab_hi
  linarith

private lemma fiber_volume_unitSquareConstruction (x : ℝ) :
    (volume : Measure ℝ) {y : ℝ | y ∈ Set.Icc (0 : ℝ) 1 ∧ (4 / 5 : ℝ) ≤ x + y ∧ x + y < 8 / 5} =
      ENNReal.ofReal (min (1 : ℝ) (8 / 5 - x) - max (0 : ℝ) (4 / 5 - x)) := by
  let S1 := Set.Ico (max (0 : ℝ) (4 / 5 - x)) (min (1 : ℝ) (8 / 5 - x))
  let S2 := {y : ℝ | y = 1 ∧ (4 / 5 : ℝ) ≤ x + 1 ∧ x + 1 < 8 / 5}
  have hset : {y : ℝ | y ∈ Set.Icc (0 : ℝ) 1 ∧ (4 / 5 : ℝ) ≤ x + y ∧ x + y < 8 / 5} =
      S1 ∪ S2 := by
    ext y
    simp only [S1, S2, Set.mem_union, Set.mem_Ico, Set.mem_ofPred_eq, Set.mem_Icc,
      max_le_iff, lt_min_iff]
    constructor
    · rintro ⟨⟨hy0, hy1⟩, hlo, hhi⟩
      rcases lt_or_eq_of_le hy1 with hlt1 | rfl
      · exact Or.inl ⟨⟨hy0, by linarith⟩, hlt1, by linarith⟩
      · exact Or.inr ⟨rfl, hlo, hhi⟩
    · rintro (⟨⟨hy0, hlo⟩, hy1, hhi⟩ | ⟨rfl, hlo, hhi⟩)
      · exact ⟨⟨hy0, hy1.le⟩, by linarith, by linarith⟩
      · exact ⟨⟨zero_le_one, le_rfl⟩, hlo, hhi⟩
  have hsing_null : (volume : Measure ℝ) S2 = 0 :=
    measure_mono_null (fun y (hy : y ∈ S2) ↦ Set.mem_singleton_iff.mpr hy.1)
      (Real.volume_singleton (a := 1))
  have hae : (S1 ∪ S2) =ᵐ[volume] S1 :=
    union_ae_eq_left_of_ae_eq_empty (ae_eq_empty.mpr hsing_null)
  rw [hset, measure_congr hae, Real.volume_Ico]

private lemma integral_fiber_unitSquareConstruction :
    ∫ x in (0 : ℝ)..1, (min (1 : ℝ) (8 / 5 - x) - max (0 : ℝ) (4 / 5 - x)) = 3 / 5 := by
  have hcont : Continuous (fun x : ℝ ↦ min (1 : ℝ) (8 / 5 - x) - max (0 : ℝ) (4 / 5 - x)) :=
    (continuous_const.min (continuous_const.sub continuous_id)).sub
      (continuous_const.max (continuous_const.sub continuous_id))
  have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals
    (μ := volume) (a := (0 : ℝ)) (b := 3 / 5) (c := 1)
    (hcont.intervalIntegrable 0 (3 / 5)) (hcont.intervalIntegrable (3 / 5) 1)).symm
  have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals
    (μ := volume) (a := (3 / 5 : ℝ)) (b := 4 / 5) (c := 1)
    (hcont.intervalIntegrable (3 / 5) (4 / 5)) (hcont.intervalIntegrable (4 / 5) 1)).symm
  rw [hsplit1, hsplit2]
  have hint1 : (∫ x in (0 : ℝ)..(3 / 5),
      (min (1 : ℝ) (8 / 5 - x) - max (0 : ℝ) (4 / 5 - x))) =
      ∫ x in (0 : ℝ)..(3 / 5), ((1 / 5 : ℝ) + x) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le (by norm_num)] at hx
    rw [min_eq_left (by linarith [hx.2]), max_eq_right (by linarith [hx.2])]
    ring
  have hint2 : (∫ x in (3 / 5 : ℝ)..(4 / 5),
      (min (1 : ℝ) (8 / 5 - x) - max (0 : ℝ) (4 / 5 - x))) =
      ∫ _x in (3 / 5 : ℝ)..(4 / 5), (4 / 5 : ℝ) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le (by norm_num)] at hx
    rw [min_eq_right (by linarith [hx.1]), max_eq_right (by linarith [hx.2])]
    ring
  have hint3 : (∫ x in (4 / 5 : ℝ)..1,
      (min (1 : ℝ) (8 / 5 - x) - max (0 : ℝ) (4 / 5 - x))) =
      ∫ x in (4 / 5 : ℝ)..1, ((8 / 5 : ℝ) - x) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le (by norm_num)] at hx
    rw [min_eq_right (by linarith [hx.1]), max_eq_left (by linarith [hx.1])]
    ring
  have hi1 : (∫ x in (0 : ℝ)..(3 / 5), ((1 / 5 : ℝ) + x)) = 3 / 10 := by
    rw [intervalIntegral.integral_add (μ := volume) (f := fun _ ↦ (1 / 5 : ℝ)) (g := fun x ↦ x)
        intervalIntegrable_const (continuous_id.intervalIntegrable (μ := volume) _ _),
      intervalIntegral.integral_const, integral_id]
    norm_num
  have hi2 : (∫ _x in (3 / 5 : ℝ)..(4 / 5), (4 / 5 : ℝ)) = 4 / 25 := by
    rw [intervalIntegral.integral_const]
    norm_num
  have hi3 : (∫ x in (4 / 5 : ℝ)..1, ((8 / 5 : ℝ) - x)) = 7 / 50 := by
    rw [intervalIntegral.integral_sub (μ := volume) (f := fun _ ↦ (8 / 5 : ℝ)) (g := fun x ↦ x)
        intervalIntegrable_const (continuous_id.intervalIntegrable (μ := volume) _ _),
      intervalIntegral.integral_const, integral_id]
    norm_num
  rw [hint1, hint2, hint3, hi1, hi2, hi3]
  norm_num

/-- The planar Lebesgue area of `unitSquareConstruction` is `3 / 5`. -/
theorem volumeReal_unitSquareConstruction :
    volume.real unitSquareConstruction = 3 / 5 := by
  let mp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
    (volume_preserving_finTwoArrow ℝ)
  let P : Set (ℝ × ℝ) :=
    {p | p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 ∧
      (4 / 5 : ℝ) ≤ p.1 + p.2 ∧ p.1 + p.2 < 8 / 5}
  have hP_eq : P =
      (Prod.fst ⁻¹' Set.Icc (0 : ℝ) 1 ∩ Prod.snd ⁻¹' Set.Icc (0 : ℝ) 1) ∩
      ({p : ℝ × ℝ | (4 / 5 : ℝ) ≤ p.1 + p.2} ∩ {p : ℝ × ℝ | p.1 + p.2 < 8 / 5}) := by
    ext p; simp [P, and_assoc]
  have hP_meas : MeasurableSet P := by
    rw [hP_eq]
    have hsum : Continuous fun p : ℝ × ℝ ↦ p.1 + p.2 := continuous_fst.add continuous_snd
    exact ((isClosed_Icc.preimage continuous_fst).measurableSet.inter
      (isClosed_Icc.preimage continuous_snd).measurableSet).inter
      ((isClosed_le continuous_const hsum).measurableSet.inter
        (isOpen_lt hsum continuous_const).measurableSet)
  have hpre : ((@MeasurableEquiv.finTwoArrow ℝ _) ∘
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm) ⁻¹' P = unitSquareConstruction := by
    ext x; rfl
  have hvol_eq : volume unitSquareConstruction = (volume.prod volume) P := by
    rw [← hpre]
    exact mp.measure_preimage hP_meas.nullMeasurableSet
  let φ : ℝ → ℝ := fun x ↦ min (1 : ℝ) (8 / 5 - x) - max (0 : ℝ) (4 / 5 - x)
  have hφ_cont : Continuous φ :=
    (continuous_const.min (continuous_const.sub continuous_id)).sub
      (continuous_const.max (continuous_const.sub continuous_id))
  have hφ_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ φ x := by
    intro x ⟨hx0, hx1⟩
    dsimp only [φ]
    have hmin : max (0 : ℝ) (4 / 5 - x) ≤ min (1 : ℝ) (8 / 5 - x) :=
      max_le (le_min zero_le_one (by linarith)) (le_min (by linarith) (by linarith))
    linarith
  have hslice : ∀ x : ℝ, (volume : Measure ℝ) (Prod.mk x ⁻¹' P) =
      (Set.Icc (0 : ℝ) 1).indicator (fun x ↦ ENNReal.ofReal (φ x)) x := by
    intro x
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hx]
      have hfib : Prod.mk x ⁻¹' P =
          {y : ℝ | y ∈ Set.Icc (0 : ℝ) 1 ∧ (4 / 5 : ℝ) ≤ x + y ∧ x + y < 8 / 5} := by
        ext y
        change (x ∈ Set.Icc (0 : ℝ) 1 ∧ y ∈ Set.Icc (0 : ℝ) 1 ∧
          (4 / 5 : ℝ) ≤ x + y ∧ x + y < 8 / 5) ↔
          y ∈ Set.Icc (0 : ℝ) 1 ∧ (4 / 5 : ℝ) ≤ x + y ∧ x + y < 8 / 5
        exact and_iff_right hx
      rw [hfib, fiber_volume_unitSquareConstruction]
    · rw [Set.indicator_of_notMem hx]
      have hfib : Prod.mk x ⁻¹' P = ∅ := by
        ext y
        change (x ∈ Set.Icc (0 : ℝ) 1 ∧ y ∈ Set.Icc (0 : ℝ) 1 ∧
          (4 / 5 : ℝ) ≤ x + y ∧ x + y < 8 / 5) ↔ False
        exact ⟨fun h ↦ hx h.1, False.elim⟩
      simp [hfib]
  have hlint : (volume.prod volume) P = ENNReal.ofReal (3 / 5 : ℝ) := by
    rw [Measure.prod_apply hP_meas]
    simp_rw [hslice]
    rw [lintegral_indicator measurableSet_Icc,
      ← ofReal_integral_eq_lintegral_ofReal hφ_cont.continuousOn.integrableOn_Icc
        ((ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _ hφ_nonneg)),
      ← Measure.restrict_congr_set Ioc_ae_eq_Icc,
      ← intervalIntegral.integral_of_le (zero_le_one' ℝ),
      integral_fiber_unitSquareConstruction]
  rw [measureReal_def, hvol_eq, hlint, ENNReal.toReal_ofReal (by norm_num)]

/-- **Asymmetric unit-square contrast**: on the uncentered unit square `[0, 1]^2 ⊂ ℝ^2` (centrally
symmetric around `(1/2, 1/2)` rather than the origin), the maximal sum-free density satisfies
`3 / 5 ≤ regionSumFreeDensity 2 {x | ∀ i, x i ∈ Set.Icc 0 1}`, strictly exceeding `1 / 2`. -/
theorem three_fifths_le_regionSumFreeDensity_unitSquare :
    (3 / 5 : ℝ) ≤
      regionSumFreeDensity 2
        {x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, x i ∈ Set.Icc (0 : ℝ) 1} := by
  let Q : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | ∀ i : Fin 2, x i ∈ Set.Icc (0 : ℝ) 1}
  have hQ_pre : Q = (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹'
      Set.univ.pi (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) := by
    ext x
    simp only [Q, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi]
    rfl
  have hQ_vol : volume Q = 1 := by
    rw [hQ_pre,
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).measure_preimage
        (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet,
      volume_pi, Measure.pi_pi]
    simp [Real.volume_Icc]
  have : IsProbabilityMeasure (uniformRegionMeasure 2 Q) :=
    isProbabilityMeasure_uniformRegionMeasure (by simp [hQ_vol]) (by simp [hQ_vol])
  have hle := measureReal_le_maxSumFreeDensity
    (μ := uniformRegionMeasure 2 Q)
    measurableSet_unitSquareConstruction isSumFree_unitSquareConstruction
  have hval : (uniformRegionMeasure 2 Q).real unitSquareConstruction = 3 / 5 := by
    rw [uniformRegionMeasure_def, ProbabilityTheory.cond, measureReal_ennreal_smul_apply,
      measureReal_restrict_apply measurableSet_unitSquareConstruction,
      Set.inter_eq_self_of_subset_left unitSquareConstruction_subset,
      hQ_vol, inv_one, ENNReal.toReal_one, one_mul, volumeReal_unitSquareConstruction]
  rwa [hval, ← regionSumFreeDensity_def] at hle

end MainTheoremAndBenchmarks

end Papers.arxiv_2607_07991
