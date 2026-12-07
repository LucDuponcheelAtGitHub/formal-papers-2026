module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damilola Fasiku, Wentao Tang, "A
   Decomposition-Based Data-Driven Branch-and-Bound Approach for Black-Box Global Optimization",
   arXiv:2610.20539, https://arxiv.org/abs/2610.20539. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.HasLaw
public import Papers.arxiv_2610_20539.Defs
public import Papers.arxiv_2610_20539.ResidualBounds

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Basic

/-!
# Probabilistic Coverage and Validity of Formulation 2

Establishes the product fill-distance identity across coupling and private coordinate spaces,
unit hypercube Lebesgue volume and sub-hypercube covering estimates, the union bound for i.i.d.
uniform coupling samples, and the finite-sample probabilistic validity bound for Formulation 2.

## Main declarations

* `Papers.arxiv_2610_20539.infDist_boxProd_sq`,
  `Papers.arxiv_2610_20539.fillDistance_boxProd_sq`: product decomposition of point-to-set
  distance and fill distance on `boxProd`.
* `Papers.arxiv_2610_20539.volume_boxSet`, `Papers.arxiv_2610_20539.volume_unitBox`,
  `Papers.arxiv_2610_20539.subCube`, `Papers.arxiv_2610_20539.subCube_subset_unitBox`,
  `Papers.arxiv_2610_20539.mem_unitBox_exists_subCube`,
  `Papers.arxiv_2610_20539.diam_subCube_le`, `Papers.arxiv_2610_20539.volume_subCube`,
  `Papers.arxiv_2610_20539.fillDistance_unitBox_le_of_all_subCubes_hit`: unit hypercube
  partitioning and deterministic fill-distance bound when every cell is hit.
* `Papers.arxiv_2610_20539.jOmega`, `Papers.arxiv_2610_20539.deltaBound`,
  `Papers.arxiv_2610_20539.one_le_jOmega`, `Papers.arxiv_2610_20539.sqrt_div_jOmega_le`,
  `Papers.arxiv_2610_20539.coverage_failure_prob_le`: cell resolution threshold and union bound
  for i.i.d. uniform samples on the unit box.
* `Papers.arxiv_2610_20539.probabilistic_formulation_two_validity`: finite-sample probabilistic
  validity guarantee under the geometric acceptance condition.

## Source correspondence

* `main.tex` (`arXiv:2610.20539`):
  - Section 4.1: `infDist_boxProd_sq`,
    `fillDistance_boxProd_sq`.
  - Section 4.1:
    `subCube`, `fillDistance_unitBox_le_of_all_subCubes_hit`, `jOmega`, `one_le_jOmega`,
    `sqrt_div_jOmega_le`, `coverage_failure_prob_le`.
  - Theorem 1, Appendix B.3: `deltaBound`,
    `probabilistic_formulation_two_validity`.

## Formalization Notes

* `probabilistic_formulation_two_validity` (Theorem 1): `main.tex` treats
  $H = L + \|\nabla^2 m\|_2$, $h_\omega$, and $\delta(\omega, N_s)$ as deterministic constants even
  though the fitted model `m` depends on the random samples `ξ`. We make this implicit
  deterministic-`H` assumption explicit via `hm_bound : ∀ ξ : Ω, L + (m ξ).hessianOpNorm ≤ H`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped BigOperators ENNReal RealInnerProductSpace

namespace Papers.arxiv_2610_20539

/-! ### 1. Product Box Geometry and Fill Distance Identity -/

section ProductFillDistance

/-- Linearity of `fstSum` with respect to addition. -/
@[simp]
theorem fstSum_add {ι κ : Type*} (z₁ z₂ : EuclideanSpace ℝ (ι ⊕ κ)) :
    fstSum (z₁ + z₂) = fstSum z₁ + fstSum z₂ := by
  ext i
  simp

/-- Linearity of `fstSum` with respect to scalar multiplication. -/
@[simp]
theorem fstSum_smul {ι κ : Type*} (c : ℝ) (z : EuclideanSpace ℝ (ι ⊕ κ)) :
    fstSum (c • z) = c • fstSum z := by
  ext i
  simp

/-- Linearity of `sndSum` with respect to addition. -/
@[simp]
theorem sndSum_add {ι κ : Type*} (z₁ z₂ : EuclideanSpace ℝ (ι ⊕ κ)) :
    sndSum (z₁ + z₂) = sndSum z₁ + sndSum z₂ := by
  ext j
  simp

/-- Linearity of `sndSum` with respect to scalar multiplication. -/
@[simp]
theorem sndSum_smul {ι κ : Type*} (c : ℝ) (z : EuclideanSpace ℝ (ι ⊕ κ)) :
    sndSum (c • z) = c • sndSum z := by
  ext j
  simp

/-- Convexity of the product set `boxProd S X`. -/
theorem convex_boxProd {ι κ : Type*}
    {S : Set (EuclideanSpace ℝ ι)} {X : Set (EuclideanSpace ℝ κ)}
    (hS : Convex ℝ S) (hX : Convex ℝ X) :
    Convex ℝ (boxProd S X) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  rw [mem_boxProd] at hz₁ hz₂ ⊢
  exact ⟨by simpa using hS hz₁.1 hz₂.1 ha hb hab,
    by simpa using hX hz₁.2 hz₂.2 ha hb hab⟩

/-- Boundedness of the product set `boxProd S X`. -/
theorem isBounded_boxProd {ι κ : Type*} [Finite ι] [Finite κ]
    {S : Set (EuclideanSpace ℝ ι)} {X : Set (EuclideanSpace ℝ κ)}
    (hS : Bornology.IsBounded S) (hX : Bornology.IsBounded X) :
    Bornology.IsBounded (boxProd S X) := by
  let _ := Fintype.ofFinite ι
  let _ := Fintype.ofFinite κ
  rcases S.eq_empty_or_nonempty with rfl | ⟨s₀, _⟩
  · have hemp : boxProd (∅ : Set (EuclideanSpace ℝ ι)) X = ∅ := by
      ext z
      simp [mem_boxProd]
    rw [hemp]
    exact Bornology.isBounded_empty
  · rcases X.eq_empty_or_nonempty with rfl | ⟨x₀, _⟩
    · have hemp : boxProd S (∅ : Set (EuclideanSpace ℝ κ)) = ∅ := by
        ext z
        simp [mem_boxProd]
      rw [hemp]
      exact Bornology.isBounded_empty
    · obtain ⟨R₁, hR₁⟩ := hS.subset_closedBall s₀
      obtain ⟨R₂, hR₂⟩ := hX.subset_closedBall x₀
      refine (Metric.isBounded_closedBall (x := pairSum s₀ x₀)
        (r := Real.sqrt (max R₁ 0 ^ 2 + max R₂ 0 ^ 2))).subset fun z hz ↦ ?_
      rw [mem_boxProd] at hz
      have h1 : dist s₀ (fstSum z) ≤ max R₁ 0 := by
        rw [dist_comm]
        exact (Metric.mem_closedBall.mp (hR₁ hz.1)).trans (le_max_left R₁ 0)
      have h2 : dist x₀ (sndSum z) ≤ max R₂ 0 := by
        rw [dist_comm]
        exact (Metric.mem_closedBall.mp (hR₂ hz.2)).trans (le_max_left R₂ 0)
      have hsq : dist z (pairSum s₀ x₀) ^ 2 ≤ max R₁ 0 ^ 2 + max R₂ 0 ^ 2 := by
        rw [dist_comm, ← pairSum_fst_snd z, dist_sq_pairSum]
        exact add_le_add (pow_le_pow_left₀ dist_nonneg h1 2) (pow_le_pow_left₀ dist_nonneg h2 2)
      rw [Metric.mem_closedBall]
      exact Real.le_sqrt_of_sq_le hsq

/-- Embedding of `EuclideanSpace ℝ ι × EuclideanSpace ℝ κ` into `EuclideanSpace ℝ (ι ⊕ κ)` via
`pairSum`. -/
def pairSumEmb (ι κ : Type*) :
    EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↪ EuclideanSpace ℝ (ι ⊕ κ) where
  toFun p := pairSum p.1 p.2
  inj' p₁ p₂ h := Prod.ext (by simpa using congrArg fstSum h)
    (by simpa using congrArg sndSum h)

/-- Evaluation of `pairSumEmb`. -/
@[simp]
theorem pairSumEmb_apply {ι κ : Type*} (p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) :
    pairSumEmb ι κ p = pairSum p.1 p.2 := by
  rfl

/-- Finite Cartesian product `Sfit × Xfit` inside `EuclideanSpace ℝ (ι ⊕ κ)`. -/
def prodFinset {ι κ : Type*} (Sfit : Finset (EuclideanSpace ℝ ι))
    (Xfit : Finset (EuclideanSpace ℝ κ)) : Finset (EuclideanSpace ℝ (ι ⊕ κ)) :=
  (Sfit ×ˢ Xfit).map (pairSumEmb ι κ)

/-- Definitional unfolding of `prodFinset`. -/
theorem prodFinset_def {ι κ : Type*} (Sfit : Finset (EuclideanSpace ℝ ι))
    (Xfit : Finset (EuclideanSpace ℝ κ)) :
    prodFinset Sfit Xfit = (Sfit ×ˢ Xfit).map (pairSumEmb ι κ) := by
  rfl

/-- Coercion of `prodFinset Sfit Xfit` to a set equals `boxProd`. -/
@[simp]
theorem coe_prodFinset {ι κ : Type*} (Sfit : Finset (EuclideanSpace ℝ ι))
    (Xfit : Finset (EuclideanSpace ℝ κ)) :
    (prodFinset Sfit Xfit : Set (EuclideanSpace ℝ (ι ⊕ κ))) =
      boxProd (Sfit : Set (EuclideanSpace ℝ ι)) (Xfit : Set (EuclideanSpace ℝ κ)) := by
  ext z
  simp only [prodFinset_def, Finset.coe_map, Finset.coe_product, Set.mem_image,
    Set.mem_prod, Finset.mem_coe, pairSumEmb_apply, mem_boxProd]
  constructor
  · rintro ⟨⟨s, x⟩, ⟨hs, hx⟩, rfl⟩
    simpa using ⟨hs, hx⟩
  · rintro ⟨hs, hx⟩
    exact ⟨⟨fstSum z, sndSum z⟩, ⟨hs, hx⟩, pairSum_fst_snd z⟩

/-- Image-based finite product equals `boxProd`. -/
theorem image_pairSum_eq_boxProd {ι κ : Type*} [DecidableEq (EuclideanSpace ℝ (ι ⊕ κ))]
    (Sfit : Finset (EuclideanSpace ℝ ι)) (Xfit : Finset (EuclideanSpace ℝ κ)) :
    ((Sfit ×ˢ Xfit).image (fun p ↦ pairSum p.1 p.2) :
        Set (EuclideanSpace ℝ (ι ⊕ κ))) =
      boxProd (Sfit : Set (EuclideanSpace ℝ ι)) (Xfit : Set (EuclideanSpace ℝ κ)) := by
  ext z
  simp only [Finset.coe_image, Finset.coe_product, Set.mem_image, Set.mem_prod,
    Finset.mem_coe, mem_boxProd]
  constructor
  · rintro ⟨⟨s, x⟩, ⟨hs, hx⟩, rfl⟩
    simpa using ⟨hs, hx⟩
  · rintro ⟨hs, hx⟩
    exact ⟨⟨fstSum z, sndSum z⟩, ⟨hs, hx⟩, pairSum_fst_snd z⟩

/-- Squared point-to-set distance decomposes orthogonally over `boxProd`. -/
theorem infDist_boxProd_sq {ι κ : Type*} [Fintype ι] [Fintype κ]
    {Sfit : Set (EuclideanSpace ℝ ι)} {Xfit : Set (EuclideanSpace ℝ κ)}
    (hS : Sfit.Nonempty) (hX : Xfit.Nonempty)
    (s : EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ κ) :
    Metric.infDist (pairSum s x) (boxProd Sfit Xfit) ^ 2 =
      Metric.infDist s Sfit ^ 2 + Metric.infDist x Xfit ^ 2 := by
  have ⟨s₀, hs₀⟩ := hS
  have ⟨x₀, hx₀⟩ := hX
  have hSX : (boxProd Sfit Xfit).Nonempty := ⟨pairSum s₀ x₀, pairSum_mem_boxProd.mpr ⟨hs₀, hx₀⟩⟩
  refine le_antisymm ?_ ?_
  · have h_all_x : ∀ x' ∈ Xfit,
        Metric.infDist (pairSum s x) (boxProd Sfit Xfit) ^ 2 - dist x x' ^ 2 ≤
          Metric.infDist s Sfit ^ 2 := by
      intro x' hx'
      by_cases hneg : Metric.infDist (pairSum s x) (boxProd Sfit Xfit) ^ 2 - dist x x' ^ 2 ≤ 0
      · exact hneg.trans (sq_nonneg _)
      · have hpos : 0 < Metric.infDist (pairSum s x) (boxProd Sfit Xfit) ^ 2 - dist x x' ^ 2 :=
          lt_of_not_ge hneg
        have hle_s : Real.sqrt (Metric.infDist (pairSum s x) (boxProd Sfit Xfit) ^ 2 -
            dist x x' ^ 2) ≤ Metric.infDist s Sfit := by
          refine (Metric.le_infDist hS).mpr fun s' hs' ↦ ?_
          have hmem : pairSum s' x' ∈ boxProd Sfit Xfit := pairSum_mem_boxProd.mpr ⟨hs', hx'⟩
          have hinf : Metric.infDist (pairSum s x) (boxProd Sfit Xfit) ≤
              dist (pairSum s x) (pairSum s' x') := Metric.infDist_le_dist_of_mem hmem
          have hsq : Metric.infDist (pairSum s x) (boxProd Sfit Xfit) ^ 2 ≤
              dist s s' ^ 2 + dist x x' ^ 2 := by
            rw [← dist_sq_pairSum]
            exact pow_le_pow_left₀ Metric.infDist_nonneg hinf 2
          exact Real.sqrt_le_iff.mpr ⟨dist_nonneg, by linarith⟩
        have hsq' := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle_s 2
        rwa [Real.sq_sqrt hpos.le] at hsq'
    by_cases hneg2 : Metric.infDist (pairSum s x) (boxProd Sfit Xfit) ^ 2 -
        Metric.infDist s Sfit ^ 2 ≤ 0
    · linarith [sq_nonneg (Metric.infDist x Xfit)]
    · have hpos2 : 0 < Metric.infDist (pairSum s x) (boxProd Sfit Xfit) ^ 2 -
          Metric.infDist s Sfit ^ 2 := lt_of_not_ge hneg2
      have hle_x : Real.sqrt (Metric.infDist (pairSum s x) (boxProd Sfit Xfit) ^ 2 -
          Metric.infDist s Sfit ^ 2) ≤ Metric.infDist x Xfit := by
        refine (Metric.le_infDist hX).mpr fun x' hx' ↦ ?_
        have hx'_sq := h_all_x x' hx'
        exact Real.sqrt_le_iff.mpr ⟨dist_nonneg, by linarith⟩
      have hsq'' := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle_x 2
      rw [Real.sq_sqrt hpos2.le] at hsq''
      linarith
  · have hrt : Real.sqrt (Metric.infDist s Sfit ^ 2 + Metric.infDist x Xfit ^ 2) ≤
        Metric.infDist (pairSum s x) (boxProd Sfit Xfit) := by
      refine (Metric.le_infDist hSX).mpr fun z hz ↦ ?_
      rw [mem_boxProd] at hz
      have hs_le : Metric.infDist s Sfit ≤ dist s (fstSum z) :=
        Metric.infDist_le_dist_of_mem hz.1
      have hx_le : Metric.infDist x Xfit ≤ dist x (sndSum z) :=
        Metric.infDist_le_dist_of_mem hz.2
      have hsq : Metric.infDist s Sfit ^ 2 + Metric.infDist x Xfit ^ 2 ≤
          dist (pairSum s x) z ^ 2 := by
        calc
          Metric.infDist s Sfit ^ 2 + Metric.infDist x Xfit ^ 2
            ≤ dist s (fstSum z) ^ 2 + dist x (sndSum z) ^ 2 :=
              add_le_add (pow_le_pow_left₀ Metric.infDist_nonneg hs_le 2)
                (pow_le_pow_left₀ Metric.infDist_nonneg hx_le 2)
          _ = dist (pairSum s x) (pairSum (fstSum z) (sndSum z)) ^ 2 :=
              (dist_sq_pairSum s (fstSum z) x (sndSum z)).symm
          _ = dist (pairSum s x) z ^ 2 := by rw [pairSum_fst_snd]
      exact Real.sqrt_le_iff.mpr ⟨dist_nonneg, hsq⟩
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hrt 2
    rwa [Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))] at hsq

/-- Squared fill distance over a product domain equals the sum of squared marginal fill
distances. -/
theorem fillDistance_boxProd_sq {ι κ : Type*} [Fintype ι] [Fintype κ]
    {Sfit S : Set (EuclideanSpace ℝ ι)} {Xfit X : Set (EuclideanSpace ℝ κ)}
    (hSfit : Sfit.Nonempty) (hXfit : Xfit.Nonempty)
    (hS : S.Nonempty) (hS_bdd : Bornology.IsBounded S)
    (hX : X.Nonempty) (hX_bdd : Bornology.IsBounded X) :
    Metric.fillDistance (boxProd Sfit Xfit) (boxProd S X) ^ 2 =
      Metric.fillDistance Sfit S ^ 2 + Metric.fillDistance Xfit X ^ 2 := by
  have ⟨s₀, hs₀⟩ := hS
  have ⟨x₀, hx₀⟩ := hX
  have hSX_ne : (boxProd S X).Nonempty := ⟨pairSum s₀ x₀, pairSum_mem_boxProd.mpr ⟨hs₀, hx₀⟩⟩
  have hSX_bdd : Bornology.IsBounded (boxProd S X) := isBounded_boxProd hS_bdd hX_bdd
  refine le_antisymm ?_ ?_
  · have hle : Metric.fillDistance (boxProd Sfit Xfit) (boxProd S X) ≤
        Real.sqrt (Metric.fillDistance Sfit S ^ 2 + Metric.fillDistance Xfit X ^ 2) := by
      refine (Metric.fillDistance_le_iff hSX_ne hSX_bdd).mpr fun z hz ↦ ?_
      rw [mem_boxProd] at hz
      have hs_le : Metric.infDist (fstSum z) Sfit ≤ Metric.fillDistance Sfit S :=
        Metric.le_fillDistance_of_mem hS_bdd hz.1
      have hx_le : Metric.infDist (sndSum z) Xfit ≤ Metric.fillDistance Xfit X :=
        Metric.le_fillDistance_of_mem hX_bdd hz.2
      have hsq : Metric.infDist z (boxProd Sfit Xfit) ^ 2 ≤
          Metric.fillDistance Sfit S ^ 2 + Metric.fillDistance Xfit X ^ 2 := by
        calc
          Metric.infDist z (boxProd Sfit Xfit) ^ 2
            = Metric.infDist (pairSum (fstSum z) (sndSum z)) (boxProd Sfit Xfit) ^ 2 := by
              rw [pairSum_fst_snd]
          _ = Metric.infDist (fstSum z) Sfit ^ 2 + Metric.infDist (sndSum z) Xfit ^ 2 :=
              infDist_boxProd_sq hSfit hXfit (fstSum z) (sndSum z)
          _ ≤ Metric.fillDistance Sfit S ^ 2 + Metric.fillDistance Xfit X ^ 2 :=
              add_le_add (pow_le_pow_left₀ Metric.infDist_nonneg hs_le 2)
                (pow_le_pow_left₀ Metric.infDist_nonneg hx_le 2)
      exact Real.le_sqrt_of_sq_le hsq
    have hsq := pow_le_pow_left₀ (Metric.fillDistance_nonneg _ _) hle 2
    rwa [Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))] at hsq
  · have hpt : ∀ s ∈ S, ∀ x ∈ X,
        Metric.infDist s Sfit ^ 2 + Metric.infDist x Xfit ^ 2 ≤
          Metric.fillDistance (boxProd Sfit Xfit) (boxProd S X) ^ 2 := by
      intro s hs x hx
      have hmem : pairSum s x ∈ boxProd S X := pairSum_mem_boxProd.mpr ⟨hs, hx⟩
      have hle := Metric.le_fillDistance_of_mem (X := boxProd Sfit Xfit) hSX_bdd hmem
      rw [← infDist_boxProd_sq hSfit hXfit s x]
      exact pow_le_pow_left₀ Metric.infDist_nonneg hle 2
    have h_all_x : ∀ x ∈ X,
        Metric.fillDistance Sfit S ^ 2 ≤
          Metric.fillDistance (boxProd Sfit Xfit) (boxProd S X) ^ 2 -
            Metric.infDist x Xfit ^ 2 := by
      intro x hx
      have hnn : 0 ≤ Metric.fillDistance (boxProd Sfit Xfit) (boxProd S X) ^ 2 -
          Metric.infDist x Xfit ^ 2 := by
        linarith [hpt s₀ hs₀ x hx, sq_nonneg (Metric.infDist s₀ Sfit)]
      have hle_s : Metric.fillDistance Sfit S ≤
          Real.sqrt (Metric.fillDistance (boxProd Sfit Xfit) (boxProd S X) ^ 2 -
            Metric.infDist x Xfit ^ 2) := by
        refine (Metric.fillDistance_le_iff hS hS_bdd).mpr fun s hs ↦ ?_
        exact Real.le_sqrt_of_sq_le (by linarith [hpt s hs x hx])
      have hsq := pow_le_pow_left₀ (Metric.fillDistance_nonneg _ _) hle_s 2
      rwa [Real.sq_sqrt hnn] at hsq
    have hnn2 : 0 ≤ Metric.fillDistance (boxProd Sfit Xfit) (boxProd S X) ^ 2 -
        Metric.fillDistance Sfit S ^ 2 := by
      linarith [h_all_x x₀ hx₀, sq_nonneg (Metric.infDist x₀ Xfit)]
    have hle_x : Metric.fillDistance Xfit X ≤
        Real.sqrt (Metric.fillDistance (boxProd Sfit Xfit) (boxProd S X) ^ 2 -
          Metric.fillDistance Sfit S ^ 2) := by
      refine (Metric.fillDistance_le_iff hX hX_bdd).mpr fun x hx ↦ ?_
      exact Real.le_sqrt_of_sq_le (by linarith [h_all_x x hx])
    have hsq := pow_le_pow_left₀ (Metric.fillDistance_nonneg _ _) hle_x 2
    rw [Real.sq_sqrt hnn2] at hsq
    linarith

end ProductFillDistance

/-! ### 2. Unit Hypercube Volume and Sub-Hypercube Covering -/

section SubCubeCovering

/-- Lebesgue measure of a coordinate box `boxSet l u` in `EuclideanSpace ℝ ι`. -/
theorem volume_boxSet {ι : Type*} [Fintype ι] (l u : ι → ℝ) :
    volume (boxSet l u) = ∏ i : ι, ENNReal.ofReal (u i - l i) := by
  have hpre : boxSet l u = (@WithLp.ofLp 2 (ι → ℝ)) ⁻¹' Set.Icc l u := by
    ext x
    simp [mem_boxSet, Set.mem_Icc, Pi.le_def, forall_and]
  rw [hpre, (PiLp.volume_preserving_ofLp ι).measure_preimage measurableSet_Icc.nullMeasurableSet]
  exact Real.volume_Icc_pi

/-- The unit hypercube `[0, 1]^d` in `EuclideanSpace ℝ (Fin d)` has Lebesgue volume `1`. -/
theorem volume_unitBox (d : ℕ) :
    volume (unitBox (Fin d)) = 1 := by
  rw [unitBox_def, volume_boxSet]
  simp

/-- Equal sub-hypercube cell indexed by `m : Fin d → Fin J` inside `[0, 1]^d`. -/
def subCube (d J : ℕ) (m : Fin d → Fin J) : Set (EuclideanSpace ℝ (Fin d)) :=
  boxSet (fun i ↦ (m i : ℝ) / J) (fun i ↦ ((m i : ℝ) + 1) / J)

/-- Definitional unfolding of `subCube`. -/
theorem subCube_def (d J : ℕ) (m : Fin d → Fin J) :
    subCube d J m = boxSet (fun i ↦ (m i : ℝ) / J) (fun i ↦ ((m i : ℝ) + 1) / J) := by
  rfl

/-- Membership characterization for `subCube`. -/
@[simp]
theorem mem_subCube {d J : ℕ} {m : Fin d → Fin J} {s : EuclideanSpace ℝ (Fin d)} :
    s ∈ subCube d J m ↔ ∀ i : Fin d, s i ∈ Icc ((m i : ℝ) / J) (((m i : ℝ) + 1) / J) := by
  rw [subCube_def, mem_boxSet]

/-- Every sub-hypercube cell `subCube d J m` lies inside `unitBox (Fin d)`. -/
theorem subCube_subset_unitBox {d J : ℕ} {m : Fin d → Fin J} :
    subCube d J m ⊆ unitBox (Fin d) := by
  intro s hs
  rw [mem_unitBox]
  intro i
  have hsi := (mem_subCube.mp hs) i
  have hJ_pos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by
    intro h0
    have hlt := (m i).isLt
    omega))
  have hm_nonneg : (0 : ℝ) ≤ (m i : ℝ) := Nat.cast_nonneg _
  have hm_le : (m i : ℝ) + 1 ≤ (J : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (m i).isLt
  exact ⟨(div_nonneg hm_nonneg hJ_pos.le).trans hsi.1,
    hsi.2.trans ((div_le_one hJ_pos).mpr hm_le)⟩

/-- For `1 ≤ J`, every point of `unitBox (Fin d)` belongs to at least one `subCube d J m`. -/
theorem mem_unitBox_exists_subCube {d J : ℕ} (hJ : 1 ≤ J) {s : EuclideanSpace ℝ (Fin d)}
    (hs : s ∈ unitBox (Fin d)) :
    ∃ m : Fin d → Fin J, s ∈ subCube d J m := by
  rw [mem_unitBox] at hs
  have hJ_pos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr hJ
  have hcoord : ∀ i : Fin d, ∃ k : Fin J,
      s i ∈ Icc ((k : ℝ) / J) (((k : ℝ) + 1) / J) := by
    intro i
    have hsi := hs i
    have hmul_nn : 0 ≤ s i * J := mul_nonneg hsi.1 hJ_pos.le
    have hmul_le : s i * J ≤ J := by
      simpa using mul_le_mul_of_nonneg_right hsi.2 hJ_pos.le
    let n : ℕ := min (Nat.floor (s i * J)) (J - 1)
    have hn_lt : n < J := lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hJ zero_lt_one)
    refine ⟨⟨n, hn_lt⟩, ?_, ?_⟩
    · rw [div_le_iff₀ hJ_pos]
      have hn_le : (n : ℝ) ≤ (Nat.floor (s i * J) : ℝ) := by
        exact_mod_cast min_le_left (Nat.floor (s i * J)) (J - 1)
      exact hn_le.trans (Nat.floor_le hmul_nn)
    · rw [le_div_iff₀ hJ_pos]
      by_cases hfl : Nat.floor (s i * J) ≤ J - 1
      · have hn_eq : n = Nat.floor (s i * J) := min_eq_left hfl
        have hcast : ((⟨n, hn_lt⟩ : Fin J) : ℝ) = (Nat.floor (s i * J) : ℝ) := by
          simp [hn_eq]
        rw [hcast]
        exact (Nat.lt_floor_add_one (s i * J)).le
      · have hn_eq : n = J - 1 := min_eq_right (Nat.le_of_not_ge hfl)
        have hcast : ((⟨n, hn_lt⟩ : Fin J) : ℝ) + 1 = (J : ℝ) := by
          simp [hn_eq, Nat.cast_sub hJ]
        rw [hcast]
        exact hmul_le
  choose m hm using hcoord
  exact ⟨m, mem_subCube.mpr hm⟩

/-- Euclidean diameter of each sub-hypercube cell `subCube d J m` is at most `Real.sqrt d / J`. -/
theorem diam_subCube_le (d J : ℕ) (m : Fin d → Fin J) :
    Metric.diam (subCube d J m) ≤ Real.sqrt d / J := by
  rw [subCube_def]
  have h := diam_boxSet_le (ι := Fin d)
    (l := fun i ↦ (m i : ℝ) / J) (u := fun i ↦ ((m i : ℝ) + 1) / J)
  have hsum : (∑ i : Fin d, (((m i : ℝ) + 1) / J - (m i : ℝ) / J) ^ 2) =
      (d : ℝ) * (1 / (J : ℝ)) ^ 2 := by
    have hdiff : ∀ i : Fin d, ((m i : ℝ) + 1) / J - (m i : ℝ) / J = 1 / (J : ℝ) := fun i ↦ by
      rw [← sub_div, add_sub_cancel_left]
    simp_rw [hdiff, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  rw [hsum, Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (by positivity),
    mul_one_div] at h
  exact h

/-- Every sub-hypercube cell `subCube d J m` is measurable. -/
theorem measurableSet_subCube (d J : ℕ) (m : Fin d → Fin J) :
    MeasurableSet (subCube d J m) :=
  (isClosed_boxSet _ _).measurableSet

/-- Lebesgue volume of each sub-hypercube cell `subCube d J m` is `(1 / J) ^ d`. -/
theorem volume_subCube (d J : ℕ) (m : Fin d → Fin J) :
    volume (subCube d J m) = ENNReal.ofReal ((1 / (J : ℝ)) ^ d) := by
  rw [subCube_def, volume_boxSet]
  have hdiff : ∀ i : Fin d, ((m i : ℝ) + 1) / J - (m i : ℝ) / J = 1 / (J : ℝ) := fun i ↦ by
    rw [← sub_div, add_sub_cancel_left]
  simp_rw [hdiff, Finset.prod_const, Finset.card_fin]
  rw [← ENNReal.ofReal_pow (by positivity)]

/-- If every sub-hypercube cell of `unitBox (Fin d)` intersects `Sfit`, then the fill distance
of `Sfit` in `unitBox (Fin d)` is at most `Real.sqrt d / J`. -/
theorem fillDistance_unitBox_le_of_all_subCubes_hit {d J : ℕ} (hJ : 1 ≤ J)
    {Sfit : Set (EuclideanSpace ℝ (Fin d))}
    (hhit : ∀ m : Fin d → Fin J, (Sfit ∩ subCube d J m).Nonempty) :
    Metric.fillDistance Sfit (unitBox (Fin d)) ≤ Real.sqrt d / J := by
  refine (Metric.fillDistance_le_iff (unitBox_nonempty (Fin d)) isBounded_unitBox).mpr
    fun s hs ↦ ?_
  obtain ⟨m, hsm⟩ := mem_unitBox_exists_subCube hJ hs
  obtain ⟨y, hyS, hym⟩ := hhit m
  have hinf : Metric.infDist s Sfit ≤ dist s y := Metric.infDist_le_dist_of_mem hyS
  have hdiam : dist s y ≤ Metric.diam (subCube d J m) :=
    Metric.dist_le_diam_of_mem (isBounded_boxSet _ _) hsm hym
  exact hinf.trans (hdiam.trans (diam_subCube_le d J m))

end SubCubeCovering

/-! ### 3. Resolution Threshold, Failure Bound, and Coverage Union Bound -/

section CoverageUnionBound

/-- Sub-hypercube grid resolution `J_ω = ⌈√d / √(h_ω^2 - h_X^2)⌉`. -/
def jOmega (d : ℕ) (hOmega hX : ℝ) : ℕ :=
  Nat.ceil (Real.sqrt d / Real.sqrt (hOmega ^ 2 - hX ^ 2))

/-- Definitional unfolding of `jOmega`. -/
theorem jOmega_def (d : ℕ) (hOmega hX : ℝ) :
    jOmega d hOmega hX = Nat.ceil (Real.sqrt d / Real.sqrt (hOmega ^ 2 - hX ^ 2)) := by
  rfl

/-- Finite-sample failure probability bound
`δ(ω, N_s) = min 1 (J_ω^d * (1 - J_ω^{-d})^{N_s})`. -/
def deltaBound (d Ns : ℕ) (hOmega hX : ℝ) : ℝ :=
  min 1 ((jOmega d hOmega hX : ℝ) ^ d * (1 - 1 / ((jOmega d hOmega hX : ℝ) ^ d)) ^ Ns)

/-- Definitional unfolding of `deltaBound`. -/
theorem deltaBound_def (d Ns : ℕ) (hOmega hX : ℝ) :
    deltaBound d Ns hOmega hX =
      min 1 ((jOmega d hOmega hX : ℝ) ^ d * (1 - 1 / ((jOmega d hOmega hX : ℝ) ^ d)) ^ Ns) := by
  rfl

/-- Positivity `1 ≤ jOmega d hOmega hX` whenever `1 ≤ d` and `0 ≤ hX < hOmega`. -/
theorem one_le_jOmega {d : ℕ} {hOmega hX : ℝ} (hd : 1 ≤ d) (hhX : 0 ≤ hX)
    (hlt : hX < hOmega) :
    1 ≤ jOmega d hOmega hX := by
  rw [jOmega_def]
  have hd_pos : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  have hdiff_pos : 0 < hOmega ^ 2 - hX ^ 2 := by nlinarith
  have hden_pos : 0 < Real.sqrt (hOmega ^ 2 - hX ^ 2) := Real.sqrt_pos.mpr hdiff_pos
  exact Nat.one_le_ceil_iff.mpr (div_pos hd_pos hden_pos)

/-- Grid-spacing inequality `√d / J_ω ≤ √(h_ω^2 - h_X^2)` when `1 ≤ d` and `0 ≤ hX < hOmega`. -/
theorem sqrt_div_jOmega_le {d : ℕ} {hOmega hX : ℝ} (hd : 1 ≤ d) (hhX : 0 ≤ hX)
    (hlt : hX < hOmega) :
    Real.sqrt d / (jOmega d hOmega hX : ℝ) ≤ Real.sqrt (hOmega ^ 2 - hX ^ 2) := by
  have hJ_pos : (0 : ℝ) < (jOmega d hOmega hX : ℝ) :=
    Nat.cast_pos.mpr (one_le_jOmega hd hhX hlt)
  have hdiff_pos : 0 < hOmega ^ 2 - hX ^ 2 := by nlinarith
  have hden_pos : 0 < Real.sqrt (hOmega ^ 2 - hX ^ 2) := Real.sqrt_pos.mpr hdiff_pos
  have hceil : Real.sqrt d / Real.sqrt (hOmega ^ 2 - hX ^ 2) ≤ (jOmega d hOmega hX : ℝ) := by
    rw [jOmega_def]
    exact Nat.le_ceil _
  rw [div_le_iff₀ hJ_pos, mul_comm]
  exact (div_le_iff₀ hden_pos).mp hceil

/-- Union bound for the coverage failure probability of `Ns` i.i.d. uniform samples on `unitBox`. -/
theorem coverage_failure_prob_le (d J Ns : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S_iid : Fin Ns → Ω → EuclideanSpace ℝ (Fin d)}
    (hind : ProbabilityTheory.iIndepFun S_iid P)
    (hlaw : ∀ r : Fin Ns, ProbabilityTheory.HasLaw (S_iid r)
      (volume.restrict (unitBox (Fin d))) P) :
    P.real {ξ | ∃ m : Fin d → Fin J, ∀ r : Fin Ns, S_iid r ξ ∉ subCube d J m} ≤
      (J : ℝ) ^ d * (1 - 1 / (J : ℝ) ^ d) ^ Ns := by
  let μ₀ : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict (unitBox (Fin d))
  have hμ₀_prob : IsProbabilityMeasure μ₀ := ⟨by simp [μ₀, volume_unitBox]⟩
  have hpi : ProbabilityTheory.HasLaw (fun ξ (r : Fin Ns) ↦ S_iid r ξ)
      (Measure.pi (fun _ : Fin Ns ↦ μ₀)) P :=
    hind.hasLaw_pi hlaw
  have hcell_prob : ∀ m : Fin d → Fin J,
      P.real {ξ | ∀ r : Fin Ns, S_iid r ξ ∉ subCube d J m} =
        (1 - 1 / (J : ℝ) ^ d) ^ Ns := by
    intro m
    let A : Set (EuclideanSpace ℝ (Fin d)) := (subCube d J m)ᶜ
    have hA_meas : MeasurableSet A := (measurableSet_subCube d J m).compl
    have hpi_meas : MeasurableSet (Set.univ.pi fun _ : Fin Ns ↦ A) :=
      MeasurableSet.univ_pi fun _ ↦ hA_meas
    have hset_eq : {ξ | ∀ r : Fin Ns, S_iid r ξ ∉ subCube d J m} =
        (fun ξ (r : Fin Ns) ↦ S_iid r ξ) ⁻¹' (Set.univ.pi fun _ : Fin Ns ↦ A) := by
      ext ξ
      simp [A]
    rw [hset_eq, ← map_measureReal_apply_of_aemeasurable hpi.aemeasurable hpi_meas,
      hpi.map_eq]
    have hvol_cube : μ₀.real (subCube d J m) = 1 / (J : ℝ) ^ d := by
      have hsub : μ₀ (subCube d J m) = ENNReal.ofReal ((1 / (J : ℝ)) ^ d) := by
        rw [Measure.restrict_apply (measurableSet_subCube d J m),
          inter_eq_left.mpr subCube_subset_unitBox, volume_subCube]
      rw [measureReal_def, hsub, ENNReal.toReal_ofReal (by positivity), one_div_pow]
    have hvol_A : μ₀.real A = 1 - 1 / (J : ℝ) ^ d := by
      have hμ₀_univ : μ₀.real Set.univ = 1 := by simp [measureReal_def]
      rw [show A = (subCube d J m)ᶜ from rfl,
        measureReal_compl (measurableSet_subCube d J m), hμ₀_univ, hvol_cube]
    have hpi_val : (Measure.pi (fun _ : Fin Ns ↦ μ₀)) (Set.univ.pi fun _ : Fin Ns ↦ A) =
        (μ₀ A) ^ Ns := by
      rw [Measure.pi_pi]
      simp
    rw [measureReal_def, hpi_val, ENNReal.toReal_pow, ← measureReal_def, hvol_A]
  have hunion_eq : {ξ | ∃ m : Fin d → Fin J, ∀ r : Fin Ns, S_iid r ξ ∉ subCube d J m} =
      ⋃ m : Fin d → Fin J, {ξ | ∀ r : Fin Ns, S_iid r ξ ∉ subCube d J m} := by
    ext ξ
    simp
  rw [hunion_eq]
  have hle : P.real (⋃ m : Fin d → Fin J, {ξ | ∀ r : Fin Ns, S_iid r ξ ∉ subCube d J m}) ≤
      ∑ m : Fin d → Fin J, P.real {ξ | ∀ r : Fin Ns, S_iid r ξ ∉ subCube d J m} :=
    measureReal_iUnion_fintype_le (μ := P) _
  refine hle.trans_eq ?_
  simp_rw [hcell_prob, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]

end CoverageUnionBound

/-! ### 4. Probabilistic Validity of Formulation 2 -/

section ProbabilisticValidity

/-- Finite-sample probabilistic validity bound for Formulation 2 under the geometric acceptance
condition and i.i.d. uniform coupling-space sampling. -/
theorem probabilistic_formulation_two_validity {ds Ns : ℕ} {κ : Type*} [Fintype κ]
    {L H : ℝ} {f : EuclideanSpace ℝ (Fin ds ⊕ κ) → ℝ}
    {g : EuclideanSpace ℝ (Fin ds ⊕ κ) → EuclideanSpace ℝ (Fin ds ⊕ κ)}
    {X : Set (EuclideanSpace ℝ κ)} {Xfit : Finset (EuclideanSpace ℝ κ)}
    (hL_pos : 0 < L)
    (hX_conv : Convex ℝ X) (hX_bdd : Bornology.IsBounded X) (hX_ne : X.Nonempty)
    (hXfit_ne : Xfit.Nonempty) (hXfit_sub : (Xfit : Set (EuclideanSpace ℝ κ)) ⊆ X)
    (hf : HasLipschitzGradOn L f g (boxProd (unitBox (Fin ds)) X))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {S_iid : Fin Ns → Ω → EuclideanSpace ℝ (Fin ds)}
    (hind : ProbabilityTheory.iIndepFun S_iid P)
    (hlaw : ∀ r : Fin Ns, ProbabilityTheory.HasLaw (S_iid r)
      (volume.restrict (unitBox (Fin ds))) P)
    (Sfit : Ω → Finset (EuclideanSpace ℝ (Fin ds)))
    (Zfit : Ω → Finset (EuclideanSpace ℝ (Fin ds ⊕ κ)))
    (hZfit : ∀ ξ : Ω, (Zfit ξ : Set (EuclideanSpace ℝ (Fin ds ⊕ κ))) =
      boxProd (Sfit ξ : Set (EuclideanSpace ℝ (Fin ds))) (Xfit : Set (EuclideanSpace ℝ κ)))
    (m : Ω → SeparableQuadModel (Fin ds ⊕ κ))
    (neighbors : Ω → EuclideanSpace ℝ (Fin ds ⊕ κ) → Finset (EuclideanSpace ℝ (Fin ds ⊕ κ)))
    (h_iid_mem : ∀ ξ : Ω,
      Set.range (fun r ↦ S_iid r ξ) ⊆ (Sfit ξ : Set (EuclideanSpace ℝ (Fin ds))))
    (hSfit_sub : ∀ ξ : Ω, (Sfit ξ : Set (EuclideanSpace ℝ (Fin ds))) ⊆ unitBox (Fin ds))
    (hm_bound : ∀ ξ : Ω, L + (m ξ).hessianOpNorm ≤ H)
    (hm_under : ∀ ξ : Ω, UnderestimatesOn (m ξ).eval f (Zfit ξ : Set _))
    (hN_mem : ∀ ξ : Ω, ∀ zi ∈ Zfit ξ, ∀ zj ∈ neighbors ξ zi,
      zj ∈ boxProd (unitBox (Fin ds)) X)
    {Γ₀ ρ ω : ℝ} (hρ : Γ₀ ≤ ρ)
    (hhX : Metric.fillDistance (Xfit : Set (EuclideanSpace ℝ κ)) X < hOmega H Γ₀ ω) :
    P.real {ξ |
      GeomAccepted Γ₀ (Metric.fillDistance (Zfit ξ : Set _) (boxProd (unitBox (Fin ds)) X))
        (Zfit ξ) (neighbors ξ) ∧
      ∃ z ∈ boxProd (unitBox (Fin ds)) X,
        formulationTwoLB (m ξ)
          (safetyFactor ρ
            (rawResidualSlope (residual f (m ξ).eval) (Zfit ξ) (neighbors ξ)) ω)
          (Zfit ξ) (boxProd (unitBox (Fin ds)) X) z > f z} ≤
      deltaBound ds Ns (hOmega H Γ₀ ω)
        (Metric.fillDistance (Xfit : Set (EuclideanSpace ℝ κ)) X) := by
  let Z : Set (EuclideanSpace ℝ (Fin ds ⊕ κ)) := boxProd (unitBox (Fin ds)) X
  let hX : ℝ := Metric.fillDistance (Xfit : Set (EuclideanSpace ℝ κ)) X
  let hω : ℝ := hOmega H Γ₀ ω
  let J : ℕ := jOmega ds hω hX
  have hhX_nn : 0 ≤ hX := Metric.fillDistance_nonneg _ _
  have hω_pos : 0 < hω := hhX_nn.trans_lt hhX
  have hP_univ : P.real Set.univ = 1 := by simp [measureReal_def]
  have hprob_le_one : P.real {ξ |
      GeomAccepted Γ₀ (Metric.fillDistance (Zfit ξ : Set _) Z) (Zfit ξ) (neighbors ξ) ∧
      ∃ z ∈ Z, formulationTwoLB (m ξ)
        (safetyFactor ρ (rawResidualSlope (residual f (m ξ).eval) (Zfit ξ) (neighbors ξ)) ω)
        (Zfit ξ) Z z > f z} ≤ 1 :=
    (measureReal_mono (subset_univ _)).trans_eq hP_univ
  rw [deltaBound_def]
  refine le_min hprob_le_one ?_
  cases Ns with
  | zero =>
    have hpow_ge : 1 ≤ (J : ℝ) ^ ds := by
      rcases eq_or_ne ds 0 with rfl | hds0
      · simp
      · exact one_le_pow₀
          (by exact_mod_cast one_le_jOmega (Nat.pos_of_ne_zero hds0) hhX_nn hhX)
    simp only [pow_zero, mul_one]
    exact hprob_le_one.trans hpow_ge
  | succ n =>
    have hZ_conv : Convex ℝ Z := convex_boxProd convex_unitBox hX_conv
    have hZ_bdd : Bornology.IsBounded Z := isBounded_boxProd isBounded_unitBox hX_bdd
    have hvalid_of_fill_lt : ∀ ξ : Ω,
        GeomAccepted Γ₀ (Metric.fillDistance (Zfit ξ : Set _) Z) (Zfit ξ) (neighbors ξ) →
        (∃ z ∈ Z, formulationTwoLB (m ξ)
          (safetyFactor ρ (rawResidualSlope (residual f (m ξ).eval) (Zfit ξ) (neighbors ξ)) ω)
          (Zfit ξ) Z z > f z) →
        (Sfit ξ).Nonempty →
        hω < Metric.fillDistance (Zfit ξ : Set _) Z := by
      intro ξ hG ⟨z, hzZ, hzgt⟩ hSfit_ne
      have hZfit_ne : (Zfit ξ).Nonempty := by
        obtain ⟨s₀, hs₀⟩ := hSfit_ne
        obtain ⟨x₀, hx₀⟩ := hXfit_ne
        have hmem : pairSum s₀ x₀ ∈ (Zfit ξ : Set (EuclideanSpace ℝ (Fin ds ⊕ κ))) := by
          rw [hZfit ξ]
          exact pairSum_mem_boxProd.mpr ⟨hs₀, hx₀⟩
        exact ⟨pairSum s₀ x₀, Finset.mem_coe.mp hmem⟩
      have hZfit_sub : (Zfit ξ : Set (EuclideanSpace ℝ (Fin ds ⊕ κ))) ⊆ Z := by
        intro w hw
        rw [hZfit ξ, mem_boxProd] at hw
        exact mem_boxProd.mpr ⟨hSfit_sub ξ hw.1, hXfit_sub hw.2⟩
      have hm_pos : 0 < L + (m ξ).hessianOpNorm :=
        add_pos_of_pos_of_nonneg hL_pos (m ξ).hessianOpNorm_nonneg
      have hH_pos : 0 < H := hm_pos.trans_le (hm_bound ξ)
      have hden_pos : 0 < Γ₀ ^ 2 + 1 := by positivity
      have h2ω_nn : 0 ≤ 2 * ω := by
        have hdiv : 0 < 2 * ω / (H * (Γ₀ ^ 2 + 1)) := by
          simpa [hω, hOmega_def] using hω_pos
        exact (div_pos_iff_of_pos_right (mul_pos hH_pos hden_pos)).mp hdiv |>.le
      have hω_le_m : hω ≤ hOmega (L + (m ξ).hessianOpNorm) Γ₀ ω := by
        simp only [hω, hOmega_def]
        exact div_le_div_of_nonneg_left h2ω_nn (mul_pos hm_pos hden_pos)
          (mul_le_mul_of_nonneg_right (hm_bound ξ) hden_pos.le)
      by_contra hle
      have hle' := (not_lt.mp hle).trans hω_le_m
      have hvalid := sufficient_fill_distance_valid hL_pos hZ_conv hZ_bdd hf hZfit_ne
        hZfit_sub (hm_under ξ) (hN_mem ξ) hG hρ hle' z hzZ
      linarith
    rcases eq_or_ne ds 0 with rfl | hds0
    · have hempty : {ξ |
          GeomAccepted Γ₀ (Metric.fillDistance (Zfit ξ : Set _) Z) (Zfit ξ) (neighbors ξ) ∧
          ∃ z ∈ Z, formulationTwoLB (m ξ)
            (safetyFactor ρ (rawResidualSlope (residual f (m ξ).eval) (Zfit ξ) (neighbors ξ)) ω)
            (Zfit ξ) Z z > f z} = ∅ := by
        ext ξ
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hG hex
        have hSfit_ne : (Sfit ξ).Nonempty := ⟨S_iid 0 ξ, h_iid_mem ξ ⟨0, rfl⟩⟩
        have hfill_gt := hvalid_of_fill_lt ξ hG hex hSfit_ne
        have hfillS_zero : Metric.fillDistance (Sfit ξ : Set _) (unitBox (Fin 0)) = 0 := by
          refine le_antisymm ?_ (Metric.fillDistance_nonneg _ _)
          refine (Metric.fillDistance_le_iff (unitBox_nonempty (Fin 0)) isBounded_unitBox).mpr ?_
          intro s _
          have hs_eq : s = S_iid 0 ξ := Subsingleton.elim s (S_iid 0 ξ)
          rw [hs_eq]
          exact (Metric.infDist_zero_of_mem (h_iid_mem ξ ⟨0, rfl⟩)).le
        have hprod_sq : Metric.fillDistance (Zfit ξ : Set _) Z ^ 2 =
            Metric.fillDistance (Sfit ξ : Set _) (unitBox (Fin 0)) ^ 2 + hX ^ 2 := by
          rw [hZfit ξ]
          exact fillDistance_boxProd_sq hSfit_ne hXfit_ne (unitBox_nonempty (Fin 0))
            isBounded_unitBox hX_ne hX_bdd
        rw [hfillS_zero, zero_pow two_ne_zero, zero_add] at hprod_sq
        have hfill_eq : Metric.fillDistance (Zfit ξ : Set _) Z = hX := by
          nlinarith [Metric.fillDistance_nonneg (Zfit ξ : Set _) Z]
        linarith
      rw [hempty, measureReal_empty]
      simp
    · have hds : 1 ≤ ds := Nat.pos_of_ne_zero hds0
      have hJ_ge : 1 ≤ J := one_le_jOmega hds hhX_nn hhX
      have hsub : {ξ |
          GeomAccepted Γ₀ (Metric.fillDistance (Zfit ξ : Set _) Z) (Zfit ξ) (neighbors ξ) ∧
          ∃ z ∈ Z, formulationTwoLB (m ξ)
            (safetyFactor ρ (rawResidualSlope (residual f (m ξ).eval) (Zfit ξ) (neighbors ξ)) ω)
            (Zfit ξ) Z z > f z} ⊆
          {ξ | ∃ cell : Fin ds → Fin J, ∀ r : Fin (n + 1), S_iid r ξ ∉ subCube ds J cell} := by
        intro ξ ⟨hG, z, hzZ, hzgt⟩
        have hSfit_ne : (Sfit ξ).Nonempty := ⟨S_iid 0 ξ, h_iid_mem ξ ⟨0, rfl⟩⟩
        have hfill_gt := hvalid_of_fill_lt ξ hG ⟨z, hzZ, hzgt⟩ hSfit_ne
        have hfill_sq_gt : hω ^ 2 < Metric.fillDistance (Zfit ξ : Set _) Z ^ 2 :=
          sq_lt_sq' (by linarith) hfill_gt
        have hprod_sq : Metric.fillDistance (Zfit ξ : Set _) Z ^ 2 =
            Metric.fillDistance (Sfit ξ : Set _) (unitBox (Fin ds)) ^ 2 + hX ^ 2 := by
          rw [hZfit ξ]
          exact fillDistance_boxProd_sq hSfit_ne hXfit_ne (unitBox_nonempty (Fin ds))
            isBounded_unitBox hX_ne hX_bdd
        have hS_sq_gt : hω ^ 2 - hX ^ 2 <
            Metric.fillDistance (Sfit ξ : Set _) (unitBox (Fin ds)) ^ 2 := by linarith
        have hS_gt_sqrt : Real.sqrt (hω ^ 2 - hX ^ 2) <
            Metric.fillDistance (Sfit ξ : Set _) (unitBox (Fin ds)) := by
          refine lt_of_pow_lt_pow_left₀ 2 (Metric.fillDistance_nonneg _ _) ?_
          rw [Real.sq_sqrt (by nlinarith)]
          exact hS_sq_gt
        have hS_gt_grid : Real.sqrt ds / (J : ℝ) <
            Metric.fillDistance (Sfit ξ : Set _) (unitBox (Fin ds)) :=
          (sqrt_div_jOmega_le hds hhX_nn hhX).trans_lt hS_gt_sqrt
        by_contra h_all_hit
        simp only [Set.mem_ofPred_eq, not_exists, not_forall, not_not] at h_all_hit
        have h_hit_set : ∀ cell : Fin ds → Fin J,
            ((Sfit ξ : Set (EuclideanSpace ℝ (Fin ds))) ∩ subCube ds J cell).Nonempty := by
          intro cell
          obtain ⟨r, hr⟩ := h_all_hit cell
          exact ⟨S_iid r ξ, h_iid_mem ξ ⟨r, rfl⟩, hr⟩
        have hfill_le := fillDistance_unitBox_le_of_all_subCubes_hit hJ_ge h_hit_set
        linarith
      exact (measureReal_mono hsub).trans (coverage_failure_prob_le ds J (n + 1) hind hlaw)

end ProbabilisticValidity

end Papers.arxiv_2610_20539

end
