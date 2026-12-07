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
public import Papers.arxiv_2607_07991.DigraphMantel

import PaperLib.Combinatorics.Digraph.OutStarPacking
import PaperLib.Geometry.Convex.OrthogonalGroup
import Papers.arxiv_2607_07991.GegenbauerBound
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Extremal $\Delta$-Free Densities Under Gaussian and Spherical Measures

This module formalizes the probabilistic and geometric $\Delta$-free extremal results of Anubhab
Ghosal and Dmitry Tsarev, *On the largest size of sum-free sets in symmetric regions*
(`arXiv:2607.07991`):

1. **Isotropic Gaussian laws and extremal $\Delta$-free Gaussian density**:
   the centered isotropic Gaussian measure `isotropicGaussian d v` ($\gamma_v^d$) on
   `EuclideanSpace ℝ (Fin d)`, its Lebesgue density for `v ≠ 0`
   (`isotropicGaussian_eq_withDensity`), its characteristic function (`charFun_isotropicGaussian`),
   the standard Gaussian difference law for independent variance-`1/2` coordinates
   (`map_sub_pi_isotropicGaussian_half`), and the exact determination
   `maxDeltaFreeDensity (stdGaussian _) = 1 / 2` and
   `maxDeltaFreeDensity (isotropicGaussian d v) = 1 / 2` for `1 ≤ d` and `v ≠ 0` via the
   Brown–Harary directed Mantel bound on random difference digraphs.
2. **Orthogonal Haar averaging and unit-distance digraph upper bound**:
   averaging a finite Euclidean unit-distance digraph over the orthogonal group Haar probability
   measure yields `sphereDeltaFreeDensity d ≤ unitDistTriangleFreeRatio d`
   ($\tau(\mathbb{S}^{d-1}) \le G(d)$) for every `1 ≤ d`.
3. **Regular unit simplex, spherical $\Delta$-free upper bound, and hemisphere lower bound**:
   explicit construction of `d + 1` pairwise unit-distance points `regularUnitSimplexVertices d` in
   `EuclideanSpace ℝ (Fin d)`, exact difference-set cardinality `#((S - S) \ {0}) = d * (d + 1)`
   and finite difference-set $\Delta$-free bound `finsetDeltaFreeDensity_regularUnitSimplexDiff_le`,
   the upper bounds `sphereDeltaFreeDensity_le_floor_div` and `sphereDeltaFreeDensity_le` answering
   Bukh's asymptotic question $\tau(\mathbb{S}^{d-1}) = 1/2 + O(d^{-1})$, and the open hemisphere
   lower bound `half_le_sphereDeltaFreeDensity`.

## Main declarations

- `isotropicGaussian`, `isotropicGaussian_one`, `isotropicGaussian_zero`,
  `isProbabilityMeasure_isotropicGaussian`, `isotropicGaussian_eq_withDensity`,
  `charFun_isotropicGaussian`, `map_sub_pi_isotropicGaussian_half`
- `stdGaussian_real_posHalfSpace`, `maxDeltaFreeDensity_stdGaussian`,
  `maxDeltaFreeDensity_isotropicGaussian_eq_stdGaussian`, `maxDeltaFreeDensity_isotropicGaussian`
- `sphereDeltaFreeDensity_le_unitDistTriangleFreeRatio`
- `regularUnitSimplexVertex`, `regularUnitSimplexVertices`, `card_regularUnitSimplexVertices`,
  `norm_sub_regularUnitSimplexVertices`, `card_regularUnitSimplexDiffSet`
- `finsetDeltaFreeDensity_regularUnitSimplexDiff_le`, `sphereDeltaFreeDensity_le_floor_div`,
  `sphereDeltaFreeDensity_le`, `half_le_sphereDeltaFreeDensity`

## Source correspondence

- `main.tex` (`arXiv:2607.07991`):
  - §1, line 201 (hemisphere lower bound $\tau(\mathbb{S}^{d-1}) \ge 1/2$):
    `half_le_sphereDeltaFreeDensity`.
  - §1, `\label{thm: trangle-free sphere}` (lines 203–213) & §2.3 (lines 331–346):
    `regularUnitSimplexVertices`, `finsetDeltaFreeDensity_regularUnitSimplexDiff_le`,
    `sphereDeltaFreeDensity_le_floor_div`, `sphereDeltaFreeDensity_le`.
  - §1, `\label{prop: bound of tau by G}` (lines 223–226) & §2.4 (lines 350–358):
    `sphereDeltaFreeDensity_le_unitDistTriangleFreeRatio`.
  - §2.2, line 312 & `\label{prop: gaussian triangle-free}` (lines 314–329):
    `isotropicGaussian`, `isotropicGaussian_eq_withDensity`, `map_sub_pi_isotropicGaussian_half`,
    `maxDeltaFreeDensity_stdGaussian`, `maxDeltaFreeDensity_isotropicGaussian`.

-/

public section

namespace Papers.arxiv_2607_07991

open Finset MeasureTheory ProbabilityTheory
open scoped Convex ENNReal NNReal Pointwise RealInnerProductSpace

/-! ### 1. Isotropic Gaussian Measure and Extremal $\Delta$-Free Gaussian Density -/

/-- The centered isotropic Gaussian probability measure $\gamma_v^d$ on `EuclideanSpace ℝ (Fin d)`
with scalar variance parameter `v : ℝ≥0`, defined by scaling `stdGaussian` by `√v`. -/
@[expose]
noncomputable def isotropicGaussian (d : ℕ) (v : ℝ≥0) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun x ↦ Real.sqrt (v : ℝ) • x)

/-- Definitional unfolding of `isotropicGaussian`. -/
theorem isotropicGaussian_def (d : ℕ) (v : ℝ≥0) :
    isotropicGaussian d v =
      (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun x ↦ Real.sqrt (v : ℝ) • x) := rfl

/-- At unit variance `v = 1`, `isotropicGaussian d 1` equals `stdGaussian`. -/
@[simp]
theorem isotropicGaussian_one (d : ℕ) :
    isotropicGaussian d 1 = stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  simp [isotropicGaussian_def]

/-- At zero variance `v = 0`, `isotropicGaussian d 0` is the Dirac point mass at `0`. -/
@[simp]
theorem isotropicGaussian_zero (d : ℕ) :
    isotropicGaussian d 0 = Measure.dirac 0 := by
  rw [isotropicGaussian_def]
  simp [Measure.map_const]

/-- `isotropicGaussian d v` is a probability measure for every dimension `d` and variance `v`. -/
instance isProbabilityMeasure_isotropicGaussian (d : ℕ) (v : ℝ≥0) :
    IsProbabilityMeasure (isotropicGaussian d v) :=
  ⟨by rw [isotropicGaussian_def, Measure.map_apply (by fun_prop) .univ, Set.preimage_univ,
    measure_univ]⟩

/-- For `v ≠ 0`, `isotropicGaussian d v` has Lebesgue density
`(2 * π * v) ^ (-d / 2) * exp (-‖x‖ ^ 2 / (2 * v))` on `EuclideanSpace ℝ (Fin d)`. -/
theorem isotropicGaussian_eq_withDensity (d : ℕ) {v : ℝ≥0} (hv : v ≠ 0) :
    isotropicGaussian d v =
      volume.withDensity fun x ↦
        ENNReal.ofReal ((2 * Real.pi * (v : ℝ)) ^ (-(d : ℝ) / 2) *
          Real.exp (-‖x‖ ^ 2 / (2 * (v : ℝ)))) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  set c : ℝ := Real.sqrt (v : ℝ)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr hv_pos
  let u : ℝˣ := Units.mk0 c hc_pos.ne'
  let A : E ≃L[ℝ] E := ContinuousLinearEquiv.smulLeft u
  have hfun : (fun x : E ↦ c • x) = fun x : E ↦ (0 : E) + A x := by
    ext x i
    simp [A, u, Units.smul_def]
  rw [isotropicGaussian_def, TauCeti.Probability.stdGaussian_eq_withDensity, hfun,
    Measure.map_affine_withDensity volume A 0]
  have hdet : LinearMap.det (A : E →ₗ[ℝ] E) = c ^ d := by
    have hlin : (A : E →ₗ[ℝ] E) = c • LinearMap.id := by
      ext x i
      simp [A, u, Units.smul_def]
    rw [hlin, LinearMap.det_smul, finrank_euclideanSpace_fin, LinearMap.det_id, mul_one]
  refine withDensity_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  have hjac_nonneg : 0 ≤ |((LinearMap.det (A : E →ₗ[ℝ] E))⁻¹)| := abs_nonneg _
  rw [← ENNReal.ofReal_mul hjac_nonneg]
  congr 1
  have hjac : |((LinearMap.det (A : E →ₗ[ℝ] E))⁻¹)| = (v : ℝ) ^ (-(d : ℝ) / 2) := by
    rw [hdet, abs_of_pos (inv_pos.mpr (pow_pos hc_pos d))]
    have hpow : (c ^ d)⁻¹ = ((v : ℝ) ^ ((1 : ℝ) / 2)) ^ (-(d : ℝ)) := by
      rw [show c = (v : ℝ) ^ ((1 : ℝ) / 2) from Real.sqrt_eq_rpow (v : ℝ),
        ← Real.rpow_natCast _ d, ← Real.rpow_neg (by positivity)]
    rw [hpow, ← Real.rpow_mul hv_pos.le]
    ring_nf
  have hsymm : A.symm (x - 0) = c⁻¹ • x := by
    rw [sub_zero, ContinuousLinearEquiv.symm_apply_eq]
    change x = c • c⁻¹ • x
    rw [smul_inv_smul₀ hc_pos.ne']
  have hnorm : -‖c⁻¹ • x‖ ^ 2 / 2 = -‖x‖ ^ 2 / (2 * (v : ℝ)) := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le), mul_pow, inv_pow,
      show c ^ 2 = (v : ℝ) from Real.sq_sqrt hv_pos.le]
    ring
  rw [hjac, hsymm, Fintype.card_fin, hnorm]
  have hmul : (v : ℝ) ^ (-(d : ℝ) / 2) * (2 * Real.pi) ^ (-(d : ℝ) / 2) =
      (2 * Real.pi * (v : ℝ)) ^ (-(d : ℝ) / 2) := by
    rw [mul_comm ((v : ℝ) ^ _), ← Real.mul_rpow (by positivity) hv_pos.le]
  calc (v : ℝ) ^ (-(d : ℝ) / 2) *
        ((2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (2 * (v : ℝ))))
      = ((v : ℝ) ^ (-(d : ℝ) / 2) * (2 * Real.pi) ^ (-(d : ℝ) / 2)) *
          Real.exp (-‖x‖ ^ 2 / (2 * (v : ℝ))) := by ring
    _ = (2 * Real.pi * (v : ℝ)) ^ (-(d : ℝ) / 2) *
          Real.exp (-‖x‖ ^ 2 / (2 * (v : ℝ))) := by rw [hmul]

/-- Characteristic function of `isotropicGaussian d v`:
`charFun (isotropicGaussian d v) t = exp (-(v * ‖t‖ ^ 2) / 2)`. -/
theorem charFun_isotropicGaussian (d : ℕ) (v : ℝ≥0) (t : EuclideanSpace ℝ (Fin d)) :
    charFun (isotropicGaussian d v) t = Complex.exp (-((v : ℝ) * ‖t‖ ^ 2) / 2) := by
  set c : ℝ := Real.sqrt (v : ℝ)
  have hmap : charFun (isotropicGaussian d v) t =
      charFun (stdGaussian (EuclideanSpace ℝ (Fin d))) (c • t) := by
    rw [isotropicGaussian_def, charFun_apply, charFun_apply,
      integral_map (Measurable.aemeasurable (by fun_prop))
        (Measurable.aestronglyMeasurable (by fun_prop))]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    have hinner : ⟪c • x, t⟫ = ⟪x, c • t⟫ := by
      rw [real_inner_smul_left, real_inner_smul_right]
    rw [hinner]
  rw [hmap, charFun_stdGaussian]
  have hnorm_sq : ‖c • t‖ ^ 2 = (v : ℝ) * ‖t‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      show c ^ 2 = (v : ℝ) from Real.sq_sqrt v.2]
  have harg : -((‖c • t‖ : ℂ) ^ 2) / 2 = -(((v : ℝ) : ℂ) * (‖t‖ : ℂ) ^ 2) / 2 := by
    have hcast : ((‖c • t‖ ^ 2 : ℝ) : ℂ) = (((v : ℝ) * ‖t‖ ^ 2 : ℝ) : ℂ) :=
      congrArg Complex.ofReal hnorm_sq
    push_cast at hcast
    linear_combination -hcast / 2
  rw [harg]

/-- Under the product law of `n` independent `isotropicGaussian d (1 / 2)` random vectors, for any
distinct indices `i ≠ j`, the difference `ω i - ω j` has law `stdGaussian`. -/
theorem map_sub_pi_isotropicGaussian_half {d n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (Measure.pi fun _ : Fin n ↦ isotropicGaussian d (1 / 2)).map
      (fun ω : Fin n → EuclideanSpace ℝ (Fin d) ↦ ω i - ω j) =
      stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let μ : Measure E := isotropicGaussian d (1 / 2)
  let P : Measure (Fin n → E) := Measure.pi fun _ : Fin n ↦ μ
  apply Measure.ext_of_charFun (E := E)
  ext t
  rw [charFun_apply, integral_map (Measurable.aemeasurable (by fun_prop))
    (Measurable.aestronglyMeasurable (by fun_prop)), charFun_stdGaussian]
  let g : Fin n → E → ℂ := fun k x ↦
    if k = i then Complex.exp ((⟪x, t⟫ : ℂ) * Complex.I)
    else if k = j then Complex.exp ((⟪x, -t⟫ : ℂ) * Complex.I)
    else 1
  have hprod_pt : ∀ ω : Fin n → E,
      Complex.exp ((⟪ω i - ω j, t⟫ : ℂ) * Complex.I) = ∏ k : Fin n, g k (ω k) := fun ω ↦ by
    have hsplit : ∏ k : Fin n, g k (ω k) = g i (ω i) * g j (ω j) := by
      rw [← Finset.mul_prod_erase univ (fun k ↦ g k (ω k)) (mem_univ i),
        ← Finset.mul_prod_erase (univ.erase i) (fun k ↦ g k (ω k))
          (mem_erase.mpr ⟨hij.symm, mem_univ j⟩)]
      have hrest : ∏ k ∈ (univ.erase i).erase j, g k (ω k) = 1 :=
        Finset.prod_eq_one fun k hk ↦ by
          have hkj : k ≠ j := (mem_erase.mp hk).1
          have hki : k ≠ i := (mem_erase.mp (mem_erase.mp hk).2).1
          simp [g, hki, hkj]
      rw [hrest, mul_one]
    rw [hsplit]
    simp only [g, ↓reduceIte, hij.symm, ← Complex.exp_add]
    congr 1
    rw [inner_sub_left, inner_neg_right]
    push_cast
    ring
  simp_rw [hprod_pt, integral_fintype_prod_eq_prod]
  rw [← Finset.mul_prod_erase univ (fun k ↦ ∫ x, g k x ∂μ) (mem_univ i),
    ← Finset.mul_prod_erase (univ.erase i) (fun k ↦ ∫ x, g k x ∂μ)
      (mem_erase.mpr ⟨hij.symm, mem_univ j⟩)]
  have hrest_int : ∏ k ∈ (univ.erase i).erase j, (∫ x, g k x ∂μ) = 1 :=
    Finset.prod_eq_one fun k hk ↦ by
      have hkj : k ≠ j := (mem_erase.mp hk).1
      have hki : k ≠ i := (mem_erase.mp (mem_erase.mp hk).2).1
      simp [g, hki, hkj]
  rw [hrest_int, mul_one]
  have hi_int : (∫ x, g i x ∂μ) = charFun μ t := by simp [g, charFun_apply]
  have hj_int : (∫ x, g j x ∂μ) = charFun μ (-t) := by simp [g, hij.symm, charFun_apply]
  rw [hi_int, hj_int, charFun_isotropicGaussian, charFun_isotropicGaussian, norm_neg,
    ← Complex.exp_add]
  congr 1
  simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  push_cast
  ring

/-- In dimension `1 ≤ d`, the open coordinate half-space `{x : EuclideanSpace ℝ (Fin d) | 0 < x 0}`
has standard Gaussian real measure `1 / 2`. -/
theorem stdGaussian_real_posHalfSpace {d : ℕ} (hd : 1 ≤ d) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))).real
      {x : EuclideanSpace ℝ (Fin d) | 0 < x ⟨0, hd⟩} = 1 / 2 := by
  let E := EuclideanSpace ℝ (Fin d)
  let i₀ : Fin d := ⟨0, hd⟩
  let L : E →L[ℝ] ℝ := EuclideanSpace.proj i₀
  set Hpos : Set E := {x : E | 0 < x i₀}
  set Hneg : Set E := {x : E | x i₀ < 0}
  set Hzero : Set E := {x : E | x i₀ = 0}
  have hpos_m : MeasurableSet Hpos := (isOpen_lt continuous_const L.continuous).measurableSet
  have hneg_m : MeasurableSet Hneg := (isOpen_lt L.continuous continuous_const).measurableSet
  have hzero_m : MeasurableSet Hzero := (isClosed_eq L.continuous continuous_const).measurableSet
  have hneg_symm : (stdGaussian E).map (fun x : E ↦ -x) = stdGaussian E :=
    ProbabilityTheory.IsGaussian.map_neg_eq_self (stdGaussian E) integral_id_stdGaussian
  have hpre_neg : (fun x : E ↦ -x) ⁻¹' Hpos = Hneg := by
    ext x
    change 0 < (-x) i₀ ↔ x i₀ < 0
    rw [PiLp.neg_apply, Left.neg_pos_iff]
  have hneg_eq : (stdGaussian E).real Hneg = (stdGaussian E).real Hpos := by
    calc (stdGaussian E).real Hneg
        = ((stdGaussian E).map (fun x : E ↦ -x)).real Hpos := by
          rw [map_measureReal_apply measurable_neg hpos_m, hpre_neg]
      _ = (stdGaussian E).real Hpos := by rw [hneg_symm]
  have hzero_null : (stdGaussian E).real Hzero = 0 := by
    have hker : Hzero = (LinearMap.ker L.toLinearMap : Set E) := rfl
    have hker_ne_top : LinearMap.ker L.toLinearMap ≠ ⊤ := by
      intro htop
      have hmem : EuclideanSpace.single i₀ (1 : ℝ) ∈ LinearMap.ker L.toLinearMap := by
        rw [htop]
        trivial
      have hval : (EuclideanSpace.single i₀ (1 : ℝ)) i₀ = 0 := hmem
      simp at hval
    have hvol0 : (volume : Measure E) Hzero = 0 := by
      rw [hker]
      exact Measure.addHaar_submodule volume _ hker_ne_top
    have hstd0 : stdGaussian E Hzero = 0 := by
      rw [TauCeti.Probability.stdGaussian_eq_withDensity]
      exact withDensity_absolutelyContinuous volume _ hvol0
    simp [measureReal_def, hstd0]
  have hdisj1 : Disjoint Hpos Hneg :=
    Set.disjoint_left.mpr fun x hx1 hx2 ↦
      lt_asymm (show 0 < x i₀ from hx1) (show x i₀ < 0 from hx2)
  have hdisj2 : Disjoint (Hpos ∪ Hneg) Hzero := by
    rw [Set.disjoint_left]
    rintro x (hx | hx) hx0
    · exact ne_of_gt (show 0 < x i₀ from hx) hx0
    · exact ne_of_lt (show x i₀ < 0 from hx) hx0
  have huniv : Hpos ∪ Hneg ∪ Hzero = Set.univ := by
    ext x
    simp only [Hpos, Hneg, Hzero, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    rcases lt_trichotomy (x i₀) 0 with hlt | heq | hgt
    · exact Or.inl (Or.inr hlt)
    · exact Or.inr heq
    · exact Or.inl (Or.inl hgt)
  have hsum : (stdGaussian E).real Set.univ =
      (stdGaussian E).real Hpos + (stdGaussian E).real Hneg + (stdGaussian E).real Hzero := by
    rw [← huniv, measureReal_union hdisj2 hzero_m, measureReal_union hdisj1 hneg_m]
  rw [probReal_univ, hneg_eq, hzero_null] at hsum
  linarith

private lemma stdGaussian_real_le_of_isDeltaFree {d : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hSm : MeasurableSet S) (hS : IsDeltaFree S) (n : ℕ) :
    (n : ℝ) * ((n : ℝ) - 1) * (stdGaussian (EuclideanSpace ℝ (Fin d))).real S ≤
      (n : ℝ) ^ 2 / 2 := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  let P : Measure (Fin n → E) := Measure.pi fun _ : Fin n ↦ isotropicGaussian d (1 / 2)
  let G : (Fin n → E) → Digraph (Fin n) := fun ω ↦ ⟨fun i j ↦ ω i - ω j ∈ S⟩
  have htri : ∀ ω, IsDirectedTriangleFree (G ω) := fun ω ↦
    isDirectedTriangleFree_iff.mpr fun i j k hij hjk hki ↦
      hS hij hjk hki (by abel)
  have hbound : ∀ ω : Fin n → E,
      ∑ p ∈ (univ : Finset (Fin n)).offDiag, S.indicator (1 : E → ℝ) (ω p.1 - ω p.2) ≤
        (n : ℝ) ^ 2 / 2 := fun ω ↦ by
    have harc : ((G ω).arcCount : ℝ) =
        ∑ p ∈ (univ : Finset (Fin n)).offDiag, S.indicator (1 : E → ℝ) (ω p.1 - ω p.2) := by
      rw [Digraph.arcCount_eq_card_filter]
      have hfilt : (univ.filter fun p : Fin n × Fin n ↦ (G ω).Adj p.1 p.2) =
          (univ : Finset (Fin n)).offDiag.filter (fun p ↦ ω p.1 - ω p.2 ∈ S) := by
        ext ⟨i, j⟩
        simp only [mem_filter, mem_univ, true_and, mem_offDiag, G]
        refine ⟨fun h ↦ ⟨fun heq ↦ hS.zero_notMem (by simpa [heq] using h), h⟩, And.right⟩
      rw [hfilt, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases hp : ω p.1 - ω p.2 ∈ S <;> simp [hp]
    rw [← harc]
    simpa [Fintype.card_fin] using arcCount_cast_le_sq_div_two (G ω) (htri ω)
  have hint : ∀ p ∈ (univ : Finset (Fin n)).offDiag,
      Integrable (fun ω : Fin n → E ↦ S.indicator (1 : E → ℝ) (ω p.1 - ω p.2)) P := fun p _ ↦ by
    refine Integrable.of_bound ?_ 1 (.of_forall fun ω ↦ ?_)
    · exact ((measurable_one.indicator hSm).comp
        ((measurable_pi_apply p.1).sub (measurable_pi_apply p.2))).aestronglyMeasurable
    · by_cases hp : ω p.1 - ω p.2 ∈ S <;> simp [hp]
  have hint_sum : Integrable
      (fun ω : Fin n → E ↦
        ∑ p ∈ (univ : Finset (Fin n)).offDiag, S.indicator (1 : E → ℝ) (ω p.1 - ω p.2)) P :=
    integrable_finsetSum _ hint
  have hint_ineq := integral_mono hint_sum (integrable_const ((n : ℝ) ^ 2 / 2)) hbound
  rw [integral_const, probReal_univ, one_smul, integral_finsetSum _ hint] at hint_ineq
  have hterm : ∀ p ∈ (univ : Finset (Fin n)).offDiag,
      (∫ ω : Fin n → E, S.indicator (1 : E → ℝ) (ω p.1 - ω p.2) ∂P) =
        (stdGaussian E).real S := fun p hp ↦ by
    have hij : p.1 ≠ p.2 := (mem_offDiag.mp hp).2.2
    have hmap := map_sub_pi_isotropicGaussian_half (d := d) hij
    have hmeas_sub : Measurable (fun ω : Fin n → E ↦ ω p.1 - ω p.2) :=
      (measurable_pi_apply p.1).sub (measurable_pi_apply p.2)
    calc (∫ ω : Fin n → E, S.indicator (1 : E → ℝ) (ω p.1 - ω p.2) ∂P)
        = ∫ y : E, S.indicator (1 : E → ℝ) y ∂(P.map (fun ω ↦ ω p.1 - ω p.2)) :=
          (integral_map hmeas_sub.aemeasurable
            (measurable_one.indicator hSm).aestronglyMeasurable).symm
      _ = ∫ y : E, S.indicator (1 : E → ℝ) y ∂(stdGaussian E) := by rw [hmap]
      _ = (stdGaussian E).real S := integral_indicator_one hSm
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, Finset.offDiag_card,
    Finset.card_fin] at hint_ineq
  have hcard_cast : ((n * n - n : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    have hle : n ≤ n * n := Nat.le_mul_self n
    rw [Nat.cast_sub hle, Nat.cast_mul]
    ring
  rwa [hcard_cast] at hint_ineq

/-- In dimension `1 ≤ d`, the maximal real measure of a Borel $\Delta$-free subset under the
standard Gaussian measure on `EuclideanSpace ℝ (Fin d)` equals `1 / 2`. -/
theorem maxDeltaFreeDensity_stdGaussian {d : ℕ} (hd : 1 ≤ d) :
    maxDeltaFreeDensity (stdGaussian (EuclideanSpace ℝ (Fin d))) = 1 / 2 := by
  let E := EuclideanSpace ℝ (Fin d)
  refine le_antisymm ?_ ?_
  · rw [maxDeltaFreeDensity_le_iff (by positivity)]
    intro S hSm hS
    by_contra! hgt
    set δ : ℝ := (stdGaussian E).real S - 1 / 2
    have hδ_pos : 0 < δ := sub_pos.mpr hgt
    let n : ℕ := max 2 (⌈1 / δ⌉₊ + 2)
    have hn2 : 2 ≤ n := le_max_left _ _
    have hn_gt : 1 / δ < (n : ℝ) - 1 := by
      have hceil : 1 / δ ≤ (⌈1 / δ⌉₊ : ℝ) := Nat.le_ceil _
      have hle : (⌈1 / δ⌉₊ : ℝ) + 2 ≤ (n : ℝ) := by
        exact_mod_cast le_max_right 2 (⌈1 / δ⌉₊ + 2)
      linarith
    have hineq := stdGaussian_real_le_of_isDeltaFree hSm hS n
    have hprod : 1 < ((n : ℝ) - 1) * δ := (div_lt_iff₀ hδ_pos).mp hn_gt
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hsub : (stdGaussian E).real S = 1 / 2 + δ := by simp [δ]
    rw [hsub] at hineq
    nlinarith
  · let i₀ : Fin d := ⟨0, hd⟩
    let L : E →L[ℝ] ℝ := EuclideanSpace.proj i₀
    have hopen : MeasurableSet {x : E | 0 < x i₀} :=
      (isOpen_lt continuous_const L.continuous).measurableSet
    have hdf : IsDeltaFree ({x : E | 0 < x i₀} : Set E) :=
      isDeltaFree_setOf_pos L.toLinearMap.toAddMonoidHom
    calc (1 / 2 : ℝ)
        = (stdGaussian E).real {x : E | 0 < x i₀} := (stdGaussian_real_posHalfSpace hd).symm
      _ ≤ maxDeltaFreeDensity (stdGaussian E) := measureReal_le_maxDeltaFreeDensity hopen hdf

/-- Scale invariance of maximal $\Delta$-free Gaussian density: for every nonzero variance `v ≠ 0`,
`isotropicGaussian d v` has the same maximal $\Delta$-free density as `stdGaussian`. -/
theorem maxDeltaFreeDensity_isotropicGaussian_eq_stdGaussian {d : ℕ} {v : ℝ≥0} (hv : v ≠ 0) :
    maxDeltaFreeDensity (isotropicGaussian d v) =
      maxDeltaFreeDensity (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  let E := EuclideanSpace ℝ (Fin d)
  set c : ℝ := Real.sqrt (v : ℝ)
  have hc : c ≠ 0 := Real.sqrt_ne_zero'.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv))
  have hmeas_smul : Measurable (fun x : E ↦ c • x) := by fun_prop
  have hmeas_inv : Measurable (fun x : E ↦ c⁻¹ • x) := by fun_prop
  refine le_antisymm ?_ ?_
  · rw [maxDeltaFreeDensity_le_iff (maxDeltaFreeDensity_nonneg _)]
    intro S hSm hS
    rw [isotropicGaussian_def, map_measureReal_apply hmeas_smul hSm]
    have hpre : (fun x : E ↦ c • x) ⁻¹' S = c⁻¹ • S := by
      ext x
      simp only [Set.mem_preimage, Set.mem_smul_set]
      refine ⟨fun hx ↦ ⟨c • x, hx, inv_smul_smul₀ hc x⟩, ?_⟩
      rintro ⟨y, hy, rfl⟩
      rwa [smul_inv_smul₀ hc]
    have hdf' : IsDeltaFree ((fun x : E ↦ c • x) ⁻¹' S) := by
      rw [hpre]
      exact (isDeltaFree_smul_set_iff (inv_ne_zero hc)).mpr hS
    exact measureReal_le_maxDeltaFreeDensity (hSm.preimage hmeas_smul) hdf'
  · rw [maxDeltaFreeDensity_le_iff (maxDeltaFreeDensity_nonneg _)]
    intro S hSm hS
    let T : Set E := c • S
    have hpreT : (fun x : E ↦ c⁻¹ • x) ⁻¹' S = T := by
      ext x
      simp only [T, Set.mem_preimage, Set.mem_smul_set]
      refine ⟨fun hx ↦ ⟨c⁻¹ • x, hx, smul_inv_smul₀ hc x⟩, ?_⟩
      rintro ⟨y, hy, rfl⟩
      rwa [inv_smul_smul₀ hc]
    have hTm : MeasurableSet T := hpreT ▸ hSm.preimage hmeas_inv
    have hTdf : IsDeltaFree T := (isDeltaFree_smul_set_iff hc).mpr hS
    have hreal : (isotropicGaussian d v).real T = (stdGaussian E).real S := by
      rw [isotropicGaussian_def, map_measureReal_apply hmeas_smul hTm]
      have hpreS : (fun x : E ↦ c • x) ⁻¹' T = S := by
        ext x
        simp only [T, Set.mem_preimage, Set.mem_smul_set]
        exact ⟨fun ⟨y, hy, heq⟩ ↦ smul_right_injective E hc heq ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
      rw [hpreS]
    rw [← hreal]
    exact measureReal_le_maxDeltaFreeDensity hTm hTdf

/-- In dimension `1 ≤ d` and for any nonzero variance `v ≠ 0`,
`maxDeltaFreeDensity (isotropicGaussian d v) = 1 / 2`. -/
theorem maxDeltaFreeDensity_isotropicGaussian {d : ℕ} (hd : 1 ≤ d) {v : ℝ≥0} (hv : v ≠ 0) :
    maxDeltaFreeDensity (isotropicGaussian d v) = 1 / 2 := by
  rw [maxDeltaFreeDensity_isotropicGaussian_eq_stdGaussian hv, maxDeltaFreeDensity_stdGaussian hd]

/-! ### 2. Orthogonal Haar Averaging and Unit-Distance Digraph Upper Bound -/

/-- **Spherical $\Delta$-free density bounded by the Euclidean unit-distance digraph ratio**:
for every dimension `1 ≤ d`, `sphereDeltaFreeDensity d ≤ unitDistTriangleFreeRatio d`
($\tau(\mathbb{S}^{d-1}) \le G(d)$). -/
theorem sphereDeltaFreeDensity_le_unitDistTriangleFreeRatio {d : ℕ} (hd : 1 ≤ d) :
    sphereDeltaFreeDensity d ≤ unitDistTriangleFreeRatio d := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  rw [le_unitDistTriangleFreeRatio_iff hd]
  intro V G hunit hpos
  rw [sphereDeltaFreeDensity_le_iff_sphere (by positivity)]
  intro A hAm hA
  let ν := Convex.orthogonalHaarMeasure E
  let SA : Set E := ((↑) : Metric.sphere (0 : E) 1 → E) '' A
  let G' : (E ≃ₗᵢ[ℝ] E) → Digraph V := fun ρ ↦ ⟨fun u v ↦ G.Adj u v ∧ ρ ((u : E) - (v : E)) ∈ SA⟩
  have hle : ∀ ρ, G' ρ ≤ G := fun _ _ _ h ↦ h.1
  have htri : ∀ ρ, IsDirectedTriangleFree (G' ρ) := fun ρ ↦
    isDirectedTriangleFree_iff.mpr fun x y z hxy hyz hzx ↦ by
      have hsum : ρ ((x : E) - (y : E)) + ρ ((y : E) - (z : E)) + ρ ((z : E) - (x : E)) = 0 := by
        rw [← map_add, ← map_add, show ((x : E) - y) + ((y : E) - z) + ((z : E) - x) = 0 by abel,
          map_zero]
      exact hA hxy.2 hyz.2 hzx.2 hsum
  let EG : Finset (V × V) := univ.filter fun p : V × V ↦ G.Adj p.1 p.2
  have hEG_card : #EG = G.arcCount := (Digraph.arcCount_eq_card_filter G).symm
  let unitVec : EG → Metric.sphere (0 : E) 1 := fun p ↦
    ⟨(p.1.1 : E) - (p.1.2 : E),
      mem_sphere_zero_iff_norm.mpr
        (isUnitDistanceDigraph_iff.mp hunit (mem_filter.mp p.2).2)⟩
  have hpt : ∀ ρ : E ≃ₗᵢ[ℝ] E,
      ∑ p : EG, A.indicator (1 : Metric.sphere (0 : E) 1 → ℝ)
          (Convex.toHomeomorphSphere ρ (unitVec p)) ≤
        (maxTriangleFreeArcCount G : ℝ) := fun ρ ↦ by
    have harc : ((G' ρ).arcCount : ℝ) =
        ∑ p : EG, A.indicator (1 : Metric.sphere (0 : E) 1 → ℝ)
          (Convex.toHomeomorphSphere ρ (unitVec p)) := by
      rw [Digraph.arcCount_eq_card_filter]
      have hfilt : (univ.filter fun p : V × V ↦ (G' ρ).Adj p.1 p.2) =
          EG.filter (fun p ↦ ρ ((p.1 : E) - (p.2 : E)) ∈ SA) := by
        ext p
        simp [EG, G']
      rw [hfilt, Finset.card_filter, Nat.cast_sum, ← Finset.sum_coe_sort EG]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hmem_iff : ρ ((p.1.1 : E) - (p.1.2 : E)) ∈ SA ↔
          Convex.toHomeomorphSphere ρ (unitVec p) ∈ A := by
        simp only [SA, Set.mem_image]
        refine ⟨fun ⟨w, hwA, hw⟩ ↦ ?_, fun hmem ↦ ⟨_, hmem, rfl⟩⟩
        have heq : w = Convex.toHomeomorphSphere ρ (unitVec p) := Subtype.ext hw
        exact heq ▸ hwA
      split_ifs with hp'
      · rw [Set.indicator_of_mem (hmem_iff.mp hp')]
        simp
      · rw [Set.indicator_of_notMem (mt hmem_iff.mpr hp')]
        simp
    rw [← harc]
    exact_mod_cast arcCount_le_maxTriangleFreeArcCount (hle ρ) (htri ρ)
  have hev_meas : ∀ p : EG, Measurable (fun ρ : E ≃ₗᵢ[ℝ] E ↦
      Convex.toHomeomorphSphere ρ (unitVec p)) := fun p ↦
    (Convex.continuous_toHomeomorphSphere_prod.comp
      (continuous_id.prodMk continuous_const)).measurable
  have hint : ∀ p ∈ (univ : Finset EG), Integrable (fun ρ : E ≃ₗᵢ[ℝ] E ↦
      A.indicator (1 : Metric.sphere (0 : E) 1 → ℝ)
        (Convex.toHomeomorphSphere ρ (unitVec p))) ν := fun p _ ↦ by
    refine Integrable.of_bound
      (((measurable_one.indicator hAm).comp (hev_meas p)).aestronglyMeasurable) 1
      (.of_forall fun ρ ↦ ?_)
    by_cases hp : Convex.toHomeomorphSphere ρ (unitVec p) ∈ A <;> simp [hp]
  have hint_ineq := integral_mono (integrable_finsetSum univ hint)
    (integrable_const (maxTriangleFreeArcCount G : ℝ)) hpt
  rw [integral_const, probReal_univ, one_smul, integral_finsetSum univ hint] at hint_ineq
  have hterm : ∀ p ∈ (univ : Finset EG),
      (∫ ρ : E ≃ₗᵢ[ℝ] E, A.indicator (1 : Metric.sphere (0 : E) 1 → ℝ)
        (Convex.toHomeomorphSphere ρ (unitVec p)) ∂ν) =
        (TauCeti.Probability.uniformSphereMeasure E).real A := fun p _ ↦ by
    calc (∫ ρ : E ≃ₗᵢ[ℝ] E, A.indicator (1 : Metric.sphere (0 : E) 1 → ℝ)
            (Convex.toHomeomorphSphere ρ (unitVec p)) ∂ν)
        = ∫ w, A.indicator (1 : Metric.sphere (0 : E) 1 → ℝ) w
            ∂(ν.map (fun ρ ↦ Convex.toHomeomorphSphere ρ (unitVec p))) :=
          (integral_map (hev_meas p).aemeasurable
            (measurable_one.indicator hAm).aestronglyMeasurable).symm
      _ = ∫ w, A.indicator (1 : Metric.sphere (0 : E) 1 → ℝ) w
            ∂(TauCeti.Probability.uniformSphereMeasure E) := by
          rw [map_toHomeomorphSphere_orthogonalHaarMeasure hd (unitVec p)]
      _ = (TauCeti.Probability.uniformSphereMeasure E).real A := integral_indicator_one hAm
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    Fintype.card_coe, hEG_card] at hint_ineq
  have harc_pos : (0 : ℝ) < (G.arcCount : ℝ) := Nat.cast_pos.mpr hpos
  exact (le_div_iff₀' harc_pos).mpr hint_ineq

/-! ### 3. Regular Unit Simplex, Spherical $\Delta$-Free Bound, and Hemisphere Lower Bound -/

private def coordSumLM (d : ℕ) : EuclideanSpace ℝ (Fin (d + 1)) →ₗ[ℝ] ℝ where
  toFun x := ∑ i : Fin (d + 1), x i
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' r x := by
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    exact (Finset.mul_sum univ (fun i ↦ x i) r).symm

private def zeroSumHyperplane (d : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1))) :=
  LinearMap.ker (coordSumLM d)

private lemma finrank_zeroSumHyperplane (d : ℕ) :
    Module.finrank ℝ (zeroSumHyperplane d) = d := by
  have hrk := LinearMap.finrank_range_add_finrank_ker (coordSumLM d)
  have hrange : LinearMap.range (coordSumLM d) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro r
    refine ⟨r • EuclideanSpace.single 0 (1 : ℝ), ?_⟩
    simp [coordSumLM, PiLp.single_apply]
  have hfin_range : Module.finrank ℝ (LinearMap.range (coordSumLM d)) = 1 := by
    rw [hrange, finrank_top, Module.finrank_self]
  rw [finrank_euclideanSpace_fin, hfin_range] at hrk
  rw [zeroSumHyperplane]
  omega

private noncomputable def zeroSumIsometry (d : ℕ) :
    zeroSumHyperplane d ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
  ((stdOrthonormalBasis ℝ (zeroSumHyperplane d)).reindex
    (finCongr (finrank_zeroSumHyperplane d))).repr

private noncomputable def rawSimplexVec (d : ℕ) (k : Fin (d + 1)) :
    zeroSumHyperplane d :=
  ⟨(1 / Real.sqrt 2 : ℝ) •
      ((EuclideanSpace.single k (1 : ℝ) : EuclideanSpace ℝ (Fin (d + 1))) -
        EuclideanSpace.single 0 (1 : ℝ)), by
    rw [zeroSumHyperplane, LinearMap.mem_ker, map_smul, map_sub]
    have hk : coordSumLM d (EuclideanSpace.single k (1 : ℝ)) = 1 := by
      simp [coordSumLM, PiLp.single_apply]
    have h0 : coordSumLM d (EuclideanSpace.single 0 (1 : ℝ)) = 1 := by
      simp [coordSumLM, PiLp.single_apply]
    rw [hk, h0, sub_self, smul_zero]⟩

/-- The `k`-th vertex (`k : Fin (d + 1)`) of an explicit regular unit `d`-simplex in
`EuclideanSpace ℝ (Fin d)`, obtained by isometrically identifying the zero-sum hyperplane in
`ℝ^{d+1}` with `ℝ^d`. -/
noncomputable def regularUnitSimplexVertex (d : ℕ) (k : Fin (d + 1)) :
    EuclideanSpace ℝ (Fin d) :=
  zeroSumIsometry d (rawSimplexVec d k)

/-- Distinct indices in `Fin (d + 1)` give vertices at Euclidean distance `1`. -/
theorem norm_sub_regularUnitSimplexVertex {d : ℕ} {j k : Fin (d + 1)} (hjk : j ≠ k) :
    ‖regularUnitSimplexVertex d j - regularUnitSimplexVertex d k‖ = 1 := by
  rw [regularUnitSimplexVertex, regularUnitSimplexVertex, ← map_sub,
    LinearIsometryEquiv.norm_map, ← Submodule.norm_coe, AddSubgroupClass.coe_sub]
  have hdiff : (rawSimplexVec d j : EuclideanSpace ℝ (Fin (d + 1))) -
      (rawSimplexVec d k : EuclideanSpace ℝ (Fin (d + 1))) =
      (1 / Real.sqrt 2) •
        (EuclideanSpace.single j (1 : ℝ) - EuclideanSpace.single k (1 : ℝ)) := by
    simp only [rawSimplexVec]
    rw [← smul_sub, sub_sub_sub_cancel_right]
  rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity)]
  have horth := EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin (d + 1))
  have hsq : ‖(EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin (d + 1))) -
      EuclideanSpace.single k (1 : ℝ)‖ ^ 2 = 2 := by
    rw [norm_sub_sq_real, horth.norm_eq_one j, horth.norm_eq_one k, horth.inner_eq_zero hjk]
    norm_num
  have hnorm_rt2 : ‖(EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin (d + 1))) -
      EuclideanSpace.single k (1 : ℝ)‖ = Real.sqrt 2 := by
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  rw [hnorm_rt2, one_div_mul_cancel (Real.sqrt_ne_zero'.mpr two_pos)]

/-- `regularUnitSimplexVertex d` is injective on `Fin (d + 1)`. -/
theorem regularUnitSimplexVertex_injective (d : ℕ) :
    Function.Injective (regularUnitSimplexVertex d) := by
  intro j k hjk
  by_contra hne
  have h1 := norm_sub_regularUnitSimplexVertex hne
  rw [hjk, sub_self, norm_zero] at h1
  exact zero_ne_one h1

/-- The `d + 1` vertices of a regular unit `d`-simplex in `EuclideanSpace ℝ (Fin d)`. -/
@[expose]
noncomputable def regularUnitSimplexVertices (d : ℕ) : Finset (EuclideanSpace ℝ (Fin d)) :=
  univ.image (regularUnitSimplexVertex d)

/-- Definitional unfolding of `regularUnitSimplexVertices`. -/
theorem regularUnitSimplexVertices_def (d : ℕ) :
    regularUnitSimplexVertices d = univ.image (regularUnitSimplexVertex d) := rfl

/-- `regularUnitSimplexVertices d` has cardinality `d + 1`. -/
@[simp]
theorem card_regularUnitSimplexVertices (d : ℕ) :
    #(regularUnitSimplexVertices d) = d + 1 := by
  rw [regularUnitSimplexVertices_def,
    Finset.card_image_of_injective _ (regularUnitSimplexVertex_injective d), Finset.card_fin]

/-- Every pair of distinct points in `regularUnitSimplexVertices d` lies at Euclidean distance `1`.
-/
theorem norm_sub_regularUnitSimplexVertices {d : ℕ}
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ regularUnitSimplexVertices d)
    (hy : y ∈ regularUnitSimplexVertices d) (hxy : x ≠ y) :
    ‖x - y‖ = 1 := by
  rw [regularUnitSimplexVertices_def, mem_image] at hx hy
  obtain ⟨j, _, rfl⟩ := hx
  obtain ⟨k, _, rfl⟩ := hy
  exact norm_sub_regularUnitSimplexVertex fun hjk ↦ hxy (congrArg _ hjk)

/-- Ordered-pair differences of distinct vertices of `regularUnitSimplexVertex d` are pairwise
distinct: `(j, k) ↦ s j - s k` is injective on `(univ : Finset (Fin (d + 1))).offDiag`. -/
theorem injOn_sub_regularUnitSimplexVertex (d : ℕ) :
    Set.InjOn (fun p : Fin (d + 1) × Fin (d + 1) ↦
      regularUnitSimplexVertex d p.1 - regularUnitSimplexVertex d p.2)
      ((univ : Finset (Fin (d + 1))).offDiag : Set (Fin (d + 1) × Fin (d + 1))) := by
  intro ⟨u, v⟩ huv ⟨u', v'⟩ huv' heq
  have hne : u ≠ v := (mem_offDiag.mp huv).2.2
  have hne' : u' ≠ v' := (mem_offDiag.mp huv').2.2
  have hsub_sub : rawSimplexVec d u - rawSimplexVec d v =
      rawSimplexVec d u' - rawSimplexVec d v' :=
    (zeroSumIsometry d).injective
      (by simpa only [regularUnitSimplexVertex, map_sub] using heq)
  have hraw : (rawSimplexVec d u : EuclideanSpace ℝ (Fin (d + 1))) - rawSimplexVec d v =
      rawSimplexVec d u' - rawSimplexVec d v' := by
    simpa only [AddSubgroupClass.coe_sub] using congrArg Subtype.val hsub_sub
  have hsingle : (EuclideanSpace.single u (1 : ℝ) : EuclideanSpace ℝ (Fin (d + 1))) -
      EuclideanSpace.single v (1 : ℝ) =
      EuclideanSpace.single u' (1 : ℝ) - EuclideanSpace.single v' (1 : ℝ) := by
    have hsmul : (1 / Real.sqrt 2 : ℝ) •
        ((EuclideanSpace.single u (1 : ℝ) : EuclideanSpace ℝ (Fin (d + 1))) -
          EuclideanSpace.single v (1 : ℝ)) =
        (1 / Real.sqrt 2 : ℝ) •
        ((EuclideanSpace.single u' (1 : ℝ) : EuclideanSpace ℝ (Fin (d + 1))) -
          EuclideanSpace.single v' (1 : ℝ)) := by
      simpa only [rawSimplexVec, ← smul_sub, sub_sub_sub_cancel_right] using hraw
    exact smul_right_injective _ (one_div_ne_zero (Real.sqrt_ne_zero'.mpr two_pos)) hsmul
  have hu : u = u' := by
    have hval := congrArg (fun x : EuclideanSpace ℝ (Fin (d + 1)) ↦ x u) hsingle
    simp only [PiLp.sub_apply, PiLp.single_apply] at hval
    by_contra huu'
    split_ifs at hval <;> first | contradiction | linarith
  subst hu
  have hv : v = v' := by
    have hval := congrArg (fun x : EuclideanSpace ℝ (Fin (d + 1)) ↦ x v) hsingle
    simp only [PiLp.sub_apply, PiLp.single_apply] at hval
    by_contra hvv'
    split_ifs at hval <;> linarith
  subst hv
  rfl

/-- Exact cardinality of the nonzero difference set `(S - S) \ {0}` of
`S := regularUnitSimplexVertices d`: all `d * (d + 1)` ordered differences of distinct vertices are
distinct. -/
theorem card_regularUnitSimplexDiffSet (d : ℕ) :
    #((regularUnitSimplexVertices d - regularUnitSimplexVertices d) \ {0}) = d * (d + 1) := by
  classical
  have himg : (regularUnitSimplexVertices d - regularUnitSimplexVertices d) \ {0} =
      (univ : Finset (Fin (d + 1))).offDiag.image
        (fun p ↦ regularUnitSimplexVertex d p.1 - regularUnitSimplexVertex d p.2) := by
    ext z
    simp only [mem_sdiff, mem_sub, mem_singleton, mem_image, Prod.exists, mem_offDiag, mem_univ,
      true_and, regularUnitSimplexVertices_def]
    constructor
    · rintro ⟨⟨_, ⟨j, rfl⟩, _, ⟨k, rfl⟩, rfl⟩, hz0⟩
      exact ⟨j, k, fun hjk ↦ hz0 (by simp [hjk]), rfl⟩
    · rintro ⟨j, k, hjk, rfl⟩
      refine ⟨⟨_, ⟨j, rfl⟩, _, ⟨k, rfl⟩, rfl⟩, ?_⟩
      intro hz0
      exact hjk (regularUnitSimplexVertex_injective d (sub_eq_zero.mp hz0))
  rw [himg, Finset.card_image_of_injOn (injOn_sub_regularUnitSimplexVertex d),
    Finset.offDiag_card, Finset.card_fin]
  have hmul : (d + 1) * (d + 1) = d * (d + 1) + (d + 1) := by ring
  omega

/-- Finite difference-set $\Delta$-free density bound for `S := regularUnitSimplexVertices d`:
for `1 ≤ d`, `D := (S - S) \ {0}` satisfies
`finsetDeltaFreeDensity d D ≤ ((2 * ((d + 1) ^ 2 / 4) : ℕ) : ℝ) / ((d * (d + 1) : ℕ) : ℝ)`. -/
theorem finsetDeltaFreeDensity_regularUnitSimplexDiff_le {d : ℕ} (hd : 1 ≤ d) :
    finsetDeltaFreeDensity d
      ((regularUnitSimplexVertices d - regularUnitSimplexVertices d) \ {0}) ≤
      ((2 * ((d + 1) ^ 2 / 4) : ℕ) : ℝ) / ((d * (d + 1) : ℕ) : ℝ) := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  let S := regularUnitSimplexVertices d
  let D : Finset E := (S - S) \ {0}
  have hD_card : #D = d * (d + 1) := card_regularUnitSimplexDiffSet d
  have hD_pos : 0 < #D := by
    rw [hD_card]
    exact Nat.mul_pos hd (Nat.succ_pos d)
  have hD_ne : D.Nonempty := Finset.card_pos.mp hD_pos
  rw [finsetDeltaFreeDensity_le_iff_finset hD_ne (by positivity)]
  intro A hAD hA
  let s := regularUnitSimplexVertex d
  let G : Digraph (Fin (d + 1)) := ⟨fun j k ↦ s j - s k ∈ A⟩
  have htri : IsDirectedTriangleFree G :=
    isDirectedTriangleFree_iff.mpr fun i j k hij hjk hki ↦
      hA hij hjk hki (by abel)
  have hA_le_arc : #A ≤ G.arcCount := by
    rw [Digraph.arcCount_eq_card_filter]
    have hsub : A ⊆
        (univ.filter fun p : Fin (d + 1) × Fin (d + 1) ↦ G.Adj p.1 p.2).image
          (fun p ↦ s p.1 - s p.2) := by
      intro z hz
      have hzD : z ∈ D := hAD hz
      simp only [D, S, mem_sdiff, mem_sub, mem_singleton,
        regularUnitSimplexVertices_def, mem_image, mem_univ, true_and] at hzD
      rcases hzD with ⟨⟨_, ⟨j, rfl⟩, _, ⟨k, rfl⟩, rfl⟩, _⟩
      exact mem_image.mpr ⟨(j, k), mem_filter.mpr ⟨mem_univ _, hz⟩, rfl⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have harc_bound : G.arcCount ≤ 2 * ((d + 1) ^ 2 / 4) := by
    simpa [Fintype.card_fin] using arcCount_le_two_mul_sq_div_four G htri
  have hA_bound : (#A : ℝ) ≤ ((2 * ((d + 1) ^ 2 / 4) : ℕ) : ℝ) := by
    exact_mod_cast hA_le_arc.trans harc_bound
  rw [hD_card]
  exact div_le_div_of_nonneg_right hA_bound (by positivity)

/-- Floor-ratio upper bound on the spherical $\Delta$-free density $\tau(\mathbb{S}^{d-1})$ for
`1 ≤ d`: `sphereDeltaFreeDensity d ≤ ((2 * ((d + 1) ^ 2 / 4) : ℕ) : ℝ) / ((d * (d + 1) : ℕ) : ℝ)`.
-/
theorem sphereDeltaFreeDensity_le_floor_div {d : ℕ} (hd : 1 ≤ d) :
    sphereDeltaFreeDensity d ≤
      ((2 * ((d + 1) ^ 2 / 4) : ℕ) : ℝ) / ((d * (d + 1) : ℕ) : ℝ) := by
  let V := regularUnitSimplexVertices d
  let G : Digraph V := (⊤ : Digraph V).loopless
  have hV_card : Fintype.card V = d + 1 := by
    rw [Fintype.card_coe, card_regularUnitSimplexVertices]
  have hunit : IsUnitDistanceDigraph V G := by
    rw [isUnitDistanceDigraph_iff]
    intro u v huv
    have hne : (u : EuclideanSpace ℝ (Fin d)) ≠ (v : EuclideanSpace ℝ (Fin d)) :=
      Subtype.coe_ne_coe.mpr (Digraph.loopless_adj ⊤ u v |>.mp huv).2
    exact norm_sub_regularUnitSimplexVertices u.2 v.2 hne
  have harc : G.arcCount = d * (d + 1) := by
    rw [Digraph.arcCount_loopless_top, hV_card, Nat.add_sub_cancel, Nat.mul_comm]
  have hpos : 0 < G.arcCount := by
    rw [harc]
    exact Nat.mul_pos hd (Nat.succ_pos d)
  obtain ⟨H, _, hHtri, hHarc⟩ := exists_le_isDirectedTriangleFree_arcCount_eq G
  have hmax_le : maxTriangleFreeArcCount G ≤ 2 * ((d + 1) ^ 2 / 4) := by
    rw [← hHarc, ← hV_card]
    exact arcCount_le_two_mul_sq_div_four H hHtri
  have hmax_le_R : (maxTriangleFreeArcCount G : ℝ) ≤ ((2 * ((d + 1) ^ 2 / 4) : ℕ) : ℝ) := by
    exact_mod_cast hmax_le
  calc sphereDeltaFreeDensity d
      ≤ unitDistTriangleFreeRatio d :=
        sphereDeltaFreeDensity_le_unitDistTriangleFreeRatio hd
    _ ≤ (maxTriangleFreeArcCount G : ℝ) / (G.arcCount : ℝ) :=
        unitDistTriangleFreeRatio_le hunit hpos
    _ = (maxTriangleFreeArcCount G : ℝ) / ((d * (d + 1) : ℕ) : ℝ) := by rw [harc]
    _ ≤ ((2 * ((d + 1) ^ 2 / 4) : ℕ) : ℝ) / ((d * (d + 1) : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right hmax_le_R (by positivity)

private lemma floor_div_eq_piecewise {d : ℕ} (hd : 1 ≤ d) :
    ((2 * ((d + 1) ^ 2 / 4) : ℕ) : ℝ) / ((d * (d + 1) : ℕ) : ℝ) =
      if Odd d then 1 / 2 + 1 / (2 * (d : ℝ)) else 1 / 2 + 1 / (2 * ((d : ℝ) + 1)) := by
  split_ifs with hodd
  · obtain ⟨k, rfl⟩ := hodd
    have hnum : 2 * ((2 * k + 1 + 1) ^ 2 / 4) = 2 * (k + 1) ^ 2 := by
      have hsq : (2 * k + 1 + 1) ^ 2 = 4 * (k + 1) ^ 2 := by ring
      rw [hsq]
      omega
    rw [hnum]
    push_cast
    have hd_ne : (2 : ℝ) * k + 1 ≠ 0 := by positivity
    have hk_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  · obtain ⟨k, rfl⟩ := Nat.not_odd_iff_even.mp hodd
    have hk1 : 1 ≤ k := by omega
    have htwo : k + k = 2 * k := by ring
    rw [htwo]
    have hnum : 2 * ((2 * k + 1) ^ 2 / 4) = 2 * (k * (k + 1)) := by
      have hsq : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
      rw [hsq]
      omega
    rw [hnum]
    push_cast
    have hk_ne : (k : ℝ) ≠ 0 := by positivity
    have hd1_ne : (2 : ℝ) * k + 1 ≠ 0 := by positivity
    field_simp
    ring

/-- **Spherical $\Delta$-free upper bound**: for every positive dimension `1 ≤ d`,
$\tau(\mathbb{S}^{d-1}) \le \frac{1}{2} + \frac{1}{2d}$ when `d` is odd and
$\tau(\mathbb{S}^{d-1}) \le \frac{1}{2} + \frac{1}{2(d + 1)}$ when `d` is even. -/
theorem sphereDeltaFreeDensity_le {d : ℕ} (hd : 1 ≤ d) :
    sphereDeltaFreeDensity d ≤
      if Odd d then 1 / 2 + 1 / (2 * (d : ℝ)) else 1 / 2 + 1 / (2 * ((d : ℝ) + 1)) :=
  (sphereDeltaFreeDensity_le_floor_div hd).trans_eq (floor_div_eq_piecewise hd)

/-- **Open hemisphere lower bound**: for every positive dimension `1 ≤ d`,
`1 / 2 ≤ sphereDeltaFreeDensity d` ($\tau(\mathbb{S}^{d-1}) \ge 1 / 2$). -/
theorem half_le_sphereDeltaFreeDensity {d : ℕ} (hd : 1 ≤ d) :
    (1 / 2 : ℝ) ≤ sphereDeltaFreeDensity d := by
  let E := EuclideanSpace ℝ (Fin d)
  let i₀ : Fin d := ⟨0, hd⟩
  let e : Metric.sphere (0 : E) 1 :=
    ⟨-EuclideanSpace.single i₀ (1 : ℝ), by
      rw [mem_sphere_zero_iff_norm, norm_neg]
      exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).norm_eq_one i₀⟩
  let H : Set (Metric.sphere (0 : E) 1) := {u | 0 < (u : E) i₀}
  have hHm : MeasurableSet H :=
    (isOpen_lt continuous_const
      ((EuclideanSpace.proj i₀).continuous.comp continuous_subtype_val)).measurableSet
  have hH_df : IsDeltaFree (((↑) : Metric.sphere (0 : E) 1 → E) '' H) := by
    refine (isDeltaFree_setOf_pos
      (EuclideanSpace.proj (𝕜 := ℝ) i₀).toLinearMap.toAddMonoidHom).mono ?_
    rintro _ ⟨u, hu, rfl⟩
    exact hu
  have hpre : TauCeti.sphereDirection e ⁻¹' H = {x : E | 0 < x i₀} := by
    ext x
    by_cases hx : x = 0
    · subst hx
      simp [H, e]
    · simp only [Set.mem_preimage, H, Set.mem_ofPred_eq,
        TauCeti.coe_sphereDirection_of_ne_zero e hx, NormedSpace.normalize]
      change 0 < ‖x‖⁻¹ * x i₀ ↔ 0 < x i₀
      exact mul_pos_iff_of_pos_left (inv_pos.mpr (norm_pos_iff.mpr hx))
  have hmeas_H : (TauCeti.Probability.uniformSphereMeasure E).real H = 1 / 2 := by
    rw [← TauCeti.Probability.stdGaussian_map_sphereDirection e,
      map_measureReal_apply (TauCeti.measurable_sphereDirection e) hHm, hpre]
    exact stdGaussian_real_posHalfSpace hd
  rw [← hmeas_H]
  exact uniformSphereMeasure_real_le_sphereDeltaFreeDensity hHm hH_df

end Papers.arxiv_2607_07991
