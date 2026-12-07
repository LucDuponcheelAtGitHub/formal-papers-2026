module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changhao He, Xiaojuan Zhang, Francois Chin
   Po Shin, "A Unified Dual Framework for Sparse-Array Near-Field Beam Focusing With Spatial
   Interference Suppression", arXiv:2607.10764 (v1), https://arxiv.org/abs/2607.10764v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Array Geometry, Near-Field Spherical-Wave Channel, and Constant-Modulus Torus

This module formalizes Section II-A of `arXiv:2607.10764v1` under standard
Lean axioms, covering the three-dimensional sparse-array geometry, spherical-wave near-field
steering vectors, two-tier hierarchical per-platform beamforming, and the constant-modulus hardware
torus manifold:

1. **Geometry and Protection Region (Section II-A)**:
   - Ground and airborne protection region union `protectionRegionUnion` and
     compactness inheritance `isCompact_protectionRegionUnion`.
   - Sparse-array aperture span `apertureSpan`, pairwise baseline bound `norm_sub_le_apertureSpan`,
     altitude ratio `altitudeRatio`, main-lobe radius `mainLobeRadius`, carrier wavenumber
     `wavenumber`, and element-to-field-point range `elemRange`.
2. **Spherical-Wave Near-Field Channel and Two-Tier Hierarchical Model (Section II-A)**:
   - Spherical-wave near-field steering vector `nearFieldSteeringVec`, component modulus
     `norm_nearFieldSteeringVec_apply`, non-vanishing and continuity on domains disjoint from array
     elements (`nearFieldSteeringVec_apply_ne_zero`, `nearFieldSteeringVec_ne_zero`,
     `continuousOn_nearFieldSteeringVec`).
   - Scalar near-field `nearField` and explicit spherical-wave superposition expansion
     `nearField_nearFieldSteeringVec_eq_sum`.
   - Squared $\ell_2$ norm `vecNormSq`, target-matched local platform weight `localMatchedWeight`,
     per-platform array factor `platformArrayFactor`, and two-tier hierarchical effective steering
     vector `hierarchicalSteeringVec`.
3. **Constant-Modulus Hardware Manifold (Section II-A.1)**:
   - Per-element constant-modulus torus `constantModulusManifold`, uniform-power torus
     `uniformConstantModulusManifold`, total transmit power identities
     (`vecNormSq_eq_sum_of_mem_constantModulusManifold`,
     `vecNormSq_eq_of_mem_uniformConstantModulusManifold`), and explicit homeomorphism
     `constantModulusHomeomorphPiCircle` onto the canonical product torus `Fin M → Circle`.

## Main declarations

- `Papers.arxiv_2607_10764.protectionRegionUnion`,
  `Papers.arxiv_2607_10764.isCompact_protectionRegionUnion`,
  `Papers.arxiv_2607_10764.apertureSpan`, `Papers.arxiv_2607_10764.norm_sub_le_apertureSpan`,
  `Papers.arxiv_2607_10764.altitudeRatio`, `Papers.arxiv_2607_10764.mainLobeRadius`,
  `Papers.arxiv_2607_10764.mainLobeRadiusStandoff`,
  `Papers.arxiv_2607_10764.mainLobeRadiusStandoff_eq_mainLobeRadius`,
  `Papers.arxiv_2607_10764.wavenumber`, `Papers.arxiv_2607_10764.elemRange`.
- `Papers.arxiv_2607_10764.nearFieldSteeringVec`,
  `Papers.arxiv_2607_10764.norm_nearFieldSteeringVec_apply`,
  `Papers.arxiv_2607_10764.continuousOn_nearFieldSteeringVec`,
  `Papers.arxiv_2607_10764.nearField`,
  `Papers.arxiv_2607_10764.nearField_nearFieldSteeringVec_eq_sum`,
  `Papers.arxiv_2607_10764.vecNormSq`, `Papers.arxiv_2607_10764.localMatchedWeight`,
  `Papers.arxiv_2607_10764.vecNormSq_localMatchedWeight`,
  `Papers.arxiv_2607_10764.platformArrayFactor`,
  `Papers.arxiv_2607_10764.platformArrayFactor_self`,
  `Papers.arxiv_2607_10764.hierarchicalSteeringVec`.
- `Papers.arxiv_2607_10764.constantModulusManifold`,
  `Papers.arxiv_2607_10764.uniformConstantModulusManifold`,
  `Papers.arxiv_2607_10764.vecNormSq_eq_sum_of_mem_constantModulusManifold`,
  `Papers.arxiv_2607_10764.vecNormSq_eq_of_mem_uniformConstantModulusManifold`,
  `Papers.arxiv_2607_10764.constantModulusHomeomorphPiCircle`.

## Source correspondence

Anchored to `_used_paper_TWC_FULL.tex`:

- System geometry and near-collinear regime (Section II-A, lines 843–1163):
  `protectionRegionUnion`, `isCompact_protectionRegionUnion`, `apertureSpan`,
  `altitudeRatio`, `mainLobeRadius`, `mainLobeRadiusStandoff`, `wavenumber`, `elemRange`.
- Near-field channel Eq. (1)–(3) (Section II-A, lines 1027–1053): `nearFieldSteeringVec`,
  `nearField`, `nearField_nearFieldSteeringVec_eq_sum`, `vecNormSq`, `localMatchedWeight`,
  `platformArrayFactor`, `hierarchicalSteeringVec`.
- Section II-A.1 (lines 1190–1206): `constantModulusManifold`, `uniformConstantModulusManifold`,
  `vecNormSq_eq_sum_of_mem_constantModulusManifold`,
  `vecNormSq_eq_of_mem_uniformConstantModulusManifold`, `constantModulusHomeomorphPiCircle`.

## Formalization Notes

Provides both the target-altitude convention `mainLobeRadius lam h_t D = lam * h_t / D` and the
array-to-target standoff convention `mainLobeRadiusStandoff lam h_s h_t D = lam * (h_s - h_t) / D`
with equivalence `mainLobeRadiusStandoff_eq_mainLobeRadius`.
-/

public section

namespace Papers.arxiv_2607_10764

open Set
open scoped ComplexConjugate Topology

/-! ### 1. Geometry and Protection Region (Section II-A) -/

/-- The full protection region $\mathcal{G} = \mathcal{G}_{\mathrm{gnd}} \cup
\mathcal{G}_{\mathrm{air}} \subset \mathbb{R}^3$ combining the near-ground terrestrial protection
region and the airborne sidelobe protection region. -/
def protectionRegionUnion (G_gnd G_air : Set (EuclideanSpace ℝ (Fin 3))) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  G_gnd ∪ G_air

theorem protectionRegionUnion_def (G_gnd G_air : Set (EuclideanSpace ℝ (Fin 3))) :
    protectionRegionUnion G_gnd G_air = G_gnd ∪ G_air := by
  rfl

@[simp, grind =]
theorem mem_protectionRegionUnion_iff {G_gnd G_air : Set (EuclideanSpace ℝ (Fin 3))}
    {q : EuclideanSpace ℝ (Fin 3)} :
    q ∈ protectionRegionUnion G_gnd G_air ↔ q ∈ G_gnd ∨ q ∈ G_air := by
  rfl

/-- The combined protection region `protectionRegionUnion G_gnd G_air` is compact whenever both
sub-regions `G_gnd` and `G_air` are compact. -/
theorem isCompact_protectionRegionUnion {G_gnd G_air : Set (EuclideanSpace ℝ (Fin 3))}
    (h_gnd : IsCompact G_gnd) (h_air : IsCompact G_air) :
    IsCompact (protectionRegionUnion G_gnd G_air) :=
  h_gnd.union h_air

/-- The sparse-array aperture span $D = \max_{m, n} \|p_m - p_n\|$ of an $M$-element array with
element positions $p : \mathrm{Fin}\, M \to \mathbb{R}^3$. -/
noncomputable def apertureSpan {M : ℕ} [NeZero M] (p : Fin M → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun mn : Fin M × Fin M ↦ ‖p mn.1 - p mn.2‖

theorem apertureSpan_def {M : ℕ} [NeZero M] (p : Fin M → EuclideanSpace ℝ (Fin 3)) :
    apertureSpan p =
      Finset.univ.sup' Finset.univ_nonempty fun mn : Fin M × Fin M ↦ ‖p mn.1 - p mn.2‖ := by
  rfl

/-- Every pairwise inter-element distance $\|p_m - p_n\|$ is bounded above by `apertureSpan p`. -/
theorem norm_sub_le_apertureSpan {M : ℕ} [NeZero M] (p : Fin M → EuclideanSpace ℝ (Fin 3))
    (m n : Fin M) : ‖p m - p n‖ ≤ apertureSpan p :=
  Finset.le_sup' (f := fun mn : Fin M × Fin M ↦ ‖p mn.1 - p mn.2‖) (Finset.mem_univ (m, n))

/-- The aperture span `apertureSpan p` is non-negative. -/
theorem apertureSpan_nonneg {M : ℕ} [NeZero M] (p : Fin M → EuclideanSpace ℝ (Fin 3)) :
    0 ≤ apertureSpan p :=
  (norm_nonneg (p 0 - p 0)).trans (norm_sub_le_apertureSpan p 0 0)

/-- The dimensionless altitude ratio $\eta = h_t / h_s$ between target altitude $h_t$ and
satellite array altitude $h_s$. -/
noncomputable def altitudeRatio (h_t h_s : ℝ) : ℝ :=
  h_t / h_s

theorem altitudeRatio_def (h_t h_s : ℝ) :
    altitudeRatio h_t h_s = h_t / h_s := by
  rfl

/-- The main-lobe radius $r_{\mathrm{ML}} = \lambda h_t / D$ at target altitude $h_t$ for carrier
wavelength $\lambda$ and aperture span $D$. -/
noncomputable def mainLobeRadius (lam h_t D : ℝ) : ℝ :=
  lam * h_t / D

theorem mainLobeRadius_def (lam h_t D : ℝ) :
    mainLobeRadius lam h_t D = lam * h_t / D := by
  rfl

/-- Alternative vertical-standoff main-lobe radius convention
$r_{\mathrm{ML}}^{\mathrm{st}} = \lambda (h_s - h_t) / D$ measured using the array-to-target
vertical separation $h_s - h_t$. -/
noncomputable def mainLobeRadiusStandoff (lam h_s h_t D : ℝ) : ℝ :=
  lam * (h_s - h_t) / D

theorem mainLobeRadiusStandoff_def (lam h_s h_t D : ℝ) :
    mainLobeRadiusStandoff lam h_s h_t D = lam * (h_s - h_t) / D := by
  rfl

theorem mainLobeRadiusStandoff_eq_mainLobeRadius (lam h_s h_t D : ℝ) :
    mainLobeRadiusStandoff lam h_s h_t D = mainLobeRadius lam (h_s - h_t) D := by
  rfl

/-- The carrier wavenumber $k = 2\pi / \lambda$ associated with wavelength $\lambda$. -/
noncomputable def wavenumber (lam : ℝ) : ℝ :=
  2 * Real.pi / lam

theorem wavenumber_def (lam : ℝ) :
    wavenumber lam = 2 * Real.pi / lam := by
  rfl

/-- The carrier wavenumber $k = 2\pi / \lambda$ is strictly positive whenever $\lambda > 0$. -/
theorem wavenumber_pos {lam : ℝ} (hlam : 0 < lam) :
    0 < wavenumber lam := by
  rw [wavenumber_def]
  positivity

/-- The Euclidean range $r_m(q) = \|q - p_m\|$ from transmit element $m$ at position $p_m$ to
field point $q \in \mathbb{R}^3$. -/
noncomputable def elemRange {M : ℕ} (p : Fin M → EuclideanSpace ℝ (Fin 3))
    (q : EuclideanSpace ℝ (Fin 3)) (m : Fin M) : ℝ :=
  ‖q - p m‖

theorem elemRange_def {M : ℕ} (p : Fin M → EuclideanSpace ℝ (Fin 3))
    (q : EuclideanSpace ℝ (Fin 3)) :
    elemRange p q = fun m ↦ ‖q - p m‖ := by
  rfl

@[simp, grind =]
theorem elemRange_apply {M : ℕ} (p : Fin M → EuclideanSpace ℝ (Fin 3))
    (q : EuclideanSpace ℝ (Fin 3)) (m : Fin M) :
    elemRange p q m = ‖q - p m‖ := by
  rfl

/-- The element-to-field-point range `elemRange p q m` is always non-negative. -/
theorem elemRange_nonneg {M : ℕ} (p : Fin M → EuclideanSpace ℝ (Fin 3))
    (q : EuclideanSpace ℝ (Fin 3)) (m : Fin M) :
    0 ≤ elemRange p q m :=
  norm_nonneg (q - p m)

/-- The element-to-field-point range `elemRange p q m` is strictly positive if and only if the
field point $q$ is distinct from the element position $p_m$. -/
theorem elemRange_pos_iff {M : ℕ} {p : Fin M → EuclideanSpace ℝ (Fin 3)}
    {q : EuclideanSpace ℝ (Fin 3)} {m : Fin M} :
    0 < elemRange p q m ↔ q ≠ p m := by
  rw [elemRange_apply, norm_pos_iff, sub_ne_zero]

/-! ### 2. Spherical-Wave Near-Field Channel and Two-Tier Hierarchical Model (Section II-A) -/

/-- The spherical-wave near-field steering vector $a(q) \in \mathbb{C}^M$ with components
$[a(q)]_m = e^{j k r_m(q)} / r_m(q)$, where $r_m(q) = \|q - p_m\|$. -/
noncomputable def nearFieldSteeringVec {M : ℕ} (p : Fin M → EuclideanSpace ℝ (Fin 3)) (k : ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) : Fin M → ℂ :=
  fun m ↦ Complex.exp (Complex.I * (k : ℂ) * (elemRange p q m : ℂ)) / (elemRange p q m : ℂ)

theorem nearFieldSteeringVec_def {M : ℕ} (p : Fin M → EuclideanSpace ℝ (Fin 3)) (k : ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) :
    nearFieldSteeringVec p k q =
      fun m ↦ Complex.exp (Complex.I * (k : ℂ) * (elemRange p q m : ℂ)) /
        (elemRange p q m : ℂ) := by
  rfl

@[simp, grind =]
theorem nearFieldSteeringVec_apply {M : ℕ} (p : Fin M → EuclideanSpace ℝ (Fin 3)) (k : ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) (m : Fin M) :
    nearFieldSteeringVec p k q m =
      Complex.exp (Complex.I * (k : ℂ) * (elemRange p q m : ℂ)) / (elemRange p q m : ℂ) := by
  rfl

private theorem norm_exp_I_mul_ofReal (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

/-- The modulus of the $m$-th component of `nearFieldSteeringVec p k q` equals the inverse
distance $r_m(q)^{-1} = \|q - p_m\|^{-1}$. -/
theorem norm_nearFieldSteeringVec_apply {M : ℕ} (p : Fin M → EuclideanSpace ℝ (Fin 3)) (k : ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) (m : Fin M) :
    ‖nearFieldSteeringVec p k q m‖ = (elemRange p q m)⁻¹ := by
  rw [nearFieldSteeringVec_apply, norm_div]
  have hexp : ‖Complex.exp (Complex.I * (k : ℂ) * (elemRange p q m : ℂ))‖ = 1 := by
    have hmul : Complex.I * (k : ℂ) * (elemRange p q m : ℂ) =
        Complex.I * ((k * elemRange p q m : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hmul, norm_exp_I_mul_ofReal]
  rw [hexp, Complex.norm_real, Real.norm_of_nonneg (elemRange_nonneg p q m), one_div]

/-- The $m$-th component of `nearFieldSteeringVec p k q` is non-zero whenever $q \neq p_m$. -/
theorem nearFieldSteeringVec_apply_ne_zero {M : ℕ} {p : Fin M → EuclideanSpace ℝ (Fin 3)}
    (k : ℝ) {q : EuclideanSpace ℝ (Fin 3)} {m : Fin M} (hq : q ≠ p m) :
    nearFieldSteeringVec p k q m ≠ 0 := by
  rw [nearFieldSteeringVec_apply]
  refine div_ne_zero (Complex.exp_ne_zero _) ?_
  exact Complex.ofReal_ne_zero.mpr (elemRange_pos_iff.mpr hq).ne'

/-- The near-field steering vector `nearFieldSteeringVec p k q` is non-zero whenever $M > 0$ and
$q$ does not coincide with any transmit element position $p_m$. -/
theorem nearFieldSteeringVec_ne_zero {M : ℕ} [NeZero M] {p : Fin M → EuclideanSpace ℝ (Fin 3)}
    (k : ℝ) {q : EuclideanSpace ℝ (Fin 3)} (hq : ∀ m, q ≠ p m) :
    nearFieldSteeringVec p k q ≠ 0 := by
  intro h
  exact nearFieldSteeringVec_apply_ne_zero k (hq 0) (congrFun h 0)

/-- The near-field steering vector map $q \mapsto a(q)$ is continuous on any region
$\mathcal{G} \subset \mathbb{R}^3$ disjoint from the array element positions $\{p_m\}_{m=1}^M$. -/
theorem continuousOn_nearFieldSteeringVec {M : ℕ} (p : Fin M → EuclideanSpace ℝ (Fin 3)) (k : ℝ)
    {G : Set (EuclideanSpace ℝ (Fin 3))} (hG : ∀ q ∈ G, ∀ m, q ≠ p m) :
    ContinuousOn (nearFieldSteeringVec p k) G := by
  rw [continuousOn_pi]
  intro m
  simp_rw [nearFieldSteeringVec_apply]
  have hr : Continuous fun q : EuclideanSpace ℝ (Fin 3) ↦ (elemRange p q m : ℂ) :=
    Complex.continuous_ofReal.comp ((continuous_id.sub continuous_const).norm)
  have hexp : Continuous fun q : EuclideanSpace ℝ (Fin 3) ↦
      Complex.exp (Complex.I * (k : ℂ) * (elemRange p q m : ℂ)) :=
    Complex.continuous_exp.comp (continuous_const.mul hr)
  refine hexp.continuousOn.div hr.continuousOn ?_
  intro q hq
  exact Complex.ofReal_ne_zero.mpr (elemRange_pos_iff.mpr (hG q hq m)).ne'

/-- The scalar near-field $E(q) = a(q)^H w$ produced at field point $q$ by complex array weights
$w \in \mathbb{C}^M$ under steering vector map $a : Q \to \mathrm{Fin}\, M \to \mathbb{C}$. -/
def nearField {M : ℕ} {Q : Type*} (a : Q → Fin M → ℂ) (w : Fin M → ℂ) (q : Q) : ℂ :=
  star (a q) ⬝ᵥ w

theorem nearField_def {M : ℕ} {Q : Type*} (a : Q → Fin M → ℂ) (w : Fin M → ℂ) :
    nearField a w = fun q ↦ star (a q) ⬝ᵥ w := by
  rfl

@[simp, grind =]
theorem nearField_apply {M : ℕ} {Q : Type*} (a : Q → Fin M → ℂ) (w : Fin M → ℂ) (q : Q) :
    nearField a w q = star (a q) ⬝ᵥ w := by
  rfl

/-- Under the spherical-wave steering vector `nearFieldSteeringVec p k`, the scalar near-field
$E(q) = a(q)^H w$ expands as the coherent spherical-wave superposition
$\sum_{m=1}^M w_m e^{-j k \|q - p_m\|} / \|q - p_m\|$. -/
theorem nearField_nearFieldSteeringVec_eq_sum {M : ℕ} (p : Fin M → EuclideanSpace ℝ (Fin 3))
    (k : ℝ) (w : Fin M → ℂ) (q : EuclideanSpace ℝ (Fin 3)) :
    nearField (nearFieldSteeringVec p k) w q =
      ∑ m : Fin M, w m *
        (Complex.exp (-Complex.I * (k : ℂ) * (elemRange p q m : ℂ)) / (elemRange p q m : ℂ)) := by
  rw [nearField_apply, dotProduct]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Pi.star_apply, nearFieldSteeringVec_apply, star_div₀, RCLike.star_def, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  ring

/-- The squared $\ell_2$ norm $\|w\|_2^2 = \sum_{m=1}^M |w_m|^2$ of a complex beamforming weight
vector $w \in \mathbb{C}^M$. -/
noncomputable def vecNormSq {M : ℕ} (w : Fin M → ℂ) : ℝ :=
  ∑ m : Fin M, ‖w m‖ ^ 2

theorem vecNormSq_def {M : ℕ} (w : Fin M → ℂ) :
    vecNormSq w = ∑ m : Fin M, ‖w m‖ ^ 2 := by
  rfl

/-- The squared $\ell_2$ norm `vecNormSq w` is non-negative. -/
theorem vecNormSq_nonneg {M : ℕ} (w : Fin M → ℂ) :
    0 ≤ vecNormSq w :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The squared $\ell_2$ norm `vecNormSq w` vanishes if and only if $w = 0$. -/
theorem vecNormSq_eq_zero_iff {M : ℕ} {w : Fin M → ℂ} :
    vecNormSq w = 0 ↔ w = 0 := by
  rw [vecNormSq_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp [funext_iff]

/-- The squared $\ell_2$ norm `vecNormSq w` is strictly positive if and only if $w \neq 0$. -/
theorem vecNormSq_pos_iff {M : ℕ} {w : Fin M → ℂ} :
    0 < vecNormSq w ↔ w ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (vecNormSq_nonneg w), ne_comm, Ne, vecNormSq_eq_zero_iff]

/-- The Hermitian inner product $w^H w = \mathrm{star}\, w \cdot w$ equals `vecNormSq w` cast to
$\mathbb{C}$, and its real part equals `vecNormSq w`. -/
theorem star_dotProduct_self_eq_vecNormSq {M : ℕ} (w : Fin M → ℂ) :
    star w ⬝ᵥ w = (vecNormSq w : ℂ) ∧ (star w ⬝ᵥ w).re = vecNormSq w := by
  have h : star w ⬝ᵥ w = (vecNormSq w : ℂ) := by
    rw [dotProduct, vecNormSq_def, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Pi.star_apply, RCLike.star_def, Complex.conj_mul', Complex.ofReal_pow]
  exact ⟨h, by rw [h, Complex.ofReal_re]⟩

/-- Target-matched unit-norm local platform weight $w_m^{(\mathrm{loc})} =
a_{\mathrm{loc}} / \|a_{\mathrm{loc}}\|_2$ for a platform hosting $N$ co-located antennas with
local target steering vector $a_{\mathrm{loc}} \in \mathbb{C}^N$. -/
noncomputable def localMatchedWeight {N : ℕ} (a_loc : Fin N → ℂ) : Fin N → ℂ :=
  ((Real.sqrt (vecNormSq a_loc) : ℂ)⁻¹) • a_loc

theorem localMatchedWeight_def {N : ℕ} (a_loc : Fin N → ℂ) :
    localMatchedWeight a_loc = ((Real.sqrt (vecNormSq a_loc) : ℂ)⁻¹) • a_loc := by
  rfl

/-- The target-matched local platform weight `localMatchedWeight a_loc` has unit squared $\ell_2$
norm whenever $a_{\mathrm{loc}} \neq 0$. -/
theorem vecNormSq_localMatchedWeight {N : ℕ} {a_loc : Fin N → ℂ} (ha : a_loc ≠ 0) :
    vecNormSq (localMatchedWeight a_loc) = 1 := by
  have hpos : 0 < vecNormSq a_loc := vecNormSq_pos_iff.mpr ha
  rw [localMatchedWeight_def, vecNormSq_def]
  have hsum : (∑ m : Fin N, ‖((Real.sqrt (vecNormSq a_loc) : ℂ)⁻¹ • a_loc) m‖ ^ 2) =
      (Real.sqrt (vecNormSq a_loc))⁻¹ ^ 2 * vecNormSq a_loc := by
    rw [vecNormSq_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow]
  rw [hsum, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']

/-- The per-platform array factor
$G_m(q) = |a_m(q^\star)^H a_m(q)|^2 / \|a_m(q^\star)\|_2^2$ resulting from target-matched local
combining at platform $m$. -/
noncomputable def platformArrayFactor {N : ℕ} {Q : Type*} (a_m : Q → Fin N → ℂ)
    (q_star q : Q) : ℝ :=
  ‖star (a_m q_star) ⬝ᵥ a_m q‖ ^ 2 / vecNormSq (a_m q_star)

theorem platformArrayFactor_def {N : ℕ} {Q : Type*} (a_m : Q → Fin N → ℂ) (q_star q : Q) :
    platformArrayFactor a_m q_star q =
      ‖star (a_m q_star) ⬝ᵥ a_m q‖ ^ 2 / vecNormSq (a_m q_star) := by
  rfl

/-- The per-platform array factor `platformArrayFactor a_m q_star q` is non-negative. -/
theorem platformArrayFactor_nonneg {N : ℕ} {Q : Type*} (a_m : Q → Fin N → ℂ) (q_star q : Q) :
    0 ≤ platformArrayFactor a_m q_star q :=
  div_nonneg (sq_nonneg _) (vecNormSq_nonneg _)

/-- At the target location $q = q^\star$, the per-platform array factor equals the full local array
gain $\|a_m(q^\star)\|_2^2$ whenever $a_m(q^\star) \neq 0$. -/
theorem platformArrayFactor_self {N : ℕ} {Q : Type*} (a_m : Q → Fin N → ℂ) (q_star : Q)
    (ha : a_m q_star ≠ 0) :
    platformArrayFactor a_m q_star q_star = vecNormSq (a_m q_star) := by
  have hpos : 0 < vecNormSq (a_m q_star) := vecNormSq_pos_iff.mpr ha
  rw [platformArrayFactor_def, (star_dotProduct_self_eq_vecNormSq (a_m q_star)).1,
    Complex.norm_real, Real.norm_of_nonneg hpos.le, sq, mul_div_cancel_right₀ _ hpos.ne']

/-- The two-tier hierarchical effective steering vector with components
$[\tilde{a}(q)]_m = \sqrt{G_m(q)}\, [a(q)]_m$ incorporating the per-platform local array factors
$G_m(q)$. -/
noncomputable def hierarchicalSteeringVec {M : ℕ} {Q : Type*} (G_loc : Fin M → Q → ℝ)
    (a : Q → Fin M → ℂ) (q : Q) : Fin M → ℂ :=
  fun m ↦ (Real.sqrt (G_loc m q) : ℂ) * a q m

theorem hierarchicalSteeringVec_def {M : ℕ} {Q : Type*} (G_loc : Fin M → Q → ℝ)
    (a : Q → Fin M → ℂ) (q : Q) :
    hierarchicalSteeringVec G_loc a q = fun m ↦ (Real.sqrt (G_loc m q) : ℂ) * a q m := by
  rfl

@[simp, grind =]
theorem hierarchicalSteeringVec_apply {M : ℕ} {Q : Type*} (G_loc : Fin M → Q → ℝ)
    (a : Q → Fin M → ℂ) (q : Q) (m : Fin M) :
    hierarchicalSteeringVec G_loc a q m = (Real.sqrt (G_loc m q) : ℂ) * a q m := by
  rfl

/-! ### 3. Constant-Modulus Hardware Manifold (Section II-A.1) -/

/-- The constant-modulus torus manifold $\mathcal{M}_{\mathrm{CM}}(P) =
\{w \in \mathbb{C}^M \mid \forall m,\, |w_m| = \sqrt{P_m}\}$ prescribed by per-element transmit
power budgets $P : \mathrm{Fin}\, M \to \mathbb{R}$. -/
def constantModulusManifold {M : ℕ} (P : Fin M → ℝ) : Set (Fin M → ℂ) :=
  {w | ∀ m, ‖w m‖ = Real.sqrt (P m)}

theorem constantModulusManifold_def {M : ℕ} (P : Fin M → ℝ) :
    constantModulusManifold P = {w | ∀ m, ‖w m‖ = Real.sqrt (P m)} := by
  rfl

@[simp, grind =]
theorem mem_constantModulusManifold_iff {M : ℕ} {P : Fin M → ℝ} {w : Fin M → ℂ} :
    w ∈ constantModulusManifold P ↔ ∀ m, ‖w m‖ = Real.sqrt (P m) := by
  rfl

/-- The uniform-power constant-modulus manifold $\mathcal{M} = \{w \in \mathbb{C}^M \mid \forall m,
\, |w_m| = \sqrt{P_{\mathrm{tot}} / M}\}$ with equal per-element power $P_m = P_{\mathrm{tot}} / M$.
-/
noncomputable def uniformConstantModulusManifold (M : ℕ) (P_tot : ℝ) : Set (Fin M → ℂ) :=
  constantModulusManifold (fun _ : Fin M ↦ P_tot / (M : ℝ))

theorem uniformConstantModulusManifold_def (M : ℕ) (P_tot : ℝ) :
    uniformConstantModulusManifold M P_tot =
      constantModulusManifold (fun _ : Fin M ↦ P_tot / (M : ℝ)) := by
  rfl

@[simp, grind =]
theorem mem_uniformConstantModulusManifold_iff {M : ℕ} {P_tot : ℝ} {w : Fin M → ℂ} :
    w ∈ uniformConstantModulusManifold M P_tot ↔ ∀ m, ‖w m‖ = Real.sqrt (P_tot / (M : ℝ)) := by
  rfl

/-- Every weight vector $w$ on the constant-modulus manifold `constantModulusManifold P` with
non-negative per-element power budgets $P_m \ge 0$ has total transmit power
$\|w\|_2^2 = \sum_{m=1}^M P_m$. -/
theorem vecNormSq_eq_sum_of_mem_constantModulusManifold {M : ℕ} {P : Fin M → ℝ}
    (hP : ∀ m, 0 ≤ P m) {w : Fin M → ℂ} (hw : w ∈ constantModulusManifold P) :
    vecNormSq w = ∑ m, P m := by
  rw [vecNormSq_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [hw m, Real.sq_sqrt (hP m)]

/-- Every weight vector $w$ on the uniform constant-modulus manifold
`uniformConstantModulusManifold M P_tot` with $M > 0$ and $P_{\mathrm{tot}} \ge 0$ has total
transmit power $\|w\|_2^2 = P_{\mathrm{tot}}$. -/
theorem vecNormSq_eq_of_mem_uniformConstantModulusManifold {M : ℕ} [NeZero M] {P_tot : ℝ}
    (hP : 0 ≤ P_tot) {w : Fin M → ℂ} (hw : w ∈ uniformConstantModulusManifold M P_tot) :
    vecNormSq w = P_tot := by
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hP_div : ∀ _ : Fin M, 0 ≤ P_tot / (M : ℝ) := fun _ ↦ div_nonneg hP (Nat.cast_nonneg M)
  rw [vecNormSq_eq_sum_of_mem_constantModulusManifold hP_div hw,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel₀ P_tot hM]

/-- For strictly positive per-element power budgets $P_m > 0$, `constantModulusManifold P` is
canonically homeomorphic to the $M$-dimensional unit complex torus `Fin M → Circle` via coordinate
radial scaling $w_m \mapsto w_m / \sqrt{P_m}$. -/
noncomputable def constantModulusHomeomorphPiCircle {M : ℕ} {P : Fin M → ℝ}
    (hP : ∀ m, 0 < P m) : constantModulusManifold P ≃ₜ (Fin M → Circle) where
  toFun w m :=
    ⟨w.1 m / (Real.sqrt (P m) : ℂ), mem_sphere_zero_iff_norm.mpr (by
      rw [norm_div, w.2 m, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        div_self (Real.sqrt_pos.mpr (hP m)).ne'])⟩
  invFun u :=
    ⟨fun m ↦ (Real.sqrt (P m) : ℂ) * (u m : ℂ), fun m ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Circle.norm_coe,
        mul_one]⟩
  left_inv w := by
    ext m
    have hne : (Real.sqrt (P m) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hP m)).ne'
    exact mul_div_cancel₀ (w.1 m) hne
  right_inv u := by
    ext m
    have hne : (Real.sqrt (P m) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hP m)).ne'
    exact mul_div_cancel_left₀ (u m : ℂ) hne
  continuous_toFun := by
    refine continuous_pi fun m ↦ Continuous.subtype_mk ?_ _
    exact ((continuous_apply m).comp continuous_subtype_val).div_const _
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun m ↦ ?_) _
    exact continuous_const.mul (continuous_subtype_val.comp (continuous_apply m))

@[simp]
theorem constantModulusHomeomorphPiCircle_apply_coe {M : ℕ} {P : Fin M → ℝ}
    (hP : ∀ m, 0 < P m) (w : constantModulusManifold P) (m : Fin M) :
    ((constantModulusHomeomorphPiCircle hP w m) : ℂ) = w.1 m / (Real.sqrt (P m) : ℂ) := by
  rfl

@[simp]
theorem constantModulusHomeomorphPiCircle_symm_apply_coe {M : ℕ} {P : Fin M → ℝ}
    (hP : ∀ m, 0 < P m) (u : Fin M → Circle) (m : Fin M) :
    ((constantModulusHomeomorphPiCircle hP).symm u).1 m =
      (Real.sqrt (P m) : ℂ) * (u m : ℂ) := by
  rfl

end Papers.arxiv_2607_10764
