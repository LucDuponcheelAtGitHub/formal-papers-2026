module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Konrad Aguilar, Karina Behera, Katrine von Bornemann Hjelmborg, Tron Omland, Gregory Wickham,
Nicole Wu, Adam M. Yassine, "The Bures metric and the quantum metric on the density space of a
C*-algebra: the non-unital case", arXiv:2604.02117 (v2), https://arxiv.org/abs/2604.02117.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2604_02117.OnePointUnitization
public import Papers.arxiv_2604_02117.UnitizationTrace

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.GNS.Basic

/-!
# AF Quantum Metric Spaces and Continuous Bundles over One-Point Compactifications

This module establishes faithful-trace conditional expectations onto finite-dimensional
$*$-subalgebras, the Aguilar–Latrémolière (2015) and Aguilar (2019) compact quantum metric space
theorems for unital AF algebras and continuous $C(Y, A)$ bundles, Proposition `\label{p:comm-ex}`
for $C_0(X, A)$, the half-open interval $(a, b]$ metrization
`OnePoint (Set.Ioc a b) ≃ₜ Set.Icc a b`, and the concrete metrization of `OnePoint ℕ` on the
quantized interval with an $M_2(\mathbb{C})$ non-vacuity witness.

## Main declarations

* `afCondExp`, `afCondExp_eq_of_mem_of_inner`, `afCondExp_star`,
  `afCondExp_eq_smul_one_of_eq_bot`: faithful-trace orthogonal projection (conditional
  expectation) onto a finite-dimensional $*$-subalgebra.
* `afExtendedLipSeminorm`, `isUnitalCompactQuantumMetricSpace_af`,
  `isUnitalCompactQuantumMetricSpace_af_trace`: Aguilar–Latrémolière (2015, Theorem 3.5) compact
  quantum metric space theorem for unital AF algebras.
* `continuousAFExtendedLipSeminorm`, `isUnitalCompactQuantumMetricSpace_continuousAF`,
  `isUnitalCompactQuantumMetricSpace_continuousAF_trace`: Aguilar (2019, Theorem 3.10) compact
  quantum metric space theorem for $C(Y, A)$.
* `isQuantumLipschitzTriple_continuousAF`: Proposition `\label{p:comm-ex}` for $C_0(X, A)$ with
  pullback seminorm `comapLip` along `unitizationOnePointHom`.
* `onePointIocHomeomorphIcc`, `isQuantumLipschitzTriple_Ioc_continuousAF`: half-open interval
  metrization `OnePoint (Set.Ioc a b) ≃ₜ Set.Icc a b` preserving the Euclidean metric on $(a, b]$
  and immediate instantiation of Proposition `\label{p:comm-ex}`.
* `quantizedInterval`, `onePointNatHomeomorphQuantizedInterval`,
  `isQuantumLipschitzTriple_quantizedInterval_matrixTwo`: quantized-interval metrization of
  `OnePoint ℕ` and non-vacuity witness on $C_0(\mathbb{N}, M_2(\mathbb{C}))$.

## Source correspondence

Cites `main2.tex` (`arXiv:2604.02117v2`):
* `\label{p:comm-ex}`: `isQuantumLipschitzTriple_continuousAF`.
* Half-open interval example (`main2.tex` line 1009): `onePointIocHomeomorphIcc`,
  `onePointIocHomeomorphIcc_dist_coe`, `onePointIocHomeomorphIcc_dist_infty`,
  `isQuantumLipschitzTriple_Ioc_continuousAF`.
* Quantized-interval metrization (`main2.tex` lines 1009–1014): `quantizedInterval`,
  `isCompact_quantizedInterval`, `onePointNatHomeomorphQuantizedInterval`,
  `onePointNatHomeomorphQuantizedInterval_dist_coe`,
  `onePointNatHomeomorphQuantizedInterval_dist_infty`.
* Cited pillars: Aguilar–Latrémolière (2015, Theorem 3.5)
  (`isUnitalCompactQuantumMetricSpace_af`, `isUnitalCompactQuantumMetricSpace_af_trace`) and
  Aguilar (2019, Theorem 3.10) (`isUnitalCompactQuantumMetricSpace_continuousAF`,
  `isUnitalCompactQuantumMetricSpace_continuousAF_trace`).

## Formalization Notes

In `arXiv:2604.02117v2`, the proof of Proposition `\label{p:comm-ex}` (`main2.tex` lines 993–1000)
and the opening of Section `\label{s:quantized}` (`main2.tex` lines 1139–1152) state that
$(f, \alpha) \mapsto f_\infty + \alpha 1_{C(\overline{X}, A)}$ is a $*$-isomorphism onto all of
$C(\overline{X}, A)$ (and
$C(\overline{\mathbb{N}}, M_N(\mathbb{C})) = I_\infty \oplus \mathbb{C} 1$).
When $\dim_\mathbb{C} A \ge 2$ (`not_surjective_unitizationToOnePoint_matrixTwo`), constant maps
with non-scalar value at $\infty$ lie outside the range of `unitizationToOnePoint`
(`range_unitizationToOnePoint`); Proposition `\label{p:comm-ex}` holds verbatim upon restricting
$L_{\tilde{d}}^{A, \beta}$ to the minimal unitization via `comapLip` and `unitizationOnePointHom`.
-/

public section

open Set Filter WeakDual CStarAlgebra
open scoped CStarAlgebra ENNReal NNReal Topology ComplexOrder OnePoint ZeroAtInfty Matrix
  BoundedContinuousFunction

namespace Papers.arxiv_2604_02117

open scoped PointwiseOrder

section AFConditionalExpectation

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private lemma toGNS_injective {τ : A →P[ℂ] ℂ} (hτ : IsFaithful τ) :
    Function.Injective τ.toPositiveLinearMap.toGNS := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  have hnorm : ‖τ.toPositiveLinearMap.toPreGNS a‖ = 0 := by
    have hcoe := congrArg norm ha
    rw [PositiveLinearMap.toGNS_apply, UniformSpace.Completion.norm_coe, norm_zero] at hcoe
    exact hcoe
  have hsq : τ (star a * a) = 0 := by
    have h1 := PositiveLinearMap.preGNS_norm_sq τ.toPositiveLinearMap
      (τ.toPositiveLinearMap.toPreGNS a)
    rw [hnorm] at h1
    simpa using h1.symm
  exact hτ.eq_zero_of_star_mul_self hsq

private noncomputable def gnsRangeSubmodule (τ : A →P[ℂ] ℂ) (S : StarSubalgebra ℂ A) :
    Submodule ℂ τ.toPositiveLinearMap.GNS :=
  LinearMap.range ((τ.toPositiveLinearMap.toGNS : A →ₗ[ℂ] τ.toPositiveLinearMap.GNS).comp
    S.toSubalgebra.val.toLinearMap)

private noncomputable def gnsSubalgebraEquiv (τ : A →P[ℂ] ℂ) (hτ : IsFaithful τ)
    (S : StarSubalgebra ℂ A) : S ≃ₗ[ℂ] gnsRangeSubmodule τ S :=
  LinearEquiv.ofInjective
    ((τ.toPositiveLinearMap.toGNS : A →ₗ[ℂ] τ.toPositiveLinearMap.GNS).comp
      S.toSubalgebra.val.toLinearMap)
    ((toGNS_injective hτ).comp Subtype.coe_injective)

private lemma gnsRangeSubmodule_finite (τ : A →P[ℂ] ℂ) (hτ : IsFaithful τ)
    (S : StarSubalgebra ℂ A) [FiniteDimensional ℂ S] :
    FiniteDimensional ℂ (gnsRangeSubmodule τ S) :=
  Module.Finite.equiv (gnsSubalgebraEquiv τ hτ S)

/-- Orthogonal projection (conditional expectation) onto a finite-dimensional unital
$*$-subalgebra `S` of `A` with respect to the inner product induced by a faithful positive
continuous linear functional `τ`. -/
noncomputable def afCondExp (τ : A →P[ℂ] ℂ) (hτ : IsFaithful τ) (S : StarSubalgebra ℂ A)
    [FiniteDimensional ℂ S] : A →L[ℂ] A :=
  let f := τ.toPositiveLinearMap
  let K := gnsRangeSubmodule τ S
  let e := gnsSubalgebraEquiv τ hτ S
  have : FiniteDimensional ℂ K := gnsRangeSubmodule_finite τ hτ S
  have : CompleteSpace K := FiniteDimensional.completeSpace ℂ K
  let iS : S →L[ℂ] A :=
    { toLinearMap := S.toSubalgebra.val.toLinearMap, cont := continuous_subtype_val }
  iS.comp (e.symm.toContinuousLinearMap.comp (K.orthogonalProjectionOnto.comp f.toGNS))

private lemma toGNS_afCondExp (τ : A →P[ℂ] ℂ) (hτ : IsFaithful τ) (S : StarSubalgebra ℂ A)
    [FiniteDimensional ℂ S] (a : A) :
    τ.toPositiveLinearMap.toGNS (afCondExp τ hτ S a) =
      have : FiniteDimensional ℂ (gnsRangeSubmodule τ S) := gnsRangeSubmodule_finite τ hτ S
      have : CompleteSpace (gnsRangeSubmodule τ S) := FiniteDimensional.completeSpace ℂ _
      (gnsRangeSubmodule τ S).starProjection (τ.toPositiveLinearMap.toGNS a) := by
  let K := gnsRangeSubmodule τ S
  let e := gnsSubalgebraEquiv τ hτ S
  have : FiniteDimensional ℂ K := gnsRangeSubmodule_finite τ hτ S
  have : CompleteSpace K := FiniteDimensional.completeSpace ℂ K
  dsimp only [afCondExp, ContinuousLinearMap.comp_apply]
  have hT : ∀ s : S, τ.toPositiveLinearMap.toGNS (s : A) = (e s : τ.toPositiveLinearMap.GNS) :=
    fun _ ↦ rfl
  change τ.toPositiveLinearMap.toGNS
      ((e.symm (K.orthogonalProjectionOnto (τ.toPositiveLinearMap.toGNS a)) : S) : A) = _
  rw [hT, e.apply_symm_apply]
  exact (K.coe_orthogonalProjectionOnto_apply (τ.toPositiveLinearMap.toGNS a)).symm

/-- `afCondExp τ hτ S a` always belongs to `S`. -/
theorem afCondExp_mem (τ : A →P[ℂ] ℂ) (hτ : IsFaithful τ) (S : StarSubalgebra ℂ A)
    [FiniteDimensional ℂ S] (a : A) :
    afCondExp τ hτ S a ∈ S := by
  dsimp only [afCondExp, ContinuousLinearMap.comp_apply]
  exact SetLike.coe_mem _

/-- `afCondExp τ hτ S` fixes every element of `S`. -/
theorem afCondExp_eq_self_of_mem (τ : A →P[ℂ] ℂ) (hτ : IsFaithful τ) (S : StarSubalgebra ℂ A)
    [FiniteDimensional ℂ S] {a : A} (ha : a ∈ S) :
    afCondExp τ hτ S a = a := by
  have : FiniteDimensional ℂ (gnsRangeSubmodule τ S) := gnsRangeSubmodule_finite τ hτ S
  have : CompleteSpace (gnsRangeSubmodule τ S) := FiniteDimensional.completeSpace ℂ _
  exact toGNS_injective hτ ((toGNS_afCondExp τ hτ S a).trans
    (Submodule.starProjection_eq_self_iff.mpr ⟨⟨a, ha⟩, rfl⟩))

/-- `afCondExp τ hτ S` satisfies the $L^2(\tau)$ orthogonal projection identity
`τ (star b * afCondExp τ hτ S a) = τ (star b * a)` for all `b ∈ S`. -/
theorem afCondExp_inner_eq (τ : A →P[ℂ] ℂ) (hτ : IsFaithful τ) (S : StarSubalgebra ℂ A)
    [FiniteDimensional ℂ S] (a : A) {b : A} (hb : b ∈ S) :
    τ (star b * afCondExp τ hτ S a) = τ (star b * a) := by
  let f := τ.toPositiveLinearMap
  have : FiniteDimensional ℂ (gnsRangeSubmodule τ S) := gnsRangeSubmodule_finite τ hτ S
  have : CompleteSpace (gnsRangeSubmodule τ S) := FiniteDimensional.completeSpace ℂ _
  have hinner_eq : ∀ u v : A, inner ℂ (f.toGNS u) (f.toGNS v) = τ (star u * v) := fun u v ↦ by
    simp [f, PositiveLinearMap.toGNS_apply, UniformSpace.Completion.inner_coe,
      PositiveLinearMap.preGNS_inner_def]
  have hzero := (gnsRangeSubmodule τ S).starProjection_inner_eq_zero
    (f.toGNS a) (f.toGNS b) ⟨⟨b, hb⟩, rfl⟩
  rw [inner_sub_left, ← toGNS_afCondExp τ hτ S a, hinner_eq, hinner_eq] at hzero
  have hconj := congrArg star hzero
  simp only [star_zero, star_sub, ← StarHomClass.map_star τ, star_mul, star_star] at hconj
  exact (sub_eq_zero.mp hconj).symm

/-- Uniqueness of the $L^2(\tau)$ orthogonal projection onto `S`: any `y ∈ S` satisfying
`τ (star b * y) = τ (star b * a)` for all `b ∈ S` equals `afCondExp τ hτ S a`. -/
theorem afCondExp_eq_of_mem_of_inner (τ : A →P[ℂ] ℂ) (hτ : IsFaithful τ) (S : StarSubalgebra ℂ A)
    [FiniteDimensional ℂ S] {a y : A} (hy : y ∈ S)
    (hinner : ∀ b ∈ S, τ (star b * y) = τ (star b * a)) :
    y = afCondExp τ hτ S a := by
  let d : A := y - afCondExp τ hτ S a
  have hd_mem : d ∈ S := S.sub_mem hy (afCondExp_mem τ hτ S a)
  have hd_inner : τ (star d * d) = 0 := by
    calc τ (star d * d) = τ (star d * y - star d * afCondExp τ hτ S a) := by simp [d, mul_sub]
      _ = τ (star d * y) - τ (star d * afCondExp τ hτ S a) := map_sub τ _ _
      _ = τ (star d * a) - τ (star d * a) := by
          rw [hinner d hd_mem, afCondExp_inner_eq τ hτ S a hd_mem]
      _ = 0 := sub_self _
  exact sub_eq_zero.mp (hτ.eq_zero_of_star_mul_self hd_inner)

private lemma afCondExp_star_mul_aux (τ : A →P[ℂ] ℂ) (hτ : IsTrace τ) (b x : A) :
    τ (star b * star x) = star (τ (star (star b) * x)) := by
  rw [star_star, ← star_mul, hτ b x, StarHomClass.map_star τ]

/-- When `τ` is a faithful trace, `afCondExp τ hτ S` preserves `star`. -/
theorem afCondExp_star (τ : A →P[ℂ] ℂ) (hτ : IsFaithfulTrace τ) (S : StarSubalgebra ℂ A)
    [FiniteDimensional ℂ S] (a : A) :
    afCondExp τ hτ.2 S (star a) = star (afCondExp τ hτ.2 S a) := by
  refine (afCondExp_eq_of_mem_of_inner τ hτ.2 S
    (star_mem (afCondExp_mem τ hτ.2 S a)) fun b hb ↦ ?_).symm
  rw [afCondExp_star_mul_aux τ hτ.1 b, afCondExp_star_mul_aux τ hτ.1 b,
    afCondExp_inner_eq τ hτ.2 S a (star_mem hb)]

/-- `afCondExp τ hτ S` preserves `τ`. -/
theorem afCondExp_map_trace (τ : A →P[ℂ] ℂ) (hτ : IsFaithful τ) (S : StarSubalgebra ℂ A)
    [FiniteDimensional ℂ S] (a : A) : τ (afCondExp τ hτ S a) = τ a := by
  simpa using afCondExp_inner_eq τ hτ S a S.one_mem

/-- If `S = ⊥` (`ℂ • 1`) and `τ 1 = 1`, then `afCondExp τ hτ S a = τ a • 1`. -/
theorem afCondExp_eq_smul_one_of_eq_bot (τ : A →P[ℂ] ℂ) (hτ : IsFaithful τ)
    (S : StarSubalgebra ℂ A) [FiniteDimensional ℂ S] (hS : S = ⊥) (hτ_one : τ 1 = 1) (a : A) :
    afCondExp τ hτ S a = τ a • (1 : A) := by
  refine (afCondExp_eq_of_mem_of_inner τ hτ S
    (by rw [← Algebra.algebraMap_eq_smul_one]; exact S.algebraMap_mem (τ a)) fun b hb ↦ ?_).symm
  rw [hS] at hb; obtain ⟨c, rfl⟩ := StarSubalgebra.mem_bot.mp hb
  rw [Algebra.algebraMap_eq_smul_one, star_smul, star_one, smul_mul_smul_comm, one_mul,
    smul_mul_assoc, one_mul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hτ_one, mul_one]

end AFConditionalExpectation

section AFCompactQuantumMetric

private lemma ofReal_mul_add_le (r : ℝ) {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : x ≤ y + z) :
    ENNReal.ofReal (r * x) ≤ ENNReal.ofReal (r * y) + ENNReal.ofReal (r * z) := by
  rcases le_total r 0 with hr | hr
  · rw [ENNReal.ofReal_eq_zero.mpr (mul_nonpos_of_nonpos_of_nonneg hr hx)]; exact bot_le
  · rw [← ENNReal.ofReal_add (mul_nonneg hr hy) (mul_nonneg hr hz), ← mul_add]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h hr)

private lemma ofReal_mul_norm_smul (r : ℝ) (c : ℂ) (x : ℝ) (hx : 0 ≤ x) :
    ENNReal.ofReal (r * (‖c‖ * x)) = (‖c‖₊ : ℝ≥0∞) * ENNReal.ofReal (r * x) := by
  rcases le_total r 0 with hr | hr
  · rw [ENNReal.ofReal_eq_zero.mpr
        (mul_nonpos_of_nonpos_of_nonneg hr (mul_nonneg (norm_nonneg c) hx)),
      ENNReal.ofReal_eq_zero.mpr (mul_nonpos_of_nonpos_of_nonneg hr hx), mul_zero]
  · rw [← mul_assoc, mul_comm r ‖c‖, mul_assoc, ENNReal.ofReal_mul (norm_nonneg c),
      ENNReal.coe_nnreal_eq, coe_nnNorm]

private lemma norm_sub_le_of_ofReal_inv_mul_le {r x : ℝ} (hr : 0 < r)
    (h : ENNReal.ofReal (r⁻¹ * x) ≤ 1) : x ≤ r := by
  have h1 : r⁻¹ * x ≤ 1 := (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp (by simpa using h)
  calc x = r * (r⁻¹ * x) := by field_simp
    _ ≤ r * 1 := mul_le_mul_of_nonneg_left h1 hr.le
    _ = r := mul_one r

private lemma norm_eq_zero_of_ofReal_inv_mul_eq_zero {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x)
    (h : ENNReal.ofReal (r⁻¹ * x) = 0) : x = 0 :=
  le_antisymm (le_of_not_gt fun hpos ↦ by
    have := ENNReal.ofReal_eq_zero.mp h; linarith [mul_pos (inv_pos.mpr hr) hpos]) hx

private lemma isSelfAdjoint_eval_state_of_eq_smul_one {A : Type*} [CStarAlgebra A]
    [PartialOrder A] {μ : WeakDual ℂ A} (hμ : μ ∈ TauCeti.stateSpace A) {a : A}
    (ha_sa : IsSelfAdjoint a) (ha_eq : a = μ a • (1 : A)) :
    a = ((μ a).re : ℂ) • (1 : A) := by
  have hnt : Nontrivial A := by
    by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
    have hnorm_mu : ‖toStrongDual μ‖ = 0 := by simp [Subsingleton.elim (toStrongDual μ) 0]
    linarith [TauCeti.norm_toStrongDual_of_mem_stateSpace hμ]
  have hμ_real : IsSelfAdjoint (μ a) := by
    have hst := congrArg star ha_eq; rw [ha_sa.star_eq, star_smul, star_one] at hst
    exact (smul_left_injective ℂ (one_ne_zero (α := A)) (ha_eq.symm.trans hst)).symm
  rwa [← Complex.conj_eq_iff_re.mp hμ_real.star_eq] at ha_eq

private lemma totallyBounded_of_approx {M : Type*} [PseudoMetricSpace M] {S : Set M}
    (h : ∀ ε > 0, ∃ g : M → M, TotallyBounded (g '' S) ∧ ∀ x ∈ S, dist x (g x) < ε) :
    TotallyBounded S := by
  rw [Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨g, htb, hdist⟩ := h (ε / 2) (by positivity)
  obtain ⟨t, ht_fin, ht_cov⟩ := Metric.totallyBounded_iff.mp htb (ε / 2) (by positivity)
  refine ⟨t, ht_fin, fun x hx ↦ ?_⟩
  obtain ⟨y, hy_mem, hy_ball⟩ := Set.mem_iUnion₂.mp (ht_cov ⟨x, hx, rfl⟩)
  exact Set.mem_iUnion₂.mpr ⟨y, hy_mem,
    ((dist_triangle x (g x) y).trans_lt
      (add_lt_add (hdist x hx) (Metric.mem_ball.mp hy_ball))).trans_eq (add_halves ε)⟩

/-- The Aguilar–Latrémolière extended Lip-seminorm
`L a = sup_{n ∈ ℕ} β(n)⁻¹ ‖a - E n a‖` associated with a sequence of bounded $*$-preserving
linear maps `E : ℕ → A →L[ℂ] A` and positive scaling sequence `β : ℕ → ℝ`. -/
@[expose]
noncomputable def afExtendedLipSeminorm {A : Type*} [CStarAlgebra A]
    (E : ℕ → A →L[ℂ] A) (hE_star : ∀ n a, E n (star a) = star (E n a))
    (β : ℕ → ℝ) : ExtendedLipSeminorm A where
  toFun a := ⨆ n : ℕ, ENNReal.ofReal ((β n)⁻¹ * ‖a - E n a‖)
  map_zero' := by simp
  map_add_le' a b := iSup_le fun n ↦ by
    have hnorm : ‖(a + b) - E n (a + b)‖ ≤ ‖a - E n a‖ + ‖b - E n b‖ := by
      rw [map_add, show (a + b) - (E n a + E n b) = (a - E n a) + (b - E n b) by abel]
      exact norm_add_le _ _
    exact (ofReal_mul_add_le (β n)⁻¹ (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hnorm).trans
      (add_le_add (le_iSup (fun m ↦ ENNReal.ofReal ((β m)⁻¹ * ‖a - E m a‖)) n)
        (le_iSup (fun m ↦ ENNReal.ofReal ((β m)⁻¹ * ‖b - E m b‖)) n))
  map_smul_eq_mul' c a := by
    rw [ENNReal.mul_iSup]; congr 1 with n
    rw [map_smul, ← smul_sub, norm_smul, ofReal_mul_norm_smul (β n)⁻¹ c _ (norm_nonneg _)]
  map_star' a := by congr 1 with n; rw [hE_star n a, ← star_sub, norm_star]

/-- Evaluation formula for `afExtendedLipSeminorm`. -/
@[simp, grind =]
theorem afExtendedLipSeminorm_apply {A : Type*} [CStarAlgebra A]
    (E : ℕ → A →L[ℂ] A) (hE_star : ∀ n a, E n (star a) = star (E n a))
    (β : ℕ → ℝ) (a : A) :
    afExtendedLipSeminorm E hE_star β a = ⨆ n : ℕ, ENNReal.ofReal ((β n)⁻¹ * ‖a - E n a‖) := rfl

/-- Norm bound on `a - E n a` when `afExtendedLipSeminorm E hE_star β a ≤ 1` and `0 < β n`. -/
theorem norm_sub_le_of_afExtendedLipSeminorm_le_one {A : Type*} [CStarAlgebra A]
    {E : ℕ → A →L[ℂ] A} {hE_star : ∀ n a, E n (star a) = star (E n a)}
    {β : ℕ → ℝ} {a : A} (ha : afExtendedLipSeminorm E hE_star β a ≤ 1)
    {n : ℕ} (hβn : 0 < β n) :
    ‖a - E n a‖ ≤ β n :=
  norm_sub_le_of_ofReal_inv_mul_le hβn ((le_iSup _ n).trans ha)

/-- Aguilar–Latrémolière AF compact quantum metric space theorem: if `A = cl(⋃ n, F n)` is a
unital AF algebra approximated by a monotone sequence of finite-dimensional unital $*$-subalgebras
`F n`, `E n : A →L[ℂ] A` are $*$-preserving continuous linear projections onto `F n` with
`E 0 a = μ a • 1` for a state `μ ∈ TauCeti.stateSpace A`, and `β n > 0` tends to `0`, then
`(A, afExtendedLipSeminorm E hE_star β)` is a unital compact quantum metric space. -/
theorem isUnitalCompactQuantumMetricSpace_af {A : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (F : ℕ → StarSubalgebra ℂ A) (hF_fin : ∀ n, FiniteDimensional ℂ (F n))
    (hF_mono : Monotone F) (hF_dense : Dense (⋃ n : ℕ, (F n : Set A)))
    (E : ℕ → A →L[ℂ] A) (hE_mem : ∀ n a, E n a ∈ F n)
    (hE_self : ∀ n a, a ∈ F n → E n a = a) (hE_star : ∀ n a, E n (star a) = star (E n a))
    (μ : WeakDual ℂ A) (hμ : μ ∈ TauCeti.stateSpace A) (hE0 : ∀ a, E 0 a = μ a • (1 : A))
    (β : ℕ → ℝ) (hβ_pos : ∀ n, 0 < β n) (hβ_tend : Tendsto β atTop (𝓝 0)) :
    IsUnitalCompactQuantumMetricSpace (afExtendedLipSeminorm E hE_star β) := by
  let L := afExtendedLipSeminorm E hE_star β
  have hL_dense : Dense (L.lipschitzSubmodule : Set A) := hF_dense.mono fun a ha ↦ by
    obtain ⟨N, haN⟩ := Set.mem_iUnion.mp ha
    let bnd : ℕ → ℝ≥0 := fun n ↦
      ⟨(β n)⁻¹ * ‖a - E n a‖, mul_nonneg (inv_nonneg.mpr (hβ_pos n).le) (norm_nonneg _)⟩
    let M : ℝ≥0 := (Finset.range N).sup bnd
    have hle : L a ≤ M := iSup_le fun n ↦ by
      rcases lt_or_ge n N with hn | hn
      · exact (ENNReal.ofReal_le_ofReal
          (Finset.le_sup (f := bnd) (Finset.mem_range.mpr hn))).trans (by simp [M, bnd])
      · rw [hE_self n a (hF_mono hn haN), sub_self, norm_zero, mul_zero, ENNReal.ofReal_zero]
        exact bot_le
    exact hle.trans_lt ENNReal.coe_lt_top
  have hL_ker : ∀ a : A, IsSelfAdjoint a → (L a = 0 ↔ ∃ r : ℝ, a = (r : ℂ) • (1 : A)) := by
    intro a ha_sa
    refine ⟨fun h0 ↦ ?_, fun ⟨r, hr⟩ ↦ ?_⟩
    · have h0' : ENNReal.ofReal ((β 0)⁻¹ * ‖a - E 0 a‖) = 0 :=
        le_antisymm ((le_iSup (fun n ↦ ENNReal.ofReal ((β n)⁻¹ * ‖a - E n a‖)) 0).trans_eq h0)
          bot_le
      have hnorm0 := norm_eq_zero_of_ofReal_inv_mul_eq_zero (hβ_pos 0) (norm_nonneg _) h0'
      have ha_eq : a = μ a • (1 : A) := by
        rw [← hE0 a]; exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
      exact ⟨(μ a).re, isSelfAdjoint_eval_state_of_eq_smul_one hμ ha_sa ha_eq⟩
    · subst hr
      refine ENNReal.iSup_eq_zero.mpr fun n ↦ ?_
      have hmem : (r : ℂ) • (1 : A) ∈ F n := by
        rw [← Algebra.algebraMap_eq_smul_one]; exact (F n).algebraMap_mem (r : ℂ)
      rw [hE_self n _ hmem, sub_self, norm_zero, mul_zero, ENNReal.ofReal_zero]
  have hpair : IsLipschitzPair L := ⟨hL_dense, hL_ker⟩
  refine ⟨hpair, (L.isCompactQuantumMetric_of_totallyBounded hL_dense (μ := μ) ?_).1⟩
  rw [centeredSelfAdjointUnitBall_eq_setOf hpair.vanishesOnScalars hμ]
  refine totallyBounded_of_approx fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hβ_tend ε hε
  have hN_lt : β N < ε := by
    have := hN N le_rfl; rwa [Real.dist_eq, sub_zero, abs_of_pos (hβ_pos N)] at this
  refine ⟨E N, ?_, fun a ha ↦ ?_⟩
  · have := hF_fin N; have : ProperSpace (F N) := FiniteDimensional.proper ℂ (F N)
    refine ((isCompact_closedBall (0 : F N) (‖E N‖ * β 0)).image
      continuous_subtype_val).totallyBounded.subset ?_
    rintro _ ⟨a, ha, rfl⟩
    refine ⟨⟨E N a, hE_mem N a⟩, ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have ha0 : ‖a‖ ≤ β 0 := by
      rw [show a = a - E 0 a by rw [hE0 a, ha.2.2, zero_smul, sub_zero]]
      exact norm_sub_le_of_afExtendedLipSeminorm_le_one ha.2.1 (hβ_pos 0)
    exact ((E N).le_opNorm a).trans (mul_le_mul_of_nonneg_left ha0 (norm_nonneg _))
  · rw [dist_eq_norm]
    exact (norm_sub_le_of_afExtendedLipSeminorm_le_one ha.2.1 (hβ_pos N)).trans_lt hN_lt

/-- Aguilar–Latrémolière AF compact quantum metric space theorem instantiated via the
faithful-trace orthogonal projections `afCondExp`. -/
theorem isUnitalCompactQuantumMetricSpace_af_trace {A : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (F : ℕ → StarSubalgebra ℂ A) (hF_fin : ∀ n, FiniteDimensional ℂ (F n))
    (hF_zero : F 0 = ⊥) (hF_mono : Monotone F) (hF_dense : Dense (⋃ n : ℕ, (F n : Set A)))
    (τ : A →P[ℂ] ℂ) (hτ : IsFaithfulTrace τ) (hτ_one : τ 1 = 1)
    (β : ℕ → ℝ) (hβ_pos : ∀ n, 0 < β n) (hβ_tend : Tendsto β atTop (𝓝 0)) :
    IsUnitalCompactQuantumMetricSpace
      (afExtendedLipSeminorm
        (fun n ↦ have := hF_fin n; afCondExp τ hτ.2 (F n))
        (fun n a ↦ have := hF_fin n; afCondExp_star τ hτ (F n) a) β) := by
  let E : ℕ → A →L[ℂ] A := fun n ↦ have := hF_fin n; afCondExp τ hτ.2 (F n)
  let μ : WeakDual ℂ A := StrongDual.toWeakDual (τ : A →L[ℂ] ℂ)
  have hμ : μ ∈ TauCeti.stateSpace A :=
    TauCeti.mem_stateSpace_iff_map_one.mpr ⟨fun a ha ↦ τ.map_nonneg ha, hτ_one⟩
  exact isUnitalCompactQuantumMetricSpace_af F hF_fin hF_mono hF_dense E
    (fun n a ↦ have := hF_fin n; afCondExp_mem τ hτ.2 (F n) a)
    (fun n a ha ↦ have := hF_fin n; afCondExp_eq_self_of_mem τ hτ.2 (F n) ha)
    (fun n a ↦ have := hF_fin n; afCondExp_star τ hτ (F n) a)
    μ hμ (fun a ↦ have := hF_fin 0; afCondExp_eq_smul_one_of_eq_bot τ hτ.2 (F 0) hF_zero hτ_one a)
    β hβ_pos hβ_tend

/-- Tensor-product AF extended Lip-seminorm `L_{\tilde{d}}^{A, \beta}` on `C(Y, A)` for a compact
metric space `Y`. -/
@[expose]
noncomputable def continuousAFExtendedLipSeminorm (Y : Type*) [MetricSpace Y] [CompactSpace Y]
    {A : Type*} [CStarAlgebra A]
    (E : ℕ → A →L[ℂ] A) (hE_star : ∀ n a, E n (star a) = star (E n a))
    (β : ℕ → ℝ) : ExtendedLipSeminorm C(Y, A) where
  toFun f :=
    max (⨆ (y : Y) (z : Y), ENNReal.ofReal (‖f y - f z‖ / dist y z))
      (⨆ (y : Y) (n : ℕ), ENNReal.ofReal ((β n)⁻¹ * ‖f y - E n (f y)‖))
  map_zero' := by simp
  map_add_le' f g := max_le
    (le_trans (iSup₂_le fun y z ↦ by
      have hdiv : ‖(f + g) y - (f + g) z‖ / dist y z ≤
          ‖f y - f z‖ / dist y z + ‖g y - g z‖ / dist y z := by
        rw [← add_div]
        refine div_le_div_of_nonneg_right ?_ dist_nonneg
        rw [ContinuousMap.add_apply, ContinuousMap.add_apply,
          show (f y + g y) - (f z + g z) = (f y - f z) + (g y - g z) by abel]
        exact norm_add_le _ _
      exact (ENNReal.ofReal_le_ofReal hdiv).trans
        ((ENNReal.ofReal_add (div_nonneg (norm_nonneg _) dist_nonneg)
          (div_nonneg (norm_nonneg _) dist_nonneg)).le.trans
          (add_le_add (le_iSup₂ (f := fun y z ↦ ENNReal.ofReal (‖f y - f z‖ / dist y z)) y z)
            (le_iSup₂ (f := fun y z ↦ ENNReal.ofReal (‖g y - g z‖ / dist y z)) y z))))
      (add_le_add (le_max_left _ _) (le_max_left _ _)))
    (le_trans (iSup₂_le fun y n ↦ by
      have hnorm : ‖(f + g) y - E n ((f + g) y)‖ ≤ ‖f y - E n (f y)‖ + ‖g y - E n (g y)‖ := by
        rw [ContinuousMap.add_apply, map_add,
          show (f y + g y) - (E n (f y) + E n (g y)) = (f y - E n (f y)) + (g y - E n (g y)) by
            abel]
        exact norm_add_le _ _
      exact (ofReal_mul_add_le (β n)⁻¹ (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
        hnorm).trans
        (add_le_add
          (le_iSup₂ (f := fun y n ↦ ENNReal.ofReal ((β n)⁻¹ * ‖f y - E n (f y)‖)) y n)
          (le_iSup₂ (f := fun y n ↦ ENNReal.ofReal ((β n)⁻¹ * ‖g y - E n (g y)‖)) y n)))
      (add_le_add (le_max_right _ _) (le_max_right _ _)))
  map_smul_eq_mul' c f := by
    have hmono : Monotone (fun x : ℝ≥0∞ ↦ (‖c‖₊ : ℝ≥0∞) * x) := fun _ _ h ↦ mul_le_mul_right h _
    rw [hmono.map_max]
    congr 1
    · rw [ENNReal.mul_iSup]; congr 1 with y; rw [ENNReal.mul_iSup]; congr 1 with z
      rw [ContinuousMap.smul_apply, ContinuousMap.smul_apply, ← smul_sub, norm_smul,
        mul_div_assoc, ENNReal.ofReal_mul (norm_nonneg c), ENNReal.coe_nnreal_eq, coe_nnNorm]
    · rw [ENNReal.mul_iSup]; congr 1 with y; rw [ENNReal.mul_iSup]; congr 1 with n
      rw [ContinuousMap.smul_apply, map_smul, ← smul_sub, norm_smul,
        ofReal_mul_norm_smul (β n)⁻¹ c _ (norm_nonneg _)]
  map_star' f := by
    congr 1
    · congr 1 with y; congr 1 with z
      rw [ContinuousMap.star_apply, ContinuousMap.star_apply, ← star_sub, norm_star]
    · congr 1 with y; congr 1 with n
      rw [ContinuousMap.star_apply, hE_star n (f y), ← star_sub, norm_star]

/-- Evaluation formula for `continuousAFExtendedLipSeminorm`. -/
@[simp, grind =]
theorem continuousAFExtendedLipSeminorm_apply (Y : Type*) [MetricSpace Y] [CompactSpace Y]
    {A : Type*} [CStarAlgebra A]
    (E : ℕ → A →L[ℂ] A) (hE_star : ∀ n a, E n (star a) = star (E n a))
    (β : ℕ → ℝ) (f : C(Y, A)) :
    continuousAFExtendedLipSeminorm Y E hE_star β f =
      max (⨆ (y : Y) (z : Y), ENNReal.ofReal (‖f y - f z‖ / dist y z))
        (⨆ (y : Y) (n : ℕ), ENNReal.ofReal ((β n)⁻¹ * ‖f y - E n (f y)‖)) := rfl

private lemma continuousAF_norm_sub_le_dist {Y A : Type*} [MetricSpace Y] [CompactSpace Y]
    [CStarAlgebra A] {E : ℕ → A →L[ℂ] A} {hE_star : ∀ n a, E n (star a) = star (E n a)}
    {β : ℕ → ℝ} {f : C(Y, A)}
    (hf : continuousAFExtendedLipSeminorm Y E hE_star β f ≤ 1) (y z : Y) :
    ‖f y - f z‖ ≤ dist y z := by
  rcases eq_or_ne y z with rfl | hyz
  · simp
  · have hle : ENNReal.ofReal (‖f y - f z‖ / dist y z) ≤ 1 :=
      (le_iSup₂ (f := fun u v ↦ ENNReal.ofReal (‖f u - f v‖ / dist u v)) y z).trans
        ((le_max_left _ _).trans hf)
    exact (div_le_one (dist_pos.mpr hyz)).mp
      ((ENNReal.ofReal_le_ofReal_iff zero_le_one).mp (by simpa using hle))

private lemma continuousAF_norm_sub_condExp_le {Y A : Type*} [MetricSpace Y] [CompactSpace Y]
    [CStarAlgebra A] {E : ℕ → A →L[ℂ] A} {hE_star : ∀ n a, E n (star a) = star (E n a)}
    {β : ℕ → ℝ} {f : C(Y, A)}
    (hf : continuousAFExtendedLipSeminorm Y E hE_star β f ≤ 1)
    (y : Y) {n : ℕ} (hβn : 0 < β n) :
    ‖f y - E n (f y)‖ ≤ β n :=
  norm_sub_le_of_ofReal_inv_mul_le hβn
    ((le_iSup₂ (f := fun u m ↦ ENNReal.ofReal ((β m)⁻¹ * ‖f u - E m (f u)‖)) y n).trans
      ((le_max_right _ _).trans hf))

private lemma continuousAF_lt_top_of_lipschitzWith_of_mem {Y A : Type*} [MetricSpace Y]
    [CompactSpace Y] [CStarAlgebra A] (F : ℕ → StarSubalgebra ℂ A) (hF_mono : Monotone F)
    (E : ℕ → A →L[ℂ] A) (hE_self : ∀ n a, a ∈ F n → E n a = a)
    (hE_star : ∀ n a, E n (star a) = star (E n a))
    (β : ℕ → ℝ) (hβ_pos : ∀ n, 0 < β n)
    {g : C(Y, A)} {K : ℝ≥0} (hg_lip : LipschitzWith K g)
    {N : ℕ} (hg_mem : ∀ y : Y, g y ∈ F N) :
    continuousAFExtendedLipSeminorm Y E hE_star β g < ⊤ := by
  have h1 : (⨆ (y : Y) (z : Y), ENNReal.ofReal (‖g y - g z‖ / dist y z)) ≤ K :=
    iSup₂_le fun y z ↦ by
      rcases eq_or_ne y z with rfl | hyz
      · simp
      · exact (ENNReal.ofReal_le_ofReal (by
          rw [div_le_iff₀ (dist_pos.mpr hyz), ← dist_eq_norm]
          exact hg_lip.dist_le_mul y z)).trans ENNReal.ofReal_coe_nnreal.le
  let bnd : ℕ → ℝ≥0 := fun n ↦
    ⟨(β n)⁻¹ * ((1 + ‖E n‖) * ‖g‖),
      mul_nonneg (inv_nonneg.mpr (hβ_pos n).le) (mul_nonneg (by positivity) (norm_nonneg _))⟩
  let C : ℝ≥0 := (Finset.range N).sup bnd
  have h2 : (⨆ (y : Y) (n : ℕ), ENNReal.ofReal ((β n)⁻¹ * ‖g y - E n (g y)‖)) ≤ C :=
    iSup₂_le fun y n ↦ by
      rcases lt_or_ge n N with hn | hn
      · have hnorm : ‖g y - E n (g y)‖ ≤ (1 + ‖E n‖) * ‖g‖ :=
          (norm_sub_le _ _).trans (by
            grw [g.norm_coe_le_norm y, (E n).le_opNorm (g y), g.norm_coe_le_norm y]; ring_nf; rfl)
        exact (ENNReal.ofReal_le_ofReal
          ((mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr (hβ_pos n).le)).trans
            (Finset.le_sup (f := bnd) (Finset.mem_range.mpr hn)))).trans
          ENNReal.ofReal_coe_nnreal.le
      · rw [hE_self n (g y) (hF_mono hn (hg_mem y)), sub_self, norm_zero, mul_zero,
          ENNReal.ofReal_zero]; exact bot_le
  exact (max_le (h1.trans (le_max_left (K : ℝ≥0∞) C))
    (h2.trans (le_max_right (K : ℝ≥0∞) C))).trans_lt
      (max_lt ENNReal.coe_lt_top ENNReal.coe_lt_top)

private lemma abs_max_zero_sub_max_zero_le (a b : ℝ) : |max a 0 - max b 0| ≤ |a - b| := by
  rcases max_cases a 0 with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ <;>
    rcases max_cases b 0 with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩ <;>
    rw [ha1, hb1, abs_le] <;> constructor <;>
    linarith [neg_abs_le (a - b), le_abs_self (a - b)]

private lemma exists_approx_lipschitz_of_vanish {Y A : Type*} [MetricSpace Y] [CompactSpace Y]
    [CStarAlgebra A] (F : ℕ → StarSubalgebra ℂ A) (hF_mono : Monotone F)
    (hF_dense : Dense (⋃ n : ℕ, (F n : Set A)))
    (f : C(Y, A)) (y0 : Y) (hf0 : f y0 = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (K : ℝ≥0) (g : C(Y, A)),
      LipschitzWith K g ∧ (∀ y : Y, g y ∈ F N) ∧ g y0 = 0 ∧ ‖f - g‖ < ε := by
  have hY : Nonempty Y := ⟨y0⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := f.uniform_continuity (ε / 4) (by positivity)
  obtain ⟨t, -, ht_fin, ht_cov⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set Y)).finite_cover_balls (e := δ / 2) (by positivity)
  classical
  let t' : Finset Y := insert y0 ht_fin.toFinset
  have ht'_cov : ∀ y : Y, ∃ c ∈ t', dist y c < δ / 2 := fun y ↦ by
    obtain ⟨c, hct, hyc⟩ := Set.mem_iUnion₂.mp (ht_cov (Set.mem_univ y))
    exact ⟨c, Finset.mem_insert_of_mem (ht_fin.mem_toFinset.mpr hct), Metric.mem_ball.mp hyc⟩
  have happrox_pt : ∀ c : Y, ∃ (N_c : ℕ) (a_c : A),
      a_c ∈ F N_c ∧ ‖f c - a_c‖ < ε / 4 ∧ (dist c y0 < δ → a_c = 0) := fun c ↦ by
    by_cases hcy0 : dist c y0 < δ
    · exact ⟨0, 0, (F 0).zero_mem, by rw [sub_zero]; simpa [hf0, dist_eq_norm] using hδ hcy0,
        fun _ ↦ rfl⟩
    · obtain ⟨a_c, ha_dist, ha_mem⟩ := Metric.dense_iff.mp hF_dense (f c) (ε / 4) (by positivity)
      obtain ⟨N_c, hNc⟩ := Set.mem_iUnion.mp ha_mem
      exact ⟨N_c, a_c, hNc,
        by simpa [dist_eq_norm, norm_sub_rev] using Metric.mem_ball.mp ha_dist,
        fun hlt ↦ absurd hlt hcy0⟩
  choose N_c a_c ha_mem ha_dist ha_zero using happrox_pt
  let N : ℕ := t'.sup N_c
  let ψ : Y → Y → ℝ := fun c y ↦ max (δ / 2 - dist y c) 0
  have hψ_nonneg : ∀ c y : Y, 0 ≤ ψ c y := fun c y ↦ le_max_right _ _
  have hψ_le : ∀ c y : Y, ψ c y ≤ δ / 2 := fun c y ↦
    max_le (sub_le_self _ dist_nonneg) (by positivity)
  have hψ_lip : ∀ c : Y, LipschitzWith 1 (ψ c) := fun c ↦
    LipschitzWith.of_dist_le_mul fun y z ↦ by
      rw [NNReal.coe_one, one_mul, Real.dist_eq]
      refine (abs_max_zero_sub_max_zero_le _ _).trans ?_
      rw [show (δ / 2 - dist y c) - (δ / 2 - dist z c) = -(dist y c - dist z c) by ring, abs_neg]
      exact abs_dist_sub_le y z c
  let S : Y → ℝ := fun y ↦ ∑ c ∈ t', ψ c y
  have hS_pos : ∀ y : Y, 0 < S y := fun y ↦ by
    obtain ⟨c, hct, hyc⟩ := ht'_cov y
    exact lt_of_lt_of_le (lt_max_of_lt_left (sub_pos.mpr hyc))
      (Finset.single_le_sum (fun c' _ ↦ hψ_nonneg c' y) hct)
  obtain ⟨ymin, -, hymin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    (show Continuous S by fun_prop).continuousOn
  let m : ℝ := S ymin
  have hm_pos : 0 < m := hS_pos ymin
  have hS_ge : ∀ y : Y, m ≤ S y := fun y ↦ hymin (Set.mem_univ y)
  have hS_lip : ∀ y z : Y, |S y - S z| ≤ (t'.card : ℝ) * dist y z := fun y z ↦ by
    rw [show S y - S z = ∑ c ∈ t', (ψ c y - ψ c z) by simp [S, Finset.sum_sub_distrib]]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun c _ ↦ by
      simpa [Real.dist_eq] using (hψ_lip c).dist_le_mul y z).trans_eq (by simp))
  let φ : Y → Y → ℝ := fun c y ↦ ψ c y / S y
  have hφ_nonneg : ∀ c y : Y, 0 ≤ φ c y := fun c y ↦ div_nonneg (hψ_nonneg c y) (hS_pos y).le
  have hφ_sum : ∀ y : Y, ∑ c ∈ t', φ c y = 1 := fun y ↦ by
    rw [← Finset.sum_div]; exact div_self (hS_pos y).ne'
  let C0 : ℝ := 1 / m + (δ / 2) * (t'.card : ℝ) / (m * m)
  have hφ_lip : ∀ c : Y, ∀ y z : Y, |φ c y - φ c z| ≤ C0 * dist y z := fun c y z ↦ by
    have hSy := (hS_pos y).ne'; have hSz := (hS_pos z).ne'
    rw [show φ c y - φ c z = (ψ c y - ψ c z) / S y + ψ c z * (S z - S y) / (S y * S z) by
      dsimp [φ]; field_simp; ring]
    have ht1 : |(ψ c y - ψ c z) / S y| ≤ (1 / m) * dist y z := by
      rw [abs_div, abs_of_pos (hS_pos y), show (1 / m) * dist y z = dist y z / m by ring,
        div_le_div_iff₀ (hS_pos y) hm_pos]
      exact (mul_le_mul_of_nonneg_right (by simpa [Real.dist_eq] using (hψ_lip c).dist_le_mul y z)
        hm_pos.le).trans (mul_le_mul_of_nonneg_left (hS_ge y) dist_nonneg)
    have ht2 : |ψ c z * (S z - S y) / (S y * S z)| ≤
        ((δ / 2) * (t'.card : ℝ) / (m * m)) * dist y z := by
      rw [abs_div, abs_mul, abs_of_nonneg (hψ_nonneg c z),
        abs_of_pos (mul_pos (hS_pos y) (hS_pos z)), abs_sub_comm,
        show ((δ / 2) * (t'.card : ℝ) / (m * m)) * dist y z =
          ((δ / 2) * ((t'.card : ℝ) * dist y z)) / (m * m) by ring,
        div_le_div_iff₀ (mul_pos (hS_pos y) (hS_pos z)) (mul_pos hm_pos hm_pos)]
      exact mul_le_mul (mul_le_mul (hψ_le c z) (hS_lip y z) (abs_nonneg _) (by positivity))
        (mul_le_mul (hS_ge y) (hS_ge z) hm_pos.le (hS_pos y).le) (by positivity) (by positivity)
    exact (abs_add_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by ring))
  let Kval : ℝ := ∑ c ∈ t', C0 * ‖a_c c‖
  let K : ℝ≥0 := ⟨Kval, Finset.sum_nonneg fun c _ ↦ mul_nonneg (by positivity) (norm_nonneg _)⟩
  let gFun : Y → A := fun y ↦ ∑ c ∈ t', (φ c y : ℂ) • a_c c
  have hg_lip_fun : LipschitzWith K gFun := LipschitzWith.of_dist_le_mul fun y z ↦ by
    rw [dist_eq_norm, show gFun y - gFun z = ∑ c ∈ t', ((φ c y - φ c z : ℝ) : ℂ) • a_c c by
      simp only [gFun, ← Finset.sum_sub_distrib, Complex.ofReal_sub, sub_smul]]
    calc ‖∑ c ∈ t', ((φ c y - φ c z : ℝ) : ℂ) • a_c c‖
        ≤ ∑ c ∈ t', ‖((φ c y - φ c z : ℝ) : ℂ) • a_c c‖ := norm_sum_le _ _
      _ = ∑ c ∈ t', |φ c y - φ c z| * ‖a_c c‖ := Finset.sum_congr rfl fun c _ ↦ by
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ∑ c ∈ t', (C0 * dist y z) * ‖a_c c‖ := Finset.sum_le_sum fun c _ ↦
          mul_le_mul_of_nonneg_right (hφ_lip c y z) (norm_nonneg _)
      _ = Kval * dist y z := by
          dsimp [Kval]; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun c _ ↦ by ring
  let g : C(Y, A) := ⟨gFun, hg_lip_fun.continuous⟩
  refine ⟨N, K, g, hg_lip_fun, fun y ↦ (F N).sum_mem fun c hc ↦
      (F N).smul_mem (hF_mono (Finset.le_sup hc) (ha_mem c)) _, ?_, ?_⟩
  · change ∑ c ∈ t', (φ c y0 : ℂ) • a_c c = 0
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    by_cases hcy0 : dist c y0 < δ
    · simp [ha_zero c hcy0]
    · have hψ0 : ψ c y0 = 0 := max_eq_right (sub_nonpos.mpr (by rw [dist_comm]; linarith))
      simp [φ, hψ0]
  · refine (ContinuousMap.norm_lt_iff _ hε).mpr fun y ↦ ?_
    rw [ContinuousMap.sub_apply]
    have hf_sum : f y = ∑ c ∈ t', (φ c y : ℂ) • f y := by
      rw [← Finset.sum_smul, ← Complex.ofReal_sum, hφ_sum y, Complex.ofReal_one, one_smul]
    have hdiff : f y - g y = ∑ c ∈ t', (φ c y : ℂ) • (f y - a_c c) := by
      conv_lhs => rw [hf_sum]
      change ∑ c ∈ t', (φ c y : ℂ) • f y - ∑ c ∈ t', (φ c y : ℂ) • a_c c = _
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun c _ ↦ (smul_sub _ _ _).symm
    rw [hdiff]
    have hsum_le : ‖∑ c ∈ t', (φ c y : ℂ) • (f y - a_c c)‖ ≤ ∑ c ∈ t', φ c y * (ε / 2) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hφ_nonneg c y)]
      by_cases hφ0 : φ c y = 0
      · simp [hφ0]
      · have hyc : dist y c < δ := by
          by_contra hle
          have hψ0 : ψ c y = 0 := max_eq_right (sub_nonpos.mpr (by linarith [not_lt.mp hle]))
          exact hφ0 (by simp [φ, hψ0])
        exact mul_le_mul_of_nonneg_left (((norm_sub_le_norm_sub_add_norm_sub (f y) (f c)
          (a_c c)).trans (add_lt_add (by simpa [dist_eq_norm] using hδ hyc)
            (ha_dist c)).le).trans_eq (by ring)) (hφ_nonneg c y)
    exact (hsum_le.trans_eq (by rw [← Finset.sum_mul, hφ_sum y, one_mul])).trans_lt (by linarith)

/-- Tensor-product AF compact quantum metric space theorem: for a compact metric space `Y` and
unital AF algebra `A = cl(⋃ n, F n)` with $*$-preserving projections `E n : A →L[ℂ] A` onto
finite-dimensional $*$-subalgebras `F n` satisfying `E 0 a = μ a • 1` for a state `μ`,
`(C(Y, A), L)` is a unital compact quantum metric space. -/
theorem isUnitalCompactQuantumMetricSpace_continuousAF (Y : Type*) [MetricSpace Y]
    [CompactSpace Y] {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (F : ℕ → StarSubalgebra ℂ A) (hF_fin : ∀ n, FiniteDimensional ℂ (F n))
    (hF_mono : Monotone F) (hF_dense : Dense (⋃ n : ℕ, (F n : Set A)))
    (E : ℕ → A →L[ℂ] A) (hE_mem : ∀ n a, E n a ∈ F n)
    (hE_self : ∀ n a, a ∈ F n → E n a = a) (hE_star : ∀ n a, E n (star a) = star (E n a))
    (μ : WeakDual ℂ A) (hμ : μ ∈ TauCeti.stateSpace A) (hE0 : ∀ a, E 0 a = μ a • (1 : A))
    (β : ℕ → ℝ) (hβ_pos : ∀ n, 0 < β n) (hβ_tend : Tendsto β atTop (𝓝 0)) :
    IsUnitalCompactQuantumMetricSpace (continuousAFExtendedLipSeminorm Y E hE_star β) := by
  let L := continuousAFExtendedLipSeminorm Y E hE_star β
  by_cases hY : Nonempty Y
  · obtain ⟨y0⟩ := hY
    have hL_dense : Dense (L.lipschitzSubmodule : Set C(Y, A)) := by
      rw [Metric.dense_iff]
      intro f ε hε
      let f0 : C(Y, A) := f - ContinuousMap.const Y (f y0)
      obtain ⟨N1, K1, g0, hg0_lip, hg0_mem, -, hg0_dist⟩ :=
        exists_approx_lipschitz_of_vanish F hF_mono hF_dense f0 y0 (by simp [f0])
          (ε := ε / 2) (by positivity)
      obtain ⟨b, hb_dist, hb_mem⟩ := Metric.dense_iff.mp hF_dense (f y0) (ε / 2) (by positivity)
      obtain ⟨N2, hb_mem_N2⟩ := Set.mem_iUnion.mp hb_mem
      let g : C(Y, A) := g0 + ContinuousMap.const Y b
      have hg_lip : LipschitzWith K1 g := LipschitzWith.of_dist_le_mul fun y z ↦ by
        simpa [g, dist_eq_norm] using hg0_lip.dist_le_mul y z
      have hg_mem : ∀ y : Y, g y ∈ F (max N1 N2) := fun y ↦
        (F (max N1 N2)).add_mem (hF_mono (le_max_left _ _) (hg0_mem y))
          (hF_mono (le_max_right _ _) hb_mem_N2)
      refine ⟨g, ?_, continuousAF_lt_top_of_lipschitzWith_of_mem F hF_mono E hE_self hE_star β
        hβ_pos hg_lip hg_mem⟩
      rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev,
        show f - g = (f0 - g0) + ContinuousMap.const Y (f y0 - b) by ext y; simp [f0, g]; abel]
      have hconst_norm : ‖ContinuousMap.const Y (f y0 - b)‖ < ε / 2 :=
        (ContinuousMap.norm_lt_iff _ (by positivity)).mpr fun _ ↦ by
          simpa [dist_eq_norm, norm_sub_rev] using Metric.mem_ball.mp hb_dist
      exact (norm_add_le _ _).trans_lt ((add_lt_add hg0_dist hconst_norm).trans_eq (add_halves ε))
    have hL_ker : ∀ f : C(Y, A), IsSelfAdjoint f →
        (L f = 0 ↔ ∃ r : ℝ, f = (r : ℂ) • (1 : C(Y, A))) := fun f hf_sa ↦
      ⟨fun h0 ↦ by
        have hconst : ∀ y z : Y, f y = f z := fun y z ↦ by
          by_contra hne
          have hd : 0 < dist y z :=
            lt_of_le_of_ne dist_nonneg fun h0d ↦ hne (congrArg f (dist_eq_zero.mp h0d.symm))
          have hle : ENNReal.ofReal (‖f y - f z‖ / dist y z) = 0 := le_antisymm
            ((le_iSup₂ (f := fun u v ↦ ENNReal.ofReal (‖f u - f v‖ / dist u v)) y z).trans
              ((le_max_left _ _).trans_eq h0)) bot_le
          have hdiv0 : ‖f y - f z‖ / dist y z = 0 :=
            le_antisymm (ENNReal.ofReal_eq_zero.mp hle) (div_nonneg (norm_nonneg _) dist_nonneg)
          exact hne (sub_eq_zero.mp
            (norm_eq_zero.mp ((div_eq_zero_iff.mp hdiv0).resolve_right hd.ne')))
        have h0_af : ENNReal.ofReal ((β 0)⁻¹ * ‖f y0 - E 0 (f y0)‖) = 0 := le_antisymm
          ((le_iSup₂ (f := fun u n ↦ ENNReal.ofReal ((β n)⁻¹ * ‖f u - E n (f u)‖)) y0 0).trans
            ((le_max_right _ _).trans_eq h0)) bot_le
        have hnorm0 := norm_eq_zero_of_ofReal_inv_mul_eq_zero (hβ_pos 0) (norm_nonneg _) h0_af
        have hfy0 : f y0 = μ (f y0) • (1 : A) := by
          rw [← hE0 (f y0)]; exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
        have hfy0_re := isSelfAdjoint_eval_state_of_eq_smul_one hμ
          (congrArg (fun g : C(Y, A) ↦ g y0) hf_sa.star_eq) hfy0
        let r : ℝ := (μ (f y0)).re
        exact ⟨r, by ext y; rw [hconst y y0, hfy0_re]; simp [r]⟩,
      fun ⟨r, hr⟩ ↦ by
        subst hr
        refine le_antisymm (max_le (iSup₂_le fun y z ↦ by simp) (iSup₂_le fun y n ↦ ?_)) bot_le
        simp [hE_self n 1 (F n).one_mem]⟩
    have hpair : IsLipschitzPair L := ⟨hL_dense, hL_ker⟩
    let μY : WeakDual ℂ C(Y, A) := StrongDual.toWeakDual
      { toFun := fun f ↦ μ (f y0)
        map_add' := fun f g ↦ map_add μ (f y0) (g y0)
        map_smul' := fun c f ↦ (toStrongDual μ).map_smul c (f y0)
        cont := (toStrongDual μ).continuous.comp (continuous_eval_const y0) }
    have hμY : μY ∈ TauCeti.stateSpace C(Y, A) := TauCeti.mem_stateSpace_iff_map_one.mpr
      ⟨fun f hf ↦ TauCeti.map_nonneg_of_mem_stateSpace hμ (hf y0),
       by change μ ((1 : C(Y, A)) y0) = 1; simpa using TauCeti.map_one_of_mem_stateSpace hμ⟩
    refine ⟨hpair, (L.isCompactQuantumMetric_of_totallyBounded hL_dense (μ := μY) ?_).1⟩
    rw [centeredSelfAdjointUnitBall_eq_setOf hpair.vanishesOnScalars hμY]
    refine totallyBounded_of_approx fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hβ_tend ε hε
    have hN_lt : β N < ε := by
      have := hN N le_rfl; rwa [Real.dist_eq, sub_zero, abs_of_pos (hβ_pos N)] at this
    let B : Set C(Y, A) := {f : C(Y, A) | IsSelfAdjoint f ∧ L f ≤ 1 ∧ μY f = 0}
    let EN_map : C(Y, A) → C(Y, A) := fun f ↦
      { toFun := fun y ↦ E N (f y), continuous_toFun := (E N).continuous.comp f.continuous }
    refine ⟨EN_map, ?_, fun f hf ↦ ?_⟩
    · obtain ⟨R, hR⟩ := isCompact_univ.isBounded.subset_closedBall y0
      let M : ℝ := max (R + β 0) 0
      have hB_bound : ∀ f ∈ B, ∀ y : Y, ‖f y‖ ≤ M := fun f hf y ↦ by
        have hfy0 : ‖f y0‖ ≤ β 0 := by
          rw [show f y0 = f y0 - E 0 (f y0) by
            have h0 : μ (f y0) = 0 := hf.2.2; rw [hE0 (f y0), h0, zero_smul, sub_zero]]
          exact continuousAF_norm_sub_condExp_le hf.2.1 y0 (hβ_pos 0)
        calc ‖f y‖ ≤ ‖f y - f y0‖ + ‖f y0‖ := norm_le_norm_sub_add _ _
          _ ≤ dist y y0 + β 0 := add_le_add (continuousAF_norm_sub_le_dist hf.2.1 y y0) hfy0
          _ ≤ R + β 0 := add_le_add_left (Metric.mem_closedBall.mp (hR (Set.mem_univ y))) _
          _ ≤ M := le_max_left _ _
      have := hF_fin N; have : ProperSpace (F N) := FiniteDimensional.proper ℂ (F N)
      let Ψ : C(Y, A) → (Y →ᵇ F N) := fun f ↦ BoundedContinuousFunction.mkOfCompact
        { toFun := fun y ↦ ⟨E N (f y), hE_mem N (f y)⟩
          continuous_toFun :=
            ((E N).continuous.comp f.continuous).subtype_mk (fun y ↦ hE_mem N (f y)) }
      have hΨ_in : ∀ (g : Y →ᵇ F N) (y : Y), g ∈ Ψ '' B →
          g y ∈ Metric.closedBall (0 : F N) (‖E N‖ * M) := by
        rintro _ y ⟨f, hf, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right]
        exact ((E N).le_opNorm (f y)).trans
          (mul_le_mul_of_nonneg_left (hB_bound f hf y) (norm_nonneg _))
      have hΨ_equi : Equicontinuous ((↑) : (Ψ '' B) → Y → F N) := fun y ↦ by
        rw [Metric.equicontinuousAt_iff_pair]
        intro η hη
        let r : ℝ := η / (2 * (‖E N‖ + 1))
        refine ⟨Metric.ball y r, Metric.ball_mem_nhds y (by positivity), ?_⟩
        rintro y1 hy1 y2 hy2 ⟨_, ⟨f, hf, rfl⟩⟩
        change dist (⟨E N (f y1), hE_mem N (f y1)⟩ : F N) ⟨E N (f y2), hE_mem N (f y2)⟩ < η
        rw [Subtype.dist_eq, dist_eq_norm, ← map_sub]
        have h12 : dist y1 y2 < 2 * r :=
          ((dist_triangle y1 y y2).trans_eq (by rw [dist_comm y y2])).trans_lt
            ((add_lt_add (Metric.mem_ball.mp hy1) (Metric.mem_ball.mp hy2)).trans_eq (by ring))
        calc ‖E N (f y1 - f y2)‖ ≤ ‖E N‖ * ‖f y1 - f y2‖ := (E N).le_opNorm _
          _ ≤ ‖E N‖ * dist y1 y2 :=
              mul_le_mul_of_nonneg_left (continuousAF_norm_sub_le_dist hf.2.1 y1 y2)
                (norm_nonneg _)
          _ ≤ (‖E N‖ + 1) * dist y1 y2 := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
          _ < (‖E N‖ + 1) * (2 * r) := mul_lt_mul_of_pos_left h12 (by positivity)
          _ = η := by dsimp [r]; field_simp
      have htb_Ψ : TotallyBounded (Ψ '' B) := totallyBounded_closure.mp
        (BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : F N) (‖E N‖ * M))
          (isCompact_closedBall 0 (‖E N‖ * M)) (Ψ '' B) hΨ_in hΨ_equi).totallyBounded
      let ιFN : (Y →ᵇ F N) → C(Y, A) := fun g ↦
        { toFun := fun y ↦ (g y : A)
          continuous_toFun := continuous_subtype_val.comp g.continuous }
      have hιFN_iso : Isometry ιFN := Isometry.of_dist_eq fun g1 g2 ↦ by
        rw [ContinuousMap.dist_eq_iSup, BoundedContinuousFunction.dist_eq_iSup]
        congr 1 with y
      have himg : ιFN '' (Ψ '' B) = EN_map '' B := by
        ext h; exact ⟨by rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩; exact ⟨f, hf, by ext y; rfl⟩,
          by rintro ⟨f, hf, rfl⟩; exact ⟨Ψ f, ⟨f, hf, rfl⟩, by ext y; rfl⟩⟩
      rw [← himg]; exact htb_Ψ.image hιFN_iso.uniformContinuous
    · rw [dist_eq_norm, ContinuousMap.norm_lt_iff _ hε]
      intro y; exact (continuousAF_norm_sub_condExp_le hf.2.1 y (hβ_pos N)).trans_lt hN_lt
  · rw [not_nonempty_iff] at hY
    have hsub : Subsingleton C(Y, A) := ⟨fun f g ↦ by ext y; exact IsEmpty.elim hY y⟩
    have hL_dense : Dense (L.lipschitzSubmodule : Set C(Y, A)) := by
      rw [Metric.dense_iff]; intro f ε hε
      exact ⟨0, by simpa [Subsingleton.elim f (0 : C(Y, A))] using hε,
        L.lipschitzSubmodule.zero_mem⟩
    exact ⟨⟨hL_dense, fun f _ ↦ ⟨fun _ ↦ ⟨0, Subsingleton.elim f _⟩, fun ⟨r, hr⟩ ↦ by
      rw [hr, Subsingleton.elim ((r : ℂ) • (1 : C(Y, A))) 0, L.map_zero]⟩⟩,
      isCompactQuantumMetric_of_subsingleton L⟩

/-- Tensor-product AF compact quantum metric space theorem instantiated via the faithful-trace
orthogonal projections `afCondExp`. -/
theorem isUnitalCompactQuantumMetricSpace_continuousAF_trace
    (Y : Type*) [MetricSpace Y] [CompactSpace Y]
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (F : ℕ → StarSubalgebra ℂ A) (hF_fin : ∀ n, FiniteDimensional ℂ (F n))
    (hF_zero : F 0 = ⊥) (hF_mono : Monotone F) (hF_dense : Dense (⋃ n : ℕ, (F n : Set A)))
    (τ : A →P[ℂ] ℂ) (hτ : IsFaithfulTrace τ) (hτ_one : τ 1 = 1)
    (β : ℕ → ℝ) (hβ_pos : ∀ n, 0 < β n) (hβ_tend : Tendsto β atTop (𝓝 0)) :
    IsUnitalCompactQuantumMetricSpace
      (continuousAFExtendedLipSeminorm Y
        (fun n ↦ have := hF_fin n; afCondExp τ hτ.2 (F n))
        (fun n a ↦ have := hF_fin n; afCondExp_star τ hτ (F n) a) β) := by
  let E : ℕ → A →L[ℂ] A := fun n ↦ have := hF_fin n; afCondExp τ hτ.2 (F n)
  let μ : WeakDual ℂ A := StrongDual.toWeakDual (τ : A →L[ℂ] ℂ)
  exact isUnitalCompactQuantumMetricSpace_continuousAF Y F hF_fin hF_mono hF_dense E
    (fun n a ↦ have := hF_fin n; afCondExp_mem τ hτ.2 (F n) a)
    (fun n a ha ↦ have := hF_fin n; afCondExp_eq_self_of_mem τ hτ.2 (F n) ha)
    (fun n a ↦ have := hF_fin n; afCondExp_star τ hτ (F n) a)
    μ (TauCeti.mem_stateSpace_iff_map_one.mpr ⟨fun a ha ↦ τ.map_nonneg ha, hτ_one⟩)
    (fun a ↦ have := hF_fin 0; afCondExp_eq_smul_one_of_eq_bot τ hτ.2 (F 0) hF_zero hτ_one a)
    β hβ_pos hβ_tend

/-- For a locally compact Hausdorff space `X` whose one-point compactification is metrized by a
compact metric space `Y` via `e : OnePoint X ≃ₜ Y`, and a unital AF algebra `A = cl(⋃ n, F n)`
equipped with a faithful tracial state `τ`, pulling back `L_{\tilde{d}}^{A, \beta}` along the
isometric minimal-unitization embedding `unitizationOnePointHom X Y e A` yields a quantum
Lipschitz triple `(C_0(X, A), L, C_0(X, \mathbb{C} 1_A))`. -/
theorem isQuantumLipschitzTriple_continuousAF
    {X : Type*} [TopologicalSpace X] [T2Space X]
    {Y : Type*} [MetricSpace Y] [CompactSpace Y] (e : OnePoint X ≃ₜ Y)
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (F : ℕ → StarSubalgebra ℂ A) (hF_fin : ∀ n, FiniteDimensional ℂ (F n))
    (hF_zero : F 0 = ⊥) (hF_mono : Monotone F) (hF_dense : Dense (⋃ n : ℕ, (F n : Set A)))
    (τ : A →P[ℂ] ℂ) (hτ : IsFaithfulTrace τ) (hτ_one : τ 1 = 1)
    (β : ℕ → ℝ) (hβ_pos : ∀ n, 0 < β n) (hβ_tend : Tendsto β atTop (𝓝 0)) :
    IsQuantumLipschitzTriple
      (comapLip
        (continuousAFExtendedLipSeminorm Y
          (fun n ↦ have := hF_fin n; afCondExp τ hτ.2 (F n))
          (fun n a ↦ have := hF_fin n; afCondExp_star τ hτ (F n) a) β)
        (unitizationOnePointHom X Y e A))
      (scalarZeroAtInftySubalgebra X A) := by
  let E : ℕ → A →L[ℂ] A := fun n ↦ have := hF_fin n; afCondExp τ hτ.2 (F n)
  let hE_star : ∀ n a, E n (star a) = star (E n a) :=
    fun n a ↦ have := hF_fin n; afCondExp_star τ hτ (F n) a
  let L := continuousAFExtendedLipSeminorm Y E hE_star β
  let ι := unitizationOnePointHom X Y e A
  have hA : Nontrivial A := nontrivial_of_ne (1 : A) 0 fun h10 ↦ by simp [h10] at hτ_one
  have hι : Isometry ι := isometry_unitizationOnePointHom e
  have hL_cqms : IsUnitalCompactQuantumMetricSpace L :=
    isUnitalCompactQuantumMetricSpace_continuousAF_trace Y F hF_fin hF_zero hF_mono hF_dense
      τ hτ hτ_one β hβ_pos hβ_tend
  have hL_vanish : L.VanishesOnScalars := hL_cqms.isLipschitzPair.vanishesOnScalars
  have hdense : Dense ((comapLip L ι).lipschitzSubmodule : Set C₀(X, A)⁺¹) := by
    rw [Metric.dense_iff]
    intro x ε hε
    let f0 : C(Y, A) := ι (x.snd : C₀(X, A)⁺¹)
    have hf0 : f0 (e ∞) = 0 := by simp [f0, ι, unitizationOnePointHom_apply]
    obtain ⟨N, K, g0, hg0_lip, hg0_mem, hg0_zero, hg0_dist⟩ :=
      exists_approx_lipschitz_of_vanish F hF_mono hF_dense f0 (e ∞) hf0 hε
    let g0_onePt : C(OnePoint X, A) := (e.symm.compStarAlgEquiv' ℂ A).symm g0
    let y : C₀(X, A)⁺¹ := Unitization.mk (x.fst, g0_onePt.toZeroAtInfty)
    have hιy : ι y = x.fst • (1 : C(Y, A)) + g0 := by
      ext w
      rcases (⟨e.symm w, (e.apply_symm_apply w).symm⟩ : ∃ p, w = e p) with ⟨p, rfl⟩
      induction p using OnePoint.rec with
      | infty => simp [ι, y, unitizationOnePointHom_apply, hg0_zero]
      | coe t =>
        simp only [ι, unitizationOnePointHom_apply, unitizationToOnePoint_apply_some,
          e.symm_apply_apply, y, ContinuousMap.toZeroAtInfty_apply, ContinuousMap.add_apply,
          ContinuousMap.smul_apply, ContinuousMap.one_apply]
        have h0 : g0_onePt ∞ = 0 := hg0_zero
        have ht : g0_onePt (t : OnePoint X) = g0 (e (t : OnePoint X)) := rfl
        rw [h0, sub_zero, ht]
    have hιx : ι x = x.fst • (1 : C(Y, A)) + f0 := by
      have hx : x = algebraMap ℂ C₀(X, A)⁺¹ x.fst + (x.snd : C₀(X, A)⁺¹) := by
        rw [Unitization.algebraMap_eq_inl]; exact (Unitization.inl_fst_add_inr_snd_eq x).symm
      conv_lhs => rw [hx, map_add, AlgHomClass.commutes]
      simp [f0, Algebra.algebraMap_eq_smul_one]
    have hdist_xy : dist y x < ε := by
      rw [← hι.dist_eq y x, dist_eq_norm, hιy, hιx,
        show x.fst • (1 : C(Y, A)) + g0 - (x.fst • (1 : C(Y, A)) + f0) = g0 - f0 by abel,
        norm_sub_rev]
      exact hg0_dist
    have hL_lt : comapLip L ι y < ⊤ := by
      rw [comapLip_apply, hιy, add_comm, L.map_add_smul_one hL_vanish]
      exact continuousAF_lt_top_of_lipschitzWith_of_mem F hF_mono E
        (fun n a ha ↦ have := hF_fin n; afCondExp_eq_self_of_mem τ hτ.2 (F n) ha)
        hE_star β hβ_pos hg0_lip hg0_mem
    exact ⟨y, hdist_xy, hL_lt⟩
  have hcomap_cqms := isUnitalCompactQuantumMetricSpace_comapLip hL_cqms hι hdense
  exact ⟨⟨hcomap_cqms.isLipschitzPair, isClosed_scalarZeroAtInftySubalgebra,
    isMulCommutative_scalarZeroAtInftySubalgebra,
    containsApproximateUnit_scalarZeroAtInftySubalgebra⟩, hcomap_cqms.isCompactQuantumMetric⟩

end AFCompactQuantumMetric

section HalfOpenIntervalExample

/-- Explicit homeomorphism `OnePoint (Set.Ioc a b) ≃ₜ Set.Icc a b` for `a < b` in `ℝ`, sending
each `x ∈ (a, b]` to `x` and `∞` to `a`, realizing the Euclidean metric on `[a, b]` as a
metrization of the one-point compactification of `(a, b]`. -/
@[expose]
noncomputable def onePointIocHomeomorphIcc (a b : ℝ) (hab : a < b) :
    OnePoint (Set.Ioc a b) ≃ₜ Set.Icc a b :=
  let fFun : OnePoint (Set.Ioc a b) → Set.Icc a b :=
    OnePoint.rec ⟨a, Set.left_mem_Icc.mpr hab.le⟩ fun x : Set.Ioc a b ↦
      ⟨x.1, Set.Ioc_subset_Icc_self x.2⟩
  have hbij : Function.Bijective fFun := by
    refine ⟨fun x y hxy ↦ ?_, fun ⟨r, hr1, hr2⟩ ↦ ?_⟩
    · induction x using OnePoint.rec with
      | infty =>
        induction y using OnePoint.rec with
        | infty => rfl
        | coe z => exact absurd (congrArg Subtype.val hxy).symm z.2.1.ne'
      | coe w =>
        induction y using OnePoint.rec with
        | infty => exact absurd (congrArg (Subtype.val : Set.Icc a b → ℝ) hxy) w.2.1.ne'
        | coe z =>
          exact congrArg OnePoint.some (Subtype.ext (congrArg (Subtype.val : Set.Icc a b → ℝ) hxy))
    · rcases eq_or_lt_of_le hr1 with rfl | hlt
      · exact ⟨∞, rfl⟩
      · exact ⟨(⟨r, hlt, hr2⟩ : Set.Ioc a b), rfl⟩
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective fFun hbij) <| by
    rw [continuous_iff_continuousAt]
    intro p
    induction p using OnePoint.rec with
    | coe x =>
      rw [OnePoint.continuousAt_coe]
      exact (continuous_subtype_val.subtype_mk (fun z : Set.Ioc a b ↦
        Set.Ioc_subset_Icc_self z.2)).continuousAt
    | infty =>
      rw [OnePoint.continuousAt_infty]
      intro s hs
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs
      let K : Set (Set.Ioc a b) := Subtype.val ⁻¹' Set.Icc (a + ε / 2) b
      have hsub : Set.Icc (a + ε / 2) b ⊆ Set.Ioc a b := fun t ht ↦ ⟨by linarith [ht.1], ht.2⟩
      have hK_closed : IsClosed K := isClosed_Icc.preimage continuous_subtype_val
      have hK_compact : IsCompact K := by
        rw [Topology.IsInducing.subtypeVal.isCompact_iff]
        have himg : ((↑) : Set.Ioc a b → ℝ) '' K = Set.Icc (a + ε / 2) b := by
          ext t
          exact ⟨fun ⟨_, hx, htx⟩ ↦ htx ▸ hx, fun ht ↦ ⟨⟨t, hsub ht⟩, ht, rfl⟩⟩
        rw [himg]
        exact isCompact_Icc
      refine ⟨K, hK_closed, hK_compact, fun x hx ↦ hball ?_⟩
      change dist (⟨x.1, Set.Ioc_subset_Icc_self x.2⟩ : Set.Icc a b)
        ⟨a, Set.left_mem_Icc.mpr hab.le⟩ < ε
      rw [Subtype.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr x.2.1)]
      have hx_lt : (x : ℝ) < a + ε / 2 := by
        by_contra hge
        exact hx ⟨not_lt.mp hge, x.2.2⟩
      linarith

/-- Value of `onePointIocHomeomorphIcc` at `x ∈ (a, b]`. -/
@[simp, grind =] theorem onePointIocHomeomorphIcc_coe (a b : ℝ) (hab : a < b) (x : Set.Ioc a b) :
    (onePointIocHomeomorphIcc a b hab (x : OnePoint (Set.Ioc a b)) : ℝ) = x.1 := rfl

/-- Value of `onePointIocHomeomorphIcc` at `∞`. -/
@[simp, grind =] theorem onePointIocHomeomorphIcc_infty (a b : ℝ) (hab : a < b) :
    (onePointIocHomeomorphIcc a b hab ∞ : ℝ) = a := rfl

/-- `onePointIocHomeomorphIcc` preserves the Euclidean metric on `(a, b]`. -/
@[simp, grind =] theorem onePointIocHomeomorphIcc_dist_coe (a b : ℝ) (hab : a < b)
    (x y : Set.Ioc a b) :
    dist (onePointIocHomeomorphIcc a b hab (x : OnePoint (Set.Ioc a b)))
      (onePointIocHomeomorphIcc a b hab (y : OnePoint (Set.Ioc a b))) = dist x y := by
  rw [Subtype.dist_eq, Subtype.dist_eq]; rfl

/-- Distance from `x ∈ (a, b]` to `∞` under `onePointIocHomeomorphIcc`. -/
@[simp, grind =] theorem onePointIocHomeomorphIcc_dist_infty (a b : ℝ) (hab : a < b)
    (x : Set.Ioc a b) :
    dist (onePointIocHomeomorphIcc a b hab (x : OnePoint (Set.Ioc a b)))
      (onePointIocHomeomorphIcc a b hab ∞) = (x : ℝ) - a := by
  rw [Subtype.dist_eq, Real.dist_eq, onePointIocHomeomorphIcc_coe, onePointIocHomeomorphIcc_infty,
    abs_of_pos (sub_pos.mpr x.2.1)]

/-- Instantiation of `isQuantumLipschitzTriple_continuousAF` on any half-open interval `(a, b]`
(`a < b`) via its one-point compactification `onePointIocHomeomorphIcc a b hab`. -/
theorem isQuantumLipschitzTriple_Ioc_continuousAF
    (a b : ℝ) (hab : a < b)
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (F : ℕ → StarSubalgebra ℂ A) (hF_fin : ∀ n, FiniteDimensional ℂ (F n))
    (hF_zero : F 0 = ⊥) (hF_mono : Monotone F) (hF_dense : Dense (⋃ n : ℕ, (F n : Set A)))
    (τ : A →P[ℂ] ℂ) (hτ : IsFaithfulTrace τ) (hτ_one : τ 1 = 1)
    (β : ℕ → ℝ) (hβ_pos : ∀ n, 0 < β n) (hβ_tend : Tendsto β atTop (𝓝 0)) :
    IsQuantumLipschitzTriple
      (comapLip
        (continuousAFExtendedLipSeminorm (Set.Icc a b)
          (fun n ↦ have := hF_fin n; afCondExp τ hτ.2 (F n))
          (fun n x ↦ have := hF_fin n; afCondExp_star τ hτ (F n) x) β)
        (unitizationOnePointHom (Set.Ioc a b) (Set.Icc a b)
          (onePointIocHomeomorphIcc a b hab) A))
      (scalarZeroAtInftySubalgebra (Set.Ioc a b) A) :=
  isQuantumLipschitzTriple_continuousAF (onePointIocHomeomorphIcc a b hab)
    F hF_fin hF_zero hF_mono hF_dense τ hτ hτ_one β hβ_pos hβ_tend

end HalfOpenIntervalExample

section OnePointNatWitness

/-- The quantized interval `{2⁻ⁿ : n ∈ ℕ} ∪ {0} ⊆ ℝ` used to metrize `OnePoint ℕ`. -/
@[expose]
noncomputable def quantizedInterval : Set ℝ :=
  insert (0 : ℝ) (Set.range fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n)

/-- `quantizedInterval` is a compact subset of `ℝ`. -/
theorem isCompact_quantizedInterval : IsCompact quantizedInterval :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).isCompact_insert_range

/-- `quantizedInterval` as a subtype is a compact metric space. -/
instance instCompactSpaceQuantizedInterval : CompactSpace quantizedInterval :=
  isCompact_iff_compactSpace.mp isCompact_quantizedInterval

/-- Explicit homeomorphism `OnePoint ℕ ≃ₜ quantizedInterval` sending `n : ℕ` to `2⁻ⁿ` and `∞` to
`0`, realizing the quantized-interval metric `d(n, m) = |2⁻ⁿ - 2⁻ᵐ|` on `OnePoint ℕ`. -/
@[expose]
noncomputable def onePointNatHomeomorphQuantizedInterval : OnePoint ℕ ≃ₜ quantizedInterval :=
  let fFun : OnePoint ℕ → quantizedInterval :=
    OnePoint.rec ⟨0, Set.mem_insert 0 _⟩ fun n : ℕ ↦
      ⟨(2 : ℝ)⁻¹ ^ n, Set.mem_insert_of_mem 0 ⟨n, rfl⟩⟩
  have hbij : Function.Bijective fFun := by
    have hanti : StrictAnti (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n) :=
      fun _ _ h ↦ pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) h
    refine ⟨fun x y hxy ↦ ?_, fun ⟨r, hr⟩ ↦ ?_⟩
    · induction x using OnePoint.rec with
      | infty =>
        induction y using OnePoint.rec with
        | infty => rfl
        | coe m => exact absurd (congrArg Subtype.val hxy).symm (pow_ne_zero m (by norm_num))
      | coe n =>
        induction y using OnePoint.rec with
        | infty => exact absurd (congrArg Subtype.val hxy) (pow_ne_zero n (by norm_num))
        | coe m => exact congrArg OnePoint.some (hanti.injective (congrArg Subtype.val hxy))
    · rcases hr with rfl | ⟨n, rfl⟩
      · exact ⟨∞, rfl⟩
      · exact ⟨(n : OnePoint ℕ), rfl⟩
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective fFun hbij) <| by
    rw [OnePoint.continuous_iff_from_nat]
    exact tendsto_subtype_rng.mpr
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))

/-- Value of `onePointNatHomeomorphQuantizedInterval` at `n : ℕ`. -/
@[simp, grind =] theorem onePointNatHomeomorphQuantizedInterval_coe (n : ℕ) :
    (onePointNatHomeomorphQuantizedInterval (n : OnePoint ℕ) : ℝ) = (2 : ℝ)⁻¹ ^ n := rfl

/-- Value of `onePointNatHomeomorphQuantizedInterval` at `∞`. -/
@[simp, grind =] theorem onePointNatHomeomorphQuantizedInterval_infty :
    (onePointNatHomeomorphQuantizedInterval ∞ : ℝ) = 0 := rfl

/-- Distance formula on `OnePoint ℕ` induced by `onePointNatHomeomorphQuantizedInterval` for
finite points. -/
@[simp, grind =] theorem onePointNatHomeomorphQuantizedInterval_dist_coe (n m : ℕ) :
    dist (onePointNatHomeomorphQuantizedInterval (n : OnePoint ℕ))
      (onePointNatHomeomorphQuantizedInterval (m : OnePoint ℕ)) =
      |(2 : ℝ)⁻¹ ^ n - (2 : ℝ)⁻¹ ^ m| := by rw [Subtype.dist_eq, Real.dist_eq]; rfl

/-- Distance formula on `OnePoint ℕ` induced by `onePointNatHomeomorphQuantizedInterval` to `∞`.
-/
@[simp, grind =] theorem onePointNatHomeomorphQuantizedInterval_dist_infty (n : ℕ) :
    dist (onePointNatHomeomorphQuantizedInterval (n : OnePoint ℕ))
      (onePointNatHomeomorphQuantizedInterval ∞) = (2 : ℝ)⁻¹ ^ n := by
  rw [Subtype.dist_eq, Real.dist_eq, onePointNatHomeomorphQuantizedInterval_coe,
    onePointNatHomeomorphQuantizedInterval_infty, sub_zero, abs_of_nonneg (by positivity)]

/-- Normalized matrix trace `(1/2) Tr` on `M_2(ℂ)` as a positive continuous linear functional. -/
noncomputable def halfTraceMatrixTwo : CStarMatrix (Fin 2) (Fin 2) ℂ →P[ℂ] ℂ :=
  PositiveContinuousLinearMap.mk₀
    { toFun := fun M ↦ ((2 : ℂ)⁻¹ * (CStarMatrix.ofMatrixL.symm M).trace)
      map_add' := fun M N ↦ by simp [map_add, Matrix.trace_add, mul_add]
      map_smul' := fun c M ↦ by
        simp only [map_smul, Matrix.trace_smul, smul_eq_mul, RingHom.id_apply]; ring
      cont := continuous_const.mul ((show Continuous (fun X : Matrix (Fin 2) (Fin 2) ℂ ↦ X.trace)
        by
          change Continuous (fun X : Matrix (Fin 2) (Fin 2) ℂ ↦ ∑ i : Fin 2, X i i)
          fun_prop).comp CStarMatrix.ofMatrixL.symm.continuous) }
    fun M hM ↦ by
      obtain ⟨R, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM
      let A := CStarMatrix.ofMatrix.symm R
      have htr : (CStarMatrix.ofMatrixL.symm (star R * R)).trace =
          ∑ i : Fin 2, ∑ j : Fin 2, star (A j i) * A j i := by
        change (CStarMatrix.ofMatrix.symm (star R * R)).trace = _
        rw [CStarMatrix.ofMatrix_symm_mul, CStarMatrix.ofMatrix_symm_star]
        simp [A, Matrix.trace, Matrix.mul_apply, Matrix.conjTranspose_apply]
      change 0 ≤ (2 : ℂ)⁻¹ * (CStarMatrix.ofMatrixL.symm (star R * R)).trace
      rw [htr, show (2 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) by norm_num]
      exact mul_nonneg (Complex.zero_le_real.mpr (by norm_num))
        (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ star_mul_self_nonneg (A j i))

private lemma halfTraceMatrixTwo_apply (M : CStarMatrix (Fin 2) (Fin 2) ℂ) :
    halfTraceMatrixTwo M = (2 : ℂ)⁻¹ * (CStarMatrix.ofMatrix.symm M).trace := rfl

/-- `halfTraceMatrixTwo` is a faithful trace on `M_2(ℂ)`. -/
theorem halfTraceMatrixTwo_isFaithfulTrace : IsFaithfulTrace halfTraceMatrixTwo := by
  refine ⟨fun M N ↦ ?_, fun M hM h0 ↦ ?_⟩
  · simp only [halfTraceMatrixTwo_apply, CStarMatrix.ofMatrix_symm_mul]
    rw [Matrix.trace_mul_comm]
  · obtain ⟨R, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM
    let A := CStarMatrix.ofMatrix.symm R
    have htr : (CStarMatrix.ofMatrix.symm (star R * R)).trace =
        ∑ i : Fin 2, ∑ j : Fin 2, star (A j i) * A j i := by
      rw [CStarMatrix.ofMatrix_symm_mul, CStarMatrix.ofMatrix_symm_star]
      simp [A, Matrix.trace, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [halfTraceMatrixTwo_apply, htr] at h0
    have hre0 : ∑ i : Fin 2, ∑ j : Fin 2, (star (A j i) * A j i).re = 0 := by
      simpa [Complex.re_sum] using
        congrArg Complex.re ((mul_eq_zero.mp h0).resolve_left (by norm_num))
    have hterm_nonneg : ∀ j i : Fin 2, 0 ≤ (star (A j i) * A j i).re := fun j i ↦ by
      rw [Complex.star_def, Complex.conj_mul']; norm_cast; positivity
    have hA0 : ∀ j i : Fin 2, A j i = 0 := fun j i ↦ by
      have hi := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hterm_nonneg j i)).mp hre0 i (Finset.mem_univ i)
      have hj := (Finset.sum_eq_zero_iff_of_nonneg
        (fun k _ ↦ hterm_nonneg k i)).mp hi j (Finset.mem_univ j)
      rw [Complex.star_def, Complex.conj_mul'] at hj; norm_cast at hj
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hj)
    have hR0 : R = 0 := by apply CStarMatrix.ofMatrix.symm.injective; ext j i; exact hA0 j i
    simp [hR0]

/-- Two-step filtration `F 0 = ℂ 1` and `F (n + 1) = M_2(ℂ)` used in the `M_2(ℂ)` witness. -/
@[expose]
def matrixTwoFiltration : ℕ → StarSubalgebra ℂ (CStarMatrix (Fin 2) (Fin 2) ℂ)
  | 0 => ⊥
  | _ + 1 => ⊤

/-- Finite-dimensionality of each filtration stage `matrixTwoFiltration n`. -/
instance instFiniteDimensionalMatrixTwoFiltration (n : ℕ) :
    FiniteDimensional ℂ (matrixTwoFiltration n) := by
  cases n with
  | zero =>
    change FiniteDimensional ℂ (⊥ : StarSubalgebra ℂ (CStarMatrix (Fin 2) (Fin 2) ℂ))
    have htop : (⊤ : Submodule ℂ (⊥ : StarSubalgebra ℂ
        (CStarMatrix (Fin 2) (Fin 2) ℂ))) = Submodule.span ℂ {(1 : _)} := by
      symm; rw [Submodule.eq_top_iff']; rintro ⟨x, hx⟩
      obtain ⟨c, rfl⟩ := StarSubalgebra.mem_bot.mp hx
      exact Submodule.mem_span_singleton.mpr
        ⟨c, Subtype.ext (Algebra.algebraMap_eq_smul_one c).symm⟩
    exact Module.finite_def.mpr (htop ▸ Submodule.fg_span (Set.finite_singleton _))
  | succ _ =>
    change FiniteDimensional ℂ (⊤ : StarSubalgebra ℂ (CStarMatrix (Fin 2) (Fin 2) ℂ))
    let e : Matrix (Fin 2) (Fin 2) ℂ ≃ₗ[ℂ]
        (⊤ : StarSubalgebra ℂ (CStarMatrix (Fin 2) (Fin 2) ℂ)) :=
      { toFun := fun M ↦ ⟨CStarMatrix.ofMatrix M, trivial⟩
        invFun := fun x ↦ CStarMatrix.ofMatrix.symm x.1
        left_inv := fun M ↦ CStarMatrix.ofMatrix.symm_apply_apply M
        right_inv := fun ⟨x, _⟩ ↦ Subtype.ext (CStarMatrix.ofMatrix.apply_symm_apply x)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    exact Module.Finite.equiv e

/-- Non-vacuity witness on an infinite-dimensional noncommutative algebra:
`C_0(ℕ, M_2(ℂ))` equipped with the quantized-interval metrization
`onePointNatHomeomorphQuantizedInterval` and normalized matrix trace forms a quantum Lipschitz
triple. -/
theorem isQuantumLipschitzTriple_quantizedInterval_matrixTwo :
    IsQuantumLipschitzTriple
      (comapLip
        (continuousAFExtendedLipSeminorm quantizedInterval
          (fun n ↦ afCondExp halfTraceMatrixTwo halfTraceMatrixTwo_isFaithfulTrace.2
            (matrixTwoFiltration n))
          (fun n a ↦ afCondExp_star halfTraceMatrixTwo halfTraceMatrixTwo_isFaithfulTrace
            (matrixTwoFiltration n) a)
          (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n))
        (unitizationOnePointHom ℕ quantizedInterval onePointNatHomeomorphQuantizedInterval
          (CStarMatrix (Fin 2) (Fin 2) ℂ)))
      (scalarZeroAtInftySubalgebra ℕ (CStarMatrix (Fin 2) (Fin 2) ℂ)) := by
  have hF_mono : Monotone matrixTwoFiltration := fun m n hmn ↦ by
    cases m <;> cases n <;> first | exact le_rfl | exact bot_le | omega
  have hF_dense :
      Dense (⋃ n : ℕ, (matrixTwoFiltration n : Set (CStarMatrix (Fin 2) (Fin 2) ℂ))) := by
    have huniv :
        (⋃ n : ℕ, (matrixTwoFiltration n : Set (CStarMatrix (Fin 2) (Fin 2) ℂ))) = Set.univ := by
      ext M; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      exact ⟨1, trivial⟩
    rw [huniv]; exact dense_univ
  have hτ_one : halfTraceMatrixTwo 1 = 1 := by
    rw [halfTraceMatrixTwo_apply]
    change (2 : ℂ)⁻¹ * (CStarMatrix.ofMatrix.symm
      (CStarMatrix.ofMatrix (1 : Matrix (Fin 2) (Fin 2) ℂ))).trace = 1
    simp [Matrix.trace]
  exact isQuantumLipschitzTriple_continuousAF onePointNatHomeomorphQuantizedInterval
    matrixTwoFiltration (fun _ ↦ inferInstance) rfl hF_mono hF_dense
    halfTraceMatrixTwo halfTraceMatrixTwo_isFaithfulTrace hτ_one
    (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n) (fun _ ↦ by positivity)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))

end OnePointNatWitness

end Papers.arxiv_2604_02117
