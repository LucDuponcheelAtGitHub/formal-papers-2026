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

public import Papers.arxiv_2604_02117.UnitalBures
public import Papers.arxiv_2604_02117.UnitizationTrace

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The Bures Metric and Heine–Borel Theorem on Density Spaces of C*-Algebras

This module formalizes Sections 3 and 3.1 of `arXiv:2604.02117v2`: the Bures metric, trace
$L^1$-norm, Fuchs–van de Graaf inequalities, topological comparisons, and the Heine–Borel
compactness characterization for density spaces of general (unital or non-unital) C*-algebras
equipped with a faithful trace.

By constructing a trace- and faithfulness-preserving positive linear extension from any
C*-algebra `A` (unital or non-unital) to its minimal unitization `A⁺¹` — agreeing with
`unitizePCLM` when `A` has no unit (`IsNonUnital A`) and splitting via the central projection
`(0, e) ∈ A⁺¹` when `A` possesses a two-sided identity `e` — every theorem in this file holds
uniformly for any `[NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]` (unital or
non-unital) with zero redundant hypotheses, while also providing the explicit unitization transfer
lemmas for `A → A⁺¹`.

## Main declarations

* `fidelity_unitize_inr`, `buresDist_unitize_inr`, `l1Norm_unitize_inr`: compatibility of fidelity,
  Bures distance, and the trace $L^1$-norm with the canonical embedding `A → A⁺¹` and trace
  extension `unitizePCLM τ`.
* `l1Norm_add_le`, `l1Norm_eq_zero_iff`, `l1Norm_star`: triangle inequality, definiteness, and
  adjoint invariance of the trace $L^1$-norm on any C*-algebra.
* `l1NormedAddCommGroup`, `l1NormedSpace`, `l1NormedSpaceReal`, `l1DensityMetricSpace`: the normed
  vector space structure `(A, ‖·‖_{τ,1})` over `ℂ` and `ℝ`, and its induced subspace metric on
  `densitySpace τ`.
* `fidelity_comm`, `fidelity_self`, `fidelity_le_one`: symmetry, normalization, and upper bound
  `≤ 1` of fidelity on `densitySpace τ`.
* `buresDist_self`, `buresDist_comm`, `buresDist_eq_zero_iff`, `buresDist_triangle`,
  `buresMetricSpace`: metric space axioms and `MetricSpace (densitySpace τ)` structure for the
  Bures distance on any C*-algebra (unital or non-unital) with a faithful trace (applying without
  redundant hypotheses whether `A` is unital or genuinely non-unital).
* `fuchs_van_de_graaf`, `fuchs_van_de_graaf_bures`, `buresUniformSpace_eq_l1UniformSpace`,
  `buresTopology_eq_l1Topology`: Fuchs–van de Graaf inequalities and equality of the uniformities
  and topologies induced by $d_B^\tau$ and $d_1^\tau$ on `densitySpace τ`.
* `continuous_cstarNorm_to_bures`, `cstarNormTopology_le_buresTopology`: the C*-norm subspace
  topology on `densitySpace τ` is finer than the Bures metric topology.
* `compactSpace_bures_iff_finiteDimensional`, `not_compactSpace_bures_iff_infiniteDimensional`,
  `not_compactSpace_bures_of_isNonUnital`: the Heine–Borel theorem for Bures density spaces and its
  non-compactness corollary for genuinely non-unital C*-algebras.

## Source correspondence

Cites `main2.tex` (`arXiv:2604.02117v2`):
* Lemma `\label{l:bures-unitization}`: `fidelity_unitize_inr`, `buresDist_unitize_inr`,
  `l1Norm_unitize_inr`.
* Theorem `\label{t:bures-metric-non-unital}`: `fidelity_comm`, `fidelity_self`, `fidelity_le_one`,
  `buresDist_self`, `buresDist_comm`, `buresDist_eq_zero_iff`, `buresDist_triangle`,
  `buresMetricSpace`.
* Theorem-Definition `\label{p:l1-trace-topology}`: `l1Norm_add_le`, `l1Norm_eq_zero_iff`,
  `l1NormedAddCommGroup`, `l1NormedSpace`, `l1NormedSpaceReal`, `l1DensityMetricSpace`.
* Theorem `\label{t:l1-homeo}`: `fuchs_van_de_graaf`, `fuchs_van_de_graaf_bures`,
  `buresUniformSpace_eq_l1UniformSpace`, `buresTopology_eq_l1Topology`.
* Theorem `\label{t:c*-norm-bures}`: `continuous_cstarNorm_to_bures`,
  `cstarNormTopology_le_buresTopology`.
* Proposition `\label{p:l1-star-invariant}`: `l1Norm_star`.
* Theorem `\label{t:hb-bures}`: `compactSpace_bures_iff_finiteDimensional`,
  `not_compactSpace_bures_iff_infiniteDimensional`.
* Corollary at `main2.tex` line 819: `not_compactSpace_bures_of_isNonUnital`.

## Formalization Notes

In `arXiv:2604.02117v2`, the proof of Theorem `\label{t:l1-homeo}` (`main2.tex` lines 589–591)
writes $d_1^\tau(x_n, x) \le 2\sqrt{1 - F_\tau(x_n, x)}$ (omitting the exponent $2$ on
$F_\tau(x_n, x)$ from line 562); both $2\sqrt{1 - F_\tau(x_n, x)^2}$ and
$2\sqrt{2}\sqrt{1 - F_\tau(x_n, x)}$ tend to $0$ as $F_\tau(x_n, x) \to 1$, and Theorem
`\label{t:l1-homeo}` holds verbatim as stated (`fuchs_van_de_graaf_bures`,
`buresTopology_eq_l1Topology`).
-/

@[expose] public section

open Filter Set CStarAlgebra
open scoped ComplexOrder ComplexStarModule CStarAlgebra Topology Uniformity

namespace Papers.arxiv_2604_02117

/-! ### Unitization Compatibility and Unified Extension Bridge -/

section UnitizationBridge

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- The trace $L^1$-norm on the minimal unitization `A⁺¹` associated with a positive functional
`ψ : A⁺¹ →P[ℂ] ℂ` extending `τ` along `Unitization.inr` restricts on `A` to `l1Norm τ`. -/
private lemma l1Norm_inr_of_extends {τ : A →P[ℂ] ℂ} {ψ : A⁺¹ →P[ℂ] ℂ}
    (hinr : ∀ a : A, ψ (a : A⁺¹) = τ a) (a : A) :
    l1Norm ψ (a : A⁺¹) = l1Norm τ a := by
  rw [l1Norm_def, l1Norm_def, unitization_abs_inr, hinr]

/-- Fidelity on `A⁺¹` associated with `ψ` extending `τ` along `Unitization.inr` restricts on `A` to
`fidelity τ`. -/
private lemma fidelity_inr_of_extends {τ : A →P[ℂ] ℂ} {ψ : A⁺¹ →P[ℂ] ℂ}
    (hinr : ∀ a : A, ψ (a : A⁺¹) = τ a) (x y : A) :
    fidelity ψ (x : A⁺¹) (y : A⁺¹) = fidelity τ x y := by
  rw [fidelity_def, fidelity_def, Unitization.sqrt_inr, Unitization.sqrt_inr,
    ← Unitization.inr_mul, unitization_abs_inr, hinr]

/-- Bures distance on `A⁺¹` associated with `ψ` extending `τ` along `Unitization.inr` restricts on
`A` to `buresDist τ`. -/
private lemma buresDist_inr_of_extends {τ : A →P[ℂ] ℂ} {ψ : A⁺¹ →P[ℂ] ℂ}
    (hinr : ∀ a : A, ψ (a : A⁺¹) = τ a) (x y : A) :
    buresDist ψ (x : A⁺¹) (y : A⁺¹) = buresDist τ x y := by
  rw [buresDist_def, buresDist_def, fidelity_inr_of_extends hinr]

/-- The trace $L^1$-norm on the minimal unitization `A⁺¹` associated with `unitizePCLM τ` restricts
on `A` to the trace $L^1$-norm associated with `τ`. -/
@[simp, grind =]
theorem l1Norm_unitize_inr (τ : A →P[ℂ] ℂ) (a : A) :
    l1Norm (unitizePCLM τ) (a : A⁺¹) = l1Norm τ a :=
  l1Norm_inr_of_extends (unitizePCLM_inr τ) a

/-- Fidelity on the minimal unitization `A⁺¹` associated with `unitizePCLM τ` restricts on `A` to
the fidelity associated with `τ`. -/
@[simp, grind =]
theorem fidelity_unitize_inr (τ : A →P[ℂ] ℂ) (x y : A) :
    fidelity (unitizePCLM τ) (x : A⁺¹) (y : A⁺¹) = fidelity τ x y :=
  fidelity_inr_of_extends (unitizePCLM_inr τ) x y

/-- The Bures distance on the minimal unitization `A⁺¹` associated with `unitizePCLM τ` restricts
on `A` to the Bures distance associated with `τ`. -/
@[simp, grind =]
theorem buresDist_unitize_inr (τ : A →P[ℂ] ℂ) (x y : A) :
    buresDist (unitizePCLM τ) (x : A⁺¹) (y : A⁺¹) = buresDist τ x y :=
  buresDist_inr_of_extends (unitizePCLM_inr τ) x y

/-- Every positive continuous linear functional `ρ` on a C*-algebra `A` (whether genuinely
non-unital or possessing a unit) admits a positive continuous linear extension `ψ : A⁺¹ →P[ℂ] ℂ`
along `Unitization.inr` that preserves both traciality and faithfulness. When `IsNonUnital A`, we
take `ψ = unitizePCLM ρ`; when `A` has a two-sided unit `e`, `(c, a) ↦ (c, a + c • e)` identifies
`A⁺¹` with `ℂ × A` and we take `ψ(c, a) = ρ(a + c • e) + c`. -/
private lemma exists_unitization_extension (ρ : A →P[ℂ] ℂ) :
    ∃ ψ : A⁺¹ →P[ℂ] ℂ,
      (∀ a : A, ψ (a : A⁺¹) = ρ a) ∧
      (IsTrace ρ → IsTrace ψ) ∧
      (IsFaithful ρ → IsFaithful ψ) := by
  by_cases hA : IsNonUnital A
  · refine ⟨unitizePCLM ρ, unitizePCLM_inr ρ,
      isTrace_unitizePCLM, isFaithful_unitizePCLM hA⟩
  · rw [isNonUnital_iff] at hA
    push Not at hA
    obtain ⟨e, he⟩ := hA
    have he_star : star e = e := by
      have hse : star e * e = star e := (he (star e)).2
      have hse' : star e * e = e := by simpa [star_mul] using congr_arg star hse
      exact hse.symm.trans hse'
    have hproj_nonneg : ∀ x : A⁺¹, 0 ≤ x → 0 ≤ x.fst ∧ 0 ≤ x.snd + x.fst • e := by
      intro x hx
      have hmul : star (e : A⁺¹) * x * (e : A⁺¹) = ((x.snd + x.fst • e : A) : A⁺¹) := by
        ext
        · simp
        · simp only [Unitization.snd_mul, Unitization.fst_mul, Unitization.snd_inr,
            Unitization.fst_inr, ← Unitization.inr_star, he_star, zero_smul, zero_add, zero_mul,
            add_zero, (he _).1, (he _).2]
          exact add_comm _ _
      have hfst_nonneg : 0 ≤ x.fst := by
        have hsq : x = star (CFC.sqrt x) * CFC.sqrt x := by
          rw [(CFC.sqrt_nonneg x).star_eq, CFC.sqrt_mul_sqrt_self x hx]
        have hf : x.fst = star (CFC.sqrt x).fst * (CFC.sqrt x).fst := by
          simpa using congr_arg (fun z : A⁺¹ ↦ z.fst) hsq
        rw [hf]
        exact star_mul_self_nonneg _
      have hsnd_nonneg : 0 ≤ x.snd + x.fst • e := by
        rw [← Unitization.inr_nonneg_iff, ← hmul]
        exact star_left_conjugate_nonneg hx (e : A⁺¹)
      exact ⟨hfst_nonneg, hsnd_nonneg⟩
    let ψ_clm : A⁺¹ →L[ℂ] ℂ :=
      { toFun := fun x ↦ ρ (x.snd + x.fst • e) + x.fst
        map_add' := fun x y ↦ by
          simp only [Unitization.snd_add, Unitization.fst_add, add_smul, map_add]
          ring
        map_smul' := fun c x ↦ by
          simp only [Unitization.snd_smul, Unitization.fst_smul, smul_eq_mul, RingHom.id_apply]
          have hsmul : c • x.snd + (c * x.fst) • e = c • (x.snd + x.fst • e) := by
            rw [smul_add, smul_smul]
          rw [hsmul, map_smul, smul_eq_mul]
          ring
        cont := by fun_prop }
    let ψ : A⁺¹ →P[ℂ] ℂ := PositiveContinuousLinearMap.mk₀ ψ_clm fun x hx ↦
      add_nonneg (ρ.map_nonneg (hproj_nonneg x hx).2) (hproj_nonneg x hx).1
    refine ⟨ψ, fun a ↦ ?_, fun htr x y ↦ ?_, fun hf x hx h0 ↦ ?_⟩
    · change ρ (a + (0 : ℂ) • e) + 0 = ρ a
      simp
    · change ρ ((x * y).snd + (x * y).fst • e) + (x * y).fst =
        ρ ((y * x).snd + (y * x).fst • e) + (y * x).fst
      have hprod : ∀ u v : A⁺¹,
          (u * v).snd + (u * v).fst • e = (u.snd + u.fst • e) * (v.snd + v.fst • e) := by
        intro u v
        simp only [Unitization.snd_mul, Unitization.fst_mul, add_mul, mul_add, smul_mul_assoc,
          mul_smul_comm, smul_add, smul_smul, (he _).1, (he _).2]
        rw [mul_comm v.fst u.fst]
        abel
      rw [hprod x y, hprod y x, htr]
      simp only [Unitization.fst_mul]
      ring
    · obtain ⟨hfst0, hsnd0⟩ := hproj_nonneg x hx
      have hρ0 : 0 ≤ ρ (x.snd + x.fst • e) := ρ.map_nonneg hsnd0
      rw [Complex.le_def] at hfst0 hρ0
      simp only [Complex.zero_re, Complex.zero_im] at hfst0 hρ0
      change ρ (x.snd + x.fst • e) + x.fst = 0 at h0
      have hre_sum : (ρ (x.snd + x.fst • e)).re + x.fst.re = 0 := by
        simpa using congr_arg Complex.re h0
      have hfst_re0 : x.fst.re = 0 := by linarith [hρ0.1, hfst0.1]
      have hfst_eq0 : x.fst = 0 := Complex.ext (by simp [hfst_re0]) (by simp [← hfst0.2])
      rw [hfst_eq0, zero_smul, add_zero, add_zero] at h0
      rw [hfst_eq0, zero_smul, add_zero] at hsnd0
      have hsnd_eq0 : x.snd = 0 := hf _ hsnd0 h0
      ext
      · exact hfst_eq0
      · exact hsnd_eq0

end UnitizationBridge

/-! ### Trace $L^1$-Norm and Induced Topology -/

section L1Norm

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Triangle inequality for the trace $L^1$-norm on any C*-algebra (unital or non-unital) equipped
with a faithful trace. -/
theorem l1Norm_add_le {τ : A →P[ℂ] ℂ} (hτ : IsFaithfulTrace τ) (a b : A) :
    l1Norm τ (a + b) ≤ l1Norm τ a + l1Norm τ b := by
  obtain ⟨ψ, hinr, htr, -⟩ := exists_unitization_extension τ
  rw [← l1Norm_inr_of_extends hinr (a + b), ← l1Norm_inr_of_extends hinr a,
    ← l1Norm_inr_of_extends hinr b, Unitization.inr_add]
  exact l1Norm_add_le_unital ψ (htr hτ.1) (a : A⁺¹) (b : A⁺¹)

/-- Definiteness of the trace $L^1$-norm on any C*-algebra (unital or non-unital) equipped with a
faithful trace: `l1Norm τ a = 0 ↔ a = 0`. -/
theorem l1Norm_eq_zero_iff {τ : A →P[ℂ] ℂ} (hτ : IsFaithfulTrace τ) (a : A) :
    l1Norm τ a = 0 ↔ a = 0 := by
  obtain ⟨ψ, hinr, -, hf⟩ := exists_unitization_extension τ
  rw [← l1Norm_inr_of_extends hinr a, l1Norm_eq_zero_iff_unital ψ (hf hτ.2) (a : A⁺¹),
    ← Unitization.inr_zero ℂ, Unitization.inr_injective.eq_iff]

/-- Adjoint invariance of the trace $L^1$-norm on any C*-algebra (unital or non-unital) equipped
with a faithful trace: `‖star x‖_{τ,1} = ‖x‖_{τ,1}`. -/
theorem l1Norm_star {τ : A →P[ℂ] ℂ} (hτ : IsFaithfulTrace τ) (x : A) :
    l1Norm τ (star x) = l1Norm τ x := by
  obtain ⟨ψ, hinr, htr, -⟩ := exists_unitization_extension τ
  rw [← l1Norm_inr_of_extends hinr (star x), ← l1Norm_inr_of_extends hinr x, Unitization.inr_star]
  exact l1Norm_star_unital ψ (htr hτ.1) (x : A⁺¹)

/-- The `NormedAddCommGroup` structure on `A` induced by the trace $L^1$-norm `l1Norm τ` for a
faithful trace `τ`, with `‖x‖ = l1Norm τ x` and `dist x y = l1Norm τ (x - y)`. Defined as an
`@[instance_reducible]` definition rather than a global instance to avoid norm/topology diamonds
with the C*-norm on `A`. -/
@[instance_reducible]
noncomputable def l1NormedAddCommGroup {τ : A →P[ℂ] ℂ} (hτ : IsFaithfulTrace τ) :
    NormedAddCommGroup A where
  norm x := l1Norm τ x
  dist x y := l1Norm τ (x - y)
  dist_self x := by simp
  dist_comm x y := by rw [← l1Norm_neg, neg_sub]
  dist_triangle x y z := by
    have hsub : x - z = (x - y) + (y - z) := by abel
    rw [hsub]
    exact l1Norm_add_le hτ (x - y) (y - z)
  eq_of_dist_eq_zero {x y} h := sub_eq_zero.mp ((l1Norm_eq_zero_iff hτ (x - y)).mp h)
  dist_eq x y := by
    change l1Norm τ (x - y) = l1Norm τ (-x + y)
    rw [← l1Norm_neg]
    congr 1
    abel

@[simp]
theorem l1NormedAddCommGroup_norm {τ : A →P[ℂ] ℂ} (hτ : IsFaithfulTrace τ) (x : A) :
    @Norm.norm A (l1NormedAddCommGroup hτ).toNorm x = l1Norm τ x :=
  rfl

@[simp]
theorem l1NormedAddCommGroup_dist {τ : A →P[ℂ] ℂ} (hτ : IsFaithfulTrace τ) (x y : A) :
    @Dist.dist A (l1NormedAddCommGroup hτ).toDist x y = l1Norm τ (x - y) :=
  rfl

/-- The complex `NormedSpace` structure on `(A, l1NormedAddCommGroup hτ)`. -/
@[instance_reducible]
noncomputable def l1NormedSpace {τ : A →P[ℂ] ℂ} (hτ : IsFaithfulTrace τ) :
    @NormedSpace ℂ A _ (l1NormedAddCommGroup hτ).toSeminormedAddCommGroup :=
  @NormedSpace.mk ℂ A _ (l1NormedAddCommGroup hτ).toSeminormedAddCommGroup _
    fun c x ↦ (l1Norm_smul τ c x).le

/-- The real `NormedSpace` structure on `(A, l1NormedAddCommGroup hτ)`. -/
@[instance_reducible]
noncomputable def l1NormedSpaceReal {τ : A →P[ℂ] ℂ} (hτ : IsFaithfulTrace τ) :
    @NormedSpace ℝ A _ (l1NormedAddCommGroup hτ).toSeminormedAddCommGroup :=
  @NormedSpace.mk ℝ A _ (l1NormedAddCommGroup hτ).toSeminormedAddCommGroup _
    fun r x ↦ by
      change l1Norm τ (r • x) ≤ ‖r‖ * l1Norm τ x
      rw [← Complex.coe_smul, l1Norm_smul, Complex.norm_real]

/-- The `MetricSpace` structure on `densitySpace τ` induced as a metric subspace of
`l1NormedAddCommGroup hτ`, with `dist x y = l1Norm τ (x.1 - y.1)`. Defined as an
`@[instance_reducible]` definition rather than a global instance to avoid topology diamonds with
the C*-norm subspace topology. -/
@[instance_reducible]
noncomputable def l1DensityMetricSpace {τ : A →P[ℂ] ℂ} (hτ : IsFaithfulTrace τ) :
    MetricSpace (densitySpace τ) :=
  @Subtype.metricSpace A (fun a ↦ a ∈ densitySpace τ) (l1NormedAddCommGroup hτ).toMetricSpace

@[simp]
theorem l1DensityMetricSpace_dist {τ : A →P[ℂ] ℂ} (hτ : IsFaithfulTrace τ)
    (x y : densitySpace τ) :
    @Dist.dist (densitySpace τ) (l1DensityMetricSpace hτ).toDist x y = l1Norm τ (x.1 - y.1) := by
  rw [@Subtype.dist_eq A (l1NormedAddCommGroup hτ).toPseudoMetricSpace (fun a ↦ a ∈ densitySpace τ)]
  rfl

end L1Norm

/-! ### Fidelity and Bures Metric on General C*-Algebras -/

section BuresMetric

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Symmetry of fidelity on any C*-algebra (unital or non-unital) equipped with a faithful trace. -/
theorem fidelity_comm {τ : A →P[ℂ] ℂ} (hτ : IsFaithfulTrace τ) (x y : A) :
    fidelity τ x y = fidelity τ y x := by
  have hstar : star (CFC.sqrt x * CFC.sqrt y) = CFC.sqrt y * CFC.sqrt x := by
    rw [star_mul, (CFC.sqrt_nonneg x).star_eq, (CFC.sqrt_nonneg y).star_eq]
  rw [fidelity_def, fidelity_def, ← hstar]
  exact (l1Norm_star hτ (CFC.sqrt x * CFC.sqrt y)).symm

/-- Fidelity of any density element `x ∈ densitySpace τ` with itself equals `1`. -/
theorem fidelity_self (τ : A →P[ℂ] ℂ) {x : A} (hx : x ∈ densitySpace τ) :
    fidelity τ x x = 1 := by
  rw [fidelity_def, CFC.sqrt_mul_sqrt_self x hx.1, CFC.abs_of_nonneg x hx.1, hx.2, Complex.one_re]

/-- Fidelity between any two density elements `x, y ∈ densitySpace τ` is at most `1`. -/
theorem fidelity_le_one {τ : A →P[ℂ] ℂ} (hτ : IsFaithfulTrace τ)
    {x y : A} (hx : x ∈ densitySpace τ) (hy : y ∈ densitySpace τ) :
    fidelity τ x y ≤ 1 := by
  obtain ⟨ψ, hinr, htr, -⟩ := exists_unitization_extension τ
  rw [← fidelity_inr_of_extends hinr x y]
  exact fidelity_le_one_unital ψ (htr hτ.1)
    (Unitization.inr_nonneg_iff.mpr hx.1) (Unitization.inr_nonneg_iff.mpr hy.1)
    ((hinr x).trans hx.2) ((hinr y).trans hy.2)

/-- The Bures distance from any density element `x ∈ densitySpace τ` to itself is `0`. -/
theorem buresDist_self (τ : A →P[ℂ] ℂ) {x : A} (hx : x ∈ densitySpace τ) :
    buresDist τ x x = 0 := by
  rw [buresDist_def, fidelity_self τ hx, sub_self, Real.sqrt_zero]

/-- Symmetry of the Bures distance on any C*-algebra (unital or non-unital) equipped with a
faithful trace. -/
theorem buresDist_comm {τ : A →P[ℂ] ℂ} (hτ : IsFaithfulTrace τ) (x y : A) :
    buresDist τ x y = buresDist τ y x := by
  rw [buresDist_def, buresDist_def, fidelity_comm hτ x y]

/-- Coincidence axiom for the Bures distance on `densitySpace τ` for any C*-algebra (unital or
non-unital) equipped with a faithful trace: `buresDist τ x y = 0 ↔ x = y`. -/
theorem buresDist_eq_zero_iff {τ : A →P[ℂ] ℂ} (hτ : IsFaithfulTrace τ)
    {x y : A} (hx : x ∈ densitySpace τ) (hy : y ∈ densitySpace τ) :
    buresDist τ x y = 0 ↔ x = y := by
  obtain ⟨ψ, hinr, htr, hf⟩ := exists_unitization_extension τ
  rw [← buresDist_inr_of_extends hinr x y,
    buresDist_eq_zero_iff_unital ψ (htr hτ.1) (hf hτ.2)
      (Unitization.inr_nonneg_iff.mpr hx.1) (Unitization.inr_nonneg_iff.mpr hy.1)
      ((hinr x).trans hx.2) ((hinr y).trans hy.2),
    Unitization.inr_injective.eq_iff]

/-- Triangle inequality for the Bures distance on `densitySpace τ` for any C*-algebra (unital or
non-unital) equipped with a faithful trace. -/
theorem buresDist_triangle {τ : A →P[ℂ] ℂ} (hτ : IsFaithfulTrace τ)
    {x y z : A} (hx : x ∈ densitySpace τ) (hy : y ∈ densitySpace τ) (hz : z ∈ densitySpace τ) :
    buresDist τ x z ≤ buresDist τ x y + buresDist τ y z := by
  obtain ⟨ψ, hinr, htr, -⟩ := exists_unitization_extension τ
  rw [← buresDist_inr_of_extends hinr x z, ← buresDist_inr_of_extends hinr x y,
    ← buresDist_inr_of_extends hinr y z]
  exact buresDist_triangle_unital ψ (htr hτ.1)
    (Unitization.inr_nonneg_iff.mpr hx.1) (Unitization.inr_nonneg_iff.mpr hz.1)
    (Unitization.inr_nonneg_iff.mpr hy.1)
    ((hinr x).trans hx.2) ((hinr z).trans hz.2) ((hinr y).trans hy.2)

/-- The `MetricSpace` structure on `densitySpace τ` induced by the Bures distance `buresDist τ` on
any C*-algebra (unital or non-unital) equipped with a faithful trace `τ`, without redundant
hypotheses. Defined as an `@[instance_reducible]` definition rather than a global instance to avoid
topology diamonds with the C*-norm subspace topology. -/
@[instance_reducible]
noncomputable def buresMetricSpace {τ : A →P[ℂ] ℂ} (hτ : IsFaithfulTrace τ) :
    MetricSpace (densitySpace τ) where
  dist x y := buresDist τ x.1 y.1
  dist_self x := buresDist_self τ x.2
  dist_comm x y := buresDist_comm hτ x.1 y.1
  dist_triangle x y z := buresDist_triangle hτ x.2 y.2 z.2
  eq_of_dist_eq_zero {x y} h := Subtype.ext ((buresDist_eq_zero_iff hτ x.2 y.2).mp h)

@[simp]
theorem buresMetricSpace_dist {τ : A →P[ℂ] ℂ} (hτ : IsFaithfulTrace τ) (x y : densitySpace τ) :
    @Dist.dist (densitySpace τ) (buresMetricSpace hτ).toDist x y = buresDist τ x.1 y.1 :=
  rfl

end BuresMetric

/-! ### Fuchs–van de Graaf Inequalities and Topological Comparisons -/

section FuchsVanDeGraaf

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Fuchs–van de Graaf inequalities on `densitySpace τ` for any C*-algebra (unital or non-unital)
equipped with a faithful trace:
`1 - (1 / 2) * ‖x - y‖_{τ,1} ≤ F_τ(x, y) ≤ √(1 - (1 / 4) * ‖x - y‖_{τ,1}^2)`. -/
theorem fuchs_van_de_graaf {τ : A →P[ℂ] ℂ} (hτ : IsFaithfulTrace τ)
    {x y : A} (hx : x ∈ densitySpace τ) (hy : y ∈ densitySpace τ) :
    1 - (1 / 2 : ℝ) * l1Norm τ (x - y) ≤ fidelity τ x y ∧
      fidelity τ x y ≤ Real.sqrt (1 - (1 / 4 : ℝ) * (l1Norm τ (x - y)) ^ 2) := by
  obtain ⟨ψ, hinr, htr, -⟩ := exists_unitization_extension τ
  rw [← l1Norm_inr_of_extends hinr (x - y), ← fidelity_inr_of_extends hinr x y, Unitization.inr_sub]
  exact fuchs_van_de_graaf_unital ψ (htr hτ.1)
    (Unitization.inr_nonneg_iff.mpr hx.1) (Unitization.inr_nonneg_iff.mpr hy.1)
    ((hinr x).trans hx.2) ((hinr y).trans hy.2)

/-- Equivalent Bures-distance form of the Fuchs–van de Graaf inequalities on `densitySpace τ` for
any C*-algebra (unital or non-unital) equipped with a faithful trace:
`2 * d_B^τ(x, y)^2 ≤ ‖x - y‖_{τ,1} ≤ 2 * √(1 - F_τ(x, y)^2)`. -/
theorem fuchs_van_de_graaf_bures {τ : A →P[ℂ] ℂ} (hτ : IsFaithfulTrace τ)
    {x y : A} (hx : x ∈ densitySpace τ) (hy : y ∈ densitySpace τ) :
    2 * buresDist τ x y ^ 2 ≤ l1Norm τ (x - y) ∧
      l1Norm τ (x - y) ≤ 2 * Real.sqrt (1 - fidelity τ x y ^ 2) := by
  obtain ⟨hlow, hhigh⟩ := fuchs_van_de_graaf hτ hx hy
  have hF_le : fidelity τ x y ≤ 1 := fidelity_le_one hτ hx hy
  have hF_nn : 0 ≤ fidelity τ x y := fidelity_nonneg τ x y
  constructor
  · rw [buresDist_def, Real.sq_sqrt (sub_nonneg.mpr hF_le)]
    linarith
  · have hrad_nn : 0 ≤ 1 - (1 / 4 : ℝ) * (l1Norm τ (x - y)) ^ 2 := by
      by_contra hneg
      push Not at hneg
      rw [Real.sqrt_eq_zero_of_nonpos hneg.le] at hhigh
      have hF0 : fidelity τ x y = 0 := le_antisymm hhigh hF_nn
      rw [hF0] at hlow
      have hl1_ge : 2 ≤ l1Norm τ (x - y) := by linarith
      have hl1_le : l1Norm τ (x - y) ≤ l1Norm τ x + l1Norm τ y := by
        have hsub : x - y = x + (-y) := sub_eq_add_neg x y
        rw [hsub]
        exact (l1Norm_add_le hτ x (-y)).trans_eq (by rw [l1Norm_neg])
      have hl1_x : l1Norm τ x = 1 := by rw [l1Norm_of_nonneg τ hx.1, hx.2, Complex.one_re]
      have hl1_y : l1Norm τ y = 1 := by rw [l1Norm_of_nonneg τ hy.1, hy.2, Complex.one_re]
      rw [hl1_x, hl1_y] at hl1_le
      have hl1_eq : l1Norm τ (x - y) = 2 := by linarith
      rw [hl1_eq] at hneg
      norm_num at hneg
    have hF_sq : fidelity τ x y ^ 2 ≤ 1 - (1 / 4 : ℝ) * (l1Norm τ (x - y)) ^ 2 := by
      have hsq := sq_le_sq'
        (by linarith [Real.sqrt_nonneg (1 - (1 / 4 : ℝ) * (l1Norm τ (x - y)) ^ 2)]) hhigh
      rwa [Real.sq_sqrt hrad_nn] at hsq
    have hF2_nn : 0 ≤ 1 - fidelity τ x y ^ 2 := by nlinarith [l1Norm_nonneg τ (x - y)]
    have hsq_goal : (l1Norm τ (x - y)) ^ 2 ≤ (2 * Real.sqrt (1 - fidelity τ x y ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hF2_nn]
      linarith
    exact (sq_le_sq₀ (l1Norm_nonneg τ (x - y)) (by positivity)).mp hsq_goal

/-- On `densitySpace τ`, the uniform structures induced by the Bures metric `buresMetricSpace hτ`
and by the $L^1$-metric `l1DensityMetricSpace hτ` are equal. -/
theorem buresUniformSpace_eq_l1UniformSpace {τ : A →P[ℂ] ℂ} (hτ : IsFaithfulTrace τ) :
    (buresMetricSpace hτ).toUniformSpace = (l1DensityMetricSpace hτ).toUniformSpace := by
  refine le_antisymm ?_ ?_
  · rw [le_iff_uniformContinuous_id,
      @Metric.uniformContinuous_iff (densitySpace τ) (densitySpace τ)
        (buresMetricSpace hτ).toPseudoMetricSpace (l1DensityMetricSpace hτ).toPseudoMetricSpace id]
    intro ε hε
    refine ⟨ε / (2 * Real.sqrt 2), by positivity, fun {x y} hxy ↦ ?_⟩
    rw [id_eq, id_eq, l1DensityMetricSpace_dist hτ]
    rw [buresMetricSpace_dist hτ] at hxy
    obtain ⟨_, hupper⟩ := fuchs_van_de_graaf_bures hτ x.2 y.2
    have hF_le : fidelity τ x.1 y.1 ≤ 1 := fidelity_le_one hτ x.2 y.2
    have hF_nn : 0 ≤ fidelity τ x.1 y.1 := fidelity_nonneg τ x.1 y.1
    have h1_sub : 1 - fidelity τ x.1 y.1 ^ 2 ≤ 2 * buresDist τ x.1 y.1 ^ 2 := by
      rw [buresDist_def, Real.sq_sqrt (sub_nonneg.mpr hF_le)]
      nlinarith
    have hl1_le : l1Norm τ (x.1 - y.1) ≤ 2 * Real.sqrt 2 * buresDist τ x.1 y.1 := by
      calc l1Norm τ (x.1 - y.1)
        _ ≤ 2 * Real.sqrt (1 - fidelity τ x.1 y.1 ^ 2) := hupper
        _ ≤ 2 * Real.sqrt (2 * buresDist τ x.1 y.1 ^ 2) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h1_sub) zero_le_two
        _ = 2 * (Real.sqrt 2 * buresDist τ x.1 y.1) := by
            rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq (buresDist_nonneg τ x.1 y.1)]
        _ = 2 * Real.sqrt 2 * buresDist τ x.1 y.1 := (mul_assoc _ _ _).symm
    have hpos : 0 < 2 * Real.sqrt 2 := by positivity
    calc l1Norm τ (x.1 - y.1)
      _ ≤ 2 * Real.sqrt 2 * buresDist τ x.1 y.1 := hl1_le
      _ < 2 * Real.sqrt 2 * (ε / (2 * Real.sqrt 2)) := mul_lt_mul_of_pos_left hxy hpos
      _ = ε := mul_div_cancel₀ ε hpos.ne'
  · rw [le_iff_uniformContinuous_id,
      @Metric.uniformContinuous_iff (densitySpace τ) (densitySpace τ)
        (l1DensityMetricSpace hτ).toPseudoMetricSpace (buresMetricSpace hτ).toPseudoMetricSpace id]
    intro ε hε
    refine ⟨2 * ε ^ 2, by positivity, fun {x y} hxy ↦ ?_⟩
    rw [id_eq, id_eq, buresMetricSpace_dist hτ]
    rw [l1DensityMetricSpace_dist hτ] at hxy
    obtain ⟨hlower, _⟩ := fuchs_van_de_graaf_bures hτ x.2 y.2
    have hsq : buresDist τ x.1 y.1 ^ 2 < ε ^ 2 := by linarith
    exact (sq_lt_sq₀ (buresDist_nonneg τ x.1 y.1) hε.le).mp hsq

/-- On `densitySpace τ`, the topologies induced by the Bures metric `buresMetricSpace hτ` and by
the $L^1$-metric `l1DensityMetricSpace hτ` are equal. -/
theorem buresTopology_eq_l1Topology {τ : A →P[ℂ] ℂ} (hτ : IsFaithfulTrace τ) :
    (buresMetricSpace hτ).toUniformSpace.toTopologicalSpace =
      (l1DensityMetricSpace hτ).toUniformSpace.toTopologicalSpace :=
  congrArg (fun u : UniformSpace (densitySpace τ) ↦ u.toTopologicalSpace)
    (buresUniformSpace_eq_l1UniformSpace hτ)

/-- The identity map on `densitySpace τ` is continuous from the C*-norm subspace topology to the
topology induced by `buresMetricSpace hτ`. -/
theorem continuous_cstarNorm_to_bures {τ : A →P[ℂ] ℂ} (hτ : IsFaithfulTrace τ) :
    @Continuous (densitySpace τ) (densitySpace τ) inferInstance
      (buresMetricSpace hτ).toUniformSpace.toTopologicalSpace id := by
  rw [buresTopology_eq_l1Topology hτ,
    @Metric.continuous_iff (densitySpace τ) (densitySpace τ) inferInstance
      (l1DensityMetricSpace hτ).toPseudoMetricSpace id]
  intro x ε hε
  let C : ℝ := ‖(τ : A →L[ℂ] ℂ)‖ + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨ε / C, div_pos hε hC_pos, fun y hy ↦ ?_⟩
  have hdist_lt : ‖y.1 - x.1‖ < ε / C := by
    simpa [Subtype.dist_eq, dist_eq_norm] using hy
  rw [id_eq, id_eq, l1DensityMetricSpace_dist hτ]
  calc l1Norm τ (y.1 - x.1)
    _ ≤ ‖(τ : A →L[ℂ] ℂ)‖ * ‖y.1 - x.1‖ := l1Norm_le_opNorm_mul_norm τ (y.1 - x.1)
    _ ≤ C * ‖y.1 - x.1‖ := by gcongr; linarith
    _ < C * (ε / C) := mul_lt_mul_of_pos_left hdist_lt hC_pos
    _ = ε := mul_div_cancel₀ ε hC_pos.ne'

/-- On `densitySpace τ`, the C*-norm subspace topology is finer than (`≤` in Lean's
`TopologicalSpace` lattice) the topology induced by `buresMetricSpace hτ`. -/
theorem cstarNormTopology_le_buresTopology {τ : A →P[ℂ] ℂ} (hτ : IsFaithfulTrace τ) :
    (inferInstance : TopologicalSpace (densitySpace τ)) ≤
      (buresMetricSpace hτ).toUniformSpace.toTopologicalSpace :=
  continuous_id_iff_le.mp (continuous_cstarNorm_to_bures hτ)

end FuchsVanDeGraaf

/-! ### The Heine–Borel Theorem for Bures Density Spaces -/

section HeineBorel

/-- In any complex normed vector space `E`, if the closed unit ball is covered by linear
combinations `(a₁ - a₂) + I • (b₁ - b₂)` of elements from `K = [0, 1] • D` for a compact set `D`,
then `E` is finite-dimensional. -/
private lemma finiteDimensional_of_isCompact_cone {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {D K : Set E} (hD : IsCompact D)
    (hK : K = (fun p : ℝ × E ↦ p.1 • p.2) '' (Set.Icc (0 : ℝ) 1 ×ˢ D))
    (hdecomp : ∀ x : E, ‖x‖ ≤ 1 →
      ∃ a₁ ∈ K, ∃ a₂ ∈ K, ∃ b₁ ∈ K, ∃ b₂ ∈ K, x = (a₁ - a₂) + Complex.I • (b₁ - b₂)) :
    FiniteDimensional ℂ E := by
  have hK_comp : IsCompact K := by
    rw [hK]
    exact (isCompact_Icc.prod hD).image (by fun_prop)
  let ψ : (E × E) × (E × E) → E := fun q ↦ (q.1.1 - q.1.2) + Complex.I • (q.2.1 - q.2.2)
  have hψ_cont : Continuous ψ := by fun_prop
  have hL_comp : IsCompact (ψ '' ((K ×ˢ K) ×ˢ (K ×ˢ K))) :=
    ((hK_comp.prod hK_comp).prod (hK_comp.prod hK_comp)).image hψ_cont
  have hsub : Metric.closedBall (0 : E) 1 ⊆ ψ '' ((K ×ˢ K) ×ˢ (K ×ˢ K)) := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    obtain ⟨a₁, ha₁, a₂, ha₂, b₁, hb₁, b₂, hb₂, hx_eq⟩ := hdecomp x hx
    exact ⟨((a₁, a₂), (b₁, b₂)), ⟨⟨ha₁, ha₂⟩, ⟨hb₁, hb₂⟩⟩, hx_eq.symm⟩
  exact FiniteDimensional.of_isCompact_closedBall ℂ zero_lt_one
    (hL_comp.of_isClosed_subset Metric.isClosed_closedBall hsub)

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Every element in the trace $L^1$ closed unit ball of a C*-algebra equipped with a faithful
trace decomposes as `(a₁ - a₂) + I • (b₁ - b₂)` where `a₁, a₂, b₁, b₂` are nonnegative elements of
trace $L^1$-norm at most `1`. -/
private lemma exists_four_nonneg_parts_of_l1Norm_le_one {τ : A →P[ℂ] ℂ} (hτ : IsFaithfulTrace τ)
    {x : A} (hx : l1Norm τ x ≤ 1) :
    let K : Set A := {y : A | 0 ≤ y ∧ l1Norm τ y ≤ 1}
    ∃ a₁ ∈ K, ∃ a₂ ∈ K, ∃ b₁ ∈ K, ∃ b₂ ∈ K, x = (a₁ - a₂) + Complex.I • (b₁ - b₂) := by
  intro K
  have hpos_neg : ∀ {u : A}, IsSelfAdjoint u → l1Norm τ u ≤ 1 → u⁺ ∈ K ∧ u⁻ ∈ K := by
    intro u hu hlu
    have hsum : l1Norm τ u⁺ + l1Norm τ u⁻ = l1Norm τ u := by
      rw [l1Norm_of_nonneg τ (CFC.posPart_nonneg u), l1Norm_of_nonneg τ (CFC.negPart_nonneg u),
        ← Complex.add_re, ← map_add, CFC.posPart_add_negPart u hu, l1Norm_def]
    exact ⟨⟨CFC.posPart_nonneg u, by linarith [l1Norm_nonneg τ u⁻]⟩,
      ⟨CFC.negPart_nonneg u, by linarith [l1Norm_nonneg τ u⁺]⟩⟩
  let u : A := (2⁻¹ : ℂ) • (x + star x)
  let v : A := (-(2⁻¹ : ℂ) * Complex.I) • (x - star x)
  have hu_sa : IsSelfAdjoint u := by
    rw [isSelfAdjoint_iff]
    simp [u, star_smul, star_add, add_comm]
  have hv_sa : IsSelfAdjoint v := by
    rw [isSelfAdjoint_iff]
    simp only [v, star_smul, star_mul, star_neg, star_inv₀, Complex.star_def, map_ofNat,
      Complex.conj_I, neg_mul, neg_neg, star_sub, star_star]
    rw [mul_comm Complex.I (2⁻¹ : ℂ), ← neg_sub x (star x), smul_neg, neg_smul]
  have hu_le : l1Norm τ u ≤ 1 := by
    calc l1Norm τ u = ‖(2⁻¹ : ℂ)‖ * l1Norm τ (x + star x) := l1Norm_smul τ _ _
      _ = 2⁻¹ * l1Norm τ (x + star x) := by norm_num
      _ ≤ 2⁻¹ * (l1Norm τ x + l1Norm τ (star x)) :=
          mul_le_mul_of_nonneg_left (l1Norm_add_le hτ x (star x)) (by positivity)
      _ = l1Norm τ x := by rw [l1Norm_star hτ x]; ring
      _ ≤ 1 := hx
  have hv_le : l1Norm τ v ≤ 1 := by
    have hsub : x - star x = x + (-star x) := sub_eq_add_neg x (star x)
    calc l1Norm τ v = ‖-(2⁻¹ : ℂ) * Complex.I‖ * l1Norm τ (x - star x) := l1Norm_smul τ _ _
      _ = 2⁻¹ * l1Norm τ (x + (-star x)) := by
          rw [norm_mul, norm_neg, Complex.norm_I, mul_one, hsub]; norm_num
      _ ≤ 2⁻¹ * (l1Norm τ x + l1Norm τ (-star x)) :=
          mul_le_mul_of_nonneg_left (l1Norm_add_le hτ x (-star x)) (by positivity)
      _ = l1Norm τ x := by rw [l1Norm_neg, l1Norm_star hτ x]; ring
      _ ≤ 1 := hx
  have hxeq : x = u + Complex.I • v := by
    simp only [u, v, smul_smul]
    have hc : Complex.I * (-(2⁻¹ : ℂ) * Complex.I) = (2⁻¹ : ℂ) := by
      calc Complex.I * (-(2⁻¹ : ℂ) * Complex.I)
        _ = -(Complex.I * Complex.I) * (2⁻¹ : ℂ) := by ring
        _ = 2⁻¹ := by rw [Complex.I_mul_I]; ring
    rw [hc, smul_add, smul_sub]
    module
  obtain ⟨hu_pos, hu_neg⟩ := hpos_neg hu_sa hu_le
  obtain ⟨hv_pos, hv_neg⟩ := hpos_neg hv_sa hv_le
  refine ⟨u⁺, hu_pos, u⁻, hu_neg, v⁺, hv_pos, v⁻, hv_neg, ?_⟩
  rw [CFC.posPart_sub_negPart u hu_sa, CFC.posPart_sub_negPart v hv_sa, ← hxeq]

/-- Heine–Borel theorem for Bures density spaces: for any C*-algebra `A` (unital or non-unital)
equipped with a faithful trace `τ`, the density space `densitySpace τ` equipped with the Bures
metric is compact if and only if `A` is finite-dimensional. -/
theorem compactSpace_bures_iff_finiteDimensional {τ : A →P[ℂ] ℂ} (hτ : IsFaithfulTrace τ) :
    @CompactSpace (densitySpace τ) (buresMetricSpace hτ).toUniformSpace.toTopologicalSpace ↔
      FiniteDimensional ℂ A := by
  constructor
  · intro hcomp
    have hcomp_l1 : @CompactSpace (densitySpace τ)
        (l1DensityMetricSpace hτ).toUniformSpace.toTopologicalSpace := by
      rwa [buresTopology_eq_l1Topology hτ] at hcomp
    by_cases hne : (densitySpace τ).Nonempty
    · obtain ⟨x₀, hx₀⟩ := hne
      have hD_comp :
          @IsCompact A (l1NormedAddCommGroup hτ).toUniformSpace.toTopologicalSpace
            (densitySpace τ) :=
        (@isCompact_iff_compactSpace A
          (l1NormedAddCommGroup hτ).toUniformSpace.toTopologicalSpace (densitySpace τ)).mpr
          hcomp_l1
      let K : Set A := {y : A | 0 ≤ y ∧ l1Norm τ y ≤ 1}
      have hK_eq : K = (fun p : ℝ × A ↦ p.1 • p.2) '' (Set.Icc (0 : ℝ) 1 ×ˢ densitySpace τ) := by
        ext y
        constructor
        · rintro ⟨hy0, hyl1⟩
          by_cases hy : y = 0
          · refine ⟨(0, x₀), ⟨⟨le_rfl, zero_le_one⟩, hx₀⟩, ?_⟩
            simp [hy]
          · have hr_ne : l1Norm τ y ≠ 0 := mt (l1Norm_eq_zero_iff hτ y).mp hy
            have hr_pos : 0 < l1Norm τ y :=
              lt_of_le_of_ne (l1Norm_nonneg τ y) hr_ne.symm
            have hτy_nn : 0 ≤ τ y := τ.map_nonneg hy0
            have hτy_eq : τ y = (l1Norm τ y : ℂ) := by
              rw [l1Norm_of_nonneg τ hy0]
              exact Complex.ext rfl (Complex.le_def.mp hτy_nn).2.symm
            let z : A := (l1Norm τ y)⁻¹ • y
            have hz_mem : z ∈ densitySpace τ := by
              rw [mem_densitySpace_iff]
              refine ⟨smul_nonneg (inv_nonneg.mpr hr_pos.le) hy0, ?_⟩
              change τ ((l1Norm τ y)⁻¹ • y) = 1
              rw [← Complex.coe_smul, map_smul, smul_eq_mul, hτy_eq, ← Complex.ofReal_mul,
                inv_mul_cancel₀ hr_ne, Complex.ofReal_one]
            refine ⟨(l1Norm τ y, z), ⟨⟨hr_pos.le, hyl1⟩, hz_mem⟩, ?_⟩
            change l1Norm τ y • ((l1Norm τ y)⁻¹ • y) = y
            rw [smul_smul, mul_inv_cancel₀ hr_ne, one_smul]
        · rintro ⟨⟨r, z⟩, ⟨⟨hr0, hr1⟩, hz⟩, rfl⟩
          rw [mem_densitySpace_iff] at hz
          refine ⟨smul_nonneg hr0 hz.1, ?_⟩
          change l1Norm τ (r • z) ≤ 1
          rw [← Complex.coe_smul, l1Norm_smul, Complex.norm_real, Real.norm_of_nonneg hr0,
            l1Norm_of_nonneg τ hz.1, hz.2, Complex.one_re, mul_one]
          exact hr1
      exact @finiteDimensional_of_isCompact_cone A (l1NormedAddCommGroup hτ) (l1NormedSpace hτ)
        (densitySpace τ) K hD_comp hK_eq fun x hx ↦
          exists_four_nonneg_parts_of_l1Norm_le_one hτ hx
    · have ha0 : ∀ a : A, a = 0 := by
        intro a
        by_contra ha
        have hsa_ne : star a * a ≠ 0 := mt star_mul_self_eq_zero.mp ha
        have hsa_nn : 0 ≤ star a * a := star_mul_self_nonneg a
        let r : ℝ := (τ (star a * a)).re
        have hre_pos : 0 < r :=
          hτ.2.map_re_pos_of_nonneg_of_ne_zero hsa_nn hsa_ne
        have hτ_nn : 0 ≤ τ (star a * a) := τ.map_nonneg hsa_nn
        have hτ_eq : τ (star a * a) = (r : ℂ) :=
          Complex.ext rfl (Complex.le_def.mp hτ_nn).2.symm
        let d : A := r⁻¹ • (star a * a)
        have hd_mem : d ∈ densitySpace τ := by
          rw [mem_densitySpace_iff]
          refine ⟨smul_nonneg (inv_nonneg.mpr hre_pos.le) hsa_nn, ?_⟩
          calc τ (r⁻¹ • (star a * a))
            _ = ((r⁻¹ : ℝ) : ℂ) * τ (star a * a) := by
                rw [← Complex.coe_smul, map_smul, smul_eq_mul]
            _ = ((r⁻¹ : ℝ) : ℂ) * (r : ℂ) := congrArg (((r⁻¹ : ℝ) : ℂ) * ·) hτ_eq
            _ = 1 := by rw [← Complex.ofReal_mul, inv_mul_cancel₀ hre_pos.ne', Complex.ofReal_one]
        exact hne ⟨d, hd_mem⟩
      exact Module.Finite.of_surjective (0 : (Fin 0 → ℂ) →ₗ[ℂ] A) fun a ↦ ⟨0, (ha0 a).symm⟩
  · intro hfin
    obtain ⟨e, he⟩ := @exists_unit_of_finiteDimensional A _ _ _ hfin
    let instRing : Ring A :=
      { (inferInstance : NonUnitalRing A) with
        one := e
        one_mul := fun a ↦ (he a).1
        mul_one := fun a ↦ (he a).2 }
    let instNormedRing : NormedRing A :=
      @NormedRing.mk A (inferInstance : Norm A) instRing (inferInstance : MetricSpace A)
        dist_eq_norm_neg_add norm_mul_le
    let instAlg : Algebra ℂ A :=
      @Algebra.ofModule ℂ A _ instRing.toSemiring (inferInstance : Module ℂ A)
        smul_mul_assoc mul_smul_comm
    let instNormedAlg : @NormedAlgebra ℂ A _ instNormedRing.toSeminormedRing :=
      @NormedAlgebra.mk ℂ A _ instNormedRing.toSeminormedRing instAlg norm_smul_le
    let instCStar : CStarAlgebra A :=
      @CStarAlgebra.mk A instNormedRing inferInstance inferInstance inferInstance
        instNormedAlg inferInstance
    exact @isCompact_densitySpace_of_finiteDimensional A instCStar _ _ hfin τ
      ((isTrace_iff τ).mp hτ.1) ((isFaithful_iff τ).mp hτ.2)

/-- Contrapositive form of the Heine–Borel theorem for Bures density spaces: `densitySpace τ`
equipped with the Bures metric is non-compact if and only if `A` is infinite-dimensional. -/
theorem not_compactSpace_bures_iff_infiniteDimensional {τ : A →P[ℂ] ℂ} (hτ : IsFaithfulTrace τ) :
    ¬ @CompactSpace (densitySpace τ) (buresMetricSpace hτ).toUniformSpace.toTopologicalSpace ↔
      ¬ FiniteDimensional ℂ A :=
  not_congr (compactSpace_bures_iff_finiteDimensional hτ)

/-- For any genuinely non-unital C*-algebra equipped with a faithful trace, the Bures density space
is not compact. -/
theorem not_compactSpace_bures_of_isNonUnital {τ : A →P[ℂ] ℂ} (hA : IsNonUnital A)
    (hτ : IsFaithfulTrace τ) :
    ¬ @CompactSpace (densitySpace τ) (buresMetricSpace hτ).toUniformSpace.toTopologicalSpace := by
  rw [not_compactSpace_bures_iff_infiniteDimensional hτ]
  intro hfin
  exact (isNonUnital_iff A).mp hA (@exists_unit_of_finiteDimensional A _ _ _ hfin)

end HeineBorel

end Papers.arxiv_2604_02117
