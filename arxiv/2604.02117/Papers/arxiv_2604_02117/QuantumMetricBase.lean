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

public import PaperLib.Analysis.OperatorAlgebras.NoncommutativeGeometry.LipNorm
public import Mathlib.Analysis.CStarAlgebra.ApproximateUnit
public import Mathlib.Analysis.CStarAlgebra.Unitization
public import Mathlib.Algebra.Star.NonUnitalSubalgebra

import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-!
# Quantum Metric Base: Lipschitz Pairs, Triples, and Quantum Locally Compact Metric Spaces

Foundational definitions and theorems for Lipschitz pairs, compact quantum metric spaces,
Lipschitz triples, quantum Lipschitz triples, and quantum locally compact metric spaces in the
sense of Rieffel and Latrémolière, built directly on `CStarAlgebra.ExtendedLipSeminorm` from
`PaperLib.Analysis.NoncommutativeGeometry.LipNorm`.

## Main declarations

* `IsLipschitzPair`, `IsUnitalCompactQuantumMetricSpace`: Lipschitz pair and Rieffel compact
  quantum metric space predicates on a unital $C^*$-algebra.
* `restrictInrLip`, `extendUnitizationLip`,
  `mongeKantorovichEDist_eq_sSup_selfAdjointUnitBall_nonUnital`,
  `mongeKantorovichEDist_restrictInrLip_eq`: restriction and unitization extension of extended
  Lip-seminorms, non-unital self-adjoint reduction of the Monge–Kantorovich extended distance, and
  equality with the unitization distance for extended states.
* `unitizationCharacter`, `unitizationCharacter_mem_stateSpace`: the canonical scalar character
  `(λ, a) ↦ λ` on the minimal unitization `A⁺¹` as a state.
* `ContainsApproximateUnit`, `IsLipschitzTriple`, `IsQuantumLipschitzTriple`, `IsLocalMultiplier`,
  `IsQuantumLocallyCompactMetricSpace`: approximate-unit subalgebra condition, Lipschitz triples,
  quantum Lipschitz triples, local topographic multipliers, and Latrémolière's quantum locally
  compact metric space characterization.
* `IsQuantumLipschitzTriple.totallyBounded_mul`,
  `IsQuantumLipschitzTriple.isQuantumLocallyCompactMetricSpace`: every quantum Lipschitz triple is
  a quantum locally compact metric space.
* `IsUnitalCompactQuantumMetricSpace.exists_norm_bound_of_mem_stateSpace`: Ozawa–Rieffel norm
  boundedness of the state-centered self-adjoint Lip-unit ball.
* `exists_isSelfAdjoint_lip_eq_top_of_infiniteDimensional`: domain strictness for compact quantum
  metric spaces on infinite-dimensional unital $C^*$-algebras.

## Source correspondence

Cites `main2.tex` (`arXiv:2604.02117v2`):
* `\label{d:l-pair}`: `IsLipschitzPair`, `restrictInrLip`, `extendUnitizationLip`,
  `mongeKantorovichEDist_eq_sSup_selfAdjointUnitBall_nonUnital`,
  `mongeKantorovichEDist_restrictInrLip_eq`.
* `\label{d:cqms}`: `IsUnitalCompactQuantumMetricSpace`.
* `\label{d:l-triple}`: `ContainsApproximateUnit`, `IsLipschitzTriple`.
* `\label{d:q-l-triple}`: `IsQuantumLipschitzTriple`.
* `\label{t:q-l-triple-qlcms}`: `IsQuantumLocallyCompactMetricSpace`,
  `IsQuantumLipschitzTriple.isQuantumLocallyCompactMetricSpace`.
* Supporting ingredients used in `\label{e:non-qlt-noncomm}` and `\label{t:c*-norm-stronger-qm}`:
  `IsUnitalCompactQuantumMetricSpace.exists_norm_bound_of_mem_stateSpace`,
  `exists_isSelfAdjoint_lip_eq_top_of_infiniteDimensional`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Set Filter WeakDual CStarAlgebra
open scoped CStarAlgebra ENNReal NNReal Topology ComplexOrder ComplexStarModule Pointwise

namespace Papers.arxiv_2604_02117

section NonUnitalHelpers

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private lemma map_star_of_mem_stateSpace_nonUnital {φ : WeakDual ℂ A}
    (hφ : φ ∈ TauCeti.stateSpace A) (a : A) : φ (star a) = star (φ a) :=
  StarHomClass.map_star
    (PositiveLinearMap.mk₀ (toStrongDual φ : A →ₗ[ℂ] ℂ) fun _ ↦
      TauCeti.map_nonneg_of_mem_stateSpace hφ) a

private lemma apply_realPart_of_mem_stateSpace_nonUnital {φ : WeakDual ℂ A}
    (hφ : φ ∈ TauCeti.stateSpace A) (x : A) : φ (ℜ x : A) = ((φ x).re : ℂ) := by
  have h1 : (ℜ x : A) = ((2 : ℂ)⁻¹) • (x + star x) := by
    rw [realPart_apply_coe, ← Complex.coe_smul]
    push_cast
    rfl
  rw [h1, _root_.map_smul, smul_eq_mul, map_add, map_star_of_mem_stateSpace_nonUnital hφ x,
    Complex.re_eq_add_conj, Complex.star_def]
  ring

/-- Non-unital self-adjoint reduction: for states `φ, ψ ∈ TauCeti.stateSpace A` on a possibly
non-unital $C^*$-algebra `A`, the Monge–Kantorovich extended distance `L.mongeKantorovichEDist φ ψ`
equals the supremum over the self-adjoint Lip-unit ball `L.selfAdjointUnitBall`. -/
theorem mongeKantorovichEDist_eq_sSup_selfAdjointUnitBall_nonUnital
    (L : ExtendedLipSeminorm A) {φ ψ : WeakDual ℂ A}
    (hφ : φ ∈ TauCeti.stateSpace A) (hψ : ψ ∈ TauCeti.stateSpace A) :
    L.mongeKantorovichEDist φ ψ =
      sSup ((fun a : A ↦ (‖φ a - ψ a‖₊ : ℝ≥0∞)) '' L.selfAdjointUnitBall) := by
  refine le_antisymm (sSup_le ?_) (sSup_le fun _ ⟨a, ha, h⟩ ↦
    h ▸ L.nnnorm_sub_apply_le_mongeKantorovichEDist ha.2)
  rintro _ ⟨a, ha, rfl⟩
  dsimp only
  set z : ℂ := φ a - ψ a
  rcases eq_or_ne z 0 with hz0 | hzne
  · rw [hz0]
    simp
  · let u : ℂ := star z / ((‖z‖ : ℝ) : ℂ)
    have hnorm_z : ((‖z‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hzne)
    have hu_nnnorm : (‖u‖₊ : ℝ≥0∞) = 1 := by
      exact_mod_cast Subtype.ext (show ‖u‖ = 1 by simp [u, div_self (norm_ne_zero_iff.mpr hzne)])
    have huz : u * z = ((‖z‖ : ℝ) : ℂ) := by
      dsimp [u]
      rw [div_mul_eq_mul_div, Complex.conj_mul', sq, mul_div_cancel_right₀ _ hnorm_z]
    let b : A := (ℜ (u • a) : A)
    have hb_mem : b ∈ L.selfAdjointUnitBall := ⟨(ℜ (u • a)).2,
      (L.map_realPart_le (u • a)).trans
        ((L.map_smul u a).trans_le (by simpa [hu_nnnorm] using ha))⟩
    have hval : φ b - ψ b = ((‖z‖ : ℝ) : ℂ) := by
      rw [apply_realPart_of_mem_stateSpace_nonUnital hφ (u • a),
        apply_realPart_of_mem_stateSpace_nonUnital hψ (u • a)]
      have hlin : φ (u • a) - ψ (u • a) = u * z := by
        rw [_root_.map_smul, _root_.map_smul, smul_eq_mul, smul_eq_mul, ← mul_sub]
      exact_mod_cast (show (φ (u • a)).re - (ψ (u • a)).re = ‖z‖ by
        rw [← Complex.sub_re, hlin, huz, Complex.ofReal_re])
    have hnn : (‖φ b - ψ b‖₊ : ℝ≥0∞) = (‖z‖₊ : ℝ≥0∞) := by
      congr 1
      ext
      change ‖φ b - ψ b‖ = ‖z‖
      rw [hval, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z)]
    exact hnn ▸ le_sSup ⟨b, hb_mem, rfl⟩

end NonUnitalHelpers

section LipschitzPairBasic

variable {A : Type*} [CStarAlgebra A]

/-- Density of `L.lipschitzSubmodule` in `A` is equivalent to density of the self-adjoint Lipschitz
domain `{a : selfAdjoint A | L a < ⊤}` in `selfAdjoint A`. -/
theorem dense_lipschitzSubmodule_iff_dense_selfAdjoint
    (L : ExtendedLipSeminorm A) :
    Dense (L.lipschitzSubmodule : Set A) ↔
      Dense {a : selfAdjoint A | L (a : A) < ⊤} := by
  constructor
  · intro hdense
    rw [Metric.dense_iff] at hdense ⊢
    intro x r hr
    obtain ⟨a, ha_dist, ha_mem⟩ := hdense (x : A) r hr
    refine ⟨ℜ a, ?_, ?_⟩
    · have hx_sa : IsSelfAdjoint (x : A) := selfAdjoint.isSelfAdjoint
      have hreal_x : (ℜ (x : A) : A) = (x : A) := hx_sa.coe_realPart
      have hsub : (ℜ a : A) - (x : A) = (ℜ (a - (x : A)) : A) := by
        rw [map_sub, AddSubgroup.coe_sub, hreal_x]
      have hle : ‖(ℜ (a - (x : A)) : A)‖ ≤ ‖a - (x : A)‖ := by
        have h1 : (ℜ (a - (x : A)) : A) = ((2 : ℂ)⁻¹) • ((a - (x : A)) + star (a - (x : A))) := by
          rw [realPart_apply_coe, ← Complex.coe_smul]
          push_cast
          rfl
        rw [h1, norm_smul, norm_inv, Complex.norm_ofNat]
        calc (2 : ℝ)⁻¹ * ‖(a - (x : A)) + star (a - (x : A))‖
            ≤ (2 : ℝ)⁻¹ * (‖a - (x : A)‖ + ‖star (a - (x : A))‖) := by
              gcongr
              exact norm_add_le _ _
          _ = ‖a - (x : A)‖ := by rw [norm_star]; ring
      rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm, hsub]
      rw [Metric.mem_ball, dist_eq_norm] at ha_dist
      exact hle.trans_lt ha_dist
    · exact (L.map_realPart_le a).trans_lt ha_mem
  · intro hdense
    rw [Metric.dense_iff] at hdense ⊢
    intro x r hr
    obtain ⟨u, hu_dist, hu_mem⟩ := hdense (ℜ x) (r / 2) (by positivity)
    obtain ⟨v, hv_dist, hv_mem⟩ := hdense (ℑ x) (r / 2) (by positivity)
    refine ⟨(u : A) + Complex.I • (v : A), ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
      rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm, norm_sub_rev] at hu_dist hv_dist
      have hdecomp : x - ((u : A) + Complex.I • (v : A)) =
          ((ℜ x : A) - (u : A)) + Complex.I • ((ℑ x : A) - (v : A)) := by
        nth_rw 1 [← realPart_add_I_smul_imaginaryPart x]
        rw [smul_sub]
        abel
      rw [hdecomp]
      calc ‖((ℜ x : A) - (u : A)) + Complex.I • ((ℑ x : A) - (v : A))‖
          ≤ ‖(ℜ x : A) - (u : A)‖ + ‖Complex.I • ((ℑ x : A) - (v : A))‖ := norm_add_le _ _
        _ = ‖(ℜ x : A) - (u : A)‖ + ‖(ℑ x : A) - (v : A)‖ := by
            rw [norm_smul, Complex.norm_I, one_mul]
        _ < r / 2 + r / 2 := add_lt_add hu_dist hv_dist
        _ = r := by ring
    · exact L.lipschitzSubmodule.add_mem hu_mem (L.lipschitzSubmodule.smul_mem Complex.I hv_mem)

/-- A **Lipschitz pair** `(A, L)` on a unital $C^*$-algebra `A`: the Lipschitz domain of `L` is
norm-dense in `A` (equivalently, the self-adjoint Lipschitz domain is norm-dense in `sa(A)`) and
the self-adjoint kernel of `L` consists precisely of the real scalar multiples of `1 : A`. -/
structure IsLipschitzPair (L : ExtendedLipSeminorm A) : Prop where
  /-- The Lipschitz domain `L.lipschitzSubmodule` is norm-dense in `A`. -/
  dense_lipschitzSubmodule : Dense (L.lipschitzSubmodule : Set A)
  /-- A self-adjoint element has `L a = 0` iff it is a real scalar multiple of `1 : A`. -/
  map_eq_zero_iff_of_isSelfAdjoint :
    ∀ a : A, IsSelfAdjoint a → (L a = 0 ↔ ∃ r : ℝ, a = (r : ℂ) • (1 : A))

/-- Unfolding `IsLipschitzPair L` into density of the Lipschitz domain and scalar kernel on
self-adjoint elements. -/
theorem isLipschitzPair_iff {L : ExtendedLipSeminorm A} :
    IsLipschitzPair L ↔
      Dense (L.lipschitzSubmodule : Set A) ∧
        ∀ a : A, IsSelfAdjoint a → (L a = 0 ↔ ∃ r : ℝ, a = (r : ℂ) • (1 : A)) :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- In a Lipschitz pair `(A, L)`, `L` vanishes on `1 : A`. -/
theorem IsLipschitzPair.vanishesOnScalars {L : ExtendedLipSeminorm A} (hL : IsLipschitzPair L) :
    L.VanishesOnScalars :=
  (hL.map_eq_zero_iff_of_isSelfAdjoint 1 (IsSelfAdjoint.one A)).mpr ⟨1, by simp⟩

/-- In a Lipschitz pair `(A, L)`, the self-adjoint Lipschitz domain is dense in `selfAdjoint A`. -/
theorem IsLipschitzPair.dense_selfAdjoint {L : ExtendedLipSeminorm A} (hL : IsLipschitzPair L) :
    Dense {a : selfAdjoint A | L (a : A) < ⊤} :=
  (dense_lipschitzSubmodule_iff_dense_selfAdjoint L).mp hL.dense_lipschitzSubmodule

end LipschitzPairBasic

section CompactQuantumMetricSpace

variable {A : Type*} [CStarAlgebra A] [PartialOrder A]

/-- A **unital compact quantum metric space** `(A, L)` in the sense of Rieffel: `(A, L)` is a
Lipschitz pair and the Monge–Kantorovich metric metrizes the weak-$*$ topology on the state space
`TauCeti.stateSpace A`. -/
structure IsUnitalCompactQuantumMetricSpace (L : ExtendedLipSeminorm A) : Prop where
  /-- `(A, L)` is a Lipschitz pair. -/
  isLipschitzPair : IsLipschitzPair L
  /-- The Monge–Kantorovich extended distance is finite and induces the weak-$*$ topology on
  `TauCeti.stateSpace A`. -/
  isCompactQuantumMetric : L.IsCompactQuantumMetric

/-- Unfolding `IsUnitalCompactQuantumMetricSpace L`. -/
theorem isUnitalCompactQuantumMetricSpace_iff {L : ExtendedLipSeminorm A} :
    IsUnitalCompactQuantumMetricSpace L ↔ IsLipschitzPair L ∧ L.IsCompactQuantumMetric :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun h ↦ ⟨h.1, h.2⟩⟩

end CompactQuantumMetricSpace

section CompactQuantumMetricSpaceOrdered

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- For a state `μ` on a unital $C^*$-algebra `A` and an extended Lip-seminorm `L` vanishing on
scalars, the `μ`-centered self-adjoint Lip-unit ball `L.centeredSelfAdjointUnitBall μ` coincides
with `{x : A | IsSelfAdjoint x ∧ L x ≤ 1 ∧ μ x = 0}`. -/
theorem centeredSelfAdjointUnitBall_eq_setOf
    {L : ExtendedLipSeminorm A} (hL : L.VanishesOnScalars)
    {μ : WeakDual ℂ A} (hμ : μ ∈ TauCeti.stateSpace A) :
    L.centeredSelfAdjointUnitBall μ = {x : A | IsSelfAdjoint x ∧ L x ≤ 1 ∧ μ x = 0} := by
  ext x
  constructor
  · rintro ⟨a, ⟨ha_sa, ha_le⟩, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · have hμa : IsSelfAdjoint (μ a) := by
        rw [IsSelfAdjoint, ← map_star_of_mem_stateSpace_nonUnital hμ a, ha_sa.star_eq]
      exact ha_sa.sub (by rw [IsSelfAdjoint, star_smul, star_one, hμa.star_eq])
    · rw [L.map_sub_smul_one hL]
      exact ha_le
    · rw [map_sub, _root_.map_smul, smul_eq_mul, TauCeti.map_one_of_mem_stateSpace hμ, mul_one,
        sub_self]
  · rintro ⟨hx_sa, hx_le, hx0⟩
    exact ⟨x, ⟨hx_sa, hx_le⟩, by simp [hx0]⟩

/-- Ozawa–Rieffel boundedness: in a unital compact quantum metric space `(A, L)`, for any state
`μ ∈ TauCeti.stateSpace A`, the set `{x : A | IsSelfAdjoint x ∧ L x ≤ 1 ∧ μ x = 0}` is norm-bounded
by some strictly positive constant `K > 0`. -/
theorem IsUnitalCompactQuantumMetricSpace.exists_norm_bound_of_mem_stateSpace
    {L : ExtendedLipSeminorm A} (hL : IsUnitalCompactQuantumMetricSpace L)
    {μ : WeakDual ℂ A} (hμ : μ ∈ TauCeti.stateSpace A) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : A, IsSelfAdjoint x → L x ≤ 1 → μ x = 0 → ‖x‖ ≤ K := by
  have htb : TotallyBounded {x : A | IsSelfAdjoint x ∧ L x ≤ 1 ∧ μ x = 0} := by
    rw [← centeredSelfAdjointUnitBall_eq_setOf hL.isLipschitzPair.vanishesOnScalars hμ]
    exact L.totallyBounded_of_isCompactQuantumMetric hL.isCompactQuantumMetric hμ
  obtain ⟨C, hC⟩ := htb.isBounded.subset_closedBall (0 : A)
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right C 1), fun x hx_sa hx_le hx0 ↦ ?_⟩
  have hmem : x ∈ Metric.closedBall (0 : A) C := hC ⟨hx_sa, hx_le, hx0⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hmem
  exact hmem.trans (le_max_left C 1)

/-- Domain strictness for compact quantum metric spaces on infinite-dimensional unital
$C^*$-algebras (Aguilar–von Bornemann Hjelmborg–Latrémolière): if `A` is not finite-dimensional
over `ℂ` and `(A, L)` is a compact quantum metric space, then `L` cannot be finite on all of
`sa(A)`. -/
theorem exists_isSelfAdjoint_lip_eq_top_of_infiniteDimensional
    {L : ExtendedLipSeminorm A} (hinf : ¬ FiniteDimensional ℂ A)
    (hL : IsUnitalCompactQuantumMetricSpace L) :
    ∃ x : A, IsSelfAdjoint x ∧ L x = ⊤ := by
  by_contra h
  push Not at h
  have hfin_sa : ∀ x : A, IsSelfAdjoint x → L x < ⊤ := fun x hx ↦ lt_top_iff_ne_top.mpr (h x hx)
  have hnt : Nontrivial A := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    exact hinf inferInstance
  obtain ⟨μ, hμ⟩ := TauCeti.stateSpace_nonempty (A := A)
  let V : Submodule ℝ A :=
    { carrier := {x : A | IsSelfAdjoint x ∧ μ x = 0}
      zero_mem' := ⟨IsSelfAdjoint.zero A, map_zero μ⟩
      add_mem' := fun {x y} hx hy ↦ ⟨hx.1.add hy.1, by rw [map_add, hx.2, hy.2, add_zero]⟩
      smul_mem' := fun r {x} hx ↦
        ⟨by
          rw [IsSelfAdjoint, ← Complex.coe_smul, star_smul, Complex.star_def, Complex.conj_ofReal,
            hx.1.star_eq],
         by
          rw [← Complex.coe_smul, _root_.map_smul, smul_eq_mul, hx.2, mul_zero]⟩ }
  have hV_closed : IsClosed (V : Set A) := by
    have heq : (V : Set A) = {x : A | star x = x} ∩ {x : A | toStrongDual μ x = 0} := by
      ext x
      rfl
    rw [heq]
    exact (isClosed_eq continuous_star continuous_id).inter
      (isClosed_eq (toStrongDual μ).continuous continuous_const)
  have hV_complete : CompleteSpace V := hV_closed.completeSpace_coe
  have hV_baire : BaireSpace V := BaireSpace.of_completelyPseudoMetrizable
  let B : Set V := {v : V | L (v : A) ≤ 1}
  have hB_tb_A : TotallyBounded (((↑) : V → A) '' B) := by
    have hsub : (((↑) : V → A) '' B) ⊆ L.centeredSelfAdjointUnitBall μ := by
      rw [centeredSelfAdjointUnitBall_eq_setOf hL.isLipschitzPair.vanishesOnScalars hμ]
      rintro _ ⟨v, hv, rfl⟩
      exact ⟨v.2.1, hv, v.2.2⟩
    exact (L.totallyBounded_of_isCompactQuantumMetric hL.isCompactQuantumMetric hμ).subset hsub
  have hB_tb : TotallyBounded B :=
    (totallyBounded_image_iff isUniformEmbedding_subtype_val.isUniformInducing).mp hB_tb_A
  let K : Set V := closure B
  have hK_compact : IsCompact K := isCompact_iff_totallyBounded_isComplete.mpr
    ⟨totallyBounded_closure.mpr hB_tb, isClosed_closure.isComplete⟩
  let F : ℕ → Set V := fun n ↦ (n : ℝ) • K
  have hF_compact : ∀ n : ℕ, IsCompact (F n) := fun n ↦ hK_compact.smul (n : ℝ)
  have hF_closed : ∀ n : ℕ, IsClosed (F n) := fun n ↦ (hF_compact n).isClosed
  have hF_cover : ⋃ n : ℕ, F n = Set.univ := by
    ext v
    simp only [mem_iUnion, mem_univ, iff_true]
    have hv_lt : L (v : A) < ⊤ := hfin_sa v.1 v.2.1
    obtain ⟨n, hn⟩ := exists_nat_ge (L (v : A)).toReal
    rcases eq_or_ne n 0 with rfl | hn0
    · have hL0 : L (v : A) = 0 := by
        have hto : (L (v : A)).toReal = 0 := le_antisymm (by simpa using hn) ENNReal.toReal_nonneg
        exact (ENNReal.toReal_eq_zero_iff _).mp hto |>.resolve_right hv_lt.ne
      refine ⟨1, v, subset_closure (show L (v : A) ≤ 1 by simp [hL0]), ?_⟩
      simp
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      let w : V := (n : ℝ)⁻¹ • v
      have hw_mem : w ∈ B := by
        change L (((n : ℝ)⁻¹ • v : V) : A) ≤ 1
        have hcoe : (((n : ℝ)⁻¹ • v : V) : A) = (((n : ℝ)⁻¹ : ℂ) • (v : A)) := by
          change (n : ℝ)⁻¹ • (v : A) = _
          rw [← Complex.coe_smul]
          push_cast
          rfl
        rw [hcoe, L.map_smul]
        have hnorm : (‖((n : ℝ)⁻¹ : ℂ)‖₊ : ℝ≥0∞) = (ENNReal.ofReal (n : ℝ))⁻¹ := by
          rw [← ENNReal.ofReal_inv_of_pos hn_pos, ENNReal.coe_nnreal_eq, coe_nnNorm,
            norm_inv, Complex.norm_real, Real.norm_of_nonneg hn_pos.le]
        rw [hnorm, ← ENNReal.ofReal_toReal hv_lt.ne, ← ENNReal.div_eq_inv_mul]
        exact ENNReal.div_le_of_le_mul (by
          rw [one_mul]
          exact ENNReal.ofReal_le_ofReal hn)
      refine ⟨n, w, subset_closure hw_mem, ?_⟩
      simp [w, smul_smul, mul_inv_cancel₀ hn_pos.ne']
  obtain ⟨n, x₀, hx₀⟩ := nonempty_interior_of_iUnion_of_closed hF_closed hF_cover
  have hV_loc : LocallyCompactSpace V :=
    (hF_compact n).locallyCompactSpace_of_mem_nhds_of_addGroup (mem_interior_iff_mem_nhds.mp hx₀)
  have hV_fin : FiniteDimensional ℝ V := FiniteDimensional.of_locallyCompactSpace ℝ
  let f : V × V × ℝ × ℝ →ₗ[ℝ] A :=
    { toFun := fun p ↦ (p.1 : A) + p.2.2.1 • (1 : A) +
        Complex.I • ((p.2.1 : A) + p.2.2.2 • (1 : A))
      map_add' := fun p q ↦ by
        simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, add_smul, smul_add]
        abel
      map_smul' := fun r p ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, RingHom.id_apply, smul_add,
          smul_smul]
        congr 1
        have hI : ∀ a : A, Complex.I • (r • a) = r • (Complex.I • a) := fun a ↦ by
          rw [← Complex.coe_smul r a, ← Complex.coe_smul r (Complex.I • a), smul_smul, smul_smul,
            mul_comm Complex.I (r : ℂ)]
        rw [hI (p.2.1 : A), smul_assoc r p.2.2.2 (1 : A), hI (p.2.2.2 • (1 : A))] }
  have hf_surj : Function.Surjective f := by
    intro a
    let r₁ : ℝ := (μ (ℜ a : A)).re
    let r₂ : ℝ := (μ (ℑ a : A)).re
    have hr₁_eq : (r₁ : ℂ) = μ (ℜ a : A) := by
      have h := apply_realPart_of_mem_stateSpace_nonUnital hμ (ℜ a : A)
      rw [(ℜ a).2.coe_realPart] at h
      exact h.symm
    have hr₂_eq : (r₂ : ℂ) = μ (ℑ a : A) := by
      have h := apply_realPart_of_mem_stateSpace_nonUnital hμ (ℑ a : A)
      rw [(ℑ a).2.coe_realPart] at h
      exact h.symm
    let v₁ : V := ⟨(ℜ a : A) - r₁ • (1 : A),
      ⟨(ℜ a).2.sub (by
          rw [IsSelfAdjoint, ← Complex.coe_smul, star_smul, Complex.star_def, Complex.conj_ofReal,
            star_one]),
        by
          rw [map_sub, ← Complex.coe_smul, _root_.map_smul, smul_eq_mul,
            TauCeti.map_one_of_mem_stateSpace hμ, mul_one, hr₁_eq, sub_self]⟩⟩
    let v₂ : V := ⟨(ℑ a : A) - r₂ • (1 : A),
      ⟨(ℑ a).2.sub (by
          rw [IsSelfAdjoint, ← Complex.coe_smul, star_smul, Complex.star_def, Complex.conj_ofReal,
            star_one]),
        by
          rw [map_sub, ← Complex.coe_smul, _root_.map_smul, smul_eq_mul,
            TauCeti.map_one_of_mem_stateSpace hμ, mul_one, hr₂_eq, sub_self]⟩⟩
    refine ⟨(v₁, v₂, r₁, r₂), ?_⟩
    simp only [f, LinearMap.coe_mk, AddHom.coe_mk, v₁, v₂, sub_add_cancel]
    exact realPart_add_I_smul_imaginaryPart a
  have hA_fin_real : FiniteDimensional ℝ A := Module.Finite.of_surjective f hf_surj
  have hA_fin_complex : FiniteDimensional ℂ A := Module.Finite.of_restrictScalars_finite ℝ ℂ A
  exact hinf hA_fin_complex

end CompactQuantumMetricSpaceOrdered

section UnitizationBridgeBasic

variable {A : Type*} [NonUnitalCStarAlgebra A]

/-- Restrict an extended Lip-seminorm `L` on the minimal unitization `A⁺¹` to `A` along the
canonical embedding `Unitization.inr : A → A⁺¹`. -/
def restrictInrLip (L : ExtendedLipSeminorm A⁺¹) : ExtendedLipSeminorm A where
  toFun a := L (a : A⁺¹)
  map_zero' := by simp
  map_add_le' a b := by simpa [Unitization.inr_add] using L.map_add_le (a : A⁺¹) (b : A⁺¹)
  map_smul_eq_mul' c a := by simp [Unitization.inr_smul]
  map_star' a := by simp [Unitization.inr_star]

/-- Evaluation formula for `restrictInrLip L`. -/
@[simp, grind =]
theorem restrictInrLip_apply (L : ExtendedLipSeminorm A⁺¹) (a : A) :
    restrictInrLip L a = L (a : A⁺¹) := rfl

/-- Extend an extended Lip-seminorm `L` on `A` to the minimal unitization `A⁺¹` by
`L((λ, a)) = L(a)`. -/
def extendUnitizationLip (L : ExtendedLipSeminorm A) :
    ExtendedLipSeminorm A⁺¹ where
  toFun x := L x.snd
  map_zero' := by simp
  map_add_le' x y := by simpa [Unitization.snd_add] using L.map_add_le x.snd y.snd
  map_smul_eq_mul' c x := by simp
  map_star' x := by simp [Unitization.snd_star]

/-- Evaluation formula for `extendUnitizationLip L`. -/
@[simp, grind =]
theorem extendUnitizationLip_apply (L : ExtendedLipSeminorm A) (x : A⁺¹) :
    extendUnitizationLip L x = L x.snd := rfl

/-- Extending `L` to `A⁺¹` and restricting back to `A` recovers `L`. -/
@[simp, grind =]
theorem restrictInrLip_extendUnitizationLip (L : ExtendedLipSeminorm A) :
    restrictInrLip (extendUnitizationLip L) = L := by
  ext a
  simp

/-- `extendUnitizationLip L` vanishes on `1 : A⁺¹`. -/
theorem vanishesOnScalars_extendUnitizationLip (L : ExtendedLipSeminorm A) :
    (extendUnitizationLip L).VanishesOnScalars := by
  simp [ExtendedLipSeminorm.vanishesOnScalars_iff]

/-- If `L : ExtendedLipSeminorm A⁺¹` vanishes on scalars, then extending `restrictInrLip L` back to
`A⁺¹` recovers `L`. -/
theorem extendUnitizationLip_restrictInrLip
    {L : ExtendedLipSeminorm A⁺¹} (hL : L.VanishesOnScalars) :
    extendUnitizationLip (restrictInrLip L) = L := by
  ext x
  rw [extendUnitizationLip_apply, restrictInrLip_apply]
  have hx : x = (x.snd : A⁺¹) + x.fst • (1 : A⁺¹) := by
    rw [← Algebra.algebraMap_eq_smul_one, Unitization.algebraMap_eq_inl, add_comm]
    exact (Unitization.inl_fst_add_inr_snd_eq x).symm
  conv_rhs => rw [hx, L.map_add_smul_one hL]

/-- If `L : ExtendedLipSeminorm A⁺¹` vanishes on scalars and `φExt, ψExt` are unitization extensions
of `φ, ψ : WeakDual ℂ A` (meaning `φExt x = φ x.snd + x.fst` and `ψExt x = ψ x.snd + x.fst`), then
the Monge–Kantorovich distance of `restrictInrLip L` between `φ` and `ψ` agrees with the
Monge–Kantorovich distance of `L` between `φExt` and `ψExt`. -/
theorem mongeKantorovichEDist_restrictInrLip_eq
    {L : ExtendedLipSeminorm A⁺¹} (hL : L.VanishesOnScalars)
    {φ ψ : WeakDual ℂ A} {φExt ψExt : WeakDual ℂ A⁺¹}
    (hφ : ∀ x : A⁺¹, φExt x = φ x.snd + x.fst) (hψ : ∀ x : A⁺¹, ψExt x = ψ x.snd + x.fst) :
    (restrictInrLip L).mongeKantorovichEDist φ ψ = L.mongeKantorovichEDist φExt ψExt := by
  have hLx : ∀ x : A⁺¹, L x = restrictInrLip L x.snd := fun x ↦ by
    rw [← extendUnitizationLip_restrictInrLip hL]
    rfl
  have hdiff : ∀ x : A⁺¹, φExt x - ψExt x = φ x.snd - ψ x.snd := fun x ↦ by
    rw [hφ x, hψ x]
    ring
  refine le_antisymm (sSup_le ?_) (sSup_le ?_)
  · rintro _ ⟨a, ha, rfl⟩
    dsimp only
    have ha' : (a : A⁺¹) ∈ L.closedUnitBall := ha
    have hsub : φExt (a : A⁺¹) - ψExt (a : A⁺¹) = φ a - ψ a := by
      simpa using hdiff (a : A⁺¹)
    rw [← hsub]
    exact L.nnnorm_sub_apply_le_mongeKantorovichEDist ha'
  · rintro _ ⟨x, hx, rfl⟩
    dsimp only
    have hx' : x.snd ∈ (restrictInrLip L).closedUnitBall := by
      simpa [ExtendedLipSeminorm.mem_closedUnitBall_iff, hLx x] using hx
    rw [hdiff x]
    exact (restrictInrLip L).nnnorm_sub_apply_le_mongeKantorovichEDist hx'

variable (A)

/-- The canonical scalar character `(λ, a) ↦ λ` on the minimal unitization `A⁺¹` as an element of
`WeakDual ℂ A⁺¹`. -/
def unitizationCharacter : WeakDual ℂ A⁺¹ :=
  StrongDual.toWeakDual
    { toLinearMap := (Unitization.fstHom ℂ A).toLinearMap
      cont := Unitization.continuous_fst }

/-- Evaluation formula for `unitizationCharacter A`. -/
@[simp, grind =]
theorem unitizationCharacter_apply (x : A⁺¹) : unitizationCharacter A x = x.fst := rfl

/-- The canonical scalar character on `A⁺¹` is a state in `TauCeti.stateSpace A⁺¹`. -/
theorem unitizationCharacter_mem_stateSpace :
    unitizationCharacter A ∈ TauCeti.stateSpace A⁺¹ := by
  let χ : A⁺¹ →⋆ₐ[ℂ] ℂ := Unitization.starLift (0 : A →⋆ₙₐ[ℂ] ℂ)
  have hχ_apply : ∀ x : A⁺¹, χ x = x.fst := fun x ↦ by
    change (0 : A →ₙₐ[ℂ] ℂ).toAlgHom x = x.fst
    rw [NonUnitalAlgHom.toAlgHom_apply]
    simp
  refine TauCeti.mem_stateSpace_iff_map_one.mpr ⟨fun x hx ↦ ?_, by simp⟩
  rw [unitizationCharacter_apply, ← hχ_apply x]
  exact map_nonneg χ hx

variable {A}

/-- An element `a : A` is **local** in a topographic $*$-subalgebra `M` (in the sense of
Latrémolière, corresponding to compactly supported functions in $C_0(\Omega)$) if `a ∈ M` and there
exists a self-adjoint local unit `u ∈ M` such that `a * u = a` and `u * a = a`. -/
def IsLocalMultiplier (M : NonUnitalStarSubalgebra ℂ A) (a : A) : Prop :=
  a ∈ M ∧ ∃ u ∈ M, IsSelfAdjoint u ∧ a * u = a ∧ u * a = a

/-- Unfolding `IsLocalMultiplier M a`. -/
@[simp, grind =]
theorem isLocalMultiplier_iff {M : NonUnitalStarSubalgebra ℂ A} {a : A} :
    IsLocalMultiplier M a ↔ a ∈ M ∧ ∃ u ∈ M, IsSelfAdjoint u ∧ a * u = a ∧ u * a = a :=
  Iff.rfl

end UnitizationBridgeBasic

section QuantumLipschitzTripleDefs

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]

/-- A non-unital $*$-subalgebra `M` of `A` **contains an approximate unit** for `A` if there exists
an increasing approximate unit filter `l : Filter A` eventually contained in `M`. -/
def ContainsApproximateUnit (M : NonUnitalStarSubalgebra ℂ A) : Prop :=
  ∃ l : Filter A, l.IsIncreasingApproximateUnit ∧ ∀ᶠ e in l, e ∈ M

/-- Unfolding `ContainsApproximateUnit M`. -/
theorem containsApproximateUnit_iff {M : NonUnitalStarSubalgebra ℂ A} :
    ContainsApproximateUnit M ↔
      ∃ l : Filter A, l.IsIncreasingApproximateUnit ∧ ∀ᶠ e in l, e ∈ M :=
  Iff.rfl

/-- A **Lipschitz triple** `(A, L, M)` in the sense of Latrémolière: `(A⁺¹, L)` is a Lipschitz pair
and `M` is a closed commutative $*$-subalgebra of `A` containing an approximate unit for `A`. -/
structure IsLipschitzTriple (L : ExtendedLipSeminorm A⁺¹)
    (M : NonUnitalStarSubalgebra ℂ A) : Prop where
  /-- `(A⁺¹, L)` is a Lipschitz pair. -/
  isLipschitzPair : IsLipschitzPair L
  /-- `M` is norm-closed in `A` (i.e. a $C^*$-subalgebra). -/
  isClosed : IsClosed (M : Set A)
  /-- `M` is commutative. -/
  isMulCommutative : IsMulCommutative M
  /-- `M` contains an approximate unit for `A`. -/
  containsApproximateUnit : ContainsApproximateUnit M

/-- Unfolding `IsLipschitzTriple L M`. -/
theorem isLipschitzTriple_iff {L : ExtendedLipSeminorm A⁺¹} {M : NonUnitalStarSubalgebra ℂ A} :
    IsLipschitzTriple L M ↔
      IsLipschitzPair L ∧ IsClosed (M : Set A) ∧ IsMulCommutative M ∧
        ContainsApproximateUnit M :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

/-- A **quantum Lipschitz triple** `(A, L, M)`: `(A, L, M)` is a Lipschitz triple whose unitization
pair `(A⁺¹, L)` is a compact quantum metric space. -/
structure IsQuantumLipschitzTriple (L : ExtendedLipSeminorm A⁺¹)
    (M : NonUnitalStarSubalgebra ℂ A) : Prop where
  /-- `(A, L, M)` is a Lipschitz triple. -/
  isLipschitzTriple : IsLipschitzTriple L M
  /-- `(A⁺¹, L)` is a compact quantum metric space. -/
  isCompactQuantumMetric : L.IsCompactQuantumMetric

/-- Unfolding `IsQuantumLipschitzTriple L M`. -/
theorem isQuantumLipschitzTriple_iff {L : ExtendedLipSeminorm A⁺¹}
    {M : NonUnitalStarSubalgebra ℂ A} :
    IsQuantumLipschitzTriple L M ↔
      IsLipschitzTriple L M ∧ L.IsCompactQuantumMetric :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- Every quantum Lipschitz triple induces a unital compact quantum metric space on `A⁺¹`. -/
theorem IsQuantumLipschitzTriple.isUnitalCompactQuantumMetricSpace
    {L : ExtendedLipSeminorm A⁺¹} {M : NonUnitalStarSubalgebra ℂ A}
    (h : IsQuantumLipschitzTriple L M) :
    IsUnitalCompactQuantumMetricSpace L :=
  ⟨h.isLipschitzTriple.isLipschitzPair, h.isCompactQuantumMetric⟩

/-- Latrémolière's characterization of a **quantum locally compact metric space** `(A, L, M)`:
`(A, L, M)` is a Lipschitz triple and there exists a state `μ ∈ TauCeti.stateSpace A⁺¹` such that
for all local elements `a, b` of `M` (`IsLocalMultiplier M`), the set
`{a * x * b | x ∈ sa(A⁺¹), L(x) ≤ 1, μ(x) = 0}` is totally bounded in `A⁺¹`. -/
structure IsQuantumLocallyCompactMetricSpace (L : ExtendedLipSeminorm A⁺¹)
    (M : NonUnitalStarSubalgebra ℂ A) : Prop where
  /-- `(A, L, M)` is a Lipschitz triple. -/
  isLipschitzTriple : IsLipschitzTriple L M
  /-- There exists a state `μ` on `A⁺¹` whose centered Lip-unit ball is totally bounded after
  two-sided multiplication by any local elements `a, b` of `M`. -/
  exists_state_totallyBounded :
    ∃ μ ∈ TauCeti.stateSpace A⁺¹, ∀ a : A, IsLocalMultiplier M a →
      ∀ b : A, IsLocalMultiplier M b →
        TotallyBounded ((fun x : A⁺¹ ↦ (a : A⁺¹) * x * (b : A⁺¹)) ''
          {x : A⁺¹ | IsSelfAdjoint x ∧ L x ≤ 1 ∧ μ x = 0})

/-- Unfolding `IsQuantumLocallyCompactMetricSpace L M`. -/
theorem isQuantumLocallyCompactMetricSpace_iff {L : ExtendedLipSeminorm A⁺¹}
    {M : NonUnitalStarSubalgebra ℂ A} :
    IsQuantumLocallyCompactMetricSpace L M ↔
      IsLipschitzTriple L M ∧
        ∃ μ ∈ TauCeti.stateSpace A⁺¹, ∀ a : A, IsLocalMultiplier M a →
          ∀ b : A, IsLocalMultiplier M b →
            TotallyBounded ((fun x : A⁺¹ ↦ (a : A⁺¹) * x * (b : A⁺¹)) ''
              {x : A⁺¹ | IsSelfAdjoint x ∧ L x ≤ 1 ∧ μ x = 0}) :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- Two-sided multiplication `x ↦ a * x * b` in a normed ring is uniformly continuous. -/
private lemma uniformContinuous_mul_left_right {R : Type*} [NormedRing R] (a b : R) :
    UniformContinuous (fun x : R ↦ a * x * b) := by
  refine LipschitzWith.uniformContinuous (K := ‖a‖₊ * ‖b‖₊) ?_
  intro x y
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ENNReal.coe_mul]
  have hnorm : ‖a * x * b - a * y * b‖ ≤ ‖a‖ * ‖b‖ * ‖x - y‖ := by
    rw [show a * x * b - a * y * b = a * (x - y) * b by noncomm_ring]
    calc ‖a * (x - y) * b‖ ≤ ‖a * (x - y)‖ * ‖b‖ := norm_mul_le _ _
      _ ≤ (‖a‖ * ‖x - y‖) * ‖b‖ := by gcongr; exact norm_mul_le _ _
      _ = ‖a‖ * ‖b‖ * ‖x - y‖ := by ring
  calc ENNReal.ofReal ‖a * x * b - a * y * b‖
      ≤ ENNReal.ofReal (‖a‖ * ‖b‖ * ‖x - y‖) := ENNReal.ofReal_le_ofReal hnorm
    _ = (‖a‖₊ : ℝ≥0∞) * (‖b‖₊ : ℝ≥0∞) * ENNReal.ofReal ‖x - y‖ := by
        rw [ENNReal.ofReal_mul (mul_nonneg (norm_nonneg a) (norm_nonneg b)),
          ENNReal.ofReal_mul (norm_nonneg a), ENNReal.coe_nnreal_eq, ENNReal.coe_nnreal_eq,
          coe_nnNorm, coe_nnNorm]

/-- Every quantum Lipschitz triple `(A, L, M)` satisfies two-sided multiplier total boundedness for
all `a, b : A`, and in particular is a quantum locally compact metric space. -/
theorem IsQuantumLipschitzTriple.totallyBounded_mul
    {L : ExtendedLipSeminorm A⁺¹} {M : NonUnitalStarSubalgebra ℂ A}
    (h : IsQuantumLipschitzTriple L M) (a b : A) :
    TotallyBounded ((fun x : A⁺¹ ↦ (a : A⁺¹) * x * (b : A⁺¹)) ''
      {x : A⁺¹ | IsSelfAdjoint x ∧ L x ≤ 1 ∧ unitizationCharacter A x = 0}) := by
  have htb : TotallyBounded
      {x : A⁺¹ | IsSelfAdjoint x ∧ L x ≤ 1 ∧ unitizationCharacter A x = 0} := by
    rw [← centeredSelfAdjointUnitBall_eq_setOf
      h.isLipschitzTriple.isLipschitzPair.vanishesOnScalars
      (unitizationCharacter_mem_stateSpace A)]
    exact L.totallyBounded_of_isCompactQuantumMetric h.isCompactQuantumMetric
      (unitizationCharacter_mem_stateSpace A)
  exact htb.image (uniformContinuous_mul_left_right (a : A⁺¹) (b : A⁺¹))

/-- Every quantum Lipschitz triple `(A, L, M)` is a quantum locally compact metric space. -/
theorem IsQuantumLipschitzTriple.isQuantumLocallyCompactMetricSpace
    {L : ExtendedLipSeminorm A⁺¹} {M : NonUnitalStarSubalgebra ℂ A}
    (h : IsQuantumLipschitzTriple L M) :
    IsQuantumLocallyCompactMetricSpace L M :=
  ⟨h.isLipschitzTriple, unitizationCharacter A, unitizationCharacter_mem_stateSpace A,
    fun a _ b _ ↦ h.totallyBounded_mul a b⟩

end QuantumLipschitzTripleDefs

end Papers.arxiv_2604_02117
