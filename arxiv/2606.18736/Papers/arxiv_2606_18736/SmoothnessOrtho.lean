module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saikat Roy, "Operator Geometry of Hilbert
   Ball Automorphisms", arXiv:2606.18736, https://arxiv.org/abs/2606.18736v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_18736.Defs
public import Papers.arxiv_2606_18736.Preliminaries
public import Papers.arxiv_2606_18736.Hyperbolic
public import Papers.arxiv_2606_18736.BhatiaSemrl

import Mathlib.Topology.MetricSpace.Basic

/-!
# Smoothness and Birkhoff--James Orthogonality in $M(\mathcal{H})$

This module characterizes the smooth points and Birkhoff--James orthogonality relation on the
subset $M(\mathcal{H}) \subset \mathcal{B}(\mathcal{H} \oplus \mathbb{C})$ of block operator
matrices representing Möbius automorphisms of the open unit ball of a complex Hilbert space
$\mathcal{H}$.

## Main declarations

* `isPureRotation_not_isSmoothPoint`: pure rotations $M_{\phi_{0, U}}$ are never smooth points
  of $\mathcal{B}(\mathcal{H} \oplus \mathbb{C})$ when $\mathcal{H}$ is nontrivial.
* `subsingleton_isPureRotation_isSmoothPoint`: when $\mathcal{H}$ is subsingleton, every element
  of $M(\mathcal{H})$ is a pure rotation and a smooth point of
  $\mathcal{B}(\mathcal{H} \oplus \mathbb{C})$ ($\dim(\mathcal{H} \oplus \mathbb{C}) = 1$).
* `innerLimitSet_blockOp_eq`: explicit singleton characterization of the inner-product
  accumulation set for $M_{\phi_{a, U}}$ when $0 < \|a\| < 1$.
* `isSmoothPoint_of_mem_autBlockSet_of_not_isPureRotation` and
  `isSmoothPoint_iff_not_isPureRotation_of_mem_autBlockSet`: $M \in M(\mathcal{H})$ is a smooth
  point of $\mathcal{B}(\mathcal{H} \oplus \mathbb{C})$ if and only if $M$ is not a pure rotation.
* `birkhoffOrth_blockOp_iff`, `birkhoffOrth_blockOp_iff_unitary`,
  `birkhoffOrth_blockOp_neg_unitary`: explicit geometric characterizations of Birkhoff--James
  orthogonality $M_{\phi_{a, U}} \perp_B M_{\phi_{b, V}}$ for $a \neq 0$, including
  $M_{\phi_{a, U}} \perp_B M_{\phi_{a, -U}}$.

## Source correspondence

* `Manuscript.tex` (`arXiv:2606.18736`):
  - Section 1 (Introduction): Theorem 1.1, Theorem 1.2.
  - Section 3: Proposition 3.1, proof of Theorem 1.1, proof of Theorem 1.2,
    Corollary 3.2, Corollary 3.3.

## Formalization Notes

* Proposition 3.1 in Section 3 asserts that pure rotations are never smooth
  points of $\mathcal{B}(\mathcal{H} \oplus \mathbb{C})$ without excluding $\mathcal{H} = \{0\}$.
  When $\mathcal{H} = \{0\}$, $\mathcal{H} \oplus \mathbb{C} \cong \mathbb{C}$ is
  one-dimensional, so `subsingleton_isPureRotation_isSmoothPoint` proves that every
  $M \in M(\{0\})$ is both a pure rotation and a smooth point.
-/

public section

namespace Papers.arxiv_2606_18736

open Filter Topology Metric ContinuousLinearMap
open scoped InnerProductSpace NNReal

section Prop31

private theorem exists_unit_vector (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Nontrivial H] : ∃ x : H, ‖x‖ = 1 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  refine ⟨((‖v‖ : ℂ)⁻¹) • v, ?_⟩
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg v)]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)

private lemma norm_toLp_of_norm_sq {H : Type*} [NormedAddCommGroup H]
    (x : H) (c : ℂ) (hsq : ‖x‖ ^ 2 + ‖c‖ ^ 2 = 1) :
    ‖WithLp.toLp 2 (x, c)‖ = 1 := by
  have h : ‖WithLp.toLp 2 (x, c)‖ ^ 2 = 1 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simpa using hsq
  nlinarith [norm_nonneg (WithLp.toLp 2 (x, c))]

private lemma blockOp_zero_apply_fst_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (U : unitary (H →L[ℂ] H)) (x : H) :
    blockOp (0 : H) U (WithLp.toLp 2 (x, (0 : ℂ))) =
      WithLp.toLp 2 ((U : H →L[ℂ] H) x, (0 : ℂ)) := by
  apply WithLp.ofLp_injective 2
  refine Prod.ext ?_ ?_ <;> simp [blockOp_apply]

private lemma blockOp_zero_apply_zero_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (U : unitary (H →L[ℂ] H)) :
    blockOp (0 : H) U (WithLp.toLp 2 ((0 : H), (1 : ℂ))) =
      WithLp.toLp 2 ((0 : H), (1 : ℂ)) := by
  apply WithLp.ofLp_injective 2
  refine Prod.ext ?_ ?_ <;> simp [blockOp_apply]

/-- **Proposition 3.1**: When $\mathcal{H}$ is nontrivial, no pure rotation $M_{\phi_{0, U}}$ is
a smooth point of $\mathcal{B}(\mathcal{H} \oplus \mathbb{C})$. -/
theorem isPureRotation_not_isSmoothPoint
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    {M : WithLp 2 (H × ℂ) →L[ℂ] WithLp 2 (H × ℂ)} (hM : IsPureRotation M) :
    ¬ IsSmoothPoint M := by
  rw [isPureRotation_iff] at hM
  rcases hM with ⟨U, rfl⟩
  have hnormM : ‖blockOp (0 : H) U‖ = 1 := by
    simpa using norm_blockOp (Metric.mem_ball_self zero_lt_one) U
  have hM0 : blockOp (0 : H) U ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnormM
    norm_num at hnormM
  intro hsmooth
  have hsub := (isSmoothPoint_iff_subsingleton_innerLimits hM0).mp hsmooth
  obtain ⟨x₀, hx₀⟩ := exists_unit_vector H
  let e₁ : WithLp 2 (H × ℂ) := WithLp.toLp 2 (x₀, (0 : ℂ))
  let e₂ : WithLp 2 (H × ℂ) := WithLp.toLp 2 ((0 : H), (1 : ℂ))
  have he₁ : ‖e₁‖ = 1 := norm_toLp_of_norm_sq x₀ 0 (by simp [hx₀])
  have he₂ : ‖e₂‖ = 1 := norm_toLp_of_norm_sq 0 1 (by simp)
  have he₁₂ : ⟪e₁, e₂⟫_ℂ = 0 := by
    simp [e₁, e₂, WithLp.prod_inner_apply]
  let f₁ : WithLp 2 (H × ℂ) := blockOp (0 : H) U e₁
  let f₂ : WithLp 2 (H × ℂ) := blockOp (0 : H) U e₂
  have hf₁ : ‖f₁‖ = 1 := by rw [blockOp_zero_norm_apply, he₁]
  have hf₂ : ‖f₂‖ = 1 := by rw [blockOp_zero_norm_apply, he₂]
  let T : WithLp 2 (H × ℂ) →L[ℂ] WithLp 2 (H × ℂ) :=
    ContinuousLinearMap.smulRight (InnerProductSpace.toDual ℂ (WithLp 2 (H × ℂ)) e₁) f₁
  have hT_apply : ∀ v : WithLp 2 (H × ℂ), T v = ⟪e₁, v⟫_ℂ • f₁ := fun v ↦ rfl
  have h1_mem : (1 : ℂ) ∈ innerLimitSet (blockOp (0 : H) U) T := by
    rw [mem_innerLimitSet_iff]
    refine ⟨fun _ ↦ e₁, fun _ ↦ f₁, fun _ ↦ he₁, fun _ ↦ hf₁, ?_, ?_⟩
    · have hconst : (fun _ : ℕ ↦ ⟪blockOp (0 : H) U e₁, f₁⟫_ℂ) = fun _ ↦ (1 : ℂ) := by
        ext _
        change ⟪f₁, f₁⟫_ℂ = 1
        rw [inner_self_eq_norm_sq_to_K, hf₁]
        simp
      rw [hconst, hnormM]
      simp
    · have hconst : (fun _ : ℕ ↦ ⟪T e₁, f₁⟫_ℂ) = fun _ ↦ (1 : ℂ) := by
        ext _
        rw [hT_apply, inner_self_eq_norm_sq_to_K, he₁]
        simp [inner_self_eq_norm_sq_to_K, hf₁]
      rw [hconst]
      exact tendsto_const_nhds
  have h0_mem : (0 : ℂ) ∈ innerLimitSet (blockOp (0 : H) U) T := by
    rw [mem_innerLimitSet_iff]
    refine ⟨fun _ ↦ e₂, fun _ ↦ f₂, fun _ ↦ he₂, fun _ ↦ hf₂, ?_, ?_⟩
    · have hconst : (fun _ : ℕ ↦ ⟪blockOp (0 : H) U e₂, f₂⟫_ℂ) = fun _ ↦ (1 : ℂ) := by
        ext _
        change ⟪f₂, f₂⟫_ℂ = 1
        rw [inner_self_eq_norm_sq_to_K, hf₂]
        simp
      rw [hconst, hnormM]
      simp
    · have hconst : (fun _ : ℕ ↦ ⟪T e₂, f₂⟫_ℂ) = fun _ ↦ (0 : ℂ) := by
        ext _
        rw [hT_apply, he₁₂, zero_smul, inner_zero_left]
      rw [hconst]
      exact tendsto_const_nhds
  have h10 : (1 : ℂ) = 0 := hsub T h1_mem h0_mem
  exact one_ne_zero h10

/-- **Degenerate case (Proposition 3.1 when $\mathcal{H} = \{0\}$)**: When $\mathcal{H}$ is
subsingleton, $\mathcal{H} \oplus \mathbb{C}$ is one-dimensional, so every $M \in M(\mathcal{H})$
is a pure rotation and a smooth point of $\mathcal{B}(\mathcal{H} \oplus \mathbb{C})$. -/
theorem subsingleton_isPureRotation_isSmoothPoint
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Subsingleton H]
    {M : WithLp 2 (H × ℂ) →L[ℂ] WithLp 2 (H × ℂ)} (hM : M ∈ autBlockSet H) :
    IsPureRotation M ∧ IsSmoothPoint M := by
  rw [mem_autBlockSet_iff] at hM
  rcases hM with ⟨a, ha, U, rfl⟩
  have ha0 : a = 0 := Subsingleton.elim a 0
  subst ha0
  refine ⟨isPureRotation_iff.mpr ⟨U, rfl⟩, ?_⟩
  have hnormM : ‖blockOp (0 : H) U‖ = 1 := by
    simpa using norm_blockOp (Metric.mem_ball_self zero_lt_one) U
  have hM0 : blockOp (0 : H) U ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnormM
    norm_num at hnormM
  rw [isSmoothPoint_iff_subsingleton_innerLimits hM0]
  intro T μ₁ hμ₁ μ₂ hμ₂
  let e₀ : WithLp 2 (H × ℂ) := WithLp.toLp 2 ((0 : H), (1 : ℂ))
  have he₀ : ‖e₀‖ = 1 := norm_toLp_of_norm_sq 0 1 (by simp)
  have hdecomp : ∀ v : WithLp 2 (H × ℂ), v = v.snd • e₀ := by
    intro v
    apply WithLp.ofLp_injective 2
    refine Prod.ext (Subsingleton.elim _ _) ?_
    simp [e₀]
  have hMe₀ : blockOp (0 : H) U e₀ = e₀ := blockOp_zero_apply_zero_one U
  have hlimit_eq : ∀ {μ : ℂ}, μ ∈ innerLimitSet (blockOp (0 : H) U) T → μ = ⟪T e₀, e₀⟫_ℂ := by
    intro μ hμ
    rw [mem_innerLimitSet_iff] at hμ
    rcases hμ with ⟨x, y, _, _, hlimM, hlimT⟩
    have hrel : ∀ n, ⟪T (x n), y n⟫_ℂ = ⟪blockOp (0 : H) U (x n), y n⟫_ℂ * ⟪T e₀, e₀⟫_ℂ := by
      intro n
      have hxn := hdecomp (x n)
      have hyn := hdecomp (y n)
      conv_lhs => rw [hxn, hyn]
      conv_rhs => rw [hxn, hyn]
      simp only [map_smul, hMe₀, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K,
        he₀]
      push_cast
      ring
    have hlimT' : Tendsto (fun n ↦ ⟪T (x n), y n⟫_ℂ) atTop
        (𝓝 ((‖blockOp (0 : H) U‖ : ℂ) * ⟪T e₀, e₀⟫_ℂ)) := by
      simp_rw [hrel]
      exact hlimM.mul_const ⟪T e₀, e₀⟫_ℂ
    rw [hnormM, Complex.ofReal_one, one_mul] at hlimT'
    exact tendsto_nhds_unique hlimT hlimT'
  exact (hlimit_eq hμ₁).trans (hlimit_eq hμ₂).symm

end Prop31

section SpectralConcentration

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private noncomputable def unitDir (a : H) : H :=
  ((‖a‖ : ℂ)⁻¹) • a

private noncomputable def eigVecPos (a : H) : WithLp 2 (H × ℂ) :=
  ((Real.sqrt 2 : ℂ)⁻¹) • WithLp.toLp 2 (unitDir a, (-1 : ℂ))

private noncomputable def eigVecNeg (a : H) : WithLp 2 (H × ℂ) :=
  ((Real.sqrt 2 : ℂ)⁻¹) • WithLp.toLp 2 (unitDir a, (1 : ℂ))

private noncomputable def remVec (a : H) (z : WithLp 2 (H × ℂ)) : WithLp 2 (H × ℂ) :=
  z - ⟪eigVecPos a, z⟫_ℂ • eigVecPos a - ⟪eigVecNeg a, z⟫_ℂ • eigVecNeg a

private lemma norm_unitDir {a : H} (ha0 : a ≠ 0) : ‖unitDir a‖ = 1 := by
  simp only [unitDir, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg a)]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha0)

private lemma inner_self_unitDir {a : H} (ha0 : a ≠ 0) : ⟪a, unitDir a⟫_ℂ = (‖a‖ : ℂ) := by
  have hna : (‖a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha0)
  simp only [unitDir, inner_smul_right, inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal]
  field_simp

private lemma norm_eigVecPos {a : H} (ha0 : a ≠ 0) : ‖eigVecPos a‖ = 1 := by
  have hsq : ‖WithLp.toLp 2 (unitDir a, (-1 : ℂ))‖ = Real.sqrt 2 := by
    have h2 : ‖WithLp.toLp 2 (unitDir a, (-1 : ℂ))‖ ^ 2 = 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      simp [norm_unitDir ha0]
      norm_num
    rw [← h2, Real.sqrt_sq (norm_nonneg _)]
  simp only [eigVecPos, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg 2), hsq]
  exact inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr zero_lt_two)

private lemma norm_eigVecNeg {a : H} (ha0 : a ≠ 0) : ‖eigVecNeg a‖ = 1 := by
  have hsq : ‖WithLp.toLp 2 (unitDir a, (1 : ℂ))‖ = Real.sqrt 2 := by
    have h2 : ‖WithLp.toLp 2 (unitDir a, (1 : ℂ))‖ ^ 2 = 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      simp [norm_unitDir ha0]
      norm_num
    rw [← h2, Real.sqrt_sq (norm_nonneg _)]
  simp only [eigVecNeg, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg 2), hsq]
  exact inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr zero_lt_two)

private lemma inner_eigVecPos_eigVecNeg {a : H} (ha0 : a ≠ 0) :
    ⟪eigVecPos a, eigVecNeg a⟫_ℂ = 0 := by
  have hu : ⟪unitDir a, unitDir a⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, norm_unitDir ha0]
    simp
  simp only [eigVecPos, eigVecNeg, inner_smul_left, inner_smul_right, WithLp.prod_inner_apply,
    hu, RCLike.inner_apply, map_neg, map_one]
  ring

private lemma inner_eigVecPos_remVec {a : H} (ha0 : a ≠ 0) (z : WithLp 2 (H × ℂ)) :
    ⟪eigVecPos a, remVec a z⟫_ℂ = 0 := by
  simp only [remVec, inner_sub_right, inner_smul_right, inner_eigVecPos_eigVecNeg ha0, mul_zero,
    sub_zero, inner_self_eq_norm_sq_to_K, norm_eigVecPos ha0]
  push_cast
  ring

private lemma inner_eigVecNeg_remVec {a : H} (ha0 : a ≠ 0) (z : WithLp 2 (H × ℂ)) :
    ⟪eigVecNeg a, remVec a z⟫_ℂ = 0 := by
  have horth : ⟪eigVecNeg a, eigVecPos a⟫_ℂ = 0 := by
    rw [← inner_conj_symm, inner_eigVecPos_eigVecNeg ha0, map_zero]
  simp only [remVec, inner_sub_right, inner_smul_right, horth, mul_zero, sub_zero,
    inner_self_eq_norm_sq_to_K, norm_eigVecNeg ha0]
  push_cast
  ring

private lemma remVec_props {a : H} (ha0 : a ≠ 0) (z : WithLp 2 (H × ℂ)) :
    ⟪a, (remVec a z).fst⟫_ℂ = 0 ∧ (remVec a z).snd = 0 := by
  have hna : (‖a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha0)
  have hsq2 : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr zero_lt_two)
  have h2_eq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hpos_in : ⟪eigVecPos a, z⟫_ℂ = ((Real.sqrt 2 : ℂ)⁻¹) * (⟪unitDir a, z.fst⟫_ℂ - z.snd) := by
    simp only [eigVecPos, inner_smul_left, WithLp.prod_inner_apply, Complex.conj_inv,
      Complex.conj_ofReal, RCLike.inner_apply, map_neg, map_one]
    change ((Real.sqrt 2 : ℂ)⁻¹) * (⟪unitDir a, z.fst⟫_ℂ + z.snd * -1) = _
    ring
  have hneg_in : ⟪eigVecNeg a, z⟫_ℂ = ((Real.sqrt 2 : ℂ)⁻¹) * (⟪unitDir a, z.fst⟫_ℂ + z.snd) := by
    simp only [eigVecNeg, inner_smul_left, WithLp.prod_inner_apply, Complex.conj_inv,
      Complex.conj_ofReal, RCLike.inner_apply, map_one]
    change ((Real.sqrt 2 : ℂ)⁻¹) * (⟪unitDir a, z.fst⟫_ℂ + z.snd * 1) = _
    ring
  have hsum : ⟪eigVecPos a, z⟫_ℂ * ((Real.sqrt 2 : ℂ)⁻¹) +
      ⟪eigVecNeg a, z⟫_ℂ * ((Real.sqrt 2 : ℂ)⁻¹) = ⟪unitDir a, z.fst⟫_ℂ := by
    rw [hpos_in, hneg_in]
    have hinv : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) * 2 = 1 := by
      rw [← h2_eq]
      field_simp
    calc
      ((Real.sqrt 2 : ℂ)⁻¹) * (⟪unitDir a, z.fst⟫_ℂ - z.snd) * ((Real.sqrt 2 : ℂ)⁻¹) +
          ((Real.sqrt 2 : ℂ)⁻¹) * (⟪unitDir a, z.fst⟫_ℂ + z.snd) * ((Real.sqrt 2 : ℂ)⁻¹)
        = (((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) * 2) * ⟪unitDir a, z.fst⟫_ℂ := by ring
      _ = ⟪unitDir a, z.fst⟫_ℂ := by rw [hinv, one_mul]
  have hdiff : -⟪eigVecPos a, z⟫_ℂ * ((Real.sqrt 2 : ℂ)⁻¹) +
      ⟪eigVecNeg a, z⟫_ℂ * ((Real.sqrt 2 : ℂ)⁻¹) = z.snd := by
    rw [hpos_in, hneg_in]
    have hinv : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) * 2 = 1 := by
      rw [← h2_eq]
      field_simp
    calc
      -(((Real.sqrt 2 : ℂ)⁻¹) * (⟪unitDir a, z.fst⟫_ℂ - z.snd)) * ((Real.sqrt 2 : ℂ)⁻¹) +
          ((Real.sqrt 2 : ℂ)⁻¹) * (⟪unitDir a, z.fst⟫_ℂ + z.snd) * ((Real.sqrt 2 : ℂ)⁻¹)
        = (((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) * 2) * z.snd := by ring
      _ = z.snd := by rw [hinv, one_mul]
  have hfst : (remVec a z).fst = z.fst - ⟪unitDir a, z.fst⟫_ℂ • unitDir a := by
    have h1 : (remVec a z).fst =
        z.fst - (⟪eigVecPos a, z⟫_ℂ * ((Real.sqrt 2 : ℂ)⁻¹) +
          ⟪eigVecNeg a, z⟫_ℂ * ((Real.sqrt 2 : ℂ)⁻¹)) • unitDir a := by
      change (remVec a z).ofLp.1 = z.ofLp.1 - _
      simp only [remVec, WithLp.ofLp_sub, WithLp.ofLp_smul, Prod.fst_sub, Prod.smul_fst]
      have hp1 : (eigVecPos a).ofLp.1 = ((Real.sqrt 2 : ℂ)⁻¹) • unitDir a := rfl
      have hn1 : (eigVecNeg a).ofLp.1 = ((Real.sqrt 2 : ℂ)⁻¹) • unitDir a := rfl
      rw [hp1, hn1, smul_smul, smul_smul, sub_sub, ← add_smul]
    rw [h1, hsum]
  have hsnd : (remVec a z).snd = 0 := by
    have h1 : (remVec a z).snd =
        z.snd - (-⟪eigVecPos a, z⟫_ℂ * ((Real.sqrt 2 : ℂ)⁻¹) +
          ⟪eigVecNeg a, z⟫_ℂ * ((Real.sqrt 2 : ℂ)⁻¹)) := by
      change (remVec a z).ofLp.2 = z.ofLp.2 - _
      simp only [remVec, WithLp.ofLp_sub, WithLp.ofLp_smul, Prod.snd_sub, Prod.smul_snd,
        smul_eq_mul]
      have hp2 : (eigVecPos a).ofLp.2 = -((Real.sqrt 2 : ℂ)⁻¹) := by simp [eigVecPos]
      have hn2 : (eigVecNeg a).ofLp.2 = ((Real.sqrt 2 : ℂ)⁻¹) := by simp [eigVecNeg]
      rw [hp2, hn2]
      ring
    rw [h1, hdiff, sub_self]
  refine ⟨?_, hsnd⟩
  rw [hfst, inner_sub_right, inner_smul_right, inner_self_unitDir ha0]
  simp only [unitDir, inner_smul_left, Complex.conj_inv, Complex.conj_ofReal]
  field_simp
  ring

private lemma blockOp_one_eigVecPos [CompleteSpace H] {a : H} (ha0 : a ≠ 0) :
    blockOp a (1 : unitary (H →L[ℂ] H)) (eigVecPos a) =
      ((1 + ‖a‖ : ℂ)) • eigVecPos a := by
  have h1 := blockOp_apply_unit_vec_self ha0 (1 : unitary (H →L[ℂ] H))
  rw [mobiusMap_neg_div_norm ha0] at h1
  have hvec : WithLp.toLp 2 (unitDir a, (-1 : ℂ)) =
      WithLp.toLp 2 (((‖a‖ : ℂ)⁻¹) • a, (-1 : ℂ)) := rfl
  have hneg : -WithLp.toLp 2 (((‖a‖ : ℂ)⁻¹) • (-a), (1 : ℂ)) =
      WithLp.toLp 2 (((‖a‖ : ℂ)⁻¹) • a, (-1 : ℂ)) := by
    apply WithLp.ofLp_injective 2
    refine Prod.ext ?_ ?_ <;> simp
  simp only [eigVecPos, map_smul, hvec, h1, neg_smul, ← smul_neg]
  rw [hneg, smul_smul, smul_smul, mul_comm]

private lemma blockOp_one_eigVecNeg [CompleteSpace H] {a : H} (ha0 : a ≠ 0) :
    blockOp a (1 : unitary (H →L[ℂ] H)) (eigVecNeg a) =
      ((1 - ‖a‖ : ℂ)) • eigVecNeg a := by
  have hna : (‖a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha0)
  have hvec : blockOp a (1 : unitary (H →L[ℂ] H)) (WithLp.toLp 2 (unitDir a, (1 : ℂ))) =
      ((1 - ‖a‖ : ℂ)) • WithLp.toLp 2 (unitDir a, (1 : ℂ)) := by
    apply WithLp.ofLp_injective 2
    refine Prod.ext ?_ ?_
    · simp only [blockOp_apply, WithLp.toLp_fst, WithLp.toLp_snd, OneMemClass.coe_one,
        one_apply_eq_self, unitDir, map_smul, projLine_self, projOrth_self, smul_zero, add_zero,
        one_smul, WithLp.ofLp_smul, Prod.smul_fst]
      have hsub : ((‖a‖ : ℂ)⁻¹) • a - a = ((‖a‖ : ℂ)⁻¹ - 1) • a := by module
      rw [hsub, smul_smul]
      congr 1
      field_simp
    · simp only [blockOp_apply, WithLp.toLp_fst, WithLp.toLp_snd, inner_self_unitDir ha0,
        WithLp.ofLp_smul, Prod.smul_snd, smul_eq_mul, mul_one]
      ring
  simp only [eigVecNeg, map_smul, hvec, smul_smul, mul_comm]

private lemma blockOp_one_remVec [CompleteSpace H] {a : H} (ha0 : a ≠ 0)
    (z : WithLp 2 (H × ℂ)) :
    blockOp a (1 : unitary (H →L[ℂ] H)) (remVec a z) = ((alpha a : ℂ)) • remVec a z := by
  obtain ⟨hfst, hsnd⟩ := remVec_props ha0 z
  apply WithLp.ofLp_injective 2
  refine Prod.ext ?_ ?_
  · simp only [blockOp_apply, hsnd, OneMemClass.coe_one, one_apply_eq_self,
      projLine_apply_of_inner_eq_zero hfst, projOrth_apply_of_inner_eq_zero hfst, zero_add,
      zero_smul, sub_zero, WithLp.ofLp_smul, Prod.smul_fst]
    rfl
  · simp only [blockOp_apply, hfst, hsnd, neg_zero, add_zero,
      WithLp.ofLp_smul, Prod.smul_snd, smul_eq_mul]
    rw [show (remVec a z).ofLp.2 = 0 from hsnd, mul_zero]

private lemma norm_sq_three_orth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {u v w : E} (huv : ⟪u, v⟫_ℂ = 0) (huw : ⟪u, w⟫_ℂ = 0) (hvw : ⟪v, w⟫_ℂ = 0) :
    ‖u + v + w‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 + ‖w‖ ^ 2 := by
  have huvw : ⟪u + v, w⟫_ℂ = 0 := by simp [inner_add_left, huw, hvw]
  have h1 := norm_add_sq (𝕜 := ℂ) (u + v) w
  have h2 := norm_add_sq (𝕜 := ℂ) u v
  rw [huv, map_zero, mul_zero, add_zero] at h2
  rw [huvw, map_zero, mul_zero, add_zero, h2] at h1
  exact h1

private lemma norm_sq_decomp {a : H} (ha0 : a ≠ 0) (z : WithLp 2 (H × ℂ)) :
    ‖z‖ ^ 2 = ‖⟪eigVecPos a, z⟫_ℂ‖ ^ 2 + ‖⟪eigVecNeg a, z⟫_ℂ‖ ^ 2 + ‖remVec a z‖ ^ 2 := by
  have hz : z = ⟪eigVecPos a, z⟫_ℂ • eigVecPos a + ⟪eigVecNeg a, z⟫_ℂ • eigVecNeg a +
      remVec a z := by
    simp only [remVec]
    abel
  have h12 : ⟪⟪eigVecPos a, z⟫_ℂ • eigVecPos a, ⟪eigVecNeg a, z⟫_ℂ • eigVecNeg a⟫_ℂ = 0 := by
    simp [inner_smul_left, inner_smul_right, inner_eigVecPos_eigVecNeg ha0]
  have h13 : ⟪⟪eigVecPos a, z⟫_ℂ • eigVecPos a, remVec a z⟫_ℂ = 0 := by
    rw [inner_smul_left, inner_eigVecPos_remVec ha0, mul_zero]
  have h23 : ⟪⟪eigVecNeg a, z⟫_ℂ • eigVecNeg a, remVec a z⟫_ℂ = 0 := by
    rw [inner_smul_left, inner_eigVecNeg_remVec ha0, mul_zero]
  conv_lhs => rw [hz]
  rw [norm_sq_three_orth h12 h13 h23]
  simp [norm_smul, norm_eigVecPos ha0, norm_eigVecNeg ha0]

private lemma norm_sq_blockOp_one_decomp [CompleteSpace H] {a : H} (ha0 : a ≠ 0)
    (z : WithLp 2 (H × ℂ)) :
    ‖blockOp a (1 : unitary (H →L[ℂ] H)) z‖ ^ 2 =
      (1 + ‖a‖) ^ 2 * ‖⟪eigVecPos a, z⟫_ℂ‖ ^ 2 +
        (1 - ‖a‖) ^ 2 * ‖⟪eigVecNeg a, z⟫_ℂ‖ ^ 2 +
        (alpha a) ^ 2 * ‖remVec a z‖ ^ 2 := by
  have hz : z = ⟪eigVecPos a, z⟫_ℂ • eigVecPos a + ⟪eigVecNeg a, z⟫_ℂ • eigVecNeg a +
      remVec a z := by
    simp only [remVec]
    abel
  have hMz : blockOp a (1 : unitary (H →L[ℂ] H)) z =
      ((1 + ‖a‖ : ℂ) * ⟪eigVecPos a, z⟫_ℂ) • eigVecPos a +
      ((1 - ‖a‖ : ℂ) * ⟪eigVecNeg a, z⟫_ℂ) • eigVecNeg a +
      ((alpha a : ℂ)) • remVec a z := by
    conv_lhs => rw [hz]
    simp only [map_add, map_smul, blockOp_one_eigVecPos ha0, blockOp_one_eigVecNeg ha0,
      blockOp_one_remVec ha0, smul_smul, mul_comm]
  have h12 : ⟪((1 + ‖a‖ : ℂ) * ⟪eigVecPos a, z⟫_ℂ) • eigVecPos a,
      ((1 - ‖a‖ : ℂ) * ⟪eigVecNeg a, z⟫_ℂ) • eigVecNeg a⟫_ℂ = 0 := by
    simp [inner_smul_left, inner_smul_right, inner_eigVecPos_eigVecNeg ha0]
  have h13 : ⟪((1 + ‖a‖ : ℂ) * ⟪eigVecPos a, z⟫_ℂ) • eigVecPos a,
      ((alpha a : ℂ)) • remVec a z⟫_ℂ = 0 := by
    rw [inner_smul_left, inner_smul_right, inner_eigVecPos_remVec ha0, mul_zero, mul_zero]
  have h23 : ⟪((1 - ‖a‖ : ℂ) * ⟪eigVecNeg a, z⟫_ℂ) • eigVecNeg a,
      ((alpha a : ℂ)) • remVec a z⟫_ℂ = 0 := by
    rw [inner_smul_left, inner_smul_right, inner_eigVecNeg_remVec ha0, mul_zero, mul_zero]
  rw [hMz, norm_sq_three_orth h12 h13 h23]
  have hn1 : ‖((1 + ‖a‖ : ℂ) * ⟪eigVecPos a, z⟫_ℂ) • eigVecPos a‖ ^ 2 =
      (1 + ‖a‖) ^ 2 * ‖⟪eigVecPos a, z⟫_ℂ‖ ^ 2 := by
    rw [norm_smul, norm_eigVecPos ha0, mul_one, norm_mul, mul_pow]
    have h : ‖((1 + ‖a‖ : ℂ))‖ = 1 + ‖a‖ := by
      exact_mod_cast Real.norm_of_nonneg (by linarith [norm_nonneg a] : (0 : ℝ) ≤ 1 + ‖a‖)
    rw [h]
  have hn2 : ‖((1 - ‖a‖ : ℂ) * ⟪eigVecNeg a, z⟫_ℂ) • eigVecNeg a‖ ^ 2 =
      (1 - ‖a‖) ^ 2 * ‖⟪eigVecNeg a, z⟫_ℂ‖ ^ 2 := by
    rw [norm_smul, norm_eigVecNeg ha0, mul_one, norm_mul, mul_pow]
    have h : ‖((1 - ‖a‖ : ℂ))‖ = |1 - ‖a‖| := by
      exact_mod_cast Real.norm_eq_abs (1 - ‖a‖)
    rw [h, sq_abs]
  have hn3 : ‖((alpha a : ℂ)) • remVec a z‖ ^ 2 = (alpha a) ^ 2 * ‖remVec a z‖ ^ 2 := by
    rw [norm_smul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (alpha_nonneg a)]
  rw [hn1, hn2, hn3]

private lemma normingSeq_blockOp_one_concentration [CompleteSpace H]
    {a : H} (ha : a ∈ Metric.ball (0 : H) 1) (ha0 : a ≠ 0)
    {z : ℕ → WithLp 2 (H × ℂ)} (hz : ∀ n, ‖z n‖ = 1)
    (hlim : Tendsto (fun n ↦ ‖blockOp a (1 : unitary (H →L[ℂ] H)) (z n)‖) atTop
      (𝓝 (1 + ‖a‖))) :
    Tendsto (fun n ↦ z n - ⟪eigVecPos a, z n⟫_ℂ • eigVecPos a) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ‖⟪eigVecPos a, z n⟫_ℂ‖) atTop (𝓝 1) := by
  have hna_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
  have hlim_sq : Tendsto (fun n ↦ ‖blockOp a (1 : unitary (H →L[ℂ] H)) (z n)‖ ^ 2) atTop
      (𝓝 ((1 + ‖a‖) ^ 2)) := hlim.pow 2
  have hid : ∀ n, (1 + ‖a‖) ^ 2 - ‖blockOp a (1 : unitary (H →L[ℂ] H)) (z n)‖ ^ 2 =
      4 * ‖a‖ * ‖⟪eigVecNeg a, z n⟫_ℂ‖ ^ 2 +
        2 * ‖a‖ * (1 + ‖a‖) * ‖remVec a (z n)‖ ^ 2 := by
    intro n
    have h1 := norm_sq_decomp ha0 (z n)
    rw [hz n, one_pow] at h1
    have h2 := norm_sq_blockOp_one_decomp ha0 (z n)
    have hα := alpha_sq ha
    rw [h2, hα]
    linear_combination ((1 + ‖a‖) ^ 2) * h1
  have hdiff_lim : Tendsto
      (fun n ↦ (1 + ‖a‖) ^ 2 - ‖blockOp a (1 : unitary (H →L[ℂ] H)) (z n)‖ ^ 2) atTop (𝓝 0) := by
    have hsub := (tendsto_const_nhds (x := (1 + ‖a‖) ^ 2)).sub hlim_sq
    rw [sub_self] at hsub
    exact hsub
  have hneg_sq : Tendsto (fun n ↦ ‖⟪eigVecNeg a, z n⟫_ℂ‖ ^ 2) atTop (𝓝 0) := by
    have hc : 0 < 4 * ‖a‖ := by linarith
    have hb : Tendsto (fun n ↦ 4 * ‖a‖ * ‖⟪eigVecNeg a, z n⟫_ℂ‖ ^ 2) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiff_lim
        (fun n ↦ by positivity) (fun n ↦ ?_)
      rw [hid n]
      have : 0 ≤ 2 * ‖a‖ * (1 + ‖a‖) * ‖remVec a (z n)‖ ^ 2 := by positivity
      linarith
    have hb' := hb.const_mul (4 * ‖a‖)⁻¹
    simp only [mul_zero, inv_mul_cancel_left₀ hc.ne'] at hb'
    exact hb'
  have hrem_sq : Tendsto (fun n ↦ ‖remVec a (z n)‖ ^ 2) atTop (𝓝 0) := by
    have hc : 0 < 2 * ‖a‖ * (1 + ‖a‖) := by positivity
    have hb : Tendsto (fun n ↦ 2 * ‖a‖ * (1 + ‖a‖) * ‖remVec a (z n)‖ ^ 2) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiff_lim
        (fun n ↦ by positivity) (fun n ↦ ?_)
      rw [hid n]
      have : 0 ≤ 4 * ‖a‖ * ‖⟪eigVecNeg a, z n⟫_ℂ‖ ^ 2 := by positivity
      linarith
    have hb' := hb.const_mul (2 * ‖a‖ * (1 + ‖a‖))⁻¹
    simp only [mul_zero, inv_mul_cancel_left₀ hc.ne'] at hb'
    exact hb'
  have hneg_norm : Tendsto (fun n ↦ ‖⟪eigVecNeg a, z n⟫_ℂ‖) atTop (𝓝 0) := by
    have hs := (Real.continuous_sqrt.tendsto 0).comp hneg_sq
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hs
  have hrem_norm : Tendsto (fun n ↦ ‖remVec a (z n)‖) atTop (𝓝 0) := by
    have hs := (Real.continuous_sqrt.tendsto 0).comp hrem_sq
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hs
  have hneg_lim : Tendsto (fun n ↦ ⟪eigVecNeg a, z n⟫_ℂ) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hneg_norm
  have hrem_lim : Tendsto (fun n ↦ remVec a (z n)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hrem_norm
  have hdiff_vec : Tendsto (fun n ↦ z n - ⟪eigVecPos a, z n⟫_ℂ • eigVecPos a) atTop (𝓝 0) := by
    have heq : (fun n ↦ z n - ⟪eigVecPos a, z n⟫_ℂ • eigVecPos a) =
        (fun n ↦ ⟪eigVecNeg a, z n⟫_ℂ • eigVecNeg a + remVec a (z n)) := by
      ext n
      simp only [remVec]
      abel
    rw [heq]
    simpa using (hneg_lim.smul_const (eigVecNeg a)).add hrem_lim
  have hpos_sq : Tendsto (fun n ↦ ‖⟪eigVecPos a, z n⟫_ℂ‖ ^ 2) atTop (𝓝 1) := by
    have heq : (fun n ↦ ‖⟪eigVecPos a, z n⟫_ℂ‖ ^ 2) =
        (fun n ↦ 1 - ‖⟪eigVecNeg a, z n⟫_ℂ‖ ^ 2 - ‖remVec a (z n)‖ ^ 2) := by
      ext n
      have h1 := norm_sq_decomp ha0 (z n)
      rw [hz n, one_pow] at h1
      linarith
    rw [heq]
    simpa only [sub_zero] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hneg_sq).sub hrem_sq
  have hpos_norm : Tendsto (fun n ↦ ‖⟪eigVecPos a, z n⟫_ℂ‖) atTop (𝓝 1) := by
    have hs := (Real.continuous_sqrt.tendsto 1).comp hpos_sq
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_one] using hs
  exact ⟨hdiff_vec, hpos_norm⟩

private lemma exists_subseq_tendsto_unit {u : ℕ → ℂ}
    (hu : Tendsto (fun n ↦ ‖u n‖) atTop (𝓝 1)) :
    ∃ (μ : ℂ) (φ : ℕ → ℕ), StrictMono φ ∧ ‖μ‖ = 1 ∧ Tendsto (u ∘ φ) atTop (𝓝 μ) := by
  let v : ℕ → ℂ := fun n ↦ if ‖u n‖ ≤ 2 then u n else 0
  have hv_mem : ∀ n, v n ∈ Metric.closedBall (0 : ℂ) 2 := by
    intro n
    simp only [v, Metric.mem_closedBall, dist_zero_right]
    split_ifs with h
    · exact h
    · norm_num
  obtain ⟨μ, _, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_closedBall (0 : ℂ) 2).tendsto_subseq hv_mem
  have hev : ∀ᶠ n in atTop, v n = u n := by
    filter_upwards [hu.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))] with n hn
    simp [v, le_of_lt hn]
  have huφ : Tendsto (u ∘ φ) atTop (𝓝 μ) := by
    refine hφ_lim.congr' ?_
    exact (hφ_mono.tendsto_atTop.eventually hev).mono fun k hk ↦ hk
  have hnorm_μ : ‖μ‖ = 1 :=
    tendsto_nhds_unique (huφ.norm) (hu.comp hφ_mono.tendsto_atTop)
  exact ⟨μ, φ, hφ_mono, hnorm_μ, huφ⟩

end SpectralConcentration

section Theorem11

/-- **Explicit Limit Formula (Section 3)**: For $0 < \|a\| < 1$, every unitary $U$, and every
$A \in \mathcal{B}(\mathcal{H} \oplus \mathbb{C})$, the inner-product accumulation set of
$M_{\phi_{a, U}}$ in direction $A$ is the singleton
$\{\tfrac{1}{2}\langle A(\|a\|^{-1} a, -1), M_{\phi_{0, U}}(\|a\|^{-1} a, -1) \rangle\}$. -/
theorem innerLimitSet_blockOp_eq
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {a : H} (ha : a ∈ Metric.ball (0 : H) 1) (ha0 : a ≠ 0)
    (U : unitary (H →L[ℂ] H)) (A : WithLp 2 (H × ℂ) →L[ℂ] WithLp 2 (H × ℂ)) :
    innerLimitSet (blockOp a U) A =
      {((1 / 2 : ℂ)) * ⟪A (WithLp.toLp 2 (((‖a‖ : ℂ)⁻¹) • a, (-1 : ℂ))),
          blockOp 0 U (WithLp.toLp 2 (((‖a‖ : ℂ)⁻¹) • a, (-1 : ℂ)))⟫_ℂ} := by
  have hnormM : ‖blockOp a U‖ = 1 + ‖a‖ := norm_blockOp ha U
  have h1a_pos : 0 < 1 + ‖a‖ := by linarith [norm_nonneg a]
  have h1aC : (1 + ‖a‖ : ℂ) ≠ 0 := by exact_mod_cast h1a_pos.ne'
  have hblock_w₀ : blockOp a U (eigVecPos a) =
      ((1 + ‖a‖ : ℂ)) • blockOp 0 U (eigVecPos a) := by
    rw [blockOp_unitary_left, ContinuousLinearMap.comp_apply, blockOp_one_eigVecPos ha0, map_smul]
  have hval_eq :
      ⟪A (eigVecPos a), blockOp 0 U (eigVecPos a)⟫_ℂ =
        ((1 / 2 : ℂ)) * ⟪A (WithLp.toLp 2 (((‖a‖ : ℂ)⁻¹) • a, (-1 : ℂ))),
          blockOp 0 U (WithLp.toLp 2 (((‖a‖ : ℂ)⁻¹) • a, (-1 : ℂ)))⟫_ℂ := by
    have h2_eq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hinv2 : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (1 / 2 : ℂ) := by
      rw [one_div, ← mul_inv, h2_eq]
    simp only [eigVecPos, unitDir, map_smul, inner_smul_left, inner_smul_right,
      Complex.conj_inv, Complex.conj_ofReal, ← mul_assoc, hinv2]
  ext μ
  rw [mem_innerLimitSet_iff, Set.mem_singleton_iff, ← hval_eq]
  constructor
  · rintro ⟨x, y, hx, hy, hlimM, hlimA⟩
    let y' : ℕ → WithLp 2 (H × ℂ) := fun n ↦ blockOp 0 (star U) (y n)
    have hy' : ∀ n, ‖y' n‖ = 1 := fun n ↦ by
      simp only [y', blockOp_zero_norm_apply, hy n]
    have hUy' : ∀ n, blockOp 0 U (y' n) = y n := by
      intro n
      apply WithLp.ofLp_injective 2
      refine Prod.ext ?_ ?_
      · simp only [y', blockOp_apply, projLine_zero, zero_apply, projOrth_zero,
          one_apply_eq_self, alpha_zero, one_smul, zero_add, map_zero, smul_zero, sub_zero,
          WithLp.toLp_fst]
        exact unitary_apply_star_apply U (y n).fst
      · simp [y', blockOp_apply]
    have hinner1 : ∀ n, ⟪blockOp a (1 : unitary (H →L[ℂ] H)) (x n), y' n⟫_ℂ =
        ⟪blockOp a U (x n), y n⟫_ℂ := by
      intro n
      have hU_unit := blockOp_zero_unitary U
      have h1 : ⟪blockOp 0 U (blockOp a (1 : unitary (H →L[ℂ] H)) (x n)),
          blockOp 0 U (y' n)⟫_ℂ =
          ⟪blockOp a (1 : unitary (H →L[ℂ] H)) (x n), y' n⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_left]
        have hmul : star (blockOp 0 U) * (blockOp 0 U) = 1 := Unitary.coe_star_mul_self ⟨_, hU_unit⟩
        have hact := DFunLike.congr_fun hmul (blockOp a (1 : unitary (H →L[ℂ] H)) (x n))
        exact congrArg (fun v ↦ ⟪v, y' n⟫_ℂ) hact
      rw [← h1, hUy', ← ContinuousLinearMap.comp_apply, ← blockOp_unitary_left]
    have hM_norm_lim : Tendsto (fun n ↦ ‖blockOp a (1 : unitary (H →L[ℂ] H)) (x n)‖) atTop
        (𝓝 (1 + ‖a‖)) := by
      have hnorm_in : Tendsto (fun n ↦ ‖⟪blockOp a U (x n), y n⟫_ℂ‖) atTop (𝓝 (1 + ‖a‖)) := by
        have h := hlimM.norm
        rw [hnormM, Complex.norm_real, Real.norm_of_nonneg (le_of_lt h1a_pos)] at h
        exact h
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le hnorm_in tendsto_const_nhds
        (fun n ↦ ?_) (fun n ↦ ?_)
      · rw [← hinner1 n]
        calc
          ‖⟪blockOp a (1 : unitary (H →L[ℂ] H)) (x n), y' n⟫_ℂ‖
            ≤ ‖blockOp a (1 : unitary (H →L[ℂ] H)) (x n)‖ * ‖y' n‖ := norm_inner_le_norm _ _
          _ = ‖blockOp a (1 : unitary (H →L[ℂ] H)) (x n)‖ := by rw [hy' n, mul_one]
      · have hle := (blockOp a (1 : unitary (H →L[ℂ] H))).le_opNorm (x n)
        rw [hx n, mul_one, norm_blockOp ha 1] at hle
        exact hle
    have hM_norm_lim_y : Tendsto (fun n ↦ ‖blockOp a (1 : unitary (H →L[ℂ] H)) (y' n)‖) atTop
        (𝓝 (1 + ‖a‖)) := by
      have hnorm_in : Tendsto (fun n ↦ ‖⟪blockOp a U (x n), y n⟫_ℂ‖) atTop (𝓝 (1 + ‖a‖)) := by
        have h := hlimM.norm
        rw [hnormM, Complex.norm_real, Real.norm_of_nonneg (le_of_lt h1a_pos)] at h
        exact h
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le hnorm_in tendsto_const_nhds
        (fun n ↦ ?_) (fun n ↦ ?_)
      · rw [← hinner1 n, ← ContinuousLinearMap.adjoint_inner_right, blockOp_adjoint_one]
        calc
          ‖⟪x n, blockOp a (1 : unitary (H →L[ℂ] H)) (y' n)⟫_ℂ‖
            ≤ ‖x n‖ * ‖blockOp a (1 : unitary (H →L[ℂ] H)) (y' n)‖ := norm_inner_le_norm _ _
          _ = ‖blockOp a (1 : unitary (H →L[ℂ] H)) (y' n)‖ := by rw [hx n, one_mul]
      · have hle := (blockOp a (1 : unitary (H →L[ℂ] H))).le_opNorm (y' n)
        rw [hy' n, mul_one, norm_blockOp ha 1] at hle
        exact hle
    obtain ⟨hx_diff, hx_coeff⟩ := normingSeq_blockOp_one_concentration ha ha0 hx hM_norm_lim
    obtain ⟨hy_diff, hy_coeff⟩ := normingSeq_blockOp_one_concentration ha ha0 hy' hM_norm_lim_y
    obtain ⟨μ₀, φ, hφ_mono, _, hφ_lim⟩ := exists_subseq_tendsto_unit hx_coeff
    obtain ⟨σ₀, ψ, hψ_mono, _, hψ_lim⟩ :=
      exists_subseq_tendsto_unit (hy_coeff.comp hφ_mono.tendsto_atTop)
    let η : ℕ → ℕ := φ ∘ ψ
    have hη_tendsto : Tendsto η atTop atTop :=
      hφ_mono.tendsto_atTop.comp hψ_mono.tendsto_atTop
    have hx_sub : Tendsto (fun m ↦ x (η m)) atTop (𝓝 (μ₀ • eigVecPos a)) := by
      have h1 : Tendsto (fun m ↦ x (η m) - ⟪eigVecPos a, x (η m)⟫_ℂ • eigVecPos a) atTop (𝓝 0) :=
        hx_diff.comp hη_tendsto
      have h2 : Tendsto (fun m ↦ ⟪eigVecPos a, x (η m)⟫_ℂ • eigVecPos a) atTop
          (𝓝 (μ₀ • eigVecPos a)) :=
        (hφ_lim.comp hψ_mono.tendsto_atTop).smul_const (eigVecPos a)
      simpa using h1.add h2
    have hy'_sub : Tendsto (fun m ↦ y' (η m)) atTop (𝓝 (σ₀ • eigVecPos a)) := by
      have h1 : Tendsto (fun m ↦ y' (η m) - ⟪eigVecPos a, y' (η m)⟫_ℂ • eigVecPos a) atTop (𝓝 0) :=
        hy_diff.comp hη_tendsto
      have h2 : Tendsto (fun m ↦ ⟪eigVecPos a, y' (η m)⟫_ℂ • eigVecPos a) atTop
          (𝓝 (σ₀ • eigVecPos a)) :=
        hψ_lim.smul_const (eigVecPos a)
      simpa using h1.add h2
    have hy_sub : Tendsto (fun m ↦ y (η m)) atTop (𝓝 (σ₀ • blockOp 0 U (eigVecPos a))) := by
      have h := ((blockOp 0 U).continuous.tendsto (σ₀ • eigVecPos a)).comp hy'_sub
      simpa only [Function.comp_def, hUy', map_smul] using h
    have hM_sub : Tendsto (fun m ↦ ⟪blockOp a U (x (η m)), y (η m)⟫_ℂ) atTop
        (𝓝 (⟪blockOp a U (μ₀ • eigVecPos a), σ₀ • blockOp 0 U (eigVecPos a)⟫_ℂ)) :=
      (((blockOp a U).continuous.tendsto _).comp hx_sub).inner hy_sub
    have hM_eq : ⟪blockOp a U (μ₀ • eigVecPos a), σ₀ • blockOp 0 U (eigVecPos a)⟫_ℂ =
        (1 + ‖a‖ : ℂ) := by
      have h1 := tendsto_nhds_unique hM_sub (hlimM.comp hη_tendsto)
      rw [hnormM, Complex.ofReal_add, Complex.ofReal_one] at h1
      exact h1
    have hprod_one : starRingEnd ℂ μ₀ * σ₀ = 1 := by
      have hconj_1a : starRingEnd ℂ (1 + (‖a‖ : ℂ)) = 1 + (‖a‖ : ℂ) := by simp
      rw [map_smul, hblock_w₀, inner_smul_left, inner_smul_right, inner_smul_left, hconj_1a,
        inner_self_eq_norm_sq_to_K, blockOp_zero_norm_apply, norm_eigVecPos ha0] at hM_eq
      push_cast at hM_eq
      have h2 : (1 + ‖a‖ : ℂ) * (starRingEnd ℂ μ₀ * σ₀) = (1 + ‖a‖ : ℂ) * 1 := by
        linear_combination hM_eq
      exact mul_left_cancel₀ h1aC h2
    have hA_sub : Tendsto (fun m ↦ ⟪A (x (η m)), y (η m)⟫_ℂ) atTop
        (𝓝 (⟪A (μ₀ • eigVecPos a), σ₀ • blockOp 0 U (eigVecPos a)⟫_ℂ)) :=
      ((A.continuous.tendsto _).comp hx_sub).inner hy_sub
    have hA_eq : ⟪A (μ₀ • eigVecPos a), σ₀ • blockOp 0 U (eigVecPos a)⟫_ℂ = μ :=
      tendsto_nhds_unique hA_sub (hlimA.comp hη_tendsto)
    rw [map_smul, inner_smul_left, inner_smul_right] at hA_eq
    have hA_eq' : (starRingEnd ℂ μ₀ * σ₀) *
        ⟪A (eigVecPos a), blockOp 0 U (eigVecPos a)⟫_ℂ = μ := by
      linear_combination hA_eq
    rw [hprod_one, one_mul] at hA_eq'
    exact hA_eq'.symm
  · rintro rfl
    refine ⟨fun _ ↦ eigVecPos a, fun _ ↦ blockOp 0 U (eigVecPos a),
      fun _ ↦ norm_eigVecPos ha0, fun _ ↦ ?_, ?_, ?_⟩
    · rw [blockOp_zero_norm_apply, norm_eigVecPos ha0]
    · have hconst : (fun _ : ℕ ↦ ⟪blockOp a U (eigVecPos a), blockOp 0 U (eigVecPos a)⟫_ℂ) =
          fun _ ↦ ((‖blockOp a U‖ : ℂ)) := by
        ext _
        rw [hblock_w₀, inner_smul_left, inner_self_eq_norm_sq_to_K, blockOp_zero_norm_apply,
          norm_eigVecPos ha0, hnormM]
        simp [Complex.conj_ofReal]
      rw [hconst]
      exact tendsto_const_nhds
    · exact tendsto_const_nhds

/-- **Theorem 1.1 (Sufficiency)**: Every non-rotation block operator $M_{\phi_{a, U}} \in
M(\mathcal{H})$ ($a \neq 0$) is a smooth point of $\mathcal{B}(\mathcal{H} \oplus \mathbb{C})$. -/
theorem isSmoothPoint_of_mem_autBlockSet_of_not_isPureRotation
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : WithLp 2 (H × ℂ) →L[ℂ] WithLp 2 (H × ℂ)}
    (hM : M ∈ autBlockSet H) (hrot : ¬ IsPureRotation M) :
    IsSmoothPoint M := by
  rw [mem_autBlockSet_iff] at hM
  rcases hM with ⟨a, ha, U, rfl⟩
  have ha0 : a ≠ 0 := fun h ↦ hrot (isPureRotation_iff.mpr ⟨U, h ▸ rfl⟩)
  have hnormM : ‖blockOp a U‖ = 1 + ‖a‖ := norm_blockOp ha U
  have hM0 : blockOp a U ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnormM
    linarith [norm_nonneg a]
  rw [isSmoothPoint_iff_subsingleton_innerLimits hM0]
  intro A
  rw [innerLimitSet_blockOp_eq ha ha0 U A]
  exact Set.subsingleton_singleton

/-- **Theorem 1.1**: When $\mathcal{H}$ is nontrivial, an element
$M \in M(\mathcal{H})$ is a smooth point of $\mathcal{B}(\mathcal{H} \oplus \mathbb{C})$ if and
only if $M$ is not a pure rotation. -/
theorem isSmoothPoint_iff_not_isPureRotation_of_mem_autBlockSet
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    {M : WithLp 2 (H × ℂ) →L[ℂ] WithLp 2 (H × ℂ)} (hM : M ∈ autBlockSet H) :
    IsSmoothPoint M ↔ ¬ IsPureRotation M :=
  ⟨fun hs hrot ↦ isPureRotation_not_isSmoothPoint hrot hs,
    isSmoothPoint_of_mem_autBlockSet_of_not_isPureRotation hM⟩

end Theorem11

section Theorem12

private lemma inner_eq_neg_one_iff_eq_neg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ⟪x, y⟫_ℂ = -1 ↔ x = -y := by
  constructor
  · intro hin
    have hsq : ‖x + y‖ ^ 2 = 0 := by
      have h := norm_add_sq (𝕜 := ℂ) x y
      rw [hx, hy, hin] at h
      simp at h
      linarith
    have h0 : x + y = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    exact eq_neg_of_add_eq_zero_left h0
  · rintro rfl
    rw [inner_neg_left, inner_self_eq_norm_sq_to_K, hy]
    simp

private lemma inner_blockOp_unit_vec_eq_zero_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    {a b : H} (ha0 : a ≠ 0) (hb : b ∈ Metric.ball (0 : H) 1)
    (U V : unitary (H →L[ℂ] H)) :
    ⟪blockOp a U (WithLp.toLp 2 (unitDir a, (-1 : ℂ))),
      blockOp b V (WithLp.toLp 2 (unitDir a, (-1 : ℂ)))⟫_ℂ = 0 ↔
      mobiusMap a U (-unitDir a) = -(mobiusMap b V (-unitDir a)) := by
  have hu : ‖unitDir a‖ = 1 := norm_unitDir ha0
  have h1a : (1 : ℂ) + (‖a‖ : ℂ) ≠ 0 := by
    exact_mod_cast (by linarith [norm_nonneg a] : (1 : ℝ) + ‖a‖ ≠ 0)
  have hden : 1 + ⟪b, unitDir a⟫_ℂ ≠ 0 := by
    have h1 : 1 - ⟪b, -unitDir a⟫_ℂ ≠ 0 := one_sub_inner_ne_zero hb (by rw [norm_neg, hu])
    rwa [inner_neg_right, sub_neg_eq_add] at h1
  have hz₁ : ‖mobiusMap a U (-unitDir a)‖ = 1 := by
    have hneg_unit : -unitDir a = -((‖a‖ : ℂ)⁻¹) • a := (neg_smul _ _).symm
    rw [mobiusMap_unitary_left, unitary_norm_apply, hneg_unit, mobiusMap_neg_div_norm ha0,
      ← hneg_unit, norm_neg]
    exact hu
  have hz₂ : ‖mobiusMap b V (-unitDir a)‖ = 1 :=
    mobiusMap_norm_eq_one hb V (by rw [norm_neg, hu])
  have hself : blockOp a U (WithLp.toLp 2 (unitDir a, (-1 : ℂ))) =
      -((1 + ‖a‖ : ℂ)) • WithLp.toLp 2 (mobiusMap a U (-unitDir a), (1 : ℂ)) := by
    dsimp only [unitDir]
    rw [← neg_smul]
    exact blockOp_apply_unit_vec_self ha0 U
  have hother : blockOp b V (WithLp.toLp 2 (unitDir a, (-1 : ℂ))) =
      -(1 + ⟪b, unitDir a⟫_ℂ) • WithLp.toLp 2 (mobiusMap b V (-unitDir a), (1 : ℂ)) := by
    dsimp only [unitDir]
    rw [← neg_smul]
    exact blockOp_apply_unit_vec_other ha0 hb V
  have h1a_conj : starRingEnd ℂ (1 + (‖a‖ : ℂ)) ≠ 0 := by simp [h1a]
  rw [hself, hother, inner_smul_left, inner_smul_right, WithLp.prod_inner_apply]
  simp only [RCLike.inner_apply, map_one, mul_one, map_neg, neg_mul, mul_neg, neg_neg]
  rw [mul_eq_zero, mul_eq_zero]
  simp only [h1a_conj, hden, false_or, add_eq_zero_iff_eq_neg,
    inner_eq_neg_one_iff_eq_neg hz₁ hz₂]

/-- **Theorem 1.2**: For $a, b \in B$ with $a \neq 0$ and unitaries $U, V$,
$M_{\phi_{a, U}} \perp_B M_{\phi_{b, V}}$ in $\mathcal{B}(\mathcal{H} \oplus \mathbb{C})$ if and
only if $\phi_{a, U}(-\|a\|^{-1} a) = -\phi_{b, V}(-\|a\|^{-1} a)$. -/
theorem birkhoffOrth_blockOp_iff
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {a b : H} (ha : a ∈ Metric.ball (0 : H) 1) (ha0 : a ≠ 0) (hb : b ∈ Metric.ball (0 : H) 1)
    (U V : unitary (H →L[ℂ] H)) :
    BirkhoffOrth (blockOp a U) (blockOp b V) ↔
      mobiusMap a U (-((‖a‖ : ℂ)⁻¹) • a) = -(mobiusMap b V (-((‖a‖ : ℂ)⁻¹) • a)) := by
  have hnormM : ‖blockOp a U‖ = 1 + ‖a‖ := norm_blockOp ha U
  have h1a_pos : 0 < 1 + ‖a‖ := by linarith [norm_nonneg a]
  have h1aC : (1 + ‖a‖ : ℂ) ≠ 0 := by exact_mod_cast h1a_pos.ne'
  have hM0 : blockOp a U ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnormM
    linarith
  have hvec_eq : -((‖a‖ : ℂ)⁻¹) • a = -unitDir a := by simp [unitDir, neg_smul]
  rw [hvec_eq, ← inner_blockOp_unit_vec_eq_zero_iff ha0 hb U V,
    birkhoffOrth_iff_exists_normingSeq_of_ne_zero hM0]
  have hblock_w₀ : blockOp a U (eigVecPos a) =
      ((1 + ‖a‖ : ℂ)) • blockOp 0 U (eigVecPos a) := by
    rw [blockOp_unitary_left, ContinuousLinearMap.comp_apply, blockOp_one_eigVecPos ha0, map_smul]
  constructor
  · rintro ⟨x, hx, hinner⟩
    rw [isNormingSeq_iff] at hx
    let y : ℕ → WithLp 2 (H × ℂ) := fun n ↦
      if ‖blockOp a U (x n)‖ = 0 then x n
      else ((‖blockOp a U (x n)‖ : ℂ)⁻¹) • blockOp a U (x n)
    have hy_norm : ∀ n, ‖y n‖ = 1 := by
      intro n
      simp only [y]
      split_ifs with h0
      · exact hx.1 n
      · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
        exact inv_mul_cancel₀ h0
    have hev_nz : ∀ᶠ n in atTop, ‖blockOp a U (x n)‖ ≠ 0 := by
      filter_upwards [hx.2.eventually (lt_mem_nhds (by linarith : (0 : ℝ) < ‖blockOp a U‖))]
        with n hn
      exact hn.ne'
    have hlimM : Tendsto (fun n ↦ ⟪blockOp a U (x n), y n⟫_ℂ) atTop (𝓝 (‖blockOp a U‖ : ℂ)) := by
      have h1 : Tendsto (fun n ↦ (‖blockOp a U (x n)‖ : ℂ)) atTop (𝓝 (‖blockOp a U‖ : ℂ)) :=
        Complex.continuous_ofReal.continuousAt.tendsto.comp hx.2
      refine h1.congr' ?_
      filter_upwards [hev_nz] with n hn
      have hnC : (‖blockOp a U (x n)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn
      simp only [y, hn, ↓reduceIte, inner_smul_right, inner_self_eq_norm_sq_to_K,
        RCLike.ofReal_eq_complex_ofReal]
      field_simp
    have hlimN : Tendsto (fun n ↦ ⟪blockOp b V (x n), y n⟫_ℂ) atTop (𝓝 0) := by
      have hprod : Tendsto
          (fun n ↦ ((‖blockOp a U (x n)‖ : ℂ)⁻¹) *
            starRingEnd ℂ ⟪blockOp a U (x n), blockOp b V (x n)⟫_ℂ)
          atTop (𝓝 (((‖blockOp a U‖ : ℂ)⁻¹) * starRingEnd ℂ 0)) := by
        have hinv : Tendsto (fun n ↦ ((‖blockOp a U (x n)‖ : ℂ)⁻¹)) atTop
            (𝓝 ((‖blockOp a U‖ : ℂ)⁻¹)) :=
          ((Complex.continuous_ofReal.continuousAt.tendsto.comp hx.2).inv₀
            (by rw [hnormM, Complex.ofReal_add, Complex.ofReal_one]; exact h1aC))
        exact hinv.mul ((Complex.continuous_conj.tendsto 0).comp hinner)
      simp only [map_zero, mul_zero] at hprod
      refine hprod.congr' ?_
      filter_upwards [hev_nz] with n hn
      simp only [y, hn, ↓reduceIte, inner_smul_right, inner_conj_symm]
    have hzero_mem : (0 : ℂ) ∈ innerLimitSet (blockOp a U) (blockOp b V) :=
      (mem_innerLimitSet_iff).mpr ⟨x, y, hx.1, hy_norm, hlimM, hlimN⟩
    rw [innerLimitSet_blockOp_eq ha ha0 U (blockOp b V), Set.mem_singleton_iff] at hzero_mem
    change (0 : ℂ) = (1 / 2 : ℂ) *
      ⟪blockOp b V (WithLp.toLp 2 (unitDir a, (-1 : ℂ))),
        blockOp 0 U (WithLp.toLp 2 (unitDir a, (-1 : ℂ)))⟫_ℂ at hzero_mem
    have h2_eq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hinv2 : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (1 / 2 : ℂ) := by
      rw [one_div, ← mul_inv, h2_eq]
    have hrel : ⟪blockOp b V (eigVecPos a), blockOp a U (eigVecPos a)⟫_ℂ =
        (1 + ‖a‖ : ℂ) * ((1 / 2 : ℂ) *
          ⟪blockOp b V (WithLp.toLp 2 (unitDir a, (-1 : ℂ))),
            blockOp 0 U (WithLp.toLp 2 (unitDir a, (-1 : ℂ)))⟫_ℂ) := by
      rw [hblock_w₀, inner_smul_right]
      simp only [eigVecPos, map_smul, inner_smul_left, inner_smul_right,
        Complex.conj_inv, Complex.conj_ofReal]
      calc
        (1 + ‖a‖ : ℂ) * (((Real.sqrt 2 : ℂ)⁻¹) * (((Real.sqrt 2 : ℂ)⁻¹) *
            ⟪blockOp b V (WithLp.toLp 2 (unitDir a, (-1 : ℂ))),
              blockOp 0 U (WithLp.toLp 2 (unitDir a, (-1 : ℂ)))⟫_ℂ))
          = (1 + ‖a‖ : ℂ) * ((((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹)) *
              ⟪blockOp b V (WithLp.toLp 2 (unitDir a, (-1 : ℂ))),
                blockOp 0 U (WithLp.toLp 2 (unitDir a, (-1 : ℂ)))⟫_ℂ) := by ring
        _ = (1 + ‖a‖ : ℂ) * ((1 / 2 : ℂ) *
              ⟪blockOp b V (WithLp.toLp 2 (unitDir a, (-1 : ℂ))),
                blockOp 0 U (WithLp.toLp 2 (unitDir a, (-1 : ℂ)))⟫_ℂ) := by rw [hinv2]
    rw [← hzero_mem, mul_zero] at hrel
    have hconj0 : ⟪blockOp a U (eigVecPos a), blockOp b V (eigVecPos a)⟫_ℂ = 0 := by
      rw [← inner_conj_symm, hrel, map_zero]
    simp only [eigVecPos, map_smul, inner_smul_left, inner_smul_right,
      Complex.conj_inv, Complex.conj_ofReal, ← mul_assoc, hinv2, mul_eq_zero] at hconj0
    rcases hconj0 with hhalf | hres
    · norm_num at hhalf
    · exact hres
  · intro hin
    refine ⟨fun _ ↦ eigVecPos a, ?_, ?_⟩
    · rw [isNormingSeq_iff]
      refine ⟨fun _ ↦ norm_eigVecPos ha0, ?_⟩
      have hconst : (fun _ : ℕ ↦ ‖blockOp a U (eigVecPos a)‖) = fun _ ↦ ‖blockOp a U‖ := by
        ext _
        rw [hblock_w₀, norm_smul, blockOp_zero_norm_apply, norm_eigVecPos ha0, mul_one, hnormM]
        exact_mod_cast Real.norm_of_nonneg (le_of_lt h1a_pos)
      rw [hconst]
      exact tendsto_const_nhds
    · have hconst : (fun _ : ℕ ↦ ⟪blockOp a U (eigVecPos a), blockOp b V (eigVecPos a)⟫_ℂ) =
          fun _ ↦ 0 := by
        ext _
        simp only [eigVecPos, map_smul, inner_smul_left, inner_smul_right, hin, mul_zero]
      rw [hconst]
      exact tendsto_const_nhds

/-- **Corollary 3.2**: For $a, b \in B$ with $a \neq 0$ and unitaries
$U, V$, $M_{\phi_{a, U}} \perp_B M_{\phi_{b, V}}$ if and only if
$U(-\|a\|^{-1} a) = -V(\phi_{b, I}(-\|a\|^{-1} a))$. -/
theorem birkhoffOrth_blockOp_iff_unitary
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {a b : H} (ha : a ∈ Metric.ball (0 : H) 1) (ha0 : a ≠ 0) (hb : b ∈ Metric.ball (0 : H) 1)
    (U V : unitary (H →L[ℂ] H)) :
    BirkhoffOrth (blockOp a U) (blockOp b V) ↔
      (U : H →L[ℂ] H) (-((‖a‖ : ℂ)⁻¹) • a) =
        -((V : H →L[ℂ] H) (mobiusMap b 1 (-((‖a‖ : ℂ)⁻¹) • a))) := by
  rw [birkhoffOrth_blockOp_iff ha ha0 hb U V, mobiusMap_unitary_left a U,
    mobiusMap_unitary_left b V, mobiusMap_neg_div_norm ha0]

/-- **Corollary 3.3**: For every $a \in B \setminus \{0\}$ and unitary $U$,
$M_{\phi_{a, U}} \perp_B M_{\phi_{a, -U}}$. -/
theorem birkhoffOrth_blockOp_neg_unitary
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {a : H} (ha : a ∈ Metric.ball (0 : H) 1) (ha0 : a ≠ 0) (U : unitary (H →L[ℂ] H)) :
    BirkhoffOrth (blockOp a U) (blockOp a (-U)) := by
  rw [birkhoffOrth_blockOp_iff_unitary ha ha0 ha U (-U), mobiusMap_neg_div_norm ha0]
  have hneg : ((-U : unitary (H →L[ℂ] H)) : H →L[ℂ] H) = -(U : H →L[ℂ] H) := rfl
  rw [hneg]
  simp

end Theorem12

end Papers.arxiv_2606_18736
