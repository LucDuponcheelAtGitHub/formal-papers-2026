module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trajan Murphy, "Karhunen Loève Expansions
   of Hilbert Space-Valued Random Elements", arXiv:2604.12042 (v1),
   https://arxiv.org/abs/2604.12042. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.L2Space
public import PaperLib.Analysis.OperatorIdeal.MultilinearHilbertSchmidt
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

import Papers.arxiv_2604_12042.BochnerExpectation
import TauCeti.Analysis.InnerProductSpace.Parseval

/-!
# Hilbert–Schmidt Operators and the Isometric Embedding of $L^2(\Omega, \mathcal{H})$

Formalizes Section 2.3 of Trajan Murphy's *Karhunen Loève Expansions of Hilbert Space-Valued
Random Elements* (`arXiv:2604.12042v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2604_12042.hsSubmodule`,
  `Papers.arxiv_2604_12042.hsSubmodule_eq_finiteSubmodule`: the Hilbert–Schmidt subspace of
  bounded operators and its coincidence with the TauCeti Hilbert–Schmidt ideal.
- `Papers.arxiv_2604_12042.hs_approx_finset_sum_rankOne`,
  `Papers.arxiv_2604_12042.hs_isCompactOperator`,
  `Papers.arxiv_2604_12042.hsSubmodule_le_compactOperator`: explicit finite-rank operator-norm
  approximation and compactness of Hilbert–Schmidt operators.
- `Papers.arxiv_2604_12042.exists_svd_tsum_norm_sq_eq`,
  `Papers.arxiv_2604_12042.hsEnergy_independent_of_hilbertBasis`,
  `Papers.arxiv_2604_12042.sq_hilbertSchmidtNorm_eq_tsum_singularValue_sq`: basis independence
  of Hilbert–Schmidt energy via the SVD and Tonelli, and equality with the squared singular-value
  sum.
- `Papers.arxiv_2604_12042.hsInner_eq_tsum`,
  `Papers.arxiv_2604_12042.hsInner_self_eq_sq_norm`,
  `Papers.arxiv_2604_12042.completeSpace_hilbertSchmidtOp`: Hilbert-space properties on
  `TauCeti.HilbertSchmidtOp ℝ H G`.
- `Papers.arxiv_2604_12042.inducedCLM`,
  `Papers.arxiv_2604_12042.inducedCLM_isHilbertSchmidt`,
  `Papers.arxiv_2604_12042.hilbertSchmidtNorm_inducedCLM`: the induced Hilbert–Schmidt
  operator $H_v : \mathcal{H} \to L^2(\Omega)$ for $v \in L^2(\Omega, \mathcal{H})$.
- `Papers.arxiv_2604_12042.inducedOp`, `Papers.arxiv_2604_12042.norm_inducedOp`,
  `Papers.arxiv_2604_12042.inner_inducedOp`,
  `Papers.arxiv_2604_12042.sq_norm_eq_tsum_singularValue_sq`: isometric embedding
  $L^2(\Omega, \mathcal{H}) \to_{\ell i} \mathrm{HS}(\mathcal{H}, L^2(\Omega))$ and singular
  value norm formula.

## Source correspondence

- `H-valued_functions/Hilbert_Schmidt__Operators.tex`:
  - Theorem 2.2 (compactness of Hilbert–Schmidt operators, lines 15–17): `hsSubmodule`,
    `hs_approx_finset_sum_rankOne`, `hs_isCompactOperator`, `hsSubmodule_le_compactOperator`
  - Lemma 2.1 (basis-independence of HS norm, lines 39–41): `exists_svd_tsum_norm_sq_eq`,
    `hsEnergy_independent_of_hilbertBasis`
  - Corollary 2.1 (lines 82–84): `sq_hilbertSchmidtNorm_eq_tsum_singularValue_sq`
  - Proposition 2.1 (properties of the HS inner product, lines 89–102): `hsInner_eq_tsum`,
    `hsInner_self_eq_sq_norm`, `completeSpace_hilbertSchmidtOp`
  - Theorem 2.3 (induced HS operator $H_v$, lines 150–152): `inducedCLM`, `coeFn_inducedCLM`,
    `inducedCLM_isHilbertSchmidt`, `hilbertSchmidtNorm_inducedCLM`
  - Corollary 2.2 (Bochner norm equals HS norm equals $\sum \sigma_n^2$, lines 174–176):
    `inducedOp`, `norm_inducedOp`, `inner_inducedOp`, `sq_norm_eq_tsum_singularValue_sq`
-/

public section

open Filter MeasureTheory TopologicalSpace
open scoped ENNReal InnerProductSpace MeasureTheory Topology

namespace Papers.arxiv_2604_12042

section CompactnessAndBasisIndependence

universe u v

variable {H : Type u} {G : Type v}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

variable (H G) in
/-- The real vector subspace $\mathrm{HS}(\mathcal{H}, \mathcal{G}) \subseteq
\mathcal{B}(\mathcal{H}, \mathcal{G})$ of Hilbert–Schmidt operators. -/
def hsSubmodule : Submodule ℝ (H →L[ℝ] G) where
  carrier := {T | T.IsHilbertSchmidt}
  add_mem' hS hT := hS.add hT
  zero_mem' := ContinuousLinearMap.isHilbertSchmidt_zero
  smul_mem' c _ hT := hT.smul c

/-- Underlying set of `hsSubmodule`. -/
theorem coe_hsSubmodule :
    (hsSubmodule H G : Set (H →L[ℝ] G)) = {T | T.IsHilbertSchmidt} := by
  rfl

/-- Membership characterization for `hsSubmodule`. -/
@[simp, grind =]
theorem mem_hsSubmodule_iff {T : H →L[ℝ] G} :
    T ∈ hsSubmodule H G ↔ T.IsHilbertSchmidt := Iff.rfl

/-- For complete target spaces, `hsSubmodule H G` coincides with the finite-gauge ideal of
`TauCeti.OperatorIdealFamily.hilbertSchmidt ℝ`. -/
theorem hsSubmodule_eq_finiteSubmodule [CompleteSpace G] :
    hsSubmodule H G =
      ((TauCeti.OperatorIdealFamily.hilbertSchmidt ℝ).operatorGauge H G).finiteSubmodule := by
  ext T
  rw [mem_hsSubmodule_iff, ContinuousLinearMap.isHilbertSchmidt_iff]
  exact (TauCeti.OperatorIdealFamily.mem_finiteSubmodule_hilbertSchmidt_iff T
    (exists_hilbertBasis ℝ H).choose_spec.choose).symm

/-- Explicit finite-rank operator-norm approximation of a Hilbert–Schmidt operator: for any
Hilbert basis $b$ of $\mathcal{H}$ and $\varepsilon > 0$, there exists a finite index set $s$
such that $\|T - \sum_{i \in s} \langle b_i, \cdot \rangle T(b_i)\| \le \varepsilon$. -/
theorem hs_approx_finset_sum_rankOne {ι : Type*}
    {T : H →L[ℝ] G} (hT : T.IsHilbertSchmidt) (b : HilbertBasis ι ℝ H)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset ι, ‖T - ∑ i ∈ s, (innerSL ℝ (b i)).smulRight (T (b i))‖ ≤ ε := by
  classical
  have hsum_sq : Summable fun i ↦ ‖T (b i)‖ ^ 2 := hT.summable_norm_sq_apply b
  obtain ⟨s, hs⟩ := Metric.tendsto_atTop.1 hsum_sq.hasSum (ε ^ 2) (sq_pos_of_pos hε)
  let sc : Set ι := (s : Set ι)ᶜ
  have htail_le : ∑' i : ↥sc, ‖T (b i.1)‖ ^ 2 ≤ ε ^ 2 := by
    have hsplit : (∑ i ∈ s, ‖T (b i)‖ ^ 2) + ∑' i : ↥sc, ‖T (b i.1)‖ ^ 2 =
        ∑' i, ‖T (b i)‖ ^ 2 := hsum_sq.sum_add_tsum_compl (s := s)
    have hdist := hs s le_rfl
    rw [Real.dist_eq, abs_lt] at hdist
    linarith
  refine ⟨s, ContinuousLinearMap.opNorm_le_bound _ hε.le fun x ↦ ?_⟩
  let y : H := x - ∑ i ∈ s, ⟪b i, x⟫_ℝ • b i
  have happly : (T - ∑ i ∈ s, (innerSL ℝ (b i)).smulRight (T (b i))) x = T y := by
    simp only [y, FunLike.coe_sub, Pi.sub_apply, FunLike.coe_sum,
      Finset.sum_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, map_sub,
      map_sum, map_smul]
  have hy_coord : ∀ i, ⟪b i, y⟫_ℝ = if i ∈ s then 0 else ⟪b i, x⟫_ℝ := fun i ↦ by
    rw [inner_sub_right]
    split_ifs with hi
    · rw [b.orthonormal.inner_right_sum _ hi, sub_self]
    · rw [inner_sum, Finset.sum_eq_zero fun j hj ↦ ?_, sub_zero]
      rw [inner_smul_right, b.orthonormal.inner_eq_zero (ne_of_mem_of_not_mem hj hi).symm,
        mul_zero]
  have hTy_sum : HasSum (fun i : ↥sc ↦ ⟪b i.1, x⟫_ℝ • T (b i.1)) (T y) := by
    have hfull := b.hasSum_inner_smul_apply T y
    have hsupp : Function.support (fun i ↦ ⟪b i, y⟫_ℝ • T (b i)) ⊆ sc := by
      intro i hi hmem
      exact hi (by simp [hy_coord i, Finset.mem_coe.mp hmem])
    have hsub := (hasSum_subtype_iff_of_support_subset hsupp).2 hfull
    refine hsub.congr_fun fun i ↦ ?_
    have hnot : i.1 ∉ s := fun hmem ↦ i.2 (Finset.mem_coe.mpr hmem)
    simp [hy_coord i.1, hnot]
  have hx_sub : Summable fun i : ↥sc ↦ ‖⟪b i.1, x⟫_ℝ‖ ^ 2 :=
    (b.summable_norm_sq_inner x).subtype _
  have hT_sub : Summable fun i : ↥sc ↦ ‖T (b i.1)‖ ^ 2 := hsum_sq.subtype _
  have hnorm_sub : Summable fun i : ↥sc ↦ ‖⟪b i.1, x⟫_ℝ • T (b i.1)‖ := by
    refine .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) ((hx_sub.add hT_sub).div_const 2)
    rw [norm_smul]
    nlinarith [sq_nonneg (‖⟪b i.1, x⟫_ℝ‖ - ‖T (b i.1)‖)]
  have hTy_le : ‖T y‖ ≤ ∑' i : ↥sc, ‖⟪b i.1, x⟫_ℝ‖ * ‖T (b i.1)‖ := by
    rw [← hTy_sum.tsum_eq]
    refine (norm_tsum_le_tsum_norm hnorm_sub).trans_eq ?_
    exact tsum_congr fun i ↦ norm_smul _ _
  have hfin_le : ∀ t : Finset ↥sc,
      ∑ i ∈ t, ‖⟪b i.1, x⟫_ℝ‖ * ‖T (b i.1)‖ ≤ ε * ‖x‖ := fun t ↦ by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq t
      (fun i ↦ ‖⟪b i.1, x⟫_ℝ‖) (fun i ↦ ‖T (b i.1)‖)
    have hx_le : ∑ i ∈ t, ‖⟪b i.1, x⟫_ℝ‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      have hmap : ∑ i ∈ t, ‖⟪b i.1, x⟫_ℝ‖ ^ 2 =
          ∑ j ∈ t.map ⟨Subtype.val, Subtype.val_injective⟩, ‖⟪b j, x⟫_ℝ‖ ^ 2 := by
        rw [Finset.sum_map]
        rfl
      rw [hmap]
      exact ((b.summable_norm_sq_inner x).sum_le_tsum _ fun _ _ ↦ sq_nonneg _).trans_eq
        (b.tsum_norm_sq_inner x)
    have hT_le : ∑ i ∈ t, ‖T (b i.1)‖ ^ 2 ≤ ε ^ 2 :=
      (hT_sub.sum_le_tsum t fun _ _ ↦ sq_nonneg _).trans htail_le
    have hsq : (∑ i ∈ t, ‖⟪b i.1, x⟫_ℝ‖ * ‖T (b i.1)‖) ^ 2 ≤ (ε * ‖x‖) ^ 2 := by
      rw [mul_pow, mul_comm (ε ^ 2)]
      exact hcs.trans (mul_le_mul hx_le hT_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (sq_nonneg _))
    exact (pow_le_pow_iff_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity)
      (by positivity) two_ne_zero).mp hsq
  have htsum_le : ∑' i : ↥sc, ‖⟪b i.1, x⟫_ℝ‖ * ‖T (b i.1)‖ ≤ ε * ‖x‖ := by
    have hnorm_sub' : Summable fun i : ↥sc ↦ ‖⟪b i.1, x⟫_ℝ‖ * ‖T (b i.1)‖ := by
      simpa only [norm_smul] using hnorm_sub
    exact le_of_tendsto hnorm_sub'.hasSum (Eventually.of_forall hfin_le)
  rw [happly]
  exact hTy_le.trans htsum_le

/-- Every Hilbert–Schmidt operator into a complete Hilbert space is compact. -/
theorem hs_isCompactOperator [CompleteSpace G] {T : H →L[ℝ] G} (hT : T.IsHilbertSchmidt) :
    IsCompactOperator T := by
  classical
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis ℝ H
  have happrox : ∀ n : ℕ, ∃ s : Finset ι,
      ‖T - ∑ i ∈ s, (innerSL ℝ (b i)).smulRight (T (b i))‖ ≤ ((n : ℝ) + 1)⁻¹ :=
    fun n ↦ hs_approx_finset_sum_rankOne hT b (by positivity)
  choose s hs using happrox
  let F : ℕ → H →L[ℝ] G := fun n ↦ ∑ i ∈ s n, (innerSL ℝ (b i)).smulRight (T (b i))
  have hF_compact : ∀ n, IsCompactOperator (F n) := fun n ↦
    (compactOperator (RingHom.id ℝ) H G).sum_mem fun i _ ↦
      (isCompactOperator_of_locallyCompactSpace_dom (innerSL ℝ (b i))).clm_comp
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (T (b i)))
  have hF_tendsto : Tendsto F atTop (𝓝 T) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [F, norm_sub_rev, one_div] using hs n
  exact isCompactOperator_of_tendsto hF_tendsto (Eventually.of_forall hF_compact)

/-- The Hilbert–Schmidt subspace is contained in the compact operators:
$\mathrm{HS}(\mathcal{H}, \mathcal{G}) \le \mathcal{B}_0(\mathcal{H}, \mathcal{G})$. -/
theorem hsSubmodule_le_compactOperator [CompleteSpace G] :
    hsSubmodule H G ≤ compactOperator (RingHom.id ℝ) H G :=
  fun _ hT ↦ hs_isCompactOperator (mem_hsSubmodule_iff.mp hT)

end CompactnessAndBasisIndependence

section SVDEnergy

universe u v

variable {H : Type u} {G : Type v}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

private lemma svd_hilbertSchmidtEnergy_eq {T : H →L[ℝ] G}
    {ι ι' : Type*} {e : ι → H} {f : ι → G} {σ : ι → ℝ}
    (he : Orthonormal ℝ e) (hf : Orthonormal ℝ f)
    (hsvd : HasSum (fun r ↦ σ r • InnerProductSpace.rankOne ℝ (f r) (e r)) T)
    (b : HilbertBasis ι' ℝ H) :
    T.hilbertSchmidtEnergy b = ∑' r, ENNReal.ofReal (σ r ^ 2) := by
  have hrow (i : ι') : ‖T (b i)‖ₑ ^ 2 = ∑' r, ENNReal.ofReal (σ r ^ 2) * ‖⟪b i, e r⟫_ℝ‖ₑ ^ 2 := by
    have hhas : HasSum (fun r ↦ (σ r * ⟪e r, b i⟫_ℝ) • f r) (T (b i)) := by
      refine (hsvd.map (ContinuousLinearMap.apply ℝ G (b i))
        (ContinuousLinearMap.apply ℝ G (b i)).continuous).congr_fun fun r ↦ ?_
      simp [InnerProductSpace.rankOne_apply, smul_smul]
    have horth : Pairwise fun r s ↦
        ⟪(σ r * ⟪e r, b i⟫_ℝ) • f r, (σ s * ⟪e s, b i⟫_ℝ) • f s⟫_ℝ = 0 := fun r s hrs ↦ by
      simp [inner_smul_left, inner_smul_right, hf.inner_eq_zero hrs]
    have hpyth := TauCeti.hasSum_norm_sq_of_pairwise_inner_eq_zero horth hhas
    have hreal : ‖T (b i)‖ ^ 2 = ∑' r, σ r ^ 2 * ⟪b i, e r⟫_ℝ ^ 2 := by
      rw [← hpyth.tsum_eq]
      refine tsum_congr fun r ↦ ?_
      rw [norm_smul, hf.1 r, mul_one, Real.norm_eq_abs, sq_abs, mul_pow, real_inner_comm]
    have henorm : ‖T (b i)‖ₑ ^ 2 = ENNReal.ofReal (‖T (b i)‖ ^ 2) := by
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    have hsumm : Summable fun r ↦ σ r ^ 2 * ⟪b i, e r⟫_ℝ ^ 2 := by
      refine hpyth.summable.congr fun r ↦ ?_
      rw [norm_smul, hf.1 r, mul_one, Real.norm_eq_abs, sq_abs, mul_pow, real_inner_comm]
    rw [henorm, hreal, ENNReal.ofReal_tsum_of_nonneg (fun r ↦ by positivity) hsumm]
    refine tsum_congr fun r ↦ ?_
    rw [ENNReal.ofReal_mul (sq_nonneg _)]
    have hsq : ‖⟪b i, e r⟫_ℝ‖ₑ ^ 2 = ENNReal.ofReal (⟪b i, e r⟫_ℝ ^ 2) := by
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
    rw [← hsq]
  rw [ContinuousLinearMap.hilbertSchmidtEnergy_def]
  simp_rw [hrow]
  rw [tsum_comm]
  refine tsum_congr fun r ↦ ?_
  rw [ENNReal.tsum_mul_left, b.tsum_enorm_sq_inner (e r), ← ofReal_norm, he.1 r,
    ENNReal.ofReal_one, one_pow, mul_one]

private lemma svd_tsum_norm_sq_eq [CompleteSpace H]
    {T : H →L[ℝ] G} (hT : T.IsHilbertSchmidt)
    {ι ι' : Type*} {e : ι → H} {f : ι → G} {σ : ι → ℝ}
    (he : Orthonormal ℝ e) (hf : Orthonormal ℝ f)
    (hsvd : HasSum (fun r ↦ σ r • InnerProductSpace.rankOne ℝ (f r) (e r)) T)
    (hsumm_σ : Summable fun r ↦ σ r ^ 2) (b : HilbertBasis ι' ℝ H) :
    ∑' i, ‖T (b i)‖ ^ 2 = ∑' r, σ r ^ 2 := by
  have h1 : T.hilbertSchmidtEnergy b = ENNReal.ofReal (∑' i, ‖T (b i)‖ ^ 2) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) (hT.summable_norm_sq_apply b),
      ContinuousLinearMap.hilbertSchmidtEnergy_def]
    refine tsum_congr fun i ↦ ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have h2 : T.hilbertSchmidtEnergy b = ENNReal.ofReal (∑' r, σ r ^ 2) := by
    rw [svd_hilbertSchmidtEnergy_eq he hf hsvd b,
      ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsumm_σ]
  have h3 : (ENNReal.ofReal (∑' i, ‖T (b i)‖ ^ 2)).toReal =
      (ENNReal.ofReal (∑' r, σ r ^ 2)).toReal := congrArg ENNReal.toReal (h1.symm.trans h2)
  rwa [ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ sq_nonneg _),
    ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ sq_nonneg _)] at h3

/-- **SVD and Tonelli formula for Hilbert–Schmidt energy:** a Hilbert–Schmidt operator admits a
singular value decomposition $(e, f, \sigma)$ whose squared singular values are summable and equal
$\sum_{i} \|T(b_i)\|^2$ for every Hilbert basis $b$ of $\mathcal{H}$. -/
theorem exists_svd_tsum_norm_sq_eq.{w} [CompleteSpace H] [CompleteSpace G] {T : H →L[ℝ] G}
    (hT : T.IsHilbertSchmidt) :
    ∃ (ι : Type u) (e : ι → H) (f : ι → G) (σ : ι → ℝ),
      Countable ι ∧ Orthonormal ℝ e ∧ Orthonormal ℝ f ∧ (∀ r, 0 < σ r) ∧
        Tendsto σ cofinite (𝓝 0) ∧
        HasSum (fun r ↦ σ r • InnerProductSpace.rankOne ℝ (f r) (e r)) T ∧
        (∀ n, (T.singularValue n : ℝ) = TauCeti.decreasingRearrangement σ n) ∧
        Summable (fun r ↦ σ r ^ 2) ∧
        ∀ {ι' : Type w} (b : HilbertBasis ι' ℝ H), ∑' i, ‖T (b i)‖ ^ 2 = ∑' r, σ r ^ 2 := by
  obtain ⟨ι, e, f, σ, hcnt, he, hf, hσpos, hσtend, hsvd0, hsv⟩ :=
    (hs_isCompactOperator hT).exists_orthonormal_hasSum_rankOne
  have hsvd : HasSum (fun r ↦ σ r • InnerProductSpace.rankOne ℝ (f r) (e r)) T :=
    hsvd0.congr_fun fun r ↦ by simp
  obtain ⟨_, b₀, -⟩ := exists_hilbertBasis ℝ H
  have hfin : ∑' r, ENNReal.ofReal (σ r ^ 2) ≠ ∞ := by
    rw [← svd_hilbertSchmidtEnergy_eq he hf hsvd b₀]
    exact hT.hilbertSchmidtEnergy_ne_top b₀
  have hsumm_σ : Summable fun r ↦ σ r ^ 2 := by
    have hne : ∑' r, ‖σ r ^ 2‖ₑ ≠ ∞ := by
      refine ne_of_eq_of_ne (tsum_congr fun r ↦ ?_) hfin
      rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _)]
    exact (tsum_eNorm_ne_top_iff_summable_norm.mp hne).of_norm
  exact ⟨ι, e, f, σ, hcnt, he, hf, hσpos, hσtend, hsvd, hsv, hsumm_σ,
    fun b ↦ svd_tsum_norm_sq_eq hT he hf hsvd hsumm_σ b⟩

/-- **Basis independence of the Hilbert–Schmidt energy:** for any two Hilbert bases $b_1, b_2$ of
$\mathcal{H}$, $\sum_i \|T(b_{1,i})\|^2 = \sum_j \|T(b_{2,j})\|^2$. -/
theorem hsEnergy_independent_of_hilbertBasis [CompleteSpace H] [CompleteSpace G] {ι₁ ι₂ : Type*}
    {T : H →L[ℝ] G} (hT : T.IsHilbertSchmidt)
    (b₁ : HilbertBasis ι₁ ℝ H) (b₂ : HilbertBasis ι₂ ℝ H) :
    ∑' i, ‖T (b₁ i)‖ ^ 2 = ∑' j, ‖T (b₂ j)‖ ^ 2 := by
  obtain ⟨ι, e, f, σ, _, he, hf, _, _, hsvd, _, hsumm_σ, _⟩ :=
    exists_svd_tsum_norm_sq_eq.{u, v, 0} hT
  exact (svd_tsum_norm_sq_eq hT he hf hsvd hsumm_σ b₁).trans
    (svd_tsum_norm_sq_eq hT he hf hsvd hsumm_σ b₂).symm

/-- For $T \in \mathrm{HS}(\mathcal{H}, \mathcal{G})$, the squared singular values of $T$ are
summable and $\|T\|_{\mathrm{HS}}^2$ equals their sum. -/
theorem sq_hilbertSchmidtNorm_eq_tsum_singularValue_sq [CompleteSpace H]
    {T : H →L[ℝ] G} (hT : T.IsHilbertSchmidt) :
    Summable (fun n ↦ (T.singularValue n : ℝ) ^ 2) ∧
      T.hilbertSchmidtNorm ^ 2 = ∑' n, (T.singularValue n : ℝ) ^ 2 := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis ℝ H
  exact ⟨(T.hilbertSchmidtEnergy_ne_top_iff_summable_singularValue_sq b).mp
    (hT.hilbertSchmidtEnergy_ne_top b), T.sq_hilbertSchmidtNorm_eq_tsum_singularValue_sq⟩

end SVDEnergy

section HilbertSchmidtInnerProduct

variable {H G : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

/-- Series expansion of the inner product on `TauCeti.HilbertSchmidtOp ℝ H G` in any Hilbert basis
$b$ of $\mathcal{H}$. -/
theorem hsInner_eq_tsum {ι : Type*} (S T : TauCeti.HilbertSchmidtOp ℝ H G)
    (b : HilbertBasis ι ℝ H) :
    ⟪S, T⟫_ℝ = ∑' i, ⟪S.toContinuousLinearMap (b i), T.toContinuousLinearMap (b i)⟫_ℝ :=
  TauCeti.HilbertSchmidtOp.inner_eq_tsum S T b

/-- The Hilbert–Schmidt inner product generates the squared Hilbert–Schmidt norm:
$\langle T, T \rangle_{\mathrm{HS}} = \|T\|_{\mathrm{HS}}^2$. -/
theorem hsInner_self_eq_sq_norm (T : TauCeti.HilbertSchmidtOp ℝ H G) :
    ⟪T, T⟫_ℝ = T.toContinuousLinearMap.hilbertSchmidtNorm ^ 2 := by
  rw [real_inner_self_eq_norm_sq, TauCeti.HilbertSchmidtOp.norm_eq_hilbertSchmidtNorm]

/-- The Hilbert–Schmidt operator space `TauCeti.HilbertSchmidtOp ℝ H G` is complete. -/
theorem completeSpace_hilbertSchmidtOp :
    CompleteSpace (TauCeti.HilbertSchmidtOp ℝ H G) :=
  inferInstance

end HilbertSchmidtInnerProduct

section InducedOperator

variable {Ω H : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The bounded linear operator $H_v : \mathcal{H} \to_L L^2(\Omega)$ induced by
$v \in L^2(\Omega, \mathcal{H})$ via $(H_v x)(\omega) = \langle v(\omega), x \rangle_{\mathcal{H}}$.
-/
noncomputable def inducedCLM (v : Ω →₂[P] H) : H →L[ℝ] (Ω →₂[P] ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ (innerSL ℝ x).compLp v
      map_add' := fun x y ↦ by
        rw [map_add (innerSL ℝ) x y, ContinuousLinearMap.add_compLp]
      map_smul' := fun c x ↦ by
        simp only [RingHom.id_apply, map_smul, ContinuousLinearMap.smul_compLp] }
    ‖v‖
    fun x ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      refine ((innerSL ℝ x).norm_compLp_le v).trans ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x)
        fun y ↦ norm_inner_le_norm x y) (norm_nonneg v)

/-- Definitional formula for `inducedCLM` evaluated at $x \in \mathcal{H}$. -/
@[simp, grind =]
theorem inducedCLM_apply (v : Ω →₂[P] H) (x : H) :
    inducedCLM v x = (innerSL ℝ x).compLp v := by
  rfl

/-- Pointwise $\mathbb{P}$-a.e. formula
$(H_v x)(\omega) = \langle v(\omega), x \rangle_{\mathcal{H}}$. -/
theorem coeFn_inducedCLM (v : Ω →₂[P] H) (x : H) :
    (inducedCLM v x : Ω → ℝ) =ᵐ[P] fun ω ↦ ⟪v ω, x⟫_ℝ := by
  filter_upwards [(innerSL ℝ x).coeFn_compLp v] with ω hω
  rw [inducedCLM_apply, hω, innerSL_apply_apply, real_inner_comm]

/-- Additivity of $v \mapsto H_v$. -/
theorem inducedCLM_add (u v : Ω →₂[P] H) :
    inducedCLM (u + v) = inducedCLM u + inducedCLM v := by
  ext x
  filter_upwards [coeFn_inducedCLM (u + v) x, Lp.coeFn_add (inducedCLM u x) (inducedCLM v x),
    coeFn_inducedCLM u x, coeFn_inducedCLM v x, Lp.coeFn_add u v] with ω huv hadd hu hv huv'
  rw [add_apply, huv, hadd, Pi.add_apply, hu, hv, huv', Pi.add_apply, inner_add_left]

/-- Real homogeneity of $v \mapsto H_v$. -/
theorem inducedCLM_smul (c : ℝ) (v : Ω →₂[P] H) :
    inducedCLM (c • v) = c • inducedCLM v := by
  ext x
  filter_upwards [coeFn_inducedCLM (c • v) x, Lp.coeFn_smul c (inducedCLM v x),
    coeFn_inducedCLM v x, Lp.coeFn_smul c v] with ω hcv hsmul hv hcv'
  rw [smul_apply, hcv, hsmul, Pi.smul_apply, hv, hcv', Pi.smul_apply,
    inner_smul_left, starRingEnd_apply, star_trivial, smul_eq_mul]

/-- Operator-norm bound $\|H_v\| \le \|v\|_{L^2(\Omega, \mathcal{H})}$. -/
theorem norm_inducedCLM_le (v : Ω →₂[P] H) : ‖inducedCLM v‖ ≤ ‖v‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg v) _

private lemma l2_enorm_sq_eq_lintegral {E : Type*} [NormedAddCommGroup E] (f : Ω →₂[P] E) :
    ‖f‖ₑ ^ 2 = ∫⁻ ω, ‖f ω‖ₑ ^ 2 ∂P := by
  rw [Lp.eNorm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
    (Lp.aestronglyMeasurable f)]
  simp only [ENNReal.toReal_ofNat, one_div]
  rw [← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul, Nat.cast_ofNat,
    inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
  refine lintegral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  exact ENNReal.rpow_two _

private lemma countable_hilbertBasis_of_separableSpace {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [SeparableSpace V]
    {wV : Set V} (bV : HilbertBasis wV ℝ V) : Countable wV := by
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense V
  have hmem : ∀ x : wV, ∃ d ∈ D, d ∈ Metric.ball (bV x) (1 / 2 : ℝ) := fun x ↦ by
    obtain ⟨d, hball, hd⟩ := hD_dense.inter_open_nonempty (Metric.ball (bV x) (1 / 2 : ℝ))
      Metric.isOpen_ball (Metric.nonempty_ball.mpr (by norm_num))
    exact ⟨d, hd, hball⟩
  choose f hfD hfball using hmem
  have hinj : Function.Injective (fun x : wV ↦ (⟨f x, hfD x⟩ : D)) := by
    intro x y hxy
    by_contra hne
    have hdist_orth : dist (bV x) (bV y) = √2 := by
      rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), norm_sub_sq_real, bV.orthonormal.1 x,
        bV.orthonormal.1 y, bV.orthonormal.inner_eq_zero hne]
      norm_num
    have htri : dist (bV x) (bV y) < 1 := by
      have hf_eq : f x = f y := congrArg Subtype.val hxy
      calc dist (bV x) (bV y) ≤ dist (bV x) (f x) + dist (f x) (bV y) := dist_triangle _ _ _
        _ = dist (f x) (bV x) + dist (f y) (bV y) := by rw [dist_comm (bV x) (f x), hf_eq]
        _ < 1 / 2 + 1 / 2 :=
          add_lt_add (Metric.mem_ball.mp (hfball x)) (Metric.mem_ball.mp (hfball y))
        _ = 1 := by norm_num
    rw [hdist_orth] at htri
    have h2 : (2 : ℝ) < 1 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    norm_num at h2
  have : Countable D := hD_cnt.to_subtype
  exact hinj.countable

private lemma inducedCLM_energy_eq_enorm_sq [CompleteSpace H] (v : Ω →₂[P] H) :
    ∃ (wH : Set H) (bH : HilbertBasis wH ℝ H),
      (inducedCLM v).hilbertSchmidtEnergy bH = ‖v‖ₑ ^ 2 := by
  borelize H
  let g : Ω → H := (Lp.aestronglyMeasurable v).mk v
  have hg_sm : StronglyMeasurable g := (Lp.aestronglyMeasurable v).stronglyMeasurable_mk
  have hvg : v =ᵐ[P] g := (Lp.aestronglyMeasurable v).ae_eq_mk
  let V : Submodule ℝ H := (Submodule.span ℝ (Set.range g)).topologicalClosure
  have hV_sep : TopologicalSpace.IsSeparable (V : Set H) :=
    hg_sm.isSeparable_range.span.closure
  have hV_sepSpace : SeparableSpace V := hV_sep.separableSpace
  have hV_closed : IsClosed (V : Set H) := Submodule.isClosed_topologicalClosure _
  have hV_comp : CompleteSpace V := hV_closed.completeSpace_coe
  obtain ⟨wV, bV, hbV_coe⟩ := exists_hilbertBasis ℝ V
  have hcnt_wV : Countable wV := countable_hilbertBasis_of_separableSpace bV
  let sH : Set H := ((↑) : V → H) '' wV
  have hsH_orth : Orthonormal ℝ ((↑) : sH → H) := by
    refine ⟨fun x ↦ ?_, fun x y hxy ↦ ?_⟩
    · obtain ⟨u, hu, hux⟩ := x.2
      have h1 : ‖bV ⟨u, hu⟩‖ = 1 := bV.orthonormal.1 ⟨u, hu⟩
      rw [hbV_coe] at h1
      simpa [← hux] using h1
    · obtain ⟨u, hu, hux⟩ := x.2
      obtain ⟨w, hw, hwy⟩ := y.2
      have hne : (⟨u, hu⟩ : wV) ≠ ⟨w, hw⟩ := by
        intro heq
        apply hxy
        ext
        have huw : (u : H) = (w : H) := congrArg (fun z : wV ↦ (z.1 : H)) heq
        rw [← hux, ← hwy, huw]
      have h0 : ⟪bV ⟨u, hu⟩, bV ⟨w, hw⟩⟫_ℝ = 0 := bV.orthonormal.inner_eq_zero hne
      rw [hbV_coe] at h0
      simpa [← hux, ← hwy] using h0
  obtain ⟨wH, bH, hsH_sub, hbH_coe⟩ := hsH_orth.exists_hilbertBasis_extension
  refine ⟨wH, bH, ?_⟩
  let embed : wV → wH := fun i ↦ ⟨(i.1 : H), hsH_sub ⟨i.1, i.2, rfl⟩⟩
  have hembed_inj : Function.Injective embed := fun i j hij ↦ by
    have hH : ((i.1 : V) : H) = ((j.1 : V) : H) := congrArg (Subtype.val : wH → H) hij
    exact Subtype.ext (Subtype.ext hH)
  have hzero_outside : ∀ x : wH, x ∉ Set.range embed →
      ‖inducedCLM v (bH x)‖ₑ ^ 2 = 0 := by
    intro x hx_not
    have hnot_sH : (x : H) ∉ sH := by
      rintro ⟨u, hu, hux⟩
      exact hx_not ⟨⟨u, hu⟩, Subtype.ext hux⟩
    have horth_bV : ∀ i : wV, ⟪(x : H), ((bV i : V) : H)⟫_ℝ = 0 := by
      intro i
      have hmem : ((bV i : V) : H) ∈ sH := ⟨bV i, hbV_coe ▸ i.2, rfl⟩
      let x_i : wH := ⟨((bV i : V) : H), hsH_sub hmem⟩
      have hne : x ≠ x_i := by
        intro heq
        apply hnot_sH
        rw [heq]
        exact hmem
      have h0 := bH.orthonormal.inner_eq_zero hne
      rwa [hbH_coe] at h0
    have horth_V : ∀ y ∈ V, ⟪(x : H), y⟫_ℝ = 0 := fun y hy ↦ by
      have hsum := ((innerSL ℝ (x : H)).comp V.subtypeL).hasSum (bV.hasSum_repr ⟨y, hy⟩)
      have hzero : HasSum (fun _ : wV ↦ (0 : ℝ)) ⟪(x : H), y⟫_ℝ := by
        simpa only [ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL,
          Submodule.subtype_apply, innerSL_apply_apply, map_smul, horth_bV, smul_zero] using hsum
      exact hzero.unique hasSum_zero
    have hop_zero : inducedCLM v (bH x) = 0 := by
      apply Lp.ext
      filter_upwards [coeFn_inducedCLM v (bH x), hvg, Lp.coeFn_zero ℝ 2 P] with ω hω1 hω2 hω3
      rw [hω1, hω2, hω3, Pi.zero_apply, hbH_coe, real_inner_comm]
      exact horth_V (g ω) (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨ω, rfl⟩))
    simp [hop_zero]
  have hsupp : Function.support (fun x : wH ↦ ‖inducedCLM v (bH x)‖ₑ ^ 2) ⊆ Set.range embed := by
    intro x hx
    by_contra hnot
    exact hx (hzero_outside x hnot)
  rw [ContinuousLinearMap.hilbertSchmidtEnergy_def, ← hembed_inj.tsum_eq hsupp]
  let gV : Ω → V := fun ω ↦
    ⟨g ω, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨ω, rfl⟩)⟩
  have hterm (i : wV) :
      ‖inducedCLM v (bH (embed i))‖ₑ ^ 2 = ∫⁻ ω, ‖⟪bV i, gV ω⟫_ℝ‖ₑ ^ 2 ∂P := by
    rw [l2_enorm_sq_eq_lintegral]
    refine lintegral_congr_ae ?_
    filter_upwards [coeFn_inducedCLM v (bH (embed i)), hvg] with ω hω1 hω2
    rw [hω1, hω2, hbH_coe]
    change ‖⟪g ω, (i.1 : H)⟫_ℝ‖ₑ ^ 2 = ‖⟪bV i, gV ω⟫_ℝ‖ₑ ^ 2
    rw [real_inner_comm]
    congr 2
    rw [hbV_coe]
    rfl
  have hmeas (i : wV) : AEMeasurable (fun ω ↦ ‖⟪bV i, gV ω⟫_ℝ‖ₑ ^ 2) P := by
    have heq : (fun ω ↦ ‖⟪bV i, gV ω⟫_ℝ‖ₑ ^ 2) = fun ω ↦ ‖⟪((bV i : V) : H), g ω⟫_ℝ‖ₑ ^ 2 := rfl
    rw [heq]
    exact (((innerSL ℝ ((bV i : V) : H)).continuous.measurable.comp
      hg_sm.measurable).eNorm.pow_const 2).aemeasurable
  simp_rw [hterm]
  rw [← lintegral_tsum hmeas]
  have hpoint (ω : Ω) : (∑' i : wV, ‖⟪bV i, gV ω⟫_ℝ‖ₑ ^ 2) = ‖g ω‖ₑ ^ 2 := by
    rw [bV.tsum_enorm_sq_inner (gV ω)]
    rfl
  simp_rw [hpoint]
  rw [l2_enorm_sq_eq_lintegral]
  refine lintegral_congr_ae ?_
  filter_upwards [hvg] with ω hω
  rw [hω]

/-- Every $v \in L^2(\Omega, \mathcal{H})$ induces a Hilbert–Schmidt operator
$H_v : \mathcal{H} \to_L L^2(\Omega)$. -/
theorem inducedCLM_isHilbertSchmidt [CompleteSpace H] (v : Ω →₂[P] H) :
    (inducedCLM v).IsHilbertSchmidt := by
  obtain ⟨wH, bH, henergy⟩ := inducedCLM_energy_eq_enorm_sq v
  rw [ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _ bH, henergy]
  exact ENNReal.pow_ne_top eNorm_ne_top

/-- The Hilbert–Schmidt norm of $H_v$ equals the Bochner $L^2$-norm
$\|v\|_{L^2(\Omega, \mathcal{H})}$. -/
theorem hilbertSchmidtNorm_inducedCLM [CompleteSpace H] (v : Ω →₂[P] H) :
    (inducedCLM v).hilbertSchmidtNorm = ‖v‖ := by
  obtain ⟨wH, bH, henergy⟩ := inducedCLM_energy_eq_enorm_sq v
  rw [(inducedCLM v).hilbertSchmidtNorm_eq_sqrt bH, henergy, ENNReal.toReal_pow, toReal_eNorm,
    Real.sqrt_sq (norm_nonneg v)]

end InducedOperator

section InducedIsometry

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The linear isometric embedding $v \mapsto H_v$ from $L^2(\Omega, \mathcal{H})$ into
`TauCeti.HilbertSchmidtOp ℝ H (Ω →₂[P] ℝ)`. -/
noncomputable def inducedOp (P : Measure Ω) (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] :
    (Ω →₂[P] H) →ₗᵢ[ℝ] TauCeti.HilbertSchmidtOp ℝ H (Ω →₂[P] ℝ) where
  toFun v := TauCeti.HilbertSchmidtOp.ofIsHilbertSchmidt (inducedCLM v)
    (inducedCLM_isHilbertSchmidt v)
  map_add' u v := by
    ext x
    simp [inducedCLM_add]
  map_smul' c v := by
    ext x
    simp [inducedCLM_smul]
  norm_map' v := by
    change ‖TauCeti.HilbertSchmidtOp.ofIsHilbertSchmidt (inducedCLM v)
      (inducedCLM_isHilbertSchmidt v)‖ = ‖v‖
    rw [TauCeti.HilbertSchmidtOp.norm_eq_hilbertSchmidtNorm,
      TauCeti.HilbertSchmidtOp.toContinuousLinearMap_ofIsHilbertSchmidt,
      hilbertSchmidtNorm_inducedCLM]

variable {P : Measure Ω} {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Underlying continuous linear map of `inducedOp P H v`. -/
@[simp, grind =]
theorem inducedOp_toContinuousLinearMap (v : Ω →₂[P] H) :
    (inducedOp P H v).toContinuousLinearMap = inducedCLM v := by
  rfl

/-- Isometry property $\|H_v\|_{\mathrm{HS}} = \|v\|_{L^2(\Omega, \mathcal{H})}$. -/
theorem norm_inducedOp (v : Ω →₂[P] H) :
    ‖inducedOp P H v‖ = ‖v‖ :=
  (inducedOp P H).norm_map v

/-- Inner-product preservation $\langle H_u, H_v \rangle_{\mathrm{HS}} =
\langle u, v \rangle_{L^2(\Omega, \mathcal{H})}$. -/
theorem inner_inducedOp (u v : Ω →₂[P] H) :
    ⟪inducedOp P H u, inducedOp P H v⟫_ℝ = ⟪u, v⟫_ℝ :=
  (inducedOp P H).inner_map_map u v

/-- The squared singular values of $H_v$ are summable and $\|v\|_{L^2(\Omega, \mathcal{H})}^2$
equals their sum. -/
theorem sq_norm_eq_tsum_singularValue_sq (v : Ω →₂[P] H) :
    Summable (fun n ↦ ((inducedCLM v).singularValue n : ℝ) ^ 2) ∧
      ‖v‖ ^ 2 = ∑' n, ((inducedCLM v).singularValue n : ℝ) ^ 2 := by
  obtain ⟨hsumm, hsq⟩ := sq_hilbertSchmidtNorm_eq_tsum_singularValue_sq
    (inducedCLM_isHilbertSchmidt v)
  rw [hilbertSchmidtNorm_inducedCLM v] at hsq
  exact ⟨hsumm, hsq⟩

end InducedIsometry

end Papers.arxiv_2604_12042
