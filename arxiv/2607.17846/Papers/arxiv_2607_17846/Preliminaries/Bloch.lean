module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liviu-Gabriel Marcoci, "Structural
   Properties of the Köthe Dual of the Matricial Bloch Space", arXiv:2607.17846 (v1),
   https://arxiv.org/abs/2607.17846. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.CauchyIntegral
public import TauCeti.Analysis.Fourier.Hardy.Toeplitz
public import Papers.arxiv_2607_17846.Preliminaries.MixedNorms

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Normed.Lp.Diagonal.Basic

/-!
# Diagonal Projections, Matricial Bloch Space, Coefficient Estimates, and Toeplitz Isometric Copy

This module formalizes the matricial Bloch space $\mathcal{B}(D, \ell_2)$, the little matricial
Bloch space $\mathcal{B}_{0,c}(D, \ell_2)$, and the first two foundational lemmas of Section 2:

* **Diagonal projections**: $\|M_k\|_{B(\ell_2)} \le \|M\|_{B(\ell_2)}$ for every
  $M \in B(\ell_2)$ and $k \in \mathbb{Z}$, proved via Bochner integration against unitary
  modulation operators $D_t = \mathrm{diag}(e^{2\pi i l t})$.
* **Coefficient estimates**: for $B \in \mathcal{B}(D, \ell_2)$, $\|B_k\|_{B(\ell_2)} \le
  e \|B\|_{\mathcal{B}(D, \ell_2)}$ for all $k \ge 0$, and the uniform dyadic row and column
  $\ell_2$-bounds $\big(\sum_{k \in I_n} |b_k^{\,j}|^2\big)^{1/2} \le
  16 \|B\|_{\mathcal{B}(D,\ell_2)}$ and $\big(\sum_{k \in I_n,\, k < m}
  |b_k^{\,m-k}|^2\big)^{1/2} \le 16 \|B\|_{\mathcal{B}(D,\ell_2)}$.

## Main declarations

* `Papers.«arxiv-2607.17846».diagProjOp`, `diagProjOp_opNorm_le`, `diagOpENorm_le_opENorm`:
  diagonal projection operators and norm contraction.
* `matDeriv`, `blochENorm`, `MatricialBloch`, `blochNorm`, `LittleMatricialBloch`:
  the matricial Bloch space and its little subspace.
* `diagOpNorm_le_exp_mul_blochNorm`, `sqrt_sum_dyadicBlock_rowSeq_le`,
  `sqrt_sum_dyadicBlock_colSeq_le`: Bloch coefficient and dyadic row/column bounds.

## Source correspondence

* `main-v3__2_.tex` (Section 2, Preliminaries):
  * Definition 2.3: `matDeriv`, `blochENorm`, `MatricialBloch`, `LittleMatricialBloch`.
  * Lemma 2.4: `diagProjOp`, `diagProjOp_opNorm_le`, `diagOpENorm_le_opENorm`.
  * Lemma 2.5: `diagOpNorm_le_exp_mul_blochNorm`, `sqrt_sum_dyadicBlock_rowSeq_le`,
    `sqrt_sum_dyadicBlock_colSeq_le`.
-/

public section

namespace Papers.arxiv_2607_17846

open Complex Filter MeasureTheory Metric Set Topology
open scoped BigOperators ENNReal InnerProductSpace NNReal Real

/-! ### Diagonal projections (`lem:diagproj`) -/

section DiagonalProjections

private noncomputable def phaseDiagSeq (t : ℝ) : lp (fun _ : ℕ+ ↦ ℂ) ⊤ :=
  ⟨fun l : ℕ+ ↦ Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) * (t : ℂ)), by
    refine memℓp_infty ⟨1, ?_⟩; rintro _ ⟨l, rfl⟩; dsimp only
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (l : ℂ) * (t : ℂ) =
      ((2 * Real.pi * (l : ℝ) * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]⟩

private lemma phaseDiagSeq_apply (t : ℝ) (l : ℕ+) :
    phaseDiagSeq t l = Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) * (t : ℂ)) := rfl

private lemma norm_phaseDiagSeq_apply (t : ℝ) (l : ℕ+) : ‖phaseDiagSeq t l‖ = 1 := by
  rw [phaseDiagSeq_apply, show 2 * (Real.pi : ℂ) * Complex.I * (l : ℂ) * (t : ℂ) =
    ((2 * Real.pi * (l : ℝ) * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private noncomputable def phaseDiag (t : ℝ) : ell2 →L[ℂ] ell2 :=
  lp.diagonalCLM (p := 2) (phaseDiagSeq t)

private lemma phaseDiag_apply (t : ℝ) (x : ell2) (l : ℕ+) :
    phaseDiag t x l = phaseDiagSeq t l * x l := by
  rw [phaseDiag, lp.diagonalCLM_apply]

private lemma norm_phaseDiag_le (t : ℝ) : ‖phaseDiag t‖ ≤ 1 := by
  rw [phaseDiag, lp.norm_diagonalCLM]
  exact lp.norm_le_of_forall_le zero_le_one fun l ↦ by rw [norm_phaseDiagSeq_apply]

private lemma norm_phaseDiag_apply_le (t : ℝ) (x : ell2) : ‖phaseDiag t x‖ ≤ ‖x‖ :=
  (ContinuousLinearMap.le_opNorm _ x).trans (mul_le_of_le_one_left (norm_nonneg _)
    (norm_phaseDiag_le t))

private lemma phaseDiag_ell2Basis (t : ℝ) (l : ℕ+) :
    phaseDiag t (ell2Basis l) = phaseDiagSeq t l • ell2Basis l := by
  apply lp.ext; funext j
  rw [phaseDiag_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ell2Basis_apply]
  by_cases h : j = l
  · rw [h, ite_eq_left rfl, mul_one]
  · rw [ite_eq_right h, mul_zero, mul_zero]

private lemma continuous_phaseDiag_apply (x : ell2) : Continuous fun t : ℝ ↦ phaseDiag t x := by
  rw [continuous_iff_continuousAt]; intro t₀
  rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  have hmem : Summable fun l : ℕ+ ↦ ‖x l‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using (lp.memℓp x).summable (by norm_num)
  have ht := Metric.tendsto_atTop.mp hmem.hasSum (ε ^ 2 / 16) (by positivity)
  obtain ⟨s : Finset ℕ+, hs⟩ := ht
  have hcomp_sum : Summable (fun l : ↑(s : Set ℕ+)ᶜ ↦ ‖x l.1‖ ^ 2) := hmem.subtype _
  have htail_le : ∑' l : ↑(s : Set ℕ+)ᶜ, ‖x l.1‖ ^ 2 < ε ^ 2 / 16 := by
    have hsplit := hmem.sum_add_tsum_compl (s := s)
    have hdist := hs s le_rfl
    rw [Real.dist_eq, abs_sub_lt_iff] at hdist
    linarith
  have hfin : ∀ᶠ t in 𝓝 t₀,
      ∑ l ∈ s, ‖(phaseDiagSeq t l - phaseDiagSeq t₀ l) * x l‖ ^ 2 < ε ^ 2 / 4 := by
    have hcont_sum : Continuous fun t : ℝ ↦
        ∑ l ∈ s, ‖(phaseDiagSeq t l - phaseDiagSeq t₀ l) * x l‖ ^ 2 := by
      simp only [phaseDiagSeq_apply]
      fun_prop
    have hzero : (∑ l ∈ s, ‖(phaseDiagSeq t₀ l - phaseDiagSeq t₀ l) * x l‖ ^ 2) = 0 := by simp
    have htend : Tendsto (fun t : ℝ ↦ ∑ l ∈ s, ‖(phaseDiagSeq t l - phaseDiagSeq t₀ l) * x l‖ ^ 2)
        (𝓝 t₀) (𝓝 0) := by
      rw [← hzero]; exact hcont_sum.continuousAt.tendsto
    exact htend.eventually (gt_mem_nhds (by positivity))
  filter_upwards [hfin] with t ht
  rw [dist_eq_norm]
  have hdiff := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (phaseDiag t x - phaseDiag t₀ x)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hdiff
  have hmem_d : Summable fun l : ℕ+ ↦ ‖(phaseDiag t x - phaseDiag t₀ x) l‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp (phaseDiag t x - phaseDiag t₀ x)).summable (by norm_num)
  have hsplit := hmem_d.sum_add_tsum_compl (s := s)
  have hcoord (l : ℕ+) : ‖(phaseDiag t x - phaseDiag t₀ x) l‖ ^ 2 =
      ‖(phaseDiagSeq t l - phaseDiagSeq t₀ l) * x l‖ ^ 2 := by
    rw [lp.coeFn_sub, Pi.sub_apply, phaseDiag_apply, phaseDiag_apply, ← sub_mul]
  have hterm_s : ∑ l ∈ s, ‖(phaseDiag t x - phaseDiag t₀ x) l‖ ^ 2 =
      ∑ l ∈ s, ‖(phaseDiagSeq t l - phaseDiagSeq t₀ l) * x l‖ ^ 2 :=
    Finset.sum_congr rfl fun l _ ↦ hcoord l
  have hterm_c : ∑' l : ↑(s : Set ℕ+)ᶜ, ‖(phaseDiag t x - phaseDiag t₀ x) l.1‖ ^ 2 ≤
      ∑' l : ↑(s : Set ℕ+)ᶜ, 4 * ‖x l.1‖ ^ 2 := by
    refine (hmem_d.subtype _).tsum_le_tsum (fun l ↦ ?_) (hcomp_sum.mul_left 4)
    rw [hcoord l.1, norm_mul, mul_pow]
    have h2 : ‖phaseDiagSeq t l.1 - phaseDiagSeq t₀ l.1‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by rw [norm_phaseDiagSeq_apply, norm_phaseDiagSeq_apply]; norm_num)
    exact mul_le_mul_of_nonneg_right
      (by nlinarith [norm_nonneg (phaseDiagSeq t l.1 - phaseDiagSeq t₀ l.1)]) (sq_nonneg _)
  have hsq_lt : ‖phaseDiag t x - phaseDiag t₀ x‖ ^ 2 < ε ^ 2 := by
    calc ‖phaseDiag t x - phaseDiag t₀ x‖ ^ 2
        = ∑ l ∈ s, ‖(phaseDiagSeq t l - phaseDiagSeq t₀ l) * x l‖ ^ 2 +
            ∑' l : ↑(s : Set ℕ+)ᶜ, ‖(phaseDiag t x - phaseDiag t₀ x) l.1‖ ^ 2 := by
          rw [hdiff, ← hsplit, hterm_s]
      _ ≤ ∑ l ∈ s, ‖(phaseDiagSeq t l - phaseDiagSeq t₀ l) * x l‖ ^ 2 +
            4 * ∑' l : ↑(s : Set ℕ+)ᶜ, ‖x l.1‖ ^ 2 := by
          rw [← tsum_mul_left]; exact add_le_add_right hterm_c _
      _ < ε ^ 2 / 4 + 4 * (ε ^ 2 / 16) :=
          add_lt_add ht (mul_lt_mul_of_pos_left htail_le (by norm_num))
      _ = ε ^ 2 / 2 := by ring
      _ < ε ^ 2 := by nlinarith
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hsq_lt

private lemma continuous_phaseDiag_comp {g : ℝ → ell2} (hg : Continuous g) :
    Continuous fun t : ℝ ↦ phaseDiag t (g t) := by
  rw [continuous_iff_continuousAt]; intro t₀
  rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  have h1 := Metric.tendsto_nhds.mp (hg.continuousAt (x := t₀)).tendsto (ε / 2) (by positivity)
  have h2 := Metric.tendsto_nhds.mp
    ((continuous_phaseDiag_apply (g t₀)).continuousAt (x := t₀)).tendsto (ε / 2) (by positivity)
  simp_rw [dist_eq_norm] at h1 h2 ⊢
  filter_upwards [h1, h2] with t ht1 ht2
  calc ‖phaseDiag t (g t) - phaseDiag t₀ (g t₀)‖
      = ‖phaseDiag t (g t - g t₀) + (phaseDiag t (g t₀) - phaseDiag t₀ (g t₀))‖ := by
          rw [(phaseDiag t).map_sub, sub_add_sub_cancel]
    _ ≤ ‖phaseDiag t (g t - g t₀)‖ + ‖phaseDiag t (g t₀) - phaseDiag t₀ (g t₀)‖ :=
          norm_add_le _ _
    _ ≤ ‖g t - g t₀‖ + ‖phaseDiag t (g t₀) - phaseDiag t₀ (g t₀)‖ :=
          add_le_add (norm_phaseDiag_apply_le t (g t - g t₀)) le_rfl
    _ < ε / 2 + ε / 2 := add_lt_add ht1 ht2
    _ = ε := add_halves ε

private lemma continuous_diagProjIntegrand (M : ell2 →L[ℂ] ell2) (k : ℤ) (x : ell2) :
    Continuous fun t : ℝ ↦
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) •
        phaseDiag t (M (phaseDiag (-t) x)) := by
  refine Continuous.smul
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)) ?_
  refine continuous_phaseDiag_comp (M.continuous.comp ?_)
  exact (continuous_phaseDiag_apply x).comp continuous_neg

private lemma intervalIntegral_exp_int (n : ℤ) :
    ∫ t in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ)) =
      if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · subst hn; simp
  · have hne : (2 * Real.pi * Complex.I * (n : ℂ)) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero, hn]
    let c : ℂ := 2 * Real.pi * Complex.I * (n : ℂ)
    let F : ℝ → ℂ := fun t ↦ c⁻¹ * Complex.exp (c * (t : ℂ))
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (Complex.exp (c * (t : ℂ))) t := by
      intro t _
      have ht : HasDerivAt (fun s : ℝ ↦ c * (s : ℂ)) c t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
      have hexp := ((Complex.hasDerivAt_exp (c * (t : ℂ))).comp t ht).const_mul c⁻¹
      have hmul : c⁻¹ * (Complex.exp (c * (t : ℂ)) * c) = Complex.exp (c * (t : ℂ)) := by
        rw [mul_left_comm, inv_mul_cancel₀ hne, mul_one]
      rwa [hmul] at hexp
    have hint : IntervalIntegrable (fun t : ℝ ↦ Complex.exp (c * (t : ℂ))) volume 0 1 :=
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable (μ := volume) 0 1
    rw [ite_eq_right hn]
    change ∫ t in (0 : ℝ)..1, Complex.exp (c * (t : ℂ)) = 0
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [F, Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero, Complex.exp_zero]
    have h1 : Complex.exp c = 1 := by
      rw [show c = ((n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by dsimp [c]; ring,
        Complex.exp_int_mul_two_pi_mul_I]
    simp [h1]

private noncomputable def diagProjLM (M : ell2 →L[ℂ] ell2) (k : ℤ) : ell2 →ₗ[ℂ] ell2 where
  toFun x := ∫ t in (0 : ℝ)..1,
    Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) •
      phaseDiag t (M (phaseDiag (-t) x))
  map_add' x y := by
    have hx := (continuous_diagProjIntegrand M k x).intervalIntegrable (μ := volume) 0 1
    have hy := (continuous_diagProjIntegrand M k y).intervalIntegrable (μ := volume) 0 1
    simp_rw [map_add, smul_add]
    exact intervalIntegral.integral_add hx hy
  map_smul' c x := by
    simp only [RingHom.id_apply, map_smul, smul_comm _ c]
    exact intervalIntegral.integral_smul c _

/-- The `k`-th diagonal projection $M_k \in B(\ell_2)$ of a bounded operator $M \in B(\ell_2)$,
constructed via Bochner integration $M_k x = \int_0^1 e^{2\pi i k t} D_t M D_t^* x \, dt$. -/
noncomputable def diagProjOp (M : ell2 →L[ℂ] ell2) (k : ℤ) : ell2 →L[ℂ] ell2 :=
  LinearMap.mkContinuous (diagProjLM M k) ‖M‖ fun x ↦ by
    change ‖∫ t in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) •
      phaseDiag t (M (phaseDiag (-t) x))‖ ≤ ‖M‖ * ‖x‖
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖M‖ * ‖x‖) fun t _ ↦ ?_).trans
      (by norm_num)
    rw [norm_smul, show 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (t : ℂ) =
      ((2 * Real.pi * (k : ℝ) * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
    exact (norm_phaseDiag_apply_le t _).trans
      ((M.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_phaseDiag_apply_le (-t) x)
        (norm_nonneg _)))

/-- **Diagonal projection contraction**: $\|M_k\|_{B(\ell_2)} \le \|M\|_{B(\ell_2)}$ for every
$M \in B(\ell_2)$ and every $k \in \mathbb{Z}$. -/
theorem diagProjOp_opNorm_le (M : ell2 →L[ℂ] ell2) (k : ℤ) : ‖diagProjOp M k‖ ≤ ‖M‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg M) _

/-- Matrix entries of `diagProjOp M k`: `(diagProjOp M k)_{j, m} = M_{j, m}` if `m - j = k`,
and `0` otherwise. -/
theorem opEntry_diagProjOp (M : ell2 →L[ℂ] ell2) (k : ℤ) (j m : ℕ+) :
    opEntry (diagProjOp M k) j m = if (m : ℤ) - (j : ℕ) = k then opEntry M j m else 0 := by
  rw [opEntry_def]
  change ⟪ell2Basis j, (LinearMap.mkContinuous (diagProjLM M k) ‖M‖ _) (ell2Basis m)⟫_ℂ = _
  rw [LinearMap.mkContinuous_apply]
  dsimp [diagProjLM]
  have hint := (continuous_diagProjIntegrand M k (ell2Basis m)).intervalIntegrable (μ := volume) 0 1
  have hcomm := (innerSL ℂ (ell2Basis j)).intervalIntegral_comp_comm hint
  simp only [innerSL_apply_apply] at hcomm
  rw [← hcomm]
  have heq (t : ℝ) : ⟪ell2Basis j, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) •
      phaseDiag t (M (phaseDiag (-t) (ell2Basis m)))⟫_ℂ =
      Complex.exp (2 * Real.pi * Complex.I * (((k : ℤ) + (j : ℕ) - (m : ℕ) : ℤ) : ℂ) *
        (t : ℂ)) * opEntry M j m := by
    rw [inner_smul_right, phaseDiag_ell2Basis, map_smul, map_smul]
    have hadj : ⟪ell2Basis j, phaseDiag t (M (ell2Basis m))⟫_ℂ =
        phaseDiagSeq t j * opEntry M j m := by
      rw [inner_ell2Basis_left, phaseDiag_apply, opEntry_eq_apply]
    rw [inner_smul_right, hadj]
    have hexp : Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) *
        (phaseDiagSeq (-t) m * (phaseDiagSeq t j * opEntry M j m)) =
        (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) *
          phaseDiagSeq (-t) m * phaseDiagSeq t j) * opEntry M j m := by ring
    rw [hexp]; congr 1
    rw [phaseDiagSeq_apply, phaseDiagSeq_apply, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  simp_rw [heq, intervalIntegral.integral_mul_const, intervalIntegral_exp_int]
  by_cases hkm : (m : ℤ) - (j : ℕ) = k
  · have hz : (k : ℤ) + (j : ℕ) - (m : ℕ) = 0 := by omega
    rw [hz, ite_eq_left rfl, ite_eq_left hkm, one_mul]
  · have hz : (k : ℤ) + (j : ℕ) - (m : ℕ) ≠ 0 := by omega
    rw [ite_eq_right hz, ite_eq_right hkm, zero_mul]

/-- For every `k : ℕ`, `diagProjOp M k` represents `diagMat A k` whenever `M` represents `A`. -/
lemma representsOp_diagProjOp {A : UpperTriMatrix} {M : ell2 →L[ℂ] ell2} (hM : RepresentsOp A M)
    (k : ℕ) : RepresentsOp (diagMat A k) (diagProjOp M k) := by
  intro j m
  rw [opEntry_diagProjOp, diagMat_apply]
  by_cases hm : m = shiftIndex j k
  · have hkm : (m : ℤ) - (j : ℕ) = (k : ℤ) := by rw [hm, shiftIndex_coe]; omega
    rw [ite_eq_left hkm, ite_eq_left hm, hM j m]
  · have hkm : (m : ℤ) - (j : ℕ) ≠ (k : ℤ) := fun heq ↦ hm (by
      apply PNat.coe_inj.mp; rw [shiftIndex_coe]; omega)
    rw [ite_eq_right hkm, ite_eq_right hm]

/-- **Diagonal projection bound in extended norms**: `diagOpENorm A k ≤ opENorm A`. -/
theorem diagOpENorm_le_opENorm (A : UpperTriMatrix) (k : ℕ) : diagOpENorm A k ≤ opENorm A := by
  rw [diagOpENorm_def, opENorm_def, opENorm_def]
  refine le_iInf fun M ↦ le_iInf fun hM ↦ ?_
  calc (⨅ N, ⨅ (_ : RepresentsOp (diagMat A k) N), (‖N‖ₑ : ℝ≥0∞))
      ≤ ‖diagProjOp M k‖ₑ := iInf₂_le (diagProjOp M k) (representsOp_diagProjOp hM k)
    _ ≤ ‖M‖ₑ := by
        rw [← ofReal_norm, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (diagProjOp_opNorm_le M k)

end DiagonalProjections

/-! ### Matricial Bloch space $\mathcal{B}(D,\ell_2)$ and $\mathcal{B}_{0,c}(D,\ell_2)$ -/

section MatricialBlochSpace

/-- The derivative matrix $A'(r) = \sum_{k \ge 1} k A_k r^{k-1}$ for $0 \le r < 1$. Because the
diagonals have disjoint supports, at $(j, m)$ with $j < m$ only the $k = m - j$ term contributes.
Note that $0^0 = 1$, so at $r = 0$, $A'(0) = A_1$. -/
@[expose] def matDeriv (A : UpperTriMatrix) (r : ℝ) : UpperTriMatrix where
  toFun j m :=
    if (j : ℕ) < (m : ℕ) then
      (((m : ℕ) - (j : ℕ) : ℕ) : ℂ) * A j m * (r : ℂ) ^ ((m : ℕ) - (j : ℕ) - 1)
    else 0
  upper_tri' j m h := by
    have hnot : ¬ (j : ℕ) < (m : ℕ) := by exact_mod_cast not_lt_of_gt h
    exact ite_eq_right hnot

lemma matDeriv_def (A : UpperTriMatrix) (r : ℝ) (j m : ℕ+) :
    matDeriv A r j m =
      if (j : ℕ) < (m : ℕ) then
        (((m : ℕ) - (j : ℕ) : ℕ) : ℂ) * A j m * (r : ℂ) ^ ((m : ℕ) - (j : ℕ) - 1)
      else 0 := rfl

@[simp, grind =]
lemma matDeriv_apply_of_lt (A : UpperTriMatrix) (r : ℝ) {j m : ℕ+} (h : (j : ℕ) < (m : ℕ)) :
    matDeriv A r j m =
      (((m : ℕ) - (j : ℕ) : ℕ) : ℂ) * A j m * (r : ℂ) ^ ((m : ℕ) - (j : ℕ) - 1) :=
  ite_eq_left h

@[simp, grind =]
lemma matDeriv_apply_of_le (A : UpperTriMatrix) (r : ℝ) {j m : ℕ+} (h : (m : ℕ) ≤ (j : ℕ)) :
    matDeriv A r j m = 0 :=
  ite_eq_right (not_lt_of_ge h)

lemma diagEntry_matDeriv (A : UpperTriMatrix) (r : ℝ) {k : ℕ} (hk : 1 ≤ k) (l : ℕ+) :
    diagEntry (matDeriv A r) k l = ((k : ℂ) * (r : ℂ) ^ (k - 1)) * diagEntry A k l := by
  have hlt : (l : ℕ) < (shiftIndex l k : ℕ) := by simp [shiftIndex_coe]; omega
  rw [diagEntry_def, matDeriv_apply_of_lt A r hlt, shiftIndex_coe, Nat.add_sub_cancel_left,
    diagEntry_def]
  ring

lemma diagMat_matDeriv (A : UpperTriMatrix) (r : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    diagMat (matDeriv A r) k = ((k : ℂ) * (r : ℂ) ^ (k - 1)) • diagMat A k := by
  ext j m
  change diagMat (matDeriv A r) k j m = (((k : ℂ) * (r : ℂ) ^ (k - 1)) • diagMat A k) j m
  simp only [diagMat_apply, UpperTriMatrix.smul_apply]
  split_ifs with hm
  · subst hm; simpa [diagEntry_def] using diagEntry_matDeriv A r hk j
  · simp

@[simp] lemma matDeriv_zero (r : ℝ) : matDeriv 0 r = 0 := by ext j m; simp [matDeriv_def]

lemma matDeriv_add (A B : UpperTriMatrix) (r : ℝ) :
    matDeriv (A + B) r = matDeriv A r + matDeriv B r := by
  ext j m; change matDeriv (A + B) r j m = (matDeriv A r + matDeriv B r) j m
  simp only [matDeriv_def, UpperTriMatrix.add_apply]; split_ifs with h
  · ring
  · simp

lemma matDeriv_smul (c : ℂ) (A : UpperTriMatrix) (r : ℝ) :
    matDeriv (c • A) r = c • matDeriv A r := by
  ext j m; change matDeriv (c • A) r j m = (c • matDeriv A r) j m
  simp only [matDeriv_def, UpperTriMatrix.smul_apply]; split_ifs with h
  · ring
  · simp

/-- Extended matricial Bloch norm
$\|A\|_{\mathcal{B}(D, \ell_2)} = \sup_{0 \le r < 1} (1 - r^2) \|A'(r)\|_{B(\ell_2)}
+ \|A_0\|_{B(\ell_2)}$. -/
@[expose] noncomputable def blochENorm (A : UpperTriMatrix) : ℝ≥0∞ :=
  (⨆ r : Set.Ico (0 : ℝ) 1, ENNReal.ofReal (1 - (r : ℝ) ^ 2) * opENorm (matDeriv A r)) +
    diagOpENorm A 0

lemma blochENorm_def (A : UpperTriMatrix) :
    blochENorm A =
      (⨆ r : Set.Ico (0 : ℝ) 1, ENNReal.ofReal (1 - (r : ℝ) ^ 2) * opENorm (matDeriv A r)) +
        diagOpENorm A 0 := rfl

private lemma coe_zero_upperTri :
    ((0 : UpperTriMatrix) : ℕ+ → ℕ+ → ℂ) = fun _ _ ↦ 0 := rfl

private lemma coe_smul_upperTri (c : ℂ) (A : UpperTriMatrix) :
    ((c • A : UpperTriMatrix) : ℕ+ → ℕ+ → ℂ) = fun j m ↦ c * A j m := rfl

@[simp] lemma blochENorm_zero : blochENorm 0 = 0 := by
  simp [blochENorm_def, coe_zero_upperTri]

lemma blochENorm_add_le (A B : UpperTriMatrix) :
    blochENorm (A + B) ≤ blochENorm A + blochENorm B := by
  rw [blochENorm_def, blochENorm_def, blochENorm_def]
  have hsup : (⨆ r : Set.Ico (0 : ℝ) 1,
        ENNReal.ofReal (1 - (r : ℝ) ^ 2) * opENorm (matDeriv (A + B) r)) ≤
      (⨆ r : Set.Ico (0 : ℝ) 1, ENNReal.ofReal (1 - (r : ℝ) ^ 2) * opENorm (matDeriv A r)) +
        (⨆ r : Set.Ico (0 : ℝ) 1, ENNReal.ofReal (1 - (r : ℝ) ^ 2) * opENorm (matDeriv B r)) := by
    refine iSup_le fun r ↦ ?_
    calc ENNReal.ofReal (1 - (r : ℝ) ^ 2) * opENorm (matDeriv (A + B) r)
        ≤ ENNReal.ofReal (1 - (r : ℝ) ^ 2) *
            (opENorm (matDeriv A r) + opENorm (matDeriv B r)) := by
          rw [matDeriv_add]
          exact mul_le_mul_of_nonneg_left (opENorm_add_le _ _) zero_le
      _ = ENNReal.ofReal (1 - (r : ℝ) ^ 2) * opENorm (matDeriv A r) +
            ENNReal.ofReal (1 - (r : ℝ) ^ 2) * opENorm (matDeriv B r) := mul_add _ _ _
      _ ≤ (⨆ s : Set.Ico (0 : ℝ) 1, ENNReal.ofReal (1 - (s : ℝ) ^ 2) * opENorm (matDeriv A s)) +
            (⨆ s : Set.Ico (0 : ℝ) 1,
              ENNReal.ofReal (1 - (s : ℝ) ^ 2) * opENorm (matDeriv B s)) :=
          add_le_add
            (le_iSup (fun s : Set.Ico (0 : ℝ) 1 ↦
              ENNReal.ofReal (1 - (s : ℝ) ^ 2) * opENorm (matDeriv A s)) r)
            (le_iSup (fun s : Set.Ico (0 : ℝ) 1 ↦
              ENNReal.ofReal (1 - (s : ℝ) ^ 2) * opENorm (matDeriv B s)) r)
  calc _ ≤ ((⨆ r : Set.Ico (0 : ℝ) 1,
            ENNReal.ofReal (1 - (r : ℝ) ^ 2) * opENorm (matDeriv A r)) +
          (⨆ r : Set.Ico (0 : ℝ) 1,
            ENNReal.ofReal (1 - (r : ℝ) ^ 2) * opENorm (matDeriv B r))) +
          (diagOpENorm A 0 + diagOpENorm B 0) :=
        add_le_add hsup (diagOpENorm_add_le A B 0)
    _ = _ := by ring

@[simp] lemma blochENorm_neg (A : UpperTriMatrix) : blochENorm (-A) = blochENorm A := by
  rw [blochENorm_def, blochENorm_def]
  congr 1
  · congr 1; ext r; congr 1
    rw [show -A = (-1 : ℂ) • A by simp, matDeriv_smul, coe_smul_upperTri, opENorm_smul]
    simp
  · exact diagOpENorm_neg A 0

@[simp] lemma blochENorm_smul (c : ℂ) (A : UpperTriMatrix) :
    blochENorm (c • A) = ‖c‖ₑ * blochENorm A := by
  rw [blochENorm_def, blochENorm_def, mul_add]
  congr 1
  · rw [ENNReal.mul_iSup]
    congr 1; ext r
    rw [matDeriv_smul, coe_smul_upperTri, opENorm_smul, mul_left_comm]
  · exact diagOpENorm_smul c A 0

/-- The matricial Bloch space $\mathcal{B}(D, \ell_2)$. -/
def MatricialBloch : Submodule ℂ UpperTriMatrix where
  carrier := {A | blochENorm A < ⊤}
  add_mem' {A B} hA hB := (blochENorm_add_le A B).trans_lt (ENNReal.add_lt_top.2 ⟨hA, hB⟩)
  zero_mem' := by simp
  smul_mem' c A hA := by simpa using ENNReal.mul_lt_top eNorm_lt_top hA

@[simp, grind =]
lemma mem_matricialBloch_iff {A : UpperTriMatrix} :
    A ∈ MatricialBloch ↔ blochENorm A < ⊤ := Iff.rfl

/-- Real-valued matricial Bloch norm $\|A\|_{\mathcal{B}(D, \ell_2)}$. -/
noncomputable def blochNorm (A : UpperTriMatrix) : ℝ := (blochENorm A).toReal

lemma blochNorm_nonneg (A : UpperTriMatrix) : 0 ≤ blochNorm A := ENNReal.toReal_nonneg

lemma blochENorm_ofReal_blochNorm {A : UpperTriMatrix} (hA : A ∈ MatricialBloch) :
    ENNReal.ofReal (blochNorm A) = blochENorm A :=
  ENNReal.ofReal_toReal (mem_matricialBloch_iff.mp hA).ne

lemma one_sub_sq_mul_opENorm_matDeriv_le {A : UpperTriMatrix} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ENNReal.ofReal (1 - r ^ 2) * opENorm (matDeriv A r) ≤ blochENorm A :=
  (le_iSup (fun s : Set.Ico (0 : ℝ) 1 ↦
    ENNReal.ofReal (1 - (s : ℝ) ^ 2) * opENorm (matDeriv A s)) ⟨r, hr0, hr1⟩).trans le_self_add

lemma opENorm_matDeriv_lt_top {A : UpperTriMatrix} (hA : A ∈ MatricialBloch) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) : opENorm (matDeriv A r) < ⊤ := by
  have h1 : 0 < 1 - r ^ 2 := by nlinarith
  have hpos : ENNReal.ofReal (1 - r ^ 2) ≠ 0 := (ENNReal.ofReal_pos.mpr h1).ne'
  have hmul : ENNReal.ofReal (1 - r ^ 2) * opENorm (matDeriv A r) < ⊤ :=
    (one_sub_sq_mul_opENorm_matDeriv_le hr0 hr1).trans_lt hA
  exact lt_top_iff_ne_top.mpr fun htop ↦ by
    rw [htop, ENNReal.mul_top hpos] at hmul; exact lt_irrefl ⊤ hmul

lemma diagOpENorm_zero_le_blochENorm (A : UpperTriMatrix) : diagOpENorm A 0 ≤ blochENorm A :=
  le_add_self

lemma one_sub_sq_mul_opNorm_matDeriv_le {A : UpperTriMatrix} (hA : A ∈ MatricialBloch) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) {M : ell2 →L[ℂ] ell2} (hM : RepresentsOp (matDeriv A r) M) :
    (1 - r ^ 2) * ‖M‖ ≤ blochNorm A := by
  have h1 : 0 < 1 - r ^ 2 := by nlinarith
  have he := one_sub_sq_mul_opENorm_matDeriv_le (A := A) hr0 hr1
  rw [opENorm_eq_enorm_of_representsOp hM, ← ofReal_norm, ← ENNReal.ofReal_mul h1.le,
    ← blochENorm_ofReal_blochNorm hA] at he
  exact (ENNReal.ofReal_le_ofReal_iff (blochNorm_nonneg A)).mp he

/-- The little matricial Bloch space $\mathcal{B}_{0,c}(D, \ell_2)$: matrices
$A \in \mathcal{B}(D, \ell_2)$ whose diagonals represent compact operators on $\ell_2$ and such
that $\lim_{r \to 1^-} (1 - r^2) \|A'(r)\|_{B(\ell_2)} = 0$. -/
def LittleMatricialBloch : Submodule ℂ UpperTriMatrix where
  carrier := {A ∈ MatricialBloch |
    (∀ k : ℕ, ∃ M : ell2 →L[ℂ] ell2, RepresentsOp (diagMat A k) M ∧ IsCompactOperator M) ∧
    Tendsto (fun r : ℝ ↦ (1 - r ^ 2) * (opENorm (matDeriv A r)).toReal) (𝓝[<] 1) (𝓝 0)}
  add_mem' {A B} hA hB := by
    refine ⟨MatricialBloch.add_mem hA.1 hB.1, fun k ↦ ?_, ?_⟩
    · obtain ⟨M₁, hM₁, hc₁⟩ := hA.2.1 k
      obtain ⟨M₂, hM₂, hc₂⟩ := hB.2.1 k
      refine ⟨M₁ + M₂, ?_, hc₁.add hc₂⟩
      rw [diagMat_add]; exact hM₁.add hM₂
    · have hsum : Tendsto (fun r : ℝ ↦
          (1 - r ^ 2) * (opENorm (matDeriv A r)).toReal +
          (1 - r ^ 2) * (opENorm (matDeriv B r)).toReal) (𝓝[<] 1) (𝓝 0) := by
        simpa using hA.2.2.add hB.2.2
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum ?_ ?_
      · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with r hr
        exact mul_nonneg (by nlinarith [hr.1, hr.2]) ENNReal.toReal_nonneg
      · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with r hr
        have hltA := opENorm_matDeriv_lt_top hA.1 hr.1.le hr.2
        have hltB := opENorm_matDeriv_lt_top hB.1 hr.1.le hr.2
        have hle : (opENorm (matDeriv (A + B) r)).toReal ≤
            (opENorm (matDeriv A r)).toReal + (opENorm (matDeriv B r)).toReal := by
          rw [matDeriv_add, ← ENNReal.toReal_add hltA.ne hltB.ne]
          exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hltA.ne, hltB.ne⟩) (opENorm_add_le _ _)
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left hle (by nlinarith [hr.1, hr.2])
  zero_mem' := by
    refine ⟨MatricialBloch.zero_mem, fun k ↦ ⟨0, by rw [diagMat_zero]; exact representsOp_zero,
      isCompactOperator_zero⟩, ?_⟩
    simp [coe_zero_upperTri]
  smul_mem' c A hA := by
    refine ⟨MatricialBloch.smul_mem c hA.1, fun k ↦ ?_, ?_⟩
    · obtain ⟨M, hM, hc⟩ := hA.2.1 k
      refine ⟨c • M, ?_, hc.smul c⟩
      rw [diagMat_smul]; exact hM.smul c
    · have heq : (fun r : ℝ ↦ (1 - r ^ 2) * (opENorm (matDeriv (c • A) r)).toReal) =
          fun r : ℝ ↦ ‖c‖ * ((1 - r ^ 2) * (opENorm (matDeriv A r)).toReal) := by
        ext r
        rw [matDeriv_smul, coe_smul_upperTri, opENorm_smul, ENNReal.toReal_mul, toReal_eNorm]
        ring
      rw [heq]; simpa using hA.2.2.const_mul ‖c‖

@[simp, grind =]
lemma mem_littleMatricialBloch_iff {A : UpperTriMatrix} :
    A ∈ LittleMatricialBloch ↔ A ∈ MatricialBloch ∧
      (∀ k : ℕ, ∃ M : ell2 →L[ℂ] ell2, RepresentsOp (diagMat A k) M ∧ IsCompactOperator M) ∧
      Tendsto (fun r : ℝ ↦ (1 - r ^ 2) * (opENorm (matDeriv A r)).toReal) (𝓝[<] 1) (𝓝 0) :=
  Iff.rfl

end MatricialBlochSpace

/-! ### Coefficient and dyadic row/column estimates (`lem:coeff`) -/

section CoefficientEstimates

lemma diagOpENorm_le_of_matDeriv {A : UpperTriMatrix} {r : ℝ} (hr0 : 0 ≤ r) (_hr1 : r < 1)
    {k : ℕ} (hk : 1 ≤ k) :
    ENNReal.ofReal ((k : ℝ) * r ^ (k - 1)) * diagOpENorm A k ≤ opENorm (matDeriv A r) := by
  have h1 : ENNReal.ofReal ((k : ℝ) * r ^ (k - 1)) = ‖((k : ℂ) * (r : ℂ) ^ (k - 1))‖ₑ := by
    rw [← ofReal_norm, norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hr0]
  have hsm : opENorm (fun j m ↦ ((k : ℂ) * (r : ℂ) ^ (k - 1)) * diagMat A k j m) =
      ‖((k : ℂ) * (r : ℂ) ^ (k - 1))‖ₑ * diagOpENorm A k := opENorm_smul _ _
  rw [h1, ← hsm, ← coe_smul_upperTri, ← diagMat_matDeriv A r hk]
  exact diagOpENorm_le_opENorm (matDeriv A r) k

/-- Coefficient estimate: $\|B_k\|_{B(\ell_2)} \le e \|B\|_{\mathcal{B}(D, \ell_2)}$ for every
$B \in \mathcal{B}(D, \ell_2)$ and $k \ge 0$. -/
theorem diagOpENorm_le_exp_mul_blochENorm (B : UpperTriMatrix) (k : ℕ) :
    diagOpENorm B k ≤ ENNReal.ofReal (Real.exp 1) * blochENorm B := by
  have hexp : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp 1) := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (Real.one_le_exp zero_le_one)
  rcases k with _ | _ | k
  · calc diagOpENorm B 0 ≤ blochENorm B := diagOpENorm_zero_le_blochENorm B
      _ = 1 * blochENorm B := (one_mul _).symm
      _ ≤ ENNReal.ofReal (Real.exp 1) * blochENorm B := mul_le_mul_of_nonneg_right hexp zero_le
  · have h1 := diagOpENorm_le_of_matDeriv (A := B) (r := 0) le_rfl zero_lt_one (k := 1) le_rfl
    have h2 := one_sub_sq_mul_opENorm_matDeriv_le (A := B) (r := 0) le_rfl zero_lt_one
    norm_num at h1 h2
    calc diagOpENorm B 1 ≤ opENorm (matDeriv B 0) := h1
      _ ≤ blochENorm B := h2
      _ = 1 * blochENorm B := (one_mul _).symm
      _ ≤ ENNReal.ofReal (Real.exp 1) * blochENorm B := mul_le_mul_of_nonneg_right hexp zero_le
  · let n : ℕ := k + 2
    let r : ℝ := 1 - 1 / (n : ℝ)
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
    have hr0 : 0 ≤ r := by
      dsimp [r]; rw [sub_nonneg]; exact (div_le_one (by positivity)).mpr (by linarith)
    have hr1 : r < 1 := by dsimp [r]; linarith [show (0 : ℝ) < 1 / n by positivity]
    have h1r : 1 - r = 1 / (n : ℝ) := by dsimp [r]; ring
    have h1r2_ge : 1 / (n : ℝ) ≤ 1 - r ^ 2 := by
      have : 1 - r ^ 2 = (1 - r) * (1 + r) := by ring
      rw [this, h1r]; exact le_mul_of_one_le_right (by positivity) (by linarith)
    have hderiv := diagOpENorm_le_of_matDeriv (A := B) hr0 hr1 (k := n) (by omega)
    have hbl := one_sub_sq_mul_opENorm_matDeriv_le (A := B) hr0 hr1
    have hprod : ENNReal.ofReal (r ^ (n - 1)) * diagOpENorm B n ≤ blochENorm B := by
      have hn_pos : (0 : ℝ) < n := by positivity
      calc ENNReal.ofReal (r ^ (n - 1)) * diagOpENorm B n
          = ENNReal.ofReal ((n : ℝ)⁻¹) *
              (ENNReal.ofReal ((n : ℝ) * r ^ (n - 1)) * diagOpENorm B n) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
            congr 2; field_simp [hn_pos.ne']
        _ ≤ ENNReal.ofReal (1 - r ^ 2) * opENorm (matDeriv B r) := by
            refine mul_le_mul ?_ hderiv zero_le zero_le
            exact ENNReal.ofReal_le_ofReal (by simpa [one_div] using h1r2_ge)
        _ ≤ blochENorm B := hbl
    have hinv_r : r⁻¹ ^ (n - 1) ≤ Real.exp 1 := by
      have hr_eq : r = ((n : ℝ) - 1) / n := by
        dsimp [r]; field_simp [(by positivity : (n : ℝ) ≠ 0)]
      have hpos1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
      have hrinv : r⁻¹ = 1 + 1 / ((n : ℝ) - 1) := by
        rw [hr_eq, inv_div]; field_simp [hpos1.ne']; ring
      have hexp1 : 1 + 1 / ((n : ℝ) - 1) ≤ Real.exp (1 / ((n : ℝ) - 1)) := by
        linarith [Real.add_one_le_exp (1 / ((n : ℝ) - 1))]
      calc r⁻¹ ^ (n - 1)
          = (1 + 1 / ((n : ℝ) - 1)) ^ (n - 1) := by rw [hrinv]
        _ ≤ (Real.exp (1 / ((n : ℝ) - 1))) ^ (n - 1) :=
            pow_le_pow_left₀ (by positivity) hexp1 _
        _ = Real.exp (((n - 1 : ℕ) : ℝ) * (1 / ((n : ℝ) - 1))) := by
            rw [← Real.exp_nat_mul]
        _ = Real.exp 1 := by
            congr 1; rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
            field_simp [hpos1.ne']
    have hr_pos : 0 < r := by
      dsimp [r]; rw [sub_pos]; exact (div_lt_one (by positivity)).mpr (by linarith)
    calc diagOpENorm B n
        = ENNReal.ofReal (r⁻¹ ^ (n - 1)) * ENNReal.ofReal (r ^ (n - 1)) * diagOpENorm B n := by
          rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow, inv_mul_cancel₀ hr_pos.ne',
            one_pow, ENNReal.ofReal_one, one_mul]
      _ = ENNReal.ofReal (r⁻¹ ^ (n - 1)) * (ENNReal.ofReal (r ^ (n - 1)) * diagOpENorm B n) :=
          mul_assoc _ _ _
      _ ≤ ENNReal.ofReal (Real.exp 1) * blochENorm B :=
          mul_le_mul (ENNReal.ofReal_le_ofReal hinv_r) hprod zero_le zero_le

/-- Real-valued coefficient estimate: for $B \in \mathcal{B}(D, \ell_2)$,
$\|B_k\|_{B(\ell_2)} \le e \|B\|_{\mathcal{B}(D, \ell_2)}$. -/
theorem diagOpNorm_le_exp_mul_blochNorm {B : UpperTriMatrix} (hB : B ∈ MatricialBloch) (k : ℕ) :
    (diagOpENorm B k).toReal ≤ Real.exp 1 * blochNorm B := by
  have he := diagOpENorm_le_exp_mul_blochENorm B k
  rw [← blochENorm_ofReal_blochNorm hB, ← ENNReal.ofReal_mul (Real.exp_pos 1).le] at he
  have hlt : diagOpENorm B k < ⊤ :=
    (diagOpENorm_le_exp_mul_blochENorm B k).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hB)
  rw [← ENNReal.ofReal_toReal hlt.ne] at he
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.exp_pos 1).le (blochNorm_nonneg B))).mp he

/-- Entrywise coefficient bound for $B \in \mathcal{B}(D, \ell_2)$:
$|b_k^{\,l}| \le e \|B\|_{\mathcal{B}(D,\ell_2)}$. -/
theorem norm_diagEntry_le_exp_mul_blochNorm {B : UpperTriMatrix} (hB : B ∈ MatricialBloch)
    (k : ℕ) (l : ℕ+) : ‖diagEntry B k l‖ ≤ Real.exp 1 * blochNorm B := by
  have hlt : diagOpENorm B k < ⊤ :=
    (diagOpENorm_le_exp_mul_blochENorm B k).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hB)
  have hle : ‖diagEntry B k l‖ₑ ≤ diagOpENorm B k := by
    rw [diagOpENorm_eq_iSup_enorm]; exact le_iSup (fun m : ℕ+ ↦ ‖diagEntry B k m‖ₑ) l
  have hreal : ‖diagEntry B k l‖ ≤ (diagOpENorm B k).toReal := by
    rw [← ofReal_norm, ← ENNReal.ofReal_toReal hlt.ne] at hle
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hle
  exact hreal.trans (diagOpNorm_le_exp_mul_blochNorm hB k)

private lemma opEntry_col_sq_sum_le (M : ell2 →L[ℂ] ell2) (m : ℕ+) (s : Finset ℕ+) :
    ∑ j ∈ s, ‖opEntry M j m‖ ^ 2 ≤ ‖M‖ ^ 2 := by
  have hrep : RepresentsOp (opEntry M) M := fun _ _ ↦ rfl
  have hts := hrep.tsum_col_norm_sq m
  have hsum : Summable fun j : ℕ+ ↦ ‖opEntry M j m‖ ^ 2 := by
    have h := (lp.memℓp (M (ell2Basis m))).summable (p := 2) (by norm_num)
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, ← opEntry_eq_apply] using h
  exact (hsum.sum_le_tsum s fun _ _ ↦ sq_nonneg _).trans hts.2

private lemma opEntry_row_sq_sum_le (M : ell2 →L[ℂ] ell2) (j : ℕ+) (s : Finset ℕ+) :
    ∑ m ∈ s, ‖opEntry M j m‖ ^ 2 ≤ ‖M‖ ^ 2 := by
  have hrep : RepresentsOp (opEntry M) M := fun _ _ ↦ rfl
  have hts := hrep.tsum_row_norm_sq j
  have hsum : Summable fun m : ℕ+ ↦ ‖opEntry M j m‖ ^ 2 := by
    have h := (lp.memℓp ((ContinuousLinearMap.adjoint M) (ell2Basis j))).summable
      (p := 2) (by norm_num)
    refine h.congr fun m ↦ ?_
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, ← opEntry_eq_apply, opEntry_adjoint, norm_star]
  exact (hsum.sum_le_tsum s fun _ _ ↦ sq_nonneg _).trans hts.2

private lemma log_one_sub_ge_of_le_half {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    -(2 * Real.log 2) * x ≤ Real.log (1 - x) := by
  have hconc := strictConcaveOn_log_Ioi.concaveOn.2
    (x := (1 : ℝ)) (y := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    (by linarith : 0 ≤ 1 - 2 * x) (by linarith : 0 ≤ 2 * x) (by ring : (1 - 2 * x) + 2 * x = 1)
  simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add, mul_one] at hconc
  rw [show (1 - 2 * x) + 2 * x * (1 / 2) = 1 - x by ring,
    Real.log_div one_ne_zero two_ne_zero, Real.log_one, zero_sub] at hconc
  linarith

private lemma opENorm_lt_top_exists_representsOp {A : UpperTriMatrix} (hA : opENorm A < ⊤) :
    ∃ M : ell2 →L[ℂ] ell2, RepresentsOp A M := by
  by_contra hnone
  push Not at hnone
  have hfalse : ∀ M : ell2 →L[ℂ] ell2, RepresentsOp A M = False := fun M ↦ eq_false (hnone M)
  have htop : opENorm A = ⊤ := by
    rw [opENorm_def]; simp_rw [hfalse, iInf_false, iInf_top]
  exact (lt_irrefl ⊤) (htop ▸ hA)

private lemma rowSeq_dyadic_sum_sq_le_of_pos {B : UpperTriMatrix} (hB : B ∈ MatricialBloch)
    {n : ℕ} (hn : 0 < n) (j : ℕ+) :
    ∑ k ∈ dyadicBlock n, ‖rowSeq B j k‖ ^ 2 ≤ (16 * blochNorm B) ^ 2 := by
  let r : ℝ := 1 - (2 : ℝ)⁻¹ ^ n
  have hr_half : (2 : ℝ)⁻¹ ^ n ≤ 1 / 2 := by
    calc (2 : ℝ)⁻¹ ^ n ≤ (2 : ℝ)⁻¹ ^ 1 := pow_le_pow_of_le_one (by positivity) (by norm_num) hn
      _ = 1 / 2 := by norm_num
  have hr0 : 0 ≤ r := by dsimp [r]; linarith
  have hr_ge_half : 1 / 2 ≤ r := by dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith [show (0 : ℝ) < (2 : ℝ)⁻¹ ^ n by positivity]
  have hlt : opENorm (matDeriv B r) < ⊤ := opENorm_matDeriv_lt_top hB hr0 hr1
  obtain ⟨M, hM⟩ := opENorm_lt_top_exists_representsOp hlt
  have hM_bound : ‖M‖ ≤ (2 : ℝ) ^ n * blochNorm B := by
    have h1 := one_sub_sq_mul_opNorm_matDeriv_le hB hr0 hr1 hM
    have h1r : 1 - r = ((2 : ℝ) ^ n)⁻¹ := by dsimp [r]; rw [inv_pow]; ring
    have h1r2 : (1 - r) * ‖M‖ ≤ blochNorm B := by
      calc (1 - r) * ‖M‖ ≤ (1 - r ^ 2) * ‖M‖ :=
            mul_le_mul_of_nonneg_right (by nlinarith [hr0, hr1]) (norm_nonneg M)
        _ ≤ blochNorm B := h1
    rw [h1r] at h1r2
    exact (inv_mul_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)).mp h1r2
  have hpow_ge : (1 / 16 : ℝ) ≤ r ^ (2 ^ (n + 1)) := by
    have hlog := log_one_sub_ge_of_le_half (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ n) hr_half
    change -(2 * Real.log 2) * (2 : ℝ)⁻¹ ^ n ≤ Real.log r at hlog
    have hr_pos : 0 < r := by linarith
    have hexp_ge : Real.log ((1 / 16 : ℝ)) ≤ ((2 ^ (n + 1) : ℕ) : ℝ) * Real.log r := by
      have h16 : Real.log (1 / 16 : ℝ) = -(4 * Real.log 2) := by
        rw [one_div, Real.log_inv, show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]
        norm_num
      have hmul : ((2 ^ (n + 1) : ℕ) : ℝ) * (-(2 * Real.log 2) * (2 : ℝ)⁻¹ ^ n) =
          -(4 * Real.log 2) := by
        push_cast; rw [pow_succ, inv_pow]; field_simp [(by positivity : (2 : ℝ) ^ n ≠ 0)]; ring
      calc Real.log (1 / 16 : ℝ) = -(4 * Real.log 2) := h16
        _ = ((2 ^ (n + 1) : ℕ) : ℝ) * (-(2 * Real.log 2) * (2 : ℝ)⁻¹ ^ n) := hmul.symm
        _ ≤ ((2 ^ (n + 1) : ℕ) : ℝ) * Real.log r :=
            mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)
    calc (1 / 16 : ℝ) = Real.exp (Real.log (1 / 16)) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp (((2 ^ (n + 1) : ℕ) : ℝ) * Real.log r) := Real.exp_le_exp.mpr hexp_ge
      _ = r ^ (2 ^ (n + 1)) := by rw [← Real.rpow_natCast, Real.rpow_def_of_pos hr_pos, mul_comm]
  let s : Finset ℕ+ := (dyadicBlock n).image (fun k ↦ shiftIndex j k)
  have hsum_op : ∑ k ∈ dyadicBlock n, ((2 : ℝ) ^ n / 16) ^ 2 * ‖rowSeq B j k‖ ^ 2 ≤ ‖M‖ ^ 2 := by
    have hterm : ∀ k ∈ dyadicBlock n,
        ((2 : ℝ) ^ n / 16) ^ 2 * ‖rowSeq B j k‖ ^ 2 ≤ ‖opEntry M j (shiftIndex j k)‖ ^ 2 := by
      intro k hk
      have hk_mem := (dyadicBlock_of_pos hn ▸ Finset.mem_Ico).mp hk
      have hk_pos : 1 ≤ k := Nat.one_le_two_pow.trans hk_mem.1
      have hk_ge : (2 : ℝ) ^ n ≤ k := by exact_mod_cast hk_mem.1
      have hrk_ge : (1 / 16 : ℝ) ≤ r ^ (k - 1) :=
        hpow_ge.trans (pow_le_pow_of_le_one hr0 hr1.le (by omega))
      have hfac_ge : (2 : ℝ) ^ n / 16 ≤ (k : ℝ) * r ^ (k - 1) := by nlinarith
      have hfac_norm : ‖((k : ℂ) * (r : ℂ) ^ (k - 1))‖ = (k : ℝ) * r ^ (k - 1) := by
        rw [norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0]
      have hentry : opEntry M j (shiftIndex j k) =
          ((k : ℂ) * (r : ℂ) ^ (k - 1)) * rowSeq B j k := by
        rw [hM j (shiftIndex j k), ← diagEntry_def (matDeriv B r) k j,
          diagEntry_matDeriv B r hk_pos j]
        rfl
      rw [hentry, norm_mul, hfac_norm, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) hfac_ge 2) (sq_nonneg _)
    calc ∑ k ∈ dyadicBlock n, ((2 : ℝ) ^ n / 16) ^ 2 * ‖rowSeq B j k‖ ^ 2
        ≤ ∑ k ∈ dyadicBlock n, ‖opEntry M j (shiftIndex j k)‖ ^ 2 := Finset.sum_le_sum hterm
      _ = ∑ m ∈ s, ‖opEntry M j m‖ ^ 2 := by
          rw [Finset.sum_image]; intro k₁ _ k₂ _ heq; exact shiftIndex_injective_right j heq
      _ ≤ ‖M‖ ^ 2 := opEntry_row_sq_sum_le M j s
  rw [← Finset.mul_sum] at hsum_op
  have hc_pos : (0 : ℝ) < ((2 : ℝ) ^ n / 16) ^ 2 := by positivity
  have hle1 : ((2 : ℝ) ^ n / 16) ^ 2 * ∑ k ∈ dyadicBlock n, ‖rowSeq B j k‖ ^ 2 ≤
      ((2 : ℝ) ^ n / 16) ^ 2 * (16 * blochNorm B) ^ 2 := by
    calc _ ≤ ‖M‖ ^ 2 := hsum_op
      _ ≤ ((2 : ℝ) ^ n * blochNorm B) ^ 2 := pow_le_pow_left₀ (norm_nonneg M) hM_bound 2
      _ = ((2 : ℝ) ^ n / 16) ^ 2 * (16 * blochNorm B) ^ 2 := by ring
  exact le_of_mul_le_mul_left hle1 hc_pos

private lemma colSeq_dyadic_sum_sq_le_of_pos {B : UpperTriMatrix} (hB : B ∈ MatricialBloch)
    {n : ℕ} (hn : 0 < n) (m : ℕ+) :
    ∑ k ∈ dyadicBlock n, ‖colSeq B m k‖ ^ 2 ≤ (16 * blochNorm B) ^ 2 := by
  let r : ℝ := 1 - (2 : ℝ)⁻¹ ^ n
  have hr_half : (2 : ℝ)⁻¹ ^ n ≤ 1 / 2 := by
    calc (2 : ℝ)⁻¹ ^ n ≤ (2 : ℝ)⁻¹ ^ 1 := pow_le_pow_of_le_one (by positivity) (by norm_num) hn
      _ = 1 / 2 := by norm_num
  have hr0 : 0 ≤ r := by dsimp [r]; linarith
  have hr_ge_half : 1 / 2 ≤ r := by dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith [show (0 : ℝ) < (2 : ℝ)⁻¹ ^ n by positivity]
  have hlt : opENorm (matDeriv B r) < ⊤ := opENorm_matDeriv_lt_top hB hr0 hr1
  obtain ⟨M, hM⟩ := opENorm_lt_top_exists_representsOp hlt
  have hM_bound : ‖M‖ ≤ (2 : ℝ) ^ n * blochNorm B := by
    have h1 := one_sub_sq_mul_opNorm_matDeriv_le hB hr0 hr1 hM
    have h1r : 1 - r = ((2 : ℝ) ^ n)⁻¹ := by dsimp [r]; rw [inv_pow]; ring
    have h1r2 : (1 - r) * ‖M‖ ≤ blochNorm B := by
      calc (1 - r) * ‖M‖ ≤ (1 - r ^ 2) * ‖M‖ :=
            mul_le_mul_of_nonneg_right (by nlinarith [hr0, hr1]) (norm_nonneg M)
        _ ≤ blochNorm B := h1
    rw [h1r] at h1r2
    exact (inv_mul_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)).mp h1r2
  have hpow_ge : (1 / 16 : ℝ) ≤ r ^ (2 ^ (n + 1)) := by
    have hlog := log_one_sub_ge_of_le_half (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ n) hr_half
    change -(2 * Real.log 2) * (2 : ℝ)⁻¹ ^ n ≤ Real.log r at hlog
    have hr_pos : 0 < r := by linarith
    have hexp_ge : Real.log ((1 / 16 : ℝ)) ≤ ((2 ^ (n + 1) : ℕ) : ℝ) * Real.log r := by
      have h16 : Real.log (1 / 16 : ℝ) = -(4 * Real.log 2) := by
        rw [one_div, Real.log_inv, show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]
        norm_num
      have hmul : ((2 ^ (n + 1) : ℕ) : ℝ) * (-(2 * Real.log 2) * (2 : ℝ)⁻¹ ^ n) =
          -(4 * Real.log 2) := by
        push_cast; rw [pow_succ, inv_pow]; field_simp [(by positivity : (2 : ℝ) ^ n ≠ 0)]; ring
      calc Real.log (1 / 16 : ℝ) = -(4 * Real.log 2) := h16
        _ = ((2 ^ (n + 1) : ℕ) : ℝ) * (-(2 * Real.log 2) * (2 : ℝ)⁻¹ ^ n) := hmul.symm
        _ ≤ ((2 ^ (n + 1) : ℕ) : ℝ) * Real.log r :=
            mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)
    calc (1 / 16 : ℝ) = Real.exp (Real.log (1 / 16)) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp (((2 ^ (n + 1) : ℕ) : ℝ) * Real.log r) := Real.exp_le_exp.mpr hexp_ge
      _ = r ^ (2 ^ (n + 1)) := by rw [← Real.rpow_natCast, Real.rpow_def_of_pos hr_pos, mul_comm]
  let idx : ℕ → ℕ+ := fun k ↦ if h : k < (m : ℕ) then pnatSub m h else 1
  let fblock := (dyadicBlock n).filter (fun k ↦ k < (m : ℕ))
  let s : Finset ℕ+ := fblock.image idx
  have hsum_op : ∑ k ∈ fblock, ((2 : ℝ) ^ n / 16) ^ 2 * ‖colSeq B m k‖ ^ 2 ≤ ‖M‖ ^ 2 := by
    have hterm : ∀ k ∈ fblock,
        ((2 : ℝ) ^ n / 16) ^ 2 * ‖colSeq B m k‖ ^ 2 ≤ ‖opEntry M (idx k) m‖ ^ 2 := by
      intro k hk
      have hkf := Finset.mem_filter.mp hk
      have hk_mem := (dyadicBlock_of_pos hn ▸ Finset.mem_Ico).mp hkf.1
      have hk_pos : 1 ≤ k := Nat.one_le_two_pow.trans hk_mem.1
      have hk_ge : (2 : ℝ) ^ n ≤ k := by exact_mod_cast hk_mem.1
      have hrk_ge : (1 / 16 : ℝ) ≤ r ^ (k - 1) :=
        hpow_ge.trans (pow_le_pow_of_le_one hr0 hr1.le (by omega))
      have hfac_ge : (2 : ℝ) ^ n / 16 ≤ (k : ℝ) * r ^ (k - 1) := by nlinarith
      have hfac_norm : ‖((k : ℂ) * (r : ℂ) ^ (k - 1))‖ = (k : ℝ) * r ^ (k - 1) := by
        rw [norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0]
      have hidx : idx k = pnatSub m hkf.2 := dite_eq_left hkf.2
      have hentry : opEntry M (idx k) m =
          ((k : ℂ) * (r : ℂ) ^ (k - 1)) * colSeq B m k := by
        rw [hidx, hM (pnatSub m hkf.2) m, colSeq_apply_of_lt B m hkf.2]
        have hsm := shiftIndex_pnatSub m hkf.2
        change (matDeriv B r) (pnatSub m hkf.2) m =
          ((k : ℂ) * (r : ℂ) ^ (k - 1)) * diagEntry B k (pnatSub m hkf.2)
        conv_lhs => arg 3; rw [← hsm]
        rw [← diagEntry_def (matDeriv B r) k (pnatSub m hkf.2),
          diagEntry_matDeriv B r hk_pos (pnatSub m hkf.2)]
      rw [hentry, norm_mul, hfac_norm, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) hfac_ge 2) (sq_nonneg _)
    have hinj : Set.InjOn idx fblock := fun k₁ hk₁ k₂ hk₂ heq ↦ by
      have h1 := (Finset.mem_filter.mp hk₁).2
      have h2 := (Finset.mem_filter.mp hk₂).2
      have heq' : pnatSub m h1 = pnatSub m h2 := by
        simpa only [idx, dite_eq_left h1, dite_eq_left h2] using heq
      have hcoe := congrArg (fun x : ℕ+ ↦ (x : ℕ)) heq'
      simp only [pnatSub_coe] at hcoe
      omega
    calc ∑ k ∈ fblock, ((2 : ℝ) ^ n / 16) ^ 2 * ‖colSeq B m k‖ ^ 2
        ≤ ∑ k ∈ fblock, ‖opEntry M (idx k) m‖ ^ 2 := Finset.sum_le_sum hterm
      _ = ∑ j ∈ s, ‖opEntry M j m‖ ^ 2 :=
          (Finset.sum_image (f := fun j ↦ ‖opEntry M j m‖ ^ 2)
            (fun _ hx _ hy heq ↦ hinj hx hy heq)).symm
      _ ≤ ‖M‖ ^ 2 := opEntry_col_sq_sum_le M m s
  have hfilt : ∑ k ∈ dyadicBlock n, ‖colSeq B m k‖ ^ 2 =
      ∑ k ∈ fblock, ‖colSeq B m k‖ ^ 2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with h
    · rfl
    · rw [colSeq_apply_of_le B m (not_lt.mp h), norm_zero, zero_pow two_ne_zero]
  rw [hfilt]
  rw [← Finset.mul_sum] at hsum_op
  have hc_pos : (0 : ℝ) < ((2 : ℝ) ^ n / 16) ^ 2 := by positivity
  have hle1 : ((2 : ℝ) ^ n / 16) ^ 2 * ∑ k ∈ fblock, ‖colSeq B m k‖ ^ 2 ≤
      ((2 : ℝ) ^ n / 16) ^ 2 * (16 * blochNorm B) ^ 2 := by
    calc _ ≤ ‖M‖ ^ 2 := hsum_op
      _ ≤ ((2 : ℝ) ^ n * blochNorm B) ^ 2 := pow_le_pow_left₀ (norm_nonneg M) hM_bound 2
      _ = ((2 : ℝ) ^ n / 16) ^ 2 * (16 * blochNorm B) ^ 2 := by ring
  exact le_of_mul_le_mul_left hle1 hc_pos

/-- Uniform dyadic row estimate: uniformly over `n : ℕ` and `j : ℕ+`,
$\big(\sum_{k \in I_n} |b_k^{\,j}|^2\big)^{1/2} \le 16 \|B\|_{\mathcal{B}(D, \ell_2)}$. -/
theorem sqrt_sum_dyadicBlock_rowSeq_le {B : UpperTriMatrix} (hB : B ∈ MatricialBloch)
    (n : ℕ) (j : ℕ+) :
    Real.sqrt (∑ k ∈ dyadicBlock n, ‖rowSeq B j k‖ ^ 2) ≤ 16 * blochNorm B := by
  refine Real.sqrt_le_iff.mpr ⟨by have := blochNorm_nonneg B; positivity, ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [dyadicBlock_zero, Finset.sum_pair (by norm_num)]
    have h0 := norm_diagEntry_le_exp_mul_blochNorm hB 0 j
    have h1 := norm_diagEntry_le_exp_mul_blochNorm hB 1 j
    have hexp : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hle0 : ‖rowSeq B j 0‖ ≤ Real.exp 1 * blochNorm B := h0
    have hle1 : ‖rowSeq B j 1‖ ≤ Real.exp 1 * blochNorm B := h1
    calc ‖rowSeq B j 0‖ ^ 2 + ‖rowSeq B j 1‖ ^ 2
        ≤ (Real.exp 1 * blochNorm B) ^ 2 + (Real.exp 1 * blochNorm B) ^ 2 :=
            add_le_add (pow_le_pow_left₀ (norm_nonneg _) hle0 2)
              (pow_le_pow_left₀ (norm_nonneg _) hle1 2)
      _ = (2 * Real.exp 1 ^ 2) * blochNorm B ^ 2 := by ring
      _ ≤ 256 * blochNorm B ^ 2 := by
            gcongr; nlinarith [Real.exp_pos 1]
      _ = (16 * blochNorm B) ^ 2 := by ring
  · exact rowSeq_dyadic_sum_sq_le_of_pos hB hn j

/-- Uniform dyadic column estimate: uniformly over `n : ℕ` and `m : ℕ+`,
$\big(\sum_{k \in I_n} |C_m(B)_k|^2\big)^{1/2} \le 16 \|B\|_{\mathcal{B}(D, \ell_2)}$. -/
theorem sqrt_sum_dyadicBlock_colSeq_le {B : UpperTriMatrix} (hB : B ∈ MatricialBloch)
    (n : ℕ) (m : ℕ+) :
    Real.sqrt (∑ k ∈ dyadicBlock n, ‖colSeq B m k‖ ^ 2) ≤ 16 * blochNorm B := by
  refine Real.sqrt_le_iff.mpr ⟨by have := blochNorm_nonneg B; positivity, ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [dyadicBlock_zero, Finset.sum_pair (by norm_num)]
    have hc (k : ℕ) : ‖colSeq B m k‖ ≤ Real.exp 1 * blochNorm B := by
      by_cases hkm : k < (m : ℕ)
      · rw [colSeq_apply_of_lt B m hkm]
        exact norm_diagEntry_le_exp_mul_blochNorm hB k (pnatSub m hkm)
      · rw [colSeq_apply_of_le B m (not_lt.mp hkm), norm_zero]
        exact mul_nonneg (Real.exp_pos 1).le (blochNorm_nonneg B)
    have hexp : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    calc ‖colSeq B m 0‖ ^ 2 + ‖colSeq B m 1‖ ^ 2
        ≤ (Real.exp 1 * blochNorm B) ^ 2 + (Real.exp 1 * blochNorm B) ^ 2 :=
            add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hc 0) 2)
              (pow_le_pow_left₀ (norm_nonneg _) (hc 1) 2)
      _ = (2 * Real.exp 1 ^ 2) * blochNorm B ^ 2 := by ring
      _ ≤ 256 * blochNorm B ^ 2 := by
            gcongr; nlinarith [Real.exp_pos 1]
      _ = (16 * blochNorm B) ^ 2 := by ring
  · exact colSeq_dyadic_sum_sq_le_of_pos hB hn m

/-- Extended-real dyadic row bound for `B ∈ UpperTriMatrix`. -/
theorem ell2_dyadicBlock_rowSeq_le {B : UpperTriMatrix} (hB : B ∈ MatricialBloch)
    (n : ℕ) (j : ℕ+) :
    (∑ k ∈ dyadicBlock n, ‖rowSeq B j k‖ₑ ^ 2) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal 16 * blochENorm B := by
  have h1 : (∑ k ∈ dyadicBlock n, ‖rowSeq B j k‖ₑ ^ 2) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal (Real.sqrt (∑ k ∈ dyadicBlock n, ‖rowSeq B j k‖ ^ 2)) := by
    rw [Real.sqrt_eq_rpow,
      ← ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by norm_num),
      ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [h1, ← blochENorm_ofReal_blochNorm hB, ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (sqrt_sum_dyadicBlock_rowSeq_le hB n j)

/-- Extended-real dyadic column bound for `B ∈ UpperTriMatrix`. -/
theorem ell2_dyadicBlock_colSeq_le {B : UpperTriMatrix} (hB : B ∈ MatricialBloch)
    (n : ℕ) (m : ℕ+) :
    (∑ k ∈ dyadicBlock n, ‖colSeq B m k‖ₑ ^ 2) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal 16 * blochENorm B := by
  have h1 : (∑ k ∈ dyadicBlock n, ‖colSeq B m k‖ₑ ^ 2) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal (Real.sqrt (∑ k ∈ dyadicBlock n, ‖colSeq B m k‖ ^ 2)) := by
    rw [Real.sqrt_eq_rpow,
      ← ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by norm_num),
      ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [h1, ← blochENorm_ofReal_blochNorm hB, ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (sqrt_sum_dyadicBlock_colSeq_le hB n m)

end CoefficientEstimates

end Papers.arxiv_2607_17846
