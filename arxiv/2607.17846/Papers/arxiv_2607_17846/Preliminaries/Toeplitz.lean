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

public import Papers.arxiv_2607_17846.Preliminaries.Bloch

import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Bounded Representation Criterion, Scalar Bloch Space, and Toeplitz Matrices

This module proves a general criterion for boundedness of infinite matrices on
$\ell_2(\mathbb{N}^+)$ from finite quadratic-form estimates (`exists_representsOp_of_finset_bound`),
Hardy space $H^\infty(D)$ and scalar Bloch space $\mathcal{B}$ on the open unit disc $D$, defines
upper-triangular Toeplitz matrices $T(f)$, and proves the Toeplitz embeddings (`lem:toeplitz`):

* $\|T(f)\|_{B(\ell_2)} = \|f\|_{H^\infty}$ for every holomorphic $f$ on $D$;
* $T(f) \in \mathcal{B}(D, \ell_2) \iff f \in \mathcal{B}$ with
  $\|T(f)\|_{\mathcal{B}(D, \ell_2)} = \|f\|_{\mathcal{B}}$.

## Main declarations

* `Papers.«arxiv-2607.17846».exists_representsOp_of_finset_bound`: bounded representation on
  $\ell_2(\mathbb{N}^+)$ from finite bilinear bounds.
* `IsHInfty`, `hInftyENorm`, `hInftyNorm`, `scalarBlochENorm`, `IsScalarBloch`, `scalarBlochNorm`:
  scalar Hardy and Bloch spaces on the open unit disc.
* `taylorCoeff`, `toeplitzMatrix`, `toeplitzOfFun`: Taylor coefficients and Toeplitz matrices.
* `opENorm_toeplitzOfFun_eq_hInftyENorm`, `toeplitzOfFun_representsOp_of_isHInfty`,
  `blochENorm_toeplitzOfFun_eq_scalarBlochENorm`, `toeplitzOfFun_mem_matricialBloch_iff`:
  isometric Toeplitz embeddings of $H^\infty$ into $B(\ell_2)$ and $\mathcal{B}$ into
  $\mathcal{B}(D, \ell_2)$.

## Source correspondence

* `main-v3__2_.tex` (Section 2, Preliminaries):
  * Lemma 2.6: `opENorm_toeplitzOfFun_eq_hInftyENorm`,
    `toeplitzOfFun_representsOp_of_isHInfty`, `blochENorm_toeplitzOfFun_eq_scalarBlochENorm`,
    `toeplitzOfFun_mem_matricialBloch_iff`.
-/

public section

namespace Papers.arxiv_2607_17846

open Complex Filter MeasureTheory Metric Set Topology
open scoped BigOperators ENNReal InnerProductSpace NNReal Real

/-! ### Bounded operator representation from finite quadratic-form bounds -/

section FinsetExtension

private noncomputable def finsuppEmb : (ℕ+ →₀ ℂ) →ₗ[ℂ] ell2 :=
  Finsupp.linearCombination ℂ ell2Basis

private lemma finsuppEmb_apply (y : ℕ+ →₀ ℂ) (m : ℕ+) :
    finsuppEmb y m = y m := by
  rw [finsuppEmb, Finsupp.linearCombination_apply]
  change (∑ i ∈ y.support, y i • ell2Basis i) m = y m
  rw [lp.coeFn_sum, Finset.sum_apply]
  simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ell2Basis_apply]
  by_cases hm : m ∈ y.support
  · rw [Finset.sum_eq_single m (fun i _ hi ↦ by rw [ite_eq_right hi.symm, mul_zero])
      (fun h ↦ absurd hm h), ite_eq_left rfl, mul_one]
  · rw [Finset.sum_eq_zero fun i hi ↦ by
      have hmi : m ≠ i := fun h ↦ hm (h ▸ hi)
      rw [ite_eq_right hmi, mul_zero], Finsupp.notMem_support_iff.mp hm]

private lemma norm_finsuppEmb_sq (y : ℕ+ →₀ ℂ) :
    ‖finsuppEmb y‖ ^ 2 = ∑ m ∈ y.support, ‖y m‖ ^ 2 := by
  have hr := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (finsuppEmb y)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hr
  rw [hr]
  have heq : (fun m : ℕ+ ↦ ‖finsuppEmb y m‖ ^ 2) = fun m ↦ ‖y m‖ ^ 2 := by
    ext m; rw [finsuppEmb_apply]
  rw [heq, tsum_eq_sum]
  intro m hm
  rw [Finsupp.notMem_support_iff.mp hm, norm_zero, zero_pow two_ne_zero]

private lemma denseRange_finsuppEmb : DenseRange finsuppEmb := by
  have hspan : (Submodule.span ℂ (Set.range ell2Basis)).topologicalClosure = ⊤ := by
    have heq : ell2Basis = ⇑ell2HilbertBasis := by ext j; rfl
    rw [heq]
    exact ell2HilbertBasis.dense_span
  have hdense : Dense (Submodule.span ℂ (Set.range ell2Basis) : Set ell2) :=
    Submodule.dense_iff_topologicalClosure_eq_top.mpr hspan
  have hrange : Set.range finsuppEmb = (Submodule.span ℂ (Set.range ell2Basis) : Set ell2) := by
    ext v
    simp only [Set.mem_range, SetLike.mem_coe, finsuppEmb, ← LinearMap.mem_range,
      Finsupp.range_linearCombination]
  rw [DenseRange, hrange]
  exact hdense

/-- If an infinite matrix `A` satisfies a uniform bilinear bound on all finitely supported vectors
with constant `C ≥ 0`, then `A` represents a unique bounded linear operator `M : ell2 →L[ℂ] ell2`
with `‖M‖ ≤ C`. -/
theorem exists_representsOp_of_finset_bound {A : ℕ+ → ℕ+ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ (s t : Finset ℕ+) (x y : ℕ+ → ℂ),
      ‖∑ j ∈ s, ∑ m ∈ t, starRingEnd ℂ (x j) * A j m * y m‖ ≤
        C * Real.sqrt (∑ j ∈ s, ‖x j‖ ^ 2) * Real.sqrt (∑ m ∈ t, ‖y m‖ ^ 2)) :
    ∃ M : ell2 →L[ℂ] ell2, RepresentsOp A M ∧ ‖M‖ ≤ C := by
  have hcol_fin : ∀ (y : ℕ+ →₀ ℂ) (s : Finset ℕ+),
      ∑ j ∈ s, ‖∑ m ∈ y.support, A j m * y m‖ ^ 2 ≤
        C ^ 2 * ∑ m ∈ y.support, ‖y m‖ ^ 2 := by
    intro y s
    let x : ℕ+ → ℂ := fun j ↦ ∑ m ∈ y.support, A j m * y m
    set Sx : ℝ := ∑ j ∈ s, ‖x j‖ ^ 2
    set Sy : ℝ := ∑ m ∈ y.support, ‖y m‖ ^ 2
    have hSx_nn : 0 ≤ Sx := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hSy_nn : 0 ≤ Sy := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hre : (Sx : ℂ) = ∑ j ∈ s, starRingEnd ℂ (x j) * x j := by
      push_cast [Sx]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Complex.conj_mul']
    have hsum_eq : ∑ j ∈ s, starRingEnd ℂ (x j) * x j =
        ∑ j ∈ s, ∑ m ∈ y.support, starRingEnd ℂ (x j) * A j m * y m := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [x, Finset.mul_sum, mul_assoc]
    have hle_c : Sx ≤ C * Real.sqrt Sx * Real.sqrt Sy := by
      calc Sx = ‖(Sx : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hSx_nn]
        _ = ‖∑ j ∈ s, ∑ m ∈ y.support, starRingEnd ℂ (x j) * A j m * y m‖ := by
            rw [hre, hsum_eq]
        _ ≤ C * Real.sqrt Sx * Real.sqrt Sy := hbound s y.support x y
    rcases eq_or_lt_of_le hSx_nn with hzero | hpos
    · rw [← hzero]; exact mul_nonneg (sq_nonneg C) hSy_nn
    · have hsq_pos : 0 < Real.sqrt Sx := Real.sqrt_pos.mpr hpos
      have hdiv : Real.sqrt Sx ≤ C * Real.sqrt Sy := by
        have h1 : Real.sqrt Sx * Real.sqrt Sx ≤ (C * Real.sqrt Sy) * Real.sqrt Sx := by
          rw [Real.mul_self_sqrt hSx_nn]
          calc Sx ≤ C * Real.sqrt Sx * Real.sqrt Sy := hle_c
            _ = (C * Real.sqrt Sy) * Real.sqrt Sx := by ring
        exact le_of_mul_le_mul_right h1 hsq_pos
      calc Sx = (Real.sqrt Sx) ^ 2 := (Real.sq_sqrt hSx_nn).symm
        _ ≤ (C * Real.sqrt Sy) ^ 2 := pow_le_pow_left₀ hsq_pos.le hdiv 2
        _ = C ^ 2 * Sy := by rw [mul_pow, Real.sq_sqrt hSy_nn]
  have hcol_sum : ∀ y : ℕ+ →₀ ℂ, Summable fun j : ℕ+ ↦ ‖∑ m ∈ y.support, A j m * y m‖ ^ 2 := by
    intro y
    exact summable_of_sum_le (fun _ ↦ sq_nonneg _) (fun s ↦ hcol_fin y s)
  let Tfun : (ℕ+ →₀ ℂ) → ell2 := fun y ↦ ⟨fun j ↦ ∑ m ∈ y.support, A j m * y m,
    memℓp_gen (by simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hcol_sum y)⟩
  have hT_add : ∀ y₁ y₂ : ℕ+ →₀ ℂ, Tfun (y₁ + y₂) = Tfun y₁ + Tfun y₂ := by
    intro y₁ y₂; apply lp.ext; funext j
    change (∑ m ∈ (y₁ + y₂).support, A j m * (y₁ + y₂) m) =
      (∑ m ∈ y₁.support, A j m * y₁ m) + ∑ m ∈ y₂.support, A j m * y₂ m
    let u := y₁.support ∪ y₂.support
    have hu0 : (y₁ + y₂).support ⊆ u := Finsupp.support_add
    have hu1 : y₁.support ⊆ u := Finset.subset_union_left
    have hu2 : y₂.support ⊆ u := Finset.subset_union_right
    have heq (z : ℕ+ →₀ ℂ) (hz : z.support ⊆ u) :
        ∑ m ∈ z.support, A j m * z m = ∑ m ∈ u, A j m * z m :=
      Finset.sum_subset hz fun m _ hm ↦ by
        rw [Finsupp.notMem_support_iff.mp hm, mul_zero]
    rw [heq (y₁ + y₂) hu0, heq y₁ hu1, heq y₂ hu2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finsupp.add_apply, mul_add]
  have hT_smul : ∀ (c : ℂ) (y : ℕ+ →₀ ℂ), Tfun (c • y) = c • Tfun y := by
    intro c y; apply lp.ext; funext j
    change (∑ m ∈ (c • y).support, A j m * (c • y) m) = c * ∑ m ∈ y.support, A j m * y m
    have hsub : (c • y).support ⊆ y.support := Finsupp.support_smul
    rw [Finset.sum_subset hsub (fun m _ hm ↦ by
      rw [Finsupp.notMem_support_iff.mp hm, mul_zero]), Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finsupp.smul_apply, smul_eq_mul]; ring
  let T₀ : (ℕ+ →₀ ℂ) →ₗ[ℂ] ell2 := ⟨⟨Tfun, hT_add⟩, hT_smul⟩
  have hnorm_T₀ : ∀ y : ℕ+ →₀ ℂ, ‖T₀ y‖ ≤ C * ‖finsuppEmb y‖ := by
    intro y
    have hr := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (T₀ y)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hr
    have hts : ‖T₀ y‖ ^ 2 ≤ (C * ‖finsuppEmb y‖) ^ 2 := by
      rw [hr, mul_pow, norm_finsuppEmb_sq y]
      exact (hcol_sum y).tsum_le_of_sum_le fun s ↦ hcol_fin y s
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp hts
  let M : ell2 →L[ℂ] ell2 := T₀.extendOfNorm finsuppEmb
  refine ⟨M, fun j m ↦ ?_, T₀.opNorm_extendOfNorm_le denseRange_finsuppEmb hC hnorm_T₀⟩
  have hsingle : finsuppEmb (Finsupp.single m (1 : ℂ)) = ell2Basis m := by
    rw [finsuppEmb, Finsupp.linearCombination_single, one_smul]
  rw [opEntry_eq_apply, ← hsingle, LinearMap.extendOfNorm_eq denseRange_finsuppEmb ⟨C, hnorm_T₀⟩]
  change (∑ i ∈ (Finsupp.single m (1 : ℂ)).support, A j i * (Finsupp.single m (1 : ℂ)) i) = A j m
  simp

end FinsetExtension

/-! ### Scalar $H^\infty$, scalar Bloch space, and Toeplitz matrices (`lem:toeplitz`) -/

section ToeplitzEmbeddings

/-- Bounded holomorphic functions on the open unit disc $D = \{z \in \mathbb{C} : |z| < 1\}$. -/
@[expose] def IsHInfty (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f (ball 0 1) ∧ BddAbove (Set.range fun z : ball (0 : ℂ) 1 ↦ ‖f z‖)

/-- Extended $H^\infty$ norm $\sup_{z \in D} |f(z)|$ (set to `⊤` if `f` is not differentiable on
`ball 0 1`). -/
@[expose] noncomputable def hInftyENorm (f : ℂ → ℂ) : ℝ≥0∞ :=
  ⨅ (_ : DifferentiableOn ℂ f (ball 0 1)), ⨆ z : ball (0 : ℂ) 1, ‖f z‖ₑ

/-- Real-valued $H^\infty$ norm $\sup_{z \in D} |f(z)|$. -/
noncomputable def hInftyNorm (f : ℂ → ℂ) : ℝ := (hInftyENorm f).toReal

lemma hInftyENorm_eq_iSup {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) :
    hInftyENorm f = ⨆ z : ball (0 : ℂ) 1, ‖f z‖ₑ := by
  rw [hInftyENorm, iInf_pos hf]

lemma isHInfty_iff_hInftyENorm_lt_top (f : ℂ → ℂ) :
    IsHInfty f ↔ hInftyENorm f < ⊤ := by
  constructor
  · rintro ⟨hf, ⟨M, hM⟩⟩
    rw [hInftyENorm_eq_iSup hf]
    refine (iSup_le fun z ↦ ?_).trans_lt (ENNReal.ofReal_lt_top : ENNReal.ofReal M < ⊤)
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hM ⟨z, rfl⟩)
  · intro hlt
    by_cases hf : DifferentiableOn ℂ f (ball 0 1)
    · rw [hInftyENorm_eq_iSup hf] at hlt
      refine ⟨hf, (⨆ z : ball (0 : ℂ) 1, ‖f z‖ₑ).toReal, ?_⟩
      rintro _ ⟨z, rfl⟩
      have hle : ‖f z‖ₑ ≤ ⨆ w : ball (0 : ℂ) 1, ‖f w‖ₑ :=
        le_iSup (fun w : ball (0 : ℂ) 1 ↦ ‖f w‖ₑ) z
      rw [← ofReal_norm, ← ENNReal.ofReal_toReal hlt.ne] at hle
      exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hle
    · rw [hInftyENorm, iInf_neg hf] at hlt
      exact absurd hlt (lt_irrefl ⊤)

lemma hInftyENorm_ofReal_hInftyNorm {f : ℂ → ℂ} (hf : IsHInfty f) :
    ENNReal.ofReal (hInftyNorm f) = hInftyENorm f :=
  ENNReal.ofReal_toReal ((isHInfty_iff_hInftyENorm_lt_top f).mp hf).ne

lemma norm_apply_le_hInftyNorm {f : ℂ → ℂ} (hf : IsHInfty f) {w : ℂ} (hw : w ∈ ball 0 1) :
    ‖f w‖ ≤ hInftyNorm f := by
  have hlt := (isHInfty_iff_hInftyENorm_lt_top f).mp hf
  have hle : ‖f w‖ₑ ≤ hInftyENorm f := by
    rw [hInftyENorm_eq_iSup hf.1]
    exact le_iSup (fun z : ball (0 : ℂ) 1 ↦ ‖f z‖ₑ) ⟨w, hw⟩
  rw [← ofReal_norm, ← hInftyENorm_ofReal_hInftyNorm hf] at hle
  exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hle

/-- Extended scalar Bloch norm $\sup_{|z| < 1} (1 - |z|^2) |f'(z)| + |f(0)|$ (set to `⊤` if `f`
is not differentiable on `ball 0 1`). -/
@[expose] noncomputable def scalarBlochENorm (f : ℂ → ℂ) : ℝ≥0∞ :=
  ⨅ (_ : DifferentiableOn ℂ f (ball 0 1)),
    ((⨆ z : ball (0 : ℂ) 1, ENNReal.ofReal (1 - ‖(z : ℂ)‖ ^ 2) * ‖deriv f z‖ₑ) + ‖f 0‖ₑ)

/-- Predicate asserting that `f` belongs to the scalar Bloch space $\mathcal{B}$. -/
@[expose] def IsScalarBloch (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f (ball 0 1) ∧ scalarBlochENorm f < ⊤

/-- Real-valued scalar Bloch norm $\|f\|_{\mathcal{B}}$. -/
noncomputable def scalarBlochNorm (f : ℂ → ℂ) : ℝ := (scalarBlochENorm f).toReal

lemma scalarBlochENorm_eq {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) :
    scalarBlochENorm f =
      (⨆ z : ball (0 : ℂ) 1, ENNReal.ofReal (1 - ‖(z : ℂ)‖ ^ 2) * ‖deriv f z‖ₑ) + ‖f 0‖ₑ := by
  rw [scalarBlochENorm, iInf_pos hf]

lemma isScalarBloch_iff (f : ℂ → ℂ) : IsScalarBloch f ↔ scalarBlochENorm f < ⊤ := by
  constructor
  · exact fun h ↦ h.2
  · intro hlt; by_cases hf : DifferentiableOn ℂ f (ball 0 1)
    · exact ⟨hf, hlt⟩
    · rw [scalarBlochENorm, iInf_neg hf] at hlt
      exact absurd hlt (lt_irrefl ⊤)

/-- The `k`-th Taylor coefficient of `f` at the origin: $\widehat{f}(k) = f^{(k)}(0) / k!$. -/
@[expose] noncomputable def taylorCoeff (f : ℂ → ℂ) (k : ℕ) : ℂ :=
  iteratedDeriv k f 0 / (k.factorial : ℂ)

lemma taylorCoeff_def (f : ℂ → ℂ) (k : ℕ) :
    taylorCoeff f k = iteratedDeriv k f 0 / (k.factorial : ℂ) := rfl

lemma taylorCoeff_zero (f : ℂ → ℂ) : taylorCoeff f 0 = f 0 := by
  simp [taylorCoeff_def]

lemma hasSum_taylorCoeff_mul_pow {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    {w : ℂ} (hw : w ∈ ball 0 1) :
    HasSum (fun k : ℕ ↦ taylorCoeff f k * w ^ k) (f w) := by
  have hs := Complex.hasSum_taylorSeries_on_ball hf hw
  refine hs.congr_fun fun k ↦ ?_
  simp only [sub_zero, smul_eq_mul, taylorCoeff_def, div_eq_inv_mul]
  ring

private lemma summable_norm_taylorCoeff_mul_pow {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun k : ℕ ↦ ‖taylorCoeff f k‖ * r ^ k := by
  set s : ℝ := (r + 1) / 2
  have hs0 : 0 < s := by dsimp [s]; linarith
  have hrs : r < s := by dsimp [s]; linarith
  have hs1 : s < 1 := by dsimp [s]; linarith
  have hmem : (s : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hs0.le]; exact hs1
  have hhas := hasSum_taylorCoeff_mul_pow hf hmem
  have htend : Tendsto (fun k : ℕ ↦ ‖taylorCoeff f k * (s : ℂ) ^ k‖) atTop (𝓝 0) := by
    simpa using hhas.summable.tendsto_atTop_zero.norm
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend 1 zero_lt_one
  let C : ℝ := max 1 (∑ k ∈ Finset.range N, ‖taylorCoeff f k * (s : ℂ) ^ k‖)
  have hbd : ∀ k : ℕ, ‖taylorCoeff f k‖ * s ^ k ≤ C := fun k ↦ by
    have hk_eq : ‖taylorCoeff f k‖ * s ^ k = ‖taylorCoeff f k * (s : ℂ) ^ k‖ := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs0.le]
    rw [hk_eq]
    by_cases hk : N ≤ k
    · have := hN k hk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at this
      exact this.le.trans (le_max_left _ _)
    · have hklt : k ∈ Finset.range N := Finset.mem_range.mpr (not_le.mp hk)
      exact (Finset.single_le_sum (f := fun m ↦ ‖taylorCoeff f m * (s : ℂ) ^ m‖)
        (fun _ _ ↦ norm_nonneg _) hklt).trans (le_max_right (1 : ℝ) _)
  have hgeom : Summable fun k : ℕ ↦ C * (r / s) ^ k :=
    (summable_geometric_of_lt_one (div_nonneg hr0 hs0.le) ((div_lt_one hs0).mpr hrs)).mul_left C
  refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr0 k))
    (fun k ↦ ?_) hgeom
  have hmul : ‖taylorCoeff f k‖ * r ^ k = (‖taylorCoeff f k‖ * s ^ k) * (r / s) ^ k := by
    rw [mul_assoc, ← mul_pow, mul_div_cancel₀ _ hs0.ne']
  rw [hmul]
  exact mul_le_mul_of_nonneg_right (hbd k) (by positivity)

private lemma iteratedDeriv_comp_const_mul_at_zero (n : ℕ) :
    ∀ (g : ℂ → ℂ), DifferentiableOn ℂ g (ball 0 1) → ∀ c : ℂ,
      iteratedDeriv n (fun z ↦ g (c * z)) 0 = c ^ n * iteratedDeriv n g 0 := by
  induction n with
  | zero => intro g _ c; simp
  | succ n ih =>
    intro g hg c
    have hev : (fun z : ℂ ↦ deriv (fun w ↦ g (c * w)) z) =ᶠ[𝓝 0]
        fun z ↦ c * deriv g (c * z) := by
      have hmem : ∀ᶠ z in 𝓝 (0 : ℂ), c * z ∈ ball (0 : ℂ) 1 :=
        (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds
          (by simpa using ball_mem_nhds (0 : ℂ) zero_lt_one)
      filter_upwards [hmem] with z hz
      have hdiff : DifferentiableAt ℂ g (c * z) := hg.differentiableAt (isOpen_ball.mem_nhds hz)
      have h1 := (hdiff.hasDerivAt.comp z ((hasDerivAt_id z).const_mul c)).deriv
      change deriv (fun w ↦ g (c * w)) z = c * deriv g (c * z)
      rw [show (fun w ↦ g (c * w)) = g ∘ (c * ·) from rfl, h1]
      ring
    rw [iteratedDeriv_succ', EventuallyEq.iteratedDeriv_eq n hev, iteratedDeriv_const_mul_field,
      ih (deriv g) (hg.deriv isOpen_ball) c, iteratedDeriv_succ', pow_succ', mul_assoc]

private lemma taylorCoeff_mul_deriv_comp {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (r : ℝ) (k : ℕ) :
    taylorCoeff (fun z ↦ z * deriv f ((r : ℂ) * z)) k =
      if k = 0 then 0 else (k : ℂ) * taylorCoeff f k * (r : ℂ) ^ (k - 1) := by
  have hcd_df : ContDiffAt ℂ ⊤ (deriv f) 0 :=
    ((hf.deriv isOpen_ball).contDiffOn isOpen_ball).contDiffAt (ball_mem_nhds 0 zero_lt_one)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [taylorCoeff_def]
  · rw [ite_eq_right hk.ne', taylorCoeff_def, taylorCoeff_def]
    have hcd_comp : ContDiffAt ℂ k (fun z : ℂ ↦ deriv f ((r : ℂ) * z)) 0 := by
      have hcd_lin : ContDiffAt ℂ ⊤ (fun z : ℂ ↦ (r : ℂ) * z) 0 :=
        (contDiffAt_const (c := (r : ℂ))).mul contDiffAt_id
      have hcd_df0 : ContDiffAt ℂ ⊤ (deriv f) ((r : ℂ) * 0) := by simpa using hcd_df
      have hcd_top : ContDiffAt ℂ ⊤ (fun z : ℂ ↦ deriv f ((r : ℂ) * z)) 0 :=
        hcd_df0.comp (0 : ℂ) hcd_lin
      exact hcd_top.of_le le_top
    have hcd_id : ContDiffAt ℂ k (fun z : ℂ ↦ z) 0 := contDiffAt_id
    have hmul := iteratedDeriv_mul hcd_id hcd_comp
    change iteratedDeriv k ((fun z : ℂ ↦ z) * (fun z : ℂ ↦ deriv f ((r : ℂ) * z))) 0 /
        (k.factorial : ℂ) = _
    rw [hmul]
    have hsum : ∑ i ∈ Finset.range (k + 1), (k.choose i : ℂ) *
        iteratedDeriv i (fun a : ℂ ↦ a) 0 *
          iteratedDeriv (k - i) (fun z : ℂ ↦ deriv f ((r : ℂ) * z)) 0 =
        (k : ℂ) * iteratedDeriv (k - 1) (fun z : ℂ ↦ deriv f ((r : ℂ) * z)) 0 := by
      rw [Finset.sum_eq_single 1]
      · simp [Nat.choose_one_right]
      · intro i hi hne
        rw [iteratedDeriv_fun_id_zero, ite_eq_right hne, mul_zero, zero_mul]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    rw [show (∑ i ∈ Finset.range (k + 1), ↑(k.choose i) * iteratedDeriv i (fun x ↦ x) 0 *
        iteratedDeriv (k - i) (fun z ↦ deriv f (↑r * z)) 0) =
        ∑ i ∈ Finset.range (k + 1), (k.choose i : ℂ) * iteratedDeriv i (fun a : ℂ ↦ a) 0 *
          iteratedDeriv (k - i) (fun z : ℂ ↦ deriv f ((r : ℂ) * z)) 0 by rfl, hsum]
    have hcomp := iteratedDeriv_comp_const_mul_at_zero (k - 1) (deriv f) (hf.deriv isOpen_ball) r
    rw [hcomp, ← iteratedDeriv_succ', Nat.sub_add_cancel hk]
    have hfac : (k.factorial : ℂ) = (k : ℂ) * ((k - 1).factorial : ℂ) := by
      rw [← Nat.mul_factorial_pred hk.ne', Nat.cast_mul]
    rw [div_eq_mul_inv, div_eq_mul_inv, hfac]
    have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    have hne_fac : ((k - 1).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_pos (k - 1)).ne'
    field_simp [hk_ne, hne_fac]

/-- Upper-triangular Toeplitz matrix $T(c)_{j,m} = c_{m - j}$ for $j \le m$ and $0$ for $m < j$. -/
@[expose] def toeplitzMatrix (c : ℕ → ℂ) : UpperTriMatrix where
  toFun j m := if (j : ℕ) ≤ (m : ℕ) then c ((m : ℕ) - (j : ℕ)) else 0
  upper_tri' _ _ h := ite_eq_right (not_le_of_gt h)

@[simp, grind =]
lemma toeplitzMatrix_apply (c : ℕ → ℂ) (j m : ℕ+) :
    toeplitzMatrix c j m = if (j : ℕ) ≤ (m : ℕ) then c ((m : ℕ) - (j : ℕ)) else 0 := rfl

lemma toeplitzMatrix_apply_of_le (c : ℕ → ℂ) {j m : ℕ+} (h : (j : ℕ) ≤ (m : ℕ)) :
    toeplitzMatrix c j m = c ((m : ℕ) - (j : ℕ)) := by
  rw [toeplitzMatrix_apply, ite_eq_left h]

@[simp] lemma diagEntry_toeplitzMatrix (c : ℕ → ℂ) (k : ℕ) (l : ℕ+) :
    diagEntry (toeplitzMatrix c) k l = c k := by
  rw [diagEntry_def, toeplitzMatrix_apply_of_le c (by rw [shiftIndex_coe]; omega),
    shiftIndex_coe, Nat.add_sub_cancel_left]

/-- The upper-triangular Toeplitz matrix $T(f)$ associated to a function $f : \mathbb{C} \to
\mathbb{C}$ via its Taylor coefficients at the origin. -/
@[expose] noncomputable def toeplitzOfFun (f : ℂ → ℂ) : UpperTriMatrix :=
  toeplitzMatrix (taylorCoeff f)

lemma toeplitzOfFun_def (f : ℂ → ℂ) : toeplitzOfFun f = toeplitzMatrix (taylorCoeff f) := rfl

lemma diagEntry_toeplitzOfFun (f : ℂ → ℂ) (k : ℕ) (l : ℕ+) :
    diagEntry (toeplitzOfFun f) k l = taylorCoeff f k :=
  diagEntry_toeplitzMatrix (taylorCoeff f) k l

private lemma toeplitzOfFun_eigenvector {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    {M : ell2 →L[ℂ] ell2} (hM : RepresentsOp (toeplitzOfFun f) M)
    {w : ℂ} (hw : w ∈ ball 0 1) : ‖f w‖ ≤ ‖M‖ := by
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hw2 : ‖w‖ ^ 2 < 1 := by nlinarith [norm_nonneg w]
  have hgeom : Summable fun m : ℕ+ ↦ ‖w ^ ((m : ℕ) - 1)‖ ^ 2 := by
    have hnat : Summable fun m : ℕ ↦ (‖w‖ ^ 2) ^ m :=
      summable_geometric_of_lt_one (sq_nonneg _) hw2
    have hsub : Summable fun m : ℕ+ ↦ (‖w‖ ^ 2) ^ ((m : ℕ) - 1) := by
      have hinj : Function.Injective (fun m : ℕ+ ↦ (m : ℕ) - 1) := fun a b h ↦ by
        dsimp only at h
        have ha := a.pos; have hb := b.pos
        apply PNat.coe_inj.mp; omega
      exact hnat.comp_injective hinj
    refine hsub.congr fun m ↦ ?_
    rw [norm_pow, ← pow_mul, ← pow_mul, mul_comm]
  let u : ell2 := ⟨fun m : ℕ+ ↦ w ^ ((m : ℕ) - 1),
    memℓp_gen (by simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hgeom)⟩
  have hu_ne : u ≠ 0 := by
    intro h0
    have h1 := congrArg (fun x : ell2 ↦ x 1) h0
    change w ^ 0 = 0 at h1
    simp at h1
  have hu_norm : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  have hMu : M u = f w • u := by
    apply lp.ext; funext j
    have hhas : HasSum (fun m : ℕ+ ↦ u m • ell2Basis m) u := by
      have h := ell2HilbertBasis.hasSum_repr u
      refine h.congr_fun fun m ↦ ?_
      have hbas : ell2HilbertBasis m = ell2Basis m := rfl
      rw [HilbertBasis.repr_apply_apply, hbas, inner_ell2Basis_left]
    have hMsum : HasSum (fun m : ℕ+ ↦ u m • M (ell2Basis m)) (M u) := by
      have h1 := hhas.mapL M
      simpa only [map_smul] using h1
    have hj_sum : HasSum (fun m : ℕ+ ↦ u m * opEntry M j m) (M u j) := by
      have h1 := hMsum.mapL (innerSL ℂ (ell2Basis j))
      simp only [innerSL_apply_apply, inner_ell2Basis_left, inner_smul_right,
        ← opEntry_eq_apply] at h1
      exact h1
    have htail : HasSum (fun k : ℕ ↦ u (shiftIndex j k) * opEntry M j (shiftIndex j k))
        (f w * u j) := by
      have hft := (hasSum_taylorCoeff_mul_pow hf hw).mul_right (u j)
      refine hft.congr_fun fun k ↦ ?_
      rw [hM j (shiftIndex j k), toeplitzOfFun_def,
        toeplitzMatrix_apply_of_le (taylorCoeff f) (by rw [shiftIndex_coe]; omega),
        shiftIndex_coe, Nat.add_sub_cancel_left]
      change w ^ (j.1 + k - 1) * taylorCoeff f k = (taylorCoeff f k * w ^ k) * w ^ (j.1 - 1)
      have hj1 : 1 ≤ j.1 := j.pos
      rw [show j.1 + k - 1 = (j.1 - 1) + k by omega, pow_add]; ring
    have hshift : HasSum (fun m : ℕ+ ↦ u m * opEntry M j m) (f w * u j) := by
      refine (Function.Injective.hasSum_iff (shiftIndex_injective_right j) fun m hm ↦ ?_).mp htail
      have hlt : (m : ℕ) < (j : ℕ) := by
        by_contra hge
        have hle : (j : ℕ) ≤ (m : ℕ) := not_lt.mp hge
        exact hm ⟨(m : ℕ) - (j : ℕ), PNat.coe_inj.mp (by rw [shiftIndex_coe]; omega)⟩
      rw [hM j m, toeplitzOfFun_def, toeplitzMatrix_apply, ite_eq_right (not_le_of_gt hlt),
        mul_zero]
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hj_sum.unique hshift]
  have hle : ‖f w‖ * ‖u‖ ≤ ‖M‖ * ‖u‖ := by
    calc ‖f w‖ * ‖u‖ = ‖f w • u‖ := (norm_smul (f w) u).symm
      _ = ‖M u‖ := by rw [hMu]
      _ ≤ ‖M‖ * ‖u‖ := M.le_opNorm u
  exact le_of_mul_le_mul_right hle hu_norm

private lemma fourier_pow_eq (k : ℕ) (t : UnitAddCircle) :
    (AddCircle.toCircle t : ℂ) ^ k = fourier (k : ℤ) t := by
  rw [← fourier_one]
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, ← fourier_add]; norm_cast

private lemma unitAddCircle_mem_ball {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (t : UnitAddCircle) :
    (r : ℂ) * (AddCircle.toCircle t : ℂ) ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
    Circle.norm_coe, mul_one]
  exact hr1

private lemma toeplitzOfFun_finset_bound_of_isHInfty {f : ℂ → ℂ} (hf : IsHInfty f) :
    ∀ (s t : Finset ℕ+) (x y : ℕ+ → ℂ),
      ‖∑ j ∈ s, ∑ m ∈ t, starRingEnd ℂ (x j) * toeplitzOfFun f j m * y m‖ ≤
        hInftyNorm f * Real.sqrt (∑ j ∈ s, ‖x j‖ ^ 2) * Real.sqrt (∑ m ∈ t, ‖y m‖ ^ 2) := by
  intro s t x y
  have hr_bd : ∀ r : ℝ, 0 < r → r < 1 →
      ‖∑ j ∈ s, ∑ m ∈ t,
          starRingEnd ℂ (x j) * (toeplitzOfFun f j m * (r : ℂ) ^ ((m : ℕ) - (j : ℕ))) * y m‖ ≤
        hInftyNorm f * Real.sqrt (∑ j ∈ s, ‖x j‖ ^ 2) * Real.sqrt (∑ m ∈ t, ‖y m‖ ^ 2) := by
    intro r hr0 hr1
    let gcont : C(UnitAddCircle, ℂ) :=
      ⟨fun θ ↦ f ((r : ℂ) * (AddCircle.toCircle θ : ℂ)), by
        refine (hf.1.continuousOn.comp_continuous ?_ fun θ ↦
          unitAddCircle_mem_ball hr0.le hr1 θ)
        exact continuous_const.mul (continuous_subtype_val.comp AddCircle.continuous_toCircle)⟩
    let aLp : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)) :=
      ContinuousMap.toLp ∞ AddCircle.haarAddCircle ℂ gcont
    have ha_norm : ‖aLp‖ ≤ hInftyNorm f := by
      refine (Lp.norm_le_of_ae_bound (f := aLp) (C := hInftyNorm f)
        ENNReal.toReal_nonneg ?_).trans_eq (by simp)
      filter_upwards [ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ)
        (AddCircle.haarAddCircle (T := 1)) gcont] with θ hθ
      rw [hθ]
      exact norm_apply_le_hInftyNorm hf (unitAddCircle_mem_ball hr0.le hr1 θ)
    have hfc : ∀ n : ℤ,
        fourierCoeff aLp n =
          if 0 ≤ n then taylorCoeff f n.toNat * (r : ℂ) ^ n.toNat else 0 := by
      intro n
      have hcongr := fourierCoeff_congr_ae
        (ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) (AddCircle.haarAddCircle (T := 1)) gcont)
      rw [hcongr, fourierCoeff]
      let F : ℕ → UnitAddCircle → ℂ := fun k θ ↦
        (taylorCoeff f k * (r : ℂ) ^ k) * (fourier (-n) θ * fourier (k : ℤ) θ)
      have hF_int : ∀ k : ℕ, Integrable (F k) (AddCircle.haarAddCircle (T := 1)) := fun k ↦
        (continuous_const.mul ((fourier (-n)).continuous.mul
          (fourier (k : ℤ)).continuous)).integrable_of_hasCompactSupport (.of_compactSpace _)
      have hF_sum : Summable fun k : ℕ ↦ ∫ θ : UnitAddCircle, ‖F k θ‖
          ∂(AddCircle.haarAddCircle (T := 1)) := by
        have hconst : ∀ k : ℕ, (∫ θ : UnitAddCircle, ‖F k θ‖ ∂(AddCircle.haarAddCircle (T := 1))) =
            ‖taylorCoeff f k‖ * r ^ k := fun k ↦ by
          have heq : (fun θ : UnitAddCircle ↦ ‖F k θ‖) = fun _ ↦ ‖taylorCoeff f k‖ * r ^ k := by
            ext θ
            simp only [F, norm_mul, fourier_apply, Circle.norm_coe, mul_one, norm_pow,
              Complex.norm_real, Real.norm_of_nonneg hr0.le]
          rw [heq, integral_const, probReal_univ, one_smul]
        simp_rw [hconst]
        exact summable_norm_taylorCoeff_mul_pow hf.1 hr0.le hr1
      have hpoint : ∀ θ : UnitAddCircle,
          fourier (-n) θ • gcont θ = ∑' k : ℕ, F k θ := fun θ ↦ by
        have hhas := hasSum_taylorCoeff_mul_pow hf.1 (unitAddCircle_mem_ball hr0.le hr1 θ)
        have hmul := hhas.mul_left (fourier (-n) θ)
        change (fourier (-n)) θ * f ((r : ℂ) * (AddCircle.toCircle θ : ℂ)) = ∑' k : ℕ, F k θ
        rw [← hmul.tsum_eq]
        congr 1; ext k
        change (fourier (-n)) θ * (taylorCoeff f k * ((r : ℂ) * (AddCircle.toCircle θ : ℂ)) ^ k) =
          (taylorCoeff f k * (r : ℂ) ^ k) * (fourier (-n) θ * fourier (k : ℤ) θ)
        rw [mul_pow, fourier_pow_eq]; ring
      simp_rw [hpoint]
      rw [(hasSum_integral_of_summable_integral_norm hF_int hF_sum).tsum_eq.symm]
      have hint_term : ∀ k : ℕ,
          (∫ θ : UnitAddCircle, F k θ ∂(AddCircle.haarAddCircle (T := 1))) =
            (taylorCoeff f k * (r : ℂ) ^ k) * (if n = (k : ℤ) then 1 else 0) := fun k ↦ by
        simp only [F, integral_const_mul]
        congr 1
        have hff := congrFun (fourierCoeff_fourier (T := 1) (k : ℤ)) n
        simpa [fourierCoeff, smul_eq_mul, Pi.single_apply] using hff
      simp_rw [hint_term]
      by_cases hn : 0 ≤ n
      · rw [ite_eq_left hn, tsum_eq_single n.toNat]
        · have hnk : n = (n.toNat : ℤ) := (Int.toNat_of_nonneg hn).symm
          rw [ite_eq_left hnk, mul_one]
        · intro k hne
          have hnk : n ≠ (k : ℤ) := fun h ↦ hne (by omega)
          rw [ite_eq_right hnk, mul_zero]
      · rw [ite_eq_right hn]
        have hz : (fun k : ℕ ↦ (taylorCoeff f k * (r : ℂ) ^ k) *
            (if n = (k : ℤ) then 1 else 0)) = fun _ ↦ 0 := funext fun k ↦ by
          have hnk : n ≠ (k : ℤ) := by omega
          rw [ite_eq_right hnk, mul_zero]
        rw [hz, tsum_zero]
    let T_r := TauCeti.toeplitz aLp
    let u : TauCeti.HardySpace :=
      ∑ m ∈ t, starRingEnd ℂ (y m) • TauCeti.hardyBasis ((m : ℕ) - 1)
    let v : TauCeti.HardySpace :=
      ∑ j ∈ s, starRingEnd ℂ (x j) • TauCeti.hardyBasis ((j : ℕ) - 1)
    have hu_norm : ‖u‖ = Real.sqrt (∑ m ∈ t, ‖y m‖ ^ 2) := by
      have hsq : ‖u‖ ^ 2 = ∑ m ∈ t, ‖y m‖ ^ 2 := by
        have hor := orthonormal_iff_ite.mp
          (TauCeti.hardyBasis.orthonormal.comp _ (fun a b h ↦ by
            have ha := a.pos; have hb := b.pos
            apply PNat.coe_inj.mp; omega) :
            Orthonormal ℂ (fun m : ℕ+ ↦ TauCeti.hardyBasis ((m : ℕ) - 1)))
        rw [norm_sq_eq_re_inner (𝕜 := ℂ) u]
        simp only [u, inner_sum, sum_inner, inner_smul_left, inner_smul_right]
        simp_rw [show ∀ a b : ℕ+, ⟪TauCeti.hardyBasis ((a : ℕ) - 1),
            TauCeti.hardyBasis ((b : ℕ) - 1)⟫_ℂ = if a = b then 1 else 0 from hor]
        simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Complex.conj_conj, map_sum]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [ite_eq_left hm, Complex.conj_mul', ← Complex.ofReal_pow]
        rfl
      rw [← hsq, Real.sqrt_sq (norm_nonneg u)]
    have hv_norm : ‖v‖ = Real.sqrt (∑ j ∈ s, ‖x j‖ ^ 2) := by
      have hsq : ‖v‖ ^ 2 = ∑ j ∈ s, ‖x j‖ ^ 2 := by
        have hor := orthonormal_iff_ite.mp
          (TauCeti.hardyBasis.orthonormal.comp _ (fun a b h ↦ by
            have ha := a.pos; have hb := b.pos
            apply PNat.coe_inj.mp; omega) :
            Orthonormal ℂ (fun j : ℕ+ ↦ TauCeti.hardyBasis ((j : ℕ) - 1)))
        rw [norm_sq_eq_re_inner (𝕜 := ℂ) v]
        simp only [v, inner_sum, sum_inner, inner_smul_left, inner_smul_right]
        simp_rw [show ∀ a b : ℕ+, ⟪TauCeti.hardyBasis ((a : ℕ) - 1),
            TauCeti.hardyBasis ((b : ℕ) - 1)⟫_ℂ = if a = b then 1 else 0 from hor]
        simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Complex.conj_conj, map_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [ite_eq_left hj, Complex.conj_mul', ← Complex.ofReal_pow]
        rfl
      rw [← hsq, Real.sqrt_sq (norm_nonneg v)]
    have hinner : ⟪u, T_r v⟫_ℂ =
        ∑ j ∈ s, ∑ m ∈ t,
          starRingEnd ℂ (x j) * (toeplitzOfFun f j m * (r : ℂ) ^ ((m : ℕ) - (j : ℕ))) * y m := by
      dsimp only [u, v]
      rw [sum_inner]
      simp_rw [inner_smul_left, Complex.conj_conj, map_sum, map_smul, inner_sum, inner_smul_right,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
      rw [TauCeti.inner_hardyBasis_toeplitz_hardyBasis, hfc]
      have hj1 : 1 ≤ (j : ℕ) := j.pos
      have hm1 : 1 ≤ (m : ℕ) := m.pos
      rw [show (((m : ℕ) - 1 : ℕ) : ℤ) - (((j : ℕ) - 1 : ℕ) : ℤ) = (m : ℤ) - (j : ℤ) by omega]
      by_cases hjm : (j : ℕ) ≤ (m : ℕ)
      · have hnn : (0 : ℤ) ≤ (m : ℤ) - (j : ℤ) := by omega
        have hnat : ((m : ℤ) - (j : ℤ)).toNat = (m : ℕ) - (j : ℕ) := by omega
        rw [ite_eq_left hnn, hnat, toeplitzOfFun_def, toeplitzMatrix_apply_of_le _ hjm]
        ring
      · have hneg : ¬ (0 : ℤ) ≤ (m : ℤ) - (j : ℤ) := by omega
        rw [ite_eq_right hneg, toeplitzOfFun_def, toeplitzMatrix_apply, ite_eq_right hjm, zero_mul]
        ring
    calc ‖∑ j ∈ s, ∑ m ∈ t,
            starRingEnd ℂ (x j) * (toeplitzOfFun f j m * (r : ℂ) ^ ((m : ℕ) - (j : ℕ))) * y m‖
        = ‖⟪u, T_r v⟫_ℂ‖ := by rw [hinner]
      _ ≤ ‖u‖ * ‖T_r v‖ := norm_inner_le_norm _ _
      _ ≤ ‖u‖ * (‖T_r‖ * ‖v‖) := by gcongr; exact T_r.le_opNorm v
      _ ≤ ‖u‖ * (‖aLp‖ * ‖v‖) := by gcongr; exact TauCeti.norm_toeplitz_le aLp
      _ ≤ Real.sqrt (∑ m ∈ t, ‖y m‖ ^ 2) * (hInftyNorm f * Real.sqrt (∑ j ∈ s, ‖x j‖ ^ 2)) := by
          rw [hu_norm, hv_norm]; gcongr
      _ = hInftyNorm f * Real.sqrt (∑ j ∈ s, ‖x j‖ ^ 2) * Real.sqrt (∑ m ∈ t, ‖y m‖ ^ 2) := by
          ring
  let seq : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 2)
  have htend_r : Tendsto seq atTop (𝓝 1) := by
    have hdiv : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun k ↦ by
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring_nf
    simpa [seq] using tendsto_const_nhds.sub hdiv
  let Φ : ℝ → ℝ := fun r ↦ ‖∑ j ∈ s, ∑ m ∈ t,
    starRingEnd ℂ (x j) * (toeplitzOfFun f j m * (r : ℂ) ^ ((m : ℕ) - (j : ℕ))) * y m‖
  have hΦ_cont : Continuous Φ := by dsimp [Φ]; fun_prop
  have htend_sum : Tendsto (fun k : ℕ ↦ Φ (seq k)) atTop (𝓝 (Φ 1)) :=
    (hΦ_cont.continuousAt (x := 1)).tendsto.comp htend_r
  simpa [Φ] using le_of_tendsto htend_sum (Eventually.of_forall fun k ↦
    hr_bd (seq k) (by dsimp [seq]; rw [sub_pos, div_lt_one (by positivity)]; linarith)
      (by dsimp [seq]; linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 2) by positivity]))

/-- Extended Toeplitz operator norm identity: for every holomorphic function `f` on `ball 0 1`,
$\|T(f)\|_{B(\ell_2)} = \|f\|_{H^\infty}$ in $\mathbb{R}_{\ge 0}^\infty$. -/
theorem opENorm_toeplitzOfFun_eq_hInftyENorm {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) :
    opENorm (toeplitzOfFun f) = hInftyENorm f := by
  apply le_antisymm
  · by_cases hinf : IsHInfty f
    · obtain ⟨M, hM_rep, hM_norm⟩ := exists_representsOp_of_finset_bound ENNReal.toReal_nonneg
        (toeplitzOfFun_finset_bound_of_isHInfty hinf)
      rw [opENorm_eq_enorm_of_representsOp hM_rep, ← hInftyENorm_ofReal_hInftyNorm hinf,
        ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal hM_norm
    · have htop : hInftyENorm f = ⊤ := by
        by_contra hne
        exact hinf ((isHInfty_iff_hInftyENorm_lt_top f).mpr (lt_top_iff_ne_top.mpr hne))
      rw [htop]; exact le_top
  · rw [hInftyENorm_eq_iSup hf]
    refine iSup_le fun w ↦ ?_
    by_cases hop : opENorm (toeplitzOfFun f) < ⊤
    · obtain ⟨M, hM⟩ := opENorm_lt_top_iff.mp hop
      rw [opENorm_eq_enorm_of_representsOp hM, ← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (toeplitzOfFun_eigenvector hf hM w.2)
    · simp only [not_lt, top_le_iff] at hop; rw [hop]; exact le_top

/-- Bounded Toeplitz representation: if $f \in H^\infty(D)$, then $T(f)$ represents a bounded
operator on $\ell_2$ with $\|T(f)\|_{B(\ell_2)} = \|f\|_{H^\infty}$. -/
theorem toeplitzOfFun_representsOp_of_isHInfty {f : ℂ → ℂ} (hf : IsHInfty f) :
    ∃ M : ell2 →L[ℂ] ell2, RepresentsOp (toeplitzOfFun f) M ∧ ‖M‖ = hInftyNorm f := by
  have hlt : opENorm (toeplitzOfFun f) < ⊤ := by
    rw [opENorm_toeplitzOfFun_eq_hInftyENorm hf.1]
    exact (isHInfty_iff_hInftyENorm_lt_top f).mp hf
  obtain ⟨M, hM⟩ := opENorm_lt_top_iff.mp hlt
  refine ⟨M, hM, ?_⟩
  have he := opENorm_toeplitzOfFun_eq_hInftyENorm hf.1
  rw [opENorm_eq_enorm_of_representsOp hM, ← hInftyENorm_ofReal_hInftyNorm hf,
    ← ofReal_norm] at he
  exact (ENNReal.ofReal_eq_ofReal_iff (norm_nonneg M) ENNReal.toReal_nonneg).mp he

private lemma matDeriv_toeplitzOfFun {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) (r : ℝ) :
    matDeriv (toeplitzOfFun f) r = toeplitzOfFun (fun z ↦ z * deriv f ((r : ℂ) * z)) := by
  ext j m
  change matDeriv (toeplitzOfFun f) r j m = toeplitzOfFun (fun z ↦ z * deriv f ((r : ℂ) * z)) j m
  rw [matDeriv_def]
  simp_rw [toeplitzOfFun_def, toeplitzMatrix_apply]
  by_cases hlt : (j : ℕ) < (m : ℕ)
  · have hle : (j : ℕ) ≤ (m : ℕ) := hlt.le
    have hk_ne : (m : ℕ) - (j : ℕ) ≠ 0 := by omega
    rw [ite_eq_left hlt]
    simp_rw [ite_eq_left hle]
    rw [taylorCoeff_mul_deriv_comp hf r ((m : ℕ) - (j : ℕ)), ite_eq_right hk_ne]
  · rw [ite_eq_right hlt]
    by_cases heq : (j : ℕ) ≤ (m : ℕ)
    · have h0 : (m : ℕ) - (j : ℕ) = 0 := by omega
      simp_rw [ite_eq_left heq]
      rw [h0, taylorCoeff_zero]; simp
    · simp_rw [ite_eq_right heq]

/-- Extended Toeplitz Bloch norm equality: for every holomorphic $f$ on $D$,
$\|T(f)\|_{\mathcal{B}(D, \ell_2)} = \|f\|_{\mathcal{B}}$ in $\mathbb{R}_{\ge 0}^\infty$. -/
theorem blochENorm_toeplitzOfFun_eq_scalarBlochENorm {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) :
    blochENorm (toeplitzOfFun f) = scalarBlochENorm f := by
  have hderiv_diff : DifferentiableOn ℂ (deriv f) (ball 0 1) := hf.deriv isOpen_ball
  have h0 : diagOpENorm (toeplitzOfFun f) 0 = ‖f 0‖ₑ := by
    rw [diagOpENorm_eq_iSup_enorm]
    simp only [diagEntry_toeplitzOfFun, taylorCoeff_zero]
    exact ciSup_const
  have hgr_diff : ∀ r : Set.Ico (0 : ℝ) 1,
      DifferentiableOn ℂ (fun z ↦ z * deriv f (((r : ℝ) : ℂ) * z)) (ball 0 1) := by
    intro r
    refine differentiableOn_id.mul (hderiv_diff.comp (differentiableOn_const _ |>.mul
      differentiableOn_id) fun z hz ↦ ?_)
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg r.2.1]
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    nlinarith [r.2.2, norm_nonneg z]
  have hgr_norm : ∀ r : Set.Ico (0 : ℝ) 1,
      opENorm (matDeriv (toeplitzOfFun f) r) =
        ⨆ z : ball (0 : ℂ) 1, ‖z.1 * deriv f (((r : ℝ) : ℂ) * z.1)‖ₑ := by
    intro r
    rw [matDeriv_toeplitzOfFun hf r, opENorm_toeplitzOfFun_eq_hInftyENorm (hgr_diff r),
      hInftyENorm_eq_iSup (hgr_diff r)]
  rw [blochENorm_def, scalarBlochENorm_eq hf, h0]
  congr 1
  apply le_antisymm
  · refine iSup_le fun r ↦ ?_
    rw [hgr_norm r, ENNReal.mul_iSup]
    refine iSup_le fun z ↦ ?_
    let w : ℂ := ((r : ℝ) : ℂ) * z.1
    have hw : w ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff]
      dsimp [w]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg r.2.1]
      have hz1 : ‖z.1‖ < 1 := mem_ball_zero_iff.mp z.2
      nlinarith [r.2.2, norm_nonneg z.1]
    have hnorm_w : ‖w‖ ≤ (r : ℝ) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg r.2.1]
      exact mul_le_of_le_one_right r.2.1 (mem_ball_zero_iff.mp z.2).le
    have h1w : 1 - (r : ℝ) ^ 2 ≤ 1 - ‖w‖ ^ 2 := by
      nlinarith [norm_nonneg w, r.2.1]
    have hzw : ‖z.1 * deriv f (((r : ℝ) : ℂ) * z.1)‖ₑ ≤ ‖deriv f w‖ₑ := by
      rw [← ofReal_norm, ← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (mem_ball_zero_iff.mp z.2).le
    calc ENNReal.ofReal (1 - (r : ℝ) ^ 2) * ‖z.1 * deriv f (((r : ℝ) : ℂ) * z.1)‖ₑ
        ≤ ENNReal.ofReal (1 - ‖w‖ ^ 2) * ‖deriv f w‖ₑ :=
            mul_le_mul (ENNReal.ofReal_le_ofReal h1w) hzw zero_le zero_le
      _ ≤ ⨆ u : ball (0 : ℂ) 1, ENNReal.ofReal (1 - ‖(u : ℂ)‖ ^ 2) * ‖deriv f u‖ₑ :=
            le_iSup (fun u : ball (0 : ℂ) 1 ↦ ENNReal.ofReal (1 - ‖(u : ℂ)‖ ^ 2) * ‖deriv f u‖ₑ)
              ⟨w, hw⟩
  · refine iSup_le fun w ↦ ?_
    set L := ⨆ r : Set.Ico (0 : ℝ) 1,
      ENNReal.ofReal (1 - (r : ℝ) ^ 2) * opENorm (matDeriv (toeplitzOfFun f) r)
    by_cases hw0 : w.1 = 0
    · rw [hw0, norm_zero, sq, mul_zero, sub_zero, ENNReal.ofReal_one, one_mul]
      have h0le : ∀ t : ℝ, 0 < t → t < 1 → ENNReal.ofReal t * ‖deriv f 0‖ₑ ≤ L := fun t ht0 ht1 ↦ by
        let z : ball (0 : ℂ) 1 := ⟨(t : ℂ), by
          rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg ht0.le]; exact ht1⟩
        have hz_eq : ‖z.1 * deriv f (((0 : ℝ) : ℂ) * z.1)‖ₑ = ENNReal.ofReal t * ‖deriv f 0‖ₑ := by
          simp [z, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ht0.le,
            ENNReal.ofReal_mul ht0.le]
        calc ENNReal.ofReal t * ‖deriv f 0‖ₑ
            = ENNReal.ofReal (1 - (0 : ℝ) ^ 2) * ‖z.1 * deriv f (((0 : ℝ) : ℂ) * z.1)‖ₑ := by
              rw [hz_eq]; norm_num
          _ ≤ ENNReal.ofReal (1 - (0 : ℝ) ^ 2) * opENorm (matDeriv (toeplitzOfFun f) 0) := by
              rw [hgr_norm ⟨0, le_rfl, zero_lt_one⟩]
              gcongr
              exact le_iSup (fun u : ball (0 : ℂ) 1 ↦
                ‖u.1 * deriv f (((0 : ℝ) : ℂ) * u.1)‖ₑ) z
          _ ≤ L := le_iSup (fun r : Set.Ico (0 : ℝ) 1 ↦
                ENNReal.ofReal (1 - (r : ℝ) ^ 2) * opENorm (matDeriv (toeplitzOfFun f) r))
              ⟨0, le_rfl, zero_lt_one⟩
      have htend : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (1 - 1 / ((k : ℝ) + 2)) * ‖deriv f 0‖ₑ)
          atTop (𝓝 ‖deriv f 0‖ₑ) := by
        have hseq_nn : ∀ k : ℕ, 0 ≤ 1 - 1 / ((k : ℝ) + 2) := fun k ↦ by
          rw [sub_nonneg, div_le_one (by positivity)]
          linarith [Nat.cast_nonneg (α := ℝ) k]
        have heq : (fun k : ℕ ↦ ENNReal.ofReal (1 - 1 / ((k : ℝ) + 2)) * ‖deriv f 0‖ₑ) =
            fun k : ℕ ↦ ENNReal.ofReal ((1 - 1 / ((k : ℝ) + 2)) * ‖deriv f 0‖) := funext fun k ↦ by
          rw [← ofReal_norm, ENNReal.ofReal_mul (hseq_nn k)]
        rw [heq, ← ofReal_norm]
        refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
        have hdiv : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun k ↦ by
            simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring_nf
        simpa using ((tendsto_const_nhds (x := (1 : ℝ)).sub hdiv).mul_const ‖deriv f 0‖)
      exact le_of_tendsto htend (Eventually.of_forall fun k ↦
        h0le (1 - 1 / ((k : ℝ) + 2))
          (by rw [sub_pos, div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k])
          (by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 2) by positivity]))
    · have hw_pos : 0 < ‖w.1‖ := norm_pos_iff.mpr hw0
      have hw_lt : ‖w.1‖ < 1 := mem_ball_zero_iff.mp w.2
      have hle_t : ∀ t : ℝ, ‖w.1‖ < t → t < 1 →
          ENNReal.ofReal ((1 - (‖w.1‖ / t) ^ 2) * t) * ‖deriv f w.1‖ₑ ≤ L := fun t hwt ht1 ↦ by
        have ht_pos : 0 < t := hw_pos.trans hwt
        let r_val : ℝ := ‖w.1‖ / t
        have hr0 : 0 ≤ r_val := div_nonneg hw_pos.le ht_pos.le
        have hr1 : r_val < 1 := (div_lt_one ht_pos).mpr hwt
        let r : Set.Ico (0 : ℝ) 1 := ⟨r_val, hr0, hr1⟩
        let z : ball (0 : ℂ) 1 := ⟨((t / ‖w.1‖ : ℝ) : ℂ) * w.1, by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
            div_mul_cancel₀ _ hw_pos.ne']
          exact ht1⟩
        have hrz : ((r : ℝ) : ℂ) * z.1 = w.1 := by
          change ((‖w.1‖ / t : ℝ) : ℂ) * (((t / ‖w.1‖ : ℝ) : ℂ) * w.1) = w.1
          rw [← mul_assoc, ← Complex.ofReal_mul]
          have h1 : (‖w.1‖ / t) * (t / ‖w.1‖) = 1 := by field_simp [ht_pos.ne', hw_pos.ne']
          rw [h1, Complex.ofReal_one, one_mul]
        have hz_norm : ‖z.1 * deriv f (((r : ℝ) : ℂ) * z.1)‖ₑ =
            ENNReal.ofReal t * ‖deriv f w.1‖ₑ := by
          rw [hrz, eNorm_mul]
          congr 1
          rw [← ofReal_norm, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
            div_mul_cancel₀ _ hw_pos.ne']
        have hr2_nn : 0 ≤ 1 - r_val ^ 2 := by nlinarith [hr0, hr1]
        calc ENNReal.ofReal ((1 - (‖w.1‖ / t) ^ 2) * t) * ‖deriv f w.1‖ₑ
            = ENNReal.ofReal (1 - r_val ^ 2) * (ENNReal.ofReal t * ‖deriv f w.1‖ₑ) := by
              rw [ENNReal.ofReal_mul hr2_nn, mul_assoc]
          _ = ENNReal.ofReal (1 - (r : ℝ) ^ 2) * ‖z.1 * deriv f (((r : ℝ) : ℂ) * z.1)‖ₑ := by
              rw [hz_norm]
          _ ≤ ENNReal.ofReal (1 - (r : ℝ) ^ 2) * opENorm (matDeriv (toeplitzOfFun f) r) := by
              rw [hgr_norm r]
              gcongr
              exact le_iSup (fun u : ball (0 : ℂ) 1 ↦
                ‖u.1 * deriv f (((r : ℝ) : ℂ) * u.1)‖ₑ) z
          _ ≤ L := le_iSup (fun r : Set.Ico (0 : ℝ) 1 ↦
                ENNReal.ofReal (1 - (r : ℝ) ^ 2) * opENorm (matDeriv (toeplitzOfFun f) r)) r
      let seq : ℕ → ℝ := fun k ↦ 1 - (1 - ‖w.1‖) / ((k : ℝ) + 2)
      have hseq_gt : ∀ k : ℕ, ‖w.1‖ < seq k := fun k ↦ by
        dsimp [seq]
        have hpos : 0 < 1 - ‖w.1‖ := sub_pos.mpr hw_lt
        have hdiv : (1 - ‖w.1‖) / ((k : ℝ) + 2) < 1 - ‖w.1‖ :=
          div_lt_self hpos (by linarith [Nat.cast_nonneg (α := ℝ) k])
        linarith
      have hseq_lt : ∀ k : ℕ, seq k < 1 := fun k ↦ by
        dsimp [seq]
        have hpos : 0 < (1 - ‖w.1‖) / ((k : ℝ) + 2) :=
          div_pos (sub_pos.mpr hw_lt) (by positivity)
        linarith
      have htend_seq : Tendsto seq atTop (𝓝 1) := by
        have hdiv : Tendsto (fun k : ℕ ↦ (1 - ‖w.1‖) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
          have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat.comp
            (tendsto_add_atTop_nat 1)).const_mul (1 - ‖w.1‖)
          simpa [div_eq_mul_inv] using h1.congr fun k ↦ by
            simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
        simpa [seq] using tendsto_const_nhds.sub hdiv
      have htend_fac : Tendsto (fun k : ℕ ↦
            ENNReal.ofReal ((1 - (‖w.1‖ / seq k) ^ 2) * seq k) * ‖deriv f w.1‖ₑ) atTop
          (𝓝 (ENNReal.ofReal (1 - ‖w.1‖ ^ 2) * ‖deriv f w.1‖ₑ)) := by
        have hfac_nn : ∀ k : ℕ, 0 ≤ (1 - (‖w.1‖ / seq k) ^ 2) * seq k := fun k ↦ by
          have hs_pos : 0 < seq k := (norm_nonneg w.1).trans_lt (hseq_gt k)
          have hdiv1 : ‖w.1‖ / seq k < 1 := (div_lt_one hs_pos).mpr (hseq_gt k)
          have hdiv0 : 0 ≤ ‖w.1‖ / seq k := div_nonneg (norm_nonneg w.1) hs_pos.le
          exact mul_nonneg (by nlinarith) hs_pos.le
        have heq : (fun k : ℕ ↦
              ENNReal.ofReal ((1 - (‖w.1‖ / seq k) ^ 2) * seq k) * ‖deriv f w.1‖ₑ) =
            fun k : ℕ ↦ ENNReal.ofReal (((1 - (‖w.1‖ / seq k) ^ 2) * seq k) * ‖deriv f w.1‖) :=
          funext fun k ↦ by rw [← ofReal_norm, ENNReal.ofReal_mul (hfac_nn k)]
        rw [heq, ← ofReal_norm, ← ENNReal.ofReal_mul (by nlinarith [norm_nonneg w.1, hw_lt])]
        refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
        have hlim : Tendsto (fun k : ℕ ↦ (1 - (‖w.1‖ / seq k) ^ 2) * seq k) atTop
            (𝓝 ((1 - (‖w.1‖ / 1) ^ 2) * 1)) :=
          ((tendsto_const_nhds.sub
            ((tendsto_const_nhds.div htend_seq one_ne_zero).pow 2)).mul htend_seq)
        simpa using hlim.mul_const ‖deriv f w.1‖
      exact le_of_tendsto htend_fac
        (Eventually.of_forall fun k ↦ hle_t (seq k) (hseq_gt k) (hseq_lt k))

/-- Toeplitz Bloch membership equivalence: for a function $f$ holomorphic on $D$,
$T(f) \in \mathcal{B}(D, \ell_2) \iff f \in \mathcal{B}$. -/
theorem toeplitzOfFun_mem_matricialBloch_iff {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) :
    toeplitzOfFun f ∈ MatricialBloch ↔ IsScalarBloch f := by
  rw [mem_matricialBloch_iff, isScalarBloch_iff, blochENorm_toeplitzOfFun_eq_scalarBlochENorm hf]

/-- Toeplitz Bloch isometry: for $f \in \mathcal{B}$,
$\|T(f)\|_{\mathcal{B}(D, \ell_2)} = \|f\|_{\mathcal{B}}$. -/
theorem blochNorm_toeplitzOfFun_eq_scalarBlochNorm {f : ℂ → ℂ} (hf : IsScalarBloch f) :
    blochNorm (toeplitzOfFun f) = scalarBlochNorm f := by
  have he := blochENorm_toeplitzOfFun_eq_scalarBlochENorm hf.1
  have hmem : toeplitzOfFun f ∈ MatricialBloch :=
    mem_matricialBloch_iff.mpr (he.symm ▸ hf.2)
  have hof : ENNReal.ofReal (blochNorm (toeplitzOfFun f)) =
      ENNReal.ofReal (scalarBlochNorm f) := by
    rw [blochENorm_ofReal_blochNorm hmem, he]
    exact (ENNReal.ofReal_toReal hf.2.ne).symm
  exact (ENNReal.ofReal_eq_ofReal_iff (blochNorm_nonneg _) ENNReal.toReal_nonneg).mp hof

end ToeplitzEmbeddings

end Papers.arxiv_2607_17846
