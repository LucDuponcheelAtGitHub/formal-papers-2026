module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Wei, Xufeng Cai, Jelena Diakonikolas,
   "Adaptive Delayed-Update Cyclic Algorithm for Variational Inequalities", arXiv:2603.29128
   (v1), https://arxiv.org/abs/2603.29128. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_29128.GlobalComplexity
public import Papers.arxiv_2603_29128.SaddlePointSVM

import Mathlib.Analysis.Convex.Continuous
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Matrix.GramFactorization

/-!
# Genuine-Carrier Counterexamples for Statement Discrepancies

Self-contained genuine-carrier counterexamples on `TotalVec d` verifying all standing and local
hypotheses of the corresponding statements in `arXiv:2603.29128v1`
(`main.tex`).

## Main declarations

- `Papers.arxiv_2603_29128.counterexample_theorem_bound_gap`: canonical two-block skew-symmetric
  saddle-point operator $\mathbf{F}(x, y) = (y, -x)$ with $g \equiv 0$ ($\mu = 0$),
  $\boldsymbol{\Lambda} = \mathbf{I}_2$, $(\beta, \gamma, \rho) = (4/5, 1/5, 6/5)$, and
  $\mathbf{u}_0 = (1, 0)$ initialized via `backtrackOutputStep`, refuting Theorem 4.4
  (`main.tex:1084-1091`) at $K = 1$, $\mathbf{u} = (20, 0)$.
- `Papers.arxiv_2603_29128.counterexample_shifted_gmvi_iterate_invariance`: one-block strongly
  monotone instance $\mathbf{F}(\mathbf{u}) = \mathbf{u}$, $g \equiv 0$ ($\mu = 1$,
  $\mathbf{u}^* = \mathbf{0}$) refuting iterate invariance of the shifted GMVI (`main.tex:1145`, as
  well as the $\frac{\mu}{2}$ variant) already at $k = 1$.
- `Papers.arxiv_2603_29128.counterexample_lemma_robust_init_repeat_count`: one-block $1$-Lipschitz
  instance with $L_{\mathrm{pr}} = \widehat{L}_{\mathrm{pr}} = 1$ and $s_{\mathrm{pr}} = s_\infty$
  showing $N_{\mathrm{bt}} = 1 > \lceil \log_2(s_{\mathrm{pr}} / s_\infty) \rceil = 0$ (Lemma 5.1,
  `main.tex:1206-1211`).
- `Papers.arxiv_2603_29128.counterexample_global_convergence_initial_excursion`: two-block
  monotone symmetric linear operator $\mathbf{F}(x, y) = (x + y, x + y)$ with $\mu = 10^{-5} > 0$,
  $L = \widehat{L} = 2$, $\mathbf{u}_0 = (1, -1)$, and $a_0 = 10^5$ exhibiting an initial $k = 2$
  excursion $J = \{2, \dots, 26\}$ at horizon $K = 26$ refuting both inequalities of `Eq. (5.8)`
  (`main.tex:1345-1346`).

## Source correspondence

Read against `main.tex` (`arXiv:2603.29128v1`):
- Theorem 4.4 (`main.tex:1084-1091, 1098, 1117`):
  `counterexample_theorem_bound_gap`.
- Shifted GMVI discussion (`main.tex:1140-1146`): `counterexample_shifted_gmvi_iterate_invariance`.
- Lemma 5.1 (`main.tex:1194-1213`):
  `counterexample_lemma_robust_init_repeat_count`.
- Theorem 5.3 and `Eq. (5.8)` (`main.tex:1336-1348`):
  `counterexample_global_convergence_initial_excursion`.

## Formalization Notes

Documents the genuine-carrier counterexamples accompanying `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_29128

open Set BigOperators
open scoped Matrix InnerProductSpace RealInnerProductSpace

/-! ### Shared Private Helpers for Unit-Metric Quadratic Regularizers and Coordinates -/

private lemma isPosBlockDiag_ones {m : ℕ} {d : Fin m → ℕ} :
    IsPosBlockDiag (d := d) (fun _ _ ↦ (1 : ℝ)) :=
  isPosBlockDiag_iff.mpr fun _ _ ↦ zero_lt_one

private lemma blockDiag_ones {m : ℕ} {d : Fin m → ℕ} (i : Fin m) :
    blockDiag (d := d) (fun _ _ ↦ (1 : ℝ)) i = 1 := by
  rw [blockDiag_def, Matrix.diagonal_one]

private lemma concatDiag_ones {m : ℕ} {d : Fin m → ℕ} :
    concatDiag (d := d) (fun _ _ ↦ (1 : ℝ)) = 1 := by
  rw [concatDiag_def, Matrix.diagonal_one]

private lemma concatDiagInv_ones {m : ℕ} {d : Fin m → ℕ} :
    concatDiagInv (d := d) (fun _ _ ↦ (1 : ℝ)) = 1 := by
  rw [concatDiagInv_def]; simp only [inv_one, Matrix.diagonal_one]

private lemma weightedNorm_concatDiag_ones {m : ℕ} {d : Fin m → ℕ} (u : TotalVec d) :
    Matrix.weightedNorm (concatDiag (fun _ _ ↦ (1 : ℝ))) u = ‖u‖ := by
  rw [concatDiag_ones, Matrix.weightedNorm_one]

private lemma weightedNorm_concatDiagInv_ones {m : ℕ} {d : Fin m → ℕ} (u : TotalVec d) :
    Matrix.weightedNorm (concatDiagInv (fun _ _ ↦ (1 : ℝ))) u = ‖u‖ := by
  rw [concatDiagInv_ones, Matrix.weightedNorm_one]

private lemma toEuclideanLin_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : EuclideanSpace ℝ ι) : (1 : Matrix ι ι ℝ).toEuclideanLin x = x := by
  ext j; change ((1 : Matrix ι ι ℝ) *ᵥ x.ofLp) j = x.ofLp j; rw [Matrix.one_mulVec]

private lemma ereal_sum_coe {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ∑ i ∈ s, (f i : EReal) = ((∑ i ∈ s, f i : ℝ) : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, EReal.coe_add]

private lemma strongConvexOn_quad {ι : Type*} [Fintype ι] (c : ℝ) :
    StrongConvexOn Set.univ c (fun v : EuclideanSpace ℝ ι ↦ (c / 2) * ‖v‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hb_eq : b = 1 - a := by linarith
  subst hb_eq
  have hcomb := norm_sq_affine_comb x y a
  linarith [show (c / 2) * (a * ‖x‖ ^ 2 + (1 - a) * ‖y‖ ^ 2 - a * (1 - a) * ‖x - y‖ ^ 2) =
      a * (c / 2 * ‖x‖ ^ 2) + (1 - a) * (c / 2 * ‖y‖ ^ 2) -
        a * (1 - a) * (c / 2 * ‖x - y‖ ^ 2) by ring,
    congrArg ((c / 2) * ·) hcomb]

private lemma blockStronglyConvexReg_ones_quad {m : ℕ} {d : Fin m → ℕ} {c : ℝ} (hc : 0 ≤ c) :
    BlockStronglyConvexReg (d := d) (fun _ _ ↦ (1 : ℝ))
      (fun _ v ↦ (((c / 2) * ‖v‖ ^ 2 : ℝ) : EReal)) c where
  posDiag := isPosBlockDiag_ones
  mu_nonneg := hc
  proper _ := TauCeti.isProper_coe _
  convex_epigraph i := by
    have hcvx : ConvexOn ℝ Set.univ (fun v : BlockVec d i ↦ (c / 2) * ‖v‖ ^ 2) := by
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
      have hsc := (strongConvexOn_quad (ι := Fin (d i)) c).2 (mem_univ x) (mem_univ y) ha hb hab
      simp only [smul_eq_mul] at hsc ⊢
      have hnn : 0 ≤ a * b * (c / 2 * ‖x - y‖ ^ 2) := by positivity
      linarith
    simpa only [Set.mem_univ, ↓reduceIte] using
      (TauCeti.convexOn_iff_convex_epigraph_ite (Ω := Set.univ)
        (u := fun v : BlockVec d i ↦ (c / 2) * ‖v‖ ^ 2)).mp hcvx
  lsc _ := (continuous_coe_real_ereal.comp (by fun_prop : Continuous _)).lowerSemicontinuous
  subgrad_strongConvex i u v ζ hζ hu := by
    have hsc := TauCeti.isStrongConvexEReal_coe (strongConvexOn_quad (ι := Fin (d i)) c)
    have hsub := TauCeti.toReal_add_inner_add_half_mul_norm_sq_le_of_mem_subdifferential hsc hζ hu
    rwa [blockDiag_ones, Matrix.weightedNorm_one, real_inner_comm]

private lemma blockStronglyConvexReg_ones_zero {m : ℕ} {d : Fin m → ℕ} :
    BlockStronglyConvexReg (d := d) (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ (0 : EReal)) 0 := by
  convert blockStronglyConvexReg_ones_quad (m := m) (d := d) (c := 0) le_rfl using 2
  ext _; simp

private lemma blockSumEReal_ones_quad {m : ℕ} {d : Fin m → ℕ} (c : ℝ) :
    blockSumEReal (d := d) (fun _ v ↦ (((c / 2) * ‖v‖ ^ 2 : ℝ) : EReal)) =
      fun u ↦ (((c / 2) * ‖u‖ ^ 2 : ℝ) : EReal) := by
  ext u
  have hnorm : ‖u‖ ^ 2 = ∑ i : Fin m, ‖blockExtract u i‖ ^ 2 := by
    simpa only [concatDiag_ones, blockDiag_ones, Matrix.weightedNorm_one] using
      weightedNorm_concatDiag_sq (d := d) isPosBlockDiag_ones u
  rw [blockSumEReal_def, hnorm, Finset.mul_sum, ereal_sum_coe]

private lemma blockSumEReal_zero_const {m : ℕ} {d : Fin m → ℕ} :
    blockSumEReal (d := d) (fun _ _ ↦ (0 : EReal)) = fun _ ↦ (0 : EReal) := by
  ext u; simp [blockSumEReal_def]

private lemma proxLinearStep_ones_quad {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M = 1) {a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c)
    (fBar u : EuclideanSpace ℝ ι) :
    proxLinearStep M a fBar (fun v ↦ (((c / 2) * ‖v‖ ^ 2 : ℝ) : EReal)) u =
      (1 + a * c)⁻¹ • (u - a • fBar) := by
  subst hM
  set g : EuclideanSpace ℝ ι → EReal := fun v ↦ (((c / 2) * ‖v‖ ^ 2 : ℝ) : EReal)
  set φ := proxLinearObj a fBar g
  let q : EuclideanSpace ℝ ι → ℝ := fun v ↦ a * ⟪fBar, v⟫_ℝ + (a * c / 2) * ‖v‖ ^ 2
  have hφ_eq : φ = fun v ↦ (q v : EReal) := by
    ext v; simp only [φ, g, q, proxLinearObj_def, ← EReal.coe_mul, ← EReal.coe_add]; congr 1; ring
  have hpos1 : Matrix.PosDef (1 : Matrix ι ι ℝ) := by
    rw [← Matrix.diagonal_one]; exact Matrix.posDef_diagonal_iff.mpr fun _ ↦ zero_lt_one
  have hq_conv : ConvexOn ℝ Set.univ q := by
    refine ⟨convex_univ, fun x _ y _ t s ht hs hts ↦ ?_⟩
    simp only [q, smul_eq_mul, inner_add_right, real_inner_smul_right]
    obtain rfl : s = 1 - t := by linarith
    have hc_mul := congrArg ((a * c / 2) * ·) (norm_sq_affine_comb x y t)
    have hnn : 0 ≤ (a * c / 2) * (t * (1 - t) * ‖x - y‖ ^ 2) := by positivity
    linarith [show (a * c / 2) * (t * ‖x‖ ^ 2 + (1 - t) * ‖y‖ ^ 2 - t * (1 - t) * ‖x - y‖ ^ 2) =
      t * (a * c / 2 * ‖x‖ ^ 2) + (1 - t) * (a * c / 2 * ‖y‖ ^ 2) -
        (a * c / 2) * (t * (1 - t) * ‖x - y‖ ^ 2) by ring]
  have hconv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | φ p.1 ≤ p.2} := by
    rw [hφ_eq]
    simpa only [Set.mem_univ, ↓reduceIte] using
      (TauCeti.convexOn_iff_convex_epigraph_ite (Ω := Set.univ) (u := q)).mp hq_conv
  have hlsc : LowerSemicontinuous φ := by
    rw [hφ_eq]
    exact (continuous_coe_real_ereal.comp (by fun_prop : Continuous q)).lowerSemicontinuous
  set xStar := (1 + a * c)⁻¹ • (u - a • fBar)
  have h1ac : 0 < 1 + a * c := by positivity
  rw [proxLinearStep_def]; symm
  refine TauCeti.eq_variableMetricProx_of_mem_variableMetricProxSet hpos1
    (hφ_eq ▸ TauCeti.isProper_coe q) hconv hlsc
    (TauCeti.mem_variableMetricProxSet_iff.mpr fun z ↦ ?_)
  rw [TauCeti.variableMetricProxObj_one, TauCeti.variableMetricProxObj_one, hφ_eq,
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
  dsimp only [q]
  set w := z - xStar
  have hz : z = xStar + w := (add_sub_cancel xStar z).symm
  have hzu' : xStar + w - u = (xStar - u) + w := by abel
  have hstat : a • fBar + (a * c) • xStar + (xStar - u) = 0 := by
    have hmul : (1 + a * c) • xStar = u - a • fBar := smul_inv_smul₀ h1ac.ne' _
    calc a • fBar + (a * c) • xStar + (xStar - u)
        = (1 + a * c) • xStar - (u - a • fBar) := by module
      _ = 0 := by rw [hmul, sub_self]
  have hinner0 : ⟪a • fBar + (a * c) • xStar + (xStar - u), w⟫_ℝ = 0 := by
    rw [hstat, inner_zero_left]
  rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left] at hinner0
  have hw_nn : 0 ≤ (1 + a * c) / 2 * ‖w‖ ^ 2 := by positivity
  rw [hz, hzu', inner_add_right, norm_add_sq_real xStar w, norm_add_sq_real (xStar - u) w]
  linarith

private lemma proxLinearStep_ones_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M = 1) {a : ℝ} (ha : 0 < a) (fBar u : EuclideanSpace ℝ ι) :
    proxLinearStep M a fBar (fun _ ↦ (0 : EReal)) u = u - a • fBar := by
  have hg : (fun _ : EuclideanSpace ℝ ι ↦ (0 : EReal)) =
      fun v ↦ ((((0 : ℝ) / 2) * ‖v‖ ^ 2 : ℝ) : EReal) := by ext _; simp
  rw [hg, proxLinearStep_ones_quad hM ha le_rfl]; simp

/-! ### Default Hyperparameter Constants `(4/5, 1/5, 6/5)` -/

private lemma default_aducaRhoZero : aducaRhoZero (4 / 5) (1 / 5) (6 / 5) = 144 / 125 := by
  rw [aducaRhoZero_def]; norm_num

private lemma default_aducaEta_sq : aducaEta (4 / 5) (1 / 5) ^ 2 = 9 / 41 := by
  rw [aducaEta_sq validHyperparams_default]; norm_num

private lemma default_aducaTau : aducaTau (4 / 5) (1 / 5) (6 / 5) = 2646 / 3271 := by
  rw [aducaTau_def, aducaRhoZero_def]; norm_num

private lemma default_aducaConstC_sq :
    aducaConstC (4 / 5) (1 / 5) (6 / 5) ^ 2 = 5832 / 670555 := by
  rw [aducaConstC_def, mul_pow, div_pow, mul_pow, default_aducaEta_sq, default_aducaTau,
    Real.sq_sqrt (by norm_num)]; norm_num

private lemma default_aducaConstChat_sq :
    aducaConstChat (4 / 5) (1 / 5) (6 / 5) ^ 2 = 3375 / 536444 := by
  rw [aducaConstChat_def, mul_pow, div_pow, default_aducaEta_sq, default_aducaTau,
    Real.sq_sqrt (by norm_num)]; norm_num

private lemma default_aducaConstChat_bounds :
    (79 / 1000 : ℝ) < aducaConstChat (4 / 5) (1 / 5) (6 / 5) ∧
      aducaConstChat (4 / 5) (1 / 5) (6 / 5) < 2 / 25 ∧
      aducaConstChat (4 / 5) (1 / 5) (6 / 5) ≤ aducaConstC (4 / 5) (1 / 5) (6 / 5) ∧
      aducaConstC (4 / 5) (1 / 5) (6 / 5) < 1 / 2 := by
  have hChat_pos := aducaConstChat_pos validHyperparams_default
  have hC_pos := aducaConstC_pos validHyperparams_default
  have hChat_sq := default_aducaConstChat_sq
  have hC_sq := default_aducaConstC_sq
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith [show (79 / 1000 : ℝ) ^ 2 < 3375 / 536444 by norm_num]
  · nlinarith [show (3375 / 536444 : ℝ) < (2 / 25 : ℝ) ^ 2 by norm_num]
  · nlinarith [show (3375 / 536444 : ℝ) ≤ 5832 / 670555 by norm_num]
  · nlinarith [show (5832 / 670555 : ℝ) < (1 / 2 : ℝ) ^ 2 by norm_num]

/-! ### Coordinate Helpers on Two-Block `(1, 1)` and One-Block `(1)` Spaces -/

private lemma ofLp_single_zero (r : ℝ) :
    (EuclideanSpace.single 0 r : EuclideanSpace ℝ (Fin 1)).ofLp 0 = r := by simp

private lemma totalVec_svmDim_ext {dx n : ℕ} {u v : TotalVec (svmDim dx n)}
    (h0 : blockExtract u 0 = blockExtract v 0)
    (h1 : blockExtract u 1 = blockExtract v 1) : u = v := by
  rw [← svmPair_blockExtract u, ← svmPair_blockExtract v, h0, h1]

private def vec2 (x y : ℝ) : TotalVec (svmDim 1 1) :=
  svmPair (EuclideanSpace.single 0 x) (EuclideanSpace.single 0 y)

private lemma blockExtract_vec2_zero (x y : ℝ) :
    blockExtract (vec2 x y) 0 = EuclideanSpace.single 0 x := blockExtract_svmPair_zero _ _

private lemma blockExtract_vec2_one (x y : ℝ) :
    blockExtract (vec2 x y) 1 = EuclideanSpace.single 0 y := blockExtract_svmPair_one _ _

private lemma vec2_zero : vec2 0 0 = 0 := by
  refine totalVec_svmDim_ext ?_ ?_ <;> (ext j; fin_cases j; simp [vec2])

private lemma vec2_add (x₁ y₁ x₂ y₂ : ℝ) :
    vec2 x₁ y₁ + vec2 x₂ y₂ = vec2 (x₁ + x₂) (y₁ + y₂) := by
  refine totalVec_svmDim_ext ?_ ?_ <;> (ext j; fin_cases j; simp [vec2])

private lemma vec2_sub (x₁ y₁ x₂ y₂ : ℝ) :
    vec2 x₁ y₁ - vec2 x₂ y₂ = vec2 (x₁ - x₂) (y₁ - y₂) := by
  refine totalVec_svmDim_ext ?_ ?_ <;> (ext j; fin_cases j; simp [vec2])

private lemma vec2_smul (c x y : ℝ) : c • vec2 x y = vec2 (c * x) (c * y) := by
  refine totalVec_svmDim_ext ?_ ?_ <;> (ext j; fin_cases j; simp [vec2])

private lemma eq_vec2 (u : TotalVec (svmDim 1 1)) :
    u = vec2 ((blockExtract u 0).ofLp 0) ((blockExtract u 1).ofLp 0) := by
  refine totalVec_svmDim_ext ?_ ?_ <;> (ext j; fin_cases j; simp [vec2])

private lemma norm_fin1_sq (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ ^ 2 = v.ofLp 0 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]

private lemma inner_fin1 (u v : EuclideanSpace ℝ (Fin 1)) : ⟪u, v⟫_ℝ = u.ofLp 0 * v.ofLp 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one, star_trivial, mul_comm]

private lemma norm_vec2_sq (x y : ℝ) : ‖vec2 x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  have h := weightedNorm_concatDiag_sq (d := svmDim 1 1) isPosBlockDiag_ones (vec2 x y)
  rw [concatDiag_ones, Matrix.weightedNorm_one, Fin.sum_univ_two, blockDiag_ones, blockDiag_ones,
    Matrix.weightedNorm_one, Matrix.weightedNorm_one, blockExtract_vec2_zero, blockExtract_vec2_one,
    norm_fin1_sq, norm_fin1_sq] at h
  simpa using h

private lemma norm_vec2_eq_of_sq {x y r : ℝ} (hr : 0 ≤ r) (h : x ^ 2 + y ^ 2 = r ^ 2) :
    ‖vec2 x y‖ = r := by
  nlinarith [norm_vec2_sq x y, norm_nonneg (vec2 x y)]

private lemma norm_vec2_le_of_sq {x₁ y₁ c x₂ y₂ : ℝ} (hc : 0 ≤ c)
    (h : x₁ ^ 2 + y₁ ^ 2 ≤ c ^ 2 * (x₂ ^ 2 + y₂ ^ 2)) :
    ‖vec2 x₁ y₁‖ ≤ c * ‖vec2 x₂ y₂‖ := by
  have hsq : ‖vec2 x₁ y₁‖ ^ 2 ≤ (c * ‖vec2 x₂ y₂‖) ^ 2 := by
    rw [mul_pow, norm_vec2_sq, norm_vec2_sq]; exact h
  nlinarith [norm_nonneg (vec2 x₁ y₁), mul_nonneg hc (norm_nonneg (vec2 x₂ y₂))]

private lemma inner_vec2 (x₁ y₁ x₂ y₂ : ℝ) :
    ⟪vec2 x₁ y₁, vec2 x₂ y₂⟫_ℝ = x₁ * x₂ + y₁ * y₂ := by
  rw [inner_totalVec_svmDim, blockExtract_vec2_zero, blockExtract_vec2_zero,
    blockExtract_vec2_one, blockExtract_vec2_one, inner_fin1, inner_fin1]; simp

private lemma cyclicHybrid_vec2_zero (x₁ y₁ x₂ y₂ : ℝ) :
    cyclicHybrid (vec2 x₁ y₁) (vec2 x₂ y₂) 0 = vec2 x₂ y₂ :=
  cyclicHybrid_zero_fin _ _ (by decide)

private lemma cyclicHybrid_vec2_one (x₁ y₁ x₂ y₂ : ℝ) :
    cyclicHybrid (vec2 x₁ y₁) (vec2 x₂ y₂) 1 = vec2 x₁ y₂ := by
  refine totalVec_svmDim_ext ?_ ?_
  · rw [blockExtract_cyclicHybrid_of_lt _ _ (by decide : (0 : Fin 2) < 1),
      blockExtract_vec2_zero, blockExtract_vec2_zero]
  · rw [blockExtract_cyclicHybrid_of_le _ _ (le_rfl : (1 : Fin 2) ≤ 1),
      blockExtract_vec2_one, blockExtract_vec2_one]

/-! ### 1. Counterexample to the Ergodic-Gap and Distance Bound at $K = 1$ -/

private abbrev lamTwo : ∀ i : Fin 2, Fin (svmDim 1 1 i) → ℝ := fun _ _ ↦ 1
private abbrev zeroRegTwo : ∀ i : Fin 2, BlockVec (svmDim 1 1) i → EReal := fun _ _ ↦ 0

private def skewOp (u : TotalVec (svmDim 1 1)) : TotalVec (svmDim 1 1) :=
  svmPair (blockExtract u 1) (-blockExtract u 0)

private lemma skewOp_vec2 (x y : ℝ) : skewOp (vec2 x y) = vec2 y (-x) := by
  refine totalVec_svmDim_ext ?_ ?_ <;> (ext j; fin_cases j; simp [skewOp, vec2])

private lemma delayedCyclicOp_skewOp_vec2 (x₁ y₁ x₂ y₂ : ℝ) :
    delayedCyclicOp skewOp (vec2 x₁ y₁) (vec2 x₂ y₂) = vec2 y₂ (-x₁) := by
  refine totalVec_svmDim_ext ?_ ?_
  · rw [blockExtract_delayedCyclicOp, blockOp_def, cyclicHybrid_vec2_zero, skewOp_vec2,
      blockExtract_vec2_zero, blockExtract_vec2_zero]
  · rw [blockExtract_delayedCyclicOp, blockOp_def, cyclicHybrid_vec2_one, skewOp_vec2]

private lemma skewOp_gmviSolution_iff (uStar : TotalVec (svmDim 1 1)) :
    IsGMVISolution skewOp (blockSumEReal zeroRegTwo) uStar ↔ uStar = 0 := by
  rw [isGMVISolution_iff, blockSumEReal_zero_const]
  constructor
  · intro hsol
    rw [eq_vec2 uStar] at hsol ⊢
    set x := (blockExtract uStar 0).ofLp 0
    set y := (blockExtract uStar 1).ofLp 0
    have htest := hsol (vec2 (-y) x)
    rw [skewOp_vec2, neg_neg, vec2_sub, inner_vec2] at htest
    simp only [sub_zero, add_zero, EReal.coe_nonneg] at htest
    have hxy0 : x = 0 ∧ y = 0 := by constructor <;> nlinarith [sq_nonneg x, sq_nonneg y]
    rw [hxy0.1, hxy0.2, vec2_zero]
  · rintro rfl w
    dsimp only
    rw [sub_zero, sub_zero, add_zero, eq_vec2 w, skewOp_vec2, inner_vec2, EReal.coe_nonneg]
    linarith

private lemma skewOp_globalDualLipschitz : GlobalDualLipschitz lamTwo skewOp 1 1 where
  L_pos := zero_lt_one
  hatL_pos := zero_lt_one
  lip_full w₁ w₂ := by
    rw [weightedNorm_concatDiagInv_ones, weightedNorm_concatDiag_ones,
      eq_vec2 w₁, eq_vec2 w₂, skewOp_vec2, skewOp_vec2, vec2_sub, vec2_sub]
    exact norm_vec2_le_of_sq zero_le_one (by linarith)
  lip_delayed w₁ w₂ := by
    rw [weightedNorm_concatDiagInv_ones, weightedNorm_concatDiag_ones,
      eq_vec2 w₁, eq_vec2 w₂, skewOp_vec2, delayedCyclicOp_skewOp_vec2, vec2_sub, vec2_sub]
    exact norm_vec2_le_of_sq zero_le_one (by nlinarith)

/-- Genuine-carrier counterexample on the two-block Euclidean space $\mathbb{R} \oplus \mathbb{R}$
with unit scaling $\boldsymbol{\Lambda} = \mathbf{I}_2$, canonical skew-symmetric saddle-point
operator $\mathbf{F}(x, y) = (y, -x)$, zero regularizer $g \equiv 0$ ($\mu = 0$), default
hyperparameters $(\beta, \gamma, \rho) = (4/5, 1/5, 6/5)$, and initial point $\mathbf{u}_0 = (1,
0)$ initialized via backtracking: all standing problem, initialization, and online adaptive
step-size hypotheses hold jointly, $\mathbf{u}^* = \mathbf{0}$ is the unique GMVI solution, yet at
$K = 1$ and $\mathbf{u} = (20, 0) \in \mathrm{dom}(g)$ the claimed upper bound is strictly smaller
than $A_1 \mathrm{Gap}(\hat{\mathbf{u}}_1; \mathbf{u}) + \frac{\theta_1}{4(1 - \beta)} \|\mathbf{u}
- \mathbf{v}_2\|_{\boldsymbol{\Lambda}}^2$ for every GMVI solution $\mathbf{u}^*$. -/
theorem counterexample_theorem_bound_gap :
    let lam : ∀ i : Fin 2, Fin (svmDim 1 1 i) → ℝ := fun _ _ ↦ 1
    let F : TotalVec (svmDim 1 1) → TotalVec (svmDim 1 1) :=
      fun u ↦ svmPair (blockExtract u 1) (-blockExtract u 0)
    let gBlock : ∀ i : Fin 2, BlockVec (svmDim 1 1) i → EReal := fun _ _ ↦ 0
    let u₀ : TotalVec (svmDim 1 1) := svmPair (EuclideanSpace.single 0 1) 0
    let u : TotalVec (svmDim 1 1) := svmPair (EuclideanSpace.single 0 20) 0
    let Lpr := localLipL lam F (backtrackTrialU1 lam F gBlock u₀ 1) u₀
    let hatLpr := localLipHatL lam F (backtrackTrialU1 lam F gBlock u₀ 1) u₀
    let sPr := backtrackStartStep (4 / 5) (1 / 5) (6 / 5) Lpr hatLpr
    let a₀ := backtrackOutputStep lam F gBlock u₀ sPr
    let aSeq := aducaOnlineA lam F gBlock (4 / 5) (1 / 5) (6 / 5) 0 u₀ a₀
    let uSeq := aducaOnlineU lam F gBlock (4 / 5) (1 / 5) (6 / 5) 0 u₀ a₀
    let vSeq := aducaOnlineV lam F gBlock (4 / 5) (1 / 5) (6 / 5) 0 u₀ a₀
    let θ := aducaTheta (6 / 5) (4 / 5) 0 aSeq
    let A₁ := ∑ k ∈ Finset.Icc 1 1, θ k * aSeq k
    let L₁ := localLipL lam F (uSeq 1) u₀
    ValidHyperparams (4 / 5) (1 / 5) (6 / 5) ∧
    MonotoneSolvableVI F (blockSumEReal gBlock) ∧
    (∀ uStar, IsGMVISolution F (blockSumEReal gBlock) uStar ↔ uStar = 0) ∧
    BlockStronglyConvexReg lam gBlock 0 ∧
    GlobalDualLipschitz lam F 1 1 ∧
    LocalBlockLipschitzOp lam F ∧
    0 < a₀ ∧ L₁ = 1 ∧ a₀ ≤ 1 / (Real.sqrt 2 * L₁) ∧ BacktrackStopCond lam F gBlock u₀ a₀ ∧
    CompleteStepSizeCond (4 / 5) (1 / 5) (6 / 5) (aducaTau (4 / 5) (1 / 5) (6 / 5)) 0 a₀
      (fun k ↦ localLipL lam F (uSeq k) (uSeq (k - 1)))
      (fun k ↦ localLipHatL lam F (uSeq k) (uSeq (k - 1))) aSeq ∧
    blockSumEReal gBlock u ≠ ⊤ ∧
    ∀ uStar : TotalVec (svmDim 1 1), IsGMVISolution F (blockSumEReal gBlock) uStar →
      (1 + 0 / L₁) * Matrix.weightedNorm (concatDiag lam) (u - u₀) ^ 2 +
        (aducaEta (4 / 5) (1 / 5) ^ 2 * (4 / 5 : ℝ) ^ 2 + 1 + 0 / L₁) *
          Matrix.weightedNorm (concatDiag lam) (uStar - u₀) ^ 2 <
      A₁ * gmviGap F (blockSumEReal gBlock) (ergodicAvg 1 θ aSeq uSeq) u +
        (θ 1 / (4 * (1 - 4 / 5))) * Matrix.weightedNorm (concatDiag lam) (u - vSeq 2) ^ 2 := by
  intro lam F gBlock u₀ u Lpr hatLpr sPr a₀ aSeq uSeq vSeq θ A₁ L₁
  have hF_eq : F = skewOp := rfl
  have hu₀_eq : u₀ = vec2 1 0 := by
    refine totalVec_svmDim_ext ?_ ?_ <;> (ext j; fin_cases j; simp [u₀, vec2])
  have hu_eq : u = vec2 20 0 := by
    refine totalVec_svmDim_ext ?_ ?_ <;> (ext j; fin_cases j; simp [u, vec2])
  have hg_zero : blockSumEReal gBlock = fun _ ↦ (0 : EReal) := blockSumEReal_zero_const
  have hmono : MonotoneSolvableVI F (blockSumEReal gBlock) := by
    refine ⟨GameTheory.isMonotoneOperatorOn_iff.mpr fun w₁ _ w₂ _ ↦ ?_,
      0, (skewOp_gmviSolution_iff 0).mpr rfl⟩
    rw [eq_vec2 w₁, eq_vec2 w₂, hF_eq, skewOp_vec2, skewOp_vec2, vec2_sub, vec2_sub, inner_vec2]
    linarith
  have hgReg : BlockStronglyConvexReg lam gBlock 0 := blockStronglyConvexReg_ones_zero
  have hGlobal : GlobalDualLipschitz lam F 1 1 := skewOp_globalDualLipschitz
  have hLocal : LocalBlockLipschitzOp lam F := hGlobal.localBlockLipschitzOp isPosBlockDiag_ones
  have hu_trial : ∀ a : ℝ, 0 < a → backtrackTrialU1 lam F gBlock u₀ a = vec2 1 a := by
    intro a ha
    rw [backtrackTrialU1_def, hg_zero, proxLinearStep_ones_zero concatDiag_ones ha,
      hu₀_eq, hF_eq, skewOp_vec2, vec2_smul, vec2_sub]
    congr 1 <;> ring
  have hL_trial : ∀ a : ℝ, 0 < a → localLipL lam F (vec2 1 a) u₀ = 1 := by
    intro a ha
    rw [localLipL_def, weightedNorm_concatDiagInv_ones, weightedNorm_concatDiag_ones, hu₀_eq,
      hF_eq, skewOp_vec2, skewOp_vec2, vec2_sub, vec2_sub, norm_vec2_eq_of_sq ha.le (by ring),
      norm_vec2_eq_of_sq ha.le (by ring), div_self ha.ne']
  have hLpr_pos : 0 < localLipL lam F (backtrackTrialU1 lam F gBlock u₀ 1) u₀ := by
    rw [hu_trial 1 zero_lt_one, hL_trial 1 zero_lt_one]; exact zero_lt_one
  have hhatLpr_pos : 0 < localLipHatL lam F (backtrackTrialU1 lam F gBlock u₀ 1) u₀ := by
    rw [hu_trial 1 zero_lt_one, localLipHatL_def, weightedNorm_concatDiagInv_ones,
      weightedNorm_concatDiag_ones, hu₀_eq, hF_eq, skewOp_vec2, delayedCyclicOp_skewOp_vec2,
      vec2_sub, vec2_sub, norm_vec2_eq_of_sq zero_le_one (by ring),
      norm_vec2_eq_of_sq zero_le_one (by ring), div_one]
    exact zero_lt_one
  have hinit := lemma_robust_initialization_of_globalDualLipschitz (gBlock := gBlock) (u₀ := u₀)
    validHyperparams_default hGlobal (add_pos hLpr_pos hhatLpr_pos)
  have hsInf_pos := aducaStepInf_pos validHyperparams_default zero_lt_one zero_lt_one
  have ha₀_pos : 0 < a₀ := lt_trans (half_pos hsInf_pos) hinit.2.1
  have hstop : BacktrackStopCond lam F gBlock u₀ a₀ := hinit.2.2.1
  have hu1_eq : aducaOnlineU lam F gBlock (4 / 5) (1 / 5) (6 / 5) 0 u₀ a₀ 1 = vec2 1 a₀ := by
    rw [aducaOnlineU_eq_aducaU, aducaU_one, aducaOnlineA_zero, ← backtrackTrialU1_def]
    exact hu_trial a₀ ha₀_pos
  have hL₁_eq : L₁ = 1 := by
    change localLipL lam F (aducaOnlineU lam F gBlock (4 / 5) (1 / 5) (6 / 5) 0 u₀ a₀ 1) u₀ = 1
    rw [hu1_eq]; exact hL_trial a₀ ha₀_pos
  have ha₀_le : a₀ ≤ 1 / (Real.sqrt 2 * L₁) := by
    have hstop' := backtrackStopCond_iff.mp hstop
    rw [backtrackTrialL1_def, hu_trial a₀ ha₀_pos, hL_trial a₀ ha₀_pos, mul_one] at hstop'
    rw [hL₁_eq, mul_one, le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)), mul_comm]
    exact hstop'
  have hComp : CompleteStepSizeCond (4 / 5) (1 / 5) (6 / 5) (aducaTau (4 / 5) (1 / 5) (6 / 5))
      0 a₀ (fun k ↦ localLipL lam F (uSeq k) (uSeq (k - 1)))
      (fun k ↦ localLipHatL lam F (uSeq k) (uSeq (k - 1))) aSeq :=
    completeStepSizeCond_aducaOnlineA lam F gBlock validHyperparams_default le_rfl 0 u₀ ha₀_pos
  have ha1_pos : 0 < aSeq 1 := hComp.a_pos 1
  have ha1_le_rho : aSeq 1 ≤ (6 / 5) * a₀ := by
    have h := hComp.le_rho 1 le_rfl
    dsimp only [aSeq] at h
    simpa only [Nat.sub_self, aducaOnlineA_zero] using h
  have hv1_eq : aducaOnlineV lam F gBlock (4 / 5) (1 / 5) (6 / 5) 0 u₀ a₀ 1 = vec2 1 (a₀ / 5) := by
    rw [aducaOnlineV_eq_aducaV, aducaV_succ, aducaV_zero, ← aducaOnlineU_eq_aducaU, Nat.zero_add,
      hu1_eq, hu₀_eq, vec2_smul, vec2_smul, vec2_add]
    congr 1 <;> ring
  have hfbar1_eq : aducaFbar lam F gBlock (4 / 5) (6 / 5) 0 u₀ aSeq 1 = vec2 0 (-1) := by
    rw [aducaFbar_succ, aducaFtilde_zero, aducaU_zero, sub_self, smul_zero, add_zero,
      aducaFtilde_succ, aducaU_zero, ← aducaOnlineU_eq_aducaU, Nat.zero_add, hu1_eq, hu₀_eq, hF_eq,
      delayedCyclicOp_skewOp_vec2]
  have hu2_eq : aducaOnlineU lam F gBlock (4 / 5) (1 / 5) (6 / 5) 0 u₀ a₀ 2 =
      vec2 1 (a₀ / 5 + aSeq 1) := by
    rw [aducaOnlineU_eq_aducaU, aducaU_add_two lam F gBlock (4 / 5) (6 / 5) 0 u₀ aSeq 0,
      Nat.zero_add, ← aducaOnlineV_eq_aducaV, hv1_eq, hfbar1_eq]
    refine totalVec_svmDim_ext ?_ ?_
    · rw [blockExtract_blockReassemble, show gBlock 0 = fun _ ↦ (0 : EReal) from rfl,
        proxLinearStep_ones_zero (blockDiag_ones 0) ha1_pos, blockExtract_vec2_zero,
        blockExtract_vec2_zero, blockExtract_vec2_zero]
      ext j; fin_cases j; simp
    · rw [blockExtract_blockReassemble, show gBlock 1 = fun _ ↦ (0 : EReal) from rfl,
        proxLinearStep_ones_zero (blockDiag_ones 1) ha1_pos, blockExtract_vec2_one,
        blockExtract_vec2_one, blockExtract_vec2_one]
      ext j; fin_cases j; simp
  have hv2_eq : vSeq 2 = vec2 1 (a₀ / 5 + aSeq 1 / 5) := by
    change aducaOnlineV lam F gBlock (4 / 5) (1 / 5) (6 / 5) 0 u₀ a₀ (1 + 1) = _
    rw [aducaOnlineV_eq_aducaV, aducaV_succ, ← aducaOnlineU_eq_aducaU, ← aducaOnlineV_eq_aducaV,
      hu2_eq, hv1_eq, vec2_smul, vec2_smul, vec2_add]
    congr 1 <;> ring
  have hθ1 : θ 1 = 1 := by simp [θ]
  have hA₁ : A₁ = aSeq 1 := by simp [A₁, hθ1]
  have herg : ergodicAvg 1 θ aSeq uSeq = vec2 1 a₀ := by
    rw [ergodicAvg_def, Finset.Icc_self, Finset.sum_singleton, Finset.sum_singleton, hθ1, one_mul,
      inv_smul_smul₀ ha1_pos.ne']
    exact hu1_eq
  have hgap : gmviGap F (blockSumEReal gBlock) (ergodicAvg 1 θ aSeq uSeq) u = -20 * a₀ := by
    rw [herg, gmviGap_def, hg_zero, EReal.toReal_zero, add_zero, sub_zero, hu_eq, hF_eq,
      skewOp_vec2, vec2_sub, inner_vec2]; ring
  have hdom_u : blockSumEReal gBlock u ≠ ⊤ := by rw [hg_zero]; exact EReal.zero_ne_top
  refine ⟨validHyperparams_default, hmono, skewOp_gmviSolution_iff, hgReg, hGlobal, hLocal,
    ha₀_pos, hL₁_eq, ha₀_le, hstop, hComp, hdom_u, ?_⟩
  intro uStar huStar
  obtain rfl : uStar = 0 := (skewOp_gmviSolution_iff uStar).mp huStar
  have hdist_v2 : 361 ≤ Matrix.weightedNorm (concatDiag lam) (u - vSeq 2) ^ 2 := by
    rw [weightedNorm_concatDiag_ones, hu_eq, hv2_eq, vec2_sub, norm_vec2_sq]
    have hnn : 0 ≤ (0 - (a₀ / 5 + aSeq 1 / 5)) ^ 2 := sq_nonneg _
    linarith
  have hprod_gt : -20 < A₁ * gmviGap F (blockSumEReal gBlock) (ergodicAvg 1 θ aSeq uSeq) u := by
    rw [hA₁, hgap]
    set a0v : ℝ := a₀
    set a1v : ℝ := aSeq 1
    have ha0v_pos : 0 < a0v := ha₀_pos
    have ha1v_pos : 0 < a1v := ha1_pos
    have ha0v_le : a0v ≤ 1 / Real.sqrt 2 := by simpa only [hL₁_eq, mul_one] using ha₀_le
    have ha1v_le : a1v ≤ (6 / 5) * a0v := ha1_le_rho
    clear_value a0v a1v
    have h34 : 1 / Real.sqrt 2 < 3 / 4 := by
      have hs2 : (4 / 3 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      rw [div_lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)]; linarith
    have ha0_lt : a0v < 3 / 4 := lt_of_le_of_lt ha0v_le h34
    have ha1_lt : a1v < 1 := by linarith
    nlinarith [show a1v * a0v < 1 by nlinarith]
  have hdist_u0 : Matrix.weightedNorm (concatDiag lam) (u - u₀) ^ 2 = 361 := by
    rw [weightedNorm_concatDiag_ones, hu_eq, hu₀_eq, vec2_sub, norm_vec2_sq]; norm_num
  have hdist_star : Matrix.weightedNorm (concatDiag lam) ((0 : TotalVec (svmDim 1 1)) - u₀) ^ 2 =
      1 := by
    rw [weightedNorm_concatDiag_ones, zero_sub, norm_neg, hu₀_eq, norm_vec2_sq]; norm_num
  rw [hdist_u0, hdist_star, default_aducaEta_sq, hL₁_eq, hθ1]; linarith

/-! ### 2 & 3. One-Block Strongly Monotone Helpers (Shifted GMVI and Repeat-Loop Count) -/

private abbrev dimOne : Fin 1 → ℕ := fun _ ↦ 1
private abbrev lamOne : ∀ i : Fin 1, Fin (dimOne i) → ℝ := fun _ _ ↦ 1
private abbrev zeroRegOne : ∀ i : Fin 1, BlockVec dimOne i → EReal := fun _ _ ↦ 0

private lemma totalVec_dimOne_ext {u v : TotalVec dimOne}
    (h : (blockExtract u 0).ofLp 0 = (blockExtract v 0).ofLp 0) : u = v := by
  apply totalVec_ext_block; intro i; fin_cases i; ext j; fin_cases j; exact h

private def vec1 (x : ℝ) : TotalVec dimOne :=
  blockReassemble fun _ ↦ EuclideanSpace.single 0 x

private lemma blockExtract_vec1 (x : ℝ) (i : Fin 1) :
    blockExtract (vec1 x) i = EuclideanSpace.single 0 x := blockExtract_blockReassemble _ _

private lemma ofLp_vec1_zero (x : ℝ) : (blockExtract (vec1 x) 0).ofLp 0 = x := by
  rw [blockExtract_vec1, ofLp_single_zero]

private lemma eq_vec1 (u : TotalVec dimOne) : u = vec1 ((blockExtract u 0).ofLp 0) :=
  totalVec_dimOne_ext (ofLp_vec1_zero _).symm

private lemma vec1_sub (x y : ℝ) : vec1 x - vec1 y = vec1 (x - y) :=
  totalVec_dimOne_ext (by rw [blockExtract_sub, WithLp.ofLp_sub, Pi.sub_apply,
    ofLp_vec1_zero, ofLp_vec1_zero, ofLp_vec1_zero])

private lemma vec1_smul (c x : ℝ) : c • vec1 x = vec1 (c * x) :=
  totalVec_dimOne_ext (by rw [blockExtract_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    ofLp_vec1_zero, ofLp_vec1_zero])

private lemma norm_vec1_sq (x : ℝ) : ‖vec1 x‖ ^ 2 = x ^ 2 := by
  have h := weightedNorm_concatDiag_sq (d := dimOne) isPosBlockDiag_ones (vec1 x)
  rw [concatDiag_ones, Matrix.weightedNorm_one, Fin.sum_univ_one, blockDiag_ones,
    Matrix.weightedNorm_one, blockExtract_vec1, norm_fin1_sq] at h
  simpa using h

private lemma inner_vec1 (x y : ℝ) : ⟪vec1 x, vec1 y⟫_ℝ = x * y := by
  rw [inner_eq_sum_blockExtract, Fin.sum_univ_one, blockExtract_vec1, blockExtract_vec1, inner_fin1]
  simp

private lemma delayedCyclicOp_id_dimOne (u v : TotalVec dimOne) :
    delayedCyclicOp (id : TotalVec dimOne → TotalVec dimOne) u v = v :=
  totalVec_dimOne_ext (by
    rw [blockExtract_delayedCyclicOp, blockOp_def, id_eq,
      blockExtract_cyclicHybrid_of_le u v (le_rfl : (0 : Fin 1) ≤ 0)])

private lemma globalDualLipschitz_id_dimOne : GlobalDualLipschitz lamOne id 1 1 where
  L_pos := zero_lt_one
  hatL_pos := zero_lt_one
  lip_full u v := by
    rw [weightedNorm_concatDiagInv_ones, weightedNorm_concatDiag_ones, one_mul, id_eq, id_eq]
  lip_delayed u v := by
    rw [weightedNorm_concatDiagInv_ones, weightedNorm_concatDiag_ones, one_mul,
      delayedCyclicOp_id_dimOne, id_eq]

private lemma id_dimOne_preloop_ratios :
    localLipL lamOne id (backtrackTrialU1 lamOne id zeroRegOne (vec1 1) 1) (vec1 1) = 1 ∧
      localLipHatL lamOne id (backtrackTrialU1 lamOne id zeroRegOne (vec1 1) 1) (vec1 1) = 1 := by
  have htrial1 : backtrackTrialU1 lamOne id zeroRegOne (vec1 1) 1 = 0 := by
    rw [backtrackTrialU1_def, blockSumEReal_zero_const,
      proxLinearStep_ones_zero concatDiag_ones zero_lt_one, id_eq, one_smul, sub_self]
  have hnorm_u0 : ‖vec1 1‖ = 1 := by
    have hsq : ‖vec1 1‖ ^ 2 = 1 := by rw [norm_vec1_sq]; norm_num
    nlinarith [norm_nonneg (vec1 1)]
  rw [htrial1]
  exact ⟨by rw [localLipL_def, weightedNorm_concatDiagInv_ones, weightedNorm_concatDiag_ones,
      id_eq, id_eq, zero_sub, norm_neg, hnorm_u0, div_one],
    by rw [localLipHatL_def, weightedNorm_concatDiagInv_ones, weightedNorm_concatDiag_ones,
      delayedCyclicOp_id_dimOne, id_eq, zero_sub, norm_neg, hnorm_u0, div_one]⟩

/-- Genuine-carrier counterexample on the one-block Euclidean space $\mathbb{R}$ with unit metric
$\boldsymbol{\Lambda} = \mathbf{I}_1$, strongly monotone identity operator
$\mathbf{F}(\mathbf{u}) = \mathbf{u}$ ($\mu = 1$), zero regularizer $g \equiv 0$, unique GMVI
solution $\mathbf{u}^* = \mathbf{0}$, and initial point $\mathbf{u}_0 = 1$ initialized via
backtracking: shifting the problem to
$\widehat{\mathbf{F}}(\mathbf{u}) = \mathbf{F}(\mathbf{u}) - \mu \boldsymbol{\Lambda}(\mathbf{u} -
\mathbf{u}^*)$ and $\widehat{g}(\mathbf{u}) = g(\mathbf{u}) + \mu\|\mathbf{u} -
\mathbf{u}^*\|_{\boldsymbol{\Lambda}}^2$ (as well as the half-quadratic variant
$g(\mathbf{u}) + \frac{\mu}{2}\|\mathbf{u} - \mathbf{u}^*\|_{\boldsymbol{\Lambda}}^2$) produces a
strictly different proximal-linearized iterate already at $k = 1$. -/
theorem counterexample_shifted_gmvi_iterate_invariance :
    let d₁ : Fin 1 → ℕ := fun _ ↦ 1
    let lam : ∀ i : Fin 1, Fin (d₁ i) → ℝ := fun _ _ ↦ 1
    let F : TotalVec d₁ → TotalVec d₁ := id
    let gBlock : ∀ i : Fin 1, BlockVec d₁ i → EReal := fun _ _ ↦ 0
    let uStar : TotalVec d₁ := 0
    let μ : ℝ := 1
    let Fhat : TotalVec d₁ → TotalVec d₁ :=
      fun u ↦ F u - μ • (concatDiag lam).toEuclideanLin (u - uStar)
    let gHat : ∀ i : Fin 1, BlockVec d₁ i → EReal := fun i v ↦
      gBlock i v + ((μ * Matrix.weightedNorm (blockDiag lam i) (v - blockExtract uStar i) ^ 2 :
        ℝ) : EReal)
    let gHatHalf : ∀ i : Fin 1, BlockVec d₁ i → EReal := fun i v ↦
      gBlock i v + (((μ / 2) * Matrix.weightedNorm (blockDiag lam i)
        (v - blockExtract uStar i) ^ 2 : ℝ) : EReal)
    let u₀ : TotalVec d₁ := blockReassemble fun _ ↦ EuclideanSpace.single 0 1
    let Lpr := localLipL lam F (backtrackTrialU1 lam F gBlock u₀ 1) u₀
    let hatLpr := localLipHatL lam F (backtrackTrialU1 lam F gBlock u₀ 1) u₀
    let sPr := backtrackStartStep (4 / 5) (1 / 5) (6 / 5) Lpr hatLpr
    let a₀ := backtrackOutputStep lam F gBlock u₀ sPr
    MonotoneSolvableVI F (blockSumEReal gBlock) ∧
    (∀ w, IsGMVISolution F (blockSumEReal gBlock) w ↔ w = uStar) ∧
    (∀ u, μ * Matrix.weightedNorm (concatDiag lam) (u - uStar) ^ 2 ≤
      ⟪F u - F uStar, u - uStar⟫_ℝ) ∧
    BlockStronglyConvexReg lam gBlock 0 ∧
    BlockStronglyConvexReg lam gHat (2 * μ) ∧
    GlobalDualLipschitz lam F 1 1 ∧ LocalBlockLipschitzOp lam F ∧
    0 < a₀ ∧ BacktrackStopCond lam F gBlock u₀ a₀ ∧
    aducaOnlineU lam F gBlock (4 / 5) (1 / 5) (6 / 5) 0 u₀ a₀ 1 ≠
      aducaOnlineU lam Fhat gHat (4 / 5) (1 / 5) (6 / 5) (2 * μ) u₀ a₀ 1 ∧
    (∀ (β' ρ' μ₁ μ₂ : ℝ) (a : ℕ → ℝ), a 0 = a₀ →
      aducaU lam F gBlock β' ρ' μ₁ u₀ a 1 ≠ aducaU lam Fhat gHat β' ρ' μ₂ u₀ a 1) ∧
    (∀ (β' ρ' μ₁ μ₂ : ℝ) (a : ℕ → ℝ), 0 < a 0 →
      aducaU lam F gBlock β' ρ' μ₁ u₀ a 1 ≠ aducaU lam Fhat gHatHalf β' ρ' μ₂ u₀ a 1) := by
  intro d₁ lam F gBlock uStar μ Fhat gHat gHatHalf u₀ Lpr hatLpr sPr a₀
  have hg_zero : blockSumEReal gBlock = fun _ ↦ (0 : EReal) := blockSumEReal_zero_const
  have hsol_iff : ∀ w, IsGMVISolution F (blockSumEReal gBlock) w ↔ w = uStar := by
    intro w; rw [isGMVISolution_iff, hg_zero]; constructor
    · intro hsol
      have htest := hsol ((1 / 2 : ℝ) • w)
      rw [eq_vec1 w] at htest ⊢
      set x := (blockExtract w 0).ofLp 0
      dsimp only [F] at htest
      rw [vec1_smul, id_eq, vec1_sub, inner_vec1] at htest
      simp only [add_zero, sub_zero, EReal.coe_nonneg] at htest
      have hx0 : x = 0 := by nlinarith
      rw [hx0]; exact totalVec_dimOne_ext (by rw [ofLp_vec1_zero, blockExtract_zero]; rfl)
    · rintro rfl u; dsimp only [F, uStar]
      simp only [id_eq, sub_zero, add_zero, real_inner_self_eq_norm_sq, EReal.coe_nonneg]
      positivity
  have hrsm : ∀ u, μ * Matrix.weightedNorm (concatDiag lam) (u - uStar) ^ 2 ≤
      ⟪F u - F uStar, u - uStar⟫_ℝ := by
    intro u; dsimp only [F, uStar, μ, lam]
    rw [weightedNorm_concatDiag_ones, id_eq, id_eq, sub_zero, one_mul, real_inner_self_eq_norm_sq]
  have hmono : MonotoneSolvableVI F (blockSumEReal gBlock) :=
    ⟨GameTheory.isMonotoneOperatorOn_iff.mpr fun x _ y _ ↦ by
      dsimp only [F]; rw [id_eq, id_eq, real_inner_self_eq_norm_sq]; positivity,
      uStar, (hsol_iff uStar).mpr rfl⟩
  have hgHat_eq : gHat = fun _ v ↦ ((((2 * μ) / 2) * ‖v‖ ^ 2 : ℝ) : EReal) := by
    ext i v; dsimp only [gHat, gBlock, uStar, μ, lam]
    rw [blockDiag_ones, Matrix.weightedNorm_one, blockExtract_zero, sub_zero, zero_add]
    congr 1; ring
  have hgHatHalf_eq : gHatHalf = fun _ v ↦ (((μ / 2) * ‖v‖ ^ 2 : ℝ) : EReal) := by
    ext i v; dsimp only [gHatHalf, gBlock, uStar, μ, lam]
    rw [blockDiag_ones, Matrix.weightedNorm_one, blockExtract_zero, sub_zero, zero_add]
  have hFhat_zero : ∀ u, Fhat u = 0 := fun u ↦ by
    dsimp only [Fhat, F, μ, uStar]
    rw [concatDiag_ones, toEuclideanLin_one, id_eq, sub_zero, one_smul, sub_self]
  have hgHat_reg : BlockStronglyConvexReg lam gHat (2 * μ) := by
    rw [hgHat_eq]; exact blockStronglyConvexReg_ones_quad (by norm_num [μ])
  have hGlobal : GlobalDualLipschitz lam F 1 1 := globalDualLipschitz_id_dimOne
  have hLocal : LocalBlockLipschitzOp lam F := hGlobal.localBlockLipschitzOp isPosBlockDiag_ones
  obtain ⟨hLpr_eq, hhatLpr_eq⟩ := id_dimOne_preloop_ratios
  have hLpr_pos : 0 < localLipL lam F (backtrackTrialU1 lam F gBlock u₀ 1) u₀ := by
    change 0 < localLipL lamOne id (backtrackTrialU1 lamOne id zeroRegOne (vec1 1) 1) (vec1 1)
    rw [hLpr_eq]; exact zero_lt_one
  have hhatLpr_pos : 0 < localLipHatL lam F (backtrackTrialU1 lam F gBlock u₀ 1) u₀ := by
    change 0 < localLipHatL lamOne id (backtrackTrialU1 lamOne id zeroRegOne (vec1 1) 1) (vec1 1)
    rw [hhatLpr_eq]; exact zero_lt_one
  have hinit := lemma_robust_initialization_of_globalDualLipschitz (gBlock := gBlock) (u₀ := u₀)
    validHyperparams_default hGlobal (add_pos hLpr_pos hhatLpr_pos)
  have hsInf_pos := aducaStepInf_pos validHyperparams_default zero_lt_one zero_lt_one
  have ha₀_pos : 0 < a₀ := lt_trans (half_pos hsInf_pos) hinit.2.1
  have ha₀_lt_half : a₀ < 1 / 2 := by
    have hsPr_le : sPr ≤ aducaConstC (4 / 5) (1 / 5) (6 / 5) := by
      change backtrackStartStep (4 / 5) (1 / 5) (6 / 5)
        (localLipL lamOne id (backtrackTrialU1 lamOne id zeroRegOne (vec1 1) 1) (vec1 1))
        (localLipHatL lamOne id (backtrackTrialU1 lamOne id zeroRegOne (vec1 1) 1) (vec1 1)) ≤ _
      rw [hLpr_eq, hhatLpr_eq, backtrackStartStep_of_pos zero_lt_one zero_lt_one, div_one]
      exact min_le_left _ _
    have ha₀_le_sPr : a₀ ≤ sPr := by
      dsimp only [a₀]; rw [backtrackOutputStep_def, backtrackCandidate_def]
      exact div_le_self (lt_of_lt_of_le hsInf_pos hinit.1).le (one_le_pow₀ (by norm_num))
    linarith [default_aducaConstChat_bounds.2.2.2]
  have hstep_orig : ∀ (β' ρ' μ₁ : ℝ) (a : ℕ → ℝ), 0 < a 0 →
      aducaU lam F gBlock β' ρ' μ₁ u₀ a 1 = vec1 (1 - a 0) := by
    intro β' ρ' μ₁ a ha0
    rw [aducaU_one, hg_zero, proxLinearStep_ones_zero concatDiag_ones ha0]; dsimp only [F]
    change vec1 1 - a 0 • vec1 1 = vec1 (1 - a 0)
    rw [vec1_smul, vec1_sub, mul_one]
  have hstep_shift : ∀ (β' ρ' μ₂ : ℝ) (a : ℕ → ℝ), 0 < a 0 →
      aducaU lam Fhat gHat β' ρ' μ₂ u₀ a 1 = vec1 ((1 + 2 * a 0)⁻¹) := by
    intro β' ρ' μ₂ a ha0
    rw [aducaU_one, hgHat_eq, blockSumEReal_ones_quad, hFhat_zero,
      proxLinearStep_ones_quad concatDiag_ones ha0 (by norm_num [μ]), smul_zero, sub_zero]
    change (1 + a 0 * (2 * μ))⁻¹ • vec1 1 = vec1 ((1 + 2 * a 0)⁻¹)
    rw [vec1_smul]; congr 1; simp [μ]; ring
  have hstep_half : ∀ (β' ρ' μ₂ : ℝ) (a : ℕ → ℝ), 0 < a 0 →
      aducaU lam Fhat gHatHalf β' ρ' μ₂ u₀ a 1 = vec1 ((1 + a 0)⁻¹) := by
    intro β' ρ' μ₂ a ha0
    rw [aducaU_one, hgHatHalf_eq, blockSumEReal_ones_quad, hFhat_zero,
      proxLinearStep_ones_quad concatDiag_ones ha0 (by norm_num [μ]), smul_zero, sub_zero]
    change (1 + a 0 * μ)⁻¹ • vec1 1 = vec1 ((1 + a 0)⁻¹)
    rw [vec1_smul]; congr 1; simp [μ]
  have hne_shift : ∀ (β' ρ' μ₁ μ₂ : ℝ) (a : ℕ → ℝ), a 0 = a₀ →
      aducaU lam F gBlock β' ρ' μ₁ u₀ a 1 ≠ aducaU lam Fhat gHat β' ρ' μ₂ u₀ a 1 := by
    intro β' ρ' μ₁ μ₂ a ha0 heq
    have ha0_pos : 0 < a 0 := ha0 ▸ ha₀_pos
    rw [hstep_orig _ _ _ _ ha0_pos, hstep_shift _ _ _ _ ha0_pos, ha0] at heq
    set a0v : ℝ := a₀
    have ha0v_pos : 0 < a0v := ha₀_pos
    have ha0v_lt : a0v < 1 / 2 := ha₀_lt_half
    have hcoord := congrArg (fun w ↦ (blockExtract w 0).ofLp 0) heq
    rw [ofLp_vec1_zero, ofLp_vec1_zero] at hcoord
    clear_value a0v
    have hden : 0 < 1 + 2 * a0v := by linarith
    have hmul := congrArg (· * (1 + 2 * a0v)) hcoord
    rw [inv_mul_cancel₀ hden.ne'] at hmul
    nlinarith
  have hne_online : aducaOnlineU lam F gBlock (4 / 5) (1 / 5) (6 / 5) 0 u₀ a₀ 1 ≠
      aducaOnlineU lam Fhat gHat (4 / 5) (1 / 5) (6 / 5) (2 * μ) u₀ a₀ 1 := by
    intro heq
    rw [aducaOnlineU_eq_aducaU, aducaOnlineU_eq_aducaU, aducaU_one, aducaU_one,
      aducaOnlineA_zero, aducaOnlineA_zero] at heq
    exact hne_shift (4 / 5) (6 / 5) 0 (2 * μ) (fun _ ↦ a₀) rfl (by
      rw [aducaU_one, aducaU_one]; exact heq)
  have hne_half : ∀ (β' ρ' μ₁ μ₂ : ℝ) (a : ℕ → ℝ), 0 < a 0 →
      aducaU lam F gBlock β' ρ' μ₁ u₀ a 1 ≠ aducaU lam Fhat gHatHalf β' ρ' μ₂ u₀ a 1 := by
    intro β' ρ' μ₁ μ₂ a ha0 heq
    rw [hstep_orig _ _ _ _ ha0, hstep_half _ _ _ _ ha0] at heq
    set a0v : ℝ := a 0
    have ha0v_pos : 0 < a0v := ha0
    have hcoord := congrArg (fun w ↦ (blockExtract w 0).ofLp 0) heq
    rw [ofLp_vec1_zero, ofLp_vec1_zero] at hcoord
    clear_value a0v
    have hden : 0 < 1 + a0v := by linarith
    have hmul := congrArg (· * (1 + a0v)) hcoord
    rw [inv_mul_cancel₀ hden.ne'] at hmul
    nlinarith
  exact ⟨hmono, hsol_iff, hrsm, blockStronglyConvexReg_ones_zero, hgHat_reg, hGlobal, hLocal,
    ha₀_pos, hinit.2.2.1, hne_online, hne_shift, hne_half⟩

/-- Genuine-carrier counterexample on the one-block Euclidean space $\mathbb{R}$ with
$\boldsymbol{\Lambda} = \mathbf{I}_1$, $\mathbf{F} = \mathrm{id}$, $g \equiv 0$, $L = \widehat{L}
= 1$, and $\mathbf{u}_0 = 1$: the pre-loop local ratios satisfy $L_{\mathrm{pr}} =
\widehat{L}_{\mathrm{pr}} = 1$ ($L_{\mathrm{pr}} + \widehat{L}_{\mathrm{pr}} = 2 > 0$) and
$s_{\mathrm{pr}} = s_\infty$, so $\lceil \log_2(s_{\mathrm{pr}} / s_\infty) \rceil = 0$ and the
halving update count is $0$, whereas the repeat-until loop executes $N_{\mathrm{bt}} = 1 >
\lceil \log_2(s_{\mathrm{pr}} / s_\infty) \rceil$ iteration. -/
theorem counterexample_lemma_robust_init_repeat_count :
    let d₁ : Fin 1 → ℕ := fun _ ↦ 1
    let lam : ∀ i : Fin 1, Fin (d₁ i) → ℝ := fun _ _ ↦ 1
    let F : TotalVec d₁ → TotalVec d₁ := id
    let gBlock : ∀ i : Fin 1, BlockVec d₁ i → EReal := fun _ _ ↦ 0
    let u₀ : TotalVec d₁ := blockReassemble fun _ ↦ EuclideanSpace.single 0 1
    let Lpr := localLipL lam F (backtrackTrialU1 lam F gBlock u₀ 1) u₀
    let hatLpr := localLipHatL lam F (backtrackTrialU1 lam F gBlock u₀ 1) u₀
    let sPr := backtrackStartStep (4 / 5) (1 / 5) (6 / 5) Lpr hatLpr
    let sInf := aducaStepInf (4 / 5) (1 / 5) (6 / 5) 1 1
    ValidHyperparams (4 / 5) (1 / 5) (6 / 5) ∧
    MonotoneSolvableVI F (blockSumEReal gBlock) ∧
    BlockStronglyConvexReg lam gBlock 0 ∧
    GlobalDualLipschitz lam F 1 1 ∧ LocalBlockLipschitzOp lam F ∧
    Lpr = 1 ∧ hatLpr = 1 ∧ 0 < Lpr + hatLpr ∧
    sPr = sInf ∧ ⌈Real.logb 2 (sPr / sInf)⌉₊ = 0 ∧ Int.ceil (Real.logb 2 (sPr / sInf)) = 0 ∧
    backtrackHalvingCount lam F gBlock u₀ sPr = 0 ∧
    backtrackRepeatIters lam F gBlock u₀ sPr = 1 ∧
    Int.ceil (Real.logb 2 (sPr / sInf)) < (backtrackRepeatIters lam F gBlock u₀ sPr : ℤ) := by
  intro d₁ lam F gBlock u₀ Lpr hatLpr sPr sInf
  have hg_zero : blockSumEReal gBlock = fun _ ↦ (0 : EReal) := blockSumEReal_zero_const
  have hmono : MonotoneSolvableVI F (blockSumEReal gBlock) :=
    ⟨GameTheory.isMonotoneOperatorOn_iff.mpr fun x _ y _ ↦ by
      dsimp only [F]; rw [id_eq, id_eq, real_inner_self_eq_norm_sq]; positivity,
      0, isGMVISolution_iff.mpr fun u ↦ by
        dsimp only [F]
        simp only [id_eq, hg_zero, sub_zero, add_zero, real_inner_self_eq_norm_sq, EReal.coe_nonneg]
        positivity⟩
  have hGlobal : GlobalDualLipschitz lam F 1 1 := globalDualLipschitz_id_dimOne
  have hLocal : LocalBlockLipschitzOp lam F := hGlobal.localBlockLipschitzOp isPosBlockDiag_ones
  have hLpr_eq : Lpr = 1 := id_dimOne_preloop_ratios.1
  have hhatLpr_eq : hatLpr = 1 := id_dimOne_preloop_ratios.2
  have hsPr_eq : sPr = sInf := by
    dsimp only [sPr, sInf]
    rw [hLpr_eq, hhatLpr_eq, backtrackStartStep_of_pos zero_lt_one zero_lt_one, aducaStepInf_def]
  have hsInf_pos := aducaStepInf_pos validHyperparams_default zero_lt_one zero_lt_one
  have hlog0 : Real.logb 2 (sPr / sInf) = 0 := by
    rw [hsPr_eq, div_self hsInf_pos.ne', Real.logb_one]
  have hceil_int : Int.ceil (Real.logb 2 (sPr / sInf)) = 0 := by rw [hlog0, Int.ceil_zero]
  have hstop0 : BacktrackStopCond lam F gBlock u₀ (backtrackCandidate sPr 0) := by
    rw [backtrackCandidate_zero, hsPr_eq]
    refine backtrackStopCond_of_le_stepInf (hatL := 1) validHyperparams_default zero_lt_one
      hsInf_pos le_rfl ?_
    rw [backtrackTrialL1_def]; exact hGlobal.localLipL_le _ _
  have hhalv0 : backtrackHalvingCount lam F gBlock u₀ sPr = 0 :=
    Nat.eq_zero_of_le_zero ((backtrackHalvingCount_spec ⟨0, hstop0⟩).2.2 0 hstop0)
  have hrep1 : backtrackRepeatIters lam F gBlock u₀ sPr = 1 := by
    rw [backtrackRepeatIters_def, hhalv0]
  refine ⟨validHyperparams_default, hmono, blockStronglyConvexReg_ones_zero, hGlobal, hLocal,
    hLpr_eq, hhatLpr_eq, by rw [hLpr_eq, hhatLpr_eq]; norm_num, hsPr_eq,
    by rw [hlog0, Nat.ceil_zero], hceil_int, hhalv0, hrep1, by rw [hceil_int, hrep1]; norm_num⟩

/-! ### 4. Counterexample to the Initial $k = 2$ Excursion Bound in Strongly Convex Complexity -/

private def symmSumOp (u : TotalVec (svmDim 1 1)) : TotalVec (svmDim 1 1) :=
  svmPair (blockExtract u 0 + blockExtract u 1) (blockExtract u 0 + blockExtract u 1)

private lemma symmSumOp_vec2 (x y : ℝ) : symmSumOp (vec2 x y) = vec2 (x + y) (x + y) := by
  refine totalVec_svmDim_ext ?_ ?_ <;> (ext j; fin_cases j; simp [symmSumOp, vec2])

private lemma delayedCyclicOp_symmSumOp_vec2 (x₁ y₁ x₂ y₂ : ℝ) :
    delayedCyclicOp symmSumOp (vec2 x₁ y₁) (vec2 x₂ y₂) = vec2 (x₂ + y₂) (x₁ + y₂) := by
  refine totalVec_svmDim_ext ?_ ?_
  · rw [blockExtract_delayedCyclicOp, blockOp_def, cyclicHybrid_vec2_zero, symmSumOp_vec2,
      blockExtract_vec2_zero, blockExtract_vec2_zero]
  · rw [blockExtract_delayedCyclicOp, blockOp_def, cyclicHybrid_vec2_one, symmSumOp_vec2,
      blockExtract_vec2_one, blockExtract_vec2_one]

private lemma symmSumOp_globalDualLipschitz : GlobalDualLipschitz lamTwo symmSumOp 2 2 where
  L_pos := by norm_num
  hatL_pos := by norm_num
  lip_full w₁ w₂ := by
    rw [weightedNorm_concatDiagInv_ones, weightedNorm_concatDiag_ones,
      eq_vec2 w₁, eq_vec2 w₂, symmSumOp_vec2, symmSumOp_vec2, vec2_sub, vec2_sub]
    set dx := (blockExtract w₁ 0).ofLp 0 - (blockExtract w₂ 0).ofLp 0
    set dy := (blockExtract w₁ 1).ofLp 0 - (blockExtract w₂ 1).ofLp 0
    exact norm_vec2_le_of_sq zero_le_two (by nlinarith [sq_nonneg (dx - dy)])
  lip_delayed w₁ w₂ := by
    rw [weightedNorm_concatDiagInv_ones, weightedNorm_concatDiag_ones,
      eq_vec2 w₁, eq_vec2 w₂, symmSumOp_vec2, delayedCyclicOp_symmSumOp_vec2, vec2_sub, vec2_sub]
    set dx := (blockExtract w₁ 0).ofLp 0 - (blockExtract w₂ 0).ofLp 0
    set dy := (blockExtract w₁ 1).ofLp 0 - (blockExtract w₂ 1).ofLp 0
    exact norm_vec2_le_of_sq zero_le_two
      (by nlinarith [sq_nonneg (dx - dy), sq_nonneg dx, sq_nonneg dy])

private lemma symmSumOp_localLipHatL_step2_ge_half {a₁ : ℝ}
    (ha₁_lo : 1 / 9 < a₁) (ha₁_hi : a₁ < 18 / 125) :
    let μ : ℝ := 1 / 100000
    let u₂ := vec2 ((1 + a₁ * μ)⁻¹ * (9 / 10)) ((1 + a₁ * μ)⁻¹ * (-9 / 10 + a₁ / 2))
    (1 / 2 : ℝ) ≤ localLipHatL lamTwo symmSumOp u₂ (vec2 (1 / 2) (-1 / 2)) := by
  intro μ u₂
  set D := 1 + a₁ * μ
  have hD_pos : 0 < D := by dsimp only [D, μ]; linarith
  have hD_inv : D⁻¹ * D = 1 := inv_mul_cancel₀ hD_pos.ne'
  set x₂ := D⁻¹ * (9 / 10)
  set y₂ := D⁻¹ * (-9 / 10 + a₁ / 2)
  set dx := x₂ - 1 / 2
  set dy := y₂ - (-1 / 2)
  have hdx_eq : dx * D = 2 / 5 - a₁ * μ / 2 := by
    calc (D⁻¹ * (9 / 10) - 1 / 2) * D = (D⁻¹ * D) * (9 / 10) - (1 / 2) * D := by ring
      _ = 2 / 5 - a₁ * μ / 2 := by rw [hD_inv]; dsimp only [D]; ring
  have hdy_eq : dy * D = -2 / 5 + a₁ / 2 + a₁ * μ / 2 := by
    calc (D⁻¹ * (-9 / 10 + a₁ / 2) - (-1 / 2)) * D
        = (D⁻¹ * D) * (-9 / 10 + a₁ / 2) + (1 / 2) * D := by ring
      _ = -2 / 5 + a₁ / 2 + a₁ * μ / 2 := by rw [hD_inv]; dsimp only [D]; ring
  have hdx_pos : 0 < dx :=
    pos_of_mul_pos_left (by rw [hdx_eq]; dsimp only [μ]; linarith) hD_pos.le
  have hdx_lt : dx < 2 / 5 :=
    lt_of_mul_lt_mul_right (by rw [hdx_eq]; dsimp only [D, μ]; linarith) hD_pos.le
  have hdy_lt : dy < -3 / 10 :=
    lt_of_mul_lt_mul_right (by rw [hdy_eq]; dsimp only [D, μ]; linarith) hD_pos.le
  have hnorm_pos : 0 < ‖vec2 dx dy‖ := by
    have hsq : 0 < ‖vec2 dx dy‖ ^ 2 := by rw [norm_vec2_sq]; nlinarith
    nlinarith [norm_nonneg (vec2 dx dy)]
  rw [localLipHatL_def, weightedNorm_concatDiagInv_ones, weightedNorm_concatDiag_ones]
  change 1 / 2 ≤ ‖symmSumOp (vec2 x₂ y₂) - delayedCyclicOp symmSumOp (vec2 x₂ y₂)
      (vec2 (1 / 2) (-1 / 2))‖ / ‖vec2 x₂ y₂ - vec2 (1 / 2) (-1 / 2)‖
  rw [symmSumOp_vec2, delayedCyclicOp_symmSumOp_vec2, vec2_sub, vec2_sub]
  change 1 / 2 ≤ ‖vec2 (x₂ + y₂ - (1 / 2 + -1 / 2)) (x₂ + y₂ - (x₂ + -1 / 2))‖ / ‖vec2 dx dy‖
  rw [le_div_iff₀ hnorm_pos]
  have hsq : ((1 / 2 : ℝ) * ‖vec2 dx dy‖) ^ 2 ≤
      ‖vec2 (x₂ + y₂ - (1 / 2 + -1 / 2)) (x₂ + y₂ - (x₂ + -1 / 2))‖ ^ 2 := by
    rw [mul_pow, norm_vec2_sq, norm_vec2_sq, show x₂ + y₂ - (x₂ + -1 / 2) = dy by
      dsimp only [dy]; ring]
    nlinarith [sq_nonneg (x₂ + y₂ - (1 / 2 + -1 / 2)),
      show (3 / 10 : ℝ) ^ 2 < dy ^ 2 by nlinarith, show dx ^ 2 < (2 / 5 : ℝ) ^ 2 by nlinarith]
  nlinarith [norm_nonneg (vec2 dx dy),
    norm_nonneg (vec2 (x₂ + y₂ - (1 / 2 + -1 / 2)) (x₂ + y₂ - (x₂ + -1 / 2)))]

/-- Genuine-carrier counterexample on the two-block Euclidean space $\mathbb{R} \oplus \mathbb{R}$
with unit metric $\boldsymbol{\Lambda} = \mathbf{I}_2$, monotone symmetric linear operator
$\mathbf{F}(x, y) = (x + y, x + y)$, strongly convex quadratic regularizer
$g^i(v) = \frac{\mu}{2}\|v\|^2$ ($\mu = 10^{-5} > 0$), global Lipschitz constants
$L = \widehat{L} = 2$, default hyperparameters $(\beta, \gamma, \rho) = (4/5, 1/5, 6/5)$, initial
point $\mathbf{u}_0 = (1, -1)$, and initial step size $a_0 = 10^5$: both initialization bounds
$s_\infty / 2 < a_0$ and $\sqrt{2} a_0 L_1 \le 1$ hold, yet at horizon $K = 26$ the set of good
iterations is $I_1 = \{1\}$ and the initial $k = 2$ excursion $J = \{2, \dots, 26\}$ of length
$|J| = 25 \ge \lfloor 26 / (|I_1| + 1) \rfloor = 13$ has anchor $a_{k-2} = a_0 \notin \{a_1, \dots,
a_{26}\}$, so every $a_j$ ($1 \le j \le 26$) and the cumulative weight $A_{26} = \sum_{j=1}^{26}
\theta_j a_j$ are strictly smaller than $(s_\infty / 2)\rho_0^{2\lfloor 26 / (|I_1| + 1) \rfloor}
\le (s_\infty / 2)\rho_0^{2|J|}$. -/
theorem counterexample_global_convergence_initial_excursion :
    let lam : ∀ i : Fin 2, Fin (svmDim 1 1 i) → ℝ := fun _ _ ↦ 1
    let F : TotalVec (svmDim 1 1) → TotalVec (svmDim 1 1) :=
      fun u ↦ svmPair (blockExtract u 0 + blockExtract u 1) (blockExtract u 0 + blockExtract u 1)
    let μ : ℝ := 1 / 100000
    let gBlock : ∀ i : Fin 2, BlockVec (svmDim 1 1) i → EReal :=
      fun _ v ↦ (((μ / 2) * ‖v‖ ^ 2 : ℝ) : EReal)
    let u₀ : TotalVec (svmDim 1 1) :=
      svmPair (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 (-1))
    let a₀ : ℝ := 100000
    let sInf := aducaStepInf (4 / 5) (1 / 5) (6 / 5) 2 2
    let ρ₀ := aducaRhoZero (4 / 5) (1 / 5) (6 / 5)
    let aSeq := aducaOnlineA lam F gBlock (4 / 5) (1 / 5) (6 / 5) μ u₀ a₀
    let θ := aducaTheta (6 / 5) (4 / 5) μ aSeq
    let J : Finset ℕ := Finset.Icc 2 26
    ValidHyperparams (4 / 5) (1 / 5) (6 / 5) ∧ 0 < μ ∧
    MonotoneSolvableVI F (blockSumEReal gBlock) ∧
    BlockStronglyConvexReg lam gBlock μ ∧
    GlobalDualLipschitz lam F 2 2 ∧ LocalBlockLipschitzOp lam F ∧
    sInf / 2 < a₀ ∧ BacktrackStopCond lam F gBlock u₀ a₀ ∧
    goodIters sInf aSeq 26 = {1} ∧
    (∀ j ∈ J, j ∈ Finset.Icc 1 26 \ goodIters sInf aSeq 26) ∧
    26 / ((goodIters sInf aSeq 26).card + 1) ≤ J.card ∧
    (∀ j ∈ Finset.Icc 1 26,
      aSeq j < (sInf / 2) * ρ₀ ^ (2 * (26 / ((goodIters sInf aSeq 26).card + 1)))) ∧
    (∀ j ∈ Finset.Icc 1 26, aSeq j < (sInf / 2) * ρ₀ ^ (2 * J.card)) ∧
    ∑ j ∈ Finset.Icc 1 26, θ j * aSeq j <
      (sInf / 2) * ρ₀ ^ (2 * (26 / ((goodIters sInf aSeq 26).card + 1))) ∧
    (sInf / 2) * ρ₀ ^ (2 * (26 / ((goodIters sInf aSeq 26).card + 1))) ≤
      (sInf / 2) * ρ₀ ^ (2 * J.card) := by
  intro lam F μ gBlock u₀ a₀ sInf ρ₀ aSeq θ J
  have hF_eq : F = symmSumOp := rfl
  have hu₀_eq : u₀ = vec2 1 (-1) := rfl
  have hμ_pos : 0 < μ := by norm_num [μ]
  have ha₀_pos : 0 < a₀ := by norm_num [a₀]
  have hg_sum : blockSumEReal gBlock = fun u ↦ (((μ / 2) * ‖u‖ ^ 2 : ℝ) : EReal) :=
    blockSumEReal_ones_quad μ
  have hmono : MonotoneSolvableVI F (blockSumEReal gBlock) := by
    refine ⟨GameTheory.isMonotoneOperatorOn_iff.mpr fun w₁ _ w₂ _ ↦ ?_,
      0, isGMVISolution_iff.mpr fun u ↦ ?_⟩
    · rw [eq_vec2 w₁, eq_vec2 w₂, hF_eq, symmSumOp_vec2, symmSumOp_vec2, vec2_sub, vec2_sub,
        inner_vec2]
      nlinarith [sq_nonneg (((blockExtract w₁ 0).ofLp 0 - (blockExtract w₂ 0).ofLp 0) +
        ((blockExtract w₁ 1).ofLp 0 - (blockExtract w₂ 1).ofLp 0))]
    · rw [hg_sum]; dsimp only
      rw [norm_zero, zero_pow (by norm_num), mul_zero, sub_zero, EReal.coe_zero, sub_zero,
        ← EReal.coe_add, EReal.coe_nonneg, eq_vec2 u, hF_eq, symmSumOp_vec2, inner_vec2]
      have h1 : 0 ≤ ((blockExtract u 0).ofLp 0 + (blockExtract u 1).ofLp 0) ^ 2 := sq_nonneg _
      have h2 : 0 ≤ (μ / 2) * ‖vec2 ((blockExtract u 0).ofLp 0) ((blockExtract u 1).ofLp 0)‖ ^ 2 :=
        by positivity
      linarith
  have hgReg : BlockStronglyConvexReg lam gBlock μ := blockStronglyConvexReg_ones_quad hμ_pos.le
  have hGlobal : GlobalDualLipschitz lam F 2 2 := symmSumOp_globalDualLipschitz
  have hLocal : LocalBlockLipschitzOp lam F := hGlobal.localBlockLipschitzOp isPosBlockDiag_ones
  obtain ⟨hChat_gt, hChat_lt, hChat_le_C, _⟩ := default_aducaConstChat_bounds
  have hsInf_eq : sInf = aducaConstChat (4 / 5) (1 / 5) (6 / 5) / 2 := by
    dsimp only [sInf]
    rw [aducaStepInf_def, min_eq_right (div_le_div_of_nonneg_right hChat_le_C (by norm_num))]
  have hsInf_half_bounds : (79 / 4000 : ℝ) < sInf / 2 ∧ sInf / 2 < 1 / 50 := by
    rw [hsInf_eq]; constructor <;> linarith
  have hsInf_lt_a0 : sInf / 2 < a₀ := by dsimp only [a₀]; linarith [hsInf_half_bounds.2]
  have hFu0 : F u₀ = 0 := by rw [hu₀_eq, hF_eq, symmSumOp_vec2]; norm_num [vec2_zero]
  have htrial_a0 : backtrackTrialU1 lam F gBlock u₀ a₀ = vec2 (1 / 2) (-1 / 2) := by
    rw [backtrackTrialU1_def, hg_sum, hFu0,
      proxLinearStep_ones_quad concatDiag_ones ha₀_pos hμ_pos.le, smul_zero, sub_zero,
      hu₀_eq, vec2_smul]
    congr 1 <;> norm_num [a₀, μ]
  have hFu1 : F (vec2 (1 / 2) (-1 / 2)) = 0 := by
    rw [hF_eq, symmSumOp_vec2]; norm_num [vec2_zero]
  have hL1_zero : localLipL lam F (vec2 (1 / 2) (-1 / 2)) u₀ = 0 := by
    rw [localLipL_def, hFu1, hFu0, sub_self, weightedNorm_concatDiagInv_ones, norm_zero, zero_div]
  have hstop : BacktrackStopCond lam F gBlock u₀ a₀ := by
    rw [backtrackStopCond_iff, backtrackTrialL1_def, htrial_a0, hL1_zero, mul_zero]
    exact zero_le_one
  have hu0_online : aducaOnlineU lam F gBlock (4 / 5) (1 / 5) (6 / 5) μ u₀ a₀ 0 = u₀ :=
    aducaOnlineU_eq_aducaU _ _ _ _ _ _ _ _ _ 0 ▸ aducaU_zero _ _ _ _ _ _ _ _
  have hu1_online : aducaOnlineU lam F gBlock (4 / 5) (1 / 5) (6 / 5) μ u₀ a₀ 1 =
      vec2 (1 / 2) (-1 / 2) := by
    rw [aducaOnlineU_eq_aducaU, aducaU_one, aducaOnlineA_zero, ← backtrackTrialU1_def, htrial_a0]
  have hnorm_u1_u0 : ‖vec2 (1 / 2) (-1 / 2) - u₀‖ = 1 / Real.sqrt 2 := by
    rw [hu₀_eq, vec2_sub]
    exact norm_vec2_eq_of_sq (by positivity) (by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num)
  have hhatL1_eq : localLipHatL lam F (vec2 (1 / 2) (-1 / 2)) u₀ = 1 / Real.sqrt 2 := by
    rw [localLipHatL_def, weightedNorm_concatDiagInv_ones, weightedNorm_concatDiag_ones,
      hnorm_u1_u0, hFu1, hu₀_eq, hF_eq, delayedCyclicOp_symmSumOp_vec2, zero_sub, norm_neg,
      norm_vec2_eq_of_sq (r := 1 / 2) (by norm_num) (by norm_num), div_div_eq_mul_div, div_one,
      eq_div_iff (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    linarith [mul_assoc (1 / 2 : ℝ) (Real.sqrt 2) (Real.sqrt 2)]
  have ha1_eq : aSeq 1 = Real.sqrt 2 * aducaConstChat (4 / 5) (1 / 5) (6 / 5) := by
    dsimp only [aSeq]
    rw [aducaOnlineA_of_pos _ _ _ _ _ _ _ _ _ 1 le_rfl, Nat.sub_self, aducaOnlineA_zero,
      stepAt_neg_of_lt_zero _ _ (by omega), hu1_online, hu0_online, hL1_zero, hhatL1_eq,
      aducaGlobalStepRule_def, div_self ha₀_pos.ne', Real.sqrt_one, mul_one, mul_one,
      default_aducaRhoZero, minDivInf_def, minDivInf_def,
      ite_eq_left_iff.mpr (fun h ↦ absurd (by positivity : (0 : ℝ) < 1 / Real.sqrt 2) h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl 0)), div_div_eq_mul_div, div_one,
      mul_comm (aducaConstChat (4 / 5) (1 / 5) (6 / 5)) (Real.sqrt 2)]
    refine min_eq_right ?_
    have hs2_lt2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hChat_pos := (aducaConstChat_pos validHyperparams_default).le
    dsimp only [a₀]; nlinarith
  have ha1_bounds : sInf / 2 ≤ aSeq 1 ∧ 1 / 9 < aSeq 1 ∧ aSeq 1 < 18 / 125 := by
    have hChat_pos := aducaConstChat_pos validHyperparams_default
    set a1v : ℝ := aSeq 1; have ha1v_eq : a1v = _ := ha1_eq; clear_value a1v
    have ha1_pos : 0 < a1v := by rw [ha1v_eq]; positivity
    have ha1_sq : a1v ^ 2 = 3375 / 268222 := by
      rw [ha1v_eq, mul_pow, Real.sq_sqrt (by norm_num), default_aducaConstChat_sq]; norm_num
    refine ⟨?_, ?_, ?_⟩
    · rw [ha1v_eq, hsInf_eq]
      have hs2_ge1 : (1 : ℝ) ≤ Real.sqrt 2 := by rw [Real.le_sqrt zero_le_one zero_le_two]; norm_num
      nlinarith
    · nlinarith [show (1 / 9 : ℝ) ^ 2 < 3375 / 268222 by norm_num]
    · nlinarith [show (3375 / 268222 : ℝ) < (18 / 125 : ℝ) ^ 2 by norm_num]
  have hv1_online : aducaOnlineV lam F gBlock (4 / 5) (1 / 5) (6 / 5) μ u₀ a₀ 1 =
      vec2 (9 / 10) (-9 / 10) := by
    rw [aducaOnlineV_eq_aducaV, aducaV_succ, aducaV_zero, ← aducaOnlineU_eq_aducaU, Nat.zero_add,
      hu1_online, hu₀_eq, vec2_smul, vec2_smul, vec2_add]
    congr 1 <;> norm_num
  have hfbar1_eq : aducaFbar lam F gBlock (4 / 5) (6 / 5) μ u₀ aSeq 1 = vec2 0 (-1 / 2) := by
    rw [aducaFbar_succ, aducaFtilde_zero, aducaU_zero, sub_self, smul_zero, add_zero,
      aducaFtilde_succ, aducaU_zero, ← aducaOnlineU_eq_aducaU, Nat.zero_add, hu1_online, hu₀_eq,
      hF_eq, delayedCyclicOp_symmSumOp_vec2]
    congr 1 <;> norm_num
  have ha1_pos : 0 < aSeq 1 := by linarith [ha1_bounds.2.1]
  have hu2_online : aducaOnlineU lam F gBlock (4 / 5) (1 / 5) (6 / 5) μ u₀ a₀ 2 =
      vec2 ((1 + aSeq 1 * μ)⁻¹ * (9 / 10)) ((1 + aSeq 1 * μ)⁻¹ * (-9 / 10 + aSeq 1 / 2)) := by
    rw [aducaOnlineU_eq_aducaU, aducaU_add_two lam F gBlock (4 / 5) (6 / 5) μ u₀ aSeq 0,
      Nat.zero_add, ← aducaOnlineV_eq_aducaV, hv1_online, hfbar1_eq]
    refine totalVec_svmDim_ext ?_ ?_
    · rw [blockExtract_blockReassemble,
        proxLinearStep_ones_quad (blockDiag_ones 0) ha1_pos hμ_pos.le,
        blockExtract_vec2_zero, blockExtract_vec2_zero, blockExtract_vec2_zero]
      ext j; fin_cases j
      simp only [Fin.zero_eta, Fin.isValue, PiLp.smul_apply, PiLp.sub_apply,
        PiLp.single_eq_same, smul_eq_mul]; ring
    · rw [blockExtract_blockReassemble,
        proxLinearStep_ones_quad (blockDiag_ones 1) ha1_pos hμ_pos.le,
        blockExtract_vec2_one, blockExtract_vec2_one, blockExtract_vec2_one]
      ext j; fin_cases j
      simp only [Fin.zero_eta, Fin.isValue, PiLp.smul_apply, PiLp.sub_apply,
        PiLp.single_eq_same, smul_eq_mul]; ring
  have hhatL2_ge : (1 / 2 : ℝ) ≤
      localLipHatL lam F (aducaOnlineU lam F gBlock (4 / 5) (1 / 5) (6 / 5) μ u₀ a₀ 2)
        (aducaOnlineU lam F gBlock (4 / 5) (1 / 5) (6 / 5) μ u₀ a₀ 1) := by
    rw [hu2_online, hu1_online]
    exact symmSumOp_localLipHatL_step2_ge_half ha1_bounds.2.1 ha1_bounds.2.2
  have hsm := simpleUnknownMuStepCond_aducaOnlineA lam F gBlock validHyperparams_default μ u₀
    ha₀_pos
  have ha2_lt : aSeq 2 < 1 / 5000 := by
    have hlip := hsm.lip_hatL_const validHyperparams_default (k := 2) (by decide)
    rw [show (((2 : ℕ) : ℤ) - 2) = ((0 : ℕ) : ℤ) by omega, stepAt_natCast,
      show (2 - 1 : ℕ) = 1 from rfl, aducaOnlineA_zero] at hlip
    have hsqrt_lt : Real.sqrt (aSeq 1 / a₀) < 3 / 2500 := by
      have hrat : aSeq 1 / a₀ < (3 / 2500 : ℝ) ^ 2 := by dsimp only [a₀]; linarith [ha1_bounds.2.2]
      simpa only [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2500)] using
        Real.sqrt_lt_sqrt (div_nonneg ha1_pos.le ha₀_pos.le) hrat
    have hhalf_a2 : (1 / 2 : ℝ) * aSeq 2 ≤ aSeq 2 * localLipHatL lam F
        (aducaOnlineU lam F gBlock (4 / 5) (1 / 5) (6 / 5) μ u₀ a₀ 2)
        (aducaOnlineU lam F gBlock (4 / 5) (1 / 5) (6 / 5) μ u₀ a₀ 1) := by
      rw [mul_comm (1 / 2 : ℝ) (aSeq 2)]; exact mul_le_mul_of_nonneg_left hhatL2_ge (hsm.a_pos 2).le
    have hrhs_lt : aducaConstChat (4 / 5) (1 / 5) (6 / 5) * Real.sqrt (aSeq 1 / a₀) <
        (2 / 25) * (3 / 2500) :=
      mul_lt_mul'' hChat_lt hsqrt_lt (aducaConstChat_pos validHyperparams_default).le
        (Real.sqrt_nonneg _)
    linarith [lt_of_le_of_lt (le_trans hhalf_a2 hlip) hrhs_lt]
  have ha_le_pow : ∀ m : ℕ, aSeq (2 + m) ≤ ρ₀ ^ m * aSeq 2 := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      have hgrow : aSeq (2 + m + 1) ≤ ρ₀ * aSeq (2 + m) := by
        simpa only [Nat.add_sub_cancel] using hsm.le_rhoZero (2 + m + 1) (by omega)
      calc aSeq (2 + (m + 1)) = aSeq (2 + m + 1) := by ring_nf
        _ ≤ ρ₀ * aSeq (2 + m) := hgrow
        _ ≤ ρ₀ * (ρ₀ ^ m * aSeq 2) :=
          mul_le_mul_of_nonneg_left ih (aducaRhoZero_pos validHyperparams_default).le
        _ = ρ₀ ^ (m + 1) * aSeq 2 := by rw [pow_succ']; ring
  have hρ0_val : ρ₀ = 144 / 125 := default_aducaRhoZero
  have hex_bad : ∀ j ∈ J, aSeq j < sInf / 2 := by
    intro j hj; rcases Finset.mem_Icc.mp hj with ⟨hj2, hj26⟩
    have hpow_le : ρ₀ ^ (j - 2) ≤ ρ₀ ^ 24 := by
      rw [hρ0_val]; exact pow_le_pow_right₀ (by norm_num) (by omega)
    have h1 : aSeq j ≤ ρ₀ ^ 24 * aSeq 2 := by
      rw [show j = 2 + (j - 2) by omega]
      exact le_trans (ha_le_pow (j - 2)) (mul_le_mul_of_nonneg_right hpow_le (hsm.a_pos 2).le)
    have h2 : ρ₀ ^ 24 * aSeq 2 < (144 / 125 : ℝ) ^ 24 * (1 / 5000) := by
      rw [← hρ0_val]; exact mul_lt_mul_of_pos_left ha2_lt (by rw [hρ0_val]; positivity)
    exact lt_trans (lt_of_le_of_lt h1 (lt_trans h2 (by norm_num))) hsInf_half_bounds.1
  have hgood_eq : goodIters sInf aSeq 26 = {1} := by
    ext j; rw [goodIters_def, Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    refine ⟨fun ⟨⟨hj1, hj26⟩, hge⟩ ↦ ?_, by rintro rfl; exact ⟨⟨le_rfl, by decide⟩, ha1_bounds.1⟩⟩
    by_contra hne1
    exact not_lt_of_ge hge (hex_bad j (Finset.mem_Icc.mpr ⟨by omega, hj26⟩))
  have hJ_sdiff : ∀ j ∈ J, j ∈ Finset.Icc 1 26 \ goodIters sInf aSeq 26 := by
    intro j hj; rcases Finset.mem_Icc.mp hj with ⟨hj2, hj26⟩
    rw [hgood_eq, Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_singleton]
    exact ⟨⟨by omega, hj26⟩, by omega⟩
  have hJ_card : J.card = 25 := by dsimp only [J]; rw [Nat.card_Icc]
  have hdiv_eq : 26 / ((goodIters sInf aSeq 26).card + 1) = 13 := by
    rw [hgood_eq, Finset.card_singleton]
  have hpow26_gt : (3 / 4 : ℝ) < (sInf / 2) * ρ₀ ^ 26 := by
    rw [hρ0_val]
    exact lt_trans (by norm_num : (3 / 4 : ℝ) < (79 / 4000) * (144 / 125 : ℝ) ^ 26)
      (mul_lt_mul_of_pos_right hsInf_half_bounds.1 (by positivity))
  have hpow_le_50 : (sInf / 2) * ρ₀ ^ 26 ≤ (sInf / 2) * ρ₀ ^ 50 := by
    refine mul_le_mul_of_nonneg_left ?_ (le_trans (by norm_num) hsInf_half_bounds.1.le)
    rw [hρ0_val]; exact pow_le_pow_right₀ (by norm_num) (by decide)
  have haj_lt_26 : ∀ j ∈ Finset.Icc 1 26, aSeq j < (sInf / 2) * ρ₀ ^ 26 := by
    intro j hj; rcases Finset.mem_Icc.mp hj with ⟨hj1, hj26⟩
    by_cases hj_eq1 : j = 1
    · subst hj_eq1
      exact lt_trans (lt_trans ha1_bounds.2.2 (by norm_num : (18 / 125 : ℝ) < 3 / 4)) hpow26_gt
    · exact lt_trans (lt_trans (hex_bad j (Finset.mem_Icc.mpr ⟨by omega, hj26⟩))
        (lt_trans hsInf_half_bounds.2 (by norm_num : (1 / 50 : ℝ) < 3 / 4))) hpow26_gt
  have hθ1 : θ 1 = 50 / 49 := by
    dsimp only [θ, aSeq]
    rw [aducaTheta_succ, aducaTheta_zero, aducaOmega_def, aducaOnlineA_zero]; norm_num [a₀, μ]
  have ha_lt1 : ∀ k ∈ Finset.Icc 1 25, aSeq k < 1 := by
    intro k hk; rcases Finset.mem_Icc.mp hk with ⟨hk1, hk25⟩
    by_cases hk_eq1 : k = 1
    · subst hk_eq1; exact lt_trans ha1_bounds.2.2 (by norm_num)
    · exact lt_trans (hex_bad k (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
        (lt_trans hsInf_half_bounds.2 (by norm_num))
  have hθ_step : ∀ m : ℕ, m ≤ 25 → θ (1 + m) ≤ (50 / 49 : ℝ) * (100001 / 100000 : ℝ) ^ m := by
    intro m hm; induction m with
    | zero => simpa using hθ1.le
    | succ m ih =>
      have hak_pos : 0 < aSeq (1 + m) := hsm.a_pos (1 + m)
      have hak_lt1 : aSeq (1 + m) < 1 := ha_lt1 (1 + m) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have hω_pos : 0 < aducaOmega (6 / 5) (4 / 5) μ (aSeq (1 + m)) :=
        aducaOmega_pos validHyperparams_default hμ_pos.le hak_pos
      have hinv_ω : (aducaOmega (6 / 5) (4 / 5) μ (aSeq (1 + m)))⁻¹ ≤ 100001 / 100000 := by
        rw [aducaOmega_def, inv_div]
        have hden1 : 1 ≤ 1 + (6 / 5 : ℝ) * (4 / 5) * μ * aSeq (1 + m) := by
          linarith [show (0 : ℝ) ≤ (6 / 5) * (4 / 5) * μ * aSeq (1 + m) by positivity]
        have hle1 := div_le_self (by positivity : 0 ≤ 1 + μ * aSeq (1 + m)) hden1
        linarith [show μ * aSeq (1 + m) < 1 / 100000 by
          simpa only [μ, mul_one] using mul_lt_mul_of_pos_left hak_lt1 hμ_pos]
      change aducaTheta (6 / 5) (4 / 5) μ aSeq (1 + m + 1) ≤ _
      rw [aducaTheta_succ, div_eq_mul_inv]
      calc θ (1 + m) * (aducaOmega (6 / 5) (4 / 5) μ (aSeq (1 + m)))⁻¹
          ≤ ((50 / 49 : ℝ) * (100001 / 100000 : ℝ) ^ m) * (100001 / 100000) :=
            mul_le_mul (ih (by omega)) hinv_ω (inv_nonneg.mpr hω_pos.le) (by positivity)
        _ = (50 / 49 : ℝ) * (100001 / 100000 : ℝ) ^ (m + 1) := by rw [pow_succ]; ring
  have hθ_lt : ∀ j ∈ J, θ j < 11 / 10 := by
    intro j hj; rcases Finset.mem_Icc.mp hj with ⟨hj2, hj26⟩
    have hpow_le : (100001 / 100000 : ℝ) ^ (j - 1) ≤ (100001 / 100000 : ℝ) ^ 25 :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h1 : θ j ≤ (50 / 49 : ℝ) * (100001 / 100000 : ℝ) ^ 25 := by
      rw [show j = 1 + (j - 1) by omega]
      exact le_trans (hθ_step (j - 1) (by omega)) (mul_le_mul_of_nonneg_left hpow_le (by norm_num))
    exact lt_of_le_of_lt h1 (by norm_num)
  have hA26_lt : ∑ j ∈ Finset.Icc 1 26, θ j * aSeq j < 3 / 4 := by
    have hsplit : Finset.Icc 1 26 = insert 1 J := by
      dsimp only [J]; ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by dsimp only [J]; simp : 1 ∉ J)]
    have hterm1 : θ 1 * aSeq 1 < (50 / 49) * (18 / 125) := by
      rw [hθ1]; exact mul_lt_mul_of_pos_left ha1_bounds.2.2 (by norm_num)
    have hsumJ : ∑ j ∈ J, θ j * aSeq j ≤ ∑ _ ∈ J, (11 / 10 : ℝ) * (1 / 50) :=
      Finset.sum_le_sum fun j hj ↦ mul_le_mul (hθ_lt j hj).le
        (lt_trans (hex_bad j hj) hsInf_half_bounds.2).le (hsm.a_pos j).le (by norm_num)
    rw [Finset.sum_const, hJ_card, nsmul_eq_mul] at hsumJ
    exact lt_of_lt_of_le (add_lt_add_of_lt_of_le hterm1 hsumJ) (by norm_num)
  refine ⟨validHyperparams_default, hμ_pos, hmono, hgReg, hGlobal, hLocal, hsInf_lt_a0, hstop,
    hgood_eq, hJ_sdiff, by rw [hdiv_eq, hJ_card]; decide,
    fun j hj ↦ by rw [hdiv_eq]; exact haj_lt_26 j hj,
    fun j hj ↦ by rw [hJ_card]; exact lt_of_lt_of_le (haj_lt_26 j hj) hpow_le_50,
    by rw [hdiv_eq]; exact lt_trans hA26_lt hpow26_gt, by rw [hdiv_eq, hJ_card]; exact hpow_le_50⟩

end Papers.arxiv_2603_29128

end
