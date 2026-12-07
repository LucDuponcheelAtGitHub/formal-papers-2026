module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Koch, Akhilesh P. Nandan,
   "Generalized saddle-node ghosts and their composite structures in dynamical systems",
   arXiv:2604.05194 (v3), https://arxiv.org/abs/2604.05194v3. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Flow.HyperbolicSpectrum
public import Papers.arxiv_2604_05194.NormalForm

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Ghost Saddle-Node Bifurcations (`gSN`) in System (2)

Formalization of the ghost saddle-node bifurcation (`gSN`) from Section 2.4.1 and Supplementary
Fig. 9 of D. Koch and A. P. Nandan (*Generalized saddle-node ghosts and
their composite structures in dynamical systems*, `arXiv:2604.05194v3`):

1. **Parental 1D saddle-node branches (`gSNMinusPoint`, `gSNPlusPoint`,
   `gSN_parental_saddleNodes`)**: for `multiDimNormalForm 2 2 0` at $\mu_{\mathrm{crit}} =
   (\mu_1, 0)$ with $\mu_1 < 0$, $x_-(\mu_1) = (-\sqrt{-\mu_1}, 0)$ is a generalized $(1, 0)$
   saddle-node equilibrium and $x_+(\mu_1) = (+\sqrt{-\mu_1}, 0)$ is a generalized $(1, 1)$
   saddle-node equilibrium.
2. **Pre-bifurcation attracting and non-attracting 1D ghosts (`gSN_preBifurcation_two_ghosts`)**:
   for $\mu = (\mu_1, \mu_2)$ with $\mu_1 < 0 < \mu_2$ and any radius $0 < r < \sqrt{-\mu_1}$,
   $x_-(\mu_1)$ is a genuine $1$-dimensional attracting ghost (`Dynamics.IsAttractingGhost`) on
   $\overline{B}(x_-(\mu_1), r)$ and $x_+(\mu_1)$ is a genuine $(1, 1)$ non-attracting ghost
   (`Dynamics.IsNonAttractingGhost`) on $\overline{B}(x_+(\mu_1), r)$, with global slowness minimum
   $\frac{1}{2}\mu_2^2 > 0$ and spectra $\{-2\sqrt{-\mu_1}, 0\}$ and $\{+2\sqrt{-\mu_1}, 0\}$.
3. **Coalescence and post-bifurcation 2D attracting ghost (`gSN_coalescence_tendsto`)**: as
   $\mu_1 \to 0^-$, both 1D ghost branches $x_\pm(\mu_1)$ coalesce at $(0, 0)$, where for
   $\mu_1, \mu_2 > 0$, $(0, 0)$ becomes a $2$-dimensional attracting ghost on $\overline{B}(0, r)$.

## Source correspondence

* D. Koch and A. P. Nandan, `arXiv:2604.05194v3` (2026), Section 2.4.1 and Supplementary Fig. 9.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_05194

open Filter Metric Set Topology
open scoped ContDiff

section GhostSaddleNodeBifurcation

private noncomputable def coord2 (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap

private lemma gSNField_eq (x μ : EuclideanSpace ℝ (Fin 2)) :
    multiDimNormalForm 2 2 0 x μ = WithLp.toLp 2 ![μ 0 + x 0 ^ 2, μ 1 + x 1 ^ 2] := by
  ext i; fin_cases i <;> simp

private lemma gSNField_fderiv_eq (x μ : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun y ↦ multiDimNormalForm 2 2 0 y μ) x =
      diagEuclideanCLM ![2 * x 0, 2 * x 1] := by
  rw [fderiv_multiDimNormalForm]; ext v i; fin_cases i <;> simp

/-- Pre-bifurcation attracting 1D ghost location $x_-(\mu_1) = (-\sqrt{-\mu_1}, 0)$ for
`multiDimNormalForm 2 2 0`. -/
noncomputable def gSNMinusPoint (μ₁ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-Real.sqrt (-μ₁), 0]

/-- Coordinate evaluation of `gSNMinusPoint`. -/
@[simp, grind =]
lemma gSNMinusPoint_apply (μ₁ : ℝ) :
    gSNMinusPoint μ₁ = WithLp.toLp 2 ![-Real.sqrt (-μ₁), 0] := by rfl

/-- Pre-bifurcation non-attracting 1D ghost location $x_+(\mu_1) = (+\sqrt{-\mu_1}, 0)$ for
`multiDimNormalForm 2 2 0`. -/
noncomputable def gSNPlusPoint (μ₁ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.sqrt (-μ₁), 0]

/-- Coordinate evaluation of `gSNPlusPoint`. -/
@[simp, grind =]
lemma gSNPlusPoint_apply (μ₁ : ℝ) :
    gSNPlusPoint μ₁ = WithLp.toLp 2 ![Real.sqrt (-μ₁), 0] := by rfl

private lemma roots_fderiv_gSN_axis (s : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) :
    (Dynamics.complexCharpoly
      (fderiv ℝ (fun x ↦ multiDimNormalForm 2 2 0 x μ) (WithLp.toLp 2 ![s, 0])).toLinearMap).roots =
      {((2 * s : ℝ) : ℂ), (0 : ℂ)} := by
  have hcp : (fderiv ℝ (fun x ↦ multiDimNormalForm 2 2 0 x μ)
      (WithLp.toLp 2 ![s, 0])).toLinearMap.charpoly =
      (Polynomial.X - Polynomial.C (2 * s)) * Polynomial.X := by
    rw [gSNField_fderiv_eq, charpoly_diagEuclideanCLM, Fin.prod_univ_two]; simp
  rw [Dynamics.complexCharpoly_def, hcp, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_C, Polynomial.roots_mul
      (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) Polynomial.X_ne_zero),
    Polynomial.roots_X_sub_C, Polynomial.roots_X]
  simp

private noncomputable def kerGSNAxisEquiv {s : ℝ} (hs : s ≠ 0) (μ : EuclideanSpace ℝ (Fin 2)) :
    LinearMap.ker
      (fderiv ℝ (fun x ↦ multiDimNormalForm 2 2 0 x μ) (WithLp.toLp 2 ![s, 0])).toLinearMap ≃ₗ[ℝ]
      ℝ where
  toFun u := u.1 1
  invFun c := ⟨WithLp.toLp 2 ![0, c], by
    change (fderiv ℝ (fun x ↦ multiDimNormalForm 2 2 0 x μ) (WithLp.toLp 2 ![s, 0])) _ = 0
    rw [gSNField_fderiv_eq]; ext i; fin_cases i <;> simp⟩
  left_inv u := by
    let v : EuclideanSpace ℝ (Fin 2) := u.1
    have hu : diagEuclideanCLM ![2 * s, 0] v = 0 := by
      have h : (fderiv ℝ (fun x ↦ multiDimNormalForm 2 2 0 x μ) (WithLp.toLp 2 ![s, 0])) v = 0 :=
        u.2
      rw [gSNField_fderiv_eq] at h; simpa using h
    have hv0 : v 0 = 0 := by
      have h0 : 2 * s * v 0 = 0 := by
        simpa using congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) hu
      exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero two_ne_zero hs)
    ext i; fin_cases i <;> simp [v, hv0]
  right_inv _ := by simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma isSaddleNode_gSN_axis {μ₁ s : ℝ} (hs_sq : s ^ 2 = -μ₁) (hs_ne : s ≠ 0) :
    Dynamics.IsSaddleNodeEquilibrium (multiDimNormalForm 2 2 0) 1 (if 0 < s then 1 else 0)
      (WithLp.toLp 2 ![s, 0]) (WithLp.toLp 2 ![μ₁, 0]) := by
  rw [Dynamics.isSaddleNodeEquilibrium_iff]
  let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![s, 0]
  let μCrit : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![μ₁, 0]
  have h2s_ne : ((2 * s : ℝ) : ℂ) ≠ 0 := by exact_mod_cast mul_ne_zero two_ne_zero hs_ne
  have hsing : ({(0 : ℂ)} : Multiset ℂ) = (0 : ℂ) ::ₘ 0 := rfl
  refine ⟨⟨le_rfl, by split_ifs <;> omega⟩, contDiff_omega_multiDimNormalForm 2 2 0,
    by
      rw [gSNField_eq]; ext i; fin_cases i
      · simp; linarith
      · simp, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · rw [roots_fderiv_gSN_axis s μCrit, Multiset.insert_eq_cons,
        Multiset.count_cons_of_ne h2s_ne.symm, hsing, Multiset.count_cons_self, Multiset.count_zero]
    · rw [(kerGSNAxisEquiv hs_ne μCrit).finrank_eq, Module.finrank_self]
  · refine ⟨Set.univ, fun _ _ ↦ WithLp.toLp 2 ![0, 1], fun _ _ ↦ coord2 1, fun _ _ ↦ 0,
      isOpen_univ, mem_univ _, fun _ ↦ continuousOn_const, fun _ ↦ continuousOn_const,
      fun _ ↦ continuousOn_const, fun _ ↦ rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro ρ _; rw [Fintype.linearIndependent_iff]; intro c hc i; fin_cases i
      simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hc
    · intro ρ _; rw [Fintype.linearIndependent_iff]; intro c hc i; fin_cases i
      simpa [coord2] using DFunLike.congr_fun hc (WithLp.toLp 2 ![0, 1])
    · intro ρ _ i; fin_cases i; dsimp only; rw [gSNField_fderiv_eq]
      ext r; fin_cases r <;> simp
    · intro ρ _ i; fin_cases i; dsimp only; rw [gSNField_fderiv_eq]
      ext y; simp [coord2]
    · intro i; fin_cases i; refine ⟨1, ?_⟩
      change (fderiv ℝ (fun ρ ↦ multiDimNormalForm 2 2 0 xStar ρ) μCrit
        (EuclideanSpace.single 1 1)) 1 ≠ 0
      rw [fderiv_param_multiDimNormalForm_apply]; simp
    · intro u hu hker
      have hu0 : u 0 = 0 := by
        dsimp only at hker; rw [gSNField_fderiv_eq] at hker
        have h0 : 2 * s * u 0 = 0 := by
          simpa [xStar] using congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hker
        exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero two_ne_zero hs_ne)
      have hu1 : u 1 ≠ 0 := fun h1 ↦ hu (by ext r; fin_cases r <;> simp [hu0, h1])
      refine ⟨0, ?_⟩
      change (iteratedFDeriv ℝ 2 (fun x ↦ multiDimNormalForm 2 2 0 x μCrit) xStar ![u, u]) 1 ≠ 0
      rw [iteratedFDeriv_two_multiDimNormalForm]; simp [hu1]
  · classical
    rcases lt_or_gt_of_ne hs_ne with hneg | hpos
    · simp only [not_lt_of_gt hneg, ↓reduceIte]
      refine ⟨?_, ?_⟩
      · rw [Dynamics.posRealPartEigenCount_def, roots_fderiv_gSN_axis s μCrit,
          Multiset.insert_eq_cons, Multiset.countP_cons, hsing, Multiset.countP_cons,
          Multiset.countP_zero]
        simp [not_lt_of_gt hneg]
      · rw [Dynamics.negRealPartEigenCount_def, roots_fderiv_gSN_axis s μCrit,
          Multiset.insert_eq_cons, Multiset.countP_cons, hsing, Multiset.countP_cons,
          Multiset.countP_zero]
        simp [hneg]
    · simp only [hpos, ↓reduceIte]
      refine ⟨?_, ?_⟩
      · rw [Dynamics.posRealPartEigenCount_def, roots_fderiv_gSN_axis s μCrit,
          Multiset.insert_eq_cons, Multiset.countP_cons, hsing, Multiset.countP_cons,
          Multiset.countP_zero]
        simp [hpos]
      · rw [Dynamics.negRealPartEigenCount_def, roots_fderiv_gSN_axis s μCrit,
          Multiset.insert_eq_cons, Multiset.countP_cons, hsing, Multiset.countP_cons,
          Multiset.countP_zero]
        simp [hpos.le]

/-- For every $\mu_1 < 0$, at the bifurcation parameter $\mu_{\mathrm{crit}} = (\mu_1, 0)$,
`gSNMinusPoint μ₁` is a generalized $(1, 0)$ saddle-node equilibrium and `gSNPlusPoint μ₁` is a
generalized $(1, 1)$ saddle-node equilibrium of `multiDimNormalForm 2 2 0`. -/
theorem gSN_parental_saddleNodes {μ₁ : ℝ} (hμ₁ : μ₁ < 0) :
    Dynamics.IsSaddleNodeEquilibrium (multiDimNormalForm 2 2 0) 1 0
      (gSNMinusPoint μ₁) (WithLp.toLp 2 ![μ₁, 0]) ∧
    Dynamics.IsSaddleNodeEquilibrium (multiDimNormalForm 2 2 0) 1 1
      (gSNPlusPoint μ₁) (WithLp.toLp 2 ![μ₁, 0]) := by
  have hs_pos : 0 < Real.sqrt (-μ₁) := Real.sqrt_pos.mpr (neg_pos.mpr hμ₁)
  have hs_sq : Real.sqrt (-μ₁) ^ 2 = -μ₁ := Real.sq_sqrt (neg_pos.mpr hμ₁).le
  refine ⟨?_, ?_⟩
  · simpa [gSNMinusPoint_apply, not_lt.mpr (neg_nonpos.mpr hs_pos.le)] using
      isSaddleNode_gSN_axis (s := -Real.sqrt (-μ₁)) (by rw [neg_sq, hs_sq])
        (neg_ne_zero.mpr hs_pos.ne')
  · simpa [gSNPlusPoint_apply, hs_pos] using
      isSaddleNode_gSN_axis (s := Real.sqrt (-μ₁)) hs_sq hs_pos.ne'

private lemma gSN_saddleNode_param_zero_coord {jHat kHat : ℕ}
    {xHat μHat : EuclideanSpace ℝ (Fin 2)}
    (hsn : Dynamics.IsSaddleNodeEquilibrium (multiDimNormalForm 2 2 0) jHat kHat xHat μHat) :
    (μHat 0 ≤ 0 ∧ μHat 1 ≤ 0) ∧ (μHat 0 = 0 ∨ μHat 1 = 0) := by
  have hnonpos := multiDimNormalForm_param_nonpos_of_eq_zero le_rfl hsn.eq_zero
  refine ⟨⟨hnonpos 0, hnonpos 1⟩, ?_⟩
  rcases Dynamics.isSaddleNodeEquilibrium_iff.mp hsn with ⟨⟨hj, -⟩, -, heq, ⟨-, hker⟩, -⟩
  have hne : LinearMap.ker
      (fderiv ℝ (fun x ↦ multiDimNormalForm 2 2 0 x μHat) xHat).toLinearMap ≠ ⊥ := by
    intro hbot; have hpos : 0 < jHat := hj; rw [← hker, hbot, finrank_bot] at hpos
    exact Nat.lt_irrefl 0 hpos
  obtain ⟨u, hu_ker, hu_ne⟩ := (Submodule.ne_bot_iff _).mp hne
  have hu_eq : (fderiv ℝ (fun x ↦ multiDimNormalForm 2 2 0 x μHat) xHat) u = 0 :=
    LinearMap.mem_ker.mp hu_ker
  rw [gSNField_fderiv_eq] at hu_eq
  have h0 : 2 * xHat 0 * u 0 = 0 := by
    simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hu_eq
  have h1 : 2 * xHat 1 * u 1 = 0 := by
    simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hu_eq
  have hx_or : xHat 0 = 0 ∨ xHat 1 = 0 := by
    by_contra! hx_ne
    have hu0 : u 0 = 0 := (mul_eq_zero.mp h0).resolve_left (mul_ne_zero two_ne_zero hx_ne.1)
    have hu1 : u 1 = 0 := (mul_eq_zero.mp h1).resolve_left (mul_ne_zero two_ne_zero hx_ne.2)
    exact hu_ne (by ext i; fin_cases i <;> [exact hu0; exact hu1])
  rw [gSNField_eq] at heq
  rcases hx_or with hx0 | hx1
  · left
    have hc := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    simp only [Matrix.cons_val_zero, hx0, PiLp.zero_apply] at hc; linarith
  · right
    have hc := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, hx1, PiLp.zero_apply] at hc; linarith

private lemma isGhostCandidateAt_gSN_branch {s r : ℝ} (hr0 : 0 < r) (hrs : r < |s|)
    {μ' : EuclideanSpace ℝ (Fin 2)} (hμ'1 : 0 < μ' 1)
    {x' : ℝ} (hx'_sq : x' ^ 2 = -μ' 0) (hx'_sign : 0 < x' * s)
    (hx'_dist : |x' - s| ≤ r) :
    Dynamics.IsGhostCandidateAt (multiDimNormalForm 2 2 0) μ'
      (Metric.closedBall (WithLp.toLp 2 ![s, 0]) r) (WithLp.toLp 2 ![x', 0]) := by
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![s, 0]
  let xg : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x', 0]
  rw [Dynamics.isGhostCandidateAt_iff]
  have hxg_mem : xg ∈ Metric.closedBall x₀ r := by
    rw [Metric.mem_closedBall, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) hr0.le,
      PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp only [xg, x₀, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_zero]
    nlinarith [sq_abs (x' - s), abs_nonneg (x' - s)]
  refine ⟨hxg_mem, ?_, ?_, ?_⟩
  · rw [Dynamics.kineticSlowness_pos_iff]; intro hz
    rw [gSNField_eq] at hz
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hz
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, PiLp.zero_apply] at h1; linarith
  · intro x hx_mem hx_ne
    rw [Dynamics.kineticSlowness_apply, Dynamics.kineticSlowness_apply,
      mul_lt_mul_iff_right₀ (by norm_num), gSNField_eq, gSNField_eq,
      PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Real.norm_eq_abs, sq_abs]
    rw [show μ' 0 + x' ^ 2 = 0 by linarith]
    rcases ne_or_eq (x 1) 0 with hx1 | hx1
    · nlinarith [sq_pos_iff.mpr hx1, sq_nonneg (x 1 ^ 2), sq_nonneg (μ' 0 + x 0 ^ 2)]
    · have hx0_ne : x 0 ≠ x' := fun h0 ↦ hx_ne (by ext i; fin_cases i <;> simp [h0, hx1])
      have hx0_dist : |x 0 - s| ≤ r := by
        simpa [x₀, Real.norm_eq_abs] using (PiLp.norm_apply_le (x - x₀) 0).trans
          (by simpa [Metric.mem_closedBall, dist_eq_norm] using hx_mem)
      have hx0_sign : 0 < x 0 * s := by
        rcases lt_or_gt_of_ne (abs_pos.mp (hr0.trans hrs)) with hs_neg | hs_pos
        · have hs_abs : |s| = -s := abs_of_neg hs_neg
          exact mul_pos_of_neg_of_neg (by linarith [(abs_le.mp hx0_dist).2, hs_abs]) hs_neg
        · have hs_abs : |s| = s := abs_of_pos hs_pos
          exact mul_pos (by linarith [(abs_le.mp hx0_dist).1, hs_abs]) hs_pos
      have hx0_ne_neg : x 0 ≠ -x' := fun hneg ↦ by rw [hneg] at hx0_sign; linarith
      have hsq_ne : μ' 0 + x 0 ^ 2 ≠ 0 := fun h0 ↦ by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith : x 0 ^ 2 = x' ^ 2) with h | h
        · exact hx0_ne h
        · exact hx0_ne_neg h
      nlinarith [sq_pos_iff.mpr hsq_ne, sq_nonneg (x 1)]
  · rintro ⟨γ, hγ, hball⟩
    let g : ℝ → ℝ := fun t ↦ γ t 1
    have hg : ∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt g ((multiDimNormalForm 2 2 0 (γ t) μ') 1) (Set.Ici 0) t :=
      fun t ht ↦ (coord2 1).hasFDerivAt.comp_hasDerivWithinAt t (hγ t ht)
    let T : ℝ := max 0 ((r - g 0 + 1) / μ' 1)
    have hT0 : 0 ≤ T := le_max_left 0 _
    have hmvt : 0 ≤ T → μ' 1 * (T - 0) ≤ g T - g 0 :=
      (convex_Ici (0 : ℝ)).mul_sub_le_image_sub_of_le_deriv
        (fun t ht ↦ (hg t ht).continuousWithinAt)
        (by rw [interior_Ici]; exact fun t (ht : 0 < t) ↦
          ((hg t ht.le).hasDerivAt (Ici_mem_nhds ht)).differentiableAt.differentiableWithinAt)
        (by rw [interior_Ici]; intro t (ht : 0 < t)
            rw [((hg t ht.le).hasDerivAt (Ici_mem_nhds ht)).deriv, gSNField_eq]
            simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
            linarith [sq_nonneg (γ t 1)])
        0 (by simp) T hT0
    have habs : |g T| ≤ r := by
      simpa [g, x₀, Real.norm_eq_abs] using (PiLp.norm_apply_le (γ T - x₀) 1).trans
        (by simpa [Metric.mem_closedBall, dist_eq_norm] using hball T hT0)
    linarith [hmvt hT0, (div_le_iff₀' hμ'1).mp (le_max_right 0 _ : (r - g 0 + 1) / μ' 1 ≤ T),
      (abs_le.mp habs).2]

private lemma isSaddleNodeGhost_gSN_branch {μ₁ μ₂ r : ℝ} (hμ₁ : μ₁ < 0) (hμ₂ : 0 < μ₂)
    (hr0 : 0 < r) (hrs : r < Real.sqrt (-μ₁)) (c : ℝ) (hc : c = -1 ∨ c = 1) :
    Dynamics.IsSaddleNodeGhost (multiDimNormalForm 2 2 0) 1 (if c = 1 then 1 else 0)
      (WithLp.toLp 2 ![μ₁, μ₂])
      (Metric.closedBall (WithLp.toLp 2 ![c * Real.sqrt (-μ₁), 0]) r)
      (WithLp.toLp 2 ![c * Real.sqrt (-μ₁), 0]) := by
  let s : ℝ := c * Real.sqrt (-μ₁)
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![s, 0]
  let μ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![μ₁, μ₂]
  let μCrit : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![μ₁, 0]
  have hs_pos : 0 < Real.sqrt (-μ₁) := Real.sqrt_pos.mpr (neg_pos.mpr hμ₁)
  have hc_sq : c ^ 2 = 1 := by rcases hc with rfl | rfl <;> norm_num
  have hs_sq : s ^ 2 = -μ₁ := by
    dsimp [s]; rw [mul_pow, hc_sq, one_mul, Real.sq_sqrt (neg_pos.mpr hμ₁).le]
  have hs_abs : |s| = Real.sqrt (-μ₁) := by
    rcases hc with rfl | rfl <;> simp [s, abs_of_pos hs_pos]
  have hs_ne : s ≠ 0 := by intro hz; rw [hz, abs_zero] at hs_abs; linarith
  have hsn : Dynamics.IsSaddleNodeEquilibrium (multiDimNormalForm 2 2 0) 1
      (if c = 1 then 1 else 0) x₀ μCrit := by
    have h := isSaddleNode_gSN_axis (μ₁ := μ₁) (s := s) hs_sq hs_ne
    have hif_eq : (if 0 < s then 1 else 0) = (if c = 1 then 1 else 0) := by
      rcases hc with rfl | rfl
      · have hle : s ≤ 0 := by dsimp [s]; linarith
        have h1 : (if 0 < s then 1 else 0) = 0 := by simp [not_lt.mpr hle]
        have h2 : (if (-1 : ℝ) = 1 then 1 else 0) = 0 := by norm_num
        exact h1.trans h2.symm
      · have hgt : 0 < s := by dsimp [s]; linarith
        simp [hgt]
    rwa [← hif_eq]
  have hdist0 : |s - s| ≤ r := by rw [sub_self, abs_zero]; exact hr0.le
  rw [Dynamics.isSaddleNodeGhost_iff]
  refine ⟨contDiff_omega_multiDimNormalForm 2 2 0, Metric.isClosed_closedBall,
    Metric.isBounded_closedBall,
    isGhostCandidateAt_gSN_branch hr0 (hs_abs.symm ▸ hrs) hμ₂ hs_sq
      (mul_self_pos.mpr hs_ne) hdist0,
    x₀, μCrit, hsn, ?_, ?_, ?_⟩
  · rw [Metric.mem_closure_iff]; intro ε hε
    let μ' : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![μ₁, ε / 2]
    refine ⟨μ', Dynamics.mem_ghostParamSet_iff.mpr ⟨x₀,
      isGhostCandidateAt_gSN_branch hr0 (hs_abs.symm ▸ hrs) (by simp [μ']; linarith)
        hs_sq (mul_self_pos.mpr hs_ne) hdist0⟩, ?_⟩
    rw [dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) hε.le, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp only [μCrit, μ', PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
      Matrix.cons_val_one, sub_self]
    nlinarith
  · rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
    let η : ℝ := min ε (r / 2)
    have hη : 0 < η := lt_min hε (half_pos hr0)
    have hcont : ContinuousAt (fun μ' : EuclideanSpace ℝ (Fin 2) ↦ c * Real.sqrt (-μ' 0)) μCrit :=
      continuousAt_const.mul
        (Real.continuous_sqrt.continuousAt.comp (coord2 0).continuous.neg.continuousAt)
    obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.continuousAt_iff.mp hcont η hη
    refine ⟨min δ₁ (min (-μ₁ / 2) ((r / 2) ^ 2)),
      lt_min hδ₁ (lt_min (by linarith) (by positivity)), fun μ' hμ'_set hμ'_dist ↦ ?_⟩
    have hd1 : dist μ' μCrit < δ₁ := lt_of_lt_of_le hμ'_dist (min_le_left _ _)
    have hd2 : dist μ' μCrit < -μ₁ / 2 :=
      lt_of_lt_of_le hμ'_dist ((min_le_right _ _).trans (min_le_left _ _))
    have hd3 : dist μ' μCrit < (r / 2) ^ 2 :=
      lt_of_lt_of_le hμ'_dist ((min_le_right _ _).trans (min_le_right _ _))
    have hμ'0_diff : |μ' 0 - μ₁| ≤ dist μ' μCrit := by
      rw [dist_eq_norm]; simpa [μCrit, Real.norm_eq_abs] using PiLp.norm_apply_le (μ' - μCrit) 0
    have hμ'1_diff : |μ' 1| ≤ dist μ' μCrit := by
      rw [dist_eq_norm]; simpa [μCrit, Real.norm_eq_abs] using PiLp.norm_apply_le (μ' - μCrit) 1
    have hμ'0_neg : μ' 0 < 0 := by linarith [(abs_le.mp hμ'0_diff).2]
    let x' : ℝ := c * Real.sqrt (-μ' 0)
    have hx'_eta : |x' - s| < η := by simpa [x', s, μCrit, Real.dist_eq] using hball₁ hd1
    have hx'_r2 : |x' - s| < r / 2 := lt_of_lt_of_le hx'_eta (min_le_right _ _)
    have hx'_sq : x' ^ 2 = -μ' 0 := by
      dsimp [x']; rw [mul_pow, hc_sq, one_mul, Real.sq_sqrt (neg_pos.mpr hμ'0_neg).le]
    have hμ'1_pos : 0 < μ' 1 := by
      by_contra! hle
      obtain ⟨y, hy⟩ := Dynamics.mem_ghostParamSet_iff.mp hμ'_set
      rcases Dynamics.isGhostCandidateAt_iff.mp hy with ⟨-, hy_pos, hy_min, -⟩
      let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x', Real.sqrt (-μ' 1)]
      have hz_mem : z ∈ Metric.closedBall x₀ r := by
        rw [Metric.mem_closedBall, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) hr0.le,
          PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
        simp only [z, x₀, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
          Matrix.cons_val_one, sub_zero]
        have hsq1 : Real.sqrt (-μ' 1) ^ 2 = -μ' 1 := Real.sq_sqrt (by linarith)
        have hlt1 : -μ' 1 < (r / 2) ^ 2 := by linarith [(abs_le.mp hμ'1_diff).1]
        nlinarith [sq_abs (x' - s), abs_nonneg (x' - s)]
      have hz_zero : Dynamics.kineticSlowness (multiDimNormalForm 2 2 0) μ' z = 0 := by
        rw [Dynamics.kineticSlowness_eq_zero_iff, gSNField_eq]
        ext i; fin_cases i
        · simp [z]; linarith
        · simp [z, Real.sq_sqrt (by linarith : 0 ≤ -μ' 1)]
      rcases eq_or_ne z y with rfl | hne <;> [linarith; linarith [hy_min z hz_mem hne]]
    have hx'_sign : 0 < x' * s := by
      dsimp [x', s]
      have hpos' : 0 < Real.sqrt (-μ' 0) := Real.sqrt_pos.mpr (neg_pos.mpr hμ'0_neg)
      rw [show c * Real.sqrt (-μ' 0) * (c * Real.sqrt (-μ₁)) =
        c ^ 2 * (Real.sqrt (-μ' 0) * Real.sqrt (-μ₁)) by ring, hc_sq, one_mul]
      exact mul_pos hpos' hs_pos
    have hc_at : Dynamics.IsGhostCandidateAt (multiDimNormalForm 2 2 0) μ'
        (Metric.closedBall x₀ r) (WithLp.toLp 2 ![x', 0]) :=
      isGhostCandidateAt_gSN_branch hr0 (hs_abs.symm ▸ hrs) hμ'1_pos hx'_sq hx'_sign
        (by linarith)
    rw [Dynamics.ghostPoint_eq_of_isGhostCandidateAt hc_at, dist_eq_norm,
      ← sq_lt_sq₀ (norm_nonneg _) hε.le, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp only [x₀, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
      Matrix.cons_val_one, sub_self]
    have hx'_eps : |x' - s| < ε := lt_of_lt_of_le hx'_eta (min_le_left _ _)
    nlinarith [sq_abs (x' - s), abs_nonneg (x' - s)]
  · intro jHat kHat xHatSn ρHatCrit hsn_hat hne
    obtain ⟨⟨h0_le, h1_le⟩, h01⟩ := gSN_saddleNode_param_zero_coord hsn_hat
    refine (abs_lt_of_sq_lt_sq' ?_ (norm_nonneg _)).2
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [μCrit, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
      Matrix.cons_val_one, sub_self, sub_zero]
    rcases h01 with h0 | h1
    · rw [h0]; nlinarith [sq_pos_iff.mpr hμ₁.ne]
    · have hne0 : ρHatCrit 0 ≠ μ₁ := fun heq0 ↦
        hne (by ext i; fin_cases i <;> simp [μCrit, heq0, h1])
      rw [h1]; nlinarith [sq_pos_iff.mpr (sub_ne_zero.mpr hne0.symm)]

/-- **Pre-Bifurcation Regime of a Ghost Saddle-Node Bifurcation (`gSN`)**:
for `multiDimNormalForm 2 2 0` at $\mu = (\mu_1, \mu_2)$ with $\mu_1 < 0 < \mu_2$ and any radius
$0 < r < \sqrt{-\mu_1}$, `gSNMinusPoint μ₁` is a $1$-dimensional attracting ghost on
`Metric.closedBall (gSNMinusPoint μ₁) r` and `gSNPlusPoint μ₁` is a $(1, 1)$ non-attracting ghost
on `Metric.closedBall (gSNPlusPoint μ₁) r`, with global slowness minimum $\frac{1}{2}\mu_2^2 > 0$
and Jacobian spectra $\{-2\sqrt{-\mu_1}, 0\}$ and $\{2\sqrt{-\mu_1}, 0\}$. -/
theorem gSN_preBifurcation_two_ghosts {μ₁ μ₂ r : ℝ} (hμ₁ : μ₁ < 0) (hμ₂ : 0 < μ₂)
    (hr0 : 0 < r) (hrs : r < Real.sqrt (-μ₁)) :
    let μ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![μ₁, μ₂]
    gSNMinusPoint μ₁ ≠ gSNPlusPoint μ₁ ∧
      Dynamics.IsAttractingGhost (multiDimNormalForm 2 2 0) 1 μ
        (Metric.closedBall (gSNMinusPoint μ₁) r) (gSNMinusPoint μ₁) ∧
      Dynamics.IsNonAttractingGhost (multiDimNormalForm 2 2 0) 1 1 μ
        (Metric.closedBall (gSNPlusPoint μ₁) r) (gSNPlusPoint μ₁) ∧
      Dynamics.kineticSlowness (multiDimNormalForm 2 2 0) μ (gSNMinusPoint μ₁) =
        (1 / 2 : ℝ) * μ₂ ^ 2 ∧
      Dynamics.kineticSlowness (multiDimNormalForm 2 2 0) μ (gSNPlusPoint μ₁) =
        (1 / 2 : ℝ) * μ₂ ^ 2 ∧
      (∀ x : EuclideanSpace ℝ (Fin 2),
        (1 / 2 : ℝ) * μ₂ ^ 2 ≤ Dynamics.kineticSlowness (multiDimNormalForm 2 2 0) μ x) ∧
      (∀ x : EuclideanSpace ℝ (Fin 2),
        Dynamics.kineticSlowness (multiDimNormalForm 2 2 0) μ x = (1 / 2 : ℝ) * μ₂ ^ 2 ↔
          x = gSNMinusPoint μ₁ ∨ x = gSNPlusPoint μ₁) ∧
      Dynamics.complexifiedSpectrum
          (fderiv ℝ (fun y ↦ multiDimNormalForm 2 2 0 y μ) (gSNMinusPoint μ₁)).toLinearMap =
        {((-2 * Real.sqrt (-μ₁) : ℝ) : ℂ), (0 : ℂ)} ∧
      Dynamics.complexifiedSpectrum
          (fderiv ℝ (fun y ↦ multiDimNormalForm 2 2 0 y μ) (gSNPlusPoint μ₁)).toLinearMap =
        {((2 * Real.sqrt (-μ₁) : ℝ) : ℂ), (0 : ℂ)} := by
  dsimp only
  let μ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![μ₁, μ₂]
  have hs_sq : Real.sqrt (-μ₁) ^ 2 = -μ₁ := Real.sq_sqrt (neg_pos.mpr hμ₁).le
  have hks_eval : ∀ x : EuclideanSpace ℝ (Fin 2),
      Dynamics.kineticSlowness (multiDimNormalForm 2 2 0) μ x =
        (1 / 2 : ℝ) * ((μ₁ + x 0 ^ 2) ^ 2 + (μ₂ + x 1 ^ 2) ^ 2) := fun x ↦ by
    rw [Dynamics.kineticSlowness_apply, gSNField_eq, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp [μ, Real.norm_eq_abs, sq_abs]
  have hne : gSNMinusPoint μ₁ ≠ gSNPlusPoint μ₁ := fun heq ↦ by
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    have hs_pos : 0 < Real.sqrt (-μ₁) := Real.sqrt_pos.mpr (neg_pos.mpr hμ₁)
    simp only [gSNMinusPoint_apply, gSNPlusPoint_apply, Matrix.cons_val_zero] at h0; linarith
  have hattr : Dynamics.IsAttractingGhost (multiDimNormalForm 2 2 0) 1 μ
      (Metric.closedBall (gSNMinusPoint μ₁) r) (gSNMinusPoint μ₁) := by
    rw [Dynamics.isAttractingGhost_iff]
    have h := isSaddleNodeGhost_gSN_branch hμ₁ hμ₂ hr0 hrs (-1) (Or.inl rfl)
    have hif : (if (-1 : ℝ) = 1 then 1 else 0) = 0 := by norm_num
    rw [hif] at h; simpa [gSNMinusPoint_apply] using h
  have hnon : Dynamics.IsNonAttractingGhost (multiDimNormalForm 2 2 0) 1 1 μ
      (Metric.closedBall (gSNPlusPoint μ₁) r) (gSNPlusPoint μ₁) := by
    rw [Dynamics.isNonAttractingGhost_iff]
    refine ⟨one_pos, ?_⟩
    have h := isSaddleNodeGhost_gSN_branch hμ₁ hμ₂ hr0 hrs 1 (Or.inr rfl)
    simpa [gSNPlusPoint_apply] using h
  have hkm : Dynamics.kineticSlowness (multiDimNormalForm 2 2 0) μ (gSNMinusPoint μ₁) =
      (1 / 2 : ℝ) * μ₂ ^ 2 := by rw [hks_eval]; simp [hs_sq]
  have hkp : Dynamics.kineticSlowness (multiDimNormalForm 2 2 0) μ (gSNPlusPoint μ₁) =
      (1 / 2 : ℝ) * μ₂ ^ 2 := by rw [hks_eval]; simp [hs_sq]
  refine ⟨hne, hattr, hnon, hkm, hkp,
    fun x ↦ by rw [hks_eval]; nlinarith [sq_nonneg (μ₁ + x 0 ^ 2), sq_nonneg (x 1)], ?_, ?_, ?_⟩
  · intro x
    refine ⟨fun hks ↦ ?_, fun h ↦ h.elim (fun e ↦ e ▸ hkm) (fun e ↦ e ▸ hkp)⟩
    rw [hks_eval] at hks
    have hsq0 : (μ₁ + x 0 ^ 2) ^ 2 = 0 := by
      nlinarith [sq_nonneg (μ₁ + x 0 ^ 2), sq_nonneg (x 1)]
    have hx0_sq : x 0 ^ 2 = Real.sqrt (-μ₁) ^ 2 := by linarith [sq_eq_zero_iff.mp hsq0, hs_sq]
    have hx1_zero : x 1 = 0 :=
      sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (μ₁ + x 0 ^ 2), sq_nonneg (x 1)])
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx0_sq with hx0 | hx0 <;> [right; left] <;>
      (ext i; fin_cases i <;> simp [gSNMinusPoint_apply, gSNPlusPoint_apply, hx0, hx1_zero])
  · ext z; rw [← Dynamics.mem_roots_complexCharpoly_iff, gSNMinusPoint_apply,
      roots_fderiv_gSN_axis]; simp [mul_neg]
  · ext z; rw [← Dynamics.mem_roots_complexCharpoly_iff, gSNPlusPoint_apply,
      roots_fderiv_gSN_axis]; simp

/-- **Coalescence and Post-Bifurcation 2D Attracting Ghost (`gSN`)**:
as $\mu_1 \to 0^-$, both 1D ghost branches `gSNMinusPoint μ₁` and `gSNPlusPoint μ₁` coalesce at
$(0, 0)$, and for $\mu_1, \mu_2 > 0$, $(0, 0)$ persists as a $2$-dimensional attracting ghost on
`Metric.closedBall 0 r` ($r > 0$). -/
theorem gSN_coalescence_tendsto :
    Filter.Tendsto gSNMinusPoint (nhdsWithin 0 (Set.Iio 0)) (nhds 0) ∧
    Filter.Tendsto gSNPlusPoint (nhdsWithin 0 (Set.Iio 0)) (nhds 0) ∧
    (∀ {μ₁ μ₂ r : ℝ}, 0 < μ₁ → 0 < μ₂ → 0 < r →
      Dynamics.IsAttractingGhost (multiDimNormalForm 2 2 0) 2
        (WithLp.toLp 2 ![μ₁, μ₂]) (Metric.closedBall 0 r) 0) := by
  let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hsqrt : Filter.Tendsto (fun μ₁ : ℝ ↦ Real.sqrt (-μ₁)) (nhds 0) (nhds 0) := by
    simpa [Function.comp_def] using (Real.continuous_sqrt.comp continuous_neg).tendsto 0
  have htend : ∀ c : ℝ, Filter.Tendsto
      (fun μ₁ : ℝ ↦ (WithLp.toLp 2 ![c * Real.sqrt (-μ₁), 0] : EuclideanSpace ℝ (Fin 2)))
      (nhdsWithin 0 (Set.Iio 0)) (nhds 0) := fun c ↦ by
    rw [show (fun μ₁ : ℝ ↦ (WithLp.toLp 2 ![c * Real.sqrt (-μ₁), 0] : EuclideanSpace ℝ (Fin 2))) =
        fun μ₁ : ℝ ↦ (c * Real.sqrt (-μ₁)) • e0 from
      funext fun μ₁ ↦ by ext i; fin_cases i <;> simp [e0]]
    exact ((by simpa using (hsqrt.const_mul c).smul (continuousAt_const (y := e0)).tendsto :
        Filter.Tendsto (fun μ₁ : ℝ ↦ (c * Real.sqrt (-μ₁)) • e0) (nhds 0) (nhds 0)).mono_left
      nhdsWithin_le_nhds)
  refine ⟨?_, ?_, fun hμ₁ hμ₂ hr ↦
    multiDimNormalForm_attractingGhost (by omega) le_rfl hr
      (fun i ↦ by fin_cases i <;> simp [hμ₁, hμ₂])⟩
  · simpa [funext gSNMinusPoint_apply] using htend (-1)
  · simpa [funext gSNPlusPoint_apply] using htend 1

end GhostSaddleNodeBifurcation

end Papers.arxiv_2604_05194
