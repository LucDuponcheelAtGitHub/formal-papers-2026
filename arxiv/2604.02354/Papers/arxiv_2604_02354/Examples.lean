module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillaume Boutoille, Gilles Pagès, "Zador
   Theorem for optimal quantization with respect to Bregman divergences", arXiv:2604.02354,
   https://arxiv.org/abs/2604.02354. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.VectorQuantization.CubeApproximation
public import PaperLib.InformationTheory.VectorQuantization.Defs
public import PaperLib.InformationTheory.VectorQuantization.HypercubeConstant
public import PaperLib.InformationTheory.VectorQuantization.Mahalanobis
public import Papers.arxiv_2604_02354.BregmanDefs
public import Papers.arxiv_2604_02354.Firewall
public import Papers.arxiv_2604_02354.OptimalQuantizersR2
public import Papers.arxiv_2604_02354.OptimalQuantizersRgt2
public import Papers.arxiv_2604_02354.OptimalQuantizersRgt2Existence
public import Papers.arxiv_2604_02354.VoronoiHessian
public import Papers.arxiv_2604_02354.ZadorBregman
public import Papers.arxiv_2604_02354.ZadorBregmanConvex
public import Papers.arxiv_2604_02354.ZadorMatrixField

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# One-Dimensional and Higher-Dimensional Examples & Non-Vacuity Witnesses (`Sections 3.1 & 4.1`)

Formalizes the complete catalog of examples, remarks, and Practitioner's Corner checks in Sections
3.1 and 4.1 (`Zador_Article.tex:794-842, 1041-1114`) of Boutoille and Pagès (*Zador Theorem for
optimal quantization with respect to Bregman divergences*, `arXiv:2604.02354`), together with
non-degenerate `d = 2` joint hypothesis non-vacuity witnesses for `thm:Existence-r-bis`,
`thm:ZadorBregman`, `Corollary 5.1`, and `thm:ZadorFields`.
-/

public section

open Filter Function InformationTheory MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace MatrixOrder NNReal Topology

noncomputable section

namespace Papers.arxiv_2604_02354

/-! ### 1. General 1D-to-`EuclideanSpace ℝ (Fin 1)` Calculus Bridge -/

section Bridge1D

/-- Embedding `t ↦ (t)` from `ℝ` into `EuclideanSpace ℝ (Fin 1)`. -/
def pt1D (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ ↦ t)

@[simp]
theorem pt1D_apply (t : ℝ) (i : Fin 1) : pt1D t i = t := by
  simp [pt1D]

@[simp]
theorem norm_pt1D (t : ℝ) : ‖pt1D t‖ = |t| := by
  rw [EuclideanSpace.norm_eq]
  simp [pt1D, Real.sqrt_sq_eq_abs]

/-- Lifting a scalar function `f : ℝ → ℝ` to `EuclideanSpace ℝ (Fin 1) → ℝ`. -/
def lift1D (f : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  f (x 0)

theorem lift1D_apply (f : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    lift1D f x = f (x 0) := by
  simp [lift1D]

/-- Lifting a scalar domain `I : Set ℝ` to `EuclideanSpace ℝ (Fin 1)`. -/
def dom1D (I : Set ℝ) : Set (EuclideanSpace ℝ (Fin 1)) :=
  {x | x 0 ∈ I}

@[simp]
theorem mem_dom1D_iff {I : Set ℝ} {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ dom1D I ↔ x 0 ∈ I := by
  simp [dom1D]

theorem isOpen_dom1D {I : Set ℝ} (hI : IsOpen I) : IsOpen (dom1D I) :=
  hI.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous

theorem convex_dom1D {I : Set ℝ} (hI : Convex ℝ I) : Convex ℝ (dom1D I) :=
  fun _ hx _ hy _ _ ha hb hab ↦ hI hx hy ha hb hab

theorem contDiff_lift1D {n : WithTop ℕ∞} {f : ℝ → ℝ} (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (lift1D f) :=
  hf.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff

theorem contDiffOn_lift1D {n : WithTop ℕ∞} {I : Set ℝ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ n f I) :
    ContDiffOn ℝ n (lift1D f) (dom1D I) :=
  hf.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.contDiffOn fun _ hy ↦ hy

theorem gradient_lift1D {I : Set ℝ} {f f' : ℝ → ℝ} (_hI : IsOpen I)
    (hf' : ∀ t ∈ I, HasDerivAt f (f' t) t) {x : EuclideanSpace ℝ (Fin 1)} (hx : x ∈ dom1D I) :
    gradient (lift1D f) x = pt1D (f' (x 0)) := by
  have hcomp : HasFDerivAt (lift1D f)
      ((ContinuousLinearMap.toSpanSingleton ℝ (f' (x 0))).comp
        (EuclideanSpace.proj (𝕜 := ℝ) 0)) x :=
    (hf' (x 0) hx).hasFDerivAt.comp x (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt
  have hgrad : HasGradientAt (lift1D f) (pt1D (f' (x 0))) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine hcomp.congr_fderiv ?_
    ext v
    rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply]
    simp [pt1D, mul_comm]
  exact hgrad.gradient

theorem bregmanDiv_lift1D {I : Set ℝ} {f f' : ℝ → ℝ} (hI : IsOpen I)
    (hf' : ∀ t ∈ I, HasDerivAt f (f' t) t) (ξ : ℝ) {x : ℝ} (hx : x ∈ I) :
    bregmanDiv (lift1D f) (pt1D ξ) (pt1D x) = f ξ - f x - f' x * (ξ - x) := by
  have hx' : pt1D x ∈ dom1D I := by simpa using hx
  rw [bregmanDiv_def, gradient_lift1D hI hf' hx', PiLp.inner_apply]
  simp [lift1D, pt1D, mul_comm]

theorem hessianOp_lift1D {I : Set ℝ} {f f' f'' : ℝ → ℝ} (hI : IsOpen I)
    (hf' : ∀ t ∈ I, HasDerivAt f (f' t) t) (hf'' : ∀ t ∈ I, HasDerivAt f' (f'' t) t)
    {x : EuclideanSpace ℝ (Fin 1)} (hx : x ∈ dom1D I) :
    hessianOp (lift1D f) x =
      (f'' (x 0)) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
  have hev : gradient (lift1D f) =ᶠ[𝓝 x] fun y ↦ (f' (y 0)) • pt1D 1 :=
    ((isOpen_dom1D hI).eventually_mem hx).mono fun y hy ↦ by
      rw [gradient_lift1D hI hf' hy]
      ext i; fin_cases i; simp [pt1D]
  rw [hessianOp_def, hev.fderiv_eq]
  have hcomp := ((hf'' (x 0) hx).hasFDerivAt.comp x
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt).smul_const (pt1D 1)
  refine hcomp.fderiv.trans ?_
  ext v i; fin_cases i
  simp [pt1D, mul_comm]

theorem norm_hessianOp_lift1D {I : Set ℝ} {f f' f'' : ℝ → ℝ} (hI : IsOpen I)
    (hf' : ∀ t ∈ I, HasDerivAt f (f' t) t) (hf'' : ∀ t ∈ I, HasDerivAt f' (f'' t) t)
    {x : EuclideanSpace ℝ (Fin 1)} (hx : x ∈ dom1D I) :
    ‖hessianOp (lift1D f) x‖ = |f'' (x 0)| := by
  rw [hessianOp_lift1D hI hf' hf'' hx, norm_smul, Real.norm_eq_abs]
  have hid : ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))‖ = 1 :=
    le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp)
      (by
        have h := ContinuousLinearMap.le_opNorm
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) (pt1D 1)
        rwa [ContinuousLinearMap.id_apply, norm_pt1D, abs_one, mul_one] at h)
  rw [hid, mul_one]

theorem hessianMatrix_lift1D {I : Set ℝ} {f f' f'' : ℝ → ℝ} (hI : IsOpen I)
    (hf' : ∀ t ∈ I, HasDerivAt f (f' t) t) (hf'' : ∀ t ∈ I, HasDerivAt f' (f'' t) t)
    {x : EuclideanSpace ℝ (Fin 1)} (hx : x ∈ dom1D I) :
    hessianMatrix (lift1D f) x = (f'' (x 0)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [hessianMatrix_def, hessianOp_lift1D hI hf' hf'' hx, map_smul]
  congr 1
  exact map_one (Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℝ)).symm

theorem det_hessianMatrix_lift1D {I : Set ℝ} {f f' f'' : ℝ → ℝ} (hI : IsOpen I)
    (hf' : ∀ t ∈ I, HasDerivAt f (f' t) t) (hf'' : ∀ t ∈ I, HasDerivAt f' (f'' t) t)
    {x : EuclideanSpace ℝ (Fin 1)} (hx : x ∈ dom1D I) :
    (hessianMatrix (lift1D f) x).det = f'' (x 0) := by
  rw [hessianMatrix_lift1D hI hf' hf'' hx, Matrix.det_smul, Fintype.card_fin, pow_one,
    Matrix.det_one, mul_one]

theorem posDef_hessianMatrix_lift1D_iff {I : Set ℝ} {f f' f'' : ℝ → ℝ} (hI : IsOpen I)
    (hf' : ∀ t ∈ I, HasDerivAt f (f' t) t) (hf'' : ∀ t ∈ I, HasDerivAt f' (f'' t) t)
    {x : EuclideanSpace ℝ (Fin 1)} (hx : x ∈ dom1D I) :
    (hessianMatrix (lift1D f) x).PosDef ↔ 0 < f'' (x 0) := by
  rw [hessianMatrix_lift1D hI hf' hf'' hx, Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, hpos⟩ ↦ ?_, fun hc ↦ ⟨Matrix.isHermitian_one.smul rfl, fun {w} hw ↦ ?_⟩⟩
  · have h1 : (fun _ : Fin 1 ↦ (1 : ℝ)) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
    have hp := hpos h1
    simpa [dotProduct, Matrix.mulVec] using hp
  · have hw0 : w 0 ≠ 0 := fun h0 ↦ hw (funext fun i ↦ by fin_cases i; exact h0)
    have hsq : 0 < w 0 * w 0 := mul_self_pos.mpr hw0
    simpa [dotProduct, Matrix.mulVec, mul_assoc, mul_left_comm] using mul_pos hc hsq

end Bridge1D

/-! ### 2. Seven 1D Bregman Divergence Examples (`Zador_Article.tex:798-817, 1046-1082`) -/

section Examples1D

/-- **1D Example 1 (Quadratic Loss `x^2` on `ℝ`, `Zador_Article.tex:798, 1047`)**. -/
theorem example1D_quadratic (ξ x : ℝ) :
    ContDiffOn ℝ 2 (lift1D fun t ↦ t ^ 2) Set.univ ∧
      bregmanDiv (lift1D fun t ↦ t ^ 2) (pt1D ξ) (pt1D x) = (ξ - x) ^ 2 ∧
      (hessianMatrix (lift1D fun t ↦ t ^ 2) (pt1D x)).PosDef ∧
      ‖hessianOp (lift1D fun t ↦ t ^ 2) (pt1D x)‖ = 2 := by
  have hf' : ∀ t ∈ (Set.univ : Set ℝ), HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := fun t _ ↦ by
    simpa using hasDerivAt_pow 2 t
  have hf'' : ∀ t ∈ (Set.univ : Set ℝ), HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := fun t _ ↦ by
    simpa using (hasDerivAt_id t).const_mul 2
  refine ⟨(contDiff_lift1D (contDiff_id.pow 2)).contDiffOn, ?_,
    (posDef_hessianMatrix_lift1D_iff isOpen_univ hf' hf'' (Set.mem_univ _)).mpr zero_lt_two, ?_⟩
  · rw [bregmanDiv_lift1D isOpen_univ hf' ξ (Set.mem_univ x)]; ring
  · rw [norm_hessianOp_lift1D isOpen_univ hf' hf'' (Set.mem_univ _)]; norm_num

/-- **1D Example 2 (Norm-Like Power Loss `x^a`, `a > 1`, on `(0, ∞)`, `Zador_Article.tex:800,
1048-1056`)**, including bounded Hessian on `(η, ∞)` when `1 < a ≤ 2`. -/
theorem example1D_power {a : ℝ} (ha : 1 < a) {ξ x : ℝ} (hx : 0 < x) :
    ContDiffOn ℝ 2 (lift1D fun t : ℝ ↦ t ^ a) (dom1D (Set.Ioi 0)) ∧
      bregmanDiv (lift1D fun t : ℝ ↦ t ^ a) (pt1D ξ) (pt1D x) =
        ξ ^ a + (a - 1) * x ^ a - a * ξ * x ^ (a - 1) ∧
      (hessianMatrix (lift1D fun t : ℝ ↦ t ^ a) (pt1D x)).PosDef ∧
      (a ≤ 2 → ∀ {η : ℝ}, 0 < η → η ≤ x →
        ‖hessianOp (lift1D fun t : ℝ ↦ t ^ a) (pt1D x)‖ ≤ a * (a - 1) * η ^ (a - 2)) := by
  have hf' : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun s : ℝ ↦ s ^ a) (a * t ^ (a - 1)) t := fun t ht ↦ by
    simpa using Real.hasDerivAt_rpow_const (p := a) (Or.inl (ne_of_gt ht))
  have hf'' : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun s : ℝ ↦ a * s ^ (a - 1)) (a * (a - 1) * t ^ (a - 2)) t := fun t ht ↦
    ((Real.hasDerivAt_rpow_const (x := t) (p := a - 1) (Or.inl (ne_of_gt ht))).const_mul
      a).congr_deriv (by rw [show a - 1 - 1 = a - 2 by ring]; ring)
  have hc2 : ContDiffOn ℝ 2 (lift1D fun t : ℝ ↦ t ^ a) (dom1D (Set.Ioi 0)) :=
    contDiffOn_lift1D (contDiffOn_id.rpow_const_of_ne fun _ hy ↦ ne_of_gt hy)
  have hpos_val : 0 < a * (a - 1) * x ^ (a - 2) :=
    mul_pos (mul_pos (by linarith) (by linarith)) (Real.rpow_pos_of_pos hx _)
  have hx_dom : pt1D x ∈ dom1D (Set.Ioi 0) := by simpa using hx
  refine ⟨hc2, ?_, (posDef_hessianMatrix_lift1D_iff isOpen_Ioi hf' hf'' hx_dom).mpr
    (by simpa using hpos_val), fun ha2 {η} hη hηx ↦ ?_⟩
  · rw [bregmanDiv_lift1D isOpen_Ioi hf' ξ hx]
    have hmul : x ^ (a - 1) * x = x ^ a := by
      rw [← Real.rpow_add_one hx.ne', sub_add_cancel]
    calc ξ ^ a - x ^ a - a * x ^ (a - 1) * (ξ - x)
      _ = ξ ^ a - x ^ a - a * ξ * x ^ (a - 1) + a * (x ^ (a - 1) * x) := by ring
      _ = ξ ^ a + (a - 1) * x ^ a - a * ξ * x ^ (a - 1) := by rw [hmul]; ring
  · rw [norm_hessianOp_lift1D isOpen_Ioi hf' hf'' hx_dom, pt1D_apply, abs_of_pos hpos_val]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hη hηx (by linarith))
      (mul_nonneg (by linarith) (by linarith))

/-- **1D Example 3 (Itakura–Saito Divergence `-log x` on `(0, ∞)`, `Zador_Article.tex:801,
1058-1062`)**, including bounded Hessian `≤ η⁻²` on `(η, ∞)`. -/
theorem example1D_itakuraSaito {ξ x : ℝ} (hξ : 0 < ξ) (hx : 0 < x) :
    ContDiffOn ℝ 2 (lift1D fun t : ℝ ↦ -Real.log t) (dom1D (Set.Ioi 0)) ∧
      bregmanDiv (lift1D fun t : ℝ ↦ -Real.log t) (pt1D ξ) (pt1D x) =
        Real.log (x / ξ) + ξ / x - 1 ∧
      (hessianMatrix (lift1D fun t : ℝ ↦ -Real.log t) (pt1D x)).PosDef ∧
      (∀ {η : ℝ}, 0 < η → η ≤ x →
        ‖hessianOp (lift1D fun t : ℝ ↦ -Real.log t) (pt1D x)‖ ≤ (η ^ 2)⁻¹) := by
  have hf' : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun s : ℝ ↦ -Real.log s) (-t⁻¹) t :=
    fun t ht ↦ (Real.hasDerivAt_log (ne_of_gt ht)).fun_neg
  have hf'' : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun s : ℝ ↦ -s⁻¹) ((t ^ 2)⁻¹) t := fun t ht ↦
    ((hasDerivAt_inv (ne_of_gt ht)).fun_neg).congr_deriv (neg_neg _)
  have hc2 : ContDiffOn ℝ 2 (lift1D fun t : ℝ ↦ -Real.log t) (dom1D (Set.Ioi 0)) :=
    contDiffOn_lift1D ((Real.contDiffOn_log.mono fun _ hy ↦ ne_of_gt hy).neg)
  have hx_dom : pt1D x ∈ dom1D (Set.Ioi 0) := by simpa using hx
  refine ⟨hc2, ?_,
    (posDef_hessianMatrix_lift1D_iff isOpen_Ioi hf' hf'' hx_dom).mpr
      (by rw [pt1D_apply]; positivity),
    fun {η} hη hηx ↦ ?_⟩
  · rw [bregmanDiv_lift1D isOpen_Ioi hf' ξ hx, Real.log_div hx.ne' hξ.ne']
    field_simp [hx.ne']
    ring
  · rw [norm_hessianOp_lift1D isOpen_Ioi hf' hf'' hx_dom, pt1D_apply, abs_of_pos (by positivity)]
    exact inv_anti₀ (pow_pos hη 2) (pow_le_pow_left₀ hη.le hηx 2)

/-- **1D Example 4 (Kullback–Leibler / I-Divergence `x log x` on `(0, ∞)`, `Zador_Article.tex:803,
1063-1067`)**, including bounded Hessian `≤ η⁻¹` on `(η, ∞)`. -/
theorem example1D_kullbackLeibler {ξ x : ℝ} (hξ : 0 < ξ) (hx : 0 < x) :
    ContDiffOn ℝ 2 (lift1D fun t : ℝ ↦ t * Real.log t) (dom1D (Set.Ioi 0)) ∧
      bregmanDiv (lift1D fun t : ℝ ↦ t * Real.log t) (pt1D ξ) (pt1D x) =
        ξ * (Real.log (ξ / x) - 1 + x / ξ) ∧
      (hessianMatrix (lift1D fun t : ℝ ↦ t * Real.log t) (pt1D x)).PosDef ∧
      (∀ {η : ℝ}, 0 < η → η ≤ x →
        ‖hessianOp (lift1D fun t : ℝ ↦ t * Real.log t) (pt1D x)‖ ≤ η⁻¹) := by
  have hf' : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun s : ℝ ↦ s * Real.log s) (Real.log t + 1) t := fun t ht ↦
    ((hasDerivAt_id t).mul (Real.hasDerivAt_log (ne_of_gt ht))).congr_deriv
      (by dsimp only [id_eq]; field_simp [ne_of_gt ht])
  have hf'' : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun s : ℝ ↦ Real.log s + 1) (t⁻¹) t :=
    fun t ht ↦ by simpa using (Real.hasDerivAt_log (ne_of_gt ht)).add_const 1
  have hc2 : ContDiffOn ℝ 2 (lift1D fun t : ℝ ↦ t * Real.log t) (dom1D (Set.Ioi 0)) :=
    contDiffOn_lift1D (contDiffOn_id.mul (Real.contDiffOn_log.mono fun _ hy ↦ ne_of_gt hy))
  have hx_dom : pt1D x ∈ dom1D (Set.Ioi 0) := by simpa using hx
  refine ⟨hc2, ?_,
    (posDef_hessianMatrix_lift1D_iff isOpen_Ioi hf' hf'' hx_dom).mpr
      (by rw [pt1D_apply]; exact inv_pos.mpr hx),
    fun {η} hη hηx ↦ ?_⟩
  · rw [bregmanDiv_lift1D isOpen_Ioi hf' ξ hx, Real.log_div hξ.ne' hx.ne']
    field_simp [hξ.ne']
    ring
  · rw [norm_hessianOp_lift1D isOpen_Ioi hf' hf'' hx_dom, pt1D_apply, abs_of_pos (inv_pos.mpr hx)]
    exact inv_anti₀ hη hηx

/-- **1D Example 5 (Logistic / Binary Entropy Loss `x log x + (1 - x) log(1 - x)` on `(0, 1)`,
`Zador_Article.tex:805, 1068-1072`)**. -/
theorem example1D_logistic {ξ x : ℝ} (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    let f := fun t : ℝ ↦ t * Real.log t + (1 - t) * Real.log (1 - t)
    ContDiffOn ℝ 2 (lift1D f) (dom1D (Set.Ioo 0 1)) ∧
      bregmanDiv (lift1D f) (pt1D ξ) (pt1D x) =
        ξ * Real.log (ξ / x) + (1 - ξ) * Real.log ((1 - ξ) / (1 - x)) ∧
      (hessianMatrix (lift1D f) (pt1D x)).PosDef := by
  intro f
  have hf' : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt f (Real.log t - Real.log (1 - t)) t := fun t ht ↦ by
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have hd1 : HasDerivAt (fun s : ℝ ↦ s * Real.log s) (Real.log t + 1) t :=
      ((hasDerivAt_id t).mul (Real.hasDerivAt_log ht.1.ne')).congr_deriv
        (by dsimp only [id_eq]; field_simp [ht.1.ne'])
    have hsub_d : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t :=
      ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).congr_deriv (by ring)
    have hlog_sub : HasDerivAt (fun s : ℝ ↦ Real.log (1 - s)) (-(1 - t)⁻¹) t :=
      ((Real.hasDerivAt_log h1t.ne').comp t hsub_d).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun s : ℝ ↦ (1 - s) * Real.log (1 - s)) (-Real.log (1 - t) - 1) t :=
      (hsub_d.mul hlog_sub).congr_deriv (by field_simp [h1t.ne']; ring)
    exact (hd1.add hd2).congr_deriv (by ring)
  have hf'' : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ Real.log s - Real.log (1 - s)) (t⁻¹ + (1 - t)⁻¹) t := fun t ht ↦ by
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have hsub_d : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t :=
      ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun s : ℝ ↦ Real.log (1 - s)) (-(1 - t)⁻¹) t :=
      ((Real.hasDerivAt_log h1t.ne').comp t hsub_d).congr_deriv (by ring)
    exact ((Real.hasDerivAt_log ht.1.ne').fun_sub hd2).congr_deriv (by ring)
  have hc2 : ContDiffOn ℝ 2 (lift1D f) (dom1D (Set.Ioo 0 1)) := by
    have hsub_c2 : ContDiffOn ℝ 2 (fun t : ℝ ↦ 1 - t) (Set.Ioo 0 1) :=
      contDiffOn_const.sub contDiffOn_id
    have hc_base : ContDiffOn ℝ 2 f (Set.Ioo 0 1) :=
      (contDiffOn_id.mul
        (Real.contDiffOn_log.mono fun y (hy : y ∈ Set.Ioo (0 : ℝ) 1) ↦ hy.1.ne')).add
        (hsub_c2.mul (Real.contDiffOn_log.comp hsub_c2 fun _ hy ↦ (sub_pos.mpr hy.2).ne'))
    exact contDiffOn_lift1D hc_base
  have hx_dom : pt1D x ∈ dom1D (Set.Ioo 0 1) := by simpa using hx
  refine ⟨hc2, ?_, (posDef_hessianMatrix_lift1D_iff isOpen_Ioo hf' hf'' hx_dom).mpr ?_⟩
  · have h1ξ : 0 < 1 - ξ := sub_pos.mpr hξ.2
    have h1x : 0 < 1 - x := sub_pos.mpr hx.2
    rw [bregmanDiv_lift1D isOpen_Ioo hf' ξ hx, Real.log_div hξ.1.ne' hx.1.ne',
      Real.log_div h1ξ.ne' h1x.ne']
    dsimp only [f]; ring
  · rw [pt1D_apply]
    exact add_pos (inv_pos.mpr hx.1) (inv_pos.mpr (sub_pos.mpr hx.2))

/-- **1D Example 6 (Softplus Loss `log(1 + e^{ax}) / a`, `a > 0`, on `ℝ`, `Zador_Article.tex:807,
814-817, 1073-1077`)**: explicit divergence, `PosDef` Hessian, global Hessian norm bound `≤ a / 4`,
and failure of Fischer's boundary condition `eq:Cond2b-chap2` as `x → -∞`. -/
theorem example1D_softplus {a : ℝ} (ha : 0 < a) (ξ x : ℝ) :
    let f := fun t : ℝ ↦ Real.log (1 + Real.exp (a * t)) / a
    ContDiffOn ℝ 2 (lift1D f) Set.univ ∧
      bregmanDiv (lift1D f) (pt1D ξ) (pt1D x) =
        Real.log ((1 + Real.exp (a * ξ)) / (1 + Real.exp (a * x))) / a -
          (Real.exp (a * x) / (1 + Real.exp (a * x))) * (ξ - x) ∧
      (hessianMatrix (lift1D f) (pt1D x)).PosDef ∧
      ‖hessianOp (lift1D f) (pt1D x)‖ ≤ a / 4 ∧
      (Tendsto (fun t : ℝ ↦ bregmanDiv (lift1D f) (pt1D (-2 / a)) (pt1D (-t)))
          atTop (𝓝 (Real.log (1 + Real.exp (-2)) / a)) ∧
        Real.log (1 + Real.exp (-2)) / a <
          bregmanDiv (lift1D f) (pt1D (-2 / a)) (pt1D (2 / a))) := by
  intro f
  have h1exp_pos : ∀ t : ℝ, 0 < 1 + Real.exp (a * t) := fun _ ↦ by positivity
  have hf' : ∀ t ∈ (Set.univ : Set ℝ),
      HasDerivAt f (Real.exp (a * t) / (1 + Real.exp (a * t))) t := fun t _ ↦ by
    have hexp : HasDerivAt (fun s : ℝ ↦ 1 + Real.exp (a * s)) (a * Real.exp (a * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul a).exp.const_add 1
    have hlog0 := Real.hasDerivAt_log (h1exp_pos t).ne'
    have hlog := hlog0.comp t hexp
    exact (hlog.div_const a).congr_deriv
      (by rw [inv_mul_eq_div, div_right_comm, mul_div_cancel_left₀ _ ha.ne'])
  have hf'' : ∀ t ∈ (Set.univ : Set ℝ),
      HasDerivAt (fun s : ℝ ↦ Real.exp (a * s) / (1 + Real.exp (a * s)))
        (a * Real.exp (a * t) / (1 + Real.exp (a * t)) ^ 2) t := fun t _ ↦ by
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (a * s)) (a * Real.exp (a * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul a).exp
    have hden : HasDerivAt (fun s : ℝ ↦ 1 + Real.exp (a * s)) (a * Real.exp (a * t)) t := by
      simpa using hexp.const_add 1
    exact (hexp.div hden (h1exp_pos t).ne').congr_deriv
      (by field_simp [(h1exp_pos t).ne']; ring)
  have hc2 : ContDiffOn ℝ 2 (lift1D f) Set.univ := by
    have hc_f : ContDiff ℝ 2 f :=
      (contDiff_iff_contDiffAt.mpr fun t ↦
        (Real.contDiffAt_log.mpr (h1exp_pos t).ne').comp t
          (contDiff_const.add (Real.contDiff_exp.comp
            (contDiff_const.mul contDiff_id))).contDiffAt).div_const a
    exact (contDiff_lift1D hc_f).contDiffOn
  have hf''_pos : ∀ t : ℝ, 0 < a * Real.exp (a * t) / (1 + Real.exp (a * t)) ^ 2 := fun t ↦
    div_pos (mul_pos ha (Real.exp_pos _)) (pow_pos (h1exp_pos t) 2)
  refine ⟨hc2, ?_, (posDef_hessianMatrix_lift1D_iff isOpen_univ hf' hf'' (Set.mem_univ _)).mpr
    (by rw [pt1D_apply]; exact hf''_pos x), ?_, ?_, ?_⟩
  · rw [bregmanDiv_lift1D isOpen_univ hf' ξ (Set.mem_univ x),
      Real.log_div (h1exp_pos ξ).ne' (h1exp_pos x).ne']
    dsimp only [f]; ring
  · rw [norm_hessianOp_lift1D isOpen_univ hf' hf'' (Set.mem_univ _), pt1D_apply,
      abs_of_pos (hf''_pos x)]
    rw [div_le_div_iff₀ (pow_pos (h1exp_pos x) 2) (by norm_num)]
    nlinarith [sq_nonneg (1 - Real.exp (a * x)), ha]
  · simp_rw [bregmanDiv_lift1D isOpen_univ hf' (-2 / a) (Set.mem_univ _)]
    dsimp only [f]
    have hmul_neg2 : a * (-2 / a) = -2 := by field_simp [ha.ne']
    simp_rw [hmul_neg2]
    have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (a * (-t))) atTop (𝓝 0) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop ha)).congr
        fun t ↦ by dsimp only [Function.comp_def, id_eq]; congr 1; ring
    have hprod0 : Tendsto (fun t : ℝ ↦ Real.exp (a * (-t)) * t) atTop (𝓝 0) := by
      have h1 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
        (tendsto_id.const_mul_atTop ha)).const_mul a⁻¹
      rw [mul_zero] at h1
      exact h1.congr fun t ↦ by
        dsimp only [Function.comp_def, id_eq]
        rw [pow_one, show -(a * t) = a * (-t) by ring]
        field_simp [ha.ne']
    have h1exp_t : Tendsto (fun t : ℝ ↦ 1 + Real.exp (a * (-t))) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add hexp0
    have hlog_t : Tendsto (fun t : ℝ ↦ Real.log (1 + Real.exp (a * (-t))) / a) atTop (𝓝 0) := by
      simpa using ((Real.continuousAt_log one_ne_zero).tendsto.comp h1exp_t).div_const a
    have hlin_t : Tendsto (fun t : ℝ ↦
        Real.exp (a * (-t)) / (1 + Real.exp (a * (-t))) * (-2 / a - -t)) atTop (𝓝 0) := by
      have hnum : Tendsto (fun t : ℝ ↦ Real.exp (a * (-t)) * (-2 / a) + Real.exp (a * (-t)) * t)
          atTop (𝓝 0) := by simpa using (hexp0.mul_const (-2 / a)).add hprod0
      have hdiv := Filter.Tendsto.div hnum h1exp_t one_ne_zero
      rw [zero_div] at hdiv
      exact hdiv.congr fun t ↦ by dsimp only [Pi.div_apply]; ring
    simpa using (tendsto_const_nhds.sub hlog_t).sub hlin_t
  · rw [bregmanDiv_lift1D isOpen_univ hf' (-2 / a) (Set.mem_univ (2 / a))]
    dsimp only [f]
    have hm1 : a * (-2 / a) = -2 := by field_simp [ha.ne']
    have hm2 : a * (2 / a) = 2 := by field_simp [ha.ne']
    rw [hm1, hm2]
    have hrel : 1 + Real.exp 2 = Real.exp 2 * (1 + Real.exp (-2)) := by
      rw [mul_add, mul_one, ← Real.exp_add]; norm_num; ring
    have hlog_rel : Real.log (1 + Real.exp 2) = 2 + Real.log (1 + Real.exp (-2)) := by
      rw [hrel, Real.log_mul (Real.exp_pos 2).ne' (by positivity), Real.log_exp]
    rw [hlog_rel]
    have he_ge2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have he2_ge4 : (4 : ℝ) ≤ Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith
    have he_neg2_le : Real.exp (-2) ≤ 1 / 4 := by
      rw [Real.exp_neg]
      exact (inv_anti₀ (by norm_num) he2_ge4).trans_eq (by norm_num)
    have hlog_le : Real.log (1 + Real.exp (-2)) ≤ 1 / 4 :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have hrhs_eq : Real.log (1 + Real.exp (-2)) / a - (2 + Real.log (1 + Real.exp (-2))) / a -
        Real.exp 2 / (1 + Real.exp 2) * (-2 / a - 2 / a) =
        ((2 * Real.exp 2 - 2) / (1 + Real.exp 2)) / a := by
      field_simp [ha.ne', (by positivity : (0 : ℝ) < 1 + Real.exp 2).ne']; ring
    rw [hrhs_eq, div_lt_div_iff_of_pos_right ha, lt_div_iff₀ (by positivity)]
    have hmul_log : Real.log (1 + Real.exp (-2)) * (1 + Real.exp 2) ≤
        (1 / 4) * (1 + Real.exp 2) :=
      mul_le_mul_of_nonneg_right hlog_le (by positivity)
    linarith [he2_ge4, hmul_log]

/-- **1D Example 7 (Exponential Loss `e^{ρ x}`, `ρ ≠ 0`, on `ℝ`, `Zador_Article.tex:809, 814-817,
1078-1081`)**: explicit divergence, scaling identity `φ_{F_ρ}(ξ, x) = φ_{F_1}(ρ ξ, ρ x)`,
shrinking-domain Hessian bound on `(-∞, B)` (`ρ > 0`), and failure of Fischer's boundary condition
`eq:Cond2b-chap2`. -/
theorem example1D_exponential {ρ : ℝ} (hρ : ρ ≠ 0) (ξ x : ℝ) :
    let f_ρ := fun t : ℝ ↦ Real.exp (ρ * t)
    ContDiffOn ℝ 2 (lift1D f_ρ) Set.univ ∧
      bregmanDiv (lift1D Real.exp) (pt1D ξ) (pt1D x) =
        Real.exp ξ - Real.exp x - Real.exp x * (ξ - x) ∧
      bregmanDiv (lift1D f_ρ) (pt1D ξ) (pt1D x) =
        bregmanDiv (lift1D Real.exp) (pt1D (ρ * ξ)) (pt1D (ρ * x)) ∧
      (hessianMatrix (lift1D f_ρ) (pt1D x)).PosDef ∧
      (0 < ρ → ∀ {B : ℝ}, x ≤ B →
        ‖hessianOp (lift1D f_ρ) (pt1D x)‖ ≤ ρ ^ 2 * Real.exp (ρ * B)) ∧
      (Tendsto (fun t : ℝ ↦ bregmanDiv (lift1D Real.exp) (pt1D 0) (pt1D (-t)))
          atTop (𝓝 1) ∧
        1 < bregmanDiv (lift1D Real.exp) (pt1D 0) (pt1D 2)) := by
  intro f_ρ
  have hf1' : ∀ t ∈ (Set.univ : Set ℝ), HasDerivAt Real.exp (Real.exp t) t :=
    fun t _ ↦ Real.hasDerivAt_exp t
  have hfρ' : ∀ t ∈ (Set.univ : Set ℝ), HasDerivAt f_ρ (ρ * Real.exp (ρ * t)) t := fun t _ ↦ by
    simpa [f_ρ, mul_comm] using ((hasDerivAt_id t).const_mul ρ).exp
  have hfρ'' : ∀ t ∈ (Set.univ : Set ℝ),
      HasDerivAt (fun s : ℝ ↦ ρ * Real.exp (ρ * s)) (ρ ^ 2 * Real.exp (ρ * t)) t := fun t _ ↦
    ((hfρ' t trivial).const_mul ρ).congr_deriv (by ring)
  have hc2 : ContDiffOn ℝ 2 (lift1D f_ρ) Set.univ :=
    (contDiff_lift1D (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))).contDiffOn
  have hpos_val : 0 < ρ ^ 2 * Real.exp (ρ * x) :=
    mul_pos (sq_pos_of_ne_zero hρ) (Real.exp_pos _)
  refine ⟨hc2, ?_, ?_,
    (posDef_hessianMatrix_lift1D_iff isOpen_univ hfρ' hfρ'' (Set.mem_univ _)).mpr
      (by rw [pt1D_apply]; exact hpos_val),
    fun hρ_pos {B} hxB ↦ ?_, ?_, ?_⟩
  · exact bregmanDiv_lift1D isOpen_univ hf1' ξ (Set.mem_univ x)
  · rw [bregmanDiv_lift1D isOpen_univ hfρ' ξ (Set.mem_univ x),
      bregmanDiv_lift1D isOpen_univ hf1' (ρ * ξ) (Set.mem_univ (ρ * x))]
    dsimp only [f_ρ]; ring
  · rw [norm_hessianOp_lift1D isOpen_univ hfρ' hfρ'' (Set.mem_univ _), pt1D_apply,
      abs_of_pos hpos_val]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxB hρ_pos.le)) (sq_nonneg ρ)
  · have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero
    have hprod0 : Tendsto (fun t : ℝ ↦ t * Real.exp (-t)) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have hsum : Tendsto (fun t : ℝ ↦ 1 - Real.exp (-t) - t * Real.exp (-t)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds.sub hexp0).sub hprod0
    exact hsum.congr fun t ↦ by
      rw [bregmanDiv_lift1D isOpen_univ hf1' 0 (Set.mem_univ (-t)), Real.exp_zero]; ring
  · rw [bregmanDiv_lift1D isOpen_univ hf1' 0 (Set.mem_univ 2), Real.exp_zero]
    linarith [Real.exp_pos 2]

end Examples1D

/-! ### 3. Five HD Bregman Divergence Examples (`Zador_Article.tex:820-842, 1089-1114`) -/

section ExamplesHD

variable {d : ℕ}

/-- **HD Example 1 & Warning (bis) (Squared Euclidean Norm `F(x) = ‖x‖^2`, `Zador_Article.tex:822,
838-842, 1090-1092`)**: `φ_F(ξ, x) = ‖ξ - x‖^2`, `∇²F(x) = 2 I_d`, and exact coincidence of
`bregmanQuantError` / `bregmanOptQuantError` with regular Euclidean `L^r` quantization errors. -/
theorem exampleHD_quadratic (ξ x : EuclideanSpace ℝ (Fin d))
    (P : Measure (EuclideanSpace ℝ (Fin d))) (r : ℝ)
    (Γ : Finset (EuclideanSpace ℝ (Fin d))) (n : ℕ) :
    let F := fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2
    bregmanDiv F ξ x = ‖ξ - x‖ ^ 2 ∧
      hessianMatrix F x = (2 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) ∧
      (hessianMatrix F x).PosDef ∧
      bregmanQuantError F P r Γ = quantizationError edist P r Γ ∧
      bregmanOptQuantError F P Set.univ r n = optQuantizationError edist P Set.univ r n := by
  intro F
  have hgrad : ∀ y : EuclideanSpace ℝ (Fin d), gradient F y = (2 : ℝ) • y := fun y ↦ by
    simpa [F] using TauCeti.gradient_norm_sq_sub (0 : EuclideanSpace ℝ (Fin d)) y
  have hdiv : ∀ u v : EuclideanSpace ℝ (Fin d), bregmanDiv F u v = ‖u - v‖ ^ 2 := fun u v ↦ by
    rw [bregmanDiv_def, hgrad v, real_inner_smul_left]
    dsimp only [F]
    rw [norm_sub_sq_real]
    have hv : ⟪v, u - v⟫_ℝ = ⟪u, v⟫_ℝ - ‖v‖ ^ 2 := by
      rw [inner_sub_right, real_inner_comm v u, real_inner_self_eq_norm_sq]
    rw [hv]; ring
  have hhop : hessianOp F x = (2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
    rw [hessianOp_def, show gradient F = ⇑((2 : ℝ) • ContinuousLinearMap.id ℝ _) by
      ext y i; simp [hgrad y]]
    exact ((2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).hasFDerivAt.fderiv
  have hhmat : hessianMatrix F x = (2 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    rw [hessianMatrix_def, hhop, map_smul]
    congr 1
    exact map_one (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).symm
  have hsqrt : bregmanSqrtDist F = edist := by
    ext u v
    rw [bregmanSqrtDist_def, hdiv u v, Real.sqrt_sq (norm_nonneg _), edist_dist, dist_eq_norm]
  exact ⟨hdiv ξ x, hhmat, hhmat ▸ Matrix.PosDef.one.smul zero_lt_two,
    by rw [bregmanQuantError_def, hsqrt], by rw [bregmanOptQuantError_def, hsqrt]⟩

/-- **HD Example 2 (Mahalanobis Divergence `F(x) = ⟪x, S x⟫`, `S.PosDef`, `Zador_Article.tex:823,
1093-1098`)**: `φ_F(ξ, x) = ⟪ξ - x, S(ξ - x)⟫ = matrixFieldCost (fun _ ↦ S) ξ x` and
`hessianMatrix F x = 2 • S`. -/
theorem exampleHD_mahalanobis {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    (ξ x : EuclideanSpace ℝ (Fin d)) :
    let F := fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪y, S.toEuclideanLin y⟫_ℝ
    ContDiff ℝ 2 F ∧
      bregmanDiv F ξ x = ⟪ξ - x, S.toEuclideanLin (ξ - x)⟫_ℝ ∧
      hessianMatrix F x = (2 : ℝ) • S ∧
      (hessianMatrix F x).PosDef := by
  intro F
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) S
  have hFL : ∀ y, F y = ⟪y, L y⟫_ℝ := fun y ↦ by simp [F, L]
  have hadj : ContinuousLinearMap.adjoint L = L := by
    rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star, show star S = S from hS.isHermitian.eq]
  have hsym : ∀ u v, ⟪u, L v⟫_ℝ = ⟪L u, v⟫_ℝ := fun u v ↦ by
    rw [← ContinuousLinearMap.adjoint_inner_left, hadj]
  have hgrad : ∀ y, gradient F y = (2 : ℝ) • L y := fun y ↦ by
    have hg : HasGradientAt F ((2 : ℝ) • L y) y := by
      rw [hasGradientAt_iff_hasFDerivAt]
      have hd : HasFDerivAt F _ y :=
        ((hasFDerivAt_id y).inner ℝ (L.hasFDerivAt (x := y))).congr_of_eventuallyEq
          (Eventually.of_forall hFL)
      refine hd.congr_fderiv ?_
      ext v
      rw [InnerProductSpace.toDual_apply_apply]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        fderivInnerCLM_apply, ContinuousLinearMap.id_apply, id_eq, real_inner_smul_left]
      rw [hsym y v, real_inner_comm v (L y)]; ring
    exact hg.gradient
  have hhop : hessianOp F x = (2 : ℝ) • L := by
    rw [hessianOp_def, show gradient F = ⇑((2 : ℝ) • L) by ext y i; simp [hgrad y]]
    exact ((2 : ℝ) • L).hasFDerivAt.fderiv
  have hhmat : hessianMatrix F x = (2 : ℝ) • S := by
    rw [hessianMatrix_def, hhop, map_smul, StarAlgEquiv.symm_apply_apply]
  refine ⟨by
      have heq : F = fun y ↦ ⟪y, L y⟫_ℝ := funext hFL
      rw [heq]; exact contDiff_id.inner ℝ L.contDiff,
    ?_, hhmat, hhmat ▸ hS.smul zero_lt_two⟩
  rw [bregmanDiv_def, hgrad x, hFL ξ, hFL x, ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
  change ⟪ξ, L ξ⟫_ℝ - ⟪x, L x⟫_ℝ - ⟪(2 : ℝ) • L x, ξ - x⟫_ℝ = ⟪ξ - x, L (ξ - x)⟫_ℝ
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
    real_inner_smul_left, inner_sub_right, real_inner_comm ξ (L x), real_inner_comm (L x) x,
    hsym x ξ, real_inner_comm (L x) ξ]
  ring

/-- **HD Example 3 (Additive `f`-Marginal Divergence `F(x) = ∑ i, f(x_i)`, `Zador_Article.tex:824,
1099-1103`)**: coordinatewise Bregman sum, diagonal Hessian `diag(f''(x_i))`, product determinant
`∏ i, f''(x_i)`, and `PosDef` Hessian whenever `f'' > 0` on `I`. -/
theorem exampleHD_additiveMarginal {I : Set ℝ} (hI : IsOpen I)
    {f f' f'' : ℝ → ℝ} (hf' : ∀ t ∈ I, HasDerivAt f (f' t) t)
    (hf'' : ∀ t ∈ I, HasDerivAt f' (f'' t) t)
    (ξ : EuclideanSpace ℝ (Fin d)) {x : EuclideanSpace ℝ (Fin d)} (hx : ∀ i, x i ∈ I) :
    let F := fun y : EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin d, f (y i)
    bregmanDiv F ξ x = ∑ i : Fin d, (f (ξ i) - f (x i) - f' (x i) * (ξ i - x i)) ∧
      hessianMatrix F x = Matrix.diagonal (fun i ↦ f'' (x i)) ∧
      (hessianMatrix F x).det = ∏ i : Fin d, f'' (x i) ∧
      ((∀ i, 0 < f'' (x i)) → (hessianMatrix F x).PosDef) := by
  intro F
  let U : Set (EuclideanSpace ℝ (Fin d)) := {y | ∀ i, y i ∈ I}
  have hU_open : IsOpen U := by
    rw [show U = ⋂ i : Fin d, (EuclideanSpace.proj (𝕜 := ℝ) i) ⁻¹' I by ext y; simp [U]]
    exact isOpen_iInter_of_finite fun i ↦ hI.preimage (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  have hgrad : ∀ y ∈ U, gradient F y = WithLp.toLp 2 (fun i ↦ f' (y i)) := fun y hy ↦ by
    have hg : HasGradientAt F (WithLp.toLp 2 (fun i ↦ f' (y i))) y := by
      rw [hasGradientAt_iff_hasFDerivAt]
      have hsum : HasFDerivAt F _ y := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
        (hf' (y i) (hy i)).hasFDerivAt.comp y (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
      refine hsum.congr_fderiv ?_
      ext v
      rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply]
      simp [mul_comm]
    exact hg.gradient
  have hdiv : bregmanDiv F ξ x = ∑ i : Fin d, (f (ξ i) - f (x i) - f' (x i) * (ξ i - x i)) := by
    rw [bregmanDiv_def, hgrad x hx, PiLp.inner_apply]
    dsimp only [F]
    have hinner : (∑ i : Fin d, RCLike.re (starRingEnd ℝ ((ξ - x) i) * f' (x i))) =
        ∑ i : Fin d, f' (x i) * (ξ i - x i) :=
      Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
    change (∑ i : Fin d, f (ξ i)) - (∑ i : Fin d, f (x i)) -
        (∑ i : Fin d, RCLike.re (starRingEnd ℝ ((ξ - x) i) * f' (x i))) = _
    rw [hinner, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  let D_mat : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal (fun i ↦ f'' (x i))
  have hhop : hessianOp F x = Matrix.toEuclideanCLM (𝕜 := ℝ) D_mat := by
    have hev : gradient F =ᶠ[𝓝 x] fun y ↦
        ∑ i : Fin d, f' (y i) • WithLp.toLp 2 (Pi.single i (1 : ℝ)) :=
      (hU_open.eventually_mem hx).mono fun y hy ↦ by
        rw [hgrad y hy]; ext j
        simp [Pi.single_apply]
    rw [hessianOp_def, hev.fderiv_eq]
    have hfd : HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin d) ↦
          ∑ i : Fin d, f' (y i) • WithLp.toLp 2 (Pi.single i (1 : ℝ)))
        (∑ i : Fin d,
          ((ContinuousLinearMap.toSpanSingleton ℝ (f'' (x i))).comp
            (EuclideanSpace.proj (𝕜 := ℝ) i)).smulRight
              (WithLp.toLp 2 (Pi.single i (1 : ℝ)))) x :=
      HasFDerivAt.fun_sum fun i _ ↦ by
        have hc1 := (hf'' (x i) (hx i)).hasFDerivAt
        have hc2 := hc1.comp x (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
        exact hc2.smul_const (WithLp.toLp 2 (Pi.single (M := fun _ : Fin d ↦ ℝ) i (1 : ℝ)))
    refine hfd.fderiv.trans ?_
    ext v j
    rw [← ContinuousLinearMap.coe_coe (Matrix.toEuclideanCLM (𝕜 := ℝ) D_mat),
      Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
    simp [D_mat, sum_apply, Matrix.mulVec_diagonal, Pi.single_apply, mul_comm]
  have hhmat : hessianMatrix F x = D_mat := by
    rw [hessianMatrix_def, hhop, StarAlgEquiv.symm_apply_apply]
  refine ⟨hdiv, hhmat, by rw [hhmat, Matrix.det_diagonal], fun hpos ↦ ?_⟩
  rw [hhmat]
  exact Matrix.PosDef.diagonal hpos

/-- **HD Example 4 (Multiplicative `f`-Marginal Divergence on `ℝ^2`, `Zador_Article.tex:826,
1104-1108` — Repaired Exact Identity & Strictly Convex `(0, ∞)^2` Witness)**:
1. For any differentiable `f` on open `I`, the Bregman divergence of `F(x_0, x_1) = f(x_0) f(x_1)`
   includes the cross-term `(f(ξ_0) - f(x_0))(f(ξ_1) - f(x_1))` omitted in `Zador_Article.tex`.
2. Choosing `f(t) = t⁻¹` on `I = (0, ∞)` produces `F(x_0, x_1) = (x_0 x_1)⁻¹` with strictly
   positive-definite Hessian everywhere on `(0, ∞)^2`. -/
theorem exampleHD_multiplicativeMarginal_repaired :
    (∀ {I : Set ℝ}, IsOpen I → ∀ {f f' : ℝ → ℝ}, (∀ t ∈ I, HasDerivAt f (f' t) t) →
      ∀ (ξ x : EuclideanSpace ℝ (Fin 2)), x 0 ∈ I → x 1 ∈ I →
        let F := fun y : EuclideanSpace ℝ (Fin 2) ↦ f (y 0) * f (y 1)
        bregmanDiv F ξ x =
          (f (ξ 0) - f (x 0) - f' (x 0) * (ξ 0 - x 0)) * f (x 1) +
            (f (ξ 1) - f (x 1) - f' (x 1) * (ξ 1 - x 1)) * f (x 0) +
            (f (ξ 0) - f (x 0)) * (f (ξ 1) - f (x 1))) ∧
    (let U : Set (EuclideanSpace ℝ (Fin 2)) := {y | 0 < y 0 ∧ 0 < y 1}
     let F := fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0)⁻¹ * (y 1)⁻¹
     IsOpen U ∧ Convex ℝ U ∧ ContDiffOn ℝ 2 F U ∧ ∀ x ∈ U, (hessianMatrix F x).PosDef) := by
  constructor
  · intro _ _ f f' hderiv ξ x hx0 hx1 F
    have hd0 := ((hderiv (x 0) hx0).hasFDerivAt).comp x
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
    have hd1 := ((hderiv (x 1) hx1).hasFDerivAt).comp x
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
    let g : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![f' (x 0) * f (x 1), f (x 0) * f' (x 1)]
    have hg : HasGradientAt F g x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      refine (hd0.fun_mul hd1).congr_fderiv ?_
      ext v
      rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two, add_apply]
      simp [g]
      ring
    rw [bregmanDiv_def, hg.gradient, PiLp.inner_apply, Fin.sum_univ_two]
    dsimp only [F, g]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.sub_apply,
      RCLike.inner_apply, conj_trivial]
    ring
  · intro U F
    have hU_open : IsOpen U :=
      (isOpen_Ioi.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
        (isOpen_Ioi.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)
    have hU_conv : Convex ℝ U := fun x hx y hy a b ha hb hab ↦ by
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · rw [zero_add] at hab; subst hab
        simpa using hy
      · exact ⟨add_pos_of_pos_of_nonneg (mul_pos ha_pos hx.1) (mul_nonneg hb hy.1.le),
          add_pos_of_pos_of_nonneg (mul_pos ha_pos hx.2) (mul_nonneg hb hy.2.le)⟩
    have hF_c2 : ContDiffOn ℝ 2 F U :=
      ((contDiffOn_inv ℝ).comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffOn
        fun y (hy : y ∈ U) ↦ hy.1.ne').mul
        ((contDiffOn_inv ℝ).comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffOn
          fun y (hy : y ∈ U) ↦ hy.2.ne')
    refine ⟨hU_open, hU_conv, hF_c2, fun x hx ↦ ?_⟩
    have hFd : DifferentiableOn ℝ F U := hF_c2.differentiableOn two_ne_zero
    rw [posDef_hessianMatrix_iff hU_open hFd hx
      (differentiableAt_gradient_of_contDiffOn hU_open hF_c2 hx)]
    have hgrad_U : ∀ y ∈ U, gradient F y =
        WithLp.toLp 2 ![-(y 0 ^ 2)⁻¹ * (y 1)⁻¹, -(y 0)⁻¹ * (y 1 ^ 2)⁻¹] := fun y hy ↦ by
      have hd0 := ((hasDerivAt_inv hy.1.ne').hasFDerivAt).comp y
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
      have hd1 := ((hasDerivAt_inv hy.2.ne').hasFDerivAt).comp y
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
      have hg : HasGradientAt F
          (WithLp.toLp 2 ![-(y 0 ^ 2)⁻¹ * (y 1)⁻¹, -(y 0)⁻¹ * (y 1 ^ 2)⁻¹]) y := by
        rw [hasGradientAt_iff_hasFDerivAt]
        refine (hd0.fun_mul hd1).congr_fderiv ?_
        ext v
        rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two, add_apply]
        simp
        ring
      exact hg.gradient
    have hev : gradient F =ᶠ[𝓝 x] fun y ↦
        (-(y 0 ^ 2)⁻¹ * (y 1)⁻¹) • WithLp.toLp 2 (Pi.single 0 (1 : ℝ)) +
          ((y 0)⁻¹ * -(y 1 ^ 2)⁻¹) • WithLp.toLp 2 (Pi.single 1 (1 : ℝ)) :=
      (hU_open.eventually_mem hx).mono fun y hy ↦ by
        rw [hgrad_U y hy]; ext i; fin_cases i <;> simp
    have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := x)
    have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := x)
    have hinv0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0)⁻¹)
        ((-(x 0 ^ 2)⁻¹) • EuclideanSpace.proj (𝕜 := ℝ) 0) x := by
      have hc := ((hasDerivAt_inv hx.1.ne').hasFDerivAt).comp x hp0
      exact hc.congr_fderiv (by ext v; simp [mul_comm])
    have hinv1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 1)⁻¹)
        ((-(x 1 ^ 2)⁻¹) • EuclideanSpace.proj (𝕜 := ℝ) 1) x := by
      have hc := ((hasDerivAt_inv hx.2.ne').hasFDerivAt).comp x hp1
      exact hc.congr_fderiv (by ext v; simp [mul_comm])
    have hsq_inv : ∀ {t : ℝ}, t ≠ 0 → HasDerivAt (fun s : ℝ ↦ -(s ^ 2)⁻¹) (2 * (t ^ 3)⁻¹) t :=
      fun {t} ht ↦ (((hasDerivAt_pow 2 t).inv (pow_ne_zero 2 ht)).fun_neg).congr_deriv
        (by field_simp [ht]; ring)
    have hneg_sq0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ -(y 0 ^ 2)⁻¹)
        ((2 * (x 0 ^ 3)⁻¹) • EuclideanSpace.proj (𝕜 := ℝ) 0) x := by
      have hc := ((hsq_inv hx.1.ne').hasFDerivAt).comp x hp0
      exact hc.congr_fderiv (by ext v; simp [mul_comm])
    have hneg_sq1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ -(y 1 ^ 2)⁻¹)
        ((2 * (x 1 ^ 3)⁻¹) • EuclideanSpace.proj (𝕜 := ℝ) 1) x := by
      have hc := ((hsq_inv hx.2.ne').hasFDerivAt).comp x hp1
      exact hc.congr_fderiv (by ext v; simp [mul_comm])
    let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (Pi.single 0 (1 : ℝ))
    let e1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (Pi.single 1 (1 : ℝ))
    have hfd_tot : HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin 2) ↦
          (-(y 0 ^ 2)⁻¹ * (y 1)⁻¹) • e0 + ((y 0)⁻¹ * -(y 1 ^ 2)⁻¹) • e1) _ x :=
      ((hneg_sq0.fun_mul hinv1).smul_const e0).add
        ((hinv0.fun_mul hneg_sq1).smul_const e1)
    rw [hessianOp_def, hev.fderiv_eq]
    change ∀ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 →
      0 < ⟪(fderiv ℝ (fun y ↦ (-(y 0 ^ 2)⁻¹ * (y 1)⁻¹) • e0 +
        ((y 0)⁻¹ * -(y 1 ^ 2)⁻¹) • e1) x) v, v⟫_ℝ
    rw [hfd_tot.fderiv]
    intro v hv
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [Fin.isValue, neg_smul, smul_neg, neg_neg, add_apply,
      ContinuousLinearMap.smulRight_apply, smul_apply, PiLp.proj_apply, smul_eq_mul,
      PiLp.add_apply, PiLp.smul_apply, RCLike.inner_apply, conj_trivial]
    have hv_ne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra hall; push Not at hall
      exact hv (by ext i; fin_cases i <;> simp [hall.1, hall.2])
    have hsum_pos : 0 < (v 0 / x 0) ^ 2 + (v 1 / x 1) ^ 2 + (v 0 / x 0 + v 1 / x 1) ^ 2 := by
      rcases hv_ne with h0 | h1
      · have hp : 0 < (v 0 / x 0) ^ 2 := sq_pos_of_ne_zero (div_ne_zero h0 hx.1.ne')
        nlinarith [sq_nonneg (v 1 / x 1), sq_nonneg (v 0 / x 0 + v 1 / x 1)]
      · have hp : 0 < (v 1 / x 1) ^ 2 := sq_pos_of_ne_zero (div_ne_zero h1 hx.2.ne')
        nlinarith [sq_nonneg (v 0 / x 0), sq_nonneg (v 0 / x 0 + v 1 / x 1)]
    have hprod_pos : 0 < (x 0 * x 1)⁻¹ *
        ((v 0 / x 0) ^ 2 + (v 1 / x 1) ^ 2 + (v 0 / x 0 + v 1 / x 1) ^ 2) :=
      mul_pos (inv_pos.mpr (mul_pos hx.1 hx.2)) hsum_pos
    have he00 : e0.ofLp 0 = 1 := by simp [e0]
    have he01 : e0.ofLp 1 = 0 := by simp [e0]
    have he10 : e1.ofLp 0 = 0 := by simp [e1]
    have he11 : e1.ofLp 1 = 1 := by simp [e1]
    convert hprod_pos using 1
    rw [he00, he01, he10, he11]
    field_simp [hx.1.ne', hx.2.ne']
    ring

/-- **HD Example 5 (Softmax Marginal `f`-Divergence, `Zador_Article.tex:1109-1113`)**:
for `λ > 0`, `1 ≤ d`, and differentiable `f` on open `I`,
`F_λ(x) = λ⁻¹ log(∑ i, e^{λ f(x_i)})` has Bregman divergence
`F_λ(ξ) - F_λ(x) - (∑ i, f'(x_i) e^{λ f(x_i)} (ξ_i - x_i)) / (∑ i, e^{λ f(x_i)})`. -/
theorem exampleHD_softmaxMarginal (hd : 1 ≤ d) {lam : ℝ} (hlam : 0 < lam)
    {I : Set ℝ} (_hI : IsOpen I) {f f' : ℝ → ℝ} (hf' : ∀ t ∈ I, HasDerivAt f (f' t) t)
    (ξ : EuclideanSpace ℝ (Fin d)) {x : EuclideanSpace ℝ (Fin d)} (hx : ∀ i, x i ∈ I) :
    let F_lam := fun y : EuclideanSpace ℝ (Fin d) ↦
      lam⁻¹ * Real.log (∑ i : Fin d, Real.exp (lam * f (y i)))
    bregmanDiv F_lam ξ x = F_lam ξ - F_lam x -
      (∑ i : Fin d, f' (x i) * Real.exp (lam * f (x i)) * (ξ i - x i)) /
        (∑ i : Fin d, Real.exp (lam * f (x i))) := by
  intro F_lam
  have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩
  let S_exp : ℝ := ∑ i : Fin d, Real.exp (lam * f (x i))
  have hS_pos : 0 < S_exp := Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hne
  have hsum_d : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦
      ∑ i : Fin d, Real.exp (lam * f (y i)))
      (∑ i : Fin d, (lam * f' (x i) * Real.exp (lam * f (x i))) •
        EuclideanSpace.proj (𝕜 := ℝ) i) x := by
    refine HasFDerivAt.fun_sum fun i _ ↦ ?_
    have hi := (((hf' (x i) (hx i)).const_mul lam).exp).hasFDerivAt.comp x
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
    exact (hi : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.exp (lam * f (y i)))
      _ x).congr_fderiv (by ext v; simp; ring)
  let g : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 (fun i ↦ f' (x i) * Real.exp (lam * f (x i)) / S_exp)
  have hg : HasGradientAt F_lam g x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hlog0 := (Real.hasDerivAt_log (x := S_exp) hS_pos.ne').hasFDerivAt.comp x hsum_d
    have hlog : HasFDerivAt F_lam _ x := hlog0.const_mul lam⁻¹
    refine hlog.congr_fderiv ?_
    ext v
    rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply]
    simp only [g, RCLike.inner_apply, conj_trivial,
      smul_apply, ContinuousLinearMap.comp_apply,
      sum_apply, ContinuousLinearMap.toSpanSingleton_apply,
      PiLp.proj_apply, smul_eq_mul]
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    field_simp [hlam.ne', hS_pos.ne']
  rw [bregmanDiv_def, hg.gradient, PiLp.inner_apply]
  simp only [g, PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
  rw [Finset.sum_div]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by ring

end ExamplesHD

/-! ### 4. Non-Degenerate `d = 2` Joint Hypothesis Non-Vacuity Witnesses -/

section NonVacuityWitnesses

private lemma unitCubeMeasure_compl_boxClosed_eq_zero (d : ℕ) :
    unitCubeMeasure d (boxClosed (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ = 0 := by
  rw [← boxUniformMeasure_zero_one d,
    boxUniformMeasure_eq_smul_volume_restrict 0 zero_lt_one, smul_apply,
    Measure.restrict_apply' (measurableSet_boxClosed 0 1), Set.compl_inter_self,
    measure_empty, smul_zero]

/-- **Joint Non-Vacuity Witness (`thm:Existence-r-bis`, `d = 2, r = 3`)**: the strictly convex
`C^2` generator `F(x) = ‖x‖^2` on `U = ℝ^2` with `P = unitCubeMeasure 2` simultaneously satisfies
`NullSingletonClass P`, positive-definite Hessian, `HasBregmanSupAt` at infinity, and the moment
assumption, yielding existence of optimal `n`-quantizers with pairwise distinct components and
strict decrease of `realBregmanOptQuantDistortion`. -/
theorem nonvacuity_thm_existence_r_gt_two_d2 :
    let U : Set (EuclideanSpace ℝ (Fin 2)) := Set.univ
    let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2
    let P : Measure (EuclideanSpace ℝ (Fin 2)) := unitCubeMeasure 2
    IsProbabilityMeasure P ∧ NullSingletonClass P ∧
      (∀ n ≥ 1, ∃ α : Fin n → EuclideanSpace ℝ (Fin 2),
        (∀ i, α i ∈ U) ∧ Function.Injective α ∧
          (∀ y : Fin n → EuclideanSpace ℝ (Fin 2), (∀ i, y i ∈ U) →
            realBregmanTupleDistortion F P 3 α ≤ realBregmanTupleDistortion F P 3 y)) ∧
      (∀ n ≥ 1, realBregmanOptQuantDistortion F P U 3 (n + 1) <
        realBregmanOptQuantDistortion F P U 3 n) := by
  intro U F P
  have hprob : IsProbabilityMeasure P := inferInstance
  have hbox_supp : P (boxClosed 0 1)ᶜ = 0 := unitCubeMeasure_compl_boxClosed_eq_zero 2
  have hac : P ≪ volume := by
    dsimp only [P]
    rw [← boxUniformMeasure_zero_one 2,
      boxUniformMeasure_eq_smul_volume_restrict 0 zero_lt_one, one_pow, inv_one,
      ENNReal.ofReal_one, one_smul]
    exact Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  have hnullSing : NullSingletonClass P := ⟨fun x ↦ hac (measure_singleton x)⟩
  have hF_c2 : ContDiffOn ℝ 2 F U :=
    ((contDiff_norm_sq ℝ).of_le (le_top : (2 : WithTop ℕ∞) ≤ ⊤)).contDiffOn
  have hPos : ∀ x ∈ U, (hessianMatrix F x).PosDef := fun x _ ↦
    (exampleHD_quadratic x x P 3 ∅ 1).2.2.1
  have hdiv : ∀ ξ x, bregmanDiv F ξ x = ‖ξ - x‖ ^ 2 := fun ξ x ↦
    (exampleHD_quadratic ξ x P 3 ∅ 1).1
  have hsup : HasBregmanSupAt F U (Filter.cocompact _ ⊓ 𝓟 U) := by
    rw [hasBregmanSupAt_iff]
    intro ξ _ y _
    simp only [U, principal_univ, inf_top_eq]
    refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
    refine Filter.mem_cocompact.mpr ⟨Metric.closedBall 0 (‖ξ‖ + ‖ξ - y‖ + 1),
      isCompact_closedBall _ _, fun x hx ↦ ?_⟩
    rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hx
    have htri : ‖ξ - y‖ < ‖ξ - x‖ := by
      have h1 := norm_sub_norm_le x ξ
      rw [norm_sub_rev] at h1; linarith
    simp only [Set.mem_ofPred_eq]
    rw [hdiv ξ y, hdiv ξ x]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) htri.le 2)
  have hmom : ∫⁻ ξ, ENNReal.ofReal (max |F ξ| ‖ξ‖) ^ ((3 : ℝ) / 2) ∂P < ⊤ := by
    have hcont : Continuous (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
        (max |F ξ| ‖ξ‖) ^ ((3 : ℝ) / 2)) :=
      (((continuous_norm.pow 2).abs.max continuous_norm).rpow_const fun _ ↦ Or.inr (by positivity))
    obtain ⟨ξ₁, _, hmax⟩ := (isCompact_boxClosed (0 : EuclideanSpace ℝ (Fin 2)) 1).exists_isMaxOn
      ⟨0, fun _ ↦ ⟨le_rfl, by simp⟩⟩ hcont.continuousOn
    refine (lintegral_mono_ae
      (g := fun _ ↦ ENNReal.ofReal ((max |F ξ₁| ‖ξ₁‖) ^ ((3 : ℝ) / 2)))
      ((ae_iff.mpr hbox_supp).mono fun ξ hξ ↦ ?_)).trans_lt ?_
    · rw [ENNReal.ofReal_rpow_of_nonneg (p := (3 : ℝ) / 2)
        (le_max_of_le_right (norm_nonneg ξ)) (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (hmax hξ)
    · rw [lintegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top P _)
  have hsupp_inf : Set.Infinite (P.support ∩ U) := by
    simp only [U, Set.inter_univ]
    intro hfin
    have h0 : P P.support = 0 := hac (hfin.countable.measure_zero volume)
    have h1 : P Set.univ = 0 := by
      rw [← measure_add_measure_compl (μ := P) Measure.isClosed_support.measurableSet,
        h0, P.measure_compl_support, add_zero]
    simp [measure_univ] at h1
  have hencard : ∀ n : ℕ, (n : ℕ∞) ≤ (P.support ∩ U).encard := fun n ↦ by
    rw [hsupp_inf.encard_eq]; exact le_top
  refine ⟨hprob, hnullSing, fun n hn ↦ ?_, fun n hn ↦ ?_⟩
  · obtain ⟨α, hαU, hopt, hsep⟩ := exists_optimal_bregmanQuantizer_r_gt_two ⟨0, trivial⟩
      isOpen_univ convex_univ hF_c2 hPos (by simp [frontier_univ]) (fun _ ↦ hsup) (by simp)
      (by norm_num) hmom hn
    exact ⟨α, hαU, (hsep (hencard n)).1, hopt⟩
  · refine strictAntiOn_realBregmanOptQuantDistortion_r_gt_two ⟨0, trivial⟩ isOpen_univ convex_univ
      hF_c2 hPos (by simp [frontier_univ]) (fun _ ↦ hsup) (by simp) (by norm_num) hmom hn ?_
    by_contra hle0
    have h0 : realBregmanOptQuantDistortion F P U 3 n = 0 :=
      le_antisymm (not_lt.mp hle0) (realBregmanOptQuantDistortion_nonneg F P U 3 n)
    obtain ⟨α, hαU, hopt, _⟩ := exists_optimal_bregmanQuantizer_r_gt_two ⟨0, trivial⟩ isOpen_univ
      convex_univ hF_c2 hPos (by simp [frontier_univ]) (fun _ ↦ hsup) (by simp)
      (by norm_num) hmom hn
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    let Γ := Finset.univ.image α
    have hΓne : Γ.Nonempty := Finset.univ_nonempty.image α
    have hfin_α : bregmanTupleDistortion F P 3 α < ⊤ := by
      rw [bregmanTupleDistortion_def, bregmanQuantDistortion_def]
      obtain ⟨a₀, ha₀⟩ := hΓne
      refine (quantizationDistortion_mono_finset _ P (by norm_num)
        (Finset.singleton_nonempty a₀) (Finset.singleton_subset_iff.mpr ha₀)).trans_lt ?_
      rw [← bregmanQuantDistortion_def]
      exact bregmanQuantDistortion_singleton_lt_top
        (strictConvexOn_of_hessianMatrix_posDef isOpen_univ convex_univ hF_c2 hPos).convexOn
        isOpen_univ (hF_c2.differentiableOn two_ne_zero) P (by simp) (by norm_num) trivial hmom
    have hα_zero : realBregmanTupleDistortion F P 3 α = 0 := by
      have hbot : bregmanTupleDistortion F P 3 α = bregmanOptQuantDistortion F P U 3 n := by
        rw [← iInf_bregmanTupleDistortion_eq_bregmanOptQuantDistortion F P U 3 hn]
        refine le_antisymm (le_iInf fun y ↦ le_iInf fun hyU ↦ ?_) (iInf₂_le α hαU)
        by_cases hy_top : bregmanTupleDistortion F P 3 y = ⊤
        · rw [hy_top]; exact le_top
        · rw [← ENNReal.ofReal_toReal hfin_α.ne, ← ENNReal.ofReal_toReal hy_top]
          have hopt_y := hopt y hyU
          rw [realBregmanTupleDistortion_def, realBregmanTupleDistortion_def] at hopt_y
          exact ENNReal.ofReal_le_ofReal hopt_y
      rw [realBregmanTupleDistortion_def, hbot, ← realBregmanOptQuantDistortion_def, h0]
    have hP_Γc : P (Γ : Set _)ᶜ = 0 := by
      by_contra hpos_c
      have hpos' : 0 < P (Γ : Set _)ᶜ := pos_iff_ne_zero.mpr hpos_c
      have h_int := realBregmanTupleDistortion_eq_integral isOpen_univ convex_univ hF_c2 hPos P
        (by simp) (by norm_num) hmom hn hαU
      rw [hα_zero] at h_int
      have hne_fin : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty
      have hae0 := (integral_eq_zero_iff_of_nonneg_ae
        (Eventually.of_forall fun ξ ↦ Real.rpow_nonneg (Finset.le_inf' hne_fin _ fun i _ ↦ by
          rw [hdiv]; exact sq_nonneg _) _)
        (by
          have h := integrable_finset_inf'_bregmanDiv_rpow isOpen_univ convex_univ hF_c2 hPos P
            (by simp) (by norm_num) hmom hΓne (Set.subset_univ _)
          exact h.congr (Eventually.of_forall fun ξ ↦ by simp [Γ, Finset.inf'_image]))).mp
            h_int.symm
      have hsub : (Γ : Set _)ᶜ ⊆
          {ξ | (Finset.univ.inf' hne_fin fun i ↦ bregmanDiv F ξ (α i)) ^ ((3 : ℝ) / 2) ≠ 0} :=
        fun ξ hξ hval0 ↦ by
          obtain ⟨i, _, hmin⟩ := Finset.exists_mem_eq_inf' hne_fin fun i ↦ bregmanDiv F ξ (α i)
          have hr0 : (bregmanDiv F ξ (α i)) ^ ((3 : ℝ) / 2) = 0 := by
            change (Finset.univ.inf' hne_fin fun j ↦ bregmanDiv F ξ (α j)) ^ ((3 : ℝ) / 2) = 0
              at hval0
            rwa [hmin] at hval0
          have hd0 : bregmanDiv F ξ (α i) = 0 := by
            by_contra hne0
            exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (by rw [hdiv]; exact sq_nonneg _)
              (Ne.symm hne0)) _).ne' hr0
          rw [hdiv, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hd0
          exact hξ (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hd0.symm⟩))
      exact hpos'.ne' (measure_mono_null hsub (ae_iff.mp hae0))
    have hP_Γ : P (Γ : Set _) = 0 := hac (Γ.finite_toSet.countable.measure_zero volume)
    have h1 : P Set.univ = 0 := by
      rw [← measure_add_measure_compl (μ := P) Γ.measurableSet, hP_Γ, hP_Γc, add_zero]
    simp [measure_univ] at h1

private lemma rnDeriv_unitCubeMeasure_ae (d : ℕ) :
    (unitCubeMeasure d).rnDeriv volume =ᵐ[volume]
      (box (0 : EuclideanSpace ℝ (Fin d)) 1).indicator 1 := by
  have hwd : unitCubeMeasure d = volume.withDensity ((box 0 1).indicator 1) := by
    rw [← boxUniformMeasure_zero_one d,
      boxUniformMeasure_eq_smul_volume_restrict 0 zero_lt_one, one_pow, inv_one,
      ENNReal.ofReal_one, one_smul, withDensity_indicator (measurableSet_box 0 1),
      withDensity_one, Measure.restrict_congr_set (box_ae_eq_boxClosed 0 1)]
  rw [hwd]
  exact Measure.rnDeriv_withDensity volume (measurable_one.indicator (measurableSet_box 0 1))

private lemma unitCubeMeasure_moment_lt_top (d : ℕ) :
    ∫⁻ ξ, ‖ξ‖ₑ ^ ((2 : ℝ) + 1) ∂(unitCubeMeasure d) < ⊤ := by
  have hbox_supp : (unitCubeMeasure d) (boxClosed 0 1)ᶜ = 0 :=
    unitCubeMeasure_compl_boxClosed_eq_zero d
  have hcont : Continuous (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ‖ξ‖ ^ ((2 : ℝ) + 1)) :=
    continuous_norm.rpow_const fun _ ↦ Or.inr (by positivity)
  obtain ⟨ξ₁, _, hmax⟩ := (isCompact_boxClosed (0 : EuclideanSpace ℝ (Fin d)) 1).exists_isMaxOn
    ⟨0, fun _ ↦ ⟨le_rfl, by simp⟩⟩ hcont.continuousOn
  refine (lintegral_mono_ae (g := fun _ ↦ ENNReal.ofReal (‖ξ₁‖ ^ ((2 : ℝ) + 1)))
    ((ae_iff.mpr hbox_supp).mono fun ξ hξ ↦ ?_)).trans_lt ?_
  · rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg ξ) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (hmax hξ)
  · rw [lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top (unitCubeMeasure d) _)

/-- **Joint Non-Vacuity Witness (`thm:ZadorBregman`, `d = 2, r = 2`)**: the non-quadratic generator
`F(x) = log(1 + e^{x_0}) + log(1 + e^{x_1}) + ‖x‖^2` on `U = ℝ^2` with `P = unitCubeMeasure 2`
satisfies all hypotheses of `tendsto_realBregmanOptQuantError_zadorBregman` and has strictly
positive Zador constant `0 < realBregmanZadorConst F P 2 ^ (1 / 2)`. -/
theorem nonvacuity_thm_zadorBregman_d2 :
    let f : ℝ → ℝ := fun t ↦ Real.log (1 + Real.exp t) + t ^ 2
    let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ∑ i : Fin 2, f (x i)
    let P : Measure (EuclideanSpace ℝ (Fin 2)) := unitCubeMeasure 2
    0 < realBregmanZadorConst F P 2 ^ (1 / (2 : ℝ)) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / (2 : ℝ)) *
        realBregmanOptQuantError F P Set.univ 2 n)
        atTop (𝓝 (realBregmanZadorConst F P 2 ^ (1 / (2 : ℝ)))) := by
  intro f F P
  have hf' : ∀ t ∈ (Set.univ : Set ℝ),
      HasDerivAt f (Real.exp t / (1 + Real.exp t) + 2 * t) t := fun t _ ↦ by
    have h1 : 0 < 1 + Real.exp t := by positivity
    have hexp : HasDerivAt (fun s : ℝ ↦ 1 + Real.exp s) (Real.exp t) t := by
      simpa using (Real.hasDerivAt_exp t).const_add 1
    have hlog0 := (Real.hasDerivAt_log (x := 1 + Real.exp t) h1.ne').comp t hexp
    have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (1 + Real.exp s))
        (Real.exp t / (1 + Real.exp t)) t :=
      hlog0.congr_deriv (by field_simp [h1.ne'])
    exact (hlog.add (hasDerivAt_pow 2 t)).congr_deriv (by ring)
  have hf'' : ∀ t ∈ (Set.univ : Set ℝ),
      HasDerivAt (fun s : ℝ ↦ Real.exp s / (1 + Real.exp s) + 2 * s)
        (Real.exp t / (1 + Real.exp t) ^ 2 + 2) t := fun t _ ↦ by
    have h1 : 0 < 1 + Real.exp t := by positivity
    have hden : HasDerivAt (fun s : ℝ ↦ 1 + Real.exp s) (Real.exp t) t := by
      simpa using (Real.hasDerivAt_exp t).const_add 1
    have hq : HasDerivAt (fun s : ℝ ↦ Real.exp s / (1 + Real.exp s))
        (Real.exp t / (1 + Real.exp t) ^ 2) t :=
      ((Real.hasDerivAt_exp t).div hden h1.ne').congr_deriv (by field_simp [h1.ne']; ring)
    have hlin : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
      simpa using (hasDerivAt_id t).const_mul 2
    exact hq.add hlin
  have hf_c2 : ContDiff ℝ 2 f :=
    (contDiff_iff_contDiffAt.mpr fun t ↦
      (Real.contDiffAt_log.mpr (by positivity)).comp t
        (contDiff_const.add Real.contDiff_exp).contDiffAt).add (contDiff_id.pow 2)
  have hF_contDiff : ContDiff ℝ 2 F := by
    change ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ ∑ i : Fin 2, f (x i))
    exact ContDiff.sum fun i _ ↦
      (hf_c2.comp (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff :
        ContDiff ℝ 2 fun x : EuclideanSpace ℝ (Fin 2) ↦ f (x i))
  have hF_c2 : ContDiffOn ℝ 2 F Set.univ := hF_contDiff.contDiffOn
  have hPos : ∀ x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))), (hessianMatrix F x).PosDef :=
    fun x _ ↦ (exampleHD_additiveMarginal (d := 2) isOpen_univ hf' hf'' x (x := x)
      (fun _ ↦ trivial)).2.2.2 fun i ↦ by positivity
  have hbox_supp : P (boxClosed 0 1)ᶜ = 0 := unitCubeMeasure_compl_boxClosed_eq_zero 2
  have hmom : ∫⁻ ξ, ENNReal.ofReal ((max (‖ξ‖ ^ (2 * (1 + (1 : ℝ)))) |F ξ|) ^ ((2 : ℝ) / 2)) ∂P <
      ⊤ := by
    have hcont : Continuous (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
        (max (‖ξ‖ ^ (2 * (1 + (1 : ℝ)))) |F ξ|) ^ ((2 : ℝ) / 2)) :=
      (((continuous_norm.rpow_const fun _ ↦ Or.inr (by positivity)).max
        hF_contDiff.continuous.abs).rpow_const fun _ ↦ Or.inr (by positivity))
    obtain ⟨ξ₁, _, hmax⟩ := (isCompact_boxClosed (0 : EuclideanSpace ℝ (Fin 2)) 1).exists_isMaxOn
      ⟨0, fun _ ↦ ⟨le_rfl, by simp⟩⟩ hcont.continuousOn
    refine (lintegral_mono_ae ((ae_iff.mpr hbox_supp).mono fun ξ hξ ↦
      ENNReal.ofReal_le_ofReal (hmax hξ))).trans_lt ?_
    rw [lintegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top P _)
  have htend := tendsto_realBregmanOptQuantError_zadorBregman (by norm_num) zero_lt_two zero_lt_one
    ⟨0, trivial⟩ isOpen_univ convex_univ hF_c2 hPos P (by simp) hmom
    (Or.inl ⟨boxClosed 0 1, isCompact_boxClosed 0 1, Set.subset_univ _, hbox_supp⟩)
  refine ⟨Real.rpow_pos_of_pos ?_ _, htend⟩
  rw [realBregmanZadorConst_def]
  have hQ_pos : 0 < hypercubeConstant 2 (normSeminorm ℝ (EuclideanSpace ℝ (Fin 2))) 2 :=
    hypercubeConstant_pos (by norm_num) _ (fun _ h ↦ norm_eq_zero.mp h) zero_lt_two
  refine mul_pos (mul_pos (by positivity) hQ_pos) (Real.rpow_pos_of_pos ?_ _)
  have hrn : P.rnDeriv volume =ᵐ[volume]
      (box (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator 1 := rnDeriv_unitCubeMeasure_ae 2
  let d_r : ℝ := ((2 : ℕ) : ℝ)
  let g_int := fun ξ : EuclideanSpace ℝ (Fin 2) ↦
    ((hessianMatrix F ξ).det ^ ((2 : ℝ) / (2 * d_r)) * (P.rnDeriv volume ξ).toReal) ^
      (d_r / (d_r + 2))
  have hg_ae : g_int =ᵐ[volume] (box 0 1).indicator
      (fun ξ ↦ ((hessianMatrix F ξ).det ^ ((2 : ℝ) / (2 * d_r))) ^
        (d_r / (d_r + 2))) := hrn.mono fun ξ hξ ↦ by
    dsimp only [g_int]; rw [hξ]
    by_cases hm : ξ ∈ box 0 1
    · simp [hm]
    · simp [hm, Real.zero_rpow (by dsimp [d_r]; positivity : d_r / (d_r + 2) ≠ 0)]
  change 0 < ∫ ξ, g_int ξ
  rw [integral_congr_ae hg_ae, integral_indicator (measurableSet_box 0 1)]
  have hge1 : ∀ ξ ∈ box (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (1 : ℝ) ≤ ((hessianMatrix F ξ).det ^ ((2 : ℝ) / (2 * d_r))) ^
        (d_r / (d_r + 2)) := fun ξ _ ↦ by
    have hdet : 4 ≤ (hessianMatrix F ξ).det := by
      rw [(exampleHD_additiveMarginal (d := 2) isOpen_univ hf' hf'' ξ (x := ξ)
        (fun _ ↦ trivial)).2.2.1, Fin.prod_univ_two]
      have h0 : 0 ≤ Real.exp (ξ 0) / (1 + Real.exp (ξ 0)) ^ 2 := by positivity
      have h1 : 0 ≤ Real.exp (ξ 1) / (1 + Real.exp (ξ 1)) ^ 2 := by positivity
      nlinarith
    exact Real.one_le_rpow (Real.one_le_rpow (by linarith) (by dsimp [d_r]; positivity))
      (by dsimp [d_r]; positivity)
  have hint_on : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      ((hessianMatrix F ξ).det ^ ((2 : ℝ) / (2 * d_r))) ^ (d_r / (d_r + 2)))
      (box 0 1) volume := by
    have hcont : ContinuousOn (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
        ((hessianMatrix F ξ).det ^ ((2 : ℝ) / (2 * d_r))) ^ (d_r / (d_r + 2)))
        (boxClosed 0 1) :=
      (((Continuous.matrix_det continuous_id).comp_continuousOn
        ((continuousOn_hessianMatrix isOpen_univ hF_c2).mono (Set.subset_univ _))).rpow_const
          fun _ _ ↦ Or.inr (by positivity : (0 : ℝ) ≤ (2 : ℝ) / (2 * d_r))).rpow_const
            fun _ _ ↦ Or.inr (by positivity : (0 : ℝ) ≤ d_r / (d_r + 2))
    exact (hcont.integrableOn_compact (isCompact_boxClosed 0 1)).mono_set (box_subset_boxClosed 0 1)
  have hvol_pos : (0 : ℝ) < ∫ _ξ in box (0 : EuclideanSpace ℝ (Fin 2)) 1, (1 : ℝ) := by
    rw [setIntegral_const, Measure.real, volume_box 0 zero_le_one, one_pow, ENNReal.ofReal_one,
      ENNReal.toReal_one, one_smul]
    exact zero_lt_one
  exact hvol_pos.trans_le (setIntegral_mono_on
    (integrableOn_const (by
      rw [volume_box 0 zero_le_one, one_pow, ENNReal.ofReal_one]; exact ENNReal.one_lt_top.ne))
    hint_on (measurableSet_box 0 1) hge1)

/-- **Joint Non-Vacuity Witness (`Corollary 5.1`, `d = 2, r = 2`)**: the degenerate-Hessian convex
generator `F(x_0, x_1) = x_0^2` on `ℝ^2` fails `(hessianMatrix F 0).PosDef` (so `thm:ZadorBregman`
does not apply directly), yet satisfies `limsup_realBregmanOptQuantError_le_of_convex`
with `realBregmanZadorConst F (unitCubeMeasure 2) 2 = 0`. -/
theorem nonvacuity_cor_zadorBregman_convex_degenerate_d2 :
    let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (x 0) ^ 2
    let P : Measure (EuclideanSpace ℝ (Fin 2)) := unitCubeMeasure 2
    ¬ (hessianMatrix F 0).PosDef ∧
      realBregmanZadorConst F P 2 = 0 ∧
      Filter.limsup (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / (2 : ℝ)) *
        realBregmanOptQuantError F P Set.univ 2 n) atTop ≤ 0 := by
  intro F P
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (2 : ℝ) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight
      (WithLp.toLp 2 (Pi.single 0 (1 : ℝ)))
  have hF_c2 : ContDiffOn ℝ 2 F Set.univ :=
    ((contDiff_id.pow 2).comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).contDiffOn
  have hFconv : ConvexOn ℝ Set.univ F := ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
    dsimp only [F]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hdiff : (a * x 0 + b * y 0) ^ 2 - (a * (x 0) ^ 2 + b * (y 0) ^ 2) =
        -a * b * (x 0 - y 0) ^ 2 := by
      calc (a * x 0 + b * y 0) ^ 2 - (a * (x 0) ^ 2 + b * (y 0) ^ 2)
        _ = (a * x 0 + b * y 0) ^ 2 - (a + b) * (a * (x 0) ^ 2 + b * (y 0) ^ 2) := by
          rw [hab, one_mul]
        _ = -a * b * (x 0 - y 0) ^ 2 := by ring
    nlinarith [mul_nonneg ha hb, sq_nonneg (x 0 - y 0)]⟩
  have hgrad : ∀ x : EuclideanSpace ℝ (Fin 2), gradient F x = L x := fun x ↦ by
    have hg : HasGradientAt F (L x) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      have hd := (hasDerivAt_pow 2 (x 0)).hasFDerivAt.comp x
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
      refine (hd : HasFDerivAt F _ x).congr_fderiv ?_
      ext v
      rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
      simp [L, mul_comm]
    exact hg.gradient
  have hhop : ∀ x, hessianOp F x = L := fun x ↦ by
    rw [hessianOp_def, show gradient F = ⇑L from funext hgrad]
    exact L.hasFDerivAt.fderiv
  have hdet0 : ∀ x, (hessianMatrix F x).det = 0 := fun x ↦ by
    have hv : hessianOp F x (WithLp.toLp 2 (Pi.single 1 (1 : ℝ))) = 0 := by
      rw [hhop x]; ext i; fin_cases i <;> simp [L]
    have hmul0 : (hessianMatrix F x).mulVec (Pi.single 1 (1 : ℝ)) = 0 := by
      ext i
      change ((hessianMatrix F x).toEuclideanLin (WithLp.toLp 2 (Pi.single 1 (1 : ℝ)))) i = 0
      rw [toEuclideanLin_hessianMatrix, ContinuousLinearMap.coe_coe, hv]; rfl
    exact Matrix.det_eq_zero_of_column_eq_zero 1 fun i ↦ by
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congrFun hmul0 i
  have hnot_pos : ¬ (hessianMatrix F 0).PosDef := fun hp ↦ (hdet0 0) ▸ hp.det_pos.ne' <| rfl
  have hZ0 : realBregmanZadorConst F P 2 = 0 := by
    rw [realBregmanZadorConst_def]
    have hd_ne1 : (2 : ℝ) / (2 * ((2 : ℕ) : ℝ)) ≠ 0 := by positivity
    have hd_ne2 : ((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) + 2) ≠ 0 := by positivity
    have hd_ne3 : (((2 : ℕ) : ℝ) + 2) / ((2 : ℕ) : ℝ) ≠ 0 := by positivity
    simp_rw [hdet0, Real.zero_rpow hd_ne1, zero_mul, Real.zero_rpow hd_ne2, integral_zero,
      Real.zero_rpow hd_ne3, mul_zero]
  have hmom : ∫⁻ ξ, ‖ξ‖ₑ ^ ((2 : ℝ) + 1) ∂P < ⊤ := unitCubeMeasure_moment_lt_top 2
  have hcor := limsup_realBregmanOptQuantError_le_of_convex (by norm_num) zero_lt_two zero_lt_one
    ⟨0, trivial⟩ isOpen_univ convex_univ hF_c2 hFconv (M := ‖L‖) (fun x _ ↦ by rw [hhop x])
    P (by simp) hmom
  rw [hZ0, Real.zero_rpow (by positivity)] at hcor
  exact ⟨hnot_pos, hZ0, hcor⟩

/-- **Joint Non-Vacuity Witness (`thm:ZadorFields`, `d = 2, r = 2`)**: the non-constant continuous
matrix field `S(x) = (1 + (1 + ‖x‖^2)⁻¹) • 1` on `U = ℝ^2` with `P = unitCubeMeasure 2` satisfies
uniform lower ellipticity (hence `matrixFieldEscapeControl_of_elliptic`) and all hypotheses of
`tendsto_realMatrixFieldOptQuantError_zadorFields` with strictly positive limit. -/
theorem nonvacuity_thm_zadorFields_d2 :
    let S : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
      fun x ↦ (1 + (1 + ‖x‖ ^ 2)⁻¹) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let P : Measure (EuclideanSpace ℝ (Fin 2)) := unitCubeMeasure 2
    0 < realMatrixFieldZadorConst S P 2 ^ (1 / (2 : ℝ)) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / (2 : ℝ)) *
        realMatrixFieldOptQuantError S P Set.univ 2 n)
        atTop (𝓝 (realMatrixFieldZadorConst S P 2 ^ (1 / (2 : ℝ)))) := by
  intro S P
  have hc_pos : ∀ x : EuclideanSpace ℝ (Fin 2), 1 ≤ 1 + (1 + ‖x‖ ^ 2)⁻¹ := fun x ↦
    le_add_of_nonneg_right (by positivity)
  have hS_cont : Continuous S :=
    ((continuous_const (y := (1 : ℝ))).add
      (((continuous_const (y := (1 : ℝ))).add (continuous_norm.pow 2)).inv₀
        fun x ↦ ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg ‖x‖)))).smul
          continuous_const
  have hPos : ∀ x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))), (S x).PosDef := fun x _ ↦
    Matrix.PosDef.one.smul (lt_of_lt_of_le zero_lt_one (hc_pos x))
  have hellip : ∀ x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))),
      ∀ v : EuclideanSpace ℝ (Fin 2), 1 * ‖v‖ ^ 2 ≤ ⟪v, (S x).toEuclideanLin v⟫_ℝ :=
    fun x _ v ↦ by
      dsimp only [S]
      rw [map_smul, show (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin = LinearMap.id by simp,
        LinearMap.smul_apply, LinearMap.id_apply, real_inner_smul_right, real_inner_self_eq_norm_sq]
      exact mul_le_mul_of_nonneg_right (hc_pos x) (sq_nonneg ‖v‖)
  have hbox_supp : P (boxClosed 0 1)ᶜ = 0 := unitCubeMeasure_compl_boxClosed_eq_zero 2
  have htend := tendsto_realMatrixFieldOptQuantError_zadorFields (by norm_num) zero_lt_two
    zero_lt_one ⟨0, trivial⟩ isOpen_univ convex_univ hS_cont.continuousOn hPos
    (matrixFieldEscapeControl_of_elliptic isOpen_univ zero_lt_one hellip)
    P (by simp) (unitCubeMeasure_moment_lt_top 2)
    (Or.inl ⟨boxClosed 0 1, isCompact_boxClosed 0 1, Set.subset_univ _, hbox_supp⟩)
  refine ⟨Real.rpow_pos_of_pos ?_ _, htend⟩
  rw [realMatrixFieldZadorConst_def]
  have hQ_pos : 0 < hypercubeConstant 2 (normSeminorm ℝ (EuclideanSpace ℝ (Fin 2))) 2 :=
    hypercubeConstant_pos (by norm_num) _ (fun _ h ↦ norm_eq_zero.mp h) zero_lt_two
  refine mul_pos hQ_pos (Real.rpow_pos_of_pos ?_ _)
  have hrn : P.rnDeriv volume =ᵐ[volume]
      (box (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator 1 := rnDeriv_unitCubeMeasure_ae 2
  let d_r : ℝ := ((2 : ℕ) : ℝ)
  let g_int := fun ξ : EuclideanSpace ℝ (Fin 2) ↦
    ((S ξ).det ^ ((2 : ℝ) / (2 * d_r)) * (P.rnDeriv volume ξ).toReal) ^
      (d_r / (d_r + 2))
  have hg_ae : g_int =ᵐ[volume] (box 0 1).indicator
      (fun ξ ↦ ((S ξ).det ^ ((2 : ℝ) / (2 * d_r))) ^
        (d_r / (d_r + 2))) := hrn.mono fun ξ hξ ↦ by
    dsimp only [g_int]; rw [hξ]
    by_cases hm : ξ ∈ box 0 1
    · simp [hm]
    · simp [hm, Real.zero_rpow (by dsimp [d_r]; positivity : d_r / (d_r + 2) ≠ 0)]
  change 0 < ∫ ξ, g_int ξ
  rw [integral_congr_ae hg_ae, integral_indicator (measurableSet_box 0 1)]
  have hge1 : ∀ ξ ∈ box (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (1 : ℝ) ≤ ((S ξ).det ^ ((2 : ℝ) / (2 * d_r))) ^
        (d_r / (d_r + 2)) := fun ξ _ ↦ by
    have hdet : 1 ≤ (S ξ).det := by
      dsimp only [S]
      rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
      nlinarith [hc_pos ξ]
    exact Real.one_le_rpow (Real.one_le_rpow hdet (by dsimp [d_r]; positivity))
      (by dsimp [d_r]; positivity)
  have hint_on : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      ((S ξ).det ^ ((2 : ℝ) / (2 * d_r))) ^ (d_r / (d_r + 2)))
      (box 0 1) volume := by
    have hcont : Continuous (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
        ((S ξ).det ^ ((2 : ℝ) / (2 * d_r))) ^ (d_r / (d_r + 2))) :=
      ((Continuous.matrix_det hS_cont).rpow_const
        fun _ ↦ Or.inr (by dsimp [d_r]; positivity)).rpow_const
          fun _ ↦ Or.inr (by dsimp [d_r]; positivity)
    exact (hcont.continuousOn.integrableOn_compact (isCompact_boxClosed 0 1)).mono_set
      (box_subset_boxClosed 0 1)
  have hvol_pos : (0 : ℝ) < ∫ _ξ in box (0 : EuclideanSpace ℝ (Fin 2)) 1, (1 : ℝ) := by
    rw [setIntegral_const, Measure.real, volume_box 0 zero_le_one, one_pow, ENNReal.ofReal_one,
      ENNReal.toReal_one, one_smul]
    exact zero_lt_one
  exact hvol_pos.trans_le (setIntegral_mono_on
    (integrableOn_const (by
      rw [volume_box 0 zero_le_one, one_pow, ENNReal.ofReal_one]; exact ENNReal.one_lt_top.ne))
    hint_on (measurableSet_box 0 1) hge1)

/-- **Non-Uniformly Elliptic Witness (`thm:ZadorFields`, `d = 2, r = 2`)**: the decaying matrix
field `S(x) = (1 + ‖x‖^2)⁻¹ • 1` on `U = ℝ^2` with `P = unitCubeMeasure 2` is NOT uniformly lower
elliptic (`λ_min(S(x)) → 0` as `‖x‖ → ∞`), yet satisfies the minimal boundary/infinity escape
control `hesc` and all hypotheses of `tendsto_realMatrixFieldOptQuantError_zadorFields` with
strictly positive limit. -/
theorem nonvacuity_thm_zadorFields_decaying_ellipticity_d2 :
    let S : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
      fun x ↦ (1 + ‖x‖ ^ 2)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let P : Measure (EuclideanSpace ℝ (Fin 2)) := unitCubeMeasure 2
    ¬ (∃ c_ell : ℝ, 0 < c_ell ∧ ∀ x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))),
        ∀ v : EuclideanSpace ℝ (Fin 2), c_ell * ‖v‖ ^ 2 ≤ ⟪v, (S x).toEuclideanLin v⟫_ℝ) ∧
      0 < realMatrixFieldZadorConst S P 2 ^ (1 / (2 : ℝ)) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / (2 : ℝ)) *
        realMatrixFieldOptQuantError S P Set.univ 2 n)
        atTop (𝓝 (realMatrixFieldZadorConst S P 2 ^ (1 / (2 : ℝ)))) := by
  intro S P
  have hS_pos : ∀ x : EuclideanSpace ℝ (Fin 2), 0 < 1 + ‖x‖ ^ 2 := fun x ↦ by positivity
  have hS_cont : Continuous S :=
    (((continuous_const (y := (1 : ℝ))).add (continuous_norm.pow 2)).inv₀
      fun x ↦ (hS_pos x).ne').smul continuous_const
  have hPos : ∀ x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))), (S x).PosDef := fun x _ ↦
    Matrix.PosDef.one.smul (inv_pos.mpr (hS_pos x))
  have hnot_ell : ¬ (∃ c_ell : ℝ, 0 < c_ell ∧
      ∀ x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))),
        ∀ v : EuclideanSpace ℝ (Fin 2), c_ell * ‖v‖ ^ 2 ≤ ⟪v, (S x).toEuclideanLin v⟫_ℝ) := by
    rintro ⟨c_ell, hc_ell, hell⟩
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (Pi.single 0 (1 : ℝ))
    have hv : ‖v‖ = 1 := by simp [v]
    obtain ⟨k, hk⟩ := exists_nat_gt c_ell⁻¹
    have hk_pos : (0 : ℝ) < (k : ℝ) := (inv_pos.mpr hc_ell).trans hk
    let x : EuclideanSpace ℝ (Fin 2) := (k : ℝ) • v
    have hle := hell x trivial v
    dsimp only [S] at hle
    rw [map_smul, show (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin = LinearMap.id by simp,
      LinearMap.smul_apply, LinearMap.id_apply, real_inner_smul_right, real_inner_self_eq_norm_sq,
      hv, one_pow, mul_one, norm_smul, Real.norm_eq_abs, abs_of_pos hk_pos, hv, mul_one] at hle
    simp only [mul_one] at hle
    have hinv : (1 + (k : ℝ) ^ 2)⁻¹ < c_ell := by
      have hlt : c_ell⁻¹ < 1 + (k : ℝ) ^ 2 := by nlinarith [sq_nonneg ((k : ℝ) - 1)]
      exact (inv_lt_comm₀ hc_ell (by positivity)).mp hlt
    linarith
  have hesc : ∀ K : Set (EuclideanSpace ℝ (Fin 2)), IsCompact K → K ⊆ Set.univ →
      ∃ K' : Set (EuclideanSpace ℝ (Fin 2)), IsCompact K' ∧ K' ⊆ Set.univ ∧
        ∃ c : ℝ, 0 < c ∧ ∀ ξ ∈ K, ∀ x ∈ (Set.univ : Set _) \ K', c ≤ matrixFieldCost S ξ x := by
    intro K hKcomp _
    obtain ⟨R, hR⟩ := hKcomp.isBounded.subset_closedBall 0
    let R₀ : ℝ := max R 0
    have hR₀ : 0 ≤ R₀ := le_max_right R 0
    refine ⟨Metric.closedBall 0 (2 * R₀ + 1), isCompact_closedBall 0 _, Set.subset_univ _,
      1 / 8, by norm_num, fun ξ hξ x hx ↦ ?_⟩
    have hξ_le : ‖ξ‖ ≤ R₀ := by
      have := hR hξ; rw [Metric.mem_closedBall, dist_zero_right] at this
      exact this.trans (le_max_left R 0)
    have hx_gt : 2 * R₀ + 1 < ‖x‖ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hx.2
    have h1_le_x : 1 ≤ ‖x‖ := by linarith
    have hx_sq_ge : 1 + ‖x‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 := by nlinarith
    have hdiff_ge : ‖x‖ / 2 ≤ ‖ξ - x‖ := by
      have htri : ‖x‖ - ‖ξ‖ ≤ ‖ξ - x‖ := by
        rw [norm_sub_rev]; exact norm_sub_norm_le x ξ
      linarith
    have hdiff_sq : ‖x‖ ^ 2 / 4 ≤ ‖ξ - x‖ ^ 2 := by nlinarith
    rw [matrixFieldCost_def]; dsimp only [S]
    rw [map_smul, show (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin = LinearMap.id by simp,
      LinearMap.smul_apply, LinearMap.id_apply, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hden : (2 * ‖x‖ ^ 2)⁻¹ ≤ (1 + ‖x‖ ^ 2)⁻¹ := inv_anti₀ (hS_pos x) hx_sq_ge
    calc (1 / 8 : ℝ)
      _ = (2 * ‖x‖ ^ 2)⁻¹ * (‖x‖ ^ 2 / 4) := by
          field_simp [(by linarith : ‖x‖ ≠ 0)]; norm_num
      _ ≤ (1 + ‖x‖ ^ 2)⁻¹ * ‖ξ - x‖ ^ 2 :=
          mul_le_mul hden hdiff_sq (by positivity) (by positivity)
  have hbox_supp : P (boxClosed 0 1)ᶜ = 0 := unitCubeMeasure_compl_boxClosed_eq_zero 2
  have htend := tendsto_realMatrixFieldOptQuantError_zadorFields (by norm_num) zero_lt_two
    zero_lt_one ⟨0, trivial⟩ isOpen_univ convex_univ hS_cont.continuousOn hPos hesc
    P (by simp) (unitCubeMeasure_moment_lt_top 2)
    (Or.inl ⟨boxClosed 0 1, isCompact_boxClosed 0 1, Set.subset_univ _, hbox_supp⟩)
  refine ⟨hnot_ell, Real.rpow_pos_of_pos ?_ _, htend⟩
  rw [realMatrixFieldZadorConst_def]
  have hQ_pos : 0 < hypercubeConstant 2 (normSeminorm ℝ (EuclideanSpace ℝ (Fin 2))) 2 :=
    hypercubeConstant_pos (by norm_num) _ (fun _ h ↦ norm_eq_zero.mp h) zero_lt_two
  refine mul_pos hQ_pos (Real.rpow_pos_of_pos ?_ _)
  have hrn : P.rnDeriv volume =ᵐ[volume]
      (box (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator 1 := rnDeriv_unitCubeMeasure_ae 2
  let d_r : ℝ := ((2 : ℕ) : ℝ)
  let p : ℝ := d_r / (d_r + 2)
  have hp : 0 < p := by dsimp [p, d_r]; positivity
  let g_int := fun ξ : EuclideanSpace ℝ (Fin 2) ↦
    ((S ξ).det ^ ((2 : ℝ) / (2 * d_r)) * (P.rnDeriv volume ξ).toReal) ^ p
  have hg_ae : g_int =ᵐ[volume] (box 0 1).indicator
      (fun ξ ↦ ((S ξ).det ^ ((2 : ℝ) / (2 * d_r))) ^ p) := hrn.mono fun ξ hξ ↦ by
    dsimp only [g_int]; rw [hξ]
    by_cases hm : ξ ∈ box 0 1
    · simp [hm]
    · simp [hm, Real.zero_rpow hp.ne']
  change 0 < ∫ ξ, g_int ξ
  rw [integral_congr_ae hg_ae, integral_indicator (measurableSet_box 0 1)]
  have hge : ∀ ξ ∈ box (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (1 / 9 : ℝ) ^ p ≤ ((S ξ).det ^ ((2 : ℝ) / (2 * d_r))) ^ p := fun ξ hξ ↦ by
    have hnorm_sq : ‖ξ‖ ^ 2 ≤ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have h0 : (ξ 0) ^ 2 ≤ 1 := by
        have h := hξ 0; simp only [PiLp.zero_apply, zero_add, Set.mem_Ico] at h
        nlinarith [h.1, h.2]
      have h1 : (ξ 1) ^ 2 ≤ 1 := by
        have h := hξ 1; simp only [PiLp.zero_apply, zero_add, Set.mem_Ico] at h
        nlinarith [h.1, h.2]
      rw [Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      linarith
    have hdet : (1 / 9 : ℝ) ≤ (S ξ).det := by
      dsimp only [S]
      rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
      have hinv : (1 / 3 : ℝ) ≤ (1 + ‖ξ‖ ^ 2)⁻¹ :=
        (show (1 / 3 : ℝ) = 3⁻¹ by norm_num) ▸ inv_anti₀ (hS_pos ξ) (by linarith)
      nlinarith
    have hd2 : (2 : ℝ) / (2 * d_r) = 1 / 2 := by dsimp [d_r]; norm_num
    have hsq_ge : (1 / 9 : ℝ) ≤ (S ξ).det ^ ((2 : ℝ) / (2 * d_r)) := by
      have h13 : (1 / 9 : ℝ) ≤ (1 / 3 : ℝ) := by norm_num
      have h_rpow := Real.rpow_le_rpow (by norm_num) hdet (by positivity : (0 : ℝ) ≤ 1 / 2)
      rw [show (1 / 9 : ℝ) ^ (1 / 2 : ℝ) = 1 / 3 by
        rw [← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num), Real.sqrt_one,
          show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h_rpow
      rw [hd2]
      exact h13.trans h_rpow
    exact Real.rpow_le_rpow (by norm_num) hsq_ge hp.le
  have hint_on : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      ((S ξ).det ^ ((2 : ℝ) / (2 * d_r))) ^ p) (box 0 1) volume := by
    have hcont : Continuous (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
        ((S ξ).det ^ ((2 : ℝ) / (2 * d_r))) ^ p) :=
      ((Continuous.matrix_det hS_cont).rpow_const
        fun _ ↦ Or.inr (by dsimp [d_r]; positivity)).rpow_const fun _ ↦ Or.inr hp.le
    exact (hcont.continuousOn.integrableOn_compact (isCompact_boxClosed 0 1)).mono_set
      (box_subset_boxClosed 0 1)
  have hvol_pos : (0 : ℝ) < ∫ _ξ in box (0 : EuclideanSpace ℝ (Fin 2)) 1, (1 / 9 : ℝ) ^ p := by
    rw [setIntegral_const, Measure.real, volume_box 0 zero_le_one, one_pow, ENNReal.ofReal_one,
      ENNReal.toReal_one, one_smul]
    positivity
  exact hvol_pos.trans_le (setIntegral_mono_on
    (integrableOn_const (by
      rw [volume_box 0 zero_le_one, one_pow, ENNReal.ofReal_one]; exact ENNReal.one_lt_top.ne))
    hint_on (measurableSet_box 0 1) hge)

end NonVacuityWitnesses

end Papers.arxiv_2604_02354

end
