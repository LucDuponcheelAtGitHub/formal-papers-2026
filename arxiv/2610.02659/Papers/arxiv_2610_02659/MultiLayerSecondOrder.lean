module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Piaseczny, Md Kamran Chowdhury
   Shisher, Shiqiang Wang, Christopher G. Brinton, "Distributed Learning with Selective State
   Space Models: Architecture-Aware Convergence Analysis", arXiv:2610.02659 (v2),
   https://arxiv.org/abs/2610.02659v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_02659.Defs
public import Papers.arxiv_2610_02659.MultiLayerEnvelopes

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Calculus.FDeriv.Pi.Lp
import TauCeti.Analysis.Calculus.Gradient

/-!
# Multi-Layer Selective SSM Second-Order Sensitivity and Sequence-Loss Hessian Bounds

Pointwise first- and second-order Fréchet derivative bounds along depth-`Q` selective SSM
trajectories (`Θ_m` and `Ω_m`), gradient continuity of `multiLayerSeqLoss`, and the sequence-loss
Hessian operator-norm bound `‖fderiv ℝ (∇ 𝓛^{S,(Q)}(·; ξ)) W‖ ≤ L_{SSM,R_Q}^{(Q)}`
(`arXiv:2610.02659v2`, `appendix.tex` lines 1862–2099), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_02659.continuous_grad_multiLayerSeqLoss`: continuity of the multi-layer
  sequence-loss gradient map `W ↦ ∇_W 𝓛^{S,(Q)}(W; ξ)`.
- `Papers.arxiv_2610_02659.norm_fderiv_grad_multiLayerSeqLoss_le`: sequence-length-independent
  operator-norm bound on the Hessian of `multiLayerSeqLoss` at stable parameters.

## Source correspondence

Formalizes `arXiv:2610.02659v2`, `appendix.tex` lines 1828–2100.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2610_02659
open ContinuousLinearMap
open scoped ENNReal Gradient Matrix Matrix.Norms.Elementwise RealInnerProductSpace Topology

/-! ### Multi-Layer First- and Second-Order Sensitivity and Sequence-Loss Hessian Bounds -/

section SecondOrder
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {Q N D : ℕ} {M_Delta M_B M_C M_A L_x γ δ : Fin Q → ℝ} {L_ell H_ell : ℝ}
  {Z : Set (SeqPair D)}
private def mlFderiv2 (Φ : E → F) (W U V : E) : F := fderiv ℝ (fun Z ↦ fderiv ℝ Φ Z U) W V
private theorem c2Diff {Φ : E → F} (hΦ : ContDiff ℝ 2 Φ) (W : E) : DifferentiableAt ℝ Φ W :=
  hΦ.differentiable (by decide) W
private theorem diffF2 {Φ : E → F} (hΦ : ContDiff ℝ 2 Φ) (W U : E) :
    DifferentiableAt ℝ (fun Z ↦ fderiv ℝ Φ Z U) W :=
  ((ContinuousLinearMap.apply ℝ F U).contDiff.comp
    (hΦ.fderiv_right (m := 1) (by decide))).differentiable one_ne_zero W
private theorem fderiv_mat {m n : Type*} [Finite m] [Finite n] {Φ : E → Matrix m n ℝ} {z : E}
    (hΦ : DifferentiableAt ℝ Φ z) (u : E) (i : m) (j : n) :
    fderiv ℝ Φ z u i j = fderiv ℝ (fun z' ↦ Φ z' i j) z u := by
  cases nonempty_fintype m; cases nonempty_fintype n
  rw [(hasFDerivAt_pi'.mp (hasFDerivAt_pi'.mp hΦ.hasFDerivAt i) j).fderiv]; rfl
private def deriv2At (W U V : E) (f : E → ℝ) (dU dV dUV : ℝ) : Prop :=
  ContDiff ℝ 2 f ∧ fderiv ℝ f W U = dU ∧ fderiv ℝ f W V = dV ∧ mlFderiv2 f W U V = dUV
private theorem deriv2At_mk {W U V : E} {f : E → ℝ} (df : E → E → ℝ) {dU dV dUV : ℝ}
    (hc : ContDiff ℝ 2 f) (h1 : ∀ Z P, fderiv ℝ f Z P = df Z P) (hu : df W U = dU)
    (hv : df W V = dV) (h2 : fderiv ℝ (fun Z ↦ df Z U) W V = dUV) : deriv2At W U V f dU dV dUV :=
  ⟨hc, (h1 W U).trans hu, (h1 W V).trans hv, by simp_rw [mlFderiv2, h1 _ U]; exact h2⟩
private theorem deriv2At_const (W U V : E) (c : ℝ) : deriv2At W U V (fun _ ↦ c) 0 0 0 :=
  deriv2At_mk (fun _ _ ↦ 0) contDiff_const (fun _ _ ↦ by simp) rfl rfl (by simp)
private theorem deriv2At_layer_coord (W U V : MultiLayerSSMWeights Q N D) (q : Fin Q)
    (idx : SSMBlockIdx N D) :
    deriv2At W U V (fun Z ↦ (Z.ofLp q).ofLp idx) ((U.ofLp q).ofLp idx) ((V.ofLp q).ofLp idx) 0 := by
  have hc1 : ContDiff ℝ 2 (fun Z : MultiLayerSSMWeights Q N D ↦ Z.ofLp q) :=
    contDiff_piLp_apply (E := fun _ : Fin Q ↦ SSMWeights N D) 2
  have hc : ContDiff ℝ 2 (fun Z : MultiLayerSSMWeights Q N D ↦ (Z.ofLp q).ofLp idx) :=
    (contDiff_piLp_apply (E := fun _ : SSMBlockIdx N D ↦ ℝ) 2).comp hc1
  refine deriv2At_mk (fun _ P ↦ (P.ofLp q).ofLp idx) hc (fun Z P ↦ ?_) rfl rfl (by simp)
  have h1 : DifferentiableAt ℝ (fun Z' : MultiLayerSSMWeights Q N D ↦ Z'.ofLp q) Z := c2Diff hc1 Z
  have h2 : fderiv ℝ (fun Z' : MultiLayerSSMWeights Q N D ↦ Z'.ofLp q) Z P = P.ofLp q := by
    simpa using (differentiableAt_id :
      DifferentiableAt ℝ (fun Z' : MultiLayerSSMWeights Q N D ↦ Z') Z).fderiv_piLp_apply q P
  simpa [h2] using h1.fderiv_piLp_apply idx P
private theorem deriv2At_add {W U V : E} {f g : E → ℝ} {dfU dfV dfUV dgU dgV dgUV : ℝ}
    (hf : deriv2At W U V f dfU dfV dfUV) (hg : deriv2At W U V g dgU dgV dgUV) :
    deriv2At W U V (fun Z ↦ f Z + g Z) (dfU + dgU) (dfV + dgV) (dfUV + dgUV) :=
  deriv2At_mk (fun Z P ↦ fderiv ℝ f Z P + fderiv ℝ g Z P) (hf.1.add hg.1)
    (fun Z P ↦ by rw [fderiv_fun_add (c2Diff hf.1 Z) (c2Diff hg.1 Z), add_apply])
    (by rw [hf.2.1, hg.2.1]) (by rw [hf.2.2.1, hg.2.2.1]) (by
      rw [fderiv_fun_add (diffF2 hf.1 W U) (diffF2 hg.1 W U), add_apply]
      exact congrArg₂ (· + ·) hf.2.2.2 hg.2.2.2)
private theorem deriv2At_mul {W U V : E} {f g : E → ℝ} {dfU dfV dfUV dgU dgV dgUV : ℝ}
    (hf : deriv2At W U V f dfU dfV dfUV) (hg : deriv2At W U V g dgU dgV dgUV) :
    deriv2At W U V (fun Z ↦ f Z * g Z) (dfU * g W + f W * dgU) (dfV * g W + f W * dgV)
      (dfUV * g W + dfU * dgV + dfV * dgU + f W * dgUV) := by
  have hdf := diffF2 hf.1 W U; have hfW := c2Diff hf.1 W
  have hdg := diffF2 hg.1 W U; have hgW := c2Diff hg.1 W
  exact deriv2At_mk (fun Z P ↦ fderiv ℝ f Z P * g Z + f Z * fderiv ℝ g Z P) (hf.1.mul hg.1)
    (fun Z P ↦ by rw [fderiv_fun_mul (c2Diff hf.1 Z) (c2Diff hg.1 Z)]; simp [smul_eq_mul]; ring)
    (by rw [hf.2.1, hg.2.1]) (by rw [hf.2.2.1, hg.2.2.1]) (by
      rw [fderiv_fun_add (hdf.fun_mul hgW) (hfW.fun_mul hdg), add_apply, fderiv_fun_mul hdf hgW,
        fderiv_fun_mul hfW hdg]; simp only [add_apply, smul_apply, smul_eq_mul]
      rw [show fderiv ℝ (fun Z ↦ fderiv ℝ f Z U) W V = dfUV from hf.2.2.2,
        show fderiv ℝ (fun Z ↦ fderiv ℝ g Z U) W V = dgUV from hg.2.2.2,
        hf.2.1, hf.2.2.1, hg.2.1, hg.2.2.1]; ring)
private theorem deriv2At_sum {ι : Type*} {W U V : E} (s : Finset ι) {f : ι → E → ℝ}
    {dfU dfV dfUV : ι → ℝ} (hf : ∀ i ∈ s, deriv2At W U V (f i) (dfU i) (dfV i) (dfUV i)) :
    deriv2At W U V (fun Z ↦ ∑ i ∈ s, f i Z) (∑ i ∈ s, dfU i) (∑ i ∈ s, dfV i) (∑ i ∈ s, dfUV i) :=
  deriv2At_mk (fun Z P ↦ ∑ i ∈ s, fderiv ℝ (f i) Z P) (ContDiff.sum fun i hi ↦ (hf i hi).1)
    (fun Z P ↦ by rw [fderiv_fun_sum fun i hi ↦ c2Diff (hf i hi).1 Z, sum_apply])
    (Finset.sum_congr rfl fun i hi ↦ (hf i hi).2.1)
    (Finset.sum_congr rfl fun i hi ↦ (hf i hi).2.2.1) (by
      rw [fderiv_fun_sum fun i hi ↦ diffF2 (hf i hi).1 W U, sum_apply]
      exact Finset.sum_congr rfl fun i hi ↦ (hf i hi).2.2.2)
private theorem deriv2At_comp {W U V : E} {ϕ ϕ' : ℝ → ℝ} {d2ϕ dfU dfV dfUV : ℝ} {f : E → ℝ}
    (hϕ : ContDiff ℝ 2 ϕ) (hϕ1 : ∀ x, HasDerivAt ϕ (ϕ' x) x) (hϕ2 : HasDerivAt ϕ' d2ϕ (f W))
    (hf : deriv2At W U V f dfU dfV dfUV) :
    deriv2At W U V (fun Z ↦ ϕ (f Z)) (ϕ' (f W) * dfU) (ϕ' (f W) * dfV)
      (d2ϕ * dfV * dfU + ϕ' (f W) * dfUV) := by
  have hd1 := hϕ2.comp_hasFDerivAt W (c2Diff hf.1 W).hasFDerivAt
  exact deriv2At_mk (fun Z P ↦ ϕ' (f Z) * fderiv ℝ f Z P) (hϕ.comp hf.1)
    (fun Z P ↦ by change fderiv ℝ (ϕ ∘ f) Z P = _; rw [((hϕ1 (f Z)).comp_hasFDerivAt Z
      (c2Diff hf.1 Z).hasFDerivAt).fderiv, smul_apply, smul_eq_mul]) (by rw [hf.2.1])
    (by rw [hf.2.2.1]) (by
      change fderiv ℝ (fun Z ↦ (ϕ' ∘ f) Z * fderiv ℝ f Z U) W V = _
      rw [fderiv_fun_mul hd1.differentiableAt (diffF2 hf.1 W U), hd1.fderiv]
      simp only [Function.comp_apply, add_apply, smul_apply, smul_eq_mul]
      rw [show fderiv ℝ (fun Z ↦ fderiv ℝ f Z U) W V = dfUV from hf.2.2.2, hf.2.1, hf.2.2.1]; ring)
private theorem deriv2At_piLp {m : ℕ} (W U V : MultiLayerSSMWeights Q N D)
    {f : MultiLayerSSMWeights Q N D → EuclideanSpace ℝ (Fin m)} (hf : ContDiff ℝ 2 f)
    (i : Fin m) : deriv2At W U V (fun Z ↦ (f Z).ofLp i) ((fderiv ℝ f W U).ofLp i)
      ((fderiv ℝ f W V).ofLp i) ((mlFderiv2 f W U V).ofLp i) :=
  deriv2At_mk (fun Z P ↦ (fderiv ℝ f Z P).ofLp i) ((contDiff_piLp_apply 2 (i := i)).comp hf)
    (fun Z P ↦ (c2Diff hf Z).fderiv_piLp_apply i P) rfl rfl ((diffF2 hf W U).fderiv_piLp_apply i V)
private theorem deriv2At_mat {m n : ℕ} (W U V : MultiLayerSSMWeights Q N D)
    {f : MultiLayerSSMWeights Q N D → Matrix (Fin m) (Fin n) ℝ} (hf : ContDiff ℝ 2 f)
    (i : Fin m) (j : Fin n) : deriv2At W U V (fun Z ↦ f Z i j) (fderiv ℝ f W U i j)
      (fderiv ℝ f W V i j) (mlFderiv2 f W U V i j) :=
  deriv2At_mk (fun Z P ↦ fderiv ℝ f Z P i j) (contDiff_pi.mp (contDiff_pi.mp hf i) j)
    (fun Z P ↦ (fderiv_mat (c2Diff hf Z) P i j).symm) rfl rfl
    (fderiv_mat (diffF2 hf W U) V i j).symm
private theorem deriv2At_rect_var {m n : ℕ} (proj : SSMWeights N D → Matrix (Fin m) (Fin n) ℝ)
    (idx : Fin m → Fin n → SSMBlockIdx N D) (hidx : ∀ Z i j, proj Z i j = Z.ofLp (idx i j))
    (q : Fin Q) (W U V : MultiLayerSSMWeights Q N D)
    {x : MultiLayerSSMWeights Q N D → EuclideanSpace ℝ (Fin n)} (hx : ContDiff ℝ 2 x) (i : Fin m) :
    deriv2At W U V (fun Z ↦ (Matrix.toEuclideanRectCLM (proj (Z.ofLp q)) (x Z)).ofLp i)
      ((Matrix.toEuclideanRectCLM (proj (U.ofLp q)) (x W)).ofLp i +
        (Matrix.toEuclideanRectCLM (proj (W.ofLp q)) (fderiv ℝ x W U)).ofLp i)
      ((Matrix.toEuclideanRectCLM (proj (V.ofLp q)) (x W)).ofLp i +
        (Matrix.toEuclideanRectCLM (proj (W.ofLp q)) (fderiv ℝ x W V)).ofLp i)
      ((Matrix.toEuclideanRectCLM (proj (U.ofLp q)) (fderiv ℝ x W V)).ofLp i +
        (Matrix.toEuclideanRectCLM (proj (V.ofLp q)) (fderiv ℝ x W U)).ofLp i +
        (Matrix.toEuclideanRectCLM (proj (W.ofLp q)) (mlFderiv2 x W U V)).ofLp i) := by
  have hmv : ∀ (A : SSMWeights N D) (v : EuclideanSpace ℝ (Fin n)),
      (Matrix.toEuclideanRectCLM (proj A) v).ofLp i =
        ∑ j : Fin n, (A.ofLp (idx i j)) * v.ofLp j := fun A v ↦ by
    change (proj A *ᵥ v.ofLp) i = _; simp [Matrix.mulVec, dotProduct, hidx A i]
  have h := deriv2At_sum Finset.univ fun j _ ↦
    deriv2At_mul (deriv2At_layer_coord W U V q (idx i j)) (deriv2At_piLp W U V hx j)
  simp_rw [fun Z ↦ hmv (Z.ofLp q) (x Z), hmv]
  refine ⟨h.1, h.2.1.trans ?_, h.2.2.1.trans ?_, h.2.2.2.trans ?_⟩
  · simp [Finset.sum_add_distrib]
  · simp [Finset.sum_add_distrib]
  · simp [Finset.sum_add_distrib, add_assoc]
private theorem frob_add3 {m n : Type*} [Fintype m] [Fintype n] (A B C : Matrix m n ℝ) {a b c : ℝ}
    (hA : frobeniusNorm A ≤ a) (hB : frobeniusNorm B ≤ b) (hC : frobeniusNorm C ≤ c) :
    frobeniusNorm (A + B + C) ≤ a + b + c :=
  ((frobeniusNorm_add_le _ _).trans (add_le_add (frobeniusNorm_add_le _ _) le_rfl)).trans
    (add_le_add (add_le_add hA hB) hC)
private theorem norm_add3_le {G : Type*} [SeminormedAddCommGroup G] (A B C : G) {a b c : ℝ}
    (hA : ‖A‖ ≤ a) (hB : ‖B‖ ≤ b) (hC : ‖C‖ ≤ c) : ‖A + B + C‖ ≤ a + b + c :=
  ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
    (add_le_add (add_le_add hA hB) hC)
private theorem frob_outer {u : EuclideanSpace ℝ (Fin N)} {v : EuclideanSpace ℝ (Fin D)} {a b : ℝ}
    (hu : ‖u‖ ≤ a) (hv : ‖v‖ ≤ b) :
    frobeniusNorm (Matrix.of fun n d ↦ u.ofLp n * v.ofLp d) ≤ a * b := by
  have ha := (norm_nonneg u).trans hu; have hb := (norm_nonneg v).trans hv
  have hEq : frobeniusNorm (Matrix.of fun n d ↦ u.ofLp n * v.ofLp d) ^ 2 = (‖u‖ * ‖v‖) ^ 2 := by
    rw [frobeniusNorm_sq, mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Finset.sum_mul]; refine Finset.sum_congr rfl fun n _ ↦ ?_; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ ↦ by simp [Real.norm_eq_abs, sq_abs, mul_pow]
  exact (sq_le_sq₀ (frobeniusNorm_nonneg _) (mul_nonneg ha hb)).mp
    (hEq.trans_le (pow_le_pow_left₀ (by positivity) (mul_le_mul hu hv (norm_nonneg _) ha) 2))
private theorem norm_rect_le {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {a b : ℝ} (hM : M.l2OpNorm ≤ a) (hx : ‖x‖ ≤ b) :
    ‖Matrix.toEuclideanRectCLM M x‖ ≤ a * b :=
  ((Matrix.toEuclideanRectCLM M).le_opNorm x).trans
    (mul_le_mul hM hx (norm_nonneg _) ((Matrix.l2OpNorm_nonneg M).trans hM))
private theorem norm_tr_rect (M : Matrix (Fin N) (Fin D) ℝ) (v : EuclideanSpace ℝ (Fin N)) :
    ‖Matrix.toEuclideanRectCLM Mᵀ v‖ ≤ frobeniusNorm M * ‖v‖ :=
  ((Matrix.toEuclideanRectCLM Mᵀ).le_opNorm v).trans <| mul_le_mul_of_nonneg_right
    ((Matrix.l2OpNorm_transpose M).trans_le (l2OpNorm_le_frobeniusNorm M)) (norm_nonneg v)
private theorem prefix_geom_bound (S : ℕ) (a : ℕ → ℝ) (ρ M : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hM : 0 ≤ M) (ha0 : a 0 ≤ 0) (ha_ge : ∀ k, ¬k < S → a (k + 1) ≤ a k)
    (ha_lt : ∀ k, k < S → a (k + 1) ≤ ρ * a k + M) (k : ℕ) : a k ≤ M / (1 - ρ) := by
  have h1ρ := sub_pos.mpr hρ1; induction k with
  | zero => exact ha0.trans (div_nonneg hM h1ρ.le)
  | succ k ih =>
    by_cases hk : k < S
    · exact ((ha_lt k hk).trans (add_le_add (mul_le_mul_of_nonneg_left ih hρ0)
        le_rfl)).trans_eq (by field_simp [h1ρ.ne']; ring)
    · exact (ha_ge k hk).trans ih
private theorem norm_ofLp_le (U : MultiLayerSSMWeights Q N D) (q : Fin Q) :
    ‖U.ofLp q‖ ≤ ‖U‖ := PiLp.norm_apply_le U q
private theorem cs2 {a b u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    a * u + b * v ≤ Real.sqrt (a ^ 2 + b ^ 2) * Real.sqrt (u ^ 2 + v ^ 2) := by
  refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  nlinarith [sq_nonneg (a * v - b * u)]

section PointwiseMultiLayer
variable (hγ : ∀ q, 0 < γ q) (hδ : ∀ q, 0 < δ q) {W : MultiLayerSSMWeights Q N D}
  (hStab : W ∈ multiLayerStabilitySet Q N D γ δ Z) (hIn : LayerTokenNormLe Z W L_x)
  (hMD : ∀ q, (wDelta (W.ofLp q)).l2OpNorm ≤ M_Delta q)
  (hMB : ∀ q, (wB (W.ofLp q)).l2OpNorm ≤ M_B q)
  (hMC : ∀ q, (wC (W.ofLp q)).l2OpNorm ≤ M_C q) (hMA : ∀ q, ‖vecA (W.ofLp q)‖ ≤ M_A q)
  {ξ : SeqPair D} (hξ : ξ ∈ Z)
include hγ hδ hStab hIn hMD hMB hMC hMA hξ

omit hγ hδ hMD hMB hMC hMA in
private theorem layer_single_setup_local (q : Fin Q) :
    let ξ_q : SeqPair D := ⟨ξ.len, multiLayerInput W ξ.inputs q.val, ξ.targets⟩
    W.ofLp q ∈ ssmStabilitySet N D (γ q) (δ q) {ξ_q} ∧ SeqTokenNormLe {ξ_q} (L_x q) :=
  ⟨⟨hStab.1 q, fun _ hmem t' d ↦ by subst hmem; exact hStab.2 q ξ hξ t' d⟩,
   ⟨hIn.1 q, fun _ hmem ↦ by subst hmem; exact ⟨(hIn.2 ξ hξ).1, (hIn.2 ξ hξ).2 q⟩⟩⟩

private theorem d1_multiLayerInput_le (U : MultiLayerSSMWeights Q N D) :
    ∀ m ≤ Q, ∀ t : Fin ξ.len,
      ‖fderiv ℝ (fun V ↦ multiLayerInput V ξ.inputs m t) W U‖ ≤
        mlTheta N D M_Delta M_B M_C M_A L_x γ δ m *
          Real.sqrt (∑ q ∈ Finset.univ.filter (fun q : Fin Q ↦ q.val < m), ‖U.ofLp q‖ ^ 2) := by
  intro m; induction m with
  | zero =>
    intro _ t; simp_rw [multiLayerInput_zero]; simp
  | succ m ih =>
    intro hm t; have hm' : m < Q := Nat.lt_of_succ_le hm; let q : Fin Q := ⟨m, hm'⟩
    have hMD0 := (Matrix.l2OpNorm_nonneg _).trans (hMD q)
    have hMB0 := (Matrix.l2OpNorm_nonneg _).trans (hMB q)
    have hMC0 := (Matrix.l2OpNorm_nonneg _).trans (hMC q)
    have hMA0 := (norm_nonneg _).trans (hMA q); have hLx := (hIn.1 q).le
    have hρ0 := mlRho_nonneg γ δ q; have hρ1 := mlRho_lt_one (hγ q) (hδ q)
    obtain ⟨hS, hI⟩ := layer_single_setup_local hStab hIn hξ q
    obtain ⟨_, _, hH, hJ, _, hKap⟩ := mlLayer_env_le hγ hδ hIn hMD hMB hMC hMA q
    let G : SSMWeights N D × (Fin ξ.len → EuclideanSpace ℝ (Fin D)) → EuclideanSpace ℝ (Fin D) :=
      fun p ↦ ssmOutput p.1 p.2 t
    let F : MultiLayerSSMWeights Q N D →
        SSMWeights N D × (Fin ξ.len → EuclideanSpace ℝ (Fin D)) :=
      fun V ↦ (V.ofLp q, multiLayerInput V ξ.inputs m)
    have hG : DifferentiableAt ℝ G (F W) :=
      (contDiff_uncurry_ssmOutput (m := 2) t).differentiable (by decide) (F W)
    have hF1 : DifferentiableAt ℝ (fun V : MultiLayerSSMWeights Q N D ↦ V.ofLp q) W :=
      c2Diff (contDiff_piLp_apply (E := fun _ : Fin Q ↦ SSMWeights N D) 2) W
    have hF2 : DifferentiableAt ℝ (fun V ↦ multiLayerInput V ξ.inputs m) W :=
      (contDiff_multiLayerInput_left (m := 2) ξ.inputs m).differentiable (by decide) W
    have hchain : fderiv ℝ (fun V ↦ multiLayerInput V ξ.inputs (m + 1) t) W U =
        fderiv ℝ (fun V_q ↦ ssmOutput V_q (multiLayerInput W ξ.inputs m) t) (W.ofLp q) (U.ofLp q) +
          fderiv ℝ (fun x' ↦ ssmOutput (W.ofLp q) x' t) (multiLayerInput W ξ.inputs m)
            (fderiv ℝ (fun V ↦ multiLayerInput V ξ.inputs m) W U) := by
      have hEq : (fun V ↦ multiLayerInput V ξ.inputs (m + 1) t) = G ∘ F := funext fun V ↦ by
        simp [G, F, q, multiLayerInput_succ_of_lt _ _ hm']
      rw [hEq, fderiv_comp W hG (hF1.prodMk hF2), comp_apply]
      have hFU : fderiv ℝ F W U =
          (U.ofLp q, fderiv ℝ (fun V ↦ multiLayerInput V ξ.inputs m) W U) := by
        rw [hF1.hasFDerivAt.prodMk hF2.hasFDerivAt |>.fderiv]
        simpa using (differentiableAt_id :
          DifferentiableAt ℝ (fun V : MultiLayerSSMWeights Q N D ↦ V) W).fderiv_piLp_apply q U
      have hpair : (U.ofLp q, fderiv ℝ (fun V ↦ multiLayerInput V ξ.inputs m) W U) =
          (U.ofLp q, 0) + (0, fderiv ℝ (fun V ↦ multiLayerInput V ξ.inputs m) W U) := by simp
      rw [hFU, hpair, map_add]
      have hL : fderiv ℝ G (F W) (U.ofLp q, 0) =
          fderiv ℝ (fun V_q ↦ ssmOutput V_q (multiLayerInput W ξ.inputs m) t) (W.ofLp q)
            (U.ofLp q) := by
        let iL : SSMWeights N D → SSMWeights N D × (Fin ξ.len → EuclideanSpace ℝ (Fin D)) :=
          fun V_q ↦ (V_q, multiLayerInput W ξ.inputs m)
        have hiL : HasFDerivAt iL ((ContinuousLinearMap.id ℝ (SSMWeights N D)).prod 0)
            (W.ofLp q : SSMWeights N D) :=
          (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
        change _ = fderiv ℝ (G ∘ iL) (W.ofLp q : SSMWeights N D) (U.ofLp q)
        rw [(hG.hasFDerivAt.comp (W.ofLp q : SSMWeights N D) hiL).fderiv]; rfl
      have hR : fderiv ℝ G (F W) (0, fderiv ℝ (fun V ↦ multiLayerInput V ξ.inputs m) W U) =
          fderiv ℝ (fun x' ↦ ssmOutput (W.ofLp q) x' t) (multiLayerInput W ξ.inputs m)
            (fderiv ℝ (fun V ↦ multiLayerInput V ξ.inputs m) W U) := by
        let iR : (Fin ξ.len → EuclideanSpace ℝ (Fin D)) →
            SSMWeights N D × (Fin ξ.len → EuclideanSpace ℝ (Fin D)) := fun x' ↦ (W.ofLp q, x')
        have hiR : HasFDerivAt iR ((0 : _ →L[ℝ] SSMWeights N D).prod (ContinuousLinearMap.id ℝ _))
            (multiLayerInput W ξ.inputs m) :=
          (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
        change _ = fderiv ℝ (G ∘ iR) (multiLayerInput W ξ.inputs m) _
        rw [(hG.hasFDerivAt.comp (multiLayerInput W ξ.inputs m) hiR).fderiv]; rfl
      rw [hL, hR]
    set S_m := Real.sqrt (∑ r ∈ Finset.univ.filter (fun r : Fin Q ↦ r.val < m), ‖U.ofLp r‖ ^ 2)
    have hSm0 : 0 ≤ S_m := Real.sqrt_nonneg _
    have hTh0 := mlTheta_nonneg N D M_Delta M_B M_C M_A L_x γ δ m
    have hown : ‖fderiv ℝ (fun V_q ↦ ssmOutput V_q (multiLayerInput W ξ.inputs m) t) (W.ofLp q)
        (U.ofLp q)‖ ≤ L_x q * (mlEnvHR N D M_Delta M_B L_x γ δ q +
          M_C q * mlEnvJR N D M_Delta M_B M_A L_x γ δ q) * ‖U.ofLp q‖ := by
      have h1 := norm_fderiv_ssmOutput_le (hγ q) (hδ q) hS hI (Set.mem_singleton _) t (U.ofLp q)
      have hJ0 := mlJ_nonneg W hLx (hγ q) (hδ q)
      exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (add_le_add hH (mul_le_mul (hMC q) hJ hJ0 hMC0)) hLx) (norm_nonneg _))
    have hdx : ∀ j : Fin ξ.len, ‖fderiv ℝ (fun V ↦ multiLayerInput V ξ.inputs m) W U j‖ ≤
        mlTheta N D M_Delta M_B M_C M_A L_x γ δ m * S_m := fun j ↦ by
      rw [show fderiv ℝ (fun V ↦ multiLayerInput V ξ.inputs m) W U j =
        fderiv ℝ (fun V ↦ multiLayerInput V ξ.inputs m j) W U from by
          rw [(hasFDerivAt_pi'.mp hF2.hasFDerivAt j).fderiv]; rfl]
      exact ih hm'.le j
    have hin : ‖fderiv ℝ (fun x' ↦ ssmOutput (W.ofLp q) x' t) (multiLayerInput W ξ.inputs m)
        (fderiv ℝ (fun V ↦ multiLayerInput V ξ.inputs m) W U)‖ ≤
        mlEnvKappa N D M_Delta M_B M_C M_A L_x γ δ q *
          mlTheta N D M_Delta M_B M_C M_A L_x γ δ m * S_m :=
      ((norm_fderiv_ssmOutput_right_le (hγ q) (hδ q) (mul_nonneg hTh0 hSm0) hS hI
        (Set.mem_singleton _) hdx t).trans
        (mul_le_mul_of_nonneg_right hKap (mul_nonneg hTh0 hSm0))).trans_eq (mul_assoc _ _ _).symm
    have hHR0 := mlEnvHR_nonneg N D hMD0 hMB0 hLx (hγ q) (hδ q)
    have hJR0 := mlEnvJR_nonneg N D hMD0 hMB0 hMA0 hLx (hγ q) (hδ q)
    have hKap0 := mlEnvKappa_nonneg N D hMD0 hMB0 hMC0 hMA0 hLx (hγ q) (hδ q)
    have hcs := cs2 (by positivity : 0 ≤ L_x q * (mlEnvHR N D M_Delta M_B L_x γ δ q +
        M_C q * mlEnvJR N D M_Delta M_B M_A L_x γ δ q)) (mul_nonneg hKap0 hTh0)
      (norm_nonneg (U.ofLp q)) hSm0
    have hsum : ‖U.ofLp q‖ ^ 2 + S_m ^ 2 =
        ∑ r ∈ Finset.univ.filter (fun r : Fin Q ↦ r.val < m + 1), ‖U.ofLp r‖ ^ 2 := by
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      have hfilt : Finset.univ.filter (fun r : Fin Q ↦ r.val < m + 1) =
          insert q (Finset.univ.filter (fun r : Fin Q ↦ r.val < m)) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, q]; omega
      rw [hfilt, Finset.sum_insert (by simp [q])]
    rw [hchain, mlTheta_succ_of_lt _ _ _ _ _ _ _ _ _ hm']
    exact ((norm_add_le _ _).trans (add_le_add hown hin)).trans
      (hcs.trans_eq (by rw [hsum, mul_pow, mul_pow]))

private theorem d1_multiLayerInput_norm_le (U : MultiLayerSSMWeights Q N D) {m : ℕ} (hm : m ≤ Q)
    (t : Fin ξ.len) : ‖fderiv ℝ (fun V ↦ multiLayerInput V ξ.inputs m t) W U‖ ≤
      mlTheta N D M_Delta M_B M_C M_A L_x γ δ m * ‖U‖ := by
  refine (d1_multiLayerInput_le hγ hδ hStab hIn hMD hMB hMC hMA hξ U m hm t).trans
    (mul_le_mul_of_nonneg_left ?_ (mlTheta_nonneg ..))
  rw [← Real.sqrt_sq (norm_nonneg U), PiLp.norm_sq_eq_of_L2]
  exact Real.sqrt_le_sqrt (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _)

private theorem d2_multiLayerInput_le (U V : MultiLayerSSMWeights Q N D) :
    ∀ m ≤ Q, ∀ t : Fin ξ.len,
      ‖mlFderiv2 (fun Z' ↦ multiLayerInput Z' ξ.inputs m t) W U V‖ ≤
        mlOmega N D M_Delta M_B M_C M_A L_x γ δ m * ‖U‖ * ‖V‖ := by
  intro m; induction m with
  | zero =>
    intro _ t; simp_rw [mlFderiv2, multiLayerInput_zero]; simp
  | succ m ih =>
    intro hm t; have hm' : m < Q := Nat.lt_of_succ_le hm; let q : Fin Q := ⟨m, hm'⟩
    have hMD0 := (Matrix.l2OpNorm_nonneg _).trans (hMD q)
    have hMB0 := (Matrix.l2OpNorm_nonneg _).trans (hMB q)
    have hMC0 := (Matrix.l2OpNorm_nonneg _).trans (hMC q)
    have hMA0 := (norm_nonneg _).trans (hMA q); have hLx := (hIn.1 q).le
    have hρ0 := mlRho_nonneg γ δ q; have hρ1 := mlRho_lt_one (hγ q) (hδ q)
    have h1ρ := sub_pos.mpr hρ1; set ρ := mlRho γ δ q
    set θ := mlTheta N D M_Delta M_B M_C M_A L_x γ δ m
    set Ω := mlOmega N D M_Delta M_B M_C M_A L_x γ δ m
    set HR := mlEnvHR N D M_Delta M_B L_x γ δ q; set JR := mlEnvJR N D M_Delta M_B M_A L_x γ δ q
    set MKD := mlEnvMKDelta D M_Delta L_x q; set MLam := mlEnvLambdaX N D M_Delta M_B M_A L_x γ δ q
    have hθ0 : 0 ≤ θ := mlTheta_nonneg ..
    have hΩ0 : 0 ≤ Ω := mlOmega_nonneg N D (fun r ↦ (Matrix.l2OpNorm_nonneg _).trans (hMD r))
      (fun r ↦ (Matrix.l2OpNorm_nonneg _).trans (hMB r))
      (fun r ↦ (Matrix.l2OpNorm_nonneg _).trans (hMC r))
      (fun r ↦ (norm_nonneg _).trans (hMA r)) (fun r ↦ (hIn.1 r).le) hγ hδ m
    have hHR0 : 0 ≤ HR := mlEnvHR_nonneg N D hMD0 hMB0 hLx (hγ q) (hδ q)
    have hJR0 : 0 ≤ JR := mlEnvJR_nonneg N D hMD0 hMB0 hMA0 hLx (hγ q) (hδ q)
    have hMKD0 : 0 ≤ MKD := mlEnvMKDelta_nonneg D hMD0 hLx
    have hMLam0 : 0 ≤ MLam := mlEnvLambdaX_nonneg N D hMD0 hMB0 hMA0 hLx (hγ q) (hδ q)
    obtain ⟨hS, hI⟩ := layer_single_setup_local hStab hIn hξ q
    obtain ⟨hKD_le, _, hH_le, hJ_le, hLam_le, _⟩ := mlLayer_env_le hγ hδ hIn hMD hMB hMC hMA q
    let Xseq (Z' : MultiLayerSSMWeights Q N D) := multiLayerInput Z' ξ.inputs m
    let Xtok (j : Fin ξ.len) (Z' : MultiLayerSSMWeights Q N D) := Xseq Z' j
    have hXseq_c2 : ContDiff ℝ 2 Xseq := contDiff_multiLayerInput_left ξ.inputs m
    have hXtok_c2 : ∀ j : Fin ξ.len, ContDiff ℝ 2 (Xtok j) := fun j ↦ contDiff_pi.mp hXseq_c2 j
    have hX_bnd : ∀ j : Fin ξ.len, ‖Xtok j W‖ ≤ L_x q := fun j ↦ (hIn.2 ξ hξ).2 q j
    have hX_d1 : ∀ (j : Fin ξ.len) (P : MultiLayerSSMWeights Q N D),
        ‖fderiv ℝ (Xtok j) W P‖ ≤ θ * ‖P‖ := fun j P ↦
      d1_multiLayerInput_norm_le hγ hδ hStab hIn hMD hMB hMC hMA hξ P hm'.le j
    have hX_d2 : ∀ j : Fin ξ.len, ‖mlFderiv2 (Xtok j) W U V‖ ≤ Ω * ‖U‖ * ‖V‖ := ih hm'.le
    have hWproj_c2 : ContDiff ℝ 2 (fun Z' : MultiLayerSSMWeights Q N D ↦ Z'.ofLp q) :=
      contDiff_piLp_apply (E := fun _ : Fin Q ↦ SSMWeights N D) 2
    let Del (j : Fin ξ.len) (Z' : MultiLayerSSMWeights Q N D) := ssmDelta (Z'.ofLp q) (Xtok j Z')
    let VecB (j : Fin ξ.len) (Z' : MultiLayerSSMWeights Q N D) := ssmVecB (Z'.ofLp q) (Xtok j Z')
    let VecC (j : Fin ξ.len) (Z' : MultiLayerSSMWeights Q N D) := ssmVecC (Z'.ofLp q) (Xtok j Z')
    let BarA (j : Fin ξ.len) (Z' : MultiLayerSSMWeights Q N D) := ssmBarA (Z'.ofLp q) (Xtok j Z')
    let BarBD (j : Fin ξ.len) (Z' : MultiLayerSSMWeights Q N D) :=
      ssmBarB (Z'.ofLp q) (Xtok j Z') * Matrix.diagonal (fun d ↦ (Xtok j Z').ofLp d)
    let St (k : ℕ) (Z' : MultiLayerSSMWeights Q N D) := ssmStatePrefix (Z'.ofLp q) (Xseq Z') k
    have hDel_c2 : ∀ j, ContDiff ℝ 2 (Del j) := fun j ↦
      contDiff_ssmDelta_comp hWproj_c2 (hXtok_c2 j)
    have hVecB_c2 : ∀ j, ContDiff ℝ 2 (VecB j) := fun j ↦
      contDiff_ssmVecB_comp hWproj_c2 (hXtok_c2 j)
    have hVecC_c2 : ∀ j, ContDiff ℝ 2 (VecC j) := fun j ↦
      contDiff_ssmVecC_comp hWproj_c2 (hXtok_c2 j)
    have hBarA_c2 : ∀ j, ContDiff ℝ 2 (BarA j) := fun j ↦
      contDiff_ssmBarA_comp hWproj_c2 (hXtok_c2 j)
    have hBarBD_c2 : ∀ j, ContDiff ℝ 2 (BarBD j) := fun j ↦
      contDiff_pi.mpr fun n ↦ contDiff_pi.mpr fun d ↦ by
        have hEq : (fun Z' ↦ BarBD j Z' n d) = fun Z' ↦
            ssmBarB (Z'.ofLp q) (Xtok j Z') n d * (Xtok j Z').ofLp d := by
          ext Z'; simp [BarBD, Matrix.mul_diagonal]
        rw [hEq]; exact (contDiff_pi.mp (contDiff_pi.mp
          (contDiff_ssmBarB_comp hWproj_c2 (hXtok_c2 j)) n) d).mul
          ((contDiff_piLp_apply 2 (i := d)).comp (hXtok_c2 j))
    have hSt_c2 : ∀ k, ContDiff ℝ 2 (St k) := fun k ↦
      contDiff_ssmStatePrefix_comp hWproj_c2 hXseq_c2 k
    have hsp : ContDiff ℝ 2 Real.softplus := by
      rw [show Real.softplus = fun x ↦ Real.log (1 + Real.exp x) from funext Real.softplus_def,
        contDiff_iff_contDiffAt]; exact fun x ↦ (Real.contDiffAt_log.mpr (by positivity)).comp x
        (contDiffAt_const.add Real.contDiff_exp.contDiffAt)
    have hlog_d : ∀ z : ℝ, HasDerivAt (fun x ↦ Real.exp x / (1 + Real.exp x))
        (Real.exp z / (1 + Real.exp z) ^ 2) z := fun z ↦
      ((Real.hasDerivAt_exp z).div ((Real.hasDerivAt_exp z).const_add 1)
        (by positivity)).congr_deriv (by ring)
    have hVec_d12 : ∀ {m' : ℕ} (proj : SSMWeights N D → Matrix (Fin m') (Fin D) ℝ)
        (idx : Fin m' → Fin D → SSMBlockIdx N D) (hidx : ∀ Z' i d, proj Z' i d = Z'.ofLp (idx i d))
        {M_P : ℝ} (hMPW : (proj (W.ofLp q)).l2OpNorm ≤ M_P)
        (hMPle : ∀ P : SSMWeights N D, (proj P).l2OpNorm ≤ ‖P‖)
        (j : Fin ξ.len) (hP_c2 : ContDiff ℝ 2 (fun Z' ↦ Matrix.toEuclideanRectCLM
          (proj (Z'.ofLp q)) (Xtok j Z'))),
        (∀ P, ‖fderiv ℝ (fun Z' ↦ Matrix.toEuclideanRectCLM (proj (Z'.ofLp q)) (Xtok j Z')) W P‖ ≤
          (L_x q + M_P * θ) * ‖P‖) ∧
        ‖mlFderiv2 (fun Z' ↦ Matrix.toEuclideanRectCLM (proj (Z'.ofLp q)) (Xtok j Z')) W U V‖ ≤
          (2 * θ + M_P * Ω) * ‖U‖ * ‖V‖ := by
      intro m' proj idx hidx M_P hMPW hMPle j hP_c2
      have hMP0 := (Matrix.l2OpNorm_nonneg _).trans hMPW
      have h1 : ∀ P, fderiv ℝ (fun Z' ↦ Matrix.toEuclideanRectCLM (proj (Z'.ofLp q)) (Xtok j Z'))
          W P = Matrix.toEuclideanRectCLM (proj (P.ofLp q)) (Xtok j W) +
            Matrix.toEuclideanRectCLM (proj (W.ofLp q)) (fderiv ℝ (Xtok j) W P) := fun P ↦ by
        ext i; rw [← (deriv2At_piLp W P V hP_c2 i).2.1]
        exact (deriv2At_rect_var proj idx hidx q W P V (hXtok_c2 j) i).2.1
      have h2 : mlFderiv2 (fun Z' ↦ Matrix.toEuclideanRectCLM (proj (Z'.ofLp q)) (Xtok j Z'))
          W U V = Matrix.toEuclideanRectCLM (proj (U.ofLp q)) (fderiv ℝ (Xtok j) W V) +
            Matrix.toEuclideanRectCLM (proj (V.ofLp q)) (fderiv ℝ (Xtok j) W U) +
            Matrix.toEuclideanRectCLM (proj (W.ofLp q)) (mlFderiv2 (Xtok j) W U V) := by
        ext i; rw [← (deriv2At_piLp W U V hP_c2 i).2.2.2]
        exact (deriv2At_rect_var proj idx hidx q W U V (hXtok_c2 j) i).2.2.2
      refine ⟨fun P ↦ ?_, ?_⟩
      · rw [h1 P]
        exact ((norm_add_le _ _).trans (add_le_add
          (norm_rect_le ((hMPle _).trans (norm_ofLp_le P q)) (hX_bnd j))
          (norm_rect_le hMPW (hX_d1 j P)))).trans_eq (by ring)
      · rw [h2]; exact (norm_add3_le _ _ _
          (norm_rect_le ((hMPle _).trans (norm_ofLp_le U q)) (hX_d1 j V))
          (norm_rect_le ((hMPle _).trans (norm_ofLp_le V q)) (hX_d1 j U))
          (norm_rect_le hMPW (hX_d2 j))).trans_eq (by ring)
    let zf (j : Fin ξ.len) (Z' : MultiLayerSSMWeights Q N D) :=
      Matrix.toEuclideanRectCLM (wDelta (Z'.ofLp q)) (Xtok j Z')
    have hzf_c2 : ∀ j, ContDiff ℝ 2 (zf j) := fun j ↦ contDiff_piLp' 2 fun d ↦ by
      have hEq : (fun Z' ↦ (zf j Z').ofLp d) = fun Z' ↦ ∑ d' : Fin D,
          (Z'.ofLp q).ofLp (Sum.inl (d, d')) * (Xtok j Z').ofLp d' := funext fun Z' ↦ by
        change (wDelta (Z'.ofLp q) *ᵥ (Xtok j Z').ofLp) d = _
        simp [Matrix.mulVec, dotProduct, wDelta_apply]
      rw [hEq]; exact ContDiff.sum fun d' _ ↦
        ((contDiff_piLp_apply (E := fun _ : SSMBlockIdx N D ↦ ℝ) 2).comp hWproj_c2).mul
          ((contDiff_piLp_apply 2 (i := d')).comp (hXtok_c2 j))
    have hDel_d1 : ∀ (j : Fin ξ.len) (P : MultiLayerSSMWeights Q N D),
        ‖fderiv ℝ (Del j) W P‖ ≤ (L_x q + M_Delta q * θ) * ‖P‖ := fun j P ↦ by
      have hdom : ‖fderiv ℝ (Del j) W P‖ ≤ ‖fderiv ℝ (zf j) W P‖ :=
        (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          refine Finset.sum_le_sum fun d _ ↦ ?_
          have h1 : (fderiv ℝ (Del j) W P).ofLp d =
              (Real.exp ((zf j W).ofLp d) / (1 + Real.exp ((zf j W).ofLp d))) *
                (fderiv ℝ (zf j) W P).ofLp d := by
            rw [← (deriv2At_piLp W P V (hDel_c2 j) d).2.1]
            simp_rw [Del, ssmDelta_def, softplusVec_ofLp]
            exact (deriv2At_comp hsp Real.hasDerivAt_softplus (hlog_d _)
              (deriv2At_piLp W P V (hzf_c2 j) d)).2.1
          change ‖(fderiv ℝ (Del j) W P).ofLp d‖ ^ 2 ≤ ‖(fderiv ℝ (zf j) W P).ofLp d‖ ^ 2
          rw [h1, norm_mul, Real.norm_of_nonneg (by positivity)]
          exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _)
            ((div_le_one (by positivity)).mpr (by linarith))) 2
      exact hdom.trans ((hVec_d12 wDelta (fun i d' ↦ Sum.inl (i, d')) wDelta_apply (hMD q)
        l2OpNorm_wDelta_le j (hzf_c2 j)).1 P)
    have hDel_d2 : ∀ j : Fin ξ.len, ‖mlFderiv2 (Del j) W U V‖ ≤
        ((1 / 4) * (L_x q + M_Delta q * θ) ^ 2 + 2 * θ + M_Delta q * Ω) * ‖U‖ * ‖V‖ := fun j ↦ by
      let dzU : EuclideanSpace ℝ (Fin D) := fderiv ℝ (zf j) W U
      let dzV : EuclideanSpace ℝ (Fin D) := fderiv ℝ (zf j) W V
      let v1 : EuclideanSpace ℝ (Fin D) := WithLp.toLp 2 fun d ↦
        (Real.exp ((zf j W).ofLp d) / (1 + Real.exp ((zf j W).ofLp d)) ^ 2) *
          dzV.ofLp d * dzU.ofLp d
      let v2 : EuclideanSpace ℝ (Fin D) := WithLp.toLp 2 fun d ↦
        (Real.exp ((zf j W).ofLp d) / (1 + Real.exp ((zf j W).ofLp d))) *
          (mlFderiv2 (zf j) W U V).ofLp d
      have hsplit : mlFderiv2 (Del j) W U V = v1 + v2 := by
        ext d; rw [← (deriv2At_piLp W U V (hDel_c2 j) d).2.2.2]
        simp_rw [mlFderiv2, Del, ssmDelta_def, softplusVec_ofLp]
        exact (deriv2At_comp hsp Real.hasDerivAt_softplus (hlog_d _)
          (deriv2At_piLp W U V (hzf_c2 j) d)).2.2.2
      have hv1 : ‖v1‖ ≤ (1 / 4) * (‖dzU‖ * ‖dzV‖) := by
        refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
        rw [EuclideanSpace.norm_sq_eq, show ((1 / 4 : ℝ) * (‖dzU‖ * ‖dzV‖)) ^ 2 =
            ((1 / 4) * ‖dzV‖) ^ 2 * ‖dzU‖ ^ 2 by ring, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
        refine Finset.sum_le_sum fun d _ ↦ ?_; set z := (zf j W).ofLp d
        have hlog : Real.exp z / (1 + Real.exp z) ^ 2 ≤ 1 / 4 :=
          (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
            (by linarith [sq_nonneg (1 - Real.exp z)])
        have hdV : |dzV.ofLp d| ≤ ‖dzV‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le dzV d
        have habs : |Real.exp z / (1 + Real.exp z) ^ 2 * dzV.ofLp d * dzU.ofLp d| ≤
            (1 / 4) * ‖dzV‖ * |dzU.ofLp d| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by positivity)]; exact mul_le_mul_of_nonneg_right
            (mul_le_mul hlog hdV (abs_nonneg _) (by norm_num)) (abs_nonneg _)
        change ‖Real.exp z / (1 + Real.exp z) ^ 2 * dzV.ofLp d * dzU.ofLp d‖ ^ 2 ≤ _
        simpa [Real.norm_eq_abs, sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) habs 2
      have hv2 : ‖v2‖ ≤ ‖mlFderiv2 (zf j) W U V‖ :=
        (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          refine Finset.sum_le_sum fun d _ ↦ ?_
          change ‖(Real.exp ((zf j W).ofLp d) / (1 + Real.exp ((zf j W).ofLp d))) *
            (mlFderiv2 (zf j) W U V).ofLp d‖ ^ 2 ≤ _
          rw [norm_mul, Real.norm_of_nonneg (by positivity)]
          exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _)
            ((div_le_one (by positivity)).mpr (by linarith))) 2
      obtain ⟨hz1, hz2⟩ := hVec_d12 wDelta (fun i d' ↦ Sum.inl (i, d')) wDelta_apply (hMD q)
        l2OpNorm_wDelta_le j (hzf_c2 j)
      rw [hsplit]
      exact ((norm_add_le v1 v2).trans (add_le_add (hv1.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul (hz1 U) (hz1 V) (norm_nonneg _) (by positivity)) (by norm_num)))
        (hv2.trans hz2))).trans_eq (by ring)
    have hVecB_d12 : ∀ j, (∀ P, ‖fderiv ℝ (VecB j) W P‖ ≤ (L_x q + M_B q * θ) * ‖P‖) ∧
        ‖mlFderiv2 (VecB j) W U V‖ ≤ (2 * θ + M_B q * Ω) * ‖U‖ * ‖V‖ := fun j ↦ by
      simpa only [VecB, ssmVecB_def] using hVec_d12 wB (fun i d' ↦ Sum.inr (Sum.inl (i, d')))
        wB_apply (hMB q) l2OpNorm_wB_le j (by simpa only [VecB, ssmVecB_def] using hVecB_c2 j)
    have hVecC_d12 : ∀ j, (∀ P, ‖fderiv ℝ (VecC j) W P‖ ≤ (L_x q + M_C q * θ) * ‖P‖) ∧
        ‖mlFderiv2 (VecC j) W U V‖ ≤ (2 * θ + M_C q * Ω) * ‖U‖ * ‖V‖ := fun j ↦ by
      simpa only [VecC, ssmVecC_def] using
        hVec_d12 wC (fun i d' ↦ Sum.inr (Sum.inr (Sum.inl (i, d'))))
          wC_apply (hMC q) l2OpNorm_wC_le j (by simpa only [VecC, ssmVecC_def] using hVecC_c2 j)
    have hDel_bnd : ∀ j : Fin ξ.len, ‖Del j W‖ ≤ MKD := fun j ↦
      (norm_ssmDelta_le (W.ofLp q) (hX_bnd j)).trans hKD_le
    have hBarA_d1 : ∀ (j : Fin ξ.len) (P : MultiLayerSSMWeights Q N D),
        frobeniusNorm (fderiv ℝ (BarA j) W P) ≤
          ρ * (MKD + M_A q * (L_x q + M_Delta q * θ)) * ‖P‖ := fun j P ↦ by
      let Z1 := Matrix.of fun n d ↦ (vecA (P.ofLp q)).ofLp n * (Del j W).ofLp d
      let Z2 := Matrix.of fun n d ↦ (vecA (W.ofLp q)).ofLp n * (fderiv ℝ (Del j) W P).ofLp d
      have hEq : fderiv ℝ (BarA j) W P = Matrix.hadamard (BarA j W) (Z1 + Z2) := by
        ext n d; rw [← (deriv2At_mat W P V (hBarA_c2 j) n d).2.1]
        simp_rw [BarA, ssmBarA_apply, vecA_ofLp]
        exact (deriv2At_comp Real.contDiff_exp Real.hasDerivAt_exp (Real.hasDerivAt_exp _)
          (deriv2At_mul (deriv2At_layer_coord W P V q (Sum.inr (Sum.inr (Sum.inr n))))
            (deriv2At_piLp W P V (hDel_c2 j) d))).2.1.trans
          (by simp [Matrix.hadamard, Z1, Z2, Del, ssmBarA_apply, vecA_ofLp, mul_add])
      rw [hEq]; exact ((frobeniusNorm_hadamard_le_norm_mul _ _).trans <| mul_le_mul
        (norm_ssmBarA_multiLayer_le_mlRho q (hγ q) (hδ q) hStab hξ j)
        ((frobeniusNorm_add_le Z1 Z2).trans (add_le_add
          (frob_outer ((norm_vecA_le _).trans (norm_ofLp_le P q)) (hDel_bnd j))
          (frob_outer (hMA q) (hDel_d1 j P))))
        (frobeniusNorm_nonneg _) hρ0).trans_eq (by ring)
    have hBarA_d2 : ∀ j : Fin ξ.len, frobeniusNorm (mlFderiv2 (BarA j) W U V) ≤
        ρ * ((MKD + M_A q * (L_x q + M_Delta q * θ)) ^ 2 + 2 * (L_x q + M_Delta q * θ) +
          M_A q * ((1 / 4) * (L_x q + M_Delta q * θ) ^ 2 + 2 * θ + M_Delta q * Ω)) * ‖U‖ * ‖V‖ := by
      intro j
      let dz (P : MultiLayerSSMWeights Q N D) := Matrix.of fun n d ↦
        (vecA (P.ofLp q)).ofLp n * (Del j W).ofLp d +
          (vecA (W.ofLp q)).ofLp n * (fderiv ℝ (Del j) W P).ofLp d
      let M1 := Matrix.of fun n d ↦ (vecA (U.ofLp q)).ofLp n * (fderiv ℝ (Del j) W V).ofLp d
      let M2 := Matrix.of fun n d ↦ (vecA (V.ofLp q)).ofLp n * (fderiv ℝ (Del j) W U).ofLp d
      let M3 := Matrix.of fun n d ↦ (vecA (W.ofLp q)).ofLp n * (mlFderiv2 (Del j) W U V).ofLp d
      have hEq : mlFderiv2 (BarA j) W U V =
          Matrix.hadamard (BarA j W) (Matrix.hadamard (dz V) (dz U) + (M1 + M2 + M3)) := by
        ext n d; rw [← (deriv2At_mat W U V (hBarA_c2 j) n d).2.2.2]
        simp_rw [mlFderiv2, BarA, ssmBarA_apply, vecA_ofLp]
        exact (deriv2At_comp Real.contDiff_exp Real.hasDerivAt_exp (Real.hasDerivAt_exp _)
          (deriv2At_mul (deriv2At_layer_coord W U V q (Sum.inr (Sum.inr (Sum.inr n))))
            (deriv2At_piLp W U V (hDel_c2 j) d))).2.2.2.trans
          (by simp [Matrix.hadamard, dz, M1, M2, M3, Del, ssmBarA_apply, vecA_ofLp,
            mlFderiv2]; ring)
      have hdz : ∀ P, frobeniusNorm (dz P) ≤
          (MKD + M_A q * (L_x q + M_Delta q * θ)) * ‖P‖ := fun P ↦ by
        have hEqZ : dz P = Matrix.of (fun n d ↦ (vecA (P.ofLp q)).ofLp n * (Del j W).ofLp d) +
            Matrix.of (fun n d ↦ (vecA (W.ofLp q)).ofLp n * (fderiv ℝ (Del j) W P).ofLp d) := by
          ext n d; simp [dz]
        rw [hEqZ]; exact ((frobeniusNorm_add_le _ _).trans (add_le_add
          (frob_outer ((norm_vecA_le _).trans (norm_ofLp_le P q)) (hDel_bnd j))
          (frob_outer (hMA q) (hDel_d1 j P)))).trans_eq (by ring)
      have hhad : frobeniusNorm (Matrix.hadamard (dz V) (dz U)) ≤
          (MKD + M_A q * (L_x q + M_Delta q * θ)) ^ 2 * ‖U‖ * ‖V‖ :=
        ((frobeniusNorm_hadamard_le _ _).trans (mul_le_mul (hdz V) (hdz U)
          (frobeniusNorm_nonneg _) (by positivity))).trans_eq (by ring)
      have hM123 := frob_add3 M1 M2 M3
        (frob_outer ((norm_vecA_le _).trans (norm_ofLp_le U q)) (hDel_d1 j V))
        (frob_outer ((norm_vecA_le _).trans (norm_ofLp_le V q)) (hDel_d1 j U))
        (frob_outer (hMA q) (hDel_d2 j))
      rw [hEq]; exact ((frobeniusNorm_hadamard_le_norm_mul _ _).trans <| mul_le_mul
        (norm_ssmBarA_multiLayer_le_mlRho q (hγ q) (hδ q) hStab hξ j)
        ((frobeniusNorm_add_le _ _).trans (add_le_add hhad hM123))
        (frobeniusNorm_nonneg _) hρ0).trans_eq (by ring)
    have hBarBD_d2 : ∀ j : Fin ξ.len, frobeniusNorm (mlFderiv2 (BarBD j) W U V) ≤
        (2 * θ * MKD * L_x q +
          2 * (L_x q + M_B q * θ) * (L_x q * (L_x q + M_Delta q * θ) + MKD * θ) +
          M_B q * L_x q * (L_x q * ((1 / 4) * (L_x q + M_Delta q * θ) ^ 2 + 2 * θ) +
            2 * (L_x q + M_Delta q * θ) * θ) +
          M_B q * L_x q * (2 * MKD + L_x q * M_Delta q) * Ω) * ‖U‖ * ‖V‖ := by
      intro j
      let DX (Z' : MultiLayerSSMWeights Q N D) : EuclideanSpace ℝ (Fin D) :=
        WithLp.toLp 2 fun d ↦ (Del j Z').ofLp d * (Xtok j Z').ofLp d
      have hDX_c2 : ContDiff ℝ 2 DX := contDiff_piLp' 2 fun d ↦
        ((contDiff_piLp_apply 2 (i := d)).comp (hDel_c2 j)).mul
          ((contDiff_piLp_apply 2 (i := d)).comp (hXtok_c2 j))
      have hhad_vec : ∀ {u v : EuclideanSpace ℝ (Fin D)} {a b : ℝ}, ‖u‖ ≤ a → ‖v‖ ≤ b →
          ‖(WithLp.toLp 2 fun d ↦ u.ofLp d * v.ofLp d : EuclideanSpace ℝ (Fin D))‖ ≤ a * b := by
        intro u v a b hu hv
        have ha := (norm_nonneg u).trans hu; have hb := (norm_nonneg v).trans hv
        refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg ha hb)).mp ?_
        rw [EuclideanSpace.norm_sq_eq, mul_pow]
        have h1 : ∑ d : Fin D, ‖u.ofLp d * v.ofLp d‖ ^ 2 ≤ ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Finset.sum_mul]
          refine Finset.sum_le_sum fun d _ ↦ ?_; rw [norm_mul, mul_pow]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le v d) 2) (sq_nonneg _)
        exact h1.trans (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hu 2)
          (pow_le_pow_left₀ (norm_nonneg _) hv 2) (sq_nonneg _) (sq_nonneg _))
      have hDX_bnd : ‖DX W‖ ≤ MKD * L_x q := hhad_vec (hDel_bnd j) (hX_bnd j)
      have hDX_d1 : ∀ P, ‖fderiv ℝ DX W P‖ ≤
          (L_x q * (L_x q + M_Delta q * θ) + MKD * θ) * ‖P‖ := fun P ↦ by
        have hEq : fderiv ℝ DX W P =
            (WithLp.toLp 2 fun d ↦ (fderiv ℝ (Del j) W P).ofLp d * (Xtok j W).ofLp d) +
            (WithLp.toLp 2 fun d ↦ (Del j W).ofLp d * (fderiv ℝ (Xtok j) W P).ofLp d) := by
          ext d; rw [← (deriv2At_piLp W P V hDX_c2 d).2.1]
          exact (deriv2At_mul (deriv2At_piLp W P V (hDel_c2 j) d)
            (deriv2At_piLp W P V (hXtok_c2 j) d)).2.1
        rw [hEq]; exact ((norm_add_le _ _).trans (add_le_add
          (hhad_vec (hDel_d1 j P) (hX_bnd j)) (hhad_vec (hDel_bnd j) (hX_d1 j P)))).trans_eq
          (by ring)
      have hDX_d2 : ‖mlFderiv2 DX W U V‖ ≤
          (L_x q * ((1 / 4) * (L_x q + M_Delta q * θ) ^ 2 + 2 * θ + M_Delta q * Ω) +
            2 * (L_x q + M_Delta q * θ) * θ + MKD * Ω) * ‖U‖ * ‖V‖ := by
        have hEq : mlFderiv2 DX W U V =
            ((WithLp.toLp 2 fun d ↦ (mlFderiv2 (Del j) W U V).ofLp d * (Xtok j W).ofLp d) +
              (WithLp.toLp 2 fun d ↦ (fderiv ℝ (Del j) W U).ofLp d *
                (fderiv ℝ (Xtok j) W V).ofLp d) +
              (WithLp.toLp 2 fun d ↦ (fderiv ℝ (Del j) W V).ofLp d *
                (fderiv ℝ (Xtok j) W U).ofLp d)) +
            (WithLp.toLp 2 fun d ↦ (Del j W).ofLp d * (mlFderiv2 (Xtok j) W U V).ofLp d) := by
          ext d; rw [← (deriv2At_piLp W U V hDX_c2 d).2.2.2]
          exact (deriv2At_mul (deriv2At_piLp W U V (hDel_c2 j) d)
            (deriv2At_piLp W U V (hXtok_c2 j) d)).2.2.2
        rw [hEq]; exact ((norm_add_le _ _).trans (add_le_add
          (norm_add3_le _ _ _ (hhad_vec (hDel_d2 j) (hX_bnd j))
            (hhad_vec (hDel_d1 j U) (hX_d1 j V)) (hhad_vec (hDel_d1 j V) (hX_d1 j U)))
          (hhad_vec (hDel_bnd j) (hX_d2 j)))).trans_eq (by ring)
      have hBW : ‖VecB j W‖ ≤ M_B q * L_x q := by
        rw [show VecB j W = Matrix.toEuclideanRectCLM (wB (W.ofLp q)) (Xtok j W) from rfl]
        exact norm_rect_le (hMB q) (hX_bnd j)
      have hEq : mlFderiv2 (BarBD j) W U V =
          (Matrix.of (fun n d ↦ (mlFderiv2 (VecB j) W U V).ofLp n * (DX W).ofLp d) +
            Matrix.of (fun n d ↦ (fderiv ℝ (VecB j) W U).ofLp n * (fderiv ℝ DX W V).ofLp d) +
            Matrix.of (fun n d ↦ (fderiv ℝ (VecB j) W V).ofLp n * (fderiv ℝ DX W U).ofLp d)) +
          Matrix.of (fun n d ↦ (VecB j W).ofLp n * (mlFderiv2 DX W U V).ofLp d) := by
        ext n d; rw [← (deriv2At_mat W U V (hBarBD_c2 j) n d).2.2.2]
        have hpt : ∀ Z', BarBD j Z' n d = (VecB j Z').ofLp n * (DX Z').ofLp d := fun Z' ↦ by
          simp [BarBD, VecB, DX, Del, Matrix.mul_diagonal, ssmBarB_apply, mul_assoc]
        simp_rw [mlFderiv2, hpt]
        exact (deriv2At_mul (deriv2At_piLp W U V (hVecB_c2 j) n)
          (deriv2At_piLp W U V hDX_c2 d)).2.2.2.trans (by simp [mlFderiv2])
      rw [hEq]; exact ((frobeniusNorm_add_le _ _).trans (add_le_add
        (frob_add3 _ _ _ (frob_outer (hVecB_d12 j).2 hDX_bnd)
          (frob_outer ((hVecB_d12 j).1 U) (hDX_d1 V)) (frob_outer ((hVecB_d12 j).1 V) (hDX_d1 U)))
        (frob_outer hBW hDX_d2))).trans_eq (by ring)
    have hSt_d1 : ∀ (k : ℕ) (P : MultiLayerSSMWeights Q N D),
        frobeniusNorm (fderiv ℝ (St k) W P) ≤ (JR + MLam * θ / (1 - ρ)) * ‖P‖ := by
      intro k P
      let G : SSMWeights N D × (Fin ξ.len → EuclideanSpace ℝ (Fin D)) →
          Matrix (Fin N) (Fin D) ℝ := fun p ↦ ssmStatePrefix p.1 p.2 k
      let F : MultiLayerSSMWeights Q N D →
          SSMWeights N D × (Fin ξ.len → EuclideanSpace ℝ (Fin D)) :=
        fun Z' ↦ (Z'.ofLp q, Xseq Z')
      have hG : DifferentiableAt ℝ G (F W) :=
        (contDiff_uncurry_ssmStatePrefix (m := 2) k).differentiable (by decide) (F W)
      have hF1 : DifferentiableAt ℝ (fun Z' : MultiLayerSSMWeights Q N D ↦ Z'.ofLp q) W :=
        c2Diff hWproj_c2 W
      have hF2 : DifferentiableAt ℝ Xseq W := c2Diff hXseq_c2 W
      have hsplit : fderiv ℝ (St k) W P =
          fderiv ℝ (fun V_q ↦ ssmStatePrefix V_q (Xseq W) k) (W.ofLp q) (P.ofLp q) +
            fderiv ℝ (fun x' ↦ ssmStatePrefix (W.ofLp q) x' k) (Xseq W) (fderiv ℝ Xseq W P) := by
        have hEq : St k = G ∘ F := rfl
        rw [hEq, fderiv_comp W hG (hF1.prodMk hF2), comp_apply]
        have hFP : fderiv ℝ F W P = (P.ofLp q, fderiv ℝ Xseq W P) := by
          rw [hF1.hasFDerivAt.prodMk hF2.hasFDerivAt |>.fderiv]
          simpa using (differentiableAt_id :
            DifferentiableAt ℝ (fun Z' : MultiLayerSSMWeights Q N D ↦ Z') W).fderiv_piLp_apply q P
        have hpair : (P.ofLp q, fderiv ℝ Xseq W P) = (P.ofLp q, 0) + (0, fderiv ℝ Xseq W P) := by
          simp
        rw [hFP, hpair, map_add]
        have hL : fderiv ℝ G (F W) (P.ofLp q, 0) =
            fderiv ℝ (fun V_q ↦ ssmStatePrefix V_q (Xseq W) k) (W.ofLp q) (P.ofLp q) := by
          let iL : SSMWeights N D → SSMWeights N D × (Fin ξ.len → EuclideanSpace ℝ (Fin D)) :=
            fun V_q ↦ (V_q, Xseq W)
          have hiL : HasFDerivAt iL ((ContinuousLinearMap.id ℝ (SSMWeights N D)).prod 0)
              (W.ofLp q : SSMWeights N D) := (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
          change _ = fderiv ℝ (G ∘ iL) (W.ofLp q : SSMWeights N D) (P.ofLp q)
          rw [(hG.hasFDerivAt.comp (W.ofLp q : SSMWeights N D) hiL).fderiv]; rfl
        have hR : fderiv ℝ G (F W) (0, fderiv ℝ Xseq W P) =
            fderiv ℝ (fun x' ↦ ssmStatePrefix (W.ofLp q) x' k) (Xseq W) (fderiv ℝ Xseq W P) := by
          let iR : (Fin ξ.len → EuclideanSpace ℝ (Fin D)) →
              SSMWeights N D × (Fin ξ.len → EuclideanSpace ℝ (Fin D)) := fun x' ↦ (W.ofLp q, x')
          have hiR : HasFDerivAt iR ((0 : _ →L[ℝ] SSMWeights N D).prod (ContinuousLinearMap.id ℝ _))
              (Xseq W) := (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
          change _ = fderiv ℝ (G ∘ iR) (Xseq W) _
          rw [(hG.hasFDerivAt.comp (Xseq W) hiR).fderiv]; rfl
        rw [hL, hR]
      have h1 : frobeniusNorm (fderiv ℝ (fun V_q ↦ ssmStatePrefix V_q (Xseq W) k) (W.ofLp q)
          (P.ofLp q)) ≤ JR * ‖P‖ :=
        ((frobeniusNorm_fderiv_ssmStatePrefix_le (hγ q) (hδ q) hS hI (Set.mem_singleton _) k
          (P.ofLp q)).trans (mul_le_mul hJ_le (norm_ofLp_le P q) (norm_nonneg _) hJR0))
      have h2 : frobeniusNorm (fderiv ℝ (fun x' ↦ ssmStatePrefix (W.ofLp q) x' k) (Xseq W)
          (fderiv ℝ Xseq W P)) ≤ MLam * θ / (1 - ρ) * ‖P‖ := by
        let dx := fderiv ℝ Xseq W P
        have hdx : ∀ j : Fin ξ.len, ‖dx j‖ ≤ θ * ‖P‖ := fun j ↦ by
          rw [show dx j = fderiv ℝ (Xtok j) W P from by
            rw [(hasFDerivAt_pi'.mp hF2.hasFDerivAt j).fderiv]; rfl]; exact hX_d1 j P
        have hsum_dx : fderiv ℝ (fun x' ↦ ssmStatePrefix (W.ofLp q) x' k) (Xseq W) dx =
            ∑ j : Fin ξ.len, fderiv ℝ (fun z ↦ ssmStatePrefix (W.ofLp q)
              (Function.update (Xseq W) j z) k) (Xseq W j) (dx j) := by
          have hG2 : DifferentiableAt ℝ (fun x' ↦ ssmStatePrefix (W.ofLp q) x' k) (Xseq W) :=
            (contDiff_ssmStatePrefix_right (m := 2) (W.ofLp q) k).differentiable (by decide) _
          have hdx_eq : dx = ∑ j : Fin ξ.len, Pi.single j (dx j) := by ext i; simp [Pi.single_apply]
          conv_lhs => rw [hdx_eq, map_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hG2' : HasFDerivAt (fun x' ↦ ssmStatePrefix (W.ofLp q) x' k)
              (fderiv ℝ (fun x' ↦ ssmStatePrefix (W.ofLp q) x' k) (Xseq W))
              (Function.update (Xseq W) j (Xseq W j)) := by
            rw [Function.update_eq_self]; exact hG2.hasFDerivAt
          have hc := HasFDerivAt.comp (Xseq W j) hG2'
            (hasFDerivAt_update (𝕜 := ℝ) (Xseq W) (Xseq W j))
          change _ = fderiv ℝ ((fun x' ↦ ssmStatePrefix (W.ofLp q) x' k) ∘
            Function.update (Xseq W) j) (Xseq W j) (dx j)
          rw [hc.fderiv, comp_apply]; congr 1; ext i; by_cases hij : i = j <;> simp [hij, pi_apply]
        have hsum_frob : ∀ (s : Finset (Fin ξ.len)) (f : Fin ξ.len → Matrix (Fin N) (Fin D) ℝ),
            frobeniusNorm (∑ j ∈ s, f j) ≤ ∑ j ∈ s, frobeniusNorm (f j) := fun s f ↦ by
          classical induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha]
            exact (frobeniusNorm_add_le _ _).trans (add_le_add le_rfl ih)
        have hcl : ∀ (x' : Fin ξ.len → EuclideanSpace ℝ (Fin D)) (r : ℕ),
            ssmStatePrefix (W.ofLp q) x' (ξ.len + r) = ssmStatePrefix (W.ofLp q) x' ξ.len := by
          intro x' r; induction r with
          | zero => rfl
          | succ r ihr =>
            rw [← Nat.add_assoc, ssmStatePrefix_succ_of_not_lt _ _ (by omega), ihr]
        have hterm : ∀ j : Fin ξ.len, frobeniusNorm (fderiv ℝ (fun z ↦ ssmStatePrefix (W.ofLp q)
            (Function.update (Xseq W) j z) k) (Xseq W j) (dx j)) ≤
            if j.val < min k ξ.len then
              MLam * ρ ^ (min k ξ.len - 1 - j.val) * (θ * ‖P‖) else 0 := fun j ↦ by
          by_cases hk : j.val < min k ξ.len
          · simp only [hk, ↓reduceIte]
            let t0 : Fin ξ.len := ⟨min k ξ.len - 1, by omega⟩
            have hst_eq : ∀ x', ssmStatePrefix (W.ofLp q) x' k =
                ssmHiddenState (W.ofLp q) x' t0 := fun x' ↦ by
              rw [ssmHiddenState_def, show t0.val + 1 = min k ξ.len by dsimp [t0]; omega]
              by_cases hks : k ≤ ξ.len
              · rw [min_eq_left hks]
              · rw [min_eq_right (le_of_not_ge hks), show k = ξ.len + (k - ξ.len) by omega]
                exact hcl x' _
            simp_rw [hst_eq]
            have hjt : j ≤ t0 := by change j.val ≤ min k ξ.len - 1; omega
            have hb := frobeniusNorm_fderiv_ssmHiddenState_update_le (hγ q) (hδ q) hS hI
              (Set.mem_singleton _) hjt (dx j)
            have hexp : Real.exp (-γ q * δ q) = ρ := rfl
            have ht0 : t0.val - j.val = min k ξ.len - 1 - j.val := rfl
            rw [hexp, ht0] at hb
            exact hb.trans (mul_le_mul (mul_le_mul_of_nonneg_right hLam_le (pow_nonneg hρ0 _))
              (hdx j) (norm_nonneg _) (by positivity))
          · simp only [hk, ↓reduceIte]
            have hkj : k ≤ j.val := by have := j.isLt; omega
            have hconst : (fun z ↦ ssmStatePrefix (W.ofLp q) (Function.update (Xseq W) j z) k) =
                fun _ ↦ ssmStatePrefix (W.ofLp q) (Xseq W) k :=
              funext fun z ↦ ssmStatePrefix_update_of_le (W.ofLp q) (Xseq W) j z hkj
            rw [hconst]; simp
        rw [hsum_dx]
        have hstep1 := (hsum_frob Finset.univ _).trans (Finset.sum_le_sum fun j _ ↦ hterm j)
        have hstep2 : (∑ j : Fin ξ.len, if j.val < min k ξ.len then
            MLam * ρ ^ (min k ξ.len - 1 - j.val) * (θ * ‖P‖) else 0) ≤
            MLam * (θ * ‖P‖) * (1 / (1 - ρ)) := by
          let S_f := Finset.univ.filter (fun j : Fin ξ.len ↦ j.val < min k ξ.len)
          have hfeq : (∑ j : Fin ξ.len, if j.val < min k ξ.len then
              MLam * ρ ^ (min k ξ.len - 1 - j.val) * (θ * ‖P‖) else 0) =
              MLam * (θ * ‖P‖) * ∑ j ∈ S_f, ρ ^ (min k ξ.len - 1 - j.val) := by
            rw [← Finset.sum_filter, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [hfeq]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hinj : Set.InjOn (fun j : Fin ξ.len ↦ min k ξ.len - 1 - j.val) S_f := by
            intro j₁ hj₁ j₂ hj₂ h
            have h1 : j₁.val < min k ξ.len := (Finset.mem_filter.mp hj₁).2
            have h2 : j₂.val < min k ξ.len := (Finset.mem_filter.mp hj₂).2
            dsimp at h; exact Fin.ext (by omega)
          have hgeom : (∑ j ∈ S_f, ρ ^ (min k ξ.len - 1 - j.val)) ≤
              ∑ r ∈ Finset.range (min k ξ.len), ρ ^ r := by
            rw [← Finset.sum_image hinj]
            exact Finset.sum_le_sum_of_subset_of_nonneg (fun r hr ↦ by
              rcases Finset.mem_image.mp hr with ⟨j, hj, rfl⟩
              have : j.val < min k ξ.len := (Finset.mem_filter.mp hj).2
              exact Finset.mem_range.mpr (by omega))
              fun _ _ _ ↦ pow_nonneg hρ0 _
          refine hgeom.trans ?_; rw [le_div_iff₀' h1ρ]
          have hgs : ∀ K : ℕ, (1 - ρ) * ∑ r ∈ Finset.range K, ρ ^ r = 1 - ρ ^ K := fun K ↦ by
            induction K with | zero => simp | succ K ihK =>
              rw [Finset.sum_range_succ, mul_add, ihK]; ring
          linarith [hgs (min k ξ.len), pow_nonneg hρ0 (min k ξ.len)]
        exact (hstep1.trans hstep2).trans_eq (by ring)
      rw [hsplit]; exact ((frobeniusNorm_add_le _ _).trans (add_le_add h1 h2)).trans_eq (by ring)
    have hSt_d2 : ∀ k : ℕ, frobeniusNorm (mlFderiv2 (St k) W U V) ≤
        (mlForcingE N D M_Delta M_B M_C M_A L_x γ δ q + MLam * Ω) / (1 - ρ) * ‖U‖ * ‖V‖ := by
      intro k
      set M_step := (mlForcingE N D M_Delta M_B M_C M_A L_x γ δ q + MLam * Ω) * ‖U‖ * ‖V‖
      have hE0 := mlForcingE_nonneg N D (M_C := M_C) hMD0 hMB0 hMA0 hLx (hγ q) (hδ q)
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
      refine prefix_geom_bound ξ.len (fun j ↦ frobeniusNorm (mlFderiv2 (St j) W U V)) ρ M_step
        hρ0 hρ1 (by positivity) (by simp [mlFderiv2, St, ssmStatePrefix_zero]) (fun j hj ↦ by
          have hEq : St (j + 1) = St j := funext fun Z' ↦ ssmStatePrefix_succ_of_not_lt _ _ hj
          rw [hEq]) (fun j hj ↦ ?_) k
      let jj : Fin ξ.len := ⟨j, hj⟩
      have hrec : mlFderiv2 (St (j + 1)) W U V =
          (Matrix.hadamard (mlFderiv2 (BarA jj) W U V) (St j W) +
            Matrix.hadamard (fderiv ℝ (BarA jj) W U) (fderiv ℝ (St j) W V) +
            Matrix.hadamard (fderiv ℝ (BarA jj) W V) (fderiv ℝ (St j) W U)) +
          Matrix.hadamard (BarA jj W) (mlFderiv2 (St j) W U V) + mlFderiv2 (BarBD jj) W U V := by
        ext n d; rw [← (deriv2At_mat W U V (hSt_c2 (j + 1)) n d).2.2.2]
        have hEq : ∀ Z', St (j + 1) Z' n d = BarA jj Z' n d * St j Z' n d + BarBD jj Z' n d :=
          fun Z' ↦ by simp [St, BarA, BarBD, Xtok, jj, ssmStatePrefix_succ_of_lt _ _ hj,
            Matrix.hadamard]
        simp_rw [mlFderiv2, hEq]
        exact (deriv2At_add (deriv2At_mul (deriv2At_mat W U V (hBarA_c2 jj) n d)
          (deriv2At_mat W U V (hSt_c2 j) n d)) (deriv2At_mat W U V (hBarBD_c2 jj) n d)).2.2.2.trans
          (by simp [Matrix.hadamard, mlFderiv2])
      have hH_j : frobeniusNorm (St j W) ≤ HR :=
        (frobeniusNorm_ssmStatePrefix_le (hγ q) (hδ q) hS hI (Set.mem_singleton _) j).trans hH_le
      have hT1 := (frobeniusNorm_hadamard_le _ _).trans (mul_le_mul (hBarA_d2 jj) hH_j
        (frobeniusNorm_nonneg _) (by positivity))
      have hT23 : ∀ P Q', frobeniusNorm (Matrix.hadamard (fderiv ℝ (BarA jj) W P)
          (fderiv ℝ (St j) W Q')) ≤ ρ * (MKD + M_A q * (L_x q + M_Delta q * θ)) * ‖P‖ *
            ((JR + MLam * θ / (1 - ρ)) * ‖Q'‖) := fun P Q' ↦
        (frobeniusNorm_hadamard_le _ _).trans (mul_le_mul (hBarA_d1 jj P) (hSt_d1 j Q')
          (frobeniusNorm_nonneg _) (by positivity))
      have hT4 := (frobeniusNorm_hadamard_le_norm_mul (BarA jj W) (mlFderiv2 (St j) W U V)).trans <|
        mul_le_mul_of_nonneg_right (norm_ssmBarA_multiLayer_le_mlRho q (hγ q) (hδ q) hStab hξ jj)
          (frobeniusNorm_nonneg _)
      rw [hrec]; refine (frob_add3 _ _ _ (frob_add3 _ _ _ hT1 (hT23 U V) (hT23 V U)) hT4
        (hBarBD_d2 jj)).trans_eq ?_
      dsimp only [M_step]; rw [mlForcingE_def]; dsimp only [ρ, θ, HR, JR, MKD, MLam]
      rw [mlEnvLambdaX_def]; ring
    have hout : mlFderiv2 (fun Z' ↦ multiLayerInput Z' ξ.inputs (m + 1) t) W U V =
        (Matrix.toEuclideanRectCLM (mlFderiv2 (St (t.val + 1)) W U V)ᵀ (VecC t W) +
          Matrix.toEuclideanRectCLM (fderiv ℝ (St (t.val + 1)) W U)ᵀ (fderiv ℝ (VecC t) W V) +
          Matrix.toEuclideanRectCLM (fderiv ℝ (St (t.val + 1)) W V)ᵀ (fderiv ℝ (VecC t) W U)) +
        Matrix.toEuclideanRectCLM (St (t.val + 1) W)ᵀ (mlFderiv2 (VecC t) W U V) := by
      ext d
      rw [← (deriv2At_piLp W U V (contDiff_pi.mp (contDiff_multiLayerInput_left ξ.inputs (m + 1)) t)
        d).2.2.2]
      have hEq : ∀ Z', (multiLayerInput Z' ξ.inputs (m + 1) t).ofLp d =
          ∑ n : Fin N, St (t.val + 1) Z' n d * (VecC t Z').ofLp n := fun Z' ↦ by
        rw [multiLayerInput_succ_of_lt _ _ hm', ssmOutput_ofLp, ssmHiddenState_def]
      simp_rw [mlFderiv2, hEq]
      exact (deriv2At_sum Finset.univ fun n _ ↦ deriv2At_mul
        (deriv2At_mat W U V (hSt_c2 (t.val + 1)) n d)
        (deriv2At_piLp W U V (hVecC_c2 t) n)).2.2.2.trans (by
        change _ = (((mlFderiv2 (St (t.val + 1)) W U V)ᵀ *ᵥ (VecC t W).ofLp) d +
          ((fderiv ℝ (St (t.val + 1)) W U)ᵀ *ᵥ (fderiv ℝ (VecC t) W V).ofLp) d +
          ((fderiv ℝ (St (t.val + 1)) W V)ᵀ *ᵥ (fderiv ℝ (VecC t) W U).ofLp) d) +
          ((St (t.val + 1) W)ᵀ *ᵥ (mlFderiv2 (VecC t) W U V).ofLp) d
        simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, ← Finset.sum_add_distrib,
          mlFderiv2, add_assoc])
    have hCW : ‖VecC t W‖ ≤ M_C q * L_x q := by
      rw [show VecC t W = Matrix.toEuclideanRectCLM (wC (W.ofLp q)) (Xtok t W) from rfl]
      exact norm_rect_le (hMC q) (hX_bnd t)
    have hHt : frobeniusNorm (St (t.val + 1) W) ≤ HR :=
      (frobeniusNorm_ssmStatePrefix_le (hγ q) (hδ q) hS hI (Set.mem_singleton _) (t.val + 1)).trans
        hH_le
    have hE0 := mlForcingE_nonneg N D (M_C := M_C) hMD0 hMB0 hMA0 hLx (hγ q) (hδ q)
    have hO1 := (norm_tr_rect _ (VecC t W)).trans (mul_le_mul (hSt_d2 (t.val + 1)) hCW
      (norm_nonneg _) (by positivity))
    have hO23 : ∀ P Q', ‖Matrix.toEuclideanRectCLM (fderiv ℝ (St (t.val + 1)) W P)ᵀ
        (fderiv ℝ (VecC t) W Q')‖ ≤ (JR + MLam * θ / (1 - ρ)) * ‖P‖ *
          ((L_x q + M_C q * θ) * ‖Q'‖) := fun P Q' ↦
      (norm_tr_rect _ _).trans (mul_le_mul (hSt_d1 (t.val + 1) P) ((hVecC_d12 t).1 Q')
        (norm_nonneg _) (by positivity))
    have hO4 := (norm_tr_rect _ _).trans (mul_le_mul hHt (hVecC_d12 t).2 (norm_nonneg _) hHR0)
    rw [hout, mlOmega_succ_of_lt _ _ _ _ _ _ _ _ _ hm']
    refine ((norm_add_le _ _).trans (add_le_add (norm_add3_le _ _ _ hO1 (hO23 U V) (hO23 V U))
      hO4)).trans_eq ?_
    change _ = (M_C q * L_x q * mlForcingE N D M_Delta M_B M_C M_A L_x γ δ q / (1 - ρ) +
      2 * (L_x q + M_C q * θ) * (JR + MLam * θ / (1 - ρ)) + 2 * HR * θ +
      mlEnvKappa N D M_Delta M_B M_C M_A L_x γ δ q * Ω) * ‖U‖ * ‖V‖
    rw [mlEnvKappa_def]; dsimp only [ρ, θ, Ω, HR, JR, MLam]; field_simp [h1ρ.ne']; ring
end PointwiseMultiLayer

/-- Continuity of the multi-layer sequence-loss gradient `W ↦ ∇_W 𝓛^{S,(Q)}(W; ξ)`. -/
theorem continuous_grad_multiLayerSeqLoss
    {ell : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ} {ξ : SeqPair D}
    (hell : ∀ t : Fin ξ.len, ContDiff ℝ 2 (fun y ↦ ell t.val y (ξ.targets t))) :
    Continuous (fun W : MultiLayerSSMWeights Q N D ↦ ∇ (fun V ↦ multiLayerSeqLoss ell V ξ) W) :=
  (contDiff_multiLayerSeqLoss hell).continuous_gradient (by decide)

/-- Operator-norm bound on the multi-layer sequence-loss Hessian. -/
theorem norm_fderiv_grad_multiLayerSeqLoss_le (hγ : ∀ q, 0 < γ q) (hδ : ∀ q, 0 < δ q)
    {ell : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ}
    {W : MultiLayerSSMWeights Q N D} (hStab : W ∈ multiLayerStabilitySet Q N D γ δ Z)
    (hLoss : MultiLayerLossRegularity ell Z W L_ell H_ell) (hIn : LayerTokenNormLe Z W L_x)
    (hMD : ∀ q, (wDelta (W.ofLp q)).l2OpNorm ≤ M_Delta q)
    (hMB : ∀ q, (wB (W.ofLp q)).l2OpNorm ≤ M_B q)
    (hMC : ∀ q, (wC (W.ofLp q)).l2OpNorm ≤ M_C q) (hMA : ∀ q, ‖vecA (W.ofLp q)‖ ≤ M_A q)
    {ξ : SeqPair D} (hξ : ξ ∈ Z) :
    ‖fderiv ℝ (∇ (fun V ↦ multiLayerSeqLoss ell V ξ)) W‖ ≤
      multiLayerSmoothConst N D M_Delta M_B M_C M_A L_ell H_ell L_x γ δ := by
  rcases hLoss with ⟨hLell, hHell, hellC2, hellBnd⟩
  have hlen1 := (hIn.2 ξ hξ).1
  have hlen_pos : (0 : ℝ) < ξ.len := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  set L := multiLayerSmoothConst N D M_Delta M_B M_C M_A L_ell H_ell L_x γ δ
  have hL0 := multiLayerSmoothConst_nonneg N D (fun q ↦ (Matrix.l2OpNorm_nonneg _).trans (hMD q))
    (fun q ↦ (Matrix.l2OpNorm_nonneg _).trans (hMB q))
    (fun q ↦ (Matrix.l2OpNorm_nonneg _).trans (hMC q)) (fun q ↦ (norm_nonneg _).trans (hMA q))
    hLell.le hHell.le (fun q ↦ (hIn.1 q).le) hγ hδ
  let ϕ : MultiLayerSSMWeights Q N D → ℝ := fun V ↦ multiLayerSeqLoss ell V ξ
  have hϕ : ContDiff ℝ 2 ϕ := contDiff_multiLayerSeqLoss (hellC2 ξ hξ)
  refine ContinuousLinearMap.opNorm_le_bound _ hL0 fun V ↦ ?_
  set U := fderiv ℝ (∇ ϕ) W V
  let ϕ_t (t : Fin ξ.len) (Z' : MultiLayerSSMWeights Q N D) :=
    ell t.val (multiLayerFinalOutput Z' ξ.inputs t) (ξ.targets t)
  have htoken : ∀ t : Fin ξ.len, |mlFderiv2 (ϕ_t t) W U V| ≤ L * ‖U‖ * ‖V‖ := fun t ↦ by
    let g : EuclideanSpace ℝ (Fin D) → ℝ := fun y ↦ ell t.val y (ξ.targets t)
    let y : MultiLayerSSMWeights Q N D → EuclideanSpace ℝ (Fin D) :=
      fun Z' ↦ multiLayerFinalOutput Z' ξ.inputs t
    have hg : ContDiff ℝ 2 g := hellC2 ξ hξ t
    have hy : ContDiff ℝ 2 y := contDiff_multiLayerFinalOutput_left ξ.inputs t
    have h1 : ∀ Z', fderiv ℝ (ϕ_t t) Z' U = ⟪∇ g (y Z'), fderiv ℝ y Z' U⟫ := fun Z' ↦ by
      change fderiv ℝ (g ∘ y) Z' U = _
      rw [fderiv_comp Z' (c2Diff hg (y Z')) (c2Diff hy Z'), comp_apply,
        ← toDual_gradient (f := g) (x := y Z'), InnerProductSpace.toDual_apply_apply]
    have hF1 : HasFDerivAt (fun Z' ↦ ∇ g (y Z')) ((fderiv ℝ (∇ g) (y W)).comp (fderiv ℝ y W)) W :=
      ((hg.gradient_right (m := 1) (by decide)).differentiable one_ne_zero (y W)).hasFDerivAt.comp
        W (c2Diff hy W).hasFDerivAt
    have hd2_eq : mlFderiv2 (ϕ_t t) W U V =
        ⟪∇ g (y W), mlFderiv2 y W U V⟫ + ⟪fderiv ℝ (∇ g) (y W) (fderiv ℝ y W V),
          fderiv ℝ y W U⟫ := by
      change fderiv ℝ (fun Z' ↦ fderiv ℝ (ϕ_t t) Z' U) W V = _; simp_rw [h1]
      rw [(hF1.inner ℝ (diffF2 hy W U).hasFDerivAt).fderiv]; rfl
    have hdy : ∀ P, ‖fderiv ℝ y W P‖ ≤
        mlTheta N D M_Delta M_B M_C M_A L_x γ δ Q * ‖P‖ := fun P ↦ by
      simp_rw [y, multiLayerFinalOutput_def]
      exact d1_multiLayerInput_norm_le hγ hδ hStab hIn hMD hMB hMC hMA hξ P le_rfl t
    have hd2y : ‖mlFderiv2 y W U V‖ ≤
        mlOmega N D M_Delta M_B M_C M_A L_x γ δ Q * ‖U‖ * ‖V‖ := by
      simp_rw [mlFderiv2, y, multiLayerFinalOutput_def]
      exact d2_multiLayerInput_le hγ hδ hStab hIn hMD hMB hMC hMA hξ U V Q le_rfl t
    have hcs := (abs_real_inner_le_norm (fderiv ℝ (∇ g) (y W) (fderiv ℝ y W V))
      (fderiv ℝ y W U)).trans (mul_le_mul_of_nonneg_right
        ((fderiv ℝ (∇ g) (y W)).le_opNorm (fderiv ℝ y W V)) (norm_nonneg _))
    have hA := hcs.trans (mul_le_mul ((mul_le_mul_of_nonneg_right (hellBnd ξ hξ t).2
      (norm_nonneg _)).trans (mul_le_mul_of_nonneg_left (hdy V) hHell.le)) (hdy U)
      (norm_nonneg _) (mul_nonneg hHell.le ((norm_nonneg _).trans (hdy V))))
    have hB := (abs_real_inner_le_norm (∇ g (y W)) (mlFderiv2 y W U V)).trans
      (mul_le_mul (hellBnd ξ hξ t).1 hd2y (norm_nonneg _) hLell.le)
    rw [hd2_eq, add_comm]; refine ((abs_add_le _ _).trans (add_le_add hA hB)).trans_eq ?_
    dsimp only [L]; rw [multiLayerSmoothConst_def]; ring
  have hsum2 : mlFderiv2 ϕ W U V =
      (1 / (ξ.len : ℝ)) * ∑ t : Fin ξ.len, mlFderiv2 (ϕ_t t) W U V := by
    have h := (deriv2At_mul (deriv2At_const W U V (1 / (ξ.len : ℝ))) (deriv2At_sum Finset.univ
      fun t _ ↦ (⟨(hellC2 ξ hξ t).comp (contDiff_multiLayerFinalOutput_left ξ.inputs t), rfl, rfl,
        rfl⟩ : deriv2At W U V (ϕ_t t) _ _ _))).2.2.2
    simpa [ϕ, multiLayerSeqLoss_def, ϕ_t] using h
  have hid : mlFderiv2 ϕ W U V = ‖U‖ ^ 2 := by
    have hdual : ∀ Z', fderiv ℝ ϕ Z' U = ⟪∇ ϕ Z', U⟫ := fun Z' ↦ by
      rw [← toDual_gradient (f := ϕ) (x := Z'), InnerProductSpace.toDual_apply_apply]
    change fderiv ℝ (fun Z' ↦ fderiv ℝ ϕ Z' U) W V = _; simp_rw [hdual]
    rw [(((hϕ.gradient_right (m := 1) (by decide)).differentiable one_ne_zero W).hasFDerivAt.inner ℝ
      (hasFDerivAt_const U W)).fderiv]; simp [U]
  have hb : ‖U‖ ^ 2 ≤ L * ‖U‖ * ‖V‖ := by
    rw [← abs_of_nonneg (sq_nonneg ‖U‖), ← hid, hsum2, abs_mul, abs_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun t _ ↦ htoken t)) (by positivity)).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hlen_pos.ne']
  by_cases hU : ‖U‖ = 0
  · rw [hU]; positivity
  · have := lt_of_le_of_ne (norm_nonneg U) (Ne.symm hU); nlinarith
end SecondOrder
end Papers.arxiv_2610_02659
