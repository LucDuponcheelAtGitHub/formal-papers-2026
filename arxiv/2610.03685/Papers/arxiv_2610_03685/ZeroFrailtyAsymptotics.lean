module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silvio C. Patricio, "Boundary inference for
   the Makeham term in mortality models", arXiv:2610.03685 (v2),
   https://arxiv.org/abs/2610.03685v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_03685.ZeroFrailtyGeometry
public import Papers.arxiv_2610_03685.QuadraticRate

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Papers.arxiv_2610_03685.MainTheorem
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Joint Zero-Frailty Boundary Asymptotics

Joint boundary coordinate bridge (`etaVec`, `consGammaEta`), `JointBoundaryAssumptions`, explicit
quadrant maximizer `quadrantArgmax`, and weak convergence `T →_d T_0(W)` under `(κ_0, γ_0) = (0,
0)`.

## Source correspondence

* Section 2.5, Appendix D.1, and
  Appendix D.2 in `main.tex`
  (`arXiv:2610.03685v2`).

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2610_03685

/-! ### 0. Private Helpers -/

section Helpers
private abbrev E (k : ℕ) := EuclideanSpace ℝ (Fin k)
private abbrev E2 := E 2
private abbrev P0 {m p : ℕ} (M : MakehamModel m p) (n : ℕ) := poissonExperiment M n 0 M.theta0
private abbrev clm {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) := Matrix.toEuclideanCLM (𝕜 := ℝ) A
private abbrev lp2 (f : Fin 2 → ℝ) : E2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm f
private abbrev TightNorm {m p : ℕ} (M : MakehamModel m p) {α : Type*} [Norm α]
    (X : ℕ → (Fin m → ℕ) → α) : Prop :=
  ∀ δ, 0 < δ → ∃ K, 0 < K ∧ ∀ᶠ n in atTop, (P0 M n).real {d | K ≤ ‖X n d‖} < δ
private lemma fin12 (q : ℕ) : ((1 : Fin (1 + q + 1)) : ℕ) = 1 :=
  (Fin.coe_ofNat_eq_mod _ _).trans (Nat.mod_eq_of_lt (by omega))
private lemma eq_of_one_add_apply {q : ℕ} {x y : E (1 + q)} (h0 : x 0 = y 0)
    (hs : ∀ j : Fin q, x ⟨1 + j.1, by omega⟩ = y ⟨1 + j.1, by omega⟩) : x = y := by
  ext k; by_cases hk : 1 ≤ k.1
  · have hk' : (⟨1 + (⟨k.1 - 1, by omega⟩ : Fin q).1, by omega⟩ : Fin (1 + q)) = k :=
      Fin.ext (by dsimp; omega)
    simpa [hk'] using hs ⟨k.1 - 1, by omega⟩
  · simpa [show k = 0 from Fin.ext ((Nat.lt_one_iff.mp (not_le.mp hk)).trans
      (Fin.val_zero _).symm)] using h0
private lemma norm_lp2_le_add (a b : ℝ) : ‖lp2 ![a, b]‖ ≤ |a| + |b| :=
  (abs_le_of_sq_le_sq' (by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]
    nlinarith [sq_abs a, sq_abs b, abs_nonneg a, abs_nonneg b]) (by positivity)).2
private lemma tendsto_union_two {m p : ℕ} {M : MakehamModel m p} {A B C : ℕ → Set (Fin m → ℕ)}
    (hA : Tendsto (fun n ↦ (P0 M n).real (A n)) atTop (𝓝 0))
    (hB : Tendsto (fun n ↦ (P0 M n).real (B n)) atTop (𝓝 0))
    (hsub : ∀ᶠ n in atTop, C n ⊆ A n ∪ B n) :
    Tendsto (fun n ↦ (P0 M n).real (C n)) atTop (𝓝 0) :=
  squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg)
    (hsub.mono fun _ hn ↦ (measureReal_mono hn).trans (measureReal_union_le _ _))
    (by simpa using hA.add hB)
private lemma tendsto_union_three {m p : ℕ} {M : MakehamModel m p} {A B C D : ℕ → Set (Fin m → ℕ)}
    (hA : Tendsto (fun n ↦ (P0 M n).real (A n)) atTop (𝓝 0))
    (hB : Tendsto (fun n ↦ (P0 M n).real (B n)) atTop (𝓝 0))
    (hC : Tendsto (fun n ↦ (P0 M n).real (C n)) atTop (𝓝 0))
    (hsub : ∀ᶠ n in atTop, D n ⊆ A n ∪ B n ∪ C n) :
    Tendsto (fun n ↦ (P0 M n).real (D n)) atTop (𝓝 0) :=
  tendsto_union_two (tendsto_union_two hA hB (.of_forall fun _ ↦ Subset.rfl)) hC hsub
private lemma clm_mul_inv {k} {A : Matrix (Fin k) (Fin k) ℝ} (h : A.PosDef) (x : E k) :
    clm A (clm A⁻¹ x) = x :=
  Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply h.det_pos.ne' x
private lemma dot_mulVec_inner {k} (A : Matrix (Fin k) (Fin k) ℝ) (x : E k) :
    x.ofLp ⬝ᵥ A.mulVec x.ofLp = ⟪x, clm A x⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanCLM_apply,
    Matrix.toLpLin_apply, dotProduct]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
private lemma inner_clm_nonneg {k} {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosSemidef) (x : E k) :
    0 ≤ ⟪x, clm A x⟫ := by simpa [dot_mulVec_inner] using hA.dotProduct_mulVec_nonneg x.ofLp
private lemma inner_clm_symm {k} {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.IsSymm) (x y : E k) :
    ⟪x, clm A y⟫ = ⟪y, clm A x⟫ := by
  simp only [Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by rw [hA.apply j l]; ring
private lemma two_mul_quadrantQuad_eq_sq {K : Matrix (Fin 2) (Fin 2) ℝ} (hK : K.PosDef)
    (w z : E2) :
    2 * quadrantQuad K w z = ⟪w, clm K⁻¹ w⟫ - ⟪z - clm K⁻¹ w, clm K (z - clm K⁻¹ w)⟫ := by
  let zu := clm K⁻¹ w; have hKzu := clm_mul_inv hK w
  have hKs : K.IsSymm := by simpa [Matrix.IsSymm] using hK.isHermitian.eq
  rw [quadrantQuad_def, inner_sub_left, map_sub, inner_sub_right, inner_sub_right, hKzu,
    inner_clm_symm hKs zu z, hKzu, real_inner_comm zu w]; ring
private lemma two_mul_quadrantQuad_edge (K : Matrix (Fin 2) (Fin 2) ℝ) (w : E2) (t : ℝ) :
    2 * quadrantQuad K w (lp2 ![t, 0]) = 2 * t * w 0 - t ^ 2 * K 0 0 ∧
    2 * quadrantQuad K w (lp2 ![0, t]) = 2 * t * w 1 - t ^ 2 * K 1 1 := by
  constructor <;> (rw [quadrantQuad_def]; simp [PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, Fin.sum_univ_two, Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct]; ring)
private lemma oneD_quad_le {a b t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    2 * t * b - t ^ 2 * a ≤ (max b 0) ^ 2 / a := by
  rcases le_or_gt b 0 with hb | hb
  · rw [max_eq_right hb, zero_pow two_ne_zero, zero_div]; nlinarith [sq_nonneg t]
  · rw [max_eq_left hb.le]; nlinarith [mul_nonneg ha.le (sq_nonneg (t - b / a)),
      show b ^ 2 / a - (2 * t * b - t ^ 2 * a) = a * (t - b / a) ^ 2 by field_simp [ha.ne']; ring]
private lemma oneD_quad_eq {a : ℝ} (ha : 0 < a) (b : ℝ) :
    0 ≤ max b 0 / a ∧ 2 * (max b 0 / a) * b - (max b 0 / a) ^ 2 * a = (max b 0) ^ 2 / a :=
  ⟨div_nonneg (le_max_right _ _) ha.le, by rcases le_or_gt b 0 with hb | hb <;>
    [simp [max_eq_right hb]; (rw [max_eq_left hb.le]; field_simp [ha.ne']; ring)]⟩
private lemma tendsto_prob_div_sqrt_ge_zero {m p : ℕ} (M : MakehamModel m p)
    {T : ℕ → (Fin m → ℕ) → ℝ}
    (hT : ∀ δ, 0 < δ → ∃ K, 0 < K ∧ ∀ᶠ n in atTop, (P0 M n).real {d | K ≤ T n d} < δ)
    {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n ↦ (P0 M n).real {d | r ≤ T n d / Real.sqrt (n : ℝ)}) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro δ hδ; obtain ⟨K, _, hev_T⟩ := hT δ hδ
  have hev_r := ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
    hr).eventually (eventually_gt_atTop K)
  obtain ⟨N, hN⟩ := ((eventually_ge_atTop 1).and (hev_T.and hev_r)).exists_forall_of_atTop
  refine ⟨N, fun n hn ↦ let ⟨hn1, hTn, hKr⟩ := hN n hn; ?_⟩
  simpa [Real.dist_eq, abs_of_nonneg measureReal_nonneg] using (measureReal_mono fun d hd ↦
    hKr.le.trans ((le_div_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn1))).mp hd)).trans_lt hTn
private lemma tight_norm_op {m p : ℕ} {M : MakehamModel m p} {α β : Type*} [Norm α] [Norm β]
    {X : ℕ → (Fin m → ℕ) → α} {Y : ℕ → (Fin m → ℕ) → β} (hX : TightNorm M X)
    (C : ℝ) (hC : 0 < C) (hXY : ∀ n d, ‖Y n d‖ ≤ C * ‖X n d‖) : TightNorm M Y := by
  intro δ hδ; obtain ⟨K, hK, hev⟩ := hX δ hδ
  exact ⟨C * K, mul_pos hC hK, hev.mono fun n hn ↦ (measureReal_mono fun d hd ↦
    le_of_mul_le_mul_left ((Set.mem_ofPred_eq.mp hd).trans (hXY n d)) hC).trans_lt hn⟩
private lemma tight_norm_pair {m p : ℕ} {M : MakehamModel m p} {α β γ : Type*} [Norm α] [Norm β]
    [Norm γ] {X : ℕ → (Fin m → ℕ) → α} {Y : ℕ → (Fin m → ℕ) → β} (Z : ℕ → (Fin m → ℕ) → γ)
    (hX : TightNorm M X) (hY : TightNorm M Y) (c₁ c₂ : ℝ) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hZ : ∀ n d, ‖Z n d‖ ≤ c₁ * ‖X n d‖ + c₂ * ‖Y n d‖ + 1) : TightNorm M Z := by
  intro δ hδ; obtain ⟨K₁, _, h₁⟩ := hX (δ / 2) (by positivity)
  obtain ⟨K₂, _, h₂⟩ := hY (δ / 2) (by positivity)
  refine ⟨c₁ * K₁ + c₂ * K₂ + 2, by positivity, ?_⟩
  filter_upwards [h₁, h₂] with n hn₁ hn₂
  refine (measureReal_mono fun d hd ↦ ?_).trans_lt
    ((measureReal_union_le {d | K₁ ≤ ‖X n d‖} {d | K₂ ≤ ‖Y n d‖}).trans_lt (by linarith))
  simp only [Set.mem_ofPred_eq, Set.mem_union] at hd ⊢; by_contra! hlt
  linarith [mul_le_mul_of_nonneg_left hlt.1.le hc₁, mul_le_mul_of_nonneg_left hlt.2.le hc₂,
    hZ n d]
end Helpers
/-! ### 1. Coordinate Bridge and Joint Boundary Assumptions -/

section JointBoundaryDefs
variable {m q : ℕ}
/-- Extract the `q` interior nuisance coordinates `η ∈ ℝ^q` from `θ = (γ, η^⊤)^⊤ ∈ ℝ^{1+q}`. -/
def etaVec {q : ℕ} (θ : EuclideanSpace ℝ (Fin (1 + q))) : EuclideanSpace ℝ (Fin q) :=
  (WithLp.equiv 2 (Fin q → ℝ)).symm fun j : Fin q ↦ θ ⟨1 + j.1, by omega⟩
theorem etaVec_def {q : ℕ} (θ : EuclideanSpace ℝ (Fin (1 + q))) :
    etaVec θ = (WithLp.equiv 2 (Fin q → ℝ)).symm fun j : Fin q ↦ θ ⟨1 + j.1, by omega⟩ := by
  dsimp only [etaVec]
@[simp] theorem etaVec_apply {q : ℕ} (θ : EuclideanSpace ℝ (Fin (1 + q))) (j : Fin q) :
    etaVec θ j = θ ⟨1 + j.1, by omega⟩ := by rw [etaVec_def]; rfl
/-- Concatenate boundary frailty `γ : ℝ` and interior nuisance `η ∈ ℝ^q` into `ℝ^{1+q}`. -/
def consGammaEta {q : ℕ} (γ : ℝ) (η : EuclideanSpace ℝ (Fin q)) :
    EuclideanSpace ℝ (Fin (1 + q)) :=
  (WithLp.equiv 2 (Fin (1 + q) → ℝ)).symm fun k : Fin (1 + q) ↦
    if hk : 1 ≤ k.1 then η ⟨k.1 - 1, by omega⟩ else γ
theorem consGammaEta_def {q : ℕ} (γ : ℝ) (η : EuclideanSpace ℝ (Fin q)) :
    consGammaEta γ η = (WithLp.equiv 2 (Fin (1 + q) → ℝ)).symm fun k : Fin (1 + q) ↦
      if hk : 1 ≤ k.1 then η ⟨k.1 - 1, by omega⟩ else γ := by dsimp only [consGammaEta]
@[simp] theorem consGammaEta_zero {q : ℕ} (γ : ℝ) (η : EuclideanSpace ℝ (Fin q)) :
    consGammaEta γ η 0 = γ := by rw [consGammaEta_def]; simp
@[simp] theorem consGammaEta_succ {q : ℕ} (γ : ℝ) (η : EuclideanSpace ℝ (Fin q)) (j : Fin q) :
    consGammaEta γ η ⟨1 + j.1, by omega⟩ = η j := by
  rw [consGammaEta_def]; simp only [WithLp.equiv_symm_apply_ofLp]
  split_ifs <;> [exact congrArg η (Fin.ext (by dsimp; omega)); omega]
@[simp] theorem etaVec_consGammaEta {q : ℕ} (γ : ℝ) (η : EuclideanSpace ℝ (Fin q)) :
    etaVec (consGammaEta γ η) = η := by ext j; simp
@[simp] theorem consGammaEta_zero_etaVec {q : ℕ} (θ : EuclideanSpace ℝ (Fin (1 + q))) :
    consGammaEta (θ 0) (etaVec θ) = θ :=
  eq_of_one_add_apply (by simp) fun j ↦ by simp
private lemma join2_eq_consVec_consGammaEta {q : ℕ} (z : E2) (t : E q) :
    join2 z t = consVec (z 0) (consGammaEta (z 1) t) := by
  ext k
  refine Fin.cases (by simp) (fun k ↦ ?_) k
  rw [consVec_succ]
  by_cases hk : 1 ≤ k.1
  · let j : Fin q := ⟨k.1 - 1, by omega⟩
    rw [show k = ⟨1 + j.1, by omega⟩ from Fin.ext (by dsimp [j]; omega), consGammaEta_succ,
      show (⟨1 + j.1, by omega⟩ : Fin (1 + q)).succ = ⟨2 + j.1, by omega⟩ from
        Fin.ext (by dsimp [j]; omega), join2_tail]
  · rw [show k = 0 from Fin.ext ((Nat.lt_one_iff.mp (not_le.mp hk)).trans (Fin.val_zero _).symm),
      consGammaEta_zero, show (0 : Fin (1 + q)).succ = 1 from Fin.ext (fin12 q).symm, join2_one]
private lemma continuous_consGammaEta {q : ℕ} :
    Continuous (fun p : ℝ × E q ↦ consGammaEta p.1 p.2) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦ by
    by_cases hk : 1 ≤ k.1 <;> simp only [hk, ↓reduceDIte]
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (⟨k.1 - 1, by omega⟩ : Fin q)).continuous.comp
        continuous_snd
    · exact continuous_fst)
/-- Standing regularity conditions `(A1)`--`(A4)` at the joint boundary `(κ_0, γ_0) = (0, 0)`
with nuisance parameter `η = (η_1, …, η_q)^⊤` lying in the interior of `etaSet` and bounded
nonnegative frailty `γ ∈ [0, gammaBar]`. -/
structure JointBoundaryAssumptions {m q : ℕ} (M : MakehamModel m (1 + q)) (gammaBar : ℝ)
    (etaSet : Set (EuclideanSpace ℝ (Fin q))) (kappa_hat : ℕ → (Fin m → ℕ) → ℝ)
    (theta_hat θ0_hat : ℕ → (Fin m → ℕ) → EuclideanSpace ℝ (Fin (1 + q))) : Prop where
  /-- Positivity of the upper bound `gammaBar > 0` on the boundary nuisance parameter `γ`. -/
  gammaBar_pos : 0 < gammaBar
  /-- True null boundary condition `γ_0 = 0` (`M.theta0 0 = 0`). -/
  gamma0_eq_zero : M.theta0 0 = 0
  /-- Compactness of the interior nuisance parameter set `etaSet ⊆ ℝ^q`. -/
  etaSet_compact : IsCompact etaSet
  /-- Interiority `η_0 ∈ interior etaSet` of the remaining nuisance parameters. -/
  eta0_mem_interior : etaVec M.theta0 ∈ interior etaSet
  /-- Product structure `𝒯 = [0, gammaBar] × etaSet` under `(γ, η)`. -/
  paramSet_eq : M.paramSet = {θ | θ 0 ∈ Set.Icc 0 gammaBar ∧ etaVec θ ∈ etaSet}
  /-- Continuity of each `h_i(θ)` on `M.paramSet`. -/
  h_continuousOn : ∀ i : Fin m, ContinuousOn (M.h i) M.paramSet
  /-- Global parameter identification on `[0, M.kappaBar] × M.paramSet`. -/
  identifiable : ∀ κ₁ ∈ Set.Icc 0 M.kappaBar, ∀ θ₁ ∈ M.paramSet,
    ∀ κ₂ ∈ Set.Icc 0 M.kappaBar, ∀ θ₂ ∈ M.paramSet,
    (∀ i : Fin m, totalHazard M κ₁ θ₁ i = totalHazard M κ₂ θ₂ i) → κ₁ = κ₂ ∧ θ₁ = θ₂
  /-- Uniform strictly positive lower bound `ε > 0` on `κ + h_i(θ)`. -/
  hazard_pos_lower : ∃ ε : ℝ, 0 < ε ∧ ∀ i : Fin m,
    ∀ κ ∈ Set.Icc 0 M.kappaBar, ∀ θ ∈ M.paramSet, ε ≤ totalHazard M κ θ i
  /-- Three-times continuous differentiability of `h_i` near `M.theta0`. -/
  h_contDiff : ∃ U ∈ 𝓝 M.theta0, ∀ i : Fin m, ContDiffOn ℝ 3 (M.h i) U
  /-- Positive definiteness of the normalized Fisher information matrix `I`. -/
  fisherInfo_posDef : (fisherInfoMatrix M).PosDef
  /-- Measurability of the restricted estimator `θ0_hat n`. -/
  θ0_hat_measurable : ∀ n : ℕ, Measurable (θ0_hat n)
  /-- Range membership `θ0_hat n d ∈ M.paramSet`. -/
  θ0_hat_mem : ∀ (n : ℕ) (d : Fin m → ℕ), θ0_hat n d ∈ M.paramSet
  /-- `o_P(1)` approximate maximization of `ℓ_n(0, ·)` over `M.paramSet` by `θ0_hat n`. -/
  θ0_hat_approxMax : ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n : ℕ ↦ (poissonExperiment M n 0 M.theta0).real
      {d : Fin m → ℕ | ∃ θ ∈ M.paramSet, logLik M n 0 (θ0_hat n d) d + ε ≤ logLik M n 0 θ d})
      atTop (𝓝 0)
  /-- Measurability of the unrestricted Makeham estimator `kappa_hat n`. -/
  kappa_hat_measurable : ∀ n : ℕ, Measurable (kappa_hat n)
  /-- Measurability of the unrestricted nuisance estimator `theta_hat n`. -/
  theta_hat_measurable : ∀ n : ℕ, Measurable (theta_hat n)
  /-- Range membership `kappa_hat n d ∈ [0, M.kappaBar]`. -/
  kappa_hat_mem : ∀ (n : ℕ) (d : Fin m → ℕ), kappa_hat n d ∈ Set.Icc 0 M.kappaBar
  /-- Range membership `theta_hat n d ∈ M.paramSet`. -/
  theta_hat_mem : ∀ (n : ℕ) (d : Fin m → ℕ), theta_hat n d ∈ M.paramSet
  /-- `o_P(1)` approximate maximization of `ℓ_n` over `[0, M.kappaBar] × M.paramSet`. -/
  full_hat_approxMax : ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n : ℕ ↦ (poissonExperiment M n 0 M.theta0).real
      {d : Fin m → ℕ | ∃ κ ∈ Set.Icc 0 M.kappaBar, ∃ θ ∈ M.paramSet,
        logLik M n (kappa_hat n d) (theta_hat n d) d + ε ≤ logLik M n κ θ d})
      atTop (𝓝 0)
theorem JointBoundaryAssumptions.paramSet_compact {M : MakehamModel m (1 + q)} {gammaBar : ℝ}
    {etaSet : Set (EuclideanSpace ℝ (Fin q))} {kappa_hat theta_hat θ0_hat}
    (hA : JointBoundaryAssumptions M gammaBar etaSet kappa_hat theta_hat θ0_hat) :
    IsCompact M.paramSet := by
  rw [show M.paramSet = (fun p : ℝ × E q ↦ consGammaEta p.1 p.2) ''
      (Set.Icc 0 gammaBar ×ˢ etaSet) from by
    rw [hA.paramSet_eq]; ext θ; exact ⟨fun h ↦ ⟨(θ 0, etaVec θ), h, consGammaEta_zero_etaVec θ⟩,
      fun ⟨_, h, heq⟩ ↦ heq ▸ by simpa using h⟩]
  exact (isCompact_Icc.prod hA.etaSet_compact).image continuous_consGammaEta
theorem JointBoundaryAssumptions.theta0_mem {M : MakehamModel m (1 + q)} {gammaBar : ℝ}
    {etaSet : Set (EuclideanSpace ℝ (Fin q))} {kappa_hat theta_hat θ0_hat}
    (hA : JointBoundaryAssumptions M gammaBar etaSet kappa_hat theta_hat θ0_hat) :
    M.theta0 ∈ M.paramSet :=
  hA.paramSet_eq ▸ ⟨⟨hA.gamma0_eq_zero.symm.le, hA.gamma0_eq_zero ▸ hA.gammaBar_pos.le⟩,
    interior_subset hA.eta0_mem_interior⟩
theorem JointBoundaryAssumptions.h_theta0_pos {M : MakehamModel m (1 + q)} {gammaBar : ℝ}
    {etaSet : Set (EuclideanSpace ℝ (Fin q))} {kappa_hat theta_hat θ0_hat}
    (hA : JointBoundaryAssumptions M gammaBar etaSet kappa_hat theta_hat θ0_hat) :
    ∀ i : Fin m, 0 < M.h i M.theta0 := fun i ↦
  let ⟨_, hε, hl⟩ := hA.hazard_pos_lower
  by simpa using hε.trans_le (hl i 0 ⟨le_rfl, M.kappaBar_pos.le⟩ M.theta0 hA.theta0_mem)
end JointBoundaryDefs

/-! ### 2. Constrained Quadrant Maximizer `quadrantArgmax` -/

section QuadrantArgmax
/-- Explicit maximizer of `z ↦ quadrantQuad K w z` over the nonnegative quadrant `{z | 0 ≤ z 0 ∧
0 ≤ z 1}`. -/
def quadrantArgmax (K : Matrix (Fin 2) (Fin 2) ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  let zu := Matrix.toEuclideanCLM (𝕜 := ℝ) K⁻¹ w
  let A₁ := (max (w 0) 0) ^ 2 / K 0 0; let A₂ := (max (w 1) 0) ^ 2 / K 1 1
  if 0 ≤ zu 0 ∧ 0 ≤ zu 1 then zu
  else if A₂ ≤ A₁ then (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![max (w 0) 0 / K 0 0, 0]
  else (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, max (w 1) 0 / K 1 1]
theorem quadrantArgmax_def (K : Matrix (Fin 2) (Fin 2) ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    quadrantArgmax K w =
      let zu := Matrix.toEuclideanCLM (𝕜 := ℝ) K⁻¹ w
      let A₁ := (max (w 0) 0) ^ 2 / K 0 0; let A₂ := (max (w 1) 0) ^ 2 / K 1 1
      if 0 ≤ zu 0 ∧ 0 ≤ zu 1 then zu
      else if A₂ ≤ A₁ then (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![max (w 0) 0 / K 0 0, 0]
      else (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, max (w 1) 0 / K 1 1] := by
  dsimp only [quadrantArgmax]
theorem quadrantArgmax_nonneg_zero {K : Matrix (Fin 2) (Fin 2) ℝ} (hK : K.PosDef)
    (w : EuclideanSpace ℝ (Fin 2)) : 0 ≤ quadrantArgmax K w 0 := by
  rw [quadrantArgmax_def]; dsimp only; split_ifs with hzu _
  exacts [hzu.1, div_nonneg (le_max_right _ _) (hK.diag_pos (i := 0)).le, by simp]
theorem quadrantArgmax_nonneg_one {K : Matrix (Fin 2) (Fin 2) ℝ} (hK : K.PosDef)
    (w : EuclideanSpace ℝ (Fin 2)) : 0 ≤ quadrantArgmax K w 1 := by
  rw [quadrantArgmax_def]; dsimp only; split_ifs with hzu _
  exacts [hzu.2, by simp, div_nonneg (le_max_right _ _) (hK.diag_pos (i := 1)).le]
theorem norm_quadrantArgmax_le {K : Matrix (Fin 2) (Fin 2) ℝ} (hK : K.PosDef) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : EuclideanSpace ℝ (Fin 2), ‖quadrantArgmax K w‖ ≤ C * ‖w‖ := by
  have h0 : 0 < K 0 0 := hK.diag_pos; have h1 : 0 < K 1 1 := hK.diag_pos
  let C := ‖clm K⁻¹‖ + (K 0 0)⁻¹ + (K 1 1)⁻¹ + 1
  refine ⟨C, by positivity, fun w ↦ ?_⟩
  have hb {k : ℝ} (hk : 0 < k) (hc : k⁻¹ ≤ C) (i : Fin 2) : |max (w i) 0 / k| ≤ C * ‖w‖ := by
    rw [abs_of_nonneg (div_nonneg (le_max_right _ _) hk.le), div_eq_inv_mul]
    exact (mul_le_mul_of_nonneg_left ((max_le (le_abs_self _) (abs_nonneg _)).trans
      (PiLp.norm_apply_le w i)) (inv_pos.mpr hk).le).trans
      (mul_le_mul_of_nonneg_right hc (norm_nonneg w))
  rw [quadrantArgmax_def]; dsimp only; split_ifs
  · exact (clm K⁻¹ |>.le_opNorm w).trans (mul_le_mul_of_nonneg_right
      (by dsimp only [C]; linarith [inv_pos.mpr h0, inv_pos.mpr h1]) (norm_nonneg w))
  · exact (norm_lp2_le_add _ 0).trans (by
      simpa using hb h0 (by dsimp only [C]; linarith [norm_nonneg (clm K⁻¹), inv_pos.mpr h1]) 0)
  · exact (norm_lp2_le_add 0 _).trans (by
      simpa using hb h1 (by dsimp only [C]; linarith [norm_nonneg (clm K⁻¹), inv_pos.mpr h0]) 1)
theorem quadrantQuad_quadrantArgmax {K : Matrix (Fin 2) (Fin 2) ℝ} (hK : K.PosDef)
    (w : EuclideanSpace ℝ (Fin 2)) :
    quadrantQuad K w (quadrantArgmax K w) =
      (1 / 2) * (zeroFrailtyLimitStat K w + (max (w 1) 0) ^ 2 / K 1 1) := by
  have hK00 : 0 < K 0 0 := hK.diag_pos; have hK11 : 0 < K 1 1 := hK.diag_pos
  let zu := clm K⁻¹ w; let A₁ := (max (w 0) 0) ^ 2 / K 0 0; let A₂ := (max (w 1) 0) ^ 2 / K 1 1
  have hE (p : E2) : 2 * quadrantQuad K w p ≤ ⟪w, zu⟫ := by
    linarith [two_mul_quadrantQuad_eq_sq hK w p, inner_clm_nonneg hK.posSemidef (p - zu)]
  have h1le : A₁ ≤ ⟪w, zu⟫ := by simpa [(two_mul_quadrantQuad_edge K w _).1,
    (oneD_quad_eq hK00 (w 0)).2] using hE (lp2 ![max (w 0) 0 / K 0 0, 0])
  have h2le : A₂ ≤ ⟪w, zu⟫ := by simpa [(two_mul_quadrantQuad_edge K w _).2,
    (oneD_quad_eq hK11 (w 1)).2] using hE (lp2 ![0, max (w 1) 0 / K 1 1])
  suffices h : 2 * quadrantQuad K w (quadrantArgmax K w) = zeroFrailtyLimitStat K w + A₂ by
    linarith
  rw [zeroFrailtyLimitStat_eq_explicit hK w, quadrantArgmax_def]; dsimp only
  change 2 * quadrantQuad K w (if 0 ≤ zu 0 ∧ 0 ≤ zu 1 then zu else if A₂ ≤ A₁ then
      lp2 ![max (w 0) 0 / K 0 0, 0] else lp2 ![0, max (w 1) 0 / K 1 1]) =
    max A₁ (max A₂ (if 0 ≤ zu 0 ∧ 0 ≤ zu 1 then ⟪w, zu⟫ else 0)) - A₂ + A₂
  split_ifs with hzu hA
  · have hq := two_mul_quadrantQuad_eq_sq hK w zu
    simp only [zu, sub_self, map_zero, inner_zero_right, sub_zero] at hq
    rw [hq, max_eq_right h2le, max_eq_right h1le]; ring
  · rw [(two_mul_quadrantQuad_edge K w _).1, (oneD_quad_eq hK00 (w 0)).2,
      max_eq_left (div_nonneg (sq_nonneg _) hK11.le), max_eq_left hA]; ring
  · rw [(two_mul_quadrantQuad_edge K w _).2, (oneD_quad_eq hK11 (w 1)).2,
      max_eq_left (div_nonneg (sq_nonneg _) hK11.le), max_eq_right (le_of_not_ge hA)]; ring
theorem quadrantQuad_le_quadrantArgmax {K : Matrix (Fin 2) (Fin 2) ℝ} (hK : K.PosDef)
    {w z : EuclideanSpace ℝ (Fin 2)} (hz0 : 0 ≤ z 0) (hz1 : 0 ≤ z 1) :
    quadrantQuad K w z ≤ quadrantQuad K w (quadrantArgmax K w) := by
  have hEdge : sSup {y | ∃ t : ℝ, 0 ≤ t ∧ y = quadrantQuad K w (lp2 ![0, t])} ≤
      (max (w 1) 0) ^ 2 / K 1 1 / 2 :=
    csSup_le ⟨quadrantQuad K w 0, ⟨0, le_rfl, congrArg (quadrantQuad K w)
      (by ext i; fin_cases i <;> simp)⟩⟩ fun _ ⟨t, ht, hy⟩ ↦ by
      subst hy; linarith [oneD_quad_le (hK.diag_pos (i := 1)) ht (b := w 1),
        (two_mul_quadrantQuad_edge K w t).2]
  have hPt := le_csSup (bddAbove_quadrantQuad_quadrant hK w) ⟨z, hz0, hz1, rfl⟩
  have hStat : zeroFrailtyLimitStat K w = _ := zeroFrailtyLimitStat_def K w
  linarith [quadrantQuad_quadrantArgmax hK w]
end QuadrantArgmax

/-! ### 3. Joint Boundary Asymptotics -/

section JointBoundaryAsymptotics
variable {m q : ℕ}
private lemma norm_head2_le {q : ℕ} (v : E (1 + q + 1)) : ‖head2 v‖ ≤ ‖v‖ := by
  have h := (congrArg (‖·‖ ^ 2) (join2_head2_tailQ v)).symm.trans (norm_sq_join2 _ _)
  exact (abs_le_of_sq_le_sq' (by linarith [sq_nonneg ‖tailQ v‖]) (norm_nonneg v)).2
private lemma norm_tailQ_le {q : ℕ} (v : E (1 + q + 1)) : ‖tailQ v‖ ≤ ‖v‖ := by
  have h := (congrArg (‖·‖ ^ 2) (join2_head2_tailQ v)).symm.trans (norm_sq_join2 _ _)
  exact (abs_le_of_sq_le_sq' (by linarith [sq_nonneg ‖head2 v‖]) (norm_nonneg v)).2
private lemma norm_lp2_le {a b c d : ℝ} (h1 : |a| ≤ |c|) (h2 : |b| ≤ |d|) :
    ‖lp2 ![a, b]‖ ≤ ‖lp2 ![c, d]‖ := (abs_le_of_sq_le_sq' (by
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, WithLp.equiv_symm_apply_ofLp,
    Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  exact add_le_add (sq_le_sq.mpr h1) (sq_le_sq.mpr h2)) (norm_nonneg _)).2
private lemma abs_min_le_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : |min a b| ≤ |a| := by
  rw [abs_of_nonneg (le_min ha hb), abs_of_nonneg ha]; exact min_le_left _ _
private lemma div_sqrt_min_mem_Icc {a b s : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hs : 0 < s) :
    min a (s * b) / s ∈ Icc 0 b := ⟨div_nonneg (le_min ha (mul_nonneg hs.le hb.le)) hs.le,
  (div_le_iff₀ hs).mpr ((min_le_right _ _).trans_eq (mul_comm _ _))⟩
private lemma jointEffScore_tight {m q : ℕ} (M : MakehamModel m (1 + q))
    (hh_pos : ∀ i : Fin m, 0 < M.h i M.theta0) : TightNorm M (jointEffScore M) :=
  let A := (blockPsiEta M).toEuclideanLin.toContinuousLinearMap.comp (clm (blockEtaEta M)⁻¹)
  tight_norm_op (fun _ hδ ↦ normScore_tight M hh_pos hδ) (1 + ‖A‖ + 1) (by positivity)
    fun n d ↦ by
      rw [jointEffScore_def]; change ‖head2 (normScore M n d) - A (tailQ (normScore M n d))‖ ≤ _
      have h1 := norm_head2_le (normScore M n d)
      have h2 := (A.le_opNorm (tailQ (normScore M n d))).trans
        (mul_le_mul_of_nonneg_left (norm_tailQ_le _) (norm_nonneg A))
      exact (norm_sub_le _ _).trans (by nlinarith [norm_nonneg (normScore M n d)])
private lemma jointEtaMinimizer_tight {m q : ℕ} (M : MakehamModel m (1 + q))
    (hh_pos : ∀ i : Fin m, 0 < M.h i M.theta0) {z_hat : ℕ → (Fin m → ℕ) → E2}
    (hz : TightNorm M z_hat) : TightNorm M (fun n d ↦ jointEtaMinimizer M n d (z_hat n d)) :=
  let Iηi := clm (blockEtaEta M)⁻¹; let B := (blockEtaPsi M).toEuclideanLin.toContinuousLinearMap
  tight_norm_pair _ (fun _ hδ ↦ normScore_tight M hh_pos hδ) hz ‖Iηi‖ (‖Iηi‖ * ‖B‖)
    (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun n d ↦ by
      rw [jointEtaMinimizer_def]
      exact ((Iηi.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
        (add_le_add (norm_tailQ_le _) (B.le_opNorm _))) (norm_nonneg Iηi))).trans
        (by nlinarith [norm_nonneg Iηi, norm_nonneg B, norm_nonneg (z_hat n d)])
private lemma tight_join2 {m q : ℕ} {M : MakehamModel m (1 + q)} {z : ℕ → (Fin m → ℕ) → E2}
    {t : ℕ → (Fin m → ℕ) → E q} (hz : TightNorm M z) (ht : TightNorm M t) :
    TightNorm M (fun n d ↦ join2 (z n d) (t n d)) :=
  tight_norm_pair _ hz ht 1 1 zero_le_one zero_le_one fun n d ↦ by
    have hle : ‖join2 (z n d) (t n d)‖ ≤ ‖z n d‖ + ‖t n d‖ := (abs_le_of_sq_le_sq' (by
      rw [norm_sq_join2]; nlinarith [norm_nonneg (z n d), norm_nonneg (t n d)]) (by positivity)).2
    linarith
private lemma tendsto_prob_not_mem_etaSet {m q : ℕ} (M : MakehamModel m (1 + q))
    {etaSet : Set (E q)} (hint : etaVec M.theta0 ∈ interior etaSet)
    {t_hat : ℕ → (Fin m → ℕ) → E q} (ht : TightNorm M t_hat) :
    Tendsto (fun n ↦ (P0 M n).real
      {d | etaVec M.theta0 + (Real.sqrt (n : ℝ))⁻¹ • t_hat n d ∉ etaSet}) atTop (𝓝 0) := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    ((eventually_ge_atTop 1).mono fun n _ ↦ measureReal_mono fun d hd ↦ by
      simp only [Set.mem_ofPred_eq] at hd ⊢; by_contra! hlt
      exact hd <| hball (by rwa [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_mul_eq_div]))
    (tendsto_prob_div_sqrt_ge_zero M ht hr)
private lemma tendsto_prob_ne_of_norm_lt {m p : ℕ} (M : MakehamModel m p) {α : Type*}
    {f g : ℕ → (Fin m → ℕ) → α} {Z : ℕ → (Fin m → ℕ) → E2} (hZ : TightNorm M Z)
    {r : ℝ} (hr : 0 < r)
    (hfg : ∀ n ≥ 1, ∀ d, ‖Z n d‖ / Real.sqrt (n : ℝ) < r → f n d = g n d) :
    Tendsto (fun n ↦ (P0 M n).real {d | f n d ≠ g n d}) atTop (𝓝 0) :=
  squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    (eventually_ge_atTop 1 |>.mono fun n hn ↦ measureReal_mono fun d hd ↦ by
      simp only [Set.mem_ofPred_eq] at hd ⊢; by_contra! hlt; exact hd (hfg n hn d hlt))
    (tendsto_prob_div_sqrt_ge_zero M hZ hr)
private lemma join2_scale_consVec {q : ℕ} (s : ℝ) (θ₀ : E (1 + q)) (hθ₀ : θ₀ 0 = 0)
    (κ : ℝ) (θ : E (1 + q)) :
    join2 (lp2 ![s * κ, s * θ 0]) (s • (etaVec θ - etaVec θ₀)) =
      consVec (s * κ) (s • (θ - θ₀)) := by
  rw [join2_eq_consVec_consGammaEta]; congr 1; ext k; by_cases hk : 1 ≤ k.1
  · let j : Fin q := ⟨k.1 - 1, by omega⟩
    rw [show k = ⟨1 + j.1, by omega⟩ from Fin.ext (by dsimp [j]; omega),
      consGammaEta_succ]; simp [j]
  · rw [show k = 0 from Fin.ext ((Nat.lt_one_iff.mp (not_le.mp hk)).trans (Fin.val_zero _).symm),
      consGammaEta_zero]; simp [hθ₀]
private lemma join2_unscale {q : ℕ} (s : ℝ) (z : E2) (t : E q) (θ₀ : E (1 + q)) (hθ₀ : θ₀ 0 = 0) :
    join2 z t 0 / s = z 0 / s ∧
      θ₀ + s⁻¹ • tailVec (join2 z t) = consGammaEta (z 1 / s) (etaVec θ₀ + s⁻¹ • t) := by
  refine ⟨by simp, ?_⟩; ext k; by_cases hk : 1 ≤ k.1
  · let j : Fin q := ⟨k.1 - 1, by omega⟩
    rw [show k = ⟨1 + j.1, by omega⟩ from Fin.ext (by dsimp [j]; omega), consGammaEta_succ,
      PiLp.add_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, tailVec_apply,
      show (⟨1 + j.1, by omega⟩ : Fin (1 + q)).succ = ⟨2 + j.1, by omega⟩ from
        Fin.ext (by dsimp [j]; omega), join2_tail, etaVec_apply]
  · rw [show k = 0 from Fin.ext ((Nat.lt_one_iff.mp (not_le.mp hk)).trans (Fin.val_zero _).symm),
      consGammaEta_zero]
    simp [hθ₀, div_eq_inv_mul, tailVec_apply,
      show (0 : Fin (1 + q)).succ = 1 from Fin.ext (fin12 q).symm]
private lemma join2_unscale_hat {q : ℕ} {s : ℝ} (hs : s ≠ 0) (θ₀ θ : E (1 + q)) (hθ₀ : θ₀ 0 = 0)
    (κ : ℝ) :
    let z := lp2 ![s * κ, s * θ 0]; let t := s • (etaVec θ - etaVec θ₀)
    join2 z t 0 / s = κ ∧ θ₀ + s⁻¹ • tailVec (join2 z t) = θ := by
  have hu := join2_unscale s (lp2 ![s * κ, s * θ 0]) (s • (etaVec θ - etaVec θ₀)) θ₀ hθ₀
  exact ⟨hu.1.trans (by simp [mul_div_cancel_left₀ _ hs]), by
    rw [hu.2, show (lp2 ![s * κ, s * θ 0]) 1 / s = θ 0 by simp [mul_div_cancel_left₀ _ hs],
      show etaVec θ₀ + s⁻¹ • (s • (etaVec θ - etaVec θ₀)) = etaVec θ by
        rw [← mul_smul, inv_mul_cancel₀ hs, one_smul, add_sub_cancel], consGammaEta_zero_etaVec]⟩
private lemma tight_scaled_join2_of_jointBoundary {m q : ℕ} (M : MakehamModel m (1 + q))
    {gammaBar : ℝ} {etaSet : Set (E q)} {kappa_hat theta_hat θ0_hat}
    (hA : JointBoundaryAssumptions M gammaBar etaSet kappa_hat theta_hat θ0_hat)
    {Sκ : Set ℝ} (hSc : IsCompact Sκ) (h0κ : 0 ∈ Sκ) (hSκ : Sκ ⊆ Icc 0 M.kappaBar)
    {κ_hat : ℕ → (Fin m → ℕ) → ℝ} {θ_hat : ℕ → (Fin m → ℕ) → E (1 + q)}
    (hκm : ∀ n d, κ_hat n d ∈ Sκ) (hθm : ∀ n d, θ_hat n d ∈ M.paramSet)
    (hqa : ∀ δ > 0, Tendsto (fun n ↦ (P0 M n).real {d | ∃ p ∈ Sκ ×ˢ M.paramSet,
      logLik M n (κ_hat n d) (θ_hat n d) d + δ ≤ logLik M n p.1 p.2 d}) atTop (𝓝 0)) :
    TightNorm M (fun n d ↦ join2 (lp2 ![Real.sqrt (n : ℝ) * κ_hat n d,
        Real.sqrt (n : ℝ) * θ_hat n d 0])
      (Real.sqrt (n : ℝ) • (etaVec (θ_hat n d) - etaVec M.theta0))) := by
  obtain ⟨ε₀, hε₀, hlow⟩ := hA.hazard_pos_lower
  have hcons : ∀ δ > 0, Tendsto (fun n ↦ (P0 M n).real
      {d | δ ≤ dist (κ_hat n d, θ_hat n d) (0, M.theta0)}) atTop (𝓝 0) := fun _ hδ ↦
    consistent_of_compact_subset M (hSc.prod hA.paramSet_compact) ⟨h0κ, hA.theta0_mem⟩
      hA.h_theta0_pos (fun i ↦ (hA.h_continuousOn i).comp continuousOn_snd fun _ h ↦ h.2)
      ⟨ε₀, hε₀, fun i p hp ↦ hlow i p.1 (hSκ hp.1) p.2 hp.2⟩
      (fun p hp heq ↦ Prod.ext_iff.mpr <| hA.identifiable p.1 (hSκ hp.1) p.2 hp.2 0
        ⟨le_rfl, M.kappaBar_pos.le⟩ M.theta0 hA.theta0_mem fun i ↦ by simpa using heq i)
      (fun n d ↦ ⟨hκm n d, hθm n d⟩) hqa hδ
  have hrate : ∀ δ > 0, ∃ C > 0, ∀ᶠ n in atTop, (P0 M n).real
      {d | C ≤ Real.sqrt (n : ℝ) * dist (κ_hat n d, θ_hat n d) (0, M.theta0)} < δ := fun _ hδ ↦
    sqrt_n_rate_of_compact_subset M (S := Sκ ×ˢ M.paramSet) ⟨h0κ, hA.theta0_mem⟩ hA.h_theta0_pos
      hA.h_contDiff hA.fisherInfo_posDef (fun n d ↦ ⟨hκm n d, hθm n d⟩) hcons hqa hδ
  intro δ hδ
  obtain ⟨K, hK, hev⟩ :=
    scaled_consVec_tight_of_sqrt_n_rate M (q_hat := fun n d ↦ (κ_hat n d, θ_hat n d)) hrate hδ
  refine ⟨K, hK, hev.mono fun n hn ↦ ?_⟩
  simp_rw [join2_scale_consVec (Real.sqrt (n : ℝ)) M.theta0 hA.gamma0_eq_zero]; exact hn

/-- **Joint boundary asymptotic expansion**: under
`JointBoundaryAssumptions`, `T - T_0(W_n) →_P 0`. -/
theorem lrtStat_sub_zeroFrailtyLimitStat_tendstoInMeasure
    {m q : ℕ} (M : MakehamModel m (1 + q)) {gammaBar : ℝ}
    {etaSet : Set (EuclideanSpace ℝ (Fin q))} {kappa_hat : ℕ → (Fin m → ℕ) → ℝ}
    {theta_hat θ0_hat : ℕ → (Fin m → ℕ) → EuclideanSpace ℝ (Fin (1 + q))}
    (hA : JointBoundaryAssumptions M gammaBar etaSet kappa_hat theta_hat θ0_hat)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (poissonExperiment M n 0 M.theta0).real
      {d : Fin m → ℕ | ε ≤ |lrtStat M n (kappa_hat n d) (theta_hat n d) (θ0_hat n d) d -
        zeroFrailtyLimitStat (jointInfoK M) (jointEffScore M n d)|}) atTop (𝓝 0) := by
  have hh_pos := hA.h_theta0_pos; have hcont := hA.h_contDiff; have hI := hA.fisherInfo_posDef
  have hIη := blockEtaEta_posDef M hI; have hK := jointInfoK_posDef M hI
  have hK11 : 0 < jointInfoK M 1 1 := hK.diag_pos; have hη : 0 < ε / 6 := by positivity
  let s (n : ℕ) := Real.sqrt (n : ℝ); let W := jointEffScore M
  have hW_t := jointEffScore_tight M hh_pos
  obtain ⟨C_arg, hC_arg, hArg_le⟩ := norm_quadrantArgmax_le hK
  let z_cand n d := quadrantArgmax (jointInfoK M) (W n d)
  have hzc_t : TightNorm M z_cand := tight_norm_op hW_t C_arg hC_arg fun n d ↦ hArg_le (W n d)
  let z_star n d :=
    lp2 ![min (z_cand n d 0) (s n * M.kappaBar), min (z_cand n d 1) (s n * gammaBar)]
  have hzs_t : TightNorm M z_star := tight_norm_op hzc_t 1 zero_lt_one fun n d ↦ by
    rw [one_mul]
    have hzeq : z_cand n d = lp2 ![z_cand n d 0, z_cand n d 1] := by ext i; fin_cases i <;> rfl
    rw [hzeq]
    exact norm_lp2_le (abs_min_le_nonneg (quadrantArgmax_nonneg_zero hK _)
      (mul_nonneg (Real.sqrt_nonneg _) M.kappaBar_pos.le)) (abs_min_le_nonneg
      (quadrantArgmax_nonneg_one hK _) (mul_nonneg (Real.sqrt_nonneg _) hA.gammaBar_pos.le))
  let w1_plus n d := max (W n d 1) 0 / jointInfoK M 1 1
  let z_edge n d := lp2 ![0, min (w1_plus n d) (s n * gammaBar)]
  have hw1_t : TightNorm M (fun n d ↦ lp2 ![0, w1_plus n d]) :=
    tight_norm_op hW_t ((jointInfoK M 1 1)⁻¹ + 1) (by positivity) fun n d ↦
      (norm_lp2_le_add 0 _).trans <| by
        rw [abs_zero, zero_add, abs_of_nonneg (div_nonneg (le_max_right _ _) hK11.le),
          div_eq_inv_mul]
        exact (mul_le_mul_of_nonneg_left ((max_le (le_abs_self _) (abs_nonneg _)).trans
          (PiLp.norm_apply_le (W n d) 1)) (inv_pos.mpr hK11).le).trans
          (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  have hze_t : TightNorm M z_edge := tight_norm_op hw1_t 1 zero_lt_one fun n d ↦ by
    rw [one_mul]; exact norm_lp2_le (by simp) (abs_min_le_nonneg (div_nonneg (le_max_right _ _)
      hK11.le) (mul_nonneg (Real.sqrt_nonneg _) hA.gammaBar_pos.le))
  let t_star n d := jointEtaMinimizer M n d (z_star n d)
  let t_edge n d := jointEtaMinimizer M n d (z_edge n d)
  have hts_t := jointEtaMinimizer_tight M hh_pos hzs_t
  have hte_t := jointEtaMinimizer_tight M hh_pos hze_t
  let z_hat n d := lp2 ![s n * kappa_hat n d, s n * theta_hat n d 0]
  let t_hat n d := s n • (etaVec (theta_hat n d) - etaVec M.theta0)
  let z0_hat n d := lp2 ![0, s n * θ0_hat n d 0]
  let t0_hat n d := s n • (etaVec (θ0_hat n d) - etaVec M.theta0)
  have hL_f := tendsto_lan_at_tight_sequence M hh_pos hcont
    (tight_scaled_join2_of_jointBoundary M hA isCompact_Icc ⟨le_rfl, M.kappaBar_pos.le⟩ Subset.rfl
      hA.kappa_hat_mem hA.theta_hat_mem fun δ hδ ↦ (hA.full_hat_approxMax δ hδ).congr fun n ↦ by
        congr 1; ext d; exact ⟨fun ⟨κ, hκ, θ, hθ, h⟩ ↦ ⟨(κ, θ), ⟨hκ, hθ⟩, h⟩,
          fun ⟨p, hp, h⟩ ↦ ⟨p.1, hp.1, p.2, hp.2, h⟩⟩) hη
  have hL_0 := tendsto_lan_at_tight_sequence M hh_pos hcont
    (tight_scaled_join2_of_jointBoundary M hA isCompact_singleton (Set.mem_singleton 0)
      (by simp [M.kappaBar_pos.le]) (fun _ _ ↦ Set.mem_singleton 0) hA.θ0_hat_mem fun δ hδ ↦
      (hA.θ0_hat_approxMax δ hδ).congr fun n ↦ by
        congr 1; ext d; exact ⟨fun ⟨θ, hθ, h⟩ ↦ ⟨(0, θ), ⟨rfl, hθ⟩, h⟩,
          fun ⟨p, ⟨h0, hθ⟩, h⟩ ↦ ⟨p.2, hθ, h0 ▸ h⟩⟩) hη
  have hL_s := tendsto_lan_at_tight_sequence M hh_pos hcont (tight_join2 hzs_t hts_t) hη
  have hL_e := tendsto_lan_at_tight_sequence M hh_pos hcont (tight_join2 hze_t hte_t) hη
  have hzs_eq := tendsto_prob_ne_of_norm_lt M hzc_t (lt_min M.kappaBar_pos hA.gammaBar_pos)
    (f := z_star) (g := z_cand) fun n hn d hlt ↦ by
      have hlt' : ‖z_cand n d‖ ≤ s n * min M.kappaBar gammaBar := by
        simpa [mul_comm] using ((div_lt_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))).mp hlt).le
      have hbd (i : Fin 2) {b : ℝ} (hb : min M.kappaBar gammaBar ≤ b) : z_cand n d i ≤ s n * b :=
        ((PiLp.norm_apply_le (z_cand n d) i).trans' (le_abs_self _)).trans
          (hlt'.trans (mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _)))
      ext i; fin_cases i <;> simp [z_star, min_eq_left (hbd 0 (min_le_left _ _)),
        min_eq_left (hbd 1 (min_le_right _ _))]
  have hze_eq := tendsto_prob_ne_of_norm_lt M hw1_t hA.gammaBar_pos
    (f := z_edge) (g := fun n d ↦ lp2 ![0, w1_plus n d]) fun n hn d hlt ↦ by
      have h1 : w1_plus n d ≤ s n * gammaBar :=
        ((PiLp.norm_apply_le (lp2 ![0, w1_plus n d]) 1).trans' (le_abs_self _)).trans
          (by simpa [mul_comm] using ((div_lt_iff₀ (Real.sqrt_pos.mpr
            (Nat.cast_pos.mpr hn))).mp hlt).le)
      ext i; fin_cases i <;> simp [z_edge, min_eq_left h1]
  have hA_edge : Tendsto (fun n ↦ (P0 M n).real {d | ε / 6 ≤ logLik M n 0
      (consGammaEta (z_edge n d 1 / s n) (etaVec M.theta0 + (s n)⁻¹ • t_edge n d)) d -
      logLik M n 0 (θ0_hat n d) d}) atTop (𝓝 0) :=
    tendsto_union_two (tendsto_prob_not_mem_etaSet M hA.eta0_mem_interior hte_t)
      (hA.θ0_hat_approxMax (ε / 6) hη) (eventually_ge_atTop 1 |>.mono fun n hn d hd ↦ by
        by_cases hm : etaVec M.theta0 + (s n)⁻¹ • t_edge n d ∈ etaSet
        · refine Or.inr ⟨consGammaEta (z_edge n d 1 / s n)
              (etaVec M.theta0 + (s n)⁻¹ • t_edge n d), by
            rw [hA.paramSet_eq]; exact ⟨div_sqrt_min_mem_Icc (div_nonneg (le_max_right _ _)
              hK11.le) hA.gammaBar_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)),
              by simpa using hm⟩, by linarith [Set.mem_ofPred_eq.mp hd]⟩
        · exact Or.inl hm)
  have hA_full : Tendsto (fun n ↦ (P0 M n).real {d | ε / 6 ≤ logLik M n (z_star n d 0 / s n)
      (consGammaEta (z_star n d 1 / s n) (etaVec M.theta0 + (s n)⁻¹ • t_star n d)) d -
      logLik M n (kappa_hat n d) (theta_hat n d) d}) atTop (𝓝 0) :=
    tendsto_union_two (tendsto_prob_not_mem_etaSet M hA.eta0_mem_interior hts_t)
      (hA.full_hat_approxMax (ε / 6) hη) (eventually_ge_atTop 1 |>.mono fun n hn d hd ↦ by
        have hs := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
        by_cases hm : etaVec M.theta0 + (s n)⁻¹ • t_star n d ∈ etaSet
        · refine Or.inr ⟨z_star n d 0 / s n, div_sqrt_min_mem_Icc
              (quadrantArgmax_nonneg_zero hK _) M.kappaBar_pos hs,
            consGammaEta (z_star n d 1 / s n) (etaVec M.theta0 + (s n)⁻¹ • t_star n d), by
            rw [hA.paramSet_eq]; exact ⟨div_sqrt_min_mem_Icc (quadrantArgmax_nonneg_one hK _)
              hA.gammaBar_pos hs, by simpa using hm⟩, by linarith [Set.mem_ofPred_eq.mp hd]⟩
        · exact Or.inl hm)
  have hCmp (n d) {κ₁ κ₂ : ℝ} {θ₁ θ₂ : E (1 + q)} {L₀ : ℝ} {z₁ z₂ : E2} {t₁ : E q}
      (hL1 : logLik M n κ₁ θ₁ d - logLik M n 0 M.theta0 d - lanQuad M n d (join2 z₁ t₁) < ε / 6)
      (hL2 : -(ε / 6) < logLik M n κ₂ θ₂ d - logLik M n 0 M.theta0 d -
        lanQuad M n d (join2 z₂ (jointEtaMinimizer M n d z₂)))
      (hAd : logLik M n κ₂ θ₂ d - L₀ < ε / 6) : 2 * (logLik M n κ₁ θ₁ d - L₀) <
        2 * (quadrantQuad (jointInfoK M) (W n d) z₁ - quadrantQuad (jointInfoK M) (W n d) z₂) +
          ε := by
    have := lanQuad_join2_sub_opt M hIη n d z₁ t₁
    have := inner_clm_nonneg hIη.posSemidef (t₁ - jointEtaMinimizer M n d z₁)
    have := lanQuad_join2_sub_zero_min M hIη n d z₁
    have := lanQuad_join2_sub_zero_min M hIη n d z₂
    rw [quadrantQuad_def, quadrantQuad_def] at *; linarith
  have hUpper : Tendsto (fun n ↦ (P0 M n).real {d | z_edge n d = lp2 ![0, w1_plus n d] ∧
      ε ≤ lrtStat M n (kappa_hat n d) (theta_hat n d) (θ0_hat n d) d -
        zeroFrailtyLimitStat (jointInfoK M) (W n d)}) atTop (𝓝 0) :=
    tendsto_union_three hL_f hL_e hA_edge (eventually_ge_atTop 1 |>.mono fun n hn d ⟨heq, hd⟩ ↦ by
      simp only [lrtStat_def, Set.mem_ofPred_eq, Set.mem_union] at hd ⊢; by_contra! hlt
      have hs_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
      have huf :=
        join2_unscale_hat hs_ne M.theta0 (theta_hat n d) hA.gamma0_eq_zero (kappa_hat n d)
      have hue :=
        join2_unscale (Real.sqrt (n : ℝ)) (z_edge n d) (t_edge n d) M.theta0 hA.gamma0_eq_zero
      change _ at huf; rw [show z_edge n d 0 / Real.sqrt (n : ℝ) = 0 by simp [z_edge]] at hue
      rw [huf.1, huf.2, hue.1, hue.2] at hlt
      have hθm := hA.theta_hat_mem n d; rw [hA.paramSet_eq] at hθm
      have hbd := hCmp n d (z₁ := z_hat n d) (t₁ := t_hat n d) (z₂ := z_edge n d)
        (abs_lt.mp hlt.1.1).2 (abs_lt.mp hlt.1.2).1 hlt.2
      have hq_max := quadrantQuad_le_quadrantArgmax hK (w := W n d) (z := z_hat n d)
        (by simpa [z_hat] using mul_nonneg (Real.sqrt_nonneg _) (hA.kappa_hat_mem n d).1)
        (by simpa [z_hat, s] using mul_nonneg (Real.sqrt_nonneg (n : ℝ)) hθm.1.1)
      have hq_arg := quadrantQuad_quadrantArgmax hK (W n d)
      have hq_edg : 2 * quadrantQuad (jointInfoK M) (W n d) (z_edge n d) =
          (max (W n d 1) 0) ^ 2 / jointInfoK M 1 1 := by
        rw [heq, (two_mul_quadrantQuad_edge _ _ _).2]; exact (oneD_quad_eq hK11 (W n d 1)).2
      linarith)
  have hLower : Tendsto (fun n ↦ (P0 M n).real {d | z_star n d = z_cand n d ∧
      ε ≤ zeroFrailtyLimitStat (jointInfoK M) (W n d) -
        lrtStat M n (kappa_hat n d) (theta_hat n d) (θ0_hat n d) d}) atTop (𝓝 0) :=
    tendsto_union_three hL_0 hL_s hA_full (eventually_ge_atTop 1 |>.mono fun n hn d ⟨heq, hd⟩ ↦ by
      simp only [lrtStat_def, Set.mem_ofPred_eq, Set.mem_union] at hd ⊢; by_contra! hlt
      have hs_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
      have hu0 := join2_unscale_hat hs_ne M.theta0 (θ0_hat n d) hA.gamma0_eq_zero 0
      have hus :=
        join2_unscale (Real.sqrt (n : ℝ)) (z_star n d) (t_star n d) M.theta0 hA.gamma0_eq_zero
      change _ at hu0; simp only [mul_zero] at hu0 hlt; rw [hu0.1, hu0.2, hus.1, hus.2] at hlt
      have hθ0m := hA.θ0_hat_mem n d; rw [hA.paramSet_eq] at hθ0m
      have hbd := hCmp n d (z₁ := z0_hat n d) (t₁ := t0_hat n d) (z₂ := z_star n d)
        (abs_lt.mp hlt.1.1).2 (abs_lt.mp hlt.1.2).1 hlt.2
      have hq0_le : 2 * quadrantQuad (jointInfoK M) (W n d) (z0_hat n d) ≤
          (max (W n d 1) 0) ^ 2 / jointInfoK M 1 1 := by
        rw [show z0_hat n d = lp2 ![0, z0_hat n d 1] from by ext i; fin_cases i <;> simp [z0_hat],
          (two_mul_quadrantQuad_edge _ _ _).2]
        exact oneD_quad_le hK11 (mul_nonneg (Real.sqrt_nonneg _) hθ0m.1.1)
      have hq_arg := quadrantQuad_quadrantArgmax hK (W n d); rw [heq] at hbd; linarith)
  refine tendsto_union_three
    (tendsto_union_two hze_eq hzs_eq (Eventually.of_forall fun _ _ h ↦ h)) hUpper hLower
    (Eventually.of_forall fun n d hd ↦ ?_)
  simp only [Set.mem_ofPred_eq, Set.mem_union] at hd ⊢
  by_cases he : z_edge n d = lp2 ![0, w1_plus n d]
  · by_cases hs' : z_star n d = z_cand n d
    · exact (le_abs.mp hd).elim (fun h ↦ Or.inl (Or.inr ⟨he, h⟩))
        fun h ↦ Or.inr ⟨hs', by linarith⟩
    · exact Or.inl (Or.inl (Or.inr hs'))
  · exact Or.inl (Or.inl (Or.inl he))

/-- **Joint boundary limiting distribution**: under
`JointBoundaryAssumptions`, `T →_d T_0(W)` where `W ~ N_2(0, K)`. -/
theorem lrtStat_zeroFrailty_tendstoInDistribution
    {m q : ℕ} (M : MakehamModel m (1 + q)) {gammaBar : ℝ}
    {etaSet : Set (EuclideanSpace ℝ (Fin q))} {kappa_hat : ℕ → (Fin m → ℕ) → ℝ}
    {theta_hat θ0_hat : ℕ → (Fin m → ℕ) → EuclideanSpace ℝ (Fin (1 + q))}
    (hA : JointBoundaryAssumptions M gammaBar etaSet kappa_hat theta_hat θ0_hat) :
    TendstoInDistribution
      (fun n d ↦ lrtStat M n (kappa_hat n d) (theta_hat n d) (θ0_hat n d) d)
      atTop (zeroFrailtyLimitStat (jointInfoK M))
      (fun n ↦ poissonExperiment M n 0 M.theta0) (multivariateGaussian 0 (jointInfoK M)) :=
  tendstoInDistribution_of_tendsto_measure_dist_ge
    ((jointEffScore_tendstoInDistribution M hA.h_theta0_pos hA.fisherInfo_posDef).continuous_comp
      (continuous_zeroFrailtyLimitStat (jointInfoK_posDef M hA.fisherInfo_posDef)))
    (fun _ ↦ Measurable.of_discrete.aemeasurable) fun _ hε ↦ by
      simpa only [Real.dist_eq, Function.comp_apply] using
        lrtStat_sub_zeroFrailtyLimitStat_tendstoInMeasure M hA hε
end JointBoundaryAsymptotics

end Papers.arxiv_2610_03685

end
