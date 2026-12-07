module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lisen Ding, Xiangyi Peng, Dongling Wang,
   "Temporal Two-Grid Compact Difference Scheme for Benjamin-Bona-Mahony-Burgers Equation",
   arXiv:2601.00193, https://arxiv.org/abs/2601.00193. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_00193.Defs
public import Papers.arxiv_2601_00193.GridLemmas
public import Papers.arxiv_2601_00193.TruncationError
public import Papers.arxiv_2601_00193.CoarseConvergence
public import Papers.arxiv_2601_00193.ConservationSolvability

import PaperLib.NumericalAnalysis.TimeIntegration.ThetaMethod
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Step II Fine-Grid Interpolation Error Estimates for the TTCD Scheme

Step II/III fine-grid error definitions, temporal linear Lagrange interpolation remainder estimates,
mixed space-time derivative bounds, Theorem 5.2 (`step2_rough_convergence` and unconditional
`step2_rough_max_unconditional`), and Padé auxiliary error bounds (Eqs. (5.21)--(5.23),
`V2.tex:890-921`), all under standard Lean axioms (`V2.tex`, `arXiv:2601.00193v1`, Section 5.2;
`ContDiff ℝ 7 u` replaces printed $C^{4,2}$ as required by Theorem 5.1 and Eq. (3.4)).
-/

public section
open scoped ContDiff Topology
namespace Papers.arxiv_2601_00193

/-! ### 1. Fine-grid error definitions -/

/-- Step II rough-solution error $(e_f)_p^k = U_p^k - (u_f)_p^k$ on the fine grid. -/
noncomputable def roughErrorU (a L T : ℝ) (M N_c β_τ : ℕ) (u : ℝ × ℝ → ℝ)
    (u_f : ℕ → ZMod M → ℝ) (k : ℕ) : ZMod M → ℝ :=
  ncdErrorU a L (fineTimeStep T N_c β_τ) M u u_f k
theorem roughErrorU_def (a L T : ℝ) (M N_c β_τ : ℕ) (u : ℝ × ℝ → ℝ) (u_f : ℕ → ZMod M → ℝ)
    (k : ℕ) : roughErrorU a L T M N_c β_τ u u_f k =
      ncdErrorU a L (fineTimeStep T N_c β_τ) M u u_f k := by rfl
@[simp] theorem roughErrorU_apply (a L T : ℝ) (M N_c β_τ : ℕ) (u : ℝ × ℝ → ℝ)
    (u_f : ℕ → ZMod M → ℝ) (k : ℕ) (p : ZMod M) : roughErrorU a L T M N_c β_τ u u_f k p =
      sampleSpaceTime a L (fineTimeStep T N_c β_τ) M u k p - u_f k p := by
  rw [roughErrorU_def, ncdErrorU_apply]

/-- Step II rough auxiliary error $(\rho_f)_p^k = W_p^k - (w_f)_p^k$ on the fine grid. -/
noncomputable def roughErrorW (a L T : ℝ) (M N_c β_τ : ℕ) (w : ℝ × ℝ → ℝ)
    (w_f : ℕ → ZMod M → ℝ) (k : ℕ) : ZMod M → ℝ :=
  ncdErrorW a L (fineTimeStep T N_c β_τ) M w w_f k
theorem roughErrorW_def (a L T : ℝ) (M N_c β_τ : ℕ) (w : ℝ × ℝ → ℝ) (w_f : ℕ → ZMod M → ℝ)
    (k : ℕ) : roughErrorW a L T M N_c β_τ w w_f k =
      ncdErrorW a L (fineTimeStep T N_c β_τ) M w w_f k := by rfl
@[simp] theorem roughErrorW_apply (a L T : ℝ) (M N_c β_τ : ℕ) (w : ℝ × ℝ → ℝ)
    (w_f : ℕ → ZMod M → ℝ) (k : ℕ) (p : ZMod M) : roughErrorW a L T M N_c β_τ w w_f k p =
      sampleSpaceTime a L (fineTimeStep T N_c β_τ) M w k p - w_f k p := by
  rw [roughErrorW_def, ncdErrorW_apply]

/-- Step III fine-grid solution error $e_p^k = U_p^k - u_p^k$. -/
noncomputable def fineErrorU (a L T : ℝ) (M N_c β_τ : ℕ) (u : ℝ × ℝ → ℝ)
    (u_num : ℕ → ZMod M → ℝ) (k : ℕ) : ZMod M → ℝ :=
  ncdErrorU a L (fineTimeStep T N_c β_τ) M u u_num k
theorem fineErrorU_def (a L T : ℝ) (M N_c β_τ : ℕ) (u : ℝ × ℝ → ℝ) (u_num : ℕ → ZMod M → ℝ)
    (k : ℕ) : fineErrorU a L T M N_c β_τ u u_num k =
      ncdErrorU a L (fineTimeStep T N_c β_τ) M u u_num k := by rfl
@[simp] theorem fineErrorU_apply (a L T : ℝ) (M N_c β_τ : ℕ) (u : ℝ × ℝ → ℝ)
    (u_num : ℕ → ZMod M → ℝ) (k : ℕ) (p : ZMod M) : fineErrorU a L T M N_c β_τ u u_num k p =
      sampleSpaceTime a L (fineTimeStep T N_c β_τ) M u k p - u_num k p := by
  rw [fineErrorU_def, ncdErrorU_apply]

/-- Step III fine-grid auxiliary error $\rho_p^k = W_p^k - w_p^k$. -/
noncomputable def fineErrorW (a L T : ℝ) (M N_c β_τ : ℕ) (w : ℝ × ℝ → ℝ)
    (w_num : ℕ → ZMod M → ℝ) (k : ℕ) : ZMod M → ℝ :=
  ncdErrorW a L (fineTimeStep T N_c β_τ) M w w_num k
theorem fineErrorW_def (a L T : ℝ) (M N_c β_τ : ℕ) (w : ℝ × ℝ → ℝ) (w_num : ℕ → ZMod M → ℝ)
    (k : ℕ) : fineErrorW a L T M N_c β_τ w w_num k =
      ncdErrorW a L (fineTimeStep T N_c β_τ) M w w_num k := by rfl
@[simp] theorem fineErrorW_apply (a L T : ℝ) (M N_c β_τ : ℕ) (w : ℝ × ℝ → ℝ)
    (w_num : ℕ → ZMod M → ℝ) (k : ℕ) (p : ZMod M) : fineErrorW a L T M N_c β_τ w w_num k p =
      sampleSpaceTime a L (fineTimeStep T N_c β_τ) M w k p - w_num k p := by
  rw [fineErrorW_def, ncdErrorW_apply]

/-! ### 2. Step II convex combination and temporal interpolation estimates -/

private lemma timeNode_mem_Icc_of_le {T : ℝ} {N l : ℕ} (hT : 0 ≤ T) (hN : 0 < N) (hl : l ≤ N) :
    timeNode (T / (N : ℝ)) l ∈ Set.Icc 0 T := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN; rw [timeNode_apply]
  exact ⟨by positivity, (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl)
    (div_nonneg hT hN_pos.le)).trans_eq (mul_div_cancel₀ T hN_pos.ne')⟩

/-- Every fine-grid Step II interpolant `step2Interp β_τ u_c k` with `0 ≤ k ≤ β_τ * N_c` is a
convex combination of two coarse-grid states with indices in `[0, N_c]`. -/
theorem step2Interp_convex_combination {β_τ : ℕ} (hβ : 0 < β_τ) {M N_c k : ℕ}
    (hk : k ∈ Finset.Icc 0 (fineGridCount N_c β_τ)) (u_c : ℕ → ZMod M → ℝ) :
    ∃ q₀ ∈ Finset.Icc 0 N_c, ∃ q₁ ∈ Finset.Icc 0 N_c, ∃ α ∈ Set.Icc (0 : ℝ) 1,
      step2Interp β_τ u_c k = (1 - α) • u_c q₀ + α • u_c q₁ := by
  rw [Finset.mem_Icc, fineGridCount_apply] at hk
  rcases eq_or_lt_of_le hk.2 with rfl | hk_lt
  · exact ⟨N_c, Finset.mem_Icc.mpr ⟨Nat.zero_le _, le_rfl⟩, N_c,
      Finset.mem_Icc.mpr ⟨Nat.zero_le _, le_rfl⟩, 0, ⟨le_rfl, zero_le_one⟩, funext fun p ↦ by
        rw [mul_comm β_τ N_c, step2Interp_mul_right hβ u_c N_c p]; simp⟩
  · have hq_lt : k / β_τ < N_c := (Nat.div_lt_iff_lt_mul hβ).mpr (by rwa [mul_comm])
    exact ⟨k / β_τ, Finset.mem_Icc.mpr ⟨Nat.zero_le _, hq_lt.le⟩, k / β_τ + 1,
      Finset.mem_Icc.mpr ⟨Nat.zero_le _, hq_lt⟩, ((k % β_τ : ℕ) : ℝ) / (β_τ : ℝ),
      ⟨by positivity, div_le_one_of_le₀ (Nat.cast_le.mpr (Nat.mod_lt k hβ).le) (by positivity)⟩,
      funext fun p ↦ by simp [step2Interp_apply]⟩

/-- Second-order linear Lagrange interpolation error estimate on a coarse temporal subinterval
`[t_{c, q - 1}, t_{c, q}]` via `NumericalAnalysis.abs_thetaWeight_sub_eval_le`. -/
theorem abs_linearInterp_fine_sub_le {f : ℝ → ℝ} {T B₂ : ℝ} {N_c β_τ q r : ℕ}
    (hT : 0 ≤ T) (hNc : 0 < N_c) (hβ : 0 < β_τ) (hq1 : 1 ≤ q) (hqN : q ≤ N_c)
    (hr : r ≤ β_τ) (hf : ContDiffOn ℝ 2 f (Set.Icc 0 T))
    (hB₂ : ∀ t ∈ Set.Icc 0 T, |iteratedDeriv 2 f t| ≤ B₂) :
    let τ_c := coarseTimeStep T N_c; let τ_f := fineTimeStep T N_c β_τ
    let w := (r : ℝ) / (β_τ : ℝ)
    |(1 - w) * f (timeNode τ_c (q - 1)) + w * f (timeNode τ_c q) -
        f (timeNode τ_f ((q - 1) * β_τ + r))| ≤ (1 / 8 : ℝ) * B₂ * τ_c ^ 2 := by
  dsimp only; set τ_c := coarseTimeStep T N_c; set τ_f := fineTimeStep T N_c β_τ
  set w := (r : ℝ) / (β_τ : ℝ); set θ := 2 * w - 1
  have hθ : θ ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [show 0 ≤ w by positivity],
    by linarith [show w ≤ 1 from div_le_one_of_le₀ (Nat.cast_le.mpr hr) (by positivity)]⟩
  have hτ_c_nn : 0 ≤ τ_c := by dsimp [τ_c]; rw [coarseTimeStep_apply]; positivity
  have hsub : Set.Icc (0 + ((q - 1 : ℕ) : ℝ) * τ_c) (0 + (((q - 1) + 1 : ℕ) : ℝ) * τ_c) ⊆
      Set.Icc 0 T := fun s hs ↦ by
    have hq := timeNode_mem_Icc_of_le hT hNc hqN
    rw [Set.mem_Icc, Nat.sub_add_cancel hq1, zero_add, zero_add] at hs
    exact ⟨le_trans (by positivity) hs.1,
      hs.2.trans (by simpa only [τ_c, coarseTimeStep_apply, timeNode_apply] using hq.2)⟩
  have hth := NumericalAnalysis.abs_thetaWeight_sub_eval_le (f := f) (t₀ := 0) (dt := τ_c)
    (θ := θ) (M₂ := B₂) (n := q - 1) hθ hτ_c_nn (hf.mono hsub) (fun s hs ↦ hB₂ s (hsub hs))
  rw [show NumericalAnalysis.thetaWeight θ (f (0 + ((q - 1 : ℕ) : ℝ) * τ_c))
        (f (0 + (((q - 1) + 1 : ℕ) : ℝ) * τ_c)) =
        (1 - w) * f (timeNode τ_c (q - 1)) + w * f (timeNode τ_c q) by
      simp only [NumericalAnalysis.thetaWeight_def, smul_eq_mul, Nat.sub_add_cancel hq1,
        timeNode_apply, zero_add]; dsimp [θ]; ring,
    show NumericalAnalysis.thetaTime 0 τ_c θ (q - 1) = timeNode τ_f ((q - 1) * β_τ + r) by
      dsimp only [τ_c, τ_f, θ, w]
      rw [NumericalAnalysis.thetaTime_def, timeNode_apply, coarseTimeStep_apply,
        fineTimeStep_apply]
      have hβ_ne : (β_τ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hβ.ne'
      have hNc_ne : (N_c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNc.ne'
      push_cast; field_simp; ring] at hth
  exact hth.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by nlinarith [sq_nonneg θ]) ((abs_nonneg _).trans (hB₂ 0 ⟨le_rfl, hT⟩))) (sq_nonneg τ_c))

private noncomputable def pD (e : ℝ × ℝ) (v : ℝ × ℝ → ℝ) (xt : ℝ × ℝ) : ℝ := fderiv ℝ v xt e
private lemma contDiff_pD {n : ℕ} {e : ℝ × ℝ} {v : ℝ × ℝ → ℝ} (hv : ContDiff ℝ (n + 1 : ℕ) v) :
    ContDiff ℝ (n : ℕ) (pD e v) := (hv.fderiv_right (by norm_cast)).clm_apply contDiff_const
private lemma pD_x_eq {v : ℝ × ℝ → ℝ} (hv : Differentiable ℝ v) (x t : ℝ) :
    pD (1, 0) v (x, t) = deriv (fun ξ ↦ v (ξ, t)) x :=
  ((hv (x, t)).hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_id x).prodMk (hasDerivAt_const x t))).deriv.symm
private lemma pD_t_eq {v : ℝ × ℝ → ℝ} (hv : Differentiable ℝ v) (x t : ℝ) :
    pD (0, 1) v (x, t) = deriv (fun s ↦ v (x, s)) t :=
  ((hv (x, t)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))).deriv.symm
private lemma pD_tt_eq {v : ℝ × ℝ → ℝ} (hv : ContDiff ℝ (2 : ℕ) v) (x t : ℝ) :
    pD (0, 1) (pD (0, 1) v) (x, t) = iteratedDeriv 2 (fun s ↦ v (x, s)) t := by
  rw [pD_t_eq ((contDiff_pD (n := 1) hv).differentiable (by simp)), iteratedDeriv_succ,
    iteratedDeriv_one]; congr 1; funext s; exact pD_t_eq (hv.differentiable (by simp)) x s
private lemma pD_comm {e₁ e₂ : ℝ × ℝ} {v : ℝ × ℝ → ℝ} (hv : ContDiff ℝ (2 : ℕ) v) (xt : ℝ × ℝ) :
    pD e₁ (pD e₂ v) xt = pD e₂ (pD e₁ v) xt := by
  have hd := ((hv.fderiv_right (by norm_num) :
    ContDiff ℝ (1 : ℕ) (fderiv ℝ v)).differentiable (by simp)) xt
  have heq : ∀ a b, pD a (pD b v) xt = fderiv ℝ (fderiv ℝ v) xt a b := fun a b ↦ by
    change fderiv ℝ (ContinuousLinearMap.apply ℝ ℝ b ∘ fderiv ℝ v) xt a = _
    rw [((ContinuousLinearMap.apply ℝ ℝ b).hasFDerivAt.comp xt hd.hasFDerivAt).fderiv]; rfl
  rw [heq e₁ e₂, heq e₂ e₁]; exact (hv.contDiffAt.isSymmSndFDerivAt (by simp)).eq e₁ e₂
private lemma pD_xtt_eq {v : ℝ × ℝ → ℝ} (hv : ContDiff ℝ (3 : ℕ) v) (x s : ℝ) :
    pD (1, 0) (pD (0, 1) (pD (0, 1) v)) (x, s) =
      iteratedDeriv 2 (fun τ ↦ deriv (fun ξ ↦ v (ξ, τ)) x) s := by
  have hv2 := hv.of_le (by norm_num : ((2 : ℕ) : ℕ∞ω) ≤ (3 : ℕ))
  rw [pD_comm (contDiff_pD (n := 2) hv), show pD (0, 1) (pD (1, 0) (pD (0, 1) v)) (x, s) =
    pD (0, 1) (pD (0, 1) (pD (1, 0) v)) (x, s) from
    congr_arg (fun f ↦ pD (0, 1) f (x, s)) (funext fun xt ↦ pD_comm hv2 xt),
    pD_tt_eq ((contDiff_pD (n := 2) hv).of_le (by norm_num))]
  congr 1; funext τ; exact pD_x_eq (hv2.differentiable (by simp)) x τ
private lemma periodic_pDt {L T : ℝ} (hT : 0 < T) {v : ℝ × ℝ → ℝ} (hvcd : ContDiff ℝ (1 : ℕ) v)
    (hv : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, v (x + L, t) = v (x, t)) :
    ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, pD (0, 1) v (x + L, t) = pD (0, 1) v (x, t) := fun x t ht ↦ by
  have hc (ξ : ℝ) : Continuous (fun s ↦ pD (0, 1) v (ξ, s)) :=
    (contDiff_pD (n := 0) (e := (0, 1)) hvcd).continuous.comp
      (continuous_const.prodMk continuous_id)
  have hioo : Set.EqOn (fun s ↦ pD (0, 1) v (x + L, s)) (fun s ↦ pD (0, 1) v (x, s))
      (Set.Ioo 0 T) := fun s hs ↦ by
    simp only [pD_t_eq (hvcd.differentiable (by simp))]
    exact Filter.EventuallyEq.deriv_eq
      (Filter.eventually_of_mem (Icc_mem_nhds hs.1 hs.2) fun τ hτ ↦ hv x τ hτ)
  exact (closure_Ioo hT.ne ▸ hioo.closure (hc (x + L)) (hc x)) ht
private lemma exists_periodic_time_bound {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    {Φ : ℝ × ℝ → ℝ} (hcont : Continuous Φ)
    (hper : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, Φ (x + L, t) = Φ (x, t)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, |Φ (x, t)| ≤ B := by
  obtain ⟨z, _, hz⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    (s := Set.Icc 0 L ×ˢ Set.Icc 0 T) ⟨(0, 0), ⟨⟨le_rfl, hL.le⟩, ⟨le_rfl, hT.le⟩⟩⟩
    (continuous_abs.comp hcont).continuousOn
  refine ⟨|Φ z|, abs_nonneg _, fun x t ht ↦ ?_⟩
  let m : ℤ := ⌊x / L⌋; let y : ℝ := x - (m : ℝ) * L
  have h1 := (div_mul_cancel₀ x hL.ne') ▸ mul_le_mul_of_nonneg_right (Int.floor_le (x / L)) hL.le
  have h2 := (div_mul_cancel₀ x hL.ne') ▸ mul_lt_mul_of_pos_right (Int.lt_floor_add_one (x / L)) hL
  have hΦ_per : Function.Periodic (fun ξ ↦ Φ (ξ, t)) L := fun ξ ↦ hper ξ t ht
  rw [show x = y + (m : ℝ) * L by dsimp [y]; ring,
    show Φ (y + (m : ℝ) * L, t) = Φ (y, t) from hΦ_per.int_mul m y]
  exact hz ⟨⟨by dsimp [y]; linarith, by dsimp [y]; linarith⟩, ht⟩

/-- Uniform space-time bound $B_2 \ge 0$ on $|u_{tt}|$ and $|u_{xtt}|$ over
$\mathbb{R} \times [0, T]$ for a $C^7$ spatially $L$-periodic function `u`. -/
theorem exists_time_secondDeriv_bounds {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 7 u)
    (hper : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, u (x + L, t) = u (x, t)) :
    ∃ B₂ : ℝ, 0 ≤ B₂ ∧ ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
      |iteratedDeriv 2 (fun s ↦ u (x, s)) t| ≤ B₂ ∧
        |iteratedDeriv 2 (fun s ↦ deriv (fun ξ ↦ u (ξ, s)) x) t| ≤ B₂ := by
  have hu3 : ContDiff ℝ (3 : ℕ) u := by exact_mod_cast hu.of_le (by norm_num : (3 : ℕ∞ω) ≤ 7)
  have hu2 := hu3.of_le (by norm_num : ((2 : ℕ) : ℕ∞ω) ≤ (3 : ℕ))
  have hX2 := contDiff_pD (n := 2) (e := (1, 0)) hu3
  have hper_X : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, pD (1, 0) u (x + L, t) = pD (1, 0) u (x, t) :=
    fun x t ht ↦ by
      simp only [pD_x_eq (hu2.differentiable (by simp))]
      rw [← deriv_comp_add_const (fun ξ ↦ u (ξ, t)) L x, funext fun ξ ↦ hper ξ t ht]
  obtain ⟨B₀, hB₀_nn, hB₀⟩ := exists_periodic_time_bound hL hT
    (contDiff_pD (n := 0) (contDiff_pD (n := 1) hu2)).continuous
    (periodic_pDt hT (contDiff_pD (n := 1) hu2) (periodic_pDt hT (hu2.of_le (by norm_num)) hper))
  obtain ⟨B₁, _, hB₁⟩ := exists_periodic_time_bound hL hT
    (contDiff_pD (n := 0) (contDiff_pD (n := 1) hX2)).continuous
    (periodic_pDt hT (contDiff_pD (n := 1) hX2) (periodic_pDt hT (hX2.of_le (by norm_num)) hper_X))
  refine ⟨max B₀ B₁, le_trans hB₀_nn (le_max_left _ _), fun x t ht ↦ ⟨?_, ?_⟩⟩
  · simpa only [pD_tt_eq hu2] using (hB₀ x t ht).trans (le_max_left B₀ B₁)
  · have hbd := (hB₁ x t ht).trans (le_max_right B₀ B₁)
    rwa [pD_tt_eq (hX2.of_le (by norm_num)), show (fun s ↦ pD (1, 0) u (x, s)) =
      fun s ↦ deriv (fun ξ ↦ u (ξ, s)) x from
      funext fun s ↦ pD_x_eq (hu2.differentiable (by simp)) x s] at hbd

private lemma backwardDiffX_timeInterp_rem_le {a L T B₂ : ℝ} (hL : 0 < L) (hT : 0 < T)
    {M N_c β_τ q r : ℕ} [NeZero M] (hNc : 0 < N_c) (hβ : 0 < β_τ)
    (hq1 : 1 ≤ q) (hqN : q ≤ N_c) (hr : r ≤ β_τ) {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 7 u)
    (hper : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, u (x + L, t) = u (x, t))
    (hB₂ : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, |iteratedDeriv 2 (fun s ↦ u (x, s)) t| ≤ B₂ ∧
      |iteratedDeriv 2 (fun s ↦ deriv (fun ξ ↦ u (ξ, s)) x) t| ≤ B₂) :
    let h := spatialStep L M; let τ_c := coarseTimeStep T N_c; let τ_f := fineTimeStep T N_c β_τ
    let w := (r : ℝ) / (β_τ : ℝ)
    let rem : ZMod M → ℝ := fun p ↦ u (spatialNode a L M p, timeNode τ_f ((q - 1) * β_τ + r)) -
      ((1 - w) * u (spatialNode a L M p, timeNode τ_c (q - 1)) +
        w * u (spatialNode a L M p, timeNode τ_c q))
    gridMaxNorm rem ≤ (1 / 8 : ℝ) * B₂ * τ_c ^ 2 ∧
      gridMaxNorm (backwardDiffX h rem) ≤ (1 / 8 : ℝ) * B₂ * τ_c ^ 2 := by
  dsimp only; have hh : 0 < spatialStep L M := spatialStep_pos hL M
  have hu3 : ContDiff ℝ (3 : ℕ) u := by exact_mod_cast hu.of_le (by norm_num : (3 : ℕ∞ω) ≤ 7)
  have hu2 : ContDiff ℝ (2 : ℕ) u := hu3.of_le (by norm_num)
  set h := spatialStep L M; set τ_c := coarseTimeStep T N_c; set τ_f := fineTimeStep T N_c β_τ
  set w := (r : ℝ) / (β_τ : ℝ)
  refine ⟨(gridMaxNorm_le_iff _).mpr fun p ↦ ?_, (gridMaxNorm_le_iff _).mpr fun p ↦ ?_⟩
  · have hbd := abs_linearInterp_fine_sub_le hT.le hNc hβ hq1 hqN hr
      (by exact_mod_cast (hu2.comp (by fun_prop)).contDiffOn)
      (fun t ht ↦ (hB₂ (spatialNode a L M p) t ht).1)
    dsimp only at hbd; rwa [abs_sub_comm]
  · set x_p := spatialNode a L M p
    let g : ℝ → ℝ := fun s ↦ (1 / h) * (u (x_p, s) - u (x_p - h, s))
    have hux : ContDiff ℝ (2 : ℕ) (fun s ↦ u (x_p, s)) := hu2.comp (by fun_prop)
    have hum : ContDiff ℝ (2 : ℕ) (fun s ↦ u (x_p - h, s)) := hu2.comp (by fun_prop)
    have hbd := abs_linearInterp_fine_sub_le (f := g) hT.le hNc hβ hq1 hqN hr
      (by exact_mod_cast (contDiff_const.mul (hux.sub hum)).contDiffOn) (fun s hs ↦ by
        have hT2_1 := contDiff_pD (n := 1) (e := (0, 1)) (contDiff_pD (n := 2) (e := (0, 1)) hu3)
        have hmvt := (convex_Icc (x_p - h) x_p).norm_image_sub_le_of_norm_deriv_le
          (f := fun ξ ↦ pD (0, 1) (pD (0, 1) u) (ξ, s)) (C := B₂)
          (fun x _ ↦ (hT2_1.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) x)
          (fun x _ ↦ by
            rw [Real.norm_eq_abs, ← pD_x_eq (hT2_1.differentiable (by simp)), pD_xtt_eq hu3]
            exact (hB₂ x s hs).2)
          (Set.left_mem_Icc.mpr (by linarith)) (Set.right_mem_Icc.mpr (by linarith))
        rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_sub_cancel, abs_of_pos hh] at hmvt
        have hid : iteratedDeriv 2 g s =
            (pD (0, 1) (pD (0, 1) u) (x_p, s) - pD (0, 1) (pD (0, 1) u) (x_p - h, s)) / h := by
          dsimp [g]; rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_sub
            (hux.contDiffAt.of_le (by norm_num)) (hum.contDiffAt.of_le (by norm_num)),
            pD_tt_eq hu2, pD_tt_eq hu2]; ring
        rw [hid, abs_div, abs_of_pos hh, div_le_iff₀ hh]; exact hmvt.trans_eq (by ring))
    have hsub1 : ∀ {t}, t ∈ Set.Icc 0 T → u (spatialNode a L M (p - 1), t) = u (x_p - h, t) :=
      fun {t} ht ↦ by
        dsimp only [x_p, h]
        exact periodic_eval_spatialNode_sub_one (f := fun ξ ↦ u (ξ, t)) (fun x ↦ hper x t ht) p
    have htm : ∀ {q'}, q' ≤ N_c → timeNode τ_c q' ∈ Set.Icc 0 T := fun hq' ↦ by
      simpa only [τ_c, coarseTimeStep_apply] using timeNode_mem_Icc_of_le hT.le hNc hq'
    have htf_mem : timeNode τ_f ((q - 1) * β_τ + r) ∈ Set.Icc 0 T := by
      simpa only [τ_f, fineTimeStep_apply, fineGridCount_apply] using
        timeNode_mem_Icc_of_le hT.le (Nat.mul_pos hβ hNc) (by nlinarith [Nat.sub_add_cancel hq1])
    have hq1_mem : timeNode τ_c (q - 1) ∈ Set.Icc 0 T := htm (Nat.sub_le q 1 |>.trans hqN)
    have hq_mem : timeNode τ_c q ∈ Set.Icc 0 T := htm hqN
    dsimp only at hbd
    rwa [show backwardDiffX h (fun p ↦ u (spatialNode a L M p, timeNode τ_f ((q - 1) * β_τ + r)) -
        ((1 - w) * u (spatialNode a L M p, timeNode τ_c (q - 1)) +
          w * u (spatialNode a L M p, timeNode τ_c q))) p =
        g (timeNode τ_f ((q - 1) * β_τ + r)) -
          ((1 - w) * g (timeNode τ_c (q - 1)) + w * g (timeNode τ_c q)) by
      rw [backwardDiffX_apply, hsub1 htf_mem, hsub1 hq1_mem, hsub1 hq_mem]; dsimp [g, x_p, h]; ring,
      abs_sub_comm]

/-! ### 3. Theorem 5.2: Step II unconditional and asymptotic convergence estimates -/

private lemma gridH1Seminorm_le_sqrt_mul_gridMaxNorm {L : ℝ} (hL : 0 < L) {M : ℕ} [NeZero M]
    (v : ZMod M → ℝ) : gridH1Seminorm (spatialStep L M) v ≤
      Real.sqrt L * gridMaxNorm (backwardDiffX (spatialStep L M) v) := by
  simpa using gridL2Norm_le_sqrt_mul_gridMaxNorm hL (backwardDiffX (spatialStep L M) v)
private lemma norm_convex_le {M : ℕ} (N : (ZMod M → ℝ) → ℝ)
    (hadd : ∀ u v, N (u + v) ≤ N u + N v) (hsmul : ∀ c v, N (c • v) = |c| * N v)
    {α B : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) {v₀ v₁ : ZMod M → ℝ}
    (h0 : N v₀ ≤ B) (h1 : N v₁ ≤ B) : N ((1 - α) • v₀ + α • v₁) ≤ B := by
  have ht := (hadd ((1 - α) • v₀) (α • v₁)).trans_eq (by
    rw [hsmul, hsmul, abs_of_nonneg (sub_nonneg.mpr hα.2), abs_of_nonneg hα.1])
  nlinarith only [ht, mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr hα.2),
    mul_le_mul_of_nonneg_left h1 hα.1]
private lemma norm_sub_le_add {M : ℕ} (N : (ZMod M → ℝ) → ℝ)
    (hadd : ∀ u v, N (u + v) ≤ N u + N v) (hsmul : ∀ c v, N (c • v) = |c| * N v)
    (u v : ZMod M → ℝ) : N (u - v) ≤ N u + N v := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ v]
  exact (hadd u ((-1 : ℝ) • v)).trans_eq (by rw [hsmul, abs_neg, abs_one, one_mul])

/-- Theorem 5.2 (unconditional $L^\infty$, $L^2$, and $H^1$ rough-solution bounds): there exists
a constant $\widetilde{C} > 0$ independent of $a$, $M$, $N_c$, and $\beta_\tau$ such that
`gridMaxNorm`, `gridL2Norm`, and `gridH1Seminorm` of `roughErrorU` are all bounded by
$\widetilde{C}$. -/
theorem step2_rough_max_unconditional {μ lam L T : ℝ}
    (hμ : 0 < μ) (hlam : 0 ≤ lam) (hL : 0 < L) (hT : 0 < T)
    {φ : ℝ → ℝ} {u w : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 7 u)
    (hsys : IsBBMBSystemSolution μ lam L T φ u w) :
    ∃ C_tilde : ℝ, 0 < C_tilde ∧
      ∀ (a : ℝ) (M : ℕ) [NeZero M] (N_c β_τ : ℕ), 0 < N_c → 0 < β_τ →
        ∀ {u_c w_c u_f w_f : ℕ → ZMod M → ℝ},
          IsStep1Solution μ lam a L T M N_c φ u_c w_c →
          IsStep2Solution L M N_c β_τ u_c u_f w_f →
          ∀ k ∈ Finset.Icc 0 (fineGridCount N_c β_τ),
            gridMaxNorm (roughErrorU a L T M N_c β_τ u u_f k) ≤ C_tilde ∧
              gridL2Norm (spatialStep L M) (roughErrorU a L T M N_c β_τ u u_f k) ≤ C_tilde ∧
              gridH1Seminorm (spatialStep L M) (roughErrorU a L T M N_c β_τ u u_f k) ≤ C_tilde := by
  have hsys_src := (isBBMBSystemSolution_def μ lam L T φ u w).mp hsys
  obtain ⟨_, _, _, hinit⟩ := (isBBMBSystemWithSource_iff μ lam L T φ _ u w).mp hsys_src
  obtain ⟨C₀, _, _, hC₀⟩ := exists_uniform_c0_bound hL hT hu hsys_src
  let E_max : ℝ := (1 + (7 / 4 : ℝ) * μ) * L * C₀ ^ 2
  let U_max : ℝ :=
    (1 / Real.sqrt L) * Real.sqrt E_max + (Real.sqrt L / 2) * Real.sqrt (E_max / μ)
  let C_tilde : ℝ := max (C₀ + U_max)
    (max (Real.sqrt L * C₀ + Real.sqrt E_max) (Real.sqrt L * C₀ + Real.sqrt (E_max / μ))) + 1
  refine ⟨C_tilde, by dsimp [C_tilde, U_max, E_max]; positivity,
    fun a M _ N_c β_τ hNc hβ u_c w_c u_f w_f hs1 hs2 k hk ↦ ?_⟩
  set h := spatialStep L M; set τ_f := fineTimeStep T N_c β_τ
  have hh : 0 < h := spatialStep_pos hL M; set v₀ := sampleSpatial a L M φ
  have hC₀_0 := hC₀ a 1 M 0 (by simp [timeNode_apply, hT.le]); dsimp only at hC₀_0
  rw [show sampleSpaceTime a L 1 M u 0 = v₀ from funext fun p ↦ by
    simp [v₀, sampleSpatial_apply, sampleSpaceTime_apply, timeNode_apply, hinit]] at hC₀_0
  have hv₀_l2 := (gridL2Norm_le_sqrt_mul_gridMaxNorm hL v₀).trans
    (mul_le_mul_of_nonneg_left hC₀_0.1 (by positivity))
  have hv₀_h1 := (gridH1Seminorm_le_sqrt_mul_gridMaxNorm hL v₀).trans
    (mul_le_mul_of_nonneg_left hC₀_0.2.2.2.1 (by positivity))
  have hw₀_l2 : h * gridL2Norm h (compactSecondDiff L hL M v₀) ≤ 3 * (Real.sqrt L * C₀) := by
    have h2 : gridL2Norm h (secondDiffX h v₀) ≤ (2 / h) * gridH1Seminorm h v₀ := by
      have hsf : secondDiffX h v₀ = backwardDiffX h (forwardDiffX h v₀) := funext fun p ↦ by
        rw [secondDiffX_eq_threePoint, backwardDiffX_apply, forwardDiffX_apply,
          forwardDiffX_apply, sub_add_cancel]; ring
      have heq : gridL2Norm h (backwardDiffX h (forwardDiffX h v₀)) =
          gridH1Seminorm h (forwardDiffX h v₀) := by
        rw [gridH1Seminorm_apply, gridL2Norm_apply, gridH1Inner_apply, gridInner_apply]
      rw [hsf, heq]
      exact (gridH1Seminorm_le_two_div_step_gridL2Norm hh (forwardDiffX h v₀)).trans_eq
        (by rw [gridL2Norm_forwardDiffX_eq_gridH1Seminorm])
    have h3 : h * gridL2Norm h (compactSecondDiff L hL M v₀) ≤ 3 * gridH1Seminorm h v₀ :=
      (mul_le_mul_of_nonneg_left ((compactSecondDiff_apply L hL M v₀ ▸
          gridL2Norm_padeLinearEquiv_symm_le hL (secondDiffX h v₀)).trans
        (mul_le_mul_of_nonneg_left h2 (by norm_num))) hh.le).trans_eq (by field_simp [hh.ne'])
    linarith only [h3, hv₀_h1]
  have hE₀_le : initialDiscreteEnergy μ L hL v₀ ≤ E_max := by
    have hsq : ∀ {x c : ℝ}, 0 ≤ x → x ≤ c * (Real.sqrt L * C₀) → x ^ 2 ≤ c ^ 2 * (L * C₀ ^ 2) :=
      fun hx hxc ↦ by simpa [mul_pow, Real.sq_sqrt hL.le] using pow_le_pow_left₀ hx hxc 2
    rw [initialDiscreteEnergy_apply, compactSliceEnergy_apply]
    have hdrop : -(h ^ 4 / 144) * gridH1Seminorm h (compactSecondDiff L hL M v₀) ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg _)
    have h1 := hsq (c := 1) (gridL2Norm_nonneg h v₀) (by linarith only [hv₀_l2])
    have h2 := hsq (c := 1) (gridH1Seminorm_nonneg h v₀) (by linarith only [hv₀_h1])
    have h3 := hsq (c := 3) (mul_nonneg hh.le (gridL2Norm_nonneg h _)) hw₀_l2
    dsimp [h, E_max] at h1 h2 h3 hdrop ⊢; nlinarith only [h1, h2, h3, hdrop, hμ]
  have hap := step1_apriori_bounds hμ hlam hL hT hNc hs1
  obtain ⟨q₀, hq₀, q₁, hq₁, α, hα, hconv⟩ := step2Interp_convex_combination hβ hk u_c
  have huf_eq : u_f k = (1 - α) • u_c q₀ + α • u_c q₁ :=
    hconv ▸ funext fun p ↦ ((isStep2Solution_iff _ _ _ _ _ _ _).mp hs2).1 k hk p
  have hrtE := Real.sqrt_le_sqrt hE₀_le
  have hrtμ := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hE₀_le hμ.le)
  have huf_l2 := huf_eq ▸ norm_convex_le (gridL2Norm h) (gridL2Norm_add_le hh.le)
    (gridL2Norm_smul h) hα ((hap q₀ hq₀).1.trans hrtE) ((hap q₁ hq₁).1.trans hrtE)
  have huf_h1 := huf_eq ▸ norm_convex_le (gridH1Seminorm h) (gridH1Seminorm_add_le hh.le)
    (gridH1Seminorm_smul h) hα ((hap q₀ hq₀).2.1.trans hrtμ) ((hap q₁ hq₁).2.1.trans hrtμ)
  have huf_max : gridMaxNorm (u_f k) ≤ U_max :=
    have hrt : ∀ q ∈ Finset.Icc 0 N_c, gridMaxNorm (u_c q) ≤ U_max := fun q hq ↦
      (hap q hq).2.2.2.trans (add_le_add (mul_le_mul_of_nonneg_left hrtE (by positivity))
        (mul_le_mul_of_nonneg_left hrtμ (by positivity)))
    huf_eq ▸ norm_convex_le gridMaxNorm gridMaxNorm_add_le gridMaxNorm_smul hα
      (hrt q₀ hq₀) (hrt q₁ hq₁)
  have hC₀_k := hC₀ a τ_f M k (by
    rw [Finset.mem_Icc, fineGridCount_apply] at hk
    simpa only [τ_f, fineTimeStep_apply, fineGridCount_apply] using
      timeNode_mem_Icc_of_le hT.le (Nat.mul_pos hβ hNc) hk.2)
  rw [show roughErrorU a L T M N_c β_τ u u_f k = sampleSpaceTime a L τ_f M u k - u_f k from
    funext fun p ↦ by simp [roughErrorU_apply, τ_f]]
  have hl2_s := (gridL2Norm_le_sqrt_mul_gridMaxNorm hL (sampleSpaceTime a L τ_f M u k)).trans
    (mul_le_mul_of_nonneg_left hC₀_k.1 (by positivity))
  have hh1_s := (gridH1Seminorm_le_sqrt_mul_gridMaxNorm hL (sampleSpaceTime a L τ_f M u k)).trans
    (mul_le_mul_of_nonneg_left hC₀_k.2.2.2.1 (by positivity))
  refine ⟨(norm_sub_le_add gridMaxNorm gridMaxNorm_add_le gridMaxNorm_smul _ _).trans
      ((add_le_add hC₀_k.1 huf_max).trans ((le_max_left _ _).trans (le_add_of_nonneg_right
        zero_le_one))),
    (norm_sub_le_add (gridL2Norm h) (gridL2Norm_add_le hh.le) (gridL2Norm_smul h) _ _).trans
      ((add_le_add hl2_s huf_l2).trans
        (((le_max_left _ _).trans (le_max_right _ _)).trans (le_add_of_nonneg_right zero_le_one))),
    (norm_sub_le_add (gridH1Seminorm h) (gridH1Seminorm_add_le hh.le)
        (gridH1Seminorm_smul h) _ _).trans
      ((add_le_add hh1_s huf_h1).trans
        (((le_max_right _ _).trans (le_max_right _ _)).trans
          (le_add_of_nonneg_right zero_le_one)))⟩

/-- Theorem 5.2: Step II rough-solution convergence in the discrete $L^2$,
$H^1$, and $L^\infty$ norms under the Step I smallness threshold $\tau_c^2 + h^4 \le 1 / C$. -/
theorem step2_rough_convergence {μ lam L T : ℝ}
    (hμ : 0 < μ) (hlam : 0 < lam) (hL : 0 < L) (hT : 0 < T)
    {φ : ℝ → ℝ} {u w : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 7 u)
    (hsys : IsBBMBSystemSolution μ lam L T φ u w) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (a : ℝ) (M : ℕ) [NeZero M] (N_c β_τ : ℕ), 0 < N_c → 0 < β_τ →
        let τ_c := coarseTimeStep T N_c; let h := spatialStep L M
        ∀ {u_c w_c u_f w_f : ℕ → ZMod M → ℝ},
          IsStep1Solution μ lam a L T M N_c φ u_c w_c →
          IsStep2Solution L M N_c β_τ u_c u_f w_f →
          τ_c ^ 2 + h ^ 4 ≤ 1 / C →
          ∀ k ∈ Finset.Icc 0 (fineGridCount N_c β_τ),
            gridL2Norm h (roughErrorU a L T M N_c β_τ u u_f k) ≤ C * (τ_c ^ 2 + h ^ 4) ∧
              gridH1Seminorm h (roughErrorU a L T M N_c β_τ u u_f k) ≤ C * (τ_c ^ 2 + h ^ 4) ∧
              gridMaxNorm (roughErrorU a L T M N_c β_τ u u_f k) ≤ C * (τ_c ^ 2 + h ^ 4) := by
  have hsys_src := (isBBMBSystemSolution_def μ lam L T φ u w).mp hsys
  obtain ⟨_, _, hper, _⟩ := (isBBMBSystemWithSource_iff μ lam L T φ _ u w).mp hsys_src
  obtain ⟨B₂, hB₂_nn, hB₂⟩ := exists_time_secondDeriv_bounds hL hT hu hper
  obtain ⟨C₁, hC₁_pos, hbd_l2⟩ := step1_l2_max_convergence hμ hlam hL hT hu hsys
  obtain ⟨C₂, hC₂_pos, hbd_h1⟩ := step1_h1_convergence hμ hlam hL hT hu hsys
  let C_core : ℝ := max C₁ C₂ + (Real.sqrt L / 8 : ℝ) * B₂
  let C : ℝ := max (max C₁ C₂) (max C_core ((1 / Real.sqrt L + Real.sqrt L / 2) * C_core))
  refine ⟨C, lt_of_lt_of_le (lt_of_lt_of_le hC₁_pos (le_max_left _ _)) (le_max_left _ _),
    fun a M _ N_c β_τ hNc hβ u_c w_c u_f w_f hs1 hs2 hsmall k hk ↦ ?_⟩
  set τ_c := coarseTimeStep T N_c; set τ_f := fineTimeStep T N_c β_τ; set h := spatialStep L M
  have hh : 0 < h := spatialStep_pos hL M; have hpow_nn : 0 ≤ τ_c ^ 2 + h ^ 4 := by positivity
  have hsmall₁ : τ_c ^ 2 + h ^ 4 ≤ 1 / C₁ := hsmall.trans
    (div_le_div_of_nonneg_left zero_le_one hC₁_pos (le_trans (le_max_left _ _) (le_max_left _ _)))
  have hsmall₂ : τ_c ^ 2 + h ^ 4 ≤ 1 / C₂ := hsmall.trans
    (div_le_div_of_nonneg_left zero_le_one hC₂_pos (le_trans (le_max_right _ _) (le_max_left _ _)))
  have hk_le : k ≤ β_τ * N_c :=
    by simpa only [Finset.mem_Icc, fineGridCount_apply] using (Finset.mem_Icc.mp hk).2
  have h_l2_h1 : gridL2Norm h (roughErrorU a L T M N_c β_τ u u_f k) ≤ C_core * (τ_c ^ 2 + h ^ 4) ∧
      gridH1Seminorm h (roughErrorU a L T M N_c β_τ u u_f k) ≤ C_core * (τ_c ^ 2 + h ^ 4) := by
    rcases eq_or_lt_of_le hk_le with rfl | hk_lt
    · have herr_eq : roughErrorU a L T M N_c β_τ u u_f (β_τ * N_c) =
          coarseErrorU a L T M N_c u u_c N_c := funext fun p ↦ by
        rw [roughErrorU_apply, coarseErrorU_apply,
          ((isStep2Solution_iff _ _ _ _ _ _ _).mp hs2).1 (β_τ * N_c) hk p,
          mul_comm β_τ N_c, step2Interp_mul_right hβ u_c N_c p, sampleSpaceTime_apply,
          sampleSpaceTime_apply, timeNode_apply, timeNode_apply, fineTimeStep_apply,
          coarseTimeStep_apply]
        have hNc_ne : (N_c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNc.ne'
        have hβ_ne : (β_τ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hβ.ne'; push_cast; field_simp
      rw [herr_eq]
      have hN_mem : N_c ∈ Finset.Icc 0 N_c := Finset.mem_Icc.mpr ⟨Nat.zero_le _, le_rfl⟩
      have hrem_nn : 0 ≤ (Real.sqrt L / 8 : ℝ) * B₂ := by positivity
      exact ⟨(hbd_l2 a M N_c hNc hs1 hsmall₁ N_c hN_mem).1.trans (mul_le_mul_of_nonneg_right
          (by dsimp [C_core]; linarith only [le_max_left C₁ C₂, hrem_nn]) hpow_nn),
        (hbd_h1 a M N_c hNc hs1 hsmall₂ N_c hN_mem).trans (mul_le_mul_of_nonneg_right
          (by dsimp [C_core]; linarith only [le_max_right C₁ C₂, hrem_nn]) hpow_nn)⟩
    · set q := k / β_τ + 1; set r := k % β_τ; set w_α : ℝ := (r : ℝ) / (β_τ : ℝ)
      have hq1 : 1 ≤ q := Nat.le_add_left 1 _; have hr : r < β_τ := Nat.mod_lt k hβ
      have hqN : q ≤ N_c := (Nat.div_lt_iff_lt_mul hβ).mpr (by rwa [mul_comm])
      have hk_eq : k = (q - 1) * β_τ + r := by
        change k = ((k / β_τ + 1) - 1) * β_τ + k % β_τ
        rw [Nat.add_sub_cancel, mul_comm]; exact (Nat.div_add_mod k β_τ).symm
      have hw_mem : w_α ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by positivity, div_le_one_of_le₀ (Nat.cast_le.mpr hr.le) (by positivity)⟩
      let cpart : ZMod M → ℝ := (1 - w_α) • coarseErrorU a L T M N_c u u_c (q - 1) +
        w_α • coarseErrorU a L T M N_c u u_c q
      let rem : ZMod M → ℝ := fun p ↦ u (spatialNode a L M p, timeNode τ_f ((q - 1) * β_τ + r)) -
        ((1 - w_α) * u (spatialNode a L M p, timeNode τ_c (q - 1)) +
          w_α * u (spatialNode a L M p, timeNode τ_c q))
      have hsplit : roughErrorU a L T M N_c β_τ u u_f k = cpart + rem := funext fun p ↦ by
        have huf := ((isStep2Solution_iff _ _ _ _ _ _ _).mp hs2).1 k hk p
        rw [hk_eq, step2Interp_subgrid u_c hq1 hr p] at huf
        simp only [cpart, rem, roughErrorU_apply, coarseErrorU_apply, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, sampleSpaceTime_apply, huf, hk_eq, τ_f, τ_c, w_α]; ring
      obtain ⟨hrem_max, hrem_bwd⟩ := backwardDiffX_timeInterp_rem_le (a := a) (M := M) hL hT
        hNc hβ hq1 hqN hr.le hu hper hB₂
      have hrem_bd : ∀ {v : ZMod M → ℝ}, gridMaxNorm v ≤ (1 / 8 : ℝ) * B₂ * τ_c ^ 2 →
          Real.sqrt L * gridMaxNorm v ≤ (Real.sqrt L / 8 : ℝ) * B₂ * (τ_c ^ 2 + h ^ 4) := fun hv ↦
        (mul_le_mul_of_nonneg_left hv (Real.sqrt_nonneg L)).trans
          (by linarith only [show (0 : ℝ) ≤ (Real.sqrt L / 8) * B₂ * h ^ 4 by positivity])
      have hl2_c := norm_convex_le (gridL2Norm h) (gridL2Norm_add_le hh.le) (gridL2Norm_smul h)
        hw_mem (hbd_l2 a M N_c hNc hs1 hsmall₁ (q - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).1
        (hbd_l2 a M N_c hNc hs1 hsmall₁ q (Finset.mem_Icc.mpr ⟨by omega, hqN⟩)).1
      have hh1_c := norm_convex_le (gridH1Seminorm h) (gridH1Seminorm_add_le hh.le)
        (gridH1Seminorm_smul h) hw_mem
        (hbd_h1 a M N_c hNc hs1 hsmall₂ (q - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
        (hbd_h1 a M N_c hNc hs1 hsmall₂ q (Finset.mem_Icc.mpr ⟨by omega, hqN⟩))
      rw [hsplit]; dsimp [C_core]
      exact ⟨by linarith only [gridL2Norm_add_le hh.le cpart rem, hl2_c,
          (gridL2Norm_le_sqrt_mul_gridMaxNorm hL rem).trans (hrem_bd hrem_max),
          mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) hpow_nn],
        by linarith only [gridH1Seminorm_add_le hh.le cpart rem, hh1_c,
          (gridH1Seminorm_le_sqrt_mul_gridMaxNorm hL rem).trans (hrem_bd hrem_bwd),
          mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) hpow_nn]⟩
  have hcore_le : C_core ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  refine ⟨h_l2_h1.1.trans (mul_le_mul_of_nonneg_right hcore_le hpow_nn),
    h_l2_h1.2.trans (mul_le_mul_of_nonneg_right hcore_le hpow_nn), ?_⟩
  linarith only [gridMaxNorm_le_l2_add_h1 hL (roughErrorU a L T M N_c β_τ u u_f k),
    mul_le_mul_of_nonneg_left h_l2_h1.1 (by positivity : 0 ≤ 1 / Real.sqrt L),
    mul_le_mul_of_nonneg_left h_l2_h1.2 (by positivity : 0 ≤ Real.sqrt L / 2),
    mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_right _ _) :
      (1 / Real.sqrt L + Real.sqrt L / 2) * C_core ≤ C) hpow_nn]

/-! ### 4. Eqs. (5.21)--(5.23): Step II Padé auxiliary error equation and bounds -/

private lemma hsq_pade_split {h : ℝ} (hh : h ≠ 0) {a b c : ℝ}
    (habc : a ≤ (6 / h ^ 2) * b + (3 / 2 : ℝ) * c) :
    h ^ 2 * a ≤ 6 * b + h ^ 2 * ((3 / 2 : ℝ) * c) :=
  (mul_le_mul_of_nonneg_left habc (sq_nonneg h)).trans_eq
    (by rw [mul_add, ← mul_assoc, mul_div_cancel₀ 6 (pow_ne_zero 2 hh)])

/-- Eq. (5.21): exact compact Padé auxiliary error relation satisfied
by `(roughErrorU, roughErrorW)` on the fine temporal grid. -/
theorem step2_aux_pade_eq {a L T : ℝ} {M N_c β_τ : ℕ}
    {u w : ℝ × ℝ → ℝ} {u_c u_f w_f : ℕ → ZMod M → ℝ}
    (hstep2 : IsStep2Solution L M N_c β_τ u_c u_f w_f)
    {k : ℕ} (hk : k ∈ Finset.Icc 0 (fineGridCount N_c β_τ)) (p : ZMod M) :
    let h := spatialStep L M; let τ_f := fineTimeStep T N_c β_τ
    roughErrorW a L T M N_c β_τ w w_f k p =
      secondDiffX h (roughErrorU a L T M N_c β_τ u u_f k) p -
        (h ^ 2 / 12) * secondDiffX h (roughErrorW a L T M N_c β_τ w w_f k) p +
      truncErrorQ a L τ_f M u w k p := by
  dsimp only
  have h1 := ((isStep2Solution_iff L M N_c β_τ u_c u_f w_f).mp hstep2).2 k hk p
  have h2 := compactAux_exact_eq_truncErrorQ a L (fineTimeStep T N_c β_τ) M u w k p
  simp only [secondDiffX_apply, forwardDiffX_apply, backwardDiffX_apply,
    roughErrorU_apply, roughErrorW_apply] at h1 h2 ⊢; linear_combination h2 - h1

/-- Linear-operator form of Eq. (5.21) in terms of `padeLinearEquiv`. -/
theorem step2_aux_padeLinearEquiv_eq {a L T : ℝ} (hL : 0 < L) {M N_c β_τ : ℕ} [NeZero M]
    {u w : ℝ × ℝ → ℝ} {u_c u_f w_f : ℕ → ZMod M → ℝ}
    (hstep2 : IsStep2Solution L M N_c β_τ u_c u_f w_f)
    {k : ℕ} (hk : k ∈ Finset.Icc 0 (fineGridCount N_c β_τ)) :
    padeLinearEquiv L hL M (roughErrorW a L T M N_c β_τ w w_f k) =
      secondDiffX (spatialStep L M) (roughErrorU a L T M N_c β_τ u u_f k) +
        truncErrorQ a L (fineTimeStep T N_c β_τ) M u w k := by
  ext p; rw [Pi.add_apply, padeLinearEquiv_apply, padeOperator_apply]
  linarith only [step2_aux_pade_eq (a := a) (T := T) (u := u) (w := w) hstep2 hk p]

/-- Discrete $L^2$ operator bound `‖δ_xx v‖ ≤ (4 / h^2) * ‖v‖` for `0 < h`. -/
theorem gridL2Norm_secondDiffX_le {h : ℝ} (hh : 0 < h) {M : ℕ} [NeZero M] (v : ZMod M → ℝ) :
    gridL2Norm h (secondDiffX h v) ≤ (4 / h ^ 2) * gridL2Norm h v := by
  rw [show secondDiffX h v = (1 / h ^ 2) • (shiftPlus v + ((-2 : ℝ) • v + shiftMinus v)) from
      funext fun p ↦ by rw [secondDiffX_eq_threePoint]; simp; ring,
    gridL2Norm_smul, abs_of_pos (one_div_pos.mpr (sq_pos_of_pos hh))]
  have h1 := gridL2Norm_add_le hh.le (shiftPlus v) ((-2 : ℝ) • v + shiftMinus v)
  have h2 := gridL2Norm_add_le hh.le ((-2 : ℝ) • v) (shiftMinus v)
  simp only [gridL2Norm_shiftPlus, gridL2Norm_shiftMinus, gridL2Norm_smul, abs_neg, abs_two]
    at h1 h2
  exact (mul_le_mul_of_nonneg_left (h1.trans (add_le_add le_rfl h2)) (by positivity)).trans_eq
    (by ring)

/-- Discrete $L^\infty$ operator bound `‖δ_xx v‖_∞ ≤ (4 / h^2) * ‖v‖_∞` for `0 < h`. -/
theorem gridMaxNorm_secondDiffX_le {h : ℝ} (hh : 0 < h) {M : ℕ} [NeZero M] (v : ZMod M → ℝ) :
    gridMaxNorm (secondDiffX h v) ≤ (4 / h ^ 2) * gridMaxNorm v := by
  refine (gridMaxNorm_le_iff _).mpr fun p ↦ ?_
  rw [secondDiffX_eq_threePoint, abs_div, abs_of_pos (sq_pos_of_pos hh),
    div_le_iff₀ (sq_pos_of_pos hh)]
  have h2 := abs_sub (v (p + 1)) (2 * v p); rw [abs_mul, abs_two] at h2
  exact (show |v (p + 1) - 2 * v p + v (p - 1)| ≤ 4 * gridMaxNorm v by
    linarith only [abs_add_le (v (p + 1) - 2 * v p) (v (p - 1)), h2,
      abs_apply_le_gridMaxNorm v (p + 1), abs_apply_le_gridMaxNorm v p,
      abs_apply_le_gridMaxNorm v (p - 1)]).trans_eq (by field_simp [hh.ne'])

/-- Uniform $L^\infty$ coercivity lower bound `(2 / 3) * ‖v‖_∞ ≤ ‖padeOperator h v‖_∞` for
nonzero `h`. -/
theorem gridMaxNorm_padeOperator_ge {h : ℝ} (hh : h ≠ 0) {M : ℕ} [NeZero M] (v : ZMod M → ℝ) :
    (2 / 3 : ℝ) * gridMaxNorm v ≤ gridMaxNorm (padeOperator h v) := by
  have hv_le : gridMaxNorm v ≤
      (6 / 5 : ℝ) * (gridMaxNorm (padeOperator h v) + (1 / 6 : ℝ) * gridMaxNorm v) :=
    (gridMaxNorm_le_iff v).mpr fun p ↦ by
      have hv_eq : (5 / 6 : ℝ) * v p =
          padeOperator h v p - (1 / 12 : ℝ) * (v (p + 1) + v (p - 1)) := by
        rw [padeOperator_apply, secondDiffX_eq_threePoint]; field_simp; ring
      have h1 := abs_sub (padeOperator h v p) ((1 / 12 : ℝ) * (v (p + 1) + v (p - 1)))
      rw [← hv_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 6), abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 12)] at h1
      linarith only [h1, abs_add_le (v (p + 1)) (v (p - 1)),
        abs_apply_le_gridMaxNorm (padeOperator h v) p,
        abs_apply_le_gridMaxNorm v (p + 1), abs_apply_le_gridMaxNorm v (p - 1)]
  linarith only [hv_le]

/-- Eq. (5.22): discrete $L^2$ bound for `roughErrorW` in terms of
`roughErrorU` and `truncErrorQ`. -/
theorem step2_roughW_l2_le {a L T : ℝ} (hL : 0 < L) {M N_c β_τ : ℕ} [NeZero M]
    {u w : ℝ × ℝ → ℝ} {u_c u_f w_f : ℕ → ZMod M → ℝ}
    (hstep2 : IsStep2Solution L M N_c β_τ u_c u_f w_f)
    {k : ℕ} (hk : k ∈ Finset.Icc 0 (fineGridCount N_c β_τ)) :
    let h := spatialStep L M; let τ_f := fineTimeStep T N_c β_τ
    gridL2Norm h (roughErrorW a L T M N_c β_τ w w_f k) ≤
      (6 / h ^ 2) * gridL2Norm h (roughErrorU a L T M N_c β_τ u u_f k) +
        (3 / 2 : ℝ) * gridL2Norm h (truncErrorQ a L τ_f M u w k) := by
  dsimp only; set h := spatialStep L M; set τ_f := fineTimeStep T N_c β_τ
  have hh : 0 < h := spatialStep_pos hL M
  have hp := (LinearEquiv.eq_symm_apply (padeLinearEquiv L hL M)).mpr
    (step2_aux_padeLinearEquiv_eq (a := a) (T := T) (u := u) (w := w) hL hstep2 hk)
  linarith only [hp ▸ gridL2Norm_padeLinearEquiv_symm_le hL
      (secondDiffX h (roughErrorU a L T M N_c β_τ u u_f k) + truncErrorQ a L τ_f M u w k),
    gridL2Norm_add_le hh.le (secondDiffX h (roughErrorU a L T M N_c β_τ u u_f k))
      (truncErrorQ a L τ_f M u w k),
    gridL2Norm_secondDiffX_le hh (roughErrorU a L T M N_c β_τ u u_f k),
    show (3 / 2 : ℝ) * ((4 / h ^ 2) * gridL2Norm h (roughErrorU a L T M N_c β_τ u u_f k)) =
      (6 / h ^ 2) * gridL2Norm h (roughErrorU a L T M N_c β_τ u u_f k) by ring]

/-- Scaled $L^2$ convergence `h^2 * ‖(ρ_f)^k‖ ≤ C * (τ_c^2 + h^4)` under the Step I smallness
condition. -/
theorem step2_roughW_h2_l2_convergence {μ lam L T : ℝ}
    (hμ : 0 < μ) (hlam : 0 < lam) (hL : 0 < L) (hT : 0 < T)
    {φ : ℝ → ℝ} {u w : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 7 u)
    (hsys : IsBBMBSystemSolution μ lam L T φ u w) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (a : ℝ) (M : ℕ) [NeZero M] (N_c β_τ : ℕ), 0 < N_c → 0 < β_τ →
        let τ_c := coarseTimeStep T N_c; let h := spatialStep L M
        ∀ {u_c w_c u_f w_f : ℕ → ZMod M → ℝ},
          IsStep1Solution μ lam a L T M N_c φ u_c w_c →
          IsStep2Solution L M N_c β_τ u_c u_f w_f →
          τ_c ^ 2 + h ^ 4 ≤ 1 / C →
          ∀ k ∈ Finset.Icc 0 (fineGridCount N_c β_τ),
            h ^ 2 * gridL2Norm h (roughErrorW a L T M N_c β_τ w w_f k) ≤ C * (τ_c ^ 2 + h ^ 4) := by
  obtain ⟨C₁, hC₁_pos, hbd₁⟩ := step2_rough_convergence hμ hlam hL hT hu hsys
  obtain ⟨C_tr, hCtr_pos, htr⟩ := exists_truncation_bounds_hom hL hT hu hsys
  let C : ℝ := max 1 (max C₁ (6 * C₁ + (3 / 2 : ℝ) * Real.sqrt L * C_tr))
  have hC_ge_1 : 1 ≤ C := le_max_left _ _; have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC_ge_1
  refine ⟨C, hC_pos, fun a M _ N_c β_τ hNc hβ u_c w_c u_f w_f hs1 hs2 hsmall k hk ↦ ?_⟩
  set τ_c := coarseTimeStep T N_c; set h := spatialStep L M; set τ_f := fineTimeStep T N_c β_τ
  have hh : 0 < h := spatialStep_pos hL M
  have hh2_le_1 : h ^ 2 ≤ 1 := by
    nlinarith only [hsmall.trans (div_le_one_of_le₀ hC_ge_1 hC_pos.le), sq_nonneg τ_c, sq_nonneg h]
  have he_l2 := (hbd₁ a M N_c β_τ hNc hβ hs1 hs2 (hsmall.trans (div_le_div_of_nonneg_left
    zero_le_one hC₁_pos (le_trans (le_max_left _ _) (le_max_right _ _)))) k hk).1
  have hNf_pos : 0 < fineGridCount N_c β_τ := fineGridCount_apply N_c β_τ ▸ Nat.mul_pos hβ hNc
  have hQ_l2 := (gridL2Norm_le_sqrt_mul_gridMaxNorm hL (truncErrorQ a L τ_f M u w k)).trans
    ((mul_le_mul_of_nonneg_left (((gridMaxNorm_le_iff _).mpr fun p ↦ by
        simpa only [τ_f, fineTimeStep_def] using (htr a M _ hNf_pos).2.1 k hk p).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg τ_c)) hCtr_pos.le))
      (Real.sqrt_nonneg L)).trans_eq (mul_assoc _ _ _).symm)
  have hw := step2_roughW_l2_le (a := a) (T := T) (u := u) (w := w) hL hs2 hk; dsimp only at hw
  have hq := mul_le_mul hh2_le_1 (mul_le_mul_of_nonneg_left hQ_l2 (by norm_num : (0 : ℝ) ≤ 3 / 2))
    (mul_nonneg (by norm_num) (gridL2Norm_nonneg _ _)) zero_le_one
  have h6e := mul_le_mul_of_nonneg_left he_l2 (by norm_num : (0 : ℝ) ≤ 6)
  have hC_ge : 6 * C₁ + (3 / 2 : ℝ) * Real.sqrt L * C_tr ≤ C :=
    (le_max_right _ _).trans (le_max_right _ _)
  dsimp only [τ_c, h] at hw hq h6e ⊢
  exact ((hsq_pade_split hh.ne' hw).trans (by linarith only [h6e, hq])).trans
    (mul_le_mul_of_nonneg_right hC_ge (by positivity))

/-- Eq. (5.23): discrete $L^\infty$ bound for `roughErrorW` in terms of `roughErrorU` and
`truncErrorQ`. -/
theorem step2_roughW_max_le {a L T : ℝ} (hL : 0 < L) {M N_c β_τ : ℕ} [NeZero M]
    {u w : ℝ × ℝ → ℝ} {u_c u_f w_f : ℕ → ZMod M → ℝ}
    (hstep2 : IsStep2Solution L M N_c β_τ u_c u_f w_f)
    {k : ℕ} (hk : k ∈ Finset.Icc 0 (fineGridCount N_c β_τ)) :
    let h := spatialStep L M; let τ_f := fineTimeStep T N_c β_τ
    gridMaxNorm (roughErrorW a L T M N_c β_τ w w_f k) ≤
      (6 / h ^ 2) * gridMaxNorm (roughErrorU a L T M N_c β_τ u u_f k) +
        (3 / 2 : ℝ) * gridMaxNorm (truncErrorQ a L τ_f M u w k) := by
  dsimp only; set h := spatialStep L M; set τ_f := fineTimeStep T N_c β_τ
  have hh : 0 < h := spatialStep_pos hL M
  have hp := step2_aux_padeLinearEquiv_eq (a := a) (T := T) (u := u) (w := w) hL hstep2 hk
  rw [padeLinearEquiv_apply] at hp
  have hge := gridMaxNorm_padeOperator_ge hh.ne' (roughErrorW a L T M N_c β_τ w w_f k)
  dsimp only [h] at hge ⊢; rw [hp] at hge
  have htri := (gridMaxNorm_add_le
      (secondDiffX (spatialStep L M) (roughErrorU a L T M N_c β_τ u u_f k))
      (truncErrorQ a L (fineTimeStep T N_c β_τ) M u w k)).trans
    (add_le_add (gridMaxNorm_secondDiffX_le hh _) le_rfl)
  dsimp only [τ_f]
  linarith only [hge, htri,
    show (3 / 2 : ℝ) *
        ((4 / spatialStep L M ^ 2) * gridMaxNorm (roughErrorU a L T M N_c β_τ u u_f k)) =
      (6 / spatialStep L M ^ 2) * gridMaxNorm (roughErrorU a L T M N_c β_τ u u_f k) by ring]

/-- Eq. (5.23): unconditional uniform bound
`h^2 * ‖(ρ_f)^k‖_∞ ≤ \widetilde{C}` for all `N_c, β_τ, M ≥ 1` without step-size smallness. -/
theorem step2_roughW_h2_max_unconditional {μ lam L T : ℝ}
    (hμ : 0 < μ) (hlam : 0 ≤ lam) (hL : 0 < L) (hT : 0 < T)
    {φ : ℝ → ℝ} {u w : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 7 u)
    (hsys : IsBBMBSystemSolution μ lam L T φ u w) :
    ∃ C_tilde : ℝ, 0 < C_tilde ∧
      ∀ (a : ℝ) (M : ℕ) [NeZero M] (N_c β_τ : ℕ), 0 < N_c → 0 < β_τ →
        ∀ {u_c w_c u_f w_f : ℕ → ZMod M → ℝ},
          IsStep1Solution μ lam a L T M N_c φ u_c w_c →
          IsStep2Solution L M N_c β_τ u_c u_f w_f →
          ∀ k ∈ Finset.Icc 0 (fineGridCount N_c β_τ),
            spatialStep L M ^ 2 * gridMaxNorm (roughErrorW a L T M N_c β_τ w w_f k) ≤
              C_tilde := by
  obtain ⟨C₁, _, hbd₁⟩ := step2_rough_max_unconditional hμ hlam hL hT hu hsys
  obtain ⟨C_tr, hCtr_pos, htr⟩ := exists_truncation_bounds_hom hL hT hu hsys
  let C_tilde : ℝ := 6 * C₁ + (3 / 2 : ℝ) * C_tr * L ^ 6
  refine ⟨C_tilde, by dsimp [C_tilde]; positivity,
    fun a M _ N_c β_τ hNc hβ u_c w_c u_f w_f hs1 hs2 k hk ↦ ?_⟩
  set h := spatialStep L M; set τ_f := fineTimeStep T N_c β_τ
  have hh : 0 < h := spatialStep_pos hL M
  have hh_le_L : h ≤ L := by
    dsimp [h]; rw [spatialStep_apply]; exact div_le_self hL.le (Nat.one_le_cast.mpr (NeZero.pos M))
  have hNf_pos : 0 < fineGridCount N_c β_τ := fineGridCount_apply N_c β_τ ▸ Nat.mul_pos hβ hNc
  have hQ_max : gridMaxNorm (truncErrorQ a L τ_f M u w k) ≤ C_tr * L ^ 4 :=
    ((gridMaxNorm_le_iff _).mpr fun p ↦ by
      simpa only [τ_f, fineTimeStep_def] using (htr a M _ hNf_pos).2.1 k hk p).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh.le hh_le_L 4) hCtr_pos.le)
  have hw := step2_roughW_max_le (a := a) (T := T) (u := u) (w := w) hL hs2 hk; dsimp only at hw
  have hq := mul_le_mul (pow_le_pow_left₀ hh.le hh_le_L 2)
    (mul_le_mul_of_nonneg_left hQ_max (by norm_num : (0 : ℝ) ≤ 3 / 2))
    (mul_nonneg (by norm_num) (gridMaxNorm_nonneg _)) (sq_nonneg L)
  dsimp [C_tilde]; linarith only [hsq_pade_split hh.ne' hw, mul_le_mul_of_nonneg_left
    (hbd₁ a M N_c β_τ hNc hβ hs1 hs2 k hk).1 (by norm_num : (0 : ℝ) ≤ 6), hq]

end Papers.arxiv_2601_00193
