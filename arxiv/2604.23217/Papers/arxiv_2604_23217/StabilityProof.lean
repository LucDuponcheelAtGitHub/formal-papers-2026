module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Gootzen and Michelle S. Chong,
   "Secure estimator design for Lur'e-type systems with nonuniformly and synchronously sampled
   measurements under attacks [extended version]", arXiv:2604.23217 (v1),
   https://arxiv.org/abs/2604.23217. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors or copyright holders is implied. See README.md. -/

public import Papers.arxiv_2604_23217.LyapunovDerivative
public import Papers.arxiv_2604_23217.LmiBlockRestriction
public import PaperLib.Analysis.ODE.ControlBarrier

import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Topology.Order.Compact

/-!
# Input-to-State Stability of the Coupled Multi-Observer and Secure Selection (Theorems 1 & 2)

This module completes the proof of Theorem 1 (`main-v1.tex:337-359`, Appendix A
`main-v1.tex:615-914`) and Theorem 2 (`main-v1.tex:416-422`) of Gootzen and
Chong (2026), *"Secure estimator design for Lur'e-type systems with nonuniformly and synchronously
sampled measurements under attacks [extended version]"* (`arXiv:2604.23217v1`):

- **Disturbance sup-norm on `[0, t]`**: `Papers.«arxiv-2604.23217».tripleVecNorm` and
  `Papers.«arxiv-2604.23217».disturbanceSupNorm`, together with finite-epoch boundedness
  `Papers.«arxiv-2604.23217».bddAbove_tripleVecNorm_of_sampled` requiring no continuity of the
  attack or measurement noise signals.
- **Multi-epoch Lyapunov-Krasovskii induction**:
  `Papers.«arxiv-2604.23217».epoch_lyap_iss_of_convex`
  chains `lyapUEpoch_le_affine_exp_Icc` and `lyapUEpoch_jump_le` across all sampling instants
  `t_0 < t_1 < ... ≤ s` on general finite index spaces `(ι, μ)`.
- **Theorem 1** (`Papers.«arxiv-2604.23217».thm_coupled_system`): global input-to-state stability
  of the stacked estimation error `\tilde{z}` with respect to `(δ, d, w ∘ sampleTime t)` under
  joint feasibility of `lmiCombined1` and `lmiCombined2`, with uniform class-`\mathcal{KL}` and
  class-`\mathcal{K}_\infty` gains `β_z, γ_z`.
- **Theorem 2** (`Papers.«arxiv-2604.23217».thm_multi_observer` and
  `Papers.«arxiv-2604.23217».thm_multi_observer_general`): attack-independent ISS bound on the
  selected state estimation error `x(s) - \hat{x}(s)` with respect to `(δ, d, η ∘ sampleTime t)`.

## Main declarations

- `Papers.«arxiv-2604.23217».tripleVecNorm`, `Papers.«arxiv-2604.23217».disturbanceSupNorm`.
- `Papers.«arxiv-2604.23217».thm_coupled_system`.
- `Papers.«arxiv-2604.23217».thm_multi_observer_general`,
  `Papers.«arxiv-2604.23217».thm_multi_observer`.

## Source correspondence

- `main-v1.tex`, Section 4.3 (Theorem 1 at `main-v1.tex:337-359`, Theorem 2 at
  `main-v1.tex:416-422`) and Appendix A (`main-v1.tex:615-914`).
- `thm_multi_observer` matches Eq. `(13)` (`main-v1.tex:418`) under the standard
  common-initial-state convention `∀ o, x̂^o(0) = x̂₀`; `thm_multi_observer_general` removes that
  assumption using `‖\tilde{z}(0)‖`.
- Statements use the jointly feasible combined LMIs `lmiCombined1` and `lmiCombined2` (since
  Eqs. `(11)`–`(12)` and Eq. `(38)` are infeasible when `0 < Tmax` and `P₂ > 0`).
-/

public section

open Filter Matrix MeasureTheory Set WithLp
open scoped Matrix.Norms.L2Operator NNReal

namespace Papers.arxiv_2604_23217

open PaperLib

/-! ### 1. Interval Sup-Norm of Piecewise-Sampled Disturbance Triples -/

section DisturbanceSupNorm

/-- Instantaneous Euclidean norm `√(‖f₁ s‖² + ‖f₂ s‖² + ‖f₃ s‖²)` of a 3-component
disturbance triple. -/
@[expose] noncomputable def tripleVecNorm {E₁ E₂ E₃ : Type*} [Norm E₁] [Norm E₂] [Norm E₃]
    (f₁ : ℝ → E₁) (f₂ : ℝ → E₂) (f₃ : ℝ → E₃) (s : ℝ) : ℝ :=
  Real.sqrt (‖f₁ s‖ ^ 2 + ‖f₂ s‖ ^ 2 + ‖f₃ s‖ ^ 2)

lemma tripleVecNorm_def {E₁ E₂ E₃ : Type*} [Norm E₁] [Norm E₂] [Norm E₃]
    (f₁ : ℝ → E₁) (f₂ : ℝ → E₂) (f₃ : ℝ → E₃) (s : ℝ) :
    tripleVecNorm f₁ f₂ f₃ s = Real.sqrt (‖f₁ s‖ ^ 2 + ‖f₂ s‖ ^ 2 + ‖f₃ s‖ ^ 2) := rfl

lemma tripleVecNorm_nonneg {E₁ E₂ E₃ : Type*} [Norm E₁] [Norm E₂] [Norm E₃]
    (f₁ : ℝ → E₁) (f₂ : ℝ → E₂) (f₃ : ℝ → E₃) (s : ℝ) :
    0 ≤ tripleVecNorm f₁ f₂ f₃ s :=
  Real.sqrt_nonneg _

/-- Interval sup-norm `‖(f₁, f₂, f₃)‖_{[0, t]} = sup_{s ∈ [0, t]} √(‖f₁ s‖² + ‖f₂ s‖² + ‖f₃ s‖²)`.
-/
@[expose] noncomputable def disturbanceSupNorm {E₁ E₂ E₃ : Type*} [Norm E₁] [Norm E₂] [Norm E₃]
    (f₁ : ℝ → E₁) (f₂ : ℝ → E₂) (f₃ : ℝ → E₃) (t : ℝ) : ℝ :=
  sSup (tripleVecNorm f₁ f₂ f₃ '' Icc 0 t)

lemma disturbanceSupNorm_def {E₁ E₂ E₃ : Type*} [Norm E₁] [Norm E₂] [Norm E₃]
    (f₁ : ℝ → E₁) (f₂ : ℝ → E₂) (f₃ : ℝ → E₃) (t : ℝ) :
    disturbanceSupNorm f₁ f₂ f₃ t = sSup (tripleVecNorm f₁ f₂ f₃ '' Icc 0 t) := rfl

lemma disturbanceSupNorm_nonneg {E₁ E₂ E₃ : Type*} [Norm E₁] [Norm E₂] [Norm E₃]
    (f₁ : ℝ → E₁) (f₂ : ℝ → E₂) (f₃ : ℝ → E₃) {t : ℝ}
    (hbdd : BddAbove (tripleVecNorm f₁ f₂ f₃ '' Icc 0 t)) (ht : 0 ≤ t) :
    0 ≤ disturbanceSupNorm f₁ f₂ f₃ t :=
  (tripleVecNorm_nonneg f₁ f₂ f₃ 0).trans (le_csSup hbdd ⟨0, ⟨le_rfl, ht⟩, rfl⟩)

lemma tripleVecNorm_le_disturbanceSupNorm {E₁ E₂ E₃ : Type*} [Norm E₁] [Norm E₂] [Norm E₃]
    {f₁ : ℝ → E₁} {f₂ : ℝ → E₂} {f₃ : ℝ → E₃} {t s : ℝ}
    (hbdd : BddAbove (tripleVecNorm f₁ f₂ f₃ '' Icc 0 t)) (hs : s ∈ Icc 0 t) :
    tripleVecNorm f₁ f₂ f₃ s ≤ disturbanceSupNorm f₁ f₂ f₃ t :=
  le_csSup hbdd ⟨s, hs, rfl⟩

lemma norm_sq_le_disturbanceSupNorm_sq {E₁ E₂ E₃ : Type*} [Norm E₁] [Norm E₂] [Norm E₃]
    {f₁ : ℝ → E₁} {f₂ : ℝ → E₂} {f₃ : ℝ → E₃} {t s : ℝ}
    (hbdd : BddAbove (tripleVecNorm f₁ f₂ f₃ '' Icc 0 t)) (hs : s ∈ Icc 0 t) :
    ‖f₁ s‖ ^ 2 + ‖f₂ s‖ ^ 2 + ‖f₃ s‖ ^ 2 ≤ (disturbanceSupNorm f₁ f₂ f₃ t) ^ 2 := by
  have hle := tripleVecNorm_le_disturbanceSupNorm hbdd hs
  have hsq : 0 ≤ ‖f₁ s‖ ^ 2 + ‖f₂ s‖ ^ 2 + ‖f₃ s‖ ^ 2 := by positivity
  calc ‖f₁ s‖ ^ 2 + ‖f₂ s‖ ^ 2 + ‖f₃ s‖ ^ 2
      = (tripleVecNorm f₁ f₂ f₃ s) ^ 2 := (Real.sq_sqrt hsq).symm
    _ ≤ (disturbanceSupNorm f₁ f₂ f₃ t) ^ 2 :=
        pow_le_pow_left₀ (tripleVecNorm_nonneg _ _ _ s) hle 2

lemma bddAbove_tripleVecNorm_of_sampled {E₁ E₂ E₃ : Type*}
    [SeminormedAddCommGroup E₁] [SeminormedAddCommGroup E₂] [SeminormedAddCommGroup E₃]
    {t : ℕ → ℝ} {Tmin Tmax : ℝ} (ht : IsBoundedSamplingSchedule t Tmin Tmax)
    {z : ℝ → E₁} {d : ℝ → E₂} (w : ℝ → E₃)
    (hz : ContinuousOn z (Ici 0)) (hd : ContinuousOn d (Ici 0)) {T : ℝ} :
    BddAbove (tripleVecNorm (fun r ↦ z r - z (sampleTime t r)) d
      (fun r ↦ w (sampleTime t r)) '' Icc 0 T) := by
  have hzc : ContinuousOn (fun r ↦ ‖z r‖) (Icc 0 T) :=
    continuous_norm.comp_continuousOn (hz.mono Icc_subset_Ici_self)
  have hdc : ContinuousOn (fun r ↦ ‖d r‖) (Icc 0 T) :=
    continuous_norm.comp_continuousOn (hd.mono Icc_subset_Ici_self)
  obtain ⟨Mz, hMz⟩ := isCompact_Icc.bddAbove_image hzc
  obtain ⟨Md, hMd⟩ := isCompact_Icc.bddAbove_image hdc
  let K : ℕ := Dynamics.activeEpoch t T
  let Mw : ℝ := (Finset.range (K + 1)).sup' (by simp) fun k ↦ ‖w (t k)‖
  refine ⟨Real.sqrt ((2 * max Mz 0) ^ 2 + (max Md 0) ^ 2 + (max Mw 0) ^ 2), ?_⟩
  rintro _ ⟨r, hr, rfl⟩
  have htk_mem : sampleTime t r ∈ Icc 0 T :=
    ⟨ht.sampleTime_nonneg r, (ht.sampleTime_le hr.1).trans hr.2⟩
  have hzr : ‖z r‖ ≤ max Mz 0 := (hMz ⟨r, hr, rfl⟩).trans (le_max_left _ _)
  have hztk : ‖z (sampleTime t r)‖ ≤ max Mz 0 := (hMz ⟨_, htk_mem, rfl⟩).trans (le_max_left _ _)
  have hδ : ‖z r - z (sampleTime t r)‖ ≤ 2 * max Mz 0 :=
    (norm_sub_le _ _).trans (by linarith)
  have hdr : ‖d r‖ ≤ max Md 0 := (hMd ⟨r, hr, rfl⟩).trans (le_max_left _ _)
  have hk_le : Dynamics.activeEpoch t r ≤ K :=
    Dynamics.activeEpoch_mono ht.1 ht.2.2.1 hr.2
  have hk_mem : Dynamics.activeEpoch t r ∈ Finset.range (K + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le)
  have hwr : ‖w (sampleTime t r)‖ ≤ max Mw 0 := by
    rw [sampleTime_def]
    exact (Finset.le_sup' (fun k ↦ ‖w (t k)‖) hk_mem).trans (le_max_left _ _)
  refine Real.sqrt_le_sqrt ?_
  have h1 : ‖z r - z (sampleTime t r)‖ ^ 2 ≤ (2 * max Mz 0) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hδ 2
  have h2 : ‖d r‖ ^ 2 ≤ (max Md 0) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdr 2
  have h3 : ‖w (sampleTime t r)‖ ^ 2 ≤ (max Mw 0) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hwr 2
  linarith

end DisturbanceSupNorm

/-! ### 2. Multi-Epoch Impulsive Lyapunov-Krasovskii Comparison -/

section MultiEpochComparison

private lemma epoch_lyap_iss_of_convex {ι μ : Type*} [Fintype ι] [Fintype μ] [DecidableEq ι]
    [Nonempty ι]
    {A B C P1 P2 P3 : Matrix ι ι ℝ} {CStar : Matrix μ ι ℝ} {K L : Matrix ι μ ℝ}
    {N : Fin 6 → Matrix ι ι ℝ} {u ζ : ι → ℝ} {ν μd μw Tmax ε0 κ : ℝ}
    (hT : 0 < Tmax) (hν : 0 < ν) (hμd : 0 < μd) (hμw : 0 < μw)
    (hu : ∀ i, 0 < u i) (hζ : ∀ i, 0 < ζ i)
    (hP1 : P1.PosDef) (hP2 : P2.PosDef) (hP3 : P3.PosDef)
    (hε0 : ε0 ∈ Ioo (0 : ℝ) 1) (hκ : 0 < κ)
    (hconv : ∀ τ ∈ Icc (0 : ℝ) Tmax, ∀ v : EuclideanSpace ℝ (Fin 6 × ι),
      quadForm ((q1Mat A B CStar L P1 - q2Mat C (diagonal ζ) (diagonal u) CStar K ν μd μw) +
        (r1Mat A B CStar L P2 P3 N Tmax + (τ / (1 - ε0)) • r2Mat P2 N +
          (Tmax - τ) • r3Mat A B CStar L P3)) v ≤ -(κ * ‖v‖ ^ 2))
    {Tmin : ℝ} {t : ℕ → ℝ} (ht : IsBoundedSamplingSchedule t Tmin Tmax)
    {z : ℝ → EuclideanSpace ℝ ι} (zEpoch' : ℕ → ℝ → EuclideanSpace ℝ ι)
    {bd bw : ℕ → ℝ → EuclideanSpace ℝ ι} {εs : ℕ → ℝ → ι → ℝ}
    (hz_cont : ContinuousOn z (Ici 0))
    (hz'_cont : ∀ k : ℕ, ContinuousOn (zEpoch' k) (Icc (t k) (t (k + 1))))
    (hz_deriv : ∀ k : ℕ, ∀ s ∈ Ico (t k) (t (k + 1)),
      HasDerivWithinAt z (zEpoch' k s) (Ici s) s)
    (hεs : ∀ k : ℕ, ∀ s ∈ Ico (t k) (t (k + 1)), ∀ i, 0 ≤ εs k s i ∧ εs k s i ≤ ζ i)
    (hz'_eq : ∀ k : ℕ, ∀ s ∈ Ico (t k) (t (k + 1)),
      ofLp (zEpoch' k s) = A *ᵥ ofLp (z s) + (L * CStar) *ᵥ ofLp (z (t k)) +
        B *ᵥ ofLp (Matrix.toEuclideanLin (Matrix.diagonal (εs k s) * C) (z s)) +
        B *ᵥ ofLp (Matrix.toEuclideanLin (Matrix.diagonal (εs k s) * K * CStar) (z (t k))) +
        ofLp (bd k s) + ofLp (bw k s))
    {T C_dist : ℝ} (hT_nonneg : 0 ≤ T) (hC_nonneg : 0 ≤ C_dist)
    (hdist : ∀ k : ℕ, ∀ s ∈ Ico (t k) (min T (t (k + 1))),
      ‖z s - z (t k)‖ ^ 2 + ‖bd k s‖ ^ 2 + ‖bw k s‖ ^ 2 ≤ C_dist) :
    let c2 : ℝ := hP1.isHermitian.maxEigenvalue + 2 * Tmax * hP3.isHermitian.maxEigenvalue
    let muU : ℝ := min (ε0 / Tmax) (κ / c2)
    let Theta : ℝ := max (‖Matrix.diagonal u * Matrix.diagonal ζ‖ * ‖K * CStar‖ ^ 2) (max μd μw)
    hP1.isHermitian.minEigenvalue * ‖z T‖ ^ 2 ≤
      hP1.isHermitian.maxEigenvalue * ‖z 0‖ ^ 2 * Real.exp (-muU * T) +
        (Theta * C_dist / muU) := by
  intro c2 muU Theta
  let c : ℝ := Theta * C_dist
  let U0 : ℝ := lyapUEpoch P1 P2 P3 z (zEpoch' 0) Tmax 0 0
  have hepoch (k : ℕ) (b : ℝ) (hkb : t k ≤ b) (hb_next : b ≤ t (k + 1)) (hbT : b ≤ T) :
      0 < muU ∧ 0 ≤ Theta ∧
        ∀ s ∈ Icc (t k) b,
          lyapUEpoch P1 P2 P3 z (zEpoch' k) Tmax (t k) s ≤
            lyapUEpoch P1 P2 P3 z (zEpoch' k) Tmax (t k) (t k) * Real.exp (-muU * (s - t k)) +
              (c / muU) * (1 - Real.exp (-muU * (s - t k))) := by
    have hsub_ico : Ico (t k) b ⊆ Ico (t k) (t (k + 1)) := fun _ hr ↦ ⟨hr.1, hr.2.trans_le hb_next⟩
    have hsub_icoT : Ico (t k) b ⊆ Ico (t k) (min T (t (k + 1))) :=
      fun _ hr ↦ ⟨hr.1, lt_min (hr.2.trans_le hbT) (hr.2.trans_le hb_next)⟩
    have hsub_icc : Icc (t k) b ⊆ Icc (t k) (t (k + 1)) := fun _ hr ↦ ⟨hr.1, hr.2.trans hb_next⟩
    have hsub_ici : Icc (t k) b ⊆ Ici (0 : ℝ) := fun _ hr ↦ (ht.1.nonneg k).trans hr.1
    have hb_len : b - t k ≤ Tmax := (sub_le_sub_right hb_next (t k)).trans (ht.step_le k)
    obtain ⟨hmu_pos, hTheta_nn, hd⟩ := lyapUEpoch_hasDerivWithinAt_and_bound hT hν hμd hμw hu hζ
      hP1 hP2 hP3 hε0 hκ hconv hkb hb_len (hz_cont.mono hsub_ici)
      ((hz'_cont k).mono hsub_icc) (fun s hs ↦ hz_deriv k s (hsub_ico hs))
      (fun s hs ↦ hεs k s (hsub_ico hs)) (fun s hs ↦ hz'_eq k s (hsub_ico hs))
    have hcontU := continuousOn_lyapUEpoch hkb (hz_cont.mono hsub_ici)
      ((hz'_cont k).mono hsub_icc) (P1 := P1) (P2 := P2) (P3 := P3) (Tmax := Tmax)
    refine ⟨hmu_pos, hTheta_nn, fun s hs ↦ lyapUEpoch_le_affine_exp_Icc hmu_pos hkb hcontU ?_ hs⟩
    intro r hr
    obtain ⟨U', hU'd, hU'le⟩ := hd r hr
    exact ⟨U', hU'd, hU'le.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (hdist k r (hsub_icoT hr)) hTheta_nn))⟩
  let K_ep : ℕ := Dynamics.activeEpoch t T
  have htK_le : t K_ep ≤ T := ht.sampleTime_le hT_nonneg
  have hT_lt : T < t (K_ep + 1) := ht.lt_next_sampleTime T
  have h0_le : ∀ k : ℕ, k ≤ K_ep →
      lyapUEpoch P1 P2 P3 z (zEpoch' k) Tmax (t k) (t k) ≤
        U0 * Real.exp (-muU * t k) + (c / muU) * (1 - Real.exp (-muU * t k)) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [U0, ht.zero_eq]
    | succ m ih =>
      intro hm
      have hmK : m ≤ K_ep := Nat.le_of_succ_le hm
      have htm1_le : t (m + 1) ≤ T := (ht.2.1.monotone hm).trans htK_le
      have hstep_le : t m ≤ t (m + 1) := ht.2.1.monotone (Nat.le_succ m)
      have hb_len : t (m + 1) - t m ≤ Tmax := ht.step_le m
      obtain ⟨_, _, hflow⟩ := hepoch m (t (m + 1)) hstep_le le_rfl htm1_le
      have hjump := lyapUEpoch_jump_le hP2 hP3 z (zEpoch' m) (zEpoch' (m + 1)) hstep_le hb_len
        (P1 := P1)
      have hflow_end := hflow (t (m + 1)) ⟨hstep_le, le_rfl⟩
      have hih := ih hmK
      have hexp_nn : 0 ≤ Real.exp (-muU * (t (m + 1) - t m)) := (Real.exp_pos _).le
      have hcomb :
          (lyapUEpoch P1 P2 P3 z (zEpoch' m) Tmax (t m) (t m)) *
                Real.exp (-muU * (t (m + 1) - t m)) +
              (c / muU) * (1 - Real.exp (-muU * (t (m + 1) - t m))) ≤
            (U0 * Real.exp (-muU * t m) + (c / muU) * (1 - Real.exp (-muU * t m))) *
                Real.exp (-muU * (t (m + 1) - t m)) +
              (c / muU) * (1 - Real.exp (-muU * (t (m + 1) - t m))) :=
        add_le_add (mul_le_mul_of_nonneg_right hih hexp_nn) le_rfl
      have hexp_mul :
          Real.exp (-muU * t m) * Real.exp (-muU * (t (m + 1) - t m)) =
            Real.exp (-muU * t (m + 1)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have hrhs :
          (U0 * Real.exp (-muU * t m) + (c / muU) * (1 - Real.exp (-muU * t m))) *
              Real.exp (-muU * (t (m + 1) - t m)) +
            (c / muU) * (1 - Real.exp (-muU * (t (m + 1) - t m))) =
          U0 * Real.exp (-muU * t (m + 1)) + (c / muU) * (1 - Real.exp (-muU * t (m + 1))) := by
        calc (U0 * Real.exp (-muU * t m) + (c / muU) * (1 - Real.exp (-muU * t m))) *
                Real.exp (-muU * (t (m + 1) - t m)) +
              (c / muU) * (1 - Real.exp (-muU * (t (m + 1) - t m)))
            = U0 * (Real.exp (-muU * t m) * Real.exp (-muU * (t (m + 1) - t m))) +
                (c / muU) * (1 - Real.exp (-muU * t m) * Real.exp (-muU * (t (m + 1) - t m))) := by
                  ring
          _ = U0 * Real.exp (-muU * t (m + 1)) +
                (c / muU) * (1 - Real.exp (-muU * t (m + 1))) := by rw [hexp_mul]
      exact hjump.trans (hflow_end.trans (hcomb.trans_eq hrhs))
  obtain ⟨hmu_pos, hTheta_nn, hflowK⟩ := hepoch K_ep T htK_le hT_lt.le le_rfl
  have hflow_T := hflowK T ⟨htK_le, le_rfl⟩
  have hK_le := h0_le K_ep le_rfl
  have hexp_nn : 0 ≤ Real.exp (-muU * (T - t K_ep)) := (Real.exp_pos _).le
  have hcomb_T :
      (lyapUEpoch P1 P2 P3 z (zEpoch' K_ep) Tmax (t K_ep) (t K_ep)) *
            Real.exp (-muU * (T - t K_ep)) +
          (c / muU) * (1 - Real.exp (-muU * (T - t K_ep))) ≤
        (U0 * Real.exp (-muU * t K_ep) + (c / muU) * (1 - Real.exp (-muU * t K_ep))) *
            Real.exp (-muU * (T - t K_ep)) +
          (c / muU) * (1 - Real.exp (-muU * (T - t K_ep))) :=
    add_le_add (mul_le_mul_of_nonneg_right hK_le hexp_nn) le_rfl
  have hexp_mul_T :
      Real.exp (-muU * t K_ep) * Real.exp (-muU * (T - t K_ep)) = Real.exp (-muU * T) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hU_T :
      lyapUEpoch P1 P2 P3 z (zEpoch' K_ep) Tmax (t K_ep) T ≤
        U0 * Real.exp (-muU * T) + c / muU := by
    have h1 :
        (U0 * Real.exp (-muU * t K_ep) + (c / muU) * (1 - Real.exp (-muU * t K_ep))) *
            Real.exp (-muU * (T - t K_ep)) +
          (c / muU) * (1 - Real.exp (-muU * (T - t K_ep))) =
        U0 * Real.exp (-muU * T) + (c / muU) * (1 - Real.exp (-muU * T)) := by
      calc (U0 * Real.exp (-muU * t K_ep) + (c / muU) * (1 - Real.exp (-muU * t K_ep))) *
              Real.exp (-muU * (T - t K_ep)) +
            (c / muU) * (1 - Real.exp (-muU * (T - t K_ep)))
          = U0 * (Real.exp (-muU * t K_ep) * Real.exp (-muU * (T - t K_ep))) +
              (c / muU) * (1 - Real.exp (-muU * t K_ep) * Real.exp (-muU * (T - t K_ep))) := by
                ring
        _ = U0 * Real.exp (-muU * T) + (c / muU) * (1 - Real.exp (-muU * T)) := by
              rw [hexp_mul_T]
    have hc_mu : 0 ≤ c / muU := div_nonneg (mul_nonneg hTheta_nn hC_nonneg) hmu_pos.le
    have h_om : 1 - Real.exp (-muU * T) ≤ 1 := by linarith [Real.exp_pos (-muU * T)]
    have h2 : U0 * Real.exp (-muU * T) + (c / muU) * (1 - Real.exp (-muU * T)) ≤
        U0 * Real.exp (-muU * T) + c / muU := by
      simpa only [mul_one] using add_le_add le_rfl (mul_le_mul_of_nonneg_left h_om hc_mu)
    exact hflow_T.trans (hcomb_T.trans (h1.trans_le h2))
  have hlow := minEigenvalue_mul_norm_sq_le_lyapUEpoch hP1 hP2 hP3 z (zEpoch' K_ep) htK_le
    ((sub_le_sub_right hT_lt.le (t K_ep)).trans (ht.step_le K_ep))
  have hup := lyapUEpoch_self_le_maxEigenvalue hP1 z (zEpoch' 0) Tmax 0 (P2 := P2) (P3 := P3)
  have hexpT : 0 ≤ Real.exp (-muU * T) := (Real.exp_pos _).le
  exact hlow.trans (hU_T.trans (add_le_add (mul_le_mul_of_nonneg_right hup hexpT) le_rfl))

private lemma norm_diagonal_le_of_nonneg_le {α : Type*} [Fintype α] [DecidableEq α]
    {ε ζ : α → ℝ} (hε : ∀ i, 0 ≤ ε i ∧ ε i ≤ ζ i) :
    ‖Matrix.diagonal ε‖ ≤ ‖Matrix.diagonal ζ‖ := by
  rw [Matrix.l2_opNorm_diagonal, Matrix.l2_opNorm_diagonal]
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  rw [Real.norm_of_nonneg (hε i).1]
  exact (hε i).2.trans ((Real.le_norm_self (ζ i)).trans (norm_le_pi_norm ζ i))

private lemma norm_le_max_sqrt_of_sq_bound {lamMin lamMax muU gainSq zNorm z0Norm distNorm s : ℝ}
    (hmin : 0 < lamMin) (hmax : 0 ≤ lamMax) (hg : 0 ≤ gainSq)
    (_hz : 0 ≤ zNorm) (hz0 : 0 ≤ z0Norm) (hd : 0 ≤ distNorm)
    (hbound : lamMin * zNorm ^ 2 ≤
      lamMax * z0Norm ^ 2 * Real.exp (-muU * s) + gainSq * distNorm ^ 2) :
    zNorm ≤ max (Real.sqrt (2 * lamMax / lamMin) * z0Norm * Real.exp (-(muU / 2) * s))
      (Real.sqrt (2 * gainSq / lamMin) * distNorm) := by
  have hdiv : zNorm ^ 2 ≤
      (lamMax / lamMin) * z0Norm ^ 2 * Real.exp (-muU * s) + (gainSq / lamMin) * distNorm ^ 2 := by
    have hmul : lamMin * zNorm ^ 2 ≤
        lamMin * ((lamMax / lamMin) * z0Norm ^ 2 * Real.exp (-muU * s) +
          (gainSq / lamMin) * distNorm ^ 2) := by
      have heq : lamMin * ((lamMax / lamMin) * z0Norm ^ 2 * Real.exp (-muU * s) +
            (gainSq / lamMin) * distNorm ^ 2) =
          lamMax * z0Norm ^ 2 * Real.exp (-muU * s) + gainSq * distNorm ^ 2 := by
        field_simp [hmin.ne']
      linarith [hbound]
    exact le_of_mul_le_mul_left hmul hmin
  have hmax2 :
      (lamMax / lamMin) * z0Norm ^ 2 * Real.exp (-muU * s) + (gainSq / lamMin) * distNorm ^ 2 ≤
        max (2 * (lamMax / lamMin) * z0Norm ^ 2 * Real.exp (-muU * s))
          (2 * (gainSq / lamMin) * distNorm ^ 2) := by
    rcases le_total ((lamMax / lamMin) * z0Norm ^ 2 * Real.exp (-muU * s))
        ((gainSq / lamMin) * distNorm ^ 2) with hle | hle
    · exact le_trans (by linarith) (le_max_right _ _)
    · exact le_trans (by linarith) (le_max_left _ _)
  rcases le_max_iff.mp (hdiv.trans hmax2) with hleft | hright
  · refine le_trans ?_ (le_max_left _ _)
    let R1 : ℝ := Real.sqrt (2 * lamMax / lamMin) * z0Norm * Real.exp (-(muU / 2) * s)
    have hR1 : 0 ≤ R1 := by positivity
    have hR1sq : R1 ^ 2 = 2 * (lamMax / lamMin) * z0Norm ^ 2 * Real.exp (-muU * s) := by
      have hexp : (Real.exp (-(muU / 2) * s)) ^ 2 = Real.exp (-muU * s) := by
        rw [← Real.exp_nat_mul]
        congr 1; ring
      have hlam_nn : 0 ≤ 2 * lamMax / lamMin := by positivity
      calc R1 ^ 2 = (Real.sqrt (2 * lamMax / lamMin)) ^ 2 * z0Norm ^ 2 *
            (Real.exp (-(muU / 2) * s)) ^ 2 := by ring
        _ = (2 * lamMax / lamMin) * z0Norm ^ 2 * Real.exp (-muU * s) := by
            rw [Real.sq_sqrt hlam_nn, hexp]
        _ = 2 * (lamMax / lamMin) * z0Norm ^ 2 * Real.exp (-muU * s) := by ring
    nlinarith [sq_nonneg (R1 - zNorm), hleft, hR1sq]
  · refine le_trans ?_ (le_max_right _ _)
    let R2 : ℝ := Real.sqrt (2 * gainSq / lamMin) * distNorm
    have hR2 : 0 ≤ R2 := by positivity
    have hR2sq : R2 ^ 2 = 2 * (gainSq / lamMin) * distNorm ^ 2 := by
      have hg_nn : 0 ≤ 2 * gainSq / lamMin := by positivity
      calc R2 ^ 2 = (Real.sqrt (2 * gainSq / lamMin)) ^ 2 * distNorm ^ 2 := by ring
        _ = 2 * (gainSq / lamMin) * distNorm ^ 2 := by
            rw [Real.sq_sqrt hg_nn]; ring
    nlinarith [sq_nonneg (R2 - zNorm), hright, hR2sq]

private lemma sector_continuous_of_comp {ι : Type*} [Finite ι]
    {φ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {ζ : ι → ℝ}
    (hsec : ∃ φi : ι → ℝ → ℝ, (∀ v i, φ v i = φi i (v i)) ∧
      ∀ i, 0 < ζ i ∧ ∀ a b : ℝ, a ≠ b →
        0 ≤ (φi i a - φi i b) / (a - b) ∧ (φi i a - φi i b) / (a - b) ≤ ζ i) :
    Continuous φ := by
  let _ := Fintype.ofFinite ι
  obtain ⟨φi, hcomp, hbound⟩ := hsec
  have hsum_nn : 0 ≤ ∑ i : ι, ζ i := Finset.sum_nonneg fun i _ ↦ (hbound i).1.le
  refine (LipschitzWith.of_dist_le_mul (K := ⟨∑ i : ι, ζ i, hsum_nn⟩) fun a b ↦ ?_).continuous
  rw [dist_eq_norm, dist_eq_norm]
  have hsq : ‖φ a - φ b‖ ^ 2 ≤ (∑ i : ι, ζ i) ^ 2 * ‖a - b‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    calc ∑ i : ι, ‖(φ a - φ b) i‖ ^ 2
        ≤ ∑ i : ι, (ζ i) ^ 2 * ‖a i - b i‖ ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [PiLp.sub_apply, hcomp, hcomp, Real.norm_eq_abs, sq_abs]
            by_cases hab : a i = b i
            · simp [hab]
            · have hq := (hbound i).2 (a i) (b i) hab
              have heq : φi i (a i) - φi i (b i) =
                  ((φi i (a i) - φi i (b i)) / (a i - b i)) * (a i - b i) :=
                (div_mul_cancel₀ _ (sub_ne_zero.mpr hab)).symm
              rw [heq, mul_pow, Real.norm_eq_abs, sq_abs]
              exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq.1 hq.2 2) (sq_nonneg _)
      _ ≤ ∑ i : ι, (∑ j : ι, ζ j) ^ 2 * ‖a i - b i‖ ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            exact pow_le_pow_left₀ (hbound i).1.le
              (Finset.single_le_sum (fun j _ ↦ (hbound j).1.le) (Finset.mem_univ i)) 2
      _ = (∑ j : ι, ζ j) ^ 2 * ∑ i : ι, ‖a i - b i‖ ^ 2 := by rw [← Finset.mul_sum]
  change ‖φ a - φ b‖ ≤ (∑ i : ι, ζ i) * ‖a - b‖
  nlinarith [norm_nonneg (φ a - φ b), mul_nonneg hsum_nn (norm_nonneg (a - b)),
    sq_nonneg ((∑ i : ι, ζ i) * ‖a - b‖ - ‖φ a - φ b‖), hsq]

private lemma exists_sector_ratio_of_comp {ι : Type*}
    {φ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {ζ : ι → ℝ}
    (hsec : ∃ φi : ι → ℝ → ℝ, (∀ v i, φ v i = φi i (v i)) ∧
      ∀ i, 0 < ζ i ∧ ∀ a b : ℝ, a ≠ b →
        0 ≤ (φi i a - φi i b) / (a - b) ∧ (φi i a - φi i b) / (a - b) ≤ ζ i)
    (a b : EuclideanSpace ℝ ι) :
    ∃ ε : ι → ℝ, (∀ i, 0 ≤ ε i ∧ ε i ≤ ζ i) ∧ ∀ i, φ a i - φ b i = ε i * (a i - b i) := by
  classical
  obtain ⟨φi, hcomp, hbound⟩ := hsec
  refine ⟨fun i ↦ if a i = b i then 0 else (φi i (a i) - φi i (b i)) / (a i - b i),
    fun i ↦ ?_, fun i ↦ ?_⟩
  · by_cases hab : a i = b i
    · simp [hab, (hbound i).1.le]
    · simp only [hab, ↓reduceIte]
      exact (hbound i).2 (a i) (b i) hab
  · rw [hcomp a i, hcomp b i]
    by_cases hab : a i = b i
    · simp [hab]
    · simp only [hab, ↓reduceIte]
      exact (div_mul_cancel₀ _ (sub_ne_zero.mpr hab)).symm

private lemma toEuclideanLin_mul {a b c : Type*} [Fintype b] [Fintype c]
    [DecidableEq b] [DecidableEq c] (M : Matrix a b ℝ) (N : Matrix b c ℝ)
    (v : EuclideanSpace ℝ c) :
    Matrix.toEuclideanLin (M * N) v = Matrix.toEuclideanLin M (Matrix.toEuclideanLin N v) := by
  ext j
  simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma sampled_error_iss_of_lmi {ι μ : Type*} [Fintype ι] [Fintype μ]
    [DecidableEq ι] [DecidableEq μ] [Nonempty ι]
    {A B C P1 P2 P3 : Matrix ι ι ℝ} {CStar : Matrix μ ι ℝ} {K L : Matrix ι μ ℝ}
    {N : Fin 6 → Matrix ι ι ℝ} {u ζ : ι → ℝ} {ν μd μw Tmax : ℝ}
    (hT : 0 < Tmax) (hν : 0 < ν) (hμd : 0 < μd) (hμw : 0 < μw)
    (hu : ∀ i, 0 < u i) (hζ : ∀ i, 0 < ζ i)
    (hP1 : P1.PosDef) (hP2 : P2.PosDef) (hP3 : P3.PosDef)
    (hlmi1 : (-lmiCombined1 A B C (diagonal ζ) P1 P2 P3 (diagonal u) CStar K L N
      ν μd μw Tmax).PosDef)
    (hlmi2 : (-lmiCombined2 A B C (diagonal ζ) P1 P2 P3 (diagonal u) CStar K L N
      ν μd μw Tmax).PosDef) :
    ∃ (Cβ muHalf Cγ : ℝ), 0 < Cβ ∧ 0 < muHalf ∧ 0 < Cγ ∧
      ∀ {φ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι},
        (∃ φi : ι → ℝ → ℝ, (∀ v i, φ v i = φi i (v i)) ∧
          ∀ i, 0 < ζ i ∧ ∀ a b : ℝ, a ≠ b →
            0 ≤ (φi i a - φi i b) / (a - b) ∧ (φi i a - φi i b) / (a - b) ≤ ζ i) →
        ∀ {Tmin : ℝ} {t : ℕ → ℝ}, IsBoundedSamplingSchedule t Tmin Tmax →
          ∀ {u_in d_sig : ℝ → EuclideanSpace ℝ ι} {w_sig : ℝ → EuclideanSpace ℝ μ}
            {x xhat : ℝ → EuclideanSpace ℝ ι},
            ContinuousOn u_in (Ici 0) → ContinuousOn d_sig (Ici 0) →
            ContinuousOn x (Ici 0) → ContinuousOn xhat (Ici 0) →
            (∀ s, 0 ≤ s →
              HasDerivWithinAt x
                (Matrix.toEuclideanLin A (x s) +
                  Matrix.toEuclideanLin B (φ (Matrix.toEuclideanLin C (x s) + u_in s + d_sig s)))
                (Ici s) s) →
            (∀ s, 0 ≤ s →
              let innov := -(Matrix.toEuclideanLin CStar
                (x (sampleTime t s) - xhat (sampleTime t s)) + w_sig (sampleTime t s))
              HasDerivWithinAt xhat
                (Matrix.toEuclideanLin A (xhat s) +
                  Matrix.toEuclideanLin B (φ (Matrix.toEuclideanLin C (xhat s) +
                    u_in s + Matrix.toEuclideanLin K innov)) +
                  Matrix.toEuclideanLin L innov)
                (Ici s) s) →
            let z : ℝ → EuclideanSpace ℝ ι := fun r ↦ x r - xhat r
            ∀ {s dist : ℝ}, 0 ≤ s → 0 ≤ dist →
              (∀ r ∈ Ico 0 s, ‖z r - z (sampleTime t r)‖ ^ 2 +
                (‖B‖ * ‖diagonal ζ‖) ^ 2 * ‖d_sig r‖ ^ 2 +
                (‖B‖ * ‖diagonal ζ‖ * ‖K‖ + ‖L‖) ^ 2 * ‖w_sig (sampleTime t r)‖ ^ 2 ≤ dist ^ 2) →
              ‖z s‖ ≤ max (Cβ * ‖z 0‖ * Real.exp (-muHalf * s)) (Cγ * dist) := by
  obtain ⟨ε0, hε0, κ, hκ, hconv⟩ := exists_eps_kappa_convex_neg_combined
    hT hu hζ hP1.1 hP2 hP3.1 hlmi1 hlmi2
  let lamMin : ℝ := hP1.isHermitian.minEigenvalue
  let lamMax : ℝ := hP1.isHermitian.maxEigenvalue
  have hlamMin : 0 < lamMin := hP1.minEigenvalue_pos
  have hlamMax : 0 < lamMax := lt_of_lt_of_le hlamMin hP1.isHermitian.minEigenvalue_le_maxEigenvalue
  let c2 : ℝ := lamMax + 2 * Tmax * hP3.isHermitian.maxEigenvalue
  let muU : ℝ := min (ε0 / Tmax) (κ / c2)
  have hp3_pos : 0 < hP3.isHermitian.maxEigenvalue :=
    lt_of_lt_of_le hP3.minEigenvalue_pos hP3.isHermitian.minEigenvalue_le_maxEigenvalue
  have hc2_pos : 0 < c2 := by positivity
  have hmuU_pos : 0 < muU := lt_min (div_pos hε0.1 hT) (div_pos hκ hc2_pos)
  let Theta : ℝ := max (‖Matrix.diagonal u * Matrix.diagonal ζ‖ * ‖K * CStar‖ ^ 2) (max μd μw)
  have hTheta_pos : 0 < Theta := lt_of_lt_of_le hμd ((le_max_left μd μw).trans (le_max_right _ _))
  let gainSq : ℝ := Theta / muU
  have hgain_pos : 0 < gainSq := div_pos hTheta_pos hmuU_pos
  refine ⟨Real.sqrt (2 * lamMax / lamMin), muU / 2, Real.sqrt (2 * gainSq / lamMin),
    Real.sqrt_pos.mpr (by positivity), half_pos hmuU_pos, Real.sqrt_pos.mpr (by positivity), ?_⟩
  intro φ hsec Tmin t ht u_in d_sig w_sig x xhat hu_cont hd_cont hx_cont hxhat_cont hx_der hxhat_der
    z s dist hs_nn hdist_nn hdist_bound
  have hφ_cont : Continuous φ := sector_continuous_of_comp hsec
  let innov_k (k : ℕ) : EuclideanSpace ℝ μ :=
    -(Matrix.toEuclideanLin CStar (z (t k)) + w_sig (t k))
  let m_fun (r : ℝ) : EuclideanSpace ℝ ι :=
    Matrix.toEuclideanLin C (x r) + u_in r + d_sig r
  let mhat_k (k : ℕ) (r : ℝ) : EuclideanSpace ℝ ι :=
    Matrix.toEuclideanLin C (xhat r) + u_in r + Matrix.toEuclideanLin K (innov_k k)
  let zEpoch' (k : ℕ) (r : ℝ) : EuclideanSpace ℝ ι :=
    Matrix.toEuclideanLin A (z r) + Matrix.toEuclideanLin B (φ (m_fun r) - φ (mhat_k k r)) -
      Matrix.toEuclideanLin L (innov_k k)
  have hz_cont : ContinuousOn z (Ici 0) := hx_cont.sub hxhat_cont
  have hz'_cont (k : ℕ) : ContinuousOn (zEpoch' k) (Icc (t k) (t (k + 1))) := by
    have hsub : Icc (t k) (t (k + 1)) ⊆ Ici (0 : ℝ) := fun _ hr ↦ (ht.1.nonneg k).trans hr.1
    have hA_cont := (Matrix.toEuclideanCLM (𝕜 := ℝ) A).continuous.comp_continuousOn
      (hz_cont.mono hsub)
    have hm_cont : ContinuousOn m_fun (Icc (t k) (t (k + 1))) :=
      (((Matrix.toEuclideanCLM (𝕜 := ℝ) C).continuous.comp_continuousOn (hx_cont.mono hsub)).add
        (hu_cont.mono hsub)).add (hd_cont.mono hsub)
    have hmhat_cont : ContinuousOn (mhat_k k) (Icc (t k) (t (k + 1))) :=
      (((Matrix.toEuclideanCLM (𝕜 := ℝ) C).continuous.comp_continuousOn
        (hxhat_cont.mono hsub)).add (hu_cont.mono hsub)).add continuousOn_const
    have hB_cont := (Matrix.toEuclideanCLM (𝕜 := ℝ) B).continuous.comp_continuousOn
      ((hφ_cont.comp_continuousOn hm_cont).sub (hφ_cont.comp_continuousOn hmhat_cont))
    exact (hA_cont.add hB_cont).sub continuousOn_const
  have hz_deriv (k : ℕ) (r : ℝ) (hr : r ∈ Ico (t k) (t (k + 1))) :
      HasDerivWithinAt z (zEpoch' k r) (Ici r) r := by
    have hr0 : 0 ≤ r := (ht.1.nonneg k).trans hr.1
    have hst : sampleTime t r = t k := ht.sampleTime_eq_on_Ico hr
    have h1 := hx_der r hr0
    have h2 := hxhat_der r hr0
    simp only [hst] at h2
    have hd_sub := h1.sub h2
    refine hd_sub.congr_deriv ?_
    have hlinA : Matrix.toEuclideanLin A (x r) - Matrix.toEuclideanLin A (xhat r) =
        Matrix.toEuclideanLin A (z r) := by
      rw [← map_sub]
    have hlinB : Matrix.toEuclideanLin B (φ (m_fun r)) -
          Matrix.toEuclideanLin B (φ (mhat_k k r)) =
        Matrix.toEuclideanLin B (φ (m_fun r) - φ (mhat_k k r)) := by
      rw [← map_sub]
    simp only [zEpoch', innov_k, m_fun, mhat_k]
    rw [← hlinA, ← hlinB]
    abel
  let hex (k : ℕ) (r : ℝ) := exists_sector_ratio_of_comp hsec (m_fun r) (mhat_k k r)
  let εs (k : ℕ) (r : ℝ) : ι → ℝ := fun i ↦ Classical.choose (hex k r) i
  have hεs (k : ℕ) (r : ℝ) (_ : r ∈ Ico (t k) (t (k + 1))) (i : ι) :
      0 ≤ εs k r i ∧ εs k r i ≤ ζ i :=
    (Classical.choose_spec (hex k r)).1 i
  let bd (k : ℕ) (r : ℝ) : EuclideanSpace ℝ ι :=
    Matrix.toEuclideanLin (B * Matrix.diagonal (εs k r)) (d_sig r)
  let bw (k : ℕ) (r : ℝ) : EuclideanSpace ℝ ι :=
    Matrix.toEuclideanLin (B * Matrix.diagonal (εs k r) * K + L) (w_sig (t k))
  have hz'_eq (k : ℕ) (r : ℝ) (_ : r ∈ Ico (t k) (t (k + 1))) :
      ofLp (zEpoch' k r) = A *ᵥ ofLp (z r) + (L * CStar) *ᵥ ofLp (z (t k)) +
        B *ᵥ ofLp (Matrix.toEuclideanLin (Matrix.diagonal (εs k r) * C) (z r)) +
        B *ᵥ ofLp (Matrix.toEuclideanLin (Matrix.diagonal (εs k r) * K * CStar) (z (t k))) +
        ofLp (bd k r) + ofLp (bw k r) := by
    have hfac := (Classical.choose_spec (hex k r)).2
    have hm_diff : m_fun r - mhat_k k r =
        Matrix.toEuclideanLin C (z r) + d_sig r +
          Matrix.toEuclideanLin (K * CStar) (z (t k)) + Matrix.toEuclideanLin K (w_sig (t k)) := by
      have hC_sub : Matrix.toEuclideanLin C (x r) - Matrix.toEuclideanLin C (xhat r) =
          Matrix.toEuclideanLin C (z r) :=
        (map_sub (Matrix.toEuclideanLin C) (x r) (xhat r)).symm
      have hK_neg : Matrix.toEuclideanLin K (innov_k k) =
          -(Matrix.toEuclideanLin (K * CStar) (z (t k)) +
            Matrix.toEuclideanLin K (w_sig (t k))) := by
        dsimp only [innov_k]
        rw [map_neg, map_add, ← toEuclideanLin_mul K CStar (z (t k))]
      dsimp only [m_fun, mhat_k]
      rw [hK_neg]
      ext j
      have hCj := congrArg (fun v : EuclideanSpace ℝ ι ↦ v j) hC_sub
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.neg_apply] at hCj ⊢
      linarith
    have hφ_diff : φ (m_fun r) - φ (mhat_k k r) =
        Matrix.toEuclideanLin (Matrix.diagonal (εs k r)) (m_fun r - mhat_k k r) := by
      ext j
      change (φ (m_fun r)).ofLp j - (φ (mhat_k k r)).ofLp j =
        (Matrix.diagonal (εs k r) *ᵥ ofLp (m_fun r - mhat_k k r)) j
      rw [Matrix.mulVec_diagonal, hfac j]
      rfl
    have heq_vec : zEpoch' k r =
        Matrix.toEuclideanLin A (z r) + Matrix.toEuclideanLin (L * CStar) (z (t k)) +
          Matrix.toEuclideanLin B (Matrix.toEuclideanLin (Matrix.diagonal (εs k r) * C) (z r)) +
          Matrix.toEuclideanLin B
            (Matrix.toEuclideanLin (Matrix.diagonal (εs k r) * K * CStar) (z (t k))) +
          bd k r + bw k r := by
      have hB_exp : Matrix.toEuclideanLin B (φ (m_fun r) - φ (mhat_k k r)) =
          Matrix.toEuclideanLin B (Matrix.toEuclideanLin (Matrix.diagonal (εs k r) * C) (z r)) +
          bd k r +
          Matrix.toEuclideanLin B
            (Matrix.toEuclideanLin (Matrix.diagonal (εs k r) * K * CStar) (z (t k))) +
          Matrix.toEuclideanLin (B * Matrix.diagonal (εs k r) * K) (w_sig (t k)) := by
        rw [hφ_diff, hm_diff, map_add, map_add, map_add, map_add, map_add, map_add,
          ← toEuclideanLin_mul (Matrix.diagonal (εs k r)) C (z r),
          ← toEuclideanLin_mul B (Matrix.diagonal (εs k r)) (d_sig r),
          ← toEuclideanLin_mul (Matrix.diagonal (εs k r)) (K * CStar) (z (t k)),
          ← Matrix.mul_assoc,
          ← toEuclideanLin_mul (Matrix.diagonal (εs k r)) K (w_sig (t k)),
          ← toEuclideanLin_mul B (Matrix.diagonal (εs k r) * K) (w_sig (t k)),
          ← Matrix.mul_assoc]
      have hL_exp : Matrix.toEuclideanLin L (innov_k k) =
          -(Matrix.toEuclideanLin (L * CStar) (z (t k)) +
            Matrix.toEuclideanLin L (w_sig (t k))) := by
        dsimp only [innov_k]
        rw [map_neg, map_add, ← toEuclideanLin_mul L CStar (z (t k))]
      have hbw_exp : bw k r =
          Matrix.toEuclideanLin (B * Matrix.diagonal (εs k r) * K) (w_sig (t k)) +
            Matrix.toEuclideanLin L (w_sig (t k)) := by
        ext j
        simp [bw, Matrix.toLpLin_apply]
      dsimp only [zEpoch']
      rw [hB_exp, hL_exp, hbw_exp]
      abel
    have hcoe := congrArg ofLp heq_vec
    simpa [Matrix.toLpLin_apply, PiLp.add_apply] using hcoe
  have hdist_ep (k : ℕ) (r : ℝ) (hr : r ∈ Ico (t k) (min s (t (k + 1)))) :
      ‖z r - z (t k)‖ ^ 2 + ‖bd k r‖ ^ 2 + ‖bw k r‖ ^ 2 ≤ dist ^ 2 := by
    have hr_ico : r ∈ Ico 0 s := ⟨(ht.1.nonneg k).trans hr.1, (lt_min_iff.mp hr.2).1⟩
    have hr_ep : r ∈ Ico (t k) (t (k + 1)) := ⟨hr.1, (lt_min_iff.mp hr.2).2⟩
    have hst : sampleTime t r = t k := ht.sampleTime_eq_on_Ico hr_ep
    have hdiag : ‖Matrix.diagonal (εs k r)‖ ≤ ‖Matrix.diagonal ζ‖ :=
      norm_diagonal_le_of_nonneg_le (hεs k r hr_ep)
    have hbd_le : ‖bd k r‖ ≤ ‖B‖ * ‖Matrix.diagonal ζ‖ * ‖d_sig r‖ := by
      have h1 : ‖bd k r‖ ≤ ‖B * Matrix.diagonal (εs k r)‖ * ‖d_sig r‖ := by
        dsimp only [bd]
        exact Matrix.l2_opNorm_mulVec (B * Matrix.diagonal (εs k r)) (d_sig r)
      have h2 := Matrix.l2_opNorm_mul B (Matrix.diagonal (εs k r))
      have h3 : ‖B * Matrix.diagonal (εs k r)‖ ≤ ‖B‖ * ‖Matrix.diagonal ζ‖ :=
        h2.trans (mul_le_mul_of_nonneg_left hdiag (norm_nonneg _))
      exact h1.trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))
    have hbw_le : ‖bw k r‖ ≤ (‖B‖ * ‖Matrix.diagonal ζ‖ * ‖K‖ + ‖L‖) * ‖w_sig (t k)‖ := by
      have h1 : ‖bw k r‖ ≤ ‖B * Matrix.diagonal (εs k r) * K + L‖ * ‖w_sig (t k)‖ := by
        dsimp only [bw]
        exact Matrix.l2_opNorm_mulVec (B * Matrix.diagonal (εs k r) * K + L) (w_sig (t k))
      have h2 : ‖B * Matrix.diagonal (εs k r) * K + L‖ ≤
          ‖B‖ * ‖Matrix.diagonal ζ‖ * ‖K‖ + ‖L‖ := by
        calc ‖B * Matrix.diagonal (εs k r) * K + L‖
            ≤ ‖B * Matrix.diagonal (εs k r) * K‖ + ‖L‖ := norm_add_le _ _
          _ ≤ ‖B * Matrix.diagonal (εs k r)‖ * ‖K‖ + ‖L‖ :=
              add_le_add (Matrix.l2_opNorm_mul _ _) le_rfl
          _ ≤ (‖B‖ * ‖Matrix.diagonal (εs k r)‖) * ‖K‖ + ‖L‖ :=
              add_le_add (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _)
                (norm_nonneg _)) le_rfl
          _ ≤ ‖B‖ * ‖Matrix.diagonal ζ‖ * ‖K‖ + ‖L‖ := by
              gcongr
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
    have hbd_sq : ‖bd k r‖ ^ 2 ≤ (‖B‖ * ‖Matrix.diagonal ζ‖) ^ 2 * ‖d_sig r‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hbd_le 2
    have hbw_sq : ‖bw k r‖ ^ 2 ≤
        (‖B‖ * ‖Matrix.diagonal ζ‖ * ‖K‖ + ‖L‖) ^ 2 * ‖w_sig (t k)‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hbw_le 2
    have h0 := hdist_bound r hr_ico
    rw [hst] at h0
    linarith
  have hquad := epoch_lyap_iss_of_convex hT hν hμd hμw hu hζ hP1 hP2 hP3 hε0 hκ hconv ht
    zEpoch' hz_cont hz'_cont hz_deriv hεs hz'_eq hs_nn (sq_nonneg dist) hdist_ep
  dsimp only at hquad
  have hgain_eq : Theta * dist ^ 2 / muU = gainSq * dist ^ 2 := by
    simp only [gainSq]
    ring
  change lamMin * ‖z s‖ ^ 2 ≤
    lamMax * ‖z 0‖ ^ 2 * Real.exp (-muU * s) + Theta * dist ^ 2 / muU at hquad
  rw [hgain_eq] at hquad
  exact norm_le_max_sqrt_of_sq_bound hlamMin hlamMax.le hgain_pos.le (norm_nonneg _)
    (norm_nonneg _) hdist_nn hquad

end MultiEpochComparison

/-! ### 3. Stacked Vector Bridge and Theorem 1 (`thm_coupled_system`) -/

section Theorem1

private lemma toLp_continuousOn {ι : Type*} {s : Set ℝ}
    {f : ℝ → ι → ℝ} (hf : ∀ i : ι, ContinuousOn (fun r ↦ f r i) s) :
    ContinuousOn (fun r ↦ (toLp 2 (f r) : EuclideanSpace ℝ ι)) s :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).symm.continuous.comp_continuousOn
    (continuousOn_pi.mpr hf)

private lemma hasDerivWithinAt_toLp_iff {ι : Type*} [Finite ι]
    [ContinuousSMul ℝ (EuclideanSpace ℝ ι)]
    {f : ℝ → EuclideanSpace ℝ ι} {f' : EuclideanSpace ℝ ι} {s : Set ℝ} {x : ℝ} :
    HasDerivWithinAt f f' s x ↔
      ∀ i : ι, HasDerivWithinAt (fun r ↦ f r i) (f' i) s x := by
  simp only [hasDerivWithinAt_iff_hasFDerivWithinAt]
  rw [hasFDerivWithinAt_piLp]
  refine forall_congr' fun i ↦ ?_
  have hcomp : PiLp.proj 2 (fun _ : ι ↦ ℝ) i ∘L
      ContinuousLinearMap.toSpanSingleton ℝ f' =
      ContinuousLinearMap.toSpanSingleton ℝ (f' i) := by
    ext
    simp [PiLp.proj_apply]
  rw [hcomp]

private def stackSensorVec {Nc Na : ℕ}
    (f : ∀ o : ObserverIdx Nc Na, EuclideanSpace ℝ (observerSensorIdx o)) :
    EuclideanSpace ℝ (Σ o : ObserverIdx Nc Na, observerSensorIdx o) :=
  toLp 2 fun p ↦ f p.1 p.2

private lemma norm_stackSensorVec_le {Nc Na : ℕ}
    (f : ∀ o : ObserverIdx Nc Na, EuclideanSpace ℝ (observerSensorIdx o)) {R : ℝ} (hR : 0 ≤ R)
    (hf : ∀ o, ‖f o‖ ≤ R) :
    ‖stackSensorVec f‖ ≤ Real.sqrt (Fintype.card (ObserverIdx Nc Na)) * R := by
  have hsq : ‖stackSensorVec f‖ ^ 2 ≤
      (Real.sqrt (Fintype.card (ObserverIdx Nc Na)) * R) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), EuclideanSpace.norm_sq_eq, Fintype.sum_sigma]
    calc ∑ o : ObserverIdx Nc Na, ∑ i : observerSensorIdx o, ‖stackSensorVec f ⟨o, i⟩‖ ^ 2
        = ∑ o : ObserverIdx Nc Na, ‖f o‖ ^ 2 := by
            refine Finset.sum_congr rfl fun o _ ↦ ?_
            rw [EuclideanSpace.norm_sq_eq]
            rfl
      _ ≤ ∑ _o : ObserverIdx Nc Na, R ^ 2 :=
            Finset.sum_le_sum fun o _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hf o) 2
      _ = Fintype.card (ObserverIdx Nc Na) * R ^ 2 := by simp
  nlinarith [norm_nonneg (stackSensorVec f),
    mul_nonneg (Real.sqrt_nonneg (Fintype.card (ObserverIdx Nc Na))) hR,
    sq_nonneg (Real.sqrt (Fintype.card (ObserverIdx Nc Na)) * R - ‖stackSensorVec f‖)]

private lemma toEuclideanLin_stackedMat_stackVec {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {Nc : ℕ}
    (M : Matrix (Fin Nc) (Fin Nc) ℝ) (v : Ω → EuclideanSpace ℝ (Fin Nc)) :
    Matrix.toEuclideanLin (stackedMat (Ω := Ω) M) (stackVec v) =
      stackVec (fun o ↦ Matrix.toEuclideanLin M (v o)) := by
  ext ⟨o, i⟩
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    stackVec_apply, stackedMat_apply]
  rw [Finset.sum_eq_single o]
  · simp
  · intro o' _ ho'; simp [ho'.symm]
  · intro h; exact (h (Finset.mem_univ o)).elim

private lemma toEuclideanLin_stackedCStar_stackVec {Nc Na : ℕ}
    (C : Matrix (Fin Nc) (Fin Nc) ℝ)
    (v : ObserverIdx Nc Na → EuclideanSpace ℝ (Fin Nc)) :
    Matrix.toEuclideanLin (stackedCStar (Na := Na) C) (stackVec v) =
      stackSensorVec (fun o ↦
        Matrix.toEuclideanLin (submatrixRows C (observerSensors o)) (v o)) := by
  ext ⟨o, s⟩
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    stackSensorVec, stackVec_apply, stackedCStar_apply, submatrixRows_apply]
  rw [Finset.sum_eq_single o]
  · simp
  · intro o' _ ho'; simp [ho'.symm]
  · intro h; exact (h (Finset.mem_univ o)).elim

private lemma toEuclideanLin_stackedGain_stackSensorVec {Nc Na : ℕ}
    (G : ∀ o : ObserverIdx Nc Na, Matrix (Fin Nc) (observerSensorIdx o) ℝ)
    (f : ∀ o : ObserverIdx Nc Na, EuclideanSpace ℝ (observerSensorIdx o)) :
    Matrix.toEuclideanLin (stackedGain G) (stackSensorVec f) =
      stackVec (fun o ↦ Matrix.toEuclideanLin (G o) (f o)) := by
  ext ⟨o, i⟩
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sigma,
    stackSensorVec, stackVec_apply, stackedGain_apply]
  rw [Finset.sum_eq_single o]
  · simp
  · intro o' _ ho'; simp [ho'.symm]
  · intro h; exact (h (Finset.mem_univ o)).elim

/-- **Theorem 1** (`main-v1.tex:337-359`, Theorem 1): Global input-to-state stability of the
coupled multi-observer error `\tilde{z}(s) = (x(s) - \hat{x}^o(s))_{o \in \Omega}` with respect to
the sampling error `\delta`, process disturbance `d`, and sampled total disturbance `w(t_k)`, using
the jointly feasible combined LMIs `lmiCombined1` and `lmiCombined2`. -/
theorem thm_coupled_system {Nc Na : ℕ}
    {A B C : Matrix (Fin Nc) (Fin Nc) ℝ}
    {φ : EuclideanSpace ℝ (Fin Nc) → EuclideanSpace ℝ (Fin Nc)} {ζ : Fin Nc → ℝ}
    (hφ : IsIncrementalSectorBounded φ ζ)
    {K L : ∀ o : ObserverIdx Nc Na, Matrix (Fin Nc) (observerSensorIdx o) ℝ}
    {Tmax ν μd μw : ℝ} (hT : 0 < Tmax) (hν : 0 < ν) (hμd : 0 < μd) (hμw : 0 < μw)
    {P1 P2 P3 : Matrix (ObserverIdx Nc Na × Fin Nc) (ObserverIdx Nc Na × Fin Nc) ℝ}
    (hP1 : P1.PosDef) (hP2 : P2.PosDef) (hP3 : P3.PosDef)
    (N : Fin 6 → Matrix (ObserverIdx Nc Na × Fin Nc) (ObserverIdx Nc Na × Fin Nc) ℝ)
    {u : ObserverIdx Nc Na × Fin Nc → ℝ} (hu : ∀ i, 0 < u i)
    (hlmi1 : (-lmiCombined1 (stackedMat A) (stackedMat B) (stackedMat C)
      (stackedEBar (ObserverIdx Nc Na) ζ) P1 P2 P3 (Matrix.diagonal u)
      (stackedCStar C) (stackedGain K) (stackedGain L) N ν μd μw Tmax).PosDef)
    (hlmi2 : (-lmiCombined2 (stackedMat A) (stackedMat B) (stackedMat C)
      (stackedEBar (ObserverIdx Nc Na) ζ) P1 P2 P3 (Matrix.diagonal u)
      (stackedCStar C) (stackedGain K) (stackedGain L) N ν μd μw Tmax).PosDef) :
    ∃ (βz : ℝ → ℝ → ℝ) (γz : ℝ → ℝ),
      ODE.IsClassKL βz ∧ ODE.IsClassKInf γz ∧
      ∀ {Tmin : ℝ} {t : ℕ → ℝ}, IsBoundedSamplingSchedule t Tmin Tmax →
        ∀ {u_in d a η x : ℝ → EuclideanSpace ℝ (Fin Nc)}
          {xhat : ObserverIdx Nc Na → ℝ → EuclideanSpace ℝ (Fin Nc)},
          ContinuousOn u_in (Ici 0) → ContinuousOn d (Ici 0) →
          IsLurePlantTrajectory A B C φ u_in d x →
          IsMultiObserverTrajectory A B C φ K L u_in (lureOutput C u_in d a η x) t xhat →
          let tilde_z : ℝ → EuclideanSpace ℝ (ObserverIdx Nc Na × Fin Nc) :=
            fun r ↦ stackVec (fun o ↦ x r - xhat o r)
          let δ : ℝ → EuclideanSpace ℝ (ObserverIdx Nc Na × Fin Nc) :=
            fun r ↦ tilde_z r - tilde_z (sampleTime t r)
          let w : ℝ → EuclideanSpace ℝ (Fin Nc) := fun r ↦ d r + a r + η r
          ∀ s : ℝ, 0 ≤ s →
            ‖tilde_z s‖ ≤ max (βz ‖tilde_z 0‖ s)
              (γz (disturbanceSupNorm δ d (fun r ↦ w (sampleTime t r)) s)) := by
  by_cases hNc : 0 < Nc
  · have _ : Nonempty (Fin Nc) := ⟨⟨0, hNc⟩⟩
    have _ : Nonempty (ObserverIdx Nc Na) := nonempty_observerIdx
    have hlmi1' : (-lmiCombined1 (stackedMat (Ω := ObserverIdx Nc Na) A) (stackedMat B)
        (stackedMat C) (Matrix.diagonal (fun p : ObserverIdx Nc Na × Fin Nc ↦ ζ p.2)) P1 P2 P3
        (Matrix.diagonal u) (stackedCStar C) (stackedGain K) (stackedGain L)
        N ν μd μw Tmax).PosDef := by
      rwa [← stackedEBar_def]
    have hlmi2' : (-lmiCombined2 (stackedMat (Ω := ObserverIdx Nc Na) A) (stackedMat B)
        (stackedMat C) (Matrix.diagonal (fun p : ObserverIdx Nc Na × Fin Nc ↦ ζ p.2)) P1 P2 P3
        (Matrix.diagonal u) (stackedCStar C) (stackedGain K) (stackedGain L)
        N ν μd μw Tmax).PosDef := by
      rwa [← stackedEBar_def]
    obtain ⟨Cβ, muHalf, Cγ, hCβ, hmu, hCγ, hiss⟩ :=
      sampled_error_iss_of_lmi hT hν hμd hμw hu (fun p ↦ hφ.zeta_pos p.2) hP1 hP2 hP3 hlmi1' hlmi2'
    let NO : ℝ := Fintype.card (ObserverIdx Nc Na)
    let Cbd : ℝ := ‖stackedMat (Ω := ObserverIdx Nc Na) B‖ *
      ‖Matrix.diagonal (fun p : ObserverIdx Nc Na × Fin Nc ↦ ζ p.2)‖
    let Cbw : ℝ := ‖stackedMat (Ω := ObserverIdx Nc Na) B‖ *
      ‖Matrix.diagonal (fun p : ObserverIdx Nc Na × Fin Nc ↦ ζ p.2)‖ *
        ‖stackedGain K‖ + ‖stackedGain L‖
    let Cscale : ℝ := Real.sqrt (max 1 (NO * max (Cbd ^ 2) (Cbw ^ 2)))
    have hCscale_pos : 0 < Cscale :=
      Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    refine ⟨fun r s ↦ Cβ * r * Real.exp (-muHalf * s), fun r ↦ (Cγ * Cscale) * r,
      ODE.isClassKL_mul_exp hCβ hmu, ODE.isClassKInf_mul_left (mul_pos hCγ hCscale_pos), ?_⟩
    intro Tmin t ht u_in d a η x xhat hu_cont hd_cont hx_traj hxhat_traj tilde_z δ w s hs_nn
    obtain ⟨φi, hcomp, hbound⟩ := hφ
    let φ_blk : EuclideanSpace ℝ (ObserverIdx Nc Na × Fin Nc) →
        EuclideanSpace ℝ (ObserverIdx Nc Na × Fin Nc) :=
      fun v ↦ stackVec (fun o ↦ φ (unstackVec v o))
    have hsec_blk :
        ∃ φi_blk : ObserverIdx Nc Na × Fin Nc → ℝ → ℝ, (∀ v p, φ_blk v p = φi_blk p (v p)) ∧
          ∀ p, 0 < ζ p.2 ∧ ∀ a₁ b₁ : ℝ, a₁ ≠ b₁ →
            0 ≤ (φi_blk p a₁ - φi_blk p b₁) / (a₁ - b₁) ∧
            (φi_blk p a₁ - φi_blk p b₁) / (a₁ - b₁) ≤ ζ p.2 :=
      ⟨fun p ↦ φi p.2, fun v ⟨o, i⟩ ↦ hcomp (unstackVec v o) i, fun p ↦ hbound p.2⟩
    let u_blk : ℝ → EuclideanSpace ℝ (ObserverIdx Nc Na × Fin Nc) :=
      fun r ↦ stackVec (fun _ ↦ u_in r)
    let d_blk : ℝ → EuclideanSpace ℝ (ObserverIdx Nc Na × Fin Nc) :=
      fun r ↦ stackVec (fun _ ↦ d r)
    let w_blk : ℝ → EuclideanSpace ℝ (Σ o : ObserverIdx Nc Na, observerSensorIdx o) :=
      fun r ↦ stackSensorVec (fun o ↦ restrictSensors (observerSensors o) (w r))
    let x_blk : ℝ → EuclideanSpace ℝ (ObserverIdx Nc Na × Fin Nc) :=
      fun r ↦ stackVec (fun _ ↦ x r)
    let xhat_blk : ℝ → EuclideanSpace ℝ (ObserverIdx Nc Na × Fin Nc) :=
      fun r ↦ stackVec (fun o ↦ xhat o r)
    have hx_blk_cont : ContinuousOn x_blk (Ici 0) :=
      toLp_continuousOn fun ⟨_, i⟩ ↦
        (ContinuousLinearMap.proj (R := ℝ) (ι := Fin Nc) i).continuous.comp_continuousOn
          ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin Nc ↦ ℝ)).continuous.comp_continuousOn
            hx_traj.1)
    have hxhat_blk_cont : ContinuousOn xhat_blk (Ici 0) :=
      toLp_continuousOn fun ⟨o, i⟩ ↦
        (ContinuousLinearMap.proj (R := ℝ) (ι := Fin Nc) i).continuous.comp_continuousOn
          ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin Nc ↦ ℝ)).continuous.comp_continuousOn
            (hxhat_traj o).1)
    have hu_blk_cont : ContinuousOn u_blk (Ici 0) :=
      toLp_continuousOn fun ⟨_, i⟩ ↦
        (ContinuousLinearMap.proj (R := ℝ) (ι := Fin Nc) i).continuous.comp_continuousOn
          ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin Nc ↦ ℝ)).continuous.comp_continuousOn
            hu_cont)
    have hd_blk_cont : ContinuousOn d_blk (Ici 0) :=
      toLp_continuousOn fun ⟨_, i⟩ ↦
        (ContinuousLinearMap.proj (R := ℝ) (ι := Fin Nc) i).continuous.comp_continuousOn
          ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin Nc ↦ ℝ)).continuous.comp_continuousOn
            hd_cont)
    have hx_blk_der : ∀ r, 0 ≤ r →
        HasDerivWithinAt x_blk
          (Matrix.toEuclideanLin (stackedMat A) (x_blk r) +
            Matrix.toEuclideanLin (stackedMat B)
              (φ_blk (Matrix.toEuclideanLin (stackedMat C) (x_blk r) + u_blk r + d_blk r)))
          (Ici r) r := by
      intro r hr
      rw [hasDerivWithinAt_toLp_iff]
      intro ⟨o, i⟩
      have hcomp_der := hasDerivWithinAt_toLp_iff.mp (hx_traj.2 r hr) i
      refine hcomp_der.congr_deriv ?_
      have hC_eq : Matrix.toEuclideanLin (stackedMat C) (x_blk r) + u_blk r + d_blk r =
          stackVec (fun _ ↦ lureMeasuredInput C u_in d x r) := by
        rw [toEuclideanLin_stackedMat_stackVec]
        ext ⟨o', j⟩
        rfl
      rw [hC_eq]
      have hφ_eq : φ_blk (stackVec (fun _ ↦ lureMeasuredInput C u_in d x r)) =
          stackVec (fun _ ↦ φ (lureMeasuredInput C u_in d x r)) := by
        ext ⟨o', j⟩
        rfl
      rw [hφ_eq, toEuclideanLin_stackedMat_stackVec, toEuclideanLin_stackedMat_stackVec]
      rfl
    have hxhat_blk_der : ∀ r, 0 ≤ r →
        let innov := -(Matrix.toEuclideanLin (stackedCStar C)
            (x_blk (sampleTime t r) - xhat_blk (sampleTime t r)) + w_blk (sampleTime t r))
        HasDerivWithinAt xhat_blk
          (Matrix.toEuclideanLin (stackedMat A) (xhat_blk r) +
            Matrix.toEuclideanLin (stackedMat B)
              (φ_blk (Matrix.toEuclideanLin (stackedMat C) (xhat_blk r) + u_blk r +
                Matrix.toEuclideanLin (stackedGain K) innov)) +
            Matrix.toEuclideanLin (stackedGain L) innov)
          (Ici r) r := by
      intro r hr innov
      rw [hasDerivWithinAt_toLp_iff]
      intro ⟨o, i⟩
      have hcomp_der := hasDerivWithinAt_toLp_iff.mp ((hxhat_traj o).2 r hr) i
      refine hcomp_der.congr_deriv ?_
      have hinnov_eq : innov =
          stackSensorVec (fun o' ↦
            observerInnovation C (observerSensors o') u_in (lureOutput C u_in d a η x)
              (xhat o') t r) := by
        ext ⟨o', s'⟩
        have ho'_eq := congrArg (fun v : EuclideanSpace ℝ (observerSensorIdx o') ↦ v s')
          (observerInnovation_eq_error C (observerSensors o') u_in d a η x (xhat o') t r)
        dsimp only [innov, w_blk, stackSensorVec, x_blk, xhat_blk]
        simp only [PiLp.neg_apply, PiLp.add_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          Fintype.sum_prod_type, stackedCStar_apply]
        rw [Finset.sum_eq_single o']
        · simp only [↓reduceIte, stackVec_apply, PiLp.sub_apply, restrictSensors_apply]
          simpa [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, submatrixRows_apply,
            restrictSensors_apply, w] using ho'_eq.symm
        · intro o₂ _ ho₂
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          simp [ho₂.symm]
        · intro h; exact (h (Finset.mem_univ o')).elim
      rw [hinnov_eq, toEuclideanLin_stackedGain_stackSensorVec,
        toEuclideanLin_stackedGain_stackSensorVec, toEuclideanLin_stackedMat_stackVec]
      have hm_eq : Matrix.toEuclideanLin (stackedMat C) (xhat_blk r) + u_blk r +
            stackVec (fun o' ↦ Matrix.toEuclideanLin (K o')
              (observerInnovation C (observerSensors o') u_in (lureOutput C u_in d a η x)
                (xhat o') t r)) =
          stackVec (fun o' ↦
            observerEstimatedInput C (observerSensors o') (K o') u_in (lureOutput C u_in d a η x)
              (xhat o') t r) := by
        ext ⟨o', j⟩
        simp [observerEstimatedInput_def, toEuclideanLin_stackedMat_stackVec, xhat_blk, u_blk]
      rw [hm_eq]
      have hφ_eq : φ_blk (stackVec (fun o' ↦ observerEstimatedInput C (observerSensors o') (K o')
            u_in (lureOutput C u_in d a η x) (xhat o') t r)) =
          stackVec (fun o' ↦ φ (observerEstimatedInput C (observerSensors o') (K o')
            u_in (lureOutput C u_in d a η x) (xhat o') t r)) := by
        ext ⟨o', j⟩
        rfl
      rw [hφ_eq, toEuclideanLin_stackedMat_stackVec]
      rfl
    let M : ℝ := disturbanceSupNorm δ d (fun r ↦ w (sampleTime t r)) s
    have hbdd : BddAbove (tripleVecNorm δ d (fun r ↦ w (sampleTime t r)) '' Icc 0 s) :=
      bddAbove_tripleVecNorm_of_sampled ht w (hx_blk_cont.sub hxhat_blk_cont) hd_cont
    have hM_nn : 0 ≤ M := disturbanceSupNorm_nonneg _ _ _ hbdd hs_nn
    have hz_eq : (fun r ↦ x_blk r - xhat_blk r) = tilde_z := by
      ext r ⟨o, i⟩
      rfl
    have hdist_le : ∀ r ∈ Ico 0 s,
        ‖(x_blk r - xhat_blk r) - (x_blk (sampleTime t r) - xhat_blk (sampleTime t r))‖ ^ 2 +
          Cbd ^ 2 * ‖d_blk r‖ ^ 2 + Cbw ^ 2 * ‖w_blk (sampleTime t r)‖ ^ 2 ≤
          (Cscale * M) ^ 2 := by
      intro r hr
      have hr_icc : r ∈ Icc 0 s := Ico_subset_Icc_self hr
      have hsup_sq := norm_sq_le_disturbanceSupNorm_sq hbdd hr_icc
      have hd_norm : ‖d_blk r‖ ^ 2 = NO * ‖d r‖ ^ 2 := by
        rw [show d_blk r = stackVec (fun _ ↦ d r) from rfl, norm_stackVec_const, mul_pow,
          Real.sq_sqrt (Nat.cast_nonneg _)]
      have hw_norm : ‖w_blk (sampleTime t r)‖ ^ 2 ≤ NO * ‖w (sampleTime t r)‖ ^ 2 := by
        have hle := norm_stackSensorVec_le (Na := Na)
          (fun o ↦ restrictSensors (observerSensors o) (w (sampleTime t r)))
          (norm_nonneg _) (fun o ↦ norm_restrictSensors_le (observerSensors o) _)
        have hsq : ‖w_blk (sampleTime t r)‖ ^ 2 ≤
            (Real.sqrt NO * ‖w (sampleTime t r)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hle 2
        rwa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at hsq
      have hδ_eq : (x_blk r - xhat_blk r) - (x_blk (sampleTime t r) - xhat_blk (sampleTime t r)) =
          δ r := by
        rw [congrFun hz_eq r, congrFun hz_eq (sampleTime t r)]
      have hCscale_sq : Cscale ^ 2 = max 1 (NO * max (Cbd ^ 2) (Cbw ^ 2)) :=
        Real.sq_sqrt (le_trans zero_le_one (le_max_left _ _))
      have hNO : (0 : ℝ) ≤ NO := Nat.cast_nonneg _
      have h1 : (1 : ℝ) ≤ Cscale ^ 2 := by rw [hCscale_sq]; exact le_max_left _ _
      have h2 : Cbd ^ 2 * NO ≤ Cscale ^ 2 := by
        rw [hCscale_sq, mul_comm]
        exact (mul_le_mul_of_nonneg_left (le_max_left (Cbd ^ 2) (Cbw ^ 2)) hNO).trans
          (le_max_right _ _)
      have h3 : Cbw ^ 2 * NO ≤ Cscale ^ 2 := by
        rw [hCscale_sq, mul_comm]
        exact (mul_le_mul_of_nonneg_left (le_max_right (Cbd ^ 2) (Cbw ^ 2)) hNO).trans
          (le_max_right _ _)
      rw [hδ_eq, hd_norm, mul_pow Cscale M 2]
      have ht1 : ‖δ r‖ ^ 2 ≤ Cscale ^ 2 * ‖δ r‖ ^ 2 := le_mul_of_one_le_left (sq_nonneg _) h1
      have ht2 : (Cbd ^ 2 * NO) * ‖d r‖ ^ 2 ≤ Cscale ^ 2 * ‖d r‖ ^ 2 :=
        mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
      have ht3 :
          Cbw ^ 2 * ‖w_blk (sampleTime t r)‖ ^ 2 ≤ Cscale ^ 2 * ‖w (sampleTime t r)‖ ^ 2 :=
        calc Cbw ^ 2 * ‖w_blk (sampleTime t r)‖ ^ 2
            ≤ Cbw ^ 2 * (NO * ‖w (sampleTime t r)‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hw_norm (sq_nonneg Cbw)
          _ = (Cbw ^ 2 * NO) * ‖w (sampleTime t r)‖ ^ 2 := (mul_assoc _ _ _).symm
          _ ≤ Cscale ^ 2 * ‖w (sampleTime t r)‖ ^ 2 := mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
      have hsum_le :
          ‖δ r‖ ^ 2 + Cbd ^ 2 * (NO * ‖d r‖ ^ 2) + Cbw ^ 2 * ‖w_blk (sampleTime t r)‖ ^ 2 ≤
            Cscale ^ 2 * (‖δ r‖ ^ 2 + ‖d r‖ ^ 2 + ‖w (sampleTime t r)‖ ^ 2) := by
        rw [← mul_assoc (Cbd ^ 2) NO, mul_add, mul_add]
        exact add_le_add (add_le_add ht1 ht2) ht3
      exact hsum_le.trans (mul_le_mul_of_nonneg_left hsup_sq (sq_nonneg _))
    have hfin := hiss hsec_blk ht hu_blk_cont hd_blk_cont hx_blk_cont hxhat_blk_cont hx_blk_der
      hxhat_blk_der hs_nn (mul_nonneg hCscale_pos.le hM_nn) hdist_le
    have hres : ‖tilde_z s‖ ≤ max (Cβ * ‖tilde_z 0‖ * Real.exp (-muHalf * s))
        (Cγ * Cscale * M) := by
      rw [hz_eq] at hfin
      simpa only [mul_assoc] using hfin
    dsimp only [δ, tilde_z, M] at hres ⊢
    exact hres
  · refine ⟨fun r s ↦ 1 * r * Real.exp (-1 * s), id,
      ODE.isClassKL_mul_exp one_pos one_pos, ODE.isClassKInf_id, ?_⟩
    · intro Tmin t ht u_in d a η x xhat hu_cont hd_cont hx_traj hxhat_traj tilde_z δ w s hs_nn
      have hNc0 : Nc = 0 := Nat.eq_zero_of_not_pos hNc
      subst hNc0
      have htz : tilde_z s = 0 := by ext ⟨o, i⟩; exact i.elim0
      have hbdd : BddAbove (tripleVecNorm δ d (fun r ↦ w (sampleTime t r)) '' Icc 0 s) := by
        refine ⟨0, ?_⟩
        rintro _ ⟨r, _, rfl⟩
        have hδ0 : δ r = 0 := by ext ⟨o, i⟩; exact i.elim0
        have hd0 : d r = 0 := by ext i; exact i.elim0
        have hw0 : w (sampleTime t r) = 0 := by ext i; exact i.elim0
        simp [tripleVecNorm_def, hδ0, hd0, hw0]
      rw [htz, norm_zero]
      exact le_max_of_le_right (disturbanceSupNorm_nonneg _ _ _ hbdd hs_nn)

end Theorem1

/-! ### 4. Attack-Independent Multi-Observer Theorem (Theorem 2) -/

section Theorem2

private lemma restrictSensors_attackFree {Nc : ℕ} {S S_atk : Finset (Fin Nc)}
    (hdisj : Disjoint S S_atk) {d a η : ℝ → EuclideanSpace ℝ (Fin Nc)}
    (ha : ∀ i ∉ S_atk, ∀ r : ℝ, 0 ≤ r → a r i = 0) {r : ℝ} (hr : 0 ≤ r) :
    restrictSensors S (d r + a r + η r) = restrictSensors S (d r + η r) := by
  ext i
  have hi_not : i.1 ∉ S_atk := Finset.disjoint_left.mp hdisj i.2
  simp [restrictSensors_apply, ha i.1 hi_not r hr]

private lemma single_observer_iss_uniform {Nc Na : ℕ} (h2Na : 2 * Na < Nc)
    {A B C : Matrix (Fin Nc) (Fin Nc) ℝ} {ζ : Fin Nc → ℝ} (hζ : ∀ i, 0 < ζ i)
    {K L : ∀ o : ObserverIdx Nc Na, Matrix (Fin Nc) (observerSensorIdx o) ℝ}
    {Tmax ν μd μw : ℝ} (hT : 0 < Tmax) (hν : 0 < ν) (hμd : 0 < μd) (hμw : 0 < μw)
    {P1 P2 P3 : Matrix (ObserverIdx Nc Na × Fin Nc) (ObserverIdx Nc Na × Fin Nc) ℝ}
    (hP1 : P1.PosDef) (hP2 : P2.PosDef) (hP3 : P3.PosDef)
    (N : Fin 6 → Matrix (ObserverIdx Nc Na × Fin Nc) (ObserverIdx Nc Na × Fin Nc) ℝ)
    {u : ObserverIdx Nc Na × Fin Nc → ℝ} (hu : ∀ i, 0 < u i)
    (hlmi1 : (-lmiCombined1 (stackedMat A) (stackedMat B) (stackedMat C)
      (stackedEBar (ObserverIdx Nc Na) ζ) P1 P2 P3 (Matrix.diagonal u)
      (stackedCStar C) (stackedGain K) (stackedGain L) N ν μd μw Tmax).PosDef)
    (hlmi2 : (-lmiCombined2 (stackedMat A) (stackedMat B) (stackedMat C)
      (stackedEBar (ObserverIdx Nc Na) ζ) P1 P2 P3 (Matrix.diagonal u)
      (stackedCStar C) (stackedGain K) (stackedGain L) N ν μd μw Tmax).PosDef) :
    ∃ (Cβ muHalf Cγ : ℝ), 0 < Cβ ∧ 0 < muHalf ∧ 0 < Cγ ∧
      ∀ (o : ObserverIdx Nc Na) {φ : EuclideanSpace ℝ (Fin Nc) → EuclideanSpace ℝ (Fin Nc)},
        IsIncrementalSectorBounded φ ζ →
        ∀ {Tmin : ℝ} {t : ℕ → ℝ}, IsBoundedSamplingSchedule t Tmin Tmax →
          ∀ {S_atk : Finset (Fin Nc)} {u_in d a η x xhat_o : ℝ → EuclideanSpace ℝ (Fin Nc)},
            Disjoint (observerSensors o) S_atk →
            (∀ i ∉ S_atk, ∀ r : ℝ, 0 ≤ r → a r i = 0) →
            ContinuousOn u_in (Ici 0) → ContinuousOn d (Ici 0) →
            IsLurePlantTrajectory A B C φ u_in d x →
            IsSingleObserverTrajectory A B C φ (observerSensors o) (K o) (L o)
              u_in (lureOutput C u_in d a η x) t xhat_o →
            ∀ (δ : ℝ → EuclideanSpace ℝ (ObserverIdx Nc Na × Fin Nc)),
              (∀ r, ‖(x r - xhat_o r) - (x (sampleTime t r) - xhat_o (sampleTime t r))‖ ≤
                ‖δ r‖) →
              ∀ {s : ℝ}, 0 ≤ s →
                BddAbove (tripleVecNorm δ d (fun r ↦ η (sampleTime t r)) '' Icc 0 s) →
                ‖x s - xhat_o s‖ ≤
                  max (Cβ * ‖x 0 - xhat_o 0‖ * Real.exp (-muHalf * s))
                    (Cγ * disturbanceSupNorm δ d (fun r ↦ η (sampleTime t r)) s) := by
  have _ : Nonempty (Fin Nc) := nonempty_fin_of_lt h2Na
  have per_obs : ∀ o : ObserverIdx Nc Na, ∃ (Cβ muHalf Cγ : ℝ),
      0 < Cβ ∧ 0 < muHalf ∧ 0 < Cγ ∧
      ∀ {φ : EuclideanSpace ℝ (Fin Nc) → EuclideanSpace ℝ (Fin Nc)},
        IsIncrementalSectorBounded φ ζ →
        ∀ {Tmin : ℝ} {t : ℕ → ℝ}, IsBoundedSamplingSchedule t Tmin Tmax →
          ∀ {S_atk : Finset (Fin Nc)} {u_in d a η x xhat_o : ℝ → EuclideanSpace ℝ (Fin Nc)},
            Disjoint (observerSensors o) S_atk →
            (∀ i ∉ S_atk, ∀ r : ℝ, 0 ≤ r → a r i = 0) →
            ContinuousOn u_in (Ici 0) → ContinuousOn d (Ici 0) →
            IsLurePlantTrajectory A B C φ u_in d x →
            IsSingleObserverTrajectory A B C φ (observerSensors o) (K o) (L o)
              u_in (lureOutput C u_in d a η x) t xhat_o →
            ∀ (δ : ℝ → EuclideanSpace ℝ (ObserverIdx Nc Na × Fin Nc)),
              (∀ r, ‖(x r - xhat_o r) - (x (sampleTime t r) - xhat_o (sampleTime t r))‖ ≤
                ‖δ r‖) →
              ∀ {s : ℝ}, 0 ≤ s →
                BddAbove (tripleVecNorm δ d (fun r ↦ η (sampleTime t r)) '' Icc 0 s) →
                ‖x s - xhat_o s‖ ≤
                  max (Cβ * ‖x 0 - xhat_o 0‖ * Real.exp (-muHalf * s))
                    (Cγ * disturbanceSupNorm δ d (fun r ↦ η (sampleTime t r)) s) := by
    intro o
    have hlmi1_o := posDef_neg_lmiCombined1_single hζ hlmi1 o
    have hlmi2_o := posDef_neg_lmiCombined2_single hζ hlmi2 o
    have hP1o : (P1.submatrix (Prod.mk o) (Prod.mk o)).PosDef :=
      hP1.submatrix (fun i j h ↦ (Prod.ext_iff.mp h).2)
    have hP2o : (P2.submatrix (Prod.mk o) (Prod.mk o)).PosDef :=
      hP2.submatrix (fun i j h ↦ (Prod.ext_iff.mp h).2)
    have hP3o : (P3.submatrix (Prod.mk o) (Prod.mk o)).PosDef :=
      hP3.submatrix (fun i j h ↦ (Prod.ext_iff.mp h).2)
    obtain ⟨Cβo, muHo, Cγo, hCβo, hmuHo, hCγo, hisso⟩ :=
      sampled_error_iss_of_lmi hT hν hμd hμw (fun i ↦ hu (o, i)) hζ hP1o hP2o hP3o
        hlmi1_o hlmi2_o
    let Cbd : ℝ := ‖B‖ * ‖Matrix.diagonal ζ‖
    let Cbw : ℝ := ‖B‖ * ‖Matrix.diagonal ζ‖ * ‖K o‖ + ‖L o‖
    let Cscale : ℝ := Real.sqrt (max 1 (Cbd ^ 2) + 2 * Cbw ^ 2)
    have hCs_pos : 0 < Cscale :=
      Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
        (by positivity))
    refine ⟨Cβo, muHo, Cγo * Cscale, hCβo, hmuHo, mul_pos hCγo hCs_pos, ?_⟩
    intro φ hφ Tmin t ht S_atk u_in d a η x xhat_o hdisj ha hu_cont hd_cont hx_traj hxhat_traj
      δ hδ s hs_nn hbdd
    obtain ⟨φi, hcomp, hbound⟩ := hφ
    let w_o : ℝ → EuclideanSpace ℝ (observerSensorIdx o) :=
      fun r ↦ restrictSensors (observerSensors o) (d r + a r + η r)
    have hxhat_der : ∀ r, 0 ≤ r →
        let innov := -(Matrix.toEuclideanLin (submatrixRows C (observerSensors o))
            (x (sampleTime t r) - xhat_o (sampleTime t r)) + w_o (sampleTime t r))
        HasDerivWithinAt xhat_o
          (Matrix.toEuclideanLin A (xhat_o r) +
            Matrix.toEuclideanLin B (φ (Matrix.toEuclideanLin C (xhat_o r) +
              u_in r + Matrix.toEuclideanLin (K o) innov)) +
            Matrix.toEuclideanLin (L o) innov)
          (Ici r) r := by
      intro r hr innov
      have h_eq : innov =
          observerInnovation C (observerSensors o) u_in (lureOutput C u_in d a η x) xhat_o t r :=
        (observerInnovation_eq_error C (observerSensors o) u_in d a η x xhat_o t r).symm
      rw [h_eq]
      exact hxhat_traj.2 r hr
    let M : ℝ := disturbanceSupNorm δ d (fun r ↦ η (sampleTime t r)) s
    have hM_nn : 0 ≤ M := disturbanceSupNorm_nonneg _ _ _ hbdd hs_nn
    have hdist_le : ∀ r ∈ Ico 0 s,
        ‖(x r - xhat_o r) - (x (sampleTime t r) - xhat_o (sampleTime t r))‖ ^ 2 +
          Cbd ^ 2 * ‖d r‖ ^ 2 + Cbw ^ 2 * ‖w_o (sampleTime t r)‖ ^ 2 ≤ (Cscale * M) ^ 2 := by
      intro r hr
      have hsup_r := norm_sq_le_disturbanceSupNorm_sq hbdd (Ico_subset_Icc_self hr)
      have htk_icc : sampleTime t r ∈ Icc 0 s :=
        ⟨ht.sampleTime_nonneg r, (ht.sampleTime_le hr.1).trans hr.2.le⟩
      have hsup_tk := norm_sq_le_disturbanceSupNorm_sq hbdd htk_icc
      have htk_idem : sampleTime t (sampleTime t r) = sampleTime t r := by
        rw [sampleTime_def, sampleTime_def, ht.activeEpoch_sample]
      rw [htk_idem] at hsup_tk
      have hw_free : w_o (sampleTime t r) =
          restrictSensors (observerSensors o) (d (sampleTime t r) + η (sampleTime t r)) :=
        restrictSensors_attackFree hdisj ha (ht.sampleTime_nonneg r)
      have hw_norm_le : ‖w_o (sampleTime t r)‖ ≤
          ‖d (sampleTime t r)‖ + ‖η (sampleTime t r)‖ := by
        rw [hw_free]
        exact (norm_restrictSensors_le _ _).trans (norm_add_le _ _)
      have hw_sq : ‖w_o (sampleTime t r)‖ ^ 2 ≤
          2 * (‖d (sampleTime t r)‖ ^ 2 + ‖η (sampleTime t r)‖ ^ 2) := by
        have h1 : ‖w_o (sampleTime t r)‖ ^ 2 ≤
            (‖d (sampleTime t r)‖ + ‖η (sampleTime t r)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hw_norm_le 2
        nlinarith [sq_nonneg (‖d (sampleTime t r)‖ - ‖η (sampleTime t r)‖)]
      have hw_sq_M : ‖w_o (sampleTime t r)‖ ^ 2 ≤ 2 * M ^ 2 :=
        hw_sq.trans (mul_le_mul_of_nonneg_left (by linarith [sq_nonneg ‖δ (sampleTime t r)‖])
          (by norm_num))
      have hδ_sq : ‖(x r - xhat_o r) - (x (sampleTime t r) - xhat_o (sampleTime t r))‖ ^ 2 ≤
          ‖δ r‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hδ r) 2
      have hCs_sq : Cscale ^ 2 = max 1 (Cbd ^ 2) + 2 * Cbw ^ 2 :=
        Real.sq_sqrt (le_trans zero_le_one (le_add_of_le_of_nonneg (le_max_left _ _)
          (by positivity)))
      have hc1 : 1 ≤ max 1 (Cbd ^ 2) := le_max_left _ _
      have hc2 : Cbd ^ 2 ≤ max 1 (Cbd ^ 2) := le_max_right _ _
      have hbd_bound : Cbd ^ 2 * ‖d r‖ ^ 2 ≤ max 1 (Cbd ^ 2) * ‖d r‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hc2 (sq_nonneg _)
      have hδ_bound : ‖δ r‖ ^ 2 ≤ max 1 (Cbd ^ 2) * ‖δ r‖ ^ 2 :=
        le_mul_of_one_le_left (sq_nonneg _) hc1
      have hbw_bound : Cbw ^ 2 * ‖w_o (sampleTime t r)‖ ^ 2 ≤ (2 * Cbw ^ 2) * M ^ 2 := by
        calc Cbw ^ 2 * ‖w_o (sampleTime t r)‖ ^ 2
            ≤ Cbw ^ 2 * (2 * M ^ 2) := mul_le_mul_of_nonneg_left hw_sq_M (sq_nonneg _)
          _ = (2 * Cbw ^ 2) * M ^ 2 := by ring
      have h_main : ‖δ r‖ ^ 2 + Cbd ^ 2 * ‖d r‖ ^ 2 ≤ max 1 (Cbd ^ 2) * M ^ 2 := by
        calc ‖δ r‖ ^ 2 + Cbd ^ 2 * ‖d r‖ ^ 2
            ≤ max 1 (Cbd ^ 2) * ‖δ r‖ ^ 2 + max 1 (Cbd ^ 2) * ‖d r‖ ^ 2 :=
              add_le_add hδ_bound hbd_bound
          _ = max 1 (Cbd ^ 2) * (‖δ r‖ ^ 2 + ‖d r‖ ^ 2) := by ring
          _ ≤ max 1 (Cbd ^ 2) * M ^ 2 :=
              mul_le_mul_of_nonneg_left (by linarith [sq_nonneg ‖η (sampleTime t r)‖])
                (le_trans zero_le_one hc1)
      rw [mul_pow Cscale M 2, hCs_sq]
      linarith [hδ_sq, h_main, hbw_bound]
    have hfin := hisso ⟨φi, hcomp, hbound⟩ ht hu_cont hd_cont hx_traj.1 hxhat_traj.1
      hx_traj.2 hxhat_der hs_nn (mul_nonneg hCs_pos.le hM_nn) hdist_le
    simpa only [mul_assoc] using hfin
  let huniv : (Finset.univ : Finset (ObserverIdx Nc Na)).Nonempty :=
    ⟨nonempty_observerIdx.some, Finset.mem_univ _⟩
  let Cβ_o (o : ObserverIdx Nc Na) : ℝ := Classical.choose (per_obs o)
  let mu_o (o : ObserverIdx Nc Na) : ℝ := Classical.choose (Classical.choose_spec (per_obs o))
  let Cγ_o (o : ObserverIdx Nc Na) : ℝ :=
    Classical.choose (Classical.choose_spec (Classical.choose_spec (per_obs o)))
  let Cβ_max : ℝ := Finset.univ.sup' huniv Cβ_o
  let mu_min : ℝ := Finset.univ.inf' huniv mu_o
  let Cγ_max : ℝ := Finset.univ.sup' huniv Cγ_o
  have hCβ_max : 0 < Cβ_max := by
    obtain ⟨o₀⟩ := nonempty_observerIdx (Nc := Nc) (Na := Na)
    have ho₀ := (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (per_obs o₀)))).1
    exact lt_of_lt_of_le ho₀ (Finset.le_sup' Cβ_o (Finset.mem_univ o₀))
  have hmu_min : 0 < mu_min := by
    rw [Finset.lt_inf'_iff huniv]
    intro o _
    exact (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (per_obs o)))).2.1
  have hCγ_max : 0 < Cγ_max := by
    obtain ⟨o₀⟩ := nonempty_observerIdx (Nc := Nc) (Na := Na)
    have ho₀ := (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (per_obs o₀)))).2.2.1
    exact lt_of_lt_of_le ho₀ (Finset.le_sup' Cγ_o (Finset.mem_univ o₀))
  refine ⟨Cβ_max, mu_min, Cγ_max, hCβ_max, hmu_min, hCγ_max, ?_⟩
  intro o φ hφ Tmin t ht S_atk u_in d a η x xhat_o hdisj ha hu_cont hd_cont hx_traj hxhat_traj
    δ hδ s hs_nn hbdd
  have hspec := (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (per_obs o)))).2.2.2
    hφ ht hdisj ha hu_cont hd_cont hx_traj hxhat_traj δ hδ hs_nn hbdd
  have h1 : Cβ_o o ≤ Cβ_max := Finset.le_sup' Cβ_o (Finset.mem_univ o)
  have h2 : mu_min ≤ mu_o o := Finset.inf'_le mu_o (Finset.mem_univ o)
  have h3 : Cγ_o o ≤ Cγ_max := Finset.le_sup' Cγ_o (Finset.mem_univ o)
  have hexp : Real.exp (-mu_o o * s) ≤ Real.exp (-mu_min * s) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hM_nn : 0 ≤ disturbanceSupNorm δ d (fun r ↦ η (sampleTime t r)) s :=
    disturbanceSupNorm_nonneg _ _ _ hbdd hs_nn
  refine hspec.trans (max_le_max ?_ (mul_le_mul_of_nonneg_right h3 hM_nn))
  calc Cβ_o o * ‖x 0 - xhat_o 0‖ * Real.exp (-mu_o o * s)
      ≤ Cβ_max * ‖x 0 - xhat_o 0‖ * Real.exp (-mu_o o * s) := by gcongr
    _ ≤ Cβ_max * ‖x 0 - xhat_o 0‖ * Real.exp (-mu_min * s) := by
        exact mul_le_mul_of_nonneg_left hexp (mul_nonneg hCβ_max.le (norm_nonneg _))

/-- **Theorem 2** (general initial observer states, `main-v1.tex:416-422`):
under the hypotheses of Theorem 1 and Assumption 2 (`IsAttackBounded Nc Na a`), the selected
state estimate `selectedEstimate h2Na xhat s` satisfies an attack-independent ISS bound with
uniform class-`\mathcal{KL}` and class-`\mathcal{K}_\infty` gains `(βx, γx)` depending only on
the system and LMI design parameters (never on the attack `a`). -/
theorem thm_multi_observer_general {Nc Na : ℕ} (h2Na : 2 * Na < Nc)
    {A B C : Matrix (Fin Nc) (Fin Nc) ℝ} {ζ : Fin Nc → ℝ}
    {K L : ∀ o : ObserverIdx Nc Na, Matrix (Fin Nc) (observerSensorIdx o) ℝ}
    {Tmax ν μd μw : ℝ} (hT : 0 < Tmax) (hν : 0 < ν) (hμd : 0 < μd) (hμw : 0 < μw)
    {P1 P2 P3 : Matrix (ObserverIdx Nc Na × Fin Nc) (ObserverIdx Nc Na × Fin Nc) ℝ}
    (hP1 : P1.PosDef) (hP2 : P2.PosDef) (hP3 : P3.PosDef)
    (N : Fin 6 → Matrix (ObserverIdx Nc Na × Fin Nc) (ObserverIdx Nc Na × Fin Nc) ℝ)
    {u : ObserverIdx Nc Na × Fin Nc → ℝ} (hu : ∀ i, 0 < u i)
    (hζ : ∀ i, 0 < ζ i)
    (hlmi1 : (-lmiCombined1 (stackedMat A) (stackedMat B) (stackedMat C)
      (stackedEBar (ObserverIdx Nc Na) ζ) P1 P2 P3 (Matrix.diagonal u)
      (stackedCStar C) (stackedGain K) (stackedGain L) N ν μd μw Tmax).PosDef)
    (hlmi2 : (-lmiCombined2 (stackedMat A) (stackedMat B) (stackedMat C)
      (stackedEBar (ObserverIdx Nc Na) ζ) P1 P2 P3 (Matrix.diagonal u)
      (stackedCStar C) (stackedGain K) (stackedGain L) N ν μd μw Tmax).PosDef) :
    ∃ (βx : ℝ → ℝ → ℝ) (γx : ℝ → ℝ),
      ODE.IsClassKL βx ∧ ODE.IsClassKInf γx ∧
      ∀ {φ : EuclideanSpace ℝ (Fin Nc) → EuclideanSpace ℝ (Fin Nc)},
        IsIncrementalSectorBounded φ ζ →
        ∀ {Tmin : ℝ} {t : ℕ → ℝ}, IsBoundedSamplingSchedule t Tmin Tmax →
          ∀ {u_in d a η x : ℝ → EuclideanSpace ℝ (Fin Nc)}
            {xhat : ObserverIdx Nc Na → ℝ → EuclideanSpace ℝ (Fin Nc)},
            IsAttackBounded Nc Na a →
            ContinuousOn u_in (Ici 0) → ContinuousOn d (Ici 0) →
            IsLurePlantTrajectory A B C φ u_in d x →
            IsMultiObserverTrajectory A B C φ K L u_in (lureOutput C u_in d a η x) t xhat →
            let tilde_z : ℝ → EuclideanSpace ℝ (ObserverIdx Nc Na × Fin Nc) :=
              fun r ↦ stackVec (fun o ↦ x r - xhat o r)
            let δ : ℝ → EuclideanSpace ℝ (ObserverIdx Nc Na × Fin Nc) :=
              fun r ↦ tilde_z r - tilde_z (sampleTime t r)
            ∀ s : ℝ, 0 ≤ s →
              ‖x s - selectedEstimate h2Na xhat s‖ ≤
                max (βx ‖tilde_z 0‖ s)
                  (γx (disturbanceSupNorm δ d (fun r ↦ η (sampleTime t r)) s)) := by
  obtain ⟨Cβ, muHalf, Cγ, hCβ, hmu, hCγ, hunif⟩ :=
    single_observer_iss_uniform h2Na hζ hT hν hμd hμw hP1 hP2 hP3 N hu hlmi1 hlmi2
  refine ⟨fun r s ↦ (5 * Cβ) * r * Real.exp (-muHalf * s), fun r ↦ (5 * Cγ) * r,
    ODE.isClassKL_mul_exp (by positivity) hmu, ODE.isClassKInf_mul_left (by positivity), ?_⟩
  intro φ hφ Tmin t ht u_in d a η x xhat ha hu_cont hd_cont hx_traj hxhat_traj tilde_z δ s hs_nn
  obtain ⟨_, S_atk, hcard, ha_zero⟩ := ha
  obtain ⟨oStar, hoStar⟩ := exists_attackFree_superObserver h2Na hcard
  have hx_blk_cont : ContinuousOn tilde_z (Ici 0) :=
    toLp_continuousOn fun ⟨o, i⟩ ↦
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin Nc) i).continuous.comp_continuousOn
        ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin Nc ↦ ℝ)).continuous.comp_continuousOn
          (hx_traj.1.sub (hxhat_traj o).1))
  have hbdd : BddAbove (tripleVecNorm δ d (fun r ↦ η (sampleTime t r)) '' Icc 0 s) := by
    have hδ_eq : δ = fun r ↦ tilde_z r - tilde_z (sampleTime t r) := rfl
    rw [hδ_eq]
    exact bddAbove_tripleVecNorm_of_sampled ht η hx_blk_cont hd_cont
  have hδ_proj : ∀ (o : ObserverIdx Nc Na) (r : ℝ),
      ‖(x r - xhat o r) - (x (sampleTime t r) - xhat o (sampleTime t r))‖ ≤ ‖δ r‖ := fun o r ↦ by
    have heq : (x r - xhat o r) - (x (sampleTime t r) - xhat o (sampleTime t r)) =
        unstackVec (δ r) o := by
      ext i; rfl
    rw [heq]
    exact norm_unstackVec_le (δ r) o
  have h0_le : ∀ o : ObserverIdx Nc Na, ‖x 0 - xhat o 0‖ ≤ ‖tilde_z 0‖ := fun o ↦ by
    have heq : x 0 - xhat o 0 = unstackVec (tilde_z 0) o := by ext i; rfl
    rw [heq]
    exact norm_unstackVec_le (tilde_z 0) o
  have hoStar_bound := hunif (Sum.inl oStar) hφ ht hoStar ha_zero hu_cont hd_cont
    hx_traj (hxhat_traj (Sum.inl oStar)) δ (hδ_proj (Sum.inl oStar)) hs_nn hbdd
  have hsub_bound : ∀ j ∈ subObserversOf oStar,
      ‖x s - xhat (Sum.inr j) s‖ ≤
        max (Cβ * ‖tilde_z 0‖ * Real.exp (-muHalf * s))
          (Cγ * disturbanceSupNorm δ d (fun r ↦ η (sampleTime t r)) s) := by
    intro j hj
    have hdisj_j : Disjoint (observerSensors (Sum.inr j : ObserverIdx Nc Na)) S_atk :=
      Finset.disjoint_of_subset_left (mem_subObserversOf.mp hj) hoStar
    have hj_b := hunif (Sum.inr j) hφ ht hdisj_j ha_zero hu_cont hd_cont hx_traj
      (hxhat_traj (Sum.inr j)) δ (hδ_proj (Sum.inr j)) hs_nn hbdd
    refine hj_b.trans (max_le_max ?_ le_rfl)
    have h0 := h0_le (Sum.inr j)
    gcongr
  have hoStar_le : ‖x s - xhat (Sum.inl oStar) s‖ ≤
      max (Cβ * ‖tilde_z 0‖ * Real.exp (-muHalf * s))
        (Cγ * disturbanceSupNorm δ d (fun r ↦ η (sampleTime t r)) s) := by
    refine hoStar_bound.trans (max_le_max ?_ le_rfl)
    have h0 := h0_le (Sum.inl oStar)
    gcongr
  have hsup_le : (subObserversOf oStar).sup' (subObserversOf_nonempty h2Na oStar)
        (fun j ↦ ‖x s - xhat (Sum.inr j) s‖) ≤
      max (Cβ * ‖tilde_z 0‖ * Real.exp (-muHalf * s))
        (Cγ * disturbanceSupNorm δ d (fun r ↦ η (sampleTime t r)) s) :=
    Finset.sup'_le _ _ hsub_bound
  have hsel := selectedEstimate_err_le h2Na xhat (x s) oStar s
  let Bmax : ℝ := max (Cβ * ‖tilde_z 0‖ * Real.exp (-muHalf * s))
    (Cγ * disturbanceSupNorm δ d (fun r ↦ η (sampleTime t r)) s)
  have hcomb : ‖x s - selectedEstimate h2Na xhat s‖ ≤ 5 * Bmax := by linarith
  refine hcomb.trans (le_of_eq ?_)
  rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 5)]
  congr 1 <;> ring

/-- **Theorem 2** (exact Eq. `(13)` form at `main-v1.tex:418` under equal observer initial states
`\hat{x}^o(0) = \hat{x}_0`): the selected estimate satisfies
`‖x(s) - \hat{x}(s)‖ ≤ max (β_x ‖x(0) - \hat{x}(0)‖ s) (γ_x ‖(δ, d, η ∘ sampleTime t)‖_{[0, s]})`
with `β_x ∈ \mathcal{KL}` and `γ_x ∈ \mathcal{K}_\infty` independent of `a`. -/
theorem thm_multi_observer {Nc Na : ℕ} (h2Na : 2 * Na < Nc)
    {A B C : Matrix (Fin Nc) (Fin Nc) ℝ} {ζ : Fin Nc → ℝ}
    {K L : ∀ o : ObserverIdx Nc Na, Matrix (Fin Nc) (observerSensorIdx o) ℝ}
    {Tmax ν μd μw : ℝ} (hT : 0 < Tmax) (hν : 0 < ν) (hμd : 0 < μd) (hμw : 0 < μw)
    {P1 P2 P3 : Matrix (ObserverIdx Nc Na × Fin Nc) (ObserverIdx Nc Na × Fin Nc) ℝ}
    (hP1 : P1.PosDef) (hP2 : P2.PosDef) (hP3 : P3.PosDef)
    (N : Fin 6 → Matrix (ObserverIdx Nc Na × Fin Nc) (ObserverIdx Nc Na × Fin Nc) ℝ)
    {u : ObserverIdx Nc Na × Fin Nc → ℝ} (hu : ∀ i, 0 < u i)
    (hζ : ∀ i, 0 < ζ i)
    (hlmi1 : (-lmiCombined1 (stackedMat A) (stackedMat B) (stackedMat C)
      (stackedEBar (ObserverIdx Nc Na) ζ) P1 P2 P3 (Matrix.diagonal u)
      (stackedCStar C) (stackedGain K) (stackedGain L) N ν μd μw Tmax).PosDef)
    (hlmi2 : (-lmiCombined2 (stackedMat A) (stackedMat B) (stackedMat C)
      (stackedEBar (ObserverIdx Nc Na) ζ) P1 P2 P3 (Matrix.diagonal u)
      (stackedCStar C) (stackedGain K) (stackedGain L) N ν μd μw Tmax).PosDef) :
    ∃ (βx : ℝ → ℝ → ℝ) (γx : ℝ → ℝ),
      ODE.IsClassKL βx ∧ ODE.IsClassKInf γx ∧
      ∀ {φ : EuclideanSpace ℝ (Fin Nc) → EuclideanSpace ℝ (Fin Nc)},
        IsIncrementalSectorBounded φ ζ →
        ∀ {Tmin : ℝ} {t : ℕ → ℝ}, IsBoundedSamplingSchedule t Tmin Tmax →
          ∀ {u_in d a η x : ℝ → EuclideanSpace ℝ (Fin Nc)}
            {xhat : ObserverIdx Nc Na → ℝ → EuclideanSpace ℝ (Fin Nc)}
            {xhat₀ : EuclideanSpace ℝ (Fin Nc)},
            (∀ o, xhat o 0 = xhat₀) →
            IsAttackBounded Nc Na a →
            ContinuousOn u_in (Ici 0) → ContinuousOn d (Ici 0) →
            IsLurePlantTrajectory A B C φ u_in d x →
            IsMultiObserverTrajectory A B C φ K L u_in (lureOutput C u_in d a η x) t xhat →
            let tilde_z : ℝ → EuclideanSpace ℝ (ObserverIdx Nc Na × Fin Nc) :=
              fun r ↦ stackVec (fun o ↦ x r - xhat o r)
            let δ : ℝ → EuclideanSpace ℝ (ObserverIdx Nc Na × Fin Nc) :=
              fun r ↦ tilde_z r - tilde_z (sampleTime t r)
            ∀ s : ℝ, 0 ≤ s →
              ‖x s - selectedEstimate h2Na xhat s‖ ≤
                max (βx ‖x 0 - selectedEstimate h2Na xhat 0‖ s)
                  (γx (disturbanceSupNorm δ d (fun r ↦ η (sampleTime t r)) s)) := by
  obtain ⟨βg, γg, hβg, hγg, hgen⟩ := thm_multi_observer_general h2Na hT hν hμd hμw hP1 hP2 hP3
    N hu hζ hlmi1 hlmi2
  let kCard : ℝ := Real.sqrt (Fintype.card (ObserverIdx Nc Na))
  have _ : Nonempty (ObserverIdx Nc Na) := nonempty_observerIdx
  have hk_pos : 0 < kCard := Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  refine ⟨fun r s ↦ βg (kCard * r) s, γg,
    hβg.comp_left (ODE.isClassK_mul_left hk_pos), hγg, ?_⟩
  intro φ hφ Tmin t ht u_in d a η x xhat xhat₀ hinit ha hu_cont hd_cont hx_traj hxhat_traj
    tilde_z δ s hs_nn
  have htz0 : ‖tilde_z 0‖ = kCard * ‖x 0 - selectedEstimate h2Na xhat 0‖ := by
    have heq : tilde_z 0 = stackVec (fun _ ↦ x 0 - xhat₀) := by
      ext ⟨o, i⟩
      simp [tilde_z, hinit o]
    rw [heq, norm_stackVec_const, selectedEstimate_zero_eq h2Na hinit]
  have hres := hgen hφ ht ha hu_cont hd_cont hx_traj hxhat_traj s hs_nn
  dsimp only [δ, tilde_z] at hres ⊢
  rwa [htz0] at hres

end Theorem2

end Papers.arxiv_2604_23217
