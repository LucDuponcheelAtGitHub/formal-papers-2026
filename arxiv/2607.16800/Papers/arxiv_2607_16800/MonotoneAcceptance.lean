module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Athanasios Hadjidimoulas, Tirthak Patel,
   Anastasios Kyrillidis, "Identity-Paired Progressive Depth Training: When Trainability
   Persists Beyond Expressibility", arXiv:2607.16800 (v2), https://arxiv.org/abs/2607.16800.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2607_16800.CircuitArchitecture

import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Monotone Acceptance Rule, Progressive Depth Trajectories, and Shot-Noise Robustness

Formalizes the exact depth-expansion acceptance rule, unconditional monotone non-increase of
produced single-entangler (SE) circuit energies across single and multi-stage progressive depth
training, the shot-noisy confidence-margin acceptance rule, and high-probability single-stage and
$K$-stage trajectory monotonicity guarantees from Section 4.2.1, Appendix A.4, and Appendix B.4 of
Hadjidimoulas, Patel, and Kyrillidis, *Identity-Paired Progressive Depth Training: When Trainability
Persists Beyond Expressibility* (`arXiv:2607.16800v2`).

## Main declarations

* `Papers.arxiv_2607_16800.acceptStep`, `Papers.arxiv_2607_16800.seEnergy_acceptStep_le`,
  `Papers.arxiv_2607_16800.seEnergy_acceptStep_lt_iff`,
  `Papers.arxiv_2607_16800.seEnergy_acceptStep_eq_of_gt`,
  `Papers.arxiv_2607_16800.progressiveDepthParams`,
  `Papers.arxiv_2607_16800.progressiveDepthRun`,
  `Papers.arxiv_2607_16800.antitone_progressiveDepthRun`,
  `Papers.arxiv_2607_16800.seEnergy_progressiveDepthParams_le_of_le`: exact acceptance, fallback
  energy preservation, unconditional non-increase, strict improvement, and multi-stage trajectories.
* `Papers.arxiv_2607_16800.noisyAcceptStep`,
  `Papers.arxiv_2607_16800.seEnergy_noisyAcceptStep_le_of_ci`,
  `Papers.arxiv_2607_16800.prob_seEnergy_noisyAcceptStep_le`,
  `Papers.arxiv_2607_16800.noisyProgressiveDepthParams`,
  `Papers.arxiv_2607_16800.prob_noisyProgressiveDepthParams_monotone`,
  `Papers.arxiv_2607_16800.prob_noisyProgressiveDepthParams_monotone_of_tot`,
  `Papers.arxiv_2607_16800.exists_twoQubit_noisyAcceptStep_strict_decrease`: confidence-margin
  noisy acceptance, good-event monotonicity, union bounds, and two-qubit Ising-CNOT witness.

## Source correspondence

Read against `IP-PDT_new.tex` (`arXiv:2607.16800v2`):
* Section 4.2.1 Theorem 4.9 & Appendix B.4: `acceptStep`,
  `acceptStep_eq_cand`, `acceptStep_eq_fallback`, `seEnergy_acceptStep_eq_of_le`,
  `seEnergy_acceptStep_eq_of_gt`, `seEnergy_acceptStep_eq_min`, `seEnergy_acceptStep_le`,
  `seEnergy_acceptStep_lt_iff`, `progressiveDepthParams`, `progressiveDepthRun`,
  `seEnergy_progressiveDepthParams_succ_le`, `antitone_progressiveDepthRun`,
  `seEnergy_progressiveDepthParams_le_of_le`.
* Appendix A.4 Proposition A.2 & Remark A.3 (, ,
  , , –,
  ): `noisyAcceptStep`, `noisyAcceptStep_zero_eq_acceptStep`,
  `seEnergy_noisyAcceptStep_le_of_ci`, `prob_seEnergy_noisyAcceptStep_le`,
  `noisyProgressiveDepthParams`, `noisyProgressiveDepthParams_zero_eq_progressiveDepthParams`,
  `prob_noisyProgressiveDepthParams_monotone`, `prob_noisyProgressiveDepthParams_monotone_of_tot`,
  `exists_twoQubit_noisyAcceptStep_strict_decrease`.

## Formalization Notes

None.
-/

@[expose] public section
open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2607_16800

/-! ### 1. Exact Acceptance Rule and Multi-Stage Progressive Depth Monotonicity -/

/-- Exact single-stage depth-expansion acceptance rule: returns
$\boldsymbol{\theta}_{\mathrm{cand}}$ when $E_{D+2}(\boldsymbol{\theta}_{\mathrm{cand}}) \le
E_D(\boldsymbol{\theta}_{\mathrm{prev}})$ and else $\iota_D(\boldsymbol{\theta}_{\mathrm{ref}},
\boldsymbol{\theta}_{\mathrm{prev}})$. -/
noncomputable def acceptStep {n D : ℕ} (H U_ent : NQuBitMatrix n) (θ_ref : LayerParams n)
    (θ_prev : Fin D → LayerParams n) (θ_cand : Fin (D + 2) → LayerParams n) :
    Fin (D + 2) → LayerParams n :=
  if seEnergy H U_ent (D + 2) θ_cand ≤ seEnergy H U_ent D θ_prev then θ_cand
  else identityEmbed θ_ref θ_prev

lemma acceptStep_def {n D : ℕ} (H U_ent : NQuBitMatrix n) (θ_ref : LayerParams n)
    (θ_prev : Fin D → LayerParams n) (θ_cand : Fin (D + 2) → LayerParams n) :
    acceptStep H U_ent θ_ref θ_prev θ_cand =
      if seEnergy H U_ent (D + 2) θ_cand ≤ seEnergy H U_ent D θ_prev then θ_cand
      else identityEmbed θ_ref θ_prev := rfl
lemma acceptStep_eq_cand {n D : ℕ} {H U_ent : NQuBitMatrix n} (θ_ref : LayerParams n)
    {θ_prev : Fin D → LayerParams n} {θ_cand : Fin (D + 2) → LayerParams n}
    (h : seEnergy H U_ent (D + 2) θ_cand ≤ seEnergy H U_ent D θ_prev) :
    acceptStep H U_ent θ_ref θ_prev θ_cand = θ_cand := by rw [acceptStep_def]; simp [h]
lemma acceptStep_eq_fallback {n D : ℕ} {H U_ent : NQuBitMatrix n} (θ_ref : LayerParams n)
    {θ_prev : Fin D → LayerParams n} {θ_cand : Fin (D + 2) → LayerParams n}
    (h : seEnergy H U_ent D θ_prev < seEnergy H U_ent (D + 2) θ_cand) :
    acceptStep H U_ent θ_ref θ_prev θ_cand = identityEmbed θ_ref θ_prev := by
  rw [acceptStep_def]; simp [not_le_of_gt h]

section SingleStage
variable {n D : ℕ} (H U_ent : NQuBitMatrix n)

theorem seEnergy_acceptStep_eq_of_le (θ_ref : LayerParams n) {θ_prev : Fin D → LayerParams n}
    {θ_cand : Fin (D + 2) → LayerParams n}
    (h : seEnergy H U_ent (D + 2) θ_cand ≤ seEnergy H U_ent D θ_prev) :
    seEnergy H U_ent (D + 2) (acceptStep H U_ent θ_ref θ_prev θ_cand) =
      seEnergy H U_ent (D + 2) θ_cand := by rw [acceptStep_eq_cand θ_ref h]

/-- For $D \ge 1$, when the candidate energy strictly exceeds the incumbent energy, the fallback
branch reproduces the exact depth-$D$ energy via identity-paired embedding. -/
theorem seEnergy_acceptStep_eq_of_gt (hD : 1 ≤ D) (θ_ref : LayerParams n)
    {θ_prev : Fin D → LayerParams n} {θ_cand : Fin (D + 2) → LayerParams n}
    (h : seEnergy H U_ent D θ_prev < seEnergy H U_ent (D + 2) θ_cand) :
    seEnergy H U_ent (D + 2) (acceptStep H U_ent θ_ref θ_prev θ_cand) =
      seEnergy H U_ent D θ_prev := by
  rw [acceptStep_eq_fallback θ_ref h, seEnergy_identityEmbed H U_ent hD]

/-- Exact minimum identity for the depth-$(D+2)$ energy produced by `acceptStep` for $D \ge 1$. -/
theorem seEnergy_acceptStep_eq_min (hD : 1 ≤ D) (θ_ref : LayerParams n)
    (θ_prev : Fin D → LayerParams n) (θ_cand : Fin (D + 2) → LayerParams n) :
    seEnergy H U_ent (D + 2) (acceptStep H U_ent θ_ref θ_prev θ_cand) =
      min (seEnergy H U_ent (D + 2) θ_cand) (seEnergy H U_ent D θ_prev) := by
  by_cases h : seEnergy H U_ent (D + 2) θ_cand ≤ seEnergy H U_ent D θ_prev
  · rw [seEnergy_acceptStep_eq_of_le H U_ent θ_ref h, min_eq_left h]
  · rw [seEnergy_acceptStep_eq_of_gt H U_ent hD θ_ref (lt_of_not_ge h),
      min_eq_right (lt_of_not_ge h).le]

/-- Unconditional monotone non-increase of produced single-entangler circuit energies across any
depth-$D$ to depth-$(D+2)$ stage ($D \ge 1$), without Hermiticity, unitarity, or landscape
assumptions. -/
theorem seEnergy_acceptStep_le (hD : 1 ≤ D) (θ_ref : LayerParams n)
    (θ_prev : Fin D → LayerParams n) (θ_cand : Fin (D + 2) → LayerParams n) :
    seEnergy H U_ent (D + 2) (acceptStep H U_ent θ_ref θ_prev θ_cand) ≤
      seEnergy H U_ent D θ_prev := by
  rw [seEnergy_acceptStep_eq_min H U_ent hD]; exact min_le_right _ _

/-- For $D \ge 1$, `acceptStep` strictly lowers the produced energy iff the candidate achieves
strictly lower energy than the incumbent. -/
@[simp] theorem seEnergy_acceptStep_lt_iff (hD : 1 ≤ D) (θ_ref : LayerParams n)
    (θ_prev : Fin D → LayerParams n) (θ_cand : Fin (D + 2) → LayerParams n) :
    seEnergy H U_ent (D + 2) (acceptStep H U_ent θ_ref θ_prev θ_cand) <
        seEnergy H U_ent D θ_prev ↔
      seEnergy H U_ent (D + 2) θ_cand < seEnergy H U_ent D θ_prev := by
  rw [seEnergy_acceptStep_eq_min H U_ent hD, min_lt_iff]; simp
end SingleStage

section ProgressiveTrajectory
variable {n D₀ : ℕ} (H U_ent : NQuBitMatrix n) (θ₀ : Fin D₀ → LayerParams n)
  (θ_ref : ℕ → LayerParams n)
  (cand : (k : ℕ) → (Fin (D₀ + 2 * k) → LayerParams n) → (Fin (D₀ + 2 * (k + 1)) → LayerParams n))

/-- Accepted parameter trajectory $\hat{\boldsymbol{\theta}}^{(D_k)} \in
(\mathbb{R}^{3n})^{D_0 + 2k}$ across stages $k \in \mathbb{N}$ with depths $D_k = D_0 + 2k$. -/
noncomputable def progressiveDepthParams : (k : ℕ) → Fin (D₀ + 2 * k) → LayerParams n
  | 0 => θ₀
  | k + 1 =>
      let prev := progressiveDepthParams k
      acceptStep H U_ent (θ_ref k) prev (cand k prev)

@[simp] lemma progressiveDepthParams_zero :
    progressiveDepthParams H U_ent θ₀ θ_ref cand 0 = θ₀ := rfl
@[simp] lemma progressiveDepthParams_succ (k : ℕ) :
    progressiveDepthParams H U_ent θ₀ θ_ref cand (k + 1) =
      acceptStep H U_ent (θ_ref k) (progressiveDepthParams H U_ent θ₀ θ_ref cand k)
        (cand k (progressiveDepthParams H U_ent θ₀ θ_ref cand k)) := rfl

/-- Produced energy trajectory $k \mapsto E_{D_0 + 2k}(\hat{\boldsymbol{\theta}}^{(D_k)})$ along a
multi-stage progressive depth run starting from depth $D_0$. -/
noncomputable def progressiveDepthRun (k : ℕ) : ℝ :=
  seEnergy H U_ent (D₀ + 2 * k) (progressiveDepthParams H U_ent θ₀ θ_ref cand k)

lemma progressiveDepthRun_def (k : ℕ) : progressiveDepthRun H U_ent θ₀ θ_ref cand k =
    seEnergy H U_ent (D₀ + 2 * k) (progressiveDepthParams H U_ent θ₀ θ_ref cand k) := rfl
@[simp] lemma progressiveDepthRun_zero :
    progressiveDepthRun H U_ent θ₀ θ_ref cand 0 = seEnergy H U_ent D₀ θ₀ := rfl

/-- Stage-to-stage energy non-increase along any progressive depth run with $D_0 \ge 1$. -/
theorem seEnergy_progressiveDepthParams_succ_le (hD₀ : 1 ≤ D₀) (k : ℕ) :
    seEnergy H U_ent (D₀ + 2 * (k + 1)) (progressiveDepthParams H U_ent θ₀ θ_ref cand (k + 1)) ≤
      seEnergy H U_ent (D₀ + 2 * k) (progressiveDepthParams H U_ent θ₀ θ_ref cand k) := by
  rw [progressiveDepthParams_succ]
  exact seEnergy_acceptStep_le H U_ent (by omega : 1 ≤ D₀ + 2 * k) (θ_ref k) _ _

/-- For $D_0 \ge 1$, `progressiveDepthRun` is antitone on $\mathbb{N}$. -/
theorem antitone_progressiveDepthRun (hD₀ : 1 ≤ D₀) :
    Antitone (progressiveDepthRun H U_ent θ₀ θ_ref cand) :=
  antitone_nat_of_succ_le (seEnergy_progressiveDepthParams_succ_le H U_ent θ₀ θ_ref cand hD₀)

/-- Transitive monotone non-increase across stages $k_1 \le k_2$ of a run with $D_0 \ge 1$. -/
theorem seEnergy_progressiveDepthParams_le_of_le (hD₀ : 1 ≤ D₀) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    seEnergy H U_ent (D₀ + 2 * k₂) (progressiveDepthParams H U_ent θ₀ θ_ref cand k₂) ≤
      seEnergy H U_ent (D₀ + 2 * k₁) (progressiveDepthParams H U_ent θ₀ θ_ref cand k₁) :=
  antitone_progressiveDepthRun H U_ent θ₀ θ_ref cand hD₀ hk
end ProgressiveTrajectory

/-! ### 2. Shot-Noisy Acceptance Rule and Deterministic Good-Event Monotonicity -/

section NoisySingleStage
variable {n D : ℕ} (θ_ref : LayerParams n) (θ_prev : Fin D → LayerParams n)
  (θ_cand : Fin (D + 2) → LayerParams n)

/-- Shot-noisy depth-expansion acceptance rule with half-width $\varepsilon_{\mathrm{CI}}$:
accepts $\boldsymbol{\theta}_{\mathrm{cand}}$ when $\hat{E}_{\mathrm{cand}} \le
\hat{E}_{\mathrm{prev}} - 2\varepsilon_{\mathrm{CI}}$ and else falls back to
$\iota_D(\boldsymbol{\theta}_{\mathrm{ref}}, \boldsymbol{\theta}_{\mathrm{prev}})$. -/
noncomputable def noisyAcceptStep (E_hat_prev E_hat_cand ε_CI : ℝ) : Fin (D + 2) → LayerParams n :=
  if E_hat_cand ≤ E_hat_prev - 2 * ε_CI then θ_cand else identityEmbed θ_ref θ_prev

lemma noisyAcceptStep_def (E_hat_prev E_hat_cand ε_CI : ℝ) :
    noisyAcceptStep θ_ref θ_prev θ_cand E_hat_prev E_hat_cand ε_CI =
      if E_hat_cand ≤ E_hat_prev - 2 * ε_CI then θ_cand else identityEmbed θ_ref θ_prev := rfl
lemma noisyAcceptStep_eq_cand {E_hat_prev E_hat_cand ε_CI : ℝ}
    (h : E_hat_cand ≤ E_hat_prev - 2 * ε_CI) :
    noisyAcceptStep θ_ref θ_prev θ_cand E_hat_prev E_hat_cand ε_CI = θ_cand := by
  rw [noisyAcceptStep_def]; simp [h]
lemma noisyAcceptStep_eq_fallback {E_hat_prev E_hat_cand ε_CI : ℝ}
    (h : E_hat_prev - 2 * ε_CI < E_hat_cand) :
    noisyAcceptStep θ_ref θ_prev θ_cand E_hat_prev E_hat_cand ε_CI =
      identityEmbed θ_ref θ_prev := by rw [noisyAcceptStep_def]; simp [not_le_of_gt h]
end NoisySingleStage

/-- At $\varepsilon_{\mathrm{CI}} = 0$ with exact energy evaluations, `noisyAcceptStep` coincides
identically with `acceptStep`. -/
@[simp] theorem noisyAcceptStep_zero_eq_acceptStep {n D : ℕ} (H U_ent : NQuBitMatrix n)
    (θ_ref : LayerParams n) (θ_prev : Fin D → LayerParams n)
    (θ_cand : Fin (D + 2) → LayerParams n) :
    noisyAcceptStep θ_ref θ_prev θ_cand
        (seEnergy H U_ent D θ_prev) (seEnergy H U_ent (D + 2) θ_cand) 0 =
      acceptStep H U_ent θ_ref θ_prev θ_cand := by
  rw [noisyAcceptStep_def, acceptStep_def, mul_zero, sub_zero]

/-- Deterministic good-event monotonicity under shot noise: for $D \ge 1$, whenever both energy
estimates lie within $\varepsilon_{\mathrm{CI}}$ of their true values, `noisyAcceptStep` produces
true energy at most $E_D(\boldsymbol{\theta}_{\mathrm{prev}})$. -/
theorem seEnergy_noisyAcceptStep_le_of_ci {n D : ℕ} (H U_ent : NQuBitMatrix n) (hD : 1 ≤ D)
    (θ_ref : LayerParams n) {θ_prev : Fin D → LayerParams n}
    {θ_cand : Fin (D + 2) → LayerParams n} {E_hat_prev E_hat_cand ε_CI : ℝ}
    (hPrev : |E_hat_prev - seEnergy H U_ent D θ_prev| ≤ ε_CI)
    (hCand : |E_hat_cand - seEnergy H U_ent (D + 2) θ_cand| ≤ ε_CI) :
    seEnergy H U_ent (D + 2) (noisyAcceptStep θ_ref θ_prev θ_cand E_hat_prev E_hat_cand ε_CI) ≤
      seEnergy H U_ent D θ_prev := by
  by_cases hAcc : E_hat_cand ≤ E_hat_prev - 2 * ε_CI
  · rw [noisyAcceptStep_eq_cand θ_ref θ_prev θ_cand hAcc]
    calc
      seEnergy H U_ent (D + 2) θ_cand
        ≤ E_hat_cand + ε_CI := by linarith [(abs_sub_le_iff.mp hCand).2]
      _ ≤ (E_hat_prev - 2 * ε_CI) + ε_CI := by linarith [hAcc]
      _ = E_hat_prev - ε_CI := by ring
      _ ≤ (seEnergy H U_ent D θ_prev + ε_CI) - ε_CI := by linarith [(abs_sub_le_iff.mp hPrev).1]
      _ = seEnergy H U_ent D θ_prev := by ring
  · rw [noisyAcceptStep_eq_fallback θ_ref θ_prev θ_cand (lt_of_not_ge hAcc),
      seEnergy_identityEmbed H U_ent hD]

/-! ### 3. High-Probability Single-Stage and $K$-Stage Trajectory Union Bounds -/

private lemma measurableSet_abs_sub_le {Ω : Type*} [MeasurableSpace Ω] {f g : Ω → ℝ}
    (hf : Measurable f) (hg : Measurable g) (ε : ℝ) : MeasurableSet {ω | |f ω - g ω| ≤ ε} :=
  measurableSet_le (continuous_abs.measurable.comp (hf.sub hg)) measurable_const

private lemma measureReal_compl_inter_ci_le {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure ℙ]
    {A₁ A₂ : Set Ω} (hA₁ : MeasurableSet A₁) (hA₂ : MeasurableSet A₂)
    {δ : ℝ} (h₁ : 1 - δ ≤ ℙ.real A₁) (h₂ : 1 - δ ≤ ℙ.real A₂) : ℙ.real (A₁ ∩ A₂)ᶜ ≤ 2 * δ := by
  have hc₁ : ℙ.real A₁ᶜ ≤ δ := by linarith [MeasureTheory.probReal_compl_eq_one_sub (μ := ℙ) hA₁]
  have hc₂ : ℙ.real A₂ᶜ ≤ δ := by linarith [MeasureTheory.probReal_compl_eq_one_sub (μ := ℙ) hA₂]
  rw [Set.compl_inter]; linarith [MeasureTheory.measureReal_union_le (μ := ℙ) A₁ᶜ A₂ᶜ]

/-- High-probability single-stage monotonicity under shot noise: on $(\Omega, \mathbb{P})$, if
measurable estimators $\hat{E}_{\mathrm{prev}}, \hat{E}_{\mathrm{cand}}$ satisfy
$\varepsilon_{\mathrm{CI}}$ confidence intervals with probability $\ge 1 - \delta_{\mathrm{CI}}$,
then for $D \ge 1$ `noisyAcceptStep` produces energy $\le E_D(\boldsymbol{\theta}_{\mathrm{prev}})$
with probability $\ge 1 - 2\delta_{\mathrm{CI}}$. -/
theorem prob_seEnergy_noisyAcceptStep_le {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure ℙ]
    {n D : ℕ} (H U_ent : NQuBitMatrix n) (hD : 1 ≤ D) (θ_ref : LayerParams n)
    (θ_prev : Fin D → LayerParams n) (θ_cand : Fin (D + 2) → LayerParams n)
    {E_hat_prev E_hat_cand : Ω → ℝ} (hMeas_prev : Measurable E_hat_prev)
    (hMeas_cand : Measurable E_hat_cand) {ε_CI δ_CI : ℝ}
    (hCI_prev : 1 - δ_CI ≤ ℙ.real {ω | |E_hat_prev ω - seEnergy H U_ent D θ_prev| ≤ ε_CI})
    (hCI_cand : 1 - δ_CI ≤ ℙ.real {ω | |E_hat_cand ω - seEnergy H U_ent (D + 2) θ_cand| ≤ ε_CI}) :
    1 - 2 * δ_CI ≤ ℙ.real {ω | seEnergy H U_ent (D + 2)
      (noisyAcceptStep θ_ref θ_prev θ_cand (E_hat_prev ω) (E_hat_cand ω) ε_CI) ≤
      seEnergy H U_ent D θ_prev} := by
  let A₁ : Set Ω := {ω | |E_hat_prev ω - seEnergy H U_ent D θ_prev| ≤ ε_CI}
  let A₂ : Set Ω := {ω | |E_hat_cand ω - seEnergy H U_ent (D + 2) θ_cand| ≤ ε_CI}
  have hA₁ : MeasurableSet A₁ := measurableSet_abs_sub_le hMeas_prev measurable_const ε_CI
  have hA₂ : MeasurableSet A₂ := measurableSet_abs_sub_le hMeas_cand measurable_const ε_CI
  have hGood : 1 - 2 * δ_CI ≤ ℙ.real (A₁ ∩ A₂) := by
    linarith [measureReal_compl_inter_ci_le ℙ hA₁ hA₂ hCI_prev hCI_cand,
      MeasureTheory.probReal_compl_eq_one_sub (μ := ℙ) (hA₁.inter hA₂)]
  exact hGood.trans (MeasureTheory.measureReal_mono fun _ ⟨h₁, h₂⟩ ↦
    seEnergy_noisyAcceptStep_le_of_ci H U_ent hD θ_ref h₁ h₂)

private lemma mono_on_le_of_step {K : ℕ} {e : ℕ → ℝ}
    (hstep : ∀ k : Fin K, e ((k : ℕ) + 1) ≤ e k) :
    ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → k₂ ≤ K → e k₂ ≤ e k₁
  | _, 0, hk₁, _ => by obtain rfl : _ = 0 := Nat.eq_zero_of_le_zero hk₁; exact le_rfl
  | k₁, m + 1, hk₁, hmK => by
    rcases Nat.of_le_succ hk₁ with hle | rfl
    · exact (hstep ⟨m, Nat.lt_of_succ_le hmK⟩).trans (mono_on_le_of_step hstep hle (by omega))
    · exact le_rfl

section NoisyTrajectory
variable {Ω : Type*} {n D₀ : ℕ} (θ₀ : Fin D₀ → LayerParams n) (θ_ref : ℕ → LayerParams n)
  (cand : (k : ℕ) → (Fin (D₀ + 2 * k) → LayerParams n) → (Fin (D₀ + 2 * (k + 1)) → LayerParams n))

/-- Stochastic multi-stage progressive depth parameter trajectory on sample space $\Omega$, updated
at each stage $k$ via `noisyAcceptStep` using $(\hat{E}_{\mathrm{prev}, k},
\hat{E}_{\mathrm{cand}, k})$. -/
noncomputable def noisyProgressiveDepthParams (E_hat_prev E_hat_cand : ℕ → Ω → ℝ) (ε_CI : ℝ)
    (ω : Ω) : (k : ℕ) → Fin (D₀ + 2 * k) → LayerParams n
  | 0 => θ₀
  | k + 1 =>
      let prev := noisyProgressiveDepthParams E_hat_prev E_hat_cand ε_CI ω k
      noisyAcceptStep (θ_ref k) prev (cand k prev) (E_hat_prev k ω) (E_hat_cand k ω) ε_CI

@[simp] lemma noisyProgressiveDepthParams_zero (E_hat_prev E_hat_cand : ℕ → Ω → ℝ) (ε_CI : ℝ)
    (ω : Ω) : noisyProgressiveDepthParams θ₀ θ_ref cand E_hat_prev E_hat_cand ε_CI ω 0 = θ₀ := rfl
@[simp] lemma noisyProgressiveDepthParams_succ (E_hat_prev E_hat_cand : ℕ → Ω → ℝ) (ε_CI : ℝ)
    (ω : Ω) (k : ℕ) :
    noisyProgressiveDepthParams θ₀ θ_ref cand E_hat_prev E_hat_cand ε_CI ω (k + 1) =
      noisyAcceptStep (θ_ref k)
        (noisyProgressiveDepthParams θ₀ θ_ref cand E_hat_prev E_hat_cand ε_CI ω k)
        (cand k (noisyProgressiveDepthParams θ₀ θ_ref cand E_hat_prev E_hat_cand ε_CI ω k))
        (E_hat_prev k ω) (E_hat_cand k ω) ε_CI := rfl

/-- At $\varepsilon_{\mathrm{CI}} = 0$ with exact noiseless energy evaluations at every stage,
`noisyProgressiveDepthParams` reduces identically to `progressiveDepthParams`. -/
theorem noisyProgressiveDepthParams_zero_eq_progressiveDepthParams (H U_ent : NQuBitMatrix n)
    (ω : Ω) (k : ℕ) :
    noisyProgressiveDepthParams θ₀ θ_ref cand
      (fun j _ ↦ seEnergy H U_ent (D₀ + 2 * j) (progressiveDepthParams H U_ent θ₀ θ_ref cand j))
      (fun j _ ↦ seEnergy H U_ent (D₀ + 2 * (j + 1))
        (cand j (progressiveDepthParams H U_ent θ₀ θ_ref cand j))) 0 ω k =
      progressiveDepthParams H U_ent θ₀ θ_ref cand k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [noisyProgressiveDepthParams_succ, ih, progressiveDepthParams_succ]
    exact noisyAcceptStep_zero_eq_acceptStep H U_ent (θ_ref k) _ _

private lemma measurable_comp_noisyProgressiveDepthParams {β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] {E_hat_prev E_hat_cand : ℕ → Ω → ℝ} (ε_CI : ℝ) {K : ℕ}
    (hMeas_prev : ∀ j : Fin K, Measurable (E_hat_prev j))
    (hMeas_cand : ∀ j : Fin K, Measurable (E_hat_cand j)) :
    ∀ {m : ℕ}, m ≤ K → ∀ (g : (Fin (D₀ + 2 * m) → LayerParams n) → β),
      Measurable (fun ω ↦
        g (noisyProgressiveDepthParams θ₀ θ_ref cand E_hat_prev E_hat_cand ε_CI ω m))
  | 0, _, _ => by simpa only [noisyProgressiveDepthParams_zero] using measurable_const
  | m + 1, hm, g => by
    classical
    have hm_lt : m < K := Nat.lt_of_succ_le hm
    have hS : MeasurableSet {ω | E_hat_cand m ω ≤ E_hat_prev m ω - 2 * ε_CI} :=
      measurableSet_le (hMeas_cand ⟨m, hm_lt⟩) ((hMeas_prev ⟨m, hm_lt⟩).sub measurable_const)
    simpa only [noisyProgressiveDepthParams_succ, noisyAcceptStep_def, apply_ite g] using
      Measurable.ite hS
        (measurable_comp_noisyProgressiveDepthParams ε_CI hMeas_prev hMeas_cand hm_lt.le
          fun prev ↦ g (cand m prev))
        (measurable_comp_noisyProgressiveDepthParams ε_CI hMeas_prev hMeas_cand hm_lt.le
          fun prev ↦ g (identityEmbed (θ_ref m) prev))

/-- $K$-stage trajectory union bound under shot noise: over a $K$-stage run with $D_0 \ge 1$ whose
measurable stage-$k$ estimators are individually accurate to $\varepsilon_{\mathrm{CI}}$ with
probability at least $1 - \delta_{\mathrm{CI}}$, the true energy sequence is non-increasing across
all $k \in \mathrm{Fin}\,K$ with probability at least $1 - 2 K \delta_{\mathrm{CI}}$. -/
theorem prob_noisyProgressiveDepthParams_monotone [MeasurableSpace Ω]
    (ℙ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure ℙ]
    (H U_ent : NQuBitMatrix n) (hD₀ : 1 ≤ D₀) (K : ℕ)
    {E_hat_prev E_hat_cand : ℕ → Ω → ℝ} {ε_CI δ_CI : ℝ}
    (hMeas_prev : ∀ k : Fin K, Measurable (E_hat_prev k))
    (hMeas_cand : ∀ k : Fin K, Measurable (E_hat_cand k))
    (hCI_prev : ∀ k : Fin K, 1 - δ_CI ≤ ℙ.real {ω | |E_hat_prev k ω - seEnergy H U_ent (D₀ + 2 * k)
      (noisyProgressiveDepthParams θ₀ θ_ref cand E_hat_prev E_hat_cand ε_CI ω k)| ≤ ε_CI})
    (hCI_cand : ∀ k : Fin K, 1 - δ_CI ≤ ℙ.real {ω | |E_hat_cand k ω - seEnergy H U_ent
      (D₀ + 2 * ((k : ℕ) + 1))
      (cand k (noisyProgressiveDepthParams θ₀ θ_ref cand E_hat_prev E_hat_cand ε_CI ω k))| ≤
        ε_CI}) :
    1 - 2 * (K : ℝ) * δ_CI ≤ ℙ.real {ω | ∀ k : Fin K,
      seEnergy H U_ent (D₀ + 2 * ((k : ℕ) + 1))
        (noisyProgressiveDepthParams θ₀ θ_ref cand E_hat_prev E_hat_cand ε_CI ω ((k : ℕ) + 1)) ≤
      seEnergy H U_ent (D₀ + 2 * k)
        (noisyProgressiveDepthParams θ₀ θ_ref cand E_hat_prev E_hat_cand ε_CI ω k)} := by
  let p := noisyProgressiveDepthParams θ₀ θ_ref cand E_hat_prev E_hat_cand ε_CI
  let A₁ (k : Fin K) := {ω | |E_hat_prev k ω - seEnergy H U_ent (D₀ + 2 * k) (p ω k)| ≤ ε_CI}
  let A₂ (k : Fin K) := {ω | |E_hat_cand k ω - seEnergy H U_ent (D₀ + 2 * ((k : ℕ) + 1))
    (cand k (p ω k))| ≤ ε_CI}
  have hA₁ (k : Fin K) : MeasurableSet (A₁ k) := measurableSet_abs_sub_le (hMeas_prev k)
    (measurable_comp_noisyProgressiveDepthParams θ₀ θ_ref cand ε_CI hMeas_prev hMeas_cand
      k.isLt.le _) ε_CI
  have hA₂ (k : Fin K) : MeasurableSet (A₂ k) := measurableSet_abs_sub_le (hMeas_cand k)
    (measurable_comp_noisyProgressiveDepthParams θ₀ θ_ref cand ε_CI hMeas_prev hMeas_cand
      k.isLt.le fun prev ↦ seEnergy H U_ent (D₀ + 2 * ((k : ℕ) + 1)) (cand k prev)) ε_CI
  let G : Set Ω := ⋂ k : Fin K, (A₁ k ∩ A₂ k)
  have hGc_le : ℙ.real Gᶜ ≤ 2 * (K : ℝ) * δ_CI := by
    rw [show Gᶜ = ⋃ k : Fin K, (A₁ k ∩ A₂ k)ᶜ from Set.compl_iInter _]
    refine (MeasureTheory.measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum fun k _ ↦
      measureReal_compl_inter_ci_le ℙ (hA₁ k) (hA₂ k) (hCI_prev k) (hCI_cand k)).trans_eq ?_)
    simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hG_prob : 1 - 2 * (K : ℝ) * δ_CI ≤ ℙ.real G := by
    linarith [MeasureTheory.probReal_compl_eq_one_sub (μ := ℙ)
      (MeasurableSet.iInter fun k ↦ (hA₁ k).inter (hA₂ k))]
  refine hG_prob.trans (MeasureTheory.measureReal_mono fun ω hω k ↦ ?_)
  obtain ⟨hω₁, hω₂⟩ := Set.mem_iInter.mp hω k
  rw [noisyProgressiveDepthParams_succ]
  exact seEnergy_noisyAcceptStep_le_of_ci H U_ent (by omega : 1 ≤ D₀ + 2 * (k : ℕ)) (θ_ref k)
    hω₁ hω₂

/-- Total failure-budget $K$-stage monotonicity guarantee: for $K \ge 1$ and $D_0 \ge 1$, setting
$\delta_{\mathrm{CI}} \le \delta_{\mathrm{tot}} / (2K)$ certifies that the produced energy sequence
is non-increasing across $0 \le k_1 \le k_2 \le K$ with probability $\ge 1 - \delta_{\mathrm{tot}}$.
-/
theorem prob_noisyProgressiveDepthParams_monotone_of_tot [MeasurableSpace Ω]
    (ℙ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure ℙ]
    (H U_ent : NQuBitMatrix n) (hD₀ : 1 ≤ D₀) {K : ℕ} (hK : 1 ≤ K)
    {E_hat_prev E_hat_cand : ℕ → Ω → ℝ} {ε_CI δ_CI δ_tot : ℝ} (hδ : δ_CI ≤ δ_tot / (2 * (K : ℝ)))
    (hMeas_prev : ∀ k : Fin K, Measurable (E_hat_prev k))
    (hMeas_cand : ∀ k : Fin K, Measurable (E_hat_cand k))
    (hCI_prev : ∀ k : Fin K, 1 - δ_CI ≤ ℙ.real {ω | |E_hat_prev k ω - seEnergy H U_ent (D₀ + 2 * k)
      (noisyProgressiveDepthParams θ₀ θ_ref cand E_hat_prev E_hat_cand ε_CI ω k)| ≤ ε_CI})
    (hCI_cand : ∀ k : Fin K, 1 - δ_CI ≤ ℙ.real {ω | |E_hat_cand k ω - seEnergy H U_ent
      (D₀ + 2 * ((k : ℕ) + 1))
      (cand k (noisyProgressiveDepthParams θ₀ θ_ref cand E_hat_prev E_hat_cand ε_CI ω k))| ≤
        ε_CI}) :
    1 - δ_tot ≤ ℙ.real {ω | ∀ ⦃k₁ k₂ : ℕ⦄, k₁ ≤ k₂ → k₂ ≤ K →
      seEnergy H U_ent (D₀ + 2 * k₂)
        (noisyProgressiveDepthParams θ₀ θ_ref cand E_hat_prev E_hat_cand ε_CI ω k₂) ≤
      seEnergy H U_ent (D₀ + 2 * k₁)
        (noisyProgressiveDepthParams θ₀ θ_ref cand E_hat_prev E_hat_cand ε_CI ω k₁)} := by
  have h2K_pos : (0 : ℝ) < 2 * (K : ℝ) := by
    linarith [show (1 : ℝ) ≤ (K : ℝ) from Nat.one_le_cast.mpr hK]
  have h2Kδ : 2 * (K : ℝ) * δ_CI ≤ δ_tot := (le_div_iff₀' h2K_pos).mp hδ
  have hStep := prob_noisyProgressiveDepthParams_monotone θ₀ θ_ref cand ℙ H U_ent hD₀ K
    hMeas_prev hMeas_cand hCI_prev hCI_cand
  refine (by linarith : 1 - δ_tot ≤ 1 - 2 * (K : ℝ) * δ_CI).trans
    (hStep.trans (MeasureTheory.measureReal_mono fun ω hω _ _ hk₁₂ hk₂K ↦
      mono_on_le_of_step (e := fun m ↦ seEnergy H U_ent (D₀ + 2 * m)
        (noisyProgressiveDepthParams θ₀ θ_ref cand E_hat_prev E_hat_cand ε_CI ω m)) hω hk₁₂ hk₂K))
end NoisyTrajectory

/-! ### 4. Concrete Two-Qubit Quantum Witness with Stochastic Shot-Noise Estimators -/

/-- Two-qubit Ising interaction Hamiltonian $\mathbf{Z} \otimes \mathbf{Z} \in
\mathrm{Mat}_{4 \times 4}(\mathbb{C})$. -/
noncomputable def twoQubitIsingZ : NQuBitMatrix 2 := tensorProdMat (fun _ : Fin 2 ↦ pauliZ)
lemma twoQubitIsingZ_def : twoQubitIsingZ = tensorProdMat (fun _ : Fin 2 ↦ pauliZ) := rfl

/-- The two-qubit Ising Hamiltonian $\mathbf{Z} \otimes \mathbf{Z}$ is Hermitian. -/
lemma twoQubitIsingZ_isHermitian : twoQubitIsingZ.IsHermitian := by
  change twoQubitIsingZ.conjTranspose = twoQubitIsingZ
  rw [twoQubitIsingZ_def, tensorProdMat_conjTranspose]; simp only [pauliZ_conjTranspose]

private def twoQubitCnotPerm : Equiv.Perm (Fin 2 → Fin 2) :=
  Equiv.swap (![1, 0] : Fin 2 → Fin 2) (![1, 1] : Fin 2 → Fin 2)
private noncomputable def witnessEntangler : NQuBitMatrix 2 := permMatrix twoQubitCnotPerm
private noncomputable def witnessFlipLayer : LayerParams 2 :=
  fun q ↦ if q = 0 then ![Real.pi, 0, 0] else 0

private lemma witnessEntangler_ne_one : witnessEntangler ≠ 1 := fun h ↦ by
  have hval : witnessEntangler ![1, 1] ![1, 0] = (1 : NQuBitMatrix 2) ![1, 1] ![1, 0] := by rw [h]
  have hne : (![1, 1] : Fin 2 → Fin 2) ≠ ![1, 0] := fun hc ↦ by
    have := congr_fun hc 1; norm_num at this
  rw [witnessEntangler, permMatrix_apply, twoQubitCnotPerm, Equiv.swap_apply_left,
    Matrix.one_apply] at hval; simp [hne] at hval

private lemma twoQubit_basis_eq_single (b₀ : Fin 2) :
    tensorProdState ![EuclideanSpace.single b₀ (1 : ℂ), EuclideanSpace.single 0 (1 : ℂ)] =
      EuclideanSpace.single (![b₀, 0] : Fin 2 → Fin 2) (1 : ℂ) := by
  ext x; rw [tensorProdState_apply, Fin.prod_univ_two]
  by_cases hx0 : x 0 = b₀
  · by_cases hx1 : x 1 = 0
    · simp [show x = ![b₀, 0] by ext i; fin_cases i <;> simp [hx0, hx1]]
    · simp [hx0, hx1, show x ≠ ![b₀, 0] from fun hc ↦ hx1 (by simpa using congr_fun hc 1)]
  · simp [hx0, show x ≠ ![b₀, 0] from fun hc ↦ hx0 (by simpa using congr_fun hc 0)]

private lemma ketZero_two_eq_single :
    ketZero 2 = EuclideanSpace.single (![0, 0] : Fin 2 → Fin 2) (1 : ℂ) := by
  rw [ketZero_eq_tensorProdState, show (fun _ : Fin 2 ↦ EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) =
    ![EuclideanSpace.single 0 1, EuclideanSpace.single 0 1] by ext q i; fin_cases q <;> rfl,
    twoQubit_basis_eq_single]

private lemma applyMat_witnessEntangler_ketZero :
    applyMat witnessEntangler (ketZero 2) = ketZero 2 := by
  have hz : (![0, 0] : Fin 2 → Fin 2) = 0 := by ext i; fin_cases i <;> rfl
  have hfix : twoQubitCnotPerm⁻¹ (0 : Fin 2 → Fin 2) = 0 := by
    rw [twoQubitCnotPerm, Equiv.swap_inv, Equiv.swap_apply_of_ne_of_ne] <;>
      (intro hc; have := congr_fun hc 0; norm_num at this)
  ext x; rw [witnessEntangler, applyMat_permMatrix_apply, ketZero_two_eq_single, hz]
  have hiff : (twoQubitCnotPerm⁻¹ x = 0) ↔ (x = 0) :=
    ⟨fun h ↦ twoQubitCnotPerm⁻¹.injective (h.trans hfix.symm), fun h ↦ h ▸ hfix⟩
  rw [PiLp.ofLp_single, Pi.single_apply, Pi.single_apply, if_congr hiff rfl rfl]

private lemma vqeStateEnergy_twoQubitIsingZ_single (b₀ : Fin 2) :
    vqeStateEnergy twoQubitIsingZ (EuclideanSpace.single (![b₀, 0] : Fin 2 → Fin 2) (1 : ℂ)) =
      if b₀ = 0 then 1 else -1 := by
  rw [vqeStateEnergy_def, QuantumInformation.expectationValue_apply,
    EuclideanSpace.inner_single_left]
  simp only [map_one, one_mul, Matrix.toLpLin_apply, PiLp.ofLp_single, Matrix.mulVec_single,
    twoQubitIsingZ_def]; fin_cases b₀ <;> simp [Fin.prod_univ_two]

private lemma seEnergy_twoQubit_prev :
    seEnergy twoQubitIsingZ witnessEntangler 1 (0 : Fin 1 → LayerParams 2) = 1 := by
  rw [seEnergy_def, seCircuit_one, Pi.zero_apply, rotFwdLayer_zero, mul_one, vqeEnergy_def,
    applyMat_witnessEntangler_ketZero, ketZero_two_eq_single, vqeStateEnergy_twoQubitIsingZ_single]
  rfl

private lemma seEnergy_twoQubit_cand :
    seEnergy twoQubitIsingZ witnessEntangler 3
      (appendTwoLayers (0 : Fin 1 → LayerParams 2) 0 witnessFlipLayer) = -1 := by
  rw [seEnergy_def, seCircuit_add_two_of_pos witnessEntangler le_rfl]
  simp only [appendTwoLayers_last, appendTwoLayers_castSucc_last, appendTwoLayers_castSucc_castSucc,
    seLayer_zero, mul_one, seCircuit_one, Pi.zero_apply, rotFwdLayer_zero]
  rw [show seLayer 2 witnessFlipLayer = rotFwdLayer witnessFlipLayer by rw [seLayer_def]; simp,
    vqeEnergy_def, applyMat_mul, applyMat_witnessEntangler_ketZero,
    ketZero_eq_tensorProdState, rotFwdLayer_def, applyMat_tensorProdMat_tensorProdState]
  have hvec : (fun q : Fin 2 ↦ Matrix.toEuclideanLin (rotFwd (witnessFlipLayer q))
        (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))) =
      ![EuclideanSpace.single 1 1, EuclideanSpace.single 0 1] := by
    ext q i; simp only [Matrix.toLpLin_apply, PiLp.ofLp_single, Matrix.mulVec_single]
    fin_cases q <;> fin_cases i <;> simp [witnessFlipLayer, rotFwd_def]
  rw [hvec, twoQubit_basis_eq_single, vqeStateEnergy_twoQubitIsingZ_single]; rfl

private noncomputable def witnessProbMeasure : MeasureTheory.Measure Bool :=
  ENNReal.ofReal (3 / 4) • MeasureTheory.Measure.dirac true +
    ENNReal.ofReal (1 / 4) • MeasureTheory.Measure.dirac false

private lemma isProbabilityMeasure_witnessProbMeasure :
    MeasureTheory.IsProbabilityMeasure witnessProbMeasure := by
  refine ⟨?_⟩; rw [witnessProbMeasure, add_apply, smul_apply, smul_apply,
    MeasureTheory.Measure.dirac_apply' _ MeasurableSet.univ,
    MeasureTheory.Measure.dirac_apply' _ MeasurableSet.univ]
  simp only [Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num

private lemma three_quarters_le_witnessProbMeasure_real {S : Set Bool} (hS : true ∈ S) :
    (3 / 4 : ℝ) ≤ witnessProbMeasure.real S := by
  refine (le_of_eq ?_).trans (MeasureTheory.measureReal_mono (μ := witnessProbMeasure)
    (Set.singleton_subset_iff.mpr hS)
    (by have := isProbabilityMeasure_witnessProbMeasure; finiteness))
  have hm : MeasurableSet ({true} : Set Bool) := MeasurableSet.of_discrete
  rw [MeasureTheory.Measure.real, witnessProbMeasure, add_apply, smul_apply, smul_apply,
    MeasureTheory.Measure.dirac_apply' _ hm, MeasureTheory.Measure.dirac_apply' _ hm]
  simp only [Set.mem_singleton_iff, Bool.false_eq_true, not_false_eq_true, Set.indicator_of_mem,
    Set.indicator_of_notMem, Pi.one_apply, smul_eq_mul, mul_one, mul_zero, add_zero]
  exact (ENNReal.toReal_ofReal (by norm_num)).symm

/-- Concrete two-qubit witness for `prob_seEnergy_noisyAcceptStep_le`: on $n = 2$ qubits with
$\mathbf{Z} \otimes \mathbf{Z}$, a nontrivial CNOT entangler $\mathbf{U}_{\mathrm{ent}} \in
\mathrm{U}(4)$, and $(\mathrm{Bool}, \mathbb{P})$, noisy measurable estimators with
$\varepsilon_{\mathrm{CI}} = \delta_{\mathrm{CI}} = 1/4 > 0$ and $1 - 2\delta_{\mathrm{CI}} = 1/2$
satisfy all hypotheses of `prob_seEnergy_noisyAcceptStep_le` with strict decrease $-1 < 1$. -/
theorem exists_twoQubit_noisyAcceptStep_strict_decrease :
    ∃ (U_ent : NQuBitMatrix 2) (ℙ : MeasureTheory.Measure Bool)
      (_ : MeasureTheory.IsProbabilityMeasure ℙ)
      (θ_ref : LayerParams 2) (θ_prev : Fin 1 → LayerParams 2) (θ_cand : Fin 3 → LayerParams 2)
      (E_hat_prev E_hat_cand : Bool → ℝ) (ε_CI δ_CI : ℝ),
      U_ent ∈ Matrix.unitaryGroup (Fin 2 → Fin 2) ℂ ∧ U_ent ≠ 1 ∧
      0 < ε_CI ∧ 0 < δ_CI ∧ 0 < 1 - 2 * δ_CI ∧
      Measurable E_hat_prev ∧ Measurable E_hat_cand ∧
      1 - δ_CI ≤ ℙ.real {ω | |E_hat_prev ω - seEnergy twoQubitIsingZ U_ent 1 θ_prev| ≤ ε_CI} ∧
      1 - δ_CI ≤ ℙ.real {ω | |E_hat_cand ω - seEnergy twoQubitIsingZ U_ent 3 θ_cand| ≤ ε_CI} ∧
      seEnergy twoQubitIsingZ U_ent 3 θ_cand < seEnergy twoQubitIsingZ U_ent 1 θ_prev ∧
      1 - 2 * δ_CI ≤ ℙ.real {ω | seEnergy twoQubitIsingZ U_ent 3
        (noisyAcceptStep θ_ref θ_prev θ_cand (E_hat_prev ω) (E_hat_cand ω) ε_CI) <
        seEnergy twoQubitIsingZ U_ent 1 θ_prev} ∧
      1 - 2 * δ_CI ≤ ℙ.real {ω | seEnergy twoQubitIsingZ U_ent 3
        (noisyAcceptStep θ_ref θ_prev θ_cand (E_hat_prev ω) (E_hat_cand ω) ε_CI) ≤
        seEnergy twoQubitIsingZ U_ent 1 θ_prev} := by
  let hProb := isProbabilityMeasure_witnessProbMeasure
  let θ_prev : Fin 1 → LayerParams 2 := 0
  let θ_cand : Fin 3 → LayerParams 2 := appendTwoLayers θ_prev 0 witnessFlipLayer
  let E_hat_prev : Bool → ℝ := fun b ↦ if b then 9 / 10 else 3
  let E_hat_cand : Bool → ℝ := fun b ↦ if b then -9 / 10 else 1
  have hCI₁ : 1 - (1 / 4 : ℝ) ≤ witnessProbMeasure.real
      {ω | |E_hat_prev ω - seEnergy twoQubitIsingZ witnessEntangler 1 θ_prev| ≤ 1 / 4} :=
    (by norm_num : (1 : ℝ) - 1 / 4 ≤ 3 / 4).trans (three_quarters_le_witnessProbMeasure_real
      (by rw [Set.mem_ofPred_eq, seEnergy_twoQubit_prev]; norm_num [E_hat_prev]))
  have hCI₂ : 1 - (1 / 4 : ℝ) ≤ witnessProbMeasure.real
      {ω | |E_hat_cand ω - seEnergy twoQubitIsingZ witnessEntangler 3 θ_cand| ≤ 1 / 4} :=
    (by norm_num : (1 : ℝ) - 1 / 4 ≤ 3 / 4).trans (three_quarters_le_witnessProbMeasure_real
      (by rw [Set.mem_ofPred_eq, seEnergy_twoQubit_cand]; norm_num [E_hat_cand]))
  refine ⟨witnessEntangler, witnessProbMeasure, hProb, 0, θ_prev, θ_cand, E_hat_prev, E_hat_cand,
    1 / 4, 1 / 4, permMatrix_mem_unitary twoQubitCnotPerm, witnessEntangler_ne_one,
    by norm_num, by norm_num, by norm_num, measurable_of_finite _, measurable_of_finite _,
    hCI₁, hCI₂, by rw [seEnergy_twoQubit_cand, seEnergy_twoQubit_prev]; norm_num, ?_, ?_⟩
  · have hAcc : noisyAcceptStep 0 θ_prev θ_cand (E_hat_prev true) (E_hat_cand true) (1 / 4) =
        θ_cand := noisyAcceptStep_eq_cand 0 θ_prev θ_cand (by norm_num [E_hat_prev, E_hat_cand])
    exact (by norm_num : (1 : ℝ) - 2 * (1 / 4) ≤ 3 / 4).trans
      (three_quarters_le_witnessProbMeasure_real
        (by rw [Set.mem_ofPred_eq, hAcc, seEnergy_twoQubit_cand, seEnergy_twoQubit_prev]; norm_num))
  · exact @prob_seEnergy_noisyAcceptStep_le Bool _ witnessProbMeasure hProb 2 1
      twoQubitIsingZ witnessEntangler le_rfl 0 θ_prev θ_cand E_hat_prev E_hat_cand
      (measurable_of_finite _) (measurable_of_finite _) (1 / 4) (1 / 4) hCI₁ hCI₂

end Papers.arxiv_2607_16800
