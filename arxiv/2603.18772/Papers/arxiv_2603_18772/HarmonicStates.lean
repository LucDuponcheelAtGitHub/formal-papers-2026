module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. I. Komech, E. A. Kopylova, "On
   single-frequency asymptotics for the Maxwell-Bloch equations: mixed states",
   arXiv:2603.18772v5, https://arxiv.org/abs/2603.18772v5. Original paper copyright (c) 2026
   A. I. Komech, E. A. Kopylova, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2603_18772.AveragingEstimates

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FinCases

/-!
# Harmonic States for the Averaged Maxwell–Bloch System

Formalization of Section 5 (`\label{sst}`, `\eqref{perNa1}`–`\eqref{S12}`, Remark `\ref{runif}`)
together with the pumping resonance remarks from Section 1 (`\eqref{trip}`) of Komech and
Kopylova, *On single-frequency asymptotics for the Maxwell--Bloch equations: mixed states*
(`arXiv:2603.18772`).

## Main declarations

- `IsHarmonicState`, `circleHarmonic`, `circleParam`, `harmonicBranchOne`, `harmonicBranchTwo`,
  `harmonicSet`, `harmonicBranchPlus`, `betaR`, `branchTwoPoint`: stationary manifolds
  $Z^r = Z^r_1 \cup Z^r_2$ and the stable branch $Z^r_+$.
- `isHarmonicState_iff_mem_union`, `zero_mem_harmonicBranchOne`, `harmonicBranchTwo_nonempty_iff`,
  `harmonicBranchOne_inter_harmonicBranchTwo`, `branchTwoPoint_mem_harmonicBranchTwo_iff`,
  `branchTwoPoint_mem_harmonicBranchPlus_iff`, `eq_zero_of_isHarmonicState_A0_eq_zero`,
  `eq_zero_of_isHarmonicState_nonres_singleFreq`,
  `eq_zero_of_isHarmonicState_neg_freq_counterexample`: classification (`\eqref{Sr1}`,
  `\eqref{Sr2}`, `\eqref{S12}`) and resonant pumping vanishing (`\eqref{trip}`).
- `rotPhase`, `avgField_rotPhase`, `isAveragedODESol_rotPhase`, `isHarmonicState_rotPhase_iff`,
  `rotPhase_positive_sign_counterexample`: $U(1)$ rotational equivariance (Remark `\ref{runif}`).

## Source correspondence

- §1 (`\eqref{trip}`): `eq_zero_of_isHarmonicState_A0_eq_zero`,
  `eq_zero_of_isHarmonicState_nonres_singleFreq`,
  `eq_zero_of_isHarmonicState_neg_freq_counterexample`.
- §5: `IsHarmonicState`, `mem_circleHarmonic_iff_exists_angle`,
  `isHarmonicState_iff_mem_union`, `zero_mem_harmonicBranchOne`,
  `harmonicBranchTwo_nonempty_iff`, `harmonicBranchOne_inter_harmonicBranchTwo`, `rotPhase`,
  `avgField_rotPhase`, `isAveragedODESol_rotPhase`, `rotPhase_positive_sign_counterexample`.

## Formalization Notes

- §1 (`\eqref{trip}`, lines 714–720): for single-frequency pumping
  $A^e(t) = \mathrm{Re}[\mathbf{A}_p e^{-i\omega_p t}]$, the paper excludes only
  $\omega_p \neq \Omega$; at the anti-resonant frequency $\omega_p = -\Omega$ (when
  $\Omega > 0$), $2\langle A^e(t) e^{i\Omega t}\rangle = \overline{\mathbf{A}_p} \neq 0$
  produces nonzero harmonic states `(-conj A_p, ...)`
  (`eq_zero_of_isHarmonicState_neg_freq_counterexample`),
  so `eq_zero_of_isHarmonicState_nonres_singleFreq` requires $|\omega_p| \neq \Omega$.
- §5 (Remark `\ref{runif}`, lines 1175–1188): under $\mathbf{M} \mapsto e^{i\theta}\mathbf{M}$
  and $\mathbf{A}^e \mapsto e^{i\theta}\mathbf{A}^e$, the Bloch rotation $e^{V_1\theta}$
  (`expVVec 1 θ`) rotates $(S_1, S_2)$ clockwise, opposite to $e^{i\theta}\mathbf{M}$;
  equivariance holds with $e^{-V_1\theta}$ (`rotPhase`), while `(e^{iθ} M, e^{V_1 θ} S)` fails
  at $\theta = \pi / 2$ (`rotPhase_positive_sign_counterexample`).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ComplexOrder Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2603_18772

private lemma euclid3_ext' {x y : EuclideanSpace ℝ (Fin 3)}
    (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  refine PiLp.ext fun i ↦ ?_
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-! ### 1. Harmonic States and Stationary Manifolds (Section 5) -/

section HarmonicStates

/-- Stationary (harmonic) state of the averaged Maxwell–Bloch equations (`\eqref{perNa1}`):
a phase-space point `(M, S)` with `S ∈ blochBall` and `avgField P A0 (M, S) = 0`. -/
def IsHarmonicState (P : MBEParams) (A0 M : ℂ) (S : EuclideanSpace ℝ (Fin 3)) : Prop :=
  S ∈ blochBall ∧ avgField P A0 (M, S) = 0

lemma isHarmonicState_def (P : MBEParams) (A0 M : ℂ) (S : EuclideanSpace ℝ (Fin 3)) :
    IsHarmonicState P A0 M S = (S ∈ blochBall ∧ avgField P A0 (M, S) = 0) := rfl

@[grind =] lemma isHarmonicState_iff (P : MBEParams) (A0 M : ℂ)
    (S : EuclideanSpace ℝ (Fin 3)) :
    IsHarmonicState P A0 M S ↔
      S ∈ blochBall ∧ avgMaxwellField P M S = 0 ∧ avgBlochField P A0 M S = 0 := by
  rw [isHarmonicState_def, avgField_def, Prod.mk_eq_zero]

lemma IsHarmonicState.mem_blochBall {P : MBEParams} {A0 M : ℂ}
    {S : EuclideanSpace ℝ (Fin 3)} (h : IsHarmonicState P A0 M S) : S ∈ blochBall := h.1

lemma IsHarmonicState.avgField_eq_zero {P : MBEParams} {A0 M : ℂ}
    {S : EuclideanSpace ℝ (Fin 3)} (h : IsHarmonicState P A0 M S) :
    avgField P A0 (M, S) = 0 := h.2

lemma IsHarmonicState.avgMaxwellField_eq_zero {P : MBEParams} {A0 M : ℂ}
    {S : EuclideanSpace ℝ (Fin 3)} (h : IsHarmonicState P A0 M S) :
    avgMaxwellField P M S = 0 := (Prod.ext_iff.mp h.2).1

lemma IsHarmonicState.avgBlochField_eq_zero {P : MBEParams} {A0 M : ℂ}
    {S : EuclideanSpace ℝ (Fin 3)} (h : IsHarmonicState P A0 M S) :
    avgBlochField P A0 M S = 0 := (Prod.ext_iff.mp h.2).2

/-- The Maxwell circle $S = \{M \in \mathbb{C} : |M + \mathbf{A}^e/2|^2 = |\mathbf{A}^e|^2/4\}$
(`\eqref{cir}`). -/
def circleHarmonic (A0 : ℂ) : Set ℂ :=
  {M : ℂ | Complex.normSq (M + A0 / 2) = Complex.normSq (A0 / 2)}

lemma circleHarmonic_def (A0 : ℂ) :
    circleHarmonic A0 = {M : ℂ | Complex.normSq (M + A0 / 2) = Complex.normSq (A0 / 2)} := rfl

@[simp, grind =] lemma mem_circleHarmonic_iff {A0 M : ℂ} :
    M ∈ circleHarmonic A0 ↔ Complex.normSq (M + A0 / 2) = Complex.normSq (A0 / 2) := Iff.rfl

/-- Equivalent dot-product form $\mathbf{M}_1(\mathbf{M}_1+\mathbf{A}^e_1) +
\mathbf{M}_2(\mathbf{M}_2+\mathbf{A}^e_2) = 0$ of `circleHarmonic` (`\eqref{cir}`). -/
lemma mem_circleHarmonic_iff_dot {A0 M : ℂ} :
    M ∈ circleHarmonic A0 ↔ M.re * (M.re + A0.re) + M.im * (M.im + A0.im) = 0 := by
  rw [mem_circleHarmonic_iff, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.div_ofNat_re, Complex.div_ofNat_im]
  constructor <;> intro h <;> linarith

/-- Trigonometric parametrization $\mathbf{M}(\theta) = -\frac{\mathbf{A}^e}{2} +
\frac{|\mathbf{A}^e|}{2} e^{i\theta}$ of `circleHarmonic A0` (`\eqref{cir}`). -/
noncomputable def circleParam (A0 : ℂ) (θ : ℝ) : ℂ :=
  -A0 / 2 + ((‖A0‖ / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))

lemma circleParam_def (A0 : ℂ) (θ : ℝ) :
    circleParam A0 θ =
      -A0 / 2 + ((‖A0‖ / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := rfl

lemma circleParam_mem_circleHarmonic (A0 : ℂ) (θ : ℝ) :
    circleParam A0 θ ∈ circleHarmonic A0 := by
  rw [mem_circleHarmonic_iff, circleParam_def,
    show -A0 / 2 + ((‖A0‖ / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) + A0 / 2 =
      ((‖A0‖ / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) by ring]
  rw [← Complex.sq_norm, ← Complex.sq_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), Complex.norm_exp_I_mul_ofReal, mul_one, norm_div,
    Complex.norm_ofNat]

/-- Parametric characterization `\eqref{cir}` of `circleHarmonic A0`. -/
theorem mem_circleHarmonic_iff_exists_angle {A0 M : ℂ} :
    M ∈ circleHarmonic A0 ↔ ∃ θ : ℝ, M = circleParam A0 θ := by
  refine ⟨fun hM ↦ ?_, fun ⟨θ, hθ⟩ ↦ hθ ▸ circleParam_mem_circleHarmonic A0 θ⟩
  by_cases hA0 : A0 = 0
  · refine ⟨0, ?_⟩
    rw [mem_circleHarmonic_iff, hA0, zero_div, add_zero, Complex.normSq_zero,
      Complex.normSq_eq_zero] at hM
    simp [circleParam_def, hM, hA0]
  · let w : ℂ := M + A0 / 2
    have hw_norm : ‖w‖ = ‖A0‖ / 2 := by
      rw [mem_circleHarmonic_iff, ← Complex.sq_norm, ← Complex.sq_norm] at hM
      have hsq : ‖w‖ ^ 2 = (‖A0‖ / 2) ^ 2 := by
        simpa [w, norm_div, Complex.norm_ofNat] using hM
      exact (sq_eq_sq₀ (norm_nonneg w) (by positivity)).mp hsq
    have hA0_pos : 0 < ‖A0‖ / 2 := by positivity
    let u : ℂ := w / ((‖A0‖ / 2 : ℝ) : ℂ)
    have hu_norm : ‖u‖ = 1 := by
      simp [u, hw_norm, Complex.norm_real, hA0_pos.ne']
    refine ⟨Complex.arg u, ?_⟩
    have hu_exp : Complex.exp (Complex.I * (Complex.arg u : ℂ)) = u := by
      simpa [mul_comm, hu_norm] using Complex.norm_mul_exp_arg_mul_I u
    rw [circleParam_def, hu_exp]
    have hdiv_ne : ((‖A0‖ / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA0_pos.ne'
    calc M = -A0 / 2 + w := by dsimp only [w]; ring
      _ = -A0 / 2 + ((‖A0‖ / 2 : ℝ) : ℂ) * (w / ((‖A0‖ / 2 : ℝ) : ℂ)) := by
          rw [mul_div_cancel₀ _ hdiv_ne]

/-- First harmonic state branch $Z^r_1$ (`\eqref{Sr1}`). -/
def harmonicBranchOne (P : MBEParams) (A0 : ℂ) : Set (ℂ × EuclideanSpace ℝ (Fin 3)) :=
  {X | X.2 ∈ blochBall ∧ X.1 ∈ circleHarmonic A0 ∧
    X.2 0 = P.alphaR * X.1.re ∧ X.2 1 = P.alphaR * X.1.im ∧ X.2 2 = 0}

lemma harmonicBranchOne_def (P : MBEParams) (A0 : ℂ) :
    harmonicBranchOne P A0 = {X | X.2 ∈ blochBall ∧ X.1 ∈ circleHarmonic A0 ∧
      X.2 0 = P.alphaR * X.1.re ∧ X.2 1 = P.alphaR * X.1.im ∧ X.2 2 = 0} := rfl

@[simp, grind =] lemma mem_harmonicBranchOne_iff {P : MBEParams} {A0 : ℂ}
    {X : ℂ × EuclideanSpace ℝ (Fin 3)} :
    X ∈ harmonicBranchOne P A0 ↔ X.2 ∈ blochBall ∧ X.1 ∈ circleHarmonic A0 ∧
      X.2 0 = P.alphaR * X.1.re ∧ X.2 1 = P.alphaR * X.1.im ∧ X.2 2 = 0 := Iff.rfl

/-- Second harmonic state branch $Z^r_2$ (`\eqref{Sr2}`). -/
def harmonicBranchTwo (P : MBEParams) (A0 : ℂ) : Set (ℂ × EuclideanSpace ℝ (Fin 3)) :=
  {X | X.2 ∈ blochBall ∧ X.1 = -A0 ∧
    X.2 0 = P.alphaR * X.1.re ∧ X.2 1 = P.alphaR * X.1.im}

lemma harmonicBranchTwo_def (P : MBEParams) (A0 : ℂ) :
    harmonicBranchTwo P A0 = {X | X.2 ∈ blochBall ∧ X.1 = -A0 ∧
      X.2 0 = P.alphaR * X.1.re ∧ X.2 1 = P.alphaR * X.1.im} := rfl

@[simp, grind =] lemma mem_harmonicBranchTwo_iff {P : MBEParams} {A0 : ℂ}
    {X : ℂ × EuclideanSpace ℝ (Fin 3)} :
    X ∈ harmonicBranchTwo P A0 ↔ X.2 ∈ blochBall ∧ X.1 = -A0 ∧
      X.2 0 = P.alphaR * X.1.re ∧ X.2 1 = P.alphaR * X.1.im := Iff.rfl

/-- Full harmonic state set $Z^r = Z^r_1 \cup Z^r_2$. -/
def harmonicSet (P : MBEParams) (A0 : ℂ) : Set (ℂ × EuclideanSpace ℝ (Fin 3)) :=
  harmonicBranchOne P A0 ∪ harmonicBranchTwo P A0

lemma harmonicSet_def (P : MBEParams) (A0 : ℂ) :
    harmonicSet P A0 = harmonicBranchOne P A0 ∪ harmonicBranchTwo P A0 := rfl

/-- Stable harmonic submanifold
$Z^r_+ = \{(\mathbf{M}, \mathbf{S}) \in Z^r_2 : \mathbf{S}_3 > 0\}$. -/
def harmonicBranchPlus (P : MBEParams) (A0 : ℂ) : Set (ℂ × EuclideanSpace ℝ (Fin 3)) :=
  {X ∈ harmonicBranchTwo P A0 | 0 < X.2 2}

lemma harmonicBranchPlus_def (P : MBEParams) (A0 : ℂ) :
    harmonicBranchPlus P A0 = {X ∈ harmonicBranchTwo P A0 | 0 < X.2 2} := rfl

@[simp, grind =] lemma mem_harmonicBranchPlus_iff {P : MBEParams} {A0 : ℂ}
    {X : ℂ × EuclideanSpace ℝ (Fin 3)} :
    X ∈ harmonicBranchPlus P A0 ↔ X ∈ harmonicBranchTwo P A0 ∧ 0 < X.2 2 := Iff.rfl

lemma harmonicBranchPlus_subset_two (P : MBEParams) (A0 : ℂ) :
    harmonicBranchPlus P A0 ⊆ harmonicBranchTwo P A0 := fun _ hx ↦ hx.1

lemma harmonicBranchPlus_subset_harmonicSet (P : MBEParams) (A0 : ℂ) :
    harmonicBranchPlus P A0 ⊆ harmonicSet P A0 :=
  (harmonicBranchPlus_subset_two P A0).trans subset_union_right

/-- Maximal $S_3$-height $\beta_r = \sqrt{1 - \alpha_r^2 |\mathbf{A}^e|^2}$ on $Z^r_2$
(`\eqref{Sr22}`). -/
noncomputable def betaR (P : MBEParams) (A0 : ℂ) : ℝ :=
  Real.sqrt (1 - (P.alphaR * ‖A0‖) ^ 2)

lemma betaR_def (P : MBEParams) (A0 : ℂ) :
    betaR P A0 = Real.sqrt (1 - (P.alphaR * ‖A0‖) ^ 2) := rfl

lemma betaR_nonneg (P : MBEParams) (A0 : ℂ) : 0 ≤ betaR P A0 := Real.sqrt_nonneg _

lemma betaR_pos_of_lt {P : MBEParams} {A0 : ℂ} (h : |P.alphaR| * ‖A0‖ < 1) :
    0 < betaR P A0 := by
  rw [betaR_def, Real.sqrt_pos, sub_pos]
  have hsq : (|P.alphaR| * ‖A0‖) ^ 2 < 1 ^ 2 :=
    sq_lt_sq' (by linarith [mul_nonneg (abs_nonneg P.alphaR) (norm_nonneg A0)]) h
  simpa [mul_pow, sq_abs] using hsq

lemma abs_alphaR_mul_norm_lt_one_of_res {P : MBEParams} (hp : 0 < P.p)
    (hres : P.Omega = P.omega) {A0 : ℂ} (hcr : ‖A0‖ < P.c * P.ratio) :
    |P.alphaR| * ‖A0‖ < 1 := by
  have hr : 0 < P.ratio := div_pos hp P.gamma_pos
  have ha : P.alphaR = 1 / (P.c * P.ratio) := P.alphaR_eq_inv_c_mul_ratio hp.ne' hres
  have hcr_pos : 0 < P.c * P.ratio := mul_pos P.c_pos hr
  rw [ha, abs_of_pos (one_div_pos.mpr hcr_pos), one_div_mul_eq_div, div_lt_one hcr_pos]
  exact hcr

lemma abs_alphaR_mul_norm_le_one_iff_res {P : MBEParams} (hp : 0 < P.p)
    (hres : P.Omega = P.omega) (A0 : ℂ) :
    |P.alphaR| * ‖A0‖ ≤ 1 ↔ ‖A0‖ ≤ P.c * P.ratio := by
  have hr : 0 < P.ratio := div_pos hp P.gamma_pos
  have ha : P.alphaR = 1 / (P.c * P.ratio) := P.alphaR_eq_inv_c_mul_ratio hp.ne' hres
  have hcr_pos : 0 < P.c * P.ratio := mul_pos P.c_pos hr
  rw [ha, abs_of_pos (one_div_pos.mpr hcr_pos), one_div_mul_eq_div, div_le_one hcr_pos]

lemma betaR_pos_of_res {P : MBEParams} (hp : 0 < P.p) (hres : P.Omega = P.omega) {A0 : ℂ}
    (hcr : ‖A0‖ < P.c * P.ratio) : 0 < betaR P A0 :=
  betaR_pos_of_lt (abs_alphaR_mul_norm_lt_one_of_res hp hres hcr)

/-- Parametrization $\mathbf{Z}^r_2(\mathbf{S}_3) =
(-\mathbf{A}^e, -\alpha_r\mathbf{A}^e_1, -\alpha_r\mathbf{A}^e_2, \mathbf{S}_3)$
(`\eqref{Sr22}`). -/
noncomputable def branchTwoPoint (P : MBEParams) (A0 : ℂ) (s3 : ℝ) :
    ℂ × EuclideanSpace ℝ (Fin 3) :=
  (-A0, WithLp.toLp 2 ![-(P.alphaR * A0.re), -(P.alphaR * A0.im), s3])

lemma branchTwoPoint_def (P : MBEParams) (A0 : ℂ) (s3 : ℝ) :
    branchTwoPoint P A0 s3 =
      (-A0, WithLp.toLp 2 ![-(P.alphaR * A0.re), -(P.alphaR * A0.im), s3]) := rfl

@[simp, grind =] lemma branchTwoPoint_fst (P : MBEParams) (A0 : ℂ) (s3 : ℝ) :
    (branchTwoPoint P A0 s3).1 = -A0 := rfl

@[simp, grind =] lemma branchTwoPoint_snd_zero (P : MBEParams) (A0 : ℂ) (s3 : ℝ) :
    (branchTwoPoint P A0 s3).2 0 = -(P.alphaR * A0.re) := rfl

@[simp, grind =] lemma branchTwoPoint_snd_one (P : MBEParams) (A0 : ℂ) (s3 : ℝ) :
    (branchTwoPoint P A0 s3).2 1 = -(P.alphaR * A0.im) := rfl

@[simp, grind =] lemma branchTwoPoint_snd_two (P : MBEParams) (A0 : ℂ) (s3 : ℝ) :
    (branchTwoPoint P A0 s3).2 2 = s3 := rfl

/-- Classification of harmonic states (`\eqref{perNa1}`–`\eqref{Sr2}`): for `P.p ≠ 0`,
`IsHarmonicState P A0 M S` iff `(M, S) ∈ harmonicBranchOne P A0 ∪ harmonicBranchTwo P A0`. -/
theorem isHarmonicState_iff_mem_union {P : MBEParams} (hp : P.p ≠ 0) (A0 M : ℂ)
    (S : EuclideanSpace ℝ (Fin 3)) :
    IsHarmonicState P A0 M S ↔ (M, S) ∈ harmonicSet P A0 := by
  have hg1 : P.gamma1 ≠ 0 := div_ne_zero P.gamma_pos.ne' hp
  have hk1 : P.kappa1 ≠ 0 := P.kappa1_pos.ne'
  have hb : P.bParam ≠ 0 := P.bParam_pos.ne'
  have hal : P.alphaR = P.gamma1 / P.kappa1 := P.alphaR_def
  rw [isHarmonicState_iff, harmonicSet_def, mem_union, mem_harmonicBranchOne_iff,
    mem_harmonicBranchTwo_iff]
  constructor
  · rintro ⟨hB, hM, hS⟩
    have hMre : -(P.gamma1 / 2) * M.re + (P.kappa1 / 2) * S 0 = 0 := by
      simpa using congrArg Complex.re hM
    have hMim : -(P.gamma1 / 2) * M.im + (P.kappa1 / 2) * S 1 = 0 := by
      simpa using congrArg Complex.im hM
    have hS0 : S 0 = P.alphaR * M.re := by rw [hal, div_mul_eq_mul_div, eq_div_iff hk1]; linarith
    have hS1 : S 1 = P.alphaR * M.im := by rw [hal, div_mul_eq_mul_div, eq_div_iff hk1]; linarith
    have hg0 : S 2 * (M.re + A0.re) = 0 := by
      have h := congrFun (congrArg WithLp.ofLp hS) 0
      simp only [avgBlochField_apply_zero, PiLp.zero_apply] at h
      exact (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr (div_ne_zero hb two_ne_zero))
    have hg1' : S 2 * (M.im + A0.im) = 0 := by
      have h := congrFun (congrArg WithLp.ofLp hS) 1
      simp only [avgBlochField_apply_one, PiLp.zero_apply] at h
      exact (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr (div_ne_zero hb two_ne_zero))
    have hg2 : S 0 * (M.re + A0.re) + S 1 * (M.im + A0.im) = 0 := by
      have h := congrFun (congrArg WithLp.ofLp hS) 2
      simp only [avgBlochField_apply_two, PiLp.zero_apply] at h
      exact (mul_eq_zero.mp h).resolve_left (div_ne_zero hb two_ne_zero)
    by_cases hS2 : S 2 = 0
    · refine Or.inl ⟨hB, ?_, hS0, hS1, hS2⟩
      rw [mem_circleHarmonic_iff_dot, hS0, hS1] at *
      have hfac : P.alphaR * (M.re * (M.re + A0.re) + M.im * (M.im + A0.im)) = 0 := by linarith
      exact (mul_eq_zero.mp hfac).resolve_left (div_ne_zero hg1 hk1)
    · refine Or.inr ⟨hB, Complex.ext ?_ ?_, hS0, hS1⟩
      · exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hg0).resolve_left hS2)
      · exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hg1').resolve_left hS2)
  · intro h
    rcases h with ⟨hB, hcir, hS0, hS1, hS2⟩ | ⟨hB, hMA, hS0, hS1⟩
    · dsimp only at hcir hS0 hS1 hS2
      refine ⟨hB, Complex.ext ?_ ?_, euclid3_ext' ?_ ?_ ?_⟩
      · rw [Complex.zero_re, avgMaxwellField_re, hS0, hal]; field_simp [hk1]; ring
      · rw [Complex.zero_im, avgMaxwellField_im, hS1, hal]; field_simp [hk1]; ring
      · rw [avgBlochField_apply_zero, hS2, PiLp.zero_apply]; ring
      · rw [avgBlochField_apply_one, hS2, PiLp.zero_apply]; ring
      · rw [avgBlochField_apply_two, PiLp.zero_apply, hS0, hS1]
        rw [mem_circleHarmonic_iff_dot] at hcir
        linear_combination (P.bParam / 2) * P.alphaR * hcir
    · dsimp only at hMA hS0 hS1
      have hm1 : M.re + A0.re = 0 := by simp [hMA]
      have hm2 : M.im + A0.im = 0 := by simp [hMA]
      refine ⟨hB, Complex.ext ?_ ?_, euclid3_ext' ?_ ?_ ?_⟩
      · rw [Complex.zero_re, avgMaxwellField_re, hS0, hal]; field_simp [hk1]; ring
      · rw [Complex.zero_im, avgMaxwellField_im, hS1, hal]; field_simp [hk1]; ring
      · rw [avgBlochField_apply_zero, hm1, PiLp.zero_apply]; ring
      · rw [avgBlochField_apply_one, hm2, PiLp.zero_apply]; ring
      · rw [avgBlochField_apply_two, hm1, hm2, PiLp.zero_apply]; ring

/-- Remark (i) of §5: `(0, 0)` belongs to $Z^r_1$ for all `r ≠ 0` (`P.p ≠ 0`) and `A0`. -/
theorem zero_mem_harmonicBranchOne (P : MBEParams) (_hp : P.p ≠ 0) (A0 : ℂ) :
    ((0 : ℂ), (0 : EuclideanSpace ℝ (Fin 3))) ∈ harmonicBranchOne P A0 := by
  simp [mem_harmonicBranchOne_iff, mem_circleHarmonic_iff]

/-- Remark (ii) of §5: for `r ≠ 0` (`P.p ≠ 0`), $Z^r_2$ is nonempty iff
$|\alpha_r| \|\mathbf{A}^e\| \le 1$. -/
theorem harmonicBranchTwo_nonempty_iff (P : MBEParams) (_hp : P.p ≠ 0) (A0 : ℂ) :
    (harmonicBranchTwo P A0).Nonempty ↔ |P.alphaR| * ‖A0‖ ≤ 1 := by
  constructor
  · rintro ⟨⟨M, S⟩, hB, rfl, hS0, hS1⟩
    dsimp only at hB hS0 hS1
    rw [mem_blochBall_iff_sum_sq] at hB
    have hS0' : S 0 = -(P.alphaR * A0.re) := by simpa using hS0
    have hS1' : S 1 = -(P.alphaR * A0.im) := by simpa using hS1
    have hsq : (|P.alphaR| * ‖A0‖) ^ 2 ≤ 1 ^ 2 := by
      have hnorm : ‖A0‖ ^ 2 = A0.re ^ 2 + A0.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
      rw [mul_pow, sq_abs, hnorm]
      have h0 : S 0 ^ 2 + S 1 ^ 2 ≤ 1 := by linarith [sq_nonneg (S 2)]
      rw [hS0', hS1'] at h0
      nlinarith
    exact (sq_le_sq₀ (by positivity) zero_le_one).mp hsq
  · intro hle
    refine ⟨branchTwoPoint P A0 0, ?_⟩
    rw [mem_harmonicBranchTwo_iff, mem_blochBall_iff_sum_sq]
    refine ⟨?_, rfl, by simp, by simp⟩
    have hnorm : A0.re ^ 2 + A0.im ^ 2 = ‖A0‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
    have hsq : (|P.alphaR| * ‖A0‖) ^ 2 ≤ 1 := by
      simpa only [one_pow] using sq_le_one_iff₀ (by positivity) |>.mpr hle
    rw [mul_pow, sq_abs] at hsq
    simp only [branchTwoPoint_snd_zero, branchTwoPoint_snd_one, branchTwoPoint_snd_two,
      neg_pow_two, zero_pow two_ne_zero, add_zero]
    have hcomb : (P.alphaR * A0.re) ^ 2 + (P.alphaR * A0.im) ^ 2 =
        P.alphaR ^ 2 * (A0.re ^ 2 + A0.im ^ 2) := by ring
    rw [hcomb, hnorm]; exact hsq

/-- Resonance specialization of `harmonicBranchTwo_nonempty_iff`: when `P.Omega = P.omega` and
`0 < P.p`, $Z^r_2$ is nonempty iff $\|\mathbf{A}^e\| \le c r$. -/
theorem harmonicBranchTwo_nonempty_iff_res {P : MBEParams} (hp : 0 < P.p)
    (hres : P.Omega = P.omega) (A0 : ℂ) :
    (harmonicBranchTwo P A0).Nonempty ↔ ‖A0‖ ≤ P.c * P.ratio :=
  (harmonicBranchTwo_nonempty_iff P hp.ne' A0).trans
    (abs_alphaR_mul_norm_le_one_iff_res hp hres A0)

/-- Intersection `\eqref{S12}` of $Z^r_1$ and $Z^r_2$ for `r ≠ 0` (`P.p ≠ 0`). -/
theorem harmonicBranchOne_inter_harmonicBranchTwo (P : MBEParams) (hp : P.p ≠ 0) (A0 : ℂ) :
    harmonicBranchOne P A0 ∩ harmonicBranchTwo P A0 =
      if |P.alphaR| * ‖A0‖ ≤ 1 then {branchTwoPoint P A0 0} else ∅ := by
  split_ifs with hle
  · ext ⟨M, S⟩
    rw [mem_inter_iff, mem_harmonicBranchOne_iff, mem_harmonicBranchTwo_iff, mem_singleton_iff]
    constructor
    · rintro ⟨⟨_, _, hS0, hS1, hS2⟩, ⟨_, rfl, _, _⟩⟩
      dsimp only at hS0 hS1 hS2
      refine Prod.ext rfl (euclid3_ext' ?_ ?_ ?_) <;> simp [hS0, hS1, hS2]
    · intro h
      have hM : M = -A0 := (congrArg Prod.fst h).trans (branchTwoPoint_fst P A0 0)
      have hS : S = (branchTwoPoint P A0 0).2 := congrArg Prod.snd h
      subst hM; subst hS
      rcases (harmonicBranchTwo_nonempty_iff P hp A0).mpr hle with ⟨Y, hY⟩
      rw [mem_harmonicBranchTwo_iff, mem_blochBall_iff_sum_sq] at hY
      have hY0 : Y.2 0 = -(P.alphaR * A0.re) := by simpa [hY.2.1] using hY.2.2.1
      have hY1 : Y.2 1 = -(P.alphaR * A0.im) := by simpa [hY.2.1] using hY.2.2.2
      have hball : (branchTwoPoint P A0 0).2 ∈ blochBall := by
        rw [mem_blochBall_iff_sum_sq]
        simp only [branchTwoPoint_snd_zero, branchTwoPoint_snd_one, branchTwoPoint_snd_two,
          neg_pow_two, zero_pow two_ne_zero, add_zero]
        have hYsq : Y.2 0 ^ 2 + Y.2 1 ^ 2 + Y.2 2 ^ 2 ≤ 1 := hY.1
        rw [hY0, hY1, neg_sq, neg_sq] at hYsq
        linarith [sq_nonneg (Y.2 2)]
      refine ⟨⟨hball, ?_, by simp, by simp, rfl⟩, ⟨hball, rfl, by simp, by simp⟩⟩
      rw [mem_circleHarmonic_iff_dot]; simp
  · ext X
    simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
    intro _ h2
    exact hle ((harmonicBranchTwo_nonempty_iff P hp A0).mp ⟨X, h2⟩)

/-- Explicit height characterization `\eqref{Sr22}` of $Z^r_2$ for `r ≠ 0` (`P.p ≠ 0`). -/
theorem branchTwoPoint_mem_harmonicBranchTwo_iff {P : MBEParams} (_hp : P.p ≠ 0) {A0 : ℂ}
    (hle : |P.alphaR| * ‖A0‖ ≤ 1) (s3 : ℝ) :
    branchTwoPoint P A0 s3 ∈ harmonicBranchTwo P A0 ↔ s3 ∈ Icc (-betaR P A0) (betaR P A0) := by
  rw [mem_harmonicBranchTwo_iff, mem_blochBall_iff_sum_sq]
  have hnorm : A0.re ^ 2 + A0.im ^ 2 = ‖A0‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
  have hfac : (P.alphaR * A0.re) ^ 2 + (P.alphaR * A0.im) ^ 2 =
      P.alphaR ^ 2 * (A0.re ^ 2 + A0.im ^ 2) := by ring
  have h1 : (P.alphaR * A0.re) ^ 2 + (P.alphaR * A0.im) ^ 2 = (P.alphaR * ‖A0‖) ^ 2 := by
    rw [hfac, hnorm]; ring
  have hrad : (P.alphaR * ‖A0‖) ^ 2 ≤ 1 := by
    simpa [mul_pow, sq_abs, one_pow] using sq_le_one_iff₀ (by positivity) |>.mpr hle
  have hsq : betaR P A0 ^ 2 = 1 - (P.alphaR * ‖A0‖) ^ 2 :=
    Real.sq_sqrt (sub_nonneg.mpr hrad)
  simp only [branchTwoPoint_fst, branchTwoPoint_snd_zero, branchTwoPoint_snd_one,
    branchTwoPoint_snd_two, Complex.neg_re, Complex.neg_im, mul_neg, neg_sq, and_true]
  rw [h1, mem_Icc, ← abs_le, ← sq_le_sq₀ (abs_nonneg _) (betaR_nonneg P A0), sq_abs, hsq]
  constructor <;> intro h <;> linarith

/-- Explicit height characterization of the stable branch $Z^r_+$ for `r ≠ 0` (`P.p ≠ 0`). -/
theorem branchTwoPoint_mem_harmonicBranchPlus_iff {P : MBEParams} (hp : P.p ≠ 0) {A0 : ℂ}
    (hle : |P.alphaR| * ‖A0‖ ≤ 1) (s3 : ℝ) :
    branchTwoPoint P A0 s3 ∈ harmonicBranchPlus P A0 ↔ s3 ∈ Ioc 0 (betaR P A0) := by
  rw [mem_harmonicBranchPlus_iff, branchTwoPoint_mem_harmonicBranchTwo_iff hp hle,
    branchTwoPoint_snd_two, mem_Icc, mem_Ioc]
  exact ⟨fun ⟨⟨_, hs2⟩, hpos⟩ ↦ ⟨hpos, hs2⟩,
    fun ⟨hpos, hs2⟩ ↦ ⟨⟨(neg_nonpos.mpr (betaR_nonneg P A0)).trans hpos.le, hs2⟩, hpos⟩⟩

/-- When `P.p ≠ 0` and $|\alpha_r| \|\mathbf{A}^e\| < 1$, $Z^r_+$ is nonempty. -/
theorem harmonicBranchPlus_nonempty_of_lt {P : MBEParams} (hp : P.p ≠ 0) {A0 : ℂ}
    (hlt : |P.alphaR| * ‖A0‖ < 1) : (harmonicBranchPlus P A0).Nonempty :=
  ⟨branchTwoPoint P A0 (betaR P A0),
    (branchTwoPoint_mem_harmonicBranchPlus_iff hp hlt.le _).mpr ⟨betaR_pos_of_lt hlt, le_rfl⟩⟩

/-- Section 1 remark (lines 710–713): when $\mathbf{A}^e = 0$ and $p \neq 0$, every resonant
harmonic state has zero Maxwell field $\mathbf{M} = 0$. -/
theorem eq_zero_of_isHarmonicState_A0_eq_zero {P : MBEParams} (hp : P.p ≠ 0) {M : ℂ}
    {S : EuclideanSpace ℝ (Fin 3)} (h : IsHarmonicState P 0 M S) : M = 0 := by
  rcases (isHarmonicState_iff_mem_union hp 0 M S).mp h with h1 | h2
  · rw [mem_harmonicBranchOne_iff, mem_circleHarmonic_iff] at h1
    simpa [zero_div, add_zero, Complex.normSq_zero, Complex.normSq_eq_zero] using h1.2.1
  · rw [mem_harmonicBranchTwo_iff, neg_zero] at h2; exact h2.2.1

private lemma eq_of_hasTimeAverage_const {f : ℝ → ℂ → ℂ} {a b : ℂ}
    (hf_cont : Continuous fun t ↦ f t 0)
    (ha : ODE.HasTimeAverage f (fun _ ↦ a) Set.univ)
    (hb : ODE.HasTimeAverage f (fun _ ↦ b) Set.univ) : a = b := by
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  rw [dist_eq_norm]
  obtain ⟨T₁, hT₁, h1⟩ := ha (ε / 2) (half_pos hε)
  obtain ⟨T₂, hT₂, h2⟩ := hb (ε / 2) (half_pos hε)
  let T : ℝ := max T₁ T₂
  have hT_pos : 0 < T := lt_max_of_lt_left hT₁
  have h1T := h1 T (le_max_left T₁ T₂) 0 trivial
  have h2T := h2 T (le_max_right T₁ T₂) 0 trivial
  have hint_a : IntervalIntegrable (fun t ↦ f t 0 - a) volume 0 T :=
    (hf_cont.sub continuous_const).intervalIntegrable 0 T
  have hint_b : IntervalIntegrable (fun t ↦ f t 0 - b) volume 0 T :=
    (hf_cont.sub continuous_const).intervalIntegrable 0 T
  have hdiff : (T⁻¹ • ∫ t in (0 : ℝ)..T, (f t 0 - b)) -
      (T⁻¹ • ∫ t in (0 : ℝ)..T, (f t 0 - a)) = a - b := by
    rw [← smul_sub, ← intervalIntegral.integral_sub hint_b hint_a]
    simp_rw [show ∀ t : ℝ, (f t 0 - b) - (f t 0 - a) = a - b from fun t ↦ by ring]
    rw [intervalIntegral.integral_const, sub_zero, smul_smul, inv_mul_cancel₀ hT_pos.ne',
      one_smul]
  rw [← hdiff]
  have htri := norm_sub_le (T⁻¹ • ∫ t in (0 : ℝ)..T, (f t 0 - b))
    (T⁻¹ • ∫ t in (0 : ℝ)..T, (f t 0 - a))
  linarith

/-- Section 1 triple-resonance remark (`\eqref{trip}`): for single-frequency pumping of the form
$A^e(t) = \mathrm{Re}[\mathbf{A}_p e^{-i\omega_p t}]$, if either $\mathbf{A}_p = 0$ or
$|\omega_p| \neq \Omega$, then the resonant pumping projection $\mathbf{A}^e$ (`\eqref{Apav}`)
vanishes and every resonant harmonic state has $\mathbf{M} = 0$. -/
theorem eq_zero_of_isHarmonicState_nonres_singleFreq {P : MBEParams} (hp : P.p ≠ 0)
    (Ap : ℂ) (omegaP : ℝ) (hcond : Ap = 0 ∨ |omegaP| ≠ P.Omega) {A0 M : ℂ}
    {S : EuclideanSpace ℝ (Fin 3)}
    (hAvg : ODE.HasTimeAverage
      (fun t (_ : ℂ) ↦
        ((2 * (Ap * Complex.exp (-Complex.I * (omegaP : ℂ) * (t : ℂ))).re : ℝ) : ℂ) *
          Complex.exp (Complex.I * (P.Omega : ℂ) * (t : ℂ)))
      (fun _ ↦ A0) Set.univ)
    (h : IsHarmonicState P A0 M S) :
    M = 0 := by
  let f : ℝ → ℂ → ℂ := fun t _ ↦
    ((2 * (Ap * Complex.exp (-Complex.I * (omegaP : ℂ) * (t : ℂ))).re : ℝ) : ℂ) *
      Complex.exp (Complex.I * (P.Omega : ℂ) * (t : ℂ))
  have hf_cont : Continuous fun t ↦ f t 0 := by dsimp only [f]; fun_prop
  have hA0_eq : A0 = 0 := by
    rcases hcond with rfl | hneq
    · have hzero : ODE.HasTimeAverage f (fun _ ↦ (0 : ℂ)) Set.univ := by
        have hfeq : f = fun _ _ ↦ (0 : ℂ) := funext fun t ↦ funext fun _ ↦ by
          simp only [f, zero_mul, Complex.zero_re, mul_zero, Complex.ofReal_zero]
        rw [hfeq]
        exact ODE.hasTimeAverage_const (fun _ : ℂ ↦ (0 : ℂ)) Set.univ
      exact eq_of_hasTimeAverage_const hf_cont hAvg hzero
    · let Ae : QuasiperiodicPumping :=
        { N := 1, A0 := 0, Ak := fun _ ↦ Ap, Omegak := fun _ ↦ omegaP }
      have hAe_nr : Ae.IsNonResonant P.Omega := fun _ ↦ hneq
      have hev : ∀ t : ℝ, Ae.eval P.Omega t =
          (Ap * Complex.exp (-Complex.I * (omegaP : ℂ) * (t : ℂ))).re := fun t ↦ by
        simp [Ae, QuasiperiodicPumping.eval_def, mul_assoc]
      have hzero : ODE.HasTimeAverage f (fun _ ↦ (0 : ℂ)) Set.univ := by
        simpa [f, Ae, hev] using hasTimeAverage_pumping_exp Ae P.Omega_pos hAe_nr Set.univ
      exact eq_of_hasTimeAverage_const hf_cont hAvg hzero
  rw [hA0_eq] at h
  exact eq_zero_of_isHarmonicState_A0_eq_zero hp h

/-- Counterexample to `\eqref{trip}` (`lines 714–720`) without excluding $\omega_p = -\Omega$:
for single-frequency pumping $A^e(t) = \mathrm{Re}[\mathbf{A}_p e^{-i\omega_p t}]$ with
$\mathbf{A}_p = 1 \neq 0$ and $\omega_p = -\Omega \neq \Omega$, the resonant projection
$2\langle A^e(t) e^{i\Omega t}\rangle$ equals $\mathbf{A}^e = 1 \neq 0$, yielding a genuine
harmonic state $(\mathbf{M}, \mathbf{S}) \in Z^r_2$ with $\mathbf{M} = -1 \neq 0$. -/
theorem eq_zero_of_isHarmonicState_neg_freq_counterexample :
    ∃ (P : MBEParams) (Ap : ℂ) (omegaP : ℝ) (A0 M : ℂ) (S : EuclideanSpace ℝ (Fin 3)),
      0 < P.p ∧ P.Omega = P.omega ∧ Ap ≠ 0 ∧ omegaP ≠ P.Omega ∧
      ODE.HasTimeAverage
        (fun t (_ : ℂ) ↦
          ((2 * (Ap * Complex.exp (-Complex.I * (omegaP : ℂ) * (t : ℂ))).re : ℝ) : ℂ) *
            Complex.exp (Complex.I * (P.Omega : ℂ) * (t : ℂ)))
        (fun _ ↦ A0) Set.univ ∧
      IsHarmonicState P A0 M S ∧ M ≠ 0 := by
  let P : MBEParams :=
    { Omega := 1, omega := 1, c := 1, hbar := 1, p := 1, gamma := 1
      Omega_pos := one_pos, omega_pos := one_pos, c_pos := one_pos, hbar_pos := one_pos,
      gamma_pos := one_pos }
  let Ap : ℂ := 1
  let omegaP : ℝ := -1
  let A0 : ℂ := 1
  let X := branchTwoPoint P A0 0
  refine ⟨P, Ap, omegaP, A0, X.1, X.2, one_pos, rfl, one_ne_zero, by norm_num, ?_, ?_, ?_⟩
  · let Ae' : QuasiperiodicPumping :=
      { N := 0, A0 := 1, Ak := Fin.elim0, Omegak := Fin.elim0 }
    have hAe' : Ae'.IsNonResonant P.Omega := fun k ↦ Fin.elim0 k
    have heq :
        (fun (t : ℝ) (_ : ℂ) ↦
          ((2 * (Ap * Complex.exp (-Complex.I * (omegaP : ℂ) * (t : ℂ))).re : ℝ) : ℂ) *
            Complex.exp (Complex.I * (P.Omega : ℂ) * (t : ℂ))) =
        (fun (t : ℝ) (_ : ℂ) ↦ ((2 * Ae'.eval P.Omega t : ℝ) : ℂ) *
          Complex.exp (Complex.I * (P.Omega : ℂ) * (t : ℂ))) := by
      ext t _
      have hev : (Ap * Complex.exp (-Complex.I * (omegaP : ℂ) * (t : ℂ))).re =
          Ae'.eval P.Omega t := by
        simp only [Ap, omegaP, Ae', P, QuasiperiodicPumping.eval_eq_cos_sin, one_mul,
          Fin.sum_univ_zero, add_zero, Complex.one_re, Complex.one_im, zero_mul]
        rw [show -Complex.I * ((-1 : ℝ) : ℂ) * (t : ℂ) = (t : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_ofReal_mul_I]
        simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im]
        ring
      rw [hev]
    rw [heq]
    exact hasTimeAverage_pumping_exp Ae' P.Omega_pos hAe' Set.univ
  · have hmem : X ∈ harmonicBranchTwo P A0 := by
      rw [branchTwoPoint_mem_harmonicBranchTwo_iff one_ne_zero _]
      · simp [betaR_def, P, MBEParams.alphaR_def, MBEParams.gamma1_def, MBEParams.kappa1_def, A0]
      · simp [P, MBEParams.alphaR_def, MBEParams.gamma1_def, MBEParams.kappa1_def, A0]
    exact (isHarmonicState_iff_mem_union one_ne_zero A0 X.1 X.2).mpr (Or.inr hmem)
  · simp [X, A0]

/-- Phase-rotation action `rotPhase θ (M, S) = (e^{i θ} M, e^{-V_1 θ} S)` for Remark
`\ref{runif}`. -/
noncomputable def rotPhase (θ : ℝ) (X : ℂ × EuclideanSpace ℝ (Fin 3)) :
    ℂ × EuclideanSpace ℝ (Fin 3) :=
  (Complex.exp (Complex.I * (θ : ℂ)) * X.1, expVVec 1 (-θ) X.2)

lemma rotPhase_def (θ : ℝ) (X : ℂ × EuclideanSpace ℝ (Fin 3)) :
    rotPhase θ X = (Complex.exp (Complex.I * (θ : ℂ)) * X.1, expVVec 1 (-θ) X.2) := rfl

@[simp, grind =] lemma rotPhase_fst (θ : ℝ) (X : ℂ × EuclideanSpace ℝ (Fin 3)) :
    (rotPhase θ X).1 = Complex.exp (Complex.I * (θ : ℂ)) * X.1 := rfl

@[simp, grind =] lemma rotPhase_snd (θ : ℝ) (X : ℂ × EuclideanSpace ℝ (Fin 3)) :
    (rotPhase θ X).2 = expVVec 1 (-θ) X.2 := rfl

/-- Equivariance of `avgField` under phase rotation (Remark `\ref{runif}`). -/
theorem avgField_rotPhase (P : MBEParams) (A0 : ℂ) (θ : ℝ) (X : ℂ × EuclideanSpace ℝ (Fin 3)) :
    avgField P (Complex.exp (Complex.I * (θ : ℂ)) * A0) (rotPhase θ X) =
      rotPhase θ (avgField P A0 X) := by
  have hcos : Real.cos (1 * (-θ)) = Real.cos θ := by rw [one_mul, Real.cos_neg]
  have hsin : Real.sin (1 * (-θ)) = -Real.sin θ := by rw [one_mul, Real.sin_neg]
  have hexp : Complex.exp (Complex.I * (θ : ℂ)) =
      (Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ) := by
    rw [mul_comm, Complex.exp_ofReal_mul_I]; push_cast; ring
  have hexp_re : (Complex.exp (Complex.I * (θ : ℂ))).re = Real.cos θ := by
    rw [hexp, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im]; ring
  have hexp_im : (Complex.exp (Complex.I * (θ : ℂ))).im = Real.sin θ := by
    rw [hexp, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re]; ring
  refine Prod.ext (Complex.ext ?_ ?_) (euclid3_ext' ?_ ?_ ?_)
  · simp only [avgField_fst, rotPhase_fst, rotPhase_snd, avgMaxwellField_re, avgMaxwellField_im,
      expVVec_apply_zero, hcos, hsin, Complex.mul_re, hexp_re, hexp_im]
    ring
  · simp only [avgField_fst, rotPhase_fst, rotPhase_snd, avgMaxwellField_re, avgMaxwellField_im,
      expVVec_apply_one, hcos, hsin, Complex.mul_im, hexp_re, hexp_im]
    ring
  · simp only [avgField_snd, rotPhase_fst, rotPhase_snd, avgBlochField_apply_zero,
      avgBlochField_apply_one, expVVec_apply_zero, expVVec_apply_two, hcos, hsin, Complex.mul_re,
      hexp_re, hexp_im]
    ring
  · simp only [avgField_snd, rotPhase_fst, rotPhase_snd, avgBlochField_apply_zero,
      avgBlochField_apply_one, expVVec_apply_one, expVVec_apply_two, hcos, hsin, Complex.mul_im,
      hexp_re, hexp_im]
    ring
  · simp only [avgField_snd, rotPhase_fst, rotPhase_snd, avgBlochField_apply_two,
      expVVec_apply_zero, expVVec_apply_one, expVVec_apply_two, hcos, hsin, Complex.mul_re,
      Complex.mul_im, hexp_re, hexp_im]
    have hcs := Real.sin_sq_add_cos_sq θ
    linear_combination (P.bParam / 2) * (X.2 0 * (X.1.re + A0.re) + X.2 1 * (X.1.im + A0.im)) *
      hcs

/-- Solutions of the averaged system `\eqref{aveq}` transform equivariantly under `rotPhase θ`
(Remark `\ref{runif}`). -/
theorem isAveragedODESol_rotPhase {P : MBEParams} {A0 : ℂ} {M : ℝ → ℂ}
    {S : ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsAveragedODESol P A0 M S) (θ : ℝ) :
    IsAveragedODESol P (Complex.exp (Complex.I * (θ : ℂ)) * A0)
      (fun t ↦ (rotPhase θ (M t, S t)).1) (fun t ↦ (rotPhase θ (M t, S t)).2) := by
  let L : (ℂ × EuclideanSpace ℝ (Fin 3)) →L[ℝ] (ℂ × EuclideanSpace ℝ (Fin 3)) :=
    { toFun := rotPhase θ
      map_add' := fun X Y ↦ Prod.ext (by simp [rotPhase, mul_add])
        (euclid3_ext' (by simp [rotPhase, expVVec_apply_zero]; ring)
          (by simp [rotPhase, expVVec_apply_one]; ring)
          (by simp [rotPhase, expVVec_apply_two]))
      map_smul' := fun r X ↦ Prod.ext (by simp [rotPhase, Complex.real_smul, mul_left_comm])
        (euclid3_ext' (by simp [rotPhase, expVVec_apply_zero]; ring)
          (by simp [rotPhase, expVVec_apply_one]; ring)
          (by simp [rotPhase, expVVec_apply_two]))
      cont := by
        refine Continuous.prodMk (continuous_const.mul continuous_fst) ?_
        refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
        have hp (k : Fin 3) : Continuous fun X : ℂ × EuclideanSpace ℝ (Fin 3) ↦ X.2 k :=
          (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp continuous_snd
        fin_cases i
        · change Continuous fun X : ℂ × EuclideanSpace ℝ (Fin 3) ↦
            expVVec 1 (-θ) X.2 0
          simp_rw [expVVec_apply_zero]; fun_prop
        · change Continuous fun X : ℂ × EuclideanSpace ℝ (Fin 3) ↦
            expVVec 1 (-θ) X.2 1
          simp_rw [expVVec_apply_one]; fun_prop
        · change Continuous fun X : ℂ × EuclideanSpace ℝ (Fin 3) ↦
            expVVec 1 (-θ) X.2 2
          simp_rw [expVVec_apply_two]; fun_prop }
  have hAvg := (isAveragedODESol_iff P A0 M S).mp h
  rw [isAveragedODESol_iff]
  refine ⟨L.continuous.comp_continuousOn (hAvg.1.prodMk hAvg.2.1) |>.fst,
    L.continuous.comp_continuousOn (hAvg.1.prodMk hAvg.2.1) |>.snd, fun t ht ↦ ?_⟩
  have hd := L.hasFDerivAt.comp_hasDerivWithinAt t (hAvg.2.2 t ht)
  refine hd.congr_deriv ?_
  change rotPhase θ (P.p • avgField P A0 (M t, S t)) = P.p • avgField P
    (Complex.exp (Complex.I * (θ : ℂ)) * A0) (rotPhase θ (M t, S t))
  rw [avgField_rotPhase]
  exact L.map_smul P.p _

/-- Harmonic states transform equivariantly under `rotPhase θ` (Remark `\ref{runif}`). -/
theorem isHarmonicState_rotPhase_iff {P : MBEParams} {A0 M : ℂ}
    {S : EuclideanSpace ℝ (Fin 3)} (θ : ℝ) :
    IsHarmonicState P A0 M S ↔
      IsHarmonicState P (Complex.exp (Complex.I * (θ : ℂ)) * A0)
        (rotPhase θ (M, S)).1 (rotPhase θ (M, S)).2 := by
  rw [isHarmonicState_def, isHarmonicState_def, mem_blochBall_iff, mem_blochBall_iff,
    rotPhase_snd, norm_expVVec, show ((rotPhase θ (M, S)).1, expVVec 1 (-θ) S) = rotPhase θ (M, S)
      from rfl, avgField_rotPhase]
  refine and_congr Iff.rfl ⟨fun h ↦ Prod.ext ?_ ?_, fun h ↦ Prod.ext ?_ ?_⟩
  · have h1 := congrArg Prod.fst h
    rw [rotPhase_fst, h1]
    simp
  · have h2 := congrArg Prod.snd h
    rw [rotPhase_snd, h2]
    exact euclid3_ext' (by simp [expVVec_apply_zero]) (by simp [expVVec_apply_one])
      (by simp [expVVec_apply_two])
  · have h1 := congrArg Prod.fst h
    simp only [rotPhase_fst, Prod.fst_zero, mul_eq_zero, Complex.exp_ne_zero, false_or] at h1
    exact h1
  · have h2 := congrArg Prod.snd h
    simp only [rotPhase_snd, Prod.snd_zero] at h2
    have hback := congrArg (expVVec 1 θ) h2
    rw [expVVec_expVVec_neg] at hback
    rw [hback]
    exact euclid3_ext' (by simp [expVVec_apply_zero]) (by simp [expVVec_apply_one])
      (by simp [expVVec_apply_two])

/-- Counterexample to the literal $e^{V_1\theta}$ sign in Remark `\ref{runif}`
(`lines 1175–1188`): with unit parameters, `A0 = 1`, `X = (-1, (-1, 0, 0)) ∈ Z^r_2`, and
`θ = π / 2`, the rotated state `(e^{iθ} M, e^{V_1 θ} S) = (-i, (0, 1, 0))` fails `avgField`
equivariance, is not a harmonic state for `e^{iθ} A0 = i`, and its constant curve does not
solve `\eqref{aveq}`. -/
theorem rotPhase_positive_sign_counterexample :
    ∃ (P : MBEParams) (A0 : ℂ) (θ : ℝ) (X : ℂ × EuclideanSpace ℝ (Fin 3)),
      0 < P.p ∧ P.Omega = P.omega ∧
      IsHarmonicState P A0 X.1 X.2 ∧
      avgField P (Complex.exp (Complex.I * (θ : ℂ)) * A0)
        (Complex.exp (Complex.I * (θ : ℂ)) * X.1, expVVec 1 θ X.2) ≠ 0 ∧
      ¬ IsHarmonicState P (Complex.exp (Complex.I * (θ : ℂ)) * A0)
        (Complex.exp (Complex.I * (θ : ℂ)) * X.1) (expVVec 1 θ X.2) ∧
      ¬ IsAveragedODESol P (Complex.exp (Complex.I * (θ : ℂ)) * A0)
        (fun _ ↦ Complex.exp (Complex.I * (θ : ℂ)) * X.1) (fun _ ↦ expVVec 1 θ X.2) := by
  let P : MBEParams :=
    { Omega := 1, omega := 1, c := 1, hbar := 1, p := 1, gamma := 1
      Omega_pos := one_pos, omega_pos := one_pos, c_pos := one_pos, hbar_pos := one_pos,
      gamma_pos := one_pos }
  let A0 : ℂ := 1
  let θ : ℝ := Real.pi / 2
  let X := branchTwoPoint P A0 0
  have hstat : IsHarmonicState P A0 X.1 X.2 := by
    have hmem : X ∈ harmonicBranchTwo P A0 := by
      rw [branchTwoPoint_mem_harmonicBranchTwo_iff one_ne_zero _]
      · simp [betaR_def, P, MBEParams.alphaR_def, MBEParams.gamma1_def, MBEParams.kappa1_def, A0]
      · simp [P, MBEParams.alphaR_def, MBEParams.gamma1_def, MBEParams.kappa1_def, A0]
    exact (isHarmonicState_iff_mem_union one_ne_zero A0 X.1 X.2).mpr (Or.inr hmem)
  have hexp : Complex.exp (Complex.I * (θ : ℂ)) = Complex.I := by
    rw [mul_comm, Complex.exp_ofReal_mul_I]
    simp [θ, Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hS1 : expVVec 1 θ X.2 1 = 1 := by
    simp [expVVec_apply_one, θ, Real.cos_pi_div_two, Real.sin_pi_div_two, X, P,
      MBEParams.alphaR_def, MBEParams.gamma1_def, MBEParams.kappa1_def, A0]
  have havg_ne : avgField P (Complex.exp (Complex.I * (θ : ℂ)) * A0)
      (Complex.exp (Complex.I * (θ : ℂ)) * X.1, expVVec 1 θ X.2) ≠ 0 := by
    intro h0
    have him := congrArg (fun Y : ℂ × EuclideanSpace ℝ (Fin 3) ↦ Y.1.im) h0
    have hX1 : X.1 = -1 := by simp [X, A0]
    rw [avgField_fst, avgMaxwellField_im, hexp, hX1, hS1] at him
    have hg1 : P.gamma1 = 1 := by simp [P, MBEParams.gamma1_def]
    have hk1 : P.kappa1 = 1 := by simp [P, MBEParams.kappa1_def]
    rw [hg1, hk1] at him
    norm_num at him
  refine ⟨P, A0, θ, X, one_pos, rfl, hstat, havg_ne, ?_, ?_⟩
  · intro hbad
    exact havg_ne hbad.avgField_eq_zero
  · intro hode
    have hd1 := ((isAveragedODESol_iff P (Complex.exp (Complex.I * (θ : ℂ)) * A0)
      (fun _ ↦ Complex.exp (Complex.I * (θ : ℂ)) * X.1) (fun _ ↦ expVVec 1 θ X.2)).mp hode).2.2
      0 le_rfl
    have hd2 : HasDerivWithinAt (fun _ : ℝ ↦
        (Complex.exp (Complex.I * (θ : ℂ)) * X.1, expVVec 1 θ X.2))
        (0 : ℂ × EuclideanSpace ℝ (Fin 3)) (Ici 0) 0 :=
      (hasDerivAt_const 0 _).hasDerivWithinAt
    have heq := (uniqueDiffWithinAt_Ici 0).eq_deriv (Ici 0) hd1 hd2
    have hP : P.p = 1 := rfl
    rw [hP, one_smul] at heq
    exact havg_ne heq

end HarmonicStates

end Papers.arxiv_2603_18772
