module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomoki Yamagami, Mikio Hasegawa, Takatomo
   Mihana, Ryoichi Horisaki, Atsushi Uchida, "Autocorrelation effects in a stochastic-process
   model for solving two-armed bandit problems", arXiv:2603.05559 (v2),
   https://arxiv.org/abs/2603.05559. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovProcess.IntertwiningDuality
public import Mathlib.Algebra.Order.Floor.Ring

/-!
# Time-Series-Based Decision-Making Model and Two-Valued Markov Signal

This module formalizes Section 2 and Section 4.1 of Yamagami et al. (`arXiv:2603.05559v2`),
defining:

1. **Two-armed bandit tug-of-war decision rule**: arm selection by comparing the driving signal
   $s_n$ with the integer threshold $\theta_n \in \{-N, \dots, N\}$ (`selectArm`), unit-step
   clamped threshold updates (`updateThreshold`), and reduction of the laser-chaos threshold
   adjuster (`updateThresholdAdjuster`) under $k = \alpha = \Delta = \Omega = 1$.
2. **Threshold state space and two-valued Markov signal**: canonical bijection between
   `ThresholdState N := Fin (2 * N + 1)` and $\{-N, \dots, N\} \subset \mathbb{Z}$, the
   two-valued signal $s_n \in \{\pm x\}$ (`signalVal`), switching probability
   $\gamma = (1 - \lambda)/2$ (`switchingProb`), lag-1 autocorrelation identity
   $\mathbb{E}[s_n s_{n+1}] / \mathbb{E}[s_n^2] = 1 - 2\gamma$, and upward threshold transition
   probability $q(\sigma, i)$ (`upwardProb`).

## Main declarations

* `Papers.arxiv_2603_05559.Arm`, `Papers.arxiv_2603_05559.selectArm`,
  `Papers.arxiv_2603_05559.updateThreshold`,
  `Papers.arxiv_2603_05559.updateThresholdAdjuster`,
  `Papers.arxiv_2603_05559.laser_chaos_reduction`.
* `Papers.arxiv_2603_05559.ThresholdState`, `Papers.arxiv_2603_05559.thresholdVal`,
  `Papers.arxiv_2603_05559.thresholdOfInt`, `Papers.arxiv_2603_05559.thresholdStateEquiv`.
* `Papers.arxiv_2603_05559.signalVal`, `Papers.arxiv_2603_05559.switchingProb`,
  `Papers.arxiv_2603_05559.autocorrelationOfGamma`,
  `Papers.arxiv_2603_05559.autocorrelation_eq_one_sub_two_mul_gamma`,
  `Papers.arxiv_2603_05559.signalMatrix`, `Papers.arxiv_2603_05559.signalRowMatrix`,
  `Papers.arxiv_2603_05559.isStochasticMatrix_signalRowMatrix`,
  `Papers.arxiv_2603_05559.upwardProb`.

## Source correspondence

* `00_tsdm.tex` (`arXiv:2603.05559v2`):
  * `\label{modeling:subsec:signal}` (Step 1, Eqs. `\label{modeling:eq:updateA}`): `Arm`,
    `selectArm`, `updateThreshold`,
    `updateThreshold_mem_Icc`.
  * `\label{modeling:subsec:stochastic}` (Eqs. `\label{stochastic:eq:gamma}`, (5)): `signalVal`,
    `switchingProb`, `autocorrelationOfGamma`,
    `autocorrelation_eq_one_sub_two_mul_gamma`, `selectArm_signalVal_true_iff`,
    `selectArm_signalVal_false_iff`.
  * `\label{methods:subsec:laser}` (Eqs. (12)): `updateThresholdAdjuster`, `laser_chaos_reduction`.
  * `\label{methods:subsec:details}` (Eqs. `\label{methods:eq:q}`, (24)):
    `upwardProb`, `signalMatrix`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2603_05559

/-! ### 1. Two-armed bandit arms, selection rule, and threshold updates -/

/-- The two arms $A$ and $B$ of the two-armed bandit environment. -/
inductive Arm : Type
  | A : Arm
  | B : Arm
  deriving DecidableEq, Repr

instance : Fintype Arm where
  elems := {.A, .B}
  complete a := by cases a <;> simp

/-- Winning probability $p_{a} \in [0, 1]$ associated with arm $a \in \{A, B\}$. -/
def Arm.winProb (pA pB : ℝ) : Arm → ℝ
  | .A => pA
  | .B => pB

@[simp]
lemma Arm.winProb_A (pA pB : ℝ) : Arm.A.winProb pA pB = pA := rfl

@[simp]
lemma Arm.winProb_B (pA pB : ℝ) : Arm.B.winProb pA pB = pB := rfl

/-- Step 1 arm-selection rule: choose arm $A$ if $s_n \ge \theta_n$, and arm $B$ otherwise. -/
noncomputable def selectArm (s θ : ℝ) : Arm :=
  if s ≥ θ then .A else .B

/-- Definitional equality for `selectArm`. -/
theorem selectArm_def (s θ : ℝ) : selectArm s θ = if s ≥ θ then .A else .B := rfl

@[simp]
lemma selectArm_of_ge {s θ : ℝ} (h : θ ≤ s) : selectArm s θ = .A := by
  simp [selectArm, h]

@[simp]
lemma selectArm_of_lt {s θ : ℝ} (h : s < θ) : selectArm s θ = .B := by
  simp [selectArm, not_le.mpr h]

lemma selectArm_eq_A_iff (s θ : ℝ) : selectArm s θ = .A ↔ θ ≤ s := by
  simp [selectArm]

lemma selectArm_eq_B_iff (s θ : ℝ) : selectArm s θ = .B ↔ s < θ := by
  simp [selectArm]

/-- Step 3 clamped unit-step threshold update rule (`\label{modeling:eq:updateA}` and
`\label{modeling:eq:updateB}`), keeping $\theta_{n+1} \in \{-N, \dots, N\}$. -/
def updateThreshold (N : ℕ) (a : Arm) (win : Bool) (θ : ℤ) : ℤ :=
  match a with
  | .A => if win then max (θ - 1) (-(N : ℤ)) else min (θ + 1) (N : ℤ)
  | .B => if win then min (θ + 1) (N : ℤ) else max (θ - 1) (-(N : ℤ))

/-- Definitional equality for `updateThreshold`. -/
theorem updateThreshold_def (N : ℕ) (a : Arm) (win : Bool) (θ : ℤ) :
    updateThreshold N a win θ =
      match a with
      | .A => if win then max (θ - 1) (-(N : ℤ)) else min (θ + 1) (N : ℤ)
      | .B => if win then min (θ + 1) (N : ℤ) else max (θ - 1) (-(N : ℤ)) :=
  rfl

@[simp]
lemma updateThreshold_A_win (N : ℕ) (θ : ℤ) :
    updateThreshold N .A true θ = max (θ - 1) (-(N : ℤ)) := rfl

@[simp]
lemma updateThreshold_A_lose (N : ℕ) (θ : ℤ) :
    updateThreshold N .A false θ = min (θ + 1) (N : ℤ) := rfl

@[simp]
lemma updateThreshold_B_win (N : ℕ) (θ : ℤ) :
    updateThreshold N .B true θ = min (θ + 1) (N : ℤ) := rfl

@[simp]
lemma updateThreshold_B_lose (N : ℕ) (θ : ℤ) :
    updateThreshold N .B false θ = max (θ - 1) (-(N : ℤ)) := rfl

/-- The threshold update preserves membership in $\{-N, \dots, N\}$. -/
theorem updateThreshold_mem_Icc (N : ℕ) (a : Arm) (win : Bool) {θ : ℤ}
    (hθ : -(N : ℤ) ≤ θ ∧ θ ≤ N) :
    -(N : ℤ) ≤ updateThreshold N a win θ ∧ updateThreshold N a win θ ≤ N := by
  cases a <;> cases win <;> simp only [updateThreshold_A_win, updateThreshold_A_lose,
    updateThreshold_B_win, updateThreshold_B_lose] <;> omega

/-- General threshold adjuster update rule (`\label{modeling:eq:TAA}` and
`\label{modeling:eq:TAB}`) from the laser-chaos-based decision maker with memory $\alpha$,
win step $\Delta$, and loss step $\Omega$. -/
noncomputable def updateThresholdAdjuster (N : ℕ) (α Δ Ω : ℝ) (a : Arm) (win : Bool)
    (ta : ℝ) : ℝ :=
  match a with
  | .A => if win then max (α * ta - Δ) (-(N : ℝ)) else min (α * ta + Ω) (N : ℝ)
  | .B => if win then min (α * ta + Δ) (N : ℝ) else max (α * ta - Ω) (-(N : ℝ))

/-- Definitional equality for `updateThresholdAdjuster`. -/
theorem updateThresholdAdjuster_def (N : ℕ) (α Δ Ω : ℝ) (a : Arm) (win : Bool) (ta : ℝ) :
    updateThresholdAdjuster N α Δ Ω a win ta =
      match a with
      | .A => if win then max (α * ta - Δ) (-(N : ℝ)) else min (α * ta + Ω) (N : ℝ)
      | .B => if win then min (α * ta + Δ) (N : ℝ) else max (α * ta - Ω) (-(N : ℝ)) :=
  rfl

/-- Under $k = \alpha = \Delta = \Omega = 1$ and integer initial adjuster $\mathrm{TA}_1 = 0$, the
laser-chaos threshold adjuster update coincides exactly with the integer threshold update. -/
theorem laser_chaos_reduction (N : ℕ) (a : Arm) (win : Bool) (θ : ℤ) :
    updateThresholdAdjuster N 1 1 1 a win (θ : ℝ) = (updateThreshold N a win θ : ℝ) := by
  cases a <;> cases win <;>
    simp [updateThresholdAdjuster_def, Int.cast_max, Int.cast_min]

/-! ### 2. Threshold state space `{-N, ..., N}` -/

/-- Canonical index type `Fin (2 * N + 1)` representing threshold levels $\{-N, \dots, N\}$. -/
abbrev ThresholdState (N : ℕ) : Type := Fin (2 * N + 1)

/-- Integer threshold value $i \in \{-N, \dots, N\}$ corresponding to
index `k : Fin (2 * N + 1)`. -/
def thresholdVal (N : ℕ) (k : ThresholdState N) : ℤ :=
  (k : ℤ) - (N : ℤ)

/-- Definitional equality for `thresholdVal`. -/
theorem thresholdVal_def (N : ℕ) (k : ThresholdState N) :
    thresholdVal N k = (k : ℤ) - (N : ℤ) := rfl

/-- Bounds `-(N : ℤ) ≤ thresholdVal N k ≤ N`. -/
theorem thresholdVal_mem_Icc (N : ℕ) (k : ThresholdState N) :
    -(N : ℤ) ≤ thresholdVal N k ∧ thresholdVal N k ≤ N := by
  unfold thresholdVal
  omega

/-- Index in `Fin (2 * N + 1)` corresponding to an integer $i \in \{-N, \dots, N\}$. -/
def thresholdOfInt (N : ℕ) (i : ℤ) (hi : -(N : ℤ) ≤ i ∧ i ≤ N) : ThresholdState N :=
  ⟨(i + N).toNat, by omega⟩

/-- Definitional equality for `thresholdOfInt`. -/
theorem thresholdOfInt_def (N : ℕ) (i : ℤ) (hi : -(N : ℤ) ≤ i ∧ i ≤ N) :
    thresholdOfInt N i hi = ⟨(i + N).toNat, by omega⟩ := rfl

@[simp]
lemma thresholdVal_thresholdOfInt (N : ℕ) (i : ℤ) (hi : -(N : ℤ) ≤ i ∧ i ≤ N) :
    thresholdVal N (thresholdOfInt N i hi) = i := by
  simp only [thresholdVal, thresholdOfInt, Int.toNat_of_nonneg (by omega : 0 ≤ i + N)]
  omega

@[simp]
lemma thresholdOfInt_thresholdVal (N : ℕ) (k : ThresholdState N) :
    thresholdOfInt N (thresholdVal N k) (thresholdVal_mem_Icc N k) = k := by
  ext
  simp only [thresholdVal, thresholdOfInt]
  omega

/-- Canonical equivalence between `ThresholdState N` and `{i : ℤ // -(N : ℤ) ≤ i ∧ i ≤ N}`. -/
def thresholdStateEquiv (N : ℕ) : ThresholdState N ≃ {i : ℤ // -(N : ℤ) ≤ i ∧ i ≤ N} where
  toFun k := ⟨thresholdVal N k, thresholdVal_mem_Icc N k⟩
  invFun x := thresholdOfInt N x.1 x.2
  left_inv := thresholdOfInt_thresholdVal N
  right_inv x := Subtype.ext (thresholdVal_thresholdOfInt N x.1 x.2)

@[simp]
lemma thresholdStateEquiv_apply (N : ℕ) (k : ThresholdState N) :
    (thresholdStateEquiv N k : ℤ) = thresholdVal N k := rfl

@[simp]
lemma thresholdStateEquiv_symm_apply (N : ℕ) (x : {i : ℤ // -(N : ℤ) ≤ i ∧ i ≤ N}) :
    (thresholdStateEquiv N).symm x = thresholdOfInt N x.1 x.2 := rfl

/-- The initial threshold index representing $\theta_1 = 0$. -/
def initialThreshold (N : ℕ) : ThresholdState N :=
  ⟨N, by omega⟩

@[simp]
lemma thresholdVal_initialThreshold (N : ℕ) :
    thresholdVal N (initialThreshold N) = 0 := by
  simp [thresholdVal, initialThreshold]

/-! ### 3. Two-valued Markov signal, autocorrelation, and upward transition rate -/

/-- Joint state space $\{\pm x\} \times \{-N, \dots, N\}$ of the coupled process $(s_n, \theta_n)$,
with `true` encoding $+x$ and `false` encoding $-x$. -/
abbrev JointState (N : ℕ) : Type := ThresholdState N × Bool

/-- Real signal value $\sigma \in \{+x, -x\}$ encoded by `b : Bool`. -/
def signalVal (x : ℝ) (b : Bool) : ℝ :=
  if b then x else -x

/-- Definitional equality for `signalVal`. -/
theorem signalVal_def (x : ℝ) (b : Bool) : signalVal x b = if b then x else -x := rfl

@[simp]
lemma signalVal_true (x : ℝ) : signalVal x true = x := rfl

@[simp]
lemma signalVal_false (x : ℝ) : signalVal x false = -x := rfl

/-- Signal sign-switching probability $\gamma = (1 - \lambda) / 2$ for lag-1 autocorrelation
coefficient $\lambda$. -/
noncomputable def switchingProb (lam : ℝ) : ℝ :=
  (1 - lam) / 2

/-- Definitional equality for `switchingProb`. -/
theorem switchingProb_def (lam : ℝ) : switchingProb lam = (1 - lam) / 2 := rfl

lemma switchingProb_nonneg {lam : ℝ} (hlam : lam ≤ 1) : 0 ≤ switchingProb lam := by
  unfold switchingProb; linarith

lemma switchingProb_le_one {lam : ℝ} (hlam : -1 ≤ lam) : switchingProb lam ≤ 1 := by
  unfold switchingProb; linarith

lemma switchingProb_pos {lam : ℝ} (hlam : lam < 1) : 0 < switchingProb lam := by
  unfold switchingProb; linarith

/-- Lag-1 autocorrelation coefficient $\lambda = 1 - 2\gamma$ in terms of the sign-switching
probability $\gamma$. -/
def autocorrelationOfGamma (γ : ℝ) : ℝ :=
  1 - 2 * γ

/-- Definitional equality for `autocorrelationOfGamma`. -/
theorem autocorrelationOfGamma_def (γ : ℝ) : autocorrelationOfGamma γ = 1 - 2 * γ := rfl

@[simp]
lemma autocorrelationOfGamma_switchingProb (lam : ℝ) :
    autocorrelationOfGamma (switchingProb lam) = lam := by
  unfold autocorrelationOfGamma switchingProb; ring

@[simp]
lemma switchingProb_autocorrelationOfGamma (γ : ℝ) :
    switchingProb (autocorrelationOfGamma γ) = γ := by
  unfold autocorrelationOfGamma switchingProb; ring

/-- For any two-valued signal $s_n \in \{\pm x\}$ ($x \neq 0$) with distribution $w : \mathrm{Bool}
\to \mathbb{R}$ summing to $1$ and Markov switching probability $\gamma$, the lag-1
autocorrelation satisfies $\mathbb{E}[s_n s_{n+1}] / \mathbb{E}[s_n^2] = 1 - 2\gamma$. -/
theorem autocorrelation_eq_one_sub_two_mul_gamma {x γ : ℝ} (hx : x ≠ 0) {w : Bool → ℝ}
    (hw : w true + w false = 1) :
    (w true * (x * ((1 - γ) * x + γ * (-x))) +
        w false * ((-x) * (γ * x + (1 - γ) * (-x)))) /
      (w true * x ^ 2 + w false * (-x) ^ 2) =
      autocorrelationOfGamma γ := by
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
  have hden : w true * x ^ 2 + w false * (-x) ^ 2 = x ^ 2 := by
    calc
      w true * x ^ 2 + w false * (-x) ^ 2 = (w true + w false) * x ^ 2 := by ring
      _ = 1 * x ^ 2 := by rw [hw]
      _ = x ^ 2 := one_mul _
  have hnum :
      w true * (x * ((1 - γ) * x + γ * (-x))) +
        w false * ((-x) * (γ * x + (1 - γ) * (-x))) = (1 - 2 * γ) * x ^ 2 := by
    calc
      w true * (x * ((1 - γ) * x + γ * (-x))) +
          w false * ((-x) * (γ * x + (1 - γ) * (-x)))
        = (w true + w false) * ((1 - 2 * γ) * x ^ 2) := by ring
      _ = 1 * ((1 - 2 * γ) * x ^ 2) := by rw [hw]
      _ = (1 - 2 * γ) * x ^ 2 := one_mul _
  rw [hnum, hden, mul_div_cancel_right₀ _ hx2, autocorrelationOfGamma_def]

/-- Column-stochastic $2 \times 2$ transition matrix $\Gamma$ of the two-valued Markov signal
(`Eq. (24)`), indexed by `Bool`. -/
def signalMatrix (γ : ℝ) : Matrix Bool Bool ℝ :=
  Matrix.of fun τ σ ↦ if τ = σ then 1 - γ else γ

/-- Definitional equality for `signalMatrix`. -/
theorem signalMatrix_def (γ : ℝ) :
    signalMatrix γ = Matrix.of fun τ σ ↦ if τ = σ then 1 - γ else γ := rfl

@[simp]
lemma signalMatrix_apply (γ : ℝ) (τ σ : Bool) :
    signalMatrix γ τ σ = if τ = σ then 1 - γ else γ := rfl

/-- Row-stochastic transition matrix $\Gamma^{\mathsf{T}}$ of the two-valued Markov signal. -/
def signalRowMatrix (γ : ℝ) : Matrix Bool Bool ℝ :=
  (signalMatrix γ)ᵀ

/-- Definitional equality for `signalRowMatrix`. -/
theorem signalRowMatrix_def (γ : ℝ) : signalRowMatrix γ = (signalMatrix γ)ᵀ := rfl

@[simp]
lemma signalRowMatrix_apply (γ : ℝ) (σ τ : Bool) :
    signalRowMatrix γ σ τ = if τ = σ then 1 - γ else γ := rfl

/-- `signalRowMatrix γ` is a row-stochastic matrix whenever $0 \le \gamma \le 1$. -/
theorem isStochasticMatrix_signalRowMatrix {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    ProbabilityTheory.IsStochasticMatrix (signalRowMatrix γ) := by
  refine ⟨fun σ τ ↦ ?_, fun σ ↦ ?_⟩
  · cases σ <;> cases τ <;> simp <;> linarith
  · cases σ <;> simp

/-- Upward threshold transition probability $q(\sigma, i)$: equal to
$1 - p_A$ when $\sigma > i$ (arm $A$ selected and loses), and $p_B$ when $\sigma < i$ (arm $B$
selected and wins). -/
noncomputable def upwardProb (x pA pB : ℝ) (σ : Bool) (i : ℤ) : ℝ :=
  if signalVal x σ > (i : ℝ) then 1 - pA else pB

/-- Definitional equality for `upwardProb`. -/
theorem upwardProb_def (x pA pB : ℝ) (σ : Bool) (i : ℤ) :
    upwardProb x pA pB σ i = if signalVal x σ > (i : ℝ) then 1 - pA else pB := rfl

lemma upwardProb_nonneg {x pA pB : ℝ} (hpA1 : pA ≤ 1) (hpB0 : 0 ≤ pB) (σ : Bool) (i : ℤ) :
    0 ≤ upwardProb x pA pB σ i := by
  unfold upwardProb
  split_ifs <;> linarith

lemma upwardProb_le_one {x pA pB : ℝ} (hpA0 : 0 ≤ pA) (hpB1 : pB ≤ 1) (σ : Bool) (i : ℤ) :
    upwardProb x pA pB σ i ≤ 1 := by
  unfold upwardProb
  split_ifs <;> linarith

/-! ### 4. Integer-floor threshold inequalities for non-integer `x ∈ (0, N) \ ℕ` -/

/-- For $x \in (0, N) \setminus \mathbb{N}$, $\lfloor x \rfloor < x$. -/
theorem floor_lt_of_not_nat {x : ℝ} (hx0 : 0 < x) (hx_nat : ∀ k : ℕ, x ≠ k) :
    (⌊x⌋ : ℝ) < x := by
  refine lt_of_le_of_ne (Int.floor_le x) fun h ↦ ?_
  have h0 : 0 ≤ ⌊x⌋ := Int.floor_nonneg.mpr hx0.le
  refine hx_nat ⌊x⌋.toNat ?_
  have hcast : ((⌊x⌋.toNat : ℕ) : ℝ) = (⌊x⌋ : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg h0
  rw [hcast, h]

/-- For $x \in (0, N) \setminus \mathbb{N}$, $\lfloor x \rfloor \le N - 1$. -/
theorem floor_le_pred_of_mem_Ioo {N : ℕ} {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) N) :
    ⌊x⌋ ≤ (N : ℤ) - 1 := by
  have hlt : ⌊x⌋ < (N : ℤ) := Int.floor_lt.mpr hx.2
  omega

/-- Under $+x$ ($x \in (0, N) \setminus \mathbb{N}$), arm $A$ is selected iff
$i \le \lfloor x \rfloor$. -/
theorem selectArm_signalVal_true_iff {N : ℕ} {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) N)
    (hx_nat : ∀ k : ℕ, x ≠ k) (i : ℤ) :
    selectArm (signalVal x true) (i : ℝ) = .A ↔ i ≤ ⌊x⌋ := by
  rw [selectArm_eq_A_iff, signalVal_true]
  constructor
  · intro hi
    by_contra hlt
    push Not at hlt
    have h1 : (⌊x⌋ + 1 : ℤ) ≤ i := by omega
    have h2 : (⌊x⌋ : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast h1
    linarith [Int.lt_floor_add_one x]
  · intro hi
    have h2 : (i : ℝ) ≤ (⌊x⌋ : ℝ) := by exact_mod_cast hi
    linarith [floor_lt_of_not_nat hx.1 hx_nat]

/-- Under $-x$ ($x \in (0, N) \setminus \mathbb{N}$), arm $A$ is selected iff
$i \le -\lfloor x \rfloor - 1$. -/
theorem selectArm_signalVal_false_iff {N : ℕ} {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) N)
    (hx_nat : ∀ k : ℕ, x ≠ k) (i : ℤ) :
    selectArm (signalVal x false) (i : ℝ) = .A ↔ i ≤ -⌊x⌋ - 1 := by
  rw [selectArm_eq_A_iff, signalVal_false]
  constructor
  · intro hi
    by_contra hlt
    push Not at hlt
    have h1 : -⌊x⌋ ≤ i := by omega
    have h2 : -(⌊x⌋ : ℝ) ≤ (i : ℝ) := by exact_mod_cast h1
    linarith [floor_lt_of_not_nat hx.1 hx_nat]
  · intro hi
    have h1 : i + 1 ≤ -⌊x⌋ := by omega
    have h2 : (i : ℝ) + 1 ≤ -(⌊x⌋ : ℝ) := by exact_mod_cast h1
    linarith [Int.lt_floor_add_one x]

end Papers.arxiv_2603_05559
