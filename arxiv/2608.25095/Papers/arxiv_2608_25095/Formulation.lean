module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoang T. Nguyen, Shaohui Liu, Reetam Sen
   Biswas, Varsha Pendyala, Nurali Virani, Deepjyoti Deka, Priya L. Donti, "Scalable
   Self-Supervised Learning for Multiphase AC-OPF in Distribution Systems with Topology
   Reconfiguration", arXiv:2608.25095 (v2), https://arxiv.org/abs/2608.25095v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Block

/-!
# Multiphase AC-OPF Formulation, Clip Layer, and Self-Supervised Loss

Formalizes Section II (AC-OPF formulation), Section III.B (Algorithm 1: Clip layer), Section III.E
(self-supervised penalty training loss), and Section IV.A (evaluation metrics) of
`arXiv:2608.25095v2`.

## Main declarations

* `Papers.arxiv_2608_25095.AdmittanceBlocks`: Partitioned nodal admittance matrix
  $\mathbf{Y}(\mathbf{z})$ split into load-bus ($\mathcal{P}$) and slack-bus ($\Phi_0$) blocks.
* `Papers.arxiv_2608_25095.operationCost`, `curtailmentCost`, `acOpfObjective`: Operation cost
  $C_1$, DER curtailment cost $C_2$, and weighted AC-OPF objective `(1a)`.
* `Papers.arxiv_2608_25095.nodalCurrent`, `PowerBalance`, `substationPower`: Kirchhoff current
  law `(1b)`, nodal complex power balance `(1c)`, and substation apparent power `(1d)`.
* `Papers.arxiv_2608_25095.SubstationLimit`, `VoltageLimit`, `DerActiveBoxLimit`,
  `DerReactiveBoxLimit`, `DerAvailLimit`, `DerApparentLimit`, `branchCurrent`,
  `BranchCurrentLimit`, `AngleDiffLimit`, `AcOpfFeasible`: Operational limits `(1e)`–`(1m)` and
  full AC-OPF feasibility predicate (`prob:ac-opf`).
* `Papers.arxiv_2608_25095.angleDiffLimit_iff_pair`: Equivalence between the two-sided
  angle-difference constraint `(1m)` and the one-sided linear pair `(12)` in Appendix D.
* `Papers.arxiv_2608_25095.clipLayer`, `clipLayer_mem_derFeasibleSet`: Three-stage DER
  projection layer $\mathrm{CLIP}$ (Algorithm 1) and its feasibility guarantee into $\mathcal{F}$.
* `Papers.arxiv_2608_25095.convex_derFeasibleSet`, `isClosed_derFeasibleSet`,
  `isCompact_derFeasibleSet`, `zero_mem_derFeasibleSet`: Convexity, closedness, compactness, and
  nonemptiness of the DER feasible set $\mathcal{F}$.
* `Papers.arxiv_2608_25095.l2ViolationPenalty`, `l2ViolationPenalty_eq_sq_norm`, `trainingLoss`,
  `powerFlowResidual`, `maxViolation`, `maxViolationOf`: Penalty $c(\mathbf{x})$, self-supervised
  minibatch loss $\mathcal{L}(\theta)$ `(5)`, power-flow residual $R_{\mathrm{pf}}$, and
  evaluation metrics.

## Source correspondence

* `prob:ac-opf`, `eq:obj`–`eq:angle_lim` (`main.tex:174-195`): AC-OPF objective and constraints.
* `sec:clip_layer`, `alg:clip_layer` (`main.tex:222-249`): Three-stage DER clip layer.
* `sec:loss`, `eq:training_loss` (`main.tex:398-418`): Penalty-based self-supervised loss.
* `eq:angle_pair` (`appendix.tex:128-133`): Reformulation of angle-difference limits.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2608_25095

open scoped BigOperators ComplexConjugate

/-! ### Elementwise Clipping and Positive Part -/

section ScalarHelpers

/-- Scalar clipping onto the interval $[l, u]$, defined as $\min(\max(x, l), u)$. -/
def scalarClip (x l u : ℝ) : ℝ := min (max x l) u

@[simp] lemma scalarClip_def (x l u : ℝ) : scalarClip x l u = min (max x l) u := by rfl

/-- When $l \le u$, `scalarClip x l u` is bounded below by $l$. -/
lemma le_scalarClip_of_le {x l u : ℝ} (h : l ≤ u) : l ≤ scalarClip x l u :=
  le_min (le_max_right x l) h

/-- `scalarClip x l u` is always bounded above by $u$. -/
lemma scalarClip_le {x l u : ℝ} : scalarClip x l u ≤ u := min_le_right (max x l) u

/-- When $x \in [l, u]$, `scalarClip x l u = x`. -/
lemma scalarClip_eq_self {x l u : ℝ} (hl : l ≤ x) (hu : x ≤ u) : scalarClip x l u = x := by
  simp [scalarClip_def, max_eq_left hl, min_eq_left hu]

/-- Symmetric clipping onto $[-c, c]$ with $c \ge 0$ bounds the absolute value by $c$. -/
lemma abs_scalarClip_le {x c : ℝ} (hc : 0 ≤ c) : |scalarClip x (-c) c| ≤ c :=
  abs_le.mpr ⟨le_scalarClip_of_le (by linarith), scalarClip_le⟩

/-- Symmetric clipping onto $[-c, c]$ with $c \ge 0$ bounds the square by $c^2$. -/
lemma sq_scalarClip_le {x c : ℝ} (hc : 0 ≤ c) : (scalarClip x (-c) c) ^ 2 ≤ c ^ 2 := by
  rw [sq_le_sq, abs_of_nonneg hc]; exact abs_scalarClip_le hc

/-- If $l \le 0 \le u$, $x \in [l, u]$, and $c \ge 0$, then clipping $x$ onto $[-c, c]$ remains
in $[l, u]$. -/
lemma scalarClip_mem_of_nonpos_nonneg {x l u c : ℝ}
    (hl0 : l ≤ 0) (hu0 : 0 ≤ u) (hl : l ≤ x) (hu : x ≤ u) (hc : 0 ≤ c) :
    l ≤ scalarClip x (-c) c ∧ scalarClip x (-c) c ≤ u := by
  rw [scalarClip_def]
  exact ⟨le_min (le_trans hl (le_max_left x (-c))) (le_trans hl0 hc),
         le_trans (min_le_left (max x (-c)) c) (max_le hu (by linarith))⟩

/-- Elementwise vector clipping $\mathrm{clip}(\mathbf{x}, \mathbf{l}, \mathbf{u})$. -/
def vecClip {n : ℕ} (x l u : Fin n → ℝ) : Fin n → ℝ := fun i ↦ scalarClip (x i) (l i) (u i)

@[simp] lemma vecClip_apply {n : ℕ} (x l u : Fin n → ℝ) (i : Fin n) :
    vecClip x l u i = scalarClip (x i) (l i) (u i) := by rfl

/-- Scalar positive part $[x]_+ = \max(x, 0)$. -/
def posPart (x : ℝ) : ℝ := max x 0

@[simp] lemma posPart_def (x : ℝ) : posPart x = max x 0 := by rfl

/-- `posPart x` is always nonnegative. -/
lemma posPart_nonneg (x : ℝ) : 0 ≤ posPart x := le_max_right x 0

/-- Elementwise positive part $[\mathbf{x}]_+$. -/
def vecPosPart {n : ℕ} (x : Fin n → ℝ) : Fin n → ℝ := fun i ↦ posPart (x i)

@[simp] lemma vecPosPart_apply {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    vecPosPart x i = posPart (x i) := by rfl

end ScalarHelpers

/-! ### Section II: AC-OPF Formulation -/

section AcOpfFormulation

/-- Partitioned nodal admittance matrix
$\mathbf{Y}(\mathbf{z}) =
\begin{bmatrix} \mathbf{Y}_{LL}(\mathbf{z}) & \mathbf{Y}_{L0}(\mathbf{z}) \\
\mathbf{Y}_{0L}(\mathbf{z}) & \mathbf{Y}_{00} \end{bmatrix}$
for $N_p$ non-slack phase nodes and $N_0$ slack-bus phases. -/
@[ext]
structure AdmittanceBlocks (N_p N_0 : ℕ) where
  /-- Load-to-load nodal admittance block $\mathbf{Y}_{LL}(\mathbf{z})$. -/
  yLL : Matrix (Fin N_p) (Fin N_p) ℂ
  /-- Load-to-slack nodal admittance block $\mathbf{Y}_{L0}(\mathbf{z})$. -/
  yL0 : Matrix (Fin N_p) (Fin N_0) ℂ
  /-- Slack-to-load nodal admittance block $\mathbf{Y}_{0L}(\mathbf{z})$. -/
  y0L : Matrix (Fin N_0) (Fin N_p) ℂ
  /-- Slack-to-slack nodal admittance block $\mathbf{Y}_{00}$. -/
  y00 : Matrix (Fin N_0) (Fin N_0) ℂ

/-- Full block nodal admittance matrix $\mathbf{Y}(\mathbf{z})$ on `Fin N_p ⊕ Fin N_0`. -/
def AdmittanceBlocks.toBlockMatrix {N_p N_0 : ℕ} (Y : AdmittanceBlocks N_p N_0) :
    Matrix (Fin N_p ⊕ Fin N_0) (Fin N_p ⊕ Fin N_0) ℂ :=
  Matrix.fromBlocks Y.yLL Y.yL0 Y.y0L Y.y00

lemma AdmittanceBlocks.toBlockMatrix_def {N_p N_0 : ℕ} (Y : AdmittanceBlocks N_p N_0) :
    Y.toBlockMatrix = Matrix.fromBlocks Y.yLL Y.yL0 Y.y0L Y.y00 := by rfl

/-- Full nodal voltage vector combining non-slack phase voltages $\mathbf{v}$ and slack-bus
voltages $\mathbf{v}_0$ on `Fin N_p ⊕ Fin N_0`. -/
def fullBusVoltage {N_p N_0 : ℕ} (v : Fin N_p → ℂ) (v0 : Fin N_0 → ℂ) :
    Fin N_p ⊕ Fin N_0 → ℂ := Sum.elim v v0

@[simp] lemma fullBusVoltage_inl {N_p N_0 : ℕ} (v : Fin N_p → ℂ) (v0 : Fin N_0 → ℂ) (n : Fin N_p) :
    fullBusVoltage v v0 (Sum.inl n) = v n := by rfl

@[simp] lemma fullBusVoltage_inr {N_p N_0 : ℕ} (v : Fin N_p → ℂ) (v0 : Fin N_0 → ℂ) (φ : Fin N_0) :
    fullBusVoltage v v0 (Sum.inr φ) = v0 φ := by rfl

/-- Aggregate active power $p_j^{\mathrm{der}} = \sum_{\phi \in \Phi_j} p_{j,\phi}^{\mathrm{der}}$
of DER unit $j \in \mathcal{D}$, where `unitOf k` identifies the DER unit of control index `k`. -/
def derUnitActivePower {N_d N_c : ℕ} (unitOf : Fin N_c → Fin N_d)
    (pDer : Fin N_c → ℝ) (j : Fin N_d) : ℝ :=
  ∑ k ∈ Finset.univ.filter (fun k ↦ unitOf k = j), pDer k

lemma derUnitActivePower_def {N_d N_c : ℕ} (unitOf : Fin N_c → Fin N_d)
    (pDer : Fin N_c → ℝ) (j : Fin N_d) :
    derUnitActivePower unitOf pDer j =
      ∑ k ∈ Finset.univ.filter (fun k ↦ unitOf k = j), pDer k := by rfl

/-- Nodal DER complex power injection vector $\mathbf{s}^{\mathrm{der}} \in \mathbb{C}^{N_p}$
assembled from stacked active/reactive setpoints
$(\mathbf{p}^{\mathrm{der}}, \mathbf{q}^{\mathrm{der}})$ via the phase-node injection map
$n_k \in \mathcal{P}$. -/
def derNodalInjection {N_p N_c : ℕ} (injNode : Fin N_c → Fin N_p)
    (pDer qDer : Fin N_c → ℝ) (n : Fin N_p) : ℂ :=
  ∑ k ∈ Finset.univ.filter (fun k ↦ injNode k = n),
    ((pDer k : ℂ) + Complex.I * (qDer k : ℂ))

@[simp] lemma derNodalInjection_apply {N_p N_c : ℕ} (injNode : Fin N_c → Fin N_p)
    (pDer qDer : Fin N_c → ℝ) (n : Fin N_p) :
    derNodalInjection injNode pDer qDer n =
      ∑ k ∈ Finset.univ.filter (fun k ↦ injNode k = n),
        ((pDer k : ℂ) + Complex.I * (qDer k : ℂ)) := by rfl

/-- Total active power $p_0 = \sum_{\phi \in \Phi_0} \Re\{s_{0,\phi}\}$ injected at the substation
(slack) bus. -/
def substationActivePower {N_0 : ℕ} (s0 : Fin N_0 → ℂ) : ℝ := ∑ φ : Fin N_0, (s0 φ).re

lemma substationActivePower_def {N_0 : ℕ} (s0 : Fin N_0 → ℂ) :
    substationActivePower s0 = ∑ φ : Fin N_0, (s0 φ).re := by rfl

/-- Quadratic operation cost and linear curtailment cost coefficients for Problem `(1)`. -/
@[ext]
structure CostCoeffs (N_d : ℕ) where
  /-- Quadratic substation power cost coefficient $c_1$. -/
  c1 : ℝ
  /-- Linear substation power cost coefficient $c_2$. -/
  c2 : ℝ
  /-- Constant substation power cost term $c_3$. -/
  c3 : ℝ
  /-- Per-unit DER quadratic cost coefficients $c_{1,j}^{\mathrm{der}}$. -/
  c1Der : Fin N_d → ℝ
  /-- Per-unit DER linear cost coefficients $c_{2,j}^{\mathrm{der}}$. -/
  c2Der : Fin N_d → ℝ
  /-- Per-unit DER constant cost coefficients $c_{3,j}^{\mathrm{der}}$. -/
  c3Der : Fin N_d → ℝ
  /-- Per-unit DER curtailment cost coefficients $c_{4,j}^{\mathrm{der}}$. -/
  c4Der : Fin N_d → ℝ

/-- Operation cost $C_1(\mathbf{s}_0, \mathbf{p}^{\mathrm{der}})$ in Equation `(1a)`. -/
def operationCost {N_0 N_d N_c : ℕ} (c : CostCoeffs N_d) (unitOf : Fin N_c → Fin N_d)
    (s0 : Fin N_0 → ℂ) (pDer : Fin N_c → ℝ) : ℝ :=
  let p0 := substationActivePower s0
  c.c1 * p0 ^ 2 + c.c2 * p0 + c.c3 +
    ∑ j : Fin N_d,
      let pj := derUnitActivePower unitOf pDer j
      (c.c1Der j * pj ^ 2 + c.c2Der j * pj + c.c3Der j)

lemma operationCost_def {N_0 N_d N_c : ℕ} (c : CostCoeffs N_d) (unitOf : Fin N_c → Fin N_d)
    (s0 : Fin N_0 → ℂ) (pDer : Fin N_c → ℝ) :
    operationCost c unitOf s0 pDer =
      let p0 := substationActivePower s0
      c.c1 * p0 ^ 2 + c.c2 * p0 + c.c3 +
        ∑ j : Fin N_d,
          let pj := derUnitActivePower unitOf pDer j
          (c.c1Der j * pj ^ 2 + c.c2Der j * pj + c.c3Der j) := by rfl

/-- Active-power curtailment cost $C_2(\mathbf{p}^{\mathrm{der}}, \mathbf{p}^{\mathrm{avail}})$
in Equation `(1a)`. -/
def curtailmentCost {N_d N_c : ℕ} (c : CostCoeffs N_d) (unitOf : Fin N_c → Fin N_d)
    (pDer : Fin N_c → ℝ) (pAvail : Fin N_d → ℝ) : ℝ :=
  ∑ j : Fin N_d, c.c4Der j * (pAvail j - derUnitActivePower unitOf pDer j)

lemma curtailmentCost_def {N_d N_c : ℕ} (c : CostCoeffs N_d) (unitOf : Fin N_c → Fin N_d)
    (pDer : Fin N_c → ℝ) (pAvail : Fin N_d → ℝ) :
    curtailmentCost c unitOf pDer pAvail =
      ∑ j : Fin N_d, c.c4Der j * (pAvail j - derUnitActivePower unitOf pDer j) := by rfl

/-- Weighted AC-OPF objective $w_1 C_1(\mathbf{s}_0, \mathbf{p}^{\mathrm{der}}) +
w_2 C_2(\mathbf{p}^{\mathrm{der}}, \mathbf{p}^{\mathrm{der,avail}})$ in Equation `(1a)`
(`eq:obj`). -/
def acOpfObjective {N_0 N_d N_c : ℕ} (w1 w2 : ℝ) (c : CostCoeffs N_d)
    (unitOf : Fin N_c → Fin N_d) (s0 : Fin N_0 → ℂ) (pDer : Fin N_c → ℝ)
    (pAvail : Fin N_d → ℝ) : ℝ :=
  w1 * operationCost c unitOf s0 pDer + w2 * curtailmentCost c unitOf pDer pAvail

lemma acOpfObjective_def {N_0 N_d N_c : ℕ} (w1 w2 : ℝ) (c : CostCoeffs N_d)
    (unitOf : Fin N_c → Fin N_d) (s0 : Fin N_0 → ℂ) (pDer : Fin N_c → ℝ)
    (pAvail : Fin N_d → ℝ) :
    acOpfObjective w1 w2 c unitOf s0 pDer pAvail =
      w1 * operationCost c unitOf s0 pDer + w2 * curtailmentCost c unitOf pDer pAvail := by rfl

/-- Nodal current injection vector $\mathbf{i} = \mathbf{Y}_{L0}(\mathbf{z})\mathbf{v}_0 +
\mathbf{Y}_{LL}(\mathbf{z})\mathbf{v}$ at non-slack phase nodes (`eq:vi_mat`, `(1b)`). -/
def nodalCurrent {N_p N_0 : ℕ} (Y : AdmittanceBlocks N_p N_0)
    (v0 : Fin N_0 → ℂ) (v : Fin N_p → ℂ) : Fin N_p → ℂ := Y.yL0.mulVec v0 + Y.yLL.mulVec v

lemma nodalCurrent_def {N_p N_0 : ℕ} (Y : AdmittanceBlocks N_p N_0)
    (v0 : Fin N_0 → ℂ) (v : Fin N_p → ℂ) :
    nodalCurrent Y v0 v = Y.yL0.mulVec v0 + Y.yLL.mulVec v := by rfl

@[simp] lemma nodalCurrent_apply {N_p N_0 : ℕ} (Y : AdmittanceBlocks N_p N_0)
    (v0 : Fin N_0 → ℂ) (v : Fin N_p → ℂ) (n : Fin N_p) :
    nodalCurrent Y v0 v n = Y.yL0.mulVec v0 n + Y.yLL.mulVec v n := by rfl

/-- Complex power balance $\mathbf{s}^{\mathrm{der}} - \mathbf{s}^{\mathrm{load}} =
\mathrm{diag}(\mathbf{v})\overline{\mathbf{i}}$ at all PQ phase nodes (`eq:power_balance`,
`(1c)`). -/
def PowerBalance {N_p : ℕ} (sDer sLoad v iVec : Fin N_p → ℂ) : Prop :=
  ∀ n : Fin N_p, sDer n - sLoad n = v n * star (iVec n)

lemma PowerBalance_iff {N_p : ℕ} (sDer sLoad v iVec : Fin N_p → ℂ) :
    PowerBalance sDer sLoad v iVec ↔
      ∀ n : Fin N_p, sDer n - sLoad n = v n * star (iVec n) := Iff.rfl

/-- Per-phase substation complex power injection
$\mathbf{s}_0 = \mathrm{diag}(\mathbf{v}_0)(\overline{\mathbf{Y}}_{00}\overline{\mathbf{v}}_0 +
\overline{\mathbf{Y}}_{0L}(\mathbf{z})\overline{\mathbf{v}})$ (`eq:vs0_mat`, `(1d)`). -/
def substationPower {N_p N_0 : ℕ} (Y : AdmittanceBlocks N_p N_0)
    (v0 : Fin N_0 → ℂ) (v : Fin N_p → ℂ) : Fin N_0 → ℂ :=
  fun φ ↦ v0 φ * (star (Y.y00.mulVec v0 φ) + star (Y.y0L.mulVec v φ))

@[simp] lemma substationPower_apply {N_p N_0 : ℕ} (Y : AdmittanceBlocks N_p N_0)
    (v0 : Fin N_0 → ℂ) (v : Fin N_p → ℂ) (φ : Fin N_0) :
    substationPower Y v0 v φ =
      v0 φ * (star (Y.y00.mulVec v0 φ) + star (Y.y0L.mulVec v φ)) := by rfl

/-- Per-phase substation apparent power limit $|s_{0,\phi}| \le s_{0,\phi}^{\mathrm{max}}$
(`eq:s0_lim`, `(1e)`). -/
def SubstationLimit {N_0 : ℕ} (s0 : Fin N_0 → ℂ) (s0Max : Fin N_0 → ℝ) : Prop :=
  ∀ φ : Fin N_0, ‖s0 φ‖ ≤ s0Max φ

lemma SubstationLimit_iff {N_0 : ℕ} (s0 : Fin N_0 → ℂ) (s0Max : Fin N_0 → ℝ) :
    SubstationLimit s0 s0Max ↔ ∀ φ : Fin N_0, ‖s0 φ‖ ≤ s0Max φ := Iff.rfl

/-- Nodal voltage magnitude bounds $|\mathbf{v}|^{\mathrm{min}} \le |\mathbf{v}| \le
|\mathbf{v}|^{\mathrm{max}}$ (`eq:v_lim`, `(1f)`). -/
def VoltageLimit {N_p : ℕ} (v : Fin N_p → ℂ) (vMin vMax : Fin N_p → ℝ) : Prop :=
  ∀ n : Fin N_p, vMin n ≤ ‖v n‖ ∧ ‖v n‖ ≤ vMax n

lemma VoltageLimit_iff {N_p : ℕ} (v : Fin N_p → ℂ) (vMin vMax : Fin N_p → ℝ) :
    VoltageLimit v vMin vMax ↔ ∀ n : Fin N_p, vMin n ≤ ‖v n‖ ∧ ‖v n‖ ≤ vMax n := Iff.rfl

/-- DER active power box bounds $\mathbf{p}^{\mathrm{der,min}} \le \mathbf{p}^{\mathrm{der}} \le
\mathbf{p}^{\mathrm{der,max}}$ (`eq:p_der_lim`, `(1g)`). -/
def DerActiveBoxLimit {N_c : ℕ} (pDer pMin pMax : Fin N_c → ℝ) : Prop :=
  ∀ k : Fin N_c, pMin k ≤ pDer k ∧ pDer k ≤ pMax k

lemma DerActiveBoxLimit_iff {N_c : ℕ} (pDer pMin pMax : Fin N_c → ℝ) :
    DerActiveBoxLimit pDer pMin pMax ↔ ∀ k : Fin N_c, pMin k ≤ pDer k ∧ pDer k ≤ pMax k := Iff.rfl

/-- DER reactive power box bounds $\mathbf{q}^{\mathrm{der,min}} \le \mathbf{q}^{\mathrm{der}} \le
\mathbf{q}^{\mathrm{der,max}}$ (`eq:q_der_lim`, `(1h)`). -/
def DerReactiveBoxLimit {N_c : ℕ} (qDer qMin qMax : Fin N_c → ℝ) : Prop :=
  ∀ k : Fin N_c, qMin k ≤ qDer k ∧ qDer k ≤ qMax k

lemma DerReactiveBoxLimit_iff {N_c : ℕ} (qDer qMin qMax : Fin N_c → ℝ) :
    DerReactiveBoxLimit qDer qMin qMax ↔
      ∀ k : Fin N_c, qMin k ≤ qDer k ∧ qDer k ≤ qMax k := Iff.rfl

/-- DER available active power limit $\sum_{\phi \in \Phi_j} p_{j,\phi}^{\mathrm{der}} \le
p_j^{\mathrm{der,avail}}$ for all $j \in \mathcal{D}$ (`eq:p_der_avail`, `(1i)`). -/
def DerAvailLimit {N_d N_c : ℕ} (unitOf : Fin N_c → Fin N_d)
    (pDer : Fin N_c → ℝ) (pAvail : Fin N_d → ℝ) : Prop :=
  ∀ j : Fin N_d, derUnitActivePower unitOf pDer j ≤ pAvail j

lemma DerAvailLimit_iff {N_d N_c : ℕ} (unitOf : Fin N_c → Fin N_d)
    (pDer : Fin N_c → ℝ) (pAvail : Fin N_d → ℝ) :
    DerAvailLimit unitOf pDer pAvail ↔
      ∀ j : Fin N_d, derUnitActivePower unitOf pDer j ≤ pAvail j := Iff.rfl

/-- DER per-phase inverter apparent power limit
$(p_{j,\phi}^{\mathrm{der}})^2 + (q_{j,\phi}^{\mathrm{der}})^2 \le
(s_{j,\phi}^{\mathrm{der,max}})^2$ (`eq:s_der_lim`, `(1j)`). -/
def DerApparentLimit {N_c : ℕ} (pDer qDer sMax : Fin N_c → ℝ) : Prop :=
  ∀ k : Fin N_c, (pDer k) ^ 2 + (qDer k) ^ 2 ≤ (sMax k) ^ 2

lemma DerApparentLimit_iff {N_c : ℕ} (pDer qDer sMax : Fin N_c → ℝ) :
    DerApparentLimit pDer qDer sMax ↔
      ∀ k : Fin N_c, (pDer k) ^ 2 + (qDer k) ^ 2 ≤ (sMax k) ^ 2 := Iff.rfl

/-- Static branch current $i_{mn} = y_{mn}(v_m - v_n)$ for $(m, n) \in \mathcal{E}$
(`eq:i_def`, `(1k)`). -/
def branchCurrent {N_e : ℕ} (yBr vFrom vTo : Fin N_e → ℂ) : Fin N_e → ℂ :=
  fun e ↦ yBr e * (vFrom e - vTo e)

@[simp] lemma branchCurrent_apply {N_e : ℕ} (yBr vFrom vTo : Fin N_e → ℂ) (e : Fin N_e) :
    branchCurrent yBr vFrom vTo e = yBr e * (vFrom e - vTo e) := by rfl

/-- Thermal branch current limit $|i_{mn}| \le i_{mn}^{\mathrm{max}}$ on static branches
$(m, n) \in \mathcal{E}$ (`eq:i_lim`, `(1l)`). -/
def BranchCurrentLimit {N_e : ℕ} (iBr : Fin N_e → ℂ) (iMax : Fin N_e → ℝ) : Prop :=
  ∀ e : Fin N_e, ‖iBr e‖ ≤ iMax e

lemma BranchCurrentLimit_iff {N_e : ℕ} (iBr : Fin N_e → ℂ) (iMax : Fin N_e → ℝ) :
    BranchCurrentLimit iBr iMax ↔ ∀ e : Fin N_e, ‖iBr e‖ ≤ iMax e := Iff.rfl

/-- Voltage angle-difference limit
$|\Im\{\overline{v}_m v_n\}| \le \tan(\alpha_{mn}^{\mathrm{max}})\Re\{\overline{v}_m v_n\}$
across static branches $(m, n) \in \mathcal{E}$ (`eq:angle_lim`, `(1m)`). -/
def AngleDiffLimit {N_e : ℕ} (vFrom vTo : Fin N_e → ℂ) (alphaMax : Fin N_e → ℝ) : Prop :=
  ∀ e : Fin N_e,
    |(star (vFrom e) * vTo e).im| ≤ Real.tan (alphaMax e) * (star (vFrom e) * vTo e).re

lemma AngleDiffLimit_iff {N_e : ℕ} (vFrom vTo : Fin N_e → ℂ) (alphaMax : Fin N_e → ℝ) :
    AngleDiffLimit vFrom vTo alphaMax ↔
      ∀ e : Fin N_e,
        |(star (vFrom e) * vTo e).im| ≤ Real.tan (alphaMax e) * (star (vFrom e) * vTo e).re :=
  Iff.rfl

/-- Equivalence between the absolute-value angle-difference constraint `(1m)` (`eq:angle_lim`) and
the one-sided inequality pair `(12)` (`eq:angle_pair`) in Appendix D. -/
theorem angleDiffLimit_iff_pair {N_e : ℕ} (vFrom vTo : Fin N_e → ℂ) (alphaMax : Fin N_e → ℝ) :
    AngleDiffLimit vFrom vTo alphaMax ↔
      ∀ e : Fin N_e,
        let ξ := star (vFrom e) * vTo e
        let κ := Real.tan (alphaMax e)
        ξ.im - κ * ξ.re ≤ 0 ∧ -ξ.im - κ * ξ.re ≤ 0 := by
  rw [AngleDiffLimit_iff]
  refine forall_congr' fun e ↦ ?_
  dsimp only; rw [abs_le]
  constructor <;> (intro ⟨h1, h2⟩; constructor <;> linarith)

end AcOpfFormulation

/-! ### Section III.B: Clip Layer (Algorithm 1) and DER Feasible Set $\mathcal{F}$ -/

section ClipLayer

/-- Operational limit parameters for the DER units $\mathcal{D}$ and unit-phase controls
$k \in \{1, \dots, N_c\}$. -/
@[ext]
structure DerBounds (N_d N_c : ℕ) where
  /-- Assignment of unit-phase control index $k$ to its parent DER unit $j \in \mathcal{D}$. -/
  unitOf : Fin N_c → Fin N_d
  /-- Lower active power box bounds $\mathbf{p}^{\mathrm{der,min}}$. -/
  pMin : Fin N_c → ℝ
  /-- Upper active power box bounds $\mathbf{p}^{\mathrm{der,max}}$. -/
  pMax : Fin N_c → ℝ
  /-- Lower reactive power box bounds $\mathbf{q}^{\mathrm{der,min}}$. -/
  qMin : Fin N_c → ℝ
  /-- Upper reactive power box bounds $\mathbf{q}^{\mathrm{der,max}}$. -/
  qMax : Fin N_c → ℝ
  /-- Per-phase inverter apparent power ratings $\mathbf{s}^{\mathrm{der,max}}$. -/
  sMax : Fin N_c → ℝ
  /-- Per-unit available active power $\mathbf{p}^{\mathrm{der,avail}}$. -/
  pAvail : Fin N_d → ℝ

/-- Standing physical well-posedness conditions on DER operational bounds:
$p_k^{\mathrm{min}} \le 0 \le p_k^{\mathrm{max}}$,
$q_k^{\mathrm{min}} \le 0 \le q_k^{\mathrm{max}}$, $p_j^{\mathrm{avail}} \ge 0$, and the
active box fits within the apparent rating $|p_k^{\mathrm{min}}| \le s_k^{\mathrm{max}}$ and
$p_k^{\mathrm{max}} \le s_k^{\mathrm{max}}$. -/
structure DerBounds.WellPosed {N_d N_c : ℕ} (B : DerBounds N_d N_c) : Prop where
  /-- Nonpositive lower active-power bound (allowing zero output under curtailment). -/
  pMin_nonpos : ∀ k : Fin N_c, B.pMin k ≤ 0
  /-- Nonnegative upper active-power bound. -/
  pMax_nonneg : ∀ k : Fin N_c, 0 ≤ B.pMax k
  /-- Nonpositive lower reactive-power bound. -/
  qMin_nonpos : ∀ k : Fin N_c, B.qMin k ≤ 0
  /-- Nonnegative upper reactive-power bound. -/
  qMax_nonneg : ∀ k : Fin N_c, 0 ≤ B.qMax k
  /-- Nonnegative available active power per unit. -/
  pAvail_nonneg : ∀ j : Fin N_d, 0 ≤ B.pAvail j
  /-- Lower active bound fits within apparent power capability. -/
  abs_pMin_le_sMax : ∀ k : Fin N_c, -B.pMin k ≤ B.sMax k
  /-- Upper active bound fits within apparent power capability. -/
  pMax_le_sMax : ∀ k : Fin N_c, B.pMax k ≤ B.sMax k

/-- The DER-side feasible set
$\mathcal{F} = \{(\mathbf{p}^{\mathrm{der}}, \mathbf{q}^{\mathrm{der}}) :
\text{(1g), (1h), (1i), (1j)}\}$ defined in Section III.F.2 (`main.tex:475`). -/
def derFeasibleSet {N_d N_c : ℕ} (B : DerBounds N_d N_c) :
    Set ((Fin N_c → ℝ) × (Fin N_c → ℝ)) :=
  {x | DerActiveBoxLimit x.1 B.pMin B.pMax ∧
       DerReactiveBoxLimit x.2 B.qMin B.qMax ∧
       DerAvailLimit B.unitOf x.1 B.pAvail ∧
       DerApparentLimit x.1 x.2 B.sMax}

@[simp]
lemma mem_derFeasibleSet_iff {N_d N_c : ℕ} (B : DerBounds N_d N_c)
    (x : (Fin N_c → ℝ) × (Fin N_c → ℝ)) :
    x ∈ derFeasibleSet B ↔
      DerActiveBoxLimit x.1 B.pMin B.pMax ∧
      DerReactiveBoxLimit x.2 B.qMin B.qMax ∧
      DerAvailLimit B.unitOf x.1 B.pAvail ∧
      DerApparentLimit x.1 x.2 B.sMax := Iff.rfl

/-- Full AC-OPF feasibility predicate combining constraints `(1b)`–`(1m)` of Problem `(1)`
(`prob:ac-opf`, `main.tex:178-190`): nodal current law, complex power balance, substation power
and apparent limit, voltage magnitude bounds, DER feasible set $\mathcal{F}$, static branch
current limits, and branch voltage angle-difference limits. -/
def AcOpfFeasible {N_p N_0 N_d N_c N_e : ℕ} (Y : AdmittanceBlocks N_p N_0) (v0 : Fin N_0 → ℂ)
    (sLoad : Fin N_p → ℂ) (injNode : Fin N_c → Fin N_p) (B : DerBounds N_d N_c)
    (s0Max : Fin N_0 → ℝ) (vMin vMax : Fin N_p → ℝ)
    (fromNode toNode : Fin N_e → Fin N_p ⊕ Fin N_0) (yBr : Fin N_e → ℂ)
    (iMax alphaMax : Fin N_e → ℝ) (pDer qDer : Fin N_c → ℝ) (v : Fin N_p → ℂ) : Prop :=
  let sDer := derNodalInjection injNode pDer qDer
  let iVec := nodalCurrent Y v0 v
  let s0 := substationPower Y v0 v
  let vFull := fullBusVoltage v v0
  let vFrom := vFull ∘ fromNode
  let vTo := vFull ∘ toNode
  let iBr := branchCurrent yBr vFrom vTo
  PowerBalance sDer sLoad v iVec ∧ SubstationLimit s0 s0Max ∧ VoltageLimit v vMin vMax ∧
    (pDer, qDer) ∈ derFeasibleSet B ∧ BranchCurrentLimit iBr iMax ∧
    AngleDiffLimit vFrom vTo alphaMax

lemma AcOpfFeasible_iff {N_p N_0 N_d N_c N_e : ℕ} (Y : AdmittanceBlocks N_p N_0)
    (v0 : Fin N_0 → ℂ) (sLoad : Fin N_p → ℂ) (injNode : Fin N_c → Fin N_p)
    (B : DerBounds N_d N_c) (s0Max : Fin N_0 → ℝ) (vMin vMax : Fin N_p → ℝ)
    (fromNode toNode : Fin N_e → Fin N_p ⊕ Fin N_0) (yBr : Fin N_e → ℂ)
    (iMax alphaMax : Fin N_e → ℝ) (pDer qDer : Fin N_c → ℝ) (v : Fin N_p → ℂ) :
    AcOpfFeasible Y v0 sLoad injNode B s0Max vMin vMax fromNode toNode yBr iMax alphaMax
      pDer qDer v ↔
      let vFull := fullBusVoltage v v0
      PowerBalance (derNodalInjection injNode pDer qDer) sLoad v (nodalCurrent Y v0 v) ∧
        SubstationLimit (substationPower Y v0 v) s0Max ∧
        VoltageLimit v vMin vMax ∧
        (pDer, qDer) ∈ derFeasibleSet B ∧
        BranchCurrentLimit (branchCurrent yBr (vFull ∘ fromNode) (vFull ∘ toNode)) iMax ∧
        AngleDiffLimit (vFull ∘ fromNode) (vFull ∘ toNode) alphaMax := Iff.rfl

/-- Available-power scaling factor
$\gamma_j = \min(1, p_j^{\mathrm{der,avail}} / p_j^{\mathrm{der}})$ if $p_j^{\mathrm{der}} > 0$,
else $1$ (Algorithm 1, line 4). -/
noncomputable def availScaleFactor {N_d N_c : ℕ} (B : DerBounds N_d N_c)
    (pBox : Fin N_c → ℝ) (j : Fin N_d) : ℝ :=
  let pj := derUnitActivePower B.unitOf pBox j
  if 0 < pj then min 1 (B.pAvail j / pj) else 1

lemma availScaleFactor_def {N_d N_c : ℕ} (B : DerBounds N_d N_c)
    (pBox : Fin N_c → ℝ) (j : Fin N_d) :
    availScaleFactor B pBox j =
      let pj := derUnitActivePower B.unitOf pBox j
      if 0 < pj then min 1 (B.pAvail j / pj) else 1 := by rfl

/-- When $p_j^{\mathrm{avail}} \ge 0$, the scaling factor $\gamma_j$ satisfies
$0 \le \gamma_j$ and $\gamma_j \le 1$. -/
lemma availScaleFactor_bounds {N_d N_c : ℕ} (B : DerBounds N_d N_c)
    (pBox : Fin N_c → ℝ) (j : Fin N_d) (hAvail : 0 ≤ B.pAvail j) :
    0 ≤ availScaleFactor B pBox j ∧ availScaleFactor B pBox j ≤ 1 := by
  rw [availScaleFactor_def]
  dsimp only
  split_ifs with hpj
  · exact ⟨le_min zero_le_one (div_nonneg hAvail (le_of_lt hpj)), min_le_left 1 _⟩
  · exact ⟨zero_le_one, le_rfl⟩

/-- Reactive power capability
$q_k^{\mathrm{cap}} = \sqrt{(s_k^{\mathrm{der,max}})^2 - (p_k^{\mathrm{der}})^2}$
(Algorithm 1, line 6). -/
noncomputable def reactiveCap {N_d N_c : ℕ} (B : DerBounds N_d N_c)
    (pScaled : Fin N_c → ℝ) (k : Fin N_c) : ℝ :=
  Real.sqrt ((B.sMax k) ^ 2 - (pScaled k) ^ 2)

lemma reactiveCap_def {N_d N_c : ℕ} (B : DerBounds N_d N_c)
    (pScaled : Fin N_c → ℝ) (k : Fin N_c) :
    reactiveCap B pScaled k = Real.sqrt ((B.sMax k) ^ 2 - (pScaled k) ^ 2) := by rfl

/-- Three-stage clip layer $\mathrm{CLIP}(\mathbf{x}^{\mathrm{raw}})$ from Algorithm 1
(`alg:clip_layer`):
(1) box clipping onto $[\mathbf{l}_{\mathbf{x}}, \mathbf{u}_{\mathbf{x}}]$,
(2) per-unit uniform active-power scaling by $\gamma_j$, and
(3) reactive-power clipping onto $[-q_k^{\mathrm{cap}}, q_k^{\mathrm{cap}}]$. -/
noncomputable def clipLayer {N_d N_c : ℕ} (B : DerBounds N_d N_c)
    (pRaw qRaw : Fin N_c → ℝ) : (Fin N_c → ℝ) × (Fin N_c → ℝ) :=
  let pBox := vecClip pRaw B.pMin B.pMax
  let qBox := vecClip qRaw B.qMin B.qMax
  let pDer := fun k ↦ availScaleFactor B pBox (B.unitOf k) * pBox k
  let qDer := fun k ↦ scalarClip (qBox k) (-reactiveCap B pDer k) (reactiveCap B pDer k)
  (pDer, qDer)

lemma clipLayer_def {N_d N_c : ℕ} (B : DerBounds N_d N_c) (pRaw qRaw : Fin N_c → ℝ) :
    clipLayer B pRaw qRaw =
      let pBox := vecClip pRaw B.pMin B.pMax
      let qBox := vecClip qRaw B.qMin B.qMax
      let pDer := fun k ↦ availScaleFactor B pBox (B.unitOf k) * pBox k
      let qDer := fun k ↦ scalarClip (qBox k) (-reactiveCap B pDer k) (reactiveCap B pDer k)
      (pDer, qDer) := by rfl

@[simp] lemma clipLayer_fst_apply {N_d N_c : ℕ} (B : DerBounds N_d N_c)
    (pRaw qRaw : Fin N_c → ℝ) (k : Fin N_c) :
    (clipLayer B pRaw qRaw).1 k =
      availScaleFactor B (vecClip pRaw B.pMin B.pMax) (B.unitOf k) *
        vecClip pRaw B.pMin B.pMax k := by rfl

@[simp] lemma clipLayer_snd_apply {N_d N_c : ℕ} (B : DerBounds N_d N_c)
    (pRaw qRaw : Fin N_c → ℝ) (k : Fin N_c) :
    (clipLayer B pRaw qRaw).2 k =
      scalarClip (vecClip qRaw B.qMin B.qMax k)
        (-reactiveCap B (clipLayer B pRaw qRaw).1 k)
        (reactiveCap B (clipLayer B pRaw qRaw).1 k) := by rfl

/-- Stage 2 of `clipLayer` scales the aggregate active power of unit $j$ by $\gamma_j$. -/
lemma derUnitActivePower_clipLayer_fst {N_d N_c : ℕ} (B : DerBounds N_d N_c)
    (pRaw qRaw : Fin N_c → ℝ) (j : Fin N_d) :
    derUnitActivePower B.unitOf (clipLayer B pRaw qRaw).1 j =
      availScaleFactor B (vecClip pRaw B.pMin B.pMax) j *
        derUnitActivePower B.unitOf (vecClip pRaw B.pMin B.pMax) j := by
  simp only [derUnitActivePower_def, clipLayer_fst_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2]

/-- `clipLayer` enforces the DER available active power limit `(1i)` (`eq:p_der_avail`) whenever
$p_j^{\mathrm{avail}} \ge 0$ for all $j \in \mathcal{D}$. -/
theorem clipLayer_satisfies_availLimit {N_d N_c : ℕ} (B : DerBounds N_d N_c)
    (hAvail : ∀ j : Fin N_d, 0 ≤ B.pAvail j) (pRaw qRaw : Fin N_c → ℝ) :
    DerAvailLimit B.unitOf (clipLayer B pRaw qRaw).1 B.pAvail := by
  intro j
  rw [derUnitActivePower_clipLayer_fst, availScaleFactor_def]
  dsimp only
  set pj := derUnitActivePower B.unitOf (vecClip pRaw B.pMin B.pMax) j
  split_ifs with hpj
  · calc min 1 (B.pAvail j / pj) * pj
        ≤ (B.pAvail j / pj) * pj :=
          mul_le_mul_of_nonneg_right (min_le_right 1 _) (le_of_lt hpj)
      _ = B.pAvail j := div_mul_cancel₀ (B.pAvail j) (ne_of_gt hpj)
  · push Not at hpj; linarith [hAvail j]

/-- Under well-posed DER bounds, `clipLayer` enforces the active power box limits `(1g)`
(`eq:p_der_lim`). -/
theorem clipLayer_satisfies_activeBoxLimit {N_d N_c : ℕ} (B : DerBounds N_d N_c)
    (hB : B.WellPosed) (pRaw qRaw : Fin N_c → ℝ) :
    DerActiveBoxLimit (clipLayer B pRaw qRaw).1 B.pMin B.pMax := by
  intro k
  rw [clipLayer_fst_apply]
  set pBox := vecClip pRaw B.pMin B.pMax
  have hγ := availScaleFactor_bounds B pBox (B.unitOf k) (hB.pAvail_nonneg _)
  have hpMin : B.pMin k ≤ pBox k :=
    le_scalarClip_of_le (le_trans (hB.pMin_nonpos k) (hB.pMax_nonneg k))
  have hpMax : pBox k ≤ B.pMax k := scalarClip_le
  exact ⟨by nlinarith [hB.pMin_nonpos k], by nlinarith [hB.pMax_nonneg k]⟩

/-- Under well-posed DER bounds, the active power output of `clipLayer` has magnitude at most
$s_k^{\mathrm{max}}$. -/
lemma abs_clipLayer_fst_le_sMax {N_d N_c : ℕ} (B : DerBounds N_d N_c)
    (hB : B.WellPosed) (pRaw qRaw : Fin N_c → ℝ) (k : Fin N_c) :
    |(clipLayer B pRaw qRaw).1 k| ≤ B.sMax k := by
  have hBox := clipLayer_satisfies_activeBoxLimit B hB pRaw qRaw k
  rw [abs_le]
  exact ⟨by linarith [hB.abs_pMin_le_sMax k, hBox.1], by linarith [hB.pMax_le_sMax k, hBox.2]⟩

/-- Under well-posed DER bounds, `clipLayer` enforces the per-phase inverter apparent power limit
`(1j)` (`eq:s_der_lim`). -/
theorem clipLayer_satisfies_apparentLimit {N_d N_c : ℕ} (B : DerBounds N_d N_c)
    (hB : B.WellPosed) (pRaw qRaw : Fin N_c → ℝ) :
    DerApparentLimit (clipLayer B pRaw qRaw).1 (clipLayer B pRaw qRaw).2 B.sMax := by
  intro k
  have habs := abs_clipLayer_fst_le_sMax B hB pRaw qRaw k
  have hsq : ((clipLayer B pRaw qRaw).1 k) ^ 2 ≤ (B.sMax k) ^ 2 := by
    rw [sq_le_sq, abs_of_nonneg (le_trans (abs_nonneg _) habs)]; exact habs
  have hq_sq : ((clipLayer B pRaw qRaw).2 k) ^ 2 ≤
      (reactiveCap B (clipLayer B pRaw qRaw).1 k) ^ 2 := sq_scalarClip_le (Real.sqrt_nonneg _)
  have hcap_sq : (reactiveCap B (clipLayer B pRaw qRaw).1 k) ^ 2 =
      (B.sMax k) ^ 2 - ((clipLayer B pRaw qRaw).1 k) ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hsq)
  linarith

/-- Under well-posed DER bounds, `clipLayer` enforces the reactive power box limits `(1h)`
(`eq:q_der_lim`). -/
theorem clipLayer_satisfies_reactiveBoxLimit {N_d N_c : ℕ} (B : DerBounds N_d N_c)
    (hB : B.WellPosed) (pRaw qRaw : Fin N_c → ℝ) :
    DerReactiveBoxLimit (clipLayer B pRaw qRaw).2 B.qMin B.qMax := by
  intro k
  rw [clipLayer_snd_apply]
  exact scalarClip_mem_of_nonpos_nonneg (hB.qMin_nonpos k) (hB.qMax_nonneg k)
    (le_scalarClip_of_le (le_trans (hB.qMin_nonpos k) (hB.qMax_nonneg k)))
    scalarClip_le (Real.sqrt_nonneg _)

/-- Under well-posed DER bounds, `clipLayer` maps every raw prediction into the DER feasible set
$\mathcal{F}$ (`main.tex:477`: "$\mathrm{CLIP}$ maps any point into $\mathcal{F}$"). -/
theorem clipLayer_mem_derFeasibleSet {N_d N_c : ℕ} (B : DerBounds N_d N_c)
    (hB : B.WellPosed) (pRaw qRaw : Fin N_c → ℝ) :
    clipLayer B pRaw qRaw ∈ derFeasibleSet B :=
  ⟨clipLayer_satisfies_activeBoxLimit B hB pRaw qRaw,
   clipLayer_satisfies_reactiveBoxLimit B hB pRaw qRaw,
   clipLayer_satisfies_availLimit B hB.pAvail_nonneg pRaw qRaw,
   clipLayer_satisfies_apparentLimit B hB pRaw qRaw⟩

/-- Any feasible point $(\mathbf{p}, \mathbf{q}) \in \mathcal{F}$ is a fixed point of
`clipLayer`. -/
theorem clipLayer_eq_self_of_mem {N_d N_c : ℕ} (B : DerBounds N_d N_c)
    {p q : Fin N_c → ℝ} (hmem : (p, q) ∈ derFeasibleSet B) :
    clipLayer B p q = (p, q) := by
  rcases hmem with ⟨hpBox, hqBox, hpAvail, hApp⟩
  have hpClip : vecClip p B.pMin B.pMax = p :=
    funext fun k ↦ scalarClip_eq_self (hpBox k).1 (hpBox k).2
  have hqClip : vecClip q B.qMin B.qMax = q :=
    funext fun k ↦ scalarClip_eq_self (hqBox k).1 (hqBox k).2
  have hγ : ∀ j : Fin N_d, availScaleFactor B p j = 1 := fun j ↦ by
    rw [availScaleFactor_def]; dsimp only
    split_ifs with hpj
    · exact min_eq_left ((one_le_div hpj).mpr (hpAvail j))
    · rfl
  have hpFst : (clipLayer B p q).1 = p := funext fun k ↦ by
    rw [clipLayer_fst_apply, hpClip, hγ (B.unitOf k), one_mul]
  refine Prod.ext hpFst (funext fun k ↦ ?_)
  rw [clipLayer_snd_apply, hqClip, hpFst]
  have habs : |q k| ≤ reactiveCap B p k := by
    rw [reactiveCap_def, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [hApp k])
  exact scalarClip_eq_self (abs_le.mp habs).1 (abs_le.mp habs).2

/-- Under well-posed DER bounds, the zero setpoint $(\mathbf{0}, \mathbf{0})$ belongs to the DER
feasible set $\mathcal{F}$. -/
theorem zero_mem_derFeasibleSet {N_d N_c : ℕ} {B : DerBounds N_d N_c} (hB : B.WellPosed) :
    ((0 : Fin N_c → ℝ), (0 : Fin N_c → ℝ)) ∈ derFeasibleSet B := by
  refine ⟨fun k ↦ ⟨hB.pMin_nonpos k, hB.pMax_nonneg k⟩,
    fun k ↦ ⟨hB.qMin_nonpos k, hB.qMax_nonneg k⟩, fun j ↦ ?_, fun k ↦ ?_⟩
  · simpa [derUnitActivePower_def] using hB.pAvail_nonneg j
  · simp [sq_nonneg]

/-- Under well-posed DER bounds, the DER feasible set $\mathcal{F}$ is nonempty. -/
theorem nonempty_derFeasibleSet {N_d N_c : ℕ} {B : DerBounds N_d N_c} (hB : B.WellPosed) :
    (derFeasibleSet B).Nonempty := ⟨(0, 0), zero_mem_derFeasibleSet hB⟩

/-- The DER-side feasible set $\mathcal{F}$ is closed (`main.tex:483`). -/
theorem isClosed_derFeasibleSet {N_d N_c : ℕ} (B : DerBounds N_d N_c) :
    IsClosed (derFeasibleSet B) := by
  have hEq : derFeasibleSet B =
      (⋂ k : Fin N_c, (fun x : (Fin N_c → ℝ) × (Fin N_c → ℝ) ↦ x.1 k) ⁻¹'
        Set.Icc (B.pMin k) (B.pMax k)) ∩
      (⋂ k : Fin N_c, (fun x : (Fin N_c → ℝ) × (Fin N_c → ℝ) ↦ x.2 k) ⁻¹'
        Set.Icc (B.qMin k) (B.qMax k)) ∩
      (⋂ j : Fin N_d, (fun x : (Fin N_c → ℝ) × (Fin N_c → ℝ) ↦
        derUnitActivePower B.unitOf x.1 j) ⁻¹' Set.Iic (B.pAvail j)) ∩
      (⋂ k : Fin N_c, (fun x : (Fin N_c → ℝ) × (Fin N_c → ℝ) ↦
        (x.1 k) ^ 2 + (x.2 k) ^ 2) ⁻¹' Set.Iic ((B.sMax k) ^ 2)) := by
    ext x
    simp [mem_derFeasibleSet_iff, DerActiveBoxLimit_iff, DerReactiveBoxLimit_iff,
      DerAvailLimit_iff, DerApparentLimit_iff, and_assoc]
  rw [hEq]
  refine (((isClosed_iInter fun k ↦ isClosed_Icc.preimage (by fun_prop)).inter
    (isClosed_iInter fun k ↦ isClosed_Icc.preimage (by fun_prop))).inter
    (isClosed_iInter fun j ↦ isClosed_Iic.preimage (by
      simp only [derUnitActivePower_def]; fun_prop))).inter
    (isClosed_iInter fun k ↦ isClosed_Iic.preimage (by fun_prop))

/-- The DER-side feasible set $\mathcal{F}$ is compact (`main.tex:483`). -/
theorem isCompact_derFeasibleSet {N_d N_c : ℕ} (B : DerBounds N_d N_c) :
    IsCompact (derFeasibleSet B) := by
  refine ((isCompact_univ_pi fun k ↦ isCompact_Icc (a := B.pMin k) (b := B.pMax k)).prod
    (isCompact_univ_pi fun k ↦ isCompact_Icc (a := B.qMin k) (b := B.qMax k))).of_isClosed_subset
    (isClosed_derFeasibleSet B) fun x hx ↦ ⟨fun k _ ↦ hx.1 k, fun k _ ↦ hx.2.1 k⟩

/-- The DER-side feasible set $\mathcal{F}$ is convex (`main.tex:483`). -/
theorem convex_derFeasibleSet {N_d N_c : ℕ} (B : DerBounds N_d N_c) :
    Convex ℝ (derFeasibleSet B) := by
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨hxP, hxQ, hxAv, hxApp⟩
  rcases hy with ⟨hyP, hyQ, hyAv, hyApp⟩
  rw [DerActiveBoxLimit_iff] at hxP hyP; rw [DerReactiveBoxLimit_iff] at hxQ hyQ
  rw [DerAvailLimit_iff] at hxAv hyAv; rw [DerApparentLimit_iff] at hxApp hyApp
  have hle : ∀ {u v c : ℝ}, u ≤ c → v ≤ c → a * u + b * v ≤ c := fun {u v c} hu hv ↦ by
    have hc : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
    linarith [mul_le_mul_of_nonneg_left hu ha, mul_le_mul_of_nonneg_left hv hb]
  have hge : ∀ {u v c : ℝ}, c ≤ u → c ≤ v → c ≤ a * u + b * v := fun {u v c} hu hv ↦ by
    have hc : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
    linarith [mul_le_mul_of_nonneg_left hu ha, mul_le_mul_of_nonneg_left hv hb]
  refine ⟨fun k ↦ ⟨hge (hxP k).1 (hyP k).1, hle (hxP k).2 (hyP k).2⟩,
    fun k ↦ ⟨hge (hxQ k).1 (hyQ k).1, hle (hxQ k).2 (hyQ k).2⟩, fun j ↦ ?_, fun k ↦ ?_⟩
  · have hlin : derUnitActivePower B.unitOf (a • x.1 + b • y.1) j =
        a * derUnitActivePower B.unitOf x.1 j + b * derUnitActivePower B.unitOf y.1 j := by
      simp only [derUnitActivePower_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum]
    change derUnitActivePower B.unitOf (a • x.1 + b • y.1) j ≤ B.pAvail j
    rw [hlin]; exact hle (hxAv j) (hyAv j)
  · change (a * x.1 k + b * y.1 k) ^ 2 + (a * x.2 k + b * y.2 k) ^ 2 ≤ (B.sMax k) ^ 2
    have hdiff : a * ((x.1 k) ^ 2 + (x.2 k) ^ 2) + b * ((y.1 k) ^ 2 + (y.2 k) ^ 2) -
        ((a * x.1 k + b * y.1 k) ^ 2 + (a * x.2 k + b * y.2 k) ^ 2) =
        a * b * ((x.1 k - y.1 k) ^ 2 + (x.2 k - y.2 k) ^ 2) := by
      calc _ = (a + b) * (a * ((x.1 k) ^ 2 + (x.2 k) ^ 2) + b * ((y.1 k) ^ 2 + (y.2 k) ^ 2)) -
              ((a * x.1 k + b * y.1 k) ^ 2 + (a * x.2 k + b * y.2 k) ^ 2) := by rw [hab, one_mul]
        _ = _ := by ring
    nlinarith [mul_nonneg ha hb, sq_nonneg (x.1 k - y.1 k), sq_nonneg (x.2 k - y.2 k),
      hle (hxApp k) (hyApp k)]

end ClipLayer

/-! ### Section III.E & Section IV.A: Self-Supervised Training Loss and Evaluation Metrics -/

section LossAndMetrics

/-- Elementwise two-sided inequality violation map
$\phi(\mathbf{y}) = [\mathbf{y} - \mathbf{u}]_+ + [\mathbf{l} - \mathbf{y}]_+$
used in Equation `(5)` (`eq:training_loss`) and Lemma 6 (`lem:tech_1`). -/
def ineqViolationVec {m : ℕ} (y l u : Fin m → ℝ) : Fin m → ℝ :=
  fun i ↦ posPart (y i - u i) + posPart (l i - y i)

@[simp] lemma ineqViolationVec_apply {m : ℕ} (y l u : Fin m → ℝ) (i : Fin m) :
    ineqViolationVec y l u i = posPart (y i - u i) + posPart (l i - y i) := by rfl

/-- Each entry of `ineqViolationVec` is nonnegative. -/
lemma ineqViolationVec_nonneg {m : ℕ} (y l u : Fin m → ℝ) (i : Fin m) :
    0 ≤ ineqViolationVec y l u i := add_nonneg (posPart_nonneg _) (posPart_nonneg _)

/-- When $l_i \le y_i \le u_i$, the $i$-th violation component is zero. -/
lemma ineqViolationVec_eq_zero_of_mem {m : ℕ} {y l u : Fin m → ℝ} {i : Fin m}
    (hl : l i ≤ y i) (hu : y i ≤ u i) : ineqViolationVec y l u i = 0 := by
  simp only [ineqViolationVec_apply, posPart_def]
  have h1 : max (y i - u i) 0 = 0 := max_eq_right (sub_nonpos.mpr hu)
  have h2 : max (l i - y i) 0 = 0 := max_eq_right (sub_nonpos.mpr hl)
  linarith

/-- Squared $\ell_2$ penalty
$c(\mathbf{x}^{(b)}) = \|[\mathbf{g}(\mathbf{x}^{(b)}) - \mathbf{u}]_+ +
[\mathbf{l} - \mathbf{g}(\mathbf{x}^{(b)})]_+\|_2^2$
on network inequality violations in Equation `(5)` (`eq:training_loss`). -/
def l2ViolationPenalty {m : ℕ} (gVal l u : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, (ineqViolationVec gVal l u i) ^ 2

lemma l2ViolationPenalty_def {m : ℕ} (gVal l u : Fin m → ℝ) :
    l2ViolationPenalty gVal l u = ∑ i : Fin m, (ineqViolationVec gVal l u i) ^ 2 := by rfl

/-- The $\ell_2$ violation penalty $c(\mathbf{x})$ is always nonnegative. -/
lemma l2ViolationPenalty_nonneg {m : ℕ} (gVal l u : Fin m → ℝ) :
    0 ≤ l2ViolationPenalty gVal l u :=
  Finset.sum_nonneg fun i _ ↦ sq_nonneg (ineqViolationVec gVal l u i)

/-- Canonical Euclidean $\ell_2$ norm bridge: `l2ViolationPenalty` equals the squared norm of
`ineqViolationVec` in `EuclideanSpace ℝ (Fin m)`. -/
theorem l2ViolationPenalty_eq_sq_norm {m : ℕ} (gVal l u : Fin m → ℝ) :
    l2ViolationPenalty gVal l u = ‖WithLp.toLp 2 (ineqViolationVec gVal l u)‖ ^ 2 := by
  rw [l2ViolationPenalty_def, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Real.norm_eq_abs, sq_abs]

/-- The $\ell_2$ violation penalty vanishes if and only if every inequality $l_i \le g_i \le u_i$
holds. -/
theorem l2ViolationPenalty_eq_zero_iff {m : ℕ} {gVal l u : Fin m → ℝ} :
    l2ViolationPenalty gVal l u = 0 ↔ ∀ i, l i ≤ gVal i ∧ gVal i ≤ u i := by
  rw [l2ViolationPenalty_def, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _]
  constructor
  · intro h i
    have h0 : ineqViolationVec gVal l u i = 0 := sq_eq_zero_iff.mp (h i (Finset.mem_univ i))
    rw [ineqViolationVec_apply, posPart_def, posPart_def] at h0
    have h1 : 0 ≤ max (gVal i - u i) 0 := le_max_right _ _
    have h2 : 0 ≤ max (l i - gVal i) 0 := le_max_right _ _
    exact ⟨by linarith [le_max_left (l i - gVal i) 0],
      by linarith [le_max_left (gVal i - u i) 0]⟩
  · intro h i _
    rw [ineqViolationVec_eq_zero_of_mem (h i).1 (h i).2, sq_eq_zero_iff]

/-- Self-supervised minibatch training loss
$\mathcal{L}(\theta) = \frac{1}{|\mathcal{B}|} \sum_{b \in \mathcal{B}} (f(\mathbf{x}^{(b)}) +
\rho c(\mathbf{x}^{(b)}))$ in Equation `(5)` (`eq:training_loss`). -/
noncomputable def trainingLoss {B_sz m : ℕ} (fBatch : Fin B_sz → ℝ)
    (gBatch : Fin B_sz → Fin m → ℝ) (l u : Fin m → ℝ) (ρ : ℝ) : ℝ :=
  (1 / (B_sz : ℝ)) * ∑ b : Fin B_sz, (fBatch b + ρ * l2ViolationPenalty (gBatch b) l u)

lemma trainingLoss_def {B_sz m : ℕ} (fBatch : Fin B_sz → ℝ)
    (gBatch : Fin B_sz → Fin m → ℝ) (l u : Fin m → ℝ) (ρ : ℝ) :
    trainingLoss fBatch gBatch l u ρ =
      (1 / (B_sz : ℝ)) * ∑ b : Fin B_sz, (fBatch b + ρ * l2ViolationPenalty (gBatch b) l u) := by
  rfl

/-- Maximum nodal power-flow residual
$R_{\mathrm{pf}}(\mathbf{x}) = \|\mathbf{s}^{\mathrm{der}} - \mathbf{s}^{\mathrm{load}} -
\mathrm{diag}(\mathbf{v})\overline{\mathbf{i}}\|_\infty$
of Equations `(1b)`–`(1c)` (`main.tex:552`). -/
noncomputable def powerFlowResidual {N_p N_0 : ℕ} (Y : AdmittanceBlocks N_p N_0)
    (v0 : Fin N_0 → ℂ) (sDer sLoad v : Fin N_p → ℂ) : ℝ :=
  ‖fun n ↦ (sDer n - sLoad n) - v n * star (nodalCurrent Y v0 v n)‖

lemma powerFlowResidual_def {N_p N_0 : ℕ} (Y : AdmittanceBlocks N_p N_0)
    (v0 : Fin N_0 → ℂ) (sDer sLoad v : Fin N_p → ℂ) :
    powerFlowResidual Y v0 sDer sLoad v =
      ‖fun n ↦ (sDer n - sLoad n) - v n * star (nodalCurrent Y v0 v n)‖ := by rfl

/-- The nodal power-flow residual $R_{\mathrm{pf}}(\mathbf{x})$ is always nonnegative. -/
lemma powerFlowResidual_nonneg {N_p N_0 : ℕ} (Y : AdmittanceBlocks N_p N_0)
    (v0 : Fin N_0 → ℂ) (sDer sLoad v : Fin N_p → ℂ) :
    0 ≤ powerFlowResidual Y v0 sDer sLoad v := norm_nonneg _

/-- The nodal power-flow residual $R_{\mathrm{pf}}(\mathbf{x})$ vanishes if and only if exact
nodal complex power balance `(1b)`–`(1c)` holds. -/
theorem powerFlowResidual_eq_zero_iff {N_p N_0 : ℕ} (Y : AdmittanceBlocks N_p N_0)
    (v0 : Fin N_0 → ℂ) (sDer sLoad v : Fin N_p → ℂ) :
    powerFlowResidual Y v0 sDer sLoad v = 0 ↔
      PowerBalance sDer sLoad v (nodalCurrent Y v0 v) := by
  rw [powerFlowResidual_def, norm_eq_zero, funext_iff, PowerBalance_iff]
  exact forall_congr' fun _ ↦ sub_eq_zero

/-- Combined maximum violation
$V_{\mathrm{max}}(\mathbf{x}) = \max\{V(\mathbf{x}), R_{\mathrm{pf}}(\mathbf{x})\}$
from Section IV.A (`main.tex:552`). -/
def maxViolation (vInfty rPf : ℝ) : ℝ := max vInfty rPf

lemma maxViolation_def (vInfty rPf : ℝ) : maxViolation vInfty rPf = max vInfty rPf := by rfl

/-- Combined maximum violation evaluated directly from inequality outputs $\mathbf{g}(\mathbf{x})$
and nodal power-flow residual $R_{\mathrm{pf}}(\mathbf{x})$ (`main.tex:552`). -/
noncomputable def maxViolationOf {N_p N_0 m : ℕ} (Y : AdmittanceBlocks N_p N_0)
    (v0 : Fin N_0 → ℂ) (sDer sLoad v : Fin N_p → ℂ) (gVal l u : Fin m → ℝ) : ℝ :=
  maxViolation ‖ineqViolationVec gVal l u‖ (powerFlowResidual Y v0 sDer sLoad v)

lemma maxViolationOf_def {N_p N_0 m : ℕ} (Y : AdmittanceBlocks N_p N_0)
    (v0 : Fin N_0 → ℂ) (sDer sLoad v : Fin N_p → ℂ) (gVal l u : Fin m → ℝ) :
    maxViolationOf Y v0 sDer sLoad v gVal l u =
      maxViolation ‖ineqViolationVec gVal l u‖ (powerFlowResidual Y v0 sDer sLoad v) := by rfl

/-- Test-set mean constraint violation $\frac{1}{|\mathcal{T}|} \sum_{t \in \mathcal{T}}
V_{\mathrm{max}}(\mathbf{x}^{(t)})$ (`main.tex:555`). -/
noncomputable def meanViolationMetric {T_sz : ℕ} (vMax : Fin T_sz → ℝ) : ℝ :=
  (1 / (T_sz : ℝ)) * ∑ t : Fin T_sz, vMax t

lemma meanViolationMetric_def {T_sz : ℕ} (vMax : Fin T_sz → ℝ) :
    meanViolationMetric vMax = (1 / (T_sz : ℝ)) * ∑ t : Fin T_sz, vMax t := by rfl

/-- Test-set mean absolute cost gap $\frac{1}{|\mathcal{T}|} \sum_{t \in \mathcal{T}}
|f(\mathbf{x}^{(t)}) - f^{\star,(t)}|$ (`main.tex:556`). -/
noncomputable def absCostGapMetric {T_sz : ℕ} (fPred fStar : Fin T_sz → ℝ) : ℝ :=
  (1 / (T_sz : ℝ)) * ∑ t : Fin T_sz, |fPred t - fStar t|

lemma absCostGapMetric_def {T_sz : ℕ} (fPred fStar : Fin T_sz → ℝ) :
    absCostGapMetric fPred fStar = (1 / (T_sz : ℝ)) * ∑ t : Fin T_sz, |fPred t - fStar t| := by
  rfl

/-- Test-set mean percentage optimality gap $\frac{1}{|\mathcal{T}|} \sum_{t \in \mathcal{T}}
\frac{f(\mathbf{x}^{(t)}) - f^{\star,(t)}}{f^{\star,(t)}} \times 100$ (`main.tex:557`). -/
noncomputable def optimalityGapMetric {T_sz : ℕ} (fPred fStar : Fin T_sz → ℝ) : ℝ :=
  (1 / (T_sz : ℝ)) * ∑ t : Fin T_sz, ((fPred t - fStar t) / fStar t) * 100

lemma optimalityGapMetric_def {T_sz : ℕ} (fPred fStar : Fin T_sz → ℝ) :
    optimalityGapMetric fPred fStar =
      (1 / (T_sz : ℝ)) * ∑ t : Fin T_sz, ((fPred t - fStar t) / fStar t) * 100 := by rfl

end LossAndMetrics

end Papers.arxiv_2608_25095
