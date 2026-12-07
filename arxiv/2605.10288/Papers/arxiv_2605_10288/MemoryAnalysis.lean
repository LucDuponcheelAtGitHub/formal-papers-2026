module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Hengrui Zhang, Boao Kong, Engao Zhang, and Kun Yuan, "BROS: Bias-Corrected Randomized
   Subspaces for Memory-Efficient Single-Loop Bilevel Optimization", arXiv:2605.10288 (v2),
   https://arxiv.org/abs/2605.10288. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Hadamard

/-!
# Memory Analysis and Optimizer Compatibility for BROS

This file formalizes the non-GQA Transformer decoder-block peak-memory accounting from
Section 4 (`\label{sec:memory_efficiency}`, Table 2 `\label{tab:memory_constants_bros}`) and
Appendix D (`\label{sec:memory_compute_analysis}`, Tables 3 and 4
`\label{tab:peak_memory_no_gqa}`), together with the momentum-SGD and decoupled
weight-decay AdamW update rules for the lifted lower and auxiliary directions from Appendix B.2
of `arXiv:2605.10288v2`.

## Main declarations

* `fullSpaceParamSlots`, `fullSpaceActSlots`: full-space parameter slot count
  $S_{\mathrm{full}} = 12 n^2$ and activation slot count
  $A_{\mathrm{full}} = 15 b s n + 2 b h s^2$.
* `projParamSlots`, `brosActSlots`: BROS projected parameter tuple size
  $S_{\mathrm{proj}} = \frac{31}{3} r n$ and trainable-side activation footprint
  $A_{\mathrm{BROS}} = \frac{28}{3} b s n + 2 b h s^2 + 4 b s r$.
* `brosPeakMemory`, `maSobaPeakMemory`, `fdeHboPeakMemory`, `penaltyPeakMemory`: peak-memory
  proxies $M_{\mathrm{peak}} = M_{\mathrm{state}} + M_{\mathrm{act}} + M_{\mathrm{dir}}$ for
  BROS, MA-SOBA (full-space exact), FdeHBO, and Penalty.
* `brosPeakMemory_lt_maSobaPeakMemory`,
  `maSobaPeakMemory_reduction_ratio_tau_one_rho_quarter`,
  `penaltyPeakMemory_reduction_ratio_tau_two_rho_quarter`: strict memory reduction guarantees for
  any nontrivial subspace rank $r < n$ and exact relative non-attention memory savings at
  $(\tau, \rho) = (1, 1/4)$ ($47/126 \approx 37.30\%$) and $(\tau, \rho) = (2, 1/4)$
  ($25/324 \approx 7.72\%$).
* `momentumVelStep`, `momentumParamStep`: momentum-SGD velocity and parameter recursion for the
  lower and auxiliary directions.
* `adamMoment1Step`, `adamMoment2Step`, `adamBiasCorr1`, `adamBiasCorr2`, `adamWBlockStep`:
  first- and second-moment recursions (using Mathlib's `Matrix.hadamard`), bias corrections, and
  decoupled weight-decay AdamW block update, together with second-moment nonnegativity,
  denominator positivity, and Cauchy-Schwarz entrywise step bounds when $\rho_1 = \rho_2$.

## Source correspondence

* Section 4 and Table 2:
  `brosPeakMemory`, `maSobaPeakMemory`, `fdeHboPeakMemory`, `penaltyPeakMemory`,
  `brosPeakMemory_lt_maSobaPeakMemory`,
  `maSobaPeakMemory_reduction_ratio_tau_one_rho_quarter`,
  `penaltyPeakMemory_reduction_ratio_tau_two_rho_quarter`.
* Appendix B.2:
  `momentumVelStep`, `momentumParamStep`, `adamMoment1Step`, `adamMoment2Step`,
  `adamBiasCorr1`, `adamBiasCorr2`, `adamWBlockStep`, `adamMoment2Step_nonneg`,
  `adamBiasCorr2_nonneg`, `adamBiasCorr1_sq_le_adamBiasCorr2`, `abs_adamW_ratio_le_one`.
* Appendix D.1:
  `qkvParamSlots`, `outProjParamSlots`, `ffnUpGateParamSlots`, `ffnDownParamSlots`,
  `fullSpaceParamSlots`, `fullSpaceParamSlots_eq_sum`, `fullSpaceHiddenActSlots`,
  `attentionActSlots`, `fullSpaceActSlots`, `fullSpaceActSlots_eq_sum`.
* Appendix D.2 (`\label{subsec:bros_memory_non_gqa}`,
  Table 3 `\label{tab:peak_memory_no_gqa}`):
  `projQkvSlots`, `projOutSlots`, `projFfnUpGateSlots`, `projFfnDownSlots`, `projParamSlots`,
  `projParamSlots_eq_sum`, `brosActSlots`, `brosStateSlots`, `brosDirSlots`,
  `brosPeakMemory_eq_state_add_act_add_dir`.
* Appendix D.3 (`\label{subsec:baseline_memory_non_gqa}`,
  Table 4 `\label{tab:additional_baseline_memory}`):
  `maSobaStateSlots`, `maSobaDirSlots`, `maSobaPeakMemory_eq_state_add_act_add_dir`,
  `fdeHboStateSlots`, `fdeHboDirSlots`, `fdeHboPeakMemory_eq_state_add_act_add_dir`,
  `penaltyStateSlots`, `penaltyDirSlots`, `penaltyPeakMemory_eq_state_add_act_add_dir`.

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2605_10288

/-! ### 1. Non-GQA Transformer Decoder-Block Scalar Memory Accounting

Source: Appendix D.1--D.3. -/

/-- Full-space scalar parameter slot count $3 n^2$ of the concatenated query-key-value projection
$Y_{qkv} = [Y_q, Y_k, Y_v] \in \mathbb{R}^{n \times 3n}$ in a non-GQA decoder block. -/
def qkvParamSlots (n : ℝ) : ℝ := 3 * n ^ 2

theorem qkvParamSlots_def (n : ℝ) : qkvParamSlots n = 3 * n ^ 2 := by rfl

/-- Full-space scalar parameter slot count $n^2$ of the attention output projection
$Y_o \in \mathbb{R}^{n \times n}$ in a non-GQA decoder block. -/
def outProjParamSlots (n : ℝ) : ℝ := n ^ 2

theorem outProjParamSlots_def (n : ℝ) : outProjParamSlots n = n ^ 2 := by rfl

/-- Full-space scalar parameter slot count $\frac{16}{3} n^2$ of the SwiGLU up/gate projection
$Y_{ff} = [Y_g, Y_u] \in \mathbb{R}^{n \times \frac{16}{3} n}$ with intermediate width
$m = \frac{8}{3} n$. -/
def ffnUpGateParamSlots (n : ℝ) : ℝ := (16 / 3 : ℝ) * n ^ 2

theorem ffnUpGateParamSlots_def (n : ℝ) :
    ffnUpGateParamSlots n = (16 / 3 : ℝ) * n ^ 2 := by rfl

/-- Full-space scalar parameter slot count $\frac{8}{3} n^2$ of the SwiGLU down projection
$Y_d \in \mathbb{R}^{\frac{8}{3} n \times n}$ with intermediate width $m = \frac{8}{3} n$. -/
def ffnDownParamSlots (n : ℝ) : ℝ := (8 / 3 : ℝ) * n ^ 2

theorem ffnDownParamSlots_def (n : ℝ) :
    ffnDownParamSlots n = (8 / 3 : ℝ) * n ^ 2 := by rfl

/-- Total full-space parameter slot count $S_{\mathrm{full}} = 12 n^2$ of one trainable non-GQA
Transformer decoder block $\boldsymbol{Y} = (Y_{qkv}, Y_o, Y_{ff}, Y_d)$. -/
def fullSpaceParamSlots (n : ℝ) : ℝ := 12 * n ^ 2

theorem fullSpaceParamSlots_def (n : ℝ) : fullSpaceParamSlots n = 12 * n ^ 2 := by rfl

/-- The full-space block parameter count $S_{\mathrm{full}} = 12 n^2$ decomposes as the sum of the
QKV ($3 n^2$), output ($n^2$), FFN up/gate ($\frac{16}{3} n^2$), and FFN down ($\frac{8}{3} n^2$)
parameter blocks. -/
theorem fullSpaceParamSlots_eq_sum (n : ℝ) :
    qkvParamSlots n + outProjParamSlots n + ffnUpGateParamSlots n + ffnDownParamSlots n =
      fullSpaceParamSlots n := by
  unfold qkvParamSlots outProjParamSlots ffnUpGateParamSlots ffnDownParamSlots fullSpaceParamSlots
  ring

/-- Saved hidden-state activation slot count $15 b s n$ for a full-space backward pass through
one non-GQA decoder block. -/
def fullSpaceHiddenActSlots (b s n : ℝ) : ℝ := 15 * b * s * n

theorem fullSpaceHiddenActSlots_def (b s n : ℝ) :
    fullSpaceHiddenActSlots b s n = 15 * b * s * n := by rfl

/-- Saved attention-score and attention-probability activation slot count $2 b h s^2$ for one
non-GQA decoder block. -/
def attentionActSlots (b h s : ℝ) : ℝ := 2 * b * h * s ^ 2

theorem attentionActSlots_def (b h s : ℝ) :
    attentionActSlots b h s = 2 * b * h * s ^ 2 := by rfl

/-- Full-space trainable-side activation footprint $A_{\mathrm{full}} = 15 b s n + 2 b h s^2$ of
one non-GQA decoder block. -/
def fullSpaceActSlots (b s n h : ℝ) : ℝ := 15 * b * s * n + 2 * b * h * s ^ 2

theorem fullSpaceActSlots_def (b s n h : ℝ) :
    fullSpaceActSlots b s n h = 15 * b * s * n + 2 * b * h * s ^ 2 := by rfl

/-- The full-space trainable-side activation footprint $A_{\mathrm{full}}$ is the sum of the
saved hidden activations ($15 b s n$) and attention activations ($2 b h s^2$). -/
theorem fullSpaceActSlots_eq_sum (b s n h : ℝ) :
    fullSpaceHiddenActSlots b s n + attentionActSlots b h s = fullSpaceActSlots b s n h := by
  rfl

/-- Projected QKV block slot count $3 r n$ for $B_{qkv}, C_{qkv} \in \mathbb{R}^{r \times 3n}$
under rank-$r$ subspace projection. -/
def projQkvSlots (r n : ℝ) : ℝ := 3 * r * n

theorem projQkvSlots_def (r n : ℝ) : projQkvSlots r n = 3 * r * n := by rfl

/-- Projected output block slot count $r n$ for $B_o, C_o \in \mathbb{R}^{r \times n}$ under
rank-$r$ subspace projection. -/
def projOutSlots (r n : ℝ) : ℝ := r * n

theorem projOutSlots_def (r n : ℝ) : projOutSlots r n = r * n := by rfl

/-- Projected FFN up/gate block slot count $\frac{16}{3} r n$ for
$B_{ff}, C_{ff} \in \mathbb{R}^{r \times \frac{16}{3} n}$ under rank-$r$ subspace projection. -/
def projFfnUpGateSlots (r n : ℝ) : ℝ := (16 / 3 : ℝ) * r * n

theorem projFfnUpGateSlots_def (r n : ℝ) :
    projFfnUpGateSlots r n = (16 / 3 : ℝ) * r * n := by rfl

/-- Projected FFN down block slot count $r n$ for $B_d, C_d \in \mathbb{R}^{r \times n}$ under
rank-$r$ subspace projection $P_d \in \mathbb{R}^{\frac{8}{3} n \times r}$. -/
def projFfnDownSlots (r n : ℝ) : ℝ := r * n

theorem projFfnDownSlots_def (r n : ℝ) : projFfnDownSlots r n = r * n := by rfl

/-- Total scalar slot count $S_{\mathrm{proj}} = \frac{31}{3} r n$ of one projected block tuple
$(B_{qkv}, B_o, B_{ff}, B_d)$ in BROS. -/
def projParamSlots (r n : ℝ) : ℝ := (31 / 3 : ℝ) * r * n

theorem projParamSlots_def (r n : ℝ) :
    projParamSlots r n = (31 / 3 : ℝ) * r * n := by rfl

/-- The projected block tuple size $S_{\mathrm{proj}} = \frac{31}{3} r n$ decomposes as the sum of
the projected QKV ($3 r n$), output ($r n$), FFN up/gate ($\frac{16}{3} r n$), and FFN down
($r n$) slot counts. -/
theorem projParamSlots_eq_sum (r n : ℝ) :
    projQkvSlots r n + projOutSlots r n + projFfnUpGateSlots r n + projFfnDownSlots r n =
      projParamSlots r n := by
  unfold projQkvSlots projOutSlots projFfnUpGateSlots projFfnDownSlots projParamSlots
  ring

/-- Projected trainable-side activation footprint
$A_{\mathrm{BROS}} = \frac{28}{3} b s n + 2 b h s^2 + 4 b s r$ of BROS on one non-GQA decoder
block. -/
def brosActSlots (b s n h r : ℝ) : ℝ :=
  (28 / 3 : ℝ) * b * s * n + 2 * b * h * s ^ 2 + 4 * b * s * r

theorem brosActSlots_def (b s n h r : ℝ) :
    brosActSlots b s n h r =
      (28 / 3 : ℝ) * b * s * n + 2 * b * h * s ^ 2 + 4 * b * s * r := by rfl

/-- Persistent lower and auxiliary state slot count
$M_{\mathrm{state}}^{\mathrm{BROS}} = 2 S_{\mathrm{full}} = 24 n^2$ stored for the lower and
auxiliary states $(\boldsymbol{Y}^k, \boldsymbol{Z}^k)$ in BROS. -/
def brosStateSlots (n : ℝ) : ℝ := 2 * fullSpaceParamSlots n

theorem brosStateSlots_def (n : ℝ) : brosStateSlots n = 2 * fullSpaceParamSlots n := by rfl

/-- Explicit polynomial form $M_{\mathrm{state}}^{\mathrm{BROS}} = 24 n^2$. -/
theorem brosStateSlots_eq (n : ℝ) : brosStateSlots n = 24 * n ^ 2 := by
  unfold brosStateSlots fullSpaceParamSlots
  ring

/-- Online projected lower and auxiliary direction slot count
$M_{\mathrm{dir}}^{\mathrm{BROS}} = 2 S_{\mathrm{proj}} = \frac{62}{3} r n$ for BROS. -/
def brosDirSlots (r n : ℝ) : ℝ := 2 * projParamSlots r n

theorem brosDirSlots_def (r n : ℝ) : brosDirSlots r n = 2 * projParamSlots r n := by rfl

/-- Explicit bilinear form $M_{\mathrm{dir}}^{\mathrm{BROS}} = \frac{62}{3} r n$. -/
theorem brosDirSlots_eq (r n : ℝ) : brosDirSlots r n = (62 / 3 : ℝ) * r * n := by
  unfold brosDirSlots projParamSlots
  ring

/-- Counted peak-memory proxy
$M_{\mathrm{peak}}^{\mathrm{BROS}} = 24 n^2 + \frac{28}{3} b s n + 2 b h s^2 + 4 b s r +
\frac{62}{3} r n$ of BROS on one non-GQA Transformer decoder block. -/
def brosPeakMemory (b s n h r : ℝ) : ℝ :=
  24 * n ^ 2 + (28 / 3 : ℝ) * b * s * n + 2 * b * h * s ^ 2 + 4 * b * s * r +
    (62 / 3 : ℝ) * r * n

theorem brosPeakMemory_def (b s n h r : ℝ) :
    brosPeakMemory b s n h r =
      24 * n ^ 2 + (28 / 3 : ℝ) * b * s * n + 2 * b * h * s ^ 2 + 4 * b * s * r +
        (62 / 3 : ℝ) * r * n := by rfl

/-- Peak-memory decomposition $M_{\mathrm{peak}}^{\mathrm{BROS}} =
M_{\mathrm{state}}^{\mathrm{BROS}} + A_{\mathrm{BROS}} + M_{\mathrm{dir}}^{\mathrm{BROS}}$ for
BROS on one non-GQA decoder block. -/
theorem brosPeakMemory_eq_state_add_act_add_dir (b s n h r : ℝ) :
    brosPeakMemory b s n h r =
      brosStateSlots n + brosActSlots b s n h r + brosDirSlots r n := by
  unfold brosPeakMemory brosStateSlots fullSpaceParamSlots brosActSlots brosDirSlots
    projParamSlots
  ring

/-- Persistent lower and auxiliary state slot count $24 n^2$ of MA-SOBA (full-space exact
single-loop baseline). -/
def maSobaStateSlots (n : ℝ) : ℝ := 24 * n ^ 2

theorem maSobaStateSlots_def (n : ℝ) : maSobaStateSlots n = 24 * n ^ 2 := by rfl

/-- Full-space online lower and auxiliary gradient direction slot count $24 n^2$ of MA-SOBA. -/
def maSobaDirSlots (n : ℝ) : ℝ := 24 * n ^ 2

theorem maSobaDirSlots_def (n : ℝ) : maSobaDirSlots n = 24 * n ^ 2 := by rfl

/-- Counted peak-memory proxy $M_{\mathrm{peak}}^{\mathrm{MA\text{-}SOBA}} =
48 n^2 + 15 b s n + 2 b h s^2$ of MA-SOBA (full-space exact recursion) on one non-GQA decoder
block. -/
def maSobaPeakMemory (b s n h : ℝ) : ℝ :=
  48 * n ^ 2 + 15 * b * s * n + 2 * b * h * s ^ 2

theorem maSobaPeakMemory_def (b s n h : ℝ) :
    maSobaPeakMemory b s n h = 48 * n ^ 2 + 15 * b * s * n + 2 * b * h * s ^ 2 := by rfl

/-- Peak-memory decomposition $M_{\mathrm{peak}}^{\mathrm{MA\text{-}SOBA}} =
M_{\mathrm{state}}^{\mathrm{MA\text{-}SOBA}} + A_{\mathrm{full}} +
M_{\mathrm{dir}}^{\mathrm{MA\text{-}SOBA}}$ for MA-SOBA. -/
theorem maSobaPeakMemory_eq_state_add_act_add_dir (b s n h : ℝ) :
    maSobaPeakMemory b s n h =
      maSobaStateSlots n + fullSpaceActSlots b s n h + maSobaDirSlots n := by
  unfold maSobaPeakMemory maSobaStateSlots fullSpaceActSlots maSobaDirSlots
  ring

/-- Persistent state slot count $48 n^2$ of FdeHBO (lower and auxiliary iterates together with
one-step-lag iterates and recursive momentum states). -/
def fdeHboStateSlots (n : ℝ) : ℝ := 48 * n ^ 2

theorem fdeHboStateSlots_def (n : ℝ) : fdeHboStateSlots n = 48 * n ^ 2 := by rfl

/-- Online lower and auxiliary direction slot count $24 n^2$ of FdeHBO. -/
def fdeHboDirSlots (n : ℝ) : ℝ := 24 * n ^ 2

theorem fdeHboDirSlots_def (n : ℝ) : fdeHboDirSlots n = 24 * n ^ 2 := by rfl

/-- Counted peak-memory proxy $M_{\mathrm{peak}}^{\mathrm{FdeHBO}} =
72 n^2 + 15 b s n + 2 b h s^2$ of FdeHBO on one non-GQA decoder block. -/
def fdeHboPeakMemory (b s n h : ℝ) : ℝ :=
  72 * n ^ 2 + 15 * b * s * n + 2 * b * h * s ^ 2

theorem fdeHboPeakMemory_def (b s n h : ℝ) :
    fdeHboPeakMemory b s n h = 72 * n ^ 2 + 15 * b * s * n + 2 * b * h * s ^ 2 := by rfl

/-- Peak-memory decomposition $M_{\mathrm{peak}}^{\mathrm{FdeHBO}} =
M_{\mathrm{state}}^{\mathrm{FdeHBO}} + A_{\mathrm{full}} +
M_{\mathrm{dir}}^{\mathrm{FdeHBO}}$ for FdeHBO. -/
theorem fdeHboPeakMemory_eq_state_add_act_add_dir (b s n h : ℝ) :
    fdeHboPeakMemory b s n h =
      fdeHboStateSlots n + fullSpaceActSlots b s n h + fdeHboDirSlots n := by
  unfold fdeHboPeakMemory fdeHboStateSlots fullSpaceActSlots fdeHboDirSlots
  ring

/-- Persistent lower-variable state slot count $12 n^2$ of the finite-difference Penalty baseline
(which omits the auxiliary linear-system state). -/
def penaltyStateSlots (n : ℝ) : ℝ := 12 * n ^ 2

theorem penaltyStateSlots_def (n : ℝ) : penaltyStateSlots n = 12 * n ^ 2 := by rfl

/-- Full-space lower-gradient direction slot count $12 n^2$ of the Penalty baseline. -/
def penaltyDirSlots (n : ℝ) : ℝ := 12 * n ^ 2

theorem penaltyDirSlots_def (n : ℝ) : penaltyDirSlots n = 12 * n ^ 2 := by rfl

/-- Counted peak-memory proxy $M_{\mathrm{peak}}^{\mathrm{Penalty}} =
24 n^2 + 15 b s n + 2 b h s^2$ of the Penalty baseline on one non-GQA decoder block. -/
def penaltyPeakMemory (b s n h : ℝ) : ℝ :=
  24 * n ^ 2 + 15 * b * s * n + 2 * b * h * s ^ 2

theorem penaltyPeakMemory_def (b s n h : ℝ) :
    penaltyPeakMemory b s n h = 24 * n ^ 2 + 15 * b * s * n + 2 * b * h * s ^ 2 := by rfl

/-- Peak-memory decomposition $M_{\mathrm{peak}}^{\mathrm{Penalty}} =
M_{\mathrm{state}}^{\mathrm{Penalty}} + A_{\mathrm{full}} +
M_{\mathrm{dir}}^{\mathrm{Penalty}}$ for the Penalty baseline. -/
theorem penaltyPeakMemory_eq_state_add_act_add_dir (b s n h : ℝ) :
    penaltyPeakMemory b s n h =
      penaltyStateSlots n + fullSpaceActSlots b s n h + penaltyDirSlots n := by
  unfold penaltyPeakMemory penaltyStateSlots fullSpaceActSlots penaltyDirSlots
  ring

/-! ### 2. Comparative Memory Reduction Theorems

Source: Section 4 and Table 2. -/

/-- Exact peak-memory savings of BROS relative to MA-SOBA (full-space exact recursion), factored
into direction memory savings $(24 n - \frac{62}{3} r) n$ and activation memory savings
$(\frac{17}{3} n - 4 r) b s$. -/
theorem maSobaPeakMemory_sub_brosPeakMemory (b s n h r : ℝ) :
    maSobaPeakMemory b s n h - brosPeakMemory b s n h r =
      (24 * n - (62 / 3 : ℝ) * r) * n + ((17 / 3 : ℝ) * n - 4 * r) * b * s := by
  unfold maSobaPeakMemory brosPeakMemory
  ring

/-- Exact peak-memory difference between the Penalty baseline and BROS, balancing BROS's
activation savings $\frac{17}{3} b s n - 4 b s r$ against its auxiliary direction cost
$\frac{62}{3} r n$. -/
theorem penaltyPeakMemory_sub_brosPeakMemory (b s n h r : ℝ) :
    penaltyPeakMemory b s n h - brosPeakMemory b s n h r =
      ((17 / 3 : ℝ) * b * s - (62 / 3 : ℝ) * r) * n - 4 * b * s * r := by
  unfold penaltyPeakMemory brosPeakMemory
  ring

/-- Exact peak-memory overhead $24 n^2$ of FdeHBO over MA-SOBA due to lag and momentum states. -/
theorem fdeHboPeakMemory_sub_maSobaPeakMemory (b s n h : ℝ) :
    fdeHboPeakMemory b s n h - maSobaPeakMemory b s n h = 24 * n ^ 2 := by
  unfold fdeHboPeakMemory maSobaPeakMemory
  ring

/-- For any positive hidden size $n > 0$ and nontrivial subspace rank $r < n$, BROS strictly
reduces online gradient/direction memory relative to MA-SOBA:
$\frac{62}{3} r n < 24 n^2$. -/
theorem brosDirSlots_lt_maSobaDirSlots {r n : ℝ} (hn : 0 < n) (hr : r < n) :
    brosDirSlots r n < maSobaDirSlots n := by
  unfold brosDirSlots projParamSlots maSobaDirSlots
  have h1 : (62 / 3 : ℝ) * r < 24 * n := by linarith
  have h2 : (62 / 3 : ℝ) * r * n < 24 * n * n := mul_lt_mul_of_pos_right h1 hn
  linarith

/-- For any positive hidden size $n > 0$, nonnegative batch and sequence dimensions $b, s \ge 0$,
and nontrivial subspace rank $r < n$, BROS's trainable-side activation footprint does not exceed
the full-space activation footprint. -/
theorem brosActSlots_le_fullSpaceActSlots {b s n r : ℝ} (h : ℝ)
    (hb : 0 ≤ b) (hs : 0 ≤ s) (hn : 0 < n) (hr : r < n) :
    brosActSlots b s n h r ≤ fullSpaceActSlots b s n h := by
  have hdiff :
      fullSpaceActSlots b s n h - brosActSlots b s n h r =
        ((17 / 3 : ℝ) * n - 4 * r) * (b * s) := by
    unfold fullSpaceActSlots brosActSlots
    ring
  have hfactor : 0 < (17 / 3 : ℝ) * n - 4 * r := by linarith
  have hbs : 0 ≤ b * s := mul_nonneg hb hs
  have hnonneg : 0 ≤ fullSpaceActSlots b s n h - brosActSlots b s n h r := by
    rw [hdiff]
    exact mul_nonneg (le_of_lt hfactor) hbs
  linarith

/-- For any positive dimensions $b, s, n > 0$ and nontrivial subspace rank $r < n$, BROS strictly
reduces the trainable-side activation footprint relative to full-space methods. -/
theorem brosActSlots_lt_fullSpaceActSlots {b s n r : ℝ} (h : ℝ)
    (hb : 0 < b) (hs : 0 < s) (hn : 0 < n) (hr : r < n) :
    brosActSlots b s n h r < fullSpaceActSlots b s n h := by
  have hdiff :
      fullSpaceActSlots b s n h - brosActSlots b s n h r =
        ((17 / 3 : ℝ) * n - 4 * r) * (b * s) := by
    unfold fullSpaceActSlots brosActSlots
    ring
  have hfactor : 0 < (17 / 3 : ℝ) * n - 4 * r := by linarith
  have hbs : 0 < b * s := mul_pos hb hs
  have hpos : 0 < fullSpaceActSlots b s n h - brosActSlots b s n h r := by
    rw [hdiff]
    exact mul_pos hfactor hbs
  linarith

/-- For any positive hidden size $n > 0$, nonnegative batch and sequence dimensions $b, s \ge 0$,
and nontrivial subspace rank $r < n$ ($\rho = r / n < 1$), BROS strictly reduces the peak-memory
proxy relative to MA-SOBA. -/
theorem brosPeakMemory_lt_maSobaPeakMemory {b s n r : ℝ} (h : ℝ)
    (hb : 0 ≤ b) (hs : 0 ≤ s) (hn : 0 < n) (hr : r < n) :
    brosPeakMemory b s n h r < maSobaPeakMemory b s n h := by
  have hdiff := maSobaPeakMemory_sub_brosPeakMemory b s n h r
  have hdir : 0 < (24 * n - (62 / 3 : ℝ) * r) * n :=
    mul_pos (by linarith) hn
  have hact : 0 ≤ ((17 / 3 : ℝ) * n - 4 * r) * b * s := by
    rw [mul_assoc]
    exact mul_nonneg (by linarith) (mul_nonneg hb hs)
  linarith

/-- For any nonzero hidden size $n \ne 0$, MA-SOBA has a strictly smaller peak-memory proxy than
FdeHBO. -/
theorem maSobaPeakMemory_lt_fdeHboPeakMemory {n : ℝ} (b s h : ℝ) (hn : n ≠ 0) :
    maSobaPeakMemory b s n h < fdeHboPeakMemory b s n h := by
  have hdiff := fdeHboPeakMemory_sub_maSobaPeakMemory b s n h
  have hn2 : 0 < n ^ 2 := sq_pos_of_ne_zero hn
  linarith

/-- At normalized batch-sequence ratio $\tau = b s / n = 1$ ($b s = n$), the non-attention
peak-memory proxy of MA-SOBA equals $63 n^2$. -/
theorem maSobaPeakMemory_sub_attention_tau_one {b s n : ℝ} (h : ℝ) (hτ : b * s = n) :
    maSobaPeakMemory b s n h - attentionActSlots b h s = 63 * n ^ 2 := by
  unfold maSobaPeakMemory attentionActSlots
  calc
    48 * n ^ 2 + 15 * b * s * n + 2 * b * h * s ^ 2 - 2 * b * h * s ^ 2
        = 48 * n ^ 2 + 15 * (b * s) * n := by ring
    _ = 48 * n ^ 2 + 15 * n * n := by rw [hτ]
    _ = 63 * n ^ 2 := by ring

/-- At normalized batch-sequence ratio $\tau = b s / n = 1$ ($b s = n$) and subspace projection
ratio $\rho = r / n = 1 / 4$ ($r = n / 4$), the non-attention peak-memory proxy of BROS equals
$\frac{79}{2} n^2 = 39.5 n^2$. -/
theorem brosPeakMemory_sub_attention_tau_one_rho_quarter {b s n : ℝ} (h : ℝ) (hτ : b * s = n) :
    brosPeakMemory b s n h (n / 4) - attentionActSlots b h s = (79 / 2 : ℝ) * n ^ 2 := by
  unfold brosPeakMemory attentionActSlots
  calc
    24 * n ^ 2 + (28 / 3 : ℝ) * b * s * n + 2 * b * h * s ^ 2 +
        4 * b * s * (n / 4) + (62 / 3 : ℝ) * (n / 4) * n - 2 * b * h * s ^ 2
        = 24 * n ^ 2 + (28 / 3 : ℝ) * (b * s) * n +
            4 * (b * s) * (n / 4) + (62 / 3 : ℝ) * (n / 4) * n := by ring
    _ = 24 * n ^ 2 + (28 / 3 : ℝ) * n * n +
          4 * n * (n / 4) + (62 / 3 : ℝ) * (n / 4) * n := by rw [hτ]
    _ = (79 / 2 : ℝ) * n ^ 2 := by ring

/-- At $(\tau, \rho) = (1, 1/4)$ ($b s = n$, $r = n / 4$) and any $n \ne 0$, BROS reduces the
non-attention peak-memory proxy relative to MA-SOBA by the exact fraction
$\frac{63 - 79/2}{63} = \frac{47}{126} \approx 37.30\%$. -/
theorem maSobaPeakMemory_reduction_ratio_tau_one_rho_quarter {b s n : ℝ} (h : ℝ)
    (hn : n ≠ 0) (hτ : b * s = n) :
    (maSobaPeakMemory b s n h - brosPeakMemory b s n h (n / 4)) /
        (maSobaPeakMemory b s n h - attentionActSlots b h s) =
      (47 / 126 : ℝ) := by
  have hma := maSobaPeakMemory_sub_attention_tau_one h hτ
  have hbr := brosPeakMemory_sub_attention_tau_one_rho_quarter h hτ
  have hnum :
      maSobaPeakMemory b s n h - brosPeakMemory b s n h (n / 4) =
        (47 / 2 : ℝ) * n ^ 2 := by linarith
  rw [hnum, hma]
  have hn2 : n ^ 2 ≠ 0 := pow_ne_zero 2 hn
  calc
    (47 / 2 : ℝ) * n ^ 2 / (63 * n ^ 2)
        = ((47 / 2 : ℝ) / 63) * (n ^ 2 / n ^ 2) := by ring
    _ = ((47 / 2 : ℝ) / 63) * 1 := by rw [div_self hn2]
    _ = (47 / 126 : ℝ) := by norm_num

/-- At normalized batch-sequence ratio $\tau = b s / n = 2$ ($b s = 2 n$), the non-attention
peak-memory proxy of the Penalty baseline equals $54 n^2$. -/
theorem penaltyPeakMemory_sub_attention_tau_two {b s n : ℝ} (h : ℝ) (hτ : b * s = 2 * n) :
    penaltyPeakMemory b s n h - attentionActSlots b h s = 54 * n ^ 2 := by
  unfold penaltyPeakMemory attentionActSlots
  calc
    24 * n ^ 2 + 15 * b * s * n + 2 * b * h * s ^ 2 - 2 * b * h * s ^ 2
        = 24 * n ^ 2 + 15 * (b * s) * n := by ring
    _ = 24 * n ^ 2 + 15 * (2 * n) * n := by rw [hτ]
    _ = 54 * n ^ 2 := by ring

/-- At normalized batch-sequence ratio $\tau = b s / n = 2$ ($b s = 2 n$) and subspace projection
ratio $\rho = r / n = 1 / 4$ ($r = n / 4$), the non-attention peak-memory proxy of BROS equals
$\frac{299}{6} n^2 \approx 49.83 n^2$. -/
theorem brosPeakMemory_sub_attention_tau_two_rho_quarter {b s n : ℝ} (h : ℝ)
    (hτ : b * s = 2 * n) :
    brosPeakMemory b s n h (n / 4) - attentionActSlots b h s = (299 / 6 : ℝ) * n ^ 2 := by
  unfold brosPeakMemory attentionActSlots
  calc
    24 * n ^ 2 + (28 / 3 : ℝ) * b * s * n + 2 * b * h * s ^ 2 +
        4 * b * s * (n / 4) + (62 / 3 : ℝ) * (n / 4) * n - 2 * b * h * s ^ 2
        = 24 * n ^ 2 + (28 / 3 : ℝ) * (b * s) * n +
            4 * (b * s) * (n / 4) + (62 / 3 : ℝ) * (n / 4) * n := by ring
    _ = 24 * n ^ 2 + (28 / 3 : ℝ) * (2 * n) * n +
          4 * (2 * n) * (n / 4) + (62 / 3 : ℝ) * (n / 4) * n := by rw [hτ]
    _ = (299 / 6 : ℝ) * n ^ 2 := by ring

/-- In the activation-dominated regime $(\tau, \rho) = (2, 1/4)$ ($b s = 2 n$, $r = n / 4$) with
$n \ne 0$, BROS has a strictly smaller peak-memory proxy than the Penalty baseline (saving
$\frac{25}{6} n^2$ slots) even while maintaining the auxiliary linear-system state. -/
theorem brosPeakMemory_lt_penaltyPeakMemory_tau_two_rho_quarter {b s n : ℝ} (h : ℝ)
    (hn : n ≠ 0) (hτ : b * s = 2 * n) :
    brosPeakMemory b s n h (n / 4) < penaltyPeakMemory b s n h := by
  have hpen := penaltyPeakMemory_sub_attention_tau_two h hτ
  have hbr := brosPeakMemory_sub_attention_tau_two_rho_quarter h hτ
  have hn2 : 0 < n ^ 2 := sq_pos_of_ne_zero hn
  linarith

/-- At $(\tau, \rho) = (2, 1/4)$ ($b s = 2 n$, $r = n / 4$) and any $n \ne 0$, BROS reduces the
non-attention peak-memory proxy relative to the Penalty baseline by the exact fraction
$\frac{54 - 299/6}{54} = \frac{25}{324} \approx 7.72\%$. -/
theorem penaltyPeakMemory_reduction_ratio_tau_two_rho_quarter {b s n : ℝ} (h : ℝ)
    (hn : n ≠ 0) (hτ : b * s = 2 * n) :
    (penaltyPeakMemory b s n h - brosPeakMemory b s n h (n / 4)) /
        (penaltyPeakMemory b s n h - attentionActSlots b h s) =
      (25 / 324 : ℝ) := by
  have hpen := penaltyPeakMemory_sub_attention_tau_two h hτ
  have hbr := brosPeakMemory_sub_attention_tau_two_rho_quarter h hτ
  have hnum :
      penaltyPeakMemory b s n h - brosPeakMemory b s n h (n / 4) =
        (25 / 6 : ℝ) * n ^ 2 := by linarith
  rw [hnum, hpen]
  have hn2 : n ^ 2 ≠ 0 := pow_ne_zero 2 hn
  calc
    (25 / 6 : ℝ) * n ^ 2 / (54 * n ^ 2)
        = ((25 / 6 : ℝ) / 54) * (n ^ 2 / n ^ 2) := by ring
    _ = ((25 / 6 : ℝ) / 54) * 1 := by rw [div_self hn2]
    _ = (25 / 324 : ℝ) := by norm_num

/-! ### 3. Compatibility with Momentum SGD and Adam-Family Optimizers

Source: Appendix B.2. -/

section MomentumAlgebra

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- One step of the exponential moving-average velocity update
$\boldsymbol{M}^{k+1} = \rho \boldsymbol{M}^k + (1 - \rho) G^{k+1}$ for a lifted search direction
$G^{k+1}$. -/
def momentumVelStep (ρ : ℝ) (M G : E) : E :=
  ρ • M + (1 - ρ) • G

theorem momentumVelStep_def (ρ : ℝ) (M G : E) :
    momentumVelStep ρ M G = ρ • M + (1 - ρ) • G := by rfl

/-- One step of the momentum-SGD variable update
$\boldsymbol{Y}^{k+1} = \boldsymbol{Y}^k - \beta \boldsymbol{M}^{k+1}$ using the accumulated
velocity $\boldsymbol{M}^{k+1} = \rho \boldsymbol{M}^k + (1 - \rho) G^{k+1}$. -/
def momentumParamStep (β ρ : ℝ) (Y M G : E) : E :=
  Y - β • momentumVelStep ρ M G

theorem momentumParamStep_def (β ρ : ℝ) (Y M G : E) :
    momentumParamStep β ρ Y M G = Y - β • momentumVelStep ρ M G := by rfl

/-- At $\rho = 0$, the momentum velocity update reduces to the current lifted direction $G$. -/
@[simp, grind =]
theorem momentumVelStep_zero (M G : E) :
    momentumVelStep 0 M G = G := by
  simp [momentumVelStep]

/-- At $\rho = 1$, the momentum velocity update freezes at the previous velocity $M$. -/
@[simp, grind =]
theorem momentumVelStep_one (M G : E) :
    momentumVelStep 1 M G = M := by
  simp [momentumVelStep]

/-- When $M = G$, the convex combination `momentumVelStep ρ G G` equals $G$ for every $\rho$. -/
@[simp, grind =]
theorem momentumVelStep_self (ρ : ℝ) (G : E) :
    momentumVelStep ρ G G = G := by
  unfold momentumVelStep
  rw [← add_smul, add_sub_cancel, one_smul]

/-- At $\rho = 0$, the momentum-SGD parameter update recovers the plain gradient step
$\boldsymbol{Y}^{k+1} = \boldsymbol{Y}^k - \beta G^{k+1}$. -/
@[simp, grind =]
theorem momentumParamStep_zero (β : ℝ) (Y M G : E) :
    momentumParamStep β 0 Y M G = Y - β • G := by
  simp [momentumParamStep]

/-- At stepsize $\beta = 0$, the momentum-SGD parameter update leaves the iterate $Y$ unchanged. -/
@[simp, grind =]
theorem momentumParamStep_zero_left (ρ : ℝ) (Y M G : E) :
    momentumParamStep 0 ρ Y M G = Y := by
  simp [momentumParamStep]

/-- Additivity of `momentumVelStep` with respect to pairs of velocity and direction vectors. -/
theorem momentumVelStep_add (ρ : ℝ) (M₁ M₂ G₁ G₂ : E) :
    momentumVelStep ρ (M₁ + M₂) (G₁ + G₂) =
      momentumVelStep ρ M₁ G₁ + momentumVelStep ρ M₂ G₂ := by
  unfold momentumVelStep
  rw [smul_add, smul_add, add_add_add_comm]

/-- Scalar homogeneity of `momentumVelStep`. -/
theorem momentumVelStep_smul (ρ c : ℝ) (M G : E) :
    momentumVelStep ρ (c • M) (c • G) = c • momentumVelStep ρ M G := by
  unfold momentumVelStep
  rw [smul_add, smul_comm ρ c M, smul_comm (1 - ρ) c G]

/-- Displacement identity $\boldsymbol{Y}^{k+1} - \boldsymbol{Y}^k = -\beta \boldsymbol{M}^{k+1}$
for the momentum-SGD parameter update. -/
theorem momentumParamStep_sub_self (β ρ : ℝ) (Y M G : E) :
    momentumParamStep β ρ Y M G - Y = -(β • momentumVelStep ρ M G) := by
  unfold momentumParamStep
  abel

end MomentumAlgebra

section MomentumNorm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For any momentum parameter $\rho \in [0, 1]$, the velocity norm satisfies the convex
triangle inequality $\|\boldsymbol{M}^{k+1}\| \le \rho \|\boldsymbol{M}^k\| +
(1 - \rho) \|G^{k+1}\|$. -/
theorem norm_momentumVelStep_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (M G : E) :
    ‖momentumVelStep ρ M G‖ ≤ ρ * ‖M‖ + (1 - ρ) * ‖G‖ := by
  unfold momentumVelStep
  have h1 : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ1
  calc
    ‖ρ • M + (1 - ρ) • G‖ ≤ ‖ρ • M‖ + ‖(1 - ρ) • G‖ := norm_add_le _ _
    _ = |ρ| * ‖M‖ + |1 - ρ| * ‖G‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ = ρ * ‖M‖ + (1 - ρ) * ‖G‖ := by rw [abs_of_nonneg hρ0, abs_of_nonneg h1]

/-- If both the previous velocity $\boldsymbol{M}^k$ and current direction $G^{k+1}$ have norm
at most $B$, then for $\rho \in [0, 1]$ the updated velocity $\boldsymbol{M}^{k+1}$ also has norm
at most $B$. -/
theorem norm_momentumVelStep_le_of_le {ρ B : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) {M G : E}
    (hM : ‖M‖ ≤ B) (hG : ‖G‖ ≤ B) :
    ‖momentumVelStep ρ M G‖ ≤ B := by
  have h1 : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ1
  calc
    ‖momentumVelStep ρ M G‖ ≤ ρ * ‖M‖ + (1 - ρ) * ‖G‖ :=
      norm_momentumVelStep_le hρ0 hρ1 M G
    _ ≤ ρ * B + (1 - ρ) * B :=
      add_le_add (mul_le_mul_of_nonneg_left hM hρ0) (mul_le_mul_of_nonneg_left hG h1)
    _ = B := by ring

/-- Upper bound on the single-step parameter displacement
$\|\boldsymbol{Y}^{k+1} - \boldsymbol{Y}^k\|$ under momentum SGD for $\rho \in [0, 1]$. -/
theorem norm_momentumParamStep_sub_le {β ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (Y M G : E) :
    ‖momentumParamStep β ρ Y M G - Y‖ ≤ |β| * (ρ * ‖M‖ + (1 - ρ) * ‖G‖) := by
  rw [momentumParamStep_sub_self, norm_neg, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (norm_momentumVelStep_le hρ0 hρ1 M G) (abs_nonneg β)

end MomentumNorm

section AdamWCompatibility

variable {m n : Type*}

/-- First-moment matrix recursion
$\boldsymbol{m}^{k+1} = \rho_1 \boldsymbol{m}^k + (1 - \rho_1) G^{k+1}$ for adaptive matrix-block
updates. -/
def adamMoment1Step (ρ₁ : ℝ) (m_prev G : Matrix m n ℝ) : Matrix m n ℝ :=
  ρ₁ • m_prev + (1 - ρ₁) • G

theorem adamMoment1Step_def (ρ₁ : ℝ) (m_prev G : Matrix m n ℝ) :
    adamMoment1Step ρ₁ m_prev G = ρ₁ • m_prev + (1 - ρ₁) • G := by rfl

@[simp, grind =]
theorem adamMoment1Step_apply (ρ₁ : ℝ) (m_prev G : Matrix m n ℝ) (i : m) (j : n) :
    adamMoment1Step ρ₁ m_prev G i j = ρ₁ * m_prev i j + (1 - ρ₁) * G i j := by rfl

/-- Second-moment matrix recursion
$\boldsymbol{q}^{k+1} = \rho_2 \boldsymbol{q}^k + (1 - \rho_2) (G^{k+1} \odot G^{k+1})$ for
adaptive matrix-block updates, using Mathlib's `Matrix.hadamard`. -/
def adamMoment2Step (ρ₂ : ℝ) (q_prev G : Matrix m n ℝ) : Matrix m n ℝ :=
  ρ₂ • q_prev + (1 - ρ₂) • Matrix.hadamard G G

theorem adamMoment2Step_def (ρ₂ : ℝ) (q_prev G : Matrix m n ℝ) :
    adamMoment2Step ρ₂ q_prev G = ρ₂ • q_prev + (1 - ρ₂) • Matrix.hadamard G G := by rfl

@[simp, grind =]
theorem adamMoment2Step_apply (ρ₂ : ℝ) (q_prev G : Matrix m n ℝ) (i : m) (j : n) :
    adamMoment2Step ρ₂ q_prev G i j =
      ρ₂ * q_prev i j + (1 - ρ₂) * (G i j * G i j) := by rfl

/-- Bias-corrected first moment $\widehat{\boldsymbol{m}}^{k+1} =
(1 - \rho_1^{k+1})^{-1} \boldsymbol{m}^{k+1}$ at 0-indexed step $k$ (with exponent $k + 1$). -/
def adamBiasCorr1 (ρ₁ : ℝ) (k : ℕ) (m_curr : Matrix m n ℝ) : Matrix m n ℝ :=
  (1 - ρ₁ ^ (k + 1))⁻¹ • m_curr

theorem adamBiasCorr1_def (ρ₁ : ℝ) (k : ℕ) (m_curr : Matrix m n ℝ) :
    adamBiasCorr1 ρ₁ k m_curr = (1 - ρ₁ ^ (k + 1))⁻¹ • m_curr := by rfl

@[simp, grind =]
theorem adamBiasCorr1_apply (ρ₁ : ℝ) (k : ℕ) (m_curr : Matrix m n ℝ) (i : m) (j : n) :
    adamBiasCorr1 ρ₁ k m_curr i j = (1 - ρ₁ ^ (k + 1))⁻¹ * m_curr i j := by rfl

/-- Bias-corrected second moment $\widehat{\boldsymbol{q}}^{k+1} =
(1 - \rho_2^{k+1})^{-1} \boldsymbol{q}^{k+1}$ at 0-indexed step $k$ (with exponent $k + 1$). -/
def adamBiasCorr2 (ρ₂ : ℝ) (k : ℕ) (q_curr : Matrix m n ℝ) : Matrix m n ℝ :=
  (1 - ρ₂ ^ (k + 1))⁻¹ • q_curr

theorem adamBiasCorr2_def (ρ₂ : ℝ) (k : ℕ) (q_curr : Matrix m n ℝ) :
    adamBiasCorr2 ρ₂ k q_curr = (1 - ρ₂ ^ (k + 1))⁻¹ • q_curr := by rfl

@[simp, grind =]
theorem adamBiasCorr2_apply (ρ₂ : ℝ) (k : ℕ) (q_curr : Matrix m n ℝ) (i : m) (j : n) :
    adamBiasCorr2 ρ₂ k q_curr i j = (1 - ρ₂ ^ (k + 1))⁻¹ * q_curr i j := by rfl

/-- Decoupled weight-decay AdamW matrix-block update
$\boldsymbol{Y}^{k+1} = (1 - \beta \lambda_{\mathrm{wd}}) \boldsymbol{Y}^k -
\beta \frac{\widehat{\boldsymbol{m}}^{k+1}}{\sqrt{\widehat{\boldsymbol{q}}^{k+1}} +
\epsilon_{\mathrm{A}}}$, evaluated elementwise on each matrix block. -/
def adamWBlockStep (β wd ε_A : ℝ) (Y m_hat q_hat : Matrix m n ℝ) : Matrix m n ℝ :=
  fun i j ↦ (1 - β * wd) * Y i j - β * (m_hat i j / (Real.sqrt (q_hat i j) + ε_A))

theorem adamWBlockStep_def (β wd ε_A : ℝ) (Y m_hat q_hat : Matrix m n ℝ) :
    adamWBlockStep β wd ε_A Y m_hat q_hat =
      fun i j ↦ (1 - β * wd) * Y i j - β * (m_hat i j / (Real.sqrt (q_hat i j) + ε_A)) := by
  rfl

@[simp, grind =]
theorem adamWBlockStep_apply (β wd ε_A : ℝ) (Y m_hat q_hat : Matrix m n ℝ)
    (i : m) (j : n) :
    adamWBlockStep β wd ε_A Y m_hat q_hat i j =
      (1 - β * wd) * Y i j - β * (m_hat i j / (Real.sqrt (q_hat i j) + ε_A)) := by rfl

/-- At stepsize $\beta = 0$, the AdamW matrix-block update leaves the block $Y$ unchanged. -/
@[simp, grind =]
theorem adamWBlockStep_zero_left (wd ε_A : ℝ) (Y m_hat q_hat : Matrix m n ℝ) :
    adamWBlockStep 0 wd ε_A Y m_hat q_hat = Y := by
  ext i j
  simp [adamWBlockStep]

/-- For $\rho_2 \in [0, 1]$, the second-moment update `adamMoment2Step` preserves entrywise
nonnegativity of the second-moment matrix. -/
theorem adamMoment2Step_nonneg {ρ₂ : ℝ} (hρ0 : 0 ≤ ρ₂) (hρ1 : ρ₂ ≤ 1)
    {q_prev : Matrix m n ℝ} (G : Matrix m n ℝ) {i : m} {j : n}
    (hq : 0 ≤ q_prev i j) :
    0 ≤ adamMoment2Step ρ₂ q_prev G i j := by
  rw [adamMoment2Step_apply]
  exact add_nonneg (mul_nonneg hρ0 hq)
    (mul_nonneg (sub_nonneg.mpr hρ1) (mul_self_nonneg (G i j)))

private lemma one_sub_pow_succ_pos {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (k : ℕ) :
    0 < 1 - ρ ^ (k + 1) := by
  have hpow : ρ ^ (k + 1) < 1 := pow_lt_one₀ hρ0 hρ1 (Nat.succ_ne_zero k)
  linarith

/-- For $\rho_2 \in [0, 1)$ and any step $k$, the bias correction `adamBiasCorr2` preserves
entrywise nonnegativity of the second-moment matrix. -/
theorem adamBiasCorr2_nonneg {ρ₂ : ℝ} (hρ0 : 0 ≤ ρ₂) (hρ1 : ρ₂ < 1) (k : ℕ)
    {q_curr : Matrix m n ℝ} {i : m} {j : n} (hq : 0 ≤ q_curr i j) :
    0 ≤ adamBiasCorr2 ρ₂ k q_curr i j := by
  rw [adamBiasCorr2_apply]
  have hden : 0 < 1 - ρ₂ ^ (k + 1) := one_sub_pow_succ_pos hρ0 hρ1 k
  exact mul_nonneg (inv_nonneg.mpr (le_of_lt hden)) hq

/-- One full step of `adamMoment2Step` followed by `adamBiasCorr2` produces a nonnegative
bias-corrected second moment $\widehat{q}_{i,j}^{k+1} \ge 0$ whenever $q_{i,j}^k \ge 0$ and
$\rho_2 \in [0, 1)$. -/
theorem adamBiasCorr2_adamMoment2Step_nonneg {ρ₂ : ℝ} (hρ0 : 0 ≤ ρ₂) (hρ1 : ρ₂ < 1)
    (k : ℕ) {q_prev : Matrix m n ℝ} (G : Matrix m n ℝ) {i : m} {j : n}
    (hq : 0 ≤ q_prev i j) :
    0 ≤ adamBiasCorr2 ρ₂ k (adamMoment2Step ρ₂ q_prev G) i j :=
  adamBiasCorr2_nonneg hρ0 hρ1 k (adamMoment2Step_nonneg hρ0 (le_of_lt hρ1) G hq)

/-- For any $\epsilon_{\mathrm{A}} > 0$ and any second-moment matrix $\widehat{q}$, the AdamW
entrywise denominator $\sqrt{\widehat{q}_{i,j}} + \epsilon_{\mathrm{A}}$ is strictly positive
(and hence nonzero). -/
theorem adamWBlockStep_denom_pos {ε_A : ℝ} (hε : 0 < ε_A) (q_hat : Matrix m n ℝ)
    (i : m) (j : n) :
    0 < Real.sqrt (q_hat i j) + ε_A :=
  add_pos_of_nonneg_of_pos (Real.sqrt_nonneg (q_hat i j)) hε

/-- Cauchy-Schwarz / Jensen invariance for equal moment parameters $\rho_1 = \rho_2 = \rho \in
[0, 1]$: if $(m_{i,j}^k)^2 \le q_{i,j}^k$, then
$(m_{i,j}^{k+1})^2 \le q_{i,j}^{k+1}$. -/
theorem adamMoment1Step_sq_le_adamMoment2Step {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    {m_prev q_prev : Matrix m n ℝ} (G : Matrix m n ℝ) {i : m} {j : n}
    (hprev : (m_prev i j) ^ 2 ≤ q_prev i j) :
    (adamMoment1Step ρ m_prev G i j) ^ 2 ≤ adamMoment2Step ρ q_prev G i j := by
  rw [adamMoment1Step_apply, adamMoment2Step_apply]
  have h1 : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ1
  have hcs :
      0 ≤ ρ * (1 - ρ) * (m_prev i j - G i j) ^ 2 :=
    mul_nonneg (mul_nonneg hρ0 h1) (sq_nonneg _)
  have hid :
      ρ * (m_prev i j) ^ 2 + (1 - ρ) * (G i j * G i j) -
          (ρ * m_prev i j + (1 - ρ) * G i j) ^ 2 =
        ρ * (1 - ρ) * (m_prev i j - G i j) ^ 2 := by ring
  have hmono :
      ρ * (m_prev i j) ^ 2 ≤ ρ * q_prev i j :=
    mul_le_mul_of_nonneg_left hprev hρ0
  linarith

/-- Bias-corrected Cauchy-Schwarz recursion for equal moment parameters $\rho_1 = \rho_2 = \rho
\in [0, 1]$: if $q_{i,j}^k \ge 0$ and $(m_{i,j}^k)^2 \le (1 - \rho^k) q_{i,j}^k$, then after
one step $(m_{i,j}^{k+1})^2 \le (1 - \rho^{k+1}) q_{i,j}^{k+1}$. -/
theorem adamMoment1Step_sq_le_one_sub_pow_mul_adamMoment2Step {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (k : ℕ)
    {m_prev q_prev : Matrix m n ℝ} (G : Matrix m n ℝ) {i : m} {j : n}
    (hq : 0 ≤ q_prev i j)
    (hprev : (m_prev i j) ^ 2 ≤ (1 - ρ ^ k) * q_prev i j) :
    (adamMoment1Step ρ m_prev G i j) ^ 2 ≤
      (1 - ρ ^ (k + 1)) * adamMoment2Step ρ q_prev G i j := by
  have hpow_succ : ρ ^ (k + 1) = ρ * ρ ^ k := pow_succ' ρ k
  rw [adamMoment1Step_apply, adamMoment2Step_apply, hpow_succ]
  have h1 : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ1
  have hcs :
      0 ≤ ρ * (1 - ρ) * (m_prev i j - (1 - ρ ^ k) * G i j) ^ 2 :=
    mul_nonneg (mul_nonneg hρ0 h1) (sq_nonneg _)
  have hid :
      (1 - ρ * ρ ^ k) * (ρ * (m_prev i j) ^ 2 + (1 - ρ) * (1 - ρ ^ k) * (G i j * G i j)) -
          (1 - ρ ^ k) * (ρ * m_prev i j + (1 - ρ) * G i j) ^ 2 =
        ρ * (1 - ρ) * (m_prev i j - (1 - ρ ^ k) * G i j) ^ 2 := by ring
  have hpow_le : ρ ^ k ≤ 1 := pow_le_one₀ hρ0 hρ1
  have hSk : 0 ≤ 1 - ρ ^ k := sub_nonneg.mpr hpow_le
  have hSk1 : 0 ≤ 1 - ρ * ρ ^ k := by
    have hmul : ρ * ρ ^ k ≤ 1 * 1 := mul_le_mul hρ1 hpow_le (pow_nonneg hρ0 k) zero_le_one
    linarith
  have hle1 :
      (1 - ρ ^ k) * (ρ * m_prev i j + (1 - ρ) * G i j) ^ 2 ≤
        (1 - ρ * ρ ^ k) *
          (ρ * (m_prev i j) ^ 2 + (1 - ρ) * (1 - ρ ^ k) * (G i j * G i j)) := by
    linarith
  have hle2 :
      ρ * (m_prev i j) ^ 2 + (1 - ρ) * (1 - ρ ^ k) * (G i j * G i j) ≤
        (1 - ρ ^ k) * (ρ * q_prev i j + (1 - ρ) * (G i j * G i j)) := by
    have hρprev : ρ * (m_prev i j) ^ 2 ≤ ρ * ((1 - ρ ^ k) * q_prev i j) :=
      mul_le_mul_of_nonneg_left hprev hρ0
    linarith
  by_cases hSk_zero : 1 - ρ ^ k = 0
  · have hm_zero : m_prev i j = 0 := by
      have hsq0 : (m_prev i j) ^ 2 ≤ 0 := by
        calc
          (m_prev i j) ^ 2 ≤ (1 - ρ ^ k) * q_prev i j := hprev
          _ = 0 := by rw [hSk_zero, zero_mul]
      exact sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))
    have hρk : ρ ^ k = 1 := by linarith
    rw [hm_zero, hρk]
    have hdiff :
        (1 - ρ * 1) * (ρ * q_prev i j + (1 - ρ) * (G i j * G i j)) -
            (ρ * 0 + (1 - ρ) * G i j) ^ 2 =
          (1 - ρ) * ρ * q_prev i j := by ring
    have hnonneg : 0 ≤ (1 - ρ) * ρ * q_prev i j :=
      mul_nonneg (mul_nonneg h1 hρ0) hq
    linarith
  · have hSk_pos : 0 < 1 - ρ ^ k := lt_of_le_of_ne hSk (Ne.symm hSk_zero)
    have hle3 :
        (1 - ρ ^ k) * (ρ * m_prev i j + (1 - ρ) * G i j) ^ 2 ≤
          (1 - ρ ^ k) *
            ((1 - ρ * ρ ^ k) * (ρ * q_prev i j + (1 - ρ) * (G i j * G i j))) := by
      calc
        (1 - ρ ^ k) * (ρ * m_prev i j + (1 - ρ) * G i j) ^ 2
            ≤ (1 - ρ * ρ ^ k) *
                (ρ * (m_prev i j) ^ 2 + (1 - ρ) * (1 - ρ ^ k) * (G i j * G i j)) := hle1
        _ ≤ (1 - ρ * ρ ^ k) *
              ((1 - ρ ^ k) * (ρ * q_prev i j + (1 - ρ) * (G i j * G i j))) :=
          mul_le_mul_of_nonneg_left hle2 hSk1
        _ = (1 - ρ ^ k) *
              ((1 - ρ * ρ ^ k) * (ρ * q_prev i j + (1 - ρ) * (G i j * G i j))) := by ring
    exact le_of_mul_le_mul_left hle3 hSk_pos

/-- When $(m_{i,j}^{k+1})^2 \le (1 - \rho^{k+1}) q_{i,j}^{k+1}$ and $\rho \in [0, 1)$, the
bias-corrected moments satisfy $(\widehat{m}_{i,j}^{k+1})^2 \le \widehat{q}_{i,j}^{k+1}$. -/
theorem adamBiasCorr1_sq_le_adamBiasCorr2 {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (k : ℕ)
    {m_curr q_curr : Matrix m n ℝ} {i : m} {j : n}
    (hcurr : (m_curr i j) ^ 2 ≤ (1 - ρ ^ (k + 1)) * q_curr i j) :
    (adamBiasCorr1 ρ k m_curr i j) ^ 2 ≤ adamBiasCorr2 ρ k q_curr i j := by
  rw [adamBiasCorr1_apply, adamBiasCorr2_apply]
  have hden : 0 < 1 - ρ ^ (k + 1) := one_sub_pow_succ_pos hρ0 hρ1 k
  have hinv2 : 0 ≤ ((1 - ρ ^ (k + 1))⁻¹) ^ 2 := sq_nonneg _
  calc
    ((1 - ρ ^ (k + 1))⁻¹ * m_curr i j) ^ 2
        = ((1 - ρ ^ (k + 1))⁻¹) ^ 2 * (m_curr i j) ^ 2 := by ring
    _ ≤ ((1 - ρ ^ (k + 1))⁻¹) ^ 2 * ((1 - ρ ^ (k + 1)) * q_curr i j) :=
      mul_le_mul_of_nonneg_left hcurr hinv2
    _ = (1 - ρ ^ (k + 1))⁻¹ *
          ((1 - ρ ^ (k + 1))⁻¹ * (1 - ρ ^ (k + 1))) * q_curr i j := by ring
    _ = (1 - ρ ^ (k + 1))⁻¹ * 1 * q_curr i j := by
      rw [inv_mul_cancel₀ (ne_of_gt hden)]
    _ = (1 - ρ ^ (k + 1))⁻¹ * q_curr i j := by ring

/-- When $(\widehat{m}_{i,j})^2 \le \widehat{q}_{i,j}$ and $\epsilon_{\mathrm{A}} > 0$, the
normalized AdamW gradient step ratio satisfies
$|\widehat{m}_{i,j} / (\sqrt{\widehat{q}_{i,j}} + \epsilon_{\mathrm{A}})| \le 1$, so the
decoupled weight-decay AdamW update changes entry $(i, j)$ by at most $|\beta|$ after weight
decay. -/
theorem abs_adamW_ratio_le_one {ε_A : ℝ} (hε : 0 < ε_A)
    {m_hat q_hat : Matrix m n ℝ} {i : m} {j : n}
    (hcs : (m_hat i j) ^ 2 ≤ q_hat i j) :
    |m_hat i j / (Real.sqrt (q_hat i j) + ε_A)| ≤ 1 := by
  have hden : 0 < Real.sqrt (q_hat i j) + ε_A := adamWBlockStep_denom_pos hε q_hat i j
  rw [abs_div, abs_of_pos hden, div_le_one hden]
  have habs : |m_hat i j| ≤ Real.sqrt (q_hat i j) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hcs
  linarith

end AdamWCompatibility

end Papers.arxiv_2605_10288

end
