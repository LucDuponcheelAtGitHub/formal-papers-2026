module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Binh Nguyen, Nam T. Nguyen, Truong X.
   Nghiem, "Structure- and Stability-Preserving Learning of Port-Hamiltonian Systems",
   arXiv:2604.13297 (v1), https://arxiv.org/abs/2604.13297. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_13297.NeuralHamiltonian

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Smooth Neural Network, Region of Attraction Threshold $\beta$, and Critical-Point Uniqueness

Helper module for Section IV (`4-Analysis.tex`) of `arXiv:2604.13297v1`, re-exported by
`Papers.arxiv_2604_13297.StabilityAnalysis`:

1. `SmoothMLP`, `SmoothMLP.evalScalar`, `SmoothMLP.IsC1`, `SmoothMLP.HasPositiveOutput`.
2. `supNorm`, `roaBeta`, `roaRegion`, `tendsto_roaBeta_atTop`, `exists_closedBall_subset_roaRegion`,
   `mem_interior_roaRegion`, `roaRegion_subset_ball`, `isOpen_roaRegion`.
3. `supNorm_gradient_mul_smoothStep_lt_of_mem_roaRegion`,
   `gradient_neuralHamiltonian_ne_zero_of_mem_roaRegion`,
   `gradient_neuralHamiltonian_eq_zero_iff_on_roaRegion`.
-/

public section

namespace Papers.arxiv_2604_13297

open Matrix Filter Topology Set
open scoped RealInnerProductSpace Gradient

noncomputable section

/-! ### 1. $L$-Layer Fully Connected Smooth Neural Network -/

section SmoothMLP

/-- An $L$-layer fully connected neural network architecture
$\mathbf{NN}_H(\mathbf{x}) = f_L(W_L(\dots f_1(W_1 \mathbf{x} + b_1)\dots) + b_L)$ from Section IV
(`4-Analysis.tex`, lines 38--40), indexed by input dimension $m$ and output dimension $k$. -/
inductive SmoothMLP : ℕ → ℕ → Type
  | single {m k : ℕ} (W : Matrix (Fin k) (Fin m) ℝ) (b : Fin k → ℝ)
      (f : ℝ → ℝ) : SmoothMLP m k
  | cons {m h k : ℕ} (W : Matrix (Fin h) (Fin m) ℝ) (b : Fin h → ℝ)
      (f : ℝ → ℝ) (rest : SmoothMLP h k) : SmoothMLP m k

/-- Layer-by-layer forward evaluation of a `SmoothMLP`. -/
@[expose]
def SmoothMLP.eval : {m k : ℕ} → SmoothMLP m k → (Fin m → ℝ) → (Fin k → ℝ)
  | _, _, .single W b f, x => fun i ↦ f ((W *ᵥ x + b) i)
  | _, _, .cons W b f rest, x => rest.eval (fun i ↦ f ((W *ᵥ x + b) i))

/-- Scalar evaluation of a single-output `SmoothMLP n 1` on `EuclideanSpace ℝ (Fin n)`. -/
@[expose]
def SmoothMLP.evalScalar {n : ℕ} (net : SmoothMLP n 1) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  net.eval x.ofLp 0

theorem SmoothMLP.eval_single {m k : ℕ} (W : Matrix (Fin k) (Fin m) ℝ) (b : Fin k → ℝ)
    (f : ℝ → ℝ) (x : Fin m → ℝ) (i : Fin k) :
    (SmoothMLP.single W b f).eval x i = f ((W *ᵥ x + b) i) :=
  rfl

theorem SmoothMLP.eval_cons {m h k : ℕ} (W : Matrix (Fin h) (Fin m) ℝ) (b : Fin h → ℝ)
    (f : ℝ → ℝ) (rest : SmoothMLP h k) (x : Fin m → ℝ) :
    (SmoothMLP.cons W b f rest).eval x = rest.eval (fun i ↦ f ((W *ᵥ x + b) i)) :=
  rfl

theorem SmoothMLP.evalScalar_eq {n : ℕ} (net : SmoothMLP n 1) (x : EuclideanSpace ℝ (Fin n)) :
    net.evalScalar x = net.eval x.ofLp 0 :=
  rfl

/-- Predicate stating that every layer activation function $f_i$ of a `SmoothMLP` is $C^1$
(`ContDiff ℝ 1`). -/
@[expose]
def SmoothMLP.IsC1 : {m k : ℕ} → SmoothMLP m k → Prop
  | _, _, .single _ _ f => ContDiff ℝ 1 f
  | _, _, .cons _ _ f rest => ContDiff ℝ 1 f ∧ rest.IsC1

/-- Predicate stating that the final output layer activation $f_L$ of a `SmoothMLP` is strictly
positive everywhere ($f_L(z) > 0$ for all $z \in \mathbb{R}$). -/
@[expose]
def SmoothMLP.HasPositiveOutput : {m k : ℕ} → SmoothMLP m k → Prop
  | _, _, .single _ _ f => ∀ z : ℝ, 0 < f z
  | _, _, .cons _ _ _ rest => rest.HasPositiveOutput

private theorem contDiff_singleLayer {m k : ℕ} (W : Matrix (Fin k) (Fin m) ℝ) (b : Fin k → ℝ)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    ContDiff ℝ 1 (fun (x : Fin m → ℝ) (i : Fin k) ↦ f ((W *ᵥ x + b) i)) := by
  rw [contDiff_pi]
  intro i
  have hlin : ContDiff ℝ 1 (fun x : Fin m → ℝ ↦ (W *ᵥ x + b) i) := by
    change ContDiff ℝ 1 (fun x : Fin m → ℝ ↦ (∑ j : Fin m, W i j * x j) + b i)
    refine (ContDiff.sum fun j _ ↦ ?_).add contDiff_const
    exact contDiff_const.mul (contDiff_apply ℝ (fun _ ↦ ℝ) j)
  exact hf.comp hlin

/-- If every layer activation of `net : SmoothMLP m k` is $C^1$, then `net.eval` is $C^1$. -/
theorem SmoothMLP.contDiff_eval {m k : ℕ} {net : SmoothMLP m k} (h : net.IsC1) :
    ContDiff ℝ 1 net.eval := by
  induction net with
  | single W b f =>
    exact contDiff_singleLayer W b h
  | cons W b f rest ih =>
    exact (ih h.2).comp (contDiff_singleLayer W b h.1)

/-- If every layer activation of `net : SmoothMLP n 1` is $C^1$, then its scalar network evaluation
$\mathbf{NN}_H : \mathbb{R}^n \to \mathbb{R}$ is $C^1$. -/
theorem SmoothMLP.contDiff_evalScalar {n : ℕ} {net : SmoothMLP n 1} (h : net.IsC1) :
    ContDiff ℝ 1 net.evalScalar := by
  have hofLp : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp) :=
    contDiff_pi.mpr fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have happly : ContDiff ℝ 1 (fun y : Fin 1 → ℝ ↦ y 0) :=
    contDiff_apply ℝ (fun _ ↦ ℝ) (0 : Fin 1)
  exact happly.comp ((net.contDiff_eval h).comp hofLp)

/-- If `net : SmoothMLP m k` has a strictly positive output activation $f_L > 0$, then every output
component of `net.eval` is strictly positive. -/
theorem SmoothMLP.eval_pos {m k : ℕ} {net : SmoothMLP m k} (h : net.HasPositiveOutput)
    (x : Fin m → ℝ) (i : Fin k) :
    0 < net.eval x i := by
  induction net with
  | single W b f =>
    exact h ((W *ᵥ x + b) i)
  | cons W b f rest ih =>
    exact ih h (fun j ↦ f ((W *ᵥ x + b) j)) i

/-- If `net : SmoothMLP n 1` has a strictly positive output activation $f_L > 0$, then the scalar
neural network satisfies $\mathbf{NN}_H(\mathbf{x}) > 0$ for all $\mathbf{x} \in \mathbb{R}^n$. -/
theorem SmoothMLP.evalScalar_pos {n : ℕ} {net : SmoothMLP n 1} (h : net.HasPositiveOutput)
    (x : EuclideanSpace ℝ (Fin n)) :
    0 < net.evalScalar x :=
  net.eval_pos h x.ofLp 0

end SmoothMLP

/-! ### 2. Supremum Norm, Threshold $\beta(\Delta\mathbf{x})$, and Region $\mathcal{R}$ -/

section RegionOfAttractionBound

variable {n : Type*} [Fintype n]

/-- The $\ell_\infty$ (supremum) norm $\|\mathbf{v}\|_\infty = \max_i |v_i|$ of a Euclidean vector
$\mathbf{v} \in \mathbb{R}^n$. -/
@[expose]
def supNorm (v : EuclideanSpace ℝ n) : ℝ :=
  ‖v.ofLp‖

theorem supNorm_def (v : EuclideanSpace ℝ n) :
    supNorm v = ‖v.ofLp‖ :=
  rfl

theorem supNorm_nonneg (v : EuclideanSpace ℝ n) :
    0 ≤ supNorm v :=
  norm_nonneg v.ofLp

@[simp]
theorem supNorm_zero :
    supNorm (0 : EuclideanSpace ℝ n) = 0 :=
  norm_zero

@[simp]
theorem supNorm_neg (v : EuclideanSpace ℝ n) :
    supNorm (-v) = supNorm v :=
  norm_neg v.ofLp

theorem supNorm_smul (a : ℝ) (v : EuclideanSpace ℝ n) :
    supNorm (a • v) = |a| * supNorm v := by
  simpa [supNorm, Real.norm_eq_abs] using norm_smul a v.ofLp

theorem supNorm_eq_zero_iff {v : EuclideanSpace ℝ n} :
    supNorm v = 0 ↔ v = 0 := by
  rw [supNorm, norm_eq_zero]
  exact ⟨fun h ↦ (WithLp.equiv 2 (n → ℝ)).injective h, fun h ↦ by simp [h]⟩

theorem supNorm_pos_iff {v : EuclideanSpace ℝ n} :
    0 < supNorm v ↔ v ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (supNorm_nonneg v), ne_comm, Ne, supNorm_eq_zero_iff]

theorem abs_apply_le_supNorm (v : EuclideanSpace ℝ n) (i : n) :
    |v i| ≤ supNorm v := by
  simpa [supNorm, Real.norm_eq_abs] using norm_le_pi_norm v.ofLp i

theorem exists_abs_apply_eq_supNorm [Nonempty n] (v : EuclideanSpace ℝ n) :
    ∃ i : n, |v i| = supNorm v := by
  obtain ⟨i, _, hi⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun j : n ↦ ‖v.ofLp j‖₊)
  refine ⟨i, ?_⟩
  rw [supNorm, Pi.norm_def, hi, coe_nnNorm, Real.norm_eq_abs]

/-- Lower norm-equivalence bound $\|\mathbf{v}\|_\infty \le \|\mathbf{v}\|_2$. -/
theorem supNorm_le_norm (v : EuclideanSpace ℝ n) :
    supNorm v ≤ ‖v‖ := by
  rw [supNorm, pi_norm_le_iff_of_nonneg (norm_nonneg v)]
  intro i
  exact PiLp.norm_apply_le v i

/-- Upper norm-equivalence bound $\|\mathbf{v}\|_2 \le \sqrt{n}\,\|\mathbf{v}\|_\infty$. -/
theorem norm_le_sqrt_card_mul_supNorm (v : EuclideanSpace ℝ n) :
    ‖v‖ ≤ Real.sqrt (Fintype.card n) * supNorm v := by
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq (supNorm_nonneg v),
    ← Real.sqrt_mul (Nat.cast_nonneg (Fintype.card n))]
  refine Real.sqrt_le_sqrt ?_
  calc
    ∑ i : n, ‖v i‖ ^ 2 ≤ ∑ _i : n, supNorm v ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg (v i)) (abs_apply_le_supNorm v i) 2
    _ = (Fintype.card n : ℝ) * supNorm v ^ 2 := by
      simp

theorem continuous_supNorm :
    Continuous (supNorm : EuclideanSpace ℝ n → ℝ) := by
  have hofLp : Continuous (fun v : EuclideanSpace ℝ n ↦ v.ofLp) :=
    continuous_pi fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  exact continuous_norm.comp hofLp

/-- The gradient bound function
$$
\beta(\Delta\mathbf{x}) = \frac{c_L \, h'(\sigma(\|\Delta\mathbf{x}\|_2)) \,
  \|\Delta\mathbf{x}\|_\infty}{h(\sigma(\|\Delta\mathbf{x}\|_2))
  \sqrt{\|\Delta\mathbf{x}\|_2^2 + \delta^2}}
$$
from Section IV (`4-Analysis.tex`, line 47). -/
@[expose]
def roaBeta (c_L : ℝ) (d : ℕ) (b δ : ℝ) (dx : EuclideanSpace ℝ n) : ℝ :=
  let σ := smoothDist δ ‖dx‖
  let σ_b := smoothDist δ b
  c_L * deriv (smoothStep d σ_b) σ * supNorm dx /
    (smoothStep d σ_b σ * Real.sqrt (‖dx‖ ^ 2 + δ ^ 2))

theorem roaBeta_def (c_L : ℝ) (d : ℕ) (b δ : ℝ) (dx : EuclideanSpace ℝ n) :
    roaBeta c_L d b δ dx =
      c_L * deriv (smoothStep d (smoothDist δ b)) (smoothDist δ ‖dx‖) * supNorm dx /
        (smoothStep d (smoothDist δ b) (smoothDist δ ‖dx‖) *
          Real.sqrt (‖dx‖ ^ 2 + δ ^ 2)) :=
  rfl

/-- The region $\mathcal{R} \subseteq \Omega_b = \mathcal{B}(\mathbf{x}_{\mathrm{eq}}, b)$ from
Equation (18) (`4-Analysis.tex`, lines 43--48). Since $\beta(\Delta\mathbf{x}) \to
+\infty$ as $\Delta\mathbf{x} \to \mathbf{0}$, $\mathbf{x}_{\mathrm{eq}}$ is explicitly included in
$\mathcal{R}$. -/
@[expose]
def roaRegion (nnH : EuclideanSpace ℝ n → ℝ) (c_L : ℝ) (d : ℕ) (b δ : ℝ)
    (x_eq : EuclideanSpace ℝ n) : Set (EuclideanSpace ℝ n) :=
  {x ∈ Metric.closedBall x_eq b |
    x = x_eq ∨ supNorm (∇ nnH x) < roaBeta c_L d b δ (x - x_eq)}

/-- For $c_L > 0$, $d \ge 1$, $b > 0$, $\delta > 0$, and $0 < \|\Delta\mathbf{x}\|_2 < b$, the
threshold $\beta(\Delta\mathbf{x})$ is strictly positive (`4-Analysis.tex`, line 48). -/
theorem roaBeta_pos {c_L : ℝ} (hc : 0 < c_L) {d : ℕ} (hd : 1 ≤ d) {b δ : ℝ}
    (hb : 0 < b) (hδ : 0 < δ) {dx : EuclideanSpace ℝ n} (hdx : dx ≠ 0) (hlt : ‖dx‖ < b) :
    0 < roaBeta c_L d b δ dx := by
  have hσb : 0 < smoothDist δ b := smoothDist_pos hδ hb.ne'
  have hσ : 0 < smoothDist δ ‖dx‖ := smoothDist_pos hδ (norm_ne_zero_iff.mpr hdx)
  have hσ_lt : smoothDist δ ‖dx‖ < smoothDist δ b :=
    (smoothDist_lt_iff hδ (norm_nonneg dx) hb.le).mpr hlt
  have hderiv : 0 < deriv (smoothStep d (smoothDist δ b)) (smoothDist δ ‖dx‖) :=
    deriv_smoothStep_pos hd hσb hσ hσ_lt
  have hstep : 0 < smoothStep d (smoothDist δ b) (smoothDist δ ‖dx‖) :=
    smoothStep_pos_of_pos d hσb hσ
  have hsup : 0 < supNorm dx := supNorm_pos_iff.mpr hdx
  have hsqrt : 0 < Real.sqrt (‖dx‖ ^ 2 + δ ^ 2) :=
    Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hδ))
  rw [roaBeta_def]
  exact div_pos (mul_pos (mul_pos hc hderiv) hsup) (mul_pos hstep hsqrt)

/-- Using $h'(\sigma) / h(\sigma) = g(\sigma) / \sigma$ (Equation (12)), $\beta(\Delta\mathbf{x})$
rewrites on $0 < \|\Delta\mathbf{x}\|_2 < b$ as
$$
\beta(\Delta\mathbf{x}) = \frac{c_L \, g(\sigma(\|\Delta\mathbf{x}\|_2)) \,
  \|\Delta\mathbf{x}\|_\infty}{\sigma(\|\Delta\mathbf{x}\|_2)
  \sqrt{\|\Delta\mathbf{x}\|_2^2 + \delta^2}}.
$$ -/
theorem roaBeta_eq_stepRatio (c_L : ℝ) {d : ℕ} (hd : 1 ≤ d) {b δ : ℝ} (hb : 0 < b)
    (hδ : 0 < δ) {dx : EuclideanSpace ℝ n} (h0 : 0 < ‖dx‖) (hlt : ‖dx‖ < b) :
    roaBeta c_L d b δ dx =
      c_L * stepRatio d (smoothDist δ b) (smoothDist δ ‖dx‖) * supNorm dx /
        (smoothDist δ ‖dx‖ * Real.sqrt (‖dx‖ ^ 2 + δ ^ 2)) := by
  have hσb : 0 < smoothDist δ b := smoothDist_pos hδ hb.ne'
  have hσ : 0 < smoothDist δ ‖dx‖ := smoothDist_pos hδ h0.ne'
  have hσ_lt : smoothDist δ ‖dx‖ < smoothDist δ b :=
    (smoothDist_lt_iff hδ h0.le hb.le).mpr hlt
  have hstep_ne : smoothStep d (smoothDist δ b) (smoothDist δ ‖dx‖) ≠ 0 :=
    (smoothStep_pos_of_pos d hσb hσ).ne'
  rw [roaBeta_def, deriv_smoothStep_eq_stepRatio_mul hd hσb hσ hσ_lt]
  field_simp [hstep_ne, hσ.ne']

/-- Conjugate identity for $z / \sigma_\delta(z)$ when $z \neq 0$:
$\frac{z}{\sqrt{z^2 + \delta^2} - \delta} = \frac{\sqrt{z^2 + \delta^2} + \delta}{z}$. -/
theorem div_smoothDist_eq {δ : ℝ} (hδ : 0 < δ) {z : ℝ} (hz : z ≠ 0) :
    z / smoothDist δ z = (Real.sqrt (z ^ 2 + δ ^ 2) + δ) / z := by
  have hσ_ne : smoothDist δ z ≠ 0 := (smoothDist_pos hδ hz).ne'
  rw [div_eq_div_iff hσ_ne hz]
  linear_combination -(smoothDist_mul_add_eq_sq hδ.le z)

/-- Limit $\lim_{z \to 0^+} \frac{z}{\sigma_\delta(z)} = +\infty$ (`4-Analysis.tex`, lines 61--62).
-/
theorem tendsto_div_smoothDist_atTop {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun z : ℝ ↦ z / smoothDist δ z) (𝓝[>] 0) atTop := by
  have hinv : Tendsto (fun z : ℝ ↦ δ * z⁻¹) (𝓝[>] 0) atTop :=
    Tendsto.const_mul_atTop hδ tendsto_inv_nhdsGT_zero
  refine tendsto_atTop_mono' (𝓝[>] 0) ?_ hinv
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [mem_Ioi] at hz
  rw [div_smoothDist_eq hδ hz.ne', ← div_eq_mul_inv]
  refine div_le_div_of_nonneg_right ?_ hz.le
  linarith [Real.sqrt_nonneg (z ^ 2 + δ ^ 2)]

/-- Limit $\lim_{\mathbf{x} \to \mathbf{x}_{\mathrm{eq}}}
\beta(\mathbf{x} - \mathbf{x}_{\mathrm{eq}}) = +\infty$ (`4-Analysis.tex`, lines 54--63). -/
theorem tendsto_roaBeta_atTop [Nonempty n] {c_L : ℝ} (hc : 0 < c_L) {d : ℕ} (hd : 1 ≤ d)
    {b δ : ℝ} (hb : 0 < b) (hδ : 0 < δ) (x_eq : EuclideanSpace ℝ n) :
    Tendsto (fun x : EuclideanSpace ℝ n ↦ roaBeta c_L d b δ (x - x_eq)) (𝓝[≠] x_eq) atTop := by
  let σ_b := smoothDist δ b
  have hσb : 0 < σ_b := smoothDist_pos hδ hb.ne'
  have hcard_pos : 0 < Real.sqrt (Fintype.card n) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  let A : EuclideanSpace ℝ n → ℝ := fun x ↦
    c_L * stepRatio d σ_b (smoothDist δ ‖x - x_eq‖) /
      (Real.sqrt (Fintype.card n) * Real.sqrt (‖x - x_eq‖ ^ 2 + δ ^ 2))
  let A₀ : ℝ := c_L * (d + 1 : ℝ) / (Real.sqrt (Fintype.card n) * δ)
  have hA₀_pos : 0 < A₀ := by
    dsimp [A₀]
    positivity
  have hc_norm : Continuous fun x : EuclideanSpace ℝ n ↦ ‖x - x_eq‖ :=
    (continuous_id.sub continuous_const).norm
  have hnorm : Tendsto (fun x : EuclideanSpace ℝ n ↦ ‖x - x_eq‖) (𝓝 x_eq) (𝓝 0) := by
    simpa using hc_norm.tendsto x_eq
  have hA_tendsto : Tendsto A (𝓝 x_eq) (𝓝 A₀) := by
    have hσ_tendsto :
        Tendsto (fun x : EuclideanSpace ℝ n ↦ smoothDist δ ‖x - x_eq‖) (𝓝 x_eq) (𝓝 0) := by
      have hc_sd : Continuous (smoothDist δ) := (contDiff_smoothDist hδ).continuous
      simpa [Function.comp_def, smoothDist_zero hδ.le] using (hc_sd.tendsto 0).comp hnorm
    have hg_tendsto :
        Tendsto (fun x : EuclideanSpace ℝ n ↦ stepRatio d σ_b (smoothDist δ ‖x - x_eq‖))
          (𝓝 x_eq) (𝓝 (d + 1 : ℝ)) := by
      simpa [Function.comp_def, stepRatio_zero] using
        (continuousAt_stepRatio_zero d hσb).tendsto.comp hσ_tendsto
    have hsqrt_tendsto :
        Tendsto (fun x : EuclideanSpace ℝ n ↦ Real.sqrt (‖x - x_eq‖ ^ 2 + δ ^ 2))
          (𝓝 x_eq) (𝓝 δ) := by
      have hc_sq : Continuous fun x : EuclideanSpace ℝ n ↦ Real.sqrt (‖x - x_eq‖ ^ 2 + δ ^ 2) :=
        ((hc_norm.pow 2).add continuous_const).sqrt
      simpa [Real.sqrt_sq hδ.le] using hc_sq.tendsto x_eq
    exact (tendsto_const_nhds.mul hg_tendsto).div
      (tendsto_const_nhds.mul hsqrt_tendsto) (mul_pos hcard_pos hδ).ne'
  have hA_ev : ∀ᶠ x in 𝓝[≠] x_eq, A₀ / 2 < A x :=
    (hA_tendsto.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds (half_lt_self hA₀_pos))
  have hball_ev : ∀ᶠ x in 𝓝[≠] x_eq, ‖x - x_eq‖ < b := by
    have hmem : Metric.ball x_eq b ∈ 𝓝 x_eq := Metric.ball_mem_nhds x_eq hb
    filter_upwards [nhdsWithin_le_nhds hmem] with x hx
    simpa [Metric.mem_ball, dist_eq_norm] using hx
  have hne_ev : ∀ᶠ x in 𝓝[≠] x_eq, x ≠ x_eq := self_mem_nhdsWithin
  have hnorm_nhds :
      Tendsto (fun x : EuclideanSpace ℝ n ↦ ‖x - x_eq‖) (𝓝[≠] x_eq) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (hnorm.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact norm_sub_pos_iff.mpr hx
  have hdiv_atTop :
      Tendsto (fun x : EuclideanSpace ℝ n ↦ (A₀ / 2) * (‖x - x_eq‖ / smoothDist δ ‖x - x_eq‖))
        (𝓝[≠] x_eq) atTop :=
    Tendsto.const_mul_atTop (half_pos hA₀_pos) ((tendsto_div_smoothDist_atTop hδ).comp hnorm_nhds)
  refine tendsto_atTop_mono' (𝓝[≠] x_eq) ?_ hdiv_atTop
  filter_upwards [hA_ev, hball_ev, hne_ev] with x hAx hbx hnex
  have hnorm_pos : 0 < ‖x - x_eq‖ := norm_sub_pos_iff.mpr hnex
  have hσ_pos : 0 < smoothDist δ ‖x - x_eq‖ := smoothDist_pos hδ hnorm_pos.ne'
  have hAx_pos : 0 < A x := lt_trans (half_pos hA₀_pos) hAx
  have hsup_ge : ‖x - x_eq‖ ≤ Real.sqrt (Fintype.card n) * supNorm (x - x_eq) :=
    norm_le_sqrt_card_mul_supNorm (x - x_eq)
  rw [roaBeta_eq_stepRatio c_L hd hb hδ hnorm_pos hbx]
  have hrew :
      c_L * stepRatio d σ_b (smoothDist δ ‖x - x_eq‖) * supNorm (x - x_eq) /
          (smoothDist δ ‖x - x_eq‖ * Real.sqrt (‖x - x_eq‖ ^ 2 + δ ^ 2)) =
        A x * ((Real.sqrt (Fintype.card n) * supNorm (x - x_eq)) /
          smoothDist δ ‖x - x_eq‖) := by
    dsimp [A, σ_b]
    field_simp [hcard_pos.ne', hσ_pos.ne']
  rw [hrew]
  have hdiv_le :
      ‖x - x_eq‖ / smoothDist δ ‖x - x_eq‖ ≤
        (Real.sqrt (Fintype.card n) * supNorm (x - x_eq)) / smoothDist δ ‖x - x_eq‖ :=
    div_le_div_of_nonneg_right hsup_ge hσ_pos.le
  exact mul_le_mul hAx.le hdiv_le (div_nonneg hnorm_pos.le hσ_pos.le) hAx_pos.le

/-- The equilibrium $\mathbf{x}_{\mathrm{eq}}$ lies in $\mathcal{R}$ whenever $b \ge 0$. -/
theorem mem_roaRegion_self (nnH : EuclideanSpace ℝ n → ℝ) (c_L : ℝ) (d : ℕ) {b : ℝ}
    (hb : 0 ≤ b) (δ : ℝ) (x_eq : EuclideanSpace ℝ n) :
    x_eq ∈ roaRegion nnH c_L d b δ x_eq :=
  ⟨Metric.mem_closedBall_self hb, Or.inl rfl⟩

/-- When $\mathbf{NN}_H$ is $C^1$, there exists a closed ball
$\mathcal{B}(\mathbf{x}_{\mathrm{eq}}, \varepsilon)$ with $0 < \varepsilon \le b$ completely
contained in $\mathcal{R}$ (`4-Analysis.tex`, lines 64--66). -/
theorem exists_closedBall_subset_roaRegion {nnH : EuclideanSpace ℝ n → ℝ}
    (hnnH : ContDiff ℝ 1 nnH) {c_L : ℝ} (hc : 0 < c_L) {d : ℕ} (hd : 1 ≤ d)
    {b δ : ℝ} (hb : 0 < b) (hδ : 0 < δ) (x_eq : EuclideanSpace ℝ n) :
    ∃ ε > 0, ε ≤ b ∧ Metric.closedBall x_eq ε ⊆ roaRegion nnH c_L d b δ x_eq := by
  by_cases hn : Nonempty n
  · have : Nonempty n := hn
    have hgrad_cont : Continuous fun x : EuclideanSpace ℝ n ↦ supNorm (∇ nnH x) :=
      continuous_supNorm.comp
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ n)).symm.continuous.comp
          (hnnH.continuous_fderiv one_ne_zero))
    let M : ℝ := supNorm (∇ nnH x_eq) + 1
    have hM_ev : ∀ᶠ x in 𝓝 x_eq, supNorm (∇ nnH x) < M :=
      (hgrad_cont.tendsto x_eq).eventually (gt_mem_nhds (lt_add_one _))
    have hbeta_ev : ∀ᶠ x in 𝓝[≠] x_eq, M < roaBeta c_L d b δ (x - x_eq) :=
      (tendsto_roaBeta_atTop hc hd hb hδ x_eq).eventually (Ioi_mem_atTop M)
    rw [eventually_nhdsWithin_iff] at hbeta_ev
    have hcomb : ∀ᶠ x in 𝓝 x_eq,
        x = x_eq ∨ supNorm (∇ nnH x) < roaBeta c_L d b δ (x - x_eq) := by
      filter_upwards [hM_ev, hbeta_ev] with x hMx hbetax
      by_cases hxe : x = x_eq
      · exact Or.inl hxe
      · exact Or.inr (lt_trans hMx (hbetax hxe))
    rw [Metric.eventually_nhds_iff_ball] at hcomb
    obtain ⟨r, hr_pos, hr⟩ := hcomb
    let ε : ℝ := min (r / 2) b
    have hε_pos : 0 < ε := lt_min (half_pos hr_pos) hb
    refine ⟨ε, hε_pos, min_le_right (r / 2) b, fun x hx ↦ ?_⟩
    have hx_b : x ∈ Metric.closedBall x_eq b :=
      Metric.closedBall_subset_closedBall (min_le_right (r / 2) b) hx
    have hx_r : x ∈ Metric.ball x_eq r :=
      Metric.closedBall_subset_ball
        (lt_of_le_of_lt (min_le_left (r / 2) b) (half_lt_self hr_pos)) hx
    exact ⟨hx_b, hr x hx_r⟩
  · have : IsEmpty n := not_nonempty_iff.mp hn
    refine ⟨b, hb, le_rfl, fun x hx ↦ ⟨hx, Or.inl (Subsingleton.elim x x_eq)⟩⟩

/-- When $\mathbf{NN}_H$ is $C^1$, $\mathcal{R}$ admits $\mathbf{x}_{\mathrm{eq}}$ as an interior
point (`4-Analysis.tex`, lines 64--66). -/
theorem mem_interior_roaRegion {nnH : EuclideanSpace ℝ n → ℝ} (hnnH : ContDiff ℝ 1 nnH)
    {c_L : ℝ} (hc : 0 < c_L) {d : ℕ} (hd : 1 ≤ d) {b δ : ℝ} (hb : 0 < b) (hδ : 0 < δ)
    (x_eq : EuclideanSpace ℝ n) :
    x_eq ∈ interior (roaRegion nnH c_L d b δ x_eq) := by
  obtain ⟨ε, hε, _, hsub⟩ := exists_closedBall_subset_roaRegion hnnH hc hd hb hδ x_eq
  rw [mem_interior_iff_mem_nhds]
  exact Filter.mem_of_superset (Metric.closedBall_mem_nhds x_eq hε) hsub

/-- Every point of $\mathcal{R}$ lies strictly inside the open active ball
$\mathrm{int}(\Omega_b) = B(\mathbf{x}_{\mathrm{eq}}, b)$ because $h'(\sigma_b) = 0$ forces
$\beta(\Delta\mathbf{x}) = 0$ on the boundary sphere $\|\Delta\mathbf{x}\|_2 = b$. -/
theorem roaRegion_subset_ball {nnH : EuclideanSpace ℝ n → ℝ} {c_L : ℝ} {d : ℕ} (hd : 1 ≤ d)
    {b δ : ℝ} (hb : 0 < b) (hδ : 0 < δ) (x_eq : EuclideanSpace ℝ n) :
    roaRegion nnH c_L d b δ x_eq ⊆ Metric.ball x_eq b := by
  intro x hx
  rw [Metric.mem_ball, dist_eq_norm]
  rcases hx.2 with rfl | hlt
  · simpa using hb
  · have hle : ‖x - x_eq‖ ≤ b := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hx.1
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have hσb : 0 < smoothDist δ b := smoothDist_pos hδ hb.ne'
    have hderiv0 : deriv (smoothStep d (smoothDist δ b)) (smoothDist δ ‖x - x_eq‖) = 0 := by
      rw [heq]
      exact deriv_smoothStep_eq_zero_of_ge hd hσb le_rfl
    have hbeta0 : roaBeta c_L d b δ (x - x_eq) = 0 := by
      rw [roaBeta_def, hderiv0]
      simp
    rw [hbeta0] at hlt
    linarith [supNorm_nonneg (∇ nnH x)]

private theorem continuousAt_roaBeta (c_L : ℝ) {d : ℕ} (hd : 1 ≤ d) {b δ : ℝ}
    (hb : 0 < b) (hδ : 0 < δ) {dx : EuclideanSpace ℝ n} (hdx : dx ≠ 0) :
    ContinuousAt (roaBeta c_L d b δ) dx := by
  have hσb : 0 < smoothDist δ b := smoothDist_pos hδ hb.ne'
  have hσ_cont : Continuous fun v : EuclideanSpace ℝ n ↦ smoothDist δ ‖v‖ :=
    (contDiff_smoothDist hδ).continuous.comp continuous_norm
  have hderiv_cont : Continuous (deriv (smoothStep d (smoothDist δ b))) :=
    ((contDiff_smoothStep d hσb).of_le (by exact_mod_cast hd)).continuous_deriv le_rfl
  have hstep_cont : Continuous (smoothStep d (smoothDist δ b)) :=
    (contDiff_smoothStep d hσb).continuous
  have hnum_cont : Continuous fun v : EuclideanSpace ℝ n ↦
      c_L * deriv (smoothStep d (smoothDist δ b)) (smoothDist δ ‖v‖) * supNorm v :=
    (continuous_const.mul (hderiv_cont.comp hσ_cont)).mul continuous_supNorm
  have hsqrt_cont : Continuous fun v : EuclideanSpace ℝ n ↦ Real.sqrt (‖v‖ ^ 2 + δ ^ 2) :=
    ((continuous_norm.pow 2).add continuous_const).sqrt
  have hden_cont : Continuous fun v : EuclideanSpace ℝ n ↦
      smoothStep d (smoothDist δ b) (smoothDist δ ‖v‖) * Real.sqrt (‖v‖ ^ 2 + δ ^ 2) :=
    (hstep_cont.comp hσ_cont).mul hsqrt_cont
  have hden_ne :
      smoothStep d (smoothDist δ b) (smoothDist δ ‖dx‖) *
        Real.sqrt (‖dx‖ ^ 2 + δ ^ 2) ≠ 0 := by
    refine mul_ne_zero ?_ ?_
    · exact (smoothStep_pos_of_pos d hσb (smoothDist_pos hδ (norm_ne_zero_iff.mpr hdx))).ne'
    · exact (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hδ))).ne'
  exact (hnum_cont.continuousAt).div hden_cont.continuousAt hden_ne

/-- When $\mathbf{NN}_H$ is $C^1$ and $c_L > 0$, $\mathcal{R}$ (`roaRegion`) is an open subset
of $\mathbb{R}^n$ (`4-Analysis.tex`, lines 43--66). -/
theorem isOpen_roaRegion {nnH : EuclideanSpace ℝ n → ℝ} (hnnH : ContDiff ℝ 1 nnH)
    {c_L : ℝ} (hc : 0 < c_L) {d : ℕ} (hd : 1 ≤ d) {b δ : ℝ} (hb : 0 < b) (hδ : 0 < δ)
    (x_eq : EuclideanSpace ℝ n) :
    IsOpen (roaRegion nnH c_L d b δ x_eq) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  by_cases hxe : x = x_eq
  · rw [hxe, ← mem_interior_iff_mem_nhds]
    exact mem_interior_roaRegion hnnH hc hd hb hδ x_eq
  · have hx_ball : x ∈ Metric.ball x_eq b := roaRegion_subset_ball hd hb hδ x_eq hx
    have hgrad_cont : Continuous fun y : EuclideanSpace ℝ n ↦ supNorm (∇ nnH y) :=
      continuous_supNorm.comp
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ n)).symm.continuous.comp
          (hnnH.continuous_fderiv one_ne_zero))
    have hsub : Continuous (fun y : EuclideanSpace ℝ n ↦ y - x_eq) :=
      continuous_id.sub continuous_const
    have hbeta_cont : ContinuousAt (fun y : EuclideanSpace ℝ n ↦ roaBeta c_L d b δ (y - x_eq)) x :=
      ContinuousAt.comp (g := roaBeta c_L d b δ) (f := fun y : EuclideanSpace ℝ n ↦ y - x_eq)
        (continuousAt_roaBeta c_L hd hb hδ (sub_ne_zero.mpr hxe)) (hsub.continuousAt (x := x))
    have hcond : supNorm (∇ nnH x) < roaBeta c_L d b δ (x - x_eq) :=
      hx.2.resolve_left hxe
    have hev_lt : ∀ᶠ y in 𝓝 x, supNorm (∇ nnH y) < roaBeta c_L d b δ (y - x_eq) :=
      (hgrad_cont.continuousAt (x := x)).tendsto.eventually_lt hbeta_cont.tendsto hcond
    have hev_ball : ∀ᶠ y in 𝓝 x, y ∈ Metric.closedBall x_eq b :=
      Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hx_ball) Metric.ball_subset_closedBall
    filter_upwards [hev_ball, hev_lt] with y hy_ball hy_lt
    exact ⟨hy_ball, Or.inr hy_lt⟩

end RegionOfAttractionBound

/-! ### 3. Uniqueness of the Critical Point of $\hat{H}$ on $\mathcal{R}$ -/

section UniquenessOnROARegion

variable {n : Type*} [Fintype n]

/-- Strict inequality from lines 78--81 of `4-Analysis.tex`: for any point
$\mathbf{x} \in \mathcal{R} \setminus \{\mathbf{x}_{\mathrm{eq}}\}$ with
$\|\mathbf{x} - \mathbf{x}_{\mathrm{eq}}\|_2 < b$,
$$
\|\nabla \mathbf{NN}_H(\mathbf{x})\|_\infty \, h(\sigma) <
  \mathbf{NN}_H(\mathbf{x}) \frac{h'(\sigma) \|\mathbf{x} - \mathbf{x}_{\mathrm{eq}}\|_\infty}
    {\sqrt{\|\mathbf{x} - \mathbf{x}_{\mathrm{eq}}\|_2^2 + \delta^2}}.
$$ -/
theorem supNorm_gradient_mul_smoothStep_lt_of_mem_roaRegion {nnH : EuclideanSpace ℝ n → ℝ}
    {c_L : ℝ} {d : ℕ} (hd : 1 ≤ d) {b δ : ℝ} (hb : 0 < b) (hδ : 0 < δ)
    {x_eq x : EuclideanSpace ℝ n}
    (hc_bound : ∀ y ∈ Metric.closedBall x_eq b, c_L ≤ nnH y)
    (hx_mem : x ∈ roaRegion nnH c_L d b δ x_eq) (hx_lt : ‖x - x_eq‖ < b) (hx_ne : x ≠ x_eq) :
    supNorm (∇ nnH x) * smoothStep d (smoothDist δ b) (smoothNormDist δ x_eq x) <
      nnH x * deriv (smoothStep d (smoothDist δ b)) (smoothNormDist δ x_eq x) *
        supNorm (x - x_eq) / Real.sqrt (‖x - x_eq‖ ^ 2 + δ ^ 2) := by
  have hdx_ne : x - x_eq ≠ 0 := sub_ne_zero.mpr hx_ne
  have hσb : 0 < smoothDist δ b := smoothDist_pos hδ hb.ne'
  have hσ : 0 < smoothNormDist δ x_eq x := smoothNormDist_pos hδ hx_ne
  have hσ_lt : smoothNormDist δ x_eq x < smoothDist δ b :=
    (smoothDist_lt_iff hδ (norm_nonneg _) hb.le).mpr hx_lt
  have hstep_pos : 0 < smoothStep d (smoothDist δ b) (smoothNormDist δ x_eq x) :=
    smoothStep_pos_of_pos d hσb hσ
  have hderiv_pos : 0 < deriv (smoothStep d (smoothDist δ b)) (smoothNormDist δ x_eq x) :=
    deriv_smoothStep_pos hd hσb hσ hσ_lt
  have hsup_pos : 0 < supNorm (x - x_eq) := supNorm_pos_iff.mpr hdx_ne
  have hsqrt_pos : 0 < Real.sqrt (‖x - x_eq‖ ^ 2 + δ ^ 2) :=
    Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hδ))
  have hbeta : supNorm (∇ nnH x) < roaBeta c_L d b δ (x - x_eq) :=
    hx_mem.2.resolve_left hx_ne
  rw [roaBeta_def, ← smoothNormDist_def,
    lt_div_iff₀ (mul_pos hstep_pos hsqrt_pos)] at hbeta
  rw [lt_div_iff₀ hsqrt_pos]
  have hc_le : c_L ≤ nnH x := hc_bound x hx_mem.1
  have hmul_le :
      c_L * deriv (smoothStep d (smoothDist δ b)) (smoothNormDist δ x_eq x) *
          supNorm (x - x_eq) ≤
        nnH x * deriv (smoothStep d (smoothDist δ b)) (smoothNormDist δ x_eq x) *
          supNorm (x - x_eq) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc_le hderiv_pos.le) hsup_pos.le
  linarith

/-- On $\mathcal{R} \setminus \{\mathbf{x}_{\mathrm{eq}}\}$ with
$\|\mathbf{x} - \mathbf{x}_{\mathrm{eq}}\|_2 < b$, the gradient of the proposed neural Hamiltonian
is non-vanishing: $\nabla_{\mathbf{x}} \hat{H}(\mathbf{x}) \neq \mathbf{0}$ (`4-Analysis.tex`,
lines 77--85). -/
theorem gradient_neuralHamiltonian_ne_zero_of_mem_roaRegion {nnH : EuclideanSpace ℝ n → ℝ}
    {c_L : ℝ} {d : ℕ} (hd : 1 ≤ d) {b δ : ℝ} (hb : 0 < b) (hδ : 0 < δ)
    (hnnH : Differentiable ℝ nnH) {x_eq x : EuclideanSpace ℝ n}
    (hc_bound : ∀ y ∈ Metric.closedBall x_eq b, c_L ≤ nnH y)
    (hx_mem : x ∈ roaRegion nnH c_L d b δ x_eq) (hx_lt : ‖x - x_eq‖ < b) (hx_ne : x ≠ x_eq) :
    ∇ (neuralHamiltonian nnH d b δ x_eq) x ≠ 0 := by
  intro hzero
  rw [gradient_neuralHamiltonian hd hb hδ x_eq (hnnH x)] at hzero
  set s := smoothStep d (smoothDist δ b) (smoothNormDist δ x_eq x)
  set α := nnH x * deriv (smoothStep d (smoothDist δ b)) (smoothNormDist δ x_eq x) /
    Real.sqrt (‖x - x_eq‖ ^ 2 + δ ^ 2)
  have hσb : 0 < smoothDist δ b := smoothDist_pos hδ hb.ne'
  have hσ : 0 < smoothNormDist δ x_eq x := smoothNormDist_pos hδ hx_ne
  have hσ_lt : smoothNormDist δ x_eq x < smoothDist δ b :=
    (smoothDist_lt_iff hδ (norm_nonneg _) hb.le).mpr hx_lt
  have hs_pos : 0 < s := smoothStep_pos_of_pos d hσb hσ
  have hlt := supNorm_gradient_mul_smoothStep_lt_of_mem_roaRegion hd hb hδ hc_bound hx_mem
    hx_lt hx_ne
  have hrew : α * supNorm (x - x_eq) =
      nnH x * deriv (smoothStep d (smoothDist δ b)) (smoothNormDist δ x_eq x) *
        supNorm (x - x_eq) / Real.sqrt (‖x - x_eq‖ ^ 2 + δ ^ 2) := by
    dsimp [α]; ring
  have hα_pos : 0 < α := by
    have h0 : 0 ≤ supNorm (∇ nnH x) * s := mul_nonneg (supNorm_nonneg _) hs_pos.le
    exact pos_of_mul_pos_left (by linarith : 0 < α * supNorm (x - x_eq)) (supNorm_nonneg _)
  have heq_sup : supNorm (α • (x - x_eq)) = supNorm (-(s • ∇ nnH x)) :=
    congrArg supNorm (eq_neg_of_add_eq_zero_right hzero)
  rw [supNorm_neg, supNorm_smul, supNorm_smul, abs_of_pos hα_pos, abs_of_pos hs_pos] at heq_sup
  linarith

/-- On $\mathcal{R} \cap \{\mathbf{x} \mid \|\mathbf{x} - \mathbf{x}_{\mathrm{eq}}\|_2 < b\}$,
$\mathbf{x}_{\mathrm{eq}}$ is the unique solution of
$\nabla_{\mathbf{x}} \hat{H}(\mathbf{x}) = \mathbf{0}$ (`4-Analysis.tex`, line 86). -/
theorem gradient_neuralHamiltonian_eq_zero_iff_on_roaRegion {nnH : EuclideanSpace ℝ n → ℝ}
    {c_L : ℝ} {d : ℕ} (hd : 1 ≤ d) {b δ : ℝ} (hb : 0 < b) (hδ : 0 < δ)
    (hnnH : Differentiable ℝ nnH) {x_eq x : EuclideanSpace ℝ n}
    (hc_bound : ∀ y ∈ Metric.closedBall x_eq b, c_L ≤ nnH y)
    (hx_mem : x ∈ roaRegion nnH c_L d b δ x_eq) (hx_lt : ‖x - x_eq‖ < b) :
    ∇ (neuralHamiltonian nnH d b δ x_eq) x = 0 ↔ x = x_eq := by
  constructor
  · intro hgrad
    by_contra hne
    exact gradient_neuralHamiltonian_ne_zero_of_mem_roaRegion hd hb hδ hnnH hc_bound hx_mem
      hx_lt hne hgrad
  · rintro rfl
    exact gradient_neuralHamiltonian_at_eq hd hb hδ x (hnnH x)

end UniquenessOnROARegion

end

end Papers.arxiv_2604_13297
