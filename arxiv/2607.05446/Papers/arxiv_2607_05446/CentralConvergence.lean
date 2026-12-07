module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassan Ugail, Alfonso Carriazo, "A
   Heisenberg Subdivision Scheme with Central Smoothness Loss", arXiv:2607.05446 (v1),
   https://arxiv.org/abs/2607.05446. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.SubRiemannian.KoranyiGauge
public import Papers.arxiv_2607_05446.FourPointConvergence
public import Papers.arxiv_2607_05446.HeisenbergScheme

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Central-Channel Convergence and Two-Scale Recursion

This module establishes the foundational analytic properties of the Heisenberg four-point
subdivision iterates $P^k = S_H(1/16)^k P^0$ under the standing smallness hypothesis:

* `Papers.arxiv_2607_05446.SmallnessHyp`: the initial control polygon bounds
  $\sup_i \|P_i^0\| \le C$, $\|\Delta_h P^0\|_\infty \le \varepsilon_0$, and
  $\|\Delta_h^2 P^0\|_\infty \le \varepsilon_0$.
* `Papers.arxiv_2607_05446.horizontal_c1_limit`: convergence of the horizontal channels
  $(x^k, y^k)$ to $C^1(\mathbb{R})$ functions $(X, Y)$ together with uniform convergence of
  scaled horizontal differences to $(X', Y')$.
* `Papers.arxiv_2607_05446.central_diff_recursion_even`,
  `Papers.arxiv_2607_05446.central_diff_recursion_odd`,
  `Papers.arxiv_2607_05446.scaled_central_recursion`: the exact two-scale recursion
  $e^{k+1} = S e^k + \hat{g}^{k+1}$ for scaled central first differences.
* `Papers.arxiv_2607_05446.scaled_correction_tendsto_uniformly`: uniform convergence of the
  scaled correction $F_i^k = 2^k R_i^k$ to $f(t) = \frac{1}{4}(X(t) Y'(t) - Y(t) X'(t))$.
* `Papers.arxiv_2607_05446.mean_detail_split`: exact pair-mean and pair-detail decomposition
  of $e^{k+1}$.
* `Papers.arxiv_2607_05446.central_uniform_convergence`,
  `Papers.arxiv_2607_05446.limit_curve_regularity`: geometric decay
  $\|\Delta z^k\|_\infty = O((5/8)^k)$ and uniform convergence of the central interpolants to a
  continuous limit $Z \in C^0(\mathbb{R})$, yielding the limit curve $\Gamma = (X, Y, Z)$ in
  $\mathrm{Heis}_3$.

## Source correspondence

* `UgaileatlHeisenbergSubdivision.tex` (`arXiv:2607.05446v1`, Section 5):
  Eq. (18), Proposition 5.1, Proposition 5.2, Lemma 5.4, Lemma 5.6, Proposition 5.7, and
  Theorem 5.8.
-/

public section

namespace Papers.arxiv_2607_05446

open Filter Topology

noncomputable section

/-! ### Standing smallness hypothesis and iterate notation -/

/-- Standing initial polygon smallness hypothesis (Eq. (18)):
$\sup_i \|P_i^0\| \le C$, $\|\Delta_h P^0\|_\infty \le \varepsilon_0$, and
$\|\Delta_h^2 P^0\|_\infty \le \varepsilon_0$. -/
@[expose]
def SmallnessHyp (P₀ : ℤ → ExpHeis3) (C ε₀ : ℝ) : Prop :=
  0 ≤ C ∧ 0 ≤ ε₀ ∧
    (∀ i : ℤ, pointNorm (P₀ i) ≤ C) ∧
    horizDiffBound P₀ ≤ ε₀ ∧
    horizSecondDiffBound P₀ ≤ ε₀

/-- A polygon satisfying `SmallnessHyp` is bounded. -/
theorem SmallnessHyp.isBoundedPolygon {P₀ : ℤ → ExpHeis3} {C ε₀ : ℝ}
    (h : SmallnessHyp P₀ C ε₀) : isBoundedPolygon P₀ := by
  exact ⟨C, h.2.2.1⟩

/-- A polygon satisfying `SmallnessHyp` has bounded `x`-coordinates. -/
theorem SmallnessHyp.abs_x_le {P₀ : ℤ → ExpHeis3} {C ε₀ : ℝ}
    (h : SmallnessHyp P₀ C ε₀) (i : ℤ) : |(P₀ i).x| ≤ C := by
  have hi := h.2.2.1 i
  rw [pointNorm_def] at hi
  linarith [abs_nonneg (P₀ i).y, abs_nonneg (P₀ i).z]

/-- A polygon satisfying `SmallnessHyp` has bounded `y`-coordinates. -/
theorem SmallnessHyp.abs_y_le {P₀ : ℤ → ExpHeis3} {C ε₀ : ℝ}
    (h : SmallnessHyp P₀ C ε₀) (i : ℤ) : |(P₀ i).y| ≤ C := by
  have hi := h.2.2.1 i
  rw [pointNorm_def] at hi
  linarith [abs_nonneg (P₀ i).x, abs_nonneg (P₀ i).z]

/-- A polygon satisfying `SmallnessHyp` has bounded `z`-coordinates. -/
theorem SmallnessHyp.abs_z_le {P₀ : ℤ → ExpHeis3} {C ε₀ : ℝ}
    (h : SmallnessHyp P₀ C ε₀) (i : ℤ) : |(P₀ i).z| ≤ C := by
  have hi := h.2.2.1 i
  rw [pointNorm_def] at hi
  linarith [abs_nonneg (P₀ i).x, abs_nonneg (P₀ i).y]

/-- Level-$k$ polygon iterate $P^k = S_H(\omega)^k P^0$. -/
def heisIter (ω : ℝ) (k : ℕ) (P₀ : ℤ → ExpHeis3) : ℤ → ExpHeis3 :=
  (heisSubdivOp ω)^[k] P₀

@[simp] theorem heisIter_zero (ω : ℝ) (P₀ : ℤ → ExpHeis3) : heisIter ω 0 P₀ = P₀ := by rfl

@[simp] theorem heisIter_one (ω : ℝ) (P₀ : ℤ → ExpHeis3) :
    heisIter ω 1 P₀ = heisSubdivOp ω P₀ := by rfl

theorem heisIter_succ (ω : ℝ) (k : ℕ) (P₀ : ℤ → ExpHeis3) :
    heisIter ω (k + 1) P₀ = heisSubdivOp ω (heisIter ω k P₀) :=
  Function.iterate_succ_apply' _ k P₀

/-- Central first differences $d_i^k = z_{i+1}^k - z_i^k$ at level $k$. -/
def centralDiff (ω : ℝ) (P₀ : ℤ → ExpHeis3) (k : ℕ) (i : ℤ) : ℝ :=
  fwdDiff (fun j ↦ (heisIter ω k P₀ j).z) i

/-- Definitional unfolding of `centralDiff`. -/
theorem centralDiff_def (ω : ℝ) (P₀ : ℤ → ExpHeis3) (k : ℕ) (i : ℤ) :
    centralDiff ω P₀ k i = fwdDiff (fun j ↦ (heisIter ω k P₀ j).z) i := by rfl

/-- Scaled central first differences $e_i^k = 2^k (z_{i+1}^k - z_i^k)$ at level $k$. -/
def scaledCentralDiff (ω : ℝ) (P₀ : ℤ → ExpHeis3) (k : ℕ) (i : ℤ) : ℝ :=
  (2 : ℝ) ^ k * centralDiff ω P₀ k i

/-- Definitional unfolding of `scaledCentralDiff`. -/
theorem scaledCentralDiff_def (ω : ℝ) (P₀ : ℤ → ExpHeis3) (k : ℕ) (i : ℤ) :
    scaledCentralDiff ω P₀ k i = (2 : ℝ) ^ k * centralDiff ω P₀ k i := by rfl

/-- Scaled central correction $F_i^k = 2^k R_i^k$ at level $k$. -/
def scaledCorrection (ω : ℝ) (P₀ : ℤ → ExpHeis3) (k : ℕ) (i : ℤ) : ℝ :=
  (2 : ℝ) ^ k * heisCorrection ω (heisIter ω k P₀) i

/-- Definitional unfolding of `scaledCorrection`. -/
theorem scaledCorrection_def (ω : ℝ) (P₀ : ℤ → ExpHeis3) (k : ℕ) (i : ℤ) :
    scaledCorrection ω P₀ k i = (2 : ℝ) ^ k * heisCorrection ω (heisIter ω k P₀) i := by rfl

/-- Alternating forcing sequence $\hat{g}^{k+1}$ in the two-scale recursion
$e^{k+1} = S(\omega) e^k + \hat{g}^{k+1}$ (Eq. (21)). -/
def altForcing (ω : ℝ) (P₀ : ℤ → ExpHeis3) (k : ℕ) (n : ℤ) : ℝ :=
  if Even n then
    2 * scaledCorrection ω P₀ k (n / 2)
  else
    -2 * scaledCorrection ω P₀ k ((n - 1) / 2)

/-- Even entries of `altForcing` equal $2 F_i^k$. -/
@[simp]
theorem altForcing_two_mul (ω : ℝ) (P₀ : ℤ → ExpHeis3) (k : ℕ) (i : ℤ) :
    altForcing ω P₀ k (2 * i) = 2 * scaledCorrection ω P₀ k i := by
  have hev : Even (2 * i) := even_two_mul i
  simp [altForcing, hev]

/-- Odd entries of `altForcing` equal $-2 F_i^k$. -/
@[simp]
theorem altForcing_two_mul_add_one (ω : ℝ) (P₀ : ℤ → ExpHeis3) (k : ℕ) (i : ℤ) :
    altForcing ω P₀ k (2 * i + 1) = -2 * scaledCorrection ω P₀ k i := by
  have hodd : ¬ Even (2 * i + 1) := by
    rw [Int.not_even_iff_odd]
    exact odd_two_mul_add_one i
  simp [altForcing, hodd]

/-! ### Horizontal $C^1$ limit (Proposition 5.1) -/

/-- Horizontal $C^1$ convergence (Proposition 5.1): under `SmallnessHyp`, the horizontal
iterates $(x^k, y^k)$ evolve by $L_4(1/16)$ independently of $z^0$, their dyadic interpolants
converge uniformly on $\mathbb{R}$ to $C^1(\mathbb{R})$ functions $X, Y$, and the scaled
horizontal differences converge uniformly on $\mathbb{R}$ to $X', Y'$. -/
theorem horizontal_c1_limit {P₀ : ℤ → ExpHeis3} {C ε₀ : ℝ} (h : SmallnessHyp P₀ C ε₀) :
    ∃ (X Y : ℝ → ℝ),
      ContDiff ℝ 1 X ∧
      ContDiff ℝ 1 Y ∧
      (∃ B_X : ℝ, ∀ t : ℝ, |X t| ≤ B_X) ∧
      (∃ B_Y : ℝ, ∀ t : ℝ, |Y t| ≤ B_Y) ∧
      TendstoUniformly
        (fun k ↦ dyadicInterp k (fun j ↦ (heisIter (1 / 16) k P₀ j).x)) X atTop ∧
      TendstoUniformly
        (fun k ↦ dyadicInterp k (fun j ↦ (heisIter (1 / 16) k P₀ j).y)) Y atTop ∧
      TendstoUniformly
        (fun k (t : ℝ) ↦
          (2 : ℝ) ^ k * fwdDiff (fun j ↦ (heisIter (1 / 16) k P₀ j).x) ⌊t * (2 : ℝ) ^ k⌋)
        (deriv X) atTop ∧
      TendstoUniformly
        (fun k (t : ℝ) ↦
          (2 : ℝ) ^ k * fwdDiff (fun j ↦ (heisIter (1 / 16) k P₀ j).y) ⌊t * (2 : ℝ) ^ k⌋)
        (deriv Y) atTop ∧
      (∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ i : ℤ,
        |(heisIter (1 / 16) k P₀ i).x - X ((i : ℝ) * (2 : ℝ)⁻¹ ^ k)| < ε) ∧
      (∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ i : ℤ,
        |(heisIter (1 / 16) k P₀ i).y - Y ((i : ℝ) * (2 : ℝ)⁻¹ ^ k)| < ε) := by
  obtain ⟨VX, X, _, _, hVX_fl, _, hX_c1, hX_deriv, hX_bd, hX_unif, hX_node⟩ :=
    fourPoint_one_sixteenth_c1_convergence ⟨C, h.abs_x_le⟩
  obtain ⟨VY, Y, _, _, hVY_fl, _, hY_c1, hY_deriv, hY_bd, hY_unif, hY_node⟩ :=
    fourPoint_one_sixteenth_c1_convergence ⟨C, h.abs_y_le⟩
  have hx_eq : ∀ k, (fun j ↦ (heisIter (1 / 16) k P₀ j).x) =
      (fourPointOp (1 / 16))^[k] (fun j ↦ (P₀ j).x) := fun k ↦
    funext fun j ↦ iterate_heisSubdivOp_x (1 / 16) k P₀ j
  have hy_eq : ∀ k, (fun j ↦ (heisIter (1 / 16) k P₀ j).y) =
      (fourPointOp (1 / 16))^[k] (fun j ↦ (P₀ j).y) := fun k ↦
    funext fun j ↦ iterate_heisSubdivOp_y (1 / 16) k P₀ j
  have hVX_eq : deriv X = VX := funext hX_deriv
  have hVY_eq : deriv Y = VY := funext hY_deriv
  refine ⟨X, Y, hX_c1, hY_c1, hX_bd, hY_bd, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [hx_eq] using hX_unif
  · simpa only [hy_eq] using hY_unif
  · rw [hVX_eq]; simpa only [hx_eq] using hVX_fl
  · rw [hVY_eq]; simpa only [hy_eq] using hVY_fl
  · intro ε hε
    obtain ⟨K, hK⟩ := hX_node ε hε
    exact ⟨K, fun k hk i ↦ by rw [congrFun (hx_eq k) i]; exact hK k hk i⟩
  · intro ε hε
    obtain ⟨K, hK⟩ := hY_node ε hε
    exact ⟨K, fun k hk i ↦ by rw [congrFun (hy_eq k) i]; exact hK k hk i⟩

/-! ### Exact two-scale recursion for central differences (Proposition 5.2) -/

/-- Even-gap difference identity (Eq. (19)):
$d_{2i}^{k+1} = R_i^k + \frac{1}{2} d_i^k - \omega d_{i+1}^k + \omega d_{i-1}^k$. -/
theorem central_diff_recursion_even (ω : ℝ) (P₀ : ℤ → ExpHeis3) (k : ℕ) (i : ℤ) :
    centralDiff ω P₀ (k + 1) (2 * i) =
      heisCorrection ω (heisIter ω k P₀) i +
        (1 / 2) * centralDiff ω P₀ k i -
        ω * centralDiff ω P₀ k (i + 1) +
        ω * centralDiff ω P₀ k (i - 1) := by
  set P := heisIter ω k P₀
  have hstep : heisIter ω (k + 1) P₀ = heisSubdivOp ω P :=
    Function.iterate_succ_apply' (heisSubdivOp ω) k P₀
  have h1 : i - 1 + 1 = i := by ring
  have h2 : i + 1 + 1 = i + 2 := by ring
  simp only [centralDiff, fwdDiff_apply, hstep, heisSubdivOp_z_odd, heisSubdivOp_z_even,
    fourPointOp_odd]
  rw [h1, h2]
  ring

/-- Odd-gap difference identity (Eq. (20)):
$d_{2i+1}^{k+1} = -R_i^k + \frac{1}{2} d_i^k + \omega d_{i+1}^k - \omega d_{i-1}^k$. -/
theorem central_diff_recursion_odd (ω : ℝ) (P₀ : ℤ → ExpHeis3) (k : ℕ) (i : ℤ) :
    centralDiff ω P₀ (k + 1) (2 * i + 1) =
      -heisCorrection ω (heisIter ω k P₀) i +
        (1 / 2) * centralDiff ω P₀ k i +
        ω * centralDiff ω P₀ k (i + 1) -
        ω * centralDiff ω P₀ k (i - 1) := by
  set P := heisIter ω k P₀
  have hstep : heisIter ω (k + 1) P₀ = heisSubdivOp ω P :=
    Function.iterate_succ_apply' (heisSubdivOp ω) k P₀
  have hidx : 2 * i + 1 + 1 = 2 * (i + 1) := by ring
  have h1 : i - 1 + 1 = i := by ring
  have h2 : i + 1 + 1 = i + 2 := by ring
  simp only [centralDiff, fwdDiff_apply, hstep, hidx, heisSubdivOp_z_even, heisSubdivOp_z_odd,
    fourPointOp_odd]
  rw [h1, h2]
  ring

/-- Exact two-scale recursion $e^{k+1} = S(\omega) e^k + \hat{g}^{k+1}$ (Eq. (21))
for scaled central first differences. -/
theorem scaled_central_recursion (ω : ℝ) (P₀ : ℤ → ExpHeis3) (k : ℕ) (n : ℤ) :
    scaledCentralDiff ω P₀ (k + 1) n =
      scaledDerivOp ω (scaledCentralDiff ω P₀ k) n + altForcing ω P₀ k n := by
  rcases Int.even_or_odd' n with ⟨i, rfl | rfl⟩
  · simp only [scaledCentralDiff, central_diff_recursion_even, scaledDerivOp_even,
      altForcing_two_mul, scaledCorrection, pow_succ']
    ring
  · simp only [scaledCentralDiff, central_diff_recursion_odd, scaledDerivOp_odd,
      altForcing_two_mul_add_one, scaledCorrection, pow_succ']
    ring

/-! ### Nonvanishing limit of the scaled correction (Lemma 5.4) -/

/-- Canonical forcing limit $f(t) = \frac{1}{4}(X(t) Y'(t) - Y(t) X'(t))$ (Eq. (22)). -/
def forcingLimitFn (X Y : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / 4) * (X t * deriv Y t - Y t * deriv X t)

/-- Definitional unfolding of `forcingLimitFn`. -/
theorem forcingLimitFn_def (X Y : ℝ → ℝ) (t : ℝ) :
    forcingLimitFn X Y t = (1 / 4) * (X t * deriv Y t - Y t * deriv X t) := by rfl

/-- Uniform convergence on $\mathbb{R}$ from geometrically decaying consecutive differences
$|f_{k+1}(t) - f_k(t)| \le M r^k$ with $0 \le r < 1$. -/
private lemma tendstoUniformly_of_geom_step {f : ℕ → ℝ → ℝ} {M r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hstep : ∀ (k : ℕ) (t : ℝ), |f (k + 1) t - f k t| ≤ M * r ^ k) :
    ∃ V : ℝ → ℝ, TendstoUniformly f V atTop := by
  have hM0 : 0 ≤ M := by
    have h0 := hstep 0 0
    simp only [pow_zero, mul_one] at h0
    exact le_trans (abs_nonneg _) h0
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hpoint : ∀ t : ℝ, ∃ v : ℝ, Tendsto (fun k ↦ f k t) atTop (𝓝 v) := by
    intro t
    have hc : CauchySeq (fun k ↦ f k t) :=
      cauchySeq_of_le_geometric r M hr1 fun k ↦ by
        rw [dist_comm, Real.dist_eq]
        exact hstep k t
    exact cauchySeq_tendsto_of_complete hc
  choose V hV using hpoint
  have hstep_sum : ∀ (k p : ℕ) (t : ℝ),
      |f (k + (p + 1)) t - f k t| ≤ M * r ^ k * ∑ j ∈ Finset.range (p + 1), r ^ j := by
    intro k p t
    induction p with
    | zero =>
      simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one]
      exact hstep k t
    | succ p ihp =>
      have hadd : k + (p + 1 + 1) = k + (p + 1) + 1 := by ring
      rw [hadd, Finset.sum_range_succ]
      calc
        |f (k + (p + 1) + 1) t - f k t|
          ≤ |f (k + (p + 1) + 1) t - f (k + (p + 1)) t| + |f (k + (p + 1)) t - f k t| := by
          have hsub : f (k + (p + 1) + 1) t - f k t =
              (f (k + (p + 1) + 1) t - f (k + (p + 1)) t) +
                (f (k + (p + 1)) t - f k t) := by ring
          rw [hsub]; exact abs_add_le _ _
        _ ≤ M * r ^ (k + (p + 1)) + M * r ^ k * ∑ j ∈ Finset.range (p + 1), r ^ j := by
          linarith [hstep (k + (p + 1)) t, ihp]
        _ = M * r ^ k * ((∑ j ∈ Finset.range (p + 1), r ^ j) + r ^ (p + 1)) := by
          rw [pow_add]; ring
  have hdiff_le : ∀ (k m : ℕ) (t : ℝ), |f (k + m) t - f k t| ≤ M * r ^ k / (1 - r) := by
    intro k m t
    cases m with
    | zero => simp only [add_zero, sub_self, abs_zero]; positivity
    | succ q =>
      have hsum_geom : ∑ j ∈ Finset.range (q + 1), r ^ j ≤ 1 / (1 - r) := by
        calc
          ∑ j ∈ Finset.range (q + 1), r ^ j = (r ^ (q + 1) - 1) / (r - 1) :=
            geom_sum_eq hr1.ne (q + 1)
          _ = (1 - r ^ (q + 1)) / (1 - r) := by
            rw [← neg_sub r 1, ← neg_sub (r ^ (q + 1)) 1, neg_div_neg_eq]
          _ ≤ 1 / (1 - r) := by
            apply div_le_div_of_nonneg_right _ h1r.le
            linarith [pow_nonneg hr0 (q + 1)]
      calc
        |f (k + (q + 1)) t - f k t|
          ≤ M * r ^ k * ∑ j ∈ Finset.range (q + 1), r ^ j := hstep_sum k q t
        _ ≤ M * r ^ k * (1 / (1 - r)) := mul_le_mul_of_nonneg_left hsum_geom (by positivity)
        _ = M * r ^ k / (1 - r) := by ring
  have htail : ∀ (k : ℕ) (t : ℝ), |V t - f k t| ≤ M * r ^ k / (1 - r) := by
    intro k t
    have hcomp : (fun m : ℕ ↦ |f (k + m) t - f k t|) =
        (fun x : ℕ ↦ |((fun n ↦ f n t) ∘ fun a ↦ a + k) x - f k t|) := by
      ext m; simp [Nat.add_comm]
    have ht_shift : Tendsto (fun m ↦ |f (k + m) t - f k t|) atTop (𝓝 |V t - f k t|) := by
      rw [hcomp]
      exact ((hV t).comp (tendsto_add_atTop_nat k)).sub_const (f k t) |>.abs
    exact le_of_tendsto' ht_shift fun m ↦ hdiff_le k m t
  refine ⟨V, ?_⟩
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have htend : Tendsto (fun k : ℕ ↦ M * r ^ k / (1 - r)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun k : ℕ ↦ r ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
    simpa using (h0.const_mul M).div_const (1 - r)
  filter_upwards [(tendsto_order.mp htend).2 ε hε] with k hk t
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (htail k t) hk

/-- Uniform continuity of any function $V : \mathbb{R} \to \mathbb{R}$ that is a uniform limit of
bounded dyadic piecewise-linear interpolants. -/
private lemma uniformContinuous_of_tendstoUniformly_dyadicInterp {e : ℕ → ℤ → ℝ} {V : ℝ → ℝ}
    (hV : TendstoUniformly (fun k ↦ dyadicInterp k (e k)) V atTop)
    (he : ∃ B : ℝ, ∀ (k : ℕ) (i : ℤ), |e k i| ≤ B) :
    UniformContinuous V := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  have hV' := Metric.tendstoUniformly_iff.mp hV (ε / 3) (by linarith)
  rw [Filter.eventually_atTop] at hV'
  obtain ⟨K, hK⟩ := hV'
  have hK0 := hK K le_rfl
  obtain ⟨B, hB⟩ := he
  have hB_nonneg : 0 ≤ B := le_trans (abs_nonneg (e 0 0)) (hB 0 0)
  let L : ℝ := (2 : ℝ) ^ K * (2 * B) + 1
  have hL_pos : 0 < L := by dsimp [L]; positivity
  refine ⟨min ((2 : ℝ)⁻¹ ^ K) ((ε / 3) / L), lt_min (by positivity) (div_pos (by linarith) hL_pos),
    fun {t₁ t₂} hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist
  have hdist1 : |t₂ - t₁| < (2 : ℝ)⁻¹ ^ K :=
    lt_of_lt_of_le (abs_sub_comm t₁ t₂ ▸ hdist) (min_le_left _ _)
  have hdist2 : |t₂ - t₁| < (ε / 3) / L :=
    lt_of_lt_of_le (abs_sub_comm t₁ t₂ ▸ hdist) (min_le_right _ _)
  let i : ℤ := ⌊t₁ * (2 : ℝ) ^ K⌋
  have hpow : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
  have hinv_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ K := by positivity
  have hi_le : (i : ℝ) * (2 : ℝ)⁻¹ ^ K ≤ t₁ := by
    have h1 := mul_le_mul_of_nonneg_right (Int.floor_le (t₁ * (2 : ℝ) ^ K)) hinv_pos.le
    rwa [mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow, mul_one] at h1
  have hi_lt : t₁ < ((i + 1 : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ K := by
    have hfl : t₁ * (2 : ℝ) ^ K < ((i + 1 : ℤ) : ℝ) := by
      push_cast; exact Int.lt_floor_add_one (t₁ * (2 : ℝ) ^ K)
    have h2 := mul_lt_mul_of_pos_right hfl hinv_pos
    rwa [mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow, mul_one] at h2
  have h_interp_diff : |dyadicInterp K (e K) t₂ - dyadicInterp K (e K) t₁| ≤ L * |t₂ - t₁| := by
    have hslope : ∀ j : ℤ, |e K (j + 1) - e K j| ≤ 2 * B := fun j ↦ by
      linarith [abs_sub (e K (j + 1)) (e K j), hB K (j + 1), hB K j]
    rcases le_total t₁ t₂ with h12 | h21
    · have ht2_ub : t₂ ≤ ((i + 2 : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ K := by
        have hstep : ((i + 1 : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ K + (2 : ℝ)⁻¹ ^ K =
            ((i + 2 : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ K := by push_cast; ring
        have hd : t₂ - t₁ ≤ (2 : ℝ)⁻¹ ^ K :=
          le_of_lt (by rwa [abs_of_nonneg (sub_nonneg.mpr h12)] at hdist1)
        linarith
      by_cases hmid : t₂ ≤ ((i + 1 : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ K
      · rw [dyadicInterp_of_mem_Icc (le_trans hi_le h12) hmid,
          dyadicInterp_of_mem_Icc hi_le hi_lt.le]
        have heq : (e K i + (t₂ * (2 : ℝ) ^ K - (i : ℝ)) * (e K (i + 1) - e K i)) -
            (e K i + (t₁ * (2 : ℝ) ^ K - (i : ℝ)) * (e K (i + 1) - e K i)) =
            (2 : ℝ) ^ K * (e K (i + 1) - e K i) * (t₂ - t₁) := by ring
        rw [heq, abs_mul, abs_mul, abs_of_pos hpow]
        dsimp [L]
        nlinarith [hslope i, abs_nonneg (t₂ - t₁), mul_nonneg hpow.le (abs_nonneg (t₂ - t₁))]
      · push Not at hmid
        let tm : ℝ := ((i + 1 : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ K
        have htm_val : dyadicInterp K (e K) tm = e K (i + 1) := dyadicInterp_node K (e K) (i + 1)
        have hcell2a : ((i + 1 : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ K ≤ t₂ := hmid.le
        have hcell2b : t₂ ≤ ((i + 1 + 1 : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ K := by
          have h2 : i + 1 + 1 = i + 2 := by ring
          rwa [h2]
        have h1 : |dyadicInterp K (e K) tm - dyadicInterp K (e K) t₁| ≤
            (2 : ℝ) ^ K * (2 * B) * (tm - t₁) := by
          rw [htm_val, dyadicInterp_of_mem_Icc hi_le hi_lt.le]
          dsimp [tm]
          have h1_eq : (2 : ℝ) ^ K * (((i + 1 : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ K - t₁) =
              1 - (t₁ * (2 : ℝ) ^ K - (i : ℝ)) := by
            have hcancel : (2 : ℝ) ^ K * (2 : ℝ)⁻¹ ^ K = 1 := by
              rw [← mul_pow, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow]
            push_cast
            calc
              (2 : ℝ) ^ K * (((i : ℝ) + 1) * (2 : ℝ)⁻¹ ^ K - t₁)
                = ((i : ℝ) + 1) * ((2 : ℝ) ^ K * (2 : ℝ)⁻¹ ^ K) - t₁ * (2 : ℝ) ^ K := by ring
              _ = ((i : ℝ) + 1) * 1 - t₁ * (2 : ℝ) ^ K := by rw [hcancel]
              _ = 1 - (t₁ * (2 : ℝ) ^ K - (i : ℝ)) := by ring
          have heq : e K (i + 1) -
              (e K i + (t₁ * (2 : ℝ) ^ K - (i : ℝ)) * (e K (i + 1) - e K i)) =
              (2 : ℝ) ^ K * (e K (i + 1) - e K i) *
                (((i + 1 : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ K - t₁) := by
            calc
              e K (i + 1) - (e K i + (t₁ * (2 : ℝ) ^ K - (i : ℝ)) * (e K (i + 1) - e K i))
                = (1 - (t₁ * (2 : ℝ) ^ K - (i : ℝ))) * (e K (i + 1) - e K i) := by ring
              _ = (2 : ℝ) ^ K * (((i + 1 : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ K - t₁) *
                    (e K (i + 1) - e K i) := by rw [h1_eq]
              _ = (2 : ℝ) ^ K * (e K (i + 1) - e K i) *
                    (((i + 1 : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ K - t₁) := by ring
          rw [heq, abs_mul, abs_mul, abs_of_pos hpow, abs_of_nonneg (sub_nonneg.mpr hi_lt.le)]
          nlinarith [hslope i, mul_nonneg hpow.le (sub_nonneg.mpr hi_lt.le)]
        have h2 : |dyadicInterp K (e K) t₂ - dyadicInterp K (e K) tm| ≤
            (2 : ℝ) ^ K * (2 * B) * (t₂ - tm) := by
          rw [dyadicInterp_of_mem_Icc hcell2a hcell2b, htm_val]
          dsimp [tm]
          have heq : (e K (i + 1) + (t₂ * (2 : ℝ) ^ K - ((i + 1 : ℤ) : ℝ)) *
              (e K (i + 1 + 1) - e K (i + 1))) - e K (i + 1) =
              (2 : ℝ) ^ K * (e K (i + 1 + 1) - e K (i + 1)) *
                (t₂ - ((i + 1 : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ K) := by
            have hcancel : (2 : ℝ) ^ K * (2 : ℝ)⁻¹ ^ K = 1 := by
              rw [← mul_pow, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow]
            calc
              e K (i + 1) + (t₂ * (2 : ℝ) ^ K - ((i + 1 : ℤ) : ℝ)) *
                  (e K (i + 1 + 1) - e K (i + 1)) - e K (i + 1)
                = (t₂ * (2 : ℝ) ^ K - ((i + 1 : ℤ) : ℝ) * ((2 : ℝ) ^ K * (2 : ℝ)⁻¹ ^ K)) *
                    (e K (i + 1 + 1) - e K (i + 1)) := by rw [hcancel]; ring
              _ = (2 : ℝ) ^ K * (e K (i + 1 + 1) - e K (i + 1)) *
                    (t₂ - ((i + 1 : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ K) := by ring
          rw [heq, abs_mul, abs_mul, abs_of_pos hpow, abs_of_nonneg (sub_nonneg.mpr hmid.le)]
          nlinarith [hslope (i + 1), mul_nonneg hpow.le (sub_nonneg.mpr hmid.le)]
        have htri := abs_add_le (dyadicInterp K (e K) t₂ - dyadicInterp K (e K) tm)
          (dyadicInterp K (e K) tm - dyadicInterp K (e K) t₁)
        rw [sub_add_sub_cancel] at htri
        rw [abs_of_nonneg (sub_nonneg.mpr h12)]
        dsimp [L]
        nlinarith [sub_nonneg.mpr h12]
    · have ht2_lb : ((i - 1 : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ K ≤ t₂ := by
        have hstep : (i : ℝ) * (2 : ℝ)⁻¹ ^ K - (2 : ℝ)⁻¹ ^ K =
            ((i - 1 : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ K := by push_cast; ring
        have hd : t₁ - t₂ ≤ (2 : ℝ)⁻¹ ^ K := by
          have ha : |t₂ - t₁| = t₁ - t₂ := by
            rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h21)]
          linarith
        linarith
      by_cases hmid : (i : ℝ) * (2 : ℝ)⁻¹ ^ K ≤ t₂
      · rw [dyadicInterp_of_mem_Icc hmid (le_trans h21 hi_lt.le),
          dyadicInterp_of_mem_Icc hi_le hi_lt.le]
        have heq : (e K i + (t₂ * (2 : ℝ) ^ K - (i : ℝ)) * (e K (i + 1) - e K i)) -
            (e K i + (t₁ * (2 : ℝ) ^ K - (i : ℝ)) * (e K (i + 1) - e K i)) =
            (2 : ℝ) ^ K * (e K (i + 1) - e K i) * (t₂ - t₁) := by ring
        rw [heq, abs_mul, abs_mul, abs_of_pos hpow]
        dsimp [L]
        nlinarith [hslope i, abs_nonneg (t₂ - t₁), mul_nonneg hpow.le (abs_nonneg (t₂ - t₁))]
      · push Not at hmid
        let tm : ℝ := (i : ℝ) * (2 : ℝ)⁻¹ ^ K
        have htm_val : dyadicInterp K (e K) tm = e K i := dyadicInterp_node K (e K) i
        have hcell1b : t₂ ≤ ((i - 1 + 1 : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ K := by
          have hm1 : i - 1 + 1 = i := by ring
          rw [hm1]; exact hmid.le
        have h1 : |dyadicInterp K (e K) t₁ - dyadicInterp K (e K) tm| ≤
            (2 : ℝ) ^ K * (2 * B) * (t₁ - tm) := by
          rw [dyadicInterp_of_mem_Icc hi_le hi_lt.le, htm_val]
          dsimp [tm]
          have heq : (e K i + (t₁ * (2 : ℝ) ^ K - (i : ℝ)) * (e K (i + 1) - e K i)) - e K i =
              (2 : ℝ) ^ K * (e K (i + 1) - e K i) * (t₁ - (i : ℝ) * (2 : ℝ)⁻¹ ^ K) := by
            have hcancel : (2 : ℝ) ^ K * (2 : ℝ)⁻¹ ^ K = 1 := by
              rw [← mul_pow, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow]
            calc
              e K i + (t₁ * (2 : ℝ) ^ K - (i : ℝ)) * (e K (i + 1) - e K i) - e K i
                = (t₁ * (2 : ℝ) ^ K - (i : ℝ) * ((2 : ℝ) ^ K * (2 : ℝ)⁻¹ ^ K)) *
                    (e K (i + 1) - e K i) := by rw [hcancel]; ring
              _ = (2 : ℝ) ^ K * (e K (i + 1) - e K i) *
                    (t₁ - (i : ℝ) * (2 : ℝ)⁻¹ ^ K) := by ring
          rw [heq, abs_mul, abs_mul, abs_of_pos hpow, abs_of_nonneg (sub_nonneg.mpr hi_le)]
          nlinarith [hslope i, mul_nonneg hpow.le (sub_nonneg.mpr hi_le)]
        have h2 : |dyadicInterp K (e K) tm - dyadicInterp K (e K) t₂| ≤
            (2 : ℝ) ^ K * (2 * B) * (tm - t₂) := by
          rw [htm_val, dyadicInterp_of_mem_Icc ht2_lb hcell1b]
          dsimp [tm]
          have hm1 : i - 1 + 1 = i := by ring
          have h1_eq : (2 : ℝ) ^ K * ((i : ℝ) * (2 : ℝ)⁻¹ ^ K - t₂) =
              1 - (t₂ * (2 : ℝ) ^ K - ((i - 1 : ℤ) : ℝ)) := by
            have hcancel : (2 : ℝ) ^ K * (2 : ℝ)⁻¹ ^ K = 1 := by
              rw [← mul_pow, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow]
            push_cast
            calc
              (2 : ℝ) ^ K * ((i : ℝ) * (2 : ℝ)⁻¹ ^ K - t₂)
                = (i : ℝ) * ((2 : ℝ) ^ K * (2 : ℝ)⁻¹ ^ K) - t₂ * (2 : ℝ) ^ K := by ring
              _ = (i : ℝ) * 1 - t₂ * (2 : ℝ) ^ K := by rw [hcancel]
              _ = 1 - (t₂ * (2 : ℝ) ^ K - ((i : ℝ) - 1)) := by ring
          have heq : e K i - (e K (i - 1) + (t₂ * (2 : ℝ) ^ K - ((i - 1 : ℤ) : ℝ)) *
              (e K (i - 1 + 1) - e K (i - 1))) =
              (2 : ℝ) ^ K * (e K (i - 1 + 1) - e K (i - 1)) *
                ((i : ℝ) * (2 : ℝ)⁻¹ ^ K - t₂) := by
            rw [hm1]
            calc
              e K i - (e K (i - 1) + (t₂ * (2 : ℝ) ^ K - ((i - 1 : ℤ) : ℝ)) *
                  (e K i - e K (i - 1)))
                = (1 - (t₂ * (2 : ℝ) ^ K - ((i - 1 : ℤ) : ℝ))) * (e K i - e K (i - 1)) := by ring
              _ = (2 : ℝ) ^ K * ((i : ℝ) * (2 : ℝ)⁻¹ ^ K - t₂) * (e K i - e K (i - 1)) := by
                rw [h1_eq]
              _ = (2 : ℝ) ^ K * (e K i - e K (i - 1)) * ((i : ℝ) * (2 : ℝ)⁻¹ ^ K - t₂) := by ring
          rw [heq, abs_mul, abs_mul, abs_of_pos hpow, abs_of_nonneg (sub_nonneg.mpr hmid.le)]
          nlinarith [hslope (i - 1), mul_nonneg hpow.le (sub_nonneg.mpr hmid.le)]
        have htri := abs_add_le (dyadicInterp K (e K) t₁ - dyadicInterp K (e K) tm)
          (dyadicInterp K (e K) tm - dyadicInterp K (e K) t₂)
        rw [sub_add_sub_cancel, abs_sub_comm] at htri
        have ha : |t₂ - t₁| = t₁ - t₂ := by
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h21)]
        rw [ha]
        dsimp [L]
        nlinarith [sub_nonneg.mpr h21]
  have hd1 := hK0 t₁
  have hd2 := hK0 t₂
  rw [Real.dist_eq, abs_sub_comm] at hd1
  rw [Real.dist_eq] at hd2
  have hL_bd : L * |t₂ - t₁| < ε / 3 := by
    have hmul := mul_lt_mul_of_pos_left hdist2 hL_pos
    rwa [mul_div_cancel₀ _ hL_pos.ne'] at hmul
  have htri1 := abs_add_le (V t₂ - dyadicInterp K (e K) t₂)
    (dyadicInterp K (e K) t₂ - V t₁)
  have htri2 := abs_add_le (dyadicInterp K (e K) t₂ - dyadicInterp K (e K) t₁)
    (dyadicInterp K (e K) t₁ - V t₁)
  rw [sub_add_sub_cancel] at htri1 htri2
  rw [Real.dist_eq, abs_sub_comm]
  linarith

private lemma fourPoint_scaled_fwdDiff_level_bound {ω : ℝ} (hω0 : 0 < ω) {u : ℤ → ℝ}
    {C : ℝ} (hC0 : 0 ≤ C) (hu : ∀ i, |u i| ≤ C) {V : ℝ → ℝ}
    (hV_fl : TendstoUniformly
      (fun k (t : ℝ) ↦ (2 : ℝ) ^ k * fwdDiff ((fourPointOp ω)^[k] u) ⌊t * (2 : ℝ) ^ k⌋)
      V atTop) :
    ∃ B_d : ℝ, 0 < B_d ∧ (∀ t : ℝ, |V t| ≤ B_d) ∧
      (∀ (k : ℕ) (i : ℤ), |(2 : ℝ) ^ k * fwdDiff ((fourPointOp ω)^[k] u) i| ≤ B_d) := by
  have hdiff1_le : ∀ {v : ℤ → ℝ} {B : ℝ}, (∀ i : ℤ, |v i| ≤ B) →
      ∀ n : ℤ, |diff1Op ω v n| ≤ (1 / 2 + 2 * ω) * B := by
    intro v B hv n
    rcases Int.even_or_odd' n with ⟨i, rfl | rfl⟩
    · rw [diff1Op_even]
      have ha := abs_sub (ω * v (i - 1) + (1 / 2) * v i) (ω * v (i + 1))
      have hb := abs_add_le (ω * v (i - 1)) ((1 / 2) * v i)
      simp only [abs_mul, abs_of_pos hω0,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at ha hb
      nlinarith [hv (i - 1), hv i, hv (i + 1)]
    · rw [diff1Op_odd]
      have ha := abs_add_le ((-ω) * v (i - 1) + (1 / 2) * v i) (ω * v (i + 1))
      have hb := abs_add_le ((-ω) * v (i - 1)) ((1 / 2) * v i)
      simp only [abs_mul, abs_neg, abs_of_pos hω0,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at ha hb
      nlinarith [hv (i - 1), hv i, hv (i + 1)]
  have hraw : ∀ k i,
      |(2 : ℝ) ^ k * fwdDiff ((fourPointOp ω)^[k] u) i| ≤ (1 + 4 * ω) ^ k * (2 * C) := by
    intro k i
    induction k generalizing i with
    | zero =>
      simp only [pow_zero, one_mul, Function.iterate_zero_apply, fwdDiff_apply]
      linarith [abs_sub (u (i + 1)) (u i), hu (i + 1), hu i]
    | succ k ih =>
      rw [scaled_fwdDiff_iterate_fourPointOp, scaledDerivOp_apply]
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), pow_succ']
      have h1 := hdiff1_le ih i
      nlinarith
  have hfl1 := Metric.tendstoUniformly_iff.mp hV_fl 1 zero_lt_one
  rw [Filter.eventually_atTop] at hfl1
  obtain ⟨K0, hK0⟩ := hfl1
  let B_d : ℝ := 2 + (1 + 4 * ω) ^ K0 * (2 * C)
  have hBd_pos : 0 < B_d := by dsimp [B_d]; positivity
  have hV_bd : ∀ t : ℝ, |V t| ≤ 1 + (1 + 4 * ω) ^ K0 * (2 * C) := by
    intro t
    have hd := hK0 K0 le_rfl t
    rw [Real.dist_eq] at hd
    have h1 := abs_sub_abs_le_abs_sub (V t)
      ((2 : ℝ) ^ K0 * fwdDiff ((fourPointOp ω)^[K0] u) ⌊t * (2 : ℝ) ^ K0⌋)
    linarith [hraw K0 ⌊t * (2 : ℝ) ^ K0⌋]
  refine ⟨B_d, hBd_pos, fun t ↦ by dsimp [B_d]; linarith [hV_bd t], fun k i ↦ ?_⟩
  by_cases hk : K0 ≤ k
  · set t : ℝ := (i : ℝ) * (2 : ℝ)⁻¹ ^ k
    have hfl : ⌊t * (2 : ℝ) ^ k⌋ = i := by
      have hmul : t * (2 : ℝ) ^ k = (i : ℝ) := by
        dsimp [t]
        rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow, mul_one]
      rw [hmul]
      exact Int.floor_eq_iff.mpr ⟨le_rfl, by exact_mod_cast Int.lt_succ i⟩
    have hd := hK0 k hk t
    rw [Real.dist_eq, abs_sub_comm, hfl] at hd
    have h2 := hV_bd t
    calc
      |(2 : ℝ) ^ k * fwdDiff ((fourPointOp ω)^[k] u) i|
        = |((2 : ℝ) ^ k * fwdDiff ((fourPointOp ω)^[k] u) i - V t) + V t| := by ring_nf
      _ ≤ |(2 : ℝ) ^ k * fwdDiff ((fourPointOp ω)^[k] u) i - V t| + |V t| := abs_add_le _ _
      _ ≤ 1 + (1 + (1 + 4 * ω) ^ K0 * (2 * C)) := add_le_add hd.le h2
      _ = B_d := by dsimp [B_d]; ring
  · push Not at hk
    have hpow : (1 + 4 * ω) ^ k ≤ (1 + 4 * ω) ^ K0 :=
      pow_le_pow_right₀ (by linarith) hk.le
    have hmul : (1 + 4 * ω) ^ k * (2 * C) ≤ (1 + 4 * ω) ^ K0 * (2 * C) :=
      mul_le_mul_of_nonneg_right hpow (by positivity)
    exact le_trans (hraw k i) (by dsimp [B_d]; linarith)

private lemma fourPoint_iterate_abs_le {ω : ℝ} (hω0 : 0 < ω) (hω1 : ω < 1 / 8)
    {u : ℤ → ℝ} {C : ℝ} (hC0 : 0 ≤ C) (hu : ∀ i, |u i| ≤ C) (k : ℕ) (i : ℤ) :
    |((fourPointOp ω)^[k] u) i| ≤ (2 : ℝ) ^ k * C := by
  induction k generalizing i with
  | zero => simpa using hu i
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    rcases Int.even_or_odd' i with ⟨r, rfl | rfl⟩
    · rw [fourPointOp_even]
      calc
        |((fourPointOp ω)^[k] u) r| ≤ (2 : ℝ) ^ k * C := ih r
        _ ≤ (2 : ℝ) ^ (k + 1) * C := by
          rw [pow_succ']; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k]
    · rw [fourPointOp_odd]
      have htri :
          |(-ω) * ((fourPointOp ω)^[k] u) (r - 1) + (1 / 2 + ω) * ((fourPointOp ω)^[k] u) r +
              (1 / 2 + ω) * ((fourPointOp ω)^[k] u) (r + 1) -
              ω * ((fourPointOp ω)^[k] u) (r + 2)| ≤
            ω * |((fourPointOp ω)^[k] u) (r - 1)| +
              (1 / 2 + ω) * |((fourPointOp ω)^[k] u) r| +
              (1 / 2 + ω) * |((fourPointOp ω)^[k] u) (r + 1)| +
              ω * |((fourPointOp ω)^[k] u) (r + 2)| := by
        have h1 := abs_sub
          ((-ω) * ((fourPointOp ω)^[k] u) (r - 1) + (1 / 2 + ω) * ((fourPointOp ω)^[k] u) r +
            (1 / 2 + ω) * ((fourPointOp ω)^[k] u) (r + 1))
          (ω * ((fourPointOp ω)^[k] u) (r + 2))
        have h2 := abs_add_le
          ((-ω) * ((fourPointOp ω)^[k] u) (r - 1) + (1 / 2 + ω) * ((fourPointOp ω)^[k] u) r)
          ((1 / 2 + ω) * ((fourPointOp ω)^[k] u) (r + 1))
        have h3 := abs_add_le
          ((-ω) * ((fourPointOp ω)^[k] u) (r - 1)) ((1 / 2 + ω) * ((fourPointOp ω)^[k] u) r)
        simp only [abs_mul, abs_neg, abs_of_pos hω0,
          abs_of_pos (by linarith : 0 < 1 / 2 + ω)] at h1 h2 h3
        linarith
      have h2k : (2 : ℝ) ^ (k + 1) * C = 2 * ((2 : ℝ) ^ k * C) := by rw [pow_succ']; ring
      have h2k0 : 0 ≤ (2 : ℝ) ^ k * C := mul_nonneg (by positivity) hC0
      have h14w : 1 + 4 * ω ≤ 2 := by linarith
      nlinarith [ih (r - 1), ih r, ih (r + 1), ih (r + 2)]

private lemma horizOffset_scaled_limit_aux {ω : ℝ} (hω0 : 0 < ω) (hω1 : ω < 1 / 8)
    {u : ℤ → ℝ} {V : ℝ → ℝ}
    (hV_fl : TendstoUniformly
      (fun k (t : ℝ) ↦ (2 : ℝ) ^ k * fwdDiff ((fourPointOp ω)^[k] u) ⌊t * (2 : ℝ) ^ k⌋)
      V atTop)
    (hV_uc : UniformContinuous V) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ i : ℤ,
      |(2 : ℝ) ^ k * ((1 / 2) * fwdDiff ((fourPointOp ω)^[k] u) i -
          ω * fwdDiff ((fourPointOp ω)^[k] u) (i + 1) +
          ω * fwdDiff ((fourPointOp ω)^[k] u) (i - 1)) -
        (1 / 2) * V ((i : ℝ) * (2 : ℝ)⁻¹ ^ k)| < δ := by
  have hfl := Metric.tendstoUniformly_iff.mp hV_fl (δ / 2) (half_pos hδ)
  rw [Filter.eventually_atTop] at hfl
  obtain ⟨Kd, hKd⟩ := hfl
  rw [Metric.uniformContinuous_iff] at hV_uc
  obtain ⟨η, hη_pos, hη⟩ := hV_uc (δ / 2) (half_pos hδ)
  obtain ⟨Ke, hKe⟩ := exists_pow_lt_of_lt_one hη_pos (by norm_num : (2 : ℝ)⁻¹ < 1)
  refine ⟨max Kd Ke, fun k hk i ↦ ?_⟩
  have hkd : Kd ≤ k := le_trans (le_max_left _ _) hk
  have hke : Ke ≤ k := le_trans (le_max_right _ _) hk
  have h2k_lt : (2 : ℝ)⁻¹ ^ k < η :=
    lt_of_le_of_lt (pow_le_pow_of_le_one (by positivity) (by norm_num) hke) hKe
  set t : ℝ := (i : ℝ) * (2 : ℝ)⁻¹ ^ k
  have h_d_t : ∀ r : ℤ, |r| ≤ 1 →
      |(2 : ℝ) ^ k * fwdDiff ((fourPointOp ω)^[k] u) (i + r) - V t| < δ := by
    intro r hr
    set tr : ℝ := ((i + r : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ k
    have hfl_sh : ⌊tr * (2 : ℝ) ^ k⌋ = i + r := by
      have hmul : tr * (2 : ℝ) ^ k = ((i + r : ℤ) : ℝ) := by
        dsimp [tr]
        rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow, mul_one]
      rw [hmul]
      exact Int.floor_eq_iff.mpr ⟨le_rfl, by exact_mod_cast Int.lt_succ (i + r)⟩
    have hd1 := hKd k hkd tr
    rw [Real.dist_eq, abs_sub_comm, hfl_sh] at hd1
    have htr_dist : dist tr t < η := by
      rw [Real.dist_eq]
      have heq : tr - t = (r : ℝ) * (2 : ℝ)⁻¹ ^ k := by dsimp [tr, t]; push_cast; ring
      rw [heq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k)]
      have hr' : |(r : ℝ)| ≤ 1 := by exact_mod_cast hr
      calc
        |(r : ℝ)| * (2 : ℝ)⁻¹ ^ k ≤ 1 * (2 : ℝ)⁻¹ ^ k :=
          mul_le_mul_of_nonneg_right hr' (by positivity)
        _ = (2 : ℝ)⁻¹ ^ k := one_mul _
        _ < η := h2k_lt
    have hd2 := hη htr_dist
    rw [Real.dist_eq] at hd2
    have htri := abs_add_le
      ((2 : ℝ) ^ k * fwdDiff ((fourPointOp ω)^[k] u) (i + r) - V tr) (V tr - V t)
    rw [sub_add_sub_cancel] at htri
    linarith
  have h0 := h_d_t 0 (by norm_num)
  have hp := h_d_t 1 (by norm_num)
  have hm := h_d_t (-1) (by norm_num)
  simp only [add_zero, ← sub_eq_add_neg] at h0 hm
  set d0 := (2 : ℝ) ^ k * fwdDiff ((fourPointOp ω)^[k] u) i - V t
  set dp := (2 : ℝ) ^ k * fwdDiff ((fourPointOp ω)^[k] u) (i + 1) - V t
  set dm := (2 : ℝ) ^ k * fwdDiff ((fourPointOp ω)^[k] u) (i - 1) - V t
  have hid : (2 : ℝ) ^ k * ((1 / 2) * fwdDiff ((fourPointOp ω)^[k] u) i -
        ω * fwdDiff ((fourPointOp ω)^[k] u) (i + 1) +
        ω * fwdDiff ((fourPointOp ω)^[k] u) (i - 1)) - (1 / 2) * V t =
      (1 / 2) * d0 - ω * dp + ω * dm := by
    dsimp [d0, dp, dm]; ring
  rw [hid]
  have ht1 := abs_add_le ((1 / 2) * d0 - ω * dp) (ω * dm)
  have ht2 := abs_sub ((1 / 2) * d0) (ω * dp)
  simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    abs_of_pos hω0] at ht1 ht2
  have hsum_le : (1 / 2) * |d0| + ω * |dp| + ω * |dm| < (1 / 2 + 2 * ω) * δ := by nlinarith
  nlinarith

private lemma scaled_correction_unif_of_bounds {ω : ℝ} (hω : ω ∈ Set.Ioo (0 : ℝ) (1 / 8))
    {P₀ : ℤ → ExpHeis3} {X Y : ℝ → ℝ}
    (hx_eq : ∀ k, (fun j ↦ (heisIter ω k P₀ j).x) = (fourPointOp ω)^[k] (fun j ↦ (P₀ j).x))
    (hy_eq : ∀ k, (fun j ↦ (heisIter ω k P₀ j).y) = (fourPointOp ω)^[k] (fun j ↦ (P₀ j).y))
    (hX_node : ∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ i : ℤ,
      |((fourPointOp ω)^[k] (fun j ↦ (P₀ j).x)) i - X ((i : ℝ) * (2 : ℝ)⁻¹ ^ k)| < ε)
    (hY_node : ∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ i : ℤ,
      |((fourPointOp ω)^[k] (fun j ↦ (P₀ j).y)) i - Y ((i : ℝ) * (2 : ℝ)⁻¹ ^ k)| < ε)
    (hX_fl : TendstoUniformly
      (fun k (t : ℝ) ↦
        (2 : ℝ) ^ k * fwdDiff ((fourPointOp ω)^[k] (fun j ↦ (P₀ j).x)) ⌊t * (2 : ℝ) ^ k⌋)
      (deriv X) atTop)
    (hY_fl : TendstoUniformly
      (fun k (t : ℝ) ↦
        (2 : ℝ) ^ k * fwdDiff ((fourPointOp ω)^[k] (fun j ↦ (P₀ j).y)) ⌊t * (2 : ℝ) ^ k⌋)
      (deriv Y) atTop)
    (hDX_uc : UniformContinuous (deriv X)) (hDY_uc : UniformContinuous (deriv Y))
    {B_dx B_dy C₀ : ℝ} (hBdx_pos : 0 < B_dx)
    (hDX_bd : ∀ t : ℝ, |deriv X t| ≤ B_dx) (hDY_bd : ∀ t : ℝ, |deriv Y t| ≤ B_dy)
    (hC₀ : ∀ (k : ℕ) (i : ℤ), |(heisIter ω k P₀ i).x| + |(heisIter ω k P₀ i).y| ≤ C₀) :
    ∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ i : ℤ,
      |scaledCorrection ω P₀ k i - forcingLimitFn X Y ((i : ℝ) * (2 : ℝ)⁻¹ ^ k)| < ε := by
  intro ε hε
  let M_d : ℝ := max B_dx B_dy
  let M_xy : ℝ := max C₀ 1
  have hM_d_pos : 0 < M_d := lt_of_lt_of_le hBdx_pos (le_max_left _ _)
  have hM_xy_pos : 0 < M_xy := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let δ₁ := ε / (2 * M_d)
  let δ₂ := ε / (2 * M_xy)
  have hδ₁ : 0 < δ₁ := div_pos hε (by positivity)
  have hδ₂ : 0 < δ₂ := div_pos hε (by positivity)
  obtain ⟨Kx, hKx⟩ := hX_node δ₁ hδ₁
  obtain ⟨Ky, hKy⟩ := hY_node δ₁ hδ₁
  obtain ⟨Ka, hKa⟩ := horizOffset_scaled_limit_aux hω.1 hω.2 hX_fl hDX_uc hδ₂
  obtain ⟨Kb, hKb⟩ := horizOffset_scaled_limit_aux hω.1 hω.2 hY_fl hDY_uc hδ₂
  refine ⟨max (max Kx Ky) (max Ka Kb), fun k hk i ↦ ?_⟩
  have hkx : Kx ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk
  have hky : Ky ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk
  have hka : Ka ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk
  have hkb : Kb ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk
  set t : ℝ := (i : ℝ) * (2 : ℝ)⁻¹ ^ k
  have h_a_lim : |(2 : ℝ) ^ k * horizOffsetX ω (heisIter ω k P₀) i - (1 / 2) * deriv X t| < δ₂ := by
    rw [horizOffsetX_eq_diff, hx_eq k]; exact hKa k hka i
  have h_b_lim : |(2 : ℝ) ^ k * horizOffsetY ω (heisIter ω k P₀) i - (1 / 2) * deriv Y t| < δ₂ := by
    rw [horizOffsetY_eq_diff, hy_eq k]; exact hKb k hkb i
  have hx_lim : |(heisIter ω k P₀ i).x - X t| < δ₁ := by
    have h1 := hKx k hkx i; rwa [← hx_eq] at h1
  have hy_lim : |(heisIter ω k P₀ i).y - Y t| < δ₁ := by
    have h1 := hKy k hky i; rwa [← hy_eq] at h1
  set xk := (heisIter ω k P₀ i).x
  set yk := (heisIter ω k P₀ i).y
  set ak := (2 : ℝ) ^ k * horizOffsetX ω (heisIter ω k P₀) i
  set bk := (2 : ℝ) ^ k * horizOffsetY ω (heisIter ω k P₀) i
  have hF_alg : scaledCorrection ω P₀ k i - forcingLimitFn X Y t =
      (1 / 2) * (xk * (bk - (1 / 2) * deriv Y t) + (xk - X t) * ((1 / 2) * deriv Y t) -
        (yk * (ak - (1 / 2) * deriv X t) + (yk - Y t) * ((1 / 2) * deriv X t))) := by
    rw [scaledCorrection, heisCorrection_def, forcingLimitFn]
    dsimp [xk, yk, ak, bk]
    ring
  rw [hF_alg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hxy_k := hC₀ k i
  have hx_le_M : |xk| ≤ M_xy := le_trans (by linarith [abs_nonneg yk]) (le_max_left _ _)
  have hy_le_M : |yk| ≤ M_xy := le_trans (by linarith [abs_nonneg xk]) (le_max_left _ _)
  have hdy_le_M : (1 / 2 : ℝ) * |deriv Y t| ≤ M_d := by
    have h1 := hDY_bd t
    have h2 : B_dy ≤ M_d := le_max_right B_dx B_dy
    linarith [abs_nonneg (deriv Y t)]
  have hdx_le_M : (1 / 2 : ℝ) * |deriv X t| ≤ M_d := by
    have h1 := hDX_bd t
    have h2 : B_dx ≤ M_d := le_max_left B_dx B_dy
    linarith [abs_nonneg (deriv X t)]
  have hb1 : M_xy * |bk - (1 / 2) * deriv Y t| < ε / 2 := by
    have hm := mul_lt_mul_of_pos_left h_b_lim hM_xy_pos
    have hcancel : M_xy * δ₂ = ε / 2 := by
      calc M_xy * δ₂ = (M_xy / M_xy) * (ε / 2) := by dsimp [δ₂]; ring
        _ = ε / 2 := by rw [div_self hM_xy_pos.ne', one_mul]
    exact hm.trans_eq hcancel
  have hb2 : |xk - X t| * M_d < ε / 2 := by
    have hm := mul_lt_mul_of_pos_right hx_lim hM_d_pos
    have hcancel : δ₁ * M_d = ε / 2 := by
      calc δ₁ * M_d = (M_d / M_d) * (ε / 2) := by dsimp [δ₁]; ring
        _ = ε / 2 := by rw [div_self hM_d_pos.ne', one_mul]
    exact hm.trans_eq hcancel
  have hb3 : M_xy * |ak - (1 / 2) * deriv X t| < ε / 2 := by
    have hm := mul_lt_mul_of_pos_left h_a_lim hM_xy_pos
    have hcancel : M_xy * δ₂ = ε / 2 := by
      calc M_xy * δ₂ = (M_xy / M_xy) * (ε / 2) := by dsimp [δ₂]; ring
        _ = ε / 2 := by rw [div_self hM_xy_pos.ne', one_mul]
    exact hm.trans_eq hcancel
  have hb4 : |yk - Y t| * M_d < ε / 2 := by
    have hm := mul_lt_mul_of_pos_right hy_lim hM_d_pos
    have hcancel : δ₁ * M_d = ε / 2 := by
      calc δ₁ * M_d = (M_d / M_d) * (ε / 2) := by dsimp [δ₁]; ring
        _ = ε / 2 := by rw [div_self hM_d_pos.ne', one_mul]
    exact hm.trans_eq hcancel
  have ht1 := abs_sub (xk * (bk - (1 / 2) * deriv Y t) + (xk - X t) * ((1 / 2) * deriv Y t))
    (yk * (ak - (1 / 2) * deriv X t) + (yk - Y t) * ((1 / 2) * deriv X t))
  have ht2 := abs_add_le (xk * (bk - (1 / 2) * deriv Y t)) ((xk - X t) * ((1 / 2) * deriv Y t))
  have ht3 := abs_add_le (yk * (ak - (1 / 2) * deriv X t)) ((yk - Y t) * ((1 / 2) * deriv X t))
  simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at ht2 ht3
  have hp1 : |xk| * |bk - (1 / 2) * deriv Y t| < ε / 2 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hx_le_M (abs_nonneg _)) hb1
  have hp2 : |xk - X t| * ((1 / 2 : ℝ) * |deriv Y t|) < ε / 2 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hdy_le_M (abs_nonneg _)) hb2
  have hp3 : |yk| * |ak - (1 / 2) * deriv X t| < ε / 2 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hy_le_M (abs_nonneg _)) hb3
  have hp4 : |yk - Y t| * ((1 / 2 : ℝ) * |deriv X t|) < ε / 2 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hdx_le_M (abs_nonneg _)) hb4
  linarith

private lemma scaled_correction_sup_tendsto {ω : ℝ} {P₀ : ℤ → ExpHeis3} {X Y : ℝ → ℝ}
    (hX_cont : Continuous X) (hY_cont : Continuous Y)
    (hDX_cont : Continuous (deriv X)) (hDY_cont : Continuous (deriv Y))
    {BX BY B_dx B_dy M_star : ℝ} (hBX_nonneg : 0 ≤ BX) (hBY_nonneg : 0 ≤ BY)
    (hBX : ∀ t : ℝ, |X t| ≤ BX) (hBY : ∀ t : ℝ, |Y t| ≤ BY)
    (hDX_bd : ∀ t : ℝ, |deriv X t| ≤ B_dx) (hDY_bd : ∀ t : ℝ, |deriv Y t| ≤ B_dy)
    (hF_bound : ∀ (k : ℕ) (i : ℤ), |scaledCorrection ω P₀ k i| ≤ M_star)
    (hF_unif : ∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ i : ℤ,
      |scaledCorrection ω P₀ k i - forcingLimitFn X Y ((i : ℝ) * (2 : ℝ)⁻¹ ^ k)| < ε) :
    Tendsto (fun k ↦ ⨆ i : ℤ, |scaledCorrection ω P₀ k i|)
      atTop (𝓝 (⨆ t : ℝ, |forcingLimitFn X Y t|)) := by
  have hf_bdd : BddAbove (Set.range fun t : ℝ ↦ |forcingLimitFn X Y t|) := by
    refine ⟨(1 / 4) * (BX * B_dy + BY * B_dx), ?_⟩
    rintro _ ⟨t, rfl⟩
    dsimp only
    rw [forcingLimitFn_def, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    have htri := abs_sub (X t * deriv Y t) (Y t * deriv X t)
    rw [abs_mul, abs_mul] at htri
    have h1 : |X t| * |deriv Y t| ≤ BX * B_dy :=
      mul_le_mul (hBX t) (hDY_bd t) (abs_nonneg _) hBX_nonneg
    have h2 : |Y t| * |deriv X t| ≤ BY * B_dx :=
      mul_le_mul (hBY t) (hDX_bd t) (abs_nonneg _) hBY_nonneg
    linarith
  have hF_bdd : ∀ k : ℕ, BddAbove (Set.range fun i : ℤ ↦ |scaledCorrection ω P₀ k i|) :=
    fun k ↦ ⟨M_star, by rintro _ ⟨i, rfl⟩; exact hF_bound k i⟩
  have hf_cont : Continuous (forcingLimitFn X Y) := by
    have hf_eq : forcingLimitFn X Y =
        fun t ↦ (1 / 4 : ℝ) * (X t * deriv Y t - Y t * deriv X t) :=
      funext (forcingLimitFn_def X Y)
    rw [hf_eq]
    fun_prop
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K₁, hK₁⟩ := hF_unif (ε / 2) (by positivity)
  obtain ⟨t₀, ht₀⟩ := exists_lt_of_lt_ciSup
    (by linarith : (⨆ t : ℝ, |forcingLimitFn X Y t|) - ε / 3 < ⨆ t : ℝ, |forcingLimitFn X Y t|)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hf_cont.continuousAt (ε / 3) (by positivity)
  obtain ⟨K₂, hK₂⟩ := exists_pow_lt_of_lt_one hδ_pos (by norm_num : (2 : ℝ)⁻¹ < 1)
  obtain ⟨K₃, hK₃⟩ := hF_unif (ε / 3) (by positivity)
  refine ⟨max (max K₁ K₂) K₃, fun k hk ↦ ?_⟩
  have hk1 : K₁ ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk
  have hk2 : K₂ ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk
  have hk3 : K₃ ≤ k := le_trans (le_max_right _ _) hk
  have hupper : ⨆ i : ℤ, |scaledCorrection ω P₀ k i| ≤
      (⨆ t : ℝ, |forcingLimitFn X Y t|) + ε / 2 := by
    refine ciSup_le fun i ↦ ?_
    have h1 := hK₁ k hk1 i
    have h2 : |forcingLimitFn X Y ((i : ℝ) * (2 : ℝ)⁻¹ ^ k)| ≤ ⨆ t : ℝ, |forcingLimitFn X Y t| :=
      le_ciSup hf_bdd ((i : ℝ) * (2 : ℝ)⁻¹ ^ k)
    linarith [abs_sub_abs_le_abs_sub (scaledCorrection ω P₀ k i)
      (forcingLimitFn X Y ((i : ℝ) * (2 : ℝ)⁻¹ ^ k))]
  have hlower : (⨆ t : ℝ, |forcingLimitFn X Y t|) - ε < ⨆ i : ℤ, |scaledCorrection ω P₀ k i| := by
    set i : ℤ := ⌊t₀ * (2 : ℝ) ^ k⌋
    have hdist_t : dist ((i : ℝ) * (2 : ℝ)⁻¹ ^ k) t₀ < δ := by
      rw [Real.dist_eq]
      have hinv_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k := by positivity
      have hcancel : (2 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ k = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow]
      have hle1 : (i : ℝ) * (2 : ℝ)⁻¹ ^ k ≤ t₀ := by
        have h1 := mul_le_mul_of_nonneg_right (Int.floor_le (t₀ * (2 : ℝ) ^ k)) hinv_pos.le
        rwa [mul_assoc, hcancel, mul_one] at h1
      have hlt2 : t₀ - (2 : ℝ)⁻¹ ^ k < (i : ℝ) * (2 : ℝ)⁻¹ ^ k := by
        have h1 := mul_lt_mul_of_pos_right (Int.sub_one_lt_floor (t₀ * (2 : ℝ) ^ k)) hinv_pos
        rw [sub_mul, one_mul, mul_assoc, hcancel, mul_one] at h1
        exact h1
      have hpow_le : (2 : ℝ)⁻¹ ^ k ≤ (2 : ℝ)⁻¹ ^ K₂ :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) hk2
      rw [abs_of_nonpos (by linarith)]
      linarith
    have hfc := hδ hdist_t
    rw [Real.dist_eq] at hfc
    have hFc := hK₃ k hk3 i
    have hle_sup : |scaledCorrection ω P₀ k i| ≤ ⨆ j : ℤ, |scaledCorrection ω P₀ k j| :=
      le_ciSup (hF_bdd k) i
    have ha1 := abs_sub_abs_le_abs_sub (forcingLimitFn X Y t₀)
      (forcingLimitFn X Y ((i : ℝ) * (2 : ℝ)⁻¹ ^ k))
    have ha2 := abs_sub_abs_le_abs_sub (forcingLimitFn X Y ((i : ℝ) * (2 : ℝ)⁻¹ ^ k))
      (scaledCorrection ω P₀ k i)
    rw [abs_sub_comm (forcingLimitFn X Y t₀)
      (forcingLimitFn X Y ((i : ℝ) * (2 : ℝ)⁻¹ ^ k))] at ha1
    rw [abs_sub_comm (forcingLimitFn X Y ((i : ℝ) * (2 : ℝ)⁻¹ ^ k))
      (scaledCorrection ω P₀ k i)] at ha2
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Uniform convergence of the scaled correction $F_i^k = 2^k R_i^k$ to
$f(t) = \frac{1}{4}(X(t) Y'(t) - Y(t) X'(t))$ (Lemma 5.4) for every
$\omega \in (0, 1/8)$, together with `TendstoUniformly` linkage of $(X, Y)$ to the horizontal
iterates, convergence $\sup_i |F_i^k| \to \|f\|_\infty$, uniform boundedness of $F_i^k$, $x_i^k$,
$y_i^k$, and geometric decay of $\|\Delta_h P^k\|_\infty$. -/
theorem scaled_correction_tendsto_uniformly (ω : ℝ) (hω : ω ∈ Set.Ioo (0 : ℝ) (1 / 8))
    {P₀ : ℤ → ExpHeis3} {C ε₀ : ℝ} (h : SmallnessHyp P₀ C ε₀) :
    ∃ (X Y : ℝ → ℝ),
      ContDiff ℝ 1 X ∧
      ContDiff ℝ 1 Y ∧
      TendstoUniformly
        (fun k ↦ dyadicInterp k (fun j ↦ (heisIter ω k P₀ j).x)) X atTop ∧
      TendstoUniformly
        (fun k ↦ dyadicInterp k (fun j ↦ (heisIter ω k P₀ j).y)) Y atTop ∧
      TendstoUniformly
        (fun k (t : ℝ) ↦
          (2 : ℝ) ^ k * fwdDiff (fun j ↦ (heisIter ω k P₀ j).x) ⌊t * (2 : ℝ) ^ k⌋)
        (deriv X) atTop ∧
      TendstoUniformly
        (fun k (t : ℝ) ↦
          (2 : ℝ) ^ k * fwdDiff (fun j ↦ (heisIter ω k P₀ j).y) ⌊t * (2 : ℝ) ^ k⌋)
        (deriv Y) atTop ∧
      (∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ i : ℤ,
        |scaledCorrection ω P₀ k i - forcingLimitFn X Y ((i : ℝ) * (2 : ℝ)⁻¹ ^ k)| < ε) ∧
      Tendsto (fun k ↦ ⨆ i : ℤ, |scaledCorrection ω P₀ k i|)
        atTop (𝓝 (⨆ t : ℝ, |forcingLimitFn X Y t|)) ∧
      (∃ M_star : ℝ, 0 ≤ M_star ∧
        ∀ (k : ℕ) (i : ℤ), |scaledCorrection ω P₀ k i| ≤ M_star) ∧
      (∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (k : ℕ) (i : ℤ),
        |(heisIter ω k P₀ i).x| + |(heisIter ω k P₀ i).y| ≤ C₀) ∧
      (∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ (k : ℕ),
        horizDiffBound (heisIter ω k P₀) ≤ C₁ * (2 : ℝ)⁻¹ ^ k) := by
  have hω0 : 0 < ω := hω.1
  have hω1 : ω < 1 / 8 := hω.2
  obtain ⟨VX, X, _, hVX_unif, hVX_fl, _, hX_c1, hX_deriv, ⟨BX, hBX⟩, hX_unif, hX_node⟩ :=
    fourPoint_c1_convergence_of_mem_Ioo hω ⟨C, h.abs_x_le⟩
  obtain ⟨VY, Y, _, hVY_unif, hVY_fl, _, hY_c1, hY_deriv, ⟨BY, hBY⟩, hY_unif, hY_node⟩ :=
    fourPoint_c1_convergence_of_mem_Ioo hω ⟨C, h.abs_y_le⟩
  have hx_eq : ∀ k, (fun j ↦ (heisIter ω k P₀ j).x) =
      (fourPointOp ω)^[k] (fun j ↦ (P₀ j).x) := fun k ↦
    funext fun j ↦ iterate_heisSubdivOp_x ω k P₀ j
  have hy_eq : ∀ k, (fun j ↦ (heisIter ω k P₀ j).y) =
      (fourPointOp ω)^[k] (fun j ↦ (P₀ j).y) := fun k ↦
    funext fun j ↦ iterate_heisSubdivOp_y ω k P₀ j
  have hVX_eq : deriv X = VX := funext hX_deriv
  have hVY_eq : deriv Y = VY := funext hY_deriv
  have hBX_nonneg : 0 ≤ BX := le_trans (abs_nonneg (X 0)) (hBX 0)
  have hBY_nonneg : 0 ≤ BY := le_trans (abs_nonneg (Y 0)) (hBY 0)
  obtain ⟨B_dx, hBdx_pos, hVX_bd, hdx_level⟩ :=
    fourPoint_scaled_fwdDiff_level_bound hω0 h.1 h.abs_x_le hVX_fl
  obtain ⟨B_dy, hBdy_pos, hVY_bd, hdy_level⟩ :=
    fourPoint_scaled_fwdDiff_level_bound hω0 h.1 h.abs_y_le hVY_fl
  have hDX_bd : ∀ t : ℝ, |deriv X t| ≤ B_dx := fun t ↦ by rw [hVX_eq]; exact hVX_bd t
  have hDY_bd : ∀ t : ℝ, |deriv Y t| ≤ B_dy := fun t ↦ by rw [hVY_eq]; exact hVY_bd t
  have hDX_uc : UniformContinuous (deriv X) := by
    rw [hVX_eq]
    exact uniformContinuous_of_tendstoUniformly_dyadicInterp hVX_unif ⟨B_dx, hdx_level⟩
  have hDY_uc : UniformContinuous (deriv Y) := by
    rw [hVY_eq]
    exact uniformContinuous_of_tendstoUniformly_dyadicInterp hVY_unif ⟨B_dy, hdy_level⟩
  obtain ⟨Kx1, hKx1⟩ := hX_node 1 zero_lt_one
  obtain ⟨Ky1, hKy1⟩ := hY_node 1 zero_lt_one
  have hxy_bound : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (k : ℕ) (i : ℤ),
      |(heisIter ω k P₀ i).x| + |(heisIter ω k P₀ i).y| ≤ C₀ := by
    let N := max Kx1 Ky1
    refine ⟨max (BX + BY + 2) (2 * C * (2 : ℝ) ^ N), by positivity, fun k i ↦ ?_⟩
    by_cases hk : N ≤ k
    · have hx1 := hKx1 k (le_trans (le_max_left _ _) hk) i
      have hy1 := hKy1 k (le_trans (le_max_right _ _) hk) i
      rw [← hx_eq] at hx1
      rw [← hy_eq] at hy1
      have hx2 : |(heisIter ω k P₀ i).x| ≤ BX + 1 := by
        linarith [abs_sub_abs_le_abs_sub (heisIter ω k P₀ i).x
          (X ((i : ℝ) * (2 : ℝ)⁻¹ ^ k)), hBX ((i : ℝ) * (2 : ℝ)⁻¹ ^ k)]
      have hy2 : |(heisIter ω k P₀ i).y| ≤ BY + 1 := by
        linarith [abs_sub_abs_le_abs_sub (heisIter ω k P₀ i).y
          (Y ((i : ℝ) * (2 : ℝ)⁻¹ ^ k)), hBY ((i : ℝ) * (2 : ℝ)⁻¹ ^ k)]
      exact le_trans (by linarith) (le_max_left _ _)
    · push Not at hk
      have hx_step : |(heisIter ω k P₀ i).x| ≤ (2 : ℝ) ^ k * C := by
        rw [congrFun (hx_eq k) i]; exact fourPoint_iterate_abs_le hω0 hω1 h.1 h.abs_x_le k i
      have hy_step : |(heisIter ω k P₀ i).y| ≤ (2 : ℝ) ^ k * C := by
        rw [congrFun (hy_eq k) i]; exact fourPoint_iterate_abs_le hω0 hω1 h.1 h.abs_y_le k i
      have hpow_le : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ N :=
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk.le
      have h2C : 0 ≤ 2 * C := mul_nonneg (by norm_num) h.1
      calc
        |(heisIter ω k P₀ i).x| + |(heisIter ω k P₀ i).y|
          ≤ (2 : ℝ) ^ k * C + (2 : ℝ) ^ k * C := add_le_add hx_step hy_step
        _ = 2 * C * (2 : ℝ) ^ k := by ring
        _ ≤ 2 * C * (2 : ℝ) ^ N := mul_le_mul_of_nonneg_left hpow_le h2C
        _ ≤ max (BX + BY + 2) (2 * C * (2 : ℝ) ^ N) := le_max_right _ _
  obtain ⟨C₀, hC₀_nonneg, hC₀⟩ := hxy_bound
  have hb_diff : ∀ k : ℕ, BddAbove (Set.range fun j : ℤ ↦
      |fwdDiff (fun l ↦ (heisIter ω k P₀ l).x) j| +
      |fwdDiff (fun l ↦ (heisIter ω k P₀ l).y) j|) := by
    intro k
    refine ⟨2 * C₀, ?_⟩
    rintro _ ⟨j, rfl⟩
    have hx : |fwdDiff (fun l ↦ (heisIter ω k P₀ l).x) j| ≤
        |(heisIter ω k P₀ (j + 1)).x| + |(heisIter ω k P₀ j).x| := by
      rw [fwdDiff_apply]; exact abs_sub _ _
    have hy : |fwdDiff (fun l ↦ (heisIter ω k P₀ l).y) j| ≤
        |(heisIter ω k P₀ (j + 1)).y| + |(heisIter ω k P₀ j).y| := by
      rw [fwdDiff_apply]; exact abs_sub _ _
    linarith [hC₀ k j, hC₀ k (j + 1)]
  have hdiff_decay : ∀ k : ℕ,
      horizDiffBound (heisIter ω k P₀) ≤ (B_dx + B_dy) * (2 : ℝ)⁻¹ ^ k := by
    intro k
    rw [horizDiffBound_def]
    refine ciSup_le fun j ↦ ?_
    have hpow : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hx := hdx_level k j
    have hy := hdy_level k j
    rw [← hx_eq, abs_mul, abs_of_pos hpow] at hx
    rw [← hy_eq, abs_mul, abs_of_pos hpow] at hy
    have hinv : (2 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ k = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow]
    have hx' : |fwdDiff (fun l ↦ (heisIter ω k P₀ l).x) j| ≤ B_dx * (2 : ℝ)⁻¹ ^ k := by
      calc |fwdDiff (fun l ↦ (heisIter ω k P₀ l).x) j|
          = (2 : ℝ) ^ k * |fwdDiff (fun l ↦ (heisIter ω k P₀ l).x) j| * (2 : ℝ)⁻¹ ^ k := by
            rw [mul_assoc, mul_comm _ ((2 : ℝ)⁻¹ ^ k), ← mul_assoc, hinv, one_mul]
        _ ≤ B_dx * (2 : ℝ)⁻¹ ^ k := mul_le_mul_of_nonneg_right hx (by positivity)
    have hy' : |fwdDiff (fun l ↦ (heisIter ω k P₀ l).y) j| ≤ B_dy * (2 : ℝ)⁻¹ ^ k := by
      calc |fwdDiff (fun l ↦ (heisIter ω k P₀ l).y) j|
          = (2 : ℝ) ^ k * |fwdDiff (fun l ↦ (heisIter ω k P₀ l).y) j| * (2 : ℝ)⁻¹ ^ k := by
            rw [mul_assoc, mul_comm _ ((2 : ℝ)⁻¹ ^ k), ← mul_assoc, hinv, one_mul]
        _ ≤ B_dy * (2 : ℝ)⁻¹ ^ k := mul_le_mul_of_nonneg_right hy (by positivity)
    linarith
  have hBdxdy : 0 ≤ B_dx + B_dy := add_nonneg hBdx_pos.le hBdy_pos.le
  let M_star : ℝ := (1 / 2) * C₀ * ((1 / 2 + 2 * ω) * (B_dx + B_dy))
  have hM_star_nonneg : 0 ≤ M_star := by dsimp [M_star]; positivity
  have hF_bound : ∀ (k : ℕ) (i : ℤ), |scaledCorrection ω P₀ k i| ≤ M_star := by
    intro k i
    have hpow : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    rw [scaledCorrection, abs_mul, abs_of_pos hpow]
    have hR := abs_heisCorrection_le_of_nonneg hω0.le (hb_diff k) (hC₀ k) i
    have hd := hdiff_decay k
    calc (2 : ℝ) ^ k * |heisCorrection ω (heisIter ω k P₀) i|
        ≤ (2 : ℝ) ^ k * ((1 / 2) * C₀ * ((1 / 2 + 2 * ω) * ((B_dx + B_dy) * (2 : ℝ)⁻¹ ^ k))) :=
          mul_le_mul_of_nonneg_left
            (le_trans hR (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hd (by linarith)) (by positivity))) hpow.le
      _ = M_star * ((2 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ k) := by dsimp [M_star]; ring
      _ = M_star := by
        rw [← mul_pow, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow, mul_one]
  have hF_unif := scaled_correction_unif_of_bounds hω hx_eq hy_eq hX_node hY_node
    (by rw [hVX_eq]; exact hVX_fl) (by rw [hVY_eq]; exact hVY_fl) hDX_uc hDY_uc
    hBdx_pos hDX_bd hDY_bd hC₀
  have hsup_tend := scaled_correction_sup_tendsto hX_c1.continuous hY_c1.continuous
    hDX_uc.continuous hDY_uc.continuous hBX_nonneg hBY_nonneg
    hBX hBY hDX_bd hDY_bd hF_bound hF_unif
  refine ⟨X, Y, hX_c1, hY_c1, ?_, ?_, ?_, ?_, hF_unif, hsup_tend,
    ⟨M_star, hM_star_nonneg, hF_bound⟩,
    ⟨C₀, hC₀_nonneg, hC₀⟩,
    ⟨B_dx + B_dy, hBdxdy, hdiff_decay⟩⟩
  · simpa only [hx_eq] using hX_unif
  · simpa only [hy_eq] using hY_unif
  · rw [hVX_eq]; simpa only [hx_eq] using hVX_fl
  · rw [hVY_eq]; simpa only [hy_eq] using hVY_fl

/-! ### Mean--detail split of the scaled recursion (Lemma 5.6) -/

/-- Pair-mean $m_i^{k+1} = \frac{1}{2}(e_{2i}^{k+1} + e_{2i+1}^{k+1})$ (Lemma 5.6). -/
def pairMean (ω : ℝ) (P₀ : ℤ → ExpHeis3) (k : ℕ) (i : ℤ) : ℝ :=
  (1 / 2) * (scaledCentralDiff ω P₀ (k + 1) (2 * i) + scaledCentralDiff ω P₀ (k + 1) (2 * i + 1))

/-- Pair-detail $\alpha_i^{k+1} = \frac{1}{2}(e_{2i}^{k+1} - e_{2i+1}^{k+1})$
(Lemma 5.6). -/
def pairDetail (ω : ℝ) (P₀ : ℤ → ExpHeis3) (k : ℕ) (i : ℤ) : ℝ :=
  (1 / 2) * (scaledCentralDiff ω P₀ (k + 1) (2 * i) - scaledCentralDiff ω P₀ (k + 1) (2 * i + 1))

/-- Mean--detail split (Lemma 5.6): at $\omega = 1/16$, $m_i^{k+1} = e_i^k$ and
$\alpha_i^{k+1} = 2 F_i^k - \frac{1}{8}(e_{i+1}^k - e_{i-1}^k)$. -/
theorem mean_detail_split (P₀ : ℤ → ExpHeis3) (k : ℕ) (i : ℤ) :
    pairMean (1 / 16) P₀ k i = scaledCentralDiff (1 / 16) P₀ k i ∧
    pairDetail (1 / 16) P₀ k i =
      2 * scaledCorrection (1 / 16) P₀ k i -
        (1 / 8) * (scaledCentralDiff (1 / 16) P₀ k (i + 1) -
          scaledCentralDiff (1 / 16) P₀ k (i - 1)) := by
  constructor
  · simp only [pairMean, scaled_central_recursion, scaledDerivOp_even, scaledDerivOp_odd,
      altForcing_two_mul, altForcing_two_mul_add_one]
    ring
  · simp only [pairDetail, scaled_central_recursion, scaledDerivOp_even, scaledDerivOp_odd,
      altForcing_two_mul, altForcing_two_mul_add_one]
    ring

/-- Reconstruction of even scaled differences $e_{2i}^{k+1} = e_i^k + \alpha_i^{k+1}$. -/
theorem scaledCentralDiff_two_mul_eq (P₀ : ℤ → ExpHeis3) (k : ℕ) (i : ℤ) :
    scaledCentralDiff (1 / 16) P₀ (k + 1) (2 * i) =
      scaledCentralDiff (1 / 16) P₀ k i + pairDetail (1 / 16) P₀ k i := by
  have hm := (mean_detail_split P₀ k i).1
  dsimp [pairMean, pairDetail] at hm ⊢
  linarith

/-- Reconstruction of odd scaled differences $e_{2i+1}^{k+1} = e_i^k - \alpha_i^{k+1}$. -/
theorem scaledCentralDiff_two_mul_add_one_eq (P₀ : ℤ → ExpHeis3) (k : ℕ) (i : ℤ) :
    scaledCentralDiff (1 / 16) P₀ (k + 1) (2 * i + 1) =
      scaledCentralDiff (1 / 16) P₀ k i - pairDetail (1 / 16) P₀ k i := by
  have hm := (mean_detail_split P₀ k i).1
  dsimp [pairMean, pairDetail] at hm ⊢
  linarith

/-! ### Uniform convergence of the central channel (Proposition 5.7, Theorem 5.8) -/

/-- Uniform convergence of $Z$ (Proposition 5.7): under `SmallnessHyp`, the central first
differences decay geometrically at rate $(5/8)^k$, and the dyadic piecewise-linear interpolants
$Z^k$ converge uniformly on $\mathbb{R}$ to a bounded continuous function $Z \in C^0(\mathbb{R})$
satisfying $Z(i \cdot 2^{-k}) = z_i^k$. -/
theorem central_uniform_convergence {P₀ : ℤ → ExpHeis3} {C ε₀ : ℝ}
    (h : SmallnessHyp P₀ C ε₀) :
    ∃ (Z : ℝ → ℝ) (C_z : ℝ),
      0 ≤ C_z ∧
      Continuous Z ∧
      (∃ B_Z : ℝ, ∀ t : ℝ, |Z t| ≤ B_Z) ∧
      (∀ (k : ℕ) (i : ℤ), |centralDiff (1 / 16) P₀ k i| ≤ C_z * (5 / 8 : ℝ) ^ k) ∧
      TendstoUniformly (fun k ↦ dyadicInterp k (fun j ↦ (heisIter (1 / 16) k P₀ j).z)) Z atTop ∧
      (∀ (k : ℕ) (i : ℤ), Z ((i : ℝ) * (2 : ℝ)⁻¹ ^ k) = (heisIter (1 / 16) k P₀ i).z) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, ⟨C₀, hC₀_nonneg, hC₀⟩,
    ⟨C₁, _, hdiff_decay⟩⟩ := scaled_correction_tendsto_uniformly (1 / 16) (by norm_num) h
  have hb_diff : ∀ k : ℕ, BddAbove (Set.range fun j : ℤ ↦
      |fwdDiff (fun l ↦ (heisIter (1 / 16) k P₀ l).x) j| +
      |fwdDiff (fun l ↦ (heisIter (1 / 16) k P₀ l).y) j|) := by
    intro k
    refine ⟨2 * C₀, ?_⟩
    rintro _ ⟨j, rfl⟩
    have hx : |fwdDiff (fun l ↦ (heisIter (1 / 16) k P₀ l).x) j| ≤
        |(heisIter (1 / 16) k P₀ (j + 1)).x| + |(heisIter (1 / 16) k P₀ j).x| := by
      rw [fwdDiff_apply]; exact abs_sub _ _
    have hy : |fwdDiff (fun l ↦ (heisIter (1 / 16) k P₀ l).y) j| ≤
        |(heisIter (1 / 16) k P₀ (j + 1)).y| + |(heisIter (1 / 16) k P₀ j).y| := by
      rw [fwdDiff_apply]; exact abs_sub _ _
    linarith [hC₀ k j, hC₀ k (j + 1)]
  let A : ℝ := (5 / 8) * C₀ * C₁
  have hA_nonneg : 0 ≤ A := by dsimp [A]; positivity
  have hR_decay : ∀ (k : ℕ) (i : ℤ),
      |heisCorrection (1 / 16) (heisIter (1 / 16) k P₀) i| ≤ A * (2 : ℝ)⁻¹ ^ k := by
    intro k i
    have h1 := abs_heisCorrection_le (hb_diff k) (hC₀ k) i
    have h2 := hdiff_decay k
    dsimp [A]
    nlinarith [hC₀_nonneg]
  let C_z : ℝ := 2 * C + 8 * A
  have hCz_nonneg : 0 ≤ C_z := by dsimp [C_z]; linarith [h.1]
  have hd_aux : ∀ (k : ℕ) (i : ℤ),
      |centralDiff (1 / 16) P₀ k i| ≤
        (2 * C + 8 * A * (1 - (4 / 5 : ℝ) ^ k)) * (5 / 8 : ℝ) ^ k := by
    intro k
    induction k with
    | zero =>
      intro i
      simp only [pow_zero, sub_self, mul_zero, add_zero, mul_one,
        centralDiff, fwdDiff_apply, heisIter, Function.iterate_zero_apply]
      have h1 := h.abs_z_le (i + 1)
      have h2 := h.abs_z_le i
      have hsub := abs_sub (P₀ (i + 1)).z (P₀ i).z
      linarith
    | succ k ih =>
      intro i
      have hhalf_eq : (2 : ℝ)⁻¹ ^ k = (4 / 5 : ℝ) ^ k * (5 / 8 : ℝ) ^ k := by
        rw [← mul_pow]; norm_num
      rcases Int.even_or_odd' i with ⟨r, rfl | rfl⟩
      · rw [central_diff_recursion_even]
        have htri :
            |heisCorrection (1 / 16) (heisIter (1 / 16) k P₀) r +
                (1 / 2) * centralDiff (1 / 16) P₀ k r -
                (1 / 16) * centralDiff (1 / 16) P₀ k (r + 1) +
                (1 / 16) * centralDiff (1 / 16) P₀ k (r - 1)| ≤
              |heisCorrection (1 / 16) (heisIter (1 / 16) k P₀) r| +
                (1 / 2) * |centralDiff (1 / 16) P₀ k r| +
                (1 / 16) * |centralDiff (1 / 16) P₀ k (r + 1)| +
                (1 / 16) * |centralDiff (1 / 16) P₀ k (r - 1)| := by
          have t1 := abs_add_le
            (heisCorrection (1 / 16) (heisIter (1 / 16) k P₀) r +
              (1 / 2) * centralDiff (1 / 16) P₀ k r -
              (1 / 16) * centralDiff (1 / 16) P₀ k (r + 1))
            ((1 / 16 : ℝ) * centralDiff (1 / 16) P₀ k (r - 1))
          have t2 := abs_sub
            (heisCorrection (1 / 16) (heisIter (1 / 16) k P₀) r +
              (1 / 2) * centralDiff (1 / 16) P₀ k r)
            ((1 / 16 : ℝ) * centralDiff (1 / 16) P₀ k (r + 1))
          have t3 := abs_add_le
            (heisCorrection (1 / 16) (heisIter (1 / 16) k P₀) r)
            ((1 / 2 : ℝ) * centralDiff (1 / 16) P₀ k r)
          simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
            abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16)] at t1 t2 t3
          linarith
        have hR := hR_decay k r
        have hid : A * ((4 / 5 : ℝ) ^ k * (5 / 8 : ℝ) ^ k) +
            (5 / 8) * ((2 * C + 8 * A * (1 - (4 / 5 : ℝ) ^ k)) * (5 / 8 : ℝ) ^ k) =
            (2 * C + 8 * A * (1 - (4 / 5 : ℝ) ^ (k + 1))) * (5 / 8 : ℝ) ^ (k + 1) := by
          rw [pow_succ', pow_succ']; ring
        nlinarith [ih r, ih (r + 1), ih (r - 1)]
      · rw [central_diff_recursion_odd]
        have htri :
            |-heisCorrection (1 / 16) (heisIter (1 / 16) k P₀) r +
                (1 / 2) * centralDiff (1 / 16) P₀ k r +
                (1 / 16) * centralDiff (1 / 16) P₀ k (r + 1) -
                (1 / 16) * centralDiff (1 / 16) P₀ k (r - 1)| ≤
              |heisCorrection (1 / 16) (heisIter (1 / 16) k P₀) r| +
                (1 / 2) * |centralDiff (1 / 16) P₀ k r| +
                (1 / 16) * |centralDiff (1 / 16) P₀ k (r + 1)| +
                (1 / 16) * |centralDiff (1 / 16) P₀ k (r - 1)| := by
          have t1 := abs_sub
            (-heisCorrection (1 / 16) (heisIter (1 / 16) k P₀) r +
              (1 / 2) * centralDiff (1 / 16) P₀ k r +
              (1 / 16) * centralDiff (1 / 16) P₀ k (r + 1))
            ((1 / 16 : ℝ) * centralDiff (1 / 16) P₀ k (r - 1))
          have t2 := abs_add_le
            (-heisCorrection (1 / 16) (heisIter (1 / 16) k P₀) r +
              (1 / 2) * centralDiff (1 / 16) P₀ k r)
            ((1 / 16 : ℝ) * centralDiff (1 / 16) P₀ k (r + 1))
          have t3 := abs_add_le
            (-heisCorrection (1 / 16) (heisIter (1 / 16) k P₀) r)
            ((1 / 2 : ℝ) * centralDiff (1 / 16) P₀ k r)
          simp only [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
            abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16)] at t1 t2 t3
          linarith
        have hR := hR_decay k r
        have hid : A * ((4 / 5 : ℝ) ^ k * (5 / 8 : ℝ) ^ k) +
            (5 / 8) * ((2 * C + 8 * A * (1 - (4 / 5 : ℝ) ^ k)) * (5 / 8 : ℝ) ^ k) =
            (2 * C + 8 * A * (1 - (4 / 5 : ℝ) ^ (k + 1))) * (5 / 8 : ℝ) ^ (k + 1) := by
          rw [pow_succ', pow_succ']; ring
        nlinarith [ih r, ih (r + 1), ih (r - 1)]
  have hd_decay : ∀ (k : ℕ) (i : ℤ), |centralDiff (1 / 16) P₀ k i| ≤ C_z * (5 / 8 : ℝ) ^ k := by
    intro k i
    have h1 := hd_aux k i
    have h45 : 0 ≤ (4 / 5 : ℝ) ^ k := by positivity
    have h58 : 0 ≤ (5 / 8 : ℝ) ^ k := by positivity
    have hcoeff : 2 * C + 8 * A * (1 - (4 / 5 : ℝ) ^ k) ≤ C_z := by
      dsimp [C_z]; nlinarith [hA_nonneg]
    exact le_trans h1 (mul_le_mul_of_nonneg_right hcoeff h58)
  -- Consecutive interpolant bound ||Z^{k+1} - Z^k||_∞ ≤ ((1/8)C_z + A)(5/8)^k
  let Zk : ℕ → ℝ → ℝ := fun k ↦ dyadicInterp k (fun j ↦ (heisIter (1 / 16) k P₀ j).z)
  let M_step : ℝ := (1 / 8) * C_z + A
  have hM_step_nonneg : 0 ≤ M_step := by dsimp [M_step]; positivity
  have hZk_diff : ∀ (k : ℕ) (t : ℝ), |Zk (k + 1) t - Zk k t| ≤ M_step * (5 / 8 : ℝ) ^ k := by
    intro k t
    have hstep : heisIter (1 / 16) (k + 1) P₀ = heisSubdivOp (1 / 16) (heisIter (1 / 16) k P₀) :=
      Function.iterate_succ_apply' (heisSubdivOp (1 / 16)) k P₀
    refine abs_dyadicInterp_succ_sub_le (fun i ↦ ?_) (fun i ↦ ?_) t
    · simp only [hstep, heisSubdivOp_z_even, sub_self, abs_zero]
      positivity
    · simp only [hstep, heisSubdivOp_z_odd, fourPointOp_odd]
      set zk := fun j ↦ (heisIter (1 / 16) k P₀ j).z
      have hid : (-(1 / 16 : ℝ)) * zk (i - 1) + (1 / 2 + 1 / 16) * zk i +
          (1 / 2 + 1 / 16) * zk (i + 1) - (1 / 16) * zk (i + 2) +
          heisCorrection (1 / 16) (heisIter (1 / 16) k P₀) i -
          (zk i + zk (i + 1)) / 2 =
        (1 / 16) * (centralDiff (1 / 16) P₀ k (i - 1) - centralDiff (1 / 16) P₀ k (i + 1)) +
          heisCorrection (1 / 16) (heisIter (1 / 16) k P₀) i := by
        have h1 : i - 1 + 1 = i := by ring
        have h2 : i + 1 + 1 = i + 2 := by ring
        simp only [centralDiff, fwdDiff_apply, zk]
        rw [h1, h2]; ring
      rw [hid]
      have t1 := abs_add_le
        ((1 / 16 : ℝ) * (centralDiff (1 / 16) P₀ k (i - 1) - centralDiff (1 / 16) P₀ k (i + 1)))
        (heisCorrection (1 / 16) (heisIter (1 / 16) k P₀) i)
      have t2 := abs_sub (centralDiff (1 / 16) P₀ k (i - 1)) (centralDiff (1 / 16) P₀ k (i + 1))
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16)] at t1
      have hpow_le : (2 : ℝ)⁻¹ ^ k ≤ (5 / 8 : ℝ) ^ k :=
        pow_le_pow_left₀ (by positivity) (by norm_num) k
      have hR := hR_decay k i
      dsimp [M_step]
      nlinarith [hd_decay k (i - 1), hd_decay k (i + 1)]
  obtain ⟨Z, hZ_unif⟩ := tendstoUniformly_of_geom_step
    (by norm_num : (0 : ℝ) ≤ 5 / 8) (by norm_num : (5 / 8 : ℝ) < 1) hZk_diff
  have hZ_cont : Continuous Z :=
    hZ_unif.continuous (Eventually.of_forall fun k ↦ continuous_dyadicInterp k _).frequently
  have hZ_node : ∀ (k : ℕ) (i : ℤ), Z ((i : ℝ) * (2 : ℝ)⁻¹ ^ k) = (heisIter (1 / 16) k P₀ i).z := by
    intro k i
    have hstab : ∀ m ≥ k, Zk m ((i : ℝ) * (2 : ℝ)⁻¹ ^ k) = (heisIter (1 / 16) k P₀ i).z := by
      intro m hm
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
      have hstep_pt : ∀ (r : ℕ) (j : ℤ),
          (j : ℝ) * (2 : ℝ)⁻¹ ^ r = ((2 * j : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ (r + 1) := by
        intro r j
        rw [pow_succ', ← mul_assoc]
        push_cast; ring
      have hpow_id : ∀ d : ℕ,
          (i : ℝ) * (2 : ℝ)⁻¹ ^ k = ((i * (2 : ℤ) ^ d : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ (k + d) := by
        intro d
        induction d with
        | zero => simp
        | succ d ihd =>
          rw [ihd, hstep_pt (k + d) (i * (2 : ℤ) ^ d)]
          have h2 : 2 * (i * (2 : ℤ) ^ d) = i * (2 : ℤ) ^ (d + 1) := by ring
          rw [h2, ← Nat.add_assoc]
      have hval_id : ∀ d : ℕ,
          (heisIter (1 / 16) (k + d) P₀ (i * (2 : ℤ) ^ d)).z = (heisIter (1 / 16) k P₀ i).z := by
        intro d
        induction d with
        | zero => simp
        | succ d ihd =>
          have hstep : heisIter (1 / 16) (k + (d + 1)) P₀ =
              heisSubdivOp (1 / 16) (heisIter (1 / 16) (k + d) P₀) := by
            rw [← Nat.add_assoc]
            exact Function.iterate_succ_apply' (heisSubdivOp (1 / 16)) (k + d) P₀
          have h2 : i * (2 : ℤ) ^ (d + 1) = 2 * (i * (2 : ℤ) ^ d) := by ring
          rw [hstep, h2, heisSubdivOp_z_even, ihd]
      dsimp [Zk]
      rw [hpow_id d, dyadicInterp_node, hval_id d]
    have htend : Tendsto (fun m ↦ Zk m ((i : ℝ) * (2 : ℝ)⁻¹ ^ k)) atTop
        (𝓝 (Z ((i : ℝ) * (2 : ℝ)⁻¹ ^ k))) :=
      hZ_unif.tendsto_at _
    exact tendsto_nhds_unique htend
      (tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨k, fun m hm ↦ (hstab m hm).symm⟩))
  -- Global bound on Z from uniform convergence and bounded Zk 0
  have hZ_unif' := Metric.tendstoUniformly_iff.mp hZ_unif 1 zero_lt_one
  rw [Filter.eventually_atTop] at hZ_unif'
  obtain ⟨K_z0, hK_z0⟩ := hZ_unif'
  have hZk0_bd : ∀ t : ℝ, |Zk 0 t| ≤ C :=
    abs_dyadicInterp_le fun i ↦ by simpa [heisIter] using h.abs_z_le i
  have hZ_bd : ∀ t : ℝ, |Z t| ≤ C + (8 / 3) * M_step + 1 := by
    intro t
    have htele : |Zk K_z0 t - Zk 0 t| ≤ (8 / 3) * M_step := by
      have hsum : ∀ n : ℕ, |Zk n t - Zk 0 t| ≤
          ∑ m ∈ Finset.range n, M_step * (5 / 8 : ℝ) ^ m := by
        intro n
        induction n with
        | zero => simp
        | succ n ihn =>
          rw [Finset.sum_range_succ]
          have htri := abs_add_le (Zk (n + 1) t - Zk n t) (Zk n t - Zk 0 t)
          rw [sub_add_sub_cancel] at htri
          linarith [hZk_diff n t]
      have hgeom : ∑ m ∈ Finset.range K_z0, M_step * (5 / 8 : ℝ) ^ m ≤ (8 / 3) * M_step := by
        rw [← Finset.mul_sum, geom_sum_eq (by norm_num : (5 / 8 : ℝ) ≠ 1)]
        have hpos : 0 ≤ (5 / 8 : ℝ) ^ K_z0 := by positivity
        have hdiv : ((5 / 8 : ℝ) ^ K_z0 - 1) / (5 / 8 - 1) =
            (8 / 3) * (1 - (5 / 8 : ℝ) ^ K_z0) := by ring
        rw [hdiv]
        nlinarith [hM_step_nonneg]
      exact le_trans (hsum K_z0) hgeom
    have hd := hK_z0 K_z0 le_rfl t
    rw [Real.dist_eq] at hd
    have h1 := abs_sub_abs_le_abs_sub (Z t) (Zk K_z0 t)
    have h2 := abs_sub_abs_le_abs_sub (Zk K_z0 t) (Zk 0 t)
    linarith [hZk0_bd t]
  exact ⟨Z, C_z, hCz_nonneg, hZ_cont,
    ⟨C + (8 / 3) * M_step + 1, hZ_bd⟩, hd_decay, hZ_unif, hZ_node⟩

/-- Horizontal regularity and central continuity (Theorem 5.8): under `SmallnessHyp`, the
limit curve $\Gamma = (X, Y, Z) : \mathbb{R} \to \mathrm{Heis}_3$ exists with
$X, Y \in C^1(\mathbb{R})$ and $Z \in C^0(\mathbb{R})$, and its image in
`TauCeti.HeisenbergGroup.WithKoranyiMetric` is continuous. -/
theorem limit_curve_regularity {P₀ : ℤ → ExpHeis3} {C ε₀ : ℝ} (h : SmallnessHyp P₀ C ε₀) :
    ∃ (X Y Z : ℝ → ℝ),
      ContDiff ℝ 1 X ∧
      ContDiff ℝ 1 Y ∧
      Continuous Z ∧
      Continuous
        (fun t : ℝ ↦ TauCeti.HeisenbergGroup.toKoranyi (expHeis3MulEquiv ⟨X t, Y t, Z t⟩)) ∧
      TendstoUniformly (fun k ↦ dyadicInterp k (fun j ↦ (heisIter (1 / 16) k P₀ j).x)) X atTop ∧
      TendstoUniformly (fun k ↦ dyadicInterp k (fun j ↦ (heisIter (1 / 16) k P₀ j).y)) Y atTop ∧
      TendstoUniformly (fun k ↦ dyadicInterp k (fun j ↦ (heisIter (1 / 16) k P₀ j).z)) Z atTop := by
  obtain ⟨X, Y, hX_c1, hY_c1, _, _, hX_unif, hY_unif, _, _, _, _⟩ := horizontal_c1_limit h
  obtain ⟨Z, _, _, hZ_cont, _, _, hZ_unif, _⟩ := central_uniform_convergence h
  have hX_cont : Continuous X := hX_c1.continuous
  have hY_cont : Continuous Y := hY_c1.continuous
  have hΓ_cont : Continuous
      (fun t : ℝ ↦ TauCeti.HeisenbergGroup.toKoranyi (expHeis3MulEquiv ⟨X t, Y t, Z t⟩)) := by
    have hcoord : Continuous
        (fun t : ℝ ↦ (X t, Y t, Z t + (1 / 2) * X t * Y t)) :=
      hX_cont.prodMk (hY_cont.prodMk (hZ_cont.add ((continuous_const.mul hX_cont).mul hY_cont)))
    simpa only [Function.comp_def,
      TauCeti.HeisenbergGroup.WithKoranyiMetric.homeomorphProd_symm_apply,
      expHeis3MulEquiv_apply] using
      TauCeti.HeisenbergGroup.WithKoranyiMetric.homeomorphProd.symm.continuous.comp hcoord
  exact ⟨X, Y, Z, hX_c1, hY_c1, hZ_cont, hΓ_cont, hX_unif, hY_unif, hZ_unif⟩

end

end Papers.arxiv_2607_05446
