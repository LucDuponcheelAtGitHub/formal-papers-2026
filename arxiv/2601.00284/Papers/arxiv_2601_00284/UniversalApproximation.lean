module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neda Mohammadi, Soham Sarkar, Piotr
   Kokoszka, "Deep learning estimation of the spectral density of functional time series on
   large domains", arXiv:2601.00284 (v1), https://arxiv.org/abs/2601.00284. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Papers.arxiv_2601_00284.NeuralArchitectures

import PaperLib.NumericalAnalysis.NeuralNetwork.SigmoidUniversal

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Universal Approximation in $L^2(\mathcal{Q})$ (Assumption 2 and Proposition 1)

This module formalizes Assumption 2, Proposition 1 for
`Real.sigmoid` and for arbitrary continuous non-polynomial activation functions via the
Leshno–Lin–Pinkus–Schocken density theorem, and the Borel-measurable point-indicator counterexample
to literal unguarded Proposition 1 from Section 3 and Appendix A of Neda
Mohammadi, Soham Sarkar, and Piotr Kokoszka, *"Deep learning estimation of the spectral density of
functional time series on large domains"* (`arXiv:2601.00284v1`).

## Main declarations

* `HasUniversalApprox`, `hasUniversalApprox_iff`, `hasUniversalApprox_of_sh`: Assumption 2,
  density of $\mathcal{C}^{\mathrm{nn}}$ in $L^2(\mathcal{Q})$.
* `hasUniversalApprox_sh_sigmoid`: density of $\mathcal{C}^{\mathrm{sh}}$ for `Real.sigmoid`.
* `hasUniversalApprox_sh_of_continuous_nonpoly`, `hasUniversalApprox_of_continuous_nonpoly`:
  repaired Proposition 1 under standard Lean axioms for any continuous
  non-polynomial $\sigma : \mathbb{R} \to \mathbb{R}$ on any compact $\mathcal{Q} \subseteq
  \mathbb{R}^d$.
* `pointIndicatorAct`, `not_hasUniversalApprox_pointIndicator`: counterexample showing literal
  unguarded Proposition 1 fails for $\sigma = \mathbf{1}_{\{0\}}$.

## Source correspondence

* `spectral_NN.tex` (Section 3, lines 550–560; Appendix A, lines 1208–1238):
  - Assumption 2 (Assumption 3.1): `HasUniversalApprox`
  - Proposition 1 (Proposition A.1): `hasUniversalApprox_sh_sigmoid`,
    `hasUniversalApprox_sh_of_continuous_nonpoly`, `hasUniversalApprox_of_continuous_nonpoly`,
    `not_hasUniversalApprox_pointIndicator`.

## Formalization Notes

* **Proposition 1 (Proposition A.1, `spectral_NN.tex`, lines 1220–1225)**: Proposition A.1 states
  without regularity or non-degeneracy hypotheses on $\sigma : \mathbb{R} \to \mathbb{R}$ that if
  $\sigma$ is not a polynomial, then each class $\mathcal{C}^{\mathrm{nn}}$ is dense in
  $L^2(\mathcal{Q})$.
  Theorem 1 and Proposition 1 of Leshno, Lin, Pinkus, and Schocken (1993) require local essential
  boundedness, Lebesgue-null discontinuity set, and that $\sigma$ not agree almost everywhere with
  a polynomial (continuity suffices, matching lines 1213–1215). For the Borel-measurable bounded
  non-polynomial $\sigma = \mathbf{1}_{\{0\}}$, every network in $\mathcal{C}^{\mathrm{nn}}$ is
  almost everywhere constant (`not_hasUniversalApprox_pointIndicator`).
-/

public section

namespace Papers.arxiv_2601_00284

open MeasureTheory Complex Filter
open scoped InnerProductSpace ENNReal NNReal Topology BigOperators Convolution

/-! ### Section 1: Universal Approximation in $L^2(\mathcal{Q})$ (Assumption 2 and Proposition 1)
-/

section UniversalApproximation

/-- **Assumption 2**: the neural network class $\mathcal{C}^{\mathrm{nn}}$ with
activation $\sigma$ is dense in $L^2(\mathcal{Q})$. -/
def HasUniversalApprox {d : ℕ} (kind : ArchKind) (σ : ℝ → ℝ)
    (Q : Set (EuclideanDomain d)) : Prop :=
  ∀ (φ : L2Q Q) (ε : ℝ), 0 < ε → ∃ g : L2Q Q, InNNClass kind σ g ∧ ‖φ - g‖ < ε

theorem hasUniversalApprox_iff {d : ℕ} {kind : ArchKind} {σ : ℝ → ℝ}
    {Q : Set (EuclideanDomain d)} :
    HasUniversalApprox kind σ Q ↔
      ∀ (φ : L2Q Q) (ε : ℝ), 0 < ε → ∃ g : L2Q Q, InNNClass kind σ g ∧ ‖φ - g‖ < ε := Iff.rfl

theorem hasUniversalApprox_of_sh {d : ℕ} (kind : ArchKind) {σ : ℝ → ℝ}
    {Q : Set (EuclideanDomain d)} (h : HasUniversalApprox .sh σ Q) :
    HasUniversalApprox kind σ Q := fun φ ε hε ↦ by
  obtain ⟨g, hg, hnorm⟩ := h φ ε hε
  exact ⟨g, inNNClass_of_inShallowClass kind ((inNNClass_sh_iff σ g).mp hg), hnorm⟩

private def ShallowNetwork.combineReIm {d R₁ R₂ : ℕ}
    (P₁ : ShallowNetwork d R₁) (P₂ : ShallowNetwork d R₂) :
    ShallowNetwork d (R₁ + R₂) :=
  ⟨Fin.addCases P₁.w P₂.w, Fin.addCases P₁.b P₂.b, Fin.addCases P₁.c (fun r ↦ Complex.I * P₂.c r)⟩

private theorem ShallowNetwork.eval_combineReIm {d R₁ R₂ : ℕ}
    (P₁ : ShallowNetwork d R₁) (P₂ : ShallowNetwork d R₂) (σ : ℝ → ℝ)
    (u : EuclideanDomain d) :
    (combineReIm P₁ P₂).eval σ u = P₁.eval σ u + Complex.I * P₂.eval σ u := by
  simp only [combineReIm, eval_apply, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right,
    Finset.mul_sum, mul_assoc]

private theorem hasUniversalApprox_sh_of_uniform_real {d : ℕ} {Q : Set (EuclideanDomain d)}
    {σ : ℝ → ℝ} (hQ : IsCompact Q) (hσ : Continuous σ)
    (hunif : ∀ (f : EuclideanDomain d → ℝ), ContinuousOn f Q → ∀ δ > 0,
      ∃ (R : ℕ) (P : ShallowNetwork d R), ∀ u ∈ Q, ‖P.eval σ u - (f u : ℂ)‖ < δ) :
    HasUniversalApprox .sh σ Q := by
  have : IsFiniteMeasure (qMeasure Q) :=
    ⟨by rw [qMeasure_def, Measure.restrict_apply_univ]; exact hQ.measure_lt_top⟩
  intro φ ε hε
  have hdense := BoundedContinuousFunction.toLp_denseRange (p := 2) ℂ (qMeasure Q) ℂ
    ENNReal.ofNat_ne_top
  obtain ⟨F, hF_dist⟩ := Metric.mem_closure_range_iff.mp (hdense φ) (ε / 2) (half_pos hε)
  rw [dist_eq_norm] at hF_dist
  let volFactor : ℝ := (measureUnivNNReal (qMeasure Q) : ℝ) ^ (2 : ℝ)⁻¹ + 1
  have hvol_pos : 0 < volFactor := by dsimp [volFactor]; positivity
  let δ : ℝ := (ε / 4) / volFactor
  have hδ_pos : 0 < δ := div_pos (by positivity) hvol_pos
  obtain ⟨R₁, P₁, hP₁⟩ :=
    hunif _ (Complex.continuous_re.comp F.continuous).continuousOn δ hδ_pos
  obtain ⟨R₂, P₂, hP₂⟩ :=
    hunif _ (Complex.continuous_im.comp F.continuous).continuousOn δ hδ_pos
  let P := ShallowNetwork.combineReIm P₁ P₂
  have hP_cont : Continuous (P.eval σ) := P.continuous_eval hσ
  obtain ⟨B, hB⟩ := hQ.exists_bound_of_continuousOn hP_cont.continuousOn
  have hP_mem : MemLp (P.eval σ) 2 (qMeasure Q) :=
    MemLp.of_bound hP_cont.aestronglyMeasurable B
      ((ae_restrict_mem hQ.isClosed.measurableSet).mono fun u hu ↦ hB u hu)
  let g : L2Q Q := hP_mem.toLp (P.eval σ)
  refine ⟨g, (inNNClass_sh_iff σ g).mpr (inShallowClass_iff.mpr ⟨R₁ + R₂, P, hP_mem, rfl⟩), ?_⟩
  let F_lp : L2Q Q := BoundedContinuousFunction.toLp 2 (qMeasure Q) ℂ F
  have hFg_ae : ∀ᵐ u ∂(qMeasure Q), ‖(F_lp - g) u‖ ≤ 2 * δ := by
    filter_upwards [Lp.coeFn_sub F_lp g, BoundedContinuousFunction.coeFn_toLp 2 (qMeasure Q) ℂ F,
      hP_mem.coeFn_toLp, ae_restrict_mem hQ.isClosed.measurableSet] with u hsub hF_coe hP_coe huQ
    rw [hsub, Pi.sub_apply, hF_coe, hP_coe, norm_sub_rev]
    have hsplit : P.eval σ u - F u =
        (P₁.eval σ u - ((F u).re : ℂ)) + Complex.I * (P₂.eval σ u - ((F u).im : ℂ)) := by
      rw [ShallowNetwork.eval_combineReIm]
      conv_lhs => rw [← Complex.re_add_im (F u)]
      ring
    rw [hsplit]
    calc ‖(P₁.eval σ u - ((F u).re : ℂ)) + Complex.I * (P₂.eval σ u - ((F u).im : ℂ))‖
        ≤ ‖P₁.eval σ u - ((F u).re : ℂ)‖ + ‖Complex.I * (P₂.eval σ u - ((F u).im : ℂ))‖ :=
          norm_add_le _ _
      _ = ‖P₁.eval σ u - ((F u).re : ℂ)‖ + ‖P₂.eval σ u - ((F u).im : ℂ)‖ := by
          rw [norm_mul, Complex.norm_I, one_mul]
      _ ≤ 2 * δ := by
          have h1 : ‖P₁.eval σ u - ((F u).re : ℂ)‖ < δ := hP₁ u huQ
          have h2 : ‖P₂.eval σ u - ((F u).im : ℂ)‖ < δ := hP₂ u huQ
          linarith
  have hFg_norm : ‖F_lp - g‖ < ε / 2 := by
    have hle := Lp.norm_le_of_ae_bound (by positivity : 0 ≤ 2 * δ) hFg_ae
    simp only [ENNReal.toReal_ofNat] at hle
    calc ‖F_lp - g‖ ≤ (measureUnivNNReal (qMeasure Q) : ℝ) ^ (2 : ℝ)⁻¹ * (2 * δ) := hle
      _ < volFactor * (2 * δ) := mul_lt_mul_of_pos_right (by dsimp [volFactor]; linarith)
          (by positivity)
      _ = ε / 2 := by dsimp [δ]; field_simp [hvol_pos.ne']; ring
  calc ‖φ - g‖ = ‖(φ - F_lp) + (F_lp - g)‖ := by abel_nf
    _ ≤ ‖φ - F_lp‖ + ‖F_lp - g‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hF_dist hFg_norm
    _ = ε := add_halves ε

private theorem continuous_sigmoid : Continuous Real.sigmoid :=
  (NeuralNetwork.contDiff_sigmoid' (k := 0)).continuous

/-- **Sigmoid Universal Approximation in $L^2(\mathcal{Q})$** (Proposition A.1 for
`Real.sigmoid`): on every compact $\mathcal{Q} \subseteq \mathbb{R}^d$, complex shallow networks
with `Real.sigmoid` activation are dense in $L^2(\mathcal{Q})$. -/
theorem hasUniversalApprox_sh_sigmoid {d : ℕ} {Q : Set (EuclideanDomain d)}
    (hQ : IsCompact Q) : HasUniversalApprox .sh Real.sigmoid Q := by
  refine hasUniversalApprox_sh_of_uniform_real hQ continuous_sigmoid fun f hf δ hδ ↦ ?_
  obtain ⟨N, W₁, b₁, w₂, b₂, happrox⟩ :=
    NeuralNetwork.exists_singleHiddenLayer_sigmoid_approx_compact hQ hf hδ
  have hs0 : Real.sigmoid 0 ≠ 0 := (Real.sigmoid_pos 0).ne'
  refine ⟨N + 1, ShallowNetwork.ofSingleHiddenLayer W₁ b₁ w₂ b₂ 0 Real.sigmoid, fun u hu ↦ ?_⟩
  rw [ShallowNetwork.eval_ofSingleHiddenLayer W₁ b₁ w₂ b₂ hs0 u, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]
  exact happrox u hu

/-! #### General Continuous Non-Polynomial Universal Approximation (Leshno–Lin–Pinkus–Schocken) -/

private theorem contDiff_top_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (deriv f) :=
  contDiff_of_differentiable_iteratedDeriv fun m _ ↦ by
    rw [← iteratedDeriv_succ']
    exact hf.differentiable_iteratedDeriv (m + 1) (by exact_mod_cast ENat.natCast_lt_top (m + 1))

private theorem contDiff_top_iteratedDeriv : ∀ (k : ℕ) {f : ℝ → ℝ},
    ContDiff ℝ (⊤ : ℕ∞) f → ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv k f)
  | 0, _, hf => by simpa using hf
  | k + 1, _, hf => by
    rw [iteratedDeriv_succ']
    exact contDiff_top_iteratedDeriv k (contDiff_top_deriv hf)

private theorem exists_poly_deg_lt_of_iteratedDeriv_eq_zero :
    ∀ (k : ℕ) {f : ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) f → (∀ x, iteratedDeriv k f x = 0) →
      ∃ p : Polynomial ℝ, p.degree < k ∧ f = fun x ↦ p.eval x
  | 0, f, _, h0 => ⟨0, by simp, funext fun x ↦ by simpa using h0 x⟩
  | k + 1, f, hf, hk => by
    obtain ⟨q, hq_deg, hq_eq⟩ := exists_poly_deg_lt_of_iteratedDeriv_eq_zero k
      (contDiff_top_deriv hf) fun x ↦ by rw [← iteratedDeriv_succ']; exact hk x
    let P : Polynomial ℝ :=
      ∑ i ∈ Finset.range k, Polynomial.monomial (i + 1) (q.coeff i / ((i : ℝ) + 1))
    have hq_sum : q = ∑ j ∈ Finset.range k, Polynomial.monomial j (q.coeff j) := by
      ext i; change Polynomial.lcoeff ℝ i q = Polynomial.lcoeff ℝ i _
      rw [map_sum]; simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
      by_cases hi : i < k
      · rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [hji]
        · intro hnot; exact absurd (Finset.mem_range.mpr hi) hnot
      · rw [Finset.sum_eq_zero fun j hj ↦ by
          have hji : j ≠ i := fun h ↦ hi (h ▸ Finset.mem_range.mp hj)
          simp [hji]]
        exact Polynomial.coeff_eq_zero_of_degree_lt
          (lt_of_lt_of_le hq_deg (WithBot.coe_le_coe.mpr (not_lt.mp hi)))
    have hP_deriv : Polynomial.derivative P = q := by
      conv_rhs => rw [hq_sum]
      simp only [P, map_sum, Polynomial.derivative_monomial]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hne : ((i : ℝ) + 1) ≠ 0 := by positivity
      congr 1; push_cast; field_simp [hne]
    have hf_diff : Differentiable ℝ f := hf.differentiable (by simp)
    let g : ℝ → ℝ := fun y ↦ f y - P.eval y
    have hg_deriv : ∀ x, deriv g x = 0 := fun x ↦ by
      have hd : HasDerivAt g (deriv f x - (Polynomial.derivative P).eval x) x :=
        hf_diff.differentiableAt.hasDerivAt.sub (P.hasDerivAt x)
      rw [hd.deriv, hP_deriv, congrFun hq_eq x, sub_self]
    have hdiff_const : ∀ x, f x - P.eval x = f 0 - P.eval 0 := fun x ↦
      is_const_of_deriv_eq_zero (hf_diff.sub P.differentiable) hg_deriv x 0
    refine ⟨P + Polynomial.C (f 0 - P.eval 0),
      lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_), funext fun x ↦ ?_⟩
    · refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _)
        ((Finset.sup_lt_iff (WithBot.bot_lt_coe (k + 1))).mpr fun i hi ↦
          lt_of_le_of_lt (Polynomial.degree_monomial_le (i + 1) (q.coeff i / ((i : ℝ) + 1)))
            (WithBot.coe_lt_coe.mpr (Nat.succ_lt_succ (Finset.mem_range.mp hi))))
    · exact lt_of_le_of_lt Polynomial.degree_C_le (WithBot.coe_lt_coe.mpr (Nat.succ_pos k))
    · simp only [Polynomial.eval_add, Polynomial.eval_C]; linarith [hdiff_const x]

private theorem tendsto_sum_finset {ι α : Type*} {s : Finset ι} {f : ι → α → ℝ} {g : ι → ℝ}
    {l : Filter α} (hf : ∀ i ∈ s, Tendsto (f i) l (nhds (g i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i₀ s hi₀ ih =>
    simp_rw [Finset.sum_insert hi₀]
    exact (hf i₀ (Finset.mem_insert_self i₀ s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem exists_bump_convolution_iteratedDeriv_ne_zero {σ : ℝ → ℝ} (hσ : Continuous σ)
    (hnonpoly : ∀ p : Polynomial ℝ, σ ≠ fun x ↦ p.eval x) (k : ℕ) :
    ∃ (φ : ContDiffBump (0 : ℝ)) (b₀ : ℝ), φ.rOut ≤ 1 ∧
      iteratedDeriv k (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (volume : Measure ℝ)] σ)
        b₀ ≠ 0 := by
  by_contra! hall
  let bmp : ℕ → ContDiffBump (0 : ℝ) := fun m ↦
    ⟨1 / ((m : ℝ) + 2), 1 / ((m : ℝ) + 1), by positivity,
      one_div_lt_one_div_of_lt (by positivity) (by linarith)⟩
  have hbmp_tendsto : Tendsto (fun m : ℕ ↦ (bmp m).rOut) atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  let ψ : ℕ → ℝ → ℝ := fun m ↦
    (bmp m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (volume : Measure ℝ)] σ
  have hψ_poly (m : ℕ) : ∃ p : Polynomial ℝ, p.degree < k ∧ ψ m = fun x ↦ p.eval x := by
    have hrOut : (bmp m).rOut ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by positivity)
    have hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) (ψ m) :=
      (bmp m).hasCompactSupport_normed.contDiff_convolution_left _
        ((bmp m).contDiff_normed (n := (⊤ : ℕ∞))) hσ.locallyIntegrable
    exact exists_poly_deg_lt_of_iteratedDeriv_eq_zero k hψ_smooth fun b₀ ↦ hall (bmp m) b₀ hrOut
  let nodes : Finset ℕ := Finset.range k
  have hinj : Set.InjOn (Nat.cast : ℕ → ℝ) nodes := Nat.cast_injective.injOn
  let P_lim : Polynomial ℝ := Lagrange.interpolate nodes (Nat.cast : ℕ → ℝ) (fun i ↦ σ i)
  refine hnonpoly P_lim (funext fun x ↦ ?_)
  have hlim_ψ (z : ℝ) : Tendsto (fun m ↦ ψ m z) atTop (nhds (σ z)) :=
    ContDiffBump.convolution_tendsto_right_of_continuous hbmp_tendsto hσ z
  have hψ_interp (m : ℕ) : ψ m x =
      (Lagrange.interpolate nodes (Nat.cast : ℕ → ℝ) (fun i ↦ ψ m i)).eval x := by
    obtain ⟨pm, hpm_deg, hpm_eq⟩ := hψ_poly m
    have hcard : (nodes.card : WithBot ℕ) = k := by simp [nodes]
    have hpm_eq_L : pm = Lagrange.interpolate nodes (Nat.cast : ℕ → ℝ) (fun i ↦ ψ m i) :=
      Polynomial.eq_of_degrees_lt_of_eval_index_eq nodes hinj (hcard ▸ hpm_deg)
        (Lagrange.degree_interpolate_lt _ hinj) fun i hi ↦ by
          rw [Lagrange.eval_interpolate_at_node _ hinj hi, hpm_eq]
    rw [congrFun hpm_eq x, hpm_eq_L]
  have hlim_L : Tendsto (fun m ↦
      (Lagrange.interpolate nodes (Nat.cast : ℕ → ℝ) (fun i ↦ ψ m i)).eval x)
      atTop (nhds (P_lim.eval x)) := by
    simp only [P_lim, Lagrange.interpolate_apply, Polynomial.eval_finsetSum,
      Polynomial.eval_mul, Polynomial.eval_C]
    exact tendsto_sum_finset fun i _ ↦ (hlim_ψ i).mul_const _
  exact tendsto_nhds_unique (hlim_ψ x) (by simpa only [← hψ_interp] using hlim_L)

private theorem mem_closure_span_ridge_convolution {σ : ℝ → ℝ} (hσ : Continuous σ)
    {M : ℝ} (φ : ContDiffBump (0 : ℝ)) (hrOut : φ.rOut ≤ 1) (a b : ℝ) :
    let K := Set.Icc (-M) M
    let G₁ : Set C(K, ℝ) := {g | ∃ α β : ℝ, g = ⟨fun t : K ↦ σ (α * t.1 + β), by fun_prop⟩}
    let hψ_cont : Continuous (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,
        (volume : Measure ℝ)] σ) :=
      (φ.hasCompactSupport_normed.contDiff_convolution_left _
        (φ.contDiff_normed (n := (⊤ : ℕ∞))) hσ.locallyIntegrable).continuous
    (⟨fun t : K ↦ (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (volume : Measure ℝ)] σ)
        (a * t.1 + b), hψ_cont.comp (by fun_prop)⟩ : C(K, ℝ)) ∈
      (Submodule.span ℝ G₁).topologicalClosure := by
  intro K G₁ hψ_cont
  let η : ℝ → ℝ := φ.normed volume
  let ψ : ℝ → ℝ := η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (volume : Measure ℝ)] σ
  have hη_cont : Continuous η := φ.continuous_normed
  have hψ_int : ∀ z : ℝ, ψ z = ∫ y in (-1 : ℝ)..1, η y * σ (z - y) := fun z ↦ by
    simp only [ψ, MeasureTheory.convolution, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    refine (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_).symm
    have hy_not : y ∉ Function.support η := by
      rw [φ.support_normed_eq]; intro hmem
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hmem
      exact hy (abs_le.mp (hmem.le.trans hrOut))
    rw [Function.notMem_support.mp hy_not, zero_mul]
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff]
  intro ε hε
  rcases K.eq_empty_or_nonempty with hK_emp | _
  · refine ⟨0, Submodule.zero_mem _, ?_⟩
    rw [dist_comm, dist_zero_left, ContinuousMap.norm_lt_iff _ hε]
    exact fun t ↦ False.elim (hK_emp.subset t.2)
  · let F : ℝ × ℝ → ℝ := fun p ↦ η p.2 * σ (a * p.1 + b - p.2)
    have hF_cont : Continuous F := by dsimp [F]; fun_prop
    obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.mp
      ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
        (s := K ×ˢ Set.Icc (-1 : ℝ) 1) hF_cont.continuousOn) (ε / 3) (by positivity)
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / δ)
    have hN_pos : 0 < N := Nat.cast_pos.mp ((div_pos two_pos hδ).trans hN)
    have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    let h : ℝ := 2 / (N : ℝ)
    have hh_pos : 0 < h := div_pos two_pos hN_real
    have hh_lt : h < δ :=
      (div_lt_iff₀ hN_real).mpr ((div_lt_iff₀ hδ).mp hN |>.trans_eq (mul_comm (N : ℝ) δ))
    let node : ℕ → ℝ := fun j ↦ -1 + (j : ℝ) * h
    let R_approx : C(K, ℝ) := ∑ j ∈ Finset.range N, (h * η (node j)) •
      (⟨fun t : K ↦ σ (a * t.1 + (b - node j)), by fun_prop⟩ : C(K, ℝ))
    refine ⟨R_approx, Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
      (Submodule.subset_span ⟨a, b - node j, rfl⟩), ?_⟩
    rw [dist_eq_norm, ContinuousMap.norm_lt_iff _ hε]
    intro t
    simp only [ContinuousMap.sub_apply, ContinuousMap.coe_mk, R_approx, ContinuousMap.sum_apply,
      ContinuousMap.smul_apply, smul_eq_mul, Real.norm_eq_abs]
    change |ψ (a * t.1 + b) - ∑ j ∈ Finset.range N, h * η (node j) * σ (a * t.1 + (b - node j))| < ε
    have hrew : (∑ j ∈ Finset.range N, h * η (node j) * σ (a * t.1 + (b - node j))) =
        ∑ j ∈ Finset.range N, h * F (t.1, node j) :=
      Finset.sum_congr rfl fun j _ ↦ by simp only [F, ← add_sub_assoc, mul_assoc]
    have hint_adj : (∫ y in (-1 : ℝ)..1, F (t.1, y)) =
        ∑ j ∈ Finset.range N, ∫ y in node j..node (j + 1), F (t.1, y) := by
      have h0 : node 0 = -1 := by simp [node]
      have hN_end : node N = 1 := by dsimp [node, h]; field_simp [hN_real.ne']; ring
      rw [← h0, ← hN_end]
      exact (intervalIntegral.sum_integral_adjacent_intervals fun j _ ↦
        (hF_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _).symm
    have hint_F : ψ (a * t.1 + b) = ∫ y in (-1 : ℝ)..1, F (t.1, y) := hψ_int (a * t.1 + b)
    rw [hint_F, hrew, hint_adj, ← Finset.sum_sub_distrib]
    calc |∑ j ∈ Finset.range N, ((∫ y in node j..node (j + 1), F (t.1, y)) - h * F (t.1, node j))|
        ≤ ∑ j ∈ Finset.range N,
            |(∫ y in node j..node (j + 1), F (t.1, y)) - h * F (t.1, node j)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.range N, h * (ε / 3) := Finset.sum_le_sum fun j hj ↦ by
          have hj_lt : j < N := Finset.mem_range.mp hj
          have hstep : node (j + 1) - node j = h := by dsimp [node]; push_cast; ring
          have hconst : h * F (t.1, node j) = ∫ _y in node j..node (j + 1), F (t.1, node j) := by
            rw [intervalIntegral.integral_const, hstep, smul_eq_mul]
          have hint_j : IntervalIntegrable (fun y ↦ F (t.1, y)) volume (node j) (node (j + 1)) :=
            (hF_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
          rw [hconst, ← intervalIntegral.integral_sub hint_j intervalIntegrable_const,
            ← Real.norm_eq_abs]
          refine (intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ ?_).trans_eq
            (by rw [hstep, abs_of_pos hh_pos, mul_comm])
          rw [Set.uIoc_of_le (by linarith : node j ≤ node (j + 1))] at hy
          have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
          have hj1 : ((j : ℝ) + 1) * h ≤ 2 :=
            (mul_le_mul_of_nonneg_right (by exact_mod_cast hj_lt : (j : ℝ) + 1 ≤ N)
              hh_pos.le).trans_eq (by dsimp [h]; field_simp [hN_real.ne'])
          have hy_Icc : y ∈ Set.Icc (-1 : ℝ) 1 :=
            ⟨by dsimp [node] at hy; linarith [hy.1, mul_nonneg hj0 hh_pos.le],
             by dsimp [node] at hy; linarith [hy.2]⟩
          have hnj_Icc : node j ∈ Set.Icc (-1 : ℝ) 1 :=
            ⟨by dsimp [node]; linarith [mul_nonneg hj0 hh_pos.le], by dsimp [node]; linarith⟩
          have hdist : dist (t.1, y) (t.1, node j) < δ := by
            rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq,
              abs_of_pos (sub_pos.mpr hy.1)]
            exact lt_of_le_of_lt (by linarith [hy.2]) hh_lt
          exact (hmod (t.1, y) ⟨t.2, hy_Icc⟩ (t.1, node j) ⟨t.2, hnj_Icc⟩ hdist).le
      _ = 2 * (ε / 3) := by simp [h]; field_simp [hN_real.ne']
      _ < ε := by linarith

private theorem mem_topologicalClosure_pow_mul_iteratedDeriv {M : ℝ}
    (S : Submodule ℝ C(Set.Icc (-M) M, ℝ)) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (h0 : ∀ a b : ℝ,
      (⟨fun t : Set.Icc (-M) M ↦ ψ (a * t.1 + b), hψ.continuous.comp (by fun_prop)⟩ :
        C(Set.Icc (-M) M, ℝ)) ∈ S.topologicalClosure) :
    ∀ (k : ℕ) (a b : ℝ),
      (⟨fun t : Set.Icc (-M) M ↦ t.1 ^ k * iteratedDeriv k ψ (a * t.1 + b),
        (Continuous.pow continuous_subtype_val k).mul
          ((contDiff_top_iteratedDeriv k hψ).continuous.comp (by fun_prop))⟩ :
        C(Set.Icc (-M) M, ℝ)) ∈ S.topologicalClosure
  | 0, a, b => by simpa using h0 a b
  | k + 1, a, b => by
    let K := Set.Icc (-M) M
    let g := iteratedDeriv k ψ
    have hg_smooth : ContDiff ℝ (⊤ : ℕ∞) g := contDiff_top_iteratedDeriv k hψ
    have hg_diff : Differentiable ℝ g := hg_smooth.differentiable (by simp)
    have hg'_eq : deriv g = iteratedDeriv (k + 1) ψ := (iteratedDeriv_succ (f := ψ)).symm
    have hg'_cont : Continuous (deriv g) := (contDiff_top_deriv hg_smooth).continuous
    let seq : ℕ → C(K, ℝ) := fun n ↦ (((n : ℝ) + 1) : ℝ) •
      ((⟨fun t : K ↦ t.1 ^ k * g ((a + ((n : ℝ) + 1)⁻¹) * t.1 + b),
          (Continuous.pow continuous_subtype_val k).mul
            (hg_diff.continuous.comp (by fun_prop))⟩ : C(K, ℝ)) -
        ⟨fun t : K ↦ t.1 ^ k * g (a * t.1 + b),
          (Continuous.pow continuous_subtype_val k).mul
            (hg_diff.continuous.comp (by fun_prop))⟩)
    have hmem : ∀ᶠ n : ℕ in atTop, seq n ∈ S.topologicalClosure :=
      Filter.Eventually.of_forall fun n ↦ Submodule.smul_mem _ _ (Submodule.sub_mem _
        (mem_topologicalClosure_pow_mul_iteratedDeriv S hψ h0 k (a + ((n : ℝ) + 1)⁻¹) b)
        (mem_topologicalClosure_pow_mul_iteratedDeriv S hψ h0 k a b))
    refine S.isClosed_topologicalClosure.mem_of_tendsto ?_ hmem
    rw [Metric.tendsto_atTop]
    intro ε hε
    let B : ℝ := (|a| + 1) * |M| + |b| + 1
    obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous (s := Set.Icc (-B) B)
        hg'_cont.continuousOn) (ε / (|M| ^ (k + 1) + 1)) (by positivity)
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((|M| + 1) / δ)
    refine ⟨N₀, fun n hn ↦ ?_⟩
    rw [dist_eq_norm, ContinuousMap.norm_lt_iff _ hε]
    intro t
    simp only [seq, ContinuousMap.sub_apply, ContinuousMap.smul_apply, ContinuousMap.coe_mk,
      smul_eq_mul, Real.norm_eq_abs, ← hg'_eq]
    have ht_abs : |t.1| ≤ |M| := abs_le.mpr
      ⟨by linarith [t.2.1, le_abs_self M, neg_le_abs M],
       by linarith [t.2.2, le_abs_self M, neg_le_abs M]⟩
    let h_n : ℝ := ((n : ℝ) + 1)⁻¹
    have hhn_pos : 0 < h_n := by dsimp [h_n]; positivity
    have hhn_M_lt : h_n * |t.1| < δ := by
      have hle_n : (N₀ : ℝ) ≤ (n : ℝ) + 1 := by
        have : (N₀ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn; linarith
      have h2 : |M| + 1 < ((n : ℝ) + 1) * δ := (div_lt_iff₀ hδ).mp (hN₀.trans_le hle_n)
      have h_mul : h_n * |t.1| ≤ h_n * (|M| + 1) :=
        mul_le_mul_of_nonneg_left (ht_abs.trans (by linarith)) hhn_pos.le
      have h_lt : h_n * (|M| + 1) < δ := by
        dsimp [h_n]
        rwa [inv_mul_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
      exact h_mul.trans_lt h_lt
    rcases eq_or_ne t.1 0 with ht0 | ht0
    · simp [ht0, zero_pow (Nat.succ_ne_zero k), hε]
    · have hmvt : ∃ c : ℝ, |c - (a * t.1 + b)| ≤ h_n * |t.1| ∧
          deriv g c = (g ((a + h_n) * t.1 + b) - g (a * t.1 + b)) / (h_n * t.1) := by
        have harg : ((a + h_n) * t.1 + b) - (a * t.1 + b) = h_n * t.1 := by ring
        rcases lt_or_gt_of_ne ht0 with hneg | hpos
        · have hlt : (a + h_n) * t.1 + b < a * t.1 + b := by nlinarith
          obtain ⟨c, hc, heq⟩ := exists_deriv_eq_slope g hlt
            hg_diff.continuous.continuousOn hg_diff.differentiableOn
          refine ⟨c, ?_, by rw [heq, ← harg]; ring⟩
          rw [abs_of_neg hneg, mul_neg]
          have hn_prod : h_n * t.1 < 0 := mul_neg_of_pos_of_neg hhn_pos hneg
          exact abs_le.mpr ⟨by linarith [hc.1, harg], by linarith [hc.2, hn_prod]⟩
        · have hlt : a * t.1 + b < (a + h_n) * t.1 + b := by nlinarith
          obtain ⟨c, hc, heq⟩ := exists_deriv_eq_slope g hlt
            hg_diff.continuous.continuousOn hg_diff.differentiableOn
          refine ⟨c, ?_, by rwa [harg] at heq⟩
          rw [abs_of_pos hpos]
          have hp_prod : 0 < h_n * t.1 := mul_pos hhn_pos hpos
          exact abs_le.mpr ⟨by linarith [hc.1, hp_prod], by linarith [hc.2, harg]⟩
      obtain ⟨c, hbd, hc_eq⟩ := hmvt
      have hhn_ne : (n : ℝ) + 1 ≠ 0 := by positivity
      have hquot : ((n : ℝ) + 1) *
            (t.1 ^ k * g ((a + h_n) * t.1 + b) - t.1 ^ k * g (a * t.1 + b)) -
            t.1 ^ (k + 1) * deriv g (a * t.1 + b) =
          t.1 ^ (k + 1) * (deriv g c - deriv g (a * t.1 + b)) := by
        have hg_sub : g ((a + h_n) * t.1 + b) - g (a * t.1 + b) = deriv g c * (h_n * t.1) :=
          ((eq_div_iff (mul_ne_zero hhn_pos.ne' ht0)).mp hc_eq).symm
        rw [← mul_sub, hg_sub]; dsimp [h_n]; field_simp [hhn_ne]; ring
      change |((n : ℝ) + 1) *
            (t.1 ^ k * g ((a + h_n) * t.1 + b) - t.1 ^ k * g (a * t.1 + b)) -
          t.1 ^ (k + 1) * deriv g (a * t.1 + b)| < ε
      rw [hquot, abs_mul, abs_pow]
      have hax_abs : |a * t.1 + b| ≤ |a| * |M| + |b| := by
        have hmul : |a * t.1| ≤ |a| * |M| := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left ht_abs (abs_nonneg a)
        linarith [abs_add_le (a * t.1) b]
      have hx0_B : a * t.1 + b ∈ Set.Icc (-B) B := by
        obtain ⟨h1, h2⟩ := abs_le.mp hax_abs
        dsimp [B]; constructor <;> nlinarith [abs_nonneg M]
      have hc_B : c ∈ Set.Icc (-B) B := by
        have hhn_le : h_n ≤ 1 := by
          dsimp [h_n]; exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
        have hc_abs : |c| ≤ (|a| + 1) * |M| + |b| := by
          have h1 : |c - (a * t.1 + b)| ≤ 1 * |M| :=
            hbd.trans (mul_le_mul hhn_le ht_abs (abs_nonneg _) zero_le_one)
          have h2 : |c| ≤ |c - (a * t.1 + b)| + |a * t.1 + b| := by
            simpa only [sub_add_cancel] using abs_add_le (c - (a * t.1 + b)) (a * t.1 + b)
          linarith
        obtain ⟨hl, hr⟩ := abs_le.mp hc_abs; dsimp [B]; constructor <;> linarith
      have huc_bound := huc c hc_B (a * t.1 + b) hx0_B
        (by rw [Real.dist_eq]; exact hbd.trans_lt hhn_M_lt)
      rw [Real.dist_eq] at huc_bound
      calc |t.1| ^ (k + 1) * |deriv g c - deriv g (a * t.1 + b)|
          ≤ |M| ^ (k + 1) * (ε / (|M| ^ (k + 1) + 1)) :=
            mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ht_abs (k + 1))
              huc_bound.le (abs_nonneg _) (by positivity)
        _ < (|M| ^ (k + 1) + 1) * (ε / (|M| ^ (k + 1) + 1)) :=
            mul_lt_mul_of_pos_right (by linarith) (by positivity)
        _ = ε := mul_div_cancel₀ ε (by positivity)

private theorem exists_1d_ridge_approx_Icc {σ : ℝ → ℝ} (hσ : Continuous σ)
    (hnonpoly : ∀ p : Polynomial ℝ, σ ≠ fun x ↦ p.eval x) (M : ℝ) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (-M) M)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (α β w : Fin N → ℝ),
      ∀ t ∈ Set.Icc (-M) M, |(∑ j : Fin N, w j * σ (α j * t + β j)) - f t| < ε := by
  let K := Set.Icc (-M) M
  rcases K.eq_empty_or_nonempty with hK_emp | _
  · exact ⟨0, 0, 0, 0, fun _ ht ↦ False.elim (hK_emp.subset ht)⟩
  · have : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
    let G₁ : Set C(K, ℝ) := {g | ∃ a b : ℝ, g = ⟨fun t : K ↦ σ (a * t.1 + b), by fun_prop⟩}
    let S : Submodule ℝ C(K, ℝ) := Submodule.span ℝ G₁
    have hmono : ∀ k : ℕ, (⟨fun t : K ↦ t.1 ^ k, by fun_prop⟩ : C(K, ℝ)) ∈
        S.topologicalClosure := fun k ↦ by
      obtain ⟨φ, b₀, hrOut, hne⟩ := exists_bump_convolution_iteratedDeriv_ne_zero hσ hnonpoly k
      let ψ := φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (volume : Measure ℝ)] σ
      have hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ :=
        φ.hasCompactSupport_normed.contDiff_convolution_left _
          (φ.contDiff_normed (n := (⊤ : ℕ∞))) hσ.locallyIntegrable
      have h0 : ∀ a b : ℝ,
          (⟨fun t : K ↦ ψ (a * t.1 + b), hψ_smooth.continuous.comp (by fun_prop)⟩ : C(K, ℝ)) ∈
            S.topologicalClosure := fun a b ↦ mem_closure_span_ridge_convolution hσ φ hrOut a b
      have hk := mem_topologicalClosure_pow_mul_iteratedDeriv S hψ_smooth h0 k 0 b₀
      have hsmul := S.topologicalClosure.smul_mem (iteratedDeriv k ψ b₀)⁻¹ hk
      convert hsmul using 1; ext t
      simp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply, smul_eq_mul, zero_mul, zero_add]
      rw [mul_comm (t.1 ^ k), inv_mul_cancel_left₀ hne]
    have hpoly_dense : S.topologicalClosure = ⊤ := by
      let A : Subalgebra ℝ C(K, ℝ) := (Polynomial.toContinuousMapOnAlgHom K).range
      let x_cm : C(K, ℝ) := Polynomial.toContinuousMapOnAlgHom K Polynomial.X
      have hA_sep : A.SeparatesPoints := fun x y hxy ↦
        ⟨x_cm, ⟨x_cm, ⟨Polynomial.X, rfl⟩, rfl⟩, by
          simp [x_cm, Polynomial.toContinuousMapOn, Subtype.coe_ne_coe.mpr hxy]⟩
      rw [eq_top_iff]; intro g _
      rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff]
      intro δ hδ
      obtain ⟨⟨_, ⟨p, rfl⟩⟩, hp_near⟩ :=
        ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints A hA_sep g
          (δ / 2) (half_pos hδ)
      rw [← dist_eq_norm, dist_comm] at hp_near
      have hp_mem : Polynomial.toContinuousMapOnAlgHom K p ∈ S.topologicalClosure := by
        rw [p.as_sum_range, map_sum]
        refine Submodule.sum_mem _ fun k _ ↦ ?_
        have hmon : Polynomial.toContinuousMapOnAlgHom K (Polynomial.monomial k (p.coeff k)) =
            (p.coeff k) • (⟨fun t : K ↦ t.1 ^ k, by fun_prop⟩ : C(K, ℝ)) := by
          ext t; simp [Polynomial.toContinuousMapOn]
        rw [hmon]; exact Submodule.smul_mem _ _ (hmono k)
      rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at hp_mem
      obtain ⟨u, hu, hu_near⟩ := hp_mem (δ / 2) (half_pos hδ)
      exact ⟨u, hu, (dist_triangle g (Polynomial.toContinuousMapOnAlgHom K p) u).trans_lt
        ((add_lt_add hp_near hu_near).trans_eq (add_halves δ))⟩
    let fK : C(K, ℝ) := ⟨K.domRestrict f, continuousOn_iff_continuous_domRestrict.mp hf⟩
    have hfK_mem : fK ∈ S.topologicalClosure := by rw [hpoly_dense]; trivial
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at hfK_mem
    obtain ⟨u, hu_span, hu_dist⟩ := hfK_mem ε hε
    have hex_rep : ∀ v ∈ S, ∃ (N : ℕ) (α β w : Fin N → ℝ),
        ∀ t : K, v t = ∑ j : Fin N, w j * σ (α j * t.1 + β j) := fun v hv ↦ by
      induction hv using Submodule.span_induction with
      | mem g hg =>
        rcases hg with ⟨a, b, rfl⟩
        exact ⟨1, fun _ ↦ a, fun _ ↦ b, fun _ ↦ 1, fun _ ↦ by simp⟩
      | zero => exact ⟨0, 0, 0, 0, fun _ ↦ by simp⟩
      | add _ _ _ _ ih₁ ih₂ =>
        rcases ih₁ with ⟨N₁, α₁, β₁, w₁, h₁⟩; rcases ih₂ with ⟨N₂, α₂, β₂, w₂, h₂⟩
        exact ⟨N₁ + N₂, Fin.addCases α₁ α₂, Fin.addCases β₁ β₂, Fin.addCases w₁ w₂,
          fun t ↦ by simp [h₁ t, h₂ t, Fin.sum_univ_add]⟩
      | smul c _ _ ih =>
        rcases ih with ⟨N, α, β, w, h⟩
        exact ⟨N, α, β, fun j ↦ c * w j, fun t ↦ by simp [h t, Finset.mul_sum, mul_assoc]⟩
    obtain ⟨N, α, β, w, hrep⟩ := hex_rep u hu_span
    refine ⟨N, α, β, w, fun t ht ↦ ?_⟩
    rw [← hrep ⟨t, ht⟩]
    have hle := ContinuousMap.norm_coe_le_norm (u - fK) ⟨t, ht⟩
    rw [ContinuousMap.sub_apply, Real.norm_eq_abs] at hle
    rw [dist_comm, dist_eq_norm] at hu_dist
    exact lt_of_le_of_lt hle hu_dist

/-- **Proposition A.1 (Repaired — Shallow Class)**: if
$\sigma : \mathbb{R} \to \mathbb{R}$ is continuous and not a polynomial, then on every compact
$\mathcal{Q} \subseteq \mathbb{R}^d$ the shallow network class $\mathcal{C}^{\mathrm{sh}}$ is
dense in $L^2(\mathcal{Q})$ (Leshno–Lin–Pinkus–Schocken theorem). -/
theorem hasUniversalApprox_sh_of_continuous_nonpoly {d : ℕ} {Q : Set (EuclideanDomain d)}
    {σ : ℝ → ℝ} (hQ : IsCompact Q) (hσ : Continuous σ)
    (hnonpoly : ∀ p : Polynomial ℝ, σ ≠ fun x ↦ p.eval x) :
    HasUniversalApprox .sh σ Q := by
  refine hasUniversalApprox_sh_of_uniform_real hQ hσ fun f hf δ hδ ↦ ?_
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : ℝ, σ x₀ ≠ 0 := by
    by_contra! hall; exact hnonpoly 0 (funext fun x ↦ by simp [hall x])
  obtain ⟨N₁, W₁, b₁, w₂, b₂, hsig⟩ :=
    NeuralNetwork.exists_singleHiddenLayer_sigmoid_approx_compact hQ hf (half_pos hδ)
  obtain ⟨B₀, hB₀⟩ := hQ.isBounded.subset_closedBall 0
  let R_q : ℝ := max B₀ 0
  let W_sum : ℝ := ∑ k : Fin N₁, (|w₂ k| + 1)
  have hW_pos : 0 < W_sum + 1 := by
    have : 0 ≤ W_sum := Finset.sum_nonneg fun k _ ↦ by positivity
    linarith
  let η : ℝ := (δ / 2) / (W_sum + 1)
  have hη_pos : 0 < η := div_pos (half_pos hδ) hW_pos
  have hbranch : ∀ k : Fin N₁, ∃ (R_k : ℕ) (P_k : ShallowNetwork d R_k),
      ∀ u ∈ Q, ‖P_k.eval σ u - ((w₂ k * Real.sigmoid ((W₁.mulVec u.ofLp) k + b₁ k) : ℝ) : ℂ)‖ ≤
        (|w₂ k| + 1) * η := fun k ↦ by
    let v_k : EuclideanDomain d := WithLp.toLp 2 (W₁ k)
    let M_k : ℝ := ‖v_k‖ * R_q + |b₁ k|
    obtain ⟨N₂, α, β, w, h1d⟩ :=
      exists_1d_ridge_approx_Icc hσ hnonpoly M_k (f := fun t ↦ w₂ k * Real.sigmoid t)
        (continuous_const.mul continuous_sigmoid).continuousOn hη_pos
    let P_k : ShallowNetwork d N₂ :=
      ⟨fun j ↦ α j • v_k, fun j ↦ α j * b₁ k + β j, fun j ↦ (w j : ℂ)⟩
    refine ⟨N₂, P_k, fun u hu ↦ ?_⟩
    have hu_norm : ‖u‖ ≤ R_q := by
      have hb := hB₀ hu; rw [Metric.mem_closedBall, dist_zero_right] at hb
      exact hb.trans (le_max_left B₀ 0)
    have hin_eq : (W₁.mulVec u.ofLp) k = ⟪v_k, u⟫_ℝ := by
      simp only [v_k, Matrix.mulVec, dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have ht_mem : (W₁.mulVec u.ofLp) k + b₁ k ∈ Set.Icc (-M_k) M_k := by
      rw [hin_eq]
      have hin_le : |⟪v_k, u⟫_ℝ| ≤ ‖v_k‖ * R_q :=
        (Real.norm_eq_abs _ ▸ norm_inner_le_norm v_k u).trans
          (mul_le_mul_of_nonneg_left hu_norm (norm_nonneg v_k))
      exact abs_le.mp ((abs_add_le _ _).trans (by dsimp [M_k]; linarith))
    have hev : P_k.eval σ u =
        ((∑ j : Fin N₂, w j * σ (α j * ((W₁.mulVec u.ofLp) k + b₁ k) + β j) : ℝ) : ℂ) := by
      simp only [P_k, ShallowNetwork.eval_apply, hin_eq, inner_smul_left,
        RCLike.conj_to_real, Complex.ofReal_sum, Complex.ofReal_mul]
      refine Finset.sum_congr rfl fun j _ ↦ congrArg ((w j : ℂ) * ·)
        (congrArg Complex.ofReal (congrArg σ ?_))
      ring
    rw [hev, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    nlinarith [(h1d _ ht_mem).le, abs_nonneg (w₂ k)]
  choose R_k P_k hPk_bound using hbranch
  have hfin_sum : ∀ (s : Finset (Fin N₁)), ∃ (R : ℕ) (P : ShallowNetwork d R),
      ∀ u : EuclideanDomain d, P.eval σ u = ∑ k ∈ s, (P_k k).eval σ u := by
    classical
    intro s; induction s using Finset.induction_on with
    | empty => exact ⟨0, ⟨0, 0, 0⟩, fun _ ↦ by simp⟩
    | insert k₀ s hk₀ ih =>
      rcases ih with ⟨R_s, P_s, hPs⟩
      exact ⟨R_k k₀ + R_s, ⟨Fin.addCases (P_k k₀).w P_s.w, Fin.addCases (P_k k₀).b P_s.b,
        Fin.addCases (P_k k₀).c P_s.c⟩, fun u ↦ by
          rw [ShallowNetwork.eval_apply, Fin.sum_univ_add]
          simp only [Fin.addCases_left, Fin.addCases_right, ← ShallowNetwork.eval_apply, hPs u,
            Finset.sum_insert hk₀]⟩
  obtain ⟨R_sum, P_sum, hP_sum⟩ := hfin_sum Finset.univ
  let P_tot : ShallowNetwork d (R_sum + 1) :=
    ⟨Fin.snoc P_sum.w 0, Fin.snoc P_sum.b x₀, Fin.snoc P_sum.c (((b₂ / σ x₀ : ℝ) : ℂ))⟩
  refine ⟨R_sum + 1, P_tot, fun u hu ↦ ?_⟩
  have hP_tot_eval : P_tot.eval σ u = (∑ k : Fin N₁, (P_k k).eval σ u) + (b₂ : ℂ) := by
    rw [ShallowNetwork.eval_apply, Fin.sum_univ_castSucc]
    simp only [P_tot, Fin.snoc_castSucc, Fin.snoc_last, inner_zero_left, zero_add]
    rw [← ShallowNetwork.eval_apply, hP_sum u, ← Complex.ofReal_mul, div_mul_cancel₀ b₂ hx₀]
  let sigVal : ℝ :=
    (NeuralNetwork.ANN.singleHiddenLayer W₁ b₁ w₂ b₂).realizeEuclidScalar Real.sigmoid rfl rfl u
  have hsig_eq : (sigVal : ℂ) =
      (∑ k : Fin N₁, ((w₂ k * Real.sigmoid ((W₁.mulVec u.ofLp) k + b₁ k) : ℝ) : ℂ)) + (b₂ : ℂ) := by
    rw [← Complex.ofReal_sum, ← Complex.ofReal_add]
    exact congrArg Complex.ofReal
      (NeuralNetwork.ANN.realizeEuclidScalar_singleHiddenLayer W₁ b₁ w₂ b₂ Real.sigmoid u)
  have hdiff_sig : ‖P_tot.eval σ u - (sigVal : ℂ)‖ < δ / 2 := by
    rw [hP_tot_eval, hsig_eq, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
    calc ‖∑ k : Fin N₁, ((P_k k).eval σ u -
            ((w₂ k * Real.sigmoid ((W₁.mulVec u.ofLp) k + b₁ k) : ℝ) : ℂ))‖
        ≤ ∑ k : Fin N₁, ‖(P_k k).eval σ u -
            ((w₂ k * Real.sigmoid ((W₁.mulVec u.ofLp) k + b₁ k) : ℝ) : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ k : Fin N₁, (|w₂ k| + 1) * η := Finset.sum_le_sum fun k _ ↦ hPk_bound k u hu
      _ = W_sum * η := by rw [← Finset.sum_mul]
      _ < (W_sum + 1) * η := mul_lt_mul_of_pos_right (by linarith) hη_pos
      _ = δ / 2 := mul_div_cancel₀ (δ / 2) hW_pos.ne'
  have hsig_f : ‖(sigVal : ℂ) - (f u : ℂ)‖ < δ / 2 := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact hsig u hu
  calc ‖P_tot.eval σ u - (f u : ℂ)‖
      = ‖(P_tot.eval σ u - (sigVal : ℂ)) + ((sigVal : ℂ) - (f u : ℂ))‖ := by abel_nf
    _ ≤ ‖P_tot.eval σ u - (sigVal : ℂ)‖ + ‖(sigVal : ℂ) - (f u : ℂ)‖ := norm_add_le _ _
    _ < δ / 2 + δ / 2 := add_lt_add hdiff_sig hsig_f
    _ = δ := add_halves δ

/-- **Proposition 1 (Repaired, Proposition A.1 — General $\mathcal{C}^{\mathrm{nn}}$)**: for
every architecture `kind : ArchKind` and every continuous non-polynomial activation $\sigma$,
$\mathcal{C}^{\mathrm{nn}}$ is dense in $L^2(\mathcal{Q})$ on any compact
$\mathcal{Q} \subseteq \mathbb{R}^d$. -/
theorem hasUniversalApprox_of_continuous_nonpoly {d : ℕ} (kind : ArchKind)
    {Q : Set (EuclideanDomain d)} {σ : ℝ → ℝ} (hQ : IsCompact Q) (hσ : Continuous σ)
    (hnonpoly : ∀ p : Polynomial ℝ, σ ≠ fun x ↦ p.eval x) :
    HasUniversalApprox kind σ Q :=
  hasUniversalApprox_of_sh kind (hasUniversalApprox_sh_of_continuous_nonpoly hQ hσ hnonpoly)

/-! #### Counterexample to Literal Unguarded Proposition 1 -/

private def castEuclid' {m n : ℕ} (h : m = n) (v : EuclideanDomain m) : EuclideanDomain n :=
  WithLp.toLp 2 (NeuralNetwork.castVec h.symm v.ofLp)

private theorem inner_castEuclid'_symm {m n : ℕ} (h : m = n) (w : EuclideanDomain m)
    (u : EuclideanDomain n) : ⟪castEuclid' h w, u⟫_ℝ = ⟪w, castEuclid' h.symm u⟫_ℝ := by
  subst h; rfl

private theorem hiddenLayers_eval_eq_castEuclid' : {d m : ℕ} → (H : HiddenLayers d m) →
    (h : H.numHidden = 0) → (σ : ℝ → ℝ) → (u : EuclideanDomain d) →
    H.eval σ u = castEuclid' (H.dim_eq_of_numHidden_eq_zero h) u
  | _, _, .nil _, _, _, u => by rw [HiddenLayers.eval_nil]; rfl
  | _, _, .cons _ _, h, _, _ => by rw [HiddenLayers.numHidden_cons] at h; omega

/-- Point-indicator activation $\sigma_0 = \mathbf{1}_{\{0\}}$, which is Borel measurable,
bounded in $[0, 1]$, and not a polynomial, yet vanishes almost everywhere on $\mathbb{R}$. -/
noncomputable def pointIndicatorAct (x : ℝ) : ℝ :=
  if x = 0 then 1 else 0

theorem pointIndicatorAct_def :
    pointIndicatorAct = fun x : ℝ ↦ if x = 0 then (1 : ℝ) else 0 := by rfl

@[simp] theorem pointIndicatorAct_apply (x : ℝ) :
    pointIndicatorAct x = if x = 0 then 1 else 0 := by rfl

theorem pointIndicatorAct_not_polynomial :
    ∀ p : Polynomial ℝ, pointIndicatorAct ≠ fun x ↦ p.eval x := by
  intro p hp
  have hlim : Tendsto (fun n : ℕ ↦ p.eval (1 / ((n : ℝ) + 1))) atTop (nhds (p.eval 0)) :=
    (p.continuous.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  have hzero : (fun n : ℕ ↦ p.eval (1 / ((n : ℝ) + 1))) = fun _ ↦ 0 := funext fun n ↦ by
    rw [← congrFun hp]
    have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
    simp [hne]
  rw [hzero] at hlim
  have hp0 : p.eval 0 = 0 := tendsto_nhds_unique hlim tendsto_const_nhds
  have hp1 : p.eval 0 = 1 := by rw [← congrFun hp]; simp
  linarith

private theorem ae_const_pointIndicator_affine {Q₁ : Set (EuclideanDomain 1)} (a b : ℝ) :
    ∃ c : ℝ, ∀ᵐ u ∂(qMeasure Q₁), pointIndicatorAct (a * u.ofLp 0 + b) = c := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact ⟨pointIndicatorAct b, Filter.Eventually.of_forall fun _ ↦ by simp⟩
  · refine ⟨0, ?_⟩
    let u₀ : EuclideanDomain 1 := WithLp.toLp 2 fun _ ↦ -b / a
    have hsub : {u : EuclideanDomain 1 | pointIndicatorAct (a * u.ofLp 0 + b) ≠ 0} ⊆ {u₀} := by
      intro u hu
      simp only [Set.mem_ofPred_eq, pointIndicatorAct_apply, ne_eq, ite_eq_right_iff, one_ne_zero,
        imp_false, Decidable.not_not] at hu
      ext i; fin_cases i
      have : u.ofLp 0 = -b / a := by field_simp [ha]; linarith
      simpa [u₀] using this
    rw [ae_iff]
    refine measure_mono_null hsub ?_
    rw [qMeasure_def]
    exact nonpos_iff_eq_zero.mp
      ((Measure.restrict_apply_le Q₁ {u₀}).trans_eq (measure_singleton u₀))

/-- **Counterexample to Literal Unguarded Proposition 1**: on the compact
domain $\overline{B(0, 2)} \subseteq \mathbb{R}^1$, `pointIndicatorAct` is not a polynomial, yet
none of $\mathcal{C}^{\mathrm{sh}}$, $\mathcal{C}^{\mathrm{ds}}$, or $\mathcal{C}^{\mathrm{d}}$ is
dense in $L^2(\mathcal{Q})$. -/
theorem not_hasUniversalApprox_pointIndicator (kind : ArchKind) :
    let Q₁ : Set (EuclideanDomain 1) := Metric.closedBall 0 2
    IsCompact Q₁ ∧ (∀ p : Polynomial ℝ, pointIndicatorAct ≠ fun x ↦ p.eval x) ∧
      ¬ HasUniversalApprox kind pointIndicatorAct Q₁ := by
  intro Q₁
  refine ⟨isCompact_closedBall 0 2, pointIndicatorAct_not_polynomial, fun hUA ↦ ?_⟩
  have hae_hidden : ∀ {m : ℕ} (H : HiddenLayers 1 m), 1 ≤ H.numHidden →
      ∃ v : EuclideanDomain m, ∀ᵐ u ∂(qMeasure Q₁), H.eval pointIndicatorAct u = v := by
    intro m H hnum
    cases H with
    | nil _ => simp at hnum
    | @cons _ k _ head tail =>
      have hcoord : ∀ i : Fin k, ∃ c : ℝ, ∀ᵐ u ∂(qMeasure Q₁),
          pointIndicatorAct ((head.eval u.ofLp) i) = c := fun i ↦ by
        have heq_aff : ∀ u : EuclideanDomain 1,
            (head.eval u.ofLp) i = head.weight i 0 * u.ofLp 0 + head.bias i := fun u ↦ by
          simp [NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct]
        simpa only [heq_aff] using
          ae_const_pointIndicator_affine (Q₁ := Q₁) (head.weight i 0) (head.bias i)
      choose c hc using hcoord
      refine ⟨tail.eval pointIndicatorAct (WithLp.toLp 2 c), ?_⟩
      filter_upwards [ae_all_iff.mpr hc] with u hu
      simp only [HiddenLayers.eval_cons]; congr 1; ext i; exact hu i
  have hae_nn : ∀ g : L2Q Q₁, InNNClass kind pointIndicatorAct g →
      ∃ z : ℂ, ∀ᵐ u ∂(qMeasure Q₁), g u = z := by
    intro g hg
    have hg_d : InDeepClass pointIndicatorAct g := by
      cases kind with
      | sh =>
        exact inDeepClass_of_inDeepSharedClass
          (inDeepSharedClass_of_inShallowClass ((inNNClass_sh_iff _ _).mp hg))
      | ds => exact inDeepClass_of_inDeepSharedClass ((inNNClass_ds_iff _ _).mp hg)
      | d => exact (inNNClass_d_iff _ _).mp hg
    rw [inDeepClass_iff] at hg_d
    obtain ⟨J, hJ_at⟩ := hg_d
    rw [inDeepClassAt_iff] at hJ_at
    rcases hJ_at with ⟨hJ, R, P, hP, rfl⟩
    have hbranch : ∀ r : Fin R, ∃ z : ℂ, ∀ᵐ u ∂(qMeasure Q₁),
        P.c r * (pointIndicatorAct (⟪P.w r, (P.hidden r).eval pointIndicatorAct u⟫_ℝ +
          P.b r) : ℂ) = z := fun r ↦ by
      rcases eq_or_lt_of_le hJ with rfl | hJ2
      · have h0 : (P.hidden r).numHidden = 0 := Nat.succ.inj (P.depth_eq r)
        have hdim := HiddenLayers.dim_eq_of_numHidden_eq_zero (P.hidden r) h0
        let w₀ : EuclideanDomain 1 := castEuclid' hdim.symm (P.w r)
        obtain ⟨c, hc⟩ := ae_const_pointIndicator_affine (Q₁ := Q₁) (w₀.ofLp 0) (P.b r)
        refine ⟨P.c r * (c : ℂ), hc.mono fun u hu ↦ ?_⟩
        have hinner : ⟪P.w r, (P.hidden r).eval pointIndicatorAct u⟫_ℝ = w₀.ofLp 0 * u.ofLp 0 := by
          rw [hiddenLayers_eval_eq_castEuclid' (P.hidden r) h0 pointIndicatorAct u]
          have hsymm : ⟪w₀, u⟫_ℝ = ⟪P.w r, castEuclid' hdim u⟫_ℝ := by
            dsimp only [w₀]; exact inner_castEuclid'_symm hdim.symm (P.w r) u
          rw [← hsymm, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
            Fin.sum_univ_one, mul_comm]
        rw [hinner, hu]
      · obtain ⟨v, hv⟩ := hae_hidden (P.hidden r) (by have := P.depth_eq r; omega)
        exact ⟨P.c r * (pointIndicatorAct (⟪P.w r, v⟫_ℝ + P.b r) : ℂ),
          hv.mono fun u hu ↦ by rw [hu]⟩
    choose z hz using hbranch
    exact ⟨∑ r : Fin R, z r, hP.coeFn_toLp.trans ((ae_all_iff.mpr hz).mono fun u hu ↦ by
      rw [DeepNetwork.eval_apply]; exact Finset.sum_congr rfl fun r _ ↦ hu r)⟩
  let x₁ : EuclideanDomain 1 := EuclideanSpace.single 0 (3 / 2)
  let A : Set (EuclideanDomain 1) := Metric.ball 0 (1 / 2)
  let B : Set (EuclideanDomain 1) := Metric.ball x₁ (1 / 2)
  have hA_sub : A ⊆ Q₁ :=
    (Metric.ball_subset_ball (by norm_num)).trans Metric.ball_subset_closedBall
  have hB_sub : B ⊆ Q₁ := fun u hu ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    rw [Metric.mem_ball, dist_eq_norm] at hu
    have hx₁ : ‖x₁‖ = 3 / 2 := by simp [x₁]
    calc ‖u‖ = ‖(u - x₁) + x₁‖ := by abel_nf
      _ ≤ ‖u - x₁‖ + ‖x₁‖ := norm_add_le _ _
      _ ≤ 2 := by linarith
  have hdisj : Disjoint A B := Set.disjoint_left.mpr fun u huA huB ↦ by
    rw [Metric.mem_ball, dist_zero_right] at huA
    rw [Metric.mem_ball, dist_eq_norm] at huB
    have hx₁ : ‖x₁‖ = 3 / 2 := by simp [x₁]
    have htri : ‖x₁‖ ≤ ‖u‖ + ‖x₁ - u‖ := by simpa [sub_add_cancel] using norm_add_le u (x₁ - u)
    rw [norm_sub_rev] at htri; linarith
  have hball_pos : ∀ {S : Set (EuclideanDomain 1)} {x : EuclideanDomain 1},
      S = Metric.ball x (1 / 2) → S ⊆ Q₁ → 0 < (qMeasure Q₁ S).toReal ∧ qMeasure Q₁ S ≠ ∞ := by
    intro S x hS hsub
    subst hS
    have hq : qMeasure Q₁ (Metric.ball x (1 / 2)) = volume (Metric.ball x (1 / 2)) := by
      rw [qMeasure_def, Measure.restrict_apply Metric.isOpen_ball.measurableSet,
        Set.inter_eq_left.mpr hsub]
    rw [hq]
    exact ⟨ENNReal.toReal_pos
      (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr (by norm_num))).ne'
      measure_ball_lt_top.ne, measure_ball_lt_top.ne⟩
  obtain ⟨hA_pos, hA_fin⟩ := hball_pos rfl hA_sub
  obtain ⟨hB_pos, _⟩ := hball_pos rfl hB_sub
  let φ : L2Q Q₁ := indicatorConstLp 2 Metric.isOpen_ball.measurableSet hA_fin (1 : ℂ)
  let c_min : ℝ := min (qMeasure Q₁ A).toReal (qMeasure Q₁ B).toReal
  have hc_pos : 0 < c_min := lt_min hA_pos hB_pos
  let ε₀ : ℝ := Real.sqrt (c_min / 2)
  have hε₀_pos : 0 < ε₀ := Real.sqrt_pos.mpr (half_pos hc_pos)
  obtain ⟨g, hg_nn, hnorm_lt⟩ := hUA φ ε₀ hε₀_pos
  obtain ⟨z, hz_ae⟩ := hae_nn g hg_nn
  have hsq_eq : ‖φ - g‖ ^ 2 = ∫ u, ‖(φ - g) u‖ ^ 2 ∂(qMeasure Q₁) := by
    rw [← l2Inner_self_re (φ - g), l2Inner_def, L2.inner_def]
    have hre := Complex.reCLM.integral_comp_comm (L2.integrable_inner (𝕜 := ℂ) (φ - g) (φ - g))
    change Complex.reCLM (∫ u, ⟪(φ - g) u, (φ - g) u⟫_ℂ ∂(qMeasure Q₁)) = _
    rw [← hre]
    exact integral_congr_ae (Filter.Eventually.of_forall fun u ↦ by
      simp [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow])
  have hint_sub : Integrable (fun u ↦ ‖(φ - g) u‖ ^ 2) (qMeasure Q₁) :=
    (Lp.memLp (φ - g)).integrable_norm_pow two_ne_zero
  have hsum_le : (∫ u in A, ‖(φ - g) u‖ ^ 2 ∂(qMeasure Q₁)) +
      (∫ u in B, ‖(φ - g) u‖ ^ 2 ∂(qMeasure Q₁)) ≤ ‖φ - g‖ ^ 2 := by
    rw [hsq_eq, ← setIntegral_union hdisj Metric.isOpen_ball.measurableSet
      hint_sub.integrableOn hint_sub.integrableOn]
    exact setIntegral_le_integral hint_sub (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
  have h_ae_val : ∀ᵐ u ∂(qMeasure Q₁),
      ‖(φ - g) u‖ ^ 2 = ‖Set.indicator A (fun _ ↦ (1 : ℂ)) u - z‖ ^ 2 := by
    filter_upwards [Lp.coeFn_sub φ g,
      indicatorConstLp_coeFn (p := 2) (hs := Metric.isOpen_ball.measurableSet) (hμs := hA_fin)
        (c := (1 : ℂ)), hz_ae] with u hsub hφ_coe hg_coe
    rw [hsub, Pi.sub_apply, hφ_coe, hg_coe]
  have hint_A : ∫ u in A, ‖(φ - g) u‖ ^ 2 ∂(qMeasure Q₁) =
      (qMeasure Q₁ A).toReal * ‖(1 : ℂ) - z‖ ^ 2 := by
    have haeA : ∀ᵐ u ∂(qMeasure Q₁).restrict A, ‖(φ - g) u‖ ^ 2 = ‖(1 : ℂ) - z‖ ^ 2 := by
      filter_upwards [ae_restrict_of_ae h_ae_val,
        ae_restrict_mem Metric.isOpen_ball.measurableSet] with u h1 huA
      rw [h1, Set.indicator_of_mem huA]
    rw [integral_congr_ae haeA, integral_const, Measure.real, Measure.restrict_apply_univ,
      smul_eq_mul]
  have hint_B : ∫ u in B, ‖(φ - g) u‖ ^ 2 ∂(qMeasure Q₁) =
      (qMeasure Q₁ B).toReal * ‖z‖ ^ 2 := by
    have haeB : ∀ᵐ u ∂(qMeasure Q₁).restrict B, ‖(φ - g) u‖ ^ 2 = ‖z‖ ^ 2 := by
      filter_upwards [ae_restrict_of_ae h_ae_val,
        ae_restrict_mem Metric.isOpen_ball.measurableSet] with u h1 huB
      rw [h1, Set.indicator_of_notMem (Set.disjoint_right.mp hdisj huB), zero_sub, norm_neg]
    rw [integral_congr_ae haeB, integral_const, Measure.real, Measure.restrict_apply_univ,
      smul_eq_mul]
  have htri : (1 : ℝ) ≤ ‖(1 : ℂ) - z‖ + ‖z‖ := by simpa using norm_add_le ((1 : ℂ) - z) z
  have hsq_z : 2⁻¹ ≤ ‖(1 : ℂ) - z‖ ^ 2 + ‖z‖ ^ 2 := by nlinarith [sq_nonneg (‖(1 : ℂ) - z‖ - ‖z‖)]
  have hlo : c_min / 2 ≤ ‖φ - g‖ ^ 2 := by
    have hA_ge : c_min * ‖(1 : ℂ) - z‖ ^ 2 ≤ (qMeasure Q₁ A).toReal * ‖(1 : ℂ) - z‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_left (qMeasure Q₁ A).toReal (qMeasure Q₁ B).toReal)
        (sq_nonneg ‖(1 : ℂ) - z‖)
    have hB_ge : c_min * ‖z‖ ^ 2 ≤ (qMeasure Q₁ B).toReal * ‖z‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_right (qMeasure Q₁ A).toReal (qMeasure Q₁ B).toReal)
        (sq_nonneg ‖z‖)
    have hcm := mul_le_mul_of_nonneg_left hsq_z hc_pos.le
    linarith [hsum_le, hint_A, hint_B]
  have hhi : ‖φ - g‖ ^ 2 < c_min / 2 := by
    have h1 : ‖φ - g‖ ^ 2 < ε₀ ^ 2 := sq_lt_sq.mpr
      (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_pos hε₀_pos])
    rwa [Real.sq_sqrt (half_pos hc_pos).le] at h1
  linarith

end UniversalApproximation

end Papers.arxiv_2601_00284
