module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hideaki Iiduka, "Muon Converges under
   Heavy-Tailed Noise: Nonconvex Hölder-Smooth Empirical Risk Minimization", arXiv:2603.15059
   (v2), https://arxiv.org/abs/2603.15059. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund
public import Papers.arxiv_2603_15059.MiniBatchProperties
public import Papers.arxiv_2603_15059.StepSizeSchedules

import Mathlib.Order.Filter.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Muon Without Momentum (`β = 0`): Descent, Almost-Sure Convergence, and Rates

Formalizes Section 4 (and the `β = 0` polynomial rate of Section 1.3.3) of Hideaki Iiduka's *"Muon
Converges under Heavy-Tailed Noise: Nonconvex Hölder-Smooth Empirical Risk Minimization"*
(`arXiv:2603.15059v2`), analyzing the Muon optimizer without momentum (`β = 0`) on nonconvex
`(ν, L_i)`-Hölder-smooth empirical risk minimization under heavy-tailed `p`-variance stochastic
gradient noise (`1 < p ≤ 2`) without requiring the mini-batch SGD compatibility condition
`1 + ν ≤ p`:

- **Canonical thin-SVD Stiefel projection and Muon (`β = 0`) recursion**
  (`\eqref{Muon_without_beta}`, lines 765–775): defines `stiefelThinSVDProj`, `muonNoMomentumSeq`,
  and `muonNoMomentumOrth` via thin singular value decomposition
  (`Matrix.exists_thinSVD_of_card_le`), proving metric projection attainment onto
  `Matrix.stiefelMatrixSet m n` and bridging to `StochasticBatchProcess` on finite discrete sample
  spaces.
- **Automatic measurability and trajectory-ball integrability**: deduces `ℱ t`-measurability of
  `O t` directly from `W (t + 1) = W t - η t • O t` and `0 < η t`, establishes the deterministic
  pathwise radius bound `‖W t ω - W₀‖ ≤ √n * ∑ s < t, η s`, and proves unconditional `L¹(μ)`
  integrability of `erm f (W t ·)`, `ermGrad grad (W t ·)`, and `O t` at every step `t : ℕ` with
  zero auxiliary measurability or integrability hypotheses.
- **Descent property** (Lemma 4.1, `\eqref{ineq_muon_without}`,
  lines 785–916): proves the search-direction bound (i) via the `G_t = G_{1,t} + G_{2,t}`
  decomposition and nuclear-norm duality, the quantitative one-step conditional expectation
  inequality `\eqref{ineq_muon_without}`, the strict descent inequality (ii) when
  `∇f(W_t) ≠ 0` a.s., and the `ε`-descent corollary for vanishing step/noise schedules.
- **Almost-sure convergence** (Theorem 4.1, lines 921–937):
  applies the Robbins–Siegmund theorem (`MeasureTheory.IsAlmostSupermartingale`) along the past
  filtration `pastFiltration ℱ` to prove almost-sure summability of `∑ η_t ‖∇f(W_t)‖_F`,
  almost-sure convergence of `f(W_t) - f^\star`, coboundedness-guarded `liminf ‖∇f(W_t)‖_F = 0`
  (both in `ℝ≥0∞` and `ℝ`), and existence of an almost-surely convergent subsequence
  `∇f(W_{φ(k)}) → 0`.
- **Upper and lower Cesàro convergence rates and `O(1 / T^{1 - a})` polynomial rate** (Theorem
  4.2, lines 943–994; Section 1.3.3, line 165;
  Theorem 4.3, lines 999–1048): proves both
  finite-horizon and infinite-series `O(1 / ∑_{t=0}^{T-1} η_t)` upper bounds on the step-weighted
  expected gradient norm, the explicit `O(1 / T^{1 - a})` Cesàro and minimum-iterate rates under
  polynomial step sizes and geometric batch growth, and the local-convexity
  `Ω(1 / ∑_{t=t_2}^{T+t_2-1} η_t)` lower bounds.

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `stiefelThinSVDProj`, `stiefelThinSVDProj_mem_metricProjSet`,
  `stiefelThinSVDProj_mem_stiefelMatrixSet`
- `muonNoMomentumSeq`, `muonNoMomentumOrth`, `muonNoMomentumOrth_mem_metricProjSet`,
  `stochasticBatchProcess_muonNoMomentumSeq`
- `muon_no_momentum_orth_measurable`, `muon_no_momentum_norm_sub_init_le`,
  `muon_no_momentum_integrable_erm`, `muon_no_momentum_integrable_ermGrad`,
  `muon_no_momentum_integrable_orth`
- `muon_no_momentum_descent_dir`, `muon_no_momentum_condExp_erm_succ_le`,
  `muon_no_momentum_condExp_erm_succ_lt`, `muon_no_momentum_eventually_condExp_lt_add_eps`
- `muon_no_momentum_isAlmostSupermartingale`, `muon_no_momentum_ae_convergence`
- `muon_no_momentum_expected_grad_step_le`, `muon_no_momentum_rate_upper_finset`,
  `muon_no_momentum_rate_upper`, `muon_no_momentum_rate_upper_avgLowerBound`,
  `muon_no_momentum_polynomial_step_rate`
- `muon_no_momentum_condExp_erm_succ_ge`, `muon_no_momentum_rate_lower`

## Source correspondence

- Section 1.3.3 (`\label{sec:1.3.3}`, line 165), `\eqref{Muon_without_beta}` (lines 765–775),
  `\label{lem:muon_without_descent}` and `\eqref{ineq_muon_without}` (Lemma 4.1, lines 785–916),
  `\label{thm:muon_without_convergence}` (Theorem 4.1, lines 921–937),
  `\label{thm:muon_without_convergence_rate_upper}` (Theorem 4.2, lines 943–994), and
  `\label{thm:muon_without_convergence_rate_lower}` (Theorem 4.3, lines 999–1048) in
  `iiduka2026_v1.tex` (`arXiv:2603.15059v2`).

## Formalization Notes

- In Theorem 4.3, the constant
  `C_4 := (1 / √n) * inf {𝔼[f(W_{t_2})] - 𝔼[f(W_t)] : t ≥ t_2}` inherits the `t = t_2` evaluation
  from Assumption 3.1(A4), which forces `C_4 = 0` under `C_4 ≥ 0`; both the explicit telescoping
  gap `(𝔼[f(W_{t_2})] - 𝔼[f(W_{T + t_2})]) / √n` and the `C_4` bound are proved (see
  `README.md#formalization-notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2603_15059

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal InnerProductSpace Matrix Matrix.Norms.Frobenius
open scoped Papers.arxiv_2603_15059

/-! ### Canonical thin-SVD Stiefel projection and Muon (`β = 0`) recursion
(`\eqref{Muon_without_beta}`, lines 765–775) -/

section CanonicalSequence

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- Canonical orthogonal polar factor `U Vᵀ` extracted from a thin singular value decomposition of
`G : Matrix m n ℝ` when `Fintype.card n ≤ Fintype.card m`, minimizing the Frobenius distance to `G`
over `Matrix.stiefelMatrixSet m n`. -/
def stiefelThinSVDProj (hcard : Fintype.card n ≤ Fintype.card m) (G : Matrix m n ℝ) :
    Matrix m n ℝ :=
  let svd := Matrix.exists_thinSVD_of_card_le hcard G
  svd.choose * (svd.choose_spec.choose)ᵀ

/-- Definitional unfolding of `stiefelThinSVDProj`. -/
theorem stiefelThinSVDProj_def (hcard : Fintype.card n ≤ Fintype.card m) (G : Matrix m n ℝ) :
    stiefelThinSVDProj hcard G =
      (Matrix.exists_thinSVD_of_card_le hcard G).choose *
        ((Matrix.exists_thinSVD_of_card_le hcard G).choose_spec.choose)ᵀ := by
  rfl

/-- For every `G : Matrix m n ℝ` with `Fintype.card n ≤ Fintype.card m`,
`stiefelThinSVDProj hcard G` attains the Frobenius metric projection of `G` onto
`Matrix.stiefelMatrixSet m n`. -/
theorem stiefelThinSVDProj_mem_metricProjSet (hcard : Fintype.card n ≤ Fintype.card m)
    (G : Matrix m n ℝ) :
    stiefelThinSVDProj hcard G ∈
      NormedSpace.metricProjSet (Matrix.stiefelMatrixSet m n) G := by
  let svd := Matrix.exists_thinSVD_of_card_le hcard G
  obtain ⟨hU, hV, hVVt, hG, _⟩ := svd.choose_spec.choose_spec
  exact Matrix.mul_transpose_mem_metricProjSet_stiefelMatrixSet hU hV hVVt
    (fun k ↦ G.toEuclideanLin.singularValues_nonneg k) hG

/-- Every `stiefelThinSVDProj hcard G` belongs to the Stiefel manifold
`Matrix.stiefelMatrixSet m n`. -/
theorem stiefelThinSVDProj_mem_stiefelMatrixSet (hcard : Fintype.card n ≤ Fintype.card m)
    (G : Matrix m n ℝ) :
    stiefelThinSVDProj hcard G ∈ Matrix.stiefelMatrixSet m n :=
  NormedSpace.metricProjSet_subset (Matrix.stiefelMatrixSet m n) G
    (stiefelThinSVDProj_mem_metricProjSet hcard G)

/-- Canonical iterate sequence `W : ℕ → Ω → Matrix m n ℝ` generated by Muon without momentum
(`β = 0`) from deterministic initial point `W₀` via `stiefelThinSVDProj` applied to the mini-batch
stochastic gradient at each step `t`. -/
def muonNoMomentumSeq {Ω Ξ : Type*} (hcard : Fintype.card n ≤ Fintype.card m)
    (η : ℕ → ℝ) (b : ℕ → ℕ) (g : Ξ → Matrix m n ℝ → Matrix m n ℝ)
    (ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ) (W₀ : Matrix m n ℝ) : ℕ → Ω → Matrix m n ℝ
  | 0, _ => W₀
  | t + 1, ω =>
      let Wt := muonNoMomentumSeq hcard η b g ξ W₀ t ω
      Wt - η t • stiefelThinSVDProj hcard (miniBatchGrad (b t) g (ξ t ω) Wt)

/-- Canonical semi-orthogonal update direction `O t ω` associated with `muonNoMomentumSeq` at step
`t`. -/
def muonNoMomentumOrth {Ω Ξ : Type*} (hcard : Fintype.card n ≤ Fintype.card m)
    (η : ℕ → ℝ) (b : ℕ → ℕ) (g : Ξ → Matrix m n ℝ → Matrix m n ℝ)
    (ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ) (W₀ : Matrix m n ℝ) (t : ℕ) (ω : Ω) : Matrix m n ℝ :=
  stiefelThinSVDProj hcard
    (miniBatchGrad (b t) g (ξ t ω) (muonNoMomentumSeq hcard η b g ξ W₀ t ω))

/-- Definitional unfolding of `muonNoMomentumOrth`. -/
theorem muonNoMomentumOrth_def {Ω Ξ : Type*} (hcard : Fintype.card n ≤ Fintype.card m)
    (η : ℕ → ℝ) (b : ℕ → ℕ) (g : Ξ → Matrix m n ℝ → Matrix m n ℝ)
    (ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ) (W₀ : Matrix m n ℝ) :
    muonNoMomentumOrth hcard η b g ξ W₀ = fun t ω ↦
      stiefelThinSVDProj hcard
        (miniBatchGrad (b t) g (ξ t ω) (muonNoMomentumSeq hcard η b g ξ W₀ t ω)) := by
  rfl

/-- Evaluation of `muonNoMomentumOrth` at step `t` and sample `ω`. -/
@[simp, grind =]
theorem muonNoMomentumOrth_apply {Ω Ξ : Type*} (hcard : Fintype.card n ≤ Fintype.card m)
    (η : ℕ → ℝ) (b : ℕ → ℕ) (g : Ξ → Matrix m n ℝ → Matrix m n ℝ)
    (ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ) (W₀ : Matrix m n ℝ) (t : ℕ) (ω : Ω) :
    muonNoMomentumOrth hcard η b g ξ W₀ t ω =
      stiefelThinSVDProj hcard
        (miniBatchGrad (b t) g (ξ t ω) (muonNoMomentumSeq hcard η b g ξ W₀ t ω)) := by
  rfl

/-- Initial iterate of `muonNoMomentumSeq` at `t = 0`. -/
@[simp, grind =]
theorem muonNoMomentumSeq_zero {Ω Ξ : Type*} (hcard : Fintype.card n ≤ Fintype.card m)
    (η : ℕ → ℝ) (b : ℕ → ℕ) (g : Ξ → Matrix m n ℝ → Matrix m n ℝ)
    (ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ) (W₀ : Matrix m n ℝ) (ω : Ω) :
    muonNoMomentumSeq hcard η b g ξ W₀ 0 ω = W₀ := by
  rfl

/-- One-step recursion of `muonNoMomentumSeq` at `t + 1`. -/
@[simp, grind =]
theorem muonNoMomentumSeq_succ {Ω Ξ : Type*} (hcard : Fintype.card n ≤ Fintype.card m)
    (η : ℕ → ℝ) (b : ℕ → ℕ) (g : Ξ → Matrix m n ℝ → Matrix m n ℝ)
    (ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ) (W₀ : Matrix m n ℝ) (t : ℕ) (ω : Ω) :
    muonNoMomentumSeq hcard η b g ξ W₀ (t + 1) ω =
      muonNoMomentumSeq hcard η b g ξ W₀ t ω -
        η t • muonNoMomentumOrth hcard η b g ξ W₀ t ω := by
  rfl

/-- At every step `t` and sample point `ω`, `muonNoMomentumOrth` lies in the Stiefel Frobenius
metric projection set of the mini-batch gradient at `muonNoMomentumSeq`. -/
theorem muonNoMomentumOrth_mem_metricProjSet {Ω Ξ : Type*}
    (hcard : Fintype.card n ≤ Fintype.card m) (η : ℕ → ℝ) (b : ℕ → ℕ)
    (g : Ξ → Matrix m n ℝ → Matrix m n ℝ) (ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ)
    (W₀ : Matrix m n ℝ) (t : ℕ) (ω : Ω) :
    muonNoMomentumOrth hcard η b g ξ W₀ t ω ∈
      NormedSpace.metricProjSet (Matrix.stiefelMatrixSet m n)
        (miniBatchGrad (b t) g (ξ t ω) (muonNoMomentumSeq hcard η b g ξ W₀ t ω)) :=
  stiefelThinSVDProj_mem_metricProjSet hcard _

private def muonDetHist {Ξ : Type*} (hcard : Fintype.card n ≤ Fintype.card m)
    (η : ℕ → ℝ) (b : ℕ → ℕ) (g : Ξ → Matrix m n ℝ → Matrix m n ℝ) (W₀ : Matrix m n ℝ) :
    ∀ t : ℕ, (∀ s : Fin t, Fin (b s.1) → Ξ) → Matrix m n ℝ
  | 0, _ => W₀
  | t + 1, h =>
      let Wt := muonDetHist hcard η b g W₀ t (fun s ↦ h s.castSucc)
      Wt - η t • stiefelThinSVDProj hcard (miniBatchGrad (b t) g (h (Fin.last t)) Wt)

private theorem muonNoMomentumSeq_eq_muonDetHist {Ω Ξ : Type*}
    (hcard : Fintype.card n ≤ Fintype.card m) (η : ℕ → ℝ) (b : ℕ → ℕ)
    (g : Ξ → Matrix m n ℝ → Matrix m n ℝ) (ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ)
    (W₀ : Matrix m n ℝ) (t : ℕ) (ω : Ω) :
    muonNoMomentumSeq hcard η b g ξ W₀ t ω =
      muonDetHist hcard η b g W₀ t (fun s ↦ ξ s.1 ω) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hcast : (fun s : Fin t ↦ ξ (s.castSucc).1 ω) = fun s : Fin t ↦ ξ s.1 ω := by
      ext s
      simp only [Fin.val_castSucc]
    simp only [muonNoMomentumSeq_succ, muonNoMomentumOrth_apply, muonDetHist, Fin.val_last, hcast,
      ← ih]

/-- On any finite discrete sample space `Ξ` (such as `Fin N` in empirical risk minimization),
`muonNoMomentumSeq` automatically forms a valid `StochasticBatchProcess` whenever the mini-batch
arrays `ξ t` are adapted, i.i.d. within each step, independent of past σ-algebras, and satisfy
`StochasticGradAssumption`. -/
theorem stochasticBatchProcess_muonNoMomentumSeq {Ω Ξ : Type*} {mΩ : MeasurableSpace Ω}
    [Finite Ξ] [MeasurableSpace Ξ] [DiscreteMeasurableSpace Ξ]
    {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {p σ : ℝ} {b : ℕ → ℕ}
    {gradF : Matrix m n ℝ → Matrix m n ℝ} {g : Ξ → Matrix m n ℝ → Matrix m n ℝ}
    {ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ}
    (hcard : Fintype.card n ≤ Fintype.card m) (η : ℕ → ℝ) (W₀ : Matrix m n ℝ)
    [IsProbabilityMeasure μ] (hb : ∀ t : ℕ, 0 < b t)
    (hg_cont : ∀ x : Ξ, Continuous (g x)) (hgrad_cont : Continuous gradF)
    (hξ_meas : ∀ t : ℕ, Measurable[ℱ t] (ξ t))
    (hξ_indep : ∀ t : ℕ, iIndepFun (fun i ω ↦ ξ t ω i) μ)
    (hξ_ident : ∀ t : ℕ, ∀ i : Fin (b t),
      μ.map (fun ω ↦ ξ t ω i) = μ.map (fun ω ↦ ξ t ω ⟨0, hb t⟩))
    (hcoord : ∀ t : ℕ, StochasticGradAssumption μ p σ gradF g (fun ω ↦ ξ t ω ⟨0, hb t⟩))
    (hindep_past : ∀ t : ℕ, Indep (MeasurableSpace.comap (ξ (t + 1)) inferInstance) (ℱ t) μ) :
    StochasticBatchProcess μ ℱ p σ b gradF g
      (muonNoMomentumSeq hcard η b g ξ W₀) ξ := by
  have hg_uncurry : Measurable (fun q : Ξ × Matrix m n ℝ ↦ g q.1 q.2) := by
    classical
    let _ : Fintype Ξ := Fintype.ofFinite Ξ
    refine Measurable.of_eval_matrix _ fun a b' ↦ ?_
    have hexp : (fun q : Ξ × Matrix m n ℝ ↦ g q.1 q.2 a b') =
        fun q ↦ ∑ x : Ξ,
          (({x} : Set Ξ).indicator (fun _ ↦ (1 : ℝ)) q.1) * g x q.2 a b' := by
      ext q
      simp [Set.indicator_apply]
    rw [hexp]
    refine Finset.measurable_fun_sum Finset.univ fun x _ ↦ ?_
    have hind : Measurable (fun q : Ξ × Matrix m n ℝ ↦
        ({x} : Set Ξ).indicator (fun _ ↦ (1 : ℝ)) q.1) :=
      (measurable_const.indicator (@MeasurableSet.of_discrete Ξ _ _ {x})).comp measurable_fst
    have hgx : Measurable (fun q : Ξ × Matrix m n ℝ ↦ g x q.2 a b') :=
      ((hg_cont x).measurable.comp measurable_snd).eval_matrix
    exact hind.mul hgx
  refine
    { isProb := inferInstance
      b_pos := hb
      measurable_g_uncurry := hg_uncurry
      continuous_gradF := hgrad_cont
      measurable_xi := hξ_meas
      W_zero_const := ⟨W₀, fun _ ↦ rfl⟩
      W_succ_measurable := fun t ↦ ?_
      xi_iIndepFun := hξ_indep
      xi_identDistrib := hξ_ident
      coord_assum := hcoord
      xi_indep_past := hindep_past }
  have heq : muonNoMomentumSeq hcard η b g ξ W₀ (t + 1) =
      (muonDetHist hcard η b g W₀ (t + 1)) ∘
        (fun ω (s : Fin (t + 1)) ↦ ξ s.1 ω) := by
    ext ω : 1
    exact muonNoMomentumSeq_eq_muonDetHist hcard η b g ξ W₀ (t + 1) ω
  rw [heq]
  have hdet_meas : Measurable (muonDetHist hcard η b g W₀ (t + 1)) :=
    measurable_of_finite _
  have hhist_meas : Measurable[ℱ t] (fun ω (s : Fin (t + 1)) ↦ ξ s.1 ω) :=
    @Measurable.of_eval _ _ _ (ℱ t) _ _ fun s : Fin (t + 1) ↦
      (hξ_meas s.1).mono (ℱ.mono (Nat.lt_succ_iff.mp s.2)) le_rfl
  exact hdet_meas.comp hhist_meas

end CanonicalSequence

/-! ### Automatic measurability, trajectory radius bounds, and unconditional integrability -/

section AutomaticIntegrability

variable {m n Ω Ξ : Type*} [Fintype m] [Fintype n] [DecidableEq n]

omit [Fintype m] [Fintype n] [DecidableEq n] in
private theorem measurable_smul_sub_matrix {α : Type*} [MeasurableSpace α] (c : ℝ)
    {f₁ f₂ : α → Matrix m n ℝ} (h₁ : Measurable f₁) (h₂ : Measurable f₂) :
    Measurable (fun x ↦ c • (f₁ x - f₂ x)) :=
  Measurable.of_eval_matrix _ fun a b' ↦ by
    have hentry : (fun x ↦ (c • (f₁ x - f₂ x)) a b') =
        fun x ↦ c * (f₁ x a b' - f₂ x a b') := by
      ext x
      simp [Matrix.smul_apply, Matrix.sub_apply]
    rw [hentry]
    exact measurable_const.mul ((h₁.eval_matrix (i := a) (j := b')).sub
      (h₂.eval_matrix (i := a) (j := b')))

omit [DecidableEq n] in
/-- Automatic `ℱ t`-measurability of the Muon search direction matrix `O t` deduced solely from
the iterate relation `W (t + 1) ω = W t ω - η t • O t ω` and `0 < η t`. -/
theorem muon_no_momentum_orth_measurable {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {p σ : ℝ} {b : ℕ → ℕ} {η : ℕ → ℝ}
    {gradF : Matrix m n ℝ → Matrix m n ℝ} {g : Ξ → Matrix m n ℝ → Matrix m n ℝ}
    {W O : ℕ → Ω → Matrix m n ℝ} {ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ}
    (hP : StochasticBatchProcess μ ℱ p σ b gradF g W ξ)
    (hη : ∀ t : ℕ, 0 < η t)
    (hW : ∀ t : ℕ, ∀ ω : Ω, W (t + 1) ω = W t ω - η t • O t ω) (t : ℕ) :
    Measurable[ℱ t] (O t) := by
  have hO_eq : O t = fun ω ↦ (η t)⁻¹ • (W t ω - W (t + 1) ω) := by
    ext ω a b'
    have hstep := congr_fun (congr_fun (hW t ω) a) b'
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hstep ⊢
    have hne : η t ≠ 0 := (hη t).ne'
    calc O t ω a b' = (η t)⁻¹ * (η t * O t ω a b') := by field_simp [hne]
      _ = (η t)⁻¹ * (W t ω a b' - W (t + 1) ω a b') := by
          congr 1
          linarith
  rw [hO_eq]
  have hWt : Measurable[ℱ t] (W t) :=
    (hP.measurable_W_past t).mono (pastSigma_le_filtration ℱ t) le_rfl
  have hWt1 : Measurable[ℱ t] (W (t + 1)) := hP.W_succ_measurable t
  exact @measurable_smul_sub_matrix m n Ω (ℱ t) (η t)⁻¹ _ _ hWt hWt1

private theorem orth_mem_stiefel {G O : Matrix m n ℝ}
    (hO : O ∈ NormedSpace.metricProjSet (Matrix.stiefelMatrixSet m n) G) :
    O ∈ Matrix.stiefelMatrixSet m n :=
  NormedSpace.metricProjSet_subset (Matrix.stiefelMatrixSet m n) G hO

private theorem orth_norm_eq_sqrt {G O : Matrix m n ℝ}
    (hO : O ∈ NormedSpace.metricProjSet (Matrix.stiefelMatrixSet m n) G) :
    ‖O‖ = Real.sqrt (Fintype.card n) :=
  norm_eq_sqrt_of_mem_stiefelMatrixSet (orth_mem_stiefel hO)

/-- Pathwise Frobenius trajectory bound for Muon (`β = 0`): for any initial matrix `W₀` with
`∀ ω, W 0 ω = W₀` and positive step sizes `η`, every iterate satisfies
`‖W t ω - W₀‖ ≤ √(Fintype.card n) * ∑ s ∈ Finset.range t, η s`. -/
theorem muon_no_momentum_norm_sub_init_le {Ξ : Type*} {b : ℕ → ℕ} {η : ℕ → ℝ}
    {g : Ξ → Matrix m n ℝ → Matrix m n ℝ} {W O : ℕ → Ω → Matrix m n ℝ}
    {ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ} {W₀ : Matrix m n ℝ}
    (hW₀ : ∀ ω : Ω, W 0 ω = W₀) (hη : ∀ t : ℕ, 0 < η t)
    (hO : ∀ t : ℕ, ∀ ω : Ω,
      O t ω ∈ NormedSpace.metricProjSet (Matrix.stiefelMatrixSet m n)
        (miniBatchGrad (b t) g (ξ t ω) (W t ω)))
    (hW : ∀ t : ℕ, ∀ ω : Ω, W (t + 1) ω = W t ω - η t • O t ω)
    (t : ℕ) (ω : Ω) :
    ‖W t ω - W₀‖ ≤ Real.sqrt (Fintype.card n) * ∑ s ∈ Finset.range t, η s := by
  induction t with
  | zero =>
    rw [hW₀ ω, sub_self, norm_zero, Finset.range_zero, Finset.sum_empty, mul_zero]
  | succ t ih =>
    have hsplit : W (t + 1) ω - W₀ = (W t ω - W₀) - η t • O t ω := by
      rw [hW t ω, sub_right_comm]
    rw [hsplit, Finset.sum_range_succ, mul_add]
    calc ‖(W t ω - W₀) - η t • O t ω‖
        ≤ ‖W t ω - W₀‖ + ‖η t • O t ω‖ := norm_sub_le _ _
      _ = ‖W t ω - W₀‖ + Real.sqrt (Fintype.card n) * η t := by
          rw [norm_smul, Real.norm_of_nonneg (hη t).le, orth_norm_eq_sqrt (hO t ω), mul_comm]
      _ ≤ Real.sqrt (Fintype.card n) * (∑ s ∈ Finset.range t, η s) +
            Real.sqrt (Fintype.card n) * η t := by gcongr

/-- Unconditional `L¹(μ)` integrability of the empirical risk `ω ↦ erm f (W t ω)` at every step
`t : ℕ` for Muon (`β = 0`), proved via the deterministic trajectory radius bound and Hölder
smoothness without auxiliary integrability assumptions. -/
theorem muon_no_momentum_integrable_erm {N : ℕ} {ν p σ : ℝ} {L fStar : Fin N → ℝ}
    {f : Fin N → Matrix m n ℝ → ℝ} {grad : Fin N → Matrix m n ℝ → Matrix m n ℝ}
    {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ] {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {b : ℕ → ℕ} {η : ℕ → ℝ} {g : Ξ → Matrix m n ℝ → Matrix m n ℝ}
    {W O : ℕ → Ω → Matrix m n ℝ} {ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ}
    (hA : HolderErmAssumption ν L f grad fStar)
    (hP : StochasticBatchProcess μ ℱ p σ b (ermGrad grad) g W ξ)
    (hη : ∀ t : ℕ, 0 < η t)
    (hO : ∀ t : ℕ, ∀ ω : Ω,
      O t ω ∈ NormedSpace.metricProjSet (Matrix.stiefelMatrixSet m n)
        (miniBatchGrad (b t) g (ξ t ω) (W t ω)))
    (hW : ∀ t : ℕ, ∀ ω : Ω, W (t + 1) ω = W t ω - η t • O t ω) (t : ℕ) :
    Integrable (fun ω ↦ erm f (W t ω)) μ := by
  have := hP.isProb
  obtain ⟨W₀, hW₀⟩ := hP.W_zero_const
  let R : ℝ := Real.sqrt (Fintype.card n) * ∑ s ∈ Finset.range t, η s
  have hR_nonneg : 0 ≤ R :=
    mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun s _ ↦ (hη s).le)
  have hν0 : 0 < ν := hA.nu_pos
  have h1ν : 0 ≤ 1 + ν := by linarith
  have hL0 : 0 ≤ avgHolderConst L / (1 + ν) :=
    div_nonneg hA.avgHolderConst_pos.le (by linarith)
  let B_up : ℝ := erm f W₀ + ‖ermGrad grad W₀‖ * R + (avgHolderConst L / (1 + ν)) * R ^ (1 + ν)
  let M : ℝ := max |avgLowerBound fStar| |B_up|
  have hasm : AEStronglyMeasurable (fun ω ↦ erm f (W t ω)) μ :=
    (hA.continuous_erm.measurable.comp (hP.measurable_W t)).stronglyMeasurable.aestronglyMeasurable
  refine Integrable.mono' (integrable_const M) hasm (ae_of_all μ fun ω ↦ ?_)
  have hrad : ‖W t ω - W₀‖ ≤ R := muon_no_momentum_norm_sub_init_le hW₀ hη hO hW t ω
  have hlow : avgLowerBound fStar ≤ erm f (W t ω) := hA.avgLowerBound_le (W t ω)
  have hdesc := erm_descent_ineq hA (W t ω) W₀
  have hcs : ⟪ermGrad grad W₀, W t ω - W₀⟫_ℝ ≤ ‖ermGrad grad W₀‖ * R :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hrad (norm_nonneg _))
  have hrpow : ‖W t ω - W₀‖ ^ (1 + ν) ≤ R ^ (1 + ν) :=
    Real.rpow_le_rpow (norm_nonneg _) hrad h1ν
  have hup : erm f (W t ω) ≤ B_up := by
    have hcurv := mul_le_mul_of_nonneg_left hrpow hL0
    dsimp only [B_up]
    linarith
  rw [Real.norm_eq_abs, abs_le]
  refine ⟨?_, ?_⟩
  · linarith [neg_abs_le (avgLowerBound fStar), le_max_left |avgLowerBound fStar| |B_up|]
  · linarith [le_abs_self B_up, le_max_right |avgLowerBound fStar| |B_up|]

/-- Unconditional `L¹(μ)` integrability of the empirical risk gradient `ω ↦ ermGrad grad (W t ω)`
at every step `t : ℕ` for Muon (`β = 0`). -/
theorem muon_no_momentum_integrable_ermGrad {N : ℕ} {ν p σ : ℝ} {L fStar : Fin N → ℝ}
    {f : Fin N → Matrix m n ℝ → ℝ} {grad : Fin N → Matrix m n ℝ → Matrix m n ℝ}
    {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ] {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {b : ℕ → ℕ} {η : ℕ → ℝ} {g : Ξ → Matrix m n ℝ → Matrix m n ℝ}
    {W O : ℕ → Ω → Matrix m n ℝ} {ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ}
    (hA : HolderErmAssumption ν L f grad fStar)
    (hP : StochasticBatchProcess μ ℱ p σ b (ermGrad grad) g W ξ)
    (hη : ∀ t : ℕ, 0 < η t)
    (hO : ∀ t : ℕ, ∀ ω : Ω,
      O t ω ∈ NormedSpace.metricProjSet (Matrix.stiefelMatrixSet m n)
        (miniBatchGrad (b t) g (ξ t ω) (W t ω)))
    (hW : ∀ t : ℕ, ∀ ω : Ω, W (t + 1) ω = W t ω - η t • O t ω) (t : ℕ) :
    Integrable (fun ω ↦ ermGrad grad (W t ω)) μ := by
  have := hP.isProb
  obtain ⟨W₀, hW₀⟩ := hP.W_zero_const
  let R : ℝ := Real.sqrt (Fintype.card n) * ∑ s ∈ Finset.range t, η s
  let M : ℝ := ‖ermGrad grad W₀‖ + avgHolderConst L * R ^ ν
  have hsm : StronglyMeasurable (fun ω ↦ ermGrad grad (W t ω)) :=
    stronglyMeasurable_of_measurable_matrix
      (hA.continuous_ermGrad.measurable.comp (hP.measurable_W t))
  refine Integrable.mono' (integrable_const M) hsm.aestronglyMeasurable (ae_of_all μ fun ω ↦ ?_)
  have hrad : ‖W t ω - W₀‖ ≤ R := muon_no_momentum_norm_sub_init_le hW₀ hη hO hW t ω
  have hhold := (erm_hasHolderGradOn hA).norm_sub_le (Set.mem_univ W₀) (Set.mem_univ (W t ω))
  have hrpow : ‖W t ω - W₀‖ ^ ν ≤ R ^ ν :=
    Real.rpow_le_rpow (norm_nonneg _) hrad hA.nu_pos.le
  have htri : ‖ermGrad grad (W t ω)‖ ≤
      ‖ermGrad grad W₀‖ + ‖ermGrad grad (W t ω) - ermGrad grad W₀‖ := by
    simpa only [add_sub_cancel] using
      norm_add_le (ermGrad grad W₀) (ermGrad grad (W t ω) - ermGrad grad W₀)
  have hmul := mul_le_mul_of_nonneg_left hrpow hA.avgHolderConst_pos.le
  dsimp only [M]
  linarith

/-- Unconditional `L¹(μ)` integrability of the semi-orthogonal direction `O t` at every step `t : ℕ`
for Muon (`β = 0`). -/
theorem muon_no_momentum_integrable_orth {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {p σ : ℝ} {b : ℕ → ℕ} {η : ℕ → ℝ}
    {gradF : Matrix m n ℝ → Matrix m n ℝ} {g : Ξ → Matrix m n ℝ → Matrix m n ℝ}
    {W O : ℕ → Ω → Matrix m n ℝ} {ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ}
    (hP : StochasticBatchProcess μ ℱ p σ b gradF g W ξ)
    (hη : ∀ t : ℕ, 0 < η t)
    (hO : ∀ t : ℕ, ∀ ω : Ω,
      O t ω ∈ NormedSpace.metricProjSet (Matrix.stiefelMatrixSet m n)
        (miniBatchGrad (b t) g (ξ t ω) (W t ω)))
    (hW : ∀ t : ℕ, ∀ ω : Ω, W (t + 1) ω = W t ω - η t • O t ω) (t : ℕ) :
    Integrable (O t) μ := by
  have := hP.isProb
  have hmeas : Measurable (O t) :=
    (muon_no_momentum_orth_measurable hP hη hW t).mono (ℱ.le t) le_rfl
  have hsm : StronglyMeasurable (O t) := stronglyMeasurable_of_measurable_matrix hmeas
  refine Integrable.mono' (integrable_const (Real.sqrt (Fintype.card n)))
    hsm.aestronglyMeasurable (ae_of_all μ fun ω ↦ ?_)
  rw [orth_norm_eq_sqrt (hO t ω)]

end AutomaticIntegrability

/-! ### Descent property for Muon without momentum
(Lemma 4.1, `\eqref{ineq_muon_without}`, lines 785–916) -/

section DescentProperty

variable {m n Ω Ξ : Type*} [Fintype m] [Fintype n] [DecidableEq n]

omit [Fintype m] [Fintype n] [DecidableEq n] in
private theorem two_mul_two_rpow_sub_div {p : ℝ} (hp : 0 < p) :
    (2 : ℝ) * (2 : ℝ) ^ ((2 - p) / p) = (2 : ℝ) ^ (2 / p) := by
  calc (2 : ℝ) * (2 : ℝ) ^ ((2 - p) / p)
      = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ ((2 - p) / p) := by rw [Real.rpow_one]
    _ = (2 : ℝ) ^ (1 + (2 - p) / p) := (Real.rpow_add zero_lt_two 1 ((2 - p) / p)).symm
    _ = (2 : ℝ) ^ (2 / p) := by
        congr 1
        field_simp [hp.ne']
        ring

omit [Fintype m] [DecidableEq n] in
private theorem sqrt_card_rpow_eq (ν : ℝ) :
    (Real.sqrt (Fintype.card n)) ^ (1 + ν) = (Fintype.card n : ℝ) ^ ((1 + ν) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg _)]
  congr 1
  ring

/-- Conditional expectation bound on the inner product between the empirical risk gradient
`ermGrad grad (W t ω)` and the Muon search direction `-O t ω`, proved via nuclear-norm duality on
the Stiefel manifold, the Frobenius–nuclear norm sandwich, Cauchy–Schwarz, and the mini-batch
conditional first-moment noise bound. -/
theorem muon_no_momentum_descent_dir {N : ℕ} {ν p σ : ℝ} {L fStar : Fin N → ℝ}
    {f : Fin N → Matrix m n ℝ → ℝ} {grad : Fin N → Matrix m n ℝ → Matrix m n ℝ}
    {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ] {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {b : ℕ → ℕ} {η : ℕ → ℝ} {g : Ξ → Matrix m n ℝ → Matrix m n ℝ}
    {W O : ℕ → Ω → Matrix m n ℝ} {ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ}
    (hA : HolderErmAssumption ν L f grad fStar)
    (hP : StochasticBatchProcess μ ℱ p σ b (ermGrad grad) g W ξ)
    (hcard : Fintype.card n ≤ Fintype.card m)
    (hη : ∀ t : ℕ, 0 < η t)
    (hO : ∀ t : ℕ, ∀ ω : Ω,
      O t ω ∈ NormedSpace.metricProjSet (Matrix.stiefelMatrixSet m n)
        (miniBatchGrad (b t) g (ξ t ω) (W t ω)))
    (hW : ∀ t : ℕ, ∀ ω : Ω, W (t + 1) ω = W t ω - η t • O t ω) (t : ℕ) :
    μ[fun ω ↦ ⟪ermGrad grad (W t ω), -O t ω⟫_ℝ | pastSigma ℱ t] ≤ᵐ[μ]
      fun ω ↦ -‖ermGrad grad (W t ω)‖ +
        (2 : ℝ) ^ (2 / p) * Real.sqrt (Fintype.card n) * σ / (b t : ℝ) ^ ((p - 1) / p) := by
  have := hP.isProb
  have hp0 : 0 < p := zero_lt_one.trans (hP.coord_assum t).one_lt_p
  let G : Ω → Matrix m n ℝ := fun ω ↦ miniBatchGrad (b t) g (ξ t ω) (W t ω)
  let gradW : Ω → Matrix m n ℝ := fun ω ↦ ermGrad grad (W t ω)
  have hO_meas : Measurable (O t) :=
    (muon_no_momentum_orth_measurable hP hη hW t).mono (ℱ.le t) le_rfl
  have hO_sm : StronglyMeasurable (O t) := stronglyMeasurable_of_measurable_matrix hO_meas
  have hgrad_int : Integrable gradW μ :=
    muon_no_momentum_integrable_ermGrad hA hP hη hO hW t
  have hnoise_int : Integrable (fun ω ↦ G ω - gradW ω) μ := hP.integrable_miniBatchGrad_sub t
  have hG_meas : Measurable G :=
    hP.measurable_miniBatchGrad_of_measurable t (hP.measurable_xi_amb t) (hP.measurable_W t)
  have hG_int : Integrable G μ := by
    have heq : G = (fun ω ↦ G ω - gradW ω) - (-gradW) :=
      funext fun ω ↦ by simp only [Pi.sub_apply, Pi.neg_apply, sub_neg_eq_add, sub_add_cancel]
    rw [heq]
    exact hnoise_int.sub hgrad_int.neg
  have hG1_eq : (fun ω ↦ -⟪G ω, O t ω⟫_ℝ) = fun ω ↦ -Matrix.nuclearNorm (G ω) := by
    ext ω
    rw [frobenius_inner_eq_nuclearNorm_of_mem_metricProjSet hcard (hO t ω)]
  have hG1_int : Integrable (fun ω ↦ -⟪G ω, O t ω⟫_ℝ) μ := by
    rw [hG1_eq]
    have hasm : AEStronglyMeasurable (fun ω ↦ Matrix.nuclearNorm (G ω)) μ :=
      (Matrix.continuous_nuclearNorm.measurable.comp
        hG_meas).stronglyMeasurable.aestronglyMeasurable
    refine (Integrable.mono' (hG_int.norm.const_mul (Real.sqrt (Fintype.card n))) hasm
      (ae_of_all μ fun ω ↦ ?_)).neg
    rw [Real.norm_of_nonneg (Matrix.nuclearNorm_nonneg (G ω))]
    exact nuclearNorm_le_sqrt_card_mul_norm (G ω)
  have hG2_int : Integrable (fun ω ↦ ⟪G ω - gradW ω, O t ω⟫_ℝ) μ := by
    have hasm : AEStronglyMeasurable (fun ω ↦ ⟪G ω - gradW ω, O t ω⟫_ℝ) μ :=
      hnoise_int.aestronglyMeasurable.inner hO_sm.aestronglyMeasurable
    refine Integrable.mono' (hnoise_int.norm.const_mul (Real.sqrt (Fintype.card n))) hasm
      (ae_of_all μ fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    calc |⟪G ω - gradW ω, O t ω⟫_ℝ|
        ≤ ‖G ω - gradW ω‖ * ‖O t ω‖ := abs_real_inner_le_norm _ _
      _ = Real.sqrt (Fintype.card n) * ‖G ω - gradW ω‖ := by
          rw [orth_norm_eq_sqrt (hO t ω), mul_comm]
  have hdecomp : (fun ω ↦ ⟪gradW ω, -O t ω⟫_ℝ) =
      (fun ω ↦ -⟪G ω, O t ω⟫_ℝ) + (fun ω ↦ ⟪G ω - gradW ω, O t ω⟫_ℝ) := by
    ext ω
    simp only [Pi.add_apply, inner_neg_right, inner_sub_left]
    ring
  have hpt1 : ∀ ω : Ω, -⟪G ω, O t ω⟫_ℝ ≤
      -‖gradW ω‖ + Real.sqrt (Fintype.card n) * ‖G ω - gradW ω‖ := fun ω ↦ by
    rw [frobenius_inner_eq_nuclearNorm_of_mem_metricProjSet hcard (hO t ω)]
    have htri : Matrix.nuclearNorm (gradW ω) ≤
        Matrix.nuclearNorm (G ω) + Matrix.nuclearNorm (G ω - gradW ω) := by
      have hsum : gradW ω = G ω + (gradW ω - G ω) := by abel
      calc Matrix.nuclearNorm (gradW ω)
          = Matrix.nuclearNorm (G ω + (gradW ω - G ω)) := by rw [← hsum]
        _ ≤ Matrix.nuclearNorm (G ω) + Matrix.nuclearNorm (gradW ω - G ω) :=
            Matrix.nuclearNorm_add_le _ _
        _ = Matrix.nuclearNorm (G ω) + Matrix.nuclearNorm (G ω - gradW ω) := by
            rw [← Matrix.nuclearNorm_neg (gradW ω - G ω), neg_sub]
    have hlow : ‖gradW ω‖ ≤ Matrix.nuclearNorm (gradW ω) :=
      Matrix.frobenius_norm_le_nuclearNorm (gradW ω)
    have hup : Matrix.nuclearNorm (G ω - gradW ω) ≤
        Real.sqrt (Fintype.card n) * ‖G ω - gradW ω‖ :=
      nuclearNorm_le_sqrt_card_mul_norm (G ω - gradW ω)
    linarith
  have hpt2 : ∀ ω : Ω, ⟪G ω - gradW ω, O t ω⟫_ℝ ≤
      Real.sqrt (Fintype.card n) * ‖G ω - gradW ω‖ := fun ω ↦ by
    calc ⟪G ω - gradW ω, O t ω⟫_ℝ
        ≤ ‖G ω - gradW ω‖ * ‖O t ω‖ := real_inner_le_norm _ _
      _ = Real.sqrt (Fintype.card n) * ‖G ω - gradW ω‖ := by
          rw [orth_norm_eq_sqrt (hO t ω), mul_comm]
  have hgrad_norm_sm : StronglyMeasurable[pastSigma ℱ t] (fun ω ↦ -‖gradW ω‖) :=
    (stronglyMeasurable_of_measurable_matrix
      (hA.continuous_ermGrad.measurable.comp (hP.measurable_W_past t))).norm.neg
  have hgrad_norm_int : Integrable (fun ω ↦ -‖gradW ω‖) μ := hgrad_int.norm.neg
  have hscaled_noise_int :
      Integrable (fun ω ↦ Real.sqrt (Fintype.card n) * ‖G ω - gradW ω‖) μ :=
    hnoise_int.norm.const_mul (Real.sqrt (Fintype.card n))
  have hcond_G1 : μ[fun ω ↦ -⟪G ω, O t ω⟫_ℝ | pastSigma ℱ t] ≤ᵐ[μ]
      fun ω ↦ -‖gradW ω‖ +
        (2 : ℝ) ^ ((2 - p) / p) * Real.sqrt (Fintype.card n) * σ /
          (b t : ℝ) ^ ((p - 1) / p) := by
    have hmono := condExp_mono (m := pastSigma ℱ t) hG1_int
      (hgrad_norm_int.add hscaled_noise_int) (ae_of_all μ hpt1)
    have hadd := condExp_add hgrad_norm_int hscaled_noise_int (pastSigma ℱ t)
    have hconst := condExp_of_stronglyMeasurable (pastSigma_le ℱ t) hgrad_norm_sm hgrad_norm_int
    have hsmul : μ[fun ω ↦ Real.sqrt (Fintype.card n) * ‖G ω - gradW ω‖ | pastSigma ℱ t] =ᵐ[μ]
        fun ω ↦ Real.sqrt (Fintype.card n) *
          μ[fun ω' ↦ ‖G ω' - gradW ω'‖ | pastSigma ℱ t] ω :=
      condExp_smul (Real.sqrt (Fintype.card n)) (fun ω ↦ ‖G ω - gradW ω‖) (pastSigma ℱ t)
    filter_upwards [hmono, hadd, hsmul, miniBatchGrad_condNorm_le hP t] with ω h1 h2 h3 h4
    have h4_mul := mul_le_mul_of_nonneg_left h4 (Real.sqrt_nonneg (Fintype.card n))
    simp only [Pi.add_apply] at h1 h2 ⊢
    rw [h2, hconst, h3] at h1
    linarith [show Real.sqrt (Fintype.card n) *
        ((2 : ℝ) ^ ((2 - p) / p) * σ / (b t : ℝ) ^ ((p - 1) / p)) =
      (2 : ℝ) ^ ((2 - p) / p) * Real.sqrt (Fintype.card n) * σ /
        (b t : ℝ) ^ ((p - 1) / p) by ring]
  have hcond_G2 : μ[fun ω ↦ ⟪G ω - gradW ω, O t ω⟫_ℝ | pastSigma ℱ t] ≤ᵐ[μ]
      fun _ ↦ (2 : ℝ) ^ ((2 - p) / p) * Real.sqrt (Fintype.card n) * σ /
        (b t : ℝ) ^ ((p - 1) / p) := by
    have hmono := condExp_mono (m := pastSigma ℱ t) hG2_int hscaled_noise_int (ae_of_all μ hpt2)
    have hsmul : μ[fun ω ↦ Real.sqrt (Fintype.card n) * ‖G ω - gradW ω‖ | pastSigma ℱ t] =ᵐ[μ]
        fun ω ↦ Real.sqrt (Fintype.card n) *
          μ[fun ω' ↦ ‖G ω' - gradW ω'‖ | pastSigma ℱ t] ω :=
      condExp_smul (Real.sqrt (Fintype.card n)) (fun ω ↦ ‖G ω - gradW ω‖) (pastSigma ℱ t)
    filter_upwards [hmono, hsmul, miniBatchGrad_condNorm_le hP t] with ω h1 h2 h3
    have h3_mul := mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg (Fintype.card n))
    rw [h2] at h1
    linarith [show Real.sqrt (Fintype.card n) *
        ((2 : ℝ) ^ ((2 - p) / p) * σ / (b t : ℝ) ^ ((p - 1) / p)) =
      (2 : ℝ) ^ ((2 - p) / p) * Real.sqrt (Fintype.card n) * σ /
        (b t : ℝ) ^ ((p - 1) / p) by ring]
  rw [hdecomp]
  have h2pow := two_mul_two_rpow_sub_div hp0
  filter_upwards [condExp_add hG1_int hG2_int (pastSigma ℱ t), hcond_G1, hcond_G2] with ω hadd
    hc1 hc2
  simp only [Pi.add_apply] at hadd
  rw [hadd]
  have hcomb : ((2 : ℝ) ^ ((2 - p) / p) * Real.sqrt (Fintype.card n) * σ /
        (b t : ℝ) ^ ((p - 1) / p)) +
      ((2 : ℝ) ^ ((2 - p) / p) * Real.sqrt (Fintype.card n) * σ /
        (b t : ℝ) ^ ((p - 1) / p)) =
      (2 : ℝ) ^ (2 / p) * Real.sqrt (Fintype.card n) * σ / (b t : ℝ) ^ ((p - 1) / p) := by
    calc ((2 : ℝ) ^ ((2 - p) / p) * Real.sqrt (Fintype.card n) * σ /
            (b t : ℝ) ^ ((p - 1) / p)) +
          ((2 : ℝ) ^ ((2 - p) / p) * Real.sqrt (Fintype.card n) * σ /
            (b t : ℝ) ^ ((p - 1) / p))
        = ((2 : ℝ) * (2 : ℝ) ^ ((2 - p) / p)) * Real.sqrt (Fintype.card n) * σ /
            (b t : ℝ) ^ ((p - 1) / p) := by ring
      _ = (2 : ℝ) ^ (2 / p) * Real.sqrt (Fintype.card n) * σ /
            (b t : ℝ) ^ ((p - 1) / p) := by rw [h2pow]
  linarith

/-- Quantitative one-step conditional expectation descent inequality for Muon without momentum
(`β = 0`) under `(ν, L_i)`-Hölder smoothness and `p`-variance stochastic gradient noise. -/
theorem muon_no_momentum_condExp_erm_succ_le {N : ℕ} {ν p σ : ℝ} {L fStar : Fin N → ℝ}
    {f : Fin N → Matrix m n ℝ → ℝ} {grad : Fin N → Matrix m n ℝ → Matrix m n ℝ}
    {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ] {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {b : ℕ → ℕ} {η : ℕ → ℝ} {g : Ξ → Matrix m n ℝ → Matrix m n ℝ}
    {W O : ℕ → Ω → Matrix m n ℝ} {ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ}
    (hA : HolderErmAssumption ν L f grad fStar)
    (hP : StochasticBatchProcess μ ℱ p σ b (ermGrad grad) g W ξ)
    (hcard : Fintype.card n ≤ Fintype.card m)
    (hη : ∀ t : ℕ, 0 < η t)
    (hO : ∀ t : ℕ, ∀ ω : Ω,
      O t ω ∈ NormedSpace.metricProjSet (Matrix.stiefelMatrixSet m n)
        (miniBatchGrad (b t) g (ξ t ω) (W t ω)))
    (hW : ∀ t : ℕ, ∀ ω : Ω, W (t + 1) ω = W t ω - η t • O t ω) (t : ℕ) :
    μ[fun ω ↦ erm f (W (t + 1) ω) | pastSigma ℱ t] ≤ᵐ[μ]
      fun ω ↦ erm f (W t ω) - η t * ‖ermGrad grad (W t ω)‖ +
        (avgHolderConst L * (Fintype.card n : ℝ) ^ ((1 + ν) / 2) * (η t) ^ (1 + ν)) /
          (1 + ν) +
        (2 : ℝ) ^ (2 / p) * Real.sqrt (Fintype.card n) * σ * η t /
          (b t : ℝ) ^ ((p - 1) / p) := by
  have := hP.isProb
  let curvTerm : ℝ :=
    (avgHolderConst L * (Fintype.card n : ℝ) ^ ((1 + ν) / 2) * (η t) ^ (1 + ν)) / (1 + ν)
  have hpt : ∀ ω : Ω, erm f (W (t + 1) ω) ≤
      (erm f (W t ω) + η t * ⟪ermGrad grad (W t ω), -O t ω⟫_ℝ) + curvTerm := fun ω ↦ by
    have hdesc := erm_descent_ineq hA (W (t + 1) ω) (W t ω)
    have hstep : W (t + 1) ω - W t ω = η t • (-O t ω) := by
      rw [hW t ω, sub_sub_cancel_left, smul_neg]
    have hinner : ⟪ermGrad grad (W t ω), W (t + 1) ω - W t ω⟫_ℝ =
        η t * ⟪ermGrad grad (W t ω), -O t ω⟫_ℝ := by
      rw [hstep, frobenius_inner_smul_right]
    have hnorm : (avgHolderConst L / (1 + ν)) * ‖W (t + 1) ω - W t ω‖ ^ (1 + ν) = curvTerm := by
      rw [hstep, norm_smul, Real.norm_of_nonneg (hη t).le, norm_neg, orth_norm_eq_sqrt (hO t ω),
        Real.mul_rpow (hη t).le (Real.sqrt_nonneg _), sqrt_card_rpow_eq]
      dsimp only [curvTerm]
      ring
    linarith
  have herm_t_int : Integrable (fun ω ↦ erm f (W t ω)) μ :=
    muon_no_momentum_integrable_erm hA hP hη hO hW t
  have herm_t1_int : Integrable (fun ω ↦ erm f (W (t + 1) ω)) μ :=
    muon_no_momentum_integrable_erm hA hP hη hO hW (t + 1)
  have hgrad_int : Integrable (fun ω ↦ ermGrad grad (W t ω)) μ :=
    muon_no_momentum_integrable_ermGrad hA hP hη hO hW t
  have hO_int : Integrable (O t) μ :=
    muon_no_momentum_integrable_orth hP hη hO hW t
  have hinner_int : Integrable (fun ω ↦ ⟪ermGrad grad (W t ω), -O t ω⟫_ℝ) μ := by
    have hasm : AEStronglyMeasurable (fun ω ↦ ⟪ermGrad grad (W t ω), -O t ω⟫_ℝ) μ :=
      hgrad_int.aestronglyMeasurable.inner hO_int.neg.aestronglyMeasurable
    refine Integrable.mono' (hgrad_int.norm.mul_const (Real.sqrt (Fintype.card n))) hasm
      (ae_of_all μ fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    calc |⟪ermGrad grad (W t ω), -O t ω⟫_ℝ|
        ≤ ‖ermGrad grad (W t ω)‖ * ‖-O t ω‖ := abs_real_inner_le_norm _ _
      _ = ‖ermGrad grad (W t ω)‖ * Real.sqrt (Fintype.card n) := by
          rw [norm_neg, orth_norm_eq_sqrt (hO t ω)]
  have hscaled_inner_int : Integrable (fun ω ↦ η t * ⟪ermGrad grad (W t ω), -O t ω⟫_ℝ) μ :=
    hinner_int.const_mul (η t)
  have herm_t_sm : StronglyMeasurable[pastSigma ℱ t] (fun ω ↦ erm f (W t ω)) :=
    (hA.continuous_erm.measurable.comp (hP.measurable_W_past t)).stronglyMeasurable
  have hmono := condExp_mono (m := pastSigma ℱ t) herm_t1_int
    ((herm_t_int.add hscaled_inner_int).add (integrable_const curvTerm)) (ae_of_all μ hpt)
  have hadd1 := condExp_add (herm_t_int.add hscaled_inner_int) (integrable_const curvTerm)
    (pastSigma ℱ t)
  have hadd2 := condExp_add herm_t_int hscaled_inner_int (pastSigma ℱ t)
  have hconst_erm := condExp_of_stronglyMeasurable (pastSigma_le ℱ t) herm_t_sm herm_t_int
  have hconst_curv := condExp_const (pastSigma_le ℱ t) curvTerm (μ := μ)
  have hsmul : μ[fun ω ↦ η t * ⟪ermGrad grad (W t ω), -O t ω⟫_ℝ | pastSigma ℱ t] =ᵐ[μ]
      fun ω ↦ η t * μ[fun ω' ↦ ⟪ermGrad grad (W t ω'), -O t ω'⟫_ℝ | pastSigma ℱ t] ω :=
    condExp_smul (η t) (fun ω ↦ ⟪ermGrad grad (W t ω), -O t ω⟫_ℝ) (pastSigma ℱ t)
  filter_upwards [hmono, hadd1, hadd2, hsmul,
    muon_no_momentum_descent_dir hA hP hcard hη hO hW t] with ω hm ha1 ha2 hs hdir
  have hdir_scaled := mul_le_mul_of_nonneg_left hdir (hη t).le
  simp only [Pi.add_apply] at hm ha1 ha2 ⊢
  rw [ha1, ha2, hconst_erm, hconst_curv, hs] at hm
  dsimp only [curvTerm] at hm
  linarith [show η t * (-‖ermGrad grad (W t ω)‖ +
      (2 : ℝ) ^ (2 / p) * Real.sqrt (Fintype.card n) * σ / (b t : ℝ) ^ ((p - 1) / p)) =
    -η t * ‖ermGrad grad (W t ω)‖ +
      (2 : ℝ) ^ (2 / p) * Real.sqrt (Fintype.card n) * σ * η t /
        (b t : ℝ) ^ ((p - 1) / p) by ring]

/-- Strict one-step conditional expectation descent inequality for Muon without momentum (`β = 0`)
when `ermGrad grad (W t ω) ≠ 0` holds almost surely. -/
theorem muon_no_momentum_condExp_erm_succ_lt {N : ℕ} {ν p σ : ℝ} {L fStar : Fin N → ℝ}
    {f : Fin N → Matrix m n ℝ → ℝ} {grad : Fin N → Matrix m n ℝ → Matrix m n ℝ}
    {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ] {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {b : ℕ → ℕ} {η : ℕ → ℝ} {g : Ξ → Matrix m n ℝ → Matrix m n ℝ}
    {W O : ℕ → Ω → Matrix m n ℝ} {ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ}
    (hA : HolderErmAssumption ν L f grad fStar)
    (hP : StochasticBatchProcess μ ℱ p σ b (ermGrad grad) g W ξ)
    (hcard : Fintype.card n ≤ Fintype.card m)
    (hη : ∀ t : ℕ, 0 < η t)
    (hO : ∀ t : ℕ, ∀ ω : Ω,
      O t ω ∈ NormedSpace.metricProjSet (Matrix.stiefelMatrixSet m n)
        (miniBatchGrad (b t) g (ξ t ω) (W t ω)))
    (hW : ∀ t : ℕ, ∀ ω : Ω, W (t + 1) ω = W t ω - η t • O t ω)
    {t : ℕ} (hgrad_ne : ∀ᵐ ω ∂μ, ermGrad grad (W t ω) ≠ 0) :
    ∀ᵐ ω ∂μ,
      μ[fun ω' ↦ erm f (W (t + 1) ω') | pastSigma ℱ t] ω <
        erm f (W t ω) +
          (avgHolderConst L * (Fintype.card n : ℝ) ^ ((1 + ν) / 2) * (η t) ^ (1 + ν)) /
            (1 + ν) +
          (2 : ℝ) ^ (2 / p) * Real.sqrt (Fintype.card n) * σ * η t /
            (b t : ℝ) ^ ((p - 1) / p) := by
  filter_upwards [muon_no_momentum_condExp_erm_succ_le hA hP hcard hη hO hW t,
    hgrad_ne] with ω hle hne
  have hpos : 0 < η t * ‖ermGrad grad (W t ω)‖ := mul_pos (hη t) (norm_pos_iff.mpr hne)
  linarith

/-- Eventual `ε`-approximate conditional descent for Muon without momentum (`β = 0`): if
`(η t) ^ (1 + ν) → 0`, `η t / (b t) ^ ((p - 1) / p) → 0`, and `ermGrad grad (W t ·) ≠ 0` almost
surely at every step, then for every `ε > 0` there exists `t₀` from which
`∀ᵐ ω ∂μ, μ[erm f (W (t + 1)) | pastSigma ℱ t] ω < erm f (W t ω) + ε`. -/
theorem muon_no_momentum_eventually_condExp_lt_add_eps {N : ℕ} {ν p σ : ℝ}
    {L fStar : Fin N → ℝ} {f : Fin N → Matrix m n ℝ → ℝ}
    {grad : Fin N → Matrix m n ℝ → Matrix m n ℝ}
    {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ] {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {b : ℕ → ℕ} {η : ℕ → ℝ} {g : Ξ → Matrix m n ℝ → Matrix m n ℝ}
    {W O : ℕ → Ω → Matrix m n ℝ} {ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ}
    (hA : HolderErmAssumption ν L f grad fStar)
    (hP : StochasticBatchProcess μ ℱ p σ b (ermGrad grad) g W ξ)
    (hcard : Fintype.card n ≤ Fintype.card m)
    (hη : ∀ t : ℕ, 0 < η t)
    (hO : ∀ t : ℕ, ∀ ω : Ω,
      O t ω ∈ NormedSpace.metricProjSet (Matrix.stiefelMatrixSet m n)
        (miniBatchGrad (b t) g (ξ t ω) (W t ω)))
    (hW : ∀ t : ℕ, ∀ ω : Ω, W (t + 1) ω = W t ω - η t • O t ω)
    (hη_tendsto : Tendsto (fun t ↦ (η t) ^ (1 + ν)) atTop (𝓝 0))
    (hbatch_tendsto : Tendsto (fun t ↦ η t / (b t : ℝ) ^ ((p - 1) / p)) atTop (𝓝 0))
    (hgrad_ne : ∀ t : ℕ, ∀ᵐ ω ∂μ, ermGrad grad (W t ω) ≠ 0) :
    ∀ ε > 0, ∃ t₀ : ℕ, ∀ t ≥ t₀, ∀ᵐ ω ∂μ,
      μ[fun ω' ↦ erm f (W (t + 1) ω') | pastSigma ℱ t] ω < erm f (W t ω) + ε := by
  intro ε hε
  let c₁ : ℝ := avgHolderConst L * (Fintype.card n : ℝ) ^ ((1 + ν) / 2) / (1 + ν)
  let c₂ : ℝ := (2 : ℝ) ^ (2 / p) * Real.sqrt (Fintype.card n) * σ
  have hu_tendsto : Tendsto (fun t ↦
      c₁ * (η t) ^ (1 + ν) + c₂ * (η t / (b t : ℝ) ^ ((p - 1) / p))) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      (hη_tendsto.const_mul c₁).add (hbatch_tendsto.const_mul c₂)
  obtain ⟨t₀, ht₀⟩ := Filter.eventually_atTop.mp (hu_tendsto.eventually (Iio_mem_nhds hε))
  refine ⟨t₀, fun t ht ↦ ?_⟩
  have hut : c₁ * (η t) ^ (1 + ν) + c₂ * (η t / (b t : ℝ) ^ ((p - 1) / p)) < ε := ht₀ t ht
  filter_upwards [muon_no_momentum_condExp_erm_succ_lt hA hP hcard hη hO hW (hgrad_ne t)] with ω hω
  have hrewrite :
      (avgHolderConst L * (Fintype.card n : ℝ) ^ ((1 + ν) / 2) * (η t) ^ (1 + ν)) / (1 + ν) +
        (2 : ℝ) ^ (2 / p) * Real.sqrt (Fintype.card n) * σ * η t /
          (b t : ℝ) ^ ((p - 1) / p) =
      c₁ * (η t) ^ (1 + ν) + c₂ * (η t / (b t : ℝ) ^ ((p - 1) / p)) := by
    dsimp only [c₁, c₂]
    ring
  linarith

end DescentProperty

/-! ### Almost-sure convergence via Robbins–Siegmund
(Theorem 4.1, lines 921–937) -/

section AlmostSureConvergence

variable {m n Ω Ξ : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- Robbins–Siegmund almost-supermartingale quadruple structure for the optimality gap
`erm f (W t ω) - avgLowerBound fStar` of Muon without momentum (`β = 0`) along `pastFiltration ℱ`.
-/
theorem muon_no_momentum_isAlmostSupermartingale {N : ℕ} {ν p σ : ℝ} {L fStar : Fin N → ℝ}
    {f : Fin N → Matrix m n ℝ → ℝ} {grad : Fin N → Matrix m n ℝ → Matrix m n ℝ}
    {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ] {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {b : ℕ → ℕ} {η : ℕ → ℝ} {g : Ξ → Matrix m n ℝ → Matrix m n ℝ}
    {W O : ℕ → Ω → Matrix m n ℝ} {ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ}
    (hA : HolderErmAssumption ν L f grad fStar)
    (hP : StochasticBatchProcess μ ℱ p σ b (ermGrad grad) g W ξ)
    (hcard : Fintype.card n ≤ Fintype.card m)
    (hη : ∀ t : ℕ, 0 < η t)
    (hO : ∀ t : ℕ, ∀ ω : Ω,
      O t ω ∈ NormedSpace.metricProjSet (Matrix.stiefelMatrixSet m n)
        (miniBatchGrad (b t) g (ξ t ω) (W t ω)))
    (hW : ∀ t : ℕ, ∀ ω : Ω, W (t + 1) ω = W t ω - η t • O t ω) :
    MeasureTheory.IsAlmostSupermartingale
      (fun t ω ↦ erm f (W t ω) - avgLowerBound fStar)
      0
      (fun t ω ↦ η t * ‖ermGrad grad (W t ω)‖)
      (fun t _ ↦
        (avgHolderConst L * (Fintype.card n : ℝ) ^ ((1 + ν) / 2) * (η t) ^ (1 + ν)) /
          (1 + ν) +
        (2 : ℝ) ^ (2 / p) * Real.sqrt (Fintype.card n) * σ * η t /
          (b t : ℝ) ^ ((p - 1) / p))
      (pastFiltration ℱ) μ := by
  have := hP.isProb
  have hV_adp : StronglyAdapted (pastFiltration ℱ)
      (fun t ω ↦ erm f (W t ω) - avgLowerBound fStar) := fun t ↦
    ((hA.continuous_erm.measurable.comp
      (hP.measurable_W_past t)).stronglyMeasurable).sub stronglyMeasurable_const
  have hD_adp : StronglyAdapted (pastFiltration ℱ)
      (fun t ω ↦ η t * ‖ermGrad grad (W t ω)‖) := fun t ↦
    stronglyMeasurable_const.mul
      (stronglyMeasurable_of_measurable_matrix
        (hA.continuous_ermGrad.measurable.comp (hP.measurable_W_past t))).norm
  have hξ_adp : StronglyAdapted (pastFiltration ℱ)
      (fun t (_ : Ω) ↦
        (avgHolderConst L * (Fintype.card n : ℝ) ^ ((1 + ν) / 2) * (η t) ^ (1 + ν)) /
          (1 + ν) +
        (2 : ℝ) ^ (2 / p) * Real.sqrt (Fintype.card n) * σ * η t /
          (b t : ℝ) ^ ((p - 1) / p)) :=
    fun _ ↦ stronglyMeasurable_const
  rw [MeasureTheory.isAlmostSupermartingale_iff]
  refine ⟨hV_adp, stronglyAdapted_zero ℝ (pastFiltration ℱ), hD_adp, hξ_adp,
    fun t ↦ (muon_no_momentum_integrable_erm hA hP hη hO hW t).sub (integrable_const _),
    fun t ↦ ae_of_all μ fun ω ↦ sub_nonneg.mpr (hA.avgLowerBound_le (W t ω)),
    fun _ ↦ EventuallyLE.rfl,
    fun t ↦ ae_of_all μ fun ω ↦ mul_nonneg (hη t).le (norm_nonneg _),
    fun t ↦ ae_of_all μ fun _ ↦ ?_,
    fun t ↦ ?_⟩
  · have h1ν : 0 < 1 + ν := by linarith [hA.nu_pos]
    have hL : 0 ≤ avgHolderConst L := hA.avgHolderConst_pos.le
    have hσ : 0 ≤ σ := (hP.coord_assum t).sigma_nonneg
    have hηt : 0 ≤ η t := (hη t).le
    have hbt : (0 : ℝ) < b t := Nat.cast_pos.mpr (hP.b_pos t)
    positivity
  · rw [pastFiltration_apply]
    have herm_t1_int := muon_no_momentum_integrable_erm hA hP hη hO hW (t + 1)
    have hsub := condExp_sub herm_t1_int (integrable_const (avgLowerBound fStar)) (pastSigma ℱ t)
    have hconst := condExp_const (pastSigma_le ℱ t) (avgLowerBound fStar) (μ := μ)
    filter_upwards [hsub, muon_no_momentum_condExp_erm_succ_le hA hP hcard hη hO hW t] with ω hs
      hle
    simp only [Pi.sub_apply, Pi.zero_apply] at hs ⊢
    change μ[fun ω' ↦ erm f (W (t + 1) ω') - avgLowerBound fStar | pastSigma ℱ t] ω = _ at hs
    rw [hs, hconst]
    linarith

/-- Almost-sure convergence of Muon without momentum (`β = 0`): under `0 < η t`, `¬ Summable η`,
`Summable (fun t ↦ (η t) ^ (1 + ν))`, and `Summable (fun t ↦ η t / (b t) ^ ((p - 1) / p))` (with
no compatibility restriction between `1 + ν` and `p`), almost surely `∑ η t * ‖ermGrad grad (W t)‖`
converges, `erm f (W t) - avgLowerBound fStar` converges to a finite nonnegative limit,
`liminf ‖ermGrad grad (W t)‖ = 0` holds in both `ℝ≥0∞` and coboundedness-guarded `ℝ`, and a
subsequence of `ermGrad grad (W t)` converges to `0`. -/
theorem muon_no_momentum_ae_convergence {N : ℕ} {ν p σ : ℝ} {L fStar : Fin N → ℝ}
    {f : Fin N → Matrix m n ℝ → ℝ} {grad : Fin N → Matrix m n ℝ → Matrix m n ℝ}
    {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ] {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {b : ℕ → ℕ} {η : ℕ → ℝ} {g : Ξ → Matrix m n ℝ → Matrix m n ℝ}
    {W O : ℕ → Ω → Matrix m n ℝ} {ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ}
    (hA : HolderErmAssumption ν L f grad fStar)
    (hP : StochasticBatchProcess μ ℱ p σ b (ermGrad grad) g W ξ)
    (hcard : Fintype.card n ≤ Fintype.card m)
    (hη : ∀ t : ℕ, 0 < η t)
    (hO : ∀ t : ℕ, ∀ ω : Ω,
      O t ω ∈ NormedSpace.metricProjSet (Matrix.stiefelMatrixSet m n)
        (miniBatchGrad (b t) g (ξ t ω) (W t ω)))
    (hW : ∀ t : ℕ, ∀ ω : Ω, W (t + 1) ω = W t ω - η t • O t ω)
    (hη_not_sum : ¬ Summable η)
    (hη_rpow_sum : Summable (fun t ↦ (η t) ^ (1 + ν)))
    (hη_batch_sum : Summable (fun t ↦ η t / (b t : ℝ) ^ ((p - 1) / p))) :
    ∀ᵐ ω ∂μ,
      Summable (fun t ↦ η t * ‖ermGrad grad (W t ω)‖) ∧
      (∃ v ≥ 0, Tendsto (fun t ↦ erm f (W t ω) - avgLowerBound fStar) atTop (𝓝 v)) ∧
      Filter.liminf (fun t ↦ ENNReal.ofReal ‖ermGrad grad (W t ω)‖) atTop = 0 ∧
      (Filter.IsCoboundedUnder (· ≥ ·) atTop (fun t ↦ ‖ermGrad grad (W t ω)‖) ∧
        Filter.IsBoundedUnder (· ≥ ·) atTop (fun t ↦ ‖ermGrad grad (W t ω)‖) ∧
        Filter.liminf (fun t ↦ ‖ermGrad grad (W t ω)‖) atTop = 0) ∧
      (∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun k ↦ ermGrad grad (W (φ k) ω)) atTop (𝓝 0)) := by
  have := hP.isProb
  have hrs := muon_no_momentum_isAlmostSupermartingale hA hP hcard hη hO hW
  let c₁ : ℝ := avgHolderConst L * (Fintype.card n : ℝ) ^ ((1 + ν) / 2) / (1 + ν)
  let c₂ : ℝ := (2 : ℝ) ^ (2 / p) * Real.sqrt (Fintype.card n) * σ
  have hξ_sum : Summable (fun t ↦
      (avgHolderConst L * (Fintype.card n : ℝ) ^ ((1 + ν) / 2) * (η t) ^ (1 + ν)) / (1 + ν) +
      (2 : ℝ) ^ (2 / p) * Real.sqrt (Fintype.card n) * σ * η t /
        (b t : ℝ) ^ ((p - 1) / p)) := by
    have heq : (fun t ↦
        (avgHolderConst L * (Fintype.card n : ℝ) ^ ((1 + ν) / 2) * (η t) ^ (1 + ν)) / (1 + ν) +
        (2 : ℝ) ^ (2 / p) * Real.sqrt (Fintype.card n) * σ * η t /
          (b t : ℝ) ^ ((p - 1) / p)) =
        fun t ↦ c₁ * (η t) ^ (1 + ν) + c₂ * (η t / (b t : ℝ) ^ ((p - 1) / p)) := by
      ext t
      dsimp only [c₁, c₂]
      ring
    rw [heq]
    exact (hη_rpow_sum.mul_left c₁).add (hη_batch_sum.mul_left c₂)
  obtain ⟨hD_ae, hV_ae⟩ :=
    hrs.ae_summable_and_exists_tendsto (ae_of_all μ fun _ ↦ summable_zero)
      (ae_of_all μ fun _ ↦ hξ_sum)
  filter_upwards [hD_ae, hV_ae] with ω hDω hVω
  obtain ⟨hliminf_enn, hliminf_real, hsub⟩ :=
    liminf_and_subseq_norm_zero_of_summable_mul hη hη_not_sum hDω
  exact ⟨hDω, hVω, hliminf_enn, hliminf_real, hsub⟩

end AlmostSureConvergence

/-! ### Upper Cesàro convergence rate bound
(Theorem 4.2, lines 943–994) -/

section UpperRateBound

variable {m n Ω Ξ : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- One-step total expectation inequality for Muon without momentum (`β = 0`), obtained by taking
total expectations in the quantitative conditional descent inequality. -/
theorem muon_no_momentum_expected_grad_step_le {N : ℕ} {ν p σ : ℝ} {L fStar : Fin N → ℝ}
    {f : Fin N → Matrix m n ℝ → ℝ} {grad : Fin N → Matrix m n ℝ → Matrix m n ℝ}
    {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ] {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {b : ℕ → ℕ} {η : ℕ → ℝ} {g : Ξ → Matrix m n ℝ → Matrix m n ℝ}
    {W O : ℕ → Ω → Matrix m n ℝ} {ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ}
    (hA : HolderErmAssumption ν L f grad fStar)
    (hP : StochasticBatchProcess μ ℱ p σ b (ermGrad grad) g W ξ)
    (hcard : Fintype.card n ≤ Fintype.card m)
    (hη : ∀ t : ℕ, 0 < η t)
    (hO : ∀ t : ℕ, ∀ ω : Ω,
      O t ω ∈ NormedSpace.metricProjSet (Matrix.stiefelMatrixSet m n)
        (miniBatchGrad (b t) g (ξ t ω) (W t ω)))
    (hW : ∀ t : ℕ, ∀ ω : Ω, W (t + 1) ω = W t ω - η t • O t ω) (t : ℕ) :
    η t * (∫ ω, ‖ermGrad grad (W t ω)‖ ∂μ) ≤
      (∫ ω, erm f (W t ω) ∂μ) - (∫ ω, erm f (W (t + 1) ω) ∂μ) +
        (avgHolderConst L * (Fintype.card n : ℝ) ^ ((1 + ν) / 2) * (η t) ^ (1 + ν)) /
          (1 + ν) +
        (2 : ℝ) ^ (2 / p) * Real.sqrt (Fintype.card n) * σ * η t /
          (b t : ℝ) ^ ((p - 1) / p) := by
  have := hP.isProb
  let R_const : ℝ :=
    (avgHolderConst L * (Fintype.card n : ℝ) ^ ((1 + ν) / 2) * (η t) ^ (1 + ν)) / (1 + ν) +
      (2 : ℝ) ^ (2 / p) * Real.sqrt (Fintype.card n) * σ * η t / (b t : ℝ) ^ ((p - 1) / p)
  have herm_t_int := muon_no_momentum_integrable_erm hA hP hη hO hW t
  have herm_t1_int := muon_no_momentum_integrable_erm hA hP hη hO hW (t + 1)
  have hgrad_norm_int := (muon_no_momentum_integrable_ermGrad hA hP hη hO hW t).norm
  have hcond_le := muon_no_momentum_condExp_erm_succ_le hA hP hcard hη hO hW t
  have hscaled_int : Integrable (fun ω ↦ η t * ‖ermGrad grad (W t ω)‖) μ :=
    hgrad_norm_int.const_mul (η t)
  have hdiff_int : Integrable (fun ω ↦ erm f (W t ω) - η t * ‖ermGrad grad (W t ω)‖) μ :=
    herm_t_int.sub hscaled_int
  have hrhs_int : Integrable (fun ω ↦
      (erm f (W t ω) - η t * ‖ermGrad grad (W t ω)‖) + R_const) μ :=
    hdiff_int.add (integrable_const R_const)
  have hcond_le' : μ[fun ω ↦ erm f (W (t + 1) ω) | pastSigma ℱ t] ≤ᵐ[μ]
      fun ω ↦ (erm f (W t ω) - η t * ‖ermGrad grad (W t ω)‖) + R_const := by
    filter_upwards [hcond_le] with ω hω
    dsimp only [R_const]
    linarith
  have hint_le := integral_mono_ae integrable_condExp hrhs_int hcond_le'
  have hadd_eq : (∫ ω, (erm f (W t ω) - η t * ‖ermGrad grad (W t ω)‖) + R_const ∂μ) =
      (∫ ω, (erm f (W t ω) - η t * ‖ermGrad grad (W t ω)‖) ∂μ) + ∫ _, R_const ∂μ :=
    integral_add hdiff_int (integrable_const R_const)
  have hsub_eq : (∫ ω, (erm f (W t ω) - η t * ‖ermGrad grad (W t ω)‖) ∂μ) =
      (∫ ω, erm f (W t ω) ∂μ) - ∫ ω, η t * ‖ermGrad grad (W t ω)‖ ∂μ :=
    integral_sub herm_t_int hscaled_int
  rw [integral_condExp (pastSigma_le ℱ t), hadd_eq, hsub_eq, integral_const_mul, integral_const,
    probReal_univ, smul_eq_mul, one_mul] at hint_le
  dsimp only [R_const] at hint_le
  linarith

/-- Finite-horizon Cesàro upper bound on the step-weighted expected gradient norm of Muon without
momentum (`β = 0`) over `t ∈ Finset.range T` (`1 ≤ T`) for any global lower bound `fStar₀` of
`erm f`. -/
theorem muon_no_momentum_rate_upper_finset {N : ℕ} {ν p σ : ℝ} {L fStar : Fin N → ℝ}
    {f : Fin N → Matrix m n ℝ → ℝ} {grad : Fin N → Matrix m n ℝ → Matrix m n ℝ}
    {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ] {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {b : ℕ → ℕ} {η : ℕ → ℝ} {g : Ξ → Matrix m n ℝ → Matrix m n ℝ}
    {W O : ℕ → Ω → Matrix m n ℝ} {ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ}
    {W₀ : Matrix m n ℝ} {fStar₀ : ℝ} {T : ℕ}
    (hA : HolderErmAssumption ν L f grad fStar)
    (hP : StochasticBatchProcess μ ℱ p σ b (ermGrad grad) g W ξ)
    (hcard : Fintype.card n ≤ Fintype.card m)
    (hη : ∀ t : ℕ, 0 < η t)
    (hO : ∀ t : ℕ, ∀ ω : Ω,
      O t ω ∈ NormedSpace.metricProjSet (Matrix.stiefelMatrixSet m n)
        (miniBatchGrad (b t) g (ξ t ω) (W t ω)))
    (hW : ∀ t : ℕ, ∀ ω : Ω, W (t + 1) ω = W t ω - η t • O t ω)
    (hW₀ : ∀ ω : Ω, W 0 ω = W₀)
    (hfStar₀ : ∀ W : Matrix m n ℝ, fStar₀ ≤ erm f W)
    (hT : 1 ≤ T) :
    (∑ t ∈ Finset.range T, η t * ∫ ω, ‖ermGrad grad (W t ω)‖ ∂μ) /
        (∑ t ∈ Finset.range T, η t) ≤
      (erm f W₀ - fStar₀) / (∑ t ∈ Finset.range T, η t) +
        (avgHolderConst L * (Fintype.card n : ℝ) ^ ((1 + ν) / 2) / (1 + ν)) /
          (∑ t ∈ Finset.range T, η t) * (∑ t ∈ Finset.range T, (η t) ^ (1 + ν)) +
        ((2 : ℝ) ^ (2 / p) * Real.sqrt (Fintype.card n) * σ) /
          (∑ t ∈ Finset.range T, η t) *
          (∑ t ∈ Finset.range T, η t / (b t : ℝ) ^ ((p - 1) / p)) := by
  have := hP.isProb
  let C₂ : ℝ := avgHolderConst L * (Fintype.card n : ℝ) ^ ((1 + ν) / 2) / (1 + ν)
  let C₃ : ℝ := (2 : ℝ) ^ (2 / p) * Real.sqrt (Fintype.card n) * σ
  have hsum_step : ∑ t ∈ Finset.range T, η t * (∫ ω, ‖ermGrad grad (W t ω)‖ ∂μ) ≤
      ((∫ ω, erm f (W 0 ω) ∂μ) - (∫ ω, erm f (W T ω) ∂μ)) +
        C₂ * (∑ t ∈ Finset.range T, (η t) ^ (1 + ν)) +
        C₃ * (∑ t ∈ Finset.range T, η t / (b t : ℝ) ^ ((p - 1) / p)) := by
    have hle : ∑ t ∈ Finset.range T, η t * (∫ ω, ‖ermGrad grad (W t ω)‖ ∂μ) ≤
        ∑ t ∈ Finset.range T,
          (((∫ ω, erm f (W t ω) ∂μ) - (∫ ω, erm f (W (t + 1) ω) ∂μ)) +
            C₂ * (η t) ^ (1 + ν) + C₃ * (η t / (b t : ℝ) ^ ((p - 1) / p))) := by
      refine Finset.sum_le_sum fun t _ ↦ ?_
      have h1 := muon_no_momentum_expected_grad_step_le hA hP hcard hη hO hW t
      dsimp only [C₂, C₃]
      linarith [show (avgHolderConst L * (Fintype.card n : ℝ) ^ ((1 + ν) / 2) * (η t) ^ (1 + ν)) /
            (1 + ν) +
          (2 : ℝ) ^ (2 / p) * Real.sqrt (Fintype.card n) * σ * η t /
            (b t : ℝ) ^ ((p - 1) / p) =
        (avgHolderConst L * (Fintype.card n : ℝ) ^ ((1 + ν) / 2) / (1 + ν)) * (η t) ^ (1 + ν) +
          ((2 : ℝ) ^ (2 / p) * Real.sqrt (Fintype.card n) * σ) *
            (η t / (b t : ℝ) ^ ((p - 1) / p)) by ring]
    refine hle.trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_range_sub' (fun t ↦ ∫ ω, erm f (W t ω) ∂μ) T,
      ← Finset.mul_sum, ← Finset.mul_sum]
  have hW0_int : (∫ ω, erm f (W 0 ω) ∂μ) = erm f W₀ := by
    have heq : (fun ω ↦ erm f (W 0 ω)) = fun _ ↦ erm f W₀ := funext fun ω ↦ by rw [hW₀ ω]
    rw [heq, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hWT_low : fStar₀ ≤ ∫ ω, erm f (W T ω) ∂μ := by
    have hlow := integral_mono (integrable_const fStar₀)
      (muon_no_momentum_integrable_erm hA hP hη hO hW T) fun ω ↦ hfStar₀ (W T ω)
    rwa [integral_const, probReal_univ, smul_eq_mul, one_mul] at hlow
  have htotal : ∑ t ∈ Finset.range T, η t * (∫ ω, ‖ermGrad grad (W t ω)‖ ∂μ) ≤
      (erm f W₀ - fStar₀) +
        C₂ * (∑ t ∈ Finset.range T, (η t) ^ (1 + ν)) +
        C₃ * (∑ t ∈ Finset.range T, η t / (b t : ℝ) ^ ((p - 1) / p)) := by
    linarith
  have hden_pos : 0 < ∑ t ∈ Finset.range T, η t :=
    Finset.sum_pos (fun t _ ↦ hη t) (Finset.nonempty_range_iff.mpr (by omega))
  refine (div_le_div_of_nonneg_right htotal hden_pos.le).trans_eq ?_
  dsimp only [C₂, C₃]
  field_simp [hden_pos.ne']

/-- Infinite-series Cesàro upper convergence rate bound for Muon without momentum (`β = 0`) over
`t ∈ Finset.range T` (`1 ≤ T`) under summable `(η t) ^ (1 + ν)` and `η t / (b t) ^ ((p - 1) / p)`.
-/
theorem muon_no_momentum_rate_upper {N : ℕ} {ν p σ : ℝ} {L fStar : Fin N → ℝ}
    {f : Fin N → Matrix m n ℝ → ℝ} {grad : Fin N → Matrix m n ℝ → Matrix m n ℝ}
    {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ] {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {b : ℕ → ℕ} {η : ℕ → ℝ} {g : Ξ → Matrix m n ℝ → Matrix m n ℝ}
    {W O : ℕ → Ω → Matrix m n ℝ} {ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ}
    {W₀ : Matrix m n ℝ} {fStar₀ : ℝ} {T : ℕ}
    (hA : HolderErmAssumption ν L f grad fStar)
    (hP : StochasticBatchProcess μ ℱ p σ b (ermGrad grad) g W ξ)
    (hcard : Fintype.card n ≤ Fintype.card m)
    (hη : ∀ t : ℕ, 0 < η t)
    (hO : ∀ t : ℕ, ∀ ω : Ω,
      O t ω ∈ NormedSpace.metricProjSet (Matrix.stiefelMatrixSet m n)
        (miniBatchGrad (b t) g (ξ t ω) (W t ω)))
    (hW : ∀ t : ℕ, ∀ ω : Ω, W (t + 1) ω = W t ω - η t • O t ω)
    (hW₀ : ∀ ω : Ω, W 0 ω = W₀)
    (hfStar₀ : ∀ W : Matrix m n ℝ, fStar₀ ≤ erm f W)
    (hη_rpow_sum : Summable (fun t ↦ (η t) ^ (1 + ν)))
    (hη_batch_sum : Summable (fun t ↦ η t / (b t : ℝ) ^ ((p - 1) / p)))
    (hT : 1 ≤ T) :
    (∑ t ∈ Finset.range T, η t * ∫ ω, ‖ermGrad grad (W t ω)‖ ∂μ) /
        (∑ t ∈ Finset.range T, η t) ≤
      (erm f W₀ - fStar₀) / (∑ t ∈ Finset.range T, η t) +
        (avgHolderConst L * (Fintype.card n : ℝ) ^ ((1 + ν) / 2) / (1 + ν)) /
          (∑ t ∈ Finset.range T, η t) * (∑' t : ℕ, (η t) ^ (1 + ν)) +
        ((2 : ℝ) ^ (2 / p) * Real.sqrt (Fintype.card n) * σ) /
          (∑ t ∈ Finset.range T, η t) *
          (∑' t : ℕ, η t / (b t : ℝ) ^ ((p - 1) / p)) := by
  have hfin := muon_no_momentum_rate_upper_finset hA hP hcard hη hO hW hW₀ hfStar₀ hT
  have hden_pos : 0 < ∑ t ∈ Finset.range T, η t :=
    Finset.sum_pos (fun t _ ↦ hη t) (Finset.nonempty_range_iff.mpr (by omega))
  have h1ν : 0 < 1 + ν := by linarith [hA.nu_pos]
  have hL : 0 ≤ avgHolderConst L := hA.avgHolderConst_pos.le
  have hσ : 0 ≤ σ := (hP.coord_assum 0).sigma_nonneg
  have htsum1 : (∑ t ∈ Finset.range T, (η t) ^ (1 + ν)) ≤ ∑' t : ℕ, (η t) ^ (1 + ν) :=
    hη_rpow_sum.sum_le_tsum (Finset.range T) fun t _ ↦ Real.rpow_nonneg (hη t).le _
  have htsum2 : (∑ t ∈ Finset.range T, η t / (b t : ℝ) ^ ((p - 1) / p)) ≤
      ∑' t : ℕ, η t / (b t : ℝ) ^ ((p - 1) / p) :=
    hη_batch_sum.sum_le_tsum (Finset.range T) fun t _ ↦
      div_nonneg (hη t).le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hc2_nonneg : 0 ≤
      (avgHolderConst L * (Fintype.card n : ℝ) ^ ((1 + ν) / 2) / (1 + ν)) /
        (∑ t ∈ Finset.range T, η t) := by positivity
  have hc3_nonneg : 0 ≤
      ((2 : ℝ) ^ (2 / p) * Real.sqrt (Fintype.card n) * σ) /
        (∑ t ∈ Finset.range T, η t) := by positivity
  refine hfin.trans ?_
  gcongr

/-- Specialization of `muon_no_momentum_rate_upper` to the canonical ERM lower bound
`avgLowerBound fStar`. -/
theorem muon_no_momentum_rate_upper_avgLowerBound {N : ℕ} {ν p σ : ℝ} {L fStar : Fin N → ℝ}
    {f : Fin N → Matrix m n ℝ → ℝ} {grad : Fin N → Matrix m n ℝ → Matrix m n ℝ}
    {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ] {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {b : ℕ → ℕ} {η : ℕ → ℝ} {g : Ξ → Matrix m n ℝ → Matrix m n ℝ}
    {W O : ℕ → Ω → Matrix m n ℝ} {ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ}
    {W₀ : Matrix m n ℝ} {T : ℕ}
    (hA : HolderErmAssumption ν L f grad fStar)
    (hP : StochasticBatchProcess μ ℱ p σ b (ermGrad grad) g W ξ)
    (hcard : Fintype.card n ≤ Fintype.card m)
    (hη : ∀ t : ℕ, 0 < η t)
    (hO : ∀ t : ℕ, ∀ ω : Ω,
      O t ω ∈ NormedSpace.metricProjSet (Matrix.stiefelMatrixSet m n)
        (miniBatchGrad (b t) g (ξ t ω) (W t ω)))
    (hW : ∀ t : ℕ, ∀ ω : Ω, W (t + 1) ω = W t ω - η t • O t ω)
    (hW₀ : ∀ ω : Ω, W 0 ω = W₀)
    (hη_rpow_sum : Summable (fun t ↦ (η t) ^ (1 + ν)))
    (hη_batch_sum : Summable (fun t ↦ η t / (b t : ℝ) ^ ((p - 1) / p)))
    (hT : 1 ≤ T) :
    (∑ t ∈ Finset.range T, η t * ∫ ω, ‖ermGrad grad (W t ω)‖ ∂μ) /
        (∑ t ∈ Finset.range T, η t) ≤
      (erm f W₀ - avgLowerBound fStar) / (∑ t ∈ Finset.range T, η t) +
        (avgHolderConst L * (Fintype.card n : ℝ) ^ ((1 + ν) / 2) / (1 + ν)) /
          (∑ t ∈ Finset.range T, η t) * (∑' t : ℕ, (η t) ^ (1 + ν)) +
        ((2 : ℝ) ^ (2 / p) * Real.sqrt (Fintype.card n) * σ) /
          (∑ t ∈ Finset.range T, η t) *
          (∑' t : ℕ, η t / (b t : ℝ) ^ ((p - 1) / p)) :=
  muon_no_momentum_rate_upper hA hP hcard hη hO hW hW₀ hA.avgLowerBound_le hη_rpow_sum
    hη_batch_sum hT

/-- Explicit `O(1 / T ^ (1 - a))` Cesàro and minimum-iterate convergence rate for Muon without
momentum (`β = 0`, Section 1.3.3, `L165`) under polynomial step sizes `η_t = η₀ / (t + 1) ^ a`
(`0 < η₀`, `0 < a < 1`, `1 < (1 + ν) * a`) and geometric batch growth `(b₀ : ℝ) * δ ^ t ≤ b t`
(`1 ≤ b₀`, `1 < δ`). -/
theorem muon_no_momentum_polynomial_step_rate {N : ℕ} {ν p σ : ℝ} {L fStar : Fin N → ℝ}
    {f : Fin N → Matrix m n ℝ → ℝ} {grad : Fin N → Matrix m n ℝ → Matrix m n ℝ}
    {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ] {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {b : ℕ → ℕ} {g : Ξ → Matrix m n ℝ → Matrix m n ℝ}
    {W O : ℕ → Ω → Matrix m n ℝ} {ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ}
    {W₀ : Matrix m n ℝ} {η₀ a δ : ℝ} {b₀ : ℕ}
    (hA : HolderErmAssumption ν L f grad fStar)
    (hP : StochasticBatchProcess μ ℱ p σ b (ermGrad grad) g W ξ)
    (hcard : Fintype.card n ≤ Fintype.card m)
    (hη₀ : 0 < η₀) (ha₀ : 0 < a) (ha₁ : a < 1) (hc : 1 < (1 + ν) * a)
    (hb₀ : 1 ≤ b₀) (hδ : 1 < δ)
    (hb_ge : ∀ t : ℕ, (b₀ : ℝ) * δ ^ t ≤ (b t : ℝ))
    (hO : ∀ t : ℕ, ∀ ω : Ω,
      O t ω ∈ NormedSpace.metricProjSet (Matrix.stiefelMatrixSet m n)
        (miniBatchGrad (b t) g (ξ t ω) (W t ω)))
    (hW : ∀ t : ℕ, ∀ ω : Ω, W (t + 1) ω = W t ω - (η₀ / (t + 1 : ℝ) ^ a) • O t ω)
    (hW₀ : ∀ ω : Ω, W 0 ω = W₀) :
    ∃ C > 0, ∀ T ≥ 1,
      (∑ t ∈ Finset.range T, (η₀ / (t + 1 : ℝ) ^ a) * ∫ ω, ‖ermGrad grad (W t ω)‖ ∂μ) /
        (∑ t ∈ Finset.range T, (η₀ / (t + 1 : ℝ) ^ a)) ≤ C / (T : ℝ) ^ (1 - a) ∧
      ∃ t ∈ Finset.range T, (∫ ω, ‖ermGrad grad (W t ω)‖ ∂μ) ≤ C / (T : ℝ) ^ (1 - a) := by
  let η : ℕ → ℝ := fun t ↦ η₀ / (t + 1 : ℝ) ^ a
  have hη : ∀ t : ℕ, 0 < η t := fun t ↦ div_pos hη₀ (Real.rpow_pos_of_pos (by positivity) a)
  have hp : 1 < p := (hP.coord_assum 0).one_lt_p
  have hexp_pos : 0 < (p - 1) / p := div_pos (sub_pos.mpr hp) (zero_lt_one.trans hp)
  obtain ⟨_, hη_rpow_sum, hη_geom_sum⟩ :=
    appendix_muon_without_series_conditions hη₀ ha₀.le ha₁.le hA.nu_pos.le hc hp hb₀ hδ
  have hη_batch_sum : Summable (fun t ↦ η t / (b t : ℝ) ^ ((p - 1) / p)) := by
    refine Summable.of_nonneg_of_le
      (fun t ↦ div_nonneg (hη t).le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      (fun t ↦ ?_) hη_geom_sum
    have hb0_pos : (0 : ℝ) < (b₀ : ℝ) * δ ^ t :=
      mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega)))
        (pow_pos (zero_lt_one.trans hδ) t)
    exact div_le_div_of_nonneg_left (hη t).le (Real.rpow_pos_of_pos hb0_pos _)
      (Real.rpow_le_rpow hb0_pos.le (hb_ge t) hexp_pos.le)
  have h1ν : 0 < 1 + ν := by linarith [hA.nu_pos]
  have hL : 0 ≤ avgHolderConst L := hA.avgHolderConst_pos.le
  have hσ : 0 ≤ σ := (hP.coord_assum 0).sigma_nonneg
  let c₂ : ℝ := avgHolderConst L * (Fintype.card n : ℝ) ^ ((1 + ν) / 2) / (1 + ν)
  let c₃ : ℝ := (2 : ℝ) ^ (2 / p) * Real.sqrt (Fintype.card n) * σ
  let K : ℝ := (erm f W₀ - avgLowerBound fStar) +
    c₂ * (∑' t : ℕ, (η t) ^ (1 + ν)) + c₃ * (∑' t : ℕ, η t / (b t : ℝ) ^ ((p - 1) / p)) + 1
  have hK_pos : 0 < K := by
    have hgap : 0 ≤ erm f W₀ - avgLowerBound fStar := sub_nonneg.mpr (hA.avgLowerBound_le W₀)
    have hs1 : 0 ≤ ∑' t : ℕ, (η t) ^ (1 + ν) := tsum_nonneg fun t ↦ Real.rpow_nonneg (hη t).le _
    have hs2 : 0 ≤ ∑' t : ℕ, η t / (b t : ℝ) ^ ((p - 1) / p) :=
      tsum_nonneg fun t ↦ div_nonneg (hη t).le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hc2 : 0 ≤ c₂ := by dsimp only [c₂]; positivity
    have hc3 : 0 ≤ c₃ := by dsimp only [c₃]; positivity
    dsimp only [K]; nlinarith
  let c_low : ℝ := η₀ * (1 - (2 : ℝ) ^ (a - 1)) / (1 - a)
  have hclow_pos : 0 < c_low := by
    have h2lt : (2 : ℝ) ^ (a - 1) < 1 := by
      simpa only [Real.rpow_zero] using
        Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith : a - 1 < 0)
    exact div_pos (mul_pos hη₀ (sub_pos.mpr h2lt)) (by linarith)
  refine ⟨K / c_low, div_pos hK_pos hclow_pos, fun T hT ↦ ?_⟩
  set ST : ℝ := ∑ t ∈ Finset.range T, η t
  have hrate := muon_no_momentum_rate_upper_avgLowerBound hA hP hcard hη hO hW hW₀ hη_rpow_sum
    hη_batch_sum hT
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hTrpow_pos : 0 < (T : ℝ) ^ (1 - a) := Real.rpow_pos_of_pos hT_pos _
  have hS_ge : c_low * (T : ℝ) ^ (1 - a) ≤ ST :=
    appendix_sum_eta_ge_rpow_theta hη₀.le ha₀.le ha₁ hT
  have hS_pos : 0 < ST := (mul_pos hclow_pos hTrpow_pos).trans_le hS_ge
  have hcesaro : (∑ t ∈ Finset.range T, η t * ∫ ω, ‖ermGrad grad (W t ω)‖ ∂μ) / ST ≤
      (K / c_low) / (T : ℝ) ^ (1 - a) := by
    have hnum_le : (erm f W₀ - avgLowerBound fStar) / ST +
        c₂ / ST * (∑' t : ℕ, (η t) ^ (1 + ν)) +
        c₃ / ST * (∑' t : ℕ, η t / (b t : ℝ) ^ ((p - 1) / p)) ≤ K / ST := by
      have hrew : (erm f W₀ - avgLowerBound fStar) / ST +
          c₂ / ST * (∑' t : ℕ, (η t) ^ (1 + ν)) +
          c₃ / ST * (∑' t : ℕ, η t / (b t : ℝ) ^ ((p - 1) / p)) = (K - 1) / ST := by
        dsimp only [K]; field_simp [hS_pos.ne']; ring
      rw [hrew]; exact div_le_div_of_nonneg_right (by linarith) hS_pos.le
    calc (∑ t ∈ Finset.range T, η t * ∫ ω, ‖ermGrad grad (W t ω)‖ ∂μ) / ST
        ≤ K / ST := hrate.trans hnum_le
      _ ≤ K / (c_low * (T : ℝ) ^ (1 - a)) :=
          div_le_div_of_nonneg_left hK_pos.le (mul_pos hclow_pos hTrpow_pos) hS_ge
      _ = (K / c_low) / (T : ℝ) ^ (1 - a) := div_mul_eq_div_div K c_low _
  refine ⟨hcesaro, ?_⟩
  by_contra! hgt
  have hsum_lt : ∑ t ∈ Finset.range T, η t * ((K / c_low) / (T : ℝ) ^ (1 - a)) <
      ∑ t ∈ Finset.range T, η t * ∫ ω, ‖ermGrad grad (W t ω)‖ ∂μ :=
    Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega))
      fun t ht ↦ mul_lt_mul_of_pos_left (hgt t ht) (hη t)
  rw [← Finset.sum_mul] at hsum_lt
  linarith [(lt_div_iff₀' hS_pos).mpr hsum_lt]

end UpperRateBound

/-! ### Lower Cesàro convergence rate bound
(Theorem 4.3, lines 999–1048) -/

section LowerRateBound

variable {m n Ω Ξ : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- One-step conditional expectation lower bound on `erm f (W (t + 1))` for `t ≥ t₂` under
`LocalConvexDescentAssumption` for Muon without momentum (`β = 0`). -/
theorem muon_no_momentum_condExp_erm_succ_ge {N : ℕ} {ν p σ : ℝ} {L fStar : Fin N → ℝ}
    {f : Fin N → Matrix m n ℝ → ℝ} {grad : Fin N → Matrix m n ℝ → Matrix m n ℝ}
    {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ] {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {b : ℕ → ℕ} {η : ℕ → ℝ} {g : Ξ → Matrix m n ℝ → Matrix m n ℝ}
    {W O : ℕ → Ω → Matrix m n ℝ} {ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ} {t₂ t : ℕ}
    (hA : HolderErmAssumption ν L f grad fStar)
    (hP : StochasticBatchProcess μ ℱ p σ b (ermGrad grad) g W ξ)
    (hL : LocalConvexDescentAssumption μ (erm f) W t₂)
    (hη : ∀ s : ℕ, 0 < η s)
    (hO : ∀ s : ℕ, ∀ ω : Ω,
      O s ω ∈ NormedSpace.metricProjSet (Matrix.stiefelMatrixSet m n)
        (miniBatchGrad (b s) g (ξ s ω) (W s ω)))
    (hW : ∀ s : ℕ, ∀ ω : Ω, W (s + 1) ω = W s ω - η s • O s ω)
    (ht : t₂ ≤ t) :
    (fun ω ↦ erm f (W t ω) - Real.sqrt (Fintype.card n) * η t * ‖ermGrad grad (W t ω)‖) ≤ᵐ[μ]
      μ[fun ω ↦ erm f (W (t + 1) ω) | pastSigma ℱ t] := by
  have := hP.isProb
  have hae_pt : ∀ᵐ ω ∂μ,
      erm f (W t ω) - Real.sqrt (Fintype.card n) * η t * ‖ermGrad grad (W t ω)‖ ≤
        erm f (W (t + 1) ω) := by
    filter_upwards [hL.ae_erm_succ_ge hA ht] with ω hconv
    have hstep : W (t + 1) ω - W t ω = -(η t • O t ω) := by
      rw [hW t ω, sub_sub_cancel_left]
    have hinner : ⟪ermGrad grad (W t ω), W (t + 1) ω - W t ω⟫_ℝ =
        -(η t * ⟪ermGrad grad (W t ω), O t ω⟫_ℝ) := by
      rw [hstep, inner_neg_right, frobenius_inner_smul_right]
    have hcs : ⟪ermGrad grad (W t ω), O t ω⟫_ℝ ≤
        Real.sqrt (Fintype.card n) * ‖ermGrad grad (W t ω)‖ := by
      calc ⟪ermGrad grad (W t ω), O t ω⟫_ℝ
          ≤ ‖ermGrad grad (W t ω)‖ * ‖O t ω‖ := real_inner_le_norm _ _
        _ = Real.sqrt (Fintype.card n) * ‖ermGrad grad (W t ω)‖ := by
            rw [orth_norm_eq_sqrt (hO t ω), mul_comm]
    have hscaled := mul_le_mul_of_nonneg_left hcs (hη t).le
    linarith
  have herm_t_int := muon_no_momentum_integrable_erm hA hP hη hO hW t
  have herm_t1_int := muon_no_momentum_integrable_erm hA hP hη hO hW (t + 1)
  have hgrad_norm_int := (muon_no_momentum_integrable_ermGrad hA hP hη hO hW t).norm
  have hlhs_int : Integrable
      (fun ω ↦ erm f (W t ω) - Real.sqrt (Fintype.card n) * η t * ‖ermGrad grad (W t ω)‖) μ :=
    herm_t_int.sub (hgrad_norm_int.const_mul (Real.sqrt (Fintype.card n) * η t))
  have hlhs_sm : StronglyMeasurable[pastSigma ℱ t]
      (fun ω ↦ erm f (W t ω) - Real.sqrt (Fintype.card n) * η t * ‖ermGrad grad (W t ω)‖) :=
    ((hA.continuous_erm.measurable.comp (hP.measurable_W_past t)).stronglyMeasurable).sub
      (stronglyMeasurable_const.mul
        (stronglyMeasurable_of_measurable_matrix
          (hA.continuous_ermGrad.measurable.comp (hP.measurable_W_past t))).norm)
  have hmono := condExp_mono (m := pastSigma ℱ t) hlhs_int herm_t1_int hae_pt
  rwa [condExp_of_stronglyMeasurable (pastSigma_le ℱ t) hlhs_sm hlhs_int] at hmono

/-- Lower Cesàro convergence rate bounds for Muon without momentum (`β = 0`) over
`t ∈ Finset.Ico t₂ (T + t₂)` (`1 ≤ T`) under `HolderErmAssumption` and
`LocalConvexDescentAssumption`, establishing both the finite-horizon expected objective gap lower
bound and the infimal `C₄` lower bound. -/
theorem muon_no_momentum_rate_lower [Nonempty n] {N : ℕ} {ν p σ : ℝ} {L fStar : Fin N → ℝ}
    {f : Fin N → Matrix m n ℝ → ℝ} {grad : Fin N → Matrix m n ℝ → Matrix m n ℝ}
    {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ] {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {b : ℕ → ℕ} {η : ℕ → ℝ} {g : Ξ → Matrix m n ℝ → Matrix m n ℝ}
    {W O : ℕ → Ω → Matrix m n ℝ} {ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ} {t₂ T : ℕ}
    (hA : HolderErmAssumption ν L f grad fStar)
    (hP : StochasticBatchProcess μ ℱ p σ b (ermGrad grad) g W ξ)
    (hL : LocalConvexDescentAssumption μ (erm f) W t₂)
    (hη : ∀ t : ℕ, 0 < η t)
    (hO : ∀ t : ℕ, ∀ ω : Ω,
      O t ω ∈ NormedSpace.metricProjSet (Matrix.stiefelMatrixSet m n)
        (miniBatchGrad (b t) g (ξ t ω) (W t ω)))
    (hW : ∀ t : ℕ, ∀ ω : Ω, W (t + 1) ω = W t ω - η t • O t ω)
    (hT : 1 ≤ T) :
    ((((∫ ω, erm f (W t₂ ω) ∂μ) - (∫ ω, erm f (W (T + t₂) ω) ∂μ)) /
        Real.sqrt (Fintype.card n)) /
      (∑ t ∈ Finset.Ico t₂ (T + t₂), η t) ≤
      (∑ t ∈ Finset.Ico t₂ (T + t₂), η t * ∫ ω, ‖ermGrad grad (W t ω)‖ ∂μ) /
      (∑ t ∈ Finset.Ico t₂ (T + t₂), η t)) ∧
    (((1 / Real.sqrt (Fintype.card n)) *
        sInf {x : ℝ | ∃ t : ℕ, t₂ ≤ t ∧
          x = (∫ ω, erm f (W t₂ ω) ∂μ) - (∫ ω, erm f (W t ω) ∂μ)}) /
      (∑ t ∈ Finset.Ico t₂ (T + t₂), η t) ≤
      (((∫ ω, erm f (W t₂ ω) ∂μ) - (∫ ω, erm f (W (T + t₂) ω) ∂μ)) /
        Real.sqrt (Fintype.card n)) /
      (∑ t ∈ Finset.Ico t₂ (T + t₂), η t)) ∧
    (((1 / Real.sqrt (Fintype.card n)) *
        sInf {x : ℝ | ∃ t : ℕ, t₂ ≤ t ∧
          x = (∫ ω, erm f (W t₂ ω) ∂μ) - (∫ ω, erm f (W t ω) ∂μ)}) /
      (∑ t ∈ Finset.Ico t₂ (T + t₂), η t) ≤
      (∑ t ∈ Finset.Ico t₂ (T + t₂), η t * ∫ ω, ‖ermGrad grad (W t ω)‖ ∂μ) /
      (∑ t ∈ Finset.Ico t₂ (T + t₂), η t)) := by
  have := hP.isProb
  have hsqrt_pos : 0 < Real.sqrt (Fintype.card n) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hstep : ∀ t : ℕ, t₂ ≤ t →
      (∫ ω, erm f (W t ω) ∂μ) - (∫ ω, erm f (W (t + 1) ω) ∂μ) ≤
        Real.sqrt (Fintype.card n) * (η t * ∫ ω, ‖ermGrad grad (W t ω)‖ ∂μ) := fun t ht ↦ by
    have herm_t_int := muon_no_momentum_integrable_erm hA hP hη hO hW t
    have hgrad_norm_int := (muon_no_momentum_integrable_ermGrad hA hP hη hO hW t).norm
    have hscaled_int :
        Integrable (fun ω ↦ (Real.sqrt (Fintype.card n) * η t) * ‖ermGrad grad (W t ω)‖) μ :=
      hgrad_norm_int.const_mul (Real.sqrt (Fintype.card n) * η t)
    have hlhs_int : Integrable
        (fun ω ↦ erm f (W t ω) - Real.sqrt (Fintype.card n) * η t * ‖ermGrad grad (W t ω)‖) μ :=
      herm_t_int.sub hscaled_int
    have hint := integral_mono_ae hlhs_int integrable_condExp
      (muon_no_momentum_condExp_erm_succ_ge hA hP hL hη hO hW ht)
    have hsub_eq :
        (∫ ω, (erm f (W t ω) -
            (Real.sqrt (Fintype.card n) * η t) * ‖ermGrad grad (W t ω)‖) ∂μ) =
          (∫ ω, erm f (W t ω) ∂μ) -
            ∫ ω, (Real.sqrt (Fintype.card n) * η t) * ‖ermGrad grad (W t ω)‖ ∂μ :=
      integral_sub herm_t_int hscaled_int
    rw [integral_condExp (pastSigma_le ℱ t), hsub_eq, integral_const_mul] at hint
    linarith
  have htel_eq : ∑ t ∈ Finset.Ico t₂ (T + t₂),
      ((∫ ω, erm f (W t ω) ∂μ) - (∫ ω, erm f (W (t + 1) ω) ∂μ)) =
      (∫ ω, erm f (W t₂ ω) ∂μ) - (∫ ω, erm f (W (T + t₂) ω) ∂μ) := by
    rw [Finset.sum_Ico_eq_sum_range]
    have hsub : T + t₂ - t₂ = T := Nat.add_sub_cancel T t₂
    rw [hsub]
    have hshift : (∑ k ∈ Finset.range T,
        ((∫ ω, erm f (W (t₂ + k) ω) ∂μ) - (∫ ω, erm f (W (t₂ + k + 1) ω) ∂μ))) =
        (∫ ω, erm f (W (t₂ + 0) ω) ∂μ) - (∫ ω, erm f (W (t₂ + T) ω) ∂μ) :=
      Finset.sum_range_sub' (fun k ↦ ∫ ω, erm f (W (t₂ + k) ω) ∂μ) T
    simpa only [Nat.add_zero, Nat.add_comm t₂ T] using hshift
  have hsum_le : (∫ ω, erm f (W t₂ ω) ∂μ) - (∫ ω, erm f (W (T + t₂) ω) ∂μ) ≤
      Real.sqrt (Fintype.card n) *
        ∑ t ∈ Finset.Ico t₂ (T + t₂), η t * ∫ ω, ‖ermGrad grad (W t ω)‖ ∂μ := by
    rw [← htel_eq, Finset.mul_sum]
    exact Finset.sum_le_sum fun t ht ↦ hstep t (Finset.mem_Ico.mp ht).1
  have hdiv_sqrt : ((∫ ω, erm f (W t₂ ω) ∂μ) - (∫ ω, erm f (W (T + t₂) ω) ∂μ)) /
      Real.sqrt (Fintype.card n) ≤
      ∑ t ∈ Finset.Ico t₂ (T + t₂), η t * ∫ ω, ‖ermGrad grad (W t ω)‖ ∂μ :=
    (div_le_iff₀' hsqrt_pos).mpr hsum_le
  have hden_pos : 0 < ∑ t ∈ Finset.Ico t₂ (T + t₂), η t :=
    Finset.sum_pos (fun t _ ↦ hη t) ⟨t₂, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  have hgap_le : (((∫ ω, erm f (W t₂ ω) ∂μ) - (∫ ω, erm f (W (T + t₂) ω) ∂μ)) /
        Real.sqrt (Fintype.card n)) / (∑ t ∈ Finset.Ico t₂ (T + t₂), η t) ≤
      (∑ t ∈ Finset.Ico t₂ (T + t₂), η t * ∫ ω, ‖ermGrad grad (W t ω)‖ ∂μ) /
        (∑ t ∈ Finset.Ico t₂ (T + t₂), η t) :=
    div_le_div_of_nonneg_right hdiv_sqrt hden_pos.le
  have hc4_le_gap : ((1 / Real.sqrt (Fintype.card n)) *
        sInf {x : ℝ | ∃ t : ℕ, t₂ ≤ t ∧
          x = (∫ ω, erm f (W t₂ ω) ∂μ) - (∫ ω, erm f (W t ω) ∂μ)}) /
      (∑ t ∈ Finset.Ico t₂ (T + t₂), η t) ≤
      (((∫ ω, erm f (W t₂ ω) ∂μ) - (∫ ω, erm f (W (T + t₂) ω) ∂μ)) /
        Real.sqrt (Fintype.card n)) / (∑ t ∈ Finset.Ico t₂ (T + t₂), η t) := by
    have hinf_le : sInf {x : ℝ | ∃ t : ℕ, t₂ ≤ t ∧
        x = (∫ ω, erm f (W t₂ ω) ∂μ) - (∫ ω, erm f (W t ω) ∂μ)} ≤
        (∫ ω, erm f (W t₂ ω) ∂μ) - (∫ ω, erm f (W (T + t₂) ω) ∂μ) :=
      csInf_le hL.diff_bddBelow ⟨T + t₂, Nat.le_add_left t₂ T, rfl⟩
    have hnum_le : (1 / Real.sqrt (Fintype.card n)) *
        sInf {x : ℝ | ∃ t : ℕ, t₂ ≤ t ∧
          x = (∫ ω, erm f (W t₂ ω) ∂μ) - (∫ ω, erm f (W t ω) ∂μ)} ≤
        ((∫ ω, erm f (W t₂ ω) ∂μ) - (∫ ω, erm f (W (T + t₂) ω) ∂μ)) /
          Real.sqrt (Fintype.card n) := by
      rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right hinf_le hsqrt_pos.le
    exact div_le_div_of_nonneg_right hnum_le hden_pos.le
  exact ⟨hgap_le, hc4_le_gap, hc4_le_gap.trans hgap_le⟩

end LowerRateBound

end Papers.arxiv_2603_15059

end
