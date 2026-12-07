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

public import Papers.arxiv_2603_15059.MiniBatchProperties

import TauCeti.MeasureTheory.MeasurableSpace.Selection

/-!
# Measurable Stiefel Selector and Muon Trajectory Properties (`arXiv:2603.15059v2`)

Formalizes the Borel-measurable Stiefel metric projection selector, the canonical Muon trajectory
with momentum $\beta \in [0, 1)$, and the automatic measurability, norm boundedness, and
integrability of Muon iterates from Section 4 (`\eqref{Muon}`, `L753–763`) and Section 5
(`L1050–1056`) of Hideaki Iiduka's *"Muon Converges under Heavy-Tailed Noise: Nonconvex
Hölder-Smooth Empirical Risk Minimization"* (`arXiv:2603.15059v2`) under standard Lean axioms:

- **Measurable Stiefel metric projection selector (`exists_measurable_stiefelProjSelector`,
  `stiefelProjSelector`)**: proves via Kuratowski–Ryll-Nardzewski measurable selection
  (`Continuous.exists_measurable_isMinOn`) that whenever `Fintype.card n ≤ Fintype.card m`,
  `NormedSpace.metricProjSet (Matrix.stiefelMatrixSet m n)` admits a Borel-measurable selector on
  `Matrix m n ℝ`, inducing canonical adapted Muon iterates (`muonSeq`, `muonMomentum`,
  `muonDirection`) that form a `StochasticBatchProcess` without external measurability assumptions.
- **Automatic measurability, Frobenius ball bounds, and integrability**: proves for any iterate
  triple `(W, M, O)` satisfying `\eqref{Muon}` with `0 < η t` that `O t` is `ℱ t`-measurable with
  constant Frobenius norm `√(Fintype.card n)`, `W t` stays inside a deterministic Frobenius ball
  around `W₀`, and `erm f (W t ·)`, `ermGrad grad (W t ·)`, `O t`, and `M t` are integrable.

## Main declarations

- `exists_measurable_stiefelProjSelector`, `stiefelProjSelector`, `measurable_stiefelProjSelector`,
  `stiefelProjSelector_mem_metricProjSet`, `stiefelProjSelector_mem_stiefelMatrixSet`
- `muonSeq`, `muonMomentum`, `muonDirection`, `muonSeq_zero`, `muonSeq_succ`, `muonMomentum_eq`,
  `muonDirection_mem_metricProjSet`, `muonSeq_stochasticBatchProcess`
- `muon_O_eq_inv_eta_smul`, `muon_measurable_O_filtration`, `muon_stronglyMeasurable_O`,
  `muon_measurable_M_filtration`, `muon_measurable_prevM_past`
- `muon_norm_O_eq_sqrt`, `muon_integrable_O`, `muon_norm_W_sub_le`, `muon_integrable_ermGrad`,
  `muon_integrable_erm`, `muon_integrable_M`

## Source correspondence

- `\eqref{Muon}` (`L753–763`) and `\label{sec:5}` (`L1050–1056`) in
  `iiduka2026_v1.tex` (`arXiv:2603.15059v2`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_15059

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal InnerProductSpace Matrix.Norms.Frobenius Papers.arxiv_2603_15059

/-! ### Measurable Stiefel metric projection selector and canonical Muon trajectory -/

section StiefelSelector

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- Whenever `Fintype.card n ≤ Fintype.card m`, the Frobenius metric projection correspondence
`NormedSpace.metricProjSet (Matrix.stiefelMatrixSet m n)` admits a Borel-measurable selector on
`Matrix m n ℝ`. -/
theorem exists_measurable_stiefelProjSelector (hcard : Fintype.card n ≤ Fintype.card m) :
    ∃ proj : Matrix m n ℝ → Matrix m n ℝ, Measurable proj ∧
      ∀ A : Matrix m n ℝ,
        proj A ∈ NormedSpace.metricProjSet (Matrix.stiefelMatrixSet m n) A := by
  let K : Set (Matrix m n ℝ) := Matrix.stiefelMatrixSet m n
  have hK_closed : IsClosed K := Matrix.isClosed_stiefelMatrixSet m n
  have hK_compact : IsCompact K := Matrix.isCompact_stiefelMatrixSet m n
  have hK_ne : K.Nonempty := (Matrix.stiefelMatrixSet_nonempty_iff m n).mpr hcard
  have _ : PolishSpace (Matrix m n ℝ) := by
    change PolishSpace (m → n → ℝ)
    infer_instance
  have _ : PolishSpace K := hK_closed.polishSpace
  have _ : CompactSpace K := isCompact_iff_compactSpace.mp hK_compact
  let F : Matrix m n ℝ → K → ℝ := fun A B ↦ dist A (B : Matrix m n ℝ)
  have hF_cont : Continuous (Function.uncurry F) :=
    continuous_fst.dist (continuous_subtype_val.comp continuous_snd)
  have hF_min : ∀ A : Matrix m n ℝ, ∃ B : K, IsMinOn (F A) Set.univ B := fun A ↦ by
    obtain ⟨B, hB⟩ := Matrix.metricProjSet_stiefelMatrixSet_nonempty hcard A
    rw [NormedSpace.mem_metricProjSet_iff_forall_dist_le hK_ne] at hB
    exact ⟨⟨B, hB.1⟩, isMinOn_univ_iff.mpr fun Z ↦ hB.2 (Z : Matrix m n ℝ) Z.2⟩
  obtain ⟨T, hT_meas, hT_min⟩ := hF_cont.exists_measurable_isMinOn hF_min
  refine ⟨fun A ↦ (T A : Matrix m n ℝ), measurable_subtype_coe.comp hT_meas, fun A ↦ ?_⟩
  rw [NormedSpace.mem_metricProjSet_iff_forall_dist_le hK_ne]
  exact ⟨(T A).2, fun Z hZ ↦ isMinOn_univ_iff.mp (hT_min A) ⟨Z, hZ⟩⟩

/-- Canonical Borel-measurable Frobenius metric projection selector onto
`Matrix.stiefelMatrixSet m n` when `Fintype.card n ≤ Fintype.card m`. -/
def stiefelProjSelector (hcard : Fintype.card n ≤ Fintype.card m) :
    Matrix m n ℝ → Matrix m n ℝ :=
  (exists_measurable_stiefelProjSelector hcard).choose

/-- Definitional unfolding of `stiefelProjSelector`. -/
theorem stiefelProjSelector_def (hcard : Fintype.card n ≤ Fintype.card m) :
    stiefelProjSelector hcard = (exists_measurable_stiefelProjSelector hcard).choose := by
  rfl

/-- Borel measurability of `stiefelProjSelector`. -/
theorem measurable_stiefelProjSelector (hcard : Fintype.card n ≤ Fintype.card m) :
    Measurable (stiefelProjSelector hcard) :=
  (exists_measurable_stiefelProjSelector hcard).choose_spec.1

/-- Every image `stiefelProjSelector hcard A` is a Frobenius best approximation to `A` in
`Matrix.stiefelMatrixSet m n`. -/
theorem stiefelProjSelector_mem_metricProjSet (hcard : Fintype.card n ≤ Fintype.card m)
    (A : Matrix m n ℝ) :
    stiefelProjSelector hcard A ∈ NormedSpace.metricProjSet (Matrix.stiefelMatrixSet m n) A :=
  (exists_measurable_stiefelProjSelector hcard).choose_spec.2 A

/-- Every image `stiefelProjSelector hcard A` lies in `Matrix.stiefelMatrixSet m n`. -/
theorem stiefelProjSelector_mem_stiefelMatrixSet (hcard : Fintype.card n ≤ Fintype.card m)
    (A : Matrix m n ℝ) :
    stiefelProjSelector hcard A ∈ Matrix.stiefelMatrixSet m n :=
  NormedSpace.metricProjSet_subset _ _ (stiefelProjSelector_mem_metricProjSet hcard A)

private def muonRec {Ω Ξ : Type*} (hcard : Fintype.card n ≤ Fintype.card m)
    (W₀ M_neg1 : Matrix m n ℝ) (β : ℝ) (η : ℕ → ℝ) (b : ℕ → ℕ)
    (g : Ξ → Matrix m n ℝ → Matrix m n ℝ) (ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ) :
    ℕ → Ω → Matrix m n ℝ × Matrix m n ℝ
  | 0, _ => (W₀, M_neg1)
  | t + 1, ω =>
      let prev := muonRec hcard W₀ M_neg1 β η b g ξ t ω
      let Mt := β • prev.2 + (1 - β) • miniBatchGrad (b t) g (ξ t ω) prev.1
      let Ot := stiefelProjSelector hcard Mt
      (prev.1 - η t • Ot, Mt)

/-- Canonical Muon parameter sequence $W_t$ generated from initial point $W_0$, initial momentum
$M_{-1}$, momentum coefficient $\beta$, step sizes $\eta_t$, mini-batch sizes $b_t$, stochastic
gradient $g$, and sample stream $\xi$ via `stiefelProjSelector`. -/
def muonSeq {Ω Ξ : Type*} (hcard : Fintype.card n ≤ Fintype.card m)
    (W₀ M_neg1 : Matrix m n ℝ) (β : ℝ) (η : ℕ → ℝ) (b : ℕ → ℕ)
    (g : Ξ → Matrix m n ℝ → Matrix m n ℝ) (ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ)
    (t : ℕ) (ω : Ω) : Matrix m n ℝ :=
  (muonRec hcard W₀ M_neg1 β η b g ξ t ω).1

/-- Canonical Muon momentum sequence $M_t$ associated with `muonSeq`. -/
def muonMomentum {Ω Ξ : Type*} (hcard : Fintype.card n ≤ Fintype.card m)
    (W₀ M_neg1 : Matrix m n ℝ) (β : ℝ) (η : ℕ → ℝ) (b : ℕ → ℕ)
    (g : Ξ → Matrix m n ℝ → Matrix m n ℝ) (ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ)
    (t : ℕ) (ω : Ω) : Matrix m n ℝ :=
  β • (muonRec hcard W₀ M_neg1 β η b g ξ t ω).2 +
    (1 - β) • miniBatchGrad (b t) g (ξ t ω) (muonSeq hcard W₀ M_neg1 β η b g ξ t ω)

/-- Canonical Stiefel-projected direction sequence $O_t$ associated with `muonSeq`. -/
def muonDirection {Ω Ξ : Type*} (hcard : Fintype.card n ≤ Fintype.card m)
    (W₀ M_neg1 : Matrix m n ℝ) (β : ℝ) (η : ℕ → ℝ) (b : ℕ → ℕ)
    (g : Ξ → Matrix m n ℝ → Matrix m n ℝ) (ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ)
    (t : ℕ) (ω : Ω) : Matrix m n ℝ :=
  stiefelProjSelector hcard (muonMomentum hcard W₀ M_neg1 β η b g ξ t ω)

/-- Definitional unfolding of `muonDirection`. -/
theorem muonDirection_def {Ω Ξ : Type*} (hcard : Fintype.card n ≤ Fintype.card m)
    (W₀ M_neg1 : Matrix m n ℝ) (β : ℝ) (η : ℕ → ℝ) (b : ℕ → ℕ)
    (g : Ξ → Matrix m n ℝ → Matrix m n ℝ) (ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ) :
    muonDirection hcard W₀ M_neg1 β η b g ξ =
      fun t ω ↦ stiefelProjSelector hcard (muonMomentum hcard W₀ M_neg1 β η b g ξ t ω) := by
  rfl

/-- Evaluation of `muonDirection` at `(t, ω)`. -/
@[simp]
theorem muonDirection_apply {Ω Ξ : Type*} (hcard : Fintype.card n ≤ Fintype.card m)
    (W₀ M_neg1 : Matrix m n ℝ) (β : ℝ) (η : ℕ → ℝ) (b : ℕ → ℕ)
    (g : Ξ → Matrix m n ℝ → Matrix m n ℝ) (ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ)
    (t : ℕ) (ω : Ω) :
    muonDirection hcard W₀ M_neg1 β η b g ξ t ω =
      stiefelProjSelector hcard (muonMomentum hcard W₀ M_neg1 β η b g ξ t ω) := by
  rfl

/-- Initial parameter iterate `muonSeq ... 0 ω = W₀`. -/
@[simp]
theorem muonSeq_zero {Ω Ξ : Type*} (hcard : Fintype.card n ≤ Fintype.card m)
    (W₀ M_neg1 : Matrix m n ℝ) (β : ℝ) (η : ℕ → ℝ) (b : ℕ → ℕ)
    (g : Ξ → Matrix m n ℝ → Matrix m n ℝ) (ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ) (ω : Ω) :
    muonSeq hcard W₀ M_neg1 β η b g ξ 0 ω = W₀ := by
  rfl

/-- The canonical Muon parameter sequence satisfies $W_{t + 1} = W_t - \eta_t O_t$. -/
theorem muonSeq_succ {Ω Ξ : Type*} (hcard : Fintype.card n ≤ Fintype.card m)
    (W₀ M_neg1 : Matrix m n ℝ) (β : ℝ) (η : ℕ → ℝ) (b : ℕ → ℕ)
    (g : Ξ → Matrix m n ℝ → Matrix m n ℝ) (ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ)
    (t : ℕ) (ω : Ω) :
    muonSeq hcard W₀ M_neg1 β η b g ξ (t + 1) ω =
      muonSeq hcard W₀ M_neg1 β η b g ξ t ω -
        η t • muonDirection hcard W₀ M_neg1 β η b g ξ t ω := by
  rfl

/-- The canonical Muon momentum sequence satisfies the recursion
$M_t = \beta M_{t - 1} + (1 - \beta) \nabla f_{\xi_t}(W_t)$ with $M_{-1}$ at $t = 0$. -/
theorem muonMomentum_eq {Ω Ξ : Type*} (hcard : Fintype.card n ≤ Fintype.card m)
    (W₀ M_neg1 : Matrix m n ℝ) (β : ℝ) (η : ℕ → ℝ) (b : ℕ → ℕ)
    (g : Ξ → Matrix m n ℝ → Matrix m n ℝ) (ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ)
    (t : ℕ) (ω : Ω) :
    muonMomentum hcard W₀ M_neg1 β η b g ξ t ω =
      β • (if t = 0 then M_neg1 else muonMomentum hcard W₀ M_neg1 β η b g ξ (t - 1) ω) +
        (1 - β) • miniBatchGrad (b t) g (ξ t ω) (muonSeq hcard W₀ M_neg1 β η b g ξ t ω) := by
  cases t with
  | zero => rfl
  | succ t => simp [muonMomentum, muonRec, muonSeq]

/-- Every canonical direction `muonDirection` lies in the Frobenius metric projection set of
`muonMomentum` onto `Matrix.stiefelMatrixSet m n`. -/
theorem muonDirection_mem_metricProjSet {Ω Ξ : Type*} (hcard : Fintype.card n ≤ Fintype.card m)
    (W₀ M_neg1 : Matrix m n ℝ) (β : ℝ) (η : ℕ → ℝ) (b : ℕ → ℕ)
    (g : Ξ → Matrix m n ℝ → Matrix m n ℝ) (ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ)
    (t : ℕ) (ω : Ω) :
    muonDirection hcard W₀ M_neg1 β η b g ξ t ω ∈
      NormedSpace.metricProjSet (Matrix.stiefelMatrixSet m n)
        (muonMomentum hcard W₀ M_neg1 β η b g ξ t ω) :=
  stiefelProjSelector_mem_metricProjSet hcard _

/-- Given any i.i.d. mini-batch sample stream adapted to `ℱ`, the canonical `muonSeq` trajectory
is automatically adapted (`muonSeq ... (t + 1)` is `ℱ t`-measurable) and forms a
`StochasticBatchProcess`. -/
theorem muonSeq_stochasticBatchProcess {Ω Ξ : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {p σ : ℝ} {b : ℕ → ℕ}
    {gradF : Matrix m n ℝ → Matrix m n ℝ} {g : Ξ → Matrix m n ℝ → Matrix m n ℝ}
    {ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ}
    (hcard : Fintype.card n ≤ Fintype.card m)
    (W₀ M_neg1 : Matrix m n ℝ) (β : ℝ) (η : ℕ → ℝ)
    (hisProb : IsProbabilityMeasure μ) (hb_pos : ∀ t : ℕ, 0 < b t)
    (hg_meas : Measurable (fun q : Ξ × Matrix m n ℝ ↦ g q.1 q.2))
    (hgrad_cont : Continuous gradF)
    (hξ_meas : ∀ t : ℕ, Measurable[ℱ t] (ξ t))
    (hξ_indep : ∀ t : ℕ, iIndepFun (fun i ω ↦ ξ t ω i) μ)
    (hξ_ident : ∀ t : ℕ, ∀ i : Fin (b t),
      μ.map (fun ω ↦ ξ t ω i) = μ.map (fun ω ↦ ξ t ω ⟨0, hb_pos t⟩))
    (hcoord : ∀ t : ℕ, StochasticGradAssumption μ p σ gradF g (fun ω ↦ ξ t ω ⟨0, hb_pos t⟩))
    (hξ_past : ∀ t : ℕ, Indep (MeasurableSpace.comap (ξ (t + 1)) inferInstance) (ℱ t) μ) :
    StochasticBatchProcess μ ℱ p σ b gradF g (muonSeq hcard W₀ M_neg1 β η b g ξ) ξ := by
  have hrec_meas : ∀ t : ℕ,
      Measurable[pastSigma ℱ t] (fun ω ↦ (muonRec hcard W₀ M_neg1 β η b g ξ t ω).1) ∧
        Measurable[pastSigma ℱ t] (fun ω ↦ (muonRec hcard W₀ M_neg1 β η b g ξ t ω).2) := by
    intro t
    induction t with
    | zero => exact ⟨measurable_const, measurable_const⟩
    | succ t ih =>
      have hW_ft : Measurable[ℱ t] (fun ω ↦ (muonRec hcard W₀ M_neg1 β η b g ξ t ω).1) :=
        ih.1.mono (pastSigma_le_filtration ℱ t) le_rfl
      have hMprev_ft : Measurable[ℱ t] (fun ω ↦ (muonRec hcard W₀ M_neg1 β η b g ξ t ω).2) :=
        ih.2.mono (pastSigma_le_filtration ℱ t) le_rfl
      have hG_ft : Measurable[ℱ t] (fun ω ↦
          miniBatchGrad (b t) g (ξ t ω) (muonRec hcard W₀ M_neg1 β η b g ξ t ω).1) := by
        refine @Measurable.of_eval_matrix m n ℝ _ Ω (ℱ t) _ fun i j ↦ ?_
        have heq : (fun ω ↦
            miniBatchGrad (b t) g (ξ t ω) (muonRec hcard W₀ M_neg1 β η b g ξ t ω).1 i j) =
            fun ω ↦ (b t : ℝ)⁻¹ * ∑ k : Fin (b t),
              g (ξ t ω k) (muonRec hcard W₀ M_neg1 β η b g ξ t ω).1 i j := by
          ext ω; simp [miniBatchGrad_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
        rw [heq]
        refine measurable_const.mul (Finset.measurable_fun_sum _ fun k _ ↦ ?_)
        exact (Matrix.measurable_apply (i := i) (j := j)).comp
          (hg_meas.comp (((measurable_pi_apply k).comp (hξ_meas t)).prodMk hW_ft))
      have hMt_ft : Measurable[ℱ t] (fun ω ↦
          β • (muonRec hcard W₀ M_neg1 β η b g ξ t ω).2 +
            (1 - β) • miniBatchGrad (b t) g (ξ t ω)
              (muonRec hcard W₀ M_neg1 β η b g ξ t ω).1) := by
        refine @Measurable.of_eval_matrix m n ℝ _ Ω (ℱ t) _ fun i j ↦ ?_
        exact (measurable_const.mul ((Matrix.measurable_apply (i := i) (j := j)).comp
          hMprev_ft)).add
          (measurable_const.mul ((Matrix.measurable_apply (i := i) (j := j)).comp hG_ft))
      have hOt_ft : Measurable[ℱ t] (fun ω ↦
          stiefelProjSelector hcard
            (β • (muonRec hcard W₀ M_neg1 β η b g ξ t ω).2 +
              (1 - β) • miniBatchGrad (b t) g (ξ t ω)
                (muonRec hcard W₀ M_neg1 β η b g ξ t ω).1)) :=
        (measurable_stiefelProjSelector hcard).comp hMt_ft
      have hWsucc_ft : Measurable[ℱ t]
          (fun ω ↦ (muonRec hcard W₀ M_neg1 β η b g ξ (t + 1) ω).1) := by
        refine @Measurable.of_eval_matrix m n ℝ _ Ω (ℱ t) _ fun i j ↦ ?_
        exact ((Matrix.measurable_apply (i := i) (j := j)).comp hW_ft).sub
          (measurable_const.mul ((Matrix.measurable_apply (i := i) (j := j)).comp hOt_ft))
      exact ⟨hWsucc_ft, hMt_ft⟩
  exact
    { isProb := hisProb
      b_pos := hb_pos
      measurable_g_uncurry := hg_meas
      continuous_gradF := hgrad_cont
      measurable_xi := hξ_meas
      W_zero_const := ⟨W₀, fun _ ↦ rfl⟩
      W_succ_measurable := fun t ↦ (hrec_meas (t + 1)).1
      xi_iIndepFun := hξ_indep
      xi_identDistrib := hξ_ident
      coord_assum := hcoord
      xi_indep_past := hξ_past }

end StiefelSelector

/-! ### Automatic measurability, norm bounds, and integrability of Muon iterates -/

section IterateMeasurability

variable {m n Ω : Type*}

private lemma measurable_matrix_add {α : Type*} {mα : MeasurableSpace α}
    {f₁ f₂ : α → Matrix m n ℝ} (h₁ : Measurable[mα] f₁) (h₂ : Measurable[mα] f₂) :
    Measurable[mα] (fun x ↦ f₁ x + f₂ x) :=
  @Measurable.of_eval_matrix m n ℝ _ α mα _ fun _ _ ↦ h₁.eval_matrix.add h₂.eval_matrix

private lemma measurable_matrix_sub {α : Type*} {mα : MeasurableSpace α}
    {f₁ f₂ : α → Matrix m n ℝ} (h₁ : Measurable[mα] f₁) (h₂ : Measurable[mα] f₂) :
    Measurable[mα] (fun x ↦ f₁ x - f₂ x) :=
  @Measurable.of_eval_matrix m n ℝ _ α mα _ fun _ _ ↦ h₁.eval_matrix.sub h₂.eval_matrix

private lemma measurable_matrix_const_smul {α : Type*} {mα : MeasurableSpace α}
    (c : ℝ) {f₁ : α → Matrix m n ℝ} (h₁ : Measurable[mα] f₁) :
    Measurable[mα] (fun x ↦ c • f₁ x) :=
  @Measurable.of_eval_matrix m n ℝ _ α mα _ fun _ _ ↦ measurable_const.mul h₁.eval_matrix

/-- For positive step size `0 < η t`, the Stiefel direction `O t ω` equals the scaled parameter
increment `(η t)⁻¹ • (W t ω - W (t + 1) ω)`. -/
theorem muon_O_eq_inv_eta_smul {W O : ℕ → Ω → Matrix m n ℝ} {η : ℕ → ℝ}
    (hη : ∀ t : ℕ, 0 < η t)
    (hW : ∀ (t : ℕ) (ω : Ω), W (t + 1) ω = W t ω - η t • O t ω)
    (t : ℕ) (ω : Ω) :
    O t ω = (η t)⁻¹ • (W t ω - W (t + 1) ω) := by
  have hsub : W t ω - W (t + 1) ω = η t • O t ω := by
    rw [hW t ω, sub_sub_cancel]
  rw [hsub, inv_smul_smul₀ (hη t).ne']

variable {Ξ : Type*} [Fintype m] [Fintype n] {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]

private lemma integrable_matrix_add {μ : Measure Ω} {f₁ f₂ : Ω → Matrix m n ℝ}
    (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ) :
    Integrable (fun ω ↦ f₁ ω + f₂ ω) μ :=
  Integrable.mono' (h₁.norm.add h₂.norm) (h₁.aestronglyMeasurable.add h₂.aestronglyMeasurable)
    (ae_of_all μ fun ω ↦ norm_add_le (f₁ ω) (f₂ ω))

/-- Automatic `ℱ t`-measurability of `O t` deduced from `0 < η t` and
`W (t + 1) = W t - η t • O t`. -/
theorem muon_measurable_O_filtration {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {p σ : ℝ}
    {b : ℕ → ℕ} {gradF : Matrix m n ℝ → Matrix m n ℝ} {g : Ξ → Matrix m n ℝ → Matrix m n ℝ}
    {W O : ℕ → Ω → Matrix m n ℝ} {ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ} {η : ℕ → ℝ}
    (hP : StochasticBatchProcess μ ℱ p σ b gradF g W ξ)
    (hη : ∀ t : ℕ, 0 < η t)
    (hW : ∀ (t : ℕ) (ω : Ω), W (t + 1) ω = W t ω - η t • O t ω) (t : ℕ) :
    Measurable[ℱ t] (O t) := by
  have heq : O t = fun ω ↦ (η t)⁻¹ • (W t ω - W (t + 1) ω) :=
    funext (muon_O_eq_inv_eta_smul hη hW t)
  rw [heq]
  have hWt : Measurable[ℱ t] (W t) :=
    (hP.measurable_W_past t).mono (pastSigma_le_filtration ℱ t) le_rfl
  exact measurable_matrix_const_smul (η t)⁻¹ (measurable_matrix_sub hWt (hP.W_succ_measurable t))

/-- Automatic strong measurability of `O t` on `(Ω, mΩ)`. -/
theorem muon_stronglyMeasurable_O {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {p σ : ℝ}
    {b : ℕ → ℕ} {gradF : Matrix m n ℝ → Matrix m n ℝ} {g : Ξ → Matrix m n ℝ → Matrix m n ℝ}
    {W O : ℕ → Ω → Matrix m n ℝ} {ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ} {η : ℕ → ℝ}
    (hP : StochasticBatchProcess μ ℱ p σ b gradF g W ξ)
    (hη : ∀ t : ℕ, 0 < η t)
    (hW : ∀ (t : ℕ) (ω : Ω), W (t + 1) ω = W t ω - η t • O t ω) (t : ℕ) :
    StronglyMeasurable (O t) :=
  stronglyMeasurable_of_measurable_matrix
    ((muon_measurable_O_filtration hP hη hW t).mono (ℱ.le t) le_rfl)

/-- Automatic `ℱ t`-measurability of the momentum iterate `M t` at every step `t`. -/
theorem muon_measurable_M_filtration {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {p σ : ℝ}
    {b : ℕ → ℕ} {gradF : Matrix m n ℝ → Matrix m n ℝ} {g : Ξ → Matrix m n ℝ → Matrix m n ℝ}
    {W M : ℕ → Ω → Matrix m n ℝ} {ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ}
    {M_neg1 : Matrix m n ℝ} {β : ℝ}
    (hP : StochasticBatchProcess μ ℱ p σ b gradF g W ξ)
    (hM : ∀ (t : ℕ) (ω : Ω),
      M t ω = β • (if t = 0 then M_neg1 else M (t - 1) ω) +
        (1 - β) • miniBatchGrad (b t) g (ξ t ω) (W t ω)) (t : ℕ) :
    Measurable[ℱ t] (M t) := by
  induction t with
  | zero =>
    have heq : M 0 = fun ω ↦ β • M_neg1 + (1 - β) • miniBatchGrad (b 0) g (ξ 0 ω) (W 0 ω) :=
      funext fun ω ↦ by simpa using hM 0 ω
    rw [heq]
    have hW0 : Measurable[ℱ 0] (W 0) :=
      (hP.measurable_W_past 0).mono (pastSigma_le_filtration ℱ 0) le_rfl
    have hG0 := hP.measurable_miniBatchGrad_of_measurable 0 (hP.measurable_xi 0) hW0
    exact measurable_matrix_add measurable_const (measurable_matrix_const_smul (1 - β) hG0)
  | succ t ih =>
    have heq : M (t + 1) = fun ω ↦
        β • M t ω + (1 - β) • miniBatchGrad (b (t + 1)) g (ξ (t + 1) ω) (W (t + 1) ω) :=
      funext fun ω ↦ by simpa using hM (t + 1) ω
    rw [heq]
    have hMt : Measurable[ℱ (t + 1)] (M t) := ih.mono (ℱ.mono (Nat.le_succ t)) le_rfl
    have hWt1 : Measurable[ℱ (t + 1)] (W (t + 1)) :=
      (hP.measurable_W_past (t + 1)).mono (pastSigma_le_filtration ℱ (t + 1)) le_rfl
    have hGt1 := hP.measurable_miniBatchGrad_of_measurable (t + 1) (hP.measurable_xi (t + 1)) hWt1
    exact measurable_matrix_add (measurable_matrix_const_smul β hMt)
      (measurable_matrix_const_smul (1 - β) hGt1)

/-- Automatic `pastSigma ℱ t`-measurability of the lagged momentum
`if t = 0 then M_neg1 else M (t - 1) ω` for every `t : ℕ`. -/
theorem muon_measurable_prevM_past {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {p σ : ℝ}
    {b : ℕ → ℕ} {gradF : Matrix m n ℝ → Matrix m n ℝ} {g : Ξ → Matrix m n ℝ → Matrix m n ℝ}
    {W M : ℕ → Ω → Matrix m n ℝ} {ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ}
    {M_neg1 : Matrix m n ℝ} {β : ℝ}
    (hP : StochasticBatchProcess μ ℱ p σ b gradF g W ξ)
    (hM : ∀ (t : ℕ) (ω : Ω),
      M t ω = β • (if t = 0 then M_neg1 else M (t - 1) ω) +
        (1 - β) • miniBatchGrad (b t) g (ξ t ω) (W t ω)) (t : ℕ) :
    Measurable[pastSigma ℱ t] (fun ω ↦ if t = 0 then M_neg1 else M (t - 1) ω) := by
  cases t with
  | zero => exact measurable_const
  | succ t => simpa [pastSigma_succ] using muon_measurable_M_filtration hP hM t

variable [DecidableEq n]

/-- Every Stiefel-projected direction matrix `O t ω` in Muon has Frobenius norm
`√(Fintype.card n)`. -/
theorem muon_norm_O_eq_sqrt {M O : ℕ → Ω → Matrix m n ℝ}
    (hO : ∀ (t : ℕ) (ω : Ω),
      O t ω ∈ NormedSpace.metricProjSet (Matrix.stiefelMatrixSet m n) (M t ω))
    (t : ℕ) (ω : Ω) :
    ‖O t ω‖ = Real.sqrt (Fintype.card n) :=
  norm_eq_sqrt_of_mem_stiefelMatrixSet (NormedSpace.metricProjSet_subset _ _ (hO t ω))

/-- Automatic `μ`-integrability of `O t` from `ℱ t`-measurability and constant Frobenius norm
`√(Fintype.card n)`. -/
theorem muon_integrable_O {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {p σ : ℝ}
    {b : ℕ → ℕ} {gradF : Matrix m n ℝ → Matrix m n ℝ} {g : Ξ → Matrix m n ℝ → Matrix m n ℝ}
    {W M O : ℕ → Ω → Matrix m n ℝ} {ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ} {η : ℕ → ℝ}
    (hP : StochasticBatchProcess μ ℱ p σ b gradF g W ξ)
    (hη : ∀ t : ℕ, 0 < η t)
    (hO : ∀ (t : ℕ) (ω : Ω),
      O t ω ∈ NormedSpace.metricProjSet (Matrix.stiefelMatrixSet m n) (M t ω))
    (hW : ∀ (t : ℕ) (ω : Ω), W (t + 1) ω = W t ω - η t • O t ω) (t : ℕ) :
    Integrable (O t) μ := by
  have _ : IsProbabilityMeasure μ := hP.isProb
  refine Integrable.mono' (integrable_const (Real.sqrt (Fintype.card n)))
    (muon_stronglyMeasurable_O hP hη hW t).aestronglyMeasurable (ae_of_all μ fun ω ↦ ?_)
  rw [muon_norm_O_eq_sqrt hO t ω]

/-- Deterministic Frobenius ball bound on Muon iterates:
`‖W t ω - W₀‖ ≤ √(Fintype.card n) * ∑ s ∈ Finset.range t, η s`. -/
theorem muon_norm_W_sub_le {W M O : ℕ → Ω → Matrix m n ℝ} {W₀ : Matrix m n ℝ} {η : ℕ → ℝ}
    (hW₀ : ∀ ω : Ω, W 0 ω = W₀)
    (hη : ∀ t : ℕ, 0 < η t)
    (hO : ∀ (t : ℕ) (ω : Ω),
      O t ω ∈ NormedSpace.metricProjSet (Matrix.stiefelMatrixSet m n) (M t ω))
    (hW : ∀ (t : ℕ) (ω : Ω), W (t + 1) ω = W t ω - η t • O t ω)
    (t : ℕ) (ω : Ω) :
    ‖W t ω - W₀‖ ≤ Real.sqrt (Fintype.card n) * ∑ s ∈ Finset.range t, η s := by
  induction t with
  | zero => simp [hW₀ ω]
  | succ t ih =>
    have hstep : W (t + 1) ω - W₀ = (W t ω - W₀) - η t • O t ω := by
      rw [hW t ω, sub_right_comm]
    calc ‖W (t + 1) ω - W₀‖
        = ‖(W t ω - W₀) - η t • O t ω‖ := by rw [hstep]
      _ ≤ ‖W t ω - W₀‖ + ‖η t • O t ω‖ := norm_sub_le _ _
      _ = ‖W t ω - W₀‖ + η t * Real.sqrt (Fintype.card n) := by
          rw [norm_smul, Real.norm_of_nonneg (hη t).le, muon_norm_O_eq_sqrt hO t ω]
      _ ≤ Real.sqrt (Fintype.card n) * (∑ s ∈ Finset.range t, η s) +
            Real.sqrt (Fintype.card n) * η t := by linarith
      _ = Real.sqrt (Fintype.card n) * ∑ s ∈ Finset.range (t + 1), η s := by
          rw [Finset.sum_range_succ, mul_add]

/-- Automatic `μ`-integrability of `ω ↦ ermGrad grad (W t ω)` at every step `t` of Muon. -/
theorem muon_integrable_ermGrad {N : ℕ} {ν : ℝ} {L : Fin N → ℝ}
    {f : Fin N → Matrix m n ℝ → ℝ} {grad : Fin N → Matrix m n ℝ → Matrix m n ℝ}
    {fStar : Fin N → ℝ} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {p σ : ℝ} {b : ℕ → ℕ}
    {g : Ξ → Matrix m n ℝ → Matrix m n ℝ} {W M O : ℕ → Ω → Matrix m n ℝ}
    {ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ} {η : ℕ → ℝ}
    (hA : HolderErmAssumption ν L f grad fStar)
    (hP : StochasticBatchProcess μ ℱ p σ b (ermGrad grad) g W ξ)
    (hη : ∀ t : ℕ, 0 < η t)
    (hO : ∀ (t : ℕ) (ω : Ω),
      O t ω ∈ NormedSpace.metricProjSet (Matrix.stiefelMatrixSet m n) (M t ω))
    (hW : ∀ (t : ℕ) (ω : Ω), W (t + 1) ω = W t ω - η t • O t ω) (t : ℕ) :
    Integrable (fun ω ↦ ermGrad grad (W t ω)) μ := by
  have _ : IsProbabilityMeasure μ := hP.isProb
  obtain ⟨W₀, hW₀⟩ := hP.W_zero_const
  let R : ℝ := Real.sqrt (Fintype.card n) * ∑ s ∈ Finset.range t, η s
  have hsm : StronglyMeasurable (fun ω ↦ ermGrad grad (W t ω)) :=
    stronglyMeasurable_of_measurable_matrix
      (hA.continuous_ermGrad.measurable.comp (hP.measurable_W t))
  refine Integrable.mono'
    (integrable_const (‖ermGrad grad W₀‖ + avgHolderConst L * R ^ ν))
    hsm.aestronglyMeasurable (ae_of_all μ fun ω ↦ ?_)
  have hdist : ‖W t ω - W₀‖ ≤ R := muon_norm_W_sub_le hW₀ hη hO hW t ω
  have hhold := (erm_hasHolderGradOn hA).norm_sub_le (Set.mem_univ W₀) (Set.mem_univ (W t ω))
  calc ‖ermGrad grad (W t ω)‖
      = ‖ermGrad grad W₀ + (ermGrad grad (W t ω) - ermGrad grad W₀)‖ := by abel_nf
    _ ≤ ‖ermGrad grad W₀‖ + ‖ermGrad grad (W t ω) - ermGrad grad W₀‖ := norm_add_le _ _
    _ ≤ ‖ermGrad grad W₀‖ + avgHolderConst L * ‖W t ω - W₀‖ ^ ν := by linarith
    _ ≤ ‖ermGrad grad W₀‖ + avgHolderConst L * R ^ ν := by
        gcongr
        · exact hA.avgHolderConst_pos.le
        · exact hA.nu_pos.le

/-- Automatic `μ`-integrability of `ω ↦ erm f (W t ω)` at every step `t` of Muon. -/
theorem muon_integrable_erm {N : ℕ} {ν : ℝ} {L : Fin N → ℝ}
    {f : Fin N → Matrix m n ℝ → ℝ} {grad : Fin N → Matrix m n ℝ → Matrix m n ℝ}
    {fStar : Fin N → ℝ} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {p σ : ℝ} {b : ℕ → ℕ}
    {g : Ξ → Matrix m n ℝ → Matrix m n ℝ} {W M O : ℕ → Ω → Matrix m n ℝ}
    {ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ} {η : ℕ → ℝ}
    (hA : HolderErmAssumption ν L f grad fStar)
    (hP : StochasticBatchProcess μ ℱ p σ b (ermGrad grad) g W ξ)
    (hη : ∀ t : ℕ, 0 < η t)
    (hO : ∀ (t : ℕ) (ω : Ω),
      O t ω ∈ NormedSpace.metricProjSet (Matrix.stiefelMatrixSet m n) (M t ω))
    (hW : ∀ (t : ℕ) (ω : Ω), W (t + 1) ω = W t ω - η t • O t ω) (t : ℕ) :
    Integrable (fun ω ↦ erm f (W t ω)) μ := by
  have _ : IsProbabilityMeasure μ := hP.isProb
  obtain ⟨W₀, hW₀⟩ := hP.W_zero_const
  let R : ℝ := Real.sqrt (Fintype.card n) * ∑ s ∈ Finset.range t, η s
  let B_up : ℝ := erm f W₀ + ‖ermGrad grad W₀‖ * R +
    (avgHolderConst L / (1 + ν)) * R ^ (1 + ν)
  have hsm : StronglyMeasurable (fun ω ↦ erm f (W t ω)) :=
    (hA.continuous_erm.measurable.comp (hP.measurable_W t)).stronglyMeasurable
  refine Integrable.mono'
    (integrable_const (max |avgLowerBound fStar| |B_up|))
    hsm.aestronglyMeasurable (ae_of_all μ fun ω ↦ ?_)
  have hlow : avgLowerBound fStar ≤ erm f (W t ω) := hA.avgLowerBound_le (W t ω)
  have hdist : ‖W t ω - W₀‖ ≤ R := muon_norm_W_sub_le hW₀ hη hO hW t ω
  have hdesc := erm_descent_ineq hA (W t ω) W₀
  have hcs : ⟪ermGrad grad W₀, W t ω - W₀⟫_ℝ ≤ ‖ermGrad grad W₀‖ * R :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hdist (norm_nonneg _))
  have hcurv : (avgHolderConst L / (1 + ν)) * ‖W t ω - W₀‖ ^ (1 + ν) ≤
      (avgHolderConst L / (1 + ν)) * R ^ (1 + ν) := by
    have h1ν : 0 ≤ 1 + ν := by linarith [hA.nu_pos]
    have hc : 0 ≤ avgHolderConst L / (1 + ν) :=
      div_nonneg hA.avgHolderConst_pos.le h1ν
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hdist h1ν) hc
  have hup : erm f (W t ω) ≤ B_up := by dsimp only [B_up]; linarith
  rw [Real.norm_eq_abs, abs_le]
  refine ⟨?_, ?_⟩
  · linarith [neg_abs_le (avgLowerBound fStar), le_max_left |avgLowerBound fStar| |B_up|]
  · linarith [le_abs_self B_up, le_max_right |avgLowerBound fStar| |B_up|]

/-- Automatic `μ`-integrability of the momentum iterate `M t` at every step `t` of Muon. -/
theorem muon_integrable_M {N : ℕ} {ν : ℝ} {L : Fin N → ℝ}
    {f : Fin N → Matrix m n ℝ → ℝ} {grad : Fin N → Matrix m n ℝ → Matrix m n ℝ}
    {fStar : Fin N → ℝ} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {p σ : ℝ} {b : ℕ → ℕ}
    {g : Ξ → Matrix m n ℝ → Matrix m n ℝ} {W M O : ℕ → Ω → Matrix m n ℝ}
    {ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ} {M_neg1 : Matrix m n ℝ} {β : ℝ} {η : ℕ → ℝ}
    (hA : HolderErmAssumption ν L f grad fStar)
    (hP : StochasticBatchProcess μ ℱ p σ b (ermGrad grad) g W ξ)
    (hη : ∀ t : ℕ, 0 < η t)
    (hM : ∀ (t : ℕ) (ω : Ω),
      M t ω = β • (if t = 0 then M_neg1 else M (t - 1) ω) +
        (1 - β) • miniBatchGrad (b t) g (ξ t ω) (W t ω))
    (hO : ∀ (t : ℕ) (ω : Ω),
      O t ω ∈ NormedSpace.metricProjSet (Matrix.stiefelMatrixSet m n) (M t ω))
    (hW : ∀ (t : ℕ) (ω : Ω), W (t + 1) ω = W t ω - η t • O t ω) (t : ℕ) :
    Integrable (M t) μ := by
  have _ : IsProbabilityMeasure μ := hP.isProb
  have hint_G : ∀ s : ℕ, Integrable (fun ω ↦ miniBatchGrad (b s) g (ξ s ω) (W s ω)) μ := fun s ↦ by
    have heq : (fun ω ↦ miniBatchGrad (b s) g (ξ s ω) (W s ω)) =
        fun ω ↦ (miniBatchGrad (b s) g (ξ s ω) (W s ω) - ermGrad grad (W s ω)) +
          ermGrad grad (W s ω) :=
      funext fun ω ↦ (sub_add_cancel _ _).symm
    rw [heq]
    exact integrable_matrix_add (hP.integrable_miniBatchGrad_sub s)
      (muon_integrable_ermGrad hA hP hη hO hW s)
  induction t with
  | zero =>
    have heq : M 0 = fun ω ↦ β • M_neg1 + (1 - β) • miniBatchGrad (b 0) g (ξ 0 ω) (W 0 ω) :=
      funext fun ω ↦ by simpa using hM 0 ω
    rw [heq]
    exact integrable_matrix_add (integrable_const (β • M_neg1)) ((hint_G 0).smul (1 - β))
  | succ t ih =>
    have heq : M (t + 1) = fun ω ↦
        β • M t ω + (1 - β) • miniBatchGrad (b (t + 1)) g (ξ (t + 1) ω) (W (t + 1) ω) :=
      funext fun ω ↦ by simpa using hM (t + 1) ω
    rw [heq]
    exact integrable_matrix_add (ih.smul β) ((hint_G (t + 1)).smul (1 - β))

end IterateMeasurability

end Papers.arxiv_2603_15059

end
