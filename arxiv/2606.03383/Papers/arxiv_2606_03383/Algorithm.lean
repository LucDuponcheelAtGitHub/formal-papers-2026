module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcel Kaiser, Tobias Sutter, "A Recursive
   Domain- and Objective-Adaptive Frank-Wolfe Algorithm", arXiv:2606.03383 (v2),
   https://arxiv.org/abs/2606.03383. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_03383.MeasurableSelection
public import Papers.arxiv_2606_03383.Assumptions

/-!
# Recursive Adaptive Frank-Wolfe Algorithms and Event Measurability (Sections 1–2)

Formalizes Algorithm 1 (`ALG:onlineAdaptiveFrankWolfeAlgorithm`), event measurability and
probability bounds for $N^+$, $N$, $N_0^+$, $N_0$, and inner/outer domain containment
(`EQ:eventN`, `EQ:eventN0`, `EQ:eventNUpdated`, `EQ:exteriorMeasurable`,
`REM:weakerAssumptionKnownObjective`, `REM:setAdaptation`), the measurable subproblem selector
(`LEM:subproblemSelector`), and Algorithm 2 (`ALG:onlineAdaptiveStochasticFrankWolfeAlgorithm`)
together with its known-objective counterpart from Kaiser–Sutter (`arXiv:2606.03383`).
-/

public section

noncomputable section

namespace Papers.arxiv_2606_03383

open MeasureTheory Set TopologicalSpace Filter
open scoped Topology Pointwise RealInnerProductSpace ENNReal

section Alg1Deterministic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Deterministic trajectory specification for Algorithm 1
(`ALG:onlineAdaptiveFrankWolfeAlgorithm`). -/
def IsAlg1Trajectory (Dseq : ℕ → ConvexBody H) (domFseq : ℕ → Set H)
    (gradFseq : ℕ → H → H) (x0 : H) (x s : ℕ → H) : Prop :=
  x 0 = x0 ∧
  ∀ n : ℕ,
    (x n ∈ domFseq (n + 1) →
      s (n + 1) ∈ Dseq (n + 1) ∧
      (∀ y ∈ Dseq (n + 1),
        ⟪s (n + 1), gradFseq (n + 1) (x n)⟫ ≤ ⟪y, gradFseq (n + 1) (x n)⟫) ∧
      x (n + 1) = x n + fwStepSize n • (s (n + 1) - x n)) ∧
    (x n ∉ domFseq (n + 1) → x (n + 1) = x n)

/-- Equivalence characterization of `IsAlg1Trajectory`. -/
@[simp]
theorem isAlg1Trajectory_iff {Dseq : ℕ → ConvexBody H} {domFseq : ℕ → Set H}
    {gradFseq : ℕ → H → H} {x0 : H} {x s : ℕ → H} :
    IsAlg1Trajectory Dseq domFseq gradFseq x0 x s ↔
      x 0 = x0 ∧
      ∀ n : ℕ,
        (x n ∈ domFseq (n + 1) →
          s (n + 1) ∈ Dseq (n + 1) ∧
          (∀ y ∈ Dseq (n + 1),
            ⟪s (n + 1), gradFseq (n + 1) (x n)⟫ ≤ ⟪y, gradFseq (n + 1) (x n)⟫) ∧
          x (n + 1) = x n + fwStepSize n • (s (n + 1) - x n)) ∧
        (x n ∉ domFseq (n + 1) → x (n + 1) = x n) := by
  rfl

private theorem exists_lmo_min (D : ConvexBody H) (g : H) :
    ∃ s ∈ D, ∀ y ∈ D, ⟪s, g⟫ ≤ ⟪y, g⟫ := by
  have hcont : ContinuousOn (fun y : H ↦ ⟪y, g⟫) (D : Set H) :=
    (continuous_id.inner continuous_const).continuousOn
  obtain ⟨s, hs, hmin⟩ := D.isCompact.exists_isMinOn D.nonempty hcont
  exact ⟨s, hs, fun y hy ↦ hmin hy⟩

/-- Every sequence of compact convex domains, objective domains, gradients, and initial point
admits a trajectory of Algorithm 1 (`ALG:onlineAdaptiveFrankWolfeAlgorithm`). -/
theorem exists_alg1Trajectory (Dseq : ℕ → ConvexBody H) (domFseq : ℕ → Set H)
    (gradFseq : ℕ → H → H) (x0 : H) :
    ∃ x s : ℕ → H, IsAlg1Trajectory Dseq domFseq gradFseq x0 x s := by
  classical
  let pickS : ℕ → H → H := fun n xn ↦ (exists_lmo_min (Dseq (n + 1)) (gradFseq (n + 1) xn)).choose
  let x : ℕ → H := Nat.rec x0 fun n xn ↦
    if xn ∈ domFseq (n + 1) then xn + fwStepSize n • (pickS n xn - xn) else xn
  let s : ℕ → H := fun k ↦ match k with
    | 0 => x0
    | n + 1 => pickS n (x n)
  refine ⟨x, s, rfl, fun n ↦ ⟨fun hmem ↦ ?_, fun hnmem ↦ ?_⟩⟩
  · have hspec := (exists_lmo_min (Dseq (n + 1)) (gradFseq (n + 1) (x n))).choose_spec
    refine ⟨hspec.1, hspec.2, ?_⟩
    change (if x n ∈ domFseq (n + 1) then x n + fwStepSize n • (pickS n (x n) - x n) else x n) =
      x n + fwStepSize n • (pickS n (x n) - x n)
    simp only [hmem, ↓reduceIte]
  · change (if x n ∈ domFseq (n + 1) then x n + fwStepSize n • (pickS n (x n) - x n) else x n) =
      x n
    simp only [hnmem, ↓reduceIte]

end Alg1Deterministic

section EventMeasurability

variable {Ω H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Constant-set correspondences are weakly measurable. -/
theorem isWeaklyMeasurable_const {S X : Type*} [MeasurableSpace S] [TopologicalSpace X]
    (K : Set X) : IsWeaklyMeasurable (fun _ : S ↦ K) := by
  rw [isWeaklyMeasurable_iff]; intro U _
  by_cases hne : (K ∩ U).Nonempty
  · convert MeasurableSet.univ; ext; simp [hne]
  · convert MeasurableSet.empty; ext; simp [hne]

/-- For a fixed convex body $D$, the set $\{K \in \mathscr{D} \mid D \subseteq K\}$ is closed in
`ConvexBody H` under the Hausdorff metric. -/
theorem isClosed_setOf_superset_convexBody (D : ConvexBody H) :
    IsClosed {K : ConvexBody H | (D : Set H) ⊆ (K : Set H)} := by
  rw [← isSeqClosed_iff_isClosed]; intro Kseq K hsub hlim x hxD
  rw [K.isCompact.isClosed.mem_iff_infDist_zero K.nonempty]
  refine le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds
    (tendsto_iff_dist_tendsto_zero.mp hlim) fun m ↦ ?_) Metric.infDist_nonneg
  simpa [hausdorffDist_convexBody_eq_dist] using
    Metric.infDist_le_hausdorffDist_of_mem (hsub m hxD) ConvexBody.hausdorffEDist_ne_top

section MeasurableEvents

variable [MeasurableSpace Ω]

/-- Domain inclusion $D \subseteq E$ extracted from `AssumpUnifDomainExt`. -/
theorem AssumpUnifDomainExt.D_subset_E {P : Measure Ω} {Dproc : ℕ → Ω → ConvexBody H}
    {D E : ConvexBody H} {domF : Set H} {ε : ℝ}
    (hExt : AssumpUnifDomainExt P Dproc D E domF ε) : (D : Set H) ⊆ (E : Set H) :=
  (assumpUnifDomainExt_iff.mp hExt).2.1

/-- Domain inclusion $E \subseteq \mathrm{dom}(f)$ extracted from `AssumpUnifDomainExt`. -/
theorem AssumpUnifDomainExt.E_subset_domF {P : Measure Ω} {Dproc : ℕ → Ω → ConvexBody H}
    {D E : ConvexBody H} {domF : Set H} {ε : ℝ}
    (hExt : AssumpUnifDomainExt P Dproc D E domF ε) : (E : Set H) ⊆ domF :=
  (assumpUnifDomainExt_iff.mp hExt).2.2.1

private lemma measure_inter_eq_of_ae {P : Measure Ω} {A B : Set Ω}
    (hB : ∀ᵐ ω ∂P, ω ∈ B) : P (A ∩ B) = P A := by
  classical
  refine le_antisymm (measure_mono Set.inter_subset_left) ?_
  have hsub : A ⊆ A ∩ B ∪ Bᶜ := fun ω hω ↦ if hb : ω ∈ B then Or.inl ⟨hω, hb⟩ else Or.inr hb
  have hBc : P Bᶜ = 0 := ae_iff.mp hB
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [hBc, add_zero]))

/-- If $\mathbf{X}_0 \in E$ almost surely, then $\mathbb{P}[N] = \mathbb{P}[N^+]$. -/
theorem prob_eventN_eq_prob_eventNPlus {P : Measure Ω}
    {Dproc : ℕ → Ω → ConvexBody H} {E : ConvexBody H} {X0 : Ω → H}
    (hX0_ae : ∀ᵐ ω ∂P, X0 ω ∈ (E : Set H)) :
    P (eventN Dproc E X0) = P (eventNPlus Dproc E) := by
  rw [eventN_def]
  exact measure_inter_eq_of_ae hX0_ae

/-- Under Assumption 2 (`ASS:uniformDomainExtension`) and $\mathbf{X}_0 \in E$ almost surely,
$\mathbb{P}[N] \ge 1 - \varepsilon$ (`\eqref{EQ:eventNUpdated}`). -/
theorem prob_eventN_ge {P : Measure Ω}
    {Dproc : ℕ → Ω → ConvexBody H} {D E : ConvexBody H} {domF : Set H} {ε : ℝ} {X0 : Ω → H}
    (hExt : AssumpUnifDomainExt P Dproc D E domF ε)
    (hX0_ae : ∀ᵐ ω ∂P, X0 ω ∈ (E : Set H)) :
    ENNReal.ofReal (1 - ε) ≤ P (eventN Dproc E X0) := by
  rw [prob_eventN_eq_prob_eventNPlus hX0_ae]
  exact (assumpUnifDomainExt_iff.mp hExt).2.2.2

/-- If $\mathbf{X}_0 \in \mathbf{E}$ almost surely, then $\mathbb{P}[N_0] = \mathbb{P}[N_0^+]$. -/
theorem prob_eventN0_eq_prob_eventN0Plus {P : Measure Ω}
    {Dproc : ℕ → Ω → ConvexBody H} {D : ConvexBody H} {Eproc : Ω → ConvexBody H}
    {domF : Set H} {X0 : Ω → H} (hX0_ae : ∀ᵐ ω ∂P, X0 ω ∈ (Eproc ω : Set H)) :
    P (eventN0 Dproc D Eproc domF X0) = P (eventN0Plus Dproc D Eproc domF) := by
  rw [eventN0_def]
  exact measure_inter_eq_of_ae hX0_ae

/-- Under $\mathbb{P}[N_0^+] \ge 1 - \varepsilon_0$ and $\mathbf{X}_0 \in \mathbf{E}$ almost
surely, $\mathbb{P}[N_0] \ge 1 - \varepsilon_0$ (`REM:setAdaptation`). -/
theorem prob_eventN0_ge {P : Measure Ω}
    {Dproc : ℕ → Ω → ConvexBody H} {D : ConvexBody H} {Eproc : Ω → ConvexBody H}
    {domF : Set H} {ε₀ : ℝ} {X0 : Ω → H}
    (hN0Plus : ENNReal.ofReal (1 - ε₀) ≤ P (eventN0Plus Dproc D Eproc domF))
    (hX0_ae : ∀ᵐ ω ∂P, X0 ω ∈ (Eproc ω : Set H)) :
    ENNReal.ofReal (1 - ε₀) ≤ P (eventN0 Dproc D Eproc domF X0) := by
  rw [prob_eventN0_eq_prob_eventN0Plus hX0_ae]; exact hN0Plus

variable [MeasurableSpace (ConvexBody H)] [BorelSpace (ConvexBody H)]

/-- Measurability of the outer domain containment event
$\{D \subseteq \bigcap_{n \ge 1} \mathbf{D}_n\}$ (`\eqref{EQ:exteriorMeasurable}`). -/
theorem measurableSet_eventOuterContainment
    {Dproc : ℕ → Ω → ConvexBody H} (hD : ∀ n, Measurable (Dproc (n + 1))) (D : ConvexBody H) :
    MeasurableSet (eventOuterContainment Dproc D) := by
  rw [eventOuterContainment_def]
  exact MeasurableSet.iInter fun n ↦ (hD n) (isClosed_setOf_superset_convexBody D).measurableSet

/-- Measurability of $N^+ = \{\bigcup_{n \in \mathbb{N}} \mathbf{D}_n \subseteq E\}$
(`\eqref{EQ:eventN}`). -/
theorem measurableSet_eventNPlus [SeparableSpace H]
    {Dproc : ℕ → Ω → ConvexBody H} (hD : ∀ n, Measurable (Dproc (n + 1))) (E : ConvexBody H) :
    MeasurableSet (eventNPlus Dproc E) := by
  rw [eventNPlus_def]
  exact MeasurableSet.iInter fun n ↦
    measurableSet_subset_of_isClosed
      ((measurable_convexBody_iff_isWeaklyMeasurable (Dproc (n + 1))).mp (hD n))
      E.isCompact.isClosed

/-- Measurability of the inner domain containment event
$I = \{\bigcup_{n \ge 1} \mathbf{D}_n \subseteq D\}$ (Assumption 6). -/
theorem measurableSet_eventInnerContainment [SeparableSpace H]
    {Dproc : ℕ → Ω → ConvexBody H} (hD : ∀ n, Measurable (Dproc (n + 1))) (D : ConvexBody H) :
    MeasurableSet (eventInnerContainment Dproc D) := by
  rw [eventInnerContainment_eq_eventNPlus]
  exact measurableSet_eventNPlus hD D

/-- Measurability of $N = N^+ \cap \{\mathbf{X}_0 \in E\}$ (`\eqref{EQ:eventNUpdated}`). -/
theorem measurableSet_eventN [SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
    {Dproc : ℕ → Ω → ConvexBody H} (hD : ∀ n, Measurable (Dproc (n + 1)))
    (E : ConvexBody H) {X0 : Ω → H} (hX0 : Measurable X0) :
    MeasurableSet (eventN Dproc E X0) := by
  rw [eventN_def]
  exact (measurableSet_eventNPlus hD E).inter (hX0 E.isCompact.isClosed.measurableSet)

/-- Measurability of $N_0^+ = \{\bigcup_{n \ge 1} \mathbf{D}_n \cup D \subseteq \mathbf{E}
\subseteq \mathrm{dom}(f)\}$ over a complete $s$-finite measure space (`\eqref{EQ:eventN0}`,
`REM:weakerAssumptionKnownObjective`). -/
theorem measurableSet_eventN0Plus (P : Measure Ω) [SFinite P] [P.IsComplete]
    [CompleteSpace H] [SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
    {Dproc : ℕ → Ω → ConvexBody H} (hD : ∀ n, Measurable (Dproc (n + 1)))
    (D : ConvexBody H) {Eproc : Ω → ConvexBody H} (hE : Measurable Eproc)
    {domF : Set H} (hdom : IsClosed domF) :
    MeasurableSet (eventN0Plus Dproc D Eproc domF) := by
  rw [eventN0Plus_def]
  have hEw := (measurable_convexBody_iff_isWeaklyMeasurable Eproc).mp hE
  refine ((MeasurableSet.iInter fun n ↦ measurableSet_corresp_subset_of_isComplete P
    ((measurable_convexBody_iff_isWeaklyMeasurable (Dproc (n + 1))).mp (hD n))
    (fun ω ↦ (Dproc (n + 1) ω).isCompact.isClosed) hEw (fun ω ↦ (Eproc ω).isCompact.isClosed)).inter
    (hE (isClosed_setOf_superset_convexBody D).measurableSet)).inter
    (measurableSet_subset_of_isClosed hEw hdom)

/-- Measurability of $N_0 = N_0^+ \cap \{\mathbf{X}_0 \in \mathbf{E}\}$ over a complete
$s$-finite measure space (`REM:setAdaptation`). -/
theorem measurableSet_eventN0 (P : Measure Ω) [SFinite P] [P.IsComplete]
    [CompleteSpace H] [SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
    {Dproc : ℕ → Ω → ConvexBody H} (hD : ∀ n, Measurable (Dproc (n + 1)))
    (D : ConvexBody H) {Eproc : Ω → ConvexBody H} (hE : Measurable Eproc)
    {domF : Set H} (hdom : IsClosed domF) {X0 : Ω → H} (hX0 : Measurable X0) :
    MeasurableSet (eventN0 Dproc D Eproc domF X0) := by
  rw [eventN0_def]
  exact (measurableSet_eventN0Plus P hD D hE hdom).inter
    (measurableSet_mem_corresp hX0
      ((measurable_convexBody_iff_isWeaklyMeasurable Eproc).mp hE)
      (fun ω ↦ (Eproc ω).isCompact.isClosed))

omit [MeasurableSpace (ConvexBody H)] [BorelSpace (ConvexBody H)] in
private lemma isBounded_biUnion_finset_convexBody (F : Finset ℕ) (K : ℕ → ConvexBody H) :
    Bornology.IsBounded (⋃ n ∈ F, (K n : Set H)) := by
  classical
  refine Finset.induction_on F (by simp) fun a s _ ih ↦ ?_
  simpa [Set.biUnion_insert] using (K a).isCompact.isBounded.union ih

/-- `REM:weakerAssumptionKnownObjective` (`EQ:guaranteedExistance`, Appendix B.1): in a
finite-dimensional real Hilbert space $H$, under Assumption 1 (`ASS:hausdorffConvergence`),
there exists a measurable random convex body $\mathbf{E} : \Omega \to \mathscr{D}$ containing
$\bigcup_{n \ge 1} \mathbf{D}_n \cup D$ with probability at least $1 - \beta_1$. -/
theorem exists_randomExtensionDomain {P : Measure Ω} [FiniteDimensional ℝ H]
    {Dproc : ℕ → Ω → ConvexBody H} (hD : ∀ n, Measurable (Dproc (n + 1))) (D : ConvexBody H)
    {β₁ η₁ : ℝ} (hAssump : AssumpHausdorffConv P Dproc D β₁ η₁) :
    ∃ Eproc : Ω → ConvexBody H, Measurable Eproc ∧
      ENNReal.ofReal (1 - β₁) ≤
        P {ω : Ω | (⋃ n : ℕ, (Dproc (n + 1) ω : Set H)) ∪ (D : Set H) ⊆ (Eproc ω : Set H)} := by
  classical
  have hAssump' := assumpHausdorffConv_iff.mp hAssump
  let φ : Ω → Set H := fun ω ↦ (⋃ n : ℕ, (Dproc (n + 1) ω : Set H)) ∪ (D : Set H)
  have hφ_meas : IsWeaklyMeasurable φ := by
    have hφ_eq : φ = fun ω ↦ ⋃ k : ℕ,
        match k with | 0 => (D : Set H) | n + 1 => (Dproc (n + 1) ω : Set H) := funext fun ω ↦ by
      ext x; simp only [φ, Set.mem_union, Set.mem_iUnion]
      exact ⟨fun h ↦ h.elim (fun ⟨n, hx⟩ ↦ ⟨n + 1, hx⟩) (fun hx ↦ ⟨0, hx⟩),
        fun ⟨k, hx⟩ ↦ match k with | 0 => Or.inr hx | n + 1 => Or.inl ⟨n, hx⟩⟩
    rw [hφ_eq]; exact isWeaklyMeasurable_iUnion fun k ↦ match k with
      | 0 => isWeaklyMeasurable_const (D : Set H)
      | n + 1 => (measurable_convexBody_iff_isWeaklyMeasurable (Dproc (n + 1))).mp (hD n)
  let B : Set Ω := {ω : Ω | Bornology.IsBounded (φ ω)}
  have hB_meas : MeasurableSet B := by
    have hB_eq : B = ⋃ R : ℕ, {ω : Ω | φ ω ⊆ Metric.closedBall (0 : H) R} := by
      ext ω; simp only [B, Set.mem_ofPred_eq, Set.mem_iUnion]
      refine ⟨fun hbdd ↦ ?_, fun ⟨R, hsub⟩ ↦ Metric.isBounded_closedBall.subset hsub⟩
      obtain ⟨M, _, hM⟩ := hbdd.exists_pos_norm_le
      exact ⟨⌈M⌉₊, fun x hx ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]; exact (hM x hx).trans (Nat.le_ceil M)⟩
    rw [hB_eq]; exact MeasurableSet.iUnion fun R ↦
      measurableSet_subset_of_isClosed hφ_meas Metric.isClosed_closedBall
  have hconv_comp : ∀ ω ∈ B, IsCompact (closure (convexHull ℝ (φ ω))) := fun ω hω ↦ by
    obtain ⟨M, _, hM⟩ := hω.exists_pos_norm_le
    refine Metric.isCompact_of_isClosed_isBounded isClosed_closure
      (Metric.isBounded_closedBall.subset (closure_minimal (convexHull_min (fun x hx ↦ ?_)
        (convex_closedBall (0 : H) M)) Metric.isClosed_closedBall))
    rw [Metric.mem_closedBall, dist_zero_right]; exact hM x hx
  have hconv_ne : ∀ ω, (closure (convexHull ℝ (φ ω))).Nonempty := fun ω ↦
    let ⟨d, hd⟩ := D.nonempty; ⟨d, subset_closure (subset_convexHull ℝ (φ ω) (Or.inr hd))⟩
  let Eproc : Ω → ConvexBody H := fun ω ↦
    if hω : ω ∈ B then
      ⟨closure (convexHull ℝ (φ ω)), (convex_convexHull ℝ (φ ω)).closure,
        hconv_comp ω hω, hconv_ne ω⟩
    else ConvexBody.singleton (0 : H)
  have hE_meas : Measurable Eproc := by
    have hE_coe : (fun ω ↦ (Eproc ω : Set H)) =
        (fun ω ↦ if ω ∈ B then closure (convexHull ℝ (φ ω)) else ({0} : Set H)) := funext fun ω ↦ by
      by_cases hω : ω ∈ B
      · simp only [Eproc, hω, ↓reduceDIte, ↓reduceIte]; rfl
      · simp only [Eproc, hω, ↓reduceDIte, ↓reduceIte, ConvexBody.coe_singleton]
    rw [measurable_convexBody_iff_isWeaklyMeasurable, hE_coe]
    exact isWeaklyMeasurable_ite_const
      (isWeaklyMeasurable_closure_iff.mpr (isWeaklyMeasurable_convexHull hφ_meas)) hB_meas {0}
  have hA_sub_B : {ω : Ω |
      Filter.limsup (fun n : ℕ ↦ ENNReal.ofReal (dist (Dproc (n + 1) ω) D)) atTop ≤
        ENNReal.ofReal η₁} ⊆ B := fun ω hω ↦ by
    have hη_pos : 0 < η₁ + 1 := by linarith [hAssump'.2.1]
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Filter.eventually_lt_of_limsup_lt
      (lt_of_le_of_lt hω ((ENNReal.ofReal_lt_ofReal_iff hη_pos).mpr (by linarith))))
    obtain ⟨M₀, _, hM₀⟩ := D.isCompact.isBounded.exists_pos_norm_le
    have htail : ∀ n ≥ N, (Dproc (n + 1) ω : Set H) ⊆
        Metric.closedBall (0 : H) (M₀ + (η₁ + 1)) := fun n hn x hx ↦ by
      have hd_lt : dist (Dproc (n + 1) ω) D < η₁ + 1 :=
        (ENNReal.ofReal_lt_ofReal_iff hη_pos).mp (hN n hn)
      obtain ⟨y, hyD, hxy⟩ := D.isCompact.exists_infDist_eq_dist D.nonempty x
      have hxy_le : dist x y ≤ dist (Dproc (n + 1) ω) D := by
        rw [← hxy, ← hausdorffDist_convexBody_eq_dist]
        exact Metric.infDist_le_hausdorffDist_of_mem hx ConvexBody.hausdorffEDist_ne_top
      rw [Metric.mem_closedBall, dist_zero_right]
      have htri : ‖x‖ ≤ dist x y + ‖y‖ := by
        simpa [dist_eq_norm] using norm_add_le (x - y) y
      linarith [hM₀ y hyD]
    have hφ_sub : φ ω ⊆ (D : Set H) ∪ (⋃ n ∈ Finset.range N, (Dproc (n + 1) ω : Set H)) ∪
        Metric.closedBall (0 : H) (M₀ + (η₁ + 1)) := fun x hx ↦ by
      simp only [φ, Set.mem_union, Set.mem_iUnion] at hx
      rcases hx with ⟨n, hxn⟩ | hxD
      · by_cases hn : n < N
        · exact Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr hn, hxn⟩))
        · exact Or.inr (htail n (not_lt.mp hn) hxn)
      · exact Or.inl (Or.inl hxD)
    exact ((D.isCompact.isBounded.union
      (isBounded_biUnion_finset_convexBody (Finset.range N) (fun n ↦ Dproc (n + 1) ω))).union
      Metric.isBounded_closedBall).subset hφ_sub
  have hB_sub : B ⊆ {ω : Ω | φ ω ⊆ (Eproc ω : Set H)} := fun ω hω ↦ by
    have hcoe : (Eproc ω : Set H) = closure (convexHull ℝ (φ ω)) := by
      simp only [Eproc, hω, ↓reduceDIte]; rfl
    change φ ω ⊆ (Eproc ω : Set H)
    rw [hcoe]; exact (subset_convexHull ℝ (φ ω)).trans subset_closure
  exact ⟨Eproc, hE_meas, hAssump'.2.2.trans (measure_mono (hA_sub_B.trans hB_sub))⟩

end MeasurableEvents

end EventMeasurability

section SubproblemSelectorAndAlg2

variable {Ω H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma add_smul_sub_eq_convexComb (x s : H) (t : ℝ) :
    x + t • (s - x) = (1 - t) • x + t • s := by
  rw [smul_sub, sub_smul, one_smul]; abel

/-- Argmin correspondence $\omega \mapsto \arg\min_{x \in \varphi(\omega)} g(\omega, x)$. -/
def argminCorrespondence {S X : Type*} (φ : S → Set X) (g : S → X → ℝ) (s : S) : Set X :=
  {x : X | x ∈ φ s ∧ IsMinOn (g s) (φ s) x}

/-- Definitional unfolding of `argminCorrespondence`. -/
theorem argminCorrespondence_def {S X : Type*} (φ : S → Set X) (g : S → X → ℝ) (s : S) :
    argminCorrespondence φ g s = {x : X | x ∈ φ s ∧ IsMinOn (g s) (φ s) x} := by
  rfl

/-- Membership characterization for `argminCorrespondence`. -/
@[simp]
theorem mem_argminCorrespondence_iff {S X : Type*} {φ : S → Set X} {g : S → X → ℝ}
    {s : S} {x : X} :
    x ∈ argminCorrespondence φ g s ↔ x ∈ φ s ∧ IsMinOn (g s) (φ s) x := by
  rfl

/-- `argminCorrespondence` of $g$ coincides with `argmaxCorrespondence` of $-g$. -/
theorem argminCorrespondence_eq_argmaxCorrespondence_neg {S X : Type*}
    (φ : S → Set X) (g : S → X → ℝ) :
    argminCorrespondence φ g = argmaxCorrespondence φ (fun s x ↦ -g s x) := by
  funext s; ext x
  simp only [mem_argminCorrespondence_iff, mem_argmaxCorrespondence_iff,
    isMinOn_iff, isMaxOn_iff, neg_le_neg_iff]

/-- Linear minimization subproblem objective
$\mathbf{1}_A(\omega) \langle s \mid \nabla \mathbf{F}_n(\omega)(\mathbf{Y}(\omega)) \rangle$
from `LEM:subproblemSelector`. -/
def subproblemObj (E : ConvexBody H) (Fn : Ω → C1Convex E) (A : Set Ω) (Y : Ω → H)
    (ω : Ω) (s : H) : ℝ := by
  classical
  exact if h : ω ∈ A ∧ Y ω ∈ E then ⟪s, (Fn ω).grad ⟨Y ω, h.2⟩⟫ else 0

/-- Evaluation of `subproblemObj` when $\omega \in A$ and $\mathbf{Y}(\omega) \in E$. -/
@[simp]
theorem subproblemObj_of_mem {E : ConvexBody H} {Fn : Ω → C1Convex E} {A : Set Ω} {Y : Ω → H}
    {ω : Ω} (hA : ω ∈ A) (hYE : Y ω ∈ E) (s : H) :
    subproblemObj E Fn A Y ω s = ⟪s, (Fn ω).grad ⟨Y ω, hYE⟩⟫ := by
  classical
  simp [subproblemObj, hA, hYE]

/-- Evaluation of `subproblemObj` when $\omega \notin A$. -/
@[simp]
theorem subproblemObj_of_notMem {E : ConvexBody H} {Fn : Ω → C1Convex E} {A : Set Ω} {Y : Ω → H}
    {ω : Ω} (hA : ω ∉ A) (s : H) :
    subproblemObj E Fn A Y ω s = 0 := by
  classical
  simp [subproblemObj, hA]

/-- Linear minimization subproblem objective $\mathbf{1}_A(\omega) \langle s \mid \nabla f(
\mathbf{Y}(\omega)) \rangle$ for the known-objective setting (`REM:setAdaptation`). -/
def knownObjSubproblemObj (gradF : H → H) (A : Set Ω) (Y : Ω → H) (ω : Ω) (s : H) : ℝ := by
  classical
  exact if ω ∈ A then ⟪s, gradF (Y ω)⟫ else 0

/-- Evaluation of `knownObjSubproblemObj` when $\omega \in A$. -/
@[simp]
theorem knownObjSubproblemObj_of_mem {gradF : H → H} {A : Set Ω} {Y : Ω → H}
    {ω : Ω} (hA : ω ∈ A) (s : H) :
    knownObjSubproblemObj gradF A Y ω s = ⟪s, gradF (Y ω)⟫ := by
  classical
  simp [knownObjSubproblemObj, hA]

/-- Evaluation of `knownObjSubproblemObj` when $\omega \notin A$. -/
@[simp]
theorem knownObjSubproblemObj_of_notMem {gradF : H → H} {A : Set Ω} {Y : Ω → H}
    {ω : Ω} (hA : ω ∉ A) (s : H) :
    knownObjSubproblemObj gradF A Y ω s = 0 := by
  classical
  simp [knownObjSubproblemObj, hA]

section Selectors

variable [MeasurableSpace Ω] [CompleteSpace H] [SeparableSpace H]
  [MeasurableSpace H] [BorelSpace H]
  [MeasurableSpace (ConvexBody H)] [BorelSpace (ConvexBody H)]

private theorem linearSubproblemSelector {Dn : Ω → ConvexBody H} {v : Ω → H}
    (hDn : Measurable Dn) (hv : Measurable v) :
    (∀ ω, (argminCorrespondence (fun ω ↦ (Dn ω : Set H)) (fun ω s ↦ ⟪s, v ω⟫) ω).Nonempty ∧
      IsCompact (argminCorrespondence (fun ω ↦ (Dn ω : Set H)) (fun ω s ↦ ⟪s, v ω⟫) ω)) ∧
    IsClosedMeasurable (argminCorrespondence (fun ω ↦ (Dn ω : Set H)) (fun ω s ↦ ⟪s, v ω⟫)) ∧
    ∃ σ : Ω → H, Measurable σ ∧
      ∀ ω, σ ω ∈ argminCorrespondence (fun ω ↦ (Dn ω : Set H)) (fun ω s ↦ ⟪s, v ω⟫) ω := by
  have hcar : IsCaratheodory (fun ω s ↦ -⟪s, v ω⟫) :=
    isCaratheodory_iff.mpr
      ⟨fun _ ↦ (continuous_const.inner continuous_id).neg.measurable.comp hv,
        fun _ ↦ (continuous_id.inner continuous_const).neg⟩
  have hmax := measurableMaximumTheorem (φ := fun ω ↦ (Dn ω : Set H))
    (g := fun ω s ↦ -⟪s, v ω⟫) (fun ω ↦ (Dn ω).nonempty) (fun ω ↦ (Dn ω).isCompact)
    ((measurable_convexBody_iff_isWeaklyMeasurable Dn).mp hDn) hcar
  rw [argminCorrespondence_eq_argmaxCorrespondence_neg]
  exact ⟨hmax.2.1, hmax.2.2.1, hmax.2.2.2⟩

/-- If `f` is continuous on a closed set `dom`, `g` is measurable, `A` is measurable, and
`g ω ∈ dom` for all `ω ∈ A`, then `ω ↦ if ω ∈ A then f (g ω) else c` is measurable. -/
theorem measurable_ite_comp_continuousOn {S X Y : Type*} [MeasurableSpace S]
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {dom : Set X} {f : X → Y} {A : Set S} [DecidablePred (· ∈ A)] {g : S → X} (hdom : IsClosed dom)
    (hf : ContinuousOn f dom) (hA : MeasurableSet A) (hg : Measurable g)
    (hAdom : A ⊆ {s : S | g s ∈ dom}) (c : Y) :
    Measurable (fun s ↦ if s ∈ A then f (g s) else c) := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | ⟨s0, hs0⟩
  · simp
  · let y0 : dom := ⟨g s0, hAdom hs0⟩
    let gdom : S → dom := fun s ↦ if h : g s ∈ dom then ⟨g s, h⟩ else y0
    have hgdom : Measurable gdom := by
      rw [← (MeasurableEmbedding.subtype_coe hdom.measurableSet).measurable_comp_iff]
      have hcomp : Subtype.val ∘ gdom = fun s ↦ if g s ∈ dom then g s else y0.1 :=
        funext fun s ↦ by by_cases h : g s ∈ dom <;> simp [gdom, h]
      rw [hcomp]; exact Measurable.ite (hg hdom.measurableSet) hg measurable_const
    have heq : (fun s ↦ if s ∈ A then f (g s) else c) =
        fun s ↦ if s ∈ A then f (gdom s).1 else c := funext fun s ↦ by
      by_cases hs : s ∈ A
      · have hgs : g s ∈ dom := hAdom hs
        simp [hs, gdom, hgs]
      · simp [hs]
    rw [heq]
    exact Measurable.ite hA
      ((continuousOn_iff_continuous_domRestrict.mp hf).measurable.comp hgdom) measurable_const

/-- `LEM:subproblemSelector`: the linear subproblem argmin correspondence is nonempty
compact-valued, closed-measurable, and admits a measurable selector. -/
theorem subproblemSelector {E : ConvexBody H}
    {Dn : Ω → ConvexBody H} {Fn : Ω → C1Convex E} {A : Set Ω}
    {Y : Ω → H} (hDn : Measurable Dn) (hFn : Measurable Fn) (hA : MeasurableSet A)
    (hY : Measurable Y) (hAE : A ⊆ {ω : Ω | Y ω ∈ (E : Set H)}) :
    (∀ ω, (argminCorrespondence (fun ω ↦ (Dn ω : Set H)) (subproblemObj E Fn A Y) ω).Nonempty ∧
      IsCompact (argminCorrespondence (fun ω ↦ (Dn ω : Set H)) (subproblemObj E Fn A Y) ω)) ∧
    IsClosedMeasurable
      (argminCorrespondence (fun ω ↦ (Dn ω : Set H)) (subproblemObj E Fn A Y)) ∧
    ∃ σ : Ω → H, Measurable σ ∧
      ∀ ω, σ ω ∈ argminCorrespondence (fun ω ↦ (Dn ω : Set H)) (subproblemObj E Fn A Y) ω := by
  classical
  let _ : MeasurableSpace (BodyPt E) := borel (BodyPt E)
  have : BorelSpace (BodyPt E) := ⟨rfl⟩
  let e0 : BodyPt E := ⟨E.nonempty.some, E.nonempty.some_mem⟩
  let YE : Ω → BodyPt E := fun ω ↦ if h : Y ω ∈ E then ⟨Y ω, h⟩ else e0
  have hemb_pt : MeasurableEmbedding (BodyPt.val (E := E)) := by
    have hr : Set.range (BodyPt.val (E := E)) = (E : Set H) := by
      ext x; exact ⟨fun ⟨p, hp⟩ ↦ hp ▸ p.mem, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
    exact (Topology.IsClosedEmbedding.mk ⟨isInducing_bodyPt_val E, fun _ _ h ↦ BodyPt.ext h⟩
      (hr ▸ E.isCompact.isClosed)).measurableEmbedding
  have hYE_meas : Measurable YE := by
    rw [← hemb_pt.measurable_comp_iff]
    have hcomp : BodyPt.val ∘ YE = fun ω ↦ if Y ω ∈ (E : Set H) then Y ω else e0.val :=
      funext fun ω ↦ by by_cases h : Y ω ∈ E <;> simp [YE, h]
    rw [hcomp]; exact Measurable.ite (hY E.isCompact.isClosed.measurableSet) hY measurable_const
  let v : Ω → H := fun ω ↦ if ω ∈ A then (Fn ω).grad (YE ω) else 0
  have hv_meas : Measurable v := Measurable.ite hA
    ((continuous_c1Convex_grad_eval E).measurable.comp (hFn.prodMk hYE_meas)) measurable_const
  have hobj_eq : subproblemObj E Fn A Y = fun ω s ↦ ⟪s, v ω⟫ := funext fun ω ↦ funext fun s ↦ by
    by_cases hω : ω ∈ A
    · have hYω : Y ω ∈ E := hAE hω
      simp [v, hω, hYω, show YE ω = ⟨Y ω, hYω⟩ by simp [YE, hYω]]
    · simp [v, hω]
  rw [hobj_eq]; exact linearSubproblemSelector hDn hv_meas

/-- Measurable subproblem selector for a known objective with continuous gradient on closed
$\mathrm{dom}(f)$ (`REM:setAdaptation`). -/
theorem subproblemSelector_knownObj {domF : Set H} {gradF : H → H} (hdom : IsClosed domF)
    (hgrad : ContinuousOn gradF domF) {Dn : Ω → ConvexBody H} {A : Set Ω} {Y : Ω → H}
    (hDn : Measurable Dn) (hA : MeasurableSet A) (hY : Measurable Y)
    (hAdom : A ⊆ {ω : Ω | Y ω ∈ domF}) :
    (∀ ω, (argminCorrespondence (fun ω ↦ (Dn ω : Set H))
        (knownObjSubproblemObj gradF A Y) ω).Nonempty ∧
      IsCompact (argminCorrespondence (fun ω ↦ (Dn ω : Set H))
        (knownObjSubproblemObj gradF A Y) ω)) ∧
    IsClosedMeasurable
      (argminCorrespondence (fun ω ↦ (Dn ω : Set H)) (knownObjSubproblemObj gradF A Y)) ∧
    ∃ σ : Ω → H, Measurable σ ∧
      ∀ ω, σ ω ∈ argminCorrespondence (fun ω ↦ (Dn ω : Set H))
        (knownObjSubproblemObj gradF A Y) ω := by
  classical
  have hv_meas := measurable_ite_comp_continuousOn hdom hgrad hA hY hAdom (0 : H)
  have hobj_eq : knownObjSubproblemObj gradF A Y =
      fun ω s ↦ ⟪s, if ω ∈ A then gradF (Y ω) else 0⟫ :=
    funext fun ω ↦ funext fun s ↦ by by_cases hω : ω ∈ A <;> simp [hω]
  rw [hobj_eq]; exact linearSubproblemSelector hDn hv_meas

end Selectors

/-- A run of Algorithm 2 (`ALG:onlineAdaptiveStochasticFrankWolfeAlgorithm`), bundling the
measurable subsolution process $\mathbf{S}$ (`EQ:theoreticalSubsolutionProcess`) and iterate
process $\mathbf{X}$ (`EQ:theoreticalIterateProcess`). -/
structure StochasticFWRun [MeasurableSpace Ω] [MeasurableSpace H]
    (Dproc : ℕ → Ω → ConvexBody H) (E : ConvexBody H)
    (Fproc : ℕ → Ω → C1Convex E) (X0 : Ω → H) where
  /-- Subsolution stochastic process $\mathbf{S}_n$. -/
  Sproc : ℕ → Ω → H
  /-- Iterate stochastic process $\mathbf{X}_n$. -/
  Xproc : ℕ → Ω → H
  /-- Measurability of $\mathbf{S}_n$ for every $n \in \mathbb{N}_0$. -/
  measurable_S : ∀ n, Measurable (Sproc n)
  /-- Measurability of $\mathbf{X}_n$ for every $n \in \mathbb{N}_0$. -/
  measurable_X : ∀ n, Measurable (Xproc n)
  /-- Initial iterate $\mathbf{X}_0$. -/
  X_zero : Xproc 0 = X0
  /-- Frank-Wolfe update $\mathbf{X}_{n+1} = \mathbf{X}_n + \lambda_n (\mathbf{S}_{n+1} -
  \mathbf{X}_n)$. -/
  X_succ : ∀ n ω, Xproc (n + 1) ω = Xproc n ω + fwStepSize n • (Sproc (n + 1) ω - Xproc n ω)
  /-- Subsolution feasibility $\mathbf{S}_{n+1}(\omega) \in \mathbf{D}_{n+1}(\omega)$. -/
  S_mem_D : ∀ n ω, Sproc (n + 1) ω ∈ Dproc (n + 1) ω
  /-- Iterate containment $\mathbf{X}_n(\omega) \in E$ for $\omega \in N$. -/
  X_mem_E : ∀ n, ∀ ω ∈ eventN Dproc E X0, Xproc n ω ∈ E
  /-- Subproblem optimality on $N$ (`EQ:theoreticalSubsolutionProcess`). -/
  S_optim : ∀ n, ∀ ω, (hω : ω ∈ eventN Dproc E X0) → ∀ s ∈ Dproc (n + 1) ω,
    ⟪Sproc (n + 1) ω, (Fproc (n + 1) ω).grad ⟨Xproc n ω, X_mem_E n ω hω⟩⟫ ≤
      ⟪s, (Fproc (n + 1) ω).grad ⟨Xproc n ω, X_mem_E n ω hω⟩⟫

namespace StochasticFWRun

variable [MeasurableSpace Ω] [MeasurableSpace H]
  {Dproc : ℕ → Ω → ConvexBody H} {E : ConvexBody H}
  {Fproc : ℕ → Ω → C1Convex E} {X0 : Ω → H}

/-- On $N$, every subsolution $\mathbf{S}_{n+1}(\omega)$ lies in $E$. -/
theorem S_mem_E (run : StochasticFWRun Dproc E Fproc X0) (n : ℕ) {ω : Ω}
    (hω : ω ∈ eventN Dproc E X0) : run.Sproc (n + 1) ω ∈ E :=
  (mem_eventN_iff.mp hω).1 n (run.S_mem_D n ω)

/-- Convex-combination form of the Algorithm 2 iterate update (`EQ:theoreticalIterateProcess`). -/
theorem X_succ_convexComb (run : StochasticFWRun Dproc E Fproc X0) (n : ℕ) (ω : Ω) :
    run.Xproc (n + 1) ω =
      (1 - fwStepSize n) • run.Xproc n ω + fwStepSize n • run.Sproc (n + 1) ω := by
  rw [run.X_succ n ω, add_smul_sub_eq_convexComb]

/-- First iterate identity $\mathbf{X}_1 = \mathbf{S}_1$ (since $\lambda_0 = 1$). -/
theorem X_one (run : StochasticFWRun Dproc E Fproc X0) (ω : Ω) :
    run.Xproc 1 ω = run.Sproc 1 ω := by
  rw [run.X_succ_convexComb 0 ω, fwStepSize_zero]; simp

/-- High-probability containment $\mathbb{P}[\forall n,\ \mathbf{S}_{n+1} \in E \land
\mathbf{X}_n \in E] \ge 1 - \varepsilon$ (Section 2.2). -/
theorem prob_mem_E_ge (run : StochasticFWRun Dproc E Fproc X0) {P : Measure Ω}
    {D : ConvexBody H} {domF : Set H} {ε : ℝ}
    (hExt : AssumpUnifDomainExt P Dproc D E domF ε)
    (hX0_ae : ∀ᵐ ω ∂P, X0 ω ∈ (E : Set H)) :
    ENNReal.ofReal (1 - ε) ≤
      P {ω : Ω | ∀ n : ℕ, run.Sproc (n + 1) ω ∈ E ∧ run.Xproc n ω ∈ E} :=
  (prob_eventN_ge hExt hX0_ae).trans (measure_mono fun _ hω n ↦
    ⟨run.S_mem_E n hω, run.X_mem_E n _ hω⟩)

/-- Every realization $\omega \in N$ of Algorithm 2 yields a deterministic Algorithm 1 trajectory
(Section 2.2). -/
theorem isAlg1Trajectory_of_mem_eventN (run : StochasticFWRun Dproc E Fproc X0)
    [DecidablePred (· ∈ (E : Set H))] {ω : Ω} (hω : ω ∈ eventN Dproc E X0) :
    IsAlg1Trajectory (fun n ↦ Dproc n ω) (fun _ ↦ (E : Set H))
      (fun n x ↦ if hx : x ∈ E then (Fproc n ω).grad ⟨x, hx⟩ else 0)
      (X0 ω) (fun n ↦ run.Xproc n ω) (fun n ↦ run.Sproc n ω) := by
  refine ⟨congrFun run.X_zero ω, fun n ↦ ⟨fun hx ↦ ?_, fun hnx ↦ (hnx (run.X_mem_E n ω hω)).elim⟩⟩
  refine ⟨run.S_mem_D n ω, fun y hy ↦ ?_, run.X_succ n ω⟩
  have hx' : run.Xproc n ω ∈ E := hx
  have hopt := run.S_optim n ω hω y hy
  simpa only [hx', ↓reduceDIte] using hopt

end StochasticFWRun

/-- A run of the known-objective variant of Algorithm 2 on the random extension domain event
$N_0$ (`REM:weakerAssumptionKnownObjective`, `REM:setAdaptation`). -/
structure KnownObjFWRun [MeasurableSpace Ω] [MeasurableSpace H]
    (Dproc : ℕ → Ω → ConvexBody H) (D : ConvexBody H)
    (Eproc : Ω → ConvexBody H) (domF : Set H) (gradF : H → H) (X0 : Ω → H) where
  /-- Subsolution stochastic process $\mathbf{S}_n$. -/
  Sproc : ℕ → Ω → H
  /-- Iterate stochastic process $\mathbf{X}_n$. -/
  Xproc : ℕ → Ω → H
  /-- Measurability of $\mathbf{S}_n$ for every $n \in \mathbb{N}_0$. -/
  measurable_S : ∀ n, Measurable (Sproc n)
  /-- Measurability of $\mathbf{X}_n$ for every $n \in \mathbb{N}_0$. -/
  measurable_X : ∀ n, Measurable (Xproc n)
  /-- Initial iterate $\mathbf{X}_0$. -/
  X_zero : Xproc 0 = X0
  /-- Frank-Wolfe update $\mathbf{X}_{n+1} = \mathbf{X}_n + \lambda_n (\mathbf{S}_{n+1} -
  \mathbf{X}_n)$. -/
  X_succ : ∀ n ω, Xproc (n + 1) ω = Xproc n ω + fwStepSize n • (Sproc (n + 1) ω - Xproc n ω)
  /-- Subsolution feasibility $\mathbf{S}_{n+1}(\omega) \in \mathbf{D}_{n+1}(\omega)$. -/
  S_mem_D : ∀ n ω, Sproc (n + 1) ω ∈ Dproc (n + 1) ω
  /-- Iterate containment $\mathbf{X}_n(\omega) \in \mathbf{E}(\omega)$ for $\omega \in N_0$. -/
  X_mem_Eproc : ∀ n, ∀ ω ∈ eventN0 Dproc D Eproc domF X0, Xproc n ω ∈ Eproc ω
  /-- Subproblem optimality on $N_0$. -/
  S_optim : ∀ n, ∀ ω ∈ eventN0 Dproc D Eproc domF X0, ∀ s ∈ Dproc (n + 1) ω,
    ⟪Sproc (n + 1) ω, gradF (Xproc n ω)⟫ ≤ ⟪s, gradF (Xproc n ω)⟫

namespace KnownObjFWRun

variable [MeasurableSpace Ω] [MeasurableSpace H]
  {Dproc : ℕ → Ω → ConvexBody H} {D : ConvexBody H}
  {Eproc : Ω → ConvexBody H} {domF : Set H} {gradF : H → H} {X0 : Ω → H}

/-- On $N_0$, every subsolution $\mathbf{S}_{n+1}(\omega)$ lies in $\mathbf{E}(\omega)$. -/
theorem S_mem_Eproc (run : KnownObjFWRun Dproc D Eproc domF gradF X0) (n : ℕ) {ω : Ω}
    (hω : ω ∈ eventN0 Dproc D Eproc domF X0) : run.Sproc (n + 1) ω ∈ Eproc ω :=
  (mem_eventN0_iff.mp hω).1 n (run.S_mem_D n ω)

/-- On $N_0$, every iterate $\mathbf{X}_n(\omega)$ lies in $\mathrm{dom}(f)$. -/
theorem X_mem_domF (run : KnownObjFWRun Dproc D Eproc domF gradF X0) (n : ℕ) {ω : Ω}
    (hω : ω ∈ eventN0 Dproc D Eproc domF X0) : run.Xproc n ω ∈ domF :=
  (mem_eventN0_iff.mp hω).2.2.1 (run.X_mem_Eproc n ω hω)

/-- Convex-combination form of the known-objective Algorithm 2 iterate update. -/
theorem X_succ_convexComb (run : KnownObjFWRun Dproc D Eproc domF gradF X0) (n : ℕ) (ω : Ω) :
    run.Xproc (n + 1) ω =
      (1 - fwStepSize n) • run.Xproc n ω + fwStepSize n • run.Sproc (n + 1) ω := by
  rw [run.X_succ n ω, add_smul_sub_eq_convexComb]

/-- First iterate identity $\mathbf{X}_1 = \mathbf{S}_1$. -/
theorem X_one (run : KnownObjFWRun Dproc D Eproc domF gradF X0) (ω : Ω) :
    run.Xproc 1 ω = run.Sproc 1 ω := by
  rw [run.X_succ_convexComb 0 ω, fwStepSize_zero]; simp

/-- High-probability containment in $\mathbf{E}$ on $N_0$ (`REM:setAdaptation`). -/
theorem prob_mem_Eproc_ge (run : KnownObjFWRun Dproc D Eproc domF gradF X0) {P : Measure Ω}
    {ε₀ : ℝ} (hN0Plus : ENNReal.ofReal (1 - ε₀) ≤ P (eventN0Plus Dproc D Eproc domF))
    (hX0_ae : ∀ᵐ ω ∂P, X0 ω ∈ (Eproc ω : Set H)) :
    ENNReal.ofReal (1 - ε₀) ≤
      P {ω : Ω | ∀ n : ℕ, run.Sproc (n + 1) ω ∈ Eproc ω ∧ run.Xproc n ω ∈ Eproc ω} :=
  (prob_eventN0_ge hN0Plus hX0_ae).trans (measure_mono fun _ hω n ↦
    ⟨run.S_mem_Eproc n hω, run.X_mem_Eproc n _ hω⟩)

end KnownObjFWRun

section RunConstructors

variable [MeasurableSpace Ω] [CompleteSpace H] [SeparableSpace H]
  [MeasurableSpace H] [BorelSpace H]
  [MeasurableSpace (ConvexBody H)] [BorelSpace (ConvexBody H)]

private structure FWRecState (A : Set Ω) (Emap : Ω → ConvexBody H) where
  X : Ω → H
  hX_meas : Measurable X
  hX_mem : ∀ ω ∈ A, X ω ∈ Emap ω

private def fwNextState {A : Set Ω} {Emap : Ω → ConvexBody H} {Dproc : ℕ → Ω → ConvexBody H}
    (hA_D : ∀ n, ∀ ω ∈ A, (Dproc (n + 1) ω : Set H) ⊆ Emap ω) (n : ℕ)
    (st : FWRecState A Emap) (S : Ω → H) (hS_meas : Measurable S)
    (hS_mem : ∀ ω, S ω ∈ Dproc (n + 1) ω) : FWRecState A Emap where
  X ω := st.X ω + fwStepSize n • (S ω - st.X ω)
  hX_meas := st.hX_meas.add ((hS_meas.sub st.hX_meas).const_smul (fwStepSize n))
  hX_mem ω hω := by
    rw [add_smul_sub_eq_convexComb]
    exact (Emap ω).convex (st.hX_mem ω hω) (hA_D n ω hω (hS_mem ω))
      (sub_nonneg.mpr (fwStepSize_le_one n)) (fwStepSize_pos n).le
      (sub_add_cancel 1 (fwStepSize n))

/-- Construct a concrete run of Algorithm 2
(`ALG:onlineAdaptiveStochasticFrankWolfeAlgorithm`). -/
def mkStochasticFWRun {E : ConvexBody H}
    {Dproc : ℕ → Ω → ConvexBody H} {Fproc : ℕ → Ω → C1Convex E} {X0 : Ω → H}
    (hD : ∀ n, Measurable (Dproc (n + 1))) (hF : ∀ n, Measurable (Fproc (n + 1)))
    (hX0 : Measurable X0) : StochasticFWRun Dproc E Fproc X0 :=
  let hN := measurableSet_eventN hD E hX0
  let pick n (st : FWRecState (eventN Dproc E X0) (fun _ ↦ E)) :=
    (subproblemSelector (hD n) (hF n) hN st.hX_meas st.hX_mem).2.2
  let states : ℕ → FWRecState (eventN Dproc E X0) (fun _ ↦ E) :=
    Nat.rec ⟨X0, hX0, fun _ hω ↦ (mem_eventN_iff.mp hω).2⟩ fun n st ↦
      fwNextState (fun k _ hω ↦ (mem_eventN_iff.mp hω).1 k) n st
        (pick n st).choose (pick n st).choose_spec.1 (fun ω ↦ ((pick n st).choose_spec.2 ω).1)
  { Sproc := fun | 0 => X0 | n + 1 => (pick n (states n)).choose
    Xproc := fun n ↦ (states n).X
    measurable_S := fun | 0 => hX0 | n + 1 => (pick n (states n)).choose_spec.1
    measurable_X := fun n ↦ (states n).hX_meas
    X_zero := rfl
    X_succ := fun _ _ ↦ rfl
    S_mem_D := fun n ω ↦ ((pick n (states n)).choose_spec.2 ω).1
    X_mem_E := fun n ↦ (states n).hX_mem
    S_optim := fun n ω hω s hs ↦ by
      simpa [subproblemObj_of_mem hω ((states n).hX_mem ω hω)] using
        ((pick n (states n)).choose_spec.2 ω).2 hs }

/-- Existence of a measurable run of Algorithm 2
(`ALG:onlineAdaptiveStochasticFrankWolfeAlgorithm`). -/
theorem exists_stochasticFWRun {E : ConvexBody H}
    {Dproc : ℕ → Ω → ConvexBody H} {Fproc : ℕ → Ω → C1Convex E}
    {X0 : Ω → H} (hD : ∀ n, Measurable (Dproc (n + 1))) (hF : ∀ n, Measurable (Fproc (n + 1)))
    (hX0 : Measurable X0) : Nonempty (StochasticFWRun Dproc E Fproc X0) :=
  ⟨mkStochasticFWRun hD hF hX0⟩

/-- Construct a concrete run of the known-objective Algorithm 2 on $N_0$ (`REM:setAdaptation`). -/
def mkKnownObjFWRun (P : Measure Ω) [SFinite P] [P.IsComplete]
    {Dproc : ℕ → Ω → ConvexBody H} {D : ConvexBody H}
    {Eproc : Ω → ConvexBody H} {domF : Set H} {gradF : H → H} {X0 : Ω → H}
    (hD : ∀ n, Measurable (Dproc (n + 1))) (hE : Measurable Eproc)
    (hdom : IsClosed domF) (hgrad : ContinuousOn gradF domF) (hX0 : Measurable X0) :
    KnownObjFWRun Dproc D Eproc domF gradF X0 :=
  let hN0 := measurableSet_eventN0 P hD D hE hdom hX0
  let pick n (st : FWRecState (eventN0 Dproc D Eproc domF X0) Eproc) :=
    (subproblemSelector_knownObj hdom hgrad (hD n) hN0 st.hX_meas
      (fun ω hω ↦ (mem_eventN0_iff.mp hω).2.2.1 (st.hX_mem ω hω))).2.2
  let states : ℕ → FWRecState (eventN0 Dproc D Eproc domF X0) Eproc :=
    Nat.rec ⟨X0, hX0, fun _ hω ↦ (mem_eventN0_iff.mp hω).2.2.2⟩ fun n st ↦
      fwNextState (fun k _ hω ↦ (mem_eventN0_iff.mp hω).1 k) n st
        (pick n st).choose (pick n st).choose_spec.1 (fun ω ↦ ((pick n st).choose_spec.2 ω).1)
  { Sproc := fun | 0 => X0 | n + 1 => (pick n (states n)).choose
    Xproc := fun n ↦ (states n).X
    measurable_S := fun | 0 => hX0 | n + 1 => (pick n (states n)).choose_spec.1
    measurable_X := fun n ↦ (states n).hX_meas
    X_zero := rfl
    X_succ := fun _ _ ↦ rfl
    S_mem_D := fun n ω ↦ ((pick n (states n)).choose_spec.2 ω).1
    X_mem_Eproc := fun n ↦ (states n).hX_mem
    S_optim := fun n ω hω s hs ↦ by
      simpa [knownObjSubproblemObj_of_mem hω] using ((pick n (states n)).choose_spec.2 ω).2 hs }

/-- Existence of a measurable run of the known-objective Algorithm 2 on $N_0$
(`REM:setAdaptation`). -/
theorem exists_knownObjFWRun (P : Measure Ω) [SFinite P] [P.IsComplete]
    {Dproc : ℕ → Ω → ConvexBody H} {D : ConvexBody H}
    {Eproc : Ω → ConvexBody H} {domF : Set H} {gradF : H → H} {X0 : Ω → H}
    (hD : ∀ n, Measurable (Dproc (n + 1))) (hE : Measurable Eproc)
    (hdom : IsClosed domF) (hgrad : ContinuousOn gradF domF) (hX0 : Measurable X0) :
    Nonempty (KnownObjFWRun Dproc D Eproc domF gradF X0) :=
  ⟨mkKnownObjFWRun P hD hE hdom hgrad hX0⟩

end RunConstructors

end SubproblemSelectorAndAlg2

end Papers.arxiv_2606_03383
