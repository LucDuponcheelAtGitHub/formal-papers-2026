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

public import Papers.arxiv_2606_03383.Algorithm

/-!
# Stochastic Analysis Tools and One-Step Bounds (Sections 3.1–3.2)

Formalizes the suboptimality gap process (`DEF:suboptimalityGap`,
`LEM:suboptimalityGapIsUpperBound`), the random curvature and Lipschitz constants
(`REM:adaptedCurvatureConstant`, `REM:adaptedLipschitzConstant`), and the one-step upper and lower
error bounds (`LEM:upperBoundIterationDifference`, `REM:iterationDistanceUpperBoundKnownObjective`,
`LEM:lowerBoundError`) of Kaiser–Sutter (`arXiv:2606.03383`).
-/

public section

noncomputable section

namespace Papers.arxiv_2606_03383

open MeasureTheory Set TopologicalSpace Filter
open scoped Topology Pointwise RealInnerProductSpace ENNReal

section RandomAnalysisTools

variable {Ω H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma isWeaklyMeasurable_preimage_subtype {S Y : Type*} [MeasurableSpace S]
    [TopologicalSpace Y] {Z : Set Y} {ψ : S → Set Y} (hψ : IsWeaklyMeasurable ψ)
    (hsub : ∀ s, ψ s ⊆ Z) :
    IsWeaklyMeasurable (fun s ↦ (Subtype.val : Z → Y) ⁻¹' ψ s) := by
  rw [isWeaklyMeasurable_iff]
  intro U hU
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
  have heq : lowerInverse (fun s ↦ (Subtype.val : Z → Y) ⁻¹' ψ s)
      ((Subtype.val : Z → Y) ⁻¹' V) = lowerInverse ψ V := by
    ext s
    simp only [mem_lowerInverse_iff, Set.Nonempty, Set.mem_inter_iff, Set.mem_preimage]
    exact ⟨fun ⟨x, hx1, hx2⟩ ↦ ⟨x.1, hx1, hx2⟩,
      fun ⟨y, hy1, hy2⟩ ↦ ⟨⟨y, hsub s hy1⟩, hy1, hy2⟩⟩
  rw [heq]
  exact (isWeaklyMeasurable_iff.mp hψ) V hV

private lemma isCompact_preimage_subtype {Y : Type*} [TopologicalSpace Y] {Z K : Set Y}
    (hK : IsCompact K) (hsub : K ⊆ Z) :
    IsCompact ((Subtype.val : Z → Y) ⁻¹' K) := by
  rw [Topology.IsInducing.subtypeVal.isCompact_iff]
  have himg : (Subtype.val : Z → Y) '' ((Subtype.val : Z → Y) ⁻¹' K) = K := by
    ext y; exact ⟨fun ⟨z, hz, hy⟩ ↦ hy ▸ hz, fun hy ↦ ⟨⟨y, hsub hy⟩, hy, rfl⟩⟩
  rwa [himg]

/-- `DEF:suboptimalityGap`: suboptimality gap process
$\mathbf{G}_n(\omega) = \mathbf{1}_A(\omega) \max_{s \in D}
\langle \mathbf{X}_n(\omega) - s \mid \nabla f(\mathbf{X}_n(\omega)) \rangle$,
parameterized by the active event $A$ ($N$ in the general setting, $N_0$ when $f$ is known). -/
def suboptGap (D : ConvexBody H) (gradF : H → H) (A : Set Ω) (Xproc : ℕ → Ω → H)
    (n : ℕ) (ω : Ω) : ℝ := by
  classical
  exact if ω ∈ A then correspondenceSup (fun _ : Ω ↦ (D : Set H))
    (fun ω' s ↦ ⟪Xproc n ω' - s, gradF (Xproc n ω')⟫) ω else 0

/-- Evaluation of `suboptGap` when $\omega \in A$. -/
@[simp]
theorem suboptGap_of_mem {D : ConvexBody H} {gradF : H → H} {A : Set Ω} {Xproc : ℕ → Ω → H}
    {n : ℕ} {ω : Ω} (hω : ω ∈ A) :
    suboptGap D gradF A Xproc n ω =
      correspondenceSup (fun _ : Ω ↦ (D : Set H))
        (fun ω' s ↦ ⟪Xproc n ω' - s, gradF (Xproc n ω')⟫) ω := by
  classical
  simp [suboptGap, hω]

/-- Evaluation of `suboptGap` when $\omega \notin A$. -/
@[simp]
theorem suboptGap_of_notMem {D : ConvexBody H} {gradF : H → H} {A : Set Ω} {Xproc : ℕ → Ω → H}
    {n : ℕ} {ω : Ω} (hω : ω ∉ A) :
    suboptGap D gradF A Xproc n ω = 0 := by
  classical
  simp [suboptGap, hω]

/-- Every $s \in D$ gives a lower bound on `suboptGap` when $\omega \in A$. -/
theorem le_suboptGap_of_mem {D : ConvexBody H} {gradF : H → H} {A : Set Ω} {Xproc : ℕ → Ω → H}
    {n : ℕ} {ω : Ω} (hω : ω ∈ A) {s : H} (hs : s ∈ D) :
    ⟪Xproc n ω - s, gradF (Xproc n ω)⟫ ≤ suboptGap D gradF A Xproc n ω := by
  rw [suboptGap_of_mem hω]
  have hcont : ContinuousOn (fun y : H ↦ ⟪Xproc n ω - y, gradF (Xproc n ω)⟫) (D : Set H) :=
    ((continuous_const.sub continuous_id).inner continuous_const).continuousOn
  exact le_correspondenceSup_of_mem (Γ := fun _ : Ω ↦ (D : Set H))
    (F := fun ω' s ↦ ⟪Xproc n ω' - s, gradF (Xproc n ω')⟫) D.isCompact hcont hs

/-- On $A$, `suboptGap` is attained at some $s^\star \in D$. -/
theorem exists_attains_suboptGap {D : ConvexBody H} {gradF : H → H} {A : Set Ω}
    {Xproc : ℕ → Ω → H} {n : ℕ} {ω : Ω} (hω : ω ∈ A) :
    ∃ s ∈ D, ⟪Xproc n ω - s, gradF (Xproc n ω)⟫ = suboptGap D gradF A Xproc n ω := by
  have hcont : ContinuousOn (fun y : H ↦ ⟪Xproc n ω - y, gradF (Xproc n ω)⟫) (D : Set H) :=
    ((continuous_const.sub continuous_id).inner continuous_const).continuousOn
  obtain ⟨s, hs, hmax⟩ := D.isCompact.exists_isMaxOn D.nonempty hcont
  refine ⟨s, hs, ?_⟩
  rw [suboptGap_of_mem hω]
  exact eq_correspondenceSup_of_mem_argmaxCorrespondence (Γ := fun _ : Ω ↦ (D : Set H))
    (F := fun ω' s ↦ ⟪Xproc n ω' - s, gradF (Xproc n ω')⟫) D.isCompact hcont ⟨hs, hmax⟩

/-- Measurability of the suboptimality gap process (`DEF:suboptimalityGap`). -/
theorem measurable_suboptGap [MeasurableSpace Ω] [CompleteSpace H] [SeparableSpace H]
    [MeasurableSpace H] [BorelSpace H] {D : ConvexBody H} {domF : Set H} {gradF : H → H}
    (hdom : IsClosed domF) (hgrad : ContinuousOn gradF domF) {A : Set Ω} (hA : MeasurableSet A)
    {Xproc : ℕ → Ω → H} {n : ℕ} (hXn : Measurable (Xproc n))
    (hAdom : A ⊆ {ω : Ω | Xproc n ω ∈ domF}) :
    Measurable (suboptGap D gradF A Xproc n) := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | ⟨ω0, hω0⟩
  · have heq : suboptGap D gradF ∅ Xproc n = fun _ ↦ 0 := funext fun ω ↦ by simp
    rw [heq]; exact measurable_const
  · let y0 : domF := ⟨Xproc n ω0, hAdom hω0⟩
    let Xdom : Ω → domF := fun ω ↦ if h : Xproc n ω ∈ domF then ⟨Xproc n ω, h⟩ else y0
    have hXdom_meas : Measurable Xdom := by
      rw [← (MeasurableEmbedding.subtype_coe hdom.measurableSet).measurable_comp_iff]
      have hcomp : Subtype.val ∘ Xdom = fun ω ↦ if Xproc n ω ∈ domF then Xproc n ω else y0.1 :=
        funext fun ω ↦ by by_cases h : Xproc n ω ∈ domF <;> simp [Xdom, h]
      rw [hcomp]
      exact Measurable.ite (hXn hdom.measurableSet) hXn measurable_const
    let v : Ω → H := fun ω ↦ if ω ∈ A then gradF (Xdom ω).1 else 0
    have hv_meas : Measurable v :=
      Measurable.ite hA
        ((continuousOn_iff_continuous_domRestrict.mp hgrad).measurable.comp hXdom_meas)
        measurable_const
    let g : Ω → H → ℝ := fun ω s ↦ ⟪Xproc n ω - s, v ω⟫
    have hg_car : IsCaratheodory g :=
      isCaratheodory_iff.mpr
        ⟨fun _ ↦ continuous_inner.measurable.comp ((hXn.sub measurable_const).prodMk hv_meas),
          fun _ ↦ (continuous_const.sub continuous_id).inner continuous_const⟩
    have hm_meas : Measurable (correspondenceSup (fun _ : Ω ↦ (D : Set H)) g) :=
      (measurableMaximumTheorem (fun _ ↦ D.nonempty) (fun _ ↦ D.isCompact)
        (isWeaklyMeasurable_const (D : Set H)) hg_car).1
    have heq : suboptGap D gradF A Xproc n = correspondenceSup (fun _ : Ω ↦ (D : Set H)) g := by
      funext ω
      by_cases hω : ω ∈ A
      · have hXω : Xproc n ω ∈ domF := hAdom hω
        have hg_eq : g ω = fun s ↦ ⟪Xproc n ω - s, gradF (Xproc n ω)⟫ :=
          funext fun s ↦ by simp [g, v, Xdom, hω, hXω]
        rw [suboptGap_of_mem hω, correspondenceSup_apply, correspondenceSup_apply, hg_eq]
      · have hg_eq : g ω = fun _ ↦ (0 : ℝ) := funext fun s ↦ by simp [g, v, hω]
        rw [suboptGap_of_notMem hω, correspondenceSup_apply, hg_eq,
          Set.Nonempty.image_const D.nonempty, csSup_singleton]
    rwa [heq]

/-- `LEM:suboptimalityGapIsUpperBound` (pointwise): for any convex body $E$ with
$D \subseteq E \subseteq \mathrm{dom}(f)$ and $\mathbf{X}_n(\omega) \in E$,
$f(\mathbf{X}_n(\omega)) - \mathrm{P}^\star \le \mathbf{G}_n(\omega)$. -/
theorem suboptGap_ge_subopt {domF : Set H} {f : H → ℝ} {gradF : H → H}
    (hf : IsC1ConvexOn domF f gradF) {D E : ConvexBody H} (hDE : (D : Set H) ⊆ (E : Set H))
    (hEdom : (E : Set H) ⊆ domF) {A : Set Ω} {Xproc : ℕ → Ω → H} {n : ℕ} {ω : Ω}
    (hω : ω ∈ A) (hxE : Xproc n ω ∈ E) :
    f (Xproc n ω) - optVal f D ≤ suboptGap D gradF A Xproc n ω := by
  obtain ⟨xstar, hxstar, hopt, _⟩ :=
    exists_minimizer_optVal (hf.continuousOn_val.mono (hDE.trans hEdom))
  have hconv := hf.firstOrder_convex hEdom hxE (hDE hxstar)
  have hneg : ⟪xstar - Xproc n ω, gradF (Xproc n ω)⟫ =
      -⟪Xproc n ω - xstar, gradF (Xproc n ω)⟫ := by
    rw [← inner_neg_left, neg_sub]
  have hgap := le_suboptGap_of_mem (gradF := gradF) (Xproc := Xproc) (n := n) hω hxstar
  linarith

/-- `LEM:suboptimalityGapIsUpperBound` on $N$ for Algorithm 2. -/
theorem suboptGap_ge_subopt_on_eventN [MeasurableSpace Ω] [MeasurableSpace H]
    {domF : Set H} {f : H → ℝ} {gradF : H → H} (hf : IsC1ConvexOn domF f gradF)
    {Dproc : ℕ → Ω → ConvexBody H} {D E : ConvexBody H} {Fproc : ℕ → Ω → C1Convex E}
    {X0 : Ω → H} (hDE : (D : Set H) ⊆ (E : Set H)) (hEdom : (E : Set H) ⊆ domF)
    (run : StochasticFWRun Dproc E Fproc X0) (n : ℕ) {ω : Ω} (hω : ω ∈ eventN Dproc E X0) :
    f (run.Xproc n ω) - optVal f D ≤ suboptGap D gradF (eventN Dproc E X0) run.Xproc n ω :=
  suboptGap_ge_subopt hf hDE hEdom hω (run.X_mem_E n ω hω)

/-- `LEM:suboptimalityGapIsUpperBound` (probabilistic bound $\ge 1 - \varepsilon$). -/
theorem prob_suboptGap_ge_subopt [MeasurableSpace Ω] [MeasurableSpace H] {P : Measure Ω}
    {domF : Set H} {f : H → ℝ} {gradF : H → H} (hf : IsC1ConvexOn domF f gradF)
    {Dproc : ℕ → Ω → ConvexBody H} {D E : ConvexBody H} {Fproc : ℕ → Ω → C1Convex E}
    {X0 : Ω → H} {ε : ℝ} (hExt : AssumpUnifDomainExt P Dproc D E domF ε)
    (hX0_ae : ∀ᵐ ω ∂P, X0 ω ∈ (E : Set H)) (run : StochasticFWRun Dproc E Fproc X0) :
    ENNReal.ofReal (1 - ε) ≤
      P {ω : Ω | ∀ n : ℕ,
        f (run.Xproc n ω) - optVal f D ≤ suboptGap D gradF (eventN Dproc E X0) run.Xproc n ω} :=
  (prob_eventN_ge hExt hX0_ae).trans (measure_mono fun _ hω n ↦
    suboptGap_ge_subopt_on_eventN hf hExt.D_subset_E hExt.E_subset_domF run n hω)

/-- Known-objective counterpart of `LEM:suboptimalityGapIsUpperBound` on $N_0$. -/
theorem suboptGap_ge_subopt_on_eventN0 [MeasurableSpace Ω] [MeasurableSpace H]
    {domF : Set H} {f : H → ℝ} {gradF : H → H} (hf : IsC1ConvexOn domF f gradF)
    {Dproc : ℕ → Ω → ConvexBody H} {D : ConvexBody H} {Eproc : Ω → ConvexBody H} {X0 : Ω → H}
    (run : KnownObjFWRun Dproc D Eproc domF gradF X0) (n : ℕ) {ω : Ω}
    (hω : ω ∈ eventN0 Dproc D Eproc domF X0) :
    f (run.Xproc n ω) - optVal f D ≤
      suboptGap D gradF (eventN0 Dproc D Eproc domF X0) run.Xproc n ω :=
  suboptGap_ge_subopt hf (mem_eventN0_iff.mp hω).2.1 (mem_eventN0_iff.mp hω).2.2.1 hω
    (run.X_mem_Eproc n ω hω)

/-- `REM:adaptedCurvatureConstant`: random curvature constant $\mathbf{C} : \Omega \to
[0, \infty]$ equal to `unifCurvConst f gradF (Eproc ω)` on $N_0$ and $0$ outside $N_0$. -/
def randCurvConst (f : H → ℝ) (gradF : H → H) (Eproc : Ω → ConvexBody H) (N0 : Set Ω)
    (ω : Ω) : EReal := by
  classical
  exact if ω ∈ N0 then unifCurvConst f gradF (Eproc ω) else 0

/-- Evaluation of `randCurvConst` when $\omega \in N_0$. -/
@[simp]
theorem randCurvConst_of_mem {f : H → ℝ} {gradF : H → H} {Eproc : Ω → ConvexBody H}
    {N0 : Set Ω} {ω : Ω} (hω : ω ∈ N0) :
    randCurvConst f gradF Eproc N0 ω = unifCurvConst f gradF (Eproc ω) := by
  classical
  simp [randCurvConst, hω]

/-- Evaluation of `randCurvConst` when $\omega \notin N_0$. -/
@[simp]
theorem randCurvConst_of_notMem {f : H → ℝ} {gradF : H → H} {Eproc : Ω → ConvexBody H}
    {N0 : Set Ω} {ω : Ω} (hω : ω ∉ N0) :
    randCurvConst f gradF Eproc N0 ω = 0 := by
  classical
  simp [randCurvConst, hω]

/-- Nonnegativity of `randCurvConst`. -/
theorem randCurvConst_nonneg (f : H → ℝ) (gradF : H → H) (Eproc : Ω → ConvexBody H)
    (N0 : Set Ω) (ω : Ω) : (0 : EReal) ≤ randCurvConst f gradF Eproc N0 ω := by
  by_cases hω : ω ∈ N0
  · rw [randCurvConst_of_mem hω]; exact unifCurvConst_nonneg f gradF (Eproc ω)
  · rw [randCurvConst_of_notMem hω]

/-- `REM:adaptedCurvatureConstant` (Appendix B.2): measurability of the random curvature constant
$\mathbf{C} : \Omega \to \overline{\mathbb{R}}$. -/
theorem measurable_randCurvConst [MeasurableSpace Ω] [CompleteSpace H] [SeparableSpace H]
    [MeasurableSpace H] [BorelSpace H]
    [MeasurableSpace (ConvexBody H)] [BorelSpace (ConvexBody H)]
    {domF : Set H} {f : H → ℝ} {gradF : H → H} (hf : IsC1ConvexOn domF f gradF)
    {Eproc : Ω → ConvexBody H} (hE : Measurable Eproc) {N0 : Set Ω} (hN0 : MeasurableSet N0)
    (hN0_sub : N0 ⊆ {ω : Ω | (Eproc ω : Set H) ⊆ domF}) :
    Measurable (randCurvConst f gradF Eproc N0) := by
  classical
  rcases N0.eq_empty_or_nonempty with rfl | ⟨ω0, hω0⟩
  · have heq : randCurvConst f gradF Eproc ∅ = fun _ ↦ 0 := funext fun _ ↦ by simp
    rw [heq]; exact measurable_const
  · obtain ⟨y0, hy0E⟩ := (Eproc ω0).nonempty
    have hy0 : y0 ∈ domF := hN0_sub hω0 hy0E
    have hEw : IsWeaklyMeasurable (fun ω ↦ (Eproc ω : Set H)) :=
      (measurable_convexBody_iff_isWeaklyMeasurable Eproc).mp hE
    have hstep : ∀ k : ℕ, ∃ m : Ω → ℝ, Measurable m ∧
        (∀ ω ∉ N0, m ω = 0) ∧
        (∀ ω ∈ N0, (∀ x ∈ Eproc ω, ∀ s ∈ Eproc ω, ∀ l ∈ Set.Icc (((k : ℝ) + 1)⁻¹) 1,
          (2 / l ^ 2) * (f (x + l • (s - x)) - f x - l * ⟪s - x, gradF x⟫) ≤ m ω) ∧
          ∃ x ∈ Eproc ω, ∃ s ∈ Eproc ω, ∃ l ∈ Set.Icc (((k : ℝ) + 1)⁻¹) 1,
            m ω = (2 / l ^ 2) * (f (x + l • (s - x)) - f x - l * ⟪s - x, gradF x⟫)) := by
      intro k
      let I_k : Set ℝ := Set.Icc (((k : ℝ) + 1)⁻¹) 1
      have hIk_pos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
      have hIk_le : ((k : ℝ) + 1)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
      let Xk : Set (H × H × ℝ) := {p | p.1 ∈ domF ∧ p.2.1 ∈ domF ∧ p.2.2 ∈ I_k ∧
        p.1 + p.2.2 • (p.2.1 - p.1) ∈ domF}
      have hXk_cl : IsClosed Xk :=
        (hf.isClosed_dom.preimage continuous_fst).inter
          ((hf.isClosed_dom.preimage (continuous_fst.comp continuous_snd)).inter
            (((isClosed_Icc (a := ((k : ℝ) + 1)⁻¹) (b := 1)).preimage
              (continuous_snd.comp continuous_snd)).inter
              (hf.isClosed_dom.preimage
                (show Continuous fun p : H × H × ℝ ↦ p.1 + p.2.2 • (p.2.1 - p.1) by fun_prop))))
      have : CompleteSpace Xk := hXk_cl.isComplete.completeSpace_coe
      let ψk : Ω → Set (H × H × ℝ) := fun ω ↦
        if ω ∈ N0 then (Eproc ω : Set H) ×ˢ ((Eproc ω : Set H) ×ˢ I_k) else {(y0, y0, 1)}
      have hψk_sub : ∀ ω, ψk ω ⊆ Xk := fun ω p hp ↦ by
        by_cases hω : ω ∈ N0
        · simp only [ψk, hω, ↓reduceIte, Set.mem_prod] at hp
          have hseg : p.1 + p.2.2 • (p.2.1 - p.1) ∈ Eproc ω := by
            have heq : p.1 + p.2.2 • (p.2.1 - p.1) = (1 - p.2.2) • p.1 + p.2.2 • p.2.1 := by
              rw [smul_sub, sub_smul, one_smul]; abel
            rw [heq]
            exact (Eproc ω).convex hp.1 hp.2.1 (sub_nonneg.mpr hp.2.2.2)
              (hIk_pos.le.trans hp.2.2.1) (sub_add_cancel 1 p.2.2)
          exact ⟨hN0_sub hω hp.1, hN0_sub hω hp.2.1, hp.2.2, hN0_sub hω hseg⟩
        · simp only [ψk, hω, ↓reduceIte, Set.mem_singleton_iff] at hp
          subst hp
          refine ⟨hy0, hy0, ⟨hIk_le, le_rfl⟩, ?_⟩
          simpa using hy0
      have hψk_meas : IsWeaklyMeasurable ψk :=
        isWeaklyMeasurable_ite_const
          (isWeaklyMeasurable_prod hEw (isWeaklyMeasurable_prod hEw (isWeaklyMeasurable_const I_k)))
          hN0 {(y0, y0, 1)}
      let φk : Ω → Set Xk := fun ω ↦ (Subtype.val : Xk → H × H × ℝ) ⁻¹' ψk ω
      have hφk_ne : ∀ ω, (φk ω).Nonempty := fun ω ↦ by
        by_cases hω : ω ∈ N0
        · obtain ⟨x, hx⟩ := (Eproc ω).nonempty
          have hmem : (x, x, (1 : ℝ)) ∈ ψk ω := by simp [ψk, hω, hx, I_k, hIk_le]
          exact ⟨⟨(x, x, 1), hψk_sub ω hmem⟩, hmem⟩
        · have hmem : (y0, y0, (1 : ℝ)) ∈ ψk ω := by simp [ψk, hω]
          exact ⟨⟨(y0, y0, 1), hψk_sub ω hmem⟩, hmem⟩
      have hφk_comp : ∀ ω, IsCompact (φk ω) := fun ω ↦
        isCompact_preimage_subtype (by
          by_cases hω : ω ∈ N0
          · simp only [ψk, hω, ↓reduceIte]
            exact (Eproc ω).isCompact.prod ((Eproc ω).isCompact.prod isCompact_Icc)
          · simp only [ψk, hω, ↓reduceIte]; exact isCompact_singleton) (hψk_sub ω)
      let q : Xk → ℝ := fun p ↦ (2 / p.1.2.2 ^ 2) *
        (f (p.1.1 + p.1.2.2 • (p.1.2.1 - p.1.1)) - f p.1.1 -
          p.1.2.2 * ⟪p.1.2.1 - p.1.1, gradF p.1.1⟫)
      have hq_cont : Continuous q := by
        have h1 : Continuous (fun p : Xk ↦ p.1.1) := continuous_fst.comp continuous_subtype_val
        have h2 : Continuous (fun p : Xk ↦ p.1.2.1) :=
          (continuous_fst.comp continuous_snd).comp continuous_subtype_val
        have h3 : Continuous (fun p : Xk ↦ p.1.2.2) :=
          (continuous_snd.comp continuous_snd).comp continuous_subtype_val
        have hseg_cont : Continuous (fun p : Xk ↦ p.1.1 + p.1.2.2 • (p.1.2.1 - p.1.1)) := by
          fun_prop
        have hf_seg : Continuous (fun p : Xk ↦ f (p.1.1 + p.1.2.2 • (p.1.2.1 - p.1.1))) :=
          hf.continuousOn_val.comp_continuous hseg_cont fun p ↦ p.2.2.2.2
        have hf_x : Continuous (fun p : Xk ↦ f p.1.1) :=
          hf.continuousOn_val.comp_continuous h1 fun p ↦ p.2.1
        have hgrad_x : Continuous (fun p : Xk ↦ gradF p.1.1) :=
          hf.continuousOn_grad.comp_continuous h1 fun p ↦ p.2.1
        have hdiv : Continuous (fun p : Xk ↦ (2 : ℝ) / p.1.2.2 ^ 2) :=
          continuous_const.div (h3.pow 2) fun p ↦
            (sq_pos_of_pos (lt_of_lt_of_le hIk_pos p.2.2.2.1.1)).ne'
        exact hdiv.mul ((hf_seg.sub hf_x).sub (h3.mul ((h2.sub h1).inner hgrad_x)))
      let gk : Ω → Xk → ℝ := fun ω p ↦ if ω ∈ N0 then q p else 0
      have hgk_car : IsCaratheodory gk :=
        isCaratheodory_iff.mpr
          ⟨fun _ ↦ Measurable.ite hN0 measurable_const measurable_const,
            fun ω ↦ by
              by_cases hω : ω ∈ N0
              · have : gk ω = q := funext fun p ↦ by simp [gk, hω]
                rw [this]; exact hq_cont
              · have : gk ω = fun _ ↦ 0 := funext fun p ↦ by simp [gk, hω]
                rw [this]; exact continuous_const⟩
      have hmax := measurableMaximumTheorem hφk_ne hφk_comp
        (isWeaklyMeasurable_preimage_subtype hψk_meas hψk_sub) hgk_car
      refine ⟨correspondenceSup φk gk, hmax.1, fun ω hω ↦ ?_, fun ω hω ↦ ⟨?_, ?_⟩⟩
      · have hg0 : gk ω = fun _ ↦ (0 : ℝ) := funext fun p ↦ by simp [gk, hω]
        rw [correspondenceSup_apply, hg0, Set.Nonempty.image_const (hφk_ne ω), csSup_singleton]
      · intro x hx s hs l hl
        have hmem : (x, s, l) ∈ ψk ω := by simp [ψk, I_k, hω, hx, hs, hl]
        have hle := le_correspondenceSup_of_mem (hφk_comp ω)
          ((isCaratheodory_iff.mp hgk_car).2 ω).continuousOn
          (a := ⟨(x, s, l), hψk_sub ω hmem⟩) hmem
        simpa [gk, hω, q] using hle
      · obtain ⟨p, hp⟩ := (hmax.2.1 ω).1
        have hmem : p.1 ∈ ψk ω := hp.1
        simp only [ψk, hω, ↓reduceIte, Set.mem_prod] at hmem
        have heq := eq_correspondenceSup_of_mem_argmaxCorrespondence (hφk_comp ω)
          ((isCaratheodory_iff.mp hgk_car).2 ω).continuousOn hp
        refine ⟨p.1.1, hmem.1, p.1.2.1, hmem.2.1, p.1.2.2, hmem.2.2, ?_⟩
        simpa [gk, hω, q] using heq.symm
    choose m hm_meas hm_out hm_in using hstep
    have hsup_eq : randCurvConst f gradF Eproc N0 = fun ω ↦ ⨆ k : ℕ, (m k ω : EReal) := by
      funext ω
      by_cases hω : ω ∈ N0
      · rw [randCurvConst_of_mem hω]
        apply le_antisymm
        · rw [unifCurvConst_def]
          refine iSup_le fun ⟨⟨x, s, l⟩, hl0, hl1⟩ ↦ ?_
          obtain ⟨k, hk⟩ := exists_nat_one_div_lt hl0
          have hk' : ((k : ℝ) + 1)⁻¹ ≤ l := by simpa [one_div] using hk.le
          have hle := (hm_in k ω hω).1 x.1 x.2 s.1 s.2 l ⟨hk', hl1⟩
          exact (EReal.coe_le_coe_iff.mpr hle).trans (le_iSup (fun j : ℕ ↦ (m j ω : EReal)) k)
        · refine iSup_le fun k ↦ ?_
          obtain ⟨x, hx, s, hs, l, hl, hm_eq⟩ := (hm_in k ω hω).2
          rw [hm_eq]
          have hl0 : 0 < l := lt_of_lt_of_le (by positivity) hl.1
          exact curvQuotient_le_unifCurvConst f gradF (Eproc ω) hx hs hl0 hl.2
      · rw [randCurvConst_of_notMem hω]
        have hzero : (fun k : ℕ ↦ (m k ω : EReal)) = fun _ ↦ (0 : EReal) :=
          funext fun k ↦ by simp [hm_out k ω hω]
        rw [hzero, iSup_const]
    rw [hsup_eq]
    exact Measurable.iSup fun k ↦ (hm_meas k).coe_real_ereal

/-- `REM:adaptedCurvatureConstant` (smoothness bound): if $\nabla f$ is $L_\nabla$-Lipschitz on
$\mathrm{dom}(f)$, then $\mathbf{C}(\omega) \le \mathrm{diam}(\mathbf{E}(\omega))^2 L_\nabla$
for all $\omega \in \Omega$. -/
theorem randCurvConst_le_diam_sq_mul_lipschitz {domF : Set H} {f : H → ℝ} {gradF : H → H}
    (hf : IsC1ConvexOn domF f gradF) {Eproc : Ω → ConvexBody H} {N0 : Set Ω}
    (hN0_sub : N0 ⊆ {ω : Ω | (Eproc ω : Set H) ⊆ domF}) {Lgrad : ℝ} (hLgrad : 0 ≤ Lgrad)
    (hsmooth : ∀ x ∈ domF, ∀ y ∈ domF, ‖gradF x - gradF y‖ ≤ Lgrad * ‖x - y‖) (ω : Ω) :
    randCurvConst f gradF Eproc N0 ω ≤
      (((Metric.diam (Eproc ω : Set H)) ^ 2 * Lgrad : ℝ) : EReal) := by
  by_cases hω : ω ∈ N0
  · rw [randCurvConst_of_mem hω]
    exact unifCurvConst_le_diam_sq_mul_lipschitz hf (hN0_sub hω) hLgrad
      fun x hx y hy ↦ hsmooth x (hN0_sub hω hx) y (hN0_sub hω hy)
  · rw [randCurvConst_of_notMem hω]
    exact EReal.coe_le_coe_iff.mpr (by positivity)

/-- `REM:adaptedLipschitzConstant`: random Lipschitz constant
$\mathbf{L}(\omega) = \mathbf{1}_{N_0}(\omega) \max_{x \in \mathbf{E}(\omega)} \|\nabla f(x)\|$.
-/
def randLipschitzBound (gradF : H → H) (Eproc : Ω → ConvexBody H) (N0 : Set Ω) (ω : Ω) : ℝ := by
  classical
  exact if ω ∈ N0 then lipschitzBound gradF (Eproc ω) else 0

/-- Evaluation of `randLipschitzBound` when $\omega \in N_0$. -/
@[simp]
theorem randLipschitzBound_of_mem {gradF : H → H} {Eproc : Ω → ConvexBody H} {N0 : Set Ω}
    {ω : Ω} (hω : ω ∈ N0) :
    randLipschitzBound gradF Eproc N0 ω = lipschitzBound gradF (Eproc ω) := by
  classical
  simp [randLipschitzBound, hω]

/-- Evaluation of `randLipschitzBound` when $\omega \notin N_0$. -/
@[simp]
theorem randLipschitzBound_of_notMem {gradF : H → H} {Eproc : Ω → ConvexBody H} {N0 : Set Ω}
    {ω : Ω} (hω : ω ∉ N0) :
    randLipschitzBound gradF Eproc N0 ω = 0 := by
  classical
  simp [randLipschitzBound, hω]

/-- Nonnegativity of `randLipschitzBound`. -/
theorem randLipschitzBound_nonneg (gradF : H → H) (Eproc : Ω → ConvexBody H) (N0 : Set Ω)
    (ω : Ω) : 0 ≤ randLipschitzBound gradF Eproc N0 ω := by
  by_cases hω : ω ∈ N0
  · rw [randLipschitzBound_of_mem hω]; exact lipschitzBound_nonneg gradF (Eproc ω)
  · rw [randLipschitzBound_of_notMem hω]

/-- `REM:adaptedLipschitzConstant` (Appendix B.2): measurability of the random Lipschitz constant
$\mathbf{L} : \Omega \to \mathbb{R}$. -/
theorem measurable_randLipschitzBound [MeasurableSpace Ω] [CompleteSpace H] [SeparableSpace H]
    [MeasurableSpace H] [BorelSpace H]
    [MeasurableSpace (ConvexBody H)] [BorelSpace (ConvexBody H)]
    {domF : Set H} {gradF : H → H} (hdom : IsClosed domF) (hgrad : ContinuousOn gradF domF)
    {Eproc : Ω → ConvexBody H} (hE : Measurable Eproc) {N0 : Set Ω} (hN0 : MeasurableSet N0)
    (hN0_sub : N0 ⊆ {ω : Ω | (Eproc ω : Set H) ⊆ domF}) :
    Measurable (randLipschitzBound gradF Eproc N0) := by
  classical
  rcases N0.eq_empty_or_nonempty with rfl | ⟨ω0, hω0⟩
  · have heq : randLipschitzBound gradF Eproc ∅ = fun _ ↦ 0 := funext fun _ ↦ by simp
    rw [heq]; exact measurable_const
  · obtain ⟨y0, hy0E⟩ := (Eproc ω0).nonempty
    have hy0 : y0 ∈ domF := hN0_sub hω0 hy0E
    have : CompleteSpace domF := hdom.isComplete.completeSpace_coe
    let ψ : Ω → Set H := fun ω ↦ if ω ∈ N0 then (Eproc ω : Set H) else {y0}
    have hψ_sub : ∀ ω, ψ ω ⊆ domF := fun ω x hx ↦ by
      by_cases hω : ω ∈ N0
      · simp only [ψ, hω, ↓reduceIte] at hx; exact hN0_sub hω hx
      · simp only [ψ, hω, ↓reduceIte, Set.mem_singleton_iff] at hx; exact hx ▸ hy0
    have hψ_meas : IsWeaklyMeasurable ψ :=
      isWeaklyMeasurable_ite_const
        ((measurable_convexBody_iff_isWeaklyMeasurable Eproc).mp hE) hN0 {y0}
    let φ : Ω → Set domF := fun ω ↦ (Subtype.val : domF → H) ⁻¹' ψ ω
    have hφ_ne : ∀ ω, (φ ω).Nonempty := fun ω ↦ by
      by_cases hω : ω ∈ N0
      · obtain ⟨x, hx⟩ := (Eproc ω).nonempty
        exact ⟨⟨x, hN0_sub hω hx⟩, by simp [φ, ψ, hω, hx]⟩
      · exact ⟨⟨y0, hy0⟩, by simp [φ, ψ, hω]⟩
    have hφ_comp : ∀ ω, IsCompact (φ ω) := fun ω ↦
      isCompact_preimage_subtype (by
        by_cases hω : ω ∈ N0
        · simp only [ψ, hω, ↓reduceIte]; exact (Eproc ω).isCompact
        · simp only [ψ, hω, ↓reduceIte]; exact isCompact_singleton) (hψ_sub ω)
    let g : Ω → domF → ℝ := fun ω x ↦ if ω ∈ N0 then ‖gradF x.1‖ else 0
    have hgrad_dom : Continuous (fun x : domF ↦ ‖gradF x.1‖) :=
      (continuousOn_iff_continuous_domRestrict.mp hgrad).norm
    have hg_car : IsCaratheodory g :=
      isCaratheodory_iff.mpr
        ⟨fun _ ↦ Measurable.ite hN0 measurable_const measurable_const,
          fun ω ↦ by
            by_cases hω : ω ∈ N0
            · have : g ω = fun x : domF ↦ ‖gradF x.1‖ := funext fun _ ↦ by simp [g, hω]
              rw [this]; exact hgrad_dom
            · have : g ω = fun _ ↦ 0 := funext fun _ ↦ by simp [g, hω]
              rw [this]; exact continuous_const⟩
    have hm_meas : Measurable (correspondenceSup φ g) :=
      (measurableMaximumTheorem hφ_ne hφ_comp
        (isWeaklyMeasurable_preimage_subtype hψ_meas hψ_sub) hg_car).1
    have heq : randLipschitzBound gradF Eproc N0 = correspondenceSup φ g := by
      funext ω
      by_cases hω : ω ∈ N0
      · rw [randLipschitzBound_of_mem hω, lipschitzBound_def, correspondenceSup_apply]
        have himg : g ω '' φ ω = Set.range (fun x : Eproc ω ↦ ‖gradF x.1‖) := by
          ext r
          simp only [Set.mem_image, Set.mem_range, φ, ψ, g, hω, ↓reduceIte, Set.mem_preimage]
          exact ⟨fun ⟨x, hxE, hr⟩ ↦ ⟨⟨x.1, hxE⟩, hr⟩,
            fun ⟨x, hr⟩ ↦ ⟨⟨x.1, hN0_sub hω x.2⟩, x.2, hr⟩⟩
        rw [himg, sSup_range]
      · have hg0 : g ω = fun _ ↦ (0 : ℝ) := funext fun _ ↦ by simp [g, hω]
        rw [randLipschitzBound_of_notMem hω, correspondenceSup_apply, hg0,
          Set.Nonempty.image_const (hφ_ne ω), csSup_singleton]
    rwa [heq]

/-- `REM:adaptedLipschitzConstant`: on $N_0$, $f$ is Lipschitz continuous on $\mathbf{E}(\omega)$
with constant $\mathbf{L}(\omega)$. -/
theorem abs_sub_le_randLipschitzBound {domF : Set H} {f : H → ℝ} {gradF : H → H}
    (hf : IsC1ConvexOn domF f gradF) {Eproc : Ω → ConvexBody H} {N0 : Set Ω}
    (hN0_sub : N0 ⊆ {ω : Ω | (Eproc ω : Set H) ⊆ domF}) {ω : Ω} (hω : ω ∈ N0)
    {x y : H} (hx : x ∈ Eproc ω) (hy : y ∈ Eproc ω) :
    |f y - f x| ≤ randLipschitzBound gradF Eproc N0 ω * ‖y - x‖ := by
  rw [randLipschitzBound_of_mem hω]
  exact abs_sub_le_lipschitzBound hf (hN0_sub hω) hx hy

/-- Probabilistic Lipschitz guarantee of `REM:adaptedLipschitzConstant` ($\ge 1 - \varepsilon_0$).
-/
theorem prob_lipschitz_on_Eproc_ge [MeasurableSpace Ω] {P : Measure Ω}
    {domF : Set H} {f : H → ℝ} {gradF : H → H} (hf : IsC1ConvexOn domF f gradF)
    {Eproc : Ω → ConvexBody H} {N0 : Set Ω} {ε₀ : ℝ}
    (hN0_sub : N0 ⊆ {ω : Ω | (Eproc ω : Set H) ⊆ domF})
    (hP : ENNReal.ofReal (1 - ε₀) ≤ P N0) :
    ENNReal.ofReal (1 - ε₀) ≤
      P {ω : Ω | ∀ x ∈ Eproc ω, ∀ y ∈ Eproc ω,
        |f y - f x| ≤ randLipschitzBound gradF Eproc N0 ω * ‖y - x‖} :=
  hP.trans (measure_mono fun _ hω _ hx _ hy ↦
    abs_sub_le_randLipschitzBound hf hN0_sub hω hx hy)

end RandomAnalysisTools

section OneStepBounds

variable {Ω H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Unconditional `EReal` quadratic curvature upper bound on any convex body $E$ (valid even when
`unifCurvConst f gradF E = ⊤`). -/
theorem curv_quad_bound_ereal (f : H → ℝ) (gradF : H → H) (E : ConvexBody H)
    {x s : H} (hx : x ∈ E) (hs : s ∈ E) {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    ((f (x + l • (s - x)) - f x : ℝ) : EReal) ≤
      ((l * ⟪s - x, gradF x⟫ : ℝ) : EReal) +
        unifCurvConst f gradF E * (((l ^ 2 / 2 : ℝ) : EReal)) := by
  rcases eq_or_lt_of_le hl0 with rfl | hlpos
  · simp
  · match hC : unifCurvConst f gradF E with
    | ⊥ =>
      exfalso
      have h0 := unifCurvConst_nonneg f gradF E
      rw [hC] at h0
      exact not_lt_of_ge h0 (EReal.bot_lt_coe 0)
    | ⊤ =>
      have hl2 : (0 : ℝ) < l ^ 2 / 2 := by positivity
      rw [EReal.top_mul_coe_of_pos hl2, EReal.coe_add_top]
      exact le_top
    | (C : ℝ) =>
      have hle := curv_quad_bound_of_le (le_of_eq hC) hx hs hl0 hl1
      rw [← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith

private lemma inner_sub_le_neg_suboptGap_add {D D' E : ConvexBody H} {gradF : H → H}
    (hgrad : ContinuousOn gradF (E : Set H))
    (hD'E : (D' : Set H) ⊆ (E : Set H)) {A : Set Ω} {Xproc : ℕ → Ω → H} {n : ℕ} {ω : Ω}
    (hω : ω ∈ A) (hxE : Xproc n ω ∈ E) {s gApprox : H} (hsD' : s ∈ D')
    (hopt : ∀ y ∈ D', ⟪s, gApprox⟫ ≤ ⟪y, gApprox⟫) :
    ⟪s - Xproc n ω, gradF (Xproc n ω)⟫ ≤
      -suboptGap D gradF A Xproc n ω + dist D' D * lipschitzBound gradF E +
        2 * Metric.diam (E : Set H) * ‖gApprox - gradF (Xproc n ω)‖ := by
  set x := Xproc n ω
  set Δ := Metric.diam (E : Set H)
  obtain ⟨sStar, hsStarD, hsStar_eq⟩ := exists_attains_suboptGap (D := D) (gradF := gradF)
    (Xproc := Xproc) (n := n) hω
  obtain ⟨u, huD', hsu⟩ := D'.isCompact.exists_infDist_eq_dist D'.nonempty sStar
  have huE : u ∈ E := hD'E huD'
  have hsE : s ∈ E := hD'E hsD'
  have hsu_le : ‖u - sStar‖ ≤ dist D' D := by
    rw [← dist_eq_norm, dist_comm, ← hsu, ← hausdorffDist_convexBody_eq_dist,
      Metric.hausdorffDist_comm]
    exact Metric.infDist_le_hausdorffDist_of_mem hsStarD ConvexBody.hausdorffEDist_ne_top
  have hsx_le : ‖s - x‖ ≤ Δ := by
    rw [← dist_eq_norm]; exact Metric.dist_le_diam_of_mem E.isCompact.isBounded hsE hxE
  have hux_le : ‖u - x‖ ≤ Δ := by
    rw [← dist_eq_norm]; exact Metric.dist_le_diam_of_mem E.isCompact.isBounded huE hxE
  have hstep1 : ⟪s - x, gradF x⟫ ≤ ⟪s - x, gApprox⟫ + Δ * ‖gApprox - gradF x‖ := by
    have hsplit : ⟪s - x, gradF x⟫ = ⟪s - x, gApprox⟫ - ⟪s - x, gApprox - gradF x⟫ := by
      rw [inner_sub_right]; ring
    have hcs : |⟪s - x, gApprox - gradF x⟫| ≤ Δ * ‖gApprox - gradF x‖ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hsx_le (norm_nonneg _))
    linarith [(abs_le.mp hcs).1]
  have hstep2 : ⟪s - x, gApprox⟫ ≤ ⟪u - x, gApprox⟫ := by
    rw [inner_sub_left, inner_sub_left]; linarith [hopt u huD']
  have hstep3 : ⟪u - x, gApprox⟫ ≤ ⟪u - x, gradF x⟫ + Δ * ‖gApprox - gradF x‖ := by
    have hsplit : ⟪u - x, gApprox⟫ = ⟪u - x, gradF x⟫ + ⟪u - x, gApprox - gradF x⟫ := by
      rw [inner_sub_right]; ring
    have hcs : |⟪u - x, gApprox - gradF x⟫| ≤ Δ * ‖gApprox - gradF x‖ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hux_le (norm_nonneg _))
    linarith [(abs_le.mp hcs).2]
  have hstep4 : ⟪u - x, gradF x⟫ ≤
      -suboptGap D gradF A Xproc n ω + dist D' D * lipschitzBound gradF E := by
    have hsplit : ⟪u - x, gradF x⟫ = ⟪sStar - x, gradF x⟫ + ⟪u - sStar, gradF x⟫ := by
      rw [← inner_add_left, show (sStar - x) + (u - sStar) = u - x by abel]
    have hneg : ⟪sStar - x, gradF x⟫ = -suboptGap D gradF A Xproc n ω := by
      rw [← hsStar_eq, ← inner_neg_left, neg_sub]
    have hgn : ‖gradF x‖ ≤ lipschitzBound gradF E := norm_grad_le_lipschitzBound hgrad hxE
    have hcs : ⟪u - sStar, gradF x⟫ ≤ dist D' D * lipschitzBound gradF E :=
      (real_inner_le_norm _ _).trans (mul_le_mul hsu_le hgn (norm_nonneg _) dist_nonneg)
    linarith
  linarith

/-- `LEM:upperBoundIterationDifference` (sharper gradient-distance real form, finite curvature). -/
theorem upperBoundIterationDifference_gradDist_real [MeasurableSpace Ω] [MeasurableSpace H]
    {domF : Set H} {f : H → ℝ} {gradF : H → H} (hf : IsC1ConvexOn domF f gradF)
    {Dproc : ℕ → Ω → ConvexBody H} {D E : ConvexBody H} {Fproc : ℕ → Ω → C1Convex E}
    {X0 : Ω → H} (hEdom : (E : Set H) ⊆ domF) (run : StochasticFWRun Dproc E Fproc X0)
    {C : ℝ} (hC : unifCurvConst f gradF E ≤ (C : EReal))
    {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (n : ℕ) {ω : Ω} (hω : ω ∈ eventN Dproc E X0) :
    f (run.Xproc n ω + l • (run.Sproc (n + 1) ω - run.Xproc n ω)) - f (run.Xproc n ω) ≤
      -suboptGap D gradF (eventN Dproc E X0) run.Xproc n ω * l +
      (dist (Dproc (n + 1) ω) D * lipschitzBound gradF E +
        2 * Metric.diam (E : Set H) *
          gradDist (Fproc (n + 1) ω) (hf.restrictToConvexBody hEdom)) * l +
      (C / 2) * l ^ 2 := by
  have hxE := run.X_mem_E n ω hω
  have hcurv := curv_quad_bound_of_le hC hxE (run.S_mem_E n hω) hl0 hl1
  have hinner := inner_sub_le_neg_suboptGap_add (D := D) (hf.continuousOn_grad.mono hEdom)
    ((mem_eventN_iff.mp hω).1 n) hω hxE (run.S_mem_D n ω) (run.S_optim n ω hω)
  have herr : ‖(Fproc (n + 1) ω).grad ⟨run.Xproc n ω, hxE⟩ - gradF (run.Xproc n ω)‖ ≤
      gradDist (Fproc (n + 1) ω) (hf.restrictToConvexBody hEdom) := by
    simpa only [IsC1ConvexOn.restrictToConvexBody_grad] using
      norm_grad_sub_le_gradDist (Fproc (n + 1) ω) (hf.restrictToConvexBody hEdom)
        ⟨run.Xproc n ω, hxE⟩
  have hΔ : 0 ≤ Metric.diam (E : Set H) := Metric.diam_nonneg
  have hinner' : ⟪run.Sproc (n + 1) ω - run.Xproc n ω, gradF (run.Xproc n ω)⟫ ≤
      -suboptGap D gradF (eventN Dproc E X0) run.Xproc n ω +
        dist (Dproc (n + 1) ω) D * lipschitzBound gradF E +
        2 * Metric.diam (E : Set H) *
          gradDist (Fproc (n + 1) ω) (hf.restrictToConvexBody hEdom) := by
    have h2 : 2 * Metric.diam (E : Set H) *
          ‖(Fproc (n + 1) ω).grad ⟨run.Xproc n ω, hxE⟩ - gradF (run.Xproc n ω)‖ ≤
        2 * Metric.diam (E : Set H) *
          gradDist (Fproc (n + 1) ω) (hf.restrictToConvexBody hEdom) :=
      mul_le_mul_of_nonneg_left herr (by linarith)
    linarith
  have hmul := mul_le_mul_of_nonneg_left hinner' hl0
  linarith

/-- `LEM:upperBoundIterationDifference` (`EQ:upperBoundIterationDifference`, real form with
$C^1$ supremum distance $\|\mathbf{F}_{n+1} - f\|_\infty$ and finite curvature). -/
theorem upperBoundIterationDifference_real [MeasurableSpace Ω] [MeasurableSpace H]
    {domF : Set H} {f : H → ℝ} {gradF : H → H} (hf : IsC1ConvexOn domF f gradF)
    {Dproc : ℕ → Ω → ConvexBody H} {D E : ConvexBody H} {Fproc : ℕ → Ω → C1Convex E}
    {X0 : Ω → H} (hEdom : (E : Set H) ⊆ domF) (run : StochasticFWRun Dproc E Fproc X0)
    {C : ℝ} (hC : unifCurvConst f gradF E ≤ (C : EReal))
    {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (n : ℕ) {ω : Ω} (hω : ω ∈ eventN Dproc E X0) :
    f (run.Xproc n ω + l • (run.Sproc (n + 1) ω - run.Xproc n ω)) - f (run.Xproc n ω) ≤
      -suboptGap D gradF (eventN Dproc E X0) run.Xproc n ω * l +
      (dist (Dproc (n + 1) ω) D * lipschitzBound gradF E +
        2 * Metric.diam (E : Set H) *
          dist (Fproc (n + 1) ω) (hf.restrictToConvexBody hEdom)) * l +
      (C / 2) * l ^ 2 := by
  have h := upperBoundIterationDifference_gradDist_real (D := D) hf hEdom run hC hl0 hl1 n hω
  have hgd := gradDist_le_dist (Fproc (n + 1) ω) (hf.restrictToConvexBody hEdom)
  have hΔ : 0 ≤ Metric.diam (E : Set H) := Metric.diam_nonneg
  have hstep : 2 * Metric.diam (E : Set H) *
        gradDist (Fproc (n + 1) ω) (hf.restrictToConvexBody hEdom) * l ≤
      2 * Metric.diam (E : Set H) *
        dist (Fproc (n + 1) ω) (hf.restrictToConvexBody hEdom) * l :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgd (by linarith)) hl0
  linarith

/-- `LEM:upperBoundIterationDifference` (unconditional `EReal` gradient-distance form). -/
theorem upperBoundIterationDifference_gradDist_ereal [MeasurableSpace Ω] [MeasurableSpace H]
    {domF : Set H} {f : H → ℝ} {gradF : H → H} (hf : IsC1ConvexOn domF f gradF)
    {Dproc : ℕ → Ω → ConvexBody H} {D E : ConvexBody H} {Fproc : ℕ → Ω → C1Convex E}
    {X0 : Ω → H} (hEdom : (E : Set H) ⊆ domF) (run : StochasticFWRun Dproc E Fproc X0)
    {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (n : ℕ) {ω : Ω} (hω : ω ∈ eventN Dproc E X0) :
    ((f (run.Xproc n ω + l • (run.Sproc (n + 1) ω - run.Xproc n ω)) - f (run.Xproc n ω) : ℝ) :
      EReal) ≤
      ((-suboptGap D gradF (eventN Dproc E X0) run.Xproc n ω * l +
        (dist (Dproc (n + 1) ω) D * lipschitzBound gradF E +
          2 * Metric.diam (E : Set H) *
            gradDist (Fproc (n + 1) ω) (hf.restrictToConvexBody hEdom)) * l : ℝ) : EReal) +
      unifCurvConst f gradF E * (((l ^ 2 / 2 : ℝ) : EReal)) := by
  have hxE := run.X_mem_E n ω hω
  have hcurv := curv_quad_bound_ereal f gradF E hxE (run.S_mem_E n hω) hl0 hl1
  have hinner := inner_sub_le_neg_suboptGap_add (D := D) (hf.continuousOn_grad.mono hEdom)
    ((mem_eventN_iff.mp hω).1 n) hω hxE (run.S_mem_D n ω) (run.S_optim n ω hω)
  have herr : ‖(Fproc (n + 1) ω).grad ⟨run.Xproc n ω, hxE⟩ - gradF (run.Xproc n ω)‖ ≤
      gradDist (Fproc (n + 1) ω) (hf.restrictToConvexBody hEdom) := by
    simpa only [IsC1ConvexOn.restrictToConvexBody_grad] using
      norm_grad_sub_le_gradDist (Fproc (n + 1) ω) (hf.restrictToConvexBody hEdom)
        ⟨run.Xproc n ω, hxE⟩
  have hΔ : 0 ≤ Metric.diam (E : Set H) := Metric.diam_nonneg
  have hlin : l * ⟪run.Sproc (n + 1) ω - run.Xproc n ω, gradF (run.Xproc n ω)⟫ ≤
      -suboptGap D gradF (eventN Dproc E X0) run.Xproc n ω * l +
      (dist (Dproc (n + 1) ω) D * lipschitzBound gradF E +
        2 * Metric.diam (E : Set H) *
          gradDist (Fproc (n + 1) ω) (hf.restrictToConvexBody hEdom)) * l := by
    have h1 : ⟪run.Sproc (n + 1) ω - run.Xproc n ω, gradF (run.Xproc n ω)⟫ ≤
        -suboptGap D gradF (eventN Dproc E X0) run.Xproc n ω +
        dist (Dproc (n + 1) ω) D * lipschitzBound gradF E +
        2 * Metric.diam (E : Set H) *
          gradDist (Fproc (n + 1) ω) (hf.restrictToConvexBody hEdom) := by
      have h2 := mul_le_mul_of_nonneg_left herr
        (by linarith : (0 : ℝ) ≤ 2 * Metric.diam (E : Set H))
      linarith
    have hmul := mul_le_mul_of_nonneg_left h1 hl0
    linarith
  exact hcurv.trans (add_le_add_left (EReal.coe_le_coe_iff.mpr hlin) _)

/-- `LEM:upperBoundIterationDifference` (unconditional `EReal` form matching
`EQ:upperBoundIterationDifference`). -/
theorem upperBoundIterationDifference_ereal [MeasurableSpace Ω] [MeasurableSpace H]
    {domF : Set H} {f : H → ℝ} {gradF : H → H} (hf : IsC1ConvexOn domF f gradF)
    {Dproc : ℕ → Ω → ConvexBody H} {D E : ConvexBody H} {Fproc : ℕ → Ω → C1Convex E}
    {X0 : Ω → H} (hEdom : (E : Set H) ⊆ domF) (run : StochasticFWRun Dproc E Fproc X0)
    {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (n : ℕ) {ω : Ω} (hω : ω ∈ eventN Dproc E X0) :
    ((f (run.Xproc n ω + l • (run.Sproc (n + 1) ω - run.Xproc n ω)) - f (run.Xproc n ω) : ℝ) :
      EReal) ≤
      ((-suboptGap D gradF (eventN Dproc E X0) run.Xproc n ω * l +
        (dist (Dproc (n + 1) ω) D * lipschitzBound gradF E +
          2 * Metric.diam (E : Set H) *
            dist (Fproc (n + 1) ω) (hf.restrictToConvexBody hEdom)) * l : ℝ) : EReal) +
      unifCurvConst f gradF E * (((l ^ 2 / 2 : ℝ) : EReal)) := by
  have h := upperBoundIterationDifference_gradDist_ereal (D := D) hf hEdom run hl0 hl1 n hω
  have hgd := gradDist_le_dist (Fproc (n + 1) ω) (hf.restrictToConvexBody hEdom)
  have hΔ : 0 ≤ Metric.diam (E : Set H) := Metric.diam_nonneg
  have hstep : 2 * Metric.diam (E : Set H) *
        gradDist (Fproc (n + 1) ω) (hf.restrictToConvexBody hEdom) * l ≤
      2 * Metric.diam (E : Set H) *
        dist (Fproc (n + 1) ω) (hf.restrictToConvexBody hEdom) * l :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgd (by linarith)) hl0
  exact h.trans (add_le_add_left (EReal.coe_le_coe_iff.mpr (by linarith)) _)

/-- Probabilistic form of `LEM:upperBoundIterationDifference` ($\ge 1 - \varepsilon$). -/
theorem prob_upperBoundIterationDifference_ge [MeasurableSpace Ω] [MeasurableSpace H]
    {P : Measure Ω} {domF : Set H} {f : H → ℝ} {gradF : H → H} (hf : IsC1ConvexOn domF f gradF)
    {Dproc : ℕ → Ω → ConvexBody H} {D E : ConvexBody H} {Fproc : ℕ → Ω → C1Convex E}
    {X0 : Ω → H} {ε : ℝ} (hExt : AssumpUnifDomainExt P Dproc D E domF ε)
    (hX0_ae : ∀ᵐ ω ∂P, X0 ω ∈ (E : Set H)) (run : StochasticFWRun Dproc E Fproc X0)
    {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    ENNReal.ofReal (1 - ε) ≤
      P {ω : Ω | ∀ n : ℕ,
        ((f (run.Xproc n ω + l • (run.Sproc (n + 1) ω - run.Xproc n ω)) -
          f (run.Xproc n ω) : ℝ) : EReal) ≤
          ((-suboptGap D gradF (eventN Dproc E X0) run.Xproc n ω * l +
            (dist (Dproc (n + 1) ω) D * lipschitzBound gradF E +
              2 * Metric.diam (E : Set H) *
                dist (Fproc (n + 1) ω) (hf.restrictToConvexBody hExt.E_subset_domF)) * l : ℝ) :
              EReal) +
          unifCurvConst f gradF E * (((l ^ 2 / 2 : ℝ) : EReal))} :=
  (prob_eventN_ge hExt hX0_ae).trans (measure_mono fun _ hω n ↦
    upperBoundIterationDifference_ereal hf hExt.E_subset_domF run hl0 hl1 n hω)

/-- `REM:iterationDistanceUpperBoundKnownObjective` (real form when
$\mathbf{C}(\omega) \le C$). -/
theorem upperBoundIterationDifference_knownObj_real [MeasurableSpace Ω] [MeasurableSpace H]
    {domF : Set H} {f : H → ℝ} {gradF : H → H} (hf : IsC1ConvexOn domF f gradF)
    {Dproc : ℕ → Ω → ConvexBody H} {D : ConvexBody H} {Eproc : Ω → ConvexBody H} {X0 : Ω → H}
    (run : KnownObjFWRun Dproc D Eproc domF gradF X0)
    {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (n : ℕ) {ω : Ω}
    (hω : ω ∈ eventN0 Dproc D Eproc domF X0) {C : ℝ}
    (hC : randCurvConst f gradF Eproc (eventN0 Dproc D Eproc domF X0) ω ≤ (C : EReal)) :
    f (run.Xproc n ω + l • (run.Sproc (n + 1) ω - run.Xproc n ω)) - f (run.Xproc n ω) ≤
      -suboptGap D gradF (eventN0 Dproc D Eproc domF X0) run.Xproc n ω * l +
      dist (Dproc (n + 1) ω) D *
        randLipschitzBound gradF Eproc (eventN0 Dproc D Eproc domF X0) ω * l +
      (C / 2) * l ^ 2 := by
  have hEdom : (Eproc ω : Set H) ⊆ domF := (mem_eventN0_iff.mp hω).2.2.1
  rw [randCurvConst_of_mem hω] at hC
  have hcurv := curv_quad_bound_of_le hC (run.X_mem_Eproc n ω hω) (run.S_mem_Eproc n hω) hl0 hl1
  have hinner := inner_sub_le_neg_suboptGap_add (D := D) (hf.continuousOn_grad.mono hEdom)
    ((mem_eventN0_iff.mp hω).1 n) hω (run.X_mem_Eproc n ω hω) (run.S_mem_D n ω)
    (run.S_optim n ω hω)
  simp only [sub_self, norm_zero, mul_zero, add_zero] at hinner
  rw [randLipschitzBound_of_mem hω]
  nlinarith

/-- `REM:iterationDistanceUpperBoundKnownObjective` (`EQ:upperBoundIterationDifferenceAdapted`,
unconditional `EReal` form). -/
theorem upperBoundIterationDifference_knownObj_ereal [MeasurableSpace Ω] [MeasurableSpace H]
    {domF : Set H} {f : H → ℝ} {gradF : H → H} (hf : IsC1ConvexOn domF f gradF)
    {Dproc : ℕ → Ω → ConvexBody H} {D : ConvexBody H} {Eproc : Ω → ConvexBody H} {X0 : Ω → H}
    (run : KnownObjFWRun Dproc D Eproc domF gradF X0)
    {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (n : ℕ) {ω : Ω}
    (hω : ω ∈ eventN0 Dproc D Eproc domF X0) :
    ((f (run.Xproc n ω + l • (run.Sproc (n + 1) ω - run.Xproc n ω)) - f (run.Xproc n ω) : ℝ) :
      EReal) ≤
      ((-suboptGap D gradF (eventN0 Dproc D Eproc domF X0) run.Xproc n ω * l +
        dist (Dproc (n + 1) ω) D *
          randLipschitzBound gradF Eproc (eventN0 Dproc D Eproc domF X0) ω * l : ℝ) : EReal) +
      randCurvConst f gradF Eproc (eventN0 Dproc D Eproc domF X0) ω * (((l ^ 2 / 2 : ℝ) : EReal))
    := by
  have hEdom : (Eproc ω : Set H) ⊆ domF := (mem_eventN0_iff.mp hω).2.2.1
  have hcurv := curv_quad_bound_ereal f gradF (Eproc ω) (run.X_mem_Eproc n ω hω)
    (run.S_mem_Eproc n hω) hl0 hl1
  have hinner := inner_sub_le_neg_suboptGap_add (D := D) (hf.continuousOn_grad.mono hEdom)
    ((mem_eventN0_iff.mp hω).1 n) hω (run.X_mem_Eproc n ω hω) (run.S_mem_D n ω)
    (run.S_optim n ω hω)
  simp only [sub_self, norm_zero, mul_zero, add_zero] at hinner
  rw [randCurvConst_of_mem hω, randLipschitzBound_of_mem hω]
  have hlin : l * ⟪run.Sproc (n + 1) ω - run.Xproc n ω, gradF (run.Xproc n ω)⟫ ≤
      -suboptGap D gradF (eventN0 Dproc D Eproc domF X0) run.Xproc n ω * l +
        dist (Dproc (n + 1) ω) D * lipschitzBound gradF (Eproc ω) * l := by
    have hmul := mul_le_mul_of_nonneg_left hinner hl0
    linarith
  exact hcurv.trans (add_le_add_left (EReal.coe_le_coe_iff.mpr hlin) _)

/-- Probabilistic form of `REM:iterationDistanceUpperBoundKnownObjective` ($\ge 1 - \varepsilon_0$).
-/
theorem prob_upperBoundIterationDifference_knownObj_ge [MeasurableSpace Ω] [MeasurableSpace H]
    {P : Measure Ω} {domF : Set H} {f : H → ℝ} {gradF : H → H} (hf : IsC1ConvexOn domF f gradF)
    {Dproc : ℕ → Ω → ConvexBody H} {D : ConvexBody H} {Eproc : Ω → ConvexBody H} {X0 : Ω → H}
    {ε₀ : ℝ} (hN0Plus : ENNReal.ofReal (1 - ε₀) ≤ P (eventN0Plus Dproc D Eproc domF))
    (hX0_ae : ∀ᵐ ω ∂P, X0 ω ∈ (Eproc ω : Set H))
    (run : KnownObjFWRun Dproc D Eproc domF gradF X0) {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    ENNReal.ofReal (1 - ε₀) ≤
      P {ω : Ω | ∀ n : ℕ,
        ((f (run.Xproc n ω + l • (run.Sproc (n + 1) ω - run.Xproc n ω)) -
          f (run.Xproc n ω) : ℝ) : EReal) ≤
          ((-suboptGap D gradF (eventN0 Dproc D Eproc domF X0) run.Xproc n ω * l +
            dist (Dproc (n + 1) ω) D *
              randLipschitzBound gradF Eproc (eventN0 Dproc D Eproc domF X0) ω * l : ℝ) : EReal) +
          randCurvConst f gradF Eproc (eventN0 Dproc D Eproc domF X0) ω *
            (((l ^ 2 / 2 : ℝ) : EReal))} :=
  (prob_eventN0_ge hN0Plus hX0_ae).trans (measure_mono fun _ hω n ↦
    upperBoundIterationDifference_knownObj_ereal hf run hl0 hl1 n hω)

/-- `LEM:lowerBoundError` (pointwise): for any convex body $E$ with
$D \subseteq E \subseteq \mathrm{dom}(f)$ and $x \in E$,
$f(x) - \mathrm{P}^\star \ge -h(x, D) L$. -/
theorem lowerBoundError_pointwise {domF : Set H} {f : H → ℝ} {gradF : H → H}
    (hf : IsC1ConvexOn domF f gradF) {D E : ConvexBody H} (hDE : (D : Set H) ⊆ (E : Set H))
    (hEdom : (E : Set H) ⊆ domF) {x : H} (hx : x ∈ E) :
    -Metric.infDist x (D : Set H) * lipschitzBound gradF E ≤ f x - optVal f D := by
  obtain ⟨y, hyD, hxy⟩ := D.isCompact.exists_infDist_eq_dist D.nonempty x
  have hlip := abs_sub_le_lipschitzBound hf hEdom (hDE hyD) hx
  rw [← dist_eq_norm, ← hxy] at hlip
  have hopt := optVal_le_of_mem (hf.continuousOn_val.mono (hDE.trans hEdom)) hyD
  linarith [(abs_le.mp hlip).1]

/-- `LEM:lowerBoundError` (`EQ:lowerBoundError`): on $N$,
$f(\mathbf{X}_n) - \mathrm{P}^\star \ge -h(\mathbf{X}_n, D) L$ for all $n \in \mathbb{N}_0$. -/
theorem lowerBoundError [MeasurableSpace Ω] [MeasurableSpace H]
    {domF : Set H} {f : H → ℝ} {gradF : H → H} (hf : IsC1ConvexOn domF f gradF)
    {Dproc : ℕ → Ω → ConvexBody H} {D E : ConvexBody H} {Fproc : ℕ → Ω → C1Convex E}
    {X0 : Ω → H} (hDE : (D : Set H) ⊆ (E : Set H)) (hEdom : (E : Set H) ⊆ domF)
    (run : StochasticFWRun Dproc E Fproc X0) (n : ℕ) {ω : Ω} (hω : ω ∈ eventN Dproc E X0) :
    -Metric.infDist (run.Xproc n ω) (D : Set H) * lipschitzBound gradF E ≤
      f (run.Xproc n ω) - optVal f D :=
  lowerBoundError_pointwise hf hDE hEdom (run.X_mem_E n ω hω)

/-- Probabilistic form of `LEM:lowerBoundError` ($\ge 1 - \varepsilon$). -/
theorem prob_lowerBoundError_ge [MeasurableSpace Ω] [MeasurableSpace H] {P : Measure Ω}
    {domF : Set H} {f : H → ℝ} {gradF : H → H} (hf : IsC1ConvexOn domF f gradF)
    {Dproc : ℕ → Ω → ConvexBody H} {D E : ConvexBody H} {Fproc : ℕ → Ω → C1Convex E}
    {X0 : Ω → H} {ε : ℝ} (hExt : AssumpUnifDomainExt P Dproc D E domF ε)
    (hX0_ae : ∀ᵐ ω ∂P, X0 ω ∈ (E : Set H)) (run : StochasticFWRun Dproc E Fproc X0) :
    ENNReal.ofReal (1 - ε) ≤
      P {ω : Ω | ∀ n : ℕ,
        -Metric.infDist (run.Xproc n ω) (D : Set H) * lipschitzBound gradF E ≤
          f (run.Xproc n ω) - optVal f D} :=
  (prob_eventN_ge hExt hX0_ae).trans (measure_mono fun _ hω n ↦
    lowerBoundError hf hExt.D_subset_E hExt.E_subset_domF run n hω)

/-- Known-objective counterpart of `LEM:lowerBoundError` on $N_0$:
$f(\mathbf{X}_n) - \mathrm{P}^\star \ge -h(\mathbf{X}_n, D) \mathbf{L}$. -/
theorem lowerBoundError_knownObj [MeasurableSpace Ω] [MeasurableSpace H]
    {domF : Set H} {f : H → ℝ} {gradF : H → H} (hf : IsC1ConvexOn domF f gradF)
    {Dproc : ℕ → Ω → ConvexBody H} {D : ConvexBody H} {Eproc : Ω → ConvexBody H} {X0 : Ω → H}
    (run : KnownObjFWRun Dproc D Eproc domF gradF X0) (n : ℕ) {ω : Ω}
    (hω : ω ∈ eventN0 Dproc D Eproc domF X0) :
    -Metric.infDist (run.Xproc n ω) (D : Set H) *
        randLipschitzBound gradF Eproc (eventN0 Dproc D Eproc domF X0) ω ≤
      f (run.Xproc n ω) - optVal f D := by
  rw [randLipschitzBound_of_mem hω]
  exact lowerBoundError_pointwise hf (mem_eventN0_iff.mp hω).2.1 (mem_eventN0_iff.mp hω).2.2.1
    (run.X_mem_Eproc n ω hω)

/-- Probabilistic known-objective counterpart of `LEM:lowerBoundError` ($\ge 1 - \varepsilon_0$). -/
theorem prob_lowerBoundError_knownObj_ge [MeasurableSpace Ω] [MeasurableSpace H] {P : Measure Ω}
    {domF : Set H} {f : H → ℝ} {gradF : H → H} (hf : IsC1ConvexOn domF f gradF)
    {Dproc : ℕ → Ω → ConvexBody H} {D : ConvexBody H} {Eproc : Ω → ConvexBody H} {X0 : Ω → H}
    {ε₀ : ℝ} (hN0Plus : ENNReal.ofReal (1 - ε₀) ≤ P (eventN0Plus Dproc D Eproc domF))
    (hX0_ae : ∀ᵐ ω ∂P, X0 ω ∈ (Eproc ω : Set H))
    (run : KnownObjFWRun Dproc D Eproc domF gradF X0) :
    ENNReal.ofReal (1 - ε₀) ≤
      P {ω : Ω | ∀ n : ℕ,
        -Metric.infDist (run.Xproc n ω) (D : Set H) *
            randLipschitzBound gradF Eproc (eventN0 Dproc D Eproc domF X0) ω ≤
          f (run.Xproc n ω) - optVal f D} :=
  (prob_eventN0_ge hN0Plus hX0_ae).trans (measure_mono fun _ hω n ↦
    lowerBoundError_knownObj hf run n hω)

end OneStepBounds

end Papers.arxiv_2606_03383
