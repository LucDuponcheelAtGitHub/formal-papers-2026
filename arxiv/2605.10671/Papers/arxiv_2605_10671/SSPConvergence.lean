module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Phalguni Nanda, Zaiwei Chen, "Natural
   Policy Gradient as Doubly Smoothed Policy Iteration: A Bellman-Operator Framework",
   arXiv:2605.10671 (v1), https://arxiv.org/abs/2605.10671. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_10671.SSPWeightedNorm
public import Papers.arxiv_2605_10671.DiscountedMDP
public import PaperLib.Probability.Decision.MarkovDecisionProcess.SoftBellman
public import PaperLib.InformationTheory.Entropy.Shannon

/-!
# Stochastic Shortest Path DSPI and NPG Convergence Analysis

Formalization of Doubly Smoothed Policy Iteration (DSPI) and Natural Policy Gradient (NPG) for
stochastic shortest path (SSP) MDPs: exact DSPI–NPG equivalence, monotonic policy improvement
under both the all-proper assumption and a weaker initial-proper assumption, the weighted
supremum-norm contractive recursion, value-gap translation bounds, and finite-time geometric
convergence rates and iteration complexities.

## Main declarations

- `sspDspiQbar`, `IsSSPDSPIBellman`, `IsSSPDSPIExplicit`, `isSSPDSPIBellman_of_isSSPDSPIExplicit`,
  `isSSPDSPIExplicit_of_isSSPDSPIBellman_reachable`: DSPI algorithm formulations for SSP MDPs.
- `IsSSPNPG`, `isSSPNPG_iff_gibbs`, `sspNpgSeq`, `isSSPNPG_sspNpgSeq`,
  `isSSPDSPIExplicit_of_isSSPNPG`, `isSSPNPG_of_isSSPDSPIExplicit_shannon`,
  `eq_of_isSSPDSPIExplicit_shannon_of_isSSPNPG`,
  `eq_of_isSSPDSPIBellman_shannon_of_isSSPNPG_reachable`: SSP NPG and its exact equivalence with
  SSP DSPI.
- `le_sspQFunc_of_le_sspBellmanQ`, `sspQFunc_le_sspBellmanQ_succ`, `ssp_dspi_qFunc_mono`,
  `sspDspiQbar_le_sspQFunc`: monotonic policy improvement under `AllProper`.
- `sspKappaPrime`, `weightedNorm_sspQStar_sub_sspDspiQbar_succ_le`,
  `weightedNorm_sspQStar_sub_sspDspiQbar_le`, `weightedStateNorm_sspVStar_sub_sspVFunc_le`,
  `weightedStateNorm_sspVStar_sub_sspVFunc_le_norm`, `norm_sspQStar_sub_sspDspiQbar_one_le`:
  weighted contractive recursion and translation bounds.
- `norm_sspVStar_sub_sspVFunc_le_of_isSSPDSPIExplicit_contraction`,
  `ssp_dspi_geometric_convergence`, `ssp_dspi_iteration_complexity_contraction`,
  `ssp_dspi_iteration_complexity`, `norm_sspVStar_sub_sspVFunc_le_of_isSSPNPG_contraction`,
  `ssp_npg_geometric_convergence`, `ssp_npg_iteration_complexity_contraction`,
  `ssp_npg_iteration_complexity`: main finite-time geometric convergence and complexity theorems.
- `ImproperUnboundedCost`, `ProperInitialAssumption`, `isProper_of_sspQFunc_le_sspBellmanQ`,
  `ssp_dspi_proper_and_mono_of_weak`: properness preservation and monotonic improvement under the
  weaker initial-proper assumption.

## Source correspondence

Corresponds to `Paper.tex` (`arXiv:2605.10671v1`):
- Appendix D.1: Natural Policy Gradient for SSP.
- Appendix D.2 (, , `\eqref{eq:DSPI_SSP_explicit}`,
  ): DSPI for SSP and equivalence with NPG.
- Appendix D.3: finite-time convergence and
  iteration complexity of SSP DSPI.
- Appendix D.4: finite-time convergence and
  iteration complexity of SSP NPG.
- Appendix D.5–D.6 (, ,
  , `\eqref{eq:barQ_gap_SSP}`, ,
  `\eqref{eq:final_recursion_SSP}`, , ,
  ): technical proofs and weak-assumption monotonic improvement.

## Formalization Notes

None for the formalized results below; in , policy-sequence equality
with NPG holds unconditionally for `\eqref{eq:DSPI_SSP_explicit}` (`IsSSPDSPIExplicit`) and holds
for  (`IsSSPDSPIBellman`) under non-terminal reachability.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory InformationTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2605_10671

section Helpers
private lemma pmf_sum_toReal_eq_one {ι : Type*} [Fintype ι] (p : PMF ι) :
    ∑ i : ι, (p i).toReal = 1 := by
  have h1 : ∑ i : ι, p i = 1 := by simpa using PMF.tsum_coe p
  rw [← ENNReal.toReal_sum (fun b _ ↦ PMF.apply_ne_top _ b), h1, ENNReal.toReal_one]

private lemma sum_pmf_mul_const {ι : Type*} [Fintype ι] (p : PMF ι) (c : ℝ) :
    ∑ i : ι, (p i).toReal * c = c := by rw [← Finset.sum_mul, pmf_sum_toReal_eq_one, one_mul]

private lemma sum_pmf_mul_le {ι : Type*} [Fintype ι] (p : PMF ι) {f : ι → ℝ} {C : ℝ}
    (hf : ∀ i, f i ≤ C) : ∑ i : ι, (p i).toReal * f i ≤ C :=
  (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hf i)
    ENNReal.toReal_nonneg).trans_eq (sum_pmf_mul_const p C)

private lemma abs_sum_pmf_mul_le {ι : Type*} [Fintype ι] (p : PMF ι) {f : ι → ℝ} {C : ℝ}
    (hf : ∀ i, |f i| ≤ C) : |∑ i : ι, (p i).toReal * f i| ≤ C :=
  (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun i _ ↦ by
    rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_left (hf i) ENNReal.toReal_nonneg).trans_eq
    (sum_pmf_mul_const p C)

private lemma sum_nonTerm_le_sum {S₀ : Type*} [Fintype S₀] [DecidableEq S₀]
    {s_tm : S₀} {f : S₀ → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ c : NonTerm S₀ s_tm, f c.1 ≤ ∑ c : S₀, f c := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun x : S₀ ↦ x ≠ s_tm) f]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun c _ ↦ hf c.1)

private lemma sum_nonTerm_prob_le_one {S₀ A : Type*} [Fintype S₀] [DecidableEq S₀]
    (s_tm : S₀) (P : S₀ → A → PMF S₀) (s : S₀) (a : A) :
    ∑ s' : NonTerm S₀ s_tm, (P s a s'.1).toReal ≤ 1 :=
  (sum_nonTerm_le_sum fun _ ↦ ENNReal.toReal_nonneg).trans_eq (pmf_sum_toReal_eq_one (P s a))

private lemma pi_norm_q_le_iff {α β : Type*} [Fintype α] [Fintype β] {c : ℝ} (hc : 0 ≤ c)
    (Q : α → β → ℝ) : ‖Q‖ ≤ c ↔ ∀ s a, |Q s a| ≤ c := by
  rw [pi_norm_le_iff_of_nonneg hc]
  exact forall_congr' fun _ ↦ by rw [pi_norm_le_iff_of_nonneg hc]; simp [Real.norm_eq_abs]

private lemma abs_q_le_pi_norm {α β : Type*} [Fintype α] [Fintype β] (Q : α → β → ℝ)
    (s : α) (a : β) : |Q s a| ≤ ‖Q‖ :=
  (pi_norm_q_le_iff (norm_nonneg Q) Q).mp le_rfl s a

private lemma abs_v_le_pi_norm {α : Type*} [Fintype α] (v : α → ℝ) (s : α) : |v s| ≤ ‖v‖ := by
  simpa only [Real.norm_eq_abs] using norm_le_pi_norm v s

private lemma bddAbove_smooth_range_aux {A : Type*} [Fintype A] [Nonempty A] {ν : PMF A → ℝ}
    {η : ℝ} (hη : 0 ≤ η) (hν : BddAbove (Set.range ν)) (q : A → ℝ) :
    BddAbove (Set.range fun μ : PMF A ↦ (∑ a : A, (μ a).toReal * q a) + η * ν μ) := by
  obtain ⟨M, hM⟩ := hν
  refine ⟨Finset.univ.sup' Finset.univ_nonempty q + η * M, ?_⟩
  rintro _ ⟨μ, rfl⟩
  have h1 : ∑ a : A, (μ a).toReal * q a ≤ Finset.univ.sup' Finset.univ_nonempty q :=
    sum_pmf_mul_le μ fun a ↦ Finset.le_sup' q (Finset.mem_univ a)
  linarith [mul_le_mul_of_nonneg_left (hM ⟨μ, rfl⟩) hη]
end Helpers

/-! ### 1. SSP DSPI, SSP NPG, and Equivalence -/

section SSPAlgorithms
variable {S₀ A : Type*} [Fintype S₀] [DecidableEq S₀] [Fintype A]
  (s_tm : S₀) (P : S₀ → A → PMF S₀) (r : S₀ → A → ℝ)

/-- Running weighted average of past SSP `Q`-functions in DSPI: `\bar{Q}_0 = 0` and
`\bar{Q}_{k+1} = (1 - \beta_k)\bar{Q}_k + \beta_k Q^{\pi_k}`. -/
def sspDspiQbar (β : ℕ → ℝ) (π : ℕ → NonTerm S₀ s_tm → PMF A) :
    ℕ → NonTerm S₀ s_tm → A → ℝ
  | 0 => 0
  | k + 1 => fun s a ↦
      (1 - β k) * sspDspiQbar β π k s a + β k * sspQFunc s_tm P r (π k) s a

lemma sspDspiQbar_def (β : ℕ → ℝ) (π : ℕ → NonTerm S₀ s_tm → PMF A) :
    sspDspiQbar s_tm P r β π 0 = 0 ∧ ∀ k s a, sspDspiQbar s_tm P r β π (k + 1) s a =
      (1 - β k) * sspDspiQbar s_tm P r β π k s a + β k * sspQFunc s_tm P r (π k) s a :=
  ⟨rfl, fun _ _ _ ↦ rfl⟩

@[simp, grind =]
lemma sspDspiQbar_zero (β : ℕ → ℝ) (π : ℕ → NonTerm S₀ s_tm → PMF A) :
    sspDspiQbar s_tm P r β π 0 = 0 := (rfl)

@[simp, grind =]
lemma sspDspiQbar_apply (β : ℕ → ℝ) (π : ℕ → NonTerm S₀ s_tm → PMF A)
    (k : ℕ) (s : NonTerm S₀ s_tm) (a : A) :
    sspDspiQbar s_tm P r β π (k + 1) s a =
      (1 - β k) * sspDspiQbar s_tm P r β π k s a + β k * sspQFunc s_tm P r (π k) s a := (rfl)
lemma sspDspiQbar_succ (β : ℕ → ℝ) (π : ℕ → NonTerm S₀ s_tm → PMF A) (k : ℕ) :
    sspDspiQbar s_tm P r β π (k + 1) =
      (1 - β k) • sspDspiQbar s_tm P r β π k + β k • sspQFunc s_tm P r (π k) := (rfl)

/-- Bellman-operator formulation of SSP DSPI: `\pi_0(s) \in \arg\max_\mu \nu(\mu)` and
`\widetilde{\mathcal{H}}_{\eta_k}^{\pi_{k+1}}(\bar{Q}_{k+1}) =
\widetilde{\mathcal{H}}_{\eta_k}(\bar{Q}_{k+1})`. -/
def IsSSPDSPIBellman (ν : PMF A → ℝ) (τ : ℝ) (β : ℕ → ℝ)
    (π : ℕ → NonTerm S₀ s_tm → PMF A) : Prop :=
  (∀ (s : NonTerm S₀ s_tm) (μ : PMF A), ν μ ≤ ν (π 0 s)) ∧
    ∀ k : ℕ, sspSmoothBellmanQ s_tm P r ν (dspiEta τ β k) (π (k + 1))
        (sspDspiQbar s_tm P r β π (k + 1)) =
      sspSmoothOptBellmanQ s_tm P r ν (dspiEta τ β k) (sspDspiQbar s_tm P r β π (k + 1))
lemma isSSPDSPIBellman_def (ν : PMF A → ℝ) (τ : ℝ) (β : ℕ → ℝ)
    (π : ℕ → NonTerm S₀ s_tm → PMF A) :
    IsSSPDSPIBellman s_tm P r ν τ β π =
      ((∀ (s : NonTerm S₀ s_tm) (μ : PMF A), ν μ ≤ ν (π 0 s)) ∧
        ∀ k : ℕ, sspSmoothBellmanQ s_tm P r ν (dspiEta τ β k) (π (k + 1))
            (sspDspiQbar s_tm P r β π (k + 1)) =
          sspSmoothOptBellmanQ s_tm P r ν (dspiEta τ β k)
            (sspDspiQbar s_tm P r β π (k + 1))) := (rfl)
@[simp, grind =]
lemma isSSPDSPIBellman_iff (ν : PMF A → ℝ) (τ : ℝ) (β : ℕ → ℝ)
    (π : ℕ → NonTerm S₀ s_tm → PMF A) :
    IsSSPDSPIBellman s_tm P r ν τ β π ↔
      (∀ (s : NonTerm S₀ s_tm) (μ : PMF A), ν μ ≤ ν (π 0 s)) ∧
        ∀ k : ℕ, sspSmoothBellmanQ s_tm P r ν (dspiEta τ β k) (π (k + 1))
            (sspDspiQbar s_tm P r β π (k + 1)) =
          sspSmoothOptBellmanQ s_tm P r ν (dspiEta τ β k)
            (sspDspiQbar s_tm P r β π (k + 1)) := Iff.rfl

/-- Explicit regularized greedy formulation of SSP DSPI. -/
def IsSSPDSPIExplicit (ν : PMF A → ℝ) (τ : ℝ) (β : ℕ → ℝ)
    (π : ℕ → NonTerm S₀ s_tm → PMF A) : Prop :=
  (∀ (s : NonTerm S₀ s_tm) (μ : PMF A), ν μ ≤ ν (π 0 s)) ∧
    ∀ (k : ℕ) (s : NonTerm S₀ s_tm) (μ : PMF A),
      (∑ a : A, (μ a).toReal * sspDspiQbar s_tm P r β π (k + 1) s a) + dspiEta τ β k * ν μ ≤
        (∑ a : A, (π (k + 1) s a).toReal * sspDspiQbar s_tm P r β π (k + 1) s a) +
          dspiEta τ β k * ν (π (k + 1) s)

lemma isSSPDSPIExplicit_def (ν : PMF A → ℝ) (τ : ℝ) (β : ℕ → ℝ)
    (π : ℕ → NonTerm S₀ s_tm → PMF A) :
    IsSSPDSPIExplicit s_tm P r ν τ β π =
      ((∀ (s : NonTerm S₀ s_tm) (μ : PMF A), ν μ ≤ ν (π 0 s)) ∧
        ∀ (k : ℕ) (s : NonTerm S₀ s_tm) (μ : PMF A),
          (∑ a : A, (μ a).toReal * sspDspiQbar s_tm P r β π (k + 1) s a) + dspiEta τ β k * ν μ ≤
            (∑ a : A, (π (k + 1) s a).toReal * sspDspiQbar s_tm P r β π (k + 1) s a) +
              dspiEta τ β k * ν (π (k + 1) s)) := (rfl)

@[simp, grind =]
lemma isSSPDSPIExplicit_iff (ν : PMF A → ℝ) (τ : ℝ) (β : ℕ → ℝ)
    (π : ℕ → NonTerm S₀ s_tm → PMF A) :
    IsSSPDSPIExplicit s_tm P r ν τ β π ↔
      (∀ (s : NonTerm S₀ s_tm) (μ : PMF A), ν μ ≤ ν (π 0 s)) ∧
        ∀ (k : ℕ) (s : NonTerm S₀ s_tm) (μ : PMF A),
          (∑ a : A, (μ a).toReal * sspDspiQbar s_tm P r β π (k + 1) s a) + dspiEta τ β k * ν μ ≤
            (∑ a : A, (π (k + 1) s a).toReal * sspDspiQbar s_tm P r β π (k + 1) s a) +
              dspiEta τ β k * ν (π (k + 1) s) := Iff.rfl

/-- Explicit regularized greedy SSP DSPI satisfies `IsSSPDSPIBellman`. -/
theorem isSSPDSPIBellman_of_isSSPDSPIExplicit [Nonempty A] {ν : PMF A → ℝ} {τ : ℝ} (hτ : 0 ≤ τ)
    {β : ℕ → ℝ} (hβ : ∀ j, β j ≤ 1) (hν : BddAbove (Set.range ν))
    {π : ℕ → NonTerm S₀ s_tm → PMF A} (hdspi : IsSSPDSPIExplicit s_tm P r ν τ β π) :
    IsSSPDSPIBellman s_tm P r ν τ β π := by
  refine ⟨hdspi.1, fun k ↦ ?_⟩
  ext s a; rw [sspSmoothBellmanQ_apply, sspSmoothOptBellmanQ_apply]; congr 1
  refine Finset.sum_congr rfl fun s' _ ↦ congr_arg _ (le_antisymm (α := ℝ) ?_ ?_).symm
  · exact csSup_le ⟨_, ⟨π (k + 1) s', rfl⟩⟩ fun y ⟨μ, hμ⟩ ↦ hμ ▸ hdspi.2 k s' μ
  · exact le_csSup (bddAbove_smooth_range_aux (dspiEta_nonneg hτ hβ k) hν
      (sspDspiQbar s_tm P r β π (k + 1) s')) ⟨π (k + 1) s', rfl⟩

/-- Under non-terminal reachability, `IsSSPDSPIBellman` implies `IsSSPDSPIExplicit`. -/
theorem isSSPDSPIExplicit_of_isSSPDSPIBellman_reachable [Nonempty A] {ν : PMF A → ℝ} {τ : ℝ}
    (hτ : 0 ≤ τ) {β : ℕ → ℝ} (hβ : ∀ j, β j ≤ 1) (hν : BddAbove (Set.range ν))
    {π : ℕ → NonTerm S₀ s_tm → PMF A} (hdspi : IsSSPDSPIBellman s_tm P r ν τ β π)
    (hreach : ∀ s' : NonTerm S₀ s_tm,
      ∃ (s : NonTerm S₀ s_tm) (a : A), 0 < (P s.1 a s'.1).toReal) :
    IsSSPDSPIExplicit s_tm P r ν τ β π := by
  refine ⟨hdspi.1, fun k s' μ ↦ ?_⟩
  obtain ⟨s, a, hP⟩ := hreach s'
  have heq := congrFun (congrFun (hdspi.2 k) s) a
  rw [sspSmoothBellmanQ_apply, sspSmoothOptBellmanQ_apply] at heq
  set f : NonTerm S₀ s_tm → PMF A → ℝ := fun s₁ p ↦
    (∑ a' : A, (p a').toReal * sspDspiQbar s_tm P r β π (k + 1) s₁ a') + dspiEta τ β k * ν p
  have hsum_eq : ∑ s₁ : NonTerm S₀ s_tm, (P s.1 a s₁.1).toReal * f s₁ (π (k + 1) s₁) =
      ∑ s₁ : NonTerm S₀ s_tm, (P s.1 a s₁.1).toReal * sSup (Set.range (f s₁)) :=
    add_left_cancel heq
  have hbdd : ∀ s₁, BddAbove (Set.range (f s₁)) := fun s₁ ↦
    bddAbove_smooth_range_aux (dspiEta_nonneg hτ hβ k) hν (sspDspiQbar s_tm P r β π (k + 1) s₁)
  have hdiff_zero : ∑ s₁ : NonTerm S₀ s_tm, (P s.1 a s₁.1).toReal *
      (sSup (Set.range (f s₁)) - f s₁ (π (k + 1) s₁)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, hsum_eq, sub_self]
  have hs' := ((Finset.sum_eq_zero_iff_of_nonneg fun s₁ _ ↦ mul_nonneg ENNReal.toReal_nonneg
    (sub_nonneg.mpr (le_csSup (hbdd s₁) ⟨π (k + 1) s₁, rfl⟩))).mp hdiff_zero)
    s' (Finset.mem_univ s')
  have hs'_eq : f s' (π (k + 1) s') = sSup (Set.range (f s')) := by
    have := (mul_eq_zero.mp hs').resolve_left hP.ne'; linarith
  exact (le_csSup (hbdd s') ⟨μ, rfl⟩).trans_eq hs'_eq.symm

/-- Natural Policy Gradient (NPG) update predicate for SSP MDPs. -/
def IsSSPNPG (α : ℕ → ℝ) (θ : ℕ → NonTerm S₀ s_tm → A → ℝ)
    (π : ℕ → NonTerm S₀ s_tm → PMF A) : Prop :=
  (∀ (s : NonTerm S₀ s_tm) (μ : PMF A),
      InformationTheory.pmfShannonEntropyReal μ ≤
        InformationTheory.pmfShannonEntropyReal (π 0 s)) ∧
    (θ 0 = 0) ∧ (∀ (k : ℕ) (s : NonTerm S₀ s_tm) (a : A),
      θ (k + 1) s a = θ k s a + α k * sspQFunc s_tm P r (π k) s a) ∧
    (∀ (k : ℕ) (s : NonTerm S₀ s_tm) (μ : PMF A),
      (∑ a : A, (μ a).toReal * θ (k + 1) s a) + InformationTheory.pmfShannonEntropyReal μ ≤
        (∑ a : A, (π (k + 1) s a).toReal * θ (k + 1) s a) +
          InformationTheory.pmfShannonEntropyReal (π (k + 1) s))

lemma isSSPNPG_def (α : ℕ → ℝ) (θ : ℕ → NonTerm S₀ s_tm → A → ℝ)
    (π : ℕ → NonTerm S₀ s_tm → PMF A) :
    IsSSPNPG s_tm P r α θ π =
      ((∀ (s : NonTerm S₀ s_tm) (μ : PMF A), InformationTheory.pmfShannonEntropyReal μ ≤
          InformationTheory.pmfShannonEntropyReal (π 0 s)) ∧ (θ 0 = 0) ∧
        (∀ (k : ℕ) (s : NonTerm S₀ s_tm) (a : A),
          θ (k + 1) s a = θ k s a + α k * sspQFunc s_tm P r (π k) s a) ∧
        (∀ (k : ℕ) (s : NonTerm S₀ s_tm) (μ : PMF A),
          (∑ a : A, (μ a).toReal * θ (k + 1) s a) + InformationTheory.pmfShannonEntropyReal μ ≤
            (∑ a : A, (π (k + 1) s a).toReal * θ (k + 1) s a) +
              InformationTheory.pmfShannonEntropyReal (π (k + 1) s))) := (rfl)

@[simp, grind =]
lemma isSSPNPG_iff (α : ℕ → ℝ) (θ : ℕ → NonTerm S₀ s_tm → A → ℝ)
    (π : ℕ → NonTerm S₀ s_tm → PMF A) :
    IsSSPNPG s_tm P r α θ π ↔
      (∀ (s : NonTerm S₀ s_tm) (μ : PMF A), InformationTheory.pmfShannonEntropyReal μ ≤
          InformationTheory.pmfShannonEntropyReal (π 0 s)) ∧ (θ 0 = 0) ∧
        (∀ (k : ℕ) (s : NonTerm S₀ s_tm) (a : A),
          θ (k + 1) s a = θ k s a + α k * sspQFunc s_tm P r (π k) s a) ∧
        (∀ (k : ℕ) (s : NonTerm S₀ s_tm) (μ : PMF A),
          (∑ a : A, (μ a).toReal * θ (k + 1) s a) + InformationTheory.pmfShannonEntropyReal μ ≤
            (∑ a : A, (π (k + 1) s a).toReal * θ (k + 1) s a) +
              InformationTheory.pmfShannonEntropyReal (π (k + 1) s)) := Iff.rfl

section SSPNPGConstructive
variable [Nonempty A]

/-- Unique Boltzmann–Gibbs characterization of SSP NPG. -/
theorem isSSPNPG_iff_gibbs (α : ℕ → ℝ) (θ : ℕ → NonTerm S₀ s_tm → A → ℝ)
    (π : ℕ → NonTerm S₀ s_tm → PMF A) :
    IsSSPNPG s_tm P r α θ π ↔
      (∀ s : NonTerm S₀ s_tm, π 0 s = PMF.uniformFintype A) ∧ (θ 0 = 0) ∧
      (∀ (k : ℕ) (s : NonTerm S₀ s_tm) (a : A),
        θ (k + 1) s a = θ k s a + α k * sspQFunc s_tm P r (π k) s a) ∧
      (∀ (k : ℕ) (s : NonTerm S₀ s_tm),
        π (k + 1) s = ProbabilityTheory.gibbsPMF 1 (θ (k + 1) s)) := by
  have hinit : ∀ p : PMF A, (∀ μ : PMF A, InformationTheory.pmfShannonEntropyReal μ ≤
      InformationTheory.pmfShannonEntropyReal p) ↔ p = PMF.uniformFintype A := fun p ↦ ⟨fun h ↦ by
    have h1 := h (PMF.uniformFintype A)
    rw [(InformationTheory.pmfShannonEntropyReal_eq_log_card_iff _).mpr rfl] at h1
    exact (InformationTheory.pmfShannonEntropyReal_eq_log_card_iff p).mp
      (le_antisymm (InformationTheory.pmfShannonEntropyReal_le_log_card p) h1),
    fun hp μ ↦ by
      rw [hp, (InformationTheory.pmfShannonEntropyReal_eq_log_card_iff _).mpr rfl]
      exact InformationTheory.pmfShannonEntropyReal_le_log_card μ⟩
  have hstep : ∀ (q : A → ℝ) (p : PMF A), (∀ μ : PMF A,
      (∑ a : A, (μ a).toReal * q a) + InformationTheory.pmfShannonEntropyReal μ ≤
        (∑ a : A, (p a).toReal * q a) + InformationTheory.pmfShannonEntropyReal p) ↔
      p = ProbabilityTheory.gibbsPMF 1 q := fun q p ↦ by
    have hsoft : ∀ μ : PMF A, (∑ a : A, (μ a).toReal * q a) +
        InformationTheory.pmfShannonEntropyReal μ ≤ ProbabilityTheory.softMax 1 q := fun μ ↦ by
      simpa [InformationTheory.pmfShannonEntropyReal_def] using
        ProbabilityTheory.expectation_add_entropy_le_softMax zero_lt_one q μ
    have hg : (∑ a : A, (ProbabilityTheory.gibbsPMF 1 q a).toReal * q a) +
        InformationTheory.pmfShannonEntropyReal (ProbabilityTheory.gibbsPMF 1 q) =
        ProbabilityTheory.softMax 1 q := by
      have h0 := (ProbabilityTheory.softMax_sub_expectation_add_entropy_eq_zero_iff
        zero_lt_one q (ProbabilityTheory.gibbsPMF 1 q)).mpr rfl
      simp only [InformationTheory.pmfShannonEntropyReal_def] at *; linarith
    refine ⟨fun hmax ↦ ?_, fun hp μ ↦ by rw [hp, hg]; exact hsoft μ⟩
    have h1 := hmax (ProbabilityTheory.gibbsPMF 1 q); rw [hg] at h1
    have h2 := hsoft p
    exact (ProbabilityTheory.softMax_sub_expectation_add_entropy_eq_zero_iff
      zero_lt_one q p).mp (by
        simp only [InformationTheory.pmfShannonEntropyReal_def] at h1 h2; linarith)
  simp only [isSSPNPG_iff]
  exact ⟨fun ⟨h0, hθ0, hθs, hs⟩ ↦ ⟨fun s ↦ (hinit _).mp (h0 s), hθ0, hθs,
      fun k s ↦ (hstep _ _).mp (hs k s)⟩,
    fun ⟨h0, hθ0, hθs, hs⟩ ↦ ⟨fun s ↦ (hinit _).mpr (h0 s), hθ0, hθs,
      fun k s ↦ (hstep _ _).mpr (hs k s)⟩⟩

/-- Canonical constructive SSP NPG sequence `k ↦ (θ_k, π_k)`. -/
def sspNpgSeq (α : ℕ → ℝ) :
    ℕ → (NonTerm S₀ s_tm → A → ℝ) × (NonTerm S₀ s_tm → PMF A)
  | 0 => (0, fun _ ↦ PMF.uniformFintype A)
  | k + 1 => let prev := sspNpgSeq α k
      let θnext := fun s a ↦ prev.1 s a + α k * sspQFunc s_tm P r prev.2 s a
      (θnext, fun s ↦ ProbabilityTheory.gibbsPMF 1 (θnext s))

lemma sspNpgSeq_def (α : ℕ → ℝ) :
    sspNpgSeq s_tm P r α 0 = (0, fun _ ↦ PMF.uniformFintype A) ∧ ∀ k,
      sspNpgSeq s_tm P r α (k + 1) = let prev := sspNpgSeq s_tm P r α k
        let θnext := fun s a ↦ prev.1 s a + α k * sspQFunc s_tm P r prev.2 s a
        (θnext, fun s ↦ ProbabilityTheory.gibbsPMF 1 (θnext s)) := ⟨rfl, fun _ ↦ rfl⟩
@[simp, grind =]
lemma sspNpgSeq_zero (α : ℕ → ℝ) :
    sspNpgSeq s_tm P r α 0 = (0, fun _ ↦ PMF.uniformFintype A) := (rfl)
@[simp, grind =]
lemma sspNpgSeq_apply (α : ℕ → ℝ) (k : ℕ) :
    sspNpgSeq s_tm P r α (k + 1) = let prev := sspNpgSeq s_tm P r α k
      let θnext := fun s a ↦ prev.1 s a + α k * sspQFunc s_tm P r prev.2 s a
      (θnext, fun s ↦ ProbabilityTheory.gibbsPMF 1 (θnext s)) := (rfl)

/-- The constructive `sspNpgSeq` sequence satisfies `IsSSPNPG`. -/
theorem isSSPNPG_sspNpgSeq (α : ℕ → ℝ) :
    IsSSPNPG s_tm P r α (fun k ↦ (sspNpgSeq s_tm P r α k).1)
      (fun k ↦ (sspNpgSeq s_tm P r α k).2) := by
  rw [isSSPNPG_iff_gibbs]; exact ⟨fun _ ↦ rfl, rfl, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩
end SSPNPGConstructive

private lemma ssp_sum_alpha_pos {α : ℕ → ℝ} (hα₀ : 0 < α 0) (hα : ∀ k, 0 ≤ α k) (k : ℕ) :
    0 < ∑ i ∈ Finset.range (k + 1), α i := by
  induction k with
  | zero => simpa using hα₀
  | succ k ih => rw [Finset.sum_range_succ]; linarith [hα (k + 1)]

private lemma ssp_dspi_alpha_identities {α : ℕ → ℝ} (hα₀ : 0 < α 0) (hα : ∀ k, 0 ≤ α k)
    {θ : ℕ → NonTerm S₀ s_tm → A → ℝ} {π : ℕ → NonTerm S₀ s_tm → PMF A} (hθ0 : θ 0 = 0)
    (hθs : ∀ (k : ℕ) (s : NonTerm S₀ s_tm) (a : A),
      θ (k + 1) s a = θ k s a + α k * sspQFunc s_tm P r (π k) s a) :
    (∀ (k : ℕ) (s : NonTerm S₀ s_tm) (a : A),
      sspDspiQbar s_tm P r (fun j ↦ α j / ∑ i ∈ Finset.range (j + 1), α i) π (k + 1) s a =
        θ (k + 1) s a / ∑ i ∈ Finset.range (k + 1), α i) ∧
    (∀ k : ℕ, dspiEta (α 0)⁻¹ (fun j ↦ α j / ∑ i ∈ Finset.range (j + 1), α i) k =
        (∑ i ∈ Finset.range (k + 1), α i)⁻¹) := by
  have hS : ∀ k, 0 < ∑ i ∈ Finset.range (k + 1), α i := ssp_sum_alpha_pos hα₀ hα
  have h1β : ∀ k, 1 - α (k + 1) / ∑ i ∈ Finset.range (k + 2), α i =
      (∑ i ∈ Finset.range (k + 1), α i) / ∑ i ∈ Finset.range (k + 2), α i := fun k ↦ by
    have hne := (hS (k + 1)).ne'
    field_simp [hne]; rw [Finset.sum_range_succ α (k + 1)]; ring
  refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
  · induction k with
    | zero =>
      intro s a; rw [sspDspiQbar_apply, sspDspiQbar_zero, hθs 0 s a, hθ0]
      simp [div_self hα₀.ne', mul_div_cancel_left₀ _ hα₀.ne']
    | succ k ih =>
      intro s a; rw [sspDspiQbar_apply, ih s a, hθs (k + 1) s a]
      have h1 := (hS k).ne'; have h2 := (hS (k + 1)).ne'
      rw [show k + 1 + 1 = k + 2 from rfl, h1β k]; field_simp [h1, h2]
  · induction k with
    | zero => simp
    | succ k ih =>
      rw [dspiEta_succ, ih, show k + 1 + 1 = k + 2 from rfl, h1β k]
      have h1 := (hS k).ne'; have h2 := (hS (k + 1)).ne'; field_simp [h1, h2]

omit [Fintype S₀] [DecidableEq S₀] in
private lemma ssp_dspi_scale_eq {k : ℕ} {s : NonTerm S₀ s_tm} {α : ℕ → ℝ}
    (θ Qbar : NonTerm S₀ s_tm → A → ℝ) {η : ℝ}
    (hQ : ∀ a, Qbar s a = θ s a / ∑ i ∈ Finset.range (k + 1), α i)
    (hη : η = (∑ i ∈ Finset.range (k + 1), α i)⁻¹) (ν : PMF A → ℝ) (p : PMF A) :
    (∑ i ∈ Finset.range (k + 1), α i)⁻¹ * ((∑ a : A, (p a).toReal * θ s a) + ν p) =
      (∑ a : A, (p a).toReal * Qbar s a) + η * ν p := by
  rw [hη, mul_add, Finset.mul_sum]; congr 1
  exact Finset.sum_congr rfl fun a _ ↦ by rw [hQ a]; ring

/-- **SSP DSPI–NPG Equivalence (forward direction)**: every SSP NPG sequence with `\alpha_0 > 0`
and `\alpha_k \ge 0` satisfies `IsSSPDSPIExplicit` with
`\beta_k = \alpha_k / \sum_{i=0}^k \alpha_i`, `\tau = \alpha_0^{-1}`, and `\nu = h`. -/
theorem isSSPDSPIExplicit_of_isSSPNPG {α : ℕ → ℝ} (hα₀ : 0 < α 0) (hα : ∀ k, 0 ≤ α k)
    {θ : ℕ → NonTerm S₀ s_tm → A → ℝ} {π : ℕ → NonTerm S₀ s_tm → PMF A}
    (hnpg : IsSSPNPG s_tm P r α θ π) :
    IsSSPDSPIExplicit s_tm P r InformationTheory.pmfShannonEntropyReal (α 0)⁻¹
      (fun k ↦ α k / ∑ i ∈ Finset.range (k + 1), α i) π := by
  obtain ⟨hQ, hη⟩ := ssp_dspi_alpha_identities s_tm P r hα₀ hα hnpg.2.1 hnpg.2.2.1
  refine ⟨hnpg.1, fun k s μ ↦ ?_⟩
  have hS := ssp_sum_alpha_pos hα₀ hα k
  have hm := mul_le_mul_of_nonneg_left (hnpg.2.2.2 k s μ) (inv_nonneg.mpr hS.le)
  rwa [ssp_dspi_scale_eq s_tm (θ (k + 1)) _ (hQ k s) (hη k) _ μ,
    ssp_dspi_scale_eq s_tm (θ (k + 1)) _ (hQ k s) (hη k) _ (π (k + 1) s)] at hm

/-- **SSP DSPI–NPG Equivalence (converse direction)**: if `\theta` satisfies the NPG recursion and
`\pi` satisfies `IsSSPDSPIExplicit` with Shannon entropy, `\tau = \alpha_0^{-1}`, and
`\beta_k = \alpha_k / \sum_{i=0}^k \alpha_i`, then `(\theta, \pi)` satisfies `IsSSPNPG`. -/
theorem isSSPNPG_of_isSSPDSPIExplicit_shannon {α : ℕ → ℝ} (hα₀ : 0 < α 0) (hα : ∀ k, 0 ≤ α k)
    {θ : ℕ → NonTerm S₀ s_tm → A → ℝ} {π : ℕ → NonTerm S₀ s_tm → PMF A} (hθ0 : θ 0 = 0)
    (hθs : ∀ (k : ℕ) (s : NonTerm S₀ s_tm) (a : A),
      θ (k + 1) s a = θ k s a + α k * sspQFunc s_tm P r (π k) s a)
    (hdspi : IsSSPDSPIExplicit s_tm P r InformationTheory.pmfShannonEntropyReal (α 0)⁻¹
      (fun k ↦ α k / ∑ i ∈ Finset.range (k + 1), α i) π) :
    IsSSPNPG s_tm P r α θ π := by
  obtain ⟨hQ, hη⟩ := ssp_dspi_alpha_identities s_tm P r hα₀ hα hθ0 hθs
  refine ⟨hdspi.1, hθ0, hθs, fun k s μ ↦ ?_⟩
  have hS := ssp_sum_alpha_pos hα₀ hα k
  have hm := mul_le_mul_of_nonneg_left (hdspi.2 k s μ) hS.le
  rw [(ssp_dspi_scale_eq s_tm (θ (k + 1)) _ (hQ k s) (hη k) _ μ).symm,
    (ssp_dspi_scale_eq s_tm (θ (k + 1)) _ (hQ k s) (hη k) _ (π (k + 1) s)).symm] at hm
  simpa [← mul_assoc, mul_inv_cancel₀ hS.ne'] using hm

/-- **Policy-sequence uniqueness for SSP DSPI–NPG equivalence**: any `IsSSPDSPIExplicit` policy
sequence with Shannon entropy, `\tau = \alpha_0^{-1}`, and `\beta_k = \alpha_k / \sum_{i=0}^k
\alpha_i` agrees with any `IsSSPNPG` sequence under `\alpha`. -/
theorem eq_of_isSSPDSPIExplicit_shannon_of_isSSPNPG [Nonempty A] {α : ℕ → ℝ}
    (hα₀ : 0 < α 0) (hα : ∀ k, 0 ≤ α k) {π : ℕ → NonTerm S₀ s_tm → PMF A}
    (hdspi : IsSSPDSPIExplicit s_tm P r InformationTheory.pmfShannonEntropyReal (α 0)⁻¹
      (fun k ↦ α k / ∑ i ∈ Finset.range (k + 1), α i) π)
    {θ' : ℕ → NonTerm S₀ s_tm → A → ℝ} {π' : ℕ → NonTerm S₀ s_tm → PMF A}
    (hnpg : IsSSPNPG s_tm P r α θ' π') : π = π' := by
  let θ : ℕ → NonTerm S₀ s_tm → A → ℝ :=
    Nat.rec 0 fun k θk s a ↦ θk s a + α k * sspQFunc s_tm P r (π k) s a
  have hnpg1 : IsSSPNPG s_tm P r α θ π :=
    isSSPNPG_of_isSSPDSPIExplicit_shannon s_tm P r hα₀ hα rfl (fun _ _ _ ↦ rfl) hdspi
  rw [isSSPNPG_iff_gibbs] at hnpg1 hnpg
  funext k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => ext s : 1; exact (hnpg1.1 s).trans (hnpg.1 s).symm
    | succ k =>
      have hθeq : θ (k + 1) = θ' (k + 1) := by
        have hrec : ∀ j ≤ k + 1, θ j = θ' j := fun j hj ↦ by
          induction j with
          | zero => exact hnpg1.2.1.trans hnpg.2.1.symm
          | succ j ihj =>
            ext s a
            rw [hnpg1.2.2.1 j s a, hnpg.2.2.1 j s a, ihj (Nat.le_of_lt hj), ih j hj]
        exact hrec (k + 1) le_rfl
      ext s : 1; rw [hnpg1.2.2.2 k s, hnpg.2.2.2 k s, hθeq]

/-- **Policy-sequence uniqueness under `IsSSPDSPIBellman` and reachability**. -/
theorem eq_of_isSSPDSPIBellman_shannon_of_isSSPNPG_reachable [Nonempty A] {α : ℕ → ℝ}
    (hα₀ : 0 < α 0) (hα : ∀ k, 0 ≤ α k) {π : ℕ → NonTerm S₀ s_tm → PMF A}
    (hdspi : IsSSPDSPIBellman s_tm P r InformationTheory.pmfShannonEntropyReal (α 0)⁻¹
      (fun k ↦ α k / ∑ i ∈ Finset.range (k + 1), α i) π)
    (hreach : ∀ s' : NonTerm S₀ s_tm, ∃ (s : NonTerm S₀ s_tm) (a : A), 0 < (P s.1 a s'.1).toReal)
    {θ' : ℕ → NonTerm S₀ s_tm → A → ℝ} {π' : ℕ → NonTerm S₀ s_tm → PMF A}
    (hnpg : IsSSPNPG s_tm P r α θ' π') : π = π' := by
  have hβ : ∀ j, α j / ∑ i ∈ Finset.range (j + 1), α i ≤ 1 := fun j ↦
    (div_le_one (ssp_sum_alpha_pos hα₀ hα j)).mpr
      (Finset.single_le_sum (fun i _ ↦ hα i) (Finset.self_mem_range_succ j))
  have hν : BddAbove (Set.range (InformationTheory.pmfShannonEntropyReal : PMF A → ℝ)) :=
    ⟨Real.log (Fintype.card A), by
      rintro _ ⟨μ, rfl⟩; exact InformationTheory.pmfShannonEntropyReal_le_log_card μ⟩
  exact eq_of_isSSPDSPIExplicit_shannon_of_isSSPNPG s_tm P r hα₀ hα
    (isSSPDSPIExplicit_of_isSSPDSPIBellman_reachable s_tm P r
      (inv_nonneg.mpr hα₀.le) hβ hν hdspi hreach) hnpg
end SSPAlgorithms

/-! ### 2. Monotonic Policy Improvement for SSP DSPI (`AllProper`) -/

section SSPMonotone
variable {S₀ A : Type*} [Fintype S₀] [DecidableEq S₀] [Fintype A]
  {s_tm : S₀} {P : S₀ → A → PMF S₀} {r : S₀ → A → ℝ}

/-- Subharmonic verification principle for SSP Bellman operator: if `Q ≤ \widetilde{H}^{π'}(Q)`
for a proper policy `π'`, then `Q ≤ Q^{π'}`. -/
theorem le_sspQFunc_of_le_sspBellmanQ (hSSP : IsSSP s_tm P r)
    {π' : NonTerm S₀ s_tm → PMF A} (hπ' : IsProper s_tm P π')
    {Q : NonTerm S₀ s_tm → A → ℝ} (hQ : Q ≤ sspBellmanQ s_tm P r π' Q) :
    Q ≤ sspQFunc s_tm P r π' := by
  by_cases hne : Nonempty (NonTerm S₀ s_tm)
  · have hiter : ∀ N : ℕ, Q ≤ (sspBellmanQ s_tm P r π')^[N] Q := fun N ↦ by
      induction N with
      | zero => exact le_rfl
      | succ N ih =>
        rw [Function.iterate_succ_apply']; exact hQ.trans (sspBellmanQ_mono s_tm P r π' ih)
    intro s a
    have hexp : ∀ N : ℕ, ((sspBellmanQ s_tm P r π')^[N] Q) s a =
        (∑ k ∈ Finset.range N, sspQTerm s_tm P r π' k s a) +
          (sspPolicyTransition s_tm P π')^[N] Q s a := fun N ↦ by
      have h1 := congrFun (congrFun (sspBellmanQ_iterate_eq s_tm P r π' Q N) s) a
      simpa [sspPolicyTransition_iterate_reward_eq_sspQTerm hSSP] using h1
    have htend : Tendsto (fun N : ℕ ↦ (∑ k ∈ Finset.range N, sspQTerm s_tm P r π' k s a) +
        (sspPolicyTransition s_tm P π')^[N] Q s a) atTop (𝓝 (sspQFunc s_tm P r π' s a)) := by
      simpa [sspQFunc_apply] using (summable_sspQTerm hSSP hπ' s a).hasSum.tendsto_sum_nat.add
        (tendsto_sspPolicyTransition_iterate_zero hπ' Q s a)
    exact ge_of_tendsto htend
      (Filter.Eventually.of_forall fun N ↦ by rw [← hexp]; exact hiter N s a)
  · intro s; exact absurd ⟨s⟩ hne

/-- One-step SSP Bellman improvement: for any proper iterate `π_k` of `IsSSPDSPIBellman`,
`Q^{π_k} ≤ \widetilde{H}^{π_{k+1}}(Q^{π_k})`. -/
theorem sspQFunc_le_sspBellmanQ_succ [Nonempty A] (hSSP : IsSSP s_tm P r)
    {ν : PMF A → ℝ} {τ : ℝ} (hτ : 0 ≤ τ) {β : ℕ → ℝ} (hβ : ∀ k, 0 < β k ∧ β k ≤ 1)
    (hν : BddAbove (Set.range ν)) {π : ℕ → NonTerm S₀ s_tm → PMF A}
    (hdspi : IsSSPDSPIBellman s_tm P r ν τ β π) (k : ℕ) (hπk : IsProper s_tm P (π k)) :
    sspQFunc s_tm P r (π k) ≤ sspBellmanQ s_tm P r (π (k + 1)) (sspQFunc s_tm P r (π k)) := by
  by_cases hne : Nonempty (NonTerm S₀ s_tm)
  · cases k with
    | zero =>
      set Q₀ := sspQFunc s_tm P r (π 0)
      have hbar1 : sspDspiQbar s_tm P r β π 1 = β 0 • Q₀ := by
        ext s a; simp [sspDspiQbar_apply, Q₀]
      have hbell0 := sspSmoothBellmanQ_le_sspSmoothOptBellmanQ s_tm P r
        (dspiEta_nonneg hτ (fun j ↦ (hβ j).2) 0) hν (π 0) (sspDspiQbar s_tm P r β π 1)
      rw [← hdspi.2 0, hbar1, dspiEta_zero] at hbell0
      intro s a
      have hpt := hbell0 s a
      simp only [sspSmoothBellmanQ_eq_add_smul_smoothField, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul] at hpt
      have hg_le : sspSmoothField s_tm P ν (π 1) s a ≤ sspSmoothField s_tm P ν (π 0) s a := by
        simp only [sspSmoothField_apply]
        exact Finset.sum_le_sum fun s' _ ↦
          mul_le_mul_of_nonneg_left (hdspi.1 s' (π 1 s')) ENNReal.toReal_nonneg
      have hbell_le : sspBellmanQ s_tm P r (π 0) (β 0 • Q₀) s a ≤
          sspBellmanQ s_tm P r (π 1) (β 0 • Q₀) s a := by
        linarith [mul_le_mul_of_nonneg_left hg_le hτ]
      rw [sspBellmanQ_eq_add_policyTransition, sspBellmanQ_eq_add_policyTransition,
        add_le_add_iff_left] at hbell_le
      have hlin : ∀ π' : NonTerm S₀ s_tm → PMF A,
          sspPolicyTransition s_tm P π' (β 0 • Q₀) s a =
            β 0 * sspPolicyTransition s_tm P π' Q₀ s a := fun π' ↦ by
        have h1 := congrFun (congrFun (sspPolicyTransition_linear s_tm P π' (β 0) 0 Q₀ 0) s) a
        have hz : sspPolicyTransition s_tm P π' 0 s a = 0 := by simp [sspPolicyTransition_apply]
        simpa [hz] using h1
      rw [hlin, hlin] at hbell_le
      have htrans_le := (mul_le_mul_iff_of_pos_left (hβ 0).1).mp hbell_le
      have hfp0 := congrFun (congrFun (sspBellmanQ_sspQFunc hSSP hπk) s) a
      change sspBellmanQ s_tm P r (π 0) Q₀ s a = Q₀ s a at hfp0
      rw [← hfp0, sspBellmanQ_eq_add_policyTransition, sspBellmanQ_eq_add_policyTransition]
      linarith
    | succ m =>
      set k := m + 1
      set Qk := sspQFunc s_tm P r (π k)
      set Qbar_k := sspDspiQbar s_tm P r β π k
      set Qbar_k1 := sspDspiQbar s_tm P r β π (k + 1)
      have haff_rel : ∀ (π' : NonTerm S₀ s_tm → PMF A) (s : NonTerm S₀ s_tm) (a : A),
          sspSmoothBellmanQ s_tm P r ν (dspiEta τ β k) π' Qbar_k1 s a -
              (1 - β k) * sspSmoothBellmanQ s_tm P r ν (dspiEta τ β m) π' Qbar_k s a =
            β k * sspBellmanQ s_tm P r π' Qk s a := fun π' s a ↦ by
        have haff := congrFun (congrFun
          (sspBellmanQ_affine s_tm P r π' (by ring : (1 - β (m + 1)) + β (m + 1) = 1)
            Qbar_k Qk) s) a
        dsimp only [Qbar_k1, k]
        rw [sspDspiQbar_succ]
        simp only [sspSmoothBellmanQ_eq_add_smul_smoothField, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, dspiEta_succ]
        rw [haff]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      have h1 : sspSmoothBellmanQ s_tm P r ν (dspiEta τ β k) (π k) Qbar_k1 ≤
          sspSmoothBellmanQ s_tm P r ν (dspiEta τ β k) (π (k + 1)) Qbar_k1 := by
        rw [hdspi.2 k]
        exact sspSmoothBellmanQ_le_sspSmoothOptBellmanQ s_tm P r
          (dspiEta_nonneg hτ (fun j ↦ (hβ j).2) k) hν (π k) Qbar_k1
      have h2 : sspSmoothBellmanQ s_tm P r ν (dspiEta τ β m) (π (k + 1)) Qbar_k ≤
          sspSmoothBellmanQ s_tm P r ν (dspiEta τ β m) (π k) Qbar_k := by
        have hopt := hdspi.2 m
        change sspSmoothBellmanQ s_tm P r ν (dspiEta τ β m) (π k) Qbar_k =
          sspSmoothOptBellmanQ s_tm P r ν (dspiEta τ β m) Qbar_k at hopt
        rw [hopt]
        exact sspSmoothBellmanQ_le_sspSmoothOptBellmanQ s_tm P r
          (dspiEta_nonneg hτ (fun j ↦ (hβ j).2) m) hν (π (k + 1)) Qbar_k
      intro s a
      have hdiff : β k * sspBellmanQ s_tm P r (π k) Qk s a ≤
          β k * sspBellmanQ s_tm P r (π (k + 1)) Qk s a := by
        rw [← haff_rel (π k) s a, ← haff_rel (π (k + 1)) s a]
        linarith [h1 s a, mul_le_mul_of_nonneg_left (h2 s a) (sub_nonneg.mpr (hβ k).2)]
      have hfpk := congrFun (congrFun (sspBellmanQ_sspQFunc hSSP hπk) s) a
      change sspBellmanQ s_tm P r (π k) Qk s a = Qk s a at hfpk
      rw [hfpk] at hdiff
      exact (mul_le_mul_iff_of_pos_left (hβ k).1).mp hdiff
  · intro s; exact absurd ⟨s⟩ hne

/-- **Monotonic policy improvement for SSP DSPI**: under `AllProper`,
`Q^{π_k} ≤ Q^{π_{k+1}}` for all `k ≥ 0`. -/
theorem ssp_dspi_qFunc_mono [Nonempty A] (hSSP : IsSSP s_tm P r) (hAll : AllProper s_tm P)
    {ν : PMF A → ℝ} {τ : ℝ} (hτ : 0 ≤ τ) {β : ℕ → ℝ} (hβ : ∀ k, 0 < β k ∧ β k ≤ 1)
    (hν : BddAbove (Set.range ν)) {π : ℕ → NonTerm S₀ s_tm → PMF A}
    (hdspi : IsSSPDSPIBellman s_tm P r ν τ β π) (k : ℕ) :
    sspQFunc s_tm P r (π k) ≤ sspQFunc s_tm P r (π (k + 1)) :=
  le_sspQFunc_of_le_sspBellmanQ hSSP (hAll (π (k + 1)))
    (sspQFunc_le_sspBellmanQ_succ hSSP hτ hβ hν hdspi k (hAll (π k)))

/-- Running-average domination `\bar{Q}_k ≤ Q^{π_k}` for all `k ≥ 1` when `β_0 = 1`. -/
theorem sspDspiQbar_le_sspQFunc [Nonempty A] (hSSP : IsSSP s_tm P r) (hAll : AllProper s_tm P)
    {ν : PMF A → ℝ} {τ : ℝ} (hτ : 0 ≤ τ) {β : ℕ → ℝ} (hβ₀ : β 0 = 1)
    (hβ : ∀ k, 0 < β k ∧ β k ≤ 1) (hν : BddAbove (Set.range ν))
    {π : ℕ → NonTerm S₀ s_tm → PMF A} (hdspi : IsSSPDSPIBellman s_tm P r ν τ β π)
    {k : ℕ} (hk : 1 ≤ k) :
    sspDspiQbar s_tm P r β π k ≤ sspQFunc s_tm P r (π k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  induction m with
  | zero =>
    intro s a
    have hbar1 : sspDspiQbar s_tm P r β π 1 s a = sspQFunc s_tm P r (π 0) s a := by
      simp [sspDspiQbar_apply, hβ₀]
    rw [hbar1]
    exact ssp_dspi_qFunc_mono hSSP hAll hτ hβ hν hdspi 0 s a
  | succ m ih =>
    intro s a
    have h1βnn : 0 ≤ 1 - β (m + 1) := sub_nonneg.mpr (hβ (m + 1)).2
    rw [sspDspiQbar_apply]
    calc (1 - β (m + 1)) * sspDspiQbar s_tm P r β π (m + 1) s a +
          β (m + 1) * sspQFunc s_tm P r (π (m + 1)) s a
        ≤ (1 - β (m + 1)) * sspQFunc s_tm P r (π (m + 1)) s a +
            β (m + 1) * sspQFunc s_tm P r (π (m + 1)) s a :=
          add_le_add_left (mul_le_mul_of_nonneg_left (ih (Nat.succ_pos m) s a) h1βnn) _
      _ = sspQFunc s_tm P r (π (m + 1)) s a := by ring
      _ ≤ sspQFunc s_tm P r (π (m + 2)) s a :=
          ssp_dspi_qFunc_mono hSSP hAll hτ hβ hν hdspi (m + 1) s a
end SSPMonotone

/-! ### 3. Contractive Recursion and Value-Gap Translation -/

section SSPContractionRecursion
variable {S₀ A : Type*} [Fintype S₀] [DecidableEq S₀] [Fintype A]
  {s_tm : S₀} {P : S₀ → A → PMF S₀} {r : S₀ → A → ℝ}

/-- Contraction-adjusted smoothing coefficient `\kappa' = \min\{1, \kappa / (1 - \kappa)\}`. -/
def sspKappaPrime (κ : ℝ) : ℝ := min 1 (κ / (1 - κ))

lemma sspKappaPrime_def (κ : ℝ) : sspKappaPrime κ = min 1 (κ / (1 - κ)) := (rfl)

@[simp, grind =]
lemma sspKappaPrime_apply (κ : ℝ) : sspKappaPrime κ = min 1 (κ / (1 - κ)) := (rfl)

lemma sspKappaPrime_nonneg {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ < 1) : 0 ≤ sspKappaPrime κ :=
  le_min zero_le_one (div_nonneg hκ0 (sub_pos.mpr hκ1).le)

lemma sspKappaPrime_div_bounds {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) :
    1 < sspKappaPrime κ / κ ∧ sspKappaPrime κ / κ ≤ 2 := by
  have h1κ : 0 < 1 - κ := sub_pos.mpr hκ1
  rw [sspKappaPrime_apply]
  rcases le_total 1 (κ / (1 - κ)) with hle | hge
  · rw [min_eq_left hle]
    have h2 : 1 ≤ 2 * κ := by have := (one_le_div h1κ).mp hle; linarith
    exact ⟨(one_lt_div hκ0).mpr hκ1, (div_le_iff₀ hκ0).mpr h2⟩
  · have hdiv : κ / (1 - κ) / κ = (1 - κ)⁻¹ := by field_simp [hκ0.ne', h1κ.ne']
    rw [min_eq_right hge, hdiv, inv_eq_one_div]
    have h2 : 1 ≤ 2 * (1 - κ) := by have := (div_le_one h1κ).mp hge; linarith
    exact ⟨(one_lt_div h1κ).mpr (by linarith), (div_le_iff₀ h1κ).mpr h2⟩

/-- **Weighted contractive recursion for SSP DSPI**:
for all `k ≥ 1`,
`‖Q^* - \bar{Q}_{k+1}‖_ξ ≤ (1 - (1 - κ) β_k) ‖Q^* - \bar{Q}_k‖_ξ + κ' β_k η_{k-1} ν_{max}`. -/
theorem weightedNorm_sspQStar_sub_sspDspiQbar_succ_le [Nonempty (NonTerm S₀ s_tm)] [Nonempty A]
    (hSSP : IsSSP s_tm P r) (hAll : AllProper s_tm P) {ν : PMF A → ℝ} {ν_max : ℝ}
    (hν : ∀ μ : PMF A, 0 ≤ ν μ ∧ ν μ ≤ ν_max) {τ : ℝ} (hτ : 0 ≤ τ)
    {β : ℕ → ℝ} (hβ₀ : β 0 = 1) (hβ : ∀ k, 0 < β k ∧ β k ≤ 1)
    {π : ℕ → NonTerm S₀ s_tm → PMF A} (hdspi : IsSSPDSPIBellman s_tm P r ν τ β π)
    {ξ : NonTerm S₀ s_tm → A → ℝ} {κ : ℝ} (hξ1 : ∀ s a, 1 < ξ s a)
    (hκ : ∀ s a, (ξ s a - 1) / ξ s a ≤ κ) (hκIoo : κ ∈ Set.Ioo (0 : ℝ) 1)
    (hcontr : ∀ Q₁ Q₂ : NonTerm S₀ s_tm → A → ℝ,
      weightedNorm ξ (sspOptBellmanQ s_tm P r Q₁ - sspOptBellmanQ s_tm P r Q₂) ≤
        κ * weightedNorm ξ (Q₁ - Q₂))
    {k : ℕ} (hk : 1 ≤ k) :
    weightedNorm ξ (sspQStar s_tm P r hAll - sspDspiQbar s_tm P r β π (k + 1)) ≤
      (1 - (1 - κ) * β k) *
          weightedNorm ξ (sspQStar s_tm P r hAll - sspDspiQbar s_tm P r β π k) +
        sspKappaPrime κ * β k * dspiEta τ β (k - 1) * ν_max := by
  obtain ⟨a₀⟩ := ‹Nonempty A›
  have hνmax0 : 0 ≤ ν_max := (hν (PMF.pure a₀)).1.trans (hν (PMF.pure a₀)).2
  have hνbd : BddAbove (Set.range ν) := ⟨ν_max, by rintro _ ⟨μ, rfl⟩; exact (hν μ).2⟩
  have hξ0 : ∀ s a, 0 < ξ s a := fun s a ↦ by linarith [hξ1 s a]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  set QStar := sspQStar s_tm P r hAll
  set Qbar_k := sspDspiQbar s_tm P r β π (m + 1)
  set Qk := sspQFunc s_tm P r (π (m + 1))
  have hQbar_le : Qbar_k ≤ Qk := sspDspiQbar_le_sspQFunc hSSP hAll hτ hβ₀ hβ hνbd hdspi hk
  have hQk_gap : weightedNorm ξ (QStar - Qk) ≤
      κ * weightedNorm ξ (QStar - Qbar_k) + sspKappaPrime κ * dspiEta τ β m * ν_max := by
    refine (weightedNorm_le_iff hξ0 _).mpr fun s a ↦ ?_
    rw [Pi.sub_apply, Pi.sub_apply,
      abs_of_nonneg (sub_nonneg.mpr (sspQFunc_le_sspQStar hSSP hAll (π (m + 1)) s a))]
    have hfpStar := congrFun (congrFun (sspOptBellmanQ_sspQStar P r hAll) s) a
    have hfpk := congrFun (congrFun (sspBellmanQ_sspQFunc hSSP (hAll (π (m + 1)))) s) a
    have hmono := sspBellmanQ_mono s_tm P r (π (m + 1)) hQbar_le s a
    have hsmooth_eq := congrFun (congrFun (hdspi.2 m) s) a
    have hopt_le := sspOptBellmanQ_le_sspSmoothOptBellmanQ s_tm P r
      (dspiEta_nonneg hτ (fun j ↦ (hβ j).2) m) (fun μ ↦ (hν μ).1) hνbd Qbar_k s a
    have hdec := congrFun (congrFun (sspSmoothBellmanQ_eq_add_smul_smoothField s_tm P r ν
      (dspiEta τ β m) (π (m + 1)) Qbar_k) s) a
    have hg_bd := sspSmoothField_le hν hξ1 hκIoo.2 hκ hcontr (π (m + 1)) s a
    rw [← sspKappaPrime_apply] at hg_bd
    have hg_mul := mul_le_mul_of_nonneg_left hg_bd (dspiEta_nonneg hτ (fun j ↦ (hβ j).2) m)
    have hdiff_opt : sspOptBellmanQ s_tm P r QStar s a - sspOptBellmanQ s_tm P r Qbar_k s a ≤
        κ * weightedNorm ξ (QStar - Qbar_k) * ξ s a := by
      have h1 := (abs_le.mp (abs_le_weightedNorm_mul hξ0
        (sspOptBellmanQ s_tm P r QStar - sspOptBellmanQ s_tm P r Qbar_k) s a)).2
      rw [Pi.sub_apply, Pi.sub_apply] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (hcontr QStar Qbar_k) (hξ0 s a).le)
    have hterm2 : sspKappaPrime κ * dspiEta τ β m * ν_max ≤
        sspKappaPrime κ * dspiEta τ β m * ν_max * ξ s a :=
      le_mul_of_one_le_right (mul_nonneg (mul_nonneg (sspKappaPrime_nonneg hκIoo.1.le hκIoo.2)
        (dspiEta_nonneg hτ (fun j ↦ (hβ j).2) m)) hνmax0) (hξ1 s a).le
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hdec
    dsimp only [QStar, Qbar_k, Qk] at hmono hopt_le hdec hg_mul hdiff_opt hterm2
    linarith [hfpStar, hfpk, hmono, hsmooth_eq, hopt_le, hdec, hg_mul, hdiff_opt, hterm2]
  have hsplit : QStar - sspDspiQbar s_tm P r β π (m + 2) =
      (1 - β (m + 1)) • (QStar - Qbar_k) + β (m + 1) • (QStar - Qk) := by
    ext s a; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      sspDspiQbar_apply, QStar, Qbar_k, Qk]; ring
  have h1βnn : 0 ≤ 1 - β (m + 1) := sub_nonneg.mpr (hβ (m + 1)).2
  have hβnn : 0 ≤ β (m + 1) := (hβ (m + 1)).1.le
  rw [show m + 1 + 1 = m + 2 from rfl, hsplit]
  calc weightedNorm ξ ((1 - β (m + 1)) • (QStar - Qbar_k) + β (m + 1) • (QStar - Qk))
      ≤ weightedNorm ξ ((1 - β (m + 1)) • (QStar - Qbar_k)) +
          weightedNorm ξ (β (m + 1) • (QStar - Qk)) := weightedNorm_triangle hξ0 _ _
    _ = (1 - β (m + 1)) * weightedNorm ξ (QStar - Qbar_k) +
          β (m + 1) * weightedNorm ξ (QStar - Qk) := by
        rw [weightedNorm_smul hξ0, weightedNorm_smul hξ0, abs_of_nonneg h1βnn, abs_of_nonneg hβnn]
    _ ≤ (1 - β (m + 1)) * weightedNorm ξ (QStar - Qbar_k) +
          β (m + 1) * (κ * weightedNorm ξ (QStar - Qbar_k) +
            sspKappaPrime κ * dspiEta τ β m * ν_max) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hQk_gap hβnn) _
    _ = (1 - (1 - κ) * β (m + 1)) * weightedNorm ξ (QStar - Qbar_k) +
          sspKappaPrime κ * β (m + 1) * dspiEta τ β (m + 1 - 1) * ν_max := by
        rw [Nat.add_sub_cancel]; ring

/-- Unrolled weighted contractive recursion (`\eqref{eq:barQ_gap_SSP}`) for all `k : ℕ`. -/
theorem weightedNorm_sspQStar_sub_sspDspiQbar_le [Nonempty (NonTerm S₀ s_tm)] [Nonempty A]
    (hSSP : IsSSP s_tm P r) (hAll : AllProper s_tm P) {ν : PMF A → ℝ} {ν_max : ℝ}
    (hν : ∀ μ : PMF A, 0 ≤ ν μ ∧ ν μ ≤ ν_max) {τ : ℝ} (hτ : 0 ≤ τ)
    {β : ℕ → ℝ} (hβ₀ : β 0 = 1) (hβ : ∀ k, 0 < β k ∧ β k ≤ 1)
    {π : ℕ → NonTerm S₀ s_tm → PMF A} (hdspi : IsSSPDSPIBellman s_tm P r ν τ β π)
    {ξ : NonTerm S₀ s_tm → A → ℝ} {κ : ℝ} (hξ1 : ∀ s a, 1 < ξ s a)
    (hκ : ∀ s a, (ξ s a - 1) / ξ s a ≤ κ) (hκIoo : κ ∈ Set.Ioo (0 : ℝ) 1)
    (hcontr : ∀ Q₁ Q₂ : NonTerm S₀ s_tm → A → ℝ,
      weightedNorm ξ (sspOptBellmanQ s_tm P r Q₁ - sspOptBellmanQ s_tm P r Q₂) ≤
        κ * weightedNorm ξ (Q₁ - Q₂)) (k : ℕ) :
    weightedNorm ξ (sspQStar s_tm P r hAll - sspDspiQbar s_tm P r β π (k + 1)) ≤
      (∏ j ∈ Finset.Icc 1 k, (1 - (1 - κ) * β j)) *
          weightedNorm ξ (sspQStar s_tm P r hAll - sspDspiQbar s_tm P r β π 1) +
        sspKappaPrime κ * ν_max *
          ∑ i ∈ Finset.Icc 1 k, β i * dspiEta τ β (i - 1) *
            ∏ j ∈ Finset.Icc (i + 1) k, (1 - (1 - κ) * β j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := weightedNorm_sspQStar_sub_sspDspiQbar_succ_le hSSP hAll hν hτ hβ₀ hβ hdspi
      hξ1 hκ hκIoo hcontr (Nat.succ_pos k)
    have hfac_nn : 0 ≤ 1 - (1 - κ) * β (k + 1) := by
      have h1 : (1 - κ) * β (k + 1) ≤ 1 * 1 :=
        mul_le_mul (by linarith [hκIoo.1]) (hβ (k + 1)).2 (hβ (k + 1)).1.le zero_le_one
      linarith
    have hprod : ∏ j ∈ Finset.Icc 1 (k + 1), (1 - (1 - κ) * β j) =
        (1 - (1 - κ) * β (k + 1)) * ∏ j ∈ Finset.Icc 1 k, (1 - (1 - κ) * β j) := by
      rw [Finset.prod_Icc_succ_top (Nat.succ_pos k)]; ring
    have hsum : ∑ i ∈ Finset.Icc 1 (k + 1), β i * dspiEta τ β (i - 1) *
          ∏ j ∈ Finset.Icc (i + 1) (k + 1), (1 - (1 - κ) * β j) =
        (1 - (1 - κ) * β (k + 1)) *
            (∑ i ∈ Finset.Icc 1 k, β i * dspiEta τ β (i - 1) *
              ∏ j ∈ Finset.Icc (i + 1) k, (1 - (1 - κ) * β j)) +
          β (k + 1) * dspiEta τ β k := by
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos k),
        Finset.Icc_eq_empty (Nat.not_le.mpr (Nat.lt_succ_self (k + 1))),
        Finset.prod_empty, mul_one, Nat.add_sub_cancel, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.prod_Icc_succ_top (Nat.succ_le_succ (Finset.mem_Icc.mp hi).2)]; ring
    calc weightedNorm ξ (sspQStar s_tm P r hAll - sspDspiQbar s_tm P r β π (k + 1 + 1))
        ≤ (1 - (1 - κ) * β (k + 1)) *
              weightedNorm ξ (sspQStar s_tm P r hAll - sspDspiQbar s_tm P r β π (k + 1)) +
            sspKappaPrime κ * β (k + 1) * dspiEta τ β k * ν_max := by simpa using hstep
      _ ≤ (1 - (1 - κ) * β (k + 1)) *
            ((∏ j ∈ Finset.Icc 1 k, (1 - (1 - κ) * β j)) *
                weightedNorm ξ (sspQStar s_tm P r hAll - sspDspiQbar s_tm P r β π 1) +
              sspKappaPrime κ * ν_max *
                ∑ i ∈ Finset.Icc 1 k, β i * dspiEta τ β (i - 1) *
                  ∏ j ∈ Finset.Icc (i + 1) k, (1 - (1 - κ) * β j)) +
            sspKappaPrime κ * β (k + 1) * dspiEta τ β k * ν_max :=
          add_le_add_left (mul_le_mul_of_nonneg_left ih hfac_nn) _
      _ = (∏ j ∈ Finset.Icc 1 (k + 1), (1 - (1 - κ) * β j)) *
              weightedNorm ξ (sspQStar s_tm P r hAll - sspDspiQbar s_tm P r β π 1) +
            sspKappaPrime κ * ν_max *
              ∑ i ∈ Finset.Icc 1 (k + 1), β i * dspiEta τ β (i - 1) *
                ∏ j ∈ Finset.Icc (i + 1) (k + 1), (1 - (1 - κ) * β j) := by
          rw [hprod, hsum]; ring

/-- **Value-gap translation Lemma Part 1 (weighted form, )**:
for all `k ≥ 1`,
`‖V^* - V^{π_k}‖_{\tilde{\xi}} ≤ ‖Q^* - \bar{Q}_k‖_ξ + η_{k-1} ν_{max}`. -/
theorem weightedStateNorm_sspVStar_sub_sspVFunc_le [Nonempty (NonTerm S₀ s_tm)] [Nonempty A]
    (hSSP : IsSSP s_tm P r) (hAll : AllProper s_tm P) {ν : PMF A → ℝ} {ν_max : ℝ}
    (hν : ∀ μ : PMF A, 0 ≤ ν μ ∧ ν μ ≤ ν_max) {τ : ℝ} (hτ : 0 ≤ τ)
    {β : ℕ → ℝ} (hβ₀ : β 0 = 1) (hβ : ∀ k, 0 < β k ∧ β k ≤ 1)
    {π : ℕ → NonTerm S₀ s_tm → PMF A} (hdspi : IsSSPDSPIExplicit s_tm P r ν τ β π)
    {ξ : NonTerm S₀ s_tm → A → ℝ} (hξ1 : ∀ s a, 1 < ξ s a) {k : ℕ} (hk : 1 ≤ k) :
    weightedStateNorm (fun s ↦ Finset.univ.sup' Finset.univ_nonempty (ξ s))
        (sspVStar s_tm P r hAll - sspVFunc s_tm P r (π k)) ≤
      weightedNorm ξ (sspQStar s_tm P r hAll - sspDspiQbar s_tm P r β π k) +
        dspiEta τ β (k - 1) * ν_max := by
  obtain ⟨a₀⟩ := ‹Nonempty A›
  have hνmax0 : 0 ≤ ν_max := (hν (PMF.pure a₀)).1.trans (hν (PMF.pure a₀)).2
  have hνbd : BddAbove (Set.range ν) := ⟨ν_max, by rintro _ ⟨μ, rfl⟩; exact (hν μ).2⟩
  have hξ0 : ∀ s a, 0 < ξ s a := fun s a ↦ by linarith [hξ1 s a]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  set ξ_t : NonTerm S₀ s_tm → ℝ := fun s ↦ Finset.univ.sup' Finset.univ_nonempty (ξ s)
  have hξt1 : ∀ s, 1 ≤ ξ_t s := fun s ↦
    (hξ1 s a₀).le.trans (Finset.le_sup' (ξ s) (Finset.mem_univ a₀))
  have hQbar_le := sspDspiQbar_le_sspQFunc hSSP hAll hτ hβ₀ hβ hνbd
    (isSSPDSPIBellman_of_isSSPDSPIExplicit s_tm P r hτ (fun j ↦ (hβ j).2) hνbd hdspi) hk
  rw [weightedStateNorm_def]
  refine Finset.sup'_le Finset.univ_nonempty _ fun s _ ↦ ?_
  rw [div_le_iff₀ (by linarith [hξt1 s]), Pi.sub_apply,
    abs_of_nonneg (sub_nonneg.mpr (sspVFunc_le_sspVStar hSSP hAll (π (m + 1)) s))]
  obtain ⟨aStar, -, haStar⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (sspQStar s_tm P r hAll s)
  have hVStar : sspVStar s_tm P r hAll s = sspQStar s_tm P r hAll s aStar := by
    rw [sspVStar_apply, haStar]
  have hVk_ge : ∑ a : A, (π (m + 1) s a).toReal * sspDspiQbar s_tm P r β π (m + 1) s a ≤
      sspVFunc s_tm P r (π (m + 1)) s :=
    Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hQbar_le s a) ENNReal.toReal_nonneg
  have hexpl := hdspi.2 m s (PMF.pure aStar)
  have hpure : ∑ a : A, ((PMF.pure aStar) a).toReal * sspDspiQbar s_tm P r β π (m + 1) s a =
      sspDspiQbar s_tm P r β π (m + 1) s aStar := by
    classical simp [PMF.pure_apply, apply_ite ENNReal.toReal]
  rw [hpure] at hexpl
  have hη_nn : 0 ≤ dspiEta τ β m := dspiEta_nonneg hτ (fun j ↦ (hβ j).2) m
  have hq_diff : sspQStar s_tm P r hAll s aStar - sspDspiQbar s_tm P r β π (m + 1) s aStar ≤
      weightedNorm ξ (sspQStar s_tm P r hAll - sspDspiQbar s_tm P r β π (m + 1)) * ξ_t s := by
    have h1 := (abs_le.mp (abs_le_weightedNorm_mul hξ0
      (sspQStar s_tm P r hAll - sspDspiQbar s_tm P r β π (m + 1)) s aStar)).2
    rw [Pi.sub_apply, Pi.sub_apply] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (Finset.le_sup' (ξ s) (Finset.mem_univ aStar)) (weightedNorm_nonneg hξ0 _))
  have hν_bd : dspiEta τ β m * ν (π (m + 1) s) ≤
      dspiEta τ β (m.succ - 1) * ν_max * ξ_t s := by
    rw [Nat.succ_sub_one]
    exact (mul_le_mul_of_nonneg_left (hν (π (m + 1) s)).2 hη_nn).trans
      (le_mul_of_one_le_right (mul_nonneg hη_nn hνmax0) (hξt1 s))
  linarith [mul_nonneg hη_nn (hν (PMF.pure aStar)).1]

/-- **Value-gap translation Lemma Part 1 (unweighted form, )**:
for all `k ≥ 1`, `‖V^* - V^{π_k}‖_{\tilde{\xi}} ≤ ‖Q^* - \bar{Q}_k‖_∞ + η_{k-1} ν_{max}`. -/
theorem weightedStateNorm_sspVStar_sub_sspVFunc_le_norm [Nonempty (NonTerm S₀ s_tm)] [Nonempty A]
    (hSSP : IsSSP s_tm P r) (hAll : AllProper s_tm P) {ν : PMF A → ℝ} {ν_max : ℝ}
    (hν : ∀ μ : PMF A, 0 ≤ ν μ ∧ ν μ ≤ ν_max) {τ : ℝ} (hτ : 0 ≤ τ)
    {β : ℕ → ℝ} (hβ₀ : β 0 = 1) (hβ : ∀ k, 0 < β k ∧ β k ≤ 1)
    {π : ℕ → NonTerm S₀ s_tm → PMF A} (hdspi : IsSSPDSPIExplicit s_tm P r ν τ β π)
    {ξ : NonTerm S₀ s_tm → A → ℝ} (hξ1 : ∀ s a, 1 < ξ s a) {k : ℕ} (hk : 1 ≤ k) :
    weightedStateNorm (fun s ↦ Finset.univ.sup' Finset.univ_nonempty (ξ s))
        (sspVStar s_tm P r hAll - sspVFunc s_tm P r (π k)) ≤
      ‖sspQStar s_tm P r hAll - sspDspiQbar s_tm P r β π k‖ +
        dspiEta τ β (k - 1) * ν_max :=
  (weightedStateNorm_sspVStar_sub_sspVFunc_le hSSP hAll hν hτ hβ₀ hβ hdspi hξ1 hk).trans
    (add_le_add_left (weightedNorm_le_norm (fun s a ↦ (hξ1 s a).le) _) _)

/-- One-step SSP `Q`-gap bound `‖Q^* - Q^π‖_∞ ≤ ‖V^* - V^π‖_∞`. -/
lemma norm_sspQStar_sub_sspQFunc_le [Nonempty (NonTerm S₀ s_tm)] [Nonempty A]
    (hSSP : IsSSP s_tm P r) (hAll : AllProper s_tm P) (π : NonTerm S₀ s_tm → PMF A) :
    ‖sspQStar s_tm P r hAll - sspQFunc s_tm P r π‖ ≤
      ‖sspVStar s_tm P r hAll - sspVFunc s_tm P r π‖ := by
  refine (pi_norm_q_le_iff (norm_nonneg _) _).mpr fun s a ↦ ?_
  rw [Pi.sub_apply, Pi.sub_apply,
    abs_of_nonneg (sub_nonneg.mpr (sspQFunc_le_sspQStar hSSP hAll π s a))]
  have hfpStar := congrFun (congrFun (sspOptBellmanQ_sspQStar P r hAll) s) a
  have hfpπ := congrFun (congrFun (sspBellmanQ_sspQFunc hSSP (hAll π)) s) a
  rw [← hfpStar, ← hfpπ, sspOptBellmanQ_apply, sspBellmanQ_apply, add_sub_add_left_eq_sub,
    ← Finset.sum_sub_distrib]
  calc ∑ s' : NonTerm S₀ s_tm,
        ((P s.1 a s'.1).toReal *
          Finset.univ.sup' Finset.univ_nonempty (sspQStar s_tm P r hAll s') -
          (P s.1 a s'.1).toReal * ∑ a' : A, (π s' a').toReal * sspQFunc s_tm P r π s' a')
      = ∑ s' : NonTerm S₀ s_tm,
          (P s.1 a s'.1).toReal * (sspVStar s_tm P r hAll s' - sspVFunc s_tm P r π s') :=
        Finset.sum_congr rfl fun s' _ ↦ by rw [sspVStar_apply, sspVFunc_apply, mul_sub]
    _ ≤ (∑ s' : NonTerm S₀ s_tm, (P s.1 a s'.1).toReal) *
          ‖sspVStar s_tm P r hAll - sspVFunc s_tm P r π‖ := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left
          ((le_abs_self _).trans (by
            simpa [Pi.sub_apply] using abs_v_le_pi_norm
              (sspVStar s_tm P r hAll - sspVFunc s_tm P r π) s')) ENNReal.toReal_nonneg
    _ ≤ 1 * ‖sspVStar s_tm P r hAll - sspVFunc s_tm P r π‖ :=
        mul_le_mul_of_nonneg_right (sum_nonTerm_prob_le_one s_tm P s.1 a) (norm_nonneg _)
    _ = ‖sspVStar s_tm P r hAll - sspVFunc s_tm P r π‖ := one_mul _

/-- **Value-gap translation Lemma Part 2**:
when `β_0 = 1`, `‖Q^* - \bar{Q}_1‖_∞ ≤ ‖V^* - V^{π_0}‖_∞`. -/
theorem norm_sspQStar_sub_sspDspiQbar_one_le [Nonempty (NonTerm S₀ s_tm)] [Nonempty A]
    (hSSP : IsSSP s_tm P r) (hAll : AllProper s_tm P) {β : ℕ → ℝ} (hβ₀ : β 0 = 1)
    (π : ℕ → NonTerm S₀ s_tm → PMF A) :
    ‖sspQStar s_tm P r hAll - sspDspiQbar s_tm P r β π 1‖ ≤
      ‖sspVStar s_tm P r hAll - sspVFunc s_tm P r (π 0)‖ := by
  have hbar1 : sspDspiQbar s_tm P r β π 1 = sspQFunc s_tm P r (π 0) := by
    ext s a; simp [sspDspiQbar_apply, hβ₀]
  rw [hbar1]; exact norm_sspQStar_sub_sspQFunc_le hSSP hAll (π 0)
end SSPContractionRecursion

/-! ### 4. Finite-Time Convergence Rates and Iteration Complexities for SSP DSPI and NPG -/

section SSPMainConvergence
variable {S₀ A : Type*} [Fintype S₀] [DecidableEq S₀] [Fintype A]
  {s_tm : S₀} {P : S₀ → A → PMF S₀} {r : S₀ → A → ℝ}

/-- Combined value-gap bound (`\eqref{eq:final_recursion_SSP}`) for general stepsizes `β_k`. -/
theorem weightedStateNorm_sspVStar_sub_sspVFunc_unrolled_le
    [Nonempty (NonTerm S₀ s_tm)] [Nonempty A] (hSSP : IsSSP s_tm P r) (hAll : AllProper s_tm P)
    {ν : PMF A → ℝ} {ν_max : ℝ} (hν : ∀ μ : PMF A, 0 ≤ ν μ ∧ ν μ ≤ ν_max) {τ : ℝ} (hτ : 0 ≤ τ)
    {β : ℕ → ℝ} (hβ₀ : β 0 = 1) (hβ : ∀ k, 0 < β k ∧ β k ≤ 1)
    {π : ℕ → NonTerm S₀ s_tm → PMF A} (hdspi : IsSSPDSPIExplicit s_tm P r ν τ β π)
    {ξ : NonTerm S₀ s_tm → A → ℝ} {κ : ℝ} (hξ1 : ∀ s a, 1 < ξ s a)
    (hκ : ∀ s a, (ξ s a - 1) / ξ s a ≤ κ) (hκIoo : κ ∈ Set.Ioo (0 : ℝ) 1)
    (hcontr : ∀ Q₁ Q₂ : NonTerm S₀ s_tm → A → ℝ,
      weightedNorm ξ (sspOptBellmanQ s_tm P r Q₁ - sspOptBellmanQ s_tm P r Q₂) ≤
        κ * weightedNorm ξ (Q₁ - Q₂)) {k : ℕ} (hk : 1 ≤ k) :
    weightedStateNorm (fun s ↦ Finset.univ.sup' Finset.univ_nonempty (ξ s))
        (sspVStar s_tm P r hAll - sspVFunc s_tm P r (π k)) ≤
      (∏ j ∈ Finset.Icc 1 (k - 1), (1 - (1 - κ) * β j)) *
          ‖sspVStar s_tm P r hAll - sspVFunc s_tm P r (π 0)‖ +
        sspKappaPrime κ * ν_max *
          ∑ i ∈ Finset.Icc 1 (k - 1), β i * dspiEta τ β (i - 1) *
            ∏ j ∈ Finset.Icc (i + 1) (k - 1), (1 - (1 - κ) * β j) +
        dspiEta τ β (k - 1) * ν_max := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  have hνbd : BddAbove (Set.range ν) := ⟨ν_max, by rintro _ ⟨μ, rfl⟩; exact (hν μ).2⟩
  have hbell := isSSPDSPIBellman_of_isSSPDSPIExplicit s_tm P r hτ (fun j ↦ (hβ j).2) hνbd hdspi
  have htrans1 := weightedStateNorm_sspVStar_sub_sspVFunc_le hSSP hAll hν hτ hβ₀ hβ hdspi hξ1 hk
  have hrec := weightedNorm_sspQStar_sub_sspDspiQbar_le hSSP hAll hν hτ hβ₀ hβ hbell
    hξ1 hκ hκIoo hcontr m
  have hq1 : weightedNorm ξ (sspQStar s_tm P r hAll - sspDspiQbar s_tm P r β π 1) ≤
      ‖sspVStar s_tm P r hAll - sspVFunc s_tm P r (π 0)‖ :=
    (weightedNorm_le_norm (fun s a ↦ (hξ1 s a).le) _).trans
      (norm_sspQStar_sub_sspDspiQbar_one_le hSSP hAll hβ₀ π)
  have hprod_nn : 0 ≤ ∏ j ∈ Finset.Icc 1 m, (1 - (1 - κ) * β j) :=
    Finset.prod_nonneg fun j _ ↦ by
      have h1 : (1 - κ) * β j ≤ 1 * 1 :=
        mul_le_mul (by linarith [hκIoo.1]) (hβ j).2 (hβ j).1.le zero_le_one
      linarith
  rw [Nat.succ_sub_one] at htrans1 ⊢
  linarith [mul_le_mul_of_nonneg_left hq1 hprod_nn]

/-- **Main SSP DSPI finite-time convergence theorem (, fixed `(ξ, κ)`)**:
with `β_0 = 1` and `β_k = β ∈ (0, 1]` for all `k ≥ 1`, for every `k ≥ 1`,
`‖V^* - V^{π_k}‖_∞ ≤ (1 - (1 - κ) β)^{k - 1} ((‖V^* - V^{π_0}‖_∞ + 2 τ ν_{max}) / (1 - κ))`. -/
theorem norm_sspVStar_sub_sspVFunc_le_of_isSSPDSPIExplicit_contraction
    [Nonempty (NonTerm S₀ s_tm)] [Nonempty A] (hSSP : IsSSP s_tm P r) (hAll : AllProper s_tm P)
    {ν : PMF A → ℝ} {ν_max : ℝ} (hν : ∀ μ : PMF A, 0 ≤ ν μ ∧ ν μ ≤ ν_max) {τ : ℝ} (hτ : 0 ≤ τ)
    {β_val : ℝ} (hβ₀_pos : 0 < β_val) (hβ_le : β_val ≤ 1)
    {β : ℕ → ℝ} (hβ₀ : β 0 = 1) (hβk : ∀ k ≥ 1, β k = β_val)
    {π : ℕ → NonTerm S₀ s_tm → PMF A} (hdspi : IsSSPDSPIExplicit s_tm P r ν τ β π)
    {ξ : NonTerm S₀ s_tm → A → ℝ} {κ : ℝ} (hξ1 : ∀ s a, 1 < ξ s a)
    (hκ : ∀ s a, (ξ s a - 1) / ξ s a ≤ κ) (hκIoo : κ ∈ Set.Ioo (0 : ℝ) 1)
    (hcontr : ∀ Q₁ Q₂ : NonTerm S₀ s_tm → A → ℝ,
      weightedNorm ξ (sspOptBellmanQ s_tm P r Q₁ - sspOptBellmanQ s_tm P r Q₂) ≤
        κ * weightedNorm ξ (Q₁ - Q₂)) {k : ℕ} (hk : 1 ≤ k) :
    ‖sspVStar s_tm P r hAll - sspVFunc s_tm P r (π k)‖ ≤
      (1 - (1 - κ) * β_val) ^ (k - 1) *
        ((‖sspVStar s_tm P r hAll - sspVFunc s_tm P r (π 0)‖ + 2 * τ * ν_max) / (1 - κ)) := by
  obtain ⟨a₀⟩ := ‹Nonempty A›
  have hνmax0 : 0 ≤ ν_max := (hν (PMF.pure a₀)).1.trans (hν (PMF.pure a₀)).2
  have hξ0 : ∀ s a, 0 < ξ s a := fun s a ↦ by linarith [hξ1 s a]
  have hβ_all : ∀ j, 0 < β j ∧ β j ≤ 1 := fun j ↦ by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [hβ₀]; exact ⟨zero_lt_one, le_rfl⟩
    · rw [hβk j hj]; exact ⟨hβ₀_pos, hβ_le⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  have hunroll := weightedStateNorm_sspVStar_sub_sspVFunc_unrolled_le hSSP hAll hν hτ hβ₀ hβ_all
    hdspi hξ1 hκ hκIoo hcontr hk
  rw [Nat.succ_sub_one] at hunroll ⊢
  have hprod : ∏ j ∈ Finset.Icc 1 m, (1 - (1 - κ) * β j) = (1 - (1 - κ) * β_val) ^ m := by
    rw [Finset.prod_congr rfl fun j hj ↦ by rw [hβk j (Finset.mem_Icc.mp hj).1],
      Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]
  have hη : ∀ n : ℕ, dspiEta τ β n = τ * (1 - β_val) ^ n := fun n ↦ by
    rw [dspiEta_apply, Finset.prod_congr rfl fun j hj ↦ by rw [hβk j (Finset.mem_Icc.mp hj).1],
      Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]
  have hsum_term : sspKappaPrime κ * ν_max *
      ∑ i ∈ Finset.Icc 1 m, β i * dspiEta τ β (i - 1) *
        ∏ j ∈ Finset.Icc (i + 1) m, (1 - (1 - κ) * β j) =
      (sspKappaPrime κ / κ) * τ * ν_max * ((1 - (1 - κ) * β_val) ^ m - (1 - β_val) ^ m) := by
    have hcongr : ∀ i ∈ Finset.Icc 1 m,
        β i * dspiEta τ β (i - 1) * ∏ j ∈ Finset.Icc (i + 1) m, (1 - (1 - κ) * β j) =
          β_val * τ * ((1 - β_val) ^ (i - 1) * (1 - (1 - κ) * β_val) ^ (m - i)) := fun i hi ↦ by
      have him : i ≤ m := (Finset.mem_Icc.mp hi).2
      rw [hβk i (Finset.mem_Icc.mp hi).1, hη (i - 1)]
      have hp : ∏ j ∈ Finset.Icc (i + 1) m, (1 - (1 - κ) * β j) =
          (1 - (1 - κ) * β_val) ^ (m - i) := by
        rw [Finset.prod_congr rfl fun j hj ↦ by
            rw [hβk j (by have := (Finset.mem_Icc.mp hj).1; omega)],
          Finset.prod_const, Nat.card_Icc, show m + 1 - (i + 1) = m - i by omega]
      rw [hp]; ring
    rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum]
    have hκne : κ ≠ 0 := hκIoo.1.ne'
    calc sspKappaPrime κ * ν_max * (β_val * τ *
          ∑ i ∈ Finset.Icc 1 m, (1 - β_val) ^ (i - 1) * (1 - (1 - κ) * β_val) ^ (m - i))
        = (sspKappaPrime κ / κ) * τ * ν_max * (κ * β_val *
            ∑ i ∈ Finset.Icc 1 m, (1 - β_val) ^ (i - 1) * (1 - (1 - κ) * β_val) ^ (m - i)) := by
          field_simp [hκne]
      _ = (sspKappaPrime κ / κ) * τ * ν_max *
            ((1 - (1 - κ) * β_val) ^ m - (1 - β_val) ^ m) := by rw [dspi_geom_sum_eq]
  rw [hprod, hsum_term, hη m] at hunroll
  obtain ⟨_, hkp_le⟩ := sspKappaPrime_div_bounds hκIoo.1 hκIoo.2
  have h1β_nn : 0 ≤ (1 - β_val) ^ m := pow_nonneg (sub_nonneg.mpr hβ_le) m
  have h1κβ_nn : 0 ≤ (1 - (1 - κ) * β_val) ^ m := pow_nonneg (by
    have h1 : (1 - κ) * β_val ≤ 1 * 1 :=
      mul_le_mul (by linarith [hκIoo.1]) hβ_le hβ₀_pos.le zero_le_one
    linarith) m
  have hτν_nn : 0 ≤ τ * ν_max := mul_nonneg hτ hνmax0
  have hw_le : weightedStateNorm (fun s ↦ Finset.univ.sup' Finset.univ_nonempty (ξ s))
      (sspVStar s_tm P r hAll - sspVFunc s_tm P r (π m.succ)) ≤
      (1 - (1 - κ) * β_val) ^ m *
        (‖sspVStar s_tm P r hAll - sspVFunc s_tm P r (π 0)‖ + 2 * τ * ν_max) := by
    have hrew : (1 - (1 - κ) * β_val) ^ m *
          ‖sspVStar s_tm P r hAll - sspVFunc s_tm P r (π 0)‖ +
        sspKappaPrime κ / κ * τ * ν_max * ((1 - (1 - κ) * β_val) ^ m - (1 - β_val) ^ m) +
        τ * (1 - β_val) ^ m * ν_max =
      (1 - (1 - κ) * β_val) ^ m * ‖sspVStar s_tm P r hAll - sspVFunc s_tm P r (π 0)‖ +
        (sspKappaPrime κ / κ) * (τ * ν_max * (1 - (1 - κ) * β_val) ^ m) +
        (1 - sspKappaPrime κ / κ) * (τ * ν_max * (1 - β_val) ^ m) := by ring
    have h2 := mul_le_mul_of_nonneg_right hkp_le (mul_nonneg hτν_nn h1κβ_nn)
    have h3 : (1 - sspKappaPrime κ / κ) * (τ * ν_max * (1 - β_val) ^ m) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (mul_nonneg hτν_nn h1β_nn)
    linarith [hunroll, hrew]
  have h1κ_pos : 0 < 1 - κ := sub_pos.mpr hκIoo.2
  rw [← mul_div_assoc, le_div_iff₀ h1κ_pos, mul_comm _ (1 - κ)]
  exact (one_sub_mul_norm_le_weightedStateNorm hξ0 hκ _).trans hw_le

private lemma exists_ssp_contraction_le [Nonempty (NonTerm S₀ s_tm)] [Nonempty A]
    (hAll : AllProper s_tm P) :
    ∃ (ξ : NonTerm S₀ s_tm → A → ℝ) (κ : ℝ),
      (∀ s a, 1 < ξ s a) ∧ (∀ s a, (ξ s a - 1) / ξ s a ≤ κ) ∧ κ ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∀ Q₁ Q₂ : NonTerm S₀ s_tm → A → ℝ,
        weightedNorm ξ (sspOptBellmanQ s_tm P r Q₁ - sspOptBellmanQ s_tm P r Q₂) ≤
          κ * weightedNorm ξ (Q₁ - Q₂) := by
  obtain ⟨ξ, κ, hξ1, hκdef, hκIoo, hcontr, _⟩ := exists_weighted_contraction s_tm P hAll
  refine ⟨ξ, κ, hξ1, fun s a ↦ ?_, hκIoo, hcontr r⟩
  rw [hκdef]
  exact Finset.le_sup' (fun p : NonTerm S₀ s_tm × A ↦ (ξ p.1 p.2 - 1) / ξ p.1 p.2)
    (Finset.mem_univ (s, a))

/-- **Main SSP DSPI finite-time convergence theorem (, existential `κ`)**:
there exists `κ ∈ (0, 1)` (depending only on `(s_tm, P)`) such that for all `k ≥ 1`,
`‖V^* - V^{π_k}‖_∞ ≤ (1 - (1 - κ) β)^{k - 1} ((‖V^* - V^{π_0}‖_∞ + 2 τ ν_{max}) / (1 - κ))`. -/
theorem ssp_dspi_geometric_convergence [Nonempty (NonTerm S₀ s_tm)] [Nonempty A]
    (hSSP : IsSSP s_tm P r) (hAll : AllProper s_tm P) {ν : PMF A → ℝ} {ν_max : ℝ}
    (hν : ∀ μ : PMF A, 0 ≤ ν μ ∧ ν μ ≤ ν_max) {τ : ℝ} (hτ : 0 ≤ τ)
    {β_val : ℝ} (hβ₀_pos : 0 < β_val) (hβ_le : β_val ≤ 1)
    {β : ℕ → ℝ} (hβ₀ : β 0 = 1) (hβk : ∀ k ≥ 1, β k = β_val)
    {π : ℕ → NonTerm S₀ s_tm → PMF A} (hdspi : IsSSPDSPIExplicit s_tm P r ν τ β π) :
    ∃ κ ∈ Set.Ioo (0 : ℝ) 1, ∀ {k : ℕ}, 1 ≤ k →
      ‖sspVStar s_tm P r hAll - sspVFunc s_tm P r (π k)‖ ≤
        (1 - (1 - κ) * β_val) ^ (k - 1) *
          ((‖sspVStar s_tm P r hAll - sspVFunc s_tm P r (π 0)‖ + 2 * τ * ν_max) / (1 - κ)) := by
  obtain ⟨ξ, κ, hξ1, hκ, hκIoo, hcontr⟩ := exists_ssp_contraction_le hAll
  exact ⟨κ, hκIoo, fun {k} hk ↦ norm_sspVStar_sub_sspVFunc_le_of_isSSPDSPIExplicit_contraction
    hSSP hAll hν hτ hβ₀_pos hβ_le hβ₀ hβk hdspi hξ1 hκ hκIoo hcontr hk⟩

private lemma norm_sspVStar_sub_sspVFunc_le_inv_sq [Nonempty (NonTerm S₀ s_tm)] [Nonempty A]
    (hSSP : IsSSP s_tm P r) (hAll : AllProper s_tm P)
    {ξ : NonTerm S₀ s_tm → A → ℝ} {κ : ℝ} (hξ1 : ∀ s a, 1 < ξ s a)
    (hκ : ∀ s a, (ξ s a - 1) / ξ s a ≤ κ) (hκIoo : κ ∈ Set.Ioo (0 : ℝ) 1)
    (hcontr : ∀ Q₁ Q₂ : NonTerm S₀ s_tm → A → ℝ,
      weightedNorm ξ (sspOptBellmanQ s_tm P r Q₁ - sspOptBellmanQ s_tm P r Q₂) ≤
        κ * weightedNorm ξ (Q₁ - Q₂)) (π₀ : NonTerm S₀ s_tm → PMF A) :
    ‖sspVStar s_tm P r hAll - sspVFunc s_tm P r π₀‖ ≤ ((1 - κ)⁻¹) ^ 2 := by
  have hξ0 : ∀ s a, 0 < ξ s a := fun s a ↦ by linarith [hξ1 s a]
  have h1κ_pos : 0 < 1 - κ := sub_pos.mpr hκIoo.2
  have hcontr_π₀ : ∀ Q₁ Q₂ : NonTerm S₀ s_tm → A → ℝ,
      weightedNorm ξ (sspBellmanQ s_tm P r π₀ Q₁ - sspBellmanQ s_tm P r π₀ Q₂) ≤
        κ * weightedNorm ξ (Q₁ - Q₂) := fun Q₁ Q₂ ↦ by
    let D : NonTerm S₀ s_tm → A → ℝ := fun u b ↦ |Q₁ u b - Q₂ u b|
    have hD_norm : weightedNorm ξ (D - 0) = weightedNorm ξ (Q₁ - Q₂) := by
      simp [weightedNorm_def, D]
    refine (weightedNorm_le_iff hξ0 _).mpr fun s a ↦ ?_
    have hopt := (abs_le.mp (abs_le_weightedNorm_mul hξ0
      (sspOptBellmanQ s_tm P r D - sspOptBellmanQ s_tm P r 0) s a)).2
    rw [Pi.sub_apply, Pi.sub_apply, sspOptBellmanQ_apply, sspOptBellmanQ_apply,
      add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib] at hopt
    simp_rw [Pi.zero_apply, Finset.sup'_const, mul_zero, sub_zero] at hopt
    have hpt : |sspBellmanQ s_tm P r π₀ Q₁ s a - sspBellmanQ s_tm P r π₀ Q₂ s a| ≤
        ∑ s' : NonTerm S₀ s_tm, (P s.1 a s'.1).toReal *
          Finset.univ.sup' Finset.univ_nonempty (D s') := by
      rw [sspBellmanQ_apply, sspBellmanQ_apply, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s' _ ↦ ?_)
      rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      have hsub : ∀ a', (π₀ s' a').toReal * Q₁ s' a' - (π₀ s' a').toReal * Q₂ s' a' =
          (π₀ s' a').toReal * (Q₁ s' a' - Q₂ s' a') := fun _ ↦ (mul_sub _ _ _).symm
      simp_rw [hsub]
      exact mul_le_mul_of_nonneg_left (abs_sum_pmf_mul_le (π₀ s') fun a' ↦
        Finset.le_sup' (D s') (Finset.mem_univ a')) ENNReal.toReal_nonneg
    calc |sspBellmanQ s_tm P r π₀ Q₁ s a - sspBellmanQ s_tm P r π₀ Q₂ s a|
        ≤ weightedNorm ξ (sspOptBellmanQ s_tm P r D - sspOptBellmanQ s_tm P r 0) * ξ s a :=
          hpt.trans hopt
      _ ≤ (κ * weightedNorm ξ (D - 0)) * ξ s a :=
          mul_le_mul_of_nonneg_right (hcontr D 0) (hξ0 s a).le
      _ = κ * weightedNorm ξ (Q₁ - Q₂) * ξ s a := by rw [hD_norm]
  have hw := weightedNorm_sspQFunc_le hSSP (hAll π₀) hξ1 hκIoo.2 hcontr_π₀
  have hnorm_q : ‖sspQFunc s_tm P r π₀‖ ≤ ((1 - κ)⁻¹) ^ 2 := by
    have h1 := (one_sub_mul_norm_le_weightedNorm hξ0 hκ (sspQFunc s_tm P r π₀)).trans hw
    have h2 := (le_inv_mul_iff₀ h1κ_pos).mpr h1
    rwa [sq, inv_mul_eq_div, div_eq_mul_inv]
  refine (pi_norm_le_iff_of_nonneg (sq_nonneg _)).mpr fun s ↦ ?_
  rw [Pi.sub_apply, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr (sspVFunc_le_sspVStar hSSP hAll π₀ s))]
  have hvStar_nonpos : sspVStar s_tm P r hAll s ≤ 0 := by
    rw [sspVStar_apply]
    exact Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ sspQStar_le_zero hSSP hAll s a
  have hneg_v0 : -sspVFunc s_tm P r π₀ s ≤ ‖sspQFunc s_tm P r π₀‖ := by
    rw [sspVFunc_apply]
    calc -(∑ a : A, (π₀ s a).toReal * sspQFunc s_tm P r π₀ s a)
        ≤ |∑ a : A, (π₀ s a).toReal * sspQFunc s_tm P r π₀ s a| := neg_le_abs _
      _ ≤ ‖sspQFunc s_tm P r π₀‖ := abs_sum_pmf_mul_le (π₀ s) fun a ↦
          abs_q_le_pi_norm (sspQFunc s_tm P r π₀) s a
  linarith

private lemma complexity_from_geom_bound {κ ε c : ℝ} (hκIoo : κ ∈ Set.Ioo (0 : ℝ) 1)
    (hε : 0 < ε) (hc_le : c ≤ 2) {v : ℕ → ℝ} (hv₀ : v 0 ≤ ((1 - κ)⁻¹) ^ 2)
    (hstep : ∀ {k : ℕ}, 1 ≤ k →
      v k ≤ (1 - (1 - κ) * (1 / 2)) ^ (k - 1) * ((v 0 + c) / (1 - κ)))
    {k : ℕ} (hk : 1 + 2 * (1 - κ)⁻¹ * Real.log (3 / (ε * (1 - κ) ^ 3)) ≤ (k : ℝ)) :
    v k ≤ ε := by
  have h1κ_pos : 0 < 1 - κ := sub_pos.mpr hκIoo.2
  have h1κ_lt1 : 1 - κ < 1 := by linarith [hκIoo.1]
  have h1_le_inv_sq : (1 : ℝ) ≤ ((1 - κ)⁻¹) ^ 2 := by
    have hinv : 1 ≤ (1 - κ)⁻¹ := (one_le_inv₀ h1κ_pos).mpr h1κ_lt1.le; nlinarith
  have hC_le : (v 0 + c) / (1 - κ) ≤ 3 / (1 - κ) ^ 3 := by
    calc (v 0 + c) / (1 - κ) ≤ (3 * ((1 - κ)⁻¹) ^ 2) / (1 - κ) :=
          div_le_div_of_nonneg_right (by linarith) h1κ_pos.le
      _ = 3 / (1 - κ) ^ 3 := by field_simp [h1κ_pos.ne']
  have hvk_bd : v k ≤ (1 - (1 - κ) * (1 / 2)) ^ (k - 1) * (3 / (1 - κ) ^ 3) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · simp only [Nat.zero_sub, pow_zero, one_mul]
      have h1 : ((1 - κ)⁻¹) ^ 2 ≤ 3 / (1 - κ) ^ 3 := by
        rw [inv_pow, inv_eq_one_div, div_le_div_iff₀ (pow_pos h1κ_pos 2) (pow_pos h1κ_pos 3)]
        nlinarith [pow_pos h1κ_pos 2]
      exact hv₀.trans h1
    · exact (hstep hk1).trans (mul_le_mul_of_nonneg_left hC_le (pow_nonneg (by linarith) _))
  have hC_pos : 0 < 3 / (1 - κ) ^ 3 := div_pos (by norm_num) (pow_pos h1κ_pos 3)
  set r : ℝ := 1 - (1 - κ) * (1 / 2)
  have hr_pos : 0 < r := by dsimp only [r]; linarith
  have hr_le1 : r ≤ 1 := by dsimp only [r]; linarith
  rcases le_or_gt (3 / (ε * (1 - κ) ^ 3)) 1 with hsmall | hlarge
  · have hC_eps : 3 / (1 - κ) ^ 3 ≤ ε := by
      rw [div_le_one (mul_pos hε (pow_pos h1κ_pos 3))] at hsmall
      exact (div_le_iff₀ (pow_pos h1κ_pos 3)).mpr hsmall
    exact hvk_bd.trans
      ((mul_le_mul_of_nonneg_right (pow_le_one₀ hr_pos.le hr_le1) hC_pos.le).trans
        ((one_mul _).trans_le hC_eps))
  · have hlog_pos : 0 < Real.log (3 / (ε * (1 - κ) ^ 3)) := Real.log_pos hlarge
    have hrhs_gt1 : 1 < 1 + 2 * (1 - κ)⁻¹ * Real.log (3 / (ε * (1 - κ) ^ 3)) := by
      have : 0 < 2 * (1 - κ)⁻¹ * Real.log (3 / (ε * (1 - κ) ^ 3)) :=
        mul_pos (mul_pos zero_lt_two (inv_pos.mpr h1κ_pos)) hlog_pos
      linarith
    have hk1 : 1 ≤ k := by
      by_contra h0; push Not at h0; interval_cases k; norm_num at hk; linarith
    have hm_ge : 2 * (1 - κ)⁻¹ * Real.log (3 / (ε * (1 - κ) ^ 3)) ≤ ((k - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hk1, Nat.cast_one]; linarith
    have hneg_log_r : (1 - κ) / 2 ≤ -Real.log r := by
      have h1 := Real.log_le_sub_one_of_pos hr_pos; dsimp only [r] at h1 ⊢; linarith
    have hprod_ge : Real.log (3 / (ε * (1 - κ) ^ 3)) ≤ ((k - 1 : ℕ) : ℝ) * (-Real.log r) := by
      calc Real.log (3 / (ε * (1 - κ) ^ 3))
          = (2 * (1 - κ)⁻¹ * Real.log (3 / (ε * (1 - κ) ^ 3))) * ((1 - κ) / 2) := by
            field_simp [h1κ_pos.ne']
        _ ≤ ((k - 1 : ℕ) : ℝ) * (-Real.log r) :=
            mul_le_mul hm_ge hneg_log_r (div_nonneg h1κ_pos.le zero_le_two) (Nat.cast_nonneg _)
    have hexp_le : r ^ (k - 1) ≤ (ε * (1 - κ) ^ 3) / 3 := by
      rw [← Real.exp_log (pow_pos hr_pos (k - 1)), Real.log_pow]
      have harg : ((k - 1 : ℕ) : ℝ) * Real.log r ≤ Real.log ((ε * (1 - κ) ^ 3) / 3) := by
        rw [← inv_div, Real.log_inv]; linarith
      exact (Real.exp_le_exp.mpr harg).trans_eq
        (Real.exp_log (div_pos (mul_pos hε (pow_pos h1κ_pos 3)) (by norm_num)))
    exact hvk_bd.trans (calc r ^ (k - 1) * (3 / (1 - κ) ^ 3)
        ≤ ((ε * (1 - κ) ^ 3) / 3) * (3 / (1 - κ) ^ 3) :=
          mul_le_mul_of_nonneg_right hexp_le hC_pos.le
      _ = ε := by field_simp [h1κ_pos.ne'])

/-- **Iteration complexity of SSP DSPI (, fixed `(ξ, κ)`)**:
with `β_0 = 1`, `β_k = 1 / 2` for `k ≥ 1`, and `τ * ν_{max} ≤ 1`,
`‖V^* - V^{π_k}‖_∞ ≤ ε` whenever `k ≥ 1 + 2 (1 - κ)^{-1} \log(3 / (ε (1 - κ)^3))`. -/
theorem ssp_dspi_iteration_complexity_contraction [Nonempty (NonTerm S₀ s_tm)] [Nonempty A]
    (hSSP : IsSSP s_tm P r) (hAll : AllProper s_tm P) {ν : PMF A → ℝ} {ν_max : ℝ}
    (hν : ∀ μ : PMF A, 0 ≤ ν μ ∧ ν μ ≤ ν_max) {τ : ℝ} (hτ : 0 ≤ τ) (hτν : τ * ν_max ≤ 1)
    {β : ℕ → ℝ} (hβ₀ : β 0 = 1) (hβk : ∀ k ≥ 1, β k = 1 / 2)
    {π : ℕ → NonTerm S₀ s_tm → PMF A} (hdspi : IsSSPDSPIExplicit s_tm P r ν τ β π)
    {ξ : NonTerm S₀ s_tm → A → ℝ} {κ : ℝ} (hξ1 : ∀ s a, 1 < ξ s a)
    (hκ : ∀ s a, (ξ s a - 1) / ξ s a ≤ κ) (hκIoo : κ ∈ Set.Ioo (0 : ℝ) 1)
    (hcontr : ∀ Q₁ Q₂ : NonTerm S₀ s_tm → A → ℝ,
      weightedNorm ξ (sspOptBellmanQ s_tm P r Q₁ - sspOptBellmanQ s_tm P r Q₂) ≤
        κ * weightedNorm ξ (Q₁ - Q₂)) {ε : ℝ} (hε : 0 < ε) {k : ℕ}
    (hk : 1 + 2 * (1 - κ)⁻¹ * Real.log (3 / (ε * (1 - κ) ^ 3)) ≤ (k : ℝ)) :
    ‖sspVStar s_tm P r hAll - sspVFunc s_tm P r (π k)‖ ≤ ε :=
  complexity_from_geom_bound
    (v := fun j ↦ ‖sspVStar s_tm P r hAll - sspVFunc s_tm P r (π j)‖)
    (c := 2 * τ * ν_max) hκIoo hε (by linarith)
    (norm_sspVStar_sub_sspVFunc_le_inv_sq hSSP hAll hξ1 hκ hκIoo hcontr (π 0))
    (fun {j} hj1 ↦ norm_sspVStar_sub_sspVFunc_le_of_isSSPDSPIExplicit_contraction hSSP hAll hν hτ
      (by norm_num) (by norm_num) hβ₀ hβk hdspi hξ1 hκ hκIoo hcontr hj1) hk

/-- **Iteration complexity of SSP DSPI (, existential `κ`)**. -/
theorem ssp_dspi_iteration_complexity [Nonempty (NonTerm S₀ s_tm)] [Nonempty A]
    (hSSP : IsSSP s_tm P r) (hAll : AllProper s_tm P) {ν : PMF A → ℝ} {ν_max : ℝ}
    (hν : ∀ μ : PMF A, 0 ≤ ν μ ∧ ν μ ≤ ν_max) {τ : ℝ} (hτ : 0 ≤ τ) (hτν : τ * ν_max ≤ 1)
    {β : ℕ → ℝ} (hβ₀ : β 0 = 1) (hβk : ∀ k ≥ 1, β k = 1 / 2)
    {π : ℕ → NonTerm S₀ s_tm → PMF A} (hdspi : IsSSPDSPIExplicit s_tm P r ν τ β π) :
    ∃ κ ∈ Set.Ioo (0 : ℝ) 1, ∀ {ε : ℝ}, 0 < ε → ∀ {k : ℕ},
      1 + 2 * (1 - κ)⁻¹ * Real.log (3 / (ε * (1 - κ) ^ 3)) ≤ (k : ℝ) →
        ‖sspVStar s_tm P r hAll - sspVFunc s_tm P r (π k)‖ ≤ ε := by
  obtain ⟨ξ, κ, hξ1, hκ, hκIoo, hcontr⟩ := exists_ssp_contraction_le hAll
  exact ⟨κ, hκIoo, fun {ε} hε {k} hk ↦
    ssp_dspi_iteration_complexity_contraction hSSP hAll hν hτ hτν
      hβ₀ hβk hdspi hξ1 hκ hκIoo hcontr hε hk⟩

private lemma sspVStar_eq_sspVFunc_of_subsingleton [Nonempty (NonTerm S₀ s_tm)] [Nonempty A]
    [Subsingleton A] (hSSP : IsSSP s_tm P r) (hAll : AllProper s_tm P)
    (π : NonTerm S₀ s_tm → PMF A) : sspVStar s_tm P r hAll = sspVFunc s_tm P r π := by
  obtain ⟨d, _, hV⟩ := exists_optimal_det_policy hSSP hAll
  have hpol : (fun s ↦ PMF.pure (d s)) = π := funext fun s ↦ PMF.ext fun a ↦ by
    have hu : ∀ b : A, b = a := fun b ↦ Subsingleton.elim b a
    have hp : (PMF.pure (d s) a).toReal = 1 := by simp [PMF.pure_apply, hu (d s)]
    have hsum := pmf_sum_toReal_eq_one (π s)
    have hπa : (π s a).toReal = 1 := by
      rwa [Finset.sum_eq_single a (fun b _ hb ↦ absurd (hu b) hb)
        (fun h ↦ absurd (Finset.mem_univ a) h)] at hsum
    exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
      (hp.trans hπa.symm)
  rw [← hV, hpol]

/-- **Main SSP NPG finite-time convergence theorem (, fixed `(ξ, κ)`)**:
with `\alpha_0 = \log |A|` and `\alpha_k = \beta \alpha_0 / (1 - \beta)^k` (`\beta \in (0, 1)`),
`‖V^* - V^{π_k}‖_∞ ≤ (1 - (1 - κ) β)^{k - 1} ((‖V^* - V^{π_0}‖_∞ + 2) / (1 - κ))`
for all `k ≥ 1`. -/
theorem norm_sspVStar_sub_sspVFunc_le_of_isSSPNPG_contraction
    [Nonempty (NonTerm S₀ s_tm)] [Nonempty A] (hSSP : IsSSP s_tm P r) (hAll : AllProper s_tm P)
    {β_val : ℝ} (hβ₀_pos : 0 < β_val) (hβ_lt : β_val < 1)
    {α : ℕ → ℝ} (hα₀ : α 0 = Real.log (Fintype.card A))
    (hαk : ∀ k ≥ 1, α k = β_val * α 0 / (1 - β_val) ^ k)
    {θ : ℕ → NonTerm S₀ s_tm → A → ℝ} {π : ℕ → NonTerm S₀ s_tm → PMF A}
    (hnpg : IsSSPNPG s_tm P r α θ π)
    {ξ : NonTerm S₀ s_tm → A → ℝ} {κ : ℝ} (hξ1 : ∀ s a, 1 < ξ s a)
    (hκ : ∀ s a, (ξ s a - 1) / ξ s a ≤ κ) (hκIoo : κ ∈ Set.Ioo (0 : ℝ) 1)
    (hcontr : ∀ Q₁ Q₂ : NonTerm S₀ s_tm → A → ℝ,
      weightedNorm ξ (sspOptBellmanQ s_tm P r Q₁ - sspOptBellmanQ s_tm P r Q₂) ≤
        κ * weightedNorm ξ (Q₁ - Q₂))
    {k : ℕ} (hk : 1 ≤ k) :
    ‖sspVStar s_tm P r hAll - sspVFunc s_tm P r (π k)‖ ≤
      (1 - (1 - κ) * β_val) ^ (k - 1) *
        ((‖sspVStar s_tm P r hAll - sspVFunc s_tm P r (π 0)‖ + 2) / (1 - κ)) := by
  rcases Nat.eq_zero_or_pos (Fintype.card A) with hcard0 | hcard_pos
  · exact absurd hcard0 Fintype.card_ne_zero
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hcard_pos) with hcard1 | hcard2
  · have : Subsingleton A := Fintype.card_le_one_iff_subsingleton.mp hcard1.symm.le
    conv_lhs => rw [sspVStar_eq_sspVFunc_of_subsingleton hSSP hAll (π k)]
    rw [sub_self, norm_zero]
    have hfac : 0 ≤ 1 - (1 - κ) * β_val := by
      have h1 : (1 - κ) * β_val ≤ 1 * 1 :=
        mul_le_mul (by linarith [hκIoo.1]) hβ_lt.le hβ₀_pos.le zero_le_one
      linarith
    exact mul_nonneg (pow_nonneg hfac _) (div_nonneg (by
      linarith [norm_nonneg (sspVStar s_tm P r hAll - sspVFunc s_tm P r (π 0))])
      (sub_pos.mpr hκIoo.2).le)
  · have hα₀_pos : 0 < α 0 := by rw [hα₀]; exact Real.log_pos (by exact_mod_cast hcard2)
    have hα_nn : ∀ j, 0 ≤ α j := fun j ↦ by
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · exact hα₀_pos.le
      · rw [hαk j hj]
        exact div_nonneg (mul_nonneg hβ₀_pos.le hα₀_pos.le)
          (pow_nonneg (sub_pos.mpr hβ_lt).le j)
    let β_seq : ℕ → ℝ := fun j ↦ α j / ∑ i ∈ Finset.range (j + 1), α i
    have hβ₀_eq : β_seq 0 = 1 := by simp [β_seq, div_self hα₀_pos.ne']
    have hβk_eq : ∀ j ≥ 1, β_seq j = β_val := fun j hj ↦
      alpha_schedule_beta_eq hα₀_pos.ne' hβ_lt.ne hαk hj
    have hdspi := isSSPDSPIExplicit_of_isSSPNPG s_tm P r hα₀_pos hα_nn hnpg
    have hν : ∀ μ : PMF A, 0 ≤ InformationTheory.pmfShannonEntropyReal μ ∧
        InformationTheory.pmfShannonEntropyReal μ ≤ Real.log (Fintype.card A) := fun μ ↦
      ⟨InformationTheory.pmfShannonEntropyReal_nonneg μ,
        InformationTheory.pmfShannonEntropyReal_le_log_card μ⟩
    have hres := norm_sspVStar_sub_sspVFunc_le_of_isSSPDSPIExplicit_contraction hSSP hAll
      hν (inv_nonneg.mpr hα₀_pos.le) hβ₀_pos hβ_lt.le hβ₀_eq hβk_eq hdspi hξ1 hκ hκIoo hcontr hk
    have hcancel : (α 0)⁻¹ * Real.log (Fintype.card A) = 1 := by
      rw [hα₀] at hα₀_pos ⊢; exact inv_mul_cancel₀ hα₀_pos.ne'
    rw [show 2 * (α 0)⁻¹ * Real.log (Fintype.card A) = 2 by
      rw [mul_assoc, hcancel, mul_one]] at hres
    exact hres

/-- **Main SSP NPG finite-time convergence theorem (, existential `κ`)**. -/
theorem ssp_npg_geometric_convergence [Nonempty (NonTerm S₀ s_tm)] [Nonempty A]
    (hSSP : IsSSP s_tm P r) (hAll : AllProper s_tm P)
    {β_val : ℝ} (hβ₀_pos : 0 < β_val) (hβ_lt : β_val < 1)
    {α : ℕ → ℝ} (hα₀ : α 0 = Real.log (Fintype.card A))
    (hαk : ∀ k ≥ 1, α k = β_val * α 0 / (1 - β_val) ^ k)
    {θ : ℕ → NonTerm S₀ s_tm → A → ℝ} {π : ℕ → NonTerm S₀ s_tm → PMF A}
    (hnpg : IsSSPNPG s_tm P r α θ π) :
    ∃ κ ∈ Set.Ioo (0 : ℝ) 1, ∀ {k : ℕ}, 1 ≤ k →
      ‖sspVStar s_tm P r hAll - sspVFunc s_tm P r (π k)‖ ≤
        (1 - (1 - κ) * β_val) ^ (k - 1) *
          ((‖sspVStar s_tm P r hAll - sspVFunc s_tm P r (π 0)‖ + 2) / (1 - κ)) := by
  obtain ⟨ξ, κ, hξ1, hκ, hκIoo, hcontr⟩ := exists_ssp_contraction_le hAll
  exact ⟨κ, hκIoo, fun {k} hk ↦ norm_sspVStar_sub_sspVFunc_le_of_isSSPNPG_contraction
    hSSP hAll hβ₀_pos hβ_lt hα₀ hαk hnpg hξ1 hκ hκIoo hcontr hk⟩

/-- **Iteration complexity of SSP NPG (, fixed `(ξ, κ)`)**:
with `\alpha_0 = \log |A|` and `\alpha_k = \log |A| \cdot 2^{k - 1}` for `k ≥ 1`,
`‖V^* - V^{π_k}‖_∞ ≤ ε` whenever `k ≥ 1 + 2 (1 - κ)^{-1} \log(3 / (ε (1 - κ)^3))`. -/
theorem ssp_npg_iteration_complexity_contraction [Nonempty (NonTerm S₀ s_tm)] [Nonempty A]
    (hSSP : IsSSP s_tm P r) (hAll : AllProper s_tm P)
    {α : ℕ → ℝ} (hα₀ : α 0 = Real.log (Fintype.card A))
    (hαk : ∀ k ≥ 1, α k = Real.log (Fintype.card A) * 2 ^ (k - 1))
    {θ : ℕ → NonTerm S₀ s_tm → A → ℝ} {π : ℕ → NonTerm S₀ s_tm → PMF A}
    (hnpg : IsSSPNPG s_tm P r α θ π)
    {ξ : NonTerm S₀ s_tm → A → ℝ} {κ : ℝ} (hξ1 : ∀ s a, 1 < ξ s a)
    (hκ : ∀ s a, (ξ s a - 1) / ξ s a ≤ κ) (hκIoo : κ ∈ Set.Ioo (0 : ℝ) 1)
    (hcontr : ∀ Q₁ Q₂ : NonTerm S₀ s_tm → A → ℝ,
      weightedNorm ξ (sspOptBellmanQ s_tm P r Q₁ - sspOptBellmanQ s_tm P r Q₂) ≤
        κ * weightedNorm ξ (Q₁ - Q₂))
    {ε : ℝ} (hε : 0 < ε) {k : ℕ}
    (hk : 1 + 2 * (1 - κ)⁻¹ * Real.log (3 / (ε * (1 - κ) ^ 3)) ≤ (k : ℝ)) :
    ‖sspVStar s_tm P r hAll - sspVFunc s_tm P r (π k)‖ ≤ ε := by
  have hα_form : ∀ j ≥ 1, α j = (1 / 2) * α 0 / (1 - (1 / 2 : ℝ)) ^ j := fun j hj ↦ by
    rw [hαk j hj, hα₀]
    have hhalf : (1 - (1 / 2 : ℝ)) ^ j = ((2 : ℝ) ^ j)⁻¹ := by
      rw [show (1 - (1 / 2 : ℝ)) = (2 : ℝ)⁻¹ by norm_num, inv_pow]
    rw [hhalf, div_inv_eq_mul]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hj)
    rw [Nat.succ_sub_one, pow_succ']; ring
  exact complexity_from_geom_bound
    (v := fun j ↦ ‖sspVStar s_tm P r hAll - sspVFunc s_tm P r (π j)‖)
    (c := 2) hκIoo hε le_rfl
    (norm_sspVStar_sub_sspVFunc_le_inv_sq hSSP hAll hξ1 hκ hκIoo hcontr (π 0))
    (fun {j} hj1 ↦ norm_sspVStar_sub_sspVFunc_le_of_isSSPNPG_contraction hSSP hAll
      (by norm_num) (by norm_num) hα₀ hα_form hnpg hξ1 hκ hκIoo hcontr hj1) hk

/-- **Iteration complexity of SSP NPG (, existential `κ`)**. -/
theorem ssp_npg_iteration_complexity [Nonempty (NonTerm S₀ s_tm)] [Nonempty A]
    (hSSP : IsSSP s_tm P r) (hAll : AllProper s_tm P)
    {α : ℕ → ℝ} (hα₀ : α 0 = Real.log (Fintype.card A))
    (hαk : ∀ k ≥ 1, α k = Real.log (Fintype.card A) * 2 ^ (k - 1))
    {θ : ℕ → NonTerm S₀ s_tm → A → ℝ} {π : ℕ → NonTerm S₀ s_tm → PMF A}
    (hnpg : IsSSPNPG s_tm P r α θ π) :
    ∃ κ ∈ Set.Ioo (0 : ℝ) 1, ∀ {ε : ℝ}, 0 < ε → ∀ {k : ℕ},
      1 + 2 * (1 - κ)⁻¹ * Real.log (3 / (ε * (1 - κ) ^ 3)) ≤ (k : ℝ) →
        ‖sspVStar s_tm P r hAll - sspVFunc s_tm P r (π k)‖ ≤ ε := by
  obtain ⟨ξ, κ, hξ1, hκ, hκIoo, hcontr⟩ := exists_ssp_contraction_le hAll
  exact ⟨κ, hκIoo, fun {ε} hε {k} hk ↦ ssp_npg_iteration_complexity_contraction hSSP hAll
    hα₀ hαk hnpg hξ1 hκ hκIoo hcontr hε hk⟩
end SSPMainConvergence

/-! ### 5. Monotonic Improvement Under the Weaker Initial-Proper Assumption -/

section SSPWeakMonotone
variable {S₀ A : Type*} [Fintype S₀] [DecidableEq S₀] [Fintype A]

/-- Condition (2) of : every improper policy has infinite expected
total cost `sspCostSeries s_tm P r π s a = ⊤` (i.e., `Q^π(s, a) = -∞`) from some `(s, a)`. -/
def ImproperUnboundedCost (s_tm : S₀) (P : S₀ → A → PMF S₀) (r : S₀ → A → ℝ) : Prop :=
  ∀ π : NonTerm S₀ s_tm → PMF A, ¬ IsProper s_tm P π →
    ∃ (s : NonTerm S₀ s_tm) (a : A), sspCostSeries s_tm P r π s a = ⊤
lemma improperUnboundedCost_def (s_tm : S₀) (P : S₀ → A → PMF S₀) (r : S₀ → A → ℝ) :
    ImproperUnboundedCost s_tm P r = (∀ π : NonTerm S₀ s_tm → PMF A, ¬ IsProper s_tm P π →
      ∃ (s : NonTerm S₀ s_tm) (a : A), sspCostSeries s_tm P r π s a = ⊤) := (rfl)
@[simp, grind =]
lemma improperUnboundedCost_iff (s_tm : S₀) (P : S₀ → A → PMF S₀) (r : S₀ → A → ℝ) :
    ImproperUnboundedCost s_tm P r ↔ ∀ π : NonTerm S₀ s_tm → PMF A, ¬ IsProper s_tm P π →
      ∃ (s : NonTerm S₀ s_tm) (a : A), sspCostSeries s_tm P r π s a = ⊤ := Iff.rfl

/-- Weak properness assumption: `π_0` is proper and every improper
policy incurs infinite expected total cost from some state-action pair. -/
def ProperInitialAssumption (s_tm : S₀) (P : S₀ → A → PMF S₀) (r : S₀ → A → ℝ)
    (π₀ : NonTerm S₀ s_tm → PMF A) : Prop :=
  IsProper s_tm P π₀ ∧ ImproperUnboundedCost s_tm P r
lemma properInitialAssumption_def (s_tm : S₀) (P : S₀ → A → PMF S₀) (r : S₀ → A → ℝ)
    (π₀ : NonTerm S₀ s_tm → PMF A) :
    ProperInitialAssumption s_tm P r π₀ =
      (IsProper s_tm P π₀ ∧ ImproperUnboundedCost s_tm P r) := (rfl)
@[simp, grind =]
lemma properInitialAssumption_iff (s_tm : S₀) (P : S₀ → A → PMF S₀) (r : S₀ → A → ℝ)
    (π₀ : NonTerm S₀ s_tm → PMF A) :
    ProperInitialAssumption s_tm P r π₀ ↔
      IsProper s_tm P π₀ ∧ ImproperUnboundedCost s_tm P r := Iff.rfl

private lemma sspPolicyTransition_iterate_nonpos {s_tm : S₀} (P : S₀ → A → PMF S₀)
    (π : NonTerm S₀ s_tm → PMF A) {Q : NonTerm S₀ s_tm → A → ℝ} (hQ : Q ≤ 0) (N : ℕ) :
    (sspPolicyTransition s_tm P π)^[N] Q ≤ 0 := by
  induction N with
  | zero => exact hQ
  | succ N ih =>
    rw [Function.iterate_succ_apply']
    intro s a; rw [sspPolicyTransition_apply]
    exact Finset.sum_nonpos fun s' _ ↦ mul_nonpos_of_nonneg_of_nonpos ENNReal.toReal_nonneg
      (Finset.sum_nonpos fun a' _ ↦
        mul_nonpos_of_nonneg_of_nonpos ENNReal.toReal_nonneg (ih s' a'))

/-- **Properness preservation Lemma**: under `IsSSP` and
`ImproperUnboundedCost`, if `π` is proper and `Q^π ≤ \widetilde{H}^{π'}(Q^π)`, then `π'` is also
proper. -/
theorem isProper_of_sspQFunc_le_sspBellmanQ {s_tm : S₀} {P : S₀ → A → PMF S₀} {r : S₀ → A → ℝ}
    (hSSP : IsSSP s_tm P r) (hImp : ImproperUnboundedCost s_tm P r)
    {π π' : NonTerm S₀ s_tm → PMF A} (_hπ : IsProper s_tm P π)
    (hQ : sspQFunc s_tm P r π ≤ sspBellmanQ s_tm P r π' (sspQFunc s_tm P r π)) :
    IsProper s_tm P π' := by
  by_contra hnot
  obtain ⟨s, a, htop⟩ := hImp π' hnot
  have hiter : ∀ N : ℕ, sspQFunc s_tm P r π ≤
      (sspBellmanQ s_tm P r π')^[N] (sspQFunc s_tm P r π) := fun N ↦ by
    induction N with
    | zero => exact le_rfl
    | succ N ih =>
      rw [Function.iterate_succ_apply']; exact hQ.trans (sspBellmanQ_mono s_tm P r π' ih)
  have hbound : ∀ N : ℕ,
      ∑ k ∈ Finset.range N, (-sspQTerm s_tm P r π' k s a) ≤ -sspQFunc s_tm P r π s a := fun N ↦ by
    have h1 := hiter N s a
    have hexp := congrFun (congrFun
      (sspBellmanQ_iterate_eq s_tm P r π' (sspQFunc s_tm P r π) N) s) a
    rw [hexp, Pi.add_apply, Pi.add_apply] at h1
    simp_rw [sspPolicyTransition_iterate_reward_eq_sspQTerm hSSP] at h1
    have hrem := sspPolicyTransition_iterate_nonpos P π' (sspQFunc_le_zero hSSP π) N s a
    simp only [Pi.zero_apply] at hrem
    rw [Finset.sum_neg_distrib]; linarith
  have hnonneg : ∀ k : ℕ, 0 ≤ -sspQTerm s_tm P r π' k s a := fun k ↦ by
    rw [neg_nonneg, sspQTerm_def, sspSALaw_def]
    exact integral_nonpos fun x ↦ hSSP.reward_nonpos (x k).1 (x k).2
  have hsumm : Summable fun k : ℕ ↦ sspQTerm s_tm P r π' k s a :=
    summable_neg_iff.mp (summable_of_sum_range_le hnonneg hbound)
  exact ((sspCostSeries_ne_top_iff_summable hSSP π' s a).mpr hsumm) htop

/-- **Monotonic improvement under the weaker assumption**: if `π_0` is proper and every improper
policy has infinite cost
from some `(s, a)`, then every iterate `π_k` of SSP DSPI is proper and satisfies
`Q^{π_k} ≤ Q^{π_{k+1}}`. -/
theorem ssp_dspi_proper_and_mono_of_weak [Nonempty A] {s_tm : S₀} {P : S₀ → A → PMF S₀}
    {r : S₀ → A → ℝ} (hSSP : IsSSP s_tm P r) {ν : PMF A → ℝ} {τ : ℝ} (hτ : 0 ≤ τ)
    {β : ℕ → ℝ} (hβ : ∀ k, 0 < β k ∧ β k ≤ 1) (hν : BddAbove (Set.range ν))
    {π : ℕ → NonTerm S₀ s_tm → PMF A} (hInit : ProperInitialAssumption s_tm P r (π 0))
    (hdspi : IsSSPDSPIBellman s_tm P r ν τ β π) (k : ℕ) :
    IsProper s_tm P (π k) ∧ sspQFunc s_tm P r (π k) ≤ sspQFunc s_tm P r (π (k + 1)) := by
  have hstep : ∀ n : ℕ, IsProper s_tm P (π n) ∧
      sspQFunc s_tm P r (π n) ≤ sspQFunc s_tm P r (π (n + 1)) := fun n ↦ by
    induction n with
    | zero =>
      have hbell := sspQFunc_le_sspBellmanQ_succ hSSP hτ hβ hν hdspi 0 hInit.1
      have hprop1 := isProper_of_sspQFunc_le_sspBellmanQ hSSP hInit.2 hInit.1 hbell
      exact ⟨hInit.1, le_sspQFunc_of_le_sspBellmanQ hSSP hprop1 hbell⟩
    | succ n ih =>
      have hprop_n1 : IsProper s_tm P (π (n + 1)) :=
        isProper_of_sspQFunc_le_sspBellmanQ hSSP hInit.2 ih.1
          (sspQFunc_le_sspBellmanQ_succ hSSP hτ hβ hν hdspi n ih.1)
      have hbell := sspQFunc_le_sspBellmanQ_succ hSSP hτ hβ hν hdspi (n + 1) hprop_n1
      have hprop_n2 := isProper_of_sspQFunc_le_sspBellmanQ hSSP hInit.2 hprop_n1 hbell
      exact ⟨hprop_n1, le_sspQFunc_of_le_sspBellmanQ hSSP hprop_n2 hbell⟩
  exact hstep k
end SSPWeakMonotone

end Papers.arxiv_2605_10671
