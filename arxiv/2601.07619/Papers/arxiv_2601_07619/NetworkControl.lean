module
/- Source paper attribution (adapted work):
   Adapted from Luisa Estrada, Sasha Glendinning, Andrew Nugent
   (https://arxiv.org/abs/2601.07619); copyright (c) 2026 the author(s), CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties. Modifications:
   formalized in Lean 4; no endorsement implied. See README.md. -/
public import PaperLib.Analysis.ODE.GlobalRay
import PaperLib.Analysis.ODE.Razumikhin
import Mathlib.Analysis.Calculus.Deriv.Prod
/-!
# Opinion Manipulation via Leaders–Followers, Lying, and Network Control
Formalization of Sections 2.3, 2.4, and 2.5 of Luisa Estrada, Sasha Glendinning, and
Andrew Nugent, *Speaking of Opinions: Comparing Approaches to Modelling Opinion Manipulation*
(`arXiv:2601.07619`, `Manuscript.tex`, lines 240–397), built on
`PaperLib.Analysis.ODE.GlobalRay` and `PaperLib.Analysis.ODE.Razumikhin`.
## Main declarations
- **2.3**: `lfMeanOpinion`, `lfFollowerDrift`, `lfLeaderDrift`, `IsLeadersFollowersSol`, `lfCost`,
  `lfInteractionDrift`, `lfControlDrift`, `lfBoltzmannOp`, `lf_Icc_invariant_of_zero_control`,
  `existsUnique_isLeadersFollowersSol`, `lf_meanOpinion_follower_hasDerivWithinAt`,
  `lf_meanOpinion_leader_hasDerivWithinAt`, `lf_feedback_tendsto_target`.
- **2.4**: `lyingDrift`, `IsLyingSol`, `lyingCost`, `lyingInteractionDrift`, `lyingControlDrift`,
  `lyingInstHamiltonian`, `lying_inst_control_eq_of_critical`,
  `lying_inst_control_eq_of_isLocalMin`, `lying_quasiInvariant_hamiltonian_limit`.
- **2.5**: `netControlSpeed`, `netControlDir`, `netOpinionDrift`, `netWeightDrift`,
  `IsNetworkControlSol`, `netWeight_mem_Icc`, `netControlCost`, `interactionRootSet`,
  `interactionRadius`, `minOpinion`, `maxOpinion`, `monotoneOn_minOpinion`, `antitoneOn_maxOpinion`,
  `opinion_mem_Icc_of_init`, `prop_xd_mem_opinion_interval_iff`, `prop_gaps_cannot_close`,
  `gaps_cannot_be_closed_unordered_counterexample`, `prop_gaps_cannot_close_witness`,
  `prop_xd_mem_opinion_interval_witness`.
## Source correspondence
- **2.3** (Section 2.3, ll. 240–285): Eq. (15a)–(15b) (`lfFollowerDrift`, `lfLeaderDrift`,
  `IsLeadersFollowersSol`, `lf_Icc_invariant_of_zero_control`,
  `existsUnique_isLeadersFollowersSol`);
  Eq. (16) (`lfCost`); Eq. (17) & l. 278
  (`lfMeanOpinion`, `lfInteractionDrift`, `lfControlDrift`, `lfBoltzmannOp`,
  `lf_meanOpinion_follower_hasDerivWithinAt`, `lf_meanOpinion_leader_hasDerivWithinAt`,
  `lf_feedback_tendsto_target`).
- **2.4** (Section 2.4, ll. 286–333): l. 290 (`lyingDrift`, `IsLyingSol`);
  Eq. (19) (`lyingCost`);
  Eq. (21) (`lyingInteractionDrift`, `lyingControlDrift`); Eq. (22) (`lyingInstHamiltonian`,
  `lying_inst_control_eq_of_critical`,
  `lying_inst_control_eq_of_isLocalMin`, `lying_quasiInvariant_hamiltonian_limit`).
- **2.5** (Section 2.5, ll. 334–397): Eq. (23a)–(23b)
  (`netControlSpeed`, `netControlDir`, `netOpinionDrift`, `netWeightDrift`, `IsNetworkControlSol`,
  `netWeight_mem_Icc`); Eq. (24) (`netControlCost`);
  ll. 382–387 (`minOpinion`, `maxOpinion`, `interactionRootSet`, `interactionRadius`,
  `monotoneOn_minOpinion`, `antitoneOn_maxOpinion`, `opinion_mem_Icc_of_init`);
  Proposition 2 (`prop_xd_mem_opinion_interval_iff`,
  `prop_xd_mem_opinion_interval_witness`);
  Proposition 3 (`prop_gaps_cannot_close`, `gaps_cannot_be_closed_unordered_counterexample`,
  `prop_gaps_cannot_close_witness`).

## Formalization Notes
1. Proposition 3 (l. 393) omits initial ordering
   `Monotone x₀`; without it, `x₀ = ![-1, 1, 0]` with `φ r = max 0 (1 - r / (3 / 2))`
   (`r^* = 3 / 2 < 2 = |x₀ 1 - x₀ 0|`), `w ≡ 1`, `d ≡ 3` converges exponentially to `0`
   (`gaps_cannot_be_closed_unordered_counterexample`).
2. Totalized `φ : ℝ → ℝ` requires global `0 ≤ φ r` (`r ≥ 0`) for `[-1, 1]` invariance and
   monotonicity when `x₀ i ∈ [-1, 1]`.
-/

public section

namespace Papers.arxiv_2601_07619

open Filter Function intervalIntegral MeasureTheory Real Set
open scoped Topology

private lemma continuousOn_sum_univ {ι : Type*} [Fintype ι] {f : ι → ℝ → ℝ} {s : Set ℝ}
    (hf : ∀ i, ContinuousOn (f i) s) : ContinuousOn (fun t ↦ ∑ i : ι, f i t) s := by
  classical
  exact Finset.induction_on (Finset.univ : Finset ι) (by simp [continuousOn_const])
    fun a S ha hrec ↦ by simp_rw [Finset.sum_insert ha]; exact (hf a).add hrec

private lemma continuousOn_finset_sup' {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {g : ι → ℝ → ℝ} {S : Set ℝ} (hg : ∀ i ∈ s, ContinuousOn (g i) S) :
    ContinuousOn (fun t ↦ s.sup' hs (fun i ↦ g i t)) S := fun u hu ↦ by
  rw [Metric.continuousWithinAt_iff]; intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp ((Finset.eventually_all s).mpr
    fun i hi ↦ (hg i hi u hu).eventually (Metric.ball_mem_nhds (g i u) hε))
  refine ⟨δ, hδ, fun v hv hdist ↦ ?_⟩
  have hlt : ∀ i ∈ s, |g i v - g i u| < ε := fun i hi ↦ by
    simpa [Real.dist_eq] using hball ⟨hdist, hv⟩ i hi
  have h1 : s.sup' hs (fun i ↦ g i v) < s.sup' hs (fun i ↦ g i u) + ε :=
    (Finset.sup'_lt_iff hs).mpr fun i hi ↦ by
      linarith [(abs_lt.mp (hlt i hi)).2, Finset.le_sup' (f := fun j ↦ g j u) hi]
  have h2 : s.sup' hs (fun i ↦ g i u) < s.sup' hs (fun i ↦ g i v) + ε :=
    (Finset.sup'_lt_iff hs).mpr fun i hi ↦ by
      linarith [(abs_lt.mp (hlt i hi)).1, Finset.le_sup' (f := fun j ↦ g j v) hi]
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

private lemma antitoneOn_finset_sup'_of_active {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {g g' : ι → ℝ → ℝ} {t₀ : ℝ}
    (hd : ∀ t ∈ Set.Ici t₀, ∀ i ∈ s, HasDerivWithinAt (g i) (g' i t) (Set.Ici t₀) t)
    (hact : ∀ t ∈ Set.Ici t₀, ∀ i ∈ s, g i t = s.sup' hs (fun j ↦ g j t) → g' i t ≤ 0) :
    AntitoneOn (fun t ↦ s.sup' hs (fun i ↦ g i t)) (Set.Ici t₀) :=
  Real.antitoneOn_of_lowerRightDini_nonpos_off_countable (convex_Ici t₀)
    (continuousOn_finset_sup' hs fun i hi u hu ↦ (hd u hu i hi).continuousWithinAt)
    Set.countable_empty fun t ⟨ht, _⟩ ↦ (Real.lowerRightDini_le_upperRightDini _ t).trans
      (Real.upperRightDini_finset_sup'_le hs
        (fun i hi ↦ ((hd t ht i hi).mono (Set.Ici_subset_Ici.mpr ht)).continuousWithinAt)
        fun i hi hactive ↦ by
          rw [Real.upperRightDini_eq_of_hasDerivWithinAt
            ((hd t ht i hi).mono (Set.Ici_subset_Ici.mpr ht))]
          exact EReal.coe_nonpos.mpr (hact t ht i hi hactive))

private lemma antitoneOn_max_finset_sup'_of_active {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {c c' : ℝ → ℝ} {g g' : ι → ℝ → ℝ} {t₀ : ℝ}
    (hc : ∀ t ∈ Set.Ici t₀, HasDerivWithinAt c (c' t) (Set.Ici t₀) t)
    (hc0 : ∀ t ∈ Set.Ici t₀, c' t ≤ 0)
    (hd : ∀ t ∈ Set.Ici t₀, ∀ i ∈ s, HasDerivWithinAt (g i) (g' i t) (Set.Ici t₀) t)
    (hact : ∀ t ∈ Set.Ici t₀, ∀ i ∈ s, c t ≤ g i t →
      g i t = s.sup' hs (fun j ↦ g j t) → g' i t ≤ 0) :
    AntitoneOn (fun t ↦ max (c t) (s.sup' hs (fun i ↦ g i t))) (Set.Ici t₀) := by
  let M : ℝ → ℝ := fun t ↦ s.sup' hs (fun i ↦ g i t)
  have hM_c : ContinuousOn M (Set.Ici t₀) :=
    continuousOn_finset_sup' hs fun i hi u hu ↦ (hd u hu i hi).continuousWithinAt
  let F : Bool → ℝ → ℝ := fun b t ↦ cond b (c t) (M t)
  have hsup : ∀ t, Finset.univ.sup' Finset.univ_nonempty (fun b ↦ F b t) = max (c t) (M t) :=
    fun t ↦ le_antisymm (Finset.sup'_le _ _ fun b _ ↦ by cases b <;> simp [F])
      (max_le (Finset.le_sup' (f := fun b ↦ F b t) (Finset.mem_univ true))
        (Finset.le_sup' (f := fun b ↦ F b t) (Finset.mem_univ false)))
  have hanti : AntitoneOn (fun t ↦ Finset.univ.sup' Finset.univ_nonempty (fun b ↦ F b t))
      (Set.Ici t₀) :=
    Real.antitoneOn_of_lowerRightDini_nonpos_off_countable (convex_Ici t₀)
      (continuousOn_finset_sup' Finset.univ_nonempty fun b _ ↦ by
        cases b <;> [exact hM_c; exact fun u hu ↦ (hc u hu).continuousWithinAt])
      Set.countable_empty fun t ⟨ht, _⟩ ↦ (Real.lowerRightDini_le_upperRightDini _ t).trans
        (Real.upperRightDini_finset_sup'_le Finset.univ_nonempty (fun b _ ↦ by
          cases b <;> [exact (hM_c t ht).mono (Set.Ici_subset_Ici.mpr ht);
            exact ((hc t ht).continuousWithinAt).mono (Set.Ici_subset_Ici.mpr ht)])
          fun b _ hb ↦ by
            rw [hsup] at hb; cases b
            · have hle : c t ≤ M t := by simp [F] at hb; linarith [le_max_left (c t) (M t)]
              refine Real.upperRightDini_finset_sup'_le hs
                (fun i hi ↦ ((hd t ht i hi).mono (Set.Ici_subset_Ici.mpr ht)).continuousWithinAt)
                fun i hi ha ↦ ?_
              rw [Real.upperRightDini_eq_of_hasDerivWithinAt
                ((hd t ht i hi).mono (Set.Ici_subset_Ici.mpr ht))]
              exact EReal.coe_nonpos.mpr (hact t ht i hi (ha ▸ hle) ha)
            · simpa [F, Real.upperRightDini_eq_of_hasDerivWithinAt
                ((hc t ht).mono (Set.Ici_subset_Ici.mpr ht))] using hc0 t ht)
  exact fun x hx y hy hxy ↦ by
    change max (c y) (M y) ≤ max (c x) (M x); rw [← hsup x, ← hsup y]; exact hanti hx hy hxy

private lemma eq_zero_val_of_hasDerivWithinAt_zero {g : ℝ → ℝ}
    (hd : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt g 0 (Set.Ici 0) t) :
    ∀ t ≥ 0, g t = g 0 := fun t ht ↦ by
  have hcont : ContinuousOn g (Set.Ici 0) := fun s hs ↦ (hd s hs).continuousWithinAt
  have h1 := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (lam := 0) hcont
    (fun s hs ↦ (hd s hs).mono (Set.Ici_subset_Ici.mpr hs)) (fun _ _ ↦ by simp) ht
  have h2 : -g t ≤ -g 0 := by
    simpa using ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (lam := 0) hcont.neg
      (fun s hs ↦ ((hd s hs).neg).mono (Set.Ici_subset_Ici.mpr hs)) (fun _ _ ↦ by simp) ht
  simp only [neg_zero, zero_mul, Real.exp_zero, mul_one] at h1; linarith

/-! ### Section 2.3: Leaders and Followers -/
section LeadersFollowers

/-- Mean opinion `N⁻¹ ∑ i, x i` of a finite population of `N` agents. -/
noncomputable def lfMeanOpinion {N : ℕ} (x : Fin N → ℝ) : ℝ := (N : ℝ)⁻¹ * ∑ i : Fin N, x i
theorem lfMeanOpinion_def {N : ℕ} (x : Fin N → ℝ) :
    lfMeanOpinion x = (N : ℝ)⁻¹ * ∑ i : Fin N, x i := by rfl
@[simp] theorem lfMeanOpinion_const {N : ℕ} [NeZero N] (c : ℝ) :
    lfMeanOpinion (fun _ : Fin N ↦ c) = c := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N); simp [lfMeanOpinion, hN]

/-- When all opinions lie in `[a, b]` and `N ≠ 0`, their mean opinion lies in `[a, b]`. -/
theorem lfMeanOpinion_mem_Icc {N : ℕ} [NeZero N] {x : Fin N → ℝ} {a b : ℝ}
    (hx : ∀ i : Fin N, x i ∈ Set.Icc a b) : lfMeanOpinion x ∈ Set.Icc a b := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hlo : (N : ℝ) * a ≤ ∑ i : Fin N, x i :=
    (by simp : (N : ℝ) * a = ∑ _ : Fin N, a).trans_le (Finset.sum_le_sum fun i _ ↦ (hx i).1)
  have hhi : ∑ i : Fin N, x i ≤ (N : ℝ) * b :=
    (Finset.sum_le_sum fun i _ ↦ (hx i).2).trans (by simp : ∑ _ : Fin N, b = (N : ℝ) * b).le
  exact ⟨by rw [lfMeanOpinion_def, inv_mul_eq_div, le_div_iff₀ hN]; linarith,
    by rw [lfMeanOpinion_def, inv_mul_eq_div, div_le_iff₀ hN]; linarith⟩

/-- Microscopic follower drift in the leaders–followers ODE system:
`NF⁻¹ ∑ j, φ (x j - x i) * (x j - x i) + NL⁻¹ ∑ k, φ (xL k - x i) * (xL k - x i)`. -/
noncomputable def lfFollowerDrift (NF NL : ℕ) (φ : ℝ → ℝ) (x : Fin NF → ℝ)
    (xL : Fin NL → ℝ) (i : Fin NF) : ℝ :=
  (NF : ℝ)⁻¹ * ∑ j : Fin NF, φ (x j - x i) * (x j - x i) +
    (NL : ℝ)⁻¹ * ∑ k : Fin NL, φ (xL k - x i) * (xL k - x i)
theorem lfFollowerDrift_def (NF NL : ℕ) (φ : ℝ → ℝ) (x : Fin NF → ℝ) (xL : Fin NL → ℝ)
    (i : Fin NF) : lfFollowerDrift NF NL φ x xL i =
      (NF : ℝ)⁻¹ * ∑ j : Fin NF, φ (x j - x i) * (x j - x i) +
        (NL : ℝ)⁻¹ * ∑ k : Fin NL, φ (xL k - x i) * (xL k - x i) := by rfl

/-- Microscopic leader drift in the leaders–followers ODE system:
`NL⁻¹ ∑ j, φ (xL j - xL k) * (xL j - xL k) + u`. -/
noncomputable def lfLeaderDrift (NL : ℕ) (φ : ℝ → ℝ) (u : ℝ) (xL : Fin NL → ℝ) (k : Fin NL) : ℝ :=
  (NL : ℝ)⁻¹ * ∑ j : Fin NL, φ (xL j - xL k) * (xL j - xL k) + u
theorem lfLeaderDrift_def (NL : ℕ) (φ : ℝ → ℝ) (u : ℝ) (xL : Fin NL → ℝ) (k : Fin NL) :
    lfLeaderDrift NL φ u xL k =
      (NL : ℝ)⁻¹ * ∑ j : Fin NL, φ (xL j - xL k) * (xL j - xL k) + u := by rfl

/-- Global solution predicate on `[0, ∞)` for the coupled leaders–followers ODE system. -/
def IsLeadersFollowersSol (NF NL : ℕ) (φ : ℝ → ℝ) (u : ℝ → ℝ)
    (x₀ : Fin NF → ℝ) (xL₀ : Fin NL → ℝ) (x : ℝ → Fin NF → ℝ) (xL : ℝ → Fin NL → ℝ) : Prop :=
  ContinuousOn x (Set.Ici 0) ∧ ContinuousOn xL (Set.Ici 0) ∧ x 0 = x₀ ∧ xL 0 = xL₀ ∧
    (∀ t ∈ Set.Ici (0 : ℝ), ∀ i : Fin NF,
      HasDerivWithinAt (fun s ↦ x s i) (lfFollowerDrift NF NL φ (x t) (xL t) i) (Set.Ici 0) t) ∧
    (∀ t ∈ Set.Ici (0 : ℝ), ∀ k : Fin NL,
      HasDerivWithinAt (fun s ↦ xL s k) (lfLeaderDrift NL φ (u t) (xL t) k) (Set.Ici 0) t)
theorem isLeadersFollowersSol_def (NF NL : ℕ) (φ : ℝ → ℝ) (u : ℝ → ℝ) (x₀ : Fin NF → ℝ)
    (xL₀ : Fin NL → ℝ) (x : ℝ → Fin NF → ℝ) (xL : ℝ → Fin NL → ℝ) :
    IsLeadersFollowersSol NF NL φ u x₀ xL₀ x xL = (ContinuousOn x (Set.Ici 0) ∧
      ContinuousOn xL (Set.Ici 0) ∧ x 0 = x₀ ∧ xL 0 = xL₀ ∧ (∀ t ∈ Set.Ici (0 : ℝ), ∀ i : Fin NF,
        HasDerivWithinAt (fun s ↦ x s i) (lfFollowerDrift NF NL φ (x t) (xL t) i) (Set.Ici 0) t) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), ∀ k : Fin NL,
        HasDerivWithinAt (fun s ↦ xL s k) (lfLeaderDrift NL φ (u t) (xL t) k) (Set.Ici 0) t)) :=
  by rfl
@[grind =] theorem isLeadersFollowersSol_iff {NF NL : ℕ} {φ : ℝ → ℝ} {u : ℝ → ℝ}
    {x₀ : Fin NF → ℝ} {xL₀ : Fin NL → ℝ} {x : ℝ → Fin NF → ℝ} {xL : ℝ → Fin NL → ℝ} :
    IsLeadersFollowersSol NF NL φ u x₀ xL₀ x xL ↔ ContinuousOn x (Set.Ici 0) ∧
      ContinuousOn xL (Set.Ici 0) ∧ x 0 = x₀ ∧ xL 0 = xL₀ ∧ (∀ t ∈ Set.Ici (0 : ℝ), ∀ i : Fin NF,
        HasDerivWithinAt (fun s ↦ x s i) (lfFollowerDrift NF NL φ (x t) (xL t) i) (Set.Ici 0) t) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), ∀ k : Fin NL,
        HasDerivWithinAt (fun s ↦ xL s k) (lfLeaderDrift NL φ (u t) (xL t) k) (Set.Ici 0) t) :=
  Iff.rfl

/-- Bridge identifying `Papers.arxiv_2601_07619.IsLeadersFollowersSol` with
`ODE.IsGlobalODESolutionIci` on `(Fin NF → ℝ) × (Fin NL → ℝ)`. -/
theorem isLeadersFollowersSol_iff_isGlobalODESolutionIci {NF NL : ℕ} {φ : ℝ → ℝ} {u : ℝ → ℝ}
    {x₀ : Fin NF → ℝ} {xL₀ : Fin NL → ℝ} {x : ℝ → Fin NF → ℝ} {xL : ℝ → Fin NL → ℝ} :
    IsLeadersFollowersSol NF NL φ u x₀ xL₀ x xL ↔ ODE.IsGlobalODESolutionIci
      (fun t (p : (Fin NF → ℝ) × (Fin NL → ℝ)) ↦
        (lfFollowerDrift NF NL φ p.1 p.2, lfLeaderDrift NL φ (u t) p.2))
      (x₀, xL₀) (fun t ↦ (x t, xL t)) := by
  rw [isLeadersFollowersSol_iff, ODE.isGlobalODESolutionIci_iff]
  exact ⟨fun ⟨hc, hcL, h0, h0L, hd, hdL⟩ ↦ ⟨hc.prodMk hcL, Prod.ext h0 h0L, fun t ht ↦
      (hasDerivWithinAt_pi.mpr (hd t ht)).prodMk (hasDerivWithinAt_pi.mpr (hdL t ht))⟩,
    fun ⟨hp_c, hp0, hdp⟩ ↦ ⟨continuous_fst.comp_continuousOn hp_c,
      continuous_snd.comp_continuousOn hp_c, congrArg Prod.fst hp0, congrArg Prod.snd hp0,
      fun t ht ↦ hasDerivWithinAt_pi.mp ((hdp t ht).fst),
      fun t ht ↦ hasDerivWithinAt_pi.mp ((hdp t ht).snd)⟩⟩

/-- Leaders–followers optimal control cost functional over `[0, T]`:
`(1 / 2) ∫_0^T (ψ / NL ∑ (xL k - x_d)^2 + γ / NL ∑ (xL k - m_F)^2) ds + ∫_0^T (ν / 2) u^2 ds`. -/
noncomputable def lfCost {NF NL : ℕ} (ψ γ ν T x_d : ℝ)
    (u : ℝ → ℝ) (x : ℝ → Fin NF → ℝ) (xL : ℝ → Fin NL → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..T, (ψ / (NL : ℝ) * ∑ k : Fin NL, (xL s k - x_d) ^ 2 +
    γ / (NL : ℝ) * ∑ k : Fin NL, (xL s k - lfMeanOpinion (x s)) ^ 2) +
    ∫ s in (0 : ℝ)..T, (ν / 2) * (u s) ^ 2
theorem lfCost_def {NF NL : ℕ} (ψ γ ν T x_d : ℝ) (u : ℝ → ℝ) (x : ℝ → Fin NF → ℝ)
    (xL : ℝ → Fin NL → ℝ) : lfCost ψ γ ν T x_d u x xL = (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..T,
      (ψ / (NL : ℝ) * ∑ k : Fin NL, (xL s k - x_d) ^ 2 +
        γ / (NL : ℝ) * ∑ k : Fin NL, (xL s k - lfMeanOpinion (x s)) ^ 2) +
      ∫ s in (0 : ℝ)..T, (ν / 2) * (u s) ^ 2 := by rfl

/-- Macroscopic Fokker–Planck interaction drift operator
`P[μ](x) = ∫_{-1}^1 φ(x_* - x) (x_* - x) μ(x_*) dx_*`. -/
noncomputable def lfInteractionDrift (φ μ : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ x_star in (-1 : ℝ)..1, φ (x_star - x) * (x_star - x) * μ x_star
theorem lfInteractionDrift_def (φ μ : ℝ → ℝ) (x : ℝ) : lfInteractionDrift φ μ x =
    ∫ x_star in (-1 : ℝ)..1, φ (x_star - x) * (x_star - x) * μ x_star := by rfl

/-- When `φ ≡ 1`, `lfInteractionDrift` evaluates to `M₁[μ] - M₀[μ] * x`. -/
theorem lfInteractionDrift_const_one {μ : ℝ → ℝ} (h0 : IntervalIntegrable μ volume (-1) 1)
    (h1 : IntervalIntegrable (fun y ↦ y * μ y) volume (-1) 1) (x : ℝ) :
    lfInteractionDrift (fun _ ↦ 1) μ x =
      (∫ x_star in (-1 : ℝ)..1, x_star * μ x_star) - x * ∫ x_star in (-1 : ℝ)..1, μ x_star := by
  have hfn : (fun x_star ↦ (1 : ℝ) * (x_star - x) * μ x_star) =
      fun x_star ↦ x_star * μ x_star - x * μ x_star := by ext x_star; ring
  rw [lfInteractionDrift_def, hfn, intervalIntegral.integral_sub h1 (h0.const_mul x),
    intervalIntegral.integral_const_mul]

/-- Macroscopic Fokker–Planck leader control drift operator
`H[f_L](x_L) = (2ψ / κ)(x_L + m_L - 2 x_d) + (2γ / κ)(x_L + m_L - 2 m_F)`. -/
noncomputable def lfControlDrift (ψ γ κ x_d mF mL xL : ℝ) : ℝ :=
  (2 * ψ / κ) * (xL + mL - 2 * x_d) + (2 * γ / κ) * (xL + mL - 2 * mF)
theorem lfControlDrift_def (ψ γ κ x_d mF mL xL : ℝ) : lfControlDrift ψ γ κ x_d mF mL xL =
    (2 * ψ / κ) * (xL + mL - 2 * x_d) + (2 * γ / κ) * (xL + mL - 2 * mF) := by rfl

/-- Weak Boltzmann collision pairing `(Q(μ₁, μ₂), test)` with interaction rate `η` and
binary post-interaction rule `step : ℝ → ℝ → ℝ`. -/
noncomputable def lfBoltzmannOp (η : ℝ) (step : ℝ → ℝ → ℝ) (μ₁ μ₂ test : ℝ → ℝ) : ℝ :=
  η * ∫ x in (-1 : ℝ)..1,
    ∫ x_star in (-1 : ℝ)..1, (test (step x x_star) - test x) * μ₁ x * μ₂ x_star
theorem lfBoltzmannOp_def (η : ℝ) (step : ℝ → ℝ → ℝ) (μ₁ μ₂ test : ℝ → ℝ) :
    lfBoltzmannOp η step μ₁ μ₂ test = η * ∫ x in (-1 : ℝ)..1,
      ∫ x_star in (-1 : ℝ)..1, (test (step x x_star) - test x) * μ₁ x * μ₂ x_star := by rfl

/-- Testing `lfBoltzmannOp` against `id` for the deterministic binary interaction
`x' = x + α φ(x_* - x)(x_* - x)` yields the macroscopic `lfInteractionDrift` moment. -/
theorem lfBoltzmannOp_id_eq (η α : ℝ) (φ μ₁ μ₂ : ℝ → ℝ) :
    lfBoltzmannOp η (fun x x_star ↦ x + α * φ (x_star - x) * (x_star - x)) μ₁ μ₂ id =
      η * α * ∫ x in (-1 : ℝ)..1, μ₁ x * lfInteractionDrift φ μ₂ x := by
  rw [lfBoltzmannOp_def, mul_assoc]; congr 1
  have hcongr : EqOn (fun x ↦ ∫ x_star in (-1 : ℝ)..1,
        (id (x + α * φ (x_star - x) * (x_star - x)) - id x) * μ₁ x * μ₂ x_star)
      (fun x ↦ α * (μ₁ x * lfInteractionDrift φ μ₂ x)) (Set.uIcc (-1 : ℝ) 1) := fun x _ ↦ by
    have hfun : (fun x_star ↦ (id (x + α * φ (x_star - x) * (x_star - x)) - id x) * μ₁ x *
        μ₂ x_star) = fun x_star ↦ (α * μ₁ x) * (φ (x_star - x) * (x_star - x) * μ₂ x_star) := by
      ext x_star; simp only [id_eq]; ring
    simp_rw [hfun, intervalIntegral.integral_const_mul, lfInteractionDrift_def]; ring
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]

private def clampReal (B z : ℝ) : ℝ := max (-B) (min B z)
private lemma clampReal_mono (B : ℝ) : Monotone (clampReal B) :=
  fun _ _ h ↦ max_le_max_left _ (min_le_min_left _ h)
private lemma abs_clampReal_le {B : ℝ} (hB : 0 ≤ B) (z : ℝ) : |clampReal B z| ≤ B :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
private lemma clampReal_eq_self {B z : ℝ} (hz : |z| ≤ B) : clampReal B z = z := by
  have hz' := abs_le.mp hz; simp only [clampReal, min_eq_right hz'.2, max_eq_right hz'.1]
private lemma abs_clampReal_sub_le (B z₁ z₂ : ℝ) :
    |clampReal B z₁ - clampReal B z₂| ≤ |z₁ - z₂| := by
  wlog hle : z₁ ≤ z₂
  · rw [abs_sub_comm, abs_sub_comm z₁ z₂]; exact this B z₂ z₁ (le_of_not_ge hle)
  rw [abs_of_nonpos (sub_nonpos.mpr (clampReal_mono B hle)), abs_of_nonpos (sub_nonpos.mpr hle)]
  have h1 : min B z₂ - min B z₁ ≤ z₂ - z₁ := by
    rcases le_total B z₁ with h₁ | h₁ <;> rcases le_total B z₂ with h₂ | h₂ <;>
      simp only [min_eq_left, min_eq_right, *] <;> linarith
  have h2 : max (-B) (min B z₂) - max (-B) (min B z₁) ≤ min B z₂ - min B z₁ := by
    have := min_le_min_left B hle; rcases le_total (-B) (min B z₁) with h₁ | h₁ <;>
      rcases le_total (-B) (min B z₂) with h₂ | h₂ <;>
      simp only [max_eq_left, max_eq_right, *] <;> linarith
  dsimp only [clampReal]; linarith

private lemma drift_sum_clamp_lip {N : ℕ} [NeZero N] {φ : ℝ → ℝ} {K : NNReal}
    (hφ : LipschitzWith K φ) {B : ℝ} (hB : 0 ≤ B) (y₁ y₂ : Fin N → ℝ) (z₁ z₂ : ℝ) :
    |(N : ℝ)⁻¹ * ∑ j : Fin N, φ (clampReal B (y₁ j) - clampReal B z₁) *
          (clampReal B (y₁ j) - clampReal B z₁) -
        (N : ℝ)⁻¹ * ∑ j : Fin N, φ (clampReal B (y₂ j) - clampReal B z₂) *
          (clampReal B (y₂ j) - clampReal B z₂)| ≤
      ((K : ℝ) * (2 * B) + |φ 0| + (K : ℝ) * (2 * B)) * (‖y₁ - y₂‖ + |z₁ - z₂|) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  set C := (K : ℝ) * (2 * B) + |φ 0| + (K : ℝ) * (2 * B)
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
  calc (N : ℝ)⁻¹ * ∑ j : Fin N, _
    _ ≤ (N : ℝ)⁻¹ * ∑ _ : Fin N, C * (‖y₁ - y₂‖ + |z₁ - z₂|) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
        set p₁ := clampReal B (y₁ j) - clampReal B z₁
        set p₂ := clampReal B (y₂ j) - clampReal B z₂
        have hp₁ : |p₁| ≤ 2 * B :=
          (abs_sub _ _).trans (by linarith [abs_clampReal_le hB (y₁ j), abs_clampReal_le hB z₁])
        have hp₂ : |p₂| ≤ 2 * B :=
          (abs_sub _ _).trans (by linarith [abs_clampReal_le hB (y₂ j), abs_clampReal_le hB z₂])
        have hφ_bd : |φ p₂| ≤ |φ 0| + (K : ℝ) * (2 * B) := by
          have h0 : |φ p₂ - φ 0| ≤ (K : ℝ) * |p₂ - 0| := by
            simpa [Real.dist_eq] using hφ.dist_le_mul p₂ 0
          linarith [abs_sub_abs_le_abs_sub (φ p₂) (φ 0),
            mul_le_mul_of_nonneg_left (show |p₂ - 0| ≤ 2 * B by simpa using hp₂) K.coe_nonneg]
        have hj : |y₁ j - y₂ j| ≤ ‖y₁ - y₂‖ := by
          simpa [Real.norm_eq_abs] using norm_le_pi_norm (y₁ - y₂) j
        have hp_diff : |p₁ - p₂| ≤ ‖y₁ - y₂‖ + |z₁ - z₂| := by
          have h1 : |(clampReal B (y₁ j) - clampReal B (y₂ j)) -
              (clampReal B z₁ - clampReal B z₂)| ≤ |clampReal B (y₁ j) - clampReal B (y₂ j)| +
              |clampReal B z₁ - clampReal B z₂| := abs_sub _ _
          have h2 : |p₁ - p₂| = |(clampReal B (y₁ j) - clampReal B (y₂ j)) -
              (clampReal B z₁ - clampReal B z₂)| := by congr 1; ring
          linarith [h1, abs_clampReal_sub_le B (y₁ j) (y₂ j), abs_clampReal_sub_le B z₁ z₂]
        have hφ_diff : |φ p₁ - φ p₂| ≤ (K : ℝ) * |p₁ - p₂| := by
          simpa [Real.dist_eq] using hφ.dist_le_mul p₁ p₂
        have htri : |φ p₁ * p₁ - φ p₂ * p₂| ≤ |φ p₁ - φ p₂| * |p₁| + |φ p₂| * |p₁ - p₂| := by
          rw [show φ p₁ * p₁ - φ p₂ * p₂ = (φ p₁ - φ p₂) * p₁ + φ p₂ * (p₁ - p₂) by ring]
          simpa only [abs_mul] using abs_add_le ((φ p₁ - φ p₂) * p₁) (φ p₂ * (p₁ - p₂))
        have hC0 : 0 ≤ C := by positivity
        have hstep1 : |φ p₁ - φ p₂| * |p₁| + |φ p₂| * |p₁ - p₂| ≤ C * |p₁ - p₂| := by
          have hA : |φ p₁ - φ p₂| * |p₁| ≤ ((K : ℝ) * |p₁ - p₂|) * (2 * B) :=
            mul_le_mul hφ_diff hp₁ (abs_nonneg _) (by positivity)
          have hB' : |φ p₂| * |p₁ - p₂| ≤ (|φ 0| + (K : ℝ) * (2 * B)) * |p₁ - p₂| :=
            mul_le_mul_of_nonneg_right hφ_bd (abs_nonneg _)
          nlinarith
        exact htri.trans (hstep1.trans (mul_le_mul_of_nonneg_left hp_diff hC0))
    _ = C * (‖y₁ - y₂‖ + |z₁ - z₂|) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hN.ne']

private lemma hasDerivWithinAt_abs_integral {u : ℝ → ℝ} (hu : ContinuousOn u (Set.Ici 0)) :
    ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt (fun τ ↦ ∫ s in (0 : ℝ)..τ, |u s|) |u t| (Set.Ici 0) t := fun t ht ↦ by
  have hU : ContinuousOn (fun s ↦ |u s|) (Set.Ici 0) := continuous_abs.comp_continuousOn hu
  have : Fact (t ∈ Set.Icc 0 (t + 1)) := ⟨⟨ht, by linarith⟩⟩
  have hp : HasDerivWithinAt (fun τ ↦ ∫ s in (0 : ℝ)..τ, |u s|) |u t| (Set.Icc 0 (t + 1)) t :=
    integral_hasDerivWithinAt_right
      ((hU.mono (by rw [Set.uIcc_of_le ht]; exact Set.Icc_subset_Ici_self)).intervalIntegrable)
      ((hU.mono Set.Icc_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin
        measurableSet_Icc t) ((hU.mono Set.Icc_subset_Ici_self) t ⟨ht, by linarith⟩)
  exact hp.mono_of_mem_nhdsWithin (mem_of_superset
    (inter_mem_nhdsWithin (Set.Ici 0) (Iio_mem_nhds (by linarith : t < t + 1)))
    fun _ hs ↦ ⟨hs.1, hs.2.le⟩)

private lemma lf_apriori_bound {NF NL : ℕ} [NeZero NF] [NeZero NL]
    {φ : ℝ → ℝ} {u : ℝ → ℝ} {x₀ : Fin NF → ℝ} {xL₀ : Fin NL → ℝ}
    {x : ℝ → Fin NF → ℝ} {xL : ℝ → Fin NL → ℝ}
    (hφ : ∀ r : ℝ, 0 ≤ φ r) (hu : ContinuousOn u (Set.Ici 0))
    {c : ℝ → ℝ → ℝ} (hc_mono : ∀ t, Monotone (c t)) (hx0 : x 0 = x₀) (hxL0 : xL 0 = xL₀)
    (hdx : ∀ t ∈ Set.Ici (0 : ℝ), ∀ i : Fin NF,
      HasDerivWithinAt (fun s ↦ x s i)
        (lfFollowerDrift NF NL φ (fun j ↦ c t (x t j)) (fun k ↦ c t (xL t k)) i) (Set.Ici 0) t)
    (hdxL : ∀ t ∈ Set.Ici (0 : ℝ), ∀ k : Fin NL,
      HasDerivWithinAt (fun s ↦ xL s k)
        (lfLeaderDrift NL φ (u t) (fun j ↦ c t (xL t j)) k) (Set.Ici 0) t) :
    ∀ t ≥ 0, (∀ k : Fin NL, |xL t k| ≤ max ‖x₀‖ ‖xL₀‖ + ∫ s in (0 : ℝ)..t, |u s|) ∧
      (∀ i : Fin NF, |x t i| ≤ max ‖x₀‖ ‖xL₀‖ + ∫ s in (0 : ℝ)..t, |u s|) := by
  let U : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, |u s|
  have hU_deriv := hasDerivWithinAt_abs_integral hu
  let R₀ := max ‖x₀‖ ‖xL₀‖
  have hNL : (0 : ℝ) ≤ (NL : ℝ)⁻¹ := by positivity
  have hNF : (0 : ℝ) ≤ (NF : ℝ)⁻¹ := by positivity
  have hsL : (Finset.univ : Finset (Fin NL)).Nonempty := Finset.univ_nonempty
  have hsF : (Finset.univ : Finset (Fin NF)).Nonempty := Finset.univ_nonempty
  let sgn : Bool → ℝ := fun b ↦ if b then 1 else -1
  have ht_sgn : sgn true = 1 := rfl
  have hf_sgn : sgn false = -1 := rfl
  have hsgn_sum : ∀ {M : ℕ} (b : Bool) (t : ℝ) (f : Fin M → ℝ) (a : ℝ),
      (∀ j, sgn b * f j ≤ sgn b * a) →
      sgn b * ∑ j : Fin M, φ (c t (f j) - c t a) * (c t (f j) - c t a) ≤ 0 := by
    intro M b t f a hle; rw [Finset.mul_sum]; refine Finset.sum_nonpos fun j _ ↦ ?_
    have hj := hle j
    cases b <;> simp only [hf_sgn, ht_sgn, neg_one_mul, one_mul] at hj ⊢
    · exact neg_nonpos.mpr (mul_nonneg (hφ _) (sub_nonneg.mpr (hc_mono t (by linarith))))
    · exact mul_nonpos_of_nonneg_of_nonpos (hφ _) (sub_nonpos.mpr (hc_mono t (by linarith)))
  have hL_sgn : ∀ b : Bool,
      AntitoneOn (fun t ↦ Finset.univ.sup' hsL (fun k ↦ sgn b * xL t k - U t)) (Set.Ici 0) :=
    fun b ↦ antitoneOn_finset_sup'_of_active hsL
      (g := fun k t ↦ sgn b * xL t k - U t)
      (g' := fun k t ↦ sgn b * lfLeaderDrift NL φ (u t) (fun j ↦ c t (xL t j)) k - |u t|)
      (fun t ht k _ ↦ ((hdxL t ht k).const_mul (sgn b)).sub (hU_deriv t ht))
      fun t _ k _ hk ↦ by
        rw [lfLeaderDrift_def, mul_add]
        have hs := hsgn_sum b t (xL t) (xL t k) fun j ↦ by
          linarith [hk ▸ Finset.le_sup' (f := fun m ↦ sgn b * xL t m - U t) (Finset.mem_univ j)]
        have hsum : sgn b * ((NL : ℝ)⁻¹ * ∑ j : Fin NL, φ (c t (xL t j) - c t (xL t k)) *
            (c t (xL t j) - c t (xL t k))) ≤ 0 := by
          rw [mul_left_comm]; exact mul_nonpos_of_nonneg_of_nonpos hNL hs
        have hu_le : sgn b * u t ≤ |u t| := by cases b <;> simp [sgn, le_abs_self, neg_le_abs]
        exact sub_nonpos.mpr (by simpa only [zero_add] using add_le_add hsum hu_le)
  have h0_L : ∀ b : Bool, Finset.univ.sup' hsL (fun m ↦ sgn b * xL 0 m - U 0) ≤ R₀ := fun b ↦
    Finset.sup'_le hsL _ fun m _ ↦ by
      simp only [U, intervalIntegral.integral_same, sub_zero, hxL0]
      have hm := (norm_le_pi_norm xL₀ m).trans (le_max_right ‖x₀‖ ‖xL₀‖)
      rw [Real.norm_eq_abs] at hm
      cases b <;> simp only [hf_sgn, ht_sgn, neg_one_mul, one_mul]
      · exact (neg_le_abs _).trans hm
      · exact (le_abs_self _).trans hm
  have hxL_bd : ∀ t ≥ 0, ∀ k : Fin NL, |xL t k| ≤ R₀ + U t := fun t ht k ↦ by
    have hup := (Finset.le_sup' (f := fun m ↦ sgn true * xL t m - U t) (Finset.mem_univ k)).trans
      ((hL_sgn true self_mem_Ici ht ht).trans (h0_L true))
    have hlo := (Finset.le_sup' (f := fun m ↦ sgn false * xL t m - U t) (Finset.mem_univ k)).trans
      ((hL_sgn false self_mem_Ici ht ht).trans (h0_L false))
    rw [ht_sgn, one_mul] at hup; rw [hf_sgn, neg_one_mul] at hlo
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hF_sgn : ∀ b : Bool,
      AntitoneOn (fun t ↦ max R₀ (Finset.univ.sup' hsF (fun i ↦ sgn b * x t i - U t)))
        (Set.Ici 0) := fun b ↦
    antitoneOn_max_finset_sup'_of_active hsF
      (c := fun _ ↦ R₀) (c' := fun _ ↦ 0) (g := fun i t ↦ sgn b * x t i - U t)
      (g' := fun i t ↦ sgn b * lfFollowerDrift NF NL φ (fun j ↦ c t (x t j))
        (fun k ↦ c t (xL t k)) i - |u t|)
      (fun t _ ↦ hasDerivWithinAt_const t (Set.Ici 0) R₀) (fun _ _ ↦ le_rfl)
      (fun t ht i _ ↦ ((hdx t ht i).const_mul (sgn b)).sub (hU_deriv t ht))
      fun t ht i _ hge hact ↦ by
        rw [lfFollowerDrift_def, mul_add]
        have s1 := hsgn_sum b t (x t) (x t i) fun j ↦ by
          linarith [hact ▸ Finset.le_sup' (f := fun m ↦ sgn b * x t m - U t) (Finset.mem_univ j)]
        have s2 := hsgn_sum b t (xL t) (x t i) fun k ↦ by
          have hkbd := abs_le.mp (hxL_bd t ht k)
          cases b <;> simp only [hf_sgn, ht_sgn, neg_one_mul, one_mul] at hge ⊢ <;>
            linarith [hkbd.1, hkbd.2]
        have hm1 : sgn b * ((NF : ℝ)⁻¹ * ∑ j : Fin NF, φ (c t (x t j) - c t (x t i)) *
            (c t (x t j) - c t (x t i))) ≤ 0 := by
          rw [mul_left_comm]; exact mul_nonpos_of_nonneg_of_nonpos hNF s1
        have hm2 : sgn b * ((NL : ℝ)⁻¹ * ∑ k : Fin NL, φ (c t (xL t k) - c t (x t i)) *
            (c t (xL t k) - c t (x t i))) ≤ 0 := by
          rw [mul_left_comm]; exact mul_nonpos_of_nonneg_of_nonpos hNL s2
        exact sub_nonpos.mpr ((add_nonpos hm1 hm2).trans (abs_nonneg (u t)))
  refine fun t ht ↦ ⟨hxL_bd t ht, fun i ↦ ?_⟩
  have h0 : ∀ b : Bool, max R₀ (Finset.univ.sup' hsF (fun m ↦ sgn b * x 0 m - U 0)) ≤ R₀ :=
    fun b ↦ max_le le_rfl (Finset.sup'_le hsF _ fun m _ ↦ by
      simp only [U, intervalIntegral.integral_same, sub_zero, hx0]
      have hm := (norm_le_pi_norm x₀ m).trans (le_max_left ‖x₀‖ ‖xL₀‖); rw [Real.norm_eq_abs] at hm
      cases b <;> simp only [hf_sgn, ht_sgn, neg_one_mul, one_mul] <;>
        [exact (neg_le_abs _).trans hm; exact (le_abs_self _).trans hm])
  have hup := ((Finset.le_sup' (f := fun m ↦ sgn true * x t m - U t) (Finset.mem_univ i)).trans
    (le_max_right _ _)).trans ((hF_sgn true self_mem_Ici ht ht).trans (h0 true))
  have hlo := ((Finset.le_sup' (f := fun m ↦ sgn false * x t m - U t) (Finset.mem_univ i)).trans
    (le_max_right _ _)).trans ((hF_sgn false self_mem_Ici ht ht).trans (h0 false))
  rw [ht_sgn, one_mul] at hup; rw [hf_sgn, neg_one_mul] at hlo
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Forward `[-1, 1]` invariance under zero control**: if `u ≡ 0`, `0 ≤ φ r` for all `r : ℝ`,
and all initial follower and leader opinions lie in `[-1, 1]`, then all follower and leader
opinions remain in `[-1, 1]` for all `t ≥ 0`. -/
theorem lf_Icc_invariant_of_zero_control {NF NL : ℕ} [NeZero NF] [NeZero NL]
    {φ : ℝ → ℝ} {x₀ : Fin NF → ℝ} {xL₀ : Fin NL → ℝ}
    {x : ℝ → Fin NF → ℝ} {xL : ℝ → Fin NL → ℝ}
    (hsol : IsLeadersFollowersSol NF NL φ (fun _ ↦ 0) x₀ xL₀ x xL) (hφ : ∀ r : ℝ, 0 ≤ φ r)
    (hx₀ : ∀ i : Fin NF, x₀ i ∈ Set.Icc (-1) 1) (hxL₀ : ∀ k : Fin NL, xL₀ k ∈ Set.Icc (-1) 1) :
    (∀ t ≥ 0, ∀ i : Fin NF, x t i ∈ Set.Icc (-1) 1) ∧
      (∀ t ≥ 0, ∀ k : Fin NL, xL t k ∈ Set.Icc (-1) 1) := by
  have hbd := lf_apriori_bound hφ continuousOn_const (c := fun _ ↦ id) (fun _ ↦ monotone_id)
    hsol.2.2.1 hsol.2.2.2.1 hsol.2.2.2.2.1 hsol.2.2.2.2.2
  have hx₀_n : ‖x₀‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by
    rw [Real.norm_eq_abs]; exact abs_le.mpr (hx₀ i)
  have hxL₀_n : ‖xL₀‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k ↦ by
    rw [Real.norm_eq_abs]; exact abs_le.mpr (hxL₀ k)
  refine ⟨fun t ht i ↦ abs_le.mp ?_, fun t ht k ↦ abs_le.mp ?_⟩
  · have hi := (hbd t ht).2 i; simp only [abs_zero, intervalIntegral.integral_zero, add_zero] at hi
    exact hi.trans (max_le hx₀_n hxL₀_n)
  · have hk := (hbd t ht).1 k; simp only [abs_zero, intervalIntegral.integral_zero, add_zero] at hk
    exact hk.trans (max_le hx₀_n hxL₀_n)

private lemma lf_clamped_lip {NF NL : ℕ} [NeZero NF] [NeZero NL] {φ : ℝ → ℝ} {K : NNReal}
    (hφ : LipschitzWith K φ) (u : ℝ → ℝ) {B : ℝ} (hB : 0 ≤ B) (t : ℝ)
    (p q : (Fin NF → ℝ) × (Fin NL → ℝ)) :
    ‖(lfFollowerDrift NF NL φ (fun i ↦ clampReal B (p.1 i)) (fun k ↦ clampReal B (p.2 k)),
        lfLeaderDrift NL φ (u t) (fun k ↦ clampReal B (p.2 k))) -
      (lfFollowerDrift NF NL φ (fun i ↦ clampReal B (q.1 i)) (fun k ↦ clampReal B (q.2 k)),
        lfLeaderDrift NL φ (u t) (fun k ↦ clampReal B (q.2 k)))‖ ≤
      4 * ((K : ℝ) * (2 * B) + |φ 0| + (K : ℝ) * (2 * B)) * ‖p - q‖ := by
  let C := (K : ℝ) * (2 * B) + |φ 0| + (K : ℝ) * (2 * B); have hC : 0 ≤ C := by positivity
  refine max_le ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_)
    ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k ↦ ?_)
  · rw [Real.norm_eq_abs, Prod.fst_sub, Pi.sub_apply]; dsimp only
    have hi := norm_le_pi_norm (p.1 - q.1) i; rw [Real.norm_eq_abs] at hi
    have hpi : |p.1 i - q.1 i| ≤ ‖p - q‖ := hi.trans (norm_fst_le (p - q))
    have ha := (drift_sum_clamp_lip hφ hB p.1 q.1 (p.1 i) (q.1 i)).trans
      (mul_le_mul_of_nonneg_left (add_le_add (norm_fst_le (p - q)) hpi) hC)
    have hb := (drift_sum_clamp_lip hφ hB p.2 q.2 (p.1 i) (q.1 i)).trans
      (mul_le_mul_of_nonneg_left (add_le_add (norm_snd_le (p - q)) hpi) hC)
    rw [lfFollowerDrift_def, lfFollowerDrift_def]
    have htri : ∀ a₁ b₁ a₂ b₂ : ℝ, |(a₁ + b₁) - (a₂ + b₂)| ≤ |a₁ - a₂| + |b₁ - b₂| :=
      fun a₁ b₁ a₂ b₂ ↦ by
        rw [show (a₁ + b₁) - (a₂ + b₂) = (a₁ - a₂) + (b₁ - b₂) by ring]; exact abs_add_le _ _
    exact (htri _ _ _ _).trans (by linarith)
  · rw [Real.norm_eq_abs, Prod.snd_sub, Pi.sub_apply]; dsimp only
    rw [lfLeaderDrift_def, lfLeaderDrift_def, add_sub_add_right_eq_sub]
    have hk : |p.2 k - q.2 k| ≤ ‖p - q‖ :=
      (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (p.2 - q.2) k : |p.2 k - q.2 k| ≤
        ‖p.2 - q.2‖).trans (norm_snd_le (p - q))
    have ha := (drift_sum_clamp_lip hφ hB p.2 q.2 (p.2 k) (q.2 k)).trans
      (mul_le_mul_of_nonneg_left (add_le_add (norm_snd_le (p - q)) hk) hC)
    linarith [mul_nonneg hC (norm_nonneg (p - q))]

/-- **Global existence and uniqueness for the leaders–followers ODE system** on `[0, ∞)` for
any `K`-Lipschitz nonnegative interaction function `φ` and any continuous control `u`. -/
theorem existsUnique_isLeadersFollowersSol {NF NL : ℕ} [NeZero NF] [NeZero NL]
    {φ : ℝ → ℝ} {K : NNReal} (hφ_lip : LipschitzWith K φ) (hφ_nn : ∀ r : ℝ, 0 ≤ φ r)
    {u : ℝ → ℝ} (hu : ContinuousOn u (Set.Ici 0)) (x₀ : Fin NF → ℝ) (xL₀ : Fin NL → ℝ) :
    ∃ x : ℝ → Fin NF → ℝ, ∃ xL : ℝ → Fin NL → ℝ,
      IsLeadersFollowersSol NF NL φ u x₀ xL₀ x xL ∧
        ∀ y yL, IsLeadersFollowersSol NF NL φ u x₀ xL₀ y yL →
          Set.EqOn y x (Set.Ici 0) ∧ Set.EqOn yL xL (Set.Ici 0) := by
  let E := (Fin NF → ℝ) × (Fin NL → ℝ)
  let B : ℝ → ℝ := fun t ↦ max ‖x₀‖ ‖xL₀‖ + ∫ s in (0 : ℝ)..t, |u s|
  have hB_c : ContinuousOn B (Set.Ici 0) :=
    continuousOn_const.add fun t ht ↦ (hasDerivWithinAt_abs_integral hu t ht).continuousWithinAt
  have hB_nn : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ B t := fun t ht ↦ add_nonneg
    (le_max_of_le_left (norm_nonneg _)) (intervalIntegral.integral_nonneg ht fun _ _ ↦ abs_nonneg _)
  let F : ℝ → E → E := fun t r ↦
    (lfFollowerDrift NF NL φ (fun i ↦ clampReal (B t) (r.1 i)) (fun k ↦ clampReal (B t) (r.2 k)),
      lfLeaderDrift NL φ (u t) (fun k ↦ clampReal (B t) (r.2 k)))
  have hL_c : ContinuousOn (fun t ↦ 4 * ((K : ℝ) * (2 * B t) + |φ 0| + (K : ℝ) * (2 * B t)))
      (Set.Ici 0) := continuousOn_const.mul (((continuousOn_const.mul
        (continuousOn_const.mul hB_c)).add continuousOn_const).add
        (continuousOn_const.mul (continuousOn_const.mul hB_c)))
  have hcc : ∀ z : ℝ, ContinuousOn (fun t ↦ clampReal (B t) z) (Set.Ici 0) := fun z ↦
    continuous_max.comp_continuousOn (hB_c.neg.prodMk
      (continuous_min.comp_continuousOn (hB_c.prodMk continuousOn_const)))
  have hF_c : ∀ r : E, ContinuousOn (fun t ↦ F t r) (Set.Ici 0) := fun r ↦ by
    have hf : ∀ (a b : ℝ → ℝ), ContinuousOn a (Set.Ici 0) → ContinuousOn b (Set.Ici 0) →
        ContinuousOn (fun t ↦ φ (a t - b t) * (a t - b t)) (Set.Ici 0) := fun a b ha hb ↦
      (hφ_lip.continuous.comp_continuousOn (ha.sub hb)).mul (ha.sub hb)
    refine (continuousOn_pi.mpr fun i ↦ (continuousOn_const.mul (continuousOn_sum_univ
      fun j ↦ hf _ _ (hcc (r.1 j)) (hcc (r.1 i)))).add (continuousOn_const.mul
      (continuousOn_sum_univ fun k ↦ hf _ _ (hcc (r.2 k)) (hcc (r.1 i))))).prodMk
      (continuousOn_pi.mpr fun k ↦ (continuousOn_const.mul (continuousOn_sum_univ
        fun j ↦ hf _ _ (hcc (r.2 j)) (hcc (r.2 k)))).add hu)
  obtain ⟨p, hp_sol, hp_uniq⟩ := ODE.existsUnique_isGlobalODESolutionIci hL_c hF_c
    (fun t ht p q ↦ lf_clamped_lip hφ_lip u (hB_nn t ht) t p q) (x₀, xL₀)
  have hp_bd := lf_apriori_bound hφ_nn hu (c := fun t ↦ clampReal (B t))
    (fun t ↦ clampReal_mono (B t)) (congrArg Prod.fst hp_sol.apply_zero)
    (congrArg Prod.snd hp_sol.apply_zero) (fun t ht ↦ hasDerivWithinAt_pi.mp
      (hp_sol.hasDerivWithinAt ht).fst) (fun t ht ↦ hasDerivWithinAt_pi.mp
      (hp_sol.hasDerivWithinAt ht).snd)
  refine ⟨fun t ↦ (p t).1, fun t ↦ (p t).2, isLeadersFollowersSol_iff_isGlobalODESolutionIci.mpr
    ⟨hp_sol.continuousOn, hp_sol.apply_zero, fun t ht ↦ by
      have hc1 : (fun i ↦ clampReal (B t) ((p t).1 i)) = (p t).1 :=
        funext fun i ↦ clampReal_eq_self ((hp_bd t ht).2 i)
      have hc2 : (fun k ↦ clampReal (B t) ((p t).2 k)) = (p t).2 :=
        funext fun k ↦ clampReal_eq_self ((hp_bd t ht).1 k)
      simpa only [F, hc1, hc2] using hp_sol.hasDerivWithinAt ht⟩, fun y yL hy ↦ ?_⟩
  have hy_bd := lf_apriori_bound hφ_nn hu (c := fun _ ↦ id) (fun _ ↦ monotone_id)
    hy.2.2.1 hy.2.2.2.1 hy.2.2.2.2.1 hy.2.2.2.2.2
  have hagree := hp_uniq (fun t ↦ (y t, yL t))
    (by have ho := isLeadersFollowersSol_iff_isGlobalODESolutionIci.mp hy
        refine ⟨ho.continuousOn, ho.apply_zero, fun t ht ↦ ?_⟩
        have hc1 : (fun i ↦ clampReal (B t) (y t i)) = y t :=
          funext fun i ↦ clampReal_eq_self ((hy_bd t ht).2 i)
        have hc2 : (fun k ↦ clampReal (B t) (yL t k)) = yL t :=
          funext fun k ↦ clampReal_eq_self ((hy_bd t ht).1 k)
        simpa only [F, hc1, hc2] using ho.hasDerivWithinAt ht)
  exact ⟨fun t ht ↦ congrArg Prod.fst (hagree ht), fun t ht ↦ congrArg Prod.snd (hagree ht)⟩

/-- For constant interaction function `φ ≡ 1`, the follower mean opinion satisfies
`m_F' = m_L - m_F` on `[0, ∞)`. -/
theorem lf_meanOpinion_follower_hasDerivWithinAt {NF NL : ℕ} [NeZero NF] [NeZero NL]
    {u : ℝ → ℝ} {x₀ : Fin NF → ℝ} {xL₀ : Fin NL → ℝ}
    {x : ℝ → Fin NF → ℝ} {xL : ℝ → Fin NL → ℝ}
    (hsol : IsLeadersFollowersSol NF NL (fun _ ↦ 1) u x₀ xL₀ x xL)
    {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) :
    HasDerivWithinAt (fun s ↦ lfMeanOpinion (x s))
      (lfMeanOpinion (xL t) - lfMeanOpinion (x t)) (Set.Ici 0) t := by
  have hNF : (NF : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne NF)
  have hNL : (NL : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne NL)
  refine ((HasDerivWithinAt.fun_sum fun i _ ↦
    hsol.2.2.2.2.1 t ht i).const_mul (NF : ℝ)⁻¹).congr_deriv ?_
  have hpt : ∀ i : Fin NF, lfFollowerDrift NF NL (fun _ ↦ 1) (x t) (xL t) i =
      (lfMeanOpinion (x t) - x t i) + (lfMeanOpinion (xL t) - x t i) := fun i ↦ by
    rw [lfFollowerDrift_def]; simp only [one_mul, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sub]
    rw [← mul_assoc, inv_mul_cancel₀ hNF, one_mul, ← mul_assoc, inv_mul_cancel₀ hNL, one_mul]; rfl
  have hmx : ∑ i : Fin NF, x t i = (NF : ℝ) * lfMeanOpinion (x t) := by
    rw [lfMeanOpinion_def, ← mul_assoc, mul_inv_cancel₀ hNF, one_mul]
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hmx]; field_simp [hNF]; ring

/-- For constant interaction function `φ ≡ 1`, the leader mean opinion satisfies `m_L' = u`
on `[0, ∞)`. -/
theorem lf_meanOpinion_leader_hasDerivWithinAt {NF NL : ℕ} [NeZero NL]
    {u : ℝ → ℝ} {x₀ : Fin NF → ℝ} {xL₀ : Fin NL → ℝ}
    {x : ℝ → Fin NF → ℝ} {xL : ℝ → Fin NL → ℝ}
    (hsol : IsLeadersFollowersSol NF NL (fun _ ↦ 1) u x₀ xL₀ x xL)
    {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) :
    HasDerivWithinAt (fun s ↦ lfMeanOpinion (xL s)) (u t) (Set.Ici 0) t := by
  have hNL : (NL : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne NL)
  refine ((HasDerivWithinAt.fun_sum fun k _ ↦
    hsol.2.2.2.2.2 t ht k).const_mul (NL : ℝ)⁻¹).congr_deriv ?_
  have hpt : ∀ k : Fin NL, lfLeaderDrift NL (fun _ ↦ 1) (u t) (xL t) k =
      (lfMeanOpinion (xL t) - xL t k) + u t := fun k ↦ by
    rw [lfLeaderDrift_def]; simp only [one_mul, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sub]
    rw [← mul_assoc, inv_mul_cancel₀ hNL, one_mul]; rfl
  have hmL : ∑ k : Fin NL, xL t k = (NL : ℝ) * lfMeanOpinion (xL t) := by
    rw [lfMeanOpinion_def, ← mul_assoc, mul_inv_cancel₀ hNL, one_mul]
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hmL]; field_simp [hNL]; ring

/-- Under `φ ≡ 1` and feedback control `u(t) = x_d - m_L(t)`, both the leader and follower
mean opinions converge exponentially to `x_d` as `t → +∞`. -/
theorem lf_feedback_tendsto_target {NF NL : ℕ} [NeZero NF] [NeZero NL]
    {u : ℝ → ℝ} {x₀ : Fin NF → ℝ} {xL₀ : Fin NL → ℝ}
    {x : ℝ → Fin NF → ℝ} {xL : ℝ → Fin NL → ℝ} {x_d : ℝ}
    (hsol : IsLeadersFollowersSol NF NL (fun _ ↦ 1) u x₀ xL₀ x xL)
    (hfb : ∀ t ∈ Set.Ici (0 : ℝ), u t = x_d - lfMeanOpinion (xL t)) :
    Tendsto (fun t ↦ lfMeanOpinion (xL t)) atTop (𝓝 x_d) ∧
      Tendsto (fun t ↦ lfMeanOpinion (x t)) atTop (𝓝 x_d) := by
  let mF : ℝ → ℝ := fun t ↦ lfMeanOpinion (x t)
  let mL : ℝ → ℝ := fun t ↦ lfMeanOpinion (xL t)
  have hgL_c := eq_zero_val_of_hasDerivWithinAt_zero (g := fun t ↦ (mL t - x_d) * Real.exp t)
    fun t ht ↦ (((lf_meanOpinion_leader_hasDerivWithinAt hsol ht).sub_const x_d).congr_deriv
      (hfb t ht)).mul (Real.hasDerivAt_exp t).hasDerivWithinAt |>.congr_deriv (by ring)
  have hmL_eq : ∀ t ≥ 0, mL t = x_d + (mL 0 - x_d) * Real.exp (-t) := fun t ht ↦ by
    have h := hgL_c t ht; simp only [Real.exp_zero, mul_one] at h
    have hmul := congrArg (· * Real.exp (-t)) h
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hmul; linarith
  have hgF_c := eq_zero_val_of_hasDerivWithinAt_zero
    (g := fun t ↦ (mF t - x_d) * Real.exp t - (mL 0 - x_d) * t) fun t ht ↦ by
      have h1 := ((lf_meanOpinion_follower_hasDerivWithinAt hsol ht).sub_const x_d).mul
        (Real.hasDerivAt_exp t).hasDerivWithinAt
      have h2 : HasDerivWithinAt (fun s ↦ (mL 0 - x_d) * s) (mL 0 - x_d) (Set.Ici 0) t := by
        simpa using ((hasDerivAt_id t).const_mul (mL 0 - x_d)).hasDerivWithinAt
      refine (h1.sub h2).congr_deriv ?_
      have hmLt := hmL_eq t ht; dsimp only [mL, mF] at hmLt ⊢
      rw [hmLt, show (x_d + (lfMeanOpinion (xL 0) - x_d) * Real.exp (-t) - lfMeanOpinion (x t)) *
          Real.exp t + (lfMeanOpinion (x t) - x_d) * Real.exp t - (lfMeanOpinion (xL 0) - x_d) =
          (lfMeanOpinion (xL 0) - x_d) * (Real.exp (-t) * Real.exp t) -
          (lfMeanOpinion (xL 0) - x_d) by ring,
        ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, sub_self]
  have hmF_eq : ∀ t ≥ 0, mF t = x_d + ((mF 0 - x_d) + (mL 0 - x_d) * t) * Real.exp (-t) :=
    fun t ht ↦ by
      have h := hgF_c t ht; simp only [Real.exp_zero, mul_one, mul_zero, sub_zero] at h
      have hmul := congrArg (· * Real.exp (-t)) (show (mF t - x_d) * Real.exp t =
        (mF 0 - x_d) + (mL 0 - x_d) * t by linarith)
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hmul; linarith
  have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have htexp0 : Tendsto (fun t : ℝ ↦ t * Real.exp (-t)) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have hlimL : Tendsto (fun t ↦ x_d + (mL 0 - x_d) * Real.exp (-t)) atTop (𝓝 x_d) := by
    simpa using (tendsto_const_nhds (x := x_d)).add
      ((tendsto_const_nhds (x := mL 0 - x_d)).mul hexp0)
  have hlimF : Tendsto (fun t ↦ x_d + ((mF 0 - x_d) * Real.exp (-t) +
      (mL 0 - x_d) * (t * Real.exp (-t)))) atTop (𝓝 x_d) := by
    simpa using (tendsto_const_nhds (x := x_d)).add
      (((tendsto_const_nhds (x := mF 0 - x_d)).mul hexp0).add
        ((tendsto_const_nhds (x := mL 0 - x_d)).mul htexp0))
  refine ⟨hlimL.congr' (eventually_atTop.mpr ⟨0, fun t ht ↦ (hmL_eq t ht).symm⟩),
    hlimF.congr' (eventually_atTop.mpr ⟨0, fun t ht ↦ by
      change x_d + ((mF 0 - x_d) * Real.exp (-t) + (mL 0 - x_d) * (t * Real.exp (-t))) = mF t
      rw [hmF_eq t ht]; ring⟩)⟩

end LeadersFollowers

/-! ### Section 2.4: Control through Lying -/
section ControlThroughLying

/-- Microscopic lying-control drift: agent `0` has zero drift, and truth-teller `i ≠ 0` obeys
`N⁻¹ (φ (u i - x i) * (u i - x i) + ∑ j ≠ 0, φ (x j - x i) * (x j - x i))`. -/
noncomputable def lyingDrift (N : ℕ) [NeZero N] (φ : ℝ → ℝ) (u x : Fin N → ℝ) (i : Fin N) : ℝ :=
  if i = 0 then 0
  else (N : ℝ)⁻¹ * (φ (u i - x i) * (u i - x i) +
    ∑ j ∈ Finset.univ.erase 0, φ (x j - x i) * (x j - x i))

theorem lyingDrift_def (N : ℕ) [NeZero N] (φ : ℝ → ℝ) (u x : Fin N → ℝ) (i : Fin N) :
    lyingDrift N φ u x i = if i = 0 then 0 else (N : ℝ)⁻¹ * (φ (u i - x i) * (u i - x i) +
      ∑ j ∈ Finset.univ.erase 0, φ (x j - x i) * (x j - x i)) := by rfl
@[simp, grind =] theorem lyingDrift_zero (N : ℕ) [NeZero N] (φ : ℝ → ℝ) (u x : Fin N → ℝ) :
    lyingDrift N φ u x 0 = 0 := ite_eq_left rfl
@[simp, grind =] theorem lyingDrift_of_ne_zero (N : ℕ) [NeZero N] (φ : ℝ → ℝ) (u x : Fin N → ℝ)
    {i : Fin N} (hi : i ≠ 0) : lyingDrift N φ u x i = (N : ℝ)⁻¹ * (φ (u i - x i) * (u i - x i) +
      ∑ j ∈ Finset.univ.erase 0, φ (x j - x i) * (x j - x i)) := ite_eq_right hi

/-- Global solution predicate on `[0, ∞)` for the microscopic lying-control ODE system. -/
def IsLyingSol (N : ℕ) [NeZero N] (φ : ℝ → ℝ) (u : ℝ → Fin N → ℝ)
    (x₀ : Fin N → ℝ) (x_d : ℝ) (x : ℝ → Fin N → ℝ) : Prop :=
  ContinuousOn x (Set.Ici 0) ∧ x 0 = x₀ ∧ x₀ 0 = x_d ∧
    ∀ t ∈ Set.Ici (0 : ℝ), ∀ i : Fin N,
      HasDerivWithinAt (fun s ↦ x s i) (lyingDrift N φ (u t) (x t) i) (Set.Ici 0) t
theorem isLyingSol_def (N : ℕ) [NeZero N] (φ : ℝ → ℝ) (u : ℝ → Fin N → ℝ)
    (x₀ : Fin N → ℝ) (x_d : ℝ) (x : ℝ → Fin N → ℝ) :
    IsLyingSol N φ u x₀ x_d x = (ContinuousOn x (Set.Ici 0) ∧ x 0 = x₀ ∧ x₀ 0 = x_d ∧
      ∀ t ∈ Set.Ici (0 : ℝ), ∀ i : Fin N,
        HasDerivWithinAt (fun s ↦ x s i) (lyingDrift N φ (u t) (x t) i) (Set.Ici 0) t) := by rfl
@[grind =] theorem isLyingSol_iff {N : ℕ} [NeZero N] {φ : ℝ → ℝ} {u : ℝ → Fin N → ℝ}
    {x₀ : Fin N → ℝ} {x_d : ℝ} {x : ℝ → Fin N → ℝ} :
    IsLyingSol N φ u x₀ x_d x ↔ ContinuousOn x (Set.Ici 0) ∧ x 0 = x₀ ∧ x₀ 0 = x_d ∧
      ∀ t ∈ Set.Ici (0 : ℝ), ∀ i : Fin N,
        HasDerivWithinAt (fun s ↦ x s i) (lyingDrift N φ (u t) (x t) i) (Set.Ici 0) t := Iff.rfl

/-- Bridge identifying `Papers.arxiv_2601_07619.IsLyingSol` with `ODE.IsGlobalODESolutionIci`. -/
theorem isLyingSol_iff_isGlobalODESolutionIci {N : ℕ} [NeZero N] {φ : ℝ → ℝ}
    {u : ℝ → Fin N → ℝ} {x₀ : Fin N → ℝ} {x_d : ℝ} {x : ℝ → Fin N → ℝ} :
    IsLyingSol N φ u x₀ x_d x ↔
      x₀ 0 = x_d ∧ ODE.IsGlobalODESolutionIci (fun t q ↦ lyingDrift N φ (u t) q) x₀ x := by
  rw [isLyingSol_iff, ODE.isGlobalODESolutionIci_iff]
  exact ⟨fun ⟨hc, h0, hxd, hd⟩ ↦ ⟨hxd, hc, h0, fun t ht ↦ hasDerivWithinAt_pi.mpr (hd t ht)⟩,
    fun ⟨hxd, hc, h0, hd⟩ ↦ ⟨hc, h0, hxd, fun t ht ↦ hasDerivWithinAt_pi.mp (hd t ht)⟩⟩

/-- Since `ẋ₁ = 0` and `x₁(0) = x_d`, any solution satisfies `x t 0 = x_d` for all `t ≥ 0`. -/
theorem IsLyingSol.liar_eq {N : ℕ} [NeZero N] {φ : ℝ → ℝ} {u : ℝ → Fin N → ℝ}
    {x₀ : Fin N → ℝ} {x_d : ℝ} {x : ℝ → Fin N → ℝ}
    (hsol : IsLyingSol N φ u x₀ x_d x) {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) : x t 0 = x_d := by
  have hc := eq_zero_val_of_hasDerivWithinAt_zero (g := fun s ↦ x s 0) (fun s hs ↦ by
    have hd := hsol.2.2.2 s hs 0; rwa [lyingDrift_zero] at hd) t ht
  rw [hc, hsol.2.1, hsol.2.2.1]

/-- Lying optimal control cost functional over `[0, T]`:
`∫_0^T (∑_{i=1}^N (1 / 2) (x_i - x_d)^2 + (ν / 2) ∑_{i=2}^N (u_i - x_d)^2) ds`. -/
noncomputable def lyingCost {N : ℕ} [NeZero N] (ν T x_d : ℝ) (x u : ℝ → Fin N → ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..T, (∑ i : Fin N, (1 / 2 : ℝ) * (x s i - x_d) ^ 2 +
    (ν / 2) * ∑ i ∈ Finset.univ.erase (0 : Fin N), (u s i - x_d) ^ 2)
theorem lyingCost_def {N : ℕ} [NeZero N] (ν T x_d : ℝ) (x u : ℝ → Fin N → ℝ) :
    lyingCost ν T x_d x u = ∫ s in (0 : ℝ)..T, (∑ i : Fin N, (1 / 2 : ℝ) * (x s i - x_d) ^ 2 +
      (ν / 2) * ∑ i ∈ Finset.univ.erase (0 : Fin N), (u s i - x_d) ^ 2) := by rfl
/-- Macroscopic truth-teller interaction drift in the lying Fokker–Planck equation:
`P[μ_T](x) = ∫_{-1}^1 φ(x_* - x) (x_* - x) μ_T(x_*) dx_*`. -/
noncomputable def lyingInteractionDrift (φ μ : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ x_star in (-1 : ℝ)..1, φ (x_star - x) * (x_star - x) * μ x_star
theorem lyingInteractionDrift_def (φ μ : ℝ → ℝ) (x : ℝ) : lyingInteractionDrift φ μ x =
    ∫ x_star in (-1 : ℝ)..1, φ (x_star - x) * (x_star - x) * μ x_star := by rfl
/-- Macroscopic liar control drift in the lying Fokker–Planck equation:
`H[μ_T](x) = φ(u(x) - x) * (u(x) - x)`. -/
noncomputable def lyingControlDrift (φ : ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ := φ (u x - x) * (u x - x)
theorem lyingControlDrift_def (φ : ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) :
    lyingControlDrift φ u x = φ (u x - x) * (u x - x) := by rfl
/-- Reduced instantaneous binary Hamiltonian in the quasi-invariant lying control limit:
`(x - x_d) * φ(u - x) * (u - x) + (κ / 2) * (u - x_d)^2`. -/
noncomputable def lyingInstHamiltonian (φ : ℝ → ℝ) (κ x x_d u : ℝ) : ℝ :=
  (x - x_d) * (φ (u - x) * (u - x)) + (κ / 2) * (u - x_d) ^ 2
theorem lyingInstHamiltonian_def (φ : ℝ → ℝ) (κ x x_d u : ℝ) : lyingInstHamiltonian φ κ x x_d u =
    (x - x_d) * (φ (u - x) * (u - x)) + (κ / 2) * (u - x_d) ^ 2 := by rfl

/-- **Quasi-invariant first-order optimality for control through lying**: if `0 < κ` and
`uStar` is a critical point of `lyingInstHamiltonian φ κ x x_d` where
`v ↦ φ (v - x) * (v - x)` is differentiable, then
`uStar = x_d - κ⁻¹ * (x - x_d) * deriv (fun v ↦ φ (v - x) * (v - x)) uStar`. -/
theorem lying_inst_control_eq_of_critical {φ : ℝ → ℝ} {κ x x_d uStar : ℝ} (hκ : 0 < κ)
    (hdiff : DifferentiableAt ℝ (fun v ↦ φ (v - x) * (v - x)) uStar)
    (hcrit : deriv (lyingInstHamiltonian φ κ x x_d) uStar = 0) :
    uStar = x_d - κ⁻¹ * (x - x_d) * deriv (fun v ↦ φ (v - x) * (v - x)) uStar := by
  let g : ℝ → ℝ := fun v ↦ φ (v - x) * (v - x)
  have hd2 : HasDerivAt (fun v ↦ (κ / 2) * (v - x_d) ^ 2) (κ * (uStar - x_d)) uStar := by
    have hsub : HasDerivAt (fun v : ℝ ↦ v - x_d) 1 uStar := (hasDerivAt_id uStar).sub_const x_d
    convert (hsub.pow 2).const_mul (κ / 2) using 1; ring
  have heq0 : (x - x_d) * deriv g uStar + κ * (uStar - x_d) = 0 :=
    (((hdiff.hasDerivAt).const_mul (x - x_d)).add hd2).deriv ▸ hcrit
  have hmul : κ * (uStar - x_d) = -((x - x_d) * deriv g uStar) := by linarith
  have hsub : uStar - x_d = -κ⁻¹ * (x - x_d) * deriv g uStar := by
    calc uStar - x_d = κ⁻¹ * (κ * (uStar - x_d)) := by field_simp [hκ.ne']
      _ = -κ⁻¹ * (x - x_d) * deriv g uStar := by rw [hmul]; ring
  linarith

/-- **Local-minimum corollary for quasi-invariant lying control**: any local minimizer `uStar`
of `lyingInstHamiltonian φ κ x x_d` (`0 < κ`) at which `v ↦ φ (v - x) * (v - x)` is
differentiable satisfies the implicit first-order optimality equation. -/
theorem lying_inst_control_eq_of_isLocalMin {φ : ℝ → ℝ} {κ x x_d uStar : ℝ} (hκ : 0 < κ)
    (hdiff : DifferentiableAt ℝ (fun v ↦ φ (v - x) * (v - x)) uStar)
    (hmin : IsLocalMin (lyingInstHamiltonian φ κ x x_d) uStar) :
    uStar = x_d - κ⁻¹ * (x - x_d) * deriv (fun v ↦ φ (v - x) * (v - x)) uStar :=
  lying_inst_control_eq_of_critical hκ hdiff hmin.deriv_eq_zero

/-- **Quasi-invariant `ε → 0⁺` scaled binary cost limit**: under the binary step
`x' = x + ε * φ (u - x) * (u - x)` and scaled regularization `ν(ε) = ε * κ`, the rescaled
instantaneous objective `(1 / 2 (x' - x_d)^2 - 1 / 2 (x - x_d)^2 + (ε κ / 2)(u - x_d)^2) / ε`
converges to `lyingInstHamiltonian φ κ x x_d u` as `ε → 0⁺`. -/
theorem lying_quasiInvariant_hamiltonian_limit (φ : ℝ → ℝ) (κ x x_d u : ℝ) :
    Tendsto (fun ε : ℝ ↦ ((1 / 2 : ℝ) * (x + ε * (φ (u - x) * (u - x)) - x_d) ^ 2 -
        (1 / 2 : ℝ) * (x - x_d) ^ 2 + ((ε * κ) / 2) * (u - x_d) ^ 2) / ε)
      (𝓝[>] 0) (𝓝 (lyingInstHamiltonian φ κ x x_d u)) := by
  let d := φ (u - x) * (u - x)
  have hlim : Tendsto (fun ε : ℝ ↦ lyingInstHamiltonian φ κ x x_d u + (ε / 2) * d ^ 2)
      (𝓝[>] 0) (𝓝 (lyingInstHamiltonian φ κ x x_d u)) := by
    have h0 : Tendsto (fun ε : ℝ ↦ lyingInstHamiltonian φ κ x x_d u + (ε / 2) * d ^ 2) (𝓝 0)
        (𝓝 (lyingInstHamiltonian φ κ x x_d u + (0 / 2) * d ^ 2)) :=
      tendsto_const_nhds.add ((tendsto_id.div_const 2).mul_const (d ^ 2))
    simpa only [zero_div, zero_mul, add_zero] using h0.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [lyingInstHamiltonian_def]; field_simp [hε.ne']; ring

end ControlThroughLying

/-! ### Section 2.5: Network Control -/
section NetworkControl

/-- Network edge-weight control speed `s(u) = S * u^2`. -/
def netControlSpeed (S u : ℝ) : ℝ := S * u ^ 2
theorem netControlSpeed_def (S u : ℝ) : netControlSpeed S u = S * u ^ 2 := by rfl
@[simp] theorem netControlSpeed_nonneg {S : ℝ} (hS : 0 ≤ S) (u : ℝ) :
    0 ≤ netControlSpeed S u := mul_nonneg hS (sq_nonneg u)
/-- Network edge-weight control direction `ℓ(u) = (1 / 2) * (u + 1)`. -/
noncomputable def netControlDir (u : ℝ) : ℝ := (1 / 2 : ℝ) * (u + 1)
theorem netControlDir_def (u : ℝ) : netControlDir u = (1 / 2 : ℝ) * (u + 1) := by rfl
@[simp] theorem netControlDir_nonneg {u : ℝ} (hu : -1 ≤ u) : 0 ≤ netControlDir u := by
  rw [netControlDir_def]; linarith
@[simp] theorem netControlDir_le_one {u : ℝ} (hu : u ≤ 1) : netControlDir u ≤ 1 := by
  rw [netControlDir_def]; linarith
theorem netControlDir_mem_Icc {u : ℝ} (hu : u ∈ Set.Icc (-1) 1) :
    netControlDir u ∈ Set.Icc 0 1 := ⟨netControlDir_nonneg hu.1, netControlDir_le_one hu.2⟩
/-- Opinion drift `(d i)⁻¹ ∑ j, w i j * φ |x j - x i| * (x j - x i)`. -/
noncomputable def netOpinionDrift (N : ℕ) (d : Fin N → ℝ) (φ : ℝ → ℝ)
    (w : Fin N → Fin N → ℝ) (x : Fin N → ℝ) (i : Fin N) : ℝ :=
  (d i)⁻¹ * ∑ j : Fin N, w i j * φ |x j - x i| * (x j - x i)
theorem netOpinionDrift_def (N : ℕ) (d : Fin N → ℝ) (φ : ℝ → ℝ) (w : Fin N → Fin N → ℝ)
    (x : Fin N → ℝ) (i : Fin N) : netOpinionDrift N d φ w x i =
      (d i)⁻¹ * ∑ j : Fin N, w i j * φ |x j - x i| * (x j - x i) := by rfl
/-- Edge-weight drift `s(u i j) * (ℓ(u i j) - w i j)`. -/
noncomputable def netWeightDrift {N : ℕ} (S : ℝ) (u w : Fin N → Fin N → ℝ) (i j : Fin N) : ℝ :=
  netControlSpeed S (u i j) * (netControlDir (u i j) - w i j)
theorem netWeightDrift_def {N : ℕ} (S : ℝ) (u w : Fin N → Fin N → ℝ) (i j : Fin N) :
    netWeightDrift S u w i j = netControlSpeed S (u i j) * (netControlDir (u i j) - w i j) := by rfl

/-- Predicate stating that `(x, w)` is a global solution on `[0, ∞)` to the coupled network
control ODE system with speed bound `S`, normalization weights `d`, kernel `φ`, control `u`,
and initial state `(x₀, w₀)`. -/
def IsNetworkControlSol (N : ℕ) (S : ℝ) (d : ℝ → Fin N → ℝ) (φ : ℝ → ℝ)
    (u : ℝ → Fin N → Fin N → ℝ) (x₀ : Fin N → ℝ) (w₀ : Fin N → Fin N → ℝ)
    (x : ℝ → Fin N → ℝ) (w : ℝ → Fin N → Fin N → ℝ) : Prop :=
  ContinuousOn x (Set.Ici 0) ∧ ContinuousOn w (Set.Ici 0) ∧ x 0 = x₀ ∧ w 0 = w₀ ∧
    (∀ t ∈ Set.Ici (0 : ℝ), ∀ i : Fin N, HasDerivWithinAt (fun s ↦ x s i)
      ((d t i)⁻¹ * ∑ j : Fin N, w t i j * φ |x t j - x t i| * (x t j - x t i)) (Set.Ici 0) t) ∧
    (∀ t ∈ Set.Ici (0 : ℝ), ∀ i j : Fin N, i ≠ j → HasDerivWithinAt (fun s ↦ w s i j)
      (netControlSpeed S (u t i j) * (netControlDir (u t i j) - w t i j)) (Set.Ici 0) t)
theorem isNetworkControlSol_def (N : ℕ) (S : ℝ) (d : ℝ → Fin N → ℝ) (φ : ℝ → ℝ)
    (u : ℝ → Fin N → Fin N → ℝ) (x₀ : Fin N → ℝ) (w₀ : Fin N → Fin N → ℝ)
    (x : ℝ → Fin N → ℝ) (w : ℝ → Fin N → Fin N → ℝ) :
    IsNetworkControlSol N S d φ u x₀ w₀ x w =
      (ContinuousOn x (Set.Ici 0) ∧ ContinuousOn w (Set.Ici 0) ∧ x 0 = x₀ ∧ w 0 = w₀ ∧
        (∀ t ∈ Set.Ici (0 : ℝ), ∀ i : Fin N, HasDerivWithinAt (fun s ↦ x s i)
          ((d t i)⁻¹ * ∑ j : Fin N, w t i j * φ |x t j - x t i| * (x t j - x t i))
          (Set.Ici 0) t) ∧
        (∀ t ∈ Set.Ici (0 : ℝ), ∀ i j : Fin N, i ≠ j → HasDerivWithinAt (fun s ↦ w s i j)
          (netControlSpeed S (u t i j) * (netControlDir (u t i j) - w t i j))
          (Set.Ici 0) t)) := by rfl
@[grind =] theorem isNetworkControlSol_iff {N : ℕ} {S : ℝ} {d : ℝ → Fin N → ℝ} {φ : ℝ → ℝ}
    {u : ℝ → Fin N → Fin N → ℝ} {x₀ : Fin N → ℝ} {w₀ : Fin N → Fin N → ℝ}
    {x : ℝ → Fin N → ℝ} {w : ℝ → Fin N → Fin N → ℝ} :
    IsNetworkControlSol N S d φ u x₀ w₀ x w ↔
      ContinuousOn x (Set.Ici 0) ∧ ContinuousOn w (Set.Ici 0) ∧ x 0 = x₀ ∧ w 0 = w₀ ∧
        (∀ t ∈ Set.Ici (0 : ℝ), ∀ i : Fin N, HasDerivWithinAt (fun s ↦ x s i)
          ((d t i)⁻¹ * ∑ j : Fin N, w t i j * φ |x t j - x t i| * (x t j - x t i))
          (Set.Ici 0) t) ∧
        (∀ t ∈ Set.Ici (0 : ℝ), ∀ i j : Fin N, i ≠ j → HasDerivWithinAt (fun s ↦ w s i j)
          (netControlSpeed S (u t i j) * (netControlDir (u t i j) - w t i j))
          (Set.Ici 0) t) := Iff.rfl

private lemma max_zero_le_of_deriv_nonpos {g g' : ℝ → ℝ}
    (hd : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt g (g' t) (Set.Ici 0) t)
    (hnonpos : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ g t → g' t ≤ 0) (hg0 : g 0 ≤ 0) :
    ∀ t ≥ 0, g t ≤ 0 := fun t ht ↦ by
  have h := antitoneOn_max_finset_sup'_of_active Finset.univ_nonempty
    (c := fun _ ↦ (0 : ℝ)) (c' := fun _ ↦ 0) (g := fun (_ : Unit) s ↦ g s)
    (g' := fun _ s ↦ g' s) (fun s _ ↦ hasDerivWithinAt_const s (Set.Ici 0) 0) (fun _ _ ↦ le_rfl)
    (fun s hs _ _ ↦ hd s hs) (fun s hs _ _ hge _ ↦ hnonpos s hs hge)
  have h1 := (le_max_right (0 : ℝ) (g t)).trans (h self_mem_Ici ht ht)
  simp only [Finset.sup'_const, max_eq_left hg0] at h1; exact h1

/-- **Forward `[0, 1]` edge-weight invariance**: if `0 ≤ S`, `u t i j ∈ [-1, 1]` for all
`t ≥ 0` and `i ≠ j`, and `w₀ i j ∈ [0, 1]`, then `w t i j ∈ [0, 1]` for all `t ≥ 0` and `i ≠ j`. -/
theorem netWeight_mem_Icc {N : ℕ} {S : ℝ} {d : ℝ → Fin N → ℝ} {φ : ℝ → ℝ}
    {u : ℝ → Fin N → Fin N → ℝ} {x₀ : Fin N → ℝ} {w₀ : Fin N → Fin N → ℝ}
    {x : ℝ → Fin N → ℝ} {w : ℝ → Fin N → Fin N → ℝ}
    (hsol : IsNetworkControlSol N S d φ u x₀ w₀ x w) (hS : 0 ≤ S)
    (hu : ∀ t ≥ 0, ∀ i j : Fin N, i ≠ j → u t i j ∈ Set.Icc (-1) 1)
    (hw₀ : ∀ i j : Fin N, i ≠ j → w₀ i j ∈ Set.Icc 0 1) :
    ∀ t ≥ 0, ∀ i j : Fin N, i ≠ j → w t i j ∈ Set.Icc 0 1 := fun t ht i j hij ↦ by
  have hlo := max_zero_le_of_deriv_nonpos (g := fun s ↦ -w s i j)
    (fun s hs ↦ (hsol.2.2.2.2.2 s hs i j hij).neg)
    (fun s hs _ ↦ neg_nonpos.mpr (mul_nonneg (netControlSpeed_nonneg hS _)
      (by linarith [netControlDir_nonneg (hu s hs i j hij).1])))
    (by rw [hsol.2.2.2.1]; linarith [(hw₀ i j hij).1]) t ht
  have hhi := max_zero_le_of_deriv_nonpos (g := fun s ↦ w s i j - 1)
    (fun s hs ↦ (hsol.2.2.2.2.2 s hs i j hij).sub_const 1)
    (fun s hs _ ↦ mul_nonpos_of_nonneg_of_nonpos (netControlSpeed_nonneg hS _)
      (by linarith [netControlDir_le_one (hu s hs i j hij).2]))
    (by rw [hsol.2.2.2.1]; linarith [(hw₀ i j hij).2]) t ht
  exact ⟨by linarith, by linarith⟩

/-- Network control cost functional over `[0, T]`:
`∫_0^T (α ∑_{i,j} u_{ij}(s)^2 + β ∑_i (x_i(s) - x_d)^2) ds`. -/
noncomputable def netControlCost {N : ℕ} (α β T x_d : ℝ)
    (x : ℝ → Fin N → ℝ) (u : ℝ → Fin N → Fin N → ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..T,
    (α * ∑ i : Fin N, ∑ j : Fin N, (u s i j) ^ 2 + β * ∑ i : Fin N, (x s i - x_d) ^ 2)
theorem netControlCost_def {N : ℕ} (α β T x_d : ℝ) (x : ℝ → Fin N → ℝ)
    (u : ℝ → Fin N → Fin N → ℝ) : netControlCost α β T x_d x u = ∫ s in (0 : ℝ)..T,
      (α * ∑ i : Fin N, ∑ j : Fin N, (u s i j) ^ 2 + β * ∑ i : Fin N, (x s i - x_d) ^ 2) := by rfl

/-- Root set `R_φ = {r ∈ [0, 2] | φ r = 0}` of an interaction function `φ`. -/
def interactionRootSet (φ : ℝ → ℝ) : Set ℝ := {r ∈ Set.Icc (0 : ℝ) 2 | φ r = 0}
theorem interactionRootSet_def (φ : ℝ → ℝ) :
    interactionRootSet φ = {r ∈ Set.Icc (0 : ℝ) 2 | φ r = 0} := by rfl
@[simp, grind =] theorem mem_interactionRootSet {φ : ℝ → ℝ} {r : ℝ} :
    r ∈ interactionRootSet φ ↔ r ∈ Set.Icc (0 : ℝ) 2 ∧ φ r = 0 := Iff.rfl
theorem interactionRootSet_bddBelow (φ : ℝ → ℝ) : BddBelow (interactionRootSet φ) :=
  ⟨0, fun _ hr ↦ hr.1.1⟩

/-- Interaction threshold `r^*` of `φ`: `sInf (interactionRootSet φ)` if nonempty, else `2`. -/
noncomputable def interactionRadius (φ : ℝ → ℝ) : ℝ := by
  classical
  exact if (interactionRootSet φ).Nonempty then sInf (interactionRootSet φ) else 2
theorem interactionRadius_def (φ : ℝ → ℝ) : interactionRadius φ = by
    classical
    exact if (interactionRootSet φ).Nonempty then sInf (interactionRootSet φ) else 2 := by rfl
theorem interactionRadius_nonneg (φ : ℝ → ℝ) : 0 ≤ interactionRadius φ := by
  classical
  rw [interactionRadius_def]; split_ifs with hne <;>
    [exact le_csInf hne fun _ hr ↦ hr.1.1; norm_num]
theorem interactionRadius_le_two (φ : ℝ → ℝ) : interactionRadius φ ≤ 2 := by
  classical
  rw [interactionRadius_def]; split_ifs with hne
  · obtain ⟨r, hr⟩ := hne; exact (csInf_le (interactionRootSet_bddBelow φ) hr).trans hr.1.2
  · exact le_rfl
theorem interactionRadius_mem_Icc (φ : ℝ → ℝ) : interactionRadius φ ∈ Set.Icc (0 : ℝ) 2 :=
  ⟨interactionRadius_nonneg φ, interactionRadius_le_two φ⟩

/-- For an antitone nonnegative interaction function on `[0, 2]`, `φ` vanishes at every
`r ∈ [0, 2]` strictly exceeding `interactionRadius φ`. -/
theorem φ_eq_zero_of_interactionRadius_lt {φ : ℝ → ℝ}
    (hφ_nn : ∀ r ∈ Set.Icc (0 : ℝ) 2, 0 ≤ φ r) (hφ_anti : AntitoneOn φ (Set.Icc 0 2))
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 2) (hgt : interactionRadius φ < r) : φ r = 0 := by
  classical
  rw [interactionRadius_def] at hgt; split_ifs at hgt with hne
  · obtain ⟨r₀, hr₀, hr₀_lt⟩ := exists_lt_of_csInf_lt hne hgt
    exact le_antisymm ((hφ_anti hr₀.1 hr hr₀_lt.le).trans hr₀.2.le) (hφ_nn r hr)
  · linarith [hr.2]

/-- Minimum opinion `x_m(t) = min_i x_i(t)` at time `t`. -/
noncomputable def minOpinion {N : ℕ} [NeZero N] (x : ℝ → Fin N → ℝ) (t : ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i ↦ x t i)
/-- Maximum opinion `x^M(t) = max_i x_i(t)` at time `t`. -/
noncomputable def maxOpinion {N : ℕ} [NeZero N] (x : ℝ → Fin N → ℝ) (t : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ x t i)
theorem minOpinion_def {N : ℕ} [NeZero N] (x : ℝ → Fin N → ℝ) (t : ℝ) :
    minOpinion x t = Finset.univ.inf' Finset.univ_nonempty (fun i ↦ x t i) := by rfl
theorem maxOpinion_def {N : ℕ} [NeZero N] (x : ℝ → Fin N → ℝ) (t : ℝ) :
    maxOpinion x t = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ x t i) := by rfl
theorem minOpinion_le {N : ℕ} [NeZero N] (x : ℝ → Fin N → ℝ) (t : ℝ) (i : Fin N) :
    minOpinion x t ≤ x t i := Finset.inf'_le (f := fun j ↦ x t j) (Finset.mem_univ i)
theorem le_maxOpinion {N : ℕ} [NeZero N] (x : ℝ → Fin N → ℝ) (t : ℝ) (i : Fin N) :
    x t i ≤ maxOpinion x t := Finset.le_sup' (f := fun j ↦ x t j) (Finset.mem_univ i)
theorem minOpinion_le_maxOpinion {N : ℕ} [NeZero N] (x : ℝ → Fin N → ℝ) (t : ℝ) :
    minOpinion x t ≤ maxOpinion x t := (minOpinion_le x t 0).trans (le_maxOpinion x t 0)

/-- **Monotonicity of `maxOpinion` on `[0, ∞)`**: whenever `0 ≤ w t i j` (`i ≠ j`), `0 ≤ φ r`
for `r ≥ 0`, and `0 < d t i`, `maxOpinion x` is antitone on `Set.Ici 0`. -/
theorem antitoneOn_maxOpinion {N : ℕ} [NeZero N] {S : ℝ} {d : ℝ → Fin N → ℝ} {φ : ℝ → ℝ}
    {u : ℝ → Fin N → Fin N → ℝ} {x₀ : Fin N → ℝ} {w₀ : Fin N → Fin N → ℝ}
    {x : ℝ → Fin N → ℝ} {w : ℝ → Fin N → Fin N → ℝ}
    (hsol : IsNetworkControlSol N S d φ u x₀ w₀ x w)
    (hw : ∀ t ≥ 0, ∀ i j : Fin N, i ≠ j → 0 ≤ w t i j)
    (hφ : ∀ r ≥ 0, 0 ≤ φ r) (hd : ∀ t ≥ 0, ∀ i : Fin N, 0 < d t i) :
    AntitoneOn (maxOpinion x) (Set.Ici 0) :=
  antitoneOn_finset_sup'_of_active Finset.univ_nonempty (g := fun i t ↦ x t i)
    (g' := fun i t ↦ (d t i)⁻¹ * ∑ j : Fin N, w t i j * φ |x t j - x t i| * (x t j - x t i))
    (fun t ht i _ ↦ hsol.2.2.2.2.1 t ht i) fun t ht i _ hi ↦
      mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (hd t ht i).le) (Finset.sum_nonpos fun j _ ↦ by
        rcases eq_or_ne i j with rfl | hij; · simp
        exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hw t ht i j hij) (hφ _ (abs_nonneg _)))
          (sub_nonpos.mpr (hi ▸ Finset.le_sup' (f := fun m ↦ x t m) (Finset.mem_univ j))))

/-- **Monotonicity of `minOpinion` on `[0, ∞)`**: whenever `0 ≤ w t i j` (`i ≠ j`), `0 ≤ φ r`
for `r ≥ 0`, and `0 < d t i`, `minOpinion x` is monotone on `Set.Ici 0`. -/
theorem monotoneOn_minOpinion {N : ℕ} [NeZero N] {S : ℝ} {d : ℝ → Fin N → ℝ} {φ : ℝ → ℝ}
    {u : ℝ → Fin N → Fin N → ℝ} {x₀ : Fin N → ℝ} {w₀ : Fin N → Fin N → ℝ}
    {x : ℝ → Fin N → ℝ} {w : ℝ → Fin N → Fin N → ℝ}
    (hsol : IsNetworkControlSol N S d φ u x₀ w₀ x w)
    (hw : ∀ t ≥ 0, ∀ i j : Fin N, i ≠ j → 0 ≤ w t i j)
    (hφ : ∀ r ≥ 0, 0 ≤ φ r) (hd : ∀ t ≥ 0, ∀ i : Fin N, 0 < d t i) :
    MonotoneOn (minOpinion x) (Set.Ici 0) := by
  have hs : (Finset.univ : Finset (Fin N)).Nonempty := Finset.univ_nonempty
  have hanti := antitoneOn_finset_sup'_of_active hs (g := fun i t ↦ -x t i)
    (g' := fun i t ↦ -((d t i)⁻¹ * ∑ j : Fin N, w t i j * φ |x t j - x t i| * (x t j - x t i)))
    (fun t ht i _ ↦ (hsol.2.2.2.2.1 t ht i).neg) fun t ht i _ hi ↦
      neg_nonpos.mpr (mul_nonneg (inv_nonneg.mpr (hd t ht i).le) (Finset.sum_nonneg fun j _ ↦ by
        rcases eq_or_ne i j with rfl | hij; · simp
        have hle : -x t j ≤ -x t i := hi ▸ Finset.le_sup' (f := fun m ↦ -x t m) (Finset.mem_univ j)
        exact mul_nonneg (mul_nonneg (hw t ht i j hij) (hφ _ (abs_nonneg _)))
          (sub_nonneg.mpr (by linarith))))
  have heq : ∀ t, minOpinion x t = -(Finset.univ.sup' hs (fun i ↦ -x t i)) := fun t ↦ by
    rw [minOpinion_def]; exact le_antisymm (le_neg.mpr (Finset.sup'_le hs _ fun i _ ↦
        neg_le_neg (Finset.inf'_le _ (Finset.mem_univ i))))
      (Finset.le_inf' hs _ fun i _ ↦ by
        linarith [Finset.le_sup' (f := fun j ↦ -x t j) (Finset.mem_univ i)])
  intro a ha b hb hab; rw [heq a, heq b]; exact neg_le_neg (hanti ha hb hab)

/-- **Forward `[-1, 1]` opinion invariance**: if `x₀ i ∈ [-1, 1]` for all `i`, then
`x t i ∈ [-1, 1]` for all `t ≥ 0` and all `i`. -/
theorem opinion_mem_Icc_of_init {N : ℕ} [NeZero N] {S : ℝ} {d : ℝ → Fin N → ℝ} {φ : ℝ → ℝ}
    {u : ℝ → Fin N → Fin N → ℝ} {x₀ : Fin N → ℝ} {w₀ : Fin N → Fin N → ℝ}
    {x : ℝ → Fin N → ℝ} {w : ℝ → Fin N → Fin N → ℝ}
    (hsol : IsNetworkControlSol N S d φ u x₀ w₀ x w)
    (hw : ∀ t ≥ 0, ∀ i j : Fin N, i ≠ j → 0 ≤ w t i j)
    (hφ : ∀ r ≥ 0, 0 ≤ φ r) (hd : ∀ t ≥ 0, ∀ i : Fin N, 0 < d t i)
    (hx₀ : ∀ i : Fin N, x₀ i ∈ Set.Icc (-1) 1) :
    ∀ t ≥ 0, ∀ i : Fin N, x t i ∈ Set.Icc (-1) 1 := fun t ht i ↦
  ⟨(Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦ by rw [hsol.2.2.1]; exact (hx₀ j).1).trans
      ((monotoneOn_minOpinion hsol hw hφ hd self_mem_Ici ht ht).trans (minOpinion_le x t i)),
   (le_maxOpinion x t i).trans ((antitoneOn_maxOpinion hsol hw hφ hd self_mem_Ici ht ht).trans
      (Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ by rw [hsol.2.2.1]; exact (hx₀ j).2))⟩

/-- **Target opinion invariance characterization**: assuming the population reaches consensus
(`∃ x_star, ∀ i, x t i → x_star`), it reaches consensus at `x_d ∈ [-1, 1]` if and only if
`x_d ∈ [minOpinion x t, maxOpinion x t]` for all `t ≥ 0`. -/
theorem prop_xd_mem_opinion_interval_iff {N : ℕ} [NeZero N] {S : ℝ} {d : ℝ → Fin N → ℝ}
    {φ : ℝ → ℝ} {u : ℝ → Fin N → Fin N → ℝ} {x₀ : Fin N → ℝ} {w₀ : Fin N → Fin N → ℝ}
    {x : ℝ → Fin N → ℝ} {w : ℝ → Fin N → Fin N → ℝ} {x_d : ℝ}
    (hsol : IsNetworkControlSol N S d φ u x₀ w₀ x w)
    (hw : ∀ t ≥ 0, ∀ i j : Fin N, i ≠ j → 0 ≤ w t i j)
    (hφ : ∀ r ≥ 0, 0 ≤ φ r) (hd : ∀ t ≥ 0, ∀ i : Fin N, 0 < d t i)
    (hx₀ : ∀ i : Fin N, x₀ i ∈ Set.Icc (-1) 1)
    (hcons : ∃ x_star : ℝ, ∀ i : Fin N, Tendsto (fun t ↦ x t i) atTop (𝓝 x_star)) :
    (x_d ∈ Set.Icc (-1 : ℝ) 1 ∧ ∀ i : Fin N, Tendsto (fun t ↦ x t i) atTop (𝓝 x_d)) ↔
      ∀ t ≥ 0, x_d ∈ Set.Icc (minOpinion x t) (maxOpinion x t) := by
  have hmin := monotoneOn_minOpinion hsol hw hφ hd
  have hmax := antitoneOn_maxOpinion hsol hw hφ hd
  constructor
  · rintro ⟨_, htend⟩ t ht
    exact ⟨ge_of_tendsto (htend 0) (eventually_atTop.mpr
        ⟨t, fun s hs ↦ (hmin ht (ht.trans hs) hs).trans (minOpinion_le x s 0)⟩),
      le_of_tendsto (htend 0) (eventually_atTop.mpr
        ⟨t, fun s hs ↦ (le_maxOpinion x s 0).trans (hmax ht (ht.trans hs) hs)⟩)⟩
  · intro hmem; obtain ⟨x_star, hx_star⟩ := hcons; have h0 := hmem 0 le_rfl
    have h0_m := opinion_mem_Icc_of_init hsol hw hφ hd hx₀ 0 le_rfl
    have hxd_mem : x_d ∈ Set.Icc (-1 : ℝ) 1 :=
      ⟨(Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦ (h0_m j).1).trans h0.1,
        h0.2.trans (Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ (h0_m j).2)⟩
    have both : ∀ ε > 0, ∃ T₀ : ℝ, ∀ t ≥ T₀,
        x_star - ε < minOpinion x t ∧ maxOpinion x t < x_star + ε := fun ε hε ↦ by
      choose T hT using fun i : Fin N ↦ Metric.tendsto_atTop.mp (hx_star i) ε hε
      refine ⟨Finset.univ.sup' Finset.univ_nonempty T, fun t ht ↦ ?_⟩
      have hlt : ∀ i : Fin N, |x t i - x_star| < ε := fun i ↦ by
        simpa [Real.dist_eq] using hT i t ((Finset.le_sup' (f := T) (Finset.mem_univ i)).trans ht)
      exact ⟨by rw [minOpinion_def, Finset.lt_inf'_iff Finset.univ_nonempty]
                intro i _; linarith [(abs_lt.mp (hlt i)).1],
        by rw [maxOpinion_def, Finset.sup'_lt_iff Finset.univ_nonempty]
           intro i _; linarith [(abs_lt.mp (hlt i)).2]⟩
    have htend : Tendsto (minOpinion x) atTop (𝓝 x_star) ∧
        Tendsto (maxOpinion x) atTop (𝓝 x_star) :=
      ⟨Metric.tendsto_atTop.mpr fun ε hε ↦ (both ε hε).elim fun T₀ hT₀ ↦ ⟨T₀, fun t ht ↦ by
        have := (hT₀ t ht).1; have := (minOpinion_le_maxOpinion x t).trans_lt (hT₀ t ht).2
        rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩⟩,
       Metric.tendsto_atTop.mpr fun ε hε ↦ (both ε hε).elim fun T₀ hT₀ ↦ ⟨T₀, fun t ht ↦ by
        have := (hT₀ t ht).1.trans_le (minOpinion_le_maxOpinion x t); have := (hT₀ t ht).2
        rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩⟩⟩
    exact ⟨hxd_mem, (le_antisymm
      (le_of_tendsto htend.1 (eventually_atTop.mpr ⟨0, fun t ht ↦ (hmem t ht).1⟩))
      (ge_of_tendsto htend.2 (eventually_atTop.mpr ⟨0, fun t ht ↦ (hmem t ht).2⟩))) ▸ hx_star⟩

/-- **Gaps exceeding `r^*` cannot be closed**: for an initially ordered population
`x₀ 0 ≤ ... ≤ x₀ (N-1)` in `[-1, 1]` with `φ` nonnegative on `[0, ∞)` and antitone on `[0, 2]`,
if there exists an adjacent gap `|x₀ (i + 1) - x₀ i| > interactionRadius φ`, then consensus is
impossible. -/
theorem prop_gaps_cannot_close {N : ℕ} [NeZero N] {S : ℝ} {d : ℝ → Fin N → ℝ}
    {φ : ℝ → ℝ} {u : ℝ → Fin N → Fin N → ℝ} {x₀ : Fin N → ℝ} {w₀ : Fin N → Fin N → ℝ}
    {x : ℝ → Fin N → ℝ} {w : ℝ → Fin N → Fin N → ℝ}
    (hsol : IsNetworkControlSol N S d φ u x₀ w₀ x w)
    (hx₀_mono : Monotone x₀) (hx₀_mem : ∀ i : Fin N, x₀ i ∈ Set.Icc (-1) 1)
    (hw : ∀ t ≥ 0, ∀ i j : Fin N, i ≠ j → 0 ≤ w t i j)
    (hd : ∀ t ≥ 0, ∀ i : Fin N, 0 < d t i)
    (hφ_nn : ∀ r ≥ 0, 0 ≤ φ r) (hφ_anti : AntitoneOn φ (Set.Icc 0 2))
    (hgap : ∃ i : Fin N, ∃ hi : i.1 + 1 < N, interactionRadius φ < |x₀ ⟨i.1 + 1, hi⟩ - x₀ i|) :
    ¬ ∃ x_star : ℝ, ∀ k : Fin N, Tendsto (fun t ↦ x t k) atTop (𝓝 x_star) := by
  classical
  obtain ⟨i₀, hi₀, hgap_lt⟩ := hgap; let j₀ : Fin N := ⟨i₀.1 + 1, hi₀⟩
  have hgap_pos : interactionRadius φ < x₀ j₀ - x₀ i₀ := by
    rwa [abs_of_nonneg (sub_nonneg.mpr (hx₀_mono (Nat.le_succ i₀.1)))] at hgap_lt
  let δ : ℝ := (x₀ j₀ - x₀ i₀ - interactionRadius φ) / 2; have hδ : 0 < δ := by dsimp [δ]; linarith
  let sL := Finset.univ.filter (fun k : Fin N ↦ k ≤ i₀)
  let sR := Finset.univ.filter (fun l : Fin N ↦ j₀ ≤ l)
  have hi₀_L : i₀ ∈ sL := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
  have hj₀_R : j₀ ∈ sR := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
  let M_L : ℝ → ℝ := fun t ↦ sL.sup' ⟨i₀, hi₀_L⟩ (fun k ↦ x t k)
  let m_R : ℝ → ℝ := fun t ↦ sR.inf' ⟨j₀, hj₀_R⟩ (fun l ↦ x t l)
  let G : ℝ → ℝ := fun t ↦ max (M_L t - x₀ i₀) (x₀ j₀ - m_R t)
  have hG0 : G 0 = 0 := by
    have hML0 : M_L 0 = x₀ i₀ := le_antisymm (Finset.sup'_le ⟨i₀, hi₀_L⟩ _ fun k hk ↦ by
        rw [hsol.2.2.1]; exact hx₀_mono (Finset.mem_filter.mp hk).2)
      (by dsimp only [M_L]; rw [← hsol.2.2.1]; exact Finset.le_sup' (f := fun k ↦ x 0 k) hi₀_L)
    have hmR0 : m_R 0 = x₀ j₀ := le_antisymm
      (by dsimp only [m_R]; rw [← hsol.2.2.1]; exact Finset.inf'_le (f := fun l ↦ x 0 l) hj₀_R)
      (Finset.le_inf' ⟨j₀, hj₀_R⟩ _ fun l hl ↦ by
        rw [hsol.2.2.1]; exact hx₀_mono (Finset.mem_filter.mp hl).2)
    simp [G, hML0, hmR0]
  have hmR_eq : (fun t ↦ x₀ j₀ - m_R t) = fun t ↦ sR.sup' ⟨j₀, hj₀_R⟩ (fun l ↦ x₀ j₀ - x t l) :=
    funext fun t ↦ le_antisymm (by
        change x₀ j₀ - sR.inf' ⟨j₀, hj₀_R⟩ (fun l ↦ x t l) ≤ _
        rw [sub_le_comm, Finset.le_inf'_iff ⟨j₀, hj₀_R⟩]
        intro l hl; rw [sub_le_comm]; exact Finset.le_sup' (f := fun r ↦ x₀ j₀ - x t r) hl)
      (Finset.sup'_le ⟨j₀, hj₀_R⟩ _ fun l hl ↦
        sub_le_sub_left (Finset.inf'_le (f := fun r ↦ x t r) hl) _)
  have hML_c : ContinuousOn (fun t ↦ M_L t - x₀ i₀) (Set.Ici 0) :=
    (continuousOn_finset_sup' ⟨i₀, hi₀_L⟩ fun k _ t ht ↦
      (hsol.2.2.2.2.1 t ht k).continuousWithinAt).sub continuousOn_const
  have hmR_c : ContinuousOn (fun t ↦ x₀ j₀ - m_R t) (Set.Ici 0) := by
    rw [hmR_eq]; exact continuousOn_finset_sup' ⟨j₀, hj₀_R⟩ fun l _ t ht ↦
      ((hsol.2.2.2.2.1 t ht l).const_sub (x₀ j₀)).continuousWithinAt
  have hG_c : ContinuousOn G (Set.Ici 0) := continuous_max.comp_continuousOn (hML_c.prodMk hmR_c)
  have hG_nonpos : ∀ t ≥ 0, G t ≤ 0 := by
    by_contra! hpos; obtain ⟨t₀, ht₀, hGt₀⟩ := hpos
    let c : ℝ := min (G t₀ / 2) (δ / 2); have hc_pos : 0 < c := lt_min (half_pos hGt₀) (half_pos hδ)
    let S_set : Set ℝ := {t ∈ Set.Icc 0 t₀ | c ≤ G t}; let tStar : ℝ := sInf S_set
    have htStar_mem : tStar ∈ S_set :=
      ((hG_c.mono Set.Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc
        isClosed_Ici).csInf_mem ⟨t₀, ⟨ht₀, le_rfl⟩,
          (min_le_left _ _).trans_lt (half_lt_self hGt₀) |>.le⟩ ⟨0, fun _ h ↦ h.1.1⟩
    have htStar_pos : 0 < tStar :=
      lt_of_le_of_ne htStar_mem.1.1 fun h0 ↦ by linarith [h0 ▸ htStar_mem.2, hG0]
    have hG_le_c : ∀ t ∈ Set.Icc 0 tStar, G t ≤ c := fun t ht ↦ by
      rcases ht.2.eq_or_lt with rfl | hlt
      · refine le_of_tendsto ((hG_c tStar htStar_mem.1.1).mono_left <| nhdsWithin_le_iff.mpr <|
            mem_of_superset (Ioo_mem_nhdsLT htStar_pos) fun s hs ↦ hs.1.le) ?_
        filter_upwards [Ioo_mem_nhdsLT htStar_pos] with s hs; by_contra! hgt
        exact not_le_of_gt hs.2 (csInf_le ⟨0, fun _ h ↦ h.1.1⟩
          ⟨⟨hs.1.le, hs.2.le.trans htStar_mem.1.2⟩, hgt.le⟩)
      · by_contra! hgt; exact not_le_of_gt hlt (csInf_le ⟨0, fun _ h ↦ h.1.1⟩
          ⟨⟨ht.1, hlt.le.trans htStar_mem.1.2⟩, hgt.le⟩)
    have hG_anti : AntitoneOn G (Set.Icc 0 tStar) := by
      refine Real.antitoneOn_of_lowerRightDini_nonpos_off_countable (convex_Icc 0 tStar)
        (hG_c.mono (fun _ h ↦ h.1)) (Set.countable_singleton tStar) fun t ⟨htIcc, _⟩ ↦ ?_
      have ht_ge : 0 ≤ t := htIcc.1
      have hGt_δ : G t < δ :=
        (hG_le_c t htIcc).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ))
      have hx_mem := opinion_mem_Icc_of_init hsol hw hφ_nn hd hx₀_mem t ht_ge
      have hzero_cross : ∀ k ∈ sL, ∀ l ∈ sR, φ |x t l - x t k| = 0 := fun k hk l hl ↦ by
        have hM_lt : M_L t - x₀ i₀ < δ := (le_max_left _ _).trans_lt hGt_δ
        have hm_lt : x₀ j₀ - m_R t < δ := (le_max_right _ _).trans_lt hGt_δ
        have hkL := Finset.le_sup' (f := fun m ↦ x t m) hk
        have hlR := Finset.inf'_le (f := fun m ↦ x t m) hl
        exact φ_eq_zero_of_interactionRadius_lt (fun r hr ↦ hφ_nn r hr.1) hφ_anti
          ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [(hx_mem l).1, (hx_mem k).2],
            by linarith [(hx_mem l).2, (hx_mem k).1]⟩⟩
          ((by dsimp [δ, M_L, m_R] at hM_lt hm_lt; linarith :
            interactionRadius φ < x t l - x t k).trans_le (le_abs_self _))
      have hsplit : ∀ m : Fin N, m ∈ sL ∨ m ∈ sR := fun m ↦ by
        rcases le_or_gt m i₀ with hle | hgt <;>
          [exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩);
           exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)]
      have hML_dini : Real.upperRightDini (fun s ↦ M_L s - x₀ i₀) t ≤ 0 := by
        have hML_eq : (fun s ↦ M_L s - x₀ i₀) =
            fun s ↦ sL.sup' ⟨i₀, hi₀_L⟩ (fun k ↦ x s k - x₀ i₀) :=
          funext fun s ↦ le_antisymm (sub_le_iff_le_add.mpr (Finset.sup'_le ⟨i₀, hi₀_L⟩ _
              fun k hk ↦ by linarith [Finset.le_sup' (f := fun r ↦ x s r - x₀ i₀) hk]))
            (Finset.sup'_le ⟨i₀, hi₀_L⟩ _ fun k hk ↦
              sub_le_sub_right (Finset.le_sup' (f := fun r ↦ x s r) hk) (x₀ i₀))
        rw [hML_eq]
        refine Real.upperRightDini_finset_sup'_le ⟨i₀, hi₀_L⟩ (fun k _ ↦ ((hsol.2.2.2.2.1 t
          ht_ge k).sub_const _).mono (Set.Ici_subset_Ici.mpr ht_ge) |>.continuousWithinAt)
          fun k hk _ ↦ ?_
        rw [Real.upperRightDini_eq_of_hasDerivWithinAt (((hsol.2.2.2.2.1 t ht_ge k).sub_const
          (x₀ i₀)).mono (Set.Ici_subset_Ici.mpr ht_ge)), EReal.coe_nonpos]
        refine mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (hd t ht_ge k).le)
          (Finset.sum_nonpos fun m _ ↦ ?_)
        rcases hsplit m with hmL | hmR
        · have hle : x t m ≤ x t k := by linarith [Finset.le_sup' (f := fun r ↦ x t r - x₀ i₀) hmL]
          rcases eq_or_ne k m with rfl | hkm; · simp
          exact mul_nonpos_of_nonneg_of_nonpos
            (mul_nonneg (hw t ht_ge k m hkm) (hφ_nn _ (abs_nonneg _))) (sub_nonpos.mpr hle)
        · rw [hzero_cross k hk m hmR, mul_zero, zero_mul]
      have hmR_dini : Real.upperRightDini (fun s ↦ x₀ j₀ - m_R s) t ≤ 0 := by
        rw [hmR_eq]
        refine Real.upperRightDini_finset_sup'_le ⟨j₀, hj₀_R⟩ (fun l _ ↦ ((hsol.2.2.2.2.1 t
          ht_ge l).const_sub _).mono (Set.Ici_subset_Ici.mpr ht_ge) |>.continuousWithinAt)
          fun l hl _ ↦ ?_
        rw [Real.upperRightDini_eq_of_hasDerivWithinAt (((hsol.2.2.2.2.1 t ht_ge l).const_sub
          (x₀ j₀)).mono (Set.Ici_subset_Ici.mpr ht_ge)), EReal.coe_nonpos, neg_nonpos]
        refine mul_nonneg (inv_nonneg.mpr (hd t ht_ge l).le) (Finset.sum_nonneg fun m _ ↦ ?_)
        rcases hsplit m with hmL | hmR
        · rw [abs_sub_comm, hzero_cross m hmL l hl, mul_zero, zero_mul]
        · have hle : x t l ≤ x t m := by linarith [Finset.le_sup' (f := fun r ↦ x₀ j₀ - x t r) hmR]
          rcases eq_or_ne l m with rfl | hlm; · simp
          exact mul_nonneg (mul_nonneg (hw t ht_ge l m hlm) (hφ_nn _ (abs_nonneg _)))
            (sub_nonneg.mpr hle)
      let Fb : Bool → ℝ → ℝ := fun b s ↦ cond b (M_L s - x₀ i₀) (x₀ j₀ - m_R s)
      have hF_eq : G = fun s ↦ Finset.univ.sup' Finset.univ_nonempty (fun b ↦ Fb b s) :=
        funext fun s ↦ le_antisymm (max_le (Finset.le_sup' (f := fun b ↦ Fb b s)
          (Finset.mem_univ true)) (Finset.le_sup' (f := fun b ↦ Fb b s) (Finset.mem_univ false)))
          (Finset.sup'_le _ _ fun b _ ↦ by cases b <;> simp [Fb, G])
      refine (Real.lowerRightDini_le_upperRightDini G t).trans ?_; rw [hF_eq]
      exact Real.upperRightDini_finset_sup'_le Finset.univ_nonempty (fun b _ ↦ by
          cases b <;> [exact (hmR_c t ht_ge).mono (Set.Ici_subset_Ici.mpr ht_ge);
            exact (hML_c t ht_ge).mono (Set.Ici_subset_Ici.mpr ht_ge)])
        fun b _ _ ↦ by cases b <;> [exact hmR_dini; exact hML_dini]
    linarith [hG_anti ⟨le_rfl, htStar_pos.le⟩ ⟨htStar_pos.le, le_rfl⟩ htStar_pos.le,
      htStar_mem.2, hG0]
  rintro ⟨x_star, hx_star⟩
  have hsep : ∀ t ≥ 0, x₀ j₀ - x₀ i₀ ≤ x t j₀ - x t i₀ := fun t ht ↦ by
    have h1 : M_L t ≤ x₀ i₀ := by
      linarith [hG_nonpos t ht, le_max_left (M_L t - x₀ i₀) (x₀ j₀ - m_R t)]
    have h2 : x₀ j₀ ≤ m_R t := by
      linarith [hG_nonpos t ht, le_max_right (M_L t - x₀ i₀) (x₀ j₀ - m_R t)]
    linarith [Finset.le_sup' (f := fun k ↦ x t k) hi₀_L, Finset.inf'_le (f := fun l ↦ x t l) hj₀_R]
  have htend_diff : Tendsto (fun t ↦ x t j₀ - x t i₀) atTop (𝓝 0) := by
    simpa only [sub_self] using (hx_star j₀).sub (hx_star i₀)
  have hle0 : x₀ j₀ - x₀ i₀ ≤ 0 := ge_of_tendsto htend_diff (eventually_atTop.mpr ⟨0, hsep⟩)
  linarith [interactionRadius_nonneg φ]

private noncomputable def cutoffKernel (R r : ℝ) : ℝ := max 0 (1 - r / R)
private lemma cutoffKernel_nonneg (R r : ℝ) : 0 ≤ cutoffKernel R r := le_max_left _ _
private lemma cutoffKernel_antitoneOn {R : ℝ} (hR : 0 < R) :
    AntitoneOn (cutoffKernel R) (Set.Ici 0) := fun _ _ _ _ hab ↦
  max_le_max_left _ (sub_le_sub_left (div_le_div_of_nonneg_right hab hR.le) _)

private lemma interactionRadius_cutoffKernel {R : ℝ} (hR0 : 0 < R) (hR2 : R ≤ 2) :
    interactionRadius (cutoffKernel R) = R := by
  classical
  have hmem : R ∈ interactionRootSet (cutoffKernel R) :=
    ⟨⟨hR0.le, hR2⟩, by simp [cutoffKernel, hR0.ne']⟩
  have hne : (interactionRootSet (cutoffKernel R)).Nonempty := ⟨R, hmem⟩
  rw [interactionRadius_def]; split_ifs
  refine le_antisymm (csInf_le (interactionRootSet_bddBelow _) hmem) (le_csInf hne fun r hr ↦ ?_)
  have h1 : 1 - r / R ≤ 0 := (hr.2 : max 0 (1 - r / R) = 0) ▸ le_max_right _ _
  simpa using (le_div_iff₀ hR0).mp (by linarith : (1 : ℝ) ≤ r / R)

private lemma cutoffKernel_drift_lip {R : ℝ} (hR : 0 < R) (a b : ℝ) :
    abs (cutoffKernel R |a| * a - cutoffKernel R |b| * b) ≤ 2 * |a - b| := by
  wlog hle : |a| ≤ |b|
  · rw [abs_sub_comm, abs_sub_comm a b]; exact this hR b a (le_of_not_ge hle)
  have hsub : 1 - |b| / R ≤ 1 - |a| / R :=
    sub_le_sub_left (div_le_div_of_nonneg_right hle hR.le) 1
  have hφ_lip : abs (cutoffKernel R |a| - cutoffKernel R |b|) ≤ |a - b| / R := by
    dsimp only [cutoffKernel]; rw [abs_of_nonneg (sub_nonneg.mpr (max_le_max_left 0 hsub))]
    have hmax : max 0 (1 - |a| / R) - max 0 (1 - |b| / R) ≤ (1 - |a| / R) - (1 - |b| / R) := by
      rcases le_total 0 (1 - |a| / R) with ha | ha <;>
        rcases le_total 0 (1 - |b| / R) with hb | hb <;>
        simp only [max_eq_left, max_eq_right, *] <;> linarith
    refine hmax.trans (by
      rw [show 1 - |a| / R - (1 - |b| / R) = (|b| - |a|) / R by ring]
      exact div_le_div_of_nonneg_right ((abs_sub_abs_le_abs_sub b a).trans_eq (abs_sub_comm b a))
        hR.le)
  rcases le_or_gt R |a| with hRa | haR
  · simp [show cutoffKernel R |a| = 0 from max_eq_left (sub_nonpos.mpr ((one_le_div hR).mpr hRa)),
      show cutoffKernel R |b| = 0 from
        max_eq_left (sub_nonpos.mpr ((one_le_div hR).mpr (hRa.trans hle)))]
  · have hbd_b : abs (cutoffKernel R |b|) ≤ 1 := abs_le.mpr
      ⟨(cutoffKernel_nonneg R |b|).trans' (by norm_num),
       max_le zero_le_one (sub_le_self _ (div_nonneg (abs_nonneg b) hR.le))⟩
    have htri : abs (cutoffKernel R |a| * a - cutoffKernel R |b| * b) ≤
        abs (cutoffKernel R |a| - cutoffKernel R |b|) * |a| +
          abs (cutoffKernel R |b|) * |a - b| := by
      rw [show cutoffKernel R |a| * a - cutoffKernel R |b| * b =
        (cutoffKernel R |a| - cutoffKernel R |b|) * a + cutoffKernel R |b| * (a - b) by ring]
      simpa only [abs_mul] using
        abs_add_le ((cutoffKernel R |a| - cutoffKernel R |b|) * a) (cutoffKernel R |b| * (a - b))
    have hstep := htri.trans (add_le_add (mul_le_mul hφ_lip haR.le (abs_nonneg a) (by positivity))
      (mul_le_mul_of_nonneg_right hbd_b (abs_nonneg _)))
    calc abs (cutoffKernel R |a| * a - cutoffKernel R |b| * b)
      _ ≤ (|a - b| / R) * R + 1 * |a - b| := hstep
      _ = 2 * |a - b| := by field_simp [hR.ne']; ring

private noncomputable def netConstDrift (N : ℕ) (D R : ℝ) (_ : ℝ) (x : Fin N → ℝ) (i : Fin N) :
    ℝ := D⁻¹ * ∑ j : Fin N, cutoffKernel R |x j - x i| * (x j - x i)
private lemma netConstDrift_lip {N : ℕ} {D R : ℝ} (hD : 0 < D) (hR : 0 < R) :
    ∀ t ∈ Set.Ici (0 : ℝ), ∀ p q : Fin N → ℝ,
      ‖netConstDrift N D R t p - netConstDrift N D R t q‖ ≤ (4 * (N : ℝ) / D) * ‖p - q‖ :=
  fun _ _ p q ↦ (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ by
    rw [Real.norm_eq_abs, Pi.sub_apply]; dsimp only [netConstDrift]
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.mpr hD)]
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
      (inv_nonneg.mpr hD.le)).trans ?_
    have hle : ∑ j : Fin N, abs (cutoffKernel R |p j - p i| * (p j - p i) -
        cutoffKernel R |q j - q i| * (q j - q i)) ≤ ∑ _ : Fin N, 2 * (‖p - q‖ + ‖p - q‖) :=
      Finset.sum_le_sum fun j _ ↦ by
        have hj : |p j - q j| ≤ ‖p - q‖ := by
          simpa [Real.norm_eq_abs] using norm_le_pi_norm (p - q) j
        have hi : |p i - q i| ≤ ‖p - q‖ := by
          simpa [Real.norm_eq_abs] using norm_le_pi_norm (p - q) i
        have htri : |(p j - p i) - (q j - q i)| ≤ |p j - q j| + |p i - q i| := by
          rw [show (p j - p i) - (q j - q i) = (p j - q j) - (p i - q i) by ring]; exact abs_sub _ _
        exact (cutoffKernel_drift_lip hR _ _).trans
          (mul_le_mul_of_nonneg_left (htri.trans (add_le_add hj hi)) zero_le_two)
    calc D⁻¹ * ∑ j : Fin N, _ ≤ D⁻¹ * ∑ _ : Fin N, 2 * (‖p - q‖ + ‖p - q‖) :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hD.le)
      _ = (4 * (N : ℝ) / D) * ‖p - q‖ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private lemma existsUnique_network_const_weights {N : ℕ} {D R : ℝ}
    (hD : 0 < D) (hR : 0 < R) (x₀ : Fin N → ℝ) : ∃ x : ℝ → Fin N → ℝ,
      IsNetworkControlSol N 1 (fun _ _ ↦ D) (cutoffKernel R) (fun _ _ _ ↦ 1) x₀ (fun _ _ ↦ 1)
        x (fun _ _ _ ↦ 1) ∧ ∀ z : ℝ → Fin N → ℝ, IsNetworkControlSol N 1 (fun _ _ ↦ D)
        (cutoffKernel R) (fun _ _ _ ↦ 1) x₀ (fun _ _ ↦ 1) z (fun _ _ _ ↦ 1) →
        ∀ t ≥ 0, z t = x t := by
  have hF_c : ∀ r : Fin N → ℝ, ContinuousOn (fun t ↦ netConstDrift N D R t r) (Set.Ici 0) :=
    fun r ↦ by change ContinuousOn (fun _ ↦ netConstDrift N D R 0 r) (Set.Ici 0)
               exact continuousOn_const
  obtain ⟨x, hx_ode, hx_uniq⟩ := ODE.existsUnique_isGlobalODESolutionIci
    (L := fun _ ↦ 4 * (N : ℝ) / D) continuousOn_const hF_c (netConstDrift_lip hD hR) x₀
  have hmk : ∀ z : ℝ → Fin N → ℝ,
      IsNetworkControlSol N 1 (fun _ _ ↦ D) (cutoffKernel R) (fun _ _ _ ↦ 1) x₀ (fun _ _ ↦ 1)
        z (fun _ _ _ ↦ 1) ↔ ODE.IsGlobalODESolutionIci (netConstDrift N D R) x₀ z := fun z ↦ by
    rw [isNetworkControlSol_iff, ODE.isGlobalODESolutionIci_iff]
    refine ⟨fun ⟨hc, _, h0, _, hd, _⟩ ↦ ⟨hc, h0, fun t ht ↦ hasDerivWithinAt_pi.mpr fun i ↦ by
        simpa only [netConstDrift, one_mul] using hd t ht i⟩,
      fun ⟨hc, h0, hd⟩ ↦ ⟨hc, continuousOn_const, h0, rfl, fun t ht i ↦ by
        simpa only [netConstDrift, one_mul] using hasDerivWithinAt_pi.mp (hd t ht) i,
        fun t _ i j _ ↦ (hasDerivWithinAt_const t (Set.Ici 0) (1 : ℝ)).congr_deriv
          (by simp [netControlSpeed, netControlDir_def]; ring)⟩⟩
  exact ⟨x, (hmk x).mpr hx_ode, fun z hz t ht ↦ hx_uniq z ((hmk z).mp hz) ht⟩

/-- **Unordered initial-opinions counterexample** (showing necessity of `Monotone x₀` in
`Papers.arxiv_2601_07619.prop_gaps_cannot_close`): for `N = 3`, unordered initial opinions
`x₀ = ![-1, 1, 0]`, `φ r = max 0 (1 - r / (3 / 2))` (`r^* = 3 / 2 < |x₀ 1 - x₀ 0| = 2`), `w ≡ 1`,
`d ≡ 3`, the unique global solution satisfies `x t 1 = -x t 0`, `x t 2 = 0`, and converges
exponentially to consensus at `0`. -/
theorem gaps_cannot_be_closed_unordered_counterexample :
    let φ : ℝ → ℝ := fun r ↦ max 0 (1 - r / (3 / 2))
    let x₀ : Fin 3 → ℝ := ![-1, 1, 0]
    ∃ x : ℝ → Fin 3 → ℝ, IsNetworkControlSol 3 1 (fun _ _ ↦ 3) φ (fun _ _ _ ↦ 1) x₀
        (fun _ _ ↦ 1) x (fun _ _ _ ↦ 1) ∧ (∀ i : Fin 3, x₀ i ∈ Set.Icc (-1) 1) ∧
      (∀ r ≥ 0, 0 ≤ φ r) ∧ AntitoneOn φ (Set.Icc 0 2) ∧ interactionRadius φ < |x₀ 1 - x₀ 0| ∧
      ¬ Monotone x₀ ∧ ∀ k : Fin 3, Tendsto (fun t ↦ x t k) atTop (𝓝 0) := by
  intro φ x₀; have hφ_eq : φ = cutoffKernel (3 / 2) := rfl
  obtain ⟨x, hx_sol, hx_uniq⟩ := existsUnique_network_const_weights
    (by norm_num : (0 : ℝ) < 3) (by norm_num : (0 : ℝ) < 3 / 2) x₀
  have hx₀_mem : ∀ i : Fin 3, x₀ i ∈ Set.Icc (-1) 1 := fun i ↦ by fin_cases i <;> norm_num [x₀]
  let z : ℝ → Fin 3 → ℝ := fun t ↦ ![-x t 1, -x t 0, -x t 2]
  have hz_sol : IsNetworkControlSol 3 1 (fun _ _ ↦ 3) (cutoffKernel (3 / 2)) (fun _ _ _ ↦ 1)
      x₀ (fun _ _ ↦ 1) z (fun _ _ _ ↦ 1) := by
    refine ⟨continuousOn_pi.mpr fun i ↦ ?_, continuousOn_const, ?_, rfl, fun t ht i ↦ ?_,
      fun t _ i j _ ↦ (hasDerivWithinAt_const t (Set.Ici 0) (1 : ℝ)).congr_deriv
        (by simp [netControlSpeed, netControlDir_def]; ring)⟩
    · fin_cases i <;> exact ((continuous_apply _).comp_continuousOn hx_sol.1).neg
    · ext i; fin_cases i <;> simp [z, hx_sol.2.2.1, x₀]
    · have habs : ∀ a b : ℝ, |-a + b| = |a - b| := fun a b ↦ by
        rw [show -a + b = -(a - b) by ring, abs_neg]
      fin_cases i <;> [refine (hx_sol.2.2.2.2.1 t ht 1).neg.congr_deriv ?_;
        refine (hx_sol.2.2.2.2.1 t ht 0).neg.congr_deriv ?_;
        refine (hx_sol.2.2.2.2.1 t ht 2).neg.congr_deriv ?_] <;>
        simp [z, Fin.sum_univ_three, habs, abs_sub_comm] <;> ring
  have hx1 : ∀ t ≥ 0, x t 1 = -x t 0 := fun t ht ↦ by
    have := congrFun (hx_uniq z hz_sol t ht) 0; simp [z] at this; linarith
  have hx2 : ∀ t ≥ 0, x t 2 = 0 := fun t ht ↦ by
    have := congrFun (hx_uniq z hz_sol t ht) 2; simp [z] at this; linarith
  let y : ℝ → ℝ := fun t ↦ -x t 0
  have hy_mem : ∀ t ≥ 0, y t ∈ Set.Icc (0 : ℝ) 1 := by
    have hx_m := opinion_mem_Icc_of_init hx_sol (fun _ _ _ _ _ ↦ zero_le_one)
      (fun r _ ↦ cutoffKernel_nonneg _ r) (fun _ _ _ ↦ by norm_num) hx₀_mem
    have hx0_le : ∀ t ≥ 0, x t 0 ≤ 0 := max_zero_le_of_deriv_nonpos
      (fun t ht ↦ hx_sol.2.2.2.2.1 t ht 0) (fun t ht _ ↦ by
        rw [Fin.sum_univ_three, hx1 t ht, hx2 t ht]
        refine mul_nonpos_of_nonneg_of_nonpos (by norm_num) ?_
        simp only [sub_self, mul_zero, zero_add, one_mul]
        exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (cutoffKernel_nonneg _ _) (by linarith))
          (mul_nonpos_of_nonneg_of_nonpos (cutoffKernel_nonneg _ _) (by linarith)))
      (by simp [hx_sol.2.2.1, x₀])
    exact fun t ht ↦ ⟨by dsimp [y]; linarith [hx0_le t ht],
      by dsimp [y]; linarith [(hx_m t ht 0).1]⟩
  have hy_decay : ∀ t ≥ 0, y t ≤ 1 * Real.exp (-(1 / 9 : ℝ) * t) := fun t ht ↦ by
    have hbound := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (lam := 1 / 9)
      ((continuous_apply 0).comp_continuousOn hx_sol.1).neg
      (fun s hs ↦ ((hx_sol.2.2.2.2.1 s hs 0).neg.mono (Set.Ici_subset_Ici.mpr hs)))
      (fun s hs ↦ by
        have hys := hy_mem s hs; rw [Fin.sum_univ_three, hx1 s hs, hx2 s hs]
        have hφ_ge : (1 / 3 : ℝ) ≤ cutoffKernel (3 / 2) |0 - x s 0| := by
          rw [show |0 - x s 0| = y s by simp [y, abs_of_nonneg hys.1]]
          exact le_max_of_le_right (by linarith [hys.2])
        have h1_nn : 0 ≤ cutoffKernel (3 / 2) |-x s 0 - x s 0| * (-x s 0 - x s 0) :=
          mul_nonneg (cutoffKernel_nonneg _ _) (by dsimp [y] at hys; linarith [hys.1])
        change -((3 : ℝ)⁻¹ * _) ≤ -(1 / 9 : ℝ) * y s
        have h_eq : 0 - x s 0 = y s := by dsimp [y]; ring
        simp only [sub_self, mul_zero, zero_add, one_mul]; nlinarith [h_eq, hys.1]) ht
    have hy0 : y 0 = 1 := by simp [y, hx_sol.2.2.1, x₀]
    simpa [y, hy0] using hbound
  have hexp0 : Tendsto (fun t : ℝ ↦ 1 * Real.exp (-(1 / 9 : ℝ) * t)) atTop (𝓝 0) := by
    simpa [neg_mul] using (tendsto_const_nhds (x := (1 : ℝ))).mul
      ((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).comp
        (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 9)))
  have hy_lim : Tendsto y atTop (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hexp0 (eventually_atTop.mpr ⟨0, fun t ht ↦ (hy_mem t ht).1⟩)
    (eventually_atTop.mpr ⟨0, hy_decay⟩)
  refine ⟨x, hφ_eq ▸ hx_sol, hx₀_mem, fun r _ ↦ hφ_eq ▸ cutoffKernel_nonneg _ r,
    hφ_eq ▸ (cutoffKernel_antitoneOn (by norm_num)).mono Set.Icc_subset_Ici_self,
    by rw [hφ_eq, interactionRadius_cutoffKernel (by norm_num) (by norm_num)]; norm_num [x₀],
    fun h ↦ by have := h (show (1 : Fin 3) ≤ 2 by decide); norm_num [x₀] at this, fun k ↦ ?_⟩
  fin_cases k
  · simpa [y] using hy_lim.neg
  · exact hy_lim.congr' (eventually_atTop.mpr ⟨0, fun t ht ↦ (hx1 t ht).symm⟩)
  · exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨0, fun t ht ↦ (hx2 t ht).symm⟩)

/-- **Joint intended-domain positive witness for `prop_gaps_cannot_close`**: concrete `N = 3`
ordered initial configuration `x₀ = ![-1, -1/2, 1]` with `φ r = max 0 (1 - r)` (`r^* = 1 < 3/2`),
`w ≡ 1`, `d ≡ 3` verifying every hypothesis and the non-consensus conclusion of
`prop_gaps_cannot_close`. -/
theorem prop_gaps_cannot_close_witness :
    let φ : ℝ → ℝ := fun r ↦ max 0 (1 - r)
    let x₀ : Fin 3 → ℝ := ![-1, -1 / 2, 1]
    ∃ x : ℝ → Fin 3 → ℝ, IsNetworkControlSol 3 1 (fun _ _ ↦ 3) φ (fun _ _ _ ↦ 1) x₀
        (fun _ _ ↦ 1) x (fun _ _ _ ↦ 1) ∧ Monotone x₀ ∧ (∀ i : Fin 3, x₀ i ∈ Set.Icc (-1) 1) ∧
      (∀ r ≥ 0, 0 ≤ φ r) ∧ AntitoneOn φ (Set.Icc 0 2) ∧ interactionRadius φ < |x₀ 2 - x₀ 1| ∧
      ¬ ∃ x_star : ℝ, ∀ k : Fin 3, Tendsto (fun t ↦ x t k) atTop (𝓝 x_star) := by
  intro φ x₀; have hφ_eq : φ = cutoffKernel 1 := by ext r; simp [φ, cutoffKernel]
  obtain ⟨x, hx_sol, -⟩ :=
    existsUnique_network_const_weights (by norm_num : (0 : ℝ) < 3) (by norm_num : (0 : ℝ) < 1) x₀
  have hm : Monotone x₀ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [x₀] <;> norm_num
  have hxm : ∀ i : Fin 3, x₀ i ∈ Set.Icc (-1) 1 := fun i ↦ by fin_cases i <;> norm_num [x₀]
  have hnn : ∀ r ≥ 0, 0 ≤ φ r := fun r _ ↦ hφ_eq ▸ cutoffKernel_nonneg _ r
  have ha : AntitoneOn φ (Set.Icc 0 2) :=
    hφ_eq ▸ (cutoffKernel_antitoneOn (by norm_num)).mono Set.Icc_subset_Ici_self
  have hg : interactionRadius φ < |x₀ 2 - x₀ 1| := by
    rw [hφ_eq, interactionRadius_cutoffKernel (by norm_num) (by norm_num)]; norm_num [x₀]
  exact ⟨x, hφ_eq ▸ hx_sol, hm, hxm, hnn, ha, hg, prop_gaps_cannot_close (hφ_eq ▸ hx_sol) hm hxm
    (fun _ _ _ _ _ ↦ zero_le_one) (fun _ _ _ ↦ by norm_num) hnn ha ⟨1, by decide, hg⟩⟩

/-- **Joint intended-domain positive witness for `prop_xd_mem_opinion_interval_iff`**: concrete
`N = 2` consensus-at-`x_d` witness with `x₀ = ![-1/2, 1/2]`, `x_d = 0`, `φ ≡ 1`, `w ≡ 1`,
`d ≡ 2`, and `x t := ![-(1 / 2) * exp (-t), (1 / 2) * exp (-t)]`. -/
theorem prop_xd_mem_opinion_interval_witness :
    let x₀ : Fin 2 → ℝ := ![-1 / 2, 1 / 2]
    let x : ℝ → Fin 2 → ℝ := fun t ↦ ![-(1 / 2 : ℝ) * Real.exp (-t), (1 / 2 : ℝ) * Real.exp (-t)]
    IsNetworkControlSol 2 1 (fun _ _ ↦ 2) (fun _ ↦ 1) (fun _ _ _ ↦ 1) x₀ (fun _ _ ↦ 1) x
      (fun _ _ _ ↦ 1) ∧ ((0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 ∧
      ∀ i : Fin 2, Tendsto (fun t ↦ x t i) atTop (𝓝 0)) ∧
      (∀ t ≥ 0, (0 : ℝ) ∈ Set.Icc (minOpinion x t) (maxOpinion x t)) := by
  intro x₀ x
  have hsol : IsNetworkControlSol 2 1 (fun _ _ ↦ 2) (fun _ ↦ 1) (fun _ _ _ ↦ 1) x₀ (fun _ _ ↦ 1)
      x (fun _ _ _ ↦ 1) := by
    refine ⟨continuousOn_pi.mpr fun i ↦ ?_, continuousOn_const, ?_, rfl, fun t _ i ↦ ?_,
      fun t _ i j _ ↦ (hasDerivWithinAt_const t (Set.Ici 0) (1 : ℝ)).congr_deriv
        (by simp [netControlSpeed, netControlDir_def]; ring)⟩
    · fin_cases i <;> exact Continuous.continuousOn
        (continuous_const.mul (Real.continuous_exp.comp continuous_neg))
    · ext i; fin_cases i <;> norm_num [x, x₀]
    · have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t :=
        ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).congr_deriv (by ring)
      fin_cases i
      · refine (hexp.const_mul (-(1 / 2 : ℝ))).hasDerivWithinAt.congr_deriv ?_
        simp [x, Fin.sum_univ_two]; ring
      · refine (hexp.const_mul (1 / 2 : ℝ)).hasDerivWithinAt.congr_deriv ?_
        simp [x, Fin.sum_univ_two]
  have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hcons : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 ∧ ∀ i : Fin 2, Tendsto (fun t ↦ x t i) atTop (𝓝 0) :=
    ⟨by norm_num, fun i ↦ by fin_cases i <;>
      [simpa [x] using (tendsto_const_nhds (x := -(1 / 2 : ℝ))).mul hexp0;
       simpa [x] using (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul hexp0]⟩
  exact ⟨hsol, hcons, (prop_xd_mem_opinion_interval_iff hsol (fun _ _ _ _ _ ↦ zero_le_one)
    (fun _ _ ↦ zero_le_one) (fun _ _ _ ↦ by norm_num)
    (fun i ↦ by fin_cases i <;> norm_num [x₀]) ⟨0, hcons.2⟩).mp hcons⟩
end NetworkControl
end Papers.arxiv_2601_07619
