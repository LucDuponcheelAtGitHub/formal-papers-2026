module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ye Feng, Jianfeng Lu, "State-space models
   through the lens of ensemble control", arXiv:2603.13587v1, https://arxiv.org/abs/2603.13587.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_13587.Defs
public import Papers.arxiv_2603_13587.RepairedAssumption
public import Papers.arxiv_2603_13587.SSMPontryagin
public import Papers.arxiv_2603_13587.SuccessiveApproximationsLimit

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Current-Value Parameterization and Linear SSM Regularity (Section 2.3)

Formalization of the current-value parameterization framework and the standard linear state-space
model (Eq. (2.6)) from Section 2.3 (Examples):

1. **Current-value parameterization (`main.tex:358-363`)**: `currentValParam`, joint continuity,
   `C^2` control derivatives and bounds, Arzelà–Ascoli equicontinuity of `D_u` on compact
   `ΩSet × U`, `ω`-differentiability with uniform `∂_ω` bounds, strong joint continuity
   `(t, ω, u, h) ↦ ∂_ω[h]`, and `IsCurrentValRegular`.
2. **Standard linear SSM (`main.tex:364-368`, Eq. (2.6))**: `linearSSMProblem`,
   `linearSSMProblem_drift_eq`, `linearSSMProblem_regularity`, and counterexamples
   `linearSSMProblem_not_continuous_domega_B` and `linearSSMProblem_not_equicont_du_tilde`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2603.13587v1`, Section 2.3):
autonomous parameterization (`main.tex:358-363`) and linear SSM (Eq. (2.6), `main.tex:364-368`).

## Formalization Notes

In `main.tex:362, 368`, Assumption 2.1 is stated with `D_u`
equicontinuity over open `\tilde{\Omega}` and unqualified continuity of `\partial_\omega A,
\partial_\omega B` on `[0, T] × \tilde{\Omega} × U`. For nontrivial `linearSSMProblem`,
operator-norm continuity of `\partial_\omega B` in `t` and `D_u B` equicontinuity on open
`\tilde{\Omega}` fail (`linearSSMProblem_not_continuous_domega_B`,
`linearSSMProblem_not_equicont_du_tilde`), whereas `IsCurrentValRegular` holds.
-/

public section

namespace Papers.arxiv_2603_13587

open Filter Function MeasureTheory Set
open scoped Topology NNReal ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator

/-! ### 1. Autonomous / Current-Value Parameterization (`main.tex:358-363`) -/

section CurrentValue

/-- Current-value parameterization `F(t, ω; u) := F_val(ω(t); u)`, extended to all `t : ℝ` by
clamping `t` to `[0, T]` via `Set.projIcc 0 T hT t`. -/
noncomputable def currentValParam {T : ℝ} (hT : 0 ≤ T) {d m : ℕ} {E : Type*}
    (F_val : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → E) (t : ℝ)
    (ω : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin m)) : E :=
  F_val (ω (Set.projIcc 0 T hT t)) u

/-- Definitional formula for `currentValParam`. -/
theorem currentValParam_def {T : ℝ} (hT : 0 ≤ T) {d m : ℕ} {E : Type*}
    (F_val : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → E) (t : ℝ)
    (ω : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin m)) :
    currentValParam hT F_val t ω u = F_val (ω (Set.projIcc 0 T hT t)) u := by rfl

@[simp]
theorem currentValParam_of_mem {T : ℝ} (hT : 0 ≤ T) {d m : ℕ} {E : Type*}
    (F_val : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → E) {t : ℝ} (ht : t ∈ Icc 0 T)
    (ω : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin m)) :
    currentValParam hT F_val t ω u = F_val (ω ⟨t, ht⟩) u := by
  rw [currentValParam_def, Set.projIcc_of_mem hT ht]

/-- Continuous linear evaluation map `ω ↦ ω τ` on `C([0, T], ℝ^d)` at `τ ∈ [0, T]`. -/
noncomputable def evalCLM {T : ℝ} (τ : Icc (0 : ℝ) T) (d : ℕ) :
    C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.mkContinuous
    { toFun := fun ω ↦ ω τ, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 (fun ω ↦ by rw [one_mul]; exact ContinuousMap.norm_coe_le_norm ω τ)

@[simp]
theorem evalCLM_apply {T : ℝ} (τ : Icc (0 : ℝ) T) (d : ℕ)
    (ω : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d))) : evalCLM τ d ω = ω τ := by rfl

/-- Operator norm bound `‖evalCLM τ d‖ ≤ 1`. -/
theorem norm_evalCLM_le_one {T : ℝ} (τ : Icc (0 : ℝ) T) (d : ℕ) : ‖evalCLM τ d‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Set of point evaluations `{ω(τ) | ω ∈ S, τ ∈ [0, T]}` in `ℝ^d`. -/
def evalImage {T : ℝ} {d : ℕ} (S : Set C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d))) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {ξ | ∃ ω ∈ S, ∃ τ : Icc (0 : ℝ) T, ω τ = ξ}

/-- Definitional characterization of `evalImage`. -/
theorem mem_evalImage_iff {T : ℝ} {d : ℕ}
    {S : Set C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d))} {ξ : EuclideanSpace ℝ (Fin d)} :
    ξ ∈ evalImage S ↔ ∃ ω ∈ S, ∃ τ : Icc (0 : ℝ) T, ω τ = ξ := by rfl

/-- Compactness of `evalImage ΩSet` when `ΩSet` is compact in `C([0, T], ℝ^d)`. -/
theorem isCompact_evalImage {T : ℝ} {d : ℕ}
    {ΩSet : Set C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d))} (hΩ : IsCompact ΩSet) :
    IsCompact (evalImage ΩSet) := by
  have heq : evalImage ΩSet =
      (fun p : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)) × Icc (0 : ℝ) T ↦ p.1 p.2) ''
        (ΩSet ×ˢ univ) := by
    ext ξ; simp only [mem_evalImage_iff, mem_image, mem_prod, mem_univ, and_true, Prod.exists]
    exact ⟨fun ⟨ω, hω, τ, h⟩ ↦ ⟨ω, τ, hω, h⟩, fun ⟨ω, τ, hω, h⟩ ↦ ⟨ω, hω, τ, h⟩⟩
  rw [heq]; have : CompactSpace (Icc (0 : ℝ) T) := isCompact_iff_compactSpace.mp isCompact_Icc
  exact (hΩ.prod isCompact_univ).image continuous_eval

/-- Boundedness of `evalImage ΩTilde` when `ΩTilde` is bounded in `C([0, T], ℝ^d)`. -/
theorem isBounded_evalImage {T : ℝ} {d : ℕ}
    {ΩTilde : Set C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d))}
    (hΩ : Bornology.IsBounded ΩTilde) : Bornology.IsBounded (evalImage ΩTilde) := by
  rcases hΩ.subset_closedBall (0 : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d))) with ⟨R, hR⟩
  refine isBounded_iff_forall_norm_le.mpr ⟨max R 0, fun ξ ⟨ω, hω, τ, hξ⟩ ↦ ?_⟩; subst hξ
  have hωR : ‖ω‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hω
  exact (ContinuousMap.norm_coe_le_norm ω τ).trans (hωR.trans (le_max_left R 0))

private lemma continuous_evalProj {T : ℝ} (hT : 0 ≤ T) (d m : ℕ) :
    Continuous (fun p : ℝ × C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin m) ↦ (p.2.1 (Set.projIcc 0 T hT p.1), p.2.2)) :=
  (continuous_eval.comp ((continuous_fst.comp continuous_snd).prodMk
    ((continuous_projIcc (a := (0 : ℝ)) (b := T) (h := hT)).comp continuous_fst))).prodMk
    (continuous_snd.comp continuous_snd)

/-- Joint continuity of `(t, ω, u) ↦ currentValParam hT F_val t ω u` on `[0, T] × ΩTilde × U`
when `F_val` is jointly continuous on `evalImage ΩTilde ×ˢ U`. -/
theorem continuousOn_currentValParam {T : ℝ} (hT : 0 ≤ T) {d m : ℕ} {E : Type*}
    [TopologicalSpace E] (F_val : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → E)
    {ΩTilde : Set C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d))} {U : Set (EuclideanSpace ℝ (Fin m))}
    (hF : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) ↦
      F_val p.1 p.2) (evalImage ΩTilde ×ˢ U)) :
    ContinuousOn (fun p : ℝ × C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin m) ↦ currentValParam hT F_val p.1 p.2.1 p.2.2)
      (Icc 0 T ×ˢ ΩTilde ×ˢ U) :=
  hF.comp (continuous_evalProj hT d m).continuousOn fun ⟨t, ω, _⟩ ⟨_, hω, hu⟩ ↦
    ⟨⟨ω, hω, Set.projIcc 0 T hT t, rfl⟩, hu⟩

private lemma fderiv_comp_pair_right {E₁ E₂ F : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {G : E₁ × E₂ → F} (hG : ContDiff ℝ 2 G)
    (ξ : E₁) (u : E₂) :
    fderiv ℝ (fun v ↦ G (ξ, v)) u =
      (fderiv ℝ G (ξ, u)).comp (ContinuousLinearMap.inr ℝ E₁ E₂) :=
  ((hG.differentiable (by decide)).differentiableAt.hasFDerivAt.comp u
    (hasFDerivAt_prodMk_right ξ u)).fderiv

private lemma fderiv_comp_pair_left {E₁ E₂ F : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {G : E₁ × E₂ → F} (hG : ContDiff ℝ 1 G)
    (ξ : E₁) (u : E₂) :
    fderiv ℝ (fun ξ' ↦ G (ξ', u)) ξ =
      (fderiv ℝ G (ξ, u)).comp (ContinuousLinearMap.inl ℝ E₁ E₂) :=
  ((hG.differentiable one_ne_zero).differentiableAt.hasFDerivAt.comp ξ
    (hasFDerivAt_prodMk_left ξ u)).fderiv

private lemma continuous_fderiv_pair_right {E₁ E₂ F : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {G : E₁ × E₂ → F} (hG : ContDiff ℝ 2 G) :
    Continuous (fun p : E₁ × E₂ ↦ fderiv ℝ (fun v ↦ G (p.1, v)) p.2) := by
  have heq : (fun p : E₁ × E₂ ↦ fderiv ℝ (fun v ↦ G (p.1, v)) p.2) =
      fun p ↦ (fderiv ℝ G p).comp (ContinuousLinearMap.inr ℝ E₁ E₂) := by
    ext p; exact congrArg (fun L : _ →L[ℝ] _ ↦ L _) (fderiv_comp_pair_right hG p.1 p.2)
  rw [heq]; exact (((ContinuousLinearMap.compL ℝ E₂ (E₁ × E₂) F).flip
    (ContinuousLinearMap.inr ℝ E₁ E₂)).continuous).comp (hG.continuous_fderiv (by decide))

private lemma continuous_d2u_pair_right {E₁ E₂ F : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {G : E₁ × E₂ → F} (hG : ContDiff ℝ 2 G) :
    Continuous (fun p : E₁ × E₂ ↦ iteratedFDeriv ℝ 2 (fun v ↦ G (p.1, v)) p.2) := by
  have heq : (fun p : E₁ × E₂ ↦ iteratedFDeriv ℝ 2 (fun v ↦ G (p.1, v)) p.2) =
      fun p ↦ (iteratedFDeriv ℝ 2 G p).compContinuousLinearMap
        (fun _ ↦ ContinuousLinearMap.inr ℝ E₁ E₂) := by
    ext p; refine congrArg (fun M : ContinuousMultilinearMap ℝ _ _ ↦ M _) ?_
    have hGs : ContDiff ℝ 2 (fun q : E₁ × E₂ ↦ G (q + (p.1, 0))) :=
      hG.comp (contDiff_id.add contDiff_const)
    have hc : (fun v ↦ G (p.1, v)) = (fun q ↦ G (q + (p.1, 0))) ∘
        ContinuousLinearMap.inr ℝ E₁ E₂ := by ext v; simp
    rw [hc, ContinuousLinearMap.iteratedFDeriv_comp_right _ hGs p.2 le_rfl]
    congr 1; simpa using iteratedFDeriv_comp_add_right 2 (p.1, (0 : E₂)) (0, p.2) (f := G)
  rw [heq]; exact ((ContinuousMultilinearMap.compContinuousLinearMapL
    (fun _ : Fin 2 ↦ ContinuousLinearMap.inr ℝ E₁ E₂)).continuous).comp
    (hG.continuous_iteratedFDeriv le_rfl)

/-- Uniform norm boundedness of a continuous map evaluated along `currentValParam` over
`[0, T] × ΩTilde × U` when `ΩTilde` is bounded and `U` is compact. -/
theorem bddAbove_image_currentValParam_of_continuous {T : ℝ} (hT : 0 ≤ T) {d m : ℕ} {E F : Type*}
    [NormedAddCommGroup F] (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → E)
    (Φ : E → F) (hcont : Continuous (fun p : EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin m) ↦ Φ (H p.1 p.2)))
    {ΩTilde : Set C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : Bornology.IsBounded ΩTilde) {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsCompact U) :
    BddAbove ((fun p : ℝ × C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin m) ↦ ‖Φ (currentValParam hT H p.1 p.2.1 p.2.2)‖) ''
        (Icc 0 T ×ˢ ΩTilde ×ˢ U)) := by
  have hK : IsCompact (closure (evalImage ΩTilde) ×ˢ U) :=
    (isBounded_evalImage hΩ_bdd).isCompact_closure.prod hU
  refine (hK.image (continuous_norm.comp hcont)).bddAbove.mono ?_
  rintro _ ⟨⟨t, ω, u⟩, ⟨_, hω, hu⟩, rfl⟩
  exact ⟨(ω (Set.projIcc 0 T hT t), u),
    ⟨subset_closure ⟨ω, hω, Set.projIcc 0 T hT t, rfl⟩, hu⟩, rfl⟩

private lemma exists_modulus_of_osc {α : Type*} (distFn oscFn : α → ℝ)
    (hdist_nn : ∀ a, 0 ≤ distFn a) (hosc_nn : ∀ a, 0 ≤ oscFn a)
    (hzero : ∀ a, distFn a = 0 → oscFn a = 0) {M : ℝ} (hM : ∀ a, oscFn a ≤ M)
    (hlim : ∀ ε > 0, ∃ δ > 0, ∀ a, distFn a < δ → oscFn a < ε) :
    ∃ θ : ℝ → ℝ, IsModulusOfContinuity θ ∧ ∀ a, oscFn a ≤ θ (distFn a) := by
  let S (r : ℝ) : Set ℝ := {x | ∃ a, distFn a ≤ r ∧ x = oscFn a}
  have hS_bdd : ∀ r, BddAbove (S r) := fun r ↦ ⟨M, by rintro _ ⟨a, _, rfl⟩; exact hM a⟩
  let θ : ℝ → ℝ := fun r ↦ if r ≤ 0 then 0 else sSup (S r)
  have hθ_nn : ∀ r, 0 ≤ r → 0 ≤ θ r := fun r _ ↦ by
    by_cases hr0 : r ≤ 0
    · simp [θ, hr0]
    · simp only [θ, hr0, ↓reduceIte]
      rcases (S r).eq_empty_or_nonempty with h_e | ⟨x, a, ha, rfl⟩
      · simp [h_e]
      · exact (hosc_nn a).trans (le_csSup (hS_bdd r) ⟨a, ha, rfl⟩)
  have hθ_lim : Tendsto θ (𝓝[≥] (0 : ℝ)) (𝓝 0) := by
    rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
    obtain ⟨δ, hδ, hδ_lim⟩ := hlim (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun r hr0 hrδ ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hθ_nn r hr0)]
    by_cases hr_le : r ≤ 0
    · simp [θ, hr_le, hε]
    · simp only [θ, hr_le, ↓reduceIte]
      have hr_lt : r < δ := by simpa [Real.dist_eq, abs_of_nonneg (mem_Ici.mp hr0)] using hrδ
      rcases (S r).eq_empty_or_nonempty with h_e | h_ne
      · simp [h_e, hε]
      · refine (csSup_le h_ne ?_).trans_lt (half_lt_self hε)
        rintro _ ⟨a, ha, rfl⟩; exact (hδ_lim a (ha.trans_lt hr_lt)).le
  refine ⟨θ, isModulusOfContinuity_iff.mpr ⟨hθ_nn, hθ_lim⟩, fun a ↦ ?_⟩
  by_cases ha0 : distFn a ≤ 0
  · simp [θ, ha0, hzero a (le_antisymm ha0 (hdist_nn a))]
  · simp only [θ, ha0, ↓reduceIte]; exact le_csSup (hS_bdd (distFn a)) ⟨a, le_rfl, rfl⟩

/-- **Arzelà–Ascoli equicontinuity modulus for a compact trajectory set (`main.tex:362`)**.
If `ΩSet ⊆ C([0, T], ℝ^d)` is compact, then `IsCompact.equicontinuous` yields a modulus of
continuity `θ_ω` bounding `‖ω(t) - ω(s)‖ ≤ θ_ω(|t - s|)` uniformly over `ω ∈ ΩSet`. -/
theorem isCompact_equicontinuous_modulus {T : ℝ} (_hT : 0 ≤ T) {d : ℕ}
    {ΩSet : Set C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d))} (hΩ : IsCompact ΩSet) :
    ∃ θ_ω : ℝ → ℝ, IsModulusOfContinuity θ_ω ∧
      ∀ (t s : Icc (0 : ℝ) T) (ω : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d))),
        ω ∈ ΩSet → ‖ω t - ω s‖ ≤ θ_ω |t.1 - s.1| := by
  rcases hΩ.isBounded.subset_closedBall (0 : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)))
    with ⟨R, hR⟩
  have : CompactSpace (Icc (0 : ℝ) T) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hunif := CompactSpace.uniformEquicontinuous_of_equicontinuous hΩ.equicontinuous
  obtain ⟨θ, hθ, hmod⟩ := exists_modulus_of_osc
    (fun a : Icc (0 : ℝ) T × Icc (0 : ℝ) T × ↥ΩSet ↦ |a.1.1 - a.2.1.1|)
    (fun a ↦ ‖a.2.2.1 a.1 - a.2.2.1 a.2.1‖) (fun _ ↦ abs_nonneg _) (fun _ ↦ norm_nonneg _)
    (fun ⟨t, s, _⟩ h0 ↦ by
      obtain rfl : t = s := Subtype.ext (sub_eq_zero.mp (abs_eq_zero.mp h0)); simp)
    (fun ⟨t, s, ⟨ω, hω⟩⟩ ↦ by
      have hωR : ‖ω‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hω
      calc ‖ω t - ω s‖ ≤ ‖ω t‖ + ‖ω s‖ := norm_sub_le _ _
        _ ≤ ‖ω‖ + ‖ω‖ := add_le_add (ContinuousMap.norm_coe_le_norm ω t)
            (ContinuousMap.norm_coe_le_norm ω s)
        _ ≤ 2 * max R 0 := by linarith [le_max_left R 0])
    (fun ε hε ↦ by
      obtain ⟨δ, hδ, hδ_ball⟩ := Metric.uniformEquicontinuous_iff.mp hunif ε hε
      refine ⟨δ, hδ, fun ⟨t, s, ω⟩ hts ↦ ?_⟩
      simpa [dist_eq_norm] using hδ_ball t s (by rwa [Subtype.dist_eq, Real.dist_eq]) ω)
  exact ⟨θ, hθ, fun t s ω hω ↦ hmod (t, s, ⟨ω, hω⟩)⟩

/-- Structural regularity bundle satisfied by a coefficient map `F(t, ω; u)` over
`(ΩTilde, ΩSet, U)`: joint continuity & bound, `C²` in `u` with jointly continuous bounded
`D_u, D_u²`, `D_u` equicontinuity on compact `ΩSet × U`, `ω`-differentiability with uniform
`∂_ω` bound, strong joint continuity `(t, ω, u, h) ↦ ∂_ω[h]`, and fixed-`t` `∂_ω` continuity. -/
structure IsCurrentValRegular {T : ℝ} (_hT : 0 ≤ T) {d m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ → C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin m) → E)
    (ΩTilde ΩSet : Set C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)))
    (U : Set (EuclideanSpace ℝ (Fin m))) : Prop where
  continuous : ContinuousOn (fun p : ℝ × C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)) ×
    EuclideanSpace ℝ (Fin m) ↦ F p.1 p.2.1 p.2.2) (Icc 0 T ×ˢ ΩTilde ×ˢ U)
  bound : ∃ M : ℝ, 0 < M ∧ ∀ t ∈ Icc 0 T, ∀ ω ∈ ΩTilde, ∀ u ∈ U, ‖F t ω u‖ ≤ M
  contDiff_u : ∀ t ∈ Icc 0 T, ∀ ω ∈ ΩTilde, ContDiff ℝ 2 (fun u ↦ F t ω u)
  continuous_du : ContinuousOn (fun p : ℝ × C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)) ×
    EuclideanSpace ℝ (Fin m) ↦ fderiv ℝ (fun u ↦ F p.1 p.2.1 u) p.2.2)
    (Icc 0 T ×ˢ ΩTilde ×ˢ U)
  continuous_d2u : ContinuousOn (fun p : ℝ × C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)) ×
    EuclideanSpace ℝ (Fin m) ↦ iteratedFDeriv ℝ 2 (fun u ↦ F p.1 p.2.1 u) p.2.2)
    (Icc 0 T ×ˢ ΩTilde ×ˢ U)
  bddAbove_du : BddAbove ((fun p : ℝ × C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)) ×
    EuclideanSpace ℝ (Fin m) ↦ ‖fderiv ℝ (fun u ↦ F p.1 p.2.1 u) p.2.2‖) ''
    (Icc 0 T ×ˢ ΩTilde ×ˢ U))
  bddAbove_d2u : BddAbove ((fun p : ℝ × C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)) ×
    EuclideanSpace ℝ (Fin m) ↦ ‖iteratedFDeriv ℝ 2 (fun u ↦ F p.1 p.2.1 u) p.2.2‖) ''
    (Icc 0 T ×ˢ ΩTilde ×ˢ U))
  equicont_du : ∃ θ : ℝ → ℝ, IsModulusOfContinuity θ ∧
    ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ ω ∈ ΩSet, ∀ u ∈ U,
      ‖fderiv ℝ (fun v ↦ F t ω v) u - fderiv ℝ (fun v ↦ F s ω v) u‖ ≤ θ |t - s|
  differentiable_omega : ∀ t ∈ Icc 0 T, ∀ ω ∈ ΩTilde, ∀ u ∈ U,
    DifferentiableAt ℝ (fun ω' ↦ F t ω' u) ω
  bddAbove_domega : BddAbove ((fun p : ℝ × C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)) ×
    EuclideanSpace ℝ (Fin m) ↦ ‖fderiv ℝ (fun ω' ↦ F p.1 ω' p.2.2) p.2.1‖) ''
    (Icc 0 T ×ˢ ΩTilde ×ˢ U))
  continuous_domega_apply : Continuous (fun q : ℝ × C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)) ×
    EuclideanSpace ℝ (Fin m) × C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)) ↦
      fderiv ℝ (fun ω' ↦ F q.1 ω' q.2.2.1) q.2.1 q.2.2.2)
  continuous_domega_fixed_t : ∀ t : ℝ, Continuous (fun p :
    C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin m) ↦
      fderiv ℝ (fun ω' ↦ F t ω' p.2) p.1)

section CurrentValRegularTheorems

variable {T : ℝ} {hT : 0 ≤ T} {d m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (F_val : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → E)

/-- First-order `u`-derivative regularity and joint continuity for a `C²` `F_val`. -/
theorem continuousOn_du_currentValParam
    (hF : ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) ↦
      F_val p.1 p.2))
    (ΩTilde : Set C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)))
    (U : Set (EuclideanSpace ℝ (Fin m))) :
    ContinuousOn (fun p : ℝ × C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin m) ↦
        fderiv ℝ (fun v ↦ currentValParam hT F_val p.1 p.2.1 v) p.2.2)
      (Icc 0 T ×ˢ ΩTilde ×ˢ U) :=
  ((continuous_fderiv_pair_right hF).comp (continuous_evalProj hT d m)).continuousOn

/-- Second-order `u`-derivative regularity and joint continuity for a `C²` `F_val`. -/
theorem continuousOn_d2u_currentValParam
    (hF : ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) ↦
      F_val p.1 p.2))
    (ΩTilde : Set C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)))
    (U : Set (EuclideanSpace ℝ (Fin m))) :
    ContinuousOn (fun p : ℝ × C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin m) ↦
        iteratedFDeriv ℝ 2 (fun v ↦ currentValParam hT F_val p.1 p.2.1 v) p.2.2)
      (Icc 0 T ×ˢ ΩTilde ×ˢ U) :=
  ((continuous_d2u_pair_right hF).comp (continuous_evalProj hT d m)).continuousOn

/-- Uniform `u`-derivative bounds `BddAbove` for `D_u` and `D_u²` of a `C²` `F_val`. -/
theorem bddAbove_du_d2u_currentValParam
    (hF : ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) ↦
      F_val p.1 p.2))
    {ΩTilde : Set C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : Bornology.IsBounded ΩTilde) {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsCompact U) :
    BddAbove ((fun p : ℝ × C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin m) ↦
        ‖fderiv ℝ (fun v ↦ currentValParam hT F_val p.1 p.2.1 v) p.2.2‖) ''
        (Icc 0 T ×ˢ ΩTilde ×ˢ U)) ∧
    BddAbove ((fun p : ℝ × C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin m) ↦
        ‖iteratedFDeriv ℝ 2 (fun v ↦ currentValParam hT F_val p.1 p.2.1 v) p.2.2‖) ''
        (Icc 0 T ×ˢ ΩTilde ×ˢ U)) := by
  have hK : IsCompact (closure (evalImage ΩTilde) ×ˢ U) :=
    (isBounded_evalImage hΩ_bdd).isCompact_closure.prod hU
  refine ⟨(hK.image (continuous_norm.comp (continuous_fderiv_pair_right hF))).bddAbove.mono ?_,
      (hK.image (continuous_norm.comp (continuous_d2u_pair_right hF))).bddAbove.mono ?_⟩
  · rintro _ ⟨⟨t, ω, u⟩, ⟨_, hω, hu⟩, rfl⟩
    exact ⟨(ω (Set.projIcc 0 T hT t), u),
      ⟨subset_closure ⟨ω, hω, Set.projIcc 0 T hT t, rfl⟩, hu⟩, rfl⟩
  · rintro _ ⟨⟨t, ω, u⟩, ⟨_, hω, hu⟩, rfl⟩
    exact ⟨(ω (Set.projIcc 0 T hT t), u),
      ⟨subset_closure ⟨ω, hω, Set.projIcc 0 T hT t, rfl⟩, hu⟩, rfl⟩

/-- **Equicontinuity of `D_u` for autonomous / current-value parameterizations (`main.tex:362`)**.
If `ΩSet` and `U` are compact and `(ξ, u) ↦ fderiv ℝ (F_val ξ) u` is continuous on
`evalImage ΩSet ×ˢ U`, then `t ↦ D_u F(t, ω; u)` is equicontinuous uniformly on `ΩSet × U`. -/
theorem currentValParam_equicontinuous_du
    {ΩSet : Set C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d))} (hΩ : IsCompact ΩSet)
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsCompact U)
    (hdu : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) ↦
      fderiv ℝ (fun v ↦ F_val p.1 v) p.2) (evalImage ΩSet ×ˢ U)) :
    ∃ θ : ℝ → ℝ, IsModulusOfContinuity θ ∧
      ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ ω ∈ ΩSet, ∀ u ∈ U,
        ‖fderiv ℝ (fun v ↦ currentValParam hT F_val t ω v) u -
          fderiv ℝ (fun v ↦ currentValParam hT F_val s ω v) u‖ ≤ θ |t - s| := by
  have hK : IsCompact (evalImage ΩSet ×ˢ U) := (isCompact_evalImage hΩ).prod hU
  rcases (hK.image_of_continuousOn (continuous_norm.comp_continuousOn hdu)).bddAbove with ⟨M, hM⟩
  obtain ⟨θ_ω, hθ_ω, hω_mod⟩ := isCompact_equicontinuous_modulus hT hΩ
  let A := Icc (0 : ℝ) T × Icc (0 : ℝ) T × ↥ΩSet × ↥U
  let osc : A → ℝ := fun ⟨t, s, ω, u⟩ ↦
    ‖fderiv ℝ (fun v ↦ F_val (ω.1 t) v) u.1 - fderiv ℝ (fun v ↦ F_val (ω.1 s) v) u.1‖
  obtain ⟨θ, hθ, hmod⟩ := exists_modulus_of_osc (fun a : A ↦ |a.1.1 - a.2.1.1|) osc
    (fun _ ↦ abs_nonneg _) (fun _ ↦ norm_nonneg _)
    (fun ⟨t, s, _, _⟩ h0 ↦ by
      obtain rfl : t = s := Subtype.ext (sub_eq_zero.mp (abs_eq_zero.mp h0)); simp [osc])
    (M := max M 0 + max M 0)
    (fun ⟨t, s, ⟨ω, hω⟩, ⟨u, hu⟩⟩ ↦ by
      have h1 : ‖fderiv ℝ (fun v ↦ F_val (ω t) v) u‖ ≤ max M 0 :=
        (hM ⟨(ω t, u), ⟨⟨ω, hω, t, rfl⟩, hu⟩, rfl⟩).trans (le_max_left M 0)
      have h2 : ‖fderiv ℝ (fun v ↦ F_val (ω s) v) u‖ ≤ max M 0 :=
        (hM ⟨(ω s, u), ⟨⟨ω, hω, s, rfl⟩, hu⟩, rfl⟩).trans (le_max_left M 0)
      exact (norm_sub_le _ _).trans (add_le_add h1 h2))
    (fun ε hε ↦ by
      obtain ⟨η, hη, hη_b⟩ := Metric.uniformContinuousOn_iff.mp
        (hK.uniformContinuousOn_of_continuous hdu) ε hε
      obtain ⟨δ, hδ, hδ_b⟩ := Metric.tendsto_nhdsWithin_nhds.mp
        (isModulusOfContinuity_iff.mp hθ_ω).2 η hη
      refine ⟨δ, hδ, fun ⟨t, s, ⟨ω, hω⟩, ⟨u, hu⟩⟩ hts ↦ ?_⟩
      have hts_nn : (0 : ℝ) ≤ |t.1 - s.1| := abs_nonneg _
      have hθts : θ_ω |t.1 - s.1| < η := by
        have := hδ_b (mem_Ici.mpr hts_nn)
          (by simpa [Real.dist_eq, abs_of_nonneg hts_nn] using hts)
        rwa [Real.dist_eq, sub_zero,
          abs_of_nonneg ((isModulusOfContinuity_iff.mp hθ_ω).1 _ hts_nn)] at this
      have hd : dist (ω t, u) (ω s, u) < η := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm]
        exact (hω_mod t s ω hω).trans_lt hθts
      simpa [osc, dist_eq_norm] using hη_b (ω t, u) ⟨⟨ω, hω, t, rfl⟩, hu⟩
        (ω s, u) ⟨⟨ω, hω, s, rfl⟩, hu⟩ hd)
  refine ⟨θ, hθ, fun t ht s hs ω hω u hu ↦ ?_⟩
  have h1 : (fun v ↦ currentValParam hT F_val t ω v) = fun v ↦ F_val (ω ⟨t, ht⟩) v :=
    funext fun v ↦ currentValParam_of_mem hT F_val ht ω v
  have h2 : (fun v ↦ currentValParam hT F_val s ω v) = fun v ↦ F_val (ω ⟨s, hs⟩) v :=
    funext fun v ↦ currentValParam_of_mem hT F_val hs ω v
  rw [h1, h2]; exact hmod (⟨t, ht⟩, ⟨s, hs⟩, ⟨ω, hω⟩, ⟨u, hu⟩)

/-- Fréchet derivative of `ω' ↦ currentValParam hT F_val t ω' u` in `ω`. -/
theorem hasFDerivAt_omega_currentValParam (t : ℝ)
    (ω : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin m))
    (hdiff : DifferentiableAt ℝ (fun ξ ↦ F_val ξ u) (ω (Set.projIcc 0 T hT t))) :
    HasFDerivAt (fun ω' ↦ currentValParam hT F_val t ω' u)
      ((fderiv ℝ (fun ξ ↦ F_val ξ u) (ω (Set.projIcc 0 T hT t))).comp
        (evalCLM (Set.projIcc 0 T hT t) d)) ω := by
  have heq : (fun ω' ↦ currentValParam hT F_val t ω' u) =
      (fun ξ ↦ F_val ξ u) ∘ (evalCLM (Set.projIcc 0 T hT t) d) := funext fun _ ↦ rfl
  rw [heq]; exact hdiff.hasFDerivAt.comp ω (evalCLM (Set.projIcc 0 T hT t) d).hasFDerivAt

/-- Formula for `fderiv ℝ (fun ω' ↦ currentValParam hT F_val t ω' u) ω`. -/
theorem fderiv_omega_currentValParam (t : ℝ) (ω : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin m))
    (hdiff : DifferentiableAt ℝ (fun ξ ↦ F_val ξ u) (ω (Set.projIcc 0 T hT t))) :
    fderiv ℝ (fun ω' ↦ currentValParam hT F_val t ω' u) ω =
      (fderiv ℝ (fun ξ ↦ F_val ξ u) (ω (Set.projIcc 0 T hT t))).comp
        (evalCLM (Set.projIcc 0 T hT t) d) :=
  (hasFDerivAt_omega_currentValParam F_val t ω u hdiff).fderiv

/-- Uniform operator-norm bound for `∂_ω (currentValParam hT F_val)` over `[0, T] × ΩTilde × U`. -/
theorem bddAbove_domega_currentValParam
    (hF : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) ↦
      F_val p.1 p.2))
    {ΩTilde : Set C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : Bornology.IsBounded ΩTilde) {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsCompact U) :
    BddAbove ((fun p : ℝ × C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin m) ↦
        ‖fderiv ℝ (fun ω' ↦ currentValParam hT F_val p.1 ω' p.2.2) p.2.1‖) ''
        (Icc 0 T ×ˢ ΩTilde ×ˢ U)) := by
  let G := fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) ↦ F_val p.1 p.2
  have himg : IsCompact ((fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) ↦
      ‖fderiv ℝ G p‖) '' (closure (evalImage ΩTilde) ×ˢ U)) :=
    ((isBounded_evalImage hΩ_bdd).isCompact_closure.prod hU).image
      (continuous_norm.comp (hF.continuous_fderiv one_ne_zero))
  rcases himg.bddAbove with ⟨M, hM⟩
  refine ⟨max M 0, ?_⟩; rintro _ ⟨⟨t, ω, u⟩, ⟨_, hω, hu⟩, rfl⟩
  have hdiff_ξ : DifferentiableAt ℝ (fun ξ ↦ F_val ξ u) (ω (Set.projIcc 0 T hT t)) :=
    ((hF.differentiable one_ne_zero).comp
      (differentiable_id.prodMk (differentiable_const u))).differentiableAt
  dsimp only; rw [fderiv_omega_currentValParam F_val t ω u hdiff_ξ, fderiv_comp_pair_left hF]
  calc ‖((fderiv ℝ G (ω (Set.projIcc 0 T hT t), u)).comp (ContinuousLinearMap.inl ℝ _ _)).comp
          (evalCLM (Set.projIcc 0 T hT t) d)‖
      ≤ ‖fderiv ℝ G (ω (Set.projIcc 0 T hT t), u)‖ *
          ‖ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin m))‖ *
          ‖evalCLM (Set.projIcc 0 T hT t) d‖ :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ ‖fderiv ℝ G (ω (Set.projIcc 0 T hT t), u)‖ * 1 * 1 := by
        gcongr
        · exact ContinuousLinearMap.norm_inl_le_one ℝ _ _
        · exact norm_evalCLM_le_one _ d
    _ ≤ max M 0 := by
        rw [mul_one, mul_one]
        exact (hM ⟨(ω (Set.projIcc 0 T hT t), u),
          ⟨subset_closure ⟨ω, hω, Set.projIcc 0 T hT t, rfl⟩, hu⟩, rfl⟩).trans (le_max_left M 0)

/-- Strong joint continuity `(t, ω, u, h) ↦ (∂_ω (currentValParam hT F_val) t ω u) h` and
fixed-`t` operator-norm continuity in `(ω, u)` when `F_val` is `C¹`. -/
theorem continuous_domega_apply_currentValParam
    (hF : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) ↦
      F_val p.1 p.2)) :
    Continuous (fun q : ℝ × C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin m) × C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)) ↦
        fderiv ℝ (fun ω' ↦ currentValParam hT F_val q.1 ω' q.2.2.1) q.2.1 q.2.2.2) ∧
    ∀ t : ℝ, Continuous (fun p : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin m) ↦
        fderiv ℝ (fun ω' ↦ currentValParam hT F_val t ω' p.2) p.1) := by
  let G := fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) ↦ F_val p.1 p.2
  have hdiff_ξ : ∀ ξ u, DifferentiableAt ℝ (fun ξ' ↦ F_val ξ' u) ξ := fun ξ u ↦
    ((hF.differentiable one_ne_zero).comp
      (differentiable_id.prodMk (differentiable_const u))).differentiableAt
  have hcont_fd : Continuous (fderiv ℝ G) := hF.continuous_fderiv one_ne_zero
  have hpost_inl : Continuous (fun L : (EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin m)) →L[ℝ] E ↦
      L.comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d))
        (EuclideanSpace ℝ (Fin m)))) :=
    ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) E).flip
      (ContinuousLinearMap.inl ℝ _ _)).continuous
  constructor
  · let Q := ℝ × C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin m) × C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d))
    have heq : (fun q : Q ↦
          fderiv ℝ (fun ω' ↦ currentValParam hT F_val q.1 ω' q.2.2.1) q.2.1 q.2.2.2) =
        fun q ↦ (fderiv ℝ G (q.2.1 (Set.projIcc 0 T hT q.1), q.2.2.1)).comp
          (ContinuousLinearMap.inl ℝ _ _) (q.2.2.2 (Set.projIcc 0 T hT q.1)) := by
      ext q; rw [fderiv_omega_currentValParam F_val q.1 q.2.1 q.2.2.1 (hdiff_ξ _ _),
        ContinuousLinearMap.comp_apply, evalCLM_apply, fderiv_comp_pair_left hF]
    rw [heq]
    have hq_t : Continuous (fun q : Q ↦ q.1) := continuous_fst
    have hq_ω : Continuous (fun q : Q ↦ q.2.1) := continuous_fst.comp continuous_snd
    have hq_u : Continuous (fun q : Q ↦ q.2.2.1) :=
      continuous_fst.comp (continuous_snd.comp continuous_snd)
    have hq_h : Continuous (fun q : Q ↦ q.2.2.2) :=
      continuous_snd.comp (continuous_snd.comp continuous_snd)
    have hproj : Continuous (fun q : Q ↦ Set.projIcc 0 T hT q.1) :=
      (continuous_projIcc (a := (0 : ℝ)) (b := T) (h := hT)).comp hq_t
    have hL := hpost_inl.comp
      (hcont_fd.comp ((continuous_eval.comp (hq_ω.prodMk hproj)).prodMk hq_u))
    have hv := continuous_eval.comp (hq_h.prodMk hproj)
    exact isBoundedBilinearMap_apply.continuous.comp (hL.prodMk hv)
  · intro t
    have heq : (fun p : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin m) ↦
        fderiv ℝ (fun ω' ↦ currentValParam hT F_val t ω' p.2) p.1) =
        fun p ↦ ((fderiv ℝ G (p.1 (Set.projIcc 0 T hT t), p.2)).comp
          (ContinuousLinearMap.inl ℝ _ _)).comp (evalCLM (Set.projIcc 0 T hT t) d) := by
      ext p
      rw [fderiv_omega_currentValParam F_val t p.1 p.2 (hdiff_ξ _ _), fderiv_comp_pair_left hF]
    rw [heq]
    have hpost_ev := ((ContinuousLinearMap.compL ℝ (C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)))
      (EuclideanSpace ℝ (Fin d)) E).flip (evalCLM (Set.projIcc 0 T hT t) d)).continuous
    exact hpost_ev.comp (hpost_inl.comp (hcont_fd.comp
      (((evalCLM (Set.projIcc 0 T hT t) d).continuous.comp continuous_fst).prodMk continuous_snd)))

/-- Regularity theorem for any jointly `C²` current-value parameterization `F_val`. -/
theorem currentValParam_regularity
    (hF : ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) ↦
      F_val p.1 p.2))
    {ΩTilde ΩSet : Set C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : Bornology.IsBounded ΩTilde) (hΩ_comp : IsCompact ΩSet)
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU_comp : IsCompact U) :
    IsCurrentValRegular hT (currentValParam hT F_val) ΩTilde ΩSet U := by
  have hF1 : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) ↦
      F_val p.1 p.2) := hF.of_le (by decide)
  rcases bddAbove_image_currentValParam_of_continuous hT F_val id hF.continuous hΩ_bdd hU_comp
    with ⟨M0, hM0⟩
  obtain ⟨hdu_bdd, hd2u_bdd⟩ := bddAbove_du_d2u_currentValParam F_val hF hΩ_bdd hU_comp
  obtain ⟨hstr_j, hstr_t⟩ := continuous_domega_apply_currentValParam F_val hF1
  exact
    { continuous := continuousOn_currentValParam hT F_val hF.continuous.continuousOn
      bound := ⟨max M0 1, by positivity, fun t ht ω hω u hu ↦
        (hM0 ⟨(t, ω, u), ⟨ht, hω, hu⟩, rfl⟩).trans (le_max_left M0 1)⟩
      contDiff_u := fun _ _ _ _ ↦ hF.comp (contDiff_const.prodMk contDiff_id)
      continuous_du := continuousOn_du_currentValParam F_val hF ΩTilde U
      continuous_d2u := continuousOn_d2u_currentValParam F_val hF ΩTilde U
      bddAbove_du := hdu_bdd, bddAbove_d2u := hd2u_bdd
      equicont_du := currentValParam_equicontinuous_du F_val hΩ_comp hU_comp
        (continuous_fderiv_pair_right hF).continuousOn
      differentiable_omega := fun t _ ω _ u _ ↦
        (hF1.differentiable one_ne_zero).differentiableAt.comp ω
          ((evalCLM (Set.projIcc 0 T hT t) d).differentiableAt.prodMk (differentiableAt_const u))
      bddAbove_domega := bddAbove_domega_currentValParam F_val hF1 hΩ_bdd hU_comp
      continuous_domega_apply := hstr_j, continuous_domega_fixed_t := hstr_t }

end CurrentValRegularTheorems

end CurrentValue

/-! ### 2. Standard Linear State-Space Model (`main.tex:364-368`, Eq. (2.6)) -/

section LinearSSM

private def splitFinAddLE (a b : ℕ) : (Fin (a + b) → ℝ) ≃ₗ[ℝ] (Fin a → ℝ) × (Fin b → ℝ) where
  toFun f := (fun i ↦ f (Fin.castAdd b i), fun j ↦ f (Fin.natAdd a j))
  invFun p k := Fin.addCases p.1 p.2 k
  left_inv f := by ext k; induction k using Fin.addCases <;> simp
  right_inv p := by ext <;> simp
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

private def matrixFinProdLE (p q : ℕ) : (Fin (p * q) → ℝ) ≃ₗ[ℝ] Matrix (Fin p) (Fin q) ℝ where
  toFun f := Matrix.of fun i j ↦ f (finProdFinEquiv (i, j))
  invFun M k := M (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  left_inv f := by ext k; exact congrArg f (finProdFinEquiv.apply_symm_apply k)
  right_inv M := by ext i j; simp
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

private lemma isBoundedBilinearMap_matVec (p q : ℕ) :
    IsBoundedBilinearMap ℝ
      (fun pair : Matrix (Fin p) (Fin q) ℝ × EuclideanSpace ℝ (Fin q) ↦ matVec pair.1 pair.2) :=
  { add_left := matVec_add_left, smul_left := matVec_smul_left,
    add_right := matVec_add_right, smul_right := fun c M x ↦ matVec_smul_right M c x,
    bound := ⟨1, zero_lt_one, fun M x ↦ by simpa using norm_matVec_le M x⟩ }

/-- Continuous linear equivalence identifying `EuclideanSpace ℝ (Fin (n * n + n * d))` with
matrix pairs `(A, B) ∈ ℝ^{n × n} × ℝ^{n × d}`. -/
noncomputable def linearSSMParamEquiv (n d : ℕ) :
    EuclideanSpace ℝ (Fin (n * n + n * d)) ≃L[ℝ]
      Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin d) ℝ :=
  let le : EuclideanSpace ℝ (Fin (n * n + n * d)) ≃ₗ[ℝ]
      Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin d) ℝ :=
    (WithLp.linearEquiv 2 ℝ (Fin (n * n + n * d) → ℝ)).trans
      ((splitFinAddLE (n * n) (n * d)).trans
        ((matrixFinProdLE n n).prodCongr (matrixFinProdLE n d)))
  { toLinearEquiv := le
    continuous_toFun := le.toLinearMap.continuous_of_finiteDimensional
    continuous_invFun := le.symm.toLinearMap.continuous_of_finiteDimensional }

/-- Projection extracting the state transition matrix `A ∈ ℝ^{n × n}` from `u ∈ ℝ^{n^2 + n d}`. -/
noncomputable def linearSSMA (n d : ℕ) :
    EuclideanSpace ℝ (Fin (n * n + n * d)) →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  (ContinuousLinearMap.fst ℝ (Matrix (Fin n) (Fin n) ℝ) (Matrix (Fin n) (Fin d) ℝ)).comp
    (linearSSMParamEquiv n d).toContinuousLinearMap

/-- Projection extracting the input matrix `B ∈ ℝ^{n × d}` from `u ∈ ℝ^{n^2 + n d}`. -/
noncomputable def linearSSMB (n d : ℕ) :
    EuclideanSpace ℝ (Fin (n * n + n * d)) →L[ℝ] Matrix (Fin n) (Fin d) ℝ :=
  (ContinuousLinearMap.snd ℝ (Matrix (Fin n) (Fin n) ℝ) (Matrix (Fin n) (Fin d) ℝ)).comp
    (linearSSMParamEquiv n d).toContinuousLinearMap

/-- Packing a matrix pair `(A, B)` into a parameter vector `u ∈ ℝ^{n^2 + n d}`. -/
noncomputable def linearSSMParam {n d : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin (n * n + n * d)) := (linearSSMParamEquiv n d).symm (A, B)

@[simp] theorem linearSSMA_linearSSMParam {n d : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin d) ℝ) :
    linearSSMA n d (linearSSMParam A B) = A := by simp [linearSSMA, linearSSMParam]

@[simp] theorem linearSSMB_linearSSMParam {n d : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin d) ℝ) :
    linearSSMB n d (linearSSMParam A B) = B := by simp [linearSSMB, linearSSMParam]

@[simp] theorem linearSSMParam_eta {n d : ℕ} (u : EuclideanSpace ℝ (Fin (n * n + n * d))) :
    linearSSMParam (linearSSMA n d u) (linearSSMB n d u) = u := by
  simp [linearSSMA, linearSSMB, linearSSMParam]

/-- Standard linear state-space model (Eq. (2.6)) realized as an `SSMProblem` with
trainable matrices `(A, B) ∈ ℝ^{n×n} × ℝ^{n×d}` packed into `u`. -/
@[expose] noncomputable def linearSSMProblem {n d d' : ℕ}
    (T : ℝ) (hT : 0 < T) (α : ℝ) (hα : 0 < α) (β : ℝ) (hβ : 0 < β)
    (ΩTilde ΩSet : Set C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)))
    (hΩ_sub : ΩSet ⊆ ΩTilde) (μ : Measure ↥ΩSet) (isProb : IsProbabilityMeasure μ)
    (ΩOut : Set C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d')))
    (FTarget : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)) →
      C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d')))
    (hF_maps : MapsTo FTarget ΩTilde ΩOut)
    (x₀ : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin n))
    (hx₀_cont : ContinuousOn x₀ ΩSet)
    (U : Set (EuclideanSpace ℝ (Fin (n * n + n * d))))
    (C : Matrix (Fin d') (Fin n) ℝ) : SSMProblem n (n * n + n * d) d d' where
  T := T; hT := hT; α := α; hα := hα; β := β; hβ := hβ
  ΩTilde := ΩTilde; ΩSet := ΩSet; hΩ_sub := hΩ_sub
  μ := μ; isProb := isProb; ΩOut := ΩOut
  FTarget := FTarget; hF_maps := hF_maps; x₀ := x₀; hx₀_cont := hx₀_cont; U := U
  A _ _ u := linearSSMA n d u
  B t ω u := currentValParam hT.le (fun ξ v ↦ matVec (linearSSMB n d v) ξ) t ω u
  C := C

private lemma iteratedFDeriv_two_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) (u : E) :
    iteratedFDeriv ℝ 2 L u = 0 := by
  have h1 : iteratedFDeriv ℝ 1 (⇑L) = fun _ ↦
      (continuousMultilinearCurryFin1 ℝ E F).symm L := by
    ext v m
    have hc : ((continuousMultilinearCurryFin0 ℝ E F).symm.toContinuousLinearEquiv
        |>.toContinuousLinearMap.comp L) = (continuousMultilinearCurryFin0 ℝ E F).symm ∘ L := rfl
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, iteratedFDeriv_zero_eq_comp,
      ← hc, ContinuousLinearMap.fderiv]; simp
  rw [iteratedFDeriv_succ_eq_comp_left, h1]; simp only [Function.comp_apply, fderiv_const_apply]
  ext m; simp

private noncomputable def bumpPath {T : ℝ} (_hT : 0 < T) {d : ℕ}
    (t : ℝ) (v : EuclideanSpace ℝ (Fin d)) : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)) where
  toFun τ := max (0 : ℝ) (1 - τ.1 / t) • v
  continuous_toFun :=
    (continuous_const.max (continuous_const.sub (continuous_subtype_val.div_const t))).smul
      continuous_const

private lemma norm_bumpPath_le {T : ℝ} (hT : 0 < T) {d : ℕ}
    {t : ℝ} (ht : 0 < t) {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ ≤ 1) :
    ‖bumpPath hT t v‖ ≤ 1 := by
  rw [ContinuousMap.norm_le _ zero_le_one]; intro τ
  have hnn : 0 ≤ max (0 : ℝ) (1 - τ.1 / t) := le_max_left _ _
  have hle : max (0 : ℝ) (1 - τ.1 / t) ≤ 1 :=
    max_le zero_le_one (by linarith [div_nonneg τ.2.1 ht.le])
  rw [bumpPath, ContinuousMap.coe_mk, norm_smul, Real.norm_eq_abs, abs_of_nonneg hnn]
  exact (mul_le_mul hle hv (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

private lemma exists_pos_le_lt {T δ : ℝ} (hT : 0 < T) (hδ : 0 < δ) :
    ∃ t : ℝ, 0 < t ∧ t ≤ T ∧ t < δ := by
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (div_pos hδ (by positivity : 0 < max T 1))
  refine ⟨T / ((k : ℝ) + 1), div_pos hT (by positivity), div_le_self hT.le (by linarith), ?_⟩
  have hm : 0 < max T 1 := by positivity
  calc T / ((k : ℝ) + 1) = T * (1 / ((k : ℝ) + 1)) := by ring
    _ ≤ max T 1 * (1 / ((k : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_right (le_max_left T 1) (by positivity)
    _ < max T 1 * (δ / max T 1) := mul_lt_mul_of_pos_left hk hm
    _ = δ := mul_div_cancel₀ δ hm.ne'

section LinearSSMTheorems

variable {n d d' : ℕ} {T : ℝ} {hT : 0 < T} {α : ℝ} {hα : 0 < α} {β : ℝ} {hβ : 0 < β}
  {ΩTilde ΩSet : Set C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d))}
  {hΩ_sub : ΩSet ⊆ ΩTilde} {μ : Measure ↥ΩSet} {isProb : IsProbabilityMeasure μ}
  {ΩOut : Set C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d'))}
  {FTarget : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)) →
    C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d'))}
  {hF_maps : MapsTo FTarget ΩTilde ΩOut}
  {x₀ : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin n)}
  {hx₀_cont : ContinuousOn x₀ ΩSet} {U : Set (EuclideanSpace ℝ (Fin (n * n + n * d)))}
  {C : Matrix (Fin d') (Fin n) ℝ}

@[simp] theorem linearSSMProblem_T :
    (linearSSMProblem T hT α hα β hβ ΩTilde ΩSet hΩ_sub μ isProb ΩOut FTarget
      hF_maps x₀ hx₀_cont U C).T = T := by rfl

@[simp] theorem linearSSMProblem_A (t : ℝ) (ω : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin (n * n + n * d))) :
    (linearSSMProblem T hT α hα β hβ ΩTilde ΩSet hΩ_sub μ isProb ΩOut FTarget
      hF_maps x₀ hx₀_cont U C).A t ω u = linearSSMA n d u := by rfl

@[simp] theorem linearSSMProblem_B (t : ℝ) (ω : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin (n * n + n * d))) :
    (linearSSMProblem T hT α hα β hβ ΩTilde ΩSet hΩ_sub μ isProb ΩOut FTarget
      hF_maps x₀ hx₀_cont U C).B t ω u =
      currentValParam hT.le (fun ξ v ↦ matVec (linearSSMB n d v) ξ) t ω u := by rfl

/-- Drift equation (Eq. (2.6)) for `linearSSMProblem`:
`ssmDrift S t x u ω = A(u) x + B(u) ω(t)` for `t ∈ [0, T]`. -/
theorem linearSSMProblem_drift_eq {t : ℝ} (ht : t ∈ Icc 0 T) (x : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin (n * n + n * d)))
    (ω : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d))) :
    ssmDrift (linearSSMProblem T hT α hα β hβ ΩTilde ΩSet hΩ_sub μ isProb ΩOut FTarget
      hF_maps x₀ hx₀_cont U C) t x u ω =
      matVec (linearSSMA n d u) x + matVec (linearSSMB n d u) (ω ⟨t, ht⟩) := by
  dsimp only [linearSSMProblem]; rw [ssmDrift_apply]; dsimp only
  rw [currentValParam_of_mem hT.le _ ht]

/-- Structural regularity satisfied by `linearSSMProblem`: both `A` and `B` satisfy
`IsCurrentValRegular` (with `∂_ω A = 0` additionally operator-norm continuous). -/
theorem linearSSMProblem_regularity (hΩ_bdd : Bornology.IsBounded ΩTilde)
    (hΩ_comp : IsCompact ΩSet) (hU_comp : IsCompact U) :
    let S := linearSSMProblem T hT α hα β hβ ΩTilde ΩSet hΩ_sub μ isProb ΩOut FTarget
      hF_maps x₀ hx₀_cont U C
    IsCurrentValRegular hT.le S.A ΩTilde ΩSet U ∧
    IsCurrentValRegular hT.le S.B ΩTilde ΩSet U ∧
    ContinuousOn (fun p : ℝ × C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin (n * n + n * d)) ↦
        fderiv ℝ (fun ω' ↦ S.A p.1 ω' p.2.2) p.2.1) (Icc 0 T ×ˢ ΩTilde ×ˢ U) := by
  dsimp only [linearSSMProblem]
  let L := ((linearSSMB n d).comp (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d)) _)).prod
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d)) _)
  have hBreg := currentValParam_regularity (hT := hT.le)
    (fun ξ v ↦ matVec (linearSSMB n d v) ξ)
    (((isBoundedBilinearMap_matVec n d).contDiff (n := 2)).comp L.contDiff) hΩ_bdd hΩ_comp hU_comp
  rcases (hU_comp.image (continuous_norm.comp (linearSSMA n d).continuous)).bddAbove with
    ⟨MA0, hMA0⟩
  have hfdA : ∀ u, fderiv ℝ (fun v ↦ linearSSMA n d v) u = linearSSMA n d :=
    fun _ ↦ (linearSSMA n d).fderiv
  have hd2A : ∀ u, iteratedFDeriv ℝ 2 (fun v ↦ linearSSMA n d v) u = 0 :=
    fun u ↦ iteratedFDeriv_two_clm (linearSSMA n d) u
  have hfdAω : ∀ (ω : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)))
      (u : EuclideanSpace ℝ (Fin (n * n + n * d))),
      fderiv ℝ (fun _ : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)) ↦ linearSSMA n d u) ω = 0 :=
    fun _ _ ↦ by rw [fderiv_const_apply]
  refine ⟨{ continuous := ((linearSSMA n d).continuous.comp
              (continuous_snd.comp continuous_snd)).continuousOn
            bound := ⟨max MA0 1, by positivity, fun _ _ _ _ u hu ↦
              (hMA0 ⟨u, hu, rfl⟩).trans (le_max_left MA0 1)⟩
            contDiff_u := fun _ _ _ _ ↦ (linearSSMA n d).contDiff
            continuous_du := by simp_rw [hfdA]; exact continuousOn_const
            continuous_d2u := by simp_rw [hd2A]; exact continuousOn_const
            bddAbove_du := ⟨‖linearSSMA n d‖, by rintro _ ⟨⟨_, _, u⟩, _, rfl⟩; simp [hfdA]⟩
            bddAbove_d2u := ⟨0, by rintro _ ⟨⟨_, _, u⟩, _, rfl⟩; simp [hd2A]⟩
            equicont_du := ⟨fun _ ↦ 0,
              by simpa only [zero_mul] using isModulusOfContinuity_mul_left le_rfl,
              fun _ _ _ _ _ _ _ _ ↦ by simp [hfdA]⟩
            differentiable_omega := fun _ _ _ _ _ _ ↦ differentiableAt_const _
            bddAbove_domega := ⟨0, by rintro _ ⟨⟨_, _, u⟩, _, rfl⟩; simp [hfdAω]⟩
            continuous_domega_apply := by simp_rw [hfdAω]; exact continuous_const
            continuous_domega_fixed_t := fun _ ↦ by simp_rw [hfdAω]; exact continuous_const },
    hBreg, by simp_rw [hfdAω]; exact continuousOn_const⟩

/-- Counterexample showing that for `linearSSMProblem`, whenever `∃ u₀ ∈ U, linearSSMB n d u₀ ≠ 0`,
`(t, ω, u) ↦ ∂_ω B(t, ω; u)` fails operator-norm continuity in `t`. -/
theorem linearSSMProblem_not_continuous_domega_B
    {u₀ : EuclideanSpace ℝ (Fin (n * n + n * d))} (hu₀ : u₀ ∈ U)
    (hB_ne : linearSSMB n d u₀ ≠ 0) :
    let S := linearSSMProblem T hT α hα β hβ ΩTilde ΩSet hΩ_sub μ isProb ΩOut FTarget
      hF_maps x₀ hx₀_cont U C
    ¬ ContinuousOn (fun p : ℝ × C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin (n * n + n * d)) ↦
        fderiv ℝ (fun ω' ↦ S.B p.1 ω' p.2.2) p.2.1) (Icc 0 T ×ˢ ΩTilde ×ˢ U) := by
  dsimp only [linearSSMProblem]; intro hcont
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure μ
  have hv_ex : ∃ v : EuclideanSpace ℝ (Fin d), ‖v‖ ≤ 1 ∧ matVec (linearSSMB n d u₀) v ≠ 0 := by
    by_contra hzero; push Not at hzero; apply hB_ne; ext i j
    have hi := congrArg (fun w : EuclideanSpace ℝ (Fin n) ↦ w.ofLp i)
      (hzero (EuclideanSpace.single j (1 : ℝ)) (by simp [PiLp.norm_single]))
    rw [matVec_apply] at hi; simpa [Matrix.mulVec, dotProduct, PiLp.single_apply] using hi
  rcases hv_ex with ⟨v, hv_norm, hv_ne⟩
  let c : ℝ := ‖matVec (linearSSMB n d u₀) v‖
  obtain ⟨δ, hδ, hδ_bound⟩ := Metric.continuousWithinAt_iff.mp
    (hcont (0, ω₀.val, u₀) ⟨left_mem_Icc.mpr hT.le, hΩ_sub ω₀.prop, hu₀⟩) c
    (norm_pos_iff.mpr hv_ne)
  obtain ⟨t, ht_pos, ht_le, ht_lt⟩ := exists_pos_le_lt hT hδ
  have hclose := hδ_bound (x := (t, ω₀.val, u₀)) ⟨⟨ht_pos.le, ht_le⟩, hΩ_sub ω₀.prop, hu₀⟩ <| by
    rw [Prod.dist_eq, Prod.dist_eq, dist_self, dist_self, max_self, max_lt_iff]
    exact ⟨by simpa only [Real.dist_eq, sub_zero, abs_of_pos ht_pos] using ht_lt, hδ⟩
  let L0 := (matVecLI (linearSSMB n d u₀)).toContinuousLinearMap.comp
    (evalCLM ⟨0, left_mem_Icc.mpr hT.le⟩ d)
  let Lt := (matVecLI (linearSSMB n d u₀)).toContinuousLinearMap.comp
    (evalCLM ⟨t, ht_pos.le, ht_le⟩ d)
  have hfd : ∀ (s : ℝ) (hs : s ∈ Icc 0 T),
      fderiv ℝ (fun ω' ↦ currentValParam hT.le (fun ξ w ↦ matVec (linearSSMB n d w) ξ) s ω' u₀)
        ω₀.val = (matVecLI (linearSSMB n d u₀)).toContinuousLinearMap.comp (evalCLM ⟨s, hs⟩ d) :=
    fun s hs ↦ by
      have heq : (fun ω' ↦ currentValParam hT.le (fun ξ w ↦ matVec (linearSSMB n d w) ξ) s ω' u₀) =
          (matVecLI (linearSSMB n d u₀)).toContinuousLinearMap.comp (evalCLM ⟨s, hs⟩ d) := by
        ext ω' i; simp [currentValParam_of_mem hT.le _ hs]
      rw [heq]; exact ContinuousLinearMap.fderiv _
  change dist (fderiv ℝ _ _) (fderiv ℝ _ _) < c at hclose
  rw [hfd t ⟨ht_pos.le, ht_le⟩, hfd 0 (left_mem_Icc.mpr hT.le), dist_comm, dist_eq_norm] at hclose
  have hc_le : c ≤ ‖L0 - Lt‖ := by
    calc c = ‖(L0 - Lt) (bumpPath hT t v)‖ := by
          dsimp only [c]; congr 1
          simp [L0, Lt, matVecLI_apply, bumpPath, div_self ht_pos.ne']
      _ ≤ ‖L0 - Lt‖ * ‖bumpPath hT t v‖ := (L0 - Lt).le_opNorm _
      _ ≤ ‖L0 - Lt‖ * 1 := mul_le_mul_of_nonneg_left (norm_bumpPath_le hT ht_pos hv_norm)
          (norm_nonneg _)
      _ = ‖L0 - Lt‖ := mul_one _
  linarith

/-- Counterexample showing that for `linearSSMProblem` (`1 ≤ n`, `1 ≤ d`, open `ΩTilde`,
nonempty `U`), `D_u B` fails uniform equicontinuity on the open set `ΩTilde`. -/
theorem linearSSMProblem_not_equicont_du_tilde (hn : 1 ≤ n) (hd : 1 ≤ d)
    (hΩ_open : IsOpen ΩTilde) (hU_ne : U.Nonempty) :
    let S := linearSSMProblem T hT α hα β hβ ΩTilde ΩSet hΩ_sub μ isProb ΩOut FTarget
      hF_maps x₀ hx₀_cont U C
    ¬ ∃ θ_B : ℝ → ℝ, IsModulusOfContinuity θ_B ∧
      ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ ω ∈ ΩTilde, ∀ u ∈ U,
        ‖fderiv ℝ (fun v ↦ S.B t ω v) u - fderiv ℝ (fun v ↦ S.B s ω v) u‖ ≤ θ_B |t - s| := by
  dsimp only [linearSSMProblem]; rintro ⟨θ_B, hθ_B, hbound⟩
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure μ; obtain ⟨u₀, hu₀⟩ := hU_ne
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hΩ_open ω₀.val (hΩ_sub ω₀.prop)
  let B0 : Matrix (Fin n) (Fin d) ℝ :=
    Matrix.of fun i j ↦ if i = ⟨0, hn⟩ ∧ j = ⟨0, hd⟩ then 1 else 0
  let δu := linearSSMParam (0 : Matrix (Fin n) (Fin n) ℝ) B0
  have hδu_pos : 0 < ‖δu‖ := norm_pos_iff.mpr fun h0 ↦ by
    have hB0 : linearSSMB n d δu = 0 := by rw [h0, map_zero]
    rw [linearSSMB_linearSSMParam] at hB0
    have h00 := congrArg (fun M : Matrix (Fin n) (Fin d) ℝ ↦ M ⟨0, hn⟩ ⟨0, hd⟩) hB0
    simp [B0] at h00
  let e0d : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  let e0n : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
  have he0d_norm : ‖e0d‖ = 1 := by simp [e0d, PiLp.norm_single]
  have he0n_norm : ‖e0n‖ = 1 := by simp [e0n, PiLp.norm_single]
  have hB0_e0d : matVec B0 e0d = e0n := by
    ext i; rw [matVec_apply]
    simp only [B0, e0d, e0n, Matrix.mulVec, dotProduct, Matrix.of_apply, PiLp.single_apply]
    by_cases hi : i = ⟨0, hn⟩ <;> simp [hi]
  have hB0_norm : ‖B0‖ ≤ 1 := by
    rw [← matVecLI.norm_map]; refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    have hx : matVec B0 x = (x.ofLp ⟨0, hd⟩) • e0n := by
      ext i; rw [matVec_apply]
      simp only [B0, e0n, Matrix.mulVec, dotProduct, Matrix.of_apply, PiLp.smul_apply,
        smul_eq_mul, PiLp.single_apply]
      by_cases hi : i = ⟨0, hn⟩ <;> simp [hi]
    rw [one_mul, matVecLI_apply, hx, norm_smul, Real.norm_eq_abs, he0n_norm, mul_one]
    exact PiLp.norm_apply_le x ⟨0, hd⟩
  obtain ⟨δ₁, hδ₁_pos, hδ₁_bound⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (isModulusOfContinuity_iff.mp hθ_B).2 (r / (4 * ‖δu‖)) (by positivity)
  obtain ⟨δ₂, hδ₂_pos, hδ₂_bound⟩ := Metric.continuousAt_iff.mp
    (ω₀.val.continuous.comp (continuous_projIcc (h := hT.le))).continuousAt (r / 4) (by positivity)
  obtain ⟨t, ht_pos, ht_le, ht_lt⟩ := exists_pos_le_lt hT (lt_min hδ₁_pos hδ₂_pos)
  let ω := ω₀.val + (r / 2) • bumpPath hT t e0d
  have hω_mem : ω ∈ ΩTilde := hr_ball <| by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    linarith [mul_le_mul_of_nonneg_left (norm_bumpPath_le hT ht_pos he0d_norm.le)
      (by positivity : 0 ≤ r / 2)]
  have hω0_close : ‖ω₀.val ⟨t, ht_pos.le, ht_le⟩ - ω₀.val ⟨0, left_mem_Icc.mpr hT.le⟩‖ < r / 4 := by
    have ht_dist : dist (t : ℝ) 0 < δ₂ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]; exact ht_lt.trans_le (min_le_right _ _)
    simpa [Set.projIcc_of_mem hT.le (left_mem_Icc.mpr hT.le),
      Set.projIcc_of_mem hT.le ⟨ht_pos.le, ht_le⟩, dist_eq_norm] using hδ₂_bound ht_dist
  have hdiff_diff :
      r / 4 ≤ ‖matVec B0 (ω ⟨0, left_mem_Icc.mpr hT.le⟩ - ω ⟨t, ht_pos.le, ht_le⟩)‖ := by
    have hvec : ω ⟨0, left_mem_Icc.mpr hT.le⟩ - ω ⟨t, ht_pos.le, ht_le⟩ =
        (r / 2) • e0d - (ω₀.val ⟨t, ht_pos.le, ht_le⟩ - ω₀.val ⟨0, left_mem_Icc.mpr hT.le⟩) := by
      simp only [ω, ContinuousMap.add_apply, ContinuousMap.smul_apply, bumpPath,
        ContinuousMap.coe_mk, zero_div, sub_zero, max_eq_right zero_le_one, one_smul,
        div_self ht_pos.ne', sub_self, max_eq_left le_rfl, zero_smul, smul_zero, add_zero]
      abel
    rw [hvec, matVec_sub_right, matVec_smul_right, hB0_e0d]
    have hnorm1 : ‖(r / 2) • e0n‖ = r / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), he0n_norm, mul_one]
    have hnorm2 : ‖matVec B0 (ω₀.val ⟨t, ht_pos.le, ht_le⟩ -
        ω₀.val ⟨0, left_mem_Icc.mpr hT.le⟩)‖ ≤ r / 4 :=
      (norm_matVec_le _ _).trans
        ((mul_le_mul hB0_norm hω0_close.le (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    linarith [norm_sub_norm_le ((r / 2) • e0n)
      (matVec B0 (ω₀.val ⟨t, ht_pos.le, ht_le⟩ - ω₀.val ⟨0, left_mem_Icc.mpr hT.le⟩))]
  let mkL : EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin (n * n + n * d)) →L[ℝ] EuclideanSpace ℝ (Fin n)) := fun ξ ↦
    LinearMap.toContinuousLinearMap
      { toFun := fun w ↦ matVec (linearSSMB n d w) ξ
        map_add' := fun _ _ ↦ by simp [map_add, matVec_add_left]
        map_smul' := fun _ _ ↦ by simp [map_smul, matVec_smul_left] }
  have hfd_eq : ∀ s (hs : s ∈ Icc 0 T), fderiv ℝ (fun v ↦ currentValParam hT.le
      (fun ξ w ↦ matVec (linearSSMB n d w) ξ) s ω v) u₀ = mkL (ω ⟨s, hs⟩) := fun s hs ↦ by
    have heq : (fun v ↦ currentValParam hT.le (fun ξ w ↦ matVec (linearSSMB n d w) ξ) s ω v) =
        mkL (ω ⟨s, hs⟩) := by ext v i; simp [currentValParam_of_mem hT.le _ hs]; rfl
    rw [heq]; exact (mkL _).fderiv
  have hop_ge : r / (4 * ‖δu‖) ≤ ‖fderiv ℝ (fun v ↦ currentValParam hT.le
      (fun ξ w ↦ matVec (linearSSMB n d w) ξ) 0 ω v) u₀ - fderiv ℝ (fun v ↦ currentValParam hT.le
        (fun ξ w ↦ matVec (linearSSMB n d w) ξ) t ω v) u₀‖ := by
    rw [show r / (4 * ‖δu‖) = (r / 4) / ‖δu‖ by ring, div_le_iff₀ hδu_pos]
    calc r / 4 ≤ ‖matVec B0 (ω ⟨0, left_mem_Icc.mpr hT.le⟩ - ω ⟨t, ht_pos.le, ht_le⟩)‖ := hdiff_diff
      _ = ‖(fderiv ℝ (fun v ↦ currentValParam hT.le (fun ξ w ↦ matVec (linearSSMB n d w) ξ)
              0 ω v) u₀ - fderiv ℝ (fun v ↦ currentValParam hT.le
                (fun ξ w ↦ matVec (linearSSMB n d w) ξ) t ω v) u₀) δu‖ := by
          rw [hfd_eq 0 (left_mem_Icc.mpr hT.le), hfd_eq t ⟨ht_pos.le, ht_le⟩]
          simp [mkL, δu, linearSSMB_linearSSMParam, matVec_sub_right]
      _ ≤ _ * ‖δu‖ := ContinuousLinearMap.le_opNorm _ _
  have hθ_lt : θ_B |0 - t| < r / (4 * ‖δu‖) := by
    rw [show |0 - t| = t by rw [zero_sub, abs_neg, abs_of_pos ht_pos]]
    have := hδ₁_bound ht_pos.le
      (by simpa [Real.dist_eq, abs_of_pos ht_pos] using ht_lt.trans_le (min_le_left _ _))
    rwa [Real.dist_eq, sub_zero,
      abs_of_nonneg ((isModulusOfContinuity_iff.mp hθ_B).1 t ht_pos.le)] at this
  linarith [hbound 0 (left_mem_Icc.mpr hT.le) t ⟨ht_pos.le, ht_le⟩ ω hω_mem u₀ hu₀]

end LinearSSMTheorems

end LinearSSM

/-! ### 3. Connecting `IsCurrentValRegular` to `SSMRepairedAssumption` and End-to-End Theorems -/

section CurrentValToRepaired

/-- Any `SSMProblem` whose coefficients `A` and `B` satisfy `IsCurrentValRegular` and whose
domain, output, target, control, and readout fields satisfy Assumption 2.1(1)-(4),(8) satisfies
`SSMRepairedAssumption` with any positive uniform bounds `M_A, M_B` on `S.A` and `S.B`. -/
theorem toSSMRepairedAssumption_of_currentValRegular {n m d d' : ℕ} (S : SSMProblem n m d d')
    {M_out M_A M_B : ℝ}
    (hOpen_tilde : IsOpen S.ΩTilde) (hBdd_tilde : Bornology.IsBounded S.ΩTilde)
    (hCmp_omega : IsCompact S.ΩSet) (hConv_omega : Convex ℝ S.ΩSet)
    (hCmp_out : IsCompact S.ΩOut) (hM_out_pos : 0 < M_out)
    (hBound_out : ∀ ω' ∈ S.ΩOut, ‖ω'‖ ≤ M_out)
    (hF_cd : ContDiffOn ℝ 1 S.FTarget S.ΩTilde) (hx0_cd : ContDiffOn ℝ 1 S.x₀ S.ΩTilde)
    (hU_ne : S.U.Nonempty) (hU_conv : Convex ℝ S.U) (hU_cmp : IsCompact S.U)
    (hA : IsCurrentValRegular S.hT.le S.A S.ΩTilde S.ΩSet S.U)
    (hB : IsCurrentValRegular S.hT.le S.B S.ΩTilde S.ΩSet S.U)
    (hM_A_pos : 0 < M_A)
    (hBound_A : ∀ t ∈ Icc 0 S.T, ∀ ω ∈ S.ΩTilde, ∀ u ∈ S.U, ‖S.A t ω u‖ ≤ M_A)
    (hM_B_pos : 0 < M_B)
    (hBound_B : ∀ t ∈ Icc 0 S.T, ∀ ω ∈ S.ΩTilde, ∀ u ∈ S.U, ‖S.B t ω u‖ ≤ M_B)
    (hdim : n ≤ d') (hinj_C : Function.Injective (Matrix.toEuclideanLin S.C)) :
    SSMRepairedAssumption S M_out M_A M_B := by
  let hA_eq := hA.equicont_du
  let hB_eq := hB.equicont_du
  refine
    { isOpen_tilde := hOpen_tilde
      isBounded_tilde := hBdd_tilde
      isCompact_omega := hCmp_omega
      convex_omega := hConv_omega
      isCompact_out := hCmp_out
      hM_out_pos := hM_out_pos
      bound_out := hBound_out
      contDiff_F := hF_cd
      contDiff_x0 := hx0_cd
      nonempty_U := hU_ne
      convex_U := hU_conv
      isCompact_U := hU_cmp
      continuous_A := hA.continuous
      continuous_B := hB.continuous
      hM_A_pos := hM_A_pos
      hM_B_pos := hM_B_pos
      bound_A := hBound_A
      bound_B := hBound_B
      exists_open_contDiff_u := ⟨univ, isOpen_univ, subset_univ _, fun t ht ω hω ↦
        ⟨(hA.contDiff_u t ht ω hω).contDiffOn, (hB.contDiff_u t ht ω hω).contDiffOn⟩⟩
      continuous_duA := hA.continuous_du
      continuous_duB := hB.continuous_du
      continuous_d2uA := hA.continuous_d2u
      continuous_d2uB := hB.continuous_d2u
      bddAbove_duA := hA.bddAbove_du
      bddAbove_duB := hB.bddAbove_du
      bddAbove_d2uA := hA.bddAbove_d2u
      bddAbove_d2uB := hB.bddAbove_d2u
      equicont_du := ⟨hA_eq.choose, hB_eq.choose, hA_eq.choose_spec.1, hB_eq.choose_spec.1,
        hA_eq.choose_spec.2, hB_eq.choose_spec.2⟩
      differentiable_omega_A := hA.differentiable_omega
      differentiable_omega_B := hB.differentiable_omega
      continuous_domega_apply_A := fun h_dir ↦
        (hA.continuous_domega_apply.comp (continuous_fst.prodMk
          ((continuous_fst.comp continuous_snd).prodMk
            ((continuous_snd.comp continuous_snd).prodMk continuous_const)))).continuousOn
      continuous_domega_apply_B := fun h_dir ↦
        (hB.continuous_domega_apply.comp (continuous_fst.prodMk
          ((continuous_fst.comp continuous_snd).prodMk
            ((continuous_snd.comp continuous_snd).prodMk continuous_const)))).continuousOn
      locally_bdd_domega_A := fun ω hω ↦ by
        obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hOpen_tilde ω hω
        obtain ⟨C_A, hC_A⟩ := hA.bddAbove_domega
        exact ⟨δ, hδ, hball, max C_A 0, le_max_right _ _, fun t ht ω' hω' u hu ↦
          (hC_A ⟨(t, ω', u), ⟨ht, hball hω', hu⟩, rfl⟩).trans (le_max_left _ _)⟩
      locally_bdd_domega_B := fun ω hω ↦ by
        obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hOpen_tilde ω hω
        obtain ⟨C_B, hC_B⟩ := hB.bddAbove_domega
        exact ⟨δ, hδ, hball, max C_B 0, le_max_right _ _, fun t ht ω' hω' u hu ↦
          (hC_B ⟨(t, ω', u), ⟨ht, hball hω', hu⟩, rfl⟩).trans (le_max_left _ _)⟩
      bddAbove_domega_omega_A :=
        hA.bddAbove_domega.mono (image_mono (prod_mono Subset.rfl (prod_mono S.hΩ_sub Subset.rfl)))
      bddAbove_domega_omega_B :=
        hB.bddAbove_domega.mono (image_mono (prod_mono Subset.rfl (prod_mono S.hΩ_sub Subset.rfl)))
      dim_le_out := hdim
      injective_C := hinj_C }

/-- Existential form of `toSSMRepairedAssumption_of_currentValRegular`, extracting positive bounds
`M_A, M_B` from `hA.bound` and `hB.bound`. -/
theorem exists_ssmRepairedAssumption_of_currentValRegular {n m d d' : ℕ} (S : SSMProblem n m d d')
    {M_out : ℝ}
    (hOpen_tilde : IsOpen S.ΩTilde) (hBdd_tilde : Bornology.IsBounded S.ΩTilde)
    (hCmp_omega : IsCompact S.ΩSet) (hConv_omega : Convex ℝ S.ΩSet)
    (hCmp_out : IsCompact S.ΩOut) (hM_out_pos : 0 < M_out)
    (hBound_out : ∀ ω' ∈ S.ΩOut, ‖ω'‖ ≤ M_out)
    (hF_cd : ContDiffOn ℝ 1 S.FTarget S.ΩTilde) (hx0_cd : ContDiffOn ℝ 1 S.x₀ S.ΩTilde)
    (hU_ne : S.U.Nonempty) (hU_conv : Convex ℝ S.U) (hU_cmp : IsCompact S.U)
    (hA : IsCurrentValRegular S.hT.le S.A S.ΩTilde S.ΩSet S.U)
    (hB : IsCurrentValRegular S.hT.le S.B S.ΩTilde S.ΩSet S.U)
    (hdim : n ≤ d') (hinj_C : Function.Injective (Matrix.toEuclideanLin S.C)) :
    ∃ M_A M_B : ℝ, SSMRepairedAssumption S M_out M_A M_B := by
  obtain ⟨M_A, hMA_pos, hMA⟩ := hA.bound
  obtain ⟨M_B, hMB_pos, hMB⟩ := hB.bound
  exact ⟨M_A, M_B, toSSMRepairedAssumption_of_currentValRegular S hOpen_tilde hBdd_tilde
    hCmp_omega hConv_omega hCmp_out hM_out_pos hBound_out hF_cd hx0_cd hU_ne hU_conv hU_cmp
    hA hB hMA_pos hMA hMB_pos hMB hdim hinj_C⟩

/-- The standard linear SSM (Eq. (2.6), `linearSSMProblem`) satisfies
`SSMRepairedAssumption` under standard domain, compactness, smoothness, and rank hypotheses. -/
theorem linearSSMProblem_repairedAssumption {n d d' : ℕ} {T : ℝ} {hT : 0 < T}
    {α : ℝ} {hα : 0 < α} {β : ℝ} {hβ : 0 < β}
    {ΩTilde ΩSet : Set C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d))}
    {hΩ_sub : ΩSet ⊆ ΩTilde} {μ : Measure ↥ΩSet} {isProb : IsProbabilityMeasure μ}
    {ΩOut : Set C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d'))}
    {FTarget : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)) →
      C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d'))}
    {hF_maps : MapsTo FTarget ΩTilde ΩOut}
    {x₀ : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin n)}
    {hx₀_cont : ContinuousOn x₀ ΩSet} {U : Set (EuclideanSpace ℝ (Fin (n * n + n * d)))}
    {C : Matrix (Fin d') (Fin n) ℝ} {M_out : ℝ}
    (hOpen_tilde : IsOpen ΩTilde) (hBdd_tilde : Bornology.IsBounded ΩTilde)
    (hCmp_omega : IsCompact ΩSet) (hConv_omega : Convex ℝ ΩSet)
    (hCmp_out : IsCompact ΩOut) (hM_out_pos : 0 < M_out)
    (hBound_out : ∀ ω' ∈ ΩOut, ‖ω'‖ ≤ M_out)
    (hF_cd : ContDiffOn ℝ 1 FTarget ΩTilde) (hx0_cd : ContDiffOn ℝ 1 x₀ ΩTilde)
    (hU_ne : U.Nonempty) (hU_conv : Convex ℝ U) (hU_cmp : IsCompact U)
    (hdim : n ≤ d') (hinj_C : Function.Injective (Matrix.toEuclideanLin C)) :
    ∃ M_A M_B : ℝ,
      SSMRepairedAssumption (linearSSMProblem T hT α hα β hβ ΩTilde ΩSet hΩ_sub μ isProb
        ΩOut FTarget hF_maps x₀ hx₀_cont U C) M_out M_A M_B := by
  obtain ⟨hA, hB, _⟩ := linearSSMProblem_regularity (T := T) (hT := hT) (α := α) (hα := hα)
    (β := β) (hβ := hβ) (hΩ_sub := hΩ_sub) (μ := μ) (isProb := isProb) (ΩOut := ΩOut)
    (FTarget := FTarget) (hF_maps := hF_maps) (x₀ := x₀) (hx₀_cont := hx₀_cont)
    (C := C) hBdd_tilde hCmp_omega hU_cmp
  exact exists_ssmRepairedAssumption_of_currentValRegular _ hOpen_tilde hBdd_tilde hCmp_omega
    hConv_omega hCmp_out hM_out_pos hBound_out hF_cd hx0_cd hU_ne hU_conv hU_cmp hA hB
    hdim hinj_C

/-- **Theorem 3.2 (PMP) instantiated on `linearSSMProblem`** via `SSMRepairedAssumption`. -/
theorem linearSSMProblem_pontryagin_maximum_principle {n d d' : ℕ} {T : ℝ} {hT : 0 < T}
    {α : ℝ} {hα : 0 < α} {β : ℝ} {hβ : 0 < β}
    {ΩTilde ΩSet : Set C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d))}
    {hΩ_sub : ΩSet ⊆ ΩTilde} {μ : Measure ↥ΩSet} {isProb : IsProbabilityMeasure μ}
    {ΩOut : Set C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d'))}
    {FTarget : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)) →
      C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d'))}
    {hF_maps : MapsTo FTarget ΩTilde ΩOut}
    {x₀ : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin n)}
    {hx₀_cont : ContinuousOn x₀ ΩSet} {U : Set (EuclideanSpace ℝ (Fin (n * n + n * d)))}
    {C : Matrix (Fin d') (Fin n) ℝ} {M_out M_A M_B : ℝ}
    (h : SSMRepairedAssumption (linearSSMProblem T hT α hα β hβ ΩTilde ΩSet hΩ_sub μ isProb
      ΩOut FTarget hF_maps x₀ hx₀_cont U C) M_out M_A M_B)
    {u_star : ℝ → EuclideanSpace ℝ (Fin (n * n + n * d))}
    {x_star : ℝ → ↥ΩSet → EuclideanSpace ℝ (Fin n)}
    (hmin : IsW11LocalMinimizer (linearSSMProblem T hT α hα β hβ ΩTilde ΩSet hΩ_sub μ isProb
      ΩOut FTarget hF_maps x₀ hx₀_cont U C).toEnsembleProblem u_star x_star) :
    let S := linearSSMProblem T hT α hα β hβ ΩTilde ΩSet hΩ_sub μ isProb
      ΩOut FTarget hF_maps x₀ hx₀_cont U C
    ∃ p : ℝ → ↥S.ΩSet → EuclideanSpace ℝ (Fin n),
      (∀ ω : ↥S.ΩSet, AbsolutelyContinuousOnInterval (fun t ↦ p t ω) 0 S.T) ∧
      (∀ ω : ↥S.ΩSet,
        IsSSMAdjointTrajectory S u_star ω.val (fun t ↦ x_star t ω) (fun t ↦ p t ω)) ∧
      (∀ t ∈ Icc 0 S.T, Measurable (fun ω ↦ p t ω)) ∧
      (∀ ω : ↥S.ΩSet, ∀ t ∈ Icc 0 S.T, ‖p t ω‖ ≤ constMP S M_out M_A M_B) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 S.T),
        IsMaxOn (fun u ↦ ssmHamiltonian S (x_star t) (p t) u t) S.U (u_star t)) :=
  ssm_pontryagin_maximum_principle_repaired h hmin

/-- **Theorem 4.1 (Method of Successive Approximations) instantiated on `linearSSMProblem`** via
`SSMRepairedAssumption`. -/
theorem linearSSMProblem_conv_max_prin {n d d' : ℕ} {T : ℝ} {hT : 0 < T}
    {α : ℝ} {hα : 0 < α} {β : ℝ} {hβ : 0 < β}
    {ΩTilde ΩSet : Set C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d))}
    {hΩ_sub : ΩSet ⊆ ΩTilde} {μ : Measure ↥ΩSet} {isProb : IsProbabilityMeasure μ}
    {ΩOut : Set C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d'))}
    {FTarget : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)) →
      C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d'))}
    {hF_maps : MapsTo FTarget ΩTilde ΩOut}
    {x₀ : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin n)}
    {hx₀_cont : ContinuousOn x₀ ΩSet} {U : Set (EuclideanSpace ℝ (Fin (n * n + n * d)))}
    {C : Matrix (Fin d') (Fin n) ℝ} {M_out M_A M_B : ℝ}
    (h : SSMRepairedAssumption (linearSSMProblem T hT α hα β hβ ΩTilde ΩSet hΩ_sub μ isProb
      ΩOut FTarget hF_maps x₀ hx₀_cont U C) M_out M_A M_B)
    (u₀ : ℝ → EuclideanSpace ℝ (Fin (n * n + n * d)))
    (hu₀_cont : ContinuousOn u₀ (Icc 0 T)) (hu₀_U : ∀ t ∈ Icc 0 T, u₀ t ∈ U)
    (hβ_gt : constBeta0 (linearSSMProblem T hT α hα β hβ ΩTilde ΩSet hΩ_sub μ isProb
      ΩOut FTarget hF_maps x₀ hx₀_cont U C) M_out M_A M_B < β) :
    let S := linearSSMProblem T hT α hα β hβ ΩTilde ΩSet hΩ_sub μ isProb
      ΩOut FTarget hF_maps x₀ hx₀_cont U C
    let hlam := constLambda_pos_of_constBeta0_lt S h hβ_gt
    ∃ (φ : ℕ → ℕ) (u_star : ℝ → EuclideanSpace ℝ (Fin (n * n + n * d)))
      (x_star p_star : ℝ → ↥S.ΩSet → EuclideanSpace ℝ (Fin n)),
      IsSSMUniformSubseq S h u₀ hu₀_cont hu₀_U hlam φ u_star x_star p_star ∧
      IsAdmissiblePair S.toEnsembleProblem u_star x_star ∧
      IsEnsembleAdjoint S.toEnsembleProblem u_star x_star p_star ∧
      (∀ ω : ↥S.ΩSet, IsSSMStateTrajectory S u_star ω.val (fun t ↦ x_star t ω)) ∧
      (∀ ω : ↥S.ΩSet,
        IsSSMAdjointTrajectory S u_star ω.val (fun t ↦ x_star t ω) (fun t ↦ p_star t ω)) ∧
      (∀ t ∈ Icc 0 S.T,
        IsMaxOn (fun u ↦ ssmHamiltonian S (x_star t) (p_star t) u t) S.U (u_star t)) :=
  thm_conv_max_prin_repaired _ h u₀ hu₀_cont hu₀_U hβ_gt

/-- **Corollary 5.1 (Global optimality of Algorithm 1 limit) instantiated on `linearSSMProblem`**
via `SSMRepairedAssumption`. -/
theorem linearSSMProblem_cor_ssm_global_optimality {n d d' : ℕ} {T : ℝ} {hT : 0 < T}
    {α : ℝ} {hα : 0 < α} {β : ℝ} {hβ : 0 < β}
    {ΩTilde ΩSet : Set C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d))}
    {hΩ_sub : ΩSet ⊆ ΩTilde} {μ : Measure ↥ΩSet} {isProb : IsProbabilityMeasure μ}
    {ΩOut : Set C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d'))}
    {FTarget : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)) →
      C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d'))}
    {hF_maps : MapsTo FTarget ΩTilde ΩOut}
    {x₀ : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin n)}
    {hx₀_cont : ContinuousOn x₀ ΩSet} {U : Set (EuclideanSpace ℝ (Fin (n * n + n * d)))}
    {C : Matrix (Fin d') (Fin n) ℝ} {M_out M_A M_B : ℝ}
    (h : SSMRepairedAssumption (linearSSMProblem T hT α hα β hβ ΩTilde ΩSet hΩ_sub μ isProb
      ΩOut FTarget hF_maps x₀ hx₀_cont U C) M_out M_A M_B)
    (hn : 0 < n) (hα_gt : 1 / (2 * minEigCtC C) < α)
    (hβ_gt :
      let S := linearSSMProblem T hT α hα β hβ ΩTilde ΩSet hΩ_sub μ isProb
        ΩOut FTarget hF_maps x₀ hx₀_cont U C
      (1 / 2) * constMP S M_out M_A M_B * (constHA S * constMX S M_A M_B + constHB S) +
        max (constCE S M_out M_A M_B) ((1 / 2) * (constMP S M_out M_A M_B * constGA S) ^ 2) <
          β)
    (u₀ : ℝ → EuclideanSpace ℝ (Fin (n * n + n * d)))
    (hu₀_cont : ContinuousOn u₀ (Icc 0 T)) (hu₀_U : ∀ t ∈ Icc 0 T, u₀ t ∈ U) :
    let S := linearSSMProblem T hT α hα β hβ ΩTilde ΩSet hΩ_sub μ isProb
      ΩOut FTarget hF_maps x₀ hx₀_cont U C
    let hβ₀ : constBeta0 S M_out M_A M_B < S.β := by
      rw [constBeta0_def]
      have hm := le_max_left (constCE S M_out M_A M_B)
        ((1 / 2) * (constMP S M_out M_A M_B * constGA S) ^ 2)
      exact (add_le_add le_rfl hm).trans_lt hβ_gt
    let hlam := constLambda_pos_of_constBeta0_lt S h hβ₀
    ∃ (φ : ℕ → ℕ) (u_star : ℝ → EuclideanSpace ℝ (Fin (n * n + n * d)))
      (x_star p_star : ℝ → ↥S.ΩSet → EuclideanSpace ℝ (Fin n)),
      IsSSMUniformSubseq S h u₀ hu₀_cont hu₀_U hlam φ u_star x_star p_star ∧
      IsAdmissiblePair S.toEnsembleProblem u_star x_star ∧
      IsEnsembleAdjoint S.toEnsembleProblem u_star x_star p_star ∧
      (∀ t ∈ Icc 0 S.T,
        IsMaxOn (fun u ↦ ssmHamiltonian S (x_star t) (p_star t) u t) S.U (u_star t)) ∧
      IsOptimalPair S.toEnsembleProblem u_star x_star :=
  cor_ssm_global_optimality_repaired _ h hn hα_gt hβ_gt u₀ hu₀_cont hu₀_U

private noncomputable def linConstPath :
    ℝ →L[ℝ] C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 1)) :=
  LinearMap.mkContinuous
    { toFun := fun c ↦ ContinuousMap.const _ (WithLp.toLp 2 fun _ ↦ c)
      map_add' := fun _ _ ↦ by ext τ i; simp
      map_smul' := fun _ _ ↦ by ext τ i; simp }
    1 (fun c ↦ by
      rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg c)]
      intro _; rw [EuclideanSpace.norm_eq]; simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs])

private noncomputable def linConstVecPath :
    EuclideanSpace ℝ (Fin 1) →L[ℝ] C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 1)) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ ContinuousMap.const _ v
      map_add' := fun _ _ ↦ by ext τ i; simp
      map_smul' := fun _ _ ↦ by ext τ i; simp }
    1 (fun v ↦ by
      rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg v)]
      intro _; exact le_rfl)

private noncomputable def linProbMeasure :
    Measure ↥(linConstPath '' Icc (-1 : ℝ) 1) :=
  let ν₀ : Measure ℝ := (2⁻¹ : ℝ≥0∞) • volume.restrict (Icc (-1 : ℝ) 1)
  let φ : ℝ → ↥(linConstPath '' Icc (-1 : ℝ) 1) := fun c ↦
    let c' := (Set.projIcc (-1 : ℝ) 1 (by norm_num) c : ℝ)
    ⟨linConstPath c', c', (Set.projIcc (-1 : ℝ) 1 (by norm_num) c).2, rfl⟩
  Measure.map φ ν₀

private lemma isProbabilityMeasure_linProbMeasure :
    IsProbabilityMeasure linProbMeasure := by
  let ν₀ : Measure ℝ := (2⁻¹ : ℝ≥0∞) • volume.restrict (Icc (-1 : ℝ) 1)
  have hν₀ : IsProbabilityMeasure ν₀ := by
    refine ⟨?_⟩; simp only [ν₀, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
      Real.volume_Icc, sub_neg_eq_add]
    norm_num; rw [ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
  have hφ : Continuous (fun c : ℝ ↦
      (⟨linConstPath (Set.projIcc (-1 : ℝ) 1 (by norm_num) c),
        (Set.projIcc (-1 : ℝ) 1 (by norm_num) c : ℝ),
        (Set.projIcc (-1 : ℝ) 1 (by norm_num) c).2, rfl⟩ :
        ↥(linConstPath '' Icc (-1 : ℝ) 1))) :=
    (linConstPath.continuous.comp (continuous_subtype_val.comp continuous_projIcc)).subtype_mk _
  refine ⟨?_⟩; change (Measure.map _ ν₀) univ = 1
  rw [Measure.map_apply hφ.measurable MeasurableSet.univ, Set.preimage_univ]; exact hν₀.measure_univ

private noncomputable def linTargetCLM :
    C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 1)) →L[ℝ]
      C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 1)) :=
  linConstVecPath.comp (evalCLM ⟨0, left_mem_Icc.mpr zero_le_one⟩ 1)

private noncomputable def linWitnessProblem (α : ℝ) (hα : 0 < α) (β : ℝ) (hβ : 0 < β) :
    SSMProblem 1 (1 * 1 + 1 * 1) 1 1 :=
  linearSSMProblem 1 zero_lt_one α hα β hβ (Metric.ball 0 2) (linConstPath '' Icc (-1 : ℝ) 1)
    (by
      rintro ω ⟨c, hc, rfl⟩; rw [Metric.mem_ball, dist_zero_right]
      have hnorm : ‖linConstPath c‖ ≤ |c| := by
        simpa [Real.norm_eq_abs] using (linConstPath.le_opNorm c).trans
          (mul_le_of_le_one_left (norm_nonneg c) (LinearMap.mkContinuous_norm_le _ zero_le_one _))
      linarith [abs_le.mpr ⟨hc.1, hc.2⟩])
    linProbMeasure isProbabilityMeasure_linProbMeasure
    (linConstVecPath '' Metric.closedBall 0 2) linTargetCLM
    (fun ω hω ↦ by
      rw [Metric.mem_ball, dist_zero_right] at hω
      refine ⟨evalCLM ⟨0, left_mem_Icc.mpr zero_le_one⟩ 1 ω, ?_, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact ((evalCLM ⟨0, left_mem_Icc.mpr zero_le_one⟩ 1).le_opNorm ω).trans
        ((mul_le_of_le_one_left (norm_nonneg ω) (norm_evalCLM_le_one _ 1)).trans hω.le))
    (fun _ ↦ 0) continuousOn_const (Metric.closedBall 0 1) (1 : Matrix (Fin 1) (Fin 1) ℝ)

/-- **Non-degenerate witness for `linearSSMProblem`**: exhibits a concrete `linearSSMProblem`
that simultaneously (1) violates literal `SSMMainAssumption` (failing both `continuous_domega_B`
and `equicont_du` on `ΩTilde`), (2) satisfies `SSMRepairedAssumption`, and (3) satisfies all
hypotheses and weight thresholds of Theorems 3.2, 4.1, and Corollary 5.1. -/
theorem exists_nondegenerate_linearSSM_global_optimality :
    ∃ (α : ℝ) (hα : 0 < α) (β : ℝ) (hβ : 0 < β)
      (ΩSet : Set C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 1)))
      (hΩ_sub : ΩSet ⊆ Metric.ball 0 2) (μ : Measure ↥ΩSet) (isProb : IsProbabilityMeasure μ)
      (ΩOut : Set C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 1)))
      (FTarget : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 1)) →
        C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 1)))
      (hF_maps : MapsTo FTarget (Metric.ball 0 2) ΩOut)
      (M_out M_A M_B : ℝ) (u₀ : ℝ → EuclideanSpace ℝ (Fin (1 * 1 + 1 * 1))),
      let S := linearSSMProblem 1 zero_lt_one α hα β hβ (Metric.ball 0 2) ΩSet hΩ_sub μ isProb
        ΩOut FTarget hF_maps (fun _ ↦ 0) continuousOn_const (Metric.closedBall 0 1)
        (1 : Matrix (Fin 1) (Fin 1) ℝ)
      SSMRepairedAssumption S M_out M_A M_B ∧
      1 / (2 * minEigCtC S.C) < S.α ∧
      constBeta0 S M_out M_A M_B < S.β ∧
      (1 / 2) * constMP S M_out M_A M_B * (constHA S * constMX S M_A M_B + constHB S) +
        max (constCE S M_out M_A M_B)
          ((1 / 2) * (constMP S M_out M_A M_B * constGA S) ^ 2) < S.β ∧
      ContinuousOn u₀ (Icc 0 S.T) ∧
      (∀ t ∈ Icc 0 S.T, u₀ t ∈ S.U) ∧
      (∃ u₁ u₂, u₁ ∈ S.U ∧ u₂ ∈ S.U ∧ u₁ ≠ u₂) ∧
      (∃ ω₁ ω₂, ω₁ ∈ S.ΩSet ∧ ω₂ ∈ S.ΩSet ∧ ω₁ ≠ ω₂ ∧
        S.FTarget ω₁ ≠ S.FTarget ω₂) ∧
      (¬ ContinuousOn (fun p : ℝ × C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 1)) ×
          EuclideanSpace ℝ (Fin (1 * 1 + 1 * 1)) ↦
        fderiv ℝ (fun ω' ↦ S.B p.1 ω' p.2.2) p.2.1)
          (Icc 0 1 ×ˢ Metric.ball 0 2 ×ˢ Metric.closedBall 0 1)) ∧
      (¬ ∃ θ_B : ℝ → ℝ, IsModulusOfContinuity θ_B ∧
        ∀ t ∈ Icc 0 1, ∀ s ∈ Icc 0 1, ∀ ω ∈ Metric.ball (0 : C(Icc (0 : ℝ) 1,
          EuclideanSpace ℝ (Fin 1))) 2, ∀ u ∈ Metric.closedBall 0 1,
          ‖fderiv ℝ (fun v ↦ S.B t ω v) u - fderiv ℝ (fun v ↦ S.B s ω v) u‖ ≤ θ_B |t - s|) := by
  have hC_inj : Function.Injective (Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ)) :=
    fun x y hxy ↦ by
      ext i; have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp i) hxy
      simpa [Matrix.toEuclideanLin] using this
  have hlamC : 0 < minEigCtC (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
    minEigCtC_pos_of_injective Nat.one_pos hC_inj
  let α_val : ℝ := 1 / (2 * minEigCtC (1 : Matrix (Fin 1) (Fin 1) ℝ)) + 1
  have hα_pos : 0 < α_val := by positivity
  have hrep : ∀ (α : ℝ) (hα : 0 < α) (β : ℝ) (hβ : 0 < β),
      ∃ M_A M_B : ℝ, SSMRepairedAssumption (linWitnessProblem α hα β hβ) 2 M_A M_B :=
    fun α hα β hβ ↦ linearSSMProblem_repairedAssumption Metric.isOpen_ball Metric.isBounded_ball
      (isCompact_Icc.image linConstPath.continuous)
      ((convex_Icc (-1 : ℝ) 1).linear_image linConstPath.toLinearMap)
      ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2).image linConstVecPath.continuous)
      two_pos (by
        rintro _ ⟨v, hv, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right] at hv
        exact ((linConstVecPath.le_opNorm v).trans
          (mul_le_of_le_one_left (norm_nonneg v)
            (LinearMap.mkContinuous_norm_le _ zero_le_one _))).trans hv)
      (linTargetCLM.contDiff : ContDiff ℝ 1 linTargetCLM).contDiffOn
      (contDiff_const : ContDiff ℝ 1 (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 1)))).contDiffOn
      ⟨0, Metric.mem_closedBall_self zero_le_one⟩
      (convex_closedBall (0 : EuclideanSpace ℝ (Fin (1 * 1 + 1 * 1))) 1)
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (1 * 1 + 1 * 1))) 1)
      le_rfl hC_inj
  obtain ⟨M_A, M_B, h₁⟩ := hrep α_val hα_pos 1 one_pos
  let S₁ := linWitnessProblem α_val hα_pos 1 one_pos
  let β_thresh : ℝ :=
    (1 / 2) * constMP S₁ 2 M_A M_B * (constHA S₁ * constMX S₁ M_A M_B + constHB S₁) +
      max (constCE S₁ 2 M_A M_B) ((1 / 2) * (constMP S₁ 2 M_A M_B * constGA S₁) ^ 2)
  have hβ_thresh_nn : 0 ≤ β_thresh := by
    have h1 := h₁.constMP_nonneg; have h2 := h₁.constHA_nonneg; have h3 := h₁.constMX_pos.le
    have h4 := h₁.constHB_nonneg; have h5 := h₁.constCE_nonneg
    have hmax : 0 ≤ max (constCE S₁ 2 M_A M_B)
        ((1 / 2) * (constMP S₁ 2 M_A M_B * constGA S₁) ^ 2) :=
      h5.trans (le_max_left _ _)
    dsimp only [β_thresh]; positivity
  let β_val : ℝ := β_thresh + 1
  have hβ_pos : 0 < β_val := by linarith
  let S := linWitnessProblem α_val hα_pos β_val hβ_pos
  have hS : SSMRepairedAssumption S 2 M_A M_B :=
    { h₁ with
      isOpen_tilde := h₁.isOpen_tilde }
  have hα_gt : 1 / (2 * minEigCtC S.C) < S.α := by
    change 1 / (2 * minEigCtC (1 : Matrix (Fin 1) (Fin 1) ℝ)) < α_val
    dsimp only [α_val]; linarith
  have hconst_eq :
      (1 / 2) * constMP S 2 M_A M_B * (constHA S * constMX S M_A M_B + constHB S) +
        max (constCE S 2 M_A M_B) ((1 / 2) * (constMP S 2 M_A M_B * constGA S) ^ 2) =
          β_thresh := by
    simp only [β_thresh, constMP_def, constCE_def, constCX_def, constMX_def, supNormX0_def,
      constGA_def, constGB_def, constHA_def, constHB_def, S, S₁, linWitnessProblem,
      linearSSMProblem]
  have hβ_gt : (1 / 2) * constMP S 2 M_A M_B * (constHA S * constMX S M_A M_B + constHB S) +
      max (constCE S 2 M_A M_B) ((1 / 2) * (constMP S 2 M_A M_B * constGA S) ^ 2) < S.β := by
    rw [hconst_eq]; change β_thresh < β_thresh + 1; linarith
  have hβ₀_gt : constBeta0 S 2 M_A M_B < S.β := by
    rw [constBeta0_def]
    have hm := le_max_left (constCE S 2 M_A M_B)
      ((1 / 2) * (constMP S 2 M_A M_B * constGA S) ^ 2)
    linarith
  let δu : EuclideanSpace ℝ (Fin (1 * 1 + 1 * 1)) :=
    linearSSMParam (0 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
  have hδu_ne : δu ≠ 0 := fun h0 ↦ by
    have hB0 : linearSSMB 1 1 δu = 0 := by rw [h0, map_zero]
    rw [linearSSMB_linearSSMParam] at hB0
    have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) hB0
    simp at h00
  let u₂ : EuclideanSpace ℝ (Fin (1 * 1 + 1 * 1)) := (1 / (‖δu‖ + 1)) • δu
  have hu₁ : (0 : EuclideanSpace ℝ (Fin (1 * 1 + 1 * 1))) ∈ S.U :=
    Metric.mem_closedBall_self zero_le_one
  have hu₂ : u₂ ∈ S.U := by
    change dist u₂ 0 ≤ 1
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    calc (1 / (‖δu‖ + 1)) * ‖δu‖ = ‖δu‖ / (‖δu‖ + 1) := by ring
      _ ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [norm_nonneg δu])
  have hB_u₂ : linearSSMB 1 1 u₂ ≠ 0 := by
    intro h0
    rw [map_smul, linearSSMB_linearSSMParam] at h0
    have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) h0
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, mul_one,
      Matrix.zero_apply] at h00
    linarith [show 0 < 1 / (‖δu‖ + 1) by positivity]
  have hune : (0 : EuclideanSpace ℝ (Fin (1 * 1 + 1 * 1))) ≠ u₂ := fun h ↦ by
    apply hB_u₂; rw [← h, map_zero]
  let ω₁ := linConstPath 0
  let ω₂ := linConstPath 1
  have hω₁ : ω₁ ∈ S.ΩSet := ⟨0, by norm_num, rfl⟩
  have hω₂ : ω₂ ∈ S.ΩSet := ⟨1, by norm_num, rfl⟩
  have hωne : ω₁ ≠ ω₂ := fun h ↦ by
    have := congrArg (fun w : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 1)) ↦
      (w ⟨0, left_mem_Icc.mpr zero_le_one⟩).ofLp 0) h
    simp [ω₁, ω₂, linConstPath] at this
  have hFne : S.FTarget ω₁ ≠ S.FTarget ω₂ := fun h ↦ by
    have := congrArg (fun w : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 1)) ↦
      (w ⟨0, left_mem_Icc.mpr zero_le_one⟩).ofLp 0) h
    simp [S, linWitnessProblem, linearSSMProblem, linTargetCLM, linConstVecPath, evalCLM_apply,
      ω₁, ω₂, linConstPath] at this
  exact ⟨α_val, hα_pos, β_val, hβ_pos, linConstPath '' Icc (-1 : ℝ) 1,
    S.hΩ_sub, linProbMeasure, isProbabilityMeasure_linProbMeasure,
    linConstVecPath '' Metric.closedBall 0 2, linTargetCLM, S.hF_maps,
    2, M_A, M_B, fun _ ↦ 0,
    hS, hα_gt, hβ₀_gt, hβ_gt, continuousOn_const, fun _ _ ↦ hu₁,
    ⟨0, u₂, hu₁, hu₂, hune⟩, ⟨ω₁, ω₂, hω₁, hω₂, hωne, hFne⟩,
    linearSSMProblem_not_continuous_domega_B hu₂ hB_u₂,
    linearSSMProblem_not_equicont_du_tilde le_rfl le_rfl Metric.isOpen_ball ⟨0, hu₁⟩⟩

end CurrentValToRepaired

end Papers.arxiv_2603_13587
