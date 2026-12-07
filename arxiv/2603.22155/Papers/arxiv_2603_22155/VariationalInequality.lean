module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhankun Luo, M. Berk Sahin, Antesh
   Upadhyay, Behzad Sharif, Abolfazl Hashemi, "RAMPAGE: RAndomized Mid-Point for debiAsed
   Gradient Extrapolation", arXiv:2603.22155 (v2), https://arxiv.org/abs/2603.22155. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_22155.GeneralizedLipschitzAndGap

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Positivity

/-!
# Symmetrically Scaled RAMPAGE and RAMPAGE+ for Monotone Variational Inequalities

Formalization of Section 3.2 (`sec:rampage+`, lines 327–365), Appendix E.2 (`sec:rampage`,
lines 685–707), Appendix F.5 (`sec:cp_ramp_monotone`, `sec:best_iterate_gap`, lines 952–1036),
and Appendix G.4–G.5 (`sec:cp_rmp_monotone`, `sec:cp_rmp_gap`, lines 1371–1436) of
`arXiv:2603.22155v2` (`arXiv.tex`).

## Main declarations

- `thm_cp_rmp_monotone`, `thm_cp_rmp_monotone_of_mem_Icc`: pathwise and expected `O(1/k)`
  projected-residual convergence of `ssRampageSeq` under `L`-Lipschitz monotonicity for
  `0 < η < 1 / (2 L)`.
- `cor_cp_rmp_gap`, `cor_cp_rmp_gap_of_mem_Icc`, `cor_cp_rmp_gap_unif`: sharp `O(1/√k)` expected
  restricted gap bounds via Gafni–Bertsekas monotonicity `norm_sub_hilbertProjection_mono` and
  `restrictedGap_le`, covering both `Unif([0, 1])` (at deterministic `η`) and `Unif([δ, 1])`
  (`δ ∈ (0, 1]`, at realized step `2 η u_{l*}`).
- `thm_cp_ramp_monotone`, `thm_cp_ramp_monotone_ae`: deterministic and almost-sure `O(1/k)`
  convergence of `ssRampagePlusSeq`.
- `cor_best_iterate_gap`, `cor_best_iterate_gap_ae`: deterministic and almost-sure `O(1/√k)`
  restricted gap bound for `ssRampagePlusSeq`.

## Source correspondence

Read against `arXiv.tex` (`arXiv:2603.22155v2`):
- Theorem 4 (`thm:cp_ramp_monotone`, Section 3.2, lines 351–357; Appendix F.5,
  `sec:cp_ramp_monotone`, lines 952–1014): `ssRampagePlus_step_sq_le`, `thm_cp_ramp_monotone`,
  `thm_cp_ramp_monotone_ae`.
- Corollary 1 (`cor:best_iterate_gap`, Section 3.2, lines 359–364; Appendix F.5,
  `sec:best_iterate_gap`, lines 1017–1036): `cor_best_iterate_gap`, `cor_best_iterate_gap_ae`.
- Theorem 10 (`thm:cp_rmp_monotone`, Appendix E.2, lines 694–699; Appendix G.4,
  `sec:cp_rmp_monotone`, lines 1371–1422): `ssRampage_step_sq_le`, `thm_cp_rmp_monotone`,
  `thm_cp_rmp_monotone_of_mem_Icc`.
- Corollary 2 (`cor:cp_rmp_gap`, Appendix E.2, lines 701–706; Appendix G.5,
  `sec:cp_rmp_gap`, lines 1425–1436): `cor_cp_rmp_gap`, `cor_cp_rmp_gap_of_mem_Icc`,
  `cor_cp_rmp_gap_unif`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2603_22155

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma hilbertProjection_sub_norm_sq_le {X : Set E} (hne : X.Nonempty) (hcomp : IsComplete X)
    (hconv : Convex ℝ X) (θ v : E) {θStar : E} (hθStar : θStar ∈ X) :
    let p := GameTheory.hilbertProjection X hne hcomp hconv (θ - v)
    ‖p - θStar‖ ^ 2 ≤ ‖θ - θStar‖ ^ 2 - ‖p - θ‖ ^ 2 - 2 * ⟪v, p - θStar⟫_ℝ := by
  intro p
  have hvi := GameTheory.inner_hilbertProjection_le_zero hne hcomp hconv (θ - v) hθStar
  have hre : ⟪θ - p, p - θStar⟫_ℝ ≥ ⟪v, p - θStar⟫_ℝ := by
    have heq1 : θ - v - p = (θ - p) - v := by abel
    have heq2 : θStar - p = -(p - θStar) := by abel
    rw [heq1, heq2, inner_neg_right, neg_nonpos, inner_sub_left] at hvi
    linarith
  have hexp : ‖θ - θStar‖ ^ 2 = ‖θ - p‖ ^ 2 + 2 * ⟪θ - p, p - θStar⟫_ℝ + ‖p - θStar‖ ^ 2 := by
    have hsum : θ - θStar = (θ - p) + (p - θStar) := by abel
    rw [hsum, norm_add_sq_real]
  have hnorm_sym : ‖p - θ‖ ^ 2 = ‖θ - p‖ ^ 2 := by rw [norm_sub_rev]
  linarith

private lemma sq_integral_le_integral_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Integrable f P)
    (hf2 : Integrable (fun ω ↦ f ω ^ 2) P) :
    (∫ ω, f ω ∂P) ^ 2 ≤ ∫ ω, f ω ^ 2 ∂P := by
  set m : ℝ := ∫ ω, f ω ∂P
  have h_nn : 0 ≤ ∫ ω, (f ω ^ 2 - 2 * m * f ω + m ^ 2) ∂P := by
    refine integral_nonneg fun ω ↦ ?_
    have hsq : (f ω - m) ^ 2 = f ω ^ 2 - 2 * m * f ω + m ^ 2 := by ring
    rw [← hsq]
    exact sq_nonneg _
  have hsub : Integrable (fun ω ↦ f ω ^ 2 - 2 * m * f ω) P := hf2.sub (hf.const_mul (2 * m))
  have h_eval : ∫ ω, (f ω ^ 2 - 2 * m * f ω + m ^ 2) ∂P = (∫ ω, f ω ^ 2 ∂P) - m ^ 2 := by
    rw [integral_add hsub (integrable_const (m ^ 2)),
      integral_sub hf2 (hf.const_mul (2 * m)), integral_const_mul, integral_const,
      probReal_univ, smul_eq_mul, one_mul]
    change (∫ ω, f ω ^ 2 ∂P) - 2 * m * m + m ^ 2 = (∫ ω, f ω ^ 2 ∂P) - m ^ 2
    ring
  linarith

private lemma continuous_restrictedGap_of_bdd {B : Set E} (hBne : B.Nonempty)
    (hBbdd : ∃ R : ℝ, ∀ v ∈ B, ‖v‖ ≤ R) {F : E → E} (hF : Continuous F) :
    Continuous (fun θ : E ↦ restrictedGap F B θ) := by
  obtain ⟨R, hR⟩ := hBbdd
  have hR_nn : 0 ≤ R := by
    obtain ⟨v₀, hv₀⟩ := hBne
    exact (norm_nonneg v₀).trans (hR v₀ hv₀)
  have hb_all : ∀ θ : E, BddAbove ((fun v ↦ ⟪F θ, θ - v⟫_ℝ) '' B) := by
    intro θ
    refine ⟨‖F θ‖ * (‖θ‖ + R), ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    have h1 := real_inner_le_norm (F θ) (θ - v)
    have h2 : ‖θ - v‖ ≤ ‖θ‖ + R := (norm_sub_le θ v).trans (add_le_add le_rfl (hR v hv))
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
  rw [continuous_iff_continuousAt]
  intro θ₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hF_lim := Metric.continuousAt_iff.mp (hF.continuousAt (x := θ₀))
  set M := ‖θ₀‖ + 1 + R
  have hM_pos : 0 < M := by positivity
  have hG_pos : 0 < ‖F θ₀‖ + 1 := by positivity
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hF_lim (ε / (4 * M)) (div_pos hε (by positivity))
  set δ := min (min δ₁ 1) (ε / (4 * (‖F θ₀‖ + 1)))
  have hδ_pos : 0 < δ := lt_min (lt_min hδ₁_pos zero_lt_one) (div_pos hε (by positivity))
  refine ⟨δ, hδ_pos, fun {θ} hθ ↦ ?_⟩
  have hθ_lt_1 : dist θ θ₀ < 1 := hθ.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hθ_lt_δ1 : dist θ θ₀ < δ₁ := hθ.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hθ_lt_ε : dist θ θ₀ < ε / (4 * (‖F θ₀‖ + 1)) := hθ.trans_le (min_le_right _ _)
  have hF_diff : ‖F θ - F θ₀‖ < ε / (4 * M) := by
    simpa only [dist_eq_norm] using hδ₁ hθ_lt_δ1
  have hθ_diff : ‖θ - θ₀‖ < 1 := by simpa only [dist_eq_norm] using hθ_lt_1
  have hθ_norm : ‖θ‖ ≤ ‖θ₀‖ + 1 := by
    linarith [abs_le.mp (abs_norm_sub_norm_le θ θ₀)]
  have hdiff_pt : ∀ v ∈ B, |⟪F θ, θ - v⟫_ℝ - ⟪F θ₀, θ₀ - v⟫_ℝ| ≤ ε / 2 := by
    intro v hv
    have heq : ⟪F θ, θ - v⟫_ℝ - ⟪F θ₀, θ₀ - v⟫_ℝ =
        ⟪F θ - F θ₀, θ - v⟫_ℝ + ⟪F θ₀, θ - θ₀⟫_ℝ := by
      calc ⟪F θ, θ - v⟫_ℝ - ⟪F θ₀, θ₀ - v⟫_ℝ
          = ⟪F θ - F θ₀, θ - v⟫_ℝ + (⟪F θ₀, θ - v⟫_ℝ - ⟪F θ₀, θ₀ - v⟫_ℝ) := by
            rw [inner_sub_left]; ring
        _ = ⟪F θ - F θ₀, θ - v⟫_ℝ + ⟪F θ₀, θ - θ₀⟫_ℝ := by
            rw [← inner_sub_right]
            congr 2
            abel
    have hv_norm : ‖θ - v‖ ≤ M := by
      have := (norm_sub_le θ v).trans (add_le_add hθ_norm (hR v hv))
      linarith
    have ht1 : |⟪F θ - F θ₀, θ - v⟫_ℝ| < ε / 4 := by
      have hcs := abs_real_inner_le_norm (F θ - F θ₀) (θ - v)
      have hm1 : ‖F θ - F θ₀‖ * ‖θ - v‖ ≤ ‖F θ - F θ₀‖ * M :=
        mul_le_mul_of_nonneg_left hv_norm (norm_nonneg _)
      have hm2 : ‖F θ - F θ₀‖ * M < (ε / (4 * M)) * M :=
        mul_lt_mul_of_pos_right hF_diff hM_pos
      have hm3 : (ε / (4 * M)) * M = ε / 4 := by field_simp [hM_pos.ne']
      linarith
    have ht2 : |⟪F θ₀, θ - θ₀⟫_ℝ| < ε / 4 := by
      have hcs := abs_real_inner_le_norm (F θ₀) (θ - θ₀)
      have hnorm_lt : ‖θ - θ₀‖ < ε / (4 * (‖F θ₀‖ + 1)) := by
        simpa only [dist_eq_norm] using hθ_lt_ε
      have hm1 : ‖F θ₀‖ * ‖θ - θ₀‖ < (‖F θ₀‖ + 1) * (ε / (4 * (‖F θ₀‖ + 1))) := by
        calc ‖F θ₀‖ * ‖θ - θ₀‖ ≤ (‖F θ₀‖ + 1) * ‖θ - θ₀‖ :=
              mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
          _ < (‖F θ₀‖ + 1) * (ε / (4 * (‖F θ₀‖ + 1))) :=
              mul_lt_mul_of_pos_left hnorm_lt hG_pos
      have hm2 : (‖F θ₀‖ + 1) * (ε / (4 * (‖F θ₀‖ + 1))) = ε / 4 := by
        field_simp [hG_pos.ne']
      linarith
    have hab := abs_add_le ⟪F θ - F θ₀, θ - v⟫_ℝ ⟪F θ₀, θ - θ₀⟫_ℝ
    rw [heq]
    linarith
  have hle1 : restrictedGap F B θ ≤ restrictedGap F B θ₀ + ε / 2 := by
    refine csSup_le (hBne.image _) ?_
    rintro _ ⟨v, hv, rfl⟩
    have h1 := (abs_sub_le_iff.mp (hdiff_pt v hv)).1
    have h2 : ⟪F θ₀, θ₀ - v⟫_ℝ ≤ restrictedGap F B θ₀ := le_csSup (hb_all θ₀) ⟨v, hv, rfl⟩
    linarith
  have hle2 : restrictedGap F B θ₀ ≤ restrictedGap F B θ + ε / 2 := by
    refine csSup_le (hBne.image _) ?_
    rintro _ ⟨v, hv, rfl⟩
    have h1 := (abs_sub_le_iff.mp (hdiff_pt v hv)).2
    have h2 : ⟪F θ, θ - v⟫_ℝ ≤ restrictedGap F B θ := le_csSup (hb_all θ) ⟨v, hv, rfl⟩
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

private lemma integrable_comp_finPrefix_of_mem_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {a b : ℝ} {u : ℕ → Ω → ℝ} (hmeas : ∀ i : ℕ, AEMeasurable (u i) P)
    (hu_mem : ∀ i : ℕ, ∀ᵐ ω ∂P, u i ω ∈ Icc a b) {t : ℕ} {Φ : (Fin t → ℝ) → ℝ}
    (hΦ : Continuous Φ) :
    Integrable (fun ω ↦ Φ (fun i : Fin t ↦ u i.1 ω)) P := by
  let v : ℕ → Ω → ℝ := fun i ↦ (hmeas i).mk (u i)
  have hv_m : ∀ i : ℕ, Measurable (v i) := fun i ↦ (hmeas i).measurable_mk
  have hu_v : ∀ i : ℕ, u i =ᵐ[P] v i := fun i ↦ (hmeas i).ae_eq_mk
  have hv_mem : ∀ i : ℕ, ∀ᵐ ω ∂P, v i ω ∈ Icc a b := fun i ↦ by
    filter_upwards [hu_mem i, hu_v i] with ω h1 h2
    rwa [← h2]
  let K : Set (Fin t → ℝ) := Set.pi Set.univ fun _ : Fin t ↦ Icc a b
  obtain ⟨M, hM⟩ := (isCompact_univ_pi fun _ ↦ isCompact_Icc).bddAbove_image hΦ.norm.continuousOn
  have hX_meas : Measurable (fun ω (i : Fin t) ↦ v i.1 ω) :=
    measurable_pi_iff.mpr fun i ↦ hv_m i.1
  have hX_mem : ∀ᵐ ω ∂P, (fun i : Fin t ↦ v i.1 ω) ∈ K :=
    (ae_all_iff.mpr fun i : Fin t ↦ hv_mem i.1).mono fun _ h i _ ↦ h i
  have hint_v : Integrable (fun ω ↦ Φ (fun i : Fin t ↦ v i.1 ω)) P :=
    Integrable.of_bound (hΦ.measurable.comp hX_meas).aestronglyMeasurable (max M 0)
      (hX_mem.mono fun ω hω ↦ (hM ⟨_, hω, rfl⟩).trans (le_max_left M 0))
  have hfin_eq : ∀ᵐ ω ∂P, (fun i : Fin t ↦ v i.1 ω) = fun i : Fin t ↦ u i.1 ω :=
    (ae_all_iff.mpr fun i : Fin t ↦ (hu_v i.1).symm).mono fun _ h ↦ funext h
  exact hint_v.congr (hfin_eq.mono fun _ h ↦ congrArg Φ h)

private lemma integrable_comp_finPrefix_step_of_mem_Icc {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {a b : ℝ} {u : ℕ → Ω → ℝ}
    (hmeas : ∀ i : ℕ, AEMeasurable (u i) P) (hu_mem : ∀ i : ℕ, ∀ᵐ ω ∂P, u i ω ∈ Icc a b)
    {t : ℕ} {Φ : (Fin t → ℝ) × ℝ → ℝ} (hΦ : Continuous Φ) :
    Integrable (fun ω ↦ Φ (fun i : Fin t ↦ u i.1 ω, u t ω)) P := by
  have hinit : Continuous (fun x : Fin (t + 1) → ℝ ↦ Fin.init x) :=
    continuous_pi fun i ↦ continuous_apply i.castSucc
  have hΨ : Continuous (fun x : Fin (t + 1) → ℝ ↦ Φ (Fin.init x, x (Fin.last t))) :=
    hΦ.comp (hinit.prodMk (continuous_apply (Fin.last t)))
  refine (integrable_comp_finPrefix_of_mem_Icc hmeas hu_mem hΨ).congr (ae_of_all P fun ω ↦ ?_)
  have heq : Fin.init (fun i : Fin (t + 1) ↦ u i.1 ω) = fun i : Fin t ↦ u i.1 ω := by
    ext i; rfl
  dsimp only
  rw [heq]
  rfl

private lemma integrable_comp_finPrefix {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {u : ℕ → Ω → ℝ} (hindep : iIndepFun u P)
    (hlaw : ∀ i : ℕ, HasLaw (u i) (TauCeti.Probability.uniformMeasure 0 1) P) :
    ∀ {t : ℕ} {Φ : (Fin t → ℝ) → ℝ}, Continuous Φ →
      Integrable (fun ω ↦ Φ (fun i : Fin t ↦ u i.1 ω)) P :=
  fun {t _} hΦ ↦ (integral_comp_finPrefix_step hindep hlaw t (hΦ.comp continuous_fst)).1

private lemma continuous_ssRampageMid (X : Set E) (hne : X.Nonempty) (hcomp : IsComplete X)
    (hconv : Convex ℝ X) {F : E → E} (hF : Continuous F) (η : ℝ) :
    Continuous (fun p : ℝ × E ↦ ssRampageMid X hne hcomp hconv F η p.1 p.2) := by
  refine (GameTheory.continuous_hilbertProjection X hne hcomp hconv).comp ?_
  exact continuous_snd.sub
    (((continuous_const.mul continuous_fst).smul (hF.comp continuous_snd)))

private lemma continuous_ssRampageStep (X : Set E) (hne : X.Nonempty) (hcomp : IsComplete X)
    (hconv : Convex ℝ X) {F : E → E} (hF : Continuous F) (η : ℝ) :
    Continuous (fun p : ℝ × E ↦ ssRampageStep X hne hcomp hconv F η p.1 p.2) := by
  refine (GameTheory.continuous_hilbertProjection X hne hcomp hconv).comp ?_
  have hmid := continuous_ssRampageMid X hne hcomp hconv hF η
  exact continuous_snd.sub ((continuous_const.mul continuous_fst).smul (hF.comp hmid))

private def ssRampagePrefix (X : Set E) (hne : X.Nonempty) (hcomp : IsComplete X)
    (hconv : Convex ℝ X) (F : E → E) (η : ℝ) (θ₀ : E) : (t : ℕ) → (Fin t → ℝ) → E
  | 0, _ => θ₀
  | t + 1, x =>
    ssRampageStep X hne hcomp hconv F η (x (Fin.last t))
      (ssRampagePrefix X hne hcomp hconv F η θ₀ t (Fin.init x))

private lemma ssRampageSeq_eq_prefix (X : Set E) (hne : X.Nonempty) (hcomp : IsComplete X)
    (hconv : Convex ℝ X) (F : E → E) (η : ℝ) (u : ℕ → ℝ) (θ₀ : E) :
    ∀ t : ℕ, ssRampageSeq X hne hcomp hconv F η u θ₀ t =
      ssRampagePrefix X hne hcomp hconv F η θ₀ t (fun i : Fin t ↦ u i.1)
  | 0 => rfl
  | t + 1 => by
    rw [ssRampageSeq_succ, ssRampagePrefix]
    have hinit : Fin.init (fun i : Fin (t + 1) ↦ u i.1) = fun i : Fin t ↦ u i.1 := by
      ext i
      rfl
    have hlast : u (Fin.last t).1 = u t := rfl
    rw [hinit, hlast, ssRampageSeq_eq_prefix X hne hcomp hconv F η u θ₀ t]

private lemma continuous_ssRampagePrefix (X : Set E) (hne : X.Nonempty) (hcomp : IsComplete X)
    (hconv : Convex ℝ X) {F : E → E} (hF : Continuous F) (η : ℝ) (θ₀ : E) :
    ∀ t : ℕ, Continuous (ssRampagePrefix X hne hcomp hconv F η θ₀ t)
  | 0 => continuous_const
  | t + 1 => by
    have hstep := continuous_ssRampageStep X hne hcomp hconv hF η
    have hprev := continuous_ssRampagePrefix X hne hcomp hconv hF η θ₀ t
    have hinit : Continuous (fun x : Fin (t + 1) → ℝ ↦ Fin.init x) :=
      continuous_pi fun i ↦ continuous_apply i.castSucc
    exact hstep.comp ((continuous_apply (Fin.last t)).prodMk (hprev.comp hinit))

private lemma ssRampage_pos_const {L η : ℝ} (hL : 0 < L) (hη0 : 0 < η)
    (hηL : η < 1 / (2 * L)) : 0 < ssConst L η := by
  have h1 : 2 * η * L < 1 := by
    have hmul := (lt_div_iff₀ (mul_pos two_pos hL)).mp hηL
    linarith
  have h2 : (2 * η * L) ^ 2 < 1 := by
    have hnn : 0 ≤ 2 * η * L := by positivity
    nlinarith
  rw [ssConst_def]
  linarith

private lemma integral_mul_le_mul_integral_of_monotoneOn_antitoneOn {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {a b : ℝ} (hab : a ≤ b) (hμ : ∀ᵐ s ∂μ, s ∈ Icc a b)
    {φ ψ : ℝ → ℝ} (hφ_cont : Continuous φ) (hψ_cont : Continuous ψ)
    (hφ_mono : MonotoneOn φ (Icc a b)) (hψ_anti : AntitoneOn ψ (Icc a b)) :
    ∫ s, φ s * ψ s ∂μ ≤ (∫ s, φ s ∂μ) * (∫ t, ψ t ∂μ) := by
  have hint_of : ∀ {f : ℝ → ℝ}, Continuous f → Integrable f μ := by
    intro f hf
    obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn ⟨a, ⟨le_rfl, hab⟩⟩ hf.norm.continuousOn
    exact Integrable.of_bound hf.aestronglyMeasurable ‖f x₀‖ (hμ.mono fun s hs ↦ hx₀ hs)
  have hφ_int : Integrable φ μ := hint_of hφ_cont
  have hψ_int : Integrable ψ μ := hint_of hψ_cont
  have hφψ_int : Integrable (fun s ↦ φ s * ψ s) μ := hint_of (hφ_cont.mul hψ_cont)
  have h_pt : ∀ s ∈ Icc a b,
      φ s * ψ s + ∫ t, φ t * ψ t ∂μ ≤
        φ s * (∫ t, ψ t ∂μ) + (∫ t, φ t ∂μ) * ψ s := by
    intro s hs
    have hae_t : ∀ᵐ t ∂μ, φ s * ψ s + φ t * ψ t ≤ φ s * ψ t + φ t * ψ s := by
      filter_upwards [hμ] with t ht
      have hnonpos : (φ s - φ t) * (ψ s - ψ t) ≤ 0 := by
        rcases le_total s t with hst | hts
        · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hφ_mono hs ht hst))
            (sub_nonneg.mpr (hψ_anti hs ht hst))
        · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hφ_mono ht hs hts))
            (sub_nonpos.mpr (hψ_anti ht hs hts))
      linarith
    have hL : Integrable (fun t ↦ φ s * ψ s + φ t * ψ t) μ :=
      (integrable_const (φ s * ψ s)).add hφψ_int
    have hR : Integrable (fun t ↦ φ s * ψ t + φ t * ψ s) μ :=
      (hψ_int.const_mul (φ s)).add (hφ_int.mul_const (ψ s))
    have hint_t := integral_mono_ae hL hR hae_t
    rw [integral_add (integrable_const _) hφψ_int,
      integral_add (hψ_int.const_mul _) (hφ_int.mul_const _),
      integral_const, probReal_univ, smul_eq_mul, one_mul,
      integral_const_mul, integral_mul_const] at hint_t
    exact hint_t
  have hL_s : Integrable (fun s ↦ φ s * ψ s + ∫ t, φ t * ψ t ∂μ) μ :=
    hφψ_int.add (integrable_const _)
  have hR_s : Integrable (fun s ↦ φ s * (∫ t, ψ t ∂μ) + (∫ t, φ t ∂μ) * ψ s) μ :=
    (hφ_int.mul_const _).add (hψ_int.const_mul _)
  have hint_s := integral_mono_ae hL_s hR_s (hμ.mono fun s hs ↦ h_pt s hs)
  rw [integral_add hφψ_int (integrable_const _),
    integral_add (hφ_int.mul_const _) (hψ_int.const_mul _),
    integral_const, probReal_univ, smul_eq_mul, one_mul,
    integral_mul_const, integral_const_mul] at hint_s
  linarith

end Helpers

section SSRampage

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Deterministic single-step squared-distance descent for `ssRampageStep` on monotone
`L`-Lipschitz variational inequalities over a closed convex set `X`. -/
theorem ssRampage_step_sq_le {X : Set E} (hne : X.Nonempty) (hcomp : IsComplete X)
    (hconv : Convex ℝ X) {L : ℝ} {F : E → E} (hLip : IsLipschitzOp L F)
    (hMono : GameTheory.IsMonotoneOperatorOn X F) {θStar : E}
    (hSol : GameTheory.IsVariationalInequalitySol X F θStar) {η u : ℝ} (hη : 0 ≤ η)
    (hu : u ∈ Icc (0 : ℝ) 1) (θ : E) :
    let y := ssRampageMid X hne hcomp hconv F η u θ
    let θ' := ssRampageStep X hne hcomp hconv F η u θ
    ‖θ' - θStar‖ ^ 2 ≤ ‖θ - θStar‖ ^ 2 - ssConst L η * ‖θ - y‖ ^ 2 := by
  intro y θ'
  have hθ'_mem : θ' ∈ X := GameTheory.hilbertProjection_mem X hne hcomp hconv _
  have hy_mem : y ∈ X := GameTheory.hilbertProjection_mem X hne hcomp hconv _
  have hdist := hilbertProjection_sub_norm_sq_le hne hcomp hconv θ ((2 * η * u) • F y) hSol.mem
  change ‖θ' - θStar‖ ^ 2 ≤
      ‖θ - θStar‖ ^ 2 - ‖θ' - θ‖ ^ 2 - 2 * ⟪(2 * η * u) • F y, θ' - θStar⟫_ℝ at hdist
  have hsmul : 2 * ⟪(2 * η * u) • F y, θ' - θStar⟫_ℝ = 4 * η * u * ⟪F y, θ' - θStar⟫_ℝ := by
    rw [real_inner_smul_left]
    ring
  have hsplit : ⟪F y, θ' - θStar⟫_ℝ = ⟪F y, y - θStar⟫_ℝ + ⟪F y, θ' - y⟫_ℝ := by
    rw [show θ' - θStar = (y - θStar) + (θ' - y) by abel, inner_add_right]
  have hmono_y : 0 ≤ ⟪F y, y - θStar⟫_ℝ := by
    have hm := hMono y hy_mem θStar hSol.mem
    have hs := hSol.inner_nonneg hy_mem
    rw [inner_sub_left] at hm
    linarith
  have hmono_term : 0 ≤ 4 * η * u * ⟪F y, y - θStar⟫_ℝ :=
    mul_nonneg (by positivity [hu.1]) hmono_y
  have hvi_y := GameTheory.inner_hilbertProjection_le_zero hne hcomp hconv
    (θ - (2 * η * u) • F θ) hθ'_mem
  have hvi_y' : -4 * η * u * ⟪F θ, θ' - y⟫_ℝ ≤ 2 * ⟪y - θ, θ' - y⟫_ℝ := by
    change ⟪θ - (2 * η * u) • F θ - y, θ' - y⟫_ℝ ≤ 0 at hvi_y
    rw [show θ - (2 * η * u) • F θ - y = (θ - y) - (2 * η * u) • F θ by abel,
      inner_sub_left, real_inner_smul_left] at hvi_y
    have hneg : ⟪y - θ, θ' - y⟫_ℝ = -⟪θ - y, θ' - y⟫_ℝ := by
      rw [← neg_sub θ y, inner_neg_left]
    linarith
  have hpol : 2 * ⟪y - θ, θ' - y⟫_ℝ = ‖θ' - θ‖ ^ 2 - ‖θ' - y‖ ^ 2 - ‖θ - y‖ ^ 2 := by
    have heq : ‖θ' - θ‖ ^ 2 = ‖(y - θ) + (θ' - y)‖ ^ 2 := by
      congr 1
      abel
    rw [heq, norm_add_sq_real, norm_sub_rev y θ]
    ring
  have hyoung : -4 * η * u * ⟪F y - F θ, θ' - y⟫_ℝ ≤
      ‖θ' - y‖ ^ 2 + 4 * η ^ 2 * u ^ 2 * ‖F y - F θ‖ ^ 2 := by
    have hcs := abs_real_inner_le_norm (F y - F θ) (θ' - y)
    have hneg : -4 * η * u * ⟪F y - F θ, θ' - y⟫_ℝ ≤
        4 * η * u * (‖F y - F θ‖ * ‖θ' - y‖) := by
      have h1 : -(4 * η * u) * ⟪F y - F θ, θ' - y⟫_ℝ ≤
          4 * η * u * |⟪F y - F θ, θ' - y⟫_ℝ| := by
        nlinarith [neg_le_abs ⟪F y - F θ, θ' - y⟫_ℝ, show 0 ≤ 4 * η * u by positivity [hu.1]]
      have h2 := mul_le_mul_of_nonneg_left hcs (show 0 ≤ 4 * η * u by positivity [hu.1])
      linarith
    nlinarith [sq_nonneg (‖θ' - y‖ - 2 * η * u * ‖F y - F θ‖)]
  have hlip_y : ‖F y - F θ‖ ^ 2 ≤ L ^ 2 * ‖θ - y‖ ^ 2 := by
    have h1 := hLip.norm_sub_le y θ
    rw [norm_sub_rev y θ] at h1
    nlinarith [norm_nonneg (F y - F θ), norm_nonneg (θ - y), hLip.pos]
  have hF_split0 : ⟪F y, θ' - y⟫_ℝ = ⟪F θ, θ' - y⟫_ℝ + ⟪F y - F θ, θ' - y⟫_ℝ := by
    rw [← inner_add_left, add_sub_cancel]
  have hF_split : -4 * η * u * ⟪F y, θ' - y⟫_ℝ =
      -4 * η * u * ⟪F θ, θ' - y⟫_ℝ - 4 * η * u * ⟪F y - F θ, θ' - y⟫_ℝ := by
    rw [hF_split0]
    ring
  have hstep_u : ‖θ' - θStar‖ ^ 2 ≤
      ‖θ - θStar‖ ^ 2 - (1 - 4 * η ^ 2 * u ^ 2 * L ^ 2) * ‖θ - y‖ ^ 2 := by
    have hsplit' : -4 * η * u * ⟪F y, θ' - θStar⟫_ℝ =
        -4 * η * u * ⟪F y, y - θStar⟫_ℝ + -4 * η * u * ⟪F y, θ' - y⟫_ℝ := by
      rw [hsplit]
      ring
    have h4 : 4 * η ^ 2 * u ^ 2 * ‖F y - F θ‖ ^ 2 ≤ 4 * η ^ 2 * u ^ 2 * (L ^ 2 * ‖θ - y‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hlip_y (by positivity)
    linarith
  have hu_sq : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
  have hcoeff : ssConst L η * ‖θ - y‖ ^ 2 ≤ (1 - 4 * η ^ 2 * u ^ 2 * L ^ 2) * ‖θ - y‖ ^ 2 := by
    rw [ssConst_def]
    have hmul : 4 * η ^ 2 * u ^ 2 * L ^ 2 ≤ 4 * η ^ 2 * L ^ 2 := by
      calc 4 * η ^ 2 * u ^ 2 * L ^ 2 = (4 * η ^ 2 * L ^ 2) * u ^ 2 := by ring
        _ ≤ (4 * η ^ 2 * L ^ 2) * 1 := mul_le_mul_of_nonneg_left hu_sq (by positivity)
        _ = 4 * η ^ 2 * L ^ 2 := mul_one _
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  linarith

/-- Any iterate of `ssRampageSeq` remains in `X` when `θ₀ ∈ X`. -/
theorem ssRampageSeq_mem {X : Set E} (hne : X.Nonempty) (hcomp : IsComplete X)
    (hconv : Convex ℝ X) (F : E → E) (η : ℝ) (u : ℕ → ℝ) {θ₀ : E} (hθ₀ : θ₀ ∈ X) :
    ∀ t : ℕ, ssRampageSeq X hne hcomp hconv F η u θ₀ t ∈ X
  | 0 => hθ₀
  | t + 1 => by
    rw [ssRampageSeq_succ, ssRampageStep_apply]
    exact GameTheory.hilbertProjection_mem X hne hcomp hconv _

private lemma avg_inf_le_of_telescope {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {C D : ℝ} (hC : 0 < C) {g d : ℕ → Ω → ℝ} (k : ℕ)
    (hg_int : ∀ t : ℕ, Integrable (g t) P) (hd_int : ∀ t : ℕ, Integrable (d t) P)
    (hstep : ∀ t : ℕ, ∀ᵐ ω ∂P, d (t + 1) ω + C * g t ω ≤ d t ω)
    (h0 : ∫ ω, d 0 ω ∂P = D) (hd_nn : ∀ ω : Ω, 0 ≤ d (k + 1) ω) :
    (Finset.range (k + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩
      (fun l ↦ ∫ ω, g l ω ∂P) ≤
      ((k : ℝ) + 1)⁻¹ * ∑ l ∈ Finset.range (k + 1), ∫ ω, g l ω ∂P ∧
    ((k : ℝ) + 1)⁻¹ * ∑ l ∈ Finset.range (k + 1), ∫ ω, g l ω ∂P ≤
      D / (C * ((k : ℝ) + 1)) := by
  have hE_step : ∀ t : ℕ, C * ∫ ω, g t ω ∂P ≤ ∫ ω, d t ω ∂P - ∫ ω, d (t + 1) ω ∂P := by
    intro t
    have hadd : Integrable (fun ω ↦ d (t + 1) ω + C * g t ω) P :=
      (hd_int (t + 1)).add ((hg_int t).const_mul C)
    have hle := integral_mono_ae hadd (hd_int t) (hstep t)
    rw [integral_add (hd_int (t + 1)) ((hg_int t).const_mul C), integral_const_mul] at hle
    linarith
  have hsum_bd : C * ∑ l ∈ Finset.range (k + 1), ∫ ω, g l ω ∂P ≤ D := by
    have h1 : C * ∑ l ∈ Finset.range (k + 1), ∫ ω, g l ω ∂P =
        ∑ l ∈ Finset.range (k + 1), C * ∫ ω, g l ω ∂P := Finset.mul_sum _ _ _
    have h2 : ∑ l ∈ Finset.range (k + 1), C * ∫ ω, g l ω ∂P ≤
        ∑ l ∈ Finset.range (k + 1), (∫ ω, d l ω ∂P - ∫ ω, d (l + 1) ω ∂P) :=
      Finset.sum_le_sum fun l _ ↦ hE_step l
    have htel := Finset.sum_range_sub' (fun l ↦ ∫ ω, d l ω ∂P) (k + 1)
    have hk_nn : 0 ≤ ∫ ω, d (k + 1) ω ∂P := integral_nonneg hd_nn
    linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have havg_le : ((k : ℝ) + 1)⁻¹ * ∑ l ∈ Finset.range (k + 1), ∫ ω, g l ω ∂P ≤
      D / (C * ((k : ℝ) + 1)) := by
    rw [inv_mul_eq_div, div_le_div_iff₀ hk_pos (mul_pos hC hk_pos)]
    calc (∑ l ∈ Finset.range (k + 1), ∫ ω, g l ω ∂P) * (C * ((k : ℝ) + 1))
        = (C * ∑ l ∈ Finset.range (k + 1), ∫ ω, g l ω ∂P) * ((k : ℝ) + 1) := by ring
      _ ≤ D * ((k : ℝ) + 1) := mul_le_mul_of_nonneg_right hsum_bd hk_pos.le
  have hmin_le : (Finset.range (k + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩
        (fun l ↦ ∫ ω, g l ω ∂P) ≤
      ((k : ℝ) + 1)⁻¹ * ∑ l ∈ Finset.range (k + 1), ∫ ω, g l ω ∂P := by
    set m := (Finset.range (k + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩
      (fun l ↦ ∫ ω, g l ω ∂P)
    have hm_le : ∑ _l ∈ Finset.range (k + 1), m ≤
        ∑ l ∈ Finset.range (k + 1), ∫ ω, g l ω ∂P :=
      Finset.sum_le_sum fun l hl ↦ Finset.inf'_le _ hl
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hm_le
    rw [inv_mul_eq_div, le_div_iff₀ hk_pos]
    linarith
  exact ⟨hmin_le, havg_le⟩

/-- Expected `O(1/k)` projected-residual convergence of `ssRampageSeq` for any a.e.-measurable
step-size sequence `{u_i}` supported a.e. on `[0, 1]` (without requiring independence or a
uniform law). -/
theorem thm_cp_rmp_monotone_of_mem_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Set E} (hne : X.Nonempty) (hcomp : IsComplete X)
    (hconv : Convex ℝ X) {L : ℝ} {F : E → E} (hLip : IsLipschitzOp L F)
    (hMono : GameTheory.IsMonotoneOperatorOn X F) {θStar : E}
    (hSol : GameTheory.IsVariationalInequalitySol X F θStar) {θ₀ : E} (hθ₀ : θ₀ ∈ X)
    {η : ℝ} (hη0 : 0 < η) (hηL : η < 1 / (2 * L)) {u : ℕ → Ω → ℝ}
    (hmeas : ∀ i : ℕ, AEMeasurable (u i) P)
    (hu_mem : ∀ i : ℕ, ∀ᵐ ω ∂P, u i ω ∈ Icc (0 : ℝ) 1) (k : ℕ) :
    let θ := fun t ω ↦ ssRampageSeq X hne hcomp hconv F η (fun i ↦ u i ω) θ₀ t
    let y := fun t ω ↦ ssRampageMid X hne hcomp hconv F η (u t ω) (θ t ω)
    0 < ssConst L η ∧
      (∀ t : ℕ, Integrable (fun ω ↦ ‖θ t ω - y t ω‖ ^ 2) P) ∧
      (∀ t : ℕ, ∀ ω : Ω, θ t ω ∈ X) ∧
      (Finset.range (k + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩
        (fun l ↦ ∫ ω, ‖θ l ω - y l ω‖ ^ 2 ∂P) ≤
        ((k : ℝ) + 1)⁻¹ * ∑ l ∈ Finset.range (k + 1), ∫ ω, ‖θ l ω - y l ω‖ ^ 2 ∂P ∧
      ((k : ℝ) + 1)⁻¹ * ∑ l ∈ Finset.range (k + 1), ∫ ω, ‖θ l ω - y l ω‖ ^ 2 ∂P ≤
        ‖θ₀ - θStar‖ ^ 2 / (ssConst L η * ((k : ℝ) + 1)) := by
  intro θ y
  have hC_pos : 0 < ssConst L η := ssRampage_pos_const hLip.pos hη0 hηL
  have hprefix := continuous_ssRampagePrefix X hne hcomp hconv hLip.continuous η θ₀
  have hmid := continuous_ssRampageMid X hne hcomp hconv hLip.continuous η
  have hint_res : ∀ t : ℕ, Integrable (fun ω ↦ ‖θ t ω - y t ω‖ ^ 2) P := fun t ↦ by
    have hΦ : Continuous (fun p : (Fin t → ℝ) × ℝ ↦
        ‖ssRampagePrefix X hne hcomp hconv F η θ₀ t p.1 -
          ssRampageMid X hne hcomp hconv F η p.2
            (ssRampagePrefix X hne hcomp hconv F η θ₀ t p.1)‖ ^ 2) :=
      ((hprefix t).comp continuous_fst |>.sub
        (hmid.comp (continuous_snd.prodMk ((hprefix t).comp continuous_fst)))).norm.pow 2
    refine (integrable_comp_finPrefix_step_of_mem_Icc hmeas hu_mem hΦ).congr
      (ae_of_all P fun ω ↦ ?_)
    dsimp only [θ, y]
    rw [ssRampageSeq_eq_prefix]
  have hint_dist : ∀ t : ℕ, Integrable (fun ω ↦ ‖θ t ω - θStar‖ ^ 2) P := fun t ↦ by
    have hΨ : Continuous (fun x : Fin t → ℝ ↦
        ‖ssRampagePrefix X hne hcomp hconv F η θ₀ t x - θStar‖ ^ 2) :=
      ((hprefix t).sub continuous_const).norm.pow 2
    refine (integrable_comp_finPrefix_of_mem_Icc hmeas hu_mem hΨ).congr
      (ae_of_all P fun ω ↦ ?_)
    dsimp only [θ]
    rw [ssRampageSeq_eq_prefix]
  have hstep : ∀ t : ℕ, ∀ᵐ ω ∂P,
      ‖θ (t + 1) ω - θStar‖ ^ 2 + ssConst L η * ‖θ t ω - y t ω‖ ^ 2 ≤
        ‖θ t ω - θStar‖ ^ 2 := fun t ↦ by
    filter_upwards [hu_mem t] with ω huω
    have hs := ssRampage_step_sq_le hne hcomp hconv hLip hMono hSol hη0.le huω (θ t ω)
    change ‖θ (t + 1) ω - θStar‖ ^ 2 ≤
      ‖θ t ω - θStar‖ ^ 2 - ssConst L η * ‖θ t ω - y t ω‖ ^ 2 at hs
    linarith
  have htel := avg_inf_le_of_telescope (D := ‖θ₀ - θStar‖ ^ 2) hC_pos k hint_res hint_dist hstep
    (by simp [θ]) (fun _ ↦ sq_nonneg _)
  exact ⟨hC_pos, hint_res, fun t ω ↦ ssRampageSeq_mem hne hcomp hconv F η _ hθ₀ t, htel.1, htel.2⟩

/-- Expected `O(1/k)` projected-residual convergence of `ssRampageSeq` for `L`-Lipschitz
monotone variational inequalities over a nonempty complete convex set `X` when `0 < η < 1/(2 L)`. -/
theorem thm_cp_rmp_monotone {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Set E} (hne : X.Nonempty) (hcomp : IsComplete X)
    (hconv : Convex ℝ X) {L : ℝ} {F : E → E} (hLip : IsLipschitzOp L F)
    (hMono : GameTheory.IsMonotoneOperatorOn X F) {θStar : E}
    (hSol : GameTheory.IsVariationalInequalitySol X F θStar) {θ₀ : E} (hθ₀ : θ₀ ∈ X)
    {η : ℝ} (hη0 : 0 < η) (hηL : η < 1 / (2 * L)) {u : ℕ → Ω → ℝ}
    (hindep : iIndepFun u P)
    (hlaw : ∀ i : ℕ, HasLaw (u i) (TauCeti.Probability.uniformMeasure 0 1) P) (k : ℕ) :
    let θ := fun t ω ↦ ssRampageSeq X hne hcomp hconv F η (fun i ↦ u i ω) θ₀ t
    let y := fun t ω ↦ ssRampageMid X hne hcomp hconv F η (u t ω) (θ t ω)
    0 < ssConst L η ∧
      (∀ t : ℕ, Integrable (fun ω ↦ ‖θ t ω - y t ω‖ ^ 2) P) ∧
      (∀ t : ℕ, ∀ ω : Ω, θ t ω ∈ X) ∧
      (Finset.range (k + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩
        (fun l ↦ ∫ ω, ‖θ l ω - y l ω‖ ^ 2 ∂P) ≤
        ((k : ℝ) + 1)⁻¹ * ∑ l ∈ Finset.range (k + 1), ∫ ω, ‖θ l ω - y l ω‖ ^ 2 ∂P ∧
      ((k : ℝ) + 1)⁻¹ * ∑ l ∈ Finset.range (k + 1), ∫ ω, ‖θ l ω - y l ω‖ ^ 2 ∂P ≤
        ‖θ₀ - θStar‖ ^ 2 / (ssConst L η * ((k : ℝ) + 1)) := by
  intro θ y
  have hC_pos : 0 < ssConst L η := ssRampage_pos_const hLip.pos hη0 hηL
  have hprefix := continuous_ssRampagePrefix X hne hcomp hconv hLip.continuous η θ₀
  have hmid := continuous_ssRampageMid X hne hcomp hconv hLip.continuous η
  have hint_res : ∀ t : ℕ, Integrable (fun ω ↦ ‖θ t ω - y t ω‖ ^ 2) P := fun t ↦ by
    have hΦ : Continuous (fun p : (Fin t → ℝ) × ℝ ↦
        ‖ssRampagePrefix X hne hcomp hconv F η θ₀ t p.1 -
          ssRampageMid X hne hcomp hconv F η p.2
            (ssRampagePrefix X hne hcomp hconv F η θ₀ t p.1)‖ ^ 2) :=
      ((hprefix t).comp continuous_fst |>.sub
        (hmid.comp (continuous_snd.prodMk ((hprefix t).comp continuous_fst)))).norm.pow 2
    refine (integral_comp_finPrefix_step hindep hlaw t hΦ).1.congr (ae_of_all P fun ω ↦ ?_)
    dsimp only [θ, y]
    rw [ssRampageSeq_eq_prefix]
  have hint_dist : ∀ t : ℕ, Integrable (fun ω ↦ ‖θ t ω - θStar‖ ^ 2) P := fun t ↦ by
    have hΨ : Continuous (fun x : Fin t → ℝ ↦
        ‖ssRampagePrefix X hne hcomp hconv F η θ₀ t x - θStar‖ ^ 2) :=
      ((hprefix t).sub continuous_const).norm.pow 2
    refine (integrable_comp_finPrefix hindep hlaw hΨ).congr (ae_of_all P fun ω ↦ ?_)
    dsimp only [θ]
    rw [ssRampageSeq_eq_prefix]
  have hstep : ∀ t : ℕ, ∀ᵐ ω ∂P,
      ‖θ (t + 1) ω - θStar‖ ^ 2 + ssConst L η * ‖θ t ω - y t ω‖ ^ 2 ≤
        ‖θ t ω - θStar‖ ^ 2 := fun t ↦ by
    filter_upwards [ae_mem_Icc_of_hasLaw_uniformMeasure (hlaw t)] with ω huω
    have hs := ssRampage_step_sq_le hne hcomp hconv hLip hMono hSol hη0.le huω (θ t ω)
    change ‖θ (t + 1) ω - θStar‖ ^ 2 ≤
      ‖θ t ω - θStar‖ ^ 2 - ssConst L η * ‖θ t ω - y t ω‖ ^ 2 at hs
    linarith
  have htel := avg_inf_le_of_telescope (D := ‖θ₀ - θStar‖ ^ 2) hC_pos k hint_res hint_dist hstep
    (by simp [θ]) (fun _ ↦ sq_nonneg _)
  exact ⟨hC_pos, hint_res, fun t ω ↦ ssRampageSeq_mem hne hcomp hconv F η _ hθ₀ t, htel.1, htel.2⟩

/-- Sharp `O(1/√k)` expected restricted gap bound at the expected best iterate of
`ssRampageSeq`, obtained via `norm_sub_hilbertProjection_mono` and `restrictedGap_le` evaluated at
deterministic step size `η`. -/
theorem cor_cp_rmp_gap {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X B : Set E} (hne : X.Nonempty) (hcomp : IsComplete X) (hconv : Convex ℝ X)
    (hBX : B ⊆ X) (hBne : B.Nonempty) {L : ℝ} {F : E → E} (hLip : IsLipschitzOp L F)
    (hMono : GameTheory.IsMonotoneOperatorOn X F) {θStar : E}
    (hSol : GameTheory.IsVariationalInequalitySol X F θStar) {θ₀ : E} (hθ₀ : θ₀ ∈ X)
    {η : ℝ} (hη0 : 0 < η) (hηL : η < 1 / (2 * L)) {u : ℕ → Ω → ℝ}
    (hindep : iIndepFun u P)
    (hlaw : ∀ i : ℕ, HasLaw (u i) (TauCeti.Probability.uniformMeasure 0 1) P) (k : ℕ)
    {G_B D_B : ℝ}
    (hGB : ∀ l ≤ k, ∀ᵐ ω ∂P,
      ‖F (ssRampageSeq X hne hcomp hconv F η (fun i ↦ u i ω) θ₀ l)‖ ≤ G_B)
    (hDB : ∀ l ≤ k, ∀ᵐ ω ∂P, ∀ v ∈ B,
      ‖ssRampageSeq X hne hcomp hconv F η (fun i ↦ u i ω) θ₀ l - v‖ ≤ D_B)
    {lStar : ℕ} (hlStar : lStar ≤ k)
    (hmin : ∀ l ≤ k,
      ∫ ω, ‖ssRampageSeq X hne hcomp hconv F η (fun i ↦ u i ω) θ₀ lStar -
        ssRampageMid X hne hcomp hconv F η (u lStar ω)
          (ssRampageSeq X hne hcomp hconv F η (fun i ↦ u i ω) θ₀ lStar)‖ ^ 2 ∂P ≤
      ∫ ω, ‖ssRampageSeq X hne hcomp hconv F η (fun i ↦ u i ω) θ₀ l -
        ssRampageMid X hne hcomp hconv F η (u l ω)
          (ssRampageSeq X hne hcomp hconv F η (fun i ↦ u i ω) θ₀ l)‖ ^ 2 ∂P) :
    let θ := fun t ω ↦ ssRampageSeq X hne hcomp hconv F η (fun i ↦ u i ω) θ₀ t
    ∫ ω, restrictedGap F B (θ lStar ω) ∂P ≤
      (G_B + D_B / η) * Real.sqrt 2 * ‖θ₀ - θStar‖ /
        Real.sqrt (ssConst L η * ((k : ℝ) + 1)) := by
  intro θ
  set y : ℕ → Ω → E := fun t ω ↦ ssRampageMid X hne hcomp hconv F η (u t ω) (θ t ω)
  set r : E → E := fun z ↦ z - GameTheory.hilbertProjection X hne hcomp hconv (z - η • F z)
  have hmain := thm_cp_rmp_monotone hne hcomp hconv hLip hMono hSol hθ₀ hη0 hηL hindep hlaw k
  have hmin_rate : ∫ ω, ‖θ lStar ω - y lStar ω‖ ^ 2 ∂P ≤
      ‖θ₀ - θStar‖ ^ 2 / (ssConst L η * ((k : ℝ) + 1)) := by
    have hinf_le : (Finset.range (k + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩
          (fun l ↦ ∫ ω, ‖θ l ω - y l ω‖ ^ 2 ∂P) ≤
        ‖θ₀ - θStar‖ ^ 2 / (ssConst L η * ((k : ℝ) + 1)) :=
      hmain.2.2.2.1.trans hmain.2.2.2.2
    have hle_inf : ∫ ω, ‖θ lStar ω - y lStar ω‖ ^ 2 ∂P ≤
        (Finset.range (k + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩
          (fun l ↦ ∫ ω, ‖θ l ω - y l ω‖ ^ 2 ∂P) :=
      (Finset.le_inf'_iff _ _).mpr fun l hl ↦
        hmin l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))
    exact hle_inf.trans hinf_le
  have hpt_half : ∀ z : E, (1 / 2 : ℝ) * ‖r z‖ ^ 2 ≤
      ∫ s in (0 : ℝ)..1, ‖z - ssRampageMid X hne hcomp hconv F η s z‖ ^ 2 := by
    intro z
    have hcont_s : Continuous (fun s : ℝ ↦ ‖z - ssRampageMid X hne hcomp hconv F η s z‖ ^ 2) := by
      have hm := continuous_ssRampageMid X hne hcomp hconv hLip.continuous η
      exact (continuous_const.sub (hm.comp (continuous_id.prodMk continuous_const))).norm.pow 2
    have hi1 := hcont_s.intervalIntegrable (μ := volume) 0 (1 / 2 : ℝ)
    have hi2 := hcont_s.intervalIntegrable (μ := volume) (1 / 2 : ℝ) 1
    have h01 : 0 ≤ ∫ s in (0 : ℝ)..(1 / 2 : ℝ),
        ‖z - ssRampageMid X hne hcomp hconv F η s z‖ ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
    have hmono_s : ∀ s ∈ Set.Icc (1 / 2 : ℝ) 1,
        ‖r z‖ ^ 2 ≤ ‖z - ssRampageMid X hne hcomp hconv F η s z‖ ^ 2 := by
      intro s hs
      have hmono := norm_sub_hilbertProjection_mono hne hcomp hconv F z hη0
        (show η ≤ 2 * η * s by nlinarith [hs.1])
      have heq_mid : ssRampageMid X hne hcomp hconv F η s z =
          GameTheory.hilbertProjection X hne hcomp hconv (z - (2 * η * s) • F z) := rfl
      rw [← heq_mid] at hmono
      exact pow_le_pow_left₀ (norm_nonneg _) hmono 2
    have h12 : (1 / 2 : ℝ) * ‖r z‖ ^ 2 ≤ ∫ s in (1 / 2 : ℝ)..1,
        ‖z - ssRampageMid X hne hcomp hconv F η s z‖ ^ 2 := by
      have hi := intervalIntegral.integral_mono_on (by norm_num : (1 / 2 : ℝ) ≤ 1)
        (intervalIntegrable_const (μ := volume)) hi2 hmono_s
      rw [intervalIntegral.integral_const, smul_eq_mul] at hi
      linarith
    have hadd := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    linarith
  have hprefix := continuous_ssRampagePrefix X hne hcomp hconv hLip.continuous η θ₀
  have hmid := continuous_ssRampageMid X hne hcomp hconv hLip.continuous η
  have hΦ_cont : Continuous (fun p : (Fin lStar → ℝ) × ℝ ↦
      ‖ssRampagePrefix X hne hcomp hconv F η θ₀ lStar p.1 -
        ssRampageMid X hne hcomp hconv F η p.2
          (ssRampagePrefix X hne hcomp hconv F η θ₀ lStar p.1)‖ ^ 2) :=
    ((hprefix lStar).comp continuous_fst |>.sub
      (hmid.comp (continuous_snd.prodMk ((hprefix lStar).comp continuous_fst)))).norm.pow 2
  have hfub := integral_comp_finPrefix_step hindep hlaw lStar hΦ_cont
  have hfub_eq : ∫ ω, (∫ s in (0 : ℝ)..1,
        ‖θ lStar ω - ssRampageMid X hne hcomp hconv F η s (θ lStar ω)‖ ^ 2) ∂P =
      ∫ ω, ‖θ lStar ω - y lStar ω‖ ^ 2 ∂P := by
    have hL : (fun ω ↦ ∫ s in (0 : ℝ)..1,
          ‖θ lStar ω - ssRampageMid X hne hcomp hconv F η s (θ lStar ω)‖ ^ 2) =
        fun ω ↦ ∫ s in (0 : ℝ)..1, ‖ssRampagePrefix X hne hcomp hconv F η θ₀ lStar
            (fun i : Fin lStar ↦ u i.1 ω) -
          ssRampageMid X hne hcomp hconv F η s (ssRampagePrefix X hne hcomp hconv F η θ₀ lStar
            (fun i : Fin lStar ↦ u i.1 ω))‖ ^ 2 := by
      funext ω
      simp only [θ, ssRampageSeq_eq_prefix]
    have hR : (fun ω ↦ ‖θ lStar ω - y lStar ω‖ ^ 2) =
        fun ω ↦ ‖ssRampagePrefix X hne hcomp hconv F η θ₀ lStar
            (fun i : Fin lStar ↦ u i.1 ω) -
          ssRampageMid X hne hcomp hconv F η (u lStar ω)
            (ssRampagePrefix X hne hcomp hconv F η θ₀ lStar
              (fun i : Fin lStar ↦ u i.1 ω))‖ ^ 2 := by
      funext ω
      simp only [y, θ, ssRampageSeq_eq_prefix]
    rw [hL, hR, hfub.2.2]
  have hr_cont : Continuous r :=
    continuous_id.sub ((GameTheory.continuous_hilbertProjection X hne hcomp hconv).comp
      (continuous_id.sub (continuous_const.smul hLip.continuous)))
  have hint_r : Integrable (fun ω ↦ ‖r (θ lStar ω)‖) P := by
    have h := integrable_comp_finPrefix hindep hlaw ((hr_cont.comp (hprefix lStar)).norm)
    refine h.congr (ae_of_all P fun ω ↦ ?_)
    dsimp only [Function.comp_def, θ]
    rw [ssRampageSeq_eq_prefix]
  have hint_r2 : Integrable (fun ω ↦ ‖r (θ lStar ω)‖ ^ 2) P := by
    have h := integrable_comp_finPrefix hindep hlaw ((hr_cont.comp (hprefix lStar)).norm.pow 2)
    refine h.congr (ae_of_all P fun ω ↦ ?_)
    dsimp only [Function.comp_def, Pi.pow_apply, θ]
    rw [ssRampageSeq_eq_prefix]
  have hint_s : Integrable (fun ω ↦ ∫ s in (0 : ℝ)..1,
      ‖θ lStar ω - ssRampageMid X hne hcomp hconv F η s (θ lStar ω)‖ ^ 2) P := by
    refine hfub.2.1.congr (ae_of_all P fun ω ↦ ?_)
    simp only [θ, ssRampageSeq_eq_prefix]
  have hr2_le : ∫ ω, ‖r (θ lStar ω)‖ ^ 2 ∂P ≤
      2 * (‖θ₀ - θStar‖ ^ 2 / (ssConst L η * ((k : ℝ) + 1))) := by
    have hle := integral_mono (hint_r2.const_mul (1 / 2 : ℝ)) hint_s fun ω ↦ hpt_half (θ lStar ω)
    rw [integral_const_mul, hfub_eq] at hle
    linarith
  have hr_sq_le : (∫ ω, ‖r (θ lStar ω)‖ ∂P) ^ 2 ≤
      2 * ‖θ₀ - θStar‖ ^ 2 / (ssConst L η * ((k : ℝ) + 1)) := by
    have hcs := sq_integral_le_integral_sq hint_r hint_r2
    linarith [show 2 * (‖θ₀ - θStar‖ ^ 2 / (ssConst L η * ((k : ℝ) + 1))) =
      2 * ‖θ₀ - θStar‖ ^ 2 / (ssConst L η * ((k : ℝ) + 1)) by ring]
  have hr_le : ∫ ω, ‖r (θ lStar ω)‖ ∂P ≤
      Real.sqrt 2 * ‖θ₀ - θStar‖ / Real.sqrt (ssConst L η * ((k : ℝ) + 1)) := by
    have hs := Real.le_sqrt_of_sq_le hr_sq_le
    have heq_sqrt : Real.sqrt (2 * ‖θ₀ - θStar‖ ^ 2 / (ssConst L η * ((k : ℝ) + 1))) =
        Real.sqrt 2 * ‖θ₀ - θStar‖ / Real.sqrt (ssConst L η * ((k : ℝ) + 1)) := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul zero_le_two,
        Real.sqrt_sq (norm_nonneg _)]
    exact hs.trans_eq heq_sqrt
  have hBbdd : ∃ R : ℝ, ∀ v ∈ B, ‖v‖ ≤ R := by
    obtain ⟨ω₀, hω₀⟩ := (hDB lStar hlStar).exists
    refine ⟨‖θ lStar ω₀‖ + D_B, fun v hv ↦ ?_⟩
    have h1 : ‖v‖ = ‖θ lStar ω₀ - (θ lStar ω₀ - v)‖ := by congr 1; abel
    rw [h1]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl (hω₀ v hv))
  have hGB_nn : 0 ≤ G_B := by
    obtain ⟨ω₀, hω₀⟩ := (hGB lStar hlStar).exists
    exact (norm_nonneg _).trans hω₀
  have hDB_nn : 0 ≤ D_B := by
    obtain ⟨ω₀, hω₀⟩ := (hDB lStar hlStar).exists
    obtain ⟨v₀, hv₀⟩ := hBne
    exact (norm_nonneg _).trans (hω₀ v₀ hv₀)
  have hint_gap : Integrable (fun ω ↦ restrictedGap F B (θ lStar ω)) P := by
    have hcont_g := continuous_restrictedGap_of_bdd hBne hBbdd hLip.continuous
    have h := integrable_comp_finPrefix hindep hlaw (hcont_g.comp (hprefix lStar))
    refine h.congr (ae_of_all P fun ω ↦ ?_)
    dsimp only [Function.comp_def, θ]
    rw [ssRampageSeq_eq_prefix]
  have hae_gap : ∀ᵐ ω ∂P,
      restrictedGap F B (θ lStar ω) ≤ ‖r (θ lStar ω)‖ * (G_B + D_B / η) := by
    filter_upwards [hGB lStar hlStar, hDB lStar hlStar] with ω hGω hDω
    have hBdd_pt : BddAbove ((fun v ↦ ‖θ lStar ω - v‖) '' B) := by
      refine ⟨D_B, ?_⟩
      rintro _ ⟨v, hv, rfl⟩
      exact hDω v hv
    have hlem := restrictedGap_le hne hcomp hconv hBX hBne (F := F) hη0 (θ lStar ω) hBdd_pt
    have hsup_le : sSup ((fun v ↦ ‖θ lStar ω - v‖) '' B) ≤ D_B :=
      csSup_le (hBne.image _) (by rintro _ ⟨v, hv, rfl⟩; exact hDω v hv)
    have hfac : ‖F (θ lStar ω)‖ + η⁻¹ * sSup ((fun v ↦ ‖θ lStar ω - v‖) '' B) ≤
        G_B + D_B / η := by
      have hi : η⁻¹ * sSup ((fun v ↦ ‖θ lStar ω - v‖) '' B) ≤ D_B / η := by
        calc η⁻¹ * sSup ((fun v ↦ ‖θ lStar ω - v‖) '' B)
            ≤ η⁻¹ * D_B := mul_le_mul_of_nonneg_left hsup_le (inv_nonneg.mpr hη0.le)
          _ = D_B / η := inv_mul_eq_div η D_B
      linarith
    exact hlem.trans (mul_le_mul_of_nonneg_left hfac (norm_nonneg _))
  have hE_gap : ∫ ω, restrictedGap F B (θ lStar ω) ∂P ≤
      (∫ ω, ‖r (θ lStar ω)‖ ∂P) * (G_B + D_B / η) := by
    have hle := integral_mono_ae hint_gap (hint_r.mul_const (G_B + D_B / η)) hae_gap
    simpa only [integral_mul_const] using hle
  have hGD_nn : 0 ≤ G_B + D_B / η := add_nonneg hGB_nn (div_nonneg hDB_nn hη0.le)
  calc ∫ ω, restrictedGap F B (θ lStar ω) ∂P
      ≤ (∫ ω, ‖r (θ lStar ω)‖ ∂P) * (G_B + D_B / η) := hE_gap
    _ ≤ (Real.sqrt 2 * ‖θ₀ - θStar‖ / Real.sqrt (ssConst L η * ((k : ℝ) + 1))) *
          (G_B + D_B / η) :=
        mul_le_mul_of_nonneg_right hr_le hGD_nn
    _ = (G_B + D_B / η) * Real.sqrt 2 * ‖θ₀ - θStar‖ /
          Real.sqrt (ssConst L η * ((k : ℝ) + 1)) := by ring

/-- Expected `O(1/√k)` restricted gap bound at the expected best iterate of `ssRampageSeq`
for any independent step-size sequence `{u_i}` supported a.e. on `[δ, 1]` (`δ ∈ (0, 1]`),
evaluating `restrictedGap_le` at the realized step size `2 η u_{l*}` via
`norm_sub_hilbertProjection_mono` and Chebyshev association. -/
theorem cor_cp_rmp_gap_of_mem_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X B : Set E} (hne : X.Nonempty) (hcomp : IsComplete X)
    (hconv : Convex ℝ X) (hBX : B ⊆ X) (hBne : B.Nonempty) {L : ℝ} {F : E → E}
    (hLip : IsLipschitzOp L F) (hMono : GameTheory.IsMonotoneOperatorOn X F) {θStar : E}
    (hSol : GameTheory.IsVariationalInequalitySol X F θStar) {θ₀ : E} (hθ₀ : θ₀ ∈ X)
    {η : ℝ} (hη0 : 0 < η) (hηL : η < 1 / (2 * L)) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {u : ℕ → Ω → ℝ} (hindep : iIndepFun u P) (hmeas : ∀ i : ℕ, AEMeasurable (u i) P)
    (hu_mem : ∀ i : ℕ, ∀ᵐ ω ∂P, u i ω ∈ Icc δ 1) (k : ℕ) {G_B D_B : ℝ}
    (hGB : ∀ l ≤ k, ∀ᵐ ω ∂P,
      ‖F (ssRampageSeq X hne hcomp hconv F η (fun i ↦ u i ω) θ₀ l)‖ ≤ G_B)
    (hDB : ∀ l ≤ k, ∀ᵐ ω ∂P, ∀ v ∈ B,
      ‖ssRampageSeq X hne hcomp hconv F η (fun i ↦ u i ω) θ₀ l - v‖ ≤ D_B)
    {lStar : ℕ} (hlStar : lStar ≤ k)
    (hmin : ∀ l ≤ k,
      ∫ ω, ‖ssRampageSeq X hne hcomp hconv F η (fun i ↦ u i ω) θ₀ lStar -
        ssRampageMid X hne hcomp hconv F η (u lStar ω)
          (ssRampageSeq X hne hcomp hconv F η (fun i ↦ u i ω) θ₀ lStar)‖ ^ 2 ∂P ≤
      ∫ ω, ‖ssRampageSeq X hne hcomp hconv F η (fun i ↦ u i ω) θ₀ l -
        ssRampageMid X hne hcomp hconv F η (u l ω)
          (ssRampageSeq X hne hcomp hconv F η (fun i ↦ u i ω) θ₀ l)‖ ^ 2 ∂P) :
    let θ := fun t ω ↦ ssRampageSeq X hne hcomp hconv F η (fun i ↦ u i ω) θ₀ t
    ∫ ω, restrictedGap F B (θ lStar ω) ∂P ≤
      ∫ ω, (G_B + D_B / (2 * η * u lStar ω)) *
        (‖θ₀ - θStar‖ / Real.sqrt (ssConst L η * ((k : ℝ) + 1))) ∂P := by
  intro θ
  set y : ℕ → Ω → E := fun t ω ↦ ssRampageMid X hne hcomp hconv F η (u t ω) (θ t ω)
  have hu01 : ∀ i : ℕ, ∀ᵐ ω ∂P, u i ω ∈ Icc (0 : ℝ) 1 :=
    fun i ↦ (hu_mem i).mono fun _ h ↦ ⟨hδ0.le.trans h.1, h.2⟩
  have hmain := thm_cp_rmp_monotone_of_mem_Icc hne hcomp hconv hLip hMono hSol hθ₀ hη0 hηL hmeas
    hu01 k
  have hBbdd : ∃ R : ℝ, ∀ v ∈ B, ‖v‖ ≤ R := by
    obtain ⟨ω₀, hω₀⟩ := (hDB lStar hlStar).exists
    refine ⟨‖θ lStar ω₀‖ + D_B, fun v hv ↦ ?_⟩
    rw [show ‖v‖ = ‖θ lStar ω₀ - (θ lStar ω₀ - v)‖ by congr 1; abel]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl (hω₀ v hv))
  have hGB_nn : 0 ≤ G_B := by
    obtain ⟨ω₀, hω₀⟩ := (hGB lStar hlStar).exists
    exact (norm_nonneg _).trans hω₀
  have hDB_nn : 0 ≤ D_B := by
    obtain ⟨ω₀, hω₀⟩ := (hDB lStar hlStar).exists
    obtain ⟨v₀, hv₀⟩ := hBne
    exact (norm_nonneg _).trans (hω₀ v₀ hv₀)
  let g_cont : ℝ → ℝ := fun s ↦ G_B + D_B / (2 * η * max s δ)
  have hg_cont : Continuous g_cont := by
    refine continuous_const.add (continuous_const.div
      (continuous_const.mul (continuous_id.max continuous_const)) fun s ↦ ?_)
    positivity
  have hg_nn : ∀ s : ℝ, 0 ≤ g_cont s := fun s ↦ by
    exact add_nonneg hGB_nn (div_nonneg hDB_nn (by positivity))
  have hg_anti : AntitoneOn g_cont (Icc δ 1) := by
    intro s hs t ht hst
    dsimp only [g_cont]
    rw [max_eq_left hs.1, max_eq_left ht.1]
    have hs_pos : 0 < 2 * η * s := mul_pos (mul_pos two_pos hη0) (hδ0.trans_le hs.1)
    exact add_le_add_right (div_le_div_of_nonneg_left hDB_nn hs_pos (by nlinarith)) _
  have hg_eq : ∀ s ∈ Icc δ 1, g_cont s = G_B + D_B / (2 * η * s) := fun s hs ↦ by
    simp only [g_cont, max_eq_left hs.1]
  have hprefix := continuous_ssRampagePrefix X hne hcomp hconv hLip.continuous η θ₀
  have hmid := continuous_ssRampageMid X hne hcomp hconv hLip.continuous η
  let res : (Fin lStar → ℝ) → ℝ → ℝ := fun x s ↦
    ‖ssRampagePrefix X hne hcomp hconv F η θ₀ lStar x -
      ssRampageMid X hne hcomp hconv F η s
        (ssRampagePrefix X hne hcomp hconv F η θ₀ lStar x)‖
  have hres_cont : Continuous (fun p : (Fin lStar → ℝ) × ℝ ↦ res p.1 p.2) :=
    ((hprefix lStar).comp continuous_fst |>.sub
      (hmid.comp (continuous_snd.prodMk ((hprefix lStar).comp continuous_fst)))).norm
  have hrg_cont : Continuous (fun p : (Fin lStar → ℝ) × ℝ ↦ res p.1 p.2 * g_cont p.2) :=
    hres_cont.mul (hg_cont.comp continuous_snd)
  have hres_mono : ∀ x : Fin lStar → ℝ, MonotoneOn (res x) (Icc δ 1) := by
    intro x s hs t _ht hst
    have hs_pos : 0 < 2 * η * s := mul_pos (mul_pos two_pos hη0) (hδ0.trans_le hs.1)
    exact norm_sub_hilbertProjection_mono hne hcomp hconv F
      (ssRampagePrefix X hne hcomp hconv F η θ₀ lStar x) hs_pos (by nlinarith)
  have hint_gap : Integrable (fun ω ↦ restrictedGap F B (θ lStar ω)) P := by
    have hcont_g := continuous_restrictedGap_of_bdd hBne hBbdd hLip.continuous
    refine (integrable_comp_finPrefix_of_mem_Icc hmeas hu_mem
      (hcont_g.comp (hprefix lStar))).congr (ae_of_all P fun ω ↦ ?_)
    dsimp only [Function.comp_def, θ]
    rw [ssRampageSeq_eq_prefix]
  have hint_res : Integrable (fun ω ↦ ‖θ lStar ω - y lStar ω‖) P := by
    refine (integrable_comp_finPrefix_step_of_mem_Icc hmeas hu_mem hres_cont).congr
      (ae_of_all P fun ω ↦ ?_)
    dsimp only [res, y, θ]
    rw [ssRampageSeq_eq_prefix]
  have hint_res_g : Integrable (fun ω ↦ ‖θ lStar ω - y lStar ω‖ * g_cont (u lStar ω)) P := by
    refine (integrable_comp_finPrefix_step_of_mem_Icc hmeas hu_mem hrg_cont).congr
      (ae_of_all P fun ω ↦ ?_)
    dsimp only [res, y, θ]
    rw [ssRampageSeq_eq_prefix]
  have hae_gap : ∀ᵐ ω ∂P,
      restrictedGap F B (θ lStar ω) ≤ ‖θ lStar ω - y lStar ω‖ * g_cont (u lStar ω) := by
    filter_upwards [hGB lStar hlStar, hDB lStar hlStar, hu_mem lStar] with ω hGω hDω huω
    have hu_pos : 0 < 2 * η * u lStar ω := mul_pos (mul_pos two_pos hη0) (hδ0.trans_le huω.1)
    have hBdd_pt : BddAbove ((fun v ↦ ‖θ lStar ω - v‖) '' B) :=
      ⟨D_B, by rintro _ ⟨v, hv, rfl⟩; exact hDω v hv⟩
    have hlem := restrictedGap_le hne hcomp hconv hBX hBne (F := F) hu_pos (θ lStar ω) hBdd_pt
    have hy_eq : ssRampageMid X hne hcomp hconv F η (u lStar ω) (θ lStar ω) =
        GameTheory.hilbertProjection X hne hcomp hconv
          (θ lStar ω - (2 * η * u lStar ω) • F (θ lStar ω)) := rfl
    rw [← hy_eq] at hlem
    have hsup_le : sSup ((fun v ↦ ‖θ lStar ω - v‖) '' B) ≤ D_B :=
      csSup_le (hBne.image _) (by rintro _ ⟨v, hv, rfl⟩; exact hDω v hv)
    have hfac : ‖F (θ lStar ω)‖ + (2 * η * u lStar ω)⁻¹ *
          sSup ((fun v ↦ ‖θ lStar ω - v‖) '' B) ≤ g_cont (u lStar ω) := by
      rw [hg_eq _ huω]
      have hi : (2 * η * u lStar ω)⁻¹ * sSup ((fun v ↦ ‖θ lStar ω - v‖) '' B) ≤
          D_B / (2 * η * u lStar ω) := by
        calc (2 * η * u lStar ω)⁻¹ * sSup ((fun v ↦ ‖θ lStar ω - v‖) '' B)
            ≤ (2 * η * u lStar ω)⁻¹ * D_B :=
              mul_le_mul_of_nonneg_left hsup_le (inv_nonneg.mpr hu_pos.le)
          _ = D_B / (2 * η * u lStar ω) := inv_mul_eq_div (2 * η * u lStar ω) D_B
      linarith
    exact hlem.trans (mul_le_mul_of_nonneg_left hfac (norm_nonneg _))
  have hE_gap_le : ∫ ω, restrictedGap F B (θ lStar ω) ∂P ≤
      ∫ ω, ‖θ lStar ω - y lStar ω‖ * g_cont (u lStar ω) ∂P :=
    integral_mono_ae hint_gap hint_res_g hae_gap
  let v : ℕ → Ω → ℝ := fun i ↦ (hmeas i).mk (u i)
  have hv_meas : ∀ i : ℕ, Measurable (v i) := fun i ↦ (hmeas i).measurable_mk
  have hu_v : ∀ i : ℕ, u i =ᵐ[P] v i := fun i ↦ (hmeas i).ae_eq_mk
  have hv_indep : iIndepFun v P := (iIndepFun_congr hu_v).mp hindep
  have hv_mem : ∀ i : ℕ, ∀ᵐ ω ∂P, v i ω ∈ Icc δ 1 := fun i ↦ by
    filter_upwards [hu_mem i, hu_v i] with ω h1 h2; rwa [← h2]
  let X_pref : Ω → (Fin lStar → ℝ) := fun ω i ↦ v i.1 ω
  have hX_meas : Measurable X_pref := measurable_pi_iff.mpr fun i ↦ hv_meas i.1
  have hXY_indep : X_pref ⟂ᵢ[P] v lStar := indepFun_finPrefix_of_iIndepFun hv_indep hv_meas lStar
  have hXY_meas : Measurable (fun ω ↦ (X_pref ω, v lStar ω)) := hX_meas.prodMk (hv_meas lStar)
  have hmap : P.map (fun ω ↦ (X_pref ω, v lStar ω)) = (P.map X_pref).prod (P.map (v lStar)) :=
    hXY_indep.map_prod_eq_prod_map_map hX_meas.aemeasurable (hv_meas lStar).aemeasurable
  have hfin_ae : ∀ᵐ ω ∂P, (fun i : Fin lStar ↦ u i.1 ω) = X_pref ω :=
    (ae_all_iff.mpr fun i : Fin lStar ↦ hu_v i.1).mono fun _ h ↦ funext h
  have h_uv_res_g : (fun ω ↦ ‖θ lStar ω - y lStar ω‖ * g_cont (u lStar ω)) =ᵐ[P]
      fun ω ↦ res (X_pref ω) (v lStar ω) * g_cont (v lStar ω) := by
    filter_upwards [hfin_ae, hu_v lStar] with ω hω1 hω2
    dsimp only [res, y, θ]
    rw [ssRampageSeq_eq_prefix, hω1, hω2]
  have h_uv_res : (fun ω ↦ ‖θ lStar ω - y lStar ω‖) =ᵐ[P]
      fun ω ↦ res (X_pref ω) (v lStar ω) := by
    filter_upwards [hfin_ae, hu_v lStar] with ω hω1 hω2
    dsimp only [res, y, θ]
    rw [ssRampageSeq_eq_prefix, hω1, hω2]
  have hint_prod_rg : Integrable (fun p : (Fin lStar → ℝ) × ℝ ↦ res p.1 p.2 * g_cont p.2)
      ((P.map X_pref).prod (P.map (v lStar))) := by
    rw [← hmap]
    exact (integrable_map_measure hrg_cont.aestronglyMeasurable
      hXY_meas.aemeasurable).mpr (hint_res_g.congr h_uv_res_g)
  have hint_prod_r : Integrable (fun p : (Fin lStar → ℝ) × ℝ ↦ res p.1 p.2)
      ((P.map X_pref).prod (P.map (v lStar))) := by
    rw [← hmap]
    exact (integrable_map_measure hres_cont.aestronglyMeasurable
      hXY_meas.aemeasurable).mpr (hint_res.congr h_uv_res)
  have hv_last_mem : ∀ᵐ s ∂(P.map (v lStar)), s ∈ Icc δ 1 :=
    (ae_map_iff (hv_meas lStar).aemeasurable measurableSet_Icc).mpr (hv_mem lStar)
  have hcheb : ∀ x : Fin lStar → ℝ,
      ∫ s, res x s * g_cont s ∂(P.map (v lStar)) ≤
        (∫ s, res x s ∂(P.map (v lStar))) * (∫ t, g_cont t ∂(P.map (v lStar))) :=
    fun x ↦ integral_mul_le_mul_integral_of_monotoneOn_antitoneOn hδ1 hv_last_mem
      (hres_cont.comp (continuous_const.prodMk continuous_id)) hg_cont (hres_mono x) hg_anti
  have hE_cheb : ∫ x, (∫ s, res x s * g_cont s ∂(P.map (v lStar))) ∂(P.map X_pref) ≤
      (∫ x, (∫ s, res x s ∂(P.map (v lStar))) ∂(P.map X_pref)) *
        (∫ t, g_cont t ∂(P.map (v lStar))) := by
    have hle := integral_mono hint_prod_rg.integral_prod_left
      (hint_prod_r.integral_prod_left.mul_const _) hcheb
    simpa only [integral_mul_const] using hle
  have hLHS_eq : ∫ ω, ‖θ lStar ω - y lStar ω‖ * g_cont (u lStar ω) ∂P =
      ∫ x, (∫ s, res x s * g_cont s ∂(P.map (v lStar))) ∂(P.map X_pref) := by
    rw [integral_congr_ae h_uv_res_g, ← integral_prod _ hint_prod_rg, ← hmap]
    exact (integral_map hXY_meas.aemeasurable hrg_cont.aestronglyMeasurable).symm
  have hRHS1_eq : ∫ ω, ‖θ lStar ω - y lStar ω‖ ∂P =
      ∫ x, (∫ s, res x s ∂(P.map (v lStar))) ∂(P.map X_pref) := by
    rw [integral_congr_ae h_uv_res, ← integral_prod _ hint_prod_r, ← hmap]
    exact (integral_map hXY_meas.aemeasurable hres_cont.aestronglyMeasurable).symm
  have hRHS2_eq : ∫ ω, g_cont (u lStar ω) ∂P = ∫ t, g_cont t ∂(P.map (v lStar)) := by
    rw [integral_congr_ae ((hu_v lStar).mono fun _ h ↦ congrArg g_cont h)]
    exact (integral_map (hv_meas lStar).aemeasurable hg_cont.aestronglyMeasurable).symm
  have hdecouple : ∫ ω, restrictedGap F B (θ lStar ω) ∂P ≤
      (∫ ω, ‖θ lStar ω - y lStar ω‖ ∂P) * (∫ ω, g_cont (u lStar ω) ∂P) := by
    rw [← hLHS_eq, ← hRHS1_eq, ← hRHS2_eq] at hE_cheb
    exact hE_gap_le.trans hE_cheb
  have hmin_rate : ∫ ω, ‖θ lStar ω - y lStar ω‖ ^ 2 ∂P ≤
      ‖θ₀ - θStar‖ ^ 2 / (ssConst L η * ((k : ℝ) + 1)) := by
    have hinf_le := hmain.2.2.2.1.trans hmain.2.2.2.2
    have hle_inf : ∫ ω, ‖θ lStar ω - y lStar ω‖ ^ 2 ∂P ≤
        (Finset.range (k + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩
          (fun l ↦ ∫ ω, ‖θ l ω - y l ω‖ ^ 2 ∂P) :=
      (Finset.le_inf'_iff _ _).mpr fun l hl ↦
        hmin l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))
    exact hle_inf.trans hinf_le
  have hr_sq : (∫ ω, ‖θ lStar ω - y lStar ω‖ ∂P) ^ 2 ≤
      ‖θ₀ - θStar‖ ^ 2 / (ssConst L η * ((k : ℝ) + 1)) :=
    (sq_integral_le_integral_sq hint_res (hmain.2.1 lStar)).trans hmin_rate
  have hr_le : ∫ ω, ‖θ lStar ω - y lStar ω‖ ∂P ≤
      ‖θ₀ - θStar‖ / Real.sqrt (ssConst L η * ((k : ℝ) + 1)) := by
    have hs := Real.le_sqrt_of_sq_le hr_sq
    have heq_sqrt : Real.sqrt (‖θ₀ - θStar‖ ^ 2 / (ssConst L η * ((k : ℝ) + 1))) =
        ‖θ₀ - θStar‖ / Real.sqrt (ssConst L η * ((k : ℝ) + 1)) := by
      rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    exact hs.trans_eq heq_sqrt
  have hg_int_nn : 0 ≤ ∫ ω, g_cont (u lStar ω) ∂P := integral_nonneg fun ω ↦ hg_nn (u lStar ω)
  have hmul_le : (∫ ω, ‖θ lStar ω - y lStar ω‖ ∂P) * (∫ ω, g_cont (u lStar ω) ∂P) ≤
      ∫ ω, (G_B + D_B / (2 * η * u lStar ω)) *
        (‖θ₀ - θStar‖ / Real.sqrt (ssConst L η * ((k : ℝ) + 1))) ∂P := by
    set c : ℝ := ‖θ₀ - θStar‖ / Real.sqrt (ssConst L η * ((k : ℝ) + 1))
    have h1 := mul_le_mul_of_nonneg_right hr_le hg_int_nn
    have h2 : c * (∫ ω, g_cont (u lStar ω) ∂P) = ∫ ω, g_cont (u lStar ω) * c ∂P := by
      rw [mul_comm, ← integral_mul_const]
    have h3 : ∫ ω, g_cont (u lStar ω) * c ∂P =
        ∫ ω, (G_B + D_B / (2 * η * u lStar ω)) * c ∂P :=
      integral_congr_ae ((hu_mem lStar).mono fun ω hω ↦ by dsimp only; rw [hg_eq _ hω])
    linarith
  exact hdecouple.trans hmul_le

/-- Specialization of `cor_cp_rmp_gap_of_mem_Icc` to `u_i ~ Unif([δ, 1])` with `δ ∈ (0, 1)` (the
endpoint `δ = 1`, where `uniformMeasure 1 1 = 0`, is covered by `cor_cp_rmp_gap_of_mem_Icc`). -/
theorem cor_cp_rmp_gap_unif {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X B : Set E} (hne : X.Nonempty) (hcomp : IsComplete X)
    (hconv : Convex ℝ X) (hBX : B ⊆ X) (hBne : B.Nonempty) {L : ℝ} {F : E → E}
    (hLip : IsLipschitzOp L F) (hMono : GameTheory.IsMonotoneOperatorOn X F) {θStar : E}
    (hSol : GameTheory.IsVariationalInequalitySol X F θStar) {θ₀ : E} (hθ₀ : θ₀ ∈ X)
    {η : ℝ} (hη0 : 0 < η) (hηL : η < 1 / (2 * L)) {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1)
    {u : ℕ → Ω → ℝ} (hindep : iIndepFun u P)
    (hlaw : ∀ i : ℕ, HasLaw (u i) (TauCeti.Probability.uniformMeasure δ 1) P) (k : ℕ)
    {G_B D_B : ℝ}
    (hGB : ∀ l ≤ k, ∀ᵐ ω ∂P,
      ‖F (ssRampageSeq X hne hcomp hconv F η (fun i ↦ u i ω) θ₀ l)‖ ≤ G_B)
    (hDB : ∀ l ≤ k, ∀ᵐ ω ∂P, ∀ v ∈ B,
      ‖ssRampageSeq X hne hcomp hconv F η (fun i ↦ u i ω) θ₀ l - v‖ ≤ D_B)
    {lStar : ℕ} (hlStar : lStar ≤ k)
    (hmin : ∀ l ≤ k,
      ∫ ω, ‖ssRampageSeq X hne hcomp hconv F η (fun i ↦ u i ω) θ₀ lStar -
        ssRampageMid X hne hcomp hconv F η (u lStar ω)
          (ssRampageSeq X hne hcomp hconv F η (fun i ↦ u i ω) θ₀ lStar)‖ ^ 2 ∂P ≤
      ∫ ω, ‖ssRampageSeq X hne hcomp hconv F η (fun i ↦ u i ω) θ₀ l -
        ssRampageMid X hne hcomp hconv F η (u l ω)
          (ssRampageSeq X hne hcomp hconv F η (fun i ↦ u i ω) θ₀ l)‖ ^ 2 ∂P) :
    let θ := fun t ω ↦ ssRampageSeq X hne hcomp hconv F η (fun i ↦ u i ω) θ₀ t
    ∫ ω, restrictedGap F B (θ lStar ω) ∂P ≤
      ∫ ω, (G_B + D_B / (2 * η * u lStar ω)) *
        (‖θ₀ - θStar‖ / Real.sqrt (ssConst L η * ((k : ℝ) + 1))) ∂P := by
  have hu_mem : ∀ i : ℕ, ∀ᵐ ω ∂P, u i ω ∈ Icc δ 1 := by
    intro i
    have hIoc : ∀ᵐ x ∂TauCeti.Probability.uniformMeasure δ 1, x ∈ Ioc δ 1 :=
      TauCeti.Probability.ae_mem_Ioc_uniformMeasure
    have hmem : ∀ᵐ x ∂P.map (u i), x ∈ Icc δ 1 := by
      rw [(hlaw i).map_eq]
      exact hIoc.mono fun _ hx ↦ Ioc_subset_Icc_self hx
    exact ae_of_ae_map (hlaw i).aemeasurable hmem
  exact cor_cp_rmp_gap_of_mem_Icc hne hcomp hconv hBX hBne hLip hMono hSol hθ₀ hη0 hηL hδ.1
    hδ.2.le hindep (fun i ↦ (hlaw i).aemeasurable) hu_mem k hGB hDB hlStar hmin

end SSRampage

section SSRampagePlus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma ssRampagePlus_arm_le {X : Set E} (hne : X.Nonempty) (hcomp : IsComplete X)
    (hconv : Convex ℝ X) {F : E → E} (hMono : GameTheory.IsMonotoneOperatorOn X F)
    {θStar : E} (hSol : GameTheory.IsVariationalInequalitySol X F θStar)
    {η u' : ℝ} (hη : 0 ≤ η) (hu' : 0 ≤ u') {θ θ' : E} (hθ' : θ' ∈ X) :
    let y' := ssRampageMid X hne hcomp hconv F η u' θ;
    (-2) * η * u' * ⟪F y', θ' - θStar⟫_ℝ ≤
      (1 / 2 : ℝ) * ‖θ' - θ‖ ^ 2 - (1 / 2 : ℝ) * ‖θ - y'‖ ^ 2 +
        2 * η ^ 2 * u' ^ 2 * ‖F y' - F θ‖ ^ 2 := by
  intro y'
  have hy'_mem : y' ∈ X := GameTheory.hilbertProjection_mem X hne hcomp hconv _
  have hsplit : ⟪F y', θ' - θStar⟫_ℝ = ⟪F y', y' - θStar⟫_ℝ + ⟪F y', θ' - y'⟫_ℝ := by
    rw [show θ' - θStar = (y' - θStar) + (θ' - y') by abel, inner_add_right]
  have hmono_y' : 0 ≤ ⟪F y', y' - θStar⟫_ℝ := by
    have hm := hMono y' hy'_mem θStar hSol.mem
    have hs := hSol.inner_nonneg hy'_mem
    rw [inner_sub_left] at hm
    linarith
  have hmono_term : 0 ≤ 2 * η * u' * ⟪F y', y' - θStar⟫_ℝ :=
    mul_nonneg (by positivity) hmono_y'
  have hvi := GameTheory.inner_hilbertProjection_le_zero hne hcomp hconv
    (θ - (2 * η * u') • F θ) hθ'
  have hvi' : -2 * η * u' * ⟪F θ, θ' - y'⟫_ℝ ≤ ⟪y' - θ, θ' - y'⟫_ℝ := by
    change ⟪θ - (2 * η * u') • F θ - y', θ' - y'⟫_ℝ ≤ 0 at hvi
    rw [show θ - (2 * η * u') • F θ - y' = (θ - y') - (2 * η * u') • F θ by abel,
      inner_sub_left, real_inner_smul_left] at hvi
    have hneg : ⟪y' - θ, θ' - y'⟫_ℝ = -⟪θ - y', θ' - y'⟫_ℝ := by
      rw [← neg_sub θ y', inner_neg_left]
    linarith
  have hpol : ⟪y' - θ, θ' - y'⟫_ℝ =
      (1 / 2 : ℝ) * ‖θ' - θ‖ ^ 2 - (1 / 2 : ℝ) * ‖θ' - y'‖ ^ 2 - (1 / 2 : ℝ) * ‖θ - y'‖ ^ 2 := by
    have heq : ‖θ' - θ‖ ^ 2 = ‖(y' - θ) + (θ' - y')‖ ^ 2 := by congr 1; abel
    rw [heq, norm_add_sq_real, norm_sub_rev y' θ]
    ring
  have hyoung : -2 * η * u' * ⟪F y' - F θ, θ' - y'⟫_ℝ ≤
      (1 / 2 : ℝ) * ‖θ' - y'‖ ^ 2 + 2 * η ^ 2 * u' ^ 2 * ‖F y' - F θ‖ ^ 2 := by
    have hcs := abs_real_inner_le_norm (F y' - F θ) (θ' - y')
    have hneg : -2 * η * u' * ⟪F y' - F θ, θ' - y'⟫_ℝ ≤
        2 * η * u' * (‖F y' - F θ‖ * ‖θ' - y'‖) := by
      have h1 : -(2 * η * u') * ⟪F y' - F θ, θ' - y'⟫_ℝ ≤
          2 * η * u' * |⟪F y' - F θ, θ' - y'⟫_ℝ| := by
        nlinarith [neg_le_abs ⟪F y' - F θ, θ' - y'⟫_ℝ, show 0 ≤ 2 * η * u' by positivity]
      have h2 := mul_le_mul_of_nonneg_left hcs (show 0 ≤ 2 * η * u' by positivity)
      linarith
    nlinarith [sq_nonneg (‖θ' - y'‖ - 2 * η * u' * ‖F y' - F θ‖)]
  have hF_split0 : ⟪F y', θ' - y'⟫_ℝ = ⟪F θ, θ' - y'⟫_ℝ + ⟪F y' - F θ, θ' - y'⟫_ℝ := by
    rw [← inner_add_left, add_sub_cancel]
  have hF_split : -2 * η * u' * ⟪F y', θ' - y'⟫_ℝ =
      -2 * η * u' * ⟪F θ, θ' - y'⟫_ℝ - 2 * η * u' * ⟪F y' - F θ, θ' - y'⟫_ℝ := by
    rw [hF_split0]
    ring
  have hsplit' : -2 * η * u' * ⟪F y', θ' - θStar⟫_ℝ =
      -2 * η * u' * ⟪F y', y' - θStar⟫_ℝ + -2 * η * u' * ⟪F y', θ' - y'⟫_ℝ := by
    rw [hsplit]
    ring
  linarith

/-- Deterministic single-step squared-distance descent for `ssRampagePlusStep` on monotone
`L`-Lipschitz variational inequalities, preserving the `1/2` factor on the averaged residuals. -/
theorem ssRampagePlus_step_sq_le {X : Set E} (hne : X.Nonempty) (hcomp : IsComplete X)
    (hconv : Convex ℝ X) {L : ℝ} {F : E → E} (hLip : IsLipschitzOp L F)
    (hMono : GameTheory.IsMonotoneOperatorOn X F) {θStar : E}
    (hSol : GameTheory.IsVariationalInequalitySol X F θStar) {η u : ℝ} (hη : 0 ≤ η)
    (hu : u ∈ Icc (0 : ℝ) 1) (θ : E) :
    let y := ssRampageMid X hne hcomp hconv F η u θ
    let yTilde := ssRampagePlusAntiMid X hne hcomp hconv F η u θ
    let θ' := ssRampagePlusStep X hne hcomp hconv F η u θ
    ‖θ' - θStar‖ ^ 2 ≤
      ‖θ - θStar‖ ^ 2 - ssConst L η * ((‖θ - y‖ ^ 2 + ‖θ - yTilde‖ ^ 2) / 2) := by
  intro y yTilde θ'
  have hθ'_mem : θ' ∈ X := GameTheory.hilbertProjection_mem X hne hcomp hconv _
  have hdist := hilbertProjection_sub_norm_sq_le hne hcomp hconv θ
    ((η * u) • F y + (η * (1 - u)) • F yTilde) hSol.mem
  have hθ'_eq : θ' = GameTheory.hilbertProjection X hne hcomp hconv
      (θ - ((η * u) • F y + (η * (1 - u)) • F yTilde)) := by
    dsimp only [θ']
    rw [ssRampagePlusStep_apply]
    congr 1
    abel
  rw [← hθ'_eq] at hdist
  have hinner_split : -2 * ⟪(η * u) • F y + (η * (1 - u)) • F yTilde, θ' - θStar⟫_ℝ =
      ((-2) * η * u * ⟪F y, θ' - θStar⟫_ℝ) +
        ((-2) * η * (1 - u) * ⟪F yTilde, θ' - θStar⟫_ℝ) := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    ring
  have harm1 := ssRampagePlus_arm_le hne hcomp hconv hMono hSol hη hu.1 (θ := θ) hθ'_mem
  have harm2 := ssRampagePlus_arm_le hne hcomp hconv hMono hSol hη (sub_nonneg.mpr hu.2)
    (θ := θ) hθ'_mem
  have hyT_eq : ssRampageMid X hne hcomp hconv F η (1 - u) θ = yTilde := rfl
  rw [hyT_eq] at harm2
  have hlip1 : ‖F y - F θ‖ ^ 2 ≤ L ^ 2 * ‖θ - y‖ ^ 2 := by
    have h1 := hLip.norm_sub_le y θ
    rw [norm_sub_rev y θ] at h1
    nlinarith [norm_nonneg (F y - F θ), norm_nonneg (θ - y), hLip.pos]
  have hlip2 : ‖F yTilde - F θ‖ ^ 2 ≤ L ^ 2 * ‖θ - yTilde‖ ^ 2 := by
    have h1 := hLip.norm_sub_le yTilde θ
    rw [norm_sub_rev yTilde θ] at h1
    nlinarith [norm_nonneg (F yTilde - F θ), norm_nonneg (θ - yTilde), hLip.pos]
  have hu_sq : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
  have h1u_sq : (1 - u) ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
  have h41 : 2 * η ^ 2 * u ^ 2 * ‖F y - F θ‖ ^ 2 ≤
      2 * η ^ 2 * L ^ 2 * ‖θ - y‖ ^ 2 := by
    have h1 : 2 * η ^ 2 * u ^ 2 * ‖F y - F θ‖ ^ 2 ≤
        2 * η ^ 2 * u ^ 2 * (L ^ 2 * ‖θ - y‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hlip1 (by positivity)
    have h2 : 2 * η ^ 2 * u ^ 2 * (L ^ 2 * ‖θ - y‖ ^ 2) ≤
        2 * η ^ 2 * 1 * (L ^ 2 * ‖θ - y‖ ^ 2) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hu_sq (by positivity)) (by positivity)
    linarith
  have h42 : 2 * η ^ 2 * (1 - u) ^ 2 * ‖F yTilde - F θ‖ ^ 2 ≤
      2 * η ^ 2 * L ^ 2 * ‖θ - yTilde‖ ^ 2 := by
    have h1 : 2 * η ^ 2 * (1 - u) ^ 2 * ‖F yTilde - F θ‖ ^ 2 ≤
        2 * η ^ 2 * (1 - u) ^ 2 * (L ^ 2 * ‖θ - yTilde‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hlip2 (by positivity)
    have h2 : 2 * η ^ 2 * (1 - u) ^ 2 * (L ^ 2 * ‖θ - yTilde‖ ^ 2) ≤
        2 * η ^ 2 * 1 * (L ^ 2 * ‖θ - yTilde‖ ^ 2) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h1u_sq (by positivity)) (by positivity)
    linarith
  rw [ssConst_def]
  linarith

/-- Any iterate of `ssRampagePlusSeq` remains in `X` when `θ₀ ∈ X`. -/
theorem ssRampagePlusSeq_mem {X : Set E} (hne : X.Nonempty) (hcomp : IsComplete X)
    (hconv : Convex ℝ X) (F : E → E) (η : ℝ) (u : ℕ → ℝ) {θ₀ : E} (hθ₀ : θ₀ ∈ X) :
    ∀ t : ℕ, ssRampagePlusSeq X hne hcomp hconv F η u θ₀ t ∈ X
  | 0 => hθ₀
  | t + 1 => by
    rw [ssRampagePlusSeq_succ, ssRampagePlusStep_apply]
    exact GameTheory.hilbertProjection_mem X hne hcomp hconv _

/-- Deterministic `O(1/k)` averaged and minimum residual convergence of `ssRampagePlusSeq` for
`L`-Lipschitz monotone variational inequalities when `0 < η < 1 / (2 L)` and `u t ∈ [0, 1]`. -/
theorem thm_cp_ramp_monotone {X : Set E} (hne : X.Nonempty) (hcomp : IsComplete X)
    (hconv : Convex ℝ X) {L : ℝ} {F : E → E} (hLip : IsLipschitzOp L F)
    (hMono : GameTheory.IsMonotoneOperatorOn X F) {θStar : E}
    (hSol : GameTheory.IsVariationalInequalitySol X F θStar) {θ₀ : E} (hθ₀ : θ₀ ∈ X)
    {η : ℝ} (hη0 : 0 < η) (hηL : η < 1 / (2 * L)) {u : ℕ → ℝ} (k : ℕ)
    (hu : ∀ t ≤ k, u t ∈ Icc (0 : ℝ) 1) :
    let θ := ssRampagePlusSeq X hne hcomp hconv F η u θ₀
    let y := fun t ↦ ssRampageMid X hne hcomp hconv F η (u t) (θ t)
    let yTilde := fun t ↦ ssRampagePlusAntiMid X hne hcomp hconv F η (u t) (θ t)
    0 < ssConst L η ∧
      (∀ t : ℕ, θ t ∈ X) ∧
      (Finset.range (k + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩
        (fun l ↦ (‖θ l - y l‖ ^ 2 + ‖θ l - yTilde l‖ ^ 2) / 2) ≤
        (1 / (2 * ((k : ℝ) + 1))) *
          ∑ l ∈ Finset.range (k + 1), (‖θ l - y l‖ ^ 2 + ‖θ l - yTilde l‖ ^ 2) ∧
      (1 / (2 * ((k : ℝ) + 1))) *
          ∑ l ∈ Finset.range (k + 1), (‖θ l - y l‖ ^ 2 + ‖θ l - yTilde l‖ ^ 2) ≤
        ‖θ₀ - θStar‖ ^ 2 / (ssConst L η * ((k : ℝ) + 1)) := by
  intro θ y yTilde
  have hC_pos : 0 < ssConst L η := ssRampage_pos_const hLip.pos hη0 hηL
  have hstep : ∀ l ≤ k,
      ssConst L η * ((‖θ l - y l‖ ^ 2 + ‖θ l - yTilde l‖ ^ 2) / 2) ≤
        ‖θ l - θStar‖ ^ 2 - ‖θ (l + 1) - θStar‖ ^ 2 := by
    intro l hl
    have hs := ssRampagePlus_step_sq_le hne hcomp hconv hLip hMono hSol hη0.le (hu l hl) (θ l)
    change ‖θ (l + 1) - θStar‖ ^ 2 ≤
      ‖θ l - θStar‖ ^ 2 - ssConst L η * ((‖θ l - y l‖ ^ 2 + ‖θ l - yTilde l‖ ^ 2) / 2) at hs
    linarith
  have hsum_le : ssConst L η *
        ∑ l ∈ Finset.range (k + 1), (‖θ l - y l‖ ^ 2 + ‖θ l - yTilde l‖ ^ 2) / 2 ≤
      ‖θ₀ - θStar‖ ^ 2 := by
    have h1 : ssConst L η *
          ∑ l ∈ Finset.range (k + 1), (‖θ l - y l‖ ^ 2 + ‖θ l - yTilde l‖ ^ 2) / 2 =
        ∑ l ∈ Finset.range (k + 1),
          ssConst L η * ((‖θ l - y l‖ ^ 2 + ‖θ l - yTilde l‖ ^ 2) / 2) := by
      rw [Finset.mul_sum]
    have h2 : ∑ l ∈ Finset.range (k + 1),
          ssConst L η * ((‖θ l - y l‖ ^ 2 + ‖θ l - yTilde l‖ ^ 2) / 2) ≤
        ∑ l ∈ Finset.range (k + 1), (‖θ l - θStar‖ ^ 2 - ‖θ (l + 1) - θStar‖ ^ 2) :=
      Finset.sum_le_sum fun l hl ↦ hstep l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))
    have htel : ∑ l ∈ Finset.range (k + 1), (‖θ l - θStar‖ ^ 2 - ‖θ (l + 1) - θStar‖ ^ 2) =
        ‖θ 0 - θStar‖ ^ 2 - ‖θ (k + 1) - θStar‖ ^ 2 :=
      Finset.sum_range_sub' (fun l ↦ ‖θ l - θStar‖ ^ 2) (k + 1)
    have h0 : θ 0 = θ₀ := rfl
    have hk_nn : 0 ≤ ‖θ (k + 1) - θStar‖ ^ 2 := sq_nonneg _
    rw [h0] at htel
    linarith
  have hsum_div : ∑ l ∈ Finset.range (k + 1), (‖θ l - y l‖ ^ 2 + ‖θ l - yTilde l‖ ^ 2) / 2 =
      (1 / 2 : ℝ) * ∑ l ∈ Finset.range (k + 1), (‖θ l - y l‖ ^ 2 + ‖θ l - yTilde l‖ ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have havg_eq : (1 / (2 * ((k : ℝ) + 1))) *
        ∑ l ∈ Finset.range (k + 1), (‖θ l - y l‖ ^ 2 + ‖θ l - yTilde l‖ ^ 2) =
      ((k : ℝ) + 1)⁻¹ *
        ∑ l ∈ Finset.range (k + 1), (‖θ l - y l‖ ^ 2 + ‖θ l - yTilde l‖ ^ 2) / 2 := by
    rw [hsum_div]
    simp only [one_div, mul_inv_rev]
    ring
  have havg_le : (1 / (2 * ((k : ℝ) + 1))) *
        ∑ l ∈ Finset.range (k + 1), (‖θ l - y l‖ ^ 2 + ‖θ l - yTilde l‖ ^ 2) ≤
      ‖θ₀ - θStar‖ ^ 2 / (ssConst L η * ((k : ℝ) + 1)) := by
    rw [havg_eq, inv_mul_eq_div, div_le_div_iff₀ hk_pos (mul_pos hC_pos hk_pos)]
    calc (∑ l ∈ Finset.range (k + 1), (‖θ l - y l‖ ^ 2 + ‖θ l - yTilde l‖ ^ 2) / 2) *
          (ssConst L η * ((k : ℝ) + 1))
        = (ssConst L η *
            ∑ l ∈ Finset.range (k + 1), (‖θ l - y l‖ ^ 2 + ‖θ l - yTilde l‖ ^ 2) / 2) *
          ((k : ℝ) + 1) := by ring
      _ ≤ ‖θ₀ - θStar‖ ^ 2 * ((k : ℝ) + 1) := mul_le_mul_of_nonneg_right hsum_le hk_pos.le
  have hmin_le : (Finset.range (k + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩
        (fun l ↦ (‖θ l - y l‖ ^ 2 + ‖θ l - yTilde l‖ ^ 2) / 2) ≤
      (1 / (2 * ((k : ℝ) + 1))) *
        ∑ l ∈ Finset.range (k + 1), (‖θ l - y l‖ ^ 2 + ‖θ l - yTilde l‖ ^ 2) := by
    set m := (Finset.range (k + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩
      (fun l ↦ (‖θ l - y l‖ ^ 2 + ‖θ l - yTilde l‖ ^ 2) / 2)
    have hm_le : ∑ _l ∈ Finset.range (k + 1), m ≤
        ∑ l ∈ Finset.range (k + 1), (‖θ l - y l‖ ^ 2 + ‖θ l - yTilde l‖ ^ 2) / 2 :=
      Finset.sum_le_sum fun l hl ↦ Finset.inf'_le _ hl
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hm_le
    rw [havg_eq, inv_mul_eq_div, le_div_iff₀ hk_pos]
    linarith
  exact ⟨hC_pos, fun t ↦ ssRampagePlusSeq_mem hne hcomp hconv F η u hθ₀ t, hmin_le, havg_le⟩

/-- Almost-sure probabilistic corollary of `thm_cp_ramp_monotone` for `u_i ~ Unif([0, 1])`. -/
theorem thm_cp_ramp_monotone_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Set E} (hne : X.Nonempty) (hcomp : IsComplete X) (hconv : Convex ℝ X)
    {L : ℝ} {F : E → E} (hLip : IsLipschitzOp L F)
    (hMono : GameTheory.IsMonotoneOperatorOn X F) {θStar : E}
    (hSol : GameTheory.IsVariationalInequalitySol X F θStar) {θ₀ : E} (hθ₀ : θ₀ ∈ X)
    {η : ℝ} (hη0 : 0 < η) (hηL : η < 1 / (2 * L)) {u : ℕ → Ω → ℝ}
    (hlaw : ∀ i : ℕ, HasLaw (u i) (TauCeti.Probability.uniformMeasure 0 1) P) (k : ℕ) :
    ∀ᵐ ω ∂P,
      let θ := ssRampagePlusSeq X hne hcomp hconv F η (fun i ↦ u i ω) θ₀
      let y := fun t ↦ ssRampageMid X hne hcomp hconv F η (u t ω) (θ t)
      let yTilde := fun t ↦ ssRampagePlusAntiMid X hne hcomp hconv F η (u t ω) (θ t)
      (∀ t : ℕ, θ t ∈ X) ∧
      (Finset.range (k + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩
        (fun l ↦ (‖θ l - y l‖ ^ 2 + ‖θ l - yTilde l‖ ^ 2) / 2) ≤
        (1 / (2 * ((k : ℝ) + 1))) *
          ∑ l ∈ Finset.range (k + 1), (‖θ l - y l‖ ^ 2 + ‖θ l - yTilde l‖ ^ 2) ∧
      (1 / (2 * ((k : ℝ) + 1))) *
          ∑ l ∈ Finset.range (k + 1), (‖θ l - y l‖ ^ 2 + ‖θ l - yTilde l‖ ^ 2) ≤
        ‖θ₀ - θStar‖ ^ 2 / (ssConst L η * ((k : ℝ) + 1)) := by
  have hae : ∀ᵐ ω ∂P, ∀ t ∈ Finset.range (k + 1), u t ω ∈ Icc (0 : ℝ) 1 :=
    (ae_ball_iff (Finset.range (k + 1)).countable_toSet).mpr fun i _ ↦
      ae_mem_Icc_of_hasLaw_uniformMeasure (hlaw i)
  refine hae.mono fun ω hω ↦ ?_
  have hu : ∀ t ≤ k, u t ω ∈ Icc (0 : ℝ) 1 := fun t ht ↦
    hω t (Finset.mem_range.mpr (Nat.lt_succ_of_le ht))
  exact (thm_cp_ramp_monotone hne hcomp hconv hLip hMono hSol hθ₀ hη0 hηL k hu).2

/-- Deterministic `O(1/√k)` restricted gap bound at the best iterate of `ssRampagePlusSeq`,
proved via `max u (1 - u) ≥ 1/2`, `norm_sub_hilbertProjection_mono`, and `restrictedGap_le`. -/
theorem cor_best_iterate_gap {X B : Set E} (hne : X.Nonempty) (hcomp : IsComplete X)
    (hconv : Convex ℝ X) (hBX : B ⊆ X) (hBne : B.Nonempty) {L : ℝ} {F : E → E}
    (hLip : IsLipschitzOp L F) (hMono : GameTheory.IsMonotoneOperatorOn X F) {θStar : E}
    (hSol : GameTheory.IsVariationalInequalitySol X F θStar) {θ₀ : E} (hθ₀ : θ₀ ∈ X)
    {η : ℝ} (hη0 : 0 < η) (hηL : η < 1 / (2 * L)) {u : ℕ → ℝ} (k : ℕ)
    (hu : ∀ t ≤ k, u t ∈ Icc (0 : ℝ) 1) {G_B D_B : ℝ} {lStar : ℕ} (hlStar : lStar ≤ k)
    (hmin : ∀ l ≤ k,
      ‖ssRampagePlusSeq X hne hcomp hconv F η u θ₀ lStar -
        ssRampageMid X hne hcomp hconv F η (u lStar)
          (ssRampagePlusSeq X hne hcomp hconv F η u θ₀ lStar)‖ ^ 2 +
      ‖ssRampagePlusSeq X hne hcomp hconv F η u θ₀ lStar -
        ssRampagePlusAntiMid X hne hcomp hconv F η (u lStar)
          (ssRampagePlusSeq X hne hcomp hconv F η u θ₀ lStar)‖ ^ 2 ≤
      ‖ssRampagePlusSeq X hne hcomp hconv F η u θ₀ l -
        ssRampageMid X hne hcomp hconv F η (u l)
          (ssRampagePlusSeq X hne hcomp hconv F η u θ₀ l)‖ ^ 2 +
      ‖ssRampagePlusSeq X hne hcomp hconv F η u θ₀ l -
        ssRampagePlusAntiMid X hne hcomp hconv F η (u l)
          (ssRampagePlusSeq X hne hcomp hconv F η u θ₀ l)‖ ^ 2)
    (hGB : ∀ l ≤ k, ‖F (ssRampagePlusSeq X hne hcomp hconv F η u θ₀ l)‖ ≤ G_B)
    (hDB : ∀ l ≤ k, ∀ v ∈ B, ‖ssRampagePlusSeq X hne hcomp hconv F η u θ₀ l - v‖ ≤ D_B) :
    restrictedGap F B (ssRampagePlusSeq X hne hcomp hconv F η u θ₀ lStar) ≤
      (G_B + D_B / η) * Real.sqrt 2 * ‖θ₀ - θStar‖ /
        Real.sqrt (ssConst L η * ((k : ℝ) + 1)) := by
  set θ := ssRampagePlusSeq X hne hcomp hconv F η u θ₀
  set y := fun t ↦ ssRampageMid X hne hcomp hconv F η (u t) (θ t)
  set yTilde := fun t ↦ ssRampagePlusAntiMid X hne hcomp hconv F η (u t) (θ t)
  have hmain := thm_cp_ramp_monotone hne hcomp hconv hLip hMono hSol hθ₀ hη0 hηL k hu
  have hbest_sum : ‖θ lStar - y lStar‖ ^ 2 + ‖θ lStar - yTilde lStar‖ ^ 2 ≤
      2 * ‖θ₀ - θStar‖ ^ 2 / (ssConst L η * ((k : ℝ) + 1)) := by
    have hinf_le : (Finset.range (k + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩
          (fun l ↦ (‖θ l - y l‖ ^ 2 + ‖θ l - yTilde l‖ ^ 2) / 2) ≤
        ‖θ₀ - θStar‖ ^ 2 / (ssConst L η * ((k : ℝ) + 1)) :=
      hmain.2.2.1.trans hmain.2.2.2
    have hle_inf : (‖θ lStar - y lStar‖ ^ 2 + ‖θ lStar - yTilde lStar‖ ^ 2) / 2 ≤
        (Finset.range (k + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩
          (fun l ↦ (‖θ l - y l‖ ^ 2 + ‖θ l - yTilde l‖ ^ 2) / 2) :=
      (Finset.le_inf'_iff _ _).mpr fun l hl ↦
        div_le_div_of_nonneg_right
          (hmin l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))) zero_le_two
    linarith [show 2 * (‖θ₀ - θStar‖ ^ 2 / (ssConst L η * ((k : ℝ) + 1))) =
      2 * ‖θ₀ - θStar‖ ^ 2 / (ssConst L η * ((k : ℝ) + 1)) by ring]
  set uHat : ℝ := max (u lStar) (1 - u lStar)
  have huHat_ge : 1 / 2 ≤ uHat := by
    dsimp only [uHat]
    rcases le_or_gt (1 / 2 : ℝ) (u lStar) with h | h
    · exact le_trans h (le_max_left _ _)
    · exact le_trans (by linarith) (le_max_right _ _)
  have hstep_pos : 0 < 2 * η * uHat := by positivity
  have hstep_ge : η ≤ 2 * η * uHat := by nlinarith
  set yHat : E := ssRampageMid X hne hcomp hconv F η uHat (θ lStar)
  have hyHat_eq : yHat = GameTheory.hilbertProjection X hne hcomp hconv
      (θ lStar - (2 * η * uHat) • F (θ lStar)) := rfl
  have hyHat_sq : ‖θ lStar - yHat‖ ^ 2 ≤
      ‖θ lStar - y lStar‖ ^ 2 + ‖θ lStar - yTilde lStar‖ ^ 2 := by
    rcases max_choice (u lStar) (1 - u lStar) with h | h
    · have hy_eq : yHat = y lStar := by simp [yHat, y, uHat, h]
      rw [hy_eq]
      linarith [sq_nonneg ‖θ lStar - yTilde lStar‖]
    · have hy_eq : yHat = yTilde lStar := by simp [yHat, yTilde, uHat, h]
      rw [hy_eq]
      linarith [sq_nonneg ‖θ lStar - y lStar‖]
  have hyHat_norm : ‖θ lStar - yHat‖ ≤
      Real.sqrt 2 * ‖θ₀ - θStar‖ / Real.sqrt (ssConst L η * ((k : ℝ) + 1)) := by
    have hsq : ‖θ lStar - yHat‖ ^ 2 ≤ 2 * ‖θ₀ - θStar‖ ^ 2 / (ssConst L η * ((k : ℝ) + 1)) :=
      hyHat_sq.trans hbest_sum
    have hs := Real.le_sqrt_of_sq_le hsq
    have heq_sqrt : Real.sqrt (2 * ‖θ₀ - θStar‖ ^ 2 / (ssConst L η * ((k : ℝ) + 1))) =
        Real.sqrt 2 * ‖θ₀ - θStar‖ / Real.sqrt (ssConst L η * ((k : ℝ) + 1)) := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul zero_le_two, Real.sqrt_sq (norm_nonneg _)]
    exact hs.trans_eq heq_sqrt
  have hBdd : BddAbove ((fun v ↦ ‖θ lStar - v‖) '' B) := by
    refine ⟨D_B, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    exact hDB lStar hlStar v hv
  have hlem := restrictedGap_le hne hcomp hconv hBX hBne (F := F) hstep_pos (θ lStar) hBdd
  rw [← hyHat_eq] at hlem
  have hsup_le : sSup ((fun v ↦ ‖θ lStar - v‖) '' B) ≤ D_B :=
    csSup_le (hBne.image _) (by rintro _ ⟨v, hv, rfl⟩; exact hDB lStar hlStar v hv)
  have hDB_nn : 0 ≤ D_B := by
    obtain ⟨v₀, hv₀⟩ := hBne
    exact (norm_nonneg _).trans (hDB lStar hlStar v₀ hv₀)
  have hGB_nn : 0 ≤ G_B := (norm_nonneg _).trans (hGB lStar hlStar)
  have hinv_le : (2 * η * uHat)⁻¹ ≤ η⁻¹ := by
    rw [inv_eq_one_div, inv_eq_one_div]
    exact div_le_div_of_nonneg_left zero_le_one hη0 hstep_ge
  have hfac : ‖F (θ lStar)‖ + (2 * η * uHat)⁻¹ * sSup ((fun v ↦ ‖θ lStar - v‖) '' B) ≤
      G_B + D_B / η := by
    have hi1 : (2 * η * uHat)⁻¹ * sSup ((fun v ↦ ‖θ lStar - v‖) '' B) ≤
        (2 * η * uHat)⁻¹ * D_B :=
      mul_le_mul_of_nonneg_left hsup_le (inv_nonneg.mpr hstep_pos.le)
    have hi2 : (2 * η * uHat)⁻¹ * D_B ≤ D_B / η := by
      calc (2 * η * uHat)⁻¹ * D_B ≤ η⁻¹ * D_B := mul_le_mul_of_nonneg_right hinv_le hDB_nn
        _ = D_B / η := inv_mul_eq_div η D_B
    have hGBl := hGB lStar hlStar
    linarith
  have hGD_nn : 0 ≤ G_B + D_B / η := add_nonneg hGB_nn (div_nonneg hDB_nn hη0.le)
  calc restrictedGap F B (θ lStar)
      ≤ ‖θ lStar - yHat‖ *
          (‖F (θ lStar)‖ + (2 * η * uHat)⁻¹ * sSup ((fun v ↦ ‖θ lStar - v‖) '' B)) := hlem
    _ ≤ ‖θ lStar - yHat‖ * (G_B + D_B / η) :=
        mul_le_mul_of_nonneg_left hfac (norm_nonneg _)
    _ ≤ (Real.sqrt 2 * ‖θ₀ - θStar‖ / Real.sqrt (ssConst L η * ((k : ℝ) + 1))) *
          (G_B + D_B / η) :=
        mul_le_mul_of_nonneg_right hyHat_norm hGD_nn
    _ = (G_B + D_B / η) * Real.sqrt 2 * ‖θ₀ - θStar‖ /
          Real.sqrt (ssConst L η * ((k : ℝ) + 1)) := by ring

/-- Almost-sure probabilistic corollary of `cor_best_iterate_gap` for `u_i ~ Unif([0, 1])`. -/
theorem cor_best_iterate_gap_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X B : Set E} (hne : X.Nonempty) (hcomp : IsComplete X) (hconv : Convex ℝ X)
    (hBX : B ⊆ X) (hBne : B.Nonempty) {L : ℝ} {F : E → E} (hLip : IsLipschitzOp L F)
    (hMono : GameTheory.IsMonotoneOperatorOn X F) {θStar : E}
    (hSol : GameTheory.IsVariationalInequalitySol X F θStar) {θ₀ : E} (hθ₀ : θ₀ ∈ X)
    {η : ℝ} (hη0 : 0 < η) (hηL : η < 1 / (2 * L)) {u : ℕ → Ω → ℝ}
    (hlaw : ∀ i : ℕ, HasLaw (u i) (TauCeti.Probability.uniformMeasure 0 1) P) (k : ℕ)
    {G_B D_B : ℝ} (lStar : Ω → ℕ) (hlStar : ∀ᵐ ω ∂P, lStar ω ≤ k)
    (hmin : ∀ᵐ ω ∂P, ∀ l ≤ k,
      ‖ssRampagePlusSeq X hne hcomp hconv F η (fun i ↦ u i ω) θ₀ (lStar ω) -
        ssRampageMid X hne hcomp hconv F η (u (lStar ω) ω)
          (ssRampagePlusSeq X hne hcomp hconv F η (fun i ↦ u i ω) θ₀ (lStar ω))‖ ^ 2 +
      ‖ssRampagePlusSeq X hne hcomp hconv F η (fun i ↦ u i ω) θ₀ (lStar ω) -
        ssRampagePlusAntiMid X hne hcomp hconv F η (u (lStar ω) ω)
          (ssRampagePlusSeq X hne hcomp hconv F η (fun i ↦ u i ω) θ₀ (lStar ω))‖ ^ 2 ≤
      ‖ssRampagePlusSeq X hne hcomp hconv F η (fun i ↦ u i ω) θ₀ l -
        ssRampageMid X hne hcomp hconv F η (u l ω)
          (ssRampagePlusSeq X hne hcomp hconv F η (fun i ↦ u i ω) θ₀ l)‖ ^ 2 +
      ‖ssRampagePlusSeq X hne hcomp hconv F η (fun i ↦ u i ω) θ₀ l -
        ssRampagePlusAntiMid X hne hcomp hconv F η (u l ω)
          (ssRampagePlusSeq X hne hcomp hconv F η (fun i ↦ u i ω) θ₀ l)‖ ^ 2)
    (hGB : ∀ l ≤ k, ∀ᵐ ω ∂P,
      ‖F (ssRampagePlusSeq X hne hcomp hconv F η (fun i ↦ u i ω) θ₀ l)‖ ≤ G_B)
    (hDB : ∀ l ≤ k, ∀ᵐ ω ∂P, ∀ v ∈ B,
      ‖ssRampagePlusSeq X hne hcomp hconv F η (fun i ↦ u i ω) θ₀ l - v‖ ≤ D_B) :
    ∀ᵐ ω ∂P,
      restrictedGap F B
          (ssRampagePlusSeq X hne hcomp hconv F η (fun i ↦ u i ω) θ₀ (lStar ω)) ≤
        (G_B + D_B / η) * Real.sqrt 2 * ‖θ₀ - θStar‖ /
          Real.sqrt (ssConst L η * ((k : ℝ) + 1)) := by
  have hae_u : ∀ᵐ ω ∂P, ∀ t ∈ Finset.range (k + 1), u t ω ∈ Icc (0 : ℝ) 1 :=
    (ae_ball_iff (Finset.range (k + 1)).countable_toSet).mpr fun i _ ↦
      ae_mem_Icc_of_hasLaw_uniformMeasure (hlaw i)
  have hae_GB : ∀ᵐ ω ∂P, ∀ l ∈ Finset.range (k + 1),
      ‖F (ssRampagePlusSeq X hne hcomp hconv F η (fun i ↦ u i ω) θ₀ l)‖ ≤ G_B :=
    (ae_ball_iff (Finset.range (k + 1)).countable_toSet).mpr fun l hl ↦
      hGB l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))
  have hae_DB : ∀ᵐ ω ∂P, ∀ l ∈ Finset.range (k + 1), ∀ v ∈ B,
      ‖ssRampagePlusSeq X hne hcomp hconv F η (fun i ↦ u i ω) θ₀ l - v‖ ≤ D_B :=
    (ae_ball_iff (Finset.range (k + 1)).countable_toSet).mpr fun l hl ↦
      hDB l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))
  filter_upwards [hae_u, hlStar, hmin, hae_GB, hae_DB] with ω huω hlω hmω hGω hDω
  have hu : ∀ t ≤ k, u t ω ∈ Icc (0 : ℝ) 1 := fun t ht ↦
    huω t (Finset.mem_range.mpr (Nat.lt_succ_of_le ht))
  exact cor_best_iterate_gap hne hcomp hconv hBX hBne hLip hMono hSol hθ₀ hη0 hηL k hu
    hlω hmω (fun l hl ↦ hGω l (Finset.mem_range.mpr (Nat.lt_succ_of_le hl)))
    (fun l hl ↦ hDω l (Finset.mem_range.mpr (Nat.lt_succ_of_le hl)))

end SSRampagePlus

end Papers.arxiv_2603_22155
