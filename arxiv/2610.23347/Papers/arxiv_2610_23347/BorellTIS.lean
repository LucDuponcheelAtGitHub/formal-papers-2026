module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carles Rovira, "Uniform transport processes
   and the Brownian sheet: the one-parameter rate of convergence is preserved", arXiv:2610.23347,
   https://arxiv.org/abs/2610.23347. Original paper copyright (c) 2026 Carles Rovira, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_23347.Defs

import PaperLib.Probability.GaussianCorrelation.Anderson
import PaperLib.Probability.LogSobolev.Gaussian
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Topology.Order.Compact

/-!
# Section 5: Borell–TIS Inequality and Brownian Sheet Supremum Tail

Formalization of Section 5, **Lemma 5.1 (`\label{lem:borell}`)** — the Borell–TIS inequality — of
Carles Rovira, *"Uniform transport processes and the Brownian sheet: the one-parameter rate of
convergence is preserved"* (`arXiv:2610.23347`), together with the unit-square supremum API
`unitSquareSupAbs` and its Brownian sheet specialization used in Sections 4.2 and 4.3.2, proved
entirely under standard Lean axioms:

1. **Unit-square supremum API (`unitSquareSupAbs`)**: pointwise bounds, nonnegativity, upper-bound
   characterization, and measurability of `sup_{(s, t) ∈ [0, 1]^2} |W(s, t)|`.
2. **General Borell–TIS inequality (`borell_tis_integrable_sup_abs`, `borell_tis_sup`,
   `borell_tis_inf`, `borell_tis_abs_sup`)**: for a centered Gaussian field `Γ` with continuous
   sample paths on a compact, nonempty, separable topological space `T`, automatic boundedness of
   `σ² = sup_{t ∈ T} 𝔼[Γ(t)^2]`, finiteness `m = 𝔼[sup_T |Γ|] < ∞`, one-sided upper/lower tails for
   `sup_T Γ` and `inf_T Γ`, and the two-sided tail
   `P(sup_T |Γ| > m + x) ≤ 2 exp(-x^2 / (2 σ²))` for all `x > 0`.
3. **Brownian sheet specialization**: integrability, nonnegativity, law-invariance of
   `m_W = 𝔼[sup_{[0, 1]^2} |W|]` across any two Brownian sheets (even on different probability
   spaces), and the Gaussian tail `P(sup_{[0, 1]^2} |W| > m_W + x) ≤ 2 exp(-x^2 / 2)` for `x > 0`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set TopologicalSpace
open scoped BigOperators ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2610_23347

/-! ### 1. Continuous suprema on compact separable spaces and `unitSquareSupAbs` API -/

section CompactSupHelpers

private lemma measurable_finset_sup' {ι Ω : Type*} [MeasurableSpace Ω]
    {s : Finset ι} (hs : s.Nonempty) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun ω ↦ s.sup' hs (fun i ↦ f i ω)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a s _ ih =>
    by_cases hse : s.Nonempty
    · have heq : (fun ω ↦ (insert a s).sup' hs (fun i ↦ f i ω)) =
          fun ω ↦ max (f a ω) (s.sup' hse (fun i ↦ f i ω)) := by
        ext ω
        exact Finset.sup'_insert hse (fun i ↦ f i ω)
      rw [heq]
      exact (hf a (Finset.mem_insert_self a s)).max
        (ih hse fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    · have heq : (fun ω ↦ (insert a s).sup' hs (fun i ↦ f i ω)) = f a := by
        ext ω
        simp [Finset.not_nonempty_iff_eq_empty.mp hse]
      rw [heq]
      exact hf a (Finset.mem_insert_self a s)

private lemma finset_sup'_range_mono (f : ℕ → ℝ) :
    Monotone (fun n ↦ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one f) := by
  intro m n hmn
  refine Finset.sup'_le _ _ fun k hk ↦ Finset.le_sup' f ?_
  exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hk) (Nat.add_le_add_right hmn 1))

private lemma finset_sup'_image_range {α : Type*} [DecidableEq α] (d : ℕ → α) (f : α → ℝ) (n : ℕ) :
    ((Finset.range (n + 1)).image d).sup' (Finset.nonempty_range_add_one.image d) f =
      (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (fun k ↦ f (d k)) := by
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun x hx ↦ ?_
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.le_sup' (fun j ↦ f (d j)) hk
  · refine Finset.sup'_le _ _ fun k hk ↦ ?_
    exact Finset.le_sup' f (Finset.mem_image_of_mem d hk)

variable {T : Type*} [TopologicalSpace T] [CompactSpace T]

private lemma bddAbove_image_univ_of_continuous {f : T → ℝ} (hf : Continuous f) :
    BddAbove (f '' Set.univ) :=
  (isCompact_univ.image hf).bddAbove

private lemma le_sSup_image_univ_of_continuous {f : T → ℝ} (hf : Continuous f) (t : T) :
    f t ≤ sSup (f '' Set.univ) :=
  le_csSup (bddAbove_image_univ_of_continuous hf) ⟨t, Set.mem_univ t, rfl⟩

private lemma sSup_image_univ_le_iff_of_continuous [Nonempty T] {f : T → ℝ} (hf : Continuous f)
    (a : ℝ) : sSup (f '' Set.univ) ≤ a ↔ ∀ t : T, f t ≤ a := by
  constructor
  · intro h t
    exact (le_sSup_image_univ_of_continuous hf t).trans h
  · intro h
    refine csSup_le (Set.univ_nonempty.image f) ?_
    rintro _ ⟨t, _, rfl⟩
    exact h t

private lemma finset_sup'_range_le_sSup {f : T → ℝ} (hf : Continuous f) (d : ℕ → T) (n : ℕ) :
    (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (fun k ↦ f (d k)) ≤
      sSup (f '' Set.univ) :=
  Finset.sup'_le _ _ fun k _ ↦ le_sSup_image_univ_of_continuous hf (d k)

private lemma tendsto_finset_sup'_range_of_dense [Nonempty T] {f : T → ℝ} (hf : Continuous f)
    {d : ℕ → T} (hd : DenseRange d) :
    Tendsto (fun n ↦ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (fun k ↦ f (d k)))
      atTop (𝓝 (sSup (f '' Set.univ))) := by
  set M := sSup (f '' Set.univ)
  obtain ⟨t₀, -, ht₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hf.continuousOn
  have hMt₀ : f t₀ = M := by
    refine le_antisymm (le_sSup_image_univ_of_continuous hf t₀) ?_
    rw [sSup_image_univ_le_iff_of_continuous hf]
    exact fun t ↦ ht₀ (Set.mem_univ t)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hopen : IsOpen {t : T | M - ε < f t} := isOpen_lt continuous_const hf
  have hmem : t₀ ∈ {t : T | M - ε < f t} := by
    change M - ε < f t₀
    linarith
  obtain ⟨k, hk⟩ := hd.exists_mem_open hopen ⟨t₀, hmem⟩
  refine ⟨k, fun n hn ↦ ?_⟩
  have hle := finset_sup'_range_le_sSup hf d n
  have hge : f (d k) ≤
      (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (fun j ↦ f (d j)) :=
    Finset.le_sup' (fun j ↦ f (d j)) (Finset.mem_range.mpr (by omega))
  rw [Real.dist_eq, abs_lt]
  have hk' : M - ε < f (d k) := hk
  constructor <;> linarith

private lemma measurable_sSup_image_univ [Nonempty T] [SeparableSpace T]
    {Ω : Type*} [MeasurableSpace Ω] {X : T → Ω → ℝ}
    (hmeas : ∀ t, Measurable (X t)) (hcont : ∀ ω, Continuous (X · ω)) :
    Measurable (fun ω ↦ sSup ((X · ω) '' Set.univ)) := by
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq T
  refine measurable_of_tendsto_metrizable (f := fun n ω ↦
      (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (fun k ↦ X (d k) ω))
    (fun n ↦ measurable_finset_sup' Finset.nonempty_range_add_one fun k _ ↦ hmeas (d k))
    (tendsto_pi_nhds.mpr fun ω ↦ tendsto_finset_sup'_range_of_dense (hcont ω) hd)

end CompactSupHelpers

/-- Sample-path supremum `sup_{(s, t) ∈ [0, 1]^2} |W(s, t)|` on the unit square `[0, 1]^2`. -/
def unitSquareSupAbs {Ω : Type*} (W : ℝ≥0 × ℝ≥0 → Ω → ℝ) (ω : Ω) : ℝ :=
  sSup ((fun p ↦ |W p ω|) '' (Set.Icc (0 : ℝ≥0) 1 ×ˢ Set.Icc (0 : ℝ≥0) 1))

/-- Definitional expansion of `unitSquareSupAbs`. -/
theorem unitSquareSupAbs_def {Ω : Type*} (W : ℝ≥0 × ℝ≥0 → Ω → ℝ) (ω : Ω) :
    unitSquareSupAbs W ω =
      sSup ((fun p ↦ |W p ω|) '' (Set.Icc (0 : ℝ≥0) 1 ×ˢ Set.Icc (0 : ℝ≥0) 1)) := by rfl

/-- Pointwise evaluation of `unitSquareSupAbs`. -/
@[simp]
theorem unitSquareSupAbs_apply {Ω : Type*} (W : ℝ≥0 × ℝ≥0 → Ω → ℝ) (ω : Ω) :
    unitSquareSupAbs W ω =
      sSup ((fun p ↦ |W p ω|) '' (Set.Icc (0 : ℝ≥0) 1 ×ˢ Set.Icc (0 : ℝ≥0) 1)) := by rfl

private abbrev UnitSquare : Set (ℝ≥0 × ℝ≥0) :=
  Set.Icc (0 : ℝ≥0) 1 ×ˢ Set.Icc (0 : ℝ≥0) 1

private lemma isCompact_unitSquare : IsCompact UnitSquare :=
  isCompact_Icc.prod isCompact_Icc

private lemma nonempty_unitSquare : UnitSquare.Nonempty :=
  ⟨(0, 0), ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩

private lemma unitSquareSupAbs_eq_sSup_subtype {Ω : Type*} (W : ℝ≥0 × ℝ≥0 → Ω → ℝ) (ω : Ω) :
    unitSquareSupAbs W ω = sSup ((fun q : UnitSquare ↦ |W q.1 ω|) '' Set.univ) := by
  rw [unitSquareSupAbs_def]
  congr 1
  ext y
  simp [UnitSquare]

/-- For a pathwise continuous process `W` and `p ∈ [0, 1]^2`, `|W p ω| ≤ unitSquareSupAbs W ω`. -/
theorem le_unitSquareSupAbs_of_mem {Ω : Type*} {W : ℝ≥0 × ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (W · ω))
    {p : ℝ≥0 × ℝ≥0} (hp : p ∈ Set.Icc (0 : ℝ≥0) 1 ×ˢ Set.Icc (0 : ℝ≥0) 1) :
    |W p ω| ≤ unitSquareSupAbs W ω := by
  rw [unitSquareSupAbs_def]
  exact le_csSup (isCompact_unitSquare.image hcont.abs).bddAbove ⟨p, hp, rfl⟩

/-- For a pathwise continuous process `W`, `unitSquareSupAbs W ω` is nonnegative. -/
theorem unitSquareSupAbs_nonneg {Ω : Type*} {W : ℝ≥0 × ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (W · ω)) :
    0 ≤ unitSquareSupAbs W ω :=
  (abs_nonneg (W (0, 0) ω)).trans
    (le_unitSquareSupAbs_of_mem hcont ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩)

/-- For a pathwise continuous process `W` and `a : ℝ`, `unitSquareSupAbs W ω ≤ a` iff
`∀ p ∈ [0, 1]^2, |W p ω| ≤ a`. -/
theorem unitSquareSupAbs_le_iff {Ω : Type*} {W : ℝ≥0 × ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (W · ω)) (a : ℝ) :
    unitSquareSupAbs W ω ≤ a ↔
      ∀ p ∈ Set.Icc (0 : ℝ≥0) 1 ×ˢ Set.Icc (0 : ℝ≥0) 1, |W p ω| ≤ a := by
  constructor
  · intro h p hp
    exact (le_unitSquareSupAbs_of_mem hcont hp).trans h
  · intro h
    rw [unitSquareSupAbs_def]
    refine csSup_le (nonempty_unitSquare.image (fun p ↦ |W p ω|)) ?_
    rintro _ ⟨p, hp, rfl⟩
    exact h p hp

/-- Measurability of `unitSquareSupAbs W` for a coordinatewise measurable, pathwise continuous
process `W`. -/
theorem measurable_unitSquareSupAbs {Ω : Type*} [MeasurableSpace Ω]
    {W : ℝ≥0 × ℝ≥0 → Ω → ℝ} (hmeas : ∀ p, Measurable (W p)) (hcont : ∀ ω, Continuous (W · ω)) :
    Measurable (unitSquareSupAbs W) := by
  have : CompactSpace UnitSquare := isCompact_iff_compactSpace.mp isCompact_unitSquare
  have : Nonempty UnitSquare := nonempty_unitSquare.to_subtype
  have heq : unitSquareSupAbs W = fun ω ↦ sSup ((fun q : UnitSquare ↦ |W q.1 ω|) '' Set.univ) :=
    funext (unitSquareSupAbs_eq_sSup_subtype W)
  rw [heq]
  exact measurable_sSup_image_univ
    (fun q ↦ continuous_abs.measurable.comp (hmeas q.1))
    (fun ω ↦ ((hcont ω).comp continuous_subtype_val).abs)

/-! ### 2. Finite-subset Gaussian Lipschitz concentration -/

section FiniteConcentration

private lemma lipschitzWith_abs_comp {E : Type*} [PseudoMetricSpace E] {K : ℝ≥0} {f : E → ℝ}
    (hf : LipschitzWith K f) : LipschitzWith K (fun x ↦ |f x|) := by
  rw [lipschitzWith_iff_dist_le_mul] at hf ⊢
  intro x y
  rw [Real.dist_eq]
  exact (abs_abs_sub_abs_le_abs_sub (f x) (f y)).trans (by simpa [Real.dist_eq] using hf x y)

private lemma lipschitzWith_neg_comp {E : Type*} [PseudoMetricSpace E] {K : ℝ≥0} {f : E → ℝ}
    (hf : LipschitzWith K f) : LipschitzWith K (fun x ↦ -f x) := by
  rw [lipschitzWith_iff_dist_le_mul] at hf ⊢
  intro x y
  simpa [Real.dist_eq, neg_sub_neg, abs_sub_comm] using hf x y

private lemma lipschitzWith_finset_sup' {E ι : Type*} [PseudoMetricSpace E]
    {s : Finset ι} (hs : s.Nonempty) {K : ℝ≥0} {g : ι → E → ℝ}
    (hg : ∀ i ∈ s, LipschitzWith K (g i)) :
    LipschitzWith K (fun x ↦ s.sup' hs (fun i ↦ g i x)) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [Real.dist_eq, abs_le]
  have hstep : ∀ a b : E,
      s.sup' hs (fun i ↦ g i a) - s.sup' hs (fun i ↦ g i b) ≤ (K : ℝ) * dist a b := by
    intro a b
    rw [sub_le_iff_le_add]
    refine Finset.sup'_le _ _ fun i hi ↦ ?_
    have hgi : dist (g i a) (g i b) ≤ (K : ℝ) * dist a b :=
      (lipschitzWith_iff_dist_le_mul.mp (hg i hi)) a b
    rw [Real.dist_eq] at hgi
    have hle : g i b ≤ s.sup' hs (fun j ↦ g j b) := Finset.le_sup' (fun j ↦ g j b) hi
    linarith [(abs_le.mp hgi).2]
  constructor
  · have h := hstep y x
    rw [dist_comm] at h
    linarith
  · exact hstep x y

private lemma lipschitzWith_euclid_proj_one {ι : Type*} [Fintype ι] (i : ι) :
    LipschitzWith 1 (fun v : EuclideanSpace ℝ ι ↦ v i) := by
  have hnorm : ‖(EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ)‖₊ ≤ 1 := by
    rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    simpa [one_mul] using PiLp.norm_apply_le v i
  exact (EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).lipschitzWith.weaken hnorm

private lemma continuous_euclid_sup'_abs {ι : Type*} [Fintype ι]
    (hu : (Finset.univ : Finset ι).Nonempty) :
    Continuous (fun v : EuclideanSpace ℝ ι ↦ Finset.univ.sup' hu (fun i : ι ↦ |v i|)) :=
  (lipschitzWith_finset_sup' hu fun i _ ↦
    lipschitzWith_abs_comp (lipschitzWith_euclid_proj_one i)).continuous

private lemma euclid_sup'_comp_toLp_eq {T : Type*} {F : Finset T} (hF : F.Nonempty)
    (hu : (Finset.univ : Finset F).Nonempty) (ψ : ℝ → ℝ) (g : T → ℝ) :
    Finset.univ.sup' hu (fun t : F ↦ ψ ((WithLp.toLp 2 (F.restrict g)) t)) =
      F.sup' hF (fun t ↦ ψ (g t)) := by
  refine le_antisymm (Finset.sup'_le _ _ fun t _ ↦ Finset.le_sup' (fun s ↦ ψ (g s)) t.2) ?_
  refine Finset.sup'_le _ _ fun t ht ↦ ?_
  simpa using Finset.le_sup' (fun s : F ↦ ψ ((WithLp.toLp 2 (F.restrict g)) s))
    (Finset.mem_univ ⟨t, ht⟩)

private lemma finite_gaussian_lipschitz_tail {T Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Γ : T → Ω → ℝ} (hG : IsGaussianProcess Γ P) (hmean : ∀ t, P[Γ t] = 0)
    {F : Finset T} {σ : ℝ≥0} (hσ : ∀ t ∈ F, Var[Γ t; P] ≤ (σ : ℝ) ^ 2)
    (h : EuclideanSpace ℝ F → ℝ) (hh_cont : Continuous h)
    (hh_lip : ∀ {d : ℕ} (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ F),
      (∀ t : F, ‖(EuclideanSpace.proj t).comp L‖ ≤ (σ : ℝ)) → LipschitzWith σ (fun z ↦ h (L z)))
    {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ h (WithLp.toLp 2 (F.restrict (Γ · ω))) -
        ∫ ω', h (WithLp.toLp 2 (F.restrict (Γ · ω'))) ∂P} ≤
      Real.exp (-ε ^ 2 / (2 * (σ : ℝ) ^ 2)) := by
  have := hG.isProbabilityMeasure
  let X : Ω → EuclideanSpace ℝ F := fun ω ↦ WithLp.toLp 2 (F.restrict (Γ · ω))
  have hX_gauss : HasGaussianLaw X P := (hG.hasGaussianLaw F).toLp_pi 2
  have : IsGaussian (P.map X) := hX_gauss.isGaussian_map
  have hX_aemeas : AEMeasurable X P := hX_gauss.aemeasurable
  have hX_mean : ∫ x, x ∂(P.map X) = 0 := by
    change ∫ x, id x ∂(P.map X) = 0
    rw [integral_map hX_aemeas aestronglyMeasurable_id]
    ext t
    have hval : (EuclideanSpace.proj t) (∫ ω, X ω ∂P) = ∫ ω, Γ t.1 ω ∂P := by
      simpa [X] using ((EuclideanSpace.proj t).integral_comp_comm hX_gauss.integrable).symm
    simpa using hval.trans (hmean t.1)
  obtain ⟨L, hmap⟩ := IsGaussian.exists_stdGaussian_map (P.map X) hX_mean
  have hnorm : ∀ t : F, ‖(EuclideanSpace.proj t).comp L‖ ≤ (σ : ℝ) := fun t ↦ by
    have hvar_eq : ‖(EuclideanSpace.proj t).comp L‖ ^ 2 = Var[Γ t.1; P] := by
      rw [← variance_dual_stdGaussian ((EuclideanSpace.proj t).comp L)]
      have h1 := variance_map (μ := stdGaussian _)
        (EuclideanSpace.proj t).continuous.measurable.aemeasurable
        L.continuous.measurable.aemeasurable
      have h2 : Var[EuclideanSpace.proj t; P.map X] = Var[Γ t.1; P] := by
        simpa [X, Function.comp_def] using
          variance_map (EuclideanSpace.proj t).continuous.measurable.aemeasurable hX_aemeas
      change Var[⇑(EuclideanSpace.proj t) ∘ ⇑L; _] = Var[Γ t.1; P]
      rw [← h1, ← hmap, h2]
    have hsq : ‖(EuclideanSpace.proj t).comp L‖ ^ 2 ≤ (σ : ℝ) ^ 2 := hvar_eq.trans_le (hσ t.1 t.2)
    nlinarith [norm_nonneg ((EuclideanSpace.proj t).comp L), σ.coe_nonneg]
  have hint_eq : ∫ y, h (L y) ∂stdGaussian _ = ∫ ω', h (X ω') ∂P := by
    have h1 := integral_map (μ := stdGaussian _) L.continuous.measurable.aemeasurable
      hh_cont.aestronglyMeasurable
    have h2 := integral_map hX_aemeas hh_cont.aestronglyMeasurable
    rw [← h1, ← hmap, h2]
  have hmeas_set : MeasurableSet {v : EuclideanSpace ℝ F | ε ≤ h v - ∫ ω', h (X ω') ∂P} :=
    measurableSet_le measurable_const (hh_cont.measurable.sub measurable_const)
  have hprob_eq : P.real {ω | ε ≤ h (X ω) - ∫ ω', h (X ω') ∂P} =
      (stdGaussian _).real {z | ε ≤ h (L z) - ∫ y, h (L y) ∂stdGaussian _} := by
    rw [hint_eq]
    have h1 : (P.map X).real {v | ε ≤ h v - ∫ ω', h (X ω') ∂P} =
        P.real {ω | ε ≤ h (X ω) - ∫ ω', h (X ω') ∂P} := by
      rw [Measure.real_def, Measure.real_def, Measure.map_apply_of_aemeasurable hX_aemeas hmeas_set]
      rfl
    have h2 : ((stdGaussian _).map L).real {v | ε ≤ h v - ∫ ω', h (X ω') ∂P} =
        (stdGaussian _).real {z | ε ≤ h (L z) - ∫ ω', h (X ω') ∂P} := by
      rw [Measure.real_def, Measure.real_def, Measure.map_apply L.continuous.measurable hmeas_set]
      rfl
    rw [← h1, hmap, h2]
  rw [hprob_eq]
  exact measureReal_stdGaussian_sub_integral_ge_le_of_lipschitzWith (hh_lip L hnorm) hε

private lemma finite_sup'_upper_tail {T Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Γ : T → Ω → ℝ} (hG : IsGaussianProcess Γ P) (hmean : ∀ t, P[Γ t] = 0)
    {F : Finset T} (hF : F.Nonempty) {σ : ℝ≥0} (hσ : ∀ t ∈ F, Var[Γ t; P] ≤ (σ : ℝ) ^ 2)
    {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ F.sup' hF (fun t ↦ Γ t ω) - ∫ ω', F.sup' hF (fun t ↦ Γ t ω') ∂P} ≤
      Real.exp (-ε ^ 2 / (2 * (σ : ℝ) ^ 2)) := by
  have hFu : (Finset.univ : Finset F).Nonempty := let ⟨t, ht⟩ := hF; ⟨⟨t, ht⟩, Finset.mem_univ _⟩
  let h : EuclideanSpace ℝ F → ℝ := fun v ↦ Finset.univ.sup' hFu (fun t : F ↦ v t)
  have hh_lip : ∀ {d : ℕ} (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ F),
      (∀ t : F, ‖(EuclideanSpace.proj t).comp L‖ ≤ (σ : ℝ)) →
      LipschitzWith σ (fun z ↦ h (L z)) := fun L hnorm ↦
    lipschitzWith_finset_sup' hFu fun t _ ↦ ((EuclideanSpace.proj t).comp L).lipschitzWith.weaken
      (NNReal.coe_le_coe.mp (by simpa using hnorm t))
  have hh_cont : Continuous h :=
    (lipschitzWith_finset_sup' hFu fun t _ ↦ lipschitzWith_euclid_proj_one t).continuous
  have hval : ∀ ω, h (WithLp.toLp 2 (F.restrict (Γ · ω))) = F.sup' hF (fun t ↦ Γ t ω) :=
    fun ω ↦ euclid_sup'_comp_toLp_eq hF hFu id (Γ · ω)
  simpa only [hval] using finite_gaussian_lipschitz_tail hG hmean hσ h hh_cont hh_lip hε

private lemma finite_sup'_abs_lower_tail {T Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Γ : T → Ω → ℝ} (hG : IsGaussianProcess Γ P) (hmean : ∀ t, P[Γ t] = 0)
    {F : Finset T} (hF : F.Nonempty) {σ : ℝ≥0} (hσ : ∀ t ∈ F, Var[Γ t; P] ≤ (σ : ℝ) ^ 2)
    {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ (∫ ω', F.sup' hF (fun t ↦ |Γ t ω'|) ∂P) - F.sup' hF (fun t ↦ |Γ t ω|)} ≤
      Real.exp (-ε ^ 2 / (2 * (σ : ℝ) ^ 2)) := by
  have hFu : (Finset.univ : Finset F).Nonempty := let ⟨t, ht⟩ := hF; ⟨⟨t, ht⟩, Finset.mem_univ _⟩
  let h : EuclideanSpace ℝ F → ℝ := fun v ↦ -(Finset.univ.sup' hFu (fun t : F ↦ |v t|))
  have hh_lip : ∀ {d : ℕ} (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ F),
      (∀ t : F, ‖(EuclideanSpace.proj t).comp L‖ ≤ (σ : ℝ)) →
      LipschitzWith σ (fun z ↦ h (L z)) := fun L hnorm ↦
    lipschitzWith_neg_comp (lipschitzWith_finset_sup' hFu fun t _ ↦
      lipschitzWith_abs_comp (((EuclideanSpace.proj t).comp L).lipschitzWith.weaken
        (NNReal.coe_le_coe.mp (by simpa using hnorm t))))
  have hval : ∀ ω, h (WithLp.toLp 2 (F.restrict (Γ · ω))) = -(F.sup' hF (fun t ↦ |Γ t ω|)) :=
    fun ω ↦ congrArg Neg.neg (euclid_sup'_comp_toLp_eq hF hFu abs (Γ · ω))
  have hres := finite_gaussian_lipschitz_tail hG hmean hσ h (continuous_euclid_sup'_abs hFu).neg
    hh_lip hε
  simp only [hval, integral_neg] at hres
  convert hres using 2; ext ω; simp [sub_eq_add_neg, add_comm]

end FiniteConcentration

/-! ### 3. Automatic variance boundedness and integrability of the supremum -/

private lemma variance_eq_integral_sq_of_mean_zero {T Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Γ : T → Ω → ℝ}
    (hG : IsGaussianProcess Γ P) (hmean : ∀ t, P[Γ t] = 0) (t : T) :
    Var[Γ t; P] = ∫ ω, (Γ t ω) ^ 2 ∂P := by
  have := hG.isProbabilityMeasure
  rw [variance_eq_sub (hG.hasGaussianLaw_eval t).memLp_two, hmean t, zero_pow two_ne_zero, sub_zero]
  rfl

private lemma isGaussianProcess_neg {T Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Γ : T → Ω → ℝ} (hG : IsGaussianProcess Γ P) :
    IsGaussianProcess (fun t ω ↦ -Γ t ω) P := by
  simpa using hG.comp_left (fun _ ↦ -(ContinuousLinearMap.id ℝ ℝ))

section BorellTISGeneral

variable {T Ω : Type*} [TopologicalSpace T] [CompactSpace T] [Nonempty T] [SeparableSpace T]
  [MeasurableSpace Ω] {P : Measure Ω}

private lemma gaussianReal_Icc_le {v : ℝ≥0} (hv : v ≠ 0) {M : ℝ} (hM : 0 ≤ M) :
    (gaussianReal 0 v).real (Set.Icc (-M) M) ≤ M / Real.sqrt (v : ℝ) := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  rw [Measure.real_def, gaussianReal_apply_eq_integral 0 hv (Set.Icc (-M) M)]
  have hint_nonneg : 0 ≤ ∫ x in Set.Icc (-M) M, gaussianPDFReal 0 v x :=
    setIntegral_nonneg measurableSet_Icc fun x _ ↦ gaussianPDFReal_nonneg 0 v x
  rw [ENNReal.toReal_ofReal hint_nonneg]
  have hbound : ∀ x ∈ Set.Icc (-M) M, gaussianPDFReal 0 v x ≤ (Real.sqrt (2 * π * (v : ℝ)))⁻¹ := by
    intro x _
    rw [gaussianPDFReal_def]
    have hexp : Real.exp (-(x - 0) ^ 2 / (2 * (v : ℝ))) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
    calc (Real.sqrt (2 * π * (v : ℝ)))⁻¹ * Real.exp (-(x - 0) ^ 2 / (2 * (v : ℝ)))
        ≤ (Real.sqrt (2 * π * (v : ℝ)))⁻¹ * 1 := mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = (Real.sqrt (2 * π * (v : ℝ)))⁻¹ := mul_one _
  have hint_le : ∫ x in Set.Icc (-M) M, gaussianPDFReal 0 v x ≤
      ∫ _ in Set.Icc (-M) M, (Real.sqrt (2 * π * (v : ℝ)))⁻¹ :=
    setIntegral_mono_on (integrable_gaussianPDFReal 0 v).integrableOn
      (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc hbound
  have hconst : ∫ _ in Set.Icc (-M) M, (Real.sqrt (2 * π * (v : ℝ)))⁻¹ =
      (2 * M) / Real.sqrt (2 * π * (v : ℝ)) := by
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith)]
    ring
  have h2pi : 2 * Real.sqrt (v : ℝ) ≤ Real.sqrt (2 * π * (v : ℝ)) := by
    rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * π)]
    have hsqrt2 : (2 : ℝ) ≤ Real.sqrt (2 * π) :=
      Real.le_sqrt_of_sq_le (by linarith [Real.pi_gt_three])
    exact mul_le_mul_of_nonneg_right hsqrt2 (Real.sqrt_nonneg _)
  calc ∫ x in Set.Icc (-M) M, gaussianPDFReal 0 v x
      ≤ (2 * M) / Real.sqrt (2 * π * (v : ℝ)) := hint_le.trans_eq hconst
    _ ≤ (2 * M) / (2 * Real.sqrt (v : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) h2pi
    _ = M / Real.sqrt (v : ℝ) := mul_div_mul_left _ _ two_ne_zero

omit [TopologicalSpace T] [CompactSpace T] [Nonempty T] [SeparableSpace T] in
private lemma exists_nat_measureReal_sup_abs_le_ge {Γ : T → Ω → ℝ}
    (hG : IsGaussianProcess Γ P) {p : ℝ} (hp : p < 1) :
    ∃ M : ℕ, 1 ≤ M ∧ p ≤ P.real {ω | sSup ((fun t ↦ |Γ t ω|) '' Set.univ) ≤ (M : ℝ)} := by
  have := hG.isProbabilityMeasure
  set A : Ω → ℝ := fun ω ↦ sSup ((fun t ↦ |Γ t ω|) '' Set.univ)
  have hmono : Monotone fun k : ℕ ↦ {ω | A ω ≤ (k : ℝ)} := fun _ _ hk _ (hω : A _ ≤ _) ↦
    le_trans hω (by exact_mod_cast hk)
  have hunion : (⋃ k : ℕ, {ω | A ω ≤ (k : ℝ)}) = Set.univ := by
    ext ω; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact exists_nat_ge (A ω)
  have htend : Tendsto (fun k : ℕ ↦ P {ω | A ω ≤ (k : ℝ)}) atTop (𝓝 1) := by
    simpa [hunion, measure_univ, Function.comp_def] using
      tendsto_measure_iUnion_atTop (μ := P) hmono
  have htend_real : Tendsto (fun k : ℕ ↦ P.real {ω | A ω ≤ (k : ℝ)}) atTop (𝓝 1) := by
    simpa [Measure.real_def, Function.comp_def] using
      (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp htend
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp htend_real).1 p hp)
  exact ⟨max N 1, le_max_right _ _, (hN (max N 1) (le_max_left _ _)).le⟩

omit [Nonempty T] [SeparableSpace T] in
private lemma bddAbove_integral_sq_of_continuous_gaussian {Γ : T → Ω → ℝ}
    (hG : IsGaussianProcess Γ P) (hmeas : ∀ t, Measurable (Γ t))
    (hmean : ∀ t, P[Γ t] = 0) (hcont : ∀ ω, Continuous (Γ · ω)) :
    BddAbove ((fun t ↦ ∫ ω, (Γ t ω) ^ 2 ∂P) '' Set.univ) := by
  have := hG.isProbabilityMeasure
  obtain ⟨M, _, hPM⟩ := exists_nat_measureReal_sup_abs_le_ge hG (p := (3 / 4 : ℝ)) (by norm_num)
  refine ⟨(4 * (M : ℝ) / 3) ^ 2, ?_⟩
  rintro _ ⟨t, -, rfl⟩
  dsimp only; rw [← variance_eq_integral_sq_of_mean_zero hG hmean t]
  set v := Var[Γ t; P]
  have hv_nonneg : 0 ≤ v := variance_nonneg _ _
  rcases eq_or_lt_of_le hv_nonneg with hv0 | hv_pos
  · rw [← hv0]; positivity
  · let vNN : ℝ≥0 := v.toNNReal
    have hvNN_coe : (vNN : ℝ) = v := Real.coe_toNNReal v hv_nonneg
    have hvNN_ne : vNN ≠ 0 := fun h0 ↦ by
      have : v = 0 := by rw [← hvNN_coe, h0, NNReal.coe_zero]
      linarith
    have hsub : {ω | sSup ((fun s ↦ |Γ s ω|) '' Set.univ) ≤ (M : ℝ)} ⊆
        {ω | Γ t ω ∈ Set.Icc (-(M : ℝ)) (M : ℝ)} := fun ω hω ↦
      abs_le.mp ((le_sSup_image_univ_of_continuous (hcont ω).abs t).trans hω)
    have hlaw : P.map (Γ t) = gaussianReal 0 vNN := by
      simpa [hmean t, vNN] using (hG.hasGaussianLaw_eval t).map_eq_gaussianReal
    have hprob_le : (3 / 4 : ℝ) ≤ (M : ℝ) / Real.sqrt v := calc
      (3 / 4 : ℝ) ≤ P.real {ω | sSup ((fun s ↦ |Γ s ω|) '' Set.univ) ≤ (M : ℝ)} := hPM
      _ ≤ P.real (Γ t ⁻¹' Set.Icc (-(M : ℝ)) (M : ℝ)) := measureReal_mono hsub
      _ = (P.map (Γ t)).real (Set.Icc (-(M : ℝ)) (M : ℝ)) := by
          rw [Measure.real_def, Measure.real_def, Measure.map_apply (hmeas t) measurableSet_Icc]
      _ = (gaussianReal 0 vNN).real (Set.Icc (-(M : ℝ)) (M : ℝ)) := by rw [hlaw]
      _ ≤ (M : ℝ) / Real.sqrt (vNN : ℝ) := gaussianReal_Icc_le hvNN_ne (Nat.cast_nonneg M)
      _ = (M : ℝ) / Real.sqrt v := by rw [hvNN_coe]
    have hsqrt_pos : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv_pos
    have hsqrt_le : Real.sqrt v ≤ 4 * (M : ℝ) / 3 := by
      rw [le_div_iff₀ hsqrt_pos] at hprob_le; linarith
    have hsq := mul_self_le_mul_self hsqrt_pos.le hsqrt_le
    rw [Real.mul_self_sqrt hv_nonneg] at hsq; simpa [sq] using hsq

private lemma ae_zero_of_sup_variance_eq_zero {Γ : T → Ω → ℝ}
    (hG : IsGaussianProcess Γ P) (hmeas : ∀ t, Measurable (Γ t))
    (hmean : ∀ t, P[Γ t] = 0) (hcont : ∀ ω, Continuous (Γ · ω))
    (hσ0 : sSup ((fun t ↦ ∫ ω, (Γ t ω) ^ 2 ∂P) '' Set.univ) = 0) :
    ∀ᵐ ω ∂P, ∀ t : T, Γ t ω = 0 := by
  have := hG.isProbabilityMeasure
  have hbdd := bddAbove_integral_sq_of_continuous_gaussian hG hmeas hmean hcont
  have ht_zero : ∀ t : T, Γ t =ᵐ[P] 0 := fun t ↦ by
    have hle : ∫ ω, (Γ t ω) ^ 2 ∂P ≤ 0 := hσ0 ▸ le_csSup hbdd ⟨t, Set.mem_univ t, rfl⟩
    have hge : 0 ≤ ∫ ω, (Γ t ω) ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg _
    have hvar0 : Var[Γ t; P] = 0 := by
      rw [variance_eq_integral_sq_of_mean_zero hG hmean t]; linarith
    have hlaw : P.map (Γ t) = Measure.dirac 0 := by
      simpa [hmean t, hvar0] using (hG.hasGaussianLaw_eval t).map_eq_gaussianReal
    refine ae_iff.mpr ?_
    have hset : {a : Ω | ¬Γ t a = (0 : Ω → ℝ) a} = Γ t ⁻¹' ({(0 : ℝ)}ᶜ) := by ext ω; simp
    rw [hset, ← Measure.map_apply (hmeas t) (measurableSet_singleton (0 : ℝ)).compl, hlaw]; simp
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq T
  filter_upwards [ae_all_iff.mpr fun k ↦ ht_zero (d k)] with ω hω t
  have hsub : Set.range d ⊆ {s : T | Γ s ω = 0} := by rintro _ ⟨k, rfl⟩; exact hω k
  have hcl := closure_minimal hsub (isClosed_eq (hcont ω) continuous_const)
  rw [hd.closure_eq] at hcl; exact hcl (Set.mem_univ t)

omit [TopologicalSpace T] [CompactSpace T] [Nonempty T] [SeparableSpace T] in
private lemma integrable_finset_sup'_of_gaussian {Γ : T → Ω → ℝ}
    (hG : IsGaussianProcess Γ P) (hmeas : ∀ t, Measurable (Γ t))
    {F : Finset T} (hF : F.Nonempty) {ψ : ℝ → ℝ} (hψ_meas : Measurable ψ)
    (hψ_le : ∀ x, |ψ x| ≤ |x|) :
    Integrable (fun ω ↦ F.sup' hF (fun t ↦ ψ (Γ t ω))) P := by
  have hdom : Integrable (fun ω ↦ ∑ t ∈ F, |Γ t ω|) P :=
    integrable_finsetSum F fun t _ ↦ (hG.hasGaussianLaw_eval t).integrable.abs
  have hm := measurable_finset_sup' hF fun t _ ↦ hψ_meas.comp (hmeas t)
  refine hdom.mono' hm.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_le]
  obtain ⟨t₀, ht₀⟩ := hF
  constructor
  · have h1 := neg_le_neg (Finset.single_le_sum (fun s _ ↦ abs_nonneg (Γ s ω)) ht₀)
    have h2 : -|Γ t₀ ω| ≤ ψ (Γ t₀ ω) := (neg_le_neg (hψ_le _)).trans (neg_abs_le _)
    exact h1.trans (h2.trans (Finset.le_sup' (fun s ↦ ψ (Γ s ω)) ht₀))
  · exact Finset.sup'_le _ _ fun t ht ↦ ((le_abs_self _).trans (hψ_le _)).trans
      (Finset.single_le_sum (fun s _ ↦ abs_nonneg (Γ s ω)) ht)

/-- **Finiteness of `m = 𝔼[sup_T |Γ|]` (Lemma 5.1, `\label{lem:borell}`, line 464)**:
for a centered Gaussian field `Γ` with continuous sample paths on a compact, nonempty, separable
space `T`, `ω ↦ sup_{t ∈ T} |Γ(t, ω)|` is `P`-integrable. -/
theorem borell_tis_integrable_sup_abs {Γ : T → Ω → ℝ}
    (hG : IsGaussianProcess Γ P) (hmeas : ∀ t, Measurable (Γ t))
    (hmean : ∀ t, P[Γ t] = 0) (hcont : ∀ ω, Continuous (Γ · ω)) :
    Integrable (fun ω ↦ sSup ((fun t ↦ |Γ t ω|) '' Set.univ)) P := by
  classical
  have := hG.isProbabilityMeasure
  set A : Ω → ℝ := fun ω ↦ sSup ((fun t ↦ |Γ t ω|) '' Set.univ)
  set σ2 : ℝ := sSup ((fun t ↦ ∫ ω, (Γ t ω) ^ 2 ∂P) '' Set.univ)
  have hA_meas : Measurable A :=
    measurable_sSup_image_univ (fun t ↦ continuous_abs.measurable.comp (hmeas t))
      (fun ω ↦ (hcont ω).abs)
  have hA_nonneg : ∀ ω, 0 ≤ A ω := fun ω ↦ let ⟨t₀⟩ := ‹Nonempty T›
    (abs_nonneg (Γ t₀ ω)).trans (le_sSup_image_univ_of_continuous (hcont ω).abs t₀)
  have hbdd := bddAbove_integral_sq_of_continuous_gaussian hG hmeas hmean hcont
  have hσ2_nonneg : 0 ≤ σ2 := let ⟨t₀⟩ := ‹Nonempty T›
    (integral_nonneg fun ω ↦ sq_nonneg (Γ t₀ ω)).trans (le_csSup hbdd ⟨t₀, Set.mem_univ t₀, rfl⟩)
  rcases eq_or_lt_of_le hσ2_nonneg with hσ0 | hσ_pos
  · refine (integrable_zero Ω ℝ P).congr ?_
    filter_upwards [ae_zero_of_sup_variance_eq_zero hG hmeas hmean hcont hσ0.symm] with ω hω
    symm; refine le_antisymm ?_ (hA_nonneg ω)
    rw [sSup_image_univ_le_iff_of_continuous (hcont ω).abs]; intro t; simp [hω t]
  · let σ : ℝ≥0 := Real.toNNReal (Real.sqrt σ2)
    have hσ_sq : (σ : ℝ) ^ 2 = σ2 := by
      rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _), Real.sq_sqrt hσ2_nonneg]
    have hvar_le : ∀ t : T, Var[Γ t; P] ≤ (σ : ℝ) ^ 2 := fun t ↦ by
      rw [hσ_sq, variance_eq_integral_sq_of_mean_zero hG hmean t]
      exact le_csSup hbdd ⟨t, Set.mem_univ t, rfl⟩
    obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq T
    obtain ⟨M₀, _, hPM₀⟩ := exists_nat_measureReal_sup_abs_le_ge hG (p := (1 / 2 : ℝ)) (by norm_num)
    let F : ℕ → Finset T := fun n ↦ (Finset.range (n + 1)).image d
    have hF_ne : ∀ n, (F n).Nonempty := fun n ↦ Finset.nonempty_range_add_one.image d
    let An : ℕ → Ω → ℝ := fun n ω ↦ (F n).sup' (hF_ne n) (fun t ↦ |Γ t ω|)
    have hAn_eq : ∀ n ω, An n ω =
        (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (fun k ↦ |Γ (d k) ω|) :=
      fun n ω ↦ finset_sup'_image_range d (fun t ↦ |Γ t ω|) n
    have hAn_meas : ∀ n, Measurable (An n) := fun n ↦
      measurable_finset_sup' (hF_ne n) fun t _ ↦ continuous_abs.measurable.comp (hmeas t)
    have hAn_nonneg : ∀ n ω, 0 ≤ An n ω := fun n ω ↦ let ⟨t, ht⟩ := hF_ne n
      (abs_nonneg (Γ t ω)).trans (Finset.le_sup' (fun s ↦ |Γ s ω|) ht)
    have hAn_int : ∀ n, Integrable (An n) P := fun n ↦
      integrable_finset_sup'_of_gaussian hG hmeas (hF_ne n) continuous_abs.measurable
        (fun x ↦ (abs_abs x).le)
    set C : ℝ := (M₀ : ℝ) + Real.sqrt (2 * σ2 * Real.log 2)
    have hAn_mean_le : ∀ n, ∫ ω, An n ω ∂P ≤ C := fun n ↦ by
      by_cases hle : ∫ ω, An n ω ∂P ≤ (M₀ : ℝ)
      · exact hle.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))
      · push Not at hle
        set ε : ℝ := (∫ ω, An n ω ∂P) - (M₀ : ℝ)
        have hsub : {ω | A ω ≤ (M₀ : ℝ)} ⊆ {ω | ε ≤ (∫ ω', An n ω' ∂P) - An n ω} := by
          intro ω (hω' : A ω ≤ (M₀ : ℝ))
          have hAn_le : An n ω ≤ A ω := by
            rw [hAn_eq n ω]; exact finset_sup'_range_le_sSup (hcont ω).abs d n
          change ε ≤ (∫ ω', An n ω' ∂P) - An n ω; linarith
        have htail := finite_sup'_abs_lower_tail hG hmean (hF_ne n) (fun t _ ↦ hvar_le t)
          (sub_pos.mpr hle).le
        rw [hσ_sq] at htail
        have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-ε ^ 2 / (2 * σ2)) :=
          hPM₀.trans ((measureReal_mono hsub).trans htail)
        have hlog : -Real.log 2 ≤ -ε ^ 2 / (2 * σ2) := by
          have := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2) hhalf
          rwa [Real.log_exp, one_div, Real.log_inv] at this
        have hε2 : ε ^ 2 ≤ 2 * σ2 * Real.log 2 := by
          have hden : 0 < 2 * σ2 := by positivity
          have hmul := mul_le_mul_of_nonneg_right hlog hden.le
          rw [div_mul_cancel₀ _ hden.ne'] at hmul; linarith
        have hε_le := Real.le_sqrt_of_sq_le hε2
        dsimp [C, ε] at hε_le ⊢; linarith
    have hAn_mono : Monotone fun n ω ↦ ENNReal.ofReal (An n ω) := fun m n hmn ω ↦ by
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hAn_eq m ω, hAn_eq n ω]; exact finset_sup'_range_mono (fun k ↦ |Γ (d k) ω|) hmn
    have hA_iSup : ∀ ω, ENNReal.ofReal (A ω) = ⨆ n, ENNReal.ofReal (An n ω) := fun ω ↦ by
      have htend : Tendsto (fun n ↦ ENNReal.ofReal (An n ω)) atTop (𝓝 (ENNReal.ofReal (A ω))) :=
        (ENNReal.continuous_ofReal.tendsto (A ω)).comp
          (by simpa only [hAn_eq] using tendsto_finset_sup'_range_of_dense (hcont ω).abs hd)
      exact tendsto_nhds_unique htend (tendsto_atTop_iSup fun m n hmn ↦ hAn_mono hmn ω)
    refine ⟨hA_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hA_nonneg)]
    have heq_fun : (fun ω ↦ ENNReal.ofReal (A ω)) = fun ω ↦ ⨆ n, ENNReal.ofReal (An n ω) :=
      funext hA_iSup
    rw [heq_fun, lintegral_iSup (f := fun n ω ↦ ENNReal.ofReal (An n ω))
      (fun n ↦ ENNReal.measurable_ofReal.comp (hAn_meas n)) hAn_mono]
    refine lt_of_le_of_lt (iSup_le fun n ↦ ?_) (ENNReal.ofReal_lt_top (r := C))
    rw [← ofReal_integral_eq_lintegral_ofReal (hAn_int n) (Eventually.of_forall (hAn_nonneg n))]
    exact ENNReal.ofReal_le_ofReal (hAn_mean_le n)

private lemma borell_tis_integrable_sup {Γ : T → Ω → ℝ}
    (hG : IsGaussianProcess Γ P) (hmeas : ∀ t, Measurable (Γ t))
    (hmean : ∀ t, P[Γ t] = 0) (hcont : ∀ ω, Continuous (Γ · ω)) :
    Integrable (fun ω ↦ sSup ((Γ · ω) '' Set.univ)) P := by
  refine (borell_tis_integrable_sup_abs hG hmeas hmean hcont).mono'
    (measurable_sSup_image_univ hmeas hcont).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_le]
  obtain ⟨t₀⟩ := ‹Nonempty T›
  exact ⟨(neg_le_neg (le_sSup_image_univ_of_continuous (hcont ω).abs t₀)).trans
      ((neg_abs_le _).trans (le_sSup_image_univ_of_continuous (hcont ω) t₀)),
    (sSup_image_univ_le_iff_of_continuous (hcont ω) _).mpr fun t ↦
      (le_abs_self (Γ t ω)).trans (le_sSup_image_univ_of_continuous (hcont ω).abs t)⟩

/-! ### 4. One-sided and two-sided Borell–TIS inequalities (Lemma 5.1) -/

/-- **One-sided Borell–TIS upper tail inequality (Lemma 5.1 proof, line 477)**:
`P(sup_T Γ > 𝔼[sup_T Γ] + x) ≤ exp(-x^2 / (2 σ²))` for `x > 0`. -/
theorem borell_tis_sup {Γ : T → Ω → ℝ}
    (hG : IsGaussianProcess Γ P) (hmeas : ∀ t, Measurable (Γ t))
    (hmean : ∀ t, P[Γ t] = 0) (hcont : ∀ ω, Continuous (Γ · ω))
    {x : ℝ} (hx : 0 < x) :
    P.real {ω | (∫ ω', sSup ((Γ · ω') '' Set.univ) ∂P) + x < sSup ((Γ · ω) '' Set.univ)} ≤
      Real.exp (-x ^ 2 / (2 * sSup ((fun t ↦ ∫ ω, (Γ t ω) ^ 2 ∂P) '' Set.univ))) := by
  classical
  have := hG.isProbabilityMeasure
  set M : Ω → ℝ := fun ω ↦ sSup ((Γ · ω) '' Set.univ)
  set σ2 : ℝ := sSup ((fun t ↦ ∫ ω, (Γ t ω) ^ 2 ∂P) '' Set.univ)
  have hbdd := bddAbove_integral_sq_of_continuous_gaussian hG hmeas hmean hcont
  have hσ2_nonneg : 0 ≤ σ2 := let ⟨t₀⟩ := ‹Nonempty T›
    (integral_nonneg fun ω ↦ sq_nonneg (Γ t₀ ω)).trans (le_csSup hbdd ⟨t₀, Set.mem_univ t₀, rfl⟩)
  let σ : ℝ≥0 := Real.toNNReal (Real.sqrt σ2)
  have hσ_sq : (σ : ℝ) ^ 2 = σ2 := by
    rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _), Real.sq_sqrt hσ2_nonneg]
  have hvar_le : ∀ t : T, Var[Γ t; P] ≤ (σ : ℝ) ^ 2 := fun t ↦ by
    rw [hσ_sq, variance_eq_integral_sq_of_mean_zero hG hmean t]
    exact le_csSup hbdd ⟨t, Set.mem_univ t, rfl⟩
  have hintM : Integrable M P := borell_tis_integrable_sup hG hmeas hmean hcont
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq T
  let F : ℕ → Finset T := fun n ↦ (Finset.range (n + 1)).image d
  have hF_ne : ∀ n, (F n).Nonempty := fun n ↦ Finset.nonempty_range_add_one.image d
  let Mn : ℕ → Ω → ℝ := fun n ω ↦ (F n).sup' (hF_ne n) (fun t ↦ Γ t ω)
  have hMn_eq : ∀ n ω, Mn n ω =
      (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (fun k ↦ Γ (d k) ω) :=
    fun n ω ↦ finset_sup'_image_range d (fun t ↦ Γ t ω) n
  have hMn_le : ∀ n ω, Mn n ω ≤ M ω := fun n ω ↦ by
    rw [hMn_eq n ω]; exact finset_sup'_range_le_sSup (hcont ω) d n
  have hMn_int : ∀ n, Integrable (Mn n) P := fun n ↦
    integrable_finset_sup'_of_gaussian hG hmeas (hF_ne n) measurable_id (fun _ ↦ le_rfl)
  have hbound_n : ∀ n,
      P.real {ω | (∫ ω', M ω' ∂P) + x < Mn n ω} ≤ Real.exp (-x ^ 2 / (2 * σ2)) := fun n ↦ by
    have hint_le := integral_mono (hMn_int n) hintM (hMn_le n)
    have hsub : {ω | (∫ ω', M ω' ∂P) + x < Mn n ω} ⊆
        {ω | x ≤ Mn n ω - ∫ ω', Mn n ω' ∂P} := fun ω (hω' : (∫ ω', M ω' ∂P) + x < Mn n ω) ↦ by
      change x ≤ Mn n ω - ∫ ω', Mn n ω' ∂P; linarith
    have htail := finite_sup'_upper_tail hG hmean (hF_ne n) (fun t _ ↦ hvar_le t) hx.le
    rw [hσ_sq] at htail
    exact (measureReal_mono hsub).trans htail
  have hmono_sets : Monotone fun n ↦ {ω | (∫ ω', M ω' ∂P) + x < Mn n ω} :=
    fun m n hmn ω (hω' : (∫ ω', M ω' ∂P) + x < Mn m ω) ↦
      lt_of_lt_of_le hω' (by rw [hMn_eq m ω, hMn_eq n ω]; exact finset_sup'_range_mono _ hmn)
  have hunion : (⋃ n, {ω | (∫ ω', M ω' ∂P) + x < Mn n ω}) =
      {ω | (∫ ω', M ω' ∂P) + x < M ω} := by
    ext ω; simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    refine ⟨fun ⟨n, hn⟩ ↦ lt_of_lt_of_le hn (hMn_le n ω), fun hlt ↦ ?_⟩
    have htend : Tendsto (fun n ↦ Mn n ω) atTop (𝓝 (M ω)) := by
      simpa only [hMn_eq] using tendsto_finset_sup'_range_of_dense (hcont ω) hd
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      ((tendsto_order.mp htend).1 ((∫ ω', M ω' ∂P) + x) hlt)
    exact ⟨N, hN N le_rfl⟩
  have htend_meas : Tendsto (fun n ↦ P {ω | (∫ ω', M ω' ∂P) + x < Mn n ω}) atTop
      (𝓝 (P {ω | (∫ ω', M ω' ∂P) + x < M ω})) := by
    simpa only [hunion, Function.comp_def] using tendsto_measure_iUnion_atTop (μ := P) hmono_sets
  exact le_of_tendsto
    ((ENNReal.continuousAt_toReal (measure_ne_top P _)).tendsto.comp htend_meas)
    (Eventually.of_forall hbound_n)

/-- **One-sided Borell–TIS lower tail inequality (Lemma 5.1 proof, line 479)**:
`P(inf_T Γ < 𝔼[inf_T Γ] - x) ≤ exp(-x^2 / (2 σ²))` for `x > 0`. -/
theorem borell_tis_inf {Γ : T → Ω → ℝ}
    (hG : IsGaussianProcess Γ P) (hmeas : ∀ t, Measurable (Γ t))
    (hmean : ∀ t, P[Γ t] = 0) (hcont : ∀ ω, Continuous (Γ · ω))
    {x : ℝ} (hx : 0 < x) :
    P.real {ω | sInf ((Γ · ω) '' Set.univ) < (∫ ω', sInf ((Γ · ω') '' Set.univ) ∂P) - x} ≤
      Real.exp (-x ^ 2 / (2 * sSup ((fun t ↦ ∫ ω, (Γ t ω) ^ 2 ∂P) '' Set.univ))) := by
  have hneg := borell_tis_sup (Γ := fun t ω ↦ -Γ t ω) (isGaussianProcess_neg hG)
    (fun t ↦ (hmeas t).neg) (fun t ↦ by rw [integral_neg, hmean t, neg_zero])
    (fun ω ↦ (hcont ω).neg) hx
  have hsup_eq : ∀ ω,
      sSup ((fun t ↦ -Γ t ω) '' Set.univ) = -sInf ((Γ · ω) '' Set.univ) := fun ω ↦ by
    have himg : (fun t ↦ -Γ t ω) '' Set.univ = -((Γ · ω) '' Set.univ) := by
      ext y; simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_neg]
      exact ⟨fun ⟨t, ht⟩ ↦ ⟨t, by linarith⟩, fun ⟨t, ht⟩ ↦ ⟨t, by linarith⟩⟩
    rw [himg, Real.sInf_def, neg_neg]
  have hvar_eq : (fun t ↦ ∫ ω, (-Γ t ω) ^ 2 ∂P) = fun t ↦ ∫ ω, (Γ t ω) ^ 2 ∂P := by
    ext t; simp only [neg_sq]
  simp only [hsup_eq, integral_neg, hvar_eq] at hneg
  convert hneg using 2; ext ω; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith

/-- **Lemma 5.1 (`\label{lem:borell}`, Borell–TIS inequality, Section 5, line 466)**:
for a centered Gaussian field `Γ` with continuous sample paths on a compact, nonempty, separable
space `T`, with `σ² = sup_{t ∈ T} 𝔼[Γ(t)^2]` and `m = 𝔼[sup_T |Γ|]`, for every `x > 0`,
`P(sup_T |Γ| > m + x) ≤ 2 exp(-x^2 / (2 σ²))`. -/
theorem borell_tis_abs_sup {Γ : T → Ω → ℝ}
    (hG : IsGaussianProcess Γ P) (hmeas : ∀ t, Measurable (Γ t))
    (hmean : ∀ t, P[Γ t] = 0) (hcont : ∀ ω, Continuous (Γ · ω))
    {x : ℝ} (hx : 0 < x) :
    P.real {ω | (∫ ω', sSup ((fun t ↦ |Γ t ω'|) '' Set.univ) ∂P) + x <
        sSup ((fun t ↦ |Γ t ω|) '' Set.univ)} ≤
      2 * Real.exp (-x ^ 2 / (2 * sSup ((fun t ↦ ∫ ω, (Γ t ω) ^ 2 ∂P) '' Set.univ))) := by
  have := hG.isProbabilityMeasure
  set A : Ω → ℝ := fun ω ↦ sSup ((fun t ↦ |Γ t ω|) '' Set.univ)
  set M₁ : Ω → ℝ := fun ω ↦ sSup ((Γ · ω) '' Set.univ)
  set M₂ : Ω → ℝ := fun ω ↦ sSup ((fun t ↦ -Γ t ω) '' Set.univ)
  set σ2 : ℝ := sSup ((fun t ↦ ∫ ω, (Γ t ω) ^ 2 ∂P) '' Set.univ)
  have hnegG := isGaussianProcess_neg hG
  have hneg_meas : ∀ t, Measurable (fun ω ↦ -Γ t ω) := fun t ↦ (hmeas t).neg
  have hneg_mean : ∀ t, P[fun ω ↦ -Γ t ω] = 0 := fun t ↦ by rw [integral_neg, hmean t, neg_zero]
  have hneg_cont : ∀ ω, Continuous (fun t ↦ -Γ t ω) := fun ω ↦ (hcont ω).neg
  have hintA := borell_tis_integrable_sup_abs hG hmeas hmean hcont
  have hint1_le : ∫ ω', M₁ ω' ∂P ≤ ∫ ω', A ω' ∂P :=
    integral_mono (borell_tis_integrable_sup hG hmeas hmean hcont) hintA fun ω ↦
      (sSup_image_univ_le_iff_of_continuous (hcont ω) _).mpr fun t ↦
        (le_abs_self (Γ t ω)).trans (le_sSup_image_univ_of_continuous (hcont ω).abs t)
  have hint2_le : ∫ ω', M₂ ω' ∂P ≤ ∫ ω', A ω' ∂P :=
    integral_mono (borell_tis_integrable_sup hnegG hneg_meas hneg_mean hneg_cont) hintA fun ω ↦
      (sSup_image_univ_le_iff_of_continuous (hneg_cont ω) _).mpr fun t ↦
        (neg_le_abs (Γ t ω)).trans (le_sSup_image_univ_of_continuous (hcont ω).abs t)
  have hA_le_max : ∀ ω, A ω ≤ max (M₁ ω) (M₂ ω) := fun ω ↦
    (sSup_image_univ_le_iff_of_continuous (hcont ω).abs _).mpr fun t ↦ by
      rw [abs_eq_max_neg]
      exact max_le_max (le_sSup_image_univ_of_continuous (hcont ω) t)
        (le_sSup_image_univ_of_continuous (hneg_cont ω) t)
  have hsub : {ω | (∫ ω', A ω' ∂P) + x < A ω} ⊆
      {ω | (∫ ω', M₁ ω' ∂P) + x < M₁ ω} ∪ {ω | (∫ ω', M₂ ω' ∂P) + x < M₂ ω} := fun ω hω ↦ by
    rcases lt_max_iff.mp (lt_of_lt_of_le hω (hA_le_max ω)) with h1 | h2
    · exact Or.inl (by change (∫ ω', M₁ ω' ∂P) + x < M₁ ω; linarith)
    · exact Or.inr (by change (∫ ω', M₂ ω' ∂P) + x < M₂ ω; linarith)
  have h1 := borell_tis_sup hG hmeas hmean hcont hx
  have h2 := borell_tis_sup hnegG hneg_meas hneg_mean hneg_cont hx
  have hvar_eq : (fun t ↦ ∫ ω, (-Γ t ω) ^ 2 ∂P) = fun t ↦ ∫ ω, (Γ t ω) ^ 2 ∂P := by
    ext t; simp only [neg_sq]
  rw [hvar_eq] at h2
  calc P.real {ω | (∫ ω', A ω' ∂P) + x < A ω}
      ≤ P.real ({ω | (∫ ω', M₁ ω' ∂P) + x < M₁ ω} ∪ {ω | (∫ ω', M₂ ω' ∂P) + x < M₂ ω}) :=
        measureReal_mono hsub
    _ ≤ P.real {ω | (∫ ω', M₁ ω' ∂P) + x < M₁ ω} + P.real {ω | (∫ ω', M₂ ω' ∂P) + x < M₂ ω} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-x ^ 2 / (2 * σ2)) + Real.exp (-x ^ 2 / (2 * σ2)) := add_le_add h1 h2
    _ = 2 * Real.exp (-x ^ 2 / (2 * σ2)) := (two_mul _).symm

end BorellTISGeneral

/-! ### 5. Brownian sheet specialization on `[0, 1]^2` -/

section BrownianSheetSpecialization

private lemma sSup_variance_unitSquare_eq_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 × ℝ≥0 → Ω → ℝ} (hW : IsBrownianSheet W P) :
    sSup ((fun q : UnitSquare ↦ ∫ ω, (W q.1 ω) ^ 2 ∂P) '' Set.univ) = 1 := by
  have : Nonempty UnitSquare := nonempty_unitSquare.to_subtype
  have hval : ∀ q : UnitSquare, ∫ ω, (W q.1 ω) ^ 2 ∂P = (q.1.1 : ℝ) * (q.1.2 : ℝ) := fun q ↦ by
    simpa only [sq, min_self] using hW.integral_mul_eval q.1 q.1
  have hle1 : ∀ q : UnitSquare, ∫ ω, (W q.1 ω) ^ 2 ∂P ≤ 1 := fun q ↦ by
    rw [hval q]
    calc (q.1.1 : ℝ) * (q.1.2 : ℝ)
        ≤ 1 * 1 := mul_le_mul (by exact_mod_cast q.2.1.2) (by exact_mod_cast q.2.2.2)
          (NNReal.coe_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hbdd : BddAbove ((fun q : UnitSquare ↦ ∫ ω, (W q.1 ω) ^ 2 ∂P) '' Set.univ) :=
    ⟨1, by rintro _ ⟨q, -, rfl⟩; exact hle1 q⟩
  refine le_antisymm ?_ ?_
  · refine csSup_le ((Set.univ_nonempty (α := UnitSquare)).image _) ?_
    rintro _ ⟨q, -, rfl⟩
    exact hle1 q
  · let q1 : UnitSquare := ⟨(1, 1), ⟨zero_le_one, le_rfl⟩, ⟨zero_le_one, le_rfl⟩⟩
    have hq1 : ∫ ω, (W q1.1 ω) ^ 2 ∂P = 1 := by rw [hval q1]; simp [q1]
    rw [← hq1]
    exact le_csSup hbdd ⟨q1, Set.mem_univ q1, rfl⟩

/-- Integrability of `unitSquareSupAbs W` for any Brownian sheet `W`. -/
theorem IsBrownianSheet.integrable_unitSquareSupAbs {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 × ℝ≥0 → Ω → ℝ} (hW : IsBrownianSheet W P) :
    Integrable (unitSquareSupAbs W) P := by
  have : CompactSpace UnitSquare := isCompact_iff_compactSpace.mp isCompact_unitSquare
  have : Nonempty UnitSquare := nonempty_unitSquare.to_subtype
  have heq : unitSquareSupAbs W = fun ω ↦ sSup ((fun q : UnitSquare ↦ |W q.1 ω|) '' Set.univ) :=
    funext (unitSquareSupAbs_eq_sSup_subtype W)
  rw [heq]
  exact borell_tis_integrable_sup_abs (T := UnitSquare)
    (hW.isGaussianProcess.comp_right Subtype.val)
    (fun q ↦ hW.measurable q.1)
    (fun q ↦ hW.integral_eval q.1)
    (fun ω ↦ (hW.continuous ω).comp continuous_subtype_val)

/-- Nonnegativity of `𝔼[sup_{[0, 1]^2} |W|]` for any Brownian sheet `W`. -/
theorem IsBrownianSheet.integral_unitSquareSupAbs_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 × ℝ≥0 → Ω → ℝ} (hW : IsBrownianSheet W P) :
    0 ≤ ∫ ω, unitSquareSupAbs W ω ∂P :=
  integral_nonneg fun ω ↦ unitSquareSupAbs_nonneg (hW.continuous ω)

/-- **Borell–TIS tail inequality for the Brownian sheet on `[0, 1]^2`** (Sections 4.2 and 4.3.2,
lines 325 and 421): for every `x > 0`,
`P(sup_{[0, 1]^2} |W| > 𝔼[sup_{[0, 1]^2} |W|] + x) ≤ 2 exp(-x^2 / 2)`. -/
theorem IsBrownianSheet.measureReal_unitSquareSupAbs_gt_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 × ℝ≥0 → Ω → ℝ} (hW : IsBrownianSheet W P)
    {x : ℝ} (hx : 0 < x) :
    P.real {ω | (∫ ω', unitSquareSupAbs W ω' ∂P) + x < unitSquareSupAbs W ω} ≤
      2 * Real.exp (-x ^ 2 / 2) := by
  have : CompactSpace UnitSquare := isCompact_iff_compactSpace.mp isCompact_unitSquare
  have : Nonempty UnitSquare := nonempty_unitSquare.to_subtype
  have h := borell_tis_abs_sup (T := UnitSquare)
    (hW.isGaussianProcess.comp_right Subtype.val)
    (fun q ↦ hW.measurable q.1)
    (fun q ↦ hW.integral_eval q.1)
    (fun ω ↦ (hW.continuous ω).comp continuous_subtype_val) hx
  dsimp only [Function.comp_def] at h
  rw [sSup_variance_unitSquare_eq_one hW, mul_one] at h
  have heq : ∀ ω, sSup ((fun q : UnitSquare ↦ |W q.1 ω|) '' Set.univ) = unitSquareSupAbs W ω :=
    fun ω ↦ (unitSquareSupAbs_eq_sSup_subtype W ω).symm
  simpa only [heq] using h

private lemma IsBrownianSheet.mean_inner_toLp_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 × ℝ≥0 → Ω → ℝ} (hW : IsBrownianSheet W P)
    (F : Finset (ℝ≥0 × ℝ≥0)) (t : EuclideanSpace ℝ F) :
    ∫ ω, inner ℝ t (WithLp.toLp 2 (F.restrict (W · ω))) ∂P = 0 := by
  have hinner : (fun ω ↦ inner ℝ t (WithLp.toLp 2 (F.restrict (W · ω)))) =
      fun ω ↦ ∑ p : F, W p.1 ω * t p := by
    ext ω
    simp [PiLp.inner_apply, RCLike.inner_apply]
  rw [hinner, integral_finsetSum _ fun p _ ↦ (hW.integrable_eval p.1).mul_const (t p)]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  rw [integral_mul_const, hW.integral_eval p.1, zero_mul]

private lemma IsBrownianSheet.var_inner_toLp_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 × ℝ≥0 → Ω → ℝ} (hW : IsBrownianSheet W P)
    (F : Finset (ℝ≥0 × ℝ≥0)) (t : EuclideanSpace ℝ F) :
    Var[fun ω ↦ inner ℝ t (WithLp.toLp 2 (F.restrict (W · ω))); P] =
      ∑ p : F, ∑ q : F, t p * t q * ((min p.1.1 q.1.1 : ℝ) * (min p.1.2 q.1.2 : ℝ)) := by
  have := hW.isProbabilityMeasure
  have hX : HasGaussianLaw (fun ω ↦ WithLp.toLp 2 (F.restrict (W · ω))) P :=
    (hW.isGaussianProcess.hasGaussianLaw F).toLp_pi 2
  have hL : HasGaussianLaw (fun ω ↦ inner ℝ t (WithLp.toLp 2 (F.restrict (W · ω)))) P :=
    hX.map_fun (innerSL ℝ t)
  rw [variance_eq_sub hL.memLp_two, hW.mean_inner_toLp_eq_zero F t, zero_pow two_ne_zero, sub_zero]
  have hsq : (fun ω ↦ inner ℝ t (WithLp.toLp 2 (F.restrict (W · ω))) ^ 2) =
      fun ω ↦ ∑ p : F, ∑ q : F, t p * t q * (W p.1 ω * W q.1 ω) := by
    ext ω
    have hinner : inner ℝ t (WithLp.toLp 2 (F.restrict (W · ω))) = ∑ p : F, t p * W p.1 ω := by
      simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]
    rw [hinner, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    ring
  change ∫ ω, inner ℝ t (WithLp.toLp 2 (F.restrict (W · ω))) ^ 2 ∂P = _
  rw [hsq, integral_finsetSum]
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [integral_const_mul, hW.integral_mul_eval p.1 q.1]
    · intro q _
      exact ((hW.memLp_two_eval p.1).integrable_mul (hW.memLp_two_eval q.1)).const_mul _
  · intro p _
    exact integrable_finsetSum _ fun q _ ↦
      ((hW.memLp_two_eval p.1).integrable_mul (hW.memLp_two_eval q.1)).const_mul _

private lemma IsBrownianSheet.map_toLp_eq {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {W₁ : ℝ≥0 × ℝ≥0 → Ω₁ → ℝ} {W₂ : ℝ≥0 × ℝ≥0 → Ω₂ → ℝ}
    (hW₁ : IsBrownianSheet W₁ P₁) (hW₂ : IsBrownianSheet W₂ P₂) (F : Finset (ℝ≥0 × ℝ≥0)) :
    P₁.map (fun ω ↦ WithLp.toLp 2 (F.restrict (W₁ · ω))) =
      P₂.map (fun ω ↦ WithLp.toLp 2 (F.restrict (W₂ · ω))) := by
  have := hW₁.isProbabilityMeasure
  have := hW₂.isProbabilityMeasure
  let X₁ : Ω₁ → EuclideanSpace ℝ F := fun ω ↦ WithLp.toLp 2 (F.restrict (W₁ · ω))
  let X₂ : Ω₂ → EuclideanSpace ℝ F := fun ω ↦ WithLp.toLp 2 (F.restrict (W₂ · ω))
  have hX₁ : HasGaussianLaw X₁ P₁ := (hW₁.isGaussianProcess.hasGaussianLaw F).toLp_pi 2
  have hX₂ : HasGaussianLaw X₂ P₂ := (hW₂.isGaussianProcess.hasGaussianLaw F).toLp_pi 2
  have : IsFiniteMeasure (P₁.map X₁) := Measure.isFiniteMeasure_map P₁ X₁
  have : IsFiniteMeasure (P₂.map X₂) := Measure.isFiniteMeasure_map P₂ X₂
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  rw [hX₁.charFun_map_eq t, hX₂.charFun_map_eq t,
    hW₁.mean_inner_toLp_eq_zero F t, hW₂.mean_inner_toLp_eq_zero F t,
    hW₁.var_inner_toLp_eq F t, hW₂.var_inner_toLp_eq F t]

private lemma IsBrownianSheet.tendsto_integral_finset_sup'_abs {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 × ℝ≥0 → Ω → ℝ} (hW : IsBrownianSheet W P)
    {d : ℕ → UnitSquare} (hd : DenseRange d) :
    Tendsto (fun n ↦ ∫ ω, ((Finset.range (n + 1)).image (fun k ↦ (d k).1)).sup'
        (Finset.nonempty_range_add_one.image _) (fun p ↦ |W p ω|) ∂P)
      atTop (𝓝 (∫ ω, unitSquareSupAbs W ω ∂P)) := by
  have : CompactSpace UnitSquare := isCompact_iff_compactSpace.mp isCompact_unitSquare
  have : Nonempty UnitSquare := nonempty_unitSquare.to_subtype
  let F : ℕ → Finset (ℝ≥0 × ℝ≥0) := fun n ↦ (Finset.range (n + 1)).image (fun k ↦ (d k).1)
  have hF_ne : ∀ n, (F n).Nonempty := fun n ↦ Finset.nonempty_range_add_one.image _
  have hAn_eq : ∀ n ω, (F n).sup' (hF_ne n) (fun p ↦ |W p ω|) =
      (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (fun k ↦ |W (d k).1 ω|) :=
    fun n ω ↦ finset_sup'_image_range (fun k ↦ (d k).1) (fun p ↦ |W p ω|) n
  refine tendsto_integral_of_dominated_convergence (unitSquareSupAbs W) ?_
    hW.integrable_unitSquareSupAbs ?_ ?_
  · intro n
    exact (measurable_finset_sup' (hF_ne n) fun p _ ↦
      continuous_abs.measurable.comp (hW.measurable p)).aestronglyMeasurable
  · intro n
    refine Eventually.of_forall fun ω ↦ ?_
    have hnonneg : 0 ≤ (F n).sup' (hF_ne n) (fun p ↦ |W p ω|) := by
      obtain ⟨p, hp⟩ := hF_ne n
      exact (abs_nonneg (W p ω)).trans (Finset.le_sup' (fun q ↦ |W q ω|) hp)
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg, hAn_eq n ω, unitSquareSupAbs_eq_sSup_subtype]
    exact finset_sup'_range_le_sSup ((hW.continuous ω).comp continuous_subtype_val).abs d n
  · refine Eventually.of_forall fun ω ↦ ?_
    rw [unitSquareSupAbs_eq_sSup_subtype]
    have hEq : (fun n ↦ (F n).sup' (hF_ne n) (fun p ↦ |W p ω|)) =
        fun n ↦ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (fun k ↦ |W (d k).1 ω|) :=
      funext fun n ↦ hAn_eq n ω
    change Tendsto (fun n ↦ (F n).sup' (hF_ne n) (fun p ↦ |W p ω|)) atTop _
    rw [hEq]
    exact tendsto_finset_sup'_range_of_dense
      (f := fun q : UnitSquare ↦ |W q.1 ω|) ((hW.continuous ω).comp continuous_subtype_val).abs hd

/-- Law-invariance of the expected unit-square supremum `m_W = 𝔼[sup_{[0, 1]^2} |W|]` across any
two Brownian sheets (even on different probability spaces). -/
theorem IsBrownianSheet.integral_unitSquareSupAbs_eq {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {W₁ : ℝ≥0 × ℝ≥0 → Ω₁ → ℝ} {W₂ : ℝ≥0 × ℝ≥0 → Ω₂ → ℝ}
    (hW₁ : IsBrownianSheet W₁ P₁) (hW₂ : IsBrownianSheet W₂ P₂) :
    ∫ ω, unitSquareSupAbs W₁ ω ∂P₁ = ∫ ω, unitSquareSupAbs W₂ ω ∂P₂ := by
  have : CompactSpace UnitSquare := isCompact_iff_compactSpace.mp isCompact_unitSquare
  have : Nonempty UnitSquare := nonempty_unitSquare.to_subtype
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq UnitSquare
  let F : ℕ → Finset (ℝ≥0 × ℝ≥0) := fun n ↦ (Finset.range (n + 1)).image (fun k ↦ (d k).1)
  have hF_ne : ∀ n, (F n).Nonempty := fun n ↦ Finset.nonempty_range_add_one.image _
  have hfin_eq : ∀ n,
      ∫ ω, (F n).sup' (hF_ne n) (fun p ↦ |W₁ p ω|) ∂P₁ =
        ∫ ω, (F n).sup' (hF_ne n) (fun p ↦ |W₂ p ω|) ∂P₂ := fun n ↦ by
    have hFu : (Finset.univ : Finset (F n)).Nonempty :=
      let ⟨p, hp⟩ := hF_ne n; ⟨⟨p, hp⟩, Finset.mem_univ _⟩
    let φ : EuclideanSpace ℝ (F n) → ℝ := fun v ↦ Finset.univ.sup' hFu (fun p : F n ↦ |v p|)
    have hφ : Continuous φ := continuous_euclid_sup'_abs hFu
    have h1 := integral_map ((hW₁.isGaussianProcess.hasGaussianLaw (F n)).toLp_pi 2).aemeasurable
      hφ.aestronglyMeasurable
    have h2 := integral_map ((hW₂.isGaussianProcess.hasGaussianLaw (F n)).toLp_pi 2).aemeasurable
      hφ.aestronglyMeasurable
    have hv₁ : ∀ ω, φ (WithLp.toLp 2 ((F n).restrict (W₁ · ω))) =
        (F n).sup' (hF_ne n) (fun p ↦ |W₁ p ω|) :=
      fun ω ↦ euclid_sup'_comp_toLp_eq (hF_ne n) hFu abs (W₁ · ω)
    have hv₂ : ∀ ω, φ (WithLp.toLp 2 ((F n).restrict (W₂ · ω))) =
        (F n).sup' (hF_ne n) (fun p ↦ |W₂ p ω|) :=
      fun ω ↦ euclid_sup'_comp_toLp_eq (hF_ne n) hFu abs (W₂ · ω)
    simp only [hv₁] at h1; simp only [hv₂] at h2
    rw [← h1, hW₁.map_toLp_eq hW₂ (F n), h2]
  have h1 : Tendsto (fun n ↦ ∫ ω, (F n).sup' (hF_ne n) (fun p ↦ |W₁ p ω|) ∂P₁) atTop
      (𝓝 (∫ ω, unitSquareSupAbs W₁ ω ∂P₁)) := hW₁.tendsto_integral_finset_sup'_abs hd
  exact tendsto_nhds_unique (by simpa only [hfin_eq] using h1)
    (hW₂.tendsto_integral_finset_sup'_abs hd)

end BrownianSheetSpecialization

end Papers.arxiv_2610_23347
