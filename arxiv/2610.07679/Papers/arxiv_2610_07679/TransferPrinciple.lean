module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feng Dai and Andriy Prymak,
   "Sampling discretization of the uniform norm for hyperbolic-cross trigonometric polynomials",
   arXiv:2610.07679v1 (Uniform_discretization_version2.tex), https://arxiv.org/abs/2610.07679v1.
   Original paper copyright (c) 2026 Feng Dai and Andriy Prymak, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_07679.Defs

import PaperLib.Analysis.Approximation.Jackson.Bernstein
import PaperLib.Analysis.Approximation.SoftplusNetwork.Covering

/-!
# Transfer Principle for Random Sampling Discretization and Probability Amplification

Establishes the Remez-type superlevel measure lower bound, the implied Nikolskii inequality,
the deterministic-to-random transfer principle for finite-dimensional translation-invariant
subspaces of $C(\mathbb{T}^d, \mathbb{C})$, the well-definedness and API of the minimal random
sample size $m_*(N, d, B, \eta)$ for hyperbolic-cross trigonometric polynomials, and
probability amplification by independent block repetition.

## Main declarations

- **Superlevel sets, Remez-type bound, and Nikolskii inequality**: `superlevelSet`,
  `superlevelSet_def`, `mem_superlevelSet`, `isClosed_superlevelSet`,
  `measurableSet_superlevelSet`, `haarTorus_superlevelSet_ge`,
  `norm_le_nikolskii_of_isNormingSet`.
- **Volumetric net, random norming event, and transfer principle**:
  `exists_finset_net_unitBall`, `RandomNormingEvent`, `randomNormingEvent_def`,
  `randomNormingEvent_mono_const`, `isClosed_randomNormingEvent`,
  `measurableSet_randomNormingEvent`, `prob_randomNorming_of_deterministic`.
- **Hyperbolic-cross random norming probability, $m_*(N, d, B, \eta)$, and amplification**:
  `hcRandomNormingProb`, `hcRandomNormingProb_def`, `hcRandomNormingProb_eq`,
  `prob_randomNormingEvent_eq`, `prob_hcRandomNorming_eq`, `hcRandomNormingProb_mono_m`,
  `hcRandomNormingProb_mono_B`, `exists_hcRandomNorming_ge`, `minRandomSampleSize`,
  `minRandomSampleSize_def`, `one_le_minRandomSampleSize`,
  `hcRandomNormingProb_minRandomSampleSize_ge`, `minRandomSampleSize_le`,
  `hcRandomNormingProb_ge_of_ge_minRandomSampleSize`, `minRandomSampleSize_mono_const`,
  `minRandomSampleSize_mono_eta`, `minRandomSampleSize_le_of_deterministic`,
  `minRandomSampleSize_amplify`.

## Source correspondence

Corresponds to `Uniform_discretization_version2.tex` (`arXiv:2610.07679`):
- Section 5 (`\label{5-1eq}`, `\label{thm:remez}`, `\label{5-2}`, Nikolskii remark lines
  1232–1244): `superlevelSet`, `haarTorus_superlevelSet_ge`, `norm_le_nikolskii_of_isNormingSet`.
- Section 5 (`\label{thm:transfer}`, `\label{eq:transfer-deterministic}`, `\label{eq:transfer-m}`,
  lines 1136–1155 and 1260–1312): `exists_finset_net_unitBall`, `RandomNormingEvent`,
  `prob_randomNorming_of_deterministic`, `minRandomSampleSize_le_of_deterministic`.
- Section 5 (lines 1157–1162) and Section 8 (`\label{lem:amplify}`, `\label{8-5}`, lines
  2506–2544): `hcRandomNormingProb`, `prob_hcRandomNorming_eq`, `exists_hcRandomNorming_ge`,
  `minRandomSampleSize`, `minRandomSampleSize_amplify`.
-/

namespace Papers.arxiv_2610_07679

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Papers.arxiv_2610_07679

/-! ### 1. Superlevel Sets, Remez-Type Measure Bound, and Nikolskii Inequality -/

section SuperlevelAndRemez

/-- The superlevel set $S_f(B) = \{x \in \mathbb{T}^d : |f(x)| \ge B^{-1} \|f\|_\infty\}$ of
$f \in C(\mathbb{T}^d, \mathbb{C})$ at threshold parameter $B$. -/
def superlevelSet {d : ℕ} (f : C(Torus d, ℂ)) (B : ℝ) : Set (Torus d) :=
  {x : Torus d | B⁻¹ * ‖f‖ ≤ ‖f x‖}

theorem superlevelSet_def {d : ℕ} (f : C(Torus d, ℂ)) (B : ℝ) :
    superlevelSet f B = {x : Torus d | B⁻¹ * ‖f‖ ≤ ‖f x‖} := by rfl

@[simp, grind =]
theorem mem_superlevelSet {d : ℕ} {f : C(Torus d, ℂ)} {B : ℝ} {x : Torus d} :
    x ∈ superlevelSet f B ↔ B⁻¹ * ‖f‖ ≤ ‖f x‖ := by exact Iff.rfl

/-- Every superlevel set $S_f(B)$ is closed in $\mathbb{T}^d$. -/
theorem isClosed_superlevelSet {d : ℕ} (f : C(Torus d, ℂ)) (B : ℝ) :
    IsClosed (superlevelSet f B) :=
  isClosed_le continuous_const f.continuous.norm

/-- Every superlevel set $S_f(B)$ is Borel measurable in $\mathbb{T}^d$. -/
theorem measurableSet_superlevelSet {d : ℕ} (f : C(Torus d, ℂ)) (B : ℝ) :
    MeasurableSet (superlevelSet f B) :=
  (isClosed_superlevelSet f B).measurableSet

/-- Remez-type superlevel measure lower bound: if $V \subseteq C(\mathbb{T}^d, \mathbb{C})$ is
translation-invariant and a finite set $W \subset \mathbb{T}^d$ is a $B$-norming set for $V$
with $B > 0$, then $\mu_d(S_f(B)) \ge |W|^{-1}$ for every $f \in V$. -/
theorem haarTorus_superlevelSet_ge {d : ℕ} {V : Set C(Torus d, ℂ)}
    (hV : IsTranslationInvariant V) {W : Finset (Torus d)} {B : ℝ} (hB : 0 < B)
    (hW : IsNormingSet V W B) :
    ∀ f ∈ V, (W.card : ℝ)⁻¹ ≤ (haarTorus d).real (superlevelSet f B) := by
  intro f hf
  by_cases hWe : W = ∅
  · subst hWe; simp
  have hWne : W.Nonempty := Finset.nonempty_iff_ne_empty.mpr hWe
  have hcov : (Set.univ : Set (Torus d)) ⊆
      ⋃ w ∈ W, (fun x : Torus d ↦ w - x) ⁻¹' superlevelSet f B := fun a _ ↦ by
    have hnorm : ‖f‖ ≤ B * supNormOn W (translateFun a f) := by
      simpa [norm_translateFun] using hW (translateFun a f) (hV f hf a)
    obtain ⟨w, hwW, hwmax⟩ := exists_norm_eq_supNormOn hWne (translateFun a f)
    refine Set.mem_iUnion₂.mpr ⟨w, hwW, ?_⟩
    rw [Set.mem_preimage, mem_superlevelSet]
    rw [← hwmax, translateFun_apply] at hnorm
    simpa [inv_mul_cancel_left₀ hB.ne'] using mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hB.le)
  have hmeas_enn : (1 : ℝ≥0∞) ≤ (W.card : ℝ≥0∞) * haarTorus d (superlevelSet f B) :=
    calc (1 : ℝ≥0∞) = haarTorus d Set.univ := measure_univ.symm
      _ ≤ haarTorus d (⋃ w ∈ W, (fun x : Torus d ↦ w - x) ⁻¹' superlevelSet f B) :=
        measure_mono hcov
      _ ≤ ∑ w ∈ W, haarTorus d ((fun x : Torus d ↦ w - x) ⁻¹' superlevelSet f B) :=
        measure_biUnion_finset_le W _
      _ = ∑ _w ∈ W, haarTorus d (superlevelSet f B) := Finset.sum_congr rfl fun w _ ↦
        (measurePreserving_sub_left_haarTorus w).measure_preimage
          (measurableSet_superlevelSet f B).nullMeasurableSet
      _ = (W.card : ℝ≥0∞) * haarTorus d (superlevelSet f B) := by
        rw [Finset.sum_const, nsmul_eq_mul]
  have hmeas_real : (1 : ℝ) ≤ (W.card : ℝ) * (haarTorus d).real (superlevelSet f B) := by
    simpa [ENNReal.toReal_mul, Measure.real] using ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top W.card) (measure_ne_top _ _)) hmeas_enn
  have hcard_pos : (0 : ℝ) < (W.card : ℝ) := Nat.cast_pos.mpr hWne.card_pos
  simpa [inv_mul_cancel_left₀ hcard_pos.ne'] using
    mul_le_mul_of_nonneg_left hmeas_real (inv_nonneg.mpr hcard_pos.le)

/-- Nikolskii inequality from a deterministic norming set: if
$V \subseteq C(\mathbb{T}^d, \mathbb{C})$ is translation-invariant and $W \subset \mathbb{T}^d$ is
a $B$-norming set for $V$ with $B > 0$, then for every $p > 0$ and $f \in V$,
$\|f\|_\infty \le B |W|^{1/p} \left(\int_{\mathbb{T}^d} |f(x)|^p \, d\mu_d(x)\right)^{1/p}$. -/
theorem norm_le_nikolskii_of_isNormingSet {d : ℕ} {V : Set C(Torus d, ℂ)}
    (hV : IsTranslationInvariant V) {W : Finset (Torus d)} {B : ℝ} (hB : 0 < B)
    (hW : IsNormingSet V W B) {p : ℝ} (hp : 0 < p) {f : C(Torus d, ℂ)} (hf : f ∈ V) :
    ‖f‖ ≤ B * (W.card : ℝ) ^ (1 / p) * (∫ x, ‖f x‖ ^ p ∂(haarTorus d)) ^ (1 / p) := by
  by_cases hWe : W = ∅
  · subst hWe
    have hf0 : ‖f‖ ≤ 0 := by simpa [supNormOn_empty] using hW f hf
    rw [le_antisymm hf0 (norm_nonneg f), Finset.card_empty, Nat.cast_zero,
      Real.zero_rpow (one_div_pos.mpr hp).ne']
    simp
  have hcard_pos : (0 : ℝ) < (W.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hWe).card_pos
  have hint : Integrable (fun x : Torus d ↦ ‖f x‖ ^ p) (haarTorus d) :=
    (f.continuous.norm.rpow_const fun _ ↦ Or.inr hp.le).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hnonneg : 0 ≤ B⁻¹ * ‖f‖ := mul_nonneg (inv_nonneg.mpr hB.le) (norm_nonneg f)
  have hpow_le : (W.card : ℝ)⁻¹ * (B⁻¹ * ‖f‖) ^ p ≤ ∫ x, ‖f x‖ ^ p ∂(haarTorus d) :=
    calc (W.card : ℝ)⁻¹ * (B⁻¹ * ‖f‖) ^ p
        ≤ (haarTorus d).real (superlevelSet f B) * (B⁻¹ * ‖f‖) ^ p :=
          mul_le_mul_of_nonneg_right (haarTorus_superlevelSet_ge hV hB hW f hf)
            (Real.rpow_nonneg hnonneg p)
      _ = ∫ _x in superlevelSet f B, (B⁻¹ * ‖f‖) ^ p ∂(haarTorus d) := by
          rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ x in superlevelSet f B, ‖f x‖ ^ p ∂(haarTorus d) :=
          setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _)) hint.integrableOn
            (measurableSet_superlevelSet f B) fun _ hx ↦
              Real.rpow_le_rpow hnonneg (mem_superlevelSet.mp hx) hp.le
      _ ≤ ∫ x, ‖f x‖ ^ p ∂(haarTorus d) := setIntegral_le_integral hint
          (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
  have hrpow := Real.rpow_le_rpow (by positivity) hpow_le (one_div_pos.mpr hp).le
  rw [Real.mul_rpow (inv_nonneg.mpr hcard_pos.le) (Real.rpow_nonneg hnonneg p),
    Real.inv_rpow hcard_pos.le, ← Real.rpow_mul hnonneg, mul_one_div_cancel hp.ne',
    Real.rpow_one] at hrpow
  have hwp_pos : 0 < (W.card : ℝ) ^ (1 / p) := Real.rpow_pos_of_pos hcard_pos (1 / p)
  have hmul := mul_le_mul_of_nonneg_left hrpow (mul_pos hB hwp_pos).le
  have hlhs : B * (W.card : ℝ) ^ (1 / p) * (((W.card : ℝ) ^ (1 / p))⁻¹ * (B⁻¹ * ‖f‖)) = ‖f‖ := by
    field_simp [hB.ne', hwp_pos.ne']
  linarith

end SuperlevelAndRemez

/-! ### 2. Volumetric Net, Random Norming Event, and Transfer Principle -/

section TransferPrinciple

/-- Volumetric $\delta$-net in the closed unit ball of a finite-dimensional real normed space:
for every $\delta > 0$, there exists a finite set $\mathcal{N} \subseteq \overline{B}(0, 1)$
that $\delta$-covers $\overline{B}(0, 1)$ with
$|\mathcal{N}| \le (1 + 2/\delta)^{\dim_{\mathbb{R}} E}$. -/
theorem exists_finset_net_unitBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : Finset E,
      (∀ g ∈ N, ‖g‖ ≤ 1) ∧
      (∀ f : E, ‖f‖ ≤ 1 → ∃ g ∈ N, ‖f - g‖ ≤ δ) ∧
      (N.card : ℝ) ≤ (1 + 2 / δ) ^ (Module.finrank ℝ E) := by
  classical
  let ε : ℝ≥0 := ⟨δ, hδ.le⟩
  have hcov_le := SoftplusNetwork.coveringNumber_le_of_subset_closedBall (E := E)
    zero_le_one (Subset.refl (Metric.closedBall (0 : E) 1)) (NNReal.coe_pos.mp hδ : 0 < ε)
  obtain ⟨C, hC_sub, hC_fin, hC_cov, hC_card⟩ := Metric.exists_set_encard_eq_coveringNumber
    (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hcov_le)
  refine ⟨hC_fin.toFinset, ?_, ?_, ?_⟩
  · intro g hg
    simpa [Metric.mem_closedBall, dist_zero_right] using hC_sub (hC_fin.mem_toFinset.mp hg)
  · intro f hf
    obtain ⟨g, hgC, hdist⟩ := hC_cov (by simpa [Metric.mem_closedBall, dist_zero_right] using hf)
    refine ⟨g, hC_fin.mem_toFinset.mpr hgC, ?_⟩
    rw [← dist_eq_norm]
    have hdist' : edist f g ≤ (ε : ℝ≥0∞) := hdist
    rwa [edist_dist, ← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_le_ofReal_iff (NNReal.coe_nonneg ε)] at hdist'
  · have hcard_enat : (hC_fin.toFinset.card : ℕ∞) ≤
        (Nat.floor ((2 * 1 / (ε : ℝ) + 1) ^ Module.finrank ℝ E) : ℕ∞) := by
      rw [← hC_fin.encard_eq_coe_toFinset_card, hC_card]; exact hcov_le
    have hcard_real : (hC_fin.toFinset.card : ℝ) ≤ (2 * 1 / (ε : ℝ) + 1) ^ Module.finrank ℝ E :=
      (Nat.cast_le.mpr (Nat.cast_le.mp hcard_enat)).trans (Nat.floor_le (by positivity))
    refine hcard_real.trans_eq ?_
    have hεcoe : (ε : ℝ) = δ := rfl
    rw [hεcoe]; congr 1; ring

/-- The event that an $m$-point sample $X : \mathrm{Fin}\, m \to \mathbb{T}^d$ forms a
$B$-norming set for $V \subseteq C(\mathbb{T}^d, \mathbb{C})$. -/
def RandomNormingEvent {d m : ℕ} (V : Set C(Torus d, ℂ)) (B : ℝ) (X : Fin m → Torus d) : Prop :=
  IsNormingSet V (@Finset.image _ _ (Classical.decEq (Torus d)) X Finset.univ) B

theorem randomNormingEvent_def {d m : ℕ} [DecidableEq (Torus d)] (V : Set C(Torus d, ℂ)) (B : ℝ)
    (X : Fin m → Torus d) :
    RandomNormingEvent V B X ↔ IsNormingSet V (Finset.univ.image X) B := by
  have himg : @Finset.image _ _ (Classical.decEq (Torus d)) X Finset.univ = Finset.univ.image X :=
    by ext y; simp
  exact (congrArg (fun W ↦ IsNormingSet V W B) himg).to_iff

/-- Monotonicity of `RandomNormingEvent` in the norming constant $B$. -/
theorem randomNormingEvent_mono_const {d m : ℕ} {V : Set C(Torus d, ℂ)} {B₁ B₂ : ℝ}
    {X : Fin m → Torus d} (hB : B₁ ≤ B₂) (h : RandomNormingEvent V B₁ X) :
    RandomNormingEvent V B₂ X := by
  classical
  rw [randomNormingEvent_def] at h ⊢; exact isNormingSet_mono_const hB h

private lemma continuous_supNormOn_univ_image {d m : ℕ} [DecidableEq (Torus d)]
    (f : C(Torus d, ℂ)) :
    Continuous (fun X : Fin m → Torus d ↦ supNormOn (Finset.univ.image X) f) := by
  have heq : (fun X : Fin m → Torus d ↦ supNormOn (Finset.univ.image X) f) =
      fun X ↦ ((Finset.univ.sup fun i : Fin m ↦ ‖f (X i)‖₊ : ℝ≥0) : ℝ) :=
    funext fun X ↦ supNormOn_image Finset.univ X f
  rw [heq]; refine NNReal.continuous_coe.comp ?_
  have hsup : ∀ s : Finset (Fin m),
      Continuous (fun X : Fin m → Torus d ↦ s.sup fun i : Fin m ↦ ‖f (X i)‖₊) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using (continuous_const : Continuous fun _ : Fin m → Torus d ↦ (0 : ℝ≥0))
    | insert a s _ ih =>
      simp_rw [Finset.sup_insert]; exact ((f.continuous.comp (continuous_apply a)).nnNorm).sup ih
  exact hsup Finset.univ

/-- For every subset $V \subseteq C(\mathbb{T}^d, \mathbb{C})$ and every $B \in \mathbb{R}$,
the random norming event is closed in the product topology on $(\mathbb{T}^d)^m$. -/
theorem isClosed_randomNormingEvent {d m : ℕ} (V : Set C(Torus d, ℂ)) (B : ℝ) :
    IsClosed {X : Fin m → Torus d | RandomNormingEvent V B X} := by
  classical
  have heq : {X : Fin m → Torus d | RandomNormingEvent V B X} =
      ⋂ f ∈ V, {X : Fin m → Torus d | ‖f‖ ≤ B * supNormOn (Finset.univ.image X) f} := by
    ext X; simp [randomNormingEvent_def, isNormingSet_def]
  rw [heq]
  exact isClosed_biInter fun f _ ↦
    isClosed_le continuous_const (continuous_const.mul (continuous_supNormOn_univ_image f))

/-- For every subset $V \subseteq C(\mathbb{T}^d, \mathbb{C})$ and every $B \in \mathbb{R}$,
the random norming event is Borel measurable on $(\mathbb{T}^d)^m$. -/
theorem measurableSet_randomNormingEvent {d m : ℕ} (V : Set C(Torus d, ℂ)) (B : ℝ) :
    MeasurableSet {X : Fin m → Torus d | RandomNormingEvent V B X} :=
  (isClosed_randomNormingEvent V B).measurableSet

private lemma measureReal_biUnion_finset_le {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] (s : Finset ι) (f : ι → Set α) :
    μ.real (⋃ i ∈ s, f i) ≤ ∑ i ∈ s, μ.real (f i) := by
  have h2 := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun i _ ↦ measure_ne_top μ (f i))
    (measure_biUnion_finset_le (μ := μ) s f)
  rwa [ENNReal.toReal_sum fun i _ ↦ measure_ne_top μ (f i)] at h2

private lemma prob_forall_exists_mem_ge {d m : ℕ} {Ω_p ι : Type*} [MeasurableSpace Ω_p]
    {P : Measure Ω_p} [IsProbabilityMeasure P] {ξ : Fin m → Ω_p → Torus d}
    (hindep : ProbabilityTheory.iIndepFun ξ P)
    (hlaw : ∀ i : Fin m, MeasurePreserving (ξ i) P (haarTorus d))
    (s : Finset ι) (S : ι → Set (Torus d)) (hS_meas : ∀ a ∈ s, MeasurableSet (S a))
    {p : ℝ} (hp1 : p ≤ 1) (hp : ∀ a ∈ s, p ≤ (haarTorus d).real (S a)) :
    1 - (s.card : ℝ) * Real.exp (-(m : ℝ) * p) ≤
      P.real {ω | ∀ a ∈ s, ∃ i : Fin m, ξ i ω ∈ S a} := by
  let Φ : Ω_p → (Fin m → Torus d) := fun ω i ↦ ξ i ω
  have hΦ_meas : Measurable Φ := Measurable.of_eval fun i ↦ (hlaw i).measurable
  let E : Set Ω_p := {ω | ∀ a ∈ s, ∃ i : Fin m, ξ i ω ∈ S a}
  let A : ι → Set Ω_p := fun a ↦ Φ ⁻¹' (Set.univ.pi fun _ : Fin m ↦ (S a)ᶜ)
  have hEc_eq : Eᶜ = ⋃ a ∈ s, A a := by
    ext ω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_iUnion, A, Φ, Set.mem_preimage,
      Set.mem_pi, Set.mem_univ, forall_const, E]
    push Not; exact exists_congr fun _ ↦ exists_prop.symm
  have hEc_meas : MeasurableSet Eᶜ := by
    rw [hEc_eq]
    exact s.measurableSet_biUnion fun a ha ↦
      hΦ_meas (MeasurableSet.univ_pi fun _ ↦ (hS_meas a ha).compl)
  have hA_le : ∀ a ∈ s, P.real (A a) ≤ Real.exp (-(m : ℝ) * p) := fun a ha ↦ by
    have hAa : P.real (A a) = (1 - (haarTorus d).real (S a)) ^ m := by
      rw [Measure.real, ← Measure.map_apply hΦ_meas
          (MeasurableSet.univ_pi fun _ ↦ (hS_meas a ha).compl),
        law_eq_haarProdMeasure hindep hlaw, haarProdMeasure_def, Measure.pi_pi, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow, ← Measure.real,
        probReal_compl_eq_one_sub (hS_meas a ha)]
    rw [hAa]
    have hle1 : (haarTorus d).real (S a) ≤ 1 :=
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    have h1 : (1 - (haarTorus d).real (S a)) ^ m ≤ (1 - p) ^ m :=
      pow_le_pow_left₀ (by linarith) (by linarith [hp a ha]) m
    have h2 : (1 - p) ^ m ≤ (Real.exp (-p)) ^ m :=
      pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-p)]) m
    refine (h1.trans h2).trans_eq ?_; rw [← Real.exp_nat_mul]; congr 1; ring
  have hEc_le : P.real Eᶜ ≤ (s.card : ℝ) * Real.exp (-(m : ℝ) * p) :=
    calc P.real Eᶜ = P.real (⋃ a ∈ s, A a) := by rw [hEc_eq]
      _ ≤ ∑ a ∈ s, P.real (A a) := measureReal_biUnion_finset_le s A
      _ ≤ ∑ _a ∈ s, Real.exp (-(m : ℝ) * p) := Finset.sum_le_sum hA_le
      _ = (s.card : ℝ) * Real.exp (-(m : ℝ) * p) := by rw [Finset.sum_const, nsmul_eq_mul]
  linarith [probReal_compl_eq_one_sub (μ := P) (MeasurableSet.of_compl hEc_meas)]

private lemma isNormingSet_four_mul_of_net {d : ℕ} {V : Submodule ℝ C(Torus d, ℂ)} {B : ℝ}
    (hB : 2 ≤ B) {𝒩 : Finset V}
    (h𝒩_cov : ∀ f : V, ‖f‖ ≤ 1 → ∃ g ∈ 𝒩, ‖f - g‖ ≤ (2 * B)⁻¹)
    {X : Finset (Torus d)} (hX : ∀ g ∈ 𝒩, ∃ x ∈ X, x ∈ superlevelSet g.1 B) :
    IsNormingSet (V : Set C(Torus d, ℂ)) X (4 * B) := by
  have hBpos : 0 < B := by linarith
  set δ : ℝ := (2 * B)⁻¹
  intro f hf
  by_cases hf0 : f = 0
  · subst hf0; simp
  set r : ℝ := ‖f‖
  have hr : 0 < r := norm_pos_iff.mpr hf0
  set f₁ : V := r⁻¹ • ⟨f, hf⟩
  have hf₁_norm : ‖f₁‖ = 1 := by
    change ‖r⁻¹ • f‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), inv_mul_cancel₀ hr.ne']
  obtain ⟨g, hg𝒩, hfg⟩ := h𝒩_cov f₁ hf₁_norm.le
  obtain ⟨x, hxX, hxs⟩ := hX g hg𝒩
  have hg_norm : 1 - δ ≤ ‖g.1‖ := by
    have htri := norm_add_le ((f₁ : C(Torus d, ℂ)) - g.1) g.1
    rw [sub_add_cancel] at htri
    have hfg' : ‖(f₁ : C(Torus d, ℂ)) - g.1‖ ≤ δ := hfg
    have hf₁' : ‖(f₁ : C(Torus d, ℂ))‖ = 1 := hf₁_norm
    linarith
  have hg_sup : B⁻¹ * ‖g.1‖ ≤ supNormOn X g.1 :=
    (mem_superlevelSet.mp hxs).trans (norm_apply_le_supNormOn hxX)
  have htri_sup : supNormOn X g.1 ≤ supNormOn X f₁.1 + δ :=
    calc supNormOn X g.1 = supNormOn X (f₁.1 - (f₁.1 - g.1)) := by
          conv_lhs => rw [show g.1 = f₁.1 - (f₁.1 - g.1) by abel]
      _ ≤ supNormOn X f₁.1 + supNormOn X (f₁.1 - g.1) := supNormOn_sub_le X _ _
      _ ≤ supNormOn X f₁.1 + ‖f₁.1 - g.1‖ := add_le_add_right (supNormOn_le_norm X _) _
      _ ≤ supNormOn X f₁.1 + δ := add_le_add_right hfg _
  have hsup_f₁ : (1 - δ) / B - δ ≤ supNormOn X f₁.1 := by
    have h1 : (1 - δ) / B ≤ B⁻¹ * ‖g.1‖ := by
      rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_left hg_norm (inv_nonneg.mpr hBpos.le)
    linarith
  have hconst_4B : 1 ≤ 4 * B * ((1 - δ) / B - δ) := by
    have hcalc : 4 * B * ((1 - δ) / B - δ) = 2 - 2 / B := by
      dsimp only [δ]; field_simp [hBpos.ne']; ring
    linarith [(div_le_one hBpos).mpr hB]
  have hf₁_4B : 1 ≤ 4 * B * supNormOn X f₁.1 :=
    hconst_4B.trans (mul_le_mul_of_nonneg_left hsup_f₁ (by positivity))
  have hf₁_smul : supNormOn X f₁.1 = r⁻¹ * supNormOn X f := by
    rw [show f₁.1 = ((r⁻¹ : ℝ) : ℂ) • f by
        ext y; simp [f₁, ContinuousMap.smul_apply, Complex.real_smul],
      supNormOn_smul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.mpr hr).le]
  rw [hf₁_smul] at hf₁_4B
  have hmul := mul_le_mul_of_nonneg_left hf₁_4B hr.le
  have hrhs : r * (4 * B * (r⁻¹ * supNormOn X f)) = 4 * B * supNormOn X f := by field_simp [hr.ne']
  linarith

/-- Transfer principle from deterministic norming sets to i.i.d. uniform random sampling:
if $V \subseteq C(\mathbb{T}^d, \mathbb{C})$ is a finite-dimensional translation-invariant real
subspace admitting a deterministic $B$-norming set $W \subset \mathbb{T}^d$ with $B \ge 2$, and
$\xi^1, \dots, \xi^m$ are i.i.d. uniform points on $\mathbb{T}^d$ with
$m \ge |W| \left(\dim_{\mathbb{R}}(V) \log(5B) + \log(1/\eta)\right)$ ($\eta > 0$), then
$\{\xi^1, \dots, \xi^m\}$ is a $(4B)$-norming set for $V$ with probability at least $1 - \eta$. -/
theorem prob_randomNorming_of_deterministic {d m : ℕ} [DecidableEq (Torus d)] {Ω_p : Type*}
    [MeasurableSpace Ω_p] {P : Measure Ω_p} [IsProbabilityMeasure P]
    {V : Submodule ℝ C(Torus d, ℂ)} [FiniteDimensional ℝ V]
    (hV_trans : IsTranslationInvariant (V : Set C(Torus d, ℂ)))
    {B : ℝ} (hB : 2 ≤ B) {W : Finset (Torus d)}
    (hW : IsNormingSet (V : Set C(Torus d, ℂ)) W B)
    {ξ : Fin m → Ω_p → Torus d} (hindep : ProbabilityTheory.iIndepFun ξ P)
    (hlaw : ∀ i : Fin m, MeasurePreserving (ξ i) P (haarTorus d))
    {η : ℝ} (hη : 0 < η)
    (hm : (W.card : ℝ) * ((Module.finrank ℝ V : ℝ) * Real.log (5 * B) + Real.log (1 / η)) ≤
      (m : ℝ)) :
    1 - η ≤ P.real {ω | IsNormingSet (V : Set C(Torus d, ℂ))
      (Finset.univ.image fun i ↦ ξ i ω) (4 * B)} := by
  have hBpos : 0 < B := by linarith
  by_cases hWe : W = ∅
  · subst hWe
    have huniv : {ω | IsNormingSet (V : Set C(Torus d, ℂ))
        (Finset.univ.image fun i ↦ ξ i ω) (4 * B)} = Set.univ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, isNormingSet_def]
      intro f hf
      exact (by simpa [supNormOn_empty] using hW f hf : ‖f‖ ≤ 0).trans
        (mul_nonneg (by positivity) (supNormOn_nonneg _ _))
    rw [huniv, probReal_univ]; linarith
  have hWne : W.Nonempty := Finset.nonempty_iff_ne_empty.mpr hWe
  have hcard_pos : (0 : ℝ) < (W.card : ℝ) := Nat.cast_pos.mpr hWne.card_pos
  obtain ⟨𝒩, _, h𝒩_cov, h𝒩_card⟩ :=
    exists_finset_net_unitBall (E := V) (inv_pos.mpr (by positivity : 0 < 2 * B))
  have h𝒩_5B : (𝒩.card : ℝ) ≤ (5 * B) ^ (Module.finrank ℝ V) :=
    h𝒩_card.trans (pow_le_pow_left₀ (by positivity)
      (by have : 1 + 2 / (2 * B)⁻¹ = 1 + 4 * B := by field_simp [hBpos.ne']; ring
          linarith) _)
  have hhit := prob_forall_exists_mem_ge hindep hlaw 𝒩 (fun g ↦ superlevelSet g.1 B)
    (fun g _ ↦ measurableSet_superlevelSet g.1 B)
    (inv_le_one_of_one_le₀ (by exact_mod_cast hWne.card_pos))
    (fun g _ ↦ haarTorus_superlevelSet_ge hV_trans hBpos hW g.1 g.2)
  have hsub : {ω | ∀ g ∈ 𝒩, ∃ i : Fin m, ξ i ω ∈ superlevelSet g.1 B} ⊆
      {ω | IsNormingSet (V : Set C(Torus d, ℂ)) (Finset.univ.image fun i ↦ ξ i ω) (4 * B)} :=
    fun ω hω ↦ isNormingSet_four_mul_of_net hB h𝒩_cov fun g hg ↦ by
      obtain ⟨i, hi⟩ := hω g hg
      exact ⟨ξ i ω, Finset.mem_image_of_mem _ (Finset.mem_univ i), hi⟩
  have hfail : (𝒩.card : ℝ) * Real.exp (-(m : ℝ) * (W.card : ℝ)⁻¹) ≤ η := by
    have hdiv := (le_div_iff₀' hcard_pos).mpr hm
    rw [one_div, Real.log_inv, div_eq_mul_inv] at hdiv
    calc (𝒩.card : ℝ) * Real.exp (-(m : ℝ) * (W.card : ℝ)⁻¹)
        ≤ (5 * B) ^ (Module.finrank ℝ V) * Real.exp (-(m : ℝ) * (W.card : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_right h𝒩_5B (Real.exp_pos _).le
      _ = Real.exp ((Module.finrank ℝ V : ℝ) * Real.log (5 * B) + -(m : ℝ) * (W.card : ℝ)⁻¹) := by
          rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log (by positivity : 0 < 5 * B)]
      _ ≤ Real.exp (Real.log η) := Real.exp_le_exp.mpr (by linarith)
      _ = η := Real.exp_log hη
  exact (by linarith : 1 - η ≤ 1 - (𝒩.card : ℝ) * Real.exp (-(m : ℝ) * (W.card : ℝ)⁻¹)).trans
    (hhit.trans (measureReal_mono hsub))

end TransferPrinciple

/-! ### 3. Minimum Random Sample Size and Probability Amplification -/

section MinSampleSizeAndAmplification

/-- The probability under $\mu_d^{\otimes m}$ that $m$ i.i.d. uniform points on $\mathbb{T}^d$
form a $B$-norming set for the hyperbolic-cross space $\mathcal{T}(N, d)$. -/
def hcRandomNormingProb (N d m : ℕ) (B : ℝ) : ℝ :=
  (haarProdMeasure d m).real {X : Fin m → Torus d |
    RandomNormingEvent (hcTrigPolySpace N d : Set C(Torus d, ℂ)) B X}

theorem hcRandomNormingProb_def (N d m : ℕ) (B : ℝ) :
    hcRandomNormingProb N d m B =
      (haarProdMeasure d m).real {X : Fin m → Torus d |
        RandomNormingEvent (hcTrigPolySpace N d : Set C(Torus d, ℂ)) B X} := by rfl

/-- Explicit `IsNormingSet` expression for `hcRandomNormingProb` under any `DecidableEq` instance
on $\mathbb{T}^d$. -/
theorem hcRandomNormingProb_eq {N d m : ℕ} [DecidableEq (Torus d)] (B : ℝ) :
    hcRandomNormingProb N d m B =
      (haarProdMeasure d m).real {X : Fin m → Torus d |
        IsNormingSet (hcTrigPolySpace N d : Set C(Torus d, ℂ)) (Finset.univ.image X) B} := by
  simp_rw [hcRandomNormingProb_def, randomNormingEvent_def]

/-- Universality of `RandomNormingEvent` probabilities under i.i.d. uniform sampling on
$\mathbb{T}^d$ for any subset $V \subseteq C(\mathbb{T}^d, \mathbb{C})$. -/
theorem prob_randomNormingEvent_eq {Ω_p : Type*} [MeasurableSpace Ω_p] {P : Measure Ω_p}
    {d m : ℕ} (V : Set C(Torus d, ℂ)) (B : ℝ) {ξ : Fin m → Ω_p → Torus d}
    (hindep : ProbabilityTheory.iIndepFun ξ P)
    (hlaw : ∀ i : Fin m, MeasurePreserving (ξ i) P (haarTorus d)) :
    P.real {ω | RandomNormingEvent V B (fun i ↦ ξ i ω)} =
      (haarProdMeasure d m).real {X : Fin m → Torus d | RandomNormingEvent V B X} := by
  rw [Measure.real, Measure.real, ← law_eq_haarProdMeasure hindep hlaw,
    Measure.map_apply (Measurable.of_eval fun i ↦ (hlaw i).measurable)
      (measurableSet_randomNormingEvent V B)]
  rfl

/-- Universality of `hcRandomNormingProb`: for any probability space $(\Omega_p, P)$ and any
i.i.d. uniform family $\xi^1, \dots, \xi^m$ on $\mathbb{T}^d$, the probability that
$\{\xi^1, \dots, \xi^m\}$ is a $B$-norming set for $\mathcal{T}(N, d)$ equals
`hcRandomNormingProb N d m B`. -/
theorem prob_hcRandomNorming_eq {Ω_p : Type*} [MeasurableSpace Ω_p] {P : Measure Ω_p}
    {N d m : ℕ} [DecidableEq (Torus d)] {B : ℝ} {ξ : Fin m → Ω_p → Torus d}
    (hindep : ProbabilityTheory.iIndepFun ξ P)
    (hlaw : ∀ i : Fin m, MeasurePreserving (ξ i) P (haarTorus d)) :
    P.real {ω | IsNormingSet (hcTrigPolySpace N d : Set C(Torus d, ℂ))
      (Finset.univ.image fun i ↦ ξ i ω) B} = hcRandomNormingProb N d m B := by
  simp_rw [← randomNormingEvent_def]
  exact prob_randomNormingEvent_eq (hcTrigPolySpace N d : Set C(Torus d, ℂ)) B hindep hlaw

/-- Monotonicity of `hcRandomNormingProb` in the norming constant $B$. -/
theorem hcRandomNormingProb_mono_B {N d m : ℕ} {B₁ B₂ : ℝ} (hB : B₁ ≤ B₂) :
    hcRandomNormingProb N d m B₁ ≤ hcRandomNormingProb N d m B₂ :=
  measureReal_mono fun _ hX ↦ randomNormingEvent_mono_const hB hX

private lemma hcRandomNormingProb_zero_left (d m : ℕ) (B : ℝ) :
    hcRandomNormingProb 0 d m B = 1 := by
  classical
  have hempty : hyperbolicCross 0 d = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun k hk ↦ by
    have hle := mem_hyperbolicCross.mp hk
    have h1 : 1 ≤ ∏ j : Fin d, max (k j).natAbs 1 := Finset.one_le_prod fun _ _ ↦ le_max_right _ _
    omega
  have huniv : {X : Fin m → Torus d |
      IsNormingSet (hcTrigPolySpace 0 d : Set C(Torus d, ℂ)) (Finset.univ.image X) B} =
        Set.univ := by
    ext X; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, isNormingSet_def]
    intro f hf; obtain ⟨c, rfl⟩ := mem_trigPolySpace_iff_exists_sum.mp hf; simp [hempty]
  rw [hcRandomNormingProb_eq, huniv, probReal_univ]

/-- Monotonicity of `hcRandomNormingProb` in the sample size $m$. -/
theorem hcRandomNormingProb_mono_m {N d m₁ m₂ : ℕ} {B : ℝ} (hm : m₁ ≤ m₂) :
    hcRandomNormingProb N d m₁ B ≤ hcRandomNormingProb N d m₂ B := by
  classical
  by_cases hB : 0 ≤ B
  · let ξ : Fin m₁ → (Fin m₂ → Torus d) → Torus d := fun i X ↦ X (Fin.castLE hm i)
    rw [← prob_hcRandomNorming_eq (ξ := ξ) ((iIndepFun_eval_haarProdMeasure d m₂).precomp
      (Fin.castLE_injective hm)) (fun i ↦ measurePreserving_eval_haarProdMeasure d m₂
      (Fin.castLE hm i)), hcRandomNormingProb_eq]
    refine measureReal_mono fun X hX ↦ isNormingSet_mono_set hB ?_ hX
    intro y hy; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_image_of_mem X (Finset.mem_univ (Fin.castLE hm i))
  · push Not at hB
    by_cases hN : N = 0
    · subst hN; rw [hcRandomNormingProb_zero_left, hcRandomNormingProb_zero_left]
    · have hempty : ∀ m : ℕ, hcRandomNormingProb N d m B = 0 := fun m ↦ by
        have h0 : {X : Fin m → Torus d | IsNormingSet (hcTrigPolySpace N d : Set C(Torus d, ℂ))
            (Finset.univ.image X) B} = ∅ := by
          ext X; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          intro hX
          have h1 := hX 1 (one_mem_hcTrigPolySpace (Nat.one_le_iff_ne_zero.mpr hN))
          have hnorm1 : (1 : ℝ) ≤ ‖(1 : C(Torus d, ℂ))‖ := by simp
          linarith [mul_nonpos_of_nonpos_of_nonneg hB.le (supNormOn_nonneg (Finset.univ.image X) 1)]
        rw [hcRandomNormingProb_eq, h0, measureReal_empty]
      rw [hempty m₁, hempty m₂]

private lemma norm_sub_update_le_of_mem_hcTrigPolySpace {N d : ℕ} {f : C(Torus d, ℂ)}
    (hf : f ∈ hcTrigPolySpace N d) (x : Torus d) (j : Fin d) (u v : Torus1) :
    ‖f (Function.update x j u) - f (Function.update x j v)‖ ≤ (N : ℝ) * ‖f‖ * dist u v := by
  let g : C(Torus1, ℂ) := ⟨fun t ↦ f (Function.update x j t), f.continuous.comp
    (continuous_pi fun i ↦ by
      by_cases h : i = j
      · subst h; simp only [Function.update_self]; exact continuous_id
      · simpa [Function.update_of_ne h] using continuous_const)⟩
  have hg_mem : g ∈ AddCircle.trigPolySubspace (2 * Real.pi) N := by
    obtain ⟨c, hc⟩ := mem_trigPolySpace_iff_exists_sum.mp hf
    rw [show g = ∑ k ∈ hyperbolicCross N d,
        (c k * ∏ i ∈ Finset.univ.erase j, _root_.fourier (T := 2 * Real.pi) (k i) (x i)) •
          _root_.fourier (T := 2 * Real.pi) (k j) by
      ext t
      simp only [g, ContinuousMap.coe_mk, hc, ContinuousMap.coe_sum, ContinuousMap.coe_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, trigMonomial_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self,
        Finset.prod_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]]
      ring]
    refine Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ _ <|
      AddCircle.fourier_mem_trigPolySubspace ?_
    rw [← Int.natCast_natAbs]
    exact_mod_cast mem_boxSpectrum.mp (hyperbolicCross_subset_boxSpectrum N d hk) j
  have hderiv_norm :
      ‖(AddCircle.trigPolyDeriv (T := 2 * Real.pi) N ⟨g, hg_mem⟩ : C(Torus1, ℂ))‖ ≤
        (N : ℝ) * ‖f‖ := by
    have hbern := AddCircle.norm_trigPolyDeriv_le (T := 2 * Real.pi) N ⟨g, hg_mem⟩
    rw [show 2 * Real.pi * (N : ℝ) / (2 * Real.pi) = (N : ℝ) by
      field_simp [Real.pi_ne_zero]] at hbern
    exact hbern.trans (mul_le_mul_of_nonneg_left
      ((ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun t ↦ f.norm_coe_le_norm _)
      (Nat.cast_nonneg N))
  set M : ℝ≥0 := ⟨(N : ℝ) * ‖f‖, mul_nonneg (Nat.cast_nonneg N) (norm_nonneg f)⟩
  have hlip_R : LipschitzWith M (fun t : ℝ ↦ g (t : Torus1)) :=
    lipschitzWith_of_nnNorm_deriv_le
      (fun t ↦ (AddCircle.hasDerivAt_coe_trigPoly (T := 2 * Real.pi)
        ⟨g, hg_mem⟩ t).differentiableAt) fun t ↦ by
        rw [(AddCircle.hasDerivAt_coe_trigPoly (T := 2 * Real.pi) ⟨g, hg_mem⟩ t).deriv,
          ← NNReal.coe_le_coe, coe_nnNorm]
        exact ((AddCircle.trigPolyDeriv (T := 2 * Real.pi) N
          ⟨g, hg_mem⟩ : C(Torus1, ℂ)).norm_coe_le_norm _).trans hderiv_norm
  obtain ⟨v₀, rfl⟩ := QuotientAddGroup.mk'_surjective _ v
  set vbar : Torus1 := (v₀ : Torus1)
  set z := AddCircle.equivIoc (2 * Real.pi) (-(2 * Real.pi / 2)) (u - vbar)
  have hz_coe : ((z : ℝ) : Torus1) = u - vbar :=
    AddCircle.coe_equivIoc (p := 2 * Real.pi) (a := -(2 * Real.pi / 2))
  have hz_abs : |(z : ℝ)| ≤ |2 * Real.pi| / 2 := by
    rw [abs_of_pos (mul_pos two_pos Real.pi_pos), abs_le]
    exact ⟨by linarith [z.2.1], by linarith [z.2.2]⟩
  have hdist : dist u vbar = |(z : ℝ)| := by
    rw [dist_eq_norm, ← hz_coe,
      (AddCircle.norm_coe_eq_abs_iff (p := 2 * Real.pi) (mul_pos two_pos Real.pi_pos).ne').mpr
        hz_abs]
  have hbound : dist (g u) (g vbar) ≤ (M : ℝ) * |(z : ℝ)| := by
    rw [show u = ((v₀ + (z : ℝ) : ℝ) : Torus1) by
      rw [AddCircle.coe_add, hz_coe]; change u = vbar + (u - vbar); abel]
    simpa only [Real.dist_eq, add_sub_cancel_left] using hlip_R.dist_le_mul (v₀ + (z : ℝ)) v₀
  change ‖g u - g vbar‖ ≤ (M : ℝ) * dist u vbar
  rw [← dist_eq_norm, hdist]; exact hbound

private lemma norm_sub_le_of_mem_hcTrigPolySpace {N d : ℕ} {f : C(Torus d, ℂ)}
    (hf : f ∈ hcTrigPolySpace N d) (x y : Torus d) :
    ‖f x - f y‖ ≤ (d : ℝ) * (N : ℝ) * ‖f‖ * dist x y := by
  let z : ℕ → Torus d := fun k j ↦ if j.1 < k then x j else y j
  rw [show f x - f y = ∑ k ∈ Finset.range d, (f (z (k + 1)) - f (z k)) by
    rw [Finset.sum_range_sub (fun k ↦ f (z k)) d,
      show z d = x by ext j; simp [z, j.isLt], show z 0 = y by ext j; simp [z]]]
  calc ‖∑ k ∈ Finset.range d, (f (z (k + 1)) - f (z k))‖
      ≤ ∑ k ∈ Finset.range d, ‖f (z (k + 1)) - f (z k)‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.range d, (N : ℝ) * ‖f‖ * dist x y := Finset.sum_le_sum fun k hk ↦ by
      let j : Fin d := ⟨k, Finset.mem_range.mp hk⟩
      have hzk1 : z (k + 1) = Function.update (z k) j (x j) := by
        ext i; by_cases hij : i = j
        · subst hij; simp [z, j]
        · rw [Function.update_of_ne hij]
          simp only [z, Nat.lt_succ_iff, le_iff_lt_or_eq, show i.1 ≠ k from fun h ↦ hij (Fin.ext h),
            or_false]
      have hzk : z k = Function.update (z k) j (y j) := by
        ext i; by_cases hij : i = j
        · subst hij; simp [z, j]
        · rw [Function.update_of_ne hij]
      rw [hzk1]; nth_rw 2 [hzk]
      exact (norm_sub_update_le_of_mem_hcTrigPolySpace hf (z k) j (x j) (y j)).trans
        (mul_le_mul_of_nonneg_left (dist_le_pi_dist x y j) (by positivity))
    _ = (d : ℝ) * (N : ℝ) * ‖f‖ * dist x y := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- Existence of a finite random sample size achieving $B$-norming probability at least $1 - \eta$
for $\mathcal{T}(N, d)$ whenever $B > 1$ and $\eta > 0$. -/
theorem exists_hcRandomNorming_ge {N d : ℕ} {B η : ℝ} (hB : 1 < B) (hη : 0 < η) :
    ∃ m : ℕ, 1 ≤ m ∧ 1 - η ≤ hcRandomNormingProb N d m B := by
  classical
  by_cases hN0 : N = 0
  · subst hN0; exact ⟨1, le_rfl, by rw [hcRandomNormingProb_zero_left]; linarith⟩
  by_cases hd0 : d = 0
  · subst hd0; refine ⟨1, le_rfl, ?_⟩
    have huniv : {X : Fin 1 → Torus 0 | IsNormingSet (hcTrigPolySpace N 0 : Set C(Torus 0, ℂ))
        (Finset.univ.image X) B} = Set.univ := by
      ext X; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, isNormingSet_def]
      intro f _
      have h1 : ‖f‖ ≤ supNormOn (Finset.univ.image X) f :=
        ((ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun y ↦ by
            rw [Subsingleton.elim y (X 0)]).trans
          (norm_apply_le_supNormOn (Finset.mem_image_of_mem X (Finset.mem_univ 0)))
      nlinarith [supNormOn_nonneg (Finset.univ.image X) f]
    rw [hcRandomNormingProb_eq, huniv, probReal_univ]; linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)
  have hBpos : 0 < B := by linarith
  set r : ℝ := (1 - B⁻¹) / (2 * (d : ℝ) * (N : ℝ))
  have hr : 0 < r := div_pos (sub_pos.mpr (inv_lt_one_of_one_lt₀ hB)) (by positivity)
  obtain ⟨C, hC_cov⟩ := isCompact_univ.elim_finite_subcover (fun c : Torus d ↦ Metric.ball c r)
    (fun _ ↦ Metric.isOpen_ball) fun x _ ↦ Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self hr⟩
  set p : ℝ := (haarTorus d).real (Metric.ball (0 : Torus d) r)
  have hp_pos : 0 < p := ENNReal.toReal_pos
    (Metric.isOpen_ball.measure_pos (haarTorus d) (Metric.nonempty_ball.mpr hr)).ne'
    (measure_ne_top _ _)
  have hball_meas : ∀ c : Torus d, (haarTorus d).real (Metric.ball c r) = p := fun c ↦ by
    rw [show Metric.ball c r = (fun x : Torus d ↦ x - c) ⁻¹' Metric.ball (0 : Torus d) r by
        ext x; simp [Metric.mem_ball, dist_eq_norm],
      Measure.real, (measurePreserving_sub_right_haarTorus c).measure_preimage
        Metric.isOpen_ball.measurableSet.nullMeasurableSet]
    rfl
  set m : ℕ := max 1 (Nat.ceil (Real.log (((C.card : ℝ) + 1) / η) / p))
  refine ⟨m, le_max_left _ _, ?_⟩
  have hhit := prob_forall_exists_mem_ge (iIndepFun_eval_haarProdMeasure d m)
    (measurePreserving_eval_haarProdMeasure d m) C (fun c ↦ Metric.ball c r)
    (fun _ _ ↦ Metric.isOpen_ball.measurableSet)
    ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ) fun c _ ↦ (hball_meas c).ge
  have hsub : {X : Fin m → Torus d | ∀ c ∈ C, ∃ i : Fin m, X i ∈ Metric.ball c r} ⊆
      {X : Fin m → Torus d |
        IsNormingSet (hcTrigPolySpace N d : Set C(Torus d, ℂ)) (Finset.univ.image X) B} := by
    intro X hX f hf
    obtain ⟨x₀, _, hx₀⟩ :=
      isCompact_univ.exists_isMaxOn Set.univ_nonempty f.continuous.norm.continuousOn
    have hfnorm : ‖f‖ ≤ ‖f x₀‖ :=
      (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun y ↦ hx₀ (Set.mem_univ y)
    obtain ⟨c, hcC, hx₀c⟩ := Set.mem_iUnion₂.mp (hC_cov (Set.mem_univ x₀))
    obtain ⟨i, hi⟩ := hX c hcC
    have hdist_le : dist x₀ (X i) ≤ 2 * r := by
      have h1 : dist x₀ c < r := Metric.mem_ball.mp hx₀c
      have h2 : dist c (X i) < r := by rw [dist_comm]; exact Metric.mem_ball.mp hi
      linarith [dist_triangle x₀ c (X i)]
    have hlip : ‖f x₀ - f (X i)‖ ≤ (1 - B⁻¹) * ‖f‖ :=
      (norm_sub_le_of_mem_hcTrigPolySpace hf x₀ (X i)).trans
        ((mul_le_mul_of_nonneg_left hdist_le (by positivity)).trans_eq
          (by dsimp only [r]; field_simp [hdpos.ne', hNpos.ne']))
    have htri : ‖f x₀‖ ≤ ‖f (X i)‖ + ‖f x₀ - f (X i)‖ := by
      simpa [add_sub_cancel] using norm_add_le (f (X i)) (f x₀ - f (X i))
    have hval : B⁻¹ * ‖f‖ ≤ supNormOn (Finset.univ.image X) f :=
      (by linarith : B⁻¹ * ‖f‖ ≤ ‖f (X i)‖).trans
        (norm_apply_le_supNormOn (Finset.mem_image_of_mem X (Finset.mem_univ i)))
    simpa [mul_inv_cancel_left₀ hBpos.ne'] using mul_le_mul_of_nonneg_left hval hBpos.le
  have hfail : (C.card : ℝ) * Real.exp (-(m : ℝ) * p) ≤ η := by
    have hm_ge : Real.log (((C.card : ℝ) + 1) / η) / p ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
    have hC1_pos : (0 : ℝ) < (C.card : ℝ) + 1 := by positivity
    calc (C.card : ℝ) * Real.exp (-(m : ℝ) * p)
        ≤ ((C.card : ℝ) + 1) * Real.exp (-(m : ℝ) * p) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ ≤ ((C.card : ℝ) + 1) * Real.exp (-Real.log (((C.card : ℝ) + 1) / η)) :=
          mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (by linarith [(div_le_iff₀ hp_pos).mp hm_ge])) hC1_pos.le
      _ = η := by
          rw [Real.exp_neg, Real.exp_log (div_pos hC1_pos hη), inv_div]; field_simp [hC1_pos.ne']
  rw [hcRandomNormingProb_eq]
  exact (by linarith : 1 - η ≤ 1 - (C.card : ℝ) * Real.exp (-(m : ℝ) * p)).trans
    (hhit.trans (measureReal_mono hsub))

/-- The minimal positive integer sample size $m_*(N, d, B, \eta)$ such that $m$ i.i.d. uniform
points on $\mathbb{T}^d$ form a $B$-norming set for $\mathcal{T}(N, d)$ with probability at
least $1 - \eta$. -/
def minRandomSampleSize (N d : ℕ) (B η : ℝ) : ℕ :=
  sInf {m : ℕ | 1 ≤ m ∧ 1 - η ≤ hcRandomNormingProb N d m B}

theorem minRandomSampleSize_def (N d : ℕ) (B η : ℝ) :
    minRandomSampleSize N d B η =
      sInf {m : ℕ | 1 ≤ m ∧ 1 - η ≤ hcRandomNormingProb N d m B} := by rfl

/-- For $B > 1$ and $\eta > 0$, the minimal sample size $m_*(N, d, B, \eta)$ is at least $1$. -/
theorem one_le_minRandomSampleSize {N d : ℕ} {B η : ℝ} (hB : 1 < B) (hη : 0 < η) :
    1 ≤ minRandomSampleSize N d B η :=
  (Nat.sInf_mem (s := {m : ℕ | 1 ≤ m ∧ 1 - η ≤ hcRandomNormingProb N d m B})
    (exists_hcRandomNorming_ge hB hη)).1

/-- For $B > 1$ and $\eta > 0$, the minimal sample size $m_*(N, d, B, \eta)$ achieves $B$-norming
probability at least $1 - \eta$. -/
theorem hcRandomNormingProb_minRandomSampleSize_ge {N d : ℕ} {B η : ℝ} (hB : 1 < B) (hη : 0 < η) :
    1 - η ≤ hcRandomNormingProb N d (minRandomSampleSize N d B η) B :=
  (Nat.sInf_mem (s := {m : ℕ | 1 ≤ m ∧ 1 - η ≤ hcRandomNormingProb N d m B})
    (exists_hcRandomNorming_ge hB hη)).2

/-- Upper-bound characterization of $m_*(N, d, B, \eta)$: any positive integer sample size $m$
achieving $B$-norming probability at least $1 - \eta$ satisfies
$m_*(N, d, B, \eta) \le m$. -/
theorem minRandomSampleSize_le {N d m : ℕ} {B η : ℝ} (hm : 1 ≤ m)
    (hprob : 1 - η ≤ hcRandomNormingProb N d m B) :
    minRandomSampleSize N d B η ≤ m :=
  Nat.sInf_le ⟨hm, hprob⟩

/-- Any sample size $m \ge m_*(N, d, B, \eta)$ achieves $B$-norming probability at least
$1 - \eta$ (for $B > 1$ and $\eta > 0$). -/
theorem hcRandomNormingProb_ge_of_ge_minRandomSampleSize {N d m : ℕ} {B η : ℝ} (hB : 1 < B)
    (hη : 0 < η) (hm : minRandomSampleSize N d B η ≤ m) :
    1 - η ≤ hcRandomNormingProb N d m B :=
  (hcRandomNormingProb_minRandomSampleSize_ge hB hη).trans (hcRandomNormingProb_mono_m hm)

/-- Antitonicity of $m_*(N, d, B, \eta)$ in the norming constant $B$. -/
theorem minRandomSampleSize_mono_const {N d : ℕ} {B₁ B₂ η : ℝ} (hB₁ : 1 < B₁) (hB : B₁ ≤ B₂)
    (hη : 0 < η) :
    minRandomSampleSize N d B₂ η ≤ minRandomSampleSize N d B₁ η :=
  minRandomSampleSize_le (one_le_minRandomSampleSize hB₁ hη)
    ((hcRandomNormingProb_minRandomSampleSize_ge hB₁ hη).trans (hcRandomNormingProb_mono_B hB))

/-- Antitonicity of $m_*(N, d, B, \eta)$ in the failure tolerance $\eta$. -/
theorem minRandomSampleSize_mono_eta {N d : ℕ} {B η₁ η₂ : ℝ} (hB : 1 < B) (hη₁ : 0 < η₁)
    (hη : η₁ ≤ η₂) :
    minRandomSampleSize N d B η₂ ≤ minRandomSampleSize N d B η₁ :=
  minRandomSampleSize_le (one_le_minRandomSampleSize hB hη₁)
    (by linarith [hcRandomNormingProb_minRandomSampleSize_ge (N := N) (d := d) hB hη₁])

/-- Deterministic-to-random sample-size transfer for $\mathcal{T}(N, d)$: if $N \ge 1$ and
$W \subset \mathbb{T}^d$ is a $B$-norming set for $\mathcal{T}(N, d)$ with $B \ge 2$, then for
every $\eta \in (0, 1)$,
$m_*(N, d, 4B, \eta) \le \lceil |W| (2 |\Gamma(N, d)| \log(5B) + \log(1/\eta)) \rceil$. -/
theorem minRandomSampleSize_le_of_deterministic {N d : ℕ} (hN : 1 ≤ N) {B η : ℝ} (hB : 2 ≤ B)
    (hη0 : 0 < η) (hη1 : η < 1) {W : Finset (Torus d)}
    (hW : IsNormingSet (hcTrigPolySpace N d : Set C(Torus d, ℂ)) W B) :
    minRandomSampleSize N d (4 * B) η ≤
      Nat.ceil ((W.card : ℝ) *
        (2 * ((hyperbolicCross N d).card : ℝ) * Real.log (5 * B) + Real.log (1 / η))) := by
  classical
  set m : ℕ := Nat.ceil ((W.card : ℝ) *
    (2 * ((hyperbolicCross N d).card : ℝ) * Real.log (5 * B) + Real.log (1 / η)))
  have hcard_pos : (0 : ℝ) < (W.card : ℝ) :=
    Nat.cast_pos.mpr (isNormingSet_hcTrigPolySpace_nonempty hN hW).card_pos
  have hlog5B : 0 ≤ Real.log (5 * B) := Real.log_nonneg (by linarith)
  have hlogη : 0 < Real.log (1 / η) := Real.log_pos (one_lt_one_div hη0 hη1)
  have hm_pos : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  have instFD : FiniteDimensional ℝ ((hcTrigPolySpace N d).restrictScalars ℝ) :=
    FiniteDimensional.trans ℝ ℂ (hcTrigPolySpace N d)
  have hprob := prob_randomNorming_of_deterministic
    (V := (hcTrigPolySpace N d).restrictScalars ℝ) (isTranslationInvariant_hcTrigPolySpace N d)
    hB hW (iIndepFun_eval_haarProdMeasure d m) (measurePreserving_eval_haarProdMeasure d m) hη0
    (by
      have hfr : (Module.finrank ℝ ((hcTrigPolySpace N d).restrictScalars ℝ) : ℝ) =
          2 * ((hyperbolicCross N d).card : ℝ) := by exact_mod_cast finrank_real_hcTrigPolySpace N d
      rw [hfr]; exact Nat.le_ceil _)
  simp only [Submodule.coe_restrictScalars] at hprob
  rw [← hcRandomNormingProb_eq] at hprob
  exact minRandomSampleSize_le hm_pos hprob

private lemma measurePreserving_unblocks_haarProdMeasure (d k m₀ : ℕ) :
    MeasurePreserving
      (fun (Y : Fin k → Fin m₀ → Torus d) (idx : Fin (k * m₀)) ↦
        Y (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2)
      (Measure.pi fun _ : Fin k ↦ haarProdMeasure d m₀)
      (haarProdMeasure d (k * m₀)) := by
  let unblocks : (Fin k → Fin m₀ → Torus d) → (Fin (k * m₀) → Torus d) :=
    fun Y idx ↦ Y (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
  have hmeas : Measurable unblocks := Measurable.of_eval fun idx ↦
    (measurable_pi_apply (finProdFinEquiv.symm idx).2).comp
      (measurable_pi_apply (finProdFinEquiv.symm idx).1)
  refine ⟨hmeas, ?_⟩
  rw [haarProdMeasure_def]
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : unblocks ⁻¹' (Set.univ.pi s) =
      Set.univ.pi fun j : Fin k ↦ Set.univ.pi fun i : Fin m₀ ↦ s (finProdFinEquiv (j, i)) := by
    ext Y; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, unblocks]
    exact ⟨fun h j i ↦ by simpa [finProdFinEquiv.symm_apply_apply] using h (finProdFinEquiv (j, i)),
      fun h idx ↦ by
        have hi := h (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
        rwa [Prod.mk.eta, finProdFinEquiv.apply_symm_apply] at hi⟩
  rw [hpre, Measure.pi_pi, Finset.prod_congr rfl fun _ _ ↦ Measure.pi_pi _ _,
    ← Fintype.prod_prod_type']
  exact Equiv.prod_comp finProdFinEquiv fun idx ↦ haarTorus d (s idx)

/-- Probability amplification by independent block repetition: for $B > 1$ and
$0 < \eta < \eta_0 < 1$,
$m_*(N, d, B, \eta) \le \lceil \log(1/\eta) / \log(1/\eta_0) \rceil \cdot m_*(N, d, B, \eta_0)$. -/
theorem minRandomSampleSize_amplify {N d : ℕ} {B η η₀ : ℝ} (hB : 1 < B) (hη : 0 < η)
    (hηlt : η < η₀) (hη₀ : η₀ < 1) :
    minRandomSampleSize N d B η ≤
      Nat.ceil (Real.log (1 / η) / Real.log (1 / η₀)) * minRandomSampleSize N d B η₀ := by
  classical
  have hη₀_pos : 0 < η₀ := hη.trans hηlt
  set m₀ : ℕ := minRandomSampleSize N d B η₀
  set k : ℕ := Nat.ceil (Real.log (1 / η) / Real.log (1 / η₀))
  have hlog0 : 0 < Real.log (1 / η₀) := Real.log_pos (one_lt_one_div hη₀_pos hη₀)
  have hlog_lt : Real.log (1 / η₀) < Real.log (1 / η) :=
    Real.log_lt_log (one_div_pos.mpr hη₀_pos) (one_div_lt_one_div_of_lt hη hηlt)
  have hk_pos : 1 ≤ k :=
    Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (div_pos (hlog0.trans hlog_lt) hlog0)).ne'
  refine minRandomSampleSize_le (Nat.mul_pos hk_pos (one_le_minRandomSampleSize hB hη₀_pos)) ?_
  let P : Measure (Fin k → Fin m₀ → Torus d) := Measure.pi fun _ : Fin k ↦ haarProdMeasure d m₀
  let unblocks : (Fin k → Fin m₀ → Torus d) → (Fin (k * m₀) → Torus d) :=
    fun Y idx ↦ Y (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
  have hmp := measurePreserving_unblocks_haarProdMeasure d k m₀
  let Good : Set (Fin m₀ → Torus d) :=
    {X | RandomNormingEvent (hcTrigPolySpace N d : Set C(Torus d, ℂ)) B X}
  have hGood_meas : MeasurableSet Good :=
    measurableSet_randomNormingEvent (hcTrigPolySpace N d : Set C(Torus d, ℂ)) B
  let BadAll : Set (Fin k → Fin m₀ → Torus d) := Set.univ.pi fun _ : Fin k ↦ Goodᶜ
  have hBadAll_meas : MeasurableSet BadAll := MeasurableSet.univ_pi fun _ ↦ hGood_meas.compl
  have hBadAll_prob : P.real BadAll ≤ η := by
    have hP_eq : P.real BadAll = (1 - hcRandomNormingProb N d m₀ B) ^ k := by
      rw [Measure.real, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ENNReal.toReal_pow, ← Measure.real, probReal_compl_eq_one_sub hGood_meas,
        hcRandomNormingProb_def]
    rw [hP_eq]
    have hprob0 : 1 - η₀ ≤ hcRandomNormingProb N d m₀ B :=
      hcRandomNormingProb_minRandomSampleSize_ge hB hη₀_pos
    have hprob_le1 : hcRandomNormingProb N d m₀ B ≤ 1 :=
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    have hη₀_pow : η₀ ^ k ≤ η := by
      rw [← Real.log_le_log_iff (pow_pos hη₀_pos k) hη, Real.log_pow]
      have hk_ge : Real.log (1 / η) / Real.log (1 / η₀) ≤ (k : ℝ) := Nat.le_ceil _
      have hmul := (div_le_iff₀ hlog0).mp hk_ge
      rw [one_div, Real.log_inv, one_div, Real.log_inv] at hmul; linarith
    exact (pow_le_pow_left₀ (by linarith) (by linarith) k).trans hη₀_pow
  let Target : Set (Fin (k * m₀) → Torus d) :=
    {X | RandomNormingEvent (hcTrigPolySpace N d : Set C(Torus d, ℂ)) B X}
  have hsub : BadAllᶜ ⊆ unblocks ⁻¹' Target := fun Y hY ↦ by
    simp only [BadAll, Set.mem_compl_iff, Set.mem_pi, Set.mem_univ, forall_const] at hY
    push Not at hY
    obtain ⟨j, hj⟩ := hY
    simp only [Target, Set.mem_preimage, Set.mem_ofPred_eq, randomNormingEvent_def]
    simp only [Good, Set.mem_ofPred_eq, randomNormingEvent_def] at hj
    refine isNormingSet_mono_set (by linarith : 0 ≤ B) ?_ hj
    intro y hy; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    refine Finset.mem_image.mpr ⟨finProdFinEquiv (j, i), Finset.mem_univ _, ?_⟩
    dsimp only [unblocks]; rw [finProdFinEquiv.symm_apply_apply]
  rw [hcRandomNormingProb_def]
  calc 1 - η ≤ 1 - P.real BadAll := by linarith
    _ = P.real BadAllᶜ := (probReal_compl_eq_one_sub hBadAll_meas).symm
    _ ≤ P.real (unblocks ⁻¹' Target) := measureReal_mono hsub
    _ = (haarProdMeasure d (k * m₀)).real Target := by
      rw [Measure.real, Measure.real,
        hmp.measure_preimage (measurableSet_randomNormingEvent _ _).nullMeasurableSet]

end MinSampleSizeAndAmplification

end

end

end Papers.arxiv_2610_07679
