module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: You-Gan Wang, Jinran Wu, Geoffrey J.
   McLachlan, "Learning from Uncertainty-dependent Missing Labels for Semi-supervised
   Classification", arXiv:2608.23960v1, https://arxiv.org/abs/2608.23960. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_23960.Misspecification

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.FactorsThrough

/-!
# Godambe Variability and Sensitivity Block Decompositions under MAR

Section 3.2 of Wang, Wu, and McLachlan (`arXiv:2608.23960v1`) under
standard Lean axioms on `(Ω, mΩ, P₀)`: MAR and mechanism-specification block decompositions
for the Godambe variability block `B_{θθ}` (`variabilityBlockTheta_cross_eq`,
`variabilityBlockTheta_of_mech_specified`), the partial-labeling sensitivity block
`A_{θθ}^{\mathrm{pc}}` (`sensitivityBlockThetaPC_eq_sub_misspecIMissWeighted`,
`sensitivityBlockThetaPC_eq_sensitivityMatrix_sub_misspecIMissWeighted`), and the logistic-link
mechanism sensitivity block `A_{θθ}^{\mathrm{mech}}` (`sensitivityBlockThetaMech_sigmoid_eq`,
`sensitivityBlockThetaMech_sigmoid_of_mech_specified`).

## Main declarations
`variabilityBlockTheta_cross_eq`, `variabilityBlockTheta_of_mech_specified`,
`sensitivityBlockThetaPC_eq_sub_misspecIMissWeighted`,
`sensitivityBlockThetaPC_eq_sensitivityMatrix_sub_misspecIMissWeighted`,
`sensitivityBlockThetaMech_sigmoid_eq`, `sensitivityBlockThetaMech_sigmoid_of_mech_specified`.

## Source correspondence
Section 3.2 in `AoS_2026-07_.tex`: orthogonal
splitting of `B_{θθ}`, Louis decomposition of `A_{θθ}^{\mathrm{pc}}`, and logistic-link
mechanism curvature decomposition of `A_{θθ}^{\mathrm{mech}}`.
-/

public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped MatrixOrder BigOperators Matrix Topology ENNReal
namespace Papers.arxiv_2608_23960

variable {Ω ι₁ 𝒴 : Type*} {mΩ : MeasurableSpace Ω} {g : ℕ}

section CondExpHelpers
variable [MeasurableSpace 𝒴] {P₀ : Measure[mΩ] Ω} [IsFiniteMeasure P₀]
  {Y : Ω → 𝒴} {Z : Ω → Fin g} {M : Ω → Bool}
local notation "mY" => MeasurableSpace.comap Y inferInstance

private lemma integrable_mInd (hM : Measurable M) : Integrable (fun ω ↦ mInd (M ω)) P₀ :=
  Integrable.of_bound ((measurable_of_countable mInd).comp hM).aestronglyMeasurable 1
    (ae_of_all P₀ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (mInd_nonneg _)]; exact mInd_le_one _)

private lemma integrable_bool_ind (hM : Measurable M) (b : Bool) :
    Integrable ((M ⁻¹' {b}).indicator (fun _ ↦ (1 : ℝ))) P₀ :=
  Integrable.of_bound
    (measurable_const.indicator (hM (measurableSet_singleton b))).aestronglyMeasurable
    1 (ae_of_all P₀ fun ω ↦ by by_cases h : M ω = b <;> simp [h])

private lemma condExp_bool_ind_ae (hY : Measurable Y) (hM : Measurable M) {r_star : 𝒴 → ℝ}
    (hM_cond : P₀[fun ω ↦ mInd (M ω) | mY] =ᵐ[P₀] fun ω ↦ r_star (Y ω)) :
    P₀[(M ⁻¹' {false}).indicator (fun _ ↦ (1 : ℝ)) | mY] =ᵐ[P₀] (fun ω ↦ 1 - r_star (Y ω)) ∧
      P₀[(M ⁻¹' {true}).indicator (fun _ ↦ (1 : ℝ)) | mY] =ᵐ[P₀] fun ω ↦ r_star (Y ω) := by
  refine ⟨?_, by rwa [show (M ⁻¹' {true}).indicator (fun _ ↦ (1 : ℝ)) = fun ω ↦ mInd (M ω) from
    by ext ω; cases hω : M ω <;> simp [mInd_def, hω]]⟩
  rw [show (M ⁻¹' {false}).indicator (fun _ ↦ (1 : ℝ)) = (fun _ ↦ (1 : ℝ)) - fun ω ↦ mInd (M ω)
    from by ext ω; cases hω : M ω <;> simp [mInd_def, hω]]
  filter_upwards [condExp_sub (integrable_const (1 : ℝ)) (integrable_mInd hM) mY, hM_cond] with
    ω h1 h2
  have hc : P₀[fun _ : Ω ↦ (1 : ℝ) | mY] = fun _ ↦ 1 := condExp_const (Measurable.comap_le hY) 1
  simp only [Pi.sub_apply, hc] at h1; rw [h1, h2]

omit [IsFiniteMeasure P₀] in
private lemma integrable_mul_indZ_comp (hY : Measurable Y) (hZ : Measurable Z) {w : Ω → ℝ}
    (hw : Measurable w) (hwb : ∀ ω, |w ω| ≤ 1) {v : 𝒴 → Fin g → ℝ}
    (hv : ∀ z, Measurable (fun y ↦ v y z)) (hV_int : Integrable (fun ω ↦ v (Y ω) (Z ω)) P₀)
    (z : Fin g) :
    Integrable (fun ω ↦ w ω * (Z ⁻¹' {z}).indicator (fun _ ↦ (1 : ℝ)) ω * v (Y ω) (Z ω)) P₀ := by
  let indZ : Ω → ℝ := (Z ⁻¹' {z}).indicator (fun _ ↦ (1 : ℝ))
  have heq : (fun ω ↦ w ω * indZ ω * v (Y ω) (Z ω)) = fun ω ↦ w ω * indZ ω * v (Y ω) z := by
    ext ω; by_cases hZω : Z ω = z <;> [simp [hZω]; simp [indZ, hZω]]
  rw [heq]; refine hV_int.norm.mono' (((hw.mul (measurable_const.indicator
    (hZ (measurableSet_singleton z)))).mul ((hv z).comp hY)).aestronglyMeasurable)
    (ae_of_all P₀ fun ω ↦ ?_)
  rw [← congr_fun heq ω, Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (abs_nonneg _) ((mul_le_of_le_one_right (abs_nonneg _)
    (by by_cases hZω : Z ω = z <;> simp [indZ, hZω])).trans (hwb ω))

private lemma condExp_mul_indZ_comp (hY : Measurable Y) (hZ : Measurable Z) {w : Ω → ℝ}
    (hw : Measurable w) (hwb : ∀ ω, |w ω| ≤ 1) {v : 𝒴 → Fin g → ℝ}
    (hv : ∀ z, Measurable (fun y ↦ v y z)) (hV_int : Integrable (fun ω ↦ v (Y ω) (Z ω)) P₀)
    (z : Fin g) :
    P₀[fun ω ↦ w ω * (Z ⁻¹' {z}).indicator (fun _ ↦ (1 : ℝ)) ω * v (Y ω) (Z ω) | mY] =ᵐ[P₀]
      fun ω ↦ v (Y ω) z * P₀[fun ω' ↦ w ω' * (Z ⁻¹' {z}).indicator (fun _ ↦ (1 : ℝ)) ω' | mY]
        ω := by
  have hmY := Measurable.comap_le hY
  let indZ : Ω → ℝ := (Z ⁻¹' {z}).indicator (fun _ ↦ (1 : ℝ))
  have hwz_int : Integrable (fun ω ↦ w ω * indZ ω) P₀ := Integrable.of_bound
    ((hw.mul (measurable_const.indicator (hZ (measurableSet_singleton z)))).aestronglyMeasurable) 1
    (ae_of_all P₀ fun ω ↦ by rw [Real.norm_eq_abs, abs_mul]; exact (mul_le_of_le_one_right
      (abs_nonneg _) (by by_cases hZω : Z ω = z <;> simp [indZ, hZω])).trans (hwb ω))
  let A : ℕ → Set Ω := fun n ↦ {ω | |v (Y ω) z| ≤ (n : ℝ)}
  have hA_meas : ∀ n, MeasurableSet[mY] (A n) := fun n ↦ ⟨{y | |v y z| ≤ (n : ℝ)},
    measurableSet_le (continuous_abs.measurable.comp (hv z)) measurable_const, rfl⟩
  have h_ae_n : ∀ n : ℕ, ∀ᵐ ω ∂P₀, ω ∈ A n → P₀[fun ω' ↦ w ω' * indZ ω' * v (Y ω') (Z ω') | mY]
      ω = v (Y ω) z * P₀[fun ω' ↦ w ω' * indZ ω' | mY] ω := fun n ↦ by
    let g_n : Ω → ℝ := (A n).indicator (fun ω ↦ v (Y ω) z)
    have heq : (fun ω ↦ g_n ω * (w ω * indZ ω)) = (A n).indicator (fun ω ↦ w ω * indZ ω *
        v (Y ω) (Z ω)) := by
      ext ω; if hω : ω ∈ A n then by_cases hZω : Z ω = z <;>
        [simp [g_n, hω, indZ, hZω]; simp [g_n, hω, indZ, hZω]]; ring else simp [g_n, hω]
    have hce := condExp_indicator (integrable_mul_indZ_comp hY hZ hw hwb hv hV_int z) (hA_meas n)
    rw [← heq] at hce
    filter_upwards [hce, condExp_stronglyMeasurable_mul_of_bound hmY (((hv z).comp
      (comap_measurable Y)).stronglyMeasurable.indicator (hA_meas n)) hwz_int n (ae_of_all P₀
        fun ω ↦ if hω : ω ∈ A n then by simpa [g_n, Set.indicator_of_mem hω, Real.norm_eq_abs]
          using (show |v (Y ω) z| ≤ n from hω) else
          by simp [Set.indicator_of_notMem hω, Nat.cast_nonneg n])] with ω hc hp hω
    simpa only [g_n, Set.indicator_of_mem hω, Pi.mul_apply, Function.comp_apply] using
      hc.symm.trans hp
  rw [← ae_all_iff] at h_ae_n; filter_upwards [h_ae_n] with ω hω
  obtain ⟨n, hn⟩ := exists_nat_ge |v (Y ω) z|; exact hω n hn

omit [IsFiniteMeasure P₀] in
private lemma tendsto_integral_indicator_le (hY : Measurable Y) {u : 𝒴 → ℝ} (hu : Measurable u)
    {f : Ω → ℝ} (hf : Integrable f P₀) :
    Tendsto (fun n : ℕ ↦ ∫ ω, ({ω' | |u (Y ω')| ≤ (n : ℝ)}).indicator f ω ∂P₀)
      atTop (𝓝 (∫ ω, f ω ∂P₀)) :=
  tendsto_integral_of_dominated_convergence (fun ω ↦ ‖f ω‖)
    (fun n ↦ hf.1.indicator (measurableSet_le (continuous_abs.measurable.comp (hu.comp hY))
      measurable_const)) hf.norm
    (fun n ↦ ae_of_all P₀ fun ω ↦ by by_cases hω : |u (Y ω)| ≤ (n : ℝ) <;> simp [hω])
    (ae_of_all P₀ fun ω ↦ let ⟨n₀, hn₀⟩ := exists_nat_ge |u (Y ω)|
      tendsto_atTop_of_eventually_const (i₀ := n₀) fun n hn ↦ by
        simp [Set.indicator_of_mem (show ω ∈ {ω' | |u (Y ω')| ≤ (n : ℝ)} from
          hn₀.trans (Nat.cast_le.2 hn))])

end CondExpHelpers

section MechDecomposition
variable [MeasurableSpace 𝒴] {P₀ : Measure[mΩ] Ω} [IsProbabilityMeasure P₀]
  {Y : Ω → 𝒴} {Z : Ω → Fin g} {M : Ω → Bool}
local notation "mY" => MeasurableSpace.comap Y inferInstance

private lemma measurable_mechResidual_aux {h h' : ℝ → ℝ} (hh'_meas : Measurable h')
    {η r_star : 𝒴 → ℝ} (hr_meas : Measurable r_star) (hη_meas : Measurable η)
    (hr_eq : ∀ y, r_star y = h (η y)) (b : Bool) :
    Measurable (fun y ↦ mechResidual h h' (η y) b) := by
  have hh_meas : Measurable (fun y ↦ h (η y)) := (funext fun y ↦ (hr_eq y).symm) ▸ hr_meas
  cases b <;> simp only [mechResidual_def, mInd_false, mInd_true] <;>
    exact ((measurable_const.sub hh_meas).div (hh_meas.mul (measurable_const.sub hh_meas))).mul
      (hh'_meas.comp hη_meas)

omit [IsProbabilityMeasure P₀] in
private lemma memLp_mInd_branch_mul (hM : Measurable M) {f : Ω → ℝ} (hf : MemLp f 2 P₀)
    (useTrue : Bool) :
    MemLp (fun ω ↦ (if useTrue then mInd (M ω) else 1 - mInd (M ω)) * f ω) 2 P₀ := by
  have hm : Measurable (fun ω ↦ if useTrue then mInd (M ω) else 1 - mInd (M ω)) := by
    cases useTrue <;> [exact measurable_const.sub ((measurable_of_countable mInd).comp hM);
      exact (measurable_of_countable mInd).comp hM]
  refine hf.of_le_mul (c := 1) (hm.aestronglyMeasurable.mul hf.aestronglyMeasurable) (ae_of_all P₀
    fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, one_mul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (abs_nonneg _) (by cases useTrue <;> cases M ω <;> simp [mInd_def])

private lemma integral_bool_branch_eq_zero (hY : Measurable Y) (hM : Measurable M)
    {r_star : 𝒴 → ℝ} (hM_cond : P₀[fun ω ↦ mInd (M ω) | mY] =ᵐ[P₀] fun ω ↦ r_star (Y ω))
    {u_true u_false : 𝒴 → ℝ} (hu_true : Measurable u_true) (hu_false : Measurable u_false)
    (hzero : ∀ y, r_star y * u_true y + (1 - r_star y) * u_false y = 0)
    (hint : Integrable (fun ω ↦ if M ω then u_true (Y ω) else u_false (Y ω)) P₀) :
    ∫ ω, (if M ω then u_true (Y ω) else u_false (Y ω)) ∂P₀ = 0 := by
  have hmY := Measurable.comap_le hY
  obtain ⟨hcond_false, hcond_true⟩ := condExp_bool_ind_ae hY hM hM_cond
  let u_m : 𝒴 → ℝ := fun y ↦ max |u_true y| |u_false y|
  have hu_m : Measurable u_m := (continuous_abs.measurable.comp hu_true).max
    (continuous_abs.measurable.comp hu_false)
  let S_n : ℕ → Set Ω := fun n ↦ {ω' | |u_m (Y ω')| ≤ (n : ℝ)}
  let indM (b : Bool) : Ω → ℝ := (M ⁻¹' {b}).indicator (fun _ ↦ (1 : ℝ))
  have h_Bn : ∀ n : ℕ, ∫ ω, (S_n n).indicator
      (fun ω' ↦ if M ω' then u_true (Y ω') else u_false (Y ω')) ω ∂P₀ = 0 := fun n ↦ by
    have hB : MeasurableSet[mY] (S_n n) :=
      ⟨{y | |u_m y| ≤ (n : ℝ)}, measurableSet_le (continuous_abs.measurable.comp hu_m)
        measurable_const, rfl⟩
    let fn (u : 𝒴 → ℝ) : Ω → ℝ := (S_n n).indicator (fun ω ↦ u (Y ω))
    let br (b : Bool) (u : 𝒴 → ℝ) (hu : Measurable u) (hb : ∀ ω ∈ S_n n, |u (Y ω)| ≤ (n : ℝ)) :
        Integrable (fun ω ↦ fn u ω * indM b ω) P₀ ∧
        P₀[fn u * indM b | mY] =ᵐ[P₀] fn u * P₀[indM b | mY] := by
      have hf_sm := (hu.comp (comap_measurable Y)).stronglyMeasurable.indicator hB
      have hi := integrable_bool_ind (P₀ := P₀) hM b
      have hbd : ∀ᵐ ω ∂P₀, ‖fn u ω‖ ≤ (n : ℝ) := ae_of_all P₀ fun ω ↦ if hω : ω ∈ S_n n then
        by simpa [fn, Set.indicator_of_mem hω, Real.norm_eq_abs] using hb ω hω
        else by simp [fn, Set.indicator_of_notMem hω, Nat.cast_nonneg n]
      exact ⟨Integrable.of_bound ((hf_sm.mono hmY).aestronglyMeasurable.mul
        hi.aestronglyMeasurable) n (hbd.mono fun ω hω ↦ (norm_mul_le _ _).trans
          ((mul_le_of_le_one_right (norm_nonneg _)
            (by by_cases hMω : M ω = b <;> simp [indM, hMω])).trans hω)),
        condExp_stronglyMeasurable_mul_of_bound hmY hf_sm hi n hbd⟩
    obtain ⟨hi1, hp1⟩ := br true u_true hu_true fun ω h ↦
      (le_max_left _ _).trans ((le_abs_self _).trans h)
    obtain ⟨hi0, hp0⟩ := br false u_false hu_false fun ω h ↦
      (le_max_right _ _).trans ((le_abs_self _).trans h)
    have hsplit : (S_n n).indicator (fun ω ↦ if M ω then u_true (Y ω) else u_false (Y ω)) =
        (fun ω ↦ fn u_true ω * indM true ω) + (fun ω ↦ fn u_false ω * indM false ω) := by
      ext ω; by_cases hω : ω ∈ S_n n <;> [cases hMω : M ω <;> simp [fn, indM, hω, hMω];
        simp [fn, hω]]
    have hzero_ae : P₀[(fun ω ↦ fn u_true ω * indM true ω) +
        (fun ω ↦ fn u_false ω * indM false ω) | mY] =ᵐ[P₀] 0 := by
      filter_upwards [condExp_add hi1 hi0 mY, hp1, hp0, hcond_true, hcond_false] with
        ω ha h1 h0 ht hf
      change P₀[(fun ω' ↦ fn u_true ω' * indM true ω') + _ | mY] ω = 0
      rw [show P₀[(fun ω' ↦ fn u_true ω' * indM true ω') + _ | mY] ω =
        P₀[fn u_true * indM true | mY] ω + P₀[fn u_false * indM false | mY] ω from ha, h1, h0]
      simp only [Pi.mul_apply]; have ht' : P₀[indM true | mY] ω = r_star (Y ω) := ht
      have hf' : P₀[indM false | mY] ω = 1 - r_star (Y ω) := hf
      rw [ht', hf']; by_cases hω : ω ∈ S_n n
      · simp only [fn, Set.indicator_of_mem hω]; linear_combination hzero (Y ω)
      · simp [fn, Set.indicator_of_notMem hω]
    rw [← integral_condExp hmY, hsplit, integral_congr_ae hzero_ae]; simp
  have htend := tendsto_integral_indicator_le hY hu_m hint
  change Tendsto (fun n : ℕ ↦ ∫ ω, (S_n n).indicator
    (fun ω' ↦ if M ω' then u_true (Y ω') else u_false (Y ω')) ω ∂P₀) atTop
    (𝓝 (∫ ω, (if M ω then u_true (Y ω) else u_false (Y ω)) ∂P₀)) at htend
  simp_rw [h_Bn] at htend
  exact (tendsto_const_nhds_iff.mp htend).symm

private lemma condExp_false_ind_mul_comp [StandardBorelSpace Ω] (hY : Measurable Y)
    (hZ : Measurable Z) (hM : Measurable M) (hMAR : M ⟂ᵢ[Y, hY; P₀] Z) {v : 𝒴 → Fin g → ℝ}
    (hv : ∀ z, Measurable (fun y ↦ v y z)) (hV_int : Integrable (fun ω ↦ v (Y ω) (Z ω)) P₀) :
    P₀[fun ω ↦ (M ⁻¹' {false}).indicator (fun _ ↦ (1 : ℝ)) ω * v (Y ω) (Z ω) | mY] =ᵐ[P₀]
      fun ω ↦ P₀[(M ⁻¹' {false}).indicator (fun _ ↦ (1 : ℝ)) | mY] ω *
        P₀[fun ω' ↦ v (Y ω') (Z ω') | mY] ω := by
  let indM : Ω → ℝ := (M ⁻¹' {false}).indicator (fun _ ↦ (1 : ℝ))
  let indZ : Fin g → Ω → ℝ := fun z ↦ (Z ⁻¹' {z}).indicator (fun _ ↦ (1 : ℝ))
  have hindM : Measurable indM := measurable_const.indicator (hM (measurableSet_singleton false))
  have hindM_le : ∀ ω, |indM ω| ≤ 1 := fun ω ↦ by by_cases hMω : M ω = false <;> simp [indM, hMω]
  have h_term (z : Fin g) : P₀[fun ω ↦ indM ω * indZ z ω * v (Y ω) (Z ω) | mY] =ᵐ[P₀]
      fun ω ↦ P₀[indM | mY] ω * P₀[fun ω' ↦ indZ z ω' * v (Y ω') (Z ω') | mY] ω := by
    have hmar := (condIndepFun_iff_condExp_inter_preimage_eq_mul hM hZ).mp hMAR
      {false} {z} (measurableSet_singleton false) (measurableSet_singleton z)
    have h_inter : (fun ω ↦ indM ω * indZ z ω) = (M ⁻¹' {false} ∩ Z ⁻¹' {z}).indicator
        (fun _ ↦ (1 : ℝ)) := by
      ext ω; by_cases hMω : M ω = false <;> by_cases hZω : Z ω = z <;> simp [indM, indZ, hMω, hZω]
    filter_upwards [condExp_mul_indZ_comp hY hZ hindM hindM_le hv hV_int z,
      condExp_mul_indZ_comp hY hZ (w := fun _ ↦ 1) measurable_const (fun _ ↦ by norm_num)
        hv hV_int z, hmar] with ω ha hb hm
    have hb' : P₀[fun ω' ↦ indZ z ω' * v (Y ω') (Z ω') | mY] ω = v (Y ω) z * P₀[indZ z | mY] ω :=
      by simpa only [one_mul] using hb
    rw [ha, hb', h_inter, hm]; ring
  have hsum1 : ∀ ω, ∑ z : Fin g, indZ z ω = 1 := fun ω ↦ by
    rw [Finset.sum_eq_single (Z ω)] <;> simp +contextual [indZ, eq_comm]
  have hlhs := condExp_finsetSum (s := Finset.univ)
    (fun z _ ↦ integrable_mul_indZ_comp hY hZ hindM hindM_le hv hV_int z) mY
  have hrhs := condExp_finsetSum (s := Finset.univ) (fun z _ ↦
    integrable_mul_indZ_comp hY hZ (w := fun _ ↦ 1) measurable_const (fun _ ↦ by norm_num) hv
      hV_int z) mY
  rw [show (∑ z : Fin g, fun ω ↦ indM ω * indZ z ω * v (Y ω) (Z ω)) =
    fun ω ↦ indM ω * v (Y ω) (Z ω) from by ext ω; simp only [Finset.sum_apply, ← Finset.sum_mul,
      ← Finset.mul_sum, hsum1 ω, mul_one]] at hlhs
  rw [show (∑ z : Fin g, fun ω ↦ (1 : ℝ) * indZ z ω * v (Y ω) (Z ω)) = fun ω ↦ v (Y ω) (Z ω)
    from by ext ω; simp only [one_mul, Finset.sum_apply, ← Finset.sum_mul, hsum1 ω]] at hrhs
  filter_upwards [hlhs, hrhs, ae_all_iff.2 h_term] with ω h1 h2 h3
  dsimp only [indM] at h1; rw [h1, h2]; simp only [Finset.sum_apply]; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ ↦ by simpa only [one_mul] using h3 z

private lemma condExp_false_ind_mul_bdd [StandardBorelSpace Ω] (hY : Measurable Y)
    (hZ : Measurable Z) (hM : Measurable M) (hMAR : M ⟂ᵢ[Y, hY; P₀] Z) {r_star : 𝒴 → ℝ}
    (hM_cond : P₀[fun ω ↦ mInd (M ω) | mY] =ᵐ[P₀] fun ω ↦ r_star (Y ω)) {c : 𝒴 → ℝ}
    (hc : Measurable c) {C : ℝ} (hC : ∀ ω, |c (Y ω)| ≤ C) {w : 𝒴 → Fin g → ℝ}
    (hw : ∀ z, Measurable (fun y ↦ w y z)) (hw_int : Integrable (fun ω ↦ w (Y ω) (Z ω)) P₀) :
    P₀[fun ω ↦ (M ⁻¹' {false}).indicator (fun _ ↦ (1 : ℝ)) ω * (c (Y ω) * w (Y ω) (Z ω)) | mY]
      =ᵐ[P₀] fun ω ↦ (1 - r_star (Y ω)) * c (Y ω) * P₀[fun ω' ↦ w (Y ω') (Z ω') | mY] ω := by
  have hmY := Measurable.comap_le hY
  have hc_sm := (hc.comp (comap_measurable Y)).stronglyMeasurable
  have hcw_int : Integrable (fun ω ↦ c (Y ω) * w (Y ω) (Z ω)) P₀ :=
    (hw_int.norm.const_mul (max C 0)).mono' ((hc_sm.mono hmY).aestronglyMeasurable.mul
      hw_int.aestronglyMeasurable) (ae_of_all P₀ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right ((hC ω).trans (le_max_left C 0)) (abs_nonneg _))
  obtain ⟨hcond_false, _⟩ := condExp_bool_ind_ae hY hM hM_cond
  filter_upwards [condExp_false_ind_mul_comp hY hZ hM hMAR (v := fun y z ↦ c y * w y z)
    (fun z ↦ hc.mul (hw z)) hcw_int, hcond_false, condExp_stronglyMeasurable_mul_of_bound hmY hc_sm
    hw_int C (ae_of_all P₀ fun ω ↦ by simpa [Real.norm_eq_abs] using hC ω)] with ω h1 h2 h3
  have h3' : P₀[fun ω' ↦ c (Y ω') * w (Y ω') (Z ω') | mY] ω =
      c (Y ω) * P₀[fun ω' ↦ w (Y ω') (Z ω') | mY] ω := h3
  rw [h1, h2, h3']; ring

/-- Exact cross-covariance formula between `(1 - M) S_c + M S_y` and `q η_dot` when the
missingness mechanism is MAR and correctly specified (`P₀[M | Y] =ᵐ h(η(Y))`), even if `S_y`
differs from `E₀[S_c | Y]`. -/
theorem variabilityBlockTheta_cross_eq [StandardBorelSpace Ω] (hY : Measurable Y)
    (hZ : Measurable Z) (hM : Measurable M) (hMAR : M ⟂ᵢ[Y, hY; P₀] Z) {r_star : 𝒴 → ℝ}
    (hr_meas : Measurable r_star) (hr_pos : ∀ y, 0 < r_star y) (hr_lt_one : ∀ y, r_star y < 1)
    (hM_cond : P₀[fun ω ↦ mInd (M ω) | MeasurableSpace.comap Y inferInstance] =ᵐ[P₀]
      fun ω ↦ r_star (Y ω)) {h h' : ℝ → ℝ} (hh'_meas : Measurable h') {η : 𝒴 → ℝ}
    (hη_meas : Measurable η) (hr_eq : ∀ y, r_star y = h (η y)) {s_c : 𝒴 → Fin g → ι₁ → ℝ}
    (hs_c : ∀ z i, Measurable (fun y ↦ s_c y z i)) {S_c : Ω → ι₁ → ℝ}
    (hSc_eq : ∀ ω i, S_c ω i = s_c (Y ω) (Z ω) i) (hSc_L2 : ∀ i, MemLp (fun ω ↦ S_c ω i) 2 P₀)
    {s_y : 𝒴 → ι₁ → ℝ} (hs_y : ∀ i, Measurable (fun y ↦ s_y y i)) {S_y : Ω → ι₁ → ℝ}
    (hSy_eq : ∀ ω i, S_y ω i = s_y (Y ω) i) (hSy_L2 : ∀ i, MemLp (fun ω ↦ S_y ω i) 2 P₀)
    {η_d : 𝒴 → ι₁ → ℝ} (hη_d : ∀ i, Measurable (fun y ↦ η_d y i)) {η_dot : Ω → ι₁ → ℝ}
    (hη_dot_eq : ∀ ω i, η_dot ω i = η_d (Y ω) i)
    (hT3_L2 : ∀ i, MemLp (fun ω ↦ mechResidual h h' (η (Y ω)) (M ω) * η_dot ω i) 2 P₀)
    (i j : ι₁) : cov[fun ω ↦ (1 - mInd (M ω)) * S_c ω i + mInd (M ω) * S_y ω i,
        fun ω ↦ mechResidual h h' (η (Y ω)) (M ω) * η_dot ω j; P₀] = ∫ ω, h' (η (Y ω)) *
        (S_y ω i - condMeanScore P₀ (MeasurableSpace.comap Y inferInstance) S_c ω i) *
        η_dot ω j ∂P₀ := by
  have hmY := Measurable.comap_le hY
  let q : Ω → ℝ := fun ω ↦ mechResidual h h' (η (Y ω)) (M ω)
  let T_mech : Ω → ℝ := fun ω ↦ q ω * η_dot ω j
  let T_pc : Ω → ℝ := fun ω ↦ (1 - mInd (M ω)) * S_c ω i + mInd (M ω) * S_y ω i
  have hbranch_zero (f_y : 𝒴 → ℝ) (hf_y : Measurable f_y)
      (hint : Integrable (fun ω ↦ f_y (Y ω) * T_mech ω) P₀) :
      ∫ ω, f_y (Y ω) * T_mech ω ∂P₀ = 0 := by
    let u_t : 𝒴 → ℝ := fun y ↦ f_y y * (mechResidual h h' (η y) true * η_d y j)
    let u_f : 𝒴 → ℝ := fun y ↦ f_y y * (mechResidual h h' (η y) false * η_d y j)
    have heq : (fun ω ↦ if M ω then u_t (Y ω) else u_f (Y ω)) = fun ω ↦ f_y (Y ω) * T_mech ω := by
      ext ω; cases hMω : M ω <;> simp [u_t, u_f, T_mech, q, hMω, hη_dot_eq]
    rw [← heq]; exact integral_bool_branch_eq_zero hY hM hM_cond
      (hf_y.mul ((measurable_mechResidual_aux hh'_meas hr_meas hη_meas hr_eq true).mul (hη_d j)))
      (hf_y.mul ((measurable_mechResidual_aux hh'_meas hr_meas hη_meas hr_eq false).mul (hη_d j)))
      (fun y ↦ by
        have hm := mechResidual_mean_zero (h' := h')
          (hr_eq y ▸ hr_pos y).ne' (hr_eq y ▸ hr_lt_one y).ne
        rw [show r_star y * u_t y + (1 - r_star y) * u_f y = f_y y * η_d y j * (h (η y) *
          mechResidual h h' (η y) true + (1 - h (η y)) * mechResidual h h' (η y) false) from by
          simp only [u_t, u_f, hr_eq]; ring, hm, mul_zero]) (by rwa [heq])
  have hSyT_int : Integrable (fun ω ↦ S_y ω i * T_mech ω) P₀ := (hSy_L2 i).integrable_mul (hT3_L2 j)
  let res_fn : Ω → ℝ := fun ω ↦ (1 - mInd (M ω)) * (S_c ω i - S_y ω i) * T_mech ω
  have hres_int : Integrable res_fn P₀ :=
    (memLp_mInd_branch_mul hM ((hSc_L2 i).sub (hSy_L2 i)) false).integrable_mul (hT3_L2 j)
  have hcov_eq : cov[T_pc, T_mech; P₀] = ∫ ω, res_fn ω ∂P₀ := by
    have hT_mech_mean : ∫ ω, T_mech ω ∂P₀ = 0 := by
      simpa only [one_mul] using
        hbranch_zero (fun _ ↦ 1) measurable_const (by simpa using (hT3_L2 j).integrable one_le_two)
    have hSy_mech_zero : ∫ ω, S_y ω i * T_mech ω ∂P₀ = 0 := by
      rw [show (fun ω ↦ S_y ω i * T_mech ω) = fun ω ↦ s_y (Y ω) i * T_mech ω from
        funext fun ω ↦ by simp [hSy_eq]]; exact hbranch_zero (fun y ↦ s_y y i) (hs_y i)
        (hSyT_int.congr (ae_of_all P₀ fun ω ↦ by simp [T_mech, q, hSy_eq]))
    have hTpc_L2 : MemLp T_pc 2 P₀ :=
      (memLp_mInd_branch_mul hM (hSc_L2 i) false).add (memLp_mInd_branch_mul hM (hSy_L2 i) true)
    rw [covariance_eq_sub hTpc_L2 (hT3_L2 j)]
    change ∫ ω, T_pc ω * T_mech ω ∂P₀ - (∫ ω, T_pc ω ∂P₀) * ∫ ω, T_mech ω ∂P₀ = _
    rw [hT_mech_mean, mul_zero, sub_zero, show (fun ω ↦ T_pc ω * T_mech ω) =
        fun ω ↦ S_y ω i * T_mech ω + res_fn ω from by ext ω; simp [T_pc, res_fn]; ring,
      integral_add hSyT_int hres_int, hSy_mech_zero, zero_add]
  rw [hcov_eq]
  let c : 𝒴 → ℝ := fun y ↦ -(h' (η y) / (1 - h (η y))) * η_d y j
  have hc_meas : Measurable c := ((hh'_meas.comp hη_meas).div
    (measurable_const.sub ((funext fun y ↦ (hr_eq y).symm) ▸ hr_meas))).neg.mul (hη_d j)
  let w : 𝒴 → Fin g → ℝ := fun y z ↦ s_c y z i - s_y y i
  let wZ : Ω → ℝ := fun ω ↦ w (Y ω) (Z ω)
  let mF : Ω → ℝ := (M ⁻¹' {false}).indicator (fun _ ↦ (1 : ℝ))
  have hw_meas : ∀ z, Measurable (fun y ↦ w y z) := fun z ↦ (hs_c z i).sub (hs_y i)
  have hw_int : Integrable wZ P₀ := ((hSc_L2 i).sub (hSy_L2 i)).integrable one_le_two |>.congr
    (ae_of_all P₀ fun ω ↦ by simp [wZ, w, hSc_eq, hSy_eq])
  have hce_w : P₀[wZ | mY] =ᵐ[P₀] fun ω ↦ condMeanScore P₀ mY S_c ω i - S_y ω i := by
    have hSy_ce := condExp_of_stronglyMeasurable hmY ((show (fun ω ↦ S_y ω i) =
      fun ω ↦ s_y (Y ω) i from funext fun ω ↦ hSy_eq ω i) ▸
        ((hs_y i).comp (comap_measurable Y)).stronglyMeasurable) ((hSy_L2 i).integrable one_le_two)
    rw [show wZ = (fun ω ↦ S_c ω i) - fun ω ↦ S_y ω i from by ext ω; simp [wZ, w, hSc_eq, hSy_eq]]
    filter_upwards [condExp_sub ((hSc_L2 i).integrable one_le_two)
      ((hSy_L2 i).integrable one_le_two) mY] with ω hω; rw [hω]; simp [condMeanScore_def, hSy_ce]
  have hprod_eq : res_fn = fun ω ↦ mF ω * (c (Y ω) * wZ ω) := by
    ext ω; cases hMω : M ω
    · have hh0 : h (η (Y ω)) ≠ 0 := (hr_eq _ ▸ hr_pos _).ne'
      simp [res_fn, mF, T_mech, q, hMω, mechResidual_false hh0, c, wZ, w, hSc_eq, hSy_eq,
        hη_dot_eq]; ring
    · simp [res_fn, mF, hMω]
  let B : ℕ → Set Ω := fun n ↦ {ω | |c (Y ω)| ≤ (n : ℝ)}
  have hB_meas : ∀ n, MeasurableSet (B n) := fun n ↦ hmY _ ⟨{y | |c y| ≤ (n : ℝ)},
    measurableSet_le (continuous_abs.measurable.comp hc_meas) measurable_const, rfl⟩
  let c_n : ℕ → 𝒴 → ℝ := fun n y ↦ if |c y| ≤ (n : ℝ) then c y else 0
  have hc_n_meas : ∀ n, Measurable (c_n n) := fun n ↦ Measurable.ite
    (measurableSet_le (continuous_abs.measurable.comp hc_meas) measurable_const)
    hc_meas measurable_const
  have hc_n_bdd : ∀ n ω, |c_n n (Y ω)| ≤ (n : ℝ) := fun n ω ↦ by
    dsimp [c_n]; split_ifs with hle <;> [exact hle; simp [Nat.cast_nonneg n]]
  let target : Ω → ℝ := fun ω ↦ h' (η (Y ω)) * (S_y ω i - condMeanScore P₀ mY S_c ω i) * η_dot ω j
  have hBn_eq (n : ℕ) : ∫ ω, (B n).indicator res_fn ω ∂P₀ = ∫ ω, (B n).indicator target ω ∂P₀ := by
    have hlhs : (B n).indicator res_fn = fun ω ↦ mF ω * (c_n n (Y ω) * wZ ω) := by
      ext ω; by_cases hω : ω ∈ B n
      · rw [Set.indicator_of_mem hω, congr_fun hprod_eq ω]
        simp [mF, c_n, show |c (Y ω)| ≤ n from hω]
      · simp [Set.indicator_of_notMem hω, c_n, show ¬ |c (Y ω)| ≤ n from hω]
    rw [hlhs, ← integral_condExp hmY]; refine integral_congr_ae ?_
    filter_upwards [condExp_false_ind_mul_bdd hY hZ hM hMAR hM_cond (hc_n_meas n) (hc_n_bdd n)
      hw_meas hw_int, hce_w] with ω h1 h2; rw [h1, h2]; by_cases hω : ω ∈ B n
    · have hh_ne : 1 - h (η (Y ω)) ≠ 0 := (sub_pos.2 (hr_eq _ ▸ hr_lt_one _)).ne'
      simp only [Set.indicator_of_mem hω, c_n, show |c (Y ω)| ≤ (n : ℝ) from hω, ↓reduceIte,
        hr_eq, c, hη_dot_eq, target]; field_simp; ring
    · simp [Set.indicator_of_notMem hω, c_n, show ¬ |c (Y ω)| ≤ (n : ℝ) from hω]
  have hηdot_meas : Measurable (fun ω ↦ η_dot ω j) :=
    (show (fun ω ↦ η_dot ω j) = (fun y ↦ η_d y j) ∘ Y from funext fun ω ↦ hη_dot_eq ω j) ▸
      (hη_d j).comp hY
  have h_mech_L2 : MemLp (fun ω ↦ h' (η (Y ω)) * η_dot ω j) 2 P₀ := by
    refine (hT3_L2 j).mono (((hh'_meas.comp hη_meas).comp hY).mul hηdot_meas).aestronglyMeasurable
      (ae_of_all P₀ fun ω ↦ ?_)
    have hr0 : 0 < h (η (Y ω)) := hr_eq _ ▸ hr_pos _
    have hr1 : h (η (Y ω)) < 1 := hr_eq _ ▸ hr_lt_one _
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    cases M ω
    · rw [show h' (η (Y ω)) * η_dot ω j = -(1 - h (η (Y ω))) *
          (mechResidual h h' (η (Y ω)) false * η_dot ω j) from by
        rw [mechResidual_false hr0.ne']; have h1 := (sub_pos.2 hr1).ne'; field_simp]
      rw [abs_mul, abs_neg, abs_of_pos (sub_pos.2 hr1)]
      exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
    · rw [show h' (η (Y ω)) * η_dot ω j =
          h (η (Y ω)) * (mechResidual h h' (η (Y ω)) true * η_dot ω j) from by
        rw [mechResidual_true hr1.ne]; have h0 := hr0.ne'; field_simp]
      rw [abs_mul, abs_of_pos hr0]
      exact mul_le_of_le_one_left (abs_nonneg _) hr1.le
  have htarget_int : Integrable target P₀ :=
    (((hSy_L2 i).sub (memLp_condMeanScore (hSc_L2 i) :
        MemLp (fun ω ↦ condMeanScore P₀ mY S_c ω i) 2 P₀)).integrable_mul h_mech_L2).congr
      (ae_of_all P₀ fun ω ↦ by simp only [target, Pi.sub_apply, Pi.mul_apply]; ring)
  have htend := tendsto_integral_indicator_le hY hc_meas hres_int
  change Tendsto (fun n : ℕ ↦ ∫ ω, (B n).indicator res_fn ω ∂P₀) atTop
    (𝓝 (∫ ω, res_fn ω ∂P₀)) at htend
  simp_rw [hBn_eq] at htend
  exact tendsto_nhds_unique htend (tendsto_integral_indicator_le hY hc_meas htarget_int)

/-- When the missingness mechanism is MAR and correctly specified (`P₀[M | Y] =ᵐ h(η(Y))`),
and `S_y` agrees a.e. with `P₀[S_c | Y]`, `(1 - M) S_c + M S_y` and `q η_dot` are uncorrelated and
`B_{θθ}` splits additively. -/
theorem variabilityBlockTheta_of_mech_specified [StandardBorelSpace Ω] (hY : Measurable Y)
    (hZ : Measurable Z) (hM : Measurable M) (hMAR : M ⟂ᵢ[Y, hY; P₀] Z) {r_star : 𝒴 → ℝ}
    (hr_meas : Measurable r_star) (hr_pos : ∀ y, 0 < r_star y) (hr_lt_one : ∀ y, r_star y < 1)
    (hM_cond : P₀[fun ω ↦ mInd (M ω) | MeasurableSpace.comap Y inferInstance] =ᵐ[P₀]
      fun ω ↦ r_star (Y ω)) {h h' : ℝ → ℝ} (hh'_meas : Measurable h') {η : 𝒴 → ℝ}
    (hη_meas : Measurable η) (hr_eq : ∀ y, r_star y = h (η y)) {s_c : 𝒴 → Fin g → ι₁ → ℝ}
    (hs_c : ∀ z i, Measurable (fun y ↦ s_c y z i)) {S_c : Ω → ι₁ → ℝ}
    (hSc_eq : ∀ ω i, S_c ω i = s_c (Y ω) (Z ω) i) (hSc_L2 : ∀ i, MemLp (fun ω ↦ S_c ω i) 2 P₀)
    {S_y : Ω → ι₁ → ℝ} (hSy_cond : ∀ i, P₀[fun ω ↦ S_c ω i |
      MeasurableSpace.comap Y inferInstance] =ᵐ[P₀] fun ω ↦ S_y ω i)
    {η_d : 𝒴 → ι₁ → ℝ} (hη_d : ∀ i, Measurable (fun y ↦ η_d y i)) {η_dot : Ω → ι₁ → ℝ}
    (hη_dot_eq : ∀ ω i, η_dot ω i = η_d (Y ω) i)
    (hT3_L2 : ∀ i, MemLp (fun ω ↦ mechResidual h h' (η (Y ω)) (M ω) * η_dot ω i) 2 P₀) :
    (∀ i j, cov[fun ω ↦ (1 - mInd (M ω)) * S_c ω i + mInd (M ω) * S_y ω i,
        fun ω ↦ mechResidual h h' (η (Y ω)) (M ω) * η_dot ω j; P₀] = 0) ∧ variabilityMatrix P₀
          (estScoreTheta S_c S_y M (fun ω ↦ mechResidual h h' (η (Y ω)) (M ω)) η_dot) =
        covMatrix P₀ (fun ω i ↦ (1 - mInd (M ω)) * S_c ω i + mInd (M ω) * S_y ω i) +
          covMatrix P₀ (fun ω i ↦ mechResidual h h' (η (Y ω)) (M ω) * η_dot ω i) := by
  let S_y' : Ω → ι₁ → ℝ := fun ω i ↦ condMeanScore P₀ mY S_c ω i
  let q : Ω → ℝ := fun ω ↦ mechResidual h h' (η (Y ω)) (M ω)
  let Tpc : Ω → ι₁ → ℝ := fun ω k ↦ (1 - mInd (M ω)) * S_c ω k + mInd (M ω) * S_y ω k
  let T3 : Ω → ι₁ → ℝ := fun ω k ↦ q ω * η_dot ω k
  have hSy_ae : ∀ i, (fun ω ↦ S_y ω i) =ᵐ[P₀] fun ω ↦ S_y' ω i := fun i ↦ by
    simp only [S_y', condMeanScore_def]
    exact (hSy_cond i).symm
  have hSy'_comp : ∀ i, ∃ s_y : 𝒴 → ℝ, Measurable s_y ∧ (fun ω ↦ S_y' ω i) = s_y ∘ Y := fun i ↦
    let ⟨f, hf, hfeq⟩ := StronglyMeasurable.exists_eq_measurable_comp
      (stronglyMeasurable_condMeanScore P₀ mY S_c i); ⟨f, hf.measurable, hfeq⟩
  choose s_y hs_y hSy'_eq using hSy'_comp
  have hSy'_L2 : ∀ i, MemLp (fun ω ↦ S_y' ω i) 2 P₀ := fun i ↦ memLp_condMeanScore (hSc_L2 i)
  have hcross : ∀ i j, cov[fun ω ↦ Tpc ω i, fun ω ↦ T3 ω j; P₀] = 0 := fun i j ↦ by
    have hce := variabilityBlockTheta_cross_eq hY hZ hM hMAR hr_meas hr_pos hr_lt_one hM_cond
      hh'_meas hη_meas hr_eq hs_c hSc_eq hSc_L2 (s_y := fun y k ↦ s_y k y) hs_y
      (fun ω k ↦ congr_fun (hSy'_eq k) ω) hSy'_L2 hη_d hη_dot_eq hT3_L2 i j
    have hpc_ae : (fun ω ↦ Tpc ω i) =ᵐ[P₀] fun ω ↦
        (1 - mInd (M ω)) * S_c ω i + mInd (M ω) * S_y' ω i :=
      (hSy_ae i).mono fun ω hω ↦ by simp [Tpc, hω]
    have hcov_eq : cov[fun ω ↦ Tpc ω i, fun ω ↦ T3 ω j; P₀] = cov[fun ω ↦
        (1 - mInd (M ω)) * S_c ω i + mInd (M ω) * S_y' ω i, fun ω ↦ T3 ω j; P₀] := by
      simp only [covariance]; rw [integral_congr_ae hpc_ae]
      exact integral_congr_ae (hpc_ae.mono fun ω hω ↦ by
        have hω' : Tpc ω i = (1 - mInd (M ω)) * S_c ω i + mInd (M ω) * S_y' ω i := hω
        dsimp only; rw [hω'])
    rw [hcov_eq, hce]; simp [S_y']
  refine ⟨hcross, ?_⟩
  ext i j; simp only [Matrix.add_apply, variabilityMatrix_apply, covMatrix_apply,
    estScoreTheta_apply, obsScore_def]
  have hTpc_L2 : ∀ k, MemLp (fun ω ↦ Tpc ω k) 2 P₀ := fun k ↦
    (memLp_mInd_branch_mul hM (hSc_L2 k) false).add
      (memLp_mInd_branch_mul hM ((hSy'_L2 k).ae_eq (hSy_ae k).symm) true)
  change cov[(fun ω ↦ Tpc ω i) + fun ω ↦ T3 ω i, (fun ω ↦ Tpc ω j) + fun ω ↦ T3 ω j; P₀] = _
  rw [covariance_add_left (hTpc_L2 i) (hT3_L2 i) ((hTpc_L2 j).add (hT3_L2 j)),
    covariance_add_right (hTpc_L2 i) (hTpc_L2 j) (hT3_L2 j),
    covariance_add_right (hT3_L2 i) (hTpc_L2 j) (hT3_L2 j), hcross i j,
    show cov[fun ω ↦ T3 ω i, fun ω ↦ Tpc ω j; P₀] = 0 from by
      rw [covariance_comm]; exact hcross j i, add_zero, zero_add]

end MechDecomposition

section SensitivityBlockDecompositions

private lemma integrable_and_integral_mInd_mul [MeasurableSpace 𝒴] {P₀ : Measure[mΩ] Ω}
    [IsFiniteMeasure P₀] {Y : Ω → 𝒴} (hY : Measurable Y) {M : Ω → Bool} (hM : Measurable M)
    {r₀ u : 𝒴 → ℝ}
    (hM_cond : P₀[fun ω ↦ mInd (M ω) | MeasurableSpace.comap Y inferInstance] =ᵐ[P₀]
      fun ω ↦ r₀ (Y ω))
    (hu : Measurable u) (hint : Integrable (fun ω ↦ mInd (M ω) * u (Y ω)) P₀) :
    Integrable (fun ω ↦ r₀ (Y ω) * u (Y ω)) P₀ ∧
      ∫ ω, mInd (M ω) * u (Y ω) ∂P₀ = ∫ ω, r₀ (Y ω) * u (Y ω) ∂P₀ := by
  have hmY : MeasurableSpace.comap Y inferInstance ≤ mΩ := Measurable.comap_le hY
  have hpull : P₀[(fun ω ↦ mInd (M ω)) * fun ω ↦ u (Y ω) |
      MeasurableSpace.comap Y inferInstance] =ᵐ[P₀] fun ω ↦ r₀ (Y ω) * u (Y ω) := by
    filter_upwards [condExp_mul_of_stronglyMeasurable_right
      ((hu.comp (comap_measurable Y)).stronglyMeasurable) hint (integrable_mInd hM), hM_cond] with
      ω h1 h2
    dsimp only [Function.comp_def] at h1
    change P₀[(fun ω' ↦ mInd (M ω')) * fun ω' ↦ u (Y ω') |
        MeasurableSpace.comap Y inferInstance] ω = r₀ (Y ω) * u (Y ω)
    rw [h1]; simp only [Pi.mul_apply]; exact congrArg (· * u (Y ω)) h2
  refine ⟨integrable_condExp.congr hpull, ?_⟩
  rw [← integral_condExp hmY (f := fun ω ↦ mInd (M ω) * u (Y ω)),
    show (fun ω ↦ mInd (M ω) * u (Y ω)) = (fun ω ↦ mInd (M ω)) * fun ω ↦ u (Y ω) from rfl,
    integral_congr_ae hpull]

/-- **Partial-labeling sensitivity decomposition under working misspecification**: via the working
Louis second-derivative identity (`fderiv_marginalScore_eq_add_workingCondVarMatrix`) and the
conditional-expectation pull-out `condExp_mul_of_stronglyMeasurable_right`,
`sensitivityBlockThetaPC` separates into the expectation of the observed/working-posterior
Hessian minus `misspecIMissWeighted P₀ r₀ Y p θ₀ s_c`. -/
theorem sensitivityBlockThetaPC_eq_sub_misspecIMissWeighted
    {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [MeasurableSpace 𝒴]
    {P₀ : Measure[mΩ] Ω} [IsFiniteMeasure P₀] {p : Θ → 𝒴 → Fin g → ℝ} {θ₀ : Θ}
    {Y : Ω → 𝒴} {Z : Ω → Fin g} {M : Ω → Bool} {r₀ : 𝒴 → ℝ} (e : ι₁ → Θ)
    (hY : Measurable Y) (hM : Measurable M)
    (hM_cond : P₀[fun ω ↦ mInd (M ω) | MeasurableSpace.comap Y inferInstance] =ᵐ[P₀]
      fun ω ↦ r₀ (Y ω))
    (hp_pos : ∀ᵐ ω ∂P₀, ∀ z : Fin g, 0 < p θ₀ (Y ω) z)
    (hp_diff : ∀ᵐ ω ∂P₀, ∀ᶠ t in 𝓝 θ₀, ∀ z : Fin g, DifferentiableAt ℝ (fun s ↦ p s (Y ω) z) t)
    (hSc_diff : ∀ᵐ ω ∂P₀, ∀ z : Fin g, ∀ i : ι₁,
      DifferentiableAt ℝ (fun t ↦ fderiv ℝ (fun s ↦ Real.log (p s (Y ω) z)) t (e i)) θ₀)
    (hp_meas : ∀ z : Fin g, Measurable (fun y ↦ p θ₀ y z))
    (hsc_meas : ∀ z : Fin g, ∀ i : ι₁,
      Measurable (fun y ↦ fderiv ℝ (fun s ↦ Real.log (p s y z)) θ₀ (e i)))
    (hdSc_meas : ∀ z : Fin g, ∀ i j : ι₁,
      Measurable (fun y ↦ fderiv ℝ (fun t ↦ fderiv ℝ (fun s ↦ Real.log (p s y z)) t (e i))
        θ₀ (e j)))
    (hint_obs : ∀ i j : ι₁, Integrable (fun ω ↦ (1 - mInd (M ω)) *
      fderiv ℝ (fun t ↦ fderiv ℝ (fun s ↦ Real.log (p s (Y ω) (Z ω))) t (e i)) θ₀ (e j)) P₀)
    (hint_post : ∀ i j : ι₁, Integrable (fun ω ↦ mInd (M ω) * ∑ z : Fin g,
      posteriorProb p θ₀ (Y ω) z *
        fderiv ℝ (fun t ↦ fderiv ℝ (fun s ↦ Real.log (p s (Y ω) z)) t (e i)) θ₀ (e j)) P₀)
    (hint_var : ∀ i j : ι₁, Integrable (fun ω ↦ mInd (M ω) * workingCondVarMatrix p θ₀
      (fun y z k ↦ fderiv ℝ (fun s ↦ Real.log (p s y z)) θ₀ (e k)) (Y ω) i j) P₀) :
    sensitivityBlockThetaPC P₀
        (fun ω t i ↦ fderiv ℝ (fun s ↦ Real.log (p s (Y ω) (Z ω))) t (e i))
        (fun ω t i ↦ fderiv ℝ (fun s ↦ Real.log (marginalDensity p s (Y ω))) t (e i)) M θ₀ e =
      (Matrix.of fun i j ↦ -∫ ω, ((1 - mInd (M ω)) *
        fderiv ℝ (fun t ↦ fderiv ℝ (fun s ↦ Real.log (p s (Y ω) (Z ω))) t (e i)) θ₀ (e j) +
        r₀ (Y ω) * ∑ z : Fin g, posteriorProb p θ₀ (Y ω) z *
          fderiv ℝ (fun t ↦ fderiv ℝ (fun s ↦ Real.log (p s (Y ω) z)) t (e i)) θ₀ (e j)) ∂P₀) -
      misspecIMissWeighted P₀ r₀ Y p θ₀
        (fun y z k ↦ fderiv ℝ (fun s ↦ Real.log (p s y z)) θ₀ (e k)) := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.of_apply, sensitivityBlockThetaPC_apply,
    misspecIMissWeighted_apply]
  let S_c : Ω → Θ → ι₁ → ℝ :=
    fun ω t k ↦ fderiv ℝ (fun s ↦ Real.log (p s (Y ω) (Z ω))) t (e k)
  let S_y : Ω → Θ → ι₁ → ℝ :=
    fun ω t k ↦ fderiv ℝ (fun s ↦ Real.log (marginalDensity p s (Y ω))) t (e k)
  let u_post : 𝒴 → ℝ := fun y ↦ ∑ z : Fin g, posteriorProb p θ₀ y z *
    fderiv ℝ (fun t ↦ fderiv ℝ (fun s ↦ Real.log (p s y z)) t (e i)) θ₀ (e j)
  let u_var : 𝒴 → ℝ := fun y ↦ workingCondVarMatrix p θ₀
    (fun y' z k ↦ fderiv ℝ (fun s ↦ Real.log (p s y' z)) θ₀ (e k)) y i j
  have hu_post : Measurable u_post := Finset.measurable_sum Finset.univ fun z _ ↦
    (measurable_posteriorProb hp_meas z).mul (hdSc_meas z i j)
  have hu_var : Measurable u_var := measurable_workingCondVarMatrix hp_meas hsc_meas i j
  obtain ⟨hint_r0_post, hm_post⟩ :=
    integrable_and_integral_mInd_mul hY hM hM_cond hu_post (hint_post i j)
  obtain ⟨_, hm_var⟩ :=
    integrable_and_integral_mInd_mul hY hM hM_cond hu_var (hint_var i j)
  have hae : (fun ω ↦ fderiv ℝ (fun t ↦ (1 - mInd (M ω)) * S_c ω t i +
        mInd (M ω) * S_y ω t i) θ₀ (e j)) =ᵐ[P₀]
      fun ω ↦ ((1 - mInd (M ω)) * fderiv ℝ (fun t ↦ S_c ω t i) θ₀ (e j) +
        mInd (M ω) * u_post (Y ω)) + mInd (M ω) * u_var (Y ω) := by
    filter_upwards [hp_pos, hp_diff, hSc_diff] with ω hpos hpd hscd
    have hdc : DifferentiableAt ℝ (fun t ↦ S_c ω t i) θ₀ := hscd (Z ω) i
    have hdy : DifferentiableAt ℝ (fun t ↦ S_y ω t i) θ₀ :=
      differentiableAt_marginalScore hpos hpd fun z ↦ hscd z i
    have hadd : fderiv ℝ (fun t ↦ (1 - mInd (M ω)) * S_c ω t i +
        mInd (M ω) * S_y ω t i) θ₀ (e j) =
        (1 - mInd (M ω)) * fderiv ℝ (fun t ↦ S_c ω t i) θ₀ (e j) +
          mInd (M ω) * fderiv ℝ (fun t ↦ S_y ω t i) θ₀ (e j) := by
      have hfd := (hdc.hasFDerivAt.const_mul (1 - mInd (M ω))).add
        (hdy.hasFDerivAt.const_mul (mInd (M ω)))
      change fderiv ℝ ((fun t ↦ (1 - mInd (M ω)) * S_c ω t i) +
        fun t ↦ mInd (M ω) * S_y ω t i) θ₀ (e j) = _
      rw [hfd.fderiv]; simp [smul_eq_mul]
    have hlouis := congrFun (congrFun
      (fderiv_marginalScore_eq_add_workingCondVarMatrix e hpos hpd hscd) i) j
    simp only [Matrix.add_apply, Matrix.of_apply] at hlouis
    rw [hadd, show fderiv ℝ (fun t ↦ S_y ω t i) θ₀ (e j) = u_post (Y ω) + u_var (Y ω) from hlouis]
    ring
  have hadd1 := integral_add (hint_obs i j) (hint_post i j)
  have hadd2 := integral_add ((hint_obs i j).add (hint_post i j)) (hint_var i j)
  have hadd3 := integral_add (hint_obs i j) hint_r0_post
  dsimp only [Pi.add_apply] at hadd1 hadd2 hadd3
  rw [integral_congr_ae hae]
  change -(∫ ω, ((1 - mInd (M ω)) * fderiv ℝ (fun t ↦ S_c ω t i) θ₀ (e j) +
      mInd (M ω) * u_post (Y ω)) + mInd (M ω) * u_var (Y ω) ∂P₀) =
    -(∫ ω, (1 - mInd (M ω)) * fderiv ℝ (fun t ↦ S_c ω t i) θ₀ (e j) + r₀ (Y ω) * u_post (Y ω) ∂P₀) -
      ∫ ω, r₀ (Y ω) * u_var (Y ω) ∂P₀
  rw [hadd2, hadd1, hadd3, hm_post, hm_var]; ring

private lemma condExp_comp_eq_sum_posteriorProb {Θ : Type*} [MeasurableSpace 𝒴]
    {P₀ : Measure[mΩ] Ω} [IsFiniteMeasure P₀] {Y : Ω → 𝒴} (hY : Measurable Y)
    {Z : Ω → Fin g} (hZ : Measurable Z) {p : Θ → 𝒴 → Fin g → ℝ} {θ₀ : Θ}
    (hZ_cond : ∀ z : Fin g, P₀[(Z ⁻¹' {z}).indicator (fun _ ↦ (1 : ℝ)) |
      MeasurableSpace.comap Y inferInstance] =ᵐ[P₀] fun ω ↦ posteriorProb p θ₀ (Y ω) z)
    {v : 𝒴 → Fin g → ℝ} (hv : ∀ z : Fin g, Measurable (fun y ↦ v y z))
    (hV_int : Integrable (fun ω ↦ v (Y ω) (Z ω)) P₀) :
    Integrable (fun ω ↦ ∑ z : Fin g, posteriorProb p θ₀ (Y ω) z * v (Y ω) z) P₀ ∧
      P₀[fun ω ↦ v (Y ω) (Z ω) | MeasurableSpace.comap Y inferInstance] =ᵐ[P₀]
        fun ω ↦ ∑ z : Fin g, posteriorProb p θ₀ (Y ω) z * v (Y ω) z := by
  let indZ (z : Fin g) : Ω → ℝ := (Z ⁻¹' {z}).indicator (fun _ ↦ (1 : ℝ))
  have hint_z (z : Fin g) := integrable_mul_indZ_comp hY hZ (w := fun _ ↦ (1 : ℝ)) measurable_const
    (fun _ ↦ by norm_num) hv hV_int z
  have hterm (z : Fin g) : P₀[fun ω ↦ indZ z ω * v (Y ω) (Z ω) |
      MeasurableSpace.comap Y inferInstance] =ᵐ[P₀]
      fun ω ↦ posteriorProb p θ₀ (Y ω) z * v (Y ω) z := by
    filter_upwards [condExp_mul_indZ_comp hY hZ (w := fun _ ↦ (1 : ℝ)) measurable_const
      (fun _ ↦ by norm_num) hv hV_int z, hZ_cond z] with ω h1 h2
    have h1' : P₀[fun ω' ↦ indZ z ω' * v (Y ω') (Z ω') |
        MeasurableSpace.comap Y inferInstance] ω =
        v (Y ω) z * P₀[indZ z | MeasurableSpace.comap Y inferInstance] ω := by
      simpa only [one_mul] using h1
    rw [h1', h2, mul_comm]
  have hsum : P₀[fun ω ↦ v (Y ω) (Z ω) | MeasurableSpace.comap Y inferInstance] =ᵐ[P₀]
      fun ω ↦ ∑ z : Fin g, posteriorProb p θ₀ (Y ω) z * v (Y ω) z := by
    rw [show (fun ω ↦ v (Y ω) (Z ω)) = ∑ z : Fin g, fun ω ↦ (1 : ℝ) * indZ z ω * v (Y ω) (Z ω)
      from by ext ω; simp only [one_mul, Finset.sum_apply, indZ]
              rw [Finset.sum_eq_single (Z ω)] <;> simp +contextual [eq_comm]]
    filter_upwards [condExp_finsetSum (s := Finset.univ) (fun z _ ↦ hint_z z)
      (MeasurableSpace.comap Y inferInstance), ae_all_iff.2 hterm] with ω hce ht
    simpa only [Finset.sum_apply, one_mul, ht, indZ] using hce
  exact ⟨integrable_condExp.congr hsum, hsum⟩

/-- Under MAR (`M ⟂ᵢ[Y; P₀] Z`) and conditional label specification
(`P₀[Z = z | Y] =ᵐ posteriorProb p θ₀ Y z`), `sensitivityBlockThetaPC` collapses to
`sensitivityMatrix P₀ S_c θ₀ e - misspecIMissWeighted P₀ r₀ Y p θ₀ s_c`. -/
theorem sensitivityBlockThetaPC_eq_sensitivityMatrix_sub_misspecIMissWeighted
    {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [StandardBorelSpace Ω]
    [MeasurableSpace 𝒴] {P₀ : Measure[mΩ] Ω} [IsProbabilityMeasure P₀]
    {p : Θ → 𝒴 → Fin g → ℝ} {θ₀ : Θ} {Y : Ω → 𝒴} {Z : Ω → Fin g} {M : Ω → Bool}
    {r₀ : 𝒴 → ℝ} (e : ι₁ → Θ) (hY : Measurable Y) (hZ : Measurable Z) (hM : Measurable M)
    (hMAR : M ⟂ᵢ[Y, hY; P₀] Z)
    (hM_cond : P₀[fun ω ↦ mInd (M ω) | MeasurableSpace.comap Y inferInstance] =ᵐ[P₀]
      fun ω ↦ r₀ (Y ω))
    (hZ_cond : ∀ z : Fin g, P₀[(Z ⁻¹' {z}).indicator (fun _ ↦ (1 : ℝ)) |
      MeasurableSpace.comap Y inferInstance] =ᵐ[P₀] fun ω ↦ posteriorProb p θ₀ (Y ω) z)
    (hp_pos : ∀ᵐ ω ∂P₀, ∀ z : Fin g, 0 < p θ₀ (Y ω) z)
    (hp_diff : ∀ᵐ ω ∂P₀, ∀ᶠ t in 𝓝 θ₀, ∀ z : Fin g, DifferentiableAt ℝ (fun s ↦ p s (Y ω) z) t)
    (hSc_diff : ∀ᵐ ω ∂P₀, ∀ z : Fin g, ∀ i : ι₁,
      DifferentiableAt ℝ (fun t ↦ fderiv ℝ (fun s ↦ Real.log (p s (Y ω) z)) t (e i)) θ₀)
    (hp_meas : ∀ z : Fin g, Measurable (fun y ↦ p θ₀ y z))
    (hsc_meas : ∀ z : Fin g, ∀ i : ι₁,
      Measurable (fun y ↦ fderiv ℝ (fun s ↦ Real.log (p s y z)) θ₀ (e i)))
    (hdSc_meas : ∀ z : Fin g, ∀ i j : ι₁,
      Measurable (fun y ↦ fderiv ℝ (fun t ↦ fderiv ℝ (fun s ↦ Real.log (p s y z)) t (e i))
        θ₀ (e j)))
    (hint_c : ∀ i j : ι₁, Integrable (fun ω ↦
      fderiv ℝ (fun t ↦ fderiv ℝ (fun s ↦ Real.log (p s (Y ω) (Z ω))) t (e i)) θ₀ (e j)) P₀)
    (hint_var : ∀ i j : ι₁, Integrable (fun ω ↦ mInd (M ω) * workingCondVarMatrix p θ₀
      (fun y z k ↦ fderiv ℝ (fun s ↦ Real.log (p s y z)) θ₀ (e k)) (Y ω) i j) P₀) :
    sensitivityBlockThetaPC P₀
        (fun ω t i ↦ fderiv ℝ (fun s ↦ Real.log (p s (Y ω) (Z ω))) t (e i))
        (fun ω t i ↦ fderiv ℝ (fun s ↦ Real.log (marginalDensity p s (Y ω))) t (e i)) M θ₀ e =
      sensitivityMatrix P₀
          (fun ω t i ↦ fderiv ℝ (fun s ↦ Real.log (p s (Y ω) (Z ω))) t (e i)) θ₀ e -
        misspecIMissWeighted P₀ r₀ Y p θ₀
          (fun y z k ↦ fderiv ℝ (fun s ↦ Real.log (p s y z)) θ₀ (e k)) := by
  have hmY : MeasurableSpace.comap Y inferInstance ≤ mΩ := Measurable.comap_le hY
  have hint_obs (i j : ι₁) : Integrable (fun ω ↦ (1 - mInd (M ω)) *
      fderiv ℝ (fun t ↦ fderiv ℝ (fun s ↦ Real.log (p s (Y ω) (Z ω))) t (e i)) θ₀ (e j)) P₀ :=
    (hint_c i j).norm.mono' (((measurable_const.sub ((measurable_of_countable mInd).comp
      hM)).aestronglyMeasurable).mul (hint_c i j).aestronglyMeasurable) (ae_of_all P₀ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (abs_nonneg _) (by cases M ω <;> simp [mInd_def]))
  have hsum (i j : ι₁) := condExp_comp_eq_sum_posteriorProb hY hZ hZ_cond
    (v := fun y z ↦ fderiv ℝ (fun t ↦ fderiv ℝ (fun s ↦ Real.log (p s y z)) t (e i)) θ₀ (e j))
    (fun z ↦ hdSc_meas z i j) (hint_c i j)
  have hint_post (i j : ι₁) : Integrable (fun ω ↦ mInd (M ω) * ∑ z : Fin g,
      posteriorProb p θ₀ (Y ω) z *
        fderiv ℝ (fun t ↦ fderiv ℝ (fun s ↦ Real.log (p s (Y ω) z)) t (e i)) θ₀ (e j)) P₀ :=
    (hsum i j).1.norm.mono' ((((measurable_of_countable mInd).comp hM).mul (Finset.measurable_sum
      Finset.univ fun z _ ↦ ((measurable_posteriorProb hp_meas z).mul
        (hdSc_meas z i j)).comp hY)).aestronglyMeasurable) (ae_of_all P₀ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (abs_nonneg _) (by cases M ω <;> simp [mInd_def]))
  rw [sensitivityBlockThetaPC_eq_sub_misspecIMissWeighted e hY hM hM_cond hp_pos hp_diff hSc_diff
    hp_meas hsc_meas hdSc_meas hint_obs hint_post hint_var]
  congr 1; ext i j
  simp only [Matrix.of_apply, sensitivityMatrix_apply, neg_inj]
  let dSc : 𝒴 → Fin g → ℝ := fun y z ↦
    fderiv ℝ (fun t ↦ fderiv ℝ (fun s ↦ Real.log (p s y z)) t (e i)) θ₀ (e j)
  let u_post : 𝒴 → ℝ := fun y ↦ ∑ z : Fin g, posteriorProb p θ₀ y z * dSc y z
  have hfalse : P₀[fun ω ↦ (1 - mInd (M ω)) * dSc (Y ω) (Z ω) |
      MeasurableSpace.comap Y inferInstance] =ᵐ[P₀] fun ω ↦ (1 - r₀ (Y ω)) * u_post (Y ω) := by
    rw [show (fun ω ↦ (1 - mInd (M ω)) * dSc (Y ω) (Z ω)) = fun ω ↦ (M ⁻¹' {false}).indicator
      (fun _ ↦ (1 : ℝ)) ω * dSc (Y ω) (Z ω) from by ext ω; cases hMω : M ω <;> simp [mInd_def, hMω]]
    filter_upwards [condExp_false_ind_mul_comp hY hZ hM hMAR (fun z ↦ hdSc_meas z i j)
      (hint_c i j), (condExp_bool_ind_ae hY hM hM_cond).1, (hsum i j).2] with ω h1 h2 h3
    rw [h1, h2, h3]
  have hint_false_r0 : Integrable (fun ω ↦ (1 - r₀ (Y ω)) * u_post (Y ω)) P₀ :=
    integrable_condExp.congr hfalse
  have hu_post : Measurable u_post := Finset.measurable_sum Finset.univ fun z _ ↦
    (measurable_posteriorProb hp_meas z).mul (hdSc_meas z i j)
  obtain ⟨hint_r0_post, _⟩ :=
    integrable_and_integral_mInd_mul hY hM hM_cond hu_post (hint_post i j)
  rw [integral_add (hint_obs i j) hint_r0_post,
    ← integral_condExp hmY (f := fun ω ↦ (1 - mInd (M ω)) * dSc (Y ω) (Z ω)),
    integral_congr_ae hfalse, ← integral_add hint_false_r0 hint_r0_post,
    show ∫ ω, ((1 - r₀ (Y ω)) * u_post (Y ω) + r₀ (Y ω) * u_post (Y ω)) ∂P₀ =
      ∫ ω, u_post (Y ω) ∂P₀ from integral_congr_ae (ae_of_all P₀ fun ω ↦ by ring),
    ← integral_congr_ae (hsum i j).2, integral_condExp hmY]

/-- Exact mechanism sensitivity decomposition for the logistic link `Real.sigmoid`:
`A_{θθ}^{\mathrm{mech}}` equals `misspecIMech` minus the second-derivative residual matrix
`E₀[(M - sigmoid(η(Y; θ₀))) ∇_θ² η(Y; θ₀)]`. -/
theorem sensitivityBlockThetaMech_sigmoid_eq
    {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {P₀ : Measure[mΩ] Ω} {Y : Ω → 𝒴} {M : Ω → Bool} (η : 𝒴 → Θ → ℝ)
    (θ₀ : Θ) (e : ι₁ → Θ)
    (hη_diff : ∀ᵐ ω ∂P₀, DifferentiableAt ℝ (fun t ↦ η (Y ω) t) θ₀)
    (hη_dot_diff : ∀ᵐ ω ∂P₀, ∀ i : ι₁,
      DifferentiableAt ℝ (fun t ↦ fderiv ℝ (fun s ↦ η (Y ω) s) t (e i)) θ₀)
    (hint_curv : ∀ i j : ι₁, Integrable (fun ω ↦ mechWeight Real.sigmoid
      (fun u ↦ Real.sigmoid u * (1 - Real.sigmoid u)) (η (Y ω) θ₀) *
        fderiv ℝ (fun s ↦ η (Y ω) s) θ₀ (e i) * fderiv ℝ (fun s ↦ η (Y ω) s) θ₀ (e j)) P₀)
    (hint_res : ∀ i j : ι₁, Integrable (fun ω ↦ (mInd (M ω) - Real.sigmoid (η (Y ω) θ₀)) *
      fderiv ℝ (fun t ↦ fderiv ℝ (fun s ↦ η (Y ω) s) t (e i)) θ₀ (e j)) P₀) :
    sensitivityBlockThetaMech P₀
        (fun ω t ↦ mechResidual Real.sigmoid (fun u ↦ Real.sigmoid u * (1 - Real.sigmoid u))
          (η (Y ω) t) (M ω))
        (fun ω t i ↦ fderiv ℝ (fun s ↦ η (Y ω) s) t (e i)) θ₀ e =
      misspecIMech P₀
        (fun ω ↦ mechWeight Real.sigmoid (fun u ↦ Real.sigmoid u * (1 - Real.sigmoid u))
          (η (Y ω) θ₀))
        (fun ω i ↦ fderiv ℝ (fun s ↦ η (Y ω) s) θ₀ (e i)) -
      Matrix.of fun i j ↦ ∫ ω, (mInd (M ω) - Real.sigmoid (η (Y ω) θ₀)) *
        fderiv ℝ (fun t ↦ fderiv ℝ (fun s ↦ η (Y ω) s) t (e i)) θ₀ (e j) ∂P₀ := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.of_apply, sensitivityBlockThetaMech_apply, misspecIMech_apply]
  have hae : (fun ω ↦ fderiv ℝ (fun t ↦ mechResidual Real.sigmoid
        (fun u ↦ Real.sigmoid u * (1 - Real.sigmoid u)) (η (Y ω) t) (M ω) *
          fderiv ℝ (fun s ↦ η (Y ω) s) t (e i)) θ₀ (e j)) =ᵐ[P₀]
      fun ω ↦ -(mechWeight Real.sigmoid (fun u ↦ Real.sigmoid u * (1 - Real.sigmoid u))
        (η (Y ω) θ₀) * fderiv ℝ (fun s ↦ η (Y ω) s) θ₀ (e i) *
          fderiv ℝ (fun s ↦ η (Y ω) s) θ₀ (e j)) +
        (mInd (M ω) - Real.sigmoid (η (Y ω) θ₀)) *
          fderiv ℝ (fun t ↦ fderiv ℝ (fun s ↦ η (Y ω) s) t (e i)) θ₀ (e j) := by
    filter_upwards [hη_diff, hη_dot_diff] with ω hηd hdd
    have hq_fun : (fun t ↦ mechResidual Real.sigmoid
        (fun u ↦ Real.sigmoid u * (1 - Real.sigmoid u)) (η (Y ω) t) (M ω)) =
        fun t ↦ mInd (M ω) - Real.sigmoid (η (Y ω) t) := by
      ext t; exact mechResidual_sigmoid (η (Y ω) t) (M ω)
    have hq_diff : HasFDerivAt (fun t ↦ mechResidual Real.sigmoid
        (fun u ↦ Real.sigmoid u * (1 - Real.sigmoid u)) (η (Y ω) t) (M ω))
        (-(Real.sigmoid (η (Y ω) θ₀) * (1 - Real.sigmoid (η (Y ω) θ₀))) •
          fderiv ℝ (fun t ↦ η (Y ω) t) θ₀) θ₀ := by
      rw [hq_fun]
      have hs := (Real.hasDerivAt_sigmoid (η (Y ω) θ₀)).comp_hasFDerivAt θ₀ hηd.hasFDerivAt
      simpa using (hasFDerivAt_const (mInd (M ω)) θ₀).fun_sub hs
    rw [(hq_diff.fun_mul (hdd i).hasFDerivAt).fderiv]
    simp only [mechResidual_sigmoid, mechWeight_sigmoid, add_apply, smul_apply, smul_eq_mul]; ring
  have h1 := integral_add (hint_curv i j).neg (hint_res i j)
  have h2 := integral_neg (μ := P₀) (fun ω ↦ mechWeight Real.sigmoid
    (fun u ↦ Real.sigmoid u * (1 - Real.sigmoid u)) (η (Y ω) θ₀) *
      fderiv ℝ (fun s ↦ η (Y ω) s) θ₀ (e i) * fderiv ℝ (fun s ↦ η (Y ω) s) θ₀ (e j))
  dsimp only [Pi.add_apply, Pi.neg_apply] at h1 h2
  rw [integral_congr_ae hae, h1, h2]; ring

/-- When the logistic missingness mechanism is correctly specified
(`P₀[mInd ∘ M | mY] =ᵐ Real.sigmoid (η(Y; θ₀))`), the second-derivative residual vanishes and
`A_{θθ}^{\mathrm{mech}} = \widetilde{\mathcal I}_{\mathrm{mech}}`. -/
theorem sensitivityBlockThetaMech_sigmoid_of_mech_specified
    {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [MeasurableSpace 𝒴]
    {P₀ : Measure[mΩ] Ω} [IsFiniteMeasure P₀] {Y : Ω → 𝒴} {M : Ω → Bool}
    (η : 𝒴 → Θ → ℝ) (θ₀ : Θ) (e : ι₁ → Θ)
    (hY : Measurable Y) (hM : Measurable M)
    (hη_meas : Measurable (fun y ↦ η y θ₀))
    (hH_meas : ∀ i j : ι₁,
      Measurable (fun y ↦ fderiv ℝ (fun t ↦ fderiv ℝ (fun s ↦ η y s) t (e i)) θ₀ (e j)))
    (hM_cond : P₀[fun ω ↦ mInd (M ω) | MeasurableSpace.comap Y inferInstance] =ᵐ[P₀]
      fun ω ↦ Real.sigmoid (η (Y ω) θ₀))
    (hη_diff : ∀ᵐ ω ∂P₀, DifferentiableAt ℝ (fun t ↦ η (Y ω) t) θ₀)
    (hη_dot_diff : ∀ᵐ ω ∂P₀, ∀ i : ι₁,
      DifferentiableAt ℝ (fun t ↦ fderiv ℝ (fun s ↦ η (Y ω) s) t (e i)) θ₀)
    (hint_curv : ∀ i j : ι₁, Integrable (fun ω ↦ mechWeight Real.sigmoid
      (fun u ↦ Real.sigmoid u * (1 - Real.sigmoid u)) (η (Y ω) θ₀) *
        fderiv ℝ (fun s ↦ η (Y ω) s) θ₀ (e i) * fderiv ℝ (fun s ↦ η (Y ω) s) θ₀ (e j)) P₀)
    (hint_res : ∀ i j : ι₁, Integrable (fun ω ↦ (mInd (M ω) - Real.sigmoid (η (Y ω) θ₀)) *
      fderiv ℝ (fun t ↦ fderiv ℝ (fun s ↦ η (Y ω) s) t (e i)) θ₀ (e j)) P₀) :
    sensitivityBlockThetaMech P₀
        (fun ω t ↦ mechResidual Real.sigmoid (fun u ↦ Real.sigmoid u * (1 - Real.sigmoid u))
          (η (Y ω) t) (M ω))
        (fun ω t i ↦ fderiv ℝ (fun s ↦ η (Y ω) s) t (e i)) θ₀ e =
      misspecIMech P₀
        (fun ω ↦ mechWeight Real.sigmoid (fun u ↦ Real.sigmoid u * (1 - Real.sigmoid u))
          (η (Y ω) θ₀))
        (fun ω i ↦ fderiv ℝ (fun s ↦ η (Y ω) s) θ₀ (e i)) := by
  rw [sensitivityBlockThetaMech_sigmoid_eq η θ₀ e hη_diff hη_dot_diff hint_curv hint_res]
  have hmY : MeasurableSpace.comap Y inferInstance ≤ mΩ := Measurable.comap_le hY
  have hsig_meas : Measurable (fun y ↦ Real.sigmoid (η y θ₀)) :=
    continuous_sigmoid.measurable.comp hη_meas
  have hs_int : Integrable (fun ω ↦ Real.sigmoid (η (Y ω) θ₀)) P₀ := Integrable.of_bound
    (hsig_meas.comp hY).aestronglyMeasurable 1 (ae_of_all P₀ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.sigmoid_pos _)]; exact (Real.sigmoid_lt_one _).le)
  have hq_int : Integrable (fun ω ↦ mInd (M ω) - Real.sigmoid (η (Y ω) θ₀)) P₀ :=
    (integrable_mInd hM).sub hs_int
  have hce_zero : P₀[fun ω ↦ mInd (M ω) - Real.sigmoid (η (Y ω) θ₀) |
      MeasurableSpace.comap Y inferInstance] =ᵐ[P₀] 0 := by
    have hsig_ce := condExp_of_stronglyMeasurable hmY
      ((hsig_meas.comp (comap_measurable Y)).stronglyMeasurable) hs_int
    dsimp only [Function.comp_def] at hsig_ce
    filter_upwards [condExp_sub (integrable_mInd hM) hs_int (MeasurableSpace.comap Y inferInstance),
      hM_cond] with ω hsub hMω
    change P₀[(fun ω' ↦ mInd (M ω')) - fun ω' ↦ Real.sigmoid (η (Y ω') θ₀) |
        MeasurableSpace.comap Y inferInstance] ω = 0
    rw [show P₀[(fun ω' ↦ mInd (M ω')) - fun ω' ↦ Real.sigmoid (η (Y ω') θ₀) |
        MeasurableSpace.comap Y inferInstance] ω =
        P₀[fun ω' ↦ mInd (M ω') | MeasurableSpace.comap Y inferInstance] ω -
          P₀[fun ω' ↦ Real.sigmoid (η (Y ω') θ₀) | MeasurableSpace.comap Y inferInstance] ω from
      hsub, hMω, hsig_ce]; ring
  suffices hzero : (Matrix.of fun i j ↦ ∫ ω, (mInd (M ω) - Real.sigmoid (η (Y ω) θ₀)) *
      fderiv ℝ (fun t ↦ fderiv ℝ (fun s ↦ η (Y ω) s) t (e i)) θ₀ (e j) ∂P₀) = 0 by
    rw [hzero, sub_zero]
  ext i j; simp only [Matrix.of_apply, Matrix.zero_apply]
  have hpull : P₀[(fun ω ↦ mInd (M ω) - Real.sigmoid (η (Y ω) θ₀)) *
      fun ω ↦ fderiv ℝ (fun t ↦ fderiv ℝ (fun s ↦ η (Y ω) s) t (e i)) θ₀ (e j) |
        MeasurableSpace.comap Y inferInstance] =ᵐ[P₀] 0 := by
    have hsm : StronglyMeasurable[MeasurableSpace.comap Y inferInstance]
        (fun ω ↦ fderiv ℝ (fun t ↦ fderiv ℝ (fun s ↦ η (Y ω) s) t (e i)) θ₀ (e j)) :=
      ((hH_meas i j).comp (comap_measurable Y)).stronglyMeasurable
    filter_upwards [condExp_mul_of_stronglyMeasurable_right hsm (hint_res i j) hq_int,
      hce_zero] with ω h1 h2
    change P₀[(fun ω' ↦ mInd (M ω') - Real.sigmoid (η (Y ω') θ₀)) *
        fun ω' ↦ fderiv ℝ (fun t ↦ fderiv ℝ (fun s ↦ η (Y ω') s) t (e i)) θ₀ (e j) |
          MeasurableSpace.comap Y inferInstance] ω = 0
    rw [h1]; simp only [Pi.mul_apply]; exact mul_eq_zero_of_left h2 _
  rw [← integral_condExp hmY (f := fun ω ↦ (mInd (M ω) - Real.sigmoid (η (Y ω) θ₀)) *
    fderiv ℝ (fun t ↦ fderiv ℝ (fun s ↦ η (Y ω) s) t (e i)) θ₀ (e j)),
    show (fun ω ↦ (mInd (M ω) - Real.sigmoid (η (Y ω) θ₀)) *
        fderiv ℝ (fun t ↦ fderiv ℝ (fun s ↦ η (Y ω) s) t (e i)) θ₀ (e j)) =
      (fun ω ↦ mInd (M ω) - Real.sigmoid (η (Y ω) θ₀)) * fun ω ↦
        fderiv ℝ (fun t ↦ fderiv ℝ (fun s ↦ η (Y ω) s) t (e i)) θ₀ (e j) from rfl,
    integral_congr_ae hpull]; simp

end SensitivityBlockDecompositions

end Papers.arxiv_2608_23960
end
