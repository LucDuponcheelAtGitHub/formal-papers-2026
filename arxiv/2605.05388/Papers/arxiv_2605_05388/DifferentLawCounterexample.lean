module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jnaneshwar Baslingker, Bálint Virág, "The
   Efron-Stein inequality for identically distributed pairs", arXiv:2605.05388,
   https://arxiv.org/abs/2605.05388. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_05388.HybridSequence
public import TauCeti.Probability.Distributions.Rademacher.Basic
public import TauCeti.Probability.Distributions.Uniform.Finite

/-! Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jnaneshwar Baslingker, Bálint Virág, "The
   Efron-Stein inequality for identically distributed pairs", arXiv:2605.05388,
   https://arxiv.org/abs/2605.05388. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Different-Law Three-Point Counterexample to the Efron--Stein Inequality

Formalizes the different-law three-point counterexample from
Jnaneshwar Baslingker and Bálint Virág, *The Efron-Stein inequality for identically distributed
pairs* (`arXiv:2605.05388`, `Efron-Stein.tex`,
`\section*{Different law for $X_i, Y_i$}`, lines 207--218): for independent Rademacher variables
$X_1, \dots, X_n$ on $\{-1, 1\}$, $Y_i = 0$, and $f(x) = x_1(|x_1| + \dots + |x_n|)$, the pairs
take values in the three-point set $\{-1, 0, 1\}$, the hybrid interpolations satisfy $Z_i = i X_1$
and $E Z_i = 0$, and the Cauchy--Schwarz bound holds with exact equality
$E(Z_n - Z_0)^2 = n^2 = n \cdot n$.

## Main declarations

* **Different-law three-point counterexample**:
  - `Papers.arxiv_2605_05388.absWeightedFirstCoord`,
    `Papers.arxiv_2605_05388.absWeightedFirstCoord_def`,
    `Papers.arxiv_2605_05388.measurable_absWeightedFirstCoord`,
    `Papers.arxiv_2605_05388.hybridInterp_absWeightedFirstCoord_zero_eq`.
  - `Papers.arxiv_2605_05388.differentLaw_threePoint_support`,
    `Papers.arxiv_2605_05388.iIndepFun_pair_zero_of_rademacher`,
    `Papers.arxiv_2605_05388.integral_differentLaw_hybridInterp_eq_zero`,
    `Papers.arxiv_2605_05388.integral_differentLaw_last_sub_zero_sq`,
    `Papers.arxiv_2605_05388.sum_integral_differentLaw_step_sq`,
    `Papers.arxiv_2605_05388.integral_differentLaw_last_sub_zero_sq_eq_mul_sum`.
  - `Papers.arxiv_2605_05388.boolSign`, `Papers.arxiv_2605_05388.boolSign_def`,
    `Papers.arxiv_2605_05388.boolSign_true`, `Papers.arxiv_2605_05388.boolSign_false`,
    `Papers.arxiv_2605_05388.abs_boolSign`, `Papers.arxiv_2605_05388.boolSign_sq`,
    `Papers.arxiv_2605_05388.map_boolSign_uniformOn_univ`,
    `Papers.arxiv_2605_05388.exists_differentLaw_threePoint_witness`.

## Source correspondence

* `Efron-Stein.tex`:
  - Section `\section*{Different law for $X_i, Y_i$}` (lines 207--218):
    `Papers.arxiv_2605_05388.absWeightedFirstCoord`,
    `Papers.arxiv_2605_05388.hybridInterp_absWeightedFirstCoord_zero_eq`,
    `Papers.arxiv_2605_05388.differentLaw_threePoint_support`,
    `Papers.arxiv_2605_05388.iIndepFun_pair_zero_of_rademacher`,
    `Papers.arxiv_2605_05388.integral_differentLaw_hybridInterp_eq_zero`,
    `Papers.arxiv_2605_05388.integral_differentLaw_last_sub_zero_sq`,
    `Papers.arxiv_2605_05388.sum_integral_differentLaw_step_sq`,
    `Papers.arxiv_2605_05388.integral_differentLaw_last_sub_zero_sq_eq_mul_sum`,
    `Papers.arxiv_2605_05388.exists_differentLaw_threePoint_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_05388

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-! ### Different-Law 3-Point Counterexample (`Different law for X_i, Y_i`) -/

section DifferentLawCounterexample

/-- The test function `f(x_1, ..., x_n) = x_1 (|x_1| + ... + |x_n|)` used when `X_i` and `Y_i`
are allowed different laws. -/
@[expose, nolint defsWithUnderscore]
noncomputable def absWeightedFirstCoord {n : ℕ} [NeZero n] (x : Fin n → ℝ) : ℝ :=
  x 0 * ∑ j : Fin n, |x j|

/-- Definitional expansion of `Papers.arxiv_2605_05388.absWeightedFirstCoord`. -/
theorem absWeightedFirstCoord_def {n : ℕ} [NeZero n] (x : Fin n → ℝ) :
    absWeightedFirstCoord x = x 0 * ∑ j : Fin n, |x j| :=
  rfl

/-- Measurability of `Papers.arxiv_2605_05388.absWeightedFirstCoord`. -/
@[fun_prop]
theorem measurable_absWeightedFirstCoord {n : ℕ} [NeZero n] :
    Measurable (absWeightedFirstCoord (n := n)) := by
  have hfn : (absWeightedFirstCoord (n := n)) = fun x : Fin n → ℝ ↦ x 0 * ∑ j : Fin n, |x j| :=
    funext absWeightedFirstCoord_def
  rw [hfn]
  exact (measurable_pi_apply 0).mul
    (Finset.measurable_sum Finset.univ fun j _ ↦
      continuous_abs.measurable.comp (measurable_pi_apply j))

/-- Pointwise evaluation `Z_i = i * X_1` for `f(x) = x_1 (|x_1| + ... + |x_n|)` and `Y = 0`
whenever every coordinate of `X` has unit absolute value. -/
theorem hybridInterp_absWeightedFirstCoord_zero_eq {n : ℕ} [NeZero n] {Ω : Type*}
    {X : Fin n → Ω → ℝ} {ω : Ω} (habs : ∀ j : Fin n, |X j ω| = 1) (i : Fin (n + 1)) :
    hybridInterp absWeightedFirstCoord X (fun _ _ ↦ 0) i ω = (i : ℝ) * X 0 ω := by
  rw [hybridInterp_apply, absWeightedFirstCoord_def]
  have hsum : ∑ j : Fin n, |hybridCoord X (fun _ _ ↦ (0 : ℝ)) i ω j| = (i : ℝ) := by
    have hterm : ∀ j : Fin n, |hybridCoord X (fun _ _ ↦ (0 : ℝ)) i ω j| =
        if (j : ℕ) < (i : ℕ) then (1 : ℝ) else 0 := by
      intro j
      rw [hybridCoord_apply]
      split_ifs
      · exact habs j
      · simp
    simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, Finset.sum_const, nsmul_eq_mul,
      mul_one, add_zero]
    have hcard : (Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < (i : ℕ)).card = (i : ℕ) := by
      have him : (Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < (i : ℕ)).image Fin.val =
          Finset.range (i : ℕ) := by
        ext k
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_range]
        constructor
        · rintro ⟨j, hj, rfl⟩
          exact hj
        · intro hk
          have hkn : k < n := hk.trans_le (Nat.lt_succ_iff.mp i.isLt)
          exact ⟨⟨k, hkn⟩, hk, rfl⟩
      rw [← Finset.card_image_of_injective _ Fin.val_injective, him, Finset.card_range]
    rw [hcard]
  rcases eq_or_ne (i : ℕ) 0 with hi0 | hipos
  · have hi0' : i = 0 := Fin.ext hi0
    subst hi0'
    rw [hybridCoord_zero, Fin.val_zero, Nat.cast_zero, zero_mul]
    simp
  · have hi_gt : (0 : ℕ) < (i : ℕ) := Nat.pos_of_ne_zero hipos
    have h0 : hybridCoord X (fun _ _ ↦ (0 : ℝ)) i ω 0 = X 0 ω := by
      rw [hybridCoord_apply, Fin.val_zero, ite_eq_left hi_gt]
    rw [h0, hsum, mul_comm]

/-- In the different-law counterexample, each `X i` takes values in `{-1, 0, 1}` almost surely
and `Y i = 0` lies in `{-1, 0, 1}` everywhere. -/
theorem differentLaw_threePoint_support {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Fin n → Ω → ℝ} (hX_law : ∀ i, P.map (X i) = TauCeti.Probability.rademacherMeasure) :
    (∀ i, ∀ᵐ ω ∂P, X i ω ∈ ({-1, 0, 1} : Set ℝ)) ∧
      (∀ (_ : Fin n) (_ : Ω), (0 : ℝ) ∈ ({-1, 0, 1} : Set ℝ)) := by
  refine ⟨fun i ↦ ?_, fun _ _ ↦ by simp⟩
  filter_upwards [TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
    (hX_law i)] with ω hω
  rcases hω with h1 | hm1
  · simp [h1]
  · simp [hm1]

private lemma aemeasurable_of_rademacher_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} (hY : P.map Y = TauCeti.Probability.rademacherMeasure) : AEMeasurable Y P :=
  TauCeti.Probability.aemeasurable_of_map_eq_rademacherMeasure hY

/-- Mutually independent Rademacher variables `X i` form mutually independent pairs `(X i, 0)`. -/
theorem iIndepFun_pair_zero_of_rademacher {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ι → Ω → ℝ} (hX_ind : iIndepFun X P)
    (hX_law : ∀ i, P.map (X i) = TauCeti.Probability.rademacherMeasure) :
    iIndepFun (fun i ω ↦ (X i ω, (0 : ℝ))) P := by
  have hX_ae : ∀ i, AEMeasurable (X i) P := fun i ↦ aemeasurable_of_rademacher_law (hX_law i)
  have hpair_meas : Measurable (fun x : ℝ ↦ (x, (0 : ℝ))) :=
    measurable_id.prodMk measurable_const
  exact hX_ind.comp₀ (fun _ x ↦ (x, (0 : ℝ))) hX_ae (fun _ ↦ hpair_meas.aemeasurable)

private lemma ae_abs_eq_one_of_rademacher {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Fin n → Ω → ℝ} (hX_law : ∀ i, P.map (X i) = TauCeti.Probability.rademacherMeasure) :
    ∀ᵐ ω ∂P, ∀ j : Fin n, |X j ω| = 1 := by
  rw [ae_all_iff]
  intro j
  filter_upwards [TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
    (hX_law j)] with ω hω
  rcases hω with h1 | hm1
  · simp [h1]
  · simp [hm1]

private lemma ae_eq_differentLaw_hybridInterp {n : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Fin n → Ω → ℝ}
    (hX_law : ∀ i, P.map (X i) = TauCeti.Probability.rademacherMeasure) (i : Fin (n + 1)) :
    hybridInterp absWeightedFirstCoord X (fun _ _ ↦ 0) i =ᵐ[P] fun ω ↦ (i : ℝ) * X 0 ω := by
  filter_upwards [ae_abs_eq_one_of_rademacher hX_law] with ω hω
  exact hybridInterp_absWeightedFirstCoord_zero_eq hω i

/-- In the different-law three-point counterexample, `E Z_i = 0` for every `i`. -/
theorem integral_differentLaw_hybridInterp_eq_zero {n : ℕ} [NeZero n] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Fin n → Ω → ℝ}
    (hX_law : ∀ i, P.map (X i) = TauCeti.Probability.rademacherMeasure) (i : Fin (n + 1)) :
    ∫ ω, hybridInterp absWeightedFirstCoord X (fun _ _ ↦ 0) i ω ∂P = 0 := by
  have hX0_ae : AEMeasurable (X 0) P :=
    TauCeti.Probability.aemeasurable_of_map_eq_rademacherMeasure (hX_law 0)
  have hX0_int : ∫ ω, X 0 ω ∂P = 0 := by
    have hid : ∫ ω, X 0 ω ∂P = ∫ x, x ∂(P.map (X 0)) :=
      (integral_map hX0_ae measurable_id.aestronglyMeasurable).symm
    rw [hid, hX_law 0, TauCeti.Probability.integral_id_rademacherMeasure]
  rw [integral_congr_ae (ae_eq_differentLaw_hybridInterp hX_law i), integral_const_mul, hX0_int,
    mul_zero]

/-- In the different-law three-point counterexample, `E[(Z_n - Z_0)^2] = n^2`. -/
theorem integral_differentLaw_last_sub_zero_sq {n : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Fin n → Ω → ℝ}
    (hX_law : ∀ i, P.map (X i) = TauCeti.Probability.rademacherMeasure) :
    ∫ ω, (hybridInterp absWeightedFirstCoord X (fun _ _ ↦ 0) (Fin.last n) ω -
      hybridInterp absWeightedFirstCoord X (fun _ _ ↦ 0) 0 ω) ^ 2 ∂P = (n : ℝ) ^ 2 := by
  have hae : (fun ω ↦ (hybridInterp absWeightedFirstCoord X (fun _ _ ↦ 0) (Fin.last n) ω -
      hybridInterp absWeightedFirstCoord X (fun _ _ ↦ 0) 0 ω) ^ 2) =ᵐ[P] fun _ ↦ (n : ℝ) ^ 2 := by
    filter_upwards [ae_abs_eq_one_of_rademacher hX_law] with ω hω
    rw [hybridInterp_absWeightedFirstCoord_zero_eq hω (Fin.last n),
      hybridInterp_absWeightedFirstCoord_zero_eq hω 0, Fin.val_last, Fin.val_zero, Nat.cast_zero,
      zero_mul, sub_zero, mul_pow]
    have hsq : X 0 ω ^ 2 = 1 := by
      rw [← sq_abs (X 0 ω), hω 0, one_pow]
    rw [hsq, mul_one]
  rw [integral_congr_ae hae]
  simp

/-- In the different-law three-point counterexample, `∑_{i=1}^n E[(Z_i - Z_{i-1})^2] = n`. -/
theorem sum_integral_differentLaw_step_sq {n : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Fin n → Ω → ℝ}
    (hX_law : ∀ i, P.map (X i) = TauCeti.Probability.rademacherMeasure) :
    ∑ i : Fin n, ∫ ω, (hybridInterp absWeightedFirstCoord X (fun _ _ ↦ 0) i.succ ω -
      hybridInterp absWeightedFirstCoord X (fun _ _ ↦ 0) i.castSucc ω) ^ 2 ∂P = (n : ℝ) := by
  have hstep : ∀ i : Fin n,
      ∫ ω, (hybridInterp absWeightedFirstCoord X (fun _ _ ↦ 0) i.succ ω -
        hybridInterp absWeightedFirstCoord X (fun _ _ ↦ 0) i.castSucc ω) ^ 2 ∂P = 1 := by
    intro i
    have hae : (fun ω ↦ (hybridInterp absWeightedFirstCoord X (fun _ _ ↦ 0) i.succ ω -
        hybridInterp absWeightedFirstCoord X (fun _ _ ↦ 0) i.castSucc ω) ^ 2) =ᵐ[P]
          fun _ ↦ (1 : ℝ) := by
      filter_upwards [ae_abs_eq_one_of_rademacher hX_law] with ω hω
      rw [hybridInterp_absWeightedFirstCoord_zero_eq hω i.succ,
        hybridInterp_absWeightedFirstCoord_zero_eq hω i.castSucc, Fin.val_succ, Fin.val_castSucc,
        Nat.cast_add, Nat.cast_one]
      have hsub : (((i : ℕ) : ℝ) + 1) * X 0 ω - ((i : ℕ) : ℝ) * X 0 ω = X 0 ω := by ring
      rw [hsub, ← sq_abs (X 0 ω), hω 0, one_pow]
    rw [integral_congr_ae hae]
    simp
  simp_rw [hstep]
  simp

/-- Exact equality in the sequence Cauchy--Schwarz bound (Equation (2)) for the different-law
three-point counterexample. -/
theorem integral_differentLaw_last_sub_zero_sq_eq_mul_sum {n : ℕ} [NeZero n] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Fin n → Ω → ℝ}
    (hX_law : ∀ i, P.map (X i) = TauCeti.Probability.rademacherMeasure) :
    ∫ ω, (hybridInterp absWeightedFirstCoord X (fun _ _ ↦ 0) (Fin.last n) ω -
      hybridInterp absWeightedFirstCoord X (fun _ _ ↦ 0) 0 ω) ^ 2 ∂P =
      (n : ℝ) * ∑ i : Fin n, ∫ ω,
        (hybridInterp absWeightedFirstCoord X (fun _ _ ↦ 0) i.succ ω -
          hybridInterp absWeightedFirstCoord X (fun _ _ ↦ 0) i.castSucc ω) ^ 2 ∂P := by
  rw [integral_differentLaw_last_sub_zero_sq hX_law, sum_integral_differentLaw_step_sq hX_law, sq]

/-- Sign embedding `Bool → ℝ` sending `true ↦ 1` and `false ↦ -1`. -/
@[expose, nolint defsWithUnderscore]
def boolSign (b : Bool) : ℝ :=
  if b then 1 else -1

/-- Definitional expansion of `Papers.arxiv_2605_05388.boolSign`. -/
theorem boolSign_def (b : Bool) : boolSign b = if b then 1 else -1 :=
  rfl

/-- Evaluation of `Papers.arxiv_2605_05388.boolSign` at `true`. -/
@[simp, grind =]
theorem boolSign_true : boolSign true = 1 :=
  rfl

/-- Evaluation of `Papers.arxiv_2605_05388.boolSign` at `false`. -/
@[simp, grind =]
theorem boolSign_false : boolSign false = -1 :=
  rfl

/-- `Papers.arxiv_2605_05388.boolSign` always has unit absolute value. -/
@[simp]
theorem abs_boolSign (b : Bool) : |boolSign b| = 1 := by
  cases b <;> simp

/-- `Papers.arxiv_2605_05388.boolSign` always squares to `1`. -/
@[simp]
theorem boolSign_sq (b : Bool) : boolSign b ^ 2 = 1 := by
  cases b <;> norm_num

/-- Pushing forward the uniform probability measure on `Bool` along
`Papers.arxiv_2605_05388.boolSign` gives `TauCeti.Probability.rademacherMeasure`. -/
theorem map_boolSign_uniformOn_univ :
    (uniformOn (Set.univ : Set Bool)).map boolSign = TauCeti.Probability.rademacherMeasure := by
  have hunif : uniformOn (Set.univ : Set Bool) =
      (1 / 2 : ℝ≥0) • Measure.dirac false + (1 / 2 : ℝ≥0) • Measure.dirac true := by
    apply Measure.ext_of_singleton
    intro b
    have hcard : (Finset.univ : Finset Bool).card = 2 := by decide
    have h12 : (2 : ℝ≥0∞)⁻¹ = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by norm_num
    rw [← Finset.coe_univ, Finset.uniformOn_coe_finset_apply_singleton,
      ite_eq_left (Finset.mem_univ b), hcard, Nat.cast_ofNat, add_apply, smul_apply,
      smul_apply, Measure.dirac_apply' _ (measurableSet_singleton _),
      Measure.dirac_apply' _ (measurableSet_singleton _), h12]
    cases b <;> simp
  rw [hunif, Measure.map_add _ _ Measurable.of_discrete,
    Measure.map_smul _ (Measurable.of_discrete (f := boolSign)).aemeasurable,
    Measure.map_smul _ (Measurable.of_discrete (f := boolSign)).aemeasurable,
    Measure.map_dirac' (Measurable.of_discrete (f := boolSign)),
    Measure.map_dirac' (Measurable.of_discrete (f := boolSign)),
    boolSign_false, boolSign_true, TauCeti.Probability.rademacherMeasure_eq]

/-- Canonical product-space instantiation on `Fin n → Bool` for the different-law three-point
counterexample, satisfying all pointwise identities (`Z_i = i X_1`, `(Z_0 - Z_n)^2 = n^2`,
`∑ (Z_i - Z_{i-1})^2 = n` for all `ω`) as well as the expectation and independence properties. -/
theorem exists_differentLaw_threePoint_witness (n : ℕ) [NeZero n] :
    ∃ (P : Measure (Fin n → Bool)) (X Y : Fin n → (Fin n → Bool) → ℝ),
      P = (Measure.pi fun _ : Fin n ↦ uniformOn (Set.univ : Set Bool)) ∧
      IsProbabilityMeasure P ∧
      (∀ i, Measurable (X i)) ∧
      iIndepFun X P ∧
      (∀ i, P.map (X i) = TauCeti.Probability.rademacherMeasure) ∧
      iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P ∧
      (∀ i ω, X i ω ∈ ({-1, 1} : Set ℝ)) ∧
      (∀ i ω, Y i ω = 0) ∧
      (∀ i ω, X i ω ∈ ({-1, 0, 1} : Set ℝ) ∧ Y i ω ∈ ({-1, 0, 1} : Set ℝ)) ∧
      (∀ i ω, hybridInterp absWeightedFirstCoord X Y i ω = (i : ℝ) * X 0 ω) ∧
      (∀ i, ∫ ω, hybridInterp absWeightedFirstCoord X Y i ω ∂P = 0) ∧
      (∀ ω, (hybridInterp absWeightedFirstCoord X Y 0 ω -
        hybridInterp absWeightedFirstCoord X Y (Fin.last n) ω) ^ 2 = (n : ℝ) ^ 2) ∧
      (∀ ω, ∑ i : Fin n, (hybridInterp absWeightedFirstCoord X Y i.succ ω -
        hybridInterp absWeightedFirstCoord X Y i.castSucc ω) ^ 2 = (n : ℝ)) ∧
      (∫ ω, (hybridInterp absWeightedFirstCoord X Y (Fin.last n) ω -
        hybridInterp absWeightedFirstCoord X Y 0 ω) ^ 2 ∂P = (n : ℝ) ^ 2) ∧
      (∑ i : Fin n, ∫ ω, (hybridInterp absWeightedFirstCoord X Y i.succ ω -
        hybridInterp absWeightedFirstCoord X Y i.castSucc ω) ^ 2 ∂P = (n : ℝ)) ∧
      (∫ ω, (hybridInterp absWeightedFirstCoord X Y (Fin.last n) ω -
        hybridInterp absWeightedFirstCoord X Y 0 ω) ^ 2 ∂P =
        (n : ℝ) * ∑ i : Fin n, ∫ ω,
          (hybridInterp absWeightedFirstCoord X Y i.succ ω -
            hybridInterp absWeightedFirstCoord X Y i.castSucc ω) ^ 2 ∂P) := by
  let μ : Fin n → Measure Bool := fun _ ↦ uniformOn (Set.univ : Set Bool)
  let P : Measure (Fin n → Bool) := Measure.pi μ
  let X : Fin n → (Fin n → Bool) → ℝ := fun i ω ↦ boolSign (ω i)
  let Y : Fin n → (Fin n → Bool) → ℝ := fun _ _ ↦ 0
  have hX_meas : ∀ i, Measurable (X i) := fun i ↦
    (Measurable.of_discrete (f := boolSign)).comp (measurable_pi_apply i)
  have hX_ind : iIndepFun X P :=
    iIndepFun_pi (X := fun (_ : Fin n) (b : Bool) ↦ boolSign b)
      fun _ ↦ Measurable.of_discrete.aemeasurable
  have hX_law : ∀ i, P.map (X i) = TauCeti.Probability.rademacherMeasure := by
    intro i
    have hcomp : X i = boolSign ∘ fun ω : Fin n → Bool ↦ ω i := rfl
    rw [hcomp, ← Measure.map_map (Measurable.of_discrete (f := boolSign)) (measurable_pi_apply i),
      (measurePreserving_eval μ i).map_eq, map_boolSign_uniformOn_univ]
  have hZ_eq : ∀ (i : Fin (n + 1)) (ω : Fin n → Bool),
      hybridInterp absWeightedFirstCoord X Y i ω = (i : ℝ) * X 0 ω := fun i ω ↦
    hybridInterp_absWeightedFirstCoord_zero_eq (fun j ↦ abs_boolSign (ω j)) i
  refine ⟨P, X, Y, rfl, inferInstance, hX_meas, hX_ind, hX_law,
    iIndepFun_pair_zero_of_rademacher hX_ind hX_law, ?_, fun _ _ ↦ rfl, ?_, hZ_eq,
    integral_differentLaw_hybridInterp_eq_zero hX_law, ?_, ?_,
    integral_differentLaw_last_sub_zero_sq hX_law, sum_integral_differentLaw_step_sq hX_law,
    integral_differentLaw_last_sub_zero_sq_eq_mul_sum hX_law⟩
  · intro i ω
    dsimp [X]
    cases ω i <;> simp
  · intro i ω
    refine ⟨?_, by simp [Y]⟩
    dsimp [X]
    cases ω i <;> simp
  · intro ω
    rw [hZ_eq 0 ω, hZ_eq (Fin.last n) ω, Fin.val_zero, Fin.val_last, Nat.cast_zero, zero_mul,
      zero_sub, neg_sq, mul_pow]
    simp [X]
  · intro ω
    have hstep : ∀ i : Fin n, (hybridInterp absWeightedFirstCoord X Y i.succ ω -
        hybridInterp absWeightedFirstCoord X Y i.castSucc ω) ^ 2 = 1 := by
      intro i
      rw [hZ_eq i.succ ω, hZ_eq i.castSucc ω, Fin.val_succ, Fin.val_castSucc, Nat.cast_add,
        Nat.cast_one]
      have hsub : (((i : ℕ) : ℝ) + 1) * X 0 ω - ((i : ℕ) : ℝ) * X 0 ω = X 0 ω := by ring
      rw [hsub]
      simp [X]
    simp_rw [hstep]
    simp

end DifferentLawCounterexample

end Papers.arxiv_2605_05388
