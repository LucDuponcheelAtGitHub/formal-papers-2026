module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walid Hachem, "The SK model with a sparse
   variance profile: free energy and AMP-based magnetization estimation at high temperature",
   arXiv:2604.25535 (v2), https://arxiv.org/abs/2604.25535. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_25535.PreTapBounds

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Replica Overlap Vector and Step 1 / One-Site Step 2 Helpers

Replica overlap vector $R_{12} = t S^{(n)} (\sigma^1 \sigma^2)$, normalized $\ell^2$ Schur-test
bound `normN_mulVec_le_rowSumNorm` for symmetric nonnegative matrices, Gaussian linear-combination
laws and moments, Step 1 conditional-variance bound `r12_step1_var_bound` (Equation (8)), and
shared Step 2 Gaussian-conditioning infrastructure including one-site bound
`r12_canonical_one_site_expect` (Equation (10)), used in `FreeEnergyOverlap.lean` to prove
**Lemma 8**.

## Main declarations

- `Papers.arxiv_2604_25535.replicaOverlap`, `normN_mulVec_le_rowSumNorm`,
  `normN_qIterStep_sub_le`: replica overlap vector $R_{12}$, normalized $\ell^2$ Schur-test bound,
  and normalized $\ell^2$ contraction bound for `qIterStep`.
- `Papers.arxiv_2604_25535.r12_step1_var_bound`: Step 1 (Equation (8)) conditional-variance
  bound $\mathbb{E}\langle \| R_{12} - t S m^2 \|_n^2 \rangle_u \le C / \sqrt{K_n}$.
- `Papers.arxiv_2604_25535.r12_canonical_one_site_expect`: Step 2a (Equation (10)) one-site
  Gaussian-conditioning expectation bound.

## Source correspondence

- Walid Hachem, *The SK model with a sparse variance profile: free energy and AMP-based
  magnetization estimation at high temperature*, `arXiv:2604.25535v2`:
  - Section 2.1 (`arxiv.tex`, lines 714--819): definition of $R_{12}$ and Step 1 / one-site
    Step 2 of Lemma 8.

## Formalization Notes

None in this module (note `arxiv.tex` line 714 prints $\sigma^2\sigma^2$ as a minor
typographical slip for $\sigma^1\sigma^2$, as confirmed by lines 736 and 949).
-/

public section

namespace Papers.arxiv_2604_25535

open MeasureTheory ProbabilityTheory Filter Matrix
open scoped Topology ENNReal NNReal BigOperators

/-! ### Replica overlap vector, normalized $L^2$ bounds, and moment helpers -/

/-- Replica overlap vector $R_{12} = t S (\sigma^1 \sigma^2)$ formed from two spin
configurations $\sigma^1, \sigma^2 \in \Sigma_n$ (`arxiv.tex`, lines 583--589 and 714). -/
noncomputable def replicaOverlap {n : ℕ} (t : ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (σ₁ σ₂ : Fin n → Bool) : Fin n → ℝ :=
  t • (S *ᵥ fun j : Fin n ↦ isingSpin (σ₁ j) * isingSpin (σ₂ j))

theorem replicaOverlap_def {n : ℕ} (t : ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (σ₁ σ₂ : Fin n → Bool) :
    replicaOverlap t S σ₁ σ₂ =
      t • (S *ᵥ fun j : Fin n ↦ isingSpin (σ₁ j) * isingSpin (σ₂ j)) := by rfl

@[simp]
theorem replicaOverlap_apply {n : ℕ} (t : ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (σ₁ σ₂ : Fin n → Bool) (i : Fin n) :
    replicaOverlap t S σ₁ σ₂ i =
      t * ∑ j : Fin n, S i j * (isingSpin (σ₁ j) * isingSpin (σ₂ j)) := by
  simp [replicaOverlap_def, Matrix.mulVec, dotProduct]

private lemma abs_replicaOverlap_le {n : ℕ} {t : ℝ} (ht : 0 ≤ t)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : ∀ i j : Fin n, 0 ≤ S i j)
    (σ₁ σ₂ : Fin n → Bool) (i : Fin n) :
    |replicaOverlap t S σ₁ σ₂ i| ≤ t * rowSumNorm S := by
  rw [replicaOverlap_apply, abs_mul, abs_of_nonneg ht]
  refine mul_le_mul_of_nonneg_left ?_ ht
  calc |∑ j : Fin n, S i j * (isingSpin (σ₁ j) * isingSpin (σ₂ j))|
      ≤ ∑ j : Fin n, |S i j * (isingSpin (σ₁ j) * isingSpin (σ₂ j))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin n, S i j := Finset.sum_congr rfl fun j _ ↦ by
        rw [abs_mul, abs_mul, abs_isingSpin, abs_isingSpin, mul_one, mul_one,
          abs_of_nonneg (hS i j)]
    _ ≤ rowSumNorm S := sum_row_le_rowSumNorm_of_nonneg hS i

/-- Normalized $\ell^2$ Schur-test bound $\|S v\|_n \le \lvert\!\lvert\!\lvert S
\rvert\!\rvert\!\rvert \, \|v\|_n$ for every symmetric entrywise nonnegative matrix $S$. -/
theorem normN_mulVec_le_rowSumNorm {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS_symm : S.IsSymm) (hS_nonneg : ∀ i j : Fin n, 0 ≤ S i j) (v : Fin n → ℝ) :
    normN (S *ᵥ v) ≤ rowSumNorm S * normN v := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [normN_def]
  · refine (sq_le_sq₀ (normN_nonneg _)
      (mul_nonneg (rowSumNorm_nonneg S) (normN_nonneg v))).mp ?_
    rw [mul_pow, normN_sq hn, normN_sq hn]
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [← mul_div_assoc, div_le_div_iff_of_pos_right hn']
    have hcs : ∀ i : Fin n, (∑ j : Fin n, S i j * v j) ^ 2 ≤
        rowSumNorm S * ∑ j : Fin n, S i j * v j ^ 2 := fun i ↦ by
      let a : Fin n → ℝ := fun j ↦ Real.sqrt (S i j)
      let b : Fin n → ℝ := fun j ↦ Real.sqrt (S i j) * v j
      have hab : ∑ j : Fin n, S i j * v j = ∑ j : Fin n, a j * b j :=
        Finset.sum_congr rfl fun j _ ↦ by
          dsimp [a, b]; rw [← mul_assoc, Real.mul_self_sqrt (hS_nonneg i j)]
      rw [hab]
      have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) a b
      have ha : ∑ j : Fin n, a j ^ 2 ≤ rowSumNorm S := by
        calc ∑ j : Fin n, a j ^ 2
            = ∑ j : Fin n, S i j := Finset.sum_congr rfl fun j _ ↦
              Real.sq_sqrt (hS_nonneg i j)
          _ ≤ rowSumNorm S := sum_row_le_rowSumNorm_of_nonneg hS_nonneg i
      have hb : ∑ j : Fin n, b j ^ 2 = ∑ j : Fin n, S i j * v j ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦ by
          dsimp [b]; rw [mul_pow, Real.sq_sqrt (hS_nonneg i j)]
      rw [hb] at hsq
      exact hsq.trans (mul_le_mul_of_nonneg_right ha
        (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hS_nonneg i j) (sq_nonneg _)))
    calc ∑ i : Fin n, ((S *ᵥ v) i) ^ 2
        = ∑ i : Fin n, (∑ j : Fin n, S i j * v j) ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.mulVec, dotProduct]
      _ ≤ ∑ i : Fin n, rowSumNorm S * ∑ j : Fin n, S i j * v j ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ hcs i
      _ = rowSumNorm S * ∑ j : Fin n, (∑ i : Fin n, S j i) * v j ^ 2 := by
          rw [← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [hS_symm.apply i j]
      _ ≤ rowSumNorm S * ∑ j : Fin n, rowSumNorm S * v j ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_right
              (sum_row_le_rowSumNorm_of_nonneg hS_nonneg j) (sq_nonneg _))
            (rowSumNorm_nonneg S)
      _ = rowSumNorm S ^ 2 * ∑ j : Fin n, v j ^ 2 := by
          rw [← Finset.mul_sum]; ring

theorem normN_qIterStep_sub_le {n : ℕ} {t : ℝ} (ht : 0 ≤ t) (h : ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS_symm : S.IsSymm)
    (hS_nonneg : ∀ i j : Fin n, 0 ≤ S i j) (x y : Fin n → ℝ) :
    normN (qIterStep t h S x - qIterStep t h S y) ≤ (t * rowSumNorm S) * normN (x - y) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [normN_def]
  · have hsub : qIterStep t h S x - qIterStep t h S y =
        t • (S *ᵥ ((skOverlapFun h ∘ x) - (skOverlapFun h ∘ y))) := by
      ext i
      simp only [Pi.sub_apply, qIterStep_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
        dotProduct, Function.comp_apply]
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hsmul : ∀ (c : ℝ) (w : Fin n → ℝ), normN (c • w) = |c| * normN w := fun c w ↦ by
      refine (sq_eq_sq₀ (normN_nonneg _)
        (mul_nonneg (abs_nonneg c) (normN_nonneg w))).mp ?_
      rw [mul_pow, sq_abs, normN_sq hn, normN_sq hn]
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]; ring
    have hlip : normN ((skOverlapFun h ∘ x) - (skOverlapFun h ∘ y)) ≤ normN (x - y) := by
      refine (sq_le_sq₀ (normN_nonneg _) (normN_nonneg _)).mp ?_
      rw [normN_sq hn, normN_sq hn]
      have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      rw [div_le_div_iff_of_pos_right hn']
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [← sq_abs ((skOverlapFun h ∘ x - skOverlapFun h ∘ y) j), ← sq_abs ((x - y) j)]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_skOverlapFun_sub_le h (x j) (y j)) 2
    rw [hsub, hsmul, abs_of_nonneg ht, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((normN_mulVec_le_rowSumNorm hS_symm hS_nonneg _).trans
        (mul_le_mul_of_nonneg_left hlip (rowSumNorm_nonneg S))) ht

theorem integral_abs_le_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hf_int : Integrable f μ) (hf_sq : Integrable (fun ω ↦ f ω ^ 2) μ) :
    ∫ ω, |f ω| ∂μ ≤ Real.sqrt (∫ ω, f ω ^ 2 ∂μ) := by
  refine Real.le_sqrt_of_sq_le ?_
  have hcv := (convexOn_pow 2).map_integral_le (continuous_pow 2).continuousOn isClosed_Ici
    (Filter.Eventually.of_forall fun _ ↦ Set.mem_Ici.mpr (abs_nonneg _)) hf_int.abs
    (by simpa [Function.comp_def, sq_abs] using hf_sq)
  simpa [Function.comp_def, sq_abs] using hcv

theorem hasLaw_sum_mul_coord_pi_gaussianReal {ι : Type*} [Fintype ι] (c : ι → ℝ) :
    HasLaw (fun z : ι → ℝ ↦ ∑ k : ι, c k * z k)
      (gaussianReal 0 (∑ k : ι, c k ^ 2).toNNReal)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  classical
  let μ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  suffices h : ∀ s : Finset ι,
      HasLaw (fun z : ι → ℝ ↦ ∑ k ∈ s, c k * z k)
        (gaussianReal 0 (∑ k ∈ s, c k ^ 2).toNNReal) μ from h Finset.univ
  intro s
  induction s using Finset.cons_induction with
  | empty =>
      simp only [Finset.sum_empty, Real.toNNReal_zero, gaussianReal_zero_var]
      exact { aemeasurable := aemeasurable_const
              map_eq := (Measure.map_const _ 0).trans (by simp) }
  | cons a s ha ih =>
      have hX_law : HasLaw (fun z : ι → ℝ ↦ c a * z a)
          (gaussianReal 0 (c a ^ 2).toNNReal) μ := by
        refine { aemeasurable := ((measurable_const_mul (c a)).comp
                   (measurable_pi_apply a)).aemeasurable, map_eq := ?_ }
        calc Measure.map (fun z : ι → ℝ ↦ c a * z a) μ
            = Measure.map (c a * ·) (Measure.map (fun z : ι → ℝ ↦ z a) μ) :=
              (Measure.map_map (measurable_const_mul (c a)) (measurable_pi_apply a)).symm
          _ = gaussianReal 0 (c a ^ 2).toNNReal := by
              rw [(measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) a).map_eq,
                gaussianReal_map_const_mul (c a)]
              simp only [mul_zero, mul_one]
              congr 1; apply Subtype.ext
              exact (Real.coe_toNNReal _ (sq_nonneg _)).symm
      have hdisj : Disjoint ({a} : Finset ι) s := Finset.disjoint_singleton_left.mpr ha
      have hind_fin := (iIndepFun_pi (μ := fun _ : ι ↦ gaussianReal 0 1) fun _ ↦
        aemeasurable_id).indepFun_finset {a} s hdisj (fun i ↦ measurable_pi_apply i)
      let φ₁ : (({a} : Finset ι) → ℝ) → ℝ := fun w ↦ c a * w ⟨a, Finset.mem_singleton_self _⟩
      let φ₂ : (s → ℝ) → ℝ := fun w ↦ ∑ r ∈ s.attach, c r.1 * w ⟨r.1, r.2⟩
      have hφ₁_m : Measurable φ₁ := measurable_const.mul
        (measurable_pi_apply (⟨a, Finset.mem_singleton_self _⟩ : ({a} : Finset ι)))
      have hφ₂_m : Measurable φ₂ := Finset.measurable_sum s.attach fun r _ ↦
        measurable_const.mul (measurable_pi_apply (⟨r.1, r.2⟩ : s))
      have hcomp : IndepFun (fun z : ι → ℝ ↦ c a * z a)
          (fun z : ι → ℝ ↦ ∑ k ∈ s, c k * z k) μ := by
        have h := hind_fin.comp hφ₁_m hφ₂_m
        rwa [show φ₁ ∘ (fun (z : ι → ℝ) (i : ({a} : Finset ι)) ↦ id (z i.1)) =
                fun z : ι → ℝ ↦ c a * z a from rfl,
          show φ₂ ∘ (fun (z : ι → ℝ) (i : s) ↦ id (z i.1)) =
              fun z : ι → ℝ ↦ ∑ k ∈ s, c k * z k from
            funext fun z ↦ s.sum_attach fun k ↦ c k * z k] at h
      have hadd := gaussianReal_add_gaussianReal_of_indepFun hcomp hX_law ih
      simp only [add_zero, Finset.sum_cons] at hadd ⊢
      rw [← Real.toNNReal_add (sq_nonneg _) (Finset.sum_nonneg fun k _ ↦ sq_nonneg (c k))]
        at hadd
      exact { aemeasurable := hX_law.aemeasurable.add ih.aemeasurable, map_eq := hadd }

theorem integrable_sq_sum_pi_gaussianReal {ι : Type*} [Fintype ι] (c : ι → ℝ) :
    Integrable (fun z : ι → ℝ ↦ (∑ k : ι, c k * z k) ^ 2)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  have hlaw := hasLaw_sum_mul_coord_pi_gaussianReal c
  have hm : Measurable (fun z : ι → ℝ ↦ ∑ k : ι, c k * z k) :=
    Finset.measurable_sum Finset.univ fun k _ ↦ measurable_const.mul (measurable_pi_apply k)
  have hg : Integrable (fun x : ℝ ↦ x ^ 2)
      (Measure.map (fun z : ι → ℝ ↦ ∑ k : ι, c k * z k)
        (Measure.pi fun _ : ι ↦ gaussianReal 0 1)) := by
    rw [hlaw.map_eq]; exact TauCeti.integrable_pow_gaussianReal 0 _ 2
  exact (integrable_map_measure (measurable_id.pow_const 2).aestronglyMeasurable
    hm.aemeasurable).mp hg

theorem integral_skTanh_sq_sum_pi_gaussianReal {ι : Type*} [Fintype ι]
    (h : ℝ) (c : ι → ℝ) :
    ∫ z : ι → ℝ, skTanh h (∑ k : ι, c k * z k) ^ 2
        ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) =
      skOverlapFun h (∑ k : ι, c k ^ 2) := by
  have hlaw := hasLaw_sum_mul_coord_pi_gaussianReal c
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ skTanh h x ^ 2)
      (gaussianReal 0 (∑ k : ι, c k ^ 2).toNNReal) :=
    ((measurable_skTanh h).pow_const 2).aestronglyMeasurable
  have heq : ∫ z : ι → ℝ, ((fun x : ℝ ↦ skTanh h x ^ 2) ∘ fun z ↦ ∑ k : ι, c k * z k) z
      ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) =
      ∫ x, skTanh h x ^ 2 ∂gaussianReal 0 (∑ k : ι, c k ^ 2).toNNReal :=
    hlaw.integral_comp hmeas
  change ∫ z : ι → ℝ, ((fun x : ℝ ↦ skTanh h x ^ 2) ∘ fun z ↦ ∑ k : ι, c k * z k) z
      ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) = _
  rw [heq]
  have hv_nn : 0 ≤ ∑ k : ι, c k ^ 2 := Finset.sum_nonneg fun k _ ↦ sq_nonneg (c k)
  rw [← gaussianReal_map_sqrt_mul hv_nn,
    integral_map (measurable_const_mul _).aemeasurable
      ((measurable_skTanh h).pow_const 2).aestronglyMeasurable,
    skOverlapFun_def]

theorem integral_sq_sum_pi_gaussianReal {ι : Type*} [Fintype ι] (c : ι → ℝ) :
    ∫ z : ι → ℝ, (∑ k : ι, c k * z k) ^ 2
        ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) =
      ∑ k : ι, c k ^ 2 := by
  have hlaw := hasLaw_sum_mul_coord_pi_gaussianReal c
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ x ^ 2)
      (gaussianReal 0 (∑ k : ι, c k ^ 2).toNNReal) :=
    (measurable_id.pow_const 2).aestronglyMeasurable
  have heq : ∫ z : ι → ℝ, ((fun x : ℝ ↦ x ^ 2) ∘ fun z ↦ ∑ k : ι, c k * z k) z
      ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) =
      ∫ x, x ^ 2 ∂gaussianReal 0 (∑ k : ι, c k ^ 2).toNNReal :=
    hlaw.integral_comp hmeas
  change ∫ z : ι → ℝ, ((fun x : ℝ ↦ x ^ 2) ∘ fun z ↦ ∑ k : ι, c k * z k) z
      ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) = _
  rw [heq, TauCeti.Probability.integral_sq_gaussianReal]
  simp only [zero_pow two_ne_zero, add_zero]
  exact Real.coe_toNNReal _ (Finset.sum_nonneg fun k _ ↦ sq_nonneg (c k))

theorem interpGibbsMeasure_real_singleton {n : ℕ} (u : ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) (η : Fin n → ℝ) (σ : Fin n → Bool) :
    (interpGibbsMeasure u W h η).real {σ} =
      Real.exp (interpHamiltonian u W h η σ) / interpPartition u W h η := by
  rw [interpGibbsMeasure_def, isingGibbsMeasure_real_singleton, isingBoltzmannWeight_def,
    interpHamiltonian_def, interpPartition_def]
  ring_nf

theorem interpPartition_eq_sum {n : ℕ} (u : ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (h : ℝ) (η : Fin n → ℝ) :
    interpPartition u W h η = ∑ σ : Fin n → Bool, Real.exp (interpHamiltonian u W h η σ) := by
  rw [interpPartition_def, isingPartition_def]
  change (∑ σ ∈ (@Finset.univ (Fin n → Bool) (Fintype.ofFinite (Fin n → Bool))),
      isingBoltzmannWeight 1 (Real.sqrt u • W) (interpField u h η) σ) =
    ∑ σ : Fin n → Bool, Real.exp (interpHamiltonian u W h η σ)
  have huniv : (@Finset.univ (Fin n → Bool) (Fintype.ofFinite (Fin n → Bool))) =
      (Finset.univ : Finset (Fin n → Bool)) := by
    ext σ; simp [@Finset.mem_univ _ (Fintype.ofFinite (Fin n → Bool))]
  rw [huniv]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [isingBoltzmannWeight_def, interpHamiltonian_def]; ring_nf

theorem continuous_interpGibbs_singleton {n : ℕ} (u h : ℝ) (σ : Fin n → Bool) :
    Continuous fun p : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) ↦
      (interpGibbsMeasure u p.1 h p.2).real {σ} := by
  simp_rw [interpGibbsMeasure_real_singleton, interpPartition_eq_sum]
  have hH : ∀ τ : Fin n → Bool, Continuous fun p : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) ↦
      Real.exp (interpHamiltonian u p.1 h p.2 τ) := fun τ ↦ by
    simp_rw [interpHamiltonian_eq]
    refine Real.continuous_exp.comp ((Continuous.add ?_ ?_).add ?_)
    · exact continuous_const.mul (continuous_sum_finset _ fun i _ ↦
        continuous_sum_finset _ fun j _ ↦
          ((show Continuous fun p : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) ↦ p.1 i j from
            (continuous_apply j).comp ((continuous_apply i).comp continuous_fst)).mul
            continuous_const).mul continuous_const)
    · exact continuous_const
    · exact continuous_const.mul (continuous_sum_finset _ fun i _ ↦
        ((continuous_apply i).comp continuous_snd).mul continuous_const)
  refine (hH σ).div (continuous_sum_finset _ fun τ _ ↦ hH τ) fun p ↦ ?_
  exact (Finset.sum_pos (fun τ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne'

theorem continuous_interpMag_pair {n : ℕ} (u h : ℝ) (i : Fin n) :
    Continuous fun p : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) ↦ interpMag u p.1 h p.2 i := by
  simpa [interpMag_eq_cavityMag_empty] using continuous_interpCavityMag_pair u ∅ h i

/-! ### Shared continuity, integrability, and Gaussian-conditioning helpers for Lemma 8 -/

theorem abs_interpMag_le_one {n : ℕ} (u : ℝ) (W₀ : Matrix (Fin n) (Fin n) ℝ)
    (h : ℝ) (η₀ : Fin n → ℝ) (i : Fin n) :
    |interpMag u W₀ h η₀ i| ≤ 1 := by
  rw [interpMag_eq_cavityMag_empty]; exact abs_interpCavityMag_le_one u ∅ W₀ h η₀ i

private lemma abs_interpSpinCov_le_two {n : ℕ} (u : ℝ) (W₀ : Matrix (Fin n) (Fin n) ℝ)
    (h : ℝ) (η₀ : Fin n → ℝ) (i j : Fin n) :
    |interpSpinCov u W₀ h η₀ i j| ≤ 2 := by
  rw [interpSpinCov_eq_cavitySpinCov_empty]
  exact abs_interpCavitySpinCov_le_two u W₀ h η₀ (Finset.notMem_empty i)
    (Finset.notMem_empty j)

private lemma continuous_interpSpinCov_pair {n : ℕ} (u h : ℝ) (i j : Fin n) :
    Continuous fun p : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) ↦
      interpSpinCov u p.1 h p.2 i j := by
  simp_rw [interpSpinCov_eq_cavitySpinCov_empty]
  exact continuous_interpCavitySpinCov_pair u h (Finset.notMem_empty i)
    (Finset.notMem_empty j)

theorem integrable_interp_cont_bound {n : ℕ} {t : ℝ} {S₀ : Matrix (Fin n) (Fin n) ℝ}
    {q : Fin n → ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Ω → Matrix (Fin n) (Fin n) ℝ} {η : Ω → Fin n → ℝ}
    (hI : IsInterpolatedSKField t S₀ q P W η)
    {F : Matrix (Fin n) (Fin n) ℝ → (Fin n → ℝ) → ℝ}
    (hcont : Continuous fun p : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) ↦ F p.1 p.2)
    {B : ℝ} (hbdd : ∀ W₀ η₀, |F W₀ η₀| ≤ B) :
    Integrable (fun ω ↦ F (W ω) (η ω)) P := by
  have hprob : IsProbabilityMeasure P := hI.isSKMatrix.isProbabilityMeasure
  exact Integrable.of_bound (hcont.measurable.comp_aemeasurable
    (hI.isSKMatrix.aemeasurable.prodMk hI.aemeasurable_field)).aestronglyMeasurable B
    (Filter.Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hbdd _ _)

theorem integral_abs_sub_le_sqrt_of_cont {n : ℕ} {t : ℝ}
    {S₀ : Matrix (Fin n) (Fin n) ℝ} {q : Fin n → ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Ω → Matrix (Fin n) (Fin n) ℝ} {η : Ω → Fin n → ℝ}
    (hI : IsInterpolatedSKField t S₀ q P W η)
    {f g : Matrix (Fin n) (Fin n) ℝ → (Fin n → ℝ) → ℝ}
    (hf_c : Continuous fun p : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) ↦ f p.1 p.2)
    (hg_c : Continuous fun p : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) ↦ g p.1 p.2)
    {M : ℝ} (_hM : 0 ≤ M) (hf_b : ∀ W₀ η₀, |f W₀ η₀| ≤ M) (hg_b : ∀ W₀ η₀, |g W₀ η₀| ≤ M)
    {C Kn : ℝ} (hC : 0 ≤ C)
    (hsq : ∫ ω, (f (W ω) (η ω) - g (W ω) (η ω)) ^ 2 ∂P ≤ C / Kn) :
    ∫ ω, |f (W ω) (η ω) - g (W ω) (η ω)| ∂P ≤ Real.sqrt C / Real.sqrt Kn := by
  have hprob : IsProbabilityMeasure P := hI.isSKMatrix.isProbabilityMeasure
  have h1 : Integrable (fun ω ↦ f (W ω) (η ω) - g (W ω) (η ω)) P :=
    integrable_interp_cont_bound hI (hf_c.sub hg_c) fun W₀ η₀ ↦
      (abs_sub _ _).trans (add_le_add (hf_b W₀ η₀) (hg_b W₀ η₀))
  have h2 : Integrable (fun ω ↦ (f (W ω) (η ω) - g (W ω) (η ω)) ^ 2) P :=
    integrable_interp_cont_bound hI ((hf_c.sub hg_c).pow 2) (B := (2 * M) ^ 2) fun W₀ η₀ ↦ by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _)
        ((abs_sub _ _).trans ((add_le_add (hf_b W₀ η₀) (hg_b W₀ η₀)).trans_eq (two_mul M).symm)) 2
  calc ∫ ω, |f (W ω) (η ω) - g (W ω) (η ω)| ∂P
      ≤ Real.sqrt (∫ ω, (f (W ω) (η ω) - g (W ω) (η ω)) ^ 2 ∂P) :=
        integral_abs_le_sqrt_integral_sq h1 h2
    _ ≤ Real.sqrt (C / Kn) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt C / Real.sqrt Kn := Real.sqrt_div hC Kn

/-- Cavity hyperbolic tangent field $T_i = \tanh(\sqrt{u}\sum_l W_{il} m^{(-B)}_l +
\sqrt{1 - u}\,\eta_i + h)$ at site $i$ with cavity set $B$. -/
noncomputable def cavityT {n : ℕ} (u : ℝ) (B : Finset (Fin n)) (i : Fin n)
    (W₀ : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) (η₀ : Fin n → ℝ) : ℝ :=
  skTanh h (Real.sqrt u * ∑ l : Fin n, W₀ i l * interpCavityMag u B W₀ h η₀ l +
    Real.sqrt (1 - u) * η₀ i)

theorem cavityT_def {n : ℕ} (u : ℝ) (B : Finset (Fin n)) (i : Fin n)
    (W₀ : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) (η₀ : Fin n → ℝ) :
    cavityT u B i W₀ h η₀ =
      skTanh h (Real.sqrt u * ∑ l : Fin n, W₀ i l * interpCavityMag u B W₀ h η₀ l +
        Real.sqrt (1 - u) * η₀ i) := by rfl

theorem abs_cavityT_le_one {n : ℕ} (u : ℝ) (B : Finset (Fin n)) (i : Fin n)
    (W₀ : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) (η₀ : Fin n → ℝ) :
    |cavityT u B i W₀ h η₀| ≤ 1 := abs_skTanh_le_one h _

theorem continuous_cavityT {n : ℕ} (u : ℝ) (B : Finset (Fin n)) (h : ℝ) (i : Fin n) :
    Continuous fun p : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) ↦
      cavityT u B i p.1 h p.2 :=
  (continuous_skTanh h).comp ((continuous_const.mul (continuous_sum_finset _ fun l _ ↦
    (show Continuous fun p : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) ↦ p.1 i l from
      (continuous_apply l).comp ((continuous_apply i).comp continuous_fst)).mul
      (continuous_interpCavityMag_pair u B h l))).add
    (continuous_const.mul ((continuous_apply i).comp continuous_snd)))

/-- Cavity variance proxy $p_i^{(-B)} = t \sum_l S_{il} (m^{(-B)}_l)^2$ at site $i$. -/
noncomputable def cavityP {n : ℕ} (u t : ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (B : Finset (Fin n)) (i : Fin n) (W₀ : Matrix (Fin n) (Fin n) ℝ) (h : ℝ)
    (η₀ : Fin n → ℝ) : ℝ :=
  t * ∑ l : Fin n, S₀ i l * interpCavityMag u B W₀ h η₀ l ^ 2

theorem cavityP_def {n : ℕ} (u t : ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (B : Finset (Fin n)) (i : Fin n) (W₀ : Matrix (Fin n) (Fin n) ℝ) (h : ℝ)
    (η₀ : Fin n → ℝ) :
    cavityP u t S₀ B i W₀ h η₀ =
      t * ∑ l : Fin n, S₀ i l * interpCavityMag u B W₀ h η₀ l ^ 2 := by rfl

theorem continuous_cavityP {n : ℕ} (u t : ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (B : Finset (Fin n)) (h : ℝ) (i : Fin n) :
    Continuous fun p : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) ↦
      cavityP u t S₀ B i p.1 h p.2 :=
  continuous_const.mul (continuous_sum_finset _ fun l _ ↦
    continuous_const.mul ((continuous_interpCavityMag_pair u B h l).pow 2))

theorem abs_cavityP_le {n : ℕ} {u t : ℝ} (ht : 0 ≤ t)
    {S₀ : Matrix (Fin n) (Fin n) ℝ} (hS₀ : ∀ i j, 0 ≤ S₀ i j)
    (B : Finset (Fin n)) (i : Fin n) (W₀ : Matrix (Fin n) (Fin n) ℝ) (h : ℝ)
    (η₀ : Fin n → ℝ) :
    |cavityP u t S₀ B i W₀ h η₀| ≤ t * rowSumNorm S₀ := by
  dsimp only [cavityP]
  rw [abs_mul, abs_of_nonneg ht]
  refine mul_le_mul_of_nonneg_left ?_ ht
  calc |∑ l : Fin n, S₀ i l * interpCavityMag u B W₀ h η₀ l ^ 2|
      ≤ ∑ l : Fin n, |S₀ i l * interpCavityMag u B W₀ h η₀ l ^ 2| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ l : Fin n, S₀ i l := Finset.sum_le_sum fun l _ ↦ by
        rw [abs_mul, abs_of_nonneg (hS₀ i l), abs_pow]
        exact mul_le_of_le_one_right (hS₀ i l)
          (pow_le_one₀ (abs_nonneg _) (abs_interpCavityMag_le_one u B W₀ h η₀ l))
    _ ≤ rowSumNorm S₀ := sum_row_le_rowSumNorm_of_nonneg hS₀ i

theorem abs_cavityP_sub_le {n : ℕ} {u t : ℝ} (ht : 0 ≤ t)
    {S₀ : Matrix (Fin n) (Fin n) ℝ} (hS₀ : ∀ i j, 0 ≤ S₀ i j)
    (B₁ B₂ : Finset (Fin n)) (i : Fin n) (W₀ : Matrix (Fin n) (Fin n) ℝ) (h : ℝ)
    (η₀ : Fin n → ℝ) :
    |cavityP u t S₀ B₁ i W₀ h η₀ - cavityP u t S₀ B₂ i W₀ h η₀| ≤
      ∑ l : Fin n, (2 * t * S₀ i l) *
        |interpCavityMag u B₁ W₀ h η₀ l - interpCavityMag u B₂ W₀ h η₀ l| := by
  calc |cavityP u t S₀ B₁ i W₀ h η₀ - cavityP u t S₀ B₂ i W₀ h η₀|
      = |∑ l : Fin n, t * (S₀ i l * (interpCavityMag u B₁ W₀ h η₀ l ^ 2 -
          interpCavityMag u B₂ W₀ h η₀ l ^ 2))| := by
        dsimp only [cavityP]; rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun l _ ↦ by ring
    _ ≤ ∑ l : Fin n, |t * (S₀ i l * (interpCavityMag u B₁ W₀ h η₀ l ^ 2 -
          interpCavityMag u B₂ W₀ h η₀ l ^ 2))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ l : Fin n, (2 * t * S₀ i l) *
          |interpCavityMag u B₁ W₀ h η₀ l - interpCavityMag u B₂ W₀ h η₀ l| := by
        refine Finset.sum_le_sum fun l _ ↦ ?_
        rw [abs_mul, abs_mul, abs_of_nonneg ht, abs_of_nonneg (hS₀ i l),
          show interpCavityMag u B₁ W₀ h η₀ l ^ 2 - interpCavityMag u B₂ W₀ h η₀ l ^ 2 =
            (interpCavityMag u B₁ W₀ h η₀ l - interpCavityMag u B₂ W₀ h η₀ l) *
              (interpCavityMag u B₁ W₀ h η₀ l + interpCavityMag u B₂ W₀ h η₀ l) by ring,
          abs_mul]
        have hsum2 : |interpCavityMag u B₁ W₀ h η₀ l + interpCavityMag u B₂ W₀ h η₀ l| ≤ 2 :=
          (abs_add_le _ _).trans (by
            linarith [abs_interpCavityMag_le_one u B₁ W₀ h η₀ l,
              abs_interpCavityMag_le_one u B₂ W₀ h η₀ l])
        calc t * (S₀ i l * (|interpCavityMag u B₁ W₀ h η₀ l - interpCavityMag u B₂ W₀ h η₀ l| *
              |interpCavityMag u B₁ W₀ h η₀ l + interpCavityMag u B₂ W₀ h η₀ l|))
            ≤ t * (S₀ i l *
                (|interpCavityMag u B₁ W₀ h η₀ l - interpCavityMag u B₂ W₀ h η₀ l| * 2)) := by
              refine mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hsum2 (abs_nonneg _)) (hS₀ i l)) ht
          _ = _ := by ring

/-! ### Step 1 of Lemma 8: conditional variance around $p = t S m^2$ (Equation (8)) -/

theorem r12_step1_var_bound {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {K : ℕ → ℝ}
    {Cs t : ℝ} (hK : SatisfiesAssK S K Cs) (ht : SatisfiesAssHTNonneg t S) (h : ℝ) :
    ∃ C > 0, ∀ {n : ℕ} (_hn : 0 < n) {u : ℝ} (_hu : u ∈ Set.Icc (0 : ℝ) 1)
      {q : Fin n → ℝ} (_hq : ∀ r : Fin n, 0 ≤ q r)
      {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      {W : Ω → Matrix (Fin n) (Fin n) ℝ} {η : Ω → Fin n → ℝ}
      (_hI : IsInterpolatedSKField t (S n) q P W η),
      ∫ ω, ∫ σ₁, ∫ σ₂,
          normN (replicaOverlap t (S n) σ₁ σ₂ -
            fun i ↦ t * ∑ j : Fin n, S n i j * interpMag u (W ω) h (η ω) j ^ 2) ^ 2
          ∂(interpGibbsMeasure u (W ω) h (η ω))
          ∂(interpGibbsMeasure u (W ω) h (η ω)) ∂P ≤
        C / Real.sqrt (K n) := by
  classical
  obtain ⟨C_var, hC_var_pos, hvar⟩ := lemma_var hK ht h
  let C₁ : ℝ := t * Cs + C_var + 2 * Real.sqrt C_var
  refine ⟨max C₁ 4, lt_max_of_lt_right (by norm_num),
    fun {n} hn {u} hu {q} hq {Ω} _ {P} {W} {η} hI ↦ ?_⟩
  have hprob : IsProbabilityMeasure P := hI.isSKMatrix.isProbabilityMeasure
  have hS_vp := hK.isVarianceProfile hn
  have hK_pos : 0 < K n := hK.isSparsityScale.pos hn
  let p_vec (W₀ : Matrix (Fin n) (Fin n) ℝ) (η₀ : Fin n → ℝ) (i : Fin n) : ℝ :=
    cavityP u t (S n) ∅ i W₀ h η₀
  have hp_eq : ∀ W₀ η₀,
      (fun i ↦ t * ∑ j : Fin n, S n i j * interpMag u W₀ h η₀ j ^ 2) = p_vec W₀ η₀ :=
    fun W₀ η₀ ↦ funext fun i ↦ by simp [p_vec, cavityP, interpMag_eq_cavityMag_empty]
  have hp_pt : ∀ W₀ η₀ i,
      p_vec W₀ η₀ i = t * ∑ j : Fin n, S n i j * interpMag u W₀ h η₀ j ^ 2 :=
    fun W₀ η₀ i ↦ by simp [p_vec, cavityP, interpMag_eq_cavityMag_empty]
  have ht_row_le : t * rowSumNorm (S n) ≤ 1 := (mul_rowSumNorm_lt_one hK ht hn).le
  let F (W₀ : Matrix (Fin n) (Fin n) ℝ) (η₀ : Fin n → ℝ) : ℝ :=
    ∫ σ₁, ∫ σ₂, normN (replicaOverlap t (S n) σ₁ σ₂ - p_vec W₀ η₀) ^ 2
      ∂(interpGibbsMeasure u W₀ h η₀) ∂(interpGibbsMeasure u W₀ h η₀)
  have hF_bdd : ∀ W₀ η₀, |F W₀ η₀| ≤ 4 := fun W₀ η₀ ↦ by
    let μ := interpGibbsMeasure u W₀ h η₀
    have hpt : ∀ σ₁ σ₂ : Fin n → Bool,
        normN (replicaOverlap t (S n) σ₁ σ₂ - p_vec W₀ η₀) ^ 2 ≤ 4 := fun σ₁ σ₂ ↦ by
      rw [normN_sq hn, div_le_iff₀ (Nat.cast_pos.mpr hn)]
      calc ∑ i : Fin n, (replicaOverlap t (S n) σ₁ σ₂ i - p_vec W₀ η₀ i) ^ 2
          ≤ ∑ _i : Fin n, (4 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
            have hsub : |replicaOverlap t (S n) σ₁ σ₂ i - p_vec W₀ η₀ i| ≤ 2 :=
              (abs_sub _ _).trans (by
                linarith [abs_replicaOverlap_le ht.nonneg hS_vp.nonneg σ₁ σ₂ i,
                  abs_cavityP_le ht.nonneg hS_vp.nonneg (u := u) ∅ i W₀ h η₀])
            rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hsub 2).trans (by norm_num)
        _ = 4 * (n : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    rw [abs_of_nonneg (integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)]
    calc ∫ σ₁, ∫ σ₂, normN (replicaOverlap t (S n) σ₁ σ₂ - p_vec W₀ η₀) ^ 2 ∂μ ∂μ
        ≤ ∫ _σ₁, (4 : ℝ) ∂μ := integral_mono Integrable.of_finite (integrable_const 4)
          fun σ₁ ↦ (integral_mono Integrable.of_finite (integrable_const 4)
            (hpt σ₁)).trans_eq (by simp)
      _ = 4 := by simp
  have hF_int : Integrable (fun ω ↦ F (W ω) (η ω)) P := by
    refine integrable_interp_cont_bound hI ?_ hF_bdd
    have heq : (fun p : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) ↦ F p.1 p.2) =
        fun p ↦ ∑ σ₁ : Fin n → Bool, ∑ σ₂ : Fin n → Bool,
          normN (replicaOverlap t (S n) σ₁ σ₂ - p_vec p.1 p.2) ^ 2 *
            ((interpGibbsMeasure u p.1 h p.2).real {σ₁} *
              (interpGibbsMeasure u p.1 h p.2).real {σ₂}) := by
      ext p
      let μ := interpGibbsMeasure u p.1 h p.2
      change ∫ σ₁, ∫ σ₂, normN (replicaOverlap t (S n) σ₁ σ₂ - p_vec p.1 p.2) ^ 2 ∂μ ∂μ = _
      rw [integral_fintype Integrable.of_finite]
      refine Finset.sum_congr rfl fun σ₁ _ ↦ ?_
      rw [smul_eq_mul, integral_fintype Integrable.of_finite, Finset.mul_sum]
      exact Finset.sum_congr rfl fun σ₂ _ ↦ by rw [smul_eq_mul]; ring
    rw [heq]
    refine continuous_sum_finset _ fun σ₁ _ ↦ continuous_sum_finset _ fun σ₂ _ ↦ ?_
    have hn_cont : Continuous fun p : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) ↦
        normN (replicaOverlap t (S n) σ₁ σ₂ - p_vec p.1 p.2) ^ 2 := by
      simp_rw [normN_sq hn]
      exact (continuous_sum_finset _ fun i _ ↦ (continuous_const.sub
        (continuous_cavityP u t (S n) ∅ h i)).pow 2).div_const _
    exact hn_cont.mul ((continuous_interpGibbs_singleton u h σ₁).mul
      (continuous_interpGibbs_singleton u h σ₂))
  by_cases hk1 : K n ≤ 1
  · have hle4 : ∫ ω, F (W ω) (η ω) ∂P ≤ 4 :=
      (integral_mono hF_int (integrable_const 4) fun ω ↦
        (le_abs_self _).trans (hF_bdd (W ω) (η ω))).trans_eq (by simp)
    have hsq1 : Real.sqrt (K n) ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hk1
    calc ∫ ω, ∫ σ₁, ∫ σ₂, normN (replicaOverlap t (S n) σ₁ σ₂ -
            fun i ↦ t * ∑ j : Fin n, S n i j * interpMag u (W ω) h (η ω) j ^ 2) ^ 2
            ∂(interpGibbsMeasure u (W ω) h (η ω))
            ∂(interpGibbsMeasure u (W ω) h (η ω)) ∂P
        = ∫ ω, F (W ω) (η ω) ∂P := by simp_rw [hp_eq]; rfl
      _ ≤ 4 := hle4
      _ ≤ 4 / Real.sqrt (K n) := le_div_self (by positivity) (Real.sqrt_pos.mpr hK_pos) hsq1
      _ ≤ max C₁ 4 / Real.sqrt (K n) :=
          div_le_div_of_nonneg_right (le_max_right C₁ 4) (Real.sqrt_nonneg _)
  · push Not at hk1
    have hsq_le_K : Real.sqrt (K n) ≤ K n := by
      calc Real.sqrt (K n) ≤ Real.sqrt (K n ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = K n := Real.sqrt_sq hK_pos.le
    have hcov_int1 : ∀ j l : Fin n, Integrable (fun ω ↦ interpSpinCov u (W ω) h (η ω) j l) P :=
      fun j l ↦ integrable_interp_cont_bound hI (continuous_interpSpinCov_pair u h j l)
        fun W₀ η₀ ↦ abs_interpSpinCov_le_two u W₀ h η₀ j l
    have hcov_int2 : ∀ j l : Fin n,
        Integrable (fun ω ↦ interpSpinCov u (W ω) h (η ω) j l ^ 2) P := fun j l ↦
      integrable_interp_cont_bound hI ((continuous_interpSpinCov_pair u h j l).pow 2)
        (B := 4) fun W₀ η₀ ↦ by
          rw [abs_pow]
          exact (pow_le_pow_left₀ (abs_nonneg _)
            (abs_interpSpinCov_le_two u W₀ h η₀ j l) 2).trans (by norm_num)
    have hcov_prod_int : ∀ j l : Fin n, Integrable (fun ω ↦
        interpSpinCov u (W ω) h (η ω) j l * (interpSpinCov u (W ω) h (η ω) j l +
          2 * interpMag u (W ω) h (η ω) j * interpMag u (W ω) h (η ω) l)) P := fun j l ↦ by
      refine integrable_interp_cont_bound hI
        (F := fun W₀ η₀ ↦ interpSpinCov u W₀ h η₀ j l * (interpSpinCov u W₀ h η₀ j l +
          2 * interpMag u W₀ h η₀ j * interpMag u W₀ h η₀ l))
        ((continuous_interpSpinCov_pair u h j l).fun_mul
          ((continuous_interpSpinCov_pair u h j l).fun_add
            ((continuous_const.fun_mul (continuous_interpMag_pair u h j)).fun_mul
              (continuous_interpMag_pair u h l)))) (B := 8) fun W₀ η₀ ↦ ?_
      rw [abs_mul]
      have hc := abs_interpSpinCov_le_two u W₀ h η₀ j l
      have hm1 := abs_interpMag_le_one u W₀ h η₀ j
      have hm2 := abs_interpMag_le_one u W₀ h η₀ l
      have hmul2 : |2 * interpMag u W₀ h η₀ j * interpMag u W₀ h η₀ l| ≤ 2 := by
        rw [abs_mul, abs_mul, abs_of_pos two_pos]
        nlinarith [abs_nonneg (interpMag u W₀ h η₀ j), abs_nonneg (interpMag u W₀ h η₀ l)]
      calc |interpSpinCov u W₀ h η₀ j l| * |interpSpinCov u W₀ h η₀ j l +
              2 * interpMag u W₀ h η₀ j * interpMag u W₀ h η₀ l|
          ≤ 2 * (2 + 2) := mul_le_mul hc ((abs_add_le _ _).trans (add_le_add hc hmul2))
            (abs_nonneg _) (by positivity)
        _ = 8 := by norm_num
    have hcoord : ∀ (ω : Ω) (i : Fin n),
        (∫ σ₁, ∫ σ₂, (replicaOverlap t (S n) σ₁ σ₂ i - p_vec (W ω) (η ω) i) ^ 2
          ∂(interpGibbsMeasure u (W ω) h (η ω)) ∂(interpGibbsMeasure u (W ω) h (η ω))) =
        ∑ j : Fin n, ∑ l : Fin n, t ^ 2 * S n i j * S n i l *
          (interpSpinCov u (W ω) h (η ω) j l * (interpSpinCov u (W ω) h (η ω) j l +
            2 * interpMag u (W ω) h (η ω) j * interpMag u (W ω) h (η ω) l)) := by
      intro ω i
      let μ := interpGibbsMeasure u (W ω) h (η ω)
      let m (j : Fin n) : ℝ := interpMag u (W ω) h (η ω) j
      have hm_int : ∀ j : Fin n, ∫ σ, isingSpin (σ j) ∂μ = m j :=
        fun j ↦ (interpMag_apply u (W ω) h (η ω) j).symm
      have hmean_p : ∫ σ₁, ∫ σ₂, replicaOverlap t (S n) σ₁ σ₂ i ∂μ ∂μ =
          p_vec (W ω) (η ω) i := by
        have h2 : ∀ σ₁ : Fin n → Bool, ∫ σ₂, replicaOverlap t (S n) σ₁ σ₂ i ∂μ =
            t * ∑ j : Fin n, S n i j * isingSpin (σ₁ j) * m j := fun σ₁ ↦ by
          simp_rw [replicaOverlap_apply]
          rw [integral_const_mul, integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
          congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [show (fun σ₂ : Fin n → Bool ↦ S n i j * (isingSpin (σ₁ j) * isingSpin (σ₂ j))) =
              fun σ₂ ↦ (S n i j * isingSpin (σ₁ j)) * isingSpin (σ₂ j) from
              funext fun _ ↦ by ring,
            integral_const_mul, hm_int j]
        simp_rw [h2]
        rw [integral_const_mul, integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite,
          hp_pt]
        congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [show (fun σ₁ : Fin n → Bool ↦ S n i j * isingSpin (σ₁ j) * m j) =
            fun σ₁ ↦ (S n i j * m j) * isingSpin (σ₁ j) from funext fun _ ↦ by ring,
          integral_const_mul, hm_int j]
        dsimp only [m]; ring
      have hsq_exp : ∫ σ₁, ∫ σ₂, (replicaOverlap t (S n) σ₁ σ₂ i - p_vec (W ω) (η ω) i) ^ 2
            ∂μ ∂μ =
          (∫ σ₁, ∫ σ₂, replicaOverlap t (S n) σ₁ σ₂ i ^ 2 ∂μ ∂μ) - p_vec (W ω) (η ω) i ^ 2 := by
        simp_rw [sub_sq]
        have hin : ∀ σ₁ : Fin n → Bool,
            (∫ σ₂, (replicaOverlap t (S n) σ₁ σ₂ i ^ 2 -
                2 * replicaOverlap t (S n) σ₁ σ₂ i * p_vec (W ω) (η ω) i +
                p_vec (W ω) (η ω) i ^ 2) ∂μ) =
              (∫ σ₂, replicaOverlap t (S n) σ₁ σ₂ i ^ 2 ∂μ) -
                2 * p_vec (W ω) (η ω) i * (∫ σ₂, replicaOverlap t (S n) σ₁ σ₂ i ∂μ) +
                p_vec (W ω) (η ω) i ^ 2 := fun σ₁ ↦ by
          rw [integral_add Integrable.of_finite (integrable_const _),
            integral_sub Integrable.of_finite Integrable.of_finite,
            integral_const, probReal_univ, one_smul]
          congr 2
          rw [show (fun σ₂ ↦ 2 * replicaOverlap t (S n) σ₁ σ₂ i * p_vec (W ω) (η ω) i) =
              fun σ₂ ↦ (2 * p_vec (W ω) (η ω) i) * replicaOverlap t (S n) σ₁ σ₂ i from
            funext fun _ ↦ by ring, integral_const_mul]
        simp_rw [hin]
        rw [integral_add Integrable.of_finite (integrable_const _),
          integral_sub Integrable.of_finite Integrable.of_finite,
          integral_const_mul, hmean_p, integral_const, probReal_univ, one_smul]
        ring
      have hr2 : ∫ σ₁, ∫ σ₂, replicaOverlap t (S n) σ₁ σ₂ i ^ 2 ∂μ ∂μ =
          ∑ j : Fin n, ∑ l : Fin n, t ^ 2 * S n i j * S n i l *
            (∫ σ, isingSpin (σ j) * isingSpin (σ l) ∂μ) ^ 2 := by
        have hpt : ∀ σ₁ σ₂ : Fin n → Bool, replicaOverlap t (S n) σ₁ σ₂ i ^ 2 =
            ∑ j : Fin n, ∑ l : Fin n, t ^ 2 * S n i j * S n i l *
              (isingSpin (σ₁ j) * isingSpin (σ₁ l)) * (isingSpin (σ₂ j) * isingSpin (σ₂ l)) :=
          fun σ₁ σ₂ ↦ by
            simp only [replicaOverlap_apply, sq, Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
        simp_rw [hpt]
        have h2 : ∀ σ₁ : Fin n → Bool, (∫ σ₂, ∑ j : Fin n, ∑ l : Fin n,
              t ^ 2 * S n i j * S n i l * (isingSpin (σ₁ j) * isingSpin (σ₁ l)) *
              (isingSpin (σ₂ j) * isingSpin (σ₂ l)) ∂μ) =
            ∑ j : Fin n, ∑ l : Fin n, t ^ 2 * S n i j * S n i l *
              (isingSpin (σ₁ j) * isingSpin (σ₁ l)) *
              ∫ σ₂, isingSpin (σ₂ j) * isingSpin (σ₂ l) ∂μ := fun σ₁ ↦ by
          rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
          exact Finset.sum_congr rfl fun l _ ↦ integral_const_mul _ _
        simp_rw [h2]
        rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [show (fun σ₁ : Fin n → Bool ↦ t ^ 2 * S n i j * S n i l *
              (isingSpin (σ₁ j) * isingSpin (σ₁ l)) *
              ∫ σ₂, isingSpin (σ₂ j) * isingSpin (σ₂ l) ∂μ) =
            fun σ₁ ↦ (t ^ 2 * S n i j * S n i l *
              ∫ σ₂, isingSpin (σ₂ j) * isingSpin (σ₂ l) ∂μ) *
              (isingSpin (σ₁ j) * isingSpin (σ₁ l)) from funext fun _ ↦ by ring,
          integral_const_mul]; ring
      have hp2 : p_vec (W ω) (η ω) i ^ 2 =
          ∑ j : Fin n, ∑ l : Fin n, t ^ 2 * S n i j * S n i l * (m j ^ 2 * m l ^ 2) := by
        rw [hp_pt]
        simp only [sq, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
      rw [hsq_exp, hr2, hp2, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [← mul_sub]; congr 1
      have hcov : interpSpinCov u (W ω) h (η ω) j l =
          (∫ σ, isingSpin (σ j) * isingSpin (σ l) ∂μ) - m j * m l := by
        rw [interpSpinCov_apply, isingSpinCov_singleton_eq, isingExpect_def, isingExpect_def,
          isingExpect_def, ← interpGibbsMeasure_def, ← hm_int j, ← hm_int l]
      rw [hcov]; ring
    have hrow_var : ∀ i : Fin n,
        ∫ ω, (∫ σ₁, ∫ σ₂, (replicaOverlap t (S n) σ₁ σ₂ i - p_vec (W ω) (η ω) i) ^ 2
          ∂(interpGibbsMeasure u (W ω) h (η ω)) ∂(interpGibbsMeasure u (W ω) h (η ω))) ∂P ≤
        C₁ / Real.sqrt (K n) := by
      intro i
      simp_rw [hcoord]
      rw [integral_finsetSum Finset.univ fun j _ ↦
        integrable_finsetSum Finset.univ fun l _ ↦ (hcov_prod_int j l).const_mul _]
      simp_rw [integral_finsetSum Finset.univ fun l _ ↦ (hcov_prod_int _ l).const_mul _]
      let tail : ℝ := (C_var + 2 * Real.sqrt C_var) / Real.sqrt (K n)
      have htail_nn : 0 ≤ tail := by dsimp [tail]; positivity
      have hjl_bound : ∀ j l : Fin n,
          ∫ ω, t ^ 2 * S n i j * S n i l *
            (interpSpinCov u (W ω) h (η ω) j l * (interpSpinCov u (W ω) h (η ω) j l +
              2 * interpMag u (W ω) h (η ω) j * interpMag u (W ω) h (η ω) l)) ∂P ≤
          t ^ 2 * S n i j * S n i l * ((if j = l then 1 else 0) + tail) := by
        intro j l
        rw [integral_const_mul]
        refine mul_le_mul_of_nonneg_left ?_
          (mul_nonneg (mul_nonneg (sq_nonneg t) (hS_vp.nonneg i j)) (hS_vp.nonneg i l))
        by_cases hjl : j = l
        · subst hjl; simp only [↓reduceIte]
          have hdiag_le : ∀ ω, interpSpinCov u (W ω) h (η ω) j j *
              (interpSpinCov u (W ω) h (η ω) j j +
                2 * interpMag u (W ω) h (η ω) j * interpMag u (W ω) h (η ω) j) ≤ 1 := by
            intro ω
            have hself : interpSpinCov u (W ω) h (η ω) j j =
                1 - interpMag u (W ω) h (η ω) j ^ 2 := by
              rw [interpSpinCov_apply, isingSpinCov_singleton_eq, interpMag_apply,
                isingExpect_def, isingExpect_def, ← interpGibbsMeasure_def]
              have hsq1 : (fun σ : Fin n → Bool ↦ isingSpin (σ j) * isingSpin (σ j)) =
                  fun _ ↦ (1 : ℝ) := by ext σ; simpa [sq] using isingSpin_sq (σ j)
              rw [hsq1, integral_const, probReal_univ, one_smul, sq]
            rw [hself]
            have hid : (1 - interpMag u (W ω) h (η ω) j ^ 2) *
                (1 - interpMag u (W ω) h (η ω) j ^ 2 +
                  2 * interpMag u (W ω) h (η ω) j * interpMag u (W ω) h (η ω) j) =
                1 - (interpMag u (W ω) h (η ω) j ^ 2) ^ 2 := by ring
            rw [hid]; linarith [sq_nonneg (interpMag u (W ω) h (η ω) j ^ 2)]
          calc ∫ ω, interpSpinCov u (W ω) h (η ω) j j *
                  (interpSpinCov u (W ω) h (η ω) j j +
                    2 * interpMag u (W ω) h (η ω) j * interpMag u (W ω) h (η ω) j) ∂P
              ≤ ∫ _ω, (1 : ℝ) ∂P :=
                integral_mono (hcov_prod_int j j) (integrable_const 1) hdiag_le
            _ = 1 := by simp
            _ ≤ 1 + tail := le_add_of_nonneg_right htail_nn
        · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hjl h), zero_add]
          have hpt : ∀ ω, interpSpinCov u (W ω) h (η ω) j l *
              (interpSpinCov u (W ω) h (η ω) j l +
                2 * interpMag u (W ω) h (η ω) j * interpMag u (W ω) h (η ω) l) ≤
              interpSpinCov u (W ω) h (η ω) j l ^ 2 +
                2 * |interpSpinCov u (W ω) h (η ω) j l| := fun ω ↦ by
            have hid : interpSpinCov u (W ω) h (η ω) j l *
                (interpSpinCov u (W ω) h (η ω) j l +
                  2 * interpMag u (W ω) h (η ω) j * interpMag u (W ω) h (η ω) l) =
                interpSpinCov u (W ω) h (η ω) j l ^ 2 +
                  2 * (interpSpinCov u (W ω) h (η ω) j l *
                    (interpMag u (W ω) h (η ω) j * interpMag u (W ω) h (η ω) l)) := by ring
            rw [hid]
            refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))
            refine (le_abs_self _).trans ?_
            rw [abs_mul, abs_mul]
            exact mul_le_of_le_one_right (abs_nonneg _)
              ((mul_le_mul (abs_interpMag_le_one u (W ω) h (η ω) j)
                (abs_interpMag_le_one u (W ω) h (η ω) l) (abs_nonneg _) zero_le_one).trans_eq
                (one_mul 1))
          have hsq_b := hvar hn hu hq hI hjl
          have habs_b : ∫ ω, |interpSpinCov u (W ω) h (η ω) j l| ∂P ≤
              Real.sqrt C_var / Real.sqrt (K n) := by
            calc ∫ ω, |interpSpinCov u (W ω) h (η ω) j l| ∂P
                ≤ Real.sqrt (∫ ω, interpSpinCov u (W ω) h (η ω) j l ^ 2 ∂P) :=
                  integral_abs_le_sqrt_integral_sq (hcov_int1 j l) (hcov_int2 j l)
              _ ≤ Real.sqrt (C_var / K n) := Real.sqrt_le_sqrt hsq_b
              _ = Real.sqrt C_var / Real.sqrt (K n) := Real.sqrt_div hC_var_pos.le (K n)
          have hsq_b' : ∫ ω, interpSpinCov u (W ω) h (η ω) j l ^ 2 ∂P ≤
              C_var / Real.sqrt (K n) :=
            hsq_b.trans
              (div_le_div_of_nonneg_left hC_var_pos.le (Real.sqrt_pos.mpr hK_pos) hsq_le_K)
          calc ∫ ω, interpSpinCov u (W ω) h (η ω) j l *
                  (interpSpinCov u (W ω) h (η ω) j l +
                    2 * interpMag u (W ω) h (η ω) j * interpMag u (W ω) h (η ω) l) ∂P
              ≤ ∫ ω, (interpSpinCov u (W ω) h (η ω) j l ^ 2 +
                  2 * |interpSpinCov u (W ω) h (η ω) j l|) ∂P :=
                integral_mono (hcov_prod_int j l)
                  ((hcov_int2 j l).add ((hcov_int1 j l).abs.const_mul 2)) hpt
            _ = (∫ ω, interpSpinCov u (W ω) h (η ω) j l ^ 2 ∂P) +
                  2 * (∫ ω, |interpSpinCov u (W ω) h (η ω) j l| ∂P) := by
                rw [integral_add (hcov_int2 j l) ((hcov_int1 j l).abs.const_mul 2),
                  integral_const_mul]
            _ ≤ C_var / Real.sqrt (K n) + 2 * (Real.sqrt C_var / Real.sqrt (K n)) :=
                add_le_add hsq_b' (mul_le_mul_of_nonneg_left habs_b (by positivity))
            _ = tail := by simp only [tail]; ring
      have hrow_sum : ∑ j : Fin n, t * S n i j ≤ 1 := by
        rw [← Finset.mul_sum]
        exact (mul_le_mul_of_nonneg_left (sum_row_le_rowSumNorm_of_nonneg hS_vp.nonneg i)
          ht.nonneg).trans ht_row_le
      have hrow0 : 0 ≤ ∑ j : Fin n, t * S n i j :=
        Finset.sum_nonneg fun j _ ↦ mul_nonneg ht.nonneg (hS_vp.nonneg i j)
      calc ∑ j : Fin n, ∑ l : Fin n, ∫ ω, t ^ 2 * S n i j * S n i l *
              (interpSpinCov u (W ω) h (η ω) j l * (interpSpinCov u (W ω) h (η ω) j l +
                2 * interpMag u (W ω) h (η ω) j * interpMag u (W ω) h (η ω) l)) ∂P
          ≤ ∑ j : Fin n, ∑ l : Fin n,
              t ^ 2 * S n i j * S n i l * ((if j = l then 1 else 0) + tail) :=
            Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun l _ ↦ hjl_bound j l
        _ = (∑ j : Fin n, (t * S n i j) * (t * S n i j)) +
              (∑ j : Fin n, t * S n i j) * (∑ l : Fin n, t * S n i l) * tail := by
            simp_rw [mul_add, Finset.sum_add_distrib]
            congr 1
            · refine Finset.sum_congr rfl fun j _ ↦ ?_
              simp only [mul_ite, mul_zero, mul_one, Finset.sum_ite_eq, Finset.mem_univ,
                ↓reduceIte]
              ring
            · rw [Finset.sum_mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun l _ ↦ by ring
        _ ≤ (∑ j : Fin n, (t * Cs / Real.sqrt (K n)) * (t * S n i j)) + 1 * tail := by
            refine add_le_add (Finset.sum_le_sum fun j _ ↦ ?_)
              (mul_le_mul_of_nonneg_right
                ((mul_le_mul hrow_sum hrow_sum hrow0 zero_le_one).trans_eq (one_mul 1))
                htail_nn)
            have hS_le : t * S n i j ≤ t * Cs / Real.sqrt (K n) :=
              ((mul_le_mul_of_nonneg_left (hK.entry_le hn i j) ht.nonneg).trans_eq
                (by ring)).trans (div_le_div_of_nonneg_left
                  (mul_nonneg ht.nonneg hK.cs_pos.le) (Real.sqrt_pos.mpr hK_pos) hsq_le_K)
            exact mul_le_mul_of_nonneg_right hS_le (mul_nonneg ht.nonneg (hS_vp.nonneg i j))
        _ = (t * Cs / Real.sqrt (K n)) * (∑ j : Fin n, t * S n i j) + tail := by
            rw [← Finset.mul_sum, one_mul]
        _ ≤ (t * Cs / Real.sqrt (K n)) * 1 + tail :=
            add_le_add (mul_le_mul_of_nonneg_left hrow_sum
              (div_nonneg (mul_nonneg ht.nonneg hK.cs_pos.le) (Real.sqrt_nonneg _))) le_rfl
        _ = C₁ / Real.sqrt (K n) := by simp only [C₁, tail]; ring
    have hF_eq : ∀ ω, F (W ω) (η ω) = (n : ℝ)⁻¹ * ∑ i : Fin n,
        ∫ σ₁, ∫ σ₂, (replicaOverlap t (S n) σ₁ σ₂ i - p_vec (W ω) (η ω) i) ^ 2
          ∂(interpGibbsMeasure u (W ω) h (η ω))
          ∂(interpGibbsMeasure u (W ω) h (η ω)) := fun ω ↦ by
      let μ := interpGibbsMeasure u (W ω) h (η ω)
      have h1 : ∀ σ₁ : Fin n → Bool,
          (∫ σ₂, normN (replicaOverlap t (S n) σ₁ σ₂ - p_vec (W ω) (η ω)) ^ 2 ∂μ) =
          (n : ℝ)⁻¹ * ∑ i : Fin n,
            ∫ σ₂, (replicaOverlap t (S n) σ₁ σ₂ i - p_vec (W ω) (η ω) i) ^ 2 ∂μ := fun σ₁ ↦ by
        simp_rw [normN_sq hn, div_eq_inv_mul, Pi.sub_apply]
        rw [integral_const_mul, integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
      dsimp only [F]
      change ∫ σ₁, (∫ σ₂, normN (replicaOverlap t (S n) σ₁ σ₂ -
        p_vec (W ω) (η ω)) ^ 2 ∂μ) ∂μ = _
      simp_rw [h1]
      rw [integral_const_mul, integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
    have hrow_int : ∀ i : Fin n, Integrable (fun ω ↦
        ∫ σ₁, ∫ σ₂, (replicaOverlap t (S n) σ₁ σ₂ i - p_vec (W ω) (η ω) i) ^ 2
          ∂(interpGibbsMeasure u (W ω) h (η ω))
          ∂(interpGibbsMeasure u (W ω) h (η ω))) P := fun i ↦ by
      simp_rw [hcoord]
      exact integrable_finsetSum Finset.univ fun j _ ↦
        integrable_finsetSum Finset.univ fun l _ ↦ (hcov_prod_int j l).const_mul _
    simp_rw [hp_eq]
    change ∫ ω, F (W ω) (η ω) ∂P ≤ _
    simp_rw [hF_eq]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hrow_int i]
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    calc (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, ∫ σ₁, ∫ σ₂,
            (replicaOverlap t (S n) σ₁ σ₂ i - p_vec (W ω) (η ω) i) ^ 2
              ∂(interpGibbsMeasure u (W ω) h (η ω))
              ∂(interpGibbsMeasure u (W ω) h (η ω)) ∂P
        ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, C₁ / Real.sqrt (K n) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hrow_var i) (by positivity)
      _ = C₁ / Real.sqrt (K n) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← mul_assoc, inv_mul_cancel₀ hn'.ne', one_mul]
      _ ≤ max C₁ 4 / Real.sqrt (K n) :=
          div_le_div_of_nonneg_right (le_max_left C₁ 4) (Real.sqrt_nonneg _)

/-! ### Step 2: Gaussian conditioning infrastructure and one-site bound (Equation (10)) -/

theorem measurable_canonicalPair {n : ℕ} (t : ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (q : Fin n → ℝ) :
    Measurable fun z : UpperTriIdx n ⊕ Fin n → ℝ ↦
      (canonicalSKMatrix t S₀ (fun e ↦ z (Sum.inl e)),
        canonicalSKField q (fun k ↦ z (Sum.inr k))) :=
  ((measurable_canonicalSKMatrix t S₀).comp (measurable_pi_iff.mpr fun e ↦
      measurable_pi_apply (Sum.inl e))).prodMk
    ((measurable_canonicalSKField q).comp (measurable_pi_iff.mpr fun k ↦
      measurable_pi_apply (Sum.inr k)))

theorem integrable_all_cont_bound {n : ℕ} (t : ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (q : Fin n → ℝ) {F : Matrix (Fin n) (Fin n) ℝ → (Fin n → ℝ) → ℝ}
    (hcont : Continuous fun p : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) ↦ F p.1 p.2)
    {B : ℝ} (hbdd : ∀ W₀ η₀, |F W₀ η₀| ≤ B) :
    Integrable (fun z : UpperTriIdx n ⊕ Fin n → ℝ ↦
        F (canonicalSKMatrix t S₀ (fun e ↦ z (Sum.inl e)))
          (canonicalSKField q (fun k ↦ z (Sum.inr k))))
      (Measure.pi fun _ : UpperTriIdx n ⊕ Fin n ↦ gaussianReal 0 1) :=
  Integrable.of_bound
    (hcont.measurable.comp (measurable_canonicalPair t S₀ q)).aestronglyMeasurable B
    (Filter.Eventually.of_forall fun z ↦ by rw [Real.norm_eq_abs]; exact hbdd _ _)

theorem integral_eq_all_of_interpolated {n : ℕ} {t : ℝ}
    {S₀ : Matrix (Fin n) (Fin n) ℝ} (ht : 0 ≤ t) (hS₀ : IsVarianceProfile S₀)
    {q : Fin n → ℝ} (hq : ∀ r : Fin n, 0 ≤ q r)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Ω → Matrix (Fin n) (Fin n) ℝ} {η : Ω → Fin n → ℝ}
    (hI : IsInterpolatedSKField t S₀ q P W η)
    {F : Matrix (Fin n) (Fin n) ℝ → (Fin n → ℝ) → ℝ}
    (hF_cont : Continuous fun p : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) ↦ F p.1 p.2) :
    ∫ ω, F (W ω) (η ω) ∂P =
      ∫ z : UpperTriIdx n ⊕ Fin n → ℝ,
        F (canonicalSKMatrix t S₀ (fun r ↦ z (Sum.inl r)))
          (canonicalSKField q (fun i ↦ z (Sum.inr i)))
        ∂(Measure.pi fun _ : UpperTriIdx n ⊕ Fin n ↦ gaussianReal 0 1) := by
  have hlaw := hI.hasLaw_canonical ht hS₀ hq
  let Φ : (UpperTriIdx n → ℝ) × (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) :=
    Prod.map (canonicalSKMatrix t S₀) (canonicalSKField q)
  have hΦ_meas : Measurable Φ :=
    (measurable_canonicalSKMatrix t S₀).prodMap (measurable_canonicalSKField q)
  let Fp : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) → ℝ := fun p ↦ F p.1 p.2
  let e_sum := MeasurableEquiv.sumPiEquivProdPi (fun _ : UpperTriIdx n ⊕ Fin n ↦ ℝ)
  have hmp_sum : MeasurePreserving e_sum
      (Measure.pi fun _ : UpperTriIdx n ⊕ Fin n ↦ gaussianReal 0 1)
      ((stdUpperGaussianMeasure n).prod (stdFieldGaussianMeasure n)) := by
    rw [stdUpperGaussianMeasure_def, stdFieldGaussianMeasure_def]
    exact measurePreserving_sumPiEquivProdPi (fun _ : UpperTriIdx n ⊕ Fin n ↦ gaussianReal 0 1)
  have h1 : ∫ ω, (Fp ∘ fun ω' ↦ (W ω', η ω')) ω ∂P = ∫ p, Fp p ∂Measure.map Φ
      ((stdUpperGaussianMeasure n).prod (stdFieldGaussianMeasure n)) :=
    hlaw.integral_comp hF_cont.measurable.aestronglyMeasurable
  change ∫ ω, (Fp ∘ fun ω' ↦ (W ω', η ω')) ω ∂P = _
  rw [h1, integral_map hΦ_meas.aemeasurable hF_cont.measurable.aestronglyMeasurable]
  change ∫ p, (Fp ∘ Φ) p ∂((stdUpperGaussianMeasure n).prod (stdFieldGaussianMeasure n)) = _
  rw [← hmp_sum.integral_comp' (Fp ∘ Φ)]
  rfl

/-- Map from `Option (ComplIdx B)` to row coordinates associated with site `i ∈ B` in the
joint Gaussian index space `UpperTriIdx n ⊕ Fin n`. -/
def siteRowMap {n : ℕ} {B : Finset (Fin n)} {i : Fin n} (hiB : i ∈ B) :
    Option (ComplIdx B) → UpperTriIdx n ⊕ Fin n
  | none => Sum.inr i
  | some k => Sum.inl (upperIdxPair (fun h : k.1 = i ↦ k.2 (h ▸ hiB)))

@[simp]
theorem siteRowMap_none {n : ℕ} {B : Finset (Fin n)} {i : Fin n} (hiB : i ∈ B) :
    siteRowMap hiB none = Sum.inr i := by rfl

@[simp]
theorem siteRowMap_some {n : ℕ} {B : Finset (Fin n)} {i : Fin n} (hiB : i ∈ B)
    (k : ComplIdx B) :
    siteRowMap hiB (some k) = Sum.inl (upperIdxPair (fun h : k.1 = i ↦ k.2 (h ▸ hiB))) := by
  rfl

theorem siteRowMap_injective {n : ℕ} {B : Finset (Fin n)} {i : Fin n} (hiB : i ∈ B) :
    Function.Injective (siteRowMap hiB) := by
  intro x y hxy
  rcases x with _ | k₁ <;> rcases y with _ | k₂
  · rfl
  · simp only [siteRowMap_none, siteRowMap_some] at hxy; cases hxy
  · simp only [siteRowMap_none, siteRowMap_some] at hxy; cases hxy
  · simp only [siteRowMap_some, Sum.inl.injEq] at hxy
    rcases (upperIdxPair_eq_iff _ _).mp hxy with ⟨h, _⟩ | ⟨h, _⟩
    · exact congrArg some (Subtype.ext h)
    · exact False.elim (k₁.2 (h ▸ hiB))

/-- Predicate selecting coordinates in `UpperTriIdx n ⊕ Fin n` belonging to site `i`'s
row-and-field block (`siteRowMap hiB`). -/
def siteRowPred {n : ℕ} {B : Finset (Fin n)} {i : Fin n} (hiB : i ∈ B)
    (x : UpperTriIdx n ⊕ Fin n) : Prop :=
  x ∈ Set.range (siteRowMap hiB)

theorem siteRowPred_iff {n : ℕ} {B : Finset (Fin n)} {i : Fin n} (hiB : i ∈ B)
    (x : UpperTriIdx n ⊕ Fin n) :
    siteRowPred hiB x ↔ x ∈ Set.range (siteRowMap hiB) := by rfl

theorem siteRowPred_map {n : ℕ} {B : Finset (Fin n)} {i : Fin n} (hiB : i ∈ B)
    (y : Option (ComplIdx B)) :
    siteRowPred hiB (siteRowMap hiB y) := ⟨y, rfl⟩

/-- Equivalence identifying the `siteRowPred hiB` coordinate subtype with
`Option (ComplIdx B)`. -/
noncomputable def siteRowEquiv {n : ℕ} {B : Finset (Fin n)} {i : Fin n} (hiB : i ∈ B) :
    {x : UpperTriIdx n ⊕ Fin n // siteRowPred hiB x} ≃ Option (ComplIdx B) :=
  (Equiv.subtypeEquivRight (siteRowPred_iff hiB)).trans
    (Equiv.ofInjective (siteRowMap hiB) (siteRowMap_injective hiB)).symm

theorem siteRowEquiv_symm_val {n : ℕ} {B : Finset (Fin n)} {i : Fin n} (hiB : i ∈ B)
    (y : Option (ComplIdx B)) :
    ((siteRowEquiv hiB).symm y).1 = siteRowMap hiB y := by
  have heq : (siteRowEquiv hiB).symm y = ⟨siteRowMap hiB y, siteRowPred_map hiB y⟩ := by
    rw [Equiv.symm_apply_eq, siteRowEquiv, Equiv.trans_apply, Equiv.subtypeEquivRight_apply]
    change y = (Equiv.ofInjective (siteRowMap hiB) (siteRowMap_injective hiB)).symm
      ⟨siteRowMap hiB y, ⟨y, rfl⟩⟩
    rw [← Equiv.ofInjective_apply (siteRowMap hiB) (siteRowMap_injective hiB) y,
      Equiv.symm_apply_apply]
  exact congrArg Subtype.val heq

theorem siteRowPred_disjoint {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (hiB : i ∈ ({i, j} : Finset (Fin n))) (hjB : j ∈ ({i, j} : Finset (Fin n)))
    {x : UpperTriIdx n ⊕ Fin n} (hx : siteRowPred hiB x) :
    ¬ siteRowPred hjB x := by
  rintro ⟨y₂, hy₂⟩
  rcases hx with ⟨y₁, hy₁⟩
  have hy : siteRowMap hiB y₁ = siteRowMap hjB y₂ := hy₁.trans hy₂.symm
  rcases y₁ with _ | k₁ <;> rcases y₂ with _ | k₂
  · simp only [siteRowMap_none, Sum.inr.injEq] at hy; exact hij hy
  · simp only [siteRowMap_none, siteRowMap_some] at hy; cases hy
  · simp only [siteRowMap_none, siteRowMap_some] at hy; cases hy
  · simp only [siteRowMap_some, Sum.inl.injEq] at hy
    rcases (upperIdxPair_eq_iff _ _).mp hy with ⟨_, hji⟩ | ⟨hkj, _⟩
    · exact hij hji
    · exact k₁.2 (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr hkj)))

theorem not_siteRowPred_of_notMem {n : ℕ} {B : Finset (Fin n)} {i : Fin n} (hiB : i ∈ B) :
    (∀ {a b : Fin n}, a ∉ B → b ∉ B → (hab : a ≠ b) →
      ¬ siteRowPred hiB (Sum.inl (upperIdxPair hab))) ∧
    (∀ a : Fin n, a ∉ B → ¬ siteRowPred hiB (Sum.inr a)) := by
  refine ⟨fun {a b} ha hb hab ⟨y, hy⟩ ↦ ?_, fun a ha ⟨y, hy⟩ ↦ ?_⟩
  · rcases y with _ | k
    · simp only [siteRowMap_none] at hy; cases hy
    · simp only [siteRowMap_some, Sum.inl.injEq] at hy
      rcases (upperIdxPair_eq_iff _ _).mp hy with ⟨_, hib⟩ | ⟨_, hia⟩
      · exact hb (hib ▸ hiB)
      · exact ha (hia ▸ hiB)
  · rcases y with _ | k
    · simp only [siteRowMap_none, Sum.inr.injEq] at hy; exact ha (hy ▸ hiB)
    · simp only [siteRowMap_some] at hy; cases hy

theorem interpCavityMag_invariant_compl {n : ℕ} (u t : ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (hS₀ : S₀.IsSymm) (h : ℝ) (q : Fin n → ℝ) (B : Finset (Fin n))
    {z z' : UpperTriIdx n ⊕ Fin n → ℝ}
    (h_inl : ∀ {a b : Fin n}, a ∉ B → b ∉ B → (hab : a ≠ b) →
      z (Sum.inl (upperIdxPair hab)) = z' (Sum.inl (upperIdxPair hab)))
    (h_inr : ∀ a : Fin n, a ∉ B → z (Sum.inr a) = z' (Sum.inr a)) (r : Fin n) :
    interpCavityMag u B (canonicalSKMatrix t S₀ (fun e ↦ z (Sum.inl e))) h
        (canonicalSKField q (fun k ↦ z (Sum.inr k))) r =
      interpCavityMag u B (canonicalSKMatrix t S₀ (fun e ↦ z' (Sum.inl e))) h
        (canonicalSKField q (fun k ↦ z' (Sum.inr k))) r := by
  by_cases hr : r ∈ B
  · simp [hr]
  · rw [interpCavityMag_eq_reduced u _ h _ hr, interpCavityMag_eq_reduced u _ h _ hr]
    have hJ : reducedCoupling u B (canonicalSKMatrix t S₀ (fun e ↦ z (Sum.inl e))) =
        reducedCoupling u B (canonicalSKMatrix t S₀ (fun e ↦ z' (Sum.inl e))) := by
      ext a b; simp only [reducedCoupling_apply]
      rcases eq_or_ne a.1 b.1 with heq | hab
      · simp [heq]
      · rw [canonicalSKMatrix_apply_ne t hS₀ _ hab, canonicalSKMatrix_apply_ne t hS₀ _ hab,
          h_inl a.2 b.2 hab]
    have hb : reducedField u B h (canonicalSKField q (fun k ↦ z (Sum.inr k))) =
        reducedField u B h (canonicalSKField q (fun k ↦ z' (Sum.inr k))) := by
      ext a; simp only [reducedField_apply, canonicalSKField_apply, h_inr a.1 a.2]
    rw [reducedGibbsMeasure_def, reducedGibbsMeasure_def, hJ, hb]

theorem r12_canonical_one_site_expect {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {K : ℕ → ℝ}
    {Cs t : ℝ} (hK : SatisfiesAssK S K Cs) (ht : SatisfiesAssHTNonneg t S) (h : ℝ) :
    ∃ C > 0, ∀ {n : ℕ} (_hn : 0 < n) {u : ℝ} (_hu : u ∈ Set.Icc (0 : ℝ) 1)
      {q : Fin n → ℝ} (_hq : ∀ r : Fin n, 0 ≤ q r)
      {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      {W : Ω → Matrix (Fin n) (Fin n) ℝ} {η : Ω → Fin n → ℝ}
      (_hI : IsInterpolatedSKField t (S n) q P W η) (i : Fin n),
      |∫ ω, interpMag u (W ω) h (η ω) i ^ 2 ∂P -
        ∫ ω, skOverlapFun h (u * (t * ∑ j : Fin n, S n i j *
            interpMag u (W ω) h (η ω) j ^ 2) + (1 - u) * q i) ∂P| ≤
        C / Real.sqrt (K n) := by
  classical
  obtain ⟨C_pre, hC_pre_pos, hpre⟩ := lemma_preTAP hK ht h
  obtain ⟨C_rem, hC_rem_pos, hrem⟩ := lemma_preTAP_remove hK ht h
  refine ⟨2 * Real.sqrt C_pre + 2 * Real.sqrt C_rem, by positivity,
    fun {n} hn {u} hu {q} hq {Ω} _ {P} {W} {η} hI i ↦ ?_⟩
  have hprob : IsProbabilityMeasure P := hI.isSKMatrix.isProbabilityMeasure
  have hS_vp := hK.isVarianceProfile hn
  let T_i (W₀ : Matrix (Fin n) (Fin n) ℝ) (η₀ : Fin n → ℝ) : ℝ := cavityT u {i} i W₀ h η₀
  let p_cav (W₀ : Matrix (Fin n) (Fin n) ℝ) (η₀ : Fin n → ℝ) : ℝ :=
    cavityP u t (S n) {i} i W₀ h η₀
  let p_full (W₀ : Matrix (Fin n) (Fin n) ℝ) (η₀ : Fin n → ℝ) : ℝ :=
    cavityP u t (S n) ∅ i W₀ h η₀
  have hT_cont : Continuous fun p : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) ↦ T_i p.1 p.2 :=
    continuous_cavityT u {i} h i
  have hg_cav_cont : Continuous fun p : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) ↦
      skOverlapFun h (u * p_cav p.1 p.2 + (1 - u) * q i) :=
    (continuous_skOverlapFun h).comp
      ((continuous_const.mul (continuous_cavityP u t (S n) {i} h i)).add continuous_const)
  have hg_full_cont : Continuous fun p : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) ↦
      skOverlapFun h (u * p_full p.1 p.2 + (1 - u) * q i) :=
    (continuous_skOverlapFun h).comp
      ((continuous_const.mul (continuous_cavityP u t (S n) ∅ h i)).add continuous_const)
  have hm_int : Integrable (fun ω ↦ interpMag u (W ω) h (η ω) i ^ 2) P :=
    integrable_interp_cont_bound hI ((continuous_interpMag_pair u h i).pow 2) (B := 1)
      fun W₀ η₀ ↦ by
        rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (abs_interpMag_le_one u W₀ h η₀ i)
  have hT_int : Integrable (fun ω ↦ T_i (W ω) (η ω) ^ 2) P :=
    integrable_interp_cont_bound hI (hT_cont.pow 2) (B := 1) fun W₀ η₀ ↦ by
      rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (abs_cavityT_le_one u {i} i W₀ h η₀)
  have hdiff_int1 : Integrable (fun ω ↦ interpMag u (W ω) h (η ω) i - T_i (W ω) (η ω)) P :=
    integrable_interp_cont_bound hI (F := fun W₀ η₀ ↦ interpMag u W₀ h η₀ i - T_i W₀ η₀)
      ((continuous_interpMag_pair u h i).fun_sub hT_cont) (B := 2) fun W₀ η₀ ↦
      (abs_sub _ _).trans (by
        linarith [abs_interpMag_le_one u W₀ h η₀ i, abs_cavityT_le_one u {i} i W₀ h η₀])
  have hstep1 : |∫ ω, interpMag u (W ω) h (η ω) i ^ 2 ∂P - ∫ ω, T_i (W ω) (η ω) ^ 2 ∂P| ≤
      2 * Real.sqrt C_pre / Real.sqrt (K n) := by
    rw [← integral_sub hm_int hT_int]
    calc |∫ ω, (interpMag u (W ω) h (η ω) i ^ 2 - T_i (W ω) (η ω) ^ 2) ∂P|
        ≤ ∫ ω, |interpMag u (W ω) h (η ω) i ^ 2 - T_i (W ω) (η ω) ^ 2| ∂P :=
          abs_integral_le_integral_abs
      _ ≤ ∫ ω, 2 * |interpMag u (W ω) h (η ω) i - T_i (W ω) (η ω)| ∂P := by
          refine integral_mono (hm_int.sub hT_int).abs (hdiff_int1.abs.const_mul 2) fun ω ↦ ?_
          rw [show interpMag u (W ω) h (η ω) i ^ 2 - T_i (W ω) (η ω) ^ 2 =
              (interpMag u (W ω) h (η ω) i - T_i (W ω) (η ω)) *
                (interpMag u (W ω) h (η ω) i + T_i (W ω) (η ω)) by ring, abs_mul]
          have hsum2 : |interpMag u (W ω) h (η ω) i + T_i (W ω) (η ω)| ≤ 2 :=
            (abs_add_le _ _).trans (by
              linarith [abs_interpMag_le_one u (W ω) h (η ω) i,
                abs_cavityT_le_one u {i} i (W ω) h (η ω)])
          calc _ ≤ |interpMag u (W ω) h (η ω) i - T_i (W ω) (η ω)| * 2 :=
                mul_le_mul_of_nonneg_left hsum2 (abs_nonneg _)
            _ = _ := by ring
      _ = 2 * ∫ ω, |interpMag u (W ω) h (η ω) i - T_i (W ω) (η ω)| ∂P := integral_const_mul _ _
      _ ≤ 2 * (Real.sqrt C_pre / Real.sqrt (K n)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact integral_abs_sub_le_sqrt_of_cont hI (continuous_interpMag_pair u h i) hT_cont
            zero_le_one (fun W₀ η₀ ↦ abs_interpMag_le_one u W₀ h η₀ i)
            (fun W₀ η₀ ↦ abs_cavityT_le_one u {i} i W₀ h η₀) hC_pre_pos.le (hpre hn hu hq hI i)
      _ = 2 * Real.sqrt C_pre / Real.sqrt (K n) := by ring
  have hstep2 : ∫ ω, T_i (W ω) (η ω) ^ 2 ∂P =
      ∫ ω, skOverlapFun h (u * p_cav (W ω) (η ω) + (1 - u) * q i) ∂P := by
    rw [integral_eq_all_of_interpolated ht.nonneg hS_vp hq hI
        (F := fun W₀ η₀ ↦ T_i W₀ η₀ ^ 2) (hT_cont.pow 2),
      integral_eq_all_of_interpolated ht.nonneg hS_vp hq hI
        (F := fun W₀ η₀ ↦ skOverlapFun h (u * p_cav W₀ η₀ + (1 - u) * q i)) hg_cav_cont]
    let μ_all := Measure.pi fun _ : UpperTriIdx n ⊕ Fin n ↦ gaussianReal 0 1
    have hi_mem : i ∈ ({i} : Finset (Fin n)) := Finset.mem_singleton_self i
    let p_pred := siteRowPred hi_mem
    let e_p := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : UpperTriIdx n ⊕ Fin n ↦ ℝ) p_pred
    let μ_in := Measure.pi fun _ : {x // p_pred x} ↦ gaussianReal 0 1
    let μ_out := Measure.pi fun _ : {x // ¬ p_pred x} ↦ gaussianReal 0 1
    have hmp_p : MeasurePreserving e_p μ_all (μ_in.prod μ_out) :=
      measurePreserving_piEquivPiSubtypeProd (fun _ : UpperTriIdx n ⊕ Fin n ↦ gaussianReal 0 1)
        p_pred
    let F_L (z : UpperTriIdx n ⊕ Fin n → ℝ) : ℝ :=
      T_i (canonicalSKMatrix t (S n) (fun e ↦ z (Sum.inl e)))
        (canonicalSKField q (fun k ↦ z (Sum.inr k))) ^ 2
    let F_R (z : UpperTriIdx n ⊕ Fin n → ℝ) : ℝ :=
      skOverlapFun h (u * p_cav (canonicalSKMatrix t (S n) (fun e ↦ z (Sum.inl e)))
        (canonicalSKField q (fun k ↦ z (Sum.inr k))) + (1 - u) * q i)
    have hFL_int : Integrable (fun p ↦ F_L (e_p.symm p)) (μ_in.prod μ_out) :=
      (hmp_p.symm e_p).integrable_comp_of_integrable
        (integrable_all_cont_bound t (S n) q (F := fun W₀ η₀ ↦ T_i W₀ η₀ ^ 2)
          (hT_cont.pow 2) (B := 1) fun W₀ η₀ ↦ by
            rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (abs_cavityT_le_one u {i} i W₀ h η₀))
    have hFR_int : Integrable (fun p ↦ F_R (e_p.symm p)) (μ_in.prod μ_out) :=
      (hmp_p.symm e_p).integrable_comp_of_integrable
        (integrable_all_cont_bound t (S n) q
          (F := fun W₀ η₀ ↦ skOverlapFun h (u * p_cav W₀ η₀ + (1 - u) * q i))
          hg_cav_cont (B := 1) fun _ _ ↦ by
            rw [abs_of_nonneg (skOverlapFun_nonneg _ _)]; exact skOverlapFun_le_one _ _)
    rw [← (hmp_p.symm e_p).integral_comp' F_L, ← (hmp_p.symm e_p).integral_comp' F_R,
      integral_prod_symm _ hFL_int, integral_prod_symm _ hFR_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z_out ↦ ?_)
    let z0 := e_p.symm (0, z_out)
    have hagree : ∀ z_in : {x // p_pred x} → ℝ, ∀ x, ¬ p_pred x →
        e_p.symm (z_in, z_out) x = z0 x := fun z_in x hx ↦ by
      dsimp only [z0, e_p]
      simp only [MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, hx, ↓reduceDIte]
    have h_in : ∀ (z_in : {x // p_pred x} → ℝ) (y : {x // p_pred x}),
        e_p.symm (z_in, z_out) y.1 = z_in y := fun z_in y ↦ by
      dsimp only [e_p]
      simp only [MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, y.2, ↓reduceDIte]
    let eq_i := siteRowEquiv hi_mem
    let m_val : ComplIdx ({i} : Finset (Fin n)) → ℝ := fun l ↦
      interpCavityMag u {i} (canonicalSKMatrix t (S n) (fun e ↦ z0 (Sum.inl e))) h
        (canonicalSKField q (fun k ↦ z0 (Sum.inr k))) l.1
    let coeff : {x // p_pred x} → ℝ := fun x ↦ match eq_i x with
      | none => Real.sqrt (1 - u) * Real.sqrt (q i)
      | some l => Real.sqrt u * Real.sqrt (t * S n i l.1) * m_val l
    have hinv_m : ∀ z_in r,
        interpCavityMag u {i}
            (canonicalSKMatrix t (S n) (fun e ↦ e_p.symm (z_in, z_out) (Sum.inl e))) h
            (canonicalSKField q (fun k ↦ e_p.symm (z_in, z_out) (Sum.inr k))) r =
          interpCavityMag u {i} (canonicalSKMatrix t (S n) (fun e ↦ z0 (Sum.inl e))) h
            (canonicalSKField q (fun k ↦ z0 (Sum.inr k))) r := fun z_in r ↦
      interpCavityMag_invariant_compl u t (S n) hS_vp.isSymm h q {i}
        (fun ha hb hab ↦ hagree z_in _ ((not_siteRowPred_of_notMem hi_mem).1 ha hb hab))
        (fun a ha ↦ hagree z_in _ ((not_siteRowPred_of_notMem hi_mem).2 a ha)) r
    have hFL_eq : ∀ z_in : {x // p_pred x} → ℝ,
        F_L (e_p.symm (z_in, z_out)) =
          skTanh h (∑ x : {x // p_pred x}, coeff x * z_in x) ^ 2 := by
      intro z_in
      dsimp only [F_L, T_i, cavityT]
      congr 2
      have hsum_compl : ∑ l : Fin n,
            canonicalSKMatrix t (S n) (fun e ↦ e_p.symm (z_in, z_out) (Sum.inl e)) i l *
              interpCavityMag u {i}
                (canonicalSKMatrix t (S n) (fun e ↦ e_p.symm (z_in, z_out) (Sum.inl e))) h
                (canonicalSKField q (fun k ↦ e_p.symm (z_in, z_out) (Sum.inr k))) l =
          ∑ l : ComplIdx ({i} : Finset (Fin n)),
            Real.sqrt (t * S n i l.1) * m_val l * z_in (eq_i.symm (some l)) := by
        rw [← Fintype.sum_subtype_add_sum_subtype (fun l : Fin n ↦ l ∉ ({i} : Finset (Fin n)))]
        have hzero : ∑ l : {l : Fin n // ¬ l ∉ ({i} : Finset (Fin n))},
            canonicalSKMatrix t (S n) (fun e ↦ e_p.symm (z_in, z_out) (Sum.inl e)) i l.1 *
              interpCavityMag u {i}
                (canonicalSKMatrix t (S n) (fun e ↦ e_p.symm (z_in, z_out) (Sum.inl e))) h
                (canonicalSKField q (fun k ↦ e_p.symm (z_in, z_out) (Sum.inr k))) l.1 = 0 :=
          Finset.sum_eq_zero fun l _ ↦ by
            rw [interpCavityMag_of_mem u _ h _ (Decidable.not_not.mp l.2), mul_zero]
        rw [hzero, add_zero]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        have hli : l.1 ≠ i := fun h ↦ l.2 (Finset.mem_singleton.mpr h)
        rw [hinv_m z_in l.1, canonicalSKMatrix_apply_ne t hS_vp.isSymm _ hli.symm,
          upperIdxPair_symm hli]
        have hs : (eq_i.symm (some l)).1 = Sum.inl (upperIdxPair hli) :=
          (siteRowEquiv_symm_val hi_mem (some l)).trans (siteRowMap_some hi_mem l)
        have hcoord : e_p.symm (z_in, z_out) (Sum.inl (upperIdxPair hli)) =
            z_in (eq_i.symm (some l)) := by
          rw [← hs]; exact h_in z_in (eq_i.symm (some l))
        rw [hcoord]; dsimp only [m_val]; ring
      have hxi : canonicalSKField q (fun k ↦ e_p.symm (z_in, z_out) (Sum.inr k)) i =
          Real.sqrt (q i) * z_in (eq_i.symm none) := by
        rw [canonicalSKField_apply]
        have hs : (eq_i.symm none).1 = Sum.inr i :=
          (siteRowEquiv_symm_val hi_mem none).trans (siteRowMap_none hi_mem)
        have hcoord : e_p.symm (z_in, z_out) (Sum.inr i) = z_in (eq_i.symm none) := by
          rw [← hs]; exact h_in z_in (eq_i.symm none)
        rw [hcoord]
      have hcoeff_sum : ∑ x : {x // p_pred x}, coeff x * z_in x =
          Real.sqrt (1 - u) * (Real.sqrt (q i) * z_in (eq_i.symm none)) +
          Real.sqrt u * ∑ l : ComplIdx ({i} : Finset (Fin n)),
            Real.sqrt (t * S n i l.1) * m_val l * z_in (eq_i.symm (some l)) := by
        rw [← Equiv.sum_comp eq_i.symm, Fintype.sum_option, Finset.mul_sum]
        dsimp only [coeff]; simp only [Equiv.apply_symm_apply]
        congr 1; · ring
        · exact Finset.sum_congr rfl fun l _ ↦ by ring
      rw [hsum_compl, hxi, hcoeff_sum]; ring
    have hcoeff_sq : ∑ x : {x // p_pred x}, coeff x ^ 2 =
        u * p_cav (canonicalSKMatrix t (S n) (fun e ↦ z0 (Sum.inl e)))
          (canonicalSKField q (fun k ↦ z0 (Sum.inr k))) + (1 - u) * q i := by
      rw [← Equiv.sum_comp eq_i.symm, Fintype.sum_option]
      dsimp only [coeff, p_cav, cavityP]; simp only [Equiv.apply_symm_apply]
      have hq_sq : (Real.sqrt (1 - u) * Real.sqrt (q i)) ^ 2 = (1 - u) * q i := by
        rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hu.2), Real.sq_sqrt (hq i)]
      have hsum_sq : ∑ l : ComplIdx ({i} : Finset (Fin n)),
            (Real.sqrt u * Real.sqrt (t * S n i l.1) * m_val l) ^ 2 =
          u * (t * ∑ l : Fin n, S n i l *
            interpCavityMag u {i} (canonicalSKMatrix t (S n) (fun e ↦ z0 (Sum.inl e))) h
              (canonicalSKField q (fun k ↦ z0 (Sum.inr k))) l ^ 2) := by
        rw [← Fintype.sum_subtype_add_sum_subtype (fun l : Fin n ↦ l ∉ ({i} : Finset (Fin n)))]
        have hzero : ∑ l : {l : Fin n // ¬ l ∉ ({i} : Finset (Fin n))},
            S n i l.1 * interpCavityMag u {i}
              (canonicalSKMatrix t (S n) (fun e ↦ z0 (Sum.inl e))) h
              (canonicalSKField q (fun k ↦ z0 (Sum.inr k))) l.1 ^ 2 = 0 :=
          Finset.sum_eq_zero fun l _ ↦ by
            rw [interpCavityMag_of_mem u _ h _ (Decidable.not_not.mp l.2), zero_pow two_ne_zero,
              mul_zero]
        rw [hzero, add_zero, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [mul_pow, mul_pow, Real.sq_sqrt hu.1,
          Real.sq_sqrt (mul_nonneg ht.nonneg (hS_vp.nonneg i l.1))]
        dsimp only [m_val]; ring
      rw [hq_sq, hsum_sq]; ring
    have hFR_eq : ∀ z_in : {x // p_pred x} → ℝ,
        F_R (e_p.symm (z_in, z_out)) = skOverlapFun h (∑ x : {x // p_pred x}, coeff x ^ 2) := by
      intro z_in; dsimp only [F_R]; rw [hcoeff_sq]; congr 3
      dsimp only [p_cav, cavityP]; congr 1
      exact Finset.sum_congr rfl fun l _ ↦ by rw [hinv_m z_in l]
    simp_rw [hFL_eq, hFR_eq]
    rw [integral_skTanh_sq_sum_pi_gaussianReal, integral_const, probReal_univ, one_smul]
  have hp_cav_int : Integrable (fun ω ↦ skOverlapFun h (u * p_cav (W ω) (η ω) + (1 - u) * q i))
      P := integrable_interp_cont_bound hI
    (F := fun W₀ η₀ ↦ skOverlapFun h (u * p_cav W₀ η₀ + (1 - u) * q i))
    hg_cav_cont (B := 1) fun _ _ ↦ by
    rw [abs_of_nonneg (skOverlapFun_nonneg _ _)]; exact skOverlapFun_le_one _ _
  have hp_full_int : Integrable (fun ω ↦ skOverlapFun h (u * p_full (W ω) (η ω) + (1 - u) * q i))
      P := integrable_interp_cont_bound hI
    (F := fun W₀ η₀ ↦ skOverlapFun h (u * p_full W₀ η₀ + (1 - u) * q i))
    hg_full_cont (B := 1) fun _ _ ↦ by
    rw [abs_of_nonneg (skOverlapFun_nonneg _ _)]; exact skOverlapFun_le_one _ _
  have hstep3 : |∫ ω, skOverlapFun h (u * p_cav (W ω) (η ω) + (1 - u) * q i) ∂P -
        ∫ ω, skOverlapFun h (u * p_full (W ω) (η ω) + (1 - u) * q i) ∂P| ≤
      2 * Real.sqrt C_rem / Real.sqrt (K n) := by
    have hrem_int : ∀ l : Fin n, l ≠ i → Integrable (fun ω ↦
        |interpCavityMag u {i} (W ω) h (η ω) l - interpCavityMag u ∅ (W ω) h (η ω) l|) P :=
      fun l _ ↦ integrable_interp_cont_bound hI
        (F := fun W₀ η₀ ↦ |interpCavityMag u {i} W₀ h η₀ l - interpCavityMag u ∅ W₀ h η₀ l|)
        ((continuous_interpCavityMag_pair u {i} h l).fun_sub
          (continuous_interpCavityMag_pair u ∅ h l)).abs (B := 2)
        fun W₀ η₀ ↦ by
          rw [abs_abs]; exact (abs_sub _ _).trans (by
            linarith [abs_interpCavityMag_le_one u {i} W₀ h η₀ l,
              abs_interpCavityMag_le_one u ∅ W₀ h η₀ l])
    have hpt : ∀ ω, |skOverlapFun h (u * p_cav (W ω) (η ω) + (1 - u) * q i) -
          skOverlapFun h (u * p_full (W ω) (η ω) + (1 - u) * q i)| ≤
        ∑ l : Fin n, if l = i then 0 else (2 * t * S n i l) *
          |interpCavityMag u {i} (W ω) h (η ω) l - interpCavityMag u ∅ (W ω) h (η ω) l| :=
      fun ω ↦ by
        calc |skOverlapFun h (u * p_cav (W ω) (η ω) + (1 - u) * q i) -
                skOverlapFun h (u * p_full (W ω) (η ω) + (1 - u) * q i)|
            ≤ |(u * p_cav (W ω) (η ω) + (1 - u) * q i) -
                (u * p_full (W ω) (η ω) + (1 - u) * q i)| := abs_skOverlapFun_sub_le h _ _
          _ = u * |p_cav (W ω) (η ω) - p_full (W ω) (η ω)| := by
              rw [show (u * p_cav (W ω) (η ω) + (1 - u) * q i) -
                  (u * p_full (W ω) (η ω) + (1 - u) * q i) =
                  u * (p_cav (W ω) (η ω) - p_full (W ω) (η ω)) by ring,
                abs_mul, abs_of_nonneg hu.1]
          _ ≤ 1 * |p_cav (W ω) (η ω) - p_full (W ω) (η ω)| :=
              mul_le_mul_of_nonneg_right hu.2 (abs_nonneg _)
          _ ≤ ∑ l : Fin n, (2 * t * S n i l) *
                |interpCavityMag u {i} (W ω) h (η ω) l -
                  interpCavityMag u ∅ (W ω) h (η ω) l| := by
              rw [one_mul]
              exact abs_cavityP_sub_le ht.nonneg hS_vp.nonneg {i} ∅ i (W ω) h (η ω)
          _ = ∑ l : Fin n, if l = i then 0 else (2 * t * S n i l) *
                |interpCavityMag u {i} (W ω) h (η ω) l -
                  interpCavityMag u ∅ (W ω) h (η ω) l| := by
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              by_cases hli : l = i
              · subst hli; simp [hS_vp.diag_zero l]
              · simp [hli]
    have hrhs_int : Integrable (fun ω ↦ ∑ l : Fin n, if l = i then 0 else (2 * t * S n i l) *
        |interpCavityMag u {i} (W ω) h (η ω) l - interpCavityMag u ∅ (W ω) h (η ω) l|) P :=
      integrable_finsetSum Finset.univ fun l _ ↦ by
        by_cases hli : l = i
        · simp [hli]
        · simpa [hli] using (hrem_int l hli).const_mul (2 * t * S n i l)
    rw [← integral_sub hp_cav_int hp_full_int]
    calc |∫ ω, (skOverlapFun h (u * p_cav (W ω) (η ω) + (1 - u) * q i) -
            skOverlapFun h (u * p_full (W ω) (η ω) + (1 - u) * q i)) ∂P|
        ≤ ∫ ω, |skOverlapFun h (u * p_cav (W ω) (η ω) + (1 - u) * q i) -
            skOverlapFun h (u * p_full (W ω) (η ω) + (1 - u) * q i)| ∂P :=
          abs_integral_le_integral_abs
      _ ≤ ∫ ω, ∑ l : Fin n, (if l = i then 0 else (2 * t * S n i l) *
            |interpCavityMag u {i} (W ω) h (η ω) l - interpCavityMag u ∅ (W ω) h (η ω) l|) ∂P :=
          integral_mono (hp_cav_int.sub hp_full_int).abs hrhs_int hpt
      _ = ∑ l : Fin n, ∫ ω, (if l = i then 0 else (2 * t * S n i l) *
            |interpCavityMag u {i} (W ω) h (η ω) l - interpCavityMag u ∅ (W ω) h (η ω) l|) ∂P :=
          integral_finsetSum Finset.univ fun l _ ↦ by
            by_cases hli : l = i
            · simp [hli]
            · simpa [hli] using (hrem_int l hli).const_mul (2 * t * S n i l)
      _ ≤ ∑ l : Fin n, (2 * t * S n i l) * (Real.sqrt C_rem / Real.sqrt (K n)) := by
          refine Finset.sum_le_sum fun l _ ↦ ?_
          by_cases hli : l = i
          · subst hli; simp only [↓reduceIte, integral_zero]
            exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) ht.nonneg)
              (hS_vp.nonneg l l)) (by positivity)
          · simp only [hli, ↓reduceIte, integral_const_mul]
            refine mul_le_mul_of_nonneg_left ?_
              (mul_nonneg (mul_nonneg (by positivity) ht.nonneg) (hS_vp.nonneg i l))
            exact integral_abs_sub_le_sqrt_of_cont hI (continuous_interpCavityMag_pair u {i} h l)
              (continuous_interpCavityMag_pair u ∅ h l) zero_le_one
              (fun W₀ η₀ ↦ abs_interpCavityMag_le_one u {i} W₀ h η₀ l)
              (fun W₀ η₀ ↦ abs_interpCavityMag_le_one u ∅ W₀ h η₀ l) hC_rem_pos.le
              (by
                calc ∫ ω, (interpCavityMag u {i} (W ω) h (η ω) l -
                        interpCavityMag u ∅ (W ω) h (η ω) l) ^ 2 ∂P
                    = ∫ ω, (interpMag u (W ω) h (η ω) l -
                        interpCavityMag u {i} (W ω) h (η ω) l) ^ 2 ∂P :=
                      integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
                        dsimp only
                        rw [← interpMag_eq_cavityMag_empty, sub_sq_comm])
                  _ ≤ C_rem / K n := hrem hn hu hq hI hli)
      _ = (2 * (t * ∑ l : Fin n, S n i l)) * (Real.sqrt C_rem / Real.sqrt (K n)) := by
          rw [← Finset.sum_mul]; congr 1; rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ ↦ by ring
      _ ≤ (2 * 1) * (Real.sqrt C_rem / Real.sqrt (K n)) := by
          gcongr
          exact (mul_le_mul_of_nonneg_left (sum_row_le_rowSumNorm_of_nonneg hS_vp.nonneg i)
            ht.nonneg).trans (mul_rowSumNorm_lt_one hK ht hn).le
      _ = 2 * Real.sqrt C_rem / Real.sqrt (K n) := by ring
  have hp_full_eq : ∀ W₀ η₀,
      p_full W₀ η₀ = t * ∑ j : Fin n, S n i j * interpMag u W₀ h η₀ j ^ 2 := fun W₀ η₀ ↦ by
    simp only [p_full, cavityP_def, interpMag_eq_cavityMag_empty]
  simp_rw [← hp_full_eq]
  calc |∫ ω, interpMag u (W ω) h (η ω) i ^ 2 ∂P -
          ∫ ω, skOverlapFun h (u * p_full (W ω) (η ω) + (1 - u) * q i) ∂P|
      ≤ |∫ ω, interpMag u (W ω) h (η ω) i ^ 2 ∂P - ∫ ω, T_i (W ω) (η ω) ^ 2 ∂P| +
          |∫ ω, skOverlapFun h (u * p_cav (W ω) (η ω) + (1 - u) * q i) ∂P -
            ∫ ω, skOverlapFun h (u * p_full (W ω) (η ω) + (1 - u) * q i) ∂P| := by
        rw [hstep2]; exact abs_sub_le _ _ _
    _ ≤ 2 * Real.sqrt C_pre / Real.sqrt (K n) + 2 * Real.sqrt C_rem / Real.sqrt (K n) :=
        add_le_add hstep1 hstep3
    _ = (2 * Real.sqrt C_pre + 2 * Real.sqrt C_rem) / Real.sqrt (K n) := by ring

end Papers.arxiv_2604_25535
