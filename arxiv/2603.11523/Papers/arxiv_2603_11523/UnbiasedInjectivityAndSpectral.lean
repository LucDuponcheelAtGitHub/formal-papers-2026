module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingen Pan, "Strict Optimality of Frequency
   and Distribution Estimation Under Local Differential Privacy", arXiv:2603.11523 (v2),
   https://arxiv.org/abs/2603.11523v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2603_11523.FisherOptimality

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Perturbation Injectivity and Spectral Trace Bounds (`arXiv:2603.11523v2`)

Formalizes the perturbation-matrix injectivity criteria for unbiased and locally regular estimators
and the spectral Cauchy–Schwarz lower bounds on $\mathrm{Tr}(V^{-1})$ and
$\sum_x \sqrt{(\mathscr{I}_C^+)_{x,x}}$ from Section 3.3 and Appendix B.3 of Mingen Pan,
*"Strict Optimality of Frequency and Distribution Estimation Under Local Differential Privacy"*
(`arXiv:2603.11523v2`):

- `injective_perturbMatrix_mulVec_of_isUnbiasedDistEst`,
  `injective_perturbMatrix_mulVec_of_isUnbiasedFreqEst`,
  `injective_perturbMatrix_mulVec_of_isLocallyRegularDistEst`: unbiasedness ($n \ge 1$) or local
  regularity at an interior simplex point implies injectivity of $P$.
- `trace_inv_ge_of_posDef_mulVec_allOnes` and `sum_sqrt_fisherConstrainedInv_diag_ge`: spectral
  Cauchy–Schwarz lower bounds
  $\frac{1}{d} + \frac{(d-1)^2}{\mathrm{Tr}(A)-d} \le \mathrm{Tr}(A^{-1})$ and
  $\sqrt{d \frac{(d-1)^2}{\mathrm{Tr}(A)-d}} \le \sum_x \sqrt{(\mathscr{I}_C^+)_{x,x}}$.

## Source correspondence
- `usenix.tex` lines 558–572 and 1021–1036 (`arXiv:2603.11523v2`).

## Formalization Notes
None.
-/

public section

open scoped BigOperators ENNReal NNReal Matrix Topology
open MeasureTheory ProbabilityTheory InformationTheory Filter Convexity

namespace Papers.arxiv_2603_11523

section UnbiasedAndRegularInjectivity

variable {d m n : ℕ}

/-- Any mechanism admitting an unbiased distribution estimator ($n \ge 1$) has injective
perturbation matrix action `P.mulVec`. -/
theorem injective_perturbMatrix_mulVec_of_isUnbiasedDistEst {M : Fin d → Fin m → ℝ}
    (hM : IsDiscreteMarkovKernel M) {n : ℕ} (_hn : 1 ≤ n)
    {est : (Fin n → Fin m) → Fin d → ℝ} (hunb : IsUnbiasedDistEst hM n est) :
    Function.Injective (perturbMatrix M).mulVec := by
  intro v₁ v₂ hv_eq
  apply sub_eq_zero.mp
  let v : Fin d → ℝ := v₁ - v₂
  have hv : perturbMatrix M *ᵥ v = 0 := by rw [Matrix.mulVec_sub, hv_eq, sub_self]
  change v = 0
  rcases Nat.eq_zero_or_pos d with rfl | hd1
  · ext x; exact x.elim0
  · have hsum_v : ∑ x : Fin d, v x = 0 := by
      calc ∑ x : Fin d, v x = ∑ x : Fin d, (∑ o : Fin m, perturbMatrix M o x) * v x := by
            refine Finset.sum_congr rfl fun x _ ↦ by rw [sum_perturbMatrix_col hM x, one_mul]
        _ = ∑ o : Fin m, (perturbMatrix M *ᵥ v) o := by
            simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun o _ ↦ (Matrix.mulVec_apply_eq_sum _ _ o).symm
        _ = 0 := by simp [hv]
    let Mv : ℝ := ∑ x : Fin d, |v x| + 1
    have hMv : 1 ≤ Mv := by
      dsimp only [Mv]
      linarith [Finset.sum_nonneg (s := Finset.univ) fun x _ ↦ abs_nonneg (v x)]
    have hd_pos : (0 : ℝ) < d := by positivity
    let t : ℝ := 1 / (2 * (d : ℝ) * Mv)
    have ht_pos : 0 < t := by positivity
    let θ₀ := uniformSimplex hd1
    have hnn : ∀ y : Fin d, 0 ≤ (θ₀.weights y : ℝ) + t * v y := fun y ↦ by
      rw [uniformSimplex_weights]
      have hy : |v y| ≤ Mv := (Finset.single_le_sum (fun x _ ↦ abs_nonneg (v x))
        (Finset.mem_univ y)).trans (by dsimp only [Mv]; linarith)
      have htv : |t * v y| ≤ 1 / (2 * (d : ℝ)) := by
        rw [abs_mul, abs_of_pos ht_pos]
        dsimp only [t]; rw [div_mul_eq_mul_div, one_mul]
        exact (div_le_div_of_nonneg_right hy (by positivity)).trans_eq (by
          field_simp [hd_pos.ne', (show (0 : ℝ) < Mv by linarith).ne'])
      have hle : 1 / (2 * (d : ℝ)) ≤ 1 / (d : ℝ) := one_div_le_one_div_of_le hd_pos (by linarith)
      linarith [(abs_le.mp htv).1, hle]
    let θ₁ := simplexPerturb θ₀ v t
    have hpush : pushSimplex hM θ₁ = pushSimplex hM θ₀ := by
      ext o; simp only [pushSimplex_weights_eq_mulVec]
      have hw : (fun y : Fin d ↦ (θ₁.weights y : ℝ)) = (fun y ↦ (θ₀.weights y : ℝ)) + t • v :=
        funext fun y ↦ simplexPerturb_weights_of_nonneg hnn hsum_v y
      rw [hw, Matrix.mulVec_add, Matrix.mulVec_smul, hv, smul_zero, add_zero]
    have hmeas : distResponseMeasure hM θ₁ n = distResponseMeasure hM θ₀ n := by
      rw [distResponseMeasure_def, distResponseMeasure_def, hpush]
    ext x
    have h1 := (isUnbiasedDistEst_iff.mp hunb) θ₁ x
    have h0 := (isUnbiasedDistEst_iff.mp hunb) θ₀ x
    rw [hmeas, h0] at h1
    have h1' := simplexPerturb_weights_of_nonneg hnn hsum_v x
    change (θ₁.weights x : ℝ) = (θ₀.weights x : ℝ) + t * v x at h1'
    have hmul : t * v x = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left ht_pos.ne'

/-- Any mechanism admitting an unbiased frequency estimator ($n \ge 1$) has injective
perturbation matrix action `P.mulVec`. -/
theorem injective_perturbMatrix_mulVec_of_isUnbiasedFreqEst {M : Fin d → Fin m → ℝ}
    (hM : IsDiscreteMarkovKernel M) {n : ℕ} (hn : 1 ≤ n)
    {est : (Fin n → Fin m) → Fin d → ℝ} (hunb : IsUnbiasedFreqEst hM est) :
    Function.Injective (perturbMatrix M).mulVec :=
  injective_perturbMatrix_mulVec_of_isUnbiasedDistEst hM hn
    (isUnbiasedDistEst_of_isUnbiasedFreqEst hM hn hunb)

private lemma eq_zero_of_measure_map_sub_eq_self (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {c : ℝ} (hmap : μ.map (fun z ↦ z - c) = μ) : c = 0 := by
  by_contra hc0
  have hpos : ∀ {a : ℝ}, 0 < a → μ.map (fun z ↦ z - a) = μ → False := fun {a} ha h ↦ by
    let I : ℤ → Set ℝ := fun k ↦ Set.Ico ((k : ℝ) * a) (((k + 1 : ℤ) : ℝ) * a)
    have hI_meas : ∀ k, MeasurableSet (I k) := fun _ ↦ measurableSet_Ico
    have hI_disj : Pairwise fun i j ↦ Disjoint (I i) (I j) := fun i j hij ↦ by
      rcases lt_or_gt_of_ne hij with hlt | hlt
      · exact Set.disjoint_left.mpr fun x hx1 hx2 ↦ by
          have hx1' := Set.mem_Ico.mp hx1
          have hx2' := Set.mem_Ico.mp hx2
          have hcast : ((i + 1 : ℤ) : ℝ) * a ≤ (j : ℝ) * a :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Int.add_one_le_iff.mpr hlt) ha.le
          linarith [hx1'.2, hx2'.1]
      · exact Set.disjoint_right.mpr fun x hx2 hx1 ↦ by
          have hx1' := Set.mem_Ico.mp hx1
          have hx2' := Set.mem_Ico.mp hx2
          have hcast : ((j + 1 : ℤ) : ℝ) * a ≤ (i : ℝ) * a :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Int.add_one_le_iff.mpr hlt) ha.le
          linarith [hx2'.2, hx1'.1]
    have hI_univ : ⋃ k : ℤ, I k = Set.univ := Set.eq_univ_iff_forall.mpr fun x ↦ by
      refine Set.mem_iUnion.mpr ⟨⌊x / a⌋, Set.mem_Ico.mpr ?_⟩
      refine ⟨(le_div_iff₀ ha).mp (Int.floor_le _), ?_⟩
      push_cast; exact (div_lt_iff₀ ha).mp (Int.lt_floor_add_one _)
    have hstep : ∀ k : ℤ, μ (I (k + 1)) = μ (I k) := fun k ↦ by
      have hpre : (fun z : ℝ ↦ z - a) ⁻¹' I k = I (k + 1) := by
        ext z; simp only [Set.mem_preimage, I, Set.mem_Ico, Int.cast_add, Int.cast_one]
        constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
      calc μ (I (k + 1)) = μ ((fun z ↦ z - a) ⁻¹' I k) := by rw [hpre]
        _ = (μ.map (fun z ↦ z - a)) (I k) :=
            (Measure.map_apply (measurable_id.sub measurable_const) (hI_meas k)).symm
        _ = μ (I k) := by rw [h]
    have hconst : ∀ k : ℤ, μ (I k) = μ (I 0) := fun k ↦ by
      refine Int.induction_on k rfl (fun n ih ↦ (hstep n).trans ih) (fun n ih ↦ ?_)
      have hsub := hstep (-↑n - 1)
      rw [show (-↑n - 1 + 1 : ℤ) = -↑n by omega] at hsub
      exact (hsub.symm.trans ih)
    have hsum1 : ∑' k : ℤ, μ (I 0) = 1 := by
      have hu : μ (⋃ k : ℤ, I k) = ∑' k : ℤ, μ (I k) := measure_iUnion hI_disj hI_meas
      rw [hI_univ, measure_univ] at hu
      simpa only [hconst] using hu.symm
    by_cases h0 : μ (I 0) = 0
    · rw [h0, tsum_zero] at hsum1; exact zero_ne_one hsum1
    · rw [ENNReal.tsum_const_eq_top_of_ne_zero h0] at hsum1; exact ENNReal.top_ne_one hsum1
  rcases lt_or_gt_of_ne hc0 with hc_neg | hc_pos
  · refine hpos (neg_pos.mpr hc_neg) ?_
    calc μ.map (fun z : ℝ ↦ z - (-c))
        = (μ.map (fun z : ℝ ↦ z - c)).map (fun z : ℝ ↦ z - (-c)) := by rw [hmap]
      _ = μ.map ((fun z : ℝ ↦ z - (-c)) ∘ (fun z : ℝ ↦ z - c)) :=
          Measure.map_map (measurable_id.sub measurable_const) (measurable_id.sub measurable_const)
      _ = μ.map id := by
          rw [show ((fun z : ℝ ↦ z - (-c)) ∘ (fun z : ℝ ↦ z - c)) = id from
            funext fun z ↦ by dsimp; ring]
      _ = μ := Measure.map_id
  · exact hpos hc_pos hmap

/-- Any mechanism admitting a locally regular distribution estimator at an interior simplex point
`θ` has injective perturbation matrix action `P.mulVec`. -/
theorem injective_perturbMatrix_mulVec_of_isLocallyRegularDistEst {M : Fin d → Fin m → ℝ}
    (hM : IsDiscreteMarkovKernel M) (θ : StdSimplex NNReal (Fin d))
    (hθ_pos : ∀ y : Fin d, 0 < (θ.weights y : ℝ))
    {est : (n : ℕ) → (Fin n → Fin m) → Fin d → ℝ}
    {M_lim : Fin d → Measure ℝ} [∀ x, IsProbabilityMeasure (M_lim x)]
    (hReg : IsLocallyRegularDistEst hM θ est M_lim) :
    Function.Injective (perturbMatrix M).mulVec := by
  intro v₁ v₂ hv_eq
  apply sub_eq_zero.mp
  let v : Fin d → ℝ := v₁ - v₂
  have hv : perturbMatrix M *ᵥ v = 0 := by rw [Matrix.mulVec_sub, hv_eq, sub_self]
  change v = 0
  have hsum_v : ∑ x : Fin d, v x = 0 := by
    calc ∑ x : Fin d, v x = ∑ x : Fin d, (∑ o : Fin m, perturbMatrix M o x) * v x := by
          refine Finset.sum_congr rfl fun x _ ↦ by rw [sum_perturbMatrix_col hM x, one_mul]
      _ = ∑ o : Fin m, (perturbMatrix M *ᵥ v) o := by
          simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun o _ ↦ (Matrix.mulVec_apply_eq_sum _ _ o).symm
      _ = 0 := by simp [hv]
  ext x
  change v x = 0
  have h0 := (isLocallyRegularDistEst_iff.mp hReg) x v hsum_v 0
  have h1 := (isLocallyRegularDistEst_iff.mp hReg) x v hsum_v 1
  simp only [simplexPerturb_zero, zero_div] at h0
  have h0_sub := h0.continuous_comp (continuous_sub_right (v x))
  have hev_nn : ∀ᶠ n : ℕ in Filter.atTop,
      ∀ y : Fin d, 0 ≤ (θ.weights y : ℝ) + (1 / √(n : ℝ)) * v y := by
    refine Filter.eventually_all.mpr fun y ↦ ?_
    have hinv_t : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / √(n : ℝ)) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have ht : Filter.Tendsto (fun n : ℕ ↦ (θ.weights y : ℝ) + (1 / √(n : ℝ)) * v y)
        Filter.atTop (𝓝 (θ.weights y : ℝ)) := by
      simpa only [zero_mul, add_zero] using tendsto_const_nhds.add (hinv_t.mul_const (v y))
    exact (ht.eventually (Ioi_mem_nhds (hθ_pos y))).mono fun _ hn ↦ hn.le
  have h1_tend : Filter.Tendsto (β := ProbabilityMeasure ℝ)
      (fun n : ℕ ↦ ⟨(distResponseMeasure hM θ n).map
        (fun O ↦ √(n : ℝ) * (est n O x - (θ.weights x : ℝ)) - v x),
        (Measure.isProbabilityMeasure_map_iff (measurable_of_finite _).aemeasurable).mpr
          inferInstance⟩)
      Filter.atTop (𝓝 ⟨(M_lim x).map id,
        (Measure.isProbabilityMeasure_map_iff aemeasurable_id).mpr inferInstance⟩) := by
    refine h1.tendsto.congr' ?_
    filter_upwards [hev_nn, Filter.eventually_ge_atTop (1 : ℕ)] with n hnn (hn1 : 1 ≤ n)
    have hsn : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hpush : pushSimplex hM (simplexPerturb θ v (1 / √(n : ℝ))) = pushSimplex hM θ := by
      ext o; simp only [pushSimplex_weights_eq_mulVec]
      have hw : (fun y : Fin d ↦ ((simplexPerturb θ v (1 / √(n : ℝ))).weights y : ℝ)) =
          (fun y ↦ (θ.weights y : ℝ)) + (1 / √(n : ℝ)) • v :=
        funext fun y ↦ simplexPerturb_weights_of_nonneg hnn hsum_v y
      rw [hw, Matrix.mulVec_add, Matrix.mulVec_smul, hv, smul_zero, add_zero]
    have hmeas : distResponseMeasure hM (simplexPerturb θ v (1 / √(n : ℝ))) n =
        distResponseMeasure hM θ n := by
      rw [distResponseMeasure_def, distResponseMeasure_def, hpush]
    refine Subtype.ext ?_
    dsimp only
    rw [hmeas]
    congr 1
    funext O
    rw [simplexPerturb_weights_of_nonneg hnn hsum_v x]
    field_simp [hsn]; ring
  have hmeas_eq : (M_lim x).map (fun z ↦ z - v x) = M_lim x := by
    have huniq := tendsto_nhds_unique h0_sub.tendsto h1_tend
    have hmeas' := congrArg ProbabilityMeasure.toMeasure huniq
    simpa [Function.comp_def, Measure.map_id] using hmeas'
  exact eq_zero_of_measure_map_sub_eq_self (M_lim x) hmeas_eq

end UnbiasedAndRegularInjectivity

section SpectralTraceInequality

variable {d m : ℕ}

private lemma dotProduct_mulVec_swap (M : Matrix (Fin d) (Fin d) ℝ) (a b : Fin d → ℝ) :
    a ⬝ᵥ (M *ᵥ b) = (Mᵀ *ᵥ a) ⬝ᵥ b := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

private lemma mulVec_dotProduct_swap (M : Matrix (Fin d) (Fin d) ℝ) (a b : Fin d → ℝ) :
    (M *ᵥ a) ⬝ᵥ b = a ⬝ᵥ (Mᵀ *ᵥ b) := by
  rw [dotProduct_comm, dotProduct_mulVec_swap, dotProduct_comm]

private lemma spectral_decomp_posDef {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) :
    ∃ (U : Matrix (Fin d) (Fin d) ℝ) (lam : Fin d → ℝ),
      Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ (∀ i, 0 < lam i) ∧
        A = U * Matrix.diagonal lam * Uᵀ ∧
        A⁻¹ = U * Matrix.diagonal (fun i ↦ (lam i)⁻¹) * Uᵀ ∧
        Matrix.trace A = ∑ i : Fin d, lam i ∧
        Matrix.trace A⁻¹ = ∑ i : Fin d, (lam i)⁻¹ := by
  let hH := hA.1
  let U : Matrix (Fin d) (Fin d) ℝ := hH.eigenvectorUnitary.1
  let lam : Fin d → ℝ := hH.eigenvalues
  have hUtU : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.UnitaryGroup.star_mul_self hH.eigenvectorUnitary
  have hUUt : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2)
  have hlam : ∀ i, 0 < lam i := fun i ↦ hA.eigenvalues_pos i
  have hdiag : Uᵀ * A * U = Matrix.diagonal lam := by
    have hc := hH.conjStarAlgAut_star_eigenvectorUnitary
    simpa [U, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using hc
  have hA_eq : A = U * Matrix.diagonal lam * Uᵀ := by
    calc A = (U * Uᵀ) * A * (U * Uᵀ) := by rw [hUUt, Matrix.one_mul, Matrix.mul_one]
      _ = U * (Uᵀ * A * U) * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal lam * Uᵀ := by rw [hdiag]
  have hAinv_eq : A⁻¹ = U * Matrix.diagonal (fun i ↦ (lam i)⁻¹) * Uᵀ := by
    refine Matrix.inv_eq_left_inv ?_
    have hdiag1 : Matrix.diagonal (fun i ↦ (lam i)⁻¹ * lam i) = (1 : Matrix (Fin d) (Fin d) ℝ) := by
      rw [show (fun i ↦ (lam i)⁻¹ * lam i) = fun _ ↦ 1 from
        funext fun i ↦ inv_mul_cancel₀ (hlam i).ne', Matrix.diagonal_one]
    calc (U * Matrix.diagonal (fun i ↦ (lam i)⁻¹) * Uᵀ) * A
        = (U * Matrix.diagonal (fun i ↦ (lam i)⁻¹) * Uᵀ) * (U * Matrix.diagonal lam * Uᵀ) := by
          rw [hA_eq]
      _ = U * (Matrix.diagonal (fun i ↦ (lam i)⁻¹) * (Uᵀ * U) * Matrix.diagonal lam) * Uᵀ := by
          simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i ↦ (lam i)⁻¹) * Matrix.diagonal lam) * Uᵀ := by
          rw [hUtU, Matrix.mul_one]
      _ = U * 1 * Uᵀ := by rw [Matrix.diagonal_mul_diagonal, hdiag1]
      _ = 1 := by rw [Matrix.mul_one, hUUt]
  have htrA : Matrix.trace A = ∑ i : Fin d, lam i := by
    simpa [lam] using hH.trace_eq_sum_eigenvalues
  have htrAinv : Matrix.trace A⁻¹ = ∑ i : Fin d, (lam i)⁻¹ := by
    rw [hAinv_eq, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUtU, Matrix.one_mul,
      Matrix.trace_diagonal]
  exact ⟨U, lam, hUtU, hUUt, hlam, hA_eq, hAinv_eq, htrA, htrAinv⟩

/-- Spectral Cauchy–Schwarz lower bound on $\mathrm{Tr}(A^{-1})$ (`thm:constant_support_optimality`,
`usenix.tex:568, 1031-1035`): if $A \in \mathbb{R}^{d \times d}$ ($d \ge 2$) is positive definite
with $A \mathbf{1} = d \mathbf{1}$, then $0 < \mathrm{Tr}(A) - d$ and
$\frac{1}{d} + \frac{(d - 1)^2}{\mathrm{Tr}(A) - d} \le \mathrm{Tr}(A^{-1})$. -/
theorem trace_inv_ge_of_posDef_mulVec_allOnes (hd : 2 ≤ d) {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (hA1 : A *ᵥ allOnesVec d = (d : ℝ) • allOnesVec d) :
    0 < Matrix.trace A - (d : ℝ) ∧
      1 / (d : ℝ) + ((d : ℝ) - 1) ^ 2 / (Matrix.trace A - (d : ℝ)) ≤ Matrix.trace A⁻¹ := by
  obtain ⟨U, lam, hUtU, hUUt, hlam, hA_eq, _, htrA, htrAinv⟩ := spectral_decomp_posDef hA
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := by positivity
  let v : Fin d → ℝ := Uᵀ *ᵥ allOnesVec d
  have hv_sq : ∑ i : Fin d, v i ^ 2 = (d : ℝ) := by
    have hdot : v ⬝ᵥ v = (d : ℝ) := by
      calc v ⬝ᵥ v = (Uᵀ *ᵥ allOnesVec d) ⬝ᵥ (Uᵀ *ᵥ allOnesVec d) := rfl
        _ = allOnesVec d ⬝ᵥ ((U * Uᵀ) *ᵥ allOnesVec d) := by
            rw [mulVec_dotProduct_swap, Matrix.transpose_transpose, Matrix.mulVec_mulVec]
        _ = allOnesVec d ⬝ᵥ allOnesVec d := by rw [hUUt, Matrix.one_mulVec]
        _ = (d : ℝ) := by simp [dotProduct, allOnesVec_apply]
    simpa [dotProduct, sq] using hdot
  have hlam_v : ∀ i : Fin d, lam i * v i = (d : ℝ) * v i := fun i ↦ by
    have hmul : Matrix.diagonal lam *ᵥ v = (d : ℝ) • v := by
      calc Matrix.diagonal lam *ᵥ v = (Matrix.diagonal lam * Uᵀ) *ᵥ allOnesVec d := by
            simp only [v, Matrix.mulVec_mulVec]
        _ = (Uᵀ * A) *ᵥ allOnesVec d := by
            congr 1; rw [hA_eq]
            calc Matrix.diagonal lam * Uᵀ
                = (Uᵀ * U) * (Matrix.diagonal lam * Uᵀ) := by rw [hUtU, Matrix.one_mul]
              _ = Uᵀ * (U * Matrix.diagonal lam * Uᵀ) := by simp only [Matrix.mul_assoc]
        _ = Uᵀ *ᵥ (A *ᵥ allOnesVec d) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = (d : ℝ) • v := by rw [hA1, Matrix.mulVec_smul]
    simpa [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] using congr_fun hmul i
  let w : Fin d → ℝ := fun i ↦ v i ^ 2 / (d : ℝ)
  let c : Fin d → ℝ := fun i ↦ 1 - w i
  have hc_nn : ∀ i : Fin d, 0 ≤ c i := fun i ↦ by
    have hle : v i ^ 2 ≤ ∑ j : Fin d, v j ^ 2 :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg (v j)) (Finset.mem_univ i)
    rw [hv_sq] at hle
    dsimp only [c, w]; rw [sub_nonneg]; exact (div_le_one hd_pos).mpr hle
  have hw_sum : ∑ i : Fin d, w i = 1 := by
    simp_rw [w, ← Finset.sum_div, hv_sq, div_self hd_pos.ne']
  have hc_sum : ∑ i : Fin d, c i = (d : ℝ) - 1 := by
    simp_rw [c, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
      hw_sum]
  have hcw_lam : ∑ i : Fin d, c i * lam i = Matrix.trace A - (d : ℝ) := by
    have hw_lam : ∑ i : Fin d, w i * lam i = (d : ℝ) := by
      have hterm : ∀ i : Fin d, w i * lam i = v i ^ 2 := fun i ↦ by
        dsimp only [w]
        calc (v i ^ 2 / (d : ℝ)) * lam i = (v i * (lam i * v i)) / (d : ℝ) := by ring
          _ = (v i * ((d : ℝ) * v i)) / (d : ℝ) := by rw [hlam_v i]
          _ = v i ^ 2 := by field_simp [hd_pos.ne']
      simp_rw [hterm, hv_sq]
    simp_rw [c, sub_mul, Finset.sum_sub_distrib, one_mul, htrA, hw_lam]
  have hcw_inv : ∑ i : Fin d, c i * (lam i)⁻¹ = Matrix.trace A⁻¹ - 1 / (d : ℝ) := by
    have hw_inv : ∑ i : Fin d, w i * (lam i)⁻¹ = 1 / (d : ℝ) := by
      have hterm : ∀ i : Fin d, w i * (lam i)⁻¹ = w i * (d : ℝ)⁻¹ := fun i ↦ by
        by_cases hvi : v i = 0
        · simp [w, hvi]
        · have hl : lam i = (d : ℝ) := mul_right_cancel₀ hvi (hlam_v i)
          rw [hl]
      simp_rw [hterm, ← Finset.sum_mul, hw_sum, one_mul, one_div]
    simp_rw [c, sub_mul, Finset.sum_sub_distrib, one_mul, htrAinv, hw_inv]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
    (fun i ↦ √(c i * lam i)) (fun i ↦ √(c i * (lam i)⁻¹))
  have hcs_lhs : ∑ i : Fin d, √(c i * lam i) * √(c i * (lam i)⁻¹) = (d : ℝ) - 1 := by
    rw [← hc_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Real.sqrt_mul (mul_nonneg (hc_nn i) (hlam i).le),
      show c i * lam i * (c i * (lam i)⁻¹) = c i ^ 2 * (lam i * (lam i)⁻¹) by ring,
      mul_inv_cancel₀ (hlam i).ne', mul_one, Real.sqrt_sq (hc_nn i)]
  have hcs_sq1 : ∑ i : Fin d, (√(c i * lam i)) ^ 2 = Matrix.trace A - (d : ℝ) := by
    rw [← hcw_lam]; exact Finset.sum_congr rfl fun i _ ↦
      Real.sq_sqrt (mul_nonneg (hc_nn i) (hlam i).le)
  have hcs_sq2 : ∑ i : Fin d, (√(c i * (lam i)⁻¹)) ^ 2 = Matrix.trace A⁻¹ - 1 / (d : ℝ) := by
    rw [← hcw_inv]; exact Finset.sum_congr rfl fun i _ ↦
      Real.sq_sqrt (mul_nonneg (hc_nn i) (inv_nonneg.mpr (hlam i).le))
  rw [hcs_lhs, hcs_sq1, hcs_sq2] at hcs
  have htr_pos : 0 < Matrix.trace A - (d : ℝ) := by
    have hnn : 0 ≤ Matrix.trace A - (d : ℝ) := by
      rw [← hcw_lam]; exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc_nn i) (hlam i).le
    refine lt_of_le_of_ne hnn fun h0 ↦ ?_
    rw [← h0, zero_mul] at hcs
    nlinarith [show (0 : ℝ) < (d : ℝ) - 1 by linarith]
  refine ⟨htr_pos, ?_⟩
  linarith [(div_le_iff₀' htr_pos).mpr hcs]

/-- Universal coordinate-wise $L_1$ Cramér–Rao lower bound: for any Markov kernel $M$ ($d \ge 2$)
with injective `P.mulVec`, letting $A = \mathscr{I}_U(P, \frac{1}{d}\mathbf{1})$, we have
$\sqrt{d \frac{(d - 1)^2}{\mathrm{Tr}(A) - d}} \le \sum_x \sqrt{(\mathscr{I}_C^+)_{x,x}}$. -/
theorem sum_sqrt_fisherConstrainedInv_diag_ge {M : Fin d → Fin m → ℝ} (hd : 2 ≤ d)
    (hM : IsDiscreteMarkovKernel M) (hInj : Function.Injective (perturbMatrix M).mulVec) :
    let P := perturbMatrix M
    let A := fisherUnconstrained P (fun _ ↦ 1 / (d : ℝ))
    √((d : ℝ) * (((d : ℝ) - 1) ^ 2 / (Matrix.trace A - (d : ℝ)))) ≤
      ∑ x : Fin d, √(fisherConstrainedInv P (fun _ ↦ 1 / (d : ℝ)) x x) := by
  intro P A
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := by positivity
  have hA_pd : A.PosDef := fisherUnconstrained_posDef hM hInj fun _ ↦ by positivity
  have hvec : (fun _ : Fin d ↦ 1 / (d : ℝ)) = (1 / (d : ℝ)) • allOnesVec d :=
    funext fun _ ↦ by simp [allOnesVec_apply]
  have hA1 : A *ᵥ allOnesVec d = (d : ℝ) • allOnesVec d := by
    have hmul : A *ᵥ (fun _ ↦ 1 / (d : ℝ)) = allOnesVec d :=
      fisherUnconstrained_mulVec_theta hM (θ := fun _ : Fin d ↦ 1 / (d : ℝ)) fun _ ↦ by positivity
    rw [hvec, Matrix.mulVec_smul] at hmul
    have hmul' := congrArg ((d : ℝ) • ·) hmul
    rwa [smul_smul, mul_one_div_cancel hd_pos.ne', one_smul] at hmul'
  obtain ⟨htr_pos, _⟩ := trace_inv_ge_of_posDef_mulVec_allOnes hd hA_pd hA1
  obtain ⟨U, lam, hUtU, hUUt, hlam, hA_eq, hAinv_eq, _, _⟩ := spectral_decomp_posDef hA_pd
  have hAinv1 : A⁻¹ *ᵥ allOnesVec d = (1 / (d : ℝ)) • allOnesVec d := by
    have hmul : A⁻¹ *ᵥ allOnesVec d = fun _ ↦ 1 / (d : ℝ) :=
      fisherUnconstrained_inv_mulVec_allOnes hM hInj
        (θ := fun _ : Fin d ↦ 1 / (d : ℝ)) fun _ ↦ by positivity
    rwa [hvec] at hmul
  let b : Fin d → ℝ := fun x ↦ A x x - 1
  have hquad_gen : ∀ (B : Matrix (Fin d) (Fin d) ℝ) (hBs : B.IsSymm) (c : ℝ)
      (hB1 : B *ᵥ allOnesVec d = c • allOnesVec d) (x : Fin d),
      let u : Fin d → ℝ := Pi.single x 1 - (1 / (d : ℝ)) • allOnesVec d
      u ⬝ᵥ (B *ᵥ u) = B x x - 2 * c / (d : ℝ) + c / (d : ℝ) := fun B hBs c hB1 x ↦ by
    dsimp only
    have hx1 : (B *ᵥ allOnesVec d) x = c := by
      simpa [allOnesVec_apply] using congr_fun hB1 x
    have h1Bx : allOnesVec d ⬝ᵥ (fun i ↦ B i x) = c := by
      have hrow : (Bᵀ *ᵥ allOnesVec d) x = c := by rw [hBs.eq, hx1]
      rw [Matrix.mulVec_apply_eq_sum] at hrow
      simpa [dotProduct, Matrix.transpose_apply, allOnesVec_apply] using hrow
    have h1B1 : allOnesVec d ⬝ᵥ (B *ᵥ allOnesVec d) = c * (d : ℝ) := by
      rw [hB1, dotProduct_smul, smul_eq_mul]
      simp [dotProduct, allOnesVec_apply]
    have hs1 : Pi.single x (1 : ℝ) ⬝ᵥ (B *ᵥ Pi.single x 1) = B x x := by
      rw [single_dotProduct, one_mul, Matrix.mulVec_single, MulOpposite.op_one, one_smul,
        Matrix.col_apply]
    have h1s : allOnesVec d ⬝ᵥ (B *ᵥ Pi.single x 1) = c := by
      rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul]
      change allOnesVec d ⬝ᵥ (fun i ↦ B i x) = c
      exact h1Bx
    have hs1_r : Pi.single x (1 : ℝ) ⬝ᵥ (B *ᵥ allOnesVec d) = c := by
      rw [single_dotProduct, one_mul, hx1]
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, sub_dotProduct, sub_dotProduct,
      smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul, hs1, h1s, hs1_r, h1B1,
      one_div]
    have hd_inv : (d : ℝ)⁻¹ * (d : ℝ) = 1 := inv_mul_cancel₀ hd_pos.ne'
    have hdiv2 : 2 * c / (d : ℝ) = 2 * c * (d : ℝ)⁻¹ := div_eq_mul_inv (2 * c) (d : ℝ)
    have hdiv1 : c / (d : ℝ) = c * (d : ℝ)⁻¹ := div_eq_mul_inv c (d : ℝ)
    rw [hdiv2, hdiv1]
    linear_combination (c * (d : ℝ)⁻¹) * hd_inv
  have hb_pos : ∀ x : Fin d, 0 < b x := fun x ↦ by
    let u : Fin d → ℝ := Pi.single x 1 - (1 / (d : ℝ)) • allOnesVec d
    have hu_ne : u ≠ 0 := fun h0 ↦ by
      let y : Fin d := ⟨if x.1 = 0 then 1 else 0, by split_ifs <;> omega⟩
      have hyx : y ≠ x := by
        intro hy; apply_fun Fin.val at hy
        dsimp only [y] at hy; split_ifs at hy <;> omega
      have huy := congr_fun h0 y
      simp only [u, Pi.sub_apply, Pi.single_eq_of_ne hyx, Pi.smul_apply, smul_eq_mul,
        allOnesVec_apply, mul_one, zero_sub, Pi.zero_apply, neg_eq_zero] at huy
      exact absurd huy (by positivity)
    have hquad : u ⬝ᵥ (A *ᵥ u) = b x := by
      have hq := hquad_gen A hA_pd.1.isSymm (d : ℝ) hA1 x
      dsimp only [b]; rw [hq]; field_simp [hd_pos.ne']; ring
    rw [← hquad]; exact hA_pd.dotProduct_mulVec_pos hu_ne
  have hIc_lb : ∀ x : Fin d, ((1 - 1 / (d : ℝ)) ^ 2) / b x ≤
      fisherConstrainedInv P (fun _ ↦ 1 / (d : ℝ)) x x := fun x ↦ by
    let u : Fin d → ℝ := Pi.single x 1 - (1 / (d : ℝ)) • allOnesVec d
    have hIc_quad : u ⬝ᵥ (A⁻¹ *ᵥ u) = fisherConstrainedInv P (fun _ ↦ 1 / (d : ℝ)) x x := by
      have hq := hquad_gen A⁻¹ hA_pd.1.isSymm.inv (1 / (d : ℝ)) hAinv1 x
      rw [hq, fisherConstrainedInv_apply]; field_simp [hd_pos.ne']; ring
    have hA_quad : u ⬝ᵥ (A *ᵥ u) = b x := by
      have hq := hquad_gen A hA_pd.1.isSymm (d : ℝ) hA1 x
      dsimp only [b]; rw [hq]; field_simp [hd_pos.ne']; ring
    have hu_sq : u ⬝ᵥ u = 1 - 1 / (d : ℝ) := by
      have h11 : allOnesVec d ⬝ᵥ allOnesVec d = (d : ℝ) := by simp [dotProduct, allOnesVec_apply]
      have hss : Pi.single x (1 : ℝ) ⬝ᵥ Pi.single x 1 = (1 : ℝ) := by simp
      have hs1 : Pi.single x (1 : ℝ) ⬝ᵥ allOnesVec d = (1 : ℝ) := by
        simp [single_dotProduct, allOnesVec_apply]
      have h1s : allOnesVec d ⬝ᵥ Pi.single x 1 = (1 : ℝ) := by
        simp [dotProduct_single, allOnesVec_apply]
      dsimp only [u]
      rw [dotProduct_sub, sub_dotProduct, sub_dotProduct, smul_dotProduct, dotProduct_smul,
        smul_dotProduct, dotProduct_smul, hss, hs1, h1s, h11, one_div]
      simp only [smul_eq_mul]
      rw [inv_mul_cancel₀ hd_pos.ne', mul_one]; ring
    let y : Fin d → ℝ := Uᵀ *ᵥ u
    have hy_sq : ∑ i : Fin d, y i ^ 2 = 1 - 1 / (d : ℝ) := by
      rw [← hu_sq]
      calc ∑ i : Fin d, y i ^ 2 = y ⬝ᵥ y := by simp [dotProduct, sq]
        _ = u ⬝ᵥ ((U * Uᵀ) *ᵥ u) := by
            dsimp only [y]; rw [mulVec_dotProduct_swap, Matrix.transpose_transpose,
              Matrix.mulVec_mulVec]
        _ = u ⬝ᵥ u := by rw [hUUt, Matrix.one_mulVec]
    have hy_A : ∑ i : Fin d, y i ^ 2 * lam i = b x := by
      rw [← hA_quad, hA_eq]; symm
      calc u ⬝ᵥ ((U * Matrix.diagonal lam * Uᵀ) *ᵥ u)
          = (Uᵀ *ᵥ u) ⬝ᵥ (Matrix.diagonal lam *ᵥ (Uᵀ *ᵥ u)) := by
            rw [Matrix.mul_assoc U, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
              dotProduct_mulVec_swap]
        _ = ∑ i : Fin d, y i ^ 2 * lam i := by
            simp only [y, dotProduct, Matrix.mulVec_diagonal]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hy_inv : ∑ i : Fin d, y i ^ 2 * (lam i)⁻¹ = u ⬝ᵥ (A⁻¹ *ᵥ u) := by
      rw [hAinv_eq]; symm
      calc u ⬝ᵥ ((U * Matrix.diagonal (fun i ↦ (lam i)⁻¹) * Uᵀ) *ᵥ u)
          = (Uᵀ *ᵥ u) ⬝ᵥ (Matrix.diagonal (fun i ↦ (lam i)⁻¹) *ᵥ (Uᵀ *ᵥ u)) := by
            rw [Matrix.mul_assoc U, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
              dotProduct_mulVec_swap]
        _ = ∑ i : Fin d, y i ^ 2 * (lam i)⁻¹ := by
            simp only [y, dotProduct, Matrix.mulVec_diagonal]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
      (fun i ↦ |y i| * √(lam i)) (fun i ↦ |y i| * √((lam i)⁻¹))
    have hcs1 : ∑ i : Fin d, (|y i| * √(lam i)) * (|y i| * √((lam i)⁻¹)) = 1 - 1 / (d : ℝ) := by
      rw [← hy_sq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show |y i| * √(lam i) * (|y i| * √((lam i)⁻¹)) =
        |y i| ^ 2 * (√(lam i) * √((lam i)⁻¹)) by ring, sq_abs,
        ← Real.sqrt_mul (hlam i).le, mul_inv_cancel₀ (hlam i).ne', Real.sqrt_one, mul_one]
    have hcs2 : ∑ i : Fin d, (|y i| * √(lam i)) ^ 2 = b x := by
      rw [← hy_A]; exact Finset.sum_congr rfl fun i _ ↦ by
        rw [mul_pow, sq_abs, Real.sq_sqrt (hlam i).le]
    have hcs3 : ∑ i : Fin d, (|y i| * √((lam i)⁻¹)) ^ 2 = u ⬝ᵥ (A⁻¹ *ᵥ u) := by
      rw [← hy_inv]; exact Finset.sum_congr rfl fun i _ ↦ by
        rw [mul_pow, sq_abs, Real.sq_sqrt (inv_nonneg.mpr (hlam i).le)]
    rw [hcs1, hcs2, hcs3, hIc_quad] at hcs
    exact (div_le_iff₀' (hb_pos x)).mpr hcs
  have hsum_b : ∑ x : Fin d, b x = Matrix.trace A - (d : ℝ) := by
    simp_rw [b, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
    rfl
  let b_bar : ℝ := (Matrix.trace A - (d : ℝ)) / (d : ℝ)
  have hb_bar_pos : 0 < b_bar := div_pos htr_pos hd_pos
  have hsqrt_ineq : ∀ x : Fin d, (3 - b x / b_bar) / 2 ≤ 1 / √(b x / b_bar) := fun x ↦ by
    have ht_pos : 0 < b x / b_bar := div_pos (hb_pos x) hb_bar_pos
    have hst : 0 < √(b x / b_bar) := Real.sqrt_pos.mpr ht_pos
    have hpoly : 0 ≤ (√(b x / b_bar) - 1) ^ 2 * (√(b x / b_bar) + 2) := by positivity
    have hid0 : 2 - (3 - √(b x / b_bar) ^ 2) * √(b x / b_bar) =
        (√(b x / b_bar) - 1) ^ 2 * (√(b x / b_bar) + 2) := by ring
    rw [Real.sq_sqrt ht_pos.le] at hid0
    rw [div_le_div_iff₀ (by norm_num) hst]; linarith
  have hsum_inv_sqrt : (d : ℝ) / √b_bar ≤ ∑ x : Fin d, 1 / √(b x) := by
    have hsum_t : ∑ x : Fin d, b x / b_bar = (d : ℝ) := by
      rw [← Finset.sum_div, hsum_b]; dsimp only [b_bar]; field_simp [hd_pos.ne', htr_pos.ne']
    have h1 : (d : ℝ) ≤ ∑ x : Fin d, 1 / √(b x / b_bar) := by
      calc (d : ℝ) = ∑ x : Fin d, (3 - b x / b_bar) / 2 := by
            simp_rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
              nsmul_eq_mul, hsum_t]
            ring
        _ ≤ ∑ x : Fin d, 1 / √(b x / b_bar) := Finset.sum_le_sum fun x _ ↦ hsqrt_ineq x
    have hrew : ∀ x : Fin d, 1 / √(b x / b_bar) = √b_bar * (1 / √(b x)) := fun x ↦ by
      rw [Real.sqrt_div (hb_pos x).le]; field_simp [(Real.sqrt_pos.mpr (hb_pos x)).ne',
        (Real.sqrt_pos.mpr hb_bar_pos).ne']
    simp_rw [hrew, ← Finset.mul_sum] at h1
    exact (div_le_iff₀' (Real.sqrt_pos.mpr hb_bar_pos)).mpr h1
  have h1_sub_nn : 0 ≤ 1 - 1 / (d : ℝ) :=
    sub_nonneg.mpr ((div_le_one (a := (1 : ℝ)) hd_pos).mpr (by linarith))
  calc √((d : ℝ) * (((d : ℝ) - 1) ^ 2 / (Matrix.trace A - (d : ℝ))))
      = (1 - 1 / (d : ℝ)) * ((d : ℝ) / √b_bar) := by
        rw [show (1 - 1 / (d : ℝ)) * ((d : ℝ) / √b_bar) = ((d : ℝ) - 1) / √b_bar by
          field_simp [hd_pos.ne']]
        conv_rhs => rw [← Real.sqrt_sq (by linarith : 0 ≤ (d : ℝ) - 1),
          ← Real.sqrt_div (sq_nonneg _)]
        congr 1; dsimp only [b_bar]; field_simp [hd_pos.ne', htr_pos.ne']
    _ ≤ (1 - 1 / (d : ℝ)) * ∑ x : Fin d, 1 / √(b x) :=
        mul_le_mul_of_nonneg_left hsum_inv_sqrt h1_sub_nn
    _ = ∑ x : Fin d, √(((1 - 1 / (d : ℝ)) ^ 2) / b x) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq h1_sub_nn]; ring
    _ ≤ ∑ x : Fin d, √(fisherConstrainedInv P (fun _ ↦ 1 / (d : ℝ)) x x) :=
        Finset.sum_le_sum fun x _ ↦ Real.sqrt_le_sqrt (hIc_lb x)

end SpectralTraceInequality

end Papers.arxiv_2603_11523
