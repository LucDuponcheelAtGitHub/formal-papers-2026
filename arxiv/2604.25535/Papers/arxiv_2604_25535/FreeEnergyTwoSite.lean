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

public import Papers.arxiv_2604_25535.ReplicaOverlap

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Two-Site Gaussian Conditioning for Lemma 8 (Equation (11))

Normalized inner-product Cauchy--Schwarz bound, two-site cavity difference and removal bounds, and
the two-site Gaussian conditioning expectation bound `r12_canonical_two_site_expect`
(Equation (11)), used in `FreeEnergyOverlap.lean` to prove **Lemma 8**.

## Main declarations

- `Papers.arxiv_2604_25535.le_div_sqrt_of_le_div_and_le`: $\min(A / K, M) \le \max(A, M) /
  \sqrt{K}$.
- `Papers.arxiv_2604_25535.abs_inv_mul_dotProduct_le_normN`: normalized Cauchy--Schwarz bound
  $|\frac{1}{n}\langle u, v \rangle| \le \|u\|_n \|v\|_n$.
- `Papers.arxiv_2604_25535.r12_canonical_two_site_diff_sq`, `r12_two_site_p_remove_bound`,
  `r12_canonical_two_site_expect`: two-site cavity difference, removal, and expectation bounds
  (Equation (11)).

## Source correspondence

- Walid Hachem, *The SK model with a sparse variance profile: free energy and AMP-based
  magnetization estimation at high temperature*, `arXiv:2604.25535v2`:
  - Section 2.1 (`arxiv.tex`, lines 819--878): Step 2b (Equation (11)) of Lemma 8.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2604_25535

open MeasureTheory ProbabilityTheory Filter Matrix
open scoped Topology ENNReal NNReal BigOperators

/-! ### Elementary normalized inner-product and $\sqrt{K_n}$ helpers -/

theorem le_div_sqrt_of_le_div_and_le {k x A M : ℝ} (hk : 0 < k)
    (hA : 0 ≤ A) (hM : 0 ≤ M) (hxk : x ≤ A / k) (hxM : x ≤ M) :
    x ≤ max A M / Real.sqrt k := by
  have hsq : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk
  by_cases hk1 : k ≤ 1
  · have hsq1 : Real.sqrt k ≤ 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hk1
    calc x ≤ M := hxM
      _ ≤ M / Real.sqrt k := le_div_self hM hsq hsq1
      _ ≤ max A M / Real.sqrt k := div_le_div_of_nonneg_right (le_max_right A M) hsq.le
  · push Not at hk1
    have hsq_le : Real.sqrt k ≤ k := by
      calc Real.sqrt k ≤ Real.sqrt (k ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith [hk1])
        _ = k := Real.sqrt_sq hk.le
    calc x ≤ A / k := hxk
      _ ≤ A / Real.sqrt k := div_le_div_of_nonneg_left hA hsq hsq_le
      _ ≤ max A M / Real.sqrt k := div_le_div_of_nonneg_right (le_max_left A M) hsq.le

theorem abs_inv_mul_dotProduct_le_normN {n : ℕ} (hn : 0 < n) (u v : Fin n → ℝ) :
    |(n : ℝ)⁻¹ * dotProduct u v| ≤ normN u * normN v := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (normN_nonneg u) (normN_nonneg v))).mp ?_
  rw [sq_abs, mul_pow, mul_pow, normN_sq hn, normN_sq hn]
  have hcs : dotProduct u v ^ 2 ≤ (∑ i : Fin n, u i ^ 2) * ∑ i : Fin n, v i ^ 2 := by
    calc dotProduct u v ^ 2
        = (∑ i : Fin n, u i * v i) ^ 2 := by simp [dotProduct]
      _ ≤ (∑ i : Fin n, u i ^ 2) * ∑ i : Fin n, v i ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  calc ((n : ℝ)⁻¹) ^ 2 * dotProduct u v ^ 2
      ≤ ((n : ℝ)⁻¹) ^ 2 * ((∑ i : Fin n, u i ^ 2) * ∑ i : Fin n, v i ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    _ = ((∑ i : Fin n, u i ^ 2) / (n : ℝ)) * ((∑ i : Fin n, v i ^ 2) / (n : ℝ)) := by
        field_simp [hn'.ne']

/-! ### Two-site cavity difference, removal, and Gaussian conditioning (Equation (11)) -/

theorem r12_canonical_two_site_diff_sq {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {K : ℕ → ℝ}
    {Cs t : ℝ} (hK : SatisfiesAssK S K Cs) (ht : SatisfiesAssHTNonneg t S) (h : ℝ) :
    ∃ C > 0, ∀ {n : ℕ} (_hn : 0 < n) {u : ℝ} (_hu : u ∈ Set.Icc (0 : ℝ) 1)
      {q : Fin n → ℝ} (_hq : ∀ r : Fin n, 0 ≤ q r)
      {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      {W : Ω → Matrix (Fin n) (Fin n) ℝ} {η : Ω → Fin n → ℝ}
      (_hI : IsInterpolatedSKField t (S n) q P W η) {i j : Fin n} (_hij : i ≠ j),
      ∫ ω, (cavityT u {i} i (W ω) h (η ω) - cavityT u {i, j} i (W ω) h (η ω)) ^ 2 ∂P ≤
        C / K n := by
  classical
  obtain ⟨C_rem, hC_rem_pos, hrem⟩ := lemma_preTAP_remove_cavity hK ht h
  have ht0 : 0 ≤ t := ht.nonneg
  have hCs0 : 0 ≤ Cs := hK.cs_pos.le
  refine ⟨t * Cs + C_rem, add_pos_of_nonneg_of_pos (mul_nonneg ht0 hCs0) hC_rem_pos,
    fun {n} hn {u} hu {q} hq {Ω} _ {P} {W} {η} hI {i j} hij ↦ ?_⟩
  have hprob : IsProbabilityMeasure P := hI.isSKMatrix.isProbabilityMeasure
  have hS_vp := hK.isVarianceProfile hn
  let F_lhs (W₀ : Matrix (Fin n) (Fin n) ℝ) (η₀ : Fin n → ℝ) : ℝ :=
    (cavityT u {i} i W₀ h η₀ - cavityT u {i, j} i W₀ h η₀) ^ 2
  have hF_cont : Continuous fun p : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) ↦ F_lhs p.1 p.2 :=
    ((continuous_cavityT u {i} h i).fun_sub (continuous_cavityT u {i, j} h i)).pow 2
  let D_sum (W₀ : Matrix (Fin n) (Fin n) ℝ) (η₀ : Fin n → ℝ) : ℝ :=
    (∑ l : Fin n, W₀ i l *
      (interpCavityMag u {i} W₀ h η₀ l - interpCavityMag u {i, j} W₀ h η₀ l)) ^ 2
  have hpt : ∀ W₀ η₀, F_lhs W₀ η₀ ≤ u * D_sum W₀ η₀ := fun W₀ η₀ ↦ by
    dsimp only [F_lhs, D_sum]
    rw [cavityT_def, cavityT_def]
    have hdiff_eq : (Real.sqrt u * ∑ l : Fin n, W₀ i l * interpCavityMag u {i} W₀ h η₀ l +
          Real.sqrt (1 - u) * η₀ i) -
        (Real.sqrt u * ∑ l : Fin n, W₀ i l * interpCavityMag u {i, j} W₀ h η₀ l +
          Real.sqrt (1 - u) * η₀ i) =
        Real.sqrt u * ∑ l : Fin n, W₀ i l *
          (interpCavityMag u {i} W₀ h η₀ l - interpCavityMag u {i, j} W₀ h η₀ l) := by
      have hsub : ∑ l : Fin n, W₀ i l * interpCavityMag u {i} W₀ h η₀ l -
          ∑ l : Fin n, W₀ i l * interpCavityMag u {i, j} W₀ h η₀ l =
          ∑ l : Fin n, W₀ i l *
            (interpCavityMag u {i} W₀ h η₀ l - interpCavityMag u {i, j} W₀ h η₀ l) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun l _ ↦ by ring
      calc (Real.sqrt u * ∑ l : Fin n, W₀ i l * interpCavityMag u {i} W₀ h η₀ l +
              Real.sqrt (1 - u) * η₀ i) -
            (Real.sqrt u * ∑ l : Fin n, W₀ i l * interpCavityMag u {i, j} W₀ h η₀ l +
              Real.sqrt (1 - u) * η₀ i)
          = Real.sqrt u * (∑ l : Fin n, W₀ i l * interpCavityMag u {i} W₀ h η₀ l -
              ∑ l : Fin n, W₀ i l * interpCavityMag u {i, j} W₀ h η₀ l) := by ring
        _ = Real.sqrt u * ∑ l : Fin n, W₀ i l *
              (interpCavityMag u {i} W₀ h η₀ l - interpCavityMag u {i, j} W₀ h η₀ l) := by
            rw [hsub]
    have h1 : |skTanh h (Real.sqrt u * ∑ l : Fin n, W₀ i l * interpCavityMag u {i} W₀ h η₀ l +
          Real.sqrt (1 - u) * η₀ i) -
        skTanh h (Real.sqrt u * ∑ l : Fin n, W₀ i l * interpCavityMag u {i, j} W₀ h η₀ l +
          Real.sqrt (1 - u) * η₀ i)| ≤
        |Real.sqrt u * ∑ l : Fin n, W₀ i l *
          (interpCavityMag u {i} W₀ h η₀ l - interpCavityMag u {i, j} W₀ h η₀ l)| :=
      (abs_skTanh_sub_le h _ _).trans_eq (congrArg abs hdiff_eq)
    rw [← sq_abs]
    calc _ ≤ (Real.sqrt u * ∑ l : Fin n, W₀ i l *
            (interpCavityMag u {i} W₀ h η₀ l - interpCavityMag u {i, j} W₀ h η₀ l)) ^ 2 := by
          rw [← sq_abs (Real.sqrt u * _)]
          exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = u * (∑ l : Fin n, W₀ i l *
            (interpCavityMag u {i} W₀ h η₀ l - interpCavityMag u {i, j} W₀ h η₀ l)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hu.1]
  rw [integral_eq_all_of_interpolated ht0 hS_vp hq hI (F := F_lhs) hF_cont]
  let μ_all := Measure.pi fun _ : UpperTriIdx n ⊕ Fin n ↦ gaussianReal 0 1
  have hi_mem : i ∈ ({i} : Finset (Fin n)) := Finset.mem_singleton_self i
  let p_pred := siteRowPred hi_mem
  let e_p := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : UpperTriIdx n ⊕ Fin n ↦ ℝ) p_pred
  let μ_in := Measure.pi fun _ : {x // p_pred x} ↦ gaussianReal 0 1
  let μ_out := Measure.pi fun _ : {x // ¬ p_pred x} ↦ gaussianReal 0 1
  have hmp_p : MeasurePreserving e_p μ_all (μ_in.prod μ_out) :=
    measurePreserving_piEquivPiSubtypeProd (fun _ : UpperTriIdx n ⊕ Fin n ↦ gaussianReal 0 1)
      p_pred
  let eq_i := siteRowEquiv hi_mem
  let W_z (z : UpperTriIdx n ⊕ Fin n → ℝ) := canonicalSKMatrix t (S n) (fun e ↦ z (Sum.inl e))
  let η_z (z : UpperTriIdx n ⊕ Fin n → ℝ) := canonicalSKField q (fun k ↦ z (Sum.inr k))
  let diff_m (z : UpperTriIdx n ⊕ Fin n → ℝ) (l : Fin n) : ℝ :=
    interpCavityMag u {i} (W_z z) h (η_z z) l - interpCavityMag u {i, j} (W_z z) h (η_z z) l
  let coeff (z_out : {x // ¬ p_pred x} → ℝ) (x : {x // p_pred x}) : ℝ :=
    match eq_i x with
    | none => 0
    | some l => Real.sqrt (t * S n i l.1) * diff_m (e_p.symm (0, z_out)) l.1
  have hagree : ∀ (z_in : {x // p_pred x} → ℝ) (z_out : {x // ¬ p_pred x} → ℝ)
      (x : UpperTriIdx n ⊕ Fin n), ¬ p_pred x →
      e_p.symm (z_in, z_out) x = e_p.symm (0, z_out) x := fun z_in z_out x hx ↦ by
    dsimp only [e_p]
    simp only [MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, hx, ↓reduceDIte]
  have h_in : ∀ (z_in : {x // p_pred x} → ℝ) (z_out : {x // ¬ p_pred x} → ℝ)
      (y : {x // p_pred x}), e_p.symm (z_in, z_out) y.1 = z_in y := fun z_in z_out y ↦ by
    dsimp only [e_p]
    simp only [MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, y.2, ↓reduceDIte]
  have hinv_diff : ∀ z_in z_out r,
      diff_m (e_p.symm (z_in, z_out)) r = diff_m (e_p.symm (0, z_out)) r := fun z_in z_out r ↦ by
    dsimp only [diff_m, W_z, η_z]
    have h1 := interpCavityMag_invariant_compl u t (S n) hS_vp.isSymm h q {i}
      (fun ha hb hab ↦ hagree z_in z_out _ ((not_siteRowPred_of_notMem hi_mem).1 ha hb hab))
      (fun a ha ↦ hagree z_in z_out _ ((not_siteRowPred_of_notMem hi_mem).2 a ha)) r
    have h2 := interpCavityMag_invariant_compl u t (S n) hS_vp.isSymm h q {i, j}
      (fun {a b} ha hb hab ↦ hagree z_in z_out _ ((not_siteRowPred_of_notMem hi_mem).1
        (fun hmem ↦ ha (Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp hmem))))
        (fun hmem ↦ hb (Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp hmem)))) hab))
      (fun a ha ↦ hagree z_in z_out _ ((not_siteRowPred_of_notMem hi_mem).2 a
        (fun hmem ↦ ha (Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp hmem)))))) r
    rw [h1, h2]
  have hD_eq : ∀ z_in z_out,
      D_sum (W_z (e_p.symm (z_in, z_out))) (η_z (e_p.symm (z_in, z_out))) =
        (∑ x : {x // p_pred x}, coeff z_out x * z_in x) ^ 2 := fun z_in z_out ↦ by
    dsimp only [D_sum]
    congr 1
    have hsum_compl : ∑ l : Fin n,
          W_z (e_p.symm (z_in, z_out)) i l * diff_m (e_p.symm (z_in, z_out)) l =
        ∑ l : ComplIdx ({i} : Finset (Fin n)),
          Real.sqrt (t * S n i l.1) * diff_m (e_p.symm (0, z_out)) l.1 *
            z_in (eq_i.symm (some l)) := by
      rw [← Fintype.sum_subtype_add_sum_subtype (fun l : Fin n ↦ l ∉ ({i} : Finset (Fin n)))]
      have hzero : ∑ l : {l : Fin n // ¬ l ∉ ({i} : Finset (Fin n))},
          W_z (e_p.symm (z_in, z_out)) i l.1 * diff_m (e_p.symm (z_in, z_out)) l.1 = 0 :=
        Finset.sum_eq_zero fun l _ ↦ by
          have hl : l.1 = i := Finset.mem_singleton.mp (Decidable.not_not.mp l.2)
          dsimp only [W_z]
          rw [hl, canonicalSKMatrix_apply_self, zero_mul]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hli : l.1 ≠ i := fun h ↦ l.2 (Finset.mem_singleton.mpr h)
      rw [hinv_diff z_in z_out l.1]
      dsimp only [W_z]
      rw [canonicalSKMatrix_apply_ne t hS_vp.isSymm _ hli.symm, upperIdxPair_symm hli]
      have hs : (eq_i.symm (some l)).1 = Sum.inl (upperIdxPair hli) :=
        (siteRowEquiv_symm_val hi_mem (some l)).trans (siteRowMap_some hi_mem l)
      have hcoord : e_p.symm (z_in, z_out) (Sum.inl (upperIdxPair hli)) =
          z_in (eq_i.symm (some l)) := by
        rw [← hs]; exact h_in z_in z_out (eq_i.symm (some l))
      rw [hcoord]; ring
    rw [hsum_compl, ← Equiv.sum_comp eq_i.symm, Fintype.sum_option]
    dsimp only [coeff]
    simp only [Equiv.apply_symm_apply, zero_mul, zero_add]
  have hD_cont : Continuous fun p : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) ↦ D_sum p.1 p.2 :=
    (continuous_sum_finset _ fun l _ ↦
      (show Continuous fun p : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) ↦ p.1 i l from
        (continuous_apply l).comp ((continuous_apply i).comp continuous_fst)).mul
        ((continuous_interpCavityMag_pair u {i} h l).fun_sub
          (continuous_interpCavityMag_pair u {i, j} h l))).pow 2
  have hD_meas : Measurable fun z : UpperTriIdx n ⊕ Fin n → ℝ ↦ D_sum (W_z z) (η_z z) :=
    hD_cont.measurable.comp (measurable_canonicalPair t (S n) q)
  have hD_prod_int : Integrable (fun p : ({x // p_pred x} → ℝ) × ({x // ¬ p_pred x} → ℝ) ↦
      D_sum (W_z (e_p.symm p)) (η_z (e_p.symm p))) (μ_in.prod μ_out) := by
    let B_c : ℝ := 4 * t * rowSumNorm (S n)
    let dom_fn (p : ({x // p_pred x} → ℝ) × ({x // ¬ p_pred x} → ℝ)) : ℝ :=
      ((Fintype.card {x // p_pred x} : ℝ) * B_c) * ∑ x : {x // p_pred x}, (p.1 x) ^ 2
    have hdom_in : Integrable (fun z_in : {x // p_pred x} → ℝ ↦
        ((Fintype.card {x // p_pred x} : ℝ) * B_c) *
          ∑ x : {x // p_pred x}, (z_in x) ^ 2) μ_in :=
      (integrable_finsetSum Finset.univ fun x _ ↦ by
        have hx := integrable_sq_sum_pi_gaussianReal
          (fun y : {x // p_pred x} ↦ if y = x then (1 : ℝ) else 0)
        simpa using hx).const_mul _
    have hdom_int : Integrable dom_fn (μ_in.prod μ_out) := hdom_in.comp_fst μ_out
    refine hdom_int.mono' (hD_meas.comp e_p.symm.measurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ⟨z_in, z_out⟩ ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hD_eq z_in z_out]
    have hcs : (∑ x : {x // p_pred x}, coeff z_out x * z_in x) ^ 2 ≤
        (Fintype.card {x // p_pred x} : ℝ) *
          ∑ x : {x // p_pred x}, (coeff z_out x * z_in x) ^ 2 := by
      have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset {x // p_pred x})
        (fun _ ↦ (1 : ℝ)) (fun x ↦ coeff z_out x * z_in x)
      simpa [Finset.card_univ] using hsq
    have hcoeff_sq_le : ∀ x : {x // p_pred x}, coeff z_out x ^ 2 ≤ B_c := fun x ↦ by
      dsimp only [coeff, B_c]
      cases eq_i x with
      | none =>
          rw [zero_pow two_ne_zero]
          exact mul_nonneg (mul_nonneg (by positivity) ht0) (rowSumNorm_nonneg (S n))
      | some l =>
          rw [mul_pow, Real.sq_sqrt (mul_nonneg ht0 (hS_vp.nonneg i l.1))]
          have hS_le : S n i l.1 ≤ rowSumNorm (S n) :=
            (le_abs_self (S n i l.1)).trans
              ((Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ l.1)).trans
                (sum_abs_row_le_rowSumNorm (S n) i))
          have hdm_sq : diff_m (e_p.symm (0, z_out)) l.1 ^ 2 ≤ 4 := by
            have hdm : |diff_m (e_p.symm (0, z_out)) l.1| ≤ 2 :=
              (abs_sub _ _).trans (by
                linarith [abs_interpCavityMag_le_one u {i} (W_z (e_p.symm (0, z_out))) h
                    (η_z (e_p.symm (0, z_out))) l.1,
                  abs_interpCavityMag_le_one u {i, j} (W_z (e_p.symm (0, z_out))) h
                    (η_z (e_p.symm (0, z_out))) l.1])
            rw [← sq_abs]
            exact (pow_le_pow_left₀ (abs_nonneg _) hdm 2).trans (by norm_num)
          calc t * S n i l.1 * diff_m (e_p.symm (0, z_out)) l.1 ^ 2
              ≤ (t * rowSumNorm (S n)) * 4 := mul_le_mul
                (mul_le_mul_of_nonneg_left hS_le ht0) hdm_sq (sq_nonneg _)
                (mul_nonneg ht0 (rowSumNorm_nonneg (S n)))
            _ = 4 * t * rowSumNorm (S n) := by ring
    calc (∑ x : {x // p_pred x}, coeff z_out x * z_in x) ^ 2
        ≤ (Fintype.card {x // p_pred x} : ℝ) *
            ∑ x : {x // p_pred x}, (coeff z_out x * z_in x) ^ 2 := hcs
      _ ≤ (Fintype.card {x // p_pred x} : ℝ) *
            ∑ x : {x // p_pred x}, B_c * (z_in x) ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ ?_)
            (Nat.cast_nonneg _)
          rw [mul_pow]; exact mul_le_mul_of_nonneg_right (hcoeff_sq_le x) (sq_nonneg _)
      _ = dom_fn (z_in, z_out) := by
          dsimp only [dom_fn]; rw [← Finset.mul_sum]; ring
  have hD_int : Integrable (fun z : UpperTriIdx n ⊕ Fin n → ℝ ↦ u * D_sum (W_z z) (η_z z))
      μ_all :=
    (((hmp_p.symm e_p).integrable_comp_emb e_p.symm.measurableEmbedding
      (g := fun z ↦ D_sum (W_z z) (η_z z))).mp hD_prod_int).const_mul u
  have hF_int_all : Integrable (fun z : UpperTriIdx n ⊕ Fin n → ℝ ↦ F_lhs (W_z z) (η_z z))
      μ_all :=
    integrable_all_cont_bound t (S n) q hF_cont (B := 4) fun W₀ η₀ ↦ by
      dsimp only [F_lhs]
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      have hsub : |cavityT u {i} i W₀ h η₀ - cavityT u {i, j} i W₀ h η₀| ≤ 2 :=
        (abs_sub _ _).trans (by
          linarith [abs_cavityT_le_one u {i} i W₀ h η₀, abs_cavityT_le_one u {i, j} i W₀ h η₀])
      exact (pow_le_pow_left₀ (abs_nonneg _) hsub 2).trans (by norm_num)
  let G_out (z : UpperTriIdx n ⊕ Fin n → ℝ) : ℝ :=
    ∑ l : ComplIdx ({i} : Finset (Fin n)), t * S n i l.1 * diff_m z l.1 ^ 2
  have hG_int_l : ∀ l : ComplIdx ({i} : Finset (Fin n)),
      Integrable (fun z : UpperTriIdx n ⊕ Fin n → ℝ ↦ diff_m z l.1 ^ 2) μ_all := fun l ↦
    integrable_all_cont_bound t (S n) q
      (F := fun W₀ η₀ ↦ (interpCavityMag u {i} W₀ h η₀ l.1 -
        interpCavityMag u {i, j} W₀ h η₀ l.1) ^ 2)
      (((continuous_interpCavityMag_pair u {i} h l.1).fun_sub
        (continuous_interpCavityMag_pair u {i, j} h l.1)).pow 2) (B := 4) fun W₀ η₀ ↦ by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      have hsub : |interpCavityMag u {i} W₀ h η₀ l.1 -
          interpCavityMag u {i, j} W₀ h η₀ l.1| ≤ 2 :=
        (abs_sub _ _).trans (by
          linarith [abs_interpCavityMag_le_one u {i} W₀ h η₀ l.1,
            abs_interpCavityMag_le_one u {i, j} W₀ h η₀ l.1])
      exact (pow_le_pow_left₀ (abs_nonneg _) hsub 2).trans (by norm_num)
  have hG_int_all : Integrable G_out μ_all :=
    integrable_finsetSum Finset.univ fun l _ ↦ (hG_int_l l).const_mul _
  have hG_prod_int : Integrable (fun p ↦ G_out (e_p.symm p)) (μ_in.prod μ_out) :=
    (hmp_p.symm e_p).integrable_comp_of_integrable hG_int_all
  have hD_eval : ∫ z, u * D_sum (W_z z) (η_z z) ∂μ_all = u * ∫ z, G_out z ∂μ_all := by
    rw [integral_const_mul, ← (hmp_p.symm e_p).integral_comp' (fun z ↦ D_sum (W_z z) (η_z z)),
      ← (hmp_p.symm e_p).integral_comp' G_out,
      integral_prod_symm _ hD_prod_int, integral_prod_symm _ hG_prod_int]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun z_out ↦ ?_)
    have hL : (∫ z_in, D_sum (W_z (e_p.symm (z_in, z_out)))
          (η_z (e_p.symm (z_in, z_out))) ∂μ_in) =
        ∑ x : {x // p_pred x}, coeff z_out x ^ 2 := by
      simp_rw [hD_eq]
      exact integral_sq_sum_pi_gaussianReal (coeff z_out)
    have hcoeff_sq : ∑ x : {x // p_pred x}, coeff z_out x ^ 2 = G_out (e_p.symm (0, z_out)) := by
      rw [← Equiv.sum_comp eq_i.symm, Fintype.sum_option]
      dsimp only [coeff, G_out]
      simp only [Equiv.apply_symm_apply, zero_pow two_ne_zero, zero_add]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (mul_nonneg ht0 (hS_vp.nonneg i l.1))]
    have hR : (∫ z_in, G_out (e_p.symm (z_in, z_out)) ∂μ_in) = G_out (e_p.symm (0, z_out)) := by
      have hinv_G : ∀ z_in, G_out (e_p.symm (z_in, z_out)) = G_out (e_p.symm (0, z_out)) :=
        fun z_in ↦ Finset.sum_congr rfl fun l _ ↦ by rw [hinv_diff z_in z_out l.1]
      simp_rw [hinv_G]
      rw [integral_const, probReal_univ, one_smul]
    dsimp only
    rw [hL, hcoeff_sq, hR]
  have hG_bound : ∫ z, G_out z ∂μ_all ≤ (t * Cs + C_rem) / K n := by
    dsimp only [G_out]
    rw [integral_finsetSum Finset.univ fun l _ ↦ (hG_int_l l).const_mul _]
    have hl_bound : ∀ l : ComplIdx ({i} : Finset (Fin n)),
        ∫ z, t * S n i l.1 * diff_m z l.1 ^ 2 ∂μ_all ≤
          (if l.1 = j then t * Cs / K n else t * S n i l.1 * (C_rem / K n)) := fun l ↦ by
      rw [integral_const_mul]
      have hback : ∫ z, diff_m z l.1 ^ 2 ∂μ_all = ∫ ω, (interpCavityMag u {i} (W ω) h (η ω) l.1 -
          interpCavityMag u {i, j} (W ω) h (η ω) l.1) ^ 2 ∂P :=
        (integral_eq_all_of_interpolated ht0 hS_vp hq hI
          (F := fun W₀ η₀ ↦ (interpCavityMag u {i} W₀ h η₀ l.1 -
            interpCavityMag u {i, j} W₀ h η₀ l.1) ^ 2)
          (((continuous_interpCavityMag_pair u {i} h l.1).fun_sub
            (continuous_interpCavityMag_pair u {i, j} h l.1)).pow 2)).symm
      rw [hback]
      by_cases hlj : l.1 = j
      · simp only [hlj, ↓reduceIte]
        have hj_mem : j ∈ ({i, j} : Finset (Fin n)) := by simp
        have h1 : ∫ ω, (interpCavityMag u {i} (W ω) h (η ω) j -
              interpCavityMag u {i, j} (W ω) h (η ω) j) ^ 2 ∂P ≤ 1 := by
          have hm_int : Integrable (fun ω ↦ (interpCavityMag u {i} (W ω) h (η ω) j -
              interpCavityMag u {i, j} (W ω) h (η ω) j) ^ 2) P :=
            integrable_interp_cont_bound hI
              (F := fun W₀ η₀ ↦ (interpCavityMag u {i} W₀ h η₀ j -
                interpCavityMag u {i, j} W₀ h η₀ j) ^ 2)
              (((continuous_interpCavityMag_pair u {i} h j).fun_sub
                (continuous_interpCavityMag_pair u {i, j} h j)).pow 2) (B := 4) fun W₀ η₀ ↦ by
              rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
              have hsub : |interpCavityMag u {i} W₀ h η₀ j -
                  interpCavityMag u {i, j} W₀ h η₀ j| ≤ 2 :=
                (abs_sub _ _).trans (by
                  linarith [abs_interpCavityMag_le_one u {i} W₀ h η₀ j,
                    abs_interpCavityMag_le_one u {i, j} W₀ h η₀ j])
              exact (pow_le_pow_left₀ (abs_nonneg _) hsub 2).trans (by norm_num)
          calc ∫ ω, (interpCavityMag u {i} (W ω) h (η ω) j -
                  interpCavityMag u {i, j} (W ω) h (η ω) j) ^ 2 ∂P
              ≤ ∫ _ω, (1 : ℝ) ∂P := integral_mono hm_int (integrable_const 1) fun ω ↦ by
                rw [interpCavityMag_of_mem u _ h _ hj_mem, sub_zero, ← sq_abs]
                exact pow_le_one₀ (abs_nonneg _) (abs_interpCavityMag_le_one u {i} _ h _ j)
            _ = 1 := by simp
        calc t * S n i j * ∫ ω, (interpCavityMag u {i} (W ω) h (η ω) j -
                interpCavityMag u {i, j} (W ω) h (η ω) j) ^ 2 ∂P
            ≤ t * S n i j * 1 := mul_le_mul_of_nonneg_left h1
              (mul_nonneg ht0 (hS_vp.nonneg i j))
          _ ≤ t * (Cs * (K n)⁻¹) := by
              rw [mul_one]
              exact mul_le_mul_of_nonneg_left (hK.entry_le hn i j) ht0
          _ = t * Cs / K n := by ring
      · simp only [hlj, ↓reduceIte]
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg ht0 (hS_vp.nonneg i l.1))
        have hj_not : j ∉ ({i} : Finset (Fin n)) := Finset.notMem_singleton.mpr hij.symm
        have hins : insert j ({i} : Finset (Fin n)) = ({i, j} : Finset (Fin n)) :=
          Finset.pair_comm j i
        simpa only [hins] using hrem hn hu hq hI {i} hj_not l.2 hlj
    have hj_mem_compl :
        (⟨j, Finset.notMem_singleton.mpr hij.symm⟩ : ComplIdx ({i} : Finset (Fin n))) ∈
          Finset.univ := Finset.mem_univ _
    calc ∑ l : ComplIdx ({i} : Finset (Fin n)), ∫ z, t * S n i l.1 * diff_m z l.1 ^ 2 ∂μ_all
        ≤ ∑ l : ComplIdx ({i} : Finset (Fin n)),
            (if l.1 = j then t * Cs / K n else t * S n i l.1 * (C_rem / K n)) :=
          Finset.sum_le_sum fun l _ ↦ hl_bound l
      _ ≤ ∑ l : ComplIdx ({i} : Finset (Fin n)),
            ((if l.1 = j then t * Cs / K n else 0) + t * S n i l.1 * (C_rem / K n)) := by
          refine Finset.sum_le_sum fun l _ ↦ ?_
          split_ifs
          · exact le_add_of_nonneg_right
              (mul_nonneg (mul_nonneg ht0 (hS_vp.nonneg i l.1))
                (div_nonneg hC_rem_pos.le (hK.isSparsityScale.pos hn).le))
          · rw [zero_add]
      _ = (∑ l : ComplIdx ({i} : Finset (Fin n)), if l.1 = j then t * Cs / K n else 0) +
            (t * ∑ l : ComplIdx ({i} : Finset (Fin n)), S n i l.1) * (C_rem / K n) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul]
          congr 1; rw [Finset.mul_sum]
      _ ≤ t * Cs / K n + 1 * (C_rem / K n) := by
          refine add_le_add ?_ (mul_le_mul_of_nonneg_right ?_
            (div_nonneg hC_rem_pos.le (hK.isSparsityScale.pos hn).le))
          · have hsub_eq : ∀ l : ComplIdx ({i} : Finset (Fin n)),
                (if l.1 = j then t * Cs / K n else 0) =
                  if l = ⟨j, Finset.notMem_singleton.mpr hij.symm⟩ then t * Cs / K n else 0 :=
              fun l ↦ by
                by_cases h : l.1 = j
                · have h' : l = ⟨j, Finset.notMem_singleton.mpr hij.symm⟩ := Subtype.ext h
                  simp [h']
                · have h' : l ≠ ⟨j, Finset.notMem_singleton.mpr hij.symm⟩ :=
                    fun heq ↦ h (congrArg Subtype.val heq)
                  simp [h, h']
            simp_rw [hsub_eq]
            simp [Finset.sum_ite_eq', hj_mem_compl]
          · calc t * ∑ l : ComplIdx ({i} : Finset (Fin n)), S n i l.1
                ≤ t * ∑ l : Fin n, S n i l := by
                  refine mul_le_mul_of_nonneg_left ?_ ht0
                  rw [← Fintype.sum_subtype_add_sum_subtype
                    (fun l : Fin n ↦ l ∉ ({i} : Finset (Fin n)))]
                  exact le_add_of_nonneg_right
                    (Finset.sum_nonneg fun l _ ↦ hS_vp.nonneg i l.1)
              _ ≤ t * rowSumNorm (S n) :=
                  mul_le_mul_of_nonneg_left (sum_row_le_rowSumNorm_of_nonneg hS_vp.nonneg i)
                    ht0
              _ ≤ 1 := (mul_rowSumNorm_lt_one hK ht hn).le
      _ = (t * Cs + C_rem) / K n := by ring
  calc ∫ z, F_lhs (W_z z) (η_z z) ∂μ_all
      ≤ ∫ z, u * D_sum (W_z z) (η_z z) ∂μ_all :=
        integral_mono hF_int_all hD_int fun z ↦ hpt (W_z z) (η_z z)
    _ = u * ∫ z, G_out z ∂μ_all := hD_eval
    _ ≤ 1 * ((t * Cs + C_rem) / K n) := by
        refine mul_le_mul hu.2 hG_bound ?_ zero_le_one
        exact integral_nonneg fun z ↦ Finset.sum_nonneg fun l _ ↦
          mul_nonneg (mul_nonneg ht0 (hS_vp.nonneg i l.1)) (sq_nonneg _)
    _ = (t * Cs + C_rem) / K n := one_mul _

theorem r12_two_site_p_remove_bound {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {K : ℕ → ℝ}
    {Cs t : ℝ} (hK : SatisfiesAssK S K Cs) (ht : SatisfiesAssHTNonneg t S) (h : ℝ) :
    ∃ C > 0, ∀ {n : ℕ} (_hn : 0 < n) {u : ℝ} (_hu : u ∈ Set.Icc (0 : ℝ) 1)
      {q : Fin n → ℝ} (_hq : ∀ r : Fin n, 0 ≤ q r)
      {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      {W : Ω → Matrix (Fin n) (Fin n) ℝ} {η : Ω → Fin n → ℝ}
      (_hI : IsInterpolatedSKField t (S n) q P W η) {i j : Fin n} (_hij : i ≠ j),
      ∫ ω, |cavityP u t (S n) {i, j} i (W ω) h (η ω) -
          cavityP u t (S n) ∅ i (W ω) h (η ω)| ∂P ≤
        C / Real.sqrt (K n) := by
  classical
  obtain ⟨C_rem, hC_rem_pos, hrem⟩ := lemma_preTAP_remove_cavity hK ht h
  have ht0 : 0 ≤ t := ht.nonneg
  have hCs0 : 0 ≤ Cs := hK.cs_pos.le
  let C_j : ℝ := max (2 * t * Cs) 2
  let C_res : ℝ := 4 * Real.sqrt C_rem
  refine ⟨C_j + C_res, by positivity,
    fun {n} hn {u} hu {q} hq {Ω} _ {P} {W} {η} hI {i j} hij ↦ ?_⟩
  have hprob : IsProbabilityMeasure P := hI.isSKMatrix.isProbabilityMeasure
  have hS_vp := hK.isVarianceProfile hn
  have hK_pos : 0 < K n := hK.isSparsityScale.pos hn
  have hrem_int : ∀ l : Fin n, Integrable (fun ω ↦
      |interpCavityMag u {i, j} (W ω) h (η ω) l - interpCavityMag u ∅ (W ω) h (η ω) l|) P :=
    fun l ↦ integrable_interp_cont_bound hI
      (F := fun W₀ η₀ ↦ |interpCavityMag u {i, j} W₀ h η₀ l - interpCavityMag u ∅ W₀ h η₀ l|)
      ((continuous_interpCavityMag_pair u {i, j} h l).fun_sub
        (continuous_interpCavityMag_pair u ∅ h l)).abs (B := 2) fun W₀ η₀ ↦ by
      rw [abs_abs]; exact (abs_sub _ _).trans (by
        linarith [abs_interpCavityMag_le_one u {i, j} W₀ h η₀ l,
          abs_interpCavityMag_le_one u ∅ W₀ h η₀ l])
  have hdiff_int : Integrable (fun ω ↦
      |cavityP u t (S n) {i, j} i (W ω) h (η ω) - cavityP u t (S n) ∅ i (W ω) h (η ω)|) P :=
    integrable_interp_cont_bound hI
      (F := fun W₀ η₀ ↦ |cavityP u t (S n) {i, j} i W₀ h η₀ -
        cavityP u t (S n) ∅ i W₀ h η₀|)
      ((continuous_cavityP u t (S n) {i, j} h i).fun_sub
        (continuous_cavityP u t (S n) ∅ h i)).abs (B := 2 * (t * rowSumNorm (S n))) fun W₀ η₀ ↦ by
      rw [abs_abs]; exact (abs_sub _ _).trans (by
        linarith [abs_cavityP_le (u := u) ht0 hS_vp.nonneg {i, j} i W₀ h η₀,
          abs_cavityP_le (u := u) ht0 hS_vp.nonneg ∅ i W₀ h η₀])
  have hrhs_int : Integrable (fun ω ↦ ∑ l : Fin n, (2 * t * S n i l) *
      |interpCavityMag u {i, j} (W ω) h (η ω) l - interpCavityMag u ∅ (W ω) h (η ω) l|) P :=
    integrable_finsetSum Finset.univ fun l _ ↦ (hrem_int l).const_mul _
  have hl_bound : ∀ l : Fin n,
      (2 * t * S n i l) * ∫ ω, |interpCavityMag u {i, j} (W ω) h (η ω) l -
        interpCavityMag u ∅ (W ω) h (η ω) l| ∂P ≤
      (if l = j then C_j / Real.sqrt (K n) else (2 * t * S n i l) *
        (2 * Real.sqrt C_rem / Real.sqrt (K n))) := fun l ↦ by
    by_cases hlj : l = j
    · subst hlj
      simp only [↓reduceIte]
      have hj_mem : l ∈ ({i, l} : Finset (Fin n)) := by simp
      have hint1 : ∫ ω, |interpCavityMag u {i, l} (W ω) h (η ω) l -
            interpCavityMag u ∅ (W ω) h (η ω) l| ∂P ≤ 1 := by
        calc ∫ ω, |interpCavityMag u {i, l} (W ω) h (η ω) l -
                interpCavityMag u ∅ (W ω) h (η ω) l| ∂P
            ≤ ∫ _ω, (1 : ℝ) ∂P := integral_mono (hrem_int l) (integrable_const 1) fun ω ↦ by
              rw [interpCavityMag_of_mem u _ h _ hj_mem, zero_sub, abs_neg]
              exact abs_interpCavityMag_le_one u ∅ _ h _ l
          _ = 1 := by simp
      have h2tS_le : 2 * t * S n i l ≤ 2 * t * Cs / K n :=
        (mul_le_mul_of_nonneg_left (hK.entry_le hn i l) (mul_nonneg zero_le_two ht0)).trans_eq
          (by ring)
      have h2tS_le2 : 2 * t * S n i l ≤ 2 := by
        have hS_le : S n i l ≤ rowSumNorm (S n) :=
          (le_abs_self _).trans ((Finset.single_le_sum (fun _ _ ↦ abs_nonneg _)
            (Finset.mem_univ l)).trans (sum_abs_row_le_rowSumNorm (S n) i))
        have h21 : t * S n i l ≤ 1 :=
          (mul_le_mul_of_nonneg_left hS_le ht0).trans (mul_rowSumNorm_lt_one hK ht hn).le
        linarith
      have hsqrt_le : 2 * t * S n i l ≤ C_j / Real.sqrt (K n) :=
        le_div_sqrt_of_le_div_and_le hK_pos (by positivity) zero_le_two h2tS_le h2tS_le2
      calc (2 * t * S n i l) * ∫ ω, |interpCavityMag u {i, l} (W ω) h (η ω) l -
              interpCavityMag u ∅ (W ω) h (η ω) l| ∂P
          ≤ (2 * t * S n i l) * 1 :=
            mul_le_mul_of_nonneg_left hint1 (mul_nonneg (mul_nonneg zero_le_two ht0)
              (hS_vp.nonneg i l))
        _ = 2 * t * S n i l := mul_one _
        _ ≤ C_j / Real.sqrt (K n) := hsqrt_le
    · simp only [hlj, ↓reduceIte]
      by_cases hli : l = i
      · rw [hli, hS_vp.diag_zero i, mul_zero, zero_mul]
        exact mul_nonneg le_rfl (div_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _))
          (Real.sqrt_nonneg _))
      · refine mul_le_mul_of_nonneg_left ?_
          (mul_nonneg (mul_nonneg zero_le_two ht0) (hS_vp.nonneg i l))
        have htri : ∫ ω, |interpCavityMag u {i, j} (W ω) h (η ω) l -
              interpCavityMag u ∅ (W ω) h (η ω) l| ∂P ≤
            ∫ ω, |interpCavityMag u {i, j} (W ω) h (η ω) l -
              interpCavityMag u {i} (W ω) h (η ω) l| ∂P +
            ∫ ω, |interpCavityMag u {i} (W ω) h (η ω) l -
              interpCavityMag u ∅ (W ω) h (η ω) l| ∂P := by
          have h1_int : Integrable (fun ω ↦ |interpCavityMag u {i, j} (W ω) h (η ω) l -
              interpCavityMag u {i} (W ω) h (η ω) l|) P :=
            integrable_interp_cont_bound hI
              (F := fun W₀ η₀ ↦ |interpCavityMag u {i, j} W₀ h η₀ l -
                interpCavityMag u {i} W₀ h η₀ l|)
              ((continuous_interpCavityMag_pair u {i, j} h l).fun_sub
                (continuous_interpCavityMag_pair u {i} h l)).abs (B := 2) fun W₀ η₀ ↦ by
              rw [abs_abs]; exact (abs_sub _ _).trans (by
                linarith [abs_interpCavityMag_le_one u {i, j} W₀ h η₀ l,
                  abs_interpCavityMag_le_one u {i} W₀ h η₀ l])
          have h2_int : Integrable (fun ω ↦ |interpCavityMag u {i} (W ω) h (η ω) l -
              interpCavityMag u ∅ (W ω) h (η ω) l|) P :=
            integrable_interp_cont_bound hI
              (F := fun W₀ η₀ ↦ |interpCavityMag u {i} W₀ h η₀ l -
                interpCavityMag u ∅ W₀ h η₀ l|)
              ((continuous_interpCavityMag_pair u {i} h l).fun_sub
                (continuous_interpCavityMag_pair u ∅ h l)).abs (B := 2) fun W₀ η₀ ↦ by
              rw [abs_abs]; exact (abs_sub _ _).trans (by
                linarith [abs_interpCavityMag_le_one u {i} W₀ h η₀ l,
                  abs_interpCavityMag_le_one u ∅ W₀ h η₀ l])
          calc ∫ ω, |interpCavityMag u {i, j} (W ω) h (η ω) l -
                  interpCavityMag u ∅ (W ω) h (η ω) l| ∂P
              ≤ ∫ ω, (|interpCavityMag u {i, j} (W ω) h (η ω) l -
                    interpCavityMag u {i} (W ω) h (η ω) l| +
                  |interpCavityMag u {i} (W ω) h (η ω) l -
                    interpCavityMag u ∅ (W ω) h (η ω) l|) ∂P :=
                integral_mono (hrem_int l) (h1_int.fun_add h2_int)
                  fun ω ↦ abs_sub_le _ _ _
            _ = _ := integral_add h1_int h2_int
        have hj_not : j ∉ ({i} : Finset (Fin n)) := Finset.notMem_singleton.mpr hij.symm
        have hl_not : l ∉ ({i} : Finset (Fin n)) := Finset.notMem_singleton.mpr hli
        have hins : insert j ({i} : Finset (Fin n)) = ({i, j} : Finset (Fin n)) :=
          Finset.pair_comm j i
        have hb1 : ∫ ω, |interpCavityMag u {i, j} (W ω) h (η ω) l -
              interpCavityMag u {i} (W ω) h (η ω) l| ∂P ≤ Real.sqrt C_rem / Real.sqrt (K n) :=
          integral_abs_sub_le_sqrt_of_cont hI (continuous_interpCavityMag_pair u {i, j} h l)
            (continuous_interpCavityMag_pair u {i} h l) zero_le_one
            (fun W₀ η₀ ↦ abs_interpCavityMag_le_one u {i, j} W₀ h η₀ l)
            (fun W₀ η₀ ↦ abs_interpCavityMag_le_one u {i} W₀ h η₀ l) hC_rem_pos.le
            (by
              calc ∫ ω, (interpCavityMag u {i, j} (W ω) h (η ω) l -
                      interpCavityMag u {i} (W ω) h (η ω) l) ^ 2 ∂P
                  = ∫ ω, (interpCavityMag u {i} (W ω) h (η ω) l -
                      interpCavityMag u {i, j} (W ω) h (η ω) l) ^ 2 ∂P :=
                    integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ sub_sq_comm _ _)
                _ ≤ C_rem / K n := by
                    simpa only [hins] using hrem hn hu hq hI {i} hj_not hl_not hlj)
        have hb2 : ∫ ω, |interpCavityMag u {i} (W ω) h (η ω) l -
              interpCavityMag u ∅ (W ω) h (η ω) l| ∂P ≤ Real.sqrt C_rem / Real.sqrt (K n) :=
          integral_abs_sub_le_sqrt_of_cont hI (continuous_interpCavityMag_pair u {i} h l)
            (continuous_interpCavityMag_pair u ∅ h l) zero_le_one
            (fun W₀ η₀ ↦ abs_interpCavityMag_le_one u {i} W₀ h η₀ l)
            (fun W₀ η₀ ↦ abs_interpCavityMag_le_one u ∅ W₀ h η₀ l) hC_rem_pos.le
            (by
              calc ∫ ω, (interpCavityMag u {i} (W ω) h (η ω) l -
                      interpCavityMag u ∅ (W ω) h (η ω) l) ^ 2 ∂P
                  = ∫ ω, (interpCavityMag u ∅ (W ω) h (η ω) l -
                      interpCavityMag u {i} (W ω) h (η ω) l) ^ 2 ∂P :=
                    integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ sub_sq_comm _ _)
                _ ≤ C_rem / K n := by
                    simpa using hrem hn hu hq hI ∅ (Finset.notMem_empty i)
                      (Finset.notMem_empty l) hli)
        calc ∫ ω, |interpCavityMag u {i, j} (W ω) h (η ω) l -
                interpCavityMag u ∅ (W ω) h (η ω) l| ∂P
            ≤ Real.sqrt C_rem / Real.sqrt (K n) + Real.sqrt C_rem / Real.sqrt (K n) :=
              htri.trans (add_le_add hb1 hb2)
          _ = 2 * Real.sqrt C_rem / Real.sqrt (K n) := by ring
  calc ∫ ω, |cavityP u t (S n) {i, j} i (W ω) h (η ω) -
          cavityP u t (S n) ∅ i (W ω) h (η ω)| ∂P
      ≤ ∫ ω, ∑ l : Fin n, (2 * t * S n i l) *
          |interpCavityMag u {i, j} (W ω) h (η ω) l -
            interpCavityMag u ∅ (W ω) h (η ω) l| ∂P :=
        integral_mono hdiff_int hrhs_int fun ω ↦
          abs_cavityP_sub_le ht0 hS_vp.nonneg {i, j} ∅ i (W ω) h (η ω)
    _ = ∑ l : Fin n, (2 * t * S n i l) *
          ∫ ω, |interpCavityMag u {i, j} (W ω) h (η ω) l -
            interpCavityMag u ∅ (W ω) h (η ω) l| ∂P := by
        rw [integral_finsetSum Finset.univ fun l _ ↦ (hrem_int l).const_mul _]
        exact Finset.sum_congr rfl fun l _ ↦ integral_const_mul _ _
    _ ≤ ∑ l : Fin n, (if l = j then C_j / Real.sqrt (K n) else
          (2 * t * S n i l) * (2 * Real.sqrt C_rem / Real.sqrt (K n))) :=
        Finset.sum_le_sum fun l _ ↦ hl_bound l
    _ ≤ ∑ l : Fin n, ((if l = j then C_j / Real.sqrt (K n) else 0) +
          (2 * t * S n i l) * (2 * Real.sqrt C_rem / Real.sqrt (K n))) := by
        refine Finset.sum_le_sum fun l _ ↦ ?_
        split_ifs
        · exact le_add_of_nonneg_right
            (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two ht0) (hS_vp.nonneg i l))
              (div_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)))
        · rw [zero_add]
    _ = C_j / Real.sqrt (K n) +
          (2 * (t * ∑ l : Fin n, S n i l)) * (2 * Real.sqrt C_rem / Real.sqrt (K n)) := by
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.sum_mul]
        congr 2; rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ ↦ by ring
    _ ≤ C_j / Real.sqrt (K n) + (2 * 1) * (2 * Real.sqrt C_rem / Real.sqrt (K n)) := by
        gcongr
        exact (mul_le_mul_of_nonneg_left (sum_row_le_rowSumNorm_of_nonneg hS_vp.nonneg i)
          ht0).trans (mul_rowSumNorm_lt_one hK ht hn).le
    _ = (C_j + C_res) / Real.sqrt (K n) := by dsimp only [C_res]; ring

private lemma r12_two_site_step2_eq {n : ℕ} {u t h : ℝ} (ht0 : 0 ≤ t)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) {S₀ : Matrix (Fin n) (Fin n) ℝ} (hS_vp : IsVarianceProfile S₀)
    {q : Fin n → ℝ} (hq : ∀ r : Fin n, 0 ≤ q r) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Ω → Matrix (Fin n) (Fin n) ℝ} {η : Ω → Fin n → ℝ}
    (hI : IsInterpolatedSKField t S₀ q P W η) {i j : Fin n} (hij : i ≠ j) :
    ∫ ω, cavityT u {i, j} i (W ω) h (η ω) ^ 2 * cavityT u {i, j} j (W ω) h (η ω) ^ 2 ∂P =
      ∫ ω, skOverlapFun h (u * cavityP u t S₀ {i, j} i (W ω) h (η ω) + (1 - u) * q i) *
        skOverlapFun h (u * cavityP u t S₀ {i, j} j (W ω) h (η ω) + (1 - u) * q j) ∂P := by
  classical
  let B : Finset (Fin n) := {i, j}
  have hiB : i ∈ B := by simp [B]
  have hjB : j ∈ B := by simp [B]
  let T_ij (r : Fin n) (W₀ : Matrix (Fin n) (Fin n) ℝ) (η₀ : Fin n → ℝ) : ℝ :=
    cavityT u B r W₀ h η₀
  let p_cav (r : Fin n) (W₀ : Matrix (Fin n) (Fin n) ℝ) (η₀ : Fin n → ℝ) : ℝ :=
    cavityP u t S₀ B r W₀ h η₀
  have hT_cont : ∀ r, Continuous fun p : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) ↦
      T_ij r p.1 p.2 := fun r ↦ continuous_cavityT u B h r
  have hg_cav_cont : Continuous fun p : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) ↦
      skOverlapFun h (u * p_cav i p.1 p.2 + (1 - u) * q i) *
        skOverlapFun h (u * p_cav j p.1 p.2 + (1 - u) * q j) :=
    ((continuous_skOverlapFun h).comp
      ((continuous_const.mul (continuous_cavityP u t S₀ B h i)).add continuous_const)).fun_mul
      ((continuous_skOverlapFun h).comp
        ((continuous_const.mul (continuous_cavityP u t S₀ B h j)).add continuous_const))
  rw [integral_eq_all_of_interpolated ht0 hS_vp hq hI
      (F := fun W₀ η₀ ↦ T_ij i W₀ η₀ ^ 2 * T_ij j W₀ η₀ ^ 2)
      (((hT_cont i).pow 2).fun_mul ((hT_cont j).pow 2)),
    integral_eq_all_of_interpolated ht0 hS_vp hq hI
      (F := fun W₀ η₀ ↦ skOverlapFun h (u * p_cav i W₀ η₀ + (1 - u) * q i) *
        skOverlapFun h (u * p_cav j W₀ η₀ + (1 - u) * q j)) hg_cav_cont]
  let μ_all := Measure.pi fun _ : UpperTriIdx n ⊕ Fin n ↦ gaussianReal 0 1
  let p_ij : UpperTriIdx n ⊕ Fin n → Prop := fun x ↦ siteRowPred hiB x ∨ siteRowPred hjB x
  let e_ij := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : UpperTriIdx n ⊕ Fin n ↦ ℝ) p_ij
  let μ_in := Measure.pi fun _ : {x // p_ij x} ↦ gaussianReal 0 1
  let μ_out := Measure.pi fun _ : {x // ¬ p_ij x} ↦ gaussianReal 0 1
  have hmp_ij : MeasurePreserving e_ij μ_all (μ_in.prod μ_out) :=
    measurePreserving_piEquivPiSubtypeProd (fun _ : UpperTriIdx n ⊕ Fin n ↦ gaussianReal 0 1)
      p_ij
  let W_z (z : UpperTriIdx n ⊕ Fin n → ℝ) := canonicalSKMatrix t S₀ (fun e ↦ z (Sum.inl e))
  let η_z (z : UpperTriIdx n ⊕ Fin n → ℝ) := canonicalSKField q (fun k ↦ z (Sum.inr k))
  let F_L (z : UpperTriIdx n ⊕ Fin n → ℝ) : ℝ :=
    T_ij i (W_z z) (η_z z) ^ 2 * T_ij j (W_z z) (η_z z) ^ 2
  let F_R (z : UpperTriIdx n ⊕ Fin n → ℝ) : ℝ :=
    skOverlapFun h (u * p_cav i (W_z z) (η_z z) + (1 - u) * q i) *
      skOverlapFun h (u * p_cav j (W_z z) (η_z z) + (1 - u) * q j)
  have hFL_int : Integrable (fun p ↦ F_L (e_ij.symm p)) (μ_in.prod μ_out) :=
    (hmp_ij.symm e_ij).integrable_comp_of_integrable
      (integrable_all_cont_bound t S₀ q
        (F := fun W₀ η₀ ↦ T_ij i W₀ η₀ ^ 2 * T_ij j W₀ η₀ ^ 2)
        (((hT_cont i).pow 2).fun_mul ((hT_cont j).pow 2)) (B := 1) fun W₀ η₀ ↦ by
        rw [abs_mul, abs_pow, abs_pow]
        exact (mul_le_mul (pow_le_one₀ (abs_nonneg _) (abs_cavityT_le_one u B i W₀ h η₀))
          (pow_le_one₀ (abs_nonneg _) (abs_cavityT_le_one u B j W₀ h η₀))
          (sq_nonneg _) zero_le_one).trans_eq (one_mul 1))
  have hFR_int : Integrable (fun p ↦ F_R (e_ij.symm p)) (μ_in.prod μ_out) :=
    (hmp_ij.symm e_ij).integrable_comp_of_integrable
      (integrable_all_cont_bound t S₀ q
        (F := fun W₀ η₀ ↦ skOverlapFun h (u * p_cav i W₀ η₀ + (1 - u) * q i) *
          skOverlapFun h (u * p_cav j W₀ η₀ + (1 - u) * q j))
        hg_cav_cont (B := 1) fun _ _ ↦ by
        rw [abs_mul, abs_of_nonneg (skOverlapFun_nonneg _ _),
          abs_of_nonneg (skOverlapFun_nonneg _ _)]
        exact (mul_le_mul (skOverlapFun_le_one _ _) (skOverlapFun_le_one _ _)
          (skOverlapFun_nonneg _ _) zero_le_one).trans_eq (one_mul 1))
  rw [← (hmp_ij.symm e_ij).integral_comp' F_L, ← (hmp_ij.symm e_ij).integral_comp' F_R,
    integral_prod_symm _ hFL_int, integral_prod_symm _ hFR_int]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z_out ↦ ?_)
  let z0 := e_ij.symm (0, z_out)
  have hagree : ∀ z_in : {x // p_ij x} → ℝ, ∀ x, ¬ p_ij x →
      e_ij.symm (z_in, z_out) x = z0 x := fun z_in x hx ↦ by
    dsimp only [z0, e_ij]
    simp only [MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, hx, ↓reduceDIte]
  have h_in : ∀ (z_in : {x // p_ij x} → ℝ) (y : {x // p_ij x}),
      e_ij.symm (z_in, z_out) y.1 = z_in y := fun z_in y ↦ by
    dsimp only [e_ij]
    simp only [MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, y.2, ↓reduceDIte]
  have hinv_m : ∀ z_in r,
      interpCavityMag u B (W_z (e_ij.symm (z_in, z_out))) h
          (η_z (e_ij.symm (z_in, z_out))) r =
        interpCavityMag u B (W_z z0) h (η_z z0) r := fun z_in r ↦
    interpCavityMag_invariant_compl u t S₀ hS_vp.isSymm h q B
      (fun {a b} ha hb hab ↦ hagree z_in _ (fun hmem ↦ by
        rcases hmem with h1 | h2
        · exact (not_siteRowPred_of_notMem hiB).1 ha hb hab h1
        · exact (not_siteRowPred_of_notMem hjB).1 ha hb hab h2))
      (fun a ha ↦ hagree z_in _ (fun hmem ↦ by
        rcases hmem with h1 | h2
        · exact (not_siteRowPred_of_notMem hiB).2 a ha h1
        · exact (not_siteRowPred_of_notMem hjB).2 a ha h2)) r
  have hp_inv : ∀ z_in r,
      p_cav r (W_z (e_ij.symm (z_in, z_out))) (η_z (e_ij.symm (z_in, z_out))) =
        p_cav r (W_z z0) (η_z z0) := fun z_in r ↦ by
    dsimp only [p_cav]; rw [cavityP_def, cavityP_def]
    exact congrArg (t * ·) (Finset.sum_congr rfl fun l _ ↦
      congrArg (fun x ↦ S₀ r l * x ^ 2) (hinv_m z_in l))
  let pred_i : {x // p_ij x} → Prop := fun y ↦ siteRowPred hiB y.1
  let e_in := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : {x // p_ij x} ↦ ℝ) pred_i
  let μ_i := Measure.pi fun _ : {y : {x // p_ij x} // pred_i y} ↦ gaussianReal 0 1
  let μ_j := Measure.pi fun _ : {y : {x // p_ij x} // ¬ pred_i y} ↦ gaussianReal 0 1
  have hmp_in : MeasurePreserving e_in μ_in (μ_i.prod μ_j) :=
    measurePreserving_piEquivPiSubtypeProd (fun _ : {x // p_ij x} ↦ gaussianReal 0 1) pred_i
  let eq_i := siteRowEquiv hiB
  let eq_j := siteRowEquiv hjB
  let e_dom_i : {y : {x // p_ij x} // pred_i y} ≃ Option (ComplIdx B) :=
    { toFun := fun y ↦ eq_i ⟨y.1.1, y.2⟩
      invFun := fun o ↦ ⟨⟨(eq_i.symm o).1, Or.inl (eq_i.symm o).2⟩, (eq_i.symm o).2⟩
      left_inv := fun ⟨⟨x, hx⟩, hxi⟩ ↦ by simp only [Equiv.symm_apply_apply]
      right_inv := fun o ↦ eq_i.apply_symm_apply o }
  let e_dom_j : {y : {x // p_ij x} // ¬ pred_i y} ≃ Option (ComplIdx B) :=
    { toFun := fun y ↦ eq_j ⟨y.1.1, y.1.2.resolve_left y.2⟩
      invFun := fun o ↦ ⟨⟨(eq_j.symm o).1, Or.inr (eq_j.symm o).2⟩,
        fun hxi ↦ siteRowPred_disjoint hij hiB hjB hxi (eq_j.symm o).2⟩
      left_inv := fun ⟨⟨x, hx⟩, hxi⟩ ↦ by simp only [Equiv.symm_apply_apply]
      right_inv := fun o ↦ eq_j.apply_symm_apply o }
  let m_val : ComplIdx B → ℝ := fun l ↦ interpCavityMag u B (W_z z0) h (η_z z0) l.1
  let coeff_i : {y : {x // p_ij x} // pred_i y} → ℝ := fun y ↦
    match e_dom_i y with
    | none => Real.sqrt (1 - u) * Real.sqrt (q i)
    | some l => Real.sqrt u * Real.sqrt (t * S₀ i l.1) * m_val l
  let coeff_j : {y : {x // p_ij x} // ¬ pred_i y} → ℝ := fun y ↦
    match e_dom_j y with
    | none => Real.sqrt (1 - u) * Real.sqrt (q j)
    | some l => Real.sqrt u * Real.sqrt (t * S₀ j l.1) * m_val l
  have hzi_eval : ∀ (z_i : {y : {x // p_ij x} // pred_i y} → ℝ)
      (z_j : {y : {x // p_ij x} // ¬ pred_i y} → ℝ) (o : Option (ComplIdx B)),
      e_ij.symm (e_in.symm (z_i, z_j), z_out) (siteRowMap hiB o) =
        z_i (e_dom_i.symm o) := fun z_i z_j o ↦ by
    have hs : (e_dom_i.symm o).1.1 = siteRowMap hiB o := siteRowEquiv_symm_val hiB o
    rw [← hs, h_in (e_in.symm (z_i, z_j)) (e_dom_i.symm o).1]
    dsimp only [e_in]
    simp only [MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, (e_dom_i.symm o).2, ↓reduceDIte]
  have hzj_eval : ∀ (z_i : {y : {x // p_ij x} // pred_i y} → ℝ)
      (z_j : {y : {x // p_ij x} // ¬ pred_i y} → ℝ) (o : Option (ComplIdx B)),
      e_ij.symm (e_in.symm (z_i, z_j), z_out) (siteRowMap hjB o) =
        z_j (e_dom_j.symm o) := fun z_i z_j o ↦ by
    have hs : (e_dom_j.symm o).1.1 = siteRowMap hjB o := siteRowEquiv_symm_val hjB o
    rw [← hs, h_in (e_in.symm (z_i, z_j)) (e_dom_j.symm o).1]
    dsimp only [e_in]
    simp only [MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, (e_dom_j.symm o).2, ↓reduceDIte]
  have hT_i_eq : ∀ z_i z_j, T_ij i (W_z (e_ij.symm (e_in.symm (z_i, z_j), z_out)))
        (η_z (e_ij.symm (e_in.symm (z_i, z_j), z_out))) =
      skTanh h (∑ y : {y : {x // p_ij x} // pred_i y}, coeff_i y * z_i y) := fun z_i z_j ↦ by
    dsimp only [T_ij]
    rw [cavityT_def]
    congr 1
    have hsum_compl : ∑ l : Fin n,
          W_z (e_ij.symm (e_in.symm (z_i, z_j), z_out)) i l *
            interpCavityMag u B (W_z (e_ij.symm (e_in.symm (z_i, z_j), z_out))) h
              (η_z (e_ij.symm (e_in.symm (z_i, z_j), z_out))) l =
        ∑ l : ComplIdx B,
          Real.sqrt (t * S₀ i l.1) * m_val l * z_i (e_dom_i.symm (some l)) := by
      rw [← Fintype.sum_subtype_add_sum_subtype (fun l : Fin n ↦ l ∉ B)]
      have hzero : ∑ l : {l : Fin n // ¬ l ∉ B},
          W_z (e_ij.symm (e_in.symm (z_i, z_j), z_out)) i l.1 *
            interpCavityMag u B (W_z (e_ij.symm (e_in.symm (z_i, z_j), z_out))) h
              (η_z (e_ij.symm (e_in.symm (z_i, z_j), z_out))) l.1 = 0 :=
        Finset.sum_eq_zero fun l _ ↦ by
          rw [interpCavityMag_of_mem u _ h _ (Decidable.not_not.mp l.2), mul_zero]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hli : l.1 ≠ i := fun h ↦ l.2 (h ▸ hiB)
      rw [hinv_m (e_in.symm (z_i, z_j)) l.1]
      dsimp only [W_z]
      rw [canonicalSKMatrix_apply_ne t hS_vp.isSymm _ hli.symm, upperIdxPair_symm hli,
        ← siteRowMap_some hiB l, hzi_eval z_i z_j (some l)]
      dsimp only [m_val]; ring
    have hxi : η_z (e_ij.symm (e_in.symm (z_i, z_j), z_out)) i =
        Real.sqrt (q i) * z_i (e_dom_i.symm none) := by
      dsimp only [η_z]
      rw [canonicalSKField_apply, ← siteRowMap_none hiB, hzi_eval z_i z_j none]
    have hcoeff_sum : ∑ y : {y : {x // p_ij x} // pred_i y}, coeff_i y * z_i y =
        Real.sqrt (1 - u) * (Real.sqrt (q i) * z_i (e_dom_i.symm none)) +
        Real.sqrt u * ∑ l : ComplIdx B,
          Real.sqrt (t * S₀ i l.1) * m_val l * z_i (e_dom_i.symm (some l)) := by
      rw [← Equiv.sum_comp e_dom_i.symm, Fintype.sum_option, Finset.mul_sum]
      dsimp only [coeff_i]; simp only [Equiv.apply_symm_apply]
      congr 1; · ring
      · exact Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hsum_compl, hxi, hcoeff_sum]; ring
  have hT_j_eq : ∀ z_i z_j, T_ij j (W_z (e_ij.symm (e_in.symm (z_i, z_j), z_out)))
        (η_z (e_ij.symm (e_in.symm (z_i, z_j), z_out))) =
      skTanh h (∑ y : {y : {x // p_ij x} // ¬ pred_i y}, coeff_j y * z_j y) := fun z_i z_j ↦ by
    dsimp only [T_ij]
    rw [cavityT_def]
    congr 1
    have hsum_compl : ∑ l : Fin n,
          W_z (e_ij.symm (e_in.symm (z_i, z_j), z_out)) j l *
            interpCavityMag u B (W_z (e_ij.symm (e_in.symm (z_i, z_j), z_out))) h
              (η_z (e_ij.symm (e_in.symm (z_i, z_j), z_out))) l =
        ∑ l : ComplIdx B,
          Real.sqrt (t * S₀ j l.1) * m_val l * z_j (e_dom_j.symm (some l)) := by
      rw [← Fintype.sum_subtype_add_sum_subtype (fun l : Fin n ↦ l ∉ B)]
      have hzero : ∑ l : {l : Fin n // ¬ l ∉ B},
          W_z (e_ij.symm (e_in.symm (z_i, z_j), z_out)) j l.1 *
            interpCavityMag u B (W_z (e_ij.symm (e_in.symm (z_i, z_j), z_out))) h
              (η_z (e_ij.symm (e_in.symm (z_i, z_j), z_out))) l.1 = 0 :=
        Finset.sum_eq_zero fun l _ ↦ by
          rw [interpCavityMag_of_mem u _ h _ (Decidable.not_not.mp l.2), mul_zero]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hlj : l.1 ≠ j := fun h ↦ l.2 (h ▸ hjB)
      rw [hinv_m (e_in.symm (z_i, z_j)) l.1]
      dsimp only [W_z]
      rw [canonicalSKMatrix_apply_ne t hS_vp.isSymm _ hlj.symm, upperIdxPair_symm hlj,
        ← siteRowMap_some hjB l, hzj_eval z_i z_j (some l)]
      dsimp only [m_val]; ring
    have hxj : η_z (e_ij.symm (e_in.symm (z_i, z_j), z_out)) j =
        Real.sqrt (q j) * z_j (e_dom_j.symm none) := by
      dsimp only [η_z]
      rw [canonicalSKField_apply, ← siteRowMap_none hjB, hzj_eval z_i z_j none]
    have hcoeff_sum : ∑ y : {y : {x // p_ij x} // ¬ pred_i y}, coeff_j y * z_j y =
        Real.sqrt (1 - u) * (Real.sqrt (q j) * z_j (e_dom_j.symm none)) +
        Real.sqrt u * ∑ l : ComplIdx B,
          Real.sqrt (t * S₀ j l.1) * m_val l * z_j (e_dom_j.symm (some l)) := by
      rw [← Equiv.sum_comp e_dom_j.symm, Fintype.sum_option, Finset.mul_sum]
      dsimp only [coeff_j]; simp only [Equiv.apply_symm_apply]
      congr 1; · ring
      · exact Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hsum_compl, hxj, hcoeff_sum]; ring
  have hcoeff_sq_r : ∀ (r : Fin n) (hrB : r ∈ B) {α : Type} [Fintype α]
      (e_dom : α ≃ Option (ComplIdx B)) (c_vec : α → ℝ)
      (hc : ∀ a, c_vec a = match e_dom a with
        | none => Real.sqrt (1 - u) * Real.sqrt (q r)
        | some l => Real.sqrt u * Real.sqrt (t * S₀ r l.1) * m_val l),
      ∑ a : α, c_vec a ^ 2 = u * p_cav r (W_z z0) (η_z z0) + (1 - u) * q r := by
    intro r hrB α _ e_dom c_vec hc
    rw [← Equiv.sum_comp e_dom.symm, Fintype.sum_option]
    simp_rw [hc, Equiv.apply_symm_apply]
    have hq_sq : (Real.sqrt (1 - u) * Real.sqrt (q r)) ^ 2 = (1 - u) * q r := by
      rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hu.2), Real.sq_sqrt (hq r)]
    have hsum_sq : ∑ l : ComplIdx B,
          (Real.sqrt u * Real.sqrt (t * S₀ r l.1) * m_val l) ^ 2 =
        u * (t * ∑ l : Fin n, S₀ r l * interpCavityMag u B (W_z z0) h (η_z z0) l ^ 2) := by
      rw [← Fintype.sum_subtype_add_sum_subtype (fun l : Fin n ↦ l ∉ B)]
      have hzero : ∑ l : {l : Fin n // ¬ l ∉ B},
          S₀ r l.1 * interpCavityMag u B (W_z z0) h (η_z z0) l.1 ^ 2 = 0 :=
        Finset.sum_eq_zero fun l _ ↦ by
          rw [interpCavityMag_of_mem u _ h _ (Decidable.not_not.mp l.2), zero_pow two_ne_zero,
            mul_zero]
      rw [hzero, add_zero, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [mul_pow, mul_pow, Real.sq_sqrt hu.1,
        Real.sq_sqrt (mul_nonneg ht0 (hS_vp.nonneg r l.1))]
      dsimp only [m_val]; ring
    dsimp only [p_cav]; rw [cavityP_def, hq_sq, hsum_sq]; ring
  have hcoeff_i_sq := hcoeff_sq_r i hiB e_dom_i coeff_i (fun _ ↦ rfl)
  have hcoeff_j_sq := hcoeff_sq_r j hjB e_dom_j coeff_j (fun _ ↦ rfl)
  have hFR_const : ∀ z_in, F_R (e_ij.symm (z_in, z_out)) =
      skOverlapFun h (∑ y, coeff_i y ^ 2) * skOverlapFun h (∑ y, coeff_j y ^ 2) := by
    intro z_in
    dsimp only [F_R]
    rw [hcoeff_i_sq, hcoeff_j_sq, hp_inv z_in i, hp_inv z_in j]
  have hFL_in : (∫ z_in, F_L (e_ij.symm (z_in, z_out)) ∂μ_in) =
      ∫ p : ({y : {x // p_ij x} // pred_i y} → ℝ) ×
          ({y : {x // p_ij x} // ¬ pred_i y} → ℝ),
        skTanh h (∑ y, coeff_i y * p.1 y) ^ 2 *
          skTanh h (∑ y, coeff_j y * p.2 y) ^ 2 ∂(μ_i.prod μ_j) := by
    rw [← (hmp_in.symm e_in).integral_comp' (fun z_in ↦ F_L (e_ij.symm (z_in, z_out)))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ⟨z_i, z_j⟩ ↦ ?_)
    dsimp only [F_L]
    rw [hT_i_eq z_i z_j, hT_j_eq z_i z_j]
  dsimp only
  rw [hFL_in, MeasureTheory.integral_prod_mul
      (fun z_i : {y : {x // p_ij x} // pred_i y} → ℝ ↦
        skTanh h (∑ y, coeff_i y * z_i y) ^ 2)
      (fun z_j : {y : {x // p_ij x} // ¬ pred_i y} → ℝ ↦
        skTanh h (∑ y, coeff_j y * z_j y) ^ 2),
    integral_skTanh_sq_sum_pi_gaussianReal, integral_skTanh_sq_sum_pi_gaussianReal]
  simp_rw [hFR_const]
  rw [integral_const, probReal_univ, one_smul]

private lemma r12_canonical_two_site_cross_expect {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ}
    {K : ℕ → ℝ} {Cs t : ℝ} (hK : SatisfiesAssK S K Cs) (ht : SatisfiesAssHTNonneg t S)
    (h : ℝ) :
    ∃ C > 0, ∀ {n : ℕ} (_hn : 0 < n) {u : ℝ} (_hu : u ∈ Set.Icc (0 : ℝ) 1)
      {q : Fin n → ℝ} (_hq : ∀ r : Fin n, 0 ≤ q r)
      {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      {W : Ω → Matrix (Fin n) (Fin n) ℝ} {η : Ω → Fin n → ℝ}
      (_hI : IsInterpolatedSKField t (S n) q P W η) {i j : Fin n} (_hij : i ≠ j),
      |∫ ω, interpMag u (W ω) h (η ω) i ^ 2 * interpMag u (W ω) h (η ω) j ^ 2 ∂P -
        ∫ ω, skOverlapFun h (u * cavityP u t (S n) ∅ i (W ω) h (η ω) + (1 - u) * q i) *
          skOverlapFun h (u * cavityP u t (S n) ∅ j (W ω) h (η ω) + (1 - u) * q j) ∂P| ≤
        C / Real.sqrt (K n) := by
  classical
  obtain ⟨C_pre, hC_pre_pos, hpre⟩ := lemma_preTAP hK ht h
  obtain ⟨C_diff, hC_diff_pos, hdiff⟩ := r12_canonical_two_site_diff_sq hK ht h
  obtain ⟨C_p2, hC_p2_pos, hp2⟩ := r12_two_site_p_remove_bound hK ht h
  have ht0 : 0 ≤ t := ht.nonneg
  let C₁ : ℝ := 4 * Real.sqrt (2 * C_pre + 2 * C_diff)
  refine ⟨C₁ + 2 * C_p2, by positivity,
    fun {n} hn {u} hu {q} hq {Ω} _ {P} {W} {η} hI {i j} hij ↦ ?_⟩
  have hprob : IsProbabilityMeasure P := hI.isSKMatrix.isProbabilityMeasure
  have hS_vp := hK.isVarianceProfile hn
  let T_ij (r : Fin n) (W₀ : Matrix (Fin n) (Fin n) ℝ) (η₀ : Fin n → ℝ) : ℝ :=
    cavityT u {i, j} r W₀ h η₀
  let p_cav (r : Fin n) (W₀ : Matrix (Fin n) (Fin n) ℝ) (η₀ : Fin n → ℝ) : ℝ :=
    cavityP u t (S n) {i, j} r W₀ h η₀
  let p_full (r : Fin n) (W₀ : Matrix (Fin n) (Fin n) ℝ) (η₀ : Fin n → ℝ) : ℝ :=
    cavityP u t (S n) ∅ r W₀ h η₀
  have hT_cont : ∀ r, Continuous fun p : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) ↦
      T_ij r p.1 p.2 := fun r ↦ continuous_cavityT u {i, j} h r
  have hm_sq_int : Integrable (fun ω ↦
      interpMag u (W ω) h (η ω) i ^ 2 * interpMag u (W ω) h (η ω) j ^ 2) P :=
    integrable_interp_cont_bound hI
      (F := fun W₀ η₀ ↦ interpMag u W₀ h η₀ i ^ 2 * interpMag u W₀ h η₀ j ^ 2)
      (((continuous_interpMag_pair u h i).pow 2).fun_mul
        ((continuous_interpMag_pair u h j).pow 2)) (B := 1) fun W₀ η₀ ↦ by
      rw [abs_mul, abs_pow, abs_pow]
      exact (mul_le_mul (pow_le_one₀ (abs_nonneg _) (abs_interpMag_le_one u W₀ h η₀ i))
        (pow_le_one₀ (abs_nonneg _) (abs_interpMag_le_one u W₀ h η₀ j))
        (sq_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hT_sq_int : Integrable (fun ω ↦
      T_ij i (W ω) (η ω) ^ 2 * T_ij j (W ω) (η ω) ^ 2) P :=
    integrable_interp_cont_bound hI
      (F := fun W₀ η₀ ↦ T_ij i W₀ η₀ ^ 2 * T_ij j W₀ η₀ ^ 2)
      (((hT_cont i).pow 2).fun_mul ((hT_cont j).pow 2)) (B := 1) fun W₀ η₀ ↦ by
      rw [abs_mul, abs_pow, abs_pow]
      exact (mul_le_mul (pow_le_one₀ (abs_nonneg _) (abs_cavityT_le_one u {i, j} i W₀ h η₀))
        (pow_le_one₀ (abs_nonneg _) (abs_cavityT_le_one u {i, j} j W₀ h η₀))
        (sq_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hsite_l1 : ∀ r : Fin n, r = i ∨ r = j →
      ∫ ω, |interpMag u (W ω) h (η ω) r - T_ij r (W ω) (η ω)| ∂P ≤
        Real.sqrt (2 * C_pre + 2 * C_diff) / Real.sqrt (K n) := by
    intro r hr
    refine integral_abs_sub_le_sqrt_of_cont hI (continuous_interpMag_pair u h r) (hT_cont r)
      zero_le_one (fun W₀ η₀ ↦ abs_interpMag_le_one u W₀ h η₀ r)
      (fun W₀ η₀ ↦ abs_cavityT_le_one u {i, j} r W₀ h η₀) (by positivity) ?_
    have h1_int : Integrable (fun ω ↦
        (interpMag u (W ω) h (η ω) r - cavityT u {r} r (W ω) h (η ω)) ^ 2) P :=
      integrable_interp_cont_bound hI
        (F := fun W₀ η₀ ↦ (interpMag u W₀ h η₀ r - cavityT u {r} r W₀ h η₀) ^ 2)
        (((continuous_interpMag_pair u h r).fun_sub (continuous_cavityT u {r} h r)).pow 2)
        (B := 4) fun W₀ η₀ ↦ by
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
        have hsub : |interpMag u W₀ h η₀ r - cavityT u {r} r W₀ h η₀| ≤ 2 :=
          (abs_sub _ _).trans (by
            linarith [abs_interpMag_le_one u W₀ h η₀ r, abs_cavityT_le_one u {r} r W₀ h η₀])
        exact (pow_le_pow_left₀ (abs_nonneg _) hsub 2).trans (by norm_num)
    have h2_int : Integrable (fun ω ↦
        (cavityT u {r} r (W ω) h (η ω) - T_ij r (W ω) (η ω)) ^ 2) P :=
      integrable_interp_cont_bound hI
        (F := fun W₀ η₀ ↦ (cavityT u {r} r W₀ h η₀ - T_ij r W₀ η₀) ^ 2)
        (((continuous_cavityT u {r} h r).fun_sub (hT_cont r)).pow 2) (B := 4) fun W₀ η₀ ↦ by
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
        have hsub : |cavityT u {r} r W₀ h η₀ - T_ij r W₀ η₀| ≤ 2 :=
          (abs_sub _ _).trans (by
            linarith [abs_cavityT_le_one u {r} r W₀ h η₀,
              abs_cavityT_le_one u {i, j} r W₀ h η₀])
        exact (pow_le_pow_left₀ (abs_nonneg _) hsub 2).trans (by norm_num)
    have hlhs_int : Integrable (fun ω ↦
        (interpMag u (W ω) h (η ω) r - T_ij r (W ω) (η ω)) ^ 2) P :=
      integrable_interp_cont_bound hI
        (F := fun W₀ η₀ ↦ (interpMag u W₀ h η₀ r - T_ij r W₀ η₀) ^ 2)
        (((continuous_interpMag_pair u h r).fun_sub (hT_cont r)).pow 2) (B := 4) fun W₀ η₀ ↦ by
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
        have hsub : |interpMag u W₀ h η₀ r - T_ij r W₀ η₀| ≤ 2 :=
          (abs_sub _ _).trans (by
            linarith [abs_interpMag_le_one u W₀ h η₀ r,
              abs_cavityT_le_one u {i, j} r W₀ h η₀])
        exact (pow_le_pow_left₀ (abs_nonneg _) hsub 2).trans (by norm_num)
    have hb2 : ∫ ω, (cavityT u {r} r (W ω) h (η ω) - T_ij r (W ω) (η ω)) ^ 2 ∂P ≤
        C_diff / K n := by
      rcases hr with rfl | rfl
      · exact hdiff hn hu hq hI hij
      · simpa only [T_ij, Finset.pair_comm i r] using hdiff hn hu hq hI hij.symm
    calc ∫ ω, (interpMag u (W ω) h (η ω) r - T_ij r (W ω) (η ω)) ^ 2 ∂P
        ≤ ∫ ω, (2 * (interpMag u (W ω) h (η ω) r - cavityT u {r} r (W ω) h (η ω)) ^ 2 +
            2 * (cavityT u {r} r (W ω) h (η ω) - T_ij r (W ω) (η ω)) ^ 2) ∂P :=
          integral_mono hlhs_int ((h1_int.const_mul 2).fun_add (h2_int.const_mul 2)) fun ω ↦ by
            nlinarith [sq_nonneg ((interpMag u (W ω) h (η ω) r - cavityT u {r} r (W ω) h (η ω)) -
              (cavityT u {r} r (W ω) h (η ω) - T_ij r (W ω) (η ω)))]
      _ = 2 * ∫ ω, (interpMag u (W ω) h (η ω) r - cavityT u {r} r (W ω) h (η ω)) ^ 2 ∂P +
            2 * ∫ ω, (cavityT u {r} r (W ω) h (η ω) - T_ij r (W ω) (η ω)) ^ 2 ∂P := by
          rw [integral_add (h1_int.const_mul 2) (h2_int.const_mul 2),
            integral_const_mul, integral_const_mul]
      _ ≤ 2 * (C_pre / K n) + 2 * (C_diff / K n) := by
          gcongr
          simpa only [cavityT_def] using hpre hn hu hq hI r
      _ = (2 * C_pre + 2 * C_diff) / K n := by ring
  have hstep1 : |∫ ω, interpMag u (W ω) h (η ω) i ^ 2 * interpMag u (W ω) h (η ω) j ^ 2 ∂P -
        ∫ ω, T_ij i (W ω) (η ω) ^ 2 * T_ij j (W ω) (η ω) ^ 2 ∂P| ≤
      C₁ / Real.sqrt (K n) := by
    have hdiff_i_int : Integrable (fun ω ↦
        |interpMag u (W ω) h (η ω) i - T_ij i (W ω) (η ω)|) P :=
      integrable_interp_cont_bound hI
        (F := fun W₀ η₀ ↦ |interpMag u W₀ h η₀ i - T_ij i W₀ η₀|)
        ((continuous_interpMag_pair u h i).fun_sub (hT_cont i)).abs (B := 2) fun W₀ η₀ ↦ by
        rw [abs_abs]; exact (abs_sub _ _).trans (by
          linarith [abs_interpMag_le_one u W₀ h η₀ i, abs_cavityT_le_one u {i, j} i W₀ h η₀])
    have hdiff_j_int : Integrable (fun ω ↦
        |interpMag u (W ω) h (η ω) j - T_ij j (W ω) (η ω)|) P :=
      integrable_interp_cont_bound hI
        (F := fun W₀ η₀ ↦ |interpMag u W₀ h η₀ j - T_ij j W₀ η₀|)
        ((continuous_interpMag_pair u h j).fun_sub (hT_cont j)).abs (B := 2) fun W₀ η₀ ↦ by
        rw [abs_abs]; exact (abs_sub _ _).trans (by
          linarith [abs_interpMag_le_one u W₀ h η₀ j, abs_cavityT_le_one u {i, j} j W₀ h η₀])
    rw [← integral_sub hm_sq_int hT_sq_int]
    calc |∫ ω, (interpMag u (W ω) h (η ω) i ^ 2 * interpMag u (W ω) h (η ω) j ^ 2 -
            T_ij i (W ω) (η ω) ^ 2 * T_ij j (W ω) (η ω) ^ 2) ∂P|
        ≤ ∫ ω, |interpMag u (W ω) h (η ω) i ^ 2 * interpMag u (W ω) h (η ω) j ^ 2 -
            T_ij i (W ω) (η ω) ^ 2 * T_ij j (W ω) (η ω) ^ 2| ∂P :=
          abs_integral_le_integral_abs
      _ ≤ ∫ ω, (2 * |interpMag u (W ω) h (η ω) i - T_ij i (W ω) (η ω)| +
            2 * |interpMag u (W ω) h (η ω) j - T_ij j (W ω) (η ω)|) ∂P := by
          refine integral_mono (hm_sq_int.sub hT_sq_int).abs
            ((hdiff_i_int.const_mul 2).fun_add (hdiff_j_int.const_mul 2)) fun ω ↦ ?_
          let a := interpMag u (W ω) h (η ω) i
          let b := interpMag u (W ω) h (η ω) j
          let c := T_ij i (W ω) (η ω)
          let d := T_ij j (W ω) (η ω)
          have ha : |a| ≤ 1 := abs_interpMag_le_one u _ h _ i
          have hc : |c| ≤ 1 := abs_cavityT_le_one u {i, j} i _ h _
          have hb : |b| ≤ 1 := abs_interpMag_le_one u _ h _ j
          have hd : |d| ≤ 1 := abs_cavityT_le_one u {i, j} j _ h _
          have hid : a ^ 2 * b ^ 2 - c ^ 2 * d ^ 2 =
              (a - c) * (a + c) * b ^ 2 + c ^ 2 * ((b - d) * (b + d)) := by ring
          calc |a ^ 2 * b ^ 2 - c ^ 2 * d ^ 2|
              ≤ |(a - c) * (a + c) * b ^ 2| + |c ^ 2 * ((b - d) * (b + d))| := by
                rw [hid]; exact abs_add_le _ _
            _ ≤ |a - c| * 2 * 1 + 1 * (|b - d| * 2) := by
                rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_pow, abs_pow]
                refine add_le_add ?_ ?_
                · exact mul_le_mul (mul_le_mul_of_nonneg_left
                    ((abs_add_le a c).trans ((add_le_add ha hc).trans_eq one_add_one_eq_two))
                    (abs_nonneg _))
                    (pow_le_one₀ (abs_nonneg _) hb) (sq_nonneg _) (by positivity)
                · exact mul_le_mul (pow_le_one₀ (abs_nonneg _) hc)
                    (mul_le_mul_of_nonneg_left
                      ((abs_add_le b d).trans ((add_le_add hb hd).trans_eq one_add_one_eq_two))
                      (abs_nonneg _))
                    (by positivity) zero_le_one
            _ = 2 * |a - c| + 2 * |b - d| := by ring
      _ = 2 * ∫ ω, |interpMag u (W ω) h (η ω) i - T_ij i (W ω) (η ω)| ∂P +
            2 * ∫ ω, |interpMag u (W ω) h (η ω) j - T_ij j (W ω) (η ω)| ∂P := by
          rw [integral_add (hdiff_i_int.const_mul 2) (hdiff_j_int.const_mul 2),
            integral_const_mul, integral_const_mul]
      _ ≤ 2 * (Real.sqrt (2 * C_pre + 2 * C_diff) / Real.sqrt (K n)) +
            2 * (Real.sqrt (2 * C_pre + 2 * C_diff) / Real.sqrt (K n)) :=
          add_le_add (mul_le_mul_of_nonneg_left (hsite_l1 i (Or.inl rfl)) zero_le_two)
            (mul_le_mul_of_nonneg_left (hsite_l1 j (Or.inr rfl)) zero_le_two)
      _ = C₁ / Real.sqrt (K n) := by dsimp only [C₁]; ring
  let B : Finset (Fin n) := {i, j}
  have hg_cav_cont : Continuous fun p : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) ↦
      skOverlapFun h (u * p_cav i p.1 p.2 + (1 - u) * q i) *
        skOverlapFun h (u * p_cav j p.1 p.2 + (1 - u) * q j) :=
    ((continuous_skOverlapFun h).comp
      ((continuous_const.mul (continuous_cavityP u t (S n) B h i)).add continuous_const)).fun_mul
      ((continuous_skOverlapFun h).comp
        ((continuous_const.mul (continuous_cavityP u t (S n) B h j)).add continuous_const))
  have hg_full_cont : Continuous fun p : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) ↦
      skOverlapFun h (u * p_full i p.1 p.2 + (1 - u) * q i) *
        skOverlapFun h (u * p_full j p.1 p.2 + (1 - u) * q j) :=
    ((continuous_skOverlapFun h).comp
      ((continuous_const.mul (continuous_cavityP u t (S n) ∅ h i)).add continuous_const)).fun_mul
      ((continuous_skOverlapFun h).comp
        ((continuous_const.mul (continuous_cavityP u t (S n) ∅ h j)).add continuous_const))
  have hstep2 : ∫ ω, T_ij i (W ω) (η ω) ^ 2 * T_ij j (W ω) (η ω) ^ 2 ∂P =
      ∫ ω, skOverlapFun h (u * p_cav i (W ω) (η ω) + (1 - u) * q i) *
        skOverlapFun h (u * p_cav j (W ω) (η ω) + (1 - u) * q j) ∂P :=
    r12_two_site_step2_eq ht0 hu hS_vp hq hI hij
  have hp_cav_int : Integrable (fun ω ↦
      skOverlapFun h (u * p_cav i (W ω) (η ω) + (1 - u) * q i) *
        skOverlapFun h (u * p_cav j (W ω) (η ω) + (1 - u) * q j)) P :=
    integrable_interp_cont_bound hI
      (F := fun W₀ η₀ ↦ skOverlapFun h (u * p_cav i W₀ η₀ + (1 - u) * q i) *
        skOverlapFun h (u * p_cav j W₀ η₀ + (1 - u) * q j))
      hg_cav_cont (B := 1) fun _ _ ↦ by
      rw [abs_mul, abs_of_nonneg (skOverlapFun_nonneg _ _),
        abs_of_nonneg (skOverlapFun_nonneg _ _)]
      exact (mul_le_mul (skOverlapFun_le_one _ _) (skOverlapFun_le_one _ _)
        (skOverlapFun_nonneg _ _) zero_le_one).trans_eq (one_mul 1)
  have hp_full_int : Integrable (fun ω ↦
      skOverlapFun h (u * p_full i (W ω) (η ω) + (1 - u) * q i) *
        skOverlapFun h (u * p_full j (W ω) (η ω) + (1 - u) * q j)) P :=
    integrable_interp_cont_bound hI
      (F := fun W₀ η₀ ↦ skOverlapFun h (u * p_full i W₀ η₀ + (1 - u) * q i) *
        skOverlapFun h (u * p_full j W₀ η₀ + (1 - u) * q j))
      hg_full_cont (B := 1) fun _ _ ↦ by
      rw [abs_mul, abs_of_nonneg (skOverlapFun_nonneg _ _),
        abs_of_nonneg (skOverlapFun_nonneg _ _)]
      exact (mul_le_mul (skOverlapFun_le_one _ _) (skOverlapFun_le_one _ _)
        (skOverlapFun_nonneg _ _) zero_le_one).trans_eq (one_mul 1)
  have hp_diff_int : ∀ r : Fin n, Integrable (fun ω ↦
      |cavityP u t (S n) B r (W ω) h (η ω) - p_full r (W ω) (η ω)|) P := fun r ↦
    integrable_interp_cont_bound hI
      (F := fun W₀ η₀ ↦ |cavityP u t (S n) B r W₀ h η₀ - p_full r W₀ η₀|)
      ((continuous_cavityP u t (S n) B h r).fun_sub
        (continuous_cavityP u t (S n) ∅ h r)).abs
      (B := 2 * (t * rowSumNorm (S n))) fun W₀ η₀ ↦ by
      dsimp only [p_full]
      rw [abs_abs]; exact (abs_sub _ _).trans (by
        linarith [abs_cavityP_le (u := u) ht0 hS_vp.nonneg B r W₀ h η₀,
          abs_cavityP_le (u := u) ht0 hS_vp.nonneg ∅ r W₀ h η₀])
  have hstep3 : |∫ ω, skOverlapFun h (u * p_cav i (W ω) (η ω) + (1 - u) * q i) *
          skOverlapFun h (u * p_cav j (W ω) (η ω) + (1 - u) * q j) ∂P -
        ∫ ω, skOverlapFun h (u * p_full i (W ω) (η ω) + (1 - u) * q i) *
          skOverlapFun h (u * p_full j (W ω) (η ω) + (1 - u) * q j) ∂P| ≤
      (2 * C_p2) / Real.sqrt (K n) := by
    rw [← integral_sub hp_cav_int hp_full_int]
    calc |∫ ω, (skOverlapFun h (u * p_cav i (W ω) (η ω) + (1 - u) * q i) *
            skOverlapFun h (u * p_cav j (W ω) (η ω) + (1 - u) * q j) -
          skOverlapFun h (u * p_full i (W ω) (η ω) + (1 - u) * q i) *
            skOverlapFun h (u * p_full j (W ω) (η ω) + (1 - u) * q j)) ∂P|
        ≤ ∫ ω, |skOverlapFun h (u * p_cav i (W ω) (η ω) + (1 - u) * q i) *
            skOverlapFun h (u * p_cav j (W ω) (η ω) + (1 - u) * q j) -
          skOverlapFun h (u * p_full i (W ω) (η ω) + (1 - u) * q i) *
            skOverlapFun h (u * p_full j (W ω) (η ω) + (1 - u) * q j)| ∂P :=
          abs_integral_le_integral_abs
      _ ≤ ∫ ω, (|p_cav i (W ω) (η ω) - p_full i (W ω) (η ω)| +
            |p_cav j (W ω) (η ω) - p_full j (W ω) (η ω)|) ∂P := by
          refine integral_mono (hp_cav_int.sub hp_full_int).abs
            ((hp_diff_int i).fun_add (hp_diff_int j)) fun ω ↦ ?_
          let a₁ := skOverlapFun h (u * p_cav i (W ω) (η ω) + (1 - u) * q i)
          let a₂ := skOverlapFun h (u * p_cav j (W ω) (η ω) + (1 - u) * q j)
          let b₁ := skOverlapFun h (u * p_full i (W ω) (η ω) + (1 - u) * q i)
          let b₂ := skOverlapFun h (u * p_full j (W ω) (η ω) + (1 - u) * q j)
          have h_id : a₁ * a₂ - b₁ * b₂ = a₁ * (a₂ - b₂) + b₂ * (a₁ - b₁) := by ring
          have ha1 : |a₁| ≤ 1 := by
            rw [abs_of_nonneg (skOverlapFun_nonneg _ _)]; exact skOverlapFun_le_one _ _
          have hb2 : |b₂| ≤ 1 := by
            rw [abs_of_nonneg (skOverlapFun_nonneg _ _)]; exact skOverlapFun_le_one _ _
          have hd1 : |a₁ - b₁| ≤ |p_cav i (W ω) (η ω) - p_full i (W ω) (η ω)| :=
            (abs_skOverlapFun_sub_le h _ _).trans (by
              rw [show (u * p_cav i (W ω) (η ω) + (1 - u) * q i) -
                  (u * p_full i (W ω) (η ω) + (1 - u) * q i) =
                  u * (p_cav i (W ω) (η ω) - p_full i (W ω) (η ω)) by ring,
                abs_mul, abs_of_nonneg hu.1]
              exact mul_le_of_le_one_left (abs_nonneg _) hu.2)
          have hd2 : |a₂ - b₂| ≤ |p_cav j (W ω) (η ω) - p_full j (W ω) (η ω)| :=
            (abs_skOverlapFun_sub_le h _ _).trans (by
              rw [show (u * p_cav j (W ω) (η ω) + (1 - u) * q j) -
                  (u * p_full j (W ω) (η ω) + (1 - u) * q j) =
                  u * (p_cav j (W ω) (η ω) - p_full j (W ω) (η ω)) by ring,
                abs_mul, abs_of_nonneg hu.1]
              exact mul_le_of_le_one_left (abs_nonneg _) hu.2)
          calc |a₁ * a₂ - b₁ * b₂|
              ≤ |a₁ * (a₂ - b₂)| + |b₂ * (a₁ - b₁)| := by rw [h_id]; exact abs_add_le _ _
            _ ≤ 1 * |a₂ - b₂| + 1 * |a₁ - b₁| := by
                rw [abs_mul, abs_mul]
                exact add_le_add (mul_le_mul_of_nonneg_right ha1 (abs_nonneg _))
                  (mul_le_mul_of_nonneg_right hb2 (abs_nonneg _))
            _ = |a₁ - b₁| + |a₂ - b₂| := by ring
            _ ≤ |p_cav i (W ω) (η ω) - p_full i (W ω) (η ω)| +
                  |p_cav j (W ω) (η ω) - p_full j (W ω) (η ω)| := add_le_add hd1 hd2
      _ = ∫ ω, |p_cav i (W ω) (η ω) - p_full i (W ω) (η ω)| ∂P +
            ∫ ω, |p_cav j (W ω) (η ω) - p_full j (W ω) (η ω)| ∂P :=
          integral_add (hp_diff_int i) (hp_diff_int j)
      _ ≤ C_p2 / Real.sqrt (K n) + C_p2 / Real.sqrt (K n) := by
          refine add_le_add (hp2 hn hu hq hI hij) ?_
          simpa only [p_cav, Finset.pair_comm i j] using hp2 hn hu hq hI hij.symm
      _ = (2 * C_p2) / Real.sqrt (K n) := by ring
  calc |∫ ω, interpMag u (W ω) h (η ω) i ^ 2 * interpMag u (W ω) h (η ω) j ^ 2 ∂P -
          ∫ ω, skOverlapFun h (u * p_full i (W ω) (η ω) + (1 - u) * q i) *
            skOverlapFun h (u * p_full j (W ω) (η ω) + (1 - u) * q j) ∂P|
      ≤ |∫ ω, interpMag u (W ω) h (η ω) i ^ 2 * interpMag u (W ω) h (η ω) j ^ 2 ∂P -
            ∫ ω, T_ij i (W ω) (η ω) ^ 2 * T_ij j (W ω) (η ω) ^ 2 ∂P| +
          |∫ ω, skOverlapFun h (u * p_cav i (W ω) (η ω) + (1 - u) * q i) *
              skOverlapFun h (u * p_cav j (W ω) (η ω) + (1 - u) * q j) ∂P -
            ∫ ω, skOverlapFun h (u * p_full i (W ω) (η ω) + (1 - u) * q i) *
              skOverlapFun h (u * p_full j (W ω) (η ω) + (1 - u) * q j) ∂P| := by
        rw [hstep2]; exact abs_sub_le _ _ _
    _ ≤ C₁ / Real.sqrt (K n) + (2 * C_p2) / Real.sqrt (K n) := add_le_add hstep1 hstep3
    _ = (C₁ + 2 * C_p2) / Real.sqrt (K n) := by ring

theorem r12_canonical_two_site_expect {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {K : ℕ → ℝ}
    {Cs t : ℝ} (hK : SatisfiesAssK S K Cs) (ht : SatisfiesAssHTNonneg t S) (h : ℝ) :
    ∃ C > 0, ∀ {n : ℕ} (_hn : 0 < n) {u : ℝ} (_hu : u ∈ Set.Icc (0 : ℝ) 1)
      {q : Fin n → ℝ} (_hq : ∀ r : Fin n, 0 ≤ q r)
      {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      {W : Ω → Matrix (Fin n) (Fin n) ℝ} {η : Ω → Fin n → ℝ}
      (_hI : IsInterpolatedSKField t (S n) q P W η) (i : Fin n),
      |∫ ω, (t * ∑ j : Fin n, S n i j * interpMag u (W ω) h (η ω) j ^ 2) ^ 2 ∂P -
        ∫ ω, (t * ∑ j : Fin n, S n i j *
            skOverlapFun h (u * (t * ∑ l : Fin n, S n j l *
              interpMag u (W ω) h (η ω) l ^ 2) + (1 - u) * q j)) ^ 2 ∂P| ≤
        C / Real.sqrt (K n) := by
  classical
  obtain ⟨C_cross, hC_cross_pos, hcross⟩ := r12_canonical_two_site_cross_expect hK ht h
  have ht0 : 0 ≤ t := ht.nonneg
  have hCs0 : 0 ≤ Cs := hK.cs_pos.le
  let C_diag : ℝ := max (2 * t * Cs) 2
  refine ⟨C_diag + C_cross, by positivity,
    fun {n} hn {u} hu {q} hq {Ω} _ {P} {W} {η} hI i ↦ ?_⟩
  have hprob : IsProbabilityMeasure P := hI.isSKMatrix.isProbabilityMeasure
  have hS_vp := hK.isVarianceProfile hn
  have hK_pos : 0 < K n := hK.isSparsityScale.pos hn
  let m (ω : Ω) (j : Fin n) : ℝ := interpMag u (W ω) h (η ω) j
  let g_vec (ω : Ω) (j : Fin n) : ℝ :=
    skOverlapFun h (u * cavityP u t (S n) ∅ j (W ω) h (η ω) + (1 - u) * q j)
  have hg_vec_eq : ∀ ω j, g_vec ω j = skOverlapFun h (u * (t * ∑ l : Fin n, S n j l *
      interpMag u (W ω) h (η ω) l ^ 2) + (1 - u) * q j) := fun ω j ↦ by
    simp only [g_vec, cavityP_def, interpMag_eq_cavityMag_empty]
  simp_rw [← hg_vec_eq]
  have hm_int : ∀ j l : Fin n, Integrable (fun ω ↦ m ω j ^ 2 * m ω l ^ 2) P := fun j l ↦
    integrable_interp_cont_bound hI
      (F := fun W₀ η₀ ↦ interpMag u W₀ h η₀ j ^ 2 * interpMag u W₀ h η₀ l ^ 2)
      (((continuous_interpMag_pair u h j).pow 2).fun_mul
        ((continuous_interpMag_pair u h l).pow 2)) (B := 1) fun W₀ η₀ ↦ by
      rw [abs_mul, abs_pow, abs_pow]
      exact (mul_le_mul (pow_le_one₀ (abs_nonneg _) (abs_interpMag_le_one u W₀ h η₀ j))
        (pow_le_one₀ (abs_nonneg _) (abs_interpMag_le_one u W₀ h η₀ l))
        (sq_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hg_int : ∀ j l : Fin n, Integrable (fun ω ↦ g_vec ω j * g_vec ω l) P := fun j l ↦
    integrable_interp_cont_bound hI
      (F := fun W₀ η₀ ↦
        skOverlapFun h (u * cavityP u t (S n) ∅ j W₀ h η₀ + (1 - u) * q j) *
          skOverlapFun h (u * cavityP u t (S n) ∅ l W₀ h η₀ + (1 - u) * q l))
      (((continuous_skOverlapFun h).comp
        ((continuous_const.mul (continuous_cavityP u t (S n) ∅ h j)).add
          continuous_const)).fun_mul
        ((continuous_skOverlapFun h).comp
          ((continuous_const.mul (continuous_cavityP u t (S n) ∅ h l)).add continuous_const)))
      (B := 1) fun _ _ ↦ by
      rw [abs_mul, abs_of_nonneg (skOverlapFun_nonneg _ _),
        abs_of_nonneg (skOverlapFun_nonneg _ _)]
      exact (mul_le_mul (skOverlapFun_le_one _ _) (skOverlapFun_le_one _ _)
        (skOverlapFun_nonneg _ _) zero_le_one).trans_eq (one_mul 1)
  have hLHS_eq : ∫ ω, (t * ∑ j : Fin n, S n i j * m ω j ^ 2) ^ 2 ∂P =
      ∑ j : Fin n, ∑ l : Fin n, (t ^ 2 * S n i j * S n i l) *
        ∫ ω, m ω j ^ 2 * m ω l ^ 2 ∂P := by
    have hpt : ∀ ω, (t * ∑ j : Fin n, S n i j * m ω j ^ 2) ^ 2 =
        ∑ j : Fin n, ∑ l : Fin n, (t ^ 2 * S n i j * S n i l) * (m ω j ^ 2 * m ω l ^ 2) :=
      fun ω ↦ by
        simp only [sq, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    simp_rw [hpt]
    rw [integral_finsetSum Finset.univ fun j _ ↦ integrable_finsetSum Finset.univ fun l _ ↦
      (hm_int j l).const_mul _]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun l _ ↦ (hm_int j l).const_mul _]
    exact Finset.sum_congr rfl fun l _ ↦ integral_const_mul _ _
  have hRHS_eq : ∫ ω, (t * ∑ j : Fin n, S n i j * g_vec ω j) ^ 2 ∂P =
      ∑ j : Fin n, ∑ l : Fin n, (t ^ 2 * S n i j * S n i l) *
        ∫ ω, g_vec ω j * g_vec ω l ∂P := by
    have hpt : ∀ ω, (t * ∑ j : Fin n, S n i j * g_vec ω j) ^ 2 =
        ∑ j : Fin n, ∑ l : Fin n, (t ^ 2 * S n i j * S n i l) * (g_vec ω j * g_vec ω l) :=
      fun ω ↦ by
        simp only [sq, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    simp_rw [hpt]
    rw [integral_finsetSum Finset.univ fun j _ ↦ integrable_finsetSum Finset.univ fun l _ ↦
      (hg_int j l).const_mul _]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun l _ ↦ (hg_int j l).const_mul _]
    exact Finset.sum_congr rfl fun l _ ↦ integral_const_mul _ _
  have hrow1 : t * ∑ j : Fin n, S n i j ≤ 1 :=
    (mul_le_mul_of_nonneg_left (sum_row_le_rowSumNorm_of_nonneg hS_vp.nonneg i) ht0).trans
      (mul_rowSumNorm_lt_one hK ht hn).le
  have hrow0 : 0 ≤ t * ∑ j : Fin n, S n i j :=
    mul_nonneg ht0 (Finset.sum_nonneg fun j _ ↦ hS_vp.nonneg i j)
  have hdiag_sum : ∑ j : Fin n, (t ^ 2 * S n i j * S n i j) * 2 ≤ C_diag / Real.sqrt (K n) := by
    have h1 : ∑ j : Fin n, (t ^ 2 * S n i j * S n i j) * 2 ≤ 2 * t * Cs / K n := by
      calc ∑ j : Fin n, (t ^ 2 * S n i j * S n i j) * 2
          ≤ ∑ j : Fin n, (2 * t * Cs / K n) * (t * S n i j) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hS_le : t * S n i j ≤ t * Cs / K n :=
              (mul_le_mul_of_nonneg_left (hK.entry_le hn i j) ht0).trans_eq (by ring)
            calc (t ^ 2 * S n i j * S n i j) * 2
                = 2 * (t * S n i j) * (t * S n i j) := by ring
              _ ≤ 2 * (t * Cs / K n) * (t * S n i j) := by
                  gcongr
                  exact mul_nonneg ht0 (hS_vp.nonneg i j)
              _ = _ := by ring
        _ = (2 * t * Cs / K n) * (t * ∑ j : Fin n, S n i j) := by
            rw [← Finset.mul_sum]; congr 1; rw [← Finset.mul_sum]
        _ ≤ (2 * t * Cs / K n) * 1 := mul_le_mul_of_nonneg_left hrow1 (by positivity)
        _ = 2 * t * Cs / K n := by ring
    have h2 : ∑ j : Fin n, (t ^ 2 * S n i j * S n i j) * 2 ≤ 2 := by
      calc ∑ j : Fin n, (t ^ 2 * S n i j * S n i j) * 2
          = 2 * ∑ j : Fin n, (t * S n i j) ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ ≤ 2 * (∑ j : Fin n, t * S n i j) ^ 2 := by
            refine mul_le_mul_of_nonneg_left ?_ zero_le_two
            exact Finset.sum_sq_le_sq_sum_of_nonneg fun j _ ↦
              mul_nonneg ht0 (hS_vp.nonneg i j)
        _ ≤ 2 * 1 ^ 2 := by
            refine mul_le_mul_of_nonneg_left ?_ zero_le_two
            have hrow_eq : ∑ j : Fin n, t * S n i j = t * ∑ j : Fin n, S n i j :=
              (Finset.mul_sum _ _ _).symm
            rw [hrow_eq]
            exact pow_le_pow_left₀ hrow0 hrow1 2
        _ = 2 := by ring
    exact le_div_sqrt_of_le_div_and_le hK_pos (by positivity) zero_le_two h1 h2
  rw [hLHS_eq, hRHS_eq, ← Finset.sum_sub_distrib]
  calc |∑ j : Fin n, (∑ l : Fin n, (t ^ 2 * S n i j * S n i l) * ∫ ω, m ω j ^ 2 * m ω l ^ 2 ∂P -
          ∑ l : Fin n, (t ^ 2 * S n i j * S n i l) * ∫ ω, g_vec ω j * g_vec ω l ∂P)|
      ≤ ∑ j : Fin n, |∑ l : Fin n, (t ^ 2 * S n i j * S n i l) *
          (∫ ω, m ω j ^ 2 * m ω l ^ 2 ∂P - ∫ ω, g_vec ω j * g_vec ω l ∂P)| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        rw [← Finset.sum_sub_distrib]
        exact le_of_eq (congrArg abs (Finset.sum_congr rfl fun l _ ↦ (mul_sub _ _ _).symm))
    _ ≤ ∑ j : Fin n, ∑ l : Fin n, (t ^ 2 * S n i j * S n i l) *
          |∫ ω, m ω j ^ 2 * m ω l ^ 2 ∂P - ∫ ω, g_vec ω j * g_vec ω l ∂P| := by
        refine Finset.sum_le_sum fun j _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun l _ ↦ ?_)
        rw [abs_mul, abs_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg t) (hS_vp.nonneg i j))
          (hS_vp.nonneg i l))]
    _ ≤ ∑ j : Fin n, ∑ l : Fin n, ((if j = l then (t ^ 2 * S n i j * S n i l) * 2 else 0) +
          (t ^ 2 * S n i j * S n i l) * (C_cross / Real.sqrt (K n))) := by
        refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun l _ ↦ ?_
        by_cases hjl : j = l
        · subst hjl
          simp only [↓reduceIte]
          refine le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left ?_
            (mul_nonneg (mul_nonneg (sq_nonneg t) (hS_vp.nonneg i j)) (hS_vp.nonneg i j)))
            (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg t) (hS_vp.nonneg i j))
              (hS_vp.nonneg i j)) (div_nonneg hC_cross_pos.le (Real.sqrt_nonneg _)))
          have h1 : |∫ ω, m ω j ^ 2 * m ω j ^ 2 ∂P| ≤ 1 := by
            calc |∫ ω, m ω j ^ 2 * m ω j ^ 2 ∂P|
                ≤ ∫ ω, |m ω j ^ 2 * m ω j ^ 2| ∂P := abs_integral_le_integral_abs
              _ ≤ ∫ _ω, (1 : ℝ) ∂P :=
                  integral_mono (hm_int j j).abs (integrable_const 1) fun ω ↦ by
                    rw [abs_mul, abs_pow]
                    exact (mul_le_mul
                      (pow_le_one₀ (abs_nonneg _) (abs_interpMag_le_one u _ h _ j))
                      (pow_le_one₀ (abs_nonneg _) (abs_interpMag_le_one u _ h _ j))
                      (sq_nonneg _) zero_le_one).trans_eq (one_mul 1)
              _ = 1 := by simp
          have h2 : |∫ ω, g_vec ω j * g_vec ω j ∂P| ≤ 1 := by
            calc |∫ ω, g_vec ω j * g_vec ω j ∂P|
                ≤ ∫ ω, |g_vec ω j * g_vec ω j| ∂P := abs_integral_le_integral_abs
              _ ≤ ∫ _ω, (1 : ℝ) ∂P :=
                  integral_mono (hg_int j j).abs (integrable_const 1) fun ω ↦ by
                    rw [abs_mul, abs_of_nonneg (skOverlapFun_nonneg _ _)]
                    exact (mul_le_mul (skOverlapFun_le_one _ _) (skOverlapFun_le_one _ _)
                      (skOverlapFun_nonneg _ _) zero_le_one).trans_eq (one_mul 1)
              _ = 1 := by simp
          exact (abs_sub _ _).trans (by linarith)
        · simp only [hjl, ↓reduceIte, zero_add]
          exact mul_le_mul_of_nonneg_left (hcross hn hu hq hI hjl)
            (mul_nonneg (mul_nonneg (sq_nonneg t) (hS_vp.nonneg i j)) (hS_vp.nonneg i l))
    _ = (∑ j : Fin n, (t ^ 2 * S n i j * S n i j) * 2) +
          (t * ∑ j : Fin n, S n i j) * (t * ∑ l : Fin n, S n i l) *
            (C_cross / Real.sqrt (K n)) := by
        simp_rw [Finset.sum_add_distrib]
        congr 1
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [Finset.sum_ite_eq]
        · simp_rw [← Finset.sum_mul]
          congr 1
          calc ∑ j : Fin n, ∑ l : Fin n, t ^ 2 * S n i j * S n i l
              = ∑ j : Fin n, (t * S n i j) * ∑ l : Fin n, (t * S n i l) :=
                Finset.sum_congr rfl fun j _ ↦ by
                  rw [Finset.mul_sum]
                  exact Finset.sum_congr rfl fun l _ ↦ by ring
            _ = (∑ j : Fin n, t * S n i j) * ∑ l : Fin n, t * S n i l :=
                (Finset.sum_mul _ _ _).symm
            _ = (t * ∑ j : Fin n, S n i j) * (t * ∑ l : Fin n, S n i l) := by
                simp_rw [← Finset.mul_sum]
    _ ≤ C_diag / Real.sqrt (K n) + 1 * (C_cross / Real.sqrt (K n)) := by
        refine add_le_add hdiag_sum (mul_le_mul_of_nonneg_right
          ((mul_le_mul hrow1 hrow1 hrow0 zero_le_one).trans_eq (one_mul 1))
          (div_nonneg hC_cross_pos.le (Real.sqrt_nonneg _)))
    _ = (C_diag + C_cross) / Real.sqrt (K n) := by ring

end Papers.arxiv_2604_25535
