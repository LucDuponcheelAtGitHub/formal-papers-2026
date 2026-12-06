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

public import Papers.arxiv_2604_25535.AmpCavityProximity

import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Hadamard-Residual Concentration and Onsager Second-Order Decay

Direct proof under standard Lean axioms of the fourth-moment Hadamard-square fluctuation bound
$\sup_{i \in [n]} \mathbb{E}[((W \odot W - t S) q(z^l))_i^4] \to 0$ (cited as Lemma 21 of
Hachem, *Stochastic Process. Appl.* **170** (2024), Paper No. 104276 in the proof of
Equation (26) in `arXiv:2604.25535v2`), together with the resulting $L^2$ Onsager second-order
error estimate for polynomial AMP iterates.

## Main declarations

- `Papers.arxiv_2604_25535.tendsto_sup_hadamardSq_sub_pow_four`: uniform fourth-moment
  convergence $\sup_{i \in [n]} \mathbb{E}[((W \odot W - t S) q(z^l))_i^4] \to 0$.
- `Papers.arxiv_2604_25535.integrable_hadamardSq_sub_mul_sq`: integrability of
  $\|\mathrm{diag}((W \odot W - t S) q(z^{l_1})) p(z^{l_2})\|_n^2$.
- `Papers.arxiv_2604_25535.tendsto_hadamardSq_sub_mul_sq`:
  $\mathbb{E}\|\mathrm{diag}((W \odot W - t S) q(z^{l_1})) p(z^{l_2})\|_n^2 \to 0$.

## Source correspondence

- Walid Hachem, *The SK model with a sparse variance profile: free energy and AMP-based
  magnetization estimation at high temperature*, `arXiv:2604.25535v2`, Section 2.3, Proof of
  Lemma 17 (Equation (26), `arxiv.tex`, lines 1941--1955).
- Walid Hachem, *Approximate message passing for sparse matrices with application to the
  equilibria of large ecological Lotka--Volterra systems*, *Stochastic Process. Appl.* **170**
  (2024), Paper No. 104276, Lemma 21 (proved here directly under standard Lean axioms).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2604_25535

open MeasureTheory ProbabilityTheory Filter Matrix
open scoped Topology ENNReal NNReal BigOperators

/-! ### Private algebraic and measurability helpers -/

private lemma two_pow_sum_le_ho {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (m : ℕ) :
    (a + b) ^ m ≤ 2 ^ m * (a ^ m + b ^ m) := by
  rcases le_total a b with hle | hle
  · have hs : a + b ≤ 2 * b := by linarith
    calc (a + b) ^ m ≤ (2 * b) ^ m := pow_le_pow_left₀ (by positivity) hs m
      _ = 2 ^ m * b ^ m := mul_pow 2 b m
      _ ≤ 2 ^ m * (a ^ m + b ^ m) := by gcongr; exact le_add_of_nonneg_left (pow_nonneg ha m)
  · have hs : a + b ≤ 2 * a := by linarith
    calc (a + b) ^ m ≤ (2 * a) ^ m := pow_le_pow_left₀ (by positivity) hs m
      _ = 2 ^ m * a ^ m := mul_pow 2 a m
      _ ≤ 2 ^ m * (a ^ m + b ^ m) := by gcongr; exact le_add_of_nonneg_right (pow_nonneg hb m)

private lemma measurable_matrix_apply_ho2 {n : ℕ} (i j : Fin n) :
    Measurable (fun W : Matrix (Fin n) (Fin n) ℝ ↦ W i j) :=
  (measurable_pi_apply j).comp (measurable_pi_apply i)

private lemma hasLaw_entry_zero_ae {n : ℕ} {t : ℝ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS_nonneg : ∀ i j, 0 ≤ S i j) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Ω → Matrix (Fin n) (Fin n) ℝ} (hW : IsSKMatrix t S P W)
    {i r : Fin n} (hr0 : ¬ 0 < S i r) :
    ∀ᵐ ω ∂P, W ω i r = 0 := by
  have hS0 : S i r = 0 := le_antisymm (not_lt.mp hr0) (hS_nonneg i r)
  have hlaw := hW.hasLaw_entry i r
  rw [hS0, mul_zero, Real.toNNReal_zero, gaussianReal_zero_var] at hlaw
  have hmeas : P {ω | W ω i r ≠ 0} = 0 := by
    have hpre : ({ω | W ω i r ≠ 0} : Set Ω) = (fun ω ↦ W ω i r) ⁻¹' ({0}ᶜ : Set ℝ) := rfl
    rw [hpre, ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable
        (measurableSet_singleton 0).compl, hlaw.map_eq,
      Measure.dirac_apply' 0 (measurableSet_singleton 0).compl]
    simp
  exact ae_iff.mpr hmeas

/-! ### Term B: fourth-moment bound on `(W ⊙ W - t S) *ᵥ (q(z^l) - q(cxIter l {i}))` -/

private lemma hadamard_diff_cavity_fourth_bound
    {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {K : ℕ → ℝ} {Cs Ccard t : ℝ}
    (hC : SatisfiesAssCard S K Cs Ccard) (ht : 0 ≤ t)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {W : ∀ n, Ω n → Matrix (Fin n) (Fin n) ℝ}
    (hW : IsSKMatrixSeq t S P W) (f q : Polynomial ℝ) (l : ℕ) :
    ∃ C > 0, ∀ {n : ℕ}, 0 < n → ∀ i : Fin n,
      Integrable (fun ω ↦ (∑ r ∈ Finset.univ.filter (· ≠ i),
        ((W n ω i r) ^ 2 - t * S n i r) *
          (q.eval (ampZIter f (W n ω) l r) - q.eval (cxIter f (W n ω) l {i} r))) ^ 4)
        (P n) ∧
      ∫ ω, (∑ r ∈ Finset.univ.filter (· ≠ i),
        ((W n ω i r) ^ 2 - t * S n i r) *
          (q.eval (ampZIter f (W n ω) l r) - q.eval (cxIter f (W n ω) l {i} r))) ^ 4
          ∂(P n) ≤
        C * (⨆ (i' : Fin n) (r : {r : Fin n // r ≠ i'}),
          ∫ ω, |ampZIter f (W n ω) l r.1 - cxIter f (W n ω) l {i'} r.1| ^ (16 : ℝ)
            ∂(P n)) ^ (1 / 4 : ℝ) := by
  have hK := hC.satisfiesAssK
  have hW' := (isSKMatrixSeq_def t S P W).mp hW
  obtain ⟨_, Cq, hCq, a, _, hlip⟩ := isPseudoLipschitz_iff.mp (Polynomial.isPseudoLipschitz q)
  obtain ⟨Mz16, hMz16, hbd_z16⟩ := exists_integral_abs_ampZIter_rpow_le hC ht hW f l
    (b := (16 * a : ℝ)) (by positivity)
  obtain ⟨Mx16, hMx16, hbd_x16⟩ := exists_integral_abs_cxIter_rpow_le hK ht f l
    (b := (16 * a : ℝ)) (by positivity)
  let G₈ : ℝ := ∫ x : ℝ, (x ^ 2 - 1) ^ 8 ∂gaussianReal 0 1
  have hG₈_nn : 0 ≤ G₈ := integral_nonneg fun x ↦ by
    have : (x ^ 2 - 1) ^ 8 = ((x ^ 2 - 1) ^ 4) ^ 2 := by ring
    rw [this]; exact sq_nonneg _
  let M_env : ℝ := 3 ^ 16 * (1 + Mz16 + Mx16)
  let C_B : ℝ := cRow S ^ 4 * t ^ 4 * Real.sqrt G₈ * Cq ^ 4 * Real.sqrt M_env + 1
  have hC_B : 0 < C_B := by positivity
  refine ⟨C_B, hC_B, fun {n} hn i ↦ ?_⟩
  have hVP := hK.isVarianceProfile hn
  have hWn := hW' n hn
  have : IsProbabilityMeasure (P n) := hWn.isProbabilityMeasure
  let ε₁₆ : ℝ := ⨆ (i' : Fin n) (r : {r : Fin n // r ≠ i'}),
    ∫ ω, |ampZIter f (W n ω) l r.1 - cxIter f (W n ω) l {i'} r.1| ^ (16 : ℝ) ∂(P n)
  have hε₁₆_nn : 0 ≤ ε₁₆ := iSup_nonneg_of_finite fun _ ↦ iSup_nonneg_of_finite fun _ ↦
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  let R : Finset (Fin n) := Finset.univ.filter (· ≠ i)
  let Rpos : Finset (Fin n) := R.filter fun r ↦ 0 < S n i r
  let Δ : Fin n → Ω n → ℝ := fun r ω ↦
    q.eval (ampZIter f (W n ω) l r) - q.eval (cxIter f (W n ω) l {i} r)
  have hΔ_int8 : ∀ r ∈ R, Integrable (fun ω ↦ (Δ r ω) ^ 8) (P n) := fun r _ ↦ by
    obtain ⟨_, _, hq8⟩ := integrable_poly_ampZIter_even_pow hC ht hW f q l 4
    obtain ⟨hx8, _⟩ := (exists_integral_pl_cxIter_le hK ht f
      ((Polynomial.isPseudoLipschitz q).pow 8) l).choose_spec.2 n hn (P n) (W n) hWn {i} r
    have hdom := ((hq8 n hn r).1.add hx8.abs).const_mul (2 ^ 8)
    have hΔm : Measurable fun M : Matrix (Fin n) (Fin n) ℝ ↦
        (q.eval (ampZIter f M l r) - q.eval (cxIter f M l {i} r)) ^ 8 :=
      ((q.continuous.measurable.comp (measurable_ampZIter f l r)).sub
        (q.continuous.measurable.comp (measurable_cxIter f l {i} r))).pow_const 8
    have hm : AEStronglyMeasurable (fun ω ↦ (Δ r ω) ^ 8) (P n) :=
      (hΔm.comp_aemeasurable hWn.aemeasurable).aestronglyMeasurable
    refine hdom.mono' hm (Filter.Eventually.of_forall fun ω ↦ ?_)
    have h8_abs : (Δ r ω) ^ 8 = |Δ r ω| ^ 8 := by
      calc (Δ r ω) ^ 8 = ((Δ r ω) ^ 2) ^ 4 := by ring
        _ = (|Δ r ω| ^ 2) ^ 4 := by rw [sq_abs]
        _ = |Δ r ω| ^ 8 := by ring
    have h1 := pow_le_pow_left₀ (abs_nonneg _)
      (abs_sub (q.eval (ampZIter f (W n ω) l r)) (q.eval (cxIter f (W n ω) l {i} r))) 8
    have h2 := two_pow_sum_le_ho (abs_nonneg (q.eval (ampZIter f (W n ω) l r)))
      (abs_nonneg (q.eval (cxIter f (W n ω) l {i} r))) 8
    have h3 : |q.eval (ampZIter f (W n ω) l r)| ^ 8 =
        q.eval (ampZIter f (W n ω) l r) ^ (2 * 4) := by
      calc |q.eval (ampZIter f (W n ω) l r)| ^ 8
          = (|q.eval (ampZIter f (W n ω) l r)| ^ 2) ^ 4 := by ring
        _ = (q.eval (ampZIter f (W n ω) l r) ^ 2) ^ 4 := by rw [sq_abs]
        _ = q.eval (ampZIter f (W n ω) l r) ^ (2 * 4) := by ring
    have h4 : |q.eval (cxIter f (W n ω) l {i} r)| ^ 8 =
        |q.eval (cxIter f (W n ω) l {i} r) ^ 8| := by rw [abs_pow]
    rw [Real.norm_eq_abs, abs_of_nonneg (by
      have : (Δ r ω) ^ 8 = ((Δ r ω) ^ 4) ^ 2 := by ring
      rw [this]; exact sq_nonneg _), h8_abs]
    exact h1.trans (h2.trans (by simp only [Pi.add_apply, h3, h4]; rfl))
  have hzero_ae : ∀ r ∈ R \ Rpos, ∀ᵐ ω ∂(P n), W n ω i r = 0 := fun r hr ↦
    hasLaw_entry_zero_ae hVP.nonneg hWn fun hp ↦
      (Finset.mem_sdiff.mp hr).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hr).1, hp⟩)
  have hsum_ae : (fun ω ↦ (∑ r ∈ R, ((W n ω i r) ^ 2 - t * S n i r) * Δ r ω) ^ 4) =ᵐ[P n]
      fun ω ↦ (∑ r ∈ Rpos, S n i r * (((W n ω i r) ^ 2 / S n i r - t) * Δ r ω)) ^ 4 := by
    have hae_all : ∀ᵐ ω ∂(P n), ∀ r ∈ R \ Rpos, W n ω i r = 0 :=
      (ae_ball_iff (Finset.countable_toSet _)).mpr hzero_ae
    filter_upwards [hae_all] with ω hω
    congr 1
    rw [← Finset.sum_sdiff (Finset.filter_subset _ R : Rpos ⊆ R)]
    have hz : ∑ r ∈ R \ Rpos, ((W n ω i r) ^ 2 - t * S n i r) * Δ r ω = 0 :=
      Finset.sum_eq_zero fun r hr ↦ by
        have hS0 : S n i r = 0 := by
          have h1 := Finset.mem_sdiff.mp hr
          exact le_antisymm (not_lt.mp fun hp ↦ h1.2 (Finset.mem_filter.mpr ⟨h1.1, hp⟩))
            (hVP.nonneg i r)
        rw [hω r hr, hS0, mul_zero, sq, mul_zero, sub_self, zero_mul]
    rw [hz, zero_add]
    exact Finset.sum_congr rfl fun r hr ↦ by
      have hSpos : S n i r ≠ 0 := (Finset.mem_filter.mp hr).2.ne'
      field_simp [hSpos]
  have hterm_le : ∀ r ∈ Rpos, Integrable (fun ω ↦
      ((W n ω i r) ^ 2 / S n i r - t) ^ 4 * (Δ r ω) ^ 4) (P n) ∧
      ∫ ω, ((W n ω i r) ^ 2 / S n i r - t) ^ 4 * (Δ r ω) ^ 4 ∂(P n) ≤
        t ^ 4 * Real.sqrt G₈ * Cq ^ 4 * Real.sqrt M_env * ε₁₆ ^ (1 / 4 : ℝ) := fun r hr ↦ by
    have hSpos : 0 < S n i r := (Finset.mem_filter.mp hr).2
    let Y : Ω n → ℝ := fun ω ↦ ((W n ω i r) ^ 2 / S n i r - t) ^ 4
    let Z' : Ω n → ℝ := fun ω ↦ (Δ r ω) ^ 4
    have hYm : AEStronglyMeasurable Y (P n) :=
      ((((((measurable_matrix_apply_ho2 i r).pow_const 2).div_const (S n i r)).sub
        measurable_const).pow_const 4).comp_aemeasurable hWn.aemeasurable).aestronglyMeasurable
    have hZm0 : Measurable fun M : Matrix (Fin n) (Fin n) ℝ ↦
        (q.eval (ampZIter f M l r) - q.eval (cxIter f M l {i} r)) ^ 4 :=
      ((q.continuous.measurable.comp (measurable_ampZIter f l r)).sub
        (q.continuous.measurable.comp (measurable_cxIter f l {i} r))).pow_const 4
    have hZm : AEStronglyMeasurable Z' (P n) :=
      (hZm0.comp_aemeasurable hWn.aemeasurable).aestronglyMeasurable
    let ψ : ℝ → ℝ := fun w ↦ (w ^ 2 / S n i r - t) ^ 8
    have hY2_fn : (fun ω ↦ Y ω ^ 2) = ψ ∘ (fun ω ↦ W n ω i r) := funext fun ω ↦ by
      dsimp [Y, ψ, Function.comp_def]; rw [← pow_mul]
    have hψ_m : Measurable ψ := by dsimp [ψ]; fun_prop
    have hψ_int : Integrable ψ (gaussianReal 0 (t * S n i r).toNNReal) := by
      rw [← gaussianReal_map_sqrt_mul (mul_nonneg ht hSpos.le),
        integrable_map_measure hψ_m.aestronglyMeasurable (measurable_const_mul _).aemeasurable]
      have hfn : (ψ ∘ fun x : ℝ ↦ Real.sqrt (t * S n i r) * x) =
          fun x ↦ t ^ 8 * (x ^ 2 - 1) ^ 8 := funext fun x ↦ by
        dsimp [Function.comp_def, ψ]
        rw [mul_pow, Real.sq_sqrt (mul_nonneg ht hSpos.le)]
        have hS_ne : S n i r ≠ 0 := hSpos.ne'
        have heq_sub : t * S n i r * x ^ 2 / S n i r - t = t * (x ^ 2 - 1) := by
          field_simp [hS_ne]
        rw [heq_sub, mul_pow]
      rw [hfn]
      exact (integrable_sq_sub_one_pow_gaussianReal 8).const_mul _
    have hY2_eq : ∫ ω, Y ω ^ 2 ∂(P n) = t ^ 8 * G₈ := by
      have hlaw := hWn.hasLaw_entry i r
      have hmp := gaussianReal_map_sqrt_mul (mul_nonneg ht hSpos.le)
      rw [hY2_fn, hlaw.integral_comp hψ_m.aestronglyMeasurable, ← hmp,
        integral_map (measurable_const_mul _).aemeasurable hψ_m.aestronglyMeasurable]
      have hfn : (fun x : ℝ ↦ ψ (Real.sqrt (t * S n i r) * x)) =
          fun x ↦ t ^ 8 * (x ^ 2 - 1) ^ 8 := funext fun x ↦ by
        dsimp [ψ]
        rw [mul_pow, Real.sq_sqrt (mul_nonneg ht hSpos.le)]
        have hS_ne : S n i r ≠ 0 := hSpos.ne'
        have heq_sub : t * S n i r * x ^ 2 / S n i r - t = t * (x ^ 2 - 1) := by
          field_simp [hS_ne]
        rw [heq_sub, mul_pow]
      rw [hfn, integral_const_mul]
    have hY2_int : Integrable (fun ω ↦ Y ω ^ 2) (P n) := by
      rw [hY2_fn]
      exact (hWn.hasLaw_entry i r).integrable_fun_comp hψ_int
    have hZ2_int : Integrable (fun ω ↦ Z' ω ^ 2) (P n) := by
      simpa only [Z', ← pow_mul] using hΔ_int8 r (Finset.mem_filter.mp hr).1
    obtain ⟨hYZ_int, hYZ_cs⟩ := integrable_and_abs_integral_mul_le hYm hZm hY2_int hZ2_int
    have hZ2_le : ∫ ω, Z' ω ^ 2 ∂(P n) ≤ Cq ^ 8 * Real.sqrt M_env * Real.sqrt ε₁₆ := by
      let U : Ω n → ℝ := fun ω ↦
        |ampZIter f (W n ω) l r - cxIter f (W n ω) l {i} r| ^ (8 : ℝ)
      let V : Ω n → ℝ := fun ω ↦
        (1 + |ampZIter f (W n ω) l r| ^ a + |cxIter f (W n ω) l {i} r| ^ a) ^ 8
      have hU_m : AEStronglyMeasurable U (P n) :=
        (((continuous_abs.rpow_const fun _ ↦ Or.inr (by norm_num : (0 : ℝ) ≤ 8)).measurable.comp
          ((measurable_ampZIter f l r).sub
            (measurable_cxIter f l {i} r))).comp_aemeasurable
              hWn.aemeasurable).aestronglyMeasurable
      have hV_m : AEStronglyMeasurable V (P n) :=
        ((((measurable_const.add ((continuous_abs.pow a).measurable.comp
            (measurable_ampZIter f l r))).add ((continuous_abs.pow a).measurable.comp
            (measurable_cxIter f l {i} r))).pow_const 8).comp_aemeasurable
              hWn.aemeasurable).aestronglyMeasurable
      have hU2_eq : (fun ω ↦ U ω ^ 2) = fun ω ↦
          |ampZIter f (W n ω) l r - cxIter f (W n ω) l {i} r| ^ (16 : ℝ) := funext fun ω ↦ by
        dsimp [U]
        rw [← Real.rpow_natCast (_ ^ (8 : ℝ)) 2, ← Real.rpow_mul (abs_nonneg _)]
        norm_num
      have hU2_int : Integrable (fun ω ↦ U ω ^ 2) (P n) := by
        rw [hU2_eq]
        obtain ⟨_, _, hz⟩ := exists_integral_abs_ampZIter_rpow_le hC ht hW f l
          (b := 16) (by norm_num)
        obtain ⟨_, _, hx⟩ := exists_integral_abs_cxIter_rpow_le hK ht f l
          (b := 16) (by norm_num)
        have hdom := ((hz n hn r).1.add (hx n hn (P n) (W n) hWn {i} r).1).const_mul (2 ^ 16)
        refine hdom.mono' ((hU_m.pow 2).congr (Filter.Eventually.of_forall fun ω ↦
          congrFun hU2_eq ω)) (Filter.Eventually.of_forall fun ω ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        have h16 := Real.rpow_le_rpow (abs_nonneg _)
          (abs_sub (ampZIter f (W n ω) l r) (cxIter f (W n ω) l {i} r))
          (by norm_num : (0 : ℝ) ≤ 16)
        have h216 : (2 : ℝ) ^ (16 : ℝ) = (2 ^ 16 : ℝ) := by norm_num
        have h16' : (|ampZIter f (W n ω) l r| + |cxIter f (W n ω) l {i} r|) ^ (16 : ℝ) ≤
            (2 ^ 16 : ℝ) * (|ampZIter f (W n ω) l r| ^ (16 : ℝ) +
              |cxIter f (W n ω) l {i} r| ^ (16 : ℝ)) := by
          rcases le_total |ampZIter f (W n ω) l r| |cxIter f (W n ω) l {i} r| with h | h
          · calc (|ampZIter f (W n ω) l r| + |cxIter f (W n ω) l {i} r|) ^ (16 : ℝ)
                ≤ (2 * |cxIter f (W n ω) l {i} r|) ^ (16 : ℝ) :=
                  Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
              _ = (2 : ℝ) ^ (16 : ℝ) * |cxIter f (W n ω) l {i} r| ^ (16 : ℝ) :=
                  Real.mul_rpow zero_le_two (abs_nonneg _)
              _ ≤ (2 ^ 16 : ℝ) * (|ampZIter f (W n ω) l r| ^ (16 : ℝ) +
                    |cxIter f (W n ω) l {i} r| ^ (16 : ℝ)) := by
                  rw [h216]; gcongr
                  exact le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) _)
          · calc (|ampZIter f (W n ω) l r| + |cxIter f (W n ω) l {i} r|) ^ (16 : ℝ)
                ≤ (2 * |ampZIter f (W n ω) l r|) ^ (16 : ℝ) :=
                  Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
              _ = (2 : ℝ) ^ (16 : ℝ) * |ampZIter f (W n ω) l r| ^ (16 : ℝ) :=
                  Real.mul_rpow zero_le_two (abs_nonneg _)
              _ ≤ (2 ^ 16 : ℝ) * (|ampZIter f (W n ω) l r| ^ (16 : ℝ) +
                    |cxIter f (W n ω) l {i} r| ^ (16 : ℝ)) := by
                  rw [h216]; gcongr
                  exact le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _)
        exact h16.trans h16'
      obtain ⟨hz16_int, hz16_le⟩ := hbd_z16 n hn r
      obtain ⟨hx16_int, hx16_le⟩ := hbd_x16 n hn (P n) (W n) hWn {i} r
      have hV2_dom : Integrable (fun ω ↦ 3 ^ 16 * (1 + |ampZIter f (W n ω) l r| ^ (16 * a : ℝ) +
          |cxIter f (W n ω) l {i} r| ^ (16 * a : ℝ))) (P n) :=
        (((integrable_const 1).fun_add hz16_int).fun_add hx16_int).const_mul _
      have hV2_pt : ∀ ω, V ω ^ 2 ≤ 3 ^ 16 * (1 + |ampZIter f (W n ω) l r| ^ (16 * a : ℝ) +
          |cxIter f (W n ω) l {i} r| ^ (16 * a : ℝ)) := fun ω ↦ by
        dsimp [V]
        rw [← pow_mul]
        have htri := add_three_pow_le zero_le_one
          (pow_nonneg (abs_nonneg (ampZIter f (W n ω) l r)) a)
          (pow_nonneg (abs_nonneg (cxIter f (W n ω) l {i} r)) a) 16
        have hp1 : ∀ z : ℝ, (|z| ^ a) ^ 16 = |z| ^ (16 * a : ℝ) := fun z ↦ by
          rw [← pow_mul, ← Real.rpow_natCast |z| (a * 16)]
          congr 1; push_cast; ring
        simpa [hp1] using htri
      have hV2_int : Integrable (fun ω ↦ V ω ^ 2) (P n) :=
        hV2_dom.mono' (hV_m.pow 2) (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hV2_pt ω)
      obtain ⟨hUV_int, hUV_cs⟩ := integrable_and_abs_integral_mul_le hU_m hV_m hU2_int hV2_int
      have hZ2_pt : ∀ ω, Z' ω ^ 2 ≤ Cq ^ 8 * (U ω * V ω) := fun ω ↦ by
        dsimp [Z', U, V]
        have h8_abs : (Δ r ω) ^ 8 = |Δ r ω| ^ 8 := by
          calc (Δ r ω) ^ 8 = ((Δ r ω) ^ 2) ^ 4 := by ring
            _ = (|Δ r ω| ^ 2) ^ 4 := by rw [sq_abs]
            _ = |Δ r ω| ^ 8 := by ring
        rw [← pow_mul, h8_abs]
        have hl := pow_le_pow_left₀ (abs_nonneg _)
          (hlip (ampZIter f (W n ω) l r) (cxIter f (W n ω) l {i} r)) 8
        have hrp : |ampZIter f (W n ω) l r - cxIter f (W n ω) l {i} r| ^ (8 : ℕ) =
            |ampZIter f (W n ω) l r - cxIter f (W n ω) l {i} r| ^ (8 : ℝ) :=
          (Real.rpow_natCast |ampZIter f (W n ω) l r - cxIter f (W n ω) l {i} r| 8).symm
        rw [mul_pow, mul_pow, hrp] at hl
        exact hl.trans_eq (by ring)
      have hV2_le : ∫ ω, V ω ^ 2 ∂(P n) ≤ M_env := by
        refine (integral_mono hV2_int hV2_dom hV2_pt).trans ?_
        rw [integral_const_mul, integral_add ((integrable_const 1).fun_add hz16_int) hx16_int,
          integral_add (integrable_const 1) hz16_int, integral_const, probReal_univ, one_smul]
        dsimp [M_env]; linarith
      have hr_ne : r ≠ i := (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2
      have hU2_le : ∫ ω, U ω ^ 2 ∂(P n) ≤ ε₁₆ := by
        rw [hU2_eq]
        exact (le_ciSup (f := fun r' : {r' : Fin n // r' ≠ i} ↦
            ∫ ω, |ampZIter f (W n ω) l r'.1 - cxIter f (W n ω) l {i} r'.1| ^ (16 : ℝ) ∂(P n))
            (Set.toFinite _).bddAbove (⟨r, hr_ne⟩ : {r' : Fin n // r' ≠ i})).trans
          (le_ciSup (f := fun i' : Fin n ↦ ⨆ r' : {r' : Fin n // r' ≠ i'},
            ∫ ω, |ampZIter f (W n ω) l r'.1 - cxIter f (W n ω) l {i'} r'.1| ^ (16 : ℝ) ∂(P n))
            (Set.toFinite _).bddAbove i)
      calc ∫ ω, Z' ω ^ 2 ∂(P n)
          ≤ ∫ ω, Cq ^ 8 * (U ω * V ω) ∂(P n) :=
            integral_mono hZ2_int (hUV_int.const_mul (Cq ^ 8)) hZ2_pt
        _ = Cq ^ 8 * ∫ ω, U ω * V ω ∂(P n) := integral_const_mul _ _
        _ ≤ Cq ^ 8 * (Real.sqrt (∫ ω, U ω ^ 2 ∂(P n)) * Real.sqrt (∫ ω, V ω ^ 2 ∂(P n))) :=
            mul_le_mul_of_nonneg_left ((le_abs_self _).trans hUV_cs) (by positivity)
        _ ≤ Cq ^ 8 * (Real.sqrt ε₁₆ * Real.sqrt M_env) := by gcongr
        _ = Cq ^ 8 * Real.sqrt M_env * Real.sqrt ε₁₆ := by ring
    refine ⟨hYZ_int, ?_⟩
    have hsqrt_Y : Real.sqrt (∫ ω, Y ω ^ 2 ∂(P n)) = t ^ 4 * Real.sqrt G₈ := by
      rw [hY2_eq, Real.sqrt_mul (pow_nonneg ht 8),
        show t ^ 8 = (t ^ 4) ^ 2 by ring, Real.sqrt_sq (pow_nonneg ht 4)]
    have hsqrt_M : Real.sqrt (Real.sqrt M_env) ≤ Real.sqrt M_env := by
      have h1 : (1 : ℝ) ≤ M_env := by
        dsimp [M_env]; nlinarith [hMz16, hMx16, show (1 : ℝ) ≤ 3 ^ 16 by norm_num]
      have h2 : (1 : ℝ) ≤ Real.sqrt M_env := Real.one_le_sqrt.mpr h1
      exact Real.sqrt_le_iff.mpr ⟨zero_le_one.trans h2, by nlinarith⟩
    have hsqrt_Z : Real.sqrt (∫ ω, Z' ω ^ 2 ∂(P n)) ≤
        Cq ^ 4 * Real.sqrt M_env * ε₁₆ ^ (1 / 4 : ℝ) := by
      have h1 := Real.sqrt_le_sqrt hZ2_le
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        show Cq ^ 8 = (Cq ^ 4) ^ 2 by ring, Real.sqrt_sq (pow_nonneg hCq.le 4),
        Real.sqrt_eq_rpow (Real.sqrt ε₁₆), Real.sqrt_eq_rpow ε₁₆,
        ← Real.rpow_mul hε₁₆_nn, show (1 / 2 : ℝ) * (1 / 2 : ℝ) = 1 / 4 by norm_num] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsqrt_M (by positivity)) (Real.rpow_nonneg hε₁₆_nn _))
    calc ∫ ω, Y ω * Z' ω ∂(P n)
        ≤ |∫ ω, Y ω * Z' ω ∂(P n)| := le_abs_self _
      _ ≤ Real.sqrt (∫ ω, Y ω ^ 2 ∂(P n)) * Real.sqrt (∫ ω, Z' ω ^ 2 ∂(P n)) := hYZ_cs
      _ = t ^ 4 * Real.sqrt G₈ * Real.sqrt (∫ ω, Z' ω ^ 2 ∂(P n)) := by rw [hsqrt_Y]
      _ ≤ t ^ 4 * Real.sqrt G₈ * (Cq ^ 4 * Real.sqrt M_env * ε₁₆ ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left hsqrt_Z (by positivity)
      _ = t ^ 4 * Real.sqrt G₈ * Cq ^ 4 * Real.sqrt M_env * ε₁₆ ^ (1 / 4 : ℝ) := by ring
  let domFun : Ω n → ℝ := fun ω ↦ cRow S ^ 3 * ∑ r ∈ Rpos, S n i r *
    (((W n ω i r) ^ 2 / S n i r - t) ^ 4 * (Δ r ω) ^ 4)
  obtain ⟨hsum_dom_int, hsum_dom_eq⟩ := integrable_sum_and_integral Rpos
    (f := fun r ω ↦ S n i r * (((W n ω i r) ^ 2 / S n i r - t) ^ 4 * (Δ r ω) ^ 4))
    fun r hr ↦ (hterm_le r hr).1.const_mul (S n i r)
  have hdom_int : Integrable domFun (P n) := hsum_dom_int.const_mul (cRow S ^ 3)
  have hLHS_m0 : Measurable fun M : Matrix (Fin n) (Fin n) ℝ ↦
      (∑ r ∈ R, ((M i r) ^ 2 - t * S n i r) *
        (q.eval (ampZIter f M l r) - q.eval (cxIter f M l {i} r))) ^ 4 :=
    (measurable_finset_sum_fun R fun r _ ↦
      (((measurable_matrix_apply_ho2 i r).pow_const 2).sub measurable_const).mul
        ((q.continuous.measurable.comp (measurable_ampZIter f l r)).sub
          (q.continuous.measurable.comp (measurable_cxIter f l {i} r)))).pow_const 4
  have hLHS_m : AEStronglyMeasurable (fun ω ↦
      (∑ r ∈ R, ((W n ω i r) ^ 2 - t * S n i r) * Δ r ω) ^ 4) (P n) :=
    (hLHS_m0.comp_aemeasurable hWn.aemeasurable).aestronglyMeasurable
  have hrow_pos : ∑ r ∈ Rpos, S n i r ≤ cRow S :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Rpos)
      fun _ _ _ ↦ hVP.nonneg i _).trans
      ((sum_row_le_rowSumNorm_of_nonneg hVP.nonneg i).trans (hK.rowSumNorm_le_cRow hn))
  have hae_le : ∀ᵐ ω ∂(P n),
      (∑ r ∈ R, ((W n ω i r) ^ 2 - t * S n i r) * Δ r ω) ^ 4 ≤ domFun ω := by
    filter_upwards [hsum_ae] with ω hω
    rw [hω]
    have h4_eq : ∀ x : ℝ, x ^ 4 = |x| ^ (3 + 1) := fun x ↦ by
      calc x ^ 4 = (x ^ 2) ^ 2 := by ring
        _ = (|x| ^ 2) ^ 2 := by rw [sq_abs]
        _ = |x| ^ (3 + 1) := by ring
    have habs_le : (∑ r ∈ Rpos, S n i r * (((W n ω i r) ^ 2 / S n i r - t) * Δ r ω)) ^ 4 ≤
        (∑ r ∈ Rpos, S n i r * |((W n ω i r) ^ 2 / S n i r - t) * Δ r ω|) ^ (3 + 1) := by
      rw [h4_eq]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 4
      exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun r _ ↦ by
        rw [abs_mul, abs_of_nonneg (hVP.nonneg i r)])
    have hw := weighted_sum_pow_succ_le Rpos (w := fun r ↦ S n i r)
      (u := fun r ↦ |((W n ω i r) ^ 2 / S n i r - t) * Δ r ω|)
      (fun r _ ↦ hVP.nonneg i r) (fun _ _ ↦ abs_nonneg _) 3
    have hrhs_eq : (∑ r ∈ Rpos, S n i r * |((W n ω i r) ^ 2 / S n i r - t) * Δ r ω| ^ (3 + 1)) =
        ∑ r ∈ Rpos, S n i r * (((W n ω i r) ^ 2 / S n i r - t) ^ 4 * (Δ r ω) ^ 4) :=
      Finset.sum_congr rfl fun r _ ↦ by
        have h4r : |((W n ω i r) ^ 2 / S n i r - t) * Δ r ω| ^ (3 + 1) =
            (((W n ω i r) ^ 2 / S n i r - t) * Δ r ω) ^ 4 := by
          calc |((W n ω i r) ^ 2 / S n i r - t) * Δ r ω| ^ (3 + 1)
              = (|((W n ω i r) ^ 2 / S n i r - t) * Δ r ω| ^ 2) ^ 2 := by ring
            _ = ((((W n ω i r) ^ 2 / S n i r - t) * Δ r ω) ^ 2) ^ 2 := by rw [sq_abs]
            _ = (((W n ω i r) ^ 2 / S n i r - t) * Δ r ω) ^ 4 := by ring
        rw [h4r, mul_pow]
    have hsum_nn : 0 ≤ ∑ r ∈ Rpos, S n i r *
        (((W n ω i r) ^ 2 / S n i r - t) ^ 4 * (Δ r ω) ^ 4) :=
      Finset.sum_nonneg fun r _ ↦ mul_nonneg (hVP.nonneg i r) (mul_nonneg (by
        have : ((W n ω i r) ^ 2 / S n i r - t) ^ 4 =
            (((W n ω i r) ^ 2 / S n i r - t) ^ 2) ^ 2 := by ring
        rw [this]; exact sq_nonneg _) (by
        have : (Δ r ω) ^ 4 = ((Δ r ω) ^ 2) ^ 2 := by ring
        rw [this]; exact sq_nonneg _))
    refine habs_le.trans (hw.trans ?_)
    rw [hrhs_eq]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Finset.sum_nonneg fun r _ ↦ hVP.nonneg i r) hrow_pos 3) hsum_nn
  have hLHS_int : Integrable (fun ω ↦
      (∑ r ∈ R, ((W n ω i r) ^ 2 - t * S n i r) * Δ r ω) ^ 4) (P n) :=
    hdom_int.mono' hLHS_m (hae_le.mono fun ω hω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (by
        have : (∑ r ∈ R, ((W n ω i r) ^ 2 - t * S n i r) * Δ r ω) ^ 4 =
            ((∑ r ∈ R, ((W n ω i r) ^ 2 - t * S n i r) * Δ r ω) ^ 2) ^ 2 := by ring
        rw [this]; exact sq_nonneg _)]
      exact hω)
  refine ⟨hLHS_int, (integral_mono_ae hLHS_int hdom_int hae_le).trans ?_⟩
  dsimp [domFun]
  rw [integral_const_mul, hsum_dom_eq]
  have hSsum_le : ∑ r ∈ Rpos, ∫ ω, S n i r *
      (((W n ω i r) ^ 2 / S n i r - t) ^ 4 * (Δ r ω) ^ 4) ∂(P n) ≤
      cRow S * (t ^ 4 * Real.sqrt G₈ * Cq ^ 4 * Real.sqrt M_env * ε₁₆ ^ (1 / 4 : ℝ)) := by
    calc ∑ r ∈ Rpos, ∫ ω, S n i r * (((W n ω i r) ^ 2 / S n i r - t) ^ 4 * (Δ r ω) ^ 4) ∂(P n)
        = ∑ r ∈ Rpos, S n i r * ∫ ω, ((W n ω i r) ^ 2 / S n i r - t) ^ 4 * (Δ r ω) ^ 4 ∂(P n) :=
          Finset.sum_congr rfl fun r _ ↦ integral_const_mul _ _
      _ ≤ ∑ r ∈ Rpos, S n i r *
            (t ^ 4 * Real.sqrt G₈ * Cq ^ 4 * Real.sqrt M_env * ε₁₆ ^ (1 / 4 : ℝ)) :=
          Finset.sum_le_sum fun r hr ↦
            mul_le_mul_of_nonneg_left (hterm_le r hr).2 (hVP.nonneg i r)
      _ = (∑ r ∈ Rpos, S n i r) *
            (t ^ 4 * Real.sqrt G₈ * Cq ^ 4 * Real.sqrt M_env * ε₁₆ ^ (1 / 4 : ℝ)) := by
          rw [← Finset.sum_mul]
      _ ≤ cRow S * (t ^ 4 * Real.sqrt G₈ * Cq ^ 4 * Real.sqrt M_env * ε₁₆ ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_right hrow_pos (by positivity)
  have hpow3_nn : 0 ≤ cRow S ^ 3 := pow_nonneg hK.cRow_nonneg 3
  calc cRow S ^ 3 * ∑ r ∈ Rpos, ∫ ω, S n i r *
          (((W n ω i r) ^ 2 / S n i r - t) ^ 4 * (Δ r ω) ^ 4) ∂(P n)
      ≤ cRow S ^ 3 * (cRow S *
          (t ^ 4 * Real.sqrt G₈ * Cq ^ 4 * Real.sqrt M_env * ε₁₆ ^ (1 / 4 : ℝ))) :=
        mul_le_mul_of_nonneg_left hSsum_le hpow3_nn
    _ = (cRow S ^ 4 * t ^ 4 * Real.sqrt G₈ * Cq ^ 4 * Real.sqrt M_env) * ε₁₆ ^ (1 / 4 : ℝ) := by
        ring
    _ ≤ C_B * ε₁₆ ^ (1 / 4 : ℝ) := by
        dsimp [C_B]
        exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hε₁₆_nn _)

/-! ### Uniform Hadamard fourth-moment bound (`[hac-24, Lemma 21]`) and Onsager $L^2$ decay -/

private lemma integrable_hadamardSq_sub_mulVec_pow_four_aux
    {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {K : ℕ → ℝ} {Cs Ccard t : ℝ}
    (hC : SatisfiesAssCard S K Cs Ccard) (ht : 0 ≤ t)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {W : ∀ n, Ω n → Matrix (Fin n) (Fin n) ℝ}
    (hW : IsSKMatrixSeq t S P W) (f q : Polynomial ℝ) (l : ℕ) :
    ∃ CA > 0, ∃ CB > 0, ∀ {n : ℕ}, 0 < n → ∀ i : Fin n,
      Integrable (fun ω ↦
        ((hadamardSq (W n ω) - t • S n) *ᵥ fun r ↦ q.eval (ampZIter f (W n ω) l r)) i ^ 4)
        (P n) ∧
      ∫ ω, ((hadamardSq (W n ω) - t • S n) *ᵥ fun r ↦ q.eval (ampZIter f (W n ω) l r)) i ^ 4
          ∂(P n) ≤
        CA * (K n)⁻¹ ^ 2 +
        CB * (⨆ (i' : Fin n) (r : {r : Fin n // r ≠ i'}),
          ∫ ω, |ampZIter f (W n ω) l r.1 - cxIter f (W n ω) l {i'} r.1| ^ (16 : ℝ)
            ∂(P n)) ^ (1 / 4 : ℝ) := by
  have hK := hC.satisfiesAssK
  have hW' := (isSKMatrixSeq_def t S P W).mp hW
  obtain ⟨CA, hCA, hbdA⟩ := hadamard_diag_cavity_fourth_le hC ht f q l
  obtain ⟨CB, hCB, hbdB⟩ := hadamard_diff_cavity_fourth_bound hC ht hW f q l
  refine ⟨16 * CA, by positivity, 16 * CB, by positivity, fun {n} hn i ↦ ?_⟩
  have hWn := hW' n hn
  have hVP := hK.isVarianceProfile hn
  have : IsProbabilityMeasure (P n) := hWn.isProbabilityMeasure
  let R : Finset (Fin n) := Finset.univ.filter (· ≠ i)
  let A : Ω n → ℝ := fun ω ↦ ∑ r ∈ R,
    ((W n ω i r) ^ 2 - t * S n i r) * q.eval (cxIter f (W n ω) l {i} r)
  let B : Ω n → ℝ := fun ω ↦ ∑ r ∈ R,
    ((W n ω i r) ^ 2 - t * S n i r) *
      (q.eval (ampZIter f (W n ω) l r) - q.eval (cxIter f (W n ω) l {i} r))
  obtain ⟨hA_int, hA_le⟩ := hbdA hn hWn i
  obtain ⟨hB_int, hB_le⟩ := hbdB hn i
  let rowH : Matrix (Fin n) (Fin n) ℝ → ℝ := fun M ↦
    ∑ r : Fin n, ((M i r) ^ 2 - t * S n i r) * q.eval (ampZIter f M l r)
  have hrowH_eq : ∀ M,
      ((hadamardSq M - t • S n) *ᵥ fun r ↦ q.eval (ampZIter f M l r)) i = rowH M := fun M ↦ by
    simp [rowH, Matrix.mulVec, dotProduct, hadamardSq_apply]
  have hH_ae : (fun ω ↦
      ((hadamardSq (W n ω) - t • S n) *ᵥ fun r ↦ q.eval (ampZIter f (W n ω) l r)) i ^ 4) =ᵐ[P n]
      fun ω ↦ (A ω + B ω) ^ 4 := by
    filter_upwards [hWn.ae_diag_zero hVP.diag_zero] with ω hω
    congr 1
    rw [hrowH_eq]
    dsimp only [rowH]
    have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
      (· ≠ i) fun r ↦ ((W n ω i r) ^ 2 - t * S n i r) * q.eval (ampZIter f (W n ω) l r)).symm
    have hdiag : ∑ r ∈ Finset.univ.filter (fun x ↦ ¬ x ≠ i),
        ((W n ω i r) ^ 2 - t * S n i r) * q.eval (ampZIter f (W n ω) l r) = 0 :=
      Finset.sum_eq_zero fun r hr ↦ by
        have hri : r = i := Decidable.not_not.mp (Finset.mem_filter.mp hr).2
        rw [hri, hω i, hVP.diag_zero i, mul_zero, sq, mul_zero, sub_self, zero_mul]
    rw [hsplit, hdiag, add_zero]
    dsimp [A, B, R]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  have hAB_dom : Integrable (fun ω ↦ 16 * (A ω ^ 4 + B ω ^ 4)) (P n) :=
    (hA_int.add hB_int).const_mul 16
  have hrowH_m : Measurable fun M ↦ rowH M ^ 4 :=
    (measurable_finset_sum_fun Finset.univ fun r _ ↦
      (((measurable_matrix_apply_ho2 i r).pow_const 2).sub measurable_const).mul
        (q.continuous.measurable.comp (measurable_ampZIter f l r))).pow_const 4
  have hH_m : AEStronglyMeasurable (fun ω ↦
      ((hadamardSq (W n ω) - t • S n) *ᵥ fun r ↦ q.eval (ampZIter f (W n ω) l r)) i ^ 4)
      (P n) := by
    simp only [hrowH_eq]
    exact (hrowH_m.comp_aemeasurable hWn.aemeasurable).aestronglyMeasurable
  have hae_le : (fun ω ↦
      ((hadamardSq (W n ω) - t • S n) *ᵥ fun r ↦ q.eval (ampZIter f (W n ω) l r)) i ^ 4) ≤ᵐ[P n]
      fun ω ↦ 16 * (A ω ^ 4 + B ω ^ 4) := by
    filter_upwards [hH_ae] with ω hω
    rw [hω]
    have h4 : ∀ x : ℝ, |x| ^ 4 = x ^ 4 := fun x ↦ by
      calc |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
        _ = (x ^ 2) ^ 2 := by rw [sq_abs]
        _ = x ^ 4 := by ring
    calc (A ω + B ω) ^ 4 = |A ω + B ω| ^ 4 := (h4 _).symm
      _ ≤ (|A ω| + |B ω|) ^ 4 := pow_le_pow_left₀ (abs_nonneg _) (abs_add_le _ _) 4
      _ ≤ 2 ^ 4 * (|A ω| ^ 4 + |B ω| ^ 4) :=
          two_pow_sum_le_ho (abs_nonneg _) (abs_nonneg _) 4
      _ = 16 * (A ω ^ 4 + B ω ^ 4) := by rw [h4, h4]; norm_num
  have hH_int : Integrable (fun ω ↦
      ((hadamardSq (W n ω) - t • S n) *ᵥ fun r ↦ q.eval (ampZIter f (W n ω) l r)) i ^ 4)
      (P n) :=
    hAB_dom.mono' hH_m (hae_le.mono fun ω hω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (by
        have : ∀ x : ℝ, 0 ≤ x ^ 4 := fun x ↦ by
          have : x ^ 4 = (x ^ 2) ^ 2 := by ring
          rw [this]; exact sq_nonneg _
        exact this _)]
      exact hω)
  refine ⟨hH_int, (integral_mono_ae hH_int hAB_dom hae_le).trans ?_⟩
  rw [integral_const_mul, integral_add hA_int hB_int]
  have hsum_le : ∫ ω, A ω ^ 4 ∂(P n) + ∫ ω, B ω ^ 4 ∂(P n) ≤
      CA * (K n)⁻¹ ^ 2 +
      CB * (⨆ (i' : Fin n) (r : {r : Fin n // r ≠ i'}),
        ∫ ω, |ampZIter f (W n ω) l r.1 - cxIter f (W n ω) l {i'} r.1| ^ (16 : ℝ)
          ∂(P n)) ^ (1 / 4 : ℝ) :=
    add_le_add hA_le hB_le
  nlinarith

/-- Uniform fourth-moment Hadamard-square fluctuation decay
$\sup_{i \in [n]} \mathbb{E}[((W \odot W - t S) q(z^l))_i^4] \to 0$ (Lemma 21 of
Hachem, *Stochastic Process. Appl.* **170** (2024), Paper No. 104276), proved here directly
under standard Lean axioms. -/
theorem tendsto_sup_hadamardSq_sub_pow_four
    {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {K : ℕ → ℝ} {Cs Ccard t : ℝ}
    (hC : SatisfiesAssCard S K Cs Ccard) (ht : 0 ≤ t)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {W : ∀ n, Ω n → Matrix (Fin n) (Fin n) ℝ}
    (hW : IsSKMatrixSeq t S P W) (f q : Polynomial ℝ) (l : ℕ) :
    Tendsto (fun n ↦ ⨆ i : Fin n,
      ∫ ω, ((hadamardSq (W n ω) - t • S n) *ᵥ fun r ↦ q.eval (ampZIter f (W n ω) l r)) i ^ 4
        ∂(P n)) atTop (𝓝 0) := by
  have hK := hC.satisfiesAssK
  obtain ⟨CA, hCA, CB, hCB, hbd⟩ := integrable_hadamardSq_sub_mulVec_pow_four_aux hC ht hW f q l
  have hK_inv : Tendsto (fun n ↦ (K n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hK.isSparsityScale.tendsto_atTop
  have hsup16 := tendsto_sup_ampZIter_sub_cxIter_rpow hC ht hW f l (b := 16) (by norm_num)
  have hrpow0 : Tendsto (fun x : ℝ ↦ x ^ (1 / 4 : ℝ)) (𝓝 0) (𝓝 0) := by
    have h0 := (Real.continuousAt_rpow_const (0 : ℝ) (1 / 4 : ℝ) (Or.inr (by norm_num))).tendsto
    simpa only [Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0)] using h0
  have hlim_rhs : Tendsto (fun n ↦ CA * (K n)⁻¹ ^ 2 +
      CB * (⨆ (i : Fin n) (r : {r : Fin n // r ≠ i}),
        ∫ ω, |ampZIter f (W n ω) l r.1 - cxIter f (W n ω) l {i} r.1| ^ (16 : ℝ)
          ∂(P n)) ^ (1 / 4 : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ CA * (K n)⁻¹ ^ 2) atTop (𝓝 0) := by
      simpa only [mul_zero, zero_pow two_ne_zero] using (hK_inv.pow 2).const_mul CA
    have h2 : Tendsto (fun n ↦ CB * (⨆ (i : Fin n) (r : {r : Fin n // r ≠ i}),
        ∫ ω, |ampZIter f (W n ω) l r.1 - cxIter f (W n ω) l {i} r.1| ^ (16 : ℝ)
          ∂(P n)) ^ (1 / 4 : ℝ)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using (hrpow0.comp hsup16).const_mul CB
    simpa only [add_zero] using h1.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs
    (Eventually.of_forall fun _ ↦ iSup_nonneg_of_finite fun _ ↦ integral_nonneg fun _ ↦ by
      have : ∀ x : ℝ, 0 ≤ x ^ 4 := fun x ↦ by
        have hx : x ^ 4 = (x ^ 2) ^ 2 := by ring
        rw [hx]; exact sq_nonneg _
      exact this _)
    ((eventually_gt_atTop 0).mono fun n hn ↦ ?_)
  have hε16_nn : 0 ≤ (⨆ (i : Fin n) (r : {r : Fin n // r ≠ i}),
      ∫ ω, |ampZIter f (W n ω) l r.1 - cxIter f (W n ω) l {i} r.1| ^ (16 : ℝ) ∂(P n)) :=
    iSup_nonneg_of_finite fun _ ↦ iSup_nonneg_of_finite fun _ ↦
      integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  exact Real.iSup_le (fun i ↦ (hbd hn i).2)
    (add_nonneg (mul_nonneg hCA.le (sq_nonneg _))
      (mul_nonneg hCB.le (Real.rpow_nonneg hε16_nn _)))

/-- Integrability of $\|(W \odot W - t S) q(z^{l_1}) \odot p(z^{l_2})\|_n^2$ for every $n > 0$. -/
theorem integrable_hadamardSq_sub_mul_sq
    {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {K : ℕ → ℝ} {Cs Ccard t : ℝ}
    (hC : SatisfiesAssCard S K Cs Ccard) (ht : 0 ≤ t)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {W : ∀ n, Ω n → Matrix (Fin n) (Fin n) ℝ}
    (hW : IsSKMatrixSeq t S P W) (f q p : Polynomial ℝ) (l₁ l₂ : ℕ)
    {n : ℕ} (hn : 0 < n) :
    Integrable (fun ω ↦ normN (fun i : Fin n ↦
      ((hadamardSq (W n ω) - t • S n) *ᵥ fun r ↦ q.eval (ampZIter f (W n ω) l₁ r)) i *
        p.eval (ampZIter f (W n ω) l₂ i)) ^ 2) (P n) := by
  have hW' := (isSKMatrixSeq_def t S P W).mp hW
  have hWn := hW' n hn
  have : IsProbabilityMeasure (P n) := hWn.isProbabilityMeasure
  obtain ⟨_, _, _, _, hH4⟩ := integrable_hadamardSq_sub_mulVec_pow_four_aux hC ht hW f q l₁
  obtain ⟨_, _, hP4⟩ := integrable_poly_ampZIter_even_pow hC ht hW f p l₂ 2
  have hcoord : ∀ i : Fin n, Integrable (fun ω ↦
      (((hadamardSq (W n ω) - t • S n) *ᵥ fun r ↦ q.eval (ampZIter f (W n ω) l₁ r)) i *
        p.eval (ampZIter f (W n ω) l₂ i)) ^ 2) (P n) := fun i ↦ by
    let rowH : Matrix (Fin n) (Fin n) ℝ → ℝ := fun M ↦
      ∑ r : Fin n, ((M i r) ^ 2 - t * S n i r) * q.eval (ampZIter f M l₁ r)
    have hrowH_eq : ∀ M,
        ((hadamardSq M - t • S n) *ᵥ fun r ↦ q.eval (ampZIter f M l₁ r)) i = rowH M :=
      fun M ↦ by simp [rowH, Matrix.mulVec, dotProduct, hadamardSq_apply]
    have hrowH_m : Measurable fun M ↦ rowH M ^ 2 :=
      (measurable_finset_sum_fun Finset.univ fun r _ ↦
        (((measurable_matrix_apply_ho2 i r).pow_const 2).sub measurable_const).mul
          (q.continuous.measurable.comp (measurable_ampZIter f l₁ r))).pow_const 2
    have h1_m : AEStronglyMeasurable (fun ω ↦
        ((hadamardSq (W n ω) - t • S n) *ᵥ fun r ↦ q.eval (ampZIter f (W n ω) l₁ r)) i ^ 2)
        (P n) := by
      simp only [hrowH_eq]
      exact (hrowH_m.comp_aemeasurable hWn.aemeasurable).aestronglyMeasurable
    have h2_m : AEStronglyMeasurable (fun ω ↦ p.eval (ampZIter f (W n ω) l₂ i) ^ 2) (P n) :=
      (((p.continuous.measurable.comp (measurable_ampZIter f l₂ i)).pow_const
        2).comp_aemeasurable hWn.aemeasurable).aestronglyMeasurable
    have h1_int : Integrable (fun ω ↦
        (((hadamardSq (W n ω) - t • S n) *ᵥ
          fun r ↦ q.eval (ampZIter f (W n ω) l₁ r)) i ^ 2) ^ 2) (P n) := by
      simpa only [← pow_mul] using (hH4 hn i).1
    have h2_int : Integrable (fun ω ↦ (p.eval (ampZIter f (W n ω) l₂ i) ^ 2) ^ 2) (P n) := by
      simpa only [← pow_mul] using (hP4 n hn i).1
    obtain ⟨hprod, _⟩ := integrable_and_abs_integral_mul_le h1_m h2_m h1_int h2_int
    exact hprod.congr (Filter.Eventually.of_forall fun ω ↦ by ring)
  obtain ⟨hsum_int, _⟩ := integrable_sum_and_integral (Finset.univ : Finset (Fin n))
    (f := fun i ω ↦
      (((hadamardSq (W n ω) - t • S n) *ᵥ fun r ↦ q.eval (ampZIter f (W n ω) l₁ r)) i *
        p.eval (ampZIter f (W n ω) l₂ i)) ^ 2) fun i _ ↦ hcoord i
  have heq : (fun ω ↦ normN (fun i : Fin n ↦
        ((hadamardSq (W n ω) - t • S n) *ᵥ fun r ↦ q.eval (ampZIter f (W n ω) l₁ r)) i *
          p.eval (ampZIter f (W n ω) l₂ i)) ^ 2) =
      fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
        (((hadamardSq (W n ω) - t • S n) *ᵥ fun r ↦ q.eval (ampZIter f (W n ω) l₁ r)) i *
          p.eval (ampZIter f (W n ω) l₂ i)) ^ 2 := by
    ext ω; rw [normN_sq hn, div_eq_inv_mul]
  rw [heq]
  exact hsum_int.const_mul _

/-- Onsager Hadamard-residual $L^2$ convergence:
$\mathbb{E}\|\mathrm{diag}((W \odot W - t S) q(z^{l_1})) p(z^{l_2})\|_n^2 \to 0$. -/
theorem tendsto_hadamardSq_sub_mul_sq
    {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {K : ℕ → ℝ} {Cs Ccard t : ℝ}
    (hC : SatisfiesAssCard S K Cs Ccard) (ht : 0 ≤ t)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {W : ∀ n, Ω n → Matrix (Fin n) (Fin n) ℝ}
    (hW : IsSKMatrixSeq t S P W) (f q p : Polynomial ℝ) (l₁ l₂ : ℕ) :
    Tendsto (fun n ↦ ∫ ω, normN (fun i : Fin n ↦
      ((hadamardSq (W n ω) - t • S n) *ᵥ fun r ↦ q.eval (ampZIter f (W n ω) l₁ r)) i *
        p.eval (ampZIter f (W n ω) l₂ i)) ^ 2 ∂(P n)) atTop (𝓝 0) := by
  have hW' := (isSKMatrixSeq_def t S P W).mp hW
  obtain ⟨_, _, _, _, hH4⟩ := integrable_hadamardSq_sub_mulVec_pow_four_aux hC ht hW f q l₁
  obtain ⟨Mp, _, hP4⟩ := integrable_poly_ampZIter_even_pow hC ht hW f p l₂ 2
  have hsup4 := tendsto_sup_hadamardSq_sub_pow_four hC ht hW f q l₁
  have hlim_rhs : Tendsto (fun n ↦ Real.sqrt Mp * Real.sqrt (⨆ i : Fin n,
      ∫ ω, ((hadamardSq (W n ω) - t • S n) *ᵥ
        fun r ↦ q.eval (ampZIter f (W n ω) l₁ r)) i ^ 4 ∂(P n))) atTop (𝓝 0) := by
    have hsqrt0 : Tendsto Real.sqrt (𝓝 0) (𝓝 0) := by
      simpa only [Real.sqrt_zero] using Real.continuous_sqrt.tendsto 0
    simpa only [Function.comp_def, mul_zero] using (hsqrt0.comp hsup4).const_mul (Real.sqrt Mp)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs
    (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    ((eventually_gt_atTop 0).mono fun n hn ↦ ?_)
  have hWn := hW' n hn
  have : IsProbabilityMeasure (P n) := hWn.isProbabilityMeasure
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hcoord : ∀ i : Fin n, Integrable (fun ω ↦
      (((hadamardSq (W n ω) - t • S n) *ᵥ fun r ↦ q.eval (ampZIter f (W n ω) l₁ r)) i *
        p.eval (ampZIter f (W n ω) l₂ i)) ^ 2) (P n) ∧
      ∫ ω, (((hadamardSq (W n ω) - t • S n) *ᵥ
        fun r ↦ q.eval (ampZIter f (W n ω) l₁ r)) i *
          p.eval (ampZIter f (W n ω) l₂ i)) ^ 2 ∂(P n) ≤
        Real.sqrt Mp * Real.sqrt (⨆ j : Fin n,
          ∫ ω, ((hadamardSq (W n ω) - t • S n) *ᵥ
            fun r ↦ q.eval (ampZIter f (W n ω) l₁ r)) j ^ 4 ∂(P n)) := fun i ↦ by
    let rowH : Matrix (Fin n) (Fin n) ℝ → ℝ := fun M ↦
      ∑ r : Fin n, ((M i r) ^ 2 - t * S n i r) * q.eval (ampZIter f M l₁ r)
    have hrowH_eq : ∀ M,
        ((hadamardSq M - t • S n) *ᵥ fun r ↦ q.eval (ampZIter f M l₁ r)) i = rowH M :=
      fun M ↦ by simp [rowH, Matrix.mulVec, dotProduct, hadamardSq_apply]
    have hrowH_m : Measurable fun M ↦ rowH M ^ 2 :=
      (measurable_finset_sum_fun Finset.univ fun r _ ↦
        (((measurable_matrix_apply_ho2 i r).pow_const 2).sub measurable_const).mul
          (q.continuous.measurable.comp (measurable_ampZIter f l₁ r))).pow_const 2
    have h1_m : AEStronglyMeasurable (fun ω ↦
        ((hadamardSq (W n ω) - t • S n) *ᵥ fun r ↦ q.eval (ampZIter f (W n ω) l₁ r)) i ^ 2)
        (P n) := by
      simp only [hrowH_eq]
      exact (hrowH_m.comp_aemeasurable hWn.aemeasurable).aestronglyMeasurable
    have h2_m : AEStronglyMeasurable (fun ω ↦ p.eval (ampZIter f (W n ω) l₂ i) ^ 2) (P n) :=
      (((p.continuous.measurable.comp (measurable_ampZIter f l₂ i)).pow_const
        2).comp_aemeasurable hWn.aemeasurable).aestronglyMeasurable
    have h1_int : Integrable (fun ω ↦
        (((hadamardSq (W n ω) - t • S n) *ᵥ
          fun r ↦ q.eval (ampZIter f (W n ω) l₁ r)) i ^ 2) ^ 2) (P n) := by
      simpa only [← pow_mul] using (hH4 hn i).1
    have h2_int : Integrable (fun ω ↦ (p.eval (ampZIter f (W n ω) l₂ i) ^ 2) ^ 2) (P n) := by
      simpa only [← pow_mul] using (hP4 n hn i).1
    obtain ⟨hprod, hcs⟩ := integrable_and_abs_integral_mul_le h1_m h2_m h1_int h2_int
    have heq_sq : (fun ω ↦
        (((hadamardSq (W n ω) - t • S n) *ᵥ fun r ↦ q.eval (ampZIter f (W n ω) l₁ r)) i *
          p.eval (ampZIter f (W n ω) l₂ i)) ^ 2) =
        fun ω ↦ ((hadamardSq (W n ω) - t • S n) *ᵥ
          fun r ↦ q.eval (ampZIter f (W n ω) l₁ r)) i ^ 2 *
          p.eval (ampZIter f (W n ω) l₂ i) ^ 2 := funext fun ω ↦ by ring
    refine ⟨hprod.congr (Filter.Eventually.of_forall fun ω ↦ congrFun heq_sq.symm ω), ?_⟩
    rw [heq_sq]
    have h1_eq : (fun ω ↦ (((hadamardSq (W n ω) - t • S n) *ᵥ
        fun r ↦ q.eval (ampZIter f (W n ω) l₁ r)) i ^ 2) ^ 2) =
        fun ω ↦ ((hadamardSq (W n ω) - t • S n) *ᵥ
          fun r ↦ q.eval (ampZIter f (W n ω) l₁ r)) i ^ 4 := funext fun ω ↦ by ring
    have h2_eq : (fun ω ↦ (p.eval (ampZIter f (W n ω) l₂ i) ^ 2) ^ 2) =
        fun ω ↦ p.eval (ampZIter f (W n ω) l₂ i) ^ (2 * 2) := funext fun ω ↦ by ring
    have h1_le : ∫ ω, (((hadamardSq (W n ω) - t • S n) *ᵥ
        fun r ↦ q.eval (ampZIter f (W n ω) l₁ r)) i ^ 2) ^ 2 ∂(P n) ≤
        ⨆ j : Fin n, ∫ ω, ((hadamardSq (W n ω) - t • S n) *ᵥ
          fun r ↦ q.eval (ampZIter f (W n ω) l₁ r)) j ^ 4 ∂(P n) := by
      rw [h1_eq]
      exact le_ciSup (f := fun j : Fin n ↦ ∫ ω, ((hadamardSq (W n ω) - t • S n) *ᵥ
        fun r ↦ q.eval (ampZIter f (W n ω) l₁ r)) j ^ 4 ∂(P n)) (Set.toFinite _).bddAbove i
    have h2_le : ∫ ω, (p.eval (ampZIter f (W n ω) l₂ i) ^ 2) ^ 2 ∂(P n) ≤ Mp := by
      rw [h2_eq]; exact (hP4 n hn i).2
    calc ∫ ω, ((hadamardSq (W n ω) - t • S n) *ᵥ
            fun r ↦ q.eval (ampZIter f (W n ω) l₁ r)) i ^ 2 *
            p.eval (ampZIter f (W n ω) l₂ i) ^ 2 ∂(P n)
        ≤ |∫ ω, ((hadamardSq (W n ω) - t • S n) *ᵥ
            fun r ↦ q.eval (ampZIter f (W n ω) l₁ r)) i ^ 2 *
            p.eval (ampZIter f (W n ω) l₂ i) ^ 2 ∂(P n)| := le_abs_self _
      _ ≤ Real.sqrt (∫ ω, (((hadamardSq (W n ω) - t • S n) *ᵥ
              fun r ↦ q.eval (ampZIter f (W n ω) l₁ r)) i ^ 2) ^ 2 ∂(P n)) *
            Real.sqrt (∫ ω, (p.eval (ampZIter f (W n ω) l₂ i) ^ 2) ^ 2 ∂(P n)) := hcs
      _ ≤ Real.sqrt (⨆ j : Fin n, ∫ ω, ((hadamardSq (W n ω) - t • S n) *ᵥ
              fun r ↦ q.eval (ampZIter f (W n ω) l₁ r)) j ^ 4 ∂(P n)) *
            Real.sqrt Mp :=
          mul_le_mul (Real.sqrt_le_sqrt h1_le) (Real.sqrt_le_sqrt h2_le)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = Real.sqrt Mp * Real.sqrt (⨆ j : Fin n, ∫ ω, ((hadamardSq (W n ω) - t • S n) *ᵥ
              fun r ↦ q.eval (ampZIter f (W n ω) l₁ r)) j ^ 4 ∂(P n)) := by ring
  obtain ⟨_, hsum_eq⟩ := integrable_sum_and_integral (Finset.univ : Finset (Fin n))
    (f := fun i ω ↦
      (((hadamardSq (W n ω) - t • S n) *ᵥ fun r ↦ q.eval (ampZIter f (W n ω) l₁ r)) i *
        p.eval (ampZIter f (W n ω) l₂ i)) ^ 2) fun i _ ↦ (hcoord i).1
  have heq_norm : (fun ω ↦ normN (fun i : Fin n ↦
        ((hadamardSq (W n ω) - t • S n) *ᵥ fun r ↦ q.eval (ampZIter f (W n ω) l₁ r)) i *
          p.eval (ampZIter f (W n ω) l₂ i)) ^ 2) =
      fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
        (((hadamardSq (W n ω) - t • S n) *ᵥ fun r ↦ q.eval (ampZIter f (W n ω) l₁ r)) i *
          p.eval (ampZIter f (W n ω) l₂ i)) ^ 2 := by
    ext ω; rw [normN_sq hn, div_eq_inv_mul]
  rw [heq_norm, integral_const_mul, hsum_eq]
  calc (n : ℝ)⁻¹ * ∑ i : Fin n,
          ∫ ω, (((hadamardSq (W n ω) - t • S n) *ᵥ
            fun r ↦ q.eval (ampZIter f (W n ω) l₁ r)) i *
              p.eval (ampZIter f (W n ω) l₂ i)) ^ 2 ∂(P n)
      ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, (Real.sqrt Mp * Real.sqrt (⨆ j : Fin n,
          ∫ ω, ((hadamardSq (W n ω) - t • S n) *ᵥ
            fun r ↦ q.eval (ampZIter f (W n ω) l₁ r)) j ^ 4 ∂(P n))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ (hcoord i).2)
          (inv_nonneg.mpr hn_pos.le)
    _ = (n : ℝ)⁻¹ * ((n : ℝ) * (Real.sqrt Mp * Real.sqrt (⨆ j : Fin n,
          ∫ ω, ((hadamardSq (W n ω) - t • S n) *ᵥ
            fun r ↦ q.eval (ampZIter f (W n ω) l₁ r)) j ^ 4 ∂(P n)))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = Real.sqrt Mp * Real.sqrt (⨆ j : Fin n,
          ∫ ω, ((hadamardSq (W n ω) - t • S n) *ᵥ
            fun r ↦ q.eval (ampZIter f (W n ω) l₁ r)) j ^ 4 ∂(P n)) := by
        field_simp [hn_pos.ne']

end Papers.arxiv_2604_25535
