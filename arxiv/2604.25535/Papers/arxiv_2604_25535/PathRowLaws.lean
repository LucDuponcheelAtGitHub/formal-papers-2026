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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2604_25535.PolyApprox

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Conditional Row-Sum Laws and Moment Bounds for Path Iterates

Conditional variance carrier `cxCondVar`, elementary analytic and $L^2$-to-$L^b$ moment-upgrade
lemmas, conditional 1D and 2D Gaussian row-sum laws for `IsSKMatrix`, uniform $L^b$ moment
bounds (Equation (19)), and uniform bounds on polynomial state-evolution variances `cqIter`
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2604_25535.cxCondVar`: conditional variance
  $t \sum_{r \notin B \cup \{i\}} s_{ir} f(\check{x}^l_{(B \cup \{i\}), r})^2$ of
  $\check{x}^{l+1}_{(B), i}$ given interaction entries not incident to $i$.
- `Papers.arxiv_2604_25535.integrable_and_abs_integral_mul_le`,
  `eventually_forall_integral_abs_rpow_lt_of_sq`, `tendsto_iSup_integral_abs_rpow_of_sq`:
  Cauchy--Schwarz and uniform $L^2$-to-$L^b$ upgrade lemmas.
- `Papers.arxiv_2604_25535.integrable_and_integral_skMatrix_row_sum`,
  `integral_skMatrix_row_sum_sq`, `integral_skMatrix_mul_pl_cxIter_succ`,
  `integral_skMatrix_two_cxIter_succ_mul`: conditional 1D and 2D Gaussian row-sum laws.
- `Papers.arxiv_2604_25535.exists_integral_cxIter_even_pow_le`,
  `exists_integral_pl_cxIter_le`, `exists_integral_cxCondVar_pow_le`,
  `exists_integral_abs_cxIter_rpow_le`, `prop_AMP1_moment`, `exists_cqIter_le`: uniform $L^b$
  moment bounds (Equation (19)) and uniform polynomial state-evolution bounds.

## Source correspondence

- Walid Hachem, *The SK model with a sparse variance profile: free energy and AMP-based
  magnetization estimation at high temperature*, `arXiv:2604.25535v2`, Section 2.3,
  Proposition 13 (`arxiv.tex`, lines 1323--1343).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2604_25535

open MeasureTheory ProbabilityTheory Filter Matrix
open scoped Topology ENNReal NNReal BigOperators

/-! ### Conditional variance carrier `cxCondVar` -/

/-- Conditional variance $t \sum_{r \notin B \cup \{i\}} s_{ir}
f(\check{x}^l_{(B \cup \{i\}), r})^2$ of $\check{x}^{l+1}_{(B), i}$ given the interaction entries
not incident to $i$. -/
noncomputable def cxCondVar {n : ℕ} (t : ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (f : Polynomial ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (l : ℕ) (B : Finset (Fin n)) (i : Fin n) : ℝ :=
  t * ∑ r ∈ Finset.univ.filter (· ∉ insert i B),
    S i r * (f.eval (cxIter f W l (insert i B) r)) ^ 2

theorem cxCondVar_def {n : ℕ} (t : ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (f : Polynomial ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (l : ℕ) (B : Finset (Fin n)) (i : Fin n) :
    cxCondVar t S f W l B i =
      t * ∑ r ∈ Finset.univ.filter (· ∉ insert i B),
        S i r * (f.eval (cxIter f W l (insert i B) r)) ^ 2 := by rfl

theorem cxCondVar_nonneg {n : ℕ} {t : ℝ} {S : Matrix (Fin n) (Fin n) ℝ}
    (ht : 0 ≤ t) (hS : ∀ i j : Fin n, 0 ≤ S i j)
    (f : Polynomial ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (l : ℕ) (B : Finset (Fin n)) (i : Fin n) :
    0 ≤ cxCondVar t S f W l B i :=
  mul_nonneg ht (Finset.sum_nonneg fun r _ ↦ mul_nonneg (hS i r) (sq_nonneg _))

/-! ### Elementary analytic, Cauchy--Schwarz, and moment-upgrade lemmas -/

theorem iSup_nonneg_of_finite {ι : Type*} [Finite ι] {f : ι → ℝ} (hf : ∀ i : ι, 0 ≤ f i) :
    0 ≤ ⨆ i : ι, f i := by
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i₀⟩⟩
  · simp
  · exact (hf i₀).trans (le_ciSup (Set.toFinite _).bddAbove i₀)

theorem weighted_sum_pow_succ_le {α : Type*} (R : Finset α) {w u : α → ℝ}
    (hw : ∀ r ∈ R, 0 ≤ w r) (hu : ∀ r ∈ R, 0 ≤ u r) (m : ℕ) :
    (∑ r ∈ R, w r * u r) ^ (m + 1) ≤ (∑ r ∈ R, w r) ^ m * ∑ r ∈ R, w r * u r ^ (m + 1) := by
  have hsymm : ∀ a b : α → ℝ, 2 * ((∑ r ∈ R, w r * a r) * ∑ s ∈ R, w s * b s) =
      ∑ r ∈ R, ∑ s ∈ R, w r * w s * (a r * b s + a s * b r) := fun a b ↦ by
    have h1 : (∑ r ∈ R, w r * a r) * ∑ s ∈ R, w s * b s =
        ∑ r ∈ R, ∑ s ∈ R, w r * w s * (a r * b s) := by
      rw [Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have h2 : (∑ r ∈ R, w r * a r) * ∑ s ∈ R, w s * b s =
        ∑ r ∈ R, ∑ s ∈ R, w r * w s * (a s * b r) := by
      rw [h1, Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hadd : ∑ r ∈ R, ∑ s ∈ R, w r * w s * (a r * b s + a s * b r) =
        (∑ r ∈ R, ∑ s ∈ R, w r * w s * (a r * b s)) +
          ∑ r ∈ R, ∑ s ∈ R, w r * w s * (a s * b r) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    linarith
  induction m with
  | zero => simp
  | succ m ih =>
      have hW0 : 0 ≤ ∑ r ∈ R, w r := Finset.sum_nonneg hw
      have hU0 : 0 ≤ ∑ r ∈ R, w r * u r :=
        Finset.sum_nonneg fun r hr ↦ mul_nonneg (hw r hr) (hu r hr)
      have hpair : (∑ r ∈ R, w r * u r) * ∑ s ∈ R, w s * u s ^ (m + 1) ≤
          (∑ r ∈ R, w r) * ∑ s ∈ R, w s * u s ^ (m + 2) := by
        have hle2 : 2 * ((∑ r ∈ R, w r * u r) * ∑ s ∈ R, w s * u s ^ (m + 1)) ≤
            2 * ((∑ r ∈ R, w r * 1) * ∑ s ∈ R, w s * u s ^ (m + 2)) := by
          rw [hsymm u (fun s ↦ u s ^ (m + 1)), hsymm (fun _ ↦ 1) (fun s ↦ u s ^ (m + 2))]
          refine Finset.sum_le_sum fun r hr ↦ Finset.sum_le_sum fun s hs ↦
            mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hw r hr) (hw s hs))
          have hnn : 0 ≤ (u r - u s) * (u r ^ (m + 1) - u s ^ (m + 1)) := by
            rcases le_total (u r) (u s) with hle | hle
            · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle)
                (sub_nonpos.mpr (pow_le_pow_left₀ (hu r hr) hle (m + 1)))
            · exact mul_nonneg (sub_nonneg.mpr hle)
                (sub_nonneg.mpr (pow_le_pow_left₀ (hu s hs) hle (m + 1)))
          simp only [pow_succ'] at hnn ⊢; linarith
        simp only [mul_one] at hle2; linarith
      calc (∑ r ∈ R, w r * u r) ^ (m + 2)
          = (∑ r ∈ R, w r * u r) * (∑ r ∈ R, w r * u r) ^ (m + 1) := pow_succ' _ (m + 1)
        _ ≤ (∑ r ∈ R, w r * u r) * ((∑ r ∈ R, w r) ^ m * ∑ s ∈ R, w s * u s ^ (m + 1)) :=
            mul_le_mul_of_nonneg_left ih hU0
        _ = (∑ r ∈ R, w r) ^ m * ((∑ r ∈ R, w r * u r) * ∑ s ∈ R, w s * u s ^ (m + 1)) := by ring
        _ ≤ (∑ r ∈ R, w r) ^ m * ((∑ r ∈ R, w r) * ∑ s ∈ R, w s * u s ^ (m + 2)) :=
            mul_le_mul_of_nonneg_left hpair (pow_nonneg hW0 m)
        _ = (∑ r ∈ R, w r) ^ (m + 1) * ∑ s ∈ R, w s * u s ^ (m + 2) := by rw [pow_succ']; ring

theorem sq_sqrt_sub_sqrt_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (Real.sqrt u - Real.sqrt v) ^ 2 ≤ |u - v| := by
  wlog hle : v ≤ u generalizing u v
  · rw [show (Real.sqrt u - Real.sqrt v) ^ 2 = (Real.sqrt v - Real.sqrt u) ^ 2 by ring,
      abs_sub_comm]; exact this hv hu (le_of_not_ge hle)
  rw [abs_of_nonneg (sub_nonneg.mpr hle)]
  nlinarith [Real.sq_sqrt hu, Real.sq_sqrt hv, Real.sqrt_nonneg v,
    mul_nonneg (Real.sqrt_nonneg v) (sub_nonneg.mpr (Real.sqrt_le_sqrt hle))]

theorem integrable_and_abs_integral_mul_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf_m : AEStronglyMeasurable f μ) (hg_m : AEStronglyMeasurable g μ)
    (hf2 : Integrable (fun ω ↦ f ω ^ 2) μ) (hg2 : Integrable (fun ω ↦ g ω ^ 2) μ) :
    Integrable (fun ω ↦ f ω * g ω) μ ∧
      |∫ ω, f ω * g ω ∂μ| ≤ Real.sqrt (∫ ω, f ω ^ 2 ∂μ) * Real.sqrt (∫ ω, g ω ^ 2 ∂μ) := by
  have hfg : Integrable (fun ω ↦ f ω * g ω) μ :=
    (hf2.add hg2).mono' (hf_m.mul hg_m) (Filter.Eventually.of_forall fun ω ↦ by
      simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul]
      nlinarith [sq_nonneg (|f ω| - |g ω|), sq_abs (f ω), sq_abs (g ω)])
  refine ⟨hfg, ?_⟩
  set A := ∫ ω, f ω ^ 2 ∂μ; set B := ∫ ω, f ω * g ω ∂μ; set C := ∫ ω, g ω ^ 2 ∂μ
  have hA0 : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hC0 : 0 ≤ C := integral_nonneg fun _ ↦ sq_nonneg _
  suffices hsq : B ^ 2 ≤ A * C by
    rw [← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_iff.mpr ⟨mul_nonneg (Real.sqrt_nonneg A) (Real.sqrt_nonneg C), ?_⟩
    rwa [mul_pow, Real.sq_sqrt hA0, Real.sq_sqrt hC0]
  have hquad : ∀ s : ℝ, 0 ≤ A - 2 * s * B + s ^ 2 * C := fun s ↦ by
    have h0 : 0 ≤ ∫ ω, (f ω - s * g ω) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have hint1 : Integrable (fun ω ↦ f ω ^ 2 - 2 * s * (f ω * g ω)) μ :=
      hf2.sub (hfg.const_mul (2 * s))
    have hint2 : Integrable (fun ω ↦ s ^ 2 * g ω ^ 2) μ := hg2.const_mul (s ^ 2)
    have hexp : (fun ω ↦ (f ω - s * g ω) ^ 2) =
        fun ω ↦ (f ω ^ 2 - 2 * s * (f ω * g ω)) + s ^ 2 * g ω ^ 2 := by ext ω; ring
    rw [hexp, integral_add hint1 hint2,
      integral_sub (f := fun ω ↦ f ω ^ 2) (g := fun ω ↦ 2 * s * (f ω * g ω)) hf2
        (hfg.const_mul (2 * s)),
      integral_const_mul, integral_const_mul] at h0
    exact h0
  rcases eq_or_lt_of_le hC0 with hC_eq | hC_pos
  · by_contra hlt; push Not at hlt; rw [← hC_eq, mul_zero] at hlt
    have hBne : B ≠ 0 := fun h0 ↦ by simp [h0] at hlt
    have hq := hquad ((A + 1) / (2 * B))
    rw [← hC_eq, mul_zero, add_zero, show 2 * ((A + 1) / (2 * B)) * B = A + 1 by
      field_simp [hBne]] at hq; linarith
  · have hq := hquad (B / C)
    rw [show A - 2 * (B / C) * B + (B / C) ^ 2 * C = A - B ^ 2 / C by
      field_simp [hC_pos.ne']; ring] at hq
    exact (div_le_iff₀ hC_pos).mp (by linarith)

theorem rpow_le_one_add_pow {x b : ℝ} (hx : 0 ≤ x) (hb : 0 ≤ b) {m : ℕ} (hbm : b ≤ (m : ℝ)) :
    x ^ b ≤ 1 + x ^ m := by
  rcases le_or_gt x 1 with hx1 | hx1
  · linarith [Real.rpow_le_one hx hx1 hb, pow_nonneg hx m]
  · linarith [Real.rpow_natCast x m ▸ Real.rpow_le_rpow_of_exponent_le hx1.le hbm]

theorem abs_rpow_le_delta_add_sq {z r δ : ℝ} (hr0 : 0 < r) (hr2 : r ≤ 2) (hδ : 0 < δ) :
    |z| ^ r ≤ δ ^ r + δ ^ (r - 2) * z ^ 2 := by
  rcases le_or_gt |z| δ with hle | hle
  · linarith [Real.rpow_le_rpow (abs_nonneg z) hle hr0.le,
      mul_nonneg (Real.rpow_nonneg hδ.le (r - 2)) (sq_nonneg z)]
  · have hz_pos : 0 < |z| := hδ.trans hle
    have h1 : |z| ^ (r - 2) ≤ δ ^ (r - 2) := by
      rw [show r - 2 = -(2 - r) by ring, Real.rpow_neg hz_pos.le, Real.rpow_neg hδ.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hδ _) (Real.rpow_le_rpow hδ.le hle.le (by linarith))
    have h2 : |z| ^ r = |z| ^ (r - 2) * z ^ 2 := by
      rw [← sq_abs z, ← Real.rpow_natCast |z| 2, ← Real.rpow_add hz_pos]; congr 1; norm_num
    linarith [h2 ▸ mul_le_mul_of_nonneg_right h1 (sq_nonneg z), Real.rpow_pos_of_pos hδ r]

theorem add_three_pow_le {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (m : ℕ) :
    (x + y + z) ^ m ≤ 3 ^ m * (x ^ m + y ^ m + z ^ m) := by
  have h1 : x + y + z ≤ 3 * max x (max y z) := by
    linarith [le_max_left x (max y z), (le_max_left y z).trans (le_max_right x (max y z)),
      (le_max_right y z).trans (le_max_right x (max y z))]
  refine (pow_le_pow_left₀ (by positivity) h1 m).trans ?_
  rw [mul_pow]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases le_total x (max y z) with hxy | hyx
  · rw [max_eq_right hxy]
    rcases le_total y z with hyz | hzy
    · rw [max_eq_right hyz]; linarith [pow_nonneg hx m, pow_nonneg hy m]
    · rw [max_eq_left hzy]; linarith [pow_nonneg hx m, pow_nonneg hz m]
  · rw [max_eq_left hyx]; linarith [pow_nonneg hy m, pow_nonneg hz m]

theorem eventually_forall_integral_abs_rpow_lt_of_sq
    {Ω ι : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {Z : ∀ n, ι n → Ω n → ℝ}
    (hprob : ∀ᶠ n in atTop, IsProbabilityMeasure (P n))
    (hmeas : ∀ᶠ n in atTop, ∀ α : ι n, AEStronglyMeasurable (Z n α) (P n))
    (hmom : ∀ m : ℕ, ∃ M ≥ 0, ∀ᶠ n in atTop, ∀ α : ι n,
      Integrable (fun ω ↦ (Z n α ω) ^ (2 * m)) (P n) ∧
        ∫ ω, (Z n α ω) ^ (2 * m) ∂(P n) ≤ M)
    (hsq : ∀ η > 0, ∀ᶠ n in atTop, ∀ α : ι n, ∫ ω, (Z n α ω) ^ 2 ∂(P n) < η)
    {b : ℝ} (hb : 0 < b) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ α : ι n, ∫ ω, |Z n α ω| ^ b ∂(P n) < ε := by
  let r : ℝ := min 1 (b / 2)
  have hr_pos : 0 < r := lt_min zero_lt_one (by positivity)
  have hr_le_two : 2 * r ≤ 2 := by linarith [min_le_left 1 (b / 2)]
  have hbr_pos : 0 < 2 * (b - r) := by linarith [min_le_right 1 (b / 2)]
  let m : ℕ := Nat.ceil (b - r) + 1
  have hm_ge : 2 * (b - r) ≤ (2 * m : ℕ) := by
    dsimp only [m]; push_cast; linarith [Nat.le_ceil (b - r)]
  obtain ⟨M, _, hM_ev⟩ := hmom m; obtain ⟨_, _, h1_ev⟩ := hmom 1
  have hcont_rpow : ∀ {c : ℝ}, 0 ≤ c → Continuous (fun x : ℝ ↦ |x| ^ c) :=
    fun hc ↦ continuous_abs.rpow_const fun _ ↦ Or.inr hc
  have hrpow_sq : ∀ (c z : ℝ), (|z| ^ c) ^ 2 = |z| ^ (2 * c) := fun c z ↦ by
    rw [← Real.rpow_natCast (|z| ^ c) 2, ← Real.rpow_mul (abs_nonneg z)]; ring_nf
  intro ε hε
  let η : ℝ := (ε / (Real.sqrt (1 + M) + 1)) ^ 2 / 3
  have hη_pos : 0 < η := by positivity
  let δ : ℝ := η ^ ((2 * r)⁻¹)
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hη_pos _
  have hδ_pow : δ ^ (2 * r) = η := by
    dsimp [δ]; rw [← Real.rpow_mul hη_pos.le, inv_mul_cancel₀ (by positivity), Real.rpow_one]
  have hcoef_pos : 0 < δ ^ (2 * r - 2) := Real.rpow_pos_of_pos hδ_pos _
  have hBnd_lt : Real.sqrt (2 * η) * Real.sqrt (1 + M) < ε := by
    have hs : Real.sqrt (2 * η) ≤ ε / (Real.sqrt (1 + M) + 1) := by
      refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq (by positivity))
      dsimp [η]; linarith [sq_nonneg (ε / (Real.sqrt (1 + M) + 1))]
    calc Real.sqrt (2 * η) * Real.sqrt (1 + M)
        ≤ (ε / (Real.sqrt (1 + M) + 1)) * Real.sqrt (1 + M) :=
          mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _)
      _ < (ε / (Real.sqrt (1 + M) + 1)) * (Real.sqrt (1 + M) + 1) :=
          mul_lt_mul_of_pos_left (by linarith) (by positivity)
      _ = ε := div_mul_cancel₀ ε (by positivity)
  filter_upwards [hprob, hmeas, h1_ev, hM_ev,
    hsq (η / δ ^ (2 * r - 2)) (div_pos hη_pos hcoef_pos)]
    with n hn_prob hn_meas hn1 hnM hn_sq α
  have : IsProbabilityMeasure (P n) := hn_prob
  have hn_int2 : Integrable (fun ω ↦ (Z n α ω) ^ 2) (P n) := by simpa using (hn1 α).1
  obtain ⟨hn_intM, hM_le⟩ := hnM α
  have hdom_r : Integrable (fun ω ↦ δ ^ (2 * r) + δ ^ (2 * r - 2) * (Z n α ω) ^ 2) (P n) :=
    (integrable_const _).add (hn_int2.const_mul _)
  have hf_int : Integrable (fun ω ↦ (|Z n α ω| ^ r) ^ 2) (P n) := by
    simp_rw [hrpow_sq]
    exact hdom_r.mono' ((hcont_rpow (by positivity)).comp_aestronglyMeasurable (hn_meas α))
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        exact abs_rpow_le_delta_add_sq (by positivity) hr_le_two hδ_pos)
  have hpt_br : ∀ ω, (|Z n α ω| ^ (b - r)) ^ 2 ≤ 1 + (Z n α ω) ^ (2 * m) := fun ω ↦ by
    have hpow_eq : |Z n α ω| ^ (2 * m) = Z n α ω ^ (2 * m) := by
      rw [pow_mul, sq_abs, ← pow_mul]
    rw [hrpow_sq, ← hpow_eq]
    exact rpow_le_one_add_pow (abs_nonneg _) hbr_pos.le hm_ge
  have hg_int : Integrable (fun ω ↦ (|Z n α ω| ^ (b - r)) ^ 2) (P n) :=
    ((integrable_const 1).add hn_intM).mono'
      (by simp_rw [hrpow_sq]; exact (hcont_rpow hbr_pos.le).comp_aestronglyMeasurable (hn_meas α))
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt_br ω)
  obtain ⟨_, hcs⟩ := integrable_and_abs_integral_mul_le
    ((hcont_rpow hr_pos.le).comp_aestronglyMeasurable (hn_meas α))
    ((hcont_rpow (by linarith : 0 ≤ b - r)).comp_aestronglyMeasurable (hn_meas α)) hf_int hg_int
  have hprod_eq : (fun ω ↦ |Z n α ω| ^ b) = fun ω ↦ |Z n α ω| ^ r * |Z n α ω| ^ (b - r) := by
    ext ω; rcases eq_or_lt_of_le (abs_nonneg (Z n α ω)) with h0 | hpos
    · rw [← h0, Real.zero_rpow hb.ne', Real.zero_rpow hr_pos.ne', zero_mul]
    · rw [← Real.rpow_add hpos, add_sub_cancel]
  have hr_int_le : ∫ ω, (|Z n α ω| ^ r) ^ 2 ∂(P n) ≤ 2 * η := by
    calc ∫ ω, (|Z n α ω| ^ r) ^ 2 ∂(P n)
        ≤ ∫ ω, (δ ^ (2 * r) + δ ^ (2 * r - 2) * (Z n α ω) ^ 2) ∂(P n) :=
          integral_mono hf_int hdom_r fun ω ↦ by
            rw [hrpow_sq]; exact abs_rpow_le_delta_add_sq (by positivity) hr_le_two hδ_pos
      _ = η + δ ^ (2 * r - 2) * ∫ ω, (Z n α ω) ^ 2 ∂(P n) := by
          rw [integral_add (integrable_const _) (hn_int2.const_mul _), integral_const,
            probReal_univ, one_smul, integral_const_mul, hδ_pow]
      _ ≤ η + δ ^ (2 * r - 2) * (η / δ ^ (2 * r - 2)) :=
          by linarith [mul_le_mul_of_nonneg_left (hn_sq α).le hcoef_pos.le]
      _ = 2 * η := by field_simp [hcoef_pos.ne']; ring
  have hbr_int_le : ∫ ω, (|Z n α ω| ^ (b - r)) ^ 2 ∂(P n) ≤ 1 + M :=
    (integral_mono hg_int ((integrable_const 1).add hn_intM) hpt_br).trans (by
      change ∫ ω, (1 : ℝ) + Z n α ω ^ (2 * m) ∂(P n) ≤ 1 + M
      rw [integral_add (integrable_const 1) hn_intM, integral_const, probReal_univ, one_smul]
      linarith)
  rw [hprod_eq]
  exact ((le_abs_self _).trans (hcs.trans (mul_le_mul (Real.sqrt_le_sqrt hr_int_le)
    (Real.sqrt_le_sqrt hbr_int_le) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))).trans_lt hBnd_lt

theorem tendsto_iSup_integral_abs_rpow_of_sq
    {Ω ι : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, Finite (ι n)]
    {P : ∀ n, Measure (Ω n)} {Z : ∀ n, ι n → Ω n → ℝ}
    (hprob : ∀ᶠ n in atTop, IsProbabilityMeasure (P n))
    (hmeas : ∀ᶠ n in atTop, ∀ α : ι n, AEStronglyMeasurable (Z n α) (P n))
    (hmom : ∀ m : ℕ, ∃ M ≥ 0, ∀ᶠ n in atTop, ∀ α : ι n,
      Integrable (fun ω ↦ (Z n α ω) ^ (2 * m)) (P n) ∧ ∫ ω, (Z n α ω) ^ (2 * m) ∂(P n) ≤ M)
    (hsq : Tendsto (fun n ↦ ⨆ α : ι n, ∫ ω, (Z n α ω) ^ 2 ∂(P n)) atTop (𝓝 0))
    {b : ℝ} (hb : 0 < b) :
    Tendsto (fun n ↦ ⨆ α : ι n, ∫ ω, |Z n α ω| ^ b ∂(P n)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  have hev := eventually_forall_integral_abs_rpow_lt_of_sq hprob hmeas hmom
    (fun η hη ↦ by
      filter_upwards [hsq.eventually (Iio_mem_nhds hη)] with n hn α
      exact (le_ciSup (f := fun α' : ι n ↦ ∫ ω, (Z n α' ω) ^ 2 ∂(P n))
        (Set.toFinite _).bddAbove α).trans_lt hn) hb (ε / 2) (half_pos hε)
  filter_upwards [hev] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (iSup_nonneg_of_finite fun _ ↦
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
  exact (Real.iSup_le (fun α ↦ (hn α).le) (by positivity)).trans_lt (half_lt_self hε)

/-! ### Linear combinations of independent standard Gaussians and conditional row-sum laws -/

private lemma hasLaw_sum_mul_coord_pi_gaussianReal {ι α : Type*} [Fintype ι]
    (R : Finset α) {idx : α → ι} (hinj : Set.InjOn idx ↑R) (c : α → ℝ) :
    HasLaw (fun u : ι → ℝ ↦ ∑ r ∈ R, c r * u (idx r))
      (gaussianReal 0 (∑ r ∈ R, c r ^ 2).toNNReal) (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  classical
  let μ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  induction R using Finset.cons_induction with
  | empty =>
      simp only [Finset.sum_empty, Real.toNNReal_zero, gaussianReal_zero_var]
      exact { aemeasurable := aemeasurable_const
              map_eq := (Measure.map_const _ 0).trans (by simp) }
  | cons a s ha ih =>
      have hY_law := ih (hinj.mono (Finset.subset_cons ha))
      have hX_law : HasLaw (fun u : ι → ℝ ↦ c a * u (idx a))
          (gaussianReal 0 (c a ^ 2).toNNReal) μ := by
        refine { aemeasurable := ((measurable_const_mul (c a)).comp
                   (measurable_pi_apply (idx a))).aemeasurable, map_eq := ?_ }
        calc Measure.map (fun u : ι → ℝ ↦ c a * u (idx a)) μ
            = Measure.map (c a * ·) (Measure.map (fun u : ι → ℝ ↦ u (idx a)) μ) :=
              (Measure.map_map (measurable_const_mul (c a)) (measurable_pi_apply (idx a))).symm
          _ = gaussianReal 0 (c a ^ 2).toNNReal := by
              rw [(measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) (idx a)).map_eq,
                gaussianReal_map_const_mul (c a)]
              simp only [mul_zero, mul_one]; congr 1; apply Subtype.ext
              exact (Real.coe_toNNReal (c a ^ 2) (sq_nonneg _)).symm
      let S₁ : Finset ι := {idx a}; let S₂ : Finset ι := s.image idx
      have hdisj : Disjoint S₁ S₂ := by
        rw [Finset.disjoint_singleton_left, Finset.mem_image]; rintro ⟨r, hr, hreq⟩
        exact ha (hinj (Finset.mem_cons_of_mem hr) (Finset.mem_cons_self a s) hreq ▸ hr)
      have hind_fin := (iIndepFun_pi (μ := fun _ : ι ↦ gaussianReal 0 1) fun _ ↦
        aemeasurable_id).indepFun_finset S₁ S₂ hdisj (fun i ↦ measurable_pi_apply i)
      let φ₁ : (S₁ → ℝ) → ℝ := fun w ↦ c a * w ⟨idx a, Finset.mem_singleton_self _⟩
      let φ₂ : (S₂ → ℝ) → ℝ :=
        fun w ↦ ∑ r ∈ s.attach, c r.1 * w ⟨idx r.1, Finset.mem_image_of_mem idx r.2⟩
      have hφ₁_m : Measurable φ₁ :=
        measurable_const.mul (measurable_pi_apply (⟨idx a, Finset.mem_singleton_self _⟩ : S₁))
      have hφ₂_m : Measurable φ₂ := Finset.measurable_sum s.attach fun r _ ↦
        measurable_const.mul (measurable_pi_apply
          (⟨idx r.1, Finset.mem_image_of_mem idx r.2⟩ : S₂))
      have hcomp : IndepFun (fun u : ι → ℝ ↦ c a * u (idx a))
          (fun u : ι → ℝ ↦ ∑ r ∈ s, c r * u (idx r)) μ := by
        have h := hind_fin.comp hφ₁_m hφ₂_m
        rwa [show φ₁ ∘ (fun (u : ι → ℝ) (i : S₁) ↦ id (u i.1)) = fun u : ι → ℝ ↦ c a * u (idx a)
              from rfl,
          show φ₂ ∘ (fun (u : ι → ℝ) (i : S₂) ↦ id (u i.1)) =
              fun u : ι → ℝ ↦ ∑ r ∈ s, c r * u (idx r) from
            funext fun u ↦ s.sum_attach fun r ↦ c r * u (idx r)] at h
      have hadd := gaussianReal_add_gaussianReal_of_indepFun hcomp hX_law hY_law
      simp only [add_zero, Finset.sum_cons] at hadd ⊢
      rw [← Real.toNNReal_add (sq_nonneg (c a)) (Finset.sum_nonneg fun r _ ↦ sq_nonneg (c r))]
        at hadd
      exact { aemeasurable := hX_law.aemeasurable.add hY_law.aemeasurable, map_eq := hadd }

/-! ### Measurability and off-cavity locality of path-of-indices iterates -/

theorem measurable_finset_sum_fun {X α : Type*} [MeasurableSpace X]
    (s : Finset α) {f : α → X → ℝ} (hf : ∀ r ∈ s, Measurable (f r)) :
    Measurable (fun x ↦ ∑ r ∈ s, f r x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun r hr ↦ hf r (Finset.mem_insert_of_mem hr))

theorem integrable_sum_and_integral {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset α) {f : α → Ω → ℝ} (hf : ∀ r ∈ s, Integrable (f r) μ) :
    Integrable (fun ω ↦ ∑ r ∈ s, f r ω) μ ∧
      ∫ ω, (∑ r ∈ s, f r ω) ∂μ = ∑ r ∈ s, ∫ ω, f r ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have h1 := hf a (Finset.mem_insert_self a s)
      obtain ⟨h2, heq⟩ := ih fun r hr ↦ hf r (Finset.mem_insert_of_mem hr)
      simp only [Finset.sum_insert ha]
      exact ⟨h1.add h2, (integral_add h1 h2).trans (congrArg _ heq)⟩

private lemma measurable_matrix_apply {n : ℕ} (i j : Fin n) :
    Measurable (fun W : Matrix (Fin n) (Fin n) ℝ ↦ W i j) :=
  (measurable_pi_apply j).comp (measurable_pi_apply i)

/-- Matrix-level measurability of `cxIter f W l B i`. -/
theorem measurable_cxIter {n : ℕ} (f : Polynomial ℝ) (l : ℕ)
    (B : Finset (Fin n)) (i : Fin n) :
    Measurable (fun W : Matrix (Fin n) (Fin n) ℝ ↦ cxIter f W l B i) := by
  induction l generalizing B i with
  | zero => simp only [cxIter_zero]; exact measurable_const
  | succ l ih =>
      by_cases hi : i ∈ B
      · simp only [cxIter_of_mem f _ (l + 1) hi]; exact measurable_const
      · simp only [cxIter_succ_of_notMem f _ l hi]
        exact measurable_finset_sum_fun _ fun r _ ↦
          (measurable_matrix_apply i r).mul (f.continuous.measurable.comp (ih (insert i B) r))

/-- Matrix-level measurability of `cxCondVar t S f W l B i`. -/
theorem measurable_cxCondVar {n : ℕ} (t : ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (f : Polynomial ℝ) (l : ℕ) (B : Finset (Fin n)) (i : Fin n) :
    Measurable (fun W : Matrix (Fin n) (Fin n) ℝ ↦ cxCondVar t S f W l B i) := by
  simp only [cxCondVar_def]
  exact measurable_const.mul (measurable_finset_sum_fun _ fun r _ ↦ measurable_const.mul
    ((f.continuous.measurable.comp (measurable_cxIter f l (insert i B) r)).pow_const 2))

/-- `cxIter f W l B r` depends only on matrix entries outside rows and columns in `B`. -/
theorem cxIter_congr_notMem {n : ℕ} (f : Polynomial ℝ)
    {W₁ W₂ : Matrix (Fin n) (Fin n) ℝ} {B : Finset (Fin n)}
    (hW : ∀ a b : Fin n, a ∉ B → b ∉ B → W₁ a b = W₂ a b) (l : ℕ) (r : Fin n) :
    cxIter f W₁ l B r = cxIter f W₂ l B r := by
  induction l generalizing B r with
  | zero => simp
  | succ l ih =>
      by_cases hr : r ∈ B
      · simp [hr]
      · simp only [cxIter_succ_of_notMem f _ l hr]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hsB : s ∉ B := fun h ↦ (Finset.mem_filter.mp hs).2 (Finset.mem_insert_of_mem h)
        rw [hW r s hr hsB, ih (B := insert r B)
          (fun a b ha hb ↦ hW a b (fun h ↦ ha (Finset.mem_insert_of_mem h))
            (fun h ↦ hb (Finset.mem_insert_of_mem h))) s]

theorem cxIter_congr_ne_of_mem {n : ℕ} (f : Polynomial ℝ) {W₁ W₂ : Matrix (Fin n) (Fin n) ℝ}
    {i : Fin n} (hW : ∀ a b : Fin n, a ≠ i → b ≠ i → W₁ a b = W₂ a b)
    {B : Finset (Fin n)} (hi : i ∈ B) (l : ℕ) (r : Fin n) :
    cxIter f W₁ l B r = cxIter f W₂ l B r :=
  cxIter_congr_notMem f (fun a b ha hb ↦ hW a b (fun h ↦ ha (h ▸ hi)) (fun h ↦ hb (h ▸ hi))) l r

/-- `cxCondVar t S f W l B i` depends only on matrix entries not incident to `i`. -/
theorem cxCondVar_congr_ne {n : ℕ} (t : ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (f : Polynomial ℝ) {W₁ W₂ : Matrix (Fin n) (Fin n) ℝ} {i : Fin n}
    (hW : ∀ a b : Fin n, a ≠ i → b ≠ i → W₁ a b = W₂ a b) (l : ℕ) (B : Finset (Fin n)) :
    cxCondVar t S f W₁ l B i = cxCondVar t S f W₂ l B i := by
  simp only [cxCondVar_def]; congr 1
  exact Finset.sum_congr rfl fun r _ ↦ by
    rw [cxIter_congr_ne_of_mem f hW (Finset.mem_insert_self i B) l r]

/-- `cxCondVar t S f W l B i` depends only on matrix entries not incident to any `j ∈ B`. -/
theorem cxCondVar_congr_ne_of_mem {n : ℕ} (t : ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (f : Polynomial ℝ) {W₁ W₂ : Matrix (Fin n) (Fin n) ℝ} {j : Fin n}
    (hW : ∀ a b : Fin n, a ≠ j → b ≠ j → W₁ a b = W₂ a b)
    {B : Finset (Fin n)} (hj : j ∈ B) (l : ℕ) (i : Fin n) :
    cxCondVar t S f W₁ l B i = cxCondVar t S f W₂ l B i := by
  simp only [cxCondVar_def]; congr 1
  exact Finset.sum_congr rfl fun r _ ↦ by
    rw [cxIter_congr_ne_of_mem f hW (Finset.mem_insert_of_mem hj) l r]

/-! ### Conditional 1D and 2D Gaussian laws for row sums of `IsSKMatrix` -/

private def upperTriPair {n : ℕ} {a b : Fin n} (hab : a ≠ b) : UpperTriIdx n :=
  if hlt : a < b then ⟨(a, b), hlt⟩
  else ⟨(b, a), lt_of_le_of_ne (le_of_not_gt hlt) hab.symm⟩

private lemma canonicalSKMatrix_apply_upperTriPair {n : ℕ} (t : ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} (hSymm : S.IsSymm)
    (g : UpperTriIdx n → ℝ) {a b : Fin n} (hab : a ≠ b) :
    canonicalSKMatrix t S g a b = Real.sqrt (t * S a b) * g (upperTriPair hab) := by
  unfold upperTriPair; split_ifs with hlt
  · exact canonicalSKMatrix_apply_of_lt t S g hlt
  · have hgt : b < a := lt_of_le_of_ne (le_of_not_gt hlt) hab.symm
    rw [canonicalSKMatrix_apply_of_gt t S g hgt, hSymm.apply b a]

private lemma upperTriPair_inj_right {n : ℕ} {i r₁ r₂ : Fin n}
    (h₁ : i ≠ r₁) (h₂ : i ≠ r₂) (heq : upperTriPair h₁ = upperTriPair h₂) : r₁ = r₂ := by
  have hval : (upperTriPair h₁).1 = (upperTriPair h₂).1 := congrArg Subtype.val heq
  unfold upperTriPair at hval; split_ifs at hval with hlt₁ hlt₂ hlt₂
  · exact (Prod.mk.inj hval).2
  · exact False.elim (h₂ (Prod.mk.inj hval).1)
  · exact False.elim (h₁ (Prod.mk.inj hval).1.symm)
  · exact (Prod.mk.inj hval).1

private abbrev touchesIdx {n : ℕ} (i : Fin n) (p : UpperTriIdx n) : Prop :=
  p.1.1 = i ∨ p.1.2 = i

private lemma touchesIdx_upperTriPair {n : ℕ} {i r : Fin n} (hir : i ≠ r) :
    touchesIdx i (upperTriPair hir) := by
  unfold touchesIdx upperTriPair; split_ifs <;> simp

private lemma canonicalSKMatrix_congr_not_touchesIdx {n : ℕ} (t : ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) {i : Fin n} {g₁ g₂ : UpperTriIdx n → ℝ}
    (hg : ∀ p : UpperTriIdx n, ¬ touchesIdx i p → g₁ p = g₂ p)
    {a b : Fin n} (ha : a ≠ i) (hb : b ≠ i) :
    canonicalSKMatrix t S g₁ a b = canonicalSKMatrix t S g₂ a b := by
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · simp only [canonicalSKMatrix_apply_of_lt t S _ hlt]; rw [hg ⟨(a, b), hlt⟩ (by simp [ha, hb])]
  · simp
  · simp only [canonicalSKMatrix_apply_of_gt t S _ hgt]; rw [hg ⟨(b, a), hgt⟩ (by simp [ha, hb])]

private noncomputable abbrev splitIdxEquiv {n : ℕ} (i : Fin n) :
    (UpperTriIdx n → ℝ) ≃ᵐ
      ({p : UpperTriIdx n // touchesIdx i p} → ℝ) ×
        ({p : UpperTriIdx n // ¬ touchesIdx i p} → ℝ) :=
  MeasurableEquiv.piEquivPiSubtypeProd (fun _ : UpperTriIdx n ↦ ℝ) (touchesIdx i)

private lemma canonical_row_fiber_law {n : ℕ} {t : ℝ} (ht : 0 ≤ t)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsVarianceProfile S)
    {R : Finset (Fin n)} {i : Fin n} (hi : i ∉ R)
    (c : Fin n → Matrix (Fin n) (Fin n) ℝ → ℝ)
    (v : {p : UpperTriIdx n // ¬ touchesIdx i p} → ℝ) :
    let e := splitIdxEquiv i
    let W₀ := canonicalSKMatrix t S (e.symm (0, v))
    (∀ u a b, a ≠ i → b ≠ i → canonicalSKMatrix t S (e.symm (u, v)) a b = W₀ a b) ∧
      Measurable (fun u ↦ ∑ r ∈ R, canonicalSKMatrix t S (e.symm (u, v)) i r * c r W₀) ∧
      HasLaw (fun u ↦ ∑ r ∈ R, canonicalSKMatrix t S (e.symm (u, v)) i r * c r W₀)
        ((gaussianReal 0 1).map (fun ξ ↦ Real.sqrt (t * ∑ r ∈ R, S i r * (c r W₀) ^ 2) * ξ))
        (Measure.pi fun _ : {p // touchesIdx i p} ↦ gaussianReal 0 1) := by
  let e := splitIdxEquiv i; let W₀ := canonicalSKMatrix t S (e.symm (0, v))
  have he_in : ∀ (u : {p // touchesIdx i p} → ℝ) (p : UpperTriIdx n) (hp : touchesIdx i p),
      e.symm (u, v) p = u ⟨p, hp⟩ := fun u p hp ↦ by
    change (Equiv.piEquivPiSubtypeProd (touchesIdx i) (fun _ ↦ ℝ)).symm (u, v) p = u ⟨p, hp⟩
    simp [Equiv.piEquivPiSubtypeProd_symm_apply, hp]
  have he_out : ∀ (u : {p // touchesIdx i p} → ℝ) (p : UpperTriIdx n),
      ¬ touchesIdx i p → e.symm (u, v) p = e.symm (0, v) p := fun u p hp ↦ by
    change (Equiv.piEquivPiSubtypeProd (touchesIdx i) (fun _ ↦ ℝ)).symm (u, v) p =
      (Equiv.piEquivPiSubtypeProd (touchesIdx i) (fun _ ↦ ℝ)).symm (0, v) p
    simp [Equiv.piEquivPiSubtypeProd_symm_apply, hp]
  refine ⟨fun u a b ha hb ↦ canonicalSKMatrix_congr_not_touchesIdx t S (he_out u) ha hb, ?_⟩
  have hir : ∀ r : R, i ≠ r.1 := fun r h ↦ hi (h ▸ r.2)
  let idx : R → {p // touchesIdx i p} :=
    fun r ↦ ⟨upperTriPair (hir r), touchesIdx_upperTriPair (hir r)⟩
  have hinj : Set.InjOn idx ↑(Finset.univ : Finset R) := fun r₁ _ r₂ _ heq ↦
    Subtype.ext (upperTriPair_inj_right (hir r₁) (hir r₂) (Subtype.ext_iff.mp heq))
  let coeff : R → ℝ := fun r ↦ Real.sqrt (t * S i r.1) * c r.1 W₀
  have hfn : (fun u : {p // touchesIdx i p} → ℝ ↦
      ∑ r ∈ R, canonicalSKMatrix t S (e.symm (u, v)) i r * c r W₀) =
      fun u ↦ ∑ r ∈ (Finset.univ : Finset R), coeff r * u (idx r) := by
    ext u; rw [← R.sum_attach]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [canonicalSKMatrix_apply_upperTriPair t hS.isSymm _ (hir r),
      he_in u (upperTriPair (hir r)) (touchesIdx_upperTriPair (hir r))]
    simp only [coeff, idx]; ring
  have hvar : (∑ r ∈ (Finset.univ : Finset R), coeff r ^ 2) =
      t * ∑ r ∈ R, S i r * (c r W₀) ^ 2 := by
    simp only [coeff, mul_pow]; rw [← R.sum_attach, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by
      rw [Real.sq_sqrt (mul_nonneg ht (hS.nonneg i r.1))]; ring
  have hlaw := hasLaw_sum_mul_coord_pi_gaussianReal (Finset.univ : Finset R) hinj coeff
  rw [hvar, ← gaussianReal_map_sqrt_mul (mul_nonneg ht (Finset.sum_nonneg
    fun r _ ↦ mul_nonneg (hS.nonneg i r) (sq_nonneg _)))] at hlaw
  rw [hfn]
  exact ⟨measurable_finset_sum_fun _ fun r _ ↦ measurable_const.mul (measurable_pi_apply (idx r)),
    hlaw⟩

private lemma lintegral_skMatrix_row_sum {n : ℕ} {t : ℝ} (ht : 0 ≤ t)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsVarianceProfile S)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Ω → Matrix (Fin n) (Fin n) ℝ} (hW : IsSKMatrix t S P W)
    {R : Finset (Fin n)} {i : Fin n} (hi : i ∉ R)
    {Ψ : Matrix (Fin n) (Fin n) ℝ → ℝ≥0∞} (hΨ_m : Measurable Ψ)
    (hΨ_off : ∀ W₁ W₂, (∀ a b, a ≠ i → b ≠ i → W₁ a b = W₂ a b) → Ψ W₁ = Ψ W₂)
    {c : Fin n → Matrix (Fin n) (Fin n) ℝ → ℝ} (hc_m : ∀ r ∈ R, Measurable (c r))
    (hc_off : ∀ r ∈ R, ∀ W₁ W₂, (∀ a b, a ≠ i → b ≠ i → W₁ a b = W₂ a b) → c r W₁ = c r W₂)
    {Φ : ℝ → ℝ≥0∞} (hΦ_m : Measurable Φ) :
    ∫⁻ ω, Ψ (W ω) * Φ (∑ r ∈ R, W ω i r * c r (W ω)) ∂P =
      ∫⁻ ω, Ψ (W ω) *
        (∫⁻ ξ, Φ (Real.sqrt (t * ∑ r ∈ R, S i r * (c r (W ω)) ^ 2) * ξ)
          ∂gaussianReal 0 1) ∂P := by
  have hlaw := hW.hasLaw_canonical ht hS
  let V : Matrix (Fin n) (Fin n) ℝ → ℝ := fun M ↦ t * ∑ r ∈ R, S i r * (c r M) ^ 2
  have hV_m : Measurable V := measurable_const.mul (measurable_finset_sum_fun R fun r hr ↦
    measurable_const.mul ((hc_m r hr).pow_const 2))
  let G₁ : Matrix (Fin n) (Fin n) ℝ → ℝ≥0∞ := fun M ↦ Ψ M * Φ (∑ r ∈ R, M i r * c r M)
  let G₂ : Matrix (Fin n) (Fin n) ℝ → ℝ≥0∞ :=
    fun M ↦ Ψ M * ∫⁻ ξ, Φ (Real.sqrt (V M) * ξ) ∂gaussianReal 0 1
  have hG₁_m : Measurable G₁ := hΨ_m.mul (hΦ_m.comp (measurable_finset_sum_fun R fun r hr ↦
    (measurable_matrix_apply i r).mul (hc_m r hr)))
  have hG₂_m : Measurable G₂ := hΨ_m.mul (Measurable.lintegral_prod_right'
    (hΦ_m.comp ((Real.continuous_sqrt.measurable.comp (hV_m.comp measurable_fst)).mul
      measurable_snd)))
  have hcan : ∫⁻ g, G₁ (canonicalSKMatrix t S g) ∂(stdUpperGaussianMeasure n) =
      ∫⁻ g, G₂ (canonicalSKMatrix t S g) ∂(stdUpperGaussianMeasure n) := by
    let e := splitIdxEquiv i
    have hmp : MeasurePreserving e (stdUpperGaussianMeasure n)
        ((Measure.pi fun _ : {p // touchesIdx i p} ↦ gaussianReal 0 1).prod
          (Measure.pi fun _ : {p // ¬ touchesIdx i p} ↦ gaussianReal 0 1)) := by
      rw [stdUpperGaussianMeasure_def]
      exact measurePreserving_piEquivPiSubtypeProd _ (touchesIdx i)
    have hmp_s := hmp.symm e
    let K₁ := fun z ↦ G₁ (canonicalSKMatrix t S (e.symm z))
    let K₂ := fun z ↦ G₂ (canonicalSKMatrix t S (e.symm z))
    have hK₁_m : Measurable K₁ :=
      hG₁_m.comp ((measurable_canonicalSKMatrix t S).comp e.symm.measurable)
    have hK₂_m : Measurable K₂ :=
      hG₂_m.comp ((measurable_canonicalSKMatrix t S).comp e.symm.measurable)
    have h1 : (∫⁻ g, G₁ (canonicalSKMatrix t S g) ∂(stdUpperGaussianMeasure n)) = ∫⁻ z, K₁ z ∂_ :=
      (hmp_s.lintegral_comp (hG₁_m.comp (measurable_canonicalSKMatrix t S))).symm
    have h2 : (∫⁻ g, G₂ (canonicalSKMatrix t S g) ∂(stdUpperGaussianMeasure n)) = ∫⁻ z, K₂ z ∂_ :=
      (hmp_s.lintegral_comp (hG₂_m.comp (measurable_canonicalSKMatrix t S))).symm
    rw [h1, h2, lintegral_prod_symm' K₁ hK₁_m, lintegral_prod_symm' K₂ hK₂_m]
    congr 1; ext v
    obtain ⟨hoff, hlin_m, hfib⟩ := canonical_row_fiber_law ht hS hi c v
    let W₀ := canonicalSKMatrix t S (e.symm (0, v))
    have hV_u : ∀ u, V (canonicalSKMatrix t S (e.symm (u, v))) = V W₀ := fun u ↦ by
      simp only [V]
      exact congrArg (t * ·) (Finset.sum_congr rfl fun r hr ↦ by rw [hc_off r hr _ _ (hoff u)])
    have hlhs_fn : (fun u ↦ K₁ (u, v)) =
        fun u ↦ Ψ W₀ * Φ (∑ r ∈ R, canonicalSKMatrix t S (e.symm (u, v)) i r * c r W₀) := by
      ext u; simp only [K₁, G₁]; rw [hΨ_off _ _ (hoff u)]
      congr 2; exact Finset.sum_congr rfl fun r hr ↦ by rw [hc_off r hr _ _ (hoff u)]
    have hrhs_fn : (fun u ↦ K₂ (u, v)) =
        fun _ ↦ Ψ W₀ * ∫⁻ ξ, Φ (Real.sqrt (V W₀) * ξ) ∂gaussianReal 0 1 := by
      ext u; simp only [K₂, G₂, hV_u u]; rw [hΨ_off _ _ (hoff u)]
    have hcomp_m : Measurable (fun u ↦
        Φ (∑ r ∈ R, canonicalSKMatrix t S (e.symm (u, v)) i r * c r W₀)) :=
      hΦ_m.comp hlin_m
    have hlhs_int : (∫⁻ u, K₁ (u, v) ∂Measure.pi fun _ ↦ gaussianReal 0 1) =
        Ψ W₀ * ∫⁻ ξ, Φ (Real.sqrt (V W₀) * ξ) ∂gaussianReal 0 1 := by
      rw [hlhs_fn, lintegral_const_mul (Ψ W₀) hcomp_m]
      congr 1
      change (∫⁻ u, Φ (∑ r ∈ R,
          canonicalSKMatrix t S ((splitIdxEquiv i).symm (u, v)) i r *
            c r (canonicalSKMatrix t S ((splitIdxEquiv i).symm (0, v))))
          ∂Measure.pi fun _ ↦ gaussianReal 0 1) = _
      rw [← lintegral_map hΦ_m hlin_m, hfib.map_eq, lintegral_map hΦ_m (measurable_const_mul _)]
    have hrhs_int : (∫⁻ u, K₂ (u, v) ∂Measure.pi fun _ ↦ gaussianReal 0 1) =
        Ψ W₀ * ∫⁻ ξ, Φ (Real.sqrt (V W₀) * ξ) ∂gaussianReal 0 1 := by
      rw [hrhs_fn, lintegral_const, measure_univ, mul_one]
    exact hlhs_int.trans hrhs_int.symm
  calc ∫⁻ ω, G₁ (W ω) ∂P
      = ∫⁻ g, G₁ (canonicalSKMatrix t S g) ∂(stdUpperGaussianMeasure n) := by
          rw [← lintegral_map hG₁_m (measurable_canonicalSKMatrix t S), ← hlaw.map_eq,
            lintegral_map' hG₁_m.aemeasurable hlaw.aemeasurable]
    _ = ∫⁻ g, G₂ (canonicalSKMatrix t S g) ∂(stdUpperGaussianMeasure n) := hcan
    _ = ∫⁻ ω, G₂ (W ω) ∂P := by
          rw [← lintegral_map hG₂_m (measurable_canonicalSKMatrix t S), ← hlaw.map_eq,
            lintegral_map' hG₂_m.aemeasurable hlaw.aemeasurable]

/-- Conditional 1D Gaussian expectation identity for row sums $\sum_{r \in R} W_{ir} c_r(W)$ when
$\psi(W)$ and $c_r(W)$ do not depend on entries incident to $i$. -/
theorem integrable_and_integral_skMatrix_row_sum {n : ℕ} {t : ℝ} (ht : 0 ≤ t)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsVarianceProfile S)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Ω → Matrix (Fin n) (Fin n) ℝ} (hW : IsSKMatrix t S P W)
    {R : Finset (Fin n)} {i : Fin n} (hi : i ∉ R)
    {ψ : Matrix (Fin n) (Fin n) ℝ → ℝ} (hψ_m : Measurable ψ)
    (hψ_off : ∀ W₁ W₂ : Matrix (Fin n) (Fin n) ℝ,
      (∀ a b, a ≠ i → b ≠ i → W₁ a b = W₂ a b) → ψ W₁ = ψ W₂)
    {c : Fin n → Matrix (Fin n) (Fin n) ℝ → ℝ} (hc_m : ∀ r ∈ R, Measurable (c r))
    (hc_off : ∀ r ∈ R, ∀ W₁ W₂ : Matrix (Fin n) (Fin n) ℝ,
      (∀ a b, a ≠ i → b ≠ i → W₁ a b = W₂ a b) → c r W₁ = c r W₂)
    {φ : ℝ → ℝ} (hφ_m : Measurable φ)
    (hfin : ∫⁻ ω, ‖ψ (W ω)‖ₑ *
      (∫⁻ ξ, ‖φ (Real.sqrt (t * ∑ r ∈ R, S i r * (c r (W ω)) ^ 2) * ξ)‖ₑ
        ∂gaussianReal 0 1) ∂P < ⊤) :
    Integrable (fun ω ↦ ψ (W ω) * φ (∑ r ∈ R, W ω i r * c r (W ω))) P ∧
      Integrable (fun ω ↦ ψ (W ω) *
        ∫ ξ, φ (Real.sqrt (t * ∑ r ∈ R, S i r * (c r (W ω)) ^ 2) * ξ) ∂gaussianReal 0 1) P ∧
      ∫ ω, ψ (W ω) * φ (∑ r ∈ R, W ω i r * c r (W ω)) ∂P =
        ∫ ω, ψ (W ω) *
          (∫ ξ, φ (Real.sqrt (t * ∑ r ∈ R, S i r * (c r (W ω)) ^ 2) * ξ)
            ∂gaussianReal 0 1) ∂P := by
  let V : Matrix (Fin n) (Fin n) ℝ → ℝ := fun M ↦ t * ∑ r ∈ R, S i r * (c r M) ^ 2
  have hV_m : Measurable V := measurable_const.mul (measurable_finset_sum_fun R fun r hr ↦
    measurable_const.mul ((hc_m r hr).pow_const 2))
  let H₁ : Matrix (Fin n) (Fin n) ℝ → ℝ := fun M ↦ ψ M * φ (∑ r ∈ R, M i r * c r M)
  let H₂ : Matrix (Fin n) (Fin n) ℝ → ℝ :=
    fun M ↦ ψ M * ∫ ξ, φ (Real.sqrt (V M) * ξ) ∂gaussianReal 0 1
  have hH₁_m : Measurable H₁ := hψ_m.mul (hφ_m.comp (measurable_finset_sum_fun R fun r hr ↦
    (measurable_matrix_apply i r).mul (hc_m r hr)))
  have hH₂_m : Measurable H₂ := hψ_m.mul (StronglyMeasurable.integral_prod_right'
    (hφ_m.comp ((Real.continuous_sqrt.measurable.comp (hV_m.comp measurable_fst)).mul
      measurable_snd)).stronglyMeasurable).measurable
  have hlin_eq := lintegral_skMatrix_row_sum ht hS hW hi hψ_m.eNorm
    (fun W₁ W₂ h ↦ congrArg (‖·‖ₑ) (hψ_off W₁ W₂ h)) hc_m hc_off hφ_m.eNorm
  have hH₁_int : Integrable (fun ω ↦ H₁ (W ω)) P := by
    refine ⟨(hH₁_m.comp_aemeasurable hW.aemeasurable).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, show (fun ω ↦ ‖H₁ (W ω)‖ₑ) =
      fun ω ↦ ‖ψ (W ω)‖ₑ * ‖φ (∑ r ∈ R, W ω i r * c r (W ω))‖ₑ from funext fun _ ↦ eNorm_mul _ _,
      hlin_eq]
    exact hfin
  have hH₂_int : Integrable (fun ω ↦ H₂ (W ω)) P :=
    ⟨(hH₂_m.comp_aemeasurable hW.aemeasurable).aestronglyMeasurable,
      lt_of_le_of_lt (lintegral_mono fun ω ↦ by
        rw [eNorm_mul]; gcongr; exact eNorm_integral_le_lintegral_eNorm _) hfin⟩
  refine ⟨hH₁_int, hH₂_int, ?_⟩
  have hlaw := hW.hasLaw_canonical ht hS
  have hcan_int₁ := (hlaw.map_eq ▸ (integrable_map_measure hH₁_m.aestronglyMeasurable
    hlaw.aemeasurable).mpr hH₁_int).comp_measurable (measurable_canonicalSKMatrix t S)
  have hcan_int₂ := (hlaw.map_eq ▸ (integrable_map_measure hH₂_m.aestronglyMeasurable
    hlaw.aemeasurable).mpr hH₂_int).comp_measurable (measurable_canonicalSKMatrix t S)
  have hcan : ∫ g, H₁ (canonicalSKMatrix t S g) ∂(stdUpperGaussianMeasure n) =
      ∫ g, H₂ (canonicalSKMatrix t S g) ∂(stdUpperGaussianMeasure n) := by
    let e := splitIdxEquiv i
    have hmp : MeasurePreserving e (stdUpperGaussianMeasure n)
        ((Measure.pi fun _ : {p // touchesIdx i p} ↦ gaussianReal 0 1).prod
          (Measure.pi fun _ : {p // ¬ touchesIdx i p} ↦ gaussianReal 0 1)) := by
      rw [stdUpperGaussianMeasure_def]
      exact measurePreserving_piEquivPiSubtypeProd _ (touchesIdx i)
    have hmp_s := hmp.symm e
    let K₁ := fun z ↦ H₁ (canonicalSKMatrix t S (e.symm z))
    let K₂ := fun z ↦ H₂ (canonicalSKMatrix t S (e.symm z))
    have h1 : (∫ g, H₁ (canonicalSKMatrix t S g) ∂(stdUpperGaussianMeasure n)) = ∫ z, K₁ z ∂_ :=
      (hmp_s.integral_comp e.symm.measurableEmbedding (fun g ↦ H₁ (canonicalSKMatrix t S g))).symm
    have h2 : (∫ g, H₂ (canonicalSKMatrix t S g) ∂(stdUpperGaussianMeasure n)) = ∫ z, K₂ z ∂_ :=
      (hmp_s.integral_comp e.symm.measurableEmbedding (fun g ↦ H₂ (canonicalSKMatrix t S g))).symm
    rw [h1, h2, integral_prod_symm K₁ (hmp_s.integrable_comp_of_integrable hcan_int₁),
      integral_prod_symm K₂ (hmp_s.integrable_comp_of_integrable hcan_int₂)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
    obtain ⟨hoff, _, hfib⟩ := canonical_row_fiber_law ht hS hi c v
    let W₀ := canonicalSKMatrix t S (e.symm (0, v))
    have hV_u : ∀ u, V (canonicalSKMatrix t S (e.symm (u, v))) = V W₀ := fun u ↦ by
      simp only [V]
      exact congrArg (t * ·) (Finset.sum_congr rfl fun r hr ↦ by rw [hc_off r hr _ _ (hoff u)])
    have hlhs_fn : (fun u ↦ K₁ (u, v)) =
        fun u ↦ ψ W₀ * φ (∑ r ∈ R, canonicalSKMatrix t S (e.symm (u, v)) i r * c r W₀) := by
      ext u; simp only [K₁, H₁]; rw [hψ_off _ _ (hoff u)]
      congr 2; exact Finset.sum_congr rfl fun r hr ↦ by rw [hc_off r hr _ _ (hoff u)]
    have hrhs_fn : (fun u ↦ K₂ (u, v)) =
        fun _ ↦ ψ W₀ * ∫ ξ, φ (Real.sqrt (V W₀) * ξ) ∂gaussianReal 0 1 := by
      ext u; simp only [K₂, H₂, hV_u u]; rw [hψ_off _ _ (hoff u)]
    dsimp only; rw [hlhs_fn, hrhs_fn, integral_const_mul, integral_const, probReal_univ, one_smul]
    congr 1
    change (∫ a, (φ ∘ fun u ↦ ∑ r ∈ R, canonicalSKMatrix t S (e.symm (u, v)) i r * c r W₀) a
        ∂Measure.pi fun _ ↦ gaussianReal 0 1) = _
    rw [hfib.integral_comp hφ_m.aestronglyMeasurable,
      integral_map (measurable_const_mul _).aemeasurable hφ_m.aestronglyMeasurable]
  calc ∫ ω, H₁ (W ω) ∂P
      = ∫ g, H₁ (canonicalSKMatrix t S g) ∂(stdUpperGaussianMeasure n) :=
          (hlaw.integral_comp hH₁_m.aestronglyMeasurable).trans (integral_map
            (measurable_canonicalSKMatrix t S).aemeasurable hH₁_m.aestronglyMeasurable)
    _ = ∫ g, H₂ (canonicalSKMatrix t S g) ∂(stdUpperGaussianMeasure n) := hcan
    _ = ∫ ω, H₂ (W ω) ∂P :=
          ((hlaw.integral_comp hH₂_m.aestronglyMeasurable).trans
            (integral_map (measurable_canonicalSKMatrix t S).aemeasurable
              hH₂_m.aestronglyMeasurable)).symm

/-- Exact $L^2$ second-moment identity for row sums $\sum_{r \in R} W_{ir} c_r(W)$ when $c_r(W)$
does not depend on entries incident to $i$. -/
theorem integral_skMatrix_row_sum_sq {n : ℕ} {t : ℝ} (ht : 0 ≤ t)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsVarianceProfile S)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Ω → Matrix (Fin n) (Fin n) ℝ} (hW : IsSKMatrix t S P W)
    {R : Finset (Fin n)} {i : Fin n} (hi : i ∉ R)
    {c : Fin n → Matrix (Fin n) (Fin n) ℝ → ℝ} (hc_m : ∀ r ∈ R, Measurable (c r))
    (hc_off : ∀ r ∈ R, ∀ W₁ W₂ : Matrix (Fin n) (Fin n) ℝ,
      (∀ a b, a ≠ i → b ≠ i → W₁ a b = W₂ a b) → c r W₁ = c r W₂)
    (hc_int : ∀ r ∈ R, Integrable (fun ω ↦ (c r (W ω)) ^ 2) P) :
    Integrable (fun ω ↦ (∑ r ∈ R, W ω i r * c r (W ω)) ^ 2) P ∧
      ∫ ω, (∑ r ∈ R, W ω i r * c r (W ω)) ^ 2 ∂P =
        t * ∑ r ∈ R, S i r * ∫ ω, (c r (W ω)) ^ 2 ∂P := by
  obtain ⟨hsum_int, hsum_eq⟩ := integrable_sum_and_integral R fun r hr ↦
    (hc_int r hr).const_mul (S i r)
  let V : Ω → ℝ := fun ω ↦ t * ∑ r ∈ R, S i r * (c r (W ω)) ^ 2
  have hV_nn : ∀ ω, 0 ≤ V ω := fun ω ↦
    mul_nonneg ht (Finset.sum_nonneg fun r _ ↦ mul_nonneg (hS.nonneg i r) (sq_nonneg _))
  have hξ_sq : ∫ ξ : ℝ, ξ ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1
  have hξ_int : Integrable (fun ξ : ℝ ↦ ξ ^ 2) (gaussianReal 0 1) := by
    simpa [sq_abs] using integrable_abs_pow_gaussianReal 0 1 2
  have hfin : ∫⁻ ω, ‖(1 : ℝ)‖ₑ *
      (∫⁻ ξ, ‖(Real.sqrt (V ω) * ξ) ^ 2‖ₑ ∂gaussianReal 0 1) ∂P < ⊤ := by
    have hsimp : (fun ω ↦ ‖(1 : ℝ)‖ₑ * ∫⁻ ξ, ‖(Real.sqrt (V ω) * ξ) ^ 2‖ₑ ∂gaussianReal 0 1) =
        fun ω ↦ ‖V ω‖ₑ := funext fun ω ↦ by
      have hv := hV_nn ω
      have heq : (fun ξ : ℝ ↦ ‖(Real.sqrt (V ω) * ξ) ^ 2‖ₑ) =
          fun ξ ↦ ENNReal.ofReal (V ω) * ENNReal.ofReal (ξ ^ 2) := funext fun ξ ↦ by
        rw [mul_pow, Real.sq_sqrt hv, Real.eNorm_eq_ofReal (mul_nonneg hv (sq_nonneg ξ)),
          ENNReal.ofReal_mul hv]
      have hξ_ofReal := ofReal_integral_eq_lintegral_ofReal hξ_int
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      rw [eNorm_one, one_mul, heq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← hξ_ofReal, hξ_sq, ENNReal.ofReal_one, mul_one, Real.eNorm_eq_ofReal hv]
    rw [hsimp]; exact (hsum_int.const_mul t).2
  obtain ⟨h1, _, h3⟩ := integrable_and_integral_skMatrix_row_sum ht hS hW hi
    measurable_const (fun _ _ _ ↦ rfl) hc_m hc_off (φ := fun x : ℝ ↦ x ^ 2)
    (continuous_pow 2).measurable hfin
  simp only [one_mul] at h1 h3
  refine ⟨h1, h3.trans ?_⟩
  have hrhs : (fun ω ↦ ∫ ξ : ℝ, (Real.sqrt (V ω) * ξ) ^ 2 ∂gaussianReal 0 1) = V :=
    funext fun ω ↦ by
      rw [show (fun ξ : ℝ ↦ (Real.sqrt (V ω) * ξ) ^ 2) = fun ξ ↦ V ω * ξ ^ 2 from
        funext fun ξ ↦ by rw [mul_pow, Real.sq_sqrt (hV_nn ω)],
        integral_const_mul, hξ_sq, mul_one]
  change ∫ ω, (∫ ξ : ℝ, (Real.sqrt (V ω) * ξ) ^ 2 ∂gaussianReal 0 1) ∂P = _
  rw [hrhs]; simp only [V]; rw [integral_const_mul, hsum_eq]
  congr 1; exact Finset.sum_congr rfl fun r _ ↦ integral_const_mul (S i r) _

/-! ### Uniform moment bounds and pseudo-Lipschitz integrability -/

private lemma poly_even_pow_le (f : Polynomial ℝ) :
    ∃ B > 0, ∃ d : ℕ, 0 < d ∧ ∀ (k : ℕ) (x : ℝ),
      (f.eval x) ^ (2 * k) ≤ (2 * B) ^ (2 * k) * (1 + x ^ (2 * (d * k))) := by
  obtain ⟨B, hB, d, hd, hbd⟩ := (Polynomial.isPseudoLipschitz f).exists_bound
  refine ⟨B, hB, d, hd, fun k x ↦ ?_⟩
  have hmax : |f.eval x| ≤ 2 * B * max 1 (|x| ^ d) := (hbd x).trans (by
    nlinarith [hB, le_max_left (1 : ℝ) (|x| ^ d), le_max_right (1 : ℝ) (|x| ^ d)])
  have hpow : (f.eval x) ^ (2 * k) ≤ (2 * B) ^ (2 * k) * (max 1 (|x| ^ d)) ^ (2 * k) := by
    rw [show (f.eval x) ^ (2 * k) = |f.eval x| ^ (2 * k) by rw [pow_mul, ← sq_abs, ← pow_mul],
      ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hmax (2 * k)
  refine hpow.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rcases le_total (|x| ^ d) 1 with hle | hle
  · rw [max_eq_left hle, one_pow, pow_mul]; linarith [pow_nonneg (sq_nonneg x) (d * k)]
  · rw [max_eq_right hle, ← pow_mul, show d * (2 * k) = 2 * (d * k) by ring, pow_mul, sq_abs,
      ← pow_mul]; linarith

private lemma cxCondVar_pow_succ_bound
    {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {K : ℕ → ℝ} {Cs t : ℝ}
    (hK : SatisfiesAssK S K Cs) (ht : 0 ≤ t) (f : Polynomial ℝ) (l m : ℕ)
    {n : ℕ} (hn : 0 < n) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Ω → Matrix (Fin n) (Fin n) ℝ} (hW : IsSKMatrix t (S n) P W)
    {M_r : ℝ} (hMr0 : 0 ≤ M_r) (B : Finset (Fin n)) (i : Fin n) {g : Fin n → Ω → ℝ}
    (hg_pt : ∀ r ∈ Finset.univ.filter (· ∉ insert i B), ∀ ω,
      (f.eval (cxIter f (W ω) l (insert i B) r)) ^ (2 * (m + 1)) ≤ g r ω)
    (hg_int : ∀ r ∈ Finset.univ.filter (· ∉ insert i B),
      Integrable (g r) P ∧ ∫ ω, g r ω ∂P ≤ M_r) :
    Integrable (fun ω ↦ (cxCondVar t (S n) f (W ω) l B i) ^ (m + 1)) P ∧
      ∫ ω, (cxCondVar t (S n) f (W ω) l B i) ^ (m + 1) ∂P ≤ (t * cRow S) ^ (m + 1) * M_r := by
  have hcRow_nn : 0 ≤ cRow S := hK.cRow_nonneg
  have hVP := hK.isVarianceProfile hn
  let R := Finset.univ.filter (· ∉ insert i B)
  have hrow_le : ∑ r ∈ R, t * S n i r ≤ t * cRow S := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ R)
      (fun r _ _ ↦ hVP.nonneg i r)).trans
      ((sum_row_le_rowSumNorm_of_nonneg hVP.nonneg i).trans (hK.rowSumNorm_le_cRow hn))) ht
  obtain ⟨hsum_dom, hsum_dom_eq⟩ := integrable_sum_and_integral R
    (f := fun r ω ↦ (t * S n i r) * g r ω) fun r hr ↦ (hg_int r hr).1.const_mul (t * S n i r)
  let dom : Ω → ℝ := fun ω ↦ (t * cRow S) ^ m * ∑ r ∈ R, (t * S n i r) * g r ω
  have hdom_int : Integrable dom P := hsum_dom.const_mul _
  have hpt : ∀ ω, (cxCondVar t (S n) f (W ω) l B i) ^ (m + 1) ≤ dom ω := fun ω ↦ by
    rw [show cxCondVar t (S n) f (W ω) l B i =
        ∑ r ∈ R, (t * S n i r) * (f.eval (cxIter f (W ω) l (insert i B) r)) ^ 2 by
      rw [cxCondVar_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    exact (weighted_sum_pow_succ_le R (fun r _ ↦ mul_nonneg ht (hVP.nonneg i r))
      (fun _ _ ↦ sq_nonneg _) m).trans (mul_le_mul (pow_le_pow_left₀
      (Finset.sum_nonneg fun r _ ↦ mul_nonneg ht (hVP.nonneg i r)) hrow_le m)
      (Finset.sum_le_sum fun r hr ↦ mul_le_mul_of_nonneg_left
        ((pow_mul (f.eval (cxIter f (W ω) l (insert i B) r)) 2 (m + 1)).symm ▸ hg_pt r hr ω)
        (mul_nonneg ht (hVP.nonneg i r)))
      (Finset.sum_nonneg fun r _ ↦ mul_nonneg (mul_nonneg ht (hVP.nonneg i r))
        (pow_nonneg (sq_nonneg _) _)) (pow_nonneg (mul_nonneg ht hcRow_nn) m))
  have hV_int : Integrable (fun ω ↦ (cxCondVar t (S n) f (W ω) l B i) ^ (m + 1)) P :=
    hdom_int.mono' (((measurable_cxCondVar t (S n) f l B i).pow_const (m + 1)).comp_aemeasurable
      hW.aemeasurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs,
          abs_of_nonneg (pow_nonneg (cxCondVar_nonneg ht hVP.nonneg f (W ω) l B i) _)]
        exact hpt ω)
  refine ⟨hV_int, (integral_mono hV_int hdom_int hpt).trans ?_⟩
  simp only [dom]; rw [integral_const_mul, hsum_dom_eq]
  calc (t * cRow S) ^ m * ∑ r ∈ R, ∫ ω, (t * S n i r) * g r ω ∂P
      ≤ (t * cRow S) ^ m * ∑ r ∈ R, (t * S n i r) * M_r :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r hr ↦ by
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left (hg_int r hr).2 (mul_nonneg ht (hVP.nonneg i r)))
          (pow_nonneg (mul_nonneg ht hcRow_nn) m)
    _ ≤ (t * cRow S) ^ m * ((t * cRow S) * M_r) := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrow_le hMr0)
          (pow_nonneg (mul_nonneg ht hcRow_nn) m)
    _ = (t * cRow S) ^ (m + 1) * M_r := by rw [pow_succ']; ring

theorem exists_integral_cxIter_even_pow_le
    {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {K : ℕ → ℝ} {Cs t : ℝ}
    (hK : SatisfiesAssK S K Cs) (ht : 0 ≤ t) (f : Polynomial ℝ) (l m : ℕ) :
    ∃ M ≥ 0, ∀ (n : ℕ), 0 < n →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (W : Ω → Matrix (Fin n) (Fin n) ℝ),
        IsSKMatrix t (S n) P W → ∀ (B : Finset (Fin n)) (i : Fin n),
          Integrable (fun ω ↦ (cxIter f (W ω) l B i) ^ (2 * m)) P ∧
            ∫ ω, (cxIter f (W ω) l B i) ^ (2 * m) ∂P ≤ M := by
  obtain ⟨Bf, hBf, d, _, hpoly_bd⟩ := poly_even_pow_le f
  have hcRow_nn : 0 ≤ cRow S := hK.cRow_nonneg
  induction l generalizing m with
  | zero =>
      refine ⟨1, zero_le_one, fun n _ Ω _ P W hW B i ↦ ?_⟩
      have : IsProbabilityMeasure P := hW.isProbabilityMeasure
      rcases m with _ | m <;> simp [zero_pow]
  | succ l ih =>
      rcases m with _ | m
      · refine ⟨1, zero_le_one, fun n _ Ω _ P W hW B i ↦ ?_⟩
        have : IsProbabilityMeasure P := hW.isProbabilityMeasure; simp
      · obtain ⟨M_prev, hM_prev0, hprev⟩ := ih (d * (m + 1))
        let G_mom : ℝ := ∫ ξ : ℝ, |ξ| ^ (2 * (m + 1)) ∂gaussianReal 0 1
        have hG_nn : 0 ≤ G_mom := integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) _
        let C_pow : ℝ := (2 * Bf) ^ (2 * (m + 1))
        refine ⟨G_mom * ((t * cRow S) ^ (m + 1) * (C_pow * (1 + M_prev))), by positivity,
          fun n hn Ω _ P W hW B i ↦ ?_⟩
        have : IsProbabilityMeasure P := hW.isProbabilityMeasure
        have hVP := hK.isVarianceProfile hn
        by_cases hi : i ∈ B
        · simp only [cxIter_of_mem f _ (l + 1) hi, zero_pow (by omega : 2 * (m + 1) ≠ 0)]
          exact ⟨integrable_const 0, by simp only [integral_const, smul_zero]; positivity⟩
        · let R := Finset.univ.filter (· ∉ insert i B)
          have hiR : i ∉ R := by simp [R]
          obtain ⟨hV_int, hV_le⟩ := cxCondVar_pow_succ_bound hK ht f l m hn hW
            (M_r := C_pow * (1 + M_prev)) (by positivity) B i
            (g := fun r ω ↦ C_pow * (1 + (cxIter f (W ω) l (insert i B) r) ^ (2 * (d * (m + 1)))))
            (fun r _ ω ↦ hpoly_bd (m + 1) _)
            (fun r _ ↦ by
              obtain ⟨hi_r, _⟩ := hprev n hn P W hW (insert i B) r
              refine ⟨((integrable_const 1).add hi_r).const_mul C_pow, ?_⟩
              rw [integral_const_mul, integral_add (integrable_const 1) hi_r, integral_const,
                probReal_univ, one_smul]
              exact mul_le_mul_of_nonneg_left (by linarith) (by positivity))
          have hpow_eq : ∀ {v : ℝ}, 0 ≤ v → ∀ ξ : ℝ,
              (Real.sqrt v * ξ) ^ (2 * (m + 1)) = v ^ (m + 1) * |ξ| ^ (2 * (m + 1)) :=
            fun hv ξ ↦ by rw [mul_pow, pow_mul, Real.sq_sqrt hv, pow_mul ξ, ← sq_abs ξ, ← pow_mul]
          have hG_lin : ∀ {v : ℝ}, 0 ≤ v →
              (∫⁻ ξ : ℝ, ‖(Real.sqrt v * ξ) ^ (2 * (m + 1))‖ₑ ∂gaussianReal 0 1) =
                ENNReal.ofReal (G_mom * v ^ (m + 1)) := fun {v} hv ↦ by
            rw [show (fun ξ : ℝ ↦ ‖(Real.sqrt v * ξ) ^ (2 * (m + 1))‖ₑ) = fun ξ ↦
                ENNReal.ofReal (v ^ (m + 1)) * ENNReal.ofReal (|ξ| ^ (2 * (m + 1))) from
              funext fun ξ ↦ by
                rw [hpow_eq hv ξ, Real.eNorm_eq_ofReal (mul_nonneg (pow_nonneg hv _)
                  (pow_nonneg (abs_nonneg _) _)), ENNReal.ofReal_mul (pow_nonneg hv _)],
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              ← ofReal_integral_eq_lintegral_ofReal
                (integrable_abs_pow_gaussianReal 0 1 (2 * (m + 1)))
                (Filter.Eventually.of_forall fun _ ↦ pow_nonneg (abs_nonneg _) _),
              ← ENNReal.ofReal_mul (pow_nonneg hv _), mul_comm]
          have hfin : ∫⁻ ω, ‖(1 : ℝ)‖ₑ *
              (∫⁻ ξ : ℝ, ‖(Real.sqrt (t * ∑ r ∈ R, S n i r *
                (f.eval (cxIter f (W ω) l (insert i B) r)) ^ 2) * ξ) ^ (2 * (m + 1))‖ₑ
                ∂gaussianReal 0 1) ∂P < ⊤ := by
            rw [show (fun ω ↦ ‖(1 : ℝ)‖ₑ * ∫⁻ ξ : ℝ, ‖(Real.sqrt (t * ∑ r ∈ R, S n i r *
                  (f.eval (cxIter f (W ω) l (insert i B) r)) ^ 2) * ξ) ^ (2 * (m + 1))‖ₑ
                  ∂gaussianReal 0 1) =
                fun ω ↦ ‖G_mom * (cxCondVar t (S n) f (W ω) l B i) ^ (m + 1)‖ₑ from
              funext fun ω ↦ by
                have hv := cxCondVar_nonneg ht hVP.nonneg f (W ω) l B i
                rw [eNorm_one, one_mul, ← cxCondVar_def, hG_lin hv,
                  Real.eNorm_eq_ofReal (mul_nonneg hG_nn (pow_nonneg hv _))]]
            exact (hV_int.const_mul G_mom).2
          obtain ⟨h1, _, h3⟩ := integrable_and_integral_skMatrix_row_sum ht hVP hW hiR
            measurable_const (fun _ _ _ ↦ rfl)
            (c := fun r M ↦ f.eval (cxIter f M l (insert i B) r))
            (fun r _ ↦ f.continuous.measurable.comp (measurable_cxIter f l (insert i B) r))
            (fun r _ _ _ h ↦ congrArg f.eval (cxIter_congr_ne_of_mem f h
              (Finset.mem_insert_self i B) l r))
            (φ := fun x : ℝ ↦ x ^ (2 * (m + 1))) (continuous_pow (2 * (m + 1))).measurable hfin
          have hcx_pow : (fun ω ↦ (∑ r ∈ R, W ω i r *
              f.eval (cxIter f (W ω) l (insert i B) r)) ^ (2 * (m + 1))) =
              fun ω ↦ (cxIter f (W ω) (l + 1) B i) ^ (2 * (m + 1)) :=
            funext fun ω ↦ by rw [← cxIter_succ_of_notMem f (W ω) l hi]
          have hcond_eq : (fun ω ↦ ∫ ξ : ℝ, (Real.sqrt (t * ∑ r ∈ R, S n i r *
                (f.eval (cxIter f (W ω) l (insert i B) r)) ^ 2) * ξ) ^ (2 * (m + 1))
                ∂gaussianReal 0 1) =
              fun ω ↦ G_mom * (cxCondVar t (S n) f (W ω) l B i) ^ (m + 1) :=
            funext fun ω ↦ by
              rw [← cxCondVar_def,
                funext (hpow_eq (cxCondVar_nonneg ht hVP.nonneg f (W ω) l B i)),
                integral_const_mul, mul_comm]
          have h1' : Integrable (fun ω ↦ (cxIter f (W ω) (l + 1) B i) ^ (2 * (m + 1))) P := by
            simpa only [one_mul, hcx_pow] using h1
          have h3' : ∫ ω, (cxIter f (W ω) (l + 1) B i) ^ (2 * (m + 1)) ∂P =
              ∫ ω, G_mom * (cxCondVar t (S n) f (W ω) l B i) ^ (m + 1) ∂P := by
            simpa only [one_mul, hcx_pow, hcond_eq] using h3
          refine ⟨h1', ?_⟩
          rw [h3', integral_const_mul]
          exact mul_le_mul_of_nonneg_left hV_le hG_nn

/-- Uniform integrability and moment bound for any pseudo-Lipschitz test function $\varphi \in
\mathrm{PL}$ applied to $\check{x}^l_{(B), i}$. -/
theorem exists_integral_pl_cxIter_le
    {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {K : ℕ → ℝ} {Cs t : ℝ}
    (hK : SatisfiesAssK S K Cs) (ht : 0 ≤ t)
    (f : Polynomial ℝ) {φ : ℝ → ℝ} (hφ : IsPseudoLipschitz φ) (l : ℕ) :
    ∃ M > 0, ∀ (n : ℕ), 0 < n →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (W : Ω → Matrix (Fin n) (Fin n) ℝ),
        IsSKMatrix t (S n) P W → ∀ (B : Finset (Fin n)) (i : Fin n),
          Integrable (fun ω ↦ φ (cxIter f (W ω) l B i)) P ∧
            ∫ ω, |φ (cxIter f (W ω) l B i)| ∂P ≤ M := by
  obtain ⟨Bφ, hBφ, d, _, hbd⟩ := hφ.exists_bound
  obtain ⟨Md, _, hMd⟩ := exists_integral_cxIter_even_pow_le hK ht f l d
  refine ⟨Bφ * (2 + Md) + 1, by positivity, fun n hn Ω _ P W hW B i ↦ ?_⟩
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  obtain ⟨hint_even, hle_even⟩ := hMd n hn P W hW B i
  have hdom : Integrable (fun ω ↦ Bφ * (2 + (cxIter f (W ω) l B i) ^ (2 * d))) P :=
    ((integrable_const 2).add hint_even).const_mul Bφ
  have hpt : ∀ x : ℝ, |φ x| ≤ Bφ * (2 + x ^ (2 * d)) := fun x ↦ by
    have hpow : |x| ^ d ≤ 1 + x ^ (2 * d) := by
      rw [← (by rw [pow_mul, sq_abs, ← pow_mul] : |x| ^ (2 * d) = x ^ (2 * d))]
      rcases le_total |x| 1 with h1 | h1
      · linarith [pow_le_one₀ (abs_nonneg x) h1 (n := d), pow_nonneg (abs_nonneg x) (2 * d)]
      · linarith [pow_le_pow_right₀ h1 (by omega : d ≤ 2 * d)]
    exact (hbd x).trans (mul_le_mul_of_nonneg_left (by linarith) hBφ.le)
  have hint_φ : Integrable (fun ω ↦ φ (cxIter f (W ω) l B i)) P :=
    hdom.mono' ((hφ.measurable.comp (measurable_cxIter f l B i)).comp_aemeasurable
      hW.aemeasurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ ↦ by rw [Real.norm_eq_abs]; exact hpt _)
  refine ⟨hint_φ, (integral_mono hint_φ.abs hdom fun _ ↦ hpt _).trans ?_⟩
  rw [integral_const_mul, integral_add (integrable_const 2) hint_even, integral_const,
    probReal_univ, one_smul]; nlinarith

/-- Uniform integrability and moment bound for powers of the conditional variance
`cxCondVar t (S n) f (W ω) l B i`. -/
theorem exists_integral_cxCondVar_pow_le
    {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {K : ℕ → ℝ} {Cs t : ℝ}
    (hK : SatisfiesAssK S K Cs) (ht : 0 ≤ t) (f : Polynomial ℝ) (l m : ℕ) :
    ∃ M ≥ 0, ∀ (n : ℕ), 0 < n →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (W : Ω → Matrix (Fin n) (Fin n) ℝ),
        IsSKMatrix t (S n) P W → ∀ (B : Finset (Fin n)) (i : Fin n),
          Integrable (fun ω ↦ (cxCondVar t (S n) f (W ω) l B i) ^ m) P ∧
            ∫ ω, (cxCondVar t (S n) f (W ω) l B i) ^ m ∂P ≤ M := by
  rcases m with _ | m
  · refine ⟨1, zero_le_one, fun n _ Ω _ P W hW B i ↦ ?_⟩
    have : IsProbabilityMeasure P := hW.isProbabilityMeasure; simp
  · obtain ⟨M_f, hMf0, hMf⟩ :=
      exists_integral_pl_cxIter_le hK ht f ((Polynomial.isPseudoLipschitz f).pow (2 * (m + 1))) l
    have hcRow_nn : 0 ≤ cRow S := hK.cRow_nonneg
    refine ⟨(t * cRow S) ^ (m + 1) * M_f, by positivity, fun n hn Ω _ P W hW B i ↦ ?_⟩
    exact cxCondVar_pow_succ_bound hK ht f l m hn hW hMf0.le B i
      (g := fun r ω ↦ (f.eval (cxIter f (W ω) l (insert i B) r)) ^ (2 * (m + 1)))
      (fun _ _ _ ↦ le_rfl) (fun r _ ↦ ⟨(hMf n hn P W hW (insert i B) r).1,
        (le_abs_self _).trans (abs_integral_le_integral_abs.trans
          (hMf n hn P W hW (insert i B) r).2)⟩)

/-- Uniform $L^b$ moment bound on $\check{x}^l_{(B), i}$ across all $n > 0$, cavity sets $B$, and
indices $i$. -/
theorem exists_integral_abs_cxIter_rpow_le
    {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {K : ℕ → ℝ} {Cs t : ℝ}
    (hK : SatisfiesAssK S K Cs) (ht : 0 ≤ t) (f : Polynomial ℝ) (l : ℕ) {b : ℝ} (hb : 0 < b) :
    ∃ M > 0, ∀ (n : ℕ), 0 < n →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (W : Ω → Matrix (Fin n) (Fin n) ℝ),
        IsSKMatrix t (S n) P W → ∀ (B : Finset (Fin n)) (i : Fin n),
          Integrable (fun ω ↦ |cxIter f (W ω) l B i| ^ b) P ∧
            ∫ ω, |cxIter f (W ω) l B i| ^ b ∂P ≤ M := by
  let m : ℕ := Nat.ceil b + 1
  have hbm : b ≤ (2 * m : ℕ) := by
    dsimp only [m]; push_cast
    linarith [Nat.le_ceil b, (Nat.cast_nonneg (Nat.ceil b) : (0 : ℝ) ≤ Nat.ceil b)]
  obtain ⟨Mm, _, hMm⟩ := exists_integral_cxIter_even_pow_le hK ht f l m
  refine ⟨1 + Mm, by positivity, fun n hn Ω _ P W hW B i ↦ ?_⟩
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  obtain ⟨hint_even, hle_even⟩ := hMm n hn P W hW B i
  have hdom : Integrable (fun ω ↦ 1 + (cxIter f (W ω) l B i) ^ (2 * m)) P :=
    (integrable_const 1).add hint_even
  have hpt : ∀ x : ℝ, |x| ^ b ≤ 1 + x ^ (2 * m) := fun x ↦ by
    rw [← (by rw [pow_mul, sq_abs, ← pow_mul] : |x| ^ (2 * m) = x ^ (2 * m))]
    exact rpow_le_one_add_pow (abs_nonneg x) hb.le hbm
  have hint_b : Integrable (fun ω ↦ |cxIter f (W ω) l B i| ^ b) P :=
    hdom.mono' (((continuous_abs.rpow_const fun _ ↦ Or.inr hb.le).measurable.comp
      (measurable_cxIter f l B i)).comp_aemeasurable hW.aemeasurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]; exact hpt _)
  refine ⟨hint_b, (integral_mono hint_b hdom fun _ ↦ hpt _).trans ?_⟩
  rw [integral_add (integrable_const 1) hint_even, integral_const, probReal_univ, one_smul]
  linarith

/-- Uniform $L^b$ moment boundedness (Equation (19), `arxiv.tex`, lines 1326--1330) of
$\check{x}^{(n), l}_{(A_l^{(n)}), i}$ across $n > 0$, sets $A_l^{(n)}$ of size $k - l$, and
$i \in [n]$. -/
theorem prop_AMP1_moment
    {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {K : ℕ → ℝ} {Cs t : ℝ}
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {W : ∀ n, Ω n → Matrix (Fin n) (Fin n) ℝ}
    (hK : SatisfiesAssK S K Cs) (ht : 0 ≤ t) (hW : IsSKMatrixSeq t S P W)
    (f : Polynomial ℝ) (k l : ℕ) {b : ℝ} (hb : 0 < b) :
    BddAbove (Set.range fun n : {n : ℕ // 0 < n} ↦
      ⨆ (A : {A : Finset (Fin n.1) // A.card = k - l}) (i : Fin n.1),
        ∫ ω, |cxIter f (W n.1 ω) l A.1 i| ^ b ∂(P n.1)) := by
  rw [isSKMatrixSeq_def] at hW
  obtain ⟨M, hM, hbd⟩ := exists_integral_abs_cxIter_rpow_le hK ht f l hb
  refine ⟨M, ?_⟩; rintro _ ⟨n, rfl⟩
  exact Real.iSup_le (fun A ↦ Real.iSup_le (fun i ↦
    (hbd n.1 n.2 (P n.1) (W n.1) (hW n.1 n.2) A.1 i).2) hM.le) hM.le

/-! ### Gaussian pseudo-Lipschitz continuity, `cqIter` bounds, and 2D row conditioning -/

private lemma sqrt_pow_le_one_add_pow {v : ℝ} (hv : 0 ≤ v) (d : ℕ) :
    Real.sqrt v ^ d ≤ 1 + v ^ d := by
  rcases le_total v 1 with hv1 | hv1
  · linarith [pow_le_one₀ (Real.sqrt_nonneg v) (by simpa using Real.sqrt_le_sqrt hv1) (n := d),
      pow_nonneg hv d]
  · have hs1 : 1 ≤ Real.sqrt v := by simpa using Real.sqrt_le_sqrt hv1
    have hle : Real.sqrt v ≤ v := by
      nlinarith [Real.sq_sqrt hv, mul_le_mul_of_nonneg_left hs1 (Real.sqrt_nonneg v)]
    linarith [pow_le_pow_left₀ (Real.sqrt_nonneg v) hle d]

theorem exists_gauss_pl_bound {φ : ℝ → ℝ} (hφ : IsPseudoLipschitz φ) :
    ∃ C > 0, ∃ d : ℕ, 0 < d ∧ ∀ {v : ℝ}, 0 ≤ v →
      Integrable (fun ξ : ℝ ↦ φ (Real.sqrt v * ξ)) (gaussianReal 0 1) ∧
        (∫⁻ ξ, ‖φ (Real.sqrt v * ξ)‖ₑ ∂gaussianReal 0 1) ≤ ENNReal.ofReal (C * (1 + v ^ d)) ∧
        |∫ ξ, φ (Real.sqrt v * ξ) ∂gaussianReal 0 1| ≤ C * (1 + v ^ d) := by
  obtain ⟨Bφ, hBφ, d, hd, hbd⟩ := hφ.exists_bound
  let G_d : ℝ := ∫ ξ, |ξ| ^ d ∂gaussianReal 0 1
  have hGd_nn : 0 ≤ G_d := integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) _
  let C : ℝ := Bφ * (1 + G_d) + 1
  refine ⟨C, by positivity, d, hd, fun {v} hv ↦ ?_⟩
  have hsqrt_pow := sqrt_pow_le_one_add_pow hv d
  have hpt : ∀ ξ : ℝ, |φ (Real.sqrt v * ξ)| ≤ Bφ * (1 + (1 + v ^ d) * |ξ| ^ d) := fun ξ ↦
    (hbd _).trans (by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg v), mul_pow]
      exact mul_le_mul_of_nonneg_left
        (by linarith [mul_le_mul_of_nonneg_right hsqrt_pow (pow_nonneg (abs_nonneg ξ) d)]) hBφ.le)
  have hdom : Integrable (fun ξ : ℝ ↦ Bφ * (1 + (1 + v ^ d) * |ξ| ^ d)) (gaussianReal 0 1) :=
    ((integrable_const 1).add ((integrable_abs_pow_gaussianReal 0 1 d).const_mul _)).const_mul Bφ
  have hdom_int : ∫ ξ, Bφ * (1 + (1 + v ^ d) * |ξ| ^ d) ∂gaussianReal 0 1 ≤ C * (1 + v ^ d) := by
    rw [integral_const_mul, integral_add (integrable_const 1)
      ((integrable_abs_pow_gaussianReal 0 1 d).const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul]
    dsimp [C, G_d]; nlinarith [pow_nonneg hv d]
  have hint_φ : Integrable (fun ξ : ℝ ↦ φ (Real.sqrt v * ξ)) (gaussianReal 0 1) :=
    hdom.mono' (hφ.measurable.comp (measurable_const_mul _)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ ↦ by rw [Real.norm_eq_abs]; exact hpt ξ)
  have hlin : (∫⁻ ξ, ‖φ (Real.sqrt v * ξ)‖ₑ ∂gaussianReal 0 1) ≤
      ENNReal.ofReal (C * (1 + v ^ d)) :=
    (lintegral_mono fun ξ ↦ Real.eNorm_eq_ofReal_abs _ ▸ ENNReal.ofReal_le_ofReal (hpt ξ)).trans
      ((ofReal_integral_eq_lintegral_ofReal hdom
        (Filter.Eventually.of_forall fun _ ↦ by positivity)).symm.le.trans
        (ENNReal.ofReal_le_ofReal hdom_int))
  exact ⟨hint_φ, hlin, abs_integral_le_integral_abs.trans
    ((integral_mono hint_φ.abs hdom hpt).trans hdom_int)⟩

theorem exists_gauss_pl_sub_le {φ : ℝ → ℝ} (hφ : IsPseudoLipschitz φ) :
    ∃ C > 0, ∃ a : ℕ, 0 < a ∧ ∀ {u v : ℝ}, 0 ≤ u → 0 ≤ v →
      |∫ ξ, φ (Real.sqrt u * ξ) ∂gaussianReal 0 1 -
          ∫ ξ, φ (Real.sqrt v * ξ) ∂gaussianReal 0 1| ≤
        C * |Real.sqrt u - Real.sqrt v| * (1 + u ^ a + v ^ a) := by
  obtain ⟨_, Cφ, hCφ, a, ha, hlip⟩ := isPseudoLipschitz_iff.mp hφ
  obtain ⟨_, _, _, _, hgauss⟩ := exists_gauss_pl_bound hφ
  have hdom_ξ : Integrable (fun ξ : ℝ ↦ |ξ| ^ 1 + 2 * |ξ| ^ (a + 1)) (gaussianReal 0 1) :=
    (integrable_abs_pow_gaussianReal 0 1 1).add
      ((integrable_abs_pow_gaussianReal 0 1 (a + 1)).const_mul 2)
  let G_ξ : ℝ := ∫ ξ, (|ξ| ^ 1 + 2 * |ξ| ^ (a + 1)) ∂gaussianReal 0 1
  have hGξ_nn : 0 ≤ G_ξ := integral_nonneg fun _ ↦ by positivity
  refine ⟨Cφ * G_ξ + 1, by positivity, a, ha, fun {u v} hu hv ↦ ?_⟩
  let K_uv : ℝ := Cφ * |Real.sqrt u - Real.sqrt v| * (1 + u ^ a + v ^ a)
  have hpt : ∀ ξ : ℝ, |φ (Real.sqrt u * ξ) - φ (Real.sqrt v * ξ)| ≤
      K_uv * (|ξ| ^ 1 + 2 * |ξ| ^ (a + 1)) := fun ξ ↦ by
    have hpow_u : |Real.sqrt u * ξ| ^ a ≤ (1 + u ^ a) * |ξ| ^ a := by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg u), mul_pow]
      exact mul_le_mul_of_nonneg_right
        (sqrt_pow_le_one_add_pow hu a) (pow_nonneg (abs_nonneg ξ) a)
    have hpow_v : |Real.sqrt v * ξ| ^ a ≤ (1 + v ^ a) * |ξ| ^ a := by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg v), mul_pow]
      exact mul_le_mul_of_nonneg_right
        (sqrt_pow_le_one_add_pow hv a) (pow_nonneg (abs_nonneg ξ) a)
    have halg : |ξ| * (1 + |Real.sqrt u * ξ| ^ a + |Real.sqrt v * ξ| ^ a) ≤
        (1 + u ^ a + v ^ a) * (|ξ| ^ 1 + 2 * |ξ| ^ (a + 1)) := by
      have h1 := mul_le_mul_of_nonneg_left (by linarith :
        1 + |Real.sqrt u * ξ| ^ a + |Real.sqrt v * ξ| ^ a ≤
          1 + (1 + u ^ a) * |ξ| ^ a + (1 + v ^ a) * |ξ| ^ a) (abs_nonneg ξ)
      have h2 : |ξ| * (1 + (1 + u ^ a) * |ξ| ^ a + (1 + v ^ a) * |ξ| ^ a) =
          |ξ| ^ 1 + (2 + u ^ a + v ^ a) * |ξ| ^ (a + 1) := by
        rw [show |ξ| ^ (a + 1) = |ξ| * |ξ| ^ a from pow_succ' _ _]; ring
      nlinarith [pow_nonneg hu a, pow_nonneg hv a,
        abs_nonneg ξ, pow_nonneg (abs_nonneg ξ) (a + 1)]
    calc |φ (Real.sqrt u * ξ) - φ (Real.sqrt v * ξ)|
        ≤ Cφ * |Real.sqrt u * ξ - Real.sqrt v * ξ| *
            (1 + |Real.sqrt u * ξ| ^ a + |Real.sqrt v * ξ| ^ a) := hlip _ _
      _ = Cφ * |Real.sqrt u - Real.sqrt v| *
            (|ξ| * (1 + |Real.sqrt u * ξ| ^ a + |Real.sqrt v * ξ| ^ a)) := by
          rw [show Real.sqrt u * ξ - Real.sqrt v * ξ = (Real.sqrt u - Real.sqrt v) * ξ by ring,
            abs_mul]; ring
      _ ≤ K_uv * (|ξ| ^ 1 + 2 * |ξ| ^ (a + 1)) := by
          dsimp [K_uv]
          nlinarith [mul_le_mul_of_nonneg_left halg (mul_nonneg hCφ.le (abs_nonneg
            (Real.sqrt u - Real.sqrt v)))]
  rw [← integral_sub (hgauss hu).1 (hgauss hv).1]
  refine (abs_integral_le_integral_abs.trans
    ((integral_mono ((hgauss hu).1.sub (hgauss hv).1).abs (hdom_ξ.const_mul K_uv) hpt).trans
      (integral_const_mul K_uv _).le)).trans ?_
  dsimp [K_uv]
  have hnn : 0 ≤ |Real.sqrt u - Real.sqrt v| * (1 + u ^ a + v ^ a) := by
    have := pow_nonneg hu a; have := pow_nonneg hv a; positivity
  nlinarith

/-- Uniform nonnegativity and upper bound on `cqIter t (S n) f l i` across all $n > 0$ and
$i \in [n]$ under Assumption 1 and $t \ge 0$. -/
theorem exists_cqIter_le
    {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {K : ℕ → ℝ} {Cs t : ℝ}
    (hK : SatisfiesAssK S K Cs) (ht : 0 ≤ t) (f : Polynomial ℝ) (l : ℕ) :
    ∃ Q ≥ 0, ∀ (n : ℕ), 0 < n → ∀ i : Fin n,
      0 ≤ cqIter t (S n) f l i ∧ cqIter t (S n) f l i ≤ Q := by
  obtain ⟨C, hC, d, _, hbd⟩ := exists_gauss_pl_bound (Polynomial.isPseudoLipschitz f).sq
  induction l with
  | zero => exact ⟨0, le_rfl, fun _ _ i ↦ by simp⟩
  | succ l ih =>
      obtain ⟨Q, hQ0, hQ⟩ := ih
      have hcRow : 0 ≤ cRow S := hK.cRow_nonneg
      refine ⟨t * cRow S * (C * (1 + Q ^ d)), by positivity, fun n hn i ↦ ?_⟩
      have hVP := hK.isVarianceProfile hn
      refine ⟨cqIter_nonneg ht hVP.nonneg f (l + 1) i, ?_⟩
      rw [cqIter_succ, cqIterStep_apply]
      have hrow : ∑ j : Fin n, S n i j ≤ cRow S :=
        (sum_row_le_rowSumNorm_of_nonneg hVP.nonneg i).trans (hK.rowSumNorm_le_cRow hn)
      have hterm : ∀ j : Fin n,
          ∫ ξ, (f.eval (Real.sqrt (cqIter t (S n) f l j) * ξ)) ^ 2 ∂gaussianReal 0 1 ≤
            C * (1 + Q ^ d) := fun j ↦ by
        obtain ⟨hq0, hqQ⟩ := hQ n hn j
        calc ∫ ξ, (f.eval (Real.sqrt (cqIter t (S n) f l j) * ξ)) ^ 2 ∂gaussianReal 0 1
            ≤ |∫ ξ, (f.eval (Real.sqrt (cqIter t (S n) f l j) * ξ)) ^ 2 ∂gaussianReal 0 1| :=
              le_abs_self _
          _ ≤ C * (1 + (cqIter t (S n) f l j) ^ d) := (hbd hq0).2.2
          _ ≤ C * (1 + Q ^ d) := by gcongr
      calc t * ∑ j : Fin n, S n i j *
              ∫ ξ, (f.eval (Real.sqrt (cqIter t (S n) f l j) * ξ)) ^ 2 ∂gaussianReal 0 1
          ≤ t * ∑ j : Fin n, S n i j * (C * (1 + Q ^ d)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_left (hterm j) (hVP.nonneg i j)) ht
        _ = t * (∑ j : Fin n, S n i j) * (C * (1 + Q ^ d)) := by
            rw [← Finset.sum_mul]; ring
        _ ≤ t * cRow S * (C * (1 + Q ^ d)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrow ht) (by positivity)

theorem integrable_sq_one_add_cxCondVar_pow
    {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {K : ℕ → ℝ} {Cs t : ℝ}
    (hK : SatisfiesAssK S K Cs) (ht : 0 ≤ t) {n : ℕ} (hn : 0 < n)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Ω → Matrix (Fin n) (Fin n) ℝ} (hW : IsSKMatrix t (S n) P W)
    (f : Polynomial ℝ) (l d : ℕ) (C : ℝ) (B : Finset (Fin n)) (i : Fin n) :
    Integrable (fun ω ↦ (C * (1 + (cxCondVar t (S n) f (W ω) l B i) ^ d)) ^ 2) P := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  obtain ⟨hVd, _⟩ := (exists_integral_cxCondVar_pow_le hK ht f l d).choose_spec.2 n hn P W hW B i
  obtain ⟨hV2d, _⟩ :=
    (exists_integral_cxCondVar_pow_le hK ht f l (2 * d)).choose_spec.2 n hn P W hW B i
  have hint := ((integrable_const 1).add ((hVd.const_mul 2).add hV2d)).const_mul (C ^ 2)
  exact (show (fun ω ↦ C ^ 2 * (1 + (2 * (cxCondVar t (S n) f (W ω) l B i) ^ d +
      (cxCondVar t (S n) f (W ω) l B i) ^ (2 * d)))) =
      fun ω ↦ (C * (1 + (cxCondVar t (S n) f (W ω) l B i) ^ d)) ^ 2 from
    funext fun _ ↦ by rw [pow_mul]; ring) ▸ hint

/-- Conditional 1D Gaussian expectation for $\psi(W)\,\varphi(\check{x}^{l+1}_{(B), i})$ when
$\varphi \in \mathrm{PL}$, $i \notin B$, and $\psi$ does not depend on entries incident to $i$. -/
theorem integral_skMatrix_mul_pl_cxIter_succ
    {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {K : ℕ → ℝ} {Cs t : ℝ}
    (hK : SatisfiesAssK S K Cs) (ht : 0 ≤ t)
    {n : ℕ} (hn : 0 < n) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Ω → Matrix (Fin n) (Fin n) ℝ} (hW : IsSKMatrix t (S n) P W)
    (f : Polynomial ℝ) {φ : ℝ → ℝ} (hφ : IsPseudoLipschitz φ)
    (l : ℕ) {B : Finset (Fin n)} {i : Fin n} (hi : i ∉ B)
    {ψ : Matrix (Fin n) (Fin n) ℝ → ℝ} (hψ_m : Measurable ψ)
    (hψ_off : ∀ W₁ W₂, (∀ a b, a ≠ i → b ≠ i → W₁ a b = W₂ a b) → ψ W₁ = ψ W₂)
    (hψ_sq : Integrable (fun ω ↦ (ψ (W ω)) ^ 2) P) :
    Integrable (fun ω ↦ ψ (W ω) * φ (cxIter f (W ω) (l + 1) B i)) P ∧
      Integrable (fun ω ↦ ψ (W ω) *
        ∫ ξ, φ (Real.sqrt (cxCondVar t (S n) f (W ω) l B i) * ξ) ∂gaussianReal 0 1) P ∧
      ∫ ω, ψ (W ω) * φ (cxIter f (W ω) (l + 1) B i) ∂P =
        ∫ ω, ψ (W ω) *
          (∫ ξ, φ (Real.sqrt (cxCondVar t (S n) f (W ω) l B i) * ξ) ∂gaussianReal 0 1) ∂P := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hVP := hK.isVarianceProfile hn
  obtain ⟨C, _, d, _, hg_bd⟩ := exists_gauss_pl_bound hφ
  have hV_sq := integrable_sq_one_add_cxCondVar_pow hK ht hn hW f l d C B i
  have hψ_abs_m : AEStronglyMeasurable (fun ω ↦ |ψ (W ω)|) P :=
    ((continuous_abs.measurable.comp hψ_m).comp_aemeasurable
      hW.aemeasurable).aestronglyMeasurable
  have hV_m : AEStronglyMeasurable
      (fun ω ↦ C * (1 + (cxCondVar t (S n) f (W ω) l B i) ^ d)) P :=
    ((measurable_const.add ((measurable_cxCondVar t (S n) f l B i).pow_const d)).const_mul
      C).comp_aemeasurable hW.aemeasurable |>.aestronglyMeasurable
  have hψ_abs_sq : Integrable (fun ω ↦ |ψ (W ω)| ^ 2) P :=
    (funext fun ω ↦ (sq_abs (ψ (W ω))).symm) ▸ hψ_sq
  obtain ⟨hdom, _⟩ := integrable_and_abs_integral_mul_le hψ_abs_m hV_m hψ_abs_sq hV_sq
  let R := Finset.univ.filter (· ∉ insert i B)
  have hiR : i ∉ R := by simp [R]
  have hfin : ∫⁻ ω, ‖ψ (W ω)‖ₑ *
      (∫⁻ ξ, ‖φ (Real.sqrt (t * ∑ r ∈ R, S n i r *
        (f.eval (cxIter f (W ω) l (insert i B) r)) ^ 2) * ξ)‖ₑ ∂gaussianReal 0 1) ∂P < ⊤ := by
    refine lt_of_le_of_lt (lintegral_mono fun ω ↦ ?_) hdom.2
    have hv := cxCondVar_nonneg ht hVP.nonneg f (W ω) l B i
    have hnn : 0 ≤ C * (1 + (cxCondVar t (S n) f (W ω) l B i) ^ d) := by
      have := pow_nonneg hv d; positivity
    change ‖ψ (W ω)‖ₑ * ∫⁻ ξ, ‖φ (Real.sqrt (cxCondVar t (S n) f (W ω) l B i) * ξ)‖ₑ
        ∂gaussianReal 0 1 ≤
      ‖|ψ (W ω)| * (C * (1 + (cxCondVar t (S n) f (W ω) l B i) ^ d))‖ₑ
    rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal (mul_nonneg (abs_nonneg _) hnn),
      ENNReal.ofReal_mul (abs_nonneg _)]
    gcongr; exact (hg_bd hv).2.1
  obtain ⟨h1, h2, h3⟩ := integrable_and_integral_skMatrix_row_sum ht hVP hW hiR hψ_m hψ_off
    (c := fun r M ↦ f.eval (cxIter f M l (insert i B) r))
    (fun r _ ↦ f.continuous.measurable.comp (measurable_cxIter f l (insert i B) r))
    (fun r _ _ _ h ↦
      congrArg f.eval (cxIter_congr_ne_of_mem f h (Finset.mem_insert_self i B) l r))
    hφ.measurable hfin
  have hcx_eq : (fun ω ↦ ψ (W ω) * φ (∑ r ∈ R, W ω i r *
      f.eval (cxIter f (W ω) l (insert i B) r))) =
      fun ω ↦ ψ (W ω) * φ (cxIter f (W ω) (l + 1) B i) :=
    funext fun ω ↦ by rw [← cxIter_succ_of_notMem f (W ω) l hi]
  have hcv_eq : (fun ω ↦ ψ (W ω) * ∫ ξ, φ (Real.sqrt (t * ∑ r ∈ R, S n i r *
        (f.eval (cxIter f (W ω) l (insert i B) r)) ^ 2) * ξ) ∂gaussianReal 0 1) =
      fun ω ↦ ψ (W ω) * ∫ ξ, φ (Real.sqrt (cxCondVar t (S n) f (W ω) l B i) * ξ)
        ∂gaussianReal 0 1 :=
    funext fun ω ↦ by rw [← cxCondVar_def]
  rw [hcx_eq] at h1 h3
  rw [hcv_eq] at h2 h3
  exact ⟨h1, h2, h3⟩

/-- Conditional 2D Gaussian product identity for
$\varphi_1(\check{x}^{l+1}_{(B \cup \{j\}), i})\,\varphi_2(\check{x}^{l+1}_{(B \cup \{i\}), j})$
when $i \neq j$ and $i, j \notin B$. -/
theorem integral_skMatrix_two_cxIter_succ_mul
    {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {K : ℕ → ℝ} {Cs t : ℝ}
    (hK : SatisfiesAssK S K Cs) (ht : 0 ≤ t)
    {n : ℕ} (hn : 0 < n) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Ω → Matrix (Fin n) (Fin n) ℝ} (hW : IsSKMatrix t (S n) P W)
    (f : Polynomial ℝ) {φ₁ φ₂ : ℝ → ℝ} (hφ₁ : IsPseudoLipschitz φ₁) (hφ₂ : IsPseudoLipschitz φ₂)
    (l : ℕ) {B : Finset (Fin n)} {i j : Fin n} (hi : i ∉ B) (hj : j ∉ B) (hij : i ≠ j) :
    ∫ ω, φ₁ (cxIter f (W ω) (l + 1) (insert j B) i) *
        φ₂ (cxIter f (W ω) (l + 1) (insert i B) j) ∂P =
      ∫ ω, (∫ ξ, φ₁ (Real.sqrt (cxCondVar t (S n) f (W ω) l (insert j B) i) * ξ)
          ∂gaussianReal 0 1) *
        (∫ ξ, φ₂ (Real.sqrt (cxCondVar t (S n) f (W ω) l (insert i B) j) * ξ)
          ∂gaussianReal 0 1) ∂P := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hVP := hK.isVarianceProfile hn
  have hi_not : i ∉ insert j B := by simp [hi, hij]
  have hj_not : j ∉ insert i B := by simp [hj, hij.symm]
  obtain ⟨_, _, hstep₁⟩ := integral_skMatrix_mul_pl_cxIter_succ hK ht hn hW f hφ₁ l hi_not
    (ψ := fun M ↦ φ₂ (cxIter f M (l + 1) (insert i B) j))
    (hφ₂.measurable.comp (measurable_cxIter f (l + 1) (insert i B) j))
    (fun _ _ h ↦ congrArg φ₂ (cxIter_congr_ne_of_mem f h (Finset.mem_insert_self i B) (l + 1) j))
    ((exists_integral_pl_cxIter_le hK ht f hφ₂.sq (l + 1)).choose_spec.2 n hn P W hW
      (insert i B) j).1
  let g₁ : ℝ → ℝ := fun v ↦ ∫ ξ, φ₁ (Real.sqrt v * ξ) ∂gaussianReal 0 1
  have hg₁_m : Measurable g₁ :=
    (StronglyMeasurable.integral_prod_right'
      (hφ₁.measurable.comp ((Real.continuous_sqrt.measurable.comp measurable_fst).mul
        measurable_snd)).stronglyMeasurable).measurable
  obtain ⟨C₁, _, d₁, _, hg₁_bd⟩ := exists_gauss_pl_bound hφ₁
  have hg₁_sq : Integrable (fun ω ↦ (g₁ (cxCondVar t (S n) f (W ω) l (insert j B) i)) ^ 2) P :=
    (integrable_sq_one_add_cxCondVar_pow hK ht hn hW f l d₁ C₁ (insert j B) i).mono'
      (((hg₁_m.comp (measurable_cxCondVar t (S n) f l (insert j B) i)).pow_const
        2).comp_aemeasurable hW.aemeasurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (hg₁_bd (cxCondVar_nonneg ht hVP.nonneg f (W ω) l (insert j B) i)).2.2 2)
  obtain ⟨_, _, hstep₂⟩ := integral_skMatrix_mul_pl_cxIter_succ hK ht hn hW f hφ₂ l hj_not
    (ψ := fun M ↦ g₁ (cxCondVar t (S n) f M l (insert j B) i))
    (hg₁_m.comp (measurable_cxCondVar t (S n) f l (insert j B) i))
    (fun _ _ h ↦ congrArg g₁
      (cxCondVar_congr_ne_of_mem t (S n) f h (Finset.mem_insert_self j B) l i))
    hg₁_sq
  calc ∫ ω, φ₁ (cxIter f (W ω) (l + 1) (insert j B) i) *
          φ₂ (cxIter f (W ω) (l + 1) (insert i B) j) ∂P
      = ∫ ω, φ₂ (cxIter f (W ω) (l + 1) (insert i B) j) *
          φ₁ (cxIter f (W ω) (l + 1) (insert j B) i) ∂P :=
        integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
    _ = ∫ ω, g₁ (cxCondVar t (S n) f (W ω) l (insert j B) i) *
          φ₂ (cxIter f (W ω) (l + 1) (insert i B) j) ∂P := by
        rw [hstep₁]; exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
    _ = ∫ ω, (∫ ξ, φ₁ (Real.sqrt (cxCondVar t (S n) f (W ω) l (insert j B) i) * ξ)
            ∂gaussianReal 0 1) *
          (∫ ξ, φ₂ (Real.sqrt (cxCondVar t (S n) f (W ω) l (insert i B) j) * ξ)
            ∂gaussianReal 0 1) ∂P := hstep₂

end Papers.arxiv_2604_25535
