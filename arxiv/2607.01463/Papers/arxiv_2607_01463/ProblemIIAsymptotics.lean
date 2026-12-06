module

public import PaperLib.Analysis.Asymptotics.EulerMaclaurin
public import PaperLib.NumberTheory.Harmonic.BernoulliAsymptotics
public import Papers.arxiv_2607_01463.CdConstant
public import Papers.arxiv_2607_01463.ProblemIIExpansion
public import Papers.arxiv_2607_01463.ProblemIIModel

/-!
# Full Asymptotic Expansion and Variance of Problem II Completion Time

Formalization of the all-orders asymptotic expansion, four-term expansion, $d = 3$ and $d = 1$
specializations, and second-order variance expansion of the Problem II completion time $T_{N,1}$
from Section 3, Section 5, and the Appendix of Doumas and Spektor (*Two Multi--Draw Coupon
Collector models with different retention rules*, `arXiv:2607.01463`).

## Main declarations

- **Zeroth Hadamard coefficient and $C_d$ identification**:
  `Papers.«arxiv-2607.01463».fullIIHCoeff_zero_eq_cdIntegrand`,
  `Papers.«arxiv-2607.01463».integral_fullIIHCoeff_zero_eq_cdConst`.
- **All-orders asymptotic expansion (`\label{thm:fullII}`)**:
  `Papers.«arxiv-2607.01463».integral_leastCollectedTime_full_asymptotic`.
- **Four-term expansion (`\label{result2}`), $d = 3$ (`\label{rem:d3}`), and $d = 1$
  (`\label{cor:d1}`)**:
  `Papers.«arxiv-2607.01463».fullIIAlpha_zero`,
  `Papers.«arxiv-2607.01463».fullIIAlpha_one`,
  `Papers.«arxiv-2607.01463».integral_fullIIHCoeff_one`,
  `Papers.«arxiv-2607.01463».fullIIU_zero`,
  `Papers.«arxiv-2607.01463».integral_leastCollectedTime_asymptotic_four_term`,
  `Papers.«arxiv-2607.01463».fullIIAlpha_three_two`,
  `Papers.«arxiv-2607.01463».fullIIU_three_one`,
  `Papers.«arxiv-2607.01463».integral_leastCollectedTime_asymptotic_three`,
  `Papers.«arxiv-2607.01463».integral_leastCollectedTime_one`,
  `Papers.«arxiv-2607.01463».integral_leastCollectedTime_one_asymptotic`.
- **Second-order variance expansion (`\label{thm:varII}`, `\label{varII}`)**:
  `Papers.«arxiv-2607.01463».variance_leastCollectedTime_asymptotic`.

## Source correspondence

- `d_CCP_03.tex`:
  - Section 3 & Appendix (`\label{thm:fullII}`, `\label{result2}`, `\label{99}`, `\label{102}`,
    `\label{rem:d3}`, `\label{cor:d1}`): all-orders asymptotic expansion of $\mathbb{E}[T_{N,1}]$,
    four-term closed form with $C_d$ and $D_d$, explicit $d = 3$ expansion, and $d = 1$ collapse.
  - Section 5 (`\label{thm:varII}`, `\label{varII}`): second-order asymptotic expansion
    $\mathrm{Var}[T_{N,1}] = \frac{\pi^2}{6}\frac{N^2}{d^2} - \frac{1}{d^2} N \log N + O(N)$.

## Formalization notes

None.
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Asymptotics ENNReal Nat Topology
namespace Papers.arxiv_2607_01463

private lemma sum_Icc_half_eq_sum_range (M : ℕ) (g : ℕ → ℝ) : (∑ r ∈ Finset.Icc 1 (M / 2), g r) =
      ∑ s ∈ Finset.range (M + 1), if 2 ≤ s ∧ s % 2 = 0 then g (s / 2) else 0 := by
  symm; rw [← Finset.sum_subset (s₁ := (Finset.Icc 1 (M / 2)).image (2 * ·))
    (fun x hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨r, hr, rfl⟩
      simp only [Finset.mem_Icc, Finset.mem_range] at hr ⊢; omega)
    (fun s hs hnot ↦ by
      simp only [Finset.mem_range, Finset.mem_image, Finset.mem_Icc, not_exists, not_and] at hs hnot
      exact ite_eq_right_iff.mpr fun ⟨h2, hmod⟩ ↦
        False.elim (hnot (s / 2) ⟨by omega, by omega⟩ (by omega))),
    Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
  refine Finset.sum_congr rfl fun r hr ↦ ?_; have := (Finset.mem_Icc.mp hr).1
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨by omega, by omega⟩ h),
    Nat.mul_div_cancel_left _ (by decide)]
private def prodFactor (d : ℕ) (x N : ℝ) : ℝ := ∏ r ∈ Finset.range d, (1 - x / (1 - (r : ℝ) / N))
private lemma exists_abs_bound_on_Icc {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, |f x| ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine ⟨max M 0, le_max_right _ _, fun x hx ↦ ?_⟩
  simpa only [Real.norm_eq_abs] using (hM x hx).trans (le_max_left _ _)
private noncomputable def smoothIccBound {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (k : ℕ) : ℝ :=
  Classical.choose (exists_abs_bound_on_Icc
    (hf.continuous_iteratedDeriv k (WithTop.coe_le_coe.mpr le_top)).continuousOn)
private lemma smoothIccBound_nonneg {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (k : ℕ) :
    0 ≤ smoothIccBound hf k := (Classical.choose_spec (exists_abs_bound_on_Icc
  (hf.continuous_iteratedDeriv k (WithTop.coe_le_coe.mpr le_top)).continuousOn)).1
private lemma abs_iteratedDeriv_le_smoothIccBound {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (k : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : |iteratedDeriv k f x| ≤ smoothIccBound hf k :=
  (Classical.choose_spec (exists_abs_bound_on_Icc
    (hf.continuous_iteratedDeriv k (WithTop.coe_le_coe.mpr le_top)).continuousOn)).2 x hx
private lemma one_sub_one_sub_pow_eq (d : ℕ) (x : ℝ) :
    1 - (1 - x) ^ d = x * fullIISCoeff d 0 x := by
  rw [fullIISCoeff_zero]; have h := geom_sum_mul (1 - x) d; rw [show 1 - x - 1 = -x by ring] at h
  linarith
private lemma abs_add3_le (a b c : ℝ) : |a + b + c| ≤ |a| + |b| + |c| := by
  linarith [abs_add_le (a + b) c, abs_add_le a b]
private lemma abs_add4_le (a b c d : ℝ) : |a + b + c + d| ≤ |a| + |b| + |c| + |d| := by
  linarith [abs_add3_le a b c, abs_add_le (a + b + c) d]
private lemma eqOn_Icc_of_Ioc {f g : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1))
    (hg : ContinuousOn g (Set.Icc 0 1)) (heq : Set.EqOn f g (Set.Ioc 0 1)) :
    Set.EqOn f g (Set.Icc 0 1) :=
  heq.of_subset_closure hf hg Set.Ioc_subset_Icc_self (by rw [closure_Ioc zero_ne_one])

/-! ### 3. Full Asymptotic Expansion of $\mathbb{E}[T_{N,1}]$ -/
private lemma iteratedDeriv_comp_div {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) {c : ℝ}
    (hc : c ≠ 0) :
    ∀ (r : ℕ) (y : ℝ), iteratedDeriv r (fun z ↦ f (z / c)) y = (c ^ r)⁻¹ * iteratedDeriv r f (y / c)
  | 0, y => by simp
  | r + 1, y => by
      rw [iteratedDeriv_succ, iteratedDeriv_succ,
        show iteratedDeriv r (fun z ↦ f (z / c)) = fun z ↦ (c ^ r)⁻¹ * iteratedDeriv r f (z / c)
          from funext (iteratedDeriv_comp_div hf hc r), deriv_const_mul_field]
      have hd2 := (hf.differentiable_iteratedDeriv r
        (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top r)) (y / c)).hasDerivAt
      rw [(hd2.comp y (by simpa [div_eq_mul_inv] using (hasDerivAt_id y).mul_const c⁻¹)).deriv,
        pow_succ, mul_inv]; ring
private lemma harmonic_cast_eq_sum_Icc (N : ℕ) :
    (harmonic N : ℝ) = ∑ j ∈ Finset.Icc 1 N, (j : ℝ)⁻¹ := by
  induction N with | zero => simp | succ n ih =>
    rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, ih,
      Finset.sum_Icc_succ_top (Nat.succ_pos n)]
private lemma harmonic_le_one_add_log {N : ℕ} (hN : 1 ≤ N) : (harmonic N : ℝ) ≤ 1 + Real.log N := by
  induction N with | zero => omega | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · simp
    · rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
      have hn1_pos : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
      have hlog : ((n + 1 : ℕ) : ℝ)⁻¹ ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := by
        rw [← Real.log_div hn1_pos.ne' hn_pos.ne',
          show ((n + 1 : ℕ) : ℝ)⁻¹ = 1 - (((n + 1 : ℕ) : ℝ) / (n : ℝ))⁻¹ by
            rw [inv_div]; push_cast; field_simp [hn1_pos.ne']; ring]
        exact Real.one_sub_inv_le_log_of_pos (div_pos hn1_pos hn_pos)
      push_cast at hlog ⊢; linarith [ih hn0]
private lemma phaseSuccessProb_eq_one_sub_prodFactor {N d j : ℕ} (hdN : d ≤ N) (hj1 : 1 ≤ j)
    (hjN : j ≤ N) : phaseSuccessProb N d j = 1 - prodFactor d ((j : ℝ) / (N : ℝ)) (N : ℝ) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega); rw [phaseSuccessProb_def]
  by_cases hdj : d ≤ N - j
  · rw [choose_sub_div_choose_eq_prod hjN hdN hdj]; dsimp only [prodFactor]; congr 1
    refine Finset.prod_congr rfl fun r hr ↦ ?_; have hrN : (N : ℝ) - (r : ℝ) ≠ 0 :=
      sub_ne_zero.mpr (by exact_mod_cast ((Finset.mem_range.mp hr).trans_le hdN).ne')
    field_simp [hN_pos.ne', hrN]
  · push Not at hdj; dsimp only [prodFactor]
    rw [Nat.choose_eq_zero_of_lt hdj, Nat.cast_zero, zero_div, sub_zero,
      Finset.prod_eq_zero (Finset.mem_range.mpr hdj) (by
        rw [show 1 - ((N - j : ℕ) : ℝ) / (N : ℝ) = (j : ℝ) / (N : ℝ) by
              rw [Nat.cast_sub hjN]; field_simp [hN_pos.ne']; ring,
          div_self (div_pos (Nat.cast_pos.mpr (by omega)) hN_pos).ne', sub_self]), sub_zero]
private noncomputable def emBernoulliTerm (d m r : ℕ) : ℝ :=
  (_root_.bernoulli (2 * r) : ℝ) / ((2 * r).factorial : ℝ) *
    (iteratedDeriv (2 * r - 1) (fullIIHCoeff d m) 1 -
      iteratedDeriv (2 * r - 1) (fullIIHCoeff d m) 0)
private noncomputable def emApprox (d m M N : ℕ) : ℝ :=
  (N : ℝ) * (∫ x in (0 : ℝ)..1, fullIIHCoeff d m x) +
    (fullIIHCoeff d m 1 - fullIIHCoeff d m 0) / 2 +
    ∑ r ∈ Finset.Icc 1 (M / 2), emBernoulliTerm d m r * ((N : ℝ) ^ (2 * r - 1))⁻¹
private lemma abs_sum_Icc_fullIIHCoeff_sub_le {d : ℕ} (hd : 1 ≤ d) (m M : ℕ) (hM : 1 ≤ M) {N : ℕ}
    (hN : 1 ≤ N) :
    |(∑ k ∈ Finset.Icc 1 N, fullIIHCoeff d m ((k : ℝ) / (N : ℝ))) - emApprox d m M N| ≤
      (Asymptotics.bernoulliPolyBound M / (M.factorial : ℝ)) *
        smoothIccBound (contDiff_fullIIHCoeff hd m) M * ((N : ℝ) ^ (M - 1))⁻¹ := by
  have hh_smooth := contDiff_fullIIHCoeff hd m
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega); have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  let g : ℝ → ℝ := fun y ↦ fullIIHCoeff d m (y / (N : ℝ))
  have hem := Asymptotics.abs_euler_maclaurin_remainder_iteratedDeriv_le hM (Int.natCast_nonneg N)
    ((hh_smooth.comp (contDiff_id.div_const (N : ℝ))).of_le (WithTop.coe_le_coe.mpr le_top))
    (fun y hy ↦ by
      simp only [Int.cast_zero, Int.cast_natCast, Set.mem_Icc] at hy
      dsimp only [Function.comp_def, id_eq]
      rw [iteratedDeriv_comp_div hh_smooth hN_ne M y, abs_mul,
        abs_of_pos (inv_pos.mpr (pow_pos hN_pos M)), mul_comm]
      exact mul_le_mul_of_nonneg_right (abs_iteratedDeriv_le_smoothIccBound hh_smooth M
        ⟨div_nonneg hy.1 hN_pos.le, (div_le_one hN_pos).mpr hy.2⟩) (by positivity))
  dsimp only [Function.comp_def, id_eq] at hem
  obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  rw [show (∑ n ∈ Finset.Ioc (0 : ℤ) (N : ℤ), g n) =
        ∑ k ∈ Finset.Icc 1 N, fullIIHCoeff d m ((k : ℝ) / (N : ℝ)) from
      Finset.sum_nbij' (fun n ↦ n.toNat) (fun k ↦ (k : ℤ))
        (fun n hn ↦ by simp only [Finset.mem_Ioc, Finset.mem_Icc] at hn ⊢; omega)
        (fun k hk ↦ by simp only [Finset.mem_Icc, Finset.mem_Ioc] at hk ⊢; omega)
        (fun n hn ↦ by simp only [Finset.mem_Ioc] at hn; omega) (fun _ _ ↦ by simp) (fun n hn ↦ by
          simp only [Finset.mem_Ioc] at hn
          have : ((n.toNat : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast (by omega : (n.toNat : ℤ) = n)
          simp [g, this]),
    show (∫ y in ((0 : ℤ) : ℝ)..((N : ℤ) : ℝ), g y) =
        (N : ℝ) * ∫ x in (0 : ℝ)..1, fullIIHCoeff d m x by
      simp only [Int.cast_zero, Int.cast_natCast, g]
      rw [intervalIntegral.integral_comp_div (fullIIHCoeff d m) hN_ne, zero_div, div_self hN_ne,
        smul_eq_mul],
    show (g ((N : ℤ) : ℝ) - g ((0 : ℤ) : ℝ)) / 2 =
        (fullIIHCoeff d m 1 - fullIIHCoeff d m 0) / 2 by simp [g, div_self hN_ne],
    show (∑ r ∈ Finset.Icc 2 (M' + 1), ((-1 : ℝ) ^ r * _root_.bernoulli r / (r.factorial : ℝ)) *
          (iteratedDeriv (r - 1) g ((N : ℤ) : ℝ) - iteratedDeriv (r - 1) g ((0 : ℤ) : ℝ))) =
        ∑ r ∈ Finset.Icc 1 ((M' + 1) / 2), emBernoulliTerm d m r * ((N : ℝ) ^ (2 * r - 1))⁻¹ by
      rw [show (∑ r ∈ Finset.Icc 2 (M' + 1),
            ((-1 : ℝ) ^ r * _root_.bernoulli r / (r.factorial : ℝ)) *
              (iteratedDeriv (r - 1) g ((N : ℤ) : ℝ) - iteratedDeriv (r - 1) g ((0 : ℤ) : ℝ))) =
          ∑ s ∈ Finset.range (M' + 1 + 1), if 2 ≤ s ∧ s % 2 = 0 then
            ((-1 : ℝ) ^ (2 * (s / 2)) * _root_.bernoulli (2 * (s / 2)) /
              ((2 * (s / 2)).factorial : ℝ)) *
              (iteratedDeriv (2 * (s / 2) - 1) g ((N : ℤ) : ℝ) -
                iteratedDeriv (2 * (s / 2) - 1) g ((0 : ℤ) : ℝ)) else 0 by
        rw [Finset.sum_range_succ', Finset.sum_range_succ',
          show Finset.Icc 2 (M' + 1) = Finset.Ico 2 (M' + 1 + 1) from rfl,
          Finset.sum_Ico_eq_sum_range]
        simp only [show ¬(2 ≤ 1 ∧ 1 % 2 = 0) by decide,
          ↓reduceIte, add_zero, show M' + 1 + 1 - 2 = M' by omega]
        rw [ite_eq_right_iff.mpr (by omega), add_zero]
        refine Finset.sum_congr (ι := ℕ) (M := ℝ) rfl fun k _ ↦ ?_
        have hr2 : 2 ≤ 2 + k := by omega
        rcases Nat.even_or_odd (2 + k) with ⟨r, hr⟩ | hodd
        · have hev : 2 ≤ 2 + k ∧ (2 + k) % 2 = 0 := ⟨hr2, by omega⟩
          rw [show k + 1 + 1 = 2 + k by omega, ite_eq_left_iff.mpr (fun h ↦ absurd hev h)]
          have h2 : 2 + k = 2 * ((2 + k) / 2) := by omega
          conv_lhs => rw [h2]
        · rcases hodd with ⟨r, hr⟩
          have hnot : ¬(2 ≤ k + 1 + 1 ∧ (k + 1 + 1) % 2 = 0) := by omega
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot),
            _root_.bernoulli_eq_zero_of_odd ⟨r, hr⟩ (by omega)]; simp,
        ← sum_Icc_half_eq_sum_range (M' + 1) (fun r ↦
          ((-1 : ℝ) ^ (2 * r) * _root_.bernoulli (2 * r) / ((2 * r).factorial : ℝ)) *
            (iteratedDeriv (2 * r - 1) g ((N : ℤ) : ℝ) -
              iteratedDeriv (2 * r - 1) g ((0 : ℤ) : ℝ)))]
      refine Finset.sum_congr rfl fun r _ ↦ ?_; simp only [Int.cast_zero, Int.cast_natCast, g,
        emBernoulliTerm, iteratedDeriv_comp_div hh_smooth hN_ne (2 * r - 1) (N : ℝ),
        iteratedDeriv_comp_div hh_smooth hN_ne (2 * r - 1) 0, div_self hN_ne, zero_div, pow_mul,
        neg_sq, one_pow, one_mul]; ring] at hem
  simp only [Int.cast_zero, Int.cast_natCast, sub_zero, pow_succ, mul_inv] at hem
  rw [Nat.add_sub_cancel]; dsimp only [emApprox]; rw [sub_sub, sub_sub] at hem; rw [add_assoc]
  refine hem.trans_eq ?_
  have hN_cancel : (N : ℝ) * (((N : ℝ) ^ M')⁻¹ * (N : ℝ)⁻¹) = ((N : ℝ) ^ M')⁻¹ := by
    rw [mul_comm ((N : ℝ) ^ M')⁻¹, ← mul_assoc, mul_inv_cancel₀ hN_ne, one_mul]
  calc (N : ℝ) * (Asymptotics.bernoulliPolyBound (M' + 1) / ((M' + 1).factorial : ℝ)) *
        (smoothIccBound hh_smooth (M' + 1) * (((N : ℝ) ^ M')⁻¹ * (N : ℝ)⁻¹))
      = (Asymptotics.bernoulliPolyBound (M' + 1) / ((M' + 1).factorial : ℝ)) *
          smoothIccBound hh_smooth (M' + 1) *
          ((N : ℝ) * (((N : ℝ) ^ M')⁻¹ * (N : ℝ)⁻¹)) := by ring
    _ = (Asymptotics.bernoulliPolyBound (M' + 1) / ((M' + 1).factorial : ℝ)) *
          smoothIccBound hh_smooth (M' + 1) * ((N : ℝ) ^ M')⁻¹ := by rw [hN_cancel]
/-- On `[0, 1]`, `fullIIHCoeff d 0` agrees with `cdIntegrand d` (`1 ≤ d`). -/
theorem fullIIHCoeff_zero_eq_cdIntegrand {d : ℕ} (hd : 1 ≤ d) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    fullIIHCoeff d 0 x = cdIntegrand d x := by
  refine eqOn_Icc_of_Ioc (contDiff_fullIIHCoeff hd 0).continuous.continuousOn
    (continuousOn_cdIntegrand hd) (fun y hy ↦ ?_) hx
  have hs0_pos : 0 < fullIISCoeff d 0 y := by
    rw [fullIISCoeff_zero]; linarith [one_le_sum_one_sub_pow hd hy.2]
  have hy1_ne : 1 - (1 - y) ^ d ≠ 0 := one_sub_one_sub_pow_eq d y ▸ mul_ne_zero hy.1.ne' hs0_pos.ne'
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [fullIIHCoeff_eq_div hd 0 hy.1.ne', fullIIBCoeff_zero_of_le (by linarith [hy.2]),
    fullIIAlpha_eq_invHarmCoeff_div hd 0, invHarmCoeff_zero, one_div,
    cdIntegrand_eq_inv_sub_inv hd hy.1.ne' hy1_ne, one_sub_one_sub_pow_eq]
  field_simp [hy.1.ne', hs0_pos.ne', hd_ne]
/-- The zeroth Hadamard integral $\int_0^1 h_0(x; d)\,dx$ equals $C_d$ (`1 ≤ d`). -/
theorem integral_fullIIHCoeff_zero_eq_cdConst {d : ℕ} (hd : 1 ≤ d) :
    ∫ x in (0 : ℝ)..1, fullIIHCoeff d 0 x = cdConst d := by
  rw [cdConst_def]; exact intervalIntegral.integral_congr fun x hx ↦
    fullIIHCoeff_zero_eq_cdIntegrand hd (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hx)
private lemma sum_tri_reparam (K : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ m ∈ Finset.range (K + 1), ∑ s ∈ Finset.range (K + 1 - m), f m s) =
      ∑ n ∈ Finset.range (K + 1), ∑ s ∈ Finset.range (n + 1), f (n - s) s := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun q : Σ _ : ℕ, ℕ ↦ ⟨q.1 + q.2, q.2⟩)
    (fun r : Σ _ : ℕ, ℕ ↦ ⟨r.1 - r.2, r.2⟩)
    (fun q hq ↦ by simp only [Finset.mem_sigma, Finset.mem_range] at hq ⊢; omega)
    (fun r hr ↦ by simp only [Finset.mem_sigma, Finset.mem_range] at hr ⊢; omega)
    (fun _ _ ↦ Sigma.ext (by dsimp; omega) (heq_of_eq rfl))
    (fun r hr ↦ by
      have hr' := Finset.mem_range.mp (Finset.mem_sigma.mp hr).2
      exact Sigma.ext (by dsimp; omega) (heq_of_eq rfl))
    (fun q hq ↦ by
      simp only [Finset.mem_sigma, Finset.mem_range] at hq; dsimp; rw [Nat.add_sub_cancel])
private lemma fullII_exp_rearrange {d : ℕ} (hd : 1 ≤ d) (L : ℕ) {N : ℕ} (hN_ne : (N : ℝ) ≠ 0) :
    (∑ m ∈ Finset.range (L + 2), fullIIAlpha d m * (N : ℝ) ^ (1 - (m : ℤ)) *
        (Real.log N + ∑ s ∈ Finset.range (L + 2 - m),
          Real.harmonicBernoulliCoeff s * ((N : ℝ) ^ s)⁻¹)) +
      (∑ m ∈ Finset.range (L + 2), ((N : ℝ) ^ m)⁻¹ * emApprox d m (L + 2 - m) N) =
      ((N : ℝ) / (d : ℝ) * Real.log N +
        (Real.eulerMascheroniConstant / (d : ℝ) + cdConst d) * (N : ℝ) +
        ∑ j ∈ Finset.range (L + 1),
          (fullIIAlpha d (j + 1) * Real.log N + fullIIU d j) * (N : ℝ) ^ (-(j : ℤ))) +
      ((N : ℝ) ^ (L + 1))⁻¹ * ((fullIIHCoeff d (L + 1) 1 - fullIIHCoeff d (L + 1) 0) / 2) +
      ((N : ℝ) ^ (L + 1))⁻¹ *
        ∑ r ∈ Finset.Icc 1 ((L + 2) / 2), emBernoulliTerm d (L + 2 - 2 * r) r := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have ha0 : fullIIAlpha d 0 = (d : ℝ)⁻¹ := by
    rw [fullIIAlpha_eq_invHarmCoeff_div hd 0, invHarmCoeff_zero, one_div]
  dsimp only [emApprox]; simp_rw [mul_add, Finset.sum_add_distrib]
  have hzero : (∑ m ∈ Finset.range (L + 2),
      fullIIAlpha d m * (N : ℝ) ^ (1 - (m : ℤ)) * Real.log N) + (∑ m ∈ Finset.range (L + 2),
        ((N : ℝ) ^ m)⁻¹ * ((N : ℝ) * ∫ x in (0 : ℝ)..1, fullIIHCoeff d m x)) =
      (N : ℝ) / (d : ℝ) * Real.log N + cdConst d * (N : ℝ) + ∑ j ∈ Finset.range (L + 1),
        (fullIIAlpha d (j + 1) * Real.log N + ∫ x in (0 : ℝ)..1, fullIIHCoeff d (j + 1) x) *
          (N : ℝ) ^ (-(j : ℤ)) := by
    rw [Finset.sum_range_succ'
          (f := fun m ↦ fullIIAlpha d m * (N : ℝ) ^ (1 - (m : ℤ)) * Real.log N),
      Finset.sum_range_succ' (f := fun m ↦
        ((N : ℝ) ^ m)⁻¹ * ((N : ℝ) * ∫ x in (0 : ℝ)..1, fullIIHCoeff d m x)),
      integral_fullIIHCoeff_zero_eq_cdConst hd, add_add_add_comm, ← Finset.sum_add_distrib,
      Finset.sum_congr rfl fun j _ ↦ by
        rw [show (1 : ℤ) - ((j + 1 : ℕ) : ℤ) = -(j : ℤ) by omega, pow_succ, mul_inv,
          zpow_neg, zpow_natCast]]
    simp only [Nat.cast_zero, sub_zero, zpow_one, pow_zero, inv_one, one_mul, ha0,
      zpow_neg, zpow_natCast]; field_simp [hN_ne, hd_ne]
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_congr rfl (g := fun x ↦
        Real.log N * ((N : ℝ)⁻¹) ^ x * (d : ℝ) * fullIIAlpha d (1 + x) +
          ((N : ℝ)⁻¹) ^ x * (d : ℝ) * ∫ x_1 in (0 : ℝ)..1, fullIIHCoeff d (1 + x) x_1)
      fun _ _ ↦ by ring]; ring
  have hharm : (∑ m ∈ Finset.range (L + 2), fullIIAlpha d m * (N : ℝ) ^ (1 - (m : ℤ)) *
      ∑ s ∈ Finset.range (L + 2 - m), Real.harmonicBernoulliCoeff s * ((N : ℝ) ^ s)⁻¹) =
      (Real.eulerMascheroniConstant / (d : ℝ)) * (N : ℝ) + ∑ j ∈ Finset.range (L + 1),
        (∑ s ∈ Finset.range (j + 2),
          Real.harmonicBernoulliCoeff s * fullIIAlpha d (j + 1 - s)) * (N : ℝ) ^ (-(j : ℤ)) := by
    simp_rw [Finset.mul_sum]; rw [sum_tri_reparam (L + 1), Finset.sum_range_succ',
      Finset.sum_range_one]; simp only [Nat.sub_zero, Nat.cast_zero, sub_zero, zpow_one,
        pow_zero, inv_one, mul_one, Real.harmonicBernoulliCoeff_zero, ha0, ← div_eq_mul_inv]
    rw [add_comm]; refine congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs_le : s ≤ j + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    rw [div_eq_mul_inv, ← zpow_natCast, ← zpow_neg,
      show fullIIAlpha d (j + 1 - s) * (N : ℝ) ^ (1 - ((j + 1 - s : ℕ) : ℤ)) *
        (Real.harmonicBernoulliCoeff s * (N : ℝ) ^ (-(s : ℤ))) =
        Real.harmonicBernoulliCoeff s * fullIIAlpha d (j + 1 - s) *
          ((N : ℝ) ^ (1 - ((j + 1 - s : ℕ) : ℤ)) * (N : ℝ) ^ (-(s : ℤ))) by ring,
      ← zpow_add₀ hN_ne]; congr 2; omega
  have hbern : (∑ m ∈ Finset.range (L + 2), ((N : ℝ) ^ m)⁻¹ * ∑ r ∈ Finset.Icc 1 ((L + 2 - m) / 2),
      emBernoulliTerm d m r * ((N : ℝ) ^ (2 * r - 1))⁻¹) =
      (∑ j ∈ Finset.range (L + 1), (∑ r ∈ Finset.Icc 1 ((j + 1) / 2),
        emBernoulliTerm d (j + 1 - 2 * r) r) * (N : ℝ) ^ (-(j : ℤ))) +
      ((N : ℝ) ^ (L + 1))⁻¹ *
        ∑ r ∈ Finset.Icc 1 ((L + 2) / 2), emBernoulliTerm d (L + 2 - 2 * r) r := by
    simp_rw [sum_Icc_half_eq_sum_range, Finset.mul_sum, mul_ite, mul_zero]
    rw [show (∑ m ∈ Finset.range (L + 2), ∑ s ∈ Finset.range (L + 2 - m + 1),
          if 2 ≤ s ∧ s % 2 = 0 then
            ((N : ℝ) ^ m)⁻¹ * (emBernoulliTerm d m (s / 2) * ((N : ℝ) ^ (2 * (s / 2) - 1))⁻¹)
          else 0) =
        ∑ m ∈ Finset.range (L + 2 + 1), ∑ s ∈ Finset.range (L + 2 + 1 - m),
          if 2 ≤ s ∧ s % 2 = 0 then
            ((N : ℝ) ^ m)⁻¹ * (emBernoulliTerm d m (s / 2) * ((N : ℝ) ^ (2 * (s / 2) - 1))⁻¹)
          else 0 by
      rw [Finset.sum_range_succ (n := L + 2)]
      have hlast : (∑ s ∈ Finset.range (L + 2 + 1 - (L + 2)),
          if 2 ≤ s ∧ s % 2 = 0 then
            ((N : ℝ) ^ (L + 2))⁻¹ * (emBernoulliTerm d (L + 2) (s / 2) *
              ((N : ℝ) ^ (2 * (s / 2) - 1))⁻¹)
          else 0) = 0 := by
        rw [show L + 2 + 1 - (L + 2) = 1 by omega, Finset.sum_range_one]; norm_num
      rw [hlast, add_zero]
      refine Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr (by
        have := Finset.mem_range.mp hm; congr 1; omega) fun _ _ ↦ rfl,
      sum_tri_reparam (L + 2), Finset.sum_range_succ', Finset.sum_range_succ (n := L + 1)]
    have hfirst : (∑ s ∈ Finset.range (0 + 1),
        if 2 ≤ s ∧ s % 2 = 0 then
          ((N : ℝ) ^ (0 - s))⁻¹ * (emBernoulliTerm d (0 - s) (s / 2) *
            ((N : ℝ) ^ (2 * (s / 2) - 1))⁻¹)
        else 0) = 0 := by
      rw [Finset.sum_range_one]; norm_num
    rw [hfirst, add_zero]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show (∑ s ∈ Finset.range (j + 1 + 1), if 2 ≤ s ∧ s % 2 = 0 then
              ((N : ℝ) ^ (j + 1 - s))⁻¹ *
                (emBernoulliTerm d (j + 1 - s) (s / 2) * ((N : ℝ) ^ (2 * (s / 2) - 1))⁻¹)
            else 0) =
          ∑ s ∈ Finset.range (j + 1 + 1), if 2 ≤ s ∧ s % 2 = 0 then
            ((N : ℝ) ^ (j + 1 - 2 * (s / 2)))⁻¹ *
              (emBernoulliTerm d (j + 1 - 2 * (s / 2)) (s / 2) * ((N : ℝ) ^ (2 * (s / 2) - 1))⁻¹)
          else 0 from Finset.sum_congr rfl fun s _ ↦
            ite_congr rfl (fun hs ↦ by
              have hseq : j + 1 - s = j + 1 - 2 * (s / 2) := by omega
              rw [hseq]) (fun _ ↦ rfl),
        ← sum_Icc_half_eq_sum_range (j + 1) (fun r ↦
          ((N : ℝ) ^ (j + 1 - 2 * r))⁻¹ *
            (emBernoulliTerm d (j + 1 - 2 * r) r * ((N : ℝ) ^ (2 * r - 1))⁻¹)),
        ← sum_Icc_half_eq_sum_range (j + 1) (fun r ↦ emBernoulliTerm d (j + 1 - 2 * r) r),
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun r hr ↦ ?_; have hr1 := (Finset.mem_Icc.mp hr).1
      have hr2 := Nat.mul_le_of_le_div _ _ _ (Finset.mem_Icc.mp hr).2
      rw [zpow_neg, zpow_natCast, mul_left_comm, ← mul_inv, ← pow_add,
        show j + 1 - 2 * r + (2 * r - 1) = j by omega]
    · rw [show (∑ s ∈ Finset.range (L + 1 + 1 + 1), if 2 ≤ s ∧ s % 2 = 0 then
              ((N : ℝ) ^ (L + 1 + 1 - s))⁻¹ *
                (emBernoulliTerm d (L + 1 + 1 - s) (s / 2) * ((N : ℝ) ^ (2 * (s / 2) - 1))⁻¹)
            else 0) =
          ∑ s ∈ Finset.range (L + 2 + 1), if 2 ≤ s ∧ s % 2 = 0 then
            ((N : ℝ) ^ (L + 2 - 2 * (s / 2)))⁻¹ *
              (emBernoulliTerm d (L + 2 - 2 * (s / 2)) (s / 2) * ((N : ℝ) ^ (2 * (s / 2) - 1))⁻¹)
          else 0 from Finset.sum_congr rfl fun s _ ↦
            ite_congr rfl (fun hs ↦ by
              have hseq : L + 1 + 1 - s = L + 2 - 2 * (s / 2) := by omega
              rw [hseq]) (fun _ ↦ rfl),
        ← sum_Icc_half_eq_sum_range (L + 2) (fun r ↦
          ((N : ℝ) ^ (L + 2 - 2 * r))⁻¹ *
            (emBernoulliTerm d (L + 2 - 2 * r) r * ((N : ℝ) ^ (2 * r - 1))⁻¹)),
        ← sum_Icc_half_eq_sum_range (L + 2) (fun r ↦
          ((N : ℝ) ^ (L + 1))⁻¹ * emBernoulliTerm d (L + 2 - 2 * r) r)]
      refine Finset.sum_congr rfl fun r hr ↦ ?_; have hr1 := (Finset.mem_Icc.mp hr).1
      have hr2 := Nat.mul_le_of_le_div _ _ _ (Finset.mem_Icc.mp hr).2
      rw [mul_left_comm, ← mul_inv, ← pow_add,
        show L + 2 - 2 * r + (2 * r - 1) = L + 1 by omega]; ring
  rw [Finset.sum_range_succ (f := fun m ↦ ((N : ℝ) ^ m)⁻¹ *
      ((fullIIHCoeff d m 1 - fullIIHCoeff d m 0) / 2)),
    show (∑ j ∈ Finset.range (L + 1), ((N : ℝ) ^ j)⁻¹ *
      ((fullIIHCoeff d j 1 - fullIIHCoeff d j 0) / 2)) = ∑ j ∈ Finset.range (L + 1),
      ((fullIIHCoeff d j 1 - fullIIHCoeff d j 0) / 2) * (N : ℝ) ^ (-(j : ℤ)) from
      Finset.sum_congr rfl fun j _ ↦ by rw [zpow_neg, zpow_natCast]; ring]
  simp_rw [fullIIU_eq_sum_harmonicBernoulliCoeff, fullIIUBernoulliSum_def, add_mul,
    Finset.sum_add_distrib, emBernoulliTerm] at *; linear_combination hzero + hharm + hbern
/-- **Full all-orders asymptotic expansion of $\mathbb{E}[T_{N,1}]$ (`\label{thm:fullII}`)**. -/
theorem integral_leastCollectedTime_full_asymptotic {d : ℕ} (hd : 1 ≤ d) (L : ℕ)
    (pick : (N : ℕ) → (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N)
    [∀ N, IsLeastCollectedPicker N (pick N)] :
    (fun N : ℕ ↦ (∫ ω, (leastCollectedTime N (pick N) ω : ℝ) ∂(drawProcessMeasure N d)) -
          ((N : ℝ) / (d : ℝ) * Real.log N +
            (Real.eulerMascheroniConstant / (d : ℝ) + cdConst d) * (N : ℝ) +
            ∑ j ∈ Finset.range (L + 1),
              (fullIIAlpha d (j + 1) * Real.log N + fullIIU d j) * (N : ℝ) ^ (-(j : ℤ))))
      =O[atTop] fun N : ℕ ↦ Real.log N / (N : ℝ) ^ (L + 1) := by
  obtain ⟨C_inv, hC_inv_nn, hC_inv⟩ := abs_inv_sN_sub_sum_le hd (L + 1)
  let C_em : ℕ → ℝ := fun m ↦ (Asymptotics.bernoulliPolyBound (L + 2 - m) /
    ((L + 2 - m).factorial : ℝ)) * smoothIccBound (contDiff_fullIIHCoeff hd m) (L + 2 - m)
  let C_harm : ℕ → ℝ := fun m ↦ |Real.harmonicBernoulliCoeff (L + 2 - m)| +
    Asymptotics.bernoulliPolyBound (L + 2 - m) / (((L + 1 - m : ℕ) : ℝ) + 1)
  let C_bdry : ℝ := |(fullIIHCoeff d (L + 1) 1 - fullIIHCoeff d (L + 1) 0) / 2 +
    ∑ r ∈ Finset.Icc 1 ((L + 2) / 2), emBernoulliTerm d (L + 2 - 2 * r) r|
  refine Asymptotics.isBigO_iff.mpr ⟨2 * C_inv + (∑ m ∈ Finset.range (L + 2),
    |fullIIAlpha d m| * C_harm m) + (∑ m ∈ Finset.range (L + 2), C_em m) + C_bdry, ?_⟩
  filter_upwards [eventually_ge_atTop (max d 3)] with N hN
  have hdN : d ≤ N := le_trans (le_max_left _ _) hN
  have hN1 : 1 ≤ N := by have := le_max_right d 3; omega
  have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega); have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  let invN : ℝ := ((N : ℝ) ^ (L + 1))⁻¹; let err : ℝ := Real.log N / (N : ℝ) ^ (L + 1)
  have hinv_le_log : invN ≤ err := by
    have hlog1 : (1 : ℝ) ≤ Real.log N := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1)
        ((Real.exp_one_lt_d9.le).trans (by norm_num : (2.7182818286 : ℝ) ≤ 3) |>.trans
          (by exact_mod_cast le_trans (le_max_right d 3) hN))
    dsimp only [err]; rw [div_eq_mul_inv]
    exact le_mul_of_one_le_left (by dsimp [invN]; positivity) hlog1
  rw [Real.norm_of_nonneg (div_nonneg (Real.log_nonneg hN_ge1) (by positivity)),
    Real.norm_eq_abs, integral_leastCollectedTime_eq_sum_inv_phaseSuccessProb hd hdN (pick N)]
  let T_harm := ∑ m ∈ Finset.range (L + 2),
    fullIIAlpha d m * (N : ℝ) ^ (1 - (m : ℤ)) * (harmonic N : ℝ)
  let T_em := ∑ m ∈ Finset.range (L + 2),
    ((N : ℝ) ^ m)⁻¹ * ∑ j ∈ Finset.Icc 1 N, fullIIHCoeff d m ((j : ℝ) / (N : ℝ))
  let T_harm_exp := ∑ m ∈ Finset.range (L + 2), fullIIAlpha d m * (N : ℝ) ^ (1 - (m : ℤ)) *
    (Real.log N + ∑ s ∈ Finset.range (L + 2 - m), Real.harmonicBernoulliCoeff s * ((N : ℝ) ^ s)⁻¹)
  let T_em_exp := ∑ m ∈ Finset.range (L + 2), ((N : ℝ) ^ m)⁻¹ * emApprox d m (L + 2 - m) N
  let target := (N : ℝ) / (d : ℝ) * Real.log N +
    (Real.eulerMascheroniConstant / (d : ℝ) + cdConst d) * (N : ℝ) + ∑ j ∈ Finset.range (L + 1),
      (fullIIAlpha d (j + 1) * Real.log N + fullIIU d j) * (N : ℝ) ^ (-(j : ℤ))
  change |(∑ j ∈ Finset.Icc 1 N, (phaseSuccessProb N d j)⁻¹) - target| ≤
    (2 * C_inv + (∑ m ∈ Finset.range (L + 2), |fullIIAlpha d m| * C_harm m) +
      (∑ m ∈ Finset.range (L + 2), C_em m) + C_bdry) * err
  rw [show (∑ j ∈ Finset.Icc 1 N, (phaseSuccessProb N d j)⁻¹) - target =
      ((∑ j ∈ Finset.Icc 1 N, (phaseSuccessProb N d j)⁻¹) - (T_harm + T_em)) +
      (T_harm - T_harm_exp) + (T_em - T_em_exp) + ((T_harm_exp + T_em_exp) - target) by ring]
  refine ((abs_add4_le _ _ _ _).trans
    (add_le_add
      (add_le_add
        (add_le_add (b := 2 * C_inv * err)
          (d := (∑ m ∈ Finset.range (L + 2), |fullIIAlpha d m| * C_harm m) * err) ?_ ?_)
        (d := (∑ m ∈ Finset.range (L + 2), C_em m) * err) ?_)
      (d := C_bdry * err) ?_)).trans_eq (by ring)
  · rw [show T_harm + T_em = ∑ j ∈ Finset.Icc 1 N, ∑ m ∈ Finset.range (L + 2),
          (fullIIAlpha d m / ((j : ℝ) / (N : ℝ)) + fullIIHCoeff d m ((j : ℝ) / (N : ℝ))) *
            (N : ℝ) ^ (-(m : ℤ)) by
        dsimp only [T_harm, T_em]; rw [← Finset.sum_add_distrib, Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [harmonic_cast_eq_sum_Icc, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j hj ↦ ?_; have hj_ne : (j : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hj).1; omega)
        rw [zpow_sub₀ hN_ne, zpow_one, zpow_neg, zpow_natCast]; field_simp [hj_ne, hN_ne],
      ← Finset.sum_sub_distrib]
    refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (g := fun j : ℕ ↦
        C_inv * ((j : ℝ)⁻¹ * invN)) fun j hj ↦ ?_)).trans ?_
    · obtain ⟨hj1, hjN⟩ := Finset.mem_Icc.mp hj
      have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
      rw [phaseSuccessProb_eq_one_sub_prodFactor hdN hj1 hjN]
      refine (hC_inv hdN (div_pos hj_pos hN_pos)
        ((div_le_one hN_pos).mpr (by exact_mod_cast hjN))).trans_eq ?_
      dsimp only [invN]; rw [pow_succ]; field_simp [hj_pos.ne', hN_ne, (pow_pos hN_pos (L + 1)).ne']
    · rw [← Finset.mul_sum, ← Finset.sum_mul, ← harmonic_cast_eq_sum_Icc]
      have h1_le : C_inv * (1 + Real.log N) * invN ≤ 2 * C_inv * err := by
        have hstep : C_inv * (1 + Real.log N) * invN = C_inv * (invN + err) := by
          dsimp only [invN, err]; field_simp [hN_ne]
        rw [hstep]; nlinarith [hC_inv_nn, hinv_le_log]
      dsimp only [invN] at h1_le ⊢; rw [← mul_assoc]
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log hN1) hC_inv_nn)
        (inv_nonneg.mpr (pow_nonneg hN_pos.le _))).trans h1_le
  · dsimp only [T_harm, T_harm_exp]; rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
    have hm_le : m ≤ L + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [← mul_sub, abs_mul, abs_mul, abs_of_pos (zpow_pos hN_pos _)]
    have hpow : (N : ℝ) ^ (1 - (m : ℤ)) * ((N : ℝ) ^ (L + 2 - m))⁻¹ = invN := by
      dsimp only [invN]; rw [← zpow_natCast, ← zpow_neg, ← zpow_natCast, ← zpow_neg,
        ← zpow_add₀ hN_ne]; congr 1; omega
    rw [← sub_sub, ← show L + 1 - m + 1 = L + 2 - m by omega]
    exact ((mul_le_mul_of_nonneg_left (Real.abs_harmonic_sub_log_sub_sum_harmonicBernoulliCoeff_le
        (L + 1 - m) hN1)
          (mul_nonneg (abs_nonneg (fullIIAlpha d m)) (zpow_nonneg hN_pos.le _))).trans_eq (by
      rw [← inv_pow] at hpow
      rw [div_eq_mul_inv, ← inv_pow, show L + 1 - m + 1 = L + 2 - m by omega]
      linear_combination |fullIIAlpha d m| * (|Real.harmonicBernoulliCoeff (L + 2 - m)| +
        Asymptotics.bernoulliPolyBound (L + 2 - m) * (((L + 1 - m : ℕ) : ℝ) + 1)⁻¹) * hpow)).trans
      (mul_le_mul_of_nonneg_left (a := |fullIIAlpha d m| * C_harm m) hinv_le_log
        (mul_nonneg (abs_nonneg _) (add_nonneg (abs_nonneg _)
          (div_nonneg (Asymptotics.bernoulliPolyBound_nonneg _) (by positivity)))))
  · dsimp only [T_em, T_em_exp]; rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
    have hm_le : m ≤ L + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr (pow_pos hN_pos m))]
    have hpow : ((N : ℝ) ^ m)⁻¹ * ((N : ℝ) ^ (L + 2 - m - 1))⁻¹ = invN := by
      dsimp only [invN]; rw [← mul_inv, ← pow_add, show m + (L + 2 - m - 1) = L + 1 by omega]
    exact ((mul_le_mul_of_nonneg_left (abs_sum_Icc_fullIIHCoeff_sub_le hd m (L + 2 - m)
        (by omega) hN1) (inv_nonneg.mpr (pow_nonneg hN_pos.le m))).trans_eq
      (by linear_combination C_em m * hpow)).trans
      (mul_le_mul_of_nonneg_left hinv_le_log (mul_nonneg (div_nonneg
        (Asymptotics.bernoulliPolyBound_nonneg _) (Nat.cast_nonneg _)) (smoothIccBound_nonneg _ _)))
  · rw [show (T_harm_exp + T_em_exp) - target = invN *
        ((fullIIHCoeff d (L + 1) 1 - fullIIHCoeff d (L + 1) 0) / 2 +
          ∑ r ∈ Finset.Icc 1 ((L + 2) / 2), emBernoulliTerm d (L + 2 - 2 * r) r) by
      dsimp only [T_harm_exp, T_em_exp, target, invN]
      linear_combination fullII_exp_rearrange hd L hN_ne,
      abs_mul, abs_of_pos (by dsimp [invN]; positivity : 0 < invN), mul_comm]
    exact mul_le_mul_of_nonneg_left hinv_le_log (abs_nonneg _)
/-! ### 4. Four-Term Expansion (`\label{result2}`), $d = 3$ (`\label{rem:d3}`),
and $d = 1$ (`\label{cor:d1}`) -/
/-- Zeroth boundary coefficient `fullIIAlpha d 0 = 1 / d` (`1 ≤ d`). -/
theorem fullIIAlpha_zero {d : ℕ} (hd : 1 ≤ d) : fullIIAlpha d 0 = 1 / (d : ℝ) := by
  rw [fullIIAlpha_eq_invHarmCoeff_div hd 0, invHarmCoeff_zero]
/-- First boundary coefficient `fullIIAlpha d 1 = -(d - 1) / (2 * d)` (`1 ≤ d`). -/
theorem fullIIAlpha_one {d : ℕ} (hd : 1 ≤ d) :
    fullIIAlpha d 1 = -((d : ℝ) - 1) / (2 * (d : ℝ)) := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hs1 : fullIISCoeff d 1 0 = (d : ℝ) * ((d : ℝ) - 1) / 2 := by
    rw [fullIISCoeff_apply_zero, powerSum_def]
    have hnat : 2 * ∑ j ∈ Finset.range d, j = d * (d - 1) := by
      clear hd hd_ne; induction d with | zero => simp | succ k ih =>
        rw [Finset.sum_range_succ, mul_add, ih]; cases k with | zero => simp | succ k => simp; ring
    have hcast := congrArg (Nat.cast (R := ℝ)) hnat
    push_cast [Nat.cast_sub hd] at hcast; simp only [pow_one]; linarith
  rw [fullIIAlpha_def, fullIIBCoeff_succ_of_le 0 (by norm_num), Finset.Icc_self,
    Finset.sum_singleton, Nat.sub_self, ← fullIIAlpha_def, fullIIAlpha_zero hd,
    show fullIISCoeff d 0 0 = (d : ℝ) by simp [fullIISCoeff_apply_zero, powerSum_def], hs1]
  field_simp [hd_ne]
/-- Integration-by-parts identity `(\label{99})` for $h_1(x; d)$ (`1 ≤ d`). -/
theorem integral_fullIIHCoeff_one {d : ℕ} (hd : 1 ≤ d) :
    ∫ x in (0 : ℝ)..(1 : ℝ), fullIIHCoeff d 1 x =
      ((d : ℝ) - 1) ^ 2 / (2 * (d : ℝ)) - (((d : ℝ) - 1) / 2) * cdConst d := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hb0_smooth := contDiff_fullIIBCoeff hd 0
  have hs1_val : ∀ x, fullIISCoeff d 1 x = ((d : ℝ) * ((d : ℝ) - 1) / 2) * (1 - x) ^ (d - 1) := by
    clear hd hd_ne hb0_smooth; intro x; induction d with | zero => simp | succ k ih =>
      rw [fullIISCoeff_succ_succ]; simp only [show Finset.Icc 1 0 = ∅ by simp, Finset.sum_empty,
        mul_zero, sub_zero, Nat.add_sub_cancel]
      cases k with | zero => simp | succ m =>
        rw [ih]; simp only [Nat.add_sub_cancel, pow_succ]; push_cast; ring
  have hrel_Icc : Set.EqOn (fullIIHCoeff d 1)
      (fun x ↦ (((d : ℝ) - 1) / 2) * deriv (fullIIBCoeff d 0) x -
        (((d : ℝ) - 1) / 2) * fullIIHCoeff d 0 x) (Set.Icc 0 1) :=
    eqOn_Icc_of_Ioc (contDiff_fullIIHCoeff hd 1).continuous.continuousOn
      (((continuous_const.mul (hb0_smooth.continuous_deriv (by decide))).sub
        (continuous_const.mul (contDiff_fullIIHCoeff hd 0).continuous)).continuousOn)
      fun x hx ↦ by
        have hx0 : x ≠ 0 := hx.1.ne'; have hx11 : x ≤ 11 / 10 := by linarith [hx.2]
        have hs0_pos : 0 < fullIISCoeff d 0 x := by
          rw [fullIISCoeff_zero]; linarith [one_le_sum_one_sub_pow hd hx.2]
        have h1d_ne : 1 - (1 - x) ^ d ≠ 0 :=
          one_sub_one_sub_pow_eq d x ▸ mul_ne_zero hx0 hs0_pos.ne'
        have hev : (fun y ↦ y / (1 - (1 - y) ^ d)) =ᶠ[𝓝 x] fullIIBCoeff d 0 :=
          Filter.eventually_of_mem (Ioo_mem_nhds hx.1 (by linarith [hx.2] : x < 11 / 10))
            fun y hy ↦ by
              dsimp only; rw [fullIIBCoeff_zero_of_le hy.2.le, one_sub_one_sub_pow_eq]
              field_simp [hy.1.ne']
        have hderiv_den : HasDerivAt (fun y ↦ y / (1 - (1 - y) ^ d))
            ((1 * (1 - (1 - x) ^ d) - x * ((d : ℝ) * (1 - x) ^ (d - 1))) /
              (1 - (1 - x) ^ d) ^ 2) x := (hasDerivAt_id' x).div
          (((((hasDerivAt_id' x).const_sub (1 : ℝ)).pow d).const_sub (1 : ℝ)).congr_deriv
            (by ring : -(↑d * (1 - x) ^ (d - 1) * -1) = (d : ℝ) * (1 - x) ^ (d - 1))) h1d_ne
        rw [fullIIHCoeff_eq_div hd 1 hx0, fullIIBCoeff_succ_of_le 0 hx11, Finset.Icc_self,
          Finset.sum_singleton, Nat.sub_self, fullIIBCoeff_zero_of_le hx11, fullIIAlpha_one hd,
          hs1_val, (hev.hasDerivAt_iff.mp hderiv_den).deriv,
          fullIIHCoeff_zero_eq_cdIntegrand hd ⟨hx.1.le, hx.2⟩,
          cdIntegrand_eq_inv_sub_inv hd hx0 h1d_ne, one_sub_one_sub_pow_eq]
        field_simp [hx0, hs0_pos.ne', hd_ne]; ring
  rw [intervalIntegral.integral_congr fun x hx ↦
      hrel_Icc (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hx),
    intervalIntegral.integral_sub
      (f := fun x : ℝ ↦ (((d : ℝ) - 1) / 2) * deriv (fullIIBCoeff d 0) x)
      (g := fun x : ℝ ↦ (((d : ℝ) - 1) / 2) * fullIIHCoeff d 0 x)
      ((continuous_const.mul (hb0_smooth.continuous_deriv (by decide))).intervalIntegrable 0 1)
      ((continuous_const.mul (contDiff_fullIIHCoeff hd 0).continuous).intervalIntegrable 0 1),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ ((hb0_smooth.differentiable (by decide)) x).hasDerivAt)
      (hb0_smooth.continuous_deriv (by decide)).continuousOn.intervalIntegrable,
    show fullIIBCoeff d 0 1 = 1 by
      rw [fullIIBCoeff_zero_of_le (by norm_num), fullIISCoeff_zero, sub_self]
      obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩; simp [Finset.sum_range_succ'],
    ← fullIIAlpha_def, fullIIAlpha_zero hd, integral_fullIIHCoeff_zero_eq_cdConst hd]
  field_simp [hd_ne]
/-- Zeroth constant-order coefficient `fullIIU d 0 = ddConst d` (`1 ≤ d`). -/
theorem fullIIU_zero {d : ℕ} (hd : 1 ≤ d) : fullIIU d 0 = ddConst d := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [fullIIU_def, fullIIUBernoulliSum_def, show Finset.Icc 1 ((0 + 1) / 2) = ∅ by simp]
  simp only [zero_add, Finset.sum_empty, sub_zero]
  rw [fullIIAlpha_one hd, integral_fullIIHCoeff_one hd, fullIIAlpha_zero hd,
    fullIIHCoeff_zero_eq_cdIntegrand hd ⟨le_rfl, zero_le_one⟩, cdIntegrand_zero hd,
    fullIIHCoeff_zero_eq_cdIntegrand hd ⟨zero_le_one, le_rfl⟩,
    cdIntegrand_apply_one hd, ddConst_def]; field_simp [hd_ne]; ring
/-- **Four-term asymptotic expansion of $\mathbb{E}[T_{N,1}]$ (`\label{result2}`, `\label{102}`)**:
$$\mathbb{E}[T_{N,1}] = \frac{N}{d}\log N + \left(\frac{\gamma}{d} + C_d\right) N -
  \frac{d - 1}{2 d}\log N + D_d + O\!\left(\frac{\log N}{N}\right).$$ -/
theorem integral_leastCollectedTime_asymptotic_four_term {d : ℕ} (hd : 1 ≤ d)
    (pick : (N : ℕ) → (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N)
    [∀ N, IsLeastCollectedPicker N (pick N)] :
    (fun N : ℕ ↦ (∫ ω, (leastCollectedTime N (pick N) ω : ℝ) ∂(drawProcessMeasure N d)) -
          ((N : ℝ) / (d : ℝ) * Real.log N +
            (Real.eulerMascheroniConstant / (d : ℝ) + cdConst d) * (N : ℝ) -
            (((d : ℝ) - 1) / (2 * (d : ℝ))) * Real.log N + ddConst d))
      =O[atTop] fun N : ℕ ↦ Real.log N / (N : ℝ) := by
  refine (integral_leastCollectedTime_full_asymptotic hd 0 pick).congr
    (fun N ↦ ?_) (fun _ ↦ by simp)
  simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.cast_zero, neg_zero,
    zpow_zero, mul_one, fullIIAlpha_one hd, fullIIU_zero hd]; ring
/-- For $d = 3$, $\alpha_2(3) = -2 / 9$ (`\label{rem:d3}`). -/
theorem fullIIAlpha_three_two : fullIIAlpha 3 2 = -2 / 9 := by
  rw [fullIIAlpha_eq_invHarmCoeff_div (by decide) 2, invHarmCoeff_succ,
    Finset.sum_Icc_succ_top (by decide : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton,
    invHarmCoeff_succ, Finset.Icc_self, Finset.sum_singleton, invHarmCoeff_zero]
  simp only [sigmaRatio_def, powerSum_def, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
/-- For $d = 3$, $u_1(3) = \frac{7}{27} - \frac{\log 3}{9} - \frac{2\gamma}{9}$
(`\label{rem:d3}`). -/
theorem fullIIU_three_one :
    fullIIU 3 1 = 7 / 27 - Real.log 3 / 9 - 2 * Real.eulerMascheroniConstant / 9 := by
  have ha0 : fullIIAlpha 3 0 = 1 / 3 := by simpa using fullIIAlpha_zero (by decide : 1 ≤ 3)
  have ha1 : fullIIAlpha 3 1 = -1 / 3 := by linarith [fullIIAlpha_one (by decide : 1 ≤ 3)]
  let q : ℝ → ℝ := fun x ↦ 3 - 3 * x + x ^ 2
  have hq : ∀ x : ℝ, 0 < q x := fun x ↦ by dsimp only [q]; nlinarith [sq_nonneg (x - 3 / 2)]
  have hqp : ∀ x : ℝ, HasDerivAt q (-3 + 2 * x) x := fun x ↦
    (((hasDerivAt_id' x).const_mul 3).const_sub (3 : ℝ)).add ((hasDerivAt_id' x).pow 2)
      |>.congr_deriv (by simp only [Nat.cast_ofNat]; ring)
  have hs0 : ∀ x, fullIISCoeff 3 0 x = q x := fun x ↦ by
    dsimp only [q]; simp only [fullIISCoeff_zero, Finset.sum_range_succ, Finset.sum_range_zero]
    ring
  have hs1 : ∀ x, fullIISCoeff 3 1 x = 3 * (1 - x) ^ 2 := fun x ↦ by
    rw [fullIISCoeff_succ_succ, fullIISCoeff_succ_succ]
    simp only [show Finset.Icc 1 0 = ∅ by simp, Finset.sum_empty, fullIISCoeff_one_succ]
    push_cast; ring
  have hs2 : ∀ x, fullIISCoeff 3 2 x = 5 * (1 - x) ^ 2 - 2 * x * (1 - x) := fun x ↦ by
    rw [fullIISCoeff_succ_succ, fullIISCoeff_succ_succ, fullIISCoeff_succ_succ]
    simp only [Finset.Icc_self, Finset.sum_singleton, fullIISCoeff_one_succ,
      fullIISCoeff_succ_zero]
    rw [fullIISCoeff_succ_succ]
    simp only [show Finset.Icc 1 0 = ∅ by simp, Finset.sum_empty, fullIISCoeff_one_succ]
    push_cast; ring
  have hh0_deriv : ∀ x : ℝ, x < 11 / 10 →
      deriv (fullIIHCoeff 3 0) x = (6 - 6 * x + x ^ 2) / (3 * q x ^ 2) := fun x hx ↦ by
    have hev : (fun y ↦ (3 - y) / (3 * q y)) =ᶠ[𝓝 x] fullIIHCoeff 3 0 :=
      Filter.eventually_of_mem (Iio_mem_nhds hx) fun y hy ↦ by
        rcases eq_or_ne y 0 with rfl | hy0
        · rw [fullIIHCoeff_zero_eq_cdIntegrand (by decide) ⟨le_rfl, zero_le_one⟩,
            cdIntegrand_zero (by decide)]; norm_num
        · rw [fullIIHCoeff_eq_div (by decide) 0 hy0, fullIIBCoeff_zero_of_le hy.le, ha0, hs0]
          field_simp [hy0, (hq y).ne']; dsimp only [q]; ring
    have hden : 3 * q x ≠ 0 := mul_ne_zero (by norm_num) (hq x).ne'; rw [← hev.deriv_eq]
    refine (((hasDerivAt_id' x).const_sub (3 : ℝ)).div ((hqp x).const_mul 3) hden).deriv.trans ?_
    field_simp [hden]; dsimp only [q]; ring
  have hh1_Icc : Set.EqOn (fullIIHCoeff 3 1)
      (fun x ↦ (6 * x - 6 * x ^ 2 + x ^ 3) / (3 * q x ^ 2)) (Set.Icc 0 1) :=
    eqOn_Icc_of_Ioc (contDiff_fullIIHCoeff (by decide) 1).continuous.continuousOn
      (ContinuousOn.div (by fun_prop) (by dsimp only [q]; fun_prop)
        fun y _ ↦ by have := hq y; positivity) fun x hx ↦ by
      rw [fullIIHCoeff_eq_div (by decide) 1 hx.1.ne',
        fullIIBCoeff_succ_of_le 0 (by linarith [hx.2]), Finset.Icc_self, Finset.sum_singleton,
        fullIIBCoeff_zero_of_le (by linarith [hx.2]), ha1, hs0, hs1]
      field_simp [hx.1.ne', (hq x).ne']; dsimp only [q]; ring
  have hint_h2 : ∫ x in (0 : ℝ)..(1 : ℝ), fullIIHCoeff 3 2 x = 5 / 18 - Real.log 3 / 9 := by
    have heq_Icc : Set.EqOn (fullIIHCoeff 3 2) (fun y : ℝ ↦
        (-27 + 144 * y - 189 * y ^ 2 + 90 * y ^ 3 - 18 * y ^ 4 + 2 * y ^ 5) /
          (9 * q y ^ 3)) (Set.Icc 0 1) :=
      eqOn_Icc_of_Ioc (contDiff_fullIIHCoeff (by decide) 2).continuous.continuousOn
        (ContinuousOn.div (by fun_prop) (by dsimp only [q]; fun_prop)
          fun y _ ↦ by have := hq y; positivity) fun y hy ↦ by
        rw [fullIIHCoeff_eq_div (by decide) 2 hy.1.ne',
          fullIIBCoeff_succ_of_le 1 (by linarith [hy.2]),
          Finset.sum_Icc_succ_top (by decide : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton,
          fullIIBCoeff_succ_of_le 0 (by linarith [hy.2]), Finset.Icc_self, Finset.sum_singleton,
          fullIIBCoeff_zero_of_le (by linarith [hy.2]), fullIIAlpha_three_two, hs0, hs1, hs2]
        field_simp [hy.1.ne', (hq y).ne']; dsimp only [q]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ ↦
        ((-3 / 2 : ℝ) * x + 3) / q x ^ 2 + ((1 / 3 : ℝ) * x - 11 / 6) / q x +
          (1 / 9 : ℝ) * Real.log (q x)) (fun x hx ↦ by
        rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hx
        have hden := (hq x).ne'; rw [heq_Icc hx]
        exact ((((((hasDerivAt_id' x).const_mul (-3 / 2 : ℝ)).add_const 3).div
          ((hqp x).pow 2) (pow_ne_zero 2 hden)).add
          ((((hasDerivAt_id' x).const_mul (1 / 3 : ℝ)).sub_const (11 / 6)).div (hqp x) hden)).add
          (((hqp x).log hden).const_mul (1 / 9 : ℝ))).congr_deriv
          (by field_simp [hden]; dsimp only [q]; simp only [Pi.pow_apply]; ring))
      (contDiff_fullIIHCoeff (by decide) 2).continuous.continuousOn.intervalIntegrable]
    dsimp only [q]; norm_num [Real.log_one]; ring
  rw [fullIIU_def, fullIIUBernoulliSum_def, show Finset.Icc 1 ((1 + 1) / 2) = {1} by decide]
  simp only [Finset.sum_singleton, show 2 * 1 = 2 from rfl, show 2 - 1 = 1 from rfl,
    Nat.factorial_two, Nat.cast_ofNat, iteratedDeriv_one, _root_.bernoulli_two]
  rw [fullIIAlpha_three_two, hint_h2, ha1, hh1_Icc ⟨zero_le_one, le_rfl⟩,
    hh1_Icc ⟨le_rfl, zero_le_one⟩, ha0, hh0_deriv 1 (by norm_num), hh0_deriv 0 (by norm_num)]
  dsimp only [q]; norm_num; ring
/-- **Explicit $d = 3$ asymptotic expansion of $\mathbb{E}[T_{N,1}]$ up to $O(\log N / N^2)$. -/
theorem integral_leastCollectedTime_asymptotic_three
    (pick : (N : ℕ) → (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N)
    [∀ N, IsLeastCollectedPicker N (pick N)] :
    (fun N : ℕ ↦ (∫ ω, (leastCollectedTime N (pick N) ω : ℝ) ∂(drawProcessMeasure N 3)) -
          ((N : ℝ) / 3 * Real.log N + (Real.eulerMascheroniConstant / 3 + cdConst 3) * (N : ℝ) -
            (1 / 3 : ℝ) * Real.log N + (1 - Real.eulerMascheroniConstant / 3 - cdConst 3) -
            (2 / 9 : ℝ) * (Real.log N / (N : ℝ)) +
            (7 / 27 - Real.log 3 / 9 - 2 * Real.eulerMascheroniConstant / 9) * ((N : ℝ)⁻¹)))
      =O[atTop] fun N : ℕ ↦ Real.log N / (N : ℝ) ^ 2 := by
  refine (integral_leastCollectedTime_full_asymptotic (by decide : 1 ≤ 3) 1 pick).congr
    (fun N ↦ ?_) (fun _ ↦ by push_cast; rfl)
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.cast_zero, neg_zero, zpow_zero, mul_one, Nat.cast_one, zpow_neg_one]
  rw [show fullIIAlpha 3 1 = -1 / 3 by linarith [fullIIAlpha_one (by decide : 1 ≤ 3)],
    show fullIIU 3 0 = 1 - Real.eulerMascheroniConstant / 3 - cdConst 3 by
      rw [fullIIU_zero (by decide : 1 ≤ 3), ddConst_three],
    fullIIAlpha_three_two, fullIIU_three_one]; push_cast; ring
/-- **Exact single-draw reduction ($d = 1$) (`\label{cor:d1}`)**. -/
theorem integral_leastCollectedTime_one {N : ℕ} (hN : 1 ≤ N)
    (pick : (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N)
    [IsLeastCollectedPicker N pick] :
    ∫ ω, (leastCollectedTime N pick ω : ℝ) ∂(drawProcessMeasure N 1) =
      (N : ℝ) * (harmonic N : ℝ) := by
  rw [integral_leastCollectedTime_eq_sum_inv_phaseSuccessProb le_rfl hN pick,
    harmonic_cast_eq_sum_Icc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_; obtain ⟨hj1, hjN⟩ := Finset.mem_Icc.mp hj
  have hj_ne : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [phaseSuccessProb_def, Nat.choose_one_right, Nat.choose_one_right,
    show 1 - ((N - j : ℕ) : ℝ) / (N : ℝ) = (j : ℝ) / (N : ℝ) by
      rw [Nat.cast_sub hjN]; field_simp [hN_ne]; ring]; field_simp [hj_ne, hN_ne]
/-- **Classical coupon-collector asymptotic collapse at $d = 1$ (`\label{cor:d1}`)**. -/
theorem integral_leastCollectedTime_one_asymptotic
    (pick : (N : ℕ) → (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N)
    [∀ N, IsLeastCollectedPicker N (pick N)] :
    (fun N : ℕ ↦ (∫ ω, (leastCollectedTime N (pick N) ω : ℝ) ∂(drawProcessMeasure N 1)) -
        ((N : ℝ) * Real.log N + Real.eulerMascheroniConstant * (N : ℝ) + 1 / 2))
      =O[atTop] fun N : ℕ ↦ 1 / (N : ℝ) := by
  refine Asymptotics.isBigO_iff.mpr ⟨1 / 6, ?_⟩; filter_upwards [eventually_ge_atTop 1] with N hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  rw [Real.norm_of_nonneg (div_nonneg zero_le_one hN_pos.le), Real.norm_eq_abs,
    integral_leastCollectedTime_one hN (pick N), show (N : ℝ) * (harmonic N : ℝ) -
      ((N : ℝ) * Real.log N + Real.eulerMascheroniConstant * (N : ℝ) + 1 / 2) =
      (N : ℝ) * ((harmonic N : ℝ) - Real.log N - Real.eulerMascheroniConstant -
        1 / (2 * (N : ℝ))) by field_simp [hN_pos.ne']; ring, abs_mul, abs_of_pos hN_pos]
  exact (mul_le_mul_of_nonneg_left
    (Real.abs_harmonic_sub_log_sub_eulerMascheroni_sub_half_div_le hN) hN_pos.le).trans_eq
    (by field_simp [hN_pos.ne'])
/-! ### 5. Second-Order Variance Asymptotic Expansion (`\label{thm:varII}`) -/
private lemma sum_inv_phaseSuccessProb_sq_asymptotic {d : ℕ} (hd : 1 ≤ d) : (fun N : ℕ ↦
        (∑ j ∈ Finset.Icc 1 N, ((phaseSuccessProb N d j) ^ 2)⁻¹) -
          ((Real.pi ^ 2 / 6) * ((N : ℝ) ^ 2 / (d : ℝ) ^ 2) +
            (((d : ℝ) - 1) / (d : ℝ) ^ 2) * (N : ℝ) * Real.log N))
      =O[atTop] fun N : ℕ ↦ (N : ℝ) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega); have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  obtain ⟨C₁, hC₁_nn, hC₁⟩ := abs_inv_sN_sub_sum_le hd 1
  let c_d : ℝ := ((d : ℝ) - 1) / (2 * (d : ℝ)); let s_d : ℝ := ((d : ℝ) - 1) / (d : ℝ) ^ 2
  let K_lip : ℝ := smoothIccBound (contDiff_fullIIHCoeff hd 0) 1
  let K_rem : ℝ := 1 + smoothIccBound (contDiff_fullIIHCoeff hd 1) 0 + C₁
  let K_res : ℝ := (2 / (d : ℝ)) * K_lip + (((d : ℝ) - 1) / (d : ℝ)) * (K_lip + K_rem) +
    (K_lip + K_rem) ^ 2 + (2 / (d : ℝ)) * K_rem * (Real.pi ^ 2 / 6 + 1)
  refine Asymptotics.isBigO_iff.mpr ⟨2 / (d : ℝ) ^ 2 + s_d * 2 + c_d ^ 2 + K_res, ?_⟩
  filter_upwards [eventually_ge_atTop (max d 3)] with N hN
  have hdN : d ≤ N := le_trans (le_max_left _ _) hN
  have hN1 : 1 ≤ N := by have := le_max_right d 3; omega
  have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega); have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  rw [Real.norm_of_nonneg hN_pos.le, Real.norm_eq_abs]
  let eta : ℕ → ℝ := fun j ↦ (phaseSuccessProb N d j)⁻¹ - ((N : ℝ) / ((d : ℝ) * (j : ℝ)) + c_d)
  have heta_bd : ∀ j ∈ Finset.Icc 1 N, |eta j| ≤ K_lip * ((j : ℝ) / (N : ℝ)) + K_rem * (j : ℝ)⁻¹ :=
    fun j hj ↦ by
      obtain ⟨hj1, hjN⟩ := Finset.mem_Icc.mp hj
      have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
      let xj : ℝ := (j : ℝ) / (N : ℝ); let a1 : ℝ := -c_d
      have hx0 : 0 < xj := div_pos hj_pos hN_pos
      have hx1 : xj ≤ 1 := (div_le_one hN_pos).mpr (by exact_mod_cast hjN)
      have hbd1 := hC₁ hdN hx0 hx1; rw [Finset.sum_range_succ, Finset.sum_range_one] at hbd1
      simp only [Nat.cast_zero, neg_zero, zpow_zero, mul_one, Nat.cast_one, zpow_neg_one,
        fullIIAlpha_zero hd, fullIIAlpha_one hd] at hbd1
      have ha1_le : |a1| ≤ 1 := by
        have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
        dsimp only [a1, c_d]; rw [abs_neg, abs_div, abs_of_pos (by positivity : 0 < 2 * (d : ℝ)),
          div_le_one (by positivity), abs_of_nonneg (by linarith)]; linarith
      have hlip : |fullIIHCoeff d 0 xj - c_d| ≤ K_lip * xj := by
        rw [← show fullIIHCoeff d 0 0 = c_d by
          rw [fullIIHCoeff_zero_eq_cdIntegrand hd ⟨le_rfl, zero_le_one⟩, cdIntegrand_zero hd]]
        simpa [Real.norm_eq_abs, abs_of_nonneg hx0.le] using
          Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f' := deriv (fullIIHCoeff d 0))
            (C := K_lip) (fun y _ ↦ (((contDiff_fullIIHCoeff hd 0).differentiable
              (by decide)) y).hasDerivAt.hasDerivWithinAt)
            (fun y hy ↦ by rw [Real.norm_eq_abs, ← iteratedDeriv_one]
                           exact abs_iteratedDeriv_le_smoothIccBound _ 1 hy)
            (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨hx0.le, hx1⟩
      have hterm1 : |(1 - prodFactor d xj (N : ℝ))⁻¹ - ((1 / (d : ℝ) / xj + fullIIHCoeff d 0 xj) +
            (a1 / xj + fullIIHCoeff d 1 xj) * (N : ℝ)⁻¹)| ≤ C₁ * (j : ℝ)⁻¹ := by
        dsimp only [a1, c_d, prodFactor] at hbd1 ⊢; rw [neg_div] at hbd1
        refine hbd1.trans ?_; dsimp only [xj]
        rw [div_eq_mul_inv, show (((j : ℝ) / (N : ℝ)) * (N : ℝ) ^ (1 + 1))⁻¹ =
          (j : ℝ)⁻¹ * (N : ℝ)⁻¹ by field_simp [hj_pos.ne', hN_ne]]
        exact mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hN_ge1)) hC₁_nn
      have hterm4 : |iteratedDeriv 0 (fullIIHCoeff d 1) xj * (N : ℝ)⁻¹| ≤
          smoothIccBound (contDiff_fullIIHCoeff hd 1) 0 * (j : ℝ)⁻¹ := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hN_pos)]
        exact mul_le_mul (abs_iteratedDeriv_le_smoothIccBound _ 0 ⟨hx0.le, hx1⟩)
          (inv_anti₀ hj_pos (by exact_mod_cast hjN)) (inv_nonneg.mpr hN_pos.le)
          (smoothIccBound_nonneg _ 0)
      have hterm3 : |a1 * (j : ℝ)⁻¹| ≤ (j : ℝ)⁻¹ := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hj_pos), mul_comm]
        exact mul_le_of_le_one_right (inv_nonneg.mpr hj_pos.le) ha1_le
      rw [show eta j =
          ((1 - prodFactor d xj (N : ℝ))⁻¹ - ((1 / (d : ℝ) / xj + fullIIHCoeff d 0 xj) +
            (a1 / xj + fullIIHCoeff d 1 xj) * (N : ℝ)⁻¹)) + (fullIIHCoeff d 0 xj - c_d) +
          a1 * (j : ℝ)⁻¹ + fullIIHCoeff d 1 xj * (N : ℝ)⁻¹ by
        dsimp only [eta, xj, a1, c_d]; rw [phaseSuccessProb_eq_one_sub_prodFactor hdN hj1 hjN]
        field_simp [hj_pos.ne', hN_ne, hd_ne]; ring, ← iteratedDeriv_zero (f := fullIIHCoeff d 1)]
      exact ((abs_add4_le _ _ _ _).trans (add_le_add (add_le_add (add_le_add hterm1 hlip)
        hterm3) hterm4)).trans_eq (by dsimp only [K_rem, xj]; ring)
  have hharm_sub_log : |(harmonic N : ℝ) - Real.log N| ≤ 2 := by
    have hbd := abs_le.mp (Real.abs_harmonic_sub_log_sub_eulerMascheroni_sub_half_div_le hN1)
    have h1 : 1 / (2 * (N : ℝ)) ≤ 1 / 2 :=
      (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)
    have h2 : 1 / (6 * (N : ℝ) ^ 2) ≤ 1 / 6 :=
      (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by nlinarith)
    exact abs_le.mpr ⟨by linarith [hbd.1, Real.one_half_lt_eulerMascheroniConstant,
      (by positivity : 0 ≤ 1 / (2 * (N : ℝ)))], by linarith [hbd.2,
      Real.eulerMascheroniConstant_lt_two_thirds, (by positivity : 0 ≤ 1 / (6 * (N : ℝ) ^ 2))]⟩
  have hbasel_sub : |(∑ j ∈ Finset.Icc 1 N, 1 / (j : ℝ) ^ 2) - Real.pi ^ 2 / 6| ≤ 2 / (N : ℝ) := by
    have hbd := abs_le.mp (Real.abs_sum_Icc_one_div_sq_sub_pi_sq_div_six_add_inv_le hN1)
    have := div_le_div_of_nonneg_left zero_le_one hN_pos (by nlinarith : (N : ℝ) ≤ N ^ 2)
    have h2N : 2 / (N : ℝ) = 1 / N + 1 / N := by ring
    exact abs_le.mpr ⟨by linarith [hbd.1], by linarith [hbd.2]⟩
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hKrem_nn : 0 ≤ K_rem := by
    have := smoothIccBound_nonneg (contDiff_fullIIHCoeff hd 1) 0; dsimp only [K_rem]; positivity
  have hsum_id : (∑ j ∈ Finset.Icc 1 N, ((phaseSuccessProb N d j) ^ 2)⁻¹) =
      ((N : ℝ) ^ 2 / (d : ℝ) ^ 2) * (∑ j ∈ Finset.Icc 1 N, 1 / (j : ℝ) ^ 2) +
      s_d * (N : ℝ) * (harmonic N : ℝ) + (N : ℝ) * c_d ^ 2 + ∑ j ∈ Finset.Icc 1 N,
        ((2 * (N : ℝ) / ((d : ℝ) * (j : ℝ))) * eta j + 2 * c_d * eta j + eta j ^ 2) := by
    rw [Finset.sum_congr rfl (g := fun j : ℕ ↦ ((N : ℝ) ^ 2 / (d : ℝ) ^ 2) * (1 / (j : ℝ) ^ 2) +
        s_d * (N : ℝ) * (j : ℝ)⁻¹ + c_d ^ 2 +
        ((2 * (N : ℝ) / ((d : ℝ) * (j : ℝ))) * eta j + 2 * c_d * eta j + eta j ^ 2)) fun j hj ↦ by
      have hj_ne : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hj).1; omega)
      rw [← inv_pow, show (phaseSuccessProb N d j)⁻¹ =
        (N : ℝ) / ((d : ℝ) * (j : ℝ)) + c_d + eta j by dsimp only [eta]; ring]
      dsimp only [s_d, c_d]; field_simp [hj_ne, hd_ne]; ring]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← harmonic_cast_eq_sum_Icc,
      Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  rw [show (∑ j ∈ Finset.Icc 1 N, ((phaseSuccessProb N d j) ^ 2)⁻¹) - _ =
      ((N : ℝ) ^ 2 / (d : ℝ) ^ 2) * ((∑ j ∈ Finset.Icc 1 N, 1 / (j : ℝ) ^ 2) - Real.pi ^ 2 / 6) +
      s_d * (N : ℝ) * ((harmonic N : ℝ) - Real.log N) + (N : ℝ) * c_d ^ 2 +
      ∑ j ∈ Finset.Icc 1 N, ((2 * (N : ℝ) / ((d : ℝ) * (j : ℝ))) * eta j +
        2 * c_d * eta j + eta j ^ 2) by dsimp only [s_d] at hsum_id ⊢; linarith [hsum_id]]
  refine ((abs_add4_le _ _ _ _).trans (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_)).trans_eq
    (by ring : (2 / (d : ℝ) ^ 2) * (N : ℝ) + s_d * (N : ℝ) * 2 + c_d ^ 2 * (N : ℝ) +
      K_res * (N : ℝ) = (2 / (d : ℝ) ^ 2 + s_d * 2 + c_d ^ 2 + K_res) * (N : ℝ))
  · rw [abs_mul, abs_of_pos (by positivity : 0 < (N : ℝ) ^ 2 / (d : ℝ) ^ 2)]
    exact (mul_le_mul_of_nonneg_left hbasel_sub (by positivity)).trans_eq
      (by field_simp [hN_ne, hd_ne])
  · rw [abs_mul, abs_mul, abs_of_nonneg (by dsimp only [s_d]; positivity), abs_of_pos hN_pos]
    exact (mul_le_mul_of_nonneg_left hharm_sub_log (by positivity)).trans_eq (by ring)
  · rw [abs_mul, abs_of_pos hN_pos, abs_of_nonneg (sq_nonneg _), mul_comm]
  · let bound_j : ℕ → ℝ := fun j ↦ (2 / (d : ℝ)) * K_lip + 2 * c_d * (K_lip + K_rem) +
      (K_lip + K_rem) ^ 2 + (2 / (d : ℝ)) * K_rem * ((N : ℝ) / (j : ℝ) ^ 2)
    refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (g := bound_j)
      fun j hj ↦ ?_)).trans ?_
    · obtain ⟨hj1, hjN⟩ := Finset.mem_Icc.mp hj
      have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
      have heta_c : |eta j| ≤ K_lip + K_rem := (heta_bd j hj).trans (add_le_add
        (mul_le_of_le_one_right (smoothIccBound_nonneg _ 1)
          ((div_le_one hN_pos).mpr (by exact_mod_cast hjN)))
        (mul_le_of_le_one_right hKrem_nn (inv_le_one_of_one_le₀ (by exact_mod_cast hj1))))
      refine ((abs_add3_le _ _ _).trans (add_le_add (add_le_add
        (by rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * (N : ℝ) / ((d : ℝ) * (j : ℝ)))]
            exact mul_le_mul_of_nonneg_left (heta_bd j hj) (by positivity))
        (by rw [abs_mul, abs_of_nonneg (by dsimp only [c_d]; positivity : 0 ≤ 2 * c_d)]
            exact mul_le_mul_of_nonneg_left heta_c (by dsimp only [c_d]; positivity)))
        ((abs_pow (eta j) 2).trans_le (pow_le_pow_left₀ (abs_nonneg _) heta_c 2)))).trans_eq
        (by dsimp only [bound_j]; field_simp [hj_pos.ne', hN_ne, hd_ne]; ring :
          (2 * (N : ℝ) / ((d : ℝ) * (j : ℝ))) *
              (K_lip * ((j : ℝ) / (N : ℝ)) + K_rem * (j : ℝ)⁻¹) +
            2 * c_d * (K_lip + K_rem) + (K_lip + K_rem) ^ 2 = bound_j j)
    · dsimp only [bound_j]; rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
        Nat.add_sub_cancel, nsmul_eq_mul, ← Finset.mul_sum,
        show (∑ j ∈ Finset.Icc 1 N, (N : ℝ) / (j : ℝ) ^ 2) =
          (N : ℝ) * ∑ j ∈ Finset.Icc 1 N, 1 / (j : ℝ) ^ 2 by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring, ← mul_assoc]
      have hbasel_le : ∑ j ∈ Finset.Icc 1 N, 1 / (j : ℝ) ^ 2 ≤ Real.pi ^ 2 / 6 + 1 := by
        have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast (le_max_right d 3).trans hN
        have : 2 / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr (by linarith); rw [abs_le] at hbasel_sub
        linarith [hbasel_sub.2]
      exact (add_le_add_right (mul_le_mul_of_nonneg_left hbasel_le
        (by positivity : 0 ≤ (2 / (d : ℝ)) * K_rem * (N : ℝ))) _).trans_eq
        (by dsimp only [K_res, c_d]; field_simp [hd_ne])
/-- Second-order asymptotic expansion of the variance of $T_{N,1}$ (`\label{thm:varII}`,
`\label{varII}`). -/
theorem variance_leastCollectedTime_asymptotic {d : ℕ} (hd : 1 ≤ d)
    (pick : (N : ℕ) → (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N)
    [∀ N, IsLeastCollectedPicker N (pick N)] :
    (fun N : ℕ ↦ variance (fun ω ↦ (leastCollectedTime N (pick N) ω : ℝ)) (drawProcessMeasure N d) -
          ((Real.pi ^ 2 / 6) * ((N : ℝ) ^ 2 / (d : ℝ) ^ 2) -
            (1 / (d : ℝ) ^ 2) * (N : ℝ) * Real.log N))
      =O[atTop] fun N : ℕ ↦ (N : ℝ) := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let c₁ := Real.eulerMascheroniConstant / (d : ℝ) + cdConst d
  let c₂ := ((d : ℝ) - 1) / (2 * (d : ℝ))
  have hmean_O : (fun N : ℕ ↦
      (∫ ω, (leastCollectedTime N (pick N) ω : ℝ) ∂(drawProcessMeasure N d)) -
        (N : ℝ) / (d : ℝ) * Real.log N) =O[atTop] fun N : ℕ ↦ (N : ℝ) := by
    have h1 := (integral_leastCollectedTime_asymptotic_four_term hd pick).trans
      (Asymptotics.isBigO_iff.mpr ⟨1, by
        filter_upwards [eventually_ge_atTop 1] with N hN
        have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
        have hln_nn : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
        rw [Real.norm_of_nonneg (div_nonneg hln_nn hN_pos.le),
          Real.norm_of_nonneg hN_pos.le, one_mul]
        exact ((div_le_one hN_pos).mpr (Real.log_le_self hN_pos.le)).trans (by exact_mod_cast hN)⟩ :
        (fun N : ℕ ↦ Real.log N / (N : ℝ)) =O[atTop] fun N : ℕ ↦ (N : ℝ))
    have h2 : (fun N : ℕ ↦ c₁ * (N : ℝ) - c₂ * Real.log N + ddConst d)
        =O[atTop] fun N : ℕ ↦ (N : ℝ) :=
      Asymptotics.isBigO_iff.mpr ⟨|c₁| + |c₂| + |ddConst d|, by
        filter_upwards [eventually_ge_atTop 1] with N hN
        have hN_nn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
        have hln_nn : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
        have htri : |c₁ * (N : ℝ) - c₂ * Real.log N + ddConst d| ≤
            |c₁| * (N : ℝ) + |c₂| * Real.log N + |ddConst d| := by
          refine (abs_add3_le (c₁ * (N : ℝ)) (-(c₂ * Real.log N)) (ddConst d)).trans_eq ?_
          rw [abs_mul, abs_neg, abs_mul, abs_of_nonneg hN_nn, abs_of_nonneg hln_nn]
        rw [Real.norm_of_nonneg hN_nn, Real.norm_eq_abs]
        nlinarith [abs_nonneg c₁, abs_nonneg c₂, abs_nonneg (ddConst d),
          mul_le_mul_of_nonneg_left (Real.log_le_self hN_nn) (abs_nonneg c₂),
          mul_le_mul_of_nonneg_left (by exact_mod_cast hN : (1 : ℝ) ≤ N)
            (abs_nonneg (ddConst d))]⟩
    exact (h1.add h2).congr' (EventuallyEq.of_eq (funext fun N ↦ by ring)) EventuallyEq.rfl
  refine ((sum_inv_phaseSuccessProb_sq_asymptotic hd).sub hmean_O).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop d] with N hdN
  rw [variance_leastCollectedTime_eq_sum_inv_sq_sub_integral hd hdN (pick N)]
  field_simp [hd_ne]; ring
end Papers.arxiv_2607_01463
