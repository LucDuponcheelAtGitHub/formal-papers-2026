module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daeyeoul Kim, Zekiye Pinar Cihan, Zeynep
   Demirkol Ozkaya, Ilker Inam, "On a Diophantine Equation with Jacobsthal and Fibonacci
   Numbers", arXiv:2607.20763v1, https://arxiv.org/abs/2607.20763, DOI:
   https://doi.org/10.15672/hujms.1823402. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_20763.MatveevBounds
public import Papers.arxiv_2607_20763.LogBounds

/-!
# Dujella–Pethő Index Reduction ($k \le 110$, $l \le 114$, $m \le 236$)

Sequential Dujella–Pethő continued-fraction reduction (Section 4 of `arXiv:2607.20763v1`) from
`max_index_lt_bound_of_le` ($m < 5.93 \times 10^{42}$, which uses
`PaperLib.NumberField.matveev_linearForm_log`) to $k \le 110$, $l \le 114$, and $m \le 236$ for all
positive-integer solutions $(k, l, m, n)$ of $F_k F_l F_m = J_n$; the linear-form and $\varepsilon$
bounds use only standard Lean axioms.

## Main declarations

- `tau`, `muOne`, `muTwo`, `muThree`, `gammaOne`, `gammaTwo`, `gammaThree`: linear-form items.
- `linearFormOne_pos_and_lt`, `linearFormTwo_pos_and_lt`, `linearFormThree_pos_and_lt`: upper
  bounds on $|n\tau - v + \mu_i|$.
- `stepOne_eps_gt`, `stepTwo_eps_gt_q91`, `stepTwo_eps_gt_q92`, `stepThree_eps_gt_q93`,
  `stepThree_eps_gt_q92`: certified Dujella–Pethő $\varepsilon$ lower bounds.
- `reduced_k_le_of_le`, `reduced_l_le_of_le`, `reduced_m_le_of_le`, `reduced_m_le`: index bounds.

## Source correspondence

- `Hjms-arxiv.tex` (Section 4, line 109):
  `tau`, `muOne`, `muTwo`, `muThree`, `gammaOne`, `gammaTwo`, `gammaThree`,
  `linearForm*_pos_and_lt`, `step*_eps_gt*`, `reduced_k_le_of_le`, `reduced_l_le_of_le`,
  `reduced_m_le_of_le`, `reduced_m_le`.

## Formalization Notes

See `README.md#formalization-notes` (and `erratum_*` witnesses in `MainTheorem.lean`) for
Section 4 (`Hjms-arxiv.tex`, line 109) repairs: Step 1's invalid $\Gamma_1$ sign/exponential
inequalities and omitted $2^3$ factor inside $H$ in Lemma 3.2 (producing $m < 2.94 \times 10^{43}$,
$M_1 = 6.13 \times 10^{43}$, and $\varepsilon_1 = 0.284374$, repaired directly via Lemma 4.2 with
$M_1 = 1.2351 \times 10^{43}$); Step 2's invalid $e^{|\Gamma_2|}|\Lambda_2| < 3.84/\alpha^{2l}$,
dropped $l$ in $|n\tau - m + \mu|$, and negative $\varepsilon_2$ at $k \in \{9, 55, 98, 99\}$
(repaired via `q92`); Step 3's omitted $\Gamma_3 < 0$ case, inflated $M_3 = 2.04107 \times 10^{43}$,
and negative $\varepsilon_3$ on `q92` (repaired via $M_3 = 4.12 \times 10^{42}$, `q93`, and six
`q92` fallbacks); and the reversed Dujella–Pethő inequality signs at the end of each step.
-/

public section

namespace Papers.arxiv_2607_20763

/-! ### Linear forms $\Gamma_1, \Gamma_2, \Gamma_3$ and parameters $\tau, \mu_1, \mu_2, \mu_3$ -/

/-- Slope parameter $\tau = \log 2 / \log \varphi$. -/
noncomputable def tau : ℝ := Real.log 2 / Real.log Real.goldenRatio

/-- Definitional equality for `tau`. -/
theorem tau_def : tau = Real.log 2 / Real.log Real.goldenRatio := by rfl

/-- First inhomogeneous shift $\mu_1 = \log(5\sqrt{5}/3) / \log \varphi$. -/
noncomputable def muOne : ℝ := Real.log (5 * Real.sqrt 5 / 3) / Real.log Real.goldenRatio

/-- Definitional equality for `muOne`. -/
theorem muOne_def : muOne = Real.log (5 * Real.sqrt 5 / 3) / Real.log Real.goldenRatio := by rfl

/-- Second inhomogeneous shift $\mu_2(k) = \log(5 / (3 F_k)) / \log \varphi$. -/
noncomputable def muTwo (k : ℕ) : ℝ :=
  Real.log (5 / (3 * (Nat.fib k : ℝ))) / Real.log Real.goldenRatio

/-- Definitional equality for `muTwo`. -/
theorem muTwo_def (k : ℕ) :
    muTwo k = Real.log (5 / (3 * (Nat.fib k : ℝ))) / Real.log Real.goldenRatio := by rfl

/-- Third inhomogeneous shift $\mu_3(k, l) = \log(\sqrt{5} / (3 F_k F_l)) / \log \varphi$. -/
noncomputable def muThree (k l : ℕ) : ℝ :=
  Real.log (Real.sqrt 5 / (3 * (Nat.fib k : ℝ) * (Nat.fib l : ℝ))) / Real.log Real.goldenRatio

/-- Definitional equality for `muThree`. -/
theorem muThree_def (k l : ℕ) :
    muThree k l = Real.log (Real.sqrt 5 / (3 * (Nat.fib k : ℝ) * (Nat.fib l : ℝ))) /
      Real.log Real.goldenRatio := by rfl

/-- First linear form $\Gamma_1 = n\log 2 - (k+l+m)\log\varphi + \log(5\sqrt{5}/3)$. -/
noncomputable def gammaOne (k l m n : ℕ) : ℝ :=
  (n : ℝ) * Real.log 2 - ((k + l + m : ℕ) : ℝ) * Real.log Real.goldenRatio +
    Real.log (5 * Real.sqrt 5 / 3)

/-- Definitional equality for `gammaOne`. -/
theorem gammaOne_def (k l m n : ℕ) :
    gammaOne k l m n = (n : ℝ) * Real.log 2 - ((k + l + m : ℕ) : ℝ) * Real.log Real.goldenRatio +
      Real.log (5 * Real.sqrt 5 / 3) := by rfl

/-- Second linear form $\Gamma_2 = n\log 2 - (l+m)\log\varphi + \log(5/(3 F_k))$. -/
noncomputable def gammaTwo (k l m n : ℕ) : ℝ :=
  (n : ℝ) * Real.log 2 - ((l + m : ℕ) : ℝ) * Real.log Real.goldenRatio +
    Real.log (5 / (3 * (Nat.fib k : ℝ)))

/-- Definitional equality for `gammaTwo`. -/
theorem gammaTwo_def (k l m n : ℕ) :
    gammaTwo k l m n = (n : ℝ) * Real.log 2 - ((l + m : ℕ) : ℝ) * Real.log Real.goldenRatio +
      Real.log (5 / (3 * (Nat.fib k : ℝ))) := by rfl

/-- Third linear form $\Gamma_3 = n\log 2 - m\log\varphi + \log(\sqrt{5}/(3 F_k F_l))$. -/
noncomputable def gammaThree (k l m n : ℕ) : ℝ :=
  (n : ℝ) * Real.log 2 - (m : ℝ) * Real.log Real.goldenRatio +
    Real.log (Real.sqrt 5 / (3 * (Nat.fib k : ℝ) * (Nat.fib l : ℝ)))

/-- Definitional equality for `gammaThree`. -/
theorem gammaThree_def (k l m n : ℕ) :
    gammaThree k l m n = (n : ℝ) * Real.log 2 - (m : ℝ) * Real.log Real.goldenRatio +
      Real.log (Real.sqrt 5 / (3 * (Nat.fib k : ℝ) * (Nat.fib l : ℝ))) := by rfl

private lemma abs_lt_one_point_five_mul_of_abs_exp_sub_one_lt {g B : ℝ} (hg : g ≠ 0)
    (hlt : |Real.exp g - 1| < 1 / 3) (hB : |Real.exp g - 1| ≤ B) : |g| < 1.5 * B := by
  have hB_pos : 0 < B := (abs_pos.mpr (sub_ne_zero.mpr fun h =>
    hg (by simpa using congrArg Real.log h))).trans_le hB
  rcases lt_trichotomy g 0 with hg_neg | rfl | hg_pos
  · have h1m : 1 - Real.exp g = |Real.exp g - 1| := by
      rw [abs_of_neg (sub_neg.mpr (Real.exp_lt_one_iff.mpr hg_neg))]; ring
    have hexp : Real.exp (-g) < 1.5 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos g) (by norm_num)]; linarith
    have hfac : Real.exp (-g) - 1 = (1 - Real.exp g) * Real.exp (-g) := by
      rw [Real.exp_neg]; field_simp [(Real.exp_pos g).ne']
    calc |g| = -g := abs_of_neg hg_neg
      _ < |Real.exp g - 1| * Real.exp (-g) := by
          rw [← h1m, ← hfac]; linarith [Real.add_one_lt_exp (neg_ne_zero.mpr hg)]
      _ < 1.5 * B := by nlinarith [mul_le_mul_of_nonneg_right hB (Real.exp_pos (-g)).le]
  · exact absurd rfl hg
  · rw [abs_of_pos hg_pos]
    linarith [Real.add_one_lt_exp hg, (le_abs_self (Real.exp g - 1)).trans hB]

private lemma exp_gammaOne_sub_one (k l m n : ℕ) :
    Real.exp (gammaOne k l m n) - 1 = lambdaOne k l m n := by
  rw [gammaOne_def, lambdaOne_def, Real.exp_add, Real.exp_sub, Real.exp_nat_mul,
    Real.exp_nat_mul, Real.exp_log two_pos, Real.exp_log Real.goldenRatio_pos,
    Real.exp_log (by positivity)]; ring

private lemma exp_gammaTwo_sub_one {k : ℕ} (hk : 0 < k) (l m n : ℕ) :
    Real.exp (gammaTwo k l m n) - 1 = -lambdaTwo k l m n := by
  have hfk : (0 : ℝ) < Nat.fib k := Nat.cast_pos.mpr (Nat.fib_pos.mpr hk)
  rw [gammaTwo_def, lambdaTwo_def, Real.exp_add, Real.exp_sub, Real.exp_nat_mul,
    Real.exp_nat_mul, Real.exp_log two_pos, Real.exp_log Real.goldenRatio_pos,
    Real.exp_log (by positivity), zpow_neg, zpow_natCast]; ring

private lemma exp_gammaThree_sub_one {k l : ℕ} (hk : 0 < k) (hl : 0 < l) (m n : ℕ) :
    Real.exp (gammaThree k l m n) - 1 = lambdaThree k l m n := by
  have hfk : (0 : ℝ) < Nat.fib k := Nat.cast_pos.mpr (Nat.fib_pos.mpr hk)
  have hfl : (0 : ℝ) < Nat.fib l := Nat.cast_pos.mpr (Nat.fib_pos.mpr hl)
  rw [gammaThree_def, lambdaThree_def, Real.exp_add, Real.exp_sub, Real.exp_nat_mul,
    Real.exp_nat_mul, Real.exp_log two_pos, Real.exp_log Real.goldenRatio_pos,
    Real.exp_log (by positivity), zpow_neg, zpow_natCast]; ring

private lemma one_point_six_one_eight_lt_goldenRatio : (1.618 : ℝ) < Real.goldenRatio := by
  have h5 : (2.236 : ℝ) < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  rw [Real.goldenRatio]; linarith

private lemma abs_lambdaTwo_le_of_le {k l m n : ℕ} (h : IsFibProdJacobsthal k l m n)
    (hlm : l ≤ m) :
    |lambdaTwo k l m n| ≤ 4.05 * Real.goldenRatio ^ (-(2 * (l : ℤ))) := by
  rcases eq_or_lt_of_le hlm with rfl | hlt
  · obtain ⟨hk, _, _, _, heq⟩ := h
    have hφ := Real.goldenRatio_pos
    have hfk_pos : (1 : ℝ) ≤ (Nat.fib k : ℝ) := by exact_mod_cast Nat.fib_pos.mpr hk
    set ul : ℝ := (Real.goldenConj / Real.goldenRatio) ^ l
    have hdiv : Real.goldenConj / Real.goldenRatio = (-1 : ℝ) * Real.goldenRatio ^ (-2 : ℤ) := by
      rw [show Real.goldenConj = -Real.goldenRatio⁻¹ by linarith [Real.inv_goldenRatio],
        div_eq_mul_inv, neg_mul, ← mul_inv, ← sq, zpow_neg, show (2 : ℤ) = (2 : ℕ) by rfl,
        zpow_natCast]; ring
    have hul_abs : |ul| = Real.goldenRatio ^ (-(2 * (l : ℤ))) := by
      dsimp [ul]; rw [hdiv, mul_pow, ← zpow_natCast (Real.goldenRatio ^ (-2 : ℤ)), ← zpow_mul,
        neg_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (zpow_pos hφ _)]
    have hfib_l : (Nat.fib l : ℝ) = Real.goldenRatio ^ l * (1 - ul) / Real.sqrt 5 := by
      rw [fib_eq_binet, Real.goldenRatio_sub_goldenConj, mul_sub, mul_one]
      simp only [ul, ← mul_pow, mul_div_cancel₀ _ hφ.ne']
    have h5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
    have hcast : (Nat.fib k : ℝ) * Real.goldenRatio ^ (l + l) * ((1 - ul) * (1 - ul)) / 5 =
        ((2 : ℝ) ^ n - (-1 : ℝ) ^ n) / 3 := by
      have h0 : (Nat.fib k : ℝ) * (Nat.fib l : ℝ) * (Nat.fib l : ℝ) =
          ((2 : ℝ) ^ n - (-1 : ℝ) ^ n) / 3 := by
        rw [← jacobsthal_eq_closed_form n]; exact_mod_cast heq
      rw [← h0, hfib_l, pow_add]; (conv_lhs => arg 2; rw [← h5]); ring
    have hlam : lambdaTwo k l l n = ul + ul - ul * ul -
        (-1 : ℝ) ^ n * 5 / (3 * (Nat.fib k : ℝ) * Real.goldenRatio ^ (l + l)) := by
      rw [lambdaTwo_def, zpow_neg, zpow_natCast]
      have : (1 - ul) * (1 - ul) = 1 - ul - ul + ul * ul := by ring
      field_simp [pow_ne_zero (l + l) hφ.ne', (by linarith : (Nat.fib k : ℝ) ≠ 0)] at hcast ⊢
      linarith
    have hul2 :
        |ul * ul| ≤ Real.goldenRatio ^ (-2 : ℤ) * Real.goldenRatio ^ (-(2 * (l : ℤ))) := by
      rw [abs_mul, hul_abs, ← zpow_add₀ hφ.ne', ← zpow_add₀ hφ.ne']
      exact zpow_le_zpow_right₀ Real.one_lt_goldenRatio.le (by omega)
    have hlast : |(-1 : ℝ) ^ n * 5 / (3 * (Nat.fib k : ℝ) * Real.goldenRatio ^ (l + l))| ≤
        (5 / 3) * Real.goldenRatio ^ (-(2 * (l : ℤ))) := by
      rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 5),
        abs_of_pos (by positivity : (0 : ℝ) < 3 * (Nat.fib k : ℝ) * Real.goldenRatio ^ (l + l)),
        show Real.goldenRatio ^ (l + l) = Real.goldenRatio ^ (2 * (l : ℤ)) by
          rw [← zpow_natCast]; congr 1; push_cast; ring, div_le_iff₀ (by positivity), zpow_neg]
      field_simp [(zpow_pos hφ (2 * (l : ℤ))).ne']; nlinarith
    have htri : |lambdaTwo k l l n| ≤ |ul| + |ul| + |ul * ul| +
        |(-1 : ℝ) ^ n * 5 / (3 * (Nat.fib k : ℝ) * Real.goldenRatio ^ (l + l))| := by
      rw [hlam]; linarith [abs_sub (ul + ul - ul * ul)
        ((-1 : ℝ) ^ n * 5 / (3 * (Nat.fib k : ℝ) * Real.goldenRatio ^ (l + l))),
        abs_sub (ul + ul) (ul * ul), abs_add_le ul ul]
    have hφ_m2 : Real.goldenRatio ^ (-2 : ℤ) < (0.382 : ℝ) := by
      rw [zpow_neg, show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast,
        inv_lt_comm₀ (pow_pos hφ 2) (by norm_num)]
      nlinarith [one_point_six_one_eight_lt_goldenRatio]
    linarith [mul_le_mul_of_nonneg_right
      (by linarith : 1 + 1 + Real.goldenRatio ^ (-2 : ℤ) + 5 / 3 ≤ (4.05 : ℝ))
      (zpow_nonneg hφ.le (-(2 * (l : ℤ))))]
  · exact (abs_lambdaTwo_lt h hlt).le.trans
      (mul_le_mul_of_nonneg_right (by norm_num) (zpow_nonneg Real.goldenRatio_pos.le _))

private lemma goldenRatio_pow_three_gt : (4.236 : ℝ) < Real.goldenRatio ^ 3 := by
  rw [goldenRatio_pow_eq_fib_mul_add 2]; norm_num [Nat.fib_add_two]
  linarith [one_point_six_one_eight_lt_goldenRatio]

private lemma linearForm_pos_and_lt_of_exp_bound {g C A P : ℝ} {w w₀ : ℕ}
    (hw : w₀ ≤ w) (hne : g ≠ 0) (hB : |Real.exp g - 1| ≤ C * Real.goldenRatio ^ (-(w : ℤ)))
    (hP_gt : P < Real.goldenRatio ^ w₀) (hP_pos : 0 < P) (hCP : 3 * C < P)
    (hCA : 1.5 * C < A * Real.log Real.goldenRatio) :
    0 < |g / Real.log Real.goldenRatio| ∧
      |g / Real.log Real.goldenRatio| < A * Real.goldenRatio ^ (-(w : ℤ)) := by
  have hlogφ := Real.log_pos Real.one_lt_goldenRatio
  have hinv : Real.goldenRatio ^ (-(w : ℤ)) < 1 / P :=
    (zpow_le_zpow_right₀ Real.one_lt_goldenRatio.le (by omega : -(w : ℤ) ≤ -(w₀ : ℤ))).trans_lt
      (by rw [zpow_neg, zpow_natCast, one_div,
            inv_lt_inv₀ (pow_pos Real.goldenRatio_pos _) hP_pos]; exact hP_gt)
  have hlt13 : |Real.exp g - 1| < 1 / 3 :=
    (hB.trans (mul_le_mul_of_nonneg_left hinv.le (nonneg_of_mul_nonneg_left
      ((abs_nonneg _).trans hB) (zpow_pos Real.goldenRatio_pos _)))).trans_lt
      (by rw [mul_one_div, div_lt_div_iff₀ hP_pos (by norm_num)]; linarith)
  have hg := abs_lt_one_point_five_mul_of_abs_exp_sub_one_lt hne hlt13 hB
  rw [abs_div, abs_of_pos hlogφ]
  refine ⟨div_pos (abs_pos.mpr hne) hlogφ, (div_lt_iff₀ hlogφ).mpr ?_⟩
  linarith [mul_lt_mul_of_pos_right hCA (zpow_pos Real.goldenRatio_pos (-(w : ℤ)))]

/-- First reduced linear-form bound: for $4 \le k \le l \le m$,
$0 < |n \tau - (k + l + m) + \mu_1| < 33.45 \, \varphi^{-2k}$. -/
theorem linearFormOne_pos_and_lt {k l m n : ℕ} (hkl : k ≤ l) (hlm : l ≤ m) (hk4 : 4 ≤ k)
    (h : IsFibProdJacobsthal k l m n) :
    0 < |(n : ℝ) * tau - ((k + l + m : ℕ) : ℝ) + muOne| ∧
      |(n : ℝ) * tau - ((k + l + m : ℕ) : ℝ) + muOne| <
        33.45 * Real.goldenRatio ^ (-(2 * (k : ℤ))) := by
  have hlogφ := (Real.log_pos Real.one_lt_goldenRatio).ne'
  have hφ8 : (46.97 : ℝ) < Real.goldenRatio ^ 8 := by
    rw [goldenRatio_pow_eq_fib_mul_add 7, show Nat.fib 8 = 21 by decide,
      show Nat.fib 7 = 13 by decide]; push_cast; linarith [one_point_six_one_eight_lt_goldenRatio]
  rw [show (n : ℝ) * tau - ((k + l + m : ℕ) : ℝ) + muOne =
      gammaOne k l m n / Real.log Real.goldenRatio by
    rw [gammaOne_def, tau_def, muOne_def]; field_simp [hlogφ]]
  simpa using linearForm_pos_and_lt_of_exp_bound (w := 2 * k) (w₀ := 8) (by omega)
    (fun h0 => lambdaOne_ne_zero h.1
      (by rw [← exp_gammaOne_sub_one, h0, Real.exp_zero, sub_self]))
    (by rw [exp_gammaOne_sub_one]; simpa using abs_lambdaOne_le h hkl hlm)
    hφ8 (by norm_num) (by norm_num) (by linarith [log_goldenRatio_gt])

/-- Second reduced linear-form bound: for $3 \le l \le m$,
$0 < |n \tau - (l + m) + \mu_2(k)| < 12.63 \, \varphi^{-2l}$. -/
theorem linearFormTwo_pos_and_lt {k l m n : ℕ} (hlm : l ≤ m) (hl3 : 3 ≤ l)
    (h : IsFibProdJacobsthal k l m n) :
    0 < |(n : ℝ) * tau - ((l + m : ℕ) : ℝ) + muTwo k| ∧
      |(n : ℝ) * tau - ((l + m : ℕ) : ℝ) + muTwo k| <
        12.63 * Real.goldenRatio ^ (-(2 * (l : ℤ))) := by
  have hlogφ := (Real.log_pos Real.one_lt_goldenRatio).ne'
  have hne : gammaTwo k l m n ≠ 0 := fun h0 => lambdaTwo_ne_zero h.1 h.2.1 (by
    have h1 := exp_gammaTwo_sub_one h.1 l m n; rw [h0, Real.exp_zero, sub_self] at h1; linarith)
  have hφ6 : (17.943 : ℝ) < Real.goldenRatio ^ 6 := by
    rw [show Real.goldenRatio ^ 6 = (Real.goldenRatio ^ 3) ^ 2 by ring]
    nlinarith [goldenRatio_pow_three_gt]
  rw [show (n : ℝ) * tau - ((l + m : ℕ) : ℝ) + muTwo k =
      gammaTwo k l m n / Real.log Real.goldenRatio by
    rw [gammaTwo_def, tau_def, muTwo_def]; field_simp [hlogφ]]
  simpa using linearForm_pos_and_lt_of_exp_bound (w := 2 * l) (w₀ := 6) (by omega) hne
    (by rw [exp_gammaTwo_sub_one h.1, abs_neg]; simpa using abs_lambdaTwo_le_of_le h hlm)
    hφ6 (by norm_num) (by norm_num) (by linarith [log_goldenRatio_gt])

/-- Third reduced linear-form bound: for $3 \le m$,
$0 < |n \tau - m + \mu_3(k, l)| < 3.51 \, \varphi^{-m}$. -/
theorem linearFormThree_pos_and_lt {k l m n : ℕ} (hm3 : 3 ≤ m)
    (h : IsFibProdJacobsthal k l m n) :
    0 < |(n : ℝ) * tau - (m : ℝ) + muThree k l| ∧
      |(n : ℝ) * tau - (m : ℝ) + muThree k l| < 3.51 * Real.goldenRatio ^ (-(m : ℤ)) := by
  have hlogφ := (Real.log_pos Real.one_lt_goldenRatio).ne'
  rw [show (n : ℝ) * tau - (m : ℝ) + muThree k l =
      gammaThree k l m n / Real.log Real.goldenRatio by
    rw [gammaThree_def, tau_def, muThree_def]; field_simp [hlogφ]]
  exact linearForm_pos_and_lt_of_exp_bound (w := m) (w₀ := 3) hm3
    (fun h0 => lambdaThree_ne_zero h.1 h.2.1 h.2.2.1
      (by rw [← exp_gammaThree_sub_one h.1 h.2.1 m n, h0, Real.exp_zero, sub_self]))
    (by rw [exp_gammaThree_sub_one h.1 h.2.1]; exact (abs_lambdaThree_lt h hm3).le)
    goldenRatio_pow_three_gt (by norm_num) (by norm_num) (by linarith [log_goldenRatio_gt])

/-! ### Fixed-point modulo-1 `distInt` bounds and Dujella–Pethő $\varepsilon$ estimates -/

private def dist8 (r : ℕ) : ℕ := min (r % 10 ^ 8) (10 ^ 8 - r % 10 ^ 8)

private lemma dist8_add3_mod (a b c : ℕ) :
    dist8 (a % 10 ^ 8 + b % 10 ^ 8 + c % 10 ^ 8) = dist8 (a + b + c) := by
  simp only [dist8, Nat.add_mod, Nat.mod_mod]

private lemma distInt_ge_of_nat_approx {x δ : ℝ} {r : ℕ}
    (h : |x - (r : ℝ) / (10 : ℝ) ^ 8| ≤ δ) :
    ((dist8 r : ℝ) / (10 : ℝ) ^ 8) - δ ≤ distInt x := by
  have h1 := distInt_add_le x ((r : ℝ) / (10 : ℝ) ^ 8 - x)
  have h2 := distInt_le_abs ((r : ℝ) / (10 : ℝ) ^ 8 - x)
  rw [abs_sub_comm] at h2; simp only [add_sub_cancel] at h1
  have hq : (r : ℝ) / (10 : ℝ) ^ 8 =
      ((r % 10 ^ 8 : ℕ) : ℝ) / (10 : ℝ) ^ 8 + (((r / 10 ^ 8 : ℕ) : ℤ) : ℝ) := by
    have hcast : (r : ℝ) = ((r % 10 ^ 8 : ℕ) : ℝ) + (10 : ℝ) ^ 8 * ((r / 10 ^ 8 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : r = r % 10 ^ 8 + 10 ^ 8 * (r / 10 ^ 8))
    rw [Int.cast_natCast, hcast, add_div, mul_div_cancel_left₀ _ (by positivity)]
  obtain ⟨m, hm⟩ := exists_int_distInt_eq (((r % 10 ^ 8 : ℕ) : ℝ) / (10 : ℝ) ^ 8)
  have hdist_r : distInt ((r : ℝ) / (10 : ℝ) ^ 8) =
      |((r % 10 ^ 8 : ℕ) : ℝ) / (10 : ℝ) ^ 8 - m| := by rw [hq, distInt_add_intCast, hm]
  suffices (dist8 r : ℝ) / (10 : ℝ) ^ 8 ≤ |((r % 10 ^ 8 : ℕ) : ℝ) / (10 : ℝ) ^ 8 - m| by linarith
  rcases le_or_gt m 0 with hm0 | hm1
  · have : (m : ℝ) ≤ 0 := by exact_mod_cast hm0
    have := div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.min_le_left _ _) :
      (dist8 r : ℝ) ≤ ((r % 10 ^ 8 : ℕ) : ℝ)) (by positivity : (0 : ℝ) ≤ (10 : ℝ) ^ 8)
    linarith [le_abs_self (((r % 10 ^ 8 : ℕ) : ℝ) / (10 : ℝ) ^ 8 - m)]
  · have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    have hSr : ((10 ^ 8 - r % 10 ^ 8 : ℕ) : ℝ) / (10 : ℝ) ^ 8 =
        1 - ((r % 10 ^ 8 : ℕ) : ℝ) / (10 : ℝ) ^ 8 := by
      rw [Nat.cast_sub (Nat.mod_lt r (by decide)).le]; push_cast; ring
    have := div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.min_le_right _ _) :
      (dist8 r : ℝ) ≤ ((10 ^ 8 - r % 10 ^ 8 : ℕ) : ℝ)) (by positivity : (0 : ℝ) ≤ (10 : ℝ) ^ 8)
    rw [abs_sub_comm]; linarith [le_abs_self ((m : ℝ) - ((r % 10 ^ 8 : ℕ) : ℝ) / (10 : ℝ) ^ 8)]

private lemma distInt_ge_of_nat_sub_approx {x δ : ℝ} {c v : ℕ}
    (h : |x - ((c : ℝ) - (v : ℝ)) / (10 : ℝ) ^ 8| ≤ δ) :
    ((dist8 (c % 10 ^ 8 + 10 ^ 8 - v % 10 ^ 8) : ℝ) / (10 : ℝ) ^ 8) - δ ≤ distInt x := by
  let r := c % 10 ^ 8 + 10 ^ 8 - v % 10 ^ 8; let sh : ℤ := (c / 10 ^ 8 : ℤ) - (v / 10 ^ 8 : ℤ) - 1
  have hv : v % 10 ^ 8 < 10 ^ 8 := Nat.mod_lt v (by decide)
  have hrR : (r : ℝ) / (10 : ℝ) ^ 8 + (sh : ℝ) = ((c : ℝ) - (v : ℝ)) / (10 : ℝ) ^ 8 := by
    have hcast : (c : ℝ) - (v : ℝ) = (r : ℝ) + (10 : ℝ) ^ 8 * (sh : ℝ) := by
      exact_mod_cast (by dsimp only [r, sh]; omega : (c : ℤ) - v = r + 10 ^ 8 * sh)
    rw [hcast, add_div, mul_div_cancel_left₀ _ (by positivity)]
  have hdist := distInt_ge_of_nat_approx (x := x - sh) (δ := δ) (r := r) (by
    rwa [show (x - sh) - (r : ℝ) / (10 : ℝ) ^ 8 = x - ((r : ℝ) / (10 : ℝ) ^ 8 + sh) by ring, hrR])
  have hsh := distInt_add_intCast x (-sh)
  push_cast at hsh; rw [← sub_eq_add_neg] at hsh; exact hdist.trans_eq hsh

private lemma abs_log_combo_approx {q d N : ℕ} {x : ℝ}
    (hq : q ≤ 6 * 10 ^ 44) (hd : 0 < d) (hN : N ≤ 100 * d * 10 ^ 105)
    (hx : |x - (N : ℝ) / ((d : ℝ) * (10 : ℝ) ^ 105)| ≤ 3 / (10 : ℝ) ^ 60) :
    |(q : ℝ) * (x / Real.log Real.goldenRatio) -
        (((q * N * 10 ^ 8) / (d * logPhiHi) : ℕ) : ℝ) / (10 : ℝ) ^ 8| ≤
      101 / (100 * (10 : ℝ) ^ 8) := by
  set x₀ : ℝ := (N : ℝ) / ((d : ℝ) * (10 : ℝ) ^ 105); set y : ℝ := Real.log Real.goldenRatio
  set y₀ : ℝ := (logPhiHi : ℝ) / (10 : ℝ) ^ 105; set A := q * N * 10 ^ 8; set B := d * logPhiHi
  have hB : 0 < B := mul_pos hd (by decide)
  have hx₀ : |x₀| ≤ 100 := by
    rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    exact_mod_cast (by simpa [mul_assoc] using hN : N ≤ 100 * (d * 10 ^ 105))
  have hy_gt : (0.481 : ℝ) < y := by linarith [log_goldenRatio_gt]
  have hy₀_err : |y - y₀| ≤ 1 / (10 : ℝ) ^ 100 := abs_log_goldenRatio_sub_hi
  have htiny : (1 : ℝ) / (10 : ℝ) ^ 100 < 0.001 := by norm_num
  have hy₀_gt : (0.48 : ℝ) < y₀ := by linarith [(abs_sub_le_iff.mp hy₀_err).1, htiny]
  have hy₀_lt1 : y₀ < 1 := by linarith [(abs_sub_le_iff.mp hy₀_err).2, log_goldenRatio_lt, htiny]
  have hdiv_err : |x / y - x₀ / y₀| ≤ 20 / (10 : ℝ) ^ 60 := by
    have h1 : |(x - x₀) * y₀| ≤ 3 / (10 : ℝ) ^ 60 := by
      rw [abs_mul, abs_of_pos (by linarith : 0 < y₀)]
      exact (mul_le_mul hx hy₀_lt1.le (by linarith) (by positivity)).trans_eq (mul_one _)
    have h2 : |x₀ * (y₀ - y)| ≤ 1 / (10 : ℝ) ^ 60 := by
      rw [abs_mul, abs_sub_comm]
      exact (mul_le_mul hx₀ hy₀_err (abs_nonneg _) (by norm_num)).trans (by norm_num)
    rw [show x / y - x₀ / y₀ = ((x - x₀) * y₀ + x₀ * (y₀ - y)) / (y * y₀) by
      field_simp [hy_gt.ne', hy₀_gt.ne']; ring, abs_div, abs_of_pos (by nlinarith : 0 < y * y₀),
      div_le_iff₀ (by nlinarith : 0 < y * y₀)]
    have hnum := (abs_add_le _ _).trans (add_le_add h1 h2)
    nlinarith [show (0 : ℝ) < 1 / (10 : ℝ) ^ 60 by positivity]
  have hq_err : |(q : ℝ) * (x / y) - (q : ℝ) * (x₀ / y₀)| ≤ 1 / (100 * (10 : ℝ) ^ 8) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg q)]
    exact (mul_le_mul (show (q : ℝ) ≤ 6 * 10 ^ 44 by exact_mod_cast hq) hdiv_err
      (abs_nonneg _) (by positivity)).trans (by norm_num)
  have hnat_err :
      |(q : ℝ) * (x₀ / y₀) - ((A / B : ℕ) : ℝ) / (10 : ℝ) ^ 8| ≤ 1 / (10 : ℝ) ^ 8 := by
    have hS8 : (0 : ℝ) < (10 : ℝ) ^ 8 := by positivity
    have hBR : (0 : ℝ) < B := Nat.cast_pos.mpr hB
    have hqeq : (q : ℝ) * (x₀ / y₀) = ((A : ℝ) / B) / (10 : ℝ) ^ 8 := by
      dsimp only [x₀, y₀, A, B]; simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      field_simp [(by positivity : (10 : ℝ) ^ 105 ≠ 0), (Nat.cast_pos.mpr hd).ne',
        (Nat.cast_pos.mpr (by decide : 0 < logPhiHi)).ne']
    rw [hqeq, ← sub_div, abs_div, abs_of_pos hS8, abs_of_nonneg (sub_nonneg.mpr
      ((le_div_iff₀ hBR).mpr (by exact_mod_cast Nat.div_mul_le_self A B)))]
    refine div_le_div_of_nonneg_right (sub_le_iff_le_add'.mpr ((div_le_iff₀ hBR).mpr ?_)) hS8.le
    rw [add_one_mul]; exact_mod_cast (Nat.lt_div_mul_add hB).le
  rw [show (q : ℝ) * (x / y) - ((A / B : ℕ) : ℝ) / (10 : ℝ) ^ 8 =
      ((q : ℝ) * (x / y) - (q : ℝ) * (x₀ / y₀)) +
        ((q : ℝ) * (x₀ / y₀) - ((A / B : ℕ) : ℝ) / (10 : ℝ) ^ 8) by ring]
  exact (abs_add_le _ _).trans (by linarith)

private lemma abs_log_diff_combo {q a b d Nx Ny : ℕ} {x y : ℝ}
    (hq : q ≤ 6 * 10 ^ 44) (ha : a ≤ 3) (hb : b ≤ 3) (hd : 0 < d)
    (hle : b * Ny ≤ a * Nx) (hN : a * Nx - b * Ny ≤ 100 * d * 10 ^ 105)
    (hx : |x - (Nx : ℝ) / (10 : ℝ) ^ 105| ≤ 1 / (10 : ℝ) ^ 100)
    (hy : |y - (Ny : ℝ) / (10 : ℝ) ^ 105| ≤ 1 / (10 : ℝ) ^ 100) :
    |(q : ℝ) * ((((a : ℝ) * x - (b : ℝ) * y) / d) / Real.log Real.goldenRatio) -
        (((q * (a * Nx - b * Ny) * 10 ^ 8) / (d * logPhiHi) : ℕ) : ℝ) / (10 : ℝ) ^ 8| ≤
      101 / (100 * (10 : ℝ) ^ 8) := by
  refine abs_log_combo_approx hq hd hN ?_
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hbnd : ∀ (c N₀ : ℕ) (z : ℝ), c ≤ 3 → |z - (N₀ : ℝ) / (10 : ℝ) ^ 105| ≤ 1 / (10 : ℝ) ^ 100 →
      |(c : ℝ) * (z - (N₀ : ℝ) / (10 : ℝ) ^ 105)| ≤ 3 / (10 : ℝ) ^ 100 := fun c N₀ z hc hz => by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg c)]
    exact (mul_le_mul (by exact_mod_cast hc : (c : ℝ) ≤ 3) hz (abs_nonneg _)
      (by norm_num)).trans_eq (by ring)
  rw [Nat.cast_sub hle]; push_cast
  rw [show ((a : ℝ) * x - (b : ℝ) * y) / d -
      ((a : ℝ) * Nx - (b : ℝ) * Ny) / ((d : ℝ) * (10 : ℝ) ^ 105) = ((a : ℝ) *
        (x - (Nx : ℝ) / (10 : ℝ) ^ 105) - (b : ℝ) * (y - (Ny : ℝ) / (10 : ℝ) ^ 105)) / d by
      field_simp [hd_pos.ne']; ring, abs_div, abs_of_pos hd_pos]
  exact (div_le_self (abs_nonneg _) (by exact_mod_cast hd)).trans
    (((abs_sub _ _).trans (add_le_add (hbnd a Nx x ha hx) (hbnd b Ny y hb hy))).trans
      (by norm_num))

private lemma fibLogTable_length : fibLogTable.length = 115 := by decide

private lemma fibLogTable_le_bound : (List.range' 1 114).all
    (fun k => decide (fibLogTable.getD k 0 ≤ 100 * 10 ^ 65)) = true := by decide

private lemma fib_log_approx_piece {q k : ℕ} (hq : q ≤ 6 * 10 ^ 44) (hk1 : 1 ≤ k)
    (hk2 : k ≤ 114) :
    |(q : ℝ) * (Real.log (Nat.fib k : ℝ) / Real.log Real.goldenRatio) -
        (((q * fibLogTable.getD k 0 * 10 ^ 48) / logPhiHi : ℕ) : ℝ) / (10 : ℝ) ^ 8| ≤
      101 / (100 * (10 : ℝ) ^ 8) := by
  have hle_tab : fibLogTable.getD k 0 ≤ 100 * 10 ^ 65 := decide_eq_true_eq.mp
    (List.all_eq_true.mp fibLogTable_le_bound k (List.mem_range'.mpr ⟨k - 1, by omega, by omega⟩))
  have hN : fibLogTable.getD k 0 * 10 ^ 40 ≤ 100 * 1 * 10 ^ 105 :=
    (Nat.mul_le_mul_right _ hle_tab).trans_eq (by rw [mul_assoc, ← pow_add, mul_one])
  have herr : |Real.log (Nat.fib k : ℝ) -
      ((fibLogTable.getD k 0 * 10 ^ 40 : ℕ) : ℝ) / (((1 : ℕ) : ℝ) * (10 : ℝ) ^ 105)| ≤
      3 / (10 : ℝ) ^ 60 := by
    have h1 := abs_log_fib_sub_le hk1 hk2; rw [fibLogApprox_eq_getD hk2] at h1
    rw [show ((fibLogTable.getD k 0 * 10 ^ 40 : ℕ) : ℝ) / (((1 : ℕ) : ℝ) * (10 : ℝ) ^ 105) =
        (fibLogTable.getD k 0 : ℝ) / (10 : ℝ) ^ 65 by
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, one_mul]
      rw [show (10 : ℝ) ^ 105 = (10 : ℝ) ^ 65 * (10 : ℝ) ^ 40 by rw [← pow_add],
        mul_div_mul_right _ _ (by positivity)]]
    exact h1.trans (by norm_num)
  have h := abs_log_combo_approx hq (d := 1) (N := fibLogTable.getD k 0 * 10 ^ 40)
    (by decide) hN herr
  rwa [one_mul, show q * (fibLogTable.getD k 0 * 10 ^ 40) * 10 ^ 8 =
      q * fibLogTable.getD k 0 * 10 ^ 48 by
    rw [mul_assoc, mul_assoc, ← pow_add, show 40 + 8 = 48 by rfl, ← mul_assoc]] at h

private lemma dujellaPethoEps_gt_of_bounds {M q K R : ℕ} {μ epsLB e bound : ℝ}
    (hM : 0 < M) (hK : K ≤ R)
    (hd : (R : ℝ) / (10 : ℝ) ^ 8 - e / (10 : ℝ) ^ 8 ≤ distInt (μ * (q : ℝ)))
    (ht : distInt (tau * (q : ℝ)) < bound)
    (hnum : epsLB ≤ (K : ℝ) / (10 : ℝ) ^ 8 - e / (10 : ℝ) ^ 8 - (M : ℝ) * bound) :
    epsLB < dujellaPethoEps M tau μ q := by
  have hKR : (K : ℝ) / (10 : ℝ) ^ 8 ≤ (R : ℝ) / (10 : ℝ) ^ 8 :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hK) (by positivity)
  rw [dujellaPethoEps_def]; linarith [mul_lt_mul_of_pos_left ht (Nat.cast_pos.mpr hM)]

/-- Step 1 Dujella–Pethő $\varepsilon$ lower bound at $M_1 = 12351 \times 10^{39}$ and
$q_{91}$. -/
theorem stepOne_eps_gt :
    (0.26 : ℝ) < dujellaPethoEps (12351 * 10 ^ 39) tau muOne q91 := by
  have happrox := abs_log_diff_combo (q := q91) (a := 3) (b := 2) (d := 2) (Nx := log5Hi)
    (Ny := log3Hi) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    abs_log_five_sub_hi abs_log_three_sub_hi
  set z1 : ℕ := (q91 * (3 * log5Hi - 2 * log3Hi) * 10 ^ 8) / (2 * logPhiHi)
  have h5s : Real.log (5 * Real.sqrt 5 / 3) =
      ((3 : ℕ) * Real.log 5 - (2 : ℕ) * Real.log 3) / (2 : ℕ) := by
    rw [Real.log_div (by positivity) (by norm_num), Real.log_mul (by norm_num) (by positivity),
      Real.sqrt_eq_rpow, Real.log_rpow (by norm_num)]; push_cast; ring
  have hmu : |muOne * (q91 : ℝ) - (z1 : ℝ) / (10 : ℝ) ^ 8| ≤ 2 / (10 : ℝ) ^ 8 := by
    rw [muOne_def, h5s, mul_comm]; exact happrox.trans (by norm_num)
  exact dujellaPethoEps_gt_of_bounds (by decide) (by decide : 28430000 ≤ dist8 z1)
    (distInt_ge_of_nat_approx hmu) (by rw [tau_def]; exact distInt_tau_q91_lt) (by norm_num)

private def v91Table : List ℕ := [
  0, 0, 0, 99999999, 61612109, 26699664, 99999999, 55790374, 62299401, 65955533, 83738142,
  12342139, 23224218, 56868603, 56222049, 74755328, 79807311, 99009778, 11943350, 2000140,
  67367059, 13653141, 57073417, 51068290, 58782877, 66742414, 98269522, 84491308, 4389299,
  95564145, 50526270, 871309, 1868489, 62592271, 76746969, 63218497, 9818785, 94831469, 86507287,
  87836072, 43765882, 79141479, 96686609, 61408581, 39225702, 15016619, 38048339, 16749164,
  94501695, 17163461, 76880183, 78629921, 33141129, 636107, 53611194, 64211215, 28606658,
  31994200, 58482789, 75782185, 97417687, 15215034, 40187965, 47471895, 647184, 33837389,
  81091486, 6138989, 83742383, 25884699, 21854357, 91803067, 85987277, 33485937, 96805748,
  59347655, 8402122, 98696815, 78758269, 48279213, 59654928, 56006839, 55575392, 60517823,
  46121977, 84367083, 84027611, 46800922, 58820461, 59988532, 44464780, 89867965, 69182160,
  85836390, 56559505, 27735930, 43483542, 25064281, 64574452, 64463199, 25286786, 42927278,
  29182215, 52776913, 95737883, 43260275, 57732128, 66794176, 25136181, 41048119, 34970299,
  37291820, 36405078, 36743783, 36614409]

private def v93Table : List ℕ := [
  0, 0, 0, 99999999, 57615899, 71319695, 99999999, 82700995, 29528429, 52652510, 51164783,
  45982327, 15231798, 40387651, 74230696, 96135366, 81147024, 46843200, 57057376, 23543270,
  84256124, 20661310, 14951345, 32917385, 75786971, 99718320, 78942827, 6211554, 14174034,
  43151932, 56011801, 34913718, 98639001, 48900267, 64850763, 61593844, 51978305, 28605007,
  18672863, 21996471, 65166425, 17939061, 70629581, 53531375, 54173255, 89864630, 23742487,
  57055769, 76111804, 85108359, 82534516, 86084543, 68311819, 45379512, 32742479, 71839579,
  14167849, 98710010, 10141209, 92383047, 34383553, 26163135, 8827229, 69055854, 5705955,
  35527038, 9413691, 57932649, 38489121, 48300747, 38309398, 58471818, 7975907, 39301220,
  95821192, 94935963, 41071679, 3549759, 69979802, 8211593, 27086177, 32230633, 97922681,
  95702081, 36671833, 15983178, 37079392, 94479404, 1183154, 23671893, 49501926, 49523087,
  23629572, 1288956, 94204320, 37798844, 14099908, 41602190, 82794280, 31715730, 43759290,
  58707159, 1819993, 57533621, 47279903, 22327430, 7438567, 77057629, 83089306, 95375213,
  52485813, 68868106, 62610627, 65000771, 64087818]

private lemma v91Table_eq :
    v91Table = fibLogTable.map (fun x => ((q91 * x * 10 ^ 48) / logPhiHi) % 10 ^ 8) := by decide

private lemma v93Table_eq :
    v93Table = fibLogTable.map (fun x => ((q93 * x * 10 ^ 48) / logPhiHi) % 10 ^ 8) := by decide

private lemma list_getD_map {α β : Type*} (L : List α) (f : α → β) (d₀ : α) (d₁ : β)
    {k : ℕ} (hk : k < L.length) : (L.map f).getD k d₁ = f (L.getD k d₀) := by
  simp [List.getD_eq_getElem?_getD, hk]

private lemma stepTwo_distInt_ge_of_mod {q k : ℕ} (hq : q ≤ 6 * 10 ^ 44) (hk1 : 1 ≤ k)
    (hk2 : k ≤ 114) :
    (dist8 (((q * (log5Hi - log3Hi) * 10 ^ 8) / logPhiHi) % 10 ^ 8 + 10 ^ 8 -
        ((q * fibLogTable.getD k 0 * 10 ^ 48) / logPhiHi) % 10 ^ 8) : ℝ) / (10 : ℝ) ^ 8 -
      3 / (10 : ℝ) ^ 8 ≤ distInt (muTwo k * (q : ℝ)) := by
  have h1 := abs_log_diff_combo hq (a := 1) (b := 1) (d := 1) (Nx := log5Hi) (Ny := log3Hi)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    abs_log_five_sub_hi abs_log_three_sub_hi
  simp only [Nat.cast_one, one_mul, div_one] at h1
  have hfk : (0 : ℝ) < Nat.fib k := Nat.cast_pos.mpr (Nat.fib_pos.mpr hk1)
  have hlog : Real.log (5 / (3 * (Nat.fib k : ℝ))) =
      Real.log 5 - Real.log 3 - Real.log (Nat.fib k : ℝ) := by
    rw [Real.log_div (by norm_num) (by positivity), Real.log_mul (by norm_num) hfk.ne']; ring
  refine distInt_ge_of_nat_sub_approx ?_
  rw [muTwo_def, hlog, mul_comm, show (q : ℝ) * ((Real.log 5 - Real.log 3 -
      Real.log (Nat.fib k : ℝ)) / Real.log Real.goldenRatio) -
      ((((q * (log5Hi - log3Hi) * 10 ^ 8) / logPhiHi : ℕ) : ℝ) -
        (((q * fibLogTable.getD k 0 * 10 ^ 48) / logPhiHi : ℕ) : ℝ)) / (10 : ℝ) ^ 8 =
      ((q : ℝ) * ((Real.log 5 - Real.log 3) / Real.log Real.goldenRatio) -
        (((q * (log5Hi - log3Hi) * 10 ^ 8) / logPhiHi : ℕ) : ℝ) / (10 : ℝ) ^ 8) -
      ((q : ℝ) * (Real.log (Nat.fib k : ℝ) / Real.log Real.goldenRatio) -
        (((q * fibLogTable.getD k 0 * 10 ^ 48) / logPhiHi : ℕ) : ℝ) / (10 : ℝ) ^ 8) by ring]
  exact ((abs_sub _ _).trans
    (add_le_add h1 (fib_log_approx_piece hq hk1 hk2))).trans (by norm_num)

private def checkStep2 (c idx : ℕ) : List ℕ → Bool
  | [] => true
  | x :: xs =>
    ((idx = 0 ∨ idx > 110 ∨ idx = 9 ∨ idx = 55 ∨ idx = 98 ∨ idx = 99) ||
      1654859 ≤ dist8 (c + 10 ^ 8 - x)) && checkStep2 c (idx + 1) xs

private lemma checkStep2_spec : ∀ (L : List ℕ) (c idx i : ℕ),
    checkStep2 c idx L = true → i < L.length → idx + i ≠ 0 → idx + i ≤ 110 →
    idx + i ≠ 9 → idx + i ≠ 55 → idx + i ≠ 98 → idx + i ≠ 99 →
    1654859 ≤ dist8 (c + 10 ^ 8 - L.getD i 0)
  | [], _, _, _, _, hi, _, _, _, _, _, _ => by simp at hi
  | _ :: _, c, idx, 0, hchk, _, _, _, _, _, _, _ => by
    simp only [checkStep2, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hchk
    rcases hchk.1 with _ | hok <;> [omega; simpa [List.getD_eq_getElem?_getD] using hok]
  | _ :: xs, c, idx, i' + 1, hchk, hi, _, _, _, _, _, _ => by
    simp only [checkStep2, Bool.and_eq_true] at hchk
    simpa using checkStep2_spec xs c (idx + 1) i' hchk.2 (by simpa using hi)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

private lemma checkStep2_ok : checkStep2 (((q91 * (log5Hi - log3Hi) * 10 ^ 8) / logPhiHi) %
    10 ^ 8) 0 v91Table = true := by decide

/-- Step 2 Dujella–Pethő $\varepsilon$ lower bound at $q_{91}$ for
$k \notin \{9, 55, 98, 99\}$. -/
theorem stepTwo_eps_gt_q91 {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 110)
    (hne9 : k ≠ 9) (hne55 : k ≠ 55) (hne98 : k ≠ 98) (hne99 : k ≠ 99) :
    (0.0012 : ℝ) < dujellaPethoEps (824 * 10 ^ 40) tau (muTwo k) q91 := by
  have hk_len : k < fibLogTable.length := by rw [fibLogTable_length]; omega
  have hchk := checkStep2_spec v91Table
    (((q91 * (log5Hi - log3Hi) * 10 ^ 8) / logPhiHi) % 10 ^ 8) 0 k checkStep2_ok
    (by rw [v91Table_eq, List.length_map]; exact hk_len)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [v91Table_eq, list_getD_map fibLogTable _ 0 0 hk_len] at hchk
  exact dujellaPethoEps_gt_of_bounds (by decide) hchk
    (stepTwo_distInt_ge_of_mod (by decide) hk1 (by omega))
    (by rw [tau_def]; exact distInt_tau_q91_lt) (by norm_num)

/-- Step 2 Dujella–Pethő $\varepsilon$ lower bound at $q_{92}$ for $k \in \{9, 55, 98, 99\}$. -/
theorem stepTwo_eps_gt_q92 {k : ℕ} (hk : k = 9 ∨ k = 55 ∨ k = 98 ∨ k = 99) :
    (0.17 : ℝ) < dujellaPethoEps (824 * 10 ^ 40) tau (muTwo k) q92 := by
  have hmod : 18636290 ≤ dist8 (((q92 * (log5Hi - log3Hi) * 10 ^ 8) / logPhiHi) % 10 ^ 8 +
      10 ^ 8 - ((q92 * fibLogTable.getD k 0 * 10 ^ 48) / logPhiHi) % 10 ^ 8) := by
    rcases hk with rfl | rfl | rfl | rfl <;> decide
  have hb : 1 ≤ k ∧ k ≤ 114 := by rcases hk with rfl | rfl | rfl | rfl <;> decide
  exact dujellaPethoEps_gt_of_bounds (by decide) hmod
    (stepTwo_distInt_ge_of_mod (by decide) hb.1 hb.2)
    (by rw [tau_def]; exact distInt_tau_q92_lt) (by norm_num)

private lemma stepThree_distInt_ge_of_mod {q k l : ℕ} (hq : q ≤ 6 * 10 ^ 44)
    (hk1 : 1 ≤ k) (hk2 : k ≤ 114) (hl1 : 1 ≤ l) (hl2 : l ≤ 114) :
    (dist8 ((q * (2 * log3Hi - log5Hi) * 10 ^ 8) / (2 * logPhiHi) +
        (q * fibLogTable.getD k 0 * 10 ^ 48) / logPhiHi +
        (q * fibLogTable.getD l 0 * 10 ^ 48) / logPhiHi) : ℝ) / (10 : ℝ) ^ 8 -
      4 / (10 : ℝ) ^ 8 ≤ distInt (muThree k l * (q : ℝ)) := by
  have hpos := abs_log_diff_combo hq (a := 2) (b := 1) (d := 2) (Nx := log3Hi) (Ny := log5Hi)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    abs_log_three_sub_hi abs_log_five_sub_hi
  let c := (q * (2 * log3Hi - log5Hi) * 10 ^ 8) / (2 * logPhiHi)
  let vk := (q * fibLogTable.getD k 0 * 10 ^ 48) / logPhiHi
  let vl := (q * fibLogTable.getD l 0 * 10 ^ 48) / logPhiHi
  have h0 : |-((q : ℝ) * ((Real.log 5 / 2 - Real.log 3) / Real.log Real.goldenRatio) +
      (c : ℝ) / (10 : ℝ) ^ 8)| ≤ 101 / (100 * (10 : ℝ) ^ 8) := by
    rw [abs_neg, show (q : ℝ) * ((Real.log 5 / 2 - Real.log 3) / Real.log Real.goldenRatio) +
        (c : ℝ) / (10 : ℝ) ^ 8 = -((q : ℝ) * ((((2 : ℕ) * Real.log 3 - (1 : ℕ) * Real.log 5) /
          (2 : ℕ)) / Real.log Real.goldenRatio) - (c : ℝ) / (10 : ℝ) ^ 8) by push_cast; ring,
      abs_neg]; exact hpos
  have hfk : (0 : ℝ) < Nat.fib k := Nat.cast_pos.mpr (Nat.fib_pos.mpr hk1)
  have hfl : (0 : ℝ) < Nat.fib l := Nat.cast_pos.mpr (Nat.fib_pos.mpr hl1)
  have hlog : Real.log (Real.sqrt 5 / (3 * (Nat.fib k : ℝ) * (Nat.fib l : ℝ))) =
      Real.log 5 / 2 - Real.log 3 - Real.log (Nat.fib k : ℝ) - Real.log (Nat.fib l : ℝ) := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) hfl.ne',
      Real.log_mul (by norm_num) hfk.ne', Real.sqrt_eq_rpow, Real.log_rpow (by norm_num)]; ring
  rw [← distInt_neg]; refine distInt_ge_of_nat_approx ?_
  rw [muThree_def, hlog, mul_comm, show -((q : ℝ) * ((Real.log 5 / 2 - Real.log 3 -
      Real.log (Nat.fib k : ℝ) - Real.log (Nat.fib l : ℝ)) / Real.log Real.goldenRatio)) -
      ((c + vk + vl : ℕ) : ℝ) / (10 : ℝ) ^ 8 = -((q : ℝ) * ((Real.log 5 / 2 - Real.log 3) /
        Real.log Real.goldenRatio) + (c : ℝ) / (10 : ℝ) ^ 8) + ((q : ℝ) *
        (Real.log (Nat.fib k : ℝ) / Real.log Real.goldenRatio) - (vk : ℝ) / (10 : ℝ) ^ 8) +
      ((q : ℝ) * (Real.log (Nat.fib l : ℝ) / Real.log Real.goldenRatio) -
        (vl : ℝ) / (10 : ℝ) ^ 8) by push_cast; ring]
  exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add h0 (fib_log_approx_piece hq hk1 hk2)))
    (fib_log_approx_piece hq hl1 hl2))).trans (by norm_num)

private def isExcPair (k l : ℕ) : Bool :=
  (k = 7 ∧ l = 109) ∨ (k = 27 ∧ l = 55) ∨ (k = 29 ∧ l = 31) ∨
    (k = 30 ∧ l = 39) ∨ (k = 42 ∧ l = 106) ∨ (k = 75 ∧ l = 108)

private def checkStep3Row (c k xk l : ℕ) : List ℕ → Bool
  | [] => true
  | xl :: rest =>
    (l > 114 || isExcPair k l || 62984 ≤ dist8 (c + xk + xl)) && checkStep3Row c k xk (l + 1) rest

private lemma checkStep3Row_spec : ∀ (L : List ℕ) (c k xk l j : ℕ),
    checkStep3Row c k xk l L = true → j < L.length → l + j ≤ 114 →
    isExcPair k (l + j) = false → 62984 ≤ dist8 (c + xk + L.getD j 0)
  | [], _, _, _, _, _, _, hj, _, _ => by simp at hj
  | xl :: rest, c, k, xk, l, 0, hchk, _, _, hexc => by
    simp only [checkStep3Row, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hchk
    rcases hchk.1 with (_ | hpe) | hok <;>
      [omega; simp [hpe] at hexc; simpa [List.getD_eq_getElem?_getD] using hok]
  | xl :: rest, c, k, xk, l, j' + 1, hchk, hj, _, hexc => by
    simp only [checkStep3Row, Bool.and_eq_true] at hchk
    simpa using checkStep3Row_spec rest c k xk (l + 1) j' hchk.2 (by simpa using hj) (by omega)
      (by rwa [show l + 1 + j' = l + (j' + 1) by omega])

private def checkStep3Pairs (c k : ℕ) : List ℕ → Bool
  | [] => true
  | xk :: rest =>
    (k = 0 || k > 110 || checkStep3Row c k xk k (xk :: rest)) && checkStep3Pairs c (k + 1) rest

private lemma checkStep3Pairs_spec : ∀ (L : List ℕ) (c k i j : ℕ),
    checkStep3Pairs c k L = true → i ≤ j → j < L.length → k + i ≠ 0 →
    k + i ≤ 110 → k + j ≤ 114 → isExcPair (k + i) (k + j) = false →
    62984 ≤ dist8 (c + L.getD i 0 + L.getD j 0)
  | [], _, _, _, _, _, _, hj, _, _, _, _ => by simp at hj
  | xk :: rest, c, k, 0, j, hchk, _, hj, _, _, hkj, hexc => by
    simp only [checkStep3Pairs, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hchk
    rcases hchk.1 with (_ | _) | hrow <;> [omega; omega;
      simpa [List.getD_eq_getElem?_getD] using
        checkStep3Row_spec (xk :: rest) c k xk k j hrow hj hkj hexc]
  | _ :: _, _, _, _ + 1, 0, _, hij, _, _, _, _, _ => by omega
  | _ :: rest, c, k, i' + 1, j' + 1, hchk, hij, hj, _, _, _, hexc => by
    simp only [checkStep3Pairs, Bool.and_eq_true] at hchk
    simpa using checkStep3Pairs_spec rest c (k + 1) i' j' hchk.2 (by omega) (by simpa using hj)
      (by omega) (by omega) (by omega) (by rwa [show k + 1 + i' = k + (i' + 1) by omega,
        show k + 1 + j' = k + (j' + 1) by omega])

private lemma checkStep3_ok : checkStep3Pairs (((q93 * (2 * log3Hi - log5Hi) * 10 ^ 8) /
    (2 * logPhiHi)) % 10 ^ 8) 0 v93Table = true := by decide

/-- Step 3 Dujella–Pethő $\varepsilon$ lower bound at $q_{93}$ away from the six exceptional
pairs. -/
theorem stepThree_eps_gt_q93 {k l : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 110) (hkl : k ≤ l)
    (hl2 : l ≤ 114)
    (hne : (k, l) ≠ (7, 109) ∧ (k, l) ≠ (27, 55) ∧ (k, l) ≠ (29, 31) ∧
      (k, l) ≠ (30, 39) ∧ (k, l) ≠ (42, 106) ∧ (k, l) ≠ (75, 108)) :
    (19 / 100000 : ℝ) < dujellaPethoEps (412 * 10 ^ 40) tau (muThree k l) q93 := by
  have hlen : k < fibLogTable.length ∧ l < fibLogTable.length := by rw [fibLogTable_length]; omega
  have hexc : isExcPair k l = false := by
    rcases hne with ⟨h1, h2, h3, h4, h5, h6⟩; dsimp [isExcPair]; rw [decide_eq_false_iff_not]
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> tauto
  have hchk := checkStep3Pairs_spec v93Table
    (((q93 * (2 * log3Hi - log5Hi) * 10 ^ 8) / (2 * logPhiHi)) % 10 ^ 8) 0 k l checkStep3_ok
    hkl (by rw [v93Table_eq, List.length_map]; exact hlen.2) (by omega) (by omega) (by omega)
    (by simpa using hexc)
  simp only [v93Table_eq, list_getD_map fibLogTable _ 0 0 hlen.1,
    list_getD_map fibLogTable _ 0 0 hlen.2, dist8_add3_mod] at hchk
  exact dujellaPethoEps_gt_of_bounds (by decide) hchk
    (stepThree_distInt_ge_of_mod (by decide) hk1 (by omega) (by omega) hl2)
    (by rw [tau_def]; exact distInt_tau_q93_lt) (by norm_num)

/-- Step 3 Dujella–Pethő $\varepsilon$ lower bound at $q_{92}$ for the six exceptional pairs. -/
theorem stepThree_eps_gt_q92 {k l : ℕ}
    (hmem : (k, l) = (7, 109) ∨ (k, l) = (27, 55) ∨ (k, l) = (29, 31) ∨
      (k, l) = (30, 39) ∨ (k, l) = (42, 106) ∨ (k, l) = (75, 108)) :
    (35 / 1000 : ℝ) < dujellaPethoEps (412 * 10 ^ 40) tau (muThree k l) q92 := by
  have hmod : 4931488 ≤ dist8 ((q92 * (2 * log3Hi - log5Hi) * 10 ^ 8) / (2 * logPhiHi) +
      (q92 * fibLogTable.getD k 0 * 10 ^ 48) / logPhiHi +
      (q92 * fibLogTable.getD l 0 * 10 ^ 48) / logPhiHi) := by
    rcases hmem with h | h | h | h | h | h <;> cases h <;> decide
  have hb : 1 ≤ k ∧ k ≤ 114 ∧ 1 ≤ l ∧ l ≤ 114 := by
    rcases hmem with h | h | h | h | h | h <;> cases h <;> decide
  exact dujellaPethoEps_gt_of_bounds (by decide) hmod
    (stepThree_distInt_ge_of_mod (by decide) hb.1 hb.2.1 hb.2.2.1 hb.2.2.2)
    (by rw [tau_def]; exact distInt_tau_q92_lt) (by norm_num)

/-! ### Index reductions ($k \le 110$, $l \le 114$, $m \le 236$) -/

private def fibPow : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (0, 1)
  | k + 1, n => if n = 0 then (0, 1) else
    let p := fibPow k ((n - 1) / 2); let a := p.1 * p.1 + p.2 * p.2
    let b := p.2 * (2 * p.1 + p.2); if n % 2 = 1 then (a, b) else (b, a + b)

private lemma fibPow_eq : ∀ k n : ℕ, n < 2 ^ k → fibPow k n = (Nat.fib n, Nat.fib (n + 1)) := by
  intro k; induction k with
  | zero => intro n hn; rcases Nat.eq_zero_of_le_zero (by omega : n ≤ 0) with rfl; rfl
  | succ k ih =>
    intro n hn; by_cases hn0 : n = 0
    · subst hn0; rfl
    · set m := (n - 1) / 2; have ihm := ih m (by omega)
      have ha : (fibPow k m).1 * (fibPow k m).1 + (fibPow k m).2 * (fibPow k m).2 =
          Nat.fib (2 * m + 1) := by rw [ihm]; simpa [two_mul] using (Nat.fib_add m m).symm
      have hb : (fibPow k m).2 * (2 * (fibPow k m).1 + (fibPow k m).2) =
          Nat.fib (2 * m + 2) := by
        rw [ihm]; have h := Nat.fib_add (m + 1) m
        rw [show m + 1 + m + 1 = 2 * m + 2 by omega, Nat.fib_add_two (n := m)] at h; linarith
      dsimp only [fibPow]; rw [ite_eq_right_iff.mpr (fun h => absurd h hn0), ha, hb]
      split_ifs <;> [rw [show n = 2 * m + 1 by omega];
        rw [show n = 2 * m + 2 by omega, show 2 * m + 2 + 1 = 2 * m + 1 + 2 by omega,
          Nat.fib_add_two (n := 2 * m + 1)]]

private lemma dujellaPetho_step {k l m n M q S v w t Anum Aden Enum Eden : ℕ}
    (h : IsFibProdJacobsthal k l m n) (μ : ℝ) (hsum : k + l + m ≤ S) (htw : t + 1 ≤ w)
    (hε : (Enum : ℝ) / (Eden : ℝ) < dujellaPethoEps M tau μ q)
    (hlin : |(n : ℝ) * tau - (v : ℝ) + μ| <
      ((Anum : ℝ) / (Aden : ℝ)) * Real.goldenRatio ^ (-(w : ℤ)))
    (hSM : S * 69425 ≤ M * 100000 := by decide) (hq : 1 ≤ q := by decide)
    (hAn : 0 < Anum := by decide) (hAd : 0 < Aden := by decide) (hEn : 0 < Enum := by decide)
    (hEd : 0 < Eden := by decide) (ht : t < 2 ^ 9 := by decide)
    (hcheck : Anum * q * Eden * 1000 <
      Aden * Enum * ((fibPow 9 t).2 * 1618 + (fibPow 9 t).1 * 1000) := by decide) : False := by
  have hratio : Real.log Real.goldenRatio / Real.log 2 < (0.69425 : ℝ) := by
    rw [div_lt_iff₀ (Real.log_pos one_lt_two)]; linarith [log_goldenRatio_lt, log_two_gt]
  have hSM' : (S : ℝ) * 69425 ≤ (M : ℝ) * 100000 := by exact_mod_cast hSM
  have hSMR : (S : ℝ) * 0.69425 ≤ (M : ℝ) := by linarith
  have hn_le : n ≤ M := (Nat.cast_lt.mp (by
    have := mul_le_mul_of_nonneg_left hratio.le (Nat.cast_nonneg (k + l + m))
    have := mul_le_mul_of_nonneg_right (by exact_mod_cast hsum : ((k + l + m : ℕ) : ℝ) ≤ S)
      (by norm_num : (0 : ℝ) ≤ 0.69425)
    linarith [(index_linear_bounds h).2] : (n : ℝ) < M)).le
  set A : ℝ := (Anum : ℝ) / (Aden : ℝ); set epsLB : ℝ := (Enum : ℝ) / (Eden : ℝ)
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  have heps_pos : 0 < epsLB := by dsimp only [epsLB]; positivity
  have hε_pos : 0 < dujellaPethoEps M tau μ q := heps_pos.trans hε
  have hcheckR : A * (q : ℝ) / epsLB <
      (((fibPow 9 t).2 * 1618 + (fibPow 9 t).1 * 1000 : ℕ) : ℝ) / 1000 := by
    have hnatR : ((Anum * q * Eden * 1000 : ℕ) : ℝ) < ((Aden * Enum *
        ((fibPow 9 t).2 * 1618 + (fibPow 9 t).1 * 1000) : ℕ) : ℝ) := by exact_mod_cast hcheck
    push_cast at hnatR ⊢
    rw [show A * (q : ℝ) / epsLB = ((Anum : ℝ) * q * Eden) / (Aden * Enum) by
        dsimp only [A, epsLB]; field_simp [(Nat.cast_pos.mpr hAd).ne',
          (Nat.cast_pos.mpr hEn).ne', (Nat.cast_pos.mpr hEd).ne'],
      div_lt_div_iff₀ (mul_pos (Nat.cast_pos.mpr hAd) (Nat.cast_pos.mpr hEn)) (by norm_num)]
    linarith
  have hpow_gt : (((fibPow 9 t).2 * 1618 + (fibPow 9 t).1 * 1000 : ℕ) : ℝ) / 1000 <
      Real.goldenRatio ^ (t + 1) := by
    rw [goldenRatio_pow_eq_fib_mul_add t, fibPow_eq 9 t ht]
    have := Nat.cast_pos (α := ℝ).mpr (Nat.fib_pos.mpr (by omega : 0 < t + 1))
    have := one_point_six_one_eight_lt_goldenRatio; push_cast; nlinarith
  have hlog_lt : Real.log (A * (q : ℝ) / dujellaPethoEps M tau μ q) /
      Real.log Real.goldenRatio ≤ ((w : ℤ) : ℝ) := by
    have h1 := Real.log_lt_log (div_pos (mul_pos hA_pos (Nat.cast_pos.mpr hq)) hε_pos)
      ((div_lt_div_of_pos_left (mul_pos hA_pos (Nat.cast_pos.mpr hq))
        heps_pos hε).trans (hcheckR.trans hpow_gt))
    rw [Real.log_pow] at h1; push_cast at h1 ⊢
    exact ((div_lt_iff₀ (Real.log_pos Real.one_lt_goldenRatio)).mpr h1).le.trans
      (by exact_mod_cast htw)
  exact not_dujellaPetho_abs_lt_of_le (M := M) (q := q) hq hA_pos Real.one_lt_goldenRatio
    hε_pos (m := (n : ℤ)) (n := (v : ℤ)) (k := (w : ℤ)) (by simpa using hn_le) hlog_lt
    (by simpa using hlin)

/-- Ordered first-index reduction: every positive-integer solution $(k, l, m, n)$ of
$F_k F_l F_m = J_n$ with $k \le l \le m$ satisfies $k \le 110$. -/
theorem reduced_k_le_of_le {k l m n : ℕ} (hkl : k ≤ l) (hlm : l ≤ m)
    (h : IsFibProdJacobsthal k l m n) : k ≤ 110 := by
  by_contra! hk111
  have hm_lt := max_index_lt_bound_of_le h hkl hlm
  exact dujellaPetho_step (M := 12351 * 10 ^ 39) (q := q91) (S := 3 * (593 * 10 ^ 40))
    (v := k + l + m) (w := 2 * k) (t := 221) (Anum := 3345) (Aden := 100) (Enum := 26)
    (Eden := 100) h muOne (by omega) (by omega) (by linarith [stepOne_eps_gt])
    (by simpa [show (3345 : ℝ) / 100 = 33.45 by norm_num] using
      (linearFormOne_pos_and_lt hkl hlm (by omega) h).2)

/-- Ordered second-index reduction: every positive-integer solution $(k, l, m, n)$ of
$F_k F_l F_m = J_n$ with $k \le l \le m$ satisfies $l \le 114$. -/
theorem reduced_l_le_of_le {k l m n : ℕ} (hkl : k ≤ l) (hlm : l ≤ m)
    (h : IsFibProdJacobsthal k l m n) : l ≤ 114 := by
  have hk110 := reduced_k_le_of_le hkl hlm h
  by_contra! hl115
  have hm_lt := max_index_lt_bound_of_le h hkl hlm
  have hlin := (linearFormTwo_pos_and_lt hlm (by omega) h).2
  rw [show (12.63 : ℝ) = (1263 : ℝ) / 100 by norm_num] at hlin
  by_cases hmem : k = 9 ∨ k = 55 ∨ k = 98 ∨ k = 99
  · exact dujellaPetho_step (M := 824 * 10 ^ 40) (q := q92) (S := 110 + 2 * (593 * 10 ^ 40))
      (v := l + m) (w := 2 * l) (t := 229) (Anum := 1263) (Aden := 100) (Enum := 17)
      (Eden := 100) h (muTwo k) (by omega) (by omega)
      (by linarith [stepTwo_eps_gt_q92 hmem]) hlin
  · push Not at hmem
    exact dujellaPetho_step (M := 824 * 10 ^ 40) (q := q91) (S := 110 + 2 * (593 * 10 ^ 40))
      (v := l + m) (w := 2 * l) (t := 229) (Anum := 1263) (Aden := 100) (Enum := 12)
      (Eden := 10000) h (muTwo k) (by omega) (by omega)
      (by linarith [stepTwo_eps_gt_q91 h.1 hk110 hmem.1 hmem.2.1 hmem.2.2.1 hmem.2.2.2]) hlin

/-- Ordered third-index reduction: every positive-integer solution $(k, l, m, n)$ of
$F_k F_l F_m = J_n$ with $k \le l \le m$ satisfies $m \le 236$. -/
theorem reduced_m_le_of_le {k l m n : ℕ} (hkl : k ≤ l) (hlm : l ≤ m)
    (h : IsFibProdJacobsthal k l m n) : m ≤ 236 := by
  have hk110 := reduced_k_le_of_le hkl hlm h
  have hl114 := reduced_l_le_of_le hkl hlm h
  by_contra! hm237
  have hm_lt := max_index_lt_bound_of_le h hkl hlm
  have hlin := (linearFormThree_pos_and_lt (by omega) h).2
  rw [show (3.51 : ℝ) = (351 : ℝ) / 100 by norm_num] at hlin
  by_cases hmem : (k, l) = (7, 109) ∨ (k, l) = (27, 55) ∨ (k, l) = (29, 31) ∨
      (k, l) = (30, 39) ∨ (k, l) = (42, 106) ∨ (k, l) = (75, 108)
  · exact dujellaPetho_step (M := 412 * 10 ^ 40) (q := q92) (S := 110 + 114 + 593 * 10 ^ 40)
      (v := m) (w := m) (t := 236) (Anum := 351) (Aden := 100) (Enum := 35) (Eden := 1000)
      h (muThree k l) (by omega) (by omega) (by linarith [stepThree_eps_gt_q92 hmem]) hlin
  · push Not at hmem
    exact dujellaPetho_step (M := 412 * 10 ^ 40) (q := q93) (S := 110 + 114 + 593 * 10 ^ 40)
      (v := m) (w := m) (t := 236) (Anum := 351) (Aden := 100) (Enum := 19) (Eden := 100000)
      h (muThree k l) (by omega) (by omega)
      (by linarith [stepThree_eps_gt_q93 h.1 hk110 hkl hl114 hmem]) hlin

/-- Global reduced index bound: every positive-integer solution $(k, l, m, n)$ of
$F_k F_l F_m = J_n$ satisfies $m \le 236$. -/
theorem reduced_m_le {k l m n : ℕ} (h : IsFibProdJacobsthal k l m n) : m ≤ 236 := by
  have c12 : ∀ {a b c : ℕ}, IsFibProdJacobsthal a b c n → IsFibProdJacobsthal b a c n :=
    fun p => ⟨p.2.1, p.1, p.2.2.1, p.2.2.2.1, by rw [← p.2.2.2.2]; ring⟩
  have c23 : ∀ {a b c : ℕ}, IsFibProdJacobsthal a b c n → IsFibProdJacobsthal a c b n :=
    fun p => ⟨p.1, p.2.2.1, p.2.1, p.2.2.2.1, by rw [← p.2.2.2.2]; ring⟩
  suffices ∀ a b c : ℕ, IsFibProdJacobsthal a b c n → a ≤ b → c ≤ 236 by
    rcases le_total k l with hkl | hlk <;> [exact this k l m h hkl; exact this l k m (c12 h) hlk]
  intro a b c habc hab
  rcases le_total b c with hbc | hcb
  · exact reduced_m_le_of_le hab hbc habc
  · rcases le_total a c with hac | hca <;>
      [exact hcb.trans (reduced_m_le_of_le hac hcb (c23 habc));
       exact hcb.trans (reduced_m_le_of_le hca hab (c12 (c23 habc)))]

end Papers.arxiv_2607_20763
