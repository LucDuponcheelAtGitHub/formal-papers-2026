module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Robles, "Heath-Brown identities for
   fractional powers of $\zeta$", arXiv:2608.07198, https://arxiv.org/abs/2608.07198. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_07198.AnalyticKernelTools
public import Papers.arxiv_2608_07198.ArithAppTools
public import Papers.arxiv_2608_07198.MomentMajorModel

import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Data.Nat.Totient
import Papers.arxiv_2608_07198.MajorArcs
import Papers.arxiv_2608_07198.SelbergDelangeInput

/-!
# Major-Arc Model Replacement and Scalar Moment Asymptotic

Formalizes Lemma 5.14 (`lem:model-replacement`) and Theorem 1.7 (`thm:scalar`) from Section 5.5 of
Nicolas Robles, "Heath-Brown identities for fractional powers of $\zeta$" (`arXiv:2608.07198`).
All proofs use only standard Lean axioms.

## Main declarations

- `lem_model_replacement`: Lemma 5.14 (`lem:model-replacement`) replacing $S_z(\alpha)$ by the
  major-arc model $T_q(\beta)$ inside the $L^s$ major-arc integral.
- `scalarMomentConst`, `scalarMomentConst_def`, `scalarMomentConst_pos`: leading constant
  $\gamma_0 = (A_s / |\Gamma(z)|^s) \mathfrak{G}_s(z)$ and its positivity.
- `thm_scalar`: Theorem 1.7 (`thm:scalar`) giving the $L^s$ moment asymptotic of $S_z(X, \alpha)$
  for rational $z$ with $0 < |z| < 1$ and real $s > 2$.
-/

public section

namespace Papers.arxiv_2608_07198

open Complex Finset MeasureTheory Real Set
open scoped Pointwise

/-! ### Parameter inequalities for `momentParamB` and `momentParamJ` -/

private lemma momentParamB_ge_two_div {z : ℚ} (hz1 : |z| < 1) {s : ℝ} (hs : 2 < s) :
    2 / (s - 2) ≤ momentParamB z s := by
  rw [momentParamB_def]
  have hCpos : 0 < mainLogExp z.num.natAbs z.den := mainLogExp_pos z.num.natAbs z.den
  have hz_lt : (z : ℝ) < 1 := (abs_lt.mp (by exact_mod_cast hz1 : |(z : ℝ)| < 1)).2
  have hnum : 2 ≤ 2 * (s * (1 - (z : ℝ)) + 1) := by nlinarith
  have hdiv : 2 / (s - 2) ≤ 2 * (s * (1 - (z : ℝ)) + 1) / (s - 2) :=
    div_le_div_of_nonneg_right hnum (by linarith)
  linarith

private lemma momentParamB_pos {z : ℚ} (hz1 : |z| < 1) {s : ℝ} (hs : 2 < s) :
    0 < momentParamB z s :=
  lt_of_lt_of_le (by positivity) (momentParamB_ge_two_div hz1 hs)

private lemma momentParamB_minor_exp (z : ℚ) {s : ℝ} (hs : 2 < s) :
    (s - 2) * (mainLogExp z.num.natAbs z.den - momentParamB z s / 2) =
      s * ((z : ℝ) - 1) - 1 := by
  rw [momentParamB_def]
  have hs2 : s - 2 ≠ 0 := by linarith
  field_simp [hs2]
  ring

private lemma one_le_momentParamJ {z : ℚ} (hz1 : |z| < 1) {s : ℝ} (hs : 2 < s) :
    1 ≤ momentParamJ z s := by
  rw [momentParamJ_def]
  have hB : 0 < momentParamB z s := momentParamB_pos hz1 hs
  have hlt : (1 : ℝ) < (⌈4 * momentParamB z s + 4 * s + 8⌉₊ : ℝ) :=
    lt_of_lt_of_le (by linarith) (Nat.le_ceil _)
  exact_mod_cast hlt.le

private lemma momentParamJ_exp_bounds {z : ℚ} (hz1 : |z| < 1) {s : ℝ} (hs : 2 < s) :
    -(momentParamJ z s : ℝ) - 1 + (z : ℝ) + 2 * momentParamB z s ≤
      -((momentParamJ z s : ℝ) - 2 * momentParamB z s - 1) ∧
    (s - 2) * ((z : ℝ) - 1) - ((momentParamJ z s : ℝ) - 2 * momentParamB z s - 1) +
      2 * momentParamB z s ≤ s * ((z : ℝ) - 1) - 1 ∧
    -s * ((momentParamJ z s : ℝ) - 2 * momentParamB z s - 1) + 3 * momentParamB z s ≤
      s * ((z : ℝ) - 1) - 1 := by
  set B := momentParamB z s
  set J₁ := momentParamJ z s
  set A₁ : ℝ := (J₁ : ℝ) - 2 * B - 1
  set θ : ℝ := s * ((z : ℝ) - 1)
  have hB : 0 < B := momentParamB_pos hz1 hs
  have hz_abs : |(z : ℝ)| < 1 := by exact_mod_cast hz1
  have hz_gt : -1 < (z : ℝ) := (abs_lt.mp hz_abs).1
  have hz_lt : (z : ℝ) < 1 := (abs_lt.mp hz_abs).2
  have hJ_ceil : 4 * B + 4 * s + 8 ≤ (J₁ : ℝ) := by
    dsimp only [J₁]; rw [momentParamJ_def]; exact Nat.le_ceil _
  have hA₁ : 2 * B + 4 * s + 7 ≤ A₁ := by dsimp only [A₁]; linarith
  have hθ_gt : -2 * s < θ := by dsimp only [θ]; nlinarith
  have hprod_le : (s - 2) * ((z : ℝ) - 1) ≤ 0 := by nlinarith
  refine ⟨by dsimp only [A₁]; linarith, by linarith, ?_⟩
  have hsA₁ : 2 * A₁ ≤ s * A₁ := by nlinarith
  linarith

/-! ### Weight integral bound for `lem:model-replacement` -/

private lemma integral_majorArc_weight_le {s Y T : ℝ} (hs : 2 < s) (hY : 0 < Y) (hT : 0 ≤ T) :
    Integrable (fun β : ℝ ↦ (if β = 0 then Y else min Y (1 / |β|)) ^ (s - 1)) ∧
    ∫ β in (-T)..T, (if β = 0 then Y else min Y (1 / |β|)) ^ (s - 1) ≤
      (2 * (1 + 1 / (s - 2))) * Y ^ (s - 2) := by
  let g : ℝ → ℝ := fun β ↦ (if β = 0 then Y else min Y (1 / |β|)) ^ (s - 1)
  have hg_nn : ∀ β : ℝ, 0 ≤ g β := fun β ↦ by
    dsimp only [g]
    refine Real.rpow_nonneg ?_ _
    split_ifs
    · exact hY.le
    · exact le_min hY.le (by positivity)
  have hg_even : ∀ β : ℝ, g (-β) = g β := fun β ↦ by
    dsimp only [g]; simp [abs_neg]
  have hinvY_pos : 0 < 1 / Y := one_div_pos.mpr hY
  have hIoc_eq : Set.EqOn g (fun _ : ℝ ↦ Y ^ (s - 1)) (Set.Ioc 0 (1 / Y)) := fun β hβ ↦ by
    dsimp only [g]
    have hβ0 : β ≠ 0 := hβ.1.ne'
    rw [ite_eq_right_iff.mpr fun h ↦ (hβ0 h).elim, abs_of_pos hβ.1]
    have hle : Y ≤ 1 / β := by
      rw [le_div_iff₀ hβ.1, mul_comm]
      exact (le_div_iff₀ hY).mp hβ.2
    rw [min_eq_left hle]
  have hIoi_eq : Set.EqOn g (fun β : ℝ ↦ β ^ (-(s - 1))) (Set.Ioi (1 / Y)) := fun β hβ ↦ by
    dsimp only [g]
    have hβ_pos : 0 < β := lt_trans hinvY_pos hβ
    rw [ite_eq_right_iff.mpr fun h ↦ (hβ_pos.ne' h).elim, abs_of_pos hβ_pos]
    have hle : 1 / β ≤ Y := by
      rw [div_le_iff₀ hβ_pos, mul_comm]
      exact ((div_lt_iff₀ hY).mp hβ).le
    rw [min_eq_right hle, one_div, Real.inv_rpow hβ_pos.le, Real.rpow_neg hβ_pos.le]
  have hIoc_int : IntegrableOn g (Set.Ioc 0 (1 / Y)) :=
    (integrableOn_const (by simp : volume (Set.Ioc 0 (1 / Y)) ≠ ⊤)).congr_fun hIoc_eq.symm
      measurableSet_Ioc
  have hIoc_val : ∫ β in Set.Ioc 0 (1 / Y), g β = Y ^ (s - 2) := by
    rw [setIntegral_congr_fun measurableSet_Ioc hIoc_eq, setIntegral_const, smul_eq_mul,
      Measure.real_def, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith), sub_zero]
    rw [one_div, ← Real.rpow_neg_one Y, ← Real.rpow_add hY]
    congr 1; ring
  have hIoi_int_pow : IntegrableOn (fun β : ℝ ↦ β ^ (-(s - 1))) (Set.Ioi (1 / Y)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hinvY_pos
  have hIoi_int : IntegrableOn g (Set.Ioi (1 / Y)) :=
    hIoi_int_pow.congr_fun hIoi_eq.symm measurableSet_Ioi
  have hIoi_val : ∫ β in Set.Ioi (1 / Y), g β = Y ^ (s - 2) / (s - 2) := by
    rw [setIntegral_congr_fun measurableSet_Ioi hIoi_eq,
      integral_Ioi_rpow_of_lt (by linarith) hinvY_pos]
    have hpow : (1 / Y) ^ (-(s - 1) + 1) = Y ^ (s - 2) := by
      rw [one_div, ← Real.rpow_neg_one Y, ← Real.rpow_mul hY.le]
      congr 1; ring
    rw [hpow, show -(s - 1) + 1 = -(s - 2) by ring, neg_div_neg_eq]
  have hunion : Set.Ioc 0 (1 / Y) ∪ Set.Ioi (1 / Y) = Set.Ioi 0 :=
    Set.Ioc_union_Ioi_eq_Ioi hinvY_pos.le
  have hdisj : Disjoint (Set.Ioc 0 (1 / Y)) (Set.Ioi (1 / Y)) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2
  have hIoi0_int : IntegrableOn g (Set.Ioi 0) := by
    rw [← hunion]; exact hIoc_int.union hIoi_int
  have hIoi0_val : ∫ β in Set.Ioi 0, g β = (1 + 1 / (s - 2)) * Y ^ (s - 2) := by
    rw [← hunion, setIntegral_union hdisj measurableSet_Ioi hIoc_int hIoi_int, hIoc_val, hIoi_val]
    ring
  have hIic0_int : IntegrableOn g (Set.Iic 0) := by
    have hcomp := hIoi0_int.comp_neg
    have hpre : -Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by
      ext β; simp
    rw [hpre] at hcomp
    have hIio : IntegrableOn g (Set.Iio 0) :=
      hcomp.congr_fun (fun β _ ↦ hg_even β) measurableSet_Iio
    exact hIio.congr_set_ae MeasureTheory.Iio_ae_eq_Iic.symm
  have hg_int : Integrable g := by
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
    exact hIic0_int.union hIoi0_int
  refine ⟨hg_int, ?_⟩
  have hfull : ∫ β : ℝ, g β = (2 * (1 + 1 / (s - 2))) * Y ^ (s - 2) := by
    have hsplit := intervalIntegral.integral_Iic_add_Ioi (b := (0 : ℝ)) hIic0_int hIoi0_int
    have hIic : ∫ β in Set.Iic (0 : ℝ), g β = ∫ β in Set.Ioi (0 : ℝ), g β := by
      have hc := integral_comp_neg_Ioi (0 : ℝ) g
      simpa [hg_even] using hc.symm
    linarith [hIoi0_val]
  rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T), ← hfull]
  exact setIntegral_le_integral hg_int (Filter.Eventually.of_forall hg_nn)

/-! ### Lemma `lem:model-replacement` -/

private lemma card_coprime_filter_eq_totient (q : ℕ) :
    ((Finset.range q).filter (·.Coprime q)).card = q.totient := by
  rw [Nat.totient_eq_card_coprime]
  congr 1
  exact Finset.filter_congr fun _ _ ↦ Nat.coprime_comm

/-- Lemma 5.14 (`lem:model-replacement`): replacing
$S_z(\alpha)$ by the major-arc model $T_q(\beta)$ in the $L^s$ integral over the major arcs
$\mathfrak{M}$ introduces an error of size $O_{s, z}(X^{s - 1} (\log X)^{s (z - 1) - 1})$. -/
theorem lem_model_replacement {z : ℚ} (hz0 : 0 < |z|) (hz1 : |z| < 1) {s : ℝ} (hs : 2 < s) :
    ∃ X₀ M : ℝ, 4 ≤ X₀ ∧ 0 < M ∧ ∀ X : ℝ, X₀ ≤ X →
      let L := Real.log X
      let P := L ^ momentParamB z s
      |(∫ α in majorArcs X P, ‖expSum ((z : ℝ) : ℂ) X α‖ ^ s) -
        ∑ q ∈ Finset.Icc 1 ⌊P⌋₊, (q.totient : ℝ) *
          ∫ β in (-P / X)..(P / X), ‖majorArcModel (z : ℝ) (momentParamJ z s) X q β‖ ^ s| ≤
        M * X ^ (s - 1) * L ^ (s * ((z : ℝ) - 1) - 1) := by
  have hz0_r : 0 < |(z : ℝ)| := by exact_mod_cast hz0
  have hz1_r : |(z : ℝ)| < 1 := by exact_mod_cast hz1
  have hz_lt1 : (z : ℝ) < 1 := (abs_lt.mp hz1_r).2
  set B := momentParamB z s
  set J₁ := momentParamJ z s
  have hBpos : 0 < B := momentParamB_pos hz1 hs
  have hJ₁ : 1 ≤ J₁ := one_le_momentParamJ hz1 hs
  set A₁ : ℝ := (J₁ : ℝ) - 2 * B - 1
  set θ : ℝ := s * ((z : ℝ) - 1)
  obtain ⟨hexp_maj, hexp1, hexp2⟩ := momentParamJ_exp_bounds hz1 hs
  let ε : ℝ := (s - 2) / (4 * s)
  have hε0 : 0 < ε := by positivity
  have hε_lt1 : ε < 1 := by
    dsimp only [ε]
    rw [div_lt_one (by positivity)]
    linarith
  obtain ⟨X₁, hX₁4, hX₁⟩ := exists_majorArcs_threshold hBpos
  obtain ⟨C_maj, hC_maj_pos, hmaj⟩ := thm_major hz0_r hz1_r hBpos J₁ hJ₁
  choose Clam hClam_pos hClam_bd using fun j : ℕ ↦
    exists_norm_majorArcCoeff_le hz1_r j hε0
  choose Cw_all hCw_all_pos hCw_all using fun j : ℕ ↦
    exists_norm_logOscIntegral_le_all (w := (z : ℝ) - 1 - (j : ℝ))
      (by linarith [Nat.cast_nonneg (α := ℝ) j])
  choose Cw hCw_pos hCw using fun j : ℕ ↦
    exists_norm_logOscIntegral_le (w := (z : ℝ) - 1 - (j : ℝ))
      (by linarith [Nat.cast_nonneg (α := ℝ) j])
  obtain ⟨Cp, hCp_pos, hCp⟩ := exists_abs_norm_rpow_sub_norm_rpow_le_alt (s := s) (by linarith)
  let C_T : ℝ := ∑ j ∈ Finset.range J₁, Clam j * max (Cw_all j) (Cw j)
  have hCT_pos : 0 < C_T := by
    have h0_mem : 0 ∈ Finset.range J₁ := Finset.mem_range.mpr hJ₁
    have h0_pos : 0 < Clam 0 * max (Cw_all 0) (Cw 0) :=
      mul_pos (hClam_pos 0) (lt_of_lt_of_le (hCw_all_pos 0) (le_max_left _ _))
    exact lt_of_lt_of_le h0_pos (Finset.single_le_sum
      (fun j _ ↦ mul_nonneg (hClam_pos j).le
        (le_trans (hCw_all_pos j).le (le_max_left _ _))) h0_mem)
  let W : ℝ := 2 * (1 + 1 / (s - 2))
  have hW_pos : 0 < W := by
    have : 0 < 1 / (s - 2) := one_div_pos.mpr (by linarith)
    dsimp only [W]; linarith
  let M : ℝ := Cp * C_T ^ (s - 1) * C_maj * W + 2 * Cp * C_maj ^ s
  have hM_pos : 0 < M := by
    have h1 : 0 < Cp * C_T ^ (s - 1) * C_maj * W := by positivity
    have h2 : 0 < 2 * Cp * C_maj ^ s := by positivity
    dsimp only [M]; linarith
  refine ⟨X₁, M, hX₁4, hM_pos, fun X hX ↦ ?_⟩
  set L := Real.log X
  set P := L ^ B
  have hX4 : 4 ≤ X := hX₁4.trans hX
  have hXpos : 0 < X := by linarith
  have hL1 : 1 < L := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log X := Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hLpos : 0 < L := by linarith
  obtain ⟨hP1, hXP⟩ := hX₁ X hX
  have hPpos : 0 < P := by linarith
  have hPX_nn : 0 ≤ P / X := by positivity
  set Y : ℝ := X * L ^ ((z : ℝ) - 1)
  have hYpos : 0 < Y := by positivity
  set E : ℝ := C_maj * X * L ^ (-A₁)
  have hEpos : 0 < E := by positivity
  let m : ℝ → ℝ := fun β ↦ if β = 0 then Y else min Y (1 / |β|)
  have hm_nn : ∀ β : ℝ, 0 ≤ m β := fun β ↦ by
    dsimp only [m]; split_ifs
    · exact hYpos.le
    · exact le_min hYpos.le (by positivity)
  have hT_bd : ∀ q : ℕ, 1 ≤ q → ∀ β : ℝ,
      ‖majorArcModel (z : ℝ) J₁ X q β‖ ≤ C_T * (q : ℝ) ^ (-1 + ε) * m β := fun q hq1 β ↦ by
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
    rw [majorArcModel_def]
    calc ‖∑ j ∈ Finset.range J₁,
            majorArcCoeff (z : ℝ) q j * logOscIntegral ((z : ℝ) - 1 - (j : ℝ)) X β‖
        ≤ ∑ j ∈ Finset.range J₁,
            ‖majorArcCoeff (z : ℝ) q j * logOscIntegral ((z : ℝ) - 1 - (j : ℝ)) X β‖ :=
          norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range J₁,
            (Clam j * max (Cw_all j) (Cw j)) * (q : ℝ) ^ (-1 + ε) * m β := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [norm_mul]
          have hLj : L ^ ((z : ℝ) - 1 - (j : ℝ)) ≤ L ^ ((z : ℝ) - 1) :=
            Real.rpow_le_rpow_of_exponent_le hL1.le (by linarith [Nat.cast_nonneg (α := ℝ) j])
          have hYj : X * L ^ ((z : ℝ) - 1 - (j : ℝ)) ≤ Y :=
            mul_le_mul_of_nonneg_left hLj hXpos.le
          have hW_bd : ‖logOscIntegral ((z : ℝ) - 1 - (j : ℝ)) X β‖ ≤
              max (Cw_all j) (Cw j) * m β := by
            dsimp only [m]; split_ifs with hβ0
            · calc ‖logOscIntegral ((z : ℝ) - 1 - (j : ℝ)) X β‖
                  ≤ Cw_all j * X * L ^ ((z : ℝ) - 1 - (j : ℝ)) := hCw_all j X hX4 β
                _ = Cw_all j * (X * L ^ ((z : ℝ) - 1 - (j : ℝ))) := by ring
                _ ≤ max (Cw_all j) (Cw j) * Y :=
                    mul_le_mul (le_max_left _ _) hYj (by positivity)
                      (le_trans (hCw_all_pos j).le (le_max_left _ _))
            · calc ‖logOscIntegral ((z : ℝ) - 1 - (j : ℝ)) X β‖
                  ≤ Cw j * min (X * L ^ ((z : ℝ) - 1 - (j : ℝ))) (1 / |β|) :=
                    hCw j X hX4 β hβ0
                _ ≤ max (Cw_all j) (Cw j) * min Y (1 / |β|) :=
                    mul_le_mul (le_max_right _ _) (min_le_min_right _ hYj)
                      (le_min (by positivity) (by positivity))
                      (le_trans (hCw_pos j).le (le_max_right _ _))
          calc ‖majorArcCoeff (z : ℝ) q j‖ * ‖logOscIntegral ((z : ℝ) - 1 - (j : ℝ)) X β‖
              ≤ (Clam j * (q : ℝ) ^ (-1 + ε)) * (max (Cw_all j) (Cw j) * m β) :=
                mul_le_mul (hClam_bd j q hq1) hW_bd (norm_nonneg _)
                  (mul_nonneg (hClam_pos j).le (Real.rpow_nonneg hqpos.le _))
            _ = (Clam j * max (Cw_all j) (Cw j)) * (q : ℝ) ^ (-1 + ε) * m β := by ring
      _ = C_T * (q : ℝ) ^ (-1 + ε) * m β := by
          dsimp only [C_T]; rw [← Finset.sum_mul, ← Finset.sum_mul]
  obtain ⟨hm_int, hm_le⟩ := integral_majorArc_weight_le hs hYpos hPX_nn
  have hpair_bd : ∀ q ∈ Finset.Icc 1 ⌊P⌋₊, ∀ r ∈ (Finset.range q).filter (·.Coprime q),
      |(∫ β in (-P / X)..(P / X), ‖expSum ((z : ℝ) : ℂ) X ((r : ℝ) / (q : ℝ) + β)‖ ^ s) -
        ∫ β in (-P / X)..(P / X), ‖majorArcModel (z : ℝ) J₁ X q β‖ ^ s| ≤
      (Cp * C_T ^ (s - 1) * E * (q : ℝ) ^ ((-1 + ε) * (s - 1))) * (W * Y ^ (s - 2)) +
        (Cp * E ^ s) * (2 * P / X) := fun q hq r hr ↦ by
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
    have hqP : (q : ℝ) ≤ P :=
      (Nat.cast_le.mpr (Finset.mem_Icc.mp hq).2).trans (Nat.floor_le hPpos.le)
    have hcop_nat : r.Coprime q := (Finset.mem_filter.mp hr).2
    have hcop : IsCoprime (r : ℤ) (q : ℤ) :=
      Int.isCoprime_iff_nat_coprime.mpr (by simpa [Int.natAbs_natCast] using hcop_nat)
    have hS_cont : Continuous (fun β : ℝ ↦
        ‖expSum ((z : ℝ) : ℂ) X ((r : ℝ) / (q : ℝ) + β)‖ ^ s) :=
      (((continuous_expSum ((z : ℝ) : ℂ) X).comp
        (continuous_const.add continuous_id)).norm).rpow_const fun _ ↦ Or.inr (by linarith)
    have hT_cont : Continuous (fun β : ℝ ↦ ‖majorArcModel (z : ℝ) J₁ X q β‖ ^ s) :=
      ((continuous_majorArcModel (z : ℝ) J₁ (by linarith) q).norm).rpow_const
        fun _ ↦ Or.inr (by linarith)
    have hS_int : IntervalIntegrable
        (fun β : ℝ ↦ ‖expSum ((z : ℝ) : ℂ) X ((r : ℝ) / (q : ℝ) + β)‖ ^ s)
        volume (-P / X) (P / X) := hS_cont.intervalIntegrable _ _
    have hT_int : IntervalIntegrable
        (fun β : ℝ ↦ ‖majorArcModel (z : ℝ) J₁ X q β‖ ^ s)
        volume (-P / X) (P / X) := hT_cont.intervalIntegrable _ _
    have hpt : ∀ β ∈ Set.Icc (-P / X) (P / X),
        |‖expSum ((z : ℝ) : ℂ) X ((r : ℝ) / (q : ℝ) + β)‖ ^ s -
          ‖majorArcModel (z : ℝ) J₁ X q β‖ ^ s| ≤
        (Cp * C_T ^ (s - 1) * E * (q : ℝ) ^ ((-1 + ε) * (s - 1))) * (m β) ^ (s - 1) +
          Cp * E ^ s := fun β hβ ↦ by
      have hβ_abs : |β| ≤ P / X := abs_le.mpr ⟨by linarith [hβ.1, neg_div X P], hβ.2⟩
      have hdiff_le : ‖expSum ((z : ℝ) : ℂ) X ((r : ℝ) / (q : ℝ) + β) -
          majorArcModel (z : ℝ) J₁ X q β‖ ≤ E := by
        rw [majorArcModel_def]
        have h1 := hmaj X β (r : ℤ) q (by linarith) hq1 hqP hcop hβ_abs
        rw [Int.cast_natCast] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hL1.le hexp_maj) (by positivity))
      have hTpow : ‖majorArcModel (z : ℝ) J₁ X q β‖ ^ (s - 1) ≤
          C_T ^ (s - 1) * (q : ℝ) ^ ((-1 + ε) * (s - 1)) * (m β) ^ (s - 1) := by
        calc ‖majorArcModel (z : ℝ) J₁ X q β‖ ^ (s - 1)
            ≤ (C_T * (q : ℝ) ^ (-1 + ε) * m β) ^ (s - 1) :=
              Real.rpow_le_rpow (norm_nonneg _) (hT_bd q hq1 β) (by linarith)
          _ = (C_T * (q : ℝ) ^ (-1 + ε)) ^ (s - 1) * (m β) ^ (s - 1) :=
              Real.mul_rpow (by positivity) (hm_nn β)
          _ = C_T ^ (s - 1) * (q : ℝ) ^ ((-1 + ε) * (s - 1)) * (m β) ^ (s - 1) := by
              rw [Real.mul_rpow hCT_pos.le (Real.rpow_nonneg hqpos.le _),
                ← Real.rpow_mul hqpos.le]
      have hEpow : ‖expSum ((z : ℝ) : ℂ) X ((r : ℝ) / (q : ℝ) + β) -
          majorArcModel (z : ℝ) J₁ X q β‖ ^ (s - 1) ≤ E ^ (s - 1) :=
        Real.rpow_le_rpow (norm_nonneg _) hdiff_le (by linarith)
      have hEs : E ^ (s - 1) * E = E ^ s := by
        conv_lhs => rhs; rw [← Real.rpow_one E]
        rw [← Real.rpow_add hEpos]; ring_nf
      calc |‖expSum ((z : ℝ) : ℂ) X ((r : ℝ) / (q : ℝ) + β)‖ ^ s -
              ‖majorArcModel (z : ℝ) J₁ X q β‖ ^ s|
          ≤ Cp * (‖majorArcModel (z : ℝ) J₁ X q β‖ ^ (s - 1) +
              ‖expSum ((z : ℝ) : ℂ) X ((r : ℝ) / (q : ℝ) + β) -
                majorArcModel (z : ℝ) J₁ X q β‖ ^ (s - 1)) *
              ‖expSum ((z : ℝ) : ℂ) X ((r : ℝ) / (q : ℝ) + β) -
                majorArcModel (z : ℝ) J₁ X q β‖ := hCp _ _
        _ ≤ Cp * (C_T ^ (s - 1) * (q : ℝ) ^ ((-1 + ε) * (s - 1)) * (m β) ^ (s - 1) +
              E ^ (s - 1)) * E :=
            mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add hTpow hEpow) hCp_pos.le)
              hdiff_le (norm_nonneg _) (by positivity)
        _ = (Cp * C_T ^ (s - 1) * E * (q : ℝ) ^ ((-1 + ε) * (s - 1))) * (m β) ^ (s - 1) +
              Cp * (E ^ (s - 1) * E) := by ring
        _ = (Cp * C_T ^ (s - 1) * E * (q : ℝ) ^ ((-1 + ε) * (s - 1))) * (m β) ^ (s - 1) +
              Cp * E ^ s := by rw [hEs]
    have hle_ab : -P / X ≤ P / X := by rw [neg_div]; linarith
    rw [← intervalIntegral.integral_sub hS_int hT_int]
    have habs := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
      (a := -P / X) (b := P / X)
      (f := fun β ↦ ‖expSum ((z : ℝ) : ℂ) X ((r : ℝ) / (q : ℝ) + β)‖ ^ s -
        ‖majorArcModel (z : ℝ) J₁ X q β‖ ^ s) hle_ab
    have hrhs_int : IntervalIntegrable (fun β : ℝ ↦
        (Cp * C_T ^ (s - 1) * E * (q : ℝ) ^ ((-1 + ε) * (s - 1))) * (m β) ^ (s - 1) +
          Cp * E ^ s) volume (-P / X) (P / X) :=
      (hm_int.intervalIntegrable.const_mul _).add intervalIntegrable_const
    have hmono := intervalIntegral.integral_mono_on hle_ab (hS_int.sub hT_int).abs hrhs_int hpt
    rw [intervalIntegral.integral_add (hm_int.intervalIntegrable.const_mul _)
      intervalIntegrable_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul,
      show P / X - -P / X = 2 * P / X by ring] at hmono
    have hm_le' : ∫ β in (-P / X)..(P / X), (m β) ^ (s - 1) ≤ W * Y ^ (s - 2) := by
      simpa only [m, W, neg_div] using hm_le
    calc |∫ β in (-P / X)..(P / X),
            (‖expSum ((z : ℝ) : ℂ) X ((r : ℝ) / (q : ℝ) + β)‖ ^ s -
              ‖majorArcModel (z : ℝ) J₁ X q β‖ ^ s)|
        ≤ (Cp * C_T ^ (s - 1) * E * (q : ℝ) ^ ((-1 + ε) * (s - 1))) *
            (∫ β in (-P / X)..(P / X), (m β) ^ (s - 1)) +
          2 * P / X * (Cp * E ^ s) := habs.trans hmono
      _ ≤ (Cp * C_T ^ (s - 1) * E * (q : ℝ) ^ ((-1 + ε) * (s - 1))) * (W * Y ^ (s - 2)) +
            (Cp * E ^ s) * (2 * P / X) := by
          have h1 := mul_le_mul_of_nonneg_left hm_le' (by positivity :
            0 ≤ Cp * C_T ^ (s - 1) * E * (q : ℝ) ^ ((-1 + ε) * (s - 1)))
          linarith
  have hS_cont_all : Continuous (fun α : ℝ ↦ ‖expSum ((z : ℝ) : ℂ) X α‖ ^ s) :=
    ((continuous_expSum ((z : ℝ) : ℂ) X).norm).rpow_const fun _ ↦ Or.inr (by linarith)
  dsimp only
  rw [integral_majorArcs_eq_sum hP1 hXP hS_cont_all]
  have hsum_mod : ∑ q ∈ Finset.Icc 1 ⌊P⌋₊, (q.totient : ℝ) *
      ∫ β in (-P / X)..(P / X), ‖majorArcModel (z : ℝ) J₁ X q β‖ ^ s =
      ∑ q ∈ Finset.Icc 1 ⌊P⌋₊, ∑ _r ∈ (Finset.range q).filter (·.Coprime q),
        ∫ β in (-P / X)..(P / X), ‖majorArcModel (z : ℝ) J₁ X q β‖ ^ s := by
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Finset.sum_const, nsmul_eq_mul, card_coprime_filter_eq_totient]
  rw [hsum_mod, ← Finset.sum_sub_distrib]
  have hcard_le : ((Finset.Icc 1 ⌊P⌋₊).card : ℝ) ≤ P := by
    rw [Nat.card_Icc]; simpa using Nat.floor_le hPpos.le
  have hqsum1 : ∑ q ∈ Finset.Icc 1 ⌊P⌋₊, (q.totient : ℝ) * (q : ℝ) ^ ((-1 + ε) * (s - 1)) ≤
      P ^ 2 := by
    calc ∑ q ∈ Finset.Icc 1 ⌊P⌋₊, (q.totient : ℝ) * (q : ℝ) ^ ((-1 + ε) * (s - 1))
        ≤ ∑ _q ∈ Finset.Icc 1 ⌊P⌋₊, P := by
          refine Finset.sum_le_sum fun q hq ↦ ?_
          have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
          have hq1_r : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
          have hqP : (q : ℝ) ≤ P :=
            (Nat.cast_le.mpr (Finset.mem_Icc.mp hq).2).trans (Nat.floor_le hPpos.le)
          have hphi : (q.totient : ℝ) ≤ (q : ℝ) := by exact_mod_cast q.totient_le
          have hexp_le : (-1 + ε) * (s - 1) ≤ -1 + ε := by nlinarith
          calc (q.totient : ℝ) * (q : ℝ) ^ ((-1 + ε) * (s - 1))
              ≤ (q : ℝ) * (q : ℝ) ^ (-1 + ε) :=
                mul_le_mul hphi (Real.rpow_le_rpow_of_exponent_le hq1_r hexp_le)
                  (Real.rpow_nonneg (by linarith) _) (by linarith)
            _ = (q : ℝ) ^ ε := by
                conv_lhs => lhs; rw [← Real.rpow_one (q : ℝ)]
                rw [← Real.rpow_add (by linarith)]; ring_nf
            _ ≤ (q : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hq1_r hε_lt1.le
            _ = (q : ℝ) := Real.rpow_one _
            _ ≤ P := hqP
      _ = ((Finset.Icc 1 ⌊P⌋₊).card : ℝ) * P := by simp
      _ ≤ P * P := mul_le_mul_of_nonneg_right hcard_le hPpos.le
      _ = P ^ 2 := by ring
  have hqsum2 : ∑ q ∈ Finset.Icc 1 ⌊P⌋₊, (q.totient : ℝ) ≤ P ^ 2 := by
    calc ∑ q ∈ Finset.Icc 1 ⌊P⌋₊, (q.totient : ℝ)
        ≤ ∑ _q ∈ Finset.Icc 1 ⌊P⌋₊, P := Finset.sum_le_sum fun q hq ↦ by
          have hphi : (q.totient : ℝ) ≤ (q : ℝ) := by exact_mod_cast q.totient_le
          exact hphi.trans
            ((Nat.cast_le.mpr (Finset.mem_Icc.mp hq).2).trans (Nat.floor_le hPpos.le))
      _ = ((Finset.Icc 1 ⌊P⌋₊).card : ℝ) * P := by simp
      _ ≤ P * P := mul_le_mul_of_nonneg_right hcard_le hPpos.le
      _ = P ^ 2 := by ring
  have hterm1 : P ^ 2 * (Cp * C_T ^ (s - 1) * E * (W * Y ^ (s - 2))) ≤
      (Cp * C_T ^ (s - 1) * C_maj * W) * X ^ (s - 1) * L ^ (θ - 1) := by
    have hP2 : P ^ 2 = L ^ (2 * B) := by
      dsimp only [P]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; push_cast; ring_nf
    have hYpow : Y ^ (s - 2) = X ^ (s - 2) * L ^ ((s - 2) * ((z : ℝ) - 1)) := by
      dsimp only [Y]
      rw [Real.mul_rpow hXpos.le (Real.rpow_nonneg hLpos.le _), ← Real.rpow_mul hLpos.le,
        mul_comm ((z : ℝ) - 1) (s - 2)]
    have hXpow : X * X ^ (s - 2) = X ^ (s - 1) := by
      conv_lhs => lhs; rw [← Real.rpow_one X]
      rw [← Real.rpow_add hXpos]; ring_nf
    have hLpow : L ^ (2 * B) * L ^ (-A₁) * L ^ ((s - 2) * ((z : ℝ) - 1)) =
        L ^ ((s - 2) * ((z : ℝ) - 1) - A₁ + 2 * B) := by
      rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]; congr 1; ring
    have heq : P ^ 2 * (Cp * C_T ^ (s - 1) * E * (W * Y ^ (s - 2))) =
        (Cp * C_T ^ (s - 1) * C_maj * W) * X ^ (s - 1) *
          L ^ ((s - 2) * ((z : ℝ) - 1) - A₁ + 2 * B) := by
      rw [hP2, hYpow, ← hXpow, ← hLpow]; dsimp only [E]; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1.le hexp1) (by positivity)
  have hterm2 : P ^ 2 * ((Cp * E ^ s) * (2 * P / X)) ≤
      (2 * Cp * C_maj ^ s) * X ^ (s - 1) * L ^ (θ - 1) := by
    have hP3 : P ^ 2 * P = L ^ (3 * B) := by
      dsimp only [P]
      rw [show (L ^ B) ^ 2 * L ^ B = (L ^ B) ^ (3 : ℕ) by ring, ← Real.rpow_natCast,
        ← Real.rpow_mul hLpos.le]
      push_cast; ring_nf
    have hEs : E ^ s = C_maj ^ s * X ^ s * L ^ (-s * A₁) := by
      dsimp only [E]
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hLpos.le _),
        Real.mul_rpow hC_maj_pos.le hXpos.le, ← Real.rpow_mul hLpos.le]
      congr 2; ring
    have hXpow : X ^ s / X = X ^ (s - 1) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one X, ← Real.rpow_add hXpos]; ring_nf
    have hLpow : L ^ (3 * B) * L ^ (-s * A₁) = L ^ (-s * A₁ + 3 * B) := by
      rw [← Real.rpow_add hLpos]; congr 1; ring
    have heq : P ^ 2 * ((Cp * E ^ s) * (2 * P / X)) =
        (2 * Cp * C_maj ^ s) * X ^ (s - 1) * L ^ (-s * A₁ + 3 * B) := by
      calc P ^ 2 * ((Cp * E ^ s) * (2 * P / X))
          = 2 * Cp * (P ^ 2 * P) * (E ^ s / X) := by ring
        _ = 2 * Cp * L ^ (3 * B) * (C_maj ^ s * (X ^ s / X) * L ^ (-s * A₁)) := by
            rw [hP3, hEs]; ring
        _ = (2 * Cp * C_maj ^ s) * X ^ (s - 1) * (L ^ (3 * B) * L ^ (-s * A₁)) := by
            rw [hXpow]; ring
        _ = (2 * Cp * C_maj ^ s) * X ^ (s - 1) * L ^ (-s * A₁ + 3 * B) := by rw [hLpow]
    rw [heq]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1.le hexp2) (by positivity)
  calc |∑ q ∈ Finset.Icc 1 ⌊P⌋₊,
          ((∑ r ∈ (Finset.range q).filter (·.Coprime q),
              ∫ β in (-P / X)..(P / X), ‖expSum ((z : ℝ) : ℂ) X ((r : ℝ) / (q : ℝ) + β)‖ ^ s) -
            ∑ _r ∈ (Finset.range q).filter (·.Coprime q),
              ∫ β in (-P / X)..(P / X), ‖majorArcModel (z : ℝ) J₁ X q β‖ ^ s)|
      ≤ ∑ q ∈ Finset.Icc 1 ⌊P⌋₊,
          |(∑ r ∈ (Finset.range q).filter (·.Coprime q),
              ∫ β in (-P / X)..(P / X), ‖expSum ((z : ℝ) : ℂ) X ((r : ℝ) / (q : ℝ) + β)‖ ^ s) -
            ∑ _r ∈ (Finset.range q).filter (·.Coprime q),
              ∫ β in (-P / X)..(P / X), ‖majorArcModel (z : ℝ) J₁ X q β‖ ^ s| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ q ∈ Finset.Icc 1 ⌊P⌋₊,
          ((q.totient : ℝ) * (q : ℝ) ^ ((-1 + ε) * (s - 1)) *
              (Cp * C_T ^ (s - 1) * E * (W * Y ^ (s - 2))) +
            (q.totient : ℝ) * ((Cp * E ^ s) * (2 * P / X))) := by
        refine Finset.sum_le_sum fun q hq ↦ ?_
        rw [← Finset.sum_sub_distrib]
        calc |∑ r ∈ (Finset.range q).filter (·.Coprime q),
                ((∫ β in (-P / X)..(P / X),
                    ‖expSum ((z : ℝ) : ℂ) X ((r : ℝ) / (q : ℝ) + β)‖ ^ s) -
                  ∫ β in (-P / X)..(P / X), ‖majorArcModel (z : ℝ) J₁ X q β‖ ^ s)|
            ≤ ∑ r ∈ (Finset.range q).filter (·.Coprime q),
                |(∫ β in (-P / X)..(P / X),
                    ‖expSum ((z : ℝ) : ℂ) X ((r : ℝ) / (q : ℝ) + β)‖ ^ s) -
                  ∫ β in (-P / X)..(P / X), ‖majorArcModel (z : ℝ) J₁ X q β‖ ^ s| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _r ∈ (Finset.range q).filter (·.Coprime q),
                ((Cp * C_T ^ (s - 1) * E * (q : ℝ) ^ ((-1 + ε) * (s - 1))) * (W * Y ^ (s - 2)) +
                  (Cp * E ^ s) * (2 * P / X)) :=
              Finset.sum_le_sum fun r hr ↦ hpair_bd q hq r hr
          _ = (q.totient : ℝ) * (q : ℝ) ^ ((-1 + ε) * (s - 1)) *
                (Cp * C_T ^ (s - 1) * E * (W * Y ^ (s - 2))) +
              (q.totient : ℝ) * ((Cp * E ^ s) * (2 * P / X)) := by
              rw [Finset.sum_const, nsmul_eq_mul, card_coprime_filter_eq_totient]; ring
    _ = (∑ q ∈ Finset.Icc 1 ⌊P⌋₊, (q.totient : ℝ) * (q : ℝ) ^ ((-1 + ε) * (s - 1))) *
          (Cp * C_T ^ (s - 1) * E * (W * Y ^ (s - 2))) +
        (∑ q ∈ Finset.Icc 1 ⌊P⌋₊, (q.totient : ℝ)) * ((Cp * E ^ s) * (2 * P / X)) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
    _ ≤ P ^ 2 * (Cp * C_T ^ (s - 1) * E * (W * Y ^ (s - 2))) +
          P ^ 2 * ((Cp * E ^ s) * (2 * P / X)) :=
        add_le_add (mul_le_mul_of_nonneg_right hqsum1 (by positivity))
          (mul_le_mul_of_nonneg_right hqsum2 (by positivity))
    _ ≤ (Cp * C_T ^ (s - 1) * C_maj * W) * X ^ (s - 1) * L ^ (θ - 1) +
          (2 * Cp * C_maj ^ s) * X ^ (s - 1) * L ^ (θ - 1) :=
        add_le_add hterm1 hterm2
    _ = M * X ^ (s - 1) * L ^ (θ - 1) := by dsimp only [M]; ring

/-! ### Leading constant and Theorem `thm:scalar` -/

/-- Leading constant $\gamma_0 = (A_s / |\Gamma(z)|^s) \mathfrak{G}_s(z)$ in Theorem 1.7
(`thm:scalar`). -/
noncomputable def scalarMomentConst (s z : ℝ) : ℝ :=
  (kernelMomentConst s / |Real.Gamma z| ^ s) * singularSeries s z

/-- Definitional equality for `scalarMomentConst`. -/
theorem scalarMomentConst_def (s z : ℝ) :
    scalarMomentConst s z = (kernelMomentConst s / |Real.Gamma z| ^ s) * singularSeries s z := by
  rfl

/-- Positivity of the leading constant $\gamma_0 > 0$ for $0 < |z| < 1$ and $s > 2$. -/
theorem scalarMomentConst_pos {z s : ℝ} (hz0 : 0 < |z|) (hz1 : |z| < 1) (hs : 2 < s) :
    0 < scalarMomentConst s z := by
  rw [scalarMomentConst_def]
  have hA : 0 < kernelMomentConst s := kernelMomentConst_pos (by linarith)
  have hΓ_ne : Real.Gamma z ≠ 0 := Real.Gamma_ne_zero fun m hm ↦ by
    rcases m with _ | m
    · simp only [Nat.cast_zero, neg_zero] at hm; exact hz0.ne' (by simp [hm])
    · have := (abs_lt.mp hz1).1; push_cast at hm; linarith
  have hΓ : 0 < |Real.Gamma z| ^ s := Real.rpow_pos_of_pos (abs_pos.mpr hΓ_ne) s
  have hG : 0 < singularSeries s z := lt_of_lt_of_le zero_lt_one (one_le_singularSeries hz1.le hs)
  positivity

/-- Theorem 1.7 (`thm:scalar`): for rational $z$ with $0 < |z| < 1$ and real $s > 2$,
the singular series $\sum_{q \ge 1} \varphi(q) |g_z(q)|^s$ converges absolutely, the leading
constant $\gamma_0 = (A_s / |\Gamma(z)|^s) \sum_{q \ge 1} \varphi(q) |g_z(q)|^s$ is positive,
and as $X \to \infty$,
$$\int_0^1 |S_z(X, \alpha)|^s\,d\alpha = \gamma_0 X^{s - 1} (\log X)^{s (z - 1)}
  \bigl(1 + O_{s, z}(1 / \log X)\bigr).$$ -/
theorem thm_scalar {z : ℚ} (hz0 : 0 < |z|) (hz1 : |z| < 1) {s : ℝ} (hs : 2 < s) :
    Summable (fun q : {q : ℕ // 1 ≤ q} ↦ (q.1.totient : ℝ) * |localFactor (z : ℝ) q.1| ^ s) ∧
    0 < scalarMomentConst s (z : ℝ) ∧
    ∃ X₀ M : ℝ, 4 ≤ X₀ ∧ 0 < M ∧ ∀ X : ℝ, X₀ ≤ X →
      |(∫ α in (0 : ℝ)..1, ‖expSum ((z : ℝ) : ℂ) X α‖ ^ s) -
        scalarMomentConst s (z : ℝ) * X ^ (s - 1) * (Real.log X) ^ (s * ((z : ℝ) - 1))| ≤
      M * scalarMomentConst s (z : ℝ) * X ^ (s - 1) * (Real.log X) ^ (s * ((z : ℝ) - 1) - 1) := by
  have hz0_r : 0 < |(z : ℝ)| := by exact_mod_cast hz0
  have hz1_r : |(z : ℝ)| < 1 := by exact_mod_cast hz1
  have hγ_pos : 0 < scalarMomentConst s (z : ℝ) := scalarMomentConst_pos hz0_r hz1_r hs
  refine ⟨singularSeries_summable hz1_r.le hs, hγ_pos, ?_⟩
  set B := momentParamB z s
  set J₁ := momentParamJ z s
  set θ : ℝ := s * ((z : ℝ) - 1)
  set γ₀ : ℝ := scalarMomentConst s (z : ℝ)
  have hB_ge : 2 / (s - 2) ≤ B := momentParamB_ge_two_div hz1 hs
  have hBpos : 0 < B := momentParamB_pos hz1 hs
  have hJ₁ : 1 ≤ J₁ := one_le_momentParamJ hz1 hs
  let ε : ℝ := (s - 2) / (4 * s)
  have hε0 : 0 < ε := by positivity
  have hε1 : ε < (s - 2) / (2 * s) := by
    dsimp only [ε]
    exact div_lt_div_of_pos_left (by linarith) (by positivity) (by linarith)
  have hA_pos : 0 < kernelMomentConst s := kernelMomentConst_pos (by linarith)
  obtain ⟨X₁, hX₁4, hX₁⟩ := exists_majorArcs_threshold hBpos
  obtain ⟨X_min, M_min, _, hM_min, hmin⟩ := prop_minor_arcs hz0 hz1 hs hBpos
  obtain ⟨X_rep, M_rep, _, hM_rep, hrep⟩ := lem_model_replacement hz0 hz1 hs
  obtain ⟨X_mod, M_mod, _, hM_mod, hmod⟩ :=
    lem_model_integral hz1_r hs hB_ge hε0 J₁ hJ₁
  obtain ⟨C_sing, hC_sing, hsing⟩ :=
    exists_singularSeries_trunc_approx hz0_r hz1_r hs hε0 hε1
  obtain ⟨C_tot, hC_tot, htot⟩ := exists_sum_totient_mul_rpow_le hs
  let X₀ : ℝ := max (max X₁ X_min) (max X_rep X_mod)
  have hX₀4 : 4 ≤ X₀ :=
    hX₁4.trans ((le_max_left X₁ X_min).trans (le_max_left _ _))
  let M_add : ℝ := M_min + M_rep + M_mod * C_tot + kernelMomentConst s * C_sing
  have hM_add_pos : 0 < M_add := by
    have h1 : 0 < M_mod * C_tot := mul_pos hM_mod hC_tot
    have h2 : 0 < kernelMomentConst s * C_sing := mul_pos hA_pos hC_sing
    dsimp only [M_add]; linarith
  let M : ℝ := M_add / γ₀
  have hM_pos : 0 < M := div_pos hM_add_pos hγ_pos
  have hMγ : M * γ₀ = M_add := div_mul_cancel₀ M_add hγ_pos.ne'
  refine ⟨X₀, M, hX₀4, hM_pos, fun X hX ↦ ?_⟩
  have hX_ge1 : X₁ ≤ X := ((le_max_left X₁ X_min).trans (le_max_left _ _)).trans hX
  have hX_min_le : X_min ≤ X := ((le_max_right X₁ X_min).trans (le_max_left _ _)).trans hX
  have hX_rep_le : X_rep ≤ X := ((le_max_left X_rep X_mod).trans (le_max_right _ _)).trans hX
  have hX_mod_le : X_mod ≤ X := ((le_max_right X_rep X_mod).trans (le_max_right _ _)).trans hX
  have hX4 : 4 ≤ X := hX₀4.trans hX
  have hXpos : 0 < X := by linarith
  set L := Real.log X
  set P := L ^ B
  have hLpos : 0 < L := Real.log_pos (by linarith)
  obtain ⟨hP1, hXP⟩ := hX₁ X hX_ge1
  have hPpos : 0 < P := by linarith
  have hLdiv : L ^ θ / L = L ^ (θ - 1) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one L, ← Real.rpow_add hLpos]; ring_nf
  have hsplit := integral_expSum_rpow_eq_major_add_minor (z := (z : ℝ)) (s := s)
    (by linarith) hP1 hXP
  have hminor_bd : |∫ α in minorArcs X P, ‖expSum ((z : ℝ) : ℂ) X α‖ ^ s| ≤
      M_min * X ^ (s - 1) * L ^ (θ - 1) := by
    have hnn : 0 ≤ ∫ α in minorArcs X P, ‖expSum ((z : ℝ) : ℂ) X α‖ ^ s :=
      setIntegral_nonneg (by
        rw [minorArcs_def, majorArcs_def]
        exact measurableSet_Ico.diff (Finset.measurableSet_biUnion _ fun _ _ ↦
          Finset.measurableSet_biUnion _ fun _ _ ↦ by rw [majorArc_def]; exact measurableSet_Icc))
        fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) s
    rw [abs_of_nonneg hnn]
    have hminX := hmin X hX_min_le
    rw [show (s - 2) * (mainLogExp z.num.natAbs z.den - B / 2) = θ - 1 from
      momentParamB_minor_exp z hs] at hminX
    exact hminX
  have hrep_bd := hrep X hX_rep_le
  have hcoeff0 : ∀ q : ℕ, 1 ≤ q →
      ‖majorArcCoeff (z : ℝ) q 0‖ = |localFactor (z : ℝ) q / Real.Gamma (z : ℝ)| := fun q hq ↦ by
    rw [majorArcCoeff_zero hz1_r.le hq, Complex.Gamma_ofReal, ← Complex.ofReal_div,
      Complex.norm_real, Real.norm_eq_abs]
  have hsing_tail := hsing B hB_ge X (by linarith)
  have hsing_sum := htot ε hε0 hε1 P
  let S_mod : ℝ := ∑ q ∈ Finset.Icc 1 ⌊P⌋₊, (q.totient : ℝ) *
    ∫ β in (-P / X)..(P / X), ‖majorArcModel (z : ℝ) J₁ X q β‖ ^ s
  let S_trunc : ℝ := ∑ q ∈ Finset.Icc 1 ⌊P⌋₊,
    (q.totient : ℝ) * |localFactor (z : ℝ) q / Real.Gamma (z : ℝ)| ^ s
  have hmod_bd : |S_mod - X ^ (s - 1) * L ^ θ * kernelMomentConst s * S_trunc| ≤
      M_mod * C_tot * X ^ (s - 1) * L ^ (θ - 1) := by
    have hrewrite : S_mod - X ^ (s - 1) * L ^ θ * kernelMomentConst s * S_trunc =
        ∑ q ∈ Finset.Icc 1 ⌊P⌋₊, (q.totient : ℝ) *
          ((∫ β in (-P / X)..(P / X), ‖majorArcModel (z : ℝ) J₁ X q β‖ ^ s) -
            X ^ (s - 1) * L ^ θ * (‖majorArcCoeff (z : ℝ) q 0‖ ^ s * kernelMomentConst s)) := by
      dsimp only [S_mod, S_trunc]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      rw [hcoeff0 q (Finset.mem_Icc.mp hq).1]; ring
    rw [hrewrite]
    calc |∑ q ∈ Finset.Icc 1 ⌊P⌋₊, (q.totient : ℝ) *
            ((∫ β in (-P / X)..(P / X), ‖majorArcModel (z : ℝ) J₁ X q β‖ ^ s) -
              X ^ (s - 1) * L ^ θ * (‖majorArcCoeff (z : ℝ) q 0‖ ^ s * kernelMomentConst s))|
        ≤ ∑ q ∈ Finset.Icc 1 ⌊P⌋₊, |(q.totient : ℝ) *
            ((∫ β in (-P / X)..(P / X), ‖majorArcModel (z : ℝ) J₁ X q β‖ ^ s) -
              X ^ (s - 1) * L ^ θ * (‖majorArcCoeff (z : ℝ) q 0‖ ^ s * kernelMomentConst s))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ q ∈ Finset.Icc 1 ⌊P⌋₊,
            (q.totient : ℝ) * (q : ℝ) ^ ((-1 + ε) * s) *
              (M_mod * X ^ (s - 1) * L ^ (θ - 1)) := by
          refine Finset.sum_le_sum fun q hq ↦ ?_
          have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
          have hqP : (q : ℝ) ≤ P :=
            (Nat.cast_le.mpr (Finset.mem_Icc.mp hq).2).trans (Nat.floor_le hPpos.le)
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          calc (q.totient : ℝ) *
                |(∫ β in (-P / X)..(P / X), ‖majorArcModel (z : ℝ) J₁ X q β‖ ^ s) -
                  X ^ (s - 1) * L ^ θ * (‖majorArcCoeff (z : ℝ) q 0‖ ^ s * kernelMomentConst s)|
              ≤ (q.totient : ℝ) *
                  (M_mod * X ^ (s - 1) * L ^ θ * ((q : ℝ) ^ ((-1 + ε) * s) / L)) :=
                mul_le_mul_of_nonneg_left (hmod X hX_mod_le q hq1 hqP) (Nat.cast_nonneg _)
            _ = (q.totient : ℝ) * (q : ℝ) ^ ((-1 + ε) * s) *
                  (M_mod * X ^ (s - 1) * (L ^ θ / L)) := by ring
            _ = (q.totient : ℝ) * (q : ℝ) ^ ((-1 + ε) * s) *
                  (M_mod * X ^ (s - 1) * L ^ (θ - 1)) := by rw [hLdiv]
      _ = (∑ q ∈ Finset.Icc 1 ⌊P⌋₊, (q.totient : ℝ) * (q : ℝ) ^ ((-1 + ε) * s)) *
            (M_mod * X ^ (s - 1) * L ^ (θ - 1)) := by rw [← Finset.sum_mul]
      _ ≤ C_tot * (M_mod * X ^ (s - 1) * L ^ (θ - 1)) :=
          mul_le_mul_of_nonneg_right hsing_sum (by positivity)
      _ = M_mod * C_tot * X ^ (s - 1) * L ^ (θ - 1) := by ring
  have hsing_bd : |X ^ (s - 1) * L ^ θ * kernelMomentConst s * S_trunc -
      γ₀ * X ^ (s - 1) * L ^ θ| ≤
      kernelMomentConst s * C_sing * X ^ (s - 1) * L ^ (θ - 1) := by
    have hγ_eq : γ₀ * X ^ (s - 1) * L ^ θ =
        X ^ (s - 1) * L ^ θ * kernelMomentConst s *
          (singularSeries s (z : ℝ) / |Real.Gamma (z : ℝ)| ^ s) := by
      dsimp only [γ₀]; rw [scalarMomentConst_def]; ring
    rw [hγ_eq, ← mul_sub, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ X ^ (s - 1) * L ^ θ * kernelMomentConst s)]
    calc X ^ (s - 1) * L ^ θ * kernelMomentConst s *
          |S_trunc - singularSeries s (z : ℝ) / |Real.Gamma (z : ℝ)| ^ s|
        ≤ X ^ (s - 1) * L ^ θ * kernelMomentConst s * (C_sing / L) :=
          mul_le_mul_of_nonneg_left hsing_tail (by positivity)
      _ = kernelMomentConst s * C_sing * X ^ (s - 1) * (L ^ θ / L) := by ring
      _ = kernelMomentConst s * C_sing * X ^ (s - 1) * L ^ (θ - 1) := by rw [hLdiv]
  have hdecomp : (∫ α in (0 : ℝ)..1, ‖expSum ((z : ℝ) : ℂ) X α‖ ^ s) -
      γ₀ * X ^ (s - 1) * L ^ θ =
      (∫ α in minorArcs X P, ‖expSum ((z : ℝ) : ℂ) X α‖ ^ s) +
      ((∫ α in majorArcs X P, ‖expSum ((z : ℝ) : ℂ) X α‖ ^ s) - S_mod) +
      (S_mod - X ^ (s - 1) * L ^ θ * kernelMomentConst s * S_trunc) +
      (X ^ (s - 1) * L ^ θ * kernelMomentConst s * S_trunc - γ₀ * X ^ (s - 1) * L ^ θ) := by
    rw [hsplit]; ring
  rw [hdecomp]
  have htri1 := abs_add_le
    ((∫ α in minorArcs X P, ‖expSum ((z : ℝ) : ℂ) X α‖ ^ s) +
      ((∫ α in majorArcs X P, ‖expSum ((z : ℝ) : ℂ) X α‖ ^ s) - S_mod) +
      (S_mod - X ^ (s - 1) * L ^ θ * kernelMomentConst s * S_trunc))
    (X ^ (s - 1) * L ^ θ * kernelMomentConst s * S_trunc - γ₀ * X ^ (s - 1) * L ^ θ)
  have htri2 := abs_add_le
    ((∫ α in minorArcs X P, ‖expSum ((z : ℝ) : ℂ) X α‖ ^ s) +
      ((∫ α in majorArcs X P, ‖expSum ((z : ℝ) : ℂ) X α‖ ^ s) - S_mod))
    (S_mod - X ^ (s - 1) * L ^ θ * kernelMomentConst s * S_trunc)
  have htri3 := abs_add_le
    (∫ α in minorArcs X P, ‖expSum ((z : ℝ) : ℂ) X α‖ ^ s)
    ((∫ α in majorArcs X P, ‖expSum ((z : ℝ) : ℂ) X α‖ ^ s) - S_mod)
  have hsum_all : M_min * X ^ (s - 1) * L ^ (θ - 1) + M_rep * X ^ (s - 1) * L ^ (θ - 1) +
      M_mod * C_tot * X ^ (s - 1) * L ^ (θ - 1) +
      kernelMomentConst s * C_sing * X ^ (s - 1) * L ^ (θ - 1) =
      M * γ₀ * X ^ (s - 1) * L ^ (θ - 1) := by
    rw [hMγ]; dsimp only [M_add]; ring
  linarith

end Papers.arxiv_2608_07198
