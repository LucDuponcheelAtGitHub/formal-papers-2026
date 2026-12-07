module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caleb A. Shaw, Dmitriy Y. Anistratov,
   "Hybrid Two-Level Transport Method with Solution Decomposition in Macro and Micro
   Components", arXiv:2607.01346v2, https://arxiv.org/abs/2607.01346. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2607_01346.Discretization

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# LOQD Stability and Derived Spatial Discretization Error Bounds

Derives the $\mathcal{O}(\Delta x_{\max})$ spatial discretization error bound and the
mesh-independent closure-perturbation energy stability estimate for the finite-volume LOQD
discretization of Shaw and Anistratov (`arXiv:2607.01346v2`, Sections 3 and 5):

1. `discreteLOQD_perturbed_energy_bound`: absorption-weighted energy estimate for residual
   half-cell moment equations.
2. `cell_moment_truncation_bound`: $\mathcal{O}(\Delta x_i^2)$ half-cell moment quadrature
   truncation error bound for Lipschitz particle current $J$ and $S' = -\Sigma_{t,i} J$.
3. `discreteLOQD_l2_error_le_maxCellWidth`: derived $\mathcal{O}(\Delta x_{\max})$ mesh-weighted
   $L^2$ discretization error bound from continuous cellwise transport and LOQD equations.
4. `discreteLOQD_closure_perturbation_bound` and `discreteLOQD_closure_perturbation_l2_le`:
   mesh-independent $L^2$ energy stability of the discrete LOQD operator with respect to
   Eddington and boundary closure perturbations.
-/

public section

namespace Papers.arxiv_2607_01346

open MeasureTheory Set

private lemma sum_Iio_fin_succ_sub_castSucc_stab {N : ℕ} {M : Type*} [AddCommGroup M]
    (f : Fin (N + 1) → M) (k : Fin (N + 1)) :
    (∑ α : Fin N with α.val < k.val, (f α.succ - f α.castSucc)) = f k - f 0 := by
  induction k using Fin.induction with
  | zero => simp
  | succ j ih =>
    have hfilt : Finset.univ.filter (fun α : Fin N ↦ α.val < j.succ.val) =
        insert j (Finset.univ.filter (fun α : Fin N ↦ α.val < j.castSucc.val)) := by
      ext α
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]
      omega
    have hnot : j ∉ Finset.univ.filter (fun α : Fin N ↦ α.val < j.castSucc.val) := by simp
    rw [hfilt, Finset.sum_insert hnot, ih]
    abel

private lemma sum_fin_succ_sub_castSucc_stab {N : ℕ} {M : Type*} [AddCommGroup M]
    (f : Fin (N + 1) → M) :
    (∑ α : Fin N, (f α.succ - f α.castSucc)) = f (Fin.last N) - f 0 := by
  have h := sum_Iio_fin_succ_sub_castSucc_stab f (Fin.last N)
  rwa [show Finset.univ.filter (fun α : Fin N ↦ α.val < (Fin.last N).val) = Finset.univ by
    ext α; simp] at h

private lemma integral_eq_sub_of_hasDerivWithinAt_Icc_stab {f f' : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : ∀ t ∈ Icc a b, HasDerivWithinAt f (f' t) (Icc a b) t)
    (hf' : ContinuousOn f' (Icc a b)) :
    ∫ t in a..b, f' t = f b - f a := by
  have hcont : ContinuousOn f (Icc a b) := fun t ht ↦ (hf t ht).continuousWithinAt
  have hderiv : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t := fun t ht ↦
    (hf t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont hderiv
    (hf'.intervalIntegrable_of_Icc hab)

/-- Perturbed discrete LOQD energy inequality: when cell balance and boundary laws are exact
and the half-cell moment equations carry residuals `τL, τR`, the absorption-weighted energy of
`δΦBar` is controlled by `((τL i)^2 + (τR i)^2) / (2 * σt i * cellWidth x i)`. -/
theorem discreteLOQD_perturbed_energy_bound {I : ℕ} {x : Fin (I + 1) → ℝ}
    {σt σs EBar : Fin I → ℝ} {E : Fin (I + 1) → ℝ} {C_L C_R : ℝ}
    {δΦ δJ : Fin (I + 1) → ℝ} {δΦBar τL τR : Fin I → ℝ}
    (hdx : ∀ i : Fin I, 0 < cellWidth x i) (hσt : ∀ i : Fin I, 0 < σt i)
    (hE : ∀ j : Fin (I + 1), 0 < E j) (hCL : C_L < 0) (hCR : 0 < C_R)
    (hbal : ∀ i : Fin I,
      δJ i.succ - δJ i.castSucc + (σt i - σs i) * cellWidth x i * δΦBar i = 0)
    (hL : ∀ i : Fin I,
      EBar i * δΦBar i - E i.castSucc * δΦ i.castSucc +
        (1 / 2 : ℝ) * σt i * cellWidth x i * δJ i.castSucc = τL i)
    (hR : ∀ i : Fin I,
      E i.succ * δΦ i.succ - EBar i * δΦBar i +
        (1 / 2 : ℝ) * σt i * cellWidth x i * δJ i.succ = τR i)
    (hBL : δJ 0 = C_L * δΦ 0) (hBR : δJ (Fin.last I) = C_R * δΦ (Fin.last I)) :
    ∑ i : Fin I, (σt i - σs i) * cellWidth x i * EBar i * (δΦBar i) ^ 2 ≤
      ∑ i : Fin I, ((τL i) ^ 2 + (τR i) ^ 2) / (2 * σt i * cellWidth x i) := by
  have hcell : ∀ i : Fin I,
      (E i.succ * δΦ i.succ * δJ i.succ - E i.castSucc * δΦ i.castSucc * δJ i.castSucc) +
        (σt i - σs i) * cellWidth x i * EBar i * (δΦBar i) ^ 2 ≤
        ((τL i) ^ 2 + (τR i) ^ 2) / (2 * σt i * cellWidth x i) := fun i ↦ by
    have hb := hbal i
    have hl := hL i
    have hr := hR i
    have hσt_ne : σt i ≠ 0 := (hσt i).ne'
    have hdx_ne : cellWidth x i ≠ 0 := (hdx i).ne'
    have hc_pos : 0 < 2 * (σt i * cellWidth x i) :=
      mul_pos two_pos (mul_pos (hσt i) (hdx i))
    have hsqL :
        δJ i.castSucc * τL i ≤
          (1 / 2 : ℝ) * σt i * cellWidth x i * (δJ i.castSucc) ^ 2 +
            (τL i) ^ 2 / (2 * σt i * cellWidth x i) := by
      have hnonneg : 0 ≤ (σt i * cellWidth x i * δJ i.castSucc - τL i) ^ 2 /
          (2 * (σt i * cellWidth x i)) :=
        div_nonneg (sq_nonneg _) hc_pos.le
      have hring :
          (1 / 2 : ℝ) * σt i * cellWidth x i * (δJ i.castSucc) ^ 2 +
            (τL i) ^ 2 / (2 * σt i * cellWidth x i) - δJ i.castSucc * τL i =
          (σt i * cellWidth x i * δJ i.castSucc - τL i) ^ 2 /
            (2 * (σt i * cellWidth x i)) := by
        field_simp [hσt_ne, hdx_ne]; ring
      linarith
    have hsqR :
        δJ i.succ * τR i ≤
          (1 / 2 : ℝ) * σt i * cellWidth x i * (δJ i.succ) ^ 2 +
            (τR i) ^ 2 / (2 * σt i * cellWidth x i) := by
      have hnonneg : 0 ≤ (σt i * cellWidth x i * δJ i.succ - τR i) ^ 2 /
          (2 * (σt i * cellWidth x i)) :=
        div_nonneg (sq_nonneg _) hc_pos.le
      have hring :
          (1 / 2 : ℝ) * σt i * cellWidth x i * (δJ i.succ) ^ 2 +
            (τR i) ^ 2 / (2 * σt i * cellWidth x i) - δJ i.succ * τR i =
          (σt i * cellWidth x i * δJ i.succ - τR i) ^ 2 /
            (2 * (σt i * cellWidth x i)) := by
        field_simp [hσt_ne, hdx_ne]; ring
      linarith
    have hid :
        (E i.succ * δΦ i.succ * δJ i.succ - E i.castSucc * δΦ i.castSucc * δJ i.castSucc) +
          ((1 / 2 : ℝ) * σt i * cellWidth x i * ((δJ i.castSucc) ^ 2 + (δJ i.succ) ^ 2) +
            (σt i - σs i) * cellWidth x i * EBar i * (δΦBar i) ^ 2) =
          δJ i.castSucc * τL i + δJ i.succ * τR i := by
      linear_combination (EBar i * δΦBar i) * hb + δJ i.castSucc * hl + δJ i.succ * hr
    have hsum_div :
        ((τL i) ^ 2 + (τR i) ^ 2) / (2 * σt i * cellWidth x i) =
          (τL i) ^ 2 / (2 * σt i * cellWidth x i) +
            (τR i) ^ 2 / (2 * σt i * cellWidth x i) := by ring
    linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hcell i
  rw [Finset.sum_add_distrib, sum_fin_succ_sub_castSucc_stab (fun j ↦ E j * δΦ j * δJ j),
    hBL, hBR] at hsum
  have h0 : 0 ≤ -(E 0 * δΦ 0 * (C_L * δΦ 0)) := by
    have : -(E 0 * δΦ 0 * (C_L * δΦ 0)) = E 0 * (-C_L) * (δΦ 0) ^ 2 := by ring
    rw [this]
    exact mul_nonneg (mul_nonneg (hE 0).le (neg_pos.mpr hCL).le) (sq_nonneg _)
  have hI : 0 ≤ E (Fin.last I) * δΦ (Fin.last I) * (C_R * δΦ (Fin.last I)) := by
    have : E (Fin.last I) * δΦ (Fin.last I) * (C_R * δΦ (Fin.last I)) =
        E (Fin.last I) * C_R * (δΦ (Fin.last I)) ^ 2 := by ring
    rw [this]
    exact mul_nonneg (mul_nonneg (hE (Fin.last I)).le hCR.le) (sq_nonneg _)
  linarith

/-- Half-cell moment quadrature truncation bound: if `S' = -σt i * J` and `J` is `L_J`-Lipschitz
on `[x i.castSucc, x i.succ]`, both half-cell moment residuals are bounded by
`(1 / 6) * σt i * L_J * (cellWidth x i) ^ 2`. -/
theorem cell_moment_truncation_bound {I : ℕ} {x : Fin (I + 1) → ℝ} {σt : Fin I → ℝ}
    {S J : ℝ → ℝ} (i : Fin I) (hlt : x i.castSucc < x i.succ) (hσt : 0 ≤ σt i)
    {L_J : ℝ}
    (hScont : ContinuousOn S (Icc (x i.castSucc) (x i.succ)))
    (hJcont : ContinuousOn J (Icc (x i.castSucc) (x i.succ)))
    (hSderiv : ∀ t ∈ Icc (x i.castSucc) (x i.succ),
      HasDerivWithinAt S (-σt i * J t) (Icc (x i.castSucc) (x i.succ)) t)
    (hJlip : ∀ t₁ ∈ Icc (x i.castSucc) (x i.succ),
      ∀ t₂ ∈ Icc (x i.castSucc) (x i.succ), |J t₁ - J t₂| ≤ L_J * |t₁ - t₂|) :
    |cellAverage S x i - S (x i.castSucc) +
        (1 / 2 : ℝ) * σt i * cellWidth x i * J (x i.castSucc)| ≤
      (1 / 6 : ℝ) * σt i * L_J * (cellWidth x i) ^ 2 ∧
    |S (x i.succ) - cellAverage S x i +
        (1 / 2 : ℝ) * σt i * cellWidth x i * J (x i.succ)| ≤
      (1 / 6 : ℝ) * σt i * L_J * (cellWidth x i) ^ 2 := by
  set a := x i.castSucc
  set b := x i.succ
  have hdx_pos : 0 < cellWidth x i := sub_pos.mpr hlt
  have hdx_ne : cellWidth x i ≠ 0 := hdx_pos.ne'
  have hSi_int : IntervalIntegrable S volume a b := hScont.intervalIntegrable_of_Icc hlt.le
  have hlinL_int : IntervalIntegrable (fun t ↦ S a - σt i * J a * (t - a)) volume a b :=
    ((continuous_const.sub
      (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn).intervalIntegrable
  have hlinR_int : IntervalIntegrable (fun t ↦ S b + σt i * J b * (b - t)) volume a b :=
    ((continuous_const.add
      (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn).intervalIntegrable
  have hptL : ∀ t ∈ Icc a b,
      |S t - (S a - σt i * J a * (t - a))| ≤ (1 / 2 : ℝ) * σt i * L_J * (t - a) ^ 2 := by
    intro t ht
    have hftc : ∫ s in a..t, (-σt i * J s) = S t - S a :=
      integral_eq_sub_of_hasDerivWithinAt_Icc_stab ht.1
        (fun s hs ↦ (hSderiv s ⟨hs.1, hs.2.trans ht.2⟩).mono (Icc_subset_Icc_right ht.2))
        (continuousOn_const.mul (hJcont.mono (Icc_subset_Icc_right ht.2)))
    have hconst : ∫ s in a..t, (-σt i * J a) = -(σt i * J a * (t - a)) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    have heq : S t - (S a - σt i * J a * (t - a)) = ∫ s in a..t, σt i * (J a - J s) := by
      have hsub := intervalIntegral.integral_sub
        (((continuousOn_const (c := -σt i)).mul
          (hJcont.mono (Icc_subset_Icc_right ht.2))).intervalIntegrable_of_Icc ht.1)
        (intervalIntegrable_const : IntervalIntegrable (fun _ ↦ -σt i * J a) volume a t)
      have hfn : (fun s ↦ -σt i * J s - -σt i * J a) = fun s ↦ σt i * (J a - J s) := by
        ext s; ring
      simp only [Pi.mul_apply] at hsub
      rw [hfn] at hsub
      linarith [hsub, hftc, hconst]
    have hle_int :
        |∫ s in a..t, σt i * (J a - J s)| ≤ ∫ s in a..t, σt i * L_J * (s - a) := by
      refine (intervalIntegral.abs_integral_le_integral_abs ht.1).trans ?_
      refine intervalIntegral.integral_mono_on ht.1
        (((continuousOn_const.mul (continuousOn_const.sub
          (hJcont.mono (Icc_subset_Icc_right ht.2)))).abs).intervalIntegrable_of_Icc ht.1)
        (((continuous_const.mul
          (continuous_id.sub continuous_const)).continuousOn).intervalIntegrable)
        fun s hs ↦ ?_
      rw [abs_mul, abs_of_nonneg hσt]
      have hlip := hJlip a (left_mem_Icc.mpr hlt.le) s ⟨hs.1, hs.2.trans ht.2⟩
      rw [abs_sub_comm a s, abs_of_nonneg (sub_nonneg.mpr hs.1)] at hlip
      simpa [mul_assoc] using mul_le_mul_of_nonneg_left hlip hσt
    have hquad : ∫ s in a..t, σt i * L_J * (s - a) = (1 / 2 : ℝ) * σt i * L_J * (t - a) ^ 2 := by
      have h1 : ∀ s ∈ Icc a t,
          HasDerivWithinAt (fun u ↦ (1 / 2 : ℝ) * σt i * L_J * (u - a) ^ 2)
            (σt i * L_J * (s - a)) (Icc a t) s := fun s _ ↦ by
        have hd : HasDerivAt (fun u ↦ (1 / 2 : ℝ) * σt i * L_J * (u - a) ^ 2)
            ((1 / 2 : ℝ) * σt i * L_J * (2 * (s - a))) s := by
          simpa using (((hasDerivAt_id s).sub_const a).pow 2).const_mul
            ((1 / 2 : ℝ) * σt i * L_J)
        convert hd.hasDerivWithinAt using 1; ring
      rw [integral_eq_sub_of_hasDerivWithinAt_Icc_stab ht.1 h1
        ((continuous_const.mul (continuous_id.sub continuous_const)).continuousOn)]
      ring
    rw [heq]; exact hle_int.trans_eq hquad
  have hptR : ∀ t ∈ Icc a b,
      |(S b + σt i * J b * (b - t)) - S t| ≤ (1 / 2 : ℝ) * σt i * L_J * (b - t) ^ 2 := by
    intro t ht
    have hftc : ∫ s in t..b, (-σt i * J s) = S b - S t :=
      integral_eq_sub_of_hasDerivWithinAt_Icc_stab ht.2
        (fun s hs ↦ (hSderiv s ⟨ht.1.trans hs.1, hs.2⟩).mono (Icc_subset_Icc_left ht.1))
        (continuousOn_const.mul (hJcont.mono (Icc_subset_Icc_left ht.1)))
    have hconst : ∫ s in t..b, (-σt i * J b) = -(σt i * J b * (b - t)) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    have heq : (S b + σt i * J b * (b - t)) - S t = ∫ s in t..b, σt i * (J b - J s) := by
      have hsub := intervalIntegral.integral_sub
        (((continuousOn_const (c := -σt i)).mul
          (hJcont.mono (Icc_subset_Icc_left ht.1))).intervalIntegrable_of_Icc ht.2)
        (intervalIntegrable_const : IntervalIntegrable (fun _ ↦ -σt i * J b) volume t b)
      have hfn : (fun s ↦ -σt i * J s - -σt i * J b) = fun s ↦ σt i * (J b - J s) := by
        ext s; ring
      simp only [Pi.mul_apply] at hsub
      rw [hfn] at hsub
      linarith [hsub, hftc, hconst]
    have hle_int :
        |∫ s in t..b, σt i * (J b - J s)| ≤ ∫ s in t..b, σt i * L_J * (b - s) := by
      refine (intervalIntegral.abs_integral_le_integral_abs ht.2).trans ?_
      refine intervalIntegral.integral_mono_on ht.2
        (((continuousOn_const.mul (continuousOn_const.sub
          (hJcont.mono (Icc_subset_Icc_left ht.1)))).abs).intervalIntegrable_of_Icc ht.2)
        (((continuous_const.mul
          (continuous_const.sub continuous_id)).continuousOn).intervalIntegrable)
        fun s hs ↦ ?_
      rw [abs_mul, abs_of_nonneg hσt]
      have hlip := hJlip b (right_mem_Icc.mpr hlt.le) s ⟨ht.1.trans hs.1, hs.2⟩
      rw [abs_of_nonneg (sub_nonneg.mpr hs.2)] at hlip
      simpa [mul_assoc] using mul_le_mul_of_nonneg_left hlip hσt
    have hquad : ∫ s in t..b, σt i * L_J * (b - s) = (1 / 2 : ℝ) * σt i * L_J * (b - t) ^ 2 := by
      have h1 : ∀ s ∈ Icc t b,
          HasDerivWithinAt (fun u ↦ -((1 / 2 : ℝ) * σt i * L_J) * (b - u) ^ 2)
            (σt i * L_J * (b - s)) (Icc t b) s := fun s _ ↦ by
        have hd : HasDerivAt (fun u ↦ -((1 / 2 : ℝ) * σt i * L_J) * (b - u) ^ 2)
            (-((1 / 2 : ℝ) * σt i * L_J) * (2 * (b - s) * (-1))) s := by
          simpa using (((hasDerivAt_id s).const_sub b).pow 2).const_mul
            (-((1 / 2 : ℝ) * σt i * L_J))
        convert hd.hasDerivWithinAt using 1; ring
      rw [integral_eq_sub_of_hasDerivWithinAt_Icc_stab ht.2 h1
        ((continuous_const.mul (continuous_const.sub continuous_id)).continuousOn)]
      ring
    rw [heq]; exact hle_int.trans_eq hquad
  have hcubL :
      ∫ t in a..b, (1 / 2 : ℝ) * σt i * L_J * (t - a) ^ 2 =
        (1 / 6 : ℝ) * σt i * L_J * (cellWidth x i) ^ 3 := by
    have h1 : ∀ t ∈ Icc a b,
        HasDerivWithinAt (fun u ↦ (1 / 6 : ℝ) * σt i * L_J * (u - a) ^ 3)
          ((1 / 2 : ℝ) * σt i * L_J * (t - a) ^ 2) (Icc a b) t := fun t _ ↦ by
      have hd : HasDerivAt (fun u ↦ (1 / 6 : ℝ) * σt i * L_J * (u - a) ^ 3)
          ((1 / 6 : ℝ) * σt i * L_J * (3 * (t - a) ^ 2)) t := by
        simpa using (((hasDerivAt_id t).sub_const a).pow 3).const_mul
          ((1 / 6 : ℝ) * σt i * L_J)
      convert hd.hasDerivWithinAt using 1; ring
    rw [integral_eq_sub_of_hasDerivWithinAt_Icc_stab hlt.le h1
      ((continuous_const.mul ((continuous_id.sub continuous_const).pow 2)).continuousOn),
      cellWidth_def]
    ring
  have hcubR :
      ∫ t in a..b, (1 / 2 : ℝ) * σt i * L_J * (b - t) ^ 2 =
        (1 / 6 : ℝ) * σt i * L_J * (cellWidth x i) ^ 3 := by
    have h1 : ∀ t ∈ Icc a b,
        HasDerivWithinAt (fun u ↦ -((1 / 6 : ℝ) * σt i * L_J) * (b - u) ^ 3)
          ((1 / 2 : ℝ) * σt i * L_J * (b - t) ^ 2) (Icc a b) t := fun t _ ↦ by
      have hd : HasDerivAt (fun u ↦ -((1 / 6 : ℝ) * σt i * L_J) * (b - u) ^ 3)
          (-((1 / 6 : ℝ) * σt i * L_J) * (3 * (b - t) ^ 2 * (-1))) t := by
        simpa using (((hasDerivAt_id t).const_sub b).pow 3).const_mul
          (-((1 / 6 : ℝ) * σt i * L_J))
      convert hd.hasDerivWithinAt using 1; ring
    rw [integral_eq_sub_of_hasDerivWithinAt_Icc_stab hlt.le h1
      ((continuous_const.mul ((continuous_const.sub continuous_id).pow 2)).continuousOn),
      cellWidth_def]
    ring
  have hidL :
      cellAverage S x i - S a + (1 / 2 : ℝ) * σt i * cellWidth x i * J a =
        (cellWidth x i)⁻¹ * ∫ t in a..b, (S t - (S a - σt i * J a * (t - a))) := by
    rw [intervalIntegral.integral_sub hSi_int hlinL_int, cellAverage_def]
    have hlin : ∫ t in a..b, (S a - σt i * J a * (t - a)) =
        S a * cellWidth x i - (1 / 2 : ℝ) * σt i * J a * (cellWidth x i) ^ 2 := by
      have h1 : ∀ t ∈ Icc a b,
          HasDerivWithinAt (fun u ↦ S a * u + (-((1 / 2 : ℝ) * σt i * J a)) * (u - a) ^ 2)
            (S a - σt i * J a * (t - a)) (Icc a b) t := fun t _ ↦ by
        have hd := ((hasDerivAt_id t).const_mul (S a)).add
          ((((hasDerivAt_id t).sub_const a).pow 2).const_mul (-((1 / 2 : ℝ) * σt i * J a)))
        convert hd.hasDerivWithinAt using 1
        · ext u; simp
        · dsimp only [id_eq]; ring
      rw [integral_eq_sub_of_hasDerivWithinAt_Icc_stab hlt.le h1
        ((continuous_const.sub
          (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn),
        cellWidth_def]
      ring
    rw [hlin]; field_simp [hdx_ne]; ring
  have hidR :
      S b - cellAverage S x i + (1 / 2 : ℝ) * σt i * cellWidth x i * J b =
        (cellWidth x i)⁻¹ * ∫ t in a..b, ((S b + σt i * J b * (b - t)) - S t) := by
    rw [intervalIntegral.integral_sub hlinR_int hSi_int, cellAverage_def]
    have hlin : ∫ t in a..b, (S b + σt i * J b * (b - t)) =
        S b * cellWidth x i + (1 / 2 : ℝ) * σt i * J b * (cellWidth x i) ^ 2 := by
      have h1 : ∀ t ∈ Icc a b,
          HasDerivWithinAt (fun u ↦ S b * u + (-((1 / 2 : ℝ) * σt i * J b)) * (b - u) ^ 2)
            (S b + σt i * J b * (b - t)) (Icc a b) t := fun t _ ↦ by
        have hd := ((hasDerivAt_id t).const_mul (S b)).add
          ((((hasDerivAt_id t).const_sub b).pow 2).const_mul (-((1 / 2 : ℝ) * σt i * J b)))
        convert hd.hasDerivWithinAt using 1
        · ext u; simp
        · dsimp only [id_eq]; ring
      rw [integral_eq_sub_of_hasDerivWithinAt_Icc_stab hlt.le h1
        ((continuous_const.add
          (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn),
        cellWidth_def]
      ring
    rw [hlin]; field_simp [hdx_ne]; ring
  refine ⟨?_, ?_⟩
  · rw [hidL, abs_mul, abs_of_nonneg (inv_nonneg.mpr hdx_pos.le)]
    calc (cellWidth x i)⁻¹ * |∫ t in a..b, (S t - (S a - σt i * J a * (t - a)))|
        ≤ (cellWidth x i)⁻¹ * ∫ t in a..b, |S t - (S a - σt i * J a * (t - a))| :=
          mul_le_mul_of_nonneg_left (intervalIntegral.abs_integral_le_integral_abs hlt.le)
            (inv_nonneg.mpr hdx_pos.le)
      _ ≤ (cellWidth x i)⁻¹ * ∫ t in a..b, (1 / 2 : ℝ) * σt i * L_J * (t - a) ^ 2 := by
          refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on hlt.le ?_ ?_ hptL)
            (inv_nonneg.mpr hdx_pos.le)
          · exact (hSi_int.sub hlinL_int).abs
          · exact ((continuous_const.mul
              ((continuous_id.sub continuous_const).pow 2)).continuousOn).intervalIntegrable
      _ = (1 / 6 : ℝ) * σt i * L_J * (cellWidth x i) ^ 2 := by
          rw [hcubL]; field_simp [hdx_ne]
  · rw [hidR, abs_mul, abs_of_nonneg (inv_nonneg.mpr hdx_pos.le)]
    calc (cellWidth x i)⁻¹ * |∫ t in a..b, ((S b + σt i * J b * (b - t)) - S t)|
        ≤ (cellWidth x i)⁻¹ * ∫ t in a..b, |(S b + σt i * J b * (b - t)) - S t| :=
          mul_le_mul_of_nonneg_left (intervalIntegral.abs_integral_le_integral_abs hlt.le)
            (inv_nonneg.mpr hdx_pos.le)
      _ ≤ (cellWidth x i)⁻¹ * ∫ t in a..b, (1 / 2 : ℝ) * σt i * L_J * (b - t) ^ 2 := by
          refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on hlt.le ?_ ?_ hptR)
            (inv_nonneg.mpr hdx_pos.le)
          · exact (hlinR_int.sub hSi_int).abs
          · exact ((continuous_const.mul
              ((continuous_const.sub continuous_id).pow 2)).continuousOn).intervalIntegrable
      _ = (1 / 6 : ℝ) * σt i * L_J * (cellWidth x i) ^ 2 := by
          rw [hcubR]; field_simp [hdx_ne]

/-- **Derived $\mathcal{O}(\Delta x_{\max})$ Spatial Discretization Error Bound for Finite-Volume
LOQD**: combines continuous cellwise particle balance (`discrete_balance_of_continuous`), the
continuous first-moment PDE with $L_J$-Lipschitz current (`cell_moment_truncation_bound`), and the
perturbed discrete LOQD energy inequality (`discreteLOQD_perturbed_energy_bound`) to derive the
mesh-weighted $L^2$ discretization error bound without assuming it as a hypothesis. -/
theorem discreteLOQD_l2_error_le_maxCellWidth {I : ℕ} {X : ℝ} {x : Fin (I + 1) → ℝ}
    (hmesh : IsSlabMesh X x) {σt σs q EBar : Fin I → ℝ} {E : Fin (I + 1) → ℝ}
    {C_L C_R φInPos jInPos φInNeg jInNeg : ℝ} {φ J_cont J_cont' S_cont : ℝ → ℝ}
    {c_abs σt_max E_min L_J : ℝ}
    (hc_abs : 0 < c_abs) (habs : ∀ i : Fin I, c_abs ≤ σt i - σs i)
    (hσt : ∀ i : Fin I, 0 < σt i) (hσt_le : ∀ i : Fin I, σt i ≤ σt_max)
    (hE : ∀ j : Fin (I + 1), 0 < E j) (hE_min : 0 < E_min) (hEBar : ∀ i : Fin I, E_min ≤ EBar i)
    (hCL : C_L < 0) (hCR : 0 < C_R) (hL : 0 ≤ L_J)
    (hφ : ∀ i : Fin I, ContinuousOn φ (Icc (x i.castSucc) (x i.succ)))
    (hJderiv : ∀ i : Fin I, ∀ t ∈ Icc (x i.castSucc) (x i.succ),
      HasDerivWithinAt J_cont (J_cont' t) (Icc (x i.castSucc) (x i.succ)) t)
    (hJ' : ∀ i : Fin I, ContinuousOn J_cont' (Icc (x i.castSucc) (x i.succ)))
    (hbal_c : ∀ i : Fin I, ∀ t ∈ Icc (x i.castSucc) (x i.succ),
      J_cont' t + (σt i - σs i) * φ t = q i)
    (hScont : ∀ i : Fin I, ContinuousOn S_cont (Icc (x i.castSucc) (x i.succ)))
    (hJcont : ∀ i : Fin I, ContinuousOn J_cont (Icc (x i.castSucc) (x i.succ)))
    (hSderiv : ∀ i : Fin I, ∀ t ∈ Icc (x i.castSucc) (x i.succ),
      HasDerivWithinAt S_cont (-σt i * J_cont t) (Icc (x i.castSucc) (x i.succ)) t)
    (hJlip : ∀ i : Fin I, ∀ t₁ ∈ Icc (x i.castSucc) (x i.succ),
      ∀ t₂ ∈ Icc (x i.castSucc) (x i.succ), |J_cont t₁ - J_cont t₂| ≤ L_J * |t₁ - t₂|)
    (hE_ex : ∀ j : Fin (I + 1), E j * φ (x j) = S_cont (x j))
    (hEBar_ex : ∀ i : Fin I, EBar i * cellAverage φ x i = cellAverage S_cont x i)
    (hBCL_c : J_cont (x 0) = C_L * (φ (x 0) - φInPos) + jInPos)
    (hBCR_c : J_cont (x (Fin.last I)) = C_R * (φ (x (Fin.last I)) - φInNeg) + jInNeg)
    {Φ J_disc : Fin (I + 1) → ℝ} {ΦBar : Fin I → ℝ}
    (hsol : IsDiscreteLOQDSolution x σt σs q EBar E C_L C_R φInPos jInPos φInNeg jInNeg
      Φ J_disc ΦBar) :
    (∑ i : Fin I, (cellWidth x i / X) * |cellAverage φ x i - ΦBar i| ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
      (Real.sqrt (σt_max / (c_abs * E_min)) * L_J / 6) * maxCellWidth x hmesh.pos := by
  have hdx : ∀ i : Fin I, 0 < cellWidth x i := fun i ↦ cellWidth_pos hmesh.strictMono i
  have hX : 0 < X := hmesh.X_pos
  have hσt_max : 0 ≤ σt_max :=
    ((hσt ⟨0, hmesh.pos⟩).le).trans (hσt_le ⟨0, hmesh.pos⟩)
  set δΦ : Fin (I + 1) → ℝ := fun j ↦ Φ j - φ (x j)
  set δΦBar : Fin I → ℝ := fun i ↦ ΦBar i - cellAverage φ x i
  set δJ : Fin (I + 1) → ℝ := fun j ↦ J_disc j - J_cont (x j)
  set τL : Fin I → ℝ := fun i ↦
    -(cellAverage S_cont x i - S_cont (x i.castSucc) +
      (1 / 2 : ℝ) * σt i * cellWidth x i * J_cont (x i.castSucc))
  set τR : Fin I → ℝ := fun i ↦
    -(S_cont (x i.succ) - cellAverage S_cont x i +
      (1 / 2 : ℝ) * σt i * cellWidth x i * J_cont (x i.succ))
  have hbal_δ : ∀ i : Fin I,
      δJ i.succ - δJ i.castSucc + (σt i - σs i) * cellWidth x i * δΦBar i = 0 := fun i ↦ by
    have h1 := hsol.balance i
    have h2 := discrete_balance_of_continuous i
      (hmesh.strictMono (Fin.castSucc_lt_succ (i := i))).le (hJderiv i) (hJ' i) (hφ i) (hbal_c i)
    dsimp only [δJ, δΦBar]
    linarith
  have hL_δ : ∀ i : Fin I,
      EBar i * δΦBar i - E i.castSucc * δΦ i.castSucc +
        (1 / 2 : ℝ) * σt i * cellWidth x i * δJ i.castSucc = τL i := fun i ↦ by
    have h1 := hsol.left_moment i
    dsimp only [δΦBar, δΦ, δJ, τL]
    rw [show EBar i * (ΦBar i - cellAverage φ x i) -
        E i.castSucc * (Φ i.castSucc - φ (x i.castSucc)) +
        (1 / 2 : ℝ) * σt i * cellWidth x i * (J_disc i.castSucc - J_cont (x i.castSucc)) =
      (EBar i * ΦBar i - E i.castSucc * Φ i.castSucc +
        (1 / 2 : ℝ) * σt i * cellWidth x i * J_disc i.castSucc) -
      (EBar i * cellAverage φ x i - E i.castSucc * φ (x i.castSucc) +
        (1 / 2 : ℝ) * σt i * cellWidth x i * J_cont (x i.castSucc)) by ring]
    rw [h1, hEBar_ex i, hE_ex i.castSucc]; ring
  have hR_δ : ∀ i : Fin I,
      E i.succ * δΦ i.succ - EBar i * δΦBar i +
        (1 / 2 : ℝ) * σt i * cellWidth x i * δJ i.succ = τR i := fun i ↦ by
    have h1 := hsol.right_moment i
    dsimp only [δΦBar, δΦ, δJ, τR]
    rw [show E i.succ * (Φ i.succ - φ (x i.succ)) - EBar i * (ΦBar i - cellAverage φ x i) +
        (1 / 2 : ℝ) * σt i * cellWidth x i * (J_disc i.succ - J_cont (x i.succ)) =
      (E i.succ * Φ i.succ - EBar i * ΦBar i +
        (1 / 2 : ℝ) * σt i * cellWidth x i * J_disc i.succ) -
      (E i.succ * φ (x i.succ) - EBar i * cellAverage φ x i +
        (1 / 2 : ℝ) * σt i * cellWidth x i * J_cont (x i.succ)) by ring]
    rw [h1, hEBar_ex i, hE_ex i.succ]; ring
  have hBL_δ : δJ 0 = C_L * δΦ 0 := by
    have h1 := hsol.left_bc
    dsimp only [δJ, δΦ]; linarith
  have hBR_δ : δJ (Fin.last I) = C_R * δΦ (Fin.last I) := by
    have h1 := hsol.right_bc
    dsimp only [δJ, δΦ]; linarith
  have henergy :=
    discreteLOQD_perturbed_energy_bound hdx hσt hE hCL hCR hbal_δ hL_δ hR_δ hBL_δ hBR_δ
  have hτ_le : ∀ i : Fin I,
      ((τL i) ^ 2 + (τR i) ^ 2) / (2 * σt i * cellWidth x i) ≤
        ((L_J / 6) ^ 2 * σt_max * (maxCellWidth x hmesh.pos) ^ 2) * cellWidth x i := fun i ↦ by
    have htrunc := cell_moment_truncation_bound i (hmesh.strictMono (Fin.castSucc_lt_succ (i := i)))
      (hσt i).le (hScont i) (hJcont i) (hSderiv i) (hJlip i)
    have hLsq : (τL i) ^ 2 ≤ ((1 / 6 : ℝ) * σt i * L_J * (cellWidth x i) ^ 2) ^ 2 := by
      have hab : |τL i| ≤ (1 / 6 : ℝ) * σt i * L_J * (cellWidth x i) ^ 2 := by
        simpa only [τL, abs_neg] using htrunc.1
      simpa only [sq_abs] using sq_le_sq' (by linarith [abs_nonneg (τL i)]) hab
    have hRsq : (τR i) ^ 2 ≤ ((1 / 6 : ℝ) * σt i * L_J * (cellWidth x i) ^ 2) ^ 2 := by
      have hab : |τR i| ≤ (1 / 6 : ℝ) * σt i * L_J * (cellWidth x i) ^ 2 := by
        simpa only [τR, abs_neg] using htrunc.2
      simpa only [sq_abs] using sq_le_sq' (by linarith [abs_nonneg (τR i)]) hab
    have hdiv_pos : 0 < 2 * σt i * cellWidth x i := mul_pos (mul_pos two_pos (hσt i)) (hdx i)
    have h1 : ((τL i) ^ 2 + (τR i) ^ 2) / (2 * σt i * cellWidth x i) ≤
        (L_J / 6) ^ 2 * σt i * (cellWidth x i) ^ 2 * cellWidth x i := by
      rw [div_le_iff₀ hdiv_pos]
      have hsum_sq : (τL i) ^ 2 + (τR i) ^ 2 ≤
          2 * ((1 / 6 : ℝ) * σt i * L_J * (cellWidth x i) ^ 2) ^ 2 := by linarith [hLsq, hRsq]
      calc (τL i) ^ 2 + (τR i) ^ 2
          ≤ 2 * ((1 / 6 : ℝ) * σt i * L_J * (cellWidth x i) ^ 2) ^ 2 := hsum_sq
        _ = ((L_J / 6) ^ 2 * σt i * (cellWidth x i) ^ 2 * cellWidth x i) *
              (2 * σt i * cellWidth x i) := by ring
    refine h1.trans ?_
    have hcw_le : (cellWidth x i) ^ 2 ≤ (maxCellWidth x hmesh.pos) ^ 2 :=
      pow_le_pow_left₀ (hdx i).le (cellWidth_le_maxCellWidth x hmesh.pos i) 2
    have hprod1 : (L_J / 6) ^ 2 * σt i * (cellWidth x i) ^ 2 ≤
        (L_J / 6) ^ 2 * σt_max * (maxCellWidth x hmesh.pos) ^ 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hσt_le i) (sq_nonneg _)) hcw_le (sq_nonneg _)
        (mul_nonneg (sq_nonneg _) hσt_max)
    exact mul_le_mul_of_nonneg_right hprod1 (hdx i).le
  have hlower :
      c_abs * E_min * ∑ i : Fin I, cellWidth x i * (δΦBar i) ^ 2 ≤
        ∑ i : Fin I, (σt i - σs i) * cellWidth x i * EBar i * (δΦBar i) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hce : c_abs * E_min ≤ (σt i - σs i) * EBar i :=
      mul_le_mul (habs i) (hEBar i) hE_min.le (le_trans hc_abs.le (habs i))
    have hcw_sq : 0 ≤ cellWidth x i * (δΦBar i) ^ 2 := mul_nonneg (hdx i).le (sq_nonneg _)
    calc c_abs * E_min * (cellWidth x i * (δΦBar i) ^ 2)
        = (c_abs * E_min) * (cellWidth x i * (δΦBar i) ^ 2) := by ring
      _ ≤ ((σt i - σs i) * EBar i) * (cellWidth x i * (δΦBar i) ^ 2) :=
          mul_le_mul_of_nonneg_right hce hcw_sq
      _ = (σt i - σs i) * cellWidth x i * EBar i * (δΦBar i) ^ 2 := by ring
  have hupper :
      ∑ i : Fin I, ((τL i) ^ 2 + (τR i) ^ 2) / (2 * σt i * cellWidth x i) ≤
        ((L_J / 6) ^ 2 * σt_max * (maxCellWidth x hmesh.pos) ^ 2) * X := by
    calc ∑ i : Fin I, ((τL i) ^ 2 + (τR i) ^ 2) / (2 * σt i * cellWidth x i)
        ≤ ∑ i : Fin I, ((L_J / 6) ^ 2 * σt_max * (maxCellWidth x hmesh.pos) ^ 2) *
            cellWidth x i := Finset.sum_le_sum fun i _ ↦ hτ_le i
      _ = ((L_J / 6) ^ 2 * σt_max * (maxCellWidth x hmesh.pos) ^ 2) *
            ∑ i : Fin I, cellWidth x i := by rw [← Finset.mul_sum]
      _ = ((L_J / 6) ^ 2 * σt_max * (maxCellWidth x hmesh.pos) ^ 2) * X := by
          rw [sum_cellWidth_eq_X hmesh]
  have hsq_bound :
      ∑ i : Fin I, (cellWidth x i / X) * |cellAverage φ x i - ΦBar i| ^ (2 : ℝ) ≤
        (Real.sqrt (σt_max / (c_abs * E_min)) * L_J / 6 * maxCellWidth x hmesh.pos) ^ 2 := by
    have hdivX :
        ∑ i : Fin I, (cellWidth x i / X) * |cellAverage φ x i - ΦBar i| ^ (2 : ℝ) =
          X⁻¹ * ∑ i : Fin I, cellWidth x i * (δΦBar i) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.rpow_two, abs_sub_comm, sq_abs]
      dsimp only [δΦBar]; ring
    rw [hdivX]
    have hcE : 0 < c_abs * E_min := mul_pos hc_abs hE_min
    have hcomb := (hlower.trans henergy).trans hupper
    have hle1 : X⁻¹ * ∑ i : Fin I, cellWidth x i * (δΦBar i) ^ 2 ≤
        (σt_max / (c_abs * E_min)) * (L_J / 6) ^ 2 * (maxCellWidth x hmesh.pos) ^ 2 := by
      rw [inv_mul_le_iff₀ hX]
      calc ∑ i : Fin I, cellWidth x i * (δΦBar i) ^ 2
          ≤ (((L_J / 6) ^ 2 * σt_max * (maxCellWidth x hmesh.pos) ^ 2) * X) / (c_abs * E_min) :=
            (le_div_iff₀' hcE).mpr hcomb
        _ = X * ((σt_max / (c_abs * E_min)) * (L_J / 6) ^ 2 * (maxCellWidth x hmesh.pos) ^ 2) := by
            ring
    refine hle1.trans_eq ?_
    calc (σt_max / (c_abs * E_min)) * (L_J / 6) ^ 2 * (maxCellWidth x hmesh.pos) ^ 2
        = (Real.sqrt (σt_max / (c_abs * E_min))) ^ 2 * (L_J / 6) ^ 2 *
            (maxCellWidth x hmesh.pos) ^ 2 := by
          rw [Real.sq_sqrt (div_nonneg hσt_max hcE.le)]
      _ = (Real.sqrt (σt_max / (c_abs * E_min)) * L_J / 6 * maxCellWidth x hmesh.pos) ^ 2 := by
          ring
  have hnonneg_lhs :
      0 ≤ ∑ i : Fin I, (cellWidth x i / X) * |cellAverage φ x i - ΦBar i| ^ (2 : ℝ) :=
    Finset.sum_nonneg fun i _ ↦
      mul_nonneg (div_nonneg (hdx i).le hX.le) (Real.rpow_nonneg (abs_nonneg _) _)
  have hnonneg_rhs :
      0 ≤ Real.sqrt (σt_max / (c_abs * E_min)) * L_J / 6 * maxCellWidth x hmesh.pos :=
    mul_nonneg (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) hL) (by norm_num))
      (maxCellWidth_pos hmesh).le
  calc (∑ i : Fin I, (cellWidth x i / X) * |cellAverage φ x i - ΦBar i| ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
      ≤ ((Real.sqrt (σt_max / (c_abs * E_min)) * L_J / 6 *
          maxCellWidth x hmesh.pos) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
          refine Real.rpow_le_rpow hnonneg_lhs ?_ (by norm_num)
          simpa only [Real.rpow_two] using hsq_bound
    _ = (Real.sqrt (σt_max / (c_abs * E_min)) * L_J / 6) * maxCellWidth x hmesh.pos := by
          rw [← Real.rpow_mul hnonneg_rhs]; norm_num

/-- Mesh-independent closure-perturbation energy estimate for two discrete LOQD solutions with
closures `(EBar₁, E₁, C_L₁, C_R₁)` and `(EBar₂, E₂, C_L₂, C_R₂)`. Notice the cellwise bound has
`cellWidth x i` in the numerator and no `1 / cellWidth x i` singularity as the mesh refines. -/
theorem discreteLOQD_closure_perturbation_bound {I : ℕ} {x : Fin (I + 1) → ℝ}
    {σt σs q EBar₁ EBar₂ : Fin I → ℝ} {E₁ E₂ : Fin (I + 1) → ℝ}
    {C_L₁ C_R₁ C_L₂ C_R₂ φInPos jInPos φInNeg jInNeg : ℝ}
    {Φ₁ J₁ Φ₂ J₂ : Fin (I + 1) → ℝ} {ΦBar₁ ΦBar₂ : Fin I → ℝ}
    (hdx : ∀ i : Fin I, 0 < cellWidth x i) (hσt : ∀ i : Fin I, 0 < σt i)
    (hσs : ∀ i : Fin I, σs i ≤ σt i)
    (hE₁ : ∀ j : Fin (I + 1), 0 < E₁ j) (hEBar₁ : ∀ i : Fin I, 0 < EBar₁ i)
    (hCL₁ : C_L₁ < 0) (hCR₁ : 0 < C_R₁)
    (hsol₁ : IsDiscreteLOQDSolution x σt σs q EBar₁ E₁ C_L₁ C_R₁ φInPos jInPos φInNeg jInNeg
      Φ₁ J₁ ΦBar₁)
    (hsol₂ : IsDiscreteLOQDSolution x σt σs q EBar₂ E₂ C_L₂ C_R₂ φInPos jInPos φInNeg jInNeg
      Φ₂ J₂ ΦBar₂) :
    (1 / 2 : ℝ) * ∑ i : Fin I,
        (σt i - σs i) * cellWidth x i * EBar₁ i * (ΦBar₁ i - ΦBar₂ i) ^ 2 ≤
      (1 / 2 : ℝ) * ∑ i : Fin I,
        (σt i - σs i) * cellWidth x i * ((EBar₁ i - EBar₂ i) * ΦBar₂ i) ^ 2 / EBar₁ i +
      (E₁ 0 * ((C_L₁ - C_L₂) * (Φ₂ 0 - φInPos)) -
        C_L₁ * ((E₁ 0 - E₂ 0) * Φ₂ 0)) ^ 2 / (-4 * E₁ 0 * C_L₁) +
      (E₁ (Fin.last I) * ((C_R₁ - C_R₂) * (Φ₂ (Fin.last I) - φInNeg)) -
        C_R₁ * ((E₁ (Fin.last I) - E₂ (Fin.last I)) * Φ₂ (Fin.last I))) ^ 2 /
        (4 * E₁ (Fin.last I) * C_R₁) := by
  set δΦ : Fin (I + 1) → ℝ := fun j ↦ Φ₁ j - Φ₂ j
  set δΦBar : Fin I → ℝ := fun i ↦ ΦBar₁ i - ΦBar₂ i
  set δJ : Fin (I + 1) → ℝ := fun j ↦ J₁ j - J₂ j
  set u : Fin (I + 1) → ℝ := fun j ↦ (E₁ j - E₂ j) * Φ₂ j
  set v : Fin I → ℝ := fun i ↦ (EBar₁ i - EBar₂ i) * ΦBar₂ i
  set τBL : ℝ := (C_L₁ - C_L₂) * (Φ₂ 0 - φInPos)
  set τBR : ℝ := (C_R₁ - C_R₂) * (Φ₂ (Fin.last I) - φInNeg)
  have hcell : ∀ i : Fin I,
      (E₁ i.succ * δΦ i.succ + u i.succ) * δJ i.succ -
        (E₁ i.castSucc * δΦ i.castSucc + u i.castSucc) * δJ i.castSucc +
        (1 / 2 : ℝ) * (σt i - σs i) * cellWidth x i * EBar₁ i * (δΦBar i) ^ 2 ≤
        (1 / 2 : ℝ) * (σt i - σs i) * cellWidth x i * (v i) ^ 2 / EBar₁ i := fun i ↦ by
    have hb : δJ i.succ - δJ i.castSucc + (σt i - σs i) * cellWidth x i * δΦBar i = 0 := by
      have h1 := hsol₁.balance i; have h2 := hsol₂.balance i
      dsimp only [δJ, δΦBar]; linarith
    have hl : (EBar₁ i * δΦBar i + v i) - (E₁ i.castSucc * δΦ i.castSucc + u i.castSucc) +
        (1 / 2 : ℝ) * σt i * cellWidth x i * δJ i.castSucc = 0 := by
      have h1 := hsol₁.left_moment i; have h2 := hsol₂.left_moment i
      dsimp only [δΦBar, v, δΦ, u, δJ]
      linear_combination h1 - h2
    have hr : (E₁ i.succ * δΦ i.succ + u i.succ) - (EBar₁ i * δΦBar i + v i) +
        (1 / 2 : ℝ) * σt i * cellWidth x i * δJ i.succ = 0 := by
      have h1 := hsol₁.right_moment i; have h2 := hsol₂.right_moment i
      dsimp only [δΦBar, v, δΦ, u, δJ]
      linear_combination h1 - h2
    have hid :
        (E₁ i.succ * δΦ i.succ + u i.succ) * δJ i.succ -
          (E₁ i.castSucc * δΦ i.castSucc + u i.castSucc) * δJ i.castSucc +
          (1 / 2 : ℝ) * σt i * cellWidth x i * ((δJ i.castSucc) ^ 2 + (δJ i.succ) ^ 2) +
          (σt i - σs i) * cellWidth x i * EBar₁ i * (δΦBar i) ^ 2 +
          (σt i - σs i) * cellWidth x i * δΦBar i * v i = 0 := by
      linear_combination (EBar₁ i * δΦBar i + v i) * hb + δJ i.castSucc * hl + δJ i.succ * hr
    have hj_nonneg :
        0 ≤ (1 / 2 : ℝ) * σt i * cellWidth x i * ((δJ i.castSucc) ^ 2 + (δJ i.succ) ^ 2) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hσt i).le) (hdx i).le)
        (add_nonneg (sq_nonneg _) (sq_nonneg _))
    have hcomp :
        0 ≤ (1 / 2 : ℝ) * (σt i - σs i) * cellWidth x i *
          (EBar₁ i * (δΦBar i) ^ 2 + 2 * δΦBar i * v i + (v i) ^ 2 / EBar₁ i) := by
      have hsq : 0 ≤ (EBar₁ i * δΦBar i + v i) ^ 2 / EBar₁ i :=
        div_nonneg (sq_nonneg _) (hEBar₁ i).le
      have hrew : EBar₁ i * (δΦBar i) ^ 2 + 2 * δΦBar i * v i + (v i) ^ 2 / EBar₁ i =
          (EBar₁ i * δΦBar i + v i) ^ 2 / EBar₁ i := by
        field_simp [(hEBar₁ i).ne']; ring
      rw [hrew]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (hσs i)))
        (hdx i).le) hsq
    have hdiv_rew :
        (1 / 2 : ℝ) * (σt i - σs i) * cellWidth x i * (v i) ^ 2 / EBar₁ i =
          (1 / 2 : ℝ) * (σt i - σs i) * cellWidth x i * ((v i) ^ 2 / EBar₁ i) := by ring
    rw [hdiv_rew]
    linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hcell i
  rw [Finset.sum_add_distrib,
    sum_fin_succ_sub_castSucc_stab (fun j ↦ (E₁ j * δΦ j + u j) * δJ j)] at hsum
  have hBL_eq : δJ 0 = C_L₁ * δΦ 0 + τBL := by
    have h1 := hsol₁.left_bc; have h2 := hsol₂.left_bc
    dsimp only [δJ, δΦ, τBL]; linarith
  have hBR_eq : δJ (Fin.last I) = C_R₁ * δΦ (Fin.last I) + τBR := by
    have h1 := hsol₁.right_bc; have h2 := hsol₂.right_bc
    dsimp only [δJ, δΦ, τBR]; linarith
  have hL_bd :
      (E₁ 0 * δΦ 0 + u 0) * δJ 0 ≤
        (E₁ 0 * τBL - C_L₁ * u 0) ^ 2 / (-4 * E₁ 0 * C_L₁) := by
    rw [hBL_eq]
    have hden : 0 < -4 * E₁ 0 * C_L₁ := by nlinarith [hE₁ 0, hCL₁]
    have hnonneg : 0 ≤ (2 * E₁ 0 * C_L₁ * δΦ 0 + (E₁ 0 * τBL + C_L₁ * u 0)) ^ 2 /
        (-4 * E₁ 0 * C_L₁) := div_nonneg (sq_nonneg _) hden.le
    have hrew :
        (E₁ 0 * τBL - C_L₁ * u 0) ^ 2 / (-4 * E₁ 0 * C_L₁) -
          (E₁ 0 * δΦ 0 + u 0) * (C_L₁ * δΦ 0 + τBL) =
          (2 * E₁ 0 * C_L₁ * δΦ 0 + (E₁ 0 * τBL + C_L₁ * u 0)) ^ 2 / (-4 * E₁ 0 * C_L₁) := by
      field_simp [(hE₁ 0).ne', hCL₁.ne]; ring
    linarith
  have hR_bd :
      -((E₁ (Fin.last I) * δΦ (Fin.last I) + u (Fin.last I)) * δJ (Fin.last I)) ≤
        (E₁ (Fin.last I) * τBR - C_R₁ * u (Fin.last I)) ^ 2 / (4 * E₁ (Fin.last I) * C_R₁) := by
    rw [hBR_eq]
    have hden : 0 < 4 * E₁ (Fin.last I) * C_R₁ := by nlinarith [hE₁ (Fin.last I), hCR₁]
    have hnonneg : 0 ≤ (2 * E₁ (Fin.last I) * C_R₁ * δΦ (Fin.last I) +
        (E₁ (Fin.last I) * τBR + C_R₁ * u (Fin.last I))) ^ 2 /
        (4 * E₁ (Fin.last I) * C_R₁) := div_nonneg (sq_nonneg _) hden.le
    have hrew :
        (E₁ (Fin.last I) * τBR - C_R₁ * u (Fin.last I)) ^ 2 / (4 * E₁ (Fin.last I) * C_R₁) +
          (E₁ (Fin.last I) * δΦ (Fin.last I) + u (Fin.last I)) *
            (C_R₁ * δΦ (Fin.last I) + τBR) =
          (2 * E₁ (Fin.last I) * C_R₁ * δΦ (Fin.last I) +
            (E₁ (Fin.last I) * τBR + C_R₁ * u (Fin.last I))) ^ 2 /
            (4 * E₁ (Fin.last I) * C_R₁) := by
      field_simp [(hE₁ (Fin.last I)).ne', hCR₁.ne]; ring
    linarith
  have hsum_rew1 :
      (1 / 2 : ℝ) * ∑ i : Fin I, (σt i - σs i) * cellWidth x i * EBar₁ i * (ΦBar₁ i - ΦBar₂ i) ^ 2 =
        ∑ i : Fin I, (1 / 2 : ℝ) * (σt i - σs i) * cellWidth x i * EBar₁ i * (δΦBar i) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by dsimp only [δΦBar]; ring
  have hsum_rew2 :
      (1 / 2 : ℝ) * ∑ i : Fin I,
          (σt i - σs i) * cellWidth x i * ((EBar₁ i - EBar₂ i) * ΦBar₂ i) ^ 2 / EBar₁ i =
        ∑ i : Fin I, (1 / 2 : ℝ) * (σt i - σs i) * cellWidth x i * (v i) ^ 2 / EBar₁ i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by dsimp only [v]; ring
  rw [hsum_rew1, hsum_rew2]
  linarith

/-- Mesh-weighted $L^2$ corollary of `discreteLOQD_closure_perturbation_bound`: controls
`(∑ i, (cellWidth x i / X) * |ΦBar₁ i - ΦBar₂ i| ^ 2) ^ (1 / 2)` by the closure-perturbation
energy bound without any `1 / cellWidth x i` factor. -/
theorem discreteLOQD_closure_perturbation_l2_le {I : ℕ} {X : ℝ} {x : Fin (I + 1) → ℝ}
    (hmesh : IsSlabMesh X x) {σt σs q EBar₁ EBar₂ : Fin I → ℝ} {E₁ E₂ : Fin (I + 1) → ℝ}
    {C_L₁ C_R₁ C_L₂ C_R₂ φInPos jInPos φInNeg jInNeg c_abs E_min : ℝ}
    {Φ₁ J₁ Φ₂ J₂ : Fin (I + 1) → ℝ} {ΦBar₁ ΦBar₂ : Fin I → ℝ}
    (hc_abs : 0 < c_abs) (habs : ∀ i : Fin I, c_abs ≤ σt i - σs i)
    (hσt : ∀ i : Fin I, 0 < σt i) (hσs : ∀ i : Fin I, σs i ≤ σt i)
    (hE₁ : ∀ j : Fin (I + 1), 0 < E₁ j) (hE_min : 0 < E_min) (hEBar₁ : ∀ i : Fin I, E_min ≤ EBar₁ i)
    (hCL₁ : C_L₁ < 0) (hCR₁ : 0 < C_R₁)
    (hsol₁ : IsDiscreteLOQDSolution x σt σs q EBar₁ E₁ C_L₁ C_R₁ φInPos jInPos φInNeg jInNeg
      Φ₁ J₁ ΦBar₁)
    (hsol₂ : IsDiscreteLOQDSolution x σt σs q EBar₂ E₂ C_L₂ C_R₂ φInPos jInPos φInNeg jInNeg
      Φ₂ J₂ ΦBar₂)
    {rhs : ℝ}
    (hbd :
      (1 / 2 : ℝ) * ∑ i : Fin I,
          (σt i - σs i) * cellWidth x i * ((EBar₁ i - EBar₂ i) * ΦBar₂ i) ^ 2 / EBar₁ i +
        (E₁ 0 * ((C_L₁ - C_L₂) * (Φ₂ 0 - φInPos)) -
          C_L₁ * ((E₁ 0 - E₂ 0) * Φ₂ 0)) ^ 2 / (-4 * E₁ 0 * C_L₁) +
        (E₁ (Fin.last I) * ((C_R₁ - C_R₂) * (Φ₂ (Fin.last I) - φInNeg)) -
          C_R₁ * ((E₁ (Fin.last I) - E₂ (Fin.last I)) * Φ₂ (Fin.last I))) ^ 2 /
          (4 * E₁ (Fin.last I) * C_R₁) ≤ rhs) :
    (∑ i : Fin I, (cellWidth x i / X) * |ΦBar₁ i - ΦBar₂ i| ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
      Real.sqrt (2 * rhs / (X * c_abs * E_min)) := by
  have hdx : ∀ i : Fin I, 0 < cellWidth x i := fun i ↦ cellWidth_pos hmesh.strictMono i
  have hX : 0 < X := hmesh.X_pos
  have hcE : 0 < c_abs * E_min := mul_pos hc_abs hE_min
  have henergy := (discreteLOQD_closure_perturbation_bound hdx hσt hσs hE₁
    (fun i ↦ lt_of_lt_of_le hE_min (hEBar₁ i)) hCL₁ hCR₁ hsol₁ hsol₂).trans hbd
  have hlower :
      (1 / 2 : ℝ) * c_abs * E_min * ∑ i : Fin I, cellWidth x i * (ΦBar₁ i - ΦBar₂ i) ^ 2 ≤
        (1 / 2 : ℝ) * ∑ i : Fin I,
          (σt i - σs i) * cellWidth x i * EBar₁ i * (ΦBar₁ i - ΦBar₂ i) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hce : c_abs * E_min ≤ (σt i - σs i) * EBar₁ i :=
      mul_le_mul (habs i) (hEBar₁ i) hE_min.le (le_trans hc_abs.le (habs i))
    calc (1 / 2 : ℝ) * c_abs * E_min * (cellWidth x i * (ΦBar₁ i - ΦBar₂ i) ^ 2)
        = ((1 / 2 : ℝ) * (c_abs * E_min)) * (cellWidth x i * (ΦBar₁ i - ΦBar₂ i) ^ 2) := by ring
      _ ≤ ((1 / 2 : ℝ) * ((σt i - σs i) * EBar₁ i)) *
            (cellWidth x i * (ΦBar₁ i - ΦBar₂ i) ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hce (by norm_num))
            (mul_nonneg (hdx i).le (sq_nonneg _))
      _ = (1 / 2 : ℝ) * ((σt i - σs i) * cellWidth x i * EBar₁ i *
            (ΦBar₁ i - ΦBar₂ i) ^ 2) := by ring
  have hsq :
      ∑ i : Fin I, (cellWidth x i / X) * |ΦBar₁ i - ΦBar₂ i| ^ (2 : ℝ) ≤
        2 * rhs / (X * c_abs * E_min) := by
    have hdivX :
        ∑ i : Fin I, (cellWidth x i / X) * |ΦBar₁ i - ΦBar₂ i| ^ (2 : ℝ) =
          X⁻¹ * ∑ i : Fin I, cellWidth x i * (ΦBar₁ i - ΦBar₂ i) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.rpow_two, sq_abs]; ring
    rw [hdivX, inv_mul_le_iff₀ hX]
    have hcomb := hlower.trans henergy
    have hden : 0 < (1 / 2 : ℝ) * c_abs * E_min := by positivity
    calc ∑ i : Fin I, cellWidth x i * (ΦBar₁ i - ΦBar₂ i) ^ 2
        ≤ rhs / ((1 / 2 : ℝ) * c_abs * E_min) := (le_div_iff₀' hden).mpr hcomb
      _ = X * (2 * rhs / (X * c_abs * E_min)) := by field_simp [hX.ne']
  rw [← Real.sqrt_eq_rpow]
  exact Real.sqrt_le_sqrt hsq

end Papers.arxiv_2607_01346
