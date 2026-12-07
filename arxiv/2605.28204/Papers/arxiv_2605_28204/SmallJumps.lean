module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viktor Khamzin, Mikhail Lifshits,
   "Estimates of $mm$-entropy of a stable Lévy process", arXiv:2605.28204v1,
   https://arxiv.org/abs/2605.28204. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_28204.Defs
public import PaperLib.Probability.FunctionalLimit.EtemadiMaximal
public import PaperLib.Probability.LevyProcess.FiniteVariationJumps
public import PaperLib.Probability.LevyProcess.FiniteVariationProcess
public import PaperLib.Probability.LevyProcess.FiniteVariationStable

/-!
# Small-Jump Discretization (`Lemma 4.2`)

This module formalizes the stopping-time discretization and trajectory count of Section 4.3
(`Lemma 4.2`) in Khamzin and Lifshits (`arXiv:2605.28204`):

1. **Stopping-time integer approximation (`roundHalf`, `tau`, `valK`)**: For a càdlàg path $f$ on
   $[0, \infty)$ starting at $0$, we define the recursive exit times $(\tau_j)$ at half-integer
   thresholds, prove $\tau_j < \tau_{j+1}$, $|f(t) - K_j| \le 1$ on $[\tau_j, \tau_{j+1})$, and
   $|K_{j+1} - K_j| \le 2$ whenever all jumps of $f$ have magnitude at most $1$.
2. **Discretized trajectory count (`Lemma 4.2`)**: On the event $E_1 \cap E_2$
   where $\tau_M > 2\varepsilon^{-\alpha}$ and every step exceeds $2\varepsilon^\beta$, rounding
   jump instants to the grid $\varepsilon^\beta \mathbb{N}$ yields a finite net of rescaled step
   paths of size at most $\exp(K_2 \varepsilon^{-\alpha} |\ln \varepsilon|)$ with oscillation
   at most $2\varepsilon$ at scale $2\varepsilon^{\alpha + \beta}$ and uniform distance at most
   $3\varepsilon$ from $\varepsilon f(\varepsilon^{-\alpha} \cdot)$ on $[0, 1]$.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped unitInterval ENNReal NNReal

namespace Papers.arxiv_2605_28204

public section

section StoppingDiscretization

/-- Nearest-integer rounding matching Cases (a) and (b) of Section 4.3:
returns `⌊x⌋` if `x ∈ [⌊x⌋, ⌊x⌋ + 1/2)` and `⌊x⌋ + 1` if `x ∈ [⌊x⌋ + 1/2, ⌊x⌋ + 1)`. -/
noncomputable def roundHalf (x : ℝ) : ℤ :=
  if x - (⌊x⌋ : ℝ) < 1 / 2 then ⌊x⌋ else ⌊x⌋ + 1

lemma roundHalf_def (x : ℝ) :
    roundHalf x = if x - (⌊x⌋ : ℝ) < 1 / 2 then ⌊x⌋ else ⌊x⌋ + 1 := by rfl

lemma abs_sub_roundHalf_le (x : ℝ) : |x - (roundHalf x : ℝ)| ≤ 1 / 2 := by
  have hlo : 0 ≤ x - (⌊x⌋ : ℝ) := sub_nonneg.mpr (Int.floor_le x)
  have hhi : x - (⌊x⌋ : ℝ) < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one x)
  dsimp only [roundHalf]
  split_ifs with hlt
  · rw [abs_of_nonneg hlo]
    exact hlt.le
  · push Not at hlt
    push_cast
    rw [abs_of_nonpos (by linarith)]
    linarith

private lemma roundHalf_zero : roundHalf 0 = 0 := by
  simp [roundHalf]

private lemma abs_int_le_two_of_le_five_halves {z : ℤ} (hz : |(z : ℝ)| ≤ 5 / 2) : |z| ≤ 2 := by
  rw [abs_le] at hz
  have h1 : (-5 : ℝ) ≤ 2 * (z : ℝ) := by linarith
  have h2 : 2 * (z : ℝ) ≤ 5 := by linarith
  have h1' : (-5 : ℤ) ≤ 2 * z := by exact_mod_cast h1
  have h2' : 2 * z ≤ 5 := by exact_mod_cast h2
  rw [abs_le]
  constructor <;> omega

/-- Next exit time of `f` after `t₀` from `[roundHalf (f t₀) - 1, roundHalf (f t₀) + 1]`.
Using the strict threshold `1 < |f t - K|` preserves all closed pathwise bounds by
right-continuity while reducing exit events to countable rational checks. -/
noncomputable def nextExit (f : ℝ → ℝ) (T_hor t₀ : ℝ) : ℝ := by
  classical
  let K : ℝ := (roundHalf (f t₀) : ℝ)
  exact if ∃ t ≥ t₀, 1 < |f t - K| then sInf {t ≥ t₀ | 1 < |f t - K|}
    else max (t₀ + 1) (T_hor + 1)

/-- Recursive stopping times `(τ_j)` from Section 4.3. -/
noncomputable def tau (f : ℝ → ℝ) (T_hor : ℝ) : ℕ → ℝ
  | 0 => 0
  | j + 1 => nextExit f T_hor (tau f T_hor j)

@[simp]
lemma tau_zero (f : ℝ → ℝ) (T_hor : ℝ) : tau f T_hor 0 = 0 := by rfl

lemma tau_succ (f : ℝ → ℝ) (T_hor : ℝ) (j : ℕ) :
    tau f T_hor (j + 1) = nextExit f T_hor (tau f T_hor j) := by rfl

/-- Integer level `K_j` of the approximation `Y` on `[τ_j, τ_{j+1})`. -/
noncomputable def valK (f : ℝ → ℝ) (T_hor : ℝ) (j : ℕ) : ℤ :=
  roundHalf (f (tau f T_hor j))

lemma nextExit_eq_sInf {f : ℝ → ℝ} {T_hor t₀ : ℝ}
    (hex : ∃ t ≥ t₀, 1 < |f t - (roundHalf (f t₀) : ℝ)|) :
    nextExit f T_hor t₀ = sInf {t ≥ t₀ | 1 < |f t - (roundHalf (f t₀) : ℝ)|} := by
  dsimp only [nextExit]
  split_ifs
  rfl

lemma nextExit_eq_max {f : ℝ → ℝ} {T_hor t₀ : ℝ}
    (hno : ¬∃ t ≥ t₀, 1 < |f t - (roundHalf (f t₀) : ℝ)|) :
    nextExit f T_hor t₀ = max (t₀ + 1) (T_hor + 1) := by
  dsimp only [nextExit]
  split_ifs
  rfl

lemma nextExit_ge {f : ℝ → ℝ} {T_hor t₀ : ℝ} : t₀ ≤ nextExit f T_hor t₀ := by
  dsimp only [nextExit]
  split_ifs with h
  · exact le_csInf h fun _ ht ↦ ht.1
  · exact (by linarith : t₀ ≤ t₀ + 1).trans (le_max_left _ _)

lemma tau_nonneg (f : ℝ → ℝ) (T_hor : ℝ) : ∀ j : ℕ, 0 ≤ tau f T_hor j
  | 0 => le_rfl
  | j + 1 => (tau_nonneg f T_hor j).trans nextExit_ge

private lemma abs_sub_ge_one_at_nextExit {f : ℝ → ℝ}
    (hf : IsCadlag (fun t : ℝ≥0 ↦ f (t : ℝ))) (T_hor : ℝ) {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hex : ∃ t ≥ t₀, 1 < |f t - (roundHalf (f t₀) : ℝ)|) :
    1 ≤ |f (nextExit f T_hor t₀) - (roundHalf (f t₀) : ℝ)| := by
  let K : ℝ := (roundHalf (f t₀) : ℝ)
  let S : Set ℝ := {t ≥ t₀ | 1 < |f t - K|}
  have hS_ne : S.Nonempty := by
    rcases hex with ⟨w, hw1, hw2⟩
    exact ⟨w, hw1, hw2⟩
  rw [nextExit_eq_sInf hex]
  have hs_ge : 0 ≤ sInf S := ht₀.trans (le_csInf hS_ne fun _ ht ↦ ht.1)
  have hrc : ContinuousWithinAt f (Ici (sInf S)) (sInf S) := by
    have hproj_cont : Continuous Real.toNNReal := continuous_real_toNNReal
    have hproj_eq : Real.toNNReal (sInf S) = ⟨sInf S, hs_ge⟩ := Real.toNNReal_of_nonneg hs_ge
    have hcomp : ContinuousWithinAt ((fun t : ℝ≥0 ↦ f (t : ℝ)) ∘ Real.toNNReal)
        (Ioi (sInf S)) (sInf S) :=
      (hproj_eq ▸ hf.1 ⟨sInf S, hs_ge⟩).comp hproj_cont.continuousWithinAt
        fun x (hx : sInf S < x) ↦ show Real.toNNReal (sInf S) < Real.toNNReal x from
          (Real.toNNReal_lt_toNNReal_iff (hs_ge.trans_lt hx)).mpr hx
    have hioi : ContinuousWithinAt f (Ioi (sInf S)) (sInf S) := by
      refine hcomp.congr (fun x (hx : sInf S < x) ↦ ?_) ?_
      · exact congrArg f (Real.coe_toNNReal x (hs_ge.trans hx.le)).symm
      · exact congrArg f (Real.coe_toNNReal (sInf S) hs_ge).symm
    exact continuousWithinAt_Ioi_iff_Ici.mp hioi
  by_contra! hlt
  have hcont_sub : ContinuousWithinAt (fun t ↦ |f t - K|) (Ici (sInf S)) (sInf S) :=
    (hrc.sub continuousWithinAt_const).abs
  rcases Metric.continuousWithinAt_iff.mp hcont_sub ((1 - |f (sInf S) - K|) / 2) (by linarith)
    with ⟨δ, hδ, hclose⟩
  have hlt_inf : sInf S < sInf S + δ := by linarith
  obtain ⟨u, huS, hu_lt⟩ := exists_lt_of_csInf_lt hS_ne hlt_inf
  have hu_ge : sInf S ≤ u := csInf_le ⟨t₀, fun _ ht ↦ ht.1⟩ huS
  have hdist : dist u (sInf S) < δ := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu_ge)]
    linarith
  have hcl := hclose hu_ge hdist
  rw [Real.dist_eq, abs_lt] at hcl
  linarith [huS.2]

private lemma nextExit_gt {f : ℝ → ℝ} (hf : IsCadlag (fun t : ℝ≥0 ↦ f (t : ℝ)))
    {T_hor t₀ : ℝ} (ht₀ : 0 ≤ t₀) : t₀ < nextExit f T_hor t₀ := by
  by_cases hex : ∃ t ≥ t₀, 1 < |f t - (roundHalf (f t₀) : ℝ)|
  · refine lt_of_le_of_ne nextExit_ge fun heq ↦ ?_
    have h1 := abs_sub_ge_one_at_nextExit hf T_hor ht₀ hex
    rw [← heq] at h1
    linarith [abs_sub_roundHalf_le (f t₀)]
  · rw [nextExit_eq_max hex]
    exact (by linarith : t₀ < t₀ + 1).trans_le (le_max_left _ _)

lemma tau_lt_succ {f : ℝ → ℝ} (hf : IsCadlag (fun t : ℝ≥0 ↦ f (t : ℝ)))
    (T_hor : ℝ) (j : ℕ) : tau f T_hor j < tau f T_hor (j + 1) :=
  nextExit_gt hf (tau_nonneg f T_hor j)

lemma tau_strictMono {f : ℝ → ℝ} (hf : IsCadlag (fun t : ℝ≥0 ↦ f (t : ℝ)))
    (T_hor : ℝ) : StrictMono (tau f T_hor) :=
  strictMono_nat_of_lt_succ (tau_lt_succ hf T_hor)

private lemma abs_sub_valK_le_one {f : ℝ → ℝ} {T_hor : ℝ} {j : ℕ} {t : ℝ}
    (ht1 : tau f T_hor j ≤ t) (ht2 : t < tau f T_hor (j + 1)) :
    |f t - (valK f T_hor j : ℝ)| ≤ 1 := by
  by_contra! hgt
  have hex : ∃ s ≥ tau f T_hor j, 1 < |f s - (roundHalf (f (tau f T_hor j)) : ℝ)| :=
    ⟨t, ht1, hgt⟩
  have hle : tau f T_hor (j + 1) ≤ t := by
    change nextExit f T_hor (tau f T_hor j) ≤ t
    rw [nextExit_eq_sInf hex]
    exact csInf_le ⟨tau f T_hor j, fun (_ : ℝ) (hs : _ ≥ _ ∧ _) ↦ hs.1⟩ ⟨ht1, hgt⟩
  exact not_lt_of_ge hle ht2

lemma abs_sub_tau_ge_half_of_le_hor {f : ℝ → ℝ}
    (hf : IsCadlag (fun t : ℝ≥0 ↦ f (t : ℝ))) {T_hor : ℝ} {j : ℕ}
    (hle : tau f T_hor (j + 1) ≤ T_hor) :
    1 / 2 ≤ |f (tau f T_hor (j + 1)) - f (tau f T_hor j)| := by
  have hex : ∃ t ≥ tau f T_hor j, 1 < |f t - (roundHalf (f (tau f T_hor j)) : ℝ)| := by
    by_contra hno
    have heq : tau f T_hor (j + 1) = max (tau f T_hor j + 1) (T_hor + 1) :=
      nextExit_eq_max hno
    have hgt : T_hor + 1 ≤ tau f T_hor (j + 1) := heq ▸ le_max_right _ _
    linarith
  have h1 := abs_sub_ge_one_at_nextExit hf T_hor (tau_nonneg f T_hor j) hex
  change 1 ≤ |f (tau f T_hor (j + 1)) - (valK f T_hor j : ℝ)| at h1
  have h2 : |f (tau f T_hor j) - (valK f T_hor j : ℝ)| ≤ 1 / 2 :=
    abs_sub_roundHalf_le (f (tau f T_hor j))
  have htri : |f (tau f T_hor (j + 1)) - (valK f T_hor j : ℝ)| ≤
      |f (tau f T_hor (j + 1)) - f (tau f T_hor j)| +
      |f (tau f T_hor j) - (valK f T_hor j : ℝ)| := by
    simpa [sub_add_sub_cancel] using abs_add_le (f (tau f T_hor (j + 1)) - f (tau f T_hor j))
      (f (tau f T_hor j) - (valK f T_hor j : ℝ))
  linarith

/-- Jump bound (Eq. (27), `mm_stable_J0C_260626.tex:951`): when all jumps of `f` have size at
most `1`, consecutive integer levels satisfy `|K_{j+1} - K_j| ≤ 2`. -/
private lemma abs_valK_succ_sub_le_two {f : ℝ → ℝ}
    (hf : IsCadlag (fun t : ℝ≥0 ↦ f (t : ℝ)))
    (hjump : ∀ t : ℝ, |pathJump f t| ≤ 1) (T_hor : ℝ) (j : ℕ) :
    |valK f T_hor (j + 1) - valK f T_hor j| ≤ 2 := by
  have h_at_tau1 : |f (tau f T_hor (j + 1)) - (valK f T_hor j : ℝ)| ≤ 2 := by
    by_cases hex : ∃ t ≥ tau f T_hor j, 1 < |f t - (roundHalf (f (tau f T_hor j)) : ℝ)|
    · have ht1_pos : 0 < tau f T_hor (j + 1) :=
        (tau_nonneg f T_hor j).trans_lt (tau_lt_succ hf T_hor j)
      obtain ⟨L, hL⟩ := hf.2 (Real.toNNReal (tau f T_hor (j + 1)))
      have hL_real : Tendsto f (𝓝[<] tau f T_hor (j + 1)) (𝓝 L) := by
        have hmap : Tendsto Real.toNNReal (𝓝[<] tau f T_hor (j + 1))
            (𝓝[<] Real.toNNReal (tau f T_hor (j + 1))) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨(continuous_real_toNNReal.tendsto (tau f T_hor (j + 1))).mono_left
              (nhdsWithin_le_nhds (s := Iio (tau f T_hor (j + 1)))), ?_⟩
          filter_upwards [self_mem_nhdsWithin] with x (hx : x < tau f T_hor (j + 1))
          exact (Real.toNNReal_lt_toNNReal_iff ht1_pos).mpr hx
        exact (hL.comp hmap).congr' (by
          filter_upwards [Ioo_mem_nhdsLT ht1_pos] with x hx
          exact congrArg f (Real.coe_toNNReal x hx.1.le))
      have hL_eq : pathLeftLim f (tau f T_hor (j + 1)) = L :=
        pathLeftLim_eq_of_tendsto ht1_pos hL_real
      have hL_bd : |L - (valK f T_hor j : ℝ)| ≤ 1 := by
        have hcont : Tendsto (fun t ↦ |f t - (valK f T_hor j : ℝ)|)
            (𝓝[<] tau f T_hor (j + 1)) (𝓝 |L - (valK f T_hor j : ℝ)|) :=
          ((continuous_id.sub continuous_const).abs.tendsto L).comp hL_real
        refine le_of_tendsto hcont ?_
        filter_upwards [Ioo_mem_nhdsLT (tau_lt_succ hf T_hor j)] with t ht
        exact abs_sub_valK_le_one ht.1.le ht.2
      have hj_eq : pathJump f (tau f T_hor (j + 1)) = f (tau f T_hor (j + 1)) - L := by
        rw [pathJump_def, hL_eq]
      have hj_bd := hjump (tau f T_hor (j + 1))
      rw [hj_eq] at hj_bd
      have htri : |f (tau f T_hor (j + 1)) - (valK f T_hor j : ℝ)| ≤
          |f (tau f T_hor (j + 1)) - L| + |L - (valK f T_hor j : ℝ)| := by
        simpa [sub_add_sub_cancel] using abs_add_le (f (tau f T_hor (j + 1)) - L)
          (L - (valK f T_hor j : ℝ))
      linarith
    · have hle : |f (tau f T_hor (j + 1)) - (valK f T_hor j : ℝ)| ≤ 1 := by
        by_contra! hgt
        exact hex ⟨tau f T_hor (j + 1), (tau_lt_succ hf T_hor j).le, hgt⟩
      linarith
  have h_at_tau2 : |f (tau f T_hor (j + 1)) - (valK f T_hor (j + 1) : ℝ)| ≤ 1 / 2 :=
    abs_sub_roundHalf_le (f (tau f T_hor (j + 1)))
  have htri2 : |(valK f T_hor (j + 1) : ℝ) - (valK f T_hor j : ℝ)| ≤
      |(valK f T_hor (j + 1) : ℝ) - f (tau f T_hor (j + 1))| +
      |f (tau f T_hor (j + 1)) - (valK f T_hor j : ℝ)| := by
    simpa [sub_add_sub_cancel] using abs_add_le
      ((valK f T_hor (j + 1) : ℝ) - f (tau f T_hor (j + 1)))
      (f (tau f T_hor (j + 1)) - (valK f T_hor j : ℝ))
  have h52 : |((valK f T_hor (j + 1) - valK f T_hor j : ℤ) : ℝ)| ≤ 5 / 2 := by
    push_cast
    rw [abs_sub_comm (valK f T_hor (j + 1) : ℝ) (f (tau f T_hor (j + 1)))] at htri2
    linarith
  exact abs_int_le_two_of_le_five_halves h52

/-- Discretized grid instant `τ̃_j = ⌊τ_j / ε^β⌋₊ * ε^β` from Eq. (26)
(`mm_stable_J0C_260626.tex:939`). -/
private noncomputable def floorGrid (step x : ℝ) : ℝ :=
  (⌊x / step⌋₊ : ℝ) * step

private lemma floorGrid_le {step x : ℝ} (hstep : 0 < step) (hx : 0 ≤ x) :
    floorGrid step x ≤ x :=
  (le_div_iff₀ hstep).mp (Nat.floor_le (div_nonneg hx hstep.le))

private lemma lt_floorGrid_add {step x : ℝ} (hstep : 0 < step) :
    x < floorGrid step x + step := by
  have h1 := (div_lt_iff₀ hstep).mp (Nat.lt_floor_add_one (x / step))
  dsimp only [floorGrid]
  linarith

/-- Chain of inequalities from Eq. (26) (`mm_stable_J0C_260626.tex:939`) when
`t₂ - t₁ > 2 * step`. -/
private lemma floorGrid_chain_of_gap {step t₁ t₂ : ℝ} (hstep : 0 < step)
    (ht₁ : 0 ≤ t₁) (hgap : 2 * step < t₂ - t₁) :
    floorGrid step t₁ ≤ t₁ ∧
    t₁ < t₂ - step ∧
    t₂ - step < floorGrid step t₂ ∧
    floorGrid step t₂ ≤ t₂ ∧
    ⌊t₁ / step⌋₊ + 1 < ⌊t₂ / step⌋₊ := by
  have ht₂ : 0 ≤ t₂ := by linarith
  have h1 : floorGrid step t₁ ≤ t₁ := floorGrid_le hstep ht₁
  have h2 : t₁ < t₂ - step := by linarith
  have h3 : t₂ - step < floorGrid step t₂ := by
    have := lt_floorGrid_add (x := t₂) hstep
    linarith
  have h4 : floorGrid step t₂ ≤ t₂ := floorGrid_le hstep ht₂
  have h5 : ⌊t₁ / step⌋₊ + 1 < ⌊t₂ / step⌋₊ := by
    by_contra! hle
    have hle' : ((⌊t₂ / step⌋₊ : ℕ) : ℝ) ≤ ((⌊t₁ / step⌋₊ + 1 : ℕ) : ℝ) :=
      Nat.cast_le.mpr hle
    push_cast at hle'
    have hmul := mul_le_mul_of_nonneg_right hle' hstep.le
    dsimp only [floorGrid] at h1 h3
    linarith
  exact ⟨h1, h2, h3, h4, h5⟩

end StoppingDiscretization

section CodedStepTrajectories

private abbrev StepCode (M G : ℕ) :=
  (Fin M → Fin 5) × (Fin M → Fin (G + 2 * M + 2))

private def codeGridIdx {M G : ℕ} (code : StepCode M G) (j : ℕ) : ℕ :=
  if h : j < M then (code.2 ⟨j, h⟩ : ℕ) else G + 2 * M + 2

private noncomputable def codeGridTime (ε β : ℝ) {M G : ℕ} (code : StepCode M G) (j : ℕ) : ℝ :=
  (codeGridIdx code j : ℝ) * ε ^ β

/-- Deterministic step path on `[0, ∞)` reconstructed from jump increments `code.1 : Fin M → Fin 5`
and grid indices `code.2 : Fin M → Fin (G + 2 * M + 2)`. -/
private noncomputable def codedStepPath (ε β : ℝ) {M G : ℕ}
    (code : StepCode M G) (s : ℝ) : ℝ :=
  ∑ j : Fin M, (((code.1 j : ℕ) : ℝ) - 2) *
    if codeGridTime ε β code (j.1 + 1) ≤ s then 1 else 0

private lemma isCadlag_stepSum : ∀ {M : ℕ} (v t : Fin M → ℝ),
    IsCadlag (fun s : ℝ≥0 ↦ ∑ j : Fin M, v j * if t j ≤ (s : ℝ) then 1 else 0)
  | 0, _, _ => by
    have h0 : (fun s : ℝ≥0 ↦ ∑ j : Fin 0, (0 : ℝ)) = fun _ ↦ 0 := rfl
    exact (continuous_const (y := (0 : ℝ))).isCadlag
  | n + 1, v, t => by
    have hterm : IsCadlag (fun s : ℝ≥0 ↦ v 0 * if t 0 ≤ (s : ℝ) then 1 else 0) := by
      let c : ℝ := t 0
      have hind : IsCadlag (fun s : ℝ≥0 ↦ if c ≤ (s : ℝ) then (1 : ℝ) else 0) := by
        refine ⟨fun s ↦ ?_, fun s ↦ ?_⟩
        · by_cases hcs : c ≤ (s : ℝ)
          · refine tendsto_const_nhds.congr' ?_
            filter_upwards [self_mem_nhdsWithin] with x (hx : s < x)
            have hx_ge : c ≤ (x : ℝ) := hcs.trans (NNReal.coe_le_coe.mpr hx.le)
            simp [hcs, hx_ge]
          · push Not at hcs
            refine tendsto_const_nhds.congr' ?_
            have hlt_nn : s < ⟨c, s.2.trans hcs.le⟩ := NNReal.coe_lt_coe.mpr hcs
            filter_upwards [Ioo_mem_nhdsGT hlt_nn] with x hx
            have hx_lt : (x : ℝ) < c := NNReal.coe_lt_coe.mpr hx.2
            simp [not_le_of_gt hcs, not_le_of_gt hx_lt]
        · by_cases hcs : c < (s : ℝ)
          · refine ⟨1, tendsto_const_nhds.congr' ?_⟩
            by_cases hc0 : 0 ≤ c
            · have hlt_nn : (⟨c, hc0⟩ : ℝ≥0) < s := NNReal.coe_lt_coe.mp hcs
              filter_upwards [Ioo_mem_nhdsLT hlt_nn] with x hx
              have hx_ge : c ≤ (x : ℝ) := NNReal.coe_le_coe.mpr hx.1.le
              simp [hx_ge]
            · push Not at hc0
              filter_upwards [self_mem_nhdsWithin] with x _
              have hx_ge : c ≤ (x : ℝ) := hc0.le.trans (NNReal.coe_nonneg x)
              simp [hx_ge]
          · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
            filter_upwards [self_mem_nhdsWithin] with x (hx : x < s)
            have hxl : (x : ℝ) < c := lt_of_lt_of_le (NNReal.coe_lt_coe.mpr hx) (not_lt.mp hcs)
            simp [not_le_of_gt hxl]
      refine ⟨fun s ↦ (hind.1 s).const_mul _, fun s ↦ ?_⟩
      rcases hind.2 s with ⟨L, hL⟩
      exact ⟨v 0 * L, hL.const_mul _⟩
    have hsum : (fun s : ℝ≥0 ↦ ∑ j : Fin (n + 1), v j * if t j ≤ (s : ℝ) then 1 else 0) =
        (fun s : ℝ≥0 ↦ v 0 * if t 0 ≤ (s : ℝ) then 1 else 0) +
        (fun s : ℝ≥0 ↦ ∑ j : Fin n, v j.succ * if t j.succ ≤ (s : ℝ) then 1 else 0) := by
      ext s
      simp [Fin.sum_univ_succ]
    rw [hsum]
    have h2 := isCadlag_stepSum (fun j : Fin n ↦ v j.succ) (fun j : Fin n ↦ t j.succ)
    refine ⟨fun s ↦ (hterm.1 s).add (h2.1 s), fun s ↦ ?_⟩
    rcases hterm.2 s with ⟨L₁, hL₁⟩
    rcases h2.2 s with ⟨L₂, hL₂⟩
    exact ⟨L₁ + L₂, hL₁.add hL₂⟩

private lemma isCadlag_codedStepPath (ε β : ℝ) {M G : ℕ} (code : StepCode M G) :
    IsCadlag (fun s : ℝ≥0 ↦ codedStepPath ε β code (s : ℝ)) :=
  isCadlag_stepSum (fun j : Fin M ↦ ((code.1 j : ℕ) : ℝ) - 2)
    (fun j : Fin M ↦ codeGridTime ε β code (j.1 + 1))

/-- Rescaled step path `t ↦ ε * Y_tilde (ε ^ (-α) * t)` in `SkorokhodD01`. -/
private noncomputable def rescaleStepD01 {ε : ℝ} (hε : 0 ≤ ε) (α β : ℝ) {M G : ℕ}
    (code : StepCode M G) : SkorokhodD01 :=
  ε • ⟨fun t : I ↦ codedStepPath ε β code (ε ^ (-α) * (t : ℝ)),
    isCadlagOnIcc_comp_mul_nonneg (isCadlag_codedStepPath ε β code)
      (Real.rpow_nonneg hε _)⟩

private lemma rescaleStepD01_apply {ε : ℝ} (hε : 0 ≤ ε) (α β : ℝ) {M G : ℕ}
    (code : StepCode M G) (t : I) :
    rescaleStepD01 hε α β code t = ε * codedStepPath ε β code (ε ^ (-α) * (t : ℝ)) := by
  simp [rescaleStepD01, SkorokhodD01.smul_apply]

/-- Well-separated codes whose jump grid times differ by at least `2 * ε ^ β`. -/
private noncomputable def validCodes (M G : ℕ) : Finset (StepCode M G) := by
  classical
  exact Finset.univ.filter fun code ↦
    ∀ j : Fin M, codeGridIdx code j.1 + 1 < codeGridIdx code (j.1 + 1)

private lemma validCodes_card_le (M G : ℕ) :
    (validCodes M G).card ≤ 5 ^ M * (G + 2 * M + 2) ^ M := by
  classical
  have h1 : (validCodes M G).card ≤ (Finset.univ : Finset (StepCode M G)).card :=
    Finset.card_filter_le _ _
  simpa [StepCode, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] using h1

private lemma codeGridTime_strictMono {ε β : ℝ} (hε : 0 < ε) {M G : ℕ}
    {code : StepCode M G}
    (hvalid : ∀ j : Fin M, codeGridIdx code j.1 + 1 < codeGridIdx code (j.1 + 1)) :
    ∀ {a b : ℕ}, a < b → b ≤ M →
      codeGridTime ε β code a + 2 * ε ^ β ≤ codeGridTime ε β code b := by
  have hεβ : 0 < ε ^ β := Real.rpow_pos_of_pos hε β
  intro a b hab hbM
  induction b, hab using Nat.le_induction with
  | base =>
    have haM : a < M := Nat.lt_of_succ_le hbM
    have hidx : codeGridIdx code a + 1 < codeGridIdx code (a + 1) := hvalid ⟨a, haM⟩
    have hidx' : (codeGridIdx code a : ℝ) + 2 ≤ (codeGridIdx code (a + 1) : ℝ) := by
      exact_mod_cast (Nat.succ_le_of_lt hidx)
    dsimp only [codeGridTime]
    nlinarith
  | succ k hak ih =>
    have hkM : k < M := Nat.lt_of_succ_le hbM
    have h1 := ih hkM.le
    have hidx : codeGridIdx code k + 1 < codeGridIdx code (k + 1) := hvalid ⟨k, hkM⟩
    have hidx' : (codeGridIdx code k : ℝ) + 2 ≤ (codeGridIdx code (k + 1) : ℝ) := by
      exact_mod_cast (Nat.succ_le_of_lt hidx)
    dsimp only [codeGridTime] at h1 ⊢
    nlinarith

/-- Oscillation bound (Eq. (30), `mm_stable_J0C_260626.tex:1017`): on any interval of length
`2 * ε ^ β`, a well-separated `codedStepPath` jumps at most once, so its oscillation is at
most `2`. -/
private lemma codedStepPath_oscillation_le {ε β : ℝ} (hε : 0 < ε) {M G : ℕ}
    {code : StepCode M G} (hcode : code ∈ validCodes M G)
    {u v : ℝ} (huv : |u - v| ≤ 2 * ε ^ β) :
    |codedStepPath ε β code u - codedStepPath ε β code v| ≤ 2 := by
  have hvalid : ∀ j : Fin M, codeGridIdx code j.1 + 1 < codeGridIdx code (j.1 + 1) := by
    classical
    simpa [validCodes] using hcode
  wlog hle : u ≤ v generalizing u v
  · rw [abs_sub_comm] at huv ⊢
    exact this huv (le_of_not_ge hle)
  rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub] at huv
  let S : Finset (Fin M) := Finset.univ.filter fun j ↦
    u < codeGridTime ε β code (j.1 + 1) ∧ codeGridTime ε β code (j.1 + 1) ≤ v
  have hdiff : codedStepPath ε β code v - codedStepPath ε β code u =
      ∑ j ∈ S, (((code.1 j : ℕ) : ℝ) - 2) := by
    dsimp only [codedStepPath]
    rw [← Finset.sum_sub_distrib]
    have hrew : ∀ j : Fin M,
        (((code.1 j : ℕ) : ℝ) - 2) * (if codeGridTime ε β code (j.1 + 1) ≤ v then 1 else 0) -
        (((code.1 j : ℕ) : ℝ) - 2) * (if codeGridTime ε β code (j.1 + 1) ≤ u then 1 else 0) =
        if u < codeGridTime ε β code (j.1 + 1) ∧ codeGridTime ε β code (j.1 + 1) ≤ v
        then (((code.1 j : ℕ) : ℝ) - 2) else 0 := by
      intro j
      by_cases h1 : codeGridTime ε β code (j.1 + 1) ≤ u
      · have h2 : codeGridTime ε β code (j.1 + 1) ≤ v := h1.trans hle
        simp [h1, h2, not_lt_of_ge h1]
      · by_cases h2 : codeGridTime ε β code (j.1 + 1) ≤ v
        · have h1' : u < codeGridTime ε β code (j.1 + 1) := not_le.mp h1
          simp [h1, h2, h1']
        · simp [h1, h2]
    simp_rw [hrew]
    rw [← Finset.sum_filter]
  have hcard : S.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun i hi j hj ↦ ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    by_contra! hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hsep := codeGridTime_strictMono (β := β) hε hvalid
        (Nat.succ_lt_succ hlt) (Nat.succ_le_of_lt j.2)
      rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one] at hsep
      linarith
    · have hsep := codeGridTime_strictMono (β := β) hε hvalid
        (Nat.succ_lt_succ hgt) (Nat.succ_le_of_lt i.2)
      rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one] at hsep
      linarith
  have habs_eq : |codedStepPath ε β code u - codedStepPath ε β code v| =
      |∑ j ∈ S, (((code.1 j : ℕ) : ℝ) - 2)| := by
    rw [abs_sub_comm, hdiff]
  rw [habs_eq]
  calc |∑ j ∈ S, (((code.1 j : ℕ) : ℝ) - 2)|
      ≤ ∑ j ∈ S, |((code.1 j : ℕ) : ℝ) - 2| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ S, (2 : ℝ) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hle4 : ((code.1 j : ℕ) : ℝ) ≤ 4 := by
          exact_mod_cast Nat.le_of_lt_succ (code.1 j).2
        have hnn : (0 : ℝ) ≤ ((code.1 j : ℕ) : ℝ) := Nat.cast_nonneg _
        rw [abs_le]
        constructor <;> linarith
    _ = (S.card : ℝ) * 2 := by simp
    _ ≤ 1 * 2 := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by norm_num)
    _ = 2 := one_mul 2

private lemma oscillation_rescaleStepD01_le {ε α β B : ℝ} (hε : 0 < ε) (hB : B = α + β)
    {M G : ℕ} {code : StepCode M G} (hcode : code ∈ validCodes M G) :
    (rescaleStepD01 hε.le α β code).oscillation (2 * ε ^ B) ≤ 2 * ε := by
  have h1 := SkorokhodD01.oscillation_rescaled_le
    (g := rescaleStepD01 hε.le α β code) (h := codedStepPath ε β code)
    (φ := fun t : I ↦ ε ^ (-α) * (t : ℝ)) (c := ε) (Δ := 2 * ε ^ B) (Δ' := 2 * ε ^ β) (C := 2)
    (by norm_num) (rescaleStepD01_apply hε.le α β code)
    (fun s t hst ↦ by
      rw [Subtype.dist_eq, Real.dist_eq] at hst
      rw [← mul_sub, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hε _)]
      have hmul := mul_le_mul_of_nonneg_left hst (Real.rpow_pos_of_pos hε (-α)).le
      have hpow : ε ^ (-α) * (2 * ε ^ B) = 2 * ε ^ β := by
        rw [hB, Real.rpow_add hε]
        have hinv : ε ^ (-α) * ε ^ α = 1 := by
          rw [← Real.rpow_add hε, neg_add_cancel, Real.rpow_zero]
        calc ε ^ (-α) * (2 * (ε ^ α * ε ^ β))
            = 2 * ((ε ^ (-α) * ε ^ α) * ε ^ β) := by ring
          _ = 2 * ε ^ β := by rw [hinv, one_mul]
      rwa [hpow] at hmul)
    (fun _ _ huv ↦ codedStepPath_oscillation_le hε hcode huv)
  rw [abs_of_pos hε, mul_comm ε 2] at h1
  linarith

/-- Telescope identity (Eq. (29), `mm_stable_J0C_260626.tex:1006`): on `E₁ ∩ E₂`, a code in
`validCodes M G` produces `codedStepPath` within uniform distance `3` of `f` on
`[0, ε ^ (-α)]`. -/
private lemma codedStepPath_approx_of_events {f : ℝ → ℝ}
    (hf : IsCadlag (fun t : ℝ≥0 ↦ f (t : ℝ))) (hf0 : f 0 = 0)
    (hjump : ∀ t : ℝ, |pathJump f t| ≤ 1)
    {ε α β T_hor : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hα : 0 < α) (hβ : 0 < β)
    {M G : ℕ} (hM : 1 ≤ M)
    (hE1 : 2 * ε ^ (-α) < tau f T_hor M)
    (hE2 : ∀ j < M, tau f T_hor (j + 1) ≤ 2 * ε ^ (-α) →
      2 * ε ^ β < tau f T_hor (j + 1) - tau f T_hor j)
    (hG : 2 * ε ^ (-α) ≤ (G : ℝ) * ε ^ β) :
    ∃ code ∈ validCodes M G,
      ∀ s ∈ Icc (0 : ℝ) (ε ^ (-α)), |f s - codedStepPath ε β code s| ≤ 3 := by
  classical
  have hεβ : 0 < ε ^ β := Real.rpow_pos_of_pos hε β
  have hεα : 0 < ε ^ (-α) := Real.rpow_pos_of_pos hε (-α)
  have hβ_le_α : ε ^ β ≤ ε ^ (-α) :=
    Real.rpow_le_rpow_of_exponent_ge hε hε1 (by linarith)
  have hK0 : valK f T_hor 0 = 0 := by
    simp [valK, tau, hf0, roundHalf_zero]
  have hchain : ∀ j < M, tau f T_hor (j + 1) ≤ 2 * ε ^ (-α) →
      floorGrid (ε ^ β) (tau f T_hor j) ≤ tau f T_hor j ∧
      tau f T_hor j < tau f T_hor (j + 1) - ε ^ β ∧
      tau f T_hor (j + 1) - ε ^ β < floorGrid (ε ^ β) (tau f T_hor (j + 1)) ∧
      floorGrid (ε ^ β) (tau f T_hor (j + 1)) ≤ tau f T_hor (j + 1) ∧
      ⌊tau f T_hor j / ε ^ β⌋₊ + 1 < ⌊tau f T_hor (j + 1) / ε ^ β⌋₊ :=
    fun j hj hle ↦ floorGrid_chain_of_gap hεβ (tau_nonneg f T_hor j) (hE2 j hj hle)
  let aboveSet : Finset ℕ := (Finset.range M).filter fun j ↦ 2 * ε ^ (-α) < tau f T_hor (j + 1)
  have habove_ne : aboveSet.Nonempty := by
    refine ⟨M - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
    rwa [Nat.sub_add_cancel hM]
  let r : ℕ := aboveSet.min' habove_ne
  have hr_mem := Finset.min'_mem aboveSet habove_ne
  have hrM : r < M := Finset.mem_range.mp (Finset.mem_filter.mp hr_mem).1
  have hr_gt : 2 * ε ^ (-α) < tau f T_hor (r + 1) := (Finset.mem_filter.mp hr_mem).2
  have hr_le : ∀ j ≤ r, tau f T_hor j ≤ 2 * ε ^ (-α) := by
    intro j hjr
    induction j with
    | zero => simp only [tau]; positivity
    | succ k _ =>
      by_contra! hgt
      have hk_mem : k ∈ aboveSet :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hgt⟩
      have hle_min := Finset.min'_le aboveSet k hk_mem
      omega
  have hidx_r_le : ∀ j ≤ r, ⌊tau f T_hor j / ε ^ β⌋₊ ≤ G := by
    intro j hjr
    have h1 : (⌊tau f T_hor j / ε ^ β⌋₊ : ℝ) * ε ^ β ≤ 2 * ε ^ (-α) :=
      (floorGrid_le hεβ (tau_nonneg f T_hor j)).trans (hr_le j hjr)
    exact Nat.cast_le.mp (le_of_mul_le_mul_right (h1.trans hG) hεβ)
  let rawIdx (j : ℕ) : ℕ :=
    if j ≤ r then ⌊tau f T_hor j / ε ^ β⌋₊ else G + 2 + 2 * (j - (r + 1))
  have hraw_lt : ∀ j < M, rawIdx j < G + 2 * M + 2 := by
    intro j hj
    dsimp only [rawIdx]
    split_ifs with h1
    · have := hidx_r_le j h1
      omega
    · have hsub : j - (r + 1) < M := by omega
      omega
  let code : StepCode M G :=
    (fun j ↦ ⟨(valK f T_hor (j.1 + 1) - valK f T_hor j.1 + 2).toNat, by
      have hbd := abs_valK_succ_sub_le_two hf hjump T_hor j.1
      rw [abs_le] at hbd
      omega⟩,
     fun j ↦ ⟨rawIdx j.1, hraw_lt j.1 j.2⟩)
  have hcode_idx : ∀ j < M, codeGridIdx code j = rawIdx j := by
    intro j hjM
    dsimp only [codeGridIdx, code]
    simp [hjM]
  have hvalid : code ∈ validCodes M G := by
    rw [validCodes, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun j ↦ ?_⟩
    rw [hcode_idx j.1 j.2]
    by_cases hj1M : j.1 + 1 < M
    · rw [hcode_idx (j.1 + 1) hj1M]
      dsimp only [rawIdx]
      by_cases h1 : j.1 + 1 ≤ r
      · have h0 : j.1 ≤ r := by omega
        simp only [h0, h1, ↓reduceIte]
        exact (hchain j.1 j.2 (hr_le (j.1 + 1) h1)).2.2.2.2
      · by_cases h0 : j.1 ≤ r
        · have hr_eq : j.1 = r := by omega
          rw [hr_eq]
          have hnot1 : ¬ (r + 1 ≤ r) := by omega
          simp only [le_rfl, hnot1, ↓reduceIte, Nat.sub_self, mul_zero, add_zero]
          have hleG := hidx_r_le r le_rfl
          omega
        · have hnot1 : ¬ (j.1 + 1 ≤ r) := by omega
          simp only [h0, hnot1, ↓reduceIte]
          omega
    · have h_end : codeGridIdx code (j.1 + 1) = G + 2 * M + 2 := by
        dsimp only [codeGridIdx]
        simp only [hj1M, ↓reduceDIte]
      rw [h_end]
      dsimp only [rawIdx]
      split_ifs with h0
      · have hleG := hidx_r_le j.1 h0
        omega
      · have hsub : j.1 - (r + 1) + 1 < M := by omega
        omega
  refine ⟨code, hvalid, fun s ⟨hs0, hs_hi⟩ ↦ ?_⟩
  have htime_le_r : ∀ j ≤ r, codeGridTime ε β code j = floorGrid (ε ^ β) (tau f T_hor j) := by
    intro j hjr
    dsimp only [codeGridTime, floorGrid]
    rw [hcode_idx j (Nat.lt_of_le_of_lt hjr hrM)]
    dsimp only [rawIdx]
    simp [hjr]
  have htime_0 : codeGridTime ε β code 0 = 0 := by
    rw [htime_le_r 0 (Nat.zero_le r)]
    simp [floorGrid, tau]
  have htime_r1 : ε ^ (-α) < codeGridTime ε β code (r + 1) := by
    dsimp only [codeGridTime]
    have hidx_ge : G + 2 ≤ codeGridIdx code (r + 1) := by
      by_cases hr1M : r + 1 < M
      · rw [hcode_idx (r + 1) hr1M]
        dsimp only [rawIdx]
        have hnot : ¬ (r + 1 ≤ r) := by omega
        simp only [hnot, ↓reduceIte, Nat.sub_self, mul_zero, add_zero]
        omega
      · dsimp only [codeGridIdx]
        simp only [hr1M, ↓reduceDIte]
        omega
    have hidx_real : (G : ℝ) + 2 ≤ (codeGridIdx code (r + 1) : ℝ) := by
      exact_mod_cast hidx_ge
    nlinarith [show (0 : ℝ) < ε ^ β from hεβ, show (0 : ℝ) < ε ^ (-α) from hεα]
  let leSet : Finset ℕ := (Finset.range (r + 1)).filter fun j ↦ codeGridTime ε β code j ≤ s
  have hle_ne : leSet.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
    htime_0 ▸ hs0⟩⟩
  let m : ℕ := leSet.max' hle_ne
  have hm_mem := Finset.max'_mem leSet hle_ne
  have hm_le_r : m ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hm_mem).1)
  have hm_lo : codeGridTime ε β code m ≤ s := (Finset.mem_filter.mp hm_mem).2
  have hm_hi : s < codeGridTime ε β code (m + 1) := by
    by_cases hmr : m = r
    · rw [hmr]; exact hs_hi.trans_lt htime_r1
    · by_contra! hge
      have hm1_mem : m + 1 ∈ leSet :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hge⟩
      have := Finset.le_max' leSet (m + 1) hm1_mem
      omega
  have hcoded_eq : codedStepPath ε β code s = (valK f T_hor m : ℝ) := by
    have hvalid_fn : ∀ j : Fin M, codeGridIdx code j.1 + 1 < codeGridIdx code (j.1 + 1) := by
      simpa [validCodes] using hvalid
    have hmono_time : ∀ {a b : ℕ}, a ≤ b → b ≤ M →
        codeGridTime ε β code a ≤ codeGridTime ε β code b := by
      intro a b hab hbM
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · linarith [codeGridTime_strictMono (β := β) hε hvalid_fn hlt hbM, hεβ]
    have hsum_range : codedStepPath ε β code s =
        ∑ j ∈ Finset.range m, ((valK f T_hor (j + 1) : ℝ) - (valK f T_hor j : ℝ)) := by
      rw [codedStepPath]
      have hterm_eq : ∀ j : Fin M,
          (((code.1 j : ℕ) : ℝ) - 2) *
            (if codeGridTime ε β code (j.1 + 1) ≤ s then 1 else 0) =
          if j.1 < m then ((valK f T_hor (j.1 + 1) : ℝ) - (valK f T_hor j.1 : ℝ)) else 0 := by
        intro j
        have hbd := abs_valK_succ_sub_le_two hf hjump T_hor j.1
        rw [abs_le] at hbd
        have hcast : (((code.1 j : ℕ) : ℝ) - 2) =
            (valK f T_hor (j.1 + 1) : ℝ) - (valK f T_hor j.1 : ℝ) := by
          dsimp only [code]
          have hnn : (0 : ℤ) ≤ valK f T_hor (j.1 + 1) - valK f T_hor j.1 + 2 := by omega
          have htoNat : ((valK f T_hor (j.1 + 1) - valK f T_hor j.1 + 2).toNat : ℤ) =
              valK f T_hor (j.1 + 1) - valK f T_hor j.1 + 2 := Int.toNat_of_nonneg hnn
          have htoNat' : (((valK f T_hor (j.1 + 1) - valK f T_hor j.1 + 2).toNat : ℕ) : ℝ) =
              (valK f T_hor (j.1 + 1) : ℝ) - (valK f T_hor j.1 : ℝ) + 2 := by
            exact_mod_cast htoNat
          linarith
        by_cases hjm : j.1 < m
        · have hle_s : codeGridTime ε β code (j.1 + 1) ≤ s :=
            (hmono_time (Nat.succ_le_of_lt hjm) (hm_le_r.trans hrM.le)).trans hm_lo
          simp [hjm, hle_s, hcast]
        · have hnot_lt : ¬ (j.1 < m) := hjm
          have hge_m : m ≤ j.1 := Nat.le_of_not_lt hjm
          have hgt_s : ¬ (codeGridTime ε β code (j.1 + 1) ≤ s) := by
            refine not_le_of_gt (hm_hi.trans_le ?_)
            exact hmono_time (Nat.succ_le_succ hge_m) j.2
          simp [hnot_lt, hgt_s]
      simp_rw [hterm_eq]
      rw [← Finset.sum_filter]
      refine Finset.sum_nbij (fun j : Fin M ↦ j.1)
        (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
        (fun a _ b _ hab ↦ Fin.ext hab)
        (fun i hi ↦ ⟨⟨i, Nat.lt_of_lt_of_le (Finset.mem_range.mp hi) (hm_le_r.trans hrM.le)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hi⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hsum_range, Finset.sum_range_sub (fun k ↦ (valK f T_hor k : ℝ)) m,
      hK0, Int.cast_zero, sub_zero]
  rw [hcoded_eq]
  have hmM : m < M := hm_le_r.trans_lt hrM
  have hcm := hchain m hmM
  rw [htime_le_r m hm_le_r] at hm_lo
  by_cases hs_tau_m : s < tau f T_hor m
  · have hm_pos : 1 ≤ m := by
      by_contra! hm0
      have hm_eq0 : m = 0 := by omega
      rw [hm_eq0, tau] at hs_tau_m
      linarith
    have hcm1 := hchain (m - 1) (by omega)
    have hm1_succ : m - 1 + 1 = m := Nat.sub_add_cancel hm_pos
    have hcm1' := hcm1 (hm1_succ ▸ hr_le m hm_le_r)
    rw [hm1_succ] at hcm1'
    have h_gt_prev : tau f T_hor (m - 1) ≤ s := by linarith [hcm1'.2.1, hcm1'.2.2.1]
    have hs_lt_succ : s < tau f T_hor (m - 1 + 1) := hm1_succ.symm ▸ hs_tau_m
    have h1 : |f s - (valK f T_hor (m - 1) : ℝ)| ≤ 1 := abs_sub_valK_le_one h_gt_prev hs_lt_succ
    have h2 : |(valK f T_hor m : ℝ) - (valK f T_hor (m - 1) : ℝ)| ≤ 2 := by
      have := abs_valK_succ_sub_le_two hf hjump T_hor (m - 1)
      rw [hm1_succ] at this
      exact_mod_cast this
    have htri : |f s - (valK f T_hor m : ℝ)| ≤
        |f s - (valK f T_hor (m - 1) : ℝ)| +
        |(valK f T_hor (m - 1) : ℝ) - (valK f T_hor m : ℝ)| := by
      simpa [sub_add_sub_cancel] using abs_add_le (f s - (valK f T_hor (m - 1) : ℝ))
        ((valK f T_hor (m - 1) : ℝ) - (valK f T_hor m : ℝ))
    rw [abs_sub_comm (valK f T_hor (m - 1) : ℝ) (valK f T_hor m : ℝ)] at htri
    linarith
  · push Not at hs_tau_m
    have hs_lt_next : s < tau f T_hor (m + 1) := by
      by_cases hmr : m = r
      · rw [hmr]; linarith [hr_gt, hβ_le_α]
      · have hm1_le_r : m + 1 ≤ r := by omega
        rw [htime_le_r (m + 1) hm1_le_r] at hm_hi
        exact hm_hi.trans_le (hcm (hr_le (m + 1) hm1_le_r)).2.2.2.1
    exact (abs_sub_valK_le_one hs_tau_m hs_lt_next).trans (by norm_num)

private noncomputable def smallJumpNetConst (α β A : ℝ) : ℝ :=
  3 * (A + 1) * (α + β)

private lemma smallJumpNet_card_le [DecidableEq SkorokhodD01] {α β A ε : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hA : 0 < A)
    (hε : 0 < ε) (hε_small : ε ≤ 1 / 2)
    (h5 : (5 : ℝ) ≤ ε ^ (-(α + β)))
    (hCdom : (2 + 2 * (A + 1) + 3 : ℝ) ≤ ε ^ (-(α + β))) :
    let M : ℕ := ⌊A * ε ^ (-α)⌋₊ + 1
    let G : ℕ := ⌊2 * ε ^ (-α - β)⌋₊ + 1
    (((validCodes M G).image (rescaleStepD01 hε.le α β)).card : ℝ) ≤
      Real.exp (smallJumpNetConst α β A * ε ^ (-α) * |Real.log ε|) := by
  classical
  intro M G
  have hε1 : ε ≤ 1 := hε_small.trans (by norm_num)
  have hε_neg_α : 1 ≤ ε ^ (-α) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε hε1 (by linarith)
  have hε_neg_α_le : ε ^ (-α) ≤ ε ^ (-(α + β)) :=
    Real.rpow_le_rpow_of_exponent_ge hε hε1 (by linarith)
  have hpow_ge1 : 1 ≤ ε ^ (-(α + β)) := hε_neg_α.trans hε_neg_α_le
  have hAε : 0 ≤ A * ε ^ (-α) := by positivity
  have hM_le : (M : ℝ) ≤ (A + 1) * ε ^ (-α) := by
    have hfl : (⌊A * ε ^ (-α)⌋₊ : ℝ) ≤ A * ε ^ (-α) := Nat.floor_le hAε
    dsimp only [M]
    push_cast
    linarith
  have hG_le : (G : ℝ) ≤ 2 * ε ^ (-(α + β)) + 1 := by
    have hfl : (⌊2 * ε ^ (-α - β)⌋₊ : ℝ) ≤ 2 * ε ^ (-α - β) := Nat.floor_le (by positivity)
    have hpow_eq : ε ^ (-α - β) = ε ^ (-(α + β)) := by rw [sub_eq_add_neg, neg_add]
    dsimp only [G]
    push_cast
    linarith
  have hbase_le : (G + 2 * M + 2 : ℝ) ≤ (ε ^ (-(α + β))) ^ 2 := by
    calc (G + 2 * M + 2 : ℝ)
        ≤ (2 * ε ^ (-(α + β)) + 1) + 2 * ((A + 1) * ε ^ (-α)) + 2 := by linarith
      _ ≤ 2 * ε ^ (-(α + β)) + 2 * (A + 1) * ε ^ (-(α + β)) + 3 * ε ^ (-(α + β)) := by
          nlinarith
      _ = (2 + 2 * (A + 1) + 3) * ε ^ (-(α + β)) := by ring
      _ ≤ ε ^ (-(α + β)) * ε ^ (-(α + β)) :=
          mul_le_mul_of_nonneg_right hCdom (by positivity)
      _ = (ε ^ (-(α + β))) ^ 2 := (sq _).symm
  have hcard_nat : ((validCodes M G).image (rescaleStepD01 hε.le α β)).card ≤
      5 ^ M * (G + 2 * M + 2) ^ M :=
    Finset.card_image_le.trans (validCodes_card_le M G)
  have hcard_real : (((validCodes M G).image (rescaleStepD01 hε.le α β)).card : ℝ) ≤
      (ε ^ (-(α + β))) ^ (3 * M) := by
    have h1 : (((validCodes M G).image (rescaleStepD01 hε.le α β)).card : ℝ) ≤
        (5 : ℝ) ^ M * (G + 2 * M + 2 : ℝ) ^ M := by exact_mod_cast hcard_nat
    have h2 : (5 : ℝ) ^ M * (G + 2 * M + 2 : ℝ) ^ M ≤
        (ε ^ (-(α + β))) ^ M * ((ε ^ (-(α + β))) ^ 2) ^ M :=
      mul_le_mul (pow_le_pow_left₀ (by norm_num) h5 M)
        (pow_le_pow_left₀ (by positivity) hbase_le M) (by positivity) (by positivity)
    rw [← pow_mul, ← pow_add, show M + 2 * M = 3 * M by ring] at h2
    exact h1.trans h2
  have hpow_rpow : (ε ^ (-(α + β))) ^ (3 * M) = ε ^ (-(α + β) * ((3 * M : ℕ) : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le]
  have hlog_neg : Real.log ε < 0 := Real.log_neg hε (lt_of_le_of_lt hε_small (by norm_num))
  have habs_log : -Real.log ε = |Real.log ε| := by
    rw [abs_of_neg hlog_neg]
  rw [hpow_rpow, Real.rpow_def_of_pos hε] at hcard_real
  refine hcard_real.trans (Real.exp_le_exp.mpr ?_)
  have hexp_eq : Real.log ε * (-(α + β) * ((3 * M : ℕ) : ℝ)) =
      (α + β) * ((3 * M : ℕ) : ℝ) * |Real.log ε| := by
    rw [← habs_log]; ring
  rw [hexp_eq]
  have h3M : ((3 * M : ℕ) : ℝ) ≤ 3 * (A + 1) * ε ^ (-α) := by
    push_cast; linarith
  have habs_nn : 0 ≤ |Real.log ε| := abs_nonneg _
  have hαβ_pos : 0 < α + β := by linarith
  calc (α + β) * ((3 * M : ℕ) : ℝ) * |Real.log ε|
      ≤ (α + β) * (3 * (A + 1) * ε ^ (-α)) * |Real.log ε| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3M hαβ_pos.le) habs_nn
    _ = smallJumpNetConst α β A * ε ^ (-α) * |Real.log ε| := by
        dsimp only [smallJumpNetConst]; ring

/-- Lemma 4.2: on the event `E₁ ∩ E₂` where `τ_M > 2 * ε ^ (-α)` and
every step `τ_{j+1} - τ_j > 2 * ε ^ β`, the discretized trajectories lie in a finite net of
size at most `exp (K₂ * ε ^ (-α) * |log ε|)`, satisfy `ω(y, 2 * ε ^ (α + β)) ≤ 2 * ε`, and
approximate `ε * f (ε ^ (-α) * ·)` within `3 * ε` on `[0, 1]`. -/
theorem lemma_smallJump_discrete_net {α β A : ℝ} (hα : 0 < α) (hβ : 0 < β) (hA : 0 < A) :
    ∃ K₂ > 0, ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
      let M : ℕ := ⌊A * ε ^ (-α)⌋₊ + 1
      ∃ Y_tilde : Finset SkorokhodD01,
        Y_tilde.Nonempty ∧
        (Y_tilde.card : ℝ) ≤ Real.exp (K₂ * ε ^ (-α) * |Real.log ε|) ∧
        (∀ y ∈ Y_tilde, y.oscillation (2 * ε ^ (α + β)) ≤ 2 * ε) ∧
        ∀ (f : ℝ → ℝ), IsCadlag (fun t : ℝ≥0 ↦ f (t : ℝ)) → f 0 = 0 →
          (∀ t : ℝ, |pathJump f t| ≤ 1) →
          2 * ε ^ (-α) < tau f (2 * ε ^ (-α)) M →
          (∀ j < M, tau f (2 * ε ^ (-α)) (j + 1) ≤ 2 * ε ^ (-α) →
            2 * ε ^ β < tau f (2 * ε ^ (-α)) (j + 1) - tau f (2 * ε ^ (-α)) j) →
          ∃ y ∈ Y_tilde, ∀ t : I, |ε * f (ε ^ (-α) * (t : ℝ)) - y t| ≤ 3 * ε := by
  classical
  have hαβ : 0 < α + β := by linarith
  have htend : Tendsto (fun ε : ℝ ↦ ε ^ (-(α + β))) (𝓝[>] 0) atTop := by
    have hcomp : Tendsto (fun ε : ℝ ↦ (ε⁻¹) ^ (α + β)) (𝓝[>] 0) atTop :=
      (tendsto_rpow_atTop hαβ).comp tendsto_inv_nhdsGT_zero
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [Real.inv_rpow hε.le, ← Real.rpow_neg hε.le]
  let C_dom : ℝ := 2 + 2 * (A + 1) + 3
  obtain ⟨η, hη, hη_bd⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (htend.eventually (eventually_ge_atTop (max 5 C_dom)))
  refine ⟨smallJumpNetConst α β A, by dsimp only [smallJumpNetConst]; positivity,
    min (1 / 2) η, lt_min (by norm_num) hη, fun ε hε hε₀ ↦ ?_⟩
  intro M
  let G : ℕ := ⌊2 * ε ^ (-α - β)⌋₊ + 1
  have hε12 : ε ≤ 1 / 2 := hε₀.trans (min_le_left _ _)
  have hε1 : ε ≤ 1 := hε12.trans (by norm_num)
  have hεη : ε ≤ η := hε₀.trans (min_le_right _ _)
  have hpow_ge : max 5 C_dom ≤ ε ^ (-(α + β)) := hη_bd ⟨hε, hεη⟩
  have h5 : (5 : ℝ) ≤ ε ^ (-(α + β)) := (le_max_left _ _).trans hpow_ge
  have hCdom : C_dom ≤ ε ^ (-(α + β)) := (le_max_right _ _).trans hpow_ge
  refine ⟨(validCodes M G).image (rescaleStepD01 hε.le α β), ?_,
    smallJumpNet_card_le hα hβ hA hε hε12 h5 hCdom,
    fun y hy ↦ ?_,
    fun f hcad hf0 hjump hE1 hE2 ↦ ?_⟩
  · refine ⟨rescaleStepD01 hε.le α β
        (fun _ ↦ 0, fun j ↦ ⟨2 * j.1, by omega⟩), Finset.mem_image_of_mem _ ?_⟩
    classical
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ ?_⟩
    dsimp only [codeGridIdx]
    split_ifs <;> omega
  · rcases Finset.mem_image.mp hy with ⟨code, hcode, rfl⟩
    exact oscillation_rescaleStepD01_le hε rfl hcode
  · have hG_cond : 2 * ε ^ (-α) ≤ (G : ℝ) * ε ^ β := by
      have hfl : 2 * ε ^ (-α - β) ≤ (G : ℝ) := by
        dsimp only [G]; push_cast; exact (Nat.lt_floor_add_one _).le
      have hmul := mul_le_mul_of_nonneg_right hfl (Real.rpow_pos_of_pos hε β).le
      have hpow : 2 * ε ^ (-α - β) * ε ^ β = 2 * ε ^ (-α) := by
        rw [sub_eq_add_neg, Real.rpow_add hε]
        have hinv : ε ^ (-β) * ε ^ β = 1 := by
          rw [← Real.rpow_add hε, neg_add_cancel, Real.rpow_zero]
        calc 2 * (ε ^ (-α) * ε ^ (-β)) * ε ^ β
            = 2 * ε ^ (-α) * (ε ^ (-β) * ε ^ β) := by ring
          _ = 2 * ε ^ (-α) := by rw [hinv, mul_one]
      linarith
    obtain ⟨code, hcode, happrox⟩ :=
      codedStepPath_approx_of_events hcad hf0 hjump hε hε1 hα hβ (by omega) hE1 hE2 hG_cond
    refine ⟨rescaleStepD01 hε.le α β code, Finset.mem_image_of_mem _ hcode, fun t ↦ ?_⟩
    rw [rescaleStepD01_apply, ← mul_sub, abs_mul, abs_of_pos hε]
    have ht_mem : ε ^ (-α) * (t : ℝ) ∈ Icc (0 : ℝ) (ε ^ (-α)) :=
      ⟨mul_nonneg (Real.rpow_nonneg hε.le _) t.2.1,
       mul_le_of_le_one_right (Real.rpow_nonneg hε.le _) t.2.2⟩
    calc ε * |f (ε ^ (-α) * (t : ℝ)) - codedStepPath ε β code (ε ^ (-α) * (t : ℝ))|
        ≤ ε * 3 := mul_le_mul_of_nonneg_left (happrox _ ht_mem) hε.le
      _ = 3 * ε := mul_comm _ _

end CodedStepTrajectories

end

end Papers.arxiv_2605_28204
