module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mumtaz Hussain, David Simmons, "Well and
   badly approximable sets, and rapid winning", arXiv:2608.25349v2,
   https://arxiv.org/abs/2608.25349v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_25349.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Power-Law Gauges, Interval Packing, and Block Schedule for the Strong $\Psi$-Rapid Game

Analytical prerequisites for Section 2 of Mumtaz Hussain and David Simmons,
*Well and badly approximable sets, and rapid winning* (`arXiv:2608.25349`):
- **Power-law gauge**: `rpowGauge` ($\Psi_\omega(\rho) = \rho^\omega$) and positivity API.
- **Closed-ball packing in $\mathbb{R}$**: `packCount`, `packCenter`, `packBall`,
  `tendsto_deltaBeta_nhdsWithin_zero`, and `not_exists_disjoint_closedBalls_packCount_alpha0`.
- **Block schedule**: `isMicroRound`, `microEta`, and `modelRadius` alternating ordinary blocks
  ($\alpha_n = \alpha_0$) with microscopic rounds ($\alpha_n = \eta_j \rho_n^\omega$) to maintain
  $\Psi_\omega$-rapidity and logarithmic branching rate $\ge \Delta_\beta / (1 + \omega)$.

## Source correspondence

- Section 2 (`arXiv:2608.25349`): closed-ball packing and block-schedule logarithmic analysis in
  the proof of `\label{prop:dimension}`.

## Formalization notes

In `\label{prop:dimension}` (lines 328--331 and 358--360 of `arXiv:2608.25349`), the explicit
reply count inside $A_n$ is written as $m_\beta = \lfloor 1/(4\alpha_0\beta) \rfloor$ when
$0 < \beta < 1/(10\alpha_0)$. Since legal replies inside $A_n$ have radius $\ge \beta r(A_n)$, at
most $\lfloor 1/\beta \rfloor$ pairwise disjoint replies fit inside $A_n$; e.g. at
$\alpha_0 = 1/10$, $\beta = 1/20$, $\lfloor 1/(4\alpha_0\beta) \rfloor = 50$ disjoint balls of
radius $\ge 1/20$ cannot fit inside $[-1, 1]$ (`not_exists_disjoint_closedBalls_packCount_alpha0`).
Taking $\lfloor 1/(4\beta) \rfloor$ (`packCount β`) gives a separated packing inside $A_n$ while
preserving $\Delta_\beta \to 1$ as $\beta \to 0^+$ (`tendsto_deltaBeta_nhdsWithin_zero`).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2608_25349

/-! ### Power-Law Gauge -/

section RpowGauge

/-- The power-law rapid-game gauge $\Psi_\omega(\rho) = \rho^\omega$. -/
noncomputable def rpowGauge (ω ρ : ℝ) : ℝ :=
  ρ ^ ω

/-- Definitional equality unfolding `rpowGauge`. -/
theorem rpowGauge_def (ω ρ : ℝ) : rpowGauge ω ρ = ρ ^ ω := by rfl

/-- Evaluation formula for `rpowGauge`. -/
@[simp, grind =]
theorem rpowGauge_apply (ω ρ : ℝ) : rpowGauge ω ρ = ρ ^ ω := by rfl

/-- Positivity of `rpowGauge ω ρ` when `0 < ρ`. -/
theorem rpowGauge_pos (ω : ℝ) {ρ : ℝ} (hρ : 0 < ρ) : 0 < rpowGauge ω ρ := by
  rw [rpowGauge_def]; exact Real.rpow_pos_of_pos hρ ω

/-- Nonnegativity of `rpowGauge ω ρ` when `0 ≤ ρ`. -/
theorem rpowGauge_nonneg (ω : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) : 0 ≤ rpowGauge ω ρ := by
  rw [rpowGauge_def]; exact Real.rpow_nonneg hρ ω

end RpowGauge

/-! ### Closed-Ball Packing in $\mathbb{R}$ -/

section Packing

/-- Number $m_\beta = \lfloor 1 / (4 \beta) \rfloor$ of well-separated child subballs of radius
$\beta r'$ packed inside a closed interval of radius $r'$ in $\mathbb{R}$. -/
noncomputable def packCount (β : ℝ) : ℕ :=
  Nat.floor (1 / (4 * β))

/-- Definitional equality unfolding `packCount`. -/
theorem packCount_def (β : ℝ) : packCount β = Nat.floor (1 / (4 * β)) := by rfl

/-- When $0 < \beta \le 1/8$, at least $2$ child balls fit inside any interval. -/
theorem two_le_packCount {β : ℝ} (hβ0 : 0 < β) (hβ8 : β ≤ 1 / 8) : 2 ≤ packCount β := by
  rw [packCount_def, Nat.le_floor_iff (by positivity), le_div_iff₀ (by positivity)]
  norm_num; linarith

/-- The packed count satisfies $4 m \beta \le 1$ when $0 < \beta$. -/
theorem four_mul_packCount_mul_le {β : ℝ} (hβ0 : 0 < β) :
    4 * (packCount β : ℝ) * β ≤ 1 := by
  have hm : (packCount β : ℝ) ≤ 1 / (4 * β) := by
    rw [packCount_def]; exact Nat.floor_le (by positivity)
  linarith [(le_div_iff₀ (by positivity)).mp hm]

/-- Center of the $k$-th packed subball inside $B(y, r')$ on $\mathbb{R}$. -/
def packCenter (y r' β : ℝ) (m : ℕ) (k : Fin m) : ℝ :=
  y - r' + (4 * (k : ℝ) + 2) * β * r'

/-- Definitional equality unfolding `packCenter`. -/
theorem packCenter_def (y r' β : ℝ) (m : ℕ) (k : Fin m) :
    packCenter y r' β m k = y - r' + (4 * (k : ℝ) + 2) * β * r' := by rfl

/-- Evaluation formula for `packCenter`. -/
@[simp, grind =]
theorem packCenter_apply (y r' β : ℝ) (m : ℕ) (k : Fin m) :
    packCenter y r' β m k = y - r' + (4 * (k : ℝ) + 2) * β * r' := by rfl

/-- The $k$-th packed child `RapidBall ℝ` of radius $\beta r'$ inside $B(y, r')$. -/
def packBall (y r' β : ℝ) (m : ℕ) (k : Fin m) : RapidBall ℝ :=
  ⟨packCenter y r' β m k, β * r'⟩

/-- Definitional equality unfolding `packBall`. -/
theorem packBall_def (y r' β : ℝ) (m : ℕ) (k : Fin m) :
    packBall y r' β m k = ⟨packCenter y r' β m k, β * r'⟩ := by rfl

/-- Center of `packBall`. -/
@[simp, grind =]
theorem packBall_center (y r' β : ℝ) (m : ℕ) (k : Fin m) :
    (packBall y r' β m k).center = packCenter y r' β m k := by rfl

/-- Radius of `packBall`. -/
@[simp, grind =]
theorem packBall_radius (y r' β : ℝ) (m : ℕ) (k : Fin m) :
    (packBall y r' β m k).radius = β * r' := by rfl

/-- Every packed child ball lies inside the parent closed ball $B(y, r')$ when $0 < \beta$,
$4 m \beta \le 1$, and $0 \le r'$. -/
theorem packBall_toSet_subset {y r' β : ℝ} {m : ℕ} (hβ0 : 0 < β)
    (hm : 4 * (m : ℝ) * β ≤ 1) (hr' : 0 ≤ r') (k : Fin m) :
    (packBall y r' β m k).toSet ⊆ Metric.closedBall y r' := by
  intro x hx
  rw [RapidBall.mem_toSet_iff, packBall_center, packBall_radius, packCenter_apply,
    Real.dist_eq, abs_le] at hx
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k.val
  have hkm : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast k.isLt
  have hlow : 2 * β * r' ≤ (4 * (k : ℝ) + 2) * β * r' :=
    mul_le_mul_of_nonneg_right (by nlinarith) hr'
  have hhigh : (4 * (k : ℝ) + 4) * β * r' ≤ r' := by
    have h1 : (4 * (k : ℝ) + 4) * β ≤ 1 :=
      (by nlinarith : (4 * (k : ℝ) + 4) * β ≤ 4 * (m : ℝ) * β).trans hm
    nlinarith
  constructor <;> linarith

/-- Distinct packed child balls inside $B(y, r')$ are separated by at least $2 \beta r'$. -/
theorem packBall_sep {y r' β : ℝ} {m : ℕ} (hβ0 : 0 < β) (hr' : 0 ≤ r')
    {j k : Fin m} (hjk : j ≠ k) {x z : ℝ}
    (hx : x ∈ (packBall y r' β m j).toSet) (hz : z ∈ (packBall y r' β m k).toSet) :
    2 * β * r' ≤ |x - z| := by
  rw [RapidBall.mem_toSet_iff, packBall_center, packBall_radius, packCenter_apply,
    Real.dist_eq, abs_le] at hx hz
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjk) with hlt | hgt
  · have hstep : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
    have hgap : 4 * β * r' ≤ ((4 * (k : ℝ) + 2) * β - (4 * (j : ℝ) + 2) * β) * r' :=
      mul_le_mul_of_nonneg_right (by nlinarith) hr'
    calc 2 * β * r' ≤ z - x := by linarith
      _ ≤ |z - x| := le_abs_self _
      _ = |x - z| := abs_sub_comm z x
  · have hstep : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hgt
    have hgap : 4 * β * r' ≤ ((4 * (j : ℝ) + 2) * β - (4 * (k : ℝ) + 2) * β) * r' :=
      mul_le_mul_of_nonneg_right (by nlinarith) hr'
    exact (by linarith : 2 * β * r' ≤ x - z).trans (le_abs_self _)

/-- Distinct packed child balls inside $B(y, r')$ are pairwise disjoint whenever $0 < \beta$
and $0 < r'$. -/
theorem packBall_pairwise_disjoint {y r' β : ℝ} {m : ℕ} (hβ0 : 0 < β) (hr' : 0 < r') :
    Pairwise (fun j k : Fin m ↦ Disjoint (packBall y r' β m j).toSet
      (packBall y r' β m k).toSet) := by
  intro j k hjk
  rw [Set.disjoint_left]
  intro x hxj hxk
  have hsep := packBall_sep hβ0 hr'.le hjk hxj hxk
  rw [sub_self, abs_zero] at hsep
  linarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hβ0) hr']

/-- For any fixed $\alpha_0 > 0$, the repaired branching exponent
$\Delta_\beta = \frac{\log \lfloor 1/(4\beta) \rfloor}{\log(1/(\alpha_0\beta))}$ tends to $1$
as $\beta \to 0^+$. -/
theorem tendsto_deltaBeta_nhdsWithin_zero {α₀ : ℝ} (hα₀0 : 0 < α₀) :
    Tendsto (fun β : ℝ ↦ Real.log (packCount β : ℝ) / Real.log (1 / (α₀ * β)))
      (𝓝[>] 0) (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let M : ℝ := max |Real.log (α₀ / 8)| |Real.log (α₀ / 4)|
  let K : ℝ := max 1 ((M + 1) / ε)
  have hK1 : 1 ≤ K := le_max_left _ _
  have hKM : (M + 1) / ε ≤ K := le_max_right _ _
  let δ : ℝ := min (1 / 8) (Real.exp (-K) / α₀)
  have hδ0 : 0 < δ := lt_min (by norm_num) (div_pos (Real.exp_pos _) hα₀0)
  refine Filter.mem_of_superset (Ioo_mem_nhdsGT hδ0) fun β hβ ↦ ?_
  change dist (Real.log (packCount β : ℝ) / Real.log (1 / (α₀ * β))) 1 < ε
  have hβ0 : 0 < β := hβ.1
  have hβ8 : β ≤ 1 / 8 := hβ.2.le.trans (min_le_left _ _)
  have hinv_ge : Real.exp K ≤ 1 / (α₀ * β) := by
    have h1 : α₀ * β ≤ (Real.exp K)⁻¹ := by
      have := (le_div_iff₀ hα₀0).mp (hβ.2.le.trans (min_le_right _ _))
      rw [Real.exp_neg] at this; linarith
    rw [le_div_iff₀ (mul_pos hα₀0 hβ0)]
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos K).le
    rwa [mul_inv_cancel₀ (Real.exp_pos K).ne'] at h2
  have hlog_den_ge : K ≤ Real.log (1 / (α₀ * β)) :=
    (Real.log_exp K).symm.le.trans (Real.log_le_log (Real.exp_pos K) hinv_ge)
  have hlog_den_pos : 0 < Real.log (1 / (α₀ * β)) := by linarith
  have h8_le : 1 / (8 * β) ≤ (packCount β : ℝ) := by
    rw [packCount_def]
    have h1 := Nat.sub_one_lt_floor (1 / (4 * β))
    have h2 : 1 / (8 * β) ≤ 1 / (4 * β) - 1 := by
      rw [div_sub_one (by positivity : 4 * β ≠ 0),
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  have h_le4 : (packCount β : ℝ) ≤ 1 / (4 * β) := by
    rw [packCount_def]; exact Nat.floor_le (by positivity)
  have hpack_pos : (0 : ℝ) < (packCount β : ℝ) := lt_of_lt_of_le (by positivity) h8_le
  have hlog_lo : Real.log (α₀ / 8) + Real.log (1 / (α₀ * β)) ≤ Real.log (packCount β : ℝ) := by
    have hprod : 1 / (8 * β) = (α₀ / 8) * (1 / (α₀ * β)) := by field_simp [hα₀0.ne', hβ0.ne']
    rw [← Real.log_mul (by positivity) (by positivity), ← hprod]
    exact Real.log_le_log (by positivity) h8_le
  have hlog_hi : Real.log (packCount β : ℝ) ≤ Real.log (α₀ / 4) + Real.log (1 / (α₀ * β)) := by
    have hprod : 1 / (4 * β) = (α₀ / 4) * (1 / (α₀ * β)) := by field_simp [hα₀0.ne', hβ0.ne']
    rw [← Real.log_mul (by positivity) (by positivity), ← hprod]
    exact Real.log_le_log hpack_pos h_le4
  have hM_lt : M < ε * Real.log (1 / (α₀ * β)) := by
    have h1 : M + 1 ≤ ε * K := (div_le_iff₀' hε).mp hKM
    have h2 : ε * K ≤ ε * Real.log (1 / (α₀ * β)) := mul_le_mul_of_nonneg_left hlog_den_ge hε.le
    linarith
  have hdiff_lo : -(ε * Real.log (1 / (α₀ * β))) <
      Real.log (packCount β : ℝ) - Real.log (1 / (α₀ * β)) := by
    linarith [neg_abs_le (Real.log (α₀ / 8)), le_max_left |Real.log (α₀ / 8)| |Real.log (α₀ / 4)|]
  have hdiff_hi : Real.log (packCount β : ℝ) - Real.log (1 / (α₀ * β)) <
      ε * Real.log (1 / (α₀ * β)) := by
    linarith [le_abs_self (Real.log (α₀ / 4)),
      le_max_right |Real.log (α₀ / 8)| |Real.log (α₀ / 4)|]
  rw [Real.dist_eq, abs_lt]
  have hsub_eq : Real.log (packCount β : ℝ) / Real.log (1 / (α₀ * β)) - 1 =
      (Real.log (packCount β : ℝ) - Real.log (1 / (α₀ * β))) / Real.log (1 / (α₀ * β)) := by
    field_simp [hlog_den_pos.ne']
  rw [hsub_eq, lt_div_iff₀ hlog_den_pos, div_lt_iff₀ hlog_den_pos]
  exact ⟨by linarith, by linarith⟩

/-- Existence of a small scale $\beta \in (0, \min(\beta_0, 1/8)]$ making
$\frac{\log \lfloor 1/(4\beta) \rfloor}{\log(1/(\alpha_0\beta))} \ge 1 - \varepsilon$. -/
theorem exists_beta_deltaBeta_ge {α₀ β₀ ε : ℝ} (hα₀0 : 0 < α₀)
    (hβ₀ : 0 < β₀) (hε : 0 < ε) :
    ∃ β : ℝ, 0 < β ∧ β < β₀ ∧ β ≤ 1 / 8 ∧
      1 - ε ≤ Real.log (packCount β : ℝ) / Real.log (1 / (α₀ * β)) := by
  have hev : ∀ᶠ β : ℝ in 𝓝[>] 0,
      1 - ε < Real.log (packCount β : ℝ) / Real.log (1 / (α₀ * β)) :=
    (tendsto_deltaBeta_nhdsWithin_zero hα₀0).eventually (Ioi_mem_nhds (by linarith))
  have hpos : ∀ᶠ β : ℝ in 𝓝[>] 0, (0 : ℝ) < β := self_mem_nhdsWithin
  have hsmall : ∀ᶠ β : ℝ in 𝓝[>] 0, β < min β₀ (1 / 8) :=
    Filter.mem_of_superset (Ioo_mem_nhdsGT (lt_min hβ₀ (by norm_num : (0 : ℝ) < 1 / 8)))
      fun _ h ↦ h.2
  obtain ⟨β, hβ0, hβ_lt, hΔ⟩ := (hpos.and (hsmall.and hev)).exists
  exact ⟨β, hβ0, lt_of_lt_of_le hβ_lt (min_le_left _ _),
    (lt_of_lt_of_le hβ_lt (min_le_right _ _)).le, hΔ.le⟩

/-- Source-errata counterexample (`arXiv:2608.25349`, `\label{prop:dimension}`, lines 328--331 and
358--360): for $\alpha = 1/2$, $\alpha_0 = 1/10 \in (0, \alpha)$, and
$\beta = 1/20 \in (0, 1/(10\alpha_0))$, the stated count
$m = \lfloor 1/(4\alpha_0\beta) \rfloor = 50$ exceeds the Lebesgue-measure packing bound inside
$A = B(0, 1) = [-1, 1]$: no $50$ pairwise disjoint closed balls of radius $\ge \beta$ fit inside
$B(0, 1)$. -/
theorem not_exists_disjoint_closedBalls_packCount_alpha0 :
    let α₀ : ℝ := 1 / 10
    let β : ℝ := 1 / 20
    let m : ℕ := Nat.floor (1 / (4 * α₀ * β))
    m = 50 ∧
      ¬ ∃ B : Fin m → RapidBall ℝ,
          Pairwise (fun j k ↦ Disjoint (B j).toSet (B k).toSet) ∧
          ∀ k : Fin m, (B k).toSet ⊆ Metric.closedBall (0 : ℝ) 1 ∧ β ≤ (B k).radius := by
  intro α₀ β m
  have hm : m = 50 := by
    have hval : 1 / (4 * α₀ * β) = (50 : ℝ) := by norm_num [α₀, β]
    dsimp [m]; rw [hval]; exact Nat.floor_natCast 50
  refine ⟨hm, ?_⟩
  rintro ⟨B, hdisj, hsub⟩
  have hle : volume (⋃ k : Fin m, (B k).toSet) ≤ volume (Metric.closedBall (0 : ℝ) 1) :=
    measure_mono (Set.iUnion_subset fun k ↦ (hsub k).1)
  have hunion : volume (⋃ k : Fin m, (B k).toSet) = ∑ k : Fin m, volume (B k).toSet := by
    rw [measure_iUnion hdisj (fun k ↦ (B k).isClosed_toSet.measurableSet), tsum_fintype]
  have hsum : (m : ℝ≥0∞) * ENNReal.ofReal (2 * β) ≤ ∑ k : Fin m, volume (B k).toSet := by
    calc (m : ℝ≥0∞) * ENNReal.ofReal (2 * β)
        = ∑ _k : Fin m, ENNReal.ofReal (2 * β) := by simp
      _ ≤ ∑ k : Fin m, volume (B k).toSet := Finset.sum_le_sum fun k _ ↦ by
            rw [(B k).toSet_def, Real.volume_closedBall]
            exact ENNReal.ofReal_le_ofReal (by linarith [(hsub k).2])
  have htotal : ENNReal.ofReal 5 ≤ ENNReal.ofReal 2 := by
    have hlhs : (m : ℝ≥0∞) * ENNReal.ofReal (2 * β) = ENNReal.ofReal 5 := by
      rw [hm, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by norm_num)]; norm_num [β]
    have hrhs : volume (Metric.closedBall (0 : ℝ) 1) = ENNReal.ofReal 2 := by
      rw [Real.volume_closedBall]; norm_num
    rw [← hlhs, ← hrhs]
    exact hsum.trans (hunion ▸ hle)
  have h52 : (5 : ℝ) ≤ 2 :=
    (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 2)).mp htotal
  norm_num at h52

end Packing

/-! ### Block Schedule for Ordinary and Microscopic Rounds -/

section BlockSchedule

private structure BlockState where
  startIdx : ℕ
  rhoMin : ℝ

private noncomputable def BlockState.blockLen (β α₀ : ℝ) (m j : ℕ) (st : BlockState) : ℕ :=
  let h := Real.log (1 / (α₀ * β))
  let L := Real.log (m : ℝ)
  let rStart := -Real.log st.rhoMin
  max 1 (max (Nat.ceil (|rStart| / h + 1)) (Nat.ceil (L * ((j : ℝ) + 1) * |rStart| / h ^ 2)))

private noncomputable def BlockState.microIdx (β α₀ : ℝ) (m j : ℕ) (st : BlockState) : ℕ :=
  st.startIdx + st.blockLen β α₀ m j

private noncomputable def BlockState.rhoBeforeMicro (β α₀ : ℝ) (m j : ℕ) (st : BlockState) : ℝ :=
  (β * α₀) ^ st.blockLen β α₀ m j * st.rhoMin

private noncomputable def BlockState.rMicro (β α₀ : ℝ) (m j : ℕ) (st : BlockState) : ℝ :=
  -Real.log (st.rhoBeforeMicro β α₀ m j)

private noncomputable def BlockState.eta (ω β α₀ ρ₀ : ℝ) (m j : ℕ) (st : BlockState) : ℝ :=
  α₀ / (2 * (1 + (β ^ st.microIdx β α₀ m j * ρ₀) ^ ω)) *
    Real.exp (-Real.sqrt (st.rMicro β α₀ m j))

private noncomputable def nextBlockState (ω β α₀ ρ₀ : ℝ) (m j : ℕ) (st : BlockState) :
    BlockState :=
  ⟨st.microIdx β α₀ m j + 1,
    β * st.eta ω β α₀ ρ₀ m j * st.rhoBeforeMicro β α₀ m j ^ (1 + ω)⟩

private noncomputable def blockSeq (ω β α₀ ρ₀ : ℝ) (m : ℕ) : ℕ → BlockState
  | 0 => ⟨0, ρ₀⟩
  | j + 1 => nextBlockState ω β α₀ ρ₀ m j (blockSeq ω β α₀ ρ₀ m j)

private theorem blockState_blockLen_pos (β α₀ : ℝ) (m j : ℕ) (st : BlockState) :
    1 ≤ st.blockLen β α₀ m j := le_max_left _ _

private theorem blockSeq_startIdx_lt_succ (ω β α₀ ρ₀ : ℝ) (m j : ℕ) :
    (blockSeq ω β α₀ ρ₀ m j).startIdx < (blockSeq ω β α₀ ρ₀ m (j + 1)).startIdx := by
  dsimp [blockSeq, nextBlockState, BlockState.microIdx]
  have := blockState_blockLen_pos β α₀ m j (blockSeq ω β α₀ ρ₀ m j); omega

private theorem blockSeq_startIdx_strictMono (ω β α₀ ρ₀ : ℝ) (m : ℕ) :
    StrictMono (fun j ↦ (blockSeq ω β α₀ ρ₀ m j).startIdx) :=
  strictMono_nat_of_lt_succ (blockSeq_startIdx_lt_succ ω β α₀ ρ₀ m)

private theorem exists_lt_blockSeq_startIdx (ω β α₀ ρ₀ : ℝ) (m n : ℕ) :
    ∃ j : ℕ, n < (blockSeq ω β α₀ ρ₀ m (j + 1)).startIdx :=
  ⟨n, lt_of_lt_of_le (Nat.lt_succ_self n)
    ((blockSeq_startIdx_strictMono ω β α₀ ρ₀ m).id_le (n + 1))⟩

private theorem blockState_rMicro_pos {β α₀ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hα₀0 : 0 < α₀) (hα₀1 : α₀ < 1) {st : BlockState} (hrho : 0 < st.rhoMin) (m j : ℕ) :
    0 < st.rMicro β α₀ m j ∧
      st.rMicro β α₀ m j = -Real.log st.rhoMin +
        (st.blockLen β α₀ m j : ℝ) * Real.log (1 / (α₀ * β)) := by
  have hh : 0 < Real.log (1 / (α₀ * β)) :=
    Real.log_pos ((one_lt_div (mul_pos hα₀0 hβ0)).mpr (by nlinarith))
  have hlog_inv : Real.log (1 / (α₀ * β)) = -Real.log (β * α₀) := by
    rw [one_div, Real.log_inv, mul_comm α₀ β]
  have heq : st.rMicro β α₀ m j =
      -Real.log st.rhoMin + (st.blockLen β α₀ m j : ℝ) * Real.log (1 / (α₀ * β)) := by
    dsimp [BlockState.rMicro, BlockState.rhoBeforeMicro]
    rw [Real.log_mul (pow_pos (mul_pos hβ0 hα₀0) _).ne' hrho.ne', Real.log_pow, hlog_inv]; ring
  have hB_ge : |-Real.log st.rhoMin| / Real.log (1 / (α₀ * β)) + 1 ≤
      (st.blockLen β α₀ m j : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_left _ _).trans (le_max_right _ _))
  have hmul := (div_le_iff₀ hh).mp (by linarith :
    |-Real.log st.rhoMin| / Real.log (1 / (α₀ * β)) ≤ (st.blockLen β α₀ m j : ℝ) - 1)
  refine ⟨by linarith [neg_abs_le (-Real.log st.rhoMin)], heq⟩

private theorem blockSeq_rhoMin_pos {ω β α₀ ρ₀ : ℝ} (hβ0 : 0 < β) (hα₀0 : 0 < α₀)
    (hρ₀ : 0 < ρ₀) (m j : ℕ) : 0 < (blockSeq ω β α₀ ρ₀ m j).rhoMin := by
  induction j with
  | zero => exact hρ₀
  | succ j ih =>
    dsimp [blockSeq, nextBlockState, BlockState.eta, BlockState.rhoBeforeMicro]
    have h1 := Real.rpow_pos_of_pos
      (mul_pos (pow_pos hβ0 ((blockSeq ω β α₀ ρ₀ m j).microIdx β α₀ m j)) hρ₀) ω
    have h2 := mul_pos (pow_pos (mul_pos hβ0 hα₀0) ((blockSeq ω β α₀ ρ₀ m j).blockLen β α₀ m j)) ih
    exact mul_pos (mul_pos hβ0 (mul_pos (div_pos hα₀0 (by positivity)) (Real.exp_pos _)))
      (Real.rpow_pos_of_pos h2 _)

private theorem blockState_eta_pos {ω β α₀ ρ₀ : ℝ} (hβ0 : 0 < β) (hα₀0 : 0 < α₀)
    (hρ₀ : 0 < ρ₀) (m j : ℕ) (st : BlockState) : 0 < st.eta ω β α₀ ρ₀ m j := by
  dsimp [BlockState.eta]
  have h1 := Real.rpow_pos_of_pos (mul_pos (pow_pos hβ0 (st.microIdx β α₀ m j)) hρ₀) ω
  exact mul_pos (div_pos hα₀0 (by positivity)) (Real.exp_pos _)

private theorem blockState_eta_lt_half_alpha₀ {ω β α₀ ρ₀ : ℝ} (hβ0 : 0 < β)
    (hα₀0 : 0 < α₀) (hρ₀ : 0 < ρ₀) (m j : ℕ) (st : BlockState) :
    st.eta ω β α₀ ρ₀ m j < α₀ / 2 := by
  dsimp [BlockState.eta]
  have hpow := Real.rpow_pos_of_pos (mul_pos (pow_pos hβ0 (st.microIdx β α₀ m j)) hρ₀) ω
  have hdiv : α₀ / (2 * (1 + (β ^ st.microIdx β α₀ m j * ρ₀) ^ ω)) < α₀ / 2 :=
    div_lt_div_of_pos_left hα₀0 zero_lt_two (by linarith)
  have hexp : Real.exp (-Real.sqrt (st.rMicro β α₀ m j)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.sqrt_nonneg _))
  calc α₀ / (2 * (1 + (β ^ st.microIdx β α₀ m j * ρ₀) ^ ω)) *
        Real.exp (-Real.sqrt (st.rMicro β α₀ m j))
      ≤ α₀ / (2 * (1 + (β ^ st.microIdx β α₀ m j * ρ₀) ^ ω)) * 1 :=
        mul_le_mul_of_nonneg_left hexp (div_nonneg hα₀0.le (by positivity))
    _ < α₀ / 2 := by rwa [mul_one]

private theorem blockSeq_rhoBeforeMicro_lt_one {ω β α₀ ρ₀ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hα₀0 : 0 < α₀) (hα₀1 : α₀ < 1) (hρ₀ : 0 < ρ₀) (m j : ℕ) :
    (blockSeq ω β α₀ ρ₀ m j).rhoBeforeMicro β α₀ m j < 1 := by
  have hrM := (blockState_rMicro_pos hβ0 hβ1 hα₀0 hα₀1
    (blockSeq_rhoMin_pos (ω := ω) hβ0 hα₀0 hρ₀ m j) m j).1
  by_contra hge; push Not at hge
  dsimp [BlockState.rMicro] at hrM; linarith [Real.log_nonneg hge]

private theorem blockSeq_rhoMin_succ_le_rhoBeforeMicro {ω β α₀ ρ₀ : ℝ} (hω : 0 ≤ ω)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hα₀0 : 0 < α₀) (hα₀1 : α₀ < 1) (hρ₀ : 0 < ρ₀) (m j : ℕ) :
    (blockSeq ω β α₀ ρ₀ m (j + 1)).rhoMin ≤
      (blockSeq ω β α₀ ρ₀ m j).rhoBeforeMicro β α₀ m j := by
  set st := blockSeq ω β α₀ ρ₀ m j
  have hrb_pos : 0 < st.rhoBeforeMicro β α₀ m j :=
    mul_pos (pow_pos (mul_pos hβ0 hα₀0) _) (blockSeq_rhoMin_pos (ω := ω) hβ0 hα₀0 hρ₀ m j)
  have hrb_lt1 := blockSeq_rhoBeforeMicro_lt_one (ω := ω) hβ0 hβ1 hα₀0 hα₀1 hρ₀ m j
  have heta_pos := blockState_eta_pos (ω := ω) hβ0 hα₀0 hρ₀ m j st
  have heta_lt := blockState_eta_lt_half_alpha₀ (ω := ω) hβ0 hα₀0 hρ₀ m j st
  have hpow : st.rhoBeforeMicro β α₀ m j ^ (1 + ω) ≤ st.rhoBeforeMicro β α₀ m j := by
    rw [Real.rpow_add hrb_pos, Real.rpow_one]
    nlinarith [Real.rpow_le_one hrb_pos.le hrb_lt1.le hω]
  change β * st.eta ω β α₀ ρ₀ m j * st.rhoBeforeMicro β α₀ m j ^ (1 + ω) ≤
    st.rhoBeforeMicro β α₀ m j
  calc β * st.eta ω β α₀ ρ₀ m j * st.rhoBeforeMicro β α₀ m j ^ (1 + ω)
      ≤ 1 * st.rhoBeforeMicro β α₀ m j :=
        mul_le_mul (by nlinarith) hpow (Real.rpow_nonneg hrb_pos.le _) zero_le_one
    _ = st.rhoBeforeMicro β α₀ m j := one_mul _

private theorem blockSeq_neg_log_rhoMin_succ_pos {ω β α₀ ρ₀ : ℝ} (hω : 0 ≤ ω) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hα₀0 : 0 < α₀) (hα₀1 : α₀ < 1) (hρ₀ : 0 < ρ₀) (m j : ℕ) :
    0 < -Real.log (blockSeq ω β α₀ ρ₀ m (j + 1)).rhoMin := by
  have hlt1 := (blockSeq_rhoMin_succ_le_rhoBeforeMicro hω hβ0 hβ1 hα₀0 hα₀1 hρ₀ m j).trans_lt
    (blockSeq_rhoBeforeMicro_lt_one hβ0 hβ1 hα₀0 hα₀1 hρ₀ m j)
  linarith [Real.log_neg (blockSeq_rhoMin_pos (ω := ω) hβ0 hα₀0 hρ₀ m (j + 1)) hlt1]

private noncomputable def blockIdx (ω β α₀ ρ₀ : ℝ) (m n : ℕ) : ℕ := by
  classical exact Nat.find (exists_lt_blockSeq_startIdx ω β α₀ ρ₀ m n)

private theorem lt_blockSeq_startIdx_succ_blockIdx (ω β α₀ ρ₀ : ℝ) (m n : ℕ) :
    n < (blockSeq ω β α₀ ρ₀ m (blockIdx ω β α₀ ρ₀ m n + 1)).startIdx := by
  classical exact Nat.find_spec (exists_lt_blockSeq_startIdx ω β α₀ ρ₀ m n)

private theorem blockSeq_startIdx_blockIdx_le (ω β α₀ ρ₀ : ℝ) (m n : ℕ) :
    (blockSeq ω β α₀ ρ₀ m (blockIdx ω β α₀ ρ₀ m n)).startIdx ≤ n := by
  classical
  rcases hj_eq : blockIdx ω β α₀ ρ₀ m n with _ | k
  · simp [blockSeq]
  · by_contra hlt; push Not at hlt
    exact Nat.find_min (exists_lt_blockSeq_startIdx ω β α₀ ρ₀ m n)
      (by omega : k < blockIdx ω β α₀ ρ₀ m n) hlt

private theorem blockIdx_eq_of_mem {ω β α₀ ρ₀ : ℝ} {m n j : ℕ}
    (hlo : (blockSeq ω β α₀ ρ₀ m j).startIdx ≤ n)
    (hhi : n < (blockSeq ω β α₀ ρ₀ m (j + 1)).startIdx) :
    blockIdx ω β α₀ ρ₀ m n = j := by
  have hmono := blockSeq_startIdx_strictMono ω β α₀ ρ₀ m
  apply le_antisymm
  · by_contra hgt; push Not at hgt
    have := hmono.monotone (Nat.succ_le_of_lt hgt)
    linarith [blockSeq_startIdx_blockIdx_le ω β α₀ ρ₀ m n]
  · by_contra hlt; push Not at hlt
    have := hmono.monotone (Nat.succ_le_of_lt hlt)
    linarith [lt_blockSeq_startIdx_succ_blockIdx ω β α₀ ρ₀ m n]

private theorem blockIdx_zero (ω β α₀ ρ₀ : ℝ) (m : ℕ) :
    blockIdx ω β α₀ ρ₀ m 0 = 0 := by
  refine blockIdx_eq_of_mem (by simp [blockSeq]) ?_
  simpa [blockSeq] using blockSeq_startIdx_lt_succ ω β α₀ ρ₀ m 0

private theorem blockIdx_microIdx (ω β α₀ ρ₀ : ℝ) (m j : ℕ) :
    blockIdx ω β α₀ ρ₀ m ((blockSeq ω β α₀ ρ₀ m j).microIdx β α₀ m j) = j := by
  refine blockIdx_eq_of_mem (by dsimp [BlockState.microIdx]; omega) ?_
  change (blockSeq ω β α₀ ρ₀ m j).microIdx β α₀ m j <
    (blockSeq ω β α₀ ρ₀ m j).microIdx β α₀ m j + 1
  omega

/-- Indicator for whether round $n$ in the Cantor tree schedule is a microscopic round. -/
noncomputable def isMicroRound (ω β α₀ ρ₀ : ℝ) (m n : ℕ) : Bool :=
  decide (n = (blockSeq ω β α₀ ρ₀ m (blockIdx ω β α₀ ρ₀ m n)).microIdx β α₀ m
    (blockIdx ω β α₀ ρ₀ m n))

/-- The microscopic multiplier $\eta_j$ active during the block containing round $n$. -/
noncomputable def microEta (ω β α₀ ρ₀ : ℝ) (m n : ℕ) : ℝ :=
  (blockSeq ω β α₀ ρ₀ m (blockIdx ω β α₀ ρ₀ m n)).eta ω β α₀ ρ₀ m
    (blockIdx ω β α₀ ρ₀ m n)

/-- The model lower-bound radius sequence $\rho_n^{\mathrm{mod}}$ associated to the block
schedule. -/
noncomputable def modelRadius (ω β α₀ ρ₀ : ℝ) (m n : ℕ) : ℝ :=
  let j := blockIdx ω β α₀ ρ₀ m n
  let st := blockSeq ω β α₀ ρ₀ m j
  (β * α₀) ^ (n - st.startIdx) * st.rhoMin

/-- At round $0$, the model radius equals the initial radius $\rho_0$. -/
@[simp]
theorem modelRadius_zero (ω β α₀ ρ₀ : ℝ) (m : ℕ) :
    modelRadius ω β α₀ ρ₀ m 0 = ρ₀ := by
  simp [modelRadius, blockIdx_zero, blockSeq]

/-- Round $0$ is always an ordinary round. -/
@[simp]
theorem isMicroRound_zero (ω β α₀ ρ₀ : ℝ) (m : ℕ) :
    isMicroRound ω β α₀ ρ₀ m 0 = false := by
  have hpos := blockState_blockLen_pos β α₀ m 0 (blockSeq ω β α₀ ρ₀ m 0)
  rw [isMicroRound, decide_eq_false_iff_not, blockIdx_zero]
  change 0 ≠ (blockSeq ω β α₀ ρ₀ m 0).startIdx + (blockSeq ω β α₀ ρ₀ m 0).blockLen β α₀ m 0
  have hstart : (blockSeq ω β α₀ ρ₀ m 0).startIdx = 0 := rfl
  omega

/-- Positivity of `microEta` at every round. -/
theorem microEta_pos {ω β α₀ ρ₀ : ℝ} (hβ0 : 0 < β) (hα₀0 : 0 < α₀)
    (hρ₀ : 0 < ρ₀) (m n : ℕ) : 0 < microEta ω β α₀ ρ₀ m n :=
  blockState_eta_pos hβ0 hα₀0 hρ₀ m _ _

/-- Positivity of `modelRadius` at every round. -/
theorem modelRadius_pos {ω β α₀ ρ₀ : ℝ} (hβ0 : 0 < β) (hα₀0 : 0 < α₀)
    (hρ₀ : 0 < ρ₀) (m n : ℕ) : 0 < modelRadius ω β α₀ ρ₀ m n := by
  dsimp [modelRadius]
  exact mul_pos (pow_pos (mul_pos hβ0 hα₀0) _) (blockSeq_rhoMin_pos hβ0 hα₀0 hρ₀ m _)

/-- One-step recurrence for `modelRadius` across an ordinary round. -/
theorem modelRadius_step_ord {ω β α₀ ρ₀ : ℝ} {m n : ℕ}
    (hord : isMicroRound ω β α₀ ρ₀ m n = false) :
    modelRadius ω β α₀ ρ₀ m (n + 1) = β * α₀ * modelRadius ω β α₀ ρ₀ m n := by
  have hlo := blockSeq_startIdx_blockIdx_le ω β α₀ ρ₀ m n
  have hhi := lt_blockSeq_startIdx_succ_blockIdx ω β α₀ ρ₀ m n
  have hne : n ≠ (blockSeq ω β α₀ ρ₀ m (blockIdx ω β α₀ ρ₀ m n)).microIdx β α₀ m
      (blockIdx ω β α₀ ρ₀ m n) := by simpa [isMicroRound] using hord
  have hsucc : (blockSeq ω β α₀ ρ₀ m (blockIdx ω β α₀ ρ₀ m n + 1)).startIdx =
      (blockSeq ω β α₀ ρ₀ m (blockIdx ω β α₀ ρ₀ m n)).microIdx β α₀ m
        (blockIdx ω β α₀ ρ₀ m n) + 1 := rfl
  have hj1 : blockIdx ω β α₀ ρ₀ m (n + 1) = blockIdx ω β α₀ ρ₀ m n :=
    blockIdx_eq_of_mem (by omega) (by omega)
  have hsub : n + 1 - (blockSeq ω β α₀ ρ₀ m (blockIdx ω β α₀ ρ₀ m n)).startIdx =
      (n - (blockSeq ω β α₀ ρ₀ m (blockIdx ω β α₀ ρ₀ m n)).startIdx) + 1 := by omega
  dsimp [modelRadius]; rw [hj1, hsub, pow_succ']; ring

/-- One-step recurrence for `modelRadius` across a microscopic round. -/
theorem modelRadius_step_micro {ω β α₀ ρ₀ : ℝ} {m n : ℕ}
    (hmicro : isMicroRound ω β α₀ ρ₀ m n = true) :
    modelRadius ω β α₀ ρ₀ m (n + 1) =
      β * microEta ω β α₀ ρ₀ m n * modelRadius ω β α₀ ρ₀ m n ^ (1 + ω) := by
  have heq : n = (blockSeq ω β α₀ ρ₀ m (blockIdx ω β α₀ ρ₀ m n)).microIdx β α₀ m
      (blockIdx ω β α₀ ρ₀ m n) := by simpa [isMicroRound] using hmicro
  have hj1 : blockIdx ω β α₀ ρ₀ m (n + 1) = blockIdx ω β α₀ ρ₀ m n + 1 := by
    refine blockIdx_eq_of_mem ?_ ?_
    · change (blockSeq ω β α₀ ρ₀ m (blockIdx ω β α₀ ρ₀ m n)).microIdx β α₀ m
        (blockIdx ω β α₀ ρ₀ m n) + 1 ≤ n + 1; omega
    · have hlt := blockSeq_startIdx_lt_succ ω β α₀ ρ₀ m (blockIdx ω β α₀ ρ₀ m n + 1)
      have hstart : (blockSeq ω β α₀ ρ₀ m (blockIdx ω β α₀ ρ₀ m n + 1)).startIdx =
          (blockSeq ω β α₀ ρ₀ m (blockIdx ω β α₀ ρ₀ m n)).microIdx β α₀ m
            (blockIdx ω β α₀ ρ₀ m n) + 1 := rfl
      omega
  have hsub : n - (blockSeq ω β α₀ ρ₀ m (blockIdx ω β α₀ ρ₀ m n)).startIdx =
      (blockSeq ω β α₀ ρ₀ m (blockIdx ω β α₀ ρ₀ m n)).blockLen β α₀ m
        (blockIdx ω β α₀ ρ₀ m n) := by dsimp [BlockState.microIdx] at heq; omega
  have hstart1 : (blockSeq ω β α₀ ρ₀ m (blockIdx ω β α₀ ρ₀ m n + 1)).startIdx = n + 1 := by
    change (blockSeq ω β α₀ ρ₀ m (blockIdx ω β α₀ ρ₀ m n)).microIdx β α₀ m
      (blockIdx ω β α₀ ρ₀ m n) + 1 = n + 1; omega
  dsimp [modelRadius, microEta]
  rw [hj1, hstart1, Nat.sub_self, pow_zero, one_mul, hsub]; rfl

/-- `modelRadius` is strictly decreasing in the round index $n$. -/
theorem modelRadius_strictAnti {ω β α₀ ρ₀ : ℝ} (hω : 0 ≤ ω) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hα₀0 : 0 < α₀) (hα₀1 : α₀ < 1) (hρ₀ : 0 < ρ₀) (m : ℕ) :
    StrictAnti (modelRadius ω β α₀ ρ₀ m) := by
  refine strictAnti_nat_of_succ_lt fun n ↦ ?_
  have hrn : 0 < modelRadius ω β α₀ ρ₀ m n := modelRadius_pos hβ0 hα₀0 hρ₀ m n
  cases hm : isMicroRound ω β α₀ ρ₀ m n with
  | false => rw [modelRadius_step_ord hm]; nlinarith [show β * α₀ < 1 by nlinarith]
  | true =>
    rw [modelRadius_step_micro hm]
    set j := blockIdx ω β α₀ ρ₀ m n
    have heq : n = (blockSeq ω β α₀ ρ₀ m j).microIdx β α₀ m j := by
      simpa [isMicroRound, j] using hm
    have hsub : n - (blockSeq ω β α₀ ρ₀ m j).startIdx =
        (blockSeq ω β α₀ ρ₀ m j).blockLen β α₀ m j := by dsimp [BlockState.microIdx] at heq; omega
    have hrn_eq : modelRadius ω β α₀ ρ₀ m n =
        (blockSeq ω β α₀ ρ₀ m j).rhoBeforeMicro β α₀ m j := by
      dsimp [modelRadius, BlockState.rhoBeforeMicro]; rw [hsub]
    have hrn_lt1 : modelRadius ω β α₀ ρ₀ m n < 1 :=
      hrn_eq ▸ blockSeq_rhoBeforeMicro_lt_one hβ0 hβ1 hα₀0 hα₀1 hρ₀ m j
    have heta1 : microEta ω β α₀ ρ₀ m n < α₀ / 2 :=
      blockState_eta_lt_half_alpha₀ hβ0 hα₀0 hρ₀ m j _
    have heta0 : 0 < microEta ω β α₀ ρ₀ m n := microEta_pos hβ0 hα₀0 hρ₀ m n
    have hcoeff : β * microEta ω β α₀ ρ₀ m n * modelRadius ω β α₀ ρ₀ m n ^ ω < 1 := by
      have h1 : β * microEta ω β α₀ ρ₀ m n < 1 := by nlinarith
      nlinarith [Real.rpow_pos_of_pos hrn ω, Real.rpow_le_one hrn.le hrn_lt1.le hω]
    rw [Real.rpow_add hrn, Real.rpow_one]; nlinarith

/-- At any microscopic round $n$, the announced contraction $\eta_j \rho^\omega$ is strictly
below $\alpha$ whenever $0 \le \rho \le \beta^n \rho_0$. -/
theorem microEta_rpow_lt_alpha {ω β α α₀ ρ₀ ρ : ℝ} (hω : 0 ≤ ω) (hβ0 : 0 < β)
    (hα₀0 : 0 < α₀) (hα₀α : α₀ < α) (hρ₀ : 0 < ρ₀) (hρ : 0 ≤ ρ) (m n : ℕ)
    (hρ_ub : ρ ≤ β ^ n * ρ₀) (hmicro : isMicroRound ω β α₀ ρ₀ m n = true) :
    microEta ω β α₀ ρ₀ m n * ρ ^ ω < α := by
  set j := blockIdx ω β α₀ ρ₀ m n
  set st := blockSeq ω β α₀ ρ₀ m j
  have heq : n = st.microIdx β α₀ m j := by simpa [isMicroRound, j, st] using hmicro
  have hrpow_le : ρ ^ ω ≤ (β ^ st.microIdx β α₀ m j * ρ₀) ^ ω := by
    rw [← heq]; exact Real.rpow_le_rpow hρ hρ_ub hω
  have hpow_pos : 0 < (β ^ st.microIdx β α₀ m j * ρ₀) ^ ω :=
    Real.rpow_pos_of_pos (mul_pos (pow_pos hβ0 _) hρ₀) ω
  have hden_pos : 0 < 2 * (1 + (β ^ st.microIdx β α₀ m j * ρ₀) ^ ω) := by linarith
  have hexp : Real.exp (-Real.sqrt (st.rMicro β α₀ m j)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.sqrt_nonneg _))
  have h0 : 0 < microEta ω β α₀ ρ₀ m n := microEta_pos hβ0 hα₀0 hρ₀ m n
  have heta_eq : microEta ω β α₀ ρ₀ m n = st.eta ω β α₀ ρ₀ m j := rfl
  calc microEta ω β α₀ ρ₀ m n * ρ ^ ω
      ≤ microEta ω β α₀ ρ₀ m n * (1 + (β ^ st.microIdx β α₀ m j * ρ₀) ^ ω) :=
        mul_le_mul_of_nonneg_left (by linarith) h0.le
    _ = (α₀ / 2) * Real.exp (-Real.sqrt (st.rMicro β α₀ m j)) := by
        rw [heta_eq]; dsimp [BlockState.eta]; field_simp [hden_pos.ne']
    _ ≤ (α₀ / 2) * 1 := mul_le_mul_of_nonneg_left hexp (by positivity)
    _ < α := by linarith

private theorem tendsto_rMicro_atTop {ω β α₀ ρ₀ : ℝ} (hω : 0 ≤ ω) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hα₀0 : 0 < α₀) (hα₀1 : α₀ < 1) (hρ₀ : 0 < ρ₀) (m : ℕ) :
    Tendsto (fun j ↦ (blockSeq ω β α₀ ρ₀ m j).rMicro β α₀ m j) atTop atTop := by
  have hh : 0 < Real.log (1 / (α₀ * β)) :=
    Real.log_pos ((one_lt_div (mul_pos hα₀0 hβ0)).mpr (by nlinarith))
  have hstep : ∀ j : ℕ,
      (blockSeq ω β α₀ ρ₀ m j).rMicro β α₀ m j + Real.log (1 / (α₀ * β)) ≤
        (blockSeq ω β α₀ ρ₀ m (j + 1)).rMicro β α₀ m (j + 1) := fun j ↦ by
    have hrst1 := blockSeq_rhoMin_pos (ω := ω) hβ0 hα₀0 hρ₀ m (j + 1)
    have hrM1 := (blockState_rMicro_pos hβ0 hβ1 hα₀0 hα₀1 hrst1 m (j + 1)).2
    have hB1 : (1 : ℝ) ≤ ((blockSeq ω β α₀ ρ₀ m (j + 1)).blockLen β α₀ m (j + 1) : ℝ) := by
      exact_mod_cast blockState_blockLen_pos β α₀ m (j + 1) _
    have hlog_le : (blockSeq ω β α₀ ρ₀ m j).rMicro β α₀ m j ≤
        -Real.log (blockSeq ω β α₀ ρ₀ m (j + 1)).rhoMin :=
      neg_le_neg (Real.log_le_log hrst1
        (blockSeq_rhoMin_succ_le_rhoBeforeMicro hω hβ0 hβ1 hα₀0 hα₀1 hρ₀ m j))
    nlinarith
  have hlin : ∀ j : ℕ,
      (blockSeq ω β α₀ ρ₀ m 0).rMicro β α₀ m 0 + (j : ℝ) * Real.log (1 / (α₀ * β)) ≤
        (blockSeq ω β α₀ ρ₀ m j).rMicro β α₀ m j := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih => push_cast; linarith [hstep j]
  exact tendsto_atTop_mono hlin
    (tendsto_atTop_add_const_left atTop _ (tendsto_natCast_atTop_atTop.atTop_mul_const hh))

private theorem tendsto_microEta_blockSeq {ω β α₀ ρ₀ : ℝ} (hω : 0 ≤ ω) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hα₀0 : 0 < α₀) (hα₀1 : α₀ < 1) (hρ₀ : 0 < ρ₀) (m : ℕ) :
    Tendsto (fun j ↦ (blockSeq ω β α₀ ρ₀ m j).eta ω β α₀ ρ₀ m j) atTop (𝓝 0) := by
  have hexp : Tendsto (fun j ↦ Real.exp (-Real.sqrt ((blockSeq ω β α₀ ρ₀ m j).rMicro β α₀ m j)))
      atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (Real.tendsto_sqrt_atTop.comp (tendsto_rMicro_atTop hω hβ0 hβ1 hα₀0 hα₀1 hρ₀ m)))
  refine squeeze_zero (fun j ↦ (blockState_eta_pos hβ0 hα₀0 hρ₀ m j _).le) (fun j ↦ ?_)
    (by simpa using hexp.const_mul (α₀ / 2))
  dsimp [BlockState.eta]
  have h1 := Real.rpow_pos_of_pos
    (mul_pos (pow_pos hβ0 ((blockSeq ω β α₀ ρ₀ m j).microIdx β α₀ m j)) hρ₀) ω
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left hα₀0.le zero_lt_two (by linarith)) (Real.exp_pos _).le

/-- Microscopic rounds occur arbitrarily late with arbitrarily small multiplier $\eta_j$. -/
theorem frequently_isMicroRound_and_microEta_lt {ω β α₀ ρ₀ ε : ℝ} (hω : 0 ≤ ω)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hα₀0 : 0 < α₀) (hα₀1 : α₀ < 1) (hρ₀ : 0 < ρ₀)
    (hε : 0 < ε) (m N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧ isMicroRound ω β α₀ ρ₀ m n = true ∧
      microEta ω β α₀ ρ₀ m n < ε := by
  obtain ⟨J, hJ⟩ := eventually_atTop.mp
    ((tendsto_microEta_blockSeq hω hβ0 hβ1 hα₀0 hα₀1 hρ₀ m).eventually
      (Metric.ball_mem_nhds 0 hε))
  set j := max N J
  set n := (blockSeq ω β α₀ ρ₀ m j).microIdx β α₀ m j
  refine ⟨n, ?_, ?_, by simp [isMicroRound, n, blockIdx_microIdx], ?_⟩
  · have h1 : N ≤ j := le_max_left N J
    have h2 : j ≤ (blockSeq ω β α₀ ρ₀ m j).startIdx :=
      (blockSeq_startIdx_strictMono ω β α₀ ρ₀ m).id_le j
    dsimp [n, BlockState.microIdx]; omega
  · have := blockState_blockLen_pos β α₀ m j (blockSeq ω β α₀ ρ₀ m j)
    dsimp [n, BlockState.microIdx]; omega
  · have hη_eq : microEta ω β α₀ ρ₀ m n = (blockSeq ω β α₀ ρ₀ m j).eta ω β α₀ ρ₀ m j := by
      simp [microEta, n, blockIdx_microIdx]
    rw [hη_eq]
    have hb := hJ j (le_max_right N J)
    rwa [Real.dist_eq, sub_zero, abs_of_pos (blockState_eta_pos hβ0 hα₀0 hρ₀ m j _)] at hb

private theorem rate_at_microIdx {ω β α₀ ρ₀ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hα₀0 : 0 < α₀) (hα₀1 : α₀ < 1) (hρ₀ : 0 < ρ₀) {m : ℕ} (hm : 2 ≤ m) (j : ℕ) :
    Real.log (m : ℝ) / Real.log (1 / (α₀ * β)) - 1 / ((j : ℝ) + 1) ≤
      ((blockSeq ω β α₀ ρ₀ m j).microIdx β α₀ m j : ℝ) * Real.log (m : ℝ) /
        (blockSeq ω β α₀ ρ₀ m j).rMicro β α₀ m j := by
  set st := blockSeq ω β α₀ ρ₀ m j
  set h := Real.log (1 / (α₀ * β))
  set L := Real.log (m : ℝ)
  set rStart := -Real.log st.rhoMin
  have hh : 0 < h := Real.log_pos ((one_lt_div (mul_pos hα₀0 hβ0)).mpr (by nlinarith))
  have hL : 0 < L := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  obtain ⟨hrM_pos, hrM_eq⟩ := blockState_rMicro_pos hβ0 hβ1 hα₀0 hα₀1
    (blockSeq_rhoMin_pos (ω := ω) hβ0 hα₀0 hρ₀ m j) m j
  have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hB_mul : L * ((j : ℝ) + 1) * |rStart| ≤ (st.blockLen β α₀ m j : ℝ) * h ^ 2 := by
    refine (div_le_iff₀ (sq_pos_of_pos hh)).mp ((Nat.le_ceil _).trans ?_)
    have hnat : Nat.ceil (L * ((j : ℝ) + 1) * |rStart| / h ^ 2) ≤ st.blockLen β α₀ m j :=
      (le_max_right _ _).trans (le_max_right _ _)
    exact_mod_cast hnat
  have hn_cast : (st.microIdx β α₀ m j : ℝ) = (st.startIdx : ℝ) + (st.blockLen β α₀ m j : ℝ) := by
    dsimp [BlockState.microIdx]; push_cast; ring
  have hmain : (L * ((j : ℝ) + 1) - h) * st.rMicro β α₀ m j ≤
      (st.microIdx β α₀ m j : ℝ) * L * (((j : ℝ) + 1) * h) := by
    have hrM_eq' : st.rMicro β α₀ m j = rStart + (st.blockLen β α₀ m j : ℝ) * h := hrM_eq
    rw [hrM_eq', hn_cast]
    have h1 : L * ((j : ℝ) + 1) * rStart ≤ (st.blockLen β α₀ m j : ℝ) * h ^ 2 :=
      (mul_le_mul_of_nonneg_left (le_abs_self rStart) (by positivity)).trans hB_mul
    have h2 : 0 ≤ (st.startIdx : ℝ) * L * (((j : ℝ) + 1) * h) := by positivity
    have h3 : 0 ≤ h * (rStart + (st.blockLen β α₀ m j : ℝ) * h) :=
      mul_nonneg hh.le (hrM_eq' ▸ hrM_pos.le)
    by_cases hr0 : 0 ≤ rStart
    · nlinarith [mul_nonneg hh.le hr0]
    · push Not at hr0; nlinarith [mul_pos hL hj1]
  rw [div_sub_div _ _ hh.ne' hj1.ne', div_le_div_iff₀ (mul_pos hh hj1) hrM_pos]; linarith

private theorem rate_after_microIdx {ω β α₀ ρ₀ : ℝ} (hω : 0 ≤ ω) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hα₀0 : 0 < α₀) (hα₀1 : α₀ < 1) (hρ₀ : 0 < ρ₀) {m : ℕ} (hm : 2 ≤ m)
    {s : ℝ} (hs : s < (Real.log (m : ℝ) / Real.log (1 / (α₀ * β))) / (1 + ω)) :
    ∃ J : ℕ, ∀ j ≥ J,
      s ≤ ((blockSeq ω β α₀ ρ₀ m (j + 1)).startIdx : ℝ) * Real.log (m : ℝ) /
        (-Real.log (blockSeq ω β α₀ ρ₀ m (j + 1)).rhoMin) := by
  set h := Real.log (1 / (α₀ * β))
  set L := Real.log (m : ℝ)
  set Δ := L / h
  have hh : 0 < h := Real.log_pos ((one_lt_div (mul_pos hα₀0 hβ0)).mpr (by nlinarith))
  have hL : 0 < L := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have h1ω : 0 < 1 + ω := by linarith
  have hrM_top := tendsto_rMicro_atTop hω hβ0 hβ1 hα₀0 hα₀1 hρ₀ m
  have hsqrt_div : Tendsto
      (fun j ↦ Real.sqrt ((blockSeq ω β α₀ ρ₀ m j).rMicro β α₀ m j) /
        (blockSeq ω β α₀ ρ₀ m j).rMicro β α₀ m j) atTop (𝓝 0) := by
    refine (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hrM_top)).congr' ?_
    filter_upwards [hrM_top.eventually (eventually_gt_atTop 0)] with j hj
    set x := (blockSeq ω β α₀ ρ₀ m j).rMicro β α₀ m j
    symm; rw [div_eq_iff hj.ne']
    calc Real.sqrt x = (Real.sqrt x)⁻¹ * (Real.sqrt x * Real.sqrt x) := by
          rw [inv_mul_cancel_left₀ (Real.sqrt_pos.mpr hj).ne']
      _ = (Real.sqrt x)⁻¹ * x := by rw [Real.mul_self_sqrt hj.le]
  let C₀ : ℝ := Real.log (1 / β) + Real.log (2 * (1 + max 1 (ρ₀ ^ ω)) / α₀)
  have herr_lim : Tendsto
      (fun j ↦ (C₀ + Real.sqrt ((blockSeq ω β α₀ ρ₀ m j).rMicro β α₀ m j)) /
        (blockSeq ω β α₀ ρ₀ m j).rMicro β α₀ m j) atTop (𝓝 0) := by
    simpa [add_div] using (tendsto_const_nhds.div_atTop hrM_top).add hsqrt_div
  have hnum_lim : Tendsto (fun j : ℕ ↦ Δ - 1 / ((j : ℝ) + 1)) atTop (𝓝 Δ) := by
    simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hden_lim : Tendsto
      (fun j : ℕ ↦ (1 + ω) + (C₀ + Real.sqrt ((blockSeq ω β α₀ ρ₀ m j).rMicro β α₀ m j)) /
        (blockSeq ω β α₀ ρ₀ m j).rMicro β α₀ m j) atTop (𝓝 (1 + ω)) := by
    simpa using tendsto_const_nhds.add herr_lim
  obtain ⟨J, hJ⟩ := eventually_atTop.mp
    ((hnum_lim.div hden_lim h1ω.ne').eventually (Ioi_mem_nhds hs))
  refine ⟨J, fun j hj ↦ ?_⟩
  set st := blockSeq ω β α₀ ρ₀ m j
  have hrst := blockSeq_rhoMin_pos (ω := ω) hβ0 hα₀0 hρ₀ m j
  have hrM_pos := (blockState_rMicro_pos hβ0 hβ1 hα₀0 hα₀1 hrst m j).1
  have hrb_pos : 0 < st.rhoBeforeMicro β α₀ m j := mul_pos (pow_pos (mul_pos hβ0 hα₀0) _) hrst
  have heta_pos := blockState_eta_pos (ω := ω) hβ0 hα₀0 hρ₀ m j st
  have hpow_ub : (β ^ st.microIdx β α₀ m j * ρ₀) ^ ω ≤ max 1 (ρ₀ ^ ω) := by
    have hβpow : β ^ st.microIdx β α₀ m j ≤ 1 := pow_le_one₀ hβ0.le hβ1.le
    have hbase : β ^ st.microIdx β α₀ m j * ρ₀ ≤ max 1 ρ₀ := by
      rcases le_total 1 ρ₀ with h1ρ | hρ1
      · exact (mul_le_mul_of_nonneg_right hβpow hρ₀.le).trans
          (by rw [one_mul]; exact le_max_right _ _)
      · exact (mul_le_mul hβpow hρ1 hρ₀.le zero_le_one).trans (by norm_num)
    calc (β ^ st.microIdx β α₀ m j * ρ₀) ^ ω
        ≤ (max 1 ρ₀) ^ ω := Real.rpow_le_rpow (by positivity) hbase hω
      _ ≤ max 1 (ρ₀ ^ ω) := by
          rcases le_total 1 ρ₀ with h1ρ | hρ1
          · rw [max_eq_right h1ρ]; exact le_max_right _ _
          · rw [max_eq_left hρ1, Real.one_rpow]; exact le_max_left _ _
  have hlog_eta : -Real.log (β * st.eta ω β α₀ ρ₀ m j) ≤ C₀ + Real.sqrt (st.rMicro β α₀ m j) := by
    have h1 : β * st.eta ω β α₀ ρ₀ m j =
        β * ((2 * (1 + (β ^ st.microIdx β α₀ m j * ρ₀) ^ ω) / α₀)⁻¹ *
          Real.exp (-Real.sqrt (st.rMicro β α₀ m j))) := by
      dsimp [BlockState.eta]; field_simp [hβ0.ne', hα₀0.ne']
    rw [h1, Real.log_mul hβ0.ne' (by positivity),
      Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_inv, Real.log_exp]
    have hlog_le : Real.log (2 * (1 + (β ^ st.microIdx β α₀ m j * ρ₀) ^ ω) / α₀) ≤
        Real.log (2 * (1 + max 1 (ρ₀ ^ ω)) / α₀) :=
      Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith) hα₀0.le)
    have hC0 : C₀ = -Real.log β + Real.log (2 * (1 + max 1 (ρ₀ ^ ω)) / α₀) := by
      dsimp [C₀]; rw [one_div, Real.log_inv]
    linarith
  have hr1_ub : -Real.log (blockSeq ω β α₀ ρ₀ m (j + 1)).rhoMin ≤
      (1 + ω) * st.rMicro β α₀ m j + (C₀ + Real.sqrt (st.rMicro β α₀ m j)) := by
    have hrho1 : (blockSeq ω β α₀ ρ₀ m (j + 1)).rhoMin =
        β * st.eta ω β α₀ ρ₀ m j * st.rhoBeforeMicro β α₀ m j ^ (1 + ω) := rfl
    rw [hrho1, Real.log_mul (mul_pos hβ0 heta_pos).ne' (Real.rpow_pos_of_pos hrb_pos _).ne',
      Real.log_rpow hrb_pos]
    have hrM_def : st.rMicro β α₀ m j = -Real.log (st.rhoBeforeMicro β α₀ m j) := rfl
    rw [hrM_def] at hlog_eta ⊢; linarith
  have hr1_pos := blockSeq_neg_log_rhoMin_succ_pos hω hβ0 hβ1 hα₀0 hα₀1 hρ₀ m j
  have hden_pos : 0 < (1 + ω) + (C₀ + Real.sqrt (st.rMicro β α₀ m j)) / st.rMicro β α₀ m j := by
    have : 0 < ((1 + ω) * st.rMicro β α₀ m j + (C₀ + Real.sqrt (st.rMicro β α₀ m j))) /
        st.rMicro β α₀ m j := div_pos (by linarith) hrM_pos
    rwa [add_div, mul_div_cancel_right₀ _ hrM_pos.ne'] at this
  have hn1 : (st.microIdx β α₀ m j : ℝ) * L ≤
      ((blockSeq ω β α₀ ρ₀ m (j + 1)).startIdx : ℝ) * L :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.le_succ _ :
      st.microIdx β α₀ m j ≤ (blockSeq ω β α₀ ρ₀ m (j + 1)).startIdx)) hL.le
  calc s ≤ (Δ - 1 / ((j : ℝ) + 1)) /
          ((1 + ω) + (C₀ + Real.sqrt (st.rMicro β α₀ m j)) / st.rMicro β α₀ m j) := (hJ j hj).le
    _ ≤ ((st.microIdx β α₀ m j : ℝ) * L / st.rMicro β α₀ m j) /
          ((1 + ω) + (C₀ + Real.sqrt (st.rMicro β α₀ m j)) / st.rMicro β α₀ m j) :=
        div_le_div_of_nonneg_right (rate_at_microIdx hβ0 hβ1 hα₀0 hα₀1 hρ₀ hm j) hden_pos.le
    _ = (st.microIdx β α₀ m j : ℝ) * L /
          ((1 + ω) * st.rMicro β α₀ m j + (C₀ + Real.sqrt (st.rMicro β α₀ m j))) := by
        rw [div_div, mul_add, mul_comm (st.rMicro β α₀ m j) (1 + ω),
          mul_div_cancel₀ _ hrM_pos.ne']
    _ ≤ ((blockSeq ω β α₀ ρ₀ m (j + 1)).startIdx : ℝ) * L /
          (-Real.log (blockSeq ω β α₀ ρ₀ m (j + 1)).rhoMin) :=
        div_le_div₀ (by positivity) hn1 hr1_pos hr1_ub

/-- Eventual Frostman exponent bound along the model radius sequence: for every
$s < \frac{\log m / \log(1/(\alpha_0\beta))}{1 + \omega}$, eventually
$m^{-n} \le (\rho_n^{\mathrm{mod}})^s$. -/
theorem eventually_inv_pow_le_modelRadius_rpow {ω β α₀ ρ₀ : ℝ} (hω : 0 ≤ ω)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hα₀0 : 0 < α₀) (hα₀1 : α₀ < 1) (hρ₀ : 0 < ρ₀)
    {m : ℕ} (hm : 2 ≤ m) {s : ℝ}
    (hs : s < (Real.log (m : ℝ) / Real.log (1 / (α₀ * β))) / (1 + ω)) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n ≥ N₀, ((m : ℝ)⁻¹) ^ n ≤ modelRadius ω β α₀ ρ₀ m n ^ s := by
  obtain ⟨J, hJ⟩ := rate_after_microIdx hω hβ0 hβ1 hα₀0 hα₀1 hρ₀ hm hs
  refine ⟨max 1 (blockSeq ω β α₀ ρ₀ m (J + 1)).startIdx, le_max_left _ _, fun n hn ↦ ?_⟩
  have hn_start : (blockSeq ω β α₀ ρ₀ m (J + 1)).startIdx ≤ n := (le_max_right _ _).trans hn
  have hj_ge : J + 1 ≤ blockIdx ω β α₀ ρ₀ m n := by
    by_contra hlt; push Not at hlt
    have hlt2 := lt_blockSeq_startIdx_succ_blockIdx ω β α₀ ρ₀ m n
    have hmono := (blockSeq_startIdx_strictMono ω β α₀ ρ₀ m).monotone
      (show blockIdx ω β α₀ ρ₀ m n + 1 ≤ J + 1 by omega)
    linarith
  obtain ⟨j₀, hj_eq⟩ : ∃ j₀, blockIdx ω β α₀ ρ₀ m n = j₀ + 1 :=
    ⟨blockIdx ω β α₀ ρ₀ m n - 1, by omega⟩
  set h := Real.log (1 / (α₀ * β))
  set L := Real.log (m : ℝ)
  have hh : 0 < h := Real.log_pos ((one_lt_div (mul_pos hα₀0 hβ0)).mpr (by nlinarith))
  have hL : 0 < L := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have hs_le_Δ : s ≤ L / h :=
    hs.le.trans (div_le_self (div_nonneg hL.le hh.le) (by linarith))
  have hrst := blockSeq_rhoMin_pos (ω := ω) hβ0 hα₀0 hρ₀ m (blockIdx ω β α₀ ρ₀ m n)
  have hlo := blockSeq_startIdx_blockIdx_le ω β α₀ ρ₀ m n
  set t : ℝ := ((n - (blockSeq ω β α₀ ρ₀ m (blockIdx ω β α₀ ρ₀ m n)).startIdx : ℕ) : ℝ)
  have hn_eq : (n : ℝ) =
      ((blockSeq ω β α₀ ρ₀ m (blockIdx ω β α₀ ρ₀ m n)).startIdx : ℝ) + t := by
    dsimp [t]; rw [Nat.cast_sub hlo]; ring
  have hlog_inv : -Real.log (β * α₀) = h := by
    dsimp [h]; rw [one_div, Real.log_inv, mul_comm α₀ β]
  have hrn_pos := modelRadius_pos (ω := ω) hβ0 hα₀0 hρ₀ m n
  have hlog_rn : -Real.log (modelRadius ω β α₀ ρ₀ m n) =
      -Real.log (blockSeq ω β α₀ ρ₀ m (blockIdx ω β α₀ ρ₀ m n)).rhoMin + t * h := by
    dsimp [modelRadius, t]
    rw [Real.log_mul (pow_pos (mul_pos hβ0 hα₀0) _).ne' hrst.ne', Real.log_pow,
      show Real.log (β * α₀) = -h by linarith]
    ring
  have hr1_pos : 0 < -Real.log (blockSeq ω β α₀ ρ₀ m (blockIdx ω β α₀ ρ₀ m n)).rhoMin := by
    rw [hj_eq]; exact blockSeq_neg_log_rhoMin_succ_pos hω hβ0 hβ1 hα₀0 hα₀1 hρ₀ m j₀
  have hs_mul_start :
      s * (-Real.log (blockSeq ω β α₀ ρ₀ m (blockIdx ω β α₀ ρ₀ m n)).rhoMin) ≤
        ((blockSeq ω β α₀ ρ₀ m (blockIdx ω β α₀ ρ₀ m n)).startIdx : ℝ) * L := by
    rw [hj_eq] at hr1_pos ⊢; exact (le_div_iff₀ hr1_pos).mp (hJ j₀ (by omega))
  have hs_mul_t : s * (t * h) ≤ t * L := by
    nlinarith [(le_div_iff₀ hh).mp hs_le_Δ, show 0 ≤ t from Nat.cast_nonneg _]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  rw [← Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos hrn_pos s),
    Real.log_pow, Real.log_inv, Real.log_rpow hrn_pos]
  linarith [show s * (-Real.log (modelRadius ω β α₀ ρ₀ m n)) ≤ (n : ℝ) * L by
    rw [hlog_rn, hn_eq]; linarith]

end BlockSchedule

end Papers.arxiv_2608_25349
