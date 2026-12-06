module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Bagagiolo, Andrea Corli, Stefan
   Moreti, Massimiliano D. Rosini, "One-way pressure-independent valves with hysteresis and
   chattering", arXiv:2610.18242 (v1), https://arxiv.org/abs/2610.18242. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_18242.CoupledSolutions
public import Papers.arxiv_2610_18242.ValveSolver
public import Papers.arxiv_2610_18242.IncoherenceMinimization

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Function
import Mathlib.Data.EReal.Operations
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Coherence Characterization and Chattering Analysis for the Hysteretic Valve

Theorem 5.1 (`\label{t:coherence}`, `\label{e:incodom1}`, `\label{e:incodom2}`), decomposition
sets (`\label{e:CH123}`), Remark 5.2 (`\label{r:PorcupineTree}`), and Remark 5.3
(`arXiv:2610.18242v1`, Section 5), under standard Lean axioms.

## Source correspondence

* `arXiv:2610.18242v1`, Section 5 (`\label{s:main}`): Theorem 5.1 (`\label{t:coherence}`,
  `\label{e:incodom}`, `\label{e:incodom1}`, `\label{e:incodom2}`), `\label{e:CH123}`,
  L1475–1593, Remark 5.2 (`\label{r:PorcupineTree}`, L1596–1604), and Remark 5.3 (L1606–1619).
-/

public section
noncomputable section
namespace Papers.arxiv_2610_18242
open MeasureTheory Set Filter Topology
open scoped Topology

/-! ### Section 1: 1-Lax Curve Reversibility and Zero-Flow Endpoint Ordering -/

/-- Reversibility of 1-Lax graphs on $\Omega$:
$v \in \mathsf{FL}_1^u \iff u \in \mathsf{BL}_1^v$. -/
theorem forwardLaxGraph_one_iff_backwardLaxGraph_one {a : ℝ} {u v : ℝ × ℝ}
    (hu : u ∈ stateDomain) (hv : v ∈ stateDomain) :
    v ∈ forwardLaxGraph a 1 u ↔ u ∈ backwardLaxGraph a 1 v := by
  have hu' := mem_stateDomain_iff.mp hu; have hv' := mem_stateDomain_iff.mp hv
  simp only [mem_forwardLaxGraph_iff, mem_backwardLaxGraph_iff, hv', hu', true_and]
  rcases lt_trichotomy v.1 u.1 with hlt | heq | hgt
  · rw [forwardLaxCurve_one, ite_eq_left hlt.le, backwardLaxCurve_one, ite_eq_right hlt.not_gt,
      rarefactionCurve_def, rarefactionCurve_def, pow_one, velocity_def, velocity_def,
      show Real.log (v.1 / u.1) = -Real.log (u.1 / v.1) by rw [← Real.log_inv, inv_div]]
    constructor <;> intro h <;> [have d := congrArg (· / v.1) h; have d := congrArg (· / u.1) h]
      <;> field_simp [hu'.ne', hv'.ne'] at d ⊢ <;> linarith
  · simp [heq, forwardLaxCurve_eq_self hu, backwardLaxCurve_one, rarefactionCurve_def,
      hu'.ne', velocity_def, eq_comm]
  · rw [forwardLaxCurve_one, ite_eq_right hgt.not_ge, backwardLaxCurve_one, ite_eq_left hgt,
      shockCurve_def, shockCurve_def, pow_one, velocity_def, velocity_def]
    constructor <;> intro h <;> [have d := congrArg (· / v.1) h; have d := congrArg (· / u.1) h]
      <;> field_simp [hu'.ne', hv'.ne'] at d ⊢ <;> linarith

/-- The zero-momentum backward 1-Lax curve $r \mapsto \mathcal{BL}_1^{(r, 0)}(\rho)$ is
strictly increasing on $(0, +\infty)$ for $a > 0$ and $\rho > 0$. -/
theorem strictMonoOn_backwardLaxCurve_one_zero {a ρ : ℝ} (ha : 0 < a) (hρ : 0 < ρ) :
    StrictMonoOn (fun r ↦ backwardLaxCurve a 1 (r, 0) ρ) (Ioi 0) := by
  have hIoc : StrictMonoOn (fun r ↦ backwardLaxCurve a 1 (r, 0) ρ) (Ioc 0 ρ) := by
    intro r₁ hr₁ r₂ hr₂ hlt; dsimp only
    rw [backwardLaxCurve_one, ite_eq_right hr₁.2.not_gt, backwardLaxCurve_one,
      ite_eq_right hr₂.2.not_gt, rarefactionCurve_def, rarefactionCurve_def]
    simp only [velocity_mk, zero_div, zero_add, pow_one, neg_mul, one_mul,
      show Real.log (ρ / r₁) = -Real.log (r₁ / ρ) by rw [← Real.log_inv, inv_div],
      show Real.log (ρ / r₂) = -Real.log (r₂ / ρ) by rw [← Real.log_inv, inv_div]]
    have := Real.log_lt_log (div_pos hr₁.1 hρ) (div_lt_div_of_pos_right hlt hρ)
    nlinarith [mul_pos ha hρ]
  have hIci : StrictMonoOn (fun r ↦ backwardLaxCurve a 1 (r, 0) ρ) (Ici ρ) := by
    have heq : ∀ r ∈ Ici ρ,
        backwardLaxCurve a 1 (r, 0) ρ = a * ρ * (Real.sqrt (r / ρ) - Real.sqrt (ρ / r)) := by
      intro r hr; rcases (Set.mem_Ici.mp hr).eq_or_lt with rfl | hgt
      · rw [backwardLaxCurve_eq_self (mem_stateDomain_iff.mpr hρ), div_self hρ.ne', sub_self,
          mul_zero]
      · rw [backwardLaxCurve_one, ite_eq_left hgt, shockCurve_def]
        simp only [velocity_mk, zero_div, zero_add, pow_one, neg_mul, one_mul]; ring
    intro r₁ hr₁ r₂ hr₂ hlt; dsimp only; rw [heq r₁ hr₁, heq r₂ hr₂]
    have h1 := Real.sqrt_lt_sqrt (div_pos (hρ.trans_le hr₁) hρ).le (div_lt_div_of_pos_right hlt hρ)
    have h2 := Real.sqrt_lt_sqrt (div_pos hρ (hρ.trans_le (hr₁.trans hlt.le))).le
      (div_lt_div_of_pos_left hρ (hρ.trans_le hr₁) hlt)
    nlinarith [mul_pos ha hρ]
  intro x hx y hy hxy
  rcases le_or_gt y ρ with hy_le | hy_gt
  · exact hIoc ⟨hx, hxy.le.trans hy_le⟩ ⟨hy, hy_le⟩ hxy
  · rcases lt_trichotomy x ρ with hx_lt | rfl | hx_gt
    · exact (hIoc ⟨hx, hx_lt.le⟩ ⟨hρ, le_rfl⟩ hx_lt).trans (hIci le_rfl hy_gt.le hy_gt)
    · exact hIci le_rfl hy_gt.le hy_gt
    · exact hIci hx_gt.le (hx_gt.le.trans hxy.le) hxy

/-- Demand value at $\hat{u}(0, u_\ell)$:
$\overline{Q}(\hat{u}(0, u_\ell)) = a \hat{\rho}(0, u_\ell) / e$. -/
theorem demandFlow_hatState_zero_eq {a : ℝ} (ha : 0 < a) (uL : ℝ × ℝ) :
    demandFlow a (hatState a 0 uL) = a * hatRho a 0 uL / Real.exp 1 := by
  rw [demandFlow_of_lt (by rw [velocity_hatState_zero]; exact ha), subsonicDemand_def, hatState_fst,
    velocity_hatState_zero, zero_div, Real.exp_zero, mul_one]

/-- Demand ordering at $\hat{u}(0, u_\ell)$ relative to $q_*^+$ via $\rho_{*0}^+$,
$\mathcal{BL}_1^{u_{*0}^+}$, and $\bigcup_{r > \rho_{*0}^+} \mathsf{BL}_1^{(r, 0)}$. -/
theorem qStarPlus_lt_demandFlow_hatState_zero_iff {a qStarPlus : ℝ}
    (ha : 0 < a) (hq : 0 < qStarPlus) {uL : ℝ × ℝ} (huL : uL ∈ stateDomain) :
    (qStarPlus < demandFlow a (hatState a 0 uL) ↔
        uStarZeroPlusRho a qStarPlus < hatRho a 0 uL) ∧
      (qStarPlus < demandFlow a (hatState a 0 uL) ↔
        backwardLaxCurve a 1 (uStarZeroPlus a qStarPlus) uL.1 < uL.2) ∧
      (qStarPlus < demandFlow a (hatState a 0 uL) ↔
        ∃ r ∈ Ioi (uStarZeroPlusRho a qStarPlus), uL ∈ backwardLaxGraph a 1 (r, 0)) := by
  have h1 : qStarPlus < demandFlow a (hatState a 0 uL) ↔
      uStarZeroPlusRho a qStarPlus < hatRho a 0 uL := by
    rw [demandFlow_hatState_zero_eq ha uL, uStarZeroPlusRho_eq ha hq,
      lt_div_iff₀ (Real.exp_pos 1), div_lt_iff₀ ha, mul_comm a, mul_comm qStarPlus]
  have h0_pos : 0 < uStarZeroPlusRho a qStarPlus := by rw [uStarZeroPlusRho_eq ha hq]; positivity
  have hhat_pos := hatRho_pos ha huL (maxFlowQ_pos ha huL).le
  have huL_bl : uL ∈ backwardLaxGraph a 1 (hatRho a 0 uL, 0) :=
    (forwardLaxGraph_one_iff_backwardLaxGraph_one huL (mem_stateDomain_iff.mpr hhat_pos)).mp
      ((Prod.ext (hatState_fst _ _ _) (hatState_snd _ _ _) : hatState a 0 uL = (_, 0)) ▸
        hatState_mem_forwardLaxGraph ha huL (maxFlowQ_pos ha huL).le)
  have h2 : uStarZeroPlusRho a qStarPlus < hatRho a 0 uL ↔
      backwardLaxCurve a 1 (uStarZeroPlus a qStarPlus) uL.1 < uL.2 := by
    rw [show uStarZeroPlus a qStarPlus = (uStarZeroPlusRho a qStarPlus, 0) from
      Prod.ext (uStarZeroPlus_fst _ _) (uStarZeroPlus_snd _ _),
      ((mem_backwardLaxGraph_iff _ _ _ _).mp huL_bl).2]
    exact ((strictMonoOn_backwardLaxCurve_one_zero ha (mem_stateDomain_iff.mp huL)).lt_iff_lt
      h0_pos hhat_pos).symm
  have h3 : uStarZeroPlusRho a qStarPlus < hatRho a 0 uL ↔
      ∃ r ∈ Ioi (uStarZeroPlusRho a qStarPlus), uL ∈ backwardLaxGraph a 1 (r, 0) :=
    ⟨fun hlt ↦ ⟨hatRho a 0 uL, hlt, huL_bl⟩, fun ⟨r, hr_gt, hr_bl⟩ ↦
      (mem_Ioi.mp hr_gt).trans_le ((hatRho_isGreatest ha huL (maxFlowQ_pos ha huL).le).2
        ⟨h0_pos.trans (mem_Ioi.mp hr_gt), ((mem_forwardLaxGraph_iff _ _ _ _).mp
          ((forwardLaxGraph_one_iff_backwardLaxGraph_one huL
            (mem_stateDomain_iff.mpr (h0_pos.trans (mem_Ioi.mp hr_gt)))).mpr hr_bl)).2.symm⟩)⟩
  exact ⟨h1, h1.trans h2, h1.trans h3⟩

/-! ### Section 2: Theorem 5.1 (`t:coherence`) — Equivalence (`e:incodom1`) -/

private lemma couplingLeftTrace_zero_eq {a : ℝ} (ha : 0 < a) {uL : ℝ × ℝ}
    (huL : uL ∈ stateDomain) : couplingLeftTrace a 0 uL = hatState a 0 uL := by
  rw [couplingLeftTrace_def]; refine ite_eq_right_iff.mpr fun ⟨hv, hq⟩ ↦ ?_
  have _ := mem_stateDomain_iff.mp huL
  rw [velocity_def, ← hq, zero_div] at hv; exact absurd hv ha.not_gt

private lemma demandFlow_ge_of_mode_one {a qStarMinus qStarPlus : ℝ}
    (hle : qStarMinus ≤ qStarPlus) {u : ℝ × ℝ} {h₀ : ℝ}
    (hm : valveCouplingMode a qStarMinus qStarPlus u h₀ = 1) :
    qStarMinus ≤ demandFlow a u := by
  by_contra! hlt
  linarith [(valveCouplingMode_eq_zero_iff hle u h₀).mpr (Or.inl hlt), hm]

private lemma valveCouplingMode_one_of_le {a qStarMinus qStarPlus : ℝ} {u : ℝ × ℝ}
    (h : qStarMinus ≤ demandFlow a u) : valveCouplingMode a qStarMinus qStarPlus u 1 = 1 := by
  rw [valveCouplingMode_def]
  split_ifs with hIcc hgt <;> [rfl; rfl; exact absurd ⟨h, not_lt.mp hgt⟩ hIcc]

private lemma demandFlow_couplingLeftTrace_of_mode_one {a qStarMinus qStar qStarPlus : ℝ}
    (ha : 0 < a) (hq : 0 < qStar) (hq1 : qStarMinus ≤ qStar) (hq2 : qStar ≤ qStarPlus)
    {uL : ℝ × ℝ} (huL : uL ∈ stateDomain) {h₀ : ℝ} (hh₀ : h₀ ∈ valveModes)
    (hm : valveCouplingMode a qStarMinus qStarPlus uL h₀ = 1) :
    let qc := valveCouplingFlow a qStarMinus qStar qStarPlus uL h₀
    let ucm := couplingLeftTrace a qc uL
    qc = min qStar (demandFlow a uL) ∧ qStarMinus ≤ demandFlow a ucm ∧
      ucm.2 = min qStar (demandFlow a ucm) := by
  intro qc ucm
  have hqc_eq : qc = min qStar (demandFlow a uL) := by
    dsimp [qc]; rw [valveCouplingFlow_def, hm, one_mul]
  have hQ_ge := demandFlow_ge_of_mode_one (hq1.trans hq2) hm
  have hucm_dom := couplingLeftTrace_mem_stateDomain ha huL (valveCouplingFlow_mem_Icc_demandFlow
    (qStarMinus := qStarMinus) (qStarPlus := qStarPlus) ha hq.le huL hh₀)
  refine ⟨hqc_eq, ((couplingLeftTrace_snd a qc uL).trans hqc_eq ▸ le_min hq1 hQ_ge).trans
    (snd_le_demandFlow ha hucm_dom), ?_⟩
  rcases le_or_gt qStar (demandFlow a uL) with hle | hgt
  · have hq_eq : ucm.2 = qStar := by rw [couplingLeftTrace_snd, hqc_eq, min_eq_left hle]
    rw [hq_eq, eq_comm, min_eq_left (hq_eq ▸ snd_le_demandFlow ha hucm_dom)]
  · have hqc_Q : qc = demandFlow a uL := hqc_eq.trans (min_eq_right hgt.le)
    have hdemand_eq : demandFlow a ucm = demandFlow a uL := by
      by_cases hv : a < velocity uL
      · have hucm_eq : ucm = uL := by
          dsimp [ucm]; rw [couplingLeftTrace_def]
          exact ite_eq_left ⟨hv, hqc_Q.trans (demandFlow_of_ge hv.le)⟩
        rw [hucm_eq]
      · have hle := not_lt.mp hv; have hbar := demandFlow_eq_maxFlowQ_of_le ha huL hle
        have hucm_eq : ucm = maxFlowState a uL := by
          dsimp [ucm]; rw [couplingLeftTrace_def, hqc_Q, hbar,
            ite_eq_right_iff.mpr fun h ↦ absurd h.1 hv]
          exact Prod.ext (by rw [hatState_fst, maxFlowState_fst,
              (hatRho_eq_maxFlowRho_iff ha huL le_rfl).mpr rfl])
            (by rw [hatState_snd, maxFlowState_snd])
        rw [hucm_eq, demandFlow_of_ge (velocity_maxFlowState_of_le ha huL hle).ge,
          maxFlowState_snd, hbar]
    rw [couplingLeftTrace_snd, hqc_Q, hdemand_eq, min_eq_right hgt.le]

/-- Theorem 5.1 (`\label{t:coherence}`): the valve c-Riemann solver is coherent at
$(u_\ell, u_r, h_o)$ iff $q_{\mathrm{c}}^0(u_\ell, h_o) \neq 0$ or
$\overline{Q}(\hat{u}(0, u_\ell)) \le q_*^+$. -/
theorem isCoherentAt_valve_iff {a qStarMinus qStar qStarPlus : ℝ}
    (ha : 0 < a) (hq : 0 < qStar) (hq1 : qStarMinus ≤ qStar) (hq2 : qStar ≤ qStarPlus)
    {uL uR : ℝ × ℝ} (huL : uL ∈ stateDomain) (huR : uR ∈ stateDomain)
    {h₀ : ℝ} (hh₀ : h₀ ∈ valveModes) :
    IsCoherentAt a (valveCouplingFunction a qStarMinus qStar qStarPlus) uL uR h₀ ↔
      (valveCouplingFlow a qStarMinus qStar qStarPlus uL h₀ = 0 →
        demandFlow a (hatState a 0 uL) ≤ qStarPlus) := by
  have hC := isCouplingFunction_valveCouplingFunction (qStarMinus := qStarMinus)
    (qStarPlus := qStarPlus) ha hq.le
  obtain ⟨_, hmDom, _, hpDom, hqEq, _, hMode, _⟩ := isCouplingFunction_props hC huL huR hh₀
  have hmode_eq : (valveCouplingFunction a qStarMinus qStar qStarPlus (uL, uR, h₀)).2.2 =
      valveCouplingMode a qStarMinus qStarPlus uL h₀ := by rw [valveCouplingFunction_def]
  have hcm_eq : (valveCouplingFunction a qStarMinus qStar qStarPlus (uL, uR, h₀)).1 =
      couplingLeftTrace a (valveCouplingFlow a qStarMinus qStar qStarPlus uL h₀) uL := by
    rw [valveCouplingFunction_def]
  have hvel :
      velocity (valveCouplingFunction a qStarMinus qStar qStarPlus (uL, uR, h₀)).2.1 ≤ a := by
    rw [valveCouplingFunction_def]
    exact velocity_couplingRightTrace_le ha huR (valveCouplingFlow_mem_Icc_demandFlow
      (qStarMinus := qStarMinus) (qStarPlus := qStarPlus) ha hq.le huL hh₀).1
  have hη : ∀ x : (ℝ × ℝ) × (ℝ × ℝ) × ℝ, x = (x.1, x.2.1, x.2.2) := fun _ ↦ rfl
  rw [isCoherentAt_iff_fixedPoint ha hC huL huR hh₀, hη (valveCouplingFunction _ _ _ _ _)]
  dsimp only
  rw [and_iff_right (mem_riemannDomain_iff.mpr ⟨hmDom, hpDom⟩),
    valveCouplingFunction_fixedPoint_iff ha hq.le hmDom hpDom hMode, hmode_eq]
  rw [hmode_eq] at hMode
  have hzero_iff := valveCouplingFlow_eq_zero_iff_mode (qStarMinus := qStarMinus)
    (qStarPlus := qStarPlus) ha hq huL h₀
  rcases mem_valveModes_iff.mp hMode with h0 | h1
  · have hucm_eq : (valveCouplingFunction a qStarMinus qStar qStarPlus (uL, uR, h₀)).1 =
        hatState a 0 uL := hcm_eq.trans (hzero_iff.mpr h0 ▸ couplingLeftTrace_zero_eq ha huL)
    rw [h0, ← hqEq, hucm_eq, hatState_snd, zero_mul]
    simp only [hzero_iff.mpr h0, true_implies, and_true, hvel]
    rw [valveCouplingMode_def]; split_ifs with hIcc hgt
    · exact ⟨fun _ ↦ hIcc.2, fun _ ↦ rfl⟩
    · exact ⟨fun h ↦ by norm_num at h, fun hle ↦ absurd hle hgt.not_ge⟩
    · exact ⟨fun _ ↦ not_lt.mp hgt, fun _ ↦ rfl⟩
  · have hne0 : valveCouplingFlow a qStarMinus qStar qStarPlus uL h₀ ≠ 0 :=
      fun h ↦ by linarith [hzero_iff.mp h]
    obtain ⟨_, hge, hmin⟩ := demandFlow_couplingLeftTrace_of_mode_one ha hq hq1 hq2 huL hh₀ h1
    rw [← hcm_eq] at hge hmin; rw [h1]; simp only [hne0, false_implies, iff_true]
    exact ⟨(valveCouplingMode_one_of_le hge).symm, by simpa only [one_mul] using hmin,
      hqEq.symm, hvel⟩

/-- Theorem 5.1 (`\label{e:incodom1}`): exact characterization of $\mathsf{CH}^\complement$. -/
theorem incoherenceDomain_valve_eq {a qStarMinus qStar qStarPlus : ℝ}
    (ha : 0 < a) (hq : 0 < qStar) (hq1 : qStarMinus ≤ qStar) (hq2 : qStar ≤ qStarPlus) :
    incoherenceDomain a (valveCouplingFunction a qStarMinus qStar qStarPlus) =
      {p | (p.1, p.2.1) ∈ riemannDomain ∧ p.2.2 ∈ valveModes ∧
        valveCouplingFlow a qStarMinus qStar qStarPlus p.1 p.2.2 = 0 ∧
        qStarPlus < demandFlow a (hatState a 0 p.1)} := by
  ext p; simp only [mem_incoherenceDomain_iff, mem_ofPred_eq]
  refine ⟨fun ⟨⟨hD, hm⟩, hnot⟩ ↦ ?_, fun ⟨hD, hm, hqc, hgt⟩ ↦ ?_⟩ <;>
    have hD' := mem_riemannDomain_iff.mp hD <;>
    have hcoh := isCoherentAt_valve_iff ha hq hq1 hq2 hD'.1 hD'.2 hm
  · rw [hcoh, not_imp, not_le] at hnot; exact ⟨hD, hm, hnot.1, hnot.2⟩
  · exact ⟨⟨hD, hm⟩, by rw [hcoh, not_imp, not_le]; exact ⟨hqc, hgt⟩⟩

/-! ### Section 3: Incoherence Decomposition Sets (`e:CH123`) and Projections -/

/-- Union identity $\mathsf{CH}_1^\complement(q_*^-, q_*^+) \cup \mathsf{CH}_2^\complement(q_*^-)
= \{(u_\ell, u_r, h_o) \in \mathsf{D} \times \{0, 1\} : q_{\mathrm{c}}^0(u_\ell, h_o) = 0\}$. -/
theorem incoherenceDecomp1_union_incoherenceDecomp2 {a qStarMinus qStar qStarPlus : ℝ}
    (ha : 0 < a) (hq : 0 < qStar) (hq12 : qStarMinus ≤ qStarPlus) :
    incoherenceDecomp1 a qStarMinus qStarPlus ∪ incoherenceDecomp2 a qStarMinus =
      {p | (p.1, p.2.1) ∈ riemannDomain ∧ p.2.2 ∈ valveModes ∧
        valveCouplingFlow a qStarMinus qStar qStarPlus p.1 p.2.2 = 0} := by
  ext p; simp only [mem_union, mem_incoherenceDecomp1_iff, mem_incoherenceDecomp2_iff,
    mem_ofPred_eq, mem_riemannDomain_iff]; constructor
  · rintro (⟨hD, h0, hI⟩ | ⟨hD, hm, hlt⟩) <;>
      have hiff := valveCouplingFlow_eq_zero_iff ha hq hq12 hD.1 p.2.2
    · exact ⟨hD, mem_valveModes_iff.mpr (Or.inl h0), hiff.1.mpr (hiff.2.mpr (Or.inr ⟨hI, h0⟩))⟩
    · exact ⟨hD, hm, hiff.1.mpr (hiff.2.mpr (Or.inl hlt))⟩
  · rintro ⟨hD, hm, hqc⟩; have hiff := valveCouplingFlow_eq_zero_iff ha hq hq12 hD.1 p.2.2
    exact (hiff.2.mp (hiff.1.mp hqc)).elim (fun hlt ↦ Or.inr ⟨hD, hm, hlt⟩)
      fun ⟨hI, h0⟩ ↦ Or.inl ⟨hD, h0, hI⟩

/-- Decomposition identity $\mathsf{CH}^\complement = (\mathsf{CH}_1^\complement \cup
\mathsf{CH}_2^\complement) \cap \mathsf{CH}_3^\complement$. -/
theorem incoherenceDomain_valve_eq_decomp {a qStarMinus qStar qStarPlus : ℝ}
    (ha : 0 < a) (hq : 0 < qStar) (hq1 : qStarMinus ≤ qStar) (hq2 : qStar ≤ qStarPlus) :
    incoherenceDomain a (valveCouplingFunction a qStarMinus qStar qStarPlus) =
      (incoherenceDecomp1 a qStarMinus qStarPlus ∪ incoherenceDecomp2 a qStarMinus) ∩
        incoherenceDecomp3 a qStarPlus := by
  rw [incoherenceDomain_valve_eq ha hq hq1 hq2,
    incoherenceDecomp1_union_incoherenceDecomp2 ha hq (hq1.trans hq2)]
  ext p; simp only [mem_inter_iff, mem_ofPred_eq, mem_incoherenceDecomp3_iff,
    mem_riemannDomain_iff]; tauto

/-- Monotonicity of $\mathsf{CH}_1^\complement$ with respect to threshold intervals. -/
theorem incoherenceDecomp1_mono {a qMinA qPlusA qMinB qPlusB : ℝ}
    (h : Icc qMinA qPlusA ⊆ Icc qMinB qPlusB) :
    incoherenceDecomp1 a qMinA qPlusA ⊆ incoherenceDecomp1 a qMinB qPlusB := fun _ hp ↦
  let h' := (mem_incoherenceDecomp1_iff _ _ _ _).mp hp
  (mem_incoherenceDecomp1_iff _ _ _ _).mpr ⟨h'.1, h'.2.1, h h'.2.2⟩

/-- Monotonicity of $\mathsf{CH}_2^\complement$ with respect to $q_*^-$. -/
theorem incoherenceDecomp2_mono {a qMinA qMinB : ℝ} (h : qMinA ≤ qMinB) :
    incoherenceDecomp2 a qMinA ⊆ incoherenceDecomp2 a qMinB := fun _ hp ↦
  let h' := (mem_incoherenceDecomp2_iff _ _ _).mp hp
  (mem_incoherenceDecomp2_iff _ _ _).mpr ⟨h'.1, h'.2.1, lt_of_lt_of_le h'.2.2 h⟩

/-- Upstream projection of $\mathsf{CH}_1^\complement(q_*^-, q_*^+)$. -/
theorem projLeftState_image_incoherenceDecomp1 (a qStarMinus qStarPlus : ℝ) :
    projLeftState '' incoherenceDecomp1 a qStarMinus qStarPlus =
      {u ∈ stateDomain | demandFlow a u ∈ Icc qStarMinus qStarPlus} := by
  ext u; simp only [mem_image, mem_incoherenceDecomp1_iff, mem_ofPred_eq, projLeftState_apply]
  exact ⟨fun ⟨_, ⟨⟨hu, _⟩, _, hI⟩, h⟩ ↦ h ▸ ⟨hu, hI⟩,
    fun ⟨hu, hI⟩ ↦ ⟨(u, (1, 0), 0), ⟨⟨hu, mem_stateDomain_iff.mpr one_pos⟩, rfl, hI⟩, rfl⟩⟩

/-- Supersonic/sonic slice of $\pi_\ell(\mathsf{CH}_1^\complement(q_*^-, q_*^+))$. -/
theorem projLeftState_image_incoherenceDecomp1_inter_ge (a qStarMinus qStarPlus : ℝ) :
    projLeftState '' incoherenceDecomp1 a qStarMinus qStarPlus ∩
        {u ∈ stateDomain | a ≤ velocity u} =
      {u ∈ stateDomain | a ≤ velocity u ∧ u.2 ∈ Icc qStarMinus qStarPlus} := by
  rw [projLeftState_image_incoherenceDecomp1]; ext u; simp only [mem_inter_iff, mem_ofPred_eq]
  exact ⟨fun ⟨⟨hu, hQ⟩, _, hv⟩ ↦ ⟨hu, hv, demandFlow_of_ge hv ▸ hQ⟩,
    fun ⟨hu, hv, hq⟩ ↦ ⟨⟨hu, (demandFlow_of_ge hv).symm ▸ hq⟩, hu, hv⟩⟩

private lemma mem_backwardLaxGraph_sonic_iff_demandFlow {a q : ℝ} (ha : 0 < a) (hq : 0 < q)
    {u : ℝ × ℝ} (hu : u ∈ stateDomain) (hvel : velocity u < a) :
    u ∈ backwardLaxGraph a 1 (q / a, q) ↔ demandFlow a u = q := by
  have hqa_dom : (q / a, q) ∈ stateDomain := mem_stateDomain_iff.mpr (div_pos hq ha)
  rw [demandFlow_eq_maxFlowQ_of_le ha hu hvel.le]; constructor
  · intro hbl
    have hfl := (mem_forwardLaxGraph_iff _ _ _ _).mp
      ((forwardLaxGraph_one_iff_backwardLaxGraph_one hu hqa_dom).mpr hbl)
    have hbar : forwardLaxCurve a 1 u (maxFlowRho a u) / maxFlowRho a u = a := by
      rw [← maxFlowQ_def, ← maxFlowState_fst, ← maxFlowState_snd, ← velocity_def,
        velocity_maxFlowState_of_le ha hu hvel.le]
    have hqa : forwardLaxCurve a 1 u (q / a) / (q / a) = a := by
      rw [← hfl.2, ← velocity_mk, velocity_mk]; field_simp [ha.ne']
    rw [maxFlowQ_def, ← (strictAntiOn_velocity_forwardLaxCurve_one ha hu).injOn hfl.1
      (maxFlowRho_pos ha hu) (hqa.trans hbar.symm), ← hfl.2]
  · intro hq_eq; have hrho : maxFlowRho a u = q / a := by
      have hv := velocity_maxFlowState_of_le ha hu hvel.le
      rw [velocity_def, maxFlowState_fst, maxFlowState_snd, hq_eq] at hv
      exact (eq_div_iff ha.ne').mpr
        (by rw [mul_comm, ← (div_eq_iff (maxFlowRho_pos ha hu).ne').mp hv])
    have hms : maxFlowState a u = (q / a, q) :=
      Prod.ext (by rw [maxFlowState_fst, hrho]) (by rw [maxFlowState_snd, hq_eq])
    exact (forwardLaxGraph_one_iff_backwardLaxGraph_one hu hqa_dom).mp
      (hms ▸ maxFlowState_mem_forwardLaxGraph ha hu)

/-- Subsonic slice of $\pi_\ell(\mathsf{CH}_1^\complement(q_*^-, q_*^+))$ for $q_*^- > 0$. -/
theorem projLeftState_image_incoherenceDecomp1_inter_lt {a qStarMinus qStarPlus : ℝ}
    (ha : 0 < a) (hqm : 0 < qStarMinus) :
    projLeftState '' incoherenceDecomp1 a qStarMinus qStarPlus ∩
        {u ∈ stateDomain | velocity u < a} =
      ⋃ q ∈ Icc qStarMinus qStarPlus,
        {u ∈ backwardLaxGraph a 1 (q / a, q) | velocity u < a} := by
  rw [projLeftState_image_incoherenceDecomp1]; ext u
  simp only [mem_inter_iff, mem_ofPred_eq, mem_iUnion, exists_prop]
  refine ⟨fun ⟨⟨hu, hQ⟩, _, hv⟩ ↦ ⟨demandFlow a u, hQ,
      (mem_backwardLaxGraph_sonic_iff_demandFlow ha (hqm.trans_le hQ.1) hu hv).mpr rfl, hv⟩,
    fun ⟨q, hq_Icc, hbl, hv⟩ ↦ ?_⟩
  have hu := mem_stateDomain_iff.mpr ((mem_backwardLaxGraph_iff _ _ _ _).mp hbl).1
  exact ⟨⟨hu, (mem_backwardLaxGraph_sonic_iff_demandFlow ha (hqm.trans_le hq_Icc.1) hu hv).mp
    hbl ▸ hq_Icc⟩, hu, hv⟩

/-- Upstream projection of $\mathsf{CH}_2^\complement(q_*^-)$. -/
theorem projLeftState_image_incoherenceDecomp2 (a qStarMinus : ℝ) :
    projLeftState '' incoherenceDecomp2 a qStarMinus =
      {u ∈ stateDomain | demandFlow a u < qStarMinus} := by
  ext u; simp only [mem_image, mem_incoherenceDecomp2_iff, mem_ofPred_eq, projLeftState_apply]
  exact ⟨fun ⟨_, ⟨⟨hu, _⟩, _, hlt⟩, h⟩ ↦ h ▸ ⟨hu, hlt⟩, fun ⟨hu, hlt⟩ ↦ ⟨(u, (1, 0), 0),
    ⟨⟨hu, mem_stateDomain_iff.mpr one_pos⟩, mem_valveModes_iff.mpr (Or.inl rfl), hlt⟩, rfl⟩⟩

/-- Upstream projection of $\mathsf{CH}_3^\complement(q_*^+)$. -/
theorem projLeftState_image_incoherenceDecomp3 (a qStarPlus : ℝ) :
    projLeftState '' incoherenceDecomp3 a qStarPlus =
      {u ∈ stateDomain | qStarPlus < demandFlow a (hatState a 0 u)} := by
  ext u; simp only [mem_image, mem_incoherenceDecomp3_iff, mem_ofPred_eq, projLeftState_apply]
  exact ⟨fun ⟨_, ⟨⟨hu, _⟩, _, hgt⟩, h⟩ ↦ h ▸ ⟨hu, hgt⟩, fun ⟨hu, hgt⟩ ↦ ⟨(u, (1, 0), 0),
    ⟨⟨hu, mem_stateDomain_iff.mpr one_pos⟩, mem_valveModes_iff.mpr (Or.inl rfl), hgt⟩, rfl⟩⟩

/-- Upstream projection of $\mathsf{CH}_3^\complement(q_*^+)$ via $\hat{u}(0, u_\ell)$ and
$\bigcup_{r > \rho_{*0}^+} \mathsf{BL}_1^{(r, 0)}$. -/
theorem projLeftState_image_incoherenceDecomp3_eq_iUnion {a qStarPlus : ℝ}
    (ha : 0 < a) (hq : 0 < qStarPlus) :
    projLeftState '' incoherenceDecomp3 a qStarPlus =
        ⋃ r ∈ Ioi (uStarZeroPlusRho a qStarPlus), backwardLaxGraph a 1 (r, 0) ∧
      ∀ u ∈ stateDomain,
        (u ∈ projLeftState '' incoherenceDecomp3 a qStarPlus ↔
          hatState a 0 u ∈ ⋃ q ∈ Ioi qStarPlus,
            {w ∈ backwardLaxGraph a 1 (q / a, q) | w.2 = 0}) := by
  rw [projLeftState_image_incoherenceDecomp3]; refine ⟨?_, fun u hu ↦ ?_⟩
  · ext u; simp only [mem_ofPred_eq, mem_iUnion, exists_prop]
    exact ⟨fun ⟨hu, hgt⟩ ↦ (qStarPlus_lt_demandFlow_hatState_zero_iff ha hq hu).2.2.mp hgt,
      fun ⟨r, hr, hbl⟩ ↦
        have hu := mem_stateDomain_iff.mpr ((mem_backwardLaxGraph_iff _ _ _ _).mp hbl).1
        ⟨hu, (qStarPlus_lt_demandFlow_hatState_zero_iff ha hq hu).2.2.mpr ⟨r, hr, hbl⟩⟩⟩
  · simp only [mem_ofPred_eq, mem_iUnion, exists_prop, hatState_snd, and_true, mem_Ioi]
    have hhat_dom := hatState_mem_stateDomain ha hu (maxFlowQ_pos ha hu).le
    have hhat_vel : velocity (hatState a 0 u) < a := by rw [velocity_hatState_zero]; exact ha
    exact ⟨fun ⟨_, hgt⟩ ↦ ⟨demandFlow a (hatState a 0 u), hgt,
        (mem_backwardLaxGraph_sonic_iff_demandFlow ha (hq.trans hgt) hhat_dom hhat_vel).mpr rfl⟩,
      fun ⟨q, hgt, hbl⟩ ↦ ⟨hu, (mem_backwardLaxGraph_sonic_iff_demandFlow ha (hq.trans hgt)
        hhat_dom hhat_vel).mp hbl ▸ hgt⟩⟩

/-! ### Section 4: Theorem 5.1 (`e:incodom2`) and Supersonic Wedge Velocity Bound -/

private lemma mem_incoherenceLeftZero_of_mem_incoherenceLeftOne {a qStarMinus qStarPlus : ℝ}
    (ha : 0 < a) (hqm : 0 ≤ qStarMinus) (hqp : 0 < qStarPlus) (hle : qStarMinus ≤ qStarPlus)
    {u : ℝ × ℝ} (hu : u ∈ incoherenceLeftOne a qStarMinus qStarPlus) :
    u ∈ incoherenceLeftZero a qStarPlus := by
  rcases eq_or_lt_of_le hqm with rfl | hqm_pos
  · rw [incoherenceLeftOne_zero ha hqp] at hu; exact False.elim hu
  · rcases eq_or_lt_of_le hle with rfl | hlt
    · rw [mem_incoherenceLeftOne_iff] at hu; rw [mem_incoherenceLeftZero_iff]
      exact ⟨hu.1, by rw [uStarA0PlusRho_def, ← uStarA0MinusRho_def]; exact hu.2.1,
        hu.2.2.1, hu.2.2.2.le⟩
    · exact (incoherenceLeftOne_ssubset_incoherenceLeftZero ha hqm_pos hlt).subset hu

private lemma fst_lt_and_vel_gt_of_demandFlow_le {a qStarPlus q₀ ρ₀ : ℝ}
    (ha : 0 < a) (hqp : 0 < qStarPlus) (hq₀ : q₀ ≤ qStarPlus)
    (hρ₀_pos : 0 < ρ₀) (hρ₀_lt : ρ₀ < qStarPlus / a)
    (hρ₀_eq : backwardLaxCurve a 1 (uStarZeroPlus a qStarPlus) ρ₀ = q₀)
    {uL : ℝ × ℝ} (huL : uL ∈ stateDomain) (hQ : demandFlow a uL ≤ q₀)
    (hbl : backwardLaxCurve a 1 (uStarZeroPlus a qStarPlus) uL.1 < uL.2) :
    uL.1 < ρ₀ ∧ a < velocity uL := by
  set u₀ := uStarZeroPlus a qStarPlus
  have hu₀_dom : u₀ ∈ stateDomain := by
    rw [mem_stateDomain_iff, uStarZeroPlus_fst, uStarZeroPlusRho_eq ha hqp]; positivity
  have hlt_u₀ : qStarPlus / a < u₀.1 := by
    rw [uStarZeroPlus_fst, uStarZeroPlusRho_eq ha hqp]
    exact (div_lt_div_iff_of_pos_right ha).mpr (by nlinarith [Real.exp_one_gt_d9])
  have hqa_gt : qStarPlus < backwardLaxCurve a 1 u₀ (qStarPlus / a) := by
    have hfl := (mem_forwardLaxGraph_iff _ _ _ _).mp
      ((forwardLaxGraph_one_iff_backwardLaxGraph_one hu₀_dom
        (uStarAPlus_mem_stateDomain ha hqp)).mpr (uStarZeroPlus_mem_backwardLaxGraph ha hqp))
    simp only [uStarAPlus_fst, uStarAPlus_snd] at hfl
    linarith [laxCurves_order_of_lt ha hu₀_dom (div_pos hqp ha) hlt_u₀]
  have hvel : a < velocity uL := by
    by_contra! hle
    have := (qStarPlus_lt_demandFlow_hatState_zero_iff ha hqp huL).2.1.mpr hbl
    linarith [demandFlow_hatState_le_of_velocity_le ha huL hle (maxFlowQ_pos ha huL).le,
      hQ.trans hq₀]
  have huL_q : uL.2 ≤ q₀ := (demandFlow_of_ge hvel.le) ▸ hQ
  have huL_rho : uL.1 < qStarPlus / a := by
    have hv := hvel; rw [velocity_def, lt_div_iff₀ (mem_stateDomain_iff.mp huL)] at hv
    rw [lt_div_iff₀ ha]; linarith [huL_q.trans hq₀]
  refine ⟨?_, hvel⟩; by_contra! hle_r
  rcases eq_or_lt_of_le hle_r with rfl | hgt
  · linarith
  · set t := (uL.1 - ρ₀) / (qStarPlus / a - ρ₀)
    have hden : 0 < qStarPlus / a - ρ₀ := sub_pos.mpr hρ₀_lt
    have ht0 : 0 < t := div_pos (sub_pos.mpr hgt) hden
    have hsc := (strictConcaveOn_backwardLaxCurve_one ha hu₀_dom).2 hρ₀_pos (div_pos hqp ha)
      hρ₀_lt.ne (by rw [sub_pos, div_lt_one hden]; exact sub_lt_sub_right huL_rho ρ₀) ht0
      (by ring)
    have hcomb : (1 - t) • ρ₀ + t • (qStarPlus / a) = uL.1 := by
      simp only [smul_eq_mul, t]
      have : (1 - (uL.1 - ρ₀) / (qStarPlus / a - ρ₀)) * ρ₀ +
          (uL.1 - ρ₀) / (qStarPlus / a - ρ₀) * (qStarPlus / a) =
          ρ₀ + (uL.1 - ρ₀) / (qStarPlus / a - ρ₀) * (qStarPlus / a - ρ₀) := by ring
      rw [this, div_mul_cancel₀ _ hden.ne']; ring
    rw [hcomb, smul_eq_mul, smul_eq_mul, hρ₀_eq] at hsc
    linarith [(by nlinarith [hq₀.trans_lt hqa_gt] :
      q₀ < (1 - t) * q₀ + t * backwardLaxCurve a 1 u₀ (qStarPlus / a))]

/-- Theorem 5.1 (`\label{e:incodom2}`): product characterization of $\mathsf{CH}^\complement$
via $\mathsf{CH}_{\ell, 0}^\complement$ and $\mathsf{CH}_{\ell, 1}^\complement$. -/
theorem incoherenceDomain_valve_eq_prod {a qStarMinus qStar qStarPlus : ℝ}
    (ha : 0 < a) (hq : 0 < qStar) (hqm : 0 ≤ qStarMinus)
    (hq1 : qStarMinus ≤ qStar) (hq2 : qStar ≤ qStarPlus) :
    incoherenceDomain a (valveCouplingFunction a qStarMinus qStar qStarPlus) =
      (incoherenceLeftZero a qStarPlus ×ˢ stateDomain ×ˢ ({0} : Set ℝ)) ∪
        (incoherenceLeftOne a qStarMinus qStarPlus ×ˢ stateDomain ×ˢ ({1} : Set ℝ)) := by
  have hqp : 0 < qStarPlus := hq.trans_le hq2; have hqm_le := hq1.trans hq2
  have hR_plus := uStarA0PlusRho_isLeast ha hqp
  have hR_plus_lt : uStarA0PlusRho a qStarPlus < qStarPlus / a := by
    rw [uStarA0PlusRho_eq ha hqp]
    exact div_lt_div_of_pos_left hqp ha (lt_mul_of_one_lt_right ha kappaConst_gt_one)
  have hvel0 : ∀ {u}, u ∈ incoherenceLeftZero a qStarPlus → a < velocity u := fun hu ↦
    lt_trans (lt_mul_of_one_lt_right ha kappaConst_gt_one)
      ((incoherenceLeftZero_ssubset_superKappa ha hqp).subset hu).2.1
  have hzero_iff : ∀ uL ∈ stateDomain,
      (demandFlow a uL ≤ qStarPlus ∧
          backwardLaxCurve a 1 (uStarZeroPlus a qStarPlus) uL.1 < uL.2) ↔
        uL ∈ incoherenceLeftZero a qStarPlus := fun uL huL ↦
    ⟨fun ⟨hQ, hbl⟩ ↦ by
      have hf := fst_lt_and_vel_gt_of_demandFlow_le ha hqp le_rfl hR_plus.1.1
        hR_plus_lt hR_plus.1.2 huL hQ hbl
      exact (mem_incoherenceLeftZero_iff _ _ _).mpr ⟨mem_stateDomain_iff.mp huL, hf.1, hbl,
        demandFlow_of_ge hf.2.le ▸ hQ⟩,
    fun hu ↦ ⟨(demandFlow_of_ge (hvel0 hu).le).symm ▸
        ((mem_incoherenceLeftZero_iff _ _ _).mp hu).2.2.2,
      ((mem_incoherenceLeftZero_iff _ _ _).mp hu).2.2.1⟩⟩
  have hone_iff : ∀ uL ∈ stateDomain,
      (demandFlow a uL < qStarMinus ∧
          backwardLaxCurve a 1 (uStarZeroPlus a qStarPlus) uL.1 < uL.2) ↔
        uL ∈ incoherenceLeftOne a qStarMinus qStarPlus := fun uL huL ↦ by
    rcases eq_or_lt_of_le hqm with rfl | hqm_pos
    · rw [incoherenceLeftOne_zero ha hqp]
      exact ⟨fun ⟨hQ, _⟩ ↦ absurd (demandFlow_pos ha huL) hQ.not_gt, False.elim⟩
    · have hR_min :=
        uStarA0MinusRho_eq ha hqm_pos hqm_le ▸ uStarA0MinusRho_isLeast ha hqm_pos hqm_le
      have hR_le : uStarA0MinusRho a qStarMinus qStarPlus ≤ uStarA0PlusRho a qStarPlus :=
        hqm_le.eq_or_lt.elim (fun e ↦ e ▸ by rw [uStarA0MinusRho_def, uStarA0PlusRho_def])
          fun hlt ↦ (uStarA0MinusRho_lt_uStarA0PlusRho ha hqm_pos hlt).le
      refine ⟨fun ⟨hQ, hbl⟩ ↦ ?_, fun hu ↦ ?_⟩
      · have hf := fst_lt_and_vel_gt_of_demandFlow_le ha hqp hqm_le hR_min.1.1
          (hR_le.trans_lt hR_plus_lt) hR_min.1.2 huL hQ.le hbl
        exact (mem_incoherenceLeftOne_iff _ _ _ _).mpr
          ⟨mem_stateDomain_iff.mp huL, hf.1, hbl, demandFlow_of_ge hf.2.le ▸ hQ⟩
      · have hvel := hvel0 (mem_incoherenceLeftZero_of_mem_incoherenceLeftOne ha hqm hqp hqm_le hu)
        rw [mem_incoherenceLeftOne_iff] at hu
        exact ⟨(demandFlow_of_ge hvel.le).symm ▸ hu.2.2.2, hu.2.2.1⟩
  rw [incoherenceDomain_valve_eq ha hq hq1 hq2]; ext p
  simp only [mem_ofPred_eq, mem_riemannDomain_iff, mem_union, mem_prod, mem_singleton_iff]
  constructor
  · rintro ⟨⟨huL, huR⟩, hm, hqc, hgt⟩
    have hbl := (qStarPlus_lt_demandFlow_hatState_zero_iff ha hqp huL).2.1.mp hgt
    have hz := (valveCouplingFlow_eq_zero_iff ha hq hqm_le huL p.2.2).2.mp
      ((valveCouplingFlow_eq_zero_iff ha hq hqm_le huL p.2.2).1.mp hqc)
    rcases mem_valveModes_iff.mp hm with h0 | h1
    · exact Or.inl ⟨(hzero_iff p.1 huL).mp ⟨hz.elim (·.trans_le hqm_le |>.le) (·.1.2), hbl⟩,
        huR, h0⟩
    · exact Or.inr ⟨(hone_iff p.1 huL).mp ⟨hz.elim id fun h ↦ by linarith [h.2, h1], hbl⟩,
        huR, h1⟩
  · rintro (⟨hu0, huR, h0⟩ | ⟨hu1, huR, h1⟩)
    · have huL := mem_stateDomain_iff.mpr ((mem_incoherenceLeftZero_iff _ _ _).mp hu0).1
      obtain ⟨hQ, hbl⟩ := (hzero_iff p.1 huL).mpr hu0
      have hmode : valveCouplingMode a qStarMinus qStarPlus p.1 p.2.2 = 0 := h0 ▸
        (valveCouplingMode_eq_zero_iff hqm_le p.1 0).mpr (if hlt : demandFlow a p.1 < qStarMinus
          then Or.inl hlt else Or.inr ⟨⟨not_lt.mp hlt, hQ⟩, rfl⟩)
      exact ⟨⟨huL, huR⟩, mem_valveModes_iff.mpr (Or.inl h0),
        (valveCouplingFlow_eq_zero_iff ha hq hqm_le huL p.2.2).1.mpr hmode,
        (qStarPlus_lt_demandFlow_hatState_zero_iff ha hqp huL).2.1.mpr hbl⟩
    · have huL := mem_stateDomain_iff.mpr ((mem_incoherenceLeftOne_iff _ _ _ _).mp hu1).1
      obtain ⟨hQ, hbl⟩ := (hone_iff p.1 huL).mpr hu1
      exact ⟨⟨huL, huR⟩, mem_valveModes_iff.mpr (Or.inr h1),
        (valveCouplingFlow_eq_zero_iff ha hq hqm_le huL p.2.2).1.mpr
          ((valveCouplingMode_eq_zero_iff hqm_le p.1 p.2.2).mpr (Or.inl hQ)),
        (qStarPlus_lt_demandFlow_hatState_zero_iff ha hqp huL).2.1.mpr hbl⟩

/-- Theorem 5.1: every $(u_\ell, u_r, h_o) \in \mathsf{CH}^\complement$ satisfies
$v(u_\ell) > a \kappa > a$. -/
theorem velocity_gt_of_mem_incoherenceDomain {a qStarMinus qStar qStarPlus : ℝ}
    (ha : 0 < a) (hq : 0 < qStar) (hqm : 0 ≤ qStarMinus)
    (hq1 : qStarMinus ≤ qStar) (hq2 : qStar ≤ qStarPlus)
    {p : (ℝ × ℝ) × (ℝ × ℝ) × ℝ}
    (hp : p ∈ incoherenceDomain a (valveCouplingFunction a qStarMinus qStar qStarPlus)) :
    a < velocity p.1 ∧ a * kappaConst < velocity p.1 := by
  have hqp : 0 < qStarPlus := hq.trans_le hq2
  rw [incoherenceDomain_valve_eq_prod ha hq hqm hq1 hq2] at hp
  have hu0 : p.1 ∈ incoherenceLeftZero a qStarPlus := hp.elim (·.1)
    fun h ↦ mem_incoherenceLeftZero_of_mem_incoherenceLeftOne ha hqm hqp (hq1.trans hq2) h.1
  have hkap := ((incoherenceLeftZero_ssubset_superKappa ha hqp).subset hu0).2.1
  exact ⟨lt_trans (lt_mul_of_one_lt_right ha kappaConst_gt_one) hkap, hkap⟩

/-! ### Section 5: Remark 5.2 (`r:PorcupineTree`) — Global c-Solution and Hysteresis Equivalence -/

/-- Remark 5.2: the valve coupled Riemann evolution is always a global c-solution. -/
theorem isGlobalCSolution_valveCRiemannEvolution {a qStarMinus qStar qStarPlus : ℝ}
    (ha : 0 < a) (hq : 0 ≤ qStar) {uL uR : ℝ × ℝ} (hD : (uL, uR) ∈ riemannDomain)
    {h₀ : ℝ} (hh₀ : h₀ ∈ valveModes) :
    let C := valveCouplingFunction a qStarMinus qStar qStarPlus
    IsGlobalCSolution a (riemannInitialDatum uL uR) h₀
      (cRiemannFluidEvolution a C uL uR h₀) (cRiemannModeEvolution C uL uR h₀) :=
  let hD' := mem_riemannDomain_iff.mp hD
  isGlobalCSolution_cRiemannEvolution ha (isCouplingFunction_valveCouplingFunction ha hq)
    hD'.1 hD'.2 hh₀

/-- Remark 5.2: the valve coupled Riemann evolution is a coherent c-solution iff
$(u_\ell, u_r, h_o) \in \mathsf{CH}$. -/
theorem isCoherentCSolution_valveCRiemannEvolution_iff {a qStarMinus qStar qStarPlus : ℝ}
    (ha : 0 < a) (hq : 0 ≤ qStar) {uL uR : ℝ × ℝ} (hD : (uL, uR) ∈ riemannDomain)
    {h₀ : ℝ} (hh₀ : h₀ ∈ valveModes) :
    let C := valveCouplingFunction a qStarMinus qStar qStarPlus
    IsCoherentCSolution a C (riemannInitialDatum uL uR) h₀
        (cRiemannFluidEvolution a C uL uR h₀) (cRiemannModeEvolution C uL uR h₀) ↔
      (uL, uR, h₀) ∈ coherenceDomain a C := by
  intro C; have hD' := mem_riemannDomain_iff.mp hD
  rw [isCoherentCSolution_cRiemannEvolution_iff ha
    (isCouplingFunction_valveCouplingFunction ha hq) hD'.1 hD'.2 hh₀, mem_coherenceDomain_iff]
  exact ⟨fun h ↦ ⟨hD, hh₀, h⟩, fun ⟨_, _, h⟩ ↦ h⟩

private lemma relayHysteresis_eq_zero_of_upper_empty {qStarMinus qStarPlus h₀ t : ℝ}
    {η : ℝ → ℝ} (hP : upperHistorySet qStarPlus η t = ∅)
    (h0 : η 0 < qStarMinus ∨ h₀ = 0) (ht : 0 ≤ t) :
    relayHysteresis qStarMinus qStarPlus η h₀ t = 0 := by
  rcases (lowerHistorySet qStarMinus η t).eq_empty_or_nonempty with hMe | hMne
  · rw [relayHysteresis_eq_init_of_empty hMe hP]
    exact h0.elim (fun hlt ↦ absurd (hMe ▸ (mem_lowerHistorySet_iff _ _ _ _).mpr
      ⟨⟨le_rfl, ht⟩, hlt⟩ : (0 : ℝ) ∈ ∅) (notMem_empty 0)) id
  · refine relayHysteresis_eq_zero_of_gt ?_
    rw [hP, historySup_empty, bot_lt_iff_ne_bot, ne_eq, historySup_eq_bot_iff]; exact hMne.ne_empty

private lemma relayHysteresis_eq_one_of_lower_empty {qStarMinus qStarPlus h₀ t : ℝ}
    {η : ℝ → ℝ} (hM : lowerHistorySet qStarMinus η t = ∅)
    (h1 : qStarPlus < η 0 ∨ h₀ = 1) (ht : 0 ≤ t) :
    relayHysteresis qStarMinus qStarPlus η h₀ t = 1 := by
  rcases (upperHistorySet qStarPlus η t).eq_empty_or_nonempty with hPe | hPne
  · rw [relayHysteresis_eq_init_of_empty hM hPe]
    exact h1.elim (fun hgt ↦ absurd (hPe ▸ (mem_upperHistorySet_iff _ _ _ _).mpr
      ⟨⟨le_rfl, ht⟩, hgt⟩ : (0 : ℝ) ∈ ∅) (notMem_empty 0)) id
  · refine relayHysteresis_eq_one_of_lt ?_
    rw [hM, historySup_empty, bot_lt_iff_ne_bot, ne_eq, historySup_eq_bot_iff]; exact hPne.ne_empty

/-- Remark 5.2: the valve coupled Riemann evolution satisfies the global hysteresis law
`\eqref{e:Moodring1}` for all $t > 0$ (and for almost every $t > 0$) iff
$(u_\ell, u_r, h_o) \in \mathsf{CH}$. -/
theorem valveCRiemannEvolution_hysteresis_iff {a qStarMinus qStar qStarPlus : ℝ}
    (ha : 0 < a) (hq : 0 < qStar) (hq1 : qStarMinus ≤ qStar) (hq2 : qStar ≤ qStarPlus)
    {uL uR : ℝ × ℝ} (hD : (uL, uR) ∈ riemannDomain) {h₀ : ℝ} (hh₀ : h₀ ∈ valveModes) :
    let C := valveCouplingFunction a qStarMinus qStar qStarPlus
    let u := cRiemannFluidEvolution a C uL uR h₀
    let h := cRiemannModeEvolution C uL uR h₀
    ((∀ t > 0,
        h t = relayHysteresis qStarMinus qStarPlus (fun s ↦ demandFlow a (leftTrace (u s) 0)) h₀ t ∧
        (leftTrace (u t) 0).2 = h t * min qStar (demandFlow a (leftTrace (u t) 0)) ∧
        velocity (rightTrace (u t) 0) ≤ a) ↔
      (uL, uR, h₀) ∈ coherenceDomain a C) ∧
    ((∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
        h t = relayHysteresis qStarMinus qStarPlus (fun s ↦ demandFlow a (leftTrace (u s) 0)) h₀ t ∧
        (leftTrace (u t) 0).2 = h t * min qStar (demandFlow a (leftTrace (u t) 0)) ∧
        velocity (rightTrace (u t) 0) ≤ a) ↔
      (uL, uR, h₀) ∈ coherenceDomain a C) := by
  intro C u h; obtain ⟨huL, huR⟩ := mem_riemannDomain_iff.mp hD
  have hC := isCouplingFunction_valveCouplingFunction (qStarMinus := qStarMinus)
    (qStarPlus := qStarPlus) ha hq.le
  let η : ℝ → ℝ := fun s ↦ demandFlow a (leftTrace (u s) 0)
  have hη0 : η 0 = demandFlow a uL := by
    have htr0 : leftTrace (u 0) 0 = uL := by
      rw [leftTrace_def]
      refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with x hx
      dsimp [u]
      rw [cRiemannFluidEvolution_def, ite_eq_left le_rfl, riemannInitialDatum_of_lt hx]
    dsimp [η]; rw [htr0]
  have hη_pos : ∀ {s : ℝ}, 0 < s → η s = demandFlow a (C (uL, uR, h₀)).1 := fun {s} hs ↦ by
    obtain ⟨_, hl, _⟩ := tendsto_cRiemannFluidEvolution_traces ha hC huL huR hh₀ hs
    dsimp [η]; rw [hl]
  have hmode_eq : (C (uL, uR, h₀)).2.2 = valveCouplingMode a qStarMinus qStarPlus uL h₀ := by
    dsimp [C]; rw [valveCouplingFunction_def]
  have hucm_def : (C (uL, uR, h₀)).1 =
      couplingLeftTrace a (valveCouplingFlow a qStarMinus qStar qStarPlus uL h₀) uL := by
    dsimp [C]; rw [valveCouplingFunction_def]
  have hcoh_to_all : (uL, uR, h₀) ∈ coherenceDomain a C →
      ∀ t > 0, h t = relayHysteresis qStarMinus qStarPlus η h₀ t ∧
        (leftTrace (u t) 0).2 = h t * min qStar (demandFlow a (leftTrace (u t) 0)) ∧
        velocity (rightTrace (u t) 0) ≤ a := by
    intro hmem t ht; have hcoh := ((mem_coherenceDomain_iff _ _ _).mp hmem).2.2
    obtain ⟨_, hl, _, hr⟩ := tendsto_cRiemannFluidEvolution_traces ha hC huL huR hh₀ ht
    have hht : h t = (C (uL, uR, h₀)).2.2 := by
      dsimp [h]; rw [cRiemannModeEvolution_def, ite_eq_right ht.not_ge]
    obtain ⟨_, hmDom, _, hpDom, _, _, hMode, _⟩ := isCouplingFunction_props hC huL huR hh₀
    have hfp := ((isCoherentAt_iff_fixedPoint ha hC huL huR hh₀).mp hcoh).2
    have hηp : ∀ x : (ℝ × ℝ) × (ℝ × ℝ) × ℝ, x = (x.1, x.2.1, x.2.2) := fun _ ↦ rfl
    rw [hηp (valveCouplingFunction _ _ _ _ _)] at hfp
    obtain ⟨_, hqm_eq, _, hvel_p⟩ :=
      (valveCouplingFunction_fixedPoint_iff ha hq.le hmDom hpDom hMode).mp hfp
    refine ⟨?_, hl ▸ hht ▸ hqm_eq, hr ▸ hvel_p⟩; rw [hht]
    rcases mem_valveModes_iff.mp hMode with h0 | h1
    · have hm0 : valveCouplingMode a qStarMinus qStarPlus uL h₀ = 0 := hmode_eq.symm.trans h0
      have hflow0 := (valveCouplingFlow_eq_zero_iff_mode (qStarMinus := qStarMinus)
        (qStarPlus := qStarPlus) ha hq huL h₀).mpr hm0
      have hucm_hat : (C (uL, uR, h₀)).1 = hatState a 0 uL := by
        rw [hucm_def, hflow0, couplingLeftTrace_zero_eq ha huL]
      have hQ_hat : demandFlow a (C (uL, uR, h₀)).1 ≤ qStarPlus := by
        rw [hucm_hat]
        exact (isCoherentAt_valve_iff ha hq hq1 hq2 huL huR hh₀).mp hcoh hflow0
      have hz := (valveCouplingMode_eq_zero_iff (hq1.trans hq2) uL h₀).mp hm0
      refine h0.trans (relayHysteresis_eq_zero_of_upper_empty (eq_empty_iff_forall_notMem.mpr
        fun s hs ↦ let hs' := (mem_upperHistorySet_iff _ _ _ _).mp hs
          (eq_or_lt_of_le hs'.1.1).elim (fun e ↦ (e ▸ hs'.2).not_ge
            (hη0 ▸ hz.elim (·.trans_le (hq1.trans hq2) |>.le) (·.1.2)))
            fun hs_pos ↦ hs'.2.not_ge ((hη_pos hs_pos).symm ▸ hQ_hat))
        (hz.elim (fun hlt ↦ Or.inl (hη0 ▸ hlt)) (fun h ↦ Or.inr h.2)) ht.le).symm
    · have hm1 : valveCouplingMode a qStarMinus qStarPlus uL h₀ = 1 := hmode_eq.symm.trans h1
      have hge_cm :=
        hucm_def ▸ (demandFlow_couplingLeftTrace_of_mode_one ha hq hq1 hq2 huL hh₀ hm1).2.1
      have hQ_ge := demandFlow_ge_of_mode_one (hq1.trans hq2) hm1
      have h1_alt : qStarPlus < η 0 ∨ h₀ = 1 := by
        by_cases hgt : qStarPlus < demandFlow a uL
        · exact Or.inl (hη0 ▸ hgt)
        · rw [valveCouplingMode_def, ite_eq_left ⟨hQ_ge, not_lt.mp hgt⟩] at hm1; exact Or.inr hm1
      refine h1.trans (relayHysteresis_eq_one_of_lower_empty (eq_empty_iff_forall_notMem.mpr
        fun s hs ↦ let hs' := (mem_lowerHistorySet_iff _ _ _ _).mp hs
          (eq_or_lt_of_le hs'.1.1).elim (fun e ↦ (e ▸ hs'.2).not_ge (hη0 ▸ hQ_ge))
            fun hs_pos ↦ hs'.2.not_ge ((hη_pos hs_pos).symm ▸ hge_cm)) h1_alt ht.le).symm
  have hae_to_coh : (∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
        h t = relayHysteresis qStarMinus qStarPlus η h₀ t ∧
        (leftTrace (u t) 0).2 = h t * min qStar (demandFlow a (leftTrace (u t) 0)) ∧
        velocity (rightTrace (u t) 0) ≤ a) → (uL, uR, h₀) ∈ coherenceDomain a C := by
    intro hae
    have _ : (ae (volume.restrict (Ioi (0 : ℝ)))).NeBot := ae_neBot.mpr
      (mt Measure.restrict_eq_zero.mp (by rw [Real.volume_Ioi]; exact ENNReal.top_ne_zero))
    obtain ⟨t, htP, ht⟩ := (hae.and (ae_restrict_mem measurableSet_Ioi)).exists
    have ht_pos := Set.mem_Ioi.mp ht; by_contra hnot
    have hnot_coh : ¬ IsCoherentAt a C uL uR h₀ :=
      fun hc ↦ hnot ((mem_coherenceDomain_iff _ _ _).mpr ⟨hD, hh₀, hc⟩)
    rw [isCoherentAt_valve_iff ha hq hq1 hq2 huL huR hh₀, not_imp, not_le] at hnot_coh
    have hmode0 := (valveCouplingFlow_eq_zero_iff_mode (qStarMinus := qStarMinus)
      (qStarPlus := qStarPlus) ha hq huL h₀).mp hnot_coh.1
    have hucm_eq : (C (uL, uR, h₀)).1 = hatState a 0 uL :=
      hucm_def.trans (hnot_coh.1 ▸ couplingLeftTrace_zero_eq ha huL)
    have hht : h t = 0 := by
      dsimp [h]; rw [cRiemannModeEvolution_def, ite_eq_right ht_pos.not_ge, hmode_eq, hmode0]
    have hM_le : historySup (lowerHistorySet qStarMinus η t) ≤ (0 : EReal) :=
      historySup_le_coe_of_subset_Iic fun s hs ↦ by
        rcases (mem_lowerHistorySet_iff _ _ _ _).mp hs with ⟨⟨hs0, _⟩, hslt⟩
        rcases eq_or_lt_of_le hs0 with rfl | hs_pos
        · exact mem_Iic.mpr le_rfl
        · rw [hη_pos hs_pos, hucm_eq] at hslt; linarith [hnot_coh.2, hq1.trans hq2]
    have hP_ge : (t : EReal) ≤ historySup (upperHistorySet qStarPlus η t) := by
      rw [historySup_def]; exact le_sSup ⟨t, (mem_upperHistorySet_iff _ _ _ _).mpr
        ⟨⟨ht_pos.le, le_rfl⟩, by rw [hη_pos ht_pos, hucm_eq]; exact hnot_coh.2⟩, rfl⟩
    linarith [htP.1, hht, relayHysteresis_eq_one_of_lt (h₀ := h₀)
      (lt_of_le_of_lt hM_le (lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr ht_pos) hP_ge))]
  refine ⟨⟨fun hall ↦ hae_to_coh (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
      hall t (Set.mem_Ioi.mp ht)), hcoh_to_all⟩,
    ⟨hae_to_coh, fun hmem ↦ ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
      hcoh_to_all hmem t (Set.mem_Ioi.mp ht)⟩⟩

/-! ### Section 6: Remark 5.3 — Iteration $C \circ C$ and Failure of Coupling Admissibility -/

/-- Remark 5.3: for $(u_\ell, u_r, h_o) \in \mathsf{CH}^\complement$, $C p \in \mathsf{CH}$,
$(C \circ C) p \in \mathsf{CH}$ with upstream trace in $\Gamma^-(u_{\mathrm{c}}^-)$, and if
$q_\ell < q_*$ then $((C \circ C) p)_1 \notin \Gamma^-(u_\ell)$. -/
theorem valveCouplingFunction_iter_of_mem_incoherenceDomain {a qStarMinus qStar qStarPlus : ℝ}
    (ha : 0 < a) (hq : 0 < qStar) (hq1 : qStarMinus ≤ qStar) (hq2 : qStar ≤ qStarPlus)
    {p : (ℝ × ℝ) × (ℝ × ℝ) × ℝ}
    (hp : p ∈ incoherenceDomain a (valveCouplingFunction a qStarMinus qStar qStarPlus)) :
    let C := valveCouplingFunction a qStarMinus qStar qStarPlus
    C p = (hatState a 0 p.1, couplingRightTrace a 0 p.2.1, 0) ∧
      C p ∈ coherenceDomain a C ∧
      (C ∘ C) p = (hatState a qStar (hatState a 0 p.1),
        couplingRightTrace a qStar (couplingRightTrace a 0 p.2.1), 1) ∧
      (C ∘ C) p ∈ coherenceDomain a C ∧
      ((C ∘ C) p).1 ∈ gammaMinus a (C p).1 ∧
      (p.1.2 < qStar → ((C ∘ C) p).1 ∉ gammaMinus a p.1) := by
  intro C; rw [incoherenceDomain_valve_eq ha hq hq1 hq2] at hp
  rcases hp with ⟨hD, _, hqc, hgt⟩; obtain ⟨huL, huR⟩ := mem_riemannDomain_iff.mp hD
  have hmode0 := (valveCouplingFlow_eq_zero_iff_mode (qStarMinus := qStarMinus)
    (qStarPlus := qStarPlus) ha hq huL p.2.2).mp hqc
  have hCp : C p = (hatState a 0 p.1, couplingRightTrace a 0 p.2.1, 0) := by
    change valveCouplingFunction a qStarMinus qStar qStarPlus p = _
    rw [valveCouplingFunction_def, hqc, hmode0, couplingLeftTrace_zero_eq ha huL]
  have hhat0_dom := hatState_mem_stateDomain ha huL (maxFlowQ_pos ha huL).le
  have hcr0_dom := couplingRightTrace_mem_stateDomain ha huR le_rfl
  have hmode1 : valveCouplingMode a qStarMinus qStarPlus (hatState a 0 p.1) 0 = 1 := by
    rw [valveCouplingMode_def]
    exact (ite_eq_right_iff.mpr fun hm ↦ absurd hm.2 hgt.not_ge).trans (ite_eq_left hgt)
  have hflow1 : valveCouplingFlow a qStarMinus qStar qStarPlus (hatState a 0 p.1) 0 = qStar := by
    rw [valveCouplingFlow_def, hmode1, one_mul, min_eq_left (hq2.trans_lt hgt).le]
  have hnot : ¬ (a < velocity (hatState a 0 p.1) ∧ qStar = (hatState a 0 p.1).2) := fun h ↦ by
    rw [velocity_hatState_zero] at h; exact ha.not_gt h.1
  have hCCp : (C ∘ C) p = (hatState a qStar (hatState a 0 p.1),
      couplingRightTrace a qStar (couplingRightTrace a 0 p.2.1), 1) := by
    change valveCouplingFunction a qStarMinus qStar qStarPlus (C p) = _
    rw [hCp, valveCouplingFunction_def, hflow1, hmode1, couplingLeftTrace_def, ite_eq_right hnot]
  have hCp_coh : C p ∈ coherenceDomain a C := by
    rw [mem_coherenceDomain_iff, hCp]
    refine ⟨mem_riemannDomain_iff.mpr ⟨hhat0_dom, hcr0_dom⟩, mem_valveModes_iff.mpr (Or.inl rfl),
      (isCoherentAt_valve_iff ha hq hq1 hq2 hhat0_dom hcr0_dom
        (mem_valveModes_iff.mpr (Or.inl rfl))).mpr fun h0 ↦ absurd (hflow1 ▸ h0) hq.ne'⟩
  have hhat_q_dom := hatState_mem_stateDomain ha hhat0_dom
    ((hq2.trans_lt hgt).le.trans (demandFlow_le_maxFlowQ ha hhat0_dom))
  have hcr_q_dom := couplingRightTrace_mem_stateDomain ha hcr0_dom hq.le
  have hCCp_coh : (C ∘ C) p ∈ coherenceDomain a C := by
    rw [mem_coherenceDomain_iff, hCCp]
    refine ⟨mem_riemannDomain_iff.mpr ⟨hhat_q_dom, hcr_q_dom⟩,
      mem_valveModes_iff.mpr (Or.inr rfl), ?_⟩
    rw [isCoherentAt_valve_iff ha hq hq1 hq2 hhat_q_dom hcr_q_dom
      (mem_valveModes_iff.mpr (Or.inr rfl))]
    intro hfl
    have hq_le : qStar ≤ demandFlow a (hatState a qStar (hatState a 0 p.1)) := by
      simpa [hatState_snd] using snd_le_demandFlow ha hhat_q_dom
    have hm1 : valveCouplingMode a qStarMinus qStarPlus (hatState a qStar (hatState a 0 p.1)) 1 =
        1 := valveCouplingMode_one_of_le (hq1.trans hq_le)
    linarith [(valveCouplingFlow_eq_zero_iff_mode (qStarMinus := qStarMinus)
      (qStarPlus := qStarPlus) ha hq hhat_q_dom 1).mp hfl]
  have hgam_cp : ((C ∘ C) p).1 ∈ gammaMinus a (C p).1 := by
    rw [hCp, hCCp]; dsimp only
    have hmem := couplingLeftTrace_mem_gammaMinus ha hhat0_dom ⟨hq.le, (hq2.trans_lt hgt).le⟩
    rwa [couplingLeftTrace_def, ite_eq_right hnot] at hmem
  have hnot_gam : p.1.2 < qStar → ((C ∘ C) p).1 ∉ gammaMinus a p.1 := fun hlt hgam ↦ by
    have hvel : a < velocity p.1 := by
      by_contra! hle
      have hQ_le : demandFlow a p.1 ≤ qStarPlus :=
        ((valveCouplingMode_eq_zero_iff (hq1.trans hq2) p.1 p.2.2).mp hmode0).elim
          (·.trans_le (hq1.trans hq2) |>.le) (·.1.2)
      linarith [demandFlow_hatState_le_of_velocity_le ha huL hle (maxFlowQ_pos ha huL).le]
    have hbd := snd_le_demandFlow_of_mem_gammaMinus ha huL hgam
    rw [hCCp, hatState_snd, demandFlow_of_ge hvel.le] at hbd; linarith
  exact ⟨hCp, hCp_coh, hCCp, hCCp_coh, hgam_cp, hnot_gam⟩

/-- Remark 5.3: the iterated map $C \circ C$ is not a c-function. -/
theorem not_isCouplingFunction_valveCouplingFunction_comp {a qStarMinus qStar qStarPlus : ℝ}
    (ha : 0 < a) (hq : 0 < qStar) (hq1 : qStarMinus ≤ qStar) (hq2 : qStar ≤ qStarPlus) :
    ¬ IsCouplingFunction a
        (valveCouplingFunction a qStarMinus qStar qStarPlus ∘
          valveCouplingFunction a qStarMinus qStar qStarPlus) := by
  intro hCC; set C := valveCouplingFunction a qStarMinus qStar qStarPlus
  have hqp : 0 < qStarPlus := hq.trans_le hq2
  have hu0_dom : uStarZeroPlus a qStarPlus ∈ stateDomain := by
    rw [mem_stateDomain_iff, uStarZeroPlus_fst, uStarZeroPlusRho_eq ha hqp]; positivity
  obtain ⟨ρ, hρ_pos, hbl, hρ_lt⟩ := (Filter.Eventually.and (self_mem_nhdsWithin :
      ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ ∈ Ioi 0)
    (((tendsto_backwardLaxCurve_zero a (Or.inl rfl) hu0_dom).eventually
      (Iio_mem_nhds (half_pos hq))).and
      (nhdsWithin_le_nhds (Iio_mem_nhds (div_pos (half_pos hq) ha))))).exists
  let uL : ℝ × ℝ := (ρ, qStar / 2)
  have huL : uL ∈ stateDomain := mem_stateDomain_iff.mpr hρ_pos
  have hvel : a < velocity uL := by
    rw [velocity_mk, lt_div_iff₀ hρ_pos]; linarith [(lt_div_iff₀ ha).mp hρ_lt]
  have hQ_le : demandFlow a uL ≤ qStarPlus := by
    rw [demandFlow_of_ge hvel.le]; dsimp [uL]; linarith
  have hmode0 : valveCouplingMode a qStarMinus qStarPlus uL 0 = 0 :=
    (valveCouplingMode_eq_zero_iff (hq1.trans hq2) uL 0).mpr (by
      by_cases hlt : demandFlow a uL < qStarMinus
      · exact Or.inl hlt
      · exact Or.inr ⟨⟨not_lt.mp hlt, hQ_le⟩, rfl⟩)
  have hp_mem : (uL, uL, (0 : ℝ)) ∈ incoherenceDomain a C := by
    rw [incoherenceDomain_valve_eq ha hq hq1 hq2]
    exact ⟨mem_riemannDomain_iff.mpr ⟨huL, huL⟩, mem_valveModes_iff.mpr (Or.inl rfl),
      (valveCouplingFlow_eq_zero_iff_mode (qStarMinus := qStarMinus)
        (qStarPlus := qStarPlus) ha hq huL 0).mpr hmode0,
      (qStarPlus_lt_demandFlow_hatState_zero_iff ha hqp huL).2.1.mpr hbl⟩
  exact (valveCouplingFunction_iter_of_mem_incoherenceDomain ha hq hq1 hq2 hp_mem).2.2.2.2.2
    (by dsimp [uL]; linarith)
    (isCouplingFunction_props hCC huL huL (mem_valveModes_iff.mpr (Or.inl rfl))).1

end Papers.arxiv_2610_18242
end
