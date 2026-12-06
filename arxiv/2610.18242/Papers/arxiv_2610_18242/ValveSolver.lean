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

public import Papers.arxiv_2610_18242.RelayHysteresis
public import Papers.arxiv_2610_18242.RiemannTraces
import Papers.arxiv_2610_18242.RiemannEntropy
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Valve Coupling Function, Demand Lipschitz Bound, and Equilibrium Equivalence

Global Lipschitz continuity of $\overline{Q}$ on $\Omega$, preservation of
$\mathbf{BV}_{\mathrm{loc}}$ and left-continuity under $\overline{Q}$, admissibility of the
valve coupling function $C$, and the forward implication, instantaneous equivalence, and
counterexamples for Proposition 4.7 (`\label{p:equi}`), formalized under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2610.18242».demandFlow_lipschitzOnWith`,
  `Papers.«arxiv-2610.18242».eVariationOn_demandFlow_le`,
  `Papers.«arxiv-2610.18242».locallyBoundedVariationOn_demandFlow_comp`,
  `Papers.«arxiv-2610.18242».continuousWithinAt_demandFlow_left`: global $(a + 1)$-Lipschitz
  continuity of $\overline{Q}$ on $\Omega$ and regularity preservation for upstream traces.
* `Papers.«arxiv-2610.18242».valveCouplingMode_mem_valveModes`,
  `Papers.«arxiv-2610.18242».valveCouplingFlow_mem_range`,
  `Papers.«arxiv-2610.18242».valveCouplingFlow_eq_zero_iff`,
  `Papers.«arxiv-2610.18242».isCouplingFunction_valveCouplingFunction`: range, zero-flow
  characterization, and coupling-function admissibility of `valveCouplingFunction`.
* `Papers.«arxiv-2610.18242».valveCouplingFunction_fixedPoint_iff`,
  `Papers.«arxiv-2610.18242».prop_equi_forward`,
  `Papers.«arxiv-2610.18242».prop_equi_instantaneous_iff`,
  `Papers.«arxiv-2610.18242».prop_equi_counterexample`,
  `Papers.«arxiv-2610.18242».relayHysteresis_not_fixedPoint_without_leftCont`: fixed-point
  equivalence for $C$, Proposition 4.7 forward implication and instantaneous equivalence, and
  counterexamples for the converse on general global c-solutions and discontinuous inputs.

## Source correspondence

* `arXiv:2610.18242v1`, Section 4.1 (`\label{s:descr}`): L1099 ($\mathbf{BV}_{\mathrm{loc}}$
  and left-continuity preservation under $\overline{Q}$).
* `arXiv:2610.18242v1`, Section 4.2 (`\label{subsec:cRiemannValve}`): `\label{e:hc}`,
  `\label{e:qc}`, `\label{e:InFlames}`, L1205–1206, Proposition 4.7 (`\label{p:equi}`,
  `\label{e:Moodring1}`, `\label{e:Moodring2}`).
* Proposition 4.7 (`\label{p:equi}`, L1209–1225): `\eqref{e:Moodring1}` $\implies$
  `\eqref{e:Moodring2}` holds for left-continuous upstream traces (`prop_equi_forward`), and
  `\eqref{e:Moodring2}` is equivalent to the instantaneous fixed-point condition with
  $h(t) = h_{\mathrm{c}}(u(t, 0^-), h(t))$ (`prop_equi_instantaneous_iff`), whereas
  `\eqref{e:Moodring2}` $\implies$ `\eqref{e:Moodring1}` fails for general global c-solutions
  (`prop_equi_counterexample`).
-/

public section

noncomputable section

namespace Papers.arxiv_2610_18242

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

/-! ### Section 1: Global Lipschitz Continuity of `demandFlow` and BV Preservation -/

private lemma isOpen_stateDomain' : IsOpen stateDomain := by
  rw [stateDomain_def]
  exact isOpen_lt continuous_const continuous_fst

private lemma convex_stateDomain' : Convex ℝ stateDomain := by
  rw [stateDomain_def]
  exact (convex_Ioi (0 : ℝ)).linear_preimage (LinearMap.fst ℝ ℝ ℝ)

private lemma continuousOn_velocity' : ContinuousOn velocity stateDomain := by
  rw [show velocity = fun v : ℝ × ℝ ↦ v.2 / v.1 from funext velocity_def]
  exact continuousOn_snd.div continuousOn_fst fun v hv ↦ (mem_stateDomain_iff.mp hv).ne'

private def subsonicDemandFDeriv (a : ℝ) (u : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  ((a - velocity u) * Real.exp (velocity u / a - 1)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    Real.exp (velocity u / a - 1) • ContinuousLinearMap.snd ℝ ℝ ℝ

private lemma hasFDerivAt_subsonicDemand' {a : ℝ} (ha : 0 < a) {u : ℝ × ℝ}
    (hu : u ∈ stateDomain) :
    HasFDerivAt (subsonicDemand a) (subsonicDemandFDeriv a u) u := by
  have hu' := mem_stateDomain_iff.mp hu
  have hinv : HasFDerivAt (fun v : ℝ × ℝ ↦ v.1⁻¹)
      (-(u.1 ^ 2)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ) u :=
    (hasDerivAt_inv hu'.ne').comp_hasFDerivAt u hasFDerivAt_fst
  have hvel : HasFDerivAt velocity ((-(velocity u / u.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (1 / u.1) • ContinuousLinearMap.snd ℝ ℝ ℝ) u := by
    rw [show velocity = fun v : ℝ × ℝ ↦ v.2 * v.1⁻¹ from
      funext fun v ↦ by rw [velocity_def, div_eq_mul_inv]]
    refine ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := u)).mul hinv).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨dρ, dq⟩ ↦ ?_)
    simp; field_simp [hu'.ne']
  have hexp : HasFDerivAt (fun v : ℝ × ℝ ↦ Real.exp (a⁻¹ * velocity v))
      (Real.exp (a⁻¹ * velocity u) •
        (a⁻¹ • ((-(velocity u / u.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (1 / u.1) • ContinuousLinearMap.snd ℝ ℝ ℝ))) u :=
    (hvel.const_mul a⁻¹).exp
  rw [show subsonicDemand a = fun v : ℝ × ℝ ↦ (a / Real.exp 1 * v.1) * Real.exp (a⁻¹ * velocity v)
    from funext fun v ↦ by rw [subsonicDemand_def, inv_mul_eq_div]; ring]
  refine (((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := u)).const_mul
    (a / Real.exp 1)).mul hexp).congr_fderiv (ContinuousLinearMap.ext fun ⟨dρ, dq⟩ ↦ ?_)
  dsimp only [subsonicDemandFDeriv]
  simp [Real.exp_sub, inv_mul_eq_div]
  field_simp [hu'.ne', ha.ne', (Real.exp_pos 1).ne']; ring

private lemma opNorm_subsonicDemandFDeriv_le {a : ℝ} (ha : 0 < a) {u : ℝ × ℝ}
    (hvel : velocity u < a) : ‖subsonicDemandFDeriv a u‖ ≤ a + 1 := by
  set y : ℝ := 1 - velocity u / a
  have hy_pos : 0 < y := by dsimp [y]; rw [sub_pos, div_lt_one ha]; exact hvel
  have hexp_pos : 0 < Real.exp y := Real.exp_pos y
  have h1_le : 1 ≤ Real.exp y := Real.one_le_exp hy_pos.le
  have hc2_nn : 0 ≤ Real.exp (velocity u / a - 1) := (Real.exp_pos _).le
  have hc2_le : Real.exp (velocity u / a - 1) ≤ 1 := by
    rw [show velocity u / a - 1 = -y by dsimp [y]; ring, Real.exp_neg]
    exact inv_le_one_of_one_le₀ h1_le
  have hy_exp : y * Real.exp (-y) ≤ 1 := by
    rw [Real.exp_neg, mul_inv_le_iff₀ hexp_pos, one_mul]
    linarith [Real.add_one_le_exp y]
  have hc1_nn : 0 ≤ (a - velocity u) * Real.exp (velocity u / a - 1) :=
    mul_nonneg (sub_nonneg.mpr hvel.le) hc2_nn
  have hc1_le : (a - velocity u) * Real.exp (velocity u / a - 1) ≤ a := by
    have heq : (a - velocity u) * Real.exp (velocity u / a - 1) = a * (y * Real.exp (-y)) := by
      rw [show velocity u / a - 1 = -y by dsimp [y]; ring, show a - velocity u = a * y by
        dsimp [y]; field_simp [ha.ne']]
      ring
    rw [heq]
    exact mul_le_of_le_one_right ha.le hy_exp
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  dsimp only [subsonicDemandFDeriv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul, Real.norm_eq_abs]
  have hw1 : |w.1| ≤ ‖w‖ := by simpa [Real.norm_eq_abs] using norm_fst_le w
  have hw2 : |w.2| ≤ ‖w‖ := by simpa [Real.norm_eq_abs] using norm_snd_le w
  calc |((a - velocity u) * Real.exp (velocity u / a - 1)) * w.1 +
        Real.exp (velocity u / a - 1) * w.2|
      ≤ |((a - velocity u) * Real.exp (velocity u / a - 1)) * w.1| +
          |Real.exp (velocity u / a - 1) * w.2| := abs_add_le _ _
    _ = ((a - velocity u) * Real.exp (velocity u / a - 1)) * |w.1| +
          Real.exp (velocity u / a - 1) * |w.2| := by
        rw [abs_mul, abs_of_nonneg hc1_nn, abs_mul, abs_of_nonneg hc2_nn]
    _ ≤ a * ‖w‖ + 1 * ‖w‖ := add_le_add
        (mul_le_mul hc1_le hw1 (abs_nonneg _) ha.le)
        (mul_le_mul hc2_le hw2 (abs_nonneg _) zero_le_one)
    _ = (a + 1) * ‖w‖ := by ring

private lemma norm_fderivWithin_demandFlow_of_ne {a : ℝ} (ha : 0 < a) {u : ℝ × ℝ}
    (hu : u ∈ stateDomain) (hne : velocity u ≠ a) :
    ‖fderivWithin ℝ (demandFlow a) stateDomain u‖ ≤ a + 1 := by
  have hcont_vel : ContinuousAt velocity u :=
    (continuousOn_velocity' u hu).continuousAt (isOpen_stateDomain'.mem_nhds hu)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hev : demandFlow a =ᶠ[𝓝 u] subsonicDemand a := by
      filter_upwards [hcont_vel.eventually (Iio_mem_nhds hlt)] with v hv
      exact demandFlow_of_lt (Set.mem_Iio.mp hv)
    have hfd := (hasFDerivAt_subsonicDemand' ha hu).congr_of_eventuallyEq hev
    rw [fderivWithin_of_isOpen isOpen_stateDomain' hu, hfd.fderiv]
    exact opNorm_subsonicDemandFDeriv_le ha hlt
  · have hev : demandFlow a =ᶠ[𝓝 u] Prod.snd := by
      filter_upwards [hcont_vel.eventually (Ioi_mem_nhds hgt)] with v hv
      exact demandFlow_of_ge (Set.mem_Ioi.mp hv).le
    have hfd := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := u)).congr_of_eventuallyEq hev
    rw [fderivWithin_of_isOpen isOpen_stateDomain' hu, hfd.fderiv]
    refine (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ ?_).trans (by linarith)
    simpa [one_mul] using norm_snd_le w

/-- Global Lipschitz continuity of the demand function $\overline{Q}$ on $\Omega$ with Lipschitz
constant $a + 1$. -/
theorem demandFlow_lipschitzOnWith {a : ℝ} (ha : 0 < a) :
    LipschitzOnWith ⟨a + 1, by positivity⟩ (demandFlow a) stateDomain := by
  have hdiff : DifferentiableOn ℝ (demandFlow a) stateDomain :=
    (contDiffOn_one_demandFlow ha).differentiableOn one_ne_zero
  have hcont_fd : ContinuousOn (fderivWithin ℝ (demandFlow a) stateDomain) stateDomain :=
    (contDiffOn_one_demandFlow ha).continuousOn_fderivWithin isOpen_stateDomain'.uniqueDiffOn
      le_rfl
  refine convex_stateDomain'.lipschitzOnWith_of_nnNorm_fderivWithin_le hdiff fun u hu ↦ ?_
  change (‖fderivWithin ℝ (demandFlow a) stateDomain u‖ : ℝ) ≤ a + 1
  by_cases heq : velocity u = a
  · let uSeq : ℕ → ℝ × ℝ := fun n ↦ (u.1, u.2 + 1 / ((n : ℝ) + 1))
    have hu_pos : 0 < u.1 := mem_stateDomain_iff.mp hu
    have huSeq_mem : ∀ n : ℕ, uSeq n ∈ stateDomain := fun n ↦ mem_stateDomain_iff.mpr hu_pos
    have huSeq_gt : ∀ n : ℕ, a < velocity (uSeq n) := fun n ↦ by
      dsimp [uSeq]
      rw [velocity_mk, add_div, ← velocity_def u, heq]
      exact lt_add_of_pos_right a (by positivity)
    have hbound : ∀ n : ℕ, ‖fderivWithin ℝ (demandFlow a) stateDomain (uSeq n)‖ ≤ a + 1 :=
      fun n ↦ norm_fderivWithin_demandFlow_of_ne ha (huSeq_mem n) (huSeq_gt n).ne'
    have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).congr
        fun n ↦ (one_div ((n : ℝ) + 1)).symm
    have htend : Tendsto uSeq atTop (𝓝 u) := by
      have hu_eq : u = (u.1, u.2 + 0) := Prod.ext rfl (add_zero u.2).symm
      rw [hu_eq, nhds_prod_eq]
      exact tendsto_const_nhds.prodMk (tendsto_const_nhds.add hinv)
    have hfd_tend : Tendsto (fun n ↦ ‖fderivWithin ℝ (demandFlow a) stateDomain (uSeq n)‖)
        atTop (𝓝 ‖fderivWithin ℝ (demandFlow a) stateDomain u‖) :=
      ((hcont_fd u hu).norm.tendsto).comp
        (tendsto_nhdsWithin_iff.mpr ⟨htend, Eventually.of_forall huSeq_mem⟩)
    exact le_of_tendsto hfd_tend (Eventually.of_forall hbound)
  · exact norm_fderivWithin_demandFlow_of_ne ha hu heq

/-- Variation bound for `demandFlow a ∘ uL0` on any set `s` mapped into `stateDomain`. -/
theorem eVariationOn_demandFlow_le {a : ℝ} (ha : 0 < a) {uL0 : ℝ → ℝ × ℝ} {s : Set ℝ}
    (hs : MapsTo uL0 s stateDomain) :
    eVariationOn (fun t ↦ demandFlow a (uL0 t)) s ≤
      ENNReal.ofReal (a + 1) * eVariationOn uL0 s := by
  let K : ℝ≥0 := ⟨a + 1, by positivity⟩
  have hlip : LipschitzOnWith K (demandFlow a) stateDomain := demandFlow_lipschitzOnWith ha
  have heq : ENNReal.ofReal (a + 1) = (K : ℝ≥0∞) := by
    rw [ENNReal.ofReal_eq_coe_nnreal (by positivity)]
    rfl
  rw [heq]
  exact hlip.comp_eVariationOn_le hs

/-- Preservation of local bounded variation under composition with `demandFlow a`. -/
theorem locallyBoundedVariationOn_demandFlow_comp {a : ℝ} (ha : 0 < a) {uL0 : ℝ → ℝ × ℝ}
    {s : Set ℝ} (hbv : LocallyBoundedVariationOn uL0 s) (hs : ∀ t ∈ s, uL0 t ∈ stateDomain) :
    LocallyBoundedVariationOn (fun t ↦ demandFlow a (uL0 t)) s :=
  (demandFlow_lipschitzOnWith ha).comp_locallyBoundedVariationOn hs hbv

/-- Preservation of left-continuity under composition with `demandFlow a`. -/
theorem continuousWithinAt_demandFlow_left {a : ℝ} (ha : 0 < a) {uL0 : ℝ → ℝ × ℝ} {t : ℝ}
    (hu : uL0 t ∈ stateDomain) (hleft : ContinuousWithinAt uL0 (Iic t) t) :
    ContinuousWithinAt (fun s ↦ demandFlow a (uL0 s)) (Iic t) t :=
  ((continuousOn_demandFlow ha (uL0 t) hu).continuousAt
    (isOpen_stateDomain'.mem_nhds hu)).comp_continuousWithinAt hleft

/-- Well-definedness of `relayHysteresis` along a $\mathbf{BV}_{\mathrm{loc}}$, left-continuous
upstream trace `uL0` valued in $\Omega$. -/
theorem mem_relayGraphSet_demandFlow_of_bv_leftCont
    {a qStarMinus qStarPlus h₀ t : ℝ} {uL0 : ℝ → ℝ × ℝ}
    (ha : 0 < a) (ht : 0 ≤ t) (hq : qStarMinus < qStarPlus)
    (hbv : LocallyBoundedVariationOn uL0 (Icc 0 t))
    (hu : ∀ s ∈ Icc 0 t, uL0 s ∈ stateDomain)
    (hleft : ∀ s ∈ Ioc 0 t, ContinuousWithinAt uL0 (Iic s) s)
    (hinit : (demandFlow a (uL0 0), h₀) ∈ relayGraphSet qStarMinus qStarPlus) :
    LocallyBoundedVariationOn (fun s ↦ demandFlow a (uL0 s)) (Icc 0 t) ∧
      (∀ s ∈ Ioc 0 t, ContinuousWithinAt (fun r ↦ demandFlow a (uL0 r)) (Iic s) s) ∧
      (demandFlow a (uL0 t),
        relayHysteresis qStarMinus qStarPlus (fun s ↦ demandFlow a (uL0 s)) h₀ t) ∈
          relayGraphSet qStarMinus qStarPlus := by
  have hleft_Q : ∀ s ∈ Ioc 0 t, ContinuousWithinAt (fun r ↦ demandFlow a (uL0 r)) (Iic s) s :=
    fun s hs ↦ continuousWithinAt_demandFlow_left ha (hu s ⟨hs.1.le, hs.2⟩) (hleft s hs)
  exact ⟨locallyBoundedVariationOn_demandFlow_comp ha hbv hu, hleft_Q,
    mem_relayGraphSet_demandFlow_relayHysteresis ha ht hq hu hinit hleft_Q⟩

/-! ### Section 2: Valve Coupling Function and Admissibility (Section 4.2) -/

/-- Second coordinate of `couplingLeftTrace a qc uL` equals `qc`. -/
@[simp]
theorem couplingLeftTrace_snd (a qc : ℝ) (uL : ℝ × ℝ) : (couplingLeftTrace a qc uL).2 = qc := by
  rw [couplingLeftTrace_def]
  split_ifs with h
  · exact h.2.symm
  · exact hatState_snd a qc uL

/-- Second coordinate of `couplingRightTrace a qc uR` equals `qc`. -/
@[simp]
theorem couplingRightTrace_snd (a qc : ℝ) (uR : ℝ × ℝ) : (couplingRightTrace a qc uR).2 = qc := by
  rw [couplingRightTrace_def]
  split_ifs
  · exact checkState_snd a qc uR
  · rfl

/-- Membership of `couplingLeftTrace a qc uL` in $\Omega$ when
$q_{\mathrm{c}} \in [0, \overline{Q}(u_\ell)]$. -/
theorem couplingLeftTrace_mem_stateDomain {a qc : ℝ} (ha : 0 < a) {uL : ℝ × ℝ}
    (huL : uL ∈ stateDomain) (hqc : qc ∈ Icc 0 (demandFlow a uL)) :
    couplingLeftTrace a qc uL ∈ stateDomain := by
  have hmem := couplingLeftTrace_mem_gammaMinus ha huL hqc
  rw [gammaMinus_def, mem_sep_iff, mem_forwardLaxGraph_iff] at hmem
  exact mem_stateDomain_iff.mpr hmem.1.1

/-- Strict positivity of the density coordinate of `couplingLeftTrace a qc uL`. -/
theorem couplingLeftTrace_fst_pos {a qc : ℝ} (ha : 0 < a) {uL : ℝ × ℝ}
    (huL : uL ∈ stateDomain) (hqc : qc ∈ Icc 0 (demandFlow a uL)) :
    0 < (couplingLeftTrace a qc uL).1 :=
  mem_stateDomain_iff.mp (couplingLeftTrace_mem_stateDomain ha huL hqc)

/-- Membership of `couplingRightTrace a qc uR` in $\Omega$ when $q_{\mathrm{c}} \ge 0$. -/
theorem couplingRightTrace_mem_stateDomain {a qc : ℝ} (ha : 0 < a) {uR : ℝ × ℝ}
    (huR : uR ∈ stateDomain) (hqc : 0 ≤ qc) :
    couplingRightTrace a qc uR ∈ stateDomain := by
  have hmem := couplingRightTrace_mem_gammaPlus ha huR hqc
  rw [gammaPlus_def, mem_sep_iff] at hmem
  exact hmem.1

/-- Strict positivity of the density coordinate of `couplingRightTrace a qc uR`. -/
theorem couplingRightTrace_fst_pos {a qc : ℝ} (ha : 0 < a) {uR : ℝ × ℝ}
    (huR : uR ∈ stateDomain) (hqc : 0 ≤ qc) :
    0 < (couplingRightTrace a qc uR).1 :=
  mem_stateDomain_iff.mp (couplingRightTrace_mem_stateDomain ha huR hqc)

/-- The Riemann valve mode `valveCouplingMode` takes values in `{0, 1}`. -/
theorem valveCouplingMode_mem_valveModes (a qStarMinus qStarPlus : ℝ) (uL : ℝ × ℝ) {h₀ : ℝ}
    (hh₀ : h₀ ∈ valveModes) :
    valveCouplingMode a qStarMinus qStarPlus uL h₀ ∈ valveModes := by
  rw [valveCouplingMode_def]
  split_ifs
  · exact hh₀
  · exact mem_valveModes_iff.mpr (Or.inr rfl)
  · exact mem_valveModes_iff.mpr (Or.inl rfl)

/-- Range inclusion $q_{\mathrm{c}}^0(u_\ell, h_o) \in \{0\} \cup [q_*^-, q_*]$. -/
theorem valveCouplingFlow_mem_range {a qStarMinus qStar qStarPlus : ℝ}
    (hq1 : qStarMinus ≤ qStar) (hq2 : qStar ≤ qStarPlus) (uL : ℝ × ℝ) {h₀ : ℝ}
    (hh₀ : h₀ ∈ valveModes) :
    valveCouplingFlow a qStarMinus qStar qStarPlus uL h₀ ∈
      ({0} : Set ℝ) ∪ Icc qStarMinus qStar := by
  rw [valveCouplingFlow_def, valveCouplingMode_def]
  split_ifs with hIcc hgt
  · rcases mem_valveModes_iff.mp hh₀ with rfl | rfl
    · simp only [zero_mul, mem_union, mem_singleton_iff, mem_Icc, true_or]
    · simp only [one_mul, mem_union, mem_singleton_iff, mem_Icc]
      exact Or.inr ⟨le_min hq1 hIcc.1, min_le_left _ _⟩
  · simp only [one_mul, mem_union, mem_singleton_iff, mem_Icc]
    exact Or.inr ⟨le_min hq1 ((hq1.trans hq2).trans hgt.le), min_le_left _ _⟩
  · simp only [zero_mul, mem_union, mem_singleton_iff, mem_Icc, true_or]

/-- Characterization of when the valve coupling mode `valveCouplingMode` vanishes. -/
theorem valveCouplingMode_eq_zero_iff {a qStarMinus qStarPlus : ℝ}
    (hq : qStarMinus ≤ qStarPlus) (uL : ℝ × ℝ) (h₀ : ℝ) :
    valveCouplingMode a qStarMinus qStarPlus uL h₀ = 0 ↔
      demandFlow a uL < qStarMinus ∨ (demandFlow a uL ∈ Icc qStarMinus qStarPlus ∧ h₀ = 0) := by
  rw [valveCouplingMode_def]
  split_ifs with hIcc hgt
  · refine ⟨fun h ↦ Or.inr ⟨hIcc, h⟩, fun h ↦ h.elim (fun hlt ↦ absurd hlt hIcc.1.not_gt) (·.2)⟩
  · constructor
    · intro h; norm_num at h
    · rintro (hlt | ⟨hmem, _⟩)
      · exact absurd (hq.trans_lt hgt) hlt.not_gt
      · exact absurd hmem hIcc
  · constructor
    · intro _
      refine Or.inl ?_
      by_contra! hge
      exact hIcc ⟨hge, not_lt.mp hgt⟩
    · intro _; rfl

/-- Equivalence $q_{\mathrm{c}}^0(u_\ell, h_o) = 0 \iff h_{\mathrm{c}}(u_\ell, h_o) = 0$ when
$q_* > 0$. -/
theorem valveCouplingFlow_eq_zero_iff_mode {a qStarMinus qStar qStarPlus : ℝ}
    (ha : 0 < a) (hq : 0 < qStar) {uL : ℝ × ℝ} (huL : uL ∈ stateDomain) (h₀ : ℝ) :
    valveCouplingFlow a qStarMinus qStar qStarPlus uL h₀ = 0 ↔
      valveCouplingMode a qStarMinus qStarPlus uL h₀ = 0 := by
  have hmin_pos : 0 < min qStar (demandFlow a uL) := lt_min hq (demandFlow_pos ha huL)
  rw [valveCouplingFlow_def, mul_eq_zero]
  exact ⟨fun h ↦ h.resolve_right hmin_pos.ne', fun h ↦ Or.inl h⟩

/-- Full characterization of zero valve coupling flow `valveCouplingFlow`. -/
theorem valveCouplingFlow_eq_zero_iff {a qStarMinus qStar qStarPlus : ℝ}
    (ha : 0 < a) (hq : 0 < qStar) (hq12 : qStarMinus ≤ qStarPlus) {uL : ℝ × ℝ}
    (huL : uL ∈ stateDomain) (h₀ : ℝ) :
    (valveCouplingFlow a qStarMinus qStar qStarPlus uL h₀ = 0 ↔
        valveCouplingMode a qStarMinus qStarPlus uL h₀ = 0) ∧
      (valveCouplingMode a qStarMinus qStarPlus uL h₀ = 0 ↔
        demandFlow a uL < qStarMinus ∨ (demandFlow a uL ∈ Icc qStarMinus qStarPlus ∧ h₀ = 0)) :=
  ⟨valveCouplingFlow_eq_zero_iff_mode ha hq huL h₀,
    valveCouplingMode_eq_zero_iff hq12 uL h₀⟩

/-- Admissible demand bound $q_{\mathrm{c}}^0(u_\ell, h_o) \in [0, \overline{Q}(u_\ell)]$. -/
theorem valveCouplingFlow_mem_Icc_demandFlow {a qStarMinus qStar qStarPlus : ℝ}
    (ha : 0 < a) (hq : 0 ≤ qStar) {uL : ℝ × ℝ} (huL : uL ∈ stateDomain)
    {h₀ : ℝ} (hh₀ : h₀ ∈ valveModes) :
    valveCouplingFlow a qStarMinus qStar qStarPlus uL h₀ ∈ Icc 0 (demandFlow a uL) := by
  have hQ : 0 ≤ demandFlow a uL := (demandFlow_pos ha huL).le
  rw [valveCouplingFlow_def]
  rcases mem_valveModes_iff.mp (valveCouplingMode_mem_valveModes a qStarMinus qStarPlus uL hh₀)
      with hm0 | hm1
  · rw [hm0, zero_mul]
    exact ⟨le_rfl, hQ⟩
  · rw [hm1, one_mul]
    exact ⟨le_min hq hQ, min_le_right _ _⟩

/-- The valve coupling map `valveCouplingFunction a qStarMinus qStar qStarPlus` satisfies
`IsCouplingFunction` for all $a > 0$ and $q_* \ge 0$. -/
theorem isCouplingFunction_valveCouplingFunction {a qStarMinus qStar qStarPlus : ℝ}
    (ha : 0 < a) (hq : 0 ≤ qStar) :
    IsCouplingFunction a (valveCouplingFunction a qStarMinus qStar qStarPlus) := by
  rw [isCouplingFunction_def]
  let qcZero : (ℝ × ℝ) × ℝ → ℝ :=
    fun p ↦ valveCouplingFlow a qStarMinus qStar qStarPlus p.1 p.2
  let hc : (ℝ × ℝ) × ℝ → ℝ := fun p ↦ valveCouplingMode a qStarMinus qStarPlus p.1 p.2
  let ρcMinus : (ℝ × ℝ) × ℝ → ℝ := fun p ↦ (couplingLeftTrace a (qcZero p) p.1).1
  let ρcPlus : (ℝ × ℝ) × (ℝ × ℝ) × ℝ → ℝ :=
    fun p ↦ (couplingRightTrace a (qcZero (p.1, p.2.2)) p.2.1).1
  refine ⟨ρcMinus, ρcPlus, qcZero, hc, fun uL huL uR huR h₀ hh₀ ↦ ?_⟩
  have hqc : qcZero (uL, h₀) ∈ Icc 0 (demandFlow a uL) :=
    valveCouplingFlow_mem_Icc_demandFlow ha hq huL hh₀
  have hgm : couplingLeftTrace a (qcZero (uL, h₀)) uL ∈ gammaMinus a uL :=
    couplingLeftTrace_mem_gammaMinus ha huL hqc
  have hgp : couplingRightTrace a (qcZero (uL, h₀)) uR ∈ gammaPlus a uR :=
    couplingRightTrace_mem_gammaPlus ha huR hqc.1
  have hL_eq : (ρcMinus (uL, h₀), qcZero (uL, h₀)) = couplingLeftTrace a (qcZero (uL, h₀)) uL :=
    Prod.ext rfl (couplingLeftTrace_snd a (qcZero (uL, h₀)) uL).symm
  have hR_eq :
      (ρcPlus (uL, uR, h₀), qcZero (uL, h₀)) = couplingRightTrace a (qcZero (uL, h₀)) uR :=
    Prod.ext rfl (couplingRightTrace_snd a (qcZero (uL, h₀)) uR).symm
  refine ⟨couplingLeftTrace_fst_pos ha huL hqc, couplingRightTrace_fst_pos ha huR hqc.1,
    valveCouplingMode_mem_valveModes a qStarMinus qStarPlus uL hh₀, ?_, hL_eq ▸ hgm, hqc,
    hR_eq ▸ hgp, fun h0 ↦ ?_⟩
  · rw [valveCouplingFunction_def, hL_eq, hR_eq]
  · change valveCouplingMode a qStarMinus qStarPlus uL h₀ = 0 at h0
    dsimp [qcZero]
    rw [valveCouplingFlow_def, h0, zero_mul]

/-- The valve c-Riemann solver `valveCRiemannSolver` stays in $\Omega \times \{0, 1\}$. -/
theorem valveCRiemannSolver_mem_stateDomain {a qStarMinus qStar qStarPlus : ℝ}
    (ha : 0 < a) (hq : 0 ≤ qStar) {uL uR : ℝ × ℝ} (huL : uL ∈ stateDomain)
    (huR : uR ∈ stateDomain) {h₀ : ℝ} (hh₀ : h₀ ∈ valveModes) (ξ : ℝ) :
    (valveCRiemannSolver a qStarMinus qStar qStarPlus uL uR h₀ ξ).1 ∈ stateDomain ∧
      (valveCRiemannSolver a qStarMinus qStar qStarPlus uL uR h₀ ξ).2 ∈ valveModes := by
  have hqc : valveCouplingFlow a qStarMinus qStar qStarPlus uL h₀ ∈ Icc 0 (demandFlow a uL) :=
    valveCouplingFlow_mem_Icc_demandFlow ha hq huL hh₀
  have hL := couplingLeftTrace_mem_stateDomain ha huL hqc
  have hR := couplingRightTrace_mem_stateDomain ha huR hqc.1
  have hm := valveCouplingMode_mem_valveModes a qStarMinus qStarPlus uL hh₀
  rw [valveCRiemannSolver_def]
  by_cases hξ : ξ < 0
  · rw [cRiemannSolver_of_lt hξ, valveCouplingFunction_def]
    exact ⟨standardRiemannSolver_mem_stateDomain ha huL hL ξ, hm⟩
  · rw [cRiemannSolver_of_nonneg (not_lt.mp hξ), valveCouplingFunction_def]
    exact ⟨standardRiemannSolver_mem_stateDomain ha hR huR ξ, hm⟩

/-! ### Section 3: Proposition 4.7 (`p:equi`) and Counterexamples -/

private lemma laxIntersectionState_self {a : ℝ} (ha : 0 < a) {u : ℝ × ℝ} (hu : u ∈ stateDomain) :
    laxIntersectionState a u u = u := by
  have hfl : u ∈ forwardLaxGraph a 1 u :=
    (mem_forwardLaxGraph_iff _ _ _ _).mpr
      ⟨mem_stateDomain_iff.mp hu, (forwardLaxCurve_eq_self hu).symm⟩
  have hbl : u ∈ backwardLaxGraph a 2 u :=
    (mem_backwardLaxGraph_iff _ _ _ _).mpr
      ⟨mem_stateDomain_iff.mp hu, (backwardLaxCurve_eq_self hu).symm⟩
  exact (laxIntersectionState_unique ha hu hu hfl hbl).symm

private lemma standardRiemannSolver_self {a : ℝ} (ha : 0 < a) {u : ℝ × ℝ}
    (hu : u ∈ stateDomain) (ξ : ℝ) : standardRiemannSolver a u u ξ = u := by
  have hmid := laxIntersectionState_self ha hu
  rw [standardRiemannSolver_def]
  dsimp only
  rw [hmid, standardRiemannWave2_def]
  split_ifs <;> rfl

private lemma mem_gammaMinus_self_iff {a : ℝ} (ha : 0 < a) {u : ℝ × ℝ}
    (hu : u ∈ stateDomain) : u ∈ gammaMinus a u ↔ 0 ≤ velocity u := by
  have hl : leftTrace (standardRiemannSolver a u u) 0 = u := by
    rw [(tendsto_standardRiemannSolver_leftTrace ha hu hu 0).2]
    dsimp only
    rw [laxIntersectionState_self ha hu]
    simp only [lt_irrefl, false_and, ↓reduceIte]
    exact standardRiemannSolver_self ha hu 0
  rw [← prop_korn_iff ha hu hu, hl]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨rfl, h⟩⟩

private lemma mem_gammaPlus_self_iff {a : ℝ} (ha : 0 < a) {u : ℝ × ℝ}
    (hu : u ∈ stateDomain) : u ∈ gammaPlus a u ↔ velocity u ∈ Icc 0 a := by
  have hr : rightTrace (standardRiemannSolver a u u) 0 = u := by
    rw [(tendsto_standardRiemannSolver_rightTrace ha hu hu 0).2]
    exact standardRiemannSolver_self ha hu 0
  rw [← prop_loathe_iff ha hu hu, hr]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨rfl, h⟩⟩

/-- Exact characterization of fixed points of `valveCouplingFunction`. -/
theorem valveCouplingFunction_fixedPoint_iff {a qStarMinus qStar qStarPlus : ℝ}
    (ha : 0 < a) (hq : 0 ≤ qStar) {uMinus uPlus : ℝ × ℝ}
    (huMinus : uMinus ∈ stateDomain) (huPlus : uPlus ∈ stateDomain)
    {ht : ℝ} (hht : ht ∈ valveModes) :
    valveCouplingFunction a qStarMinus qStar qStarPlus (uMinus, uPlus, ht) =
        (uMinus, uPlus, ht) ↔
      ht = valveCouplingMode a qStarMinus qStarPlus uMinus ht ∧
        uMinus.2 = ht * min qStar (demandFlow a uMinus) ∧
        uPlus.2 = uMinus.2 ∧
        velocity uPlus ≤ a := by
  set qc := valveCouplingFlow a qStarMinus qStar qStarPlus uMinus ht
  have hqc : qc ∈ Icc 0 (demandFlow a uMinus) :=
    valveCouplingFlow_mem_Icc_demandFlow ha hq huMinus hht
  constructor
  · intro hfp
    rw [valveCouplingFunction_def] at hfp
    have hL : couplingLeftTrace a qc uMinus = uMinus := congrArg Prod.fst hfp
    have hR : couplingRightTrace a qc uPlus = uPlus := congrArg (fun p ↦ p.2.1) hfp
    have hm : valveCouplingMode a qStarMinus qStarPlus uMinus ht = ht :=
      congrArg (fun p ↦ p.2.2) hfp
    have hL_snd :=
      ((mem_gammaMinus_and_snd_iff_eq_couplingLeftTrace ha huMinus hqc).mpr hL.symm).2
    have hR_prop := (mem_gammaPlus_and_snd_iff_eq_couplingRightTrace ha huPlus hqc.1).mpr hR.symm
    have hvel := (mem_gammaPlus_self_iff ha huPlus).mp hR_prop.1
    refine ⟨hm.symm, ?_, hR_prop.2.trans hL_snd.symm, hvel.2⟩
    simpa [qc, valveCouplingFlow_def, hm] using hL_snd
  · rintro ⟨hm, hqm, hqp, hvel⟩
    have hqc_eq : qc = uMinus.2 := by
      dsimp [qc]
      rw [valveCouplingFlow_def, ← hm, hqm]
    have hqc_nn : 0 ≤ uMinus.2 := hqc_eq ▸ hqc.1
    have hvel_m : 0 ≤ velocity uMinus := by
      rw [velocity_def]
      exact div_nonneg hqc_nn (mem_stateDomain_iff.mp huMinus).le
    have hvel_p : 0 ≤ velocity uPlus := by
      rw [velocity_def]
      exact div_nonneg (hqp.symm ▸ hqc_nn) (mem_stateDomain_iff.mp huPlus).le
    have hgm : uMinus ∈ gammaMinus a uMinus := (mem_gammaMinus_self_iff ha huMinus).mpr hvel_m
    have hgp : uPlus ∈ gammaPlus a uPlus :=
      (mem_gammaPlus_self_iff ha huPlus).mpr ⟨hvel_p, hvel⟩
    have hL : uMinus = couplingLeftTrace a qc uMinus :=
      (mem_gammaMinus_and_snd_iff_eq_couplingLeftTrace ha huMinus hqc).mp ⟨hgm, hqc_eq.symm⟩
    have hR : uPlus = couplingRightTrace a qc uPlus :=
      (mem_gammaPlus_and_snd_iff_eq_couplingRightTrace ha huPlus hqc.1).mp
        ⟨hgp, hqp.trans hqc_eq.symm⟩
    rw [valveCouplingFunction_def]
    exact Prod.ext hL.symm (Prod.ext hR.symm hm.symm)

/-- Forward direction `\eqref{e:Moodring1} => \eqref{e:Moodring2}` of Proposition 4.7
(`\label{p:equi}`, `arXiv:2610.18242v1`, L1209–1225) when the upstream spatial trace
$s \mapsto u(s, 0^-)$ is left-continuous on $(0, t]$ and valued in $\Omega$ on $[0, t]$. -/
theorem prop_equi_forward {a qStarMinus qStar qStarPlus : ℝ}
    (ha : 0 < a) (hq_thr : qStarMinus < qStarPlus) (hq_nn : 0 ≤ qStar)
    {u₀ : ℝ → ℝ × ℝ} {h₀ : ℝ} {u : ℝ → ℝ → ℝ × ℝ} {h : ℝ → ℝ}
    (hcsol : IsGlobalCSolution a u₀ h₀ u h) {t : ℝ} (ht : 0 < t)
    (hdom : ∀ s ∈ Icc 0 t, leftTrace (u s) 0 ∈ stateDomain)
    (hleft : ∀ s ∈ Ioc 0 t, ContinuousWithinAt (fun r ↦ leftTrace (u r) 0) (Iic s) s)
    (hPlus_dom : rightTrace (u t) 0 ∈ stateDomain)
    (hq_eq : (leftTrace (u t) 0).2 = (rightTrace (u t) 0).2)
    (h1 : h t = relayHysteresis qStarMinus qStarPlus
      (fun s ↦ demandFlow a (leftTrace (u s) 0)) h₀ t)
    (h2 : (leftTrace (u t) 0).2 = h t * min qStar (demandFlow a (leftTrace (u t) 0)))
    (h3 : velocity (rightTrace (u t) 0) ≤ a) :
    valveCouplingFunction a qStarMinus qStar qStarPlus
      (leftTrace (u t) 0, rightTrace (u t) 0, h t) =
      (leftTrace (u t) 0, rightTrace (u t) 0, h t) := by
  have ht_mode : h t ∈ valveModes :=
    ((isGlobalCSolution_def a u₀ h₀ u h).mp hcsol).2.2.2.2.2.2.2.1 t ht.le
  set η : ℝ → ℝ := fun s ↦ demandFlow a (leftTrace (u s) 0)
  have hpos : ∀ s ∈ Icc 0 t, 0 < η s := fun s hs ↦ demandFlow_pos ha (hdom s hs)
  have hleft_Q : ∀ s ∈ Ioc 0 t, ContinuousWithinAt η (Iic s) s := fun s hs ↦
    continuousWithinAt_demandFlow_left ha (hdom s ⟨hs.1.le, hs.2⟩) (hleft s hs)
  have hmode : h t = valveCouplingMode a qStarMinus qStarPlus (leftTrace (u t) 0) (h t) := by
    rw [valveCouplingMode_def]
    rcases relayHysteresis_operating_classification (h₀ := h₀) ht.le hq_thr hpos hleft_Q with
      ⟨_, _, hIcc, _⟩ | ⟨_, hge, hH⟩ | ⟨_, hIoc, hH⟩
    · exact (ite_eq_left_iff.mpr fun hnot ↦ absurd (hIcc t ⟨ht.le, le_rfl⟩) hnot).symm
    · rw [h1, hH]
      split_ifs with hm _
      · rfl
      · rfl
      · exact absurd ⟨hge, not_lt.mp ‹_›⟩ hm
    · rw [h1, hH]
      split_ifs with _ hgt
      · rfl
      · exact absurd hgt hIoc.2.not_gt
      · rfl
  exact (valveCouplingFunction_fixedPoint_iff ha hq_nn (hdom t ⟨ht.le, le_rfl⟩) hPlus_dom
    ht_mode).mpr ⟨hmode, h2, hq_eq.symm, h3⟩

/-- Sharp instantaneous equivalence for `\eqref{e:Moodring2}` on a global c-solution at a fixed
time $t > 0$ where the spatial traces at $x = 0$ belong to $\Omega$ and satisfy mass conservation.
-/
theorem prop_equi_instantaneous_iff {a qStarMinus qStar qStarPlus : ℝ}
    (ha : 0 < a) (hq_nn : 0 ≤ qStar)
    {u₀ : ℝ → ℝ × ℝ} {h₀ : ℝ} {u : ℝ → ℝ → ℝ × ℝ} {h : ℝ → ℝ}
    (hcsol : IsGlobalCSolution a u₀ h₀ u h) {t : ℝ} (ht : 0 < t)
    (hMinus_dom : leftTrace (u t) 0 ∈ stateDomain)
    (hPlus_dom : rightTrace (u t) 0 ∈ stateDomain)
    (hq_eq : (leftTrace (u t) 0).2 = (rightTrace (u t) 0).2) :
    valveCouplingFunction a qStarMinus qStar qStarPlus
        (leftTrace (u t) 0, rightTrace (u t) 0, h t) =
        (leftTrace (u t) 0, rightTrace (u t) 0, h t) ↔
      h t = valveCouplingMode a qStarMinus qStarPlus (leftTrace (u t) 0) (h t) ∧
        (leftTrace (u t) 0).2 = h t * min qStar (demandFlow a (leftTrace (u t) 0)) ∧
        velocity (rightTrace (u t) 0) ≤ a := by
  have ht_mode : h t ∈ valveModes :=
    ((isGlobalCSolution_def a u₀ h₀ u h).mp hcsol).2.2.2.2.2.2.2.1 t ht.le
  rw [valveCouplingFunction_fixedPoint_iff ha hq_nn hMinus_dom hPlus_dom ht_mode]
  exact ⟨fun ⟨h1, h2, _, h4⟩ ↦ ⟨h1, h2, h4⟩, fun ⟨h1, h2, h4⟩ ↦ ⟨h1, h2, hq_eq.symm, h4⟩⟩

/-- Almost-everywhere instantaneous equivalence for `\eqref{e:Moodring2}` on any global
c-solution. -/
theorem prop_equi_instantaneous_ae_iff {a qStarMinus qStar qStarPlus : ℝ}
    (ha : 0 < a) (hq_nn : 0 ≤ qStar)
    {u₀ : ℝ → ℝ × ℝ} {h₀ : ℝ} {u : ℝ → ℝ → ℝ × ℝ} {h : ℝ → ℝ}
    (hcsol : IsGlobalCSolution a u₀ h₀ u h) :
    ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      valveCouplingFunction a qStarMinus qStar qStarPlus
          (leftTrace (u t) 0, rightTrace (u t) 0, h t) =
          (leftTrace (u t) 0, rightTrace (u t) 0, h t) ↔
        h t = valveCouplingMode a qStarMinus qStarPlus (leftTrace (u t) 0) (h t) ∧
          (leftTrace (u t) 0).2 = h t * min qStar (demandFlow a (leftTrace (u t) 0)) ∧
          velocity (rightTrace (u t) 0) ≤ a := by
  have htr := ((isGlobalCSolution_def a u₀ h₀ u h).mp hcsol).2.2.2.2.2.2.2.2.2.2.2.2
  filter_upwards [ae_restrict_mem measurableSet_Ioi, htr] with t ht
    ⟨⟨uM, huM, htM⟩, ⟨uP, huP, htP⟩, hq_eq, _⟩
  have hl_eq : leftTrace (u t) 0 = uM := by rw [leftTrace_def]; exact htM.limUnder_eq
  have hr_eq : rightTrace (u t) 0 = uP := by rw [rightTrace_def]; exact htP.limUnder_eq
  exact prop_equi_instantaneous_iff ha hq_nn hcsol ht (hl_eq ▸ huM) (hr_eq ▸ huP) hq_eq

private lemma exp_one_lt_three' : Real.exp 1 < 3 := by
  have h1 : (9 / 10 : ℝ) ≤ Real.exp (-(1 / 10 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 10 : ℝ))]
  have h2 : Real.exp (1 / 10 : ℝ) ≤ 10 / 9 := by
    rw [← inv_inv (10 / 9 : ℝ), show ((10 / 9 : ℝ)⁻¹) = 9 / 10 by norm_num]
    rw [show (1 / 10 : ℝ) = -(-(1 / 10 : ℝ)) by ring, Real.exp_neg]
    exact inv_anti₀ (by positivity) h1
  have hpow : (Real.exp (1 / 10 : ℝ)) ^ 10 ≤ (10 / 9 : ℝ) ^ 10 :=
    pow_le_pow_left₀ (Real.exp_pos _).le h2 10
  have hexp : (Real.exp (1 / 10 : ℝ)) ^ 10 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [hexp] at hpow
  exact hpow.trans_lt (by norm_num)

private lemma two_le_exp_one' : (2 : ℝ) ≤ Real.exp 1 := by
  linarith [Real.add_one_le_exp (1 : ℝ)]

/-- Erratum 2 counterexample (`\label{p:equi}`, `arXiv:2610.18242v1`, L1209–1225): for the
constant equilibrium global c-solution $u \equiv (3, 0)$ with $a = 2$, $q_*^- = 2$, $q_* = 3$,
$q_*^+ = 4$, initial mode $h_o = 1$, and $h(t) = 0$ for $t > 0$, condition `\eqref{e:Moodring2}`
holds at $t = 1$ while `\eqref{e:Moodring1}` fails because
$H[\overline{Q}(u(\cdot, 0^-)), h_o](1) = 1 \neq 0 = h(1)$. -/
theorem prop_equi_counterexample :
    let a : ℝ := 2
    let qStarMinus : ℝ := 2
    let qStar : ℝ := 3
    let qStarPlus : ℝ := 4
    let u₀ : ℝ → ℝ × ℝ := fun _ ↦ (3, 0)
    let h₀ : ℝ := 1
    let u : ℝ → ℝ → ℝ × ℝ := fun _ _ ↦ (3, 0)
    let h : ℝ → ℝ := fun t ↦ if t = 0 then 1 else 0
    0 < a ∧ 0 < qStarMinus ∧ qStarMinus < qStar ∧ qStar < qStarPlus ∧
      IsGlobalCSolution a u₀ h₀ u h ∧
      (∀ s ∈ Icc (0 : ℝ) 1, leftTrace (u s) 0 ∈ stateDomain) ∧
      (∀ s ∈ Ioc (0 : ℝ) 1, ContinuousWithinAt (fun r ↦ leftTrace (u r) 0) (Iic s) s) ∧
      rightTrace (u 1) 0 ∈ stateDomain ∧
      (leftTrace (u 1) 0).2 = (rightTrace (u 1) 0).2 ∧
      valveCouplingFunction a qStarMinus qStar qStarPlus
          (leftTrace (u 1) 0, rightTrace (u 1) 0, h 1) =
        (leftTrace (u 1) 0, rightTrace (u 1) 0, h 1) ∧
      h 1 ≠ relayHysteresis qStarMinus qStarPlus
        (fun s ↦ demandFlow a (leftTrace (u s) 0)) h₀ 1 := by
  intro a qStarMinus qStar qStarPlus u₀ h₀ u h
  have hu_dom : ((3 : ℝ), (0 : ℝ)) ∈ stateDomain := mem_stateDomain_iff.mpr (by norm_num)
  have hu_eq : u = standardRiemannEvolution 2 (3, 0) (3, 0) := by
    funext t x
    dsimp [u]
    rw [standardRiemannEvolution_def]
    split_ifs
    · rw [riemannInitialDatum_def]; split_ifs <;> rfl
    · exact (standardRiemannSolver_self (by norm_num) hu_dom _).symm
  have hu₀_eq : u₀ = riemannInitialDatum (3, 0) (3, 0) := by
    funext x
    dsimp [u₀]
    rw [riemannInitialDatum_def]; split_ifs <;> rfl
  have hent := isEntropySolution_standardRiemannEvolution (a := 2) (by norm_num) hu_dom hu_dom
  rw [← hu_eq, ← hu₀_eq] at hent
  have hweak := (isWeakSolution_def 2 u₀ u).mp ((isEntropySolution_def 2 u₀ u).mp hent).1
  have htraj := (isContinuousBVLocTrajectory_def 2 u).mp hweak.1
  have hbv2d : IsBV2DLocOnPosTime u := by
    refine isBV2DLocOnPosTime_of_selfSimilar (F := fun _ : ℝ ↦ ((3 : ℝ), (0 : ℝ)))
      (fun _ _ _ ↦ rfl) ?_ measurable_const ⟨1, one_pos, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
    rw [BoundedVariationOn, eVariationOn.constant_on (fun _ ⟨_, _, h1⟩ _ ⟨_, _, h2⟩ ↦ h1 ▸ h2)]
    exact ENNReal.zero_ne_top
  have hmem_h : MemLp h ⊤ (volume.restrict (Ici (0 : ℝ))) := by
    have hm : Measurable h := Measurable.ite (MeasurableSet.singleton 0) measurable_const
      measurable_const
    exact memLp_top_of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun t ↦ by
      dsimp [h]; split_ifs <;> norm_num)
  have hl_eq : ∀ s : ℝ, leftTrace (u s) 0 = (3, 0) := fun s ↦ by
    rw [leftTrace_def]
    exact (tendsto_const_nhds (x := ((3 : ℝ), (0 : ℝ)))).limUnder_eq
  have hr_eq : ∀ s : ℝ, rightTrace (u s) 0 = (3, 0) := fun s ↦ by
    rw [rightTrace_def]
    exact (tendsto_const_nhds (x := ((3 : ℝ), (0 : ℝ)))).limUnder_eq
  have hcsol : IsGlobalCSolution a u₀ h₀ u h := by
    rw [isGlobalCSolution_def]
    refine ⟨htraj.1 0 le_rfl, mem_valveModes_iff.mpr (Or.inr rfl), fun _ _ _ ↦ hu_dom, hbv2d,
      htraj.2.2.1, htraj.2.2.2, hmem_h, fun t _ ↦ by
        dsimp [h]; split_ifs <;> exact mem_valveModes_iff.mpr (by simp),
      fun _ ↦ rfl, by simp [h, h₀],
      fun φ hφ hcφ _ ↦ hweak.2.2 φ hφ hcφ,
      fun E Q hEQ φ hφ hcφ hsupp hnn ↦ ((isEntropySolution_def 2 u₀ u).mp hent).2 E Q hEQ φ hφ
        hcφ (hsupp.trans (prod_mono_right (subset_univ _))) hnn, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    refine ⟨⟨(3, 0), hu_dom, tendsto_const_nhds⟩, ⟨(3, 0), hu_dom, tendsto_const_nhds⟩,
      by rw [hl_eq t, hr_eq t], fun _ ↦ by rw [hl_eq t]⟩
  have hQ_val : demandFlow 2 (3, 0) = 6 / Real.exp 1 := by
    have hv : velocity (3, 0) < 2 := by rw [velocity_mk]; norm_num
    rw [demandFlow_of_lt hv, subsonicDemand_def, velocity_mk]
    norm_num
  have hQ_Icc : demandFlow 2 (3, 0) ∈ Icc 2 4 := by
    rw [hQ_val]
    refine ⟨(le_div_iff₀ (Real.exp_pos 1)).mpr ?_, (div_le_iff₀ (Real.exp_pos 1)).mpr ?_⟩
    · linarith [exp_one_lt_three']
    · linarith [two_le_exp_one']
  have h1_val : h 1 = 0 := by dsimp [h]; norm_num
  have hfp : valveCouplingFunction a qStarMinus qStar qStarPlus
      (leftTrace (u 1) 0, rightTrace (u 1) 0, h 1) =
      (leftTrace (u 1) 0, rightTrace (u 1) 0, h 1) := by
    rw [hl_eq 1, hr_eq 1, h1_val]
    refine (valveCouplingFunction_fixedPoint_iff (by norm_num) (by norm_num) hu_dom hu_dom
      (mem_valveModes_iff.mpr (Or.inl rfl))).mpr ⟨?_, ?_, rfl, ?_⟩
    · rw [valveCouplingMode_def]
      exact (ite_eq_left_iff.mpr fun hnot ↦ absurd hQ_Icc hnot).symm
    · norm_num
    · rw [velocity_mk]; norm_num
  have hM_emp : lowerHistorySet 2 (fun s ↦ demandFlow 2 (leftTrace (u s) 0)) 1 = ∅ := by
    ext s; simp only [mem_lowerHistorySet_iff, hl_eq, mem_empty_iff_false, iff_false, not_and]
    intro _; exact not_lt_of_ge hQ_Icc.1
  have hP_emp : upperHistorySet 4 (fun s ↦ demandFlow 2 (leftTrace (u s) 0)) 1 = ∅ := by
    ext s; simp only [mem_upperHistorySet_iff, hl_eq, mem_empty_iff_false, iff_false, not_and]
    intro _; exact not_lt_of_ge hQ_Icc.2
  have hH_val : relayHysteresis 2 4 (fun s ↦ demandFlow 2 (leftTrace (u s) 0)) 1 1 = 1 :=
    relayHysteresis_eq_init_of_empty hM_emp hP_emp
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, hcsol,
    fun s _ ↦ hl_eq s ▸ hu_dom,
    fun s _ ↦ continuousWithinAt_const.congr (fun r _ ↦ hl_eq r) (hl_eq s),
    hr_eq 1 ▸ hu_dom, by rw [hl_eq 1, hr_eq 1], hfp, ?_⟩
  rw [h1_val, hH_val]
  norm_num

/-- Necessity of left-continuity for `\eqref{e:Moodring1} => \eqref{e:Moodring2}`: without
left-continuity of the upstream state at $t = 1$, `relayHysteresis` can stay closed ($0$) while
`valveCouplingMode` switches open ($1$). -/
theorem relayHysteresis_not_fixedPoint_without_leftCont :
    let a : ℝ := 2
    let qStarMinus : ℝ := 2
    let qStarPlus : ℝ := 4
    let h₀ : ℝ := 0
    let uL0 : ℝ → ℝ × ℝ := fun s ↦ if s < 1 then (1, 0) else (6, 0)
    (∀ s, uL0 s ∈ stateDomain) ∧
      relayHysteresis qStarMinus qStarPlus (fun s ↦ demandFlow a (uL0 s)) h₀ 1 = 0 ∧
      valveCouplingMode a qStarMinus qStarPlus (uL0 1)
        (relayHysteresis qStarMinus qStarPlus (fun s ↦ demandFlow a (uL0 s)) h₀ 1) = 1 := by
  intro a qStarMinus qStarPlus h₀ uL0
  have hu_dom : ∀ s, uL0 s ∈ stateDomain := fun s ↦ by
    dsimp [uL0]; split_ifs <;> rw [mem_stateDomain_iff] <;> norm_num
  have hQ_low : demandFlow 2 (1, 0) < 2 := by
    have hv : velocity (1, 0) < 2 := by rw [velocity_mk]; norm_num
    rw [demandFlow_of_lt hv, subsonicDemand_def, velocity_mk]
    dsimp only
    rw [zero_div, zero_div, Real.exp_zero, mul_one, mul_one]
    exact ((div_le_one (Real.exp_pos 1)).mpr two_le_exp_one').trans_lt (by norm_num)
  have hQ_high : 4 < demandFlow 2 (6, 0) := by
    have hv : velocity (6, 0) < 2 := by rw [velocity_mk]; norm_num
    rw [demandFlow_of_lt hv, subsonicDemand_def, velocity_mk]
    dsimp only
    rw [zero_div, zero_div, Real.exp_zero, mul_one]
    have hlt : 4 < 12 / Real.exp 1 := (lt_div_iff₀ (Real.exp_pos 1)).mpr
      (by linarith [exp_one_lt_three'])
    linarith
  have hM_eq : lowerHistorySet 2 (fun s ↦ demandFlow 2 (uL0 s)) 1 = Ico 0 1 := by
    ext s
    simp only [mem_lowerHistorySet_iff, mem_Icc, mem_Ico, uL0]
    constructor
    · rintro ⟨⟨hs0, hs1⟩, hlt⟩
      refine ⟨hs0, ?_⟩
      by_contra! hge
      rw [ite_eq_right_iff.mpr fun hlt1 ↦ absurd hlt1 (not_lt.mpr hge)] at hlt
      exact hQ_high.not_ge (hlt.le.trans (by norm_num))
    · rintro ⟨hs0, hs1⟩
      refine ⟨⟨hs0, hs1.le⟩, ?_⟩
      rw [ite_eq_left_iff.mpr fun hge ↦ absurd hs1 hge]
      exact hQ_low
  have hP_eq : upperHistorySet 4 (fun s ↦ demandFlow 2 (uL0 s)) 1 = {1} := by
    ext s
    simp only [mem_upperHistorySet_iff, mem_Icc, mem_singleton_iff, uL0]
    constructor
    · rintro ⟨⟨_, hs1⟩, hgt⟩
      refine le_antisymm hs1 ?_
      by_contra! hlt
      rw [ite_eq_left_iff.mpr fun hge ↦ absurd hlt hge] at hgt
      exact hQ_low.not_ge ((by norm_num : (2 : ℝ) ≤ 4).trans hgt.le)
    · rintro rfl
      refine ⟨⟨zero_le_one, le_rfl⟩, ?_⟩
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl 1)]
      exact hQ_high
  have hM_ne : lowerHistorySet 2 (fun s ↦ demandFlow 2 (uL0 s)) 1 ≠ ∅ := by
    rw [hM_eq]
    exact nonempty_iff_ne_empty.mp ⟨0, le_rfl, zero_lt_one⟩
  have hsupM : historySup (lowerHistorySet 2 (fun s ↦ demandFlow 2 (uL0 s)) 1) = (1 : EReal) := by
    rw [hM_eq, historySup_eq_coe_sSup (⟨0, le_rfl, zero_lt_one⟩ : (Ico (0 : ℝ) 1).Nonempty)
      bddAbove_Ico, csSup_Ico zero_lt_one]
    rfl
  have hsupP : historySup (upperHistorySet 4 (fun s ↦ demandFlow 2 (uL0 s)) 1) = (1 : EReal) := by
    rw [hP_eq, historySup_eq_coe_sSup (singleton_nonempty (1 : ℝ)) bddAbove_singleton,
      csSup_singleton]
    rfl
  have hH_eq : relayHysteresis 2 4 (fun s ↦ demandFlow 2 (uL0 s)) 0 1 = 0 := by
    rw [relayHysteresis_def]
    dsimp only
    rw [ite_eq_right_iff.mpr fun ⟨hm, _⟩ ↦ absurd hm hM_ne,
      ite_eq_right_iff.mpr fun hlt ↦ by rw [hsupM, hsupP] at hlt; exact absurd hlt (lt_irrefl _)]
  have hmode : valveCouplingMode 2 2 4 (uL0 1) 0 = 1 := by
    have hu1 : uL0 1 = (6, 0) := by dsimp [uL0]; simp
    rw [valveCouplingMode_def, hu1]
    have hnotIcc : ¬ demandFlow 2 (6, 0) ∈ Icc 2 4 := fun hmem ↦ hQ_high.not_ge hmem.2
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnotIcc]
    exact ite_eq_left_iff.mpr fun hnot ↦ absurd hQ_high hnot
  exact ⟨hu_dom, hH_eq, by rw [hH_eq]; exact hmode⟩

end Papers.arxiv_2610_18242

end
