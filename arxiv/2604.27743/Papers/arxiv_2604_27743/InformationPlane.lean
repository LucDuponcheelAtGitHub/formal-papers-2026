module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Domb,
   "Why Self-Supervised Encoders Want to Be Normal", arXiv:2604.27743 (v2),
   https://arxiv.org/abs/2604.27743. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2604_27743.RateDistortion
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The Information Plane, IB Curve Concavity, Tangents, and Phase Transition

Formalization of Remark 1, Section 4 (Sections 4.1--4.3, Theorem 2,
Proposition 3, Examples 2 & 3), and Appendices B, C, and D of arXiv:2604.27743v2 under standard
Lean axioms.

## Source correspondence

* `\label{rem:beta_slope}` -> `JointDist.hasDerivAt_ibCurveFun_eq_inv_beta`,
  `JointDist.hasDerivAt_rateDistortionFun_eq_neg_beta`
* `\label{sec:achievable}`, `\eqref{eq:converse}`, `\eqref{eq:gap_identity}`, `\eqref{eq:ts_slope}`
  -> `JointDist.converseRegion`, `JointDist.rate_predInfo_mem_converseRegion`,
  `JointDist.rate_sub_predInfo_eq_condRateXWgivenY`, `JointDist.ibCurveFun_zero`,
  `JointDist.ibCurveFun_entropyX`, `JointDist.rateDistortionFun_mutualInfoXY`,
  `JointDist.entropyW_eq_mutualInfoXY_add_condEntropyWY`, `JointDist.timeShareSlope_le_one`
* `\label{thm:convex}`, `\eqref{eq:ib_curve_def}`, `\eqref{eq:ib_rd}`, `\label{app:convexity}` ->
  `Encoder.timeShare`, `JointDist.rate_timeShare`, `JointDist.expectedDistortion_timeShare`,
  `JointDist.predInfo_timeShare`, `JointDist.convexOn_rateDistortionFun`,
  `JointDist.concaveOn_ibCurveFun`, `JointDist.convexOn_minDistortionFun`,
  `JointDist.antitoneOn_rateDistortionFun`, `JointDist.monotoneOn_ibCurveFun`,
  `JointDist.ibCurveFun_add_minDistortionFun`
* `\label{app:flat_portion}` -> `JointDist.ibCurveFun_eq_mutualInfoXY_of_ge_rateDistortionFun_zero`,
  `JointDist.minDistortionFun_eq_zero_of_ge_rateDistortionFun_zero`,
  `JointDist.exists_strictly_better_of_rate_gt_rateDistortionFun_zero`,
  `JointDist.predInfo_augmented_eq_mutualInfoXY`, `JointDist.rate_augmented_id_eq_entropyX`
* `\eqref{eq:lagrangian_rearranged}`, `\eqref{eq:ib_tangent}`, `\eqref{eq:c_nondecreasing}` ->
  `JointDist.rdLagrangian_eq_rate_sub_beta_predInfo`, `JointDist.ibIntercept`,
  `JointDist.ibTangentLine`, `JointDist.ibCurveFun_le_tangent_of_isMin`,
  `JointDist.tangent_le_rateDistortionFun_of_isMin`
* `\eqref{eq:s0_bound}`, `\eqref{eq:beta_c}` -> `JointDist.originSlope`, `JointDist.criticalBeta`,
  `JointDist.tendsto_ibCurveFun_div_originSlope`, `JointDist.one_le_criticalBeta`,
  `JointDist.subcritical_collapse_of_isMin`, `JointDist.supercritical_exists_improving_encoder`,
  `JointDist.criticalBeta_eq_one_of_diagonal`
* `\label{prop:monotone_beta}`, `\label{app:monotone_beta}` -> `monotone_beta_pairs`,
  `JointDist.monotone_beta_encoders`, `JointDist.monotone_beta_of_isMin`
* `\label{ex:binary_example}`, `\eqref{eq:binary_ex}` -> `binaryNoisyJointDist`,
  `binaryDetJointDist`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_27743

open scoped BigOperators
open ProbabilityTheory InformationTheory Filter

/-! ### 1. Sections 4.1 & 4.3: Achievable Region, Endpoints, and Gap Identity -/

namespace JointDist

variable {X Y W : Type*} [Fintype X] [Fintype Y] [Fintype W]

private def unitDist : Fin 1 → ℝ := fun _ ↦ 1

private lemma isProbDist_unitDist : IsProbDist unitDist :=
  ⟨fun _ ↦ zero_le_one, by simp [unitDist]⟩

private def unitTrivial (X : Type*) : Encoder X (Fin 1) :=
  Encoder.trivial unitDist isProbDist_unitDist

/-- The data-processing converse region
$\mathcal{C} = \{(R, \Delta) \in \mathbb{R}^2 : 0 \le \Delta \le \min(R, I(X;Y))\}$
(`\label{sec:achievable}`, `\eqref{eq:converse}`). -/
def converseRegion (P : JointDist X Y) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.2 ∧ p.2 ≤ min p.1 P.mutualInfoXY}

/-- Unfolding formula for `JointDist.converseRegion`. -/
theorem converseRegion_def (P : JointDist X Y) :
    P.converseRegion = {p | 0 ≤ p.2 ∧ p.2 ≤ min p.1 P.mutualInfoXY} := by rfl

@[simp, grind =]
theorem mem_converseRegion_iff (P : JointDist X Y) {p : ℝ × ℝ} :
    p ∈ P.converseRegion ↔ 0 ≤ p.2 ∧ p.2 ≤ min p.1 P.mutualInfoXY := Iff.rfl

/-- Every encoder maps to an operating point inside $\mathcal{C}$ (`\eqref{eq:converse}`). -/
theorem rate_predInfo_mem_converseRegion (P : JointDist X Y) (E : Encoder X W) :
    (P.rate E, P.predInfo E) ∈ P.converseRegion := by
  rw [P.mem_converseRegion_iff]
  exact ⟨P.predInfo_nonneg E, le_min (P.predInfo_le_rate E) (P.predInfo_le_mutualInfoXY E)⟩

/-- Exact diagonal gap identity: $I(X;W) - I(W;Y) = I(X;W|Y)$. -/
theorem rate_sub_predInfo_eq_condRateXWgivenY (P : JointDist X Y) (E : Encoder X W) :
    P.rate E - P.predInfo E = P.condRateXWgivenY E := by
  linarith [P.condRateXWgivenY_add_predInfo E]

/-- An encoder lies on the diagonal $I(W;Y) = I(X;W)$ iff $I(X;W|Y) = 0$ (Section 4.3). -/
theorem predInfo_eq_rate_iff_condRateXWgivenY_eq_zero (P : JointDist X Y) (E : Encoder X W) :
    P.predInfo E = P.rate E ↔ P.condRateXWgivenY E = 0 := by
  rw [← P.rate_sub_predInfo_eq_condRateXWgivenY E, sub_eq_zero, eq_comm]

/-- Latent marginal of the trivial encoder equals `q`. -/
@[simp, grind =]
theorem margW_trivial (P : JointDist X Y) {q : W → ℝ} (hq : IsProbDist q) (w : W) :
    P.margW (Encoder.trivial q hq) w = q w := by
  rw [margW_def]; simp only [Encoder.trivial_cond, ← Finset.sum_mul, P.sum_margX, one_mul]

/-- Joint distribution $p(w,y) = p(y) q(w)$ of the trivial encoder. -/
@[simp, grind =]
theorem jointWY_trivial (P : JointDist X Y) {q : W → ℝ} (hq : IsProbDist q) (w : W) (y : Y) :
    P.jointWY (Encoder.trivial q hq) w y = P.margY y * q w := by
  rw [jointWY_def, margY_def, Finset.sum_mul]; simp only [Encoder.trivial_cond]

/-- The trivial encoder $W \perp X$ has zero rate. -/
@[simp, grind =]
theorem rate_trivial (P : JointDist X Y) {q : W → ℝ} (hq : IsProbDist q) :
    P.rate (Encoder.trivial q hq) = 0 := by
  rw [P.rate_eq_expected_klDivVec (Encoder.trivial q hq)]
  have hmarg : P.margW (Encoder.trivial q hq) = q := funext (P.margW_trivial hq)
  have hcond : ∀ x : X, (Encoder.trivial q hq).cond x = q :=
    fun x ↦ funext (Encoder.trivial_cond q hq x)
  simp [hmarg, hcond, discreteKLDiv_self]

/-- The trivial encoder $W \perp X$ has zero predictive information. -/
@[simp, grind =]
theorem predInfo_trivial (P : JointDist X Y) {q : W → ℝ} (hq : IsProbDist q) :
    P.predInfo (Encoder.trivial q hq) = 0 :=
  le_antisymm (P.rate_trivial hq ▸ P.predInfo_le_rate (Encoder.trivial q hq))
    (P.predInfo_nonneg (Encoder.trivial q hq))

/-- For the trivial encoder, $I(X;Y|W) = I(X;Y)$. -/
@[simp, grind =]
theorem condMutualInfoXYgivenW_trivial (P : JointDist X Y) {q : W → ℝ} (hq : IsProbDist q) :
    P.condMutualInfoXYgivenW (Encoder.trivial q hq) = P.mutualInfoXY := by
  rw [← P.mutualInfoXY_sub_predInfo (Encoder.trivial q hq), P.predInfo_trivial hq, sub_zero]

/-- For the trivial encoder, expected distortion equals $I(X;Y)$. -/
@[simp, grind =]
theorem expectedDistortion_trivial (P : JointDist X Y) {q : W → ℝ} (hq : IsProbDist q) :
    P.expectedDistortion (Encoder.trivial q hq) = P.mutualInfoXY := by
  rw [P.expectedDistortion_eq_condMutualInfoXYgivenW, P.condMutualInfoXYgivenW_trivial hq]

/-- For the trivial encoder, $I(X;W|Y) = 0$. -/
@[simp, grind =]
theorem condRateXWgivenY_trivial (P : JointDist X Y) {q : W → ℝ} (hq : IsProbDist q) :
    P.condRateXWgivenY (Encoder.trivial q hq) = 0 :=
  le_antisymm (P.rate_trivial hq ▸ P.condRateXWgivenY_le_rate (Encoder.trivial q hq))
    (P.condRateXWgivenY_nonneg (Encoder.trivial q hq))

/-- Latent marginal of the identity encoder equals $p(X)$. -/
@[simp, grind =]
theorem margW_ofFun_id [DecidableEq X] (P : JointDist X Y) (x : X) :
    P.margW (Encoder.ofFun (id : X → X)) x = P.margX x := by simp [margW_def]

/-- Latent-target joint distribution of the identity encoder equals $p(x,y)$. -/
@[simp, grind =]
theorem jointWY_ofFun_id [DecidableEq X] (P : JointDist X Y) (x : X) (y : Y) :
    P.jointWY (Encoder.ofFun (id : X → X)) x y = P.prob x y := by simp [jointWY_def]

/-- Decoder of the identity encoder equals $p(y|x)$. -/
@[simp, grind =]
theorem decoder_ofFun_id [DecidableEq X] (P : JointDist X Y) (x : X) (y : Y) :
    P.decoder (Encoder.ofFun (id : X → X)) x y = P.condY x y := by
  rw [decoder_def, P.jointWY_ofFun_id, P.margW_ofFun_id, condY_def]

/-- Encoding rate of the identity encoder equals $H(X)$. -/
@[grind =]
theorem rate_ofFun_id [DecidableEq X] (P : JointDist X Y) :
    P.rate (Encoder.ofFun (id : X → X)) = P.entropyX := by
  rw [P.rate_ofFun, entropyW_def, entropyX_def]; congr 1; exact funext P.margW_ofFun_id

/-- Conditional target entropy of the identity encoder equals $H(Y|X)$. -/
@[simp, grind =]
theorem condEntropyYW_ofFun_id [DecidableEq X] (P : JointDist X Y) :
    P.condEntropyYW (Encoder.ofFun (id : X → X)) = P.condEntropyYX := by
  rw [condEntropyYW_def, condEntropyYX_def]; simp only [P.jointWY_ofFun_id, P.decoder_ofFun_id]

/-- Conditional mutual information $I(X;Y|X) = 0$ for the identity encoder. -/
@[simp, grind =]
theorem condMutualInfoXYgivenW_ofFun_id [DecidableEq X] (P : JointDist X Y) :
    P.condMutualInfoXYgivenW (Encoder.ofFun (id : X → X)) = 0 := by
  rw [condMutualInfoXYgivenW_def, P.condEntropyYW_ofFun_id, sub_self]

/-- Expected KL distortion of the identity encoder vanishes. -/
@[simp, grind =]
theorem expectedDistortion_ofFun_id [DecidableEq X] (P : JointDist X Y) :
    P.expectedDistortion (Encoder.ofFun (id : X → X)) = 0 := by
  rw [P.expectedDistortion_eq_condMutualInfoXYgivenW, P.condMutualInfoXYgivenW_ofFun_id]

/-- Predictive information of the identity encoder equals $I(X;Y)$. -/
@[simp, grind =]
theorem predInfo_ofFun_id [DecidableEq X] (P : JointDist X Y) :
    P.predInfo (Encoder.ofFun (id : X → X)) = P.mutualInfoXY := by
  rw [predInfo_def, P.condEntropyYW_ofFun_id, mutualInfoXY_def]

/-- Mutual information is bounded above by input entropy: $I(X;Y) \le H(X)$. -/
theorem mutualInfoXY_le_entropyX (P : JointDist X Y) : P.mutualInfoXY ≤ P.entropyX := by
  classical
  simpa only [P.predInfo_ofFun_id, P.rate_ofFun_id] using
    P.predInfo_le_rate (Encoder.ofFun (id : X → X))

/-- For any deterministic encoder, $I(X;W|Y) = H(W|Y)$ (Section 4.3). -/
@[simp, grind =]
theorem condRateXWgivenY_ofFun [DecidableEq W] (P : JointDist X Y) (f : X → W) :
    P.condRateXWgivenY (Encoder.ofFun f) = P.condEntropyWY (Encoder.ofFun f) := by
  rw [condRateXWgivenY_def, P.condEntropyWX_ofFun f, sub_zero]

/-- For any sufficient encoder ($I(X;Y|W) = 0$), $I(X;W) - I(X;Y) = I(X;W|Y)$ (Section 4.3). -/
theorem rate_sub_mutualInfoXY_of_sufficient (P : JointDist X Y) (E : Encoder X W)
    (h : P.condMutualInfoXYgivenW E = 0) :
    P.rate E - P.mutualInfoXY = P.condRateXWgivenY E := by
  linarith [P.condMutualInfoXYgivenW_add_rate E]

/-- Gap identity (`\eqref{eq:gap_identity}`): for a deterministic sufficient encoder,
$H(W) = I(X;Y) + H(W|Y)$. -/
theorem entropyW_eq_mutualInfoXY_add_condEntropyWY [DecidableEq W] (P : JointDist X Y)
    (f : X → W) (h : P.condMutualInfoXYgivenW (Encoder.ofFun f) = 0) :
    P.entropyW (Encoder.ofFun f) = P.mutualInfoXY + P.condEntropyWY (Encoder.ofFun f) := by
  have hchain := P.condMutualInfoXYgivenW_add_rate (Encoder.ofFun f)
  rw [h, P.rate_ofFun f, P.condRateXWgivenY_ofFun f] at hchain; linarith

/-- A deterministic sufficient encoder lies on the diagonal iff $H(W|Y) = 0$
(`\eqref{eq:gap_identity}`). -/
theorem entropyW_eq_mutualInfoXY_iff_condEntropyWY_eq_zero [DecidableEq W] (P : JointDist X Y)
    (f : X → W) (h : P.condMutualInfoXYgivenW (Encoder.ofFun f) = 0) :
    P.entropyW (Encoder.ofFun f) = P.mutualInfoXY ↔ P.condEntropyWY (Encoder.ofFun f) = 0 := by
  rw [P.entropyW_eq_mutualInfoXY_add_condEntropyWY f h, add_eq_left]

/-- Time-sharing slope identity (`\eqref{eq:ts_slope}`):
$I(X;Y) / H(W) = I(X;Y) / (I(X;Y) + H(W|Y))$. -/
theorem timeShareSlope_eq [DecidableEq W] (P : JointDist X Y) (f : X → W)
    (h : P.condMutualInfoXYgivenW (Encoder.ofFun f) = 0) :
    P.mutualInfoXY / P.entropyW (Encoder.ofFun f) =
      P.mutualInfoXY / (P.mutualInfoXY + P.condEntropyWY (Encoder.ofFun f)) := by
  rw [P.entropyW_eq_mutualInfoXY_add_condEntropyWY f h]

/-- The time-sharing slope $I(X;Y) / H(W^*)$ is at most $1$ (`\eqref{eq:ts_slope}`). -/
theorem timeShareSlope_le_one [DecidableEq W] (P : JointDist X Y) (f : X → W)
    (h : P.condMutualInfoXYgivenW (Encoder.ofFun f) = 0) :
    P.mutualInfoXY / P.entropyW (Encoder.ofFun f) ≤ 1 := by
  rw [P.timeShareSlope_eq f h]
  have hwy := P.condEntropyWY_nonneg (Encoder.ofFun f)
  exact div_le_one_of_le₀ (le_add_of_nonneg_right hwy) (add_nonneg P.mutualInfoXY_nonneg hwy)

/-- For $H(W^*) > 0$, the time-sharing slope equals $1$ iff $H(W^*|Y) = 0$
(`\eqref{eq:ts_slope}`). -/
theorem timeShareSlope_eq_one_iff [DecidableEq W] (P : JointDist X Y) (f : X → W)
    (h : P.condMutualInfoXYgivenW (Encoder.ofFun f) = 0)
    (hpos : 0 < P.entropyW (Encoder.ofFun f)) :
    P.mutualInfoXY / P.entropyW (Encoder.ofFun f) = 1 ↔ P.condEntropyWY (Encoder.ofFun f) = 0 := by
  rw [div_eq_one_iff_eq (ne_of_gt hpos), eq_comm,
    P.entropyW_eq_mutualInfoXY_iff_condEntropyWY_eq_zero f h]

private lemma bddBelow_rateDistortionSet (P : JointDist X Y) (ε : ℝ) :
    BddBelow {r : ℝ | ∃ (m : ℕ) (E : Encoder X (Fin m)),
      P.condMutualInfoXYgivenW E ≤ ε ∧ P.rate E = r} :=
  ⟨0, fun _ ⟨_, E, _, hr⟩ ↦ hr ▸ P.rate_nonneg E⟩

private lemma nonempty_rateDistortionSet (P : JointDist X Y) {ε : ℝ} (hε : 0 ≤ ε) :
    {r : ℝ | ∃ (m : ℕ) (E : Encoder X (Fin m)),
      P.condMutualInfoXYgivenW E ≤ ε ∧ P.rate E = r}.Nonempty := by
  classical
  obtain ⟨E', _, _, hcmi⟩ := P.exists_fin_encoder_eq (Encoder.ofFun (id : X → X))
  exact ⟨P.rate E', Fintype.card X, E', by rw [hcmi, P.condMutualInfoXYgivenW_ofFun_id]; exact hε,
    rfl⟩

private lemma bddAbove_ibCurveSet (P : JointDist X Y) (R : ℝ) :
    BddAbove {d : ℝ | ∃ (m : ℕ) (E : Encoder X (Fin m)), P.rate E ≤ R ∧ P.predInfo E = d} :=
  ⟨P.mutualInfoXY, fun _ ⟨_, E, _, hd⟩ ↦ hd ▸ P.predInfo_le_mutualInfoXY E⟩

private lemma nonempty_ibCurveSet (P : JointDist X Y) {R : ℝ} (hR : 0 ≤ R) :
    {d : ℝ | ∃ (m : ℕ) (E : Encoder X (Fin m)), P.rate E ≤ R ∧ P.predInfo E = d}.Nonempty :=
  ⟨0, 1, unitTrivial X, by simp [unitTrivial, hR], by simp [unitTrivial]⟩

private lemma nonempty_minDistortionSet (P : JointDist X Y) {R : ℝ} (hR : 0 ≤ R) :
    {e : ℝ | ∃ (m : ℕ) (E : Encoder X (Fin m)),
      P.rate E ≤ R ∧ P.condMutualInfoXYgivenW E = e}.Nonempty :=
  ⟨P.mutualInfoXY, 1, unitTrivial X, by simp [unitTrivial, hR], by simp [unitTrivial]⟩

/-- For any $R \ge 0$, the IB curve is non-negative: $0 \le \Delta^*(R)$. -/
theorem ibCurveFun_nonneg (P : JointDist X Y) {R : ℝ} (hR : 0 ≤ R) : 0 ≤ P.ibCurveFun R := by
  simpa [unitTrivial] using P.predInfo_le_ibCurveFun (unitTrivial X) (R := R)
    (by simp [unitTrivial, hR])

/-- For any $R \ge 0$, $\Delta^*(R) \le R$ (`\eqref{eq:converse}`). -/
theorem ibCurveFun_le_rate (P : JointDist X Y) {R : ℝ} (hR : 0 ≤ R) : P.ibCurveFun R ≤ R := by
  rw [ibCurveFun_def]
  exact csSup_le (P.nonempty_ibCurveSet hR) fun _ ⟨_, E, hE, hd⟩ ↦
    hd ▸ le_trans (P.predInfo_le_rate E) hE

/-- For any $R \ge 0$, $\Delta^*(R) \le \min(R, I(X;Y))$ (`\eqref{eq:converse}`). -/
theorem ibCurveFun_le_min (P : JointDist X Y) {R : ℝ} (hR : 0 ≤ R) :
    P.ibCurveFun R ≤ min R P.mutualInfoXY :=
  le_min (P.ibCurveFun_le_rate hR) (P.ibCurveFun_le_mutualInfoXY R)

/-- At $R = 0$, $\Delta^*(0) = 0$. -/
@[simp, grind =]
theorem ibCurveFun_zero (P : JointDist X Y) : P.ibCurveFun 0 = 0 :=
  le_antisymm (P.ibCurveFun_le_rate le_rfl) (P.ibCurveFun_nonneg le_rfl)

/-- At $R = H(X)$, $\Delta^*(H(X)) = I(X;Y)$. -/
@[simp, grind =]
theorem ibCurveFun_entropyX (P : JointDist X Y) : P.ibCurveFun P.entropyX = P.mutualInfoXY := by
  classical
  refine le_antisymm (P.ibCurveFun_le_mutualInfoXY P.entropyX) ?_
  have h := P.predInfo_le_ibCurveFun (Encoder.ofFun (id : X → X)) (R := P.entropyX)
    (le_of_eq P.rate_ofFun_id)
  rwa [P.predInfo_ofFun_id] at h

/-- Duality between IB curve and minimum distortion (`\eqref{eq:ib_rd}`):
$\Delta^*(R) + \varepsilon^*(R) = I(X;Y)$ for every $R \ge 0$. -/
theorem ibCurveFun_add_minDistortionFun (P : JointDist X Y) {R : ℝ} (hR : 0 ≤ R) :
    P.ibCurveFun R + P.minDistortionFun R = P.mutualInfoXY := by
  have hle : P.ibCurveFun R ≤ P.mutualInfoXY - P.minDistortionFun R := by
    rw [ibCurveFun_def]
    refine csSup_le (P.nonempty_ibCurveSet hR) ?_
    rintro d ⟨_, E, hE, rfl⟩
    linarith [P.minDistortionFun_le_condMutualInfo E hE, P.mutualInfoXY_sub_predInfo E]
  have hge : P.mutualInfoXY - P.ibCurveFun R ≤ P.minDistortionFun R := by
    rw [minDistortionFun_def]
    refine le_csInf (P.nonempty_minDistortionSet hR) ?_
    rintro e ⟨_, E, hE, rfl⟩
    linarith [P.predInfo_le_ibCurveFun E hE, P.mutualInfoXY_sub_predInfo E]
  linarith

/-- At $R = 0$, $\varepsilon^*(0) = I(X;Y)$. -/
@[simp, grind =]
theorem minDistortionFun_zero (P : JointDist X Y) : P.minDistortionFun 0 = P.mutualInfoXY := by
  have h := P.ibCurveFun_add_minDistortionFun le_rfl; rw [P.ibCurveFun_zero, zero_add] at h; exact h

/-- At $R = H(X)$, $\varepsilon^*(H(X)) = 0$. -/
@[simp, grind =]
theorem minDistortionFun_entropyX (P : JointDist X Y) : P.minDistortionFun P.entropyX = 0 := by
  have h := P.ibCurveFun_add_minDistortionFun P.entropyX_nonneg
  rw [P.ibCurveFun_entropyX] at h; linarith

/-- For every $\varepsilon \ge 0$, $R(\varepsilon) \le H(X)$. -/
theorem rateDistortionFun_le_entropyX (P : JointDist X Y) {ε : ℝ} (hε : 0 ≤ ε) :
    P.rateDistortionFun ε ≤ P.entropyX := by
  classical
  have h := P.rateDistortionFun_le_rate (Encoder.ofFun (id : X → X)) (ε := ε)
    (by rw [P.condMutualInfoXYgivenW_ofFun_id]; exact hε)
  rwa [P.rate_ofFun_id] at h

/-- For every $\varepsilon \ge I(X;Y)$, $R(\varepsilon) = 0$. -/
theorem rateDistortionFun_eq_zero_of_ge (P : JointDist X Y) {ε : ℝ} (hε : P.mutualInfoXY ≤ ε) :
    P.rateDistortionFun ε = 0 := by
  refine le_antisymm ?_ (P.rateDistortionFun_nonneg ε)
  simpa [unitTrivial] using P.rateDistortionFun_le_rate (unitTrivial X) (ε := ε)
    (by simp [unitTrivial, hε])

/-- At $\varepsilon = I(X;Y)$, $R(I(X;Y)) = 0$. -/
@[simp, grind =]
theorem rateDistortionFun_mutualInfoXY (P : JointDist X Y) :
    P.rateDistortionFun P.mutualInfoXY = 0 := P.rateDistortionFun_eq_zero_of_ge le_rfl

/-- `P.rateDistortionFun` is antitone on $[0, \infty)$. -/
theorem antitoneOn_rateDistortionFun (P : JointDist X Y) :
    AntitoneOn P.rateDistortionFun (Set.Ici (0 : ℝ)) := by
  intro ε₁ hε₁ ε₂ _ hle
  rw [rateDistortionFun_def, rateDistortionFun_def]
  exact csInf_le_csInf (P.bddBelow_rateDistortionSet ε₂) (P.nonempty_rateDistortionSet hε₁)
    (fun _ ⟨m, E, hE, hr⟩ ↦ ⟨m, E, le_trans hE hle, hr⟩)

/-- `P.ibCurveFun` is monotone on $[0, \infty)$. -/
theorem monotoneOn_ibCurveFun (P : JointDist X Y) :
    MonotoneOn P.ibCurveFun (Set.Ici (0 : ℝ)) := by
  intro R₁ hR₁ R₂ _ hle
  rw [ibCurveFun_def, ibCurveFun_def]
  exact csSup_le_csSup (P.bddAbove_ibCurveSet R₂) (P.nonempty_ibCurveSet hR₁)
    (fun _ ⟨m, E, hE, hd⟩ ↦ ⟨m, E, le_trans hE hle, hd⟩)

/-- `P.minDistortionFun` is antitone on $[0, \infty)$. -/
theorem antitoneOn_minDistortionFun (P : JointDist X Y) :
    AntitoneOn P.minDistortionFun (Set.Ici (0 : ℝ)) := by
  intro R₁ hR₁ R₂ hR₂ hle
  linarith [P.ibCurveFun_add_minDistortionFun hR₁, P.ibCurveFun_add_minDistortionFun hR₂,
    P.monotoneOn_ibCurveFun hR₁ hR₂ hle]

end JointDist

/-! ### 2. Theorem 2 & Appendix B: Time-Sharing, Convexity of $R$, and Concavity of $\Delta^*$ -/

namespace Encoder

variable {X W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]

/-- The Bernoulli($\lambda$) time-sharing encoder on $W_1 \oplus W_2$, mixing `E₁` with weight
$\lambda$ and `E₂` with weight $1 - \lambda$ independently of $(X, Y)$. -/
def timeShare (E₁ : Encoder X W₁) (E₂ : Encoder X W₂) (lam : ℝ)
    (h0 : 0 ≤ lam) (h1 : lam ≤ 1) : Encoder X (W₁ ⊕ W₂) where
  cond x := Sum.elim (fun w₁ ↦ lam * E₁.cond x w₁) (fun w₂ ↦ (1 - lam) * E₂.cond x w₂)
  nonneg x w := by
    cases w with
    | inl w₁ => exact mul_nonneg h0 (E₁.nonneg x w₁)
    | inr w₂ => exact mul_nonneg (sub_nonneg.mpr h1) (E₂.nonneg x w₂)
  sum_eq_one x := by
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum,
      E₁.sum_eq_one, E₂.sum_eq_one, mul_one, add_sub_cancel]

/-- Unfolding formula for `Encoder.timeShare`. -/
theorem timeShare_def (E₁ : Encoder X W₁) (E₂ : Encoder X W₂) (lam : ℝ)
    (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    (E₁.timeShare E₂ lam h0 h1).cond =
      fun x ↦ Sum.elim (fun w₁ ↦ lam * E₁.cond x w₁) (fun w₂ ↦ (1 - lam) * E₂.cond x w₂) := by rfl

@[simp, grind =]
theorem timeShare_cond_inl (E₁ : Encoder X W₁) (E₂ : Encoder X W₂) (lam : ℝ)
    (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (x : X) (w₁ : W₁) :
    (E₁.timeShare E₂ lam h0 h1).cond x (Sum.inl w₁) = lam * E₁.cond x w₁ := by rfl

@[simp, grind =]
theorem timeShare_cond_inr (E₁ : Encoder X W₁) (E₂ : Encoder X W₂) (lam : ℝ)
    (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (x : X) (w₂ : W₂) :
    (E₁.timeShare E₂ lam h0 h1).cond x (Sum.inr w₂) = (1 - lam) * E₂.cond x w₂ := by rfl

end Encoder

namespace JointDist

variable {X Y W₁ W₂ : Type*} [Fintype X] [Fintype Y] [Fintype W₁] [Fintype W₂]

private lemma mul_log_mul_div_mul (c a b : ℝ) :
    (c * a) * Real.log ((c * a) / (c * b)) = c * (a * Real.log (a / b)) := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [mul_div_mul_left a b hc, mul_assoc]

@[simp, grind =]
theorem margW_timeShare_inl (P : JointDist X Y) (E₁ : Encoder X W₁) (E₂ : Encoder X W₂)
    (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (w₁ : W₁) :
    P.margW (E₁.timeShare E₂ lam h0 h1) (Sum.inl w₁) = lam * P.margW E₁ w₁ := by
  rw [margW_def, margW_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [Encoder.timeShare_cond_inl]; ring

@[simp, grind =]
theorem margW_timeShare_inr (P : JointDist X Y) (E₁ : Encoder X W₁) (E₂ : Encoder X W₂)
    (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (w₂ : W₂) :
    P.margW (E₁.timeShare E₂ lam h0 h1) (Sum.inr w₂) = (1 - lam) * P.margW E₂ w₂ := by
  rw [margW_def, margW_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [Encoder.timeShare_cond_inr]; ring

@[simp, grind =]
theorem jointWY_timeShare_inl (P : JointDist X Y) (E₁ : Encoder X W₁) (E₂ : Encoder X W₂)
    (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (w₁ : W₁) (y : Y) :
    P.jointWY (E₁.timeShare E₂ lam h0 h1) (Sum.inl w₁) y = lam * P.jointWY E₁ w₁ y := by
  rw [jointWY_def, jointWY_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [Encoder.timeShare_cond_inl]; ring

@[simp, grind =]
theorem jointWY_timeShare_inr (P : JointDist X Y) (E₁ : Encoder X W₁) (E₂ : Encoder X W₂)
    (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (w₂ : W₂) (y : Y) :
    P.jointWY (E₁.timeShare E₂ lam h0 h1) (Sum.inr w₂) y = (1 - lam) * P.jointWY E₂ w₂ y := by
  rw [jointWY_def, jointWY_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [Encoder.timeShare_cond_inr]; ring

/-- Exact rate decomposition for `Encoder.timeShare` (`\eqref{eq:rate_ts}`):
$I(X; W) = \lambda I_1(X; W_1) + (1 - \lambda) I_2(X; W_2)$. -/
theorem rate_timeShare (P : JointDist X Y) (E₁ : Encoder X W₁) (E₂ : Encoder X W₂)
    (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    P.rate (E₁.timeShare E₂ lam h0 h1) = lam * P.rate E₁ + (1 - lam) * P.rate E₂ := by
  rw [P.rate_eq_expected_klDivVec (E₁.timeShare E₂ lam h0 h1),
    P.rate_eq_expected_klDivVec E₁, P.rate_eq_expected_klDivVec E₂,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hkl :
      discreteKLDiv ((E₁.timeShare E₂ lam h0 h1).cond x)
        (P.margW (E₁.timeShare E₂ lam h0 h1)) =
        lam * discreteKLDiv (E₁.cond x) (P.margW E₁) +
          (1 - lam) * discreteKLDiv (E₂.cond x) (P.margW E₂) := by
    rw [discreteKLDiv_eq_sum, Fintype.sum_sum_type, discreteKLDiv_eq_sum, discreteKLDiv_eq_sum,
      Finset.mul_sum, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun w₁ _ ↦ by
        rw [Encoder.timeShare_cond_inl, P.margW_timeShare_inl]
        exact mul_log_mul_div_mul lam (E₁.cond x w₁) (P.margW E₁ w₁)
    · exact Finset.sum_congr rfl fun w₂ _ ↦ by
        rw [Encoder.timeShare_cond_inr, P.margW_timeShare_inr]
        exact mul_log_mul_div_mul (1 - lam) (E₂.cond x w₂) (P.margW E₂ w₂)
  rw [hkl]; ring

private lemma sum_sum_mul_log_div_scale {W₀ : Type*} [Fintype W₀]
    (c : ℝ) (a : W₀ → Y → ℝ) (b : W₀ → ℝ) :
    (∑ w : W₀, ∑ y : Y, (c * a w y) * Real.log ((c * a w y) / (c * b w))) =
      c * ∑ w : W₀, ∑ y : Y, a w y * Real.log (a w y / b w) := by
  simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun y _ ↦
    mul_log_mul_div_mul c (a w y) (b w)

/-- Exact conditional target entropy decomposition for `Encoder.timeShare`. -/
theorem condEntropyYW_timeShare (P : JointDist X Y) (E₁ : Encoder X W₁) (E₂ : Encoder X W₂)
    (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    P.condEntropyYW (E₁.timeShare E₂ lam h0 h1) =
      lam * P.condEntropyYW E₁ + (1 - lam) * P.condEntropyYW E₂ := by
  rw [condEntropyYW_def, Fintype.sum_sum_type, condEntropyYW_def, condEntropyYW_def]
  simp only [decoder_def, P.jointWY_timeShare_inl, P.margW_timeShare_inl,
    P.jointWY_timeShare_inr, P.margW_timeShare_inr]
  rw [sum_sum_mul_log_div_scale lam (P.jointWY E₁) (P.margW E₁),
    sum_sum_mul_log_div_scale (1 - lam) (P.jointWY E₂) (P.margW E₂)]
  ring

/-- Exact conditional mutual information decomposition for `Encoder.timeShare`
(`\eqref{eq:dist_ts}`). -/
theorem condMutualInfoXYgivenW_timeShare (P : JointDist X Y) (E₁ : Encoder X W₁)
    (E₂ : Encoder X W₂) (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    P.condMutualInfoXYgivenW (E₁.timeShare E₂ lam h0 h1) =
      lam * P.condMutualInfoXYgivenW E₁ + (1 - lam) * P.condMutualInfoXYgivenW E₂ := by
  rw [condMutualInfoXYgivenW_def, P.condEntropyYW_timeShare E₁ E₂ lam h0 h1,
    condMutualInfoXYgivenW_def, condMutualInfoXYgivenW_def]; ring

/-- Exact expected distortion decomposition for `Encoder.timeShare` (`\eqref{eq:dist_ts}`). -/
theorem expectedDistortion_timeShare (P : JointDist X Y) (E₁ : Encoder X W₁)
    (E₂ : Encoder X W₂) (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    P.expectedDistortion (E₁.timeShare E₂ lam h0 h1) =
      lam * P.expectedDistortion E₁ + (1 - lam) * P.expectedDistortion E₂ := by
  simp only [P.expectedDistortion_eq_condMutualInfoXYgivenW]
  exact P.condMutualInfoXYgivenW_timeShare E₁ E₂ lam h0 h1

/-- Exact predictive information decomposition for `Encoder.timeShare`. -/
theorem predInfo_timeShare (P : JointDist X Y) (E₁ : Encoder X W₁) (E₂ : Encoder X W₂)
    (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    P.predInfo (E₁.timeShare E₂ lam h0 h1) =
      lam * P.predInfo E₁ + (1 - lam) * P.predInfo E₂ := by
  rw [predInfo_def, P.condEntropyYW_timeShare E₁ E₂ lam h0 h1, predInfo_def, predInfo_def]; ring

/-- Time-sharing with a trivial encoder scales rate by $\lambda$ (`\eqref{eq:timesharing}`). -/
theorem rate_timeShare_trivial (P : JointDist X Y) (E : Encoder X W₁)
    {q : W₂ → ℝ} (hq : IsProbDist q) (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    P.rate (E.timeShare (Encoder.trivial q hq) lam h0 h1) = lam * P.rate E := by
  rw [P.rate_timeShare E (Encoder.trivial q hq) lam h0 h1, P.rate_trivial hq, mul_zero, add_zero]

/-- Time-sharing with a trivial encoder scales predictive info by $\lambda$
(`\eqref{eq:timesharing}`). -/
theorem predInfo_timeShare_trivial (P : JointDist X Y) (E : Encoder X W₁)
    {q : W₂ → ℝ} (hq : IsProbDist q) (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    P.predInfo (E.timeShare (Encoder.trivial q hq) lam h0 h1) = lam * P.predInfo E := by
  rw [P.predInfo_timeShare E (Encoder.trivial q hq) lam h0 h1, P.predInfo_trivial hq,
    mul_zero, add_zero]

/-- Time-sharing lower bound on $\Delta^*$ (`\eqref{eq:timesharing}`): for any sufficient encoder
`E` and $\lambda \in [0, 1]$, $\lambda I(X;Y) \le \Delta^*(\lambda I(X;W))$. -/
theorem mul_mutualInfoXY_le_ibCurveFun_of_sufficient (P : JointDist X Y) (E : Encoder X W₁)
    (h : P.condMutualInfoXYgivenW E = 0) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    lam * P.mutualInfoXY ≤ P.ibCurveFun (lam * P.rate E) := by
  have hpred : P.predInfo E = P.mutualInfoXY := by linarith [P.mutualInfoXY_sub_predInfo E]
  have hts := P.predInfo_le_ibCurveFun (E.timeShare (unitTrivial X) lam h0 h1)
    (R := lam * P.rate E) (by rw [unitTrivial, P.rate_timeShare_trivial])
  rwa [unitTrivial, P.predInfo_timeShare_trivial, hpred] at hts

private lemma le_mul_sInf_add {S : Set ℝ} (hne : S.Nonempty)
    {c a b : ℝ} (hc : 0 ≤ c) (h : ∀ r ∈ S, a ≤ c * r + b) : a ≤ c * sInf S + b := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · obtain ⟨r₀, hr₀⟩ := hne; linarith [h r₀ hr₀]
  · have hle : (a - b) / c ≤ sInf S :=
      le_csInf hne fun r hr ↦ by rw [div_le_iff₀ hc_pos]; linarith [h r hr]
    have hmul := mul_le_mul_of_nonneg_left hle hc
    rw [mul_div_cancel₀ _ (ne_of_gt hc_pos)] at hmul; linarith

private lemma mul_sSup_add_le {S : Set ℝ} (hne : S.Nonempty)
    {c a b : ℝ} (hc : 0 ≤ c) (h : ∀ d ∈ S, c * d + b ≤ a) : c * sSup S + b ≤ a := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · obtain ⟨d₀, hd₀⟩ := hne; linarith [h d₀ hd₀]
  · have hle : sSup S ≤ (a - b) / c :=
      csSup_le hne fun d hd ↦ by rw [le_div_iff₀ hc_pos]; linarith [h d hd]
    have hmul := mul_le_mul_of_nonneg_left hle hc
    rw [mul_div_cancel₀ _ (ne_of_gt hc_pos)] at hmul; linarith

/-- Theorem 2 (`\label{thm:convex}`, Appendix B `\label{app:convexity}`): the alphabet-free
rate-distortion function $R(\varepsilon)$ is convex on $[0, \infty)$. -/
theorem convexOn_rateDistortionFun (P : JointDist X Y) :
    ConvexOn ℝ (Set.Ici (0 : ℝ)) P.rateDistortionFun := by
  refine ⟨convex_Ici 0, fun ε₁ hε₁ ε₂ hε₂ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have ha1 : a ≤ 1 := by linarith
  have hb_eq : b = 1 - a := by linarith
  rw [P.rateDistortionFun_def ε₁]
  refine le_mul_sInf_add (P.nonempty_rateDistortionSet hε₁) ha fun _ ⟨m₁, E₁, hE₁, hr₁⟩ ↦ ?_
  rw [← hr₁, add_comm (a * P.rate E₁), P.rateDistortionFun_def ε₂]
  refine le_mul_sInf_add (P.nonempty_rateDistortionSet hε₂) hb fun _ ⟨m₂, E₂, hE₂, hr₂⟩ ↦ ?_
  let E : Encoder X (Fin (m₁ + m₂)) := (E₁.timeShare E₂ a ha ha1).reindex finSumFinEquiv
  have hrate : P.rate E = a * P.rate E₁ + b * P.rate E₂ := by
    rw [P.rate_reindex, P.rate_timeShare, hb_eq]
  have hcmi : P.condMutualInfoXYgivenW E ≤ a * ε₁ + b * ε₂ := by
    rw [P.condMutualInfoXYgivenW_reindex, P.condMutualInfoXYgivenW_timeShare, ← hb_eq]
    exact add_le_add (mul_le_mul_of_nonneg_left hE₁ ha) (mul_le_mul_of_nonneg_left hE₂ hb)
  rw [← hr₂, add_comm (b * P.rate E₂), ← hrate, rateDistortionFun_def]
  exact csInf_le (P.bddBelow_rateDistortionSet _) ⟨m₁ + m₂, E, hcmi, rfl⟩

/-- Theorem 2: $R(\varepsilon)$ is convex on $[0, I(X;Y)]$. -/
theorem convexOn_rateDistortionFun_Icc (P : JointDist X Y) :
    ConvexOn ℝ (Set.Icc 0 P.mutualInfoXY) P.rateDistortionFun :=
  P.convexOn_rateDistortionFun.subset Set.Icc_subset_Ici_self (convex_Icc _ _)

/-- Theorem 2 (`\label{thm:convex}`, Appendix B `\label{app:convexity}`): the IB curve
$\Delta^*(R)$ is concave on $[0, \infty)$. -/
theorem concaveOn_ibCurveFun (P : JointDist X Y) :
    ConcaveOn ℝ (Set.Ici (0 : ℝ)) P.ibCurveFun := by
  refine ⟨convex_Ici 0, fun R₁ hR₁ R₂ hR₂ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have ha1 : a ≤ 1 := by linarith
  have hb_eq : b = 1 - a := by linarith
  rw [P.ibCurveFun_def R₁]
  refine mul_sSup_add_le (P.nonempty_ibCurveSet hR₁) ha fun _ ⟨m₁, E₁, hE₁, hd₁⟩ ↦ ?_
  rw [← hd₁, add_comm (a * P.predInfo E₁), P.ibCurveFun_def R₂]
  refine mul_sSup_add_le (P.nonempty_ibCurveSet hR₂) hb fun _ ⟨m₂, E₂, hE₂, hd₂⟩ ↦ ?_
  let E : Encoder X (Fin (m₁ + m₂)) := (E₁.timeShare E₂ a ha ha1).reindex finSumFinEquiv
  have hpred : P.predInfo E = a * P.predInfo E₁ + b * P.predInfo E₂ := by
    rw [P.predInfo_reindex, P.predInfo_timeShare, hb_eq]
  have hrate : P.rate E ≤ a * R₁ + b * R₂ := by
    rw [P.rate_reindex, P.rate_timeShare, ← hb_eq]
    exact add_le_add (mul_le_mul_of_nonneg_left hE₁ ha) (mul_le_mul_of_nonneg_left hE₂ hb)
  rw [← hd₂, add_comm (b * P.predInfo E₂), ← hpred, ibCurveFun_def]
  exact le_csSup (P.bddAbove_ibCurveSet _) ⟨m₁ + m₂, E, hrate, rfl⟩

/-- Theorem 2 (`\label{thm:convex}`, Appendix B `\label{app:convexity}`): the minimum distortion
$\varepsilon^*(R) = I(X;Y) - \Delta^*(R)$ is convex on $[0, \infty)$. -/
theorem convexOn_minDistortionFun (P : JointDist X Y) :
    ConvexOn ℝ (Set.Ici (0 : ℝ)) P.minDistortionFun := by
  refine ⟨convex_Ici 0, fun R₁ hR₁ R₂ hR₂ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hR : a * R₁ + b * R₂ ∈ Set.Ici (0 : ℝ) := add_nonneg (mul_nonneg ha hR₁) (mul_nonneg hb hR₂)
  have hconc := P.concaveOn_ibCurveFun.2 hR₁ hR₂ ha hb hab
  simp only [smul_eq_mul] at hconc
  linarith [P.ibCurveFun_add_minDistortionFun hR,
    show a * (P.ibCurveFun R₁ + P.minDistortionFun R₁) = a * P.mutualInfoXY by
      rw [P.ibCurveFun_add_minDistortionFun hR₁],
    show b * (P.ibCurveFun R₂ + P.minDistortionFun R₂) = b * P.mutualInfoXY by
      rw [P.ibCurveFun_add_minDistortionFun hR₂],
    show (a + b) * P.mutualInfoXY = P.mutualInfoXY by rw [hab, one_mul]]

end JointDist

/-! ### 3. Appendix C: Flat Portion of the IB Curve -/

namespace Encoder

variable {X W U : Type*} [Fintype W] [DecidableEq W] [Fintype U] [DecidableEq U]

/-- Projecting `Encoder.ofFun (fun x ↦ (f x, g x))` onto the first coordinate gives
`Encoder.ofFun f`. -/
theorem map_fst_ofFun_prod (f : X → W) (g : X → U) :
    (Encoder.ofFun (fun x ↦ (f x, g x))).map Prod.fst = Encoder.ofFun f := by
  ext x w; rw [Encoder.map_cond, Encoder.ofFun_cond]
  simp only [Encoder.ofFun_cond, Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ,
    true_and, eq_comm]

/-- Projecting `Encoder.ofFun (fun x ↦ (f x, g x))` onto the second coordinate gives
`Encoder.ofFun g`. -/
theorem map_snd_ofFun_prod (f : X → W) (g : X → U) :
    (Encoder.ofFun (fun x ↦ (f x, g x))).map Prod.snd = Encoder.ofFun g := by
  ext x u; rw [Encoder.map_cond, Encoder.ofFun_cond]
  simp only [Encoder.ofFun_cond, Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ,
    true_and, eq_comm]

end Encoder

namespace JointDist

variable {X Y W U : Type*} [Fintype X] [Fintype Y] [Fintype W] [Fintype U]

/-- Appendix C: augmenting a sufficient deterministic encoder
$W^* = f(X)$ with $U = g(X)$ preserves $I(W^*, U; Y) = I(X; Y)$. -/
theorem predInfo_augmented_eq_mutualInfoXY [DecidableEq W] [DecidableEq U]
    (P : JointDist X Y) (f : X → W) (g : X → U)
    (h : P.condMutualInfoXYgivenW (Encoder.ofFun f) = 0) :
    P.predInfo (Encoder.ofFun (fun x ↦ (f x, g x))) = P.mutualInfoXY := by
  have hf : P.predInfo (Encoder.ofFun f) = P.mutualInfoXY := by
    linarith [P.mutualInfoXY_sub_predInfo (Encoder.ofFun f)]
  refine le_antisymm (P.predInfo_le_mutualInfoXY _) ?_
  rw [← hf, ← Encoder.map_fst_ofFun_prod f g]
  exact P.predInfo_map_le (Encoder.ofFun (fun x ↦ (f x, g x))) Prod.fst

/-- Appendix C: $H(f(X)) \le I(X; f(X), g(X))$. -/
theorem entropyW_le_rate_augmented [DecidableEq W] [DecidableEq U]
    (P : JointDist X Y) (f : X → W) (g : X → U) :
    P.entropyW (Encoder.ofFun f) ≤ P.rate (Encoder.ofFun (fun x ↦ (f x, g x))) := by
  rw [← P.rate_ofFun f, ← Encoder.map_fst_ofFun_prod f g]
  exact P.rate_map_le (Encoder.ofFun (fun x ↦ (f x, g x))) Prod.fst

/-- Appendix C: $I(X; f(X), g(X)) \le H(X)$. -/
theorem rate_augmented_le_entropyX [DecidableEq W] [DecidableEq U]
    (P : JointDist X Y) (f : X → W) (g : X → U) :
    P.rate (Encoder.ofFun (fun x ↦ (f x, g x))) ≤ P.entropyX :=
  P.rate_le_entropyX (Encoder.ofFun (fun x ↦ (f x, g x)))

/-- Appendix C: $I(X; f(X), X) = H(X)$. -/
theorem rate_augmented_id_eq_entropyX [DecidableEq X] [DecidableEq W]
    (P : JointDist X Y) (f : X → W) :
    P.rate (Encoder.ofFun (fun x ↦ (f x, x))) = P.entropyX := by
  refine le_antisymm (P.rate_augmented_le_entropyX f id) ?_
  rw [← P.rate_ofFun_id, ← Encoder.map_snd_ofFun_prod f (id : X → X)]
  exact P.rate_map_le (Encoder.ofFun (fun x ↦ (f x, x))) Prod.snd

/-- For any zero-distortion encoder `E₀` and any $R \ge I(X; W_0)$, $\Delta^*(R) = I(X;Y)$. -/
theorem ibCurveFun_eq_mutualInfoXY_of_zero_distortion (P : JointDist X Y) (E₀ : Encoder X W)
    (hdist : P.expectedDistortion E₀ = 0) {R : ℝ} (hR : P.rate E₀ ≤ R) :
    P.ibCurveFun R = P.mutualInfoXY := by
  refine le_antisymm (P.ibCurveFun_le_mutualInfoXY R) ?_
  have hpred : P.predInfo E₀ = P.mutualInfoXY := by
    linarith [P.expectedDistortion_eq_condMutualInfoXYgivenW E₀, P.mutualInfoXY_sub_predInfo E₀]
  rw [← hpred]; exact P.predInfo_le_ibCurveFun E₀ hR

private lemma rate_eq_of_cond_eq_on_support {W₀ : Type*} [Fintype W₀]
    (P : JointDist X Y) (E₁ E₂ : Encoder X W₀)
    (heq : ∀ x, 0 < P.margX x → ∀ w, E₁.cond x w = E₂.cond x w) : P.rate E₁ = P.rate E₂ := by
  have hmarg : P.margW E₁ = P.margW E₂ := funext fun w ↦ by
    rw [margW_def, margW_def]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : P.margX x = 0
    · simp [hx]
    · rw [heq x (lt_of_le_of_ne (P.margX_nonneg x) (Ne.symm hx)) w]
  rw [P.rate_eq_expected_klDivVec E₁, P.rate_eq_expected_klDivVec E₂, hmarg]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : P.margX x = 0
  · simp [hx]
  · rw [show E₁.cond x = E₂.cond x from
      funext (heq x (lt_of_le_of_ne (P.margX_nonneg x) (Ne.symm hx)))]

private lemma exists_min_rate_zero_distortion_encoder (P : JointDist X Y) :
    ∃ (m : ℕ) (E₀ : Encoder X (Fin m)),
      P.expectedDistortion E₀ = 0 ∧ P.rate E₀ = P.rateDistortionFun 0 := by
  classical
  let S : Finset (Y → ℝ) := Finset.univ.image P.condY
  let f : X → {q // q ∈ S} := fun x ↦ ⟨P.condY x, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩
  let E₀ : Encoder X {q // q ∈ S} := Encoder.ofFun f
  have hdist0 : P.expectedDistortion E₀ = 0 := by
    rw [expectedDistortion_def]
    refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun w _ ↦ ?_
    by_cases hj : P.jointXW E₀ x w = 0
    · simp [hj]
    · have hj_pos : 0 < P.jointXW E₀ x w := lt_of_le_of_ne (P.jointXW_nonneg E₀ x w) (Ne.symm hj)
      obtain ⟨_, hc_pos, hmw_pos⟩ := P.margX_pos_and_cond_pos_of_jointXW_pos E₀ hj_pos
      have hwf : w = f x := by
        by_contra hne; have : E₀.cond x w = 0 := by simp [E₀, hne]
        linarith
      have hdec : P.decoder E₀ w = P.condY x := funext fun y ↦ by
        rw [decoder_def]
        have hjwy : P.jointWY E₀ w y = P.margW E₀ w * P.condY x y := by
          rw [jointWY_def, margW_def, Finset.sum_mul]
          refine Finset.sum_congr rfl fun x' _ ↦ ?_
          by_cases hx' : w = f x'
          · have hcy : P.condY x' = P.condY x := congrArg Subtype.val (hx'.symm.trans hwf)
            rw [← P.margX_mul_condY, hcy]; ring
          · have hc0 : E₀.cond x' w = 0 := by simp [E₀, hx']
            simp [hc0]
        rw [hjwy, mul_div_cancel_left₀ _ (ne_of_gt hmw_pos)]
      rw [klDistortion_def, hdec, discreteKLDiv_self, mul_zero]
  have hmin : ∀ (m : ℕ) (E : Encoder X (Fin m)),
      P.condMutualInfoXYgivenW E ≤ 0 → P.rate E₀ ≤ P.rate E := by
    intro m E hcmi
    have hEdist : P.expectedDistortion E = 0 := by
      rw [P.expectedDistortion_eq_condMutualInfoXYgivenW E]
      exact le_antisymm hcmi (P.condMutualInfoXYgivenW_nonneg E)
    have hterm_nn : ∀ x' w', 0 ≤ P.jointXW E x' w' * P.klDistortion E x' w' := fun x' w' ↦ by
      by_cases h0 : P.jointXW E x' w' = 0
      · simp [h0]
      · exact mul_nonneg (P.jointXW_nonneg E x' w')
          (P.klDistortion_nonneg E x' w' (lt_of_le_of_ne (P.jointXW_nonneg E x' w') (Ne.symm h0)))
    have hpt0 : ∀ x w, 0 < P.jointXW E x w → P.condY x = P.decoder E w := fun x w hj_pos ↦ by
      have hx_sum : ∑ w' : Fin m, P.jointXW E x w' * P.klDistortion E x w' = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun x' _ ↦ Finset.sum_nonneg fun w' _ ↦
          hterm_nn x' w').mp (by rw [← expectedDistortion_def]; exact hEdist) x (Finset.mem_univ x)
      have hprod0 : P.jointXW E x w * P.klDistortion E x w = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun w' _ ↦ hterm_nn x w').mp hx_sum w (Finset.mem_univ w)
      exact (P.klDistortion_eq_zero_iff E x w hj_pos).mp
        ((mul_eq_zero.mp hprod0).resolve_left (ne_of_gt hj_pos))
    obtain ⟨x₀, _⟩ := P.isProbDist_margX.exists_pos
    let π : Fin m → {q // q ∈ S} := fun w ↦
      if h : P.decoder E w ∈ S then ⟨P.decoder E w, h⟩ else f x₀
    have hcond_eq : ∀ x, 0 < P.margX x → ∀ w', (E.map π).cond x w' = E₀.cond x w' := by
      intro x hx w'
      have hπ : ∀ w : Fin m, E.cond x w ≠ 0 → π w = f x := fun w hw ↦ by
        have hdec := (hpt0 x w (by
          rw [jointXW_def]; exact mul_pos hx (lt_of_le_of_ne (E.nonneg x w) (Ne.symm hw)))).symm
        have hmem : P.decoder E w ∈ S := hdec ▸ (f x).2
        dsimp only [π]; split_ifs; exact Subtype.ext hdec
      rw [Encoder.map_cond]
      by_cases hw' : w' = f x
      · subst hw'
        have hsum : ∑ w ∈ Finset.univ.filter (fun w ↦ π w = f x), E.cond x w =
            ∑ w : Fin m, E.cond x w :=
          Finset.sum_subset (Finset.filter_subset _ _) fun w _ hnot ↦ by
            by_contra hwne; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hπ w hwne⟩)
        rw [hsum, E.sum_eq_one x]; simp [E₀]
      · have hzero : ∑ w ∈ Finset.univ.filter (fun w ↦ π w = w'), E.cond x w = 0 :=
          Finset.sum_eq_zero fun w hw ↦ by
            by_contra hwne; exact hw' ((Finset.mem_filter.mp hw).2.symm.trans (hπ w hwne))
        rw [hzero]; simp [E₀, hw']
    rw [← P.rate_eq_of_cond_eq_on_support (E.map π) E₀ hcond_eq]; exact P.rate_map_le E π
  obtain ⟨Estar, hrateS, _, hcmiS⟩ := P.exists_fin_encoder_eq E₀
  have hdistS : P.expectedDistortion Estar = 0 := by
    rw [P.expectedDistortion_eq_condMutualInfoXYgivenW, hcmiS,
      ← P.expectedDistortion_eq_condMutualInfoXYgivenW, hdist0]
  refine ⟨Fintype.card {q // q ∈ S}, Estar, hdistS, le_antisymm ?_
    (P.rateDistortionFun_le_rate Estar (by rw [← P.expectedDistortion_eq_condMutualInfoXYgivenW,
      hdistS]))⟩
  rw [hrateS, rateDistortionFun_def]
  exact le_csInf (P.nonempty_rateDistortionSet le_rfl) fun _ ⟨m, E, hE, hr⟩ ↦ hr ▸ hmin m E hE

/-- Appendix C: $\Delta^*(R) = I(X;Y)$ for all $R \ge R(0)$. -/
theorem ibCurveFun_eq_mutualInfoXY_of_ge_rateDistortionFun_zero (P : JointDist X Y)
    {R : ℝ} (hR : P.rateDistortionFun 0 ≤ R) : P.ibCurveFun R = P.mutualInfoXY := by
  obtain ⟨_, E₀, hdist, hrate⟩ := P.exists_min_rate_zero_distortion_encoder
  exact P.ibCurveFun_eq_mutualInfoXY_of_zero_distortion E₀ hdist (hrate.trans_le hR)

/-- Appendix C: $\varepsilon^*(R) = 0$ for all $R \ge R(0)$. -/
theorem minDistortionFun_eq_zero_of_ge_rateDistortionFun_zero (P : JointDist X Y)
    {R : ℝ} (hR : P.rateDistortionFun 0 ≤ R) : P.minDistortionFun R = 0 := by
  have hsum := P.ibCurveFun_add_minDistortionFun (le_trans (P.rateDistortionFun_nonneg 0) hR)
  rw [P.ibCurveFun_eq_mutualInfoXY_of_ge_rateDistortionFun_zero hR] at hsum; linarith

/-- Appendix C: for every $\beta > 0$, any encoder with rate
$R > R(0)$ is strictly suboptimal for `P.rdLagrangian · β`. -/
theorem exists_strictly_better_of_rate_gt_rateDistortionFun_zero (P : JointDist X Y)
    (E : Encoder X W) {β : ℝ} (hβ : 0 < β) (hR : P.rateDistortionFun 0 < P.rate E) :
    ∃ (m : ℕ) (E₀ : Encoder X (Fin m)),
      P.expectedDistortion E₀ = 0 ∧ P.rate E₀ = P.rateDistortionFun 0 ∧
        P.rdLagrangian E₀ β < P.rdLagrangian E β := by
  obtain ⟨m, E₀, hdist, hrate⟩ := P.exists_min_rate_zero_distortion_encoder
  refine ⟨m, E₀, hdist, hrate, ?_⟩
  rw [rdLagrangian_def, rdLagrangian_def, hdist, hrate, mul_zero, add_zero]
  linarith [mul_nonneg (le_of_lt hβ) (P.expectedDistortion_nonneg E)]

/-- Appendix C: every global minimizer of `P.rdLagrangian · β` for
$\beta > 0$ satisfies $I(X;W) \le R(0)$. -/
theorem rate_le_rateDistortionFun_zero_of_isMin (P : JointDist X Y) (E : Encoder X W)
    {β : ℝ} (hβ : 0 < β)
    (hopt : ∀ (m : ℕ) (F : Encoder X (Fin m)), P.rdLagrangian E β ≤ P.rdLagrangian F β) :
    P.rate E ≤ P.rateDistortionFun 0 := by
  by_contra! hgt
  obtain ⟨m, E₀, _, _, hlt⟩ := P.exists_strictly_better_of_rate_gt_rateDistortionFun_zero E hβ hgt
  exact not_lt_of_ge (hopt m E₀) hlt

end JointDist

/-! ### 4. Remark 1 & Section 4.2: Supporting Tangents and Slopes -/

namespace JointDist

variable {X Y W : Type*} [Fintype X] [Fintype Y] [Fintype W]

/-- Rearranged rate-distortion Lagrangian (`\eqref{eq:lagrangian_rearranged}`):
$\mathcal{L} = R - \beta \Delta + \beta I(X;Y)$. -/
theorem rdLagrangian_eq_rate_sub_beta_predInfo (P : JointDist X Y) (E : Encoder X W) (β : ℝ) :
    P.rdLagrangian E β = P.rate E - β * P.predInfo E + β * P.mutualInfoXY := by
  rw [rdLagrangian_def, P.expectedDistortion_eq_condMutualInfoXYgivenW E,
    ← P.mutualInfoXY_sub_predInfo E]; ring

/-- Rearranged IB Lagrangian (`\eqref{eq:lagrangian_rearranged}`):
$\mathcal{L} = R - \beta \Delta + \beta (I(X;Y) - \varepsilon)$. -/
theorem ibLagrangian_eq_rate_sub_beta_predInfo (P : JointDist X Y) (E : Encoder X W)
    (β ε : ℝ) (lam : X → ℝ) :
    P.ibLagrangian E β ε lam = P.rate E - β * P.predInfo E + β * (P.mutualInfoXY - ε) := by
  rw [P.ibLagrangian_eq_rdLagrangian_sub E β ε lam,
    P.rdLagrangian_eq_rate_sub_beta_predInfo E β]; ring

/-- The $\Delta$-axis intercept $c(\varepsilon) = I(X;Y) - \varepsilon - R_0 / \beta$ of the
supporting tangent line (`\eqref{eq:ib_tangent}`). -/
noncomputable def ibIntercept (P : JointDist X Y) (ε R₀ β : ℝ) : ℝ :=
  P.mutualInfoXY - ε - R₀ / β

/-- Unfolding formula for `JointDist.ibIntercept`. -/
theorem ibIntercept_def (P : JointDist X Y) (ε R₀ β : ℝ) :
    P.ibIntercept ε R₀ β = P.mutualInfoXY - ε - R₀ / β := by rfl

/-- The supporting tangent line $\Delta_\varepsilon(R) = R / \beta + c(\varepsilon)$
(`\eqref{eq:ib_tangent}`). -/
noncomputable def ibTangentLine (P : JointDist X Y) (ε R₀ β R : ℝ) : ℝ :=
  R / β + P.ibIntercept ε R₀ β

/-- Unfolding formula for `JointDist.ibTangentLine`. -/
theorem ibTangentLine_def (P : JointDist X Y) (ε R₀ β R : ℝ) :
    P.ibTangentLine ε R₀ β R = R / β + P.ibIntercept ε R₀ β := by rfl

/-- At $R = R_0$, the tangent line evaluates to $I(X;Y) - \varepsilon$ (`\eqref{eq:ib_tangent}`). -/
theorem ibTangentLine_at_operating_point (P : JointDist X Y) (ε R₀ β : ℝ) :
    P.ibTangentLine ε R₀ β R₀ = P.mutualInfoXY - ε := by
  rw [ibTangentLine_def, ibIntercept_def]; ring

/-- Non-decreasing intercept property (`\eqref{eq:c_nondecreasing}`). -/
theorem ibIntercept_le_of_monotone (P : JointDist X Y)
    {ε₁ R₁ β₁ ε₂ R₂ β₂ : ℝ} (hR₁ : 0 ≤ R₁) (hβ₁ : 0 < β₁) (hβ : β₁ ≤ β₂)
    (hopt₂ : R₂ + β₂ * ε₂ ≤ R₁ + β₂ * ε₁) :
    P.ibIntercept ε₁ R₁ β₁ ≤ P.ibIntercept ε₂ R₂ β₂ := by
  have hβ₂ : 0 < β₂ := lt_of_lt_of_le hβ₁ hβ
  have hdiv_β : R₁ / β₂ ≤ R₁ / β₁ := div_le_div_of_nonneg_left hR₁ hβ₁ hβ
  have hdiv_opt : (R₂ + β₂ * ε₂) / β₂ ≤ (R₁ + β₂ * ε₁) / β₂ :=
    div_le_div_of_nonneg_right hopt₂ (le_of_lt hβ₂)
  rw [add_div, add_div, mul_div_cancel_left₀ _ (ne_of_gt hβ₂),
    mul_div_cancel_left₀ _ (ne_of_gt hβ₂)] at hdiv_opt
  rw [ibIntercept_def, ibIntercept_def]; linarith

/-- Any global Lagrangian minimizer at $\beta > 0$ lies on the IB curve
(`Section 4.2`). -/
theorem ibCurveFun_rate_eq_predInfo_of_isMin (P : JointDist X Y) (E₀ : Encoder X W)
    {β : ℝ} (hβ : 0 < β)
    (hopt : ∀ (m : ℕ) (E : Encoder X (Fin m)), P.rdLagrangian E₀ β ≤ P.rdLagrangian E β) :
    P.ibCurveFun (P.rate E₀) = P.predInfo E₀ := by
  refine le_antisymm ?_ (P.predInfo_le_ibCurveFun E₀ le_rfl)
  rw [ibCurveFun_def]
  refine csSup_le (P.nonempty_ibCurveSet (P.rate_nonneg E₀)) ?_
  rintro d ⟨m, E, hE, rfl⟩
  have h := hopt m E
  rw [P.rdLagrangian_eq_rate_sub_beta_predInfo E₀ β,
    P.rdLagrangian_eq_rate_sub_beta_predInfo E β] at h
  exact le_of_mul_le_mul_left (by linarith : β * P.predInfo E ≤ β * P.predInfo E₀) hβ

/-- Any global Lagrangian minimizer at $\beta \ge 0$ lies on the rate-distortion curve. -/
theorem rateDistortionFun_distortion_eq_rate_of_isMin (P : JointDist X Y) (E₀ : Encoder X W)
    {β : ℝ} (hβ : 0 ≤ β)
    (hopt : ∀ (m : ℕ) (E : Encoder X (Fin m)), P.rdLagrangian E₀ β ≤ P.rdLagrangian E β) :
    P.rateDistortionFun (P.condMutualInfoXYgivenW E₀) = P.rate E₀ := by
  refine le_antisymm (P.rateDistortionFun_le_rate E₀ le_rfl) ?_
  rw [rateDistortionFun_def]
  refine le_csInf (P.nonempty_rateDistortionSet (P.condMutualInfoXYgivenW_nonneg E₀)) ?_
  rintro r ⟨m, E, hE, rfl⟩
  have h := hopt m E
  rw [rdLagrangian_def, rdLagrangian_def, P.expectedDistortion_eq_condMutualInfoXYgivenW E₀,
    P.expectedDistortion_eq_condMutualInfoXYgivenW E] at h
  linarith [mul_le_mul_of_nonneg_left hE hβ]

/-- Supporting tangent of slope $1/\beta$ to $\Delta^*(R)$ (`\eqref{eq:ib_tangent}`):
$\Delta^*(R) \le I(W_0;Y) + (1/\beta)(R - I(X;W_0))$ for all $R \ge 0$. -/
theorem ibCurveFun_le_tangent_of_isMin (P : JointDist X Y) (E₀ : Encoder X W)
    {β : ℝ} (hβ : 0 < β)
    (hopt : ∀ (m : ℕ) (E : Encoder X (Fin m)), P.rdLagrangian E₀ β ≤ P.rdLagrangian E β)
    {R : ℝ} (hR : 0 ≤ R) :
    P.ibCurveFun R ≤ P.predInfo E₀ + (1 / β) * (R - P.rate E₀) := by
  rw [ibCurveFun_def]
  refine csSup_le (P.nonempty_ibCurveSet hR) ?_
  rintro d ⟨m, E, hE, rfl⟩
  have h := hopt m E
  rw [P.rdLagrangian_eq_rate_sub_beta_predInfo E₀ β,
    P.rdLagrangian_eq_rate_sub_beta_predInfo E β] at h
  have hrew : β * (P.predInfo E₀ + (1 / β) * (R - P.rate E₀)) =
      β * P.predInfo E₀ + (R - P.rate E₀) := by field_simp [ne_of_gt hβ]
  exact le_of_mul_le_mul_left (by linarith) hβ

/-- Equivalent form of the supporting tangent inequality via `JointDist.ibTangentLine`
(`\eqref{eq:ib_tangent}`). -/
theorem ibCurveFun_le_ibTangentLine_of_isMin (P : JointDist X Y) (E₀ : Encoder X W)
    {β : ℝ} (hβ : 0 < β)
    (hopt : ∀ (m : ℕ) (E : Encoder X (Fin m)), P.rdLagrangian E₀ β ≤ P.rdLagrangian E β)
    {R : ℝ} (hR : 0 ≤ R) :
    P.ibCurveFun R ≤ P.ibTangentLine (P.condMutualInfoXYgivenW E₀) (P.rate E₀) β R := by
  have h := P.ibCurveFun_le_tangent_of_isMin E₀ hβ hopt hR
  have hrew : P.ibTangentLine (P.condMutualInfoXYgivenW E₀) (P.rate E₀) β R =
      P.predInfo E₀ + (1 / β) * (R - P.rate E₀) := by
    rw [ibTangentLine_def, ibIntercept_def, ← P.mutualInfoXY_sub_predInfo E₀]; ring
  rwa [hrew]

/-- Supporting tangent of slope $-\beta$ to $R(\varepsilon)$:
$I(X;W_0) - \beta (\varepsilon - I(X;Y|W_0)) \le R(\varepsilon)$ for all $\varepsilon \ge 0$. -/
theorem tangent_le_rateDistortionFun_of_isMin (P : JointDist X Y) (E₀ : Encoder X W)
    {β : ℝ} (hβ : 0 ≤ β)
    (hopt : ∀ (m : ℕ) (E : Encoder X (Fin m)), P.rdLagrangian E₀ β ≤ P.rdLagrangian E β)
    {ε : ℝ} (hε : 0 ≤ ε) :
    P.rate E₀ - β * (ε - P.condMutualInfoXYgivenW E₀) ≤ P.rateDistortionFun ε := by
  rw [rateDistortionFun_def]
  refine le_csInf (P.nonempty_rateDistortionSet hε) ?_
  rintro r ⟨m, E, hE, rfl⟩
  have h := hopt m E
  rw [rdLagrangian_def, rdLagrangian_def, P.expectedDistortion_eq_condMutualInfoXYgivenW E₀,
    P.expectedDistortion_eq_condMutualInfoXYgivenW E] at h
  linarith [mul_le_mul_of_nonneg_left hE hβ]

private lemma eq_of_hasDerivAt_of_le_tangent {f : ℝ → ℝ} {x₀ s m : ℝ} (hx₀ : 0 < x₀)
    (hd : HasDerivAt f s x₀) (hle : ∀ x, 0 ≤ x → f x ≤ f x₀ + m * (x - x₀)) : s = m := by
  have hs := hasDerivAt_iff_tendsto_slope.mp hd
  refine le_antisymm
    (le_of_tendsto (hs.mono_left (nhdsWithin_mono x₀ (s := Set.Ioi x₀) fun _ h ↦ ne_of_gt h))
      (Filter.Eventually.mono self_mem_nhdsWithin fun x hx ↦ by
        rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hx)]
        linarith [hle x (le_of_lt (lt_trans hx₀ hx))]))
    (ge_of_tendsto (hs.mono_left (nhdsWithin_mono x₀ (s := Set.Iio x₀) fun _ h ↦ ne_of_lt h))
      (Filter.Eventually.mono (Ioo_mem_nhdsLT hx₀) fun x hx ↦ by
        rw [slope_def_field, le_div_iff_of_neg (sub_neg.mpr hx.2)]
        linarith [hle x (le_of_lt hx.1)]))

private lemma eq_of_hasDerivAt_of_tangent_le {f : ℝ → ℝ} {x₀ s m : ℝ} (hx₀ : 0 < x₀)
    (hd : HasDerivAt f s x₀) (hge : ∀ x, 0 ≤ x → f x₀ + m * (x - x₀) ≤ f x) : s = m := by
  have hs := hasDerivAt_iff_tendsto_slope.mp hd
  refine le_antisymm
    (le_of_tendsto (hs.mono_left (nhdsWithin_mono x₀ (s := Set.Iio x₀) fun _ h ↦ ne_of_lt h))
      (Filter.Eventually.mono (Ioo_mem_nhdsLT hx₀) fun x hx ↦ by
        rw [slope_def_field, div_le_iff_of_neg (sub_neg.mpr hx.2)]
        linarith [hge x (le_of_lt hx.1)]))
    (ge_of_tendsto (hs.mono_left (nhdsWithin_mono x₀ (s := Set.Ioi x₀) fun _ h ↦ ne_of_gt h))
      (Filter.Eventually.mono self_mem_nhdsWithin fun x hx ↦ by
        rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hx)]
        linarith [hge x (le_of_lt (lt_trans hx₀ hx))]))

/-- Remark 1 (`\label{rem:beta_slope}`, Section 4.2): at any smooth interior operating point
$R_0 > 0$ of a global Lagrangian minimizer at $\beta > 0$, $\Delta^{*\prime}(R_0) = 1/\beta$. -/
theorem hasDerivAt_ibCurveFun_eq_inv_beta (P : JointDist X Y) (E₀ : Encoder X W)
    {β s : ℝ} (hβ : 0 < β)
    (hopt : ∀ (m : ℕ) (E : Encoder X (Fin m)), P.rdLagrangian E₀ β ≤ P.rdLagrangian E β)
    (hR₀ : 0 < P.rate E₀) (hd : HasDerivAt P.ibCurveFun s (P.rate E₀)) : s = 1 / β := by
  refine eq_of_hasDerivAt_of_le_tangent hR₀ hd fun R hR ↦ ?_
  rw [P.ibCurveFun_rate_eq_predInfo_of_isMin E₀ hβ hopt]
  exact P.ibCurveFun_le_tangent_of_isMin E₀ hβ hopt hR

/-- Remark 1: at any smooth interior operating distortion
$\varepsilon_0 > 0$ of a global Lagrangian minimizer at $\beta \ge 0$,
$R'(\varepsilon_0) = -\beta$. -/
theorem hasDerivAt_rateDistortionFun_eq_neg_beta (P : JointDist X Y) (E₀ : Encoder X W)
    {β s' : ℝ} (hβ : 0 ≤ β)
    (hopt : ∀ (m : ℕ) (E : Encoder X (Fin m)), P.rdLagrangian E₀ β ≤ P.rdLagrangian E β)
    (hε₀ : 0 < P.condMutualInfoXYgivenW E₀)
    (hd : HasDerivAt P.rateDistortionFun s' (P.condMutualInfoXYgivenW E₀)) : s' = -β := by
  refine eq_of_hasDerivAt_of_tangent_le hε₀ hd fun ε hε ↦ ?_
  rw [P.rateDistortionFun_distortion_eq_rate_of_isMin E₀ hβ hopt]
  linarith [P.tangent_le_rateDistortionFun_of_isMin E₀ hβ hopt hε]

end JointDist

/-! ### 5. Section 4.2 & 4.3: Origin Slope, Critical $\beta_c$, and Phase Transition -/

namespace JointDist

variable {X Y W : Type*} [Fintype X] [Fintype Y] [Fintype W]

/-- Origin slope $s_0 = \sup_{R > 0} \Delta^*(R) / R = \Delta^{*\prime}(0^+)$
(`\eqref{eq:s0_bound}`). -/
noncomputable def originSlope (P : JointDist X Y) : ℝ :=
  sSup {s : ℝ | ∃ R : ℝ, 0 < R ∧ s = P.ibCurveFun R / R}

/-- Unfolding formula for `JointDist.originSlope`. -/
theorem originSlope_def (P : JointDist X Y) :
    P.originSlope = sSup {s : ℝ | ∃ R : ℝ, 0 < R ∧ s = P.ibCurveFun R / R} := by rfl

/-- Critical Lagrange multiplier $\beta_c = s_0^{-1}$ of the IB phase transition
(`\eqref{eq:beta_c}`). -/
noncomputable def criticalBeta (P : JointDist X Y) : ℝ := P.originSlope⁻¹

/-- Unfolding formula for `JointDist.criticalBeta`. -/
theorem criticalBeta_def (P : JointDist X Y) : P.criticalBeta = P.originSlope⁻¹ := by rfl

/-- Equivalent fraction form $\beta_c = 1 / s_0$. -/
theorem criticalBeta_eq_one_div (P : JointDist X Y) : P.criticalBeta = 1 / P.originSlope := by
  rw [criticalBeta_def, one_div]

private lemma bddAbove_originSlopeSet (P : JointDist X Y) :
    BddAbove {s : ℝ | ∃ R : ℝ, 0 < R ∧ s = P.ibCurveFun R / R} :=
  ⟨1, fun _ ⟨_, hR, hs⟩ ↦ hs ▸ (div_le_one hR).mpr (P.ibCurveFun_le_rate (le_of_lt hR))⟩

private lemma nonempty_originSlopeSet (P : JointDist X Y) :
    {s : ℝ | ∃ R : ℝ, 0 < R ∧ s = P.ibCurveFun R / R}.Nonempty :=
  ⟨P.ibCurveFun 1 / 1, 1, zero_lt_one, rfl⟩

/-- Every chord slope $\Delta^*(R) / R$ ($R > 0$) is at most `P.originSlope`. -/
theorem ibCurveFun_div_le_originSlope (P : JointDist X Y) {R : ℝ} (hR : 0 < R) :
    P.ibCurveFun R / R ≤ P.originSlope := by
  rw [originSlope_def]; exact le_csSup P.bddAbove_originSlopeSet ⟨R, hR, rfl⟩

/-- The origin slope is non-negative: $0 \le s_0$. -/
theorem originSlope_nonneg (P : JointDist X Y) : 0 ≤ P.originSlope :=
  le_trans (div_nonneg (P.ibCurveFun_nonneg zero_le_one) zero_le_one)
    (P.ibCurveFun_div_le_originSlope zero_lt_one)

/-- Data-processing bound on the origin slope (`\eqref{eq:s0_bound}`): $s_0 \le 1$. -/
theorem originSlope_le_one (P : JointDist X Y) : P.originSlope ≤ 1 := by
  rw [originSlope_def]
  exact csSup_le P.nonempty_originSlopeSet fun _ ⟨_, hR, hs⟩ ↦
    hs ▸ (div_le_one hR).mpr (P.ibCurveFun_le_rate (le_of_lt hR))

/-- Linear upper bound by the origin tangent: $\Delta^*(R) \le s_0 R$ for all $R \ge 0$. -/
theorem ibCurveFun_le_originSlope_mul (P : JointDist X Y) {R : ℝ} (hR : 0 ≤ R) :
    P.ibCurveFun R ≤ P.originSlope * R := by
  rcases eq_or_lt_of_le hR with rfl | hR_pos
  · simp
  · exact (div_le_iff₀ hR_pos).mp (P.ibCurveFun_div_le_originSlope hR_pos)

/-- By concavity of $\Delta^*$ with $\Delta^*(0) = 0$, $R \mapsto \Delta^*(R)/R$ is antitone on
$(0, \infty)$. -/
theorem antitoneOn_ibCurveFun_div (P : JointDist X Y) :
    AntitoneOn (fun R ↦ P.ibCurveFun R / R) (Set.Ioi (0 : ℝ)) := by
  intro R₁ hR₁ R₂ hR₂ hle
  have hconc := P.concaveOn_ibCurveFun.2 (le_of_lt hR₂) (le_refl 0)
    (div_nonneg (le_of_lt hR₁) (le_of_lt hR₂)) (sub_nonneg.mpr ((div_le_one hR₂).mpr hle)) (by ring)
  simp only [smul_eq_mul, P.ibCurveFun_zero, mul_zero, add_zero,
    div_mul_cancel₀ R₁ (ne_of_gt hR₂)] at hconc
  rw [div_le_div_iff₀ hR₂ hR₁]
  have hmul := mul_le_mul_of_nonneg_right hconc (le_of_lt hR₂)
  have hrew : R₁ / R₂ * P.ibCurveFun R₂ * R₂ = P.ibCurveFun R₂ * R₁ := by
    field_simp [ne_of_gt hR₂]
  linarith

/-- `P.originSlope` equals the right-hand derivative $\lim_{R \to 0^+} \Delta^*(R) / R$. -/
theorem tendsto_ibCurveFun_div_originSlope (P : JointDist X Y) :
    Tendsto (fun R ↦ P.ibCurveFun R / R) (nhdsWithin 0 (Set.Ioi 0)) (nhds P.originSlope) := by
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · rw [originSlope_def] at ha
    obtain ⟨s, ⟨R₀, hR₀, rfl⟩, ha_lt⟩ := (lt_csSup_iff P.bddAbove_originSlopeSet
      P.nonempty_originSlopeSet).mp ha
    exact Filter.Eventually.mono (Ioo_mem_nhdsGT hR₀) fun R hR ↦
      lt_of_lt_of_le ha_lt (P.antitoneOn_ibCurveFun_div hR.1 hR₀ (le_of_lt hR.2))
  · exact Filter.Eventually.mono self_mem_nhdsWithin fun R hR ↦
      lt_of_le_of_lt (P.ibCurveFun_div_le_originSlope hR) hb

/-- Whenever $I(X;Y) > 0$, the origin slope is strictly positive: $0 < s_0$. -/
theorem originSlope_pos_of_mutualInfoXY_pos (P : JointDist X Y) (hmi : 0 < P.mutualInfoXY) :
    0 < P.originSlope := by
  have hH : 0 < P.entropyX := lt_of_lt_of_le hmi P.mutualInfoXY_le_entropyX
  have hle := P.ibCurveFun_div_le_originSlope hH
  rw [P.ibCurveFun_entropyX] at hle
  exact lt_of_lt_of_le (div_pos hmi hH) hle

/-- Whenever $I(X;Y) > 0$, $\beta_c \ge 1$ (`\eqref{eq:beta_c}`). -/
theorem one_le_criticalBeta (P : JointDist X Y) (hmi : 0 < P.mutualInfoXY) :
    1 ≤ P.criticalBeta := by
  rw [criticalBeta_eq_one_div, le_div_iff₀ (P.originSlope_pos_of_mutualInfoXY_pos hmi), one_mul]
  exact P.originSlope_le_one

/-- Whenever $I(X;Y) > 0$, $0 < \beta_c$. -/
theorem criticalBeta_pos (P : JointDist X Y) (hmi : 0 < P.mutualInfoXY) :
    0 < P.criticalBeta := lt_of_lt_of_le zero_lt_one (P.one_le_criticalBeta hmi)

/-- Whenever $I(X;Y) > 0$, $\beta_c = 1 \iff s_0 = 1$ (`\eqref{eq:beta_c}`). -/
theorem criticalBeta_eq_one_iff (P : JointDist X Y) (hmi : 0 < P.mutualInfoXY) :
    P.criticalBeta = 1 ↔ P.originSlope = 1 := by
  rw [criticalBeta_eq_one_div,
    div_eq_one_iff_eq (ne_of_gt (P.originSlope_pos_of_mutualInfoXY_pos hmi)), eq_comm]

/-- Subcritical phase ($0 \le \beta \le \beta_c$): $0 \le I(X;W) - \beta I(W;Y)$ for every encoder
(Section 4.2). -/
theorem subcritical_rate_sub_beta_predInfo_nonneg (P : JointDist X Y) (E : Encoder X W)
    (hmi : 0 < P.mutualInfoXY) {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β ≤ P.criticalBeta) :
    0 ≤ P.rate E - β * P.predInfo E := by
  have hs0 := P.originSlope_pos_of_mutualInfoXY_pos hmi
  have hpred : P.predInfo E ≤ P.originSlope * P.rate E :=
    le_trans (P.predInfo_le_ibCurveFun E le_rfl) (P.ibCurveFun_le_originSlope_mul (P.rate_nonneg E))
  have hprod : β * P.originSlope ≤ 1 := by rwa [criticalBeta_eq_one_div, le_div_iff₀ hs0] at hβ
  have h1 : β * P.predInfo E ≤ (β * P.originSlope) * P.rate E := by
    linarith [mul_le_mul_of_nonneg_left hpred hβ0]
  linarith [mul_le_mul_of_nonneg_right hprod (P.rate_nonneg E)]

/-- Subcritical phase ($0 \le \beta < \beta_c$): $0 < I(X;W) - \beta I(W;Y)$ whenever $I(X;W) > 0$
(Section 4.2). -/
theorem subcritical_rate_sub_beta_predInfo_pos (P : JointDist X Y) (E : Encoder X W)
    (hmi : 0 < P.mutualInfoXY) {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β < P.criticalBeta)
    (hR : 0 < P.rate E) : 0 < P.rate E - β * P.predInfo E := by
  have hs0 := P.originSlope_pos_of_mutualInfoXY_pos hmi
  have hpred : P.predInfo E ≤ P.originSlope * P.rate E :=
    le_trans (P.predInfo_le_ibCurveFun E le_rfl) (P.ibCurveFun_le_originSlope_mul (P.rate_nonneg E))
  have hprod : β * P.originSlope < 1 := by rwa [criticalBeta_eq_one_div, lt_div_iff₀ hs0] at hβ
  have h1 : β * P.predInfo E ≤ (β * P.originSlope) * P.rate E := by
    linarith [mul_le_mul_of_nonneg_left hpred hβ0]
  linarith [mul_lt_mul_of_pos_right hprod hR]

/-- Subcritical optimality of the trivial encoder in `rdLagrangian` ($0 \le \beta \le \beta_c$). -/
theorem subcritical_rdLagrangian_le {W₀ : Type*} [Fintype W₀] (P : JointDist X Y)
    {q : W₀ → ℝ} (hq : IsProbDist q) (E : Encoder X W) (hmi : 0 < P.mutualInfoXY)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β ≤ P.criticalBeta) :
    P.rdLagrangian (Encoder.trivial q hq) β ≤ P.rdLagrangian E β := by
  rw [P.rdLagrangian_eq_rate_sub_beta_predInfo (Encoder.trivial q hq) β,
    P.rdLagrangian_eq_rate_sub_beta_predInfo E β, P.rate_trivial hq, P.predInfo_trivial hq]
  linarith [P.subcritical_rate_sub_beta_predInfo_nonneg E hmi hβ0 hβ]

/-- Subcritical strict optimality of the trivial encoder in `rdLagrangian` ($0 \le \beta < \beta_c$)
against every positive-rate encoder. -/
theorem subcritical_rdLagrangian_lt {W₀ : Type*} [Fintype W₀] (P : JointDist X Y)
    {q : W₀ → ℝ} (hq : IsProbDist q) (E : Encoder X W) (hmi : 0 < P.mutualInfoXY)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β < P.criticalBeta) (hR : 0 < P.rate E) :
    P.rdLagrangian (Encoder.trivial q hq) β < P.rdLagrangian E β := by
  rw [P.rdLagrangian_eq_rate_sub_beta_predInfo (Encoder.trivial q hq) β,
    P.rdLagrangian_eq_rate_sub_beta_predInfo E β, P.rate_trivial hq, P.predInfo_trivial hq]
  linarith [P.subcritical_rate_sub_beta_predInfo_pos E hmi hβ0 hβ hR]

/-- Subcritical optimality of the trivial encoder in `ibLagrangian` ($0 \le \beta \le \beta_c$). -/
theorem subcritical_ibLagrangian_le {W₀ : Type*} [Fintype W₀] (P : JointDist X Y)
    {q : W₀ → ℝ} (hq : IsProbDist q) (E : Encoder X W) (hmi : 0 < P.mutualInfoXY)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β ≤ P.criticalBeta) (ε : ℝ) (lam : X → ℝ) :
    P.ibLagrangian (Encoder.trivial q hq) β ε lam ≤ P.ibLagrangian E β ε lam := by
  rw [P.ibLagrangian_eq_rdLagrangian_sub, P.ibLagrangian_eq_rdLagrangian_sub]
  linarith [P.subcritical_rdLagrangian_le hq E hmi hβ0 hβ]

/-- Subcritical strict optimality of the trivial encoder in `ibLagrangian` ($0 \le \beta <
\beta_c$) against every positive-rate encoder. -/
theorem subcritical_ibLagrangian_lt {W₀ : Type*} [Fintype W₀] (P : JointDist X Y)
    {q : W₀ → ℝ} (hq : IsProbDist q) (E : Encoder X W) (hmi : 0 < P.mutualInfoXY)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β < P.criticalBeta) (hR : 0 < P.rate E) (ε : ℝ) (lam : X → ℝ) :
    P.ibLagrangian (Encoder.trivial q hq) β ε lam < P.ibLagrangian E β ε lam := by
  rw [P.ibLagrangian_eq_rdLagrangian_sub, P.ibLagrangian_eq_rdLagrangian_sub]
  linarith [P.subcritical_rdLagrangian_lt hq E hmi hβ0 hβ hR]

/-- Subcritical collapse (Section 4.2): for $0 \le \beta < \beta_c$, every global minimizer of
`P.rdLagrangian · β` collapses to $(R, \Delta) = (0, 0)$ with $\varepsilon = I(X;Y)$. -/
theorem subcritical_collapse_of_isMin (P : JointDist X Y) (E : Encoder X W)
    (hmi : 0 < P.mutualInfoXY) {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β < P.criticalBeta)
    (hopt : ∀ (m : ℕ) (F : Encoder X (Fin m)), P.rdLagrangian E β ≤ P.rdLagrangian F β) :
    P.rate E = 0 ∧ P.predInfo E = 0 ∧ P.condMutualInfoXYgivenW E = P.mutualInfoXY := by
  have hrate0 : P.rate E = 0 := by
    by_contra hne
    have hpos : 0 < P.rate E := lt_of_le_of_ne (P.rate_nonneg E) (Ne.symm hne)
    exact not_lt_of_ge (hopt 1 (unitTrivial X))
      (P.subcritical_rdLagrangian_lt isProbDist_unitDist E hmi hβ0 hβ hpos)
  have hpred0 : P.predInfo E = 0 :=
    le_antisymm (hrate0 ▸ P.predInfo_le_rate E) (P.predInfo_nonneg E)
  exact ⟨hrate0, hpred0, by linarith [P.mutualInfoXY_sub_predInfo E]⟩

/-- Supercritical phase transition (Section 4.2): for $\beta > \beta_c$ and $I(X;Y) > 0$, there
exists a finite positive-rate encoder with strictly negative IB cost $I(X;W) - \beta I(W;Y) < 0$. -/
theorem supercritical_exists_improving_encoder (P : JointDist X Y) (hmi : 0 < P.mutualInfoXY)
    {β : ℝ} (hβ : P.criticalBeta < β) :
    ∃ (m : ℕ) (E : Encoder X (Fin m)), 0 < P.rate E ∧ P.rate E - β * P.predInfo E < 0 := by
  have hs0 := P.originSlope_pos_of_mutualInfoXY_pos hmi
  have hβ_pos : 0 < β := lt_trans (P.criticalBeta_pos hmi) hβ
  have hinv_lt : β⁻¹ < P.originSlope := by
    rw [criticalBeta_def] at hβ
    simpa [inv_inv] using inv_strictAnti₀ (inv_pos.mpr hs0) hβ
  rw [originSlope_def] at hinv_lt
  obtain ⟨s, ⟨R, hR, rfl⟩, hs_gt⟩ := (lt_csSup_iff P.bddAbove_originSlopeSet
    P.nonempty_originSlopeSet).mp hinv_lt
  have hR_div_lt : R / β < P.ibCurveFun R := by
    rw [lt_div_iff₀ hR] at hs_gt; rwa [div_eq_mul_inv, mul_comm]
  rw [ibCurveFun_def] at hR_div_lt
  obtain ⟨d, ⟨m, E, hE, rfl⟩, hd_gt⟩ := (lt_csSup_iff (P.bddAbove_ibCurveSet R)
    (P.nonempty_ibCurveSet (le_of_lt hR))).mp hR_div_lt
  have hrate_pos : 0 < P.rate E :=
    lt_of_lt_of_le (lt_trans (div_pos hR hβ_pos) hd_gt) (P.predInfo_le_rate E)
  have hmul : R < β * P.predInfo E := by
    have := mul_lt_mul_of_pos_left hd_gt hβ_pos
    rwa [mul_div_cancel₀ _ (ne_of_gt hβ_pos)] at this
  exact ⟨m, E, hrate_pos, by linarith⟩

/-- Supercritical strict suboptimality of the trivial encoder in `rdLagrangian` (Section 4.2). -/
theorem supercritical_exists_rdLagrangian_lt {W₀ : Type*} [Fintype W₀] (P : JointDist X Y)
    {q : W₀ → ℝ} (hq : IsProbDist q) (hmi : 0 < P.mutualInfoXY) {β : ℝ}
    (hβ : P.criticalBeta < β) :
    ∃ (m : ℕ) (E : Encoder X (Fin m)),
      0 < P.rate E ∧ P.rdLagrangian E β < P.rdLagrangian (Encoder.trivial q hq) β := by
  obtain ⟨m, E, hR, hcost⟩ := P.supercritical_exists_improving_encoder hmi hβ
  refine ⟨m, E, hR, ?_⟩
  rw [P.rdLagrangian_eq_rate_sub_beta_predInfo E β,
    P.rdLagrangian_eq_rate_sub_beta_predInfo (Encoder.trivial q hq) β,
    P.rate_trivial hq, P.predInfo_trivial hq]; linarith

/-- Diagonal case: any positive-rate encoder with $I(W;Y) = I(X;W)$ forces $s_0 = 1$. -/
theorem originSlope_eq_one_of_diagonal (P : JointDist X Y) (E : Encoder X W)
    (hR : 0 < P.rate E) (hdiag : P.predInfo E = P.rate E) : P.originSlope = 1 := by
  refine le_antisymm P.originSlope_le_one (le_trans ?_ (P.ibCurveFun_div_le_originSlope hR))
  rw [one_le_div hR]
  have h := P.predInfo_le_ibCurveFun E le_rfl
  rwa [hdiag] at h

/-- Diagonal case: any positive-rate encoder with $I(W;Y) = I(X;W)$ forces $\beta_c = 1$. -/
theorem criticalBeta_eq_one_of_diagonal (P : JointDist X Y) (E : Encoder X W)
    (hR : 0 < P.rate E) (hdiag : P.predInfo E = P.rate E) : P.criticalBeta = 1 := by
  rw [criticalBeta_def, P.originSlope_eq_one_of_diagonal E hR hdiag, inv_one]

/-- When a sufficient encoder lies on the diagonal, $\Delta^*(R) = R$ on $[0, I(X;Y)]$. -/
theorem ibCurveFun_eq_self_of_diagonal_sufficient (P : JointDist X Y) (E : Encoder X W)
    (hsuff : P.condMutualInfoXYgivenW E = 0) (hdiag : P.predInfo E = P.rate E)
    {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R ≤ P.mutualInfoXY) : P.ibCurveFun R = R := by
  refine le_antisymm (P.ibCurveFun_le_rate hR0) ?_
  rcases eq_or_lt_of_le P.mutualInfoXY_nonneg with hmi0 | hmi_pos
  · have hR_eq : R = 0 := le_antisymm (hmi0 ▸ hR1) hR0; subst hR_eq; simp
  · have hrate_eq : P.rate E = P.mutualInfoXY := by linarith [P.mutualInfoXY_sub_predInfo E]
    have hts := P.mul_mutualInfoXY_le_ibCurveFun_of_sufficient E hsuff
      (div_nonneg hR0 (le_of_lt hmi_pos)) ((div_le_one hmi_pos).mpr hR1)
    rw [hrate_eq, div_mul_cancel₀ R (ne_of_gt hmi_pos)] at hts; exact hts

end JointDist

/-! ### 6. Proposition 3 & Appendix D: Monotonicity in $\beta$ -/

/-- Proposition 3 (`\label{prop:monotone_beta}` & Appendix D `\label{app:monotone_beta}`):
for $0 \le \beta_1 < \beta_2$, mutual optimality yields $\varepsilon_2 \le \varepsilon_1$ and
$R_1 \le R_2$. -/
theorem monotone_beta_pairs {β₁ β₂ R₁ ε₁ R₂ ε₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ : β₁ < β₂)
    (hopt₁ : R₁ + β₁ * ε₁ ≤ R₂ + β₁ * ε₂) (hopt₂ : R₂ + β₂ * ε₂ ≤ R₁ + β₂ * ε₁) :
    ε₂ ≤ ε₁ ∧ R₁ ≤ R₂ := by
  have hε : ε₂ ≤ ε₁ := le_of_mul_le_mul_left (by linarith : (β₂ - β₁) * ε₂ ≤ (β₂ - β₁) * ε₁)
    (sub_pos.mpr hβ)
  exact ⟨hε, by linarith [mul_nonpos_of_nonneg_of_nonpos hβ₁ (sub_nonpos.mpr hε)]⟩

namespace JointDist

variable {X Y W₁ W₂ : Type*} [Fintype X] [Fintype Y] [Fintype W₁] [Fintype W₂]

/-- Pairwise-optimality encoder statement of Proposition 3. -/
theorem monotone_beta_encoders (P : JointDist X Y) {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ : β₁ < β₂)
    (E₁ : Encoder X W₁) (E₂ : Encoder X W₂)
    (hopt₁ : P.rdLagrangian E₁ β₁ ≤ P.rdLagrangian E₂ β₁)
    (hopt₂ : P.rdLagrangian E₂ β₂ ≤ P.rdLagrangian E₁ β₂) :
    P.expectedDistortion E₂ ≤ P.expectedDistortion E₁ ∧
      P.predInfo E₁ ≤ P.predInfo E₂ ∧ P.rate E₁ ≤ P.rate E₂ := by
  rw [rdLagrangian_def, rdLagrangian_def] at hopt₁ hopt₂
  obtain ⟨hdist, hrate⟩ := monotone_beta_pairs hβ₁ hβ hopt₁ hopt₂
  exact ⟨hdist, by
    linarith [P.expectedDistortion_eq_condMutualInfoXYgivenW E₁,
      P.expectedDistortion_eq_condMutualInfoXYgivenW E₂,
      P.mutualInfoXY_sub_predInfo E₁, P.mutualInfoXY_sub_predInfo E₂], hrate⟩

private lemma exists_fin_rdLagrangian_eq {W₀ : Type*} [Fintype W₀]
    (P : JointDist X Y) (E : Encoder X W₀) (β : ℝ) :
    ∃ E' : Encoder X (Fin (Fintype.card W₀)), P.rdLagrangian E' β = P.rdLagrangian E β := by
  obtain ⟨E', hrate, _, hcmi⟩ := P.exists_fin_encoder_eq E
  refine ⟨E', ?_⟩
  rw [rdLagrangian_def, rdLagrangian_def, P.expectedDistortion_eq_condMutualInfoXYgivenW E',
    P.expectedDistortion_eq_condMutualInfoXYgivenW E, hrate, hcmi]

/-- Global-minimizer statement of Proposition 3 (`\label{prop:monotone_beta}` & Appendix D). -/
theorem monotone_beta_of_isMin (P : JointDist X Y) {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ : β₁ < β₂)
    (E₁ : Encoder X W₁) (E₂ : Encoder X W₂)
    (hopt₁ : ∀ (m : ℕ) (E : Encoder X (Fin m)), P.rdLagrangian E₁ β₁ ≤ P.rdLagrangian E β₁)
    (hopt₂ : ∀ (m : ℕ) (E : Encoder X (Fin m)), P.rdLagrangian E₂ β₂ ≤ P.rdLagrangian E β₂) :
    P.expectedDistortion E₂ ≤ P.expectedDistortion E₁ ∧
      P.predInfo E₁ ≤ P.predInfo E₂ ∧ P.rate E₁ ≤ P.rate E₂ := by
  obtain ⟨E₁', h1⟩ := P.exists_fin_rdLagrangian_eq E₁ β₂
  obtain ⟨E₂', h2⟩ := P.exists_fin_rdLagrangian_eq E₂ β₁
  exact P.monotone_beta_encoders hβ₁ hβ E₁ E₂
    (h2 ▸ hopt₁ (Fintype.card W₂) E₂') (h1 ▸ hopt₂ (Fintype.card W₁) E₁')

end JointDist

/-! ### 7. Section 4.3 & Examples 2 & 3: Deterministic Regime and Binary Classification Tasks -/

namespace JointDist

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- In the deterministic regime where $Y = f(X)$ almost surely, $H(Y|X) = 0$ (Section 4.3). -/
theorem condEntropyYX_eq_zero_of_deterministic (P : JointDist X Y) {f : X → Y}
    (hdet : ∀ x y, y ≠ f x → P.prob x y = 0) : P.condEntropyYX = 0 := by
  rw [condEntropyYX_def, neg_eq_zero]
  refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
  by_cases hy : y = f x
  · subst hy
    have hmarg : P.margX x = P.prob x (f x) := by
      rw [margX_def]
      exact Finset.sum_eq_single (f x) (fun _ _ h ↦ hdet x _ h)
        (fun h ↦ absurd (Finset.mem_univ _) h)
    rw [condY_def, hmarg]
    by_cases hp : P.prob x (f x) = 0 <;> simp [hp, div_self]
  · simp [hdet x y hy]

/-- In the deterministic regime where $Y = f(X)$ almost surely, $I(X;Y) = H(Y)$ (Section 4.3). -/
theorem mutualInfoXY_eq_entropyY_of_deterministic (P : JointDist X Y) {f : X → Y}
    (hdet : ∀ x y, y ≠ f x → P.prob x y = 0) : P.mutualInfoXY = P.entropyY := by
  rw [mutualInfoXY_def, P.condEntropyYX_eq_zero_of_deterministic hdet, sub_zero]

/-- In the deterministic regime with $H(Y) > 0$, `Encoder.ofFun f` achieves the diagonal and
$\beta_c = 1$ (Section 4.3). -/
theorem criticalBeta_eq_one_of_deterministic (P : JointDist X Y) {f : X → Y}
    (hdet : ∀ x y, y ≠ f x → P.prob x y = 0) (hH : 0 < P.entropyY) : P.criticalBeta = 1 := by
  classical
  let E : Encoder X Y := Encoder.ofFun f
  have hmarg : ∀ y : Y, P.margW E y = P.margY y := fun y ↦ by
    rw [margW_def, margY_def]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hx : P.margX x = P.prob x (f x) := by
      rw [margX_def]
      exact Finset.sum_eq_single (f x) (fun _ _ h ↦ hdet x _ h)
        (fun h ↦ absurd (Finset.mem_univ _) h)
    by_cases hy : y = f x
    · subst hy; simp [E, hx]
    · simp [E, hy, hdet x y hy]
  have hrate : P.rate E = P.entropyY := by
    rw [P.rate_ofFun, entropyW_def, entropyY_def]; congr 1; exact funext hmarg
  have hjwy : ∀ w y : Y, P.jointWY E w y = if w = y then P.margY y else 0 := fun w y ↦ by
    rw [jointWY_def]
    by_cases hwy : w = y
    · subst hwy
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, margY_def]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : w = f x <;> simp [E, hx, hdet x w]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hwy]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      by_cases hx : w = f x
      · simp [hdet x y fun h ↦ hwy (hx.trans h.symm)]
      · simp [E, hx]
  have hce : P.condEntropyYW E = 0 := by
    rw [condEntropyYW_def, neg_eq_zero]
    refine Finset.sum_eq_zero fun w _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
    rw [decoder_def, hjwy, hmarg]
    by_cases hwy : w = y
    · subst hwy; by_cases hm : P.margY w = 0 <;> simp [hm, div_self]
    · simp [hwy]
  exact P.criticalBeta_eq_one_of_diagonal E (hrate ▸ hH)
    (by rw [predInfo_def, hce, sub_zero, hrate])

end JointDist

/-- Example 2 (`\label{ex:binary_example}`, `\eqref{eq:binary_ex}`): noisy binary task on
$X \in \mathrm{Fin}\,4$ and $Y \in \mathrm{Fin}\,2$ with $p(Y|X) \in \{(0.1,0.9), (0.9,0.1)\}$. -/
noncomputable def binaryNoisyJointDist : JointDist (Fin 4) (Fin 2) where
  prob x y :=
    if x.val < 2 then (if y = 0 then 1 / 40 else 9 / 40)
    else (if y = 0 then 9 / 40 else 1 / 40)
  nonneg x y := by split_ifs <;> norm_num
  sum_eq_one := by simp only [Fin.sum_univ_four, Fin.sum_univ_two]; norm_num

/-- Unfolding formula for `binaryNoisyJointDist.prob`. -/
theorem binaryNoisyJointDist_prob (x : Fin 4) (y : Fin 2) :
    binaryNoisyJointDist.prob x y =
      if x.val < 2 then (if y = 0 then 1 / 40 else 9 / 40)
      else (if y = 0 then 9 / 40 else 1 / 40) := by rfl

@[simp, grind =]
theorem binaryNoisyJointDist_margX (x : Fin 4) : binaryNoisyJointDist.margX x = 1 / 4 := by
  rw [JointDist.margX_def, Fin.sum_univ_two]
  fin_cases x <;> simp [binaryNoisyJointDist_prob] <;> norm_num

@[simp, grind =]
theorem binaryNoisyJointDist_margY (y : Fin 2) : binaryNoisyJointDist.margY y = 1 / 2 := by
  rw [JointDist.margY_def, Fin.sum_univ_four]
  fin_cases y <;> simp [binaryNoisyJointDist_prob] <;> norm_num

/-- In Example 2, $H(Y) = \log 2$. -/
theorem binaryNoisyJointDist_entropyY : binaryNoisyJointDist.entropyY = Real.log 2 := by
  rw [JointDist.entropyY_def, shannonEntVec_def, Fin.sum_univ_two,
    binaryNoisyJointDist_margY 0, binaryNoisyJointDist_margY 1, one_div, Real.log_inv]; ring

/-- In Example 2, $H(Y|X) = H_b(0.9)$. -/
theorem binaryNoisyJointDist_condEntropyYX :
    binaryNoisyJointDist.condEntropyYX =
      -(9 / 10) * Real.log (9 / 10) - (1 / 10) * Real.log (1 / 10) := by
  rw [JointDist.condEntropyYX_def, Fin.sum_univ_four]
  simp only [Fin.sum_univ_two, JointDist.condY_def, binaryNoisyJointDist_margX,
    binaryNoisyJointDist_prob, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
  have h3 : (3 : Fin 4).val = 3 := rfl
  rw [h3]; norm_num; ring

/-- In Example 2, $H(Y|X) > 0$. -/
theorem binaryNoisyJointDist_condEntropyYX_pos : 0 < binaryNoisyJointDist.condEntropyYX := by
  rw [binaryNoisyJointDist_condEntropyYX]
  linarith [Real.log_neg (by norm_num : (0 : ℝ) < 9 / 10) (by norm_num),
    Real.log_neg (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num)]

/-- Example 3 (Section 4.3, deterministic binary task): uniform $X \in \mathrm{Fin}\,4$ with
$Y = 1$ on $\{0,1\}$ and $Y = 0$ on $\{2,3\}$. -/
noncomputable def binaryDetJointDist : JointDist (Fin 4) (Fin 2) where
  prob x y :=
    if x.val < 2 then (if y = 1 then 1 / 4 else 0) else (if y = 0 then 1 / 4 else 0)
  nonneg x y := by split_ifs <;> norm_num
  sum_eq_one := by simp only [Fin.sum_univ_four, Fin.sum_univ_two]; norm_num

/-- Unfolding formula for `binaryDetJointDist.prob`. -/
theorem binaryDetJointDist_prob (x : Fin 4) (y : Fin 2) :
    binaryDetJointDist.prob x y =
      if x.val < 2 then (if y = 1 then 1 / 4 else 0) else (if y = 0 then 1 / 4 else 0) := by rfl

@[simp, grind =]
theorem binaryDetJointDist_margY (y : Fin 2) : binaryDetJointDist.margY y = 1 / 2 := by
  rw [JointDist.margY_def, Fin.sum_univ_four]
  fin_cases y <;> simp [binaryDetJointDist_prob] <;> norm_num

/-- In Example 3, $H(Y) = \log 2$. -/
theorem binaryDetJointDist_entropyY : binaryDetJointDist.entropyY = Real.log 2 := by
  rw [JointDist.entropyY_def, shannonEntVec_def, Fin.sum_univ_two,
    binaryDetJointDist_margY 0, binaryDetJointDist_margY 1, one_div, Real.log_inv]; ring

/-- In Example 3, $H(Y|X) = 0$. -/
@[simp, grind =]
theorem binaryDetJointDist_condEntropyYX : binaryDetJointDist.condEntropyYX = 0 := by
  refine binaryDetJointDist.condEntropyYX_eq_zero_of_deterministic
    (f := fun x : Fin 4 ↦ if x.val < 2 then 1 else 0) fun x y hy ↦ ?_
  fin_cases x <;> fin_cases y <;> simp_all [binaryDetJointDist_prob]

/-- In Example 3, $I(X;Y) = \log 2$. -/
theorem binaryDetJointDist_mutualInfoXY : binaryDetJointDist.mutualInfoXY = Real.log 2 := by
  rw [JointDist.mutualInfoXY_def, binaryDetJointDist_entropyY, binaryDetJointDist_condEntropyYX,
    sub_zero]

/-- In Example 3, $\beta_c = 1$. -/
theorem binaryDetJointDist_criticalBeta : binaryDetJointDist.criticalBeta = 1 := by
  refine binaryDetJointDist.criticalBeta_eq_one_of_deterministic
    (f := fun x : Fin 4 ↦ if x.val < 2 then 1 else 0) (fun x y hy ↦ ?_) ?_
  · fin_cases x <;> fin_cases y <;> simp_all [binaryDetJointDist_prob]
  · rw [binaryDetJointDist_entropyY]; exact Real.log_pos one_lt_two

end Papers.arxiv_2604_27743
