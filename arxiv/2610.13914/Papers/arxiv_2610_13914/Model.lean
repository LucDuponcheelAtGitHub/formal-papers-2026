module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tati V D N Eswar and Jithin Ravi, "Heterogeneous Demand-Private Coded Caching: Exact
Characterization for Two Users and Two Files", arXiv:2610.13914 (v1),
https://arxiv.org/abs/2610.13914. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.InformationTheory.Entropy.Conditional
public import Mathlib.Probability.ConditionalProbability

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Heterogeneous Demand-Private Coded Caching System Model

Formalizes the canonical finite product probability space for independent files, per-user shared
randomness, and independent demands; the bit-level Shannon and conditional entropy calculus; the
one-shot $(N, K, \mathbf{M}, \mathbf{F})$ heterogeneous demand-private coded caching scheme
(`model.tex`, Section II); Remark 1 on demand-independence of the
broadcast transmission; the normalized blocklength-$n$ achievable memory–rate region; and a
compiling one-shot counterexample illustrating unconstrained shared randomness.

## Main declarations

- `Papers.arxiv_2610_13914.FileLibrary`,
  `Papers.arxiv_2610_13914.RandSpace`,
  `Papers.arxiv_2610_13914.DemandSpace`,
  `Papers.arxiv_2610_13914.SampleSpace`,
  `Papers.arxiv_2610_13914.jointMeasure`: canonical finite product sample space and
  probability measure for mutually independent files, shared randomness, and user demands.
- `Papers.arxiv_2610_13914.shannonEntropyBitsRV`,
  `Papers.arxiv_2610_13914.condEntropyBitsRV`,
  `Papers.arxiv_2610_13914.mutualInfoBitsRV`,
  `Papers.arxiv_2610_13914.condMutualInfoBitsRV`: base-2 Shannon entropy, conditional
  entropy, mutual information, and conditional mutual information in bits.
- `Papers.arxiv_2610_13914.DemandPrivateScheme`: one-shot $(N, K, \mathbf{M},
  \mathbf{F})$ heterogeneous demand-private coded caching scheme (`model.tex`, eqs. (6)–(20)).
- `Papers.arxiv_2610_13914.DemandPrivateScheme.mutualInfoBitsRV_demand_tx_eq_zero`,
  `DemandPrivateScheme.cond_tx_entropy_eq`: Remark 1, proving $I(\overline{D}; X_{\overline{D}})
  = 0$ and equality of
  conditional broadcast entropies $H(X_{\overline{D}} \mid \overline{D} = \overline{d}_1) =
  H(X_{\overline{D}} \mid \overline{D} = \overline{d}_2)$ for $K \ge 2$.
- `Papers.arxiv_2610_13914.IsAchievablePrivateTuple`: normalized blocklength-$n$
  achievable memory–rate region with sublinear shared-randomness rate.
- `Papers.arxiv_2610_13914.exists_oneShot_violating_dp1`: compiling one-shot scheme
  at $F_0 = F_1 = 1$, $M_0 = 0$, $M_1 = 2$ achieving rate $R = 1 < 2 = F_0 + F_1 - 2M_0$ via a
  1-bit secret key $S_0 \in \{0, 1\}$.
- `Papers.arxiv_2610_13914.exists_oneUser_violating_remark1`: compiling 1-user ($K = 1$)
  demand-private scheme violating Remark 1 ($I(\overline{D}; X_{\overline{D}}) \ne 0$), showing
  $2 \le K$ is sharp.

## Source correspondence

In `model.tex`:
- Equations `(1)`–`(5)`: `FileLibrary`, `RandSpace`, `DemandSpace`, `SampleSpace`, `jointMeasure`,
  `indepFun_files_rand_demand`, `indepFun_demandAt_otherDemands`.
- Equations `(6)`–`(22)`: `DemandPrivateScheme`, `DemandPrivateScheme.maxRate`,
  `DemandPrivateScheme.avgRate`, `DemandPrivateScheme.condEntropyBitsRV_reqFile_eq_zero`.
- Remark 1 (`model.tex`, eqs. `(23)`–`(24)`):
  `DemandPrivateScheme.mutualInfoBitsRV_demand_tx_eq_zero`,
  `DemandPrivateScheme.indepFun_demand_tx`, `DemandPrivateScheme.cond_tx_entropy_eq`.
- Normalized rate-memory region (`model.tex` line 171 & `results.tex` Section III-B):
  `IsAchievablePrivateTuple`.

## Formalization Notes

In `model.tex` eqs. (6)–(7), $Z_k = (C_k(S_k, \overline{W}), S_k)$ places no cardinality bound on
$\mathcal{S}_k$, whereas `converse.tex` eq. (59) bounds
$H(Z_0 \mid \dots) \le M_0$; `exists_oneShot_violating_dp1` witnesses that in the literal one-shot
model an uncharged 1-bit secret key $S_0$ achieves $R = 1 < 2 = F_0 + F_1 - 2M_0$. Under
`IsAchievablePrivateTuple` (requiring $\frac{1}{n} \log_2 |\mathcal{S}_k^{(n)}| \to 0$), all
bounds `(DP1)`–`(DP8)` hold. In `model.tex` Remark 1 (lines 141–167),
$2 \le K$ (required by eq. (23) for a second user $i \ne k$ and witnessed sharp by
`exists_oneUser_violating_remark1`) and positive demand probabilities
$p_{\overline{D}}(\overline{d}_1), p_{\overline{D}}(\overline{d}_2) \ne 0$ (satisfied everywhere
under the uniform demand assumption `uniformDemandPMF` of `model.tex` line 166) are stated
explicitly.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set InformationTheory

namespace Papers.arxiv_2610_13914

section BitEntropyCalculus

variable {Ω X Y Z W : Type*} [MeasurableSpace Ω]
  [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
  [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
  [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
  [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]

private lemma log_two_pos : 0 < Real.log 2 :=
  Real.log_pos one_lt_two

/-- Base-2 Shannon entropy $H(U)$ in bits of a finite-alphabet random variable $U$. -/
@[expose] def shannonEntropyBitsRV (U : Ω → X) (P : Measure Ω) : ℝ :=
  shannonEntropyRVReal U P / Real.log 2

omit [MeasurableSingletonClass X] in
/-- Definitional unfolding of `shannonEntropyBitsRV`. -/
lemma shannonEntropyBitsRV_def (U : Ω → X) (P : Measure Ω) :
    shannonEntropyBitsRV U P = shannonEntropyRVReal U P / Real.log 2 := rfl

/-- Base-2 conditional Shannon entropy $H(U \mid V)$ in bits. -/
@[expose] def condEntropyBitsRV (U : Ω → X) (V : Ω → Y) (P : Measure Ω) : ℝ :=
  condEntropyRVReal U V P / Real.log 2

omit [MeasurableSingletonClass X] [MeasurableSingletonClass Y] in
/-- Definitional unfolding of `condEntropyBitsRV`. -/
lemma condEntropyBitsRV_def (U : Ω → X) (V : Ω → Y) (P : Measure Ω) :
    condEntropyBitsRV U V P = condEntropyRVReal U V P / Real.log 2 := rfl

/-- Base-2 mutual information $I(U; V)$ in bits. -/
@[expose] def mutualInfoBitsRV (U : Ω → X) (V : Ω → Y) (P : Measure Ω) : ℝ :=
  (mutualInfoRV U V P).toReal / Real.log 2

omit [Fintype X] [MeasurableSingletonClass X] [Fintype Y] [MeasurableSingletonClass Y] in
/-- Definitional unfolding of `mutualInfoBitsRV`. -/
lemma mutualInfoBitsRV_def (U : Ω → X) (V : Ω → Y) (P : Measure Ω) :
    mutualInfoBitsRV U V P = (mutualInfoRV U V P).toReal / Real.log 2 := rfl

/-- Base-2 conditional mutual information $I(U; V \mid W)$ in bits. -/
@[expose] def condMutualInfoBitsRV (U : Ω → X) (V : Ω → Y) (W : Ω → Z) (P : Measure Ω) : ℝ :=
  condMutualInfoRVReal U V W P / Real.log 2

omit [MeasurableSingletonClass X] [MeasurableSingletonClass Y] [MeasurableSingletonClass Z] in
/-- Definitional unfolding of `condMutualInfoBitsRV`. -/
lemma condMutualInfoBitsRV_def (U : Ω → X) (V : Ω → Y) (W : Ω → Z) (P : Measure Ω) :
    condMutualInfoBitsRV U V W P = condMutualInfoRVReal U V W P / Real.log 2 := rfl

omit [MeasurableSingletonClass X] in
/-- Nonnegativity of `shannonEntropyBitsRV` under a probability measure. -/
theorem shannonEntropyBitsRV_nonneg (U : Ω → X) (P : Measure Ω) [IsProbabilityMeasure P] :
    0 ≤ shannonEntropyBitsRV U P :=
  div_nonneg (shannonEntropyReal_nonneg _) log_two_pos.le

/-- Nonnegativity of `condEntropyBitsRV` under a probability measure. -/
theorem condEntropyBitsRV_nonneg (U : Ω → X) (V : Ω → Y) (P : Measure Ω)
    [IsProbabilityMeasure P] :
    0 ≤ condEntropyBitsRV U V P :=
  div_nonneg (condEntropyRVReal_nonneg U V P) log_two_pos.le

omit [Fintype X] [MeasurableSingletonClass X] [Fintype Y] [MeasurableSingletonClass Y] in
/-- Nonnegativity of `mutualInfoBitsRV`. -/
theorem mutualInfoBitsRV_nonneg (U : Ω → X) (V : Ω → Y) (P : Measure Ω) :
    0 ≤ mutualInfoBitsRV U V P :=
  div_nonneg ENNReal.toReal_nonneg log_two_pos.le

/-- Nonnegativity of `condMutualInfoBitsRV` under a probability measure. -/
theorem condMutualInfoBitsRV_nonneg {U : Ω → X} {V : Ω → Y} {W : Ω → Z} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hW : AEMeasurable W P) :
    0 ≤ condMutualInfoBitsRV U V W P :=
  div_nonneg (condMutualInfoRVReal_nonneg hU hV hW) log_two_pos.le

/-- Cardinality upper bound $H(U) \le \log_2 |X|$ in bits. -/
theorem shannonEntropyBitsRV_le_log_card (U : Ω → X) (P : Measure Ω) [IsProbabilityMeasure P] :
    shannonEntropyBitsRV U P ≤ Real.log (Fintype.card X) / Real.log 2 :=
  div_le_div_of_nonneg_right (shannonEntropyReal_le_log_card _) log_two_pos.le

/-- A random variable valued in `Fin (2 ^ n)` has entropy at most `n` bits. -/
theorem shannonEntropyBitsRV_fin_two_pow_le {n : ℕ} (U : Ω → Fin (2 ^ n)) (P : Measure Ω)
    [IsProbabilityMeasure P] :
    shannonEntropyBitsRV U P ≤ (n : ℝ) := by
  have hcard : Real.log (Fintype.card (Fin (2 ^ n))) = (n : ℝ) * Real.log 2 := by
    rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hle := shannonEntropyBitsRV_le_log_card U P
  rw [hcard, mul_div_cancel_right₀ _ log_two_pos.ne'] at hle
  exact hle

/-- A random variable uniformly distributed over `Fin (2 ^ n)` has entropy `n` bits. -/
theorem shannonEntropyBitsRV_uniform_fin_two_pow {n : ℕ} {U : Ω → Fin (2 ^ n)} {P : Measure Ω}
    (hunif : P.map U = (PMF.uniformFintype (Fin (2 ^ n))).toMeasure) :
    shannonEntropyBitsRV U P = (n : ℝ) := by
  rw [shannonEntropyBitsRV_def, shannonEntropyRVReal_def, hunif, shannonEntropyReal_toMeasure,
    (pmfShannonEntropyReal_eq_log_card_iff _).2 rfl, Fintype.card_fin, Nat.cast_pow,
    Nat.cast_ofNat, Real.log_pow, mul_div_cancel_right₀ _ log_two_pos.ne']

/-- Binary chain rule $H(U, V) = H(V) + H(U \mid V)$ in bits. -/
theorem shannonEntropyBitsRV_prod_eq_right {U : Ω → X} {V : Ω → Y} {P : Measure Ω}
    [IsFiniteMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    shannonEntropyBitsRV (fun ω => (U ω, V ω)) P =
      shannonEntropyBitsRV V P + condEntropyBitsRV U V P := by
  simp only [shannonEntropyBitsRV_def, condEntropyBitsRV_def,
    shannonEntropyRVReal_prod_eq_right hU hV, add_div]

/-- Binary chain rule $H(U, V) = H(U) + H(V \mid U)$ in bits. -/
theorem shannonEntropyBitsRV_prod_eq_left {U : Ω → X} {V : Ω → Y} {P : Measure Ω}
    [IsFiniteMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    shannonEntropyBitsRV (fun ω => (U ω, V ω)) P =
      shannonEntropyBitsRV U P + condEntropyBitsRV V U P := by
  simp only [shannonEntropyBitsRV_def, condEntropyBitsRV_def,
    shannonEntropyRVReal_prod_eq_left hU hV, add_div]

/-- Conditional chain rule $H(U, V \mid W) = H(V \mid W) + H(U \mid V, W)$ in bits. -/
theorem condEntropyBitsRV_prod_left {U : Ω → X} {V : Ω → Y} {W : Ω → Z} {P : Measure Ω}
    [IsFiniteMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hW : AEMeasurable W P) :
    condEntropyBitsRV (fun ω => (U ω, V ω)) W P =
      condEntropyBitsRV V W P + condEntropyBitsRV U (fun ω => (V ω, W ω)) P := by
  simp only [condEntropyBitsRV_def, condEntropyRVReal_prod_left hU hV hW, add_div]

/-- Conditioning reduces entropy: $H(U \mid V) \le H(U)$ in bits. -/
theorem condEntropyBitsRV_le_shannonEntropyBitsRV {U : Ω → X} {V : Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    condEntropyBitsRV U V P ≤ shannonEntropyBitsRV U P :=
  div_le_div_of_nonneg_right (condEntropyRVReal_le_shannonEntropyRVReal hU hV) log_two_pos.le

/-- Adding an observation cannot increase conditional entropy: $H(U \mid V, W) \le H(U \mid W)$. -/
theorem condEntropyBitsRV_prod_right_le {U : Ω → X} {V : Ω → Y} {W : Ω → Z} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hW : AEMeasurable W P) :
    condEntropyBitsRV U (fun ω => (V ω, W ω)) P ≤ condEntropyBitsRV U W P :=
  div_le_div_of_nonneg_right (condEntropyRVReal_prod_right_le hU hV hW) log_two_pos.le

/-- Conditional data-processing inequality: $H(U \mid V) \le H(U \mid h(V))$ in bits. -/
theorem condEntropyBitsRV_le_comp_right {U : Ω → X} {V : Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    {h : Y → Z} (hh : Measurable h) :
    condEntropyBitsRV U V P ≤ condEntropyBitsRV U (h ∘ V) P :=
  div_le_div_of_nonneg_right (condEntropyRVReal_le_comp_right hU hV hh) log_two_pos.le

/-- Deterministic function of the conditioning variable has zero conditional entropy in bits. -/
theorem condEntropyBitsRV_comp_self {g : Y → X} {V : Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hg : Measurable g) (hV : AEMeasurable V P) :
    condEntropyBitsRV (g ∘ V) V P = 0 := by
  simp [condEntropyBitsRV_def, condEntropyRVReal_comp_self hg hV]

omit [MeasurableSingletonClass X] in
/-- Invariance of `shannonEntropyBitsRV` under measurable equivalences. -/
theorem shannonEntropyBitsRV_comp_equiv (e : X ≃ᵐ Y) {U : Ω → X} {P : Measure Ω}
    (hU : AEMeasurable U P) :
    shannonEntropyBitsRV (e ∘ U) P = shannonEntropyBitsRV U P := by
  simp [shannonEntropyBitsRV_def, shannonEntropyRVReal_comp_equiv e hU]

omit [MeasurableSingletonClass X] in
/-- Invariance of `condEntropyBitsRV` under measurable equivalences on the first variable. -/
theorem condEntropyBitsRV_comp_equiv_left (e : X ≃ᵐ Y) {U : Ω → X} {V : Ω → Z} {P : Measure Ω}
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    condEntropyBitsRV (e ∘ U) V P = condEntropyBitsRV U V P := by
  simp [condEntropyBitsRV_def, condEntropyRVReal_comp_equiv_left e hU hV]

omit [MeasurableSingletonClass Y] in
/-- Invariance of `condEntropyBitsRV` under measurable equivalences on the second variable. -/
theorem condEntropyBitsRV_comp_equiv_right (e : Y ≃ᵐ Z) {U : Ω → X} {V : Ω → Y} {P : Measure Ω}
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    condEntropyBitsRV U (e ∘ V) P = condEntropyBitsRV U V P := by
  simp [condEntropyBitsRV_def, condEntropyRVReal_comp_equiv_right e hU hV]

/-- If $H(U \mid V) = 0$, then $H(U, V) = H(V)$. -/
theorem condEntropyBitsRV_eq_zero_add {U : Ω → X} {V : Ω → Y} {P : Measure Ω}
    [IsFiniteMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (h0 : condEntropyBitsRV U V P = 0) :
    shannonEntropyBitsRV (fun ω => (U ω, V ω)) P = shannonEntropyBitsRV V P := by
  rw [shannonEntropyBitsRV_prod_eq_right hU hV, h0, add_zero]

/-- If $H(U \mid V, W) = 0$, then $H(U, V \mid W) = H(V \mid W)$. -/
theorem condEntropyBitsRV_eq_zero_cond_add {U : Ω → X} {V : Ω → Y} {W : Ω → Z} {P : Measure Ω}
    [IsFiniteMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hW : AEMeasurable W P)
    (h0 : condEntropyBitsRV U (fun ω => (V ω, W ω)) P = 0) :
    condEntropyBitsRV (fun ω => (U ω, V ω)) W P = condEntropyBitsRV V W P := by
  rw [condEntropyBitsRV_prod_left hU hV hW, h0, add_zero]

/-- Conditional submodularity of Shannon entropy in bits:
$H(A, B, C \mid W) + H(C \mid W) \le H(A, C \mid W) + H(B, C \mid W)$. -/
theorem condEntropyBitsRV_submodular {A : Ω → X} {B : Ω → Y} {C : Ω → Z} {D : Ω → W}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hA : AEMeasurable A P) (hB : AEMeasurable B P) (hC : AEMeasurable C P)
    (hD : AEMeasurable D P) :
    condEntropyBitsRV (fun ω => (A ω, (B ω, C ω))) D P + condEntropyBitsRV C D P ≤
      condEntropyBitsRV (fun ω => (A ω, C ω)) D P +
        condEntropyBitsRV (fun ω => (B ω, C ω)) D P := by
  have h1 := condEntropyBitsRV_prod_left hA (hB.prodMk hC) hD
  have h1' : condEntropyBitsRV A (fun ω => ((B ω, C ω), D ω)) P =
      condEntropyBitsRV A (fun ω => (B ω, C ω, D ω)) P :=
    (condEntropyBitsRV_comp_equiv_right MeasurableEquiv.prodAssoc hA
      ((hB.prodMk hC).prodMk hD)).symm
  rw [h1'] at h1
  have h2 := condEntropyBitsRV_prod_left hA hC hD
  have h3 := condEntropyBitsRV_prod_right_le hA hB (hC.prodMk hD)
  linarith

/-- Mutual information entropy-drop identity $I(U; V) = H(U) - H(U \mid V)$ in bits. -/
theorem mutualInfoBitsRV_eq_sub_condEntropyBitsRV {U : Ω → X} {V : Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    mutualInfoBitsRV U V P = shannonEntropyBitsRV U P - condEntropyBitsRV U V P := by
  simp only [mutualInfoBitsRV_def, shannonEntropyBitsRV_def, condEntropyBitsRV_def,
    toReal_mutualInfoRV_eq_sub_condEntropyRVReal hU hV, sub_div]

/-- Conditional mutual information entropy-drop identity
$I(U; V \mid W) = H(U \mid W) - H(U \mid V, W)$ in bits. -/
theorem condMutualInfoBitsRV_eq_cond_sub {U : Ω → X} {V : Ω → Y} {W : Ω → Z} {P : Measure Ω}
    [IsFiniteMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hW : AEMeasurable W P) :
    condMutualInfoBitsRV U V W P =
      condEntropyBitsRV U W P - condEntropyBitsRV U (fun ω => (V ω, W ω)) P := by
  simp only [condMutualInfoBitsRV_def, condEntropyBitsRV_def,
    condMutualInfoRVReal_eq_cond_sub hU hV hW, sub_div]

omit [Fintype X] [Fintype Y] in
/-- Vanishing of `mutualInfoBitsRV` characterizes independence of random variables. -/
theorem mutualInfoBitsRV_eq_zero_iff_indepFun [Finite X] [Finite Y]
    {U : Ω → X} {V : Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    mutualInfoBitsRV U V P = 0 ↔ U ⟂ᵢ[P] V := by
  have : Fintype X := Fintype.ofFinite X
  have : Fintype Y := Fintype.ofFinite Y
  rw [mutualInfoBitsRV_def, div_eq_zero_iff, or_iff_left log_two_pos.ne',
    ENNReal.toReal_eq_zero_iff, or_iff_left (mutualInfoRV_ne_top_of_fintype U V P),
    mutualInfoRV_eq_zero_iff_indepFun hU hV]

/-- Chain rule for mutual information in bits:
$I((U_1, U_2); V) = I(U_1; V) + I(U_2; V \mid U_1)$. -/
theorem mutualInfoBitsRV_prod_left {U₁ : Ω → X} {U₂ : Ω → Y} {V : Ω → Z} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU₁ : AEMeasurable U₁ P) (hU₂ : AEMeasurable U₂ P)
    (hV : AEMeasurable V P) :
    mutualInfoBitsRV (fun ω => (U₁ ω, U₂ ω)) V P =
      mutualInfoBitsRV U₁ V P + condMutualInfoBitsRV U₂ V U₁ P := by
  have hcond : condEntropyBitsRV (fun ω => (U₁ ω, U₂ ω)) V P =
      condEntropyBitsRV U₁ V P + condEntropyBitsRV U₂ (fun ω => (U₁ ω, V ω)) P := by
    have hcomm : condEntropyBitsRV (fun ω => (U₁ ω, U₂ ω)) V P =
        condEntropyBitsRV (fun ω => (U₂ ω, U₁ ω)) V P := by
      change condEntropyBitsRV (MeasurableEquiv.prodComm ∘ fun ω => (U₂ ω, U₁ ω)) V P = _
      exact condEntropyBitsRV_comp_equiv_left MeasurableEquiv.prodComm (hU₂.prodMk hU₁) hV
    rw [hcomm, condEntropyBitsRV_prod_left hU₂ hU₁ hV]
  rw [mutualInfoBitsRV_eq_sub_condEntropyBitsRV (hU₁.prodMk hU₂) hV,
    mutualInfoBitsRV_eq_sub_condEntropyBitsRV hU₁ hV,
    condMutualInfoBitsRV_eq_cond_sub hU₂ hV hU₁,
    shannonEntropyBitsRV_prod_eq_left hU₁ hU₂,
    hcond]
  have hswap : condEntropyBitsRV U₂ (fun ω => (V ω, U₁ ω)) P =
      condEntropyBitsRV U₂ (fun ω => (U₁ ω, V ω)) P := by
    change condEntropyBitsRV U₂ (MeasurableEquiv.prodComm ∘ fun ω => (U₁ ω, V ω)) P = _
    exact condEntropyBitsRV_comp_equiv_right MeasurableEquiv.prodComm hU₂ (hU₁.prodMk hV)
  rw [hswap]
  ring

omit [Fintype W] in
/-- Conditional mutual information $I(U; V \mid W)$ is bounded above by $I(U; (Z', W, V))$. -/
theorem condMutualInfoBitsRV_le_mutualInfoBitsRV_prod [Finite W] {U₁ : Ω → X} {U₂ : Ω → Y}
    {U₃ : Ω → Z} {Z' : Ω → W} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU₁ : AEMeasurable U₁ P) (hU₂ : AEMeasurable U₂ P) (hU₃ : AEMeasurable U₃ P)
    (hZ' : AEMeasurable Z' P) :
    condMutualInfoBitsRV U₁ U₂ U₃ P ≤ mutualInfoBitsRV U₁ (fun ω => (Z' ω, U₃ ω, U₂ ω)) P := by
  have : Fintype W := Fintype.ofFinite W
  rw [condMutualInfoBitsRV_eq_cond_sub hU₁ hU₂ hU₃,
    mutualInfoBitsRV_eq_sub_condEntropyBitsRV hU₁ (hZ'.prodMk (hU₃.prodMk hU₂))]
  have h1 := condEntropyBitsRV_le_shannonEntropyBitsRV hU₁ hU₃
  have h2 : condEntropyBitsRV U₁ (fun ω => (Z' ω, U₃ ω, U₂ ω)) P ≤
      condEntropyBitsRV U₁ (fun ω => (U₂ ω, U₃ ω)) P := by
    let proj : W × Z × Y → Y × Z := fun t => (t.2.2, t.2.1)
    change condEntropyBitsRV U₁ (fun ω => (Z' ω, U₃ ω, U₂ ω)) P ≤
      condEntropyBitsRV U₁ (proj ∘ fun ω => (Z' ω, U₃ ω, U₂ ω)) P
    exact condEntropyBitsRV_le_comp_right hU₁ (hZ'.prodMk (hU₃.prodMk hU₂)) Measurable.of_discrete
  linarith

omit [Fintype X] [Fintype Y] in
/-- If $D$ and $U$ are independent under $P$ and $P(D = d) \neq 0$, then the conditional law
of $U$ given $D = d$ coincides with the unconditional law of $U$. -/
theorem cond_map_eq_of_indepFun [Countable Y] {D : Ω → X} {U : Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hD : Measurable D) (hU : Measurable U)
    (hind : D ⟂ᵢ[P] U) {d : X} (hd : P (D ⁻¹' {d}) ≠ 0) :
    (P[|D ← d]).map U = P.map U := by
  have : IsProbabilityMeasure P[|D ← d] := cond_isProbabilityMeasure hd
  refine Measure.ext_iff_singleton.mpr fun y => ?_
  rw [Measure.map_apply hU (measurableSet_singleton y),
    Measure.map_apply hU (measurableSet_singleton y),
    cond_apply (hD (measurableSet_singleton d)),
    hind.measure_inter_preimage_eq_mul {d} {y} (measurableSet_singleton d)
      (measurableSet_singleton y),
    ← mul_assoc, ENNReal.inv_mul_cancel hd (measure_ne_top P _), one_mul]

private lemma map_prodAssoc_prod {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [Countable α] [Countable β] [Countable γ]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β] [MeasurableSingletonClass γ]
    (μ : Measure α) (ν : Measure β) (η : Measure γ) :
    ((μ.prod ν).prod η).map MeasurableEquiv.prodAssoc = μ.prod (ν.prod η) := by
  refine Measure.ext_iff_singleton.mpr fun ⟨a, b, c⟩ => ?_
  rw [Measure.map_apply MeasurableEquiv.prodAssoc.measurable (measurableSet_singleton _)]
  have hpre : MeasurableEquiv.prodAssoc ⁻¹' ({(a, b, c)} : Set (α × β × γ)) = {((a, b), c)} := by
    ext ⟨⟨a', b'⟩, c'⟩; simp [MeasurableEquiv.prodAssoc, and_assoc]
  rw [hpre, ← Set.singleton_prod_singleton (a := (a, b)) (b := c),
    ← Set.singleton_prod_singleton (a := a) (b := b),
    ← Set.singleton_prod_singleton (a := a) (b := (b, c)),
    ← Set.singleton_prod_singleton (a := b) (b := c),
    Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, mul_assoc]

private lemma map_prodAssoc_symm_prod {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [Countable α] [Countable β] [Countable γ]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β] [MeasurableSingletonClass γ]
    (μ : Measure α) (ν : Measure β) (η : Measure γ) :
    (μ.prod (ν.prod η)).map MeasurableEquiv.prodAssoc.symm = (μ.prod ν).prod η := by
  rw [← map_prodAssoc_prod μ ν η, MeasurableEquiv.map_symm_map]

omit [Fintype X] [Fintype Y] [Fintype Z] in
/-- If $U$ and $V$ are independent and $(U, V)$ is independent of $W$, then $U$ is independent
of $(V, W)$. -/
theorem indepFun_prod_right_of_indepFun [Countable X] [Countable Y] [Countable Z]
    {U : Ω → X} {V : Ω → Y} {W : Ω → Z} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : Measurable U) (hV : Measurable V) (hW : Measurable W)
    (hUV : U ⟂ᵢ[P] V) (hUVW : (fun ω => (U ω, V ω)) ⟂ᵢ[P] W) :
    U ⟂ᵢ[P] (fun ω => (V ω, W ω)) := by
  have h1 : P.map (fun ω => (U ω, (V ω, W ω))) =
      (P.map U).prod ((P.map V).prod (P.map W)) := by
    have hcomp : P.map (fun ω => (U ω, (V ω, W ω))) =
        (P.map (fun ω => ((U ω, V ω), W ω))).map MeasurableEquiv.prodAssoc := by
      rw [Measure.map_map MeasurableEquiv.prodAssoc.measurable
        ((hU.prodMk hV).prodMk hW)]; rfl
    rw [hcomp, hUVW.map_prod_eq_prod_map_map (hU.prodMk hV).aemeasurable hW.aemeasurable,
      hUV.map_prod_eq_prod_map_map hU.aemeasurable hV.aemeasurable, map_prodAssoc_prod]
  have hsnd : P.map (fun ω => (V ω, W ω)) = (P.map V).prod (P.map W) := by
    have h : (P.map (fun ω => (U ω, (V ω, W ω)))).snd = P.map (fun ω => (V ω, W ω)) :=
      Measure.snd_map_prodMk₀ hU.aemeasurable (hV.prodMk hW).aemeasurable
    rw [← h, h1, Measure.snd_prod]
  rw [indepFun_iff_map_prod_eq_prod_map_map hU.aemeasurable (hV.prodMk hW).aemeasurable,
    h1, hsnd]

omit [Fintype X] [Fintype Y] in
/-- One-time-pad independence lemma: if $S$ is uniformly distributed on a finite additive group
$G$ and independent of $(U_1, U_2)$, where $U_1$ and $U_2$ are themselves independent, then
$U_1$ is independent of $(U_2, f(U_1, U_2) + S)$ for any function $f$. -/
theorem indepFun_fst_prod_add_of_uniform [Finite X] [Finite Y]
    {G : Type*} [Fintype G] [Nonempty G] [AddCommGroup G]
    [MeasurableSpace G] [MeasurableSingletonClass G]
    {U₁ : Ω → X} {U₂ : Ω → Y} {S : Ω → G} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU₁ : Measurable U₁) (hU₂ : Measurable U₂) (hS : Measurable S)
    (h12 : U₁ ⟂ᵢ[P] U₂) (h12S : (fun ω => (U₁ ω, U₂ ω)) ⟂ᵢ[P] S)
    (hSunif : P.map S = (PMF.uniformFintype G).toMeasure) (f : X × Y → G) :
    U₁ ⟂ᵢ[P] (fun ω => (U₂ ω, f (U₁ ω, U₂ ω) + S ω)) := by
  have hfS : Measurable (fun ω => f (U₁ ω, U₂ ω) + S ω) :=
    (Measurable.of_discrete.comp (hU₁.prodMk hU₂)).add hS
  let Y_rv : Ω → Y × G := fun ω => (U₂ ω, f (U₁ ω, U₂ ω) + S ω)
  have hY : Measurable Y_rv := hU₂.prodMk hfS
  let φ : (X × Y) × G ≃ᵐ (X × Y) × G :=
    { toFun := fun t => (t.1, f t.1 + t.2)
      invFun := fun t => (t.1, t.2 - f t.1)
      left_inv := fun ⟨u, s⟩ => by simp
      right_inv := fun ⟨u, y⟩ => by simp
      measurable_toFun := Measurable.of_discrete
      measurable_invFun := Measurable.of_discrete }
  have hjoint : P.map (fun ω => ((U₁ ω, U₂ ω), f (U₁ ω, U₂ ω) + S ω)) =
      (P.map (fun ω => (U₁ ω, U₂ ω))).prod (PMF.uniformFintype G).toMeasure := by
    have hcomp : P.map (fun ω => ((U₁ ω, U₂ ω), f (U₁ ω, U₂ ω) + S ω)) =
        (P.map (fun ω => ((U₁ ω, U₂ ω), S ω))).map φ := by
      rw [Measure.map_map φ.measurable ((hU₁.prodMk hU₂).prodMk hS)]; rfl
    rw [hcomp, h12S.map_prod_eq_prod_map_map (hU₁.prodMk hU₂).aemeasurable hS.aemeasurable, hSunif]
    refine Measure.ext_iff_singleton.mpr fun ⟨u, y⟩ => ?_
    rw [Measure.map_apply φ.measurable (measurableSet_singleton (u, y))]
    have hpre : φ ⁻¹' ({(u, y)} : Set ((X × Y) × G)) = {(u, y - f u)} := by
      ext ⟨u', s'⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, φ]
      refine ⟨?_, ?_⟩
      · rintro ⟨rfl, rfl⟩; simp
      · rintro ⟨rfl, rfl⟩; simp
    rw [hpre, ← Set.singleton_prod_singleton (a := u) (b := y - f u),
      ← Set.singleton_prod_singleton (a := u) (b := y),
      Measure.prod_prod, Measure.prod_prod,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.uniformFintype_apply, PMF.uniformFintype_apply]
  rw [h12.map_prod_eq_prod_map_map hU₁.aemeasurable hU₂.aemeasurable] at hjoint
  have hassoc : P.map (fun ω => (U₁ ω, Y_rv ω)) =
      (P.map U₁).prod ((P.map U₂).prod (PMF.uniformFintype G).toMeasure) := by
    have h1 : P.map (fun ω => (U₁ ω, Y_rv ω)) =
        (P.map (fun ω => ((U₁ ω, U₂ ω), f (U₁ ω, U₂ ω) + S ω))).map MeasurableEquiv.prodAssoc := by
      rw [Measure.map_map MeasurableEquiv.prodAssoc.measurable
        ((hU₁.prodMk hU₂).prodMk hfS)]
      rfl
    rw [h1, hjoint, map_prodAssoc_prod]
  have hrhs_marg : P.map Y_rv = (P.map U₂).prod (PMF.uniformFintype G).toMeasure := by
    have hsnd : (P.map (fun ω => (U₁ ω, Y_rv ω))).snd = P.map Y_rv :=
      Measure.snd_map_prodMk₀ hU₁.aemeasurable hY.aemeasurable
    rw [← hsnd, hassoc, Measure.snd_prod]
  exact (indepFun_iff_map_prod_eq_prod_map_map hU₁.aemeasurable hY.aemeasurable).2
    (hassoc.trans (by rw [hrhs_marg]))

end BitEntropyCalculus

section SampleSpaceAndMeasure

/-- Library of $N$ files where file $i \in [N]$ has size $F_i$ bits and takes values in
$[2^{F_i}]$. -/
abbrev FileLibrary {N : ℕ} (F : Fin N → ℕ) : Type :=
  ∀ i : Fin N, Fin (2 ^ F i)

/-- Joint shared-randomness space $\prod_{k=0}^{K-1} \mathcal{S}_k$ where $\mathcal{S}_k$ is
modeled canonically as `Fin (S k)`. -/
abbrev RandSpace {K : ℕ} (S : Fin K → ℕ) : Type :=
  ∀ k : Fin K, Fin (S k)

/-- Demand-vector space $[N]^K$. -/
abbrev DemandSpace (N K : ℕ) : Type :=
  Fin K → Fin N

/-- Canonical product sample space for $(\overline{W}, \overline{S}, \overline{D})$. -/
abbrev SampleSpace {N K : ℕ} (F : Fin N → ℕ) (S : Fin K → ℕ) : Type :=
  FileLibrary F × RandSpace S × DemandSpace N K

/-- Leave-one-out subvector $\overline{v}_{-k} = (v_0, \dots, v_{k-1}, v_{k+1}, \dots, v_{K-1})$. -/
@[expose] def deleteIdx {K : ℕ} {α : Type*} (k : Fin K) (v : Fin K → α) :
    {j : Fin K // j ≠ k} → α :=
  fun j => v j.1

/-- Definitional unfolding of `deleteIdx`. -/
lemma deleteIdx_def {K : ℕ} {α : Type*} (k : Fin K) (v : Fin K → α) :
    deleteIdx k v = fun j : {j : Fin K // j ≠ k} => v j.1 := rfl

/-- Evaluation of `deleteIdx k v` at `j`. -/
@[simp] lemma deleteIdx_apply {K : ℕ} {α : Type*} (k : Fin K) (v : Fin K → α)
    (j : {j : Fin K // j ≠ k}) :
    deleteIdx k v j = v j.1 := rfl

/-- Dependent leave-one-out subvector $\overline{v}_{-k}$ for dependent families
`v : ∀ j : Fin K, α j`. -/
@[expose] def deleteDepIdx {K : ℕ} {α : Fin K → Type*} (k : Fin K) (v : ∀ j : Fin K, α j) :
    ∀ j : {j : Fin K // j ≠ k}, α j.1 :=
  fun j => v j.1

/-- Definitional unfolding of `deleteDepIdx`. -/
lemma deleteDepIdx_def {K : ℕ} {α : Fin K → Type*} (k : Fin K) (v : ∀ j : Fin K, α j) :
    deleteDepIdx k v = fun j : {j : Fin K // j ≠ k} => v j.1 := rfl

/-- Evaluation of `deleteDepIdx k v` at `j`. -/
@[simp] lemma deleteDepIdx_apply {K : ℕ} {α : Fin K → Type*} (k : Fin K) (v : ∀ j : Fin K, α j)
    (j : {j : Fin K // j ≠ k}) :
    deleteDepIdx k v j = v j.1 := rfl

/-- User involution on `Fin 2` exchanging User 0 and User 1. -/
@[expose] def otherUser : Fin 2 ≃ Fin 2 where
  toFun | 0 => 1 | 1 => 0
  invFun | 0 => 1 | 1 => 0
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- `otherUser k` is always distinct from `k`. -/
@[simp] lemma otherUser_ne (k : Fin 2) : otherUser k ≠ k := by
  fin_cases k <;> decide

/-- `otherUser` is an involution. -/
@[simp] lemma otherUser_otherUser (k : Fin 2) : otherUser (otherUser k) = k := by
  fin_cases k <;> rfl

/-- For `K = 2`, `deleteIdx k u = deleteIdx k v` iff `u (otherUser k) = v (otherUser k)`. -/
lemma deleteIdx_fin_two_eq_iff {α : Type*} (k : Fin 2) (u v : Fin 2 → α) :
    deleteIdx k u = deleteIdx k v ↔ u (otherUser k) = v (otherUser k) := by
  rw [funext_iff, Subtype.forall]
  simp only [deleteIdx_apply]
  refine ⟨fun h => h (otherUser k) (otherUser_ne k), fun h j hj => ?_⟩
  fin_cases k <;> fin_cases j <;> simp_all [otherUser]

/-- Uniform product probability measure on the $N$ independent files $W_0, \dots, W_{N-1}$. -/
@[expose] def fileMeasure {N : ℕ} (F : Fin N → ℕ) : Measure (FileLibrary F) :=
  Measure.pi (fun i => (PMF.uniformFintype (Fin (2 ^ F i))).toMeasure)

/-- Product probability measure on the $K$ independent shared-randomness variables
$S_0, \dots, S_{K-1}$. -/
@[expose] def randMeasure {K : ℕ} {S : Fin K → ℕ} (pS : ∀ k, PMF (Fin (S k))) :
    Measure (RandSpace S) :=
  Measure.pi (fun k => (pS k).toMeasure)

/-- Product probability measure on the $K$ independent user demands $D_0, \dots, D_{K-1}$. -/
@[expose] def demandMeasure (N K : ℕ) (pD : Fin K → PMF (Fin N)) : Measure (DemandSpace N K) :=
  Measure.pi (fun k => (pD k).toMeasure)

/-- Joint product probability measure on $(\overline{W}, \overline{S}, \overline{D})$ where
$\{W_i\}$, $\{S_k\}$, and $\{D_k\}$ are mutually independent. -/
@[expose] def jointMeasure {N K : ℕ} (F : Fin N → ℕ) {S : Fin K → ℕ}
    (pS : ∀ k, PMF (Fin (S k))) (pD : Fin K → PMF (Fin N)) : Measure (SampleSpace F S) :=
  (fileMeasure F).prod ((randMeasure pS).prod (demandMeasure N K pD))

/-- Definitional unfolding of `fileMeasure`. -/
lemma fileMeasure_def {N : ℕ} (F : Fin N → ℕ) :
    fileMeasure F = Measure.pi (fun i => (PMF.uniformFintype (Fin (2 ^ F i))).toMeasure) := rfl

/-- Definitional unfolding of `randMeasure`. -/
lemma randMeasure_def {K : ℕ} {S : Fin K → ℕ} (pS : ∀ k, PMF (Fin (S k))) :
    randMeasure pS = Measure.pi (fun k => (pS k).toMeasure) := rfl

/-- Definitional unfolding of `demandMeasure`. -/
lemma demandMeasure_def (N K : ℕ) (pD : Fin K → PMF (Fin N)) :
    demandMeasure N K pD = Measure.pi (fun k => (pD k).toMeasure) := rfl

/-- Definitional unfolding of `jointMeasure`. -/
lemma jointMeasure_def {N K : ℕ} (F : Fin N → ℕ) {S : Fin K → ℕ}
    (pS : ∀ k, PMF (Fin (S k))) (pD : Fin K → PMF (Fin N)) :
    jointMeasure F pS pD = (fileMeasure F).prod ((randMeasure pS).prod (demandMeasure N K pD)) :=
  rfl

/-- Uniform i.i.d. demand distribution over $[N]^K$. -/
@[expose] def uniformDemandPMF (N K : ℕ) [NeZero N] : Fin K → PMF (Fin N) :=
  fun _ => PMF.uniformFintype (Fin N)

instance {N : ℕ} (F : Fin N → ℕ) : IsProbabilityMeasure (fileMeasure F) := by
  dsimp [fileMeasure]; infer_instance

instance {K : ℕ} {S : Fin K → ℕ} (pS : ∀ k, PMF (Fin (S k))) :
    IsProbabilityMeasure (randMeasure pS) := by
  dsimp [randMeasure]; infer_instance

instance {N K : ℕ} (pD : Fin K → PMF (Fin N)) :
    IsProbabilityMeasure (demandMeasure N K pD) := by
  dsimp [demandMeasure]; infer_instance

instance {N K : ℕ} (F : Fin N → ℕ) {S : Fin K → ℕ}
    (pS : ∀ k, PMF (Fin (S k))) (pD : Fin K → PMF (Fin N)) :
    IsProbabilityMeasure (jointMeasure F pS pD) := by
  dsimp [jointMeasure]; infer_instance

/-- Random variable $\overline{W}$ of all $N$ files on `SampleSpace F S`. -/
@[expose] def filesRV {N K : ℕ} {F : Fin N → ℕ} {S : Fin K → ℕ} (ω : SampleSpace F S) :
    FileLibrary F :=
  ω.1

/-- Evaluation of `filesRV` at `ω`. -/
@[simp] lemma filesRV_apply {N K : ℕ} {F : Fin N → ℕ} {S : Fin K → ℕ} (ω : SampleSpace F S) :
    filesRV ω = ω.1 := rfl

/-- Random variable $W_i$ of the $i$-th file on `SampleSpace F S`. -/
@[expose] def fileAtRV {N K : ℕ} {F : Fin N → ℕ} {S : Fin K → ℕ} (i : Fin N) (ω : SampleSpace F S) :
    Fin (2 ^ F i) :=
  ω.1 i

/-- Evaluation of `fileAtRV i` at `ω`. -/
@[simp] lemma fileAtRV_apply {N K : ℕ} {F : Fin N → ℕ} {S : Fin K → ℕ} (i : Fin N)
    (ω : SampleSpace F S) :
    fileAtRV i ω = ω.1 i := rfl

/-- Random variable $\overline{S}$ of all shared randomness on `SampleSpace F S`. -/
@[expose] def randRV {N K : ℕ} {F : Fin N → ℕ} {S : Fin K → ℕ} (ω : SampleSpace F S) :
    RandSpace S :=
  ω.2.1

/-- Evaluation of `randRV` at `ω`. -/
@[simp] lemma randRV_apply {N K : ℕ} {F : Fin N → ℕ} {S : Fin K → ℕ} (ω : SampleSpace F S) :
    randRV ω = ω.2.1 := rfl

/-- Random variable $S_k$ of user $k$'s shared randomness on `SampleSpace F S`. -/
@[expose] def randAtRV {N K : ℕ} {F : Fin N → ℕ} {S : Fin K → ℕ} (k : Fin K) (ω : SampleSpace F S) :
    Fin (S k) :=
  ω.2.1 k

/-- Evaluation of `randAtRV k` at `ω`. -/
@[simp] lemma randAtRV_apply {N K : ℕ} {F : Fin N → ℕ} {S : Fin K → ℕ} (k : Fin K)
    (ω : SampleSpace F S) :
    randAtRV k ω = ω.2.1 k := rfl

/-- Random variable $\overline{D}$ of all user demands on `SampleSpace F S`. -/
@[expose] def demandRV {N K : ℕ} {F : Fin N → ℕ} {S : Fin K → ℕ} (ω : SampleSpace F S) :
    DemandSpace N K :=
  ω.2.2

/-- Evaluation of `demandRV` at `ω`. -/
@[simp] lemma demandRV_apply {N K : ℕ} {F : Fin N → ℕ} {S : Fin K → ℕ} (ω : SampleSpace F S) :
    demandRV ω = ω.2.2 := rfl

/-- Random variable $D_k$ of user $k$'s demand on `SampleSpace F S`. -/
@[expose] def demandAtRV {N K : ℕ} {F : Fin N → ℕ} {S : Fin K → ℕ} (k : Fin K)
    (ω : SampleSpace F S) : Fin N :=
  ω.2.2 k

/-- Evaluation of `demandAtRV k` at `ω`. -/
@[simp] lemma demandAtRV_apply {N K : ℕ} {F : Fin N → ℕ} {S : Fin K → ℕ} (k : Fin K)
    (ω : SampleSpace F S) :
    demandAtRV k ω = ω.2.2 k := rfl

/-- Random variable $\overline{D}_{-k}$ of the demands of all users other than $k$. -/
@[expose] def otherDemandsRV {N K : ℕ} {F : Fin N → ℕ} {S : Fin K → ℕ}
    (k : Fin K) (ω : SampleSpace F S) : {j : Fin K // j ≠ k} → Fin N :=
  deleteIdx k ω.2.2

/-- Evaluation of `otherDemandsRV k` at `ω`. -/
@[simp] lemma otherDemandsRV_apply {N K : ℕ} {F : Fin N → ℕ} {S : Fin K → ℕ} (k : Fin K)
    (ω : SampleSpace F S) :
    otherDemandsRV k ω = deleteIdx k ω.2.2 := rfl

/-- Maximum file size $\max_{i \in [N]} F_i$ in bits. -/
@[expose] def maxFileSize {N : ℕ} (F : Fin N → ℕ) : ℕ :=
  Finset.univ.sup F

/-- Requested file $W_{D_k}$ embedded into the common alphabet `Fin (2 ^ maxFileSize F)`. -/
@[expose] def reqFileRV {N K : ℕ} {F : Fin N → ℕ} {S : Fin K → ℕ} (k : Fin K)
    (ω : SampleSpace F S) : Fin (2 ^ maxFileSize F) :=
  Fin.castLE
    (Nat.pow_le_pow_right (by decide) (Finset.le_sup (f := F) (Finset.mem_univ (ω.2.2 k))))
    (ω.1 (ω.2.2 k))

/-- Evaluation of `reqFileRV k` at `ω`. -/
@[simp] lemma reqFileRV_apply {N K : ℕ} {F : Fin N → ℕ} {S : Fin K → ℕ} (k : Fin K)
    (ω : SampleSpace F S) :
    reqFileRV k ω = Fin.castLE
      (Nat.pow_le_pow_right (by decide) (Finset.le_sup (f := F) (Finset.mem_univ (ω.2.2 k))))
      (ω.1 (ω.2.2 k)) := rfl

/-- Marginal law of `filesRV` under `jointMeasure` is `fileMeasure F`. -/
theorem jointMeasure_map_filesRV {N K : ℕ} (F : Fin N → ℕ) {S : Fin K → ℕ}
    (pS : ∀ k, PMF (Fin (S k))) (pD : Fin K → PMF (Fin N)) :
    (jointMeasure F pS pD).map filesRV = fileMeasure F := by
  have h : (filesRV : SampleSpace F S → FileLibrary F) = Prod.fst := rfl
  rw [jointMeasure, h, ← Measure.fst, Measure.fst_prod]

/-- Marginal law of `fileAtRV i` under `jointMeasure` is uniform on `Fin (2 ^ F i)`. -/
theorem jointMeasure_map_fileAtRV {N K : ℕ} (F : Fin N → ℕ) {S : Fin K → ℕ}
    (pS : ∀ k, PMF (Fin (S k))) (pD : Fin K → PMF (Fin N)) (i : Fin N) :
    (jointMeasure F pS pD).map (fileAtRV i) = (PMF.uniformFintype (Fin (2 ^ F i))).toMeasure := by
  have hcomp : (fileAtRV i : SampleSpace F S → Fin (2 ^ F i)) = Function.eval i ∘ filesRV := rfl
  rw [hcomp, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete,
    jointMeasure_map_filesRV, fileMeasure, (measurePreserving_eval _ i).map_eq]

/-- Marginal law of `randRV` under `jointMeasure` is `randMeasure pS`. -/
theorem jointMeasure_map_randRV {N K : ℕ} (F : Fin N → ℕ) {S : Fin K → ℕ}
    (pS : ∀ k, PMF (Fin (S k))) (pD : Fin K → PMF (Fin N)) :
    (jointMeasure F pS pD).map randRV = randMeasure pS := by
  have h : (randRV : SampleSpace F S → RandSpace S) = Prod.fst ∘ Prod.snd := rfl
  rw [jointMeasure, h, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete,
    ← Measure.snd, Measure.snd_prod, ← Measure.fst, Measure.fst_prod]

/-- Marginal law of `randAtRV k` under `jointMeasure` is `(pS k).toMeasure`. -/
theorem jointMeasure_map_randAtRV {N K : ℕ} (F : Fin N → ℕ) {S : Fin K → ℕ}
    (pS : ∀ k, PMF (Fin (S k))) (pD : Fin K → PMF (Fin N)) (k : Fin K) :
    (jointMeasure F pS pD).map (randAtRV k) = (pS k).toMeasure := by
  have hcomp : (randAtRV k : SampleSpace F S → Fin (S k)) = Function.eval k ∘ randRV := rfl
  rw [hcomp, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete,
    jointMeasure_map_randRV, randMeasure, (measurePreserving_eval _ k).map_eq]

/-- Marginal law of `demandRV` under `jointMeasure` is `demandMeasure N K pD`. -/
theorem jointMeasure_map_demandRV {N K : ℕ} (F : Fin N → ℕ) {S : Fin K → ℕ}
    (pS : ∀ k, PMF (Fin (S k))) (pD : Fin K → PMF (Fin N)) :
    (jointMeasure F pS pD).map demandRV = demandMeasure N K pD := by
  have h : (demandRV : SampleSpace F S → DemandSpace N K) = Prod.snd ∘ Prod.snd := rfl
  rw [jointMeasure, h, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete,
    ← Measure.snd, ← Measure.snd, Measure.snd_prod, Measure.snd_prod]

/-- Marginal law of `demandAtRV k` under `jointMeasure` is `(pD k).toMeasure`. -/
theorem jointMeasure_map_demandAtRV {N K : ℕ} (F : Fin N → ℕ) {S : Fin K → ℕ}
    (pS : ∀ k, PMF (Fin (S k))) (pD : Fin K → PMF (Fin N)) (k : Fin K) :
    (jointMeasure F pS pD).map (demandAtRV k) = (pD k).toMeasure := by
  have hcomp : (demandAtRV k : SampleSpace F S → Fin N) = Function.eval k ∘ demandRV := rfl
  rw [hcomp, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete,
    jointMeasure_map_demandRV, demandMeasure, (measurePreserving_eval _ k).map_eq]

/-- Each file $W_i$ has Shannon entropy $H(W_i) = F_i$ bits. -/
theorem shannonEntropyBitsRV_fileAtRV {N K : ℕ} (F : Fin N → ℕ) {S : Fin K → ℕ}
    (pS : ∀ k, PMF (Fin (S k))) (pD : Fin K → PMF (Fin N)) (i : Fin N) :
    shannonEntropyBitsRV (fileAtRV i) (jointMeasure F pS pD) = (F i : ℝ) :=
  shannonEntropyBitsRV_uniform_fin_two_pow (jointMeasure_map_fileAtRV F pS pD i)

/-- For two files ($N = 2$), the pair $(W_0, W_1)$ has joint Shannon entropy $F_0 + F_1$ bits. -/
theorem shannonEntropyBitsRV_filesRV_two {K : ℕ} (F : Fin 2 → ℕ) {S : Fin K → ℕ}
    (pS : ∀ k, PMF (Fin (S k))) (pD : Fin K → PMF (Fin 2)) :
    shannonEntropyBitsRV (fun ω : SampleSpace F S => (fileAtRV 0 ω, fileAtRV 1 ω))
      (jointMeasure F pS pD) = (F 0 : ℝ) + (F 1 : ℝ) := by
  have hind : fileAtRV (F := F) (S := S) 0 ⟂ᵢ[jointMeasure F pS pD] fileAtRV 1 := by
    have hpi : iIndepFun (fun i (w : FileLibrary F) => w i) (fileMeasure F) :=
      iIndepFun_pi (X := fun _ => id) fun _ => measurable_id.aemeasurable
    have h01 : (fun w : FileLibrary F => w 0) ⟂ᵢ[fileMeasure F] (fun w => w 1) :=
      hpi.indepFun (by decide)
    rw [indepFun_iff_map_prod_eq_prod_map_map Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable] at h01 ⊢
    have hmap : ∀ (g : FileLibrary F → Fin (2 ^ F 0) × Fin (2 ^ F 1)),
        (jointMeasure F pS pD).map (fun ω => g ω.1) = (fileMeasure F).map g := fun g => by
      change (jointMeasure F pS pD).map (g ∘ filesRV) = _
      rw [← Measure.map_map Measurable.of_discrete Measurable.of_discrete,
        jointMeasure_map_filesRV]
    have hpair_eq : (fun ω : SampleSpace F S => (fileAtRV 0 ω, fileAtRV 1 ω)) =
        fun ω => (ω.1 0, ω.1 1) := rfl
    rw [hpair_eq, hmap (fun w => (w 0, w 1)), jointMeasure_map_fileAtRV, jointMeasure_map_fileAtRV,
      h01, fileMeasure, (measurePreserving_eval _ 0).map_eq, (measurePreserving_eval _ 1).map_eq]
  rw [shannonEntropyBitsRV_prod_eq_left Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable,
    shannonEntropyBitsRV_fileAtRV, condEntropyBitsRV_def,
    (condEntropyRVReal_eq_shannonEntropyRVReal_iff Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable).2 hind.symm,
    ← shannonEntropyBitsRV_def, shannonEntropyBitsRV_fileAtRV]

/-- The file-and-randomness pair $(\overline{W}, \overline{S})$ is independent of $\overline{D}$. -/
theorem indepFun_files_rand_demand {N K : ℕ} (F : Fin N → ℕ) {S : Fin K → ℕ}
    (pS : ∀ k, PMF (Fin (S k))) (pD : Fin K → PMF (Fin N)) :
    (fun ω : SampleSpace F S => (ω.1, ω.2.1)) ⟂ᵢ[jointMeasure F pS pD] demandRV := by
  have hd : (demandRV : SampleSpace F S → DemandSpace N K) = fun ω => ω.2.2 := rfl
  rw [hd, indepFun_iff_map_prod_eq_prod_map_map Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable]
  have hassoc : (jointMeasure F pS pD).map (fun ω : SampleSpace F S => ((ω.1, ω.2.1), ω.2.2)) =
      ((fileMeasure F).prod (randMeasure pS)).prod (demandMeasure N K pD) := by
    have hcomp : (fun ω : SampleSpace F S => ((ω.1, ω.2.1), ω.2.2)) =
        MeasurableEquiv.prodAssoc.symm := rfl
    rw [hcomp, jointMeasure, map_prodAssoc_symm_prod]
  have hfst : (jointMeasure F pS pD).map (fun ω : SampleSpace F S => (ω.1, ω.2.1)) =
      (fileMeasure F).prod (randMeasure pS) := by
    have h : ((jointMeasure F pS pD).map (fun ω : SampleSpace F S => ((ω.1, ω.2.1), ω.2.2))).fst =
        (jointMeasure F pS pD).map (fun ω : SampleSpace F S => (ω.1, ω.2.1)) :=
      Measure.fst_map_prodMk₀ Measurable.of_discrete.aemeasurable
        Measurable.of_discrete.aemeasurable
    rw [← h, hassoc, Measure.fst_prod]
  rw [hassoc, hfst, ← hd, jointMeasure_map_demandRV]

/-- User $k$'s demand $D_k$ is independent of the other users' demands $\overline{D}_{-k}$. -/
theorem indepFun_demandAt_otherDemands {N K : ℕ} (F : Fin N → ℕ) {S : Fin K → ℕ}
    (pS : ∀ k, PMF (Fin (S k))) (pD : Fin K → PMF (Fin N)) (k : Fin K) :
    demandAtRV (F := F) (S := S) k ⟂ᵢ[jointMeasure F pS pD] otherDemandsRV k := by
  have hpi : iIndepFun (fun j (d : DemandSpace N K) => d j) (demandMeasure N K pD) :=
    iIndepFun_pi (X := fun _ => id) fun _ => measurable_id.aemeasurable
  let S₁ : Finset (Fin K) := {k}
  let S₂ : Finset (Fin K) := Finset.univ.filter (· ≠ k)
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]; intro j hj1 hj2
    simp only [S₁, S₂, Finset.mem_singleton, Finset.mem_filter,
      Finset.mem_univ, true_and] at hj1 hj2
    exact hj2 hj1
  have hind_fin := hpi.indepFun_finset S₁ S₂ hdisj fun _ => Measurable.of_discrete
  let φ₁ : (∀ j : S₁, Fin N) → Fin N := fun f => f ⟨k, Finset.mem_singleton_self k⟩
  let φ₂ : (∀ j : S₂, Fin N) → ({j : Fin K // j ≠ k} → Fin N) :=
    fun f j => f ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩⟩
  have hind_d : (fun d : DemandSpace N K => d k) ⟂ᵢ[demandMeasure N K pD] deleteIdx k :=
    hind_fin.comp (φ := φ₁) (ψ := φ₂) Measurable.of_discrete Measurable.of_discrete
  rw [indepFun_iff_map_prod_eq_prod_map_map Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable] at hind_d ⊢
  have hmap : ∀ {α : Type} [MeasurableSpace α] (g : DemandSpace N K → α),
      (jointMeasure F pS pD).map (fun ω => g ω.2.2) = (demandMeasure N K pD).map g := fun g => by
    change (jointMeasure F pS pD).map (g ∘ demandRV) = _
    rw [← Measure.map_map Measurable.of_discrete Measurable.of_discrete,
      jointMeasure_map_demandRV]
  have h1 := hmap (fun d => (d k, deleteIdx k d))
  have h2 := hmap (fun d => d k)
  have h3 := hmap (deleteIdx k)
  change (jointMeasure F pS pD).map (fun ω => (ω.2.2 k, deleteIdx k ω.2.2)) =
    ((jointMeasure F pS pD).map (fun ω => ω.2.2 k)).prod
      ((jointMeasure F pS pD).map (fun ω => deleteIdx k ω.2.2))
  rw [h1, h2, h3]
  exact hind_d

/-- Leave-one-out demands $\overline{D}_{-k}$ are independent of
$(\overline{W}, \overline{S}, D_k)$. -/
theorem indepFun_otherDemands_rest {N K : ℕ} (F : Fin N → ℕ) {S : Fin K → ℕ}
    (pS : ∀ k, PMF (Fin (S k))) (pD : Fin K → PMF (Fin N)) (k : Fin K) :
    otherDemandsRV (F := F) (S := S) k ⟂ᵢ[jointMeasure F pS pD]
      (fun ω => (ω.1, ω.2.1, ω.2.2 k)) := by
  have hd : otherDemandsRV (F := F) (S := S) k ⟂ᵢ[jointMeasure F pS pD] demandAtRV k :=
    (indepFun_demandAt_otherDemands F pS pD k).symm
  have hws : (fun ω : SampleSpace F S => (otherDemandsRV k ω, demandAtRV k ω)) ⟂ᵢ[
      jointMeasure F pS pD] (fun ω => (ω.1, ω.2.1)) := by
    let g : DemandSpace N K → ({j : Fin K // j ≠ k} → Fin N) × Fin N :=
      fun d => (deleteIdx k d, d k)
    exact (indepFun_files_rand_demand F pS pD).symm.comp (φ := g) (ψ := id)
      Measurable.of_discrete measurable_id
  have hprod := indepFun_prod_right_of_indepFun Measurable.of_discrete Measurable.of_discrete
    Measurable.of_discrete hd hws
  let ψ : Fin N × (FileLibrary F × RandSpace S) → FileLibrary F × RandSpace S × Fin N :=
    fun t => (t.2.1, t.2.2, t.1)
  exact hprod.comp (φ := id) (ψ := ψ) measurable_id Measurable.of_discrete

/-- User $k$'s shared randomness $S_k$ is independent of
$(\overline{W}, \overline{S}_{-k}, \overline{D})$. -/
theorem indepFun_randAt_rest {N K : ℕ} (F : Fin N → ℕ) {S : Fin K → ℕ}
    (pS : ∀ k, PMF (Fin (S k))) (pD : Fin K → PMF (Fin N)) (k : Fin K) :
    randAtRV (F := F) (S := S) k ⟂ᵢ[jointMeasure F pS pD]
      (fun ω => (ω.1, deleteDepIdx k ω.2.1, ω.2.2)) := by
  have hpi : iIndepFun (fun j (s : RandSpace S) => s j) (randMeasure pS) :=
    iIndepFun_pi (X := fun _ => id) fun _ => measurable_id.aemeasurable
  let S₁ : Finset (Fin K) := {k}
  let S₂ : Finset (Fin K) := Finset.univ.filter (· ≠ k)
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]; intro j hj1 hj2
    simp only [S₁, S₂, Finset.mem_singleton, Finset.mem_filter,
      Finset.mem_univ, true_and] at hj1 hj2
    exact hj2 hj1
  have hind_fin := hpi.indepFun_finset S₁ S₂ hdisj fun _ => Measurable.of_discrete
  let φ₁ : (∀ j : S₁, Fin (S j)) → Fin (S k) := fun f => f ⟨k, Finset.mem_singleton_self k⟩
  let φ₂ : (∀ j : S₂, Fin (S j)) → (∀ j : {j : Fin K // j ≠ k}, Fin (S j.1)) :=
    fun f j => f ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩⟩
  have hind_s : (fun s : RandSpace S => s k) ⟂ᵢ[randMeasure pS] deleteDepIdx k :=
    hind_fin.comp (φ := φ₁) (ψ := φ₂) Measurable.of_discrete Measurable.of_discrete
  let P := jointMeasure F pS pD
  have hmap_s : ∀ {α : Type} [MeasurableSpace α] (g : RandSpace S → α),
      P.map (fun ω => g ω.2.1) = (randMeasure pS).map g := fun g => by
    change P.map (g ∘ randRV) = _
    rw [← Measure.map_map Measurable.of_discrete Measurable.of_discrete, jointMeasure_map_randRV]
  have hs_pair : randAtRV (F := F) (S := S) k ⟂ᵢ[P] (fun ω => deleteDepIdx k ω.2.1) := by
    rw [indepFun_iff_map_prod_eq_prod_map_map Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable] at hind_s ⊢
    have h1 := hmap_s (fun s => (s k, deleteDepIdx k s))
    have h2 := hmap_s (fun s => s k)
    have h3 := hmap_s (deleteDepIdx k)
    change P.map (fun ω => (ω.2.1 k, deleteDepIdx k ω.2.1)) =
      (P.map (fun ω => ω.2.1 k)).prod (P.map (fun ω => deleteDepIdx k ω.2.1))
    rw [h1, h2, h3]
    exact hind_s
  have hs_rest : (fun ω : SampleSpace F S => (randAtRV k ω, deleteDepIdx k ω.2.1)) ⟂ᵢ[P]
      (fun ω => (ω.1, ω.2.2)) := by
    have hwd : (fun ω : SampleSpace F S => ω.2.1) ⟂ᵢ[P] (fun ω => (ω.1, ω.2.2)) := by
      have h1 : (fun ω : SampleSpace F S => ω.1) ⟂ᵢ[P] (fun ω => ω.2) := by
        dsimp [P, jointMeasure]
        exact indepFun_prod (X := id) (Y := id) measurable_id measurable_id
      have h2 : (fun ω : SampleSpace F S => ω.2.1) ⟂ᵢ[P] (fun ω => ω.2.2) := by
        dsimp [P, jointMeasure]
        rw [indepFun_iff_map_prod_eq_prod_map_map Measurable.of_discrete.aemeasurable
          Measurable.of_discrete.aemeasurable]
        have hproj : ((fileMeasure F).prod ((randMeasure pS).prod (demandMeasure N K pD))).map
            (fun ω : SampleSpace F S => (ω.2.1, ω.2.2)) =
            (randMeasure pS).prod (demandMeasure N K pD) := by
          have hc : (fun ω : SampleSpace F S => (ω.2.1, ω.2.2)) = Prod.snd := rfl
          rw [hc, ← Measure.snd, Measure.snd_prod]
        have hmr : ((fileMeasure F).prod ((randMeasure pS).prod (demandMeasure N K pD))).map
            (fun ω : SampleSpace F S => ω.2.1) = randMeasure pS :=
          jointMeasure_map_randRV F pS pD
        have hmd : ((fileMeasure F).prod ((randMeasure pS).prod (demandMeasure N K pD))).map
            (fun ω : SampleSpace F S => ω.2.2) = demandMeasure N K pD :=
          jointMeasure_map_demandRV F pS pD
        rw [hproj, hmr, hmd]
      have h3 := indepFun_prod_right_of_indepFun Measurable.of_discrete Measurable.of_discrete
        Measurable.of_discrete h2 h1.symm
      exact h3.comp (φ := id) (ψ := Prod.swap) measurable_id measurable_swap
    exact hwd.comp (φ := fun s => (s k, deleteDepIdx k s)) (ψ := id)
      Measurable.of_discrete measurable_id
  have hfinal := indepFun_prod_right_of_indepFun Measurable.of_discrete Measurable.of_discrete
    Measurable.of_discrete hs_pair hs_rest
  let ψ : (∀ j : {j : Fin K // j ≠ k}, Fin (S j.1)) × (FileLibrary F × DemandSpace N K) →
      FileLibrary F × (∀ j : {j : Fin K // j ≠ k}, Fin (S j.1)) × DemandSpace N K :=
    fun t => (t.2.1, t.1, t.2.2)
  exact hfinal.comp (φ := id) (ψ := ψ) measurable_id Measurable.of_discrete

/-- Under the uniform demand distribution `uniformDemandPMF N K`, every demand vector has
strictly positive probability. -/
theorem demandMeasure_singleton_ne_zero_of_uniform (N K : ℕ) [NeZero N] (d : DemandSpace N K) :
    demandMeasure N K (uniformDemandPMF N K) {d} ≠ 0 := by
  have hpi : ({d} : Set (DemandSpace N K)) = Set.pi Set.univ (fun k => {d k}) := by
    ext x; simp [funext_iff]
  rw [demandMeasure, hpi, Measure.pi_pi]
  refine Finset.prod_ne_zero_iff.mpr fun k _ => ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), uniformDemandPMF,
    PMF.uniformFintype_apply]
  exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top (Fintype.card (Fin N)))

/-- Under `uniformDemandPMF N K`, the event `demandRV = d` has strictly positive probability
under `jointMeasure`. -/
theorem jointMeasure_preimage_demandRV_ne_zero {N K : ℕ} [NeZero N] (F : Fin N → ℕ)
    {S : Fin K → ℕ} (pS : ∀ k, PMF (Fin (S k))) (d : DemandSpace N K) :
    jointMeasure F pS (uniformDemandPMF N K) (demandRV ⁻¹' {d}) ≠ 0 := by
  rw [← Measure.map_apply Measurable.of_discrete (measurableSet_singleton d),
    jointMeasure_map_demandRV]
  exact demandMeasure_singleton_ne_zero_of_uniform N K d

end SampleSpaceAndMeasure

section OneShotSchemeAndRemark

/-- One-shot $(N, K, \mathbf{M}, \mathbf{F})$ heterogeneous demand-private coded caching scheme. -/
structure DemandPrivateScheme (N K : ℕ) (M : Fin K → ℕ) (F : Fin N → ℕ)
    (pD : Fin K → PMF (Fin N)) where
  /-- Cardinality $|\mathcal{S}_k|$ of user $k$'s shared-randomness alphabet. -/
  randCard : Fin K → ℕ
  /-- Each shared-randomness alphabet $\mathcal{S}_k$ is nonempty. -/
  randCard_pos : ∀ k : Fin K, 0 < randCard k
  /-- Probability distribution $p_{S_k}$ of user $k$'s shared randomness $S_k$. -/
  randPMF : ∀ k : Fin K, PMF (Fin (randCard k))
  /-- Demand-dependent broadcast length $R_{\overline{d}}$ in bits. -/
  rate : DemandSpace N K → ℕ
  /-- Cache encoding function $C_k : \mathcal{S}_k \times \prod_i [2^{F_i}] \to [2^{M_k}]$. -/
  cacheEnc : (k : Fin K) → Fin (randCard k) → FileLibrary F → Fin (2 ^ M k)
  /-- Delivery encoding function $E_{\overline{d}} : \prod_i [2^{F_i}] \times \prod_k \mathcal{S}_k
  \to [2^{R_{\overline{d}}}]$. -/
  deliveryEnc : (d : DemandSpace N K) → FileLibrary F → RandSpace randCard → Fin (2 ^ rate d)
  /-- Decoding function $G_k : [N] \times \mathcal{S}_k \times [2^{R_{\max}}] \times [2^{M_k}]
  \to [2^{F_{d_k}}]$. -/
  dec : (k : Fin K) → (d_k : Fin N) → Fin (randCard k) →
    Fin (2 ^ (Finset.univ.sup rate)) → Fin (2 ^ M k) → Fin (2 ^ F d_k)
  /-- Zero-error recovery of $W_{d_k}$ for every realization
  $(\overline{W}, \overline{S}, \overline{d})$. -/
  dec_eq : ∀ (k : Fin K) (w : FileLibrary F) (s : RandSpace randCard) (d : DemandSpace N K),
    dec k (d k) (s k)
      (Fin.castLE (Nat.pow_le_pow_right (by decide) (Finset.le_sup (Finset.mem_univ d)))
        (deliveryEnc d w s))
      (cacheEnc k (s k) w) = w (d k)
  /-- Demand privacy $I(\overline{D}_{-k}; Z_k, D_k, X_{\overline{D}}) = 0$ for every user
  $k \in [K]$. -/
  private_cond : ∀ k : Fin K,
    mutualInfoRV (otherDemandsRV k)
      (fun ω : SampleSpace F randCard =>
        ((cacheEnc k (ω.2.1 k) ω.1, ω.2.1 k), ω.2.2 k,
          Fin.castLE (Nat.pow_le_pow_right (by decide)
            (Finset.le_sup (Finset.mem_univ ω.2.2)))
            (deliveryEnc ω.2.2 ω.1 ω.2.1)))
      (jointMeasure F randPMF pD) = 0

namespace DemandPrivateScheme

variable {N K : ℕ} {M : Fin K → ℕ} {F : Fin N → ℕ} {pD : Fin K → PMF (Fin N)}

/-- Worst-case transmission rate $R_{\max} = \max_{\overline{d} \in [N]^K} R_{\overline{d}}$. -/
@[expose] def maxRate (sch : DemandPrivateScheme N K M F pD) : ℕ :=
  Finset.univ.sup sch.rate

/-- Definitional unfolding of `DemandPrivateScheme.maxRate`. -/
lemma maxRate_def (sch : DemandPrivateScheme N K M F pD) :
    sch.maxRate = Finset.univ.sup sch.rate := rfl

/-- Every demand-specific rate $R_{\overline{d}}$ is at most `sch.maxRate`. -/
lemma rate_le_maxRate (sch : DemandPrivateScheme N K M F pD) (d : DemandSpace N K) :
    sch.rate d ≤ sch.maxRate := by
  rw [maxRate_def]
  exact Finset.le_sup (f := sch.rate) (Finset.mem_univ d)

/-- Average transmission rate $R_{\mathrm{avg}} = \sum_{\overline{d}} p_{\overline{D}}(\overline{d})
R_{\overline{d}}$. -/
@[expose] def avgRate (sch : DemandPrivateScheme N K M F pD) : ℝ :=
  ∑ d : DemandSpace N K, (demandMeasure N K pD {d}).toReal * (sch.rate d : ℝ)

/-- Definitional unfolding of `DemandPrivateScheme.avgRate`. -/
lemma avgRate_def (sch : DemandPrivateScheme N K M F pD) :
    sch.avgRate = ∑ d : DemandSpace N K, (demandMeasure N K pD {d}).toReal * (sch.rate d : ℝ) :=
  rfl

/-- Average transmission rate never exceeds the worst-case transmission rate. -/
theorem avgRate_le_maxRate (sch : DemandPrivateScheme N K M F pD) :
    sch.avgRate ≤ (sch.maxRate : ℝ) := by
  rw [avgRate_def]
  calc ∑ d : DemandSpace N K, (demandMeasure N K pD {d}).toReal * (sch.rate d : ℝ)
      ≤ ∑ d : DemandSpace N K, (demandMeasure N K pD {d}).toReal * (sch.maxRate : ℝ) := by
        refine Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        exact Nat.cast_le.mpr (sch.rate_le_maxRate d)
    _ = (∑ d : DemandSpace N K, (demandMeasure N K pD {d}).toReal) * (sch.maxRate : ℝ) := by
        rw [Finset.sum_mul]
    _ = 1 * (sch.maxRate : ℝ) := by
        have hsum : ∑ d : DemandSpace N K, (demandMeasure N K pD {d}).toReal = 1 := by
          rw [← ENNReal.toReal_sum fun d _ => measure_ne_top _ _,
            sum_measure_singleton (s := Finset.univ),
            Finset.coe_univ, measure_univ, ENNReal.toReal_one]
        rw [hsum]
    _ = (sch.maxRate : ℝ) := one_mul _

/-- Cache content random variable $Z_k = (C_k(S_k, \overline{W}), S_k)$. -/
@[expose] def cacheContentRV (sch : DemandPrivateScheme N K M F pD) (k : Fin K)
    (ω : SampleSpace F sch.randCard) : Fin (2 ^ M k) × Fin (sch.randCard k) :=
  (sch.cacheEnc k (ω.2.1 k) ω.1, ω.2.1 k)

/-- Definitional unfolding of `DemandPrivateScheme.cacheContentRV`. -/
lemma cacheContentRV_def (sch : DemandPrivateScheme N K M F pD) (k : Fin K)
    (ω : SampleSpace F sch.randCard) :
    sch.cacheContentRV k ω = (sch.cacheEnc k (ω.2.1 k) ω.1, ω.2.1 k) := rfl

/-- Broadcast transmission random variable $X_{\overline{D}} = E_{\overline{D}}(\overline{W},
\overline{S})$ embedded into `Fin (2 ^ sch.maxRate)`. -/
@[expose] def txRV (sch : DemandPrivateScheme N K M F pD) (ω : SampleSpace F sch.randCard) :
    Fin (2 ^ sch.maxRate) :=
  Fin.castLE (Nat.pow_le_pow_right (by decide) (sch.rate_le_maxRate ω.2.2))
    (sch.deliveryEnc ω.2.2 ω.1 ω.2.1)

/-- Definitional unfolding of `DemandPrivateScheme.txRV`. -/
lemma txRV_def (sch : DemandPrivateScheme N K M F pD) (ω : SampleSpace F sch.randCard) :
    sch.txRV ω = Fin.castLE (Nat.pow_le_pow_right (by decide) (sch.rate_le_maxRate ω.2.2))
      (sch.deliveryEnc ω.2.2 ω.1 ω.2.1) := rfl

/-- Zero-error decodability in conditional-entropy form:
$H(W_{D_k} \mid Z_k, D_k, X_{\overline{D}}) = 0$. -/
theorem condEntropyBitsRV_reqFile_eq_zero (sch : DemandPrivateScheme N K M F pD) (k : Fin K) :
    condEntropyBitsRV (reqFileRV k)
      (fun ω => (sch.cacheContentRV k ω, demandAtRV k ω, sch.txRV ω))
      (jointMeasure F sch.randPMF pD) = 0 := by
  let g : (Fin (2 ^ M k) × Fin (sch.randCard k)) × Fin N × Fin (2 ^ sch.maxRate) →
      Fin (2 ^ maxFileSize F) := fun t =>
    Fin.castLE
      (Nat.pow_le_pow_right (by decide) (Finset.le_sup (f := F) (Finset.mem_univ t.2.1)))
      (sch.dec k t.2.1 t.1.2 t.2.2 t.1.1)
  have hcomp : (reqFileRV k : SampleSpace F sch.randCard → Fin (2 ^ maxFileSize F)) =
      g ∘ fun ω => (sch.cacheContentRV k ω, demandAtRV k ω, sch.txRV ω) := by
    funext ω
    ext
    simp only [Function.comp_apply, g, reqFileRV, cacheContentRV, demandAtRV, txRV, Fin.val_castLE]
    exact congrArg Fin.val (sch.dec_eq k ω.1 ω.2.1 ω.2.2).symm
  rw [hcomp]
  exact condEntropyBitsRV_comp_self Measurable.of_discrete Measurable.of_discrete.aemeasurable

/-- Demand privacy expressed in bits: $I(\overline{D}_{-k}; Z_k, D_k, X_{\overline{D}}) = 0$. -/
theorem mutualInfoBitsRV_private (sch : DemandPrivateScheme N K M F pD) (k : Fin K) :
    mutualInfoBitsRV (otherDemandsRV k)
      (fun ω => (sch.cacheContentRV k ω, demandAtRV k ω, sch.txRV ω))
      (jointMeasure F sch.randPMF pD) = 0 := by
  rw [mutualInfoBitsRV_def]
  exact div_eq_zero_iff.mpr (Or.inl (by
    rw [ENNReal.toReal_eq_zero_iff]
    exact Or.inl (sch.private_cond k)))

/-- For any demand-private scheme with $K \ge 2$ users, $I(\overline{D}; X_{\overline{D}}) = 0$. -/
theorem mutualInfoBitsRV_demand_tx_eq_zero (sch : DemandPrivateScheme N K M F pD)
    (hK : 2 ≤ K) :
    mutualInfoBitsRV demandRV sch.txRV (jointMeasure F sch.randPMF pD) = 0 := by
  let P := jointMeasure F sch.randPMF pD
  let k : Fin K := ⟨0, by omega⟩
  let i : Fin K := ⟨1, by omega⟩
  have hik : i ≠ k := by simp [i, k, Fin.ext_iff]
  let e : DemandSpace N K ≃ᵐ Fin N × ({j : Fin K // j ≠ k} → Fin N) :=
    { toFun := fun d => (d k, deleteIdx k d)
      invFun := fun p j => if h : j = k then p.1 else p.2 ⟨j, h⟩
      left_inv := fun d => by funext j; by_cases h : j = k <;> simp [h]
      right_inv := fun ⟨dk, dneg⟩ => by
        refine Prod.ext (by simp) ?_
        funext j; simp [deleteIdx, j.2]
      measurable_toFun := Measurable.of_discrete
      measurable_invFun := Measurable.of_discrete }
  have hi_ind : otherDemandsRV i ⟂ᵢ[P]
      (fun ω => (sch.cacheContentRV i ω, demandAtRV i ω, sch.txRV ω)) :=
    (mutualInfoBitsRV_eq_zero_iff_indepFun Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable).1 (sch.mutualInfoBitsRV_private i)
  have hdk_ind : demandAtRV k ⟂ᵢ[P] sch.txRV := by
    have hc1 : (demandAtRV (F := F) (S := sch.randCard) k) =
        (fun f : {j : Fin K // j ≠ i} → Fin N => f ⟨k, hik.symm⟩) ∘ otherDemandsRV i := rfl
    have hc2 : sch.txRV =
        (fun t : (Fin (2 ^ M i) × Fin (sch.randCard i)) × Fin N × Fin (2 ^ sch.maxRate) =>
          t.2.2) ∘ fun ω => (sch.cacheContentRV i ω, demandAtRV i ω, sch.txRV ω) := rfl
    rw [hc1, hc2]
    exact hi_ind.comp Measurable.of_discrete Measurable.of_discrete
  have hterm1 : mutualInfoBitsRV (demandAtRV k) sch.txRV P = 0 :=
    (mutualInfoBitsRV_eq_zero_iff_indepFun Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable).2 hdk_ind
  have hterm2 : condMutualInfoBitsRV (otherDemandsRV k) sch.txRV (demandAtRV k) P = 0 := by
    refine le_antisymm ?_ (condMutualInfoBitsRV_nonneg Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable)
    calc condMutualInfoBitsRV (otherDemandsRV k) sch.txRV (demandAtRV k) P
        ≤ mutualInfoBitsRV (otherDemandsRV k)
            (fun ω => (sch.cacheContentRV k ω, demandAtRV k ω, sch.txRV ω)) P :=
          condMutualInfoBitsRV_le_mutualInfoBitsRV_prod Measurable.of_discrete.aemeasurable
            Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
            Measurable.of_discrete.aemeasurable
      _ = 0 := sch.mutualInfoBitsRV_private k
  have hpair_mi :
      mutualInfoBitsRV (fun ω => (demandAtRV k ω, otherDemandsRV k ω)) sch.txRV P = 0 := by
    rw [mutualInfoBitsRV_prod_left Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable,
      hterm1, hterm2, add_zero]
  have hpair_ind : (fun ω => (demandAtRV k ω, otherDemandsRV k ω)) ⟂ᵢ[P] sch.txRV :=
    (mutualInfoBitsRV_eq_zero_iff_indepFun Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable).1 hpair_mi
  have hcomp : (demandRV : SampleSpace F sch.randCard → DemandSpace N K) =
      e.symm ∘ fun ω => (demandAtRV k ω, otherDemandsRV k ω) := by
    funext ω; exact (e.left_inv (demandRV ω)).symm
  have hind : demandRV ⟂ᵢ[P] sch.txRV := by
    rw [hcomp]
    exact hpair_ind.comp (φ := e.symm) (ψ := id) Measurable.of_discrete measurable_id
  exact (mutualInfoBitsRV_eq_zero_iff_indepFun Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable).2 hind

/-- The broadcast message $X_{\overline{D}}$ is statistically independent of the entire demand
vector $\overline{D}$ when $K \ge 2$. -/
theorem indepFun_demand_tx (sch : DemandPrivateScheme N K M F pD) (hK : 2 ≤ K) :
    demandRV ⟂ᵢ[jointMeasure F sch.randPMF pD] sch.txRV :=
  (mutualInfoBitsRV_eq_zero_iff_indepFun Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable).1 (sch.mutualInfoBitsRV_demand_tx_eq_zero hK)

/-- For any two demand vectors $\overline{d}_1, \overline{d}_2 \in [N]^K$ of positive probability
and $K \ge 2$, $H(X_{\overline{D}} \mid \overline{D} = \overline{d}_1) =
H(X_{\overline{D}} \mid \overline{D} = \overline{d}_2)$. -/
theorem cond_tx_entropy_eq (sch : DemandPrivateScheme N K M F pD) (hK : 2 ≤ K)
    {d₁ d₂ : DemandSpace N K}
    (hd₁ : demandMeasure N K pD {d₁} ≠ 0) (hd₂ : demandMeasure N K pD {d₂} ≠ 0) :
    shannonEntropyBitsRV sch.txRV
        ((jointMeasure F sch.randPMF pD)[|demandRV ← d₁]) =
      shannonEntropyBitsRV sch.txRV
        ((jointMeasure F sch.randPMF pD)[|demandRV ← d₂]) := by
  have hp1 : jointMeasure F sch.randPMF pD (demandRV ⁻¹' {d₁}) ≠ 0 := by
    rwa [← Measure.map_apply Measurable.of_discrete (measurableSet_singleton d₁),
      jointMeasure_map_demandRV]
  have hp2 : jointMeasure F sch.randPMF pD (demandRV ⁻¹' {d₂}) ≠ 0 := by
    rwa [← Measure.map_apply Measurable.of_discrete (measurableSet_singleton d₂),
      jointMeasure_map_demandRV]
  have hm1 := cond_map_eq_of_indepFun Measurable.of_discrete Measurable.of_discrete
    (sch.indepFun_demand_tx hK) hp1
  have hm2 := cond_map_eq_of_indepFun Measurable.of_discrete Measurable.of_discrete
    (sch.indepFun_demand_tx hK) hp2
  simp only [shannonEntropyBitsRV_def, shannonEntropyRVReal_def, hm1, hm2]

end DemandPrivateScheme

end OneShotSchemeAndRemark

section NormalizedAchievabilityAndCounterexample

/-- Normalized blocklength-$n$ achievable memory–rate region: $(N, K, \mathbf{M}, \mathbf{F}, R)$
is achievable with demand privacy if there exists a sequence of blocklengths $n_m \to \infty$ and
one-shot schemes on file sizes $\mathbf{F}^{(m)} \ge n_m \mathbf{F}$ with
$\mathbf{F}^{(m)} / n_m \to \mathbf{F}$, normalized cache sizes
$\limsup_{m \to \infty} M_k^{(m)} / n_m \le M_k$, normalized worst-case rate
$\limsup_{m \to \infty} R_{\max}^{(m)} / n_m \le R$, and vanishing shared-randomness rate
$\frac{1}{n_m} \log_2 |\mathcal{S}_k^{(m)}| \to 0$. -/
@[expose] def IsAchievablePrivateTuple (N K : ℕ) [NeZero N] (M : Fin K → ℝ) (F : Fin N → ℝ)
    (R : ℝ) : Prop :=
  ∃ (n : ℕ → ℕ) (F_seq : ℕ → Fin N → ℕ) (M_seq : ℕ → Fin K → ℕ)
    (sch : ∀ m : ℕ, DemandPrivateScheme N K (M_seq m) (F_seq m) (uniformDemandPMF N K)),
    (∀ m : ℕ, 0 < n m) ∧
    Filter.Tendsto (fun m => (n m : ℝ)) Filter.atTop Filter.atTop ∧
    (∀ i : Fin N, ∀ m : ℕ, (n m : ℝ) * F i ≤ (F_seq m i : ℝ)) ∧
    (∀ i : Fin N, Filter.Tendsto (fun m => (F_seq m i : ℝ) / (n m : ℝ)) Filter.atTop (nhds (F i))) ∧
    (∀ k : Fin K, ∀ ε > (0 : ℝ), ∀ᶠ m in Filter.atTop,
      (M_seq m k : ℝ) / (n m : ℝ) ≤ M k + ε) ∧
    (∀ ε > (0 : ℝ), ∀ᶠ m in Filter.atTop,
      ((sch m).maxRate : ℝ) / (n m : ℝ) ≤ R + ε) ∧
    (∀ k : Fin K, Filter.Tendsto
      (fun m => Real.log ((sch m).randCard k : ℝ) / (n m : ℝ)) Filter.atTop (nhds 0))

/-- Definitional unfolding of `IsAchievablePrivateTuple`. -/
lemma isAchievablePrivateTuple_def (N K : ℕ) [NeZero N] (M : Fin K → ℝ) (F : Fin N → ℝ) (R : ℝ) :
    IsAchievablePrivateTuple N K M F R =
      ∃ (n : ℕ → ℕ) (F_seq : ℕ → Fin N → ℕ) (M_seq : ℕ → Fin K → ℕ)
        (sch : ∀ m : ℕ, DemandPrivateScheme N K (M_seq m) (F_seq m) (uniformDemandPMF N K)),
        (∀ m : ℕ, 0 < n m) ∧
        Filter.Tendsto (fun m => (n m : ℝ)) Filter.atTop Filter.atTop ∧
        (∀ i : Fin N, ∀ m : ℕ, (n m : ℝ) * F i ≤ (F_seq m i : ℝ)) ∧
        (∀ i : Fin N, Filter.Tendsto (fun m => (F_seq m i : ℝ) / (n m : ℝ))
          Filter.atTop (nhds (F i))) ∧
        (∀ k : Fin K, ∀ ε > (0 : ℝ), ∀ᶠ m in Filter.atTop,
          (M_seq m k : ℝ) / (n m : ℝ) ≤ M k + ε) ∧
        (∀ ε > (0 : ℝ), ∀ᶠ m in Filter.atTop,
          ((sch m).maxRate : ℝ) / (n m : ℝ) ≤ R + ε) ∧
        (∀ k : Fin K, Filter.Tendsto
          (fun m => Real.log ((sch m).randCard k : ℝ) / (n m : ℝ)) Filter.atTop (nhds 0)) := rfl

/-- Monotonicity of `IsAchievablePrivateTuple` in the transmission rate $R$. -/
theorem IsAchievablePrivateTuple.mono_rate {N K : ℕ} [NeZero N] {M : Fin K → ℝ}
    {F : Fin N → ℝ} {R R' : ℝ} (hRR' : R ≤ R')
    (h : IsAchievablePrivateTuple N K M F R) :
    IsAchievablePrivateTuple N K M F R' := by
  obtain ⟨n, F_seq, M_seq, sch, hn, hntend, hFle, hFtend, hM, hR, hS⟩ := h
  exact ⟨n, F_seq, M_seq, sch, hn, hntend, hFle, hFtend, hM,
    fun ε hε => (hR ε hε).mono fun m hm => by linarith, hS⟩

/-- Monotonicity of `IsAchievablePrivateTuple` in the cache capacities $M_k$. -/
theorem IsAchievablePrivateTuple.mono_cache {N K : ℕ} [NeZero N] {M M' : Fin K → ℝ}
    {F : Fin N → ℝ} {R : ℝ} (hMM' : ∀ k, M k ≤ M' k)
    (h : IsAchievablePrivateTuple N K M F R) :
    IsAchievablePrivateTuple N K M' F R := by
  obtain ⟨n, F_seq, M_seq, sch, hn, hntend, hFle, hFtend, hM, hR, hS⟩ := h
  exact ⟨n, F_seq, M_seq, sch, hn, hntend, hFle, hFtend,
    fun k ε hε => (hM k ε hε).mono fun m hm => by linarith [hMM' k], hR, hS⟩

/-- Literal one-shot counterexample to `(DP1)` under unconstrained shared randomness: when
$Z_k = (C_k(S_k, \overline{W}), S_k)$ places no budget constraint on $|\mathcal{S}_k|$, for
$(N, K) = (2, 2)$, $F = (1, 1)$, and $M = (0, 2)$, giving User 0 a 1-bit secret key
$S_0 \in \{0, 1\}$, caching both files at User 1, and broadcasting $W_{D_0} + S_0 \bmod 2$ yields a
valid one-shot demand-private scheme with $R_{\max} = 1 < 2 = F_0 + F_1 - 2 M_0$. -/
theorem exists_oneShot_violating_dp1 (pD : Fin 2 → PMF (Fin 2)) :
    ∃ sch : DemandPrivateScheme 2 2 ![0, 2] ![1, 1] pD,
      sch.maxRate = 1 ∧ (sch.maxRate : ℝ) < (1 : ℝ) + 1 - 2 * 0 := by
  let randCard : Fin 2 → ℕ := ![2, 1]
  let randPMF : ∀ k : Fin 2, PMF (Fin (randCard k)) := fun
    | 0 => PMF.uniformFintype (Fin 2)
    | 1 => PMF.uniformFintype (Fin 1)
  let cacheEnc : (k : Fin 2) → Fin (randCard k) → FileLibrary (![1, 1] : Fin 2 → ℕ) →
      Fin (2 ^ (![0, 2] : Fin 2 → ℕ) k) := fun
    | 0, _, _ => 0
    | 1, _, w => ⟨2 * (w 0).1 + (w 1).1, by
        have h0 := (w 0).2; have h1 := (w 1).2; simp at h0 h1 ⊢; omega⟩
  let deliveryEnc : DemandSpace 2 2 → FileLibrary (![1, 1] : Fin 2 → ℕ) →
      RandSpace randCard → Fin (2 ^ (1 : ℕ)) := fun d w s =>
    ⟨((w (d 0)).1 + (s 0).1) % 2, Nat.mod_lt _ (by decide)⟩
  let dec : (k : Fin 2) → (d_k : Fin 2) → Fin (randCard k) →
      Fin (2 ^ (Finset.univ.sup (fun _ : DemandSpace 2 2 => (1 : ℕ)))) →
      Fin (2 ^ (![0, 2] : Fin 2 → ℕ) k) → Fin (2 ^ (![1, 1] : Fin 2 → ℕ) d_k) := fun
    | 0, d_k, s_k, x, _ =>
        ⟨(x.1 + s_k.1) % 2, by fin_cases d_k <;> exact Nat.mod_lt _ (by decide)⟩
    | 1, 0, _, _, c_k => ⟨c_k.1 / 2, by have hc := c_k.2; simp at hc ⊢; omega⟩
    | 1, 1, _, _, c_k => ⟨c_k.1 % 2, by
        have hpow : (![1, 1] : Fin 2 → ℕ) 1 = 1 := rfl; rw [hpow, pow_one]
        exact Nat.mod_lt _ (by decide)⟩
  have hsup : Finset.univ.sup (fun _ : DemandSpace 2 2 => (1 : ℕ)) = 1 := le_antisymm
    (Finset.sup_le fun _ _ => le_rfl)
    (Finset.le_sup (f := fun _ : DemandSpace 2 2 => (1 : ℕ)) (Finset.mem_univ (fun _ => 0)))
  refine ⟨
    { randCard := randCard, randCard_pos := fun k => by fin_cases k <;> decide
      randPMF := randPMF, rate := fun _ => 1, cacheEnc := cacheEnc
      deliveryEnc := deliveryEnc, dec := dec
      dec_eq := fun k w s d => by
        rcases k with ⟨_ | _ | k, hk⟩
        · rw [show (⟨0, hk⟩ : Fin 2) = 0 from rfl]; ext
          have hw := (w (d 0)).2; have hs := (s 0).2
          have hpow : (![1, 1] : Fin 2 → ℕ) (d 0) = 1 := by
            rcases hd0 : d 0 with ⟨_ | _ | m, hm⟩ <;> [simp; simp; omega]
          simp only [dec, deliveryEnc, Fin.val_castLE, hpow, pow_one] at hw hs ⊢; omega
        · rw [show (⟨0 + 1, hk⟩ : Fin 2) = 1 from rfl]
          have h0 : (w 0).1 < 2 := (w 0).2; have h1 : (w 1).1 < 2 := (w 1).2
          rcases hd1 : d 1 with ⟨_ | _ | m, hm⟩
          · rw [show (⟨0, hm⟩ : Fin 2) = 0 from rfl]; ext
            simp only [dec, cacheEnc] at h0 h1 ⊢; omega
          · rw [show (⟨0 + 1, hm⟩ : Fin 2) = 1 from rfl]; ext
            simp only [dec, cacheEnc] at h0 h1 ⊢; omega
          · omega
        · omega
      private_cond := fun k => by
        rw [mutualInfoRV_eq_zero_iff_indepFun Measurable.of_discrete.aemeasurable
          Measurable.of_discrete.aemeasurable]
        let P := jointMeasure (![1, 1] : Fin 2 → ℕ) randPMF pD
        rcases k with ⟨_ | _ | k, hk⟩
        · rw [show (⟨0, hk⟩ : Fin 2) = 0 from rfl]
          let ψ : FileLibrary (![1, 1] : Fin 2 → ℕ) × RandSpace randCard × Fin 2 →
              (Fin (2 ^ (![0, 2] : Fin 2 → ℕ) 0) × Fin (randCard 0)) × Fin 2 ×
                Fin (2 ^ (Finset.univ.sup (fun _ : DemandSpace 2 2 => (1 : ℕ)))) :=
            fun t => ((cacheEnc 0 (t.2.1 0) t.1, t.2.1 0), t.2.2,
              Fin.castLE (Nat.pow_le_pow_right (by decide)
                (Finset.le_sup (f := fun _ : DemandSpace 2 2 => (1 : ℕ))
                  (Finset.mem_univ (fun _ => 0))))
                ⟨((t.1 t.2.2).1 + (t.2.1 0).1) % 2, Nat.mod_lt _ (by decide)⟩)
          rw [show (fun ω : SampleSpace (![1, 1] : Fin 2 → ℕ) randCard =>
              ((cacheEnc 0 (ω.2.1 0) ω.1, ω.2.1 0), ω.2.2 0,
                Fin.castLE (Nat.pow_le_pow_right (by decide)
                  (Finset.le_sup (Finset.mem_univ ω.2.2)))
                  (deliveryEnc ω.2.2 ω.1 ω.2.1))) = ψ ∘ fun ω => (ω.1, ω.2.1, ω.2.2 0) from
              funext fun ω => by ext <;> rfl]
          exact (indepFun_otherDemands_rest (![1, 1] : Fin 2 → ℕ) randPMF pD 0).comp
            measurable_id Measurable.of_discrete
        · rw [show (⟨0 + 1, hk⟩ : Fin 2) = 1 from rfl]
          have hs0 : randAtRV (F := (![1, 1] : Fin 2 → ℕ)) (S := randCard) 0 ⟂ᵢ[P]
              (fun ω => (ω.1, deleteDepIdx 0 ω.2.1, ω.2.2)) :=
            indepFun_randAt_rest (![1, 1] : Fin 2 → ℕ) randPMF pD 0
          have hd0 : otherDemandsRV (F := (![1, 1] : Fin 2 → ℕ)) (S := randCard) 1 ⟂ᵢ[P]
              (fun ω => (ω.1, deleteDepIdx 0 ω.2.1, ω.2.2 1)) :=
            (indepFun_otherDemands_rest (![1, 1] : Fin 2 → ℕ) randPMF pD 1).comp
              (φ := id)
              (ψ := fun t : FileLibrary (![1, 1] : Fin 2 → ℕ) × RandSpace randCard × Fin 2 =>
                (t.1, deleteDepIdx 0 t.2.1, t.2.2))
              measurable_id Measurable.of_discrete
          have hpair_s0 : (fun ω : SampleSpace (![1, 1] : Fin 2 → ℕ) randCard =>
              (otherDemandsRV 1 ω, (ω.1, deleteDepIdx 0 ω.2.1, ω.2.2 1))) ⟂ᵢ[P]
              (fun ω => show Fin 2 from ω.2.1 0) :=
            hs0.symm.comp
              (φ := fun t => (deleteIdx 1 t.2.2, (t.1, t.2.1, t.2.2 1)))
              Measurable.of_discrete measurable_id
          have hsunif : P.map (fun ω : SampleSpace (![1, 1] : Fin 2 → ℕ) randCard =>
              show Fin 2 from ω.2.1 0) = (PMF.uniformFintype (Fin 2)).toMeasure :=
            jointMeasure_map_randAtRV (![1, 1] : Fin 2 → ℕ) randPMF pD 0
          let f : ({j : Fin 2 // j ≠ 1} → Fin 2) ×
              (FileLibrary (![1, 1] : Fin 2 → ℕ) ×
                (∀ j : {j : Fin 2 // j ≠ 0}, Fin (randCard j.1)) × Fin 2) → Fin 2 :=
            fun t => ⟨(t.2.1 (t.1 ⟨0, by decide⟩)).1, by
              have h := (t.2.1 (t.1 ⟨0, by decide⟩)).2
              rcases h0 : t.1 ⟨0, by decide⟩ with ⟨_ | _ | m, hm⟩
              · rw [h0, show (⟨0, hm⟩ : Fin 2) = 0 from rfl] at h; exact h
              · rw [h0, show (⟨1, hm⟩ : Fin 2) = 1 from rfl] at h; exact h
              · omega⟩
          let ψ : (FileLibrary (![1, 1] : Fin 2 → ℕ) ×
              (∀ j : {j : Fin 2 // j ≠ 0}, Fin (randCard j.1)) × Fin 2) × Fin 2 →
              (Fin (2 ^ (![0, 2] : Fin 2 → ℕ) 1) × Fin (randCard 1)) × Fin 2 ×
                Fin (2 ^ (Finset.univ.sup (fun _ : DemandSpace 2 2 => (1 : ℕ)))) :=
            fun t => ((cacheEnc 1 (t.1.2.1 ⟨1, by decide⟩) t.1.1, t.1.2.1 ⟨1, by decide⟩),
              t.1.2.2, Fin.castLE (Nat.pow_le_pow_right (by decide)
                (Finset.le_sup (f := fun _ : DemandSpace 2 2 => (1 : ℕ))
                  (Finset.mem_univ (fun _ => 0)))) t.2)
          rw [show (fun ω : SampleSpace (![1, 1] : Fin 2 → ℕ) randCard =>
              ((cacheEnc 1 (ω.2.1 1) ω.1, ω.2.1 1), ω.2.2 1,
                Fin.castLE (Nat.pow_le_pow_right (by decide)
                  (Finset.le_sup (Finset.mem_univ ω.2.2)))
                  (deliveryEnc ω.2.2 ω.1 ω.2.1))) =
              ψ ∘ fun ω => ((ω.1, deleteDepIdx 0 ω.2.1, ω.2.2 1),
                f (otherDemandsRV 1 ω, (ω.1, deleteDepIdx 0 ω.2.1, ω.2.2 1)) +
                  (show Fin 2 from ω.2.1 0)) from funext fun ω => by
              dsimp [ψ, f, deliveryEnc, otherDemandsRV, deleteDepIdx, deleteIdx, Fin.add_def]
              ext <;> rfl]
          exact (indepFun_fst_prod_add_of_uniform (G := Fin 2)
            Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete
            hd0 hpair_s0 hsunif f).comp measurable_id Measurable.of_discrete
        · omega },
    hsup, by norm_num [DemandPrivateScheme.maxRate, hsup]⟩

/-- Sharpness of $2 \le K$ in `model.tex` Remark 1: for $K = 1$ user, `private_cond` holds
vacuously, and a valid 1-user scheme under uniform demands satisfies
$H(X_{\overline{D}} \mid \overline{D} = (0)) \ne H(X_{\overline{D}} \mid \overline{D} = (1))$
and $I(\overline{D}; X_{\overline{D}}) \ne 0$. -/
theorem exists_oneUser_violating_remark1 :
    ∃ sch : DemandPrivateScheme 2 1 ![0] ![1, 0] (uniformDemandPMF 2 1),
      let P := jointMeasure ![1, 0] sch.randPMF (uniformDemandPMF 2 1)
      let d₀ : DemandSpace 2 1 := fun _ => 0
      let d₁ : DemandSpace 2 1 := fun _ => 1
      shannonEntropyBitsRV sch.txRV (P[|demandRV ← d₀]) ≠
        shannonEntropyBitsRV sch.txRV (P[|demandRV ← d₁]) ∧
      mutualInfoBitsRV demandRV sch.txRV P ≠ 0 := by
  let rate : DemandSpace 2 1 → ℕ := fun d => if d 0 = 0 then 1 else 0
  have hsup : Finset.univ.sup rate = 1 := le_antisymm
    (Finset.sup_le fun d _ => by dsimp [rate]; split_ifs <;> decide)
    (Finset.le_sup (f := rate) (Finset.mem_univ (fun _ => 0)))
  let sch : DemandPrivateScheme 2 1 ![0] ![1, 0] (uniformDemandPMF 2 1) :=
    { randCard := fun _ => 1, randCard_pos := fun _ => Nat.one_pos
      randPMF := fun _ => PMF.uniformFintype (Fin 1), rate := rate
      cacheEnc := fun _ _ _ => 0
      deliveryEnc := fun d w _ => if h : d 0 = 0 then (w 0).cast (by simp [rate, h]) else 0
      dec := fun _ d_k _ x _ =>
        if h : d_k = 0 then (x.cast (congrArg (2 ^ ·) hsup)).cast (by simp [h]) else 0
      dec_eq := fun k w s d => by
        rcases k with ⟨_ | k, hk⟩
        · ext; change (if h : d 0 = 0 then _ else (0 : Fin _)).1 = (w (d 0)).1
          by_cases h0 : d 0 = 0
          · simp only [h0, ↓reduceDIte, Fin.val_cast, Fin.val_castLE]
            exact (by rintro a _ rfl; rfl : ∀ a b : Fin 2, a = b → (w a).1 = (w b).1)
              0 (d 0) h0.symm
          · have h1 : (![1, 0] : Fin 2 → ℕ) (d 0) = 0 := by
              rcases hd : d 0 with ⟨_ | _ | m, hm⟩
              · exact absurd (Fin.ext (by simp [hd])) h0
              · rfl
              · omega
            have hw := Nat.lt_of_lt_of_eq (w (d 0)).2 (by rw [h1, pow_zero])
            simp only [h0, ↓reduceDIte, Fin.val_zero]; omega
        · omega
      private_cond := fun k => by
        rw [mutualInfoRV_eq_zero_iff_indepFun Measurable.of_discrete.aemeasurable
          Measurable.of_discrete.aemeasurable]
        have hc : otherDemandsRV (F := ![1, 0]) (S := fun _ => 1) k = fun _ =>
            fun j : {j : Fin 1 // j ≠ k} => absurd (Subsingleton.elim j.1 k) j.2 :=
          funext fun _ => funext fun j => absurd (Subsingleton.elim j.1 k) j.2
        rw [hc]; exact indepFun_const_left _ _ }
  let P := jointMeasure ![1, 0] sch.randPMF (uniformDemandPMF 2 1)
  let d₀ : DemandSpace 2 1 := fun _ => 0; let d₁ : DemandSpace 2 1 := fun _ => 1
  let μ₀ := P[|demandRV ← d₀]; let μ₁ := P[|demandRV ← d₁]
  have hp₀ : P (demandRV ⁻¹' {d₀}) ≠ 0 := jointMeasure_preimage_demandRV_ne_zero _ _ d₀
  have hp₁ : P (demandRV ⁻¹' {d₁}) ≠ 0 := jointMeasure_preimage_demandRV_ne_zero _ _ d₁
  have : IsProbabilityMeasure μ₀ := cond_isProbabilityMeasure hp₀
  have : IsProbabilityMeasure μ₁ := cond_isProbabilityMeasure hp₁
  have hnull : ∀ d, (P[|demandRV ← d]) {ω | demandRV ω ≠ d} = 0 := fun d => by
    rw [cond_apply (Measurable.of_discrete (measurableSet_singleton d)),
      show demandRV ⁻¹' {d} ∩ {ω | demandRV ω ≠ d} = ∅ by ext; simp, measure_empty, mul_zero]
  have h1m : (![1, 0] : Fin 2 → ℕ) 0 = sch.maxRate := hsup.symm
  let e : Fin (2 ^ (![1, 0] : Fin 2 → ℕ) 0) ≃ᵐ Fin (2 ^ sch.maxRate) :=
    { toFun := Fin.cast (congrArg (2 ^ ·) h1m), invFun := Fin.cast (congrArg (2 ^ ·) h1m.symm)
      left_inv := fun _ => Fin.ext rfl, right_inv := fun _ => Fin.ext rfl
      measurable_toFun := Measurable.of_discrete, measurable_invFun := Measurable.of_discrete }
  have hae₀ : sch.txRV =ᵐ[μ₀] e ∘ fileAtRV 0 := by
    filter_upwards [ae_iff.mpr (by simpa using hnull d₀)] with ω hω
    have h0 : ω.2.2 0 = 0 := by rw [show ω.2.2 = d₀ from hω]
    ext; simp only [DemandPrivateScheme.txRV_def, Fin.val_castLE]; dsimp only [sch, e]
    simp only [h0, ↓reduceDIte, Fin.val_cast]; rfl
  have hH₀ : shannonEntropyBitsRV sch.txRV μ₀ = 1 := by
    have hind : demandRV ⟂ᵢ[P] fileAtRV (F := ![1, 0]) (S := sch.randCard) 0 :=
      (indepFun_files_rand_demand ![1, 0] sch.randPMF (uniformDemandPMF 2 1)).symm.comp
        (φ := id) (ψ := fun t : FileLibrary ![1, 0] × RandSpace sch.randCard => t.1 0)
        measurable_id Measurable.of_discrete
    have hmap : μ₀.map (fileAtRV 0) =
        (PMF.uniformFintype (Fin (2 ^ (![1, 0] : Fin 2 → ℕ) 0))).toMeasure := by
      rw [cond_map_eq_of_indepFun Measurable.of_discrete Measurable.of_discrete hind hp₀]
      exact jointMeasure_map_fileAtRV ![1, 0] sch.randPMF (uniformDemandPMF 2 1) 0
    rw [shannonEntropyBitsRV_def, shannonEntropyRVReal_def, Measure.map_congr hae₀,
      ← shannonEntropyRVReal_def, ← shannonEntropyBitsRV_def,
      shannonEntropyBitsRV_comp_equiv e Measurable.of_discrete.aemeasurable]
    exact (shannonEntropyBitsRV_uniform_fin_two_pow hmap).trans (by norm_num)
  have hae₁ : sch.txRV =ᵐ[μ₁] fun _ => (0 : Fin (2 ^ sch.maxRate)) := by
    filter_upwards [ae_iff.mpr (by simpa using hnull d₁)] with ω hω
    have h1 : ω.2.2 0 ≠ 0 := by rw [show ω.2.2 = d₁ from hω]; decide
    ext
    change (Fin.castLE _ (if h : ω.2.2 0 = 0 then (ω.1 0).cast _ else 0)).1 = (0 : Fin _).1
    simp only [Fin.val_castLE, h1, ↓reduceDIte, Fin.val_zero]
  have hH₁ : shannonEntropyBitsRV sch.txRV μ₁ = 0 := by
    have hcongr : μ₁.map sch.txRV = μ₁.map
        ((fun _ : Fin 1 => (0 : Fin (2 ^ sch.maxRate))) ∘ fun _ => (0 : Fin 1)) :=
      Measure.map_congr hae₁
    have hle := (div_le_div_of_nonneg_right (shannonEntropyRVReal_comp_le (P := μ₁)
      (U := fun _ => (0 : Fin 1)) (f := fun _ : Fin 1 => (0 : Fin (2 ^ sch.maxRate)))
      Measurable.of_discrete.aemeasurable Measurable.of_discrete)
      (Real.log_pos one_lt_two).le).trans (shannonEntropyBitsRV_le_log_card
      (fun _ : SampleSpace ![1, 0] sch.randCard => (0 : Fin 1)) μ₁)
    rw [shannonEntropyBitsRV_def, shannonEntropyRVReal_def, hcongr]
    simp only [Fintype.card_fin, Nat.cast_one, Real.log_one, zero_div] at hle
    exact le_antisymm hle (shannonEntropyBitsRV_nonneg _ μ₁)
  refine ⟨sch, by rw [hH₀, hH₁]; norm_num, fun hmi => ?_⟩
  have hind := (mutualInfoBitsRV_eq_zero_iff_indepFun Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable).1 hmi
  have hm₀ := cond_map_eq_of_indepFun Measurable.of_discrete Measurable.of_discrete hind hp₀
  have hm₁ := cond_map_eq_of_indepFun Measurable.of_discrete Measurable.of_discrete hind hp₁
  have heq : μ₀.map sch.txRV = μ₁.map sch.txRV := hm₀.trans hm₁.symm
  have : shannonEntropyBitsRV sch.txRV μ₀ = shannonEntropyBitsRV sch.txRV μ₁ := by
    rw [shannonEntropyBitsRV_def, shannonEntropyRVReal_def, heq]; rfl
  linarith

end NormalizedAchievabilityAndCounterexample

end Papers.arxiv_2610_13914
end
