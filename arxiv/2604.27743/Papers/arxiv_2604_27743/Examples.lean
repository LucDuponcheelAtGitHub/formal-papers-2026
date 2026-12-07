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

/-!
# Concrete Simplex and Information-Plane Examples (`arXiv:2604.27743`)

Formalization of the three concrete worked examples of Yuval Domb, *Why Self-Supervised Encoders
Want to Be Normal* (`arXiv:2604.27743v2`), under standard Lean axioms:

1. **Example 1**:
   Uniform $X \in \mathrm{Fin}\,6$ and $Y \in \mathrm{Fin}\,3$ with three predictive clusters
   $(4/5, 1/10, 1/10)$, $(1/10, 4/5, 1/10)$, and $(1/10, 1/10, 4/5)$ on $\{0,1\}$, $\{2,3\}$,
   $\{4,5\}$ respectively, centroid marginal $p(Y) = (1/3, 1/3, 1/3)$, exact entropies and mutual
   information, zero distortion at the 3-cluster minimal sufficient statistic `ternaryMSSEncoder`,
   strict rate compression $\log 3 < \log 6$, and intra-cluster nuance invariance.
2. **Example 2**:
   Uniform $X \in \mathrm{Fin}\,4$ and $Y \in \mathrm{Fin}\,2$ with $(1/10, 9/10)$ on $\{0,1\}$ and
   $(9/10, 1/10)$ on $\{2,3\}$, showing $H(W^*) = \log 2$, $H(Y|X) = H_b(0.9)$, positive gap
   $H(W^*|Y) = H(W^*) - I(X;Y) > 0$, non-deterministic posterior $p(W^* = 0 \mid Y = 1) = 9/10$,
   strictly sub-diagonal endpoint $I(X;Y) < H(W^*) < H(X)$, and time-sharing slope in $(0,1)$.
3. **Example 3 (`Deterministic binary task`) and Gibbs fixed-point witness**:
   Uniform $X \in \mathrm{Fin}\,4$ with deterministic label $Y = 1$ on $\{0,1\}$ and $Y = 0$ on
   $\{2,3\}$, achieving diagonal attainment $I(W^*; Y) = H(W^*) = H(Y) = I(X;Y) = \log 2$ and
   $H(W^*|Y) = I(X;W^*|Y) = 0$, together with a complete non-vacuity witness showing that
   `detBinaryMSSEncoder` is a fixed point of `JointDist.gibbsEncoder` for every $\beta \neq 0$
   (hence all $\beta > 0$), contrasting with uniform collapse $1/2$ at $\beta = 0$.

## Source correspondence

* `\label{ex:ternary_example}`, `\label{eq:ternary_ex}` -> `ternaryCondY`, `ternaryJoint`,
  `ternaryMSSMap`, `ternaryMSSEncoder`, `ternaryJoint_margY`, `ternaryJoint_mutualInfoXY`,
  `ternaryJoint_expectedDistortion_mss`, `ternaryJoint_rate_mss_lt_entropyX`
* `\label{ex:binary_example}`, `\label{eq:binary_ex}` -> `binaryCondY`, `binaryJoint`,
  `binaryMSSMap`, `binaryMSSEncoder`, `binaryJoint_classCondW_mss`,
  `binaryJoint_condEntropyWY_mss_pos`, `binaryJoint_mutualInfoXY_lt_rate_mss`
* Deterministic binary task & `\label{eq:opt_encoder2}` witness -> `detBinaryCondY`,
  `detBinaryJoint`, `detBinaryMSSMap`, `detBinaryMSSEncoder`, `detBinaryJoint_predInfo_mss`,
  `detBinaryJoint_gibbsCond_mss_of_ne_zero`, `detBinaryJoint_gibbsEncoder_mss_of_ne_zero`,
  `detBinaryJoint_gibbsCond_mss_zero`

## Formalization Notes

None in Examples 1, 2, or 3.
-/

public section

namespace Papers.arxiv_2604_27743

open scoped BigOperators ENNReal
open ProbabilityTheory InformationTheory

/-! ### 1. Example 1: Ternary Classification on the Simplex -/

/-- Conditional distribution $p(Y|X=x)$ for Example 1:
$(0.8, 0.1, 0.1)$ on $\{0,1\}$, $(0.1, 0.8, 0.1)$ on $\{2,3\}$, and $(0.1, 0.1, 0.8)$ on
$\{4,5\}$. -/
noncomputable def ternaryCondY (x : Fin 6) (y : Fin 3) : ℝ :=
  if x.val / 2 = y.val then 4 / 5 else 1 / 10

/-- Unfolding formula for `ternaryCondY`. -/
theorem ternaryCondY_def (x : Fin 6) (y : Fin 3) :
    ternaryCondY x y = if x.val / 2 = y.val then 4 / 5 else 1 / 10 := by rfl

/-- Pointwise evaluation of `ternaryCondY`. -/
@[simp, grind =]
theorem ternaryCondY_apply (x : Fin 6) (y : Fin 3) :
    ternaryCondY x y = if x.val / 2 = y.val then 4 / 5 else 1 / 10 := by rfl

private lemma ternaryCondY_nonneg (x : Fin 6) (y : Fin 3) : 0 ≤ ternaryCondY x y := by
  rw [ternaryCondY_apply]; split_ifs <;> norm_num

private lemma sum_ternaryCondY (x : Fin 6) : ∑ y : Fin 3, ternaryCondY x y = 1 := by
  rw [Fin.sum_univ_three]
  fin_cases x <;> simp [ternaryCondY_apply] <;> norm_num

/-- Joint probability distribution for Example 1, with uniform
$p(X) = 1/6$ on `Fin 6` and predictive kernel `ternaryCondY`. -/
noncomputable def ternaryJoint : JointDist (Fin 6) (Fin 3) where
  prob x y := (1 / 6 : ℝ) * ternaryCondY x y
  nonneg x y := mul_nonneg (by norm_num) (ternaryCondY_nonneg x y)
  sum_eq_one := by
    simp only [← Finset.mul_sum, sum_ternaryCondY, mul_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin]
    norm_num

/-- Unfolding formula for `ternaryJoint.prob`. -/
theorem ternaryJoint_prob (x : Fin 6) (y : Fin 3) :
    ternaryJoint.prob x y = (1 / 6 : ℝ) * ternaryCondY x y := by rfl

/-- The input marginal $p(X)$ in Example 1 is uniform on `Fin 6`. -/
@[simp, grind =]
theorem ternaryJoint_margX (x : Fin 6) : ternaryJoint.margX x = 1 / 6 := by
  rw [JointDist.margX_def]
  simp only [ternaryJoint_prob, ← Finset.mul_sum, sum_ternaryCondY, mul_one]

/-- The conditional distribution $p(Y|x)$ of `ternaryJoint` equals `ternaryCondY x`. -/
@[simp, grind =]
theorem ternaryJoint_condY (x : Fin 6) (y : Fin 3) :
    ternaryJoint.condY x y = ternaryCondY x y := by
  rw [JointDist.condY_def, ternaryJoint_prob, ternaryJoint_margX]
  ring

/-- Every predictive conditional $p(Y|x)$ in Example 1 lies in the simplex $\mathcal{P}_3$. -/
theorem ternaryJoint_condY_mem_simplex (x : Fin 6) :
    ternaryJoint.condY x ∈ probSimplex 3 := by
  rw [mem_probSimplex_iff]
  exact ternaryJoint.isProbDist_condY (by rw [ternaryJoint_margX]; norm_num)

/-- The target marginal $p(Y) = (1/3, 1/3, 1/3)$ in Example 1 is the simplex centroid. -/
@[simp, grind =]
theorem ternaryJoint_margY (y : Fin 3) : ternaryJoint.margY y = 1 / 3 := by
  rw [JointDist.margY_def, Fin.sum_univ_six]
  fin_cases y <;> simp [ternaryJoint_prob, ternaryCondY_apply] <;> norm_num

/-- Cluster index map collapsing $\{0,1\} \mapsto 0$, $\{2,3\} \mapsto 1$, $\{4,5\} \mapsto 2$. -/
def ternaryMSSMap (x : Fin 6) : Fin 3 := ⟨x.val / 2, by omega⟩

/-- Minimal sufficient statistic deterministic encoder $W^* = p(Y|X)$ for Example 1. -/
def ternaryMSSEncoder : Encoder (Fin 6) (Fin 3) := Encoder.ofFun ternaryMSSMap

/-- Unfolding formula for `ternaryMSSEncoder`. -/
theorem ternaryMSSEncoder_def : ternaryMSSEncoder = Encoder.ofFun ternaryMSSMap := by rfl

/-- Each minimal sufficient cluster in Example 1 has marginal probability $p(W^* = w) = 1/3$. -/
@[simp, grind =]
theorem ternaryJoint_margW_mss (w : Fin 3) :
    ternaryJoint.margW ternaryMSSEncoder w = 1 / 3 := by
  rw [JointDist.margW_def, Fin.sum_univ_six]
  fin_cases w <;>
    simp [ternaryMSSEncoder_def, ternaryJoint_margX, ternaryMSSMap] <;> norm_num

/-- Latent-target joint distribution $p(w,y)$ for `ternaryMSSEncoder`. -/
theorem ternaryJoint_jointWY_mss (w : Fin 3) (y : Fin 3) :
    ternaryJoint.jointWY ternaryMSSEncoder w y =
      if w.val = y.val then 4 / 15 else 1 / 30 := by
  rw [JointDist.jointWY_def, Fin.sum_univ_six]
  fin_cases w <;> fin_cases y <;>
    simp [ternaryMSSEncoder_def, ternaryJoint_prob, ternaryCondY_apply, ternaryMSSMap] <;>
    norm_num

/-- The self-consistent decoder of `ternaryMSSEncoder` recovers the three predictive points
$w_1 = (0.8, 0.1, 0.1)$, $w_2 = (0.1, 0.8, 0.1)$, $w_3 = (0.1, 0.1, 0.8)$ in $\mathcal{P}_3$. -/
@[simp, grind =]
theorem ternaryJoint_decoder_mss (w : Fin 3) (y : Fin 3) :
    ternaryJoint.decoder ternaryMSSEncoder w y =
      if w.val = y.val then 4 / 5 else 1 / 10 := by
  rw [JointDist.decoder_def, ternaryJoint_jointWY_mss, ternaryJoint_margW_mss]
  split_ifs <;> norm_num

/-- Every decoder point of `ternaryMSSEncoder` lies in $\mathcal{P}_3$. -/
theorem ternaryJoint_decoder_mss_mem_simplex (w : Fin 3) :
    ternaryJoint.decoder ternaryMSSEncoder w ∈ probSimplex 3 := by
  rw [mem_probSimplex_iff]
  exact ternaryJoint.isProbDist_decoder ternaryMSSEncoder
    (by rw [ternaryJoint_margW_mss]; norm_num)

/-- Every input's predictive distribution $p(Y|x)$ agrees with its cluster decoder
$p(Y|\mathrm{ternaryMSSMap}(x))$. -/
theorem ternaryJoint_condY_eq_decoder_mss (x : Fin 6) :
    ternaryJoint.condY x = ternaryJoint.decoder ternaryMSSEncoder (ternaryMSSMap x) := by
  funext y
  simp [ternaryJoint_condY, ternaryJoint_decoder_mss, ternaryMSSMap]

/-- The pointwise KL distortion of `ternaryMSSEncoder` at its assigned cluster vanishes. -/
@[simp]
theorem ternaryJoint_klDistortion_mss (x : Fin 6) :
    ternaryJoint.klDistortion ternaryMSSEncoder x (ternaryMSSMap x) = 0 := by
  rw [JointDist.klDistortion_def, ternaryJoint_condY_eq_decoder_mss x, discreteKLDiv_self]

/-- The expected KL distortion of `ternaryMSSEncoder` is zero ($\varepsilon = 0$). -/
@[simp]
theorem ternaryJoint_expectedDistortion_mss :
    ternaryJoint.expectedDistortion ternaryMSSEncoder = 0 := by
  rw [JointDist.expectedDistortion_def]
  refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun w _ ↦ ?_
  have hcond : ternaryMSSEncoder.cond x w = if w = ternaryMSSMap x then 1 else 0 := by
    rw [ternaryMSSEncoder_def, Encoder.ofFun_cond]
  rw [JointDist.jointXW_def, hcond]
  split_ifs with h
  · subst h; rw [ternaryJoint_klDistortion_mss, mul_zero]
  · simp

/-- Conditional mutual information $I(X;Y|W^*) = 0$ in Example 1. -/
@[simp]
theorem ternaryJoint_condMutualInfo_mss :
    ternaryJoint.condMutualInfoXYgivenW ternaryMSSEncoder = 0 := by
  rw [← ternaryJoint.expectedDistortion_eq_condMutualInfoXYgivenW ternaryMSSEncoder]
  exact ternaryJoint_expectedDistortion_mss

/-- `ternaryMSSEncoder` preserves all mutual information: $I(W^*; Y) = I(X; Y)$. -/
theorem ternaryJoint_predInfo_mss :
    ternaryJoint.predInfo ternaryMSSEncoder = ternaryJoint.mutualInfoXY := by
  have hid := ternaryJoint.mutualInfoXY_sub_predInfo ternaryMSSEncoder
  rw [ternaryJoint_condMutualInfo_mss] at hid
  linarith

/-- Input entropy $H(X) = \log 6$ in Example 1. -/
theorem ternaryJoint_entropyX : ternaryJoint.entropyX = Real.log 6 := by
  rw [JointDist.entropyX_def, shannonEntVec_def, Fin.sum_univ_six]
  simp [ternaryJoint_margX]
  ring

/-- Target entropy $H(Y) = \log 3$ in Example 1. -/
theorem ternaryJoint_entropyY : ternaryJoint.entropyY = Real.log 3 := by
  rw [JointDist.entropyY_def, shannonEntVec_def, Fin.sum_univ_three]
  simp [ternaryJoint_margY]
  ring

/-- Minimal sufficient statistic entropy $H(W^*) = \log 3$ in Example 1. -/
theorem ternaryJoint_entropyW_mss :
    ternaryJoint.entropyW ternaryMSSEncoder = Real.log 3 := by
  rw [JointDist.entropyW_def, shannonEntVec_def, Fin.sum_univ_three]
  simp [ternaryJoint_margW_mss]
  ring

/-- Encoding rate $I(X; W^*) = \log 3$ of `ternaryMSSEncoder` in Example 1. -/
theorem ternaryJoint_rate_mss :
    ternaryJoint.rate ternaryMSSEncoder = Real.log 3 := by
  rw [ternaryMSSEncoder_def, ternaryJoint.rate_ofFun ternaryMSSMap, ← ternaryMSSEncoder_def]
  exact ternaryJoint_entropyW_mss

/-- Conditional target entropy $H(Y|X) = -\frac{4}{5}\log\frac{4}{5} - \frac{1}{5}\log\frac{1}{10}$
in Example 1. -/
theorem ternaryJoint_condEntropyYX :
    ternaryJoint.condEntropyYX = -(4 / 5) * Real.log (4 / 5) - (1 / 5) * Real.log (1 / 10) := by
  rw [JointDist.condEntropyYX_def, Fin.sum_univ_six]
  simp only [Fin.sum_univ_three, ternaryJoint_prob, ternaryJoint_condY, ternaryCondY_apply]
  norm_num
  ring

/-- Conditional target entropy $H(Y|W^*) = H(Y|X)$ for `ternaryMSSEncoder`. -/
theorem ternaryJoint_condEntropyYW_mss :
    ternaryJoint.condEntropyYW ternaryMSSEncoder =
      -(4 / 5) * Real.log (4 / 5) - (1 / 5) * Real.log (1 / 10) := by
  have h := ternaryJoint.expectedDistortion_eq_condEntropyYW_sub_condEntropyYX ternaryMSSEncoder
  rw [ternaryJoint_expectedDistortion_mss, ternaryJoint_condEntropyYX] at h
  linarith

/-- Exact mutual information $I(X;Y) = \log 3 + \frac{4}{5}\log\frac{4}{5} +
\frac{1}{5}\log\frac{1}{10}$ in Example 1. -/
theorem ternaryJoint_mutualInfoXY :
    ternaryJoint.mutualInfoXY =
      Real.log 3 + (4 / 5) * Real.log (4 / 5) + (1 / 5) * Real.log (1 / 10) := by
  rw [JointDist.mutualInfoXY_def, ternaryJoint_entropyY, ternaryJoint_condEntropyYX]
  ring

/-- Strict positivity $I(X;Y) > 0$ in Example 1. -/
theorem ternaryJoint_mutualInfoXY_pos : 0 < ternaryJoint.mutualInfoXY := by
  refine lt_of_le_of_ne ternaryJoint.mutualInfoXY_nonneg ?_
  intro h0
  have hkl : ternaryJoint.margX 0 * discreteKLDiv (ternaryJoint.condY 0) ternaryJoint.margY ≤
      ternaryJoint.mutualInfoXY := by
    rw [ternaryJoint.mutualInfoXY_eq_expected_klDivVec]
    exact Finset.single_le_sum (f := fun x : Fin 6 ↦
        ternaryJoint.margX x * discreteKLDiv (ternaryJoint.condY x) ternaryJoint.margY)
      (fun x _ ↦ mul_nonneg (ternaryJoint.margX_nonneg x)
        (discreteKLDiv_nonneg_of_isProbDist
          (ternaryJoint.isProbDist_condY (by rw [ternaryJoint_margX]; norm_num))
          ternaryJoint.isProbDist_margY (fun y _ ↦ by rw [ternaryJoint_margY]; norm_num)))
      (Finset.mem_univ (0 : Fin 6))
  have hkl0 : discreteKLDiv (ternaryJoint.condY 0) ternaryJoint.margY = 0 := by
    have hnn : 0 ≤ discreteKLDiv (ternaryJoint.condY 0) ternaryJoint.margY :=
      discreteKLDiv_nonneg_of_isProbDist
        (ternaryJoint.isProbDist_condY (x := 0) (by rw [ternaryJoint_margX]; norm_num))
        ternaryJoint.isProbDist_margY (fun y _ ↦ by rw [ternaryJoint_margY]; norm_num)
    rw [← h0, ternaryJoint_margX] at hkl
    linarith
  have heq := (discreteKLDiv_eq_zero_iff
    (ternaryJoint.isProbDist_condY (x := 0) (by rw [ternaryJoint_margX]; norm_num))
    ternaryJoint.isProbDist_margY (fun y _ ↦ by rw [ternaryJoint_margY]; norm_num)).mp hkl0
  have h00 := congrFun heq 0
  rw [ternaryJoint_condY, ternaryCondY_apply, ternaryJoint_margY] at h00
  norm_num at h00

/-- Class-conditional latent distribution $p(W^*|y)$ for Example 1. -/
theorem ternaryJoint_classCondW_mss (y : Fin 3) (w : Fin 3) :
    ternaryJoint.classCondW ternaryMSSEncoder y w =
      if w.val = y.val then 4 / 5 else 1 / 10 := by
  rw [JointDist.classCondW_def, ternaryJoint_jointWY_mss, ternaryJoint_margY]
  split_ifs <;> norm_num

/-- Conditional latent entropy $H(W^*|Y) = -\frac{4}{5}\log\frac{4}{5} -
\frac{1}{5}\log\frac{1}{10}$ in Example 1. -/
theorem ternaryJoint_condEntropyWY_mss :
    ternaryJoint.condEntropyWY ternaryMSSEncoder =
      -(4 / 5) * Real.log (4 / 5) - (1 / 5) * Real.log (1 / 10) := by
  rw [JointDist.condEntropyWY_def, Fin.sum_univ_three]
  simp only [Fin.sum_univ_three, ternaryJoint_jointWY_mss, ternaryJoint_classCondW_mss]
  norm_num
  ring

/-- Conditional rate $I(X;W^*|Y) = H(W^*|Y) > 0$ in Example 1. -/
theorem ternaryJoint_condRateXWgivenY_mss :
    ternaryJoint.condRateXWgivenY ternaryMSSEncoder =
      -(4 / 5) * Real.log (4 / 5) - (1 / 5) * Real.log (1 / 10) := by
  rw [JointDist.condRateXWgivenY_def, ternaryJoint_condEntropyWY_mss,
    ternaryMSSEncoder_def, ternaryJoint.condEntropyWX_ofFun, sub_zero]

/-- Strict positivity of the excess rate $I(X;W^*|Y) = H(W^*|Y) > 0$ in Example 1. -/
theorem ternaryJoint_condRateXWgivenY_mss_pos :
    0 < ternaryJoint.condRateXWgivenY ternaryMSSEncoder := by
  rw [ternaryJoint_condRateXWgivenY_mss]
  have h1 : Real.log (4 / 5) < 0 := Real.log_neg (by norm_num) (by norm_num)
  have h2 : Real.log (1 / 10) < 0 := Real.log_neg (by norm_num) (by norm_num)
  linarith

/-- Sub-diagonal separation $I(X;Y) < H(W^*) = I(X;W^*)$ and strict input compression
$I(X;W^*) < H(X)$ in Example 1. -/
theorem ternaryJoint_mutualInfoXY_lt_rate_mss :
    ternaryJoint.mutualInfoXY < ternaryJoint.rate ternaryMSSEncoder := by
  have hadd := ternaryJoint.condRateXWgivenY_add_predInfo ternaryMSSEncoder
  have hpos := ternaryJoint_condRateXWgivenY_mss_pos
  rw [ternaryJoint_predInfo_mss] at hadd
  linarith

/-- Strict rate compression $I(X;W^*) = \log 3 < \log 6 = H(X)$ in Example 1. -/
theorem ternaryJoint_rate_mss_lt_entropyX :
    ternaryJoint.rate ternaryMSSEncoder < ternaryJoint.entropyX := by
  rw [ternaryJoint_rate_mss, ternaryJoint_entropyX]
  exact Real.log_lt_log (by norm_num) (by norm_num)

/-- Intra-cluster nuance invariance in Example 1: inputs in the same cluster `{0,1}`, `{2,3}`,
or `{4,5}` share identical conditional predictions $p(Y|x)$ and minimal sufficient code
`ternaryMSSMap x`. -/
theorem ternaryJoint_cluster_invariance {x₁ x₂ : Fin 6} (hx : x₁.val / 2 = x₂.val / 2) :
    ternaryJoint.condY x₁ = ternaryJoint.condY x₂ ∧
      ternaryJoint.margX x₁ = ternaryJoint.margX x₂ ∧
      ternaryMSSMap x₁ = ternaryMSSMap x₂ := by
  refine ⟨funext fun y ↦ ?_, by simp [ternaryJoint_margX], Fin.ext hx⟩
  simp [ternaryJoint_condY, ternaryCondY_apply, hx]

/-! ### 2. Example 2: Binary Classification -/

/-- Conditional distribution $p(Y|X=x)$ for Example 2:
$(0.1, 0.9)$ on $\{0,1\}$ and $(0.9, 0.1)$ on $\{2,3\}$. -/
noncomputable def binaryCondY (x : Fin 4) (y : Fin 2) : ℝ :=
  if x.val / 2 = y.val then 1 / 10 else 9 / 10

/-- Unfolding formula for `binaryCondY`. -/
theorem binaryCondY_def (x : Fin 4) (y : Fin 2) :
    binaryCondY x y = if x.val / 2 = y.val then 1 / 10 else 9 / 10 := by rfl

/-- Pointwise evaluation of `binaryCondY`. -/
@[simp, grind =]
theorem binaryCondY_apply (x : Fin 4) (y : Fin 2) :
    binaryCondY x y = if x.val / 2 = y.val then 1 / 10 else 9 / 10 := by rfl

private lemma binaryCondY_nonneg (x : Fin 4) (y : Fin 2) : 0 ≤ binaryCondY x y := by
  rw [binaryCondY_apply]; split_ifs <;> norm_num

private lemma sum_binaryCondY (x : Fin 4) : ∑ y : Fin 2, binaryCondY x y = 1 := by
  rw [Fin.sum_univ_two]
  fin_cases x <;> simp [binaryCondY_apply] <;> norm_num

/-- Joint probability distribution for Example 2, with uniform
$p(X) = 1/4$ on `Fin 4` and predictive kernel `binaryCondY`. -/
noncomputable def binaryJoint : JointDist (Fin 4) (Fin 2) where
  prob x y := (1 / 4 : ℝ) * binaryCondY x y
  nonneg x y := mul_nonneg (by norm_num) (binaryCondY_nonneg x y)
  sum_eq_one := by
    simp only [← Finset.mul_sum, sum_binaryCondY, mul_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin]
    norm_num

/-- Unfolding formula for `binaryJoint.prob`. -/
theorem binaryJoint_prob (x : Fin 4) (y : Fin 2) :
    binaryJoint.prob x y = (1 / 4 : ℝ) * binaryCondY x y := by rfl

/-- The input marginal $p(X)$ in Example 2 is uniform on `Fin 4`. -/
@[simp, grind =]
theorem binaryJoint_margX (x : Fin 4) : binaryJoint.margX x = 1 / 4 := by
  rw [JointDist.margX_def]
  simp only [binaryJoint_prob, ← Finset.mul_sum, sum_binaryCondY, mul_one]

/-- The conditional distribution $p(Y|x)$ of `binaryJoint` equals `binaryCondY x`. -/
@[simp, grind =]
theorem binaryJoint_condY (x : Fin 4) (y : Fin 2) :
    binaryJoint.condY x y = binaryCondY x y := by
  rw [JointDist.condY_def, binaryJoint_prob, binaryJoint_margX]
  ring

/-- The target marginal in Example 2 is $p(Y) = (1/2, 1/2)$. -/
@[simp, grind =]
theorem binaryJoint_margY (y : Fin 2) : binaryJoint.margY y = 1 / 2 := by
  rw [JointDist.margY_def, Fin.sum_univ_four]
  fin_cases y <;> simp [binaryJoint_prob, binaryCondY_apply] <;> norm_num

/-- Cluster index map $\{0,1\} \mapsto 0$, $\{2,3\} \mapsto 1$ for Example 2. -/
def binaryMSSMap (x : Fin 4) : Fin 2 := ⟨x.val / 2, by omega⟩

/-- Minimal sufficient statistic encoder $W^* = p(Y|X)$ for Example 2. -/
def binaryMSSEncoder : Encoder (Fin 4) (Fin 2) := Encoder.ofFun binaryMSSMap

/-- Unfolding formula for `binaryMSSEncoder`. -/
theorem binaryMSSEncoder_def : binaryMSSEncoder = Encoder.ofFun binaryMSSMap := by rfl

/-- Each cluster $w_1 = (0.1, 0.9)$, $w_2 = (0.9, 0.1)$ has marginal probability $1/2$. -/
@[simp, grind =]
theorem binaryJoint_margW_mss (w : Fin 2) :
    binaryJoint.margW binaryMSSEncoder w = 1 / 2 := by
  rw [JointDist.margW_def, Fin.sum_univ_four]
  fin_cases w <;> simp [binaryMSSEncoder_def, binaryJoint_margX, binaryMSSMap] <;> norm_num

/-- Latent-target joint distribution $p(w,y)$ for `binaryMSSEncoder`. -/
theorem binaryJoint_jointWY_mss (w : Fin 2) (y : Fin 2) :
    binaryJoint.jointWY binaryMSSEncoder w y =
      if w.val = y.val then 1 / 20 else 9 / 20 := by
  rw [JointDist.jointWY_def, Fin.sum_univ_four]
  fin_cases w <;> fin_cases y <;>
    simp [binaryMSSEncoder_def, binaryJoint_prob, binaryCondY_apply, binaryMSSMap] <;> norm_num

/-- Self-consistent decoder of `binaryMSSEncoder`: $w_1 = (0.1, 0.9)$ and $w_2 = (0.9, 0.1)$. -/
@[simp, grind =]
theorem binaryJoint_decoder_mss (w : Fin 2) (y : Fin 2) :
    binaryJoint.decoder binaryMSSEncoder w y =
      if w.val = y.val then 1 / 10 else 9 / 10 := by
  rw [JointDist.decoder_def, binaryJoint_jointWY_mss, binaryJoint_margW_mss]
  split_ifs <;> norm_num

/-- Class-conditional posterior $p(W^* = w \mid Y = y)$ in Example 2; in particular,
$p(W^* = 0 \mid Y = 1) = 0.9 \neq 1$. -/
@[simp, grind =]
theorem binaryJoint_classCondW_mss (y : Fin 2) (w : Fin 2) :
    binaryJoint.classCondW binaryMSSEncoder y w =
      if w.val = y.val then 1 / 10 else 9 / 10 := by
  rw [JointDist.classCondW_def, binaryJoint_jointWY_mss, binaryJoint_margY]
  split_ifs <;> norm_num

/-- Non-determinism witness for Example 2: observing $Y = 1$ does not
determine $W^*$, since $p(W^* = 0 \mid Y = 1) = 9/10 \neq 1$. -/
theorem binaryJoint_classCondW_mss_ne_one :
    binaryJoint.classCondW binaryMSSEncoder 1 0 = 9 / 10 ∧
      binaryJoint.classCondW binaryMSSEncoder 1 0 ≠ 1 := by
  simp [binaryJoint_classCondW_mss]
  norm_num

/-- Every input's predictive distribution equals its cluster decoder in Example 2. -/
theorem binaryJoint_condY_eq_decoder_mss (x : Fin 4) :
    binaryJoint.condY x = binaryJoint.decoder binaryMSSEncoder (binaryMSSMap x) := by
  funext y
  simp [binaryJoint_condY, binaryJoint_decoder_mss, binaryMSSMap]

/-- Expected KL distortion of `binaryMSSEncoder` vanishes in Example 2. -/
@[simp]
theorem binaryJoint_expectedDistortion_mss :
    binaryJoint.expectedDistortion binaryMSSEncoder = 0 := by
  rw [JointDist.expectedDistortion_def]
  refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun w _ ↦ ?_
  have hcond : binaryMSSEncoder.cond x w = if w = binaryMSSMap x then 1 else 0 := by
    rw [binaryMSSEncoder_def, Encoder.ofFun_cond]
  rw [JointDist.jointXW_def, hcond]
  split_ifs with h
  · subst h
    rw [JointDist.klDistortion_def, binaryJoint_condY_eq_decoder_mss, discreteKLDiv_self,
      mul_zero]
  · simp

/-- `binaryMSSEncoder` preserves all predictive mutual information: $I(W^*; Y) = I(X; Y)$. -/
theorem binaryJoint_predInfo_mss :
    binaryJoint.predInfo binaryMSSEncoder = binaryJoint.mutualInfoXY := by
  have hid := binaryJoint.mutualInfoXY_sub_predInfo binaryMSSEncoder
  rw [← binaryJoint.expectedDistortion_eq_condMutualInfoXYgivenW binaryMSSEncoder,
    binaryJoint_expectedDistortion_mss] at hid
  linarith

/-- Input entropy $H(X) = \log 4 = 2 \log 2$ in Example 2. -/
theorem binaryJoint_entropyX :
    binaryJoint.entropyX = Real.log 4 ∧ binaryJoint.entropyX = 2 * Real.log 2 := by
  have hlog4 : binaryJoint.entropyX = Real.log 4 := by
    rw [JointDist.entropyX_def, shannonEntVec_def, Fin.sum_univ_four]
    simp [binaryJoint_margX]
    ring
  refine ⟨hlog4, ?_⟩
  rw [hlog4, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
  norm_num

/-- Target entropy $H(Y) = \log 2$ in Example 2. -/
theorem binaryJoint_entropyY : binaryJoint.entropyY = Real.log 2 := by
  rw [JointDist.entropyY_def, shannonEntVec_def, Fin.sum_univ_two]
  simp [binaryJoint_margY]
  ring

/-- Minimal sufficient statistic entropy $H(W^*) = \log 2$ in Example 2. -/
theorem binaryJoint_entropyW_mss :
    binaryJoint.entropyW binaryMSSEncoder = Real.log 2 := by
  rw [JointDist.entropyW_def, shannonEntVec_def, Fin.sum_univ_two]
  simp [binaryJoint_margW_mss]
  ring

/-- Encoding rate $I(X; W^*) = H(W^*) = \log 2$ in Example 2. -/
theorem binaryJoint_rate_mss :
    binaryJoint.rate binaryMSSEncoder = Real.log 2 := by
  rw [binaryMSSEncoder_def, binaryJoint.rate_ofFun binaryMSSMap, ← binaryMSSEncoder_def]
  exact binaryJoint_entropyW_mss

/-- Conditional entropy $H(Y|X) = H_b(0.9) = -\frac{9}{10}\log\frac{9}{10} -
\frac{1}{10}\log\frac{1}{10}$ in Example 2. -/
theorem binaryJoint_condEntropyYX :
    binaryJoint.condEntropyYX = -(9 / 10) * Real.log (9 / 10) - (1 / 10) * Real.log (1 / 10) := by
  rw [JointDist.condEntropyYX_def, Fin.sum_univ_four]
  simp only [Fin.sum_univ_two, binaryJoint_prob, binaryJoint_condY, binaryCondY_apply]
  norm_num
  ring

/-- Exact mutual information $I(X;Y) = \log 2 + \frac{9}{10}\log\frac{9}{10} +
\frac{1}{10}\log\frac{1}{10}$ in Example 2. -/
theorem binaryJoint_mutualInfoXY :
    binaryJoint.mutualInfoXY =
      Real.log 2 + (9 / 10) * Real.log (9 / 10) + (1 / 10) * Real.log (1 / 10) := by
  rw [JointDist.mutualInfoXY_def, binaryJoint_entropyY, binaryJoint_condEntropyYX]
  ring

/-- Strict positivity $I(X;Y) > 0$ in Example 2. -/
theorem binaryJoint_mutualInfoXY_pos : 0 < binaryJoint.mutualInfoXY := by
  refine lt_of_le_of_ne binaryJoint.mutualInfoXY_nonneg ?_
  intro h0
  have hkl : binaryJoint.margX 0 * discreteKLDiv (binaryJoint.condY 0) binaryJoint.margY ≤
      binaryJoint.mutualInfoXY := by
    rw [binaryJoint.mutualInfoXY_eq_expected_klDivVec]
    exact Finset.single_le_sum (f := fun x : Fin 4 ↦
        binaryJoint.margX x * discreteKLDiv (binaryJoint.condY x) binaryJoint.margY)
      (fun x _ ↦ mul_nonneg (binaryJoint.margX_nonneg x)
        (discreteKLDiv_nonneg_of_isProbDist
          (binaryJoint.isProbDist_condY (by rw [binaryJoint_margX]; norm_num))
          binaryJoint.isProbDist_margY (fun y _ ↦ by rw [binaryJoint_margY]; norm_num)))
      (Finset.mem_univ (0 : Fin 4))
  have hkl0 : discreteKLDiv (binaryJoint.condY 0) binaryJoint.margY = 0 := by
    have hnn : 0 ≤ discreteKLDiv (binaryJoint.condY 0) binaryJoint.margY :=
      discreteKLDiv_nonneg_of_isProbDist
        (binaryJoint.isProbDist_condY (x := 0) (by rw [binaryJoint_margX]; norm_num))
        binaryJoint.isProbDist_margY (fun y _ ↦ by rw [binaryJoint_margY]; norm_num)
    rw [← h0, binaryJoint_margX] at hkl
    linarith
  have heq := (discreteKLDiv_eq_zero_iff
    (binaryJoint.isProbDist_condY (x := 0) (by rw [binaryJoint_margX]; norm_num))
    binaryJoint.isProbDist_margY (fun y _ ↦ by rw [binaryJoint_margY]; norm_num)).mp hkl0
  have h00 := congrFun heq 0
  rw [binaryJoint_condY, binaryCondY_apply, binaryJoint_margY] at h00
  norm_num at h00

/-- Exact information-plane gap $H(W^*|Y) = H_b(0.9) = H(W^*) - I(X;Y)$ in Example 2. -/
theorem binaryJoint_condEntropyWY_mss :
    binaryJoint.condEntropyWY binaryMSSEncoder =
      -(9 / 10) * Real.log (9 / 10) - (1 / 10) * Real.log (1 / 10) := by
  rw [JointDist.condEntropyWY_def, Fin.sum_univ_two]
  simp only [Fin.sum_univ_two, binaryJoint_jointWY_mss, binaryJoint_classCondW_mss]
  norm_num
  ring

/-- Conditional rate equals $H(W^*|Y)$ in Example 2: $I(X;W^*|Y) = H(W^*|Y)$. -/
theorem binaryJoint_condRateXWgivenY_mss :
    binaryJoint.condRateXWgivenY binaryMSSEncoder =
      -(9 / 10) * Real.log (9 / 10) - (1 / 10) * Real.log (1 / 10) := by
  rw [JointDist.condRateXWgivenY_def, binaryJoint_condEntropyWY_mss,
    binaryMSSEncoder_def, binaryJoint.condEntropyWX_ofFun, sub_zero]

/-- Exact gap identity $H(W^*|Y) = H(W^*) - I(X;Y)$ in Example 2. -/
theorem binaryJoint_condEntropyWY_mss_eq_rate_sub_mutualInfo :
    binaryJoint.condEntropyWY binaryMSSEncoder =
      binaryJoint.rate binaryMSSEncoder - binaryJoint.mutualInfoXY := by
  rw [binaryJoint_condEntropyWY_mss, binaryJoint_rate_mss, binaryJoint_mutualInfoXY]
  ring

/-- Strict positivity of the information-plane gap $H(W^*|Y) > 0$ in Example 2. -/
theorem binaryJoint_condEntropyWY_mss_pos :
    0 < binaryJoint.condEntropyWY binaryMSSEncoder := by
  rw [binaryJoint_condEntropyWY_mss]
  have h1 : Real.log (9 / 10) < 0 := Real.log_neg (by norm_num) (by norm_num)
  have h2 : Real.log (1 / 10) < 0 := Real.log_neg (by norm_num) (by norm_num)
  linarith

/-- Strict sub-diagonal separation $I(X;Y) < H(W^*)$ in Example 2:
the endpoint $(H(W^*), I(X;Y))$ lies strictly below the diagonal. -/
theorem binaryJoint_mutualInfoXY_lt_rate_mss :
    binaryJoint.mutualInfoXY < binaryJoint.rate binaryMSSEncoder := by
  have hgap := binaryJoint_condEntropyWY_mss_eq_rate_sub_mutualInfo
  have hpos := binaryJoint_condEntropyWY_mss_pos
  linarith

/-- Strict input compression $H(W^*) < H(X)$ in Example 2. -/
theorem binaryJoint_rate_mss_lt_entropyX :
    binaryJoint.rate binaryMSSEncoder < binaryJoint.entropyX := by
  rw [binaryJoint_rate_mss, binaryJoint_entropyX.2]
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  linarith

/-- The time-sharing slope $I(X;Y) / H(W^*)$ in Example 2 lies strictly in $(0, 1)$. -/
theorem binaryJoint_timeSharing_slope_in_unit_interval :
    0 < binaryJoint.mutualInfoXY / binaryJoint.rate binaryMSSEncoder ∧
      binaryJoint.mutualInfoXY / binaryJoint.rate binaryMSSEncoder < 1 := by
  have hr_pos : 0 < binaryJoint.rate binaryMSSEncoder := by
    rw [binaryJoint_rate_mss]; exact Real.log_pos (by norm_num)
  exact ⟨div_pos binaryJoint_mutualInfoXY_pos hr_pos,
    (div_lt_one hr_pos).mpr binaryJoint_mutualInfoXY_lt_rate_mss⟩

/-- Intra-cluster nuance invariance in Example 2 (`0 ↔ 1`, `2 ↔ 3`). -/
theorem binaryJoint_cluster_invariance {x₁ x₂ : Fin 4} (hx : x₁.val / 2 = x₂.val / 2) :
    binaryJoint.condY x₁ = binaryJoint.condY x₂ ∧
      binaryJoint.margX x₁ = binaryJoint.margX x₂ ∧
      binaryMSSMap x₁ = binaryMSSMap x₂ := by
  refine ⟨funext fun y ↦ ?_, by simp [binaryJoint_margX], Fin.ext hx⟩
  simp [binaryJoint_condY, binaryCondY_apply, hx]

/-! ### 3. Example 3: Deterministic Binary Task and Gibbs Non-Vacuity Witness -/

/-- Deterministic conditional distribution $p(Y|X=x)$ for Example 3 (`Deterministic binary task`):
$Y = 1$ (i.e. $(0, 1)$) for $x \in \{0, 1\}$ and $Y = 0$ (i.e. $(1, 0)$) for $x \in \{2, 3\}$. -/
def detBinaryCondY (x : Fin 4) (y : Fin 2) : ℝ :=
  if (1 - x.val / 2) = y.val then 1 else 0

/-- Unfolding formula for `detBinaryCondY`. -/
theorem detBinaryCondY_def (x : Fin 4) (y : Fin 2) :
    detBinaryCondY x y = if (1 - x.val / 2) = y.val then 1 else 0 := by rfl

/-- Pointwise evaluation of `detBinaryCondY`. -/
@[simp, grind =]
theorem detBinaryCondY_apply (x : Fin 4) (y : Fin 2) :
    detBinaryCondY x y = if (1 - x.val / 2) = y.val then 1 else 0 := by rfl

private lemma detBinaryCondY_nonneg (x : Fin 4) (y : Fin 2) : 0 ≤ detBinaryCondY x y := by
  rw [detBinaryCondY_apply]; split_ifs <;> norm_num

private lemma sum_detBinaryCondY (x : Fin 4) : ∑ y : Fin 2, detBinaryCondY x y = 1 := by
  rw [Fin.sum_univ_two]
  fin_cases x <;> simp [detBinaryCondY_apply]

/-- Joint probability distribution for Example 3 (`Deterministic binary task`), with uniform
$p(X) = 1/4$ on `Fin 4` and deterministic target $Y$ given $X$. -/
noncomputable def detBinaryJoint : JointDist (Fin 4) (Fin 2) where
  prob x y := (1 / 4 : ℝ) * detBinaryCondY x y
  nonneg x y := mul_nonneg (by norm_num) (detBinaryCondY_nonneg x y)
  sum_eq_one := by
    simp only [← Finset.mul_sum, sum_detBinaryCondY, mul_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin]
    norm_num

/-- Unfolding formula for `detBinaryJoint.prob`. -/
theorem detBinaryJoint_prob (x : Fin 4) (y : Fin 2) :
    detBinaryJoint.prob x y = (1 / 4 : ℝ) * detBinaryCondY x y := by rfl

/-- The input marginal $p(X)$ in Example 3 is uniform on `Fin 4`. -/
@[simp, grind =]
theorem detBinaryJoint_margX (x : Fin 4) : detBinaryJoint.margX x = 1 / 4 := by
  rw [JointDist.margX_def]
  simp only [detBinaryJoint_prob, ← Finset.mul_sum, sum_detBinaryCondY, mul_one]

/-- The conditional distribution $p(Y|x)$ of `detBinaryJoint` equals `detBinaryCondY x`. -/
@[simp, grind =]
theorem detBinaryJoint_condY (x : Fin 4) (y : Fin 2) :
    detBinaryJoint.condY x y = detBinaryCondY x y := by
  rw [JointDist.condY_def, detBinaryJoint_prob, detBinaryJoint_margX]
  ring

/-- The target marginal in Example 3 is $p(Y) = (1/2, 1/2)$. -/
@[simp, grind =]
theorem detBinaryJoint_margY (y : Fin 2) : detBinaryJoint.margY y = 1 / 2 := by
  rw [JointDist.margY_def, Fin.sum_univ_four]
  fin_cases y <;> simp [detBinaryJoint_prob, detBinaryCondY_apply] <;> norm_num

/-- Minimal sufficient statistic vertex index for Example 3: $\{0,1\} \mapsto 1$ ($e_1 = (0,1)$)
and $\{2,3\} \mapsto 0$ ($e_0 = (1,0)$). -/
def detBinaryMSSMap (x : Fin 4) : Fin 2 := ⟨1 - x.val / 2, by omega⟩

/-- Minimal sufficient statistic encoder $W^* = p(Y|X)$ for Example 3. -/
def detBinaryMSSEncoder : Encoder (Fin 4) (Fin 2) := Encoder.ofFun detBinaryMSSMap

/-- Unfolding formula for `detBinaryMSSEncoder`. -/
theorem detBinaryMSSEncoder_def : detBinaryMSSEncoder = Encoder.ofFun detBinaryMSSMap := by rfl

/-- Vertex probabilities $p(W^* = e_0) = p(W^* = e_1) = 1/2$ in Example 3. -/
@[simp, grind =]
theorem detBinaryJoint_margW_mss (w : Fin 2) :
    detBinaryJoint.margW detBinaryMSSEncoder w = 1 / 2 := by
  rw [JointDist.margW_def, Fin.sum_univ_four]
  fin_cases w <;> simp [detBinaryMSSEncoder_def, detBinaryJoint_margX, detBinaryMSSMap] <;>
    norm_num

/-- Latent-target joint distribution $p(w,y)$ for `detBinaryMSSEncoder`. -/
theorem detBinaryJoint_jointWY_mss (w : Fin 2) (y : Fin 2) :
    detBinaryJoint.jointWY detBinaryMSSEncoder w y = if w = y then 1 / 2 else 0 := by
  rw [JointDist.jointWY_def, Fin.sum_univ_four]
  fin_cases w <;> fin_cases y <;>
    simp [detBinaryMSSEncoder_def, detBinaryJoint_prob, detBinaryCondY_apply, detBinaryMSSMap] <;>
    norm_num

/-- Self-consistent decoder of `detBinaryMSSEncoder`: the two vertices $e_0 = (1,0)$ and
$e_1 = (0,1)$ of $\mathcal{P}_2$. -/
@[simp, grind =]
theorem detBinaryJoint_decoder_mss (w : Fin 2) (y : Fin 2) :
    detBinaryJoint.decoder detBinaryMSSEncoder w y = if w = y then 1 else 0 := by
  rw [JointDist.decoder_def, detBinaryJoint_jointWY_mss, detBinaryJoint_margW_mss]
  split_ifs <;> norm_num

/-- Class-conditional posterior $p(W^*|y)$ is deterministic in Example 3. -/
@[simp, grind =]
theorem detBinaryJoint_classCondW_mss (y : Fin 2) (w : Fin 2) :
    detBinaryJoint.classCondW detBinaryMSSEncoder y w = if w = y then 1 else 0 := by
  rw [JointDist.classCondW_def, detBinaryJoint_jointWY_mss, detBinaryJoint_margY]
  split_ifs <;> norm_num

/-- Conditional target entropy $H(Y|X) = 0$ in Example 3. -/
@[simp]
theorem detBinaryJoint_condEntropyYX : detBinaryJoint.condEntropyYX = 0 := by
  rw [JointDist.condEntropyYX_def, neg_eq_zero]
  refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
  rw [detBinaryJoint_condY, detBinaryCondY_apply]
  split_ifs <;> simp

/-- Input entropy $H(X) = \log 4$ in Example 3. -/
theorem detBinaryJoint_entropyX : detBinaryJoint.entropyX = Real.log 4 := by
  rw [JointDist.entropyX_def, shannonEntVec_def, Fin.sum_univ_four]
  simp [detBinaryJoint_margX]
  ring

/-- Target entropy $H(Y) = \log 2$ in Example 3. -/
theorem detBinaryJoint_entropyY : detBinaryJoint.entropyY = Real.log 2 := by
  rw [JointDist.entropyY_def, shannonEntVec_def, Fin.sum_univ_two]
  simp [detBinaryJoint_margY]
  ring

/-- Mutual information $I(X;Y) = H(Y) = \log 2$ in Example 3. -/
theorem detBinaryJoint_mutualInfoXY : detBinaryJoint.mutualInfoXY = Real.log 2 := by
  rw [JointDist.mutualInfoXY_def, detBinaryJoint_entropyY, detBinaryJoint_condEntropyYX, sub_zero]

/-- Minimal sufficient statistic entropy $H(W^*) = \log 2$ in Example 3. -/
theorem detBinaryJoint_entropyW_mss :
    detBinaryJoint.entropyW detBinaryMSSEncoder = Real.log 2 := by
  rw [JointDist.entropyW_def, shannonEntVec_def, Fin.sum_univ_two]
  simp [detBinaryJoint_margW_mss]
  ring

/-- Encoding rate $I(X; W^*) = \log 2$ in Example 3. -/
theorem detBinaryJoint_rate_mss :
    detBinaryJoint.rate detBinaryMSSEncoder = Real.log 2 := by
  rw [detBinaryMSSEncoder_def, detBinaryJoint.rate_ofFun detBinaryMSSMap, ← detBinaryMSSEncoder_def]
  exact detBinaryJoint_entropyW_mss

/-- Every input's predictive distribution equals its vertex decoder in Example 3. -/
theorem detBinaryJoint_condY_eq_decoder_mss (x : Fin 4) :
    detBinaryJoint.condY x = detBinaryJoint.decoder detBinaryMSSEncoder (detBinaryMSSMap x) := by
  funext y
  rw [detBinaryJoint_condY, detBinaryCondY_apply, detBinaryJoint_decoder_mss]
  have hiff : (detBinaryMSSMap x = y) ↔ (1 - x.val / 2 = y.val) := by
    constructor
    · intro h; rw [← h]; rfl
    · intro h; exact Fin.ext h
  simp [hiff]

/-- Expected KL distortion vanishes in Example 3. -/
@[simp]
theorem detBinaryJoint_expectedDistortion_mss :
    detBinaryJoint.expectedDistortion detBinaryMSSEncoder = 0 := by
  rw [JointDist.expectedDistortion_def]
  refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun w _ ↦ ?_
  have hcond : detBinaryMSSEncoder.cond x w = if w = detBinaryMSSMap x then 1 else 0 := by
    rw [detBinaryMSSEncoder_def, Encoder.ofFun_cond]
  rw [JointDist.jointXW_def, hcond]
  split_ifs with h
  · subst h
    rw [JointDist.klDistortion_def, detBinaryJoint_condY_eq_decoder_mss, discreteKLDiv_self,
      mul_zero]
  · simp

/-- Diagonal attainment in Example 3 (`Deterministic binary task`):
$I(W^*; Y) = H(W^*) = H(Y) = I(X; Y) = \log 2$. -/
theorem detBinaryJoint_predInfo_mss :
    detBinaryJoint.predInfo detBinaryMSSEncoder = Real.log 2 ∧
      detBinaryJoint.predInfo detBinaryMSSEncoder = detBinaryJoint.rate detBinaryMSSEncoder := by
  have hid := detBinaryJoint.mutualInfoXY_sub_predInfo detBinaryMSSEncoder
  rw [← detBinaryJoint.expectedDistortion_eq_condMutualInfoXYgivenW detBinaryMSSEncoder,
    detBinaryJoint_expectedDistortion_mss, detBinaryJoint_mutualInfoXY] at hid
  refine ⟨by linarith, ?_⟩
  rw [detBinaryJoint_rate_mss]
  linarith

/-- Conditional latent entropy $H(W^*|Y) = 0$ in Example 3. -/
@[simp]
theorem detBinaryJoint_condEntropyWY_mss :
    detBinaryJoint.condEntropyWY detBinaryMSSEncoder = 0 := by
  rw [JointDist.condEntropyWY_def, neg_eq_zero]
  refine Finset.sum_eq_zero fun y _ ↦ Finset.sum_eq_zero fun w _ ↦ ?_
  rw [detBinaryJoint_jointWY_mss, detBinaryJoint_classCondW_mss]
  split_ifs <;> simp

/-- Excess conditional rate $I(X; W^*|Y) = 0$ in Example 3. -/
@[simp]
theorem detBinaryJoint_condRateXWgivenY_mss :
    detBinaryJoint.condRateXWgivenY detBinaryMSSEncoder = 0 := by
  rw [JointDist.condRateXWgivenY_def, detBinaryJoint_condEntropyWY_mss,
    detBinaryMSSEncoder_def, detBinaryJoint.condEntropyWX_ofFun, sub_self]

/-- Quantitative contrast between Example 3 (deterministic) and Example 2 (noisy binary):
$H_{\mathrm{det}}(W^*|Y) = 0 < H_{\mathrm{noisy}}(W^*|Y)$ and
$I_{\mathrm{noisy}}(X;Y) < I_{\mathrm{det}}(X;Y)$. -/
theorem detBinary_vs_binary_contrast :
    detBinaryJoint.condEntropyWY detBinaryMSSEncoder <
        binaryJoint.condEntropyWY binaryMSSEncoder ∧
      binaryJoint.mutualInfoXY < detBinaryJoint.mutualInfoXY := by
  rw [detBinaryJoint_condEntropyWY_mss, detBinaryJoint_mutualInfoXY, ← binaryJoint_rate_mss]
  exact ⟨binaryJoint_condEntropyWY_mss_pos, binaryJoint_mutualInfoXY_lt_rate_mss⟩

/-- Extended KL distortion $d(x, w)$ for `detBinaryMSSEncoder` in Example 3:
`0` when `w = detBinaryMSSMap x`, and `⊤` otherwise. -/
theorem detBinaryJoint_eklDistortion_mss (x : Fin 4) (w : Fin 2) :
    detBinaryJoint.eklDistortion detBinaryMSSEncoder x w =
      if w = detBinaryMSSMap x then 0 else ⊤ := by
  rw [JointDist.eklDistortion_def]
  split_ifs with h
  · subst h
    rw [detBinaryJoint_condY_eq_decoder_mss x]
    exact eklDivVec_self (detBinaryJoint.isProbDist_decoder detBinaryMSSEncoder
      (by rw [detBinaryJoint_margW_mss]; norm_num))
  · refine eklDivVec_of_not_supp ?_
    intro hsupp
    have h1 := hsupp (detBinaryMSSMap x) (by
      rw [detBinaryJoint_condY, detBinaryCondY_apply]
      have heq : 1 - x.val / 2 = (detBinaryMSSMap x).val := rfl
      simp [heq])
    rw [detBinaryJoint_decoder_mss, ite_eq_right_iff.mpr fun h' ↦ absurd h' h] at h1
    exact lt_irrefl (0 : ℝ) h1

/-- Self-consistent Gibbs partition function $Z(x, \beta) = 1/2$ for every $\beta \neq 0$ at
`detBinaryMSSEncoder`. -/
theorem detBinaryJoint_gibbsPartition_mss_of_ne_zero {β : ℝ} (hβ : β ≠ 0) (x : Fin 4) :
    detBinaryJoint.gibbsPartition detBinaryMSSEncoder β x = 1 / 2 := by
  rw [JointDist.gibbsPartition_def, Fin.sum_univ_two]
  fin_cases x <;>
    simp [detBinaryJoint_eklDistortion_mss, detBinaryJoint_margW_mss, detBinaryMSSMap,
      gibbsWeight_top_of_ne_zero hβ, gibbsWeight_of_ne_top β ENNReal.zero_ne_top]

/-- Hard-assignment Gibbs fixed-point non-vacuity witness:
for every $\beta \neq 0$ (in particular every $\beta > 0$), the self-consistent Gibbs update of
`detBinaryMSSEncoder` collapses to the exact deterministic encoder `detBinaryMSSEncoder`. -/
theorem detBinaryJoint_gibbsCond_mss_of_ne_zero {β : ℝ} (hβ : β ≠ 0) (x : Fin 4) (w : Fin 2) :
    detBinaryJoint.gibbsCond detBinaryMSSEncoder β x w =
      if w = detBinaryMSSMap x then 1 else 0 := by
  rw [detBinaryJoint.gibbsCond_of_margX_pos detBinaryMSSEncoder β
      (by rw [detBinaryJoint_margX]; norm_num) w,
    detBinaryJoint_margW_mss, detBinaryJoint_eklDistortion_mss,
    detBinaryJoint_gibbsPartition_mss_of_ne_zero hβ x]
  split_ifs with h
  · rw [gibbsWeight_of_ne_top β ENNReal.zero_ne_top, ENNReal.toReal_zero, mul_zero, Real.exp_zero]
    norm_num
  · rw [gibbsWeight_top_of_ne_zero hβ]; norm_num

/-- Bundled Gibbs fixed-point theorem for Example 3: for every $\beta \neq 0$ (in particular every
$\beta > 0$), `detBinaryJoint.gibbsEncoder detBinaryMSSEncoder β = detBinaryMSSEncoder`. -/
theorem detBinaryJoint_gibbsEncoder_mss_of_ne_zero {β : ℝ} (hβ : β ≠ 0) :
    detBinaryJoint.gibbsEncoder detBinaryMSSEncoder β = detBinaryMSSEncoder := by
  ext x w
  rw [JointDist.gibbsEncoder_cond, detBinaryJoint_gibbsCond_mss_of_ne_zero hβ x w,
    detBinaryMSSEncoder_def, Encoder.ofFun_cond]

/-- Contrast at $\beta = 0$: the self-consistent Gibbs partition function at `detBinaryMSSEncoder`
equals `1`, and the conditional distribution collapses to the uniform distribution `(1/2, 1/2)`. -/
theorem detBinaryJoint_gibbsCond_mss_zero (x : Fin 4) (w : Fin 2) :
    detBinaryJoint.gibbsCond detBinaryMSSEncoder 0 x w = 1 / 2 := by
  have hz : detBinaryJoint.gibbsPartition detBinaryMSSEncoder 0 x = 1 := by
    rw [JointDist.gibbsPartition_def, Fin.sum_univ_two]
    simp [detBinaryJoint_margW_mss, gibbsWeight_zero]
    norm_num
  rw [detBinaryJoint.gibbsCond_of_margX_pos detBinaryMSSEncoder 0
      (by rw [detBinaryJoint_margX]; norm_num) w,
    detBinaryJoint_margW_mss, gibbsWeight_zero, hz]
  norm_num

end Papers.arxiv_2604_27743
