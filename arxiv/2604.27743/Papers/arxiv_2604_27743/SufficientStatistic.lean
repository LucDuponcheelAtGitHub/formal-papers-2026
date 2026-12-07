module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Domb,
   "Why Self-Supervised Encoders Want to Be Normal", arXiv:2604.27743 (v2),
   https://arxiv.org/abs/2604.27743. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2604_27743.RateDistortion
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.AffineSpace.Combination
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Minimal Sufficient Statistics, Simplex Geometry, and Invariances

Formalization of Sections 3.3--3.5 of arXiv:2604.27743v2 under standard Lean axioms:

1. **Minimal Sufficient Statistic**: predictive map `JointDist.predMap`,
   predictive equivalence `JointDist.predEquiv`/`predSetoid`, canonical state space
   `JointDist.MSSState` (with canonical `Fintype`/`DecidableEq` and bijection `mssQuotEquiv` to
   `Quotient P.predSetoid`), canonical encoder `JointDist.mssEncoder`, sufficiency, identity
   decoder $p(Y|w^*) = w^*$, and minimality factorization onto `P.MSSState`.
2. **Minimum Rate**: explicit conditional mutual information
   `JointDist.condMutualInfoXWgivenMSS` $= I(X;W|W^*)$, exact chain rule
   $I(X;W) = H(W^*) + I(X;W|W^*)$, rate lower bound $H(W^*) \le I(X;W)$, exact zero-distortion
   rate $R(0) = H(W^*)$, and equality / bijective-relabeling characterizations.
3. **Hard Assignment**: zero vs. strictly positive extended KL distortion
   `\eqref{eq:kl_cases}` without support positivity, large-$\beta$ limit
   $\lim_{\beta\to\infty} p(w|x) = \mathbf{1}_{w = w_x}$, and the $\beta = 0$ trivial limit.
4. **Simplex Dimensionality**: `simplexTangentSubmodule K` and
   `simplexHyperplane K` of dimension $K - 1$, affine span equality for `probSimplex K`,
   bound $\dim(\mathrm{aff}(\{p(Y|x)\})) \le K - 1$, and bijection `probSimplexEquivReduced`.
5. **Geometric Interpretation and Gauge Freedom**: barycenter decoder $p(Y|w) \in
\mathrm{conv}\{p(Y|x)\}$,
   linear readout $e_y^\top w$, trivial endpoint at $\varepsilon = I(X;Y)$, gauge-reindexing
   invariance and $e_y^\top \circ r^{-1}$ decoder, latent merging, and Gibbs factorization.
6. **Nuisance & Group-Action Invariances**: invariance of $W^*$,
   `P.mssEncoder`, and the Gibbs encoder under prediction-preserving maps and group actions,
   factoring through `MulAction.orbitRel.Quotient G X`.

## Source correspondence

* `\label{thm:mss}`, `\label{eq:mss}` ->
  `JointDist.predMap`, `JointDist.predEquiv`, `JointDist.predSetoid`, `JointDist.MSSState`,
  `JointDist.mssClass`, `JointDist.mssQuotEquiv`, `JointDist.IsMinimalSufficientMap`,
  `JointDist.mssEncoder`, `JointDist.IsSufficient`, `JointDist.decoder_mssEncoder_eq_val`,
  `JointDist.expectedDistortion_mssEncoder`, `JointDist.condMutualInfoXYgivenW_mssEncoder`,
  `JointDist.predInfo_mssEncoder`, `JointDist.decoder_eq_condY_of_isSufficient`,
  `JointDist.isSufficient_iff_decoder_eq_condY`, `JointDist.exists_factor_mssClass_of_isSufficient`
* `\label{cor:min_rate}` ->
  `JointDist.jointMSSW`, `JointDist.condWGivenMSS`, `JointDist.condEntropyWGivenMSS`,
  `JointDist.condMutualInfoXWgivenMSS`, `JointDist.condMutualInfoXWgivenMSS_nonneg`,
  `JointDist.rate_mssEncoder_eq_entropyW`, `JointDist.rate_eq_entropyW_mss_add_condMutualInfo`,
  `JointDist.entropyW_mss_le_rate_of_isSufficient`,
  `JointDist.rateDistortionFun_zero_eq_entropyW_mss`,
  `JointDist.rate_eq_entropyW_mss_iff_condMutualInfo_eq_zero`,
  `JointDist.isSufficient_and_rate_ofFun_eq_entropyW_mss_iff`
* `\label{cor:hard}`, `\label{eq:kl_cases}` ->
  `JointDist.eklDistortion_mssEncoder_self`, `JointDist.eklDistortion_mssEncoder_pos`,
  `JointDist.tendsto_gibbsCond_atTop`, `JointDist.tendsto_gibbsCond_mssEncoder_atTop`,
  `JointDist.gibbsCond_zero`
* `\label{thm:dim}` ->
  `simplexTangentSubmodule`, `finrank_simplexTangentSubmodule`, `simplexHyperplane`,
  `finrank_direction_simplexHyperplane`, `affineSpan_probSimplex_eq_simplexHyperplane`,
  `finrank_direction_affineSpan_probSimplex`, `JointDist.finrank_direction_affineSpan_condY_le`,
  `reducedSimplex`, `probSimplexEquivReduced`
* `\label{sec:geometric}`,
  `\label{rem:gauge_decoder}` ->
  `canonicalVertex`, `sum_canonicalVertex_mul`, `JointDist.decoder_eq_sum_posteriorX_smul_condY`,
  `JointDist.decoder_mem_convexHull_range_condY`, `JointDist.decoder_trivial`,
  `JointDist.expectedDistortion_reindex`, `JointDist.decoder_mssEncoder_reindex`,
  `JointDist.expectedDistortion_le_expectedDistortion_map`,
  `JointDist.expectedDistortion_map_eq_of_decoder_factors`,
  `JointDist.exists_gibbsCond_factor_mssClass`
* `\label{prop:invariance}`, `\label{eq:invariance_cond}` ->
  `JointDist.condY_comp_eq`, `JointDist.mssClass_comp_eq`, `JointDist.mssEncoder_comp_eq`,
  `JointDist.eklDistortion_comp_eq`, `JointDist.gibbsCond_comp_eq`,
  `JointDist.mssClass_smul_eq`, `JointDist.mssClass_eq_on_orbit`,
  `JointDist.gibbsCond_smul_eq`, `JointDist.mssClassOrbitQuot`, `JointDist.gibbsCondOrbitQuot`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_27743

open scoped BigOperators ENNReal
open ProbabilityTheory InformationTheory

/-! ### 1. Minimal Sufficient Statistic: Zero-Distortion Case -/

namespace JointDist

section MinimalSufficientStatistic

variable {X Y W W' : Type*} [Fintype X] [Fintype Y]

/-- The canonical predictive map $f^*(x) = p(Y|x)$ (`\label{thm:mss}`, `\eqref{eq:mss}`). -/
noncomputable def predMap (P : JointDist X Y) (x : X) : Y → ℝ := P.condY x

/-- Unfolding formula for `JointDist.predMap`. -/
theorem predMap_def (P : JointDist X Y) (x : X) : P.predMap x = P.condY x := by rfl

@[simp, grind =]
theorem predMap_apply (P : JointDist X Y) (x : X) (y : Y) : P.predMap x y = P.condY x y := by rfl

/-- When $Y = \mathrm{Fin}\,K$ and $p(x) > 0$, $f^*(x) \in \mathcal{P}_K$. -/
theorem predMap_mem_probSimplex {K : ℕ} (P : JointDist X (Fin K)) {x : X} (hx : 0 < P.margX x) :
    P.predMap x ∈ probSimplex K :=
  mem_probSimplex_iff.mpr (P.isProbDist_condY hx)

/-- Predictive equivalence $x_1 \sim x_2 \iff p(Y|x_1) = p(Y|x_2)$ (`\eqref{eq:equiv}`). -/
def predEquiv (P : JointDist X Y) (x₁ x₂ : X) : Prop := P.condY x₁ = P.condY x₂

/-- Unfolding formula for `JointDist.predEquiv`. -/
theorem predEquiv_def (P : JointDist X Y) (x₁ x₂ : X) :
    P.predEquiv x₁ x₂ = (P.condY x₁ = P.condY x₂) := by rfl

@[simp, grind =]
theorem predEquiv_iff (P : JointDist X Y) (x₁ x₂ : X) :
    P.predEquiv x₁ x₂ ↔ P.condY x₁ = P.condY x₂ := Iff.rfl

/-- `predEquiv` is an equivalence relation on `X`. -/
theorem equivalence_predEquiv (P : JointDist X Y) : Equivalence P.predEquiv :=
  ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Setoid on `X` induced by predictive equivalence (`\eqref{eq:equiv}`). -/
def predSetoid (P : JointDist X Y) : Setoid X := ⟨P.predEquiv, P.equivalence_predEquiv⟩

/-- Unfolding formula for `JointDist.predSetoid`. -/
theorem predSetoid_def (P : JointDist X Y) :
    P.predSetoid = ⟨P.predEquiv, P.equivalence_predEquiv⟩ := by rfl

@[simp]
theorem predSetoid_r (P : JointDist X Y) (x₁ x₂ : X) :
    P.predSetoid.r x₁ x₂ ↔ P.condY x₁ = P.condY x₂ := Iff.rfl

/-- Canonical state space of the minimal sufficient statistic $W^* = f^*(X) = p(Y|X)$: the image
of $x \mapsto p(Y|x)$ (`\label{thm:mss}`, `\eqref{eq:mss}`). -/
@[ext]
structure MSSState (P : JointDist X Y) where
  /-- Predictive distribution $q = p(Y|x) : Y \to \mathbb{R}$. -/
  val : Y → ℝ
  /-- Witness that `val` is realized by some input $x \in X$. -/
  mem : ∃ x : X, P.condY x = val

/-- Canonical projection $f^* : X \to P.\mathrm{MSSState}$ (`\label{thm:mss}`, `\eqref{eq:mss}`). -/
noncomputable def mssClass (P : JointDist X Y) (x : X) : P.MSSState := ⟨P.condY x, ⟨x, rfl⟩⟩

/-- Unfolding formula for `JointDist.mssClass`. -/
theorem mssClass_def (P : JointDist X Y) (x : X) :
    P.mssClass x = ⟨P.condY x, ⟨x, rfl⟩⟩ := by rfl

@[simp, grind =]
theorem mssClass_val (P : JointDist X Y) (x : X) : (P.mssClass x).val = P.condY x := by rfl

@[simp, grind =]
theorem mssClass_eq_iff (P : JointDist X Y) (x₁ x₂ : X) :
    P.mssClass x₁ = P.mssClass x₂ ↔ P.condY x₁ = P.condY x₂ :=
  ⟨fun h ↦ congrArg MSSState.val h, fun h ↦ MSSState.ext h⟩

/-- The canonical projection `P.mssClass` onto `P.MSSState` is surjective. -/
theorem mssClass_surjective (P : JointDist X Y) : Function.Surjective P.mssClass :=
  fun w ↦ let ⟨x, hx⟩ := w.mem; ⟨x, MSSState.ext hx⟩

/-- `P.MSSState` is finite as the surjective image of finite `X`. -/
noncomputable instance instFintypeMSSState (P : JointDist X Y) : Fintype P.MSSState :=
  have : Finite P.MSSState := Finite.of_surjective P.mssClass P.mssClass_surjective
  Fintype.ofFinite P.MSSState

/-- Classical decidable equality on `P.MSSState`. -/
noncomputable instance instDecidableEqMSSState (P : JointDist X Y) : DecidableEq P.MSSState :=
  Classical.decEq P.MSSState

/-- Canonical bijection between `Quotient P.predSetoid` (`\eqref{eq:equiv}`) and `P.MSSState`
(`\eqref{eq:mss}`). -/
noncomputable def mssQuotEquiv (P : JointDist X Y) : Quotient P.predSetoid ≃ P.MSSState where
  toFun := Quotient.lift P.mssClass (fun _ _ h ↦ (P.mssClass_eq_iff _ _).mpr h)
  invFun w := Quotient.mk P.predSetoid (Classical.choose w.mem)
  left_inv q := by
    induction q using Quotient.inductionOn with
    | h x => exact Quotient.sound (Classical.choose_spec (P.mssClass x).mem)
  right_inv w := MSSState.ext (Classical.choose_spec w.mem)

@[simp, grind =]
theorem mssQuotEquiv_mk (P : JointDist X Y) (x : X) :
    P.mssQuotEquiv (Quotient.mk P.predSetoid x) = P.mssClass x := by rfl

/-- A map $f : X \to W$ is a minimal sufficient statistic representation if its fibers match the
level sets of $x \mapsto p(Y|x)$ (`\label{thm:mss}`, `\eqref{eq:equiv}`). -/
def IsMinimalSufficientMap (P : JointDist X Y) (f : X → W) : Prop :=
  ∀ x₁ x₂, f x₁ = f x₂ ↔ P.condY x₁ = P.condY x₂

/-- Unfolding formula for `JointDist.IsMinimalSufficientMap`. -/
theorem isMinimalSufficientMap_def (P : JointDist X Y) (f : X → W) :
    P.IsMinimalSufficientMap f = (∀ x₁ x₂, f x₁ = f x₂ ↔ P.condY x₁ = P.condY x₂) := by rfl

@[simp, grind =]
theorem isMinimalSufficientMap_iff (P : JointDist X Y) (f : X → W) :
    P.IsMinimalSufficientMap f ↔ ∀ x₁ x₂, f x₁ = f x₂ ↔ P.condY x₁ = P.condY x₂ := Iff.rfl

/-- `P.mssClass` is a minimal sufficient statistic map. -/
theorem isMinimalSufficientMap_mssClass (P : JointDist X Y) :
    P.IsMinimalSufficientMap P.mssClass := P.mssClass_eq_iff

/-- Canonical minimal sufficient statistic encoder $W^* = f^*(X)$. -/
noncomputable def mssEncoder (P : JointDist X Y) : Encoder X P.MSSState :=
  Encoder.ofFun P.mssClass

/-- Unfolding formula for `JointDist.mssEncoder`. -/
theorem mssEncoder_def (P : JointDist X Y) : P.mssEncoder = Encoder.ofFun P.mssClass := by rfl

@[simp, grind =]
theorem mssEncoder_cond (P : JointDist X Y) (x : X) (w : P.MSSState) :
    P.mssEncoder.cond x w = if w = P.mssClass x then 1 else 0 := by
  rw [mssEncoder_def, Encoder.ofFun_cond]

/-- An encoder `E` is sufficient for $Y$ when $\mathbb{E}[d(X,W)] = 0$. -/
def IsSufficient [Fintype W] (P : JointDist X Y) (E : Encoder X W) : Prop :=
  P.expectedDistortion E = 0

/-- Unfolding formula for `JointDist.IsSufficient`. -/
theorem isSufficient_def [Fintype W] (P : JointDist X Y) (E : Encoder X W) :
    P.IsSufficient E = (P.expectedDistortion E = 0) := by rfl

/-- Sufficiency is equivalent to $I(X;Y|W) = 0$. -/
theorem isSufficient_iff_condMutualInfo_eq_zero [Fintype W] (P : JointDist X Y)
    (E : Encoder X W) : P.IsSufficient E ↔ P.condMutualInfoXYgivenW E = 0 := by
  rw [isSufficient_def, P.expectedDistortion_eq_condMutualInfoXYgivenW E]

/-- Sufficiency is equivalent to $I(W;Y) = I(X;Y)$. -/
theorem isSufficient_iff_predInfo_eq [Fintype W] (P : JointDist X Y) (E : Encoder X W) :
    P.IsSufficient E ↔ P.predInfo E = P.mutualInfoXY := by
  rw [P.isSufficient_iff_condMutualInfo_eq_zero E, ← P.mutualInfoXY_sub_predInfo E, sub_eq_zero,
    eq_comm]

private lemma exists_jointXW_pos_of_margW_pos [Fintype W] (P : JointDist X Y) (E : Encoder X W)
    {w : W} (hw : 0 < P.margW E w) : ∃ x : X, 0 < P.jointXW E x w := by
  by_contra! hle
  have h0 : P.margW E w = 0 := by
    rw [← P.sum_jointXW_left E w]
    exact Finset.sum_eq_zero (fun x _ ↦ le_antisymm (hle x) (P.jointXW_nonneg E x w))
  linarith

/-- For any deterministic encoder `Encoder.ofFun f`, `P.margX x` is at most
`P.margW (Encoder.ofFun f) (f x)`. -/
theorem margX_le_margW_ofFun [Fintype W] [DecidableEq W] (P : JointDist X Y) (f : X → W) (x : X) :
    P.margX x ≤ P.margW (Encoder.ofFun f) (f x) := by
  have hxw : P.margX x = P.jointXW (Encoder.ofFun f) x (f x) := by simp [jointXW_def]
  rw [hxw]
  exact P.jointXW_le_margW (Encoder.ofFun f) x (f x)

/-- If $f : X \to W$ is constant on predictive level sets, the Bayes decoder of `Encoder.ofFun f`
recovers $p(Y|x)$ at $w = f(x)$ whenever $p(x) > 0$. -/
theorem decoder_ofFun_eq_condY [Fintype W] [DecidableEq W] (P : JointDist X Y) {f : X → W}
    (hf : ∀ x₁ x₂, f x₁ = f x₂ → P.condY x₁ = P.condY x₂) {x : X} (hx : 0 < P.margX x) :
    P.decoder (Encoder.ofFun f) (f x) = P.condY x := by
  have hmw : 0 < P.margW (Encoder.ofFun f) (f x) := lt_of_lt_of_le hx (P.margX_le_margW_ofFun f x)
  funext y
  rw [decoder_def]
  have hjoint :
      P.jointWY (Encoder.ofFun f) (f x) y = P.margW (Encoder.ofFun f) (f x) * P.condY x y := by
    rw [jointWY_def, margW_def, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun x' _ ↦ ?_)
    rw [Encoder.ofFun_cond]
    split_ifs with hfx
    · rw [← P.margX_mul_condY x' y, ← hf x x' hfx, mul_one, mul_one]
    · ring
  rw [hjoint, mul_div_cancel_left₀ _ (ne_of_gt hmw)]

/-- On the canonical state space, the Bayes decoder of `P.mssEncoder` is the identity map
$p(Y|w^*) = w^*$ on the support of $p(w^*)$. -/
theorem decoder_mssEncoder_eq_val (P : JointDist X Y) {w : P.MSSState}
    (hw : 0 < P.margW P.mssEncoder w) : P.decoder P.mssEncoder w = w.val := by
  obtain ⟨x, hx⟩ := P.exists_jointXW_pos_of_margW_pos P.mssEncoder hw
  obtain ⟨hx_pos, hc_pos, _⟩ := P.margX_pos_and_cond_pos_of_jointXW_pos P.mssEncoder hx
  have hw_eq : w = P.mssClass x := by
    rw [mssEncoder_cond] at hc_pos
    by_contra hne
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne] at hc_pos
    exact lt_irrefl 0 hc_pos
  subst hw_eq
  rw [mssEncoder_def, P.decoder_ofFun_eq_condY (fun _ _ h ↦ (P.mssClass_eq_iff _ _).mp h) hx_pos,
    mssClass_val]

/-- Any deterministic encoder constant on predictive level sets has zero expected KL distortion. -/
theorem expectedDistortion_ofFun_eq_zero [Fintype W] [DecidableEq W] (P : JointDist X Y)
    {f : X → W} (hf : ∀ x₁ x₂, f x₁ = f x₂ → P.condY x₁ = P.condY x₂) :
    P.expectedDistortion (Encoder.ofFun f) = 0 := by
  rw [expectedDistortion_def]
  refine Finset.sum_eq_zero (fun x _ ↦ Finset.sum_eq_zero (fun w _ ↦ ?_))
  by_cases hm : P.margX x = 0
  · rw [jointXW_def, hm, zero_mul, zero_mul]
  · have hx_pos : 0 < P.margX x := lt_of_le_of_ne (P.margX_nonneg x) (Ne.symm hm)
    rw [jointXW_def, Encoder.ofFun_cond]
    split_ifs with hw
    · subst hw
      rw [klDistortion_def, P.decoder_ofFun_eq_condY hf hx_pos, discreteKLDiv_self, mul_zero]
    · ring

/-- Any deterministic encoder constant on predictive level sets has $I(X;Y|W) = 0$. -/
theorem condMutualInfoXYgivenW_ofFun_eq_zero [Fintype W] [DecidableEq W] (P : JointDist X Y)
    {f : X → W} (hf : ∀ x₁ x₂, f x₁ = f x₂ → P.condY x₁ = P.condY x₂) :
    P.condMutualInfoXYgivenW (Encoder.ofFun f) = 0 := by
  rw [← P.expectedDistortion_eq_condMutualInfoXYgivenW]
  exact P.expectedDistortion_ofFun_eq_zero hf

/-- Any deterministic encoder constant on predictive level sets preserves $I(W;Y) = I(X;Y)$. -/
theorem predInfo_ofFun_eq_mutualInfoXY [Fintype W] [DecidableEq W] (P : JointDist X Y)
    {f : X → W} (hf : ∀ x₁ x₂, f x₁ = f x₂ → P.condY x₁ = P.condY x₂) :
    P.predInfo (Encoder.ofFun f) = P.mutualInfoXY :=
  (P.isSufficient_iff_predInfo_eq (Encoder.ofFun f)).mp (P.expectedDistortion_ofFun_eq_zero hf)

/-- `P.mssEncoder` is deterministic, so $H(W^*|X) = 0$. -/
@[simp, grind =]
theorem condEntropyWX_mssEncoder (P : JointDist X Y) : P.condEntropyWX P.mssEncoder = 0 :=
  P.condEntropyWX_ofFun P.mssClass

/-- For `P.mssEncoder`, the rate equals the latent entropy $I(X;W^*) = H(W^*)$. -/
@[simp, grind =]
theorem rate_mssEncoder_eq_entropyW (P : JointDist X Y) :
    P.rate P.mssEncoder = P.entropyW P.mssEncoder :=
  P.rate_ofFun P.mssClass

/-- `P.mssEncoder` has zero expected KL distortion. -/
@[simp, grind =]
theorem expectedDistortion_mssEncoder (P : JointDist X Y) :
    P.expectedDistortion P.mssEncoder = 0 :=
  P.expectedDistortion_ofFun_eq_zero (fun _ _ h ↦ (P.mssClass_eq_iff _ _).mp h)

/-- `P.mssEncoder` is sufficient for $Y$. -/
theorem isSufficient_mssEncoder (P : JointDist X Y) : P.IsSufficient P.mssEncoder :=
  P.expectedDistortion_mssEncoder

/-- `P.mssEncoder` satisfies $I(X;Y|W^*) = 0$. -/
@[simp, grind =]
theorem condMutualInfoXYgivenW_mssEncoder (P : JointDist X Y) :
    P.condMutualInfoXYgivenW P.mssEncoder = 0 :=
  P.condMutualInfoXYgivenW_ofFun_eq_zero (fun _ _ h ↦ (P.mssClass_eq_iff _ _).mp h)

/-- `P.mssEncoder` preserves full predictive information $I(W^*;Y) = I(X;Y)$. -/
@[simp, grind =]
theorem predInfo_mssEncoder (P : JointDist X Y) : P.predInfo P.mssEncoder = P.mutualInfoXY :=
  P.predInfo_ofFun_eq_mutualInfoXY (fun _ _ h ↦ (P.mssClass_eq_iff _ _).mp h)

/-- Minimality: for any sufficient encoder `E`, $p(Y|w) = p(Y|x)$ whenever
$p(x,w) > 0$. -/
theorem decoder_eq_condY_of_isSufficient [Fintype W] (P : JointDist X Y) (E : Encoder X W)
    (h : P.IsSufficient E) {x : X} {w : W} (hpos : 0 < P.jointXW E x w) :
    P.decoder E w = P.condY x := by
  have hexp : P.expectedDistortion E = 0 := h
  rw [expectedDistortion_def] at hexp
  have hterm : ∀ x' w', 0 ≤ P.jointXW E x' w' * P.klDistortion E x' w' := fun x' w' ↦ by
    by_cases h0 : P.jointXW E x' w' = 0
    · simp [h0]
    · have hp : 0 < P.jointXW E x' w' := lt_of_le_of_ne (P.jointXW_nonneg E x' w') (Ne.symm h0)
      exact mul_nonneg (le_of_lt hp) (P.klDistortion_nonneg E x' w' hp)
  have hx_sum : ∑ w' : W, P.jointXW E x w' * P.klDistortion E x w' = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun x' _ ↦ Finset.sum_nonneg (fun w' _ ↦ hterm x' w'))).mp
      hexp x (Finset.mem_univ x)
  have hxw : P.jointXW E x w * P.klDistortion E x w = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun w' _ ↦ hterm x w')).mp hx_sum w (Finset.mem_univ w)
  have hkl : P.klDistortion E x w = 0 := (mul_eq_zero.mp hxw).resolve_left (ne_of_gt hpos)
  exact ((P.klDistortion_eq_zero_iff E x w hpos).mp hkl).symm

/-- Exact sufficiency characterization: `P.IsSufficient E` holds if and only if $p(Y|w) = p(Y|x)$
for every $(x,w)$ with $p(x,w) > 0$. -/
theorem isSufficient_iff_decoder_eq_condY [Fintype W] (P : JointDist X Y) (E : Encoder X W) :
    P.IsSufficient E ↔ ∀ x w, 0 < P.jointXW E x w → P.decoder E w = P.condY x := by
  refine ⟨fun h x w hp ↦ P.decoder_eq_condY_of_isSufficient E h hp, fun hdec ↦ ?_⟩
  rw [isSufficient_def, expectedDistortion_def]
  refine Finset.sum_eq_zero (fun x _ ↦ Finset.sum_eq_zero (fun w _ ↦ ?_))
  by_cases h0 : P.jointXW E x w = 0
  · simp [h0]
  · have hp : 0 < P.jointXW E x w := lt_of_le_of_ne (P.jointXW_nonneg E x w) (Ne.symm h0)
    rw [klDistortion_def, hdec x w hp, discreteKLDiv_self, mul_zero]

/-- Minimality factorization: every sufficient encoder `E` admits a
deterministic map $g : W \to P.\mathrm{MSSState}$ agreeing with the self-consistent decoder on
$\{w : p(w) > 0\}$ and satisfying $g(w) = f^*(x)$ whenever $p(x,w) > 0$. -/
theorem exists_factor_mssClass_of_isSufficient [Fintype W] (P : JointDist X Y) (E : Encoder X W)
    (h : P.IsSufficient E) :
    ∃ g : W → P.MSSState,
      (∀ x w, 0 < P.jointXW E x w → g w = P.mssClass x) ∧
        (∀ w, 0 < P.margW E w → (g w).val = P.decoder E w) := by
  classical
  obtain ⟨x₀, _⟩ := P.isProbDist_margX.exists_pos
  have hmem : ∀ w : W, 0 < P.margW E w → ∃ x : X, P.condY x = P.decoder E w := fun w hw ↦
    let ⟨x, hx⟩ := P.exists_jointXW_pos_of_margW_pos E hw
    ⟨x, (P.decoder_eq_condY_of_isSufficient E h hx).symm⟩
  refine ⟨fun w ↦ if hw : 0 < P.margW E w then ⟨P.decoder E w, hmem w hw⟩ else P.mssClass x₀,
    ?_, ?_⟩
  · intro x w hpos
    have hw : 0 < P.margW E w := lt_of_lt_of_le hpos (P.jointXW_le_margW E x w)
    dsimp only
    split_ifs
    exact MSSState.ext (P.decoder_eq_condY_of_isSufficient E h hpos)
  · intro w hw
    dsimp only
    split_ifs
    rfl

/-- General minimality factorization onto any minimal sufficient statistic map `f : X → W'`. -/
theorem exists_factor_of_isSufficient [Fintype W] (P : JointDist X Y) (E : Encoder X W)
    (h : P.IsSufficient E) {f : X → W'} (hf : P.IsMinimalSufficientMap f) :
    ∃ g : W → W', ∀ x w, 0 < P.jointXW E x w → g w = f x := by
  obtain ⟨x₀, _⟩ := P.isProbDist_margX.exists_pos
  have hex : ∀ w : W, ∃ y : W', ∀ x : X, 0 < P.jointXW E x w → y = f x := fun w ↦ by
    by_cases hw : ∃ x : X, 0 < P.jointXW E x w
    · obtain ⟨x₁, hx₁⟩ := hw
      refine ⟨f x₁, fun x hx ↦ (hf x₁ x).mpr ?_⟩
      exact (P.decoder_eq_condY_of_isSufficient E h hx₁).symm.trans
        (P.decoder_eq_condY_of_isSufficient E h hx)
    · push Not at hw
      exact ⟨f x₀, fun x hx ↦ False.elim (lt_irrefl 0 (lt_of_lt_of_le hx (hw x)))⟩
  exact ⟨fun w ↦ Classical.choose (hex w), fun x w hpos ↦ Classical.choose_spec (hex w) x hpos⟩

end MinimalSufficientStatistic

/-! ### 2. Minimum Rate and Excess Conditional Mutual Information -/

section MinimumRate

variable {X Y W : Type*} [Fintype X] [Fintype Y] [Fintype W]

/-- Joint probability $p(w^*, w) = \sum_{x : f^*(x) = w^*} p(x, w)$. -/
noncomputable def jointMSSW (P : JointDist X Y) (E : Encoder X W) (wStar : P.MSSState)
    (w : W) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x ↦ P.mssClass x = wStar), P.jointXW E x w

/-- Unfolding formula for `JointDist.jointMSSW`. -/
theorem jointMSSW_def (P : JointDist X Y) (E : Encoder X W) (wStar : P.MSSState) (w : W) :
    P.jointMSSW E wStar w =
      ∑ x ∈ Finset.univ.filter (fun x ↦ P.mssClass x = wStar), P.jointXW E x w := by rfl

/-- The joint probability $p(w^*, w)$ is non-negative. -/
theorem jointMSSW_nonneg (P : JointDist X Y) (E : Encoder X W) (wStar : P.MSSState) (w : W) :
    0 ≤ P.jointMSSW E wStar w :=
  Finset.sum_nonneg (fun x _ ↦ P.jointXW_nonneg E x w)

/-- Summing $p(w^*, w)$ over $w$ yields $p(w^*)$. -/
@[simp, grind =]
theorem sum_jointMSSW_right (P : JointDist X Y) (E : Encoder X W) (wStar : P.MSSState) :
    ∑ w : W, P.jointMSSW E wStar w = P.margW P.mssEncoder wStar := by
  simp only [jointMSSW_def, margW_def, mssEncoder_cond]
  rw [Finset.sum_comm]
  simp_rw [P.sum_jointXW_right E]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun x _ ↦ ?_)
  by_cases h : P.mssClass x = wStar
  · simp [h]
  · simp [h, Ne.symm h]

/-- Summing $p(w^*, w)$ over $w^*$ yields $p(w)$. -/
@[simp]
theorem sum_jointMSSW_left (P : JointDist X Y) (E : Encoder X W) (w : W) :
    ∑ wStar : P.MSSState, P.jointMSSW E wStar w = P.margW E w := by
  simp only [jointMSSW_def]
  rw [Finset.sum_fiberwise_of_maps_to (fun x _ ↦ Finset.mem_univ (P.mssClass x))]
  exact P.sum_jointXW_left E w

/-- Each $p(x, w)$ is at most $p(f^*(x), w)$. -/
theorem jointXW_le_jointMSSW (P : JointDist X Y) (E : Encoder X W) (x : X) (w : W) :
    P.jointXW E x w ≤ P.jointMSSW E (P.mssClass x) w := by
  rw [jointMSSW_def]
  exact Finset.single_le_sum (fun x' _ ↦ P.jointXW_nonneg E x' w)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩)

/-- Each $p(w^*, w)$ is at most $p(w^*)$. -/
theorem jointMSSW_le_margW_mss (P : JointDist X Y) (E : Encoder X W) (wStar : P.MSSState) (w : W) :
    P.jointMSSW E wStar w ≤ P.margW P.mssEncoder wStar := by
  rw [← P.sum_jointMSSW_right E wStar]
  exact Finset.single_le_sum (fun w' _ ↦ P.jointMSSW_nonneg E wStar w') (Finset.mem_univ w)

/-- Conditional distribution $p(w|w^*) = p(w^*, w) / p(w^*)$. -/
noncomputable def condWGivenMSS (P : JointDist X Y) (E : Encoder X W) (wStar : P.MSSState)
    (w : W) : ℝ :=
  P.jointMSSW E wStar w / P.margW P.mssEncoder wStar

/-- Unfolding formula for `JointDist.condWGivenMSS`. -/
theorem condWGivenMSS_def (P : JointDist X Y) (E : Encoder X W) (wStar : P.MSSState) (w : W) :
    P.condWGivenMSS E wStar w = P.jointMSSW E wStar w / P.margW P.mssEncoder wStar := by rfl

/-- The conditional probability $p(w|w^*)$ is non-negative. -/
theorem condWGivenMSS_nonneg (P : JointDist X Y) (E : Encoder X W) (wStar : P.MSSState) (w : W) :
    0 ≤ P.condWGivenMSS E wStar w :=
  div_nonneg (P.jointMSSW_nonneg E wStar w) (P.margW_nonneg P.mssEncoder wStar)

/-- Whenever $p(w^*) > 0$, $p(\cdot | w^*)$ is a probability distribution on `W`. -/
theorem isProbDist_condWGivenMSS (P : JointDist X Y) (E : Encoder X W) {wStar : P.MSSState}
    (hw : 0 < P.margW P.mssEncoder wStar) : IsProbDist (P.condWGivenMSS E wStar) := by
  refine ⟨P.condWGivenMSS_nonneg E wStar, ?_⟩
  simp only [condWGivenMSS_def, div_eq_mul_inv, ← Finset.sum_mul, P.sum_jointMSSW_right E wStar]
  exact mul_inv_cancel₀ (ne_of_gt hw)

private lemma condWGivenMSS_pos_of_cond_ne_zero (P : JointDist X Y) (E : Encoder X W) {x : X}
    (hx : 0 < P.margX x) {w : W} (hw : E.cond x w ≠ 0) :
    0 < P.condWGivenMSS E (P.mssClass x) w := by
  have hc : 0 < E.cond x w := lt_of_le_of_ne (E.nonneg x w) (Ne.symm hw)
  have hj : 0 < P.jointXW E x w := by rw [jointXW_def]; exact mul_pos hx hc
  have hm : 0 < P.margW P.mssEncoder (P.mssClass x) :=
    lt_of_lt_of_le hx (P.margX_le_margW_ofFun P.mssClass x)
  rw [condWGivenMSS_def]
  exact div_pos (lt_of_lt_of_le hj (P.jointXW_le_jointMSSW E x w)) hm

/-- Conditional entropy $H(W|W^*) = -\sum_{w^*, w} p(w^*, w) \log p(w|w^*)$. -/
noncomputable def condEntropyWGivenMSS (P : JointDist X Y) (E : Encoder X W) : ℝ :=
  -∑ wStar : P.MSSState, ∑ w : W, P.jointMSSW E wStar w * Real.log (P.condWGivenMSS E wStar w)

/-- Unfolding formula for `JointDist.condEntropyWGivenMSS`. -/
theorem condEntropyWGivenMSS_def (P : JointDist X Y) (E : Encoder X W) :
    P.condEntropyWGivenMSS E =
      -∑ wStar : P.MSSState, ∑ w : W,
        P.jointMSSW E wStar w * Real.log (P.condWGivenMSS E wStar w) := by rfl

/-- Conditional mutual information $I(X;W|W^*) = H(W|W^*) - H(W|X)$. -/
noncomputable def condMutualInfoXWgivenMSS (P : JointDist X Y) (E : Encoder X W) : ℝ :=
  P.condEntropyWGivenMSS E - P.condEntropyWX E

/-- Unfolding formula for `JointDist.condMutualInfoXWgivenMSS`. -/
theorem condMutualInfoXWgivenMSS_def (P : JointDist X Y) (E : Encoder X W) :
    P.condMutualInfoXWgivenMSS E = P.condEntropyWGivenMSS E - P.condEntropyWX E := by rfl

/-- Expected-KL decomposition $I(X;W|W^*) = \sum_x p(x) D_{\mathrm{KL}}(p(W|x) \| p(W|f^*(x)))$. -/
theorem condMutualInfoXWgivenMSS_eq_expected_klDivVec (P : JointDist X Y) (E : Encoder X W) :
    P.condMutualInfoXWgivenMSS E =
      ∑ x : X, P.margX x * discreteKLDiv (E.cond x) (P.condWGivenMSS E (P.mssClass x)) := by
  have hpt : ∀ x : X, ∀ w : W,
      P.margX x * (E.cond x w * Real.log (E.cond x w / P.condWGivenMSS E (P.mssClass x) w)) =
        P.jointXW E x w * Real.log (E.cond x w) -
          P.jointXW E x w * Real.log (P.condWGivenMSS E (P.mssClass x) w) := by
    intro x w
    rw [jointXW_def, ← mul_assoc]
    by_cases hp : P.margX x * E.cond x w = 0
    · simp [hp]
    · have hmx : 0 < P.margX x :=
        lt_of_le_of_ne (P.margX_nonneg x) (Ne.symm (left_ne_zero_of_mul hp))
      have hc : 0 < E.cond x w :=
        lt_of_le_of_ne (E.nonneg x w) (Ne.symm (right_ne_zero_of_mul hp))
      have hcw := P.condWGivenMSS_pos_of_cond_ne_zero E hmx (ne_of_gt hc)
      rw [Real.log_div (ne_of_gt hc) (ne_of_gt hcw), mul_sub]
  simp_rw [discreteKLDiv_eq_sum, Finset.mul_sum, hpt, Finset.sum_sub_distrib]
  have hsecond :
      (∑ x : X, ∑ w : W, P.jointXW E x w * Real.log (P.condWGivenMSS E (P.mssClass x) w)) =
        -P.condEntropyWGivenMSS E := by
    rw [condEntropyWGivenMSS_def, neg_neg, Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun w _ ↦ ?_)
    rw [← Finset.sum_fiberwise_of_maps_to (fun x _ ↦ Finset.mem_univ (P.mssClass x))]
    refine Finset.sum_congr rfl (fun wStar _ ↦ ?_)
    rw [jointMSSW_def, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2])
  rw [condMutualInfoXWgivenMSS_def, condEntropyWX_def, hsecond]
  ring

private lemma condMutualInfoXWgivenMSS_term_nonneg (P : JointDist X Y) (E : Encoder X W) (x : X) :
    0 ≤ P.margX x * discreteKLDiv (E.cond x) (P.condWGivenMSS E (P.mssClass x)) := by
  by_cases hx : P.margX x = 0
  · simp [hx]
  · have hx_pos : 0 < P.margX x := lt_of_le_of_ne (P.margX_nonneg x) (Ne.symm hx)
    have hm_pos : 0 < P.margW P.mssEncoder (P.mssClass x) :=
      lt_of_lt_of_le hx_pos (P.margX_le_margW_ofFun P.mssClass x)
    exact mul_nonneg (le_of_lt hx_pos) (discreteKLDiv_nonneg_of_isProbDist (E.isProbDist_cond x)
      (P.isProbDist_condWGivenMSS E hm_pos)
      (fun _ hw ↦ P.condWGivenMSS_pos_of_cond_ne_zero E hx_pos hw))

/-- The conditional mutual information $I(X;W|W^*)$ is non-negative. -/
theorem condMutualInfoXWgivenMSS_nonneg (P : JointDist X Y) (E : Encoder X W) :
    0 ≤ P.condMutualInfoXWgivenMSS E := by
  rw [P.condMutualInfoXWgivenMSS_eq_expected_klDivVec E]
  exact Finset.sum_nonneg (fun x _ ↦ P.condMutualInfoXWgivenMSS_term_nonneg E x)

/-- Chain-rule identity: every sufficient encoder `E` satisfies
$I(X;W) = H(W^*) + I(X;W|W^*)$. -/
theorem rate_eq_entropyW_mss_add_condMutualInfo (P : JointDist X Y) (E : Encoder X W)
    (h : P.IsSufficient E) :
    P.rate E = P.entropyW P.mssEncoder + P.condMutualInfoXWgivenMSS E := by
  obtain ⟨g, hg, _⟩ := P.exists_factor_mssClass_of_isSufficient E h
  have hjoint_eq : ∀ wStar : P.MSSState, ∀ w : W,
      P.jointMSSW E wStar w = if g w = wStar then P.margW E w else 0 := by
    intro wStar w
    rw [jointMSSW_def]
    split_ifs with hgw
    · rw [← P.sum_jointXW_left E w]
      refine Finset.sum_subset (Finset.filter_subset _ _) (fun x _ hnot ↦ ?_)
      rw [Finset.mem_filter] at hnot
      by_contra hne
      have hp : 0 < P.jointXW E x w := lt_of_le_of_ne (P.jointXW_nonneg E x w) (Ne.symm hne)
      exact hnot ⟨Finset.mem_univ x, (hg x w hp).symm.trans hgw⟩
    · refine Finset.sum_eq_zero (fun x hx ↦ ?_)
      rw [Finset.mem_filter] at hx
      by_contra hne
      have hp : 0 < P.jointXW E x w := lt_of_le_of_ne (P.jointXW_nonneg E x w) (Ne.symm hne)
      exact hgw ((hg x w hp).trans hx.2)
  have hmarg_mss : ∀ wStar : P.MSSState,
      P.margW P.mssEncoder wStar =
        ∑ w ∈ Finset.univ.filter (fun w ↦ g w = wStar), P.margW E w := by
    intro wStar
    rw [← P.sum_jointMSSW_right E wStar]
    simp_rw [hjoint_eq, Finset.sum_filter]
  have hcond_ent : P.condEntropyWGivenMSS E = P.entropyW E - P.entropyW P.mssEncoder := by
    rw [condEntropyWGivenMSS_def, entropyW_def, entropyW_def, shannonEntVec_def, shannonEntVec_def]
    have hsum :
        (∑ wStar : P.MSSState, ∑ w : W,
            P.jointMSSW E wStar w * Real.log (P.condWGivenMSS E wStar w)) =
          (∑ w : W, P.margW E w * Real.log (P.margW E w)) -
            (∑ wStar : P.MSSState,
              P.margW P.mssEncoder wStar * Real.log (P.margW P.mssEncoder wStar)) := by
      rw [Finset.sum_comm]
      have hinner : ∀ w : W,
          (∑ wStar : P.MSSState,
              P.jointMSSW E wStar w * Real.log (P.condWGivenMSS E wStar w)) =
            P.margW E w * Real.log (P.margW E w) -
              P.margW E w * Real.log (P.margW P.mssEncoder (g w)) := by
        intro w
        have hsing :
            (∑ wStar : P.MSSState,
                P.jointMSSW E wStar w * Real.log (P.condWGivenMSS E wStar w)) =
              P.margW E w * Real.log (P.margW E w / P.margW P.mssEncoder (g w)) := by
          rw [Finset.sum_eq_single (g w)]
          · rw [condWGivenMSS_def, hjoint_eq (g w) w, ite_eq_left_iff.mpr fun hc ↦ absurd rfl hc]
          · intro wStar _ hne
            rw [hjoint_eq wStar w, ite_eq_right_iff.mpr fun hc ↦ absurd hc hne.symm, zero_mul]
          · intro hnot; exact absurd (Finset.mem_univ (g w)) hnot
        rw [hsing]
        by_cases hw : P.margW E w = 0
        · simp [hw]
        · have hw_pos : 0 < P.margW E w := lt_of_le_of_ne (P.margW_nonneg E w) (Ne.symm hw)
          have hm_pos : 0 < P.margW P.mssEncoder (g w) := by
            rw [hmarg_mss]
            exact lt_of_lt_of_le hw_pos
              (Finset.single_le_sum (fun u _ ↦ P.margW_nonneg E u)
                (Finset.mem_filter.mpr ⟨Finset.mem_univ w, rfl⟩))
          rw [Real.log_div (ne_of_gt hw_pos) (ne_of_gt hm_pos), mul_sub]
      simp_rw [hinner, Finset.sum_sub_distrib]
      congr 1
      rw [← Finset.sum_fiberwise_of_maps_to (fun w _ ↦ Finset.mem_univ (g w))]
      refine Finset.sum_congr rfl (fun wStar _ ↦ ?_)
      conv_rhs => arg 1; rw [hmarg_mss wStar]
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun w hw ↦ by rw [(Finset.mem_filter.mp hw).2])
    rw [hsum]
    ring
  rw [rate_def, condMutualInfoXWgivenMSS_def, hcond_ent]
  ring

/-- Minimum rate: any sufficient encoder satisfies $H(W^*) \le I(X;W)$. -/
theorem entropyW_mss_le_rate_of_isSufficient (P : JointDist X Y) (E : Encoder X W)
    (h : P.IsSufficient E) : P.entropyW P.mssEncoder ≤ P.rate E := by
  linarith [P.rate_eq_entropyW_mss_add_condMutualInfo E h, P.condMutualInfoXWgivenMSS_nonneg E]

/-- Minimum rate: any sufficient encoder satisfies
$I(X;W^*) \le I(X;W)$. -/
theorem rate_mssEncoder_le_rate_of_isSufficient (P : JointDist X Y) (E : Encoder X W)
    (h : P.IsSufficient E) : P.rate P.mssEncoder ≤ P.rate E := by
  rw [P.rate_mssEncoder_eq_entropyW]
  exact P.entropyW_mss_le_rate_of_isSufficient E h

/-- Exact zero-distortion rate: $R(0) = H(W^*)$. -/
theorem rateDistortionFun_zero_eq_entropyW_mss (P : JointDist X Y) :
    P.rateDistortionFun 0 = P.entropyW P.mssEncoder := by
  apply le_antisymm
  · rw [← P.rate_mssEncoder_eq_entropyW]
    exact P.rateDistortionFun_le_rate P.mssEncoder (by simp)
  · rw [rateDistortionFun_def]
    refine le_csInf ?_ ?_
    · obtain ⟨E', _, _, hcmi⟩ := P.exists_fin_encoder_eq P.mssEncoder
      exact ⟨P.rate E', Fintype.card P.MSSState, E', by simp [hcmi], rfl⟩
    · rintro r ⟨m, E, hle, rfl⟩
      have h0 : P.condMutualInfoXYgivenW E = 0 :=
        le_antisymm hle (P.condMutualInfoXYgivenW_nonneg E)
      exact P.entropyW_mss_le_rate_of_isSufficient E
        ((P.isSufficient_iff_condMutualInfo_eq_zero E).mpr h0)

/-- Equality characterization: for sufficient `E`,
$I(X;W) = H(W^*) \iff I(X;W|W^*) = 0$. -/
theorem rate_eq_entropyW_mss_iff_condMutualInfo_eq_zero (P : JointDist X Y) (E : Encoder X W)
    (h : P.IsSufficient E) :
    P.rate E = P.entropyW P.mssEncoder ↔ P.condMutualInfoXWgivenMSS E = 0 := by
  have hchain := P.rate_eq_entropyW_mss_add_condMutualInfo E h
  constructor <;> intro heq <;> linarith

/-- Vanishing of $I(X;W|W^*)$ is equivalent to $p(W|x) = p(W|f^*(x))$ for all $x$ with
$p(x) > 0$. -/
theorem condMutualInfoXWgivenMSS_eq_zero_iff (P : JointDist X Y) (E : Encoder X W) :
    P.condMutualInfoXWgivenMSS E = 0 ↔
      ∀ x, 0 < P.margX x → E.cond x = P.condWGivenMSS E (P.mssClass x) := by
  rw [P.condMutualInfoXWgivenMSS_eq_expected_klDivVec E,
    Finset.sum_eq_zero_iff_of_nonneg (fun x _ ↦ P.condMutualInfoXWgivenMSS_term_nonneg E x)]
  constructor
  · intro hsum x hx_pos
    have h0 := (mul_eq_zero.mp (hsum x (Finset.mem_univ x))).resolve_left (ne_of_gt hx_pos)
    have hm_pos : 0 < P.margW P.mssEncoder (P.mssClass x) :=
      lt_of_lt_of_le hx_pos (P.margX_le_margW_ofFun P.mssClass x)
    exact (discreteKLDiv_eq_zero_iff (E.isProbDist_cond x)
      (P.isProbDist_condWGivenMSS E hm_pos)
      (fun _ hw ↦ P.condWGivenMSS_pos_of_cond_ne_zero E hx_pos hw)).mp h0
  · intro hcond x _
    by_cases hx : P.margX x = 0
    · simp [hx]
    · have hx_pos : 0 < P.margX x := lt_of_le_of_ne (P.margX_nonneg x) (Ne.symm hx)
      rw [hcond x hx_pos, discreteKLDiv_self, mul_zero]

/-- For a deterministic encoder `Encoder.ofFun f` on a strictly positive input marginal, attaining
sufficiency at minimum rate $H(W^*)$ is equivalent to `f` being a bijective relabeling of the
predictive equivalence classes. -/
theorem isSufficient_and_rate_ofFun_eq_entropyW_mss_iff [DecidableEq W] (P : JointDist X Y)
    (hpos : ∀ x, 0 < P.margX x) (f : X → W) :
    (P.IsSufficient (Encoder.ofFun f) ∧ P.rate (Encoder.ofFun f) = P.entropyW P.mssEncoder) ↔
      P.IsMinimalSufficientMap f := by
  constructor
  · rintro ⟨hsuff, hrate⟩ x₁ x₂
    have hcond := (P.condMutualInfoXWgivenMSS_eq_zero_iff (Encoder.ofFun f)).mp
      ((P.rate_eq_entropyW_mss_iff_condMutualInfo_eq_zero (Encoder.ofFun f) hsuff).mp hrate)
    constructor
    · intro hf
      have hj1 : 0 < P.jointXW (Encoder.ofFun f) x₁ (f x₁) := by
        simp [jointXW_def, hpos x₁]
      have hj2 : 0 < P.jointXW (Encoder.ofFun f) x₂ (f x₁) := by
        simp [jointXW_def, hf, hpos x₂]
      exact (P.decoder_eq_condY_of_isSufficient (Encoder.ofFun f) hsuff hj1).symm.trans
        (P.decoder_eq_condY_of_isSufficient (Encoder.ofFun f) hsuff hj2)
    · intro hcy
      have h12 : (Encoder.ofFun f).cond x₁ = (Encoder.ofFun f).cond x₂ := by
        rw [hcond x₁ (hpos x₁), hcond x₂ (hpos x₂), (P.mssClass_eq_iff x₁ x₂).mpr hcy]
      have heval := congrFun h12 (f x₁)
      simp only [Encoder.ofFun_cond, ↓reduceIte] at heval
      by_contra hne
      rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hne] at heval
      norm_num at heval
  · intro hmin
    have hsuff : P.IsSufficient (Encoder.ofFun f) :=
      P.expectedDistortion_ofFun_eq_zero (fun x₁ x₂ h ↦ (hmin x₁ x₂).mp h)
    refine ⟨hsuff, ?_⟩
    rw [P.rate_eq_entropyW_mss_iff_condMutualInfo_eq_zero (Encoder.ofFun f) hsuff,
      P.condMutualInfoXWgivenMSS_eq_zero_iff (Encoder.ofFun f)]
    intro x hx
    funext w
    rw [condWGivenMSS_def, jointMSSW_def]
    have hm_pos : 0 < P.margW P.mssEncoder (P.mssClass x) :=
      lt_of_lt_of_le hx (P.margX_le_margW_ofFun P.mssClass x)
    have hmw :
        P.margW P.mssEncoder (P.mssClass x) =
          ∑ x' ∈ Finset.univ.filter (fun x' ↦ P.mssClass x' = P.mssClass x), P.margX x' := by
      rw [margW_def, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun x' _ ↦ ?_)
      rw [mssEncoder_cond]
      by_cases heq : P.mssClass x' = P.mssClass x
      · simp [heq]
      · simp [heq, Ne.symm heq]
    have hnum :
        (∑ x' ∈ Finset.univ.filter (fun x' ↦ P.mssClass x' = P.mssClass x),
            P.jointXW (Encoder.ofFun f) x' w) =
          P.margW P.mssEncoder (P.mssClass x) * (Encoder.ofFun f).cond x w := by
      rw [hmw, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun x' hx' ↦ ?_)
      have hfx : f x' = f x :=
        (hmin x' x).mpr ((P.mssClass_eq_iff x' x).mp (Finset.mem_filter.mp hx').2)
      rw [jointXW_def, Encoder.ofFun_cond, Encoder.ofFun_cond, hfx]
    rw [hnum, mul_div_cancel_left₀ _ (ne_of_gt hm_pos)]

end MinimumRate

/-! ### 3. Hard Assignment in the Large-$\beta$ Limit -/

section HardAssignment

variable {X Y W : Type*} [Fintype X] [Fintype Y] [Fintype W]

/-- Extended KL distortion vanishes on the matching canonical state (`\eqref{eq:kl_cases}`). -/
theorem eklDistortion_mssEncoder_self (P : JointDist X Y) {x : X} (hx : 0 < P.margX x) :
    P.eklDistortion P.mssEncoder x (P.mssClass x) = 0 := by
  have hw : 0 < P.margW P.mssEncoder (P.mssClass x) :=
    lt_of_lt_of_le hx (P.margX_le_margW_ofFun P.mssClass x)
  rw [eklDistortion_def, P.decoder_mssEncoder_eq_val hw, mssClass_val]
  exact eklDivVec_self (P.isProbDist_condY hx)

/-- Extended KL distortion is strictly positive (possibly `⊤`) on every distinct supported
canonical state (`\eqref{eq:kl_cases}`, without support positivity). -/
theorem eklDistortion_mssEncoder_pos (P : JointDist X Y) {x : X} (hx : 0 < P.margX x)
    {w : P.MSSState} (hw : 0 < P.margW P.mssEncoder w) (hne : w ≠ P.mssClass x) :
    0 < P.eklDistortion P.mssEncoder x w := by
  rw [eklDistortion_def, P.decoder_mssEncoder_eq_val hw]
  exact eklDivVec_pos_of_ne (P.isProbDist_condY hx)
    (P.decoder_mssEncoder_eq_val hw ▸ P.isProbDist_decoder P.mssEncoder hw)
    (fun heq ↦ hne (MSSState.ext heq.symm))

private lemma gibbsWeight_zero_dist (β : ℝ) : gibbsWeight β 0 = 1 := by
  rw [gibbsWeight_of_ne_top β ENNReal.zero_ne_top, ENNReal.toReal_zero, mul_zero, Real.exp_zero]

private lemma tendsto_gibbsWeight_atTop_of_pos {d : ℝ≥0∞} (hd : 0 < d) :
    Filter.Tendsto (fun β : ℝ ↦ gibbsWeight β d) Filter.atTop (nhds 0) := by
  by_cases htop : d = ⊤
  · subst htop
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with β hβ
    exact (gibbsWeight_top_of_ne_zero (ne_of_gt hβ)).symm
  · have hd_pos : 0 < d.toReal := ENNReal.toReal_pos (ne_of_gt hd) htop
    have h1 := Filter.tendsto_id.atTop_mul_const hd_pos
    have h3 := Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp h1)
    exact h3.congr (fun β ↦ by rw [Function.comp_apply, Function.comp_apply, id_eq, ← neg_mul,
      ← gibbsWeight_of_ne_top β htop])

private lemma tendsto_finset_sum {ι α : Type*} (s : Finset ι) {f : ι → α → ℝ} {l : Filter α}
    {g : ι → ℝ} (h : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (g i))) :
    Filter.Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self j s)).add
      (ih (fun i hi ↦ h i (Finset.mem_insert_of_mem hi)))

/-- Hard assignment in the large-$\beta$ limit: for any encoder `E` whose
supported cells have distinct decoders and whose cell `w₀` matches `P.condY x` with `0 < p(w₀)`,
the Gibbs encoder concentrates on `w₀` as $\beta \to \infty$ (with no support positivity
hypothesis). -/
theorem tendsto_gibbsCond_atTop [DecidableEq W] (P : JointDist X Y) (E : Encoder X W) {x : X}
    (hx : 0 < P.margX x) {w₀ : W} (hw₀ : 0 < P.margW E w₀) (hdec₀ : P.decoder E w₀ = P.condY x)
    (hdistinct : ∀ w, 0 < P.margW E w → w ≠ w₀ → P.decoder E w ≠ P.condY x) (w : W) :
    Filter.Tendsto (fun β : ℝ ↦ P.gibbsCond E β x w) Filter.atTop
      (nhds (if w = w₀ then 1 else 0)) := by
  have hterm : ∀ u : W,
      Filter.Tendsto (fun β : ℝ ↦ P.margW E u * gibbsWeight β (P.eklDistortion E x u))
        Filter.atTop (nhds (if u = w₀ then P.margW E w₀ else 0)) := by
    intro u
    split_ifs with hu
    · subst hu
      have h0 : P.eklDistortion E x u = 0 := by
        rw [eklDistortion_def, hdec₀]; exact eklDivVec_self (P.isProbDist_condY hx)
      simp_rw [h0, gibbsWeight_zero_dist, mul_one]
      exact tendsto_const_nhds
    · by_cases hmu : P.margW E u = 0
      · simp_rw [hmu, zero_mul]
        exact tendsto_const_nhds
      · have hmu_pos : 0 < P.margW E u := lt_of_le_of_ne (P.margW_nonneg E u) (Ne.symm hmu)
        have hpos : 0 < P.eklDistortion E x u := by
          rw [eklDistortion_def]
          exact eklDivVec_pos_of_ne (P.isProbDist_condY hx) (P.isProbDist_decoder E hmu_pos)
            (Ne.symm (hdistinct u hmu_pos hu))
        simpa only [mul_zero] using
          tendsto_const_nhds.mul (tendsto_gibbsWeight_atTop_of_pos hpos)
  have hden : Filter.Tendsto (fun β : ℝ ↦ P.gibbsPartition E β x) Filter.atTop
      (nhds (P.margW E w₀)) := by
    have hsum := tendsto_finset_sum (Finset.univ : Finset W) (fun u _ ↦ hterm u)
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum
    exact hsum.congr (fun β ↦ (P.gibbsPartition_def E β x).symm)
  have hdiv := (hterm w).div hden (ne_of_gt hw₀)
  have hval : (if w = w₀ then P.margW E w₀ else 0) / P.margW E w₀ = if w = w₀ then 1 else 0 := by
    split_ifs
    · exact div_self (ne_of_gt hw₀)
    · exact zero_div _
  rw [hval] at hdiv
  exact hdiv.congr (fun β ↦ (P.gibbsCond_of_margX_pos E β hx w).symm)

/-- Hard assignment for the canonical minimal sufficient statistic encoder:
as $\beta \to \infty$, `P.gibbsCond P.mssEncoder β x w` converges to `1` if `w = P.mssClass x`
and `0` otherwise, with no support positivity hypothesis. -/
theorem tendsto_gibbsCond_mssEncoder_atTop (P : JointDist X Y) {x : X} (hx : 0 < P.margX x)
    (w : P.MSSState) :
    Filter.Tendsto (fun β : ℝ ↦ P.gibbsCond P.mssEncoder β x w) Filter.atTop
      (nhds (if w = P.mssClass x then 1 else 0)) := by
  have hw₀ : 0 < P.margW P.mssEncoder (P.mssClass x) :=
    lt_of_lt_of_le hx (P.margX_le_margW_ofFun P.mssClass x)
  refine P.tendsto_gibbsCond_atTop P.mssEncoder hx hw₀ ?_ ?_ w
  · rw [P.decoder_mssEncoder_eq_val hw₀, mssClass_val]
  · intro u hu hne heq
    rw [P.decoder_mssEncoder_eq_val hu] at heq
    exact hne (MSSState.ext heq)

/-- Trivial-encoder limit at $\beta = 0$: `P.gibbsCond E 0 x w = P.margW E w`. -/
@[simp, grind =]
theorem gibbsCond_zero (P : JointDist X Y) (E : Encoder X W) (x : X) (w : W) :
    P.gibbsCond E 0 x w = P.margW E w := by
  have hz : P.gibbsPartitionOf (P.margW E) (P.decoder E) 0 x = 1 := by
    rw [gibbsPartitionOf_def]
    simp [P.sum_margW E]
  rw [gibbsCond_def, P.gibbsCondOf_of_pos (P.margW E) (P.decoder E) 0 x w (by rw [hz]; norm_num),
    hz, gibbsWeight_zero, mul_one, div_one]

end HardAssignment

end JointDist

/-! ### 4. Simplex Dimensionality Bound -/

section SimplexDimension

/-- Canonical simplex vertex $e_y \in \mathcal{P}_{|Y|}$ (`\label{sec:geometric}`,
`\eqref{eq:canonical}`). -/
def canonicalVertex {Y : Type*} [DecidableEq Y] (y y' : Y) : ℝ :=
  if y' = y then 1 else 0

/-- Unfolding formula for `canonicalVertex`. -/
theorem canonicalVertex_def {Y : Type*} [DecidableEq Y] (y y' : Y) :
    canonicalVertex y y' = if y' = y then 1 else 0 := by rfl

@[simp, grind =]
theorem canonicalVertex_apply {Y : Type*} [DecidableEq Y] (y y' : Y) :
    canonicalVertex y y' = if y' = y then 1 else 0 := by rfl

/-- Each canonical vertex $e_y$ is a probability distribution on `Y`. -/
theorem isProbDist_canonicalVertex {Y : Type*} [Fintype Y] [DecidableEq Y] (y : Y) :
    IsProbDist (canonicalVertex y) :=
  ⟨fun y' ↦ by rw [canonicalVertex_apply]; split_ifs <;> norm_num, by simp [canonicalVertex_apply]⟩

/-- Each canonical vertex $e_i$ lies in `probSimplex K`. -/
theorem canonicalVertex_mem_probSimplex {K : ℕ} (i : Fin K) :
    canonicalVertex i ∈ probSimplex K :=
  mem_probSimplex_iff.mpr (isProbDist_canonicalVertex i)

/-- Linear coordinate readout $e_y^\top p = \sum_{y'} e_y(y') p(y') = p(y)$
(`\eqref{eq:canonical}`). -/
theorem sum_canonicalVertex_mul {Y : Type*} [Fintype Y] [DecidableEq Y] (y : Y) (p : Y → ℝ) :
    ∑ y' : Y, canonicalVertex y y' * p y' = p y := by
  simp [canonicalVertex_apply]

/-- Tangent hyperplane submodule $\{v \in \mathbb{R}^K : \sum_i v_i = 0\}$ parallel to
$\mathcal{P}_K$. -/
def simplexTangentSubmodule (K : ℕ) : Submodule ℝ (Fin K → ℝ) where
  carrier := {v | ∑ i : Fin K, v i = 0}
  add_mem' {u v} hu hv := by
    change ∑ i : Fin K, (u i + v i) = 0
    rw [Finset.sum_add_distrib, hu, hv, add_zero]
  zero_mem' := by simp
  smul_mem' c {v} hv := by
    change ∑ i : Fin K, c * v i = 0
    rw [← Finset.mul_sum, hv, mul_zero]

/-- Unfolding formula for `simplexTangentSubmodule`. -/
theorem simplexTangentSubmodule_def (K : ℕ) :
    (simplexTangentSubmodule K : Set (Fin K → ℝ)) = {v | ∑ i : Fin K, v i = 0} := by rfl

@[simp, grind =]
theorem mem_simplexTangentSubmodule_iff {K : ℕ} {v : Fin K → ℝ} :
    v ∈ simplexTangentSubmodule K ↔ ∑ i : Fin K, v i = 0 := Iff.rfl

/-- Differences of points in `probSimplex K` lie in `simplexTangentSubmodule K`. -/
theorem sub_mem_simplexTangentSubmodule {K : ℕ} {p q : Fin K → ℝ}
    (hp : p ∈ probSimplex K) (hq : q ∈ probSimplex K) :
    p - q ∈ simplexTangentSubmodule K := by
  rw [mem_simplexTangentSubmodule_iff]
  rw [mem_probSimplex_iff] at hp hq
  simp only [Pi.sub_apply, Finset.sum_sub_distrib, hp.sum_eq_one, hq.sum_eq_one, sub_self]

private def sumLinearMap (K : ℕ) : (Fin K → ℝ) →ₗ[ℝ] ℝ where
  toFun v := ∑ i : Fin K, v i
  map_add' u v := by simp [Finset.sum_add_distrib]
  map_smul' c v := by simp [smul_eq_mul, ← Finset.mul_sum]

/-- The tangent space of $\mathcal{P}_K$ has dimension $K - 1$. -/
theorem finrank_simplexTangentSubmodule (K : ℕ) :
    Module.finrank ℝ (simplexTangentSubmodule K) = K - 1 := by
  rcases K with _ | m
  · have hle := Submodule.finrank_le (simplexTangentSubmodule 0)
    rw [Module.finrank_pi, Fintype.card_fin] at hle
    omega
  · have hker : LinearMap.ker (sumLinearMap (m + 1)) = simplexTangentSubmodule (m + 1) := by
      ext v; rfl
    rw [← hker]
    have hrn := LinearMap.finrank_range_add_finrank_ker (sumLinearMap (m + 1))
    rw [Module.finrank_pi, Fintype.card_fin] at hrn
    have hrange : LinearMap.range (sumLinearMap (m + 1)) = ⊤ := by
      rw [LinearMap.range_eq_top]
      intro c
      exact ⟨fun i : Fin (m + 1) ↦ if i = 0 then c else 0, by
        change ∑ i : Fin (m + 1), (if i = 0 then c else 0) = c; simp⟩
    rw [hrange, finrank_top, Module.finrank_self] at hrn
    omega

/-- Affine hyperplane $\{v \in \mathbb{R}^K : \sum_i v_i = 1\}$ containing $\mathcal{P}_K$. -/
def simplexHyperplane (K : ℕ) : AffineSubspace ℝ (Fin K → ℝ) where
  carrier := {v | ∑ i : Fin K, v i = 1}
  smul_vsub_vadd_mem' c p₁ p₂ p₃ hp₁ hp₂ hp₃ := by
    change ∑ i : Fin K, (c * (p₁ i - p₂ i) + p₃ i) = 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
    change c * ((∑ i, p₁ i) - (∑ i, p₂ i)) + ∑ i, p₃ i = 1
    rw [hp₁, hp₂, hp₃]
    ring

/-- Unfolding formula for `simplexHyperplane`. -/
theorem simplexHyperplane_def (K : ℕ) :
    (simplexHyperplane K : Set (Fin K → ℝ)) = {v | ∑ i : Fin K, v i = 1} := by rfl

@[simp, grind =]
theorem mem_simplexHyperplane_iff {K : ℕ} {v : Fin K → ℝ} :
    v ∈ simplexHyperplane K ↔ ∑ i : Fin K, v i = 1 := Iff.rfl

/-- `probSimplex K` is contained in `simplexHyperplane K`. -/
theorem probSimplex_subset_simplexHyperplane (K : ℕ) :
    probSimplex K ⊆ (simplexHyperplane K : Set (Fin K → ℝ)) :=
  fun _ hp ↦ (mem_probSimplex_iff.mp hp).sum_eq_one

/-- For $K > 0$, the direction of `simplexHyperplane K` is `simplexTangentSubmodule K`. -/
theorem direction_simplexHyperplane {K : ℕ} (hK : 0 < K) :
    (simplexHyperplane K).direction = simplexTangentSubmodule K := by
  have hp₀ : canonicalVertex ⟨0, hK⟩ ∈ simplexHyperplane K :=
    probSimplex_subset_simplexHyperplane K (canonicalVertex_mem_probSimplex ⟨0, hK⟩)
  ext v
  rw [AffineSubspace.mem_direction_iff_eq_vsub ⟨canonicalVertex ⟨0, hK⟩, hp₀⟩,
    mem_simplexTangentSubmodule_iff]
  constructor
  · rintro ⟨p₁, hp₁, p₂, hp₂, rfl⟩
    change ∑ i : Fin K, (p₁ i - p₂ i) = 0
    rw [Finset.sum_sub_distrib, mem_simplexHyperplane_iff.mp hp₁,
      mem_simplexHyperplane_iff.mp hp₂, sub_self]
  · intro hv
    refine ⟨v + canonicalVertex ⟨0, hK⟩, ?_, canonicalVertex ⟨0, hK⟩, hp₀, by
      ext i; simp [vsub_eq_sub]⟩
    rw [mem_simplexHyperplane_iff]
    change ∑ i : Fin K, (v i + canonicalVertex ⟨0, hK⟩ i) = 1
    rw [Finset.sum_add_distrib, hv, zero_add, mem_simplexHyperplane_iff.mp hp₀]

/-- For $K > 0$, `simplexHyperplane K` has dimension $K - 1$. -/
theorem finrank_direction_simplexHyperplane {K : ℕ} (hK : 0 < K) :
    Module.finrank ℝ (simplexHyperplane K).direction = K - 1 := by
  rw [direction_simplexHyperplane hK, finrank_simplexTangentSubmodule K]

/-- The affine span of `probSimplex K` equals `simplexHyperplane K`. -/
theorem affineSpan_probSimplex_eq_simplexHyperplane (K : ℕ) :
    affineSpan ℝ (probSimplex K) = simplexHyperplane K := by
  apply le_antisymm
  · exact affineSpan_le.mpr (probSimplex_subset_simplexHyperplane K)
  · intro p hp
    have hsum : ∑ i : Fin K, p i = 1 := mem_simplexHyperplane_iff.mp hp
    have hcomb : Finset.univ.affineCombination ℝ (fun i : Fin K ↦ canonicalVertex i) p = p := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum]
      funext j
      rw [Finset.sum_apply]
      simp [Pi.smul_apply, smul_eq_mul, canonicalVertex_apply]
    rw [← hcomb]
    exact affineSpan_mono ℝ (Set.range_subset_iff.mpr canonicalVertex_mem_probSimplex)
      (affineCombination_mem_affineSpan hsum (fun i : Fin K ↦ canonicalVertex i))

/-- For $K > 0$, the affine span of `probSimplex K` has dimension $K - 1$. -/
theorem finrank_direction_affineSpan_probSimplex {K : ℕ} (hK : 0 < K) :
    Module.finrank ℝ (affineSpan ℝ (probSimplex K)).direction = K - 1 := by
  rw [affineSpan_probSimplex_eq_simplexHyperplane K, finrank_direction_simplexHyperplane hK]

/-- Reduced $(K-1)$-dimensional simplex $\{u \in \mathbb{R}^{K-1} : u_i \ge 0,\; \sum u_i \le
1\}$. -/
def reducedSimplex (K : ℕ) : Set (Fin (K - 1) → ℝ) :=
  {u | (∀ i, 0 ≤ u i) ∧ ∑ i : Fin (K - 1), u i ≤ 1}

/-- Unfolding formula for `reducedSimplex`. -/
theorem reducedSimplex_def (K : ℕ) :
    reducedSimplex K = {u | (∀ i, 0 ≤ u i) ∧ ∑ i : Fin (K - 1), u i ≤ 1} := by rfl

@[simp, grind =]
theorem mem_reducedSimplex_iff {K : ℕ} {u : Fin (K - 1) → ℝ} :
    u ∈ reducedSimplex K ↔ (∀ i, 0 ≤ u i) ∧ ∑ i : Fin (K - 1), u i ≤ 1 := Iff.rfl

private lemma fin_sum_split_last {K : ℕ} (hK : 0 < K) (f : Fin K → ℝ) :
    (∑ i : Fin K, f i) =
      (∑ j : Fin (K - 1), f ⟨j.val, by omega⟩) + f ⟨K - 1, by omega⟩ := by
  rcases K with _ | m
  · omega
  · simp only [Nat.add_sub_cancel]
    exact Fin.sum_univ_castSucc f

/-- Coordinate-drop bijection `probSimplex K ≃ reducedSimplex K` for $K > 0$. -/
def probSimplexEquivReduced {K : ℕ} (hK : 0 < K) : probSimplex K ≃ reducedSimplex K where
  toFun p :=
    ⟨fun j ↦ p.1 ⟨j.val, by omega⟩, by
      have hp := mem_probSimplex_iff.mp p.2
      have hsplit := fin_sum_split_last hK p.1
      have hlast : 0 ≤ p.1 ⟨K - 1, by omega⟩ := hp.nonneg _
      exact ⟨fun j ↦ hp.nonneg _, by linarith [hp.sum_eq_one]⟩⟩
  invFun u :=
    ⟨fun i ↦ if h : i.val < K - 1 then u.1 ⟨i.val, h⟩ else 1 - ∑ j : Fin (K - 1), u.1 j, by
      rw [mem_probSimplex_iff]
      refine ⟨fun i ↦ ?_, ?_⟩
      · dsimp only
        split_ifs with h
        · exact u.2.1 _
        · linarith [u.2.2]
      · rw [fin_sum_split_last hK]
        have hlt : ∀ j : Fin (K - 1), j.val < K - 1 := fun j ↦ j.isLt
        have hnot : ¬ (K - 1 < K - 1) := lt_irrefl _
        simp only [hlt, dite_true, hnot, dite_false]
        ring⟩
  left_inv p := by
    apply Subtype.ext
    funext i
    dsimp only
    split_ifs with h
    · rfl
    · have hi : i = ⟨K - 1, by omega⟩ := by apply Fin.ext; dsimp only; omega
      rw [hi]
      linarith [fin_sum_split_last hK p.1, (mem_probSimplex_iff.mp p.2).sum_eq_one]
  right_inv u := by
    apply Subtype.ext
    funext j
    simp [j.isLt]

namespace JointDist

/-- For `P : JointDist X (Fin K)`, the affine span of predictive distributions on the input
support lies in `simplexHyperplane K`. -/
theorem affineSpan_condY_support_le {X : Type*} [Fintype X] {K : ℕ} (P : JointDist X (Fin K)) :
    affineSpan ℝ (P.condY '' {x : X | 0 < P.margX x}) ≤ simplexHyperplane K :=
  affineSpan_le.mpr (by
    rintro _ ⟨x, hx, rfl⟩
    exact probSimplex_subset_simplexHyperplane K (P.predMap_mem_probSimplex hx))

/-- Dimensionality bound: the predictive manifold on $\{x : p(x) > 0\}$ has
affine dimension at most $K - 1$. -/
theorem finrank_direction_affineSpan_condY_le {X : Type*} [Fintype X] {K : ℕ}
    (P : JointDist X (Fin K)) :
    Module.finrank ℝ (affineSpan ℝ (P.condY '' {x : X | 0 < P.margX x})).direction ≤ K - 1 := by
  have hK : 0 < K := by
    by_contra hle
    have h0 : K = 0 := by omega
    subst h0
    have hsum := P.sum_margY
    simp at hsum
  calc Module.finrank ℝ (affineSpan ℝ (P.condY '' {x : X | 0 < P.margX x})).direction
      ≤ Module.finrank ℝ (simplexHyperplane K).direction :=
        Submodule.finrank_mono (AffineSubspace.direction_le P.affineSpan_condY_support_le)
    _ = K - 1 := finrank_direction_simplexHyperplane hK

/-- Dimensionality bound on `Set.range P.condY` when $\forall x, p(x) > 0$. -/
theorem finrank_direction_affineSpan_range_condY_le {X : Type*} [Fintype X] {K : ℕ}
    (P : JointDist X (Fin K)) (hpos : ∀ x, 0 < P.margX x) :
    Module.finrank ℝ (affineSpan ℝ (Set.range P.condY)).direction ≤ K - 1 := by
  have hset : Set.range P.condY = P.condY '' {x : X | 0 < P.margX x} := by ext v; simp [hpos]
  rw [hset]
  exact P.finrank_direction_affineSpan_condY_le

end JointDist

end SimplexDimension

/-! ### 5. Geometric Interpretation, Gauge Freedom, and Latent Merging -/

namespace JointDist

section GeometricInterpretation

variable {X Y W W' : Type*} [Fintype X] [Fintype Y] [Fintype W] [Fintype W']

/-- Cluster-center representation (`\label{sec:geometric}`, `\eqref{eq:decoder_center}`):
$p(\cdot|w) = \sum_x p(x|w) p(\cdot|x)$. -/
theorem decoder_eq_sum_posteriorX_smul_condY (P : JointDist X Y) (E : Encoder X W) (w : W) :
    P.decoder E w = ∑ x : X, P.posteriorX E w x • P.condY x := by
  funext y
  rw [P.decoder_eq_sum_posteriorX_mul_condY E w y, Finset.sum_apply]
  rfl

/-- Whenever $p(w) > 0$, $p(\cdot|w)$ lies in the convex hull of predictive distributions on the
support of $p(X)$ (`\label{sec:geometric}`, `\eqref{eq:decoder_center}`). -/
theorem decoder_mem_convexHull_condY_support (P : JointDist X Y) (E : Encoder X W) {w : W}
    (hw : 0 < P.margW E w) :
    P.decoder E w ∈ convexHull ℝ (P.condY '' {x : X | 0 < P.margX x}) := by
  classical
  let s : Finset X := Finset.univ.filter (fun x ↦ 0 < P.margX x)
  have hzero : ∀ x ∉ s, P.posteriorX E w x = 0 := fun x hx ↦ by
    have hm0 : P.margX x = 0 := le_antisymm (by simpa [s] using hx) (P.margX_nonneg x)
    rw [posteriorX_def, jointXW_def, hm0, zero_mul, zero_div]
  have hsum_w : ∑ x ∈ s, P.posteriorX E w x = 1 := by
    rw [← P.sum_posteriorX E hw]
    exact Finset.sum_subset (Finset.subset_univ s) (fun x _ hx ↦ hzero x hx)
  have hdec : P.decoder E w = ∑ x ∈ s, P.posteriorX E w x • P.condY x := by
    rw [P.decoder_eq_sum_posteriorX_smul_condY E w]
    symm
    exact Finset.sum_subset (Finset.subset_univ s) (fun x _ hx ↦ by rw [hzero x hx, zero_smul])
  rw [hdec]
  exact (convex_convexHull ℝ _).sum_mem (fun x _ ↦ P.posteriorX_nonneg E w x) hsum_w
    (fun x hx ↦ subset_convexHull ℝ _ ⟨x, (Finset.mem_filter.mp hx).2, rfl⟩)

/-- Whenever $p(w) > 0$, $p(\cdot|w) \in \mathrm{conv}(\mathrm{range}(f^*))$. -/
theorem decoder_mem_convexHull_range_condY (P : JointDist X Y) (E : Encoder X W) {w : W}
    (hw : 0 < P.margW E w) : P.decoder E w ∈ convexHull ℝ (Set.range P.condY) :=
  convexHull_mono (Set.image_subset_range _ _) (P.decoder_mem_convexHull_condY_support E hw)

/-- Whenever $p(w) > 0$ and $Y = \mathrm{Fin}\,K$, $p(\cdot|w) \in \mathcal{P}_K$. -/
theorem decoder_mem_probSimplex {K : ℕ} (P : JointDist X (Fin K)) (E : Encoder X W) {w : W}
    (hw : 0 < P.margW E w) : P.decoder E w ∈ probSimplex K :=
  mem_probSimplex_iff.mpr (P.isProbDist_decoder E hw)

/-- Trivial-encoder endpoint: for $p(w|x) = q(w)$ with $q(w) > 0$, all
inputs collapse to the marginal cluster center $p(Y|w) = p(Y)$. -/
theorem decoder_trivial (P : JointDist X Y) (q : W → ℝ) (hq : IsProbDist q) {w : W}
    (hw : 0 < q w) : P.decoder (Encoder.trivial q hq) w = P.margY := by
  have hmw : P.margW (Encoder.trivial q hq) w = q w := by
    rw [margW_def]
    simp only [Encoder.trivial_cond, ← Finset.sum_mul, P.sum_margX, one_mul]
  funext y
  rw [decoder_def, jointWY_def, hmw]
  simp only [Encoder.trivial_cond, ← Finset.sum_mul, ← margY_def]
  exact mul_div_cancel_right₀ _ (ne_of_gt hw)

/-- Expected KL distortion is invariant under reindexing. -/
@[simp, grind =]
theorem expectedDistortion_reindex (P : JointDist X Y) (E : Encoder X W) (r : W ≃ W') :
    P.expectedDistortion (E.reindex r) = P.expectedDistortion E := by
  rw [P.expectedDistortion_eq_condMutualInfoXYgivenW,
    P.expectedDistortion_eq_condMutualInfoXYgivenW, P.condMutualInfoXYgivenW_reindex]

/-- Sufficiency is invariant under reindexing. -/
theorem isSufficient_reindex_iff (P : JointDist X Y) (E : Encoder X W) (r : W ≃ W') :
    P.IsSufficient (E.reindex r) ↔ P.IsSufficient E := by
  rw [isSufficient_def, isSufficient_def, P.expectedDistortion_reindex]

/-- Evaluation of the reindexed decoder at $r(w)$ agrees with the original decoder at $w$. -/
theorem decoder_reindex_apply (P : JointDist X Y) (E : Encoder X W) (r : W ≃ W') (w : W) :
    P.decoder (E.reindex r) (r w) = P.decoder E w := by
  funext y
  rw [P.decoder_reindex, r.symm_apply_apply]

/-- In the canonical gauge $W^* = p(Y|X)$, the optimal decoder is the linear coordinate readout
$e_y^\top w^*$ (`\label{sec:geometric}`, `\eqref{eq:canonical}`). -/
theorem decoder_mssEncoder_eq_linear_readout [DecidableEq Y] (P : JointDist X Y) {w : P.MSSState}
    (hw : 0 < P.margW P.mssEncoder w) (y : Y) :
    P.decoder P.mssEncoder w y = ∑ y' : Y, canonicalVertex y y' * w.val y' := by
  rw [sum_canonicalVertex_mul, P.decoder_mssEncoder_eq_val hw]

/-- Under an invertible gauge map `r : P.MSSState ≃ W'`, the optimal decoder becomes the
reparameterized readout $w' \mapsto (r^{-1}(w'))$. -/
theorem decoder_mssEncoder_reindex (P : JointDist X Y) (r : P.MSSState ≃ W') {w' : W'}
    (hw' : 0 < P.margW (P.mssEncoder.reindex r) w') :
    P.decoder (P.mssEncoder.reindex r) w' = (r.symm w').val := by
  rw [P.margW_reindex] at hw'
  funext y
  rw [P.decoder_reindex, P.decoder_mssEncoder_eq_val hw']

/-- Latent coarsening along $g : W \to W'$ cannot decrease expected KL distortion. -/
theorem expectedDistortion_le_expectedDistortion_map [DecidableEq W'] (P : JointDist X Y)
    (E : Encoder X W) (g : W → W') :
    P.expectedDistortion E ≤ P.expectedDistortion (E.map g) := by
  rw [P.expectedDistortion_eq_condMutualInfoXYgivenW,
    P.expectedDistortion_eq_condMutualInfoXYgivenW, ← P.mutualInfoXY_sub_predInfo,
    ← P.mutualInfoXY_sub_predInfo]
  linarith [P.predInfo_map_le E g]

/-- Merging latent cells with identical decoders preserves predictive information and expected
distortion while never increasing rate. -/
theorem expectedDistortion_map_eq_of_decoder_factors [DecidableEq W'] (P : JointDist X Y)
    (E : Encoder X W) (g : W → W')
    (hmerge : ∀ w₁ w₂, 0 < P.margW E w₁ → 0 < P.margW E w₂ → g w₁ = g w₂ →
      P.decoder E w₁ = P.decoder E w₂) :
    P.predInfo (E.map g) = P.predInfo E ∧
      P.expectedDistortion (E.map g) = P.expectedDistortion E ∧
        P.rate (E.map g) ≤ P.rate E := by
  classical
  let h : W' → Y → ℝ := fun w' ↦
    if hw' : ∃ w : W, 0 < P.margW E w ∧ g w = w' then P.decoder E (Classical.choose hw') else 0
  have hg : ∀ w, 0 < P.margW E w → P.decoder E w = h (g w) := fun w hw ↦ by
    have hex : ∃ u : W, 0 < P.margW E u ∧ g u = g w := ⟨w, hw, rfl⟩
    change P.decoder E w = if h' : ∃ u : W, 0 < P.margW E u ∧ g u = g w then
      P.decoder E (Classical.choose h') else 0
    split_ifs
    exact hmerge w (Classical.choose hex) hw (Classical.choose_spec hex).1
      (Classical.choose_spec hex).2.symm
  have hpred := P.predInfo_map_eq_of_decoder_factors E g hg
  have hdist : P.expectedDistortion (E.map g) = P.expectedDistortion E := by
    rw [P.expectedDistortion_eq_condMutualInfoXYgivenW,
      P.expectedDistortion_eq_condMutualInfoXYgivenW, ← P.mutualInfoXY_sub_predInfo,
      ← P.mutualInfoXY_sub_predInfo, hpred]
  exact ⟨hpred, hdist, P.rate_map_le E g⟩

/-- Soft-clustering factorization: for every `E` and $\beta$,
the Gibbs encoder factors as $X \xrightarrow{f^*} W^* \xrightarrow{K} W$. -/
theorem exists_gibbsCond_factor_mssClass (P : JointDist X Y) (E : Encoder X W) (β : ℝ) :
    ∃ K : P.MSSState → W → ℝ,
      (∀ wStar, IsProbDist (K wStar)) ∧
        (∀ x w, P.gibbsCond E β x w = K (P.mssClass x) w) := by
  refine ⟨fun wStar ↦ P.gibbsCond E β (Classical.choose wStar.mem),
    fun wStar ↦ P.isProbDist_gibbsCond E β (Classical.choose wStar.mem), fun x w ↦ ?_⟩
  have hcy : P.condY (Classical.choose (P.mssClass x).mem) = P.condY x :=
    Classical.choose_spec (P.mssClass x).mem
  simp only [gibbsCond_def, gibbsCondOf_def, gibbsPartitionOf_def, hcy]

end GeometricInterpretation

/-! ### 6. Nuisance and Group-Action Invariances -/

section NuisanceInvariance

variable {X Y W : Type*} [Fintype X] [Fintype Y] [Fintype W]

/-- If $T : X \to X$ preserves $p(T(x), y) = p(x, y)$, then $p(Y|T(x)) = p(Y|x)$. -/
theorem condY_comp_eq (P : JointDist X Y) {T : X → X}
    (hprob : ∀ x y, P.prob (T x) y = P.prob x y) (x : X) :
    P.condY (T x) = P.condY x := by
  funext y
  rw [condY_def, condY_def, margX_def, margX_def, hprob x y]
  simp_rw [hprob x]

/-- Any $T$ preserving $p(Y|T(x)) = p(Y|x)$ leaves $W^* = f^*(X)$ invariant. -/
theorem mssClass_comp_eq (P : JointDist X Y) {T : X → X}
    (hT : ∀ x, P.condY (T x) = P.condY x) (x : X) :
    P.mssClass (T x) = P.mssClass x :=
  (P.mssClass_eq_iff (T x) x).mpr (hT x)

/-- Any $T$ preserving $p(Y|T(x)) = p(Y|x)$ leaves `P.mssEncoder` invariant. -/
theorem mssEncoder_comp_eq (P : JointDist X Y) {T : X → X}
    (hT : ∀ x, P.condY (T x) = P.condY x) (x : X) (w : P.MSSState) :
    P.mssEncoder.cond (T x) w = P.mssEncoder.cond x w := by
  rw [mssEncoder_cond, mssEncoder_cond, P.mssClass_comp_eq hT x]

/-- Any $T$ preserving $p(Y|T(x)) = p(Y|x)$ leaves `P.klDistortion` invariant. -/
theorem klDistortion_comp_eq (P : JointDist X Y) (E : Encoder X W) {T : X → X}
    (hT : ∀ x, P.condY (T x) = P.condY x) (x : X) (w : W) :
    P.klDistortion E (T x) w = P.klDistortion E x w := by
  rw [klDistortion_def, klDistortion_def, hT x]

/-- Any $T$ preserving $p(Y|T(x)) = p(Y|x)$ leaves `P.eklDistortion` invariant. -/
theorem eklDistortion_comp_eq (P : JointDist X Y) (E : Encoder X W) {T : X → X}
    (hT : ∀ x, P.condY (T x) = P.condY x) (x : X) (w : W) :
    P.eklDistortion E (T x) w = P.eklDistortion E x w := by
  rw [eklDistortion_def, eklDistortion_def, hT x]

/-- Any $T$ preserving $p(Y|T(x)) = p(Y|x)$ leaves `P.gibbsPartition` invariant at every $\beta$. -/
theorem gibbsPartition_comp_eq (P : JointDist X Y) (E : Encoder X W) (β : ℝ) {T : X → X}
    (hT : ∀ x, P.condY (T x) = P.condY x) (x : X) :
    P.gibbsPartition E β (T x) = P.gibbsPartition E β x := by
  rw [gibbsPartition_def, gibbsPartition_def]
  simp_rw [P.eklDistortion_comp_eq E hT x]

/-- Invariance of the Gibbs optimal encoder: any $T$ preserving
$p(Y|T(x)) = p(Y|x)$ satisfies $p(w|T(x)) = p(w|x)$ for all $w$ and all $\beta \in \mathbb{R}$. -/
theorem gibbsCond_comp_eq (P : JointDist X Y) (E : Encoder X W) (β : ℝ) {T : X → X}
    (hT : ∀ x, P.condY (T x) = P.condY x) (x : X) (w : W) :
    P.gibbsCond E β (T x) w = P.gibbsCond E β x w := by
  simp only [gibbsCond_def, gibbsCondOf_def, gibbsPartitionOf_def, hT x]

/-- Bundled invariance of `P.gibbsEncoder E β` under a nuisance transformation $T$. -/
theorem gibbsEncoder_comp_eq (P : JointDist X Y) (E : Encoder X W) (β : ℝ) {T : X → X}
    (hT : ∀ x, P.condY (T x) = P.condY x) (x : X) (w : W) :
    (P.gibbsEncoder E β).cond (T x) w = (P.gibbsEncoder E β).cond x w := by
  rw [gibbsEncoder_cond, gibbsEncoder_cond]
  exact P.gibbsCond_comp_eq E β hT x w

/-- Group-action invariance: if $G \curvearrowright X$ preserves
$p(Y|g \cdot x) = p(Y|x)$, then $W^* = f^*(X)$ is $G$-invariant. -/
theorem mssClass_smul_eq {G : Type*} [Group G] [MulAction G X] (P : JointDist X Y)
    (hG : ∀ (g : G) (x : X), P.condY (g • x) = P.condY x) (g : G) (x : X) :
    P.mssClass (g • x) = P.mssClass x :=
  P.mssClass_comp_eq (hG g) x

/-- Orbit invariance: $W^* = f^*(X)$ is constant on each $G$-orbit. -/
theorem mssClass_eq_on_orbit {G : Type*} [Group G] [MulAction G X] (P : JointDist X Y)
    (hG : ∀ (g : G) (x : X), P.condY (g • x) = P.condY x) {x x' : X}
    (hx' : x' ∈ MulAction.orbit G x) : P.mssClass x' = P.mssClass x := by
  obtain ⟨g, rfl⟩ := hx'
  exact P.mssClass_smul_eq hG g x

/-- Group-action invariance of the Gibbs optimal encoder at every distortion level $\beta$. -/
theorem gibbsCond_smul_eq {G : Type*} [Group G] [MulAction G X] (P : JointDist X Y)
    (E : Encoder X W) (β : ℝ) (hG : ∀ (g : G) (x : X), P.condY (g • x) = P.condY x)
    (g : G) (x : X) (w : W) :
    P.gibbsCond E β (g • x) w = P.gibbsCond E β x w :=
  P.gibbsCond_comp_eq E β (hG g) x w

/-- Orbit invariance of the Gibbs optimal encoder at every distortion level $\beta$. -/
theorem gibbsCond_eq_on_orbit {G : Type*} [Group G] [MulAction G X] (P : JointDist X Y)
    (E : Encoder X W) (β : ℝ) (hG : ∀ (g : G) (x : X), P.condY (g • x) = P.condY x)
    {x x' : X} (hx' : x' ∈ MulAction.orbit G x) (w : W) :
    P.gibbsCond E β x' w = P.gibbsCond E β x w := by
  obtain ⟨g, rfl⟩ := hx'
  exact P.gibbsCond_smul_eq E β hG g x w

/-- Factorization of $f^* : X \to P.\mathrm{MSSState}$ through the orbit quotient
`MulAction.orbitRel.Quotient G X`. -/
noncomputable def mssClassOrbitQuot (P : JointDist X Y) (G : Type*) [Group G] [MulAction G X]
    (hG : ∀ (g : G) (x : X), P.condY (g • x) = P.condY x) :
    MulAction.orbitRel.Quotient G X → P.MSSState :=
  Quotient.lift P.mssClass (fun _ x₂ h ↦ by
    obtain ⟨g, rfl⟩ := h
    exact P.mssClass_smul_eq hG g x₂)

/-- Unfolding formula for `JointDist.mssClassOrbitQuot`. -/
theorem mssClassOrbitQuot_def (P : JointDist X Y) (G : Type*) [Group G] [MulAction G X]
    (hG : ∀ (g : G) (x : X), P.condY (g • x) = P.condY x) :
    P.mssClassOrbitQuot G hG =
      Quotient.lift P.mssClass (fun _ x₂ h ↦ by
        obtain ⟨g, rfl⟩ := h
        exact P.mssClass_smul_eq hG g x₂) := by rfl

@[simp, grind =]
theorem mssClassOrbitQuot_mk (P : JointDist X Y) (G : Type*) [Group G] [MulAction G X]
    (hG : ∀ (g : G) (x : X), P.condY (g • x) = P.condY x) (x : X) :
    P.mssClassOrbitQuot G hG (Quotient.mk (MulAction.orbitRel G X) x) = P.mssClass x := by rfl

/-- The predictive image $\mathcal{M} = \mathrm{range}(f^*)$ equals the image of $X / G$ under
the induced map. -/
theorem range_val_mssClassOrbitQuot (P : JointDist X Y) (G : Type*) [Group G] [MulAction G X]
    (hG : ∀ (g : G) (x : X), P.condY (g • x) = P.condY x) :
    Set.range (fun q ↦ (P.mssClassOrbitQuot G hG q).val) = Set.range P.condY := by
  ext v
  constructor
  · rintro ⟨q, rfl⟩
    induction q using Quotient.inductionOn with
    | h x => exact ⟨x, rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨Quotient.mk (MulAction.orbitRel G X) x, rfl⟩

/-- Factorization of the Gibbs optimal encoder through `MulAction.orbitRel.Quotient G X` at every
$\beta$. -/
noncomputable def gibbsCondOrbitQuot (P : JointDist X Y) (E : Encoder X W) (β : ℝ) (G : Type*)
    [Group G] [MulAction G X] (hG : ∀ (g : G) (x : X), P.condY (g • x) = P.condY x) :
    MulAction.orbitRel.Quotient G X → W → ℝ :=
  Quotient.lift (P.gibbsCond E β) (fun _ x₂ h ↦ by
    obtain ⟨g, rfl⟩ := h
    funext w
    exact P.gibbsCond_smul_eq E β hG g x₂ w)

/-- Unfolding formula for `JointDist.gibbsCondOrbitQuot`. -/
theorem gibbsCondOrbitQuot_def (P : JointDist X Y) (E : Encoder X W) (β : ℝ) (G : Type*)
    [Group G] [MulAction G X] (hG : ∀ (g : G) (x : X), P.condY (g • x) = P.condY x) :
    P.gibbsCondOrbitQuot E β G hG =
      Quotient.lift (P.gibbsCond E β) (fun _ x₂ h ↦ by
        obtain ⟨g, rfl⟩ := h
        funext w
        exact P.gibbsCond_smul_eq E β hG g x₂ w) := by rfl

@[simp, grind =]
theorem gibbsCondOrbitQuot_mk (P : JointDist X Y) (E : Encoder X W) (β : ℝ) (G : Type*)
    [Group G] [MulAction G X] (hG : ∀ (g : G) (x : X), P.condY (g • x) = P.condY x)
    (x : X) (w : W) :
    P.gibbsCondOrbitQuot E β G hG (Quotient.mk (MulAction.orbitRel G X) x) w =
      P.gibbsCond E β x w := by rfl

end NuisanceInvariance

end JointDist

end Papers.arxiv_2604_27743
