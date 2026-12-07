module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew F. Dixon, "Calibrating Semantic
   Uncertainty from Observable Language-Model Probabilities", arXiv:2607.17447 (v2),
   https://arxiv.org/abs/2607.17447v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.SemismoothSimplex
public import PaperLib.Optimization.SparseSphere.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.ContinuousOn
public import TauCeti.Analysis.Convex.StdSimplex
public import TauCeti.Probability.Distributions.Dirichlet.Basic
public import TauCeti.Probability.Distributions.LogisticNormal.Basic

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Log-Ratio Geometry on the Probability Simplex

This module develops the Aitchison and log-ratio geometry on the finite probability simplex used
for semantic uncertainty calibration in Matthew F. Dixon, *Calibrating Semantic Uncertainty from
Observable Language-Model Probabilities* (`arXiv:2607.17447v2`), under standard Lean axioms:

1. **Simplex interior and compact interior subsets**:
   `mem_stdSimplex_iff_mem_range_stdSimplex`, `openSimplex`, `mem_openSimplex_iff`,
   `openSimplex_subset_stdSimplex`, `openSimplex_eq_range_logisticNormalChart`,
   `logisticNormalChart_mem_openSimplex`, `logisticNormalChart_logisticNormalLogRatio`,
   `openSimplex_eq_stdSimplex_diff_boundary`, `compactInteriorSimplex`,
   `mem_compactInteriorSimplex_iff`, `compactInteriorSimplex_subset_openSimplex`, and
   `isCompact_compactInteriorSimplex` (built on `Optimization.stdSimplex` and
   `EuclideanSpace.l1Norm`).
2. **Additive log-ratio (ALR) coordinates**:
   Continuity of `TauCeti.Probability.logisticNormalLogRatio` on `openSimplex`
   (`continuousOn_logisticNormalLogRatio`) and explicit $\ell_1$-Lipschitz bounds on
   `compactInteriorSimplex` (`lipschitz_logisticNormalLogRatio_on_compactInteriorSimplex`) and
   arbitrary compact subsets of `openSimplex`
   (`exists_lipschitz_logisticNormalLogRatio_of_isCompact`).
3. **Basis-explicit isometric log-ratio (ILR) coordinates**:
   Orthonormal contrast matrices `IsOrthonormalContrastMatrix` and existence
   `exists_isOrthonormalContrastMatrix`, coordinate map `ilrCoord`, inverse map `ilrInv`,
   right-inverse identity `ilrCoord_ilrInv`, centered log-ratio map `centeredLog`, isometric norm
   preservation `norm_ilrCoord_eq_norm_centeredLog` and `norm_ilrCoord_sub_eq`, left-inverse
   identity `ilrInv_ilrCoord`, and $\ell_1$-Lipschitz bounds
   `lipschitz_ilrCoord_on_compactInteriorSimplex` and `exists_lipschitz_ilrCoord_of_isCompact`.

## Main declarations

* `Papers.arxiv_2607_17447.openSimplex`
* `Papers.arxiv_2607_17447.compactInteriorSimplex`
* `Papers.arxiv_2607_17447.logisticNormalChart_mem_openSimplex`
* `Papers.arxiv_2607_17447.logisticNormalChart_logisticNormalLogRatio`
* `Papers.arxiv_2607_17447.continuousOn_logisticNormalLogRatio`
* `Papers.arxiv_2607_17447.lipschitz_logisticNormalLogRatio_on_compactInteriorSimplex`
* `Papers.arxiv_2607_17447.exists_lipschitz_logisticNormalLogRatio_of_isCompact`
* `Papers.arxiv_2607_17447.IsOrthonormalContrastMatrix`
* `Papers.arxiv_2607_17447.exists_isOrthonormalContrastMatrix`
* `Papers.arxiv_2607_17447.ilrCoord`
* `Papers.arxiv_2607_17447.ilrInv`
* `Papers.arxiv_2607_17447.ilrCoord_ilrInv`
* `Papers.arxiv_2607_17447.centeredLog`
* `Papers.arxiv_2607_17447.norm_ilrCoord_eq_norm_centeredLog`
* `Papers.arxiv_2607_17447.norm_ilrCoord_sub_eq`
* `Papers.arxiv_2607_17447.ilrInv_ilrCoord`
* `Papers.arxiv_2607_17447.lipschitz_ilrCoord_on_compactInteriorSimplex`
* `Papers.arxiv_2607_17447.exists_lipschitz_ilrCoord_of_isCompact`

## Source correspondence

Correspondence with `arXiv:2607.17447v2` (`main.tex`):
* Section 3.3 (Simplex interior and additive log-ratio map $\boldsymbol{\ell}$ and inverse
  $\boldsymbol{\ell}^{-1}$): `openSimplex`, `compactInteriorSimplex`,
  `openSimplex_eq_range_logisticNormalChart`, `logisticNormalChart_mem_openSimplex`,
  `logisticNormalChart_logisticNormalLogRatio`, `continuousOn_logisticNormalLogRatio`,
  `lipschitz_logisticNormalLogRatio_on_compactInteriorSimplex`,
  `exists_lipschitz_logisticNormalLogRatio_of_isCompact`.
* Section 3.3.1 (Orthonormal contrast matrix $V$, basis-explicit ILR map $\boldsymbol{\ell}_V$ and
  inverse $\boldsymbol{\ell}_V^{-1}$, Aitchison isometry): `IsOrthonormalContrastMatrix`,
  `exists_isOrthonormalContrastMatrix`, `ilrCoord`, `ilrInv`, `ilrCoord_ilrInv`,
  `ilrInv_ilrCoord`, `centeredLog`, `norm_ilrCoord_eq_norm_centeredLog`, `norm_ilrCoord_sub_eq`,
  `lipschitz_ilrCoord_on_compactInteriorSimplex`, `exists_lipschitz_ilrCoord_of_isCompact`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators Matrix InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2607_17447

/-! ### Simplex interior and compact interior subsets -/

/-- Equivalence between `Optimization.stdSimplex` and the range of `Convexity.StdSimplex`
weights. -/
theorem mem_stdSimplex_iff_mem_range_stdSimplex {𝒳 : Type*} [Fintype 𝒳]
    {z : EuclideanSpace ℝ 𝒳} :
    z ∈ Optimization.stdSimplex 𝒳 ↔
      (EuclideanSpace.equiv 𝒳 ℝ) z ∈
        Set.range (fun p : Convexity.StdSimplex ℝ 𝒳 ↦ (p.weights : 𝒳 → ℝ)) := by
  rw [Convexity.StdSimplex.mem_range_toFun_comp_weights_iff, Optimization.mem_stdSimplex_iff]
  rfl

/-- The strictly positive interior of the standard probability simplex. -/
def openSimplex (𝒳 : Type*) [Fintype 𝒳] : Set (EuclideanSpace ℝ 𝒳) :=
  {z : EuclideanSpace ℝ 𝒳 | (∀ x, 0 < z x) ∧ ∑ x, z x = 1}

/-- Definitional unfolding of `openSimplex`. -/
theorem openSimplex_def (𝒳 : Type*) [Fintype 𝒳] :
    openSimplex 𝒳 = {z : EuclideanSpace ℝ 𝒳 | (∀ x, 0 < z x) ∧ ∑ x, z x = 1} := by
  rfl

/-- Membership characterization for `openSimplex`. -/
@[simp]
theorem mem_openSimplex_iff {𝒳 : Type*} [Fintype 𝒳] {z : EuclideanSpace ℝ 𝒳} :
    z ∈ openSimplex 𝒳 ↔ (∀ x, 0 < z x) ∧ ∑ x, z x = 1 := by
  rfl

/-- The open simplex is contained in the closed standard simplex `Optimization.stdSimplex`. -/
theorem openSimplex_subset_stdSimplex (𝒳 : Type*) [Fintype 𝒳] :
    openSimplex 𝒳 ⊆ Optimization.stdSimplex 𝒳 := by
  exact fun _ hz ↦ ⟨fun x ↦ (hz.1 x).le, hz.2⟩

/-- The open simplex equals the range of the additive log-ratio chart. -/
theorem openSimplex_eq_range_logisticNormalChart {𝒳 : Type*} [Fintype 𝒳] [DecidableEq 𝒳]
    (r : 𝒳) :
    openSimplex 𝒳 = Set.range (TauCeti.Probability.logisticNormalChart r) := by
  rw [openSimplex_def]
  exact (TauCeti.Probability.range_logisticNormalChart r).symm

/-- Every vector produced by the inverse additive log-ratio chart `logisticNormalChart r` lies in
`openSimplex 𝒳`. -/
theorem logisticNormalChart_mem_openSimplex {𝒳 : Type*} [Fintype 𝒳] [DecidableEq 𝒳]
    (r : 𝒳) (z : EuclideanSpace ℝ {i // i ≠ r}) :
    TauCeti.Probability.logisticNormalChart r z ∈ openSimplex 𝒳 := by
  rw [mem_openSimplex_iff]
  exact ⟨TauCeti.Probability.logisticNormalChart_pos r z,
    TauCeti.Probability.sum_logisticNormalChart r z⟩

/-- On `openSimplex 𝒳`, `logisticNormalChart r` is a left inverse to `logisticNormalLogRatio r`. -/
theorem logisticNormalChart_logisticNormalLogRatio {𝒳 : Type*} [Fintype 𝒳] [DecidableEq 𝒳]
    (r : 𝒳) {p : EuclideanSpace ℝ 𝒳} (hp : p ∈ openSimplex 𝒳) :
    TauCeti.Probability.logisticNormalChart r
      (TauCeti.Probability.logisticNormalLogRatio r p) = p := by
  rw [mem_openSimplex_iff] at hp
  exact TauCeti.Probability.logisticNormalChart_logRatio r hp.1 hp.2

/-- The open simplex is the closed simplex `Optimization.stdSimplex` minus its relative boundary. -/
theorem openSimplex_eq_stdSimplex_diff_boundary (𝒳 : Type*) [Fintype 𝒳] :
    openSimplex 𝒳 =
      Optimization.stdSimplex 𝒳 \
        (EuclideanSpace.equiv 𝒳 ℝ) ⁻¹' TauCeti.stdSimplexBoundary 𝒳 := by
  ext z
  simp only [Set.mem_sdiff, Set.mem_preimage, TauCeti.mem_stdSimplexBoundary,
    ← mem_stdSimplex_iff_mem_range_stdSimplex, mem_openSimplex_iff, Optimization.mem_stdSimplex_iff]
  constructor
  · rintro ⟨hpos, hsum⟩
    refine ⟨⟨fun x ↦ (hpos x).le, hsum⟩, fun ⟨_, x, hx⟩ ↦ (hpos x).ne' hx⟩
  · rintro ⟨⟨hnonneg, hsum⟩, hnb⟩
    refine ⟨fun x ↦ lt_of_le_of_ne (hnonneg x) fun hx ↦ hnb ⟨⟨hnonneg, hsum⟩, x, hx.symm⟩,
      hsum⟩

/-- The compact interior subset of the simplex where every coordinate is at least $\varepsilon$. -/
def compactInteriorSimplex (𝒳 : Type*) [Fintype 𝒳] (ε : ℝ) : Set (EuclideanSpace ℝ 𝒳) :=
  {z ∈ openSimplex 𝒳 | ∀ x, ε ≤ z x}

/-- Definitional unfolding of `compactInteriorSimplex`. -/
theorem compactInteriorSimplex_def (𝒳 : Type*) [Fintype 𝒳] (ε : ℝ) :
    compactInteriorSimplex 𝒳 ε = {z ∈ openSimplex 𝒳 | ∀ x, ε ≤ z x} := by
  rfl

/-- Membership characterization for `compactInteriorSimplex`. -/
@[simp]
theorem mem_compactInteriorSimplex_iff {𝒳 : Type*} [Fintype 𝒳] {ε : ℝ}
    {z : EuclideanSpace ℝ 𝒳} :
    z ∈ compactInteriorSimplex 𝒳 ε ↔ z ∈ openSimplex 𝒳 ∧ ∀ x, ε ≤ z x := by
  rfl

/-- Every $\varepsilon$-interior simplex subset lies inside `openSimplex`. -/
theorem compactInteriorSimplex_subset_openSimplex (𝒳 : Type*) [Fintype 𝒳] (ε : ℝ) :
    compactInteriorSimplex 𝒳 ε ⊆ openSimplex 𝒳 := by
  exact fun _ hz ↦ hz.1

/-- For $\varepsilon > 0$, `compactInteriorSimplex` is compact. -/
theorem isCompact_compactInteriorSimplex {𝒳 : Type*} [Fintype 𝒳] {ε : ℝ} (hε : 0 < ε) :
    IsCompact (compactInteriorSimplex 𝒳 ε) := by
  have heq :
      compactInteriorSimplex 𝒳 ε =
        Optimization.stdSimplex 𝒳 ∩ ⋂ x : 𝒳, {z : EuclideanSpace ℝ 𝒳 | ε ≤ z x} := by
    ext z
    simp only [mem_compactInteriorSimplex_iff, mem_openSimplex_iff, Set.mem_inter_iff,
      Optimization.mem_stdSimplex_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun ⟨⟨_, hsum⟩, hge⟩ ↦ ⟨⟨fun x ↦ hε.le.trans (hge x), hsum⟩, hge⟩,
      fun ⟨⟨_, hsum⟩, hge⟩ ↦ ⟨⟨fun x ↦ hε.trans_le (hge x), hsum⟩, hge⟩⟩
  rw [heq]
  refine Optimization.isCompact_stdSimplex.inter_right (isClosed_iInter fun x ↦ ?_)
  exact isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ : 𝒳 ↦ ℝ) x)

/-! ### Additive log-ratio (ALR) coordinates -/

/-- The additive log-ratio map is continuous on the open simplex. -/
theorem continuousOn_logisticNormalLogRatio {𝒳 : Type*} [Fintype 𝒳] (r : 𝒳) :
    ContinuousOn (TauCeti.Probability.logisticNormalLogRatio r) (openSimplex 𝒳) := by
  have hfun :
      TauCeti.Probability.logisticNormalLogRatio r =
        fun x : EuclideanSpace ℝ 𝒳 ↦
          WithLp.toLp 2 (fun j : {i // i ≠ r} ↦ Real.log (x j / x r)) := by
    ext x j
    exact TauCeti.Probability.logisticNormalLogRatio_apply r x j
  rw [hfun]
  refine (PiLp.continuous_toLp 2 (fun _ : {i // i ≠ r} ↦ ℝ)).comp_continuousOn
    (continuousOn_pi.mpr fun j ↦ ?_)
  refine Real.continuousOn_log.comp ?_ fun x hx ↦
    (div_pos (hx.1 j.1) (hx.1 r)).ne'
  exact (PiLp.continuous_apply 2 (fun _ : 𝒳 ↦ ℝ) j.1).continuousOn.div
    (PiLp.continuous_apply 2 (fun _ : 𝒳 ↦ ℝ) r).continuousOn
    fun x hx ↦ (hx.1 r).ne'

private lemma abs_log_sub_log_le_div {ε a b : ℝ} (hε : 0 < ε) (ha : ε ≤ a) (hb : ε ≤ b) :
    |Real.log a - Real.log b| ≤ |a - b| / ε := by
  have ha_pos : 0 < a := hε.trans_le ha
  have hb_pos : 0 < b := hε.trans_le hb
  rw [abs_sub_le_iff]
  constructor
  · rw [← Real.log_div ha_pos.ne' hb_pos.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos ha_pos hb_pos)).trans ?_
    rw [div_sub_one hb_pos.ne']
    exact (div_le_div_of_nonneg_right (le_abs_self _) hb_pos.le).trans
      (div_le_div_of_nonneg_left (abs_nonneg _) hε hb)
  · rw [← Real.log_div hb_pos.ne' ha_pos.ne', abs_sub_comm]
    refine (Real.log_le_sub_one_of_pos (div_pos hb_pos ha_pos)).trans ?_
    rw [div_sub_one ha_pos.ne']
    exact (div_le_div_of_nonneg_right (le_abs_self _) ha_pos.le).trans
      (div_le_div_of_nonneg_left (abs_nonneg _) hε ha)

/-- Explicit $\ell_1$-Lipschitz bound for the additive log-ratio map on
`compactInteriorSimplex 𝒳 ε`. -/
theorem lipschitz_logisticNormalLogRatio_on_compactInteriorSimplex
    {𝒳 : Type*} [Fintype 𝒳] [DecidableEq 𝒳] (r : 𝒳) {ε : ℝ} (hε : 0 < ε)
    {p q : EuclideanSpace ℝ 𝒳} (hp : p ∈ compactInteriorSimplex 𝒳 ε)
    (hq : q ∈ compactInteriorSimplex 𝒳 ε) :
    ‖TauCeti.Probability.logisticNormalLogRatio r p -
      TauCeti.Probability.logisticNormalLogRatio r q‖ ≤
      (Real.sqrt (2 * max 1 (Fintype.card 𝒳 - 1)) / ε) * EuclideanSpace.l1Norm (p - q) := by
  set d :=
    TauCeti.Probability.logisticNormalLogRatio r p -
      TauCeti.Probability.logisticNormalLogRatio r q
  have hcoord (j : {i // i ≠ r}) : |d j| ≤ EuclideanSpace.l1Norm (p - q) / ε := by
    have hpj : 0 < p j.1 := hp.1.1 j.1
    have hpr : 0 < p r := hp.1.1 r
    have hqj : 0 < q j.1 := hq.1.1 j.1
    have hqr : 0 < q r := hq.1.1 r
    have hd :
        d j = (Real.log (p j.1) - Real.log (q j.1)) - (Real.log (p r) - Real.log (q r)) := by
      simp only [d, PiLp.sub_apply, TauCeti.Probability.logisticNormalLogRatio_apply]
      rw [Real.log_div hpj.ne' hpr.ne', Real.log_div hqj.ne' hqr.ne']
      ring
    have hlogj : |Real.log (p j.1) - Real.log (q j.1)| ≤ |p j.1 - q j.1| / ε :=
      abs_log_sub_log_le_div hε (hp.2 j.1) (hq.2 j.1)
    have hlogr : |Real.log (p r) - Real.log (q r)| ≤ |p r - q r| / ε :=
      abs_log_sub_log_le_div hε (hp.2 r) (hq.2 r)
    have hpair : |p j.1 - q j.1| + |p r - q r| ≤ EuclideanSpace.l1Norm (p - q) := by
      have hsum_pair :
          ∑ x ∈ ({j.1, r} : Finset 𝒳), |p x - q x| = |p j.1 - q j.1| + |p r - q r| :=
        Finset.sum_pair j.property
      rw [← hsum_pair, EuclideanSpace.l1Norm_def]
      simpa only [PiLp.sub_apply] using
        Finset.sum_le_univ_sum_of_nonneg (fun x : 𝒳 ↦ abs_nonneg (p x - q x))
    calc
      |d j| ≤ |Real.log (p j.1) - Real.log (q j.1)| + |Real.log (p r) - Real.log (q r)| := by
        rw [hd]
        exact abs_sub _ _
      _ ≤ |p j.1 - q j.1| / ε + |p r - q r| / ε := add_le_add hlogj hlogr
      _ = (|p j.1 - q j.1| + |p r - q r|) / ε := (add_div _ _ _).symm
      _ ≤ EuclideanSpace.l1Norm (p - q) / ε := div_le_div_of_nonneg_right hpair hε.le
  have hsq_coord (j : {i // i ≠ r}) :
      (d j) ^ 2 ≤ EuclideanSpace.l1Norm (p - q) ^ 2 / ε ^ 2 := by
    rw [← sq_abs (d j), ← div_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hcoord j) 2
  have hcard_le :
      (Fintype.card {i // i ≠ r} : ℝ) ≤ 2 * (max 1 (Fintype.card 𝒳 - 1) : ℕ) := by
    have hcard_eq : Fintype.card {i // i ≠ r} = Fintype.card 𝒳 - 1 := by simp
    rw [hcard_eq]
    have hnat : Fintype.card 𝒳 - 1 ≤ 2 * max 1 (Fintype.card 𝒳 - 1) := by omega
    exact_mod_cast hnat
  have hnorm_sq :
      ‖d‖ ^ 2 ≤
        ((Real.sqrt (2 * max 1 (Fintype.card 𝒳 - 1)) / ε) *
          EuclideanSpace.l1Norm (p - q)) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      ∑ j : {i // i ≠ r}, (d j) ^ 2 ≤
          ∑ _j : {i // i ≠ r}, EuclideanSpace.l1Norm (p - q) ^ 2 / ε ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ hsq_coord j
      _ = (Fintype.card {i // i ≠ r} : ℝ) * (EuclideanSpace.l1Norm (p - q) ^ 2 / ε ^ 2) := by
        simp [Finset.card_univ]
      _ ≤ (2 * max 1 (Fintype.card 𝒳 - 1)) * (EuclideanSpace.l1Norm (p - q) ^ 2 / ε ^ 2) :=
        mul_le_mul_of_nonneg_right hcard_le (div_nonneg (sq_nonneg _) (sq_nonneg _))
      _ = ((Real.sqrt (2 * max 1 (Fintype.card 𝒳 - 1)) / ε) *
            EuclideanSpace.l1Norm (p - q)) ^ 2 := by
        rw [mul_pow, div_pow, Real.sq_sqrt (by positivity)]
        ring
  have hrhs_nonneg :
      0 ≤ (Real.sqrt (2 * max 1 (Fintype.card 𝒳 - 1)) / ε) * EuclideanSpace.l1Norm (p - q) :=
    mul_nonneg (div_nonneg (Real.sqrt_nonneg _) hε.le) (EuclideanSpace.l1Norm_nonneg (p - q))
  exact (sq_le_sq₀ (norm_nonneg d) hrhs_nonneg).mp hnorm_sq

/-- Existence of an $\ell_1$-Lipschitz constant for the additive log-ratio map on any compact
subset of the open simplex. -/
theorem exists_lipschitz_logisticNormalLogRatio_of_isCompact
    {𝒳 : Type*} [Fintype 𝒳] [DecidableEq 𝒳] (r : 𝒳)
    {S : Set (EuclideanSpace ℝ 𝒳)} (hS_compact : IsCompact S)
    (hS_sub : S ⊆ openSimplex 𝒳) :
    ∃ L_lr : ℝ, 0 ≤ L_lr ∧ ∀ p ∈ S, ∀ q ∈ S,
      ‖TauCeti.Probability.logisticNormalLogRatio r p -
        TauCeti.Probability.logisticNormalLogRatio r q‖ ≤
        L_lr * EuclideanSpace.l1Norm (p - q) := by
  by_cases hS_ne : S.Nonempty
  · have hX : Nonempty 𝒳 := ⟨r⟩
    have hcont :
        Continuous (fun p : EuclideanSpace ℝ 𝒳 ↦
          Finset.univ.inf' Finset.univ_nonempty (fun x ↦ p x)) :=
      Continuous.finset_inf'_apply Finset.univ_nonempty fun x _ ↦
        PiLp.continuous_apply 2 (fun _ : 𝒳 ↦ ℝ) x
    obtain ⟨pMin, hpMin_mem, hpMin_le⟩ := hS_compact.exists_isMinOn hS_ne hcont.continuousOn
    set ε : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun x ↦ pMin x)
    have hε : 0 < ε := by
      obtain ⟨x₀, -, hx₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun x ↦ pMin x)
      change 0 < Finset.univ.inf' Finset.univ_nonempty (fun x ↦ pMin x)
      rw [hx₀]
      exact (hS_sub hpMin_mem).1 x₀
    have hS_sub_eps : S ⊆ compactInteriorSimplex 𝒳 ε := fun p hp ↦
      ⟨hS_sub hp, fun x ↦ (hpMin_le hp).trans (Finset.inf'_le _ (Finset.mem_univ x))⟩
    refine ⟨Real.sqrt (2 * max 1 (Fintype.card 𝒳 - 1)) / ε,
      div_nonneg (Real.sqrt_nonneg _) hε.le, fun p hp q hq ↦ ?_⟩
    exact lipschitz_logisticNormalLogRatio_on_compactInteriorSimplex r hε
      (hS_sub_eps hp) (hS_sub_eps hq)
  · rw [Set.not_nonempty_iff_eq_empty] at hS_ne
    subst hS_ne
    exact ⟨0, le_rfl, fun _ hp ↦ hp.elim⟩

/-! ### Basis-explicit isometric log-ratio (ILR) coordinates -/

/-- An orthonormal contrast matrix $V \in \mathbb{R}^{\mathcal{X} \times \iota}$ satisfies
$V^\top V = I_\iota$ and $\sum_{x \in \mathcal{X}} V_{xj} = 0$ for every $j \in \iota$. -/
def IsOrthonormalContrastMatrix {𝒳 ι : Type*} [Fintype 𝒳] [DecidableEq ι]
    (V : Matrix 𝒳 ι ℝ) : Prop :=
  Vᵀ * V = 1 ∧ ∀ j : ι, ∑ x : 𝒳, V x j = 0

/-- Definitional unfolding of `IsOrthonormalContrastMatrix`. -/
theorem isOrthonormalContrastMatrix_def {𝒳 ι : Type*} [Fintype 𝒳] [DecidableEq ι]
    (V : Matrix 𝒳 ι ℝ) :
    IsOrthonormalContrastMatrix V = (Vᵀ * V = 1 ∧ ∀ j : ι, ∑ x : 𝒳, V x j = 0) := by
  rfl

/-- Coordinatewise characterization of `IsOrthonormalContrastMatrix`. -/
theorem isOrthonormalContrastMatrix_iff {𝒳 ι : Type*} [Fintype 𝒳] [DecidableEq ι]
    (V : Matrix 𝒳 ι ℝ) :
    IsOrthonormalContrastMatrix V ↔
      (∀ j k : ι, ∑ x : 𝒳, V x j * V x k = if j = k then 1 else 0) ∧
        ∀ j : ι, ∑ x : 𝒳, V x j = 0 := by
  rw [isOrthonormalContrastMatrix_def]
  refine and_congr_left fun _ ↦ ?_
  constructor
  · intro h j k
    have hjk := congr_arg (fun M : Matrix ι ι ℝ ↦ M j k) h
    simpa [Matrix.mul_apply, Matrix.one_apply, eq_comm] using hjk
  · intro h
    ext j k
    simpa [Matrix.mul_apply, Matrix.one_apply, eq_comm] using h j k

/-- The basis-explicit isometric log-ratio (ILR) coordinate map
$\boldsymbol{\ell}_V(\boldsymbol{p}) = V^\top \log \boldsymbol{p}$. -/
def ilrCoord {𝒳 ι : Type*} [Fintype 𝒳] (V : Matrix 𝒳 ι ℝ)
    (p : EuclideanSpace ℝ 𝒳) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun j ↦ ∑ x : 𝒳, V x j * Real.log (p x))

/-- Definitional unfolding of `ilrCoord`. -/
theorem ilrCoord_def {𝒳 ι : Type*} [Fintype 𝒳] (V : Matrix 𝒳 ι ℝ)
    (p : EuclideanSpace ℝ 𝒳) :
    ilrCoord V p = WithLp.toLp 2 (fun j ↦ ∑ x : 𝒳, V x j * Real.log (p x)) := by
  rfl

/-- Coordinate evaluation of `ilrCoord`. -/
@[simp]
theorem ilrCoord_apply {𝒳 ι : Type*} [Fintype 𝒳] (V : Matrix 𝒳 ι ℝ)
    (p : EuclideanSpace ℝ 𝒳) (j : ι) :
    ilrCoord V p j = ∑ x : 𝒳, V x j * Real.log (p x) := by
  rfl

/-- The basis-explicit ILR inverse map
$\boldsymbol{\ell}_V^{-1}(\boldsymbol{z}) =
\exp(V\boldsymbol{z}) / (\mathbf{1}^\top \exp(V\boldsymbol{z}))$. -/
def ilrInv {𝒳 ι : Type*} [Fintype 𝒳] [Fintype ι] (V : Matrix 𝒳 ι ℝ)
    (z : EuclideanSpace ℝ ι) : EuclideanSpace ℝ 𝒳 :=
  TauCeti.Probability.dirichletNormalize (fun x ↦ Real.exp (∑ j : ι, V x j * z j))

/-- Definitional unfolding of `ilrInv`. -/
theorem ilrInv_def {𝒳 ι : Type*} [Fintype 𝒳] [Fintype ι] (V : Matrix 𝒳 ι ℝ)
    (z : EuclideanSpace ℝ ι) :
    ilrInv V z =
      TauCeti.Probability.dirichletNormalize (fun x ↦ Real.exp (∑ j : ι, V x j * z j)) := by
  rfl

/-- Coordinate evaluation of `ilrInv`. -/
@[simp]
theorem ilrInv_apply {𝒳 ι : Type*} [Fintype 𝒳] [Fintype ι] (V : Matrix 𝒳 ι ℝ)
    (z : EuclideanSpace ℝ ι) (x : 𝒳) :
    ilrInv V z x =
      Real.exp (∑ j : ι, V x j * z j) / ∑ y : 𝒳, Real.exp (∑ j : ι, V y j * z j) := by
  rw [ilrInv_def, TauCeti.Probability.dirichletNormalize_apply]

/-- When $\mathcal{X}$ is nonempty, `ilrInv V z` lies in the open simplex. -/
theorem ilrInv_mem_openSimplex {𝒳 ι : Type*} [Fintype 𝒳] [Nonempty 𝒳] [Fintype ι]
    (V : Matrix 𝒳 ι ℝ) (z : EuclideanSpace ℝ ι) :
    ilrInv V z ∈ openSimplex 𝒳 := by
  have hD : 0 < ∑ y : 𝒳, Real.exp (∑ j : ι, V y j * z j) :=
    Finset.sum_pos (fun y _ ↦ Real.exp_pos _) Finset.univ_nonempty
  rw [mem_openSimplex_iff]
  refine ⟨fun x ↦ ?_, ?_⟩
  · rw [ilrInv_apply]
    exact div_pos (Real.exp_pos _) hD
  · rw [ilrInv_def]
    exact TauCeti.Probability.sum_dirichletNormalize hD.ne'

/-- For any orthonormal contrast matrix $V$, `ilrCoord V` is a left inverse to `ilrInv V`. -/
theorem ilrCoord_ilrInv {𝒳 ι : Type*} [Fintype 𝒳] [Fintype ι] [DecidableEq ι]
    {V : Matrix 𝒳 ι ℝ} (hV : IsOrthonormalContrastMatrix V) (z : EuclideanSpace ℝ ι) :
    ilrCoord V (ilrInv V z) = z := by
  obtain ⟨hGram, hzero⟩ := (isOrthonormalContrastMatrix_iff V).mp hV
  ext j
  have hX : Nonempty 𝒳 := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have hjj := hGram j j
    simp at hjj
  set D : ℝ := ∑ y : 𝒳, Real.exp (∑ k : ι, V y k * z k)
  have hD : 0 < D := Finset.sum_pos (fun y _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hlog (x : 𝒳) :
      Real.log (ilrInv V z x) = (∑ k : ι, V x k * z k) - Real.log D := by
    rw [ilrInv_apply, Real.log_div (Real.exp_pos _).ne' hD.ne', Real.log_exp]
  rw [ilrCoord_apply]
  simp_rw [hlog, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hzero j, zero_mul, sub_zero]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm (k : ι) :
      (∑ x : 𝒳, V x j * (V x k * z k)) = (if j = k then 1 else 0) * z k := by
    simp_rw [← mul_assoc, ← Finset.sum_mul, hGram j k]
  simp_rw [hterm]
  simp

/-- The centered log-ratio (CLR) map on $\mathbb{R}^{\mathcal{X}}$, projecting $\log \boldsymbol{p}$
orthogonally onto the zero-sum hyperplane. -/
def centeredLog {𝒳 : Type*} [Fintype 𝒳] (p : EuclideanSpace ℝ 𝒳) : EuclideanSpace ℝ 𝒳 :=
  WithLp.toLp 2 (fun x ↦ Real.log (p x) - (∑ y : 𝒳, Real.log (p y)) / (Fintype.card 𝒳 : ℝ))

/-- Definitional unfolding of `centeredLog`. -/
theorem centeredLog_def {𝒳 : Type*} [Fintype 𝒳] (p : EuclideanSpace ℝ 𝒳) :
    centeredLog p =
      WithLp.toLp 2
        (fun x ↦ Real.log (p x) - (∑ y : 𝒳, Real.log (p y)) / (Fintype.card 𝒳 : ℝ)) := by
  rfl

/-- Coordinate evaluation of `centeredLog`. -/
@[simp]
theorem centeredLog_apply {𝒳 : Type*} [Fintype 𝒳] (p : EuclideanSpace ℝ 𝒳) (x : 𝒳) :
    centeredLog p x = Real.log (p x) - (∑ y : 𝒳, Real.log (p y)) / (Fintype.card 𝒳 : ℝ) := by
  rfl

private def contrastSubspace (𝒳 : Type*) [Fintype 𝒳] : Submodule ℝ (EuclideanSpace ℝ 𝒳) :=
  (Submodule.span ℝ {WithLp.toLp 2 (fun _ : 𝒳 ↦ (1 : ℝ))})ᗮ

private lemma finrank_contrastSubspace {𝒳 ι : Type*} [Fintype 𝒳] [Fintype ι]
    (hcard : Fintype.card ι + 1 = Fintype.card 𝒳) :
    Module.finrank ℝ (contrastSubspace 𝒳) = Fintype.card ι := by
  let ones : EuclideanSpace ℝ 𝒳 := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  have hones_ne : ones ≠ 0 := by
    intro h0
    obtain ⟨x₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card 𝒳)
    have h0' := congr_arg (fun f : EuclideanSpace ℝ 𝒳 ↦ f x₀) h0
    simp [ones] at h0'
  have hspan_ones : Module.finrank ℝ (Submodule.span ℝ {ones}) = 1 :=
    finrank_span_singleton hones_ne
  have hadd := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {ones})
  have hfin_amb : Module.finrank ℝ (EuclideanSpace ℝ 𝒳) = Fintype.card 𝒳 :=
    finrank_euclideanSpace
  change Module.finrank ℝ (Submodule.span ℝ {ones}) +
    Module.finrank ℝ (contrastSubspace 𝒳) = Module.finrank ℝ (EuclideanSpace ℝ 𝒳) at hadd
  omega

/-- Whenever $|\iota| + 1 = |\mathcal{X}|$, there exists an orthonormal contrast matrix
$V \in \mathbb{R}^{\mathcal{X} \times \iota}$ satisfying `IsOrthonormalContrastMatrix V`. -/
theorem exists_isOrthonormalContrastMatrix {𝒳 ι : Type*} [Fintype 𝒳] [Fintype ι] [DecidableEq ι]
    (hcard : Fintype.card ι + 1 = Fintype.card 𝒳) :
    ∃ V : Matrix 𝒳 ι ℝ, IsOrthonormalContrastMatrix V := by
  have hfin : Module.finrank ℝ (contrastSubspace 𝒳) = Fintype.card ι :=
    finrank_contrastSubspace hcard
  let e : Fin (Module.finrank ℝ (contrastSubspace 𝒳)) ≃ ι :=
    (finCongr hfin).trans (Fintype.equivFin ι).symm
  let b : OrthonormalBasis ι ℝ (contrastSubspace 𝒳) :=
    (stdOrthonormalBasis ℝ (contrastSubspace 𝒳)).reindex e
  refine ⟨fun x j ↦ (b j : EuclideanSpace ℝ 𝒳) x, (isOrthonormalContrastMatrix_iff _).mpr ⟨?_, ?_⟩⟩
  · intro j k
    have hon := orthonormal_iff_ite.mp b.orthonormal k j
    change inner ℝ (b k : EuclideanSpace ℝ 𝒳) (b j : EuclideanSpace ℝ 𝒳) =
      if k = j then 1 else 0 at hon
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hon
    simpa [dotProduct, eq_comm] using hon
  · intro j
    have hmem :
        ((b j : contrastSubspace 𝒳) : EuclideanSpace ℝ 𝒳) ∈
          (Submodule.span ℝ {WithLp.toLp 2 (fun _ : 𝒳 ↦ (1 : ℝ))})ᗮ := (b j).property
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left,
      EuclideanSpace.inner_eq_star_dotProduct] at hmem
    simpa [dotProduct] using hmem

private lemma centeredLog_mem_contrastSubspace {𝒳 : Type*} [Fintype 𝒳]
    (hpos : 0 < Fintype.card 𝒳) (p : EuclideanSpace ℝ 𝒳) :
    centeredLog p ∈ contrastSubspace 𝒳 := by
  rw [contrastSubspace, Submodule.mem_orthogonal_singleton_iff_inner_left]
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, one_mul, centeredLog_apply]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hc : (Fintype.card 𝒳 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  rw [mul_div_cancel₀ _ hc, sub_self]

private noncomputable def contrastOrthonormalBasis {𝒳 ι : Type*} [Fintype 𝒳] [Fintype ι]
    [DecidableEq ι] {V : Matrix 𝒳 ι ℝ} (hV : IsOrthonormalContrastMatrix V)
    (hcard : Fintype.card ι + 1 = Fintype.card 𝒳) :
    OrthonormalBasis ι ℝ (contrastSubspace 𝒳) := by
  obtain ⟨hGram, hzero⟩ := (isOrthonormalContrastMatrix_iff V).mp hV
  let ones : EuclideanSpace ℝ 𝒳 := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  have hv_mem (j : ι) : WithLp.toLp 2 (fun x ↦ V x j) ∈ contrastSubspace 𝒳 := by
    rw [contrastSubspace, Submodule.mem_orthogonal_singleton_iff_inner_left,
      EuclideanSpace.inner_eq_star_dotProduct]
    simpa [ones, dotProduct] using hzero j
  let vH : ι → contrastSubspace 𝒳 := fun j ↦ ⟨WithLp.toLp 2 (fun x ↦ V x j), hv_mem j⟩
  have hon : Orthonormal ℝ vH := by
    rw [orthonormal_iff_ite]
    intro j k
    change inner ℝ (WithLp.toLp 2 (fun x ↦ V x j)) (WithLp.toLp 2 (fun x ↦ V x k)) =
      if j = k then 1 else 0
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simpa [dotProduct, mul_comm] using hGram j k
  have hfin_H : Module.finrank ℝ (contrastSubspace 𝒳) = Fintype.card ι :=
    finrank_contrastSubspace hcard
  have htop : ⊤ ≤ Submodule.span ℝ (Set.range vH) :=
    (hon.linearIndependent.span_eq_top_of_card_eq_finrank' hfin_H.symm).ge
  exact OrthonormalBasis.mk hon htop

private lemma contrastOrthonormalBasis_repr_centeredLog {𝒳 ι : Type*} [Fintype 𝒳] [Fintype ι]
    [DecidableEq ι] {V : Matrix 𝒳 ι ℝ} (hV : IsOrthonormalContrastMatrix V)
    (hcard : Fintype.card ι + 1 = Fintype.card 𝒳) (p : EuclideanSpace ℝ 𝒳) :
    (contrastOrthonormalBasis hV hcard).repr
      ⟨centeredLog p, centeredLog_mem_contrastSubspace (by omega) p⟩ = ilrCoord V p := by
  obtain ⟨_, hzero⟩ := (isOrthonormalContrastMatrix_iff V).mp hV
  ext j
  rw [OrthonormalBasis.repr_apply_apply]
  dsimp only [contrastOrthonormalBasis]
  rw [OrthonormalBasis.coe_mk]
  change inner ℝ (WithLp.toLp 2 (fun x ↦ V x j)) (centeredLog p) = ilrCoord V p j
  rw [EuclideanSpace.inner_eq_star_dotProduct, ilrCoord_apply]
  simp only [star_trivial, dotProduct, centeredLog_apply]
  let v : 𝒳 → ℝ := fun x ↦ V x j
  change
    (∑ x : 𝒳, (Real.log (p x) - (∑ y : 𝒳, Real.log (p y)) / (Fintype.card 𝒳 : ℝ)) * v x) =
      ∑ x : 𝒳, v x * Real.log (p x)
  simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hv0 : ∑ x : 𝒳, v x = 0 := hzero j
  rw [hv0, mul_zero, sub_zero]
  exact Finset.sum_congr rfl fun x _ ↦ mul_comm _ _

/-- For an orthonormal contrast matrix $V \in \mathbb{R}^{\mathcal{X} \times \iota}$ with
$|\iota| + 1 = |\mathcal{X}|$, the Euclidean norm of `ilrCoord V p` equals the norm of
`centeredLog p`. -/
theorem norm_ilrCoord_eq_norm_centeredLog {𝒳 ι : Type*} [Fintype 𝒳] [Fintype ι] [DecidableEq ι]
    {V : Matrix 𝒳 ι ℝ} (hV : IsOrthonormalContrastMatrix V)
    (hcard : Fintype.card ι + 1 = Fintype.card 𝒳) (p : EuclideanSpace ℝ 𝒳) :
    ‖ilrCoord V p‖ = ‖centeredLog p‖ := by
  have hpos : 0 < Fintype.card 𝒳 := by omega
  rw [← contrastOrthonormalBasis_repr_centeredLog hV hcard p,
    LinearIsometryEquiv.norm_map]
  rfl

/-- For an orthonormal contrast matrix $V \in \mathbb{R}^{\mathcal{X} \times \iota}$ with
$|\iota| + 1 = |\mathcal{X}|$, `ilrCoord V` preserves pairwise distances with respect to
`centeredLog`. -/
theorem norm_ilrCoord_sub_eq {𝒳 ι : Type*} [Fintype 𝒳] [Fintype ι] [DecidableEq ι]
    {V : Matrix 𝒳 ι ℝ} (hV : IsOrthonormalContrastMatrix V)
    (hcard : Fintype.card ι + 1 = Fintype.card 𝒳) (p q : EuclideanSpace ℝ 𝒳) :
    ‖ilrCoord V p - ilrCoord V q‖ = ‖centeredLog p - centeredLog q‖ := by
  have hpos : 0 < Fintype.card 𝒳 := by omega
  set hp := centeredLog_mem_contrastSubspace hpos p
  set hq := centeredLog_mem_contrastSubspace hpos q
  rw [← contrastOrthonormalBasis_repr_centeredLog hV hcard p,
    ← contrastOrthonormalBasis_repr_centeredLog hV hcard q, ← map_sub,
    LinearIsometryEquiv.norm_map]
  rfl

/-- For an orthonormal contrast matrix $V \in \mathbb{R}^{\mathcal{X} \times \iota}$ with
$|\iota| + 1 = |\mathcal{X}|$, `ilrInv V` is a left inverse to `ilrCoord V` on `openSimplex 𝒳`. -/
theorem ilrInv_ilrCoord {𝒳 ι : Type*} [Fintype 𝒳] [Fintype ι] [DecidableEq ι]
    {V : Matrix 𝒳 ι ℝ} (hV : IsOrthonormalContrastMatrix V)
    (hcard : Fintype.card ι + 1 = Fintype.card 𝒳) {p : EuclideanSpace ℝ 𝒳}
    (hp : p ∈ openSimplex 𝒳) :
    ilrInv V (ilrCoord V p) = p := by
  rw [mem_openSimplex_iff] at hp
  have hpos : 0 < Fintype.card 𝒳 := by omega
  set b := contrastOrthonormalBasis hV hcard
  set w : contrastSubspace 𝒳 := ⟨centeredLog p, centeredLog_mem_contrastSubspace hpos p⟩
  have hsum_w : (∑ j : ι, b.repr w j • (b j : EuclideanSpace ℝ 𝒳)) = centeredLog p := by
    have h := congrArg Subtype.val (b.sum_repr w)
    simpa [Submodule.coe_sum, SetLike.val_smul] using h
  have hVz (x : 𝒳) :
      (∑ j : ι, V x j * ilrCoord V p j) =
        Real.log (p x) - (∑ y : 𝒳, Real.log (p y)) / (Fintype.card 𝒳 : ℝ) := by
    have hx := congr_arg (fun f : EuclideanSpace ℝ 𝒳 ↦ f x) hsum_w
    have hrepr : b.repr w = ilrCoord V p := contrastOrthonormalBasis_repr_centeredLog hV hcard p
    rw [hrepr] at hx
    simpa [b, contrastOrthonormalBasis, mul_comm] using hx
  set c : ℝ := Real.exp (-((∑ y : 𝒳, Real.log (p y)) / (Fintype.card 𝒳 : ℝ)))
  have hexp (x : 𝒳) :
      Real.exp (∑ j : ι, V x j * ilrCoord V p j) = c * p x := by
    rw [hVz x, sub_eq_neg_add, Real.exp_add, Real.exp_log (hp.1 x)]
  rw [ilrInv_def]
  simp_rw [hexp]
  rw [TauCeti.Probability.dirichletNormalize_const_mul (Real.exp_ne_zero _)]
  ext x
  rw [TauCeti.Probability.dirichletNormalize_apply, hp.2, div_one]

/-- Explicit $\ell_1$-to-$\ell_2$ Lipschitz bound for isometric log-ratio coordinates `ilrCoord V`
on `compactInteriorSimplex 𝒳 ε` (`0 < ε`):
`‖ilrCoord V p - ilrCoord V q‖ ≤ (1 / ε) * EuclideanSpace.l1Norm (p - q)`. -/
theorem lipschitz_ilrCoord_on_compactInteriorSimplex
    {𝒳 ι : Type*} [Fintype 𝒳] [Fintype ι] [DecidableEq ι]
    {V : Matrix 𝒳 ι ℝ} (hV : IsOrthonormalContrastMatrix V)
    (hcard : Fintype.card ι + 1 = Fintype.card 𝒳)
    {ε : ℝ} (hε : 0 < ε) {p q : EuclideanSpace ℝ 𝒳}
    (hp : p ∈ compactInteriorSimplex 𝒳 ε) (hq : q ∈ compactInteriorSimplex 𝒳 ε) :
    ‖ilrCoord V p - ilrCoord V q‖ ≤ (1 / ε) * EuclideanSpace.l1Norm (p - q) := by
  rw [mem_compactInteriorSimplex_iff] at hp hq
  have hpos : 0 < Fintype.card 𝒳 := by omega
  rw [norm_ilrCoord_sub_eq hV hcard p q]
  let u : EuclideanSpace ℝ 𝒳 := centeredLog p - centeredLog q
  let v : EuclideanSpace ℝ 𝒳 := WithLp.toLp 2 (fun x ↦ Real.log (p x) - Real.log (q x))
  let ones : EuclideanSpace ℝ 𝒳 := WithLp.toLp 2 (fun _ : 𝒳 ↦ (1 : ℝ))
  let c : ℝ := (∑ y : 𝒳, (Real.log (p y) - Real.log (q y))) / (Fintype.card 𝒳 : ℝ)
  have hu_mem : u ∈ contrastSubspace 𝒳 :=
    Submodule.sub_mem _ (centeredLog_mem_contrastSubspace hpos p)
      (centeredLog_mem_contrastSubspace hpos q)
  have hu_orth : ⟪u, c • ones⟫ = 0 := by
    rw [inner_smul_right,
      (Submodule.mem_orthogonal_singleton_iff_inner_left.mp hu_mem), mul_zero]
  have huv : u + c • ones = v := by
    ext x
    simp only [u, v, ones, c, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      mul_one, centeredLog_apply]
    rw [Finset.sum_sub_distrib, sub_div]
    ring
  have hu_le_v : ‖u‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [← huv, norm_add_sq_real, hu_orth, mul_zero, add_zero]
    linarith [sq_nonneg ‖c • ones‖]
  have hv_le : ‖v‖ ^ 2 ≤ ((1 / ε) * EuclideanSpace.l1Norm (p - q)) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      ∑ x : 𝒳, (v x) ^ 2 ≤ ∑ x : 𝒳, (|p x - q x| / ε) ^ 2 := by
        refine Finset.sum_le_sum fun x _ ↦ ?_
        have hcoord : |v x| ≤ |p x - q x| / ε :=
          abs_log_sub_log_le_div hε (hp.2 x) (hq.2 x)
        rw [← sq_abs (v x)]
        exact pow_le_pow_left₀ (abs_nonneg _) hcoord 2
      _ ≤ (∑ x : 𝒳, |p x - q x| / ε) ^ 2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg fun x _ ↦ div_nonneg (abs_nonneg _) hε.le
      _ = ((1 / ε) * EuclideanSpace.l1Norm (p - q)) ^ 2 := by
        rw [← Finset.sum_div, EuclideanSpace.l1Norm_def]
        congr 1
        simp_rw [PiLp.sub_apply]
        ring
  have hrhs_nonneg : 0 ≤ (1 / ε) * EuclideanSpace.l1Norm (p - q) :=
    mul_nonneg (div_nonneg zero_le_one hε.le) (EuclideanSpace.l1Norm_nonneg (p - q))
  exact (sq_le_sq₀ (norm_nonneg u) hrhs_nonneg).mp (hu_le_v.trans hv_le)

/-- Existence of an $\ell_1$-to-$\ell_2$ Lipschitz constant for isometric log-ratio coordinates
`ilrCoord V` on any compact subset of `openSimplex 𝒳`. -/
theorem exists_lipschitz_ilrCoord_of_isCompact
    {𝒳 ι : Type*} [Fintype 𝒳] [Fintype ι] [DecidableEq ι]
    {V : Matrix 𝒳 ι ℝ} (hV : IsOrthonormalContrastMatrix V)
    (hcard : Fintype.card ι + 1 = Fintype.card 𝒳)
    {S : Set (EuclideanSpace ℝ 𝒳)} (hS_compact : IsCompact S)
    (hS_sub : S ⊆ openSimplex 𝒳) :
    ∃ L_lr : ℝ, 0 ≤ L_lr ∧ ∀ p ∈ S, ∀ q ∈ S,
      ‖ilrCoord V p - ilrCoord V q‖ ≤ L_lr * EuclideanSpace.l1Norm (p - q) := by
  by_cases hS_ne : S.Nonempty
  · have hX : Nonempty 𝒳 := Fintype.card_pos_iff.mp (by omega)
    have hcont :
        Continuous (fun p : EuclideanSpace ℝ 𝒳 ↦
          Finset.univ.inf' Finset.univ_nonempty (fun x ↦ p x)) :=
      Continuous.finset_inf'_apply Finset.univ_nonempty fun x _ ↦
        PiLp.continuous_apply 2 (fun _ : 𝒳 ↦ ℝ) x
    obtain ⟨pMin, hpMin_mem, hpMin_le⟩ := hS_compact.exists_isMinOn hS_ne hcont.continuousOn
    set ε : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun x ↦ pMin x)
    have hε : 0 < ε := by
      obtain ⟨x₀, -, hx₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun x ↦ pMin x)
      change 0 < Finset.univ.inf' Finset.univ_nonempty (fun x ↦ pMin x)
      rw [hx₀]
      exact ((mem_openSimplex_iff.mp (hS_sub hpMin_mem)).1 x₀)
    have hS_sub_eps : S ⊆ compactInteriorSimplex 𝒳 ε := fun p hp ↦
      (mem_compactInteriorSimplex_iff).mpr
        ⟨hS_sub hp, fun x ↦ (hpMin_le hp).trans (Finset.inf'_le _ (Finset.mem_univ x))⟩
    refine ⟨1 / ε, div_nonneg zero_le_one hε.le, fun p hp q hq ↦ ?_⟩
    exact lipschitz_ilrCoord_on_compactInteriorSimplex hV hcard hε
      (hS_sub_eps hp) (hS_sub_eps hq)
  · rw [Set.not_nonempty_iff_eq_empty] at hS_ne
    subst hS_ne
    exact ⟨0, le_rfl, fun _ hp ↦ hp.elim⟩

end Papers.arxiv_2607_17447

end
