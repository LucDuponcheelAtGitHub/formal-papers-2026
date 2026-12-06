module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedikt Klein, Mario Ohlberger, Thomas
   Schuster, "Adaptive Reduced-Basis Trust-Region Methods for Defect Identification in Elastic
   Materials", arXiv:2605.19896 (v1), https://arxiv.org/abs/2605.19896. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.EllipticBoundarySystems.ConvexDomainExt
public import PaperLib.Analysis.EllipticBoundarySystems.KornClampedProof
public import PaperLib.Analysis.EllipticBoundarySystems.MixedPoincareTrace
public import Mathlib.LinearAlgebra.Matrix.Trace

import PaperLib.Analysis.Sobolev.Duality.Basic
import Mathlib.Analysis.Convex.Basic
import TauCeti.Analysis.Sobolev.W1p.Zero

/-!
# Clamped 3D Elastic Domain, Admissible Parameter Box, and Frobenius Calculus (`arXiv:2605.19896v1`)

Formalization of the spatial domain, mixed-Dirichlet Sobolev spaces
$V = H^1_{\Gamma_D}(\Omega; \mathbb{R}^3)$, pivot Hilbert space $H = L^2(\Omega; \mathbb{R}^3)$,
Gelfand triple embedding, Korn and mixed Poincaré inequalities, box-constrained parameter set
$\mathscr{Q}_{\mathrm{ad}}$, and $3 \times 3$
matrix Frobenius inner-product calculus from Section 2.1 of *Adaptive Reduced-Basis Trust-Region
Methods for Defect Identification in Elastic Materials* (`arXiv:2605.19896v1`) under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2605_19896.ElasticBodyConfig`: bounded open connected Lipschitz domain
  $\Omega \subset \mathbb{R}^3$, clamped boundary piece $\Gamma_D \subseteq \partial\Omega$ with
  positive 2D surface measure, and mass density $\rho > 0$.
* `Papers.arxiv_2605_19896.StateV`, `Papers.arxiv_2605_19896.PivotH`,
  `Papers.arxiv_2605_19896.pivotMap`, `Papers.arxiv_2605_19896.pivotMap_injective`,
  `Papers.arxiv_2605_19896.pivotMap_denseRange`, `Papers.arxiv_2605_19896.exists_clampedKorn`,
  `Papers.arxiv_2605_19896.exists_mixedPoincare`: Gelfand triple and coercivity inequalities.
* `Papers.arxiv_2605_19896.ParamQ`, `Papers.arxiv_2605_19896.Qad`,
  `Papers.arxiv_2605_19896.isClosed_Qad`, `Papers.arxiv_2605_19896.convex_Qad`,
  `Papers.arxiv_2605_19896.isCompact_Qad`, `Papers.arxiv_2605_19896.nonempty_Qad_iff`:
  box-constrained admissible parameter set (`\eqref{eq:ad_param_set}`).
* `Papers.arxiv_2605_19896.symPart3`, `Papers.arxiv_2605_19896.frobeniusInner`,
  `Papers.arxiv_2605_19896.frobeniusNormSq`: symmetric matrix and Frobenius calculus.
* `Papers.arxiv_2605_19896.unitBox3Config`: concrete 3D clamped unit-cube domain witness.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2605.19896v1`), Section 2.1: domain assumptions, Gelfand triple
$V \hookrightarrow H \hookrightarrow V^*$, Korn/Poincaré inequalities, and admissible set
`\eqref{eq:ad_param_set}`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_19896

open Bornology MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace Matrix NNReal

/-! ### 1. Clamped 3D Elasticity Domain, Gelfand Triple, Korn, and Mixed Poincaré -/

section DomainAndSpaces

/-- Physical domain and mixed-Dirichlet clamping configuration for a 3D elastic body
`\Omega \subset \mathbb{R}^3` with homogeneous positive mass density `\rho > 0`. -/
structure ElasticBodyConfig where
  /-- Bounded open connected Lipschitz spatial domain `\Omega \subset \mathbb{R}^3`. -/
  Ω : Opens (EuclideanSpace ℝ (Fin 3))
  /-- Bounded Lipschitz regularity of `\Omega`. -/
  hbdd_lipschitz : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 3)))
  /-- Connectedness of `\Omega`. -/
  hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin 3)))
  /-- Clamped Dirichlet boundary piece `\Gamma_D \subset \partial\Omega`. -/
  ΓD : Set (EuclideanSpace ℝ (Fin 3))
  /-- Measurability of `\Gamma_D`. -/
  hΓD_meas : MeasurableSet ΓD
  /-- Boundary inclusion `\Gamma_D \subseteq \partial\Omega`. -/
  hΓD_sub : ΓD ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin 3)))
  /-- Positivity of the 2D Euclidean surface measure on `\Gamma_D`. -/
  hΓD_pos :
    0 < TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin 3))) ΓD
  /-- Homogeneous mass density `\rho > 0`. -/
  ρ : ℝ
  /-- Strict positivity of the mass density. -/
  hρ_pos : 0 < ρ

/-- Boundedness of the spatial domain `\Omega`. -/
theorem ElasticBodyConfig.isBounded (cfg : ElasticBodyConfig) :
    IsBounded (cfg.Ω : Set (EuclideanSpace ℝ (Fin 3))) :=
  (isBoundedLipschitzDomain_iff.mp cfg.hbdd_lipschitz).1

/-- Finiteness of Lebesgue measure on `\Omega`. -/
theorem ElasticBodyConfig.measure_lt_top (cfg : ElasticBodyConfig) :
    volume (cfg.Ω : Set (EuclideanSpace ℝ (Fin 3))) < ⊤ :=
  cfg.isBounded.measure_lt_top

/-- Finiteness of the restricted Lebesgue measure on `\Omega`. -/
theorem ElasticBodyConfig.isFiniteMeasure (cfg : ElasticBodyConfig) :
    IsFiniteMeasure (volume.restrict (cfg.Ω : Set (EuclideanSpace ℝ (Fin 3)))) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact cfg.measure_lt_top⟩

/-- Clamped displacement Sobolev space `V = H¹_{\Gamma_D}(\Omega; \mathbb{R}^3)`. -/
abbrev StateV (cfg : ElasticBodyConfig) :=
  TauCeti.PDE.MixedDirichletH1Vec (d := 3) (by omega) cfg.hbdd_lipschitz cfg.ΓD

/-- Inner product space instance on `StateV cfg` inherited from `SobolevH1Vec cfg.Ω`. -/
scoped instance instInnerProductSpaceStateV (cfg : ElasticBodyConfig) :
    InnerProductSpace ℝ (StateV cfg) :=
  @Submodule.innerProductSpace ℝ (TauCeti.PDE.SobolevH1Vec cfg.Ω) _ _ _ (StateV cfg)

/-- Separable space instance on `StateV cfg` derived via subtype second-countability. -/
scoped instance instSeparableSpaceStateV (cfg : ElasticBodyConfig) :
    TopologicalSpace.SeparableSpace (StateV cfg) := by
  have : SecondCountableTopology (TauCeti.W1p volume cfg.Ω 2) :=
    TauCeti.W1p.secondCountableTopology (by norm_num)
  have : SecondCountableTopology (TauCeti.PDE.SobolevH1Vec cfg.Ω) := inferInstance
  have : SecondCountableTopology (StateV cfg) :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  exact TopologicalSpace.SecondCountableTopology.to_separableSpace

/-- Pivot Hilbert space `H = L²(\Omega; \mathbb{R}^3)`. -/
abbrev PivotH (cfg : ElasticBodyConfig) :=
  PiLp 2 (fun _ : Fin 3 ↦
    Lp ℝ 2 (volume.restrict (cfg.Ω : Set (EuclideanSpace ℝ (Fin 3)))))

/-- Canonical continuous linear embedding `V \hookrightarrow H` of the Gelfand triple. -/
def pivotMap (cfg : ElasticBodyConfig) : StateV cfg →L[ℝ] PivotH cfg :=
  TauCeti.PDE.sobolevH1VecValueL.comp
    (TauCeti.PDE.mixedDirichletSubmodule (d := 3) (by omega) cfg.hbdd_lipschitz cfg.ΓD).subtypeL

/-- Explicit composition formula for `pivotMap cfg`. -/
theorem pivotMap_def (cfg : ElasticBodyConfig) :
    pivotMap cfg = TauCeti.PDE.sobolevH1VecValueL.comp
      (TauCeti.PDE.mixedDirichletSubmodule (d := 3) (by omega)
        cfg.hbdd_lipschitz cfg.ΓD).subtypeL := by rfl

/-- Vector-level agreement of `pivotMap cfg u` with `TauCeti.PDE.sobolevH1VecValueL`. -/
theorem pivotMap_eq_sobolevH1VecValueL (cfg : ElasticBodyConfig) (u : StateV cfg) :
    pivotMap cfg u = TauCeti.PDE.sobolevH1VecValueL (u : TauCeti.PDE.SobolevH1Vec cfg.Ω) := by
  rfl

@[simp]
theorem pivotMap_apply (cfg : ElasticBodyConfig) (u : StateV cfg) (i : Fin 3) :
    pivotMap cfg u i = TauCeti.W1p.value ((u : TauCeti.PDE.SobolevH1Vec cfg.Ω) i) := by
  rw [pivotMap_eq_sobolevH1VecValueL, TauCeti.PDE.sobolevH1VecValueL_apply]

/-- The Gelfand triple inclusion `pivotMap cfg` is non-expansive (`‖u‖_H ≤ ‖u‖_V`). -/
theorem norm_pivotMap_le (cfg : ElasticBodyConfig) (u : StateV cfg) :
    ‖pivotMap cfg u‖ ≤ ‖u‖ := by
  rw [pivotMap_def, ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL,
    Submodule.coe_subtype]
  exact (TauCeti.PDE.norm_sobolevH1VecValueL_le (u : TauCeti.PDE.SobolevH1Vec cfg.Ω)).trans_eq
    (Submodule.norm_coe u).symm

/-- Injectivity of the Gelfand triple inclusion `V \hookrightarrow H`. -/
theorem pivotMap_injective (cfg : ElasticBodyConfig) :
    Function.Injective (pivotMap cfg) := by
  intro u v huv
  apply Subtype.ext
  refine PiLp.ext fun i ↦ TauCeti.W1p.ext_value ?_
  simpa only [pivotMap_apply] using congrArg (fun w : PivotH cfg ↦ w i) huv

/-- Density of `V \hookrightarrow H` in `H = L²(\Omega; \mathbb{R}^3)`. -/
theorem pivotMap_denseRange (cfg : ElasticBodyConfig) :
    DenseRange (pivotMap cfg) := by
  rw [Metric.denseRange_iff]
  intro y ε hε
  have hcoord : ∀ i : Fin 3, ∃ w : TauCeti.W1p0 volume cfg.Ω 2,
      dist (y i) (TauCeti.W1p0.valueL w) < ε / 2 := fun i ↦
    Metric.denseRange_iff.mp
      (TauCeti.W1p0.denseRange_valueL_two (mu := volume) (Omega := cfg.Ω)) (y i) (ε / 2)
      (half_pos hε)
  choose w hw using hcoord
  let w₀ : TauCeti.PDE.SobolevH10Vec cfg.Ω := WithLp.toLp 2 w
  let u : StateV cfg :=
    ⟨TauCeti.PDE.sobolevH10VecInclL w₀,
      TauCeti.PDE.sobolevH10VecInclL_mem_mixedDirichletSubmodule
        (by omega) cfg.hbdd_lipschitz cfg.ΓD w₀⟩
  refine ⟨u, ?_⟩
  rw [dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) hε.le, PiLp.norm_sq_eq_of_L2]
  have hterm : ∀ i : Fin 3, ‖(y - pivotMap cfg u) i‖ ^ 2 < (ε / 2) ^ 2 := by
    intro i
    rw [PiLp.sub_apply, ← dist_eq_norm, pivotMap_apply]
    have hval : TauCeti.W1p.value ((u : TauCeti.PDE.SobolevH1Vec cfg.Ω) i) =
        TauCeti.W1p0.valueL (w i) := by
      change TauCeti.W1p.value (TauCeti.PDE.sobolevH10VecInclL w₀ i) = _
      rw [TauCeti.PDE.sobolevH10VecInclL_apply, TauCeti.W1p0.valueL_apply]
    rw [hval]
    exact pow_lt_pow_left₀ (hw i) dist_nonneg two_ne_zero
  calc ∑ i : Fin 3, ‖(y - pivotMap cfg u) i‖ ^ 2
      < ∑ _ : Fin 3, (ε / 2) ^ 2 :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hterm i
    _ = 3 * (ε / 2) ^ 2 := by simp
    _ < ε ^ 2 := by nlinarith [sq_pos_of_pos hε]

/-- **Clamped First Korn Inequality on `StateV cfg`**: `∃ c_K > 0, c_K ‖u‖_V² ≤ ‖ε(u)‖_{L²}²`. -/
theorem exists_clampedKorn (cfg : ElasticBodyConfig) :
    ∃ cK : ℝ, 0 < cK ∧ ∀ u : StateV cfg,
      cK * ‖u‖ ^ 2 ≤
        ‖TauCeti.PDE.sobolevSymmStrainL (u : TauCeti.PDE.SobolevH1Vec cfg.Ω)‖ ^ 2 :=
  TauCeti.PDE.korn_first_clamped_inequality_proof (by omega) cfg.hbdd_lipschitz cfg.hconn
    cfg.hΓD_meas cfg.hΓD_sub cfg.hΓD_pos

/-- Each Cartesian component of `u ∈ StateV cfg` belongs to `H¹(\Omega, \Gamma_D)`. -/
theorem mem_scalarMixedDirichlet_of_stateV (cfg : ElasticBodyConfig) (u : StateV cfg) (i : Fin 3) :
    (u : TauCeti.PDE.SobolevH1Vec cfg.Ω) i ∈
      TauCeti.PDE.scalarMixedDirichletSubmodule (by omega) cfg.hbdd_lipschitz cfg.ΓD := by
  rw [TauCeti.PDE.mem_scalarMixedDirichletSubmodule_iff,
    ← TauCeti.PDE.vecPartialBoundaryTraceL_apply (d := 3) (by omega) cfg.hbdd_lipschitz cfg.ΓD]
  have hu := (TauCeti.PDE.mem_mixedDirichletSubmodule_iff (by omega) cfg.hbdd_lipschitz cfg.ΓD
    (u : TauCeti.PDE.SobolevH1Vec cfg.Ω)).mp u.property
  simpa only [PiLp.zero_apply] using congrArg (fun z ↦ z i) hu

/-- **Mixed-Dirichlet Poincaré Inequality on `StateV cfg`**:
`∃ c_P > 0, c_P ‖u‖_V² ≤ ‖∇u‖_{L²}²`. -/
theorem exists_mixedPoincare (cfg : ElasticBodyConfig) :
    ∃ cP : ℝ, 0 < cP ∧ ∀ u : StateV cfg,
      cP * ‖u‖ ^ 2 ≤ ‖TauCeti.PDE.sobolevGradL (u : TauCeti.PDE.SobolevH1Vec cfg.Ω)‖ ^ 2 := by
  obtain ⟨cP, hcP, hsc⟩ := TauCeti.PDE.exists_poincare_scalarMixedDirichlet (by omega)
    cfg.hbdd_lipschitz cfg.hconn.isPreconnected cfg.hΓD_pos
  refine ⟨cP, hcP, fun u ↦ ?_⟩
  rw [← Submodule.norm_coe u, PiLp.norm_sq_eq_of_L2, Finset.mul_sum,
    TauCeti.PDE.norm_sobolevGradL_sq_eq]
  exact Finset.sum_le_sum fun i _ ↦
    hsc ((u : TauCeti.PDE.SobolevH1Vec cfg.Ω) i) (mem_scalarMixedDirichlet_of_stateV cfg u i)

end DomainAndSpaces

/-! ### 2. Admissible Parameter Space and Box `Q_ad` -/

section AdmissibleParameters

/-- Discrete Euclidean parameter space `\mathscr{Q} = \mathbb{R}^{N_Q}`. -/
abbrev ParamQ (N_Q : ℕ) := EuclideanSpace ℝ (Fin N_Q)

/-- Box-constrained admissible parameter set `\mathscr{Q}_{\mathrm{ad}}` (`q_a ≤ q ≤ q_b`). -/
def Qad {N_Q : ℕ} (qa qb : Fin N_Q → ℝ) : Set (ParamQ N_Q) :=
  {q | ∀ p, qa p ≤ q p ∧ q p ≤ qb p}

/-- Explicit set-builder formula for `Qad qa qb`. -/
theorem Qad_def {N_Q : ℕ} (qa qb : Fin N_Q → ℝ) :
    Qad qa qb = {q | ∀ p, qa p ≤ q p ∧ q p ≤ qb p} := by rfl

@[simp]
theorem mem_Qad_iff {N_Q : ℕ} {qa qb : Fin N_Q → ℝ} {q : ParamQ N_Q} :
    q ∈ Qad qa qb ↔ ∀ p, qa p ≤ q p ∧ q p ≤ qb p := by rfl

/-- Coordinatewise lower bound `qa p ≤ q p` for `q ∈ Qad qa qb`. -/
theorem qa_le_of_mem_Qad {N_Q : ℕ} {qa qb : Fin N_Q → ℝ} {q : ParamQ N_Q}
    (hq : q ∈ Qad qa qb) (p : Fin N_Q) : qa p ≤ q p := (hq p).1

/-- Coordinatewise upper bound `q p ≤ qb p` for `q ∈ Qad qa qb`. -/
theorem le_qb_of_mem_Qad {N_Q : ℕ} {qa qb : Fin N_Q → ℝ} {q : ParamQ N_Q}
    (hq : q ∈ Qad qa qb) (p : Fin N_Q) : q p ≤ qb p := (hq p).2

/-- `Qad qa qb` is closed in `\mathscr{Q}`. -/
theorem isClosed_Qad {N_Q : ℕ} (qa qb : Fin N_Q → ℝ) : IsClosed (Qad qa qb) := by
  have heq : Qad qa qb = ⋂ p : Fin N_Q, (fun q : ParamQ N_Q ↦ q p) ⁻¹' Icc (qa p) (qb p) := by
    ext q; simp only [mem_Qad_iff, mem_iInter, mem_preimage, mem_Icc]
  rw [heq]
  exact isClosed_iInter fun p ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 _ p)

/-- `Qad qa qb` is convex in `\mathscr{Q}`. -/
theorem convex_Qad {N_Q : ℕ} (qa qb : Fin N_Q → ℝ) : Convex ℝ (Qad qa qb) := by
  intro x hx y hy a b ha hb hab p
  have hx' := hx p
  have hy' := hy p
  change qa p ≤ (a • x + b • y) p ∧ (a • x + b • y) p ≤ qb p
  rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
  refine ⟨?_, ?_⟩
  · calc qa p = (a + b) * qa p := by rw [hab, one_mul]
      _ = a * qa p + b * qa p := add_mul a b (qa p)
      _ ≤ a * x p + b * y p :=
        add_le_add (mul_le_mul_of_nonneg_left hx'.1 ha) (mul_le_mul_of_nonneg_left hy'.1 hb)
  · calc a * x p + b * y p ≤ a * qb p + b * qb p :=
        add_le_add (mul_le_mul_of_nonneg_left hx'.2 ha) (mul_le_mul_of_nonneg_left hy'.2 hb)
      _ = (a + b) * qb p := (add_mul a b (qb p)).symm
      _ = qb p := by rw [hab, one_mul]

/-- `Qad qa qb` is compact in `\mathscr{Q}`. -/
theorem isCompact_Qad {N_Q : ℕ} (qa qb : Fin N_Q → ℝ) : IsCompact (Qad qa qb) := by
  refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_Qad qa qb, ?_⟩
  refine isBounded_iff_forall_norm_le.mpr
    ⟨Real.sqrt (∑ p : Fin N_Q, (max |qa p| |qb p|) ^ 2), fun q hq ↦ Real.le_sqrt_of_sq_le ?_⟩
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  rw [Real.norm_eq_abs]
  have habs : |q p| ≤ max |qa p| |qb p| := abs_le.mpr
    ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le (qa p)).trans (hq p).1),
      (hq p).2.trans ((le_abs_self (qb p)).trans (le_max_right _ _))⟩
  exact pow_le_pow_left₀ (abs_nonneg _) habs 2

/-- `Qad qa qb` is nonempty iff `qa p ≤ qb p` for all `p`. -/
theorem nonempty_Qad_iff {N_Q : ℕ} (qa qb : Fin N_Q → ℝ) :
    (Qad qa qb).Nonempty ↔ ∀ p, qa p ≤ qb p :=
  ⟨fun ⟨_, hq⟩ p ↦ (hq p).1.trans (hq p).2,
    fun h ↦ ⟨WithLp.toLp 2 qa, fun p ↦ ⟨le_rfl, h p⟩⟩⟩

/-- Every `q ∈ Qad qa qb` with `0 < qa` and `κ, μ ≥ 0` satisfies the weighted admissibility bounds
of `\eqref{eq:ad_param_set}`. -/
theorem pos_and_weighted_bounds_of_mem_Qad {N_Q : ℕ} {qa qb κ μ : Fin N_Q → ℝ}
    (hqa_pos : ∀ p, 0 < qa p) (hκ : ∀ p, 0 ≤ κ p) (hμ : ∀ p, 0 ≤ μ p)
    {q : ParamQ N_Q} (hq : q ∈ Qad qa qb) :
    (∀ p, 0 < q p) ∧
      (∑ p : Fin N_Q, qa p * κ p) ≤ ∑ p : Fin N_Q, q p * κ p ∧
      (∑ p : Fin N_Q, q p * μ p) ≤ ∑ p : Fin N_Q, qb p * μ p :=
  ⟨fun p ↦ (hqa_pos p).trans_le (hq p).1,
    Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_right (hq p).1 (hκ p),
    Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_right (hq p).2 (hμ p)⟩

end AdmissibleParameters

/-! ### 3. Symmetric Matrix Frobenius Calculus -/

section MatrixFrobeniusCalculus

/-- Symmetric part `Y_{\mathrm{sym}} = \frac{1}{2}(Y + Y^\top)` of a `3 × 3` real matrix. -/
def symPart3 (Y : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 2 : ℝ) • (Y + Yᵀ)

/-- Explicit formula `symPart3 Y = (1 / 2) • (Y + Yᵀ)`. -/
theorem symPart3_def (Y : Matrix (Fin 3) (Fin 3) ℝ) :
    symPart3 Y = (1 / 2 : ℝ) • (Y + Yᵀ) := by rfl

@[simp]
theorem symPart3_apply (Y : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    symPart3 Y i j = (1 / 2 : ℝ) * (Y i j + Y j i) := by
  rw [symPart3_def, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]

@[simp]
theorem symPart3_transpose (Y : Matrix (Fin 3) (Fin 3) ℝ) : (symPart3 Y)ᵀ = symPart3 Y := by
  ext i j; simp [Matrix.transpose_apply, add_comm]

/-- A symmetric matrix equals its own symmetric part. -/
theorem symPart3_eq_self_of_transpose_eq {Y : Matrix (Fin 3) (Fin 3) ℝ} (hY : Yᵀ = Y) :
    symPart3 Y = Y := by
  ext i j
  have hji : Y j i = Y i j := congrFun (congrFun hY i) j
  rw [symPart3_apply, hji]; ring

@[simp] theorem symPart3_idem (Y : Matrix (Fin 3) (Fin 3) ℝ) :
    symPart3 (symPart3 Y) = symPart3 Y :=
  symPart3_eq_self_of_transpose_eq (symPart3_transpose Y)

@[simp] theorem symPart3_zero : symPart3 (0 : Matrix (Fin 3) (Fin 3) ℝ) = 0 := by ext i j; simp
@[simp] theorem symPart3_one : symPart3 (1 : Matrix (Fin 3) (Fin 3) ℝ) = 1 :=
  symPart3_eq_self_of_transpose_eq Matrix.transpose_one
@[simp] theorem symPart3_neg (Y : Matrix (Fin 3) (Fin 3) ℝ) :
    symPart3 (-Y) = -symPart3 Y := by ext i j; simp; ring
@[simp] theorem symPart3_add (Y Z : Matrix (Fin 3) (Fin 3) ℝ) :
    symPart3 (Y + Z) = symPart3 Y + symPart3 Z := by ext i j; simp; ring
@[simp] theorem symPart3_sub (Y Z : Matrix (Fin 3) (Fin 3) ℝ) :
    symPart3 (Y - Z) = symPart3 Y - symPart3 Z := by ext i j; simp; ring
@[simp] theorem symPart3_smul (c : ℝ) (Y : Matrix (Fin 3) (Fin 3) ℝ) :
    symPart3 (c • Y) = c • symPart3 Y := by ext i j; simp; ring

@[simp]
theorem trace_symPart3 (Y : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix.trace (symPart3 Y) = Matrix.trace Y := by
  simp only [Matrix.trace, Matrix.diag_apply, symPart3_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Matrix Frobenius inner product `Y : Z = \sum_{i,j} Y_{ij} Z_{ij}`. -/
def frobeniusInner (Y Z : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, Y i j * Z i j

/-- Explicit entrywise sum formula for `frobeniusInner`. -/
theorem frobeniusInner_def (Y Z : Matrix (Fin 3) (Fin 3) ℝ) :
    frobeniusInner Y Z = ∑ i : Fin 3, ∑ j : Fin 3, Y i j * Z i j := by rfl

/-- Trace representation `\langle\langle Y | Z \rangle\rangle = \mathrm{tr}(Y^\top Z)`. -/
theorem frobeniusInner_eq_trace (Y Z : Matrix (Fin 3) (Fin 3) ℝ) :
    frobeniusInner Y Z = Matrix.trace (Yᵀ * Z) := by
  rw [frobeniusInner_def, Finset.sum_comm]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]

/-- Symmetry of the Frobenius inner product. -/
theorem frobeniusInner_comm (Y Z : Matrix (Fin 3) (Fin 3) ℝ) :
    frobeniusInner Y Z = frobeniusInner Z Y := by
  simp only [frobeniusInner_def, mul_comm]

@[simp] theorem frobeniusInner_add_left (X Y Z : Matrix (Fin 3) (Fin 3) ℝ) :
    frobeniusInner (X + Y) Z = frobeniusInner X Z + frobeniusInner Y Z := by
  simp only [frobeniusInner_def, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

@[simp] theorem frobeniusInner_add_right (X Y Z : Matrix (Fin 3) (Fin 3) ℝ) :
    frobeniusInner X (Y + Z) = frobeniusInner X Y + frobeniusInner X Z := by
  simp only [frobeniusInner_def, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

@[simp] theorem frobeniusInner_neg_left (Y Z : Matrix (Fin 3) (Fin 3) ℝ) :
    frobeniusInner (-Y) Z = -frobeniusInner Y Z := by
  simp only [frobeniusInner_def, Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib]

@[simp] theorem frobeniusInner_neg_right (Y Z : Matrix (Fin 3) (Fin 3) ℝ) :
    frobeniusInner Y (-Z) = -frobeniusInner Y Z := by
  rw [frobeniusInner_comm, frobeniusInner_neg_left, frobeniusInner_comm]

@[simp] theorem frobeniusInner_sub_left (X Y Z : Matrix (Fin 3) (Fin 3) ℝ) :
    frobeniusInner (X - Y) Z = frobeniusInner X Z - frobeniusInner Y Z := by
  rw [sub_eq_add_neg, frobeniusInner_add_left, frobeniusInner_neg_left, sub_eq_add_neg]

@[simp] theorem frobeniusInner_sub_right (X Y Z : Matrix (Fin 3) (Fin 3) ℝ) :
    frobeniusInner X (Y - Z) = frobeniusInner X Y - frobeniusInner X Z := by
  rw [sub_eq_add_neg, frobeniusInner_add_right, frobeniusInner_neg_right, sub_eq_add_neg]

@[simp] theorem frobeniusInner_smul_left (c : ℝ) (Y Z : Matrix (Fin 3) (Fin 3) ℝ) :
    frobeniusInner (c • Y) Z = c * frobeniusInner Y Z := by
  simp only [frobeniusInner_def, Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

@[simp] theorem frobeniusInner_smul_right (c : ℝ) (Y Z : Matrix (Fin 3) (Fin 3) ℝ) :
    frobeniusInner Y (c • Z) = c * frobeniusInner Y Z := by
  rw [frobeniusInner_comm, frobeniusInner_smul_left, frobeniusInner_comm]

@[simp] theorem frobeniusInner_zero_left (Z : Matrix (Fin 3) (Fin 3) ℝ) :
    frobeniusInner 0 Z = 0 := by simp [frobeniusInner_def]

@[simp] theorem frobeniusInner_zero_right (Y : Matrix (Fin 3) (Fin 3) ℝ) :
    frobeniusInner Y 0 = 0 := by simp [frobeniusInner_def]

@[simp] theorem frobeniusInner_one_right (Y : Matrix (Fin 3) (Fin 3) ℝ) :
    frobeniusInner Y 1 = Matrix.trace Y := by
  rw [frobeniusInner_eq_trace, Matrix.mul_one, Matrix.trace_transpose]

@[simp] theorem frobeniusInner_one_left (Y : Matrix (Fin 3) (Fin 3) ℝ) :
    frobeniusInner 1 Y = Matrix.trace Y := by
  rw [frobeniusInner_comm, frobeniusInner_one_right]

/-- Finite-sum linearity of `frobeniusInner` in the left argument. -/
theorem frobeniusInner_sum_left {ι : Type*} (s : Finset ι)
    (F : ι → Matrix (Fin 3) (Fin 3) ℝ) (Z : Matrix (Fin 3) (Fin 3) ℝ) :
    frobeniusInner (∑ p ∈ s, F p) Z = ∑ p ∈ s, frobeniusInner (F p) Z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, frobeniusInner_add_left, ih, Finset.sum_insert ha]

/-- Finite-sum linearity of `frobeniusInner` in the right argument. -/
theorem frobeniusInner_sum_right {ι : Type*} (s : Finset ι)
    (Y : Matrix (Fin 3) (Fin 3) ℝ) (F : ι → Matrix (Fin 3) (Fin 3) ℝ) :
    frobeniusInner Y (∑ p ∈ s, F p) = ∑ p ∈ s, frobeniusInner Y (F p) := by
  rw [frobeniusInner_comm, frobeniusInner_sum_left]
  exact Finset.sum_congr rfl fun p _ ↦ frobeniusInner_comm _ _

/-- Pairing against a symmetric matrix depends only on the left symmetric part. -/
theorem frobeniusInner_symPart3_left {Y Z : Matrix (Fin 3) (Fin 3) ℝ} (hZ : Zᵀ = Z) :
    frobeniusInner (symPart3 Y) Z = frobeniusInner Y Z := by
  have hT : frobeniusInner Yᵀ Z = frobeniusInner Y Z := by
    rw [frobeniusInner_def, frobeniusInner_def, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hji : Z j i = Z i j := congrFun (congrFun hZ i) j
    rw [Matrix.transpose_apply, hji]
  rw [symPart3_def, frobeniusInner_smul_left, frobeniusInner_add_left, hT]; ring

/-- Pairing a symmetric matrix against any matrix depends only on the right symmetric part. -/
theorem frobeniusInner_symPart3_right {Y Z : Matrix (Fin 3) (Fin 3) ℝ} (hY : Yᵀ = Y) :
    frobeniusInner Y (symPart3 Z) = frobeniusInner Y Z := by
  rw [frobeniusInner_comm, frobeniusInner_symPart3_left hY, frobeniusInner_comm]

/-- Squared matrix Frobenius norm `‖Y‖_F² = Y : Y`. -/
def frobeniusNormSq (Y : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := frobeniusInner Y Y

/-- Explicit formula `frobeniusNormSq Y = frobeniusInner Y Y`. -/
theorem frobeniusNormSq_def (Y : Matrix (Fin 3) (Fin 3) ℝ) :
    frobeniusNormSq Y = frobeniusInner Y Y := by rfl

@[simp] theorem frobeniusNormSq_zero : frobeniusNormSq 0 = 0 := by simp [frobeniusNormSq_def]

@[simp] theorem frobeniusNormSq_neg (Y : Matrix (Fin 3) (Fin 3) ℝ) :
    frobeniusNormSq (-Y) = frobeniusNormSq Y := by simp [frobeniusNormSq_def]

/-- Nonnegativity of the squared Frobenius norm. -/
theorem frobeniusNormSq_nonneg (Y : Matrix (Fin 3) (Fin 3) ℝ) : 0 ≤ frobeniusNormSq Y := by
  rw [frobeniusNormSq_def, frobeniusInner_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

/-- Definiteness of `frobeniusNormSq`. -/
theorem frobeniusNormSq_eq_zero_iff (Y : Matrix (Fin 3) (Fin 3) ℝ) :
    frobeniusNormSq Y = 0 ↔ Y = 0 := by
  rw [frobeniusNormSq_def, frobeniusInner_def]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  ext i j
  have h1 : ∀ i ∈ (Finset.univ : Finset (Fin 3)), ∑ j : Fin 3, Y i j * Y i j = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_self_nonneg _).mp h
  have h2 : ∀ j ∈ (Finset.univ : Finset (Fin 3)), Y i j * Y i j = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ mul_self_nonneg _).mp (h1 i (Finset.mem_univ i))
  exact mul_self_eq_zero.mp (h2 j (Finset.mem_univ j))

/-- Expansion of `‖Y + Z‖_F²`. -/
theorem frobeniusNormSq_add (Y Z : Matrix (Fin 3) (Fin 3) ℝ) :
    frobeniusNormSq (Y + Z) = frobeniusNormSq Y + 2 * frobeniusInner Y Z + frobeniusNormSq Z := by
  simp only [frobeniusNormSq_def, frobeniusInner_add_left, frobeniusInner_add_right]
  rw [frobeniusInner_comm Z Y]; ring

/-- Expansion of `‖Y - Z‖_F²`. -/
theorem frobeniusNormSq_sub (Y Z : Matrix (Fin 3) (Fin 3) ℝ) :
    frobeniusNormSq (Y - Z) = frobeniusNormSq Y - 2 * frobeniusInner Y Z + frobeniusNormSq Z := by
  simp only [frobeniusNormSq_def, frobeniusInner_sub_left, frobeniusInner_sub_right]
  rw [frobeniusInner_comm Z Y]; ring

@[simp] theorem frobeniusNormSq_smul (c : ℝ) (Y : Matrix (Fin 3) (Fin 3) ℝ) :
    frobeniusNormSq (c • Y) = c ^ 2 * frobeniusNormSq Y := by
  simp only [frobeniusNormSq_def, frobeniusInner_smul_left, frobeniusInner_smul_right]; ring

/-- Cauchy--Schwarz inequality for the matrix Frobenius inner product. -/
theorem frobeniusInner_sq_le (Y Z : Matrix (Fin 3) (Fin 3) ℝ) :
    (frobeniusInner Y Z) ^ 2 ≤ frobeniusNormSq Y * frobeniusNormSq Z := by
  simp only [frobeniusNormSq_def, frobeniusInner_def]
  simpa only [Fintype.sum_prod_type, sq] using
    Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3 × Fin 3))
      (fun p ↦ Y p.1 p.2) (fun p ↦ Z p.1 p.2)

/-- Trace-Frobenius inequality `(\mathrm{tr}(Y))² \le 3 \|Y\|_F²`. -/
theorem trace_sq_le_three_mul_frobeniusNormSq (Y : Matrix (Fin 3) (Fin 3) ℝ) :
    (Matrix.trace Y) ^ 2 ≤ 3 * frobeniusNormSq Y := by
  have h1 : (Matrix.trace Y) ^ 2 ≤ (3 : ℝ) * ∑ i : Fin 3, (Y i i) ^ 2 := by
    simpa only [Matrix.trace, Matrix.diag_apply, Finset.card_univ, Fintype.card_fin,
      Nat.cast_ofNat] using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i ↦ Y i i)
  rw [frobeniusNormSq_def, frobeniusInner_def]
  refine h1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity))
  simpa only [sq] using Finset.single_le_sum (f := fun j : Fin 3 ↦ Y i j * Y i j)
    (fun j _ ↦ mul_self_nonneg _) (Finset.mem_univ i)

/-- The symmetric part does not increase the Frobenius norm. -/
theorem frobeniusNormSq_symPart3_le (Y : Matrix (Fin 3) (Fin 3) ℝ) :
    frobeniusNormSq (symPart3 Y) ≤ frobeniusNormSq Y := by
  rw [frobeniusNormSq_def, frobeniusNormSq_def, frobeniusInner_def, frobeniusInner_def]
  have hle : ∑ i : Fin 3, ∑ j : Fin 3, symPart3 Y i j * symPart3 Y i j ≤
      ∑ i : Fin 3, ∑ j : Fin 3, (1 / 2 : ℝ) * (Y i j * Y i j + Y j i * Y j i) :=
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
      rw [symPart3_apply]; nlinarith [sq_nonneg (Y i j - Y j i)]
  refine hle.trans_eq ?_
  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Finset.sum_comm (f := fun i j : Fin 3 ↦ Y j i * Y j i)]; ring

end MatrixFrobeniusCalculus

/-! ### 4. Concrete 3D Clamped Unit-Box Domain -/

section DomainWitness

/-- Concrete 3D unit-cube domain `\Omega = (0, 1)^3` clamped on `x_0 = 0`. -/
def unitBox3Config : ElasticBodyConfig where
  Ω := TauCeti.polyhedronBox (fun _ : Fin 3 ↦ (0 : ℝ)) (fun _ : Fin 3 ↦ (1 : ℝ))
  hbdd_lipschitz := MeasureTheory.isBoundedLipschitzDomain_unitBox3
  hconn := MeasureTheory.isConnected_unitBox3
  ΓD := {x ∈ frontier (TauCeti.polyhedronBox (fun _ : Fin 3 ↦ (0 : ℝ))
    (fun _ : Fin 3 ↦ (1 : ℝ)) : Set (EuclideanSpace ℝ (Fin 3))) | x 0 = 0}
  hΓD_meas := isClosed_frontier.measurableSet.inter
    ((isClosed_eq (PiLp.continuous_apply 2 _ 0) continuous_const).measurableSet)
  hΓD_sub := fun _ hx ↦ hx.1
  hΓD_pos := MeasureTheory.euclideanSurfaceMeasure_unitBox3_face_pos 0 (Or.inl rfl)
  ρ := 1
  hρ_pos := zero_lt_one

@[simp]
theorem unitBox3Config_Ω :
    unitBox3Config.Ω = TauCeti.polyhedronBox (fun _ : Fin 3 ↦ (0 : ℝ)) (fun _ : Fin 3 ↦ (1 : ℝ)) :=
  by rfl

@[simp]
theorem unitBox3Config_ΓD :
    unitBox3Config.ΓD = {x ∈ frontier (TauCeti.polyhedronBox (fun _ : Fin 3 ↦ (0 : ℝ))
      (fun _ : Fin 3 ↦ (1 : ℝ)) : Set (EuclideanSpace ℝ (Fin 3))) | x 0 = 0} := by rfl

@[simp]
theorem unitBox3Config_ρ : unitBox3Config.ρ = 1 := by rfl

end DomainWitness

end Papers.arxiv_2605_19896

end
