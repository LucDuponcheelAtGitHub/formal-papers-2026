module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillaume Boutoille, Gilles Pagès, "Zador
   Theorem for optimal quantization with respect to Bregman divergences", arXiv:2604.02354,
   https://arxiv.org/abs/2604.02354. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.VectorQuantization.CubeApproximation
public import PaperLib.InformationTheory.VectorQuantization.Defs
public import PaperLib.InformationTheory.VectorQuantization.HypercubeConstant
public import PaperLib.InformationTheory.VectorQuantization.HypercubeExact1D
public import PaperLib.InformationTheory.VectorQuantization.Mahalanobis
public import PaperLib.InformationTheory.VectorQuantization.Pierce
public import PaperLib.InformationTheory.VectorQuantization.SingularDecay
public import PaperLib.InformationTheory.VectorQuantization.Zador
public import PaperLib.InformationTheory.VectorQuantization.ZadorLower
public import Papers.arxiv_2604_02354.BregmanDefs
public import Papers.arxiv_2604_02354.Firewall
public import Papers.arxiv_2604_02354.VoronoiHessian

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Paper Bridges, Hypercube Proxy Measures, and Asymptotic Bounds

Formalizes Section 2.1, Section 5.1, Lemma 1, and Steps 1–4 of Section 5.2 of Boutoille and
Pagès (*Zador Theorem for optimal quantization with respect to Bregman divergences*,
`arXiv:2604.02354`):
- **Paper bridges** (`thm:reg_zador`, `prop:ZadorS`, `eq:dilatationS`, `lem:Pierce`,
  `L475-490`): regular Zador limit & lower bound, repaired 1D constant & uniqueness,
  open-convex codebook equivalence, Mahalanobis dilatation & unit-cube limit, Pierce's lemma.
- **Tessellation and proxy measures**: `cellCorner`, `cellCenter`, `activeIdx`, `posIdx`,
  `proxyMeasure`, compact `ε`-interior containment, Radon–Nikodym `cubeAverage` identity, and
  cellwise Bregman distortion splitting.
- **Hessian modulus and quadratic comparisons**: `hessianModulus`, uniform convergence to `0`,
  `PosDef` shifts `S_j ± ε_m • 1`, quadratic Bregman bounds, closed-box Mahalanobis equivalence.
- **Proxy asymptotics (Steps 1–4)**: `tendsto_limsup_proxy_bregmanOptQuantDistortion_le` and
  `le_liminf_proxy_bregmanOptQuantDistortion`.

## Formalization notes
In `thm:reg_zador(c)` of `arXiv:2604.02354`, the 1D optimal quantizer index set is written as
`k = 0, ..., n` (`n + 1` points) instead of `k = 1, ..., n` (`stdQuantizerFin1 n`), and
`Q_r([0, 1], |·|)` is written as `1 / (2^r * (r + 1)^(1/r))` instead of `1 / (2^r * (r + 1))`.
Both are corrected in `unitInterval_optQuantizationError_eq_and_unique`.
-/

public section

open Filter Function InformationTheory MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace MatrixOrder NNReal Topology

noncomputable section

namespace Papers.arxiv_2604_02354

/-! ### 1. Paper Bridges (`thm:reg_zador`, `prop:ZadorS`, `eq:dilatationS`, `lem:Pierce`) -/

section PaperBridges

/-- **Regular Zador Theorem (`thm:reg_zador(a)`, `eq:sharpZador`)**: sharp asymptotic `L^r`
quantization error limit for any norm `N` on `ℝ^d` and finite `(r + δ)`-moment measure `P`. -/
theorem tendsto_regularZador_error {d : ℕ} (hd : 1 ≤ d)
    (N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))) (hN : ∀ x, N x = 0 → x = 0)
    {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) (P : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure P] (hmom : ∫⁻ ξ, ENNReal.ofReal (N ξ) ^ (r + δ) ∂P < ⊤) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) *
        realOptQuantizationError (seminormDist N) P Set.univ r n) atTop
      (𝓝 ((hypercubeConstant d N r) ^ (1 / r) *
        (∫ ξ, (P.rnDeriv volume ξ).toReal ^ ((d : ℝ) / ((d : ℝ) + r))) ^
          (((d : ℝ) + r) / ((d : ℝ) * r)))) :=
  tendsto_realOptQuantizationError_zador hd N hN hr hδ P hmom

/-- **Regular Zador Lower Bound (`thm:reg_zador(b)`, `eq:liminfZador`)**. -/
theorem le_liminf_regularZador_error {d : ℕ} (hd : 1 ≤ d)
    (N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))) (hN : ∀ x, N x = 0 → x = 0)
    {r : ℝ} (hr : 0 < r) (P : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure P]
    (hlim : Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) *
      optQuantizationDistortion (seminormDist N) P Set.univ r n) atTop < ⊤) :
    (hypercubeConstant d N r) ^ (1 / r) *
        (∫ ξ, (P.rnDeriv volume ξ).toReal ^ ((d : ℝ) / ((d : ℝ) + r))) ^
          (((d : ℝ) + r) / ((d : ℝ) * r)) ≤
      Filter.liminf (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) *
        realOptQuantizationError (seminormDist N) P Set.univ r n) atTop :=
  le_liminf_realOptQuantizationError_zador hd N hN hr P hlim

/-- **Repaired 1D Exact Quantization (`thm:reg_zador(c)`)**: exact optimal `n`-point `L^r`
error on `[0, 1]`, `hypercubeConstant 1 absSeminorm1 r`, and uniqueness of `stdQuantizerFin1 n`. -/
theorem unitInterval_optQuantizationError_eq_and_unique {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) :
    realOptQuantizationError edist (unitCubeMeasure 1) Set.univ r n =
        1 / (2 * (n : ℝ) * (r + 1) ^ (1 / r)) ∧
      hypercubeConstant 1 absSeminorm1 r = 1 / (2 ^ r * (r + 1)) ∧
      (∀ Γ : Finset (EuclideanSpace ℝ (Fin 1)), Γ.Nonempty → Γ.card ≤ n →
        realQuantizationError edist (unitCubeMeasure 1) r Γ =
          1 / (2 * (n : ℝ) * (r + 1) ^ (1 / r)) → Γ = stdQuantizerFin1 n) :=
  ⟨realOptQuantizationError_unitCube1_eq hn hr, hypercubeConstant_one_abs hr,
   fun _ hΓ hcard heq ↦ eq_stdQuantizerFin1_of_realQuantizationError_eq hn hr hΓ hcard heq⟩

/-- **Open-Convex Codebook Equivalence (`L475-490`)**: when `P Uᶜ = 0` for nonempty convex `U`,
restricting codebooks to `U` preserves the Euclidean optimal `L^r` error. -/
theorem realOptQuantizationError_edist_openConvex_eq {d : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure P]
    {U : Set (EuclideanSpace ℝ (Fin d))} (hUne : U.Nonempty) (hUconv : Convex ℝ U)
    (hP : P Uᶜ = 0) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    realOptQuantizationError edist P U r n = realOptQuantizationError edist P Set.univ r n := by
  simp_rw [realOptQuantizationError_def, optQuantizationError_edist_convex_eq P hUne hUconv
    (measure_mono_null (Set.compl_subset_compl.mpr subset_closure) hP) hr n]

/-- **Mahalanobis Dilatation Law (`eq:dilatationS`)**. -/
theorem mahalanobis_dilatation_eq {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (hS : S.PosDef)
    {A B : ℝ} (hAB : A < B) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    realOptQuantizationError (mahalanobisDist S hS.posSemidef)
        (ENNReal.ofReal (((B - A) ^ d)⁻¹) •
          (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict {x | ∀ i, x i ∈ Set.Icc A B})
        Set.univ r n =
      (B - A) * realOptQuantizationError (mahalanobisDist S hS.posSemidef)
        (unitCubeMeasure d) Set.univ r n :=
  realOptQuantizationError_mahalanobisDist_intervalCube S hS.posSemidef hAB hr n

/-- **Mahalanobis Unit-Cube Zador Limit (`prop:ZadorS`)**. -/
theorem tendsto_mahalanobis_unitCube {d : ℕ} (hd : 1 ≤ d)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) *
        realOptQuantizationError (mahalanobisDist S hS.posSemidef)
          (unitCubeMeasure d) Set.univ r n)
      atTop (𝓝 (hypercubeConstant d (normSeminorm ℝ (EuclideanSpace ℝ (Fin d))) r ^ (1 / r) *
        S.det ^ ((1 : ℝ) / (2 * (d : ℝ))))) :=
  tendsto_realOptQuantizationError_mahalanobis_unitCube hd hS hr

/-- **Pierce's Lemma (`lem:Pierce`, real-valued uncentered form)**. -/
theorem exists_pierce_lemma_regular {d : ℕ} (hd : 1 ≤ d) {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Measure (EuclideanSpace ℝ (Fin d))), P Set.univ ≤ 1 →
      ∫⁻ ξ, ‖ξ‖ₑ ^ (r * (1 + δ)) ∂P < ⊤ → ∀ n : ℕ, 1 ≤ n →
        realOptQuantizationError edist P Set.univ r n ≤
          C * (n : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) *
            (∫⁻ ξ, ‖ξ‖ₑ ^ (r * (1 + δ)) ∂P).toReal ^ (1 / (r * (1 + δ))) :=
  exists_pierce_bound_real hd hr hδ

/-- **Centered Pierce's Lemma (`lem:Pierce`, centered `ℝ≥0∞` form)**. -/
theorem exists_pierce_lemma_edist_centered {d : ℕ} (hd : 1 ≤ d) {r δ : ℝ}
    (hr : 0 < r) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Measure (EuclideanSpace ℝ (Fin d))), P Set.univ ≤ 1 →
      ∀ n : ℕ, 1 ≤ n →
        optQuantizationError edist P Set.univ r n ≤
          ENNReal.ofReal C * ENNReal.ofReal ((n : ℝ) ^ (-(1 : ℝ) / (d : ℝ))) *
            ⨅ a : EuclideanSpace ℝ (Fin d),
              (∫⁻ ξ, edist ξ a ^ (r * (1 + δ)) ∂P) ^ (1 / (r * (1 + δ))) :=
  exists_pierce_bound_edist_centered hd hr hδ

end PaperBridges

/-! ### 2. Hypercube Tessellation and Proxy Measure Setup (`Steps 1–4` setup) -/

section HypercubeProxy

variable {d : ℕ}

/-- Lower corner `x0 + j * (L / m)` of the `j`-th subcube of `boxClosed x0 L`. -/
def cellCorner (x0 : EuclideanSpace ℝ (Fin d)) (L : ℝ) (m : ℕ) (j : Fin d → Fin m) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ x0 i + ((j i : ℕ) : ℝ) * (L / m)

theorem cellCorner_def (x0 : EuclideanSpace ℝ (Fin d)) (L : ℝ) (m : ℕ) (j : Fin d → Fin m) :
    cellCorner x0 L m j = WithLp.toLp 2 fun i ↦ x0 i + ((j i : ℕ) : ℝ) * (L / m) := by rfl

@[simp] theorem cellCorner_apply (x0 : EuclideanSpace ℝ (Fin d)) (L : ℝ) (m : ℕ)
    (j : Fin d → Fin m) (i : Fin d) :
    cellCorner x0 L m j i = x0 i + ((j i : ℕ) : ℝ) * (L / m) := by rfl

/-- Midpoint `c_j` of the `j`-th subcube of side `L / m`. -/
def cellCenter (x0 : EuclideanSpace ℝ (Fin d)) (L : ℝ) (m : ℕ) (j : Fin d → Fin m) :
    EuclideanSpace ℝ (Fin d) :=
  cellCorner x0 L m j + WithLp.toLp 2 fun _ ↦ L / (2 * (m : ℝ))

theorem cellCenter_def (x0 : EuclideanSpace ℝ (Fin d)) (L : ℝ) (m : ℕ) (j : Fin d → Fin m) :
    cellCenter x0 L m j = cellCorner x0 L m j + WithLp.toLp 2 fun _ ↦ L / (2 * (m : ℝ)) := by rfl

@[simp] theorem cellCenter_apply (x0 : EuclideanSpace ℝ (Fin d)) (L : ℝ) (m : ℕ)
    (j : Fin d → Fin m) (i : Fin d) :
    cellCenter x0 L m j i = x0 i + ((j i : ℕ) : ℝ) * (L / m) + L / (2 * (m : ℝ)) := by rfl

/-- Index set of subcubes whose closed box intersects `K`. -/
def activeIdx (K : Set (EuclideanSpace ℝ (Fin d))) (x0 : EuclideanSpace ℝ (Fin d))
    (L : ℝ) (m : ℕ) : Finset (Fin d → Fin m) :=
  @Finset.filter _ (fun j ↦ (boxClosed (cellCorner x0 L m j) (L / m) ∩ K).Nonempty)
    (Classical.decPred _) Finset.univ

theorem activeIdx_def (K : Set (EuclideanSpace ℝ (Fin d))) (x0 : EuclideanSpace ℝ (Fin d))
    (L : ℝ) (m : ℕ) :
    activeIdx K x0 L m = @Finset.filter _ (fun j ↦ (boxClosed (cellCorner x0 L m j)
      (L / m) ∩ K).Nonempty) (Classical.decPred _) Finset.univ := by rfl

@[simp] theorem mem_activeIdx_iff {K : Set (EuclideanSpace ℝ (Fin d))}
    {x0 : EuclideanSpace ℝ (Fin d)} {L : ℝ} {m : ℕ} {j : Fin d → Fin m} :
    j ∈ activeIdx K x0 L m ↔ (boxClosed (cellCorner x0 L m j) (L / m) ∩ K).Nonempty := by
  classical simp [activeIdx]

/-- Index set of subcubes carrying strictly positive `P`-measure. -/
def posIdx (P : Measure (EuclideanSpace ℝ (Fin d))) (x0 : EuclideanSpace ℝ (Fin d))
    (L : ℝ) (m : ℕ) : Finset (Fin d → Fin m) :=
  @Finset.filter _ (fun j ↦ 0 < P (boxCell x0 L m j)) (Classical.decPred _) Finset.univ

theorem posIdx_def (P : Measure (EuclideanSpace ℝ (Fin d))) (x0 : EuclideanSpace ℝ (Fin d))
    (L : ℝ) (m : ℕ) :
    posIdx P x0 L m = @Finset.filter _ (fun j ↦ 0 < P (boxCell x0 L m j))
      (Classical.decPred _) Finset.univ := by rfl

@[simp] theorem mem_posIdx_iff {P : Measure (EuclideanSpace ℝ (Fin d))}
    {x0 : EuclideanSpace ℝ (Fin d)} {L : ℝ} {m : ℕ} {j : Fin d → Fin m} :
    j ∈ posIdx P x0 L m ↔ 0 < P (boxCell x0 L m j) := by
  classical simp [posIdx]

/-- Piecewise-uniform proxy measure `P_m = ∑ j, P(C_j) • U(C_j)`. -/
def proxyMeasure (P : Measure (EuclideanSpace ℝ (Fin d))) (x0 : EuclideanSpace ℝ (Fin d))
    (L : ℝ) (m : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  ∑ j : Fin d → Fin m, P (boxCell x0 L m j) • boxUniformMeasure (cellCorner x0 L m j) (L / m)

theorem proxyMeasure_def (P : Measure (EuclideanSpace ℝ (Fin d))) (x0 : EuclideanSpace ℝ (Fin d))
    (L : ℝ) (m : ℕ) :
    proxyMeasure P x0 L m = ∑ j : Fin d → Fin m,
      P (boxCell x0 L m j) • boxUniformMeasure (cellCorner x0 L m j) (L / m) := by rfl

/-- `boxCell x0 L m j` coincides with `box (cellCorner x0 L m j) (L / m)`. -/
theorem boxCell_eq_box (x0 : EuclideanSpace ℝ (Fin d)) (L : ℝ) (m : ℕ) (j : Fin d → Fin m) :
    boxCell x0 L m j = box (cellCorner x0 L m j) (L / m) := by
  ext ξ; simp only [mem_boxCell_iff, mem_box_iff, cellCorner_apply, Set.mem_Ico]
  refine forall_congr' fun i ↦ ?_; push_cast
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩⟩

/-- Every closed subcube `boxClosed (cellCorner x0 L m j) (L / m)` lies in `boxClosed x0 L`. -/
theorem boxClosed_cellCorner_subset (x0 : EuclideanSpace ℝ (Fin d)) {L : ℝ} (hL : 0 ≤ L)
    {m : ℕ} (hm : 1 ≤ m) (j : Fin d → Fin m) :
    boxClosed (cellCorner x0 L m j) (L / m) ⊆ boxClosed x0 L := fun _ hξ i ↦ by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hξi := mem_boxClosed_iff.mp hξ i; rw [cellCorner_apply] at hξi
  have hlo : x0 i ≤ x0 i + ((j i : ℕ) : ℝ) * (L / m) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) (j i), div_nonneg hL hm_pos.le]
  have hmul : (((j i : ℕ) + 1 : ℕ) : ℝ) * (L / m) ≤ (m : ℝ) * (L / m) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (j i).isLt) (div_nonneg hL hm_pos.le)
  rw [mul_div_cancel₀ L hm_pos.ne'] at hmul; push_cast at hmul
  exact ⟨hlo.trans hξi.1, hξi.2.trans (by linarith)⟩

/-- For `0 ≤ L` and `1 ≤ m`, `cellCenter x0 L m j ∈ boxClosed (cellCorner x0 L m j) (L / m)`. -/
theorem cellCenter_mem_boxClosed (x0 : EuclideanSpace ℝ (Fin d)) {L : ℝ} (hL : 0 ≤ L)
    {m : ℕ} (hm : 1 ≤ m) (j : Fin d → Fin m) :
    cellCenter x0 L m j ∈ boxClosed (cellCorner x0 L m j) (L / m) := fun i ↦ by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hη : 0 ≤ L / (2 * (m : ℝ)) := by positivity
  have hhalf : L / (2 * (m : ℝ)) ≤ L / (m : ℝ) :=
    div_le_div_of_nonneg_left hL hm_pos (by linarith)
  simp only [cellCenter_apply, cellCorner_apply, Set.mem_Icc]
  exact ⟨by linarith, by linarith⟩

/-- If `P Kᶜ = 0`, every subcube with positive `P`-measure lies in `activeIdx K x0 L m`. -/
theorem posIdx_subset_activeIdx {P : Measure (EuclideanSpace ℝ (Fin d))}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hPK : P Kᶜ = 0)
    (x0 : EuclideanSpace ℝ (Fin d)) (L : ℝ) (m : ℕ) :
    posIdx P x0 L m ⊆ activeIdx K x0 L m := fun j hj ↦ by
  rw [mem_posIdx_iff] at hj; rw [mem_activeIdx_iff]
  by_contra hnone; rw [Set.not_nonempty_iff_eq_empty] at hnone
  have hsub : boxCell x0 L m j ⊆ Kᶜ := fun ξ hξ hK ↦ by
    have hmem : ξ ∈ boxClosed (cellCorner x0 L m j) (L / m) ∩ K :=
      ⟨box_subset_boxClosed _ _ (boxCell_eq_box x0 L m j ▸ hξ), hK⟩
    rwa [hnone] at hmem
  exact (hj.trans_le ((measure_mono hsub).trans_eq hPK)).false

private lemma measure_finsetSum_apply {ι : Type*} (s : Finset ι)
    (μ : ι → Measure (EuclideanSpace ℝ (Fin d))) (A : Set (EuclideanSpace ℝ (Fin d))) :
    (∑ j ∈ s, μ j) A = ∑ j ∈ s, μ j A := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih => simp [Finset.sum_insert ha, ih]

private lemma lintegral_finsetSum_measure {ι : Type*} (s : Finset ι)
    (μ : ι → Measure (EuclideanSpace ℝ (Fin d))) (f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) :
    ∫⁻ ξ, f ξ ∂(∑ j ∈ s, μ j) = ∑ j ∈ s, ∫⁻ ξ, f ξ ∂(μ j) := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih => simp [Finset.sum_insert ha, lintegral_add_measure, ih]

private lemma withDensity_finsetSum {ι : Type*} (s : Finset ι)
    (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (f : ι → EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (hf : ∀ j ∈ s, Measurable (f j)) :
    μ.withDensity (fun ξ ↦ ∑ j ∈ s, f j ξ) = ∑ j ∈ s, μ.withDensity (f j) := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [show (fun ξ ↦ ∑ j ∈ insert a t, f j ξ) = f a + fun ξ ↦ ∑ j ∈ t, f j ξ by
        ext ξ; simp [Finset.sum_insert ha],
      withDensity_add_left (hf a (Finset.mem_insert_self a t)), Finset.sum_insert ha,
      ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))]

private lemma boxUniformMeasure_compl_eq_zero (x0 : EuclideanSpace ℝ (Fin d))
    {s : ℝ} (hs : 0 < s) : boxUniformMeasure x0 s (boxClosed x0 s)ᶜ = 0 := by
  rw [boxUniformMeasure_eq_smul_volume_restrict x0 hs, smul_apply,
    Measure.restrict_apply' (measurableSet_boxClosed x0 s), Set.compl_inter_self,
    measure_empty, smul_zero]

/-- When `P ≪ volume` is a probability measure supported on `boxClosed x0 L`, the subcube
probabilities sum to `1`. -/
theorem sum_measure_boxCell_eq_one {P : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure P] (hPac : P ≪ volume) {x0 : EuclideanSpace ℝ (Fin d)} {L : ℝ}
    (hL : 0 < L) (hPbox : P (boxClosed x0 L)ᶜ = 0) {m : ℕ} (hm : 1 ≤ m) :
    ∑ j : Fin d → Fin m, P (boxCell x0 L m j) = 1 := by
  have hae := (box_ae_eq_boxClosed x0 L).symm; rw [ae_eq_set] at hae
  have hsub : (box x0 L)ᶜ \ (boxClosed x0 L)ᶜ ⊆ boxClosed x0 L \ box x0 L :=
    fun _ h ↦ ⟨not_not.mp h.2, h.1⟩
  have hle : P (box x0 L)ᶜ ≤ P ((box x0 L)ᶜ \ (boxClosed x0 L)ᶜ) + P (boxClosed x0 L)ᶜ :=
    (measure_mono fun ξ hξ ↦ by
      by_cases h : ξ ∈ (boxClosed x0 L)ᶜ <;> [exact Or.inr h; exact Or.inl ⟨hξ, h⟩]).trans
      (measure_union_le _ _)
  rw [hPac (measure_mono_null hsub hae.1), hPbox, zero_add] at hle
  have hP_box : P (box x0 L) = 1 := by
    have := measure_add_measure_compl (s := box x0 L) (μ := P) (measurableSet_box x0 L)
    rwa [le_antisymm hle bot_le, add_zero, measure_univ] at this
  have hU : (⋃ j : Fin d → Fin m, boxCell x0 L m j) =
      ⋃ j ∈ (Finset.univ : Finset (Fin d → Fin m)), boxCell x0 L m j := by simp
  rw [← hP_box, ← iUnion_boxCell_eq x0 hL hm, hU]
  exact (measure_biUnion_finset (s := Finset.univ)
    (fun j₁ _ j₂ _ hne ↦ pairwiseDisjoint_boxCell x0 L m (Set.mem_univ j₁) (Set.mem_univ j₂) hne)
    (fun j _ ↦ measurableSet_boxCell x0 L m j)).symm

/-- Under the hypotheses of `sum_measure_boxCell_eq_one`, `posIdx P x0 L m` is nonempty. -/
theorem posIdx_nonempty {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P]
    (hPac : P ≪ volume) {x0 : EuclideanSpace ℝ (Fin d)} {L : ℝ} (hL : 0 < L)
    (hPbox : P (boxClosed x0 L)ᶜ = 0) {m : ℕ} (hm : 1 ≤ m) :
    (posIdx P x0 L m).Nonempty := by
  by_contra hne; rw [Finset.not_nonempty_iff_eq_empty] at hne
  have hzero : ∀ j : Fin d → Fin m, P (boxCell x0 L m j) = 0 := fun j ↦ by
    by_contra hj; exact Finset.notMem_empty j (hne ▸ mem_posIdx_iff.mpr (pos_iff_ne_zero.mpr hj))
  have hsum := sum_measure_boxCell_eq_one hPac hL hPbox hm; simp [hzero] at hsum

/-- Any compact `K ⊆ U` lies in `epsInterior U (2 * ε₀)` for some `ε₀ > 0`, and
`boxClosed x0 L ∩ closure (epsInterior U ε₀)` is a compact subset of `U`. -/
theorem exists_epsInterior_cover_of_isCompact
    {U K : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hKcomp : IsCompact K) (hKU : K ⊆ U)
    (x0 : EuclideanSpace ℝ (Fin d)) (L : ℝ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ K ⊆ epsInterior U (2 * ε₀) ∧
      IsCompact (boxClosed x0 L ∩ closure (epsInterior U ε₀)) ∧
      boxClosed x0 L ∩ closure (epsInterior U ε₀) ⊆ U := by
  have hcov : U ⊆ ⋃ k : ℕ, epsInterior U (1 / ((k : ℝ) + 1)) := fun x hxU ↦ by
    rw [← iUnion_compactExhaustion_eq hU, Set.mem_iUnion] at hxU
    obtain ⟨k, hk⟩ := hxU; rw [compactExhaustion_def] at hk
    have hlt : 1 / (((k + 1 : ℕ) : ℝ) + 1) < 1 / ((k : ℝ) + 1) := by push_cast; gcongr; linarith
    exact Set.mem_iUnion.mpr ⟨k + 1, closure_epsInterior_subset_of_lt hlt (by positivity) hk.2⟩
  obtain ⟨t, ht⟩ := hKcomp.elim_finite_subcover
    (fun k : ℕ ↦ epsInterior U (1 / ((k : ℝ) + 1))) (fun k ↦ isOpen_epsInterior hU _)
    (hKU.trans hcov)
  let k₀ : ℕ := t.sup id; let ε₀ : ℝ := 1 / (2 * ((k₀ : ℝ) + 1))
  have hε₀ : 0 < ε₀ := by positivity
  refine ⟨ε₀, hε₀, fun x hxK ↦ ?_, (isCompact_boxClosed x0 L).inter_right isClosed_closure,
    fun x ⟨_, hxcl⟩ ↦ (mem_epsInterior_iff.mp (closure_epsInterior_subset_of_lt hε₀ hε₀ hxcl)).1⟩
  obtain ⟨k, hk_t, hxk⟩ := Set.mem_iUnion₂.mp (ht hxK)
  have hanti : 2 * ε₀ ≤ 1 / ((k : ℝ) + 1) := by
    rw [show 2 * ε₀ = 1 / ((k₀ : ℝ) + 1) by dsimp [ε₀]; field_simp]
    exact one_div_le_one_div_of_le (by positivity) (by gcongr; exact Finset.le_sup (f := id) hk_t)
  exact epsInterior_anti hanti hxk

/-- For `m ≥ m₀ := max 1 (Nat.floor (Real.sqrt d * L / ε₀) + 1)`, every active subcube lies inside
`boxClosed x0 L ∩ closure (epsInterior U ε₀)`. -/
theorem exists_activeIdx_subset_compact_epsInterior
    {U K : Set (EuclideanSpace ℝ (Fin d))} (x0 : EuclideanSpace ℝ (Fin d)) {L : ℝ} (hL : 0 < L)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hKeps : K ⊆ epsInterior U (2 * ε₀)) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ {m : ℕ}, m₀ ≤ m → ∀ j ∈ activeIdx K x0 L m,
      boxClosed (cellCorner x0 L m j) (L / m) ⊆
        boxClosed x0 L ∩ closure (epsInterior U ε₀) := by
  refine ⟨max 1 (Nat.floor (Real.sqrt d * L / ε₀) + 1), le_max_left 1 _, fun {m} hm j hj ↦ ?_⟩
  have hm1 : 1 ≤ m := (le_max_left 1 _).trans hm
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
  have hm_gt : Real.sqrt d * L / ε₀ < (m : ℝ) :=
    (by push_cast; exact Nat.lt_floor_add_one _ :
      Real.sqrt d * L / ε₀ < ((Nat.floor (Real.sqrt d * L / ε₀) + 1 : ℕ) : ℝ)).trans_le
      (Nat.cast_le.mpr ((le_max_right 1 _).trans hm))
  have hdiam_lt : Real.sqrt d * (L / m) < ε₀ := by
    rw [show Real.sqrt d * (L / m) = Real.sqrt d * L / m by ring, div_lt_iff₀ hm_pos]
    exact ((div_mul_cancel₀ _ hε₀.ne').symm.trans_lt (mul_lt_mul_of_pos_right hm_gt hε₀)).trans_eq
      (mul_comm _ _)
  obtain ⟨y, hy_box, hyK⟩ := mem_activeIdx_iff.mp hj
  intro z hz_box
  refine ⟨boxClosed_cellCorner_subset x0 hL.le hm1 j hz_box, subset_closure ?_⟩
  have hed_lt : edist y z < ENNReal.ofReal ε₀ := by
    rw [edist_dist, dist_eq_norm]
    exact (ENNReal.ofReal_le_ofReal (norm_sub_le_sqrt_mul_of_mem_boxClosed
      (div_nonneg hL.le hm_pos.le) hy_box hz_box)).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff hε₀).mpr hdiam_lt)
  have hinf_z : ENNReal.ofReal ε₀ < Metric.infEDist z Uᶜ := by
    have h2 : ENNReal.ofReal (2 * ε₀) = ENNReal.ofReal ε₀ + ENNReal.ofReal ε₀ := by
      rw [← ENNReal.ofReal_add hε₀.le hε₀.le, two_mul]
    have h2_lt := (h2 ▸ (mem_epsInterior_iff.mp (hKeps hyK)).2).trans_le
      (Metric.infEDist_le_edist_add_infEDist (x := y) (y := z))
    by_contra hle; push Not at hle
    exact not_lt_of_ge (add_le_add hed_lt.le hle) (h2_lt.trans_le (add_le_add_right le_rfl _))
  exact mem_epsInterior_iff.mpr ⟨by
    by_contra hznotU; rw [Metric.infEDist_zero_of_mem hznotU] at hinf_z
    exact not_lt_of_ge zero_le hinf_z, hinf_z⟩

/-- `proxyMeasure P x0 L m` is a probability measure. -/
theorem isProbabilityMeasure_proxyMeasure {P : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure P] (hPac : P ≪ volume) {x0 : EuclideanSpace ℝ (Fin d)} {L : ℝ}
    (hL : 0 < L) (hPbox : P (boxClosed x0 L)ᶜ = 0) {m : ℕ} (hm : 1 ≤ m) :
    IsProbabilityMeasure (proxyMeasure P x0 L m) := by
  refine ⟨?_⟩; rw [proxyMeasure_def, measure_finsetSum_apply]
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
  exact sum_measure_boxCell_eq_one hPac hL hPbox hm

/-- If every active cell lies inside `S`, then `proxyMeasure P x0 L m Sᶜ = 0`. -/
theorem proxyMeasure_compl_eq_zero {P : Measure (EuclideanSpace ℝ (Fin d))}
    {K S : Set (EuclideanSpace ℝ (Fin d))} (hPK : P Kᶜ = 0)
    (x0 : EuclideanSpace ℝ (Fin d)) {L : ℝ} (hL : 0 < L) {m : ℕ} (hm : 1 ≤ m)
    (hsub : ∀ j ∈ activeIdx K x0 L m, boxClosed (cellCorner x0 L m j) (L / m) ⊆ S) :
    proxyMeasure P x0 L m Sᶜ = 0 := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  rw [proxyMeasure_def, measure_finsetSum_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hj : j ∈ posIdx P x0 L m
  · simp [measure_mono_null (Set.compl_subset_compl.mpr (hsub j (posIdx_subset_activeIdx hPK
      x0 L m hj))) (boxUniformMeasure_compl_eq_zero _ (div_pos hL hm_pos))]
  · rw [mem_posIdx_iff, not_lt, nonpos_iff_eq_zero] at hj; simp [hj]

/-- `proxyMeasure P x0 L m` equals `volume.withDensity` of `ENNReal.ofReal ∘ cubeAverage`. -/
theorem proxyMeasure_eq_withDensity_cubeAverage {P : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure P] (hPac : P ≪ volume)
    (x0 : EuclideanSpace ℝ (Fin d)) {L : ℝ} (hL : 0 < L) {m : ℕ} (hm : 1 ≤ m) :
    proxyMeasure P x0 L m = volume.withDensity
      (fun ξ ↦ ENNReal.ofReal (cubeAverage (fun y ↦ (P.rnDeriv volume y).toReal) x0 L m ξ)) := by
  have hη : 0 < L / m := div_pos hL (by exact_mod_cast hm)
  let h : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ (P.rnDeriv volume y).toReal
  have hh_nn : ∀ y, 0 ≤ h y := fun _ ↦ ENNReal.toReal_nonneg
  have hcell_int : ∀ j : Fin d → Fin m,
      ∫ y in boxCell x0 L m j, h y = P.real (boxCell x0 L m j) := fun j ↦ by
    have hae : (fun y ↦ ENNReal.ofReal (h y)) =ᵐ[volume] P.rnDeriv volume :=
      (Measure.rnDeriv_lt_top P volume).mono fun y hy ↦ ENNReal.ofReal_toReal hy.ne
    have hlint : ∫⁻ y in boxCell x0 L m j, ENNReal.ofReal (h y) ∂volume =
        P (boxCell x0 L m j) := by
      rw [lintegral_congr_ae (ae_restrict_of_ae hae),
        ← withDensity_apply _ (measurableSet_boxCell x0 L m j),
        Measure.withDensity_rnDeriv_eq P volume hPac]
    have hint_j : IntegrableOn h (boxCell x0 L m j) volume :=
      ⟨(Measure.measurable_rnDeriv P volume).ennreal_toReal.aestronglyMeasurable, by
        rw [hasFiniteIntegral_iff_eNorm]
        simp_rw [fun y ↦ show ‖h y‖ₑ = ENNReal.ofReal (h y) by
          rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hh_nn y)]]
        exact hlint ▸ measure_lt_top P _⟩
    have hof := ofReal_integral_eq_lintegral_ofReal hint_j (Eventually.of_forall hh_nn)
    rw [hlint] at hof
    rw [measureReal_def, ← hof, ENNReal.toReal_ofReal (integral_nonneg fun y ↦ hh_nn y)]
  have h_sum_eq : (fun ξ ↦ ENNReal.ofReal (cubeAverage h x0 L m ξ)) = fun ξ ↦ ∑ j : Fin d → Fin m,
      (boxCell x0 L m j).indicator
        (fun _ ↦ ENNReal.ofReal (((L / m) ^ d)⁻¹ * ∫ y in boxCell x0 L m j, h y)) ξ := by
    ext ξ; rw [cubeAverage_def]
    by_cases hex : ∃ j, ξ ∈ boxCell x0 L m j
    · obtain ⟨j, hj⟩ := hex
      have hdisj : ∀ j' ∈ (Finset.univ : Finset (Fin d → Fin m)), j' ≠ j →
          ξ ∉ boxCell x0 L m j' := fun j' _ hj' ↦ Set.disjoint_left.mp
        (pairwiseDisjoint_boxCell x0 L m (Set.mem_univ j) (Set.mem_univ j') hj'.symm) hj
      rw [Finset.sum_eq_single j (fun j' _ hj' ↦ by simp [hdisj j' (Finset.mem_univ j') hj'])
          (fun h0 ↦ absurd (Finset.mem_univ j) h0),
        Finset.sum_eq_single j (fun j' _ hj' ↦ by simp [hdisj j' (Finset.mem_univ j') hj'])
          (fun h0 ↦ absurd (Finset.mem_univ j) h0)]
      simp [hj]
    · have hnot : ∀ j', ξ ∉ boxCell x0 L m j' := fun j' h0 ↦ hex ⟨j', h0⟩
      simp [hnot]
  rw [h_sum_eq, withDensity_finsetSum Finset.univ volume _
    (fun j _ ↦ measurable_const.indicator (measurableSet_boxCell x0 L m j)), proxyMeasure_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [withDensity_indicator (measurableSet_boxCell x0 L m j), withDensity_const, hcell_int j,
    boxUniformMeasure_eq_smul_volume_restrict _ hη, smul_smul, boxCell_eq_box,
    Measure.restrict_congr_set (box_ae_eq_boxClosed _ _), ← boxCell_eq_box,
    ENNReal.ofReal_mul (by positivity), mul_comm (ENNReal.ofReal _), measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top P _)]

/-- `volume`-a.e. identification of `(proxyMeasure P x0 L m).rnDeriv volume` with
`cubeAverage h x0 L m`. -/
theorem rnDeriv_proxyMeasure_toReal_ae_eq_cubeAverage {P : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure P] (hPac : P ≪ volume) (x0 : EuclideanSpace ℝ (Fin d)) {L : ℝ}
    (hL : 0 < L) {m : ℕ} (hm : 1 ≤ m) :
    ∀ᵐ ξ ∂volume, ((proxyMeasure P x0 L m).rnDeriv volume ξ).toReal =
      cubeAverage (fun y ↦ (P.rnDeriv volume y).toReal) x0 L m ξ := by
  let h : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ (P.rnDeriv volume y).toReal
  have hrn :=
    Measure.rnDeriv_withDensity volume ((measurable_cubeAverage h x0 L m).ennreal_ofReal)
  rw [← proxyMeasure_eq_withDensity_cubeAverage hPac x0 hL hm] at hrn
  filter_upwards [hrn] with ξ hξ
  rw [hξ, ENNReal.toReal_ofReal (cubeAverage_nonneg (fun _ ↦ ENNReal.toReal_nonneg) x0 L m ξ)]

/-- Cellwise decomposition of `bregmanQuantDistortion F (proxyMeasure P x0 L m) r Γ`. -/
theorem bregmanQuantDistortion_proxyMeasure_eq_sum (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (P : Measure (EuclideanSpace ℝ (Fin d))) (x0 : EuclideanSpace ℝ (Fin d)) (L : ℝ) (m : ℕ)
    (r : ℝ) {Γ : Finset (EuclideanSpace ℝ (Fin d))} (hΓ : Γ.Nonempty) :
    bregmanQuantDistortion F (proxyMeasure P x0 L m) r Γ =
      ∑ j ∈ posIdx P x0 L m, P (boxCell x0 L m j) *
        bregmanQuantDistortion F (boxUniformMeasure (cellCorner x0 L m j) (L / m)) r Γ := by
  rw [bregmanQuantDistortion_def, quantizationDistortion_of_nonempty _ _ _ hΓ,
    proxyMeasure_def, lintegral_finsetSum_measure]
  have hsum_all : (∑ j : Fin d → Fin m, ∫⁻ ξ, (Γ.inf' hΓ fun a ↦ bregmanSqrtDist F ξ a) ^ r ∂
        (P (boxCell x0 L m j) • boxUniformMeasure (cellCorner x0 L m j) (L / m))) =
      ∑ j : Fin d → Fin m, P (boxCell x0 L m j) *
        bregmanQuantDistortion F (boxUniformMeasure (cellCorner x0 L m j) (L / m)) r Γ :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [lintegral_smul_measure, smul_eq_mul, bregmanQuantDistortion_def,
        quantizationDistortion_of_nonempty _ _ _ hΓ]
  rw [hsum_all]
  refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj_not ↦ ?_).symm
  rw [mem_posIdx_iff, not_lt, nonpos_iff_eq_zero] at hj_not; simp [hj_not]

end HypercubeProxy

/-! ### 3. Uniform Hessian Modulus and Mahalanobis Quadratic Comparisons -/

section HessianComparison

variable {d : ℕ}

/-- Operator-norm continuity modulus `w(∇²F, A, δ)` of `hessianOp F` on `A`. -/
def hessianModulus (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (A : Set (EuclideanSpace ℝ (Fin d))) (δ : ℝ) : ℝ :=
  sSup { t : ℝ | ∃ x ∈ A, ∃ y ∈ A, ‖x - y‖ ≤ δ ∧ t = ‖hessianOp F x - hessianOp F y‖ }

theorem hessianModulus_def (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (A : Set (EuclideanSpace ℝ (Fin d))) (δ : ℝ) :
    hessianModulus F A δ = sSup { t : ℝ | ∃ x ∈ A, ∃ y ∈ A, ‖x - y‖ ≤ δ ∧
      t = ‖hessianOp F x - hessianOp F y‖ } := by rfl

private lemma bddAbove_hessianModulus_set {U A : Set (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U)
    (hAcomp : IsCompact A) (hAU : A ⊆ U) (δ : ℝ) : BddAbove
      { t : ℝ | ∃ x ∈ A, ∃ y ∈ A, ‖x - y‖ ≤ δ ∧ t = ‖hessianOp F x - hessianOp F y‖ } := by
  by_cases hAne : A.Nonempty
  · obtain ⟨y₀, _, hy₀_max⟩ := hAcomp.exists_isMaxOn hAne (continuous_norm.comp_continuousOn
      fun y hy ↦ ((hF.contDiffAt (hU.mem_nhds (hAU hy))).continuousAt_fderiv_gradient
        le_rfl).continuousWithinAt)
    refine ⟨2 * ‖hessianOp F y₀‖, ?_⟩; rintro t ⟨x, hx, y, hy, _, rfl⟩
    exact (norm_sub_le _ _).trans ((add_le_add (hy₀_max hx) (hy₀_max hy)).trans_eq
      (two_mul _).symm)
  · rw [Set.not_nonempty_iff_eq_empty] at hAne; subst hAne; simp

/-- `hessianModulus F A δ` is nonnegative. -/
theorem hessianModulus_nonneg (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (A : Set (EuclideanSpace ℝ (Fin d))) (δ : ℝ) : 0 ≤ hessianModulus F A δ :=
  Real.sSup_nonneg fun _ ⟨_, _, _, _, _, ht⟩ ↦ ht ▸ norm_nonneg _

/-- Operator-norm difference bound `‖hessianOp F x - hessianOp F y‖ ≤ hessianModulus F A δ`. -/
theorem norm_hessianOp_sub_le_hessianModulus {U A : Set (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U)
    (hAcomp : IsCompact A) (hAU : A ⊆ U) {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ A) (hy : y ∈ A) {δ : ℝ} (hxy : ‖x - y‖ ≤ δ) :
    ‖hessianOp F x - hessianOp F y‖ ≤ hessianModulus F A δ :=
  le_csSup (bddAbove_hessianModulus_set hU hF hAcomp hAU δ) ⟨x, hx, y, hy, hxy, rfl⟩

/-- Uniform continuity of `hessianOp F` on compact `A ⊆ U` gives
`hessianModulus F A (Real.sqrt d * (L / m)) → 0` as `m → ∞`. -/
theorem tendsto_hessianModulus_zero {U A : Set (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U)
    (hAcomp : IsCompact A) (hAU : A ⊆ U) (L : ℝ) :
    Tendsto (fun m : ℕ ↦ hessianModulus F A (Real.sqrt d * (L / m))) atTop (𝓝 0) := by
  have hunif : UniformContinuousOn (hessianOp F) A :=
    hAcomp.uniformContinuousOn_of_continuous fun y hy ↦
      ((hF.contDiffAt (hU.mem_nhds (hAU hy))).continuousAt_fderiv_gradient
        le_rfl).continuousWithinAt
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨η, hη, hη_unif⟩ := Metric.uniformContinuousOn_iff.mp hunif (ε / 2) (half_pos hε)
  obtain ⟨M, hM⟩ := exists_nat_gt (Real.sqrt d * L / η)
  refine ⟨max 1 M, fun m hm ↦ ?_⟩
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (le_max_left 1 M).trans hm
  have h1 : Real.sqrt d * L / η < m := hM.trans_le (Nat.cast_le.mpr ((le_max_right 1 M).trans hm))
  have hdiam_lt : Real.sqrt d * (L / m) < η := by
    rw [show Real.sqrt d * (L / m) = Real.sqrt d * L / m by ring, div_lt_iff₀ hm_pos]
    exact ((div_mul_cancel₀ _ hη.ne').symm.trans_lt (mul_lt_mul_of_pos_right h1 hη)).trans_eq
      (mul_comm _ _)
  have hle : hessianModulus F A (Real.sqrt d * (L / m)) ≤ ε / 2 := by
    refine Real.sSup_le ?_ (half_pos hε).le
    rintro t ⟨x, hx, y, hy, hxy, rfl⟩; rw [← dist_eq_norm]
    exact (hη_unif x hx y hy (by rw [dist_eq_norm]; exact hxy.trans_lt hdiam_lt)).le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hessianModulus_nonneg F A _)]
  exact hle.trans_lt (half_lt_self hε)

private lemma dotProduct_mulVec_eq_inner_toEuclideanLin (S : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    dotProduct (star v.ofLp) (S.mulVec v.ofLp) = ⟪v, S.toEuclideanLin v⟫_ℝ := by
  rw [PiLp.inner_apply]
  simp only [star_trivial, dotProduct, Matrix.toLpLin_apply, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma inner_toEuclideanLin_add_smul_one (S : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    ⟪v, (S + ε • (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin v⟫_ℝ =
      ⟪v, S.toEuclideanLin v⟫_ℝ + ε * ‖v‖ ^ 2 := by
  rw [map_add, map_smul,
    show (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin = LinearMap.id by simp,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, inner_add_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq]

private lemma inner_toEuclideanLin_sub_smul_one (S : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    ⟪v, (S - ε • (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin v⟫_ℝ =
      ⟪v, S.toEuclideanLin v⟫_ℝ - ε * ‖v‖ ^ 2 := by
  rw [sub_eq_add_neg, ← neg_smul, inner_toEuclideanLin_add_smul_one, neg_mul, sub_eq_add_neg]

/-- `hessianMatrix F x + ε • 1` is positive definite whenever `(hessianMatrix F x).PosDef` and
`0 ≤ ε`. -/
theorem posDef_hessianMatrix_add_smul {U : Set (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (_ : IsOpen U) (_ : DifferentiableOn ℝ F U)
    {x : EuclideanSpace ℝ (Fin d)} (_ : x ∈ U) (hPos : (hessianMatrix F x).PosDef)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (hessianMatrix F x + ε • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hPos.isHermitian.add (Matrix.isHermitian_one.smul rfl), fun {w} hw ↦ ?_⟩
  let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 w
  have hpos_w := (Matrix.posDef_iff_dotProduct_mulVec.mp hPos).2 hw
  have hvw : w = v.ofLp := rfl
  rw [hvw, dotProduct_mulVec_eq_inner_toEuclideanLin] at hpos_w ⊢
  rw [inner_toEuclideanLin_add_smul_one]
  linarith [mul_nonneg hε (sq_nonneg ‖v‖)]

/-- `hessianMatrix F x - ε • 1` is positive definite whenever `hessianOp F x` has lower
ellipticity `c₀ > 0` and `ε ≤ c₀ / 2`. -/
theorem posDef_hessianMatrix_sub_smul {U : Set (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hU : IsOpen U) (hFd : DifferentiableOn ℝ F U)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U)
    (hg : DifferentiableAt ℝ (gradient F) x) {c₀ ε : ℝ} (hc₀ : 0 < c₀)
    (hellip : ∀ v, c₀ * ‖v‖ ^ 2 ≤ ⟪hessianOp F x v, v⟫_ℝ) (hε : ε ≤ c₀ / 2) :
    (hessianMatrix F x - ε • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨(isHermitian_hessianMatrix hU hFd hx hg).sub (Matrix.isHermitian_one.smul rfl),
    fun {w} hw ↦ ?_⟩
  let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 w
  have hv : v ≠ 0 := fun h ↦ hw (by simpa [v] using congrArg (WithLp.ofLp (p := 2)) h)
  rw [show w = v.ofLp from rfl, dotProduct_mulVec_eq_inner_toEuclideanLin,
    inner_toEuclideanLin_sub_smul_one, inner_toEuclideanLin_hessianMatrix, real_inner_comm]
  have hv_sq : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  nlinarith [hellip v, mul_le_mul_of_nonneg_right (by linarith : c₀ / 2 ≤ c₀ - ε) hv_sq.le,
    mul_pos (half_pos hc₀) hv_sq]

private lemma bregmanDiv_integral_mono_box {U A : Set (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hU : IsOpen U) (hUconv : Convex ℝ U)
    (hF : ContDiffOn ℝ 2 F U) (hAcomp : IsCompact A) (hAU : A ⊆ U)
    {x0 : EuclideanSpace ℝ (Fin d)} {L : ℝ} (hL : 0 ≤ L) {m : ℕ} (hm : 1 ≤ m)
    {j : Fin d → Fin m} (hboxA : boxClosed (cellCorner x0 L m j) (L / m) ⊆ A)
    {ξ a : EuclideanSpace ℝ (Fin d)} (hξ : ξ ∈ boxClosed (cellCorner x0 L m j) (L / m))
    (ha : a ∈ boxClosed (cellCorner x0 L m j) (L / m)) :
    (1 / 2 : ℝ) * ⟪ξ - a, (hessianMatrix F (cellCenter x0 L m j) -
        hessianModulus F A (Real.sqrt d * (L / m)) •
          (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin (ξ - a)⟫_ℝ ≤ bregmanDiv F ξ a ∧
    bregmanDiv F ξ a ≤ (1 / 2 : ℝ) * ⟪ξ - a, (hessianMatrix F (cellCenter x0 L m j) +
        hessianModulus F A (Real.sqrt d * (L / m)) •
          (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin (ξ - a)⟫_ℝ := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hc_box := cellCenter_mem_boxClosed x0 hL hm j
  let S := hessianMatrix F (cellCenter x0 L m j)
  let ε := hessianModulus F A (Real.sqrt d * (L / m))
  let q_lo := ⟪ξ - a, (S - ε • (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin (ξ - a)⟫_ℝ
  let q_hi := ⟪ξ - a, (S + ε • (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin (ξ - a)⟫_ℝ
  have hγ : ∀ u ∈ Set.Icc (0 : ℝ) 1, a + u • (ξ - a) ∈ U := fun u hu ↦ by
    rw [show a + u • (ξ - a) = (1 - u) • a + u • ξ by module]
    exact hUconv (hAU (hboxA ha)) (hAU (hboxA hξ)) (sub_nonneg.mpr hu.2) hu.1
      (sub_add_cancel 1 u)
  have hH : ContinuousOn (fun u : ℝ ↦ hessianOp F (a + u • (ξ - a))) (Set.Icc (0 : ℝ) 1) :=
    ContinuousOn.comp (t := U)
      (fun _ hy ↦ ((hF.contDiffAt (hU.mem_nhds hy)).continuousAt_fderiv_gradient
        le_rfl).continuousWithinAt)
      (by fun_prop : Continuous fun w : ℝ ↦ a + w • (ξ - a)).continuousOn hγ
  have hint_mid : IntervalIntegrable
      (fun u : ℝ ↦ (1 - u) * ⟪hessianOp F (a + u • (ξ - a)) (ξ - a), ξ - a⟫_ℝ) volume 0 1 :=
    ((continuousOn_const.sub continuousOn_id).mul (((ContinuousLinearMap.apply ℝ
      (EuclideanSpace ℝ (Fin d)) (ξ - a)).continuous.comp_continuousOn hH).inner
      continuousOn_const)).intervalIntegrable_of_Icc zero_le_one
  have hint_const : ∀ q : ℝ, IntervalIntegrable (fun u : ℝ ↦ (1 - u) * q) volume 0 1 := fun _ ↦
    ((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable 0 1
  have hval : ∀ q : ℝ, (∫ u in (0 : ℝ)..1, (1 - u) * q) = (1 / 2 : ℝ) * q := fun q ↦ by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_sub
      intervalIntegrable_const (continuous_id'.intervalIntegrable 0 1),
      intervalIntegral.integral_const, integral_id]; norm_num
  have hpt : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      q_lo ≤ ⟪hessianOp F (a + u • (ξ - a)) (ξ - a), ξ - a⟫_ℝ ∧
      ⟪hessianOp F (a + u • (ξ - a)) (ξ - a), ξ - a⟫_ℝ ≤ q_hi := fun u hu ↦ by
    have hu_box : a + u • (ξ - a) ∈ boxClosed (cellCorner x0 L m j) (L / m) := by
      rw [show a + u • (ξ - a) = (1 - u) • a + u • ξ by module]
      exact (convex_boxClosed _ _) ha hξ (sub_nonneg.mpr hu.2) hu.1 (sub_add_cancel 1 u)
    have hop := norm_hessianOp_sub_le_hessianModulus hU hF hAcomp hAU (hboxA hu_box)
      (hboxA hc_box) (norm_sub_le_sqrt_mul_of_mem_boxClosed (div_nonneg hL hm_pos.le) hu_box
        hc_box)
    have hsym : ⟪hessianOp F (a + u • (ξ - a)) (ξ - a), ξ - a⟫_ℝ =
        ⟪ξ - a, hessianOp F (a + u • (ξ - a)) (ξ - a)⟫_ℝ := real_inner_comm _ _
    have habs : |⟪ξ - a, hessianOp F (a + u • (ξ - a)) (ξ - a)⟫_ℝ -
        ⟪ξ - a, S.toEuclideanLin (ξ - a)⟫_ℝ| ≤ ε * ‖ξ - a‖ ^ 2 := by
      rw [inner_toEuclideanLin_hessianMatrix, ← inner_sub_right, ← sub_apply]
      have h1 := (abs_real_inner_le_norm (ξ - a)
        ((hessianOp F (a + u • (ξ - a)) - hessianOp F (cellCenter x0 L m j)) (ξ - a))).trans
        (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ (ξ - a)) (norm_nonneg _))
      exact h1.trans ((mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hop (norm_nonneg _)) (norm_nonneg _)).trans_eq (by ring))
    have hq_lo := inner_toEuclideanLin_sub_smul_one S ε (ξ - a)
    have hq_hi := inner_toEuclideanLin_add_smul_one S ε (ξ - a)
    rcases abs_le.mp habs with ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  rw [bregmanDiv_eq_integral_one_sub hU hUconv hF (hAU (hboxA hξ)) (hAU (hboxA ha))]
  exact ⟨(hval q_lo).symm.trans_le (intervalIntegral.integral_mono_on zero_le_one
      (hint_const q_lo) hint_mid fun u hu ↦ mul_le_mul_of_nonneg_left (hpt u hu).1
        (sub_nonneg.mpr hu.2)),
    (intervalIntegral.integral_mono_on zero_le_one hint_mid (hint_const q_hi) fun u hu ↦
      mul_le_mul_of_nonneg_left (hpt u hu).2 (sub_nonneg.mpr hu.2)).trans_eq (hval q_hi)⟩

/-- Upper quadratic comparison on `boxClosed (cellCorner x0 L m j) (L / m)`:
`bregmanDiv F ξ a ≤ (1 / 2) * ⟪ξ - a, (S_j + ε_m I)(ξ - a)⟫`. -/
theorem bregmanDiv_le_half_mahalanobis_add {U A : Set (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hU : IsOpen U) (hUconv : Convex ℝ U)
    (hF : ContDiffOn ℝ 2 F U) (hAcomp : IsCompact A) (hAU : A ⊆ U)
    {x0 : EuclideanSpace ℝ (Fin d)} {L : ℝ} (hL : 0 ≤ L) {m : ℕ} (hm : 1 ≤ m)
    {j : Fin d → Fin m} (hboxA : boxClosed (cellCorner x0 L m j) (L / m) ⊆ A)
    {ξ a : EuclideanSpace ℝ (Fin d)} (hξ : ξ ∈ boxClosed (cellCorner x0 L m j) (L / m))
    (ha : a ∈ boxClosed (cellCorner x0 L m j) (L / m)) :
    bregmanDiv F ξ a ≤ (1 / 2 : ℝ) * ⟪ξ - a, (hessianMatrix F (cellCenter x0 L m j) +
      hessianModulus F A (Real.sqrt d * (L / m)) •
        (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin (ξ - a)⟫_ℝ :=
  (bregmanDiv_integral_mono_box hU hUconv hF hAcomp hAU hL hm hboxA hξ ha).2

/-- Lower quadratic comparison on `boxClosed (cellCorner x0 L m j) (L / m)`:
`(1 / 2) * ⟪ξ - a, (S_j - ε_m I)(ξ - a)⟫ ≤ bregmanDiv F ξ a`. -/
theorem half_mahalanobis_sub_le_bregmanDiv {U A : Set (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hU : IsOpen U) (hUconv : Convex ℝ U)
    (hF : ContDiffOn ℝ 2 F U) (hAcomp : IsCompact A) (hAU : A ⊆ U)
    {x0 : EuclideanSpace ℝ (Fin d)} {L : ℝ} (hL : 0 ≤ L) {m : ℕ} (hm : 1 ≤ m)
    {j : Fin d → Fin m} (hboxA : boxClosed (cellCorner x0 L m j) (L / m) ⊆ A)
    {ξ a : EuclideanSpace ℝ (Fin d)} (hξ : ξ ∈ boxClosed (cellCorner x0 L m j) (L / m))
    (ha : a ∈ boxClosed (cellCorner x0 L m j) (L / m)) :
    (1 / 2 : ℝ) * ⟪ξ - a, (hessianMatrix F (cellCenter x0 L m j) -
      hessianModulus F A (Real.sqrt d * (L / m)) •
        (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin (ξ - a)⟫_ℝ ≤ bregmanDiv F ξ a :=
  (bregmanDiv_integral_mono_box hU hUconv hF hAcomp hAU hL hm hboxA hξ ha).1

/-- Combined threshold existence: produces compact `K_env ⊆ U` and `m₁ ≥ 1` such that for all
`m ≥ m₁` and `j ∈ activeIdx K x0 L m`, `boxClosed (cellCorner x0 L m j) (L / m) ⊆ K_env` and
`hessianMatrix F (cellCenter x0 L m j) - hessianModulus F K_env (√d * L / m) • 1` is `PosDef`. -/
theorem exists_proxy_threshold_posDef {U K : Set (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U)
    (hPos : ∀ x ∈ U, (hessianMatrix F x).PosDef) (hKcomp : IsCompact K) (hKU : K ⊆ U)
    (x0 : EuclideanSpace ℝ (Fin d)) {L : ℝ} (hL : 0 < L) :
    ∃ (K_env : Set (EuclideanSpace ℝ (Fin d))) (m₁ : ℕ),
      IsCompact K_env ∧ K_env ⊆ U ∧ 1 ≤ m₁ ∧
      ∀ {m : ℕ}, m₁ ≤ m → ∀ j ∈ activeIdx K x0 L m,
        boxClosed (cellCorner x0 L m j) (L / m) ⊆ K_env ∧
        (hessianMatrix F (cellCenter x0 L m j) - hessianModulus F K_env (Real.sqrt d * (L / m)) •
          (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := by
  obtain ⟨ε₀, hε₀, hKeps, hKenv_comp, hKenv_sub⟩ :=
    exists_epsInterior_cover_of_isCompact hU hKcomp hKU x0 L
  let K_env := boxClosed x0 L ∩ closure (epsInterior U ε₀)
  obtain ⟨m₀, hm₀, hm₀_sub⟩ := exists_activeIdx_subset_compact_epsInterior x0 hL hε₀ hKeps
  have hFd : DifferentiableOn ℝ F U := hF.differentiableOn two_ne_zero
  obtain ⟨c₀, _, hc₀, _, hc₀_le, _⟩ := exists_uniform_hessian_bounds hU hF hKenv_comp hKenv_sub
    fun y hy ↦ (posDef_hessianMatrix_iff hU hFd (hKenv_sub hy)
      (differentiableAt_gradient_of_contDiffOn hU hF (hKenv_sub hy))).mp (hPos y (hKenv_sub hy))
  obtain ⟨m₂, hm₂⟩ := ((tendsto_hessianModulus_zero hU hF hKenv_comp hKenv_sub L).eventually
    (Iic_mem_nhds (half_pos hc₀))).exists_forall_of_atTop
  refine ⟨K_env, max m₀ m₂, hKenv_comp, hKenv_sub, hm₀.trans (le_max_left _ _),
    fun {m} hm j hj ↦ ?_⟩
  have hbox := hm₀_sub ((le_max_left m₀ m₂).trans hm) j hj
  have hc_mem := hbox (cellCenter_mem_boxClosed x0 hL.le
    (hm₀.trans ((le_max_left m₀ m₂).trans hm)) j)
  exact ⟨hbox, posDef_hessianMatrix_sub_smul hU hFd (hKenv_sub hc_mem)
    (differentiableAt_gradient_of_contDiffOn hU hF (hKenv_sub hc_mem)) hc₀
    (hc₀_le _ hc_mem) (hm₂ m ((le_max_right m₀ m₂).trans hm))⟩

/-- Restricting codebooks to `boxClosed x0 s` (`0 < s`) preserves optimal Mahalanobis quantization
distortion of `boxUniformMeasure x0 s` whenever `S.PosDef`. -/
theorem optQuantizationDistortion_mahalanobis_boxClosed_eq_univ {d : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) (x0 : EuclideanSpace ℝ (Fin d))
    {s : ℝ} (hs : 0 < s) {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    optQuantizationDistortion (mahalanobisDist S hS.posSemidef)
        (boxUniformMeasure x0 s) (boxClosed x0 s) r n =
      optQuantizationDistortion (mahalanobisDist S hS.posSemidef)
        (boxUniformMeasure x0 s) Set.univ r n := by
  let L_S := (CFC.sqrt S).toEuclideanCLE (det_cfcSqrt_pos hS).ne'
  let e : EuclideanSpace ℝ (Fin d) ≃ᵐ EuclideanSpace ℝ (Fin d) :=
    L_S.toHomeomorph.toMeasurableEquiv
  let C := boxClosed x0 s
  have heC_closed : IsClosed (e '' C) :=
    ((isCompact_boxClosed x0 s).image L_S.continuous).isClosed
  have hmap_supp : ((boxUniformMeasure x0 s).map e) (e '' C)ᶜ = 0 := by
    rw [Measure.map_apply e.measurable heC_closed.isOpen_compl.measurableSet,
      show e ⁻¹' (e '' C)ᶜ = Cᶜ by ext ξ; simp]
    exact boxUniformMeasure_compl_eq_zero x0 hs
  have hdist : (fun ξ a : EuclideanSpace ℝ (Fin d) ↦ edist (e ξ) (e a)) =
      mahalanobisDist S hS.posSemidef := by
    ext ξ a
    have heq : ∀ z, e z = Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) z := fun z ↦ by
      simp [e, L_S, Matrix.toEuclideanCLE_apply]
    rw [heq ξ, heq a]; exact (mahalanobisDist_eq_edist_sqrt S hS.posSemidef ξ a).symm
  have h1 := optQuantizationDistortion_map_equiv edist (boxUniformMeasure x0 s) e C r n
  have h2 := optQuantizationDistortion_map_equiv edist (boxUniformMeasure x0 s) e Set.univ r n
  rw [hdist] at h1 h2; rw [Set.image_univ.trans e.surjective.range_eq] at h2
  rw [← h1, optQuantizationDistortion_edist_closedConvex_eq _ ⟨e x0, Set.mem_image_of_mem _
    fun _ ↦ ⟨le_rfl, by linarith⟩⟩ heC_closed
    ((convex_boxClosed x0 s).linear_image L_S.toLinearMap) hmap_supp hr n, ← h2]

end HessianComparison

end Papers.arxiv_2604_02354

end
