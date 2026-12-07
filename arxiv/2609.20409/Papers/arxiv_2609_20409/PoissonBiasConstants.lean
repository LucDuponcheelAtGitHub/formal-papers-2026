module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Djamel Rassem Lamouri, Dorian Baudry,
   Nicolas Gast, "The Bias of Nonlinear Two-Time-scale Stochastic Approximation under Constant
   Step-Sizes", arXiv:2609.20409 (v1), https://arxiv.org/abs/2609.20409. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_20409.PoissonBias
public import Papers.arxiv_2609_20409.ProblemBounds

import Papers.arxiv_2609_20409.PoissonBiasSums
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Bias Poisson Constants and Lemma 7

This module defines the explicit bias Poisson constants `biasA1`--`biasD4` and proves Lemma 7
from Appendix E of Djamel Rassem Lamouri, Dorian Baudry, and
Nicolas Gast, *"The Bias of Nonlinear Two-Time-scale Stochastic Approximation under Constant
Step-Sizes"* (`arXiv:2609.20409v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_20409.biasFastNoiseLip`, `Papers.arxiv_2609_20409.biasSlowNoiseLip`,
  `Papers.arxiv_2609_20409.biasFastDriftNorm`, `Papers.arxiv_2609_20409.biasSlowDriftNorm`,
  `Papers.arxiv_2609_20409.biasSlowWeightBound`,
  `Papers.arxiv_2609_20409.biasA1`--`Papers.arxiv_2609_20409.biasD4`: explicit constants
  appearing in Lemma 7 and Theorem 3.
- `Papers.arxiv_2609_20409.lemma_bias_poisson`: bounds on the fast and slow matrix-weighted
  Markovian Poisson sums in the Sylvester-transformed bias recursion under `A.1`--`A.4` and `B.1`.

## Source correspondence

- Appendix E, Lemma 7 (`Sections/Appendix_Sections/lemmas.tex:598-782`):
  `biasA1`--`biasD4`, `lemma_bias_poisson`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped BigOperators ENNReal Matrix NNReal

namespace Papers.arxiv_2609_20409

section BiasPoisson

open scoped Matrix.Norms.L2Operator

section BiasConstants

variable {ι_x ι_y Ξ : Type*} [Fintype ι_x] [DecidableEq ι_x] [Fintype ι_y] [DecidableEq ι_y]
  [Fintype Ξ] [DecidableEq Ξ]
  (f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_x)
  (g : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_y)
  (K : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Matrix Ξ Ξ ℝ)
  (𝒳 : Set (EuclideanSpace ℝ ι_x)) (𝒴 : Set (EuclideanSpace ℝ ι_y)) (L_K L_f L_g : ℝ)
  (J_xx : Matrix ι_x ι_x ℝ) (J_xy : Matrix ι_x ι_y ℝ)
  (J_yx : Matrix ι_y ι_x ℝ) (J_yy : Matrix ι_y ι_y ℝ)

omit [DecidableEq ι_x] [DecidableEq ι_y] in
/-- Combined Poisson-potential and kernel-drift Lipschitz rate `L_{v_f} + |Ξ| L_K M_ξ`. -/
def biasFastNoiseLip : ℝ :=
  lipPoissonFast K 𝒳 𝒴 f L_K L_f + (Fintype.card Ξ : ℝ) * L_K * boundXi f g K 𝒳 𝒴 L_f

omit [DecidableEq ι_x] [DecidableEq ι_y] in
/-- Definitional expansion of `Papers.arxiv_2609_20409.biasFastNoiseLip`. -/
theorem biasFastNoiseLip_def : biasFastNoiseLip f g K 𝒳 𝒴 L_K L_f =
    lipPoissonFast K 𝒳 𝒴 f L_K L_f + (Fintype.card Ξ : ℝ) * L_K * boundXi f g K 𝒳 𝒴 L_f := by rfl

omit [DecidableEq ι_x] [DecidableEq ι_y] in
/-- Nonnegativity of `biasFastNoiseLip`. -/
theorem biasFastNoiseLip_nonneg {L_K L_f : ℝ} (hLK : 0 ≤ L_K) (hLf : 0 ≤ L_f) :
    0 ≤ biasFastNoiseLip f g K 𝒳 𝒴 L_K L_f := by
  rw [biasFastNoiseLip_def]; have := lipPoissonFast_nonneg K 𝒳 𝒴 f hLK hLf
  have := boundXi_nonneg f g K 𝒳 𝒴 L_f; positivity

omit [DecidableEq ι_x] [DecidableEq ι_y] in
/-- Combined Poisson-potential and kernel-drift Lipschitz rate `L_{v_g} + |Ξ| L_K M_ξ`. -/
def biasSlowNoiseLip : ℝ :=
  lipPoissonSlow K 𝒳 𝒴 g L_K L_g + (Fintype.card Ξ : ℝ) * L_K * boundXi f g K 𝒳 𝒴 L_f

omit [DecidableEq ι_x] [DecidableEq ι_y] in
/-- Definitional expansion of `Papers.arxiv_2609_20409.biasSlowNoiseLip`. -/
theorem biasSlowNoiseLip_def : biasSlowNoiseLip f g K 𝒳 𝒴 L_K L_f L_g =
    lipPoissonSlow K 𝒳 𝒴 g L_K L_g + (Fintype.card Ξ : ℝ) * L_K * boundXi f g K 𝒳 𝒴 L_f := by rfl

omit [DecidableEq ι_x] [DecidableEq ι_y] in
/-- Nonnegativity of `biasSlowNoiseLip`. -/
theorem biasSlowNoiseLip_nonneg {L_K L_g : ℝ} (L_f : ℝ) (hLK : 0 ≤ L_K) (hLg : 0 ≤ L_g) :
    0 ≤ biasSlowNoiseLip f g K 𝒳 𝒴 L_K L_f L_g := by
  rw [biasSlowNoiseLip_def]; have := lipPoissonSlow_nonneg K 𝒳 𝒴 g hLK hLg
  have := boundXi_nonneg f g K 𝒳 𝒴 L_f; positivity

/-- Fast drift-matrix operator norm bound `C_{Jx} = ‖J_{xx}‖ + (R_U + ‖U₀‖) ‖J_{yx}‖`. -/
def biasFastDriftNorm : ℝ :=
  ‖J_xx‖ + (biasRadiusU J_xx J_xy J_yx J_yy + ‖riccatiInit J_xx J_xy‖) * ‖J_yx‖

/-- Definitional expansion of `Papers.arxiv_2609_20409.biasFastDriftNorm`. -/
theorem biasFastDriftNorm_def : biasFastDriftNorm J_xx J_xy J_yx J_yy =
    ‖J_xx‖ + (biasRadiusU J_xx J_xy J_yx J_yy + ‖riccatiInit J_xx J_xy‖) * ‖J_yx‖ := by rfl

/-- Nonnegativity of `biasFastDriftNorm`. -/
theorem biasFastDriftNorm_nonneg : 0 ≤ biasFastDriftNorm J_xx J_xy J_yx J_yy := by
  rw [biasFastDriftNorm_def]; have := biasRadiusU_nonneg J_xx J_xy J_yx J_yy; positivity

/-- Slow drift-matrix operator norm bound `C_{Jy} = ‖Δ‖ + ‖J_{yx}‖ R_U`. -/
def biasSlowDriftNorm : ℝ :=
  ‖J_yy - J_yx * J_xx⁻¹ * J_xy‖ + ‖J_yx‖ * biasRadiusU J_xx J_xy J_yx J_yy

/-- Definitional expansion of `Papers.arxiv_2609_20409.biasSlowDriftNorm`. -/
theorem biasSlowDriftNorm_def : biasSlowDriftNorm J_xx J_xy J_yx J_yy =
    ‖J_yy - J_yx * J_xx⁻¹ * J_xy‖ + ‖J_yx‖ * biasRadiusU J_xx J_xy J_yx J_yy := by rfl

/-- Nonnegativity of `biasSlowDriftNorm`. -/
theorem biasSlowDriftNorm_nonneg : 0 ≤ biasSlowDriftNorm J_xx J_xy J_yx J_yy := by
  rw [biasSlowDriftNorm_def]; have := biasRadiusU_nonneg J_xx J_xy J_yx J_yy; positivity

/-- Slow transform weight bound `1 + R_X (R_U + ‖U₀‖)` for `‖X U + I‖`. -/
def biasSlowWeightBound : ℝ :=
  1 + sylvesterRadius J_xx J_yx * (biasRadiusU J_xx J_xy J_yx J_yy + ‖riccatiInit J_xx J_xy‖)

/-- Definitional expansion of `Papers.arxiv_2609_20409.biasSlowWeightBound`. -/
theorem biasSlowWeightBound_def : biasSlowWeightBound J_xx J_xy J_yx J_yy =
    1 + sylvesterRadius J_xx J_yx * (biasRadiusU J_xx J_xy J_yx J_yy + ‖riccatiInit J_xx J_xy‖) :=
  by rfl

/-- Nonnegativity of `biasSlowWeightBound`. -/
theorem biasSlowWeightBound_nonneg : 0 ≤ biasSlowWeightBound J_xx J_xy J_yx J_yy := by
  rw [biasSlowWeightBound_def]; have := sylvesterRadius_nonneg J_xx J_yx
  have := biasRadiusU_nonneg J_xx J_xy J_yx J_yy; positivity

/-- Bias Poisson constant `A₁` (coefficient of `α` in the fast block). -/
def biasA1 : ℝ :=
  let L := lyapunovSolution J_xx
  Real.sqrt (condNumber L) * (8 * ‖L‖) * biasFastNoiseLip f g K 𝒳 𝒴 L_K L_f *
    boundF f 𝒳 𝒴 L_f +
  boundXi f g K 𝒳 𝒴 L_f * (Real.sqrt (condNumber L) + 4 +
    (8 * ‖L‖) * biasFastDriftNorm J_xx J_xy J_yx J_yy * 4 * Real.sqrt (condNumber L))

/-- Definitional expansion of `Papers.arxiv_2609_20409.biasA1`. -/
theorem biasA1_def : biasA1 f g K 𝒳 𝒴 L_K L_f J_xx J_xy J_yx J_yy =
    Real.sqrt (condNumber (lyapunovSolution J_xx)) * (8 * ‖lyapunovSolution J_xx‖) *
      biasFastNoiseLip f g K 𝒳 𝒴 L_K L_f * boundF f 𝒳 𝒴 L_f +
    boundXi f g K 𝒳 𝒴 L_f * (Real.sqrt (condNumber (lyapunovSolution J_xx)) + 4 +
      (8 * ‖lyapunovSolution J_xx‖) * biasFastDriftNorm J_xx J_xy J_yx J_yy * 4 *
        Real.sqrt (condNumber (lyapunovSolution J_xx))) := by rfl

/-- Nonnegativity of `biasA1`. -/
theorem biasA1_nonneg {L_K L_f : ℝ} (hLK : 0 ≤ L_K) (hLf : 0 ≤ L_f) :
    0 ≤ biasA1 f g K 𝒳 𝒴 L_K L_f J_xx J_xy J_yx J_yy := by
  rw [biasA1_def]; have := biasFastNoiseLip_nonneg f g K 𝒳 𝒴 hLK hLf
  have := boundXi_nonneg f g K 𝒳 𝒴 L_f; have := boundF_nonneg f 𝒳 𝒴 hLf
  have := biasFastDriftNorm_nonneg J_xx J_xy J_yx J_yy; positivity

omit [DecidableEq ι_y] in
/-- Bias Poisson constant `A₂` (coefficient of `β` from the fast `ψ` sum). -/
def biasA2 : ℝ :=
  Real.sqrt (condNumber (lyapunovSolution J_xx)) * (8 * ‖lyapunovSolution J_xx‖) *
    biasFastNoiseLip f g K 𝒳 𝒴 L_K L_f * boundG g 𝒳 𝒴

omit [DecidableEq ι_y] in
/-- Definitional expansion of `Papers.arxiv_2609_20409.biasA2`. -/
theorem biasA2_def : biasA2 f g K 𝒳 𝒴 L_K L_f J_xx =
    Real.sqrt (condNumber (lyapunovSolution J_xx)) * (8 * ‖lyapunovSolution J_xx‖) *
      biasFastNoiseLip f g K 𝒳 𝒴 L_K L_f * boundG g 𝒳 𝒴 := by rfl

omit [DecidableEq ι_y] in
/-- Nonnegativity of `biasA2`. -/
theorem biasA2_nonneg {L_K L_f : ℝ} (hLK : 0 ≤ L_K) (hLf : 0 ≤ L_f) :
    0 ≤ biasA2 f g K 𝒳 𝒴 L_K L_f J_xx := by
  rw [biasA2_def]; have := biasFastNoiseLip_nonneg f g K 𝒳 𝒴 hLK hLf
  have := boundG_nonneg g 𝒳 𝒴; positivity

/-- Bias Poisson constant `A₃` (coefficient of `α²` in the fast block). -/
def biasA3 : ℝ :=
  Real.sqrt (condNumber (lyapunovSolution J_xx)) *
    (biasFastNoiseLip f g K 𝒳 𝒴 L_K L_f * boundF f 𝒳 𝒴 L_f +
      biasFastDriftNorm J_xx J_xy J_yx J_yy * 4 * boundXi f g K 𝒳 𝒴 L_f)

/-- Definitional expansion of `Papers.arxiv_2609_20409.biasA3`. -/
theorem biasA3_def : biasA3 f g K 𝒳 𝒴 L_K L_f J_xx J_xy J_yx J_yy =
    Real.sqrt (condNumber (lyapunovSolution J_xx)) *
      (biasFastNoiseLip f g K 𝒳 𝒴 L_K L_f * boundF f 𝒳 𝒴 L_f +
        biasFastDriftNorm J_xx J_xy J_yx J_yy * 4 * boundXi f g K 𝒳 𝒴 L_f) := by rfl

/-- Nonnegativity of `biasA3`. -/
theorem biasA3_nonneg {L_K L_f : ℝ} (hLK : 0 ≤ L_K) (hLf : 0 ≤ L_f) :
    0 ≤ biasA3 f g K 𝒳 𝒴 L_K L_f J_xx J_xy J_yx J_yy := by
  rw [biasA3_def]; have := biasFastNoiseLip_nonneg f g K 𝒳 𝒴 hLK hLf
  have := boundXi_nonneg f g K 𝒳 𝒴 L_f; have := boundF_nonneg f 𝒳 𝒴 hLf
  have := biasFastDriftNorm_nonneg J_xx J_xy J_yx J_yy; positivity

omit [DecidableEq ι_y] in
/-- Bias Poisson constant `A₄` (coefficient of `α β` from the fast `ψ` sum). -/
def biasA4 : ℝ :=
  Real.sqrt (condNumber (lyapunovSolution J_xx)) *
    biasFastNoiseLip f g K 𝒳 𝒴 L_K L_f * boundG g 𝒳 𝒴

omit [DecidableEq ι_y] in
/-- Definitional expansion of `Papers.arxiv_2609_20409.biasA4`. -/
theorem biasA4_def : biasA4 f g K 𝒳 𝒴 L_K L_f J_xx =
    Real.sqrt (condNumber (lyapunovSolution J_xx)) *
      biasFastNoiseLip f g K 𝒳 𝒴 L_K L_f * boundG g 𝒳 𝒴 := by rfl

omit [DecidableEq ι_y] in
/-- Nonnegativity of `biasA4`. -/
theorem biasA4_nonneg {L_K L_f : ℝ} (hLK : 0 ≤ L_K) (hLf : 0 ≤ L_f) :
    0 ≤ biasA4 f g K 𝒳 𝒴 L_K L_f J_xx := by
  rw [biasA4_def]; have := biasFastNoiseLip_nonneg f g K 𝒳 𝒴 hLK hLf
  have := boundG_nonneg g 𝒳 𝒴; positivity

/-- Bias Poisson constant `B₁` (coefficient of `β` from the fast `φ` sum). -/
def biasB1 : ℝ :=
  let L := lyapunovSolution J_xx
  (biasRadiusU J_xx J_xy J_yx J_yy + ‖riccatiInit J_xx J_xy‖) *
    (Real.sqrt (condNumber L) * (8 * ‖L‖) * biasSlowNoiseLip f g K 𝒳 𝒴 L_K L_f L_g *
      boundF f 𝒳 𝒴 L_f + boundXi f g K 𝒳 𝒴 L_f * (Real.sqrt (condNumber L) + 4 +
      (8 * ‖L‖) * biasFastDriftNorm J_xx J_xy J_yx J_yy * 4 * Real.sqrt (condNumber L)))

/-- Definitional expansion of `Papers.arxiv_2609_20409.biasB1`. -/
theorem biasB1_def : biasB1 f g K 𝒳 𝒴 L_K L_f L_g J_xx J_xy J_yx J_yy =
    (biasRadiusU J_xx J_xy J_yx J_yy + ‖riccatiInit J_xx J_xy‖) *
      (Real.sqrt (condNumber (lyapunovSolution J_xx)) * (8 * ‖lyapunovSolution J_xx‖) *
        biasSlowNoiseLip f g K 𝒳 𝒴 L_K L_f L_g * boundF f 𝒳 𝒴 L_f +
      boundXi f g K 𝒳 𝒴 L_f * (Real.sqrt (condNumber (lyapunovSolution J_xx)) + 4 +
        (8 * ‖lyapunovSolution J_xx‖) * biasFastDriftNorm J_xx J_xy J_yx J_yy * 4 *
          Real.sqrt (condNumber (lyapunovSolution J_xx)))) := by rfl

/-- Nonnegativity of `biasB1`. -/
theorem biasB1_nonneg {L_K L_f L_g : ℝ} (hLK : 0 ≤ L_K) (hLf : 0 ≤ L_f) (hLg : 0 ≤ L_g) :
    0 ≤ biasB1 f g K 𝒳 𝒴 L_K L_f L_g J_xx J_xy J_yx J_yy := by
  rw [biasB1_def]; have := biasSlowNoiseLip_nonneg f g K 𝒳 𝒴 L_f hLK hLg
  have := boundXi_nonneg f g K 𝒳 𝒴 L_f; have := boundF_nonneg f 𝒳 𝒴 hLf
  have := biasRadiusU_nonneg J_xx J_xy J_yx J_yy
  have := biasFastDriftNorm_nonneg J_xx J_xy J_yx J_yy; positivity

/-- Bias Poisson constant `B₂` (coefficient of `β²` in the fast block). -/
def biasB2 : ℝ :=
  (biasRadiusU J_xx J_xy J_yx J_yy + ‖riccatiInit J_xx J_xy‖) *
    Real.sqrt (condNumber (lyapunovSolution J_xx)) *
    biasSlowNoiseLip f g K 𝒳 𝒴 L_K L_f L_g * boundG g 𝒳 𝒴

/-- Definitional expansion of `Papers.arxiv_2609_20409.biasB2`. -/
theorem biasB2_def : biasB2 f g K 𝒳 𝒴 L_K L_f L_g J_xx J_xy J_yx J_yy =
    (biasRadiusU J_xx J_xy J_yx J_yy + ‖riccatiInit J_xx J_xy‖) *
      Real.sqrt (condNumber (lyapunovSolution J_xx)) *
      biasSlowNoiseLip f g K 𝒳 𝒴 L_K L_f L_g * boundG g 𝒳 𝒴 := by rfl

/-- Nonnegativity of `biasB2`. -/
theorem biasB2_nonneg {L_K L_g : ℝ} (L_f : ℝ) (hLK : 0 ≤ L_K) (hLg : 0 ≤ L_g) :
    0 ≤ biasB2 f g K 𝒳 𝒴 L_K L_f L_g J_xx J_xy J_yx J_yy := by
  rw [biasB2_def]; have := biasSlowNoiseLip_nonneg f g K 𝒳 𝒴 L_f hLK hLg
  have := boundG_nonneg g 𝒳 𝒴; have := biasRadiusU_nonneg J_xx J_xy J_yx J_yy; positivity

/-- Bias Poisson constant `B₃` (coefficient of `α β` from the fast `φ` sum). -/
def biasB3 : ℝ :=
  (biasRadiusU J_xx J_xy J_yx J_yy + ‖riccatiInit J_xx J_xy‖) *
    Real.sqrt (condNumber (lyapunovSolution J_xx)) *
    (biasSlowNoiseLip f g K 𝒳 𝒴 L_K L_f L_g * boundF f 𝒳 𝒴 L_f +
      biasFastDriftNorm J_xx J_xy J_yx J_yy * 4 * boundXi f g K 𝒳 𝒴 L_f)

/-- Definitional expansion of `Papers.arxiv_2609_20409.biasB3`. -/
theorem biasB3_def : biasB3 f g K 𝒳 𝒴 L_K L_f L_g J_xx J_xy J_yx J_yy =
    (biasRadiusU J_xx J_xy J_yx J_yy + ‖riccatiInit J_xx J_xy‖) *
      Real.sqrt (condNumber (lyapunovSolution J_xx)) *
      (biasSlowNoiseLip f g K 𝒳 𝒴 L_K L_f L_g * boundF f 𝒳 𝒴 L_f +
        biasFastDriftNorm J_xx J_xy J_yx J_yy * 4 * boundXi f g K 𝒳 𝒴 L_f) := by rfl

/-- Nonnegativity of `biasB3`. -/
theorem biasB3_nonneg {L_K L_f L_g : ℝ} (hLK : 0 ≤ L_K) (hLf : 0 ≤ L_f) (hLg : 0 ≤ L_g) :
    0 ≤ biasB3 f g K 𝒳 𝒴 L_K L_f L_g J_xx J_xy J_yx J_yy := by
  rw [biasB3_def]; have := biasSlowNoiseLip_nonneg f g K 𝒳 𝒴 L_f hLK hLg
  have := boundXi_nonneg f g K 𝒳 𝒴 L_f; have := boundF_nonneg f 𝒳 𝒴 hLf
  have := biasRadiusU_nonneg J_xx J_xy J_yx J_yy
  have := biasFastDriftNorm_nonneg J_xx J_xy J_yx J_yy; positivity

/-- Bias Poisson constant `B₄` (coefficient of `β² / α` in the fast block). -/
def biasB4 : ℝ :=
  (biasRadiusU J_xx J_xy J_yx J_yy + ‖riccatiInit J_xx J_xy‖) *
    Real.sqrt (condNumber (lyapunovSolution J_xx)) * (8 * ‖lyapunovSolution J_xx‖) *
    biasSlowNoiseLip f g K 𝒳 𝒴 L_K L_f L_g * boundG g 𝒳 𝒴

/-- Definitional expansion of `Papers.arxiv_2609_20409.biasB4`. -/
theorem biasB4_def : biasB4 f g K 𝒳 𝒴 L_K L_f L_g J_xx J_xy J_yx J_yy =
    (biasRadiusU J_xx J_xy J_yx J_yy + ‖riccatiInit J_xx J_xy‖) *
      Real.sqrt (condNumber (lyapunovSolution J_xx)) * (8 * ‖lyapunovSolution J_xx‖) *
      biasSlowNoiseLip f g K 𝒳 𝒴 L_K L_f L_g * boundG g 𝒳 𝒴 := by rfl

/-- Nonnegativity of `biasB4`. -/
theorem biasB4_nonneg {L_K L_g : ℝ} (L_f : ℝ) (hLK : 0 ≤ L_K) (hLg : 0 ≤ L_g) :
    0 ≤ biasB4 f g K 𝒳 𝒴 L_K L_f L_g J_xx J_xy J_yx J_yy := by
  rw [biasB4_def]; have := biasSlowNoiseLip_nonneg f g K 𝒳 𝒴 L_f hLK hLg
  have := boundG_nonneg g 𝒳 𝒴; have := biasRadiusU_nonneg J_xx J_xy J_yx J_yy; positivity

/-- Bias Poisson constant `C₁` (coefficient of `β` from the slow `ψ` sum). -/
def biasC1 : ℝ :=
  let G := lyapunovSolution (J_yy - J_yx * J_xx⁻¹ * J_xy)
  sylvesterRadius J_xx J_yx *
    (Real.sqrt (condNumber G) * (8 * ‖G‖) * biasFastNoiseLip f g K 𝒳 𝒴 L_K L_f * boundG g 𝒳 𝒴 +
      boundXi f g K 𝒳 𝒴 L_f * (Real.sqrt (condNumber G) + 4 +
        (8 * ‖G‖) * biasSlowDriftNorm J_xx J_xy J_yx J_yy * 4 * Real.sqrt (condNumber G)))

/-- Definitional expansion of `Papers.arxiv_2609_20409.biasC1`. -/
theorem biasC1_def : biasC1 f g K 𝒳 𝒴 L_K L_f J_xx J_xy J_yx J_yy =
    sylvesterRadius J_xx J_yx *
      (Real.sqrt (condNumber (lyapunovSolution (J_yy - J_yx * J_xx⁻¹ * J_xy))) *
        (8 * ‖lyapunovSolution (J_yy - J_yx * J_xx⁻¹ * J_xy)‖) *
        biasFastNoiseLip f g K 𝒳 𝒴 L_K L_f * boundG g 𝒳 𝒴 +
      boundXi f g K 𝒳 𝒴 L_f *
        (Real.sqrt (condNumber (lyapunovSolution (J_yy - J_yx * J_xx⁻¹ * J_xy))) + 4 +
          (8 * ‖lyapunovSolution (J_yy - J_yx * J_xx⁻¹ * J_xy)‖) *
            biasSlowDriftNorm J_xx J_xy J_yx J_yy * 4 *
            Real.sqrt (condNumber (lyapunovSolution (J_yy - J_yx * J_xx⁻¹ * J_xy))))) := by rfl

/-- Nonnegativity of `biasC1`. -/
theorem biasC1_nonneg {L_K L_f : ℝ} (hLK : 0 ≤ L_K) (hLf : 0 ≤ L_f) :
    0 ≤ biasC1 f g K 𝒳 𝒴 L_K L_f J_xx J_xy J_yx J_yy := by
  rw [biasC1_def]; have := sylvesterRadius_nonneg J_xx J_yx
  have := biasFastNoiseLip_nonneg f g K 𝒳 𝒴 hLK hLf; have := boundXi_nonneg f g K 𝒳 𝒴 L_f
  have := boundG_nonneg g 𝒳 𝒴; have := biasSlowDriftNorm_nonneg J_xx J_xy J_yx J_yy; positivity

/-- Bias Poisson constant `C₂` (coefficient of `α` from the slow `ψ` sum). -/
def biasC2 : ℝ :=
  sylvesterRadius J_xx J_yx *
    Real.sqrt (condNumber (lyapunovSolution (J_yy - J_yx * J_xx⁻¹ * J_xy))) *
    (8 * ‖lyapunovSolution (J_yy - J_yx * J_xx⁻¹ * J_xy)‖) *
    biasFastNoiseLip f g K 𝒳 𝒴 L_K L_f * boundF f 𝒳 𝒴 L_f

/-- Definitional expansion of `Papers.arxiv_2609_20409.biasC2`. -/
theorem biasC2_def : biasC2 f g K 𝒳 𝒴 L_K L_f J_xx J_xy J_yx J_yy =
    sylvesterRadius J_xx J_yx *
      Real.sqrt (condNumber (lyapunovSolution (J_yy - J_yx * J_xx⁻¹ * J_xy))) *
      (8 * ‖lyapunovSolution (J_yy - J_yx * J_xx⁻¹ * J_xy)‖) *
      biasFastNoiseLip f g K 𝒳 𝒴 L_K L_f * boundF f 𝒳 𝒴 L_f := by rfl

/-- Nonnegativity of `biasC2`. -/
theorem biasC2_nonneg {L_K L_f : ℝ} (hLK : 0 ≤ L_K) (hLf : 0 ≤ L_f) :
    0 ≤ biasC2 f g K 𝒳 𝒴 L_K L_f J_xx J_xy J_yx J_yy := by
  rw [biasC2_def]; have := sylvesterRadius_nonneg J_xx J_yx
  have := biasFastNoiseLip_nonneg f g K 𝒳 𝒴 hLK hLf
  have := boundF_nonneg f 𝒳 𝒴 hLf; positivity

/-- Bias Poisson constant `C₃` (coefficient of `β²` from the slow `ψ` sum). -/
def biasC3 : ℝ :=
  sylvesterRadius J_xx J_yx *
    Real.sqrt (condNumber (lyapunovSolution (J_yy - J_yx * J_xx⁻¹ * J_xy))) *
    (biasFastNoiseLip f g K 𝒳 𝒴 L_K L_f * boundG g 𝒳 𝒴 +
      biasSlowDriftNorm J_xx J_xy J_yx J_yy * 4 * boundXi f g K 𝒳 𝒴 L_f)

/-- Definitional expansion of `Papers.arxiv_2609_20409.biasC3`. -/
theorem biasC3_def : biasC3 f g K 𝒳 𝒴 L_K L_f J_xx J_xy J_yx J_yy =
    sylvesterRadius J_xx J_yx *
      Real.sqrt (condNumber (lyapunovSolution (J_yy - J_yx * J_xx⁻¹ * J_xy))) *
      (biasFastNoiseLip f g K 𝒳 𝒴 L_K L_f * boundG g 𝒳 𝒴 +
        biasSlowDriftNorm J_xx J_xy J_yx J_yy * 4 * boundXi f g K 𝒳 𝒴 L_f) := by rfl

/-- Nonnegativity of `biasC3`. -/
theorem biasC3_nonneg {L_K L_f : ℝ} (hLK : 0 ≤ L_K) (hLf : 0 ≤ L_f) :
    0 ≤ biasC3 f g K 𝒳 𝒴 L_K L_f J_xx J_xy J_yx J_yy := by
  rw [biasC3_def]; have := sylvesterRadius_nonneg J_xx J_yx
  have := biasFastNoiseLip_nonneg f g K 𝒳 𝒴 hLK hLf; have := boundXi_nonneg f g K 𝒳 𝒴 L_f
  have := boundG_nonneg g 𝒳 𝒴; have := biasSlowDriftNorm_nonneg J_xx J_xy J_yx J_yy; positivity

/-- Bias Poisson constant `C₄` (coefficient of `α β` from the slow `ψ` sum). -/
def biasC4 : ℝ :=
  sylvesterRadius J_xx J_yx *
    Real.sqrt (condNumber (lyapunovSolution (J_yy - J_yx * J_xx⁻¹ * J_xy))) *
    biasFastNoiseLip f g K 𝒳 𝒴 L_K L_f * boundF f 𝒳 𝒴 L_f

/-- Definitional expansion of `Papers.arxiv_2609_20409.biasC4`. -/
theorem biasC4_def : biasC4 f g K 𝒳 𝒴 L_K L_f J_xx J_xy J_yx J_yy =
    sylvesterRadius J_xx J_yx *
      Real.sqrt (condNumber (lyapunovSolution (J_yy - J_yx * J_xx⁻¹ * J_xy))) *
      biasFastNoiseLip f g K 𝒳 𝒴 L_K L_f * boundF f 𝒳 𝒴 L_f := by rfl

/-- Nonnegativity of `biasC4`. -/
theorem biasC4_nonneg {L_K L_f : ℝ} (hLK : 0 ≤ L_K) (hLf : 0 ≤ L_f) :
    0 ≤ biasC4 f g K 𝒳 𝒴 L_K L_f J_xx J_xy J_yx J_yy := by
  rw [biasC4_def]; have := sylvesterRadius_nonneg J_xx J_yx
  have := biasFastNoiseLip_nonneg f g K 𝒳 𝒴 hLK hLf
  have := boundF_nonneg f 𝒳 𝒴 hLf; positivity

/-- Bias Poisson constant `D₁` (coefficient of `β` from the slow `φ` sum). -/
def biasD1 : ℝ :=
  let G := lyapunovSolution (J_yy - J_yx * J_xx⁻¹ * J_xy)
  biasSlowWeightBound J_xx J_xy J_yx J_yy *
    (Real.sqrt (condNumber G) * (8 * ‖G‖) * biasSlowNoiseLip f g K 𝒳 𝒴 L_K L_f L_g *
      boundG g 𝒳 𝒴 + boundXi f g K 𝒳 𝒴 L_f * (Real.sqrt (condNumber G) + 4 +
      (8 * ‖G‖) * biasSlowDriftNorm J_xx J_xy J_yx J_yy * 4 * Real.sqrt (condNumber G)))

/-- Definitional expansion of `Papers.arxiv_2609_20409.biasD1`. -/
theorem biasD1_def : biasD1 f g K 𝒳 𝒴 L_K L_f L_g J_xx J_xy J_yx J_yy =
    biasSlowWeightBound J_xx J_xy J_yx J_yy *
      (Real.sqrt (condNumber (lyapunovSolution (J_yy - J_yx * J_xx⁻¹ * J_xy))) *
        (8 * ‖lyapunovSolution (J_yy - J_yx * J_xx⁻¹ * J_xy)‖) *
        biasSlowNoiseLip f g K 𝒳 𝒴 L_K L_f L_g * boundG g 𝒳 𝒴 +
      boundXi f g K 𝒳 𝒴 L_f *
        (Real.sqrt (condNumber (lyapunovSolution (J_yy - J_yx * J_xx⁻¹ * J_xy))) + 4 +
          (8 * ‖lyapunovSolution (J_yy - J_yx * J_xx⁻¹ * J_xy)‖) *
            biasSlowDriftNorm J_xx J_xy J_yx J_yy * 4 *
            Real.sqrt (condNumber (lyapunovSolution (J_yy - J_yx * J_xx⁻¹ * J_xy))))) := by rfl

/-- Nonnegativity of `biasD1`. -/
theorem biasD1_nonneg {L_K L_g : ℝ} (L_f : ℝ) (hLK : 0 ≤ L_K) (hLg : 0 ≤ L_g) :
    0 ≤ biasD1 f g K 𝒳 𝒴 L_K L_f L_g J_xx J_xy J_yx J_yy := by
  rw [biasD1_def]; have := biasSlowWeightBound_nonneg J_xx J_xy J_yx J_yy
  have := biasSlowNoiseLip_nonneg f g K 𝒳 𝒴 L_f hLK hLg; have := boundXi_nonneg f g K 𝒳 𝒴 L_f
  have := boundG_nonneg g 𝒳 𝒴; have := biasSlowDriftNorm_nonneg J_xx J_xy J_yx J_yy; positivity

/-- Bias Poisson constant `D₂` (coefficient of `β²` from the slow `φ` sum). -/
def biasD2 : ℝ :=
  biasSlowWeightBound J_xx J_xy J_yx J_yy *
    Real.sqrt (condNumber (lyapunovSolution (J_yy - J_yx * J_xx⁻¹ * J_xy))) *
    (biasSlowNoiseLip f g K 𝒳 𝒴 L_K L_f L_g * boundG g 𝒳 𝒴 +
      biasSlowDriftNorm J_xx J_xy J_yx J_yy * 4 * boundXi f g K 𝒳 𝒴 L_f)

/-- Definitional expansion of `Papers.arxiv_2609_20409.biasD2`. -/
theorem biasD2_def : biasD2 f g K 𝒳 𝒴 L_K L_f L_g J_xx J_xy J_yx J_yy =
    biasSlowWeightBound J_xx J_xy J_yx J_yy *
      Real.sqrt (condNumber (lyapunovSolution (J_yy - J_yx * J_xx⁻¹ * J_xy))) *
      (biasSlowNoiseLip f g K 𝒳 𝒴 L_K L_f L_g * boundG g 𝒳 𝒴 +
        biasSlowDriftNorm J_xx J_xy J_yx J_yy * 4 * boundXi f g K 𝒳 𝒴 L_f) := by rfl

/-- Nonnegativity of `biasD2`. -/
theorem biasD2_nonneg {L_K L_g : ℝ} (L_f : ℝ) (hLK : 0 ≤ L_K) (hLg : 0 ≤ L_g) :
    0 ≤ biasD2 f g K 𝒳 𝒴 L_K L_f L_g J_xx J_xy J_yx J_yy := by
  rw [biasD2_def]; have := biasSlowWeightBound_nonneg J_xx J_xy J_yx J_yy
  have := biasSlowNoiseLip_nonneg f g K 𝒳 𝒴 L_f hLK hLg; have := boundXi_nonneg f g K 𝒳 𝒴 L_f
  have := boundG_nonneg g 𝒳 𝒴; have := biasSlowDriftNorm_nonneg J_xx J_xy J_yx J_yy; positivity

/-- Bias Poisson constant `D₃` (coefficient of `α β` from the slow `φ` sum). -/
def biasD3 : ℝ :=
  biasSlowWeightBound J_xx J_xy J_yx J_yy *
    Real.sqrt (condNumber (lyapunovSolution (J_yy - J_yx * J_xx⁻¹ * J_xy))) *
    biasSlowNoiseLip f g K 𝒳 𝒴 L_K L_f L_g * boundF f 𝒳 𝒴 L_f

/-- Definitional expansion of `Papers.arxiv_2609_20409.biasD3`. -/
theorem biasD3_def : biasD3 f g K 𝒳 𝒴 L_K L_f L_g J_xx J_xy J_yx J_yy =
    biasSlowWeightBound J_xx J_xy J_yx J_yy *
      Real.sqrt (condNumber (lyapunovSolution (J_yy - J_yx * J_xx⁻¹ * J_xy))) *
      biasSlowNoiseLip f g K 𝒳 𝒴 L_K L_f L_g * boundF f 𝒳 𝒴 L_f := by rfl

/-- Nonnegativity of `biasD3`. -/
theorem biasD3_nonneg {L_K L_f L_g : ℝ} (hLK : 0 ≤ L_K) (hLf : 0 ≤ L_f) (hLg : 0 ≤ L_g) :
    0 ≤ biasD3 f g K 𝒳 𝒴 L_K L_f L_g J_xx J_xy J_yx J_yy := by
  rw [biasD3_def]; have := biasSlowWeightBound_nonneg J_xx J_xy J_yx J_yy
  have := biasSlowNoiseLip_nonneg f g K 𝒳 𝒴 L_f hLK hLg
  have := boundF_nonneg f 𝒳 𝒴 hLf; positivity

/-- Bias Poisson constant `D₄` (coefficient of `α` from the slow `φ` sum). -/
def biasD4 : ℝ :=
  biasSlowWeightBound J_xx J_xy J_yx J_yy *
    Real.sqrt (condNumber (lyapunovSolution (J_yy - J_yx * J_xx⁻¹ * J_xy))) *
    (8 * ‖lyapunovSolution (J_yy - J_yx * J_xx⁻¹ * J_xy)‖) *
    biasSlowNoiseLip f g K 𝒳 𝒴 L_K L_f L_g * boundF f 𝒳 𝒴 L_f

/-- Definitional expansion of `Papers.arxiv_2609_20409.biasD4`. -/
theorem biasD4_def : biasD4 f g K 𝒳 𝒴 L_K L_f L_g J_xx J_xy J_yx J_yy =
    biasSlowWeightBound J_xx J_xy J_yx J_yy *
      Real.sqrt (condNumber (lyapunovSolution (J_yy - J_yx * J_xx⁻¹ * J_xy))) *
      (8 * ‖lyapunovSolution (J_yy - J_yx * J_xx⁻¹ * J_xy)‖) *
      biasSlowNoiseLip f g K 𝒳 𝒴 L_K L_f L_g * boundF f 𝒳 𝒴 L_f := by rfl

/-- Nonnegativity of `biasD4`. -/
theorem biasD4_nonneg {L_K L_f L_g : ℝ} (hLK : 0 ≤ L_K) (hLf : 0 ≤ L_f) (hLg : 0 ≤ L_g) :
    0 ≤ biasD4 f g K 𝒳 𝒴 L_K L_f L_g J_xx J_xy J_yx J_yy := by
  rw [biasD4_def]; have := biasSlowWeightBound_nonneg J_xx J_xy J_yx J_yy
  have := biasSlowNoiseLip_nonneg f g K 𝒳 𝒴 L_f hLK hLg
  have := boundF_nonneg f 𝒳 𝒴 hLf; positivity

end BiasConstants

section LemmaBiasPoisson

private lemma step_xy_ae_le {ι_x ι_y Ξ Ω : Type*} [Fintype ι_x] [Fintype ι_y] [Fintype Ξ]
    [DecidableEq Ξ] {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {𝒳 : Set (EuclideanSpace ℝ ι_x)} {𝒴 : Set (EuclideanSpace ℝ ι_y)}
    {x : ℕ → Ω → EuclideanSpace ℝ ι_x} {y : ℕ → Ω → EuclideanSpace ℝ ι_y} {ξ : ℕ → Ω → Ξ}
    {K : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Matrix Ξ Ξ ℝ}
    {hK : ∀ x' y', (K x' y').IsUnichain}
    {f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_x}
    {g : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_y}
    {h : EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x} {yStar : EuclideanSpace ℝ ι_y}
    {L_f μ_f L_g μ_g α β : ℝ} (hA1 : AssumptionA1 μ 𝒳 𝒴 x y)
    (hA3 : AssumptionA3 f (avgFastField f K hK) 𝒳 𝒴 h L_f μ_f)
    (hA4 : AssumptionA4 g (avgSlowField g K hK) 𝒴 h yStar L_g μ_g)
    (hRec : IsTTSARecursion f g α β x y ξ) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    ∀ᵐ ω ∂μ, ∀ m : ℕ, ‖x (m + 1) ω - x m ω‖ + ‖y (m + 1) ω - y m ω‖ ≤
      α * boundF f 𝒳 𝒴 L_f + β * boundG g 𝒳 𝒴 := by
  have hg_cont : ∀ ξ', Continuous (fun p : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y ↦
      g p.1 p.2 ξ') :=
    fun ξ' ↦ continuous_of_lipschitz_prod (fun a b ↦ g a b ξ') fun a b c d ↦ hA4.2.2.1 a b c d ξ'
  filter_upwards [ae_all_iff.mpr fun m ↦ (hA1.2.2 m).1.and (hA1.2.2 m).2] with ω hω m
  obtain ⟨hdx, hdy⟩ := step_xy_norm_le_aux hA1.1 hA1.2.1 hA3.1 hA3.2.2.1 hg_cont hRec hα hβ
    (hω m).1 (hω m).2
  exact add_le_add hdx hdy

/-- **Lemma 7**: bounds on the fast and slow matrix-weighted
Markovian Poisson sums in the Sylvester-transformed bias recursion under assumptions `A.1`--`A.4`
and `B.1`. -/
theorem lemma_bias_poisson {ι_x ι_y Ξ Ω : Type*}
    [Fintype ι_x] [DecidableEq ι_x] [Nonempty ι_x] [Fintype ι_y] [DecidableEq ι_y] [Nonempty ι_y]
    [Fintype Ξ] [DecidableEq Ξ] {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    [MeasurableSpace Ξ] [MeasurableSingletonClass Ξ]
    {𝒳 : Set (EuclideanSpace ℝ ι_x)} {𝒴 : Set (EuclideanSpace ℝ ι_y)}
    {x : ℕ → Ω → EuclideanSpace ℝ ι_x} {y : ℕ → Ω → EuclideanSpace ℝ ι_y} {ξ : ℕ → Ω → Ξ}
    {K : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Matrix Ξ Ξ ℝ}
    {hK : ∀ x' y', (K x' y').IsUnichain}
    {f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_x}
    {g : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_y}
    {h : EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x} {yStar : EuclideanSpace ℝ ι_y}
    {L_K L_f μ_f L_g μ_g M_2f M_2g α β : ℝ} {U : Matrix ι_x ι_y ℝ} {X : Matrix ι_y ι_x ℝ}
    (hx : ∀ m, Measurable (x m)) (hy : ∀ m, Measurable (y m)) (hξ : ∀ m, Measurable (ξ m))
    (hA1 : AssumptionA1 μ 𝒳 𝒴 x y) (hA2 : AssumptionA2 μ x y ξ K L_K)
    (hA3 : AssumptionA3 f (avgFastField f K hK) 𝒳 𝒴 h L_f μ_f)
    (hA4 : AssumptionA4 g (avgSlowField g K hK) 𝒴 h yStar L_g μ_g)
    (hB1 : AssumptionB1 (avgFastField f K hK) (avgSlowField g K hK) h yStar M_2f M_2g)
    (hRec : IsTTSARecursion f g α β x y ξ) (hα_pos : 0 < α)
    (hα_lt : α < biasAlphaStar (jacobianXX (avgFastField f K hK) (h yStar) yStar)
      (jacobianXY (avgFastField f K hK) (h yStar) yStar)
      (jacobianYX (avgSlowField g K hK) (h yStar) yStar)
      (jacobianYY (avgSlowField g K hK) (h yStar) yStar) μ_f)
    (hβ_pos : 0 < β)
    (hβ_lt : β < biasBetaStar (jacobianXX (avgFastField f K hK) (h yStar) yStar)
      (jacobianXY (avgFastField f K hK) (h yStar) yStar)
      (jacobianYX (avgSlowField g K hK) (h yStar) yStar)
      (jacobianYY (avgSlowField g K hK) (h yStar) yStar) μ_g)
    (hω_lt : β / α < biasOmegaStar (jacobianXX (avgFastField f K hK) (h yStar) yStar)
      (jacobianXY (avgFastField f K hK) (h yStar) yStar)
      (jacobianYX (avgSlowField g K hK) (h yStar) yStar)
      (jacobianYY (avgSlowField g K hK) (h yStar) yStar))
    (hU : U ∈ Metric.closedBall
      (riccatiInit (jacobianXX (avgFastField f K hK) (h yStar) yStar)
        (jacobianXY (avgFastField f K hK) (h yStar) yStar))
      (biasRadiusU (jacobianXX (avgFastField f K hK) (h yStar) yStar)
        (jacobianXY (avgFastField f K hK) (h yStar) yStar)
        (jacobianYX (avgSlowField g K hK) (h yStar) yStar)
        (jacobianYY (avgSlowField g K hK) (h yStar) yStar)))
    (hX : X ∈ Metric.closedBall (0 : Matrix ι_y ι_x ℝ)
      ((β / α) * sylvesterRadius (jacobianXX (avgFastField f K hK) (h yStar) yStar)
        (jacobianYX (avgSlowField g K hK) (h yStar) yStar))) (k : ℕ) :
    let f_bar := avgFastField f K hK; let g_bar := avgSlowField g K hK
    let J_xx := jacobianXX f_bar (h yStar) yStar; let J_xy := jacobianXY f_bar (h yStar) yStar
    let J_yx := jacobianYX g_bar (h yStar) yStar; let J_yy := jacobianYY g_bar (h yStar) yStar
    (α * ‖∑ j ∈ Finset.range (k + 1), ((1 - α • J_xx - β • (U * J_yx)) ^ (k - j)).toEuclideanLin
          (∫ ω, (f (x j ω) (y j ω) (ξ (j + 1) ω) - f_bar (x j ω) (y j ω)) ∂μ)‖ +
      β * ‖∑ j ∈ Finset.range (k + 1),
        (((1 - α • J_xx - β • (U * J_yx)) ^ (k - j)) * U).toEuclideanLin
          (∫ ω, (g (x j ω) (y j ω) (ξ (j + 1) ω) - g_bar (x j ω) (y j ω)) ∂μ)‖ ≤
      α * biasA1 f g K 𝒳 𝒴 L_K L_f J_xx J_xy J_yx J_yy +
      β * (biasA2 f g K 𝒳 𝒴 L_K L_f J_xx + biasB1 f g K 𝒳 𝒴 L_K L_f L_g J_xx J_xy J_yx J_yy) +
      α ^ 2 * biasA3 f g K 𝒳 𝒴 L_K L_f J_xx J_xy J_yx J_yy +
      β ^ 2 * biasB2 f g K 𝒳 𝒴 L_K L_f L_g J_xx J_xy J_yx J_yy +
      α * β * (biasA4 f g K 𝒳 𝒴 L_K L_f J_xx +
        biasB3 f g K 𝒳 𝒴 L_K L_f L_g J_xx J_xy J_yx J_yy) +
      (β ^ 2 / α) * biasB4 f g K 𝒳 𝒴 L_K L_f L_g J_xx J_xy J_yx J_yy) ∧
    (α * ‖∑ j ∈ Finset.range (k + 1),
        (((1 - β • (J_yy - J_yx * U)) ^ (k - j)) * X).toEuclideanLin
          (∫ ω, (f (x j ω) (y j ω) (ξ (j + 1) ω) - f_bar (x j ω) (y j ω)) ∂μ)‖ +
      β * ‖∑ j ∈ Finset.range (k + 1),
        (((1 - β • (J_yy - J_yx * U)) ^ (k - j)) * (X * U + 1)).toEuclideanLin
          (∫ ω, (g (x j ω) (y j ω) (ξ (j + 1) ω) - g_bar (x j ω) (y j ω)) ∂μ)‖ ≤
      α * (biasC2 f g K 𝒳 𝒴 L_K L_f J_xx J_xy J_yx J_yy +
        biasD4 f g K 𝒳 𝒴 L_K L_f L_g J_xx J_xy J_yx J_yy) +
      β * (biasC1 f g K 𝒳 𝒴 L_K L_f J_xx J_xy J_yx J_yy +
        biasD1 f g K 𝒳 𝒴 L_K L_f L_g J_xx J_xy J_yx J_yy) +
      α * β * (biasC4 f g K 𝒳 𝒴 L_K L_f J_xx J_xy J_yx J_yy +
        biasD3 f g K 𝒳 𝒴 L_K L_f L_g J_xx J_xy J_yx J_yy) +
      β ^ 2 * (biasC3 f g K 𝒳 𝒴 L_K L_f J_xx J_xy J_yx J_yy +
        biasD2 f g K 𝒳 𝒴 L_K L_f L_g J_xx J_xy J_yx J_yy)) := by
  set J_xx := jacobianXX (avgFastField f K hK) (h yStar) yStar
  set J_xy := jacobianXY (avgFastField f K hK) (h yStar) yStar
  set J_yx := jacobianYX (avgSlowField g K hK) (h yStar) yStar
  set J_yy := jacobianYY (avgSlowField g K hK) (h yStar) yStar
  set R_U := biasRadiusU J_xx J_xy J_yx J_yy; set U₀ := riccatiInit J_xx J_xy
  have hJxx : (-J_xx).IsHurwitzStable := hB1.2.2.2.2.2.2.1
  have hDelta : (-(J_yy - J_yx * J_xx⁻¹ * J_xy)).IsHurwitzStable := by
    simpa only [schurComplementDelta_def] using hB1.2.2.2.2.2.2.2
  have hU_dist : ‖U - U₀‖ ≤ R_U := by simpa [Metric.mem_closedBall, dist_eq_norm] using hU
  have hU_norm : ‖U‖ ≤ R_U + ‖U₀‖ := l2_opNorm_le_of_mem_riccatiBall hU
  have hRU_pos := biasRadiusU_pos J_xx J_xy J_yx J_yy hDelta
  have hω_1 : β / α ≤ 1 := by
    have hlt := hω_lt; rw [biasOmegaStar_def] at hlt; exact (lt_min_iff.mp hlt).1.le
  have hK_cont := continuous_kernel_of_lipschitz hA2.2.2.1
  have hf_cont : ∀ ξ', Continuous (fun p : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y ↦
      f p.1 p.2 ξ') :=
    fun ξ' ↦ continuous_of_lipschitz_prod (fun a b ↦ f a b ξ') fun a b c d ↦ hA3.2.2.1 a b c d ξ'
  have hg_cont : ∀ ξ', Continuous (fun p : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y ↦
      g p.1 p.2 ξ') :=
    fun ξ' ↦ continuous_of_lipschitz_prod (fun a b ↦ g a b ξ') fun a b c d ↦ hA4.2.2.1 a b c d ξ'
  have hMξ := boundXi_nonneg f g K 𝒳 𝒴 L_f; have hMf := boundF_nonneg f 𝒳 𝒴 hA3.1
  have hMg := boundG_nonneg g 𝒳 𝒴
  have hstep_nn : 0 ≤ α * boundF f 𝒳 𝒴 L_f + β * boundG g 𝒳 𝒴 := by positivity
  have hstep_ae := step_xy_ae_le hA1 hA3 hA4 hRec hα_pos.le hβ_pos.le
  have hf_lip : ∀ x₁ ∈ 𝒳, ∀ x₂ ∈ 𝒳, ∀ y₁ ∈ 𝒴, ∀ y₂ ∈ 𝒴, ∀ ξ',
      ‖poissonPotential K f x₁ y₁ ξ' - poissonPotential K f x₂ y₂ ξ'‖ ≤
        lipPoissonFast K 𝒳 𝒴 f L_K L_f * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) :=
    fun _ hx₁ _ hx₂ _ hy₁ _ hy₂ ξ' ↦ poissonPotential_fast_lipschitz hA1.1 hA1.2.1 hA2.2.1
      hA3.1 hA2.2.2.1 hA3.2.2.1 hx₁ hx₂ hy₁ hy₂ ξ'
  have hf_bdd : ∀ x' ∈ 𝒳, ∀ y' ∈ 𝒴, ∀ ξ',
      ‖poissonPotential K f x' y' ξ'‖ ≤ boundXi f g K 𝒳 𝒴 L_f :=
    fun _ hx' _ hy' ξ' ↦ norm_poissonPotential_fast_le_boundXi hA1.1 hA1.2.1 hA2.2.1
      hK_cont hA3.1 hA3.2.2.1 hx' hy' ξ'
  have hg_lip : ∀ x₁ ∈ 𝒳, ∀ x₂ ∈ 𝒳, ∀ y₁ ∈ 𝒴, ∀ y₂ ∈ 𝒴, ∀ ξ',
      ‖poissonPotential K g x₁ y₁ ξ' - poissonPotential K g x₂ y₂ ξ'‖ ≤
        lipPoissonSlow K 𝒳 𝒴 g L_K L_g * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) :=
    fun _ hx₁ _ hx₂ _ hy₁ _ hy₂ ξ' ↦ poissonPotential_slow_lipschitz hA1.1 hA1.2.1 hA2.2.1
      hA2.2.2.1 hA4.2.2.1 hx₁ hx₂ hy₁ hy₂ ξ'
  have hg_bdd : ∀ x' ∈ 𝒳, ∀ y' ∈ 𝒴, ∀ ξ',
      ‖poissonPotential K g x' y' ξ'‖ ≤ boundXi f g K 𝒳 𝒴 L_f :=
    fun _ hx' _ hy' ξ' ↦ norm_poissonPotential_slow_le_boundXi f L_f hA1.1 hA1.2.1 hA2.2.1
      hK_cont hg_cont hx' hy' ξ'
  constructor
  · set L := lyapunovSolution J_xx
    set eps4 := min (riccatiEps0 J_xx J_xy J_yx J_yy R_U) (riccatiEps1 J_xx J_xy J_yx J_yy R_U)
    have hL := posDef_lyapunovSolution hJxx
    have hLyap := transpose_mul_lyapunovSolution_add_mul hJxx
    have hL_pos := l2_opNorm_pos_of_posDef hL
    have hK_nn : 0 ≤ Real.sqrt (condNumber L) := by positivity
    have hα_at : α ≤ fastAlphaStar L J_xx J_yx R_U U₀ eps4 := by
      have hlt := hα_lt; rw [biasAlphaStar_def] at hlt
      exact (lt_min_iff.mp (lt_min_iff.mp hlt).2).1.le
    have hω_e0 : β / α ≤ riccatiEps0 J_xx J_xy J_yx J_yy R_U := by
      have hlt := hω_lt; rw [biasOmegaStar_def] at hlt
      exact (lt_min_iff.mp (lt_min_iff.mp hlt).2).1.le
    have hω_e1 : β / α ≤ riccatiEps1 J_xx J_xy J_yx J_yy R_U := by
      have hlt := hω_lt; rw [biasOmegaStar_def] at hlt
      exact (lt_min_iff.mp (lt_min_iff.mp (lt_min_iff.mp hlt).2).2).1.le
    have hω_e5 : β / α ≤ fastEps5 L J_xx J_yx R_U U₀ (biasMJ J_yx)
        (fastAlphaStar L J_xx J_yx R_U U₀ eps4) := by
      have hlt := hω_lt; rw [biasOmegaStar_def] at hlt
      exact (lt_min_iff.mp (lt_min_iff.mp (lt_min_iff.mp (lt_min_iff.mp
        (lt_min_iff.mp hlt).2).2).2).2).2.le
    set A_x := 1 - α • J_xx - β • (U * J_yx); set J_ab := J_xx + (β / α) • (U * J_yx)
    have hAx_eq : A_x = 1 - α • J_ab := by
      dsimp only [A_x, J_ab]
      rw [smul_add, smul_smul, mul_div_cancel₀ β hα_pos.ne', sub_add_eq_sub_sub]
    have hAx_unit := isUnit_one_sub_fast_perturbed hJxx J_xy J_yx J_yy hDelta hα_pos hα_lt hβ_pos
      hω_lt hU_dist
    have hAx_inv := l2_opNorm_inv_one_sub_fast_perturbed_le hJxx J_xy J_yx J_yy hDelta hα_pos
      hα_lt hβ_pos hω_lt hU_dist
    have hJab_le := l2_opNorm_fast_drift_le J_xx J_xy J_yx J_yy hα_pos hβ_pos.le hω_1 hU_dist
    have hAx_pow (m : ℕ) :
        ‖A_x ^ m‖ ≤ Real.sqrt (condNumber L) * Real.exp (-(8 * ‖L‖)⁻¹ * α * (m : ℝ)) := by
      have hcon := lyapunov_fast_contraction hL hLyap (l2_opNorm_le_biasMJ J_yx) hRU_pos hU_norm
        hα_pos hα_at hβ_pos.le ((div_le_iff₀ hα_pos).mp (le_min hω_e0 hω_e1))
        ((div_le_iff₀ hα_pos).mp hω_e5)
      have hpow := (lyapunovMatrixNorm_pow_le hL A_x m).trans
        (pow_le_pow_left₀ (lyapunovMatrixNorm_nonneg L A_x) hcon m)
      have hexp_pow : Real.exp (-(8 * ‖L‖)⁻¹ * α) ^ m =
          Real.exp (-(8 * ‖L‖)⁻¹ * α * (m : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
      exact (l2_opNorm_le_sqrt_condNumber_mul_lyapunovMatrixNorm hL (A_x ^ m)).trans
        ((mul_le_mul_of_nonneg_left hpow hK_nn).trans_eq (by rw [hexp_pow]))
    have hc_pos : 0 < (8 * ‖L‖)⁻¹ := by positivity
    have hfast1 := poisson_bias_weighted_matrix_sum_bound (hK := hK) (φ := f) (A := A_x)
      (J := J_ab) (W := (1 : Matrix ι_x ι_x ℝ)) (η := α) (r := (8 * ‖L‖)⁻¹)
      (κ := Real.sqrt (condNumber L)) (C_A := 4) (C_J := ‖J_xx‖ + (R_U + ‖U₀‖) * ‖J_yx‖)
      (M_W := 1) (L_vφ := lipPoissonFast K 𝒳 𝒴 f L_K L_f) (M_ξ := boundXi f g K 𝒳 𝒴 L_f)
      (α := α) (β := β) (M_f := boundF f 𝒳 𝒴 L_f) (M_g := boundG g 𝒳 𝒴) hx hy hξ hA1 hA2
      hf_cont hAx_eq hAx_unit hAx_inv hJab_le Matrix.l2_opNorm_one_le hα_pos hc_pos hK_nn hAx_pow
      (lipPoissonFast_nonneg K 𝒳 𝒴 f hA2.1 hA3.1) hMξ hstep_nn hf_lip hf_bdd hstep_ae k
    have hfast2 := poisson_bias_weighted_matrix_sum_bound (hK := hK) (φ := g) (A := A_x)
      (J := J_ab) (W := U) (η := α) (r := (8 * ‖L‖)⁻¹) (κ := Real.sqrt (condNumber L)) (C_A := 4)
      (C_J := ‖J_xx‖ + (R_U + ‖U₀‖) * ‖J_yx‖) (M_W := R_U + ‖U₀‖)
      (L_vφ := lipPoissonSlow K 𝒳 𝒴 g L_K L_g) (M_ξ := boundXi f g K 𝒳 𝒴 L_f) (α := α) (β := β)
      (M_f := boundF f 𝒳 𝒴 L_f) (M_g := boundG g 𝒳 𝒴) hx hy hξ hA1 hA2 hg_cont hAx_eq hAx_unit
      hAx_inv hJab_le hU_norm hα_pos hc_pos hK_nn hAx_pow
      (lipPoissonSlow_nonneg K 𝒳 𝒴 g hA2.1 hA4.1) hMξ hstep_nn hg_lip hg_bdd hstep_ae k
    simp only [Matrix.mul_one, ← avgFastField_def] at hfast1
    simp only [← avgSlowField_def] at hfast2
    refine (add_le_add (mul_le_mul_of_nonneg_left hfast1 hα_pos.le)
      (mul_le_mul_of_nonneg_left hfast2 hβ_pos.le)).trans_eq ?_
    rw [biasA1_def, biasA2_def, biasA3_def, biasA4_def, biasB1_def, biasB2_def, biasB3_def,
      biasB4_def, biasFastNoiseLip_def, biasSlowNoiseLip_def, biasFastDriftNorm_def]
    field_simp [hα_pos.ne', hL_pos.ne']; ring
  · set Delta := J_yy - J_yx * J_xx⁻¹ * J_xy; set G := lyapunovSolution Delta
    set R_X := sylvesterRadius J_xx J_yx
    have hG := posDef_lyapunovSolution hDelta
    have hLyap := transpose_mul_lyapunovSolution_add_mul hDelta
    have hG_pos := l2_opNorm_pos_of_posDef hG
    have hK_nn : 0 ≤ Real.sqrt (condNumber G) := by positivity
    have hcal : 4 * ‖G‖ * Real.sqrt (condNumber G) * biasMJ J_yx * R_U ≤ 1 :=
      (biasRadiusU_cal_eq_one J_xx J_xy J_yx J_yy hDelta).le
    have hβ_sb : β ≤ slowBetaStar G Delta (biasMJ J_yx) R_U := by
      have hlt := hβ_lt; rw [biasBetaStar_def] at hlt
      exact (lt_min_iff.mp (lt_min_iff.mp hlt).2).1.le
    have hX_norm : ‖X‖ ≤ (β / α) * R_X := by
      simpa [Metric.mem_closedBall, dist_eq_norm, sub_zero] using hX
    have hX_le_RX : ‖X‖ ≤ R_X :=
      hX_norm.trans (mul_le_of_le_one_left (sylvesterRadius_nonneg J_xx J_yx) hω_1)
    have hRX_nn : 0 ≤ R_X := sylvesterRadius_nonneg J_xx J_yx
    have hXU_norm : ‖X * U + 1‖ ≤ 1 + R_X * (R_U + ‖U₀‖) :=
      (norm_add_le _ _).trans ((add_le_add (Matrix.l2_opNorm_mul X U)
        Matrix.l2_opNorm_one_le).trans (by rw [add_comm]; gcongr))
    set A_y := 1 - β • (J_yy - J_yx * U); set J_yb := J_yy - J_yx * U
    have hAy_unit := isUnit_one_sub_slow_perturbed J_xx J_xy J_yx J_yy hDelta hβ_pos hβ_lt hU_dist
    have hAy_inv :=
      l2_opNorm_inv_one_sub_slow_perturbed_le J_xx J_xy J_yx J_yy hDelta hβ_pos hβ_lt hU_dist
    have hJyb_le := l2_opNorm_slow_drift_le J_xx J_xy J_yx J_yy hU_dist
    have hAy_pow (m : ℕ) :
        ‖A_y ^ m‖ ≤ Real.sqrt (condNumber G) * Real.exp (-(8 * ‖G‖)⁻¹ * β * (m : ℝ)) := by
      have hAy_rw : A_y = 1 - β • (Delta - J_yx * (U - U₀)) := by
        dsimp only [A_y]; rw [schur_sub_eq J_xx J_xy J_yx J_yy U]
      have hcon := lyapunov_slow_contraction hG hLyap (l2_opNorm_le_biasMJ J_yx) hRU_pos hcal
        hU_dist hβ_pos hβ_sb
      rw [← hAy_rw] at hcon
      have hpow := (lyapunovMatrixNorm_pow_le hG A_y m).trans
        (pow_le_pow_left₀ (lyapunovMatrixNorm_nonneg G A_y) hcon m)
      have hexp_pow : Real.exp (-(8 * ‖G‖)⁻¹ * β) ^ m =
          Real.exp (-(8 * ‖G‖)⁻¹ * β * (m : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
      exact (l2_opNorm_le_sqrt_condNumber_mul_lyapunovMatrixNorm hG (A_y ^ m)).trans
        ((mul_le_mul_of_nonneg_left hpow hK_nn).trans_eq (by rw [hexp_pow]))
    have hd_pos : 0 < (8 * ‖G‖)⁻¹ := by positivity
    have hslow1 := poisson_bias_weighted_matrix_sum_bound (hK := hK) (φ := f) (A := A_y)
      (J := J_yb) (W := X) (η := β) (r := (8 * ‖G‖)⁻¹) (κ := Real.sqrt (condNumber G)) (C_A := 4)
      (C_J := ‖Delta‖ + ‖J_yx‖ * R_U) (M_W := (β / α) * R_X)
      (L_vφ := lipPoissonFast K 𝒳 𝒴 f L_K L_f) (M_ξ := boundXi f g K 𝒳 𝒴 L_f) (α := α) (β := β)
      (M_f := boundF f 𝒳 𝒴 L_f) (M_g := boundG g 𝒳 𝒴) hx hy hξ hA1 hA2 hf_cont rfl hAy_unit
      hAy_inv hJyb_le hX_norm hβ_pos hd_pos hK_nn hAy_pow
      (lipPoissonFast_nonneg K 𝒳 𝒴 f hA2.1 hA3.1) hMξ hstep_nn hf_lip hf_bdd hstep_ae k
    have hslow2 := poisson_bias_weighted_matrix_sum_bound (hK := hK) (φ := g) (A := A_y)
      (J := J_yb) (W := X * U + 1) (η := β) (r := (8 * ‖G‖)⁻¹) (κ := Real.sqrt (condNumber G))
      (C_A := 4) (C_J := ‖Delta‖ + ‖J_yx‖ * R_U) (M_W := 1 + R_X * (R_U + ‖U₀‖))
      (L_vφ := lipPoissonSlow K 𝒳 𝒴 g L_K L_g) (M_ξ := boundXi f g K 𝒳 𝒴 L_f) (α := α) (β := β)
      (M_f := boundF f 𝒳 𝒴 L_f) (M_g := boundG g 𝒳 𝒴) hx hy hξ hA1 hA2 hg_cont rfl hAy_unit
      hAy_inv hJyb_le hXU_norm hβ_pos hd_pos hK_nn hAy_pow
      (lipPoissonSlow_nonneg K 𝒳 𝒴 g hA2.1 hA4.1) hMξ hstep_nn hg_lip hg_bdd hstep_ae k
    simp only [← avgFastField_def] at hslow1; simp only [← avgSlowField_def] at hslow2
    refine (add_le_add (mul_le_mul_of_nonneg_left hslow1 hα_pos.le)
      (mul_le_mul_of_nonneg_left hslow2 hβ_pos.le)).trans_eq ?_
    rw [biasC1_def, biasC2_def, biasC3_def, biasC4_def, biasD1_def, biasD2_def, biasD3_def,
      biasD4_def, biasFastNoiseLip_def, biasSlowNoiseLip_def, biasSlowDriftNorm_def,
      biasSlowWeightBound_def]
    field_simp [hα_pos.ne', hβ_pos.ne', hG_pos.ne']; ring

end LemmaBiasPoisson

end BiasPoisson

end Papers.arxiv_2609_20409
