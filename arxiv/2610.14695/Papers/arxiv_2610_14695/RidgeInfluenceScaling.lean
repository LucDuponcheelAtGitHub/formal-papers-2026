module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Bücker, "The price of a weak shadow
   variable: inference under nonignorable missingness as relevance vanishes", arXiv:2610.14695
   (v3), https://arxiv.org/abs/2610.14695. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_14695.RidgeResolvent
public import Papers.arxiv_2610_14695.RepresenterInfluence

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# Ridge Influence Decomposition and Fixed-Matrix SD Scaling (Proposition 5.2)

This module formalizes the exact leading-direction decomposition and fixed-matrix standard
deviation scaling for Proposition 5.2 (eq. (23), Appendix C.5) of Michael Bücker's "The price of
a weak shadow variable: inference under nonignorable missingness as relevance vanishes"
(`arXiv:2610.14695v3`):

- **Exact leading-direction decomposition (Appendix C.5)**: `ridgeLeadCoeff`,
  `ridgeLeadIF`, `ridgeRemIF`, and `ridgeRepresenterIF_eq_lead_add_rem`, isolating the exact
  `(s + λ cosθ)⁻¹` leading component independent of `λ` from the three-part residual.
- **Fixed-matrix `L²`, covariance, and SD scaling (`ridgeRepresenterIF_scaling_fixed`)**:
  covariance decomposition, non-orthogonality implication `0 < τ → u₁ᵀ r ≠ 0`, and two-sided
  relative SD bounds tracking `O(λ / s₂) + O(s / s₂) + O(s) + O(λ / s)`.

Uniform small-`s` scaling (`ridgeRepresenterIF_scaling_uniform`) and optimal ridge tuning
(`optimalRidgeApprox`) are built on top of this module in `RidgeVarianceScaling.lean`. See
`README.md` (`## Formalization Notes`) for the exact hypotheses and remainder terms in
Proposition 5.2. All theorems are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2610_14695

open Filter Matrix MeasureTheory ProbabilityTheory Real Set
open scoped Topology ProbabilityTheory ENNReal

/-! ### 1. Exact Ridge Influence Function Decomposition (Appendix C.5) -/

section InfluenceDecomposition

/-- Leading rank-one coefficient matrix `v₁ u₁ᵀ r` associated with singular index `k₁`. -/
noncomputable def ridgeLeadCoeff {d : ℕ} {κ : Type*} (D : Matrix.CompactSVD d d d)
    (k₁ : Fin d) (r : Matrix (Fin d) κ ℝ) : Matrix (Fin d) κ ℝ :=
  svdRankOne D k₁ * r

/-- Definitional expansion of `ridgeLeadCoeff`. -/
theorem ridgeLeadCoeff_def {d : ℕ} {κ : Type*} (D : Matrix.CompactSVD d d d)
    (k₁ : Fin d) (r : Matrix (Fin d) κ ℝ) :
    ridgeLeadCoeff D k₁ r = svdRankOne D k₁ * r := by rfl

/-- Entrywise evaluation `ridgeLeadCoeff D k₁ r i j = D.V i k₁ * (u₁ ⬝ᵥ r_j)`. -/
@[simp, grind =]
theorem ridgeLeadCoeff_apply {d : ℕ} {κ : Type*} (D : Matrix.CompactSVD d d d)
    (k₁ : Fin d) (r : Matrix (Fin d) κ ℝ) (i : Fin d) (j : κ) :
    ridgeLeadCoeff D k₁ r i j =
      D.V i k₁ * ((fun l ↦ D.U l k₁) ⬝ᵥ (fun l ↦ r l j)) := by
  simp only [ridgeLeadCoeff_def, Matrix.mul_apply, svdRankOne_apply, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ by ring

/-- Vanishing equivalence `ridgeLeadCoeff D k₁ r = 0 ↔ rᵀ *ᵥ u₁ = 0` for a compact SVD. -/
theorem ridgeLeadCoeff_eq_zero_iff {d : ℕ} {κ : Type*} {D : Matrix.CompactSVD d d d}
    {M : Matrix (Fin d) (Fin d) ℝ} (hD : D.IsCompactSVD M) (k₁ : Fin d)
    (r : Matrix (Fin d) κ ℝ) :
    ridgeLeadCoeff D k₁ r = 0 ↔ rᵀ *ᵥ (fun l ↦ D.U l k₁) = 0 := by
  have hV1 : (fun i ↦ D.V i k₁) ⬝ᵥ (fun i ↦ D.V i k₁) = 1 := by
    simpa using hD.dotProduct_col_V k₁ k₁
  have hV_ne : ∃ i₀ : Fin d, D.V i₀ k₁ ≠ 0 := by
    by_contra h0
    push Not at h0
    have hzero : (fun i ↦ D.V i k₁) ⬝ᵥ (fun i ↦ D.V i k₁) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [h0 i]
    linarith
  constructor
  · intro h
    ext j
    obtain ⟨i₀, hi₀⟩ := hV_ne
    have hij := congrFun (congrFun h i₀) j
    rw [ridgeLeadCoeff_apply, Matrix.zero_apply] at hij
    simpa [Matrix.mulVec, dotProduct, mul_comm] using (mul_eq_zero.mp hij).resolve_left hi₀
  · intro h
    ext i j
    have hj := congrFun h j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply] at hj
    rw [ridgeLeadCoeff_apply, Matrix.zero_apply]
    have hdot : (fun l ↦ D.U l k₁) ⬝ᵥ (fun l ↦ r l j) = 0 := by
      simpa [dotProduct, mul_comm] using hj
    rw [hdot, mul_zero]

/-- Spectral norm bound `‖ridgeLeadCoeff D k₁ r‖ ≤ ‖r‖` for a compact SVD. -/
theorem spectralNorm_ridgeLeadCoeff_le {d : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {D : Matrix.CompactSVD d d d} {M : Matrix (Fin d) (Fin d) ℝ} (hD : D.IsCompactSVD M)
    (k₁ : Fin d) (r : Matrix (Fin d) κ ℝ) :
    Matrix.spectralNorm (ridgeLeadCoeff D k₁ r) ≤ Matrix.spectralNorm r := by
  rw [ridgeLeadCoeff_def]
  exact (Matrix.spectralNorm_mul_le _ _).trans
    (mul_le_of_le_one_left (Matrix.spectralNorm_nonneg r) (spectralNorm_svdRankOne_le_one hD k₁))

/-- Leading `λ`-independent influence function component along singular direction `k₁`. -/
noncomputable def ridgeLeadIF {Ω κ B : Type*} {d : ℕ} [MeasurableSpace Ω]
    (P : Measure Ω) (R : Ω → ℝ) (a b : Ω → Fin d → ℝ) (D : Matrix.CompactSVD d d d)
    (k₁ : Fin d) (ψ : Ω → B → κ → ℝ) (β₀ : B) (ω : Ω) (j : κ) : ℝ :=
  ((1 - R ω) - R ω * (a ω ⬝ᵥ representerWeight P R a b)) *
    ((ridgeLeadCoeff D k₁ (rhsMatrix P R a ψ β₀))ᵀ *ᵥ b ω) j

/-- Definitional expansion of `ridgeLeadIF`. -/
theorem ridgeLeadIF_def {Ω κ B : Type*} {d : ℕ} [MeasurableSpace Ω]
    (P : Measure Ω) (R : Ω → ℝ) (a b : Ω → Fin d → ℝ) (D : Matrix.CompactSVD d d d)
    (k₁ : Fin d) (ψ : Ω → B → κ → ℝ) (β₀ : B) :
    ridgeLeadIF P R a b D k₁ ψ β₀ = fun ω j ↦
      ((1 - R ω) - R ω * (a ω ⬝ᵥ representerWeight P R a b)) *
        ((ridgeLeadCoeff D k₁ (rhsMatrix P R a ψ β₀))ᵀ *ᵥ b ω) j := by rfl

/-- Pointwise evaluation of `ridgeLeadIF`. -/
@[simp, grind =]
theorem ridgeLeadIF_apply {Ω κ B : Type*} {d : ℕ} [MeasurableSpace Ω]
    (P : Measure Ω) (R : Ω → ℝ) (a b : Ω → Fin d → ℝ) (D : Matrix.CompactSVD d d d)
    (k₁ : Fin d) (ψ : Ω → B → κ → ℝ) (β₀ : B) (ω : Ω) (j : κ) :
    ridgeLeadIF P R a b D k₁ ψ β₀ ω j =
      ((1 - R ω) - R ω * (a ω ⬝ᵥ representerWeight P R a b)) *
        ((ridgeLeadCoeff D k₁ (rhsMatrix P R a ψ β₀))ᵀ *ᵥ b ω) j := by rfl

/-- Three-part residual in `IF_λ = (s + λ cosθ)⁻¹ • IF_lead + IF_rem`:
(1) resolvent error `E_λ * r`, (2) weight drift `q_λ - q₀`, and (3) `ψ₀` residual. -/
noncomputable def ridgeRemIF {Ω κ B : Type*} {d : ℕ} [MeasurableSpace Ω]
    (P : Measure Ω) (R : Ω → ℝ) (a b : Ω → Fin d → ℝ) (D : Matrix.CompactSVD d d d)
    (k₁ : Fin d) (ψ : Ω → B → κ → ℝ) (lam : ℝ) (β₀ : B) (ω : Ω) (j : κ) : ℝ :=
  let M := designMatrix P R a b
  let r := rhsMatrix P R a ψ β₀
  let q₀ := representerWeight P R a b
  let qlam := ridgeRepresenterWeight P R a b lam
  let c := (D.s k₁ + lam * svdCosTheta D k₁)⁻¹
  let E := (M + lam • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ - c • svdRankOne D k₁
  ((1 - R ω) - R ω * (a ω ⬝ᵥ qlam)) * ((E * r)ᵀ *ᵥ b ω) j -
    R ω * (a ω ⬝ᵥ (qlam - q₀)) * (c * ((ridgeLeadCoeff D k₁ r)ᵀ *ᵥ b ω) j) +
    R ω * ψ ω β₀ j * (1 + a ω ⬝ᵥ qlam)

/-- Definitional expansion of `ridgeRemIF`. -/
theorem ridgeRemIF_def {Ω κ B : Type*} {d : ℕ} [MeasurableSpace Ω]
    (P : Measure Ω) (R : Ω → ℝ) (a b : Ω → Fin d → ℝ) (D : Matrix.CompactSVD d d d)
    (k₁ : Fin d) (ψ : Ω → B → κ → ℝ) (lam : ℝ) (β₀ : B) :
    ridgeRemIF P R a b D k₁ ψ lam β₀ = fun ω j ↦
      let M := designMatrix P R a b
      let r := rhsMatrix P R a ψ β₀
      let q₀ := representerWeight P R a b
      let qlam := ridgeRepresenterWeight P R a b lam
      let c := (D.s k₁ + lam * svdCosTheta D k₁)⁻¹
      let E := (M + lam • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ - c • svdRankOne D k₁
      ((1 - R ω) - R ω * (a ω ⬝ᵥ qlam)) * ((E * r)ᵀ *ᵥ b ω) j -
        R ω * (a ω ⬝ᵥ (qlam - q₀)) * (c * ((ridgeLeadCoeff D k₁ r)ᵀ *ᵥ b ω) j) +
        R ω * ψ ω β₀ j * (1 + a ω ⬝ᵥ qlam) := by rfl

/-- Pointwise evaluation of `ridgeRemIF`. -/
@[simp, grind =]
theorem ridgeRemIF_apply {Ω κ B : Type*} {d : ℕ} [MeasurableSpace Ω]
    (P : Measure Ω) (R : Ω → ℝ) (a b : Ω → Fin d → ℝ) (D : Matrix.CompactSVD d d d)
    (k₁ : Fin d) (ψ : Ω → B → κ → ℝ) (lam : ℝ) (β₀ : B) (ω : Ω) (j : κ) :
    ridgeRemIF P R a b D k₁ ψ lam β₀ ω j =
      let M := designMatrix P R a b
      let r := rhsMatrix P R a ψ β₀
      let q₀ := representerWeight P R a b
      let qlam := ridgeRepresenterWeight P R a b lam
      let c := (D.s k₁ + lam * svdCosTheta D k₁)⁻¹
      let E := (M + lam • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ - c • svdRankOne D k₁
      ((1 - R ω) - R ω * (a ω ⬝ᵥ qlam)) * ((E * r)ᵀ *ᵥ b ω) j -
        R ω * (a ω ⬝ᵥ (qlam - q₀)) * (c * ((ridgeLeadCoeff D k₁ r)ᵀ *ᵥ b ω) j) +
        R ω * ψ ω β₀ j * (1 + a ω ⬝ᵥ qlam) := by rfl

/-- **Exact algebraic decomposition** (Appendix C.5): unconditionally for every `lam`,
`ridgeRepresenterIF ... lam β₀ ω j = (s + lam * cosθ)⁻¹ * ridgeLeadIF ... ω j + ridgeRemIF ...`. -/
theorem ridgeRepresenterIF_eq_lead_add_rem {Ω κ B : Type*} {d : ℕ} [MeasurableSpace Ω]
    (P : Measure Ω) (R : Ω → ℝ) (a b : Ω → Fin d → ℝ) (D : Matrix.CompactSVD d d d)
    (k₁ : Fin d) (ψ : Ω → B → κ → ℝ) (lam : ℝ) (β₀ : B) (ω : Ω) (j : κ) :
    ridgeRepresenterIF P R a b ψ lam β₀ ω j =
      (D.s k₁ + lam * svdCosTheta D k₁)⁻¹ * ridgeLeadIF P R a b D k₁ ψ β₀ ω j +
        ridgeRemIF P R a b D k₁ ψ lam β₀ ω j := by
  set M := designMatrix P R a b
  set r := rhsMatrix P R a ψ β₀
  set q₀ := representerWeight P R a b
  set qlam := ridgeRepresenterWeight P R a b lam
  set c := (D.s k₁ + lam * svdCosTheta D k₁)⁻¹
  set E := (M + lam • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ - c • svdRankOne D k₁
  have hΘ : ridgeRepresenterCoeff P R a b ψ lam β₀ = c • ridgeLeadCoeff D k₁ r + E * r := by
    rw [ridgeRepresenterCoeff_def, ridgeLeadCoeff_def, ← Matrix.smul_mul, ← Matrix.add_mul]
    congr 1; exact (add_sub_cancel _ _).symm
  have hδ : ((ridgeRepresenterCoeff P R a b ψ lam β₀)ᵀ *ᵥ b ω) j =
      c * ((ridgeLeadCoeff D k₁ r)ᵀ *ᵥ b ω) j + ((E * r)ᵀ *ᵥ b ω) j := by
    rw [hΘ, Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_mulVec, Matrix.smul_mulVec]
    simp
  have hqdiff : a ω ⬝ᵥ qlam - a ω ⬝ᵥ q₀ = a ω ⬝ᵥ (qlam - q₀) := by simp [dotProduct_sub]
  simp only [ridgeRepresenterIF_apply, representerIFVec_apply, hδ, ridgeLeadIF_apply,
    ridgeRemIF_apply]
  change _ = _ + (((1 - R ω) - R ω * (a ω ⬝ᵥ qlam)) * ((E * r)ᵀ *ᵥ b ω) j -
    R ω * (a ω ⬝ᵥ (qlam - q₀)) * (c * ((ridgeLeadCoeff D k₁ r)ᵀ *ᵥ b ω) j) +
    R ω * ψ ω β₀ j * (1 + a ω ⬝ᵥ qlam))
  rw [← hqdiff]; ring

/-- Residual identity `IF_λ - (s + λ cosθ)⁻¹ • IF_lead = IF_rem` in `EuclideanSpace`. -/
theorem ridgeRepresenterIF_sub_lead_eq_rem {Ω κ B : Type*} {d : ℕ} [MeasurableSpace Ω]
    (P : Measure Ω) (R : Ω → ℝ) (a b : Ω → Fin d → ℝ) (D : Matrix.CompactSVD d d d)
    (k₁ : Fin d) (ψ : Ω → B → κ → ℝ) (lam : ℝ) (β₀ : B) :
    (fun ω ↦ WithLp.toLp 2 (ridgeRepresenterIF P R a b ψ lam β₀ ω -
        (D.s k₁ + lam * svdCosTheta D k₁)⁻¹ • ridgeLeadIF P R a b D k₁ ψ β₀ ω)) =
      fun ω ↦ WithLp.toLp 2 (ridgeRemIF P R a b D k₁ ψ lam β₀ ω) :=
  funext fun ω ↦ WithLp.ofLp_injective 2 (funext fun j ↦ by
    change ridgeRepresenterIF P R a b ψ lam β₀ ω j -
        (D.s k₁ + lam * svdCosTheta D k₁)⁻¹ * ridgeLeadIF P R a b D k₁ ψ β₀ ω j =
      ridgeRemIF P R a b D k₁ ψ lam β₀ ω j
    rw [ridgeRepresenterIF_eq_lead_add_rem]; ring)

/-- Transfer `MemLp` from coordinate vectors `Ω → ι → ℝ` to `EuclideanSpace ℝ ι`. -/
theorem memLp_toLp_of_pi {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
    {p : ℝ≥0∞} {f : Ω → ι → ℝ} (hf : MemLp f p P) :
    MemLp (fun ω ↦ WithLp.toLp 2 (f ω)) p P :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).symm.toContinuousLinearMap.comp_memLp' hf

/-- Real-valued triangle inequality for `eLpNorm` of `MemLp` functions. -/
theorem eLpNorm_add_toReal_le {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {P : Measure Ω} {p : ℝ≥0∞} (hp : 1 ≤ p) {f g : Ω → E}
    (hf : MemLp f p P) (hg : MemLp g p P) :
    (eLpNorm (fun ω ↦ f ω + g ω) p P).toReal ≤
      (eLpNorm f p P).toReal + (eLpNorm g p P).toReal := by
  have h := eLpNorm_add_le (f := f) (g := g) (μ := P) hp
  have hr := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_lt_top.ne, hg.eLpNorm_lt_top.ne⟩) h
  rwa [ENNReal.toReal_add hf.eLpNorm_lt_top.ne hg.eLpNorm_lt_top.ne] at hr

private lemma eLpNorm_sub_toReal_le {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {P : Measure Ω} {p : ℝ≥0∞} (hp : 1 ≤ p) {f g : Ω → E}
    (hf : MemLp f p P) (hg : MemLp g p P) :
    (eLpNorm (fun ω ↦ f ω - g ω) p P).toReal ≤
      (eLpNorm f p P).toReal + (eLpNorm g p P).toReal := by
  simpa [sub_eq_add_neg, eLpNorm_neg] using eLpNorm_add_toReal_le hp hf hg.neg

/-- `L^p` norm bound for matrix-vector multiplication in terms of `Matrix.spectralNorm`. -/
theorem eLpNorm_toLp_mulVec_le {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
    [DecidableEq ι] {P : Measure Ω} {p : ℝ≥0∞} (A : Matrix κ ι ℝ) {f : Ω → ι → ℝ}
    (hf : MemLp (fun ω ↦ WithLp.toLp 2 (f ω)) p P) :
    MemLp (fun ω ↦ WithLp.toLp 2 (A *ᵥ f ω)) p P ∧
      (eLpNorm (fun ω ↦ WithLp.toLp 2 (A *ᵥ f ω)) p P).toReal ≤
        Matrix.spectralNorm A * (eLpNorm (fun ω ↦ WithLp.toLp 2 (f ω)) p P).toReal := by
  have heq : (fun ω ↦ WithLp.toLp 2 (A *ᵥ f ω)) =
      fun ω ↦ A.toEuclideanLin.toContinuousLinearMap (WithLp.toLp 2 (f ω)) := rfl
  have hm : MemLp (fun ω ↦ WithLp.toLp 2 (A *ᵥ f ω)) p P := by
    rw [heq]; exact A.toEuclideanLin.toContinuousLinearMap.comp_memLp' hf
  have hle : eLpNorm (fun ω ↦ WithLp.toLp 2 (A *ᵥ f ω)) p P ≤
      eLpNorm (Matrix.spectralNorm A • fun ω ↦ WithLp.toLp 2 (f ω)) p P := by
    refine eLpNorm_mono_ae hm.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    have h1 := Matrix.norm_toEuclideanLin_le_spectralNorm A (WithLp.toLp 2 (f ω))
    simpa [norm_smul, Real.norm_of_nonneg (Matrix.spectralNorm_nonneg A)] using h1
  rw [eLpNorm_const_smul] at hle
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) hf.eLpNorm_lt_top.ne) hle
  rw [ENNReal.toReal_mul, toReal_eNorm,
    Real.norm_of_nonneg (Matrix.spectralNorm_nonneg A)] at hreal
  exact ⟨hm, hreal⟩

private lemma memLp_two_scalar_smul_vec {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ]
    {P : Measure Ω} {f : Ω → ℝ} {g : Ω → EuclideanSpace ℝ κ}
    (hf : MemLp f 4 P) (hg : MemLp g 4 P) :
    MemLp (fun ω ↦ f ω • g ω) 2 P ∧
      (eLpNorm (fun ω ↦ f ω • g ω) 2 P).toReal ≤
        (eLpNorm f 4 P).toReal * (eLpNorm g 4 P).toReal := by
  have : ENNReal.HolderTriple 4 4 2 := ⟨by
    rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp),
      ENNReal.toReal_add (by simp) (by simp)]
    norm_num⟩
  have hle := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (p := 4) (q := 4) (r := 2)
    (fun (c : ℝ) (v : EuclideanSpace ℝ κ) ↦ c • v) (1 : NNReal)
    (continuous_fst.smul continuous_snd) hf.aestronglyMeasurable hg.aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ by simp [norm_smul])
  rw [ENNReal.coe_one, one_mul] at hle
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top hf.eLpNorm_lt_top.ne hg.eLpNorm_lt_top.ne) hle
  rw [ENNReal.toReal_mul] at hreal
  exact ⟨hf.smul hg, hreal⟩

private lemma eLpNorm_four_dot_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
    {a : Ω → ι → ℝ} (ha : MemLp (fun ω ↦ WithLp.toLp 2 (a ω)) 4 P) (q : ι → ℝ) :
    MemLp (fun ω ↦ a ω ⬝ᵥ q) 4 P ∧
      (eLpNorm (fun ω ↦ a ω ⬝ᵥ q) 4 P).toReal ≤
        ‖WithLp.toLp 2 q‖ * (eLpNorm (fun ω ↦ WithLp.toLp 2 (a ω)) 4 P).toReal := by
  let L : EuclideanSpace ℝ ι →L[ℝ] ℝ :=
    { toFun := fun v ↦ inner ℝ v (WithLp.toLp 2 q)
      map_add' := fun u v ↦ inner_add_left u v _
      map_smul' := fun c u ↦ inner_smul_left u _ c
      cont := continuous_id.inner continuous_const }
  have heq : (fun ω ↦ a ω ⬝ᵥ q) = fun ω ↦ L (WithLp.toLp 2 (a ω)) := by
    ext ω; simp [L, PiLp.inner_apply, dotProduct, mul_comm]
  have hmem : MemLp (fun ω ↦ a ω ⬝ᵥ q) 4 P := by rw [heq]; exact L.comp_memLp' ha
  have hle : eLpNorm (fun ω ↦ a ω ⬝ᵥ q) 4 P ≤
      eLpNorm (‖WithLp.toLp 2 q‖ • fun ω ↦ WithLp.toLp 2 (a ω)) 4 P := by
    refine eLpNorm_mono_ae hmem.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    have hcs := abs_real_inner_le_norm (WithLp.toLp 2 (a ω)) (WithLp.toLp 2 q)
    have hdot : a ω ⬝ᵥ q = inner ℝ (WithLp.toLp 2 (a ω)) (WithLp.toLp 2 q) := by
      simp [PiLp.inner_apply, dotProduct, mul_comm]
    rw [hdot, Real.norm_eq_abs, Pi.smul_apply, norm_smul,
      Real.norm_of_nonneg (norm_nonneg _), mul_comm]
    exact hcs
  rw [eLpNorm_const_smul] at hle
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) ha.eLpNorm_lt_top.ne) hle
  rw [ENNReal.toReal_mul, toReal_eNorm, Real.norm_of_nonneg (norm_nonneg _)] at hreal
  exact ⟨hmem, hreal⟩

private lemma eLpNorm_four_bin_mul_dot_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {R : Ω → ℝ} {a : Ω → ι → ℝ} (hR_aem : AEMeasurable R P)
    (hR_bin : ∀ᵐ ω ∂P, R ω = 0 ∨ R ω = 1)
    (ha : MemLp (fun ω ↦ WithLp.toLp 2 (a ω)) 4 P) (q : ι → ℝ) :
    MemLp (fun ω ↦ R ω * (a ω ⬝ᵥ q)) 4 P ∧
      (eLpNorm (fun ω ↦ R ω * (a ω ⬝ᵥ q)) 4 P).toReal ≤
        ‖WithLp.toLp 2 q‖ * (eLpNorm (fun ω ↦ WithLp.toLp 2 (a ω)) 4 P).toReal := by
  obtain ⟨hd_mem, hd_le⟩ := eLpNorm_four_dot_le ha q
  have hsm : AEStronglyMeasurable (fun ω ↦ R ω * (a ω ⬝ᵥ q)) P :=
    hR_aem.aestronglyMeasurable.mul hd_mem.aestronglyMeasurable
  have hpt : ∀ᵐ ω ∂P, ‖R ω * (a ω ⬝ᵥ q)‖ ≤ ‖a ω ⬝ᵥ q‖ :=
    hR_bin.mono fun ω hω ↦ by rcases hω with h | h <;> simp [h]
  exact ⟨hd_mem.mono hsm hpt,
    (ENNReal.toReal_mono hd_mem.eLpNorm_lt_top.ne (eLpNorm_mono_ae hsm hpt)).trans hd_le⟩

private lemma eLpNorm_four_bin_le_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (B : Ω → ℝ) (hB_aem : AEMeasurable B P)
    (hB_bin : ∀ᵐ ω ∂P, B ω = 0 ∨ B ω = 1) :
    MemLp B 4 P ∧ (eLpNorm B 4 P).toReal ≤ 1 := by
  have h1_mem : MemLp (fun _ : Ω ↦ (1 : ℝ)) 4 P := memLp_const (1 : ℝ)
  have hpt : ∀ᵐ ω ∂P, ‖B ω‖ ≤ ‖(1 : ℝ)‖ :=
    hB_bin.mono fun ω hω ↦ by rcases hω with h | h <;> simp [h]
  have h1_norm : (eLpNorm (fun _ : Ω ↦ (1 : ℝ)) 4 P).toReal = 1 := by
    rw [eLpNorm_const (1 : ℝ) (by simp) (IsProbabilityMeasure.ne_zero P)]; simp
  exact ⟨h1_mem.mono hB_aem.aestronglyMeasurable hpt,
    (ENNReal.toReal_mono h1_mem.eLpNorm_lt_top.ne
      (eLpNorm_mono_ae hB_aem.aestronglyMeasurable hpt)).trans_eq h1_norm⟩

private lemma eLpNorm_four_bin_sub_dot_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {R : Ω → ℝ} {a : Ω → ι → ℝ}
    (hR_aem : AEMeasurable R P) (hR_bin : ∀ᵐ ω ∂P, R ω = 0 ∨ R ω = 1)
    (ha : MemLp (fun ω ↦ WithLp.toLp 2 (a ω)) 4 P) (q : ι → ℝ) :
    MemLp (fun ω ↦ (1 - R ω) - R ω * (a ω ⬝ᵥ q)) 4 P ∧
      (eLpNorm (fun ω ↦ (1 - R ω) - R ω * (a ω ⬝ᵥ q)) 4 P).toReal ≤
        1 + ‖WithLp.toLp 2 q‖ * (eLpNorm (fun ω ↦ WithLp.toLp 2 (a ω)) 4 P).toReal := by
  obtain ⟨hRq_mem, hRq_le⟩ := eLpNorm_four_bin_mul_dot_le hR_aem hR_bin ha q
  obtain ⟨h1R_mem, h1R_real⟩ := eLpNorm_four_bin_le_one (fun ω ↦ 1 - R ω)
    (aemeasurable_const.sub hR_aem) (hR_bin.mono fun ω hω ↦ by rcases hω with h | h <;> simp [h])
  exact ⟨h1R_mem.sub hRq_mem,
    (eLpNorm_sub_toReal_le (by norm_num) h1R_mem hRq_mem).trans (add_le_add h1R_real hRq_le)⟩

private lemma eLpNorm_four_bin_one_add_dot_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {R : Ω → ℝ} {a : Ω → ι → ℝ}
    (hR_aem : AEMeasurable R P) (hR_bin : ∀ᵐ ω ∂P, R ω = 0 ∨ R ω = 1)
    (ha : MemLp (fun ω ↦ WithLp.toLp 2 (a ω)) 4 P) (q : ι → ℝ) :
    MemLp (fun ω ↦ R ω * (1 + a ω ⬝ᵥ q)) 4 P ∧
      (eLpNorm (fun ω ↦ R ω * (1 + a ω ⬝ᵥ q)) 4 P).toReal ≤
        1 + ‖WithLp.toLp 2 q‖ * (eLpNorm (fun ω ↦ WithLp.toLp 2 (a ω)) 4 P).toReal := by
  obtain ⟨hRq_mem, hRq_le⟩ := eLpNorm_four_bin_mul_dot_le hR_aem hR_bin ha q
  obtain ⟨hR_mem, hR_real⟩ := eLpNorm_four_bin_le_one R hR_aem hR_bin
  have heq : (fun ω ↦ R ω * (1 + a ω ⬝ᵥ q)) = fun ω ↦ R ω + R ω * (a ω ⬝ᵥ q) := by
    ext ω; ring
  rw [heq]
  exact ⟨hR_mem.add hRq_mem,
    (eLpNorm_add_toReal_le (by norm_num) hR_mem hRq_mem).trans (add_le_add hR_real hRq_le)⟩

/-- Finite second moments (`MemLp ... 2 P`) for `WithLp.toLp 2 ∘ ridgeLeadIF`. -/
theorem memLp_two_ridgeLeadIF {Ω κ B : Type*} {d : ℕ} [MeasurableSpace Ω] [Fintype κ]
    {P : Measure Ω} [IsProbabilityMeasure P] {R : Ω → ℝ} {a b : Ω → Fin d → ℝ}
    (D : Matrix.CompactSVD d d d) (k₁ : Fin d) (ψ : Ω → B → κ → ℝ) (β₀ : B)
    (hR_aem : AEMeasurable R P) (hR_bin : ∀ᵐ ω ∂P, R ω = 0 ∨ R ω = 1)
    (ha : MemLp a 4 P) (hb : MemLp b 4 P) :
    MemLp (fun ω ↦ WithLp.toLp 2 (ridgeLeadIF P R a b D k₁ ψ β₀ ω)) 2 P := by
  classical
  have hcoeff := (eLpNorm_four_bin_sub_dot_le hR_aem hR_bin (memLp_toLp_of_pi ha)
    (representerWeight P R a b)).1
  have hvec := (eLpNorm_toLp_mulVec_le (ridgeLeadCoeff D k₁ (rhsMatrix P R a ψ β₀))ᵀ
    (memLp_toLp_of_pi hb)).1
  exact ((memLp_two_scalar_smul_vec hcoeff hvec).1).ae_eq (Eventually.of_forall fun ω ↦ by
    ext j; simp [ridgeLeadIF_apply])

/-- Finite second moments (`MemLp ... 2 P`) for `WithLp.toLp 2 ∘ ridgeRemIF`. -/
theorem memLp_two_ridgeRemIF {Ω κ B : Type*} {d : ℕ} [MeasurableSpace Ω] [Fintype κ]
    {P : Measure Ω} [IsProbabilityMeasure P] {R : Ω → ℝ} {a b : Ω → Fin d → ℝ}
    (D : Matrix.CompactSVD d d d) (k₁ : Fin d) (ψ : Ω → B → κ → ℝ) (lam : ℝ) (β₀ : B)
    (hR_aem : AEMeasurable R P) (hR_bin : ∀ᵐ ω ∂P, R ω = 0 ∨ R ω = 1)
    (ha : MemLp a 4 P) (hb : MemLp b 4 P) (hψ : MemLp (fun ω ↦ ψ ω β₀) 4 P) :
    MemLp (fun ω ↦ WithLp.toLp 2 (ridgeRemIF P R a b D k₁ ψ lam β₀ ω)) 2 P := by
  classical
  have haL := memLp_toLp_of_pi ha
  have hbL := memLp_toLp_of_pi hb
  set M := designMatrix P R a b
  set r := rhsMatrix P R a ψ β₀
  set q₀ := representerWeight P R a b
  set qlam := ridgeRepresenterWeight P R a b lam
  set c := (D.s k₁ + lam * svdCosTheta D k₁)⁻¹
  set E := (M + lam • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ - c • svdRankOne D k₁
  have h1 := (memLp_two_scalar_smul_vec (eLpNorm_four_bin_sub_dot_le hR_aem hR_bin haL qlam).1
    (eLpNorm_toLp_mulVec_le (E * r)ᵀ hbL).1).1
  have h2 := (memLp_two_scalar_smul_vec
    (eLpNorm_four_bin_mul_dot_le hR_aem hR_bin haL (qlam - q₀)).1
    ((eLpNorm_toLp_mulVec_le (ridgeLeadCoeff D k₁ r)ᵀ hbL).1.const_smul c)).1
  have h3 := (memLp_two_scalar_smul_vec (eLpNorm_four_bin_one_add_dot_le hR_aem hR_bin haL qlam).1
    (memLp_toLp_of_pi hψ)).1
  exact ((h1.sub h2).add h3).ae_eq (Eventually.of_forall fun ω ↦ by
    ext j; simp only [ridgeRemIF_apply]
    change (((1 - R ω - R ω * (a ω ⬝ᵥ qlam)) • WithLp.toLp 2 ((E * r)ᵀ *ᵥ b ω) -
      (R ω * (a ω ⬝ᵥ (qlam - q₀))) • (c • WithLp.toLp 2 ((ridgeLeadCoeff D k₁ r)ᵀ *ᵥ b ω))) +
      (R ω * (1 + a ω ⬝ᵥ qlam)) • WithLp.toLp 2 (ψ ω β₀)).ofLp j = _
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring)

end InfluenceDecomposition

/-! ### 2. Covariance Decomposition and Fixed-Matrix SD Scaling (Proposition 5.2) -/

section FixedMatrixScaling

private lemma eLpNorm_two_sub_dot_mulVec_le {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι]
    [Fintype κ] [DecidableEq κ] {P : Measure Ω} [IsProbabilityMeasure P]
    {R : Ω → ℝ} {a b : Ω → ι → ℝ} (hR_aem : AEMeasurable R P)
    (hR_bin : ∀ᵐ ω ∂P, R ω = 0 ∨ R ω = 1)
    (ha : MemLp (fun ω ↦ WithLp.toLp 2 (a ω)) 4 P)
    (hb : MemLp (fun ω ↦ WithLp.toLp 2 (b ω)) 4 P) {q : ι → ℝ} {A : Matrix ι κ ℝ}
    {CaB CbB Cq AB : ℝ}
    (hCaB : (eLpNorm (fun ω ↦ WithLp.toLp 2 (a ω)) 4 P).toReal ≤ CaB)
    (hCbB : (eLpNorm (fun ω ↦ WithLp.toLp 2 (b ω)) 4 P).toReal ≤ CbB)
    (hq : ‖WithLp.toLp 2 q‖ ≤ Cq) (hA : Matrix.spectralNorm A ≤ AB) :
    MemLp (fun ω ↦ ((1 - R ω) - R ω * (a ω ⬝ᵥ q)) • WithLp.toLp 2 (Aᵀ *ᵥ b ω)) 2 P ∧
      (eLpNorm (fun ω ↦ ((1 - R ω) - R ω * (a ω ⬝ᵥ q)) •
          WithLp.toLp 2 (Aᵀ *ᵥ b ω)) 2 P).toReal ≤ (1 + Cq * CaB) * (AB * CbB) := by
  classical
  obtain ⟨hc, hc_le⟩ := eLpNorm_four_bin_sub_dot_le hR_aem hR_bin ha q
  obtain ⟨hv, hv_le⟩ := eLpNorm_toLp_mulVec_le Aᵀ hb
  rw [Matrix.spectralNorm_transpose] at hv_le
  obtain ⟨hm, hle⟩ := memLp_two_scalar_smul_vec hc hv
  have hCq : 0 ≤ Cq := (norm_nonneg _).trans hq
  have hAB : 0 ≤ AB := (Matrix.spectralNorm_nonneg A).trans hA
  exact ⟨hm, hle.trans (mul_le_mul
    (hc_le.trans (add_le_add le_rfl (mul_le_mul hq hCaB ENNReal.toReal_nonneg hCq)))
    (hv_le.trans (mul_le_mul hA hCbB ENNReal.toReal_nonneg hAB)) ENNReal.toReal_nonneg
    (add_nonneg zero_le_one (mul_nonneg hCq (ENNReal.toReal_nonneg.trans hCaB))))⟩

private lemma eLpNorm_two_mul_dot_mulVec_le {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι]
    [Fintype κ] [DecidableEq κ] {P : Measure Ω} {R : Ω → ℝ} {a b : Ω → ι → ℝ}
    (hR_aem : AEMeasurable R P) (hR_bin : ∀ᵐ ω ∂P, R ω = 0 ∨ R ω = 1)
    (ha : MemLp (fun ω ↦ WithLp.toLp 2 (a ω)) 4 P)
    (hb : MemLp (fun ω ↦ WithLp.toLp 2 (b ω)) 4 P) {dq : ι → ℝ} {A : Matrix ι κ ℝ}
    {CaB CbB dqB AB : ℝ}
    (hCaB : (eLpNorm (fun ω ↦ WithLp.toLp 2 (a ω)) 4 P).toReal ≤ CaB)
    (hCbB : (eLpNorm (fun ω ↦ WithLp.toLp 2 (b ω)) 4 P).toReal ≤ CbB)
    (hdq : ‖WithLp.toLp 2 dq‖ ≤ dqB) (hA : Matrix.spectralNorm A ≤ AB) :
    MemLp (fun ω ↦ (R ω * (a ω ⬝ᵥ dq)) • WithLp.toLp 2 (Aᵀ *ᵥ b ω)) 2 P ∧
      (eLpNorm (fun ω ↦ (R ω * (a ω ⬝ᵥ dq)) • WithLp.toLp 2 (Aᵀ *ᵥ b ω)) 2 P).toReal ≤
        (dqB * CaB) * (AB * CbB) := by
  classical
  obtain ⟨hc, hc_le⟩ := eLpNorm_four_bin_mul_dot_le hR_aem hR_bin ha dq
  obtain ⟨hv, hv_le⟩ := eLpNorm_toLp_mulVec_le Aᵀ hb
  rw [Matrix.spectralNorm_transpose] at hv_le
  obtain ⟨hm, hle⟩ := memLp_two_scalar_smul_vec hc hv
  have hdqB : 0 ≤ dqB := (norm_nonneg _).trans hdq
  have hAB : 0 ≤ AB := (Matrix.spectralNorm_nonneg A).trans hA
  exact ⟨hm, hle.trans (mul_le_mul (hc_le.trans (mul_le_mul hdq hCaB ENNReal.toReal_nonneg hdqB))
    (hv_le.trans (mul_le_mul hA hCbB ENNReal.toReal_nonneg hAB))
    ENNReal.toReal_nonneg (mul_nonneg hdqB (ENNReal.toReal_nonneg.trans hCaB)))⟩

/-- Quantitative `L²` bound on `ridgeRemIF` in terms of `E_λ`, `q_λ - q₀`, and moment norms. -/
theorem eLpNorm_two_ridgeRemIF_le_of_bounds {Ω κ B : Type*} {d : ℕ} [MeasurableSpace Ω]
    [Fintype κ] [DecidableEq κ] {P : Measure Ω} [IsProbabilityMeasure P] {R : Ω → ℝ}
    {a b : Ω → Fin d → ℝ} {D : Matrix.CompactSVD d d d}
    (hD : D.IsCompactSVD (designMatrix P R a b)) (k₁ : Fin d) {ψ : Ω → B → κ → ℝ}
    {lam : ℝ} (β₀ : B) (hR_aem : AEMeasurable R P) (hR_bin : ∀ᵐ ω ∂P, R ω = 0 ∨ R ω = 1)
    (ha : MemLp (fun ω ↦ WithLp.toLp 2 (a ω)) 4 P)
    (hb : MemLp (fun ω ↦ WithLp.toLp 2 (b ω)) 4 P)
    (hψ : MemLp (fun ω ↦ WithLp.toLp 2 (ψ ω β₀)) 4 P)
    {CaB CbB CψB rB Cq dqB EB : ℝ}
    (hCaB : (eLpNorm (fun ω ↦ WithLp.toLp 2 (a ω)) 4 P).toReal ≤ CaB)
    (hCbB : (eLpNorm (fun ω ↦ WithLp.toLp 2 (b ω)) 4 P).toReal ≤ CbB)
    (hCψB : (eLpNorm (fun ω ↦ WithLp.toLp 2 (ψ ω β₀)) 4 P).toReal ≤ CψB)
    (hrB : Matrix.spectralNorm (rhsMatrix P R a ψ β₀) ≤ rB)
    (hqlam : ‖WithLp.toLp 2 (ridgeRepresenterWeight P R a b lam)‖ ≤ Cq)
    (hdq : ‖WithLp.toLp 2 (ridgeRepresenterWeight P R a b lam -
      representerWeight P R a b)‖ ≤ dqB)
    (hE : Matrix.spectralNorm ((designMatrix P R a b + lam • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ -
      (D.s k₁ + lam * svdCosTheta D k₁)⁻¹ • svdRankOne D k₁) ≤ EB)
    (hden : 0 < D.s k₁ + lam * svdCosTheta D k₁) :
    (eLpNorm (fun ω ↦ WithLp.toLp 2 (ridgeRemIF P R a b D k₁ ψ lam β₀ ω)) 2 P).toReal ≤
      (1 + Cq * CaB) * (EB * rB * CbB) +
        (dqB * CaB) * ((D.s k₁ + lam * svdCosTheta D k₁)⁻¹ * (rB * CbB)) +
        (1 + Cq * CaB) * CψB := by
  set M := designMatrix P R a b; set r := rhsMatrix P R a ψ β₀
  set q₀ := representerWeight P R a b; set qlam := ridgeRepresenterWeight P R a b lam
  set c := (D.s k₁ + lam * svdCosTheta D k₁)⁻¹
  set E := (M + lam • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ - c • svdRankOne D k₁
  have hEr : Matrix.spectralNorm (E * r) ≤ EB * rB := (Matrix.spectralNorm_mul_le E r).trans
    (mul_le_mul hE hrB (Matrix.spectralNorm_nonneg r) ((Matrix.spectralNorm_nonneg E).trans hE))
  have hcr : Matrix.spectralNorm (c • ridgeLeadCoeff D k₁ r) ≤ c * rB := by
    rw [Matrix.spectralNorm_smul, abs_of_pos (inv_pos.mpr hden)]
    exact mul_le_mul_of_nonneg_left ((spectralNorm_ridgeLeadCoeff_le hD k₁ r).trans hrB)
      (inv_pos.mpr hden).le
  obtain ⟨ht1_m, ht1_b⟩ := eLpNorm_two_sub_dot_mulVec_le hR_aem hR_bin ha hb hCaB hCbB hqlam hEr
  obtain ⟨ht2_m, ht2_b⟩ := eLpNorm_two_mul_dot_mulVec_le hR_aem hR_bin ha hb hCaB hCbB hdq hcr
  obtain ⟨hc3, hc3_le⟩ := eLpNorm_four_bin_one_add_dot_le hR_aem hR_bin ha qlam
  obtain ⟨ht3_m, ht3_le⟩ := memLp_two_scalar_smul_vec hc3 hψ
  have hCq : 0 ≤ Cq := (norm_nonneg _).trans hqlam
  have hA : 1 + ‖WithLp.toLp 2 qlam‖ * (eLpNorm (fun ω ↦ WithLp.toLp 2 (a ω)) 4 P).toReal ≤
      1 + Cq * CaB := add_le_add le_rfl (mul_le_mul hqlam hCaB ENNReal.toReal_nonneg hCq)
  have ht3_b := ht3_le.trans (mul_le_mul (hc3_le.trans hA) hCψB ENNReal.toReal_nonneg
    (add_nonneg zero_le_one (mul_nonneg hCq (ENNReal.toReal_nonneg.trans hCaB))))
  have heq : (fun ω ↦ WithLp.toLp 2 (ridgeRemIF P R a b D k₁ ψ lam β₀ ω)) = fun ω ↦
      (((1 - R ω) - R ω * (a ω ⬝ᵥ qlam)) • WithLp.toLp 2 ((E * r)ᵀ *ᵥ b ω) -
        (R ω * (a ω ⬝ᵥ (qlam - q₀))) • WithLp.toLp 2 ((c • ridgeLeadCoeff D k₁ r)ᵀ *ᵥ b ω)) +
        (R ω * (1 + a ω ⬝ᵥ qlam)) • WithLp.toLp 2 (ψ ω β₀) := by
    ext ω j
    simp only [ridgeRemIF_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.transpose_smul, Matrix.smul_mulVec, Pi.smul_apply]
    dsimp only [M, r, q₀, qlam, c, E]; ring
  rw [heq]
  have h12 := (eLpNorm_sub_toReal_le (by norm_num) ht1_m ht2_m).trans (add_le_add ht1_b ht2_b)
  exact ((eLpNorm_add_toReal_le (by norm_num) (ht1_m.sub ht2_m) ht3_m).trans
    (add_le_add h12 ht3_b)).trans_eq (by ring)

/-- Quantitative `L²` bound on `ridgeRemIF(λ) - ridgeRemIF(0)` in terms of `E_λ - E_0`,
`E_0`, and `q_λ - q₀`. -/
theorem eLpNorm_two_ridgeRemIF_sub_zero_le_of_bounds {Ω κ B : Type*} {d : ℕ}
    [MeasurableSpace Ω] [Fintype κ] [DecidableEq κ] {P : Measure Ω} [IsProbabilityMeasure P]
    {R : Ω → ℝ} {a b : Ω → Fin d → ℝ} {D : Matrix.CompactSVD d d d}
    (hD : D.IsCompactSVD (designMatrix P R a b)) (k₁ : Fin d) {ψ : Ω → B → κ → ℝ}
    {lam : ℝ} (β₀ : B) (hR_aem : AEMeasurable R P) (hR_bin : ∀ᵐ ω ∂P, R ω = 0 ∨ R ω = 1)
    (ha : MemLp (fun ω ↦ WithLp.toLp 2 (a ω)) 4 P)
    (hb : MemLp (fun ω ↦ WithLp.toLp 2 (b ω)) 4 P)
    (hψ : MemLp (fun ω ↦ WithLp.toLp 2 (ψ ω β₀)) 4 P)
    {CaB CbB CψB rB Cq dqB EdB E0B : ℝ}
    (hCaB : (eLpNorm (fun ω ↦ WithLp.toLp 2 (a ω)) 4 P).toReal ≤ CaB)
    (hCbB : (eLpNorm (fun ω ↦ WithLp.toLp 2 (b ω)) 4 P).toReal ≤ CbB)
    (hCψB : (eLpNorm (fun ω ↦ WithLp.toLp 2 (ψ ω β₀)) 4 P).toReal ≤ CψB)
    (hrB : Matrix.spectralNorm (rhsMatrix P R a ψ β₀) ≤ rB)
    (hqlam : ‖WithLp.toLp 2 (ridgeRepresenterWeight P R a b lam)‖ ≤ Cq)
    (hdq : ‖WithLp.toLp 2 (ridgeRepresenterWeight P R a b lam -
      representerWeight P R a b)‖ ≤ dqB)
    (hEd : Matrix.spectralNorm (((designMatrix P R a b + lam • 1)⁻¹ -
      (D.s k₁ + lam * svdCosTheta D k₁)⁻¹ • svdRankOne D k₁) -
      ((designMatrix P R a b)⁻¹ - (D.s k₁)⁻¹ • svdRankOne D k₁)) ≤ EdB)
    (hE0 : Matrix.spectralNorm ((designMatrix P R a b)⁻¹ - (D.s k₁)⁻¹ • svdRankOne D k₁) ≤ E0B)
    (hden : 0 < D.s k₁ + lam * svdCosTheta D k₁) :
    (eLpNorm (fun ω ↦ WithLp.toLp 2 (ridgeRemIF P R a b D k₁ ψ lam β₀ ω -
      ridgeRemIF P R a b D k₁ ψ 0 β₀ ω)) 2 P).toReal ≤
      (1 + Cq * CaB) * (EdB * rB * CbB) + (dqB * CaB) * (E0B * rB * CbB) +
        (dqB * CaB) * ((D.s k₁ + lam * svdCosTheta D k₁)⁻¹ * (rB * CbB)) +
        (dqB * CaB) * CψB := by
  set M := designMatrix P R a b; set r := rhsMatrix P R a ψ β₀
  set q₀ := representerWeight P R a b; set qlam := ridgeRepresenterWeight P R a b lam
  set c := (D.s k₁ + lam * svdCosTheta D k₁)⁻¹
  set E_lam := (M + lam • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ - c • svdRankOne D k₁
  set E_0 := M⁻¹ - (D.s k₁)⁻¹ • svdRankOne D k₁
  have hEdr : Matrix.spectralNorm ((E_lam - E_0) * r) ≤ EdB * rB :=
    (Matrix.spectralNorm_mul_le _ r).trans
      (mul_le_mul hEd hrB (Matrix.spectralNorm_nonneg r) ((Matrix.spectralNorm_nonneg _).trans hEd))
  have hE0r : Matrix.spectralNorm (E_0 * r) ≤ E0B * rB := (Matrix.spectralNorm_mul_le _ r).trans
    (mul_le_mul hE0 hrB (Matrix.spectralNorm_nonneg r) ((Matrix.spectralNorm_nonneg _).trans hE0))
  have hcr : Matrix.spectralNorm (c • ridgeLeadCoeff D k₁ r) ≤ c * rB := by
    rw [Matrix.spectralNorm_smul, abs_of_pos (inv_pos.mpr hden)]
    exact mul_le_mul_of_nonneg_left ((spectralNorm_ridgeLeadCoeff_le hD k₁ r).trans hrB)
      (inv_pos.mpr hden).le
  obtain ⟨ht1_m, ht1_b⟩ := eLpNorm_two_sub_dot_mulVec_le hR_aem hR_bin ha hb hCaB hCbB hqlam hEdr
  obtain ⟨ht2_m, ht2_b⟩ := eLpNorm_two_mul_dot_mulVec_le hR_aem hR_bin ha hb hCaB hCbB hdq hE0r
  obtain ⟨ht3_m, ht3_b⟩ := eLpNorm_two_mul_dot_mulVec_le hR_aem hR_bin ha hb hCaB hCbB hdq hcr
  obtain ⟨hc_dq, hc_dq_le⟩ := eLpNorm_four_bin_mul_dot_le hR_aem hR_bin ha (qlam - q₀)
  obtain ⟨ht4_m, ht4_le⟩ := memLp_two_scalar_smul_vec hc_dq hψ
  have hdqB : 0 ≤ dqB := (norm_nonneg _).trans hdq
  have hqd := mul_le_mul hdq hCaB ENNReal.toReal_nonneg hdqB
  have ht4_b := ht4_le.trans (mul_le_mul (hc_dq_le.trans hqd) hCψB ENNReal.toReal_nonneg
    (mul_nonneg hdqB (ENNReal.toReal_nonneg.trans hCaB)))
  have heq : (fun ω ↦ WithLp.toLp 2 (ridgeRemIF P R a b D k₁ ψ lam β₀ ω -
      ridgeRemIF P R a b D k₁ ψ 0 β₀ ω)) = fun ω ↦
      ((((1 - R ω) - R ω * (a ω ⬝ᵥ qlam)) • WithLp.toLp 2 (((E_lam - E_0) * r)ᵀ *ᵥ b ω) -
        (R ω * (a ω ⬝ᵥ (qlam - q₀))) • WithLp.toLp 2 ((E_0 * r)ᵀ *ᵥ b ω)) -
        (R ω * (a ω ⬝ᵥ (qlam - q₀))) • WithLp.toLp 2 ((c • ridgeLeadCoeff D k₁ r)ᵀ *ᵥ b ω)) +
        (R ω * (a ω ⬝ᵥ (qlam - q₀))) • WithLp.toLp 2 (ψ ω β₀) := by
    ext ω j
    have hEr : (((E_lam - E_0) * r)ᵀ *ᵥ b ω) j =
        ((E_lam * r)ᵀ *ᵥ b ω) j - ((E_0 * r)ᵀ *ᵥ b ω) j := by
      rw [Matrix.sub_mul, Matrix.transpose_sub, Matrix.sub_mulVec, Pi.sub_apply]
    have hq_diff : a ω ⬝ᵥ qlam - a ω ⬝ᵥ q₀ = a ω ⬝ᵥ (qlam - q₀) := by simp [dotProduct_sub]
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Pi.sub_apply,
      Matrix.transpose_smul, Matrix.smul_mulVec, Pi.smul_apply, hEr, ridgeRemIF_apply,
      ridgeRepresenterWeight_zero, sub_self, dotProduct_zero, mul_zero, zero_mul, sub_zero,
      add_zero, zero_smul]
    dsimp only [M, r, q₀, qlam, c, E_lam, E_0]; rw [← hq_diff]; ring
  rw [heq]
  have h12 := (eLpNorm_sub_toReal_le (by norm_num) ht1_m ht2_m).trans (add_le_add ht1_b ht2_b)
  have h123 := (eLpNorm_sub_toReal_le (by norm_num) (ht1_m.sub ht2_m) ht3_m).trans
    (add_le_add h12 ht3_b)
  exact ((eLpNorm_add_toReal_le (by norm_num) ((ht1_m.sub ht2_m).sub ht3_m) ht4_m).trans
    (add_le_add h123 ht4_b)).trans_eq (by ring)

private lemma isProbabilityMeasure_map_euclid {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ]
    {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ≥0∞} {X : Ω → EuclideanSpace ℝ κ}
    (hX : MemLp X p P) : IsProbabilityMeasure (P.map X) :=
  ⟨by rw [Measure.map_apply_of_aemeasurable hX.aemeasurable MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

private lemma covMatrix_map_apply {Ω κ : Type*} [MeasurableSpace Ω] [Finite κ]
    {P : Measure Ω} {X : Ω → EuclideanSpace ℝ κ} (hX : AEMeasurable X P) (i j : κ) :
    TauCeti.covMatrix (P.map X) i j = cov[fun ω ↦ X ω i, fun ω ↦ X ω j; P] := by
  let := Fintype.ofFinite κ
  rw [TauCeti.covMatrix_apply]
  simpa only [EuclideanSpace.coe_proj, Function.comp_def] using ProbabilityTheory.covariance_map
    (EuclideanSpace.proj i).continuous.aestronglyMeasurable
    (EuclideanSpace.proj j).continuous.aestronglyMeasurable hX

private lemma covMatrix_map_smul_add {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ]
    {P : Measure Ω} [IsFiniteMeasure P] (c : ℝ) {L R : Ω → EuclideanSpace ℝ κ}
    (hL : MemLp L 2 P) (hR : MemLp R 2 P) :
    TauCeti.covMatrix (P.map fun ω ↦ c • L ω + R ω) =
      c ^ 2 • TauCeti.covMatrix (P.map L) +
      c • ((Matrix.of fun i j ↦ cov[fun ω ↦ L ω i, fun ω ↦ R ω j; P]) +
        (Matrix.of fun i j ↦ cov[fun ω ↦ L ω i, fun ω ↦ R ω j; P])ᵀ) +
      TauCeti.covMatrix (P.map R) := by
  have hcomb : MemLp (fun ω ↦ c • L ω + R ω) 2 P := (hL.const_smul c).add hR
  have hL_c (i : κ) : MemLp (fun ω ↦ L ω i) 2 P := by
    simpa only [EuclideanSpace.coe_proj] using
      hL.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj i)
  have hR_c (i : κ) : MemLp (fun ω ↦ R ω i) 2 P := by
    simpa only [EuclideanSpace.coe_proj] using
      hR.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj i)
  ext i j
  rw [covMatrix_map_apply hcomb.aemeasurable i j]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply, Matrix.of_apply,
    smul_eq_mul, covMatrix_map_apply hL.aemeasurable i j, covMatrix_map_apply hR.aemeasurable i j]
  have hleft : (fun ω ↦ (c • L ω + R ω) i) = (c • fun ω ↦ L ω i) + fun ω ↦ R ω i := by
    ext ω; simp [PiLp.add_apply, PiLp.smul_apply]
  have hright : (fun ω ↦ (c • L ω + R ω) j) = (c • fun ω ↦ L ω j) + fun ω ↦ R ω j := by
    ext ω; simp [PiLp.add_apply, PiLp.smul_apply]
  rw [hleft, hright, ProbabilityTheory.covariance_add_left ((hL_c i).const_smul c) (hR_c i)
    (((hL_c j).const_smul c).add (hR_c j)),
    ProbabilityTheory.covariance_add_right ((hL_c i).const_smul c) ((hL_c j).const_smul c)
      (hR_c j),
    ProbabilityTheory.covariance_add_right (hR_c i) ((hL_c j).const_smul c) (hR_c j),
    ProbabilityTheory.covariance_smul_left, ProbabilityTheory.covariance_smul_left,
    ProbabilityTheory.covariance_smul_right, ProbabilityTheory.covariance_smul_right,
    ProbabilityTheory.covariance_comm (fun ω ↦ R ω i) (fun ω ↦ L ω j)]
  ring

/-- Nonnegativity of `trace (covMatrix (P.map X))` for square-integrable `X`. -/
theorem trace_covMatrix_map_nonneg {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ κ} (hX : MemLp X 2 P) :
    0 ≤ Matrix.trace (TauCeti.covMatrix (P.map X)) :=
  let _ : IsProbabilityMeasure (P.map X) := isProbabilityMeasure_map_euclid hX
  (TauCeti.posSemidef_covMatrix (P.map X)
    ((memLp_map_measure_iff aestronglyMeasurable_id hX.aemeasurable).mpr hX)).trace_nonneg

private lemma covMatrix_map_eq_zero_of_eq_zero {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ κ}
    (hX : MemLp X 2 P) (h0 : X = 0) : TauCeti.covMatrix (P.map X) = 0 := by
  ext i j; rw [covMatrix_map_apply hX.aemeasurable i j]; simp [h0]

private lemma sqrt_trace_covMatrix_map_eq {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ κ} (hX : MemLp X 2 P) :
    Real.sqrt (Matrix.trace (TauCeti.covMatrix (P.map X))) =
      (eLpNorm (fun ω ↦ X ω - ∫ ω', X ω' ∂P) 2 P).toReal := by
  let _ : IsProbabilityMeasure (P.map X) := isProbabilityMeasure_map_euclid hX
  have hμ : MemLp (id : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ) 2 (P.map X) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hX.aemeasurable).mpr hX
  set μX : EuclideanSpace ℝ κ := ∫ ω', X ω' ∂P
  have hmean : ∫ x, x ∂(P.map X) = μX := integral_map hX.aemeasurable aestronglyMeasurable_id
  have hid := TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix (P.map X)
    hμ μX
  rw [hmean, sub_self, norm_zero, zero_pow two_ne_zero, zero_add] at hid
  have hint_eq : ∫ x, ‖x - μX‖ ^ 2 ∂(P.map X) = ∫ ω, ‖X ω - μX‖ ^ 2 ∂P :=
    integral_map hX.aemeasurable
      ((by fun_prop : Continuous fun x : EuclideanSpace ℝ κ ↦ ‖x - μX‖ ^ 2).aestronglyMeasurable)
  have he := (hX.sub (memLp_const μX)).eLpNorm_eq_integral_rpow_norm (by simp) (by simp)
  have hsub_eq : (X - fun _ : Ω ↦ μX) = fun ω ↦ X ω - μX := rfl
  rw [show Matrix.trace (TauCeti.covMatrix (P.map X)) = ∫ ω, ‖X ω - μX‖ ^ 2 ∂P by
    rw [← hint_eq, hid], ← hsub_eq, he, ENNReal.toReal_ofReal (by positivity)]
  norm_num [← Real.sqrt_eq_rpow]

private lemma sqrt_trace_covMatrix_map_le_eLpNorm {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ κ} (hX : MemLp X 2 P) :
    Real.sqrt (Matrix.trace (TauCeti.covMatrix (P.map X))) ≤ (eLpNorm X 2 P).toReal := by
  let _ : IsProbabilityMeasure (P.map X) := isProbabilityMeasure_map_euclid hX
  have hμ : MemLp (id : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ) 2 (P.map X) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hX.aemeasurable).mpr hX
  have hid := TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix (P.map X)
    hμ 0
  have hint_eq : ∫ x, ‖x - 0‖ ^ 2 ∂(P.map X) = ∫ ω, ‖X ω‖ ^ 2 ∂P := by
    simpa only [sub_zero, Pi.pow_apply] using
      integral_map hX.aemeasurable (continuous_norm.pow 2).aestronglyMeasurable
  have hle : Matrix.trace (TauCeti.covMatrix (P.map X)) ≤ ∫ ω, ‖X ω‖ ^ 2 ∂P := by
    rw [← hint_eq, hid]; linarith [sq_nonneg ‖∫ x, x ∂(P.map X) - 0‖]
  have he := hX.eLpNorm_eq_integral_rpow_norm (by simp) (by simp)
  have hnorm_eq : (eLpNorm X 2 P).toReal = Real.sqrt (∫ ω, ‖X ω‖ ^ 2 ∂P) := by
    rw [he, ENNReal.toReal_ofReal (by positivity)]; norm_num [← Real.sqrt_eq_rpow]
  rw [hnorm_eq]; exact Real.sqrt_le_sqrt hle

private lemma abs_sqrt_trace_covMatrix_sub_le {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → EuclideanSpace ℝ κ}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    |Real.sqrt (Matrix.trace (TauCeti.covMatrix (P.map X))) -
        Real.sqrt (Matrix.trace (TauCeti.covMatrix (P.map Y)))| ≤
      (eLpNorm (fun ω ↦ X ω - Y ω) 2 P).toReal := by
  rw [sqrt_trace_covMatrix_map_eq hX, sqrt_trace_covMatrix_map_eq hY]
  set Xc : Ω → EuclideanSpace ℝ κ := fun ω ↦ X ω - ∫ ω', X ω' ∂P
  set Yc : Ω → EuclideanSpace ℝ κ := fun ω ↦ Y ω - ∫ ω', Y ω' ∂P
  have hXc : MemLp Xc 2 P := hX.sub (memLp_const _)
  have hYc : MemLp Yc 2 P := hY.sub (memLp_const _)
  have hX_tri : (eLpNorm Xc 2 P).toReal ≤
      (eLpNorm (Xc - Yc) 2 P).toReal + (eLpNorm Yc 2 P).toReal := by
    have h1 := eLpNorm_add_toReal_le (by norm_num) (hXc.sub hYc) hYc
    rwa [show (fun ω ↦ (Xc - Yc) ω + Yc ω) = Xc from funext fun _ ↦ sub_add_cancel _ _] at h1
  have hY_tri : (eLpNorm Yc 2 P).toReal ≤
      (eLpNorm (Xc - Yc) 2 P).toReal + (eLpNorm Xc 2 P).toReal := by
    have h1 := eLpNorm_add_toReal_le (by norm_num) (hYc.sub hXc) hXc
    have hsym : eLpNorm (Yc - Xc) 2 P = eLpNorm (Xc - Yc) 2 P := by
      rw [show Yc - Xc = -(Xc - Yc) from funext fun _ ↦ by simp, eLpNorm_neg]
    rwa [hsym, show (fun ω ↦ (Yc - Xc) ω + Xc ω) = Yc from
      funext fun _ ↦ sub_add_cancel _ _] at h1
  have hdiff_le : (eLpNorm (Xc - Yc) 2 P).toReal ≤
      (eLpNorm (fun ω ↦ X ω - Y ω) 2 P).toReal := by
    have heq : Xc - Yc = fun ω ↦ (X - Y) ω - ∫ ω', (X - Y) ω' ∂P := by
      funext ω
      change (X ω - ∫ ω', X ω' ∂P) - (Y ω - ∫ ω', Y ω' ∂P) =
        (X ω - Y ω) - ∫ ω', X ω' - Y ω' ∂P
      rw [integral_sub (hX.integrable one_le_two) (hY.integrable one_le_two)]; abel
    rw [heq, ← sqrt_trace_covMatrix_map_eq (hX.sub hY)]
    exact sqrt_trace_covMatrix_map_le_eLpNorm (hX.sub hY)
  exact (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩).trans hdiff_le

private lemma sqrt_trace_covMatrix_map_smul {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ]
    {P : Measure Ω} [IsProbabilityMeasure P] (c : ℝ) {X : Ω → EuclideanSpace ℝ κ}
    (hX : MemLp X 2 P) :
    Real.sqrt (Matrix.trace (TauCeti.covMatrix (P.map fun ω ↦ c • X ω))) =
      |c| * Real.sqrt (Matrix.trace (TauCeti.covMatrix (P.map X))) := by
  rw [show (fun ω ↦ c • X ω) = c • X from rfl,
    sqrt_trace_covMatrix_map_eq (hX.const_smul c), sqrt_trace_covMatrix_map_eq hX]
  have heq : (fun ω ↦ (c • X) ω - ∫ ω', (c • X) ω' ∂P) = c • fun ω ↦ X ω - ∫ ω', X ω' ∂P := by
    ext ω; simp [integral_smul, smul_sub]
  rw [heq, eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm, Real.norm_eq_abs]

private lemma ridgeRepresenterWeight_sub_zero_eq {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [DecidableEq ι] (P : Measure Ω) (R : Ω → ℝ) (a b : Ω → ι → ℝ) {lam : ℝ}
    (hM0 : IsUnit (designMatrix P R a b))
    (hMlam : IsUnit (designMatrix P R a b + lam • (1 : Matrix ι ι ℝ))) :
    ridgeRepresenterWeight P R a b lam - representerWeight P R a b =
      (-lam) • ((designMatrix P R a b + lam • (1 : Matrix ι ι ℝ))⁻¹ᵀ *ᵥ
        representerWeight P R a b) := by
  set M := designMatrix P R a b
  have hcomm : M⁻¹ * (M + lam • 1)⁻¹ = (M + lam • 1)⁻¹ * M⁻¹ := by
    rw [← Matrix.mul_inv_rev, ← Matrix.mul_inv_rev]; congr 1; simp [Matrix.mul_add, Matrix.add_mul]
  have hinv_diff : (M + lam • 1)⁻¹ - M⁻¹ = -lam • (M⁻¹ * (M + lam • 1)⁻¹) := by
    rw [Matrix.inv_sub_inv ⟨fun _ ↦ hM0, fun _ ↦ hMlam⟩,
      show M - (M + lam • 1) = -lam • (1 : Matrix ι ι ℝ) by simp [sub_eq_add_neg, neg_smul],
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hcomm]
  change (M + lam • 1)⁻¹ᵀ *ᵥ missingSieveMean P R b - M⁻¹ᵀ *ᵥ missingSieveMean P R b =
    (-lam) • ((M + lam • 1)⁻¹ᵀ *ᵥ (M⁻¹ᵀ *ᵥ missingSieveMean P R b))
  rw [← Matrix.sub_mulVec, ← Matrix.transpose_sub, hinv_diff, Matrix.transpose_smul,
    Matrix.transpose_mul, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]

/-- `L²` comparison between `IF_λ` and `(s / (s + λ cosθ)) IF₀`. -/
theorem eLpNorm_two_ridgeIF_sub_zero_le {Ω κ B : Type*} {d : ℕ} [MeasurableSpace Ω]
    [Fintype κ] {P : Measure Ω} {R : Ω → ℝ} {a b : Ω → Fin d → ℝ}
    (D : Matrix.CompactSVD d d d) (k₁ : Fin d) {ψ : Ω → B → κ → ℝ} {lam : ℝ} (β₀ : B)
    (hlam_nn : 0 ≤ lam) (hs_pos : 0 < D.s k₁) (hden_pos : 0 < D.s k₁ + lam * svdCosTheta D k₁)
    (hRem_lam : MemLp (fun ω ↦ WithLp.toLp 2 (ridgeRemIF P R a b D k₁ ψ lam β₀ ω)) 2 P)
    (hRem_0 : MemLp (fun ω ↦ WithLp.toLp 2 (ridgeRemIF P R a b D k₁ ψ 0 β₀ ω)) 2 P) :
    (eLpNorm (fun ω ↦ WithLp.toLp 2 (ridgeRepresenterIF P R a b ψ lam β₀ ω -
        (D.s k₁ / (D.s k₁ + lam * svdCosTheta D k₁)) •
          ridgeRepresenterIF P R a b ψ 0 β₀ ω)) 2 P).toReal ≤
      (eLpNorm (fun ω ↦ WithLp.toLp 2 (ridgeRemIF P R a b D k₁ ψ lam β₀ ω -
        ridgeRemIF P R a b D k₁ ψ 0 β₀ ω)) 2 P).toReal +
        (lam * |svdCosTheta D k₁| / (D.s k₁ + lam * svdCosTheta D k₁)) *
          (eLpNorm (fun ω ↦ WithLp.toLp 2 (ridgeRemIF P R a b D k₁ ψ 0 β₀ ω)) 2 P).toReal := by
  set s := D.s k₁; set cosθ := svdCosTheta D k₁; set den := s + lam * cosθ
  have heq : (fun ω ↦ WithLp.toLp 2 (ridgeRepresenterIF P R a b ψ lam β₀ ω -
      (s / den) • ridgeRepresenterIF P R a b ψ 0 β₀ ω)) =
      fun ω ↦ (WithLp.toLp 2 (ridgeRemIF P R a b D k₁ ψ lam β₀ ω -
        ridgeRemIF P R a b D k₁ ψ 0 β₀ ω)) +
        ((lam * cosθ) / den) • WithLp.toLp 2 (ridgeRemIF P R a b D k₁ ψ 0 β₀ ω) := by
    ext ω j
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.smul_apply]
    rw [ridgeRepresenterIF_eq_lead_add_rem P R a b D k₁ ψ lam β₀ ω j,
      ridgeRepresenterIF_eq_lead_add_rem P R a b D k₁ ψ 0 β₀ ω j]
    simp only [zero_mul, add_zero]
    have h1 : den⁻¹ = (s / den) * s⁻¹ := by field_simp [hs_pos.ne', hden_pos.ne']
    have h2 : 1 - s / den = (lam * cosθ) / den := by field_simp [hden_pos.ne']; ring
    rw [h1]; linarith [congrArg (· * ridgeRemIF P R a b D k₁ ψ 0 β₀ ω j) h2]
  rw [heq]
  have hadd := eLpNorm_add_toReal_le (by norm_num) (hRem_lam.sub hRem_0)
    (hRem_0.const_smul ((lam * cosθ) / den))
  rw [eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm, Real.norm_eq_abs, abs_div, abs_mul,
    abs_of_nonneg hlam_nn, abs_of_pos hden_pos] at hadd
  exact hadd

/-- Relative standard-deviation error bound from an `L²` difference bound on influence functions. -/
theorem sd_rel_diff_le {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ] [DecidableEq κ]
    {P : Measure Ω} [IsProbabilityMeasure P] (H : Matrix κ κ ℝ) {c den τ_lb : ℝ}
    (hc : 0 < c) (hden : 0 < den) (hτ_lb : 0 < τ_lb)
    {IF_lam IF_ref : Ω → κ → ℝ}
    (hlam_mem : MemLp (fun ω ↦ WithLp.toLp 2 (IF_lam ω)) 2 P)
    (href_mem : MemLp (fun ω ↦ WithLp.toLp 2 (IF_ref ω)) 2 P)
    (hτ_le : τ_lb ≤ den * c * Real.sqrt (Matrix.trace (TauCeti.covMatrix (P.map fun ω ↦
      WithLp.toLp 2 (H⁻¹ *ᵥ IF_ref ω))))) {n : ℕ} (hn : 0 < n) :
    |Real.sqrt (Matrix.trace (TauCeti.covMatrix (P.map fun ω ↦
        WithLp.toLp 2 (H⁻¹ *ᵥ IF_lam ω))) / (n : ℝ)) /
        (c * Real.sqrt (Matrix.trace (TauCeti.covMatrix (P.map fun ω ↦
          WithLp.toLp 2 (H⁻¹ *ᵥ IF_ref ω))) / (n : ℝ))) - 1| ≤
      Matrix.spectralNorm H⁻¹ * (den * (eLpNorm (fun ω ↦ WithLp.toLp 2
        (IF_lam ω - c • IF_ref ω)) 2 P).toReal) / τ_lb := by
  set H_lam := fun ω ↦ WithLp.toLp 2 (H⁻¹ *ᵥ IF_lam ω)
  set H_ref := fun ω ↦ WithLp.toLp 2 (H⁻¹ *ᵥ IF_ref ω)
  set x := Real.sqrt (Matrix.trace (TauCeti.covMatrix (P.map H_lam)))
  set τ := Real.sqrt (Matrix.trace (TauCeti.covMatrix (P.map H_ref)))
  set sqn := Real.sqrt (n : ℝ)
  set err := (eLpNorm (fun ω ↦ WithLp.toLp 2 (IF_lam ω - c • IF_ref ω)) 2 P).toReal
  have hsqn_pos : 0 < sqn := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hτ_pos : 0 < τ := by nlinarith [mul_pos hden hc]
  obtain ⟨hHlam_m, _⟩ := eLpNorm_toLp_mulVec_le H⁻¹ hlam_mem
  obtain ⟨hHref_m, _⟩ := eLpNorm_toLp_mulVec_le H⁻¹ href_mem
  obtain ⟨_, hHdiff_b⟩ := eLpNorm_toLp_mulVec_le H⁻¹ (hlam_mem.sub (href_mem.const_smul c))
  have hHdiff_eq : (fun ω ↦ WithLp.toLp 2 (H⁻¹ *ᵥ (IF_lam ω - c • IF_ref ω))) =
      fun ω ↦ H_lam ω - c • H_ref ω := by
    ext ω j; simp [H_lam, H_ref, Matrix.mulVec_sub, Matrix.mulVec_smul]
  have hdiff_tr : |x - c * τ| ≤ Matrix.spectralNorm H⁻¹ * err := by
    have hsm := sqrt_trace_covMatrix_map_smul c hHref_m
    rw [abs_of_pos hc] at hsm
    rw [show x = Real.sqrt (Matrix.trace (TauCeti.covMatrix (P.map H_lam))) from rfl, ← hsm]
    refine (abs_sqrt_trace_covMatrix_sub_le hHlam_m (hHref_m.const_smul c)).trans ?_
    simpa [hHdiff_eq, err] using hHdiff_b
  rw [Real.sqrt_div (trace_covMatrix_map_nonneg hHlam_m),
    Real.sqrt_div (trace_covMatrix_map_nonneg hHref_m)]
  have hrel : (x / sqn) / (c * (τ / sqn)) - 1 = (x - c * τ) / (c * τ) := by
    field_simp [hsqn_pos.ne', hc.ne', hτ_pos.ne']
  rw [hrel, abs_div, abs_of_pos (mul_pos hc hτ_pos)]
  calc |x - c * τ| / (c * τ)
      ≤ (Matrix.spectralNorm H⁻¹ * err) / (c * τ) :=
        div_le_div_of_nonneg_right hdiff_tr (mul_pos hc hτ_pos).le
    _ = Matrix.spectralNorm H⁻¹ * (den * err) / (den * c * τ) := by
        field_simp [hden.ne', hc.ne', hτ_pos.ne']
    _ ≤ _ := div_le_div_of_nonneg_left
        (mul_nonneg (Matrix.spectralNorm_nonneg H⁻¹) (mul_nonneg hden.le ENNReal.toReal_nonneg))
        hτ_lb hτ_le

/-- Covariance decomposition for `H⁻¹ *ᵥ IF_λ` along singular direction `k₁`
(Appendix C.5). -/
theorem covMatrix_ridgeRepresenterIF_decomp {Ω κ B : Type*} {d : ℕ} [MeasurableSpace Ω]
    [Fintype κ] [DecidableEq κ] {P : Measure Ω} [IsProbabilityMeasure P] {R : Ω → ℝ}
    {a b : Ω → Fin d → ℝ} (D : Matrix.CompactSVD d d d) (k₁ : Fin d) (ψ : Ω → B → κ → ℝ)
    (lam : ℝ) (β₀ : B) (hR_aem : AEMeasurable R P) (hR_bin : ∀ᵐ ω ∂P, R ω = 0 ∨ R ω = 1)
    (ha : MemLp a 4 P) (hb : MemLp b 4 P) (hψ : MemLp (fun ω ↦ ψ ω β₀) 4 P)
    (H : Matrix κ κ ℝ) :
    let s := D.s k₁; let cosθ := svdCosTheta D k₁
    let H_IF := fun ω ↦ WithLp.toLp 2 (H⁻¹ *ᵥ ridgeRepresenterIF P R a b ψ lam β₀ ω)
    let H_lead := fun ω ↦ WithLp.toLp 2 (H⁻¹ *ᵥ ridgeLeadIF P R a b D k₁ ψ β₀ ω)
    let H_rem := fun ω ↦ WithLp.toLp 2 (H⁻¹ *ᵥ ridgeRemIF P R a b D k₁ ψ lam β₀ ω)
    let C_cross := Matrix.of fun i j ↦ cov[fun ω ↦ H_lead ω i, fun ω ↦ H_rem ω j; P]
    TauCeti.covMatrix (P.map H_IF) =
      (s + lam * cosθ)⁻¹ ^ 2 • TauCeti.covMatrix (P.map H_lead) +
      (s + lam * cosθ)⁻¹ • (C_cross + C_crossᵀ) +
      TauCeti.covMatrix (P.map H_rem) := by
  have hL := (eLpNorm_toLp_mulVec_le H⁻¹ (memLp_two_ridgeLeadIF D k₁ ψ β₀ hR_aem hR_bin ha hb)).1
  have hR := (eLpNorm_toLp_mulVec_le H⁻¹
    (memLp_two_ridgeRemIF D k₁ ψ lam β₀ hR_aem hR_bin ha hb hψ)).1
  have heq : (fun ω ↦ WithLp.toLp 2 (H⁻¹ *ᵥ ridgeRepresenterIF P R a b ψ lam β₀ ω)) = fun ω ↦
      (D.s k₁ + lam * svdCosTheta D k₁)⁻¹ •
        WithLp.toLp 2 (H⁻¹ *ᵥ ridgeLeadIF P R a b D k₁ ψ β₀ ω) +
        WithLp.toLp 2 (H⁻¹ *ᵥ ridgeRemIF P R a b D k₁ ψ lam β₀ ω) := by
    ext ω j
    have hpt : ridgeRepresenterIF P R a b ψ lam β₀ ω =
        (D.s k₁ + lam * svdCosTheta D k₁)⁻¹ • ridgeLeadIF P R a b D k₁ ψ β₀ ω +
          ridgeRemIF P R a b D k₁ ψ lam β₀ ω :=
      funext fun i ↦ ridgeRepresenterIF_eq_lead_add_rem P R a b D k₁ ψ lam β₀ ω i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    change (H⁻¹ *ᵥ ridgeRepresenterIF P R a b ψ lam β₀ ω) j = _
    rw [hpt, Matrix.mulVec_add, Matrix.mulVec_smul]; rfl
  simpa only [heq] using covMatrix_map_smul_add (D.s k₁ + lam * svdCosTheta D k₁)⁻¹ hL hR

private lemma den_bounds_of_cos_gt_neg_one {s cosθ lam : ℝ} (hs : 0 < s) (hcos_lo : -1 < cosθ)
    (hcos_hi : cosθ ≤ 1) (h0 : 0 ≤ lam) (hls : lam < s) :
    0 < s + lam * cosθ ∧ s * min 1 (1 + cosθ) ≤ s + lam * cosθ ∧ s + lam * cosθ ≤ 2 * s := by
  have hη : 0 < min 1 (1 + cosθ) := lt_min one_pos (by linarith)
  have hlb : s * min 1 (1 + cosθ) ≤ s + lam * cosθ := by
    by_cases hc : 0 ≤ cosθ
    · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) hs.le).trans
        (by rw [mul_one]; exact le_add_of_nonneg_right (mul_nonneg h0 hc))
    · have hlc : s * cosθ ≤ lam * cosθ := mul_le_mul_of_nonpos_right hls.le (not_le.mp hc).le
      exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hs.le).trans (by linarith)
  exact ⟨lt_of_lt_of_le (mul_pos hs hη) hlb, hlb, by nlinarith⟩

private lemma fixed_scale_rel_factor {s s₂ cosθ lam : ℝ} (hs : 0 < s) (hgap : s < s₂)
    (h0 : 0 ≤ lam) (hls : lam < s) (hden : 0 < s + lam * cosθ)
    (hden_ub : s + lam * cosθ ≤ 2 * s) :
    (s + lam * cosθ) * ((s₂ - lam)⁻¹ + 1 + (lam / s) * (s + lam * cosθ)⁻¹) ≤
      max (2 * s₂ / (s₂ - s)) 2 * (s / s₂ + s + lam / s) := by
  have hs₂ : 0 < s₂ := lt_trans hs hgap
  set M := max (2 * s₂ / (s₂ - s)) 2
  have h1 : (s + lam * cosθ) * (s₂ - lam)⁻¹ ≤ M * (s / s₂) := by
    have ha := mul_le_mul hden_ub (inv_anti₀ (sub_pos.mpr hgap) (by linarith))
      (inv_nonneg.mpr (sub_pos.mpr (lt_trans hls hgap)).le) (by positivity)
    have hb : 2 * s * (s₂ - s)⁻¹ = (2 * s₂ / (s₂ - s)) * (s / s₂) := by
      field_simp [hs₂.ne', (sub_pos.mpr hgap).ne']
    exact ha.trans (hb ▸ mul_le_mul_of_nonneg_right (le_max_left _ _) (div_nonneg hs.le hs₂.le))
  have h2 : (s + lam * cosθ) * 1 ≤ M * s := by nlinarith [le_max_right (2 * s₂ / (s₂ - s)) 2]
  have h3 : (s + lam * cosθ) * ((lam / s) * (s + lam * cosθ)⁻¹) ≤ M * (lam / s) := by
    have heq : (s + lam * cosθ) * ((lam / s) * (s + lam * cosθ)⁻¹) = 1 * (lam / s) := by
      field_simp [hden.ne']
    exact heq ▸ mul_le_mul_of_nonneg_right (le_trans (by norm_num) (le_max_right _ _))
      (div_nonneg h0 hs.le)
  calc (s + lam * cosθ) * ((s₂ - lam)⁻¹ + 1 + (lam / s) * (s + lam * cosθ)⁻¹)
      = (s + lam * cosθ) * (s₂ - lam)⁻¹ + (s + lam * cosθ) * 1 +
          (s + lam * cosθ) * ((lam / s) * (s + lam * cosθ)⁻¹) := by ring
    _ ≤ M * (s / s₂) + M * s + M * (lam / s) := add_le_add (add_le_add h1 h2) h3
    _ = M * (s / s₂ + s + lam / s) := by ring

private lemma fixed_scale_zero_factor {s s₂ lam den C₁ C₂ C₃ C₄ C₀ : ℝ} (cosθ : ℝ)
    (hs : 0 < s) (hs₂ : 0 < s₂) (h0 : 0 ≤ lam) (hden : 0 < den) (hden_ub : den ≤ 2 * s)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hC₄ : 0 ≤ C₄) (hC₀ : 0 ≤ C₀) :
    den * (C₁ * (lam / s₂) + C₂ * (lam / s) + C₃ * (lam / s) * den⁻¹ + C₄ * (lam / s) +
      (lam * |cosθ| / den) * C₀) ≤
      s * ((2 * C₁ + 2 * C₂ + s⁻¹ * C₃ + 2 * C₄ + |cosθ| * C₀ + 1) *
        (lam / s₂ + lam / s)) := by
  have ht1 : den * (C₁ * (lam / s₂)) ≤ s * (2 * C₁ * (lam / s₂)) := by
    nlinarith [mul_nonneg hC₁ (div_nonneg h0 hs₂.le)]
  have ht2 : den * (C₂ * (lam / s)) ≤ s * (2 * C₂ * (lam / s)) := by
    nlinarith [mul_nonneg hC₂ (div_nonneg h0 hs.le)]
  have ht3 : den * (C₃ * (lam / s) * den⁻¹) = s * (s⁻¹ * C₃ * (lam / s)) := by
    field_simp [hden.ne', hs.ne']
  have ht4 : den * (C₄ * (lam / s)) ≤ s * (2 * C₄ * (lam / s)) := by
    nlinarith [mul_nonneg hC₄ (div_nonneg h0 hs.le)]
  have ht5 : den * ((lam * |cosθ| / den) * C₀) = s * (|cosθ| * C₀ * (lam / s)) := by
    field_simp [hden.ne', hs.ne']
  have hsum : den * (C₁ * (lam / s₂) + C₂ * (lam / s) + C₃ * (lam / s) * den⁻¹ + C₄ * (lam / s) +
      (lam * |cosθ| / den) * C₀) ≤
      s * (2 * C₁ * (lam / s₂) + (2 * C₂ + s⁻¹ * C₃ + 2 * C₄ + |cosθ| * C₀) * (lam / s)) := by
    linarith
  refine hsum.trans (mul_le_mul_of_nonneg_left ?_ hs.le)
  have hnn : 0 ≤ 2 * C₂ + s⁻¹ * C₃ + 2 * C₄ + |cosθ| * C₀ := by
    positivity [hC₂, hC₃, hC₄, hC₀, hs.le]
  nlinarith [div_nonneg h0 hs₂.le, div_nonneg h0 hs.le]

/-- **Fixed-matrix `L²`, covariance, and SD scaling** (Proposition 5.2,
eq. (23), Appendix C.5): for any fixed design matrix `M` with `2 ≤ d`,
`0 < s < s₂`, `-1 < cosθ`, and finite fourth moments:
1. Exact covariance decomposition of `H⁻¹ *ᵥ IF_λ` for all `0 ≤ λ < s`;
2. Quantitative `L²` remainder bound `O((s₂ - λ)⁻¹ + 1 + (λ/s)*(s + λ cosθ)⁻¹)`;
3. Non-orthogonality implication `0 < τ → ridgeLeadCoeff D k₁ r ≠ 0` (i.e. `u₁ᵀ r ≠ 0`);
4. Two-sided relative SD bounds against `(s + λ cosθ)⁻¹ τ / √n` (with error
   `O(s/s₂ + s + λ/s)`) and against `(s / (s + λ cosθ)) sd₀` (with error `O(λ/s₂ + λ/s)`). -/
theorem ridgeRepresenterIF_scaling_fixed {Ω κ B : Type*} {d : ℕ} [MeasurableSpace Ω]
    [Fintype κ] [DecidableEq κ] {P : Measure Ω} [IsProbabilityMeasure P]
    {R : Ω → ℝ} {a b : Ω → Fin d → ℝ} {ψ : Ω → B → κ → ℝ} {β₀ : B} {δ₀ : Ω → κ → ℝ}
    (hd : 2 ≤ d) {D : Matrix.CompactSVD d d d} (hanti : Antitone D.s)
    (hD : D.IsCompactSVD (designMatrix P R a b))
    (hs_pos : 0 < D.s ⟨d - 1, by omega⟩)
    (hgap : D.s ⟨d - 1, by omega⟩ < D.s ⟨d - 2, by omega⟩)
    (hcos : -1 < svdCosTheta D ⟨d - 1, by omega⟩)
    (hR_aem : AEMeasurable R P) (hR_bin : ∀ᵐ ω ∂P, R ω = 0 ∨ R ω = 1)
    (hmom : FourthMomentsFinite P a b (fun ω ↦ ψ ω β₀) δ₀)
    (H : Matrix κ κ ℝ) :
    let k₁ : Fin d := ⟨d - 1, by omega⟩
    let M := designMatrix P R a b
    let r := rhsMatrix P R a ψ β₀
    let s := D.s k₁
    let s₂ := D.s ⟨d - 2, by omega⟩
    let cosθ := svdCosTheta D k₁
    let IF_lam : ℝ → Ω → EuclideanSpace ℝ κ :=
      fun lam ω ↦ WithLp.toLp 2 (ridgeRepresenterIF P R a b ψ lam β₀ ω)
    let IF_lead : Ω → EuclideanSpace ℝ κ :=
      fun ω ↦ WithLp.toLp 2 (ridgeLeadIF P R a b D k₁ ψ β₀ ω)
    let H_IF : ℝ → Ω → EuclideanSpace ℝ κ :=
      fun lam ω ↦ WithLp.toLp 2 (H⁻¹ *ᵥ ridgeRepresenterIF P R a b ψ lam β₀ ω)
    let H_lead : Ω → EuclideanSpace ℝ κ :=
      fun ω ↦ WithLp.toLp 2 (H⁻¹ *ᵥ ridgeLeadIF P R a b D k₁ ψ β₀ ω)
    let H_rem : ℝ → Ω → EuclideanSpace ℝ κ :=
      fun lam ω ↦ WithLp.toLp 2 (H⁻¹ *ᵥ ridgeRemIF P R a b D k₁ ψ lam β₀ ω)
    let τ := Real.sqrt (Matrix.trace (TauCeti.covMatrix (P.map H_lead)))
    let τ₀ := Real.sqrt (Matrix.trace (TauCeti.covMatrix (P.map (H_IF 0))))
    let sd : ℕ → ℝ → ℝ := fun n lam ↦
      Real.sqrt (Matrix.trace (TauCeti.covMatrix (P.map (H_IF lam))) / (n : ℝ))
    (∀ lam, 0 ≤ lam → lam < s →
      IsUnit (M + lam • 1) ∧ 0 < s + lam * cosθ ∧
      let C_cross := Matrix.of fun i j ↦
        cov[fun ω ↦ H_lead ω i, fun ω ↦ H_rem lam ω j; P]
      TauCeti.covMatrix (P.map (H_IF lam)) =
        (s + lam * cosθ)⁻¹ ^ 2 • TauCeti.covMatrix (P.map H_lead) +
        (s + lam * cosθ)⁻¹ • (C_cross + C_crossᵀ) +
        TauCeti.covMatrix (P.map (H_rem lam))) ∧
    (∃ C > 0, ∀ lam, 0 ≤ lam → lam < s →
      (eLpNorm (fun ω ↦ IF_lam lam ω - (s + lam * cosθ)⁻¹ • IF_lead ω) 2 P).toReal ≤
        C * ((s₂ - lam)⁻¹ + 1 + (lam / s) * (s + lam * cosθ)⁻¹)) ∧
    (0 < τ → ridgeLeadCoeff D k₁ r ≠ 0 ∧ rᵀ *ᵥ (fun l ↦ D.U l k₁) ≠ 0) ∧
    (0 < τ → ∃ C_rel > 0, ∀ n : ℕ, 0 < n → ∀ lam, 0 ≤ lam → lam < s →
      |sd n lam / ((s + lam * cosθ)⁻¹ * τ / Real.sqrt (n : ℝ)) - 1| ≤
        C_rel * (s / s₂ + s + lam / s)) ∧
    (0 < τ₀ → ∃ C₀ > 0, ∀ n : ℕ, 0 < n → ∀ lam, 0 ≤ lam → lam < s →
      |sd n lam / ((s / (s + lam * cosθ)) * sd n 0) - 1| ≤
        C₀ * (lam / s₂ + lam / s)) := by
  dsimp only
  set k₁ : Fin d := ⟨d - 1, by omega⟩; set M := designMatrix P R a b
  set r := rhsMatrix P R a ψ β₀; set q₀ := representerWeight P R a b
  set v := missingSieveMean P R b; set s := D.s k₁; set s₂ := D.s ⟨d - 2, by omega⟩
  set cosθ := svdCosTheta D k₁
  set IF_lam := fun lam ω ↦ WithLp.toLp 2 (ridgeRepresenterIF P R a b ψ lam β₀ ω)
  set IF_lead := fun ω ↦ WithLp.toLp 2 (ridgeLeadIF P R a b D k₁ ψ β₀ ω)
  set IF_rem := fun lam ω ↦ WithLp.toLp 2 (ridgeRemIF P R a b D k₁ ψ lam β₀ ω)
  set H_IF := fun lam ω ↦ WithLp.toLp 2 (H⁻¹ *ᵥ ridgeRepresenterIF P R a b ψ lam β₀ ω)
  set H_lead := fun ω ↦ WithLp.toLp 2 (H⁻¹ *ᵥ ridgeLeadIF P R a b D k₁ ψ β₀ ω)
  set τ := Real.sqrt (Matrix.trace (TauCeti.covMatrix (P.map H_lead)))
  set τ₀ := Real.sqrt (Matrix.trace (TauCeti.covMatrix (P.map (H_IF 0))))
  obtain ⟨CM, hCM_pos, hCM⟩ := resolvent_fixed_matrix_bound hd hD hanti hs_pos hgap
  have hcos_le : cosθ ≤ 1 := (abs_le.mp (abs_svdCosTheta_le_one hD k₁)).2
  set η : ℝ := min 1 (1 + cosθ)
  have hη_pos : 0 < η := lt_min one_pos (by linarith)
  have hden_b : ∀ {lam : ℝ}, 0 ≤ lam → lam < s →
      0 < s + lam * cosθ ∧ s * η ≤ s + lam * cosθ ∧ s + lam * cosθ ≤ 2 * s :=
    fun h0 hs ↦ den_bounds_of_cos_gt_neg_one hs_pos hcos hcos_le h0 hs
  have hM0_unit : IsUnit M := by simpa using (hCM 0 le_rfl hs_pos).1
  set K_M : ℝ := (s * η)⁻¹ + CM / (s₂ - s)
  have hK_M : 0 ≤ K_M :=
    add_nonneg (inv_nonneg.mpr (mul_nonneg hs_pos.le hη_pos.le))
      (div_nonneg hCM_pos.le (sub_pos.mpr hgap).le)
  have hMinv_ub : ∀ {lam : ℝ}, 0 ≤ lam → lam < s →
      Matrix.spectralNorm (M + lam • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ ≤ K_M :=
    fun {lam} h0 hs ↦ by
      have hsp : (M + lam • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ =
          (s + lam * cosθ)⁻¹ • svdRankOne D k₁ + ((M + lam • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ -
            (s + lam * cosθ)⁻¹ • svdRankOne D k₁) := by simp
      rw [hsp]
      have hden_p := (hden_b h0 hs).1
      refine (Matrix.spectralNorm_add_le _ _).trans (add_le_add ?_
        ((hCM lam h0 hs).2.2.1.trans (div_le_div_of_nonneg_left hCM_pos.le
          (sub_pos.mpr hgap) (by linarith))))
      rw [Matrix.spectralNorm_smul, abs_of_pos (inv_pos.mpr hden_p)]
      exact (mul_le_mul_of_nonneg_left (spectralNorm_svdRankOne_le_one hD k₁)
        (inv_nonneg.mpr hden_p.le)).trans
        (by rw [mul_one]; exact inv_anti₀ (mul_pos hs_pos hη_pos) (hden_b h0 hs).2.1)
  have hqlam_ub : ∀ {lam : ℝ}, 0 ≤ lam → lam < s →
      ‖WithLp.toLp 2 (ridgeRepresenterWeight P R a b lam)‖ ≤ K_M * ‖WithLp.toLp 2 v‖ :=
    fun {lam} h0 hs ↦ by
      have h1 := Matrix.norm_toEuclideanLin_le_spectralNorm
        (M + lam • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ᵀ (WithLp.toLp 2 v)
      rw [Matrix.spectralNorm_transpose] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (hMinv_ub h0 hs) (norm_nonneg _))
  have hqdiff_ub : ∀ {lam : ℝ}, 0 ≤ lam → lam < s →
      ‖WithLp.toLp 2 (ridgeRepresenterWeight P R a b lam - q₀)‖ ≤
        (s * K_M * ‖WithLp.toLp 2 q₀‖) * (lam / s) := fun {lam} h0 hs ↦ by
    rw [ridgeRepresenterWeight_sub_zero_eq P R a b hM0_unit (hCM lam h0 hs).1,
      WithLp.toLp_smul, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg h0]
    have h1 := Matrix.norm_toEuclideanLin_le_spectralNorm
      (M + lam • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ᵀ (WithLp.toLp 2 q₀)
    rw [Matrix.spectralNorm_transpose] at h1
    exact (mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right
      (hMinv_ub h0 hs) (norm_nonneg _))) h0).trans_eq (by field_simp [hs_pos.ne'])
  have haL := memLp_toLp_of_pi hmom.1; have hbL := memLp_toLp_of_pi hmom.2.1
  have hψL := memLp_toLp_of_pi hmom.2.2.1
  set Ca := (eLpNorm (fun ω ↦ WithLp.toLp 2 (a ω)) 4 P).toReal
  set Cb := (eLpNorm (fun ω ↦ WithLp.toLp 2 (b ω)) 4 P).toReal
  set Cψ := (eLpNorm (fun ω ↦ WithLp.toLp 2 (ψ ω β₀)) 4 P).toReal
  set Cq := K_M * ‖WithLp.toLp 2 v‖; set Cdq := s * K_M * ‖WithLp.toLp 2 q₀‖
  have hCa : 0 ≤ Ca := ENNReal.toReal_nonneg; have hCb : 0 ≤ Cb := ENNReal.toReal_nonneg
  have hCψ : 0 ≤ Cψ := ENNReal.toReal_nonneg
  have hrn : 0 ≤ Matrix.spectralNorm r := Matrix.spectralNorm_nonneg r
  have hCq_nn : 0 ≤ Cq := mul_nonneg hK_M (norm_nonneg _)
  have hCdq_nn : 0 ≤ Cdq := mul_nonneg (mul_nonneg hs_pos.le hK_M) (norm_nonneg _)
  have hLead_mem := memLp_two_ridgeLeadIF D k₁ ψ β₀ hR_aem hR_bin hmom.1 hmom.2.1
  have hHLead_mem := (eLpNorm_toLp_mulVec_le H⁻¹ hLead_mem).1
  have hRem_mem : ∀ lam, MemLp (IF_rem lam) 2 P := fun lam ↦
    memLp_two_ridgeRemIF D k₁ ψ lam β₀ hR_aem hR_bin hmom.1 hmom.2.1 hmom.2.2.1
  set C₁ := (1 + Cq * Ca) * (CM * Matrix.spectralNorm r * Cb)
  set C₂ := (Cdq * Ca) * (Matrix.spectralNorm r * Cb)
  set C₃ := (1 + Cq * Ca) * Cψ; set C_rem := C₁ + C₂ + C₃ + 1
  have hC₁ : 0 ≤ C₁ := by positivity
  have hC₂ : 0 ≤ C₂ := by positivity
  have hC₃ : 0 ≤ C₃ := by positivity
  have hC_rem_pos : 0 < C_rem := by positivity
  have hC_rem : ∀ lam, 0 ≤ lam → lam < s → (eLpNorm (IF_rem lam) 2 P).toReal ≤
      C_rem * ((s₂ - lam)⁻¹ + 1 + (lam / s) * (s + lam * cosθ)⁻¹) := fun lam h0 hs ↦ by
    have hbase := eLpNorm_two_ridgeRemIF_le_of_bounds hD k₁ β₀ hR_aem hR_bin haL hbL hψL
      le_rfl le_rfl le_rfl le_rfl (hqlam_ub h0 hs) (hqdiff_ub h0 hs) (hCM lam h0 hs).2.2.1
      (hden_b h0 hs).1
    have ha1 : 0 ≤ (s₂ - lam)⁻¹ := inv_nonneg.mpr (sub_pos.mpr (lt_trans hs hgap)).le
    have ha2 : 0 ≤ (lam / s) * (s + lam * cosθ)⁻¹ :=
      mul_nonneg (div_nonneg h0 hs_pos.le) (inv_nonneg.mpr (hden_b h0 hs).1.le)
    have hbd : (eLpNorm (IF_rem lam) 2 P).toReal ≤
        C₁ * (s₂ - lam)⁻¹ + C₂ * ((lam / s) * (s + lam * cosθ)⁻¹) + C₃ :=
      hbase.trans_eq (by dsimp only [C₁, C₂, C₃, s, s₂, cosθ, r]; ring)
    have h1 := mul_le_mul_of_nonneg_right (by dsimp only [C_rem]; linarith : C₁ ≤ C_rem) ha1
    have h2 := mul_le_mul_of_nonneg_right (by dsimp only [C_rem]; linarith : C₂ ≤ C_rem) ha2
    have h3 : C₃ ≤ C_rem * 1 := by dsimp only [C_rem]; linarith
    exact hbd.trans ((add_le_add (add_le_add h1 h2) h3).trans_eq (by ring))
  have hH_pos_of_trace : ∀ {X : Ω → EuclideanSpace ℝ κ},
      (H⁻¹ = 0 → X = 0) → MemLp X 2 P →
      0 < Real.sqrt (Matrix.trace (TauCeti.covMatrix (P.map X))) →
      0 < Matrix.spectralNorm H⁻¹ := fun hX0 hXm hpos ↦ by
    rcases eq_or_lt_of_le (Matrix.spectralNorm_nonneg H⁻¹) with h0 | hgt
    · exfalso
      rw [covMatrix_map_eq_zero_of_eq_zero hXm
        (hX0 ((Matrix.spectralNorm_eq_zero_iff H⁻¹).mp h0.symm)),
        Matrix.trace_zero, Real.sqrt_zero] at hpos
      exact lt_irrefl 0 hpos
    · exact hgt
  have hrem_eq : ∀ lam, (fun ω ↦ IF_lam lam ω - (s + lam * cosθ)⁻¹ • IF_lead ω) = IF_rem lam :=
    fun lam ↦ ridgeRepresenterIF_sub_lead_eq_rem P R a b D k₁ ψ lam β₀
  refine ⟨fun lam h0 hs ↦ ⟨(hCM lam h0 hs).1, (hden_b h0 hs).1,
      covMatrix_ridgeRepresenterIF_decomp D k₁ ψ lam β₀ hR_aem hR_bin hmom.1 hmom.2.1
        hmom.2.2.1 H⟩,
    ⟨C_rem, hC_rem_pos, fun lam h0 hs ↦ by rw [hrem_eq lam]; exact hC_rem lam h0 hs⟩,
    fun hτ_pos ↦ ?_, fun hτ_pos ↦ ?_, fun hτ₀_pos ↦ ?_⟩
  · have hlead_ne : ridgeLeadCoeff D k₁ r ≠ 0 := fun h0 ↦ by
      have hL0 : H_lead = 0 := funext fun ω ↦ WithLp.ofLp_injective 2 (funext fun j ↦ by
        have hvec : ridgeLeadIF P R a b D k₁ ψ β₀ ω = 0 := funext fun i ↦ by
          dsimp only [ridgeLeadIF]; rw [show rhsMatrix P R a ψ β₀ = r from rfl, h0]; simp
        change (H⁻¹ *ᵥ ridgeLeadIF P R a b D k₁ ψ β₀ ω) j = 0
        rw [hvec, Matrix.mulVec_zero]; rfl)
      have htr0 : τ = 0 := by
        dsimp [τ]; rw [covMatrix_map_eq_zero_of_eq_zero hHLead_mem hL0,
          Matrix.trace_zero, Real.sqrt_zero]
      exact lt_irrefl 0 (htr0 ▸ hτ_pos)
    exact ⟨hlead_ne, (ridgeLeadCoeff_eq_zero_iff hD k₁ r).not.mp hlead_ne⟩
  · have hH_pos := hH_pos_of_trace (fun h0 ↦ by ext ω j; simp [h0]) hHLead_mem hτ_pos
    set Mmax := max (2 * s₂ / (s₂ - s)) 2
    refine ⟨Matrix.spectralNorm H⁻¹ * C_rem * Mmax / τ,
      div_pos (mul_pos (mul_pos hH_pos hC_rem_pos) (lt_max_of_lt_right two_pos)) hτ_pos,
      fun n hn lam h0 hs ↦ ?_⟩
    have hden_pos := (hden_b h0 hs).1
    have hsd := sd_rel_diff_le H (inv_pos.mpr hden_pos) hden_pos hτ_pos
      (memLp_two_ridgeRepresenterIF lam β₀ hR_aem hR_bin hmom) hLead_mem
      (by rw [mul_inv_cancel₀ hden_pos.ne', one_mul]) hn
    have hden_eq : (s + lam * cosθ)⁻¹ * Real.sqrt (Matrix.trace (TauCeti.covMatrix (P.map H_lead)) /
        (n : ℝ)) = (s + lam * cosθ)⁻¹ * τ / Real.sqrt (n : ℝ) := by
      rw [Real.sqrt_div (trace_covMatrix_map_nonneg hHLead_mem), mul_div_assoc']
    have hrem' : (fun ω ↦ WithLp.toLp 2 (ridgeRepresenterIF P R a b ψ lam β₀ ω -
        (s + lam * cosθ)⁻¹ • ridgeLeadIF P R a b D k₁ ψ β₀ ω)) = IF_rem lam := hrem_eq lam
    rw [hden_eq, hrem'] at hsd
    have hscale := fixed_scale_rel_factor hs_pos hgap h0 hs hden_pos (hden_b h0 hs).2.2
    refine hsd.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left (hC_rem lam h0 hs) hden_pos.le).trans
        ((mul_le_mul_of_nonneg_left hscale hC_rem_pos.le).trans_eq' (by ring)))
      (Matrix.spectralNorm_nonneg _)) hτ_pos.le).trans_eq (by ring))
  · have hmem0 := memLp_two_ridgeRepresenterIF 0 β₀ hR_aem hR_bin hmom
    have hH_pos := hH_pos_of_trace (fun h0 ↦ by ext ω j; simp [h0])
      (eLpNorm_toLp_mulVec_le H⁻¹ hmem0).1 hτ₀_pos
    have hs2_pos : 0 < s₂ := lt_trans hs_pos hgap
    set C_d1 := (1 + Cq * Ca) * (CM * Matrix.spectralNorm r * Cb)
    set C_d2 := (Cdq * Ca) * (CM / s₂ * Matrix.spectralNorm r * Cb)
    set C_d3 := (Cdq * Ca) * (Matrix.spectralNorm r * Cb)
    set C_d4 := (Cdq * Ca) * Cψ
    set C_r0 := (1 + Cq * Ca) * (CM / s₂ * Matrix.spectralNorm r * Cb) + (1 + Cq * Ca) * Cψ
    have hCd1 : 0 ≤ C_d1 := by positivity
    have hCd2 : 0 ≤ C_d2 := by positivity
    have hCd3 : 0 ≤ C_d3 := by positivity
    have hCd4 : 0 ≤ C_d4 := by positivity
    have hCr0 : 0 ≤ C_r0 := by positivity
    have hnum_pos : 0 < 2 * C_d1 + 2 * C_d2 + s⁻¹ * C_d3 + 2 * C_d4 + |cosθ| * C_r0 + 1 := by
      positivity
    refine ⟨Matrix.spectralNorm H⁻¹ *
        (2 * C_d1 + 2 * C_d2 + s⁻¹ * C_d3 + 2 * C_d4 + |cosθ| * C_r0 + 1) / τ₀,
      div_pos (mul_pos hH_pos hnum_pos) hτ₀_pos, fun n hn lam h0 hs ↦ ?_⟩
    have hden_pos := (hden_b h0 hs).1
    have hsd2 := sd_rel_diff_le H (div_pos hs_pos hden_pos) hden_pos (mul_pos hs_pos hτ₀_pos)
      (memLp_two_ridgeRepresenterIF lam β₀ hR_aem hR_bin hmom) hmem0
      (by rw [show (s + lam * cosθ) * (s / (s + lam * cosθ)) * τ₀ = s * τ₀ by
        field_simp [hden_pos.ne']]) hn
    have hE0_le : Matrix.spectralNorm (M⁻¹ - (D.s k₁)⁻¹ • svdRankOne D k₁) ≤ CM / s₂ := by
      simpa [sub_zero, s, s₂, cosθ, k₁] using (hCM 0 le_rfl hs_pos).2.2.1
    have hEd_le : Matrix.spectralNorm (((M + lam • 1)⁻¹ - (s + lam * cosθ)⁻¹ • svdRankOne D k₁) -
        (M⁻¹ - (D.s k₁)⁻¹ • svdRankOne D k₁)) ≤ CM * (lam / s₂) := by
      simpa [zero_smul, add_zero, zero_mul, s, s₂, cosθ, k₁] using (hCM lam h0 hs).2.2.2
    have hIF_diff_b : (eLpNorm (fun ω ↦ WithLp.toLp 2 (ridgeRemIF P R a b D k₁ ψ lam β₀ ω -
        ridgeRemIF P R a b D k₁ ψ 0 β₀ ω)) 2 P).toReal ≤
        C_d1 * (lam / s₂) + C_d2 * (lam / s) + C_d3 * (lam / s) * (s + lam * cosθ)⁻¹ +
          C_d4 * (lam / s) :=
      (eLpNorm_two_ridgeRemIF_sub_zero_le_of_bounds hD k₁ β₀ hR_aem hR_bin haL hbL hψL
        le_rfl le_rfl le_rfl le_rfl (hqlam_ub h0 hs) (hqdiff_ub h0 hs) hEd_le hE0_le
        hden_pos).trans_eq (by dsimp only [C_d1, C_d2, C_d3, C_d4, s, s₂, cosθ, r]; ring)
    have hq0_le : ‖WithLp.toLp 2 (ridgeRepresenterWeight P R a b 0 -
        representerWeight P R a b)‖ ≤ 0 := by simp
    have hIF0_b : (eLpNorm (fun ω ↦ WithLp.toLp 2 (ridgeRemIF P R a b D k₁ ψ 0 β₀ ω)) 2 P).toReal ≤
        C_r0 :=
      (eLpNorm_two_ridgeRemIF_le_of_bounds hD k₁ (lam := 0) β₀ hR_aem hR_bin haL hbL hψL
        le_rfl le_rfl le_rfl le_rfl (hqlam_ub le_rfl hs_pos) hq0_le
        (by simpa [s, k₁] using hE0_le) (by simpa using hs_pos)).trans_eq
        (by dsimp only [C_r0, s, s₂, cosθ, r]; ring)
    have herr_b := (eLpNorm_two_ridgeIF_sub_zero_le D k₁ β₀ h0 hs_pos hden_pos
      (hRem_mem lam) (hRem_mem 0)).trans
      (add_le_add hIF_diff_b (mul_le_mul_of_nonneg_left hIF0_b (by positivity)))
    have hden_err := (mul_le_mul_of_nonneg_left herr_b hden_pos.le).trans
      (fixed_scale_zero_factor cosθ hs_pos hs2_pos h0 hden_pos (hden_b h0 hs).2.2
        hCd1 hCd2 hCd3 hCd4 hCr0)
    refine hsd2.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hden_err
      (Matrix.spectralNorm_nonneg H⁻¹)) (mul_pos hs_pos hτ₀_pos).le).trans_eq ?_)
    dsimp only [cosθ]; field_simp [hs_pos.ne', hτ₀_pos.ne']

end FixedMatrixScaling


end Papers.arxiv_2610_14695
