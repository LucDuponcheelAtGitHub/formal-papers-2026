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

public import Papers.arxiv_2610_14695.RepresenterFactorization
public import Papers.arxiv_2610_14695.RepresenterInfluence
public import Papers.arxiv_2610_14695.RidgeInfluenceScaling

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Probability.Independence.Integration

/-!
# Representer Influence Function Variance Order and Threshold Scaling

This module completes the relevance-order analysis in Section 5.3 (Theorem 5.1,
eq. (17) Order 2, eq. (19), `manuscript.tex:1247-1260, 1280-1293,
1339-1352`) and the leading asymptotic variance formula `σ₀² = κ / (n ρ²)` (Proposition 5.2)
of Michael Bücker's "The price of a weak shadow variable: inference under nonignorable missingness
as relevance vanishes" (`arXiv:2610.14695v3`):

- **Exact `ρ`-free influence decomposition (`representerIF_relevance_decomp`)**:
  under `relevanceSieve ρ S ν b₀ k`, splitting `IF(ω) = IF_base(ω) + (√(1 - ρ²) / ρ) IF_noise(ω)`
  into a `ρ`-free baseline term and a centered `ν`-linear noise term.
- **Mean-zero, orthogonality, and covariance decomposition
  (`covMatrix_representerIF_relevance_decomp`)**: proving `E[H⁻¹ IF_noise] = 0`,
  `cov(H⁻¹ IF_base, H⁻¹ IF_noise) = 0`, and
  `var(H⁻¹ IF) = var(H⁻¹ IF_base) + ((1 - ρ²) / ρ²) var(H⁻¹ IF_noise)`.
- **Standard deviation order `sd₀(n, ρ) ≍ n⁻¹ᐟ² / ρ` (`orders_representerIF_sd`)**:
  exact variance formula `sd₀(n, ρ)² = (V_base + ((1 - ρ²) / ρ²) κ_var) / n`, two-sided
  `O(n⁻¹ᐟ² / ρ)` bounds, and small-relevance limit `ρ² tr(var(H⁻¹ IF)) → κ_var` as `ρ → 0⁺`.
- **Relevance cancellation in the bias-to-SD ratio (`bias_div_sd_threshold`)**:
  combining `orders_popEstimatingFn` and `orders_representerIF_sd` to obtain
  `‖G_λ(β₀)‖ / sd₀(n, ρ) ≍ λ n¹ᐟ²` uniformly over `ρ ∈ (0, ρ₀]` and `0 ≤ λ ≤ c₀ ρ`.

All theorems are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2610_14695

open Filter Matrix MeasureTheory ProbabilityTheory Real Set
open scoped Topology ProbabilityTheory ENNReal

/-! ### 1. Exact `ρ`-Free Influence Function Decomposition -/

section InfluenceDecomposition

/-- Baseline `ρ`-free component `IF_base` of the representer influence function under the
continuous relevance parametrization (Theorem 5.1). -/
@[expose] noncomputable def representerIFBase {Ω κ B : Type*} {d₁ d₂ : ℕ} [MeasurableSpace Ω]
    (P : Measure Ω) (R : Ω → ℝ) (a : Ω → Fin d₁ ⊕ Fin d₂ → ℝ)
    (b₀ : Ω → Fin d₁ → ℝ) (k : Ω → Fin d₂ → ℝ) (S : Ω → ℝ)
    (ψ : Ω → B → κ → ℝ) (β₀ : B) (ω : Ω) (j : κ) : ℝ :=
  let M_tilde := tildeDesignMatrix P R a b₀ k S
  let q_tilde := M_tilde⁻¹ᵀ *ᵥ tildeMissingSieveMean P R b₀ k S
  let C_tilde := M_tilde⁻¹ * rhsMatrix P R a ψ β₀
  let δ_tilde₀ := C_tildeᵀ *ᵥ Sum.elim (b₀ ω) (fun r ↦ S ω * k ω r)
  R ω * ψ ω β₀ j + (1 - R ω) * δ_tilde₀ j +
    R ω * (ψ ω β₀ j - δ_tilde₀ j) * (a ω ⬝ᵥ q_tilde)

/-- Definitional expansion of `representerIFBase`. -/
theorem representerIFBase_def {Ω κ B : Type*} {d₁ d₂ : ℕ} [MeasurableSpace Ω]
    (P : Measure Ω) (R : Ω → ℝ) (a : Ω → Fin d₁ ⊕ Fin d₂ → ℝ)
    (b₀ : Ω → Fin d₁ → ℝ) (k : Ω → Fin d₂ → ℝ) (S : Ω → ℝ)
    (ψ : Ω → B → κ → ℝ) (β₀ : B) :
    representerIFBase P R a b₀ k S ψ β₀ = fun ω j ↦
      let M_tilde := tildeDesignMatrix P R a b₀ k S
      let q_tilde := M_tilde⁻¹ᵀ *ᵥ tildeMissingSieveMean P R b₀ k S
      let C_tilde := M_tilde⁻¹ * rhsMatrix P R a ψ β₀
      let δ_tilde₀ := C_tildeᵀ *ᵥ Sum.elim (b₀ ω) (fun r ↦ S ω * k ω r)
      R ω * ψ ω β₀ j + (1 - R ω) * δ_tilde₀ j +
        R ω * (ψ ω β₀ j - δ_tilde₀ j) * (a ω ⬝ᵥ q_tilde) := rfl

/-- Pointwise evaluation of `representerIFBase`. -/
@[simp, grind =]
theorem representerIFBase_apply {Ω κ B : Type*} {d₁ d₂ : ℕ} [MeasurableSpace Ω]
    (P : Measure Ω) (R : Ω → ℝ) (a : Ω → Fin d₁ ⊕ Fin d₂ → ℝ)
    (b₀ : Ω → Fin d₁ → ℝ) (k : Ω → Fin d₂ → ℝ) (S : Ω → ℝ)
    (ψ : Ω → B → κ → ℝ) (β₀ : B) (ω : Ω) (j : κ) :
    representerIFBase P R a b₀ k S ψ β₀ ω j =
      let M_tilde := tildeDesignMatrix P R a b₀ k S
      let q_tilde := M_tilde⁻¹ᵀ *ᵥ tildeMissingSieveMean P R b₀ k S
      let C_tilde := M_tilde⁻¹ * rhsMatrix P R a ψ β₀
      let δ_tilde₀ := C_tildeᵀ *ᵥ Sum.elim (b₀ ω) (fun r ↦ S ω * k ω r)
      R ω * ψ ω β₀ j + (1 - R ω) * δ_tilde₀ j +
        R ω * (ψ ω β₀ j - δ_tilde₀ j) * (a ω ⬝ᵥ q_tilde) := rfl

/-- Centered `ν`-linear noise component `IF_noise` in
`IF = IF_base + (√(1 - ρ²) / ρ) IF_noise` (Theorem 5.1). -/
@[expose] noncomputable def representerIFNoise {Ω κ B : Type*} {d₁ d₂ : ℕ} [MeasurableSpace Ω]
    (P : Measure Ω) (R : Ω → ℝ) (a : Ω → Fin d₁ ⊕ Fin d₂ → ℝ)
    (b₀ : Ω → Fin d₁ → ℝ) (k : Ω → Fin d₂ → ℝ) (S ν : Ω → ℝ)
    (ψ : Ω → B → κ → ℝ) (β₀ : B) (ω : Ω) (j : κ) : ℝ :=
  let M_tilde := tildeDesignMatrix P R a b₀ k S
  let q_tilde := M_tilde⁻¹ᵀ *ᵥ tildeMissingSieveMean P R b₀ k S
  let C_tilde := M_tilde⁻¹ * rhsMatrix P R a ψ β₀
  let C₂ : Matrix (Fin d₂) κ ℝ := Matrix.of fun r l ↦ C_tilde (Sum.inr r) l
  ((1 - R ω) - R ω * (a ω ⬝ᵥ q_tilde)) * (C₂ᵀ *ᵥ (fun r ↦ ν ω * k ω r)) j

/-- Definitional expansion of `representerIFNoise`. -/
theorem representerIFNoise_def {Ω κ B : Type*} {d₁ d₂ : ℕ} [MeasurableSpace Ω]
    (P : Measure Ω) (R : Ω → ℝ) (a : Ω → Fin d₁ ⊕ Fin d₂ → ℝ)
    (b₀ : Ω → Fin d₁ → ℝ) (k : Ω → Fin d₂ → ℝ) (S ν : Ω → ℝ)
    (ψ : Ω → B → κ → ℝ) (β₀ : B) :
    representerIFNoise P R a b₀ k S ν ψ β₀ = fun ω j ↦
      let M_tilde := tildeDesignMatrix P R a b₀ k S
      let q_tilde := M_tilde⁻¹ᵀ *ᵥ tildeMissingSieveMean P R b₀ k S
      let C_tilde := M_tilde⁻¹ * rhsMatrix P R a ψ β₀
      let C₂ : Matrix (Fin d₂) κ ℝ := Matrix.of fun r l ↦ C_tilde (Sum.inr r) l
      ((1 - R ω) - R ω * (a ω ⬝ᵥ q_tilde)) * (C₂ᵀ *ᵥ (fun r ↦ ν ω * k ω r)) j := rfl

/-- Pointwise evaluation of `representerIFNoise`. -/
@[simp, grind =]
theorem representerIFNoise_apply {Ω κ B : Type*} {d₁ d₂ : ℕ} [MeasurableSpace Ω]
    (P : Measure Ω) (R : Ω → ℝ) (a : Ω → Fin d₁ ⊕ Fin d₂ → ℝ)
    (b₀ : Ω → Fin d₁ → ℝ) (k : Ω → Fin d₂ → ℝ) (S ν : Ω → ℝ)
    (ψ : Ω → B → κ → ℝ) (β₀ : B) (ω : Ω) (j : κ) :
    representerIFNoise P R a b₀ k S ν ψ β₀ ω j =
      let M_tilde := tildeDesignMatrix P R a b₀ k S
      let q_tilde := M_tilde⁻¹ᵀ *ᵥ tildeMissingSieveMean P R b₀ k S
      let C_tilde := M_tilde⁻¹ * rhsMatrix P R a ψ β₀
      let C₂ : Matrix (Fin d₂) κ ℝ := Matrix.of fun r l ↦ C_tilde (Sum.inr r) l
      ((1 - R ω) - R ω * (a ω ⬝ᵥ q_tilde)) * (C₂ᵀ *ᵥ (fun r ↦ ν ω * k ω r)) j := rfl

/-- **Exact pointwise decomposition of the representer influence function**
(Theorem 5.1, `manuscript.tex:1280-1293`): for `ρ ≠ 0`,
`representerIF ... ω j =
  representerIFBase ... ω j + (√(1 - ρ²) / ρ) * representerIFNoise ... ω j`. -/
theorem representerIF_relevance_decomp {Ω κ B : Type*} {d₁ d₂ : ℕ} [MeasurableSpace Ω]
    {P : Measure Ω} {ρ : ℝ} (hρ : ρ ≠ 0) {R S ν : Ω → ℝ}
    {a : Ω → Fin d₁ ⊕ Fin d₂ → ℝ} {b₀ : Ω → Fin d₁ → ℝ} {k : Ω → Fin d₂ → ℝ}
    {ψ : Ω → B → κ → ℝ} {β₀ : B}
    (hM_eq : designMatrix P R a (relevanceSieve ρ S ν b₀ k) =
      tildeDesignMatrix P R a b₀ k S * relevanceScaleMatrix d₁ d₂ ρ)
    (hv_eq : missingSieveMean P R (relevanceSieve ρ S ν b₀ k) =
      relevanceScaleMatrix d₁ d₂ ρ *ᵥ tildeMissingSieveMean P R b₀ k S)
    (hMt : IsUnit (tildeDesignMatrix P R a b₀ k S)) (ω : Ω) (j : κ) :
    representerIF P R a (relevanceSieve ρ S ν b₀ k) ψ β₀ ω j =
      representerIFBase P R a b₀ k S ψ β₀ ω j +
        (Real.sqrt (1 - ρ ^ 2) / ρ) *
          representerIFNoise P R a b₀ k S ν ψ β₀ ω j := by
  let M_tilde := tildeDesignMatrix P R a b₀ k S
  let q_tilde := M_tilde⁻¹ᵀ *ᵥ tildeMissingSieveMean P R b₀ k S
  let C_tilde := M_tilde⁻¹ * rhsMatrix P R a ψ β₀
  let C₂ : Matrix (Fin d₂) κ ℝ := Matrix.of fun r l ↦ C_tilde (Sum.inr r) l
  have hq : representerWeight P R a (relevanceSieve ρ S ν b₀ k) = q_tilde :=
    representerWeight_eq_free_of_rho hρ hM_eq hv_eq
  have hΘ : representerCoeff P R a (relevanceSieve ρ S ν b₀ k) ψ β₀ =
      relevanceScaleMatrix d₁ d₂ ρ⁻¹ * C_tilde := by
    rw [(representerCoeff_eq_inv_relevanceScaleMatrix_mul hρ β₀ hM_eq hMt).2,
      inv_relevanceScaleMatrix d₁ d₂ hρ, Matrix.mul_assoc]
  have hδ : ((representerCoeff P R a (relevanceSieve ρ S ν b₀ k) ψ β₀)ᵀ *ᵥ
      relevanceSieve ρ S ν b₀ k ω) j =
      (C_tildeᵀ *ᵥ Sum.elim (b₀ ω) (fun r ↦ S ω * k ω r)) j +
        (Real.sqrt (1 - ρ ^ 2) / ρ) * (C₂ᵀ *ᵥ (fun r ↦ ν ω * k ω r)) j := by
    simp only [hΘ, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
      relevanceScaleMatrix_mul_inl, relevanceScaleMatrix_mul_inr, relevanceSieve_inl,
      relevanceSieve_inr, relevanceParam_apply, Sum.elim_inl, Sum.elim_inr, C₂, Matrix.of_apply]
    rw [add_assoc, Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hinv : ρ⁻¹ * ρ = 1 := inv_mul_cancel₀ hρ
    calc ρ⁻¹ * C_tilde (Sum.inr r) j * ((ρ * S ω + Real.sqrt (1 - ρ ^ 2) * ν ω) * k ω r)
        = (ρ⁻¹ * ρ) * (C_tilde (Sum.inr r) j * (S ω * k ω r)) +
            (Real.sqrt (1 - ρ ^ 2) * ρ⁻¹) * (C_tilde (Sum.inr r) j * (ν ω * k ω r)) := by ring
      _ = C_tilde (Sum.inr r) j * (S ω * k ω r) +
            Real.sqrt (1 - ρ ^ 2) / ρ * (C_tilde (Sum.inr r) j * (ν ω * k ω r)) := by
          rw [hinv, one_mul, div_eq_mul_inv]
  rw [representerIF_apply, representerIFVec_apply, hq, hδ, representerIFBase_apply,
    representerIFNoise_apply]
  dsimp only [M_tilde, q_tilde, C_tilde, C₂]
  ring

end InfluenceDecomposition

/-! ### 2. `L²`-Membership, Orthogonality, and Covariance Decomposition -/

section CovarianceDecomposition

private lemma memLp_comp_pi_local {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {f : Ω → ι → ℝ} {p : ℝ≥0∞} (hf : MemLp f p P) (i : ι) :
    MemLp (fun ω ↦ f ω i) p P :=
  hf.mono ((measurable_pi_apply i).comp_aemeasurable hf.aemeasurable).aestronglyMeasurable
    (ae_of_all P fun ω ↦ norm_le_pi_norm (f ω) i)

private lemma memLp_two_mul_four_local {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 4 P) (hg : MemLp g 4 P) : MemLp (fun ω ↦ f ω * g ω) 2 P :=
  have : ENNReal.HolderTriple 4 4 2 := ⟨by
    rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp),
      ENNReal.toReal_add (by simp) (by simp)]
    norm_num⟩
  hf.mul hg

private lemma memLp_mul_bin_local {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℝ≥0∞}
    {B f : Ω → ℝ} (hB_aem : AEMeasurable B P) (hB_bin : ∀ᵐ ω ∂P, B ω = 0 ∨ B ω = 1)
    (hf : MemLp f p P) : MemLp (fun ω ↦ B ω * f ω) p P :=
  hf.mono (hB_aem.aestronglyMeasurable.mul hf.aemeasurable.aestronglyMeasurable)
    (hB_bin.mono fun ω hω ↦ by rcases hω with h | h <;> simp [h])

private lemma memLp_four_linear_comb_local {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {b : Ω → ι → ℝ} (hb : MemLp b 4 P) (c : ι → ℝ) :
    MemLp (fun ω ↦ ∑ i : ι, c i * b ω i) 4 P :=
  (memLp_finsetSum Finset.univ fun i _ ↦ (memLp_comp_pi_local hb i).const_mul (c i)).ae_eq
    (Eventually.of_forall fun ω ↦ by simp)

private lemma memLp_two_linear_residual_mulVec {Ω ι₁ ι₂ κ : Type*} [MeasurableSpace Ω]
    [Fintype ι₁] [Fintype ι₂] [Fintype κ] {P : Measure Ω} [IsFiniteMeasure P]
    {R : Ω → ℝ} {a : Ω → ι₁ → ℝ} {w : Ω → ι₂ → ℝ} (q : ι₁ → ℝ) (A : Matrix ι₂ κ ℝ)
    (hR_aem : AEMeasurable R P) (hR_bin : ∀ᵐ ω ∂P, R ω = 0 ∨ R ω = 1)
    (ha : MemLp a 4 P) (hw : MemLp w 4 P) :
    MemLp (fun ω ↦ WithLp.toLp 2 (fun j : κ ↦
      ((1 - R ω) - R ω * (a ω ⬝ᵥ q)) * (Aᵀ *ᵥ w ω) j)) 2 P := by
  refine MemLp.of_eval_piLp fun j ↦ ?_
  have h1R_aem : AEMeasurable (fun ω ↦ 1 - R ω) P := aemeasurable_const.sub hR_aem
  have h1R_bin : ∀ᵐ ω ∂P, 1 - R ω = 0 ∨ 1 - R ω = 1 :=
    hR_bin.mono fun ω hω ↦ by rcases hω with h | h <;> simp [h]
  have haq4 : MemLp (fun ω ↦ a ω ⬝ᵥ q) 4 P := by
    simpa [dotProduct, mul_comm] using memLp_four_linear_comb_local ha q
  have hAw4 : MemLp (fun ω ↦ (Aᵀ *ᵥ w ω) j) 4 P := by
    simpa [Matrix.mulVec, dotProduct] using memLp_four_linear_comb_local hw (fun i ↦ A i j)
  have h1 : MemLp (fun ω ↦ (1 - R ω) * (Aᵀ *ᵥ w ω) j) 2 P :=
    memLp_mul_bin_local h1R_aem h1R_bin (hAw4.mono_exponent (by norm_num))
  have h2 : MemLp (fun ω ↦ R ω * ((a ω ⬝ᵥ q) * (Aᵀ *ᵥ w ω) j)) 2 P :=
    memLp_mul_bin_local hR_aem hR_bin (memLp_two_mul_four_local haq4 hAw4)
  refine (h1.sub h2).ae_eq (Eventually.of_forall fun ω ↦ ?_)
  simp only [Pi.sub_apply]
  ring

/-- `L²`-membership of `representerIFBase` under fourth-moment bounds on `a`, `b₀`, `S * k`, and
`ψ(β₀)`. -/
theorem memLp_two_representerIFBase {Ω κ B : Type*} {d₁ d₂ : ℕ} [MeasurableSpace Ω]
    [Fintype κ] {P : Measure Ω} [IsFiniteMeasure P] {R S : Ω → ℝ}
    {a : Ω → Fin d₁ ⊕ Fin d₂ → ℝ} {b₀ : Ω → Fin d₁ → ℝ} {k : Ω → Fin d₂ → ℝ}
    {ψ : Ω → B → κ → ℝ} (β₀ : B)
    (hR_aem : AEMeasurable R P) (hR_bin : ∀ᵐ ω ∂P, R ω = 0 ∨ R ω = 1)
    (ha : MemLp a 4 P) (hb₀ : MemLp b₀ 4 P)
    (hSk : MemLp (fun ω r ↦ S ω * k ω r) 4 P)
    (hψ : MemLp (fun ω ↦ ψ ω β₀) 4 P) :
    MemLp (fun ω ↦ WithLp.toLp 2 (representerIFBase P R a b₀ k S ψ β₀ ω)) 2 P := by
  have hb_tilde : MemLp (fun ω ↦ Sum.elim (b₀ ω) (fun r ↦ S ω * k ω r)) 4 P :=
    memLp_pi_iff.mpr fun p ↦ by
      rcases p with i | r
      · exact memLp_comp_pi_local hb₀ i
      · exact memLp_comp_pi_local hSk r
  let C_tilde := (tildeDesignMatrix P R a b₀ k S)⁻¹ * rhsMatrix P R a ψ β₀
  let q_tilde := (tildeDesignMatrix P R a b₀ k S)⁻¹ᵀ *ᵥ tildeMissingSieveMean P R b₀ k S
  have heq : (fun ω ↦ WithLp.toLp 2 (representerIFBase P R a b₀ k S ψ β₀ ω)) =
      fun ω ↦ WithLp.toLp 2 (representerIFVec R a
        (fun ω' ↦ Sum.elim (b₀ ω') (fun r ↦ S ω' * k ω' r))
        (fun ω' ↦ ψ ω' β₀) C_tilde q_tilde ω) := by
    ext ω j
    simp only [representerIFBase_apply, representerIFVec_apply]
    dsimp only [C_tilde, q_tilde]
  rw [heq]
  exact memLp_two_representerIFVec C_tilde q_tilde hR_aem hR_bin ha hb_tilde hψ

/-- `L²`-membership of `representerIFNoise` under fourth-moment bounds on `a` and `ν * k`. -/
theorem memLp_two_representerIFNoise {Ω κ B : Type*} {d₁ d₂ : ℕ} [MeasurableSpace Ω]
    [Fintype κ] {P : Measure Ω} [IsFiniteMeasure P] {R S ν : Ω → ℝ}
    {a : Ω → Fin d₁ ⊕ Fin d₂ → ℝ} {b₀ : Ω → Fin d₁ → ℝ} {k : Ω → Fin d₂ → ℝ}
    {ψ : Ω → B → κ → ℝ} (β₀ : B)
    (hR_aem : AEMeasurable R P) (hR_bin : ∀ᵐ ω ∂P, R ω = 0 ∨ R ω = 1)
    (ha : MemLp a 4 P) (hνk : MemLp (fun ω r ↦ ν ω * k ω r) 4 P) :
    MemLp (fun ω ↦ WithLp.toLp 2 (representerIFNoise P R a b₀ k S ν ψ β₀ ω)) 2 P := by
  let M_tilde := tildeDesignMatrix P R a b₀ k S
  let q_tilde := M_tilde⁻¹ᵀ *ᵥ tildeMissingSieveMean P R b₀ k S
  let C_tilde := M_tilde⁻¹ * rhsMatrix P R a ψ β₀
  let C₂ : Matrix (Fin d₂) κ ℝ := Matrix.of fun (r : Fin d₂) (l : κ) ↦ C_tilde (Sum.inr r) l
  have heq : (fun ω ↦ WithLp.toLp 2 (representerIFNoise P R a b₀ k S ν ψ β₀ ω)) =
      fun ω ↦ WithLp.toLp 2 (fun j : κ ↦
        ((1 - R ω) - R ω * (a ω ⬝ᵥ q_tilde)) *
        (C₂ᵀ *ᵥ (fun ω' r ↦ ν ω' * k ω' r) ω) j) := by
    ext ω j
    simp only [representerIFNoise_apply]
    dsimp only [M_tilde, q_tilde, C_tilde, C₂]
  rw [heq]
  exact memLp_two_linear_residual_mulVec q_tilde C₂ hR_aem hR_bin ha hνk

private lemma relevance_factorization_of_moments {Ω κ B : Type*} {d₁ d₂ : ℕ}
    [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {R S ν : Ω → ℝ}
    {a : Ω → Fin d₁ ⊕ Fin d₂ → ℝ} {b₀ : Ω → Fin d₁ → ℝ} {k : Ω → Fin d₂ → ℝ}
    {ψ : Ω → B → κ → ℝ} {β₀ : B}
    (hR_aem : AEMeasurable R P) (hR_bin : ∀ᵐ ω ∂P, R ω = 0 ∨ R ω = 1)
    (ha : MemLp a 4 P) (hk : MemLp k 4 P)
    (hSk : MemLp (fun ω r ↦ S ω * k ω r) 4 P)
    (hν_indep : ν ⟂ᵢ[P] (fun ω ↦ (R ω, a ω, b₀ ω, k ω, S ω, ψ ω β₀)))
    (hν_int : Integrable ν P) (hν_mean : ∫ ω, ν ω ∂P = 0) (ρ : ℝ) :
    designMatrix P R a (relevanceSieve ρ S ν b₀ k) =
      tildeDesignMatrix P R a b₀ k S * relevanceScaleMatrix d₁ d₂ ρ ∧
    missingSieveMean P R (relevanceSieve ρ S ν b₀ k) =
      relevanceScaleMatrix d₁ d₂ ρ *ᵥ tildeMissingSieveMean P R b₀ k S := by
  have h1R_aem : AEMeasurable (fun ω ↦ 1 - R ω) P := aemeasurable_const.sub hR_aem
  have h1R_bin : ∀ᵐ ω ∂P, 1 - R ω = 0 ∨ 1 - R ω = 1 :=
    hR_bin.mono fun ω hω ↦ by rcases hω with h | h <;> simp [h]
  have hRak_indep : ν ⟂ᵢ[P] (fun ω ↦ (R ω, a ω, k ω)) :=
    hν_indep.comp measurable_id
      (measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.snd.fst))
  have hRk_indep : ν ⟂ᵢ[P] (fun ω ↦ (R ω, k ω)) :=
    hν_indep.comp measurable_id (measurable_fst.prodMk measurable_snd.snd.snd.fst)
  refine ⟨designMatrix_eq_tildeDesignMatrix_mul ρ hRak_indep hν_int hν_mean
    (fun i j ↦ ?_) (fun i j ↦ ?_),
    missingSieveMean_eq_relevanceScaleMatrix_mulVec ρ hRk_indep hν_int hν_mean
      (fun j ↦ ?_) (fun j ↦ ?_)⟩
  · refine (memLp_mul_bin_local hR_aem hR_bin
      (memLp_two_mul_four_local (memLp_comp_pi_local ha i) (memLp_comp_pi_local hk j))).integrable
      one_le_two |>.congr (Eventually.of_forall fun ω ↦ by ring)
  · refine (memLp_mul_bin_local hR_aem hR_bin
      (memLp_two_mul_four_local (memLp_comp_pi_local ha i) (memLp_comp_pi_local hSk j))).integrable
      one_le_two |>.congr (Eventually.of_forall fun ω ↦ by ring)
  · exact (memLp_mul_bin_local h1R_aem h1R_bin
      ((memLp_comp_pi_local hk j).mono_exponent (by norm_num))).integrable one_le_two
  · exact (memLp_mul_bin_local h1R_aem h1R_bin
      ((memLp_comp_pi_local hSk j).mono_exponent (by norm_num))).integrable one_le_two

private noncomputable def noiseUnitFactor {Ω κ B : Type*} {d₁ d₂ : ℕ}
    [MeasurableSpace Ω] [Fintype κ] [DecidableEq κ] (P : Measure Ω) (R : Ω → ℝ)
    (a : Ω → Fin d₁ ⊕ Fin d₂ → ℝ) (b₀ : Ω → Fin d₁ → ℝ) (k : Ω → Fin d₂ → ℝ)
    (S : Ω → ℝ) (ψ : Ω → B → κ → ℝ) (β₀ : B) (H : Matrix κ κ ℝ) (ω : Ω) : κ → ℝ :=
  let M_tilde := tildeDesignMatrix P R a b₀ k S
  let q_tilde := M_tilde⁻¹ᵀ *ᵥ tildeMissingSieveMean P R b₀ k S
  let C_tilde := M_tilde⁻¹ * rhsMatrix P R a ψ β₀
  let C₂ : Matrix (Fin d₂) κ ℝ := Matrix.of fun r l ↦ C_tilde (Sum.inr r) l
  H⁻¹ *ᵥ fun l ↦ ((1 - R ω) - R ω * (a ω ⬝ᵥ q_tilde)) * (C₂ᵀ *ᵥ k ω) l

private lemma mulVec_representerIFNoise_eq_mul_noiseUnitFactor {Ω κ B : Type*} {d₁ d₂ : ℕ}
    [MeasurableSpace Ω] [Fintype κ] [DecidableEq κ] (P : Measure Ω) (R : Ω → ℝ)
    (a : Ω → Fin d₁ ⊕ Fin d₂ → ℝ) (b₀ : Ω → Fin d₁ → ℝ) (k : Ω → Fin d₂ → ℝ)
    (S ν : Ω → ℝ) (ψ : Ω → B → κ → ℝ) (β₀ : B) (H : Matrix κ κ ℝ) (ω : Ω) (j : κ) :
    (H⁻¹ *ᵥ representerIFNoise P R a b₀ k S ν ψ β₀ ω) j =
      ν ω * noiseUnitFactor P R a b₀ k S ψ β₀ H ω j := by
  let M_tilde := tildeDesignMatrix P R a b₀ k S
  let q_tilde := M_tilde⁻¹ᵀ *ᵥ tildeMissingSieveMean P R b₀ k S
  let C_tilde := M_tilde⁻¹ * rhsMatrix P R a ψ β₀
  let C₂ : Matrix (Fin d₂) κ ℝ := Matrix.of fun r l ↦ C_tilde (Sum.inr r) l
  have hvec : representerIFNoise P R a b₀ k S ν ψ β₀ ω =
      ν ω • fun l ↦ ((1 - R ω) - R ω * (a ω ⬝ᵥ q_tilde)) * (C₂ᵀ *ᵥ k ω) l := by
    ext l
    simp only [representerIFNoise_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
      Matrix.transpose_apply]
    rw [show (fun r ↦ ν ω * k ω r) = ν ω • k ω from rfl, dotProduct_smul, smul_eq_mul]
    dsimp only [M_tilde, q_tilde, C_tilde, C₂]
    ring
  dsimp only [noiseUnitFactor]
  rw [hvec, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]

private lemma memLp_two_noiseUnitFactor {Ω κ B : Type*} {d₁ d₂ : ℕ} [MeasurableSpace Ω]
    [Fintype κ] [DecidableEq κ] {P : Measure Ω} [IsFiniteMeasure P] {R S : Ω → ℝ}
    {a : Ω → Fin d₁ ⊕ Fin d₂ → ℝ} {b₀ : Ω → Fin d₁ → ℝ} {k : Ω → Fin d₂ → ℝ}
    {ψ : Ω → B → κ → ℝ} (β₀ : B) (H : Matrix κ κ ℝ)
    (hR_aem : AEMeasurable R P) (hR_bin : ∀ᵐ ω ∂P, R ω = 0 ∨ R ω = 1)
    (ha : MemLp a 4 P) (hk : MemLp k 4 P) (j : κ) :
    MemLp (fun ω ↦ noiseUnitFactor P R a b₀ k S ψ β₀ H ω j) 2 P := by
  let M_tilde := tildeDesignMatrix P R a b₀ k S
  let q_tilde := M_tilde⁻¹ᵀ *ᵥ tildeMissingSieveMean P R b₀ k S
  let C_tilde := M_tilde⁻¹ * rhsMatrix P R a ψ β₀
  let C₂ : Matrix (Fin d₂) κ ℝ := Matrix.of fun (r : Fin d₂) (l : κ) ↦ C_tilde (Sum.inr r) l
  have hvec : (fun ω ↦ WithLp.toLp 2 (noiseUnitFactor P R a b₀ k S ψ β₀ H ω)) =
      fun ω ↦ WithLp.toLp 2 (H⁻¹ *ᵥ (fun l ↦
        ((1 - R ω) - R ω * (a ω ⬝ᵥ q_tilde)) * (C₂ᵀ *ᵥ k ω) l)) := by
    ext ω l
    dsimp only [noiseUnitFactor, M_tilde, q_tilde, C_tilde, C₂]
  have hm := (eLpNorm_toLp_mulVec_le H⁻¹
    (memLp_two_linear_residual_mulVec q_tilde C₂ hR_aem hR_bin ha hk)).1
  rw [← hvec] at hm
  have hcomp := hm.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj j)
  simpa only [EuclideanSpace.coe_proj] using hcomp

private lemma measurable_noiseUnitFactor_coord {κ B : Type*} {d₁ d₂ : ℕ}
    [Fintype κ] [DecidableEq κ] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (R : Ω → ℝ)
    (a : Ω → Fin d₁ ⊕ Fin d₂ → ℝ) (b₀ : Ω → Fin d₁ → ℝ) (k : Ω → Fin d₂ → ℝ)
    (S : Ω → ℝ) (ψ : Ω → B → κ → ℝ) (β₀ : B) (H : Matrix κ κ ℝ) (j : κ) :
    ∃ φ : ℝ × (Fin d₁ ⊕ Fin d₂ → ℝ) × (Fin d₁ → ℝ) × (Fin d₂ → ℝ) × ℝ × (κ → ℝ) → ℝ,
      Measurable φ ∧
      ∀ ω, noiseUnitFactor P R a b₀ k S ψ β₀ H ω j =
        φ (R ω, a ω, b₀ ω, k ω, S ω, ψ ω β₀) := by
  let M_tilde := tildeDesignMatrix P R a b₀ k S
  let q_tilde := M_tilde⁻¹ᵀ *ᵥ tildeMissingSieveMean P R b₀ k S
  let C_tilde := M_tilde⁻¹ * rhsMatrix P R a ψ β₀
  let C₂ : Matrix (Fin d₂) κ ℝ := Matrix.of fun r l ↦ C_tilde (Sum.inr r) l
  refine ⟨fun p ↦ (H⁻¹ *ᵥ fun l ↦
      ((1 - p.1) - p.1 * (p.2.1 ⬝ᵥ q_tilde)) * (C₂ᵀ *ᵥ p.2.2.2.1) l) j, ?_, fun _ ↦ rfl⟩
  dsimp only [Matrix.mulVec, dotProduct]
  fun_prop

/-- **Zero expectation of `H⁻¹ *ᵥ IF_noise`** (Theorem 5.1): since `ν` is centered and
independent of `(R, a, b₀, k, S, ψ(β₀))`, `E[H⁻¹ *ᵥ representerIFNoise] = 0`. -/
theorem integral_mulVec_representerIFNoise_eq_zero {Ω κ B : Type*} {d₁ d₂ : ℕ}
    [MeasurableSpace Ω] [Fintype κ] [DecidableEq κ] {P : Measure Ω} [IsProbabilityMeasure P]
    {R S ν : Ω → ℝ} {a : Ω → Fin d₁ ⊕ Fin d₂ → ℝ} {b₀ : Ω → Fin d₁ → ℝ}
    {k : Ω → Fin d₂ → ℝ} {ψ : Ω → B → κ → ℝ} {β₀ : B}
    (hR_aem : AEMeasurable R P) (hR_bin : ∀ᵐ ω ∂P, R ω = 0 ∨ R ω = 1)
    (ha : MemLp a 4 P) (hk : MemLp k 4 P)
    (hν_indep : ν ⟂ᵢ[P] (fun ω ↦ (R ω, a ω, b₀ ω, k ω, S ω, ψ ω β₀)))
    (hν_int : Integrable ν P) (hν_mean : ∫ ω, ν ω ∂P = 0)
    (H : Matrix κ κ ℝ) (j : κ) :
    ∫ ω, (H⁻¹ *ᵥ representerIFNoise P R a b₀ k S ν ψ β₀ ω) j ∂P = 0 := by
  obtain ⟨φ, hφ_meas, hφ_eq⟩ := measurable_noiseUnitFactor_coord P R a b₀ k S ψ β₀ H j
  have hg_int : Integrable (fun ω ↦ φ (R ω, a ω, b₀ ω, k ω, S ω, ψ ω β₀)) P :=
    ((memLp_two_noiseUnitFactor (S := S) (b₀ := b₀) (ψ := ψ) β₀ H
      hR_aem hR_bin ha hk j).integrable one_le_two).congr (Eventually.of_forall hφ_eq)
  have heq : (fun ω ↦ (H⁻¹ *ᵥ representerIFNoise P R a b₀ k S ν ψ β₀ ω) j) =
      fun ω ↦ ν ω * φ (R ω, a ω, b₀ ω, k ω, S ω, ψ ω β₀) := by
    ext ω
    rw [mulVec_representerIFNoise_eq_mul_noiseUnitFactor, hφ_eq]
  rw [heq]
  exact (integral_relevanceNoise_mul_eq_zero hν_indep hν_int hν_mean hφ_meas hg_int).2

/-- **Exact orthogonality between `H⁻¹ *ᵥ IF_base` and `H⁻¹ *ᵥ IF_noise`** (Theorem 5.1):
every entry `(i, j)` of their cross-covariance vanishes. -/
theorem cov_mulVec_representerIFBase_representerIFNoise_eq_zero {Ω κ B : Type*} {d₁ d₂ : ℕ}
    [MeasurableSpace Ω] [Fintype κ] [DecidableEq κ] {P : Measure Ω} [IsProbabilityMeasure P]
    {R S ν : Ω → ℝ} {a : Ω → Fin d₁ ⊕ Fin d₂ → ℝ} {b₀ : Ω → Fin d₁ → ℝ}
    {k : Ω → Fin d₂ → ℝ} {ψ : Ω → B → κ → ℝ} {β₀ : B}
    (hR_aem : AEMeasurable R P) (hR_bin : ∀ᵐ ω ∂P, R ω = 0 ∨ R ω = 1)
    (ha : MemLp a 4 P) (hb₀ : MemLp b₀ 4 P) (hk : MemLp k 4 P)
    (hSk : MemLp (fun ω r ↦ S ω * k ω r) 4 P) (hψ : MemLp (fun ω ↦ ψ ω β₀) 4 P)
    (hν_indep : ν ⟂ᵢ[P] (fun ω ↦ (R ω, a ω, b₀ ω, k ω, S ω, ψ ω β₀)))
    (hν_int : Integrable ν P) (hν_mean : ∫ ω, ν ω ∂P = 0)
    (H : Matrix κ κ ℝ) (i j : κ) :
    cov[fun ω ↦ (H⁻¹ *ᵥ representerIFBase P R a b₀ k S ψ β₀ ω) i,
        fun ω ↦ (H⁻¹ *ᵥ representerIFNoise P R a b₀ k S ν ψ β₀ ω) j; P] = 0 := by
  let X_i : Ω → ℝ := fun ω ↦ (H⁻¹ *ᵥ representerIFBase P R a b₀ k S ψ β₀ ω) i
  let Y_j : Ω → ℝ := fun ω ↦ (H⁻¹ *ᵥ representerIFNoise P R a b₀ k S ν ψ β₀ ω) j
  let g_j : Ω → ℝ := fun ω ↦ noiseUnitFactor P R a b₀ k S ψ β₀ H ω j
  have hX_mem : MemLp X_i 2 P := by
    have hm := (eLpNorm_toLp_mulVec_le H⁻¹
      (memLp_two_representerIFBase β₀ hR_aem hR_bin ha hb₀ hSk hψ)).1
    simpa only [X_i, EuclideanSpace.coe_proj] using
      hm.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj i)
  have hg_mem : MemLp g_j 2 P :=
    memLp_two_noiseUnitFactor (S := S) (b₀ := b₀) (ψ := ψ) β₀ H hR_aem hR_bin ha hk j
  have hY_mean : ∫ ω, Y_j ω ∂P = 0 :=
    integral_mulVec_representerIFNoise_eq_zero hR_aem hR_bin ha hk hν_indep hν_int hν_mean H j
  let μ_i : ℝ := ∫ ω, X_i ω ∂P
  let M_tilde := tildeDesignMatrix P R a b₀ k S
  let q_tilde := M_tilde⁻¹ᵀ *ᵥ tildeMissingSieveMean P R b₀ k S
  let C_tilde := M_tilde⁻¹ * rhsMatrix P R a ψ β₀
  obtain ⟨φ_noise, hφ_noise_meas, hφ_noise_eq⟩ :=
    measurable_noiseUnitFactor_coord P R a b₀ k S ψ β₀ H j
  let δ_fn : ℝ × (Fin d₁ ⊕ Fin d₂ → ℝ) × (Fin d₁ → ℝ) × (Fin d₂ → ℝ) × ℝ × (κ → ℝ) → κ → ℝ :=
    fun p l ↦ ∑ r₁ : Fin d₁, C_tilde (Sum.inl r₁) l * p.2.2.1 r₁ +
      ∑ r₂ : Fin d₂, C_tilde (Sum.inr r₂) l * (p.2.2.2.2.1 * p.2.2.2.1 r₂)
  let φ_prod : ℝ × (Fin d₁ ⊕ Fin d₂ → ℝ) × (Fin d₁ → ℝ) × (Fin d₂ → ℝ) × ℝ × (κ → ℝ) → ℝ :=
    fun p ↦
      ((H⁻¹ *ᵥ fun l ↦
        p.1 * p.2.2.2.2.2 l + (1 - p.1) * δ_fn p l +
        p.1 * (p.2.2.2.2.2 l - δ_fn p l) * (p.2.1 ⬝ᵥ q_tilde)) i - μ_i) * φ_noise p
  have hφ_prod_meas : Measurable φ_prod := by
    dsimp only [φ_prod, δ_fn, Matrix.mulVec, dotProduct]
    fun_prop
  have hprod_eq : ∀ ω, (X_i ω - μ_i) * g_j ω =
      φ_prod (R ω, a ω, b₀ ω, k ω, S ω, ψ ω β₀) := fun ω ↦ by
    dsimp only [φ_prod, X_i, g_j]
    rw [hφ_noise_eq]
    congr 2
    simp only [representerIFBase_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, δ_fn, M_tilde, q_tilde, C_tilde]
  have hprod_int : Integrable (fun ω ↦ φ_prod (R ω, a ω, b₀ ω, k ω, S ω, ψ ω β₀)) P :=
    ((hX_mem.sub (memLp_const μ_i)).integrable_mul hg_mem).congr (Eventually.of_forall hprod_eq)
  have hcov_eq : cov[X_i, Y_j; P] =
      ∫ ω, ν ω * φ_prod (R ω, a ω, b₀ ω, k ω, S ω, ψ ω β₀) ∂P := by
    change ∫ ω, (X_i ω - ∫ x, X_i x ∂P) * (Y_j ω - ∫ x, Y_j x ∂P) ∂P = _
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [μ_i]
    rw [hY_mean, sub_zero, ← hprod_eq]
    change (X_i ω - μ_i) * (H⁻¹ *ᵥ representerIFNoise P R a b₀ k S ν ψ β₀ ω) j =
      ν ω * ((X_i ω - μ_i) * g_j ω)
    rw [mulVec_representerIFNoise_eq_mul_noiseUnitFactor]
    change (X_i ω - μ_i) * (ν ω * g_j ω) = ν ω * ((X_i ω - μ_i) * g_j ω)
    ring
  rw [hcov_eq]
  exact (integral_relevanceNoise_mul_eq_zero hν_indep hν_int hν_mean hφ_prod_meas hprod_int).2

private lemma covMatrix_map_apply_local {Ω κ : Type*} [MeasurableSpace Ω] [Finite κ]
    {P : Measure Ω} {X : Ω → EuclideanSpace ℝ κ} (hX : AEMeasurable X P) (i j : κ) :
    TauCeti.covMatrix (P.map X) i j = cov[fun ω ↦ X ω i, fun ω ↦ X ω j; P] := by
  let := Fintype.ofFinite κ
  rw [TauCeti.covMatrix_apply]
  simpa only [EuclideanSpace.coe_proj, Function.comp_def] using ProbabilityTheory.covariance_map
    (EuclideanSpace.proj i).continuous.aestronglyMeasurable
    (EuclideanSpace.proj j).continuous.aestronglyMeasurable hX

private lemma covMatrix_map_smul_add_local {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ]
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
  rw [covMatrix_map_apply_local hcomb.aemeasurable i j]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply, Matrix.of_apply,
    smul_eq_mul, covMatrix_map_apply_local hL.aemeasurable i j,
    covMatrix_map_apply_local hR.aemeasurable i j]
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

/-- **Exact covariance matrix decomposition** (Theorem 5.1, `manuscript.tex:1280-1293`):
for all `ρ ∈ (0, 1]`,
`covMatrix(P.map (H⁻¹ *ᵥ IF)) =
  covMatrix(P.map (H⁻¹ *ᵥ IF_base)) + ((1 - ρ²) / ρ²) • covMatrix(P.map (H⁻¹ *ᵥ IF_noise))`. -/
theorem covMatrix_representerIF_relevance_decomp {Ω κ B : Type*} {d₁ d₂ : ℕ}
    [MeasurableSpace Ω] [Fintype κ] [DecidableEq κ] {P : Measure Ω} [IsProbabilityMeasure P]
    {R S ν : Ω → ℝ} {a : Ω → Fin d₁ ⊕ Fin d₂ → ℝ} {b₀ : Ω → Fin d₁ → ℝ}
    {k : Ω → Fin d₂ → ℝ} {ψ : Ω → B → κ → ℝ} {β₀ : B}
    (hMt : IsUnit (tildeDesignMatrix P R a b₀ k S))
    (hR_aem : AEMeasurable R P) (hR_bin : ∀ᵐ ω ∂P, R ω = 0 ∨ R ω = 1)
    (ha : MemLp a 4 P) (hb₀ : MemLp b₀ 4 P) (hk : MemLp k 4 P)
    (hSk : MemLp (fun ω r ↦ S ω * k ω r) 4 P) (hνk : MemLp (fun ω r ↦ ν ω * k ω r) 4 P)
    (hψ : MemLp (fun ω ↦ ψ ω β₀) 4 P)
    (hν_indep : ν ⟂ᵢ[P] (fun ω ↦ (R ω, a ω, b₀ ω, k ω, S ω, ψ ω β₀)))
    (hν_int : Integrable ν P) (hν_mean : ∫ ω, ν ω ∂P = 0)
    (H : Matrix κ κ ℝ) {ρ : ℝ} (hρ : ρ ∈ Set.Ioc 0 1) :
    let H_IF := fun ω ↦
      WithLp.toLp 2 (H⁻¹ *ᵥ representerIF P R a (relevanceSieve ρ S ν b₀ k) ψ β₀ ω)
    let H_base := fun ω ↦
      WithLp.toLp 2 (H⁻¹ *ᵥ representerIFBase P R a b₀ k S ψ β₀ ω)
    let H_noise := fun ω ↦
      WithLp.toLp 2 (H⁻¹ *ᵥ representerIFNoise P R a b₀ k S ν ψ β₀ ω)
    (∀ j, ∫ ω, H_noise ω j ∂P = 0) ∧
      (∀ i j, cov[fun ω ↦ H_base ω i, fun ω ↦ H_noise ω j; P] = 0) ∧
      TauCeti.covMatrix (P.map H_IF) =
        TauCeti.covMatrix (P.map H_base) +
          ((1 - ρ ^ 2) / ρ ^ 2) • TauCeti.covMatrix (P.map H_noise) := by
  dsimp only
  have hmean : ∀ j, ∫ ω, (H⁻¹ *ᵥ representerIFNoise P R a b₀ k S ν ψ β₀ ω) j ∂P = 0 :=
    integral_mulVec_representerIFNoise_eq_zero hR_aem hR_bin ha hk hν_indep hν_int hν_mean H
  have hcov : ∀ i j,
      cov[fun ω ↦ (H⁻¹ *ᵥ representerIFBase P R a b₀ k S ψ β₀ ω) i,
          fun ω ↦ (H⁻¹ *ᵥ representerIFNoise P R a b₀ k S ν ψ β₀ ω) j; P] = 0 :=
    cov_mulVec_representerIFBase_representerIFNoise_eq_zero hR_aem hR_bin ha hb₀ hk hSk hψ
      hν_indep hν_int hν_mean H
  refine ⟨hmean, hcov, ?_⟩
  obtain ⟨hM_eq, hv_eq⟩ := relevance_factorization_of_moments hR_aem hR_bin ha hk hSk
    hν_indep hν_int hν_mean ρ
  let c : ℝ := Real.sqrt (1 - ρ ^ 2) / ρ
  have hB_mem := (eLpNorm_toLp_mulVec_le H⁻¹
    (memLp_two_representerIFBase β₀ hR_aem hR_bin ha hb₀ hSk hψ)).1
  have hN_mem := (eLpNorm_toLp_mulVec_le H⁻¹
    (memLp_two_representerIFNoise (S := S) (b₀ := b₀) (ψ := ψ) β₀ hR_aem hR_bin ha hνk)).1
  have hIF_eq : (fun ω ↦ WithLp.toLp 2
      (H⁻¹ *ᵥ representerIF P R a (relevanceSieve ρ S ν b₀ k) ψ β₀ ω)) =
      fun ω ↦ c • WithLp.toLp 2 (H⁻¹ *ᵥ representerIFNoise P R a b₀ k S ν ψ β₀ ω) +
        WithLp.toLp 2 (H⁻¹ *ᵥ representerIFBase P R a b₀ k S ψ β₀ ω) := by
    ext ω j
    have hpt : representerIF P R a (relevanceSieve ρ S ν b₀ k) ψ β₀ ω =
        representerIFBase P R a b₀ k S ψ β₀ ω +
          c • representerIFNoise P R a b₀ k S ν ψ β₀ ω :=
      funext fun l ↦ representerIF_relevance_decomp hρ.1.ne' hM_eq hv_eq hMt ω l
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    change (H⁻¹ *ᵥ representerIF P R a (relevanceSieve ρ S ν b₀ k) ψ β₀ ω) j = _
    rw [hpt, Matrix.mulVec_add, Matrix.mulVec_smul]
    dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hcov_add := covMatrix_map_smul_add_local c hN_mem hB_mem
  have hcross_zero : (Matrix.of fun i j ↦
      cov[fun ω ↦ (WithLp.toLp 2 (H⁻¹ *ᵥ representerIFNoise P R a b₀ k S ν ψ β₀ ω)) i,
          fun ω ↦ (WithLp.toLp 2 (H⁻¹ *ᵥ representerIFBase P R a b₀ k S ψ β₀ ω)) j; P]) = 0 := by
    ext i j
    rw [Matrix.of_apply, Matrix.zero_apply, ProbabilityTheory.covariance_comm]
    exact hcov j i
  have hc_sq : c ^ 2 = (1 - ρ ^ 2) / ρ ^ 2 := by
    dsimp only [c]
    rw [div_pow, Real.sq_sqrt (by nlinarith [hρ.1, hρ.2])]
  rw [hIF_eq, hcov_add, hcross_zero, transpose_zero, add_zero, smul_zero, add_zero,
    hc_sq, add_comm]

end CovarianceDecomposition

/-! ### 3. Standard Deviation Order `sd₀(n, ρ) ≍ n⁻¹ᐟ² / ρ` and Bias-to-SD Threshold -/

section StandardDeviationOrder

/-- **Order 2 of Theorem 5.1 ( eq. (17), and
`σ₀² = κ / (n ρ²)` in Proposition 5.2)**:
exact variance decomposition, two-sided `O(n⁻¹ᐟ² / ρ)` standard deviation bounds, and small-`ρ`
asymptotic limit `ρ² tr(var(H⁻¹ IF)) → κ_var` as `ρ → 0⁺`. -/
theorem orders_representerIF_sd {Ω κ B : Type*} {d₁ d₂ : ℕ} [MeasurableSpace Ω]
    [Fintype κ] [DecidableEq κ] {P : Measure Ω} [IsProbabilityMeasure P]
    {R S ν : Ω → ℝ} {a : Ω → Fin d₁ ⊕ Fin d₂ → ℝ} {b₀ : Ω → Fin d₁ → ℝ}
    {k : Ω → Fin d₂ → ℝ} {ψ : Ω → B → κ → ℝ} {β₀ : B}
    (hMt : IsUnit (tildeDesignMatrix P R a b₀ k S))
    (hR_aem : AEMeasurable R P) (hR_bin : ∀ᵐ ω ∂P, R ω = 0 ∨ R ω = 1)
    (ha : MemLp a 4 P) (hb₀ : MemLp b₀ 4 P) (hk : MemLp k 4 P)
    (hSk : MemLp (fun ω r ↦ S ω * k ω r) 4 P) (hνk : MemLp (fun ω r ↦ ν ω * k ω r) 4 P)
    (hψ : MemLp (fun ω ↦ ψ ω β₀) 4 P)
    (hν_indep : ν ⟂ᵢ[P] (fun ω ↦ (R ω, a ω, b₀ ω, k ω, S ω, ψ ω β₀)))
    (hν_int : Integrable ν P) (hν_mean : ∫ ω, ν ω ∂P = 0) (H : Matrix κ κ ℝ) :
    let H_IF : ℝ → Ω → EuclideanSpace ℝ κ := fun ρ ω ↦
      WithLp.toLp 2 (H⁻¹ *ᵥ representerIF P R a (relevanceSieve ρ S ν b₀ k) ψ β₀ ω)
    let H_base : Ω → EuclideanSpace ℝ κ := fun ω ↦
      WithLp.toLp 2 (H⁻¹ *ᵥ representerIFBase P R a b₀ k S ψ β₀ ω)
    let H_noise : Ω → EuclideanSpace ℝ κ := fun ω ↦
      WithLp.toLp 2 (H⁻¹ *ᵥ representerIFNoise P R a b₀ k S ν ψ β₀ ω)
    let V_base := Matrix.trace (TauCeti.covMatrix (P.map H_base))
    let κ_var := Matrix.trace (TauCeti.covMatrix (P.map H_noise))
    let sd₀ : ℕ → ℝ → ℝ := fun n ρ ↦
      Real.sqrt (Matrix.trace (TauCeti.covMatrix (P.map (H_IF ρ))) / (n : ℝ))
    0 ≤ V_base ∧ 0 ≤ κ_var ∧
      (∀ {ρ : ℝ} {n : ℕ}, ρ ∈ Set.Ioc 0 1 → 0 < n →
        sd₀ n ρ ^ 2 = (V_base + ((1 - ρ ^ 2) / ρ ^ 2) * κ_var) / (n : ℝ) ∧
        sd₀ n ρ ≤ Real.sqrt (V_base + κ_var) / (Real.sqrt (n : ℝ) * ρ)) ∧
      (0 < κ_var → ∀ {ρ₀ : ℝ}, ρ₀ ∈ Set.Ioo 0 1 →
        ∀ {ρ : ℝ} {n : ℕ}, ρ ∈ Set.Ioc 0 ρ₀ → 0 < n →
          Real.sqrt ((1 - ρ₀ ^ 2) * κ_var) / (Real.sqrt (n : ℝ) * ρ) ≤ sd₀ n ρ) ∧
      Tendsto (fun ρ ↦ ρ ^ 2 * Matrix.trace (TauCeti.covMatrix (P.map (H_IF ρ))))
        (𝓝[>] 0) (𝓝 κ_var) := by
  dsimp only
  set H_IF : ℝ → Ω → EuclideanSpace ℝ κ := fun ρ ω ↦
    WithLp.toLp 2 (H⁻¹ *ᵥ representerIF P R a (relevanceSieve ρ S ν b₀ k) ψ β₀ ω)
  set H_base : Ω → EuclideanSpace ℝ κ := fun ω ↦
    WithLp.toLp 2 (H⁻¹ *ᵥ representerIFBase P R a b₀ k S ψ β₀ ω)
  set H_noise : Ω → EuclideanSpace ℝ κ := fun ω ↦
    WithLp.toLp 2 (H⁻¹ *ᵥ representerIFNoise P R a b₀ k S ν ψ β₀ ω)
  set V_base := Matrix.trace (TauCeti.covMatrix (P.map H_base))
  set κ_var := Matrix.trace (TauCeti.covMatrix (P.map H_noise))
  set sd₀ : ℕ → ℝ → ℝ := fun n ρ ↦
    Real.sqrt (Matrix.trace (TauCeti.covMatrix (P.map (H_IF ρ))) / (n : ℝ))
  have hB_mem := (eLpNorm_toLp_mulVec_le H⁻¹
    (memLp_two_representerIFBase β₀ hR_aem hR_bin ha hb₀ hSk hψ)).1
  have hN_mem := (eLpNorm_toLp_mulVec_le H⁻¹
    (memLp_two_representerIFNoise (S := S) (b₀ := b₀) (ψ := ψ) β₀ hR_aem hR_bin ha hνk)).1
  have hV_nn : 0 ≤ V_base := trace_covMatrix_map_nonneg hB_mem
  have hκ_nn : 0 ≤ κ_var := trace_covMatrix_map_nonneg hN_mem
  have htr_eq : ∀ {ρ : ℝ}, ρ ∈ Set.Ioc 0 1 →
      Matrix.trace (TauCeti.covMatrix (P.map (H_IF ρ))) =
        V_base + ((1 - ρ ^ 2) / ρ ^ 2) * κ_var := fun {ρ} hρ ↦ by
    have hcov := (covMatrix_representerIF_relevance_decomp hMt hR_aem hR_bin ha hb₀ hk hSk hνk
      hψ hν_indep hν_int hν_mean H hρ).2.2
    rw [hcov, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  refine ⟨hV_nn, hκ_nn, ?_, ?_, ?_⟩
  · intro ρ n hρ hn
    have hρ_pos : 0 < ρ := hρ.1
    have hρ_le : ρ ≤ 1 := hρ.2
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have htr := htr_eq hρ
    have htr_nn : 0 ≤ V_base + ((1 - ρ ^ 2) / ρ ^ 2) * κ_var :=
      add_nonneg hV_nn (mul_nonneg (div_nonneg (by nlinarith) (sq_nonneg ρ)) hκ_nn)
    refine ⟨?_, ?_⟩
    · rw [htr, Real.sq_sqrt (div_nonneg htr_nn hn_pos.le)]
    · have hnum_le : V_base + ((1 - ρ ^ 2) / ρ ^ 2) * κ_var ≤
          (V_base + κ_var) / ρ ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hρ_pos)]
        have h1 : (V_base + ((1 - ρ ^ 2) / ρ ^ 2) * κ_var) * ρ ^ 2 =
            ρ ^ 2 * V_base + (1 - ρ ^ 2) * κ_var := by
          field_simp [hρ_pos.ne']
        have hρ_sq_le : ρ ^ 2 ≤ 1 := by nlinarith
        rw [h1]
        nlinarith [mul_nonneg (sq_nonneg ρ) hV_nn, mul_nonneg (sq_nonneg ρ) hκ_nn, hρ_sq_le]
      have hdiv_le : Matrix.trace (TauCeti.covMatrix (P.map (H_IF ρ))) / (n : ℝ) ≤
          (V_base + κ_var) / ((n : ℝ) * ρ ^ 2) := by
        rw [htr]
        exact (div_le_div_of_nonneg_right hnum_le hn_pos.le).trans_eq
          (by rw [div_div, mul_comm (ρ ^ 2) (n : ℝ)])
      calc Real.sqrt (Matrix.trace (TauCeti.covMatrix (P.map (H_IF ρ))) / (n : ℝ))
          ≤ Real.sqrt ((V_base + κ_var) / ((n : ℝ) * ρ ^ 2)) := Real.sqrt_le_sqrt hdiv_le
        _ = Real.sqrt (V_base + κ_var) / (Real.sqrt (n : ℝ) * ρ) := by
          rw [Real.sqrt_div (add_nonneg hV_nn hκ_nn), Real.sqrt_mul hn_pos.le,
            Real.sqrt_sq hρ_pos.le]
  · intro hκ_pos ρ₀ hρ₀ ρ n hρ hn
    have hρ_pos : 0 < ρ := hρ.1
    have hρ_le0 : ρ ≤ ρ₀ := hρ.2
    have hρ_ioc : ρ ∈ Set.Ioc 0 1 := ⟨hρ_pos, hρ_le0.trans hρ₀.2.le⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have htr := htr_eq hρ_ioc
    have hρsq : ρ ^ 2 ≤ ρ₀ ^ 2 := by nlinarith [hρ.1, hρ.2]
    have hnum_ge : ((1 - ρ₀ ^ 2) * κ_var) / ρ ^ 2 ≤
        V_base + ((1 - ρ ^ 2) / ρ ^ 2) * κ_var := by
      rw [div_le_iff₀ (sq_pos_of_pos hρ_pos)]
      have h1 : (V_base + ((1 - ρ ^ 2) / ρ ^ 2) * κ_var) * ρ ^ 2 =
          ρ ^ 2 * V_base + (1 - ρ ^ 2) * κ_var := by
        field_simp [hρ_pos.ne']
      rw [h1]
      nlinarith [mul_nonneg (sq_nonneg ρ) hV_nn, hρsq, hκ_pos]
    have hdiv_ge : ((1 - ρ₀ ^ 2) * κ_var) / ((n : ℝ) * ρ ^ 2) ≤
        Matrix.trace (TauCeti.covMatrix (P.map (H_IF ρ))) / (n : ℝ) := by
      rw [htr]
      exact (div_le_div_of_nonneg_right hnum_ge hn_pos.le).trans_eq'
        (by rw [div_div, mul_comm (ρ ^ 2) (n : ℝ)])
    calc Real.sqrt ((1 - ρ₀ ^ 2) * κ_var) / (Real.sqrt (n : ℝ) * ρ)
        = Real.sqrt (((1 - ρ₀ ^ 2) * κ_var) / ((n : ℝ) * ρ ^ 2)) := by
          rw [Real.sqrt_div (mul_nonneg (by nlinarith [hρ₀.1, hρ₀.2]) hκ_pos.le),
            Real.sqrt_mul hn_pos.le, Real.sqrt_sq hρ_pos.le]
      _ ≤ Real.sqrt (Matrix.trace (TauCeti.covMatrix (P.map (H_IF ρ))) / (n : ℝ)) :=
          Real.sqrt_le_sqrt hdiv_ge
  · have hlim : Tendsto (fun ρ : ℝ ↦ ρ ^ 2 * V_base + (1 - ρ ^ 2) * κ_var)
        (𝓝[>] 0) (𝓝 κ_var) := by
      have hcont : Continuous (fun ρ : ℝ ↦ ρ ^ 2 * V_base + (1 - ρ ^ 2) * κ_var) := by fun_prop
      simpa using tendsto_nhdsWithin_of_tendsto_nhds (hcont.tendsto 0)
    refine hlim.congr' ?_
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with ρ hρ
    rw [htr_eq hρ]
    field_simp [hρ.1.ne']

/-- **Relevance cancellation in the bias-to-standard-deviation ratio** (eq. (19),
`manuscript.tex:1339-1352`): combining `orders_popEstimatingFn` (`‖G_λ(β₀)‖ ≍ λ / ρ`) and
`orders_representerIF_sd` (`sd₀(n, ρ) ≍ n⁻¹ᐟ² / ρ`) yields `ρ`-free constants `K_lo, K_hi > 0`
such that `K_lo * (λ √n) ≤ ‖G_λ(β₀)‖ / sd₀(n, ρ) ≤ K_hi * (λ √n)` uniformly for `ρ ∈ (0, ρ₀]`
and `0 ≤ λ ≤ c₀ ρ`. -/
theorem bias_div_sd_threshold {Ω κ B : Type*} {d₁ d₂ : ℕ} [MeasurableSpace Ω]
    [Fintype κ] [DecidableEq κ] {P : Measure Ω} [IsProbabilityMeasure P]
    {R S ν : Ω → ℝ} {a : Ω → Fin d₁ ⊕ Fin d₂ → ℝ} {b₀ : Ω → Fin d₁ → ℝ}
    {k : Ω → Fin d₂ → ℝ} {ψ : Ω → B → κ → ℝ} {β₀ : B}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hMt : IsUnit (tildeDesignMatrix P R a b₀ k S))
    (hR_aem : AEMeasurable R P) (hR_bin : ∀ᵐ ω ∂P, R ω = 0 ∨ R ω = 1)
    (ha : MemLp a 4 P) (hb₀ : MemLp b₀ 4 P) (hk : MemLp k 4 P)
    (hSk : MemLp (fun ω r ↦ S ω * k ω r) 4 P) (hνk : MemLp (fun ω r ↦ ν ω * k ω r) 4 P)
    (hψ : MemLp (fun ω ↦ ψ ω β₀) 4 P)
    (hν_indep : ν ⟂ᵢ[P] (fun ω ↦ (R ω, a ω, b₀ ω, k ω, S ω, ψ ω β₀)))
    (hν_int : Integrable ν P) (hν_mean : ∫ ω, ν ω ∂P = 0)
    (H : Matrix κ κ ℝ)
    (hκ_pos : 0 < Matrix.trace (TauCeti.covMatrix (P.map fun ω ↦
      WithLp.toLp 2 (H⁻¹ *ᵥ representerIFNoise P R a b₀ k S ν ψ β₀ ω))))
    (hne : (Matrix.of fun (r : Fin d₂) (j : κ) ↦
        ((tildeDesignMatrix P R a b₀ k S)⁻¹ * rhsMatrix P R a ψ β₀) (Sum.inr r) j)ᵀ *ᵥ
      (((tildeDesignMatrix P R a b₀ k S)⁻¹ᵀ *ᵥ tildeMissingSieveMean P R b₀ k S) ∘ Sum.inr) ≠ 0) :
    let sd₀ : ℕ → ℝ → ℝ := fun n ρ ↦
      Real.sqrt (Matrix.trace (TauCeti.covMatrix (P.map fun ω ↦
        WithLp.toLp 2 (H⁻¹ *ᵥ representerIF P R a (relevanceSieve ρ S ν b₀ k) ψ β₀ ω))) /
        (n : ℝ))
    ∃ ρ₀ ∈ Set.Ioo (0 : ℝ) 1, ∃ c₀ K_lo K_hi : ℝ,
      0 < c₀ ∧ 0 < K_lo ∧ 0 < K_hi ∧
      ∀ {ρ lam : ℝ} {n : ℕ}, ρ ∈ Set.Ioc 0 ρ₀ → 0 ≤ lam → lam ≤ c₀ * ρ → 0 < n →
        popEstimatingFn P R a (relevanceSieve ρ S ν b₀ k) ψ 0 β₀ = 0 →
        K_lo * (lam * Real.sqrt (n : ℝ)) ≤
            ‖WithLp.toLp 2 (popEstimatingFn P R a (relevanceSieve ρ S ν b₀ k) ψ lam β₀)‖ /
              sd₀ n ρ ∧
          ‖WithLp.toLp 2 (popEstimatingFn P R a (relevanceSieve ρ S ν b₀ k) ψ lam β₀)‖ /
              sd₀ n ρ ≤
            K_hi * (lam * Real.sqrt (n : ℝ)) := by
  dsimp only
  let c_lam := (1 / 2 : ℝ) * (Matrix.spectralNorm (tildeDesignMatrix P R a b₀ k S)⁻¹)⁻¹
  obtain ⟨hc_lam, hbias_hi, hbias_lo⟩ := orders_popEstimatingFn (ψ := ψ) (β₀ := β₀) hd₁ hd₂ hMt
  obtain ⟨ρ₁, c₁, c_lo, hρ₁_pos, hρ₁_le, hc₁_pos, hc_lo_pos, hbias_lo'⟩ := hbias_lo hne
  obtain ⟨hV_nn, _, hsd_hi, hsd_lo, _⟩ := orders_representerIF_sd hMt hR_aem hR_bin ha hb₀ hk
    hSk hνk hψ hν_indep hν_int hν_mean H
  let V_base := Matrix.trace (TauCeti.covMatrix (P.map fun ω ↦
    WithLp.toLp 2 (H⁻¹ *ᵥ representerIFBase P R a b₀ k S ψ β₀ ω)))
  let κ_var := Matrix.trace (TauCeti.covMatrix (P.map fun ω ↦
    WithLp.toLp 2 (H⁻¹ *ᵥ representerIFNoise P R a b₀ k S ν ψ β₀ ω)))
  let C_tilde := (tildeDesignMatrix P R a b₀ k S)⁻¹ * rhsMatrix P R a ψ β₀
  let q_tilde := (tildeDesignMatrix P R a b₀ k S)⁻¹ᵀ *ᵥ tildeMissingSieveMean P R b₀ k S
  let C_hi := 2 * Matrix.spectralNorm C_tilde * ‖WithLp.toLp 2 q_tilde‖
  let ρ₀ := ρ₁ / 2
  have hρ₀_ioo : ρ₀ ∈ Set.Ioo (0 : ℝ) 1 := ⟨half_pos hρ₁_pos, by dsimp only [ρ₀]; linarith⟩
  let c₀ := min c_lam c₁
  have hc₀_pos : 0 < c₀ := lt_min hc_lam hc₁_pos
  let U_sd := Real.sqrt (V_base + κ_var)
  let L_sd := Real.sqrt ((1 - ρ₀ ^ 2) * κ_var)
  have hU_pos : 0 < U_sd := Real.sqrt_pos.mpr (by linarith)
  have hL_pos : 0 < L_sd := Real.sqrt_pos.mpr (mul_pos (by nlinarith [hρ₀_ioo.1, hρ₀_ioo.2]) hκ_pos)
  have hChi_nn : 0 ≤ C_hi := by positivity [Matrix.spectralNorm_nonneg C_tilde]
  refine ⟨ρ₀, hρ₀_ioo, c₀, c_lo / U_sd, (C_hi + 1) / L_sd, hc₀_pos,
    div_pos hc_lo_pos hU_pos, div_pos (by linarith) hL_pos, ?_⟩
  intro ρ lam n hρ hlam_nn hlam_le hn hG0
  have hρ_pos : 0 < ρ := hρ.1
  have hρ_ioc1 : ρ ∈ Set.Ioc 0 1 := ⟨hρ_pos, hρ.2.trans hρ₀_ioo.2.le⟩
  have hρ_le1 : ρ ≤ ρ₁ := hρ.2.trans (by dsimp only [ρ₀]; linarith)
  have hlam_clam : lam ≤ c_lam * ρ :=
    hlam_le.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hρ_pos.le)
  have hlam_c1 : lam ≤ c₁ * ρ :=
    hlam_le.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hρ_pos.le)
  obtain ⟨hM_eq, hv_eq⟩ := relevance_factorization_of_moments hR_aem hR_bin ha hk hSk
    hν_indep hν_int hν_mean ρ
  have hb_ub := (hbias_hi hρ_pos hρ_ioc1.2 hlam_nn hlam_clam hM_eq hv_eq hG0).2.2
  have hb_lb := hbias_lo' hρ_pos hρ_le1 hlam_nn hlam_c1 hM_eq hv_eq hG0
  have hsd_ub := (hsd_hi hρ_ioc1 hn).2
  have hsd_lb := hsd_lo hκ_pos hρ₀_ioo hρ hn
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hL_div_pos : 0 < L_sd / (Real.sqrt (n : ℝ) * ρ) :=
    div_pos hL_pos (mul_pos hsqn_pos hρ_pos)
  set sd_val := Real.sqrt (Matrix.trace (TauCeti.covMatrix (P.map fun ω ↦
    WithLp.toLp 2 (H⁻¹ *ᵥ representerIF P R a (relevanceSieve ρ S ν b₀ k) ψ β₀ ω))) / (n : ℝ))
  have hsd_pos : 0 < sd_val := lt_of_lt_of_le hL_div_pos hsd_lb
  set B_val := ‖WithLp.toLp 2 (popEstimatingFn P R a (relevanceSieve ρ S ν b₀ k) ψ lam β₀)‖
  refine ⟨?_, ?_⟩
  · calc (c_lo / U_sd) * (lam * Real.sqrt (n : ℝ))
        = (c_lo * (lam / ρ)) / (U_sd / (Real.sqrt (n : ℝ) * ρ)) := by
          field_simp [hU_pos.ne', hsqn_pos.ne', hρ_pos.ne']
      _ ≤ B_val / sd_val :=
          div_le_div₀ (norm_nonneg _) hb_lb hsd_pos hsd_ub
  · calc B_val / sd_val
        ≤ (C_hi * (lam / ρ)) / (L_sd / (Real.sqrt (n : ℝ) * ρ)) :=
          div_le_div₀ (mul_nonneg hChi_nn (div_nonneg hlam_nn hρ_pos.le))
            hb_ub hL_div_pos hsd_lb
      _ = (C_hi / L_sd) * (lam * Real.sqrt (n : ℝ)) := by
          field_simp [hL_pos.ne', hsqn_pos.ne', hρ_pos.ne']
      _ ≤ ((C_hi + 1) / L_sd) * (lam * Real.sqrt (n : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (by linarith) hL_pos.le)
            (mul_nonneg hlam_nn hsqn_pos.le)

end StandardDeviationOrder

end Papers.arxiv_2610_14695
