module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziang Chen, Paata Ivanisvili, Jose Madrid,
   Haozhu Wang, "Carbery's inequality in the Schatten--von Neumann classes", arXiv:2606.04116v1,
   https://arxiv.org/abs/2606.04116v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Papers.arxiv_2606_04116.Defs
public import TauCeti.Analysis.InnerProductSpace.Polar.Bounded

import PaperLib.Analysis.OperatorIdeal.SchattenHolder
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.KyFan
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Modulus
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt

/-!
# Positive $2 \times 2$ Dilation, Off-Diagonal Bounds, and the $p = \infty$ Endpoint

Formalization of the $2 \times 2$ positive dilation reduction, off-diagonal block inequalities in
Schatten classes and operator norm, and the endpoint $p = \infty$ Carbery inequality from
`arXiv:2606.04116` (Subsection 2.3 and Section 2.4.2).
-/

public section
noncomputable section

namespace Papers.arxiv_2606_04116

open scoped BigOperators ENNReal NNReal InnerProduct InnerProductSpace ComplexOrder Matrix

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private abbrev schattenGauge {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {p : ℝ} (hp : 1 ≤ p) (T : E →L[ℂ] E) : ℝ≥0∞ :=
  (TauCeti.OperatorIdealFamily.schatten ℂ p hp).gauge T

/-! ### Section 1: $2 \times 2$ Block Operators and Dilation Embedding -/

section Block2x2

/-- Block `2 × 2` bounded operator `[[A, B], [C, D]]` acting on `WithLp 2 (H × H)`. -/
@[expose] def block2x2 (A B C D : H →L[ℂ] H) : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ H H).symm.toContinuousLinearMap ∘L
    ((A ∘L ContinuousLinearMap.fst ℂ H H + B ∘L ContinuousLinearMap.snd ℂ H H).prod
      (C ∘L ContinuousLinearMap.fst ℂ H H + D ∘L ContinuousLinearMap.snd ℂ H H)) ∘L
    (WithLp.prodContinuousLinearEquiv 2 ℂ H H).toContinuousLinearMap

theorem block2x2_def (A B C D : H →L[ℂ] H) : block2x2 A B C D =
    (WithLp.prodContinuousLinearEquiv 2 ℂ H H).symm.toContinuousLinearMap ∘L
      ((A ∘L ContinuousLinearMap.fst ℂ H H + B ∘L ContinuousLinearMap.snd ℂ H H).prod
        (C ∘L ContinuousLinearMap.fst ℂ H H + D ∘L ContinuousLinearMap.snd ℂ H H)) ∘L
      (WithLp.prodContinuousLinearEquiv 2 ℂ H H).toContinuousLinearMap := rfl

@[simp, grind =] theorem block2x2_apply (A B C D : H →L[ℂ] H) (x y : H) :
    block2x2 A B C D (WithLp.toLp 2 (x, y)) = WithLp.toLp 2 (A x + B y, C x + D y) := rfl

@[simp] theorem block2x2_zero : block2x2 (0 : H →L[ℂ] H) 0 0 0 = 0 := by ext ⟨x, y⟩; simp

theorem block2x2_add (A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : H →L[ℂ] H) :
    block2x2 (A₁ + A₂) (B₁ + B₂) (C₁ + C₂) (D₁ + D₂) =
      block2x2 A₁ B₁ C₁ D₁ + block2x2 A₂ B₂ C₂ D₂ := by
  ext ⟨x, y⟩; simp only [block2x2_apply, add_apply, ← WithLp.toLp_add, Prod.mk_add_mk]
  congr 1; exact Prod.ext (by abel_nf) (by abel_nf)

theorem block2x2_sum {ι : Type*} (s : Finset ι) (A B C D : ι → H →L[ℂ] H) :
    block2x2 (∑ j ∈ s, A j) (∑ j ∈ s, B j) (∑ j ∈ s, C j) (∑ j ∈ s, D j) =
      ∑ j ∈ s, block2x2 (A j) (B j) (C j) (D j) := by
  classical
  exact Finset.induction_on s (by simp) fun a s ha ih ↦ by
    simp only [Finset.sum_insert ha, block2x2_add, ih]

theorem block2x2_comp (A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : H →L[ℂ] H) :
    block2x2 A₁ B₁ C₁ D₁ ∘L block2x2 A₂ B₂ C₂ D₂ =
      block2x2 (A₁ ∘L A₂ + B₁ ∘L C₂) (A₁ ∘L B₂ + B₁ ∘L D₂)
        (C₁ ∘L A₂ + D₁ ∘L C₂) (C₁ ∘L B₂ + D₁ ∘L D₂) := by
  ext ⟨x, y⟩; simp [map_add, add_left_comm, add_comm]

@[simp] theorem adjoint_block2x2 [CompleteSpace H] (A B C D : H →L[ℂ] H) :
    (block2x2 A B C D)† = block2x2 (A†) (C†) (B†) (D†) := by
  symm; rw [ContinuousLinearMap.eq_adjoint_iff]; rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
  simp only [block2x2_apply, WithLp.prod_inner_apply, inner_add_left, inner_add_right,
    ContinuousLinearMap.adjoint_inner_left]; ring

private lemma inner_block2x2_apply (A B C D : H →L[ℂ] H) (x₁ y₁ x₂ y₂ : H) :
    ⟪WithLp.toLp 2 (x₁, y₁), block2x2 A B C D (WithLp.toLp 2 (x₂, y₂))⟫_ℂ =
      ⟪x₁, A x₂⟫_ℂ + ⟪x₁, B y₂⟫_ℂ + ⟪y₁, C x₂⟫_ℂ + ⟪y₁, D y₂⟫_ℂ := by
  simp only [block2x2_apply, WithLp.prod_inner_apply, inner_add_right]; ring

private lemma opNorm_le_one_of_isPartialIsometry {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] {u : E →L[ℂ] F} (hu : u.IsPartialIsometry) : ‖u‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul, ← DFunLike.congr_fun u.comp_starProjection_orthogonal_ker x,
    ContinuousLinearMap.comp_apply, hu.norm_map (Submodule.starProjection_apply_mem _ x),
    ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  nlinarith [Submodule.norm_sq_eq_add_norm_sq_starProjection x u.kerᗮ,
    sq_nonneg ‖u.kerᗮᗮ.starProjection x‖]

/-- Polar dilation embedding `V_T : H →L[ℂ] WithLp 2 (H × H)` sending `h ↦ (T.polarFactor h, h)`. -/
@[expose] def dilationEmbed [CompleteSpace H] (T : H →L[ℂ] H) : H →L[ℂ] WithLp 2 (H × H) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ H H).symm.toContinuousLinearMap ∘L
    (T.polarFactor.prod (ContinuousLinearMap.id ℂ H))

theorem dilationEmbed_def [CompleteSpace H] (T : H →L[ℂ] H) : dilationEmbed T =
    (WithLp.prodContinuousLinearEquiv 2 ℂ H H).symm.toContinuousLinearMap ∘L
      (T.polarFactor.prod (ContinuousLinearMap.id ℂ H)) := rfl

@[simp, grind =] theorem dilationEmbed_apply [CompleteSpace H] (T : H →L[ℂ] H) (h : H) :
    dilationEmbed T h = WithLp.toLp 2 (T.polarFactor h, h) := rfl

/-- Operator norm bound `‖dilationEmbed T‖ ≤ √2`. -/
theorem norm_dilationEmbed_le [CompleteSpace H] (T : H →L[ℂ] H) :
    ‖dilationEmbed T‖ ≤ Real.sqrt 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun h ↦ ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
    dilationEmbed_apply, WithLp.prod_norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt zero_le_two]
  have hu : ‖T.polarFactor h‖ ≤ ‖h‖ := (T.polarFactor.le_opNorm h).trans (mul_le_of_le_one_left
    (norm_nonneg h) (opNorm_le_one_of_isPartialIsometry T.isPartialIsometry_polarFactor))
  dsimp only [WithLp.toLp_fst, WithLp.toLp_snd]; nlinarith [norm_nonneg (T.polarFactor h)]

/-- Evaluation of `(dilationEmbed T)†` on `WithLp 2 (H × H)`. -/
@[simp] theorem adjoint_dilationEmbed_apply [CompleteSpace H] (T : H →L[ℂ] H) (x y : H) :
    ContinuousLinearMap.adjoint (dilationEmbed T) (WithLp.toLp 2 (x, y)) =
      ContinuousLinearMap.adjoint T.polarFactor x + y := ext_inner_left ℂ fun h ↦ by
  rw [ContinuousLinearMap.adjoint_inner_right, dilationEmbed_apply, WithLp.prod_inner_apply,
    inner_add_right, ContinuousLinearMap.adjoint_inner_right]

/-- Cross-Gram identity
`(dilationEmbed S)† ∘L dilationEmbed T = S.polarFactor† ∘L T.polarFactor + I`. -/
theorem adjoint_dilationEmbed_comp_dilationEmbed [CompleteSpace H] (S T : H →L[ℂ] H) :
    (dilationEmbed S)† ∘L dilationEmbed T =
      (S.polarFactor†) ∘L T.polarFactor + ContinuousLinearMap.id ℂ H := by ext h; simp

end Block2x2

/-! ### Section 2: Positive $2 \times 2$ Dilation and Coefficient Admissibility -/

section PositiveDilation

variable [CompleteSpace H]

/-- Standard `2 × 2` positive dilation `P_T = [[|T†|, T], [T†, |T|]]` on `WithLp 2 (H × H)`. -/
@[expose] def positiveDilation (T : H →L[ℂ] H) : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) :=
  block2x2 ((T†).modulus) T (T†) T.modulus

theorem positiveDilation_def (T : H →L[ℂ] H) :
    positiveDilation T = block2x2 ((T†).modulus) T (T†) T.modulus := rfl

@[simp, grind =] theorem positiveDilation_apply (T : H →L[ℂ] H) (x y : H) :
    positiveDilation T (WithLp.toLp 2 (x, y)) =
      WithLp.toLp 2 ((T†).modulus x + T y, (T†) x + T.modulus y) := rfl

theorem positiveDilation_eq_dilationEmbed (T : H →L[ℂ] H) :
    positiveDilation T = dilationEmbed T ∘L T.modulus ∘L (dilationEmbed T)† := by
  refine ContinuousLinearMap.ext fun z ↦ ?_; obtain ⟨x, y⟩ := z
  rw [positiveDilation_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    adjoint_dilationEmbed_apply, dilationEmbed_apply]
  congr 1; ext1
  · dsimp only; rw [map_add, map_add]
    have h1 : T.polarFactor (T.modulus ((T.polarFactor†) x)) = (T†).modulus x := by
      rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_assoc, T.modulus_comp_adjoint_polarFactor,
        ← ContinuousLinearMap.adjoint_adjoint T.polarFactor, ← T.polarFactor_adjoint,
        (T†).adjoint_polarFactor_comp]
    have h2 : T.polarFactor (T.modulus y) = T y := by
      rw [← ContinuousLinearMap.comp_apply, T.polarFactor_comp_modulus]
    rw [h1, h2]
  · dsimp only; rw [map_add]
    have h3 : T.modulus ((T.polarFactor†) x) = (T†) x := by
      rw [← ContinuousLinearMap.comp_apply, T.modulus_comp_adjoint_polarFactor]
    rw [h3]

/-- Every `2 × 2` dilation `positiveDilation T` is a positive operator on `WithLp 2 (H × H)`. -/
theorem isPositive_positiveDilation (T : H →L[ℂ] H) : (positiveDilation T).IsPositive :=
  positiveDilation_eq_dilationEmbed T ▸ T.isPositive_modulus.conj_adjoint (dilationEmbed T)

/-- Finite sums of positive `2 × 2` dilations distribute entrywise across blocks. -/
theorem positiveDilation_sum {ι : Type*} (s : Finset ι) (T : ι → H →L[ℂ] H) :
    ∑ j ∈ s, positiveDilation (T j) = block2x2 (∑ j ∈ s, (T j†).modulus)
      (∑ j ∈ s, T j) (∑ j ∈ s, T j†) (∑ j ∈ s, (T j).modulus) := (block2x2_sum s _ _ _ _).symm

private lemma polarFactor_proj_comp_cfc_sqrt_modulus (T : H →L[ℂ] H) :
    ((T.polarFactor†) ∘L T.polarFactor) ∘L CFC.sqrt T.modulus = CFC.sqrt T.modulus := by
  ext x; rw [ContinuousLinearMap.comp_apply, T.adjoint_polarFactor_comp_polarFactor,
    T.kerᗮ.starProjection_eq_self_iff, Submodule.mem_orthogonal]; intro z hz
  have hmz : T.modulus z = 0 := LinearMap.mem_ker.mp (T.ker_modulus.symm ▸ hz)
  have hsq : (‖CFC.sqrt T.modulus z‖ : ℂ) ^ 2 = 0 := by
    change (RCLike.ofReal ‖CFC.sqrt T.modulus z‖) ^ 2 = 0
    rw [← inner_self_eq_norm_sq_to_K, ← ContinuousLinearMap.adjoint_inner_right, adjoint_cfc_sqrt,
      ← ContinuousLinearMap.comp_apply, cfc_sqrt_comp_self_of_isPositive T.isPositive_modulus,
      hmz, inner_zero_right]
  have hsz : CFC.sqrt T.modulus z = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by exact_mod_cast hsq))
  rw [← ContinuousLinearMap.adjoint_inner_left, adjoint_cfc_sqrt, hsz, inner_zero_left]

private lemma dilationEmbed_sqrt_factor_identities (T : H →L[ℂ] H) :
    let R := dilationEmbed T ∘L CFC.sqrt T.modulus
    R ∘L R† = positiveDilation T ∧ R† ∘L R = (2 : ℂ) • T.modulus := by
  intro R; refine ⟨?_, ?_⟩
  · dsimp only [R]; rw [ContinuousLinearMap.adjoint_comp, adjoint_cfc_sqrt,
      ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc (CFC.sqrt T.modulus),
      cfc_sqrt_comp_self_of_isPositive T.isPositive_modulus, ← positiveDilation_eq_dilationEmbed]
  · calc R† ∘L R = CFC.sqrt T.modulus ∘L
          (((dilationEmbed T)† ∘L dilationEmbed T) ∘L CFC.sqrt T.modulus) := by
          dsimp only [R]; rw [ContinuousLinearMap.adjoint_comp, adjoint_cfc_sqrt,
            ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc]
      _ = (2 : ℂ) • T.modulus := by
          rw [adjoint_dilationEmbed_comp_dilationEmbed, ContinuousLinearMap.add_comp,
            ContinuousLinearMap.id_comp, polarFactor_proj_comp_cfc_sqrt_modulus, two_smul]
          ext v; simp [cfc_sqrt_comp_self_of_isPositive T.isPositive_modulus]

/-- Schatten `p`-gauge scaling `‖positiveDilation T‖_{S_p} = 2 ‖T‖_{S_p}` for all `1 ≤ p`. -/
theorem gauge_schatten_positiveDilation (T : H →L[ℂ] H) {p : ℝ} (hp : 1 ≤ p) :
    (TauCeti.OperatorIdealFamily.schatten ℂ p hp).gauge (positiveDilation T) =
      2 * (TauCeti.OperatorIdealFamily.schatten ℂ p hp).gauge T := by
  obtain ⟨hRR', hR'R⟩ := dilationEmbed_sqrt_factor_identities T
  set R := dilationEmbed T ∘L CFC.sqrt T.modulus
  have h2norm : ‖(2 : ℂ)‖ₑ = 2 := by rw [eNorm_eq_nnNorm]; norm_num
  change schattenGauge hp (positiveDilation T) = 2 * schattenGauge hp T
  rw [← hRR']; nth_rw 1 [← ContinuousLinearMap.adjoint_adjoint R]; dsimp only [schattenGauge]
  rw [TauCeti.gauge_schatten_adjoint_comp_self p hp (R†),
    TauCeti.gauge_schatten_adjoint (2 * p) (by linarith) R,
    ← TauCeti.gauge_schatten_adjoint_comp_self p hp R, hR'R,
    (TauCeti.OperatorIdealFamily.schatten ℂ p hp).gauge_smul, h2norm,
    TauCeti.gauge_schatten_modulus p hp T]

/-- Operator-norm scaling `‖positiveDilation T‖ = 2 ‖T‖`. -/
theorem opNorm_positiveDilation (T : H →L[ℂ] H) : ‖positiveDilation T‖ = 2 * ‖T‖ := by
  obtain ⟨hRR', hR'R⟩ := dilationEmbed_sqrt_factor_identities T
  set R := dilationEmbed T ∘L CFC.sqrt T.modulus
  rw [← hRR']; nth_rw 1 [← ContinuousLinearMap.adjoint_adjoint R]
  rw [ContinuousLinearMap.norm_adjoint_comp_self, LinearIsometryEquiv.norm_map,
    ← ContinuousLinearMap.norm_adjoint_comp_self, hR'R, norm_smul, Complex.norm_ofNat,
    T.norm_modulus]

/-- Bundled positive `2 × 2` dilation inside `TauCeti.SchattenEnd ℂ (WithLp 2 (H × H)) p hp`. -/
@[expose] def positiveDilationSchatten {p : ℝ} (hp : 1 ≤ p) (T : TauCeti.SchattenEnd ℂ H p hp) :
    TauCeti.SchattenEnd ℂ (WithLp 2 (H × H)) p hp :=
  ⟨positiveDilation T.toContinuousLinearMap, by
    rw [TauCeti.OperatorGauge.mem_finiteSubmodule, TauCeti.OperatorIdealFamily.operatorGauge_apply,
      gauge_schatten_positiveDilation]
    exact ENNReal.mul_lt_top (by norm_num)
      (by simpa only [TauCeti.OperatorIdealFamily.operatorGauge_apply] using T.gauge_lt_top)⟩

@[simp, grind =] theorem toContinuousLinearMap_positiveDilationSchatten {p : ℝ} (hp : 1 ≤ p)
    (T : TauCeti.SchattenEnd ℂ H p hp) : (positiveDilationSchatten hp T).toContinuousLinearMap =
      positiveDilation T.toContinuousLinearMap := rfl

@[simp] theorem norm_positiveDilationSchatten {p : ℝ} (hp : 1 ≤ p)
    (T : TauCeti.SchattenEnd ℂ H p hp) : ‖positiveDilationSchatten hp T‖ = 2 * ‖T‖ := by
  simp only [TauCeti.SchattenSpace.norm_def, toContinuousLinearMap_positiveDilationSchatten,
    gauge_schatten_positiveDilation, ENNReal.toReal_mul, ENNReal.toReal_ofNat]

private lemma positiveDilation_comp_eq (S T : H →L[ℂ] H) :
    positiveDilation S ∘L positiveDilation T =
      dilationEmbed S ∘L ((S†) ∘L T + S.modulus ∘L T.modulus) ∘L (dilationEmbed T)† := by
  rw [positiveDilation_eq_dilationEmbed S, positiveDilation_eq_dilationEmbed T,
    ContinuousLinearMap.comp_assoc (dilationEmbed S), ContinuousLinearMap.comp_assoc S.modulus,
    ← ContinuousLinearMap.comp_assoc ((dilationEmbed S)†),
    adjoint_dilationEmbed_comp_dilationEmbed, ContinuousLinearMap.add_comp,
    ContinuousLinearMap.comp_add, ContinuousLinearMap.id_comp,
    ← ContinuousLinearMap.comp_assoc S.modulus, ← ContinuousLinearMap.comp_assoc S.modulus,
    S.modulus_comp_adjoint_polarFactor, ContinuousLinearMap.comp_assoc (S†),
    ← ContinuousLinearMap.comp_assoc T.polarFactor, T.polarFactor_comp_modulus]
  simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_assoc]

private lemma modulus_comp_modulus_factor_identities (S T : H →L[ℂ] H) :
    S ∘L T† = S.polarFactor ∘L (S.modulus ∘L T.modulus) ∘L T.polarFactor† ∧
      S.modulus ∘L T.modulus = (S.polarFactor†) ∘L (S ∘L T†) ∘L T.polarFactor := by
  have hT' : (T†) ∘L T.polarFactor = T.modulus := by
    simpa only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
      ContinuousLinearMap.adjoint_modulus] using congrArg ContinuousLinearMap.adjoint
      T.adjoint_polarFactor_comp
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [← S.polarFactor_comp_modulus, ← T.modulus_comp_adjoint_polarFactor]
    simp only [ContinuousLinearMap.comp_assoc]
  · rw [← ContinuousLinearMap.comp_assoc (S.polarFactor†),
      ← ContinuousLinearMap.comp_assoc (S.polarFactor†), S.adjoint_polarFactor_comp,
      ContinuousLinearMap.comp_assoc S.modulus, hT']

/-- Off-diagonal Schatten gauge bound for products of `2 × 2` positive dilations (`1 ≤ r`). -/
theorem gauge_schatten_positiveDilation_comp_le (S T : H →L[ℂ] H) {r : ℝ} (hr : 1 ≤ r)
    (hST₁ : (TauCeti.OperatorIdealFamily.schatten ℂ r hr).gauge ((S†) ∘L T) ≠ ∞)
    (hST₂ : (TauCeti.OperatorIdealFamily.schatten ℂ r hr).gauge (S ∘L T†) ≠ ∞) :
    ((TauCeti.OperatorIdealFamily.schatten ℂ r hr).gauge
      (positiveDilation S ∘L positiveDilation T)).toReal ≤
      2 * (((TauCeti.OperatorIdealFamily.schatten ℂ r hr).gauge ((S†) ∘L T)).toReal +
        ((TauCeti.OperatorIdealFamily.schatten ℂ r hr).gauge (S ∘L T†)).toReal) := by
  set Φ := TauCeti.OperatorIdealFamily.schatten ℂ r hr
  obtain ⟨h1, h2⟩ := modulus_comp_modulus_factor_identities S T
  have hpi : ∀ U : H →L[ℂ] H, ‖U.polarFactor‖ₑ ≤ 1 := fun U ↦ by
    rw [eNorm_eq_nnNorm, ENNReal.coe_le_one_iff]
    exact_mod_cast opNorm_le_one_of_isPartialIsometry U.isPartialIsometry_polarFactor
  have hpi' : ∀ U : H →L[ℂ] H, ‖U.polarFactor†‖ₑ ≤ 1 :=
    fun U ↦ by rw [← ofReal_norm, LinearIsometryEquiv.norm_map, ofReal_norm]; exact hpi U
  have hmod_eq : Φ.gauge (S.modulus ∘L T.modulus) = Φ.gauge (S ∘L T†) := le_antisymm
    (h2 ▸ (Φ.gauge_comp_le _ _ _).trans
      (by simpa using mul_le_mul' (mul_le_mul' (hpi' S) le_rfl) (hpi T)))
    (h1 ▸ (Φ.gauge_comp_le _ _ _).trans
      (by simpa using mul_le_mul' (mul_le_mul' (hpi S) le_rfl) (hpi' T)))
  have hV : ∀ U : H →L[ℂ] H, ‖dilationEmbed U‖ₑ ≤ ENNReal.ofReal (Real.sqrt 2) := fun U ↦ by
    rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (norm_dilationEmbed_le U)
  have hVT : ‖(dilationEmbed T)†‖ₑ ≤ ENNReal.ofReal (Real.sqrt 2) :=
    by rw [← ofReal_norm, LinearIsometryEquiv.norm_map, ofReal_norm]; exact hV T
  have hV_prod : ‖dilationEmbed S‖ₑ * ‖(dilationEmbed T)†‖ₑ ≤ 2 :=
    (mul_le_mul' (hV S) hVT).trans_eq (by rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
      Real.mul_self_sqrt zero_le_two, ENNReal.ofReal_ofNat])
  have hgauge : Φ.gauge (positiveDilation S ∘L positiveDilation T) ≤
      2 * (Φ.gauge ((S†) ∘L T) + Φ.gauge (S ∘L T†)) := by
    rw [positiveDilation_comp_eq, ← hmod_eq]
    exact ((Φ.gauge_comp_le _ _ _).trans_eq (by ring)).trans
      (mul_le_mul' hV_prod (Φ.gauge_add_le _ _))
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
    (ENNReal.add_ne_top.mpr ⟨hST₁, hST₂⟩)) hgauge).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_add hST₁ hST₂]

/-- Operator-norm bound for products of `2 × 2` positive dilations. -/
theorem opNorm_positiveDilation_comp_le (S T : H →L[ℂ] H) :
    ‖positiveDilation S ∘L positiveDilation T‖ ≤ 2 * (‖(S†) ∘L T‖ + ‖S ∘L T†‖) := by
  obtain ⟨h1, h2⟩ := modulus_comp_modulus_factor_identities S T
  have hpi : ∀ U : H →L[ℂ] H, ‖U.polarFactor‖ ≤ 1 := fun U ↦
    opNorm_le_one_of_isPartialIsometry U.isPartialIsometry_polarFactor
  have hpi' : ∀ U : H →L[ℂ] H, ‖U.polarFactor†‖ ≤ 1 := fun U ↦ by
    rw [LinearIsometryEquiv.norm_map]; exact hpi U
  have h3 : ∀ {A B C : H →L[ℂ] H}, ‖A‖ ≤ 1 → ‖C‖ ≤ 1 → ‖A ∘L B ∘L C‖ ≤ ‖B‖ := fun hA hC ↦
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hA
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left hC
        (norm_nonneg _))) (norm_nonneg _) zero_le_one)).trans_eq (by simp)
  have hmod_eq : ‖S.modulus ∘L T.modulus‖ = ‖S ∘L T†‖ :=
    le_antisymm (h2 ▸ h3 (hpi' S) (hpi T)) (h1 ▸ h3 (hpi S) (hpi' T))
  rw [positiveDilation_comp_eq]
  have hVT : ‖(dilationEmbed T)†‖ ≤ Real.sqrt 2 := by
    rw [LinearIsometryEquiv.norm_map]; exact norm_dilationEmbed_le T
  calc ‖dilationEmbed S ∘L ((S†) ∘L T + S.modulus ∘L T.modulus) ∘L (dilationEmbed T)†‖
      ≤ Real.sqrt 2 * ((‖(S†) ∘L T‖ + ‖S.modulus ∘L T.modulus‖) * Real.sqrt 2) :=
        (((dilationEmbed S).opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left
          (((S†) ∘L T + S.modulus ∘L T.modulus).opNorm_comp_le _) (norm_nonneg _))).trans
          (by gcongr; exacts [norm_dilationEmbed_le S, norm_add_le _ _])
    _ = 2 * (‖(S†) ∘L T‖ + ‖S ∘L T†‖) := by
        rw [hmod_eq, ← mul_assoc, mul_right_comm (Real.sqrt 2), Real.mul_self_sqrt zero_le_two]

/-- Admissibility of `(α_{ij})` in `S_p` under `positiveDilationSchatten`. -/
theorem isCarberyOrthogonal_positiveDilation {ι : Type*} {p : ℝ} (hp : 2 ≤ p)
    {T : ι → TauCeti.SchattenEnd ℂ H p (by linarith)} {α : Matrix ι ι ℝ}
    (hα : IsCarberyOrthogonal hp T α) :
    IsCarberyOrthogonal hp (fun j ↦ positiveDilationSchatten (by linarith) (T j)) α := by
  have hp1 : 1 ≤ p := by linarith
  have hne : ∀ A B : TauCeti.SchattenEnd ℂ H p hp1, schattenGauge (p := p / 2) (by linarith)
      (A.toContinuousLinearMap ∘L B.toContinuousLinearMap) ≠ ∞ := fun A B ↦ by
    simpa [TauCeti.OperatorIdealFamily.operatorGauge_apply] using
      (compSchattenHalf hp A B).gauge_lt_top.ne
  have hcomp : ∀ i j, ‖compSchattenHalf hp (positiveDilationSchatten hp1 (T i))
      (positiveDilationSchatten hp1 (T j))‖ ≤
      α i j ^ 2 * ‖positiveDilationSchatten hp1 (T i)‖ *
        ‖positiveDilationSchatten hp1 (T j)‖ := fun i j ↦ by
    rw [norm_compSchattenHalf_eq_toReal_gauge, toContinuousLinearMap_positiveDilationSchatten,
      toContinuousLinearMap_positiveDilationSchatten, norm_positiveDilationSchatten,
      norm_positiveDilationSchatten]
    have hST₁ := hne (T i).adjoint (T j); have hST₂ := hne (T i) (T j).adjoint
    rw [TauCeti.SchattenSpace.toContinuousLinearMap_adjoint] at hST₁ hST₂
    have hbound := gauge_schatten_positiveDilation_comp_le
      (T i).toContinuousLinearMap (T j).toContinuousLinearMap (by linarith) hST₁ hST₂
    rw [← TauCeti.SchattenSpace.toContinuousLinearMap_adjoint,
      ← TauCeti.SchattenSpace.toContinuousLinearMap_adjoint,
      ← norm_compSchattenHalf_eq_toReal_gauge hp (T i).adjoint (T j),
      ← norm_compSchattenHalf_eq_toReal_gauge hp (T i) (T j).adjoint] at hbound
    linarith [hα.norm_adjoint_comp_le i j, hα.norm_comp_adjoint_le i j]
  have hadj : ∀ k, (positiveDilationSchatten hp1 (T k)).adjoint =
      positiveDilationSchatten hp1 (T k) := fun k ↦ by
    ext1; rw [TauCeti.SchattenSpace.toContinuousLinearMap_adjoint,
      toContinuousLinearMap_positiveDilationSchatten,
      (isPositive_positiveDilation _).isSelfAdjoint.adjoint_eq]
  rw [isCarberyOrthogonal_iff]
  exact ⟨hα.isSymm, fun i j ↦ hα.mem_Icc i j, fun i j ↦ by rw [hadj j]; exact hcomp i j,
    fun i j ↦ by rw [hadj i]; exact hcomp i j⟩

/-- Admissibility of `(α_{ij})` in operator norm under `positiveDilation`. -/
theorem isCarberyOrthogonalOpNorm_positiveDilation {ι : Type*}
    {T : ι → H →L[ℂ] H} {α : Matrix ι ι ℝ} (hα : IsCarberyOrthogonalOpNorm T α) :
    IsCarberyOrthogonalOpNorm (fun j ↦ positiveDilation (T j)) α := by
  have hcomp : ∀ i j, ‖positiveDilation (T i) ∘L positiveDilation (T j)‖ ≤
      α i j ^ 2 * ‖positiveDilation (T i)‖ * ‖positiveDilation (T j)‖ := fun i j ↦ by
    rw [opNorm_positiveDilation, opNorm_positiveDilation]
    linarith [opNorm_positiveDilation_comp_le (T i) (T j),
      hα.norm_adjoint_comp_le i j, hα.norm_comp_adjoint_le i j]
  rw [isCarberyOrthogonalOpNorm_iff]
  exact ⟨hα.isSymm, fun i j ↦ hα.mem_Icc i j,
    fun i j ↦ by rw [(isPositive_positiveDilation (T j)).isSelfAdjoint.adjoint_eq]; exact hcomp i j,
    fun i j ↦ by rw [(isPositive_positiveDilation (T i)).isSelfAdjoint.adjoint_eq]; exact hcomp i j⟩

end PositiveDilation

/-! ### Section 3: Off-Diagonal Block Inequalities -/

section OffDiagonal

private lemma inv_sqrt_two_mul_star_self :
    ((Real.sqrt 2)⁻¹ : ℂ) * starRingEnd ℂ ((Real.sqrt 2)⁻¹ : ℂ) = (2 : ℂ)⁻¹ := by
  rw [← Complex.ofReal_inv, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
    Real.mul_self_sqrt zero_le_two, Complex.ofReal_inv, Complex.ofReal_ofNat]

private lemma norm_inv_sqrt_two_smul_toLp {x y : H} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖((Real.sqrt 2)⁻¹ : ℂ) • WithLp.toLp 2 (x, y)‖ = 1 := by
  rw [norm_smul, ← Complex.ofReal_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), ← sq_eq_sq₀ (by positivity) zero_le_one, mul_pow,
    WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd, hx, hy, inv_pow,
    Real.sq_sqrt zero_le_two]; norm_num

private lemma offDiag_finset_sum_le_kyFanGauge {ι : Type*} [CompleteSpace H] {A B C : H →L[ℂ] H}
    (hM : (block2x2 A B (B†) C).IsPositive) {e f : ι → H} (he : Orthonormal ℂ e)
    (hf : Orthonormal ℂ f) {σ : ι → ℝ} (hB : ∀ i, B (e i) = (σ i : ℂ) • f i) (s : Finset ι) :
    2 * ∑ i ∈ s, σ i ≤ ((block2x2 A B (B†) C).kyFanGauge s.card : ℝ) := by
  set M := block2x2 A B (B†) C
  let w : s → WithLp 2 (H × H) := fun i ↦ ((Real.sqrt 2)⁻¹ : ℂ) • WithLp.toLp 2 (f i, e i)
  let v : s → WithLp 2 (H × H) := fun i ↦ ((Real.sqrt 2)⁻¹ : ℂ) • WithLp.toLp 2 (f i, -e i)
  have hw : Orthonormal ℂ w := ⟨fun i ↦ norm_inv_sqrt_two_smul_toLp (hf.1 i) (he.1 i),
    fun i j hij ↦ by simp only [w, inner_smul_left, inner_smul_right, WithLp.prod_inner_apply,
      hf.2 (Subtype.coe_ne_coe.mpr hij), he.2 (Subtype.coe_ne_coe.mpr hij), add_zero, mul_zero]⟩
  have hdiff : ∀ i : s, ⟪w i, M (w i)⟫_ℂ - ⟪v i, M (v i)⟫_ℂ = ((2 * σ i : ℝ) : ℂ) := fun i ↦ by
    have hB1 : ⟪f i, B (e i)⟫_ℂ = (σ i : ℂ) := by
      rw [hB i, inner_smul_right, inner_self_eq_norm_sq_to_K, hf.1 i]; simp
    have hB2 : ⟪e i, (B†) (f i)⟫_ℂ = (σ i : ℂ) := by
      rw [ContinuousLinearMap.adjoint_inner_right, hB i, inner_smul_left,
        inner_self_eq_norm_sq_to_K, hf.1 i, Complex.conj_ofReal]; simp
    simp only [w, v, M, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc,
      inv_sqrt_two_mul_star_self, inner_block2x2_apply, map_neg, inner_neg_left,
      inner_neg_right, neg_neg, hB1, hB2]; push_cast; ring
  calc 2 * ∑ i ∈ s, σ i = ∑ i : s, 2 * σ i := by rw [Finset.mul_sum, ← Finset.sum_coe_sort]
    _ ≤ ∑ i : s, Complex.re ⟪w i, M (w i)⟫_ℂ := Finset.sum_le_sum fun i _ ↦ by
        have hre := congrArg Complex.re (hdiff i)
        simp only [Complex.sub_re, Complex.ofReal_re] at hre
        linarith [show 0 ≤ Complex.re ⟪v i, M (v i)⟫_ℂ from hM.re_inner_nonneg_right (v i)]
    _ ≤ ‖∑ i : s, ⟪w i, M (w i)⟫_ℂ‖ := by rw [← Complex.re_sum]; exact Complex.re_le_norm _
    _ ≤ (M.kyFanGauge s.card : ℝ) := by
        simpa only [Fintype.card_coe] using M.norm_sum_inner_le_kyFanGauge hw hw

private lemma offDiag_kyFanGauge_le [CompleteSpace H] {A B C : H →L[ℂ] H}
    (hM : (block2x2 A B (B†) C).IsPositive) (hBc : IsCompactOperator B) (k : ℕ) :
    2 * (B.kyFanGauge k : ℝ) ≤ ((block2x2 A B (B†) C).kyFanGauge k : ℝ) := by
  classical
  set M := block2x2 A B (B†) C
  obtain ⟨ι, e, f, σ, -, he, hf, _, hσ_tendsto, hB_sum, hB_sv⟩ :=
    hBc.exists_orthonormal_hasSum_rankOne
  have hBe : ∀ i : ι, B (e i) = (σ i : ℂ) • f i := fun i ↦
    (hB_sum.mapL (ContinuousLinearMap.apply ℂ H (e i))).unique
      ((hasSum_ite_eq i ((σ i : ℂ) • f i)).congr_fun fun j ↦ by
        by_cases hji : j = i
        · subst hji; simp [InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K, he.1 j]
        · simp [hji, InnerProductSpace.rankOne_apply, he.2 hji])
  let S_pos := (Finset.range k).filter fun n ↦ 0 < (B.singularValue n : ℝ)
  set m := S_pos.card
  have hm_le : m ≤ k := (Finset.card_filter_le _ _).trans_eq (Finset.card_range k)
  have hS_eq : S_pos = Finset.range m := Finset.eq_of_subset_of_card_le (fun n hn ↦ by
    rw [Finset.mem_range]; have hnk := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
    have hcard := Finset.card_le_card (s := Finset.range (n + 1)) (t := S_pos) fun j hj ↦ by
      rw [Finset.mem_range] at hj; rw [Finset.mem_filter] at hn ⊢
      exact ⟨Finset.mem_range.mpr (by omega), hn.2.trans_le
        (NNReal.coe_le_coe.2 (B.antitone_singularValue (by omega)))⟩
    rw [Finset.card_range] at hcard; omega) (by simp [m])
  rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
  · rw [ContinuousLinearMap.kyFanGauge_def, NNReal.coe_sum, Finset.sum_eq_zero, mul_zero]
    · exact NNReal.coe_nonneg _
    · intro n hn; have hnot : n ∉ S_pos := by rw [hS_eq, hm0]; simp
      simp only [S_pos, Finset.mem_filter, hn, true_and, not_lt] at hnot
      exact le_antisymm hnot (NNReal.coe_nonneg _)
  · set x : ℝ := TauCeti.decreasingRearrangement σ (m - 1)
    have hx_pos : 0 < x := (hB_sv (m - 1)).symm.trans_gt
      (Finset.mem_filter.mp (by rw [hS_eq, Finset.mem_range]; omega : m - 1 ∈ S_pos)).2
    have hfinU : {i : ι | x / 2 ≤ σ i}.Finite := by
      simpa only [Filter.eventually_cofinite, not_lt] using
        hσ_tendsto.eventually_lt_const (half_pos hx_pos)
    set U : Finset ι := hfinU.toFinset
    have hcard_ge : ∀ n < m,
        n + 1 ≤ (U.filter fun i ↦ TauCeti.decreasingRearrangement σ n ≤ σ i).card := by
      intro n hn; by_contra! hlt
      have hdn : x ≤ TauCeti.decreasingRearrangement σ n :=
        TauCeti.antitone_decreasingRearrangement (by omega)
      let F_gt := U.filter fun i ↦ TauCeti.decreasingRearrangement σ n ≤ σ i
      let D : Finset ℝ :=
        insert (x / 4) ((U \ F_gt).image fun i ↦ TauCeti.decreasingRearrangement σ n - σ i)
      set ε : ℝ := D.min' (Finset.insert_nonempty _ _)
      have hε_pos : 0 < ε := (Finset.lt_min'_iff _ _).mpr fun y hy ↦
        (Finset.mem_insert.mp hy).elim (fun h ↦ h ▸ by positivity) fun hy ↦ by
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
          simp only [F_gt, Finset.mem_sdiff, Finset.mem_filter, not_and, not_le] at hi
          linarith [hi.2 hi.1]
      have hε_le_x : ε ≤ x / 4 := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
      obtain ⟨t, ht_card, ht⟩ := (TauCeti.lt_decreasingRearrangement_iff
        hσ_tendsto.bddAbove_range_of_cofinite (by linarith) n).mp (sub_lt_self _ hε_pos)
      have ht_sub : t ⊆ F_gt := fun i hi ↦ by
        have hiU : i ∈ U := by rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]; linarith [ht i hi]
        simp only [F_gt, Finset.mem_filter, hiU, true_and]; by_contra hnot
        have hε_le : ε ≤ TauCeti.decreasingRearrangement σ n - σ i := Finset.min'_le _ _
          (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
            (Finset.mem_sdiff.mpr ⟨hiU, by simp [F_gt, hiU, hnot]⟩)))
        linarith [ht i hi]
      exact not_lt_of_ge (ht_card ▸ Finset.card_le_card ht_sub) hlt
    have hm_le_U : m ≤ U.card :=
      ((hcard_ge (m - 1) (by omega)).trans' (by omega)).trans (Finset.card_filter_le _ _)
    let eU : Fin U.card ≃ U := (Fintype.equivFinOfCardEq (Fintype.card_coe U)).symm
    let perm := Tuple.sortDesc fun j : Fin U.card ↦ σ (eU j)
    let g : Fin m ↪ ι := ⟨fun j ↦ (eU (perm ⟨j.1, j.2.trans_le hm_le_U⟩) : ι), fun _ _ h ↦
      Fin.ext (Fin.mk.inj (perm.injective (eU.injective (Subtype.ext h))))⟩
    have hg_ge : ∀ j : Fin m, TauCeti.decreasingRearrangement σ j.1 ≤ σ (g j) := fun j ↦ by
      by_contra! hlt
      let F_j := U.filter fun i ↦ TauCeti.decreasingRearrangement σ j.1 ≤ σ i
      have hcard_j : F_j.card ≤ j.1 := by
        simpa using Fintype.card_le_of_injective
          (fun i : F_j ↦ (⟨(perm.symm (eU.symm ⟨i.1, (Finset.mem_filter.mp i.2).1⟩)).1, by
            by_contra! hge
            have hle1 := Tuple.antitone_sortDesc (fun r : Fin U.card ↦ σ (eU r))
              (Fin.le_def.mpr hge : (⟨j.1, j.2.trans_le hm_le_U⟩ : Fin U.card) ≤
                perm.symm (eU.symm ⟨i.1, (Finset.mem_filter.mp i.2).1⟩))
            simp only [perm, Function.comp_apply, Equiv.apply_symm_apply] at hle1
            change σ i.1 ≤ σ (g j) at hle1; linarith [(Finset.mem_filter.mp i.2).2]⟩ : Fin j.1))
          fun _ _ h ↦ Subtype.ext <| Subtype.mk.inj <|
            eU.symm.injective <| perm.symm.injective <| Fin.ext <| Fin.mk.inj h
      exact not_lt_of_ge (hcard_ge j.1 j.2) (Nat.lt_succ_of_le hcard_j)
    set s : Finset ι := Finset.univ.image g
    have hsum_B : (B.kyFanGauge k : ℝ) =
        ∑ n ∈ Finset.range m, TauCeti.decreasingRearrangement σ n := by
      rw [ContinuousLinearMap.kyFanGauge_def, NNReal.coe_sum, ← Finset.sum_filter_add_sum_filter_not
        (Finset.range k) (fun n ↦ 0 < (B.singularValue n : ℝ)), Finset.sum_eq_zero fun n hn ↦
        le_antisymm (not_lt.mp (Finset.mem_filter.mp hn).2) (NNReal.coe_nonneg _), add_zero]
      change ∑ n ∈ S_pos, (B.singularValue n : ℝ) = _; rw [hS_eq]
      exact Finset.sum_congr rfl fun n _ ↦ hB_sv n
    calc 2 * (B.kyFanGauge k : ℝ)
        = 2 * ∑ j : Fin m, TauCeti.decreasingRearrangement σ j.1 := by rw [hsum_B, Finset.sum_range]
      _ ≤ 2 * ∑ i ∈ s, σ i := by
          rw [Finset.sum_image fun _ _ _ _ h ↦ g.injective h]; gcongr with j _; exact hg_ge j
      _ ≤ (M.kyFanGauge k : ℝ) := (offDiag_finset_sum_le_kyFanGauge hM he hf hBe s).trans (by
          rw [Finset.card_image_of_injective _ g.injective, Finset.card_fin]
          exact NNReal.coe_le_coe.2 (M.monotone_kyFanGauge hm_le))

private lemma schatten_rpow_tsum_le {p : ℝ} (hp : 1 ≤ p) {bseq m : ℕ → ℝ}
    (hb0 : ∀ n, 0 ≤ bseq n) (hm0 : ∀ n, 0 ≤ m n) (hb_anti : Antitone bseq)
    (hb_sum : Summable fun n ↦ bseq n ^ p) (hm_sum : Summable fun n ↦ m n ^ p)
    (hpref : ∀ k, 2 * ∑ n ∈ Finset.range k, bseq n ≤ ∑ n ∈ Finset.range k, m n) :
    2 * (∑' n, bseq n ^ p) ^ (1 / p) ≤ (∑' n, m n ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hcr := (convexOn_rpow hp).2
  have hconv : ConvexOn ℝ Set.univ (fun t : ℝ ↦ (max t 0) ^ p) :=
    ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ (Real.rpow_le_rpow (le_max_right _ 0) (max_le (by
      simp only [smul_eq_mul]; exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left u 0) ha)
        (mul_le_mul_of_nonneg_left (le_max_left v 0) hb)) (by positivity)) hp0.le).trans
      (hcr (le_max_right u 0) (le_max_right v 0) ha hb hab)⟩
  have hrange_le : ∀ N : ℕ,
      ∑ n ∈ Finset.range N, (2 * bseq n) ^ p ≤ ∑ n ∈ Finset.range N, m n ^ p := fun N ↦ by
    have hmaj := TauCeti.sum_map_le_of_prefixSum_le (m := N) (x := fun j : Fin N ↦ 2 * bseq j)
      (y := fun j : Fin N ↦ m j) (fun _ _ h ↦ mul_le_mul_of_nonneg_left (hb_anti h) zero_le_two)
      (fun k ↦ by
        rw [TauCeti.prefixSum_eq_sum_range k (fun n ↦ 2 * bseq n),
          TauCeti.prefixSum_eq_sum_range k m, ← Finset.mul_sum]; exact hpref (min k N))
      hconv (fun _ _ h ↦ Real.rpow_le_rpow (le_max_right _ 0) (max_le_max_right 0 h) hp0.le)
    rw [Fin.sum_univ_eq_sum_range (fun n ↦ (max (2 * bseq n) 0) ^ p),
      Fin.sum_univ_eq_sum_range (fun n ↦ (max (m n) 0) ^ p)] at hmaj
    simpa only [max_eq_left (mul_nonneg zero_le_two (hb0 _)), max_eq_left (hm0 _)] using hmaj
  have h2b_sum : Summable fun n ↦ (2 * bseq n) ^ p :=
    (hb_sum.mul_left (2 ^ p)).congr fun n ↦ (Real.mul_rpow zero_le_two (hb0 n)).symm
  have htsum_le : ∑' n, (2 * bseq n) ^ p ≤ ∑' n, m n ^ p := h2b_sum.tsum_le_of_sum_le fun s ↦
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_range_sup_succ s)
      fun _ _ _ ↦ Real.rpow_nonneg (mul_nonneg zero_le_two (hb0 _)) p).trans
      ((hrange_le _).trans (hm_sum.sum_le_tsum _ fun _ _ ↦ Real.rpow_nonneg (hm0 _) p))
  rw [show (2 : ℝ) = (2 ^ p) ^ (1 / p) by
      rw [← Real.rpow_mul zero_le_two, mul_one_div_cancel hp0.ne', Real.rpow_one],
    ← Real.mul_rpow (by positivity) (tsum_nonneg fun _ ↦ Real.rpow_nonneg (hb0 _) p)]
  refine Real.rpow_le_rpow (mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ Real.rpow_nonneg (hb0 _)
    p)) ?_ (one_div_nonneg.mpr hp0.le)
  rwa [← tsum_mul_left, ← tsum_congr fun n ↦ Real.mul_rpow zero_le_two (hb0 n)]

private lemma summable_singularValue_rpow {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {p : ℝ} (hp : 1 ≤ p) {X : E →L[ℂ] E}
    (hX : schattenGauge hp X < ∞) : Summable fun n ↦ (X.singularValue n : ℝ) ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rw [schattenGauge, TauCeti.OperatorIdealFamily.gauge_schatten] at hX
  have hne : (∑' n, (X.singularValue n : ℝ≥0∞) ^ p) ≠ ∞ := fun htop ↦ by
    rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp0)] at hX; exact lt_irrefl _ hX
  exact (ENNReal.summable_toReal hne).congr fun n ↦ by rw [← ENNReal.toReal_rpow]; rfl

private lemma toReal_schattenGauge_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {p : ℝ} (hp : 1 ≤ p) (X : E →L[ℂ] E) :
    (schattenGauge hp X).toReal = (∑' n, (X.singularValue n : ℝ) ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rw [schattenGauge, TauCeti.OperatorIdealFamily.gauge_schatten, ← ENNReal.toReal_rpow,
    ENNReal.tsum_toReal_eq (fun _ ↦ ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.coe_ne_top)]
  congr 1; exact tsum_congr fun n ↦ by rw [← ENNReal.toReal_rpow]; rfl

/-- **Lemma 2.1 (Off-diagonal Schatten bound):** if `M = [[A, B], [B†, C]] ≥ 0` on
`WithLp 2 (H × H)` and `1 ≤ p`, then `2 ‖B‖_{S_p} ≤ ‖M‖_{S_p}`. -/
theorem offDiag_schatten_le [CompleteSpace H] (A B C : H →L[ℂ] H)
    (hM : (block2x2 A B (B†) C).IsPositive) {p : ℝ} (hp : 1 ≤ p) :
    2 * (TauCeti.OperatorIdealFamily.schatten ℂ p hp).gauge B ≤
      (TauCeti.OperatorIdealFamily.schatten ℂ p hp).gauge (block2x2 A B (B†) C) := by
  set M := block2x2 A B (B†) C; change 2 * schattenGauge hp B ≤ schattenGauge hp M
  by_cases hM_top : schattenGauge hp M = ∞
  · rw [hM_top]; exact le_top
  have hM_lt : schattenGauge hp M < ∞ := lt_top_iff_ne_top.mpr hM_top
  let π₁ : WithLp 2 (H × H) →L[ℂ] H := WithLp.fstL 2 ℂ H H
  let ι₂ : H →L[ℂ] WithLp 2 (H × H) :=
    (WithLp.prodContinuousLinearEquiv 2 ℂ H H).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.inr ℂ H H
  have hπ₁ : ‖π₁‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2 z]
    simp only [π₁, WithLp.fstL_apply]; nlinarith [sq_nonneg ‖(WithLp.ofLp z).2‖]
  have hι₂ : ‖ι₂‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), one_mul,
      WithLp.prod_norm_sq_eq_of_L2 (ι₂ y)]; dsimp [ι₂]; simp
  have hB_lt : schattenGauge hp B < ∞ := by
    have h1 : ‖π₁‖ₑ ≤ 1 := by rw [eNorm_eq_nnNorm, ENNReal.coe_le_one_iff]; exact_mod_cast hπ₁
    have h2 : ‖ι₂‖ₑ ≤ 1 := by rw [eNorm_eq_nnNorm, ENNReal.coe_le_one_iff]; exact_mod_cast hι₂
    refine ((congrArg (schattenGauge hp) (by ext y; simp [π₁, ι₂, M] : B = π₁ ∘L M ∘L ι₂)).trans_le
      (((TauCeti.OperatorIdealFamily.schatten ℂ p hp).gauge_comp_le _ _ _).trans
        (by simpa using mul_le_mul' (mul_le_mul' h1 le_rfl) h2))).trans_lt hM_lt
  have hBc : IsCompactOperator B := TauCeti.isCompactOperator_of_gauge_schatten_lt_top hp hB_lt
  rw [← ENNReal.ofReal_toReal hM_lt.ne, ← ENNReal.ofReal_toReal hB_lt.ne]
  nth_rw 1 [← ENNReal.ofReal_ofNat]
  rw [← ENNReal.ofReal_mul zero_le_two, toReal_schattenGauge_eq hp B, toReal_schattenGauge_eq hp M]
  exact ENNReal.ofReal_le_ofReal (schatten_rpow_tsum_le hp (fun _ ↦ NNReal.coe_nonneg _)
    (fun _ ↦ NNReal.coe_nonneg _) (fun _ _ h ↦ NNReal.coe_le_coe.2 (B.antitone_singularValue h))
    (summable_singularValue_rpow hp hB_lt) (summable_singularValue_rpow hp hM_lt) fun k ↦ by
      simpa only [ContinuousLinearMap.kyFanGauge_def, NNReal.coe_sum] using
        offDiag_kyFanGauge_le hM hBc k)

/-- **Off-diagonal operator-norm bound:** if `M = [[A, B], [B†, C]] ≥ 0` on `WithLp 2 (H × H)`,
then `2 ‖B‖ ≤ ‖M‖`. -/
theorem offDiag_opNorm_le [CompleteSpace H] (A B C : H →L[ℂ] H)
    (hM : (block2x2 A B (B†) C).IsPositive) : 2 * ‖B‖ ≤ ‖block2x2 A B (B†) C‖ := by
  set M := block2x2 A B (B†) C
  rw [show 2 * ‖B‖ ≤ ‖M‖ ↔ ‖B‖ ≤ ‖M‖ / 2 by constructor <;> intro h <;> linarith]
  refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg (norm_nonneg M) zero_le_two) fun y ↦ ?_
  by_cases hBy : B y = 0
  · simp [hBy, mul_nonneg (div_nonneg (norm_nonneg M) zero_le_two) (norm_nonneg y)]
  have hBy_pos : 0 < ‖B y‖ := norm_pos_iff.mpr hBy
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr fun h ↦ hBy (by rw [h, map_zero])
  have hunit : ∀ u : H, 0 < ‖u‖ → ‖((‖u‖⁻¹ : ℝ) : ℂ) • u‖ = 1 := fun u hu ↦ by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      inv_mul_cancel₀ hu.ne']
  set x : H := ((‖B y‖⁻¹ : ℝ) : ℂ) • B y; set y₀ : H := ((‖y‖⁻¹ : ℝ) : ℂ) • y
  set w : WithLp 2 (H × H) := ((Real.sqrt 2)⁻¹ : ℂ) • WithLp.toLp 2 (x, y₀)
  set v : WithLp 2 (H × H) := ((Real.sqrt 2)⁻¹ : ℂ) • WithLp.toLp 2 (x, -y₀)
  have hw_norm : ‖w‖ = 1 := norm_inv_sqrt_two_smul_toLp (hunit _ hBy_pos) (hunit _ hy_pos)
  have hB_inner : ⟪x, B y₀⟫_ℂ = ((‖B y‖ / ‖y‖ : ℝ) : ℂ) := by
    simp only [x, y₀, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal]
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    exact congrArg Complex.ofReal (by field_simp [hBy_pos.ne', hy_pos.ne'])
  have hB_adj_inner : ⟪y₀, (B†) x⟫_ℂ = ((‖B y‖ / ‖y‖ : ℝ) : ℂ) := by
    rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, hB_inner, Complex.conj_ofReal]
  have hdiff : ⟪w, M w⟫_ℂ - ⟪v, M v⟫_ℂ = ((2 * (‖B y‖ / ‖y‖) : ℝ) : ℂ) := by
    simp only [w, v, M, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc,
      inv_sqrt_two_mul_star_self, inner_block2x2_apply, map_neg, inner_neg_left,
      inner_neg_right, neg_neg, hB_inner, hB_adj_inner]; push_cast; ring
  have h1 : 2 * (‖B y‖ / ‖y‖) ≤ ‖M‖ := by
    have hre := congrArg Complex.re hdiff; simp only [Complex.sub_re, Complex.ofReal_re] at hre
    exact (show 2 * (‖B y‖ / ‖y‖) ≤ Complex.re ⟪w, M w⟫_ℂ by
      linarith [show 0 ≤ Complex.re ⟪v, M v⟫_ℂ from hM.re_inner_nonneg_right v]).trans <|
      (Complex.re_le_norm _).trans <| (norm_inner_le_norm w (M w)).trans <|
        by rw [hw_norm, one_mul]; simpa [hw_norm] using M.le_opNorm w
  rw [mul_div_assoc', div_le_iff₀ hy_pos] at h1
  rw [div_mul_eq_mul_div, le_div_iff₀ zero_lt_two]; linarith

end OffDiagonal

/-! ### Section 4: Endpoint $p = \infty$ Carbery Inequality -/

section EndpointOpNorm

open scoped Matrix.Norms.L2Operator

private def clmPow (T : H →L[ℂ] H) (n : ℕ) : H →L[ℂ] H :=
  Nat.rec (motive := fun _ ↦ H →L[ℂ] H) (ContinuousLinearMap.id ℂ H) (fun _ ih ↦ ih ∘L T) n
private lemma clmPow_zero (T : H →L[ℂ] H) : clmPow T 0 = ContinuousLinearMap.id ℂ H := rfl
private lemma clmPow_succ (T : H →L[ℂ] H) (n : ℕ) : clmPow T (n + 1) = clmPow T n ∘L T := rfl
attribute [irreducible] clmPow

private lemma norm_clmPow_le (T : H →L[ℂ] H) (n : ℕ) : ‖clmPow T n‖ ≤ ‖T‖ ^ n := Nat.rec
  (by rw [clmPow_zero, pow_zero]; exact ContinuousLinearMap.norm_id_le)
  (fun n ih ↦ by rw [clmPow_succ, pow_succ]; exact (ContinuousLinearMap.opNorm_comp_le
    (clmPow T n) T).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg T))) n

private lemma opNorm_cfc_sqrt_comp_self_comp_cfc_sqrt_le [CompleteSpace H] {A B : H →L[ℂ] H}
    (hA : A.IsPositive) (hB : B.IsPositive) : ‖CFC.sqrt B ∘L A ∘L CFC.sqrt B‖ ≤ ‖A ∘L B‖ := by
  set R := CFC.sqrt B; set S := R ∘L A ∘L R
  have hS_sa : IsSelfAdjoint S := by
    simp only [S, R, ContinuousLinearMap.isSelfAdjoint_iff', ContinuousLinearMap.adjoint_comp,
      adjoint_cfc_sqrt, hA.isSelfAdjoint.adjoint_eq, ContinuousLinearMap.comp_assoc]
  have hcomm : ∀ m : ℕ, clmPow S m ∘L S = S ∘L clmPow S m := fun m ↦ Nat.rec
    (by simp only [clmPow_zero, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id])
    (fun m ihm ↦ by rw [clmPow_succ, ihm, ContinuousLinearMap.comp_assoc, ihm]) m
  have hpow_two : ∀ k : ℕ, ‖clmPow S (2 ^ k)‖ = ‖S‖ ^ (2 ^ k) := Nat.rec
    (by rw [pow_zero, show (1 : ℕ) = 0 + 1 from rfl, clmPow_succ, clmPow_zero,
      ContinuousLinearMap.id_comp, pow_one])
    fun k ih ↦ by
      have hsplit : ∀ n : ℕ, clmPow S (2 * n) = clmPow S n ∘L clmPow S n := fun n ↦ Nat.rec
        (by simp only [Nat.mul_zero, clmPow_zero, ContinuousLinearMap.id_comp])
        (fun n ihn ↦ by
          rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, clmPow_succ, clmPow_succ, ihn,
            clmPow_succ, ContinuousLinearMap.comp_assoc (clmPow S n) (clmPow S n) S, hcomm n,
            ← ContinuousLinearMap.comp_assoc (clmPow S n) S (clmPow S n),
            ContinuousLinearMap.comp_assoc (clmPow S n ∘L S) (clmPow S n) S, hcomm n]) n
      have hsa_k : IsSelfAdjoint (clmPow S (2 ^ k)) := Nat.rec
        (motive := fun m ↦ IsSelfAdjoint (clmPow S m))
        (by rw [clmPow_zero, ContinuousLinearMap.isSelfAdjoint_iff']
            exact ContinuousLinearMap.adjoint_id)
        (fun n ihn ↦ by rw [clmPow_succ, ContinuousLinearMap.isSelfAdjoint_iff',
          ContinuousLinearMap.adjoint_comp, ihn.adjoint_eq, hS_sa.adjoint_eq, hcomm n]) (2 ^ k)
      rw [pow_succ' 2 k, hsplit, pow_mul', sq]; conv_lhs => arg 1; arg 1; rw [← hsa_k.adjoint_eq]
      rw [ContinuousLinearMap.norm_adjoint_comp_self, ih]
  have hR2 : R ∘L R = B := cfc_sqrt_comp_self_of_isPositive hB
  have hpow_fac : ∀ m : ℕ, clmPow S (m + 1) = R ∘L clmPow (A ∘L B) m ∘L (A ∘L R) := fun m ↦ Nat.rec
    (by rw [clmPow_succ, clmPow_zero, clmPow_zero, ContinuousLinearMap.id_comp,
      ContinuousLinearMap.id_comp])
    (fun m ih ↦ by
      rw [clmPow_succ, ih, clmPow_succ, ← hR2]
      simp only [S, ContinuousLinearMap.comp_assoc]) m
  by_contra! hlt
  have hS_pos : 0 < ‖S‖ := (norm_nonneg _).trans_lt hlt
  set r : ℝ := ‖A ∘L B‖ / ‖S‖; set C : ℝ := ‖R‖ * ‖A ∘L R‖
  have hbound : ∀ k : ℕ, ‖S‖ ≤ C * r ^ (2 ^ k - 1) := fun k ↦ by
    set N := 2 ^ k - 1
    have h1 : ‖S‖ * ‖S‖ ^ N ≤ C * ‖A ∘L B‖ ^ N := by
      rw [← pow_succ']; have hNk : N + 1 = 2 ^ k := Nat.sub_add_cancel (Nat.one_le_two_pow (n := k))
      rw [hNk, ← hpow_two, ← hNk, hpow_fac N]
      exact (ContinuousLinearMap.opNorm_comp_le R _).trans <|
        (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_right (norm_clmPow_le (A ∘L B) N) (norm_nonneg _)))
          (norm_nonneg R)).trans_eq (by dsimp only [C]; ring)
    simpa only [mul_div_assoc, div_pow, r] using (le_div_iff₀ (pow_pos hS_pos N)).mpr h1
  have htend : Filter.Tendsto (fun k : ℕ ↦ C * r ^ (2 ^ k - 1)) Filter.atTop (nhds 0) := by
    have hsub : Filter.Tendsto (fun k : ℕ ↦ 2 ^ k - 1) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun m ↦ ⟨m + 1, fun k hk ↦
        Nat.le_sub_of_add_le (by have := Nat.lt_two_pow_self (n := k); omega)⟩
    simpa using tendsto_const_nhds.mul ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (div_nonneg (norm_nonneg _) hS_pos.le) ((div_lt_one hS_pos).mpr hlt)).comp hsub)
  linarith [ge_of_tendsto htend (Filter.Eventually.of_forall hbound)]

/-- **Endpoint `p = ∞` Carbery inequality for positive operators:** for a finite positive family
`T_j ≥ 0` satisfying `IsCarberyOrthogonalOpNorm T α`,
`‖∑_j T_j‖ ≤ ‖(α_{ij})‖_{ℓ_2 → ℓ_2} * sup_j ‖T_j‖`. -/
theorem carbery_opNorm_sum_le_of_isPositive {ι : Type*} [Fintype ι] [DecidableEq ι]
    [CompleteSpace H] (T : ι → H →L[ℂ] H) (hpos : ∀ j, (T j).IsPositive)
    {α : Matrix ι ι ℝ} (hα : IsCarberyOrthogonalOpNorm T α) :
    ‖∑ j, T j‖ ≤ ‖alphaPowMatrix α 1‖ * (⨆ j, ‖T j‖) := by
  set M : ℝ := ⨆ j, ‖T j‖
  have hM_nn : 0 ≤ M := Real.iSup_nonneg fun j ↦ norm_nonneg _
  have hM_le : ∀ j, ‖T j‖ ≤ M := fun j ↦ le_ciSup (Set.finite_range fun k ↦ ‖T k‖).bddAbove j
  have hentry : ∀ i j, ‖(blockGramOp T).piLpEntry i j‖ ≤ (M • alphaPowMatrix α 1) i j :=
    fun i j ↦ by
      rw [piLpEntry_blockGramOp, Matrix.smul_apply, smul_eq_mul, alphaPowMatrix_one,
        ← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM_nn (hα.nonneg i j))]
      calc ‖CFC.sqrt (T i) ∘L CFC.sqrt (T j)‖ ^ 2
          = ‖CFC.sqrt (T j) ∘L T i ∘L CFC.sqrt (T j)‖ := by
            rw [sq, ← ContinuousLinearMap.norm_adjoint_comp_self]
            simp only [ContinuousLinearMap.adjoint_comp, adjoint_cfc_sqrt,
              ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc (CFC.sqrt (T i)),
              cfc_sqrt_comp_self_of_isPositive (hpos i)]
        _ ≤ ‖T i ∘L (T j)†‖ := by
            rw [(hpos j).isSelfAdjoint.adjoint_eq]
            exact opNorm_cfc_sqrt_comp_self_comp_cfc_sqrt_le (hpos i) (hpos j)
        _ ≤ (M * α i j) ^ 2 := by
            have h2 : α i j ^ 2 * ‖T i‖ * ‖T j‖ ≤ α i j ^ 2 * M * M := by gcongr <;> exact hM_le _
            linarith [hα.norm_comp_adjoint_le i j, show α i j ^ 2 * M * M = (M * α i j) ^ 2 by ring]
  exact ((opNorm_blockGramOp_eq hpos).symm.trans_le
    (opNorm_piLp_le_of_piLpEntry_le _ _ hentry)).trans_eq
    (by rw [norm_smul, Real.norm_of_nonneg hM_nn, mul_comm])

/-- **Endpoint `p = ∞` Carbery inequality for arbitrary bounded operators:** for any finite family
`T_j : H →L[ℂ] H` satisfying `IsCarberyOrthogonalOpNorm T α`,
`‖∑_j T_j‖ ≤ ‖(α_{ij})‖_{ℓ_2 → ℓ_2} * sup_j ‖T_j‖`. -/
theorem carbery_opNorm_sum_le {ι : Type*} [Fintype ι] [DecidableEq ι] [CompleteSpace H]
    (T : ι → H →L[ℂ] H) {α : Matrix ι ι ℝ} (hα : IsCarberyOrthogonalOpNorm T α) :
    ‖∑ j, T j‖ ≤ ‖alphaPowMatrix α 1‖ * (⨆ j, ‖T j‖) := by
  let P : ι → WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) := fun j ↦ positiveDilation (T j)
  have hP_pos : (∑ j, P j).IsPositive := ContinuousLinearMap.nonneg_iff_isPositive.mp
    (Finset.sum_nonneg fun j _ ↦ ContinuousLinearMap.nonneg_iff_isPositive.mpr
      (isPositive_positiveDilation (T j)))
  have hP_bound := carbery_opNorm_sum_le_of_isPositive P (fun j ↦ isPositive_positiveDilation (T j))
    (isCarberyOrthogonalOpNorm_positiveDilation hα)
  have hoff : 2 * ‖∑ j, T j‖ ≤ ‖∑ j, P j‖ := by
    rw [show ∑ j, P j = block2x2 (∑ j, (T j†).modulus) (∑ j, T j) ((∑ j, T j)†)
      (∑ j, (T j).modulus) by rw [positiveDilation_sum, map_sum]] at hP_pos ⊢
    exact offDiag_opNorm_le _ _ _ hP_pos
  rw [show (⨆ j, ‖P j‖) = 2 * (⨆ j, ‖T j‖) by
    simp_rw [P, opNorm_positiveDilation]; exact (Real.mul_iSup_of_nonneg zero_le_two _).symm]
    at hP_bound; linarith

theorem carbery_opNorm_fin_sum_le [CompleteSpace H] (N : ℕ) (T : Fin N → H →L[ℂ] H)
    {α : Matrix (Fin N) (Fin N) ℝ} (hα : IsCarberyOrthogonalOpNorm T α) :
    ‖∑ j, T j‖ ≤ ‖alphaPowMatrix α 1‖ * (⨆ j, ‖T j‖) := carbery_opNorm_sum_le T hα

end EndpointOpNorm

end Papers.arxiv_2606_04116
