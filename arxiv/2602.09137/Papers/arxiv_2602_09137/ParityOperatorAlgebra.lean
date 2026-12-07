module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dušan Božić, Anubhav Dwivedi, Mihailo R.
   Jovanović, "From oblique-wave forcing to streak reinforcement: A perturbation-based
   frequency-response framework", arXiv:2602.09137 (v3), https://arxiv.org/abs/2602.09137, DOI:
   https://doi.org/10.1103/sgrw-g148. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Papers.arxiv_2602_09137.ChannelOperators
public import Papers.arxiv_2602_09137.ParitySpaces

/-!
# Wall-Normal Parity Involution, Even/Odd Operator Algebra, and Singular-Vector Parity

Formalization of the parity involution `Π`, definite-parity projections `P₊` and `P₋`, even and
odd operator predicates (`IsEvenOp`, `IsOddOp`, `IsEvenLinear`, `IsOddLinear`), algebraic
composition, inversion, `List` product, and adjoint parity rules, definite parity of simple
eigenfunctions and singular vectors, and parity selection for `S_{2k_z}⁻¹ C_{p,2k_z} L_{2k_z}⁻¹`.

## Source correspondence

* Appendix F (`\label{app.ParityOp}`, `\label{eq.ParEven}`, `\label{eq.ParOdd}`,
  lines 2379–2426) and Section 3.3 (`\label{sec.streak-shape}`) of `arXiv:2602.09137v3`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2602_09137

open Complex Filter MeasureTheory Set
open scoped InnerProductSpace

/-! ### Section 1: Parity Involution and Definite-Parity Projections -/

section ParityInvolution

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Bounded complex-linear operator `P` that is involutive and Hermitian symmetric. -/
def IsParityInvolution (P : H →L[ℂ] H) : Prop :=
  P.comp P = ContinuousLinearMap.id ℂ H ∧ (P : H →ₗ[ℂ] H).IsSymmetric

/-- Characterization of `IsParityInvolution` as involutivity and symmetry. -/
theorem isParityInvolution_iff (P : H →L[ℂ] H) :
    IsParityInvolution P ↔
      P.comp P = ContinuousLinearMap.id ℂ H ∧ (P : H →ₗ[ℂ] H).IsSymmetric := Iff.rfl
/-- Applying a parity involution twice returns the original vector. -/
theorem IsParityInvolution.apply_apply {P : H →L[ℂ] H} (hP : IsParityInvolution P) (x : H) :
    P (P x) = x := DFunLike.congr_fun hP.1 x
/-- Symmetry of a parity involution inside the inner product: `⟪P x, y⟫ = ⟪x, P y⟫`. -/
theorem IsParityInvolution.inner_left_right {P : H →L[ℂ] H} (hP : IsParityInvolution P)
    (x y : H) : ⟪P x, y⟫_ℂ = ⟪x, P y⟫_ℂ := hP.2 x y
/-- Unitary preservation of inner products by a parity involution. -/
theorem IsParityInvolution.inner_map_map {P : H →L[ℂ] H} (hP : IsParityInvolution P)
    (x y : H) : ⟪P x, P y⟫_ℂ = ⟪x, y⟫_ℂ := by rw [hP.inner_left_right, hP.apply_apply]
/-- A parity involution preserves vector norms. -/
theorem IsParityInvolution.norm_map {P : H →L[ℂ] H} (hP : IsParityInvolution P) (x : H) :
    ‖P x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_re_inner (𝕜 := ℂ),
    norm_sq_eq_re_inner (𝕜 := ℂ), hP.inner_map_map]
/-- On a Hilbert space, a parity involution equals its own adjoint. -/
theorem IsParityInvolution.adjoint_eq [CompleteSpace H] {P : H →L[ℂ] H}
    (hP : IsParityInvolution P) : P.adjoint = P := hP.2.clm_adjoint_eq

/-- Every eigenvalue of a parity involution on a nonzero eigenvector is `+1` or `-1`. -/
theorem IsParityInvolution.eigenvalue_eq_one_or_neg_one {P : H →L[ℂ] H}
    (hP : IsParityInvolution P) {μ : ℂ} {x : H} (hx : x ≠ 0) (heig : P x = μ • x) :
    μ = 1 ∨ μ = -1 := by
  have hsq : (μ ^ 2 - 1) • x = 0 := by
    have hx2 : P (P x) = μ ^ 2 • x := by rw [heig, map_smul, heig, smul_smul, pow_two]
    rw [hP.apply_apply] at hx2; rw [sub_smul, one_smul, ← hx2, sub_self]
  rcases smul_eq_zero.1 hsq with hμ | h0
  · exact sq_eq_one_iff.1 (sub_eq_zero.1 hμ)
  · exact False.elim (hx h0)

/-- Even vectors (`P f = f`) and odd vectors (`P g = -g`) are orthogonal. -/
theorem IsParityInvolution.inner_eq_zero_of_even_odd {P : H →L[ℂ] H}
    (hP : IsParityInvolution P) {f g : H} (hf : P f = f) (hg : P g = -g) : ⟪f, g⟫_ℂ = 0 := by
  have hneg : ⟪f, g⟫_ℂ = -⟪f, g⟫_ℂ := by
    calc ⟪f, g⟫_ℂ = ⟪P f, g⟫_ℂ := by rw [hf]
      _ = ⟪f, P g⟫_ℂ := hP.inner_left_right f g
      _ = -⟪f, g⟫_ℂ := by rw [hg, inner_neg_right]
  exact (mul_eq_zero.1 (by linear_combination hneg : (2 : ℂ) * ⟪f, g⟫_ℂ = 0)).resolve_left
    (by norm_num)

/-- Even-parity projection `(1 / 2) • (I + P)` associated with a parity involution `P`. -/
def evenProj (P : H →L[ℂ] H) : H →L[ℂ] H := (1 / 2 : ℂ) • (ContinuousLinearMap.id ℂ H + P)
/-- Odd-parity projection `(1 / 2) • (I - P)` associated with a parity involution `P`. -/
def oddProj (P : H →L[ℂ] H) : H →L[ℂ] H := (1 / 2 : ℂ) • (ContinuousLinearMap.id ℂ H - P)

/-- Pointwise action of `evenProj P`. -/
@[simp, grind =] theorem evenProj_apply (P : H →L[ℂ] H) (x : H) :
    evenProj P x = (1 / 2 : ℂ) • (x + P x) := rfl
/-- Pointwise action of `oddProj P`. -/
@[simp, grind =] theorem oddProj_apply (P : H →L[ℂ] H) (x : H) :
    oddProj P x = (1 / 2 : ℂ) • (x - P x) := rfl

/-- The even and odd projections sum to the identity operator. -/
theorem evenProj_add_oddProj (P : H →L[ℂ] H) :
    evenProj P + oddProj P = ContinuousLinearMap.id ℂ H := by
  ext x; simp only [add_apply, evenProj_apply, oddProj_apply, ContinuousLinearMap.id_apply,
    ← smul_add, add_add_sub_cancel, ← two_smul ℂ x, smul_smul]; norm_num
/-- Every vector in the range of `evenProj P` is fixed by `P`. -/
theorem apply_evenProj {P : H →L[ℂ] H} (hP : IsParityInvolution P) (x : H) :
    P (evenProj P x) = evenProj P x := by
  simp only [evenProj_apply, map_smul, map_add, hP.apply_apply, add_comm]
/-- Every vector in the range of `oddProj P` is negated by `P`. -/
theorem apply_oddProj {P : H →L[ℂ] H} (hP : IsParityInvolution P) (x : H) :
    P (oddProj P x) = -oddProj P x := by
  simp only [oddProj_apply, map_smul, map_sub, hP.apply_apply, ← smul_neg, neg_sub]
/-- `evenProj P` is idempotent. -/
theorem evenProj_comp_evenProj {P : H →L[ℂ] H} (hP : IsParityInvolution P) :
    (evenProj P).comp (evenProj P) = evenProj P := by
  ext x; rw [ContinuousLinearMap.comp_apply, evenProj_apply, apply_evenProj hP, ← two_smul ℂ,
    smul_smul]; norm_num
/-- `oddProj P` is idempotent. -/
theorem oddProj_comp_oddProj {P : H →L[ℂ] H} (hP : IsParityInvolution P) :
    (oddProj P).comp (oddProj P) = oddProj P := by
  ext x; rw [ContinuousLinearMap.comp_apply, oddProj_apply, apply_oddProj hP, sub_neg_eq_add,
    ← two_smul ℂ, smul_smul]; norm_num
/-- `evenProj P` and `oddProj P` annihilate in order `P₊ P₋ = 0`. -/
theorem evenProj_comp_oddProj {P : H →L[ℂ] H} (hP : IsParityInvolution P) :
    (evenProj P).comp (oddProj P) = 0 := by
  ext x; rw [ContinuousLinearMap.comp_apply, evenProj_apply, apply_oddProj hP, add_neg_cancel,
    smul_zero, zero_apply]
/-- `oddProj P` and `evenProj P` annihilate in order `P₋ P₊ = 0`. -/
theorem oddProj_comp_evenProj {P : H →L[ℂ] H} (hP : IsParityInvolution P) :
    (oddProj P).comp (evenProj P) = 0 := by
  ext x; rw [ContinuousLinearMap.comp_apply, oddProj_apply, apply_evenProj hP, sub_self,
    smul_zero, zero_apply]
/-- On a Hilbert space, `evenProj P` is self-adjoint. -/
theorem evenProj_adjoint_eq [CompleteSpace H] {P : H →L[ℂ] H} (hP : IsParityInvolution P) :
    (evenProj P).adjoint = evenProj P := LinearMap.IsSymmetric.clm_adjoint_eq fun x y ↦ by
  simp only [ContinuousLinearMap.coe_coe, evenProj_apply, inner_smul_left, inner_smul_right,
    inner_add_left, inner_add_right, hP.inner_left_right x y, map_div₀, map_one, map_ofNat]
/-- On a Hilbert space, `oddProj P` is self-adjoint. -/
theorem oddProj_adjoint_eq [CompleteSpace H] {P : H →L[ℂ] H} (hP : IsParityInvolution P) :
    (oddProj P).adjoint = oddProj P := LinearMap.IsSymmetric.clm_adjoint_eq fun x y ↦ by
  simp only [ContinuousLinearMap.coe_coe, oddProj_apply, inner_smul_left, inner_smul_right,
    inner_sub_left, inner_sub_right, hP.inner_left_right x y, map_div₀, map_one, map_ofNat]
/-- `evenProj P x` and `oddProj P y` are orthogonal for all `x, y : H`. -/
theorem inner_evenProj_oddProj {P : H →L[ℂ] H} (hP : IsParityInvolution P) (x y : H) :
    ⟪evenProj P x, oddProj P y⟫_ℂ = 0 :=
  hP.inner_eq_zero_of_even_odd (apply_evenProj hP x) (apply_oddProj hP y)
/-- A vector is fixed by `evenProj P` iff it is even (`P x = x`). -/
theorem evenProj_eq_self_iff {P : H →L[ℂ] H} (hP : IsParityInvolution P) (x : H) :
    evenProj P x = x ↔ P x = x := ⟨fun h ↦ by rw [← h, apply_evenProj hP],
  fun h ↦ by rw [evenProj_apply, h, ← two_smul ℂ x, smul_smul]; norm_num⟩
/-- A vector is fixed by `oddProj P` iff it is odd (`P x = -x`). -/
theorem oddProj_eq_self_iff {P : H →L[ℂ] H} (hP : IsParityInvolution P) (x : H) :
    oddProj P x = x ↔ P x = -x := ⟨fun h ↦ by rw [← h, apply_oddProj hP],
  fun h ↦ by rw [oddProj_apply, h, sub_neg_eq_add, ← two_smul ℂ x, smul_smul]; norm_num⟩

/-- Wall-normal reflection `crossReflectL` on `CrossSectionL2` is a parity involution. -/
theorem isParityInvolution_crossReflectL : IsParityInvolution crossReflectL :=
  ⟨ContinuousLinearMap.ext crossReflectL_involutive, crossReflectL_inner⟩
/-- `crossReflectL` equals its own adjoint on `CrossSectionL2`. -/
theorem crossReflectL_adjoint_eq : crossReflectL.adjoint = crossReflectL :=
  isParityInvolution_crossReflectL.adjoint_eq
/-- Characterization of even `CrossSectionL2` functions via reflection invariance. -/
theorem crossReflectL_eq_self_iff (f : TauCeti.PDE.ChannelStokes.CrossSectionL2) :
    crossReflectL f = f ↔
      reflectFun (f : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)] (f : ℝ → ℂ) :=
  ⟨fun h ↦ (crossReflectL_coeFn f).symm.trans (EventuallyEq.of_eq (congrArg
      (fun u : TauCeti.PDE.ChannelStokes.CrossSectionL2 ↦ (u : ℝ → ℂ)) h)),
    fun h ↦ MeasureTheory.Lp.ext ((crossReflectL_coeFn f).trans h)⟩
/-- Characterization of odd `CrossSectionL2` functions via reflection antisymmetry. -/
theorem crossReflectL_eq_neg_iff (f : TauCeti.PDE.ChannelStokes.CrossSectionL2) :
    crossReflectL f = -f ↔
      reflectFun (f : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)] -(f : ℝ → ℂ) :=
  ⟨fun h ↦ (crossReflectL_coeFn f).symm.trans ((EventuallyEq.of_eq (congrArg
      (fun u : TauCeti.PDE.ChannelStokes.CrossSectionL2 ↦ (u : ℝ → ℂ)) h)).trans
      (MeasureTheory.Lp.coeFn_neg f)),
    fun h ↦ MeasureTheory.Lp.ext
      ((crossReflectL_coeFn f).trans (h.trans (MeasureTheory.Lp.coeFn_neg f).symm))⟩
/-- An even function in `L²` yields an even element under `crossReflectL`. -/
theorem crossReflectL_toCrossSectionL2_eq_self_of_even {f : ℝ → ℂ}
    (hf : TauCeti.IsInL2Interval (-1) 1 f) (he : Function.Even f) :
    crossReflectL (toCrossSectionL2 hf) = toCrossSectionL2 hf := by
  rw [crossReflectL_toCrossSectionL2]; apply MeasureTheory.Lp.ext
  filter_upwards [toCrossSectionL2_coeFn (reflectFun_isInL2Interval hf),
    toCrossSectionL2_coeFn hf] with y h1 h2
  rw [h1, h2]; exact congrFun ((even_iff_reflectFun f).1 he) y
/-- An odd function in `L²` yields an odd element under `crossReflectL`. -/
theorem crossReflectL_toCrossSectionL2_eq_neg_of_odd {f : ℝ → ℂ}
    (hf : TauCeti.IsInL2Interval (-1) 1 f) (ho : Function.Odd f) :
    crossReflectL (toCrossSectionL2 hf) = -toCrossSectionL2 hf := by
  rw [crossReflectL_toCrossSectionL2, ← neg_one_smul ℂ (toCrossSectionL2 hf)]
  exact toCrossSectionL2_smul_of_ae (-1 : ℂ) hf (reflectFun_isInL2Interval hf) <|
    Eventually.of_forall fun y ↦ by rw [reflectFun_apply, ho y, Pi.smul_apply, neg_one_smul]
/-- Even and odd elements of `CrossSectionL2` are orthogonal. -/
theorem crossSectionL2_inner_eq_zero_of_even_odd
    {f g : TauCeti.PDE.ChannelStokes.CrossSectionL2}
    (hf : crossReflectL f = f) (hg : crossReflectL g = -g) : ⟪f, g⟫_ℂ = 0 :=
  isParityInvolution_crossReflectL.inner_eq_zero_of_even_odd hf hg

end ParityInvolution

/-! ### Section 2: Even and Odd Operators -/

section EvenOddPredicates

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Bounded complex-linear operator `S` is even with respect to `P` when `S ∘L P - P ∘L S = 0`. -/
def IsEvenOp (P S : H →L[ℂ] H) : Prop := S.comp P - P.comp S = 0
/-- Bounded complex-linear operator `Q` is odd with respect to `P` when `Q ∘L P + P ∘L Q = 0`. -/
def IsOddOp (P Q : H →L[ℂ] H) : Prop := Q.comp P + P.comp Q = 0
/-- Complex-linear map `S` is even with respect to `P` when `S ∘ₗ P - P ∘ₗ S = 0`. -/
def IsEvenLinear (P S : V →ₗ[ℂ] V) : Prop := S.comp P - P.comp S = 0
/-- Complex-linear map `Q` is odd with respect to `P` when `Q ∘ₗ P + P ∘ₗ Q = 0`. -/
def IsOddLinear (P Q : V →ₗ[ℂ] V) : Prop := Q.comp P + P.comp Q = 0

/-- Pointwise commutation characterization of `IsEvenOp`. -/
@[simp] theorem isEvenOp_iff_apply {P S : H →L[ℂ] H} :
    IsEvenOp P S ↔ ∀ x : H, S (P x) = P (S x) := by
  rw [IsEvenOp, sub_eq_zero, ContinuousLinearMap.ext_iff]; rfl
/-- Pointwise anti-commutation characterization of `IsOddOp`. -/
@[simp] theorem isOddOp_iff_apply {P Q : H →L[ℂ] H} :
    IsOddOp P Q ↔ ∀ x : H, Q (P x) = -P (Q x) := by
  rw [IsOddOp, add_eq_zero_iff_eq_neg, ContinuousLinearMap.ext_iff]; rfl
/-- Pointwise commutation characterization of `IsEvenLinear`. -/
@[simp] theorem isEvenLinear_iff_apply {P S : V →ₗ[ℂ] V} :
    IsEvenLinear P S ↔ ∀ x : V, S (P x) = P (S x) := by
  rw [IsEvenLinear, sub_eq_zero, LinearMap.ext_iff]; rfl
/-- Pointwise anti-commutation characterization of `IsOddLinear`. -/
@[simp] theorem isOddLinear_iff_apply {P Q : V →ₗ[ℂ] V} :
    IsOddLinear P Q ↔ ∀ x : V, Q (P x) = -P (Q x) := by
  rw [IsOddLinear, add_eq_zero_iff_eq_neg, LinearMap.ext_iff]; rfl

/-- Conjugation characterization of an even bounded operator when `P² = I`. -/
theorem isEvenOp_iff_comp {P S : H →L[ℂ] H} (hP : P.comp P = ContinuousLinearMap.id ℂ H) :
    IsEvenOp P S ↔ S = P.comp (S.comp P) := by
  have hPP : ∀ y : H, P (P y) = y := DFunLike.congr_fun hP
  rw [isEvenOp_iff_apply, ContinuousLinearMap.ext_iff]
  refine ⟨fun h x ↦ by rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h x,
    hPP], fun h x ↦ ?_⟩
  have hx := h (P x); simp only [ContinuousLinearMap.comp_apply, hPP] at hx; exact hx
/-- Conjugation characterization of an odd bounded operator when `P² = I`. -/
theorem isOddOp_iff_comp {P Q : H →L[ℂ] H} (hP : P.comp P = ContinuousLinearMap.id ℂ H) :
    IsOddOp P Q ↔ Q = -(P.comp (Q.comp P)) := by
  have hPP : ∀ y : H, P (P y) = y := DFunLike.congr_fun hP
  rw [isOddOp_iff_apply, ContinuousLinearMap.ext_iff]
  refine ⟨fun h x ↦ by simp [ContinuousLinearMap.comp_apply, h x, hPP], fun h x ↦ ?_⟩
  have hx := h (P x); simp only [neg_apply, ContinuousLinearMap.comp_apply, hPP] at hx; exact hx
/-- Conjugation characterization of an even linear operator when `P² = I`. -/
theorem isEvenLinear_iff_comp {P S : V →ₗ[ℂ] V} (hP : P.comp P = LinearMap.id) :
    IsEvenLinear P S ↔ S = P.comp (S.comp P) := by
  have hPP : ∀ y : V, P (P y) = y := fun y ↦ by
    simpa only [LinearMap.comp_apply, LinearMap.id_apply] using DFunLike.congr_fun hP y
  rw [isEvenLinear_iff_apply, LinearMap.ext_iff]
  refine ⟨fun h x ↦ by rw [LinearMap.comp_apply, LinearMap.comp_apply, h x, hPP], fun h x ↦ ?_⟩
  have hx := h (P x); simp only [LinearMap.comp_apply, hPP] at hx; exact hx
/-- Conjugation characterization of an odd linear operator when `P² = I`. -/
theorem isOddLinear_iff_comp {P Q : V →ₗ[ℂ] V} (hP : P.comp P = LinearMap.id) :
    IsOddLinear P Q ↔ Q = -(P.comp (Q.comp P)) := by
  have hPP : ∀ y : V, P (P y) = y := fun y ↦ by
    simpa only [LinearMap.comp_apply, LinearMap.id_apply] using DFunLike.congr_fun hP y
  rw [isOddLinear_iff_apply, LinearMap.ext_iff]
  refine ⟨fun h x ↦ by simp [LinearMap.comp_apply, h x, hPP], fun h x ↦ ?_⟩
  have hx := h (P x); simp only [LinearMap.neg_apply, LinearMap.comp_apply, hPP] at hx; exact hx
/-- Compatibility between bounded `IsEvenOp` and linear `IsEvenLinear`. -/
theorem isEvenOp_iff_toLinearMap {P S : H →L[ℂ] H} :
    IsEvenOp P S ↔ IsEvenLinear (P : H →ₗ[ℂ] H) (S : H →ₗ[ℂ] H) := by
  simp only [isEvenOp_iff_apply, isEvenLinear_iff_apply, ContinuousLinearMap.coe_coe]
/-- Compatibility between bounded `IsOddOp` and linear `IsOddLinear`. -/
theorem isOddOp_iff_toLinearMap {P Q : H →L[ℂ] H} :
    IsOddOp P Q ↔ IsOddLinear (P : H →ₗ[ℂ] H) (Q : H →ₗ[ℂ] H) := by
  simp only [isOddOp_iff_apply, isOddLinear_iff_apply, ContinuousLinearMap.coe_coe]

end EvenOddPredicates

/-! ### Section 3: Algebraic Composition, Inverse, List Product, and Adjoint Parity Rules -/

section ParityAlgebra

section NormedOps

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] {P : H →L[ℂ] H}

/-- The zero operator is even. -/
theorem isEvenOp_zero : IsEvenOp P 0 := by simp
/-- The identity operator is even. -/
theorem isEvenOp_id : IsEvenOp P (ContinuousLinearMap.id ℂ H) := by simp
/-- Sum of two even operators is even. -/
theorem isEvenOp_add {S₁ S₂ : H →L[ℂ] H} (h₁ : IsEvenOp P S₁) (h₂ : IsEvenOp P S₂) :
    IsEvenOp P (S₁ + S₂) := isEvenOp_iff_apply.2 fun x ↦ by
  simp [isEvenOp_iff_apply.1 h₁ x, isEvenOp_iff_apply.1 h₂ x]
/-- Negation of an even operator is even. -/
theorem isEvenOp_neg {S : H →L[ℂ] H} (h : IsEvenOp P S) : IsEvenOp P (-S) :=
  isEvenOp_iff_apply.2 fun x ↦ by simp [isEvenOp_iff_apply.1 h x]
/-- Difference of two even operators is even. -/
theorem isEvenOp_sub {S₁ S₂ : H →L[ℂ] H} (h₁ : IsEvenOp P S₁) (h₂ : IsEvenOp P S₂) :
    IsEvenOp P (S₁ - S₂) := by simpa only [sub_eq_add_neg] using isEvenOp_add h₁ (isEvenOp_neg h₂)
/-- Scalar multiple of an even operator is even. -/
theorem isEvenOp_smul (c : ℂ) {S : H →L[ℂ] H} (h : IsEvenOp P S) : IsEvenOp P (c • S) :=
  isEvenOp_iff_apply.2 fun x ↦ by simp [isEvenOp_iff_apply.1 h x]
/-- The zero operator is odd. -/
theorem isOddOp_zero : IsOddOp P 0 := by simp
/-- Sum of two odd operators is odd. -/
theorem isOddOp_add {Q₁ Q₂ : H →L[ℂ] H} (h₁ : IsOddOp P Q₁) (h₂ : IsOddOp P Q₂) :
    IsOddOp P (Q₁ + Q₂) := isOddOp_iff_apply.2 fun x ↦ by
  simp only [add_apply, map_add, isOddOp_iff_apply.1 h₁ x, isOddOp_iff_apply.1 h₂ x]; abel
/-- Negation of an odd operator is odd. -/
theorem isOddOp_neg {Q : H →L[ℂ] H} (h : IsOddOp P Q) : IsOddOp P (-Q) :=
  isOddOp_iff_apply.2 fun x ↦ by simp [isOddOp_iff_apply.1 h x]
/-- Difference of two odd operators is odd. -/
theorem isOddOp_sub {Q₁ Q₂ : H →L[ℂ] H} (h₁ : IsOddOp P Q₁) (h₂ : IsOddOp P Q₂) :
    IsOddOp P (Q₁ - Q₂) := by simpa only [sub_eq_add_neg] using isOddOp_add h₁ (isOddOp_neg h₂)
/-- Scalar multiple of an odd operator is odd. -/
theorem isOddOp_smul (c : ℂ) {Q : H →L[ℂ] H} (h : IsOddOp P Q) : IsOddOp P (c • Q) :=
  isOddOp_iff_apply.2 fun x ↦ by simp [isOddOp_iff_apply.1 h x, smul_neg]

/-- Composition of two even operators is even. -/
theorem IsEvenOp.comp_even {S₁ S₂ : H →L[ℂ] H} (h₁ : IsEvenOp P S₁) (h₂ : IsEvenOp P S₂) :
    IsEvenOp P (S₁.comp S₂) := isEvenOp_iff_apply.2 fun x ↦ by
  simp [isEvenOp_iff_apply.1 h₂ x, isEvenOp_iff_apply.1 h₁ (S₂ x)]
/-- Composition of two odd operators is even. -/
theorem IsOddOp.comp_odd {Q₁ Q₂ : H →L[ℂ] H} (h₁ : IsOddOp P Q₁) (h₂ : IsOddOp P Q₂) :
    IsEvenOp P (Q₁.comp Q₂) := isEvenOp_iff_apply.2 fun x ↦ by
  simp [isOddOp_iff_apply.1 h₂ x, isOddOp_iff_apply.1 h₁ (Q₂ x)]
/-- Explicit parity conjugation identity `P ∘L Q₁ ∘L Q₂ ∘L P = Q₁ ∘L Q₂`. -/
theorem odd_comp_odd_conj (hP : P.comp P = ContinuousLinearMap.id ℂ H)
    {Q₁ Q₂ : H →L[ℂ] H} (h₁ : IsOddOp P Q₁) (h₂ : IsOddOp P Q₂) :
    P.comp ((Q₁.comp Q₂).comp P) = Q₁.comp Q₂ := ((isEvenOp_iff_comp hP).1 (h₁.comp_odd h₂)).symm
/-- Composition of an even operator and an odd operator is odd. -/
theorem IsEvenOp.comp_odd {S Q : H →L[ℂ] H} (hS : IsEvenOp P S) (hQ : IsOddOp P Q) :
    IsOddOp P (S.comp Q) := isOddOp_iff_apply.2 fun x ↦ by
  simp [isOddOp_iff_apply.1 hQ x, isEvenOp_iff_apply.1 hS (Q x)]
/-- Composition of an odd operator and an even operator is odd. -/
theorem IsOddOp.comp_even {Q S : H →L[ℂ] H} (hQ : IsOddOp P Q) (hS : IsEvenOp P S) :
    IsOddOp P (Q.comp S) := isOddOp_iff_apply.2 fun x ↦ by
  simp [isEvenOp_iff_apply.1 hS x, isOddOp_iff_apply.1 hQ (S x)]

/-- Two-sided inverse of an even bounded operator is even. -/
theorem isEvenOp_of_inverse {S R : H →L[ℂ] H} (hSR : S.comp R = ContinuousLinearMap.id ℂ H)
    (hRS : R.comp S = ContinuousLinearMap.id ℂ H) (hS : IsEvenOp P S) : IsEvenOp P R := by
  rw [isEvenOp_iff_apply] at hS ⊢; intro x; have h1 := hS (R x)
  have hSRx : S (R x) = x := DFunLike.congr_fun hSR x
  have hRSy : ∀ y, R (S y) = y := DFunLike.congr_fun hRS
  rw [hSRx] at h1; simpa only [hRSy] using (congrArg R h1).symm
/-- Two-sided inverse of an odd bounded operator is odd. -/
theorem isOddOp_of_inverse {Q R : H →L[ℂ] H} (hQR : Q.comp R = ContinuousLinearMap.id ℂ H)
    (hRQ : R.comp Q = ContinuousLinearMap.id ℂ H) (hQ : IsOddOp P Q) : IsOddOp P R := by
  rw [isOddOp_iff_apply] at hQ ⊢; intro x; have h1 := hQ (R x)
  have hQRx : Q (R x) = x := DFunLike.congr_fun hQR x
  have hRQy : ∀ y, R (Q y) = y := DFunLike.congr_fun hRQ
  rw [hQRx] at h1; have h2 := congrArg R h1; rw [hRQy, map_neg] at h2
  calc R (P x) = -(-R (P x)) := (neg_neg _).symm
    _ = -P (R x) := by rw [← h2]
/-- Inverse of an even continuous linear equivalence is even. -/
theorem isEvenOp_symm (e : H ≃L[ℂ] H) (he : IsEvenOp P (e : H →L[ℂ] H)) :
    IsEvenOp P (e.symm : H →L[ℂ] H) := isEvenOp_of_inverse (by ext x; simp) (by ext x; simp) he
/-- Inverse of an odd continuous linear equivalence is odd. -/
theorem isOddOp_symm (e : H ≃L[ℂ] H) (he : IsOddOp P (e : H →L[ℂ] H)) :
    IsOddOp P (e.symm : H →L[ℂ] H) := isOddOp_of_inverse (by ext x; simp) (by ext x; simp) he

/-- Composition of any list of even bounded operators is even. -/
theorem isEvenOp_list_prod {ls : List (H →L[ℂ] H)} (hls : ∀ S ∈ ls, IsEvenOp P S) :
    IsEvenOp P ls.prod := by
  induction ls with
  | nil => simpa only [List.prod_nil, ContinuousLinearMap.one_def] using isEvenOp_id
  | cons S ts ih => rw [List.prod_cons, ContinuousLinearMap.mul_def]
                    exact (hls S List.mem_cons_self).comp_even
                      (ih fun T hT ↦ hls T (List.mem_cons_of_mem S hT))
private theorem isEven_and_isOdd_list_prod {ls : List (H →L[ℂ] H)} (hls : ∀ Q ∈ ls, IsOddOp P Q) :
    (Even ls.length → IsEvenOp P ls.prod) ∧ (Odd ls.length → IsOddOp P ls.prod) := by
  induction ls with
  | nil => exact ⟨fun _ ↦ by simpa only [List.prod_nil, ContinuousLinearMap.one_def]
      using isEvenOp_id, fun h ↦ by simp at h⟩
  | cons Q ts ih =>
    have ih' := ih fun R hR ↦ hls R (List.mem_cons_of_mem Q hR)
    have hQ : IsOddOp P Q := hls Q List.mem_cons_self
    refine ⟨fun hEven ↦ ?_, fun hOdd ↦ ?_⟩
    · rw [List.length_cons, Nat.even_add_one, Nat.not_even_iff_odd] at hEven
      rw [List.prod_cons, ContinuousLinearMap.mul_def]; exact hQ.comp_odd (ih'.2 hEven)
    · rw [List.length_cons, Nat.odd_add_one, Nat.not_odd_iff_even] at hOdd
      rw [List.prod_cons, ContinuousLinearMap.mul_def]; exact hQ.comp_even (ih'.1 hOdd)
/-- Composition of an even-length list of odd bounded operators is even. -/
theorem isEvenOp_list_prod_of_even_length {ls : List (H →L[ℂ] H)}
    (hls : ∀ Q ∈ ls, IsOddOp P Q) (hlen : Even ls.length) : IsEvenOp P ls.prod :=
  (isEven_and_isOdd_list_prod hls).1 hlen
/-- Composition of an odd-length list of odd bounded operators is odd. -/
theorem isOddOp_list_prod_of_odd_length {ls : List (H →L[ℂ] H)}
    (hls : ∀ Q ∈ ls, IsOddOp P Q) (hlen : Odd ls.length) : IsOddOp P ls.prod :=
  (isEven_and_isOdd_list_prod hls).2 hlen

end NormedOps

section LinearOps

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {P : V →ₗ[ℂ] V}

/-- The identity linear map is even. -/
theorem isEvenLinear_id : IsEvenLinear P LinearMap.id := by simp
/-- Sum of two even linear maps is even. -/
theorem isEvenLinear_add {S₁ S₂ : V →ₗ[ℂ] V} (h₁ : IsEvenLinear P S₁)
    (h₂ : IsEvenLinear P S₂) : IsEvenLinear P (S₁ + S₂) := isEvenLinear_iff_apply.2 fun x ↦ by
  simp [isEvenLinear_iff_apply.1 h₁ x, isEvenLinear_iff_apply.1 h₂ x]
/-- Scalar multiple of an even linear map is even. -/
theorem isEvenLinear_smul (c : ℂ) {S : V →ₗ[ℂ] V} (h : IsEvenLinear P S) :
    IsEvenLinear P (c • S) :=
  isEvenLinear_iff_apply.2 fun x ↦ by simp [isEvenLinear_iff_apply.1 h x]
/-- Sum of two odd linear maps is odd. -/
theorem isOddLinear_add {Q₁ Q₂ : V →ₗ[ℂ] V} (h₁ : IsOddLinear P Q₁)
    (h₂ : IsOddLinear P Q₂) : IsOddLinear P (Q₁ + Q₂) := isOddLinear_iff_apply.2 fun x ↦ by
  simp only [LinearMap.add_apply, map_add, isOddLinear_iff_apply.1 h₁ x,
    isOddLinear_iff_apply.1 h₂ x]; abel
/-- Scalar multiple of an odd linear map is odd. -/
theorem isOddLinear_smul (c : ℂ) {Q : V →ₗ[ℂ] V} (h : IsOddLinear P Q) :
    IsOddLinear P (c • Q) :=
  isOddLinear_iff_apply.2 fun x ↦ by simp [isOddLinear_iff_apply.1 h x, smul_neg]
/-- Composition of two even linear maps is even. -/
theorem IsEvenLinear.comp_even {S₁ S₂ : V →ₗ[ℂ] V} (h₁ : IsEvenLinear P S₁)
    (h₂ : IsEvenLinear P S₂) : IsEvenLinear P (S₁.comp S₂) := isEvenLinear_iff_apply.2 fun x ↦ by
  simp [isEvenLinear_iff_apply.1 h₂ x, isEvenLinear_iff_apply.1 h₁ (S₂ x)]
/-- Composition of two odd linear maps is even. -/
theorem IsOddLinear.comp_odd {Q₁ Q₂ : V →ₗ[ℂ] V} (h₁ : IsOddLinear P Q₁)
    (h₂ : IsOddLinear P Q₂) : IsEvenLinear P (Q₁.comp Q₂) := isEvenLinear_iff_apply.2 fun x ↦ by
  simp [isOddLinear_iff_apply.1 h₂ x, isOddLinear_iff_apply.1 h₁ (Q₂ x)]
/-- Composition of an even linear map and an odd linear map is odd. -/
theorem IsEvenLinear.comp_odd {S Q : V →ₗ[ℂ] V} (hS : IsEvenLinear P S)
    (hQ : IsOddLinear P Q) : IsOddLinear P (S.comp Q) := isOddLinear_iff_apply.2 fun x ↦ by
  simp [isOddLinear_iff_apply.1 hQ x, isEvenLinear_iff_apply.1 hS (Q x)]
/-- Composition of an odd linear map and an even linear map is odd. -/
theorem IsOddLinear.comp_even {Q S : V →ₗ[ℂ] V} (hQ : IsOddLinear P Q)
    (hS : IsEvenLinear P S) : IsOddLinear P (Q.comp S) := isOddLinear_iff_apply.2 fun x ↦ by
  simp [isEvenLinear_iff_apply.1 hS x, isOddLinear_iff_apply.1 hQ (S x)]
/-- Inverse of an even linear equivalence is even. -/
theorem isEvenLinear_symm (e : V ≃ₗ[ℂ] V) (he : IsEvenLinear P (e : V →ₗ[ℂ] V)) :
    IsEvenLinear P (e.symm : V →ₗ[ℂ] V) := by
  rw [isEvenLinear_iff_apply] at he ⊢; intro x
  have h1 : e (P (e.symm x)) = P x := by
    simpa only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] using he (e.symm x)
  simpa only [LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] using (congrArg e.symm h1).symm
/-- Inverse of an odd linear equivalence is odd. -/
theorem isOddLinear_symm (e : V ≃ₗ[ℂ] V) (he : IsOddLinear P (e : V →ₗ[ℂ] V)) :
    IsOddLinear P (e.symm : V →ₗ[ℂ] V) := by
  rw [isOddLinear_iff_apply] at he ⊢; intro x
  have h1 : e (P (e.symm x)) = -P x := by
    simpa only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] using he (e.symm x)
  have h2 := congrArg e.symm h1; rw [map_neg, e.symm_apply_apply] at h2
  calc (e.symm : V →ₗ[ℂ] V) (P x) = -(-(e.symm (P x))) := (neg_neg _).symm
    _ = -P ((e.symm : V →ₗ[ℂ] V) x) := by rw [← h2]; rfl
/-- Inverse of an even bijection commuting with `π` also commutes with `π`. -/
theorem equiv_symm_even_comm {α : Type*} {π : α → α} (e : α ≃ α)
    (he : ∀ x, e (π x) = π (e x)) : ∀ y, e.symm (π y) = π (e.symm y) := fun y ↦ by
  have h1 : e (π (e.symm y)) = π y := by simpa only [Equiv.apply_symm_apply] using he (e.symm y)
  simpa only [Equiv.symm_apply_apply] using (congrArg e.symm h1).symm
/-- Inverse of an odd negation-equivariant bijection also anti-commutes with `π`. -/
theorem equiv_symm_odd_comm {α : Type*} [InvolutiveNeg α] {π : α → α} (e : α ≃ α)
    (he_neg : ∀ x, e (-x) = -e x) (he : ∀ x, e (π x) = -π (e x)) :
    ∀ y, e.symm (π y) = -π (e.symm y) := fun y ↦ by
  have hsymm_neg : ∀ z, e.symm (-z) = -e.symm z := fun z ↦
    e.injective (by rw [e.apply_symm_apply, he_neg, e.apply_symm_apply])
  have h1 : e (π (e.symm y)) = -π y := by simpa only [Equiv.apply_symm_apply] using he (e.symm y)
  have h2 := congrArg e.symm h1; rw [e.symm_apply_apply, hsymm_neg] at h2
  calc e.symm (π y) = -(-e.symm (π y)) := (neg_neg _).symm
    _ = -π (e.symm y) := by rw [← h2]

end LinearOps

section AdjointParity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {P : H →L[ℂ] H}

/-- The Hilbert-space adjoint of an even operator is even. -/
theorem IsEvenOp.adjoint (hP : IsParityInvolution P) {S : H →L[ℂ] H} (hS : IsEvenOp P S) :
    IsEvenOp P S.adjoint := by
  rw [IsEvenOp, sub_eq_zero] at hS ⊢; have hadj := congrArg ContinuousLinearMap.adjoint hS
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, hP.adjoint_eq] at hadj
  exact hadj.symm
/-- The Hilbert-space adjoint of an odd operator is odd. -/
theorem IsOddOp.adjoint (hP : IsParityInvolution P) {Q : H →L[ℂ] H} (hQ : IsOddOp P Q) :
    IsOddOp P Q.adjoint := by
  rw [IsOddOp] at hQ ⊢; have hadj := congrArg ContinuousLinearMap.adjoint hQ
  rw [map_add, map_zero, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    hP.adjoint_eq, add_comm] at hadj; exact hadj
/-- `T† ∘L T` is even whenever `T` is even. -/
theorem IsEvenOp.adjoint_comp_self (hP : IsParityInvolution P) {T : H →L[ℂ] H}
    (hT : IsEvenOp P T) : IsEvenOp P (T.adjoint.comp T) := (hT.adjoint hP).comp_even hT
/-- `T† ∘L T` is even whenever `T` is odd. -/
theorem IsOddOp.adjoint_comp_self (hP : IsParityInvolution P) {T : H →L[ℂ] H}
    (hT : IsOddOp P T) : IsEvenOp P (T.adjoint.comp T) := (hT.adjoint hP).comp_odd hT
/-- `T ∘L T†` is even whenever `T` is even. -/
theorem IsEvenOp.self_comp_adjoint (hP : IsParityInvolution P) {T : H →L[ℂ] H}
    (hT : IsEvenOp P T) : IsEvenOp P (T.comp T.adjoint) := hT.comp_even (hT.adjoint hP)
/-- `T ∘L T†` is even whenever `T` is odd. -/
theorem IsOddOp.self_comp_adjoint (hP : IsParityInvolution P) {T : H →L[ℂ] H}
    (hT : IsOddOp P T) : IsEvenOp P (T.comp T.adjoint) := hT.comp_odd (hT.adjoint hP)

end AdjointParity

end ParityAlgebra

/-! ### Section 4: Definite Parity of Eigenfunctions and Singular Vectors -/

section EigenAndSingularParity

section Eigenfunctions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- An even operator preserves every eigenspace under `P`. -/
theorem IsEvenOp.apply_eigen {P S : H →L[ℂ] H} (hS : IsEvenOp P S) {μ : ℂ} {x : H}
    (heig : S x = μ • x) : S (P x) = μ • P x := by rw [isEvenOp_iff_apply.1 hS x, heig, map_smul]
/-- An even operator leaves `evenProj P x` and `oddProj P x` in every `μ`-eigenspace. -/
theorem IsEvenOp.evenProj_and_oddProj_eigen {P S : H →L[ℂ] H} (hS : IsEvenOp P S) {μ : ℂ} {x : H}
    (heig : S x = μ • x) :
    S (evenProj P x) = μ • evenProj P x ∧ S (oddProj P x) = μ • oddProj P x := by
  refine ⟨?_, ?_⟩
  · simp only [evenProj_apply, map_smul, map_add, heig, isEvenOp_iff_apply.1 hS x, ← smul_add]
    exact smul_comm _ _ _
  · simp only [oddProj_apply, map_smul, map_sub, heig, isEvenOp_iff_apply.1 hS x, ← smul_sub]
    exact smul_comm _ _ _

/-- Any nonzero eigenfunction spanning a one-dimensional eigenspace of an even linear map has
definite parity. -/
theorem IsEvenLinear.definite_parity_of_simple_eigenspace {V : Type*} [AddCommGroup V]
    [Module ℂ V] {P S : V →ₗ[ℂ] V} (hP : P.comp P = LinearMap.id) (hS : IsEvenLinear P S)
    {μ : ℂ} {x : V} (hx : x ≠ 0) (heig : S x = μ • x)
    (hsimple : ∀ y : V, S y = μ • y → ∃ c : ℂ, y = c • x) : P x = x ∨ P x = -x := by
  obtain ⟨c, hc⟩ := hsimple (P x) (by rw [isEvenLinear_iff_apply.1 hS x, heig, map_smul])
  have hsq : (c ^ 2 - 1) • x = 0 := by
    have hx2 : P (P x) = c ^ 2 • x := by rw [hc, map_smul, hc, smul_smul, pow_two]
    have hPP : P (P x) = x := by
      simpa only [LinearMap.comp_apply, LinearMap.id_apply] using DFunLike.congr_fun hP x
    rw [hPP] at hx2; rw [sub_smul, one_smul, ← hx2, sub_self]
  rcases smul_eq_zero.1 hsq with hc1 | h0
  · rcases sq_eq_one_iff.1 (sub_eq_zero.1 hc1) with rfl | rfl
    · exact Or.inl (by simpa only [one_smul] using hc)
    · exact Or.inr (by simpa only [neg_one_smul] using hc)
  · exact False.elim (hx h0)

/-- Any nonzero eigenfunction spanning a one-dimensional eigenspace of an even operator has
definite parity (`P x = x` or `P x = -x`). -/
theorem IsEvenOp.definite_parity_of_simple_eigenspace {P S : H →L[ℂ] H}
    (hP : P.comp P = ContinuousLinearMap.id ℂ H) (hS : IsEvenOp P S) {μ : ℂ} {x : H}
    (hx : x ≠ 0) (heig : S x = μ • x) (hsimple : ∀ y : H, S y = μ • y → ∃ c : ℂ, y = c • x) :
    P x = x ∨ P x = -x :=
  IsEvenLinear.definite_parity_of_simple_eigenspace
    (congrArg ContinuousLinearMap.toLinearMap hP) (isEvenOp_iff_toLinearMap.1 hS) hx heig hsimple

end Eigenfunctions

section SingularVectors

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- For an even operator `T`, `ϑ = (1 / σ) • T δ` has the same parity as `δ`. -/
theorem singularOutput_parity_of_evenOp {P T : H →L[ℂ] H} (hT : IsEvenOp P T) (σ : ℝ) (δ : H) :
    let ϑ : H := (1 / (σ : ℂ)) • T δ
    (P δ = δ → P ϑ = ϑ) ∧ (P δ = -δ → P ϑ = -ϑ) := by
  intro ϑ; have hcomm : P (T δ) = T (P δ) := (isEvenOp_iff_apply.1 hT δ).symm
  exact ⟨fun h ↦ by dsimp only [ϑ]; rw [map_smul, hcomm, h],
    fun h ↦ by dsimp only [ϑ]; rw [map_smul, hcomm, h, map_neg, smul_neg]⟩
/-- For an odd operator `T`, `ϑ = (1 / σ) • T δ` has the opposite parity from `δ`. -/
theorem singularOutput_parity_of_oddOp {P T : H →L[ℂ] H} (hT : IsOddOp P T) (σ : ℝ) (δ : H) :
    let ϑ : H := (1 / (σ : ℂ)) • T δ
    (P δ = δ → P ϑ = -ϑ) ∧ (P δ = -δ → P ϑ = ϑ) := by
  intro ϑ
  have hanti : P (T δ) = -T (P δ) := by
    calc P (T δ) = -(-P (T δ)) := (neg_neg _).symm
      _ = -T (P δ) := by rw [← isOddOp_iff_apply.1 hT δ]
  exact ⟨fun h ↦ by dsimp only [ϑ]; rw [map_smul, hanti, h, smul_neg],
    fun h ↦ by dsimp only [ϑ]; rw [map_smul, hanti, h, map_neg, neg_neg]⟩

variable [CompleteSpace H]

/-- An input singular vector `δ` of `T` yields an eigenfunction `ϑ = (1 / σ) • T δ` of `T ∘L T†`
with eigenvalue `σ²` and norm `‖ϑ‖ = ‖δ‖` when `σ ≠ 0`. -/
theorem singularPair_adjoint_gram {T : H →L[ℂ] H} {σ : ℝ} (hσ : σ ≠ 0) {δ : H}
    (heig : (T.adjoint.comp T) δ = ((σ : ℂ) ^ 2) • δ) :
    let ϑ : H := (1 / (σ : ℂ)) • T δ
    (T.comp T.adjoint) ϑ = ((σ : ℂ) ^ 2) • ϑ ∧ ‖ϑ‖ = ‖δ‖ := by
  intro ϑ; refine ⟨?_, ?_⟩
  · dsimp only [ϑ]; rw [ContinuousLinearMap.comp_apply, map_smul, map_smul,
      ← ContinuousLinearMap.comp_apply T.adjoint T δ, heig, map_smul, smul_smul, smul_smul,
      mul_comm]
  · dsimp only [ϑ]
    have hnormT : ‖T δ‖ ^ 2 = σ ^ 2 * ‖δ‖ ^ 2 := by
      rw [ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_left, heig, inner_smul_left,
        ← Complex.ofReal_pow, Complex.conj_ofReal, RCLike.re_to_complex, Complex.re_ofReal_mul,
        ← RCLike.re_to_complex, inner_self_eq_norm_sq]
    have hnormT' : ‖T δ‖ = |σ| * ‖δ‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (abs_nonneg _) (norm_nonneg _)), mul_pow,
        sq_abs, hnormT]
    rw [norm_smul, one_div, norm_inv, Complex.norm_real, Real.norm_eq_abs, hnormT', ← mul_assoc,
      inv_mul_cancel₀ (abs_ne_zero.2 hσ), one_mul]
/-- Every simple singular input vector of a parity-even Gram operator has definite parity. -/
theorem singularInput_definite_parity {P T : H →L[ℂ] H}
    (hP : P.comp P = ContinuousLinearMap.id ℂ H) (hGram : IsEvenOp P (T.adjoint.comp T))
    {σ : ℝ} {δ : H} (hδ : δ ≠ 0) (heig : (T.adjoint.comp T) δ = ((σ : ℂ) ^ 2) • δ)
    (hsimple : ∀ y : H, (T.adjoint.comp T) y = ((σ : ℂ) ^ 2) • y → ∃ c : ℂ, y = c • δ) :
    P δ = δ ∨ P δ = -δ := hGram.definite_parity_of_simple_eigenspace hP hδ heig hsimple
/-- For an even operator `T`, every simple singular pair `(δ, ϑ)` has matching parity. -/
theorem singularVectors_definite_parity_of_evenOp {P T : H →L[ℂ] H}
    (hP : IsParityInvolution P) (hT : IsEvenOp P T) {σ : ℝ} {δ : H} (hδ : δ ≠ 0)
    (heig : (T.adjoint.comp T) δ = ((σ : ℂ) ^ 2) • δ)
    (hsimple : ∀ y : H, (T.adjoint.comp T) y = ((σ : ℂ) ^ 2) • y → ∃ c : ℂ, y = c • δ) :
    let ϑ : H := (1 / (σ : ℂ)) • T δ
    (P δ = δ ∧ P ϑ = ϑ) ∨ (P δ = -δ ∧ P ϑ = -ϑ) := by
  intro ϑ
  rcases singularInput_definite_parity hP.1 (hT.adjoint_comp_self hP) hδ heig hsimple
    with hev | hod
  · exact Or.inl ⟨hev, (singularOutput_parity_of_evenOp hT σ δ).1 hev⟩
  · exact Or.inr ⟨hod, (singularOutput_parity_of_evenOp hT σ δ).2 hod⟩
/-- For an odd operator `T`, every simple singular pair `(δ, ϑ)` has opposite parity. -/
theorem singularVectors_definite_parity_of_oddOp {P T : H →L[ℂ] H}
    (hP : IsParityInvolution P) (hT : IsOddOp P T) {σ : ℝ} {δ : H} (hδ : δ ≠ 0)
    (heig : (T.adjoint.comp T) δ = ((σ : ℂ) ^ 2) • δ)
    (hsimple : ∀ y : H, (T.adjoint.comp T) y = ((σ : ℂ) ^ 2) • y → ∃ c : ℂ, y = c • δ) :
    let ϑ : H := (1 / (σ : ℂ)) • T δ
    (P δ = δ ∧ P ϑ = -ϑ) ∨ (P δ = -δ ∧ P ϑ = ϑ) := by
  intro ϑ
  rcases singularInput_definite_parity hP.1 (hT.adjoint_comp_self hP) hδ heig hsimple
    with hev | hod
  · exact Or.inl ⟨hev, (singularOutput_parity_of_oddOp hT σ δ).1 hev⟩
  · exact Or.inr ⟨hod, (singularOutput_parity_of_oddOp hT σ δ).2 hod⟩

end SingularVectors

end EigenAndSingularParity

/-! ### Section 5: Channel Lift-Up Composite Operator and Parity Selection -/

section ChannelLiftUpParity

/-- Streamwise-constant channel lift-up composite operator `S_ξ⁻¹ ∘ C_{p,ξ} ∘ L_ξ⁻¹`. -/
def liftUpStreakOp (ξ : ℝ) :
    TauCeti.PDE.ChannelStokes.CrossSectionL2 →L[ℂ] TauCeti.PDE.ChannelStokes.CrossSectionL2 :=
  (squireInv ξ).comp ((poiseuilleLiftUp ξ).comp (osInv ξ))
/-- Pointwise evaluation of `liftUpStreakOp`. -/
@[simp, grind =] theorem liftUpStreakOp_apply (ξ : ℝ)
    (f : TauCeti.PDE.ChannelStokes.CrossSectionL2) :
    liftUpStreakOp ξ f = squireInv ξ (poiseuilleLiftUp ξ (osInv ξ f)) := rfl

/-- The streamwise-constant Squire inverse `S_ξ⁻¹` is even under `crossReflectL`. -/
theorem isEvenOp_squireInv (ξ : ℝ) : IsEvenOp crossReflectL (squireInv ξ) :=
  isEvenOp_iff_apply.2 fun f ↦ (squireInv_reflect ξ f).symm
/-- The streamwise-constant Orr–Sommerfeld inverse `L_ξ⁻¹` is even under `crossReflectL`. -/
theorem isEvenOp_osInv (ξ : ℝ) : IsEvenOp crossReflectL (osInv ξ) :=
  isEvenOp_iff_apply.2 fun f ↦ (osInv_reflect ξ f).symm
/-- The Poiseuille lift-up coupling operator `C_{p,ξ}` is odd under `crossReflectL`. -/
theorem isOddOp_poiseuilleLiftUp (ξ : ℝ) : IsOddOp crossReflectL (poiseuilleLiftUp ξ) :=
  isOddOp_iff_apply.2 fun f ↦ by
    calc poiseuilleLiftUp ξ (crossReflectL f) = -(-poiseuilleLiftUp ξ (crossReflectL f)) :=
          (neg_neg _).symm
      _ = -crossReflectL (poiseuilleLiftUp ξ f) := by rw [poiseuilleLiftUp_reflect ξ f]
/-- The composite lift-up streak operator `S_ξ⁻¹ ∘ C_{p,ξ} ∘ L_ξ⁻¹` is odd. -/
theorem isOddOp_liftUpStreakOp (ξ : ℝ) : IsOddOp crossReflectL (liftUpStreakOp ξ) :=
  (isEvenOp_squireInv ξ).comp_odd ((isOddOp_poiseuilleLiftUp ξ).comp_even (isEvenOp_osInv ξ))
/-- The Gram operator `(S_ξ⁻¹ C_{p,ξ} L_ξ⁻¹)† (S_ξ⁻¹ C_{p,ξ} L_ξ⁻¹)` is even. -/
theorem isEvenOp_liftUpStreakGram (ξ : ℝ) :
    IsEvenOp crossReflectL ((liftUpStreakOp ξ).adjoint.comp (liftUpStreakOp ξ)) :=
  (isOddOp_liftUpStreakOp ξ).adjoint_comp_self isParityInvolution_crossReflectL
/-- An odd wall-normal forcing `dPsi` produces an even streak response under `liftUpStreakOp`. -/
theorem liftUpStreakOp_even_of_odd_forcing (ξ : ℝ)
    {dPsi : TauCeti.PDE.ChannelStokes.CrossSectionL2} (hodd : crossReflectL dPsi = -dPsi) :
    crossReflectL (liftUpStreakOp ξ dPsi) = liftUpStreakOp ξ dPsi := by
  have h := isOddOp_iff_apply.1 (isOddOp_liftUpStreakOp ξ) dPsi
  rw [hodd, map_neg] at h; exact (neg_inj.1 h).symm

/-- Simple singular vectors `(δ, ϑ)` of `liftUpStreakOp (2 * k_z)` have definite opposite
wall-normal parity. -/
theorem liftUpStreakOp_singularVectors_parity (k_z : ℝ) {σ : ℝ}
    {δ : TauCeti.PDE.ChannelStokes.CrossSectionL2} (hδ : δ ≠ 0)
    (heig : ((liftUpStreakOp (2 * k_z)).adjoint.comp (liftUpStreakOp (2 * k_z))) δ =
      ((σ : ℂ) ^ 2) • δ)
    (hsimple : ∀ y : TauCeti.PDE.ChannelStokes.CrossSectionL2,
      ((liftUpStreakOp (2 * k_z)).adjoint.comp (liftUpStreakOp (2 * k_z))) y =
        ((σ : ℂ) ^ 2) • y → ∃ c : ℂ, y = c • δ) :
    let ϑ := (1 / (σ : ℂ)) • liftUpStreakOp (2 * k_z) δ
    (crossReflectL δ = δ ∧ crossReflectL ϑ = -ϑ) ∨
      (crossReflectL δ = -δ ∧ crossReflectL ϑ = ϑ) :=
  singularVectors_definite_parity_of_oddOp isParityInvolution_crossReflectL
    (isOddOp_liftUpStreakOp (2 * k_z)) hδ heig hsimple

/-- Symmetry selection for an odd wall-normal forcing `dPsi` against an even input singular
function `δ` of `liftUpStreakOp (2 * k_z)`. -/
theorem liftUpStreakOp_odd_forcing_selection (k_z : ℝ)
    {dPsi δ : TauCeti.PDE.ChannelStokes.CrossSectionL2} (σ : ℝ)
    (hodd : crossReflectL dPsi = -dPsi) (heven : crossReflectL δ = δ) :
    let ϑ := (1 / (σ : ℂ)) • liftUpStreakOp (2 * k_z) δ
    crossReflectL (liftUpStreakOp (2 * k_z) dPsi) = liftUpStreakOp (2 * k_z) dPsi ∧
      ⟪δ, dPsi⟫_ℂ = 0 ∧ crossReflectL ϑ = -ϑ ∧
      ⟪ϑ, liftUpStreakOp (2 * k_z) dPsi⟫_ℂ = 0 := by
  intro ϑ; have hstr := liftUpStreakOp_even_of_odd_forcing (2 * k_z) hodd
  have hϑ : crossReflectL ϑ = -ϑ :=
    (singularOutput_parity_of_oddOp (isOddOp_liftUpStreakOp (2 * k_z)) σ δ).1 heven
  refine ⟨hstr, crossSectionL2_inner_eq_zero_of_even_odd heven hodd, hϑ, ?_⟩
  rw [← inner_conj_symm, crossSectionL2_inner_eq_zero_of_even_odd hstr hϑ, map_zero]

/-- The coordinate function `y ↦ (y : ℂ)` belongs to `L²(-1, 1; ℂ)`. -/
theorem oddWitnessFun_isInL2 : TauCeti.IsInL2Interval (-1) 1 (fun y : ℝ ↦ (y : ℂ)) := by
  rw [TauCeti.isInL2Interval_iff_integrableOn_norm_sq]
  exact ⟨Complex.continuous_ofReal.aestronglyMeasurable,
    (Complex.continuous_ofReal.norm.pow 2).continuousOn.integrableOn_Icc.mono_set
      Ioo_subset_Icc_self⟩
/-- Concrete nonzero odd element `y ↦ y` in `CrossSectionL2`. -/
def oddWitnessL2 : TauCeti.PDE.ChannelStokes.CrossSectionL2 := toCrossSectionL2 oddWitnessFun_isInL2
/-- `oddWitnessL2` is odd under `crossReflectL`. -/
theorem oddWitnessL2_odd : crossReflectL oddWitnessL2 = -oddWitnessL2 :=
  crossReflectL_toCrossSectionL2_eq_neg_of_odd oddWitnessFun_isInL2 fun y ↦ by
    simp only [Complex.ofReal_neg]
/-- Squared `L²` norm of `oddWitnessL2` equals `2 / 3`. -/
theorem oddWitnessL2_norm_sq : ‖oddWitnessL2‖ ^ 2 = 2 / 3 := by
  rw [oddWitnessL2, toCrossSectionL2_norm_sq]
  have heq : (fun y : ℝ ↦ ‖(y : ℂ)‖ ^ 2) = fun y : ℝ ↦ y ^ 2 := funext fun y ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [heq, integral_pow]; norm_num
/-- `oddWitnessL2` is nonzero in `CrossSectionL2`. -/
theorem oddWitnessL2_ne_zero : oddWitnessL2 ≠ 0 := by
  intro h; have hn : ‖oddWitnessL2‖ ^ 2 = 0 := by rw [h, norm_zero, zero_pow (by norm_num)]
  rw [oddWitnessL2_norm_sq] at hn; norm_num at hn
/-- The streak produced from `oddWitnessL2` by `liftUpStreakOp (2 * k_z)` is even. -/
theorem liftUpStreakOp_oddWitnessL2_even (k_z : ℝ) :
    crossReflectL (liftUpStreakOp (2 * k_z) oddWitnessL2) =
      liftUpStreakOp (2 * k_z) oddWitnessL2 :=
  liftUpStreakOp_even_of_odd_forcing (2 * k_z) oddWitnessL2_odd

end ChannelLiftUpParity

end Papers.arxiv_2602_09137

end
