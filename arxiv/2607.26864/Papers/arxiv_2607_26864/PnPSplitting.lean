module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Benfenati, "A Relaxed Gradient
   Step Denoiser for Splitting Methods in Poisson Inverse Problems", arXiv:2607.26864 (v2),
   https://arxiv.org/abs/2607.26864. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_26864.PoissonKL

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Plug-and-Play Splitting (`PnPSplit⁺`) and Subspace-Coupled Convergence

Formalizes Section 2.1 (`\label{def:FNE}`,
`\eqref{eq:mineProp}`) of Alessandro Benfenati, *A Relaxed Gradient Step Denoiser for Splitting
Methods in Poisson Inverse Problems*, `arXiv:2607.26864v2`:

- **Firm nonexpansiveness (`\label{def:FNE}`, `L245–255`)**:
  inner-product characterization `‖T x - T y‖² ≤ ⟪x - y, T x - T y⟫` on any real inner product
  space (`Papers.arxiv_2607_26864.isFirmlyNonexpansive_iff_norm_sq_le_inner`) and Minty's
  Hilbert-space resolvent equivalence
  (`Papers.arxiv_2607_26864.exists_isMaximalMonotone_resolvent_one_of_isFirmlyNonexpansive`).
- **Algorithm 2 (`\label{al:pnpsplit+}`, `L256–273`)**:
  one-step and trajectory specifications of `PnPSplit⁺`
  (`Papers.arxiv_2607_26864.pnpSplitPlusStep`,
  `Papers.arxiv_2607_26864.IsPnPSplitPlusTrajectory`), alongside the literally printed
  `+ b`-omitted step (`Papers.arxiv_2607_26864.pnpSplitPlusPrintedStep`).
- **Proposition 2.2 (`\label{prp:convpnp}`, `\eqref{eq:mineProp}`, `L274–289`, repaired)**:
  for any maximally monotone operator `A : ℝ^n → Set ℝ^n` with unit-step resolvent `D_ϑ = J_A`,
  blur matrix `H` satisfying `IsBlurMatrix H`, background `b > 0`, data `g ∈ nonnegOrthant m`,
  step `γ > 0`, and nonempty zero set of the `γ⁻¹`-scaled primal inclusion
  `0 ∈ Hᵀ ∇KL(H x̄ + b, g) + γ⁻¹ • A(x̄) + N_{ℝ^n_+}(x̄)`, every `PnPSplit⁺` trajectory
  `(x^k, w^k, λ^k)` from arbitrary initial `(w^0, λ^0)` converges strongly (`x^k → x̃`,
  `w^k → ŵ`, `λ^k → λ̂`) to a zero `x̃ ∈ nonnegOrthant n` satisfying
  `0 ∈ Hᵀ ∇KL(H x̃ + b, g) + γ⁻¹ • A(x̃) + N_{ℝ^n_+}(x̃)`.
  Both the unconditional form (using `Hᵀ H + 2 I ≻ 0` to verify `\eqref{eq:mineProp}`
  automatically, `Papers.arxiv_2607_26864.pnpSplitPlus_convergence`) and the explicit
  `\eqref{eq:mineProp}` uniqueness form
  (`Papers.arxiv_2607_26864.pnpSplitPlus_convergence_of_unique_ls`) are proved, together with the
  `γ = 1` unscaled specialization
  (`Papers.arxiv_2607_26864.pnpSplitPlus_convergence_unit_gamma`).

## Main declarations

- `Papers.arxiv_2607_26864.isFirmlyNonexpansive_iff_norm_sq_le_inner`,
  `Papers.arxiv_2607_26864.exists_isMaximalMonotone_resolvent_one_of_isFirmlyNonexpansive`
- `Papers.arxiv_2607_26864.subdifferential_poissonKL_eq_singleton_of_pos`,
  `Papers.arxiv_2607_26864.pnpPrimalZeroAt`, `Papers.arxiv_2607_26864.pnpSplitOp`,
  `Papers.arxiv_2607_26864.isMaximalMonotone_pnpSplitOp`,
  `Papers.arxiv_2607_26864.resolvent_pnpSplitOp`
- `Papers.arxiv_2607_26864.pnpSplitPlusStep`, `Papers.arxiv_2607_26864.pnpSplitPlusPrintedStep`,
  `Papers.arxiv_2607_26864.IsPnPSplitPlusTrajectory`,
  `Papers.arxiv_2607_26864.pnpSplitPlusTrajectory_exists`
- `Papers.arxiv_2607_26864.existsUnique_isMinOn_mineProp`,
  `Papers.arxiv_2607_26864.pnpSplitPlus_convergence`,
  `Papers.arxiv_2607_26864.pnpSplitPlus_convergence_of_unique_ls`,
  `Papers.arxiv_2607_26864.pnpSplitPlus_convergence_unit_gamma`

## Source correspondence

Read against `ARXIV.tex` (`arXiv:2607.26864v2`):
- `\label{def:FNE}` (`L245–254`): `isFirmlyNonexpansive_iff_norm_sq_le_inner`.
- Minty resolvent remark (`L255`):
  `exists_isMaximalMonotone_resolvent_one_of_isFirmlyNonexpansive`.
- `\label{al:pnpsplit+}` (`L256–273`): `pnpSplitPlusStep`, `pnpSplitPlusPrintedStep`,
  `IsPnPSplitPlusTrajectory`, `pnpSplitPlusTrajectory_exists`.
- `\label{prp:convpnp}` and `\eqref{eq:mineProp}` (`L274–289`): `pnpPrimalZeroAt`,
  `existsUnique_isMinOn_mineProp`, `pnpSplitPlus_convergence`,
  `pnpSplitPlus_convergence_of_unique_ls`, `pnpSplitPlus_convergence_unit_gamma`.

## Formalization Notes

Proposition 2.2 (`\label{prp:convpnp}`, `L274–289`, citing `[benfenati2025plug, Prop. 2]`) has
three statement discrepancies when read literally for fixed `D_{γβ} = D_ϑ = J_A` and arbitrary
`γ > 0`:
1. Inherited from Algorithm 1 (`L231`), line 264 omits `+ b` inside `w₁^{k+1}` (repaired in
   `pnpSplitPlusStep`).
2. Because `D_ϑ = J_A = (I + A)⁻¹ = (I + γ (γ⁻¹ A))⁻¹` is held fixed while the KL proximity step
   uses parameter `γ`, the ADMM fixed-point equation is `γ⁻¹ • λ̂₂ ∈ (γ⁻¹ • A)(x̃)`, i.e.
   `0 ∈ Hᵀ ∇KL(H x̃ + b, g) + γ⁻¹ • A(x̃) + N_{ℝ^n_+}(x̃)` (which coincides with the unscaled
   display at `L277` when `γ = 1` or when `A` is rescaled by `γ`).
3. Existence of a zero of the monotone inclusion (`hsol`) is required: without a zero, `D_ϑ` can
   be a fixed-point-free firmly nonexpansive translation on `[0, ∞)` causing `{λ^k}`, `{w^k}`, and
   `{x^k}` to diverge even though `\eqref{eq:mineProp}` has a unique solution for every `(ŵ, λ̂)`.
Counterexamples on genuine Euclidean carriers satisfying all standing assumptions are formalized in
`Papers.arxiv_2607_26864.Errata` and documented in `README.md#formalization-notes`.
-/

@[expose] public section

open Filter Matrix Set Topology
open scoped NNReal RealInnerProductSpace

namespace Papers.arxiv_2607_26864

/-! ### 1. Firm Nonexpansiveness and Minty Resolvent Representation -/

section FirmlyNonexpansive

/-- **Inner-product characterization of firm nonexpansiveness** (`\label{def:FNE}`, `L245–254`):
on any real inner product space `E`, `T : E → E` is firmly nonexpansive if and only if
`‖T x - T y‖ ^ 2 ≤ ⟪x - y, T x - T y⟫` for every `x, y : E`. -/
theorem isFirmlyNonexpansive_iff_norm_sq_le_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {T : E → E} :
    IsFirmlyNonexpansive T ↔ ∀ x y : E, ‖T x - T y‖ ^ 2 ≤ ⟪x - y, T x - T y⟫ := by
  rw [isFirmlyNonexpansive_iff_isCocoercive_one, isCocoercive_iff]
  refine ⟨fun h x y ↦ ?_, fun h x y ↦ ?_⟩
  · simpa only [one_mul, real_inner_comm] using h x y
  · simpa only [one_mul, real_inner_comm] using h x y

/-- **Minty–Eckstein–Bertsekas resolvent characterization** (`L255`): on any real Hilbert space,
`T : E → E` is firmly nonexpansive if and only if `T = MonotoneOperator.resolvent A 1` for a
maximally monotone operator `A : E → Set E`. -/
theorem exists_isMaximalMonotone_resolvent_one_of_isFirmlyNonexpansive {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {T : E → E} :
    IsFirmlyNonexpansive T ↔
      ∃ A : E → Set E, MonotoneOperator.IsMaximalMonotone A ∧
        MonotoneOperator.resolvent A 1 = T :=
  MonotoneOperator.isFirmlyNonexpansive_iff_exists_isMaximalMonotone_resolvent zero_lt_one

end FirmlyNonexpansive

/-! ### 2. Interior Subdifferential of `poissonKL` and Product Monotone Operator -/

section ProductMonotoneAndSubdiff

/-- At any strictly positive intensity vector `w` (`∀ i, 0 < w i`) with nonnegative data
`g ∈ nonnegOrthant m`, the convex subdifferential of `poissonKL · g` at `w` is the singleton
`{1 - g / w}`. -/
theorem subdifferential_poissonKL_eq_singleton_of_pos {m : ℕ}
    {w g : EuclideanSpace ℝ (Fin m)} (hw : ∀ i, 0 < w i) (hg : g ∈ nonnegOrthant m) :
    TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin m))) (fun z ↦ poissonKL z g) w =
      {WithLp.toLp 2 (fun i : Fin m ↦ 1 - g i / w i)} := by
  let v₀ : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun i : Fin m ↦ 1 - g i / w i)
  ext v
  simp only [mem_singleton_iff]
  constructor
  · intro hv
    rw [TauCeti.mem_subdifferential_iff] at hv
    obtain ⟨_, _, hineq⟩ := hv
    ext i₀
    classical
    let e : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun i ↦ if i = i₀ then 1 else 0)
    have hscalar : ∀ s : ℝ,
        HasDerivAt
          (fun t : ℝ ↦ g i₀ * Real.log (g i₀ / (w i₀ + s * t)) + (w i₀ + s * t) - g i₀)
          (s * v₀ i₀) 0 := fun s ↦ by
      have hw₀ : 0 < w i₀ := hw i₀
      have h1 : HasDerivAt (fun t : ℝ ↦ w i₀ + s * t) s 0 := by
        have hm : HasDerivAt (fun t : ℝ ↦ s * t) s 0 := by
          simpa only [mul_one] using (hasDerivAt_id' (0 : ℝ)).const_mul s
        exact hm.const_add (w i₀)
      rcases eq_or_lt_of_le (hg i₀) with hgi | hgi
      · have hd : v₀ i₀ = 1 := by simp [v₀, ← hgi]
        rw [hd, mul_one, ← hgi]
        simpa using (h1.const_add (0 : ℝ)).sub_const (0 : ℝ)
      · have hdiv : HasDerivAt (fun u : ℝ ↦ g i₀ / u) (-(g i₀ / w i₀ ^ 2)) (w i₀ + s * 0) := by
          rw [mul_zero, add_zero]
          have h := (hasDerivAt_inv hw₀.ne').const_mul (g i₀)
          have hfun : (fun u : ℝ ↦ g i₀ * u⁻¹) = fun u ↦ g i₀ / u :=
            funext fun _ ↦ (div_eq_mul_inv ..).symm
          rw [hfun] at h
          exact h.congr_deriv (by field_simp [hw₀.ne'])
        have hlog : HasDerivAt (fun u : ℝ ↦ Real.log (g i₀ / u)) (-(w i₀)⁻¹) (w i₀ + s * 0) := by
          have hpos_div : 0 < g i₀ / (w i₀ + s * 0) := by
            rw [mul_zero, add_zero]; exact div_pos hgi hw₀
          exact ((Real.hasDerivAt_log hpos_div.ne').comp (w i₀ + s * 0) hdiv).congr_deriv
            (by rw [mul_zero, add_zero]; field_simp [hgi.ne', hw₀.ne'])
        have hcomp := (((hlog.comp (0 : ℝ) h1).const_mul (g i₀)).add h1).sub_const (g i₀)
        refine hcomp.congr_deriv ?_
        simp only [v₀]
        field_simp [hw₀.ne']
        ring
    have hbound : ∀ t : ℝ, |t| < w i₀ / 2 →
        t * v i₀ ≤ (g i₀ * Real.log (g i₀ / (w i₀ + t)) + (w i₀ + t) - g i₀) -
          (g i₀ * Real.log (g i₀ / w i₀) + w i₀ - g i₀) := fun t ht ↦ by
      have hwt_pos : ∀ i : Fin m, 0 < (w + t • e) i := fun i ↦ by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e]
        split_ifs with hi
        · subst hi; linarith [(abs_lt.mp ht).1, hw i]
        · simpa using hw i
      have hsub := hineq (w + t • e)
      have hinner_te : (innerₗ (EuclideanSpace ℝ (Fin m)) ((w + t • e) - w)) v = t * v i₀ := by
        rw [add_sub_cancel_left, innerₗ_apply_apply, PiLp.inner_apply]
        simp [e, Finset.sum_ite_eq', mul_comm]
      rw [poissonKL_of_pos hw hg, poissonKL_of_pos hwt_pos hg, hinner_te,
        ← EReal.coe_add, EReal.coe_le_coe_iff] at hsub
      have hdiff_sum :
          (∑ i : Fin m,
              (g i * Real.log (g i / (w + t • e) i) + (w + t • e) i - g i)) -
            (∑ i : Fin m, (g i * Real.log (g i / w i) + w i - g i)) =
          (g i₀ * Real.log (g i₀ / (w i₀ + t)) + (w i₀ + t) - g i₀) -
            (g i₀ * Real.log (g i₀ / w i₀) + w i₀ - g i₀) := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i₀]
        · simp [e]
        · intro i _ hi
          simp [e, hi]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ i₀))
      linarith
    have hopen : Ioo 0 (w i₀ / 2) ∈ 𝓝[>] (0 : ℝ) :=
      mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
        ⟨Iio (w i₀ / 2), isOpen_Iio.mem_nhds (half_pos (hw i₀)), fun t ht ↦ ⟨ht.2, ht.1⟩⟩
    have hle_right : v i₀ ≤ v₀ i₀ := by
      have hlim : Tendsto
          (fun t : ℝ ↦ t⁻¹ * ((g i₀ * Real.log (g i₀ / (w i₀ + t)) + (w i₀ + t) - g i₀) -
            (g i₀ * Real.log (g i₀ / w i₀) + w i₀ - g i₀)))
          (𝓝[>] 0) (𝓝 (v₀ i₀)) := by
        simpa only [one_mul, mul_zero, add_zero, zero_add, smul_eq_mul] using
          (hscalar 1).tendsto_slope_zero_right
      refine ge_of_tendsto hlim ?_
      filter_upwards [hopen] with t ht
      have habs : |t| < w i₀ / 2 := by rw [abs_of_pos ht.1]; exact ht.2
      have hm := mul_le_mul_of_nonneg_left (hbound t habs) (inv_nonneg.mpr ht.1.le)
      rwa [inv_mul_cancel_left₀ ht.1.ne'] at hm
    have hle_left : v₀ i₀ ≤ v i₀ := by
      have hlim_neg : Tendsto
          (fun t : ℝ ↦ t⁻¹ * ((g i₀ * Real.log (g i₀ / (w i₀ + (-1) * t)) +
              (w i₀ + (-1) * t) - g i₀) -
            (g i₀ * Real.log (g i₀ / w i₀) + w i₀ - g i₀)))
          (𝓝[>] 0) (𝓝 (-v₀ i₀)) := by
        simpa only [neg_one_mul, mul_zero, add_zero, zero_add, smul_eq_mul] using
          (hscalar (-1)).tendsto_slope_zero_right
      have hge_neg : -v i₀ ≤ -v₀ i₀ := by
        refine ge_of_tendsto hlim_neg ?_
        filter_upwards [hopen] with t ht
        have habs : |(-1) * t| < w i₀ / 2 := by
          rw [neg_one_mul, abs_neg, abs_of_pos ht.1]; exact ht.2
        have hm := mul_le_mul_of_nonneg_left (hbound ((-1) * t) habs) (inv_nonneg.mpr ht.1.le)
        have h1 : t⁻¹ * (((-1) * t) * v i₀) = -v i₀ := by field_simp [ht.1.ne']
        rwa [h1] at hm
      linarith
    exact le_antisymm hle_right hle_left
  · rintro rfl
    let y : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun i ↦ w i + (1 - g i / w i))
    have hp_eq : klProxVec 1 g y = w := by
      ext i
      simp only [klProxVec_apply, klProxScalar_def, y]
      have hdisc : (w i + (1 - g i / w i) - 1) ^ 2 + 4 * 1 * g i =
          (w i + g i / w i) ^ 2 := by
        field_simp [(hw i).ne']; ring
      have hnn : 0 ≤ w i + g i / w i := add_nonneg (hw i).le (div_nonneg (hg i) (hw i).le)
      rw [hdisc, Real.sqrt_sq hnn]
      field_simp [(hw i).ne']; ring
    have hmem := smul_sub_klProxVec_mem_subdifferential zero_lt_one hg y
    rw [hp_eq, inv_one, one_smul] at hmem
    have hy_sub : y - w = v₀ := by
      ext i; simp [y, v₀]
    rwa [hy_sub] at hmem

private lemma isMaximalMonotone_prod2 {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {A₁ : H₁ → Set H₁} {A₂ : H₂ → Set H₂}
    (h₁ : MonotoneOperator.IsMaximalMonotone A₁)
    (h₂ : MonotoneOperator.IsMaximalMonotone A₂) :
    MonotoneOperator.IsMaximalMonotone
      (fun p : WithLp 2 (H₁ × H₂) ↦
        {u : WithLp 2 (H₁ × H₂) | u.ofLp.1 ∈ A₁ p.ofLp.1 ∧ u.ofLp.2 ∈ A₂ p.ofLp.2}) := by
  have hmono : MonotoneOperator.IsSetMonotone
      (fun p : WithLp 2 (H₁ × H₂) ↦
        {u : WithLp 2 (H₁ × H₂) | u.ofLp.1 ∈ A₁ p.ofLp.1 ∧ u.ofLp.2 ∈ A₂ p.ofLp.2}) :=
    fun p q u v hu hv ↦ by
      rw [WithLp.prod_inner_apply]
      exact add_nonneg (h₁.isSetMonotone hu.1 hv.1) (h₂.isSetMonotone hu.2 hv.2)
  refine hmono.isMaximalMonotone_of_surjective_id_add fun q ↦ ?_
  obtain ⟨x₁, hx₁⟩ := h₁.surjective_id_add q.ofLp.1
  obtain ⟨x₂, hx₂⟩ := h₂.surjective_id_add q.ofLp.2
  exact ⟨WithLp.toLp 2 (x₁, x₂), hx₁, hx₂⟩

private lemma resolvent_prod2 {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {A₁ : H₁ → Set H₁} {A₂ : H₂ → Set H₂}
    (h₁ : MonotoneOperator.IsMaximalMonotone A₁)
    (h₂ : MonotoneOperator.IsMaximalMonotone A₂)
    {γ : ℝ} (hγ : 0 < γ) (q : WithLp 2 (H₁ × H₂)) :
    MonotoneOperator.resolvent
        (fun p : WithLp 2 (H₁ × H₂) ↦
          {u : WithLp 2 (H₁ × H₂) | u.ofLp.1 ∈ A₁ p.ofLp.1 ∧ u.ofLp.2 ∈ A₂ p.ofLp.2})
        γ q =
      WithLp.toLp 2 (MonotoneOperator.resolvent A₁ γ q.ofLp.1,
        MonotoneOperator.resolvent A₂ γ q.ofLp.2) := by
  symm
  rw [(isMaximalMonotone_prod2 h₁ h₂).eq_resolvent_iff_mem hγ]
  exact ⟨h₁.sub_resolvent_mem hγ q.ofLp.1, h₂.sub_resolvent_mem hγ q.ofLp.2⟩

/-- Shifted three-block product operator on `SplitSpace m n`:
`(w'₁, w₂, w₃) ↦ ∂KL(w'₁ + b, g) × (γ⁻¹ • A)(w₂) × N_{ℝ^n_+}(w₃)`. -/
noncomputable def pnpSplitOp {m n : ℕ} (b : ℝ) (g : EuclideanSpace ℝ (Fin m)) (γ : ℝ)
    (A : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n)))
    (w : SplitSpace m n) : Set (SplitSpace m n) :=
  {u |
    splitFst u ∈
      MonotoneOperator.shiftArgOp
        (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin m))) (fun z ↦ poissonKL z g))
        (WithLp.toLp 2 (fun _ ↦ b)) (splitFst w) ∧
    splitSnd u ∈ MonotoneOperator.opSmul γ⁻¹ A (splitSnd w) ∧
    splitTrd u ∈ VariationalAnalysis.convexNormalCone (nonnegOrthant n) (splitTrd w)}

/-- Maximal monotonicity of `pnpSplitOp b g γ A` on `SplitSpace m n` (`g ∈ nonnegOrthant m`,
`γ > 0`, `IsMaximalMonotone A`). -/
theorem isMaximalMonotone_pnpSplitOp {m n : ℕ} (b : ℝ)
    {g : EuclideanSpace ℝ (Fin m)} (hg : g ∈ nonnegOrthant m) {γ : ℝ} (hγ : 0 < γ)
    {A : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n))}
    (hA : MonotoneOperator.IsMaximalMonotone A) :
    MonotoneOperator.IsMaximalMonotone (pnpSplitOp b g γ A) := by
  have h₁ : MonotoneOperator.IsMaximalMonotone
      (MonotoneOperator.shiftArgOp
        (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin m))) (fun z ↦ poissonKL z g))
        (WithLp.toLp 2 (fun _ ↦ b))) :=
    (MonotoneOperator.isMaximalMonotone_subdifferential (isProperPotential_poissonKL hg)
      (convex_epigraph_poissonKL hg) (lowerSemicontinuous_poissonKL hg)).shiftArgOp _
  have h₂ : MonotoneOperator.IsMaximalMonotone (MonotoneOperator.opSmul γ⁻¹ A) :=
    hA.opSmul (inv_pos.mpr hγ)
  have h₃ : MonotoneOperator.IsMaximalMonotone
      (VariationalAnalysis.convexNormalCone (nonnegOrthant n)) :=
    MonotoneOperator.isMaximalMonotone_convexNormalCone (nonnegOrthant_nonempty n)
      (isClosed_nonnegOrthant n) (convex_nonnegOrthant n)
  exact isMaximalMonotone_prod2 h₁ (isMaximalMonotone_prod2 h₂ h₃)

/-- Closed-form `γ`-resolvent of `pnpSplitOp b g γ A`:
- block 1 is `klProxVec γ g (y₁ + b) - b`,
- block 2 is `resolvent A 1 y₂` (the fixed PnP denoiser `D_ϑ = J_A`),
- block 3 is `orthantProj y₃`. -/
theorem resolvent_pnpSplitOp {m n : ℕ} (b : ℝ)
    {g : EuclideanSpace ℝ (Fin m)} (hg : g ∈ nonnegOrthant m) {γ : ℝ} (hγ : 0 < γ)
    {A : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n))}
    (hA : MonotoneOperator.IsMaximalMonotone A) (y : SplitSpace m n) :
    MonotoneOperator.resolvent (pnpSplitOp b g γ A) γ y =
      mkSplit
        (klProxVec γ g (splitFst y + WithLp.toLp 2 (fun _ ↦ b)) - WithLp.toLp 2 (fun _ ↦ b))
        (MonotoneOperator.resolvent A 1 (splitSnd y))
        (orthantProj (splitTrd y)) := by
  have hKL : MonotoneOperator.IsMaximalMonotone
      (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin m))) (fun z ↦ poissonKL z g)) :=
    MonotoneOperator.isMaximalMonotone_subdifferential (isProperPotential_poissonKL hg)
      (convex_epigraph_poissonKL hg) (lowerSemicontinuous_poissonKL hg)
  have h₁ := hKL.shiftArgOp (WithLp.toLp 2 (fun _ : Fin m ↦ b))
  have h₂ : MonotoneOperator.IsMaximalMonotone (MonotoneOperator.opSmul γ⁻¹ A) :=
    hA.opSmul (inv_pos.mpr hγ)
  have h₃ : MonotoneOperator.IsMaximalMonotone
      (VariationalAnalysis.convexNormalCone (nonnegOrthant n)) :=
    MonotoneOperator.isMaximalMonotone_convexNormalCone (nonnegOrthant_nonempty n)
      (isClosed_nonnegOrthant n) (convex_nonnegOrthant n)
  have hprod1 := resolvent_prod2 h₁ (isMaximalMonotone_prod2 h₂ h₃) hγ y
  have hprod2 := resolvent_prod2 h₂ h₃ hγ y.ofLp.2
  have hop_eq : pnpSplitOp b g γ A =
      (fun p : SplitSpace m n ↦
        {u : SplitSpace m n |
          u.ofLp.1 ∈
            MonotoneOperator.shiftArgOp
              (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin m))) (fun z ↦ poissonKL z g))
              (WithLp.toLp 2 (fun _ ↦ b)) p.ofLp.1 ∧
          u.ofLp.2 ∈
            {v : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) |
              v.ofLp.1 ∈ MonotoneOperator.opSmul γ⁻¹ A p.ofLp.2.ofLp.1 ∧
              v.ofLp.2 ∈
                VariationalAnalysis.convexNormalCone (nonnegOrthant n) p.ofLp.2.ofLp.2}}) :=
    rfl
  rw [hop_eq, hprod1, hprod2]
  apply splitSpace_ext
  · change MonotoneOperator.resolvent
        (MonotoneOperator.shiftArgOp
          (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin m))) (fun z ↦ poissonKL z g))
          (WithLp.toLp 2 (fun _ ↦ b))) γ (splitFst y) =
      klProxVec γ g (splitFst y + WithLp.toLp 2 (fun _ ↦ b)) - WithLp.toLp 2 (fun _ ↦ b)
    rw [hKL.resolvent_shiftArgOp _ hγ, ← klProxVec_eq_resolvent hγ hg]
  · change MonotoneOperator.resolvent (MonotoneOperator.opSmul γ⁻¹ A) γ (splitSnd y) =
      MonotoneOperator.resolvent A 1 (splitSnd y)
    rw [hA.resolvent_opSmul (inv_pos.mpr hγ) hγ, mul_inv_cancel₀ hγ.ne']
  · change MonotoneOperator.resolvent
        (VariationalAnalysis.convexNormalCone (nonnegOrthant n)) γ (splitTrd y) =
      orthantProj (splitTrd y)
    rw [orthantProj_eq_resolvent_normalCone hγ]

end ProductMonotoneAndSubdiff

/-! ### 3. `PnPSplit⁺` Algorithm and Repaired Proposition 2.2 -/

section PnPSplitConvergence

/-- Primal zero-inclusion condition (`L277`, with the exact `γ⁻¹` scaling from fixed `D_ϑ = J_A`):
`x ∈ nonnegOrthant n` and `0 ∈ Hᵀ ∇KL(H x + b, g) + γ⁻¹ • A(x) + N_{ℝ^n_+}(x)`. -/
def pnpPrimalZeroAt {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) (b : ℝ)
    (g : EuclideanSpace ℝ (Fin m)) (γ : ℝ)
    (A : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  x ∈ nonnegOrthant n ∧
    ∃ uA ∈ A x, ∃ uN ∈ VariationalAnalysis.convexNormalCone (nonnegOrthant n) x,
      poissonDataGrad H b g x + γ⁻¹ • uA + uN = 0

/-- Definitional unfolding of `Papers.arxiv_2607_26864.pnpPrimalZeroAt`. -/
theorem pnpPrimalZeroAt_def {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) (b : ℝ)
    (g : EuclideanSpace ℝ (Fin m)) (γ : ℝ)
    (A : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    pnpPrimalZeroAt H b g γ A x ↔
      x ∈ nonnegOrthant n ∧
        ∃ uA ∈ A x, ∃ uN ∈ VariationalAnalysis.convexNormalCone (nonnegOrthant n) x,
          poissonDataGrad H b g x + γ⁻¹ • uA + uN = 0 :=
  Iff.rfl

/-- At `γ = 1`, `pnpPrimalZeroAt H b g 1 A x` simplifies directly to the unscaled display in
Proposition 2.2 (`L277`): `0 ∈ Hᵀ ∇KL(H x + b, g) + A(x) + N_{ℝ^n_+}(x)`. -/
theorem pnpPrimalZeroAt_one_iff {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) (b : ℝ)
    (g : EuclideanSpace ℝ (Fin m))
    (A : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    pnpPrimalZeroAt H b g 1 A x ↔
      x ∈ nonnegOrthant n ∧
        ∃ uA ∈ A x, ∃ uN ∈ VariationalAnalysis.convexNormalCone (nonnegOrthant n) x,
          poissonDataGrad H b g x + uA + uN = 0 := by
  simp [pnpPrimalZeroAt_def]

/-- Equivalence between `pnpPrimalZeroAt H b g γ A x` and the three-block subspace saddle-point
stationarity `∃ u ∈ pnpSplitOp b g γ A (splitOp H x), (splitOp H)* u = 0` under `IsBlurMatrix H`,
`b > 0`, and `g ∈ nonnegOrthant m`. -/
theorem pnpPrimalZeroAt_iff_exists_adjoint_eq_zero {m n : ℕ} {H : Matrix (Fin m) (Fin n) ℝ}
    (hH : IsBlurMatrix H) {b : ℝ} (hb : 0 < b) {g : EuclideanSpace ℝ (Fin m)}
    (hg : g ∈ nonnegOrthant m) (γ : ℝ)
    (A : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    pnpPrimalZeroAt H b g γ A x ↔
      ∃ u ∈ pnpSplitOp b g γ A (splitOp H x),
        ContinuousLinearMap.adjoint (splitOp H) u = 0 := by
  let bVec : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun _ ↦ b)
  constructor
  · rintro ⟨hx, uA, huA, uN, huN, hsum⟩
    have hpos : ∀ i : Fin m, 0 < (blurCLM H x + bVec) i := fun i ↦
      add_pos_of_nonneg_of_pos (mulVec_nonneg_of_isBlurMatrix hH hx i) hb
    let u₁ : EuclideanSpace ℝ (Fin m) :=
      WithLp.toLp 2 (fun i : Fin m ↦ 1 - g i / ((H *ᵥ x.ofLp) i + b))
    have hu₁ : u₁ ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin m)))
        (fun z ↦ poissonKL z g) (blurCLM H x + bVec) := by
      rw [subdifferential_poissonKL_eq_singleton_of_pos hpos hg, mem_singleton_iff]
      rfl
    refine ⟨mkSplit u₁ (γ⁻¹ • uA) uN, ⟨hu₁, ⟨uA, huA, rfl⟩, huN⟩, ?_⟩
    rw [adjoint_splitOp_apply, splitFst_mkSplit, splitSnd_mkSplit, splitTrd_mkSplit]
    exact hsum
  · rintro ⟨u, ⟨hu₁, ⟨uA, huA, hu₂_eq⟩, hu₃⟩, hadj⟩
    have hx : x ∈ nonnegOrthant n :=
      (VariationalAnalysis.mem_convexNormalCone_iff.mp hu₃).1
    have hpos : ∀ i : Fin m, 0 < (blurCLM H x + bVec) i := fun i ↦
      add_pos_of_nonneg_of_pos (mulVec_nonneg_of_isBlurMatrix hH hx i) hb
    change splitFst u ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin m)))
      (fun z ↦ poissonKL z g) (blurCLM H x + bVec) at hu₁
    rw [subdifferential_poissonKL_eq_singleton_of_pos hpos hg, mem_singleton_iff] at hu₁
    refine ⟨hx, uA, huA, splitTrd u, hu₃, ?_⟩
    rw [adjoint_splitOp_apply, hu₁, ← hu₂_eq] at hadj
    exact hadj

/-- One step `(w^k, λ^k) ↦ (x^{k+1}, w^{k+1}, λ^{k+1})` of **`PnPSplit⁺`**
(`\label{al:pnpsplit+}`, `L256–273`) with denoiser `D` and consistent `+ b` shift. -/
noncomputable def pnpSplitPlusStep {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) (b : ℝ)
    (g : EuclideanSpace ℝ (Fin m)) (γ : ℝ)
    (D : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (w lam : SplitSpace m n) :
    EuclideanSpace ℝ (Fin n) × SplitSpace m n × SplitSpace m n :=
  let xNext := pidsplitXUpdate H b w lam
  let w₁Next := klProxVec γ g (blurCLM H xNext + WithLp.toLp 2 (fun _ ↦ b) + splitFst lam)
  let w₂Next := D (xNext + splitSnd lam)
  let w₃Next := orthantProj (xNext + splitTrd lam)
  let wNext := mkSplit w₁Next w₂Next w₃Next
  let lamNext := lam + (splitOp H xNext + splitShift b) - wNext
  (xNext, wNext, lamNext)

/-- Definitional unfolding of `Papers.arxiv_2607_26864.pnpSplitPlusStep`. -/
theorem pnpSplitPlusStep_def {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) (b : ℝ)
    (g : EuclideanSpace ℝ (Fin m)) (γ : ℝ)
    (D : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (w lam : SplitSpace m n) :
    pnpSplitPlusStep H b g γ D w lam =
      let xNext := pidsplitXUpdate H b w lam
      let w₁Next := klProxVec γ g (blurCLM H xNext + WithLp.toLp 2 (fun _ ↦ b) + splitFst lam)
      let w₂Next := D (xNext + splitSnd lam)
      let w₃Next := orthantProj (xNext + splitTrd lam)
      let wNext := mkSplit w₁Next w₂Next w₃Next
      let lamNext := lam + (splitOp H xNext + splitShift b) - wNext
      (xNext, wNext, lamNext) :=
  rfl

/-- Literally printed one-step formula of `\label{al:pnpsplit+}` (`L262–271`, omitting `+ b` in
`w₁^{k+1}` and in `λ^{k+1}`). -/
noncomputable def pnpSplitPlusPrintedStep {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) (b : ℝ)
    (g : EuclideanSpace ℝ (Fin m)) (γ : ℝ)
    (D : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (w lam : SplitSpace m n) :
    EuclideanSpace ℝ (Fin n) × SplitSpace m n × SplitSpace m n :=
  let xNext := pidsplitXUpdate H b w lam
  let w₁Next := klProxVec γ g (blurCLM H xNext + splitFst lam)
  let w₂Next := D (xNext + splitSnd lam)
  let w₃Next := orthantProj (xNext + splitTrd lam)
  let wNext := mkSplit w₁Next w₂Next w₃Next
  let lamNext := lam + splitOp H xNext - wNext
  (xNext, wNext, lamNext)

/-- Definitional unfolding of `Papers.arxiv_2607_26864.pnpSplitPlusPrintedStep`. -/
theorem pnpSplitPlusPrintedStep_def {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) (b : ℝ)
    (g : EuclideanSpace ℝ (Fin m)) (γ : ℝ)
    (D : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (w lam : SplitSpace m n) :
    pnpSplitPlusPrintedStep H b g γ D w lam =
      let xNext := pidsplitXUpdate H b w lam
      let w₁Next := klProxVec γ g (blurCLM H xNext + splitFst lam)
      let w₂Next := D (xNext + splitSnd lam)
      let w₃Next := orthantProj (xNext + splitTrd lam)
      let wNext := mkSplit w₁Next w₂Next w₃Next
      let lamNext := lam + splitOp H xNext - wNext
      (xNext, wNext, lamNext) :=
  rfl

/-- Predicate stating that `(x, w, lam)` is a sequence generated by `PnPSplit⁺`. -/
def IsPnPSplitPlusTrajectory {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) (b : ℝ)
    (g : EuclideanSpace ℝ (Fin m)) (γ : ℝ)
    (D : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (w lam : ℕ → SplitSpace m n) : Prop :=
  ∀ k : ℕ, (x (k + 1), w (k + 1), lam (k + 1)) = pnpSplitPlusStep H b g γ D (w k) (lam k)

private lemma trajectory_step_eqs {m n : ℕ} {H : Matrix (Fin m) (Fin n) ℝ} {b : ℝ}
    {g : EuclideanSpace ℝ (Fin m)} (hg : g ∈ nonnegOrthant m) {γ : ℝ} (hγ : 0 < γ)
    {D : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {A : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n))}
    (hA : MonotoneOperator.IsMaximalMonotone A)
    (hD : D = MonotoneOperator.resolvent A 1)
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {w lam : ℕ → SplitSpace m n}
    (htraj : IsPnPSplitPlusTrajectory H b g γ D x w lam) (k : ℕ) :
    ContinuousLinearMap.adjoint (splitOp H)
        (splitOp H (x (k + 1)) - ((w k - splitShift b) - lam k)) = 0 ∧
      (w (k + 1) - splitShift b) =
        MonotoneOperator.resolvent (pnpSplitOp b g γ A) γ (splitOp H (x (k + 1)) + lam k) ∧
      lam (k + 1) = lam k + splitOp H (x (k + 1)) - (w (k + 1) - splitShift b) := by
  have hstep := htraj k
  have hx_eq : x (k + 1) = pidsplitXUpdate H b (w k) (lam k) := congrArg Prod.fst hstep
  have hw_eq : w (k + 1) =
      mkSplit
        (klProxVec γ g (blurCLM H (x (k + 1)) + WithLp.toLp 2 (fun _ ↦ b) + splitFst (lam k)))
        (D (x (k + 1) + splitSnd (lam k)))
        (orthantProj (x (k + 1) + splitTrd (lam k))) := by
    have h := congrArg (fun p ↦ p.2.1) hstep
    simpa only [pnpSplitPlusStep, ← hx_eq] using h
  have hlam_eq : lam (k + 1) = lam k + (splitOp H (x (k + 1)) + splitShift b) - w (k + 1) := by
    have h := congrArg (fun p ↦ p.2.2) hstep
    dsimp only [pnpSplitPlusStep] at h
    rw [← hx_eq, ← hw_eq] at h
    exact h
  refine ⟨?_, ?_, ?_⟩
  · rw [hx_eq]
    exact adjoint_splitOp_pidsplitXUpdate_eq_zero H b (w k) (lam k)
  · rw [resolvent_pnpSplitOp b hg hγ hA, hw_eq, hD]
    ext j
    · simp only [splitFst_sub, splitFst_mkSplit, splitFst_splitShift, klProxVec_apply,
        splitFst_add, splitOp_apply, blurCLM_apply, PiLp.sub_apply, PiLp.add_apply]
      congr 1
      exact congrArg (klProxScalar γ (g j)) (by ring)
    · simp only [splitSnd_sub, splitSnd_mkSplit, splitSnd_splitShift, sub_zero, splitSnd_add,
        splitOp_apply]
    · simp only [splitTrd_sub, splitTrd_mkSplit, splitTrd_splitShift, sub_zero, splitTrd_add,
        splitOp_apply]
  · rw [hlam_eq]
    abel

/-- From any initial `(x₀, w₀, lam₀)`, the recursive `PnPSplit⁺` iteration generates a valid
`IsPnPSplitPlusTrajectory`. -/
theorem pnpSplitPlusTrajectory_exists {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) (b : ℝ)
    (g : EuclideanSpace ℝ (Fin m)) (γ : ℝ)
    (D : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (w₀ lam₀ : SplitSpace m n) :
    ∃ (x : ℕ → EuclideanSpace ℝ (Fin n)) (w lam : ℕ → SplitSpace m n),
      x 0 = x₀ ∧ w 0 = w₀ ∧ lam 0 = lam₀ ∧
      IsPnPSplitPlusTrajectory H b g γ D x w lam := by
  let state : ℕ → SplitSpace m n × SplitSpace m n :=
    Nat.rec (w₀, lam₀) fun _ p ↦ (pnpSplitPlusStep H b g γ D p.1 p.2).2
  let x : ℕ → EuclideanSpace ℝ (Fin n)
    | 0 => x₀
    | k + 1 => (pnpSplitPlusStep H b g γ D (state k).1 (state k).2).1
  refine ⟨x, fun k ↦ (state k).1, fun k ↦ (state k).2, rfl, rfl, rfl, fun k ↦ ?_⟩
  rcases h : pnpSplitPlusStep H b g γ D (state k).1 (state k).2 with ⟨xk, wk, lamk⟩
  simp [x, state, h]

/-- Uniqueness of the limiting quadratic subproblem `\eqref{eq:mineProp}` (`L283–288`): for every
`H ∈ ℝ^{m × n}`, `b ∈ ℝ`, `γ > 0`, and `(wHat, lamHat)`, the functional
`y ↦ (1 / (2 * γ)) * ‖splitOp H y - ((wHat - splitShift b) - lamHat)‖ ^ 2` admits a unique global
minimizer on `EuclideanSpace ℝ (Fin n)`. -/
theorem existsUnique_isMinOn_mineProp {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) (b : ℝ)
    {γ : ℝ} (hγ : 0 < γ) (wHat lamHat : SplitSpace m n) :
    ∃! y : EuclideanSpace ℝ (Fin n),
      IsMinOn
        (fun v : EuclideanSpace ℝ (Fin n) ↦
          (1 / (2 * γ)) * ‖splitOp H v - ((wHat - splitShift b) - lamHat)‖ ^ 2)
        univ y := by
  let z := (wHat - splitShift b) - lamHat
  obtain ⟨y₀, hy₀, huniq⟩ :=
    PaperLib.MonotoneOperator.existsUnique_isMinOn_norm_apply_sub_sq_of_mul_norm_le_norm
      (Real.sqrt_pos.mpr zero_lt_two) (norm_le_norm_splitOp H) z
  have hc_pos : 0 < 1 / (2 * γ) := by positivity
  have hiff : ∀ y : EuclideanSpace ℝ (Fin n),
      IsMinOn (fun v ↦ (1 / (2 * γ)) * ‖splitOp H v - z‖ ^ 2) univ y ↔
        IsMinOn (fun v ↦ ‖splitOp H v - z‖ ^ 2) univ y := fun y ↦ by
    simp only [isMinOn_iff, mem_univ, forall_true_left]
    exact ⟨fun h v ↦ le_of_mul_le_mul_left (h v) hc_pos,
      fun h v ↦ mul_le_mul_of_nonneg_left (h v) hc_pos.le⟩
  exact ⟨y₀, (hiff y₀).mpr hy₀, fun y hy ↦ huniq y ((hiff y).mp hy)⟩

/-- **Repaired Proposition 2.2 (`\label{prp:convpnp}`, `L274–289`)**: let `D` be firmly
nonexpansive with maximally monotone representation `D = resolvent A 1`, `H` satisfy
`IsBlurMatrix H`, `b > 0`, `g ∈ nonnegOrthant m`, `γ > 0`, and assume the primal inclusion admits
at least one zero (`∃ xBar, pnpPrimalZeroAt H b g γ A xBar`). Then for any initial state, every
`PnPSplit⁺` trajectory `(x^k, w^k, λ^k)` converges strongly (`x^k → x̃`, `w^k → ŵ`, `λ^k → λ̂`),
both primal and dual residuals converge to `0`, and the limit `x̃` satisfies
`pnpPrimalZeroAt H b g γ A x̃` (`0 ∈ Hᵀ ∇KL(H x̃ + b, g) + γ⁻¹ • A(x̃) + N_{ℝ^n_+}(x̃)`). -/
theorem pnpSplitPlus_convergence {m n : ℕ} {H : Matrix (Fin m) (Fin n) ℝ}
    (hH : IsBlurMatrix H) {b : ℝ} (hb : 0 < b) {g : EuclideanSpace ℝ (Fin m)}
    (hg : g ∈ nonnegOrthant m) {γ : ℝ} (hγ : 0 < γ)
    {D : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {A : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n))}
    (hA : MonotoneOperator.IsMaximalMonotone A)
    (hD : D = MonotoneOperator.resolvent A 1)
    (hsol : ∃ xBar, pnpPrimalZeroAt H b g γ A xBar)
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {w lam : ℕ → SplitSpace m n}
    (htraj : IsPnPSplitPlusTrajectory H b g γ D x w lam) :
    ∃ (xTilde : EuclideanSpace ℝ (Fin n)) (wHat lamHat : SplitSpace m n),
      Tendsto x atTop (𝓝 xTilde) ∧
      Tendsto w atTop (𝓝 wHat) ∧
      Tendsto lam atTop (𝓝 lamHat) ∧
      Tendsto (fun k ↦ ‖(splitOp H (x k) + splitShift b) - w k‖) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ‖(1 / γ) • ContinuousLinearMap.adjoint (splitOp H) (w (k + 1) - w k)‖)
        atTop (𝓝 0) ∧
      splitOp H xTilde + splitShift b = wHat ∧
      pnpPrimalZeroAt H b g γ A xTilde := by
  let wSh : ℕ → SplitSpace m n := fun k ↦ w k - splitShift b
  obtain ⟨xBar, hxBar⟩ := hsol
  obtain ⟨uBar, huBar, hadjBar⟩ :=
    (pnpPrimalZeroAt_iff_exists_adjoint_eq_zero hH hb hg γ A xBar).mp hxBar
  have hsteps := trajectory_step_eqs hg hγ hA hD htraj
  obtain ⟨xTilde, wShHat, lamHat, hx_lim, hwSh_lim, hlam_lim, hprim, hdual, hMx, _, hu_mem,
      hadj_u⟩ :=
    PaperLib.MonotoneOperator.admm_subspace_primal_convergence (Real.sqrt_pos.mpr zero_lt_two)
      (norm_le_norm_splitOp H) (isMaximalMonotone_pnpSplitOp b hg hγ hA) hγ
      ⟨xBar, uBar, huBar, hadjBar⟩
      (fun k ↦ (hsteps k).1) (fun k ↦ (hsteps k).2.1) (fun k ↦ (hsteps k).2.2)
  have hw_lim : Tendsto w atTop (𝓝 (wShHat + splitShift b)) := by
    have h := hwSh_lim.add (tendsto_const_nhds (x := splitShift b))
    exact h.congr fun k ↦ by abel
  have hprim_orig : Tendsto (fun k ↦ ‖(splitOp H (x k) + splitShift b) - w k‖) atTop (𝓝 0) :=
    hprim.congr fun k ↦ by congr 1; abel
  have hdual_scaled :
      Tendsto (fun k ↦ ‖(1 / γ) • ContinuousLinearMap.adjoint (splitOp H) (w (k + 1) - w k)‖)
        atTop (𝓝 0) := by
    have hmul := hdual.const_mul |1 / γ|
    rw [mul_zero] at hmul
    refine hmul.congr fun k ↦ ?_
    rw [norm_smul, Real.norm_eq_abs]
    congr 2
    abel_nf
  have hpnp_zero : pnpPrimalZeroAt H b g γ A xTilde :=
    (pnpPrimalZeroAt_iff_exists_adjoint_eq_zero hH hb hg γ A xTilde).mpr
      ⟨γ⁻¹ • lamHat, hu_mem, hadj_u⟩
  exact ⟨xTilde, wShHat + splitShift b, lamHat, hx_lim, hw_lim, hlam_lim, hprim_orig,
    hdual_scaled, by rw [hMx], hpnp_zero⟩

/-- **Explicit condition `(ii)` (`\eqref{eq:mineProp}`, `L282–288`) form of Proposition 2.2**:
the explicit uniqueness hypothesis on `\eqref{eq:mineProp}` directly implies full strong
convergence of `(x^k, w^k, λ^k)` via
`MonotoneOperator.admm_subspace_primal_convergence_of_unique_isMinOn`. -/
theorem pnpSplitPlus_convergence_of_unique_ls {m n : ℕ} {H : Matrix (Fin m) (Fin n) ℝ}
    (hH : IsBlurMatrix H) {b : ℝ} (hb : 0 < b) {g : EuclideanSpace ℝ (Fin m)}
    (hg : g ∈ nonnegOrthant m) {γ : ℝ} (hγ : 0 < γ)
    {D : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {A : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n))}
    (hA : MonotoneOperator.IsMaximalMonotone A)
    (hD : D = MonotoneOperator.resolvent A 1)
    (hsol : ∃ xBar, pnpPrimalZeroAt H b g γ A xBar)
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {w lam : ℕ → SplitSpace m n}
    (htraj : IsPnPSplitPlusTrajectory H b g γ D x w lam)
    (hmine : ∀ wHat lamHat : SplitSpace m n,
      Tendsto w atTop (𝓝 wHat) → Tendsto lam atTop (𝓝 lamHat) →
      ∃! y : EuclideanSpace ℝ (Fin n),
        IsMinOn
          (fun v : EuclideanSpace ℝ (Fin n) ↦
            (1 / (2 * γ)) * ‖splitOp H v - ((wHat - splitShift b) - lamHat)‖ ^ 2)
          univ y) :
    ∃ (xTilde : EuclideanSpace ℝ (Fin n)) (wHat lamHat : SplitSpace m n),
      Tendsto x atTop (𝓝 xTilde) ∧
      Tendsto w atTop (𝓝 wHat) ∧
      Tendsto lam atTop (𝓝 lamHat) ∧
      splitOp H xTilde + splitShift b = wHat ∧
      pnpPrimalZeroAt H b g γ A xTilde := by
  let wSh : ℕ → SplitSpace m n := fun k ↦ w k - splitShift b
  obtain ⟨xBar, hxBar⟩ := hsol
  obtain ⟨uBar, huBar, hadjBar⟩ :=
    (pnpPrimalZeroAt_iff_exists_adjoint_eq_zero hH hb hg γ A xBar).mp hxBar
  have hsteps := trajectory_step_eqs hg hγ hA hD htraj
  have huniq_sh : ∀ wShHat lamHat : SplitSpace m n,
      Tendsto wSh atTop (𝓝 wShHat) → Tendsto lam atTop (𝓝 lamHat) →
      ∃! y : EuclideanSpace ℝ (Fin n),
        IsMinOn (fun v ↦ ‖splitOp H v - (wShHat - lamHat)‖ ^ 2) univ y := by
    intro wShHat lamHat hwSh hlam
    have hw_orig : Tendsto w atTop (𝓝 (wShHat + splitShift b)) :=
      (hwSh.add (tendsto_const_nhds (x := splitShift b))).congr fun k ↦ sub_add_cancel _ _
    obtain ⟨y₀, hy₀, huniq⟩ := hmine (wShHat + splitShift b) lamHat hw_orig hlam
    have hshift_eq : (wShHat + splitShift b) - splitShift b = wShHat := by abel
    rw [hshift_eq] at hy₀ huniq
    have hc_pos : 0 < 1 / (2 * γ) := by positivity
    have hiff : ∀ y : EuclideanSpace ℝ (Fin n),
        IsMinOn (fun v ↦ (1 / (2 * γ)) * ‖splitOp H v - (wShHat - lamHat)‖ ^ 2) univ y ↔
          IsMinOn (fun v ↦ ‖splitOp H v - (wShHat - lamHat)‖ ^ 2) univ y := fun y ↦ by
      simp only [isMinOn_iff, mem_univ, forall_true_left]
      exact ⟨fun h v ↦ le_of_mul_le_mul_left (h v) hc_pos,
        fun h v ↦ mul_le_mul_of_nonneg_left (h v) hc_pos.le⟩
    exact ⟨y₀, (hiff y₀).mp hy₀, fun y hy ↦ huniq y ((hiff y).mpr hy)⟩
  obtain ⟨xTilde, wShHat, lamHat, hx_lim, hwSh_lim, hlam_lim, _, _, hMx, _, hu_mem, hadj_u⟩ :=
    PaperLib.MonotoneOperator.admm_subspace_primal_convergence_of_unique_isMinOn
      (isMaximalMonotone_pnpSplitOp b hg hγ hA) hγ ⟨xBar, uBar, huBar, hadjBar⟩
      (fun k ↦ (hsteps k).1) (fun k ↦ (hsteps k).2.1) (fun k ↦ (hsteps k).2.2) huniq_sh
  have hw_lim : Tendsto w atTop (𝓝 (wShHat + splitShift b)) :=
    (hwSh_lim.add (tendsto_const_nhds (x := splitShift b))).congr fun k ↦ sub_add_cancel _ _
  have hpnp_zero : pnpPrimalZeroAt H b g γ A xTilde :=
    (pnpPrimalZeroAt_iff_exists_adjoint_eq_zero hH hb hg γ A xTilde).mpr
      ⟨γ⁻¹ • lamHat, hu_mem, hadj_u⟩
  exact ⟨xTilde, wShHat + splitShift b, lamHat, hx_lim, hw_lim, hlam_lim, by rw [hMx], hpnp_zero⟩

/-- Unit-step (`γ = 1`) specialization of `pnpSplitPlus_convergence`, giving the unscaled inclusion
`0 ∈ Hᵀ ∇KL(H x̃ + b, g) + A(x̃) + N_{ℝ^n_+}(x̃)` (`L277`). -/
theorem pnpSplitPlus_convergence_unit_gamma {m n : ℕ} {H : Matrix (Fin m) (Fin n) ℝ}
    (hH : IsBlurMatrix H) {b : ℝ} (hb : 0 < b) {g : EuclideanSpace ℝ (Fin m)}
    (hg : g ∈ nonnegOrthant m)
    {D : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {A : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n))}
    (hA : MonotoneOperator.IsMaximalMonotone A)
    (hD : D = MonotoneOperator.resolvent A 1)
    (hsol : ∃ xBar ∈ nonnegOrthant n,
      ∃ uA ∈ A xBar, ∃ uN ∈ VariationalAnalysis.convexNormalCone (nonnegOrthant n) xBar,
        poissonDataGrad H b g xBar + uA + uN = 0)
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {w lam : ℕ → SplitSpace m n}
    (htraj : IsPnPSplitPlusTrajectory H b g 1 D x w lam) :
    ∃ (xTilde : EuclideanSpace ℝ (Fin n)) (wHat lamHat : SplitSpace m n),
      Tendsto x atTop (𝓝 xTilde) ∧
      Tendsto w atTop (𝓝 wHat) ∧
      Tendsto lam atTop (𝓝 lamHat) ∧
      xTilde ∈ nonnegOrthant n ∧
      ∃ uA ∈ A xTilde, ∃ uN ∈ VariationalAnalysis.convexNormalCone (nonnegOrthant n) xTilde,
        poissonDataGrad H b g xTilde + uA + uN = 0 := by
  have hsol1 : ∃ xBar, pnpPrimalZeroAt H b g 1 A xBar := by
    obtain ⟨xBar, hxBar, uA, huA, uN, huN, hsum⟩ := hsol
    exact ⟨xBar, (pnpPrimalZeroAt_one_iff H b g A xBar).mpr ⟨hxBar, uA, huA, uN, huN, hsum⟩⟩
  obtain ⟨xTilde, wHat, lamHat, hx_lim, hw_lim, hlam_lim, _, _, _, hpnp⟩ :=
    pnpSplitPlus_convergence hH hb hg zero_lt_one hA hD hsol1 htraj
  rw [pnpPrimalZeroAt_one_iff] at hpnp
  exact ⟨xTilde, wHat, lamHat, hx_lim, hw_lim, hlam_lim, hpnp.1, hpnp.2⟩

end PnPSplitConvergence

end Papers.arxiv_2607_26864
