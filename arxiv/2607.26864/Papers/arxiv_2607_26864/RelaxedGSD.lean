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

public import Papers.arxiv_2607_26864.PnPSplitting
public import Papers.arxiv_2607_26864.SmoothedICNN

/-!
# Relaxed Gradient Step Denoiser (`GSDSplit⁺`), Convergence, and Residual Diagnostics

Formalizes Sections 1, 2.2, and 4 (`\eqref{eq:GSD}`, `\eqref{eq:GSD2}`, `\eqref{eq:GSDrel}`, the
GSD Convergence Corollary, Remarks 1–2, primal and
dual residual convergence, sampled consecutive FNE margin `m_k(α)`, and the multi-dimensional
smooth-ICNN intended-domain inhabitation witness) of Alessandro Benfenati, *A Relaxed Gradient Step
Denoiser for Splitting Methods in Poisson Inverse Problems*, `arXiv:2607.26864v2`:

- **Gradient Step Denoisers (`\eqref{eq:GSD}`, `\eqref{eq:GSD2}`, `\eqref{eq:GSDrel}`, `L173–183`,
  `L292–307`)**:
  `Papers.arxiv_2607_26864.gsdOp` (`D_ϑ = Id - ∇ψ_ϑ`), `Papers.arxiv_2607_26864.relaxedGsdOp`
  (`D_{ϑ,α} = Id - α ∇ψ_ϑ`), convex-combination relaxation `D_{ϑ,α} = (1 - α) Id + α D_{ϑ,1}`,
  and denoising residual `x - D_{ϑ,α}(x) = α ∇ψ_ϑ(x)`.
- **Lemma 2.3 (`\label{lem:FNE}`, `L310–341`)**:
  when `ψ_ϑ : ℝ^n → ℝ` is globally convex and `L`-smooth (`TauCeti.HasLipschitzGrad L ψ_ϑ gradPsi`),
  `relaxedGsdOp α gradPsi` is firmly nonexpansive for every `α > 0` with `α * L ≤ 1` (equivalently
  `0 < α ≤ 1 / L` when `0 < L`), and is the unit-step resolvent of the canonically associated
  maximally monotone operator `Papers.arxiv_2607_26864.gsdMaximalOp α gradPsi`.
- **Algorithm 3 and Repaired GSD Convergence Corollary (`L343–372`)**:
  `Papers.arxiv_2607_26864.gsdSplitPlusStep`,
  `Papers.arxiv_2607_26864.IsGSDSplitPlusTrajectory`, and full strong
  primal/auxiliary/dual convergence `Papers.arxiv_2607_26864.gsdSplitPlus_convergence`
  (together with vanishing primal and dual residuals `Papers.arxiv_2607_26864.primalResidual`,
  `Papers.arxiv_2607_26864.dualResidual` from `L530–532`), plus a concrete non-degenerate `n = 2`
  intended-domain witness `Papers.arxiv_2607_26864.exists_gsdSplitPlus_smoothICNN_witness_fin2`
  built from the paper's smooth ICNN (`a = 1 / 10`, `c = 5`) and a genuine `2 × 2` blur matrix
  satisfying `IsBlurMatrix H`.
- **Remarks 1 & 2 (`L374–400`) and Sampled FNE Margin (`L583–602`)**:
  fixed-point / critical-point / global-minimizer identities
  `Fix(D_{ϑ,α}) = zer(∇ψ_ϑ) = argmin ψ_ϑ` (`L374–386`), absorption of the regularization weight
  `β > 0` into `ψ_{β,ϑ} = β ψ_ϑ` (`L398–400`), and equivalence `0 ≤ m_k(α) ↔` pairwise FNE on
  `(z^k, z^{k-1})` for `α > 0` (`Papers.arxiv_2607_26864.sampledFneMargin_nonneg_iff`).

## Main declarations

- `Papers.arxiv_2607_26864.gsdOp`, `Papers.arxiv_2607_26864.relaxedGsdOp`,
  `Papers.arxiv_2607_26864.relaxedGsdOp_eq_convexComb`,
  `Papers.arxiv_2607_26864.sub_relaxedGsdOp`
- `Papers.arxiv_2607_26864.isFirmlyNonexpansive_relaxedGsdOp`,
  `Papers.arxiv_2607_26864.isFirmlyNonexpansive_relaxedGsdOp_of_le_one_div`,
  `Papers.arxiv_2607_26864.gsdMaximalOp`,
  `Papers.arxiv_2607_26864.isMaximalMonotone_gsdMaximalOp`,
  `Papers.arxiv_2607_26864.resolvent_gsdMaximalOp_one`
- `Papers.arxiv_2607_26864.gsdSplitPlusStep`, `Papers.arxiv_2607_26864.gsdSplitPlusPrintedStep`,
  `Papers.arxiv_2607_26864.IsGSDSplitPlusTrajectory`, `Papers.arxiv_2607_26864.primalResidual`,
  `Papers.arxiv_2607_26864.dualResidual`, `Papers.arxiv_2607_26864.gsdSplitPlus_convergence`,
  `Papers.arxiv_2607_26864.gsdSplitPlus_convergence_unit_gamma`,
  `Papers.arxiv_2607_26864.exists_gsdSplitPlus_smoothICNN_witness_fin2`
- `Papers.arxiv_2607_26864.fixedPoints_relaxedGsdOp_eq_zeroSet`,
  `Papers.arxiv_2607_26864.zeroSet_grad_eq_setOf_isMinOn`,
  `Papers.arxiv_2607_26864.fixedPoints_relaxedGsdOp_eq_setOf_isMinOn`,
  `Papers.arxiv_2607_26864.relaxedGsdOp_absorb_beta`,
  `Papers.arxiv_2607_26864.sampledFneMargin`,
  `Papers.arxiv_2607_26864.sampledFneMargin_nonneg_iff`

## Source correspondence

Read against `ARXIV.tex` (`arXiv:2607.26864v2`):
- `\label{eq:GSD}` (`L173–176`), `\label{eq:GSD2}` (`L179–183`), `\label{eq:GSDrel}` (`L293–307`):
  `gsdOp`, `relaxedGsdOp`, `relaxedGsdOp_eq_convexComb`, `sub_relaxedGsdOp`.
- `\label{lem:FNE}` (`L310–341`): `isFirmlyNonexpansive_relaxedGsdOp`,
  `isFirmlyNonexpansive_relaxedGsdOp_of_le_one_div`.
- `\label{al:gsdsplit+}` and Corollary (`L343–372`): `gsdMaximalOp`,
  `isMaximalMonotone_gsdMaximalOp`, `resolvent_gsdMaximalOp_one`, `gsdSplitPlusStep`,
  `gsdSplitPlusPrintedStep`, `IsGSDSplitPlusTrajectory`, `gsdSplitPlus_convergence`,
  `gsdSplitPlus_convergence_unit_gamma`, `exists_gsdSplitPlus_smoothICNN_witness_fin2`.
- Remark 1 (`L374–386`): `fixedPoints_relaxedGsdOp_eq_zeroSet`, `zeroSet_grad_eq_setOf_isMinOn`,
  `fixedPoints_relaxedGsdOp_eq_setOf_isMinOn`.
- Remark 2 (`L398–400`): `relaxedGsdOp_absorb_beta`.
- Residual norms (`L530–532`) and sampled FNE margin (`L583–602`): `primalResidual`,
  `dualResidual`, `sampledFneMargin`, `sampledFneMargin_nonneg_iff`.

## Formalization Notes

Because the GSD Convergence Corollary (`L362–372`) instantiates Proposition 2.2 directly with
`D_{ϑ,α} = Id - α ∇ψ_ϑ`, it inherits the same three statement
discrepancies: (1) `+ b` in `w₁^{k+1}` (`L351`), (2) `γ⁻¹ • G_{ϑ,α}(x̃)` scaling when `γ ≠ 1`
(`L365`), and (3) nonemptiness of the zero set of the monotone inclusion (for instance, the convex
`1`-smooth potential `ψ(x) = -2 x` gives `D_{ϑ,1}(x) = x + 2` and `G_{ϑ,1}(x) = {-2}`, for which
`GSDSplit⁺` diverges on `[0, ∞)` when `g = 0`). Counterexamples on genuine Euclidean carriers
satisfying all standing assumptions are proved in `Papers.arxiv_2607_26864.Errata` and documented
in `README.md#formalization-notes`.
-/

@[expose] public section

open Filter Matrix Set Topology
open scoped NNReal RealInnerProductSpace

namespace Papers.arxiv_2607_26864

/-! ### 1. Gradient Step Denoisers (`\eqref{eq:GSD}`, `\eqref{eq:GSD2}`, `\eqref{eq:GSDrel}`) -/

section GSDOperators

/-- Unit-step Gradient Step Denoiser `D_ϑ(x) = x - ∇ψ_ϑ(x)` (`\eqref{eq:GSD}`, `L175`). -/
def gsdOp {E : Type*} [AddCommGroup E] (gradPsi : E → E) (x : E) : E :=
  x - gradPsi x

/-- Definitional unfolding of `Papers.arxiv_2607_26864.gsdOp`. -/
theorem gsdOp_def {E : Type*} [AddCommGroup E] (gradPsi : E → E) (x : E) :
    gsdOp gradPsi x = x - gradPsi x :=
  rfl

/-- Relaxed Gradient Step Denoiser `D_{ϑ,α}(x) = x - α ∇ψ_ϑ(x)`
(`\eqref{eq:GSD2}`, `\eqref{eq:GSDrel}`, `L181`, `L295`). -/
def relaxedGsdOp {E : Type*} [AddCommGroup E] [Module ℝ E]
    (α : ℝ) (gradPsi : E → E) (x : E) : E :=
  x - α • gradPsi x

/-- Definitional unfolding of `Papers.arxiv_2607_26864.relaxedGsdOp`. -/
theorem relaxedGsdOp_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (α : ℝ) (gradPsi : E → E) (x : E) :
    relaxedGsdOp α gradPsi x = x - α • gradPsi x :=
  rfl

@[simp, grind =]
theorem relaxedGsdOp_one {E : Type*} [AddCommGroup E] [Module ℝ E]
    (gradPsi : E → E) (x : E) :
    relaxedGsdOp 1 gradPsi x = gsdOp gradPsi x := by
  rw [relaxedGsdOp_def, one_smul, gsdOp_def]

/-- Convex-combination relaxation identity `D_{ϑ,α} = (1 - α) Id + α D_{ϑ,1}` (`L298–302`). -/
theorem relaxedGsdOp_eq_convexComb {E : Type*} [AddCommGroup E] [Module ℝ E]
    (α : ℝ) (gradPsi : E → E) (x : E) :
    relaxedGsdOp α gradPsi x = (1 - α) • x + α • relaxedGsdOp 1 gradPsi x := by
  rw [relaxedGsdOp_def, relaxedGsdOp_def]
  module

/-- Denoising residual identity `x - D_{ϑ,α}(x) = α ∇ψ_ϑ(x)` (`L305`). -/
@[simp, grind =]
theorem sub_relaxedGsdOp {E : Type*} [AddCommGroup E] [Module ℝ E]
    (α : ℝ) (gradPsi : E → E) (x : E) :
    x - relaxedGsdOp α gradPsi x = α • gradPsi x := by
  rw [relaxedGsdOp_def]
  abel

end GSDOperators

/-! ### 2. Lemma 2.3: Baillon–Haddad Firm Nonexpansiveness of `D_{ϑ,α}` -/

section LemmaFNE

/-- **Lemma 2.3 (`\label{lem:FNE}`, `L310–341`, general `α * L ≤ 1` form including `L = 0`)**:
if `ψ : E → ℝ` on a real Hilbert space is globally convex and `L`-smooth with gradient `gradPsi`
(`TauCeti.HasLipschitzGrad L ψ gradPsi`), then `D_{ϑ,α}(x) = x - α • gradPsi x` is firmly
nonexpansive whenever `0 ≤ α` and `α * L ≤ 1`. -/
theorem isFirmlyNonexpansive_relaxedGsdOp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {ψ : E → ℝ} {gradPsi : E → E} {L α : ℝ}
    (hconv : ConvexOn ℝ univ ψ) (hsmooth : TauCeti.HasLipschitzGrad L ψ gradPsi)
    (hα_nn : 0 ≤ α) (hαL : α * L ≤ 1) :
    IsFirmlyNonexpansive (relaxedGsdOp α gradPsi) := by
  rw [isFirmlyNonexpansive_iff_norm_sq_le_inner]
  intro x y
  have hgrad : ∀ z : E, HasGradientAt ψ (gradPsi z) z := fun z ↦
    PaperLib.Optimization.FirstOrder.hasGradientAt_iff_hasFDerivAt_innerSL.mpr
      (hsmooth.hasFDerivAt z)
  have hLip : LipschitzWith (Real.toNNReal L) gradPsi :=
    LipschitzWith.of_dist_le_mul fun u v ↦ by
      simpa [dist_eq_norm, Real.coe_toNNReal L hsmooth.nonneg] using hsmooth.lipschitz u v
  have hbh := PaperLib.Optimization.FirstOrder.baillon_haddad_of_hasGradientAt hconv hgrad hLip y x
  rw [Real.coe_toNNReal L hsmooth.nonneg] at hbh
  have hα_bh : α ^ 2 * ‖gradPsi x - gradPsi y‖ ^ 2 ≤ α * ⟪gradPsi x - gradPsi y, x - y⟫ := by
    have hinner_nn : 0 ≤ ⟪gradPsi x - gradPsi y, x - y⟫ :=
      (PaperLib.Optimization.FirstOrder.convexOn_iff_inner_sub_nonneg_of_hasGradientAt
        convex_univ (fun z _ ↦ hgrad z)).mp hconv y trivial x trivial
    calc α ^ 2 * ‖gradPsi x - gradPsi y‖ ^ 2
        ≤ α ^ 2 * (L * ⟪gradPsi x - gradPsi y, x - y⟫) :=
          mul_le_mul_of_nonneg_left hbh (sq_nonneg α)
      _ = α * (α * L) * ⟪gradPsi x - gradPsi y, x - y⟫ := by ring
      _ ≤ α * 1 * ⟪gradPsi x - gradPsi y, x - y⟫ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hαL hα_nn) hinner_nn
      _ = α * ⟪gradPsi x - gradPsi y, x - y⟫ := by ring
  have hexp : ‖relaxedGsdOp α gradPsi x - relaxedGsdOp α gradPsi y‖ ^ 2 =
      ‖x - y‖ ^ 2 + α ^ 2 * ‖gradPsi x - gradPsi y‖ ^ 2 -
        2 * (α * ⟪gradPsi x - gradPsi y, x - y⟫) := by
    have hdiff : relaxedGsdOp α gradPsi x - relaxedGsdOp α gradPsi y =
        (x - y) - α • (gradPsi x - gradPsi y) := by
      rw [relaxedGsdOp_def, relaxedGsdOp_def]; module
    rw [hdiff, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hα_nn, mul_pow,
      real_inner_smul_right, real_inner_comm (x - y)]
    ring
  have hrhs : ⟪x - y, relaxedGsdOp α gradPsi x - relaxedGsdOp α gradPsi y⟫ =
      ‖x - y‖ ^ 2 - α * ⟪gradPsi x - gradPsi y, x - y⟫ := by
    have hdiff : relaxedGsdOp α gradPsi x - relaxedGsdOp α gradPsi y =
        (x - y) - α • (gradPsi x - gradPsi y) := by
      rw [relaxedGsdOp_def, relaxedGsdOp_def]; module
    rw [hdiff, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_smul_right,
      real_inner_comm (x - y)]
  linarith

/-- **Lemma 2.3 (`\label{lem:FNE}`, `L310–317`, exact `0 < α ≤ 1 / L` form for `L > 0`)**:
on `EuclideanSpace ℝ (Fin n)`, if `ψ_ϑ` is convex and `L`-smooth with `L > 0`, then
`D_{ϑ,α}(x) = x - α ∇ψ_ϑ(x)` is firmly nonexpansive for every `0 < α` with `α ≤ 1 / L`. -/
theorem isFirmlyNonexpansive_relaxedGsdOp_of_le_one_div {n : ℕ}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    {gradPsi : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {L α : ℝ}
    (hL : 0 < L) (hconv : ConvexOn ℝ univ ψ) (hsmooth : TauCeti.HasLipschitzGrad L ψ gradPsi)
    (hα_pos : 0 < α) (hα_le : α ≤ 1 / L) :
    IsFirmlyNonexpansive (relaxedGsdOp α gradPsi) :=
  isFirmlyNonexpansive_relaxedGsdOp hconv hsmooth hα_pos.le
    ((le_div_iff₀ hL).mp hα_le)

/-- Canonical maximally monotone operator `G_{ϑ,α} = D_{ϑ,α}⁻¹ - Id` (`L367`) whose unit-step
resolvent equals `relaxedGsdOp α gradPsi`. -/
def gsdMaximalOp {E : Type*} [AddCommGroup E] [Module ℝ E]
    (α : ℝ) (gradPsi : E → E) : E → Set E :=
  MonotoneOperator.opAdd (MonotoneOperator.opInv (MonotoneOperator.ofFun (relaxedGsdOp α gradPsi)))
    (MonotoneOperator.ofFun (-id))

/-- Definitional unfolding of `Papers.arxiv_2607_26864.gsdMaximalOp`. -/
theorem gsdMaximalOp_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (α : ℝ) (gradPsi : E → E) :
    gsdMaximalOp α gradPsi =
      MonotoneOperator.opAdd
        (MonotoneOperator.opInv (MonotoneOperator.ofFun (relaxedGsdOp α gradPsi)))
        (MonotoneOperator.ofFun (-id)) :=
  rfl

/-- Under the hypotheses of Lemma 2.3, `gsdMaximalOp α gradPsi` is maximally
monotone (`L367`). -/
theorem isMaximalMonotone_gsdMaximalOp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {ψ : E → ℝ} {gradPsi : E → E} {L α : ℝ}
    (hconv : ConvexOn ℝ univ ψ) (hsmooth : TauCeti.HasLipschitzGrad L ψ gradPsi)
    (hα_nn : 0 ≤ α) (hαL : α * L ≤ 1) :
    MonotoneOperator.IsMaximalMonotone (gsdMaximalOp α gradPsi) :=
  MonotoneOperator.isMaximalMonotone_opInv_ofFun_sub_id
    (isFirmlyNonexpansive_relaxedGsdOp hconv hsmooth hα_nn hαL)

/-- For every `α` and `gradPsi`, `resolvent (gsdMaximalOp α gradPsi) 1 = relaxedGsdOp α gradPsi`. -/
@[simp]
theorem resolvent_gsdMaximalOp_one {E : Type*} [AddCommGroup E] [Module ℝ E]
    (α : ℝ) (gradPsi : E → E) :
    MonotoneOperator.resolvent (gsdMaximalOp α gradPsi) 1 = relaxedGsdOp α gradPsi :=
  MonotoneOperator.resolvent_opInv_ofFun_sub_id_one (relaxedGsdOp α gradPsi)

/-- Zero-set equivalence for `gsdMaximalOp`: for `α ≠ 0`, `0 ∈ gsdMaximalOp α gradPsi x` if and
only if `gradPsi x = 0`. -/
@[simp, grind =]
theorem zero_mem_gsdMaximalOp_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    {α : ℝ} (hα : α ≠ 0) {gradPsi : E → E} {x : E} :
    (0 : E) ∈ gsdMaximalOp α gradPsi x ↔ gradPsi x = 0 := by
  rw [gsdMaximalOp, MonotoneOperator.mem_opInv_ofFun_sub_id_iff, add_zero, relaxedGsdOp_def,
    sub_eq_self, smul_eq_zero, or_iff_right hα]

end LemmaFNE

/-! ### 3. `GSDSplit⁺`, Convergence Corollary, and Smooth-ICNN Witness -/

section GSDSplitPlus

/-- One step `(w^k, λ^k) ↦ (x^{k+1}, w^{k+1}, λ^{k+1})` of **`GSDSplit⁺`**
(`\label{al:gsdsplit+}`, `L344–360`) with consistent `+ b` shift. -/
noncomputable def gsdSplitPlusStep {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) (b : ℝ)
    (g : EuclideanSpace ℝ (Fin m)) (γ α : ℝ)
    (gradPsi : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (w lam : SplitSpace m n) :
    EuclideanSpace ℝ (Fin n) × SplitSpace m n × SplitSpace m n :=
  pnpSplitPlusStep H b g γ (relaxedGsdOp α gradPsi) w lam

/-- Definitional unfolding of `Papers.arxiv_2607_26864.gsdSplitPlusStep`. -/
theorem gsdSplitPlusStep_def {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) (b : ℝ)
    (g : EuclideanSpace ℝ (Fin m)) (γ α : ℝ)
    (gradPsi : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (w lam : SplitSpace m n) :
    gsdSplitPlusStep H b g γ α gradPsi w lam =
      pnpSplitPlusStep H b g γ (relaxedGsdOp α gradPsi) w lam :=
  rfl

/-- Literally printed one-step formula of `\label{al:gsdsplit+}` (`L349–357`, omitting `+ b` in
`w₁^{k+1}` and `λ^{k+1}`). -/
noncomputable def gsdSplitPlusPrintedStep {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) (b : ℝ)
    (g : EuclideanSpace ℝ (Fin m)) (γ α : ℝ)
    (gradPsi : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (w lam : SplitSpace m n) :
    EuclideanSpace ℝ (Fin n) × SplitSpace m n × SplitSpace m n :=
  pnpSplitPlusPrintedStep H b g γ (relaxedGsdOp α gradPsi) w lam

/-- Definitional unfolding of `Papers.arxiv_2607_26864.gsdSplitPlusPrintedStep`. -/
theorem gsdSplitPlusPrintedStep_def {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) (b : ℝ)
    (g : EuclideanSpace ℝ (Fin m)) (γ α : ℝ)
    (gradPsi : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (w lam : SplitSpace m n) :
    gsdSplitPlusPrintedStep H b g γ α gradPsi w lam =
      pnpSplitPlusPrintedStep H b g γ (relaxedGsdOp α gradPsi) w lam :=
  rfl

/-- Predicate stating that `(x, w, lam)` is a sequence generated by `GSDSplit⁺`. -/
def IsGSDSplitPlusTrajectory {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) (b : ℝ)
    (g : EuclideanSpace ℝ (Fin m)) (γ α : ℝ)
    (gradPsi : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (w lam : ℕ → SplitSpace m n) : Prop :=
  IsPnPSplitPlusTrajectory H b g γ (relaxedGsdOp α gradPsi) x w lam

/-- From any initial `(x₀, w₀, lam₀)`, the recursive `GSDSplit⁺` iteration generates a valid
`IsGSDSplitPlusTrajectory`. -/
theorem gsdSplitPlusTrajectory_exists {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) (b : ℝ)
    (g : EuclideanSpace ℝ (Fin m)) (γ α : ℝ)
    (gradPsi : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (w₀ lam₀ : SplitSpace m n) :
    ∃ (x : ℕ → EuclideanSpace ℝ (Fin n)) (w lam : ℕ → SplitSpace m n),
      x 0 = x₀ ∧ w 0 = w₀ ∧ lam 0 = lam₀ ∧
      IsGSDSplitPlusTrajectory H b g γ α gradPsi x w lam :=
  pnpSplitPlusTrajectory_exists H b g γ (relaxedGsdOp α gradPsi) x₀ w₀ lam₀

/-- Primal residual norm `r^k = ‖(M x^k + splitShift b) - w^k‖₂` (`L531`). -/
noncomputable def primalResidual {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (w : SplitSpace m n) : ℝ :=
  ‖(splitOp H x + splitShift b) - w‖

/-- Dual residual norm `s^k = ‖(1 / γ) Mᵀ (w^{k+1} - w^k)‖₂` (`L531`). -/
noncomputable def dualResidual {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) (γ : ℝ)
    (wNext wCurr : SplitSpace m n) : ℝ :=
  ‖(1 / γ) • ContinuousLinearMap.adjoint (splitOp H) (wNext - wCurr)‖

/-- **Repaired GSD Convergence Corollary (`L362–372`) + Residual Convergence (`L530–532`)**:
let `ψ : ℝ^n → ℝ` be globally convex and `L`-smooth with gradient `gradPsi`, `0 < α` with
`α * L ≤ 1`, `IsBlurMatrix H`, `b > 0`, `g ∈ nonnegOrthant m`, `γ > 0`, and assume the primal
inclusion admits at least one zero
(`∃ xBar, pnpPrimalZeroAt H b g γ (gsdMaximalOp α gradPsi) xBar`).
Then every `GSDSplit⁺` trajectory `(x^k, w^k, λ^k)` converges strongly to `(x̃, ŵ, λ̂)` with
vanishing primal and dual residuals `r^k → 0`, `s^k → 0`, and `x̃ ∈ nonnegOrthant n` satisfies
`0 ∈ Hᵀ ∇KL(H x̃ + b, g) + γ⁻¹ • G_{ϑ,α}(x̃) + N_{ℝ^n_+}(x̃)` where
`G_{ϑ,α} = gsdMaximalOp α gradPsi` is maximally monotone with unit-step resolvent
`D_{ϑ,α} = Id - α ∇ψ_ϑ`. -/
theorem gsdSplitPlus_convergence {m n : ℕ} {H : Matrix (Fin m) (Fin n) ℝ}
    (hH : IsBlurMatrix H) {b : ℝ} (hb : 0 < b) {g : EuclideanSpace ℝ (Fin m)}
    (hg : g ∈ nonnegOrthant m) {γ α L : ℝ} (hγ : 0 < γ)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    {gradPsi : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hconv : ConvexOn ℝ univ ψ) (hsmooth : TauCeti.HasLipschitzGrad L ψ gradPsi)
    (hα_pos : 0 < α) (hαL : α * L ≤ 1)
    (hsol : ∃ xBar, pnpPrimalZeroAt H b g γ (gsdMaximalOp α gradPsi) xBar)
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {w lam : ℕ → SplitSpace m n}
    (htraj : IsGSDSplitPlusTrajectory H b g γ α gradPsi x w lam) :
    MonotoneOperator.IsMaximalMonotone (gsdMaximalOp α gradPsi) ∧
    MonotoneOperator.resolvent (gsdMaximalOp α gradPsi) 1 = relaxedGsdOp α gradPsi ∧
    ∃ (xTilde : EuclideanSpace ℝ (Fin n)) (wHat lamHat : SplitSpace m n),
      Tendsto x atTop (𝓝 xTilde) ∧
      Tendsto w atTop (𝓝 wHat) ∧
      Tendsto lam atTop (𝓝 lamHat) ∧
      Tendsto (fun k ↦ primalResidual H b (x k) (w k)) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ dualResidual H γ (w (k + 1)) (w k)) atTop (𝓝 0) ∧
      splitOp H xTilde + splitShift b = wHat ∧
      pnpPrimalZeroAt H b g γ (gsdMaximalOp α gradPsi) xTilde := by
  have hmax := isMaximalMonotone_gsdMaximalOp hconv hsmooth hα_pos.le hαL
  have hres := resolvent_gsdMaximalOp_one α gradPsi
  exact ⟨hmax, hres, pnpSplitPlus_convergence hH hb hg hγ hmax hres.symm hsol htraj⟩

/-- Unit-step (`γ = 1`) specialization of `gsdSplitPlus_convergence` matching the unscaled display
`0 ∈ Hᵀ ∇KL(H x̃ + b, g) + G_{ϑ,α}(x̃) + N_{ℝ^n_+}(x̃)` (`L365`). -/
theorem gsdSplitPlus_convergence_unit_gamma {m n : ℕ} {H : Matrix (Fin m) (Fin n) ℝ}
    (hH : IsBlurMatrix H) {b : ℝ} (hb : 0 < b) {g : EuclideanSpace ℝ (Fin m)}
    (hg : g ∈ nonnegOrthant m) {α L : ℝ}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    {gradPsi : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hconv : ConvexOn ℝ univ ψ) (hsmooth : TauCeti.HasLipschitzGrad L ψ gradPsi)
    (hα_pos : 0 < α) (hαL : α * L ≤ 1)
    (hsol : ∃ xBar ∈ nonnegOrthant n,
      ∃ uG ∈ gsdMaximalOp α gradPsi xBar,
      ∃ uN ∈ VariationalAnalysis.convexNormalCone (nonnegOrthant n) xBar,
        poissonDataGrad H b g xBar + uG + uN = 0)
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {w lam : ℕ → SplitSpace m n}
    (htraj : IsGSDSplitPlusTrajectory H b g 1 α gradPsi x w lam) :
    ∃ (xTilde : EuclideanSpace ℝ (Fin n)) (wHat lamHat : SplitSpace m n),
      Tendsto x atTop (𝓝 xTilde) ∧
      Tendsto w atTop (𝓝 wHat) ∧
      Tendsto lam atTop (𝓝 lamHat) ∧
      xTilde ∈ nonnegOrthant n ∧
      ∃ uG ∈ gsdMaximalOp α gradPsi xTilde,
      ∃ uN ∈ VariationalAnalysis.convexNormalCone (nonnegOrthant n) xTilde,
        poissonDataGrad H b g xTilde + uG + uN = 0 := by
  have hmax := isMaximalMonotone_gsdMaximalOp hconv hsmooth hα_pos.le hαL
  have hres := resolvent_gsdMaximalOp_one α gradPsi
  exact pnpSplitPlus_convergence_unit_gamma hH hb hg hmax hres.symm hsol htraj

/-- **Intended-domain joint non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`**:
constructs a genuine non-identity `2 × 2` doubly-stochastic blur matrix `H` (`IsBlurMatrix H`),
positive background `b = 1 / 10`, positive Poisson data `g ∈ nonnegOrthant 2`, ADMM parameter
`γ = 3 / 100` (`0.03` from `L539`, `L616`), a two-hidden-layer skip-free nonnegative-weight
`Optimization.Ficnn` potential `ψ_ϑ = icnnPotential net (1 / 10) 5` at the paper's activation
parameters `a = 1 / 10`, `c = 5` (`L423`) with non-constant gradient, and a relaxation parameter
`α > 0` with `α * L ≤ 1` such that **all** hypotheses of `gsdSplitPlus_convergence` hold
simultaneously and every `GSDSplit⁺` trajectory converges strongly to a primal zero `x̃`. -/
theorem exists_gsdSplitPlus_smoothICNN_witness_fin2 :
    ∃ (H : Matrix (Fin 2) (Fin 2) ℝ) (b γ α L : ℝ) (g : EuclideanSpace ℝ (Fin 2))
      (net : Optimization.Ficnn (k := 1) 2 1 (fun _ ↦ 2))
      (gradPsi : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (x : ℕ → EuclideanSpace ℝ (Fin 2)) (w lam : ℕ → SplitSpace 2 2)
      (xTilde : EuclideanSpace ℝ (Fin 2)),
      IsBlurMatrix H ∧
      H ≠ 1 ∧
      0 < b ∧
      0 < γ ∧
      0 < α ∧
      0 < L ∧
      α * L ≤ 1 ∧
      (∀ i, 0 < g i) ∧
      net.IsNonnegWeights ∧
      net.IsSkipFree ∧
      ConvexOn ℝ univ (icnnPotential net (1 / 10) 5) ∧
      TauCeti.HasLipschitzGrad L (icnnPotential net (1 / 10) 5) gradPsi ∧
      gradPsi 0 ≠ gradPsi (WithLp.toLp 2 (fun _ ↦ (1 : ℝ))) ∧
      IsGSDSplitPlusTrajectory H b g γ α gradPsi x w lam ∧
      Tendsto x atTop (𝓝 xTilde) ∧
      pnpPrimalZeroAt H b g γ (gsdMaximalOp α gradPsi) xTilde := by
  let H : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = j then (3 / 4 : ℝ) else (1 / 4 : ℝ)
  have hH : IsBlurMatrix H := by
    refine ⟨fun i j ↦ ?_, ?_⟩
    · simp only [H, Matrix.of_apply]; split_ifs <;> norm_num
    · ext j
      fin_cases j <;> simp [H, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hH_ne : H ≠ 1 := by
    intro heq
    have h00 : H 0 0 = (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 := congrFun (congrFun heq 0) 0
    norm_num [H] at h00
  obtain ⟨net, L, gradPsi, hW, hsf, hL_pos, hconv, hLip, hne_grad⟩ :=
    exists_smooth_icnnPotential_paper_params_fin2
  let b : ℝ := 1 / 10
  let γ : ℝ := 3 / 100
  let z₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let α : ℝ := min (1 / (L + 1)) (γ / (4 * (‖gradPsi z₀‖ + 1)))
  have hb : 0 < b := by norm_num
  have hγ : 0 < γ := by norm_num
  have hα_pos : 0 < α := lt_min (by positivity) (by positivity)
  have hαL : α * L ≤ 1 := by
    have hle1 : α ≤ 1 / (L + 1) := min_le_left _ _
    calc α * L ≤ (1 / (L + 1)) * L := mul_le_mul_of_nonneg_right hle1 hL_pos.le
      _ ≤ 1 := by
        rw [one_div_mul_eq_div, div_le_one (by linarith)]
        linarith
  let uG : EuclideanSpace ℝ (Fin 2) := α • gradPsi z₀
  let xBar : EuclideanSpace ℝ (Fin 2) := z₀ - uG
  have huG_norm : ‖uG‖ ≤ γ / 4 := by
    have hle2 : α ≤ γ / (4 * (‖gradPsi z₀‖ + 1)) := min_le_right _ _
    have h1 : ‖uG‖ = α * ‖gradPsi z₀‖ := by
      rw [norm_smul, Real.norm_of_nonneg hα_pos.le]
    rw [h1]
    calc α * ‖gradPsi z₀‖
        ≤ (γ / (4 * (‖gradPsi z₀‖ + 1))) * ‖gradPsi z₀‖ :=
          mul_le_mul_of_nonneg_right hle2 (norm_nonneg _)
      _ = (γ / 4) * (‖gradPsi z₀‖ / (‖gradPsi z₀‖ + 1)) := by
          have hden : ‖gradPsi z₀‖ + 1 ≠ 0 := by linarith [norm_nonneg (gradPsi z₀)]
          field_simp [hden]
      _ ≤ (γ / 4) * 1 :=
          mul_le_mul_of_nonneg_left
            ((div_le_one (by linarith [norm_nonneg (gradPsi z₀)])).mpr (by linarith))
            (by positivity)
      _ = γ / 4 := mul_one _
  have huG_coord : ∀ j : Fin 2, |uG j| ≤ γ / 4 := fun j ↦
    (Real.norm_eq_abs (uG j) ▸ PiLp.norm_apply_le uG j).trans huG_norm
  have hxBar_mem : xBar ∈ nonnegOrthant 2 := fun j ↦ by
    have habs := huG_coord j
    have hlo : -(γ / 4) ≤ uG j := (abs_le.mp habs).1
    have hhi : uG j ≤ γ / 4 := (abs_le.mp habs).2
    change 0 ≤ z₀ j - uG j
    have hz : z₀ j = 1 := rfl
    linarith
  have huG_mem : uG ∈ gsdMaximalOp α gradPsi xBar := by
    rw [gsdMaximalOp, MonotoneOperator.mem_opInv_ofFun_sub_id_iff]
    have hadd : xBar + uG = z₀ := sub_add_cancel z₀ uG
    rw [hadd]
    rfl
  let Hinv : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = j then (3 / 2 : ℝ) else (-1 / 2 : ℝ)
  let v : Fin 2 → ℝ := Hinv *ᵥ (γ⁻¹ • uG).ofLp
  have hv_bound : ∀ i : Fin 2, |v i| ≤ 1 / 2 := fun i ↦ by
    have h0 : |uG 0| ≤ γ / 4 := huG_coord 0
    have h1 : |uG 1| ≤ γ / 4 := huG_coord 1
    fin_cases i
    · simp only [v, Hinv, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Fin.zero_eta, ↓reduceIte, zero_ne_one, PiLp.smul_apply, smul_eq_mul]
      have htri : |(3 / 2 : ℝ) * (γ⁻¹ * uG 0) + (-1 / 2 : ℝ) * (γ⁻¹ * uG 1)| ≤
          |(3 / 2 : ℝ) * (γ⁻¹ * uG 0)| + |(-1 / 2 : ℝ) * (γ⁻¹ * uG 1)| := abs_add_le _ _
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2),
        abs_of_neg (by norm_num : (-1 / 2 : ℝ) < 0), abs_of_pos (inv_pos.mpr hγ)] at htri
      have hmul0 : γ⁻¹ * |uG 0| ≤ 1 / 4 := by
        calc γ⁻¹ * |uG 0| ≤ γ⁻¹ * (γ / 4) := mul_le_mul_of_nonneg_left h0 (inv_nonneg.mpr hγ.le)
          _ = 1 / 4 := by field_simp [hγ.ne']
      have hmul1 : γ⁻¹ * |uG 1| ≤ 1 / 4 := by
        calc γ⁻¹ * |uG 1| ≤ γ⁻¹ * (γ / 4) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hγ.le)
          _ = 1 / 4 := by field_simp [hγ.ne']
      linarith
    · simp only [v, Hinv, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Fin.mk_one, ↓reduceIte, one_ne_zero, PiLp.smul_apply, smul_eq_mul]
      have htri : |(-1 / 2 : ℝ) * (γ⁻¹ * uG 0) + (3 / 2 : ℝ) * (γ⁻¹ * uG 1)| ≤
          |(-1 / 2 : ℝ) * (γ⁻¹ * uG 0)| + |(3 / 2 : ℝ) * (γ⁻¹ * uG 1)| := abs_add_le _ _
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_neg (by norm_num : (-1 / 2 : ℝ) < 0),
        abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2), abs_of_pos (inv_pos.mpr hγ)] at htri
      have hmul0 : γ⁻¹ * |uG 0| ≤ 1 / 4 := by
        calc γ⁻¹ * |uG 0| ≤ γ⁻¹ * (γ / 4) := mul_le_mul_of_nonneg_left h0 (inv_nonneg.mpr hγ.le)
          _ = 1 / 4 := by field_simp [hγ.ne']
      have hmul1 : γ⁻¹ * |uG 1| ≤ 1 / 4 := by
        calc γ⁻¹ * |uG 1| ≤ γ⁻¹ * (γ / 4) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hγ.le)
          _ = 1 / 4 := by field_simp [hγ.ne']
      linarith
  let g : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 (fun i : Fin 2 ↦ ((H *ᵥ xBar.ofLp) i + b) * (1 + v i))
  have hg_pos : ∀ i : Fin 2, 0 < g i := fun i ↦ by
    have hfwd : 0 < (H *ᵥ xBar.ofLp) i + b :=
      add_pos_of_nonneg_of_pos (mulVec_nonneg_of_isBlurMatrix hH hxBar_mem i) hb
    have h1v : 0 < 1 + v i := by linarith [(abs_le.mp (hv_bound i)).1]
    exact mul_pos hfwd h1v
  have hg_mem : g ∈ nonnegOrthant 2 := fun i ↦ (hg_pos i).le
  have hgrad_eq : poissonDataGrad H b g xBar = -(γ⁻¹ • uG) := by
    ext j
    have hfwd_ne : ∀ i : Fin 2, (H *ᵥ xBar.ofLp) i + b ≠ 0 := fun i ↦
      (add_pos_of_nonneg_of_pos (mulVec_nonneg_of_isBlurMatrix hH hxBar_mem i) hb).ne'
    have hratio : (fun i : Fin 2 ↦ 1 - g i / ((H *ᵥ xBar.ofLp) i + b)) = fun i ↦ -v i := by
      funext i
      change 1 - (((H *ᵥ xBar.ofLp) i + b) * (1 + v i)) / ((H *ᵥ xBar.ofLp) i + b) = -v i
      field_simp [hfwd_ne i]
      ring
    simp only [poissonDataGrad_def, hratio, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
    fin_cases j <;>
      simp [H, Hinv, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
      ring
  have hsol : ∃ x₀, pnpPrimalZeroAt H b g γ (gsdMaximalOp α gradPsi) x₀ := by
    refine ⟨xBar, hxBar_mem, uG, huG_mem, 0,
      VariationalAnalysis.zero_mem_convexNormalCone hxBar_mem, ?_⟩
    rw [hgrad_eq, neg_add_cancel, add_zero]
  obtain ⟨x, w, lam, _, _, _, htraj⟩ :=
    gsdSplitPlusTrajectory_exists H b g γ α gradPsi 0 (mkSplit 0 0 0) (mkSplit 0 0 0)
  obtain ⟨_, _, xTilde, _, _, hx_lim, _, _, _, _, _, hzero_tilde⟩ :=
    gsdSplitPlus_convergence hH hb hg_mem hγ hconv hLip hα_pos hαL hsol htraj
  exact ⟨H, b, γ, α, L, g, net, gradPsi, x, w, lam, xTilde, hH, hH_ne, hb, hγ, hα_pos, hL_pos,
    hαL, hg_pos, hW, hsf, hconv, hLip, hne_grad, htraj, hx_lim, hzero_tilde⟩

end GSDSplitPlus

/-! ### 4. Fixed-Point / Minimizer Equivalence (Remark 1), Parameter Absorption (Remark 2), and
Sampled FNE Margin (`m_k(α)`) -/

section RemarksAndSampledFNE

/-- **Remark 1 (`L374–380`)**: for every `α ≠ 0`, the fixed-point set of `D_{ϑ,α} = Id - α ∇ψ_ϑ`
coincides with the zero set of `∇ψ_ϑ`. -/
theorem fixedPoints_relaxedGsdOp_eq_zeroSet {E : Type*} [AddCommGroup E] [Module ℝ E]
    [NoZeroSMulDivisors ℝ E] {α : ℝ} (hα : α ≠ 0) (gradPsi : E → E) :
    Function.fixedPoints (relaxedGsdOp α gradPsi) = {x : E | gradPsi x = 0} := by
  ext x
  simp only [Function.mem_fixedPoints_iff, relaxedGsdOp_def, sub_eq_self, smul_eq_zero,
    or_iff_right hα, mem_ofPred_eq]

/-- **Remark 1 (`L381–386`)**: for a globally convex differentiable function `ψ : E → ℝ` on a real
Hilbert space with gradient `gradPsi`, `zer(∇ψ) = argmin_{x ∈ E} ψ(x)`. -/
theorem zeroSet_grad_eq_setOf_isMinOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {ψ : E → ℝ} {gradPsi : E → E}
    (hconv : ConvexOn ℝ univ ψ) (hgrad : ∀ x : E, HasGradientAt ψ (gradPsi x) x) :
    {x : E | gradPsi x = 0} = {x : E | IsMinOn ψ univ x} := by
  ext x
  simp only [mem_ofPred_eq]
  exact (PaperLib.Optimization.FirstOrder.isMinOn_iff_gradient_eq_zero_of_convexOn
    hconv hgrad x).symm

/-- Combined Remark 1 equivalence (`L374–386`): for `α ≠ 0` and convex differentiable `ψ`,
`Fix(D_{ϑ,α}) = zer(∇ψ) = argmin_{x ∈ E} ψ(x)`. -/
theorem fixedPoints_relaxedGsdOp_eq_setOf_isMinOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {ψ : E → ℝ} {gradPsi : E → E}
    (hconv : ConvexOn ℝ univ ψ) (hgrad : ∀ x : E, HasGradientAt ψ (gradPsi x) x)
    {α : ℝ} (hα : α ≠ 0) :
    Function.fixedPoints (relaxedGsdOp α gradPsi) = {x : E | IsMinOn ψ univ x} :=
  (fixedPoints_relaxedGsdOp_eq_zeroSet hα gradPsi).trans
    (zeroSet_grad_eq_setOf_isMinOn hconv hgrad)

/-- **Remark 2 (`L398–400`)**: rescaling the potential `ψ_ϑ` by the variational regularization
weight `β` (`∇(β ψ_ϑ) = β ∇ψ_ϑ`) absorbs `β` directly into the relaxed denoiser step
`D_{ϑ,α}` with effective relaxation `α * β`. -/
theorem relaxedGsdOp_absorb_beta {E : Type*} [AddCommGroup E] [Module ℝ E]
    (α β : ℝ) (gradPsi : E → E) :
    relaxedGsdOp α (fun x ↦ β • gradPsi x) = relaxedGsdOp (α * β) gradPsi := by
  funext x
  simp only [relaxedGsdOp_def, smul_smul]

/-- Unrelaxed specialization of Remark 2 (`L398–400`): `Id - ∇(β ψ_ϑ) = D_{ϑ,β}`. -/
theorem gsdOp_absorb_beta {E : Type*} [AddCommGroup E] [Module ℝ E]
    (β : ℝ) (gradPsi : E → E) :
    gsdOp (fun x ↦ β • gradPsi x) = relaxedGsdOp β gradPsi := by
  funext x
  simp only [gsdOp_def, relaxedGsdOp_def]

/-- Sampled consecutive firm-nonexpansiveness margin (`L583–601`):
`m_k(α) = ⟨Δz^k, Δq^k⟩ - α ‖Δq^k‖₂²` where `Δz^k = z^k - z^{k-1}` and
`Δq^k = ∇ψ_ϑ(z^k) - ∇ψ_ϑ(z^{k-1})`. -/
noncomputable def sampledFneMargin {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (α : ℝ) (gradPsi : E → E) (zCurr zPrev : E) : ℝ :=
  ⟪zCurr - zPrev, gradPsi zCurr - gradPsi zPrev⟫ - α * ‖gradPsi zCurr - gradPsi zPrev‖ ^ 2

/-- Definitional unfolding of `Papers.arxiv_2607_26864.sampledFneMargin`. -/
theorem sampledFneMargin_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (α : ℝ) (gradPsi : E → E) (zCurr zPrev : E) :
    sampledFneMargin α gradPsi zCurr zPrev =
      ⟪zCurr - zPrev, gradPsi zCurr - gradPsi zPrev⟫ -
        α * ‖gradPsi zCurr - gradPsi zPrev‖ ^ 2 :=
  rfl

/-- **Pairwise FNE equivalence for `m_k(α)` (`L602`)**: for `α > 0`, `0 ≤ m_k(α)` holds if and only
if `D_{ϑ,α} = Id - α ∇ψ_ϑ` satisfies the firm-nonexpansiveness inequality on
the pair `(z^k, z^{k-1})`. -/
theorem sampledFneMargin_nonneg_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {α : ℝ} (hα : 0 < α) (gradPsi : E → E) (zCurr zPrev : E) :
    0 ≤ sampledFneMargin α gradPsi zCurr zPrev ↔
      ‖relaxedGsdOp α gradPsi zCurr - relaxedGsdOp α gradPsi zPrev‖ ^ 2 ≤
        ⟪zCurr - zPrev, relaxedGsdOp α gradPsi zCurr - relaxedGsdOp α gradPsi zPrev⟫ := by
  have hdiff : relaxedGsdOp α gradPsi zCurr - relaxedGsdOp α gradPsi zPrev =
      (zCurr - zPrev) - α • (gradPsi zCurr - gradPsi zPrev) := by
    rw [relaxedGsdOp_def, relaxedGsdOp_def]; module
  have hlhs : ‖relaxedGsdOp α gradPsi zCurr - relaxedGsdOp α gradPsi zPrev‖ ^ 2 =
      ‖zCurr - zPrev‖ ^ 2 + α ^ 2 * ‖gradPsi zCurr - gradPsi zPrev‖ ^ 2 -
        2 * (α * ⟪zCurr - zPrev, gradPsi zCurr - gradPsi zPrev⟫) := by
    rw [hdiff, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hα.le, mul_pow,
      real_inner_smul_right]
    ring
  have hrhs : ⟪zCurr - zPrev, relaxedGsdOp α gradPsi zCurr - relaxedGsdOp α gradPsi zPrev⟫ =
      ‖zCurr - zPrev‖ ^ 2 - α * ⟪zCurr - zPrev, gradPsi zCurr - gradPsi zPrev⟫ := by
    rw [hdiff, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_smul_right]
  rw [sampledFneMargin_def, hlhs, hrhs]
  constructor
  · intro hm
    have hmul : 0 ≤ α * (⟪zCurr - zPrev, gradPsi zCurr - gradPsi zPrev⟫ -
        α * ‖gradPsi zCurr - gradPsi zPrev‖ ^ 2) := mul_nonneg hα.le hm
    linarith
  · intro hfne
    have hmul : 0 ≤ α * (⟪zCurr - zPrev, gradPsi zCurr - gradPsi zPrev⟫ -
        α * ‖gradPsi zCurr - gradPsi zPrev‖ ^ 2) := by linarith
    exact nonneg_of_mul_nonneg_right hmul hα

end RemarksAndSampledFNE

end Papers.arxiv_2607_26864
