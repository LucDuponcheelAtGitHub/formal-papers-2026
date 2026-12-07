module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julie C. Blackwood, Katerina Nik, Simon
   Nik, "Dynamics of Coral-Macroalgae Interactions under Crowding", arXiv:2606.14955,
   https://arxiv.org/abs/2606.14955. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Bifurcation.ScalarNormalForm
public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import Papers.arxiv_2606_14955.Boundary
public import Papers.arxiv_2606_14955.Interior
public import Papers.arxiv_2606_14955.Sotomayor

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Basic.Real.Basic

/-!
# Transcritical Bifurcation Analysis at Boundary Equilibria

This module formalizes Subsection 5.1 of Blackwood, Nik, and Nik
(`arXiv:2606.14955`):

- **Theorem 5.1 & Remark 5.2 (Eq. (5.4))**: Transcritical bifurcation
  at the macroalgae-only equilibrium `B = (x_B, 0)` as `g` crosses `g₁` for integer crowding
  exponent `δ = k ∈ ℕ`, including smoothness of the centered vector field across `Y = 0`,
  `d`-independence of Eq. (5.4) for `δ ≥ 2`, center-manifold branch, and stability exchange.
- **Theorem 5.3 & Remark 5.4 (Eq. (5.5))**: Transcritical
  bifurcation at the coral-only equilibrium `C = (0, y_C)` as `g` crosses `g₀` for every
  `δ > 0`, together with the coincidence `y_A = y_C` and `E⋆ = C` at `g = g₀`.

Subsection 5.2 (**Theorem 5.5**) is formalized in
`Papers.arxiv_2606_14955.SaddleNode`.
-/

public section

open Filter Matrix Set Topology
open scoped ContDiff

namespace Papers.arxiv_2606_14955

noncomputable section

/-! ### 1. Transcritical Bifurcation at `B` (Theorem 5.1, Eq. (5.4)) -/

/-- Centered vector field around `B(g') = (x_B(g'), 0)` (Eq. (5.1), line 779). -/
@[expose]
def centeredFieldB (p : ModelParams) (g' : ℝ) (X : ℝ × ℝ) : ℝ × ℝ :=
  planarField (p.withGrazing g') (X.1 + xB (p.withGrazing g'), X.2)

theorem centeredFieldB_def (p : ModelParams) (g' : ℝ) (X : ℝ × ℝ) :
    centeredFieldB p g' X = planarField (p.withGrazing g') (X.1 + xB (p.withGrazing g'), X.2) :=
  rfl

theorem centeredFieldB_apply (p : ModelParams) (g' X Y : ℝ) :
    centeredFieldB p g' (X, Y) =
      planarField (p.withGrazing g') (X + xB (p.withGrazing g'), Y) :=
  rfl

/-- In centered coordinates around `B(g')`, the origin `(0, 0)` is an equilibrium for every `g'`. -/
theorem centeredFieldB_zero {p : ModelParams} (hγ : p.γ ≠ 0) (g' : ℝ) :
    centeredFieldB p g' (0, 0) = 0 := by
  simp only [centeredFieldB_apply, zero_add, planarField_apply, macroFactor_apply, xB_def,
    ModelParams.withGrazing_γ, ModelParams.withGrazing_n, ModelParams.withGrazing_a,
    ModelParams.withGrazing_g, sub_zero, div_one, mul_zero, add_zero, Prod.mk_eq_zero]
  refine ⟨?_, by simp⟩
  field_simp [hγ]
  ring

/-- Nondegeneracy condition Eq. (5.4) for the transcritical bifurcation at `B`. -/
@[expose]
def nondegTranscritB (p : ModelParams) (k : ℕ) : Prop :=
  g1 p ≠ p.a - p.γ + p.γ / (p.a + p.b) * (p.b + if k = 1 then p.d else 0)

theorem nondegTranscritB_def (p : ModelParams) (k : ℕ) :
    nondegTranscritB p k =
      (g1 p ≠ p.a - p.γ + p.γ / (p.a + p.b) * (p.b + if k = 1 then p.d else 0)) :=
  rfl

@[simp]
theorem nondegTranscritB_iff {p : ModelParams} {k : ℕ} :
    nondegTranscritB p k ↔
      g1 p ≠ p.a - p.γ + p.γ / (p.a + p.b) * (p.b + if k = 1 then p.d else 0) :=
  Iff.rfl

/-- Exact center-nullcline graph `X = X_B(g', Y)` solving `(centeredFieldB p g' (X, Y)).1 = 0` near
`(0, 0)` in centered coordinates around `B(g')`. -/
@[expose]
def centerGraphB (p : ModelParams) (g' Y : ℝ) : ℝ :=
  ((p.a - p.γ) * Y - g' * Y / (1 - Y)) / p.γ

theorem centerGraphB_def (p : ModelParams) (g' Y : ℝ) :
    centerGraphB p g' Y = ((p.a - p.γ) * Y - g' * Y / (1 - Y)) / p.γ :=
  rfl

theorem centerGraphB_apply (p : ModelParams) (g' Y : ℝ) :
    centerGraphB p g' Y = ((p.a - p.γ) * Y - g' * Y / (1 - Y)) / p.γ :=
  rfl

private theorem hasFDerivAt_centeredFieldB {p : ModelParams} (hδ : 0 < p.δ) (g' : ℝ)
    {X Y : ℝ} (hy1 : Y ≠ 1) :
    HasFDerivAt (centeredFieldB p g')
      (ODE.prodMatrixCLM (planarJacobian (p.withGrazing g') (X + xB (p.withGrazing g')) Y))
      (X, Y) := by
  have hshift : HasFDerivAt (fun q : ℝ × ℝ ↦ (q.1 + xB (p.withGrazing g'), q.2))
      (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (X, Y) := by
    refine (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := (X, Y))).add_const _).prodMk
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := (X, Y))) |>.congr_fderiv ?_
    exact ContinuousLinearMap.ext fun q ↦ Prod.ext (by simp) (by simp)
  rw [show centeredFieldB p g' =
      fun q : ℝ × ℝ ↦ planarField (p.withGrazing g') (q.1 + xB (p.withGrazing g'), q.2) from rfl]
  exact (hasFDerivAt_planarField (p := p.withGrazing g') hδ hy1).comp (X, Y) hshift

private theorem contDiffAt_centeredFieldB_of_nat (p : ModelParams) {k : ℕ} (hδ : p.δ = (k : ℝ))
    (g' : ℝ) {X Y : ℝ} (hy1 : Y ≠ 1) :
    ContDiffAt ℝ 2 (centeredFieldB p g') (X, Y) := by
  have hshift : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ (q.1 + xB (p.withGrazing g'), q.2)) :=
    (contDiff_fst.add contDiff_const).prodMk contDiff_snd
  exact (contDiffAt_planarField_of_nat (p.withGrazing g') hδ hy1).comp (X, Y) hshift.contDiffAt

private theorem contDiffAt_uncurry_centeredFieldB_of_nat (p : ModelParams) {k : ℕ}
    (hδ : p.δ = (k : ℝ)) {g₀ X Y : ℝ} (hy1 : Y ≠ 1) :
    ContDiffAt ℝ 2 (Function.uncurry (centeredFieldB p)) (g₀, (X, Y)) := by
  have hshift : ContDiff ℝ 2
      (fun q : ℝ × ℝ × ℝ ↦ (q.1, (q.2.1 + xB (p.withGrazing q.1), q.2.2))) := by
    have hxB : ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ xB (p.withGrazing q.1)) :=
      contDiff_const.sub ((contDiff_fst.add contDiff_const).div_const p.γ)
    exact contDiff_fst.prodMk
      (((contDiff_fst.comp contDiff_snd).add hxB).prodMk (contDiff_snd.comp contDiff_snd))
  exact (contDiffAt_uncurry_planarField_of_nat p hδ hy1).comp (g₀, (X, Y)) hshift.contDiffAt

/-- Quadratic form `W_Bᵀ D²F((0, 0), g₁)(U_B, U_B)` at `B = (x_B(g₁), 0)` (`june.tex`, line 806). -/
theorem second_fderiv_centeredFieldB_eqB {p : ModelParams} (h : GeneralAssumptions p) {k : ℕ}
    (hδ : p.δ = (k : ℝ)) :
    let lam1 := -(p.γ - g1 p - p.n)
    let xB₁ := xB (p.withGrazing (g1 p))
    let U_B : Fin 2 → ℝ := ![-xB₁ * (p.a - p.γ - g1 p) / lam1, 1]
    let W_B : Fin 2 → ℝ := ![0, 1]
    W_B 0 * (fderiv ℝ (fderiv ℝ (centeredFieldB p (g1 p))) (0, 0)
        (U_B 0, U_B 1) (U_B 0, U_B 1)).1 +
      W_B 1 * (fderiv ℝ (fderiv ℝ (centeredFieldB p (g1 p))) (0, 0)
        (U_B 0, U_B 1) (U_B 0, U_B 1)).2 =
      2 * ((p.a + p.b) * xB₁ * (p.a - p.γ - g1 p) / lam1 -
        (p.b + if k = 1 then p.d else 0)) := by
  intro lam1 xB₁ U_B W_B
  have hk_ne : k ≠ 0 := by
    rintro rfl
    simp at hδ
    linarith [h.δ_pos]
  set p₁ := p.withGrazing (g1 p)
  set u : ℝ × ℝ := (U_B 0, U_B 1)
  have hu2 : u.2 = 1 := rfl
  let g₁ : ℝ × ℝ → ℝ := fun q ↦
    (macroFactor p₁ (q.1 + xB₁) q.2 - p.γ * (q.1 + xB₁)) * u.1 +
      (q.1 + xB₁) * (p.a - p.γ - g1 p / (1 - q.2) ^ 2) * u.2
  let g₂ : ℝ × ℝ → ℝ := fun q ↦
    -(p.a + p.b) * q.2 * u.1 +
      (-(p.a + p.b) * q.1 - 2 * p.b * q.2 - ((k + 1 : ℕ) : ℝ) * p.d * q.2 ^ k) * u.2
  have hf_eq : ∀ᶠ q in 𝓝 ((0 : ℝ), (0 : ℝ)),
      fderiv ℝ (centeredFieldB p (g1 p)) q u = (g₁ q, g₂ q) := by
    filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds
      (zero_lt_one : (0 : ℝ) < 1)] with q (hq1 : q.2 < 1)
    rw [(hasFDerivAt_centeredFieldB h.δ_pos (g1 p) hq1.ne).fderiv]
    ext
    · simp [ODE.prodMatrixCLM_apply, planarJacobian_def, g₁, p₁, xB₁]
    · simp only [ODE.prodMatrixCLM_apply, planarJacobian_def, g₂,
        ModelParams.withGrazing_a, ModelParams.withGrazing_b, ModelParams.withGrazing_d,
        ModelParams.withGrazing_δ, Nat.cast_add, Nat.cast_one]
      have hcor : coralFactor p₁ (q.1 + xB₁) q.2 =
          -(p.a + p.b) * q.1 - p.b * q.2 - p.d * q.2 ^ k := by
        simp only [coralFactor_apply, p₁, xB₁, xB_def, g1_apply, hδ, Real.rpow_natCast,
          ModelParams.withGrazing_a, ModelParams.withGrazing_b, ModelParams.withGrazing_m₀,
          ModelParams.withGrazing_d, ModelParams.withGrazing_δ, ModelParams.withGrazing_g,
          ModelParams.withGrazing_n, ModelParams.withGrazing_γ]
        field_simp [h.γ_pos.ne', h.a_add_b_pos.ne']
        ring
      have hrpow_mul : q.2 * q.2 ^ ((k : ℝ) - 1) = q.2 ^ k := by
        by_cases hq2 : q.2 = 0
        · rw [hq2]
          simp [hk_ne]
        · rw [Real.rpow_sub_one hq2 (k : ℝ), Real.rpow_natCast]
          field_simp [hq2]
      rw [hcor, hδ]
      calc -(p.a + p.b) * q.2 * u.1 +
              (-(p.a + p.b) * q.1 - p.b * q.2 - p.d * q.2 ^ k -
                q.2 * (p.b + (k : ℝ) * p.d * q.2 ^ ((k : ℝ) - 1))) * u.2
          = -(p.a + p.b) * q.2 * u.1 +
              (-(p.a + p.b) * q.1 - 2 * p.b * q.2 - p.d * q.2 ^ k -
                (k : ℝ) * p.d * (q.2 * q.2 ^ ((k : ℝ) - 1))) * u.2 := by ring
        _ = -(p.a + p.b) * q.2 * u.1 +
              (-(p.a + p.b) * q.1 - 2 * p.b * q.2 - ((k : ℝ) + 1) * p.d * q.2 ^ k) * u.2 := by
            rw [hrpow_mul]; ring
  have hg₁_diff : DifferentiableAt ℝ (fun t : ℝ ↦ g₁ ((0, 0) + t • u)) 0 := by
    have h1y : 1 - ((0 : ℝ) + (0 : ℝ) * u.2) ≠ 0 := by norm_num
    have hF : DifferentiableAt ℝ
        (fun t : ℝ ↦ macroFactor p₁ ((0 + t * u.1) + xB₁) (0 + t * u.2)) 0 := by
      have ha : DifferentiableAt ℝ
          (fun t : ℝ ↦ p₁.γ * (1 - ((0 + t * u.1) + xB₁)) - p₁.n +
            (p₁.a - p₁.γ) * (0 + t * u.2)) 0 := by fun_prop
      have hb : DifferentiableAt ℝ (fun t : ℝ ↦ p₁.g / (1 - (0 + t * u.2))) 0 :=
        (differentiableAt_const _).fun_div (by fun_prop) h1y
      exact ha.fun_sub hb
    have hfrac : DifferentiableAt ℝ
        (fun t : ℝ ↦ p.a - p.γ - g1 p / (1 - (0 + t * u.2)) ^ 2) 0 :=
      (differentiableAt_const _).fun_sub
        ((differentiableAt_const _).fun_div (by fun_prop) (pow_ne_zero 2 h1y))
    have h1 : DifferentiableAt ℝ
        (fun t : ℝ ↦ (macroFactor p₁ ((0 + t * u.1) + xB₁) (0 + t * u.2) -
          p.γ * ((0 + t * u.1) + xB₁)) * u.1) 0 :=
      (hF.fun_sub (by fun_prop)).mul_const u.1
    have h2 : DifferentiableAt ℝ
        (fun t : ℝ ↦ ((0 + t * u.1) + xB₁) *
          (p.a - p.γ - g1 p / (1 - (0 + t * u.2)) ^ 2) * u.2) 0 :=
      ((by fun_prop : DifferentiableAt ℝ (fun t : ℝ ↦ (0 + t * u.1) + xB₁) 0).fun_mul
        hfrac).mul_const u.2
    simpa [g₁, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] using h1.fun_add h2
  set d₂ := 2 * ((p.a + p.b) * xB₁ * (p.a - p.γ - g1 p) / lam1 -
    (p.b + if k = 1 then p.d else 0))
  have hg₂_deriv : HasDerivAt (fun t : ℝ ↦ g₂ ((0, 0) + t • u)) d₂ 0 := by
    have hpow_d : HasDerivAt (fun t : ℝ ↦ (t * u.2) ^ k) (if k = 1 then u.2 else 0) 0 := by
      rcases eq_or_ne k 1 with rfl | hk1
      · simpa using (hasDerivAt_id (0 : ℝ)).mul_const u.2
      · have hk2 : 2 ≤ k := by omega
        have hd := ((hasDerivAt_id (0 : ℝ)).mul_const u.2).pow k
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk1]
        refine hd.congr_deriv ?_
        simp [zero_pow (Nat.sub_ne_zero_of_lt hk2)]
    have hfun : (fun t : ℝ ↦ g₂ ((0, 0) + t • u)) = fun t : ℝ ↦
        -(p.a + p.b) * (t * u.2) * u.1 +
          (-(p.a + p.b) * (t * u.1) - 2 * p.b * (t * u.2) -
            ((k + 1 : ℕ) : ℝ) * p.d * (t * u.2) ^ k) * u.2 := by
      ext t
      simp [g₂]
    rw [hfun]
    have hlin1 : HasDerivAt (fun t : ℝ ↦ -(p.a + p.b) * (t * u.2) * u.1)
        (-(p.a + p.b) * (1 * u.2) * u.1) 0 :=
      (((hasDerivAt_id (0 : ℝ)).mul_const u.2).const_mul (-(p.a + p.b))).mul_const u.1
    have hlin2 : HasDerivAt (fun t : ℝ ↦ -(p.a + p.b) * (t * u.1) - 2 * p.b * (t * u.2))
        (-(p.a + p.b) * (1 * u.1) - 2 * p.b * (1 * u.2)) 0 :=
      (((hasDerivAt_id (0 : ℝ)).mul_const u.1).const_mul (-(p.a + p.b))).fun_sub
        (((hasDerivAt_id (0 : ℝ)).mul_const u.2).const_mul (2 * p.b))
    have hfull := hlin1.fun_add
      ((hlin2.fun_sub (hpow_d.const_mul (((k + 1 : ℕ) : ℝ) * p.d))).mul_const u.2)
    refine hfull.congr_deriv ?_
    dsimp only [d₂, u, U_B]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    split_ifs with hk1
    · subst hk1
      norm_num
      ring
    · norm_num
      ring
  have h2 := second_fderiv_prod_apply
    (contDiffAt_centeredFieldB_of_nat p hδ (g1 p) (zero_ne_one : (0 : ℝ) ≠ 1))
    hf_eq hg₁_diff.hasDerivAt hg₂_deriv
  change W_B 0 * (fderiv ℝ (fderiv ℝ (centeredFieldB p (g1 p))) (0, 0) u u).1 +
      W_B 1 * (fderiv ℝ (fderiv ℝ (centeredFieldB p (g1 p))) (0, 0) u u).2 = d₂
  rw [h2]
  simp [W_B]

/-- **Theorem 5.1 (Sotomayor verification)**: Under `(GA)`, integer
crowding exponent `δ = k ∈ ℕ`, and nondegeneracy Eq. (5.4), the centered vector field around
`B = (x_B, 0)` satisfies Sotomayor's transcritical bifurcation conditions Eq. (5.2) at
`g = g₁`. -/
theorem isSotomayorTranscritical_eqB {p : ModelParams} (h : GeneralAssumptions p) {k : ℕ}
    (hδ : p.δ = (k : ℝ)) (hnd : nondegTranscritB p k) :
    let lam1 := -(p.γ - g1 p - p.n)
    let xB₁ := xB (p.withGrazing (g1 p))
    let U_B : Fin 2 → ℝ := ![-xB₁ * (p.a - p.γ - g1 p) / lam1, 1]
    let W_B : Fin 2 → ℝ := ![0, 1]
    IsSotomayorTranscritical (centeredFieldB p) (g1 p) (0, 0) U_B W_B := by
  intro lam1 xB₁ U_B W_B
  have hg1_mem := g1_mem_Ioo h
  have hp1 : GeneralAssumptions (p.withGrazing (g1 p)) :=
    h.withGrazing hg1_mem.1 (by linarith [hg1_mem.2])
  have hlam1_ne : lam1 ≠ 0 := by
    dsimp only [lam1]
    linarith [hg1_mem.2]
  have hxB₁_eq : xB₁ = -lam1 / p.γ := by
    dsimp only [xB₁, lam1]
    rw [xB_def]
    simp only [ModelParams.withGrazing_g, ModelParams.withGrazing_n, ModelParams.withGrazing_γ]
    field_simp [h.γ_pos.ne']
    ring
  rw [isSotomayorTranscritical_iff]
  refine ⟨contDiffAt_uncurry_centeredFieldB_of_nat p hδ (zero_ne_one : (0 : ℝ) ≠ 1),
    centeredFieldB_zero h.γ_pos.ne' (g1 p), ?_, ?_, ?_, ?_⟩
  · -- Simple zero eigenpair of `D_X F((0, 0), g₁)`
    have hJ_eq : spatialJacobian2x2 (centeredFieldB p) (g1 p) (0, 0) =
        !![lam1, xB₁ * (p.a - p.γ - g1 p); 0, 0] := by
      rw [spatialJacobian2x2_eq_of_hasFDerivAt
        (hasFDerivAt_centeredFieldB h.δ_pos (g1 p) (zero_ne_one : (0 : ℝ) ≠ 1)),
        zero_add, planarJacobian_eqB hp1]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [lam1, xB₁]
    rw [isSimpleZeroEigenpair2x2_iff, hJ_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · ext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, U_B]
      field_simp [hlam1_ne]
      ring
    · ext j
      fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, W_B]
    · simp [dotProduct, Fin.sum_univ_two, U_B, W_B]
    · simp [Matrix.det_fin_two]
    · simpa [Matrix.trace_fin_two] using hlam1_ne
  · -- `W_Bᵀ F_g((0, 0), g₁) = 0`
    have hzero_fun : (fun g' ↦ centeredFieldB p g' (0, 0)) = fun _ ↦ (0 : ℝ × ℝ) :=
      funext (centeredFieldB_zero h.γ_pos.ne')
    rw [hzero_fun, deriv_const']
    simp
  · -- `W_Bᵀ (D F_g((0, 0), g₁) U_B) = (a + b) / γ ≠ 0`
    let p₁ : ℝ × ℝ → ℝ := fun q ↦
      (q.1 + xB₁) * (1 - 1 / (1 - q.2)) +
        macroFactor (p.withGrazing (g1 p)) (q.1 + xB₁) q.2 * (-(1 / p.γ))
    let p₂ : ℝ × ℝ → ℝ := fun q ↦ q.2 * ((p.a + p.b) / p.γ)
    have hFg : ∀ᶠ q in 𝓝 ((0 : ℝ), (0 : ℝ)),
        HasDerivAt (fun g' ↦ centeredFieldB p g' q) (p₁ q, p₂ q) (g1 p) := by
      filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds
        (zero_lt_one : (0 : ℝ) < 1)] with q (hq1 : q.2 < 1)
      have h1q : 1 - q.2 ≠ 0 := sub_ne_zero.mpr hq1.ne.symm
      have hxB_d : HasDerivAt (fun g' : ℝ ↦ q.1 + xB (p.withGrazing g')) (-(1 / p.γ)) (g1 p) := by
        have hfun : (fun g' : ℝ ↦ q.1 + xB (p.withGrazing g')) =
            fun g' ↦ q.1 + 1 - (g' + p.n) / p.γ := by
          ext g'
          simp [xB_def]
          ring
        rw [hfun]
        refine (((hasDerivAt_const (g1 p) (q.1 + 1)).fun_sub
          (((hasDerivAt_id (g1 p)).add_const p.n).div_const p.γ))).congr_deriv ?_
        ring
      have hF_d : HasDerivAt
          (fun g' : ℝ ↦ macroFactor (p.withGrazing g') (q.1 + xB (p.withGrazing g')) q.2)
          (1 - 1 / (1 - q.2)) (g1 p) := by
        have hfun :
            (fun g' : ℝ ↦ macroFactor (p.withGrazing g') (q.1 + xB (p.withGrazing g')) q.2) =
              fun g' ↦ g' - p.γ * q.1 + (p.a - p.γ) * q.2 - g' / (1 - q.2) := by
          ext g'
          simp only [macroFactor_apply, xB_def, ModelParams.withGrazing_γ,
            ModelParams.withGrazing_n, ModelParams.withGrazing_a, ModelParams.withGrazing_g]
          field_simp [h.γ_pos.ne', h1q]
          ring
        rw [hfun]
        refine
          ((((hasDerivAt_id (g1 p)).sub_const (p.γ * q.1)).add_const ((p.a - p.γ) * q.2)).fun_sub
            ((hasDerivAt_id (g1 p)).div_const (1 - q.2))).congr_deriv ?_
        ring
      have h1_d := hxB_d.fun_mul hF_d
      have hG_d : HasDerivAt
          (fun g' : ℝ ↦ q.2 * coralFactor (p.withGrazing g') (q.1 + xB (p.withGrazing g')) q.2)
          (p₂ q) (g1 p) := by
        have hfun :
            (fun g' : ℝ ↦ q.2 * coralFactor (p.withGrazing g') (q.1 + xB (p.withGrazing g')) q.2) =
              fun g' ↦ q.2 * (p.b - p.m₀ - (p.a + p.b) * (q.1 + 1 - p.n / p.γ) -
                p.b * q.2 - p.d * q.2 ^ p.δ) + (q.2 * ((p.a + p.b) / p.γ)) * g' := by
          ext g'
          simp only [coralFactor_apply, xB_def, ModelParams.withGrazing_a,
            ModelParams.withGrazing_b, ModelParams.withGrazing_m₀, ModelParams.withGrazing_d,
            ModelParams.withGrazing_δ, ModelParams.withGrazing_g, ModelParams.withGrazing_n,
            ModelParams.withGrazing_γ]
          field_simp [h.γ_pos.ne']
          ring
        rw [hfun]
        simpa [p₂] using
          (hasDerivAt_const (g1 p)
            (q.2 * (p.b - p.m₀ - (p.a + p.b) * (q.1 + 1 - p.n / p.γ) -
              p.b * q.2 - p.d * q.2 ^ p.δ))).fun_add
            ((hasDerivAt_id (g1 p)).const_mul (q.2 * ((p.a + p.b) / p.γ)))
      refine (HasDerivAt.prodMk h1_d hG_d).congr_deriv ?_
      ext
      · dsimp only [p₁, xB₁]
        simp only [one_div]
        ring
      · rfl
    have hp₁_diff : DifferentiableAt ℝ p₁ (0, 0) := by
      have h1y : 1 - (0 : ℝ) ≠ 0 := by norm_num
      have hden_d : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ 1 - q.2) (0, 0) := by fun_prop
      have hinv : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ (1 - q.2)⁻¹) (0, 0) := hden_d.inv h1y
      have hF : DifferentiableAt ℝ
          (fun q : ℝ × ℝ ↦ macroFactor (p.withGrazing (g1 p)) (q.1 + xB₁) q.2) (0, 0) := by
        have ha : DifferentiableAt ℝ
            (fun q : ℝ × ℝ ↦ p.γ * (1 - (q.1 + xB₁)) - p.n + (p.a - p.γ) * q.2) (0, 0) := by
          fun_prop
        have hb : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ g1 p / (1 - q.2)) (0, 0) := by
          have hc : DifferentiableAt ℝ (fun _ : ℝ × ℝ ↦ g1 p) (0, 0) :=
            differentiableAt_const (g1 p)
          simpa only [div_eq_mul_inv] using hc.fun_mul hinv
        exact ha.fun_sub hb
      have hfrac : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ (1 : ℝ) - 1 / (1 - q.2)) (0, 0) := by
        have hc : DifferentiableAt ℝ (fun _ : ℝ × ℝ ↦ (1 : ℝ)) (0, 0) :=
          differentiableAt_const (1 : ℝ)
        simpa only [div_eq_mul_inv, one_mul] using hc.fun_sub hinv
      have hsum : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ q.1 + xB₁) (0, 0) := by fun_prop
      exact (hsum.fun_mul hfrac).fun_add (hF.mul_const _)
    have hp₂_fderiv : HasFDerivAt p₂
        (((p.a + p.b) / p.γ) • ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) := by
      simpa [p₂, mul_comm] using
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.const_mul ((p.a + p.b) / p.γ)
    rw [fderiv_deriv_param_apply hFg hp₁_diff.hasFDerivAt hp₂_fderiv]
    simp only [W_B, U_B, Matrix.cons_val_zero, Matrix.cons_val_one,
      zero_mul, zero_add, one_mul, smul_apply, ContinuousLinearMap.coe_snd',
      smul_eq_mul, mul_one]
    exact (div_pos h.a_add_b_pos h.γ_pos).ne'
  · -- `W_Bᵀ D²F((0, 0), g₁)(U_B, U_B) ≠ 0`
    have h2 := second_fderiv_centeredFieldB_eqB h hδ
    dsimp only at h2
    rw [h2]
    intro hzero
    rw [nondegTranscritB_iff] at hnd
    apply hnd
    have hratio : xB₁ / lam1 = -(1 / p.γ) := by
      rw [hxB₁_eq]
      field_simp [h.γ_pos.ne', hlam1_ne]
    have hlin : (p.a + p.b) * xB₁ * (p.a - p.γ - g1 p) / lam1 -
        (p.b + if k = 1 then p.d else 0) = 0 := by
      dsimp only [xB₁, lam1]
      linarith
    have hlin' : -((p.a + p.b) / p.γ) * (p.a - p.γ - g1 p) -
        (p.b + if k = 1 then p.d else 0) = 0 := by
      have heq : (p.a + p.b) * xB₁ * (p.a - p.γ - g1 p) / lam1 =
          -((p.a + p.b) / p.γ) * (p.a - p.γ - g1 p) := by
        calc (p.a + p.b) * xB₁ * (p.a - p.γ - g1 p) / lam1
            = (p.a + p.b) * (xB₁ / lam1) * (p.a - p.γ - g1 p) := by ring
          _ = -((p.a + p.b) / p.γ) * (p.a - p.γ - g1 p) := by rw [hratio]; ring
      linarith
    field_simp [h.a_add_b_pos.ne', h.γ_pos.ne'] at hlin' ⊢
    linarith

private theorem centeredFieldB_fst_centerGraphB (p : ModelParams) (hγ : p.γ ≠ 0) (g' : ℝ)
    {Y : ℝ} (hy1 : Y ≠ 1) :
    (centeredFieldB p g' (centerGraphB p g' Y, Y)).1 = 0 := by
  have h1y : 1 - Y ≠ 0 := sub_ne_zero.mpr hy1.symm
  simp only [centeredFieldB_apply, planarField_apply, macroFactor_apply, centerGraphB_apply,
    xB_def, ModelParams.withGrazing_γ, ModelParams.withGrazing_n, ModelParams.withGrazing_a,
    ModelParams.withGrazing_g]
  refine mul_eq_zero_of_right _ ?_
  field_simp [hγ, h1y]
  ring

/-- **Theorem 5.1 (center-manifold branch and stability exchange)**:
Under `(GA)`, integer crowding exponent `δ = k ∈ ℕ`, and nondegeneracy Eq. (5.4), applying
`Bifurcation.exists_transcritical_branch` to the center-manifold reduced equation
`f_B(g', Y) = Y · G(X_B(g', Y) + x_B(g'), Y)` at `(g₁, 0)` yields a nontrivial smooth equilibrium
branch crossing `B = (x_B(g₁), 0)` transversely at `g = g₁`, accompanied by the stability
exchange of `B` across `g₁`. -/
theorem thm_transcritB {p : ModelParams} (h : GeneralAssumptions p) {k : ℕ}
    (hδ : p.δ = (k : ℝ)) (hnd : nondegTranscritB p k) :
    let f_B : ℝ × ℝ → ℝ := fun q ↦
      q.2 * coralFactor (p.withGrazing q.1)
        (centerGraphB p q.1 q.2 + xB (p.withGrazing q.1)) q.2
    ∃ ε > (0 : ℝ), ∃ η > (0 : ℝ),
      (∃ g_branch : ℝ → ℝ, ContDiffOn ℝ 1 g_branch (Ioo (-ε) ε) ∧
        g_branch 0 = g1 p ∧ deriv g_branch 0 ≠ 0 ∧
        ∀ Y ∈ Ioo (-ε) ε,
          (Y ≠ 0 → g_branch Y ≠ g1 p) ∧
          IsEquilibrium (p.withGrazing (g_branch Y))
            (centerGraphB p (g_branch Y) Y + xB (p.withGrazing (g_branch Y)), Y)) ∧
      (∃ Y_branch : ℝ → ℝ, ContDiffOn ℝ 1 Y_branch (Ioo (g1 p - η) (g1 p + η)) ∧
        Y_branch (g1 p) = 0 ∧ deriv Y_branch (g1 p) ≠ 0 ∧
        ∀ g' ∈ Ioo (g1 p - η) (g1 p + η),
          Y_branch g' ∈ Ioo (-ε) ε ∧
          (g' ≠ g1 p → Y_branch g' ≠ 0) ∧
          IsEquilibrium (p.withGrazing g')
            (centerGraphB p g' (Y_branch g') + xB (p.withGrazing g'), Y_branch g') ∧
          (g' ≠ g1 p →
            deriv (fun Y ↦ f_B (g', Y)) 0 * deriv (fun Y ↦ f_B (g', Y)) (Y_branch g') < 0)) ∧
      (∀ g' ∈ Ioo (0 : ℝ) (p.γ - p.n),
        (g' < g1 p →
          IsStableNode (p.withGrazing g') (eqB (p.withGrazing g')) ∧
            ODE.IsLocallyAsymptoticallyStable
              (planarField (p.withGrazing g')) (eqB (p.withGrazing g'))) ∧
        (g1 p < g' →
          IsSaddle (p.withGrazing g') (eqB (p.withGrazing g')) ∧
            ¬ ODE.IsLyapunovStable
              (planarField (p.withGrazing g')) (eqB (p.withGrazing g')))) := by
  intro f_B
  have hk_ne : k ≠ 0 := by
    rintro rfl
    simp at hδ
    linarith [h.δ_pos]
  let Ω : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.2 < 1}
  have hΩ : IsOpen Ω := isOpen_lt continuous_snd continuous_const
  have hmem : (g1 p, (0 : ℝ)) ∈ Ω := by simp [Ω]
  let H : ℝ × ℝ → ℝ := fun q ↦
    p.b - p.m₀ - (p.a + p.b) * (centerGraphB p q.1 q.2 + xB (p.withGrazing q.1)) -
      p.b * q.2 - p.d * q.2 ^ k
  have hf_eq_H : ∀ q : ℝ × ℝ, f_B q = q.2 * H q := by
    intro q
    simp only [f_B, H, coralFactor_apply, hδ, Real.rpow_natCast, ModelParams.withGrazing_b,
      ModelParams.withGrazing_m₀, ModelParams.withGrazing_a, ModelParams.withGrazing_d,
      ModelParams.withGrazing_δ]
  have hH_c : ContDiffOn ℝ 2 H Ω := by
    have h1y : ∀ q ∈ Ω, 1 - q.2 ≠ 0 := fun q (hq : q.2 < 1) ↦ sub_ne_zero.mpr hq.ne.symm
    have hcg : ContDiffOn ℝ 2 (fun q : ℝ × ℝ ↦ centerGraphB p q.1 q.2) Ω := by
      have hnum : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ (p.a - p.γ) * q.2) :=
        contDiff_const.mul contDiff_snd
      have hfrac : ContDiffOn ℝ 2 (fun q : ℝ × ℝ ↦ q.1 * q.2 / (1 - q.2)) Ω :=
        (contDiff_fst.mul contDiff_snd).contDiffOn.div
          (contDiff_const.sub contDiff_snd).contDiffOn h1y
      exact (hnum.contDiffOn.sub hfrac).div_const p.γ
    have hxB : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ xB (p.withGrazing q.1)) :=
      contDiff_const.sub ((contDiff_fst.add contDiff_const).div_const p.γ)
    exact ((contDiffOn_const.sub (contDiffOn_const.mul (hcg.add hxB.contDiffOn))).sub
      (contDiff_const.mul contDiff_snd).contDiffOn).sub
      (contDiff_const.mul (contDiff_snd.pow k)).contDiffOn
  have hf_c : ContDiffOn ℝ ((1 : ℕ∞) + 1 : ℕ∞) f_B Ω := by
    have hfun : f_B = fun q ↦ q.2 * H q := funext hf_eq_H
    rw [hfun]
    exact contDiff_snd.contDiffOn.mul hH_c
  have hf0 : ∀ g', (g', (0 : ℝ)) ∈ Ω → f_B (g', 0) = 0 := fun g' _ ↦ by
    simp [f_B]
  have hH_zero : ∀ g', H (g', 0) = (p.a + p.b) / p.γ * (g' - g1 p) := by
    intro g'
    simp only [H, centerGraphB_apply, xB_def, g1_apply, zero_pow hk_ne, mul_zero, zero_div,
      sub_zero, zero_add, ModelParams.withGrazing_g, ModelParams.withGrazing_n,
      ModelParams.withGrazing_γ]
    field_simp [h.γ_pos.ne', h.a_add_b_pos.ne']
    ring
  have hdY_fB : ∀ g', deriv (fun Y ↦ f_B (g', Y)) 0 = (p.a + p.b) / p.γ * (g' - g1 p) := by
    intro g'
    have hg'_mem : (g', (0 : ℝ)) ∈ Ω := by simp [Ω]
    have hH_slice : DifferentiableAt ℝ (fun Y ↦ H (g', Y)) 0 :=
      ((hH_c.contDiffAt (hΩ.mem_nhds hg'_mem)).differentiableAt
        (by norm_num)).comp (0 : ℝ) ((differentiableAt_const g').prodMk differentiableAt_id)
    have hmul :
        HasDerivAt (fun Y ↦ Y * H (g', Y)) (1 * H (g', 0) + 0 * deriv (fun Y ↦ H (g', Y)) 0) 0 :=
      (hasDerivAt_id (0 : ℝ)).fun_mul hH_slice.hasDerivAt
    have hfun : (fun Y ↦ f_B (g', Y)) = fun Y ↦ Y * H (g', Y) := funext fun Y ↦ hf_eq_H (g', Y)
    rw [hfun, hmul.deriv, one_mul, zero_mul, add_zero, hH_zero]
  have hdu0 : deriv (fun Y ↦ f_B (g1 p, Y)) 0 = 0 := by
    rw [hdY_fB (g1 p), sub_self, mul_zero]
  have htrans : deriv (fun g' ↦ deriv (fun Y ↦ f_B (g', Y)) 0) (g1 p) ≠ 0 := by
    have hfun : (fun g' ↦ deriv (fun Y ↦ f_B (g', Y)) 0) =
        fun g' ↦ (p.a + p.b) / p.γ * (g' - g1 p) := funext hdY_fB
    rw [hfun]
    have hd :
        HasDerivAt (fun g' : ℝ ↦ (p.a + p.b) / p.γ * (g' - g1 p)) ((p.a + p.b) / p.γ) (g1 p) := by
      simpa using ((hasDerivAt_id (g1 p)).sub_const (g1 p)).const_mul ((p.a + p.b) / p.γ)
    rw [hd.deriv]
    exact (div_pos h.a_add_b_pos h.γ_pos).ne'
  have huu : deriv (deriv (fun Y ↦ f_B (g1 p, Y))) 0 ≠ 0 := by
    have hH_slice_c2 : ContDiffAt ℝ 2 (fun Y ↦ H (g1 p, Y)) 0 :=
      (hH_c.contDiffAt (hΩ.mem_nhds hmem)).comp (0 : ℝ) (contDiffAt_const.prodMk contDiffAt_id)
    have hev_d : deriv (fun Y ↦ f_B (g1 p, Y)) =ᶠ[𝓝 (0 : ℝ)]
        fun Y ↦ H (g1 p, Y) + Y * deriv (fun t ↦ H (g1 p, t)) Y := by
      filter_upwards [(hH_slice_c2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).eventually
        (by simp)] with Y hY
      have hdiff : DifferentiableAt ℝ (fun t ↦ H (g1 p, t)) Y := hY.differentiableAt one_ne_zero
      have hidY : HasDerivAt (fun t : ℝ ↦ t) 1 Y := hasDerivAt_id Y
      have hm := (hidY.fun_mul hdiff.hasDerivAt).congr_deriv
        (show 1 * H (g1 p, Y) + Y * deriv (fun t ↦ H (g1 p, t)) Y =
            H (g1 p, Y) + Y * deriv (fun t ↦ H (g1 p, t)) Y by ring)
      have hfun : (fun t ↦ f_B (g1 p, t)) = fun t ↦ t * H (g1 p, t) :=
        funext fun t ↦ hf_eq_H (g1 p, t)
      rw [hfun]
      exact hm.deriv
    rw [hev_d.deriv_eq]
    have hH1 : ContDiffAt ℝ 1 (deriv (fun t ↦ H (g1 p, t))) 0 :=
      (hH_slice_c2.fderiv_right (m := 1) (by norm_num)).clm_apply (contDiffAt_const (c := (1 : ℝ)))
    have hH1_diff : DifferentiableAt ℝ (deriv (fun t ↦ H (g1 p, t))) 0 :=
      hH1.differentiableAt one_ne_zero
    have hH0_diff : DifferentiableAt ℝ (fun t ↦ H (g1 p, t)) 0 :=
      (hH_slice_c2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableAt one_ne_zero
    have hid0 : HasDerivAt (fun Y : ℝ ↦ Y) 1 0 := hasDerivAt_id (0 : ℝ)
    have hd_sum :=
      (hH0_diff.hasDerivAt.fun_add (hid0.fun_mul hH1_diff.hasDerivAt)).congr_deriv
        (show deriv (fun t ↦ H (g1 p, t)) 0 +
            (1 * deriv (fun t ↦ H (g1 p, t)) 0 + 0 * deriv (deriv (fun t ↦ H (g1 p, t))) 0) =
            2 * deriv (fun t ↦ H (g1 p, t)) 0 by ring)
    rw [hd_sum.deriv]
    refine mul_ne_zero two_ne_zero ?_
    have hcg_d : HasDerivAt (centerGraphB p (g1 p)) (((p.a - p.γ) - g1 p) / p.γ) 0 := by
      have h1y : 1 - (0 : ℝ) ≠ 0 := by norm_num
      have hfrac : HasDerivAt (fun Y : ℝ ↦ g1 p * Y / (1 - Y)) (g1 p) 0 := by
        refine ((hid0.const_mul (g1 p)).div
          ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub hid0) h1y).congr_deriv ?_
        norm_num
      have hfun : centerGraphB p (g1 p) =
          fun Y ↦ ((p.a - p.γ) * Y - g1 p * Y / (1 - Y)) / p.γ :=
        funext (centerGraphB_apply p (g1 p))
      rw [hfun]
      exact (((hid0.const_mul (p.a - p.γ)).fun_sub hfrac).div_const p.γ).congr_deriv (by ring)
    have hpow_d : HasDerivAt (fun Y : ℝ ↦ Y ^ k) (if k = 1 then 1 else 0) 0 := by
      rcases eq_or_ne k 1 with rfl | hk1
      · simpa using hid0
      · have hk2 : 2 ≤ k := by omega
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk1]
        refine (hid0.pow k).congr_deriv ?_
        simp [zero_pow (Nat.sub_ne_zero_of_lt hk2)]
    have hH_d : HasDerivAt (fun Y ↦ H (g1 p, Y))
        (-(p.a + p.b) * (((p.a - p.γ) - g1 p) / p.γ) - p.b -
          p.d * (if k = 1 then 1 else 0)) 0 := by
      have hfun : (fun Y ↦ H (g1 p, Y)) = fun Y ↦
          p.b - p.m₀ - (p.a + p.b) * (centerGraphB p (g1 p) Y + xB (p.withGrazing (g1 p))) -
            p.b * Y - p.d * Y ^ k := rfl
      rw [hfun]
      refine ((((hasDerivAt_const (0 : ℝ) (p.b - p.m₀)).fun_sub
        ((hcg_d.add_const _).const_mul (p.a + p.b))).fun_sub
        (hid0.const_mul p.b)).fun_sub
        (hpow_d.const_mul p.d)).congr_deriv ?_
      ring
    rw [hH_d.deriv]
    intro hzero
    rw [nondegTranscritB_iff] at hnd
    apply hnd
    have hlin : -(p.a + p.b) * (((p.a - p.γ) - g1 p) / p.γ) -
        (p.b + if k = 1 then p.d else 0) = 0 := by
      split_ifs at hzero ⊢ <;> linarith
    field_simp [h.a_add_b_pos.ne', h.γ_pos.ne'] at hlin ⊢
    linarith
  obtain ⟨ε₁, hε₁, η₁, hη₁, -, g_branch, hgB_c, hgB0, -, hgB_zero, hgB_ds_iff, -, hd_gB⟩ :=
    Bifurcation.exists_secondary_branch_of_dividedSlope hΩ hmem le_rfl hf_c hf0 hdu0 htrans
  obtain ⟨ε₂, hε₂, η₂, hη₂, -, Y_branch, hYB_c, hYB0, -, hYB_ne, hYB_zero, -,
      hd_YB, hd_YB_ne, -, -, hYB_stab⟩ :=
    Bifurcation.exists_transcritical_branch hΩ hmem le_rfl hf_c hf0 hdu0 htrans huu
  obtain ⟨δ₁, hδ₁, δ₂, hδ₂, -, hds_c, -⟩ :=
    Bifurcation.exists_rect_contDiffOn_dividedSlope (k := 1) hΩ hmem hf_c hf0
  have hds_diff : DifferentiableAt ℝ (fun Y ↦ Bifurcation.dividedSlope f_B (g1 p, Y)) 0 :=
    ((hds_c.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds
      ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩)).differentiableAt
        one_ne_zero).comp (0 : ℝ) ((differentiableAt_const _).prodMk differentiableAt_id)
  have hds_d0 : dslope (fun Y ↦ Bifurcation.dividedSlope f_B (g1 p, Y)) 0 0 ≠ 0 := by
    rw [dslope_same, Bifurcation.deriv_dividedSlope_snd_zero hΩ hf_c hmem, smul_eq_mul]
    exact mul_ne_zero (by norm_num) huu
  obtain ⟨δ_s, hδ_s, hds_ball⟩ := Metric.mem_nhds_iff.mp
    ((continuousAt_dslope_same.mpr hds_diff).eventually (isOpen_ne.mem_nhds hds_d0))
  set ε := min (min (min ε₁ ε₂) (1 / 2)) δ_s
  have hε_pos : 0 < ε := lt_min (lt_min (lt_min hε₁ hε₂) (by norm_num)) hδ_s
  have hε_lt1 : ∀ Y ∈ Ioo (-ε) ε, Y ≠ 1 := fun Y hY ↦ by
    have : ε ≤ 1 / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
    linarith [hY.2]
  have hε_sub₁ : Ioo (-ε) ε ⊆ Ioo (-ε₁) ε₁ := fun Y hY ↦ by
    have : ε ≤ ε₁ := le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
    exact ⟨by linarith [hY.1], by linarith [hY.2]⟩
  have hcont_YB : ContinuousAt Y_branch (g1 p) :=
    hYB_c.continuousOn.continuousAt (Ioo_mem_nhds (sub_lt_self _ hη₂) (lt_add_of_pos_right _ hη₂))
  have hpre_YB : Y_branch ⁻¹' Ioo (-ε) ε ∈ 𝓝 (g1 p) :=
    hcont_YB.preimage_mem_nhds
      (isOpen_Ioo.mem_nhds (by rw [hYB0]; exact ⟨neg_lt_zero.mpr hε_pos, hε_pos⟩))
  obtain ⟨δ_Y, hδ_Y, hδ_Y_ball⟩ := Metric.mem_nhds_iff.mp hpre_YB
  set η := min (min η₁ η₂) δ_Y
  have hη_pos : 0 < η := lt_min (lt_min hη₁ hη₂) hδ_Y
  have hη_sub₂ : Ioo (g1 p - η) (g1 p + η) ⊆ Ioo (g1 p - η₂) (g1 p + η₂) := fun g' hg' ↦ by
    have : η ≤ η₂ := le_trans (min_le_left _ _) (min_le_right _ _)
    exact ⟨by linarith [hg'.1], by linarith [hg'.2]⟩
  have hYB_mem_ε : ∀ g' ∈ Ioo (g1 p - η) (g1 p + η), Y_branch g' ∈ Ioo (-ε) ε := fun g' hg' ↦
    hδ_Y_ball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have : η ≤ δ_Y := min_le_right _ _
      exact ⟨by linarith [hg'.1], by linarith [hg'.2]⟩)
  have heq_of_fB : ∀ g' Y, Y ≠ 1 → f_B (g', Y) = 0 →
      IsEquilibrium (p.withGrazing g') (centerGraphB p g' Y + xB (p.withGrazing g'), Y) := by
    intro g' Y hy1 hfB0
    rw [isEquilibrium_iff, Prod.ext_iff]
    refine ⟨?_, hfB0⟩
    simpa [centeredFieldB_apply] using centeredFieldB_fst_centerGraphB p h.γ_pos.ne' g' hy1
  refine ⟨ε, hε_pos, η, hη_pos, ?_, ?_, ?_⟩
  · refine ⟨g_branch, hgB_c.mono hε_sub₁, hgB0, ?_, fun Y hY ↦ ⟨fun hY0 hg_eq ↦ ?_,
      heq_of_fB (g_branch Y) Y (hε_lt1 Y hY) (hgB_zero Y (hε_sub₁ hY))⟩⟩
    · rw [hd_gB]
      exact div_ne_zero (neg_ne_zero.mpr huu) (mul_ne_zero two_ne_zero htrans)
    · have hds_zero : Bifurcation.dividedSlope f_B (g1 p, Y) = 0 :=
        (hgB_ds_iff (g1 p) ⟨by linarith, by linarith⟩ Y (hε_sub₁ hY)).mpr hg_eq.symm
      have hfac := sub_smul_dslope (fun u ↦ Bifurcation.dividedSlope f_B (g1 p, u)) 0 Y
      rw [Bifurcation.dividedSlope_zero_right, hdu0, sub_zero, sub_zero, smul_eq_mul] at hfac
      have hslope_ne : dslope (fun u ↦ Bifurcation.dividedSlope f_B (g1 p, u)) 0 Y ≠ 0 :=
        hds_ball (by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          have : ε ≤ δ_s := min_le_right _ _
          exact ⟨by linarith [hY.1], by linarith [hY.2]⟩)
      exact mul_ne_zero hY0 hslope_ne (hfac.trans hds_zero)
  · refine ⟨Y_branch, hYB_c.mono hη_sub₂, hYB0, hd_YB_ne, fun g' hg' ↦ ?_⟩
    have hYC_ε := hYB_mem_ε g' hg'
    exact ⟨hYC_ε, hYB_ne g' (hη_sub₂ hg'),
      heq_of_fB g' (Y_branch g') (hε_lt1 _ hYC_ε) (hYB_zero g' (hη_sub₂ hg')),
      hYB_stab g' (hη_sub₂ hg')⟩
  · intro g' hg'
    exact ⟨(thm_stabB h hg').1, (thm_stabB h hg').2.1⟩

/-- **Remark 5.2**: When `δ = k ∈ ℕ`, the centered vector field around `B(g')` is `C^∞`-smooth on
the open neighborhood `{q : ℝ × ℝ | q.2 ≠ 1}` of `(0, 0)` (including `Y < 0`), and when `k ≥ 2`,
the nondegeneracy condition Eq. (5.4) is independent of the crowding coefficient `d`. -/
theorem rem_transcritB_smooth_and_d_indep (p : ModelParams) {k : ℕ} (hδ : p.δ = (k : ℝ))
    (g' : ℝ) :
    ContDiffOn ℝ ∞ (centeredFieldB p g') {q : ℝ × ℝ | q.2 ≠ 1} ∧
      (2 ≤ k → ∀ d' : ℝ, nondegTranscritB { p with d := d' } k ↔ nondegTranscritB p k) := by
  refine ⟨?_, fun hk2 d' ↦ ?_⟩
  · rw [contDiffOn_infty]
    intro n q hq
    have hshift : ContDiff ℝ n (fun r : ℝ × ℝ ↦ (r.1 + xB (p.withGrazing g'), r.2)) :=
      (contDiff_fst.add contDiff_const).prodMk contDiff_snd
    exact ((contDiffAt_planarField_of_nat_order n (p.withGrazing g') hδ hq).comp q
      hshift.contDiffAt).contDiffWithinAt
  · have hk1 : k ≠ 1 := by omega
    simp [nondegTranscritB_iff, g1_apply, hk1]

/-! ### 2. Transcritical Bifurcation at `C` (Theorem 5.3, Eq. (5.5)) -/

/-- Nondegeneracy condition Eq. (5.5) for the transcritical bifurcation at `C`. -/
@[expose]
def nondegTranscritC (p : ModelParams) : Prop :=
  g0 p ≠ (1 - yC p) ^ 2 *
    (p.a - p.γ + p.γ * (p.b + p.δ * p.d * (yC p) ^ (p.δ - 1)) / (p.a + p.b))

theorem nondegTranscritC_def (p : ModelParams) :
    nondegTranscritC p =
      (g0 p ≠ (1 - yC p) ^ 2 *
        (p.a - p.γ + p.γ * (p.b + p.δ * p.d * (yC p) ^ (p.δ - 1)) / (p.a + p.b))) :=
  rfl

@[simp]
theorem nondegTranscritC_iff {p : ModelParams} :
    nondegTranscritC p ↔
      g0 p ≠ (1 - yC p) ^ 2 *
        (p.a - p.γ + p.γ * (p.b + p.δ * p.d * (yC p) ^ (p.δ - 1)) / (p.a + p.b)) :=
  Iff.rfl

/-- **Remark 5.4**: When `g = g₀`, the macroalgal nullcline `y`-intercept `y_A` coincides with
`y_C`, `L(y_C) = 0`, and the interior nullcline intersection `(K(y_C), y_C)` coincides with
`C = (0, y_C)`. -/
theorem rem_transcritC_coincidence {p : ModelParams} (h : GeneralAssumptions p)
    (hg : p.g = g0 p) :
    yA p = yC p ∧ reducedL p (yC p) = 0 ∧ (coralNullcline p (yC p), yC p) = eqC p := by
  have hyC1 : yC p < 1 := yC_lt_one h
  have h1y : 1 - yC p ≠ 0 := sub_ne_zero.mpr hyC1.ne'
  refine ⟨?_, ?_, ?_⟩
  · have hF0 : macroFactor p 0 (yC p) = 0 := by
      simp only [macroFactor_apply, sub_zero, mul_one, hg, g0_apply]
      field_simp [h1y]
      ring
    exact ((macroFactor_eq_zero_iff h 0 hyC1).mp hF0).symm
  · rw [reducedL_yC h, hg, sub_self, zero_div]
  · rw [coralNullcline_yC_eq_zero h, eqC_def]

/-- Quadratic form `W_Cᵀ D²F(C, g₀)(U_C, U_C)` at `C = (0, y_C)` (`june.tex`, line 842). -/
theorem second_fderiv_planarField_eqC {p : ModelParams} (h : GeneralAssumptions p) :
    let U₁ := -(p.b + p.δ * p.d * (yC p) ^ (p.δ - 1)) / (p.a + p.b)
    let U_C : Fin 2 → ℝ := ![U₁, 1]
    let W_C : Fin 2 → ℝ := ![1, 0]
    W_C 0 * (fderiv ℝ (fderiv ℝ (planarField (p.withGrazing (g0 p)))) (eqC p)
        (U_C 0, U_C 1) (U_C 0, U_C 1)).1 +
      W_C 1 * (fderiv ℝ (fderiv ℝ (planarField (p.withGrazing (g0 p)))) (eqC p)
        (U_C 0, U_C 1) (U_C 0, U_C 1)).2 =
      2 * U₁ * (p.a - p.γ - g0 p / (1 - yC p) ^ 2 - p.γ * U₁) := by
  intro U₁ U_C W_C
  set p₀ := p.withGrazing (g0 p)
  set u : ℝ × ℝ := (U_C 0, U_C 1)
  have hu1 : u.1 = U₁ := rfl
  have hu2 : u.2 = 1 := rfl
  have hyC := yC_mem_Ioo h
  have h1y : 1 - yC p ≠ 0 := sub_ne_zero.mpr hyC.2.ne'
  let g₁ : ℝ × ℝ → ℝ := fun q ↦
    (macroFactor p₀ q.1 q.2 - p.γ * q.1) * u.1 +
      q.1 * (p.a - p.γ - g0 p / (1 - q.2) ^ 2) * u.2
  let g₂ : ℝ × ℝ → ℝ := fun q ↦
    -(p.a + p.b) * q.2 * u.1 +
      (coralFactor p₀ q.1 q.2 - q.2 * (p.b + p.δ * p.d * q.2 ^ (p.δ - 1))) * u.2
  have hf_eq : ∀ᶠ q in 𝓝 (eqC p), fderiv ℝ (planarField p₀) q u = (g₁ q, g₂ q) := by
    filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds hyC.2] with q
      (hq1 : q.2 < 1)
    rw [(hasFDerivAt_planarField (p := p₀) h.δ_pos hq1.ne).fderiv]
    ext <;> simp [ODE.prodMatrixCLM_apply, planarJacobian_def, g₁, g₂, p₀]
  set d₁ := 2 * U₁ * (p.a - p.γ - g0 p / (1 - yC p) ^ 2 - p.γ * U₁)
  have hg₁_deriv : HasDerivAt (fun t : ℝ ↦ g₁ (eqC p + t • u)) d₁ 0 := by
    have hfun : (fun t : ℝ ↦ g₁ (eqC p + t • u)) = fun t : ℝ ↦
        (macroFactor p₀ (t * u.1) (yC p + t * u.2) - p.γ * (t * u.1)) * u.1 +
          (t * u.1) * (p.a - p.γ - g0 p / (1 - (yC p + t * u.2)) ^ 2) * u.2 := by
      ext t
      simp [g₁, eqC_def]
    rw [hfun]
    have hden : HasDerivAt (fun t : ℝ ↦ 1 - (yC p + t * u.2)) (-u.2) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub
        ((hasDerivAt_const (0 : ℝ) (yC p)).fun_add ((hasDerivAt_id (0 : ℝ)).mul_const u.2))
    have hfrac : HasDerivAt (fun t : ℝ ↦ g0 p / (1 - (yC p + t * u.2)))
        (g0 p * u.2 / (1 - yC p) ^ 2) 0 := by
      refine ((hasDerivAt_const (0 : ℝ) (g0 p)).fun_div hden (by simpa using h1y)).congr_deriv ?_
      simp only [zero_mul, add_zero]
      field_simp [h1y]
      ring
    have hF_d : HasDerivAt (fun t : ℝ ↦ macroFactor p₀ (t * u.1) (yC p + t * u.2))
        (-p.γ * u.1 + (p.a - p.γ - g0 p / (1 - yC p) ^ 2) * u.2) 0 := by
      have ha : HasDerivAt
          (fun t : ℝ ↦ p.γ * (1 - t * u.1) - p.n + (p.a - p.γ) * (yC p + t * u.2))
          (-p.γ * u.1 + (p.a - p.γ) * u.2) 0 := by
        refine (((((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub
          ((hasDerivAt_id (0 : ℝ)).mul_const u.1)).const_mul p.γ).sub_const p.n).fun_add
          (((hasDerivAt_const (0 : ℝ) (yC p)).fun_add
            ((hasDerivAt_id (0 : ℝ)).mul_const u.2)).const_mul (p.a - p.γ))).congr_deriv ?_
        ring
      have hmf : (fun t : ℝ ↦ macroFactor p₀ (t * u.1) (yC p + t * u.2)) =
          fun t ↦ p.γ * (1 - t * u.1) - p.n + (p.a - p.γ) * (yC p + t * u.2) -
            g0 p / (1 - (yC p + t * u.2)) := rfl
      rw [hmf]
      refine (ha.fun_sub hfrac).congr_deriv ?_
      ring
    have hterm1 : HasDerivAt
        (fun t : ℝ ↦ (macroFactor p₀ (t * u.1) (yC p + t * u.2) - p.γ * (t * u.1)) * u.1)
        ((-p.γ * u.1 + (p.a - p.γ - g0 p / (1 - yC p) ^ 2) * u.2 - p.γ * u.1) * u.1) 0 := by
      refine ((hF_d.fun_sub (((hasDerivAt_id (0 : ℝ)).mul_const u.1).const_mul p.γ)).mul_const
        u.1).congr_deriv ?_
      ring
    have hterm2_diff : DifferentiableAt ℝ
        (fun t : ℝ ↦ p.a - p.γ - g0 p / (1 - (yC p + t * u.2)) ^ 2) 0 :=
      (differentiableAt_const _).sub ((differentiableAt_const _).div (by fun_prop)
        (pow_ne_zero 2 (by simpa using h1y)))
    have hterm2 : HasDerivAt
        (fun t : ℝ ↦ (t * u.1) * (p.a - p.γ - g0 p / (1 - (yC p + t * u.2)) ^ 2) * u.2)
        (u.1 * (p.a - p.γ - g0 p / (1 - yC p) ^ 2) * u.2) 0 := by
      refine ((((hasDerivAt_id (0 : ℝ)).mul_const u.1).fun_mul
        hterm2_diff.hasDerivAt).mul_const u.2).congr_deriv ?_
      simp
    refine (hterm1.fun_add hterm2).congr_deriv ?_
    dsimp only [d₁]
    rw [hu1, hu2]
    ring
  have hg₂_diff : DifferentiableAt ℝ (fun t : ℝ ↦ g₂ (eqC p + t • u)) 0 := by
    have hfun : (fun t : ℝ ↦ g₂ (eqC p + t • u)) = fun t : ℝ ↦
        -(p.a + p.b) * (yC p + t * u.2) * u.1 +
          (coralFactor p₀ (t * u.1) (yC p + t * u.2) -
            (yC p + t * u.2) * (p.b + p.δ * p.d * (yC p + t * u.2) ^ (p.δ - 1))) * u.2 := by
      ext t
      simp [g₂, eqC_def]
    rw [hfun]
    have hcurve : DifferentiableAt ℝ (fun t : ℝ ↦ yC p + t * u.2) 0 :=
      (differentiableAt_const (yC p)).fun_add (differentiableAt_id.mul_const u.2)
    have hy0_at : yC p + (0 : ℝ) * u.2 ≠ 0 := by simpa using hyC.1.ne'
    have hrpow1 : DifferentiableAt ℝ (fun t : ℝ ↦ (yC p + t * u.2) ^ p.δ) 0 := by
      have h : HasDerivAt (fun y : ℝ ↦ y ^ p.δ) (p.δ * (yC p + (0 : ℝ) * u.2) ^ (p.δ - 1))
          (yC p + (0 : ℝ) * u.2) :=
        Real.hasDerivAt_rpow_const (Or.inl hy0_at)
      exact (h.comp (0 : ℝ) hcurve.hasDerivAt).differentiableAt
    have hrpow2 : DifferentiableAt ℝ (fun t : ℝ ↦ (yC p + t * u.2) ^ (p.δ - 1)) 0 := by
      have h : HasDerivAt (fun y : ℝ ↦ y ^ (p.δ - 1))
          ((p.δ - 1) * (yC p + (0 : ℝ) * u.2) ^ ((p.δ - 1) - 1)) (yC p + (0 : ℝ) * u.2) :=
        Real.hasDerivAt_rpow_const (Or.inl hy0_at)
      exact (h.comp (0 : ℝ) hcurve.hasDerivAt).differentiableAt
    have hcor : DifferentiableAt ℝ
        (fun t : ℝ ↦ coralFactor p₀ (t * u.1) (yC p + t * u.2)) 0 := by
      have hlin : DifferentiableAt ℝ
          (fun t : ℝ ↦ p.b - p.m₀ - (p.a + p.b) * (t * u.1) -
            p.b * (yC p + t * u.2)) 0 := by fun_prop
      exact hlin.fun_sub (hrpow1.const_mul p.d)
    exact ((hcurve.const_mul (-(p.a + p.b))).mul_const u.1).fun_add
      ((hcor.fun_sub (hcurve.fun_mul
        ((differentiableAt_const _).fun_add (hrpow2.const_mul (p.δ * p.d))))).mul_const u.2)
  have h2 := second_fderiv_prod_apply
    (by rw [eqC_def]; exact contDiffAt_planarField_of_pos p₀ hyC.1.ne' hyC.2.ne)
    hf_eq hg₁_deriv hg₂_diff.hasDerivAt
  change W_C 0 * (fderiv ℝ (fderiv ℝ (planarField p₀)) (eqC p) u u).1 +
      W_C 1 * (fderiv ℝ (fderiv ℝ (planarField p₀)) (eqC p) u u).2 = d₁
  rw [h2]
  simp [W_C]

/-- **Theorem 5.3 (Sotomayor verification)**: Under `(GA)` and
nondegeneracy Eq. (5.5), for every `δ > 0` the planar vector field satisfies Sotomayor's
transcritical bifurcation conditions Eq. (5.2) at `C = (0, y_C)` and `g = g₀`. -/
theorem isSotomayorTranscritical_eqC {p : ModelParams} (h : GeneralAssumptions p)
    (hnd : nondegTranscritC p) :
    let U₁ := -(p.b + p.δ * p.d * (yC p) ^ (p.δ - 1)) / (p.a + p.b)
    let U_C : Fin 2 → ℝ := ![U₁, 1]
    let W_C : Fin 2 → ℝ := ![1, 0]
    IsSotomayorTranscritical (fun g' X ↦ planarField (p.withGrazing g') X)
      (g0 p) (eqC p) U_C W_C := by
  intro U₁ U_C W_C
  have hyC := yC_mem_Ioo h
  have h1y : 1 - yC p ≠ 0 := sub_ne_zero.mpr hyC.2.ne'
  have hord := thresholds_ordering h
  have hp₀ : GeneralAssumptions (p.withGrazing (g0 p)) :=
    h.withGrazing hord.1 (by linarith [hord.2.1, hord.2.2])
  have hyC_g0 : yC (p.withGrazing (g0 p)) = yC p :=
    yC_withGrazing h hord.1 (by linarith [hord.2.1, hord.2.2])
  have heqC_g0 : IsEquilibrium (p.withGrazing (g0 p)) (eqC p) := by
    have h1 := isEquilibrium_eqC hp₀
    rwa [eqC_def, hyC_g0, ← eqC_def] at h1
  have hU₁_neg : U₁ < 0 := by
    dsimp only [U₁]
    apply div_neg_of_neg_of_pos _ h.a_add_b_pos
    have hpow : 0 < (yC p) ^ (p.δ - 1) := Real.rpow_pos_of_pos hyC.1 _
    have hterm : 0 < p.δ * p.d * (yC p) ^ (p.δ - 1) := mul_pos (mul_pos h.δ_pos h.d_pos) hpow
    linarith [h.b_pos]
  rw [isSotomayorTranscritical_iff]
  refine ⟨by rw [eqC_def]; exact contDiffAt_uncurry_planarField_of_pos p hyC.1.ne' hyC.2.ne,
    heqC_g0, ?_, ?_, ?_, ?_⟩
  · -- Simple zero eigenpair of `D_X F(C, g₀)`
    set μ₂ := -(p.b * yC p + p.δ * p.d * (yC p) ^ p.δ)
    have hμ₂_neg : μ₂ < 0 := by
      dsimp only [μ₂]
      have hpow : 0 < (yC p) ^ p.δ := Real.rpow_pos_of_pos hyC.1 _
      have hterm : 0 < p.δ * p.d * (yC p) ^ p.δ := mul_pos (mul_pos h.δ_pos h.d_pos) hpow
      have hterm1 : 0 < p.b * yC p := mul_pos h.b_pos hyC.1
      linarith
    have hrpow : yC p * (yC p) ^ (p.δ - 1) = (yC p) ^ p.δ := by
      rw [Real.rpow_sub_one hyC.1.ne' p.δ]
      field_simp [hyC.1.ne']
    have hJ_eq :
        spatialJacobian2x2 (fun g' X ↦ planarField (p.withGrazing g') X) (g0 p) (eqC p) =
          !![0, 0; -(p.a + p.b) * yC p, μ₂] := by
      have hJ := planarJacobian_eqC hp₀
      rw [hyC_g0, g0_withGrazing h hord.1 (by linarith [hord.2.1, hord.2.2])] at hJ
      rw [eqC_def, spatialJacobian2x2_eq_of_hasFDerivAt
        (hasFDerivAt_planarField (p := p.withGrazing (g0 p)) h.δ_pos hyC.2.ne), hJ]
      have h00 : (g0 p - (p.withGrazing (g0 p)).g) / (1 - yC p) = 0 := by simp
      have h10 : -((p.withGrazing (g0 p)).a + (p.withGrazing (g0 p)).b) * yC p =
          -(p.a + p.b) * yC p := rfl
      have h11 : -((p.withGrazing (g0 p)).b * yC p +
          (p.withGrazing (g0 p)).δ * (p.withGrazing (g0 p)).d *
            yC p ^ (p.withGrazing (g0 p)).δ) = μ₂ := rfl
      rw [h00, h10, h11]
    rw [isSimpleZeroEigenpair2x2_iff, hJ_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, U_C, Pi.zero_apply]
        dsimp only [U₁, μ₂]
        have hrpow' : yC p ^ (-1 + p.δ) * yC p = yC p ^ p.δ := by
          rw [show (-1 + p.δ : ℝ) = p.δ - 1 by ring, mul_comm]
          exact hrpow
        rw [← hrpow']
        field_simp [h.a_add_b_pos.ne']
        ring
    · ext j
      fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, W_C]
    · simp only [dotProduct, Fin.sum_univ_two, W_C, U_C, Matrix.cons_val_zero,
        Matrix.cons_val_one, one_mul, zero_mul, add_zero]
      exact hU₁_neg.ne
    · simp [Matrix.det_fin_two]
    · simpa [Matrix.trace_fin_two] using hμ₂_neg.ne
  · -- `W_Cᵀ F_g(C, g₀) = 0`
    have hzero_fun : (fun g' ↦ planarField (p.withGrazing g') (eqC p)) = fun _ ↦ (0 : ℝ × ℝ) := by
      ext g'
      · simp [eqC_def, planarField_apply]
      · have hspec := yC_spec h
        simp only [coralSlopeAux_apply] at hspec
        change ((0 : ℝ), yC p).2 * coralFactor (p.withGrazing g') ((0 : ℝ), yC p).1
          ((0 : ℝ), yC p).2 = 0
        rw [coralFactor_apply]
        simp only [ModelParams.withGrazing_b, ModelParams.withGrazing_m₀,
          ModelParams.withGrazing_a, ModelParams.withGrazing_d, ModelParams.withGrazing_δ]
        have hcor : p.b - p.m₀ - (p.a + p.b) * 0 - p.b * yC p - p.d * (yC p) ^ p.δ = 0 := by
          linarith
        rw [hcor, mul_zero]
    rw [hzero_fun, deriv_const']
    simp
  · -- `W_Cᵀ (D F_g(C, g₀) U_C) = -U₁ / (1 - y_C) ≠ 0`
    let p₁ : ℝ × ℝ → ℝ := fun q ↦ -q.1 / (1 - q.2)
    let p₂ : ℝ × ℝ → ℝ := fun _ ↦ 0
    have hFg : ∀ᶠ q in 𝓝 (eqC p),
        HasDerivAt (fun g' ↦ planarField (p.withGrazing g') q) (p₁ q, p₂ q) (g0 p) := by
      filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds hyC.2] with q
        (hq1 : q.2 < 1)
      have h1_d : HasDerivAt (fun g' : ℝ ↦ q.1 * macroFactor (p.withGrazing g') q.1 q.2)
          (p₁ q) (g0 p) := by
        have hfun : (fun g' : ℝ ↦ q.1 * macroFactor (p.withGrazing g') q.1 q.2) =
            fun g' ↦ q.1 * (p.γ * (1 - q.1) - p.n + (p.a - p.γ) * q.2) +
              (-q.1 / (1 - q.2)) * g' := by
          ext g'
          simp only [macroFactor_apply, ModelParams.withGrazing_γ, ModelParams.withGrazing_n,
            ModelParams.withGrazing_a, ModelParams.withGrazing_g]
          ring
        rw [hfun]
        simpa [p₁] using (hasDerivAt_const (g0 p)
          (q.1 * (p.γ * (1 - q.1) - p.n + (p.a - p.γ) * q.2))).fun_add
          ((hasDerivAt_id (g0 p)).const_mul (-q.1 / (1 - q.2)))
      have h2_d : HasDerivAt (fun g' : ℝ ↦ q.2 * coralFactor (p.withGrazing g') q.1 q.2)
          (p₂ q) (g0 p) := by
        simpa [p₂, coralFactor_apply] using
          hasDerivAt_const (g0 p) (q.2 * coralFactor p q.1 q.2)
      exact h1_d.prodMk h2_d
    have hnum : HasFDerivAt (fun q : ℝ × ℝ ↦ -q.1) (-ContinuousLinearMap.fst ℝ ℝ ℝ) (eqC p) :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.neg
    have hden : HasFDerivAt (fun q : ℝ × ℝ ↦ 1 - q.2) (-ContinuousLinearMap.snd ℝ ℝ ℝ) (eqC p) := by
      simpa using (hasFDerivAt_const (1 : ℝ) (eqC p)).fun_sub
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
    have h1y_at : 1 - (eqC p).2 ≠ 0 := by simpa [eqC_def] using h1y
    have hinv : HasFDerivAt (fun q : ℝ × ℝ ↦ (1 - q.2)⁻¹)
        (((1 - (eqC p).2) ^ 2)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ) (eqC p) := by
      have h1 := (hasFDerivAt_inv h1y_at).comp (eqC p) hden
      refine h1.congr_fderiv ?_
      refine ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_
      simp only [ContinuousLinearMap.comp_apply, smul_apply, neg_apply,
        ContinuousLinearMap.coe_snd', smul_eq_mul, ContinuousLinearMap.toSpanSingleton_apply]
      ring
    have hprod := hnum.fun_mul hinv
    have hfun : p₁ = fun q : ℝ × ℝ ↦ -q.1 * (1 - q.2)⁻¹ := funext fun q ↦ div_eq_mul_inv _ _
    have hp₁_diff : DifferentiableAt ℝ p₁ (eqC p) := by
      rw [hfun]
      exact hprod.differentiableAt
    have hp₁_val : fderiv ℝ p₁ (eqC p) (U_C 0, U_C 1) = -U₁ / (1 - yC p) := by
      rw [hfun, hprod.fderiv]
      simp only [eqC_def, U_C, Matrix.cons_val_zero, Matrix.cons_val_one,
        add_apply, smul_apply, neg_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul]
      field_simp [h1y]
      ring
    have hp₂_fderiv : HasFDerivAt p₂ (0 : ℝ × ℝ →L[ℝ] ℝ) (eqC p) :=
      hasFDerivAt_const (E := ℝ × ℝ) (0 : ℝ) (eqC p)
    rw [fderiv_deriv_param_apply hFg hp₁_diff.hasFDerivAt hp₂_fderiv, hp₁_val]
    simp only [W_C, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul, add_zero]
    exact div_ne_zero (neg_ne_zero.mpr hU₁_neg.ne) h1y
  · -- `W_Cᵀ D²F(C, g₀)(U_C, U_C) ≠ 0`
    have h2 := second_fderiv_planarField_eqC h
    dsimp only at h2
    rw [h2]
    intro hzero
    rw [nondegTranscritC_iff] at hnd
    apply hnd
    rcases mul_eq_zero.mp hzero with h2u | hfac
    · exact False.elim (mul_ne_zero two_ne_zero hU₁_neg.ne h2u)
    · have hg0_eq : g0 p / (1 - yC p) ^ 2 = p.a - p.γ - p.γ * U₁ := by linarith
      rw [div_eq_iff (pow_ne_zero 2 h1y)] at hg0_eq
      dsimp only [U₁] at hg0_eq
      rw [hg0_eq]
      ring

/-- Exact macroalgal nullcline graph `x = X_C(g', Y)` solving
`(planarField (p.withGrazing g') (centerGraphC p g' Y, Y + yC p)).1 = 0` near `(g₀, 0)`. -/
@[expose]
def centerGraphC (p : ModelParams) (g' Y : ℝ) : ℝ :=
  1 - (p.n + g' / (1 - (Y + yC p)) - (p.a - p.γ) * (Y + yC p)) / p.γ

theorem centerGraphC_def (p : ModelParams) (g' Y : ℝ) :
    centerGraphC p g' Y =
      1 - (p.n + g' / (1 - (Y + yC p)) - (p.a - p.γ) * (Y + yC p)) / p.γ :=
  rfl

theorem centerGraphC_apply (p : ModelParams) (g' Y : ℝ) :
    centerGraphC p g' Y =
      1 - (p.n + g' / (1 - (Y + yC p)) - (p.a - p.γ) * (Y + yC p)) / p.γ :=
  rfl

private theorem planarField_fst_centerGraphC (p : ModelParams) (hγ : p.γ ≠ 0) (g' : ℝ) {Y : ℝ}
    (hy1 : Y + yC p ≠ 1) :
    (planarField (p.withGrazing g') (centerGraphC p g' Y, Y + yC p)).1 = 0 := by
  have h1y : 1 - (Y + yC p) ≠ 0 := sub_ne_zero.mpr hy1.symm
  simp only [planarField_apply, macroFactor_apply, centerGraphC_apply,
    ModelParams.withGrazing_γ, ModelParams.withGrazing_n, ModelParams.withGrazing_a,
    ModelParams.withGrazing_g]
  refine mul_eq_zero_of_right _ ?_
  field_simp [hγ, h1y]
  ring

/-- **Theorem 5.3 (center-manifold branch and stability exchange)**:
Under `(GA)` and nondegeneracy Eq. (5.5), for every `δ > 0`, applying
`Bifurcation.exists_transcritical_branch` to the center-manifold reduced equation
`f_C(g', Y) = Y · G(X_C(g', Y), Y + y_C)` at `(g₀, 0)` yields a nontrivial smooth interior
equilibrium branch crossing `C = (0, y_C)` transversely at `g = g₀`, accompanied by the stability
exchange of `C` across `g₀`. -/
theorem thm_transcritC {p : ModelParams} (h : GeneralAssumptions p)
    (hnd : nondegTranscritC p) :
    let f_C : ℝ × ℝ → ℝ := fun q ↦
      q.2 * coralFactor (p.withGrazing q.1) (centerGraphC p q.1 q.2) (q.2 + yC p)
    ∃ ε > (0 : ℝ), ∃ η > (0 : ℝ),
      (∃ g_branch : ℝ → ℝ, ContDiffOn ℝ 1 g_branch (Ioo (-ε) ε) ∧
        g_branch 0 = g0 p ∧ deriv g_branch 0 ≠ 0 ∧
        ∀ Y ∈ Ioo (-ε) ε,
          (Y ≠ 0 → g_branch Y ≠ g0 p) ∧
          IsEquilibrium (p.withGrazing (g_branch Y))
            (centerGraphC p (g_branch Y) Y, Y + yC p)) ∧
      (∃ Y_branch : ℝ → ℝ, ContDiffOn ℝ 1 Y_branch (Ioo (g0 p - η) (g0 p + η)) ∧
        Y_branch (g0 p) = 0 ∧ deriv Y_branch (g0 p) ≠ 0 ∧
        ∀ g' ∈ Ioo (g0 p - η) (g0 p + η),
          Y_branch g' ∈ Ioo (-ε) ε ∧
          (g' ≠ g0 p → Y_branch g' ≠ 0) ∧
          IsEquilibrium (p.withGrazing g')
            (centerGraphC p g' (Y_branch g'), Y_branch g' + yC p) ∧
          (g' ≠ g0 p →
            deriv (fun Y ↦ f_C (g', Y)) 0 * deriv (fun Y ↦ f_C (g', Y)) (Y_branch g') < 0)) ∧
      (∀ g' ∈ Ioo (0 : ℝ) (p.γ - p.n),
        (g0 p < g' →
          IsStableNode (p.withGrazing g') (eqC (p.withGrazing g')) ∧
            ODE.IsLocallyAsymptoticallyStable
              (planarField (p.withGrazing g')) (eqC (p.withGrazing g'))) ∧
        (g' < g0 p →
          IsSaddle (p.withGrazing g') (eqC (p.withGrazing g')) ∧
            ¬ ODE.IsLyapunovStable
              (planarField (p.withGrazing g')) (eqC (p.withGrazing g')))) := by
  intro f_C
  have hyC := yC_mem_Ioo h
  have h1y : 1 - yC p ≠ 0 := sub_ne_zero.mpr hyC.2.ne'
  let Ω : Set (ℝ × ℝ) := {q : ℝ × ℝ | -yC p < q.2 ∧ q.2 < 1 - yC p}
  have hΩ : IsOpen Ω :=
    (isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const)
  have hmem : (g0 p, (0 : ℝ)) ∈ Ω := ⟨neg_lt_zero.mpr hyC.1, sub_pos.mpr hyC.2⟩
  let H : ℝ × ℝ → ℝ := fun q ↦
    coralFactor (p.withGrazing q.1) (centerGraphC p q.1 q.2) (q.2 + yC p)
  have hf_eq_H : ∀ q : ℝ × ℝ, f_C q = q.2 * H q := fun _ ↦ rfl
  have hH_c : ContDiffOn ℝ 2 H Ω := by
    have hden_ne : ∀ q ∈ Ω, 1 - (q.2 + yC p) ≠ 0 := fun q hq ↦ by
      linarith [hq.2]
    have hy_pos : ∀ q ∈ Ω, q.2 + yC p ≠ 0 := fun q hq ↦ by
      linarith [hq.1]
    have hcg : ContDiffOn ℝ 2 (fun q : ℝ × ℝ ↦ centerGraphC p q.1 q.2) Ω := by
      have hfrac : ContDiffOn ℝ 2 (fun q : ℝ × ℝ ↦ q.1 / (1 - (q.2 + yC p))) Ω :=
        contDiff_fst.contDiffOn.div
          (contDiff_const.sub (contDiff_snd.add contDiff_const)).contDiffOn hden_ne
      have hlin : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ (p.a - p.γ) * (q.2 + yC p)) :=
        contDiff_const.mul (contDiff_snd.add contDiff_const)
      exact contDiffOn_const.sub (((contDiffOn_const.add hfrac).sub hlin.contDiffOn).div_const p.γ)
    have hrpow : ContDiffOn ℝ 2 (fun q : ℝ × ℝ ↦ (q.2 + yC p) ^ p.δ) Ω := by
      intro q hq
      exact ((Real.contDiffAt_rpow_const (Or.inl (hy_pos q hq))).comp q
        (contDiff_snd.add contDiff_const).contDiffAt).contDiffWithinAt
    have hfun : H = fun q ↦ p.b - p.m₀ - (p.a + p.b) * centerGraphC p q.1 q.2 -
        p.b * (q.2 + yC p) - p.d * (q.2 + yC p) ^ p.δ := by
      ext q
      simp [H, coralFactor_apply]
    rw [hfun]
    exact ((contDiffOn_const.sub (contDiffOn_const.mul hcg)).sub
      ((contDiff_const.mul (contDiff_snd.add contDiff_const)).contDiffOn)).sub
      (contDiffOn_const.mul hrpow)
  have hf_c : ContDiffOn ℝ ((1 : ℕ∞) + 1 : ℕ∞) f_C Ω := by
    have hfun : f_C = fun q ↦ q.2 * H q := funext hf_eq_H
    rw [hfun]
    exact contDiff_snd.contDiffOn.mul hH_c
  have hf0 : ∀ g', (g', (0 : ℝ)) ∈ Ω → f_C (g', 0) = 0 := fun g' _ ↦ by
    simp [f_C]
  have hH_zero : ∀ g', H (g', 0) = (p.a + p.b) / (p.γ * (1 - yC p)) * (g' - g0 p) := by
    intro g'
    have hspec := yC_spec h
    simp only [coralSlopeAux_apply] at hspec
    simp only [H, coralFactor_apply, centerGraphC_apply, g0_apply, zero_add,
      ModelParams.withGrazing_b, ModelParams.withGrazing_m₀, ModelParams.withGrazing_a,
      ModelParams.withGrazing_d, ModelParams.withGrazing_δ]
    have hbm : p.b - p.m₀ - p.b * yC p - p.d * yC p ^ p.δ = 0 := by linarith
    calc p.b - p.m₀ -
            (p.a + p.b) * (1 - (p.n + g' / (1 - yC p) - (p.a - p.γ) * yC p) / p.γ) -
            p.b * yC p - p.d * yC p ^ p.δ
        = -(p.a + p.b) * (1 - (p.n + g' / (1 - yC p) - (p.a - p.γ) * yC p) / p.γ) := by
          linarith
      _ = (p.a + p.b) / (p.γ * (1 - yC p)) *
            (g' - (1 - yC p) * (p.γ - p.n + (p.a - p.γ) * yC p)) := by
          field_simp [h.γ_pos.ne', h1y]
          ring
  have hdY_fC : ∀ g', deriv (fun Y ↦ f_C (g', Y)) 0 =
      (p.a + p.b) / (p.γ * (1 - yC p)) * (g' - g0 p) := by
    intro g'
    have hg'_mem : (g', (0 : ℝ)) ∈ Ω := ⟨neg_lt_zero.mpr hyC.1, sub_pos.mpr hyC.2⟩
    have hH_slice : DifferentiableAt ℝ (fun Y ↦ H (g', Y)) 0 :=
      ((hH_c.contDiffAt (hΩ.mem_nhds hg'_mem)).differentiableAt
        (by norm_num)).comp (0 : ℝ) ((differentiableAt_const g').prodMk differentiableAt_id)
    have hmul :
        HasDerivAt (fun Y ↦ Y * H (g', Y)) (1 * H (g', 0) + 0 * deriv (fun Y ↦ H (g', Y)) 0) 0 :=
      (hasDerivAt_id (0 : ℝ)).fun_mul hH_slice.hasDerivAt
    have hfun : (fun Y ↦ f_C (g', Y)) = fun Y ↦ Y * H (g', Y) := funext fun Y ↦ hf_eq_H (g', Y)
    rw [hfun, hmul.deriv, one_mul, zero_mul, add_zero, hH_zero]
  have hdu0 : deriv (fun Y ↦ f_C (g0 p, Y)) 0 = 0 := by
    rw [hdY_fC (g0 p), sub_self, mul_zero]
  have htrans : deriv (fun g' ↦ deriv (fun Y ↦ f_C (g', Y)) 0) (g0 p) ≠ 0 := by
    have hfun : (fun g' ↦ deriv (fun Y ↦ f_C (g', Y)) 0) =
        fun g' ↦ (p.a + p.b) / (p.γ * (1 - yC p)) * (g' - g0 p) := funext hdY_fC
    rw [hfun]
    have hd :
        HasDerivAt (fun g' : ℝ ↦ (p.a + p.b) / (p.γ * (1 - yC p)) * (g' - g0 p))
          ((p.a + p.b) / (p.γ * (1 - yC p))) (g0 p) := by
      simpa using ((hasDerivAt_id (g0 p)).sub_const (g0 p)).const_mul
        ((p.a + p.b) / (p.γ * (1 - yC p)))
    rw [hd.deriv]
    exact (div_pos h.a_add_b_pos (mul_pos h.γ_pos (sub_pos.mpr hyC.2))).ne'
  have huu : deriv (deriv (fun Y ↦ f_C (g0 p, Y))) 0 ≠ 0 := by
    have hH_slice_c2 : ContDiffAt ℝ 2 (fun Y ↦ H (g0 p, Y)) 0 :=
      (hH_c.contDiffAt (hΩ.mem_nhds hmem)).comp (0 : ℝ) (contDiffAt_const.prodMk contDiffAt_id)
    have hev_d : deriv (fun Y ↦ f_C (g0 p, Y)) =ᶠ[𝓝 (0 : ℝ)]
        fun Y ↦ H (g0 p, Y) + Y * deriv (fun t ↦ H (g0 p, t)) Y := by
      filter_upwards [(hH_slice_c2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).eventually
        (by simp)] with Y hY
      have hdiff : DifferentiableAt ℝ (fun t ↦ H (g0 p, t)) Y := hY.differentiableAt one_ne_zero
      have hidY : HasDerivAt (fun t : ℝ ↦ t) 1 Y := hasDerivAt_id Y
      have hm := (hidY.fun_mul hdiff.hasDerivAt).congr_deriv
        (show 1 * H (g0 p, Y) + Y * deriv (fun t ↦ H (g0 p, t)) Y =
            H (g0 p, Y) + Y * deriv (fun t ↦ H (g0 p, t)) Y by ring)
      have hfun : (fun t ↦ f_C (g0 p, t)) = fun t ↦ t * H (g0 p, t) :=
        funext fun t ↦ hf_eq_H (g0 p, t)
      rw [hfun]
      exact hm.deriv
    rw [hev_d.deriv_eq]
    have hH1 : ContDiffAt ℝ 1 (deriv (fun t ↦ H (g0 p, t))) 0 :=
      (hH_slice_c2.fderiv_right (m := 1) (by norm_num)).clm_apply (contDiffAt_const (c := (1 : ℝ)))
    have hH1_diff : DifferentiableAt ℝ (deriv (fun t ↦ H (g0 p, t))) 0 :=
      hH1.differentiableAt one_ne_zero
    have hH0_diff : DifferentiableAt ℝ (fun t ↦ H (g0 p, t)) 0 :=
      (hH_slice_c2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableAt one_ne_zero
    have hid0 : HasDerivAt (fun Y : ℝ ↦ Y) 1 0 := hasDerivAt_id (0 : ℝ)
    have hd_sum :=
      (hH0_diff.hasDerivAt.fun_add (hid0.fun_mul hH1_diff.hasDerivAt)).congr_deriv
        (show deriv (fun t ↦ H (g0 p, t)) 0 +
            (1 * deriv (fun t ↦ H (g0 p, t)) 0 + 0 * deriv (deriv (fun t ↦ H (g0 p, t))) 0) =
            2 * deriv (fun t ↦ H (g0 p, t)) 0 by ring)
    rw [hd_sum.deriv]
    refine mul_ne_zero two_ne_zero ?_
    have hden_d : HasDerivAt (fun Y : ℝ ↦ 1 - (Y + yC p)) (-1) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub
        ((hasDerivAt_id (0 : ℝ)).add_const (yC p))
    have hfrac_d : HasDerivAt (fun Y : ℝ ↦ g0 p / (1 - (Y + yC p)))
        (g0 p / (1 - yC p) ^ 2) 0 := by
      refine ((hasDerivAt_const (0 : ℝ) (g0 p)).fun_div hden_d (by simpa using h1y)).congr_deriv ?_
      simp only [zero_add]
      field_simp [h1y]
      ring
    have hcg_d : HasDerivAt (centerGraphC p (g0 p))
        ((p.a - p.γ - g0 p / (1 - yC p) ^ 2) / p.γ) 0 := by
      have hfun : centerGraphC p (g0 p) =
          fun Y ↦ 1 - (p.n + g0 p / (1 - (Y + yC p)) - (p.a - p.γ) * (Y + yC p)) / p.γ :=
        funext (centerGraphC_apply p (g0 p))
      rw [hfun]
      refine ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub
        ((((hasDerivAt_const (0 : ℝ) p.n).fun_add hfrac_d).fun_sub
          (((hasDerivAt_id (0 : ℝ)).add_const (yC p)).const_mul (p.a - p.γ))).div_const
          p.γ)).congr_deriv ?_
      ring
    have hrpow_d : HasDerivAt (fun Y : ℝ ↦ (Y + yC p) ^ p.δ)
        (p.δ * (yC p) ^ (p.δ - 1)) 0 := by
      have hbase : HasDerivAt (fun Y : ℝ ↦ Y + yC p) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).add_const (yC p)
      simpa [Function.comp_def] using
        (Real.hasDerivAt_rpow_const (Or.inl (by simpa using hyC.1.ne'))).comp (0 : ℝ) hbase
    have hH_d : HasDerivAt (fun Y ↦ H (g0 p, Y))
        (-(p.a + p.b) * ((p.a - p.γ - g0 p / (1 - yC p) ^ 2) / p.γ) -
          p.b - p.d * (p.δ * (yC p) ^ (p.δ - 1))) 0 := by
      have hfun : (fun Y ↦ H (g0 p, Y)) = fun Y ↦
          p.b - p.m₀ - (p.a + p.b) * centerGraphC p (g0 p) Y -
            p.b * (Y + yC p) - p.d * (Y + yC p) ^ p.δ := by
        ext Y
        simp [H, coralFactor_apply]
      rw [hfun]
      refine ((((hasDerivAt_const (0 : ℝ) (p.b - p.m₀)).fun_sub
        (hcg_d.const_mul (p.a + p.b))).fun_sub
        (((hasDerivAt_id (0 : ℝ)).add_const (yC p)).const_mul p.b)).fun_sub
        (hrpow_d.const_mul p.d)).congr_deriv ?_
      ring
    rw [hH_d.deriv]
    intro hzero
    rw [nondegTranscritC_iff] at hnd
    apply hnd
    have hlin : -(p.a + p.b) * ((p.a - p.γ - g0 p / (1 - yC p) ^ 2) / p.γ) -
        p.b - p.d * (p.δ * (yC p) ^ (p.δ - 1)) = 0 := by linarith
    field_simp [h.a_add_b_pos.ne', h.γ_pos.ne', h1y] at hlin ⊢
    linarith
  obtain ⟨ε₁, hε₁, η₁, hη₁, -, g_branch, hgC_c, hgC0, -, hgC_zero, hgC_ds_iff, -, hd_gC⟩ :=
    Bifurcation.exists_secondary_branch_of_dividedSlope hΩ hmem le_rfl hf_c hf0 hdu0 htrans
  obtain ⟨ε₂, hε₂, η₂, hη₂, -, Y_branch, hYC_c, hYC0, -, hYC_ne, hYC_zero, -,
      hd_YC, hd_YC_ne, -, -, hYC_stab⟩ :=
    Bifurcation.exists_transcritical_branch hΩ hmem le_rfl hf_c hf0 hdu0 htrans huu
  obtain ⟨δ₁, hδ₁, δ₂, hδ₂, -, hds_c, -⟩ :=
    Bifurcation.exists_rect_contDiffOn_dividedSlope (k := 1) hΩ hmem hf_c hf0
  have hds_diff : DifferentiableAt ℝ (fun Y ↦ Bifurcation.dividedSlope f_C (g0 p, Y)) 0 :=
    ((hds_c.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds
      ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩)).differentiableAt
        one_ne_zero).comp (0 : ℝ) ((differentiableAt_const _).prodMk differentiableAt_id)
  have hds_d0 : dslope (fun Y ↦ Bifurcation.dividedSlope f_C (g0 p, Y)) 0 0 ≠ 0 := by
    rw [dslope_same, Bifurcation.deriv_dividedSlope_snd_zero hΩ hf_c hmem, smul_eq_mul]
    exact mul_ne_zero (by norm_num) huu
  obtain ⟨δ_s, hδ_s, hds_ball⟩ := Metric.mem_nhds_iff.mp
    ((continuousAt_dslope_same.mpr hds_diff).eventually (isOpen_ne.mem_nhds hds_d0))
  set ε := min (min (min ε₁ ε₂) (min (yC p / 2) ((1 - yC p) / 2))) δ_s
  have hε_pos : 0 < ε := lt_min (lt_min (lt_min hε₁ hε₂)
    (lt_min (half_pos hyC.1) (half_pos (sub_pos.mpr hyC.2)))) hδ_s
  have hε_yC : ∀ Y ∈ Ioo (-ε) ε, 0 < Y + yC p ∧ Y + yC p < 1 := by
    intro Y hY
    have h1 : ε ≤ yC p / 2 :=
      le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    have h2 : ε ≤ (1 - yC p) / 2 :=
      le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    exact ⟨by linarith [hY.1], by linarith [hY.2]⟩
  have hε_sub₁ : Ioo (-ε) ε ⊆ Ioo (-ε₁) ε₁ := fun Y hY ↦ by
    have : ε ≤ ε₁ := le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
    exact ⟨by linarith [hY.1], by linarith [hY.2]⟩
  have hε_sub₂ : Ioo (-ε) ε ⊆ Ioo (-ε₂) ε₂ := fun Y hY ↦ by
    have : ε ≤ ε₂ := le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
    exact ⟨by linarith [hY.1], by linarith [hY.2]⟩
  have hcont_YC : ContinuousAt Y_branch (g0 p) :=
    hYC_c.continuousOn.continuousAt (Ioo_mem_nhds (sub_lt_self _ hη₂) (lt_add_of_pos_right _ hη₂))
  have hpre_YC : Y_branch ⁻¹' Ioo (-ε) ε ∈ 𝓝 (g0 p) :=
    hcont_YC.preimage_mem_nhds
      (isOpen_Ioo.mem_nhds (by rw [hYC0]; exact ⟨neg_lt_zero.mpr hε_pos, hε_pos⟩))
  obtain ⟨δ_Y, hδ_Y, hδ_Y_ball⟩ := Metric.mem_nhds_iff.mp hpre_YC
  set η := min (min η₁ η₂) δ_Y
  have hη_pos : 0 < η := lt_min (lt_min hη₁ hη₂) hδ_Y
  have hη_sub₂ : Ioo (g0 p - η) (g0 p + η) ⊆ Ioo (g0 p - η₂) (g0 p + η₂) := fun g' hg' ↦ by
    have : η ≤ η₂ := le_trans (min_le_left _ _) (min_le_right _ _)
    exact ⟨by linarith [hg'.1], by linarith [hg'.2]⟩
  have hYC_mem_ε : ∀ g' ∈ Ioo (g0 p - η) (g0 p + η), Y_branch g' ∈ Ioo (-ε) ε := fun g' hg' ↦
    hδ_Y_ball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have : η ≤ δ_Y := min_le_right _ _
      exact ⟨by linarith [hg'.1], by linarith [hg'.2]⟩)
  have heq_of_fC : ∀ g' Y, Y ∈ Ioo (-ε) ε → (Y = 0 → g' = g0 p) → f_C (g', Y) = 0 →
      IsEquilibrium (p.withGrazing g') (centerGraphC p g' Y, Y + yC p) := by
    intro g' Y hY hY0_g hfC0
    rw [isEquilibrium_iff, Prod.ext_iff]
    refine ⟨planarField_fst_centerGraphC p h.γ_pos.ne' g' (hε_yC Y hY).2.ne, ?_⟩
    rcases eq_or_ne Y 0 with rfl | hY_ne
    · obtain rfl := hY0_g rfl
      have hcg0 : centerGraphC p (g0 p) 0 = 0 := by
        simp only [centerGraphC_apply, g0_apply, zero_add]
        field_simp [h.γ_pos.ne', h1y]
        ring
      have hspec := yC_spec h
      simp only [coralSlopeAux_apply] at hspec
      simp only [planarField_apply, hcg0, zero_add, coralFactor_apply,
        ModelParams.withGrazing_b, ModelParams.withGrazing_m₀, ModelParams.withGrazing_a,
        ModelParams.withGrazing_d, ModelParams.withGrazing_δ, Prod.snd_zero]
      have hcor : p.b - p.m₀ - (p.a + p.b) * 0 - p.b * yC p - p.d * (yC p) ^ p.δ = 0 := by
        linarith
      rw [hcor, mul_zero]
    · simp only [f_C, mul_eq_zero] at hfC0
      have hcor : coralFactor (p.withGrazing g') (centerGraphC p g' Y) (Y + yC p) = 0 :=
        hfC0.resolve_left hY_ne
      simp only [planarField_apply, hcor, mul_zero, Prod.snd_zero]
  refine ⟨ε, hε_pos, η, hη_pos, ?_, ?_, ?_⟩
  · refine ⟨g_branch, hgC_c.mono hε_sub₁, hgC0, ?_, fun Y hY ↦ ⟨fun hY0 hg_eq ↦ ?_,
      heq_of_fC (g_branch Y) Y hY (fun hY0 ↦ by rw [hY0, hgC0])
        (hgC_zero Y (hε_sub₁ hY))⟩⟩
    · rw [hd_gC]
      exact div_ne_zero (neg_ne_zero.mpr huu) (mul_ne_zero two_ne_zero htrans)
    · have hds_zero : Bifurcation.dividedSlope f_C (g0 p, Y) = 0 :=
        (hgC_ds_iff (g0 p) ⟨by linarith, by linarith⟩ Y (hε_sub₁ hY)).mpr hg_eq.symm
      have hfac := sub_smul_dslope (fun u ↦ Bifurcation.dividedSlope f_C (g0 p, u)) 0 Y
      rw [Bifurcation.dividedSlope_zero_right, hdu0, sub_zero, sub_zero, smul_eq_mul] at hfac
      have hslope_ne : dslope (fun u ↦ Bifurcation.dividedSlope f_C (g0 p, u)) 0 Y ≠ 0 :=
        hds_ball (by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          have : ε ≤ δ_s := min_le_right _ _
          exact ⟨by linarith [hY.1], by linarith [hY.2]⟩)
      exact mul_ne_zero hY0 hslope_ne (hfac.trans hds_zero)
  · refine ⟨Y_branch, hYC_c.mono hη_sub₂, hYC0, hd_YC_ne, fun g' hg' ↦ ?_⟩
    have hYC_ε := hYC_mem_ε g' hg'
    exact ⟨hYC_ε, hYC_ne g' (hη_sub₂ hg'),
      heq_of_fC g' (Y_branch g') hYC_ε
        (fun h0 ↦ by_contra fun hne ↦ hYC_ne g' (hη_sub₂ hg') hne h0)
        (hYC_zero g' (hη_sub₂ hg')),
      hYC_stab g' (hη_sub₂ hg')⟩
  · intro g' hg'
    exact ⟨(thm_stabC h hg').1, (thm_stabC h hg').2.1⟩

end

end Papers.arxiv_2606_14955
