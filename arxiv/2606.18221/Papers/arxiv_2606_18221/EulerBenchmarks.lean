module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Wang, Chi-Wang Shu, Qi Tang,
   "LGNO: A Local-Global Neural Operator for Hyperbolic Conservation Laws",
   arXiv:2606.18221 (v1), https://arxiv.org/abs/2606.18221. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_18221.EulerScaling
public import PaperLib.Analysis.SpecialFunctions.Smoothstep

/-!
# Compressible Euler Benchmarks, Mach Clamping, and Outflow Positivity Postprocessing

Mathematical formalization of the 1D and 2D compressible Euler benchmark initial-data families,
quadrant shock-interaction configurations `S1`–`S4`, Mach-bound velocity clamping, and shifted
softplus outflow positivity postprocessing from Section 4.7, Appendix A, and Appendices B.3.4,
B.3.6, and B.3.7 of Hao Wang, Chi-Wang Shu, and Qi Tang, *LGNO: A Local--Global Neural Operator for
Hyperbolic Conservation Laws* (`arXiv:2606.18221v2`), proved under the standard Lean axioms:

1. **Quadrant initial-data selectors and 2D shock benchmarks `S1`–`S4` (Appendix A, B.3.6, B.3.7)**:
   split-point `(x₀, y₀)` selector `quadrantSelect`, centered `(1/2, 1/2)` `quadrantInitialData`,
   and the four standard quadrant Riemann benchmarks `shockTestS1`–`shockTestS4`, with physical
   admissibility (`isPhysical_shockTestS1`–`S4`), Mach admissibility `< 7 / 2`
   (`machNumber2D_shockTestS1_lt`–`S4_lt`), and jump/discontinuity witnesses.
2. **1D Euler Riemann and smooth initial-data families (Appendix B.3.4)**: `riemannEuler1D` and
   `smoothEuler1D` on `EulerPrim1D`, benchmark-box admissibility on `[0.05, 1.20]` and
   `[0.30, 1.10]`/`[0.12, 0.65]`, and discontinuity under nonzero or $30\%$ relative density jumps.
3. **2D log-smooth initial data and pointwise / grid-wide Mach clamping (Appendices B.3.6, B.3.7)**:
   `logSmoothEuler2D`, pointwise `clampMach2D`, and spatially uniform finite-grid `maxMach2D`,
   `clampMachScale2D`, and `clampMachField2D` enforcing $\mathrm{Ma} < 7 / 2$ while preserving
   physical admissibility and exact log-density and log-pressure profiles.
4. **Shifted-softplus outflow positivity postprocessing (§4.7, Appendix B.3.6)**: `posShift`,
   `outflowPostprocessVec`, and `outflowPostprocessPrim` built directly on `Real.scaledSoftplus`,
   with floor domination, sharp `Real.log 2 / β` upper error bound, $\beta \to \infty$ convergence
   to `max z mMin`, strict monotonicity, $C^\infty$ smoothness, $1$-Lipschitz continuity, and
   benchmark positivity at $\beta = 100, \rho_{\min} = 10^{-6}, p_{\min} = 10^{-8}$.

## Main declarations

- `Papers.arxiv_2606_18221.Euler`: `quadrantSelect`, `quadrantInitialData`, `shockTestS1`,
  `shockTestS2`, `shockTestS3`, `shockTestS4`, `isPhysical_shockTestS1`–`S4`,
  `machNumber2D_shockTestS1_lt`–`S4_lt`, `riemannEuler1D`, `isPhysical_riemannEuler1D_benchmark`,
  `not_continuous_rho_riemannEuler1D_of_rel_jump`, `smoothEuler1D`,
  `isPhysical_smoothEuler1D_benchmark`, `logSmoothEuler2D`, `clampMach2D`,
  `machNumber2D_clampMach2D_lt`, `maxMach2D`, `clampMachScale2D`, `clampMachField2D`,
  `machNumber2D_clampMachField2D_lt`, `clampMachField2D_logSmoothEuler2D_benchmark`, `posShift`,
  `outflowPostprocessVec`, `outflowPostprocessPrim`, `posShift_le_max_add`,
  `tendsto_posShift_atTop`, `lipschitzWith_posShift`, `isPhysical_outflowPostprocessPrim`,
  `isPhysical_outflowPostprocessPrim_benchmark`.

## Source correspondence

- `secs/results.tex`: Section 4.7 (`\label{subsec:euler2d_outflow}`,
  lines 553–559).
- `secs/appendix.tex`: Appendix A (`\label{app:euler2d_shock_tests}`,
  lines 61–126) and Appendices B.3.4, B.3.6, B.3.7 (lines 442–523).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_18221

namespace Euler

open Filter Set Topology

/-! ### 1. Quadrant Selectors and Appendix A Two-Dimensional Shock Benchmarks `S1`–`S4` -/

/-- Piecewise constant quadrant selector on $\mathbb{R}^2$ split at `(x₀, y₀)`:
`q₁` on $\{x \ge x_0, y \ge y_0\}$, `q₂` on $\{x < x_0, y \ge y_0\}$,
`q₃` on $\{x < x_0, y < y_0\}$, and `q₄` on $\{x \ge x_0, y < y_0\}$. -/
noncomputable def quadrantSelect {α : Type*} (x₀ y₀ : ℝ) (q₁ q₂ q₃ q₄ : α) (x : Fin 2 → ℝ) : α :=
  if x₀ ≤ x 0 then (if y₀ ≤ x 1 then q₁ else q₄) else (if y₀ ≤ x 1 then q₂ else q₃)

theorem quadrantSelect_def {α : Type*} (x₀ y₀ : ℝ) (q₁ q₂ q₃ q₄ : α) (x : Fin 2 → ℝ) :
    quadrantSelect x₀ y₀ q₁ q₂ q₃ q₄ x =
      if x₀ ≤ x 0 then (if y₀ ≤ x 1 then q₁ else q₄) else (if y₀ ≤ x 1 then q₂ else q₃) := by rfl

@[simp, grind =] theorem quadrantSelect_first {α : Type*} {x₀ y₀ : ℝ} (q₁ q₂ q₃ q₄ : α)
    {x : Fin 2 → ℝ} (hx : x₀ ≤ x 0) (hy : y₀ ≤ x 1) :
    quadrantSelect x₀ y₀ q₁ q₂ q₃ q₄ x = q₁ := by simp [quadrantSelect_def, hx, hy]
@[simp, grind =] theorem quadrantSelect_second {α : Type*} {x₀ y₀ : ℝ} (q₁ q₂ q₃ q₄ : α)
    {x : Fin 2 → ℝ} (hx : x 0 < x₀) (hy : y₀ ≤ x 1) :
    quadrantSelect x₀ y₀ q₁ q₂ q₃ q₄ x = q₂ := by simp [quadrantSelect_def, not_le.mpr hx, hy]
@[simp, grind =] theorem quadrantSelect_third {α : Type*} {x₀ y₀ : ℝ} (q₁ q₂ q₃ q₄ : α)
    {x : Fin 2 → ℝ} (hx : x 0 < x₀) (hy : x 1 < y₀) :
    quadrantSelect x₀ y₀ q₁ q₂ q₃ q₄ x = q₃ := by
  simp [quadrantSelect_def, not_le.mpr hx, not_le.mpr hy]
@[simp, grind =] theorem quadrantSelect_fourth {α : Type*} {x₀ y₀ : ℝ} (q₁ q₂ q₃ q₄ : α)
    {x : Fin 2 → ℝ} (hx : x₀ ≤ x 0) (hy : x 1 < y₀) :
    quadrantSelect x₀ y₀ q₁ q₂ q₃ q₄ x = q₄ := by simp [quadrantSelect_def, hx, not_le.mpr hy]

/-- Pointwise physical admissibility of `quadrantSelect` when all four quadrant states are
physically admissible. -/
theorem isPhysical_quadrantSelect {x₀ y₀ : ℝ} {q₁ q₂ q₃ q₄ : EulerPrim2D}
    (h₁ : q₁.IsPhysical) (h₂ : q₂.IsPhysical) (h₃ : q₃.IsPhysical) (h₄ : q₄.IsPhysical)
    (x : Fin 2 → ℝ) : (quadrantSelect x₀ y₀ q₁ q₂ q₃ q₄ x).IsPhysical := by
  rw [quadrantSelect_def]; split_ifs <;> assumption

/-- Mach-bound preservation for `quadrantSelect` across all $x \in \mathbb{R}^2$. -/
theorem machNumber2D_quadrantSelect_lt {γ mMax x₀ y₀ : ℝ} {q₁ q₂ q₃ q₄ : EulerPrim2D}
    (h₁ : machNumber2D γ q₁ < mMax) (h₂ : machNumber2D γ q₂ < mMax)
    (h₃ : machNumber2D γ q₃ < mMax) (h₄ : machNumber2D γ q₄ < mMax) (x : Fin 2 → ℝ) :
    machNumber2D γ (quadrantSelect x₀ y₀ q₁ q₂ q₃ q₄ x) < mMax := by
  rw [quadrantSelect_def]; split_ifs <;> assumption

/-- Discontinuity of `f ∘ quadrantSelect x₀ y₀ q₁ q₂ q₃ q₄` across the vertical interface $x = x_0$
whenever $f(q_1) \neq f(q_2)$. -/
theorem not_continuous_quadrantSelect_of_first_ne_second {α : Type*} (f : α → ℝ) (x₀ y₀ : ℝ)
    {q₁ q₂ : α} (q₃ q₄ : α) (hne : f q₁ ≠ f q₂) :
    ¬ Continuous (fun x : Fin 2 → ℝ ↦ f (quadrantSelect x₀ y₀ q₁ q₂ q₃ q₄ x)) := by
  intro hcont
  let g : ℝ → Fin 2 → ℝ := fun r ↦ ![r, y₀]
  have hg : Continuous (fun r : ℝ ↦ f (quadrantSelect x₀ y₀ q₁ q₂ q₃ q₄ (g r))) :=
    hcont.comp (continuous_pi fun i ↦ by fin_cases i <;> fun_prop)
  have hval : f (quadrantSelect x₀ y₀ q₁ q₂ q₃ q₄ (g x₀)) = f q₁ := by
    rw [quadrantSelect_first _ _ _ _ (by simp [g]) (by simp [g])]
  have hleft : ∀ᶠ r in 𝓝[<] x₀, f (quadrantSelect x₀ y₀ q₁ q₂ q₃ q₄ (g r)) = f q₂ := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [quadrantSelect_second _ _ _ _ (by simpa [g] using hr) (by simp [g])]
  exact hne (hval ▸ tendsto_nhds_unique ((hg.tendsto x₀).mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' (hleft.mono fun _ hr ↦ hr.symm)))

/-- Initial 2D field on $\mathbb{R}^2$ assembled from four quadrant states `q : Fin 4 → α` split
at $(1/2, 1/2)$. -/
noncomputable def quadrantInitialData {α : Type*} (q : Fin 4 → α) (x : Fin 2 → ℝ) : α :=
  quadrantSelect (1 / 2) (1 / 2) (q 0) (q 1) (q 2) (q 3) x

theorem quadrantInitialData_def {α : Type*} (q : Fin 4 → α) (x : Fin 2 → ℝ) :
    quadrantInitialData q x = quadrantSelect (1 / 2) (1 / 2) (q 0) (q 1) (q 2) (q 3) x := by rfl

theorem isPhysical_quadrantInitialData {q : Fin 4 → EulerPrim2D}
    (hq : ∀ i, (q i).IsPhysical) (x : Fin 2 → ℝ) : (quadrantInitialData q x).IsPhysical :=
  isPhysical_quadrantSelect (hq 0) (hq 1) (hq 2) (hq 3) x

theorem machNumber2D_quadrantInitialData_lt {γ mMax : ℝ} {q : Fin 4 → EulerPrim2D}
    (hq : ∀ i, machNumber2D γ (q i) < mMax) (x : Fin 2 → ℝ) :
    machNumber2D γ (quadrantInitialData q x) < mMax :=
  machNumber2D_quadrantSelect_lt (hq 0) (hq 1) (hq 2) (hq 3) x

/-- Appendix A two-dimensional Euler quadrant shock benchmark `S1` indexed over
$\mathcal{R}_1, \mathcal{R}_2, \mathcal{R}_3, \mathcal{R}_4$. -/
noncomputable def shockTestS1 : Fin 4 → EulerPrim2D
  | 0 => { rho := 1, u := 0, v := 0, p := 1 }
  | 1 => { rho := 5197 / 10000, u := -(7259 / 10000), v := 0, p := 4 / 10 }
  | 2 => { rho := 1, u := -(7259 / 10000), v := -(7259 / 10000), p := 1 }
  | 3 => { rho := 5197 / 10000, u := 0, v := -(7259 / 10000), p := 4 / 10 }

/-- Appendix A two-dimensional Euler quadrant shock benchmark `S2` indexed over
$\mathcal{R}_1, \mathcal{R}_2, \mathcal{R}_3, \mathcal{R}_4$. -/
noncomputable def shockTestS2 : Fin 4 → EulerPrim2D
  | 0 => { rho := 1, u := 1 / 10, v := 1 / 10, p := 1 }
  | 1 => { rho := 5197 / 10000, u := -(6259 / 10000), v := 1 / 10, p := 4 / 10 }
  | 2 => { rho := 8 / 10, u := 1 / 10, v := 1 / 10, p := 4 / 10 }
  | 3 => { rho := 5197 / 10000, u := 1 / 10, v := -(6259 / 10000), p := 4 / 10 }

/-- Appendix A two-dimensional Euler quadrant shock benchmark `S3` indexed over
$\mathcal{R}_1, \mathcal{R}_2, \mathcal{R}_3, \mathcal{R}_4$. -/
noncomputable def shockTestS3 : Fin 4 → EulerPrim2D
  | 0 => { rho := 5197 / 10000, u := 1 / 10, v := 1 / 10, p := 4 / 10 }
  | 1 => { rho := 1, u := -(6259 / 10000), v := 1 / 10, p := 1 }
  | 2 => { rho := 8 / 10, u := 1 / 10, v := 1 / 10, p := 1 }
  | 3 => { rho := 1, u := 1 / 10, v := -(6259 / 10000), p := 1 }

/-- Appendix A two-dimensional Euler quadrant shock benchmark `S4` indexed over
$\mathcal{R}_1, \mathcal{R}_2, \mathcal{R}_3, \mathcal{R}_4$. -/
noncomputable def shockTestS4 : Fin 4 → EulerPrim2D
  | 0 => { rho := 5313 / 10000, u := 0, v := 0, p := 4 / 10 }
  | 1 => { rho := 1, u := 7276 / 10000, v := 0, p := 1 }
  | 2 => { rho := 8 / 10, u := 0, v := 0, p := 1 }
  | 3 => { rho := 1, u := 0, v := 7276 / 10000, p := 1 }

/-- Every quadrant state of shock test `S1` is physically admissible. -/
theorem isPhysical_shockTestS1 (i : Fin 4) : (shockTestS1 i).IsPhysical := by
  fin_cases i <;> norm_num [shockTestS1, EulerPrim2D.isPhysical_iff]
/-- Every quadrant state of shock test `S2` is physically admissible. -/
theorem isPhysical_shockTestS2 (i : Fin 4) : (shockTestS2 i).IsPhysical := by
  fin_cases i <;> norm_num [shockTestS2, EulerPrim2D.isPhysical_iff]
/-- Every quadrant state of shock test `S3` is physically admissible. -/
theorem isPhysical_shockTestS3 (i : Fin 4) : (shockTestS3 i).IsPhysical := by
  fin_cases i <;> norm_num [shockTestS3, EulerPrim2D.isPhysical_iff]
/-- Every quadrant state of shock test `S4` is physically admissible. -/
theorem isPhysical_shockTestS4 (i : Fin 4) : (shockTestS4 i).IsPhysical := by
  fin_cases i <;> norm_num [shockTestS4, EulerPrim2D.isPhysical_iff]

/-- Every quadrant state of shock test `S1` satisfies $\mathrm{Ma} < 7 / 2$. -/
theorem machNumber2D_shockTestS1_lt (i : Fin 4) :
    machNumber2D idealGasGamma (shockTestS1 i) < 7 / 2 := by
  rw [machNumber2D_lt_iff zero_lt_idealGasGamma (by norm_num) (isPhysical_shockTestS1 i)]
  fin_cases i <;> norm_num [shockTestS1, idealGasGamma_def]
/-- Every quadrant state of shock test `S2` satisfies $\mathrm{Ma} < 7 / 2$. -/
theorem machNumber2D_shockTestS2_lt (i : Fin 4) :
    machNumber2D idealGasGamma (shockTestS2 i) < 7 / 2 := by
  rw [machNumber2D_lt_iff zero_lt_idealGasGamma (by norm_num) (isPhysical_shockTestS2 i)]
  fin_cases i <;> norm_num [shockTestS2, idealGasGamma_def]
/-- Every quadrant state of shock test `S3` satisfies $\mathrm{Ma} < 7 / 2$. -/
theorem machNumber2D_shockTestS3_lt (i : Fin 4) :
    machNumber2D idealGasGamma (shockTestS3 i) < 7 / 2 := by
  rw [machNumber2D_lt_iff zero_lt_idealGasGamma (by norm_num) (isPhysical_shockTestS3 i)]
  fin_cases i <;> norm_num [shockTestS3, idealGasGamma_def]
/-- Every quadrant state of shock test `S4` satisfies $\mathrm{Ma} < 7 / 2$. -/
theorem machNumber2D_shockTestS4_lt (i : Fin 4) :
    machNumber2D idealGasGamma (shockTestS4 i) < 7 / 2 := by
  rw [machNumber2D_lt_iff zero_lt_idealGasGamma (by norm_num) (isPhysical_shockTestS4 i)]
  fin_cases i <;> norm_num [shockTestS4, idealGasGamma_def]

theorem shockTestS1_rho_zero_ne_one : (shockTestS1 0).rho ≠ (shockTestS1 1).rho := by
  norm_num [shockTestS1]
theorem shockTestS2_rho_zero_ne_one : (shockTestS2 0).rho ≠ (shockTestS2 1).rho := by
  norm_num [shockTestS2]
theorem shockTestS2_p_zero_ne_one : (shockTestS2 0).p ≠ (shockTestS2 1).p := by
  norm_num [shockTestS2]
theorem shockTestS3_rho_zero_ne_one : (shockTestS3 0).rho ≠ (shockTestS3 1).rho := by
  norm_num [shockTestS3]
theorem shockTestS4_rho_zero_ne_one : (shockTestS4 0).rho ≠ (shockTestS4 1).rho := by
  norm_num [shockTestS4]

/-- Genuine discontinuity of the initial density field of shock test `S1` on $\mathbb{R}^2$. -/
theorem not_continuous_rho_shockTestS1 :
    ¬ Continuous (fun x : Fin 2 → ℝ ↦ (quadrantInitialData shockTestS1 x).rho) :=
  not_continuous_quadrantSelect_of_first_ne_second EulerPrim2D.rho (1 / 2) (1 / 2) _ _
    shockTestS1_rho_zero_ne_one

/-! ### 2. Appendix B.3.4 One-Dimensional Euler Riemann and Smooth Initial Data -/

/-- Two-state 1D Riemann initial profile taking `wL` on $(-\infty, x_0)$ and `wR` on
$[x_0, \infty)$. -/
noncomputable def riemannEuler1D (x₀ : ℝ) (wL wR : EulerPrim1D) (x : ℝ) : EulerPrim1D :=
  if x < x₀ then wL else wR

theorem riemannEuler1D_def (x₀ : ℝ) (wL wR : EulerPrim1D) (x : ℝ) :
    riemannEuler1D x₀ wL wR x = if x < x₀ then wL else wR := by rfl
@[simp, grind =] theorem riemannEuler1D_of_lt {x₀ x : ℝ} (wL wR : EulerPrim1D) (hx : x < x₀) :
    riemannEuler1D x₀ wL wR x = wL := by simp [riemannEuler1D_def, hx]
@[simp, grind =] theorem riemannEuler1D_of_le {x₀ x : ℝ} (wL wR : EulerPrim1D) (hx : x₀ ≤ x) :
    riemannEuler1D x₀ wL wR x = wR := by simp [riemannEuler1D_def, not_lt.mpr hx]

/-- Pointwise physical admissibility of `riemannEuler1D` when `wL` and `wR` are physical. -/
theorem isPhysical_riemannEuler1D {wL wR : EulerPrim1D} (hwL : wL.IsPhysical) (hwR : wR.IsPhysical)
    (x₀ x : ℝ) : (riemannEuler1D x₀ wL wR x).IsPhysical := by
  by_cases hx : x < x₀
  · rw [riemannEuler1D_of_lt wL wR hx]; exact hwL
  · rw [riemannEuler1D_of_le wL wR (not_lt.mp hx)]; exact hwR

/-- Physical admissibility of every 1D Riemann datum in the Appendix B.3.4 benchmark box
$\rho_L, \rho_R, p_L, p_R \in [0.05, 1.20]$. -/
theorem isPhysical_riemannEuler1D_benchmark {wL wR : EulerPrim1D}
    (hρL : wL.rho ∈ Set.Icc (0.05 : ℝ) 1.20) (hρR : wR.rho ∈ Set.Icc (0.05 : ℝ) 1.20)
    (hpL : wL.p ∈ Set.Icc (0.05 : ℝ) 1.20) (hpR : wR.p ∈ Set.Icc (0.05 : ℝ) 1.20)
    (x₀ x : ℝ) : (riemannEuler1D x₀ wL wR x).IsPhysical :=
  isPhysical_riemannEuler1D
    ((EulerPrim1D.isPhysical_iff wL).mpr ⟨by linarith [hρL.1], by linarith [hpL.1]⟩)
    ((EulerPrim1D.isPhysical_iff wR).mpr ⟨by linarith [hρR.1], by linarith [hpR.1]⟩) x₀ x

/-- Whenever `wL.rho ≠ wR.rho`, the density profile of `riemannEuler1D` is discontinuous on `ℝ`. -/
theorem not_continuous_rho_riemannEuler1D {wL wR : EulerPrim1D} (hne : wL.rho ≠ wR.rho)
    (x₀ : ℝ) : ¬ Continuous (fun x ↦ (riemannEuler1D x₀ wL wR x).rho) := by
  intro hcont
  let ρ : ℝ → ℝ := fun x ↦ (riemannEuler1D x₀ wL wR x).rho
  have hρR : ρ x₀ = wR.rho := by simp [ρ]
  have hleft : ∀ᶠ x in 𝓝[<] x₀, ρ x = wL.rho := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact congrArg EulerPrim1D.rho (riemannEuler1D_of_lt wL wR hx)
  exact hne (tendsto_nhds_unique (tendsto_const_nhds.congr' (hleft.mono fun _ hx ↦ hx.symm))
    (hρR ▸ (hcont.tendsto x₀).mono_left nhdsWithin_le_nhds))

/-- Discontinuity of `riemannEuler1D` under the $30\%$ relative density-jump condition
$0.3 \max(\rho_L, \rho_R) \le |\rho_L - \rho_R|$ with $\rho_L > 0$. -/
theorem not_continuous_rho_riemannEuler1D_of_rel_jump {wL wR : EulerPrim1D}
    (hρL : 0 < wL.rho) (hjump : (0.3 : ℝ) * max wL.rho wR.rho ≤ |wL.rho - wR.rho|) (x₀ : ℝ) :
    ¬ Continuous (fun x ↦ (riemannEuler1D x₀ wL wR x).rho) := by
  refine not_continuous_rho_riemannEuler1D (fun heq ↦ ?_) x₀
  rw [← heq, max_self, sub_self, abs_zero] at hjump; linarith

/-- Smooth 1D Euler initial perturbation profile
$\rho(x) = \rho_0(1 + \alpha_\rho S_\rho(x))$, $u(x) = u_0 + \alpha_u S_u(x)$,
$p(x) = p_0(1 + \alpha_p S_p(x))$. -/
noncomputable def smoothEuler1D (ρ₀ p₀ u₀ αρ αp αu : ℝ) (Sρ Sp Su : ℝ → ℝ) (x : ℝ) : EulerPrim1D :=
  ⟨ρ₀ * (1 + αρ * Sρ x), u₀ + αu * Su x, p₀ * (1 + αp * Sp x)⟩

theorem smoothEuler1D_def (ρ₀ p₀ u₀ αρ αp αu : ℝ) (Sρ Sp Su : ℝ → ℝ) (x : ℝ) :
    smoothEuler1D ρ₀ p₀ u₀ αρ αp αu Sρ Sp Su x =
      ⟨ρ₀ * (1 + αρ * Sρ x), u₀ + αu * Su x, p₀ * (1 + αp * Sp x)⟩ := by rfl
@[simp, grind =] theorem smoothEuler1D_rho (ρ₀ p₀ u₀ αρ αp αu : ℝ) (Sρ Sp Su : ℝ → ℝ) (x : ℝ) :
    (smoothEuler1D ρ₀ p₀ u₀ αρ αp αu Sρ Sp Su x).rho = ρ₀ * (1 + αρ * Sρ x) := by rfl
@[simp, grind =] theorem smoothEuler1D_u (ρ₀ p₀ u₀ αρ αp αu : ℝ) (Sρ Sp Su : ℝ → ℝ) (x : ℝ) :
    (smoothEuler1D ρ₀ p₀ u₀ αρ αp αu Sρ Sp Su x).u = u₀ + αu * Su x := by rfl
@[simp, grind =] theorem smoothEuler1D_p (ρ₀ p₀ u₀ αρ αp αu : ℝ) (Sρ Sp Su : ℝ → ℝ) (x : ℝ) :
    (smoothEuler1D ρ₀ p₀ u₀ αρ αp αu Sρ Sp Su x).p = p₀ * (1 + αp * Sp x) := by rfl

/-- Pointwise physical admissibility of `smoothEuler1D` when $\rho_0, p_0 > 0$ and
$|\alpha_\rho S_\rho(x)|, |\alpha_p S_p(x)| < 1$. -/
theorem isPhysical_smoothEuler1D {ρ₀ p₀ : ℝ} (hρ₀ : 0 < ρ₀) (hp₀ : 0 < p₀)
    (u₀ : ℝ) {αρ αp : ℝ} (αu : ℝ) {Sρ Sp : ℝ → ℝ} (Su : ℝ → ℝ) {x : ℝ}
    (hαρ : |αρ * Sρ x| < 1) (hαp : |αp * Sp x| < 1) :
    (smoothEuler1D ρ₀ p₀ u₀ αρ αp αu Sρ Sp Su x).IsPhysical :=
  (EulerPrim1D.isPhysical_iff _).mpr
    ⟨mul_pos hρ₀ (by linarith [(abs_lt.mp hαρ).1]),
      mul_pos hp₀ (by linarith [(abs_lt.mp hαp).1])⟩

/-- Uniform physical admissibility of `smoothEuler1D` across all $x \in \mathbb{R}$ for the
Appendix B.3.4 benchmark ranges $\rho_0, p_0 \in [0.30, 1.10]$, $\alpha_\rho, \alpha_p \in
[0.12, 0.65]$, and $|S_\rho(x)|, |S_p(x)| \le 1$. -/
theorem isPhysical_smoothEuler1D_benchmark {ρ₀ p₀ : ℝ}
    (hρ₀ : ρ₀ ∈ Set.Icc (0.30 : ℝ) 1.10) (hp₀ : p₀ ∈ Set.Icc (0.30 : ℝ) 1.10) (u₀ : ℝ) {αρ αp : ℝ}
    (hαρ : αρ ∈ Set.Icc (0.12 : ℝ) 0.65) (hαp : αp ∈ Set.Icc (0.12 : ℝ) 0.65)
    (αu : ℝ) {Sρ Sp : ℝ → ℝ} (Su : ℝ → ℝ) (hSρ : ∀ x : ℝ, |Sρ x| ≤ 1) (hSp : ∀ x : ℝ, |Sp x| ≤ 1) :
    ∀ x : ℝ, (smoothEuler1D ρ₀ p₀ u₀ αρ αp αu Sρ Sp Su x).IsPhysical := fun x ↦ by
  have hbρ : |αρ * Sρ x| < 1 := by
    rw [abs_mul, abs_of_nonneg (by linarith [hαρ.1])]; nlinarith [hαρ.2, hSρ x, abs_nonneg (Sρ x)]
  have hbp : |αp * Sp x| < 1 := by
    rw [abs_mul, abs_of_nonneg (by linarith [hαp.1])]; nlinarith [hαp.2, hSp x, abs_nonneg (Sp x)]
  exact isPhysical_smoothEuler1D (by linarith [hρ₀.1]) (by linarith [hp₀.1]) u₀ αu Su hbρ hbp

/-! ### 3. Appendix B.3.6 & B.3.7 2D Log-Smooth Data and Pointwise / Grid-Wide Mach Clamping -/

/-- Log-parameterized smooth 2D Euler primitive field
$(\bar\rho e^{S_\rho(x)}, \bar u + S_u(x), \bar v + S_v(x), \bar p e^{S_p(x)})$. -/
noncomputable def logSmoothEuler2D (ρBar uBar vBar pBar : ℝ)
    (Sρ Su Sv Sp : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) : EulerPrim2D :=
  ⟨ρBar * Real.exp (Sρ x), uBar + Su x, vBar + Sv x, pBar * Real.exp (Sp x)⟩

theorem logSmoothEuler2D_def (ρBar uBar vBar pBar : ℝ)
    (Sρ Su Sv Sp : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) :
    logSmoothEuler2D ρBar uBar vBar pBar Sρ Su Sv Sp x =
      ⟨ρBar * Real.exp (Sρ x), uBar + Su x, vBar + Sv x, pBar * Real.exp (Sp x)⟩ := by rfl
@[simp, grind =] theorem logSmoothEuler2D_rho (ρBar uBar vBar pBar : ℝ)
    (Sρ Su Sv Sp : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) :
    (logSmoothEuler2D ρBar uBar vBar pBar Sρ Su Sv Sp x).rho = ρBar * Real.exp (Sρ x) := by rfl
@[simp, grind =] theorem logSmoothEuler2D_u (ρBar uBar vBar pBar : ℝ)
    (Sρ Su Sv Sp : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) :
    (logSmoothEuler2D ρBar uBar vBar pBar Sρ Su Sv Sp x).u = uBar + Su x := by rfl
@[simp, grind =] theorem logSmoothEuler2D_v (ρBar uBar vBar pBar : ℝ)
    (Sρ Su Sv Sp : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) :
    (logSmoothEuler2D ρBar uBar vBar pBar Sρ Su Sv Sp x).v = vBar + Sv x := by rfl
@[simp, grind =] theorem logSmoothEuler2D_p (ρBar uBar vBar pBar : ℝ)
    (Sρ Su Sv Sp : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) :
    (logSmoothEuler2D ρBar uBar vBar pBar Sρ Su Sv Sp x).p = pBar * Real.exp (Sp x) := by rfl

/-- Unconditional physical admissibility of `logSmoothEuler2D` whenever $\bar\rho, \bar p > 0$. -/
theorem isPhysical_logSmoothEuler2D {ρBar pBar : ℝ} (hρ : 0 < ρBar) (hp : 0 < pBar)
    (uBar vBar : ℝ) (Sρ Su Sv Sp : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) :
    (logSmoothEuler2D ρBar uBar vBar pBar Sρ Su Sv Sp x).IsPhysical :=
  (EulerPrim2D.isPhysical_iff _).mpr ⟨mul_pos hρ (Real.exp_pos _), mul_pos hp (Real.exp_pos _)⟩

/-- Exact log-density identity $\log \rho(x) = \log \bar\rho + S_\rho(x)$ for $\bar\rho > 0$. -/
theorem log_rho_logSmoothEuler2D {ρBar : ℝ} (hρ : 0 < ρBar) (uBar vBar pBar : ℝ)
    (Sρ Su Sv Sp : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) :
    Real.log (logSmoothEuler2D ρBar uBar vBar pBar Sρ Su Sv Sp x).rho = Real.log ρBar + Sρ x := by
  rw [logSmoothEuler2D_rho, Real.log_mul hρ.ne' (Real.exp_ne_zero _), Real.log_exp]

/-- Exact log-pressure identity $\log p(x) = \log \bar p + S_p(x)$ for $\bar p > 0$. -/
theorem log_p_logSmoothEuler2D (ρBar uBar vBar : ℝ) {pBar : ℝ} (hp : 0 < pBar)
    (Sρ Su Sv Sp : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) :
    Real.log (logSmoothEuler2D ρBar uBar vBar pBar Sρ Su Sv Sp x).p = Real.log pBar + Sp x := by
  rw [logSmoothEuler2D_p, Real.log_mul hp.ne' (Real.exp_ne_zero _), Real.log_exp]

private lemma machNumber2D_mul_vel {γ α : ℝ} (hγ : 0 < γ) (hα : 0 ≤ α) {w : EulerPrim2D}
    (hw : w.IsPhysical) :
    machNumber2D γ { rho := w.rho, u := α * w.u, v := α * w.v, p := w.p } =
      α * machNumber2D γ w := by
  have hc : 0 < soundSpeed2D γ w := soundSpeed2D_pos hγ hw
  have hspd : w.u ^ 2 + w.v ^ 2 = (machNumber2D γ w * soundSpeed2D γ w) ^ 2 := by
    rw [machNumber2D_eq_sqrt_div, div_mul_cancel₀ _ hc.ne', Real.sq_sqrt (by positivity)]
  have hsq : (α * w.u) ^ 2 + (α * w.v) ^ 2 = (α * machNumber2D γ w * soundSpeed2D γ w) ^ 2 := by
    calc (α * w.u) ^ 2 + (α * w.v) ^ 2 = α ^ 2 * (w.u ^ 2 + w.v ^ 2) := by ring
      _ = (α * machNumber2D γ w * soundSpeed2D γ w) ^ 2 := by rw [hspd]; ring
  have hnn : 0 ≤ α * machNumber2D γ w * soundSpeed2D γ w :=
    mul_nonneg (mul_nonneg hα (machNumber2D_nonneg γ w)) hc.le
  rw [machNumber2D_eq_sqrt_div, soundSpeed2D_def, hsq, ← soundSpeed2D_def γ w,
    Real.sqrt_sq hnn, mul_div_cancel_right₀ _ hc.ne']

/-- Pointwise velocity Mach-clamping map: leaves `w` unchanged when `machNumber2D γ w < mMax`, and
otherwise rescales `(u, v)` by `θ * mMax / machNumber2D γ w`. -/
noncomputable def clampMach2D (γ mMax θ : ℝ) (w : EulerPrim2D) : EulerPrim2D :=
  if machNumber2D γ w < mMax then w
  else let α := θ * mMax / machNumber2D γ w
    { rho := w.rho, u := α * w.u, v := α * w.v, p := w.p }

theorem clampMach2D_def (γ mMax θ : ℝ) (w : EulerPrim2D) :
    clampMach2D γ mMax θ w = if machNumber2D γ w < mMax then w
      else let α := θ * mMax / machNumber2D γ w
        { rho := w.rho, u := α * w.u, v := α * w.v, p := w.p } := by rfl

theorem clampMach2D_of_lt {γ mMax : ℝ} (θ : ℝ) {w : EulerPrim2D} (h : machNumber2D γ w < mMax) :
    clampMach2D γ mMax θ w = w := by simp [clampMach2D_def, h]
@[simp, grind =] theorem clampMach2D_rho (γ mMax θ : ℝ) (w : EulerPrim2D) :
    (clampMach2D γ mMax θ w).rho = w.rho := by rw [clampMach2D_def]; split_ifs <;> rfl
@[simp, grind =] theorem clampMach2D_p (γ mMax θ : ℝ) (w : EulerPrim2D) :
    (clampMach2D γ mMax θ w).p = w.p := by rw [clampMach2D_def]; split_ifs <;> rfl
@[grind =] theorem isPhysical_clampMach2D_iff (γ mMax θ : ℝ) (w : EulerPrim2D) :
    (clampMach2D γ mMax θ w).IsPhysical ↔ w.IsPhysical := by
  simp only [EulerPrim2D.isPhysical_iff, clampMach2D_rho, clampMach2D_p]
theorem isPhysical_clampMach2D (γ mMax θ : ℝ) {w : EulerPrim2D} (hw : w.IsPhysical) :
    (clampMach2D γ mMax θ w).IsPhysical := (isPhysical_clampMach2D_iff γ mMax θ w).mpr hw

/-- For $\gamma > 1$, `mMax > 0`, $0 < \theta < 1$, and physically admissible `w`, pointwise
velocity clamping `clampMach2D` is physically admissible and enforces $\mathrm{Ma} < m_{\max}$. -/
theorem machNumber2D_clampMach2D_lt {γ mMax θ : ℝ} (hγ : 1 < γ) (hm : 0 < mMax)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {w : EulerPrim2D} (hw : w.IsPhysical) :
    (clampMach2D γ mMax θ w).IsPhysical ∧ machNumber2D γ (clampMach2D γ mMax θ w) < mMax := by
  refine ⟨isPhysical_clampMach2D γ mMax θ hw, ?_⟩
  by_cases hlt : machNumber2D γ w < mMax
  · rwa [clampMach2D_of_lt θ hlt]
  · have hMpos : 0 < machNumber2D γ w := hm.trans_le (not_lt.mp hlt)
    let α := θ * mMax / machNumber2D γ w
    have hα0 : 0 ≤ α := div_nonneg (mul_nonneg hθ₀.le hm.le) hMpos.le
    have hcl : clampMach2D γ mMax θ w = { rho := w.rho, u := α * w.u, v := α * w.v, p := w.p } := by
      simp [clampMach2D_def, hlt, α]
    rw [hcl, machNumber2D_mul_vel (zero_lt_one.trans hγ) hα0 hw,
      div_mul_cancel₀ (θ * mMax) hMpos.ne']
    nlinarith

section UniformMachClamping

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Maximum local Mach number $\max_{x \in \iota} \mathrm{Ma}(W(x))$ across a nonempty finite grid
`ι`. -/
noncomputable def maxMach2D (γ : ℝ) (W : ι → EulerPrim2D) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun x ↦ machNumber2D γ (W x))

theorem maxMach2D_def (γ : ℝ) (W : ι → EulerPrim2D) :
    maxMach2D γ W = Finset.univ.sup' Finset.univ_nonempty (fun x ↦ machNumber2D γ (W x)) := by rfl
theorem machNumber2D_le_maxMach2D (γ : ℝ) (W : ι → EulerPrim2D) (x : ι) :
    machNumber2D γ (W x) ≤ maxMach2D γ W :=
  Finset.le_sup' (fun y ↦ machNumber2D γ (W y)) (Finset.mem_univ x)
theorem maxMach2D_nonneg (γ : ℝ) (W : ι → EulerPrim2D) : 0 ≤ maxMach2D γ W := by
  obtain ⟨x₀⟩ := ‹Nonempty ι›
  exact (machNumber2D_nonneg γ (W x₀)).trans (machNumber2D_le_maxMach2D γ W x₀)
@[simp, grind =] theorem maxMach2D_lt_iff {γ mMax : ℝ} {W : ι → EulerPrim2D} :
    maxMach2D γ W < mMax ↔ ∀ x : ι, machNumber2D γ (W x) < mMax := by
  rw [maxMach2D_def, Finset.sup'_lt_iff]; simp
theorem exists_eq_maxMach2D (γ : ℝ) (W : ι → EulerPrim2D) :
    ∃ x₀ : ι, machNumber2D γ (W x₀) = maxMach2D γ W := by
  obtain ⟨x₀, _, hx₀⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun y ↦ machNumber2D γ (W y))
  exact ⟨x₀, hx₀.symm⟩

/-- Spatially uniform velocity rescaling factor associated with grid-wide Mach clamping. -/
noncomputable def clampMachScale2D (γ mMax θ : ℝ) (W : ι → EulerPrim2D) : ℝ :=
  if maxMach2D γ W < mMax then 1 else θ * mMax / maxMach2D γ W

theorem clampMachScale2D_def (γ mMax θ : ℝ) (W : ι → EulerPrim2D) :
    clampMachScale2D γ mMax θ W =
      if maxMach2D γ W < mMax then 1 else θ * mMax / maxMach2D γ W := by rfl
@[simp, grind =] theorem clampMachScale2D_of_lt {γ mMax : ℝ} (θ : ℝ) {W : ι → EulerPrim2D}
    (h : maxMach2D γ W < mMax) : clampMachScale2D γ mMax θ W = 1 := by
  simp [clampMachScale2D_def, h]
theorem clampMachScale2D_pos {γ mMax θ : ℝ} (hm : 0 < mMax) (hθ : 0 < θ) (W : ι → EulerPrim2D) :
    0 < clampMachScale2D γ mMax θ W := by
  rw [clampMachScale2D_def]; split_ifs with hlt
  · exact zero_lt_one
  · exact div_pos (mul_pos hθ hm) (hm.trans_le (not_lt.mp hlt))

/-- Spatially uniform grid-wide Mach velocity clamping on a nonempty finite grid `ι`. -/
noncomputable def clampMachField2D (γ mMax θ : ℝ) (W : ι → EulerPrim2D) (x : ι) : EulerPrim2D :=
  if maxMach2D γ W < mMax then W x
  else let α := θ * mMax / maxMach2D γ W
    { rho := (W x).rho, u := α * (W x).u, v := α * (W x).v, p := (W x).p }

theorem clampMachField2D_def (γ mMax θ : ℝ) (W : ι → EulerPrim2D) (x : ι) :
    clampMachField2D γ mMax θ W x = if maxMach2D γ W < mMax then W x
      else let α := θ * mMax / maxMach2D γ W
        { rho := (W x).rho, u := α * (W x).u, v := α * (W x).v, p := (W x).p } := by rfl
@[simp, grind =] theorem clampMachField2D_rho (γ mMax θ : ℝ) (W : ι → EulerPrim2D) (x : ι) :
    (clampMachField2D γ mMax θ W x).rho = (W x).rho := by
  rw [clampMachField2D_def]; split_ifs <;> rfl
@[simp, grind =] theorem clampMachField2D_p (γ mMax θ : ℝ) (W : ι → EulerPrim2D) (x : ι) :
    (clampMachField2D γ mMax θ W x).p = (W x).p := by
  rw [clampMachField2D_def]; split_ifs <;> rfl
@[grind =] theorem isPhysical_clampMachField2D_iff (γ mMax θ : ℝ) (W : ι → EulerPrim2D) (x : ι) :
    (clampMachField2D γ mMax θ W x).IsPhysical ↔ (W x).IsPhysical := by
  simp only [EulerPrim2D.isPhysical_iff, clampMachField2D_rho, clampMachField2D_p]

theorem clampMachField2D_of_lt {γ mMax : ℝ} (θ : ℝ) {W : ι → EulerPrim2D}
    (h : ∀ x : ι, machNumber2D γ (W x) < mMax) : clampMachField2D γ mMax θ W = W := by
  funext x; simp [clampMachField2D_def, maxMach2D_lt_iff.mpr h]

theorem clampMachField2D_eq_scale (γ mMax θ : ℝ) (W : ι → EulerPrim2D) (x : ι) :
    clampMachField2D γ mMax θ W x =
      { rho := (W x).rho, u := clampMachScale2D γ mMax θ W * (W x).u,
        v := clampMachScale2D γ mMax θ W * (W x).v, p := (W x).p } := by
  rw [clampMachField2D_def, clampMachScale2D_def]; split_ifs <;> ext <;> simp

theorem exists_uniform_scale_clampMachField2D {γ mMax θ : ℝ} (hm : 0 < mMax) (hθ : 0 < θ)
    (W : ι → EulerPrim2D) :
    ∃ α : ℝ, 0 < α ∧ ∀ x : ι, clampMachField2D γ mMax θ W x =
      { rho := (W x).rho, u := α * (W x).u, v := α * (W x).v, p := (W x).p } :=
  ⟨clampMachScale2D γ mMax θ W, clampMachScale2D_pos hm hθ W, clampMachField2D_eq_scale γ mMax θ W⟩

/-- When `mMax ≤ maxMach2D γ W`, uniform clamping sets `maxMach2D` identically to `θ * mMax`. -/
theorem maxMach2D_clampMachField2D_of_le {γ mMax θ : ℝ} (hγ : 0 < γ) (hm : 0 < mMax) (hθ : 0 ≤ θ)
    {W : ι → EulerPrim2D} (hW : ∀ x : ι, (W x).IsPhysical) (hle : mMax ≤ maxMach2D γ W) :
    maxMach2D γ (clampMachField2D γ mMax θ W) = θ * mMax := by
  have hnlt : ¬ maxMach2D γ W < mMax := not_lt.mpr hle
  have hMpos : 0 < maxMach2D γ W := hm.trans_le hle
  let α : ℝ := θ * mMax / maxMach2D γ W
  have hα0 : 0 ≤ α := div_nonneg (mul_nonneg hθ hm.le) hMpos.le
  have hpt : ∀ x : ι, machNumber2D γ (clampMachField2D γ mMax θ W x) = α * machNumber2D γ (W x) :=
    fun x ↦ by
      rw [show clampMachField2D γ mMax θ W x =
        { rho := (W x).rho, u := α * (W x).u, v := α * (W x).v, p := (W x).p } by
        simp [clampMachField2D_def, hnlt, α]]
      exact machNumber2D_mul_vel hγ hα0 (hW x)
  apply le_antisymm
  · rw [maxMach2D_def, Finset.sup'_le_iff]; intro x _; rw [hpt x]
    exact (mul_le_mul_of_nonneg_left (machNumber2D_le_maxMach2D γ W x) hα0).trans_eq
      (div_mul_cancel₀ (θ * mMax) hMpos.ne')
  · obtain ⟨x₀, hx₀⟩ := exists_eq_maxMach2D γ W
    calc θ * mMax = α * machNumber2D γ (W x₀) := by rw [hx₀, div_mul_cancel₀ (θ * mMax) hMpos.ne']
      _ = machNumber2D γ (clampMachField2D γ mMax θ W x₀) := (hpt x₀).symm
      _ ≤ maxMach2D γ (clampMachField2D γ mMax θ W) := machNumber2D_le_maxMach2D γ _ x₀

/-- Spatially uniform Mach clamping preserves physical admissibility across `ι` and strictly
enforces `maxMach2D γ (clampMachField2D γ mMax θ W) < mMax` whenever $\gamma > 1$, `mMax > 0`, and
$0 < \theta < 1$. -/
theorem machNumber2D_clampMachField2D_lt {γ mMax θ : ℝ} (hγ : 1 < γ) (hm : 0 < mMax)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {W : ι → EulerPrim2D} (hW : ∀ x : ι, (W x).IsPhysical) :
    (∀ x : ι, (clampMachField2D γ mMax θ W x).IsPhysical) ∧
      maxMach2D γ (clampMachField2D γ mMax θ W) < mMax ∧
      ∀ x : ι, machNumber2D γ (clampMachField2D γ mMax θ W x) < mMax := by
  have hphys : ∀ x : ι, (clampMachField2D γ mMax θ W x).IsPhysical :=
    fun x ↦ (isPhysical_clampMachField2D_iff γ mMax θ W x).mpr (hW x)
  have hmax : maxMach2D γ (clampMachField2D γ mMax θ W) < mMax := by
    by_cases hlt : maxMach2D γ W < mMax
    · rwa [clampMachField2D_of_lt θ (maxMach2D_lt_iff.mp hlt)]
    · rw [maxMach2D_clampMachField2D_of_le (zero_lt_one.trans hγ) hm hθ₀.le hW (not_lt.mp hlt)]
      nlinarith
  exact ⟨hphys, hmax, maxMach2D_lt_iff.mp hmax⟩

/-- Benchmark specialization at `idealGasGamma = 7 / 5` and Mach threshold `7 / 2`. -/
theorem machNumber2D_clampMachField2D_benchmark_lt {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    {W : ι → EulerPrim2D} (hW : ∀ x : ι, (W x).IsPhysical) :
    (∀ x : ι, (clampMachField2D idealGasGamma (7 / 2) θ W x).IsPhysical) ∧
      maxMach2D idealGasGamma (clampMachField2D idealGasGamma (7 / 2) θ W) < 7 / 2 ∧
      ∀ x : ι, machNumber2D idealGasGamma (clampMachField2D idealGasGamma (7 / 2) θ W x) < 7 / 2 :=
  machNumber2D_clampMachField2D_lt one_lt_idealGasGamma (by norm_num) hθ₀ hθ₁ hW

/-- End-to-end admissibility theorem for the Appendix B.3.7 2D periodic smooth Euler pipeline. -/
theorem clampMachField2D_logSmoothEuler2D_benchmark {ρBar pBar : ℝ} (hρ : 0 < ρBar)
    (hp : 0 < pBar) (uBar vBar : ℝ) {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (Sρ Su Sv Sp : (Fin 2 → ℝ) → ℝ) (g : ι → (Fin 2 → ℝ)) :
    let W := fun i : ι ↦ logSmoothEuler2D ρBar uBar vBar pBar Sρ Su Sv Sp (g i)
    (∀ i : ι, (clampMachField2D idealGasGamma (7 / 2) θ W i).IsPhysical) ∧
      maxMach2D idealGasGamma (clampMachField2D idealGasGamma (7 / 2) θ W) < 7 / 2 ∧
      (∀ i : ι, Real.log (clampMachField2D idealGasGamma (7 / 2) θ W i).rho =
        Real.log ρBar + Sρ (g i)) ∧
      ∀ i : ι, Real.log (clampMachField2D idealGasGamma (7 / 2) θ W i).p =
        Real.log pBar + Sp (g i) := by
  intro W
  obtain ⟨hphys, hmax, _⟩ := machNumber2D_clampMachField2D_benchmark_lt hθ₀ hθ₁
    (fun i : ι ↦ isPhysical_logSmoothEuler2D hρ hp uBar vBar Sρ Su Sv Sp (g i))
  exact ⟨hphys, hmax,
    fun i ↦ (congrArg Real.log (clampMachField2D_rho _ _ _ _ _)).trans
      (log_rho_logSmoothEuler2D hρ uBar vBar pBar Sρ Su Sv Sp (g i)),
    fun i ↦ (congrArg Real.log (clampMachField2D_p _ _ _ _ _)).trans
      (log_p_logSmoothEuler2D ρBar uBar vBar hp Sρ Su Sv Sp (g i))⟩

end UniformMachClamping

/-! ### 4. Section 4.7 & Appendix B.3.6 Shifted-Softplus Outflow Positivity Postprocessing -/

/-- Shifted softplus positivity map $m_{\min} + \sigma_\beta(z - m_{\min})$ built directly on
`Real.scaledSoftplus`. -/
noncomputable def posShift (β mMin z : ℝ) : ℝ := mMin + Real.scaledSoftplus β (z - mMin)

theorem posShift_def (β mMin z : ℝ) :
    posShift β mMin z = mMin + Real.scaledSoftplus β (z - mMin) := by rfl

@[simp, grind =] theorem posShift_self (β mMin : ℝ) :
    posShift β mMin mMin = mMin + Real.log 2 / β := by
  rw [posShift_def, sub_self, Real.scaledSoftplus_zero]

/-- Coordinatewise outflow primitive-variable postprocessing on `Fin 4 → ℝ`: applies `posShift` to
density (`0`) and pressure (`3`) while leaving velocities (`1`, `2`) unchanged. -/
noncomputable def outflowPostprocessVec (β ρMin pMin : ℝ) (w : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![posShift β ρMin (w 0), w 1, w 2, posShift β pMin (w 3)]

theorem outflowPostprocessVec_def (β ρMin pMin : ℝ) (w : Fin 4 → ℝ) :
    outflowPostprocessVec β ρMin pMin w =
      ![posShift β ρMin (w 0), w 1, w 2, posShift β pMin (w 3)] := by rfl
@[simp, grind =] theorem outflowPostprocessVec_zero (β ρMin pMin : ℝ) (w : Fin 4 → ℝ) :
    outflowPostprocessVec β ρMin pMin w 0 = posShift β ρMin (w 0) := by rfl
@[simp, grind =] theorem outflowPostprocessVec_one (β ρMin pMin : ℝ) (w : Fin 4 → ℝ) :
    outflowPostprocessVec β ρMin pMin w 1 = w 1 := by rfl
@[simp, grind =] theorem outflowPostprocessVec_two (β ρMin pMin : ℝ) (w : Fin 4 → ℝ) :
    outflowPostprocessVec β ρMin pMin w 2 = w 2 := by rfl
@[simp, grind =] theorem outflowPostprocessVec_three (β ρMin pMin : ℝ) (w : Fin 4 → ℝ) :
    outflowPostprocessVec β ρMin pMin w 3 = posShift β pMin (w 3) := by rfl

/-- Outflow primitive-variable postprocessing on `EulerPrim2D`: applies `posShift` to `rho` and
`p` while preserving `u` and `v`. -/
noncomputable def outflowPostprocessPrim (β ρMin pMin : ℝ) (w : EulerPrim2D) : EulerPrim2D :=
  ⟨posShift β ρMin w.rho, w.u, w.v, posShift β pMin w.p⟩

theorem outflowPostprocessPrim_def (β ρMin pMin : ℝ) (w : EulerPrim2D) :
    outflowPostprocessPrim β ρMin pMin w =
      ⟨posShift β ρMin w.rho, w.u, w.v, posShift β pMin w.p⟩ := by rfl
@[simp, grind =] theorem outflowPostprocessPrim_rho (β ρMin pMin : ℝ) (w : EulerPrim2D) :
    (outflowPostprocessPrim β ρMin pMin w).rho = posShift β ρMin w.rho := by rfl
@[simp, grind =] theorem outflowPostprocessPrim_u (β ρMin pMin : ℝ) (w : EulerPrim2D) :
    (outflowPostprocessPrim β ρMin pMin w).u = w.u := by rfl
@[simp, grind =] theorem outflowPostprocessPrim_v (β ρMin pMin : ℝ) (w : EulerPrim2D) :
    (outflowPostprocessPrim β ρMin pMin w).v = w.v := by rfl
@[simp, grind =] theorem outflowPostprocessPrim_p (β ρMin pMin : ℝ) (w : EulerPrim2D) :
    (outflowPostprocessPrim β ρMin pMin w).p = posShift β pMin w.p := by rfl

@[simp, grind =] theorem toVec_outflowPostprocessPrim (β ρMin pMin : ℝ) (w : EulerPrim2D) :
    (outflowPostprocessPrim β ρMin pMin w).toVec = outflowPostprocessVec β ρMin pMin w.toVec := by
  ext i; fin_cases i <;> simp

private lemma add_max_zero_sub (mMin z : ℝ) : mMin + max 0 (z - mMin) = max z mMin := by
  rcases le_total z mMin with h | h
  · rw [max_eq_left (sub_nonpos.mpr h), max_eq_right h, add_zero]
  · rw [max_eq_right (sub_nonneg.mpr h), max_eq_left h, add_sub_cancel]

/-- `posShift β mMin z` strictly exceeds `mMin` for all $\beta > 0$ and $z \in \mathbb{R}$. -/
theorem lt_posShift {β : ℝ} (hβ : 0 < β) (mMin z : ℝ) : mMin < posShift β mMin z := by
  rw [posShift_def]; linarith [Real.scaledSoftplus_pos hβ (z - mMin)]

/-- Strict positivity of `posShift β mMin z` whenever $\beta > 0$ and $m_{\min} > 0$. -/
theorem posShift_pos {β mMin : ℝ} (hβ : 0 < β) (hm : 0 < mMin) (z : ℝ) :
    0 < posShift β mMin z := hm.trans (lt_posShift hβ mMin z)

/-- `posShift β mMin z` strictly exceeds the input `z` for all $\beta > 0$. -/
theorem self_lt_posShift {β : ℝ} (hβ : 0 < β) (mMin z : ℝ) : z < posShift β mMin z := by
  rw [posShift_def]; linarith [(max_lt_iff.mp (Real.max_zero_lt_scaledSoftplus hβ (z - mMin))).2]

/-- `posShift β mMin z` strictly dominates `max z mMin` for all $\beta > 0$. -/
theorem max_lt_posShift {β : ℝ} (hβ : 0 < β) (mMin z : ℝ) : max z mMin < posShift β mMin z :=
  max_lt (self_lt_posShift hβ mMin z) (lt_posShift hβ mMin z)

/-- Sharp uniform upper bound `posShift β mMin z ≤ max z mMin + Real.log 2 / β` for $\beta > 0$. -/
theorem posShift_le_max_add {β : ℝ} (hβ : 0 < β) (mMin z : ℝ) :
    posShift β mMin z ≤ max z mMin + Real.log 2 / β := by
  rw [posShift_def]
  linarith [Real.scaledSoftplus_le_max_zero_add hβ (z - mMin), add_max_zero_sub mMin z]

/-- Pointwise convergence `posShift β mMin z → max z mMin` as $\beta \to +\infty$. -/
theorem tendsto_posShift_atTop (mMin z : ℝ) :
    Tendsto (fun β ↦ posShift β mMin z) atTop (𝓝 (max z mMin)) := by
  rw [← add_max_zero_sub mMin z]
  exact tendsto_const_nhds.add (Real.tendsto_scaledSoftplus_atTop (z - mMin))

/-- Strict monotonicity of `posShift β mMin` on $\mathbb{R}$ for $\beta > 0$. -/
theorem strictMono_posShift {β : ℝ} (hβ : 0 < β) (mMin : ℝ) : StrictMono (posShift β mMin) :=
  fun _ _ h ↦ by
    rw [posShift_def, posShift_def]
    linarith [Real.strictMono_scaledSoftplus hβ (sub_lt_sub_right h mMin)]

/-- Global $C^n$ smoothness (including $C^\infty$ for $n = \top$) of `posShift β mMin`. -/
theorem contDiff_posShift (β mMin : ℝ) (n : WithTop ℕ∞) : ContDiff ℝ n (posShift β mMin) :=
  contDiff_const.add ((Real.contDiff_scaledSoftplus β n).comp (contDiff_id.sub contDiff_const))

/-- Global `1`-Lipschitz continuity of `posShift β mMin` for $\beta > 0$. -/
theorem lipschitzWith_posShift {β : ℝ} (hβ : 0 < β) (mMin : ℝ) :
    LipschitzWith 1 (posShift β mMin) := by
  intro x y
  rw [posShift_def, posShift_def, edist_add_left]
  simpa only [one_mul, edist_sub_right] using
    (Real.lipschitzWith_scaledSoftplus hβ) (x - mMin) (y - mMin)

/-- Outflow shifted-softplus positivity preservation: for any $\beta > 0$, $\rho_{\min} > 0$,
$p_{\min} > 0$, and arbitrary unconstrained prediction `w : EulerPrim2D`,
`outflowPostprocessPrim β ρMin pMin w` is physically admissible and strictly satisfies
$\rho > \rho_{\min}$ and $p > p_{\min}$. -/
theorem isPhysical_outflowPostprocessPrim {β ρMin pMin : ℝ} (hβ : 0 < β) (hρ : 0 < ρMin)
    (hp : 0 < pMin) (w : EulerPrim2D) :
    (outflowPostprocessPrim β ρMin pMin w).IsPhysical ∧
      ρMin < (outflowPostprocessPrim β ρMin pMin w).rho ∧
      pMin < (outflowPostprocessPrim β ρMin pMin w).p := by
  have hρ_lt : ρMin < (outflowPostprocessPrim β ρMin pMin w).rho := lt_posShift hβ ρMin w.rho
  have hp_lt : pMin < (outflowPostprocessPrim β ρMin pMin w).p := lt_posShift hβ pMin w.p
  exact ⟨(EulerPrim2D.isPhysical_iff _).mpr ⟨hρ.trans hρ_lt, hp.trans hp_lt⟩, hρ_lt, hp_lt⟩

/-- Concrete outflow positivity guarantee at the paper's benchmark hyperparameters
$\beta = 100$, $\rho_{\min} = 10^{-6}$, $p_{\min} = 10^{-8}$ for every unconstrained raw state
`w` (including negative raw density and pressure). -/
theorem isPhysical_outflowPostprocessPrim_benchmark (w : EulerPrim2D) :
    (outflowPostprocessPrim 100 ((10 : ℝ)⁻¹ ^ 6) ((10 : ℝ)⁻¹ ^ 8) w).IsPhysical ∧
      (10 : ℝ)⁻¹ ^ 6 < (outflowPostprocessPrim 100 ((10 : ℝ)⁻¹ ^ 6) ((10 : ℝ)⁻¹ ^ 8) w).rho ∧
      (10 : ℝ)⁻¹ ^ 8 < (outflowPostprocessPrim 100 ((10 : ℝ)⁻¹ ^ 6) ((10 : ℝ)⁻¹ ^ 8) w).p :=
  isPhysical_outflowPostprocessPrim (by norm_num) (by positivity) (by positivity) w

end Euler

end Papers.arxiv_2606_18221
