module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manh Tuan Hoang, "A Mathematical Study of
   an SIS Epidemic Model: Global Asymptotic Stability Analysis and Construction of Nonstandard
   Numerical Schemes", arXiv:2609.29567v1, https://arxiv.org/abs/2609.29567v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.PlanarEquilibrium

import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# SIS Epidemic Model with Saturating Contact Rate: Carrier, Equilibria, and Feasible Region

This module formalizes the continuous-time susceptible–infectious–susceptible (SIS) epidemic
model with saturating contact rate introduced in Lan et al. (2019) and studied in Section 2 of
Manh Tuan Hoang, *A Mathematical Study of an SIS Epidemic Model: Global Asymptotic Stability
Analysis and Construction of Nonstandard Numerical Schemes* (`arXiv:2609.29567v1`), together with
its $(I, N)$ coordinate transformation, disease-free and endemic equilibria, basic reproduction
number $\mathcal{R}_0$, and positively invariant compact feasible region $\Omega$.

## Main declarations

* `Papers.arxiv_2609_29567.SISParams`: positive epidemiological parameters
  $(\Lambda, \mu, \delta, \gamma, \beta, b)$.
* `Papers.arxiv_2609_29567.satDenom`, `Papers.arxiv_2609_29567.contactRate`,
  `Papers.arxiv_2609_29567.satRatio`: saturating contact denominator
  $h(N) = 1 + bN + \sqrt{1+2bN}$, contact rate $C(N) = bN / h(N)$, and strictly increasing ratio
  $N / h(N)$.
* `Papers.arxiv_2609_29567.sisField`, `Papers.arxiv_2609_29567.sisINField`,
  `Papers.arxiv_2609_29567.siToIN`: planar vector fields in $(S, I)$ and $(I, N)$ coordinates
  and their linear conjugacy.
* `Papers.arxiv_2609_29567.basicReproNumber`, `Papers.arxiv_2609_29567.dfe`,
  `Papers.arxiv_2609_29567.dfeIN`, `Papers.arxiv_2609_29567.dee`,
  `Papers.arxiv_2609_29567.deeIN`, `Papers.arxiv_2609_29567.existsUnique_dee`:
  basic reproduction number $\mathcal{R}_0$, disease-free equilibrium $E_0$, and existence and
  uniqueness of the disease-endemic equilibrium $E_*$ for $\mathcal{R}_0 > 1$.
* `Papers.arxiv_2609_29567.nonnegQuadrant`, `Papers.arxiv_2609_29567.feasibleRegion`,
  `Papers.arxiv_2609_29567.feasibleRegionIN`: positive invariance and asymptotic total-population
  bounds.

## Source correspondence

- Compiled source: `Hoang_BookChapter_August2026.tex`
  (`arXiv:2609.29567v1`):
  - Section 1 (Eq. (1.1), lines 159–184): `SISParams`, `satDenom`, `contactRate`, `sisField`,
    `basicReproNumber`.
  - Section 2 (lines 220–255, Eq. (2.3) lines 296–302): `dfe`, `dee`, `existsUnique_dee`,
    `sisINField`, `siToIN`, `feasibleRegion`, `nonnegQuadrant`, total-population differential
    inequalities and asymptotic bounds.

## Formalization Notes

None.
-/

public section

open Filter Metric Set Topology

namespace Papers.arxiv_2609_29567

/-! ### 1. Epidemiological Parameters and Saturating Contact Rate -/

/-- Epidemiological parameters of the SIS epidemic model with saturating contact rate:
recruitment rate `Λ > 0`, natural death rate `μ > 0`, disease-induced death rate `δ > 0`,
recovery rate `γ ≥ 0`, transmission coefficient `β > 0`, and saturation parameter `b > 0`. -/
structure SISParams where
  /-- Recruitment rate `Λ > 0`. -/
  Λ : ℝ
  /-- Natural death rate `μ > 0`. -/
  μ : ℝ
  /-- Disease-induced death rate `δ > 0`. -/
  δ : ℝ
  /-- Recovery rate `γ ≥ 0`. -/
  γ : ℝ
  /-- Transmission coefficient `β > 0`. -/
  β : ℝ
  /-- Contact saturation parameter `b > 0`. -/
  b : ℝ
  /-- Positivity of recruitment rate `Λ`. -/
  Λ_pos : 0 < Λ
  /-- Positivity of natural death rate `μ`. -/
  μ_pos : 0 < μ
  /-- Positivity of disease-induced death rate `δ`. -/
  δ_pos : 0 < δ
  /-- Nonnegativity of recovery rate `γ`. -/
  γ_nonneg : 0 ≤ γ
  /-- Positivity of transmission coefficient `β`. -/
  β_pos : 0 < β
  /-- Positivity of saturation parameter `b`. -/
  b_pos : 0 < b

/-- Auxiliary denominator function `h(N) = 1 + b * N + √(1 + 2 * b * N)` in the saturating
contact rate. -/
@[expose] noncomputable def satDenom (b N : ℝ) : ℝ :=
  1 + b * N + Real.sqrt (1 + 2 * b * N)

theorem satDenom_def (b N : ℝ) :
    satDenom b N = 1 + b * N + Real.sqrt (1 + 2 * b * N) := rfl

@[simp] theorem satDenom_apply (b N : ℝ) :
    satDenom b N = 1 + b * N + Real.sqrt (1 + 2 * b * N) := rfl

/-- Saturating contact rate function `C(N) = b * N / h(N)`. -/
@[expose] noncomputable def contactRate (b N : ℝ) : ℝ :=
  b * N / satDenom b N

theorem contactRate_def (b N : ℝ) :
    contactRate b N = b * N / satDenom b N := rfl

@[simp] theorem contactRate_apply (b N : ℝ) :
    contactRate b N = b * N / satDenom b N := rfl

/-- Ratio `N / h(N)` appearing in the incidence term `β * S * I / h(N)`. -/
@[expose] noncomputable def satRatio (b N : ℝ) : ℝ :=
  N / satDenom b N

theorem satRatio_def (b N : ℝ) :
    satRatio b N = N / satDenom b N := rfl

@[simp] theorem satRatio_apply (b N : ℝ) :
    satRatio b N = N / satDenom b N := rfl

theorem two_le_satDenom {b N : ℝ} (hb : 0 < b) (hN : 0 ≤ N) :
    2 ≤ satDenom b N := by
  have h1 : 1 ≤ 1 + 2 * b * N := by nlinarith
  have h2 : 1 ≤ Real.sqrt (1 + 2 * b * N) :=
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + 2 * b * N) := Real.sqrt_le_sqrt h1
  rw [satDenom_apply]
  nlinarith

theorem satDenom_pos {b N : ℝ} (hb : 0 < b) (hN : 0 ≤ N) :
    0 < satDenom b N :=
  lt_of_lt_of_le (by norm_num) (two_le_satDenom hb hN)

theorem satDenom_ne_zero {b N : ℝ} (hb : 0 < b) (hN : 0 ≤ N) :
    satDenom b N ≠ 0 :=
  (satDenom_pos hb hN).ne'

/-- Derivative of `N ↦ satDenom b N` on `Ioi (-(1 / (2 * b)))`. -/
theorem hasDerivAt_satDenom {b N : ℝ} (hb : 0 < b) (hN : 0 < 1 + 2 * b * N) :
    HasDerivAt (satDenom b) (b + b / Real.sqrt (1 + 2 * b * N)) N := by
  have hlin : HasDerivAt (fun x : ℝ ↦ 1 + 2 * b * x) (2 * b) N := by
    simpa using ((hasDerivAt_id N).const_mul (2 * b)).const_add (1 : ℝ)
  have hsq : HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 + 2 * b * x))
      ((2 * b) / (2 * Real.sqrt (1 + 2 * b * N))) N :=
    hlin.sqrt hN.ne'
  have haff : HasDerivAt (fun x : ℝ ↦ 1 + b * x) b N := by
    simpa using ((hasDerivAt_id N).const_mul b).const_add (1 : ℝ)
  have hsum := haff.add hsq
  have hcoeff : (2 * b) / (2 * Real.sqrt (1 + 2 * b * N)) = b / Real.sqrt (1 + 2 * b * N) := by
    field_simp
  rwa [hcoeff] at hsum

/-- `N ↦ N / h(N)` is strictly increasing on `[0, ∞)` for `b > 0`. -/
theorem strictMonoOn_satRatio {b : ℝ} (hb : 0 < b) :
    StrictMonoOn (satRatio b) (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ ?_
  · intro N hN
    have hN0 : 0 ≤ N := hN
    have hrad : 0 < 1 + 2 * b * N := by nlinarith
    have hd := (hasDerivAt_id N).div (hasDerivAt_satDenom hb hrad)
      (satDenom_ne_zero hb hN0)
    exact hd.continuousAt.continuousWithinAt
  · intro N hN
    rw [interior_Ici] at hN
    have hN0 : 0 ≤ N := hN.le
    have hrad : 0 < 1 + 2 * b * N := by nlinarith
    have hd := (hasDerivAt_id N).div (hasDerivAt_satDenom hb hrad)
      (satDenom_ne_zero hb hN0)
    change 0 < deriv (id / satDenom b) N
    rw [hd.deriv]
    have hsqrt_pos : 0 < Real.sqrt (1 + 2 * b * N) := Real.sqrt_pos.mpr hrad
    have hden_pos : 0 < satDenom b N := satDenom_pos hb hN0
    have hnum_pos : 0 < 1 * satDenom b N - id N * (b + b / Real.sqrt (1 + 2 * b * N)) := by
      rw [satDenom_apply, id_eq]
      have hsq : Real.sqrt (1 + 2 * b * N) ^ 2 = 1 + 2 * b * N := Real.sq_sqrt hrad.le
      have hkey : (1 + Real.sqrt (1 + 2 * b * N)) * Real.sqrt (1 + 2 * b * N) - b * N =
          Real.sqrt (1 + 2 * b * N) + (1 + b * N) := by
        nlinarith
      have hrhs : 0 < (Real.sqrt (1 + 2 * b * N) + (1 + b * N)) / Real.sqrt (1 + 2 * b * N) := by
        positivity
      have heq : 1 * (1 + b * N + Real.sqrt (1 + 2 * b * N)) -
          N * (b + b / Real.sqrt (1 + 2 * b * N)) =
          (Real.sqrt (1 + 2 * b * N) + (1 + b * N)) / Real.sqrt (1 + 2 * b * N) := by
        field_simp
        ring_nf at hkey ⊢
        linarith
      rw [heq]
      exact hrhs
    exact div_pos hnum_pos (sq_pos_of_pos hden_pos)

theorem satRatio_lt_satRatio {b N₁ N₂ : ℝ} (hb : 0 < b) (hN₁ : 0 ≤ N₁) (hlt : N₁ < N₂) :
    satRatio b N₁ < satRatio b N₂ :=
  strictMonoOn_satRatio hb hN₁ (le_trans hN₁ hlt.le) hlt

theorem satRatio_le_satRatio {b N₁ N₂ : ℝ} (hb : 0 < b) (hN₁ : 0 ≤ N₁) (hle : N₁ ≤ N₂) :
    satRatio b N₁ ≤ satRatio b N₂ :=
  (strictMonoOn_satRatio hb).monotoneOn hN₁ (le_trans hN₁ hle) hle

/-! ### 2. Continuous-Time SIS Vector Fields and Coordinate Conjugacy -/

/-- Right-hand side `(F(S, I), G(S, I))` of the SIS epidemic model in `(S, I)` coordinates. -/
@[expose] noncomputable def sisField (p : SISParams) (x : ℝ × ℝ) : ℝ × ℝ :=
  (p.Λ - p.β * x.1 * x.2 / satDenom p.b (x.1 + x.2) - p.μ * x.1 + p.γ * x.2,
   p.β * x.1 * x.2 / satDenom p.b (x.1 + x.2) - (p.μ + p.δ + p.γ) * x.2)

theorem sisField_def (p : SISParams) :
    sisField p = fun x ↦
      (p.Λ - p.β * x.1 * x.2 / satDenom p.b (x.1 + x.2) - p.μ * x.1 + p.γ * x.2,
       p.β * x.1 * x.2 / satDenom p.b (x.1 + x.2) - (p.μ + p.δ + p.γ) * x.2) := rfl

@[simp] theorem sisField_fst (p : SISParams) (S I : ℝ) :
    (sisField p (S, I)).1 = p.Λ - p.β * S * I / satDenom p.b (S + I) - p.μ * S + p.γ * I := rfl

@[simp] theorem sisField_snd (p : SISParams) (S I : ℝ) :
    (sisField p (S, I)).2 = p.β * S * I / satDenom p.b (S + I) - (p.μ + p.δ + p.γ) * I := rfl

/-- Transformed vector field `(f(I, N), g(I, N))` in `(I, N)` coordinates where `N = S + I`. -/
@[expose] noncomputable def sisINField (p : SISParams) (y : ℝ × ℝ) : ℝ × ℝ :=
  (p.β * (y.2 - y.1) * y.1 / satDenom p.b y.2 - (p.μ + p.δ + p.γ) * y.1,
   p.Λ - p.μ * y.2 - p.δ * y.1)

theorem sisINField_def (p : SISParams) :
    sisINField p = fun y ↦
      (p.β * (y.2 - y.1) * y.1 / satDenom p.b y.2 - (p.μ + p.δ + p.γ) * y.1,
       p.Λ - p.μ * y.2 - p.δ * y.1) := rfl

@[simp] theorem sisINField_fst (p : SISParams) (I N : ℝ) :
    (sisINField p (I, N)).1 = p.β * (N - I) * I / satDenom p.b N - (p.μ + p.δ + p.γ) * I := rfl

@[simp] theorem sisINField_snd (p : SISParams) (I N : ℝ) :
    (sisINField p (I, N)).2 = p.Λ - p.μ * N - p.δ * I := rfl

/-- Continuous linear equivalence `(S, I) ↦ (I, S + I)` relating `(S, I)` and `(I, N)`. -/
@[expose] def siToIN : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) where
  toLinearEquiv :=
    { toFun := fun x ↦ (x.2, x.1 + x.2)
      invFun := fun y ↦ (y.2 - y.1, y.1)
      left_inv := fun ⟨S, I⟩ ↦ Prod.ext (add_sub_cancel_right S I) rfl
      right_inv := fun ⟨I, N⟩ ↦ Prod.ext rfl (sub_add_cancel N I)
      map_add' := fun x₁ x₂ ↦ Prod.ext rfl (by dsimp; ring)
      map_smul' := fun c x ↦ Prod.ext rfl (by dsimp; ring) }
  continuous_toFun := continuous_snd.prodMk (continuous_fst.add continuous_snd)
  continuous_invFun := (continuous_snd.sub continuous_fst).prodMk continuous_fst

@[simp] theorem siToIN_apply (x : ℝ × ℝ) : siToIN x = (x.2, x.1 + x.2) := rfl

@[simp] theorem siToIN_symm_apply (y : ℝ × ℝ) : siToIN.symm y = (y.2 - y.1, y.1) := rfl

theorem siToIN_conj_sisField (p : SISParams) (y : ℝ × ℝ) :
    siToIN (sisField p (siToIN.symm y)) = sisINField p y := by
  rcases y with ⟨I, N⟩
  ext <;> simp; ring

theorem sisField_conj_sisINField (p : SISParams) (x : ℝ × ℝ) :
    siToIN.symm (sisINField p (siToIN x)) = sisField p x := by
  rcases x with ⟨S, I⟩
  ext <;> simp; ring

theorem sisINField_contDiffOn (p : SISParams) :
    ContDiffOn ℝ 2 (sisINField p) {y : ℝ × ℝ | -(1 / (2 * p.b)) < y.2} := by
  have hopen : IsOpen {y : ℝ × ℝ | -(1 / (2 * p.b)) < y.2} :=
    isOpen_lt continuous_const continuous_snd
  have hb := p.b_pos
  have hrad : ContDiffOn ℝ 2 (fun y : ℝ × ℝ ↦ 1 + 2 * p.b * y.2)
      {y : ℝ × ℝ | -(1 / (2 * p.b)) < y.2} :=
    (contDiff_const.add (contDiff_const.mul contDiff_snd)).contDiffOn
  have hsqrt : ContDiffOn ℝ 2 (fun y : ℝ × ℝ ↦ Real.sqrt (1 + 2 * p.b * y.2))
      {y : ℝ × ℝ | -(1 / (2 * p.b)) < y.2} := by
    refine ContDiffOn.sqrt hrad fun y hy ↦ ?_
    have hy' : -(1 / (2 * p.b)) < y.2 := hy
    have hmul : -1 < 2 * p.b * y.2 := by
      have h1 := mul_lt_mul_of_pos_left hy' (by positivity : 0 < 2 * p.b)
      have h2 : 2 * p.b * -(1 / (2 * p.b)) = -1 := by field_simp
      linarith
    linarith
  have hden : ContDiffOn ℝ 2 (fun y : ℝ × ℝ ↦ satDenom p.b y.2)
      {y : ℝ × ℝ | -(1 / (2 * p.b)) < y.2} :=
    ((contDiff_const.add (contDiff_const.mul contDiff_snd)).contDiffOn).add hsqrt
  have hden_ne : ∀ y ∈ {y : ℝ × ℝ | -(1 / (2 * p.b)) < y.2}, satDenom p.b y.2 ≠ 0 := by
    intro y hy
    have hy' : -(1 / (2 * p.b)) < y.2 := hy
    have hmul : -1 < 2 * p.b * y.2 := by
      have h1 := mul_lt_mul_of_pos_left hy' (by positivity : 0 < 2 * p.b)
      have h2 : 2 * p.b * -(1 / (2 * p.b)) = -1 := by field_simp
      linarith
    have hsq0 : 0 ≤ Real.sqrt (1 + 2 * p.b * y.2) := Real.sqrt_nonneg _
    rw [satDenom_apply]
    linarith
  have hnum : ContDiffOn ℝ 2 (fun y : ℝ × ℝ ↦ p.β * (y.2 - y.1) * y.1)
      {y : ℝ × ℝ | -(1 / (2 * p.b)) < y.2} :=
    ((contDiff_const.mul (contDiff_snd.sub contDiff_fst)).mul contDiff_fst).contDiffOn
  have h1 : ContDiffOn ℝ 2 (fun y : ℝ × ℝ ↦ (sisINField p y).1)
      {y : ℝ × ℝ | -(1 / (2 * p.b)) < y.2} :=
    (hnum.div hden hden_ne).sub ((contDiff_const.mul contDiff_fst).contDiffOn)
  have h2 : ContDiffOn ℝ 2 (fun y : ℝ × ℝ ↦ (sisINField p y).2)
      {y : ℝ × ℝ | -(1 / (2 * p.b)) < y.2} :=
    ((contDiff_const.sub (contDiff_const.mul contDiff_snd)).sub
      (contDiff_const.mul contDiff_fst)).contDiffOn
  exact h1.prodMk h2

/-! ### 3. Basic Reproduction Number and Equilibria -/

/-- Basic reproduction number
`ℛ₀ = Λ * β / (μ * (μ + δ + γ) * h(Λ / μ))`. -/
@[expose] noncomputable def basicReproNumber (p : SISParams) : ℝ :=
  p.Λ * p.β / (p.μ * (p.μ + p.δ + p.γ) * satDenom p.b (p.Λ / p.μ))

theorem basicReproNumber_def (p : SISParams) :
    basicReproNumber p = p.Λ * p.β / (p.μ * (p.μ + p.δ + p.γ) * satDenom p.b (p.Λ / p.μ)) := rfl

@[simp] theorem basicReproNumber_apply (p : SISParams) :
    basicReproNumber p = p.Λ * p.β / (p.μ * (p.μ + p.δ + p.γ) * satDenom p.b (p.Λ / p.μ)) := rfl

theorem basicReproNumber_pos (p : SISParams) : 0 < basicReproNumber p := by
  have hΛ := p.Λ_pos
  have hμ := p.μ_pos
  have hδ := p.δ_pos
  have hγ := p.γ_nonneg
  have hβ := p.β_pos
  have hden := satDenom_pos p.b_pos (div_nonneg hΛ.le hμ.le)
  rw [basicReproNumber_apply]
  positivity

theorem basicReproNumber_lt_one_iff (p : SISParams) :
    basicReproNumber p < 1 ↔
      p.β * satRatio p.b (p.Λ / p.μ) < p.μ + p.δ + p.γ := by
  have hΛ := p.Λ_pos
  have hμ := p.μ_pos
  have hδ := p.δ_pos
  have hγ := p.γ_nonneg
  have hden := satDenom_pos p.b_pos (div_nonneg hΛ.le hμ.le)
  have h1 : 0 < p.μ * (p.μ + p.δ + p.γ) * satDenom p.b (p.Λ / p.μ) := by positivity
  rw [basicReproNumber_apply, satRatio_apply, div_lt_one h1, mul_div_assoc', div_lt_iff₀ hden,
    mul_div_assoc', div_lt_iff₀ hμ]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

theorem one_lt_basicReproNumber_iff (p : SISParams) :
    1 < basicReproNumber p ↔
      p.μ + p.δ + p.γ < p.β * satRatio p.b (p.Λ / p.μ) := by
  have hΛ := p.Λ_pos
  have hμ := p.μ_pos
  have hδ := p.δ_pos
  have hγ := p.γ_nonneg
  have hden := satDenom_pos p.b_pos (div_nonneg hΛ.le hμ.le)
  have h1 : 0 < p.μ * (p.μ + p.δ + p.γ) * satDenom p.b (p.Λ / p.μ) := by positivity
  rw [basicReproNumber_apply, satRatio_apply, one_lt_div h1, mul_div_assoc', lt_div_iff₀ hden,
    mul_div_assoc', lt_div_iff₀ hμ]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/-- Disease-free equilibrium (DFE) `E₀ = (Λ / μ, 0)` in `(S, I)` coordinates. -/
@[expose] noncomputable def dfe (p : SISParams) : ℝ × ℝ :=
  (p.Λ / p.μ, 0)

@[simp] theorem dfe_fst (p : SISParams) : (dfe p).1 = p.Λ / p.μ := rfl

@[simp] theorem dfe_snd (p : SISParams) : (dfe p).2 = 0 := rfl

/-- Disease-free equilibrium `Ê₀ = (0, Λ / μ)` in `(I, N)` coordinates. -/
@[expose] noncomputable def dfeIN (p : SISParams) : ℝ × ℝ :=
  (0, p.Λ / p.μ)

@[simp] theorem dfeIN_fst (p : SISParams) : (dfeIN p).1 = 0 := rfl

@[simp] theorem dfeIN_snd (p : SISParams) : (dfeIN p).2 = p.Λ / p.μ := rfl

theorem siToIN_dfe (p : SISParams) : siToIN (dfe p) = dfeIN p := by
  ext <;> simp

@[simp] theorem sisField_dfe (p : SISParams) : sisField p (dfe p) = 0 := by
  ext <;> dsimp [sisField, dfe] <;> field_simp [p.μ_pos.ne'] <;> ring

@[simp] theorem sisINField_dfeIN (p : SISParams) : sisINField p (dfeIN p) = 0 := by
  ext <;> dsimp [sisINField, dfeIN] <;> field_simp [p.μ_pos.ne'] <;> ring

/-- Existence and uniqueness of the positive disease-endemic equilibrium (DEE) `E_* = (S_*, I_*)`
with `S_* > 0, I_* > 0` whenever `ℛ₀ > 1` (and non-existence when `ℛ₀ ≤ 1`). -/
theorem existsUnique_dee_iff (p : SISParams) :
    (∃! E : ℝ × ℝ, 0 < E.1 ∧ 0 < E.2 ∧ sisField p E = 0) ↔ 1 < basicReproNumber p := by
  have hΛ := p.Λ_pos
  have hμ := p.μ_pos
  have hδ := p.δ_pos
  have hγ := p.γ_nonneg
  have hβ := p.β_pos
  have hb := p.b_pos
  have hN0_pos : 0 < p.Λ / p.μ := div_pos hΛ hμ
  have hNmin_pos : 0 < p.Λ / (p.μ + p.δ) := by positivity
  have hNmin_lt_N0 : p.Λ / (p.μ + p.δ) < p.Λ / p.μ :=
    div_lt_div_of_pos_left hΛ hμ (by linarith)
  have hchar : ∀ E : ℝ × ℝ, (0 < E.1 ∧ 0 < E.2 ∧ sisField p E = 0) ↔
      (E.1 + E.2 ∈ Ioo (p.Λ / (p.μ + p.δ)) (p.Λ / p.μ) ∧
       E.1 = ((p.μ + p.δ) * (E.1 + E.2) - p.Λ) / p.δ ∧
       E.2 = (p.Λ - p.μ * (E.1 + E.2)) / p.δ ∧
       p.β * ((p.μ + p.δ) * (E.1 + E.2) - p.Λ) / p.δ =
         (p.μ + p.δ + p.γ) * satDenom p.b (E.1 + E.2)) := by
    intro E
    rcases E with ⟨S, I⟩
    dsimp only
    constructor
    · rintro ⟨hS, hI, heq⟩
      have h1 : p.Λ - p.β * S * I / satDenom p.b (S + I) - p.μ * S + p.γ * I = 0 :=
        congrArg Prod.fst heq
      have h2 : p.β * S * I / satDenom p.b (S + I) - (p.μ + p.δ + p.γ) * I = 0 :=
        congrArg Prod.snd heq
      have hsum : p.Λ - p.μ * (S + I) - p.δ * I = 0 := by linarith
      have hI_eq : I = (p.Λ - p.μ * (S + I)) / p.δ := by
        rw [eq_div_iff hδ.ne']; linarith
      have hS_eq : S = ((p.μ + p.δ) * (S + I) - p.Λ) / p.δ := by
        rw [eq_div_iff hδ.ne']; linarith
      have hN_gt : p.Λ / (p.μ + p.δ) < S + I := by
        rw [div_lt_iff₀ (by positivity)]; nlinarith
      have hN_lt : S + I < p.Λ / p.μ := by
        rw [lt_div_iff₀ hμ]; nlinarith
      have hden := satDenom_pos hb (by linarith : 0 ≤ S + I)
      have h2' : p.β * S / satDenom p.b (S + I) = p.μ + p.δ + p.γ := by
        have hmul : (p.β * S / satDenom p.b (S + I) - (p.μ + p.δ + p.γ)) * I = 0 := by
          linarith [show p.β * S * I / satDenom p.b (S + I) =
            (p.β * S / satDenom p.b (S + I)) * I by ring]
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hI.ne')
      refine ⟨⟨hN_gt, hN_lt⟩, hS_eq, hI_eq, ?_⟩
      rw [div_eq_iff hden.ne'] at h2'
      calc p.β * ((p.μ + p.δ) * (S + I) - p.Λ) / p.δ
          = p.β * (((p.μ + p.δ) * (S + I) - p.Λ) / p.δ) := by ring
        _ = p.β * S := by rw [← hS_eq]
        _ = (p.μ + p.δ + p.γ) * satDenom p.b (S + I) := h2'
    · rintro ⟨⟨hN_gt, hN_lt⟩, hS_eq, hI_eq, hroot⟩
      have hS : 0 < S := by
        rw [hS_eq]; apply div_pos _ hδ
        rw [div_lt_iff₀ (by positivity)] at hN_gt; linarith
      have hI : 0 < I := by
        rw [hI_eq]; apply div_pos _ hδ
        rw [lt_div_iff₀ hμ] at hN_lt; linarith
      have hden := satDenom_pos hb (by linarith : 0 ≤ S + I)
      have h2' : p.β * S / satDenom p.b (S + I) = p.μ + p.δ + p.γ := by
        rw [div_eq_iff hden.ne']
        calc p.β * S = p.β * (((p.μ + p.δ) * (S + I) - p.Λ) / p.δ) := by rw [← hS_eq]
          _ = p.β * ((p.μ + p.δ) * (S + I) - p.Λ) / p.δ := by ring
          _ = (p.μ + p.δ + p.γ) * satDenom p.b (S + I) := hroot
      refine ⟨hS, hI, Prod.ext ?_ ?_⟩
      · simp only [Prod.fst_zero, sisField_fst]
        have hterm : p.β * S * I / satDenom p.b (S + I) = (p.μ + p.δ + p.γ) * I := by
          calc p.β * S * I / satDenom p.b (S + I)
              = (p.β * S / satDenom p.b (S + I)) * I := by ring
            _ = (p.μ + p.δ + p.γ) * I := by rw [h2']
        have hδI : p.δ * I = p.Λ - p.μ * (S + I) := by
          have hmul : p.δ * I = p.δ * ((p.Λ - p.μ * (S + I)) / p.δ) :=
            congrArg (fun z ↦ p.δ * z) hI_eq
          rwa [mul_div_cancel₀ _ hδ.ne'] at hmul
        calc p.Λ - p.β * S * I / satDenom p.b (S + I) - p.μ * S + p.γ * I
            = p.Λ - (p.μ + p.δ + p.γ) * I - p.μ * S + p.γ * I := by rw [hterm]
          _ = p.Λ - p.μ * (S + I) - p.δ * I := by ring
          _ = 0 := by linarith
      · simp only [Prod.snd_zero, sisField_snd]
        have hterm : p.β * S * I / satDenom p.b (S + I) = (p.μ + p.δ + p.γ) * I := by
          calc p.β * S * I / satDenom p.b (S + I)
              = (p.β * S / satDenom p.b (S + I)) * I := by ring
            _ = (p.μ + p.δ + p.γ) * I := by rw [h2']
        linarith
  let Φ : ℝ → ℝ := fun N ↦
    p.β * ((p.μ + p.δ) * N - p.Λ) / (p.δ * satDenom p.b N)
  have hΦ_mono : StrictMonoOn Φ (Ici (p.Λ / (p.μ + p.δ))) := by
    intro N₁ hN₁ N₂ hN₂ hlt
    have hN₁0 : 0 ≤ N₁ := le_trans hNmin_pos.le hN₁
    have hN₂0 : 0 ≤ N₂ := le_trans hNmin_pos.le hN₂
    have hd₁ := satDenom_pos hb hN₁0
    have hd₂ := satDenom_pos hb hN₂0
    have hrat : satRatio p.b N₁ < satRatio p.b N₂ := satRatio_lt_satRatio hb hN₁0 hlt
    rw [satRatio_apply, satRatio_apply, div_lt_div_iff₀ hd₁ hd₂] at hrat
    simp only [Φ]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hden_le : satDenom p.b N₁ ≤ satDenom p.b N₂ := by
      rw [satDenom_apply, satDenom_apply]
      gcongr
    have hcross : ((p.μ + p.δ) * N₁ - p.Λ) * satDenom p.b N₂ <
        ((p.μ + p.δ) * N₂ - p.Λ) * satDenom p.b N₁ := by
      nlinarith
    have hmul := mul_lt_mul_of_pos_left hcross (mul_pos hβ hδ)
    linarith
  constructor
  · rintro ⟨E, ⟨hS, hI, heq⟩, _⟩
    obtain ⟨⟨hN_gt, hN_lt⟩, _, _, hroot⟩ := (hchar E).mp ⟨hS, hI, heq⟩
    have hN0_nonneg : 0 ≤ E.1 + E.2 := by linarith
    have hden := satDenom_pos hb hN0_nonneg
    have hΦ_eq : Φ (E.1 + E.2) = p.μ + p.δ + p.γ := by
      simp only [Φ]
      rw [div_eq_iff (mul_pos hδ hden).ne']
      rw [div_eq_iff hδ.ne'] at hroot
      linarith
    have hΦ_lt : Φ (E.1 + E.2) < Φ (p.Λ / p.μ) :=
      hΦ_mono hN_gt.le hNmin_lt_N0.le hN_lt
    have hΦ_N0 : Φ (p.Λ / p.μ) = p.β * satRatio p.b (p.Λ / p.μ) := by
      simp only [Φ, satRatio_apply]; field_simp [hμ.ne', hδ.ne']; ring
    rw [one_lt_basicReproNumber_iff]
    linarith
  · intro hR0
    rw [one_lt_basicReproNumber_iff] at hR0
    have hΦ_left : Φ (p.Λ / (p.μ + p.δ)) = 0 := by
      simp only [Φ]
      have hnum : (p.μ + p.δ) * (p.Λ / (p.μ + p.δ)) - p.Λ = 0 := by
        field_simp [(by positivity : p.μ + p.δ ≠ 0)]; ring
      simp [hnum]
    have hΦ_right : Φ (p.Λ / p.μ) = p.β * satRatio p.b (p.Λ / p.μ) := by
      simp only [Φ, satRatio_apply]; field_simp [hμ.ne', hδ.ne']; ring
    have hΦ_cont : ContinuousOn Φ (Icc (p.Λ / (p.μ + p.δ)) (p.Λ / p.μ)) := by
      refine ContinuousOn.div ?_ ?_ ?_
      · exact (continuous_const.mul ((continuous_const.mul continuous_id).sub
          continuous_const)).continuousOn
      · refine continuous_const.continuousOn.mul ?_
        have hrad : ContinuousOn (fun N ↦ 1 + 2 * p.b * N)
            (Icc (p.Λ / (p.μ + p.δ)) (p.Λ / p.μ)) :=
          (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
        exact ((continuous_const.add (continuous_const.mul continuous_id)).continuousOn).add
          (Real.continuous_sqrt.comp_continuousOn hrad)
      · intro N hN
        have hN0 : 0 ≤ N := le_trans hNmin_pos.le hN.1
        exact (mul_pos hδ (satDenom_pos hb hN0)).ne'
    have hmem : p.μ + p.δ + p.γ ∈ Ioo (Φ (p.Λ / (p.μ + p.δ))) (Φ (p.Λ / p.μ)) := by
      rw [hΦ_left, hΦ_right]
      exact ⟨by positivity, hR0⟩
    obtain ⟨N_star, hN_mem, hN_eq⟩ := intermediate_value_Ioo hNmin_lt_N0.le hΦ_cont hmem
    let S_star := ((p.μ + p.δ) * N_star - p.Λ) / p.δ
    let I_star := (p.Λ - p.μ * N_star) / p.δ
    have hSI_sum : S_star + I_star = N_star := by
      dsimp [S_star, I_star]; field_simp [hδ.ne']; ring
    have hN_nonneg : 0 ≤ N_star := le_trans hNmin_pos.le hN_mem.1.le
    have hden := satDenom_pos hb hN_nonneg
    have hroot : p.β * ((p.μ + p.δ) * N_star - p.Λ) / p.δ =
        (p.μ + p.δ + p.γ) * satDenom p.b N_star := by
      simp only [Φ] at hN_eq
      rw [div_eq_iff (mul_pos hδ hden).ne'] at hN_eq
      rw [div_eq_iff hδ.ne']
      linarith
    refine ⟨(S_star, I_star), (hchar (S_star, I_star)).mpr ?_, ?_⟩
    · refine ⟨by rwa [hSI_sum], by rw [hSI_sum], by rw [hSI_sum], ?_⟩
      rwa [hSI_sum]
    · intro E' hE'
      obtain ⟨hN'_mem, hS'_eq, hI'_eq, hroot'⟩ := (hchar E').mp hE'
      have hN'_nonneg : 0 ≤ E'.1 + E'.2 := le_trans hNmin_pos.le hN'_mem.1.le
      have hden' := satDenom_pos hb hN'_nonneg
      have hΦ_E' : Φ (E'.1 + E'.2) = p.μ + p.δ + p.γ := by
        simp only [Φ]
        rw [div_eq_iff (mul_pos hδ hden').ne']
        rw [div_eq_iff hδ.ne'] at hroot'
        linarith
      have hN_uniq : E'.1 + E'.2 = N_star :=
        hΦ_mono.injOn hN'_mem.1.le hN_mem.1.le (hΦ_E'.trans hN_eq.symm)
      ext
      · rw [hS'_eq, hN_uniq]
      · rw [hI'_eq, hN_uniq]

/-- Disease-endemic equilibrium `E_* = (S_*, I_*)` in `(S, I)` coordinates (defined via
`Classical.choose` when `1 < p.basicReproNumber`, and `dfe p` otherwise). -/
noncomputable def dee (p : SISParams) : ℝ × ℝ :=
  if h : 1 < basicReproNumber p then
    Classical.choose ((existsUnique_dee_iff p).mpr h)
  else dfe p

/-- Disease-endemic equilibrium `Ê_* = (I_*, N_*)` in `(I, N)` coordinates. -/
@[expose] noncomputable def deeIN (p : SISParams) : ℝ × ℝ :=
  siToIN (dee p)

theorem deeIN_def (p : SISParams) : deeIN p = siToIN (dee p) := rfl

theorem dee_spec {p : SISParams} (h : 1 < basicReproNumber p) :
    0 < (dee p).1 ∧ 0 < (dee p).2 ∧ sisField p (dee p) = 0 := by
  simp only [dee, h, ↓reduceDIte]
  exact (Classical.choose_spec ((existsUnique_dee_iff p).mpr h)).1

theorem dee_eq_of_pos_eq {p : SISParams} (h : 1 < basicReproNumber p) {E : ℝ × ℝ}
    (hS : 0 < E.1) (hI : 0 < E.2) (heq : sisField p E = 0) :
    E = dee p := by
  simp only [dee, h, ↓reduceDIte]
  exact (Classical.choose_spec ((existsUnique_dee_iff p).mpr h)).2 E ⟨hS, hI, heq⟩

theorem deeIN_spec {p : SISParams} (h : 1 < basicReproNumber p) :
    0 < (deeIN p).1 ∧ (deeIN p).1 < (deeIN p).2 ∧
    (deeIN p).2 ∈ Ioo (p.Λ / (p.μ + p.δ)) (p.Λ / p.μ) ∧
    sisINField p (deeIN p) = 0 := by
  obtain ⟨hS, hI, heq⟩ := dee_spec h
  have h1 : p.Λ - p.β * (dee p).1 * (dee p).2 / satDenom p.b ((dee p).1 + (dee p).2) -
      p.μ * (dee p).1 + p.γ * (dee p).2 = 0 := congrArg Prod.fst heq
  have h2 : p.β * (dee p).1 * (dee p).2 / satDenom p.b ((dee p).1 + (dee p).2) -
      (p.μ + p.δ + p.γ) * (dee p).2 = 0 := congrArg Prod.snd heq
  have hsum : p.Λ - p.μ * ((dee p).1 + (dee p).2) - p.δ * (dee p).2 = 0 := by linarith
  have hμ := p.μ_pos
  have hδ := p.δ_pos
  refine ⟨by simpa [deeIN] using hI, by simp [deeIN]; linarith, ⟨?_, ?_⟩, ?_⟩
  · simp only [deeIN, siToIN_apply]
    rw [div_lt_iff₀ (by positivity)]; nlinarith
  · simp only [deeIN, siToIN_apply]
    rw [lt_div_iff₀ hμ]; nlinarith
  · rw [deeIN, ← siToIN_conj_sisField]
    simp [heq]

/-! ### 4. Feasible Region `Ω`, Positive Invariance, and Total-Population Bounds -/

/-- Nonnegative quadrant `ℝ₊² = {(S, I) | 0 ≤ S ∧ 0 ≤ I}`. -/
@[expose] def nonnegQuadrant : Set (ℝ × ℝ) :=
  {x : ℝ × ℝ | 0 ≤ x.1 ∧ 0 ≤ x.2}

@[simp] theorem mem_nonnegQuadrant_iff {x : ℝ × ℝ} :
    x ∈ nonnegQuadrant ↔ 0 ≤ x.1 ∧ 0 ≤ x.2 := Iff.rfl

/-- Biologically feasible invariant region
`Ω = {(S, I) | 0 ≤ S ∧ 0 ≤ I ∧ Λ / (μ + δ) ≤ S + I ∧ S + I ≤ Λ / μ}`. -/
@[expose] def feasibleRegion (p : SISParams) : Set (ℝ × ℝ) :=
  {x : ℝ × ℝ | 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ p.Λ / (p.μ + p.δ) ≤ x.1 + x.2 ∧ x.1 + x.2 ≤ p.Λ / p.μ}

@[simp] theorem mem_feasibleRegion_iff {p : SISParams} {x : ℝ × ℝ} :
    x ∈ feasibleRegion p ↔
      0 ≤ x.1 ∧ 0 ≤ x.2 ∧ p.Λ / (p.μ + p.δ) ≤ x.1 + x.2 ∧ x.1 + x.2 ≤ p.Λ / p.μ := Iff.rfl

/-- Feasible region `Ω̂` in `(I, N)` coordinates. -/
@[expose] def feasibleRegionIN (p : SISParams) : Set (ℝ × ℝ) :=
  {y : ℝ × ℝ | 0 ≤ y.1 ∧ y.1 ≤ y.2 ∧ p.Λ / (p.μ + p.δ) ≤ y.2 ∧ y.2 ≤ p.Λ / p.μ}

@[simp] theorem mem_feasibleRegionIN_iff {p : SISParams} {y : ℝ × ℝ} :
    y ∈ feasibleRegionIN p ↔
      0 ≤ y.1 ∧ y.1 ≤ y.2 ∧ p.Λ / (p.μ + p.δ) ≤ y.2 ∧ y.2 ≤ p.Λ / p.μ := Iff.rfl

theorem siToIN_mem_feasibleRegionIN_iff {p : SISParams} {x : ℝ × ℝ} :
    siToIN x ∈ feasibleRegionIN p ↔ x ∈ feasibleRegion p := by
  simp only [mem_feasibleRegionIN_iff, mem_feasibleRegion_iff, siToIN_apply]
  constructor
  · rintro ⟨hI, hIN, hlo, hhi⟩; exact ⟨by linarith, hI, hlo, hhi⟩
  · rintro ⟨hS, hI, hlo, hhi⟩; exact ⟨hI, by linarith, hlo, hhi⟩

theorem dfe_mem_feasibleRegion (p : SISParams) : dfe p ∈ feasibleRegion p := by
  have hΛ := p.Λ_pos
  have hμ := p.μ_pos
  have hδ := p.δ_pos
  simp only [mem_feasibleRegion_iff, dfe_fst, dfe_snd, add_zero]
  exact ⟨div_nonneg hΛ.le hμ.le, le_rfl,
    div_le_div_of_nonneg_left hΛ.le hμ (by linarith), le_rfl⟩

theorem dee_mem_feasibleRegion {p : SISParams} (h : 1 < basicReproNumber p) :
    dee p ∈ feasibleRegion p := by
  rw [← siToIN_mem_feasibleRegionIN_iff]
  obtain ⟨hI, hIN, hmem, _⟩ := deeIN_spec h
  exact ⟨hI.le, hIN.le, hmem.1.le, hmem.2.le⟩

theorem isCompact_feasibleRegionIN (p : SISParams) : IsCompact (feasibleRegionIN p) := by
  have hsub : feasibleRegionIN p ⊆ Icc 0 (p.Λ / p.μ) ×ˢ Icc (p.Λ / (p.μ + p.δ)) (p.Λ / p.μ) := by
    intro y hy
    rcases hy with ⟨h0, h1, h2, h3⟩
    exact ⟨⟨h0, h1.trans h3⟩, ⟨h2, h3⟩⟩
  have hcl : IsClosed (feasibleRegionIN p) := by
    have h1 : IsClosed {y : ℝ × ℝ | 0 ≤ y.1} := isClosed_le continuous_const continuous_fst
    have h2 : IsClosed {y : ℝ × ℝ | y.1 ≤ y.2} := isClosed_le continuous_fst continuous_snd
    have h3 : IsClosed {y : ℝ × ℝ | p.Λ / (p.μ + p.δ) ≤ y.2} :=
      isClosed_le continuous_const continuous_snd
    have h4 : IsClosed {y : ℝ × ℝ | y.2 ≤ p.Λ / p.μ} :=
      isClosed_le continuous_snd continuous_const
    have heq : feasibleRegionIN p =
        ({y : ℝ × ℝ | 0 ≤ y.1} ∩ {y : ℝ × ℝ | y.1 ≤ y.2}) ∩
          {y : ℝ × ℝ | p.Λ / (p.μ + p.δ) ≤ y.2} ∩ {y : ℝ × ℝ | y.2 ≤ p.Λ / p.μ} := by
      ext y; simp [and_assoc]
    rw [heq]
    exact ((h1.inter h2).inter h3).inter h4
  exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hcl hsub

/-- Total population `N(t) = S(t) + I(t)` satisfies `N'(t) = Λ - μ * N(t) - δ * I(t)`. -/
theorem hasDerivWithinAt_totalPop {p : SISParams} {x : ℝ → ℝ × ℝ} {s : Set ℝ} {t : ℝ}
    (hx : HasDerivWithinAt x (sisField p (x t)) s t) :
    HasDerivWithinAt (fun τ ↦ (x τ).1 + (x τ).2)
      (p.Λ - p.μ * ((x t).1 + (x t).2) - p.δ * (x t).2) s t := by
  have h1 : HasDerivWithinAt (fun τ ↦ (x τ).1) (sisField p (x t)).1 s t := hx.fst
  have h2 : HasDerivWithinAt (fun τ ↦ (x τ).2) (sisField p (x t)).2 s t := hx.snd
  have hsum := h1.add h2
  convert hsum using 1
  dsimp [sisField]
  ring

/-- Nonnegativity of `S(t)` and `I(t)` for all `t ≥ 0` when `S(0) ≥ 0` and `I(0) ≥ 0`. -/
theorem nonneg_of_isGlobalForwardODESol {p : SISParams} {x : ℝ → ℝ × ℝ}
    (hx : ODE.IsGlobalForwardODESol (sisField p) univ (x 0) x)
    (hS0 : 0 ≤ (x 0).1) (hI0 : 0 ≤ (x 0).2) :
    ∀ t ≥ 0, 0 ≤ (x t).1 ∧ 0 ≤ (x t).2 := by
  have hx_cont : ContinuousOn x (Ici 0) := fun t ht ↦ (hx.2.2 t ht).continuousWithinAt
  intro t ht
  by_contra hnot
  let P : ℝ → Prop := fun s ↦ ∀ u ∈ Icc 0 s, 0 ≤ (x u).1 ∧ 0 ≤ (x u).2
  let S_set : Set ℝ := {s ∈ Icc 0 t | P s}
  have h0_mem : (0 : ℝ) ∈ S_set := ⟨⟨le_rfl, ht⟩, fun u hu ↦ by
    have hu0 : u = 0 := le_antisymm hu.2 hu.1
    rw [hu0]; exact ⟨hS0, hI0⟩⟩
  have hset_ne : S_set.Nonempty := ⟨0, h0_mem⟩
  have hset_bdd : BddAbove S_set := ⟨t, fun s hs ↦ hs.1.2⟩
  let s₀ := sSup S_set
  have hs₀_mem : s₀ ∈ Icc 0 t :=
    ⟨le_csSup hset_bdd h0_mem, csSup_le hset_ne fun s hs ↦ hs.1.2⟩
  have hs₀_P : P s₀ := by
    intro u hu
    by_cases hua : u < s₀
    · obtain ⟨s, hs_mem, hu_lt_s⟩ := exists_lt_of_lt_csSup hset_ne hua
      exact hs_mem.2 u ⟨hu.1, hu_lt_s.le⟩
    · have hueq : u = s₀ := le_antisymm hu.2 (not_lt.mp hua)
      rw [hueq]
      by_cases hs0_zero : s₀ = 0
      · rw [hs0_zero]; exact ⟨hS0, hI0⟩
      · have hs0_pos : 0 < s₀ := lt_of_le_of_ne hs₀_mem.1 (Ne.symm hs0_zero)
        refine ⟨le_of_forall_pos_le_add fun ε hε ↦ ?_, le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
        · obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp (hx_cont s₀ hs₀_mem.1) ε hε
          let a := max 0 (s₀ - δ / 2)
          have ha_lt : a < s₀ := max_lt hs0_pos (by linarith)
          obtain ⟨s, hs_mem, ha_lt_s⟩ := exists_lt_of_lt_csSup hset_ne ha_lt
          have hs_le_s0 : s ≤ s₀ := le_csSup hset_bdd hs_mem
          have hs_dist : dist s s₀ < δ := by
            rw [Real.dist_eq, abs_of_nonpos (by linarith)]
            linarith [le_max_right (0 : ℝ) (s₀ - δ / 2)]
          have hdist := hδ hs_mem.1.1 hs_dist
          have h1 : dist (x s).1 (x s₀).1 < ε :=
            lt_of_le_of_lt (le_max_left _ _) hdist
          rw [Real.dist_eq, abs_lt] at h1
          have hs_nonneg := (hs_mem.2 s ⟨hs_mem.1.1, le_rfl⟩).1
          linarith
        · obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp (hx_cont s₀ hs₀_mem.1) ε hε
          let a := max 0 (s₀ - δ / 2)
          have ha_lt : a < s₀ := max_lt hs0_pos (by linarith)
          obtain ⟨s, hs_mem, ha_lt_s⟩ := exists_lt_of_lt_csSup hset_ne ha_lt
          have hs_le_s0 : s ≤ s₀ := le_csSup hset_bdd hs_mem
          have hs_dist : dist s s₀ < δ := by
            rw [Real.dist_eq, abs_of_nonpos (by linarith)]
            linarith [le_max_right (0 : ℝ) (s₀ - δ / 2)]
          have hdist := hδ hs_mem.1.1 hs_dist
          have h2 : dist (x s).2 (x s₀).2 < ε :=
            lt_of_le_of_lt (le_max_right _ _) hdist
          rw [Real.dist_eq, abs_lt] at h2
          have hs_nonneg := (hs_mem.2 s ⟨hs_mem.1.1, le_rfl⟩).2
          linarith
  have hs₀_lt : s₀ < t := lt_of_le_of_ne hs₀_mem.2 fun heq ↦
    hnot (hs₀_P t ⟨ht, heq.ge⟩)
  have hS_s₀ : 0 ≤ (x s₀).1 := (hs₀_P s₀ ⟨hs₀_mem.1, le_rfl⟩).1
  have hI_s₀ : 0 ≤ (x s₀).2 := (hs₀_P s₀ ⟨hs₀_mem.1, le_rfl⟩).2
  have hI_ext : ∃ δ₁ > 0, ∀ u ∈ Icc s₀ (min t (s₀ + δ₁)), 0 ≤ (x u).2 := by
    by_cases hIpos : 0 < (x s₀).2
    · have hcont2 : ContinuousWithinAt (fun τ ↦ (x τ).2) (Ici 0) s₀ :=
        continuous_snd.continuousAt.comp_continuousWithinAt (hx_cont s₀ hs₀_mem.1)
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp hcont2 ((x s₀).2 / 2) (by linarith)
      refine ⟨δ / 2, by positivity, fun u hu ↦ ?_⟩
      have hudist : dist u s₀ < δ := by
        rw [Real.dist_eq, abs_of_nonneg (by linarith [hu.1])]
        linarith [hu.2, min_le_right t (s₀ + δ / 2)]
      have hval := hδ (hs₀_mem.1.trans hu.1) hudist
      rw [Real.dist_eq, abs_lt] at hval
      linarith
    · have hIzero : (x s₀).2 = 0 := le_antisymm (not_lt.mp hIpos) hI_s₀
      have hN_cont : ContinuousWithinAt (fun τ ↦ (x τ).1 + (x τ).2) (Ici 0) s₀ :=
        (continuous_fst.add continuous_snd).continuousAt.comp_continuousWithinAt
          (hx_cont s₀ hs₀_mem.1)
      obtain ⟨δN, hδN_pos, hδN⟩ := Metric.continuousWithinAt_iff.mp hN_cont (1 / (4 * p.b))
        (by have := p.b_pos; positivity)
      let t₁ := min t (s₀ + δN / 2)
      have hden_pos_on : ∀ u ∈ Icc s₀ t₁, 0 < satDenom p.b ((x u).1 + (x u).2) := by
        intro u hu
        have hudist : dist u s₀ < δN := by
          rw [Real.dist_eq, abs_of_nonneg (by linarith [hu.1])]
          linarith [hu.2, min_le_right t (s₀ + δN / 2)]
        have hval := hδN (hs₀_mem.1.trans hu.1) hudist
        rw [Real.dist_eq, abs_lt] at hval
        have hb := p.b_pos
        have h1 : 2 * p.b * (1 / (4 * p.b)) = 1 / 2 := by field_simp [hb.ne']; ring
        have hsq : 0 ≤ Real.sqrt (1 + 2 * p.b * ((x u).1 + (x u).2)) := Real.sqrt_nonneg _
        rw [satDenom_apply]
        nlinarith
      let c : ℝ → ℝ := fun u ↦
        p.β * (x u).1 / satDenom p.b ((x u).1 + (x u).2) - (p.μ + p.δ + p.γ)
      have hcoeff_cont : ContinuousOn c (Icc s₀ t₁) := by
        have hx1 : ContinuousOn (fun u ↦ (x u).1) (Icc s₀ t₁) :=
          continuous_fst.comp_continuousOn (hx_cont.mono fun u hu ↦ hs₀_mem.1.trans hu.1)
        have hx2 : ContinuousOn (fun u ↦ (x u).2) (Icc s₀ t₁) :=
          continuous_snd.comp_continuousOn (hx_cont.mono fun u hu ↦ hs₀_mem.1.trans hu.1)
        have hden_cont : ContinuousOn (fun u ↦ satDenom p.b ((x u).1 + (x u).2)) (Icc s₀ t₁) := by
          have hrad : ContinuousOn (fun u ↦ 1 + 2 * p.b * ((x u).1 + (x u).2)) (Icc s₀ t₁) :=
            continuousOn_const.add (continuousOn_const.mul (hx1.add hx2))
          exact (continuousOn_const.add (continuousOn_const.mul (hx1.add hx2))).add
            (Real.continuous_sqrt.comp_continuousOn hrad)
        exact ((continuousOn_const.mul hx1).div hden_cont
          (fun u hu ↦ (hden_pos_on u hu).ne')).sub continuousOn_const
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcoeff_cont
      let K : ℝ := 2 * max M 0
      have hIsq_on : ContinuousOn (fun τ ↦ (x τ).2 ^ 2) (Icc s₀ t₁) := by
        have hx2 : ContinuousOn (fun τ ↦ (x τ).2) (Icc s₀ t₁) :=
          continuous_snd.comp_continuousOn (hx_cont.mono fun w hw ↦ hs₀_mem.1.trans hw.1)
        exact hx2.pow 2
      have hI_der : ∀ u ∈ Ico s₀ t₁, HasDerivWithinAt (fun τ ↦ (x τ).2)
          (c u * (x u).2) (Ici u) u := by
        intro u hu
        have hd : HasDerivWithinAt (fun τ ↦ (x τ).2) (sisField p (x u)).2 (Ici 0) u :=
          (hx.2.2 u (hs₀_mem.1.trans hu.1)).snd
        have hd' := hd.mono (Ici_subset_Ici.mpr (hs₀_mem.1.trans hu.1))
        convert hd' using 1
        dsimp [c, sisField]; ring
      have hIsq_der : ∀ u ∈ Ico s₀ t₁, HasDerivWithinAt (fun τ ↦ (x τ).2 ^ 2)
          (2 * (x u).2 * (c u * (x u).2)) (Ici u) u := by
        intro u hu
        simp only [sq]
        convert (hI_der u hu).mul (hI_der u hu) using 1
        ring
      refine ⟨δN / 2, by positivity, fun u (hu : u ∈ Icc s₀ t₁) ↦ ?_⟩
      have hsq_le : (x u).2 ^ 2 ≤ (x s₀).2 ^ 2 * Real.exp (-(-K * (u - s₀))) :=
        ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := -K)
          (hIsq_on.mono (Icc_subset_Icc_right hu.2))
          (fun w hw ↦ hIsq_der w ⟨hw.1, lt_of_lt_of_le hw.2 hu.2⟩)
          (fun w hw ↦ by
            have hcw : c w ≤ max M 0 :=
              (le_abs_self _).trans ((hM w ⟨hw.1, hw.2.le.trans hu.2⟩).trans (le_max_left M 0))
            have hsq0 : 0 ≤ (x w).2 ^ 2 := sq_nonneg _
            have hrew : 2 * (x w).2 * (c w * (x w).2) = 2 * c w * (x w).2 ^ 2 := by ring
            change 2 * (x w).2 * (c w * (x w).2) ≤ -(-K) * (x w).2 ^ 2
            dsimp [K]
            rw [hrew]
            have hmul : 2 * c w * (x w).2 ^ 2 ≤ 2 * max M 0 * (x w).2 ^ 2 :=
              mul_le_mul_of_nonneg_right (by linarith) hsq0
            linarith)
          ⟨hu.1, le_rfl⟩
      rw [hIzero] at hsq_le
      simp at hsq_le
      exact hsq_le.ge
  obtain ⟨δ₁, hδ₁_pos, hI_ext⟩ := hI_ext
  have hS_ext : ∃ δ₂ > 0, ∀ u ∈ Icc s₀ (min t (s₀ + δ₂)), 0 ≤ (x u).1 := by
    by_cases hSpos : 0 < (x s₀).1
    · have hcont1 : ContinuousWithinAt (fun τ ↦ (x τ).1) (Ici 0) s₀ :=
        continuous_fst.continuousAt.comp_continuousWithinAt (hx_cont s₀ hs₀_mem.1)
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp hcont1 ((x s₀).1 / 2) (by linarith)
      refine ⟨δ / 2, by positivity, fun u hu ↦ ?_⟩
      have hudist : dist u s₀ < δ := by
        rw [Real.dist_eq, abs_of_nonneg (by linarith [hu.1])]
        linarith [hu.2, min_le_right t (s₀ + δ / 2)]
      have hval := hδ (hs₀_mem.1.trans hu.1) hudist
      rw [Real.dist_eq, abs_lt] at hval
      linarith
    · have hSzero : (x s₀).1 = 0 := le_antisymm (not_lt.mp hSpos) hS_s₀
      have hS_der : HasDerivWithinAt (fun τ ↦ (x τ).1)
          (p.Λ + p.γ * (x s₀).2) (Ici s₀) s₀ := by
        have hd : HasDerivWithinAt (fun τ ↦ (x τ).1) (sisField p (x s₀)).1 (Ici 0) s₀ :=
          (hx.2.2 s₀ hs₀_mem.1).fst
        have hd' := hd.mono (Ici_subset_Ici.mpr hs₀_mem.1)
        simp only [sisField, hSzero] at hd'
        convert hd' using 1
        ring
      have hpos_der : 0 < p.Λ + p.γ * (x s₀).2 := by
        have := p.Λ_pos; have := p.γ_nonneg; nlinarith
      have hev : ∀ᶠ u in 𝓝[Ici s₀] s₀, 0 ≤ (x u).1 := by
        have hlim := hasDerivWithinAt_iff_tendsto_slope.mp hS_der
        have hev_slope : ∀ᶠ u in 𝓝[Ici s₀ \ {s₀}] s₀, 0 < (u - s₀)⁻¹ * ((x u).1 - (x s₀).1) :=
          (tendsto_order.mp hlim).1 0 hpos_der
        rw [eventually_nhdsWithin_iff] at hev_slope ⊢
        filter_upwards [hev_slope] with u hu hu0
        by_cases hus : u = s₀
        · rw [hus]; exact hS_s₀
        · have hpos_q := hu ⟨hu0, hus⟩
          have hgt : s₀ < u := lt_of_le_of_ne hu0 (Ne.symm hus)
          rw [hSzero, sub_zero] at hpos_q
          exact (pos_of_mul_pos_right hpos_q (inv_nonneg.mpr (by linarith))).le
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      obtain ⟨δ, hδ_pos, hδ⟩ := hev
      refine ⟨δ / 2, by positivity, fun u hu ↦ ?_⟩
      have hudist : dist u s₀ < δ := by
        rw [Real.dist_eq, abs_of_nonneg (by linarith [hu.1])]
        linarith [hu.2, min_le_right t (s₀ + δ / 2)]
      exact hδ hudist hu.1
  obtain ⟨δ₂, hδ₂_pos, hS_ext⟩ := hS_ext
  let s' := min t (s₀ + min δ₁ δ₂)
  have hs'_gt : s₀ < s' := lt_min hs₀_lt (by linarith [lt_min hδ₁_pos hδ₂_pos])
  have hs'_mem : s' ∈ S_set := by
    refine ⟨⟨by linarith [hs₀_mem.1], min_le_left _ _⟩, fun u hu ↦ ?_⟩
    by_cases hus : u ≤ s₀
    · exact hs₀_P u ⟨hu.1, hus⟩
    · have hu_le1 : u ≤ min t (s₀ + δ₁) :=
        le_min (hu.2.trans (min_le_left _ _))
          (by linarith [hu.2, min_le_right t (s₀ + min δ₁ δ₂), min_le_left δ₁ δ₂])
      have hu_le2 : u ≤ min t (s₀ + δ₂) :=
        le_min (hu.2.trans (min_le_left _ _))
          (by linarith [hu.2, min_le_right t (s₀ + min δ₁ δ₂), min_le_right δ₁ δ₂])
      exact ⟨hS_ext u ⟨by linarith, hu_le2⟩, hI_ext u ⟨by linarith, hu_le1⟩⟩
  exact not_lt_of_ge (le_csSup hset_bdd hs'_mem) hs'_gt

/-- The nonnegative quadrant `ℝ₊²` is positively invariant for `sisField p`. -/
theorem isPositivelyInvariant_nonnegQuadrant (p : SISParams) :
    ODE.IsPositivelyInvariant (sisField p) nonnegQuadrant := by
  intro x hx hx0 t ht
  exact nonneg_of_isGlobalForwardODESol hx hx0.1 hx0.2 t ht

/-- Explicit comparison bounds on `N(t) = S(t) + I(t)` for solutions in `ℝ₊²`:
`(N(0) - Λ/(μ+δ)) e^{-(μ+δ)t} + Λ/(μ+δ) ≤ N(t) ≤ (N(0) - Λ/μ) e^{-μ t} + Λ/μ`. -/
theorem totalPop_bounds {p : SISParams} {x : ℝ → ℝ × ℝ}
    (hx : ODE.IsGlobalForwardODESol (sisField p) univ (x 0) x)
    (hS0 : 0 ≤ (x 0).1) (hI0 : 0 ≤ (x 0).2) (t : ℝ) (ht : 0 ≤ t) :
    (((x 0).1 + (x 0).2) - p.Λ / (p.μ + p.δ)) * Real.exp (-(p.μ + p.δ) * t) +
        p.Λ / (p.μ + p.δ) ≤ (x t).1 + (x t).2 ∧
      (x t).1 + (x t).2 ≤
        (((x 0).1 + (x 0).2) - p.Λ / p.μ) * Real.exp (-p.μ * t) + p.Λ / p.μ := by
  have hnonneg := nonneg_of_isGlobalForwardODESol hx hS0 hI0
  have hx_cont : ContinuousOn x (Ici 0) := fun s hs ↦ (hx.2.2 s hs).continuousWithinAt
  have hN_cont : ContinuousOn (fun s ↦ (x s).1 + (x s).2) (Icc 0 t) :=
    (continuous_fst.add continuous_snd).comp_continuousOn (hx_cont.mono Icc_subset_Ici_self)
  have hμ := p.μ_pos
  have hδ := p.δ_pos
  have hΛ := p.Λ_pos
  constructor
  · let w : ℝ → ℝ := fun s ↦ p.Λ / (p.μ + p.δ) - ((x s).1 + (x s).2)
    have hw_cont : ContinuousOn w (Icc 0 t) := continuousOn_const.sub hN_cont
    have hw_der : ∀ s ∈ Ico 0 t, HasDerivWithinAt w
        (-(p.Λ - p.μ * ((x s).1 + (x s).2) - p.δ * (x s).2)) (Ici s) s := by
      intro s hs
      exact ((hasDerivWithinAt_totalPop (hx.2.2 s hs.1)).const_sub _).mono
        (Ici_subset_Ici.mpr hs.1)
    have hgr := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := p.μ + p.δ)
      hw_cont hw_der
      (fun s hs ↦ by
        have hS := (hnonneg s hs.1).1
        have h1 : (p.μ + p.δ) * (p.Λ / (p.μ + p.δ)) = p.Λ :=
          mul_div_cancel₀ _ (by positivity)
        change -(p.Λ - p.μ * ((x s).1 + (x s).2) - p.δ * (x s).2) ≤
          -(p.μ + p.δ) * (p.Λ / (p.μ + p.δ) - ((x s).1 + (x s).2))
        nlinarith)
      ⟨ht, le_rfl⟩
    dsimp [w] at hgr
    simp only [sub_zero] at hgr
    rw [← neg_mul] at hgr
    linarith
  · let u : ℝ → ℝ := fun s ↦ ((x s).1 + (x s).2) - p.Λ / p.μ
    have hu_cont : ContinuousOn u (Icc 0 t) := hN_cont.sub continuousOn_const
    have hu_der : ∀ s ∈ Ico 0 t, HasDerivWithinAt u
        (p.Λ - p.μ * ((x s).1 + (x s).2) - p.δ * (x s).2) (Ici s) s := by
      intro s hs
      exact ((hasDerivWithinAt_totalPop (hx.2.2 s hs.1)).sub_const _).mono
        (Ici_subset_Ici.mpr hs.1)
    have hgr := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := p.μ)
      hu_cont hu_der
      (fun s hs ↦ by
        have hI := (hnonneg s hs.1).2
        have h1 : p.μ * (p.Λ / p.μ) = p.Λ := mul_div_cancel₀ _ hμ.ne'
        change p.Λ - p.μ * ((x s).1 + (x s).2) - p.δ * (x s).2 ≤
          -p.μ * (((x s).1 + (x s).2) - p.Λ / p.μ)
        nlinarith)
      ⟨ht, le_rfl⟩
    dsimp [u] at hgr
    simp only [sub_zero] at hgr
    rw [← neg_mul] at hgr
    linarith

/-- The compact feasible region `Ω` is positively invariant for `sisField p`. -/
theorem isPositivelyInvariant_feasibleRegion (p : SISParams) :
    ODE.IsPositivelyInvariant (sisField p) (feasibleRegion p) := by
  intro x hx hx0 t ht
  obtain ⟨hS0, hI0, hlo0, hhi0⟩ := hx0
  have hnn := nonneg_of_isGlobalForwardODESol hx hS0 hI0 t ht
  obtain ⟨hlo, hhi⟩ := totalPop_bounds hx hS0 hI0 t ht
  have hexp1 : 0 ≤ Real.exp (-(p.μ + p.δ) * t) := (Real.exp_pos _).le
  have hexp2 : 0 ≤ Real.exp (-p.μ * t) := (Real.exp_pos _).le
  refine ⟨hnn.1, hnn.2, ?_, ?_⟩
  · nlinarith
  · nlinarith

end Papers.arxiv_2609_29567
