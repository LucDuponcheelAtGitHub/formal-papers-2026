module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rocio Balderrama, Ignacio Ceresa Dussel,
   Constanza Sanchez de la Vega, "Optimal Control Strategies for Epidemic Dynamics: Integrating
   SIR-SI and Lotka--Volterra Models", arXiv:2602.06178, https://arxiv.org/abs/2602.06178.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.CompactExit
public import PaperLib.Analysis.ODE.Compartmental
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Coupled SIR--SI--Lotka--Volterra Epidemic Model and Rescaling (`arXiv:2602.06178`)

Formalizes Section 2 and the nondimensionalization of Section 3.1 of Rocio Balderrama,
Ignacio Ceresa Dussel, and Constanza Sanchez de la Vega (*Optimal Control Strategies for Epidemic
Dynamics: Integrating SIR-SI and Lotka--Volterra Models*, `arXiv:2602.06178`,
`arXiv math.OC (2026)`) on canonical `EuclideanSpace` carriers:

- Dimensional biological parameters `DimParameters` (`IsPositive`), 6D SIR--SI--LV vector field
  `dimSixField`, 2D Lotka--Volterra subsystem `dimLVField`, and reduced 5D vector field `dimField`.
- Human total population conservation (`sum_human_dimSix_eq_of_init`) and exact equivalence
  between 6D solutions on $S_h + I_h + R_h = N_h$ and 5D solutions (`dimSixSol_iff_dimSol`).
- Nondimensional parameters `DimlessParameters`, rescaling `DimParameters.toDimless`, dimensionless
  5D field `dimlessField` and 2D Lotka--Volterra field `dimlessLVField`, and forward trajectory
  equivalence under time rescaling $\tau = \mu_v t$ (`dimSol_iff_dimlessSol`).

## Source correspondence

- `SIRSILV.tex` (compiled lines 171--293):
  - Eq. `(2.1)` (`\label{modelocompleto}`): `dimSixField`.
  - Eq. `(2.2)` (`\label{eq: LV}`): `dimLVField`.
  - Eq. `(2.3)` (`\label{eq: modelo simple}`): `dimField`.
  - Section 3.1 rescaling & Eq. `(3.3)` (`\label{eq: modelo SILV}`), `(3.3a)`
    (`\label{eq: LV simple}`): `DimParameters.toDimless`, `rescaleState`, `dimlessField`,
    `dimlessLVField`, `dimSol_iff_dimlessSol`.
-/

@[expose] public section

open Filter Metric Real Set

namespace Papers.arxiv_2602_06178

/-! ### State Vector Constructors -/

section StateHelpers

/-- Construct a 2D state vector `(n_v, d)` in `EuclideanSpace ℝ (Fin 2)`. -/
def vec2 (n_v d : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![n_v, d]

theorem vec2_def (n_v d : ℝ) : vec2 n_v d = WithLp.toLp 2 ![n_v, d] := rfl

@[simp, grind =] theorem vec2_0 (n_v d : ℝ) : vec2 n_v d 0 = n_v := rfl
@[simp, grind =] theorem vec2_1 (n_v d : ℝ) : vec2 n_v d 1 = d := rfl

/-- Membership characterization in `ODE.nonnegOrthant (Fin 2)` for `vec2`. -/
theorem vec2_mem_nonnegOrthant_iff {n_v d : ℝ} :
    vec2 n_v d ∈ ODE.nonnegOrthant (Fin 2) ↔ 0 ≤ n_v ∧ 0 ≤ d := by
  rw [ODE.mem_nonnegOrthant_iff]
  constructor
  · intro h; exact ⟨h 0, h 1⟩
  · rintro ⟨h0, h1⟩ i; fin_cases i <;> assumption

/-- Construct a 5D state vector `(s_h, i_h, s_v, i_v, d)` in `EuclideanSpace ℝ (Fin 5)`. -/
def vec5 (s_h i_h s_v i_v d : ℝ) : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 ![s_h, i_h, s_v, i_v, d]

theorem vec5_def (s_h i_h s_v i_v d : ℝ) :
    vec5 s_h i_h s_v i_v d = WithLp.toLp 2 ![s_h, i_h, s_v, i_v, d] := rfl

@[simp, grind =] theorem vec5_0 (s_h i_h s_v i_v d : ℝ) : vec5 s_h i_h s_v i_v d 0 = s_h := rfl
@[simp, grind =] theorem vec5_1 (s_h i_h s_v i_v d : ℝ) : vec5 s_h i_h s_v i_v d 1 = i_h := rfl
@[simp, grind =] theorem vec5_2 (s_h i_h s_v i_v d : ℝ) : vec5 s_h i_h s_v i_v d 2 = s_v := rfl
@[simp, grind =] theorem vec5_3 (s_h i_h s_v i_v d : ℝ) : vec5 s_h i_h s_v i_v d 3 = i_v := rfl
@[simp, grind =] theorem vec5_4 (s_h i_h s_v i_v d : ℝ) : vec5 s_h i_h s_v i_v d 4 = d := rfl

/-- Membership characterization in `ODE.nonnegOrthant (Fin 5)` for `vec5`. -/
theorem vec5_mem_nonnegOrthant_iff {s_h i_h s_v i_v d : ℝ} :
    vec5 s_h i_h s_v i_v d ∈ ODE.nonnegOrthant (Fin 5) ↔
      0 ≤ s_h ∧ 0 ≤ i_h ∧ 0 ≤ s_v ∧ 0 ≤ i_v ∧ 0 ≤ d := by
  rw [ODE.mem_nonnegOrthant_iff]
  constructor
  · intro h; exact ⟨h 0, h 1, h 2, h 3, h 4⟩
  · rintro ⟨h0, h1, h2, h3, h4⟩ i; fin_cases i <;> assumption

/-- Construct a 6D state vector `(s_h, i_h, r_h, s_v, i_v, d)` in `EuclideanSpace ℝ (Fin 6)`. -/
def vec6 (s_h i_h r_h s_v i_v d : ℝ) : EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 ![s_h, i_h, r_h, s_v, i_v, d]

theorem vec6_def (s_h i_h r_h s_v i_v d : ℝ) :
    vec6 s_h i_h r_h s_v i_v d = WithLp.toLp 2 ![s_h, i_h, r_h, s_v, i_v, d] := rfl

@[simp, grind =] theorem vec6_0 (s_h i_h r_h s_v i_v d : ℝ) : vec6 s_h i_h r_h s_v i_v d 0 = s_h :=
  rfl
@[simp, grind =] theorem vec6_1 (s_h i_h r_h s_v i_v d : ℝ) : vec6 s_h i_h r_h s_v i_v d 1 = i_h :=
  rfl
@[simp, grind =] theorem vec6_2 (s_h i_h r_h s_v i_v d : ℝ) : vec6 s_h i_h r_h s_v i_v d 2 = r_h :=
  rfl
@[simp, grind =] theorem vec6_3 (s_h i_h r_h s_v i_v d : ℝ) : vec6 s_h i_h r_h s_v i_v d 3 = s_v :=
  rfl
@[simp, grind =] theorem vec6_4 (s_h i_h r_h s_v i_v d : ℝ) : vec6 s_h i_h r_h s_v i_v d 4 = i_v :=
  rfl
@[simp, grind =] theorem vec6_5 (s_h i_h r_h s_v i_v d : ℝ) : vec6 s_h i_h r_h s_v i_v d 5 = d :=
  rfl

/-- Helper: build a smooth map into `EuclideanSpace ℝ (Fin n)` from smooth coordinate maps. -/
private lemma contDiff_toLp_fin {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → Fin n → ℝ} (hg : ∀ i, ContDiff ℝ ⊤ (fun x ↦ g x i)) :
    ContDiff ℝ ⊤ (fun x ↦ WithLp.toLp 2 (g x) : E → EuclideanSpace ℝ (Fin n)) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.contDiff.comp (contDiff_pi.mpr hg)

end StateHelpers

/-! ### Biological Parameters & Nondimensionalization -/

section Parameters

/-- Dimensional epidemiological and ecological rates for system `(2.1)`--`(2.3)`. -/
@[ext]
structure DimParameters where
  /-- Human natural birth/death rate $\mu_h$. -/
  μ_h : ℝ
  /-- Vector birth rate $\mu_v$. -/
  μ_v : ℝ
  /-- Predator natural mortality rate $\mu_D$. -/
  μ_D : ℝ
  /-- Human recovery rate $\gamma$. -/
  γ : ℝ
  /-- Predation rate $\alpha$. -/
  α : ℝ
  /-- Predator conversion efficiency $\eta$. -/
  η : ℝ
  /-- Vector biting rate $b$. -/
  b : ℝ
  /-- Host transmission probability $\beta_h$. -/
  β_h : ℝ
  /-- Vector transmission probability $\beta_v$. -/
  β_v : ℝ
  /-- Constant total host population $N_h$. -/
  N_h : ℝ

/-- Standing biological positivity hypothesis for dimensional parameters (`0 ≤ γ`, others `> 0`). -/
def DimParameters.IsPositive (p : DimParameters) : Prop :=
  0 < p.μ_h ∧ 0 < p.μ_v ∧ 0 < p.μ_D ∧ 0 ≤ p.γ ∧ 0 < p.α ∧
    0 < p.η ∧ 0 < p.b ∧ 0 < p.β_h ∧ 0 < p.β_v ∧ 0 < p.N_h

theorem DimParameters.isPositive_def (p : DimParameters) :
    p.IsPositive = (0 < p.μ_h ∧ 0 < p.μ_v ∧ 0 < p.μ_D ∧ 0 ≤ p.γ ∧ 0 < p.α ∧
      0 < p.η ∧ 0 < p.b ∧ 0 < p.β_h ∧ 0 < p.β_v ∧ 0 < p.N_h) := rfl

@[simp, grind =]
theorem DimParameters.isPositive_iff {p : DimParameters} :
    p.IsPositive ↔ 0 < p.μ_h ∧ 0 < p.μ_v ∧ 0 < p.μ_D ∧ 0 ≤ p.γ ∧ 0 < p.α ∧
      0 < p.η ∧ 0 < p.b ∧ 0 < p.β_h ∧ 0 < p.β_v ∧ 0 < p.N_h := Iff.rfl

theorem DimParameters.IsPositive.gamma_add_mu_h_pos {p : DimParameters} (hp : p.IsPositive) :
    0 < p.γ + p.μ_h := by linarith [hp.1, hp.2.2.2.1]

/-- Vector equilibrium scale $N_v^* = \mu_D / \eta$ from Section 3.1. -/
noncomputable def DimParameters.nvStar (p : DimParameters) : ℝ := p.μ_D / p.η

theorem DimParameters.nvStar_def (p : DimParameters) : p.nvStar = p.μ_D / p.η := rfl

theorem DimParameters.IsPositive.nvStar_pos {p : DimParameters} (hp : p.IsPositive) :
    0 < p.nvStar := div_pos hp.2.2.1 hp.2.2.2.2.2.1

/-- Predator equilibrium scale $D^* = \mu_v / \alpha$ from Section 3.1. -/
noncomputable def DimParameters.dStar (p : DimParameters) : ℝ := p.μ_v / p.α

theorem DimParameters.dStar_def (p : DimParameters) : p.dStar = p.μ_v / p.α := rfl

theorem DimParameters.IsPositive.dStar_pos {p : DimParameters} (hp : p.IsPositive) :
    0 < p.dStar := div_pos hp.2.1 hp.2.2.2.2.1

/-- Nondimensional parameters $(\widehat{\mu_h}, \widehat{\gamma}, B_h, B_v, \widehat{\mu_D})$
for system `(3.3)`. -/
@[ext]
structure DimlessParameters where
  /-- Dimensionless human birth/mortality rate. -/
  μ_h : ℝ
  /-- Dimensionless human recovery rate. -/
  γ : ℝ
  /-- Dimensionless host transmission coefficient $B_h$. -/
  B_h : ℝ
  /-- Dimensionless vector transmission coefficient $B_v$. -/
  B_v : ℝ
  /-- Dimensionless predator mortality rate $\widehat{\mu_D}$. -/
  μ_D : ℝ

/-- Standing biological positivity hypothesis for nondimensional parameters
(`0 ≤ γ`, others `> 0`). -/
def DimlessParameters.IsPositive (p : DimlessParameters) : Prop :=
  0 < p.μ_h ∧ 0 ≤ p.γ ∧ 0 < p.B_h ∧ 0 < p.B_v ∧ 0 < p.μ_D

theorem DimlessParameters.isPositive_def (p : DimlessParameters) :
    p.IsPositive = (0 < p.μ_h ∧ 0 ≤ p.γ ∧ 0 < p.B_h ∧ 0 < p.B_v ∧ 0 < p.μ_D) := rfl

@[simp, grind =]
theorem DimlessParameters.isPositive_iff {p : DimlessParameters} :
    p.IsPositive ↔ 0 < p.μ_h ∧ 0 ≤ p.γ ∧ 0 < p.B_h ∧ 0 < p.B_v ∧ 0 < p.μ_D := Iff.rfl

theorem DimlessParameters.IsPositive.gamma_add_mu_h_pos {p : DimlessParameters}
    (hp : p.IsPositive) : 0 < p.γ + p.μ_h := by linarith [hp.1, hp.2.1]

/-- Nondimensionalization map `(3.1)`--`(3.2)` sending dimensional rates to dimensionless rates. -/
noncomputable def DimParameters.toDimless (p : DimParameters) : DimlessParameters where
  μ_h := p.μ_h / p.μ_v
  γ := p.γ / p.μ_v
  B_h := p.b * p.β_h * p.μ_D / (p.μ_v * p.N_h * p.η)
  B_v := p.b * p.β_v / p.μ_v
  μ_D := p.μ_D / p.μ_v

@[simp, grind =] theorem DimParameters.toDimless_μ_h (p : DimParameters) :
    p.toDimless.μ_h = p.μ_h / p.μ_v := rfl
@[simp, grind =] theorem DimParameters.toDimless_γ (p : DimParameters) :
    p.toDimless.γ = p.γ / p.μ_v := rfl
@[simp, grind =] theorem DimParameters.toDimless_B_h (p : DimParameters) :
    p.toDimless.B_h = p.b * p.β_h * p.μ_D / (p.μ_v * p.N_h * p.η) := rfl
@[simp, grind =] theorem DimParameters.toDimless_B_v (p : DimParameters) :
    p.toDimless.B_v = p.b * p.β_v / p.μ_v := rfl
@[simp, grind =] theorem DimParameters.toDimless_μ_D (p : DimParameters) :
    p.toDimless.μ_D = p.μ_D / p.μ_v := rfl

/-- Positivity is preserved by `DimParameters.toDimless`. -/
theorem DimParameters.IsPositive.toDimless_isPositive {p : DimParameters} (hp : p.IsPositive) :
    p.toDimless.IsPositive := by
  obtain ⟨hμh, hμv, hμD, hγ, _, hη, hb, hβh, hβv, hNh⟩ := hp
  refine ⟨div_pos hμh hμv, div_nonneg hγ hμv.le, ?_, ?_, div_pos hμD hμv⟩
  · exact div_pos (mul_pos (mul_pos hb hβh) hμD) (mul_pos (mul_pos hμv hNh) hη)
  · exact div_pos (mul_pos hb hβv) hμv

end Parameters

/-! ### Vector Fields `(2.1)`, `(2.2)`, `(2.3)`, `(3.3)`, `(3.3a)` -/

section VectorFields

/-- Full 6D SIR--SI--Lotka--Volterra vector field `(2.1)` (`\label{modelocompleto}`) on
`EuclideanSpace ℝ (Fin 6)` ordering `(S_h, I_h, R_h, S_v, I_v, D)`. -/
noncomputable def dimSixField (p : DimParameters) (X : EuclideanSpace ℝ (Fin 6)) :
    EuclideanSpace ℝ (Fin 6) :=
  vec6
    (p.μ_h * p.N_h - p.b * (p.β_h / p.N_h) * X 0 * X 4 - p.μ_h * X 0)
    (p.b * (p.β_h / p.N_h) * X 0 * X 4 - (p.γ + p.μ_h) * X 1)
    (p.γ * X 1 - p.μ_h * X 2)
    (p.μ_v * (X 3 + X 4) - (p.b * (p.β_v / p.N_h) * X 1 + p.α * X 5) * X 3)
    (p.b * (p.β_v / p.N_h) * X 1 * X 3 - p.α * X 5 * X 4)
    (p.η * (X 3 + X 4) * X 5 - p.μ_D * X 5)

theorem dimSixField_def (p : DimParameters) (X : EuclideanSpace ℝ (Fin 6)) :
    dimSixField p X = vec6
      (p.μ_h * p.N_h - p.b * (p.β_h / p.N_h) * X 0 * X 4 - p.μ_h * X 0)
      (p.b * (p.β_h / p.N_h) * X 0 * X 4 - (p.γ + p.μ_h) * X 1)
      (p.γ * X 1 - p.μ_h * X 2)
      (p.μ_v * (X 3 + X 4) - (p.b * (p.β_v / p.N_h) * X 1 + p.α * X 5) * X 3)
      (p.b * (p.β_v / p.N_h) * X 1 * X 3 - p.α * X 5 * X 4)
      (p.η * (X 3 + X 4) * X 5 - p.μ_D * X 5) := rfl

@[simp, grind =] theorem dimSixField_0 (p : DimParameters) (X : EuclideanSpace ℝ (Fin 6)) :
    dimSixField p X 0 = p.μ_h * p.N_h - p.b * (p.β_h / p.N_h) * X 0 * X 4 - p.μ_h * X 0 := rfl
@[simp, grind =] theorem dimSixField_1 (p : DimParameters) (X : EuclideanSpace ℝ (Fin 6)) :
    dimSixField p X 1 = p.b * (p.β_h / p.N_h) * X 0 * X 4 - (p.γ + p.μ_h) * X 1 := rfl
@[simp, grind =] theorem dimSixField_2 (p : DimParameters) (X : EuclideanSpace ℝ (Fin 6)) :
    dimSixField p X 2 = p.γ * X 1 - p.μ_h * X 2 := rfl
@[simp, grind =] theorem dimSixField_3 (p : DimParameters) (X : EuclideanSpace ℝ (Fin 6)) :
    dimSixField p X 3 =
      p.μ_v * (X 3 + X 4) - (p.b * (p.β_v / p.N_h) * X 1 + p.α * X 5) * X 3 := rfl
@[simp, grind =] theorem dimSixField_4 (p : DimParameters) (X : EuclideanSpace ℝ (Fin 6)) :
    dimSixField p X 4 = p.b * (p.β_v / p.N_h) * X 1 * X 3 - p.α * X 5 * X 4 := rfl
@[simp, grind =] theorem dimSixField_5 (p : DimParameters) (X : EuclideanSpace ℝ (Fin 6)) :
    dimSixField p X 5 = p.η * (X 3 + X 4) * X 5 - p.μ_D * X 5 := rfl

/-- Smoothness (`C^∞`) of the full 6D vector field `dimSixField p`. -/
theorem contDiff_dimSixField (p : DimParameters) : ContDiff ℝ ⊤ (dimSixField p) := by
  refine contDiff_toLp_fin fun i ↦ ?_
  have hc (k : Fin 6) : ContDiff ℝ ⊤ (fun X : EuclideanSpace ℝ (Fin 6) ↦ X k) :=
    (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ).contDiff
  fin_cases i
  · exact ((contDiff_const.sub (((contDiff_const.mul (hc 0)).mul (hc 4)))).sub
      (contDiff_const.mul (hc 0)))
  · exact ((contDiff_const.mul (hc 0)).mul (hc 4)).sub (contDiff_const.mul (hc 1))
  · exact (contDiff_const.mul (hc 1)).sub (contDiff_const.mul (hc 2))
  · exact (contDiff_const.mul ((hc 3).add (hc 4))).sub
      (((contDiff_const.mul (hc 1)).add (contDiff_const.mul (hc 5))).mul (hc 3))
  · exact ((contDiff_const.mul (hc 1)).mul (hc 3)).sub
      ((contDiff_const.mul (hc 5)).mul (hc 4))
  · exact ((contDiff_const.mul ((hc 3).add (hc 4))).mul (hc 5)).sub
      (contDiff_const.mul (hc 5))

/-- Dimensional Lotka--Volterra vector field `(2.2)` (`\label{eq: LV}`) on
`EuclideanSpace ℝ (Fin 2)` ordering `(N_v, D)`. -/
def dimLVField (p : DimParameters) (Y : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  vec2 ((p.μ_v - p.α * Y 1) * Y 0) ((p.η * Y 0 - p.μ_D) * Y 1)

theorem dimLVField_def (p : DimParameters) (Y : EuclideanSpace ℝ (Fin 2)) :
    dimLVField p Y = vec2 ((p.μ_v - p.α * Y 1) * Y 0) ((p.η * Y 0 - p.μ_D) * Y 1) := rfl

@[simp, grind =] theorem dimLVField_0 (p : DimParameters) (Y : EuclideanSpace ℝ (Fin 2)) :
    dimLVField p Y 0 = (p.μ_v - p.α * Y 1) * Y 0 := rfl
@[simp, grind =] theorem dimLVField_1 (p : DimParameters) (Y : EuclideanSpace ℝ (Fin 2)) :
    dimLVField p Y 1 = (p.η * Y 0 - p.μ_D) * Y 1 := rfl

/-- Smoothness (`C^∞`) of the dimensional Lotka--Volterra vector field `dimLVField p`. -/
theorem contDiff_dimLVField (p : DimParameters) : ContDiff ℝ ⊤ (dimLVField p) := by
  refine contDiff_toLp_fin fun i ↦ ?_
  have hc (k : Fin 2) : ContDiff ℝ ⊤ (fun Y : EuclideanSpace ℝ (Fin 2) ↦ Y k) :=
    (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
  fin_cases i
  · exact (contDiff_const.sub (contDiff_const.mul (hc 1))).mul (hc 0)
  · exact ((contDiff_const.mul (hc 0)).sub contDiff_const).mul (hc 1)

/-- Reduced dimensional 5D vector field `(2.3)` (`\label{eq: modelo simple}`) on
`EuclideanSpace ℝ (Fin 5)` ordering `(S_h, I_h, S_v, I_v, D)`. -/
noncomputable def dimField (p : DimParameters) (X : EuclideanSpace ℝ (Fin 5)) :
    EuclideanSpace ℝ (Fin 5) :=
  vec5
    (p.μ_h * p.N_h - p.b * (p.β_h / p.N_h) * X 0 * X 3 - p.μ_h * X 0)
    (p.b * (p.β_h / p.N_h) * X 0 * X 3 - (p.γ + p.μ_h) * X 1)
    (p.μ_v * (X 2 + X 3) - (p.b * (p.β_v / p.N_h) * X 1 + p.α * X 4) * X 2)
    (p.b * (p.β_v / p.N_h) * X 1 * X 2 - p.α * X 4 * X 3)
    (p.η * (X 2 + X 3) * X 4 - p.μ_D * X 4)

theorem dimField_def (p : DimParameters) (X : EuclideanSpace ℝ (Fin 5)) :
    dimField p X = vec5
      (p.μ_h * p.N_h - p.b * (p.β_h / p.N_h) * X 0 * X 3 - p.μ_h * X 0)
      (p.b * (p.β_h / p.N_h) * X 0 * X 3 - (p.γ + p.μ_h) * X 1)
      (p.μ_v * (X 2 + X 3) - (p.b * (p.β_v / p.N_h) * X 1 + p.α * X 4) * X 2)
      (p.b * (p.β_v / p.N_h) * X 1 * X 2 - p.α * X 4 * X 3)
      (p.η * (X 2 + X 3) * X 4 - p.μ_D * X 4) := rfl

@[simp, grind =] theorem dimField_0 (p : DimParameters) (X : EuclideanSpace ℝ (Fin 5)) :
    dimField p X 0 = p.μ_h * p.N_h - p.b * (p.β_h / p.N_h) * X 0 * X 3 - p.μ_h * X 0 := rfl
@[simp, grind =] theorem dimField_1 (p : DimParameters) (X : EuclideanSpace ℝ (Fin 5)) :
    dimField p X 1 = p.b * (p.β_h / p.N_h) * X 0 * X 3 - (p.γ + p.μ_h) * X 1 := rfl
@[simp, grind =] theorem dimField_2 (p : DimParameters) (X : EuclideanSpace ℝ (Fin 5)) :
    dimField p X 2 =
      p.μ_v * (X 2 + X 3) - (p.b * (p.β_v / p.N_h) * X 1 + p.α * X 4) * X 2 := rfl
@[simp, grind =] theorem dimField_3 (p : DimParameters) (X : EuclideanSpace ℝ (Fin 5)) :
    dimField p X 3 = p.b * (p.β_v / p.N_h) * X 1 * X 2 - p.α * X 4 * X 3 := rfl
@[simp, grind =] theorem dimField_4 (p : DimParameters) (X : EuclideanSpace ℝ (Fin 5)) :
    dimField p X 4 = p.η * (X 2 + X 3) * X 4 - p.μ_D * X 4 := rfl

/-- Smoothness (`C^∞`) of the reduced 5D vector field `dimField p`. -/
theorem contDiff_dimField (p : DimParameters) : ContDiff ℝ ⊤ (dimField p) := by
  refine contDiff_toLp_fin fun i ↦ ?_
  have hc (k : Fin 5) : ContDiff ℝ ⊤ (fun X : EuclideanSpace ℝ (Fin 5) ↦ X k) :=
    (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ).contDiff
  fin_cases i
  · exact (contDiff_const.sub ((contDiff_const.mul (hc 0)).mul (hc 3))).sub
      (contDiff_const.mul (hc 0))
  · exact ((contDiff_const.mul (hc 0)).mul (hc 3)).sub (contDiff_const.mul (hc 1))
  · exact (contDiff_const.mul ((hc 2).add (hc 3))).sub
      (((contDiff_const.mul (hc 1)).add (contDiff_const.mul (hc 4))).mul (hc 2))
  · exact ((contDiff_const.mul (hc 1)).mul (hc 2)).sub
      ((contDiff_const.mul (hc 4)).mul (hc 3))
  · exact ((contDiff_const.mul ((hc 2).add (hc 3))).mul (hc 4)).sub
      (contDiff_const.mul (hc 4))

/-- Dimensionless 5D vector field `(3.3)` (`\label{eq: modelo SILV}`) on
`EuclideanSpace ℝ (Fin 5)` ordering `(S_h, I_h, S_v, I_v, D)`. -/
def dimlessField (p : DimlessParameters) (X : EuclideanSpace ℝ (Fin 5)) :
    EuclideanSpace ℝ (Fin 5) :=
  vec5
    (p.μ_h * (1 - X 0) - p.B_h * X 0 * X 3)
    (p.B_h * X 0 * X 3 - (p.γ + p.μ_h) * X 1)
    ((X 2 + X 3) - p.B_v * X 2 * X 1 - X 4 * X 2)
    (p.B_v * X 2 * X 1 - X 4 * X 3)
    ((X 2 + X 3) * p.μ_D * X 4 - p.μ_D * X 4)

theorem dimlessField_def (p : DimlessParameters) (X : EuclideanSpace ℝ (Fin 5)) :
    dimlessField p X = vec5
      (p.μ_h * (1 - X 0) - p.B_h * X 0 * X 3)
      (p.B_h * X 0 * X 3 - (p.γ + p.μ_h) * X 1)
      ((X 2 + X 3) - p.B_v * X 2 * X 1 - X 4 * X 2)
      (p.B_v * X 2 * X 1 - X 4 * X 3)
      ((X 2 + X 3) * p.μ_D * X 4 - p.μ_D * X 4) := rfl

@[simp, grind =] theorem dimlessField_0 (p : DimlessParameters) (X : EuclideanSpace ℝ (Fin 5)) :
    dimlessField p X 0 = p.μ_h * (1 - X 0) - p.B_h * X 0 * X 3 := rfl
@[simp, grind =] theorem dimlessField_1 (p : DimlessParameters) (X : EuclideanSpace ℝ (Fin 5)) :
    dimlessField p X 1 = p.B_h * X 0 * X 3 - (p.γ + p.μ_h) * X 1 := rfl
@[simp, grind =] theorem dimlessField_2 (p : DimlessParameters) (X : EuclideanSpace ℝ (Fin 5)) :
    dimlessField p X 2 = (X 2 + X 3) - p.B_v * X 2 * X 1 - X 4 * X 2 := rfl
@[simp, grind =] theorem dimlessField_3 (p : DimlessParameters) (X : EuclideanSpace ℝ (Fin 5)) :
    dimlessField p X 3 = p.B_v * X 2 * X 1 - X 4 * X 3 := rfl
@[simp, grind =] theorem dimlessField_4 (p : DimlessParameters) (X : EuclideanSpace ℝ (Fin 5)) :
    dimlessField p X 4 = (X 2 + X 3) * p.μ_D * X 4 - p.μ_D * X 4 := rfl

/-- Smoothness (`C^∞`) of the dimensionless 5D vector field `dimlessField p`. -/
theorem contDiff_dimlessField (p : DimlessParameters) : ContDiff ℝ ⊤ (dimlessField p) := by
  refine contDiff_toLp_fin fun i ↦ ?_
  have hc (k : Fin 5) : ContDiff ℝ ⊤ (fun X : EuclideanSpace ℝ (Fin 5) ↦ X k) :=
    (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ).contDiff
  fin_cases i
  · exact (contDiff_const.mul (contDiff_const.sub (hc 0))).sub
      ((contDiff_const.mul (hc 0)).mul (hc 3))
  · exact ((contDiff_const.mul (hc 0)).mul (hc 3)).sub (contDiff_const.mul (hc 1))
  · exact (((hc 2).add (hc 3)).sub ((contDiff_const.mul (hc 2)).mul (hc 1))).sub
      ((hc 4).mul (hc 2))
  · exact ((contDiff_const.mul (hc 2)).mul (hc 1)).sub ((hc 4).mul (hc 3))
  · exact ((((hc 2).add (hc 3)).mul contDiff_const).mul (hc 4)).sub (contDiff_const.mul (hc 4))

/-- Dimensionless 2D Lotka--Volterra vector field `(3.3a)` (`\label{eq: LV simple}`) on
`EuclideanSpace ℝ (Fin 2)` ordering `(N_v, D)`. -/
def dimlessLVField (p : DimlessParameters) (Y : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  vec2 ((1 - Y 1) * Y 0) (p.μ_D * (Y 0 - 1) * Y 1)

theorem dimlessLVField_def (p : DimlessParameters) (Y : EuclideanSpace ℝ (Fin 2)) :
    dimlessLVField p Y = vec2 ((1 - Y 1) * Y 0) (p.μ_D * (Y 0 - 1) * Y 1) := rfl

@[simp, grind =] theorem dimlessLVField_0 (p : DimlessParameters) (Y : EuclideanSpace ℝ (Fin 2)) :
    dimlessLVField p Y 0 = (1 - Y 1) * Y 0 := rfl
@[simp, grind =] theorem dimlessLVField_1 (p : DimlessParameters) (Y : EuclideanSpace ℝ (Fin 2)) :
    dimlessLVField p Y 1 = p.μ_D * (Y 0 - 1) * Y 1 := rfl

/-- Smoothness (`C^∞`) of the dimensionless Lotka--Volterra vector field `dimlessLVField p`. -/
theorem contDiff_dimlessLVField (p : DimlessParameters) : ContDiff ℝ ⊤ (dimlessLVField p) := by
  refine contDiff_toLp_fin fun i ↦ ?_
  have hc (k : Fin 2) : ContDiff ℝ ⊤ (fun Y : EuclideanSpace ℝ (Fin 2) ↦ Y k) :=
    (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
  fin_cases i
  · exact (contDiff_const.sub (hc 1)).mul (hc 0)
  · exact (contDiff_const.mul ((hc 0).sub contDiff_const)).mul (hc 1)

end VectorFields

/-! ### Conservation of $N_h$, 6D $\leftrightarrow$ 5D Reduction, LV Subsystems, and Rescaling -/

section ReductionAndRescaling

private lemma hasDerivWithinAt_coord {n : ℕ} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    {v : EuclideanSpace ℝ (Fin n)} {s : Set ℝ} {t : ℝ} (hd : HasDerivWithinAt x v s t)
    (i : Fin n) : HasDerivWithinAt (fun r ↦ x r i) (v i) s t :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt t hd

private lemma hasDerivWithinAt_of_coords {n : ℕ} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    {v : EuclideanSpace ℝ (Fin n)} {s : Set ℝ} {t : ℝ}
    (hc : ∀ i, HasDerivWithinAt (fun r ↦ x r i) (v i) s t) :
    HasDerivWithinAt x v s t := by
  have hpi : HasDerivWithinAt (fun r i ↦ x r i) (fun i ↦ v i) s t :=
    hasDerivWithinAt_pi.mpr hc
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.hasFDerivAt.comp_hasDerivWithinAt
    t hpi

/-- Sum of human compartment derivatives in `(2.1)` equals `μ_h * (N_h - (S_h + I_h + R_h))`. -/
theorem dimSixField_human_sum (p : DimParameters) (X : EuclideanSpace ℝ (Fin 6)) :
    dimSixField p X 0 + dimSixField p X 1 + dimSixField p X 2 =
      p.μ_h * (p.N_h - (X 0 + X 1 + X 2)) := by
  simp only [dimSixField_0, dimSixField_1, dimSixField_2]; ring

/-- Along any forward solution of `(2.1)` on `[0, ∞)`, `S_h(t) + I_h(t) + R_h(t) - N_h` decays
as `(S_h(0) + I_h(0) + R_h(0) - N_h) * exp (-μ_h * t)`. -/
theorem human_sum_sub_eq_of_dimSixSol {p : DimParameters} {X₀ : EuclideanSpace ℝ (Fin 6)}
    {X : ℝ → EuclideanSpace ℝ (Fin 6)}
    (hX : ODE.IsGlobalForwardODESol (dimSixField p) univ X₀ X) {t : ℝ} (ht : 0 ≤ t) :
    (X t 0 + X t 1 + X t 2) - p.N_h =
      ((X₀ 0 + X₀ 1 + X₀ 2) - p.N_h) * Real.exp (-p.μ_h * t) := by
  let g : ℝ → ℝ := fun r ↦ ((X r 0 + X r 1 + X r 2) - p.N_h) * Real.exp (p.μ_h * r)
  have hg_zero : ∀ r ∈ Ici (0 : ℝ), HasDerivWithinAt g 0 (Ici 0) r := fun r hr ↦ by
    have hd0 := hasDerivWithinAt_coord (hX.hasDerivWithinAt hr) 0
    have hd1 := hasDerivWithinAt_coord (hX.hasDerivWithinAt hr) 1
    have hd2 := hasDerivWithinAt_coord (hX.hasDerivWithinAt hr) 2
    have hsum : HasDerivWithinAt (fun s ↦ (X s 0 + X s 1 + X s 2) - p.N_h)
        (-p.μ_h * ((X r 0 + X r 1 + X r 2) - p.N_h)) (Ici 0) r := by
      refine ((hd0.add hd1).add hd2).sub_const p.N_h |>.congr_deriv ?_
      have h := dimSixField_human_sum p (X r)
      linarith
    have hexp : HasDerivWithinAt (fun s ↦ Real.exp (p.μ_h * s))
        (p.μ_h * Real.exp (p.μ_h * r)) (Ici 0) r := by
      have hlin : HasDerivAt (fun s ↦ p.μ_h * s) p.μ_h r := by
        simpa using (hasDerivAt_id r).const_mul p.μ_h
      exact (hlin.exp.congr_deriv (by ring)).hasDerivWithinAt
    exact (hsum.mul hexp).congr_deriv (by ring)
  have hg_const : g t = g 0 := by
    refine (convex_Ici (0 : ℝ)).is_const_of_fderivWithin_eq_zero
      (fun r hr ↦ (hg_zero r hr).differentiableWithinAt) (fun r hr ↦ ?_) ht le_rfl
    ext; exact (hg_zero r hr).derivWithin (uniqueDiffOn_Ici 0 r hr)
  dsimp only [g] at hg_const
  rw [hX.apply_zero, mul_zero, Real.exp_zero, mul_one] at hg_const
  have hmul := congrArg (· * Real.exp (-p.μ_h * t)) hg_const
  calc
    (X t 0 + X t 1 + X t 2) - p.N_h
        = (((X t 0 + X t 1 + X t 2) - p.N_h) * Real.exp (p.μ_h * t)) * Real.exp (-p.μ_h * t) := by
            rw [mul_assoc, ← Real.exp_add]; ring_nf; simp
    _ = ((X₀ 0 + X₀ 1 + X₀ 2) - p.N_h) * Real.exp (-p.μ_h * t) := hmul

/-- Total human population conservation in `(2.1)`: if $S_h(0) + I_h(0) + R_h(0) = N_h$, then
$S_h(t) + I_h(t) + R_h(t) = N_h$ for all $t \ge 0$. -/
theorem sum_human_dimSix_eq_of_init {p : DimParameters} {X₀ : EuclideanSpace ℝ (Fin 6)}
    {X : ℝ → EuclideanSpace ℝ (Fin 6)}
    (hX : ODE.IsGlobalForwardODESol (dimSixField p) univ X₀ X)
    (hsum : X₀ 0 + X₀ 1 + X₀ 2 = p.N_h) {t : ℝ} (ht : 0 ≤ t) :
    X t 0 + X t 1 + X t 2 = p.N_h := by
  have h := human_sum_sub_eq_of_dimSixSol hX ht
  rw [hsum, sub_self, zero_mul] at h
  linarith

/-- Project a 6D state `(S_h, I_h, R_h, S_v, I_v, D)` to 5D `(S_h, I_h, S_v, I_v, D)`. -/
def project6To5 (X : EuclideanSpace ℝ (Fin 6)) : EuclideanSpace ℝ (Fin 5) :=
  vec5 (X 0) (X 1) (X 3) (X 4) (X 5)

@[simp, grind =] theorem project6To5_0 (X : EuclideanSpace ℝ (Fin 6)) : project6To5 X 0 = X 0 := rfl
@[simp, grind =] theorem project6To5_1 (X : EuclideanSpace ℝ (Fin 6)) : project6To5 X 1 = X 1 := rfl
@[simp, grind =] theorem project6To5_2 (X : EuclideanSpace ℝ (Fin 6)) : project6To5 X 2 = X 3 := rfl
@[simp, grind =] theorem project6To5_3 (X : EuclideanSpace ℝ (Fin 6)) : project6To5 X 3 = X 4 := rfl
@[simp, grind =] theorem project6To5_4 (X : EuclideanSpace ℝ (Fin 6)) : project6To5 X 4 = X 5 := rfl

/-- Lift a 5D state `(S_h, I_h, S_v, I_v, D)` to 6D with $R_h = N_h - S_h - I_h$. -/
def lift5To6 (p : DimParameters) (X : EuclideanSpace ℝ (Fin 5)) : EuclideanSpace ℝ (Fin 6) :=
  vec6 (X 0) (X 1) (p.N_h - X 0 - X 1) (X 2) (X 3) (X 4)

@[simp, grind =] theorem lift5To6_0 (p : DimParameters) (X : EuclideanSpace ℝ (Fin 5)) :
    lift5To6 p X 0 = X 0 := rfl
@[simp, grind =] theorem lift5To6_1 (p : DimParameters) (X : EuclideanSpace ℝ (Fin 5)) :
    lift5To6 p X 1 = X 1 := rfl
@[simp, grind =] theorem lift5To6_2 (p : DimParameters) (X : EuclideanSpace ℝ (Fin 5)) :
    lift5To6 p X 2 = p.N_h - X 0 - X 1 := rfl
@[simp, grind =] theorem lift5To6_3 (p : DimParameters) (X : EuclideanSpace ℝ (Fin 5)) :
    lift5To6 p X 3 = X 2 := rfl
@[simp, grind =] theorem lift5To6_4 (p : DimParameters) (X : EuclideanSpace ℝ (Fin 5)) :
    lift5To6 p X 4 = X 3 := rfl
@[simp, grind =] theorem lift5To6_5 (p : DimParameters) (X : EuclideanSpace ℝ (Fin 5)) :
    lift5To6 p X 5 = X 4 := rfl

/-- Exact dimension-reduction equivalence: when $S_h(0) + I_h(0) + R_h(0) = N_h$, `X` solves
the 6D model `(2.1)` on `[0, ∞)` iff `project6To5 ∘ X` solves `(2.3)` and
`X t = lift5To6 p (project6To5 (X t))` for all $t \ge 0$. -/
theorem dimSixSol_iff_dimSol {p : DimParameters} {X₀ : EuclideanSpace ℝ (Fin 6)}
    (hsum : X₀ 0 + X₀ 1 + X₀ 2 = p.N_h) {X : ℝ → EuclideanSpace ℝ (Fin 6)} :
    ODE.IsGlobalForwardODESol (dimSixField p) univ X₀ X ↔
      ODE.IsGlobalForwardODESol (dimField p) univ (project6To5 X₀) (fun t ↦ project6To5 (X t)) ∧
        ∀ t ≥ 0, X t 2 = p.N_h - X t 0 - X t 1 := by
  constructor
  · intro hX
    refine ⟨⟨by ext i; fin_cases i <;> simp [hX.apply_zero], fun _ _ ↦ trivial,
        fun t ht ↦ ?_⟩, fun t ht ↦ by linarith [sum_human_dimSix_eq_of_init hX hsum ht]⟩
    refine hasDerivWithinAt_of_coords fun i ↦ ?_
    have hd := hX.hasDerivWithinAt ht
    fin_cases i
    · change HasDerivWithinAt (fun r ↦ project6To5 (X r) 0) (dimField p (project6To5 (X t)) 0)
        (Ici 0) t
      simpa only [project6To5_0, project6To5_3, dimField_0, dimSixField_0] using
        hasDerivWithinAt_coord hd 0
    · change HasDerivWithinAt (fun r ↦ project6To5 (X r) 1) (dimField p (project6To5 (X t)) 1)
        (Ici 0) t
      simpa only [project6To5_0, project6To5_1, project6To5_3, dimField_1, dimSixField_1] using
        hasDerivWithinAt_coord hd 1
    · change HasDerivWithinAt (fun r ↦ project6To5 (X r) 2) (dimField p (project6To5 (X t)) 2)
        (Ici 0) t
      simpa only [project6To5_1, project6To5_2, project6To5_3, project6To5_4, dimField_2,
        dimSixField_3] using hasDerivWithinAt_coord hd 3
    · change HasDerivWithinAt (fun r ↦ project6To5 (X r) 3) (dimField p (project6To5 (X t)) 3)
        (Ici 0) t
      simpa only [project6To5_1, project6To5_2, project6To5_3, project6To5_4, dimField_3,
        dimSixField_4] using hasDerivWithinAt_coord hd 4
    · change HasDerivWithinAt (fun r ↦ project6To5 (X r) 4) (dimField p (project6To5 (X t)) 4)
        (Ici 0) t
      simpa only [project6To5_2, project6To5_3, project6To5_4, dimField_4, dimSixField_5] using
        hasDerivWithinAt_coord hd 5
  · rintro ⟨h5, hR⟩
    refine ⟨?_, fun _ _ ↦ trivial, fun t ht ↦ ?_⟩
    · ext i; fin_cases i
      · exact congrFun (congrArg WithLp.ofLp h5.apply_zero) 0
      · exact congrFun (congrArg WithLp.ofLp h5.apply_zero) 1
      · have h0 := hR 0 le_rfl
        have h00 := congrFun (congrArg WithLp.ofLp h5.apply_zero) 0
        have h01 := congrFun (congrArg WithLp.ofLp h5.apply_zero) 1
        simp only [project6To5_0, project6To5_1] at h00 h01
        dsimp
        linarith
      · exact congrFun (congrArg WithLp.ofLp h5.apply_zero) 2
      · exact congrFun (congrArg WithLp.ofLp h5.apply_zero) 3
      · exact congrFun (congrArg WithLp.ofLp h5.apply_zero) 4
    · refine hasDerivWithinAt_of_coords fun i ↦ ?_
      have hd := h5.hasDerivWithinAt ht
      fin_cases i
      · change HasDerivWithinAt (fun r ↦ X r 0) (dimSixField p (X t) 0) (Ici 0) t
        simpa only [project6To5_0, project6To5_3, dimField_0, dimSixField_0] using
          hasDerivWithinAt_coord hd 0
      · change HasDerivWithinAt (fun r ↦ X r 1) (dimSixField p (X t) 1) (Ici 0) t
        simpa only [project6To5_0, project6To5_1, project6To5_3, dimField_1, dimSixField_1] using
          hasDerivWithinAt_coord hd 1
      · change HasDerivWithinAt (fun r ↦ X r 2) (dimSixField p (X t) 2) (Ici 0) t
        have hd0 := hasDerivWithinAt_coord hd 0
        have hd1 := hasDerivWithinAt_coord hd 1
        have hsub : HasDerivWithinAt (fun r ↦ p.N_h - X r 0 - X r 1)
            (0 - dimField p (project6To5 (X t)) 0 - dimField p (project6To5 (X t)) 1) (Ici 0) t :=
          ((hasDerivWithinAt_const t _ p.N_h).sub hd0).sub hd1
        refine (hsub.congr_of_eventuallyEq_of_mem ?_ ht).congr_deriv ?_
        · filter_upwards [self_mem_nhdsWithin] with r hr; exact hR r hr
        · simp only [dimField_0, dimField_1, project6To5_0, project6To5_1, project6To5_3,
            dimSixField_2]
          rw [hR t ht]
          ring
      · change HasDerivWithinAt (fun r ↦ X r 3) (dimSixField p (X t) 3) (Ici 0) t
        simpa only [project6To5_1, project6To5_2, project6To5_3, project6To5_4, dimField_2,
          dimSixField_3] using hasDerivWithinAt_coord hd 2
      · change HasDerivWithinAt (fun r ↦ X r 4) (dimSixField p (X t) 4) (Ici 0) t
        simpa only [project6To5_1, project6To5_2, project6To5_3, project6To5_4, dimField_3,
          dimSixField_4] using hasDerivWithinAt_coord hd 3
      · change HasDerivWithinAt (fun r ↦ X r 5) (dimSixField p (X t) 5) (Ici 0) t
        simpa only [project6To5_2, project6To5_3, project6To5_4, dimField_4, dimSixField_5] using
          hasDerivWithinAt_coord hd 4

/-- Along any solution of `(2.3)`, `(N_v, D) = (S_v + I_v, D)` solves the dimensional
Lotka--Volterra system `(2.2)`. -/
theorem hasDerivWithinAt_dimLV_of_dimSol {p : DimParameters} {X : ℝ → EuclideanSpace ℝ (Fin 5)}
    {s : Set ℝ} {t : ℝ} (hd : HasDerivWithinAt X (dimField p (X t)) s t) :
    HasDerivWithinAt (fun r ↦ vec2 (X r 2 + X r 3) (X r 4))
      (dimLVField p (vec2 (X t 2 + X t 3) (X t 4))) s t := by
  refine hasDerivWithinAt_of_coords fun i ↦ ?_
  fin_cases i
  · change HasDerivWithinAt (fun r ↦ vec2 (X r 2 + X r 3) (X r 4) 0)
      (dimLVField p (vec2 (X t 2 + X t 3) (X t 4)) 0) s t
    have h23 := (hasDerivWithinAt_coord hd 2).add (hasDerivWithinAt_coord hd 3)
    refine h23.congr_deriv ?_
    simp only [dimField_2, dimField_3, dimLVField_0, vec2_0, vec2_1]; ring
  · change HasDerivWithinAt (fun r ↦ vec2 (X r 2 + X r 3) (X r 4) 1)
      (dimLVField p (vec2 (X t 2 + X t 3) (X t 4)) 1) s t
    have h4 := hasDerivWithinAt_coord hd 4
    refine h4.congr_deriv ?_
    simp only [dimField_4, dimLVField_1, vec2_0, vec2_1]; ring

/-- Along any solution of `(3.3)`, `(N_v, D) = (S_v + I_v, D)` solves the dimensionless
Lotka--Volterra system `(3.3a)`. -/
theorem hasDerivWithinAt_dimlessLV_of_dimlessSol {p : DimlessParameters}
    {X : ℝ → EuclideanSpace ℝ (Fin 5)} {s : Set ℝ} {t : ℝ}
    (hd : HasDerivWithinAt X (dimlessField p (X t)) s t) :
    HasDerivWithinAt (fun r ↦ vec2 (X r 2 + X r 3) (X r 4))
      (dimlessLVField p (vec2 (X t 2 + X t 3) (X t 4))) s t := by
  refine hasDerivWithinAt_of_coords fun i ↦ ?_
  fin_cases i
  · change HasDerivWithinAt (fun r ↦ vec2 (X r 2 + X r 3) (X r 4) 0)
      (dimlessLVField p (vec2 (X t 2 + X t 3) (X t 4)) 0) s t
    have h23 := (hasDerivWithinAt_coord hd 2).add (hasDerivWithinAt_coord hd 3)
    refine h23.congr_deriv ?_
    simp only [dimlessField_2, dimlessField_3, dimlessLVField_0, vec2_0, vec2_1]; ring
  · change HasDerivWithinAt (fun r ↦ vec2 (X r 2 + X r 3) (X r 4) 1)
      (dimlessLVField p (vec2 (X t 2 + X t 3) (X t 4)) 1) s t
    have h4 := hasDerivWithinAt_coord hd 4
    refine h4.congr_deriv ?_
    simp only [dimlessField_4, dimlessLVField_1, vec2_0, vec2_1]; ring

/-- State rescaling `(3.1)` sending `(S_h, I_h, S_v, I_v, D)` to `(s_h, i_h, s_v, i_v, d)`. -/
noncomputable def rescaleState (p : DimParameters) (X : EuclideanSpace ℝ (Fin 5)) :
    EuclideanSpace ℝ (Fin 5) :=
  vec5 (X 0 / p.N_h) (X 1 / p.N_h) (X 2 / p.nvStar) (X 3 / p.nvStar) (X 4 / p.dStar)

@[simp, grind =] theorem rescaleState_0 (p : DimParameters) (X : EuclideanSpace ℝ (Fin 5)) :
    rescaleState p X 0 = X 0 / p.N_h := rfl
@[simp, grind =] theorem rescaleState_1 (p : DimParameters) (X : EuclideanSpace ℝ (Fin 5)) :
    rescaleState p X 1 = X 1 / p.N_h := rfl
@[simp, grind =] theorem rescaleState_2 (p : DimParameters) (X : EuclideanSpace ℝ (Fin 5)) :
    rescaleState p X 2 = X 2 / p.nvStar := rfl
@[simp, grind =] theorem rescaleState_3 (p : DimParameters) (X : EuclideanSpace ℝ (Fin 5)) :
    rescaleState p X 3 = X 3 / p.nvStar := rfl
@[simp, grind =] theorem rescaleState_4 (p : DimParameters) (X : EuclideanSpace ℝ (Fin 5)) :
    rescaleState p X 4 = X 4 / p.dStar := rfl

/-- Inverse state rescaling recovering dimensional variables `(S_h, I_h, S_v, I_v, D)`. -/
noncomputable def unscaleState (p : DimParameters) (Y : EuclideanSpace ℝ (Fin 5)) :
    EuclideanSpace ℝ (Fin 5) :=
  vec5 (p.N_h * Y 0) (p.N_h * Y 1) (p.nvStar * Y 2) (p.nvStar * Y 3) (p.dStar * Y 4)

@[simp, grind =] theorem unscaleState_0 (p : DimParameters) (Y : EuclideanSpace ℝ (Fin 5)) :
    unscaleState p Y 0 = p.N_h * Y 0 := rfl
@[simp, grind =] theorem unscaleState_1 (p : DimParameters) (Y : EuclideanSpace ℝ (Fin 5)) :
    unscaleState p Y 1 = p.N_h * Y 1 := rfl
@[simp, grind =] theorem unscaleState_2 (p : DimParameters) (Y : EuclideanSpace ℝ (Fin 5)) :
    unscaleState p Y 2 = p.nvStar * Y 2 := rfl
@[simp, grind =] theorem unscaleState_3 (p : DimParameters) (Y : EuclideanSpace ℝ (Fin 5)) :
    unscaleState p Y 3 = p.nvStar * Y 3 := rfl
@[simp, grind =] theorem unscaleState_4 (p : DimParameters) (Y : EuclideanSpace ℝ (Fin 5)) :
    unscaleState p Y 4 = p.dStar * Y 4 := rfl

theorem rescaleState_unscaleState {p : DimParameters} (hp : p.IsPositive)
    (Y : EuclideanSpace ℝ (Fin 5)) : rescaleState p (unscaleState p Y) = Y := by
  ext i; fin_cases i
  · simp [hp.2.2.2.2.2.2.2.2.2.ne']
  · simp [hp.2.2.2.2.2.2.2.2.2.ne']
  · simp [hp.nvStar_pos.ne']
  · simp [hp.nvStar_pos.ne']
  · simp [hp.dStar_pos.ne']

theorem unscaleState_rescaleState {p : DimParameters} (hp : p.IsPositive)
    (X : EuclideanSpace ℝ (Fin 5)) : unscaleState p (rescaleState p X) = X := by
  ext i; fin_cases i
  · exact mul_div_cancel₀ _ hp.2.2.2.2.2.2.2.2.2.ne'
  · exact mul_div_cancel₀ _ hp.2.2.2.2.2.2.2.2.2.ne'
  · exact mul_div_cancel₀ _ hp.nvStar_pos.ne'
  · exact mul_div_cancel₀ _ hp.nvStar_pos.ne'
  · exact mul_div_cancel₀ _ hp.dStar_pos.ne'

theorem rescaleState_mem_nonnegOrthant_iff {p : DimParameters} (hp : p.IsPositive)
    {X : EuclideanSpace ℝ (Fin 5)} :
    rescaleState p X ∈ ODE.nonnegOrthant (Fin 5) ↔ X ∈ ODE.nonnegOrthant (Fin 5) := by
  rw [ODE.mem_nonnegOrthant_iff, ODE.mem_nonnegOrthant_iff]
  constructor
  · intro h i; fin_cases i
    · exact mul_nonneg hp.2.2.2.2.2.2.2.2.2.le (h 0) |>.trans_eq
        (mul_div_cancel₀ _ hp.2.2.2.2.2.2.2.2.2.ne')
    · exact mul_nonneg hp.2.2.2.2.2.2.2.2.2.le (h 1) |>.trans_eq
        (mul_div_cancel₀ _ hp.2.2.2.2.2.2.2.2.2.ne')
    · exact mul_nonneg hp.nvStar_pos.le (h 2) |>.trans_eq
        (mul_div_cancel₀ _ hp.nvStar_pos.ne')
    · exact mul_nonneg hp.nvStar_pos.le (h 3) |>.trans_eq
        (mul_div_cancel₀ _ hp.nvStar_pos.ne')
    · exact mul_nonneg hp.dStar_pos.le (h 4) |>.trans_eq
        (mul_div_cancel₀ _ hp.dStar_pos.ne')
  · intro h i; fin_cases i
    · exact div_nonneg (h 0) hp.2.2.2.2.2.2.2.2.2.le
    · exact div_nonneg (h 1) hp.2.2.2.2.2.2.2.2.2.le
    · exact div_nonneg (h 2) hp.nvStar_pos.le
    · exact div_nonneg (h 3) hp.nvStar_pos.le
    · exact div_nonneg (h 4) hp.dStar_pos.le

/-- Coordinatewise chain-rule identity tying `dimField` to `dimlessField` under `rescaleState`. -/
theorem rescaleState_dimField {p : DimParameters} (hp : p.IsPositive)
    (X : EuclideanSpace ℝ (Fin 5)) :
    rescaleState p (dimField p X) = p.μ_v • dimlessField p.toDimless (rescaleState p X) := by
  have hμv := hp.2.1.ne'
  have hNh := hp.2.2.2.2.2.2.2.2.2.ne'
  have hη := hp.2.2.2.2.2.1.ne'
  have hα := hp.2.2.2.2.1.ne'
  have hμD := hp.2.2.1.ne'
  ext i; fin_cases i <;>
    simp [dimField, dimlessField, rescaleState, DimParameters.toDimless,
      DimParameters.nvStar, DimParameters.dStar] <;>
    field_simp <;> ring

/-- Exact forward-solution equivalence between dimensional system `(2.3)` and nondimensional
system `(3.3)` under time rescaling `τ = μ_v * t`. -/
theorem dimSol_iff_dimlessSol {p : DimParameters} (hp : p.IsPositive)
    {X₀ : EuclideanSpace ℝ (Fin 5)} {X : ℝ → EuclideanSpace ℝ (Fin 5)} :
    ODE.IsGlobalForwardODESol (dimField p) univ X₀ X ↔
      ODE.IsGlobalForwardODESol (dimlessField p.toDimless) univ (rescaleState p X₀)
        (fun τ ↦ rescaleState p (X (τ / p.μ_v))) := by
  have hμv : 0 < p.μ_v := hp.2.1
  have hNh : p.N_h ≠ 0 := hp.2.2.2.2.2.2.2.2.2.ne'
  have hnv : p.nvStar ≠ 0 := hp.nvStar_pos.ne'
  have hd : p.dStar ≠ 0 := hp.dStar_pos.ne'
  constructor
  · intro hX
    refine ⟨by simp [hX.apply_zero], fun _ _ ↦ trivial, fun τ hτ ↦ ?_⟩
    have hdiv : τ / p.μ_v ∈ Ici (0 : ℝ) := div_nonneg hτ hμv.le
    have hmaps : MapsTo (fun s : ℝ ↦ s / p.μ_v) (Ici 0) (Ici 0) :=
      fun s hs ↦ div_nonneg hs hμv.le
    have hlin : HasDerivWithinAt (fun s : ℝ ↦ s / p.μ_v) p.μ_v⁻¹ (Ici 0) τ := by
      simpa using ((hasDerivAt_id τ).div_const p.μ_v).hasDerivWithinAt
    have hcomp := (hX.hasDerivWithinAt hdiv).scomp τ hlin hmaps
    refine hasDerivWithinAt_of_coords fun i ↦ ?_
    have hi := hasDerivWithinAt_coord hcomp i
    have hrs := rescaleState_dimField hp (X (τ / p.μ_v))
    fin_cases i
    · change HasDerivWithinAt (fun r ↦ (X (r / p.μ_v)) 0 / p.N_h)
        (dimlessField p.toDimless (rescaleState p (X (τ / p.μ_v))) 0) (Ici 0) τ
      have hrs0 := congrFun (congrArg WithLp.ofLp hrs) 0
      simp only [rescaleState_0, PiLp.smul_apply, smul_eq_mul] at hrs0
      refine (hi.div_const p.N_h).congr_deriv ?_
      calc p.μ_v⁻¹ * dimField p (X (τ / p.μ_v)) 0 / p.N_h
          = p.μ_v⁻¹ * (dimField p (X (τ / p.μ_v)) 0 / p.N_h) := by ring
        _ = p.μ_v⁻¹ * (p.μ_v * dimlessField p.toDimless (rescaleState p (X (τ / p.μ_v))) 0) := by
            rw [hrs0]
        _ = dimlessField p.toDimless (rescaleState p (X (τ / p.μ_v))) 0 :=
            inv_mul_cancel_left₀ hμv.ne' _
    · change HasDerivWithinAt (fun r ↦ (X (r / p.μ_v)) 1 / p.N_h)
        (dimlessField p.toDimless (rescaleState p (X (τ / p.μ_v))) 1) (Ici 0) τ
      have hrs1 := congrFun (congrArg WithLp.ofLp hrs) 1
      simp only [rescaleState_1, PiLp.smul_apply, smul_eq_mul] at hrs1
      refine (hi.div_const p.N_h).congr_deriv ?_
      calc p.μ_v⁻¹ * dimField p (X (τ / p.μ_v)) 1 / p.N_h
          = p.μ_v⁻¹ * (dimField p (X (τ / p.μ_v)) 1 / p.N_h) := by ring
        _ = p.μ_v⁻¹ * (p.μ_v * dimlessField p.toDimless (rescaleState p (X (τ / p.μ_v))) 1) := by
            rw [hrs1]
        _ = dimlessField p.toDimless (rescaleState p (X (τ / p.μ_v))) 1 :=
            inv_mul_cancel_left₀ hμv.ne' _
    · change HasDerivWithinAt (fun r ↦ (X (r / p.μ_v)) 2 / p.nvStar)
        (dimlessField p.toDimless (rescaleState p (X (τ / p.μ_v))) 2) (Ici 0) τ
      have hrs2 := congrFun (congrArg WithLp.ofLp hrs) 2
      simp only [rescaleState_2, PiLp.smul_apply, smul_eq_mul] at hrs2
      refine (hi.div_const p.nvStar).congr_deriv ?_
      calc p.μ_v⁻¹ * dimField p (X (τ / p.μ_v)) 2 / p.nvStar
          = p.μ_v⁻¹ * (dimField p (X (τ / p.μ_v)) 2 / p.nvStar) := by ring
        _ = p.μ_v⁻¹ * (p.μ_v * dimlessField p.toDimless (rescaleState p (X (τ / p.μ_v))) 2) := by
            rw [hrs2]
        _ = dimlessField p.toDimless (rescaleState p (X (τ / p.μ_v))) 2 :=
            inv_mul_cancel_left₀ hμv.ne' _
    · change HasDerivWithinAt (fun r ↦ (X (r / p.μ_v)) 3 / p.nvStar)
        (dimlessField p.toDimless (rescaleState p (X (τ / p.μ_v))) 3) (Ici 0) τ
      have hrs3 := congrFun (congrArg WithLp.ofLp hrs) 3
      simp only [rescaleState_3, PiLp.smul_apply, smul_eq_mul] at hrs3
      refine (hi.div_const p.nvStar).congr_deriv ?_
      calc p.μ_v⁻¹ * dimField p (X (τ / p.μ_v)) 3 / p.nvStar
          = p.μ_v⁻¹ * (dimField p (X (τ / p.μ_v)) 3 / p.nvStar) := by ring
        _ = p.μ_v⁻¹ * (p.μ_v * dimlessField p.toDimless (rescaleState p (X (τ / p.μ_v))) 3) := by
            rw [hrs3]
        _ = dimlessField p.toDimless (rescaleState p (X (τ / p.μ_v))) 3 :=
            inv_mul_cancel_left₀ hμv.ne' _
    · change HasDerivWithinAt (fun r ↦ (X (r / p.μ_v)) 4 / p.dStar)
        (dimlessField p.toDimless (rescaleState p (X (τ / p.μ_v))) 4) (Ici 0) τ
      have hrs4 := congrFun (congrArg WithLp.ofLp hrs) 4
      simp only [rescaleState_4, PiLp.smul_apply, smul_eq_mul] at hrs4
      refine (hi.div_const p.dStar).congr_deriv ?_
      calc p.μ_v⁻¹ * dimField p (X (τ / p.μ_v)) 4 / p.dStar
          = p.μ_v⁻¹ * (dimField p (X (τ / p.μ_v)) 4 / p.dStar) := by ring
        _ = p.μ_v⁻¹ * (p.μ_v * dimlessField p.toDimless (rescaleState p (X (τ / p.μ_v))) 4) := by
            rw [hrs4]
        _ = dimlessField p.toDimless (rescaleState p (X (τ / p.μ_v))) 4 :=
            inv_mul_cancel_left₀ hμv.ne' _
  · intro hY
    refine ⟨?_, fun _ _ ↦ trivial, fun t ht ↦ ?_⟩
    · have h0 := hY.apply_zero
      rw [zero_div] at h0
      exact (unscaleState_rescaleState hp (X 0) ▸ unscaleState_rescaleState hp X₀ ▸
        congrArg (unscaleState p) h0)
    · have hmul : p.μ_v * t ∈ Ici (0 : ℝ) := mul_nonneg hμv.le ht
      have hmaps : MapsTo (fun s : ℝ ↦ p.μ_v * s) (Ici 0) (Ici 0) :=
        fun s hs ↦ mul_nonneg hμv.le hs
      have hlin : HasDerivWithinAt (fun s : ℝ ↦ p.μ_v * s) p.μ_v (Ici 0) t := by
        simpa using ((hasDerivAt_id t).const_mul p.μ_v).hasDerivWithinAt
      have hcomp := (hY.hasDerivWithinAt hmul).scomp t hlin hmaps
      have hscaled : HasDerivWithinAt (fun s : ℝ ↦ rescaleState p (X s))
          (p.μ_v • dimlessField p.toDimless (rescaleState p (X t))) (Ici 0) t := by
        have heq_fn : ((fun τ ↦ rescaleState p (X (τ / p.μ_v))) ∘ HMul.hMul p.μ_v) =
            fun s : ℝ ↦ rescaleState p (X s) := by
          ext s; simp [mul_div_cancel_left₀ _ hμv.ne']
        have heq_pt : p.μ_v • dimlessField p.toDimless (rescaleState p (X (p.μ_v * t / p.μ_v))) =
            p.μ_v • dimlessField p.toDimless (rescaleState p (X t)) := by
          simp [mul_div_cancel_left₀ _ hμv.ne']
        rw [heq_fn, heq_pt] at hcomp
        exact hcomp
      rw [← rescaleState_dimField hp (X t)] at hscaled
      refine hasDerivWithinAt_of_coords fun i ↦ ?_
      have hi := hasDerivWithinAt_coord hscaled i
      fin_cases i <;> dsimp at hi ⊢
      · exact ((hi.const_mul p.N_h).congr (fun s _ ↦ (mul_div_cancel₀ (X s 0) hNh).symm)
          (mul_div_cancel₀ (X t 0) hNh).symm).congr_deriv
          (mul_div_cancel₀ (dimField p (X t) 0) hNh)
      · exact ((hi.const_mul p.N_h).congr (fun s _ ↦ (mul_div_cancel₀ (X s 1) hNh).symm)
          (mul_div_cancel₀ (X t 1) hNh).symm).congr_deriv
          (mul_div_cancel₀ (dimField p (X t) 1) hNh)
      · exact ((hi.const_mul p.nvStar).congr (fun s _ ↦ (mul_div_cancel₀ (X s 2) hnv).symm)
          (mul_div_cancel₀ (X t 2) hnv).symm).congr_deriv
          (mul_div_cancel₀ (dimField p (X t) 2) hnv)
      · exact ((hi.const_mul p.nvStar).congr (fun s _ ↦ (mul_div_cancel₀ (X s 3) hnv).symm)
          (mul_div_cancel₀ (X t 3) hnv).symm).congr_deriv
          (mul_div_cancel₀ (dimField p (X t) 3) hnv)
      · exact ((hi.const_mul p.dStar).congr (fun s _ ↦ (mul_div_cancel₀ (X s 4) hd).symm)
          (mul_div_cancel₀ (X t 4) hd).symm).congr_deriv
          (mul_div_cancel₀ (dimField p (X t) 4) hd)

end ReductionAndRescaling

end Papers.arxiv_2602_06178
