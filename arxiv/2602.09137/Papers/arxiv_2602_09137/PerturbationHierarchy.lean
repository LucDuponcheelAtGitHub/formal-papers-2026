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

public import PaperLib.Analysis.FluidVortexInstability.RayleighShear
public import PaperLib.Analysis.PDE.IncompressibleFluid

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Channel Base Flow and Navier–Stokes Perturbation Hierarchy

Formalization of Section 2 (`eq.NS`, `eq.NSn`, `eq.d_n`, `eq.NM`, `eq.dnMN`, `Fig. 2c`) of
Dušan Božić, Anubhav Dwivedi, and Mihailo R. Jovanović,
*From oblique-wave forcing to streak reinforcement: A perturbation-based frequency-response
framework* (`arXiv:2602.09137v3`).

## Main declarations

* Channel base flow & incompressible Navier–Stokes hierarchy: `channelSlab`, `openChannelSlab`,
  `laminarBaseFlow`, `poiseuilleBaseFlow`, `isClassicalDivergenceFreeOn_laminarBaseFlow`,
  `directionalConvection_laminarBaseFlow_self`, `poiseuilleFlow_isClassicalNavierStokesOn`.
* Perturbation expansion & quadratic folding: `nlSelf`, `nlCross`, `pertForcing`,
  `pertForcing_two`, `pertForcing_three`, `pertForcing_four`, `pertForcing_eq_nl_even_odd`,
  `pertSeriesVel`, `pertSeriesPres`, `pertConvectionTail`,
  `navierStokes_perturbation_truncation`.
* Galilean transformation (`eq.dow`, `eq.dow-new`, `eq.NS-c`): `galileanCoord`, `galileanLift`,
  `deriv_galileanLift_time`, `obliqueHarmonic_galilean`.

## Source correspondence

* Section 2 (`\label{sec.setupWNL}`, `\label{eq.NS}`, `\label{eq.NSn}`, `\label{eq.d_n}`,
  `\label{eq.NM}`, `\label{eq.dnMN}`, Figure 2) and Section 3.1 (`\label{eq.dow}`,
  `\label{eq.dow-new}`, `\label{eq.NS-c}`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2602_09137

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff InnerProductSpace Topology

/-! ### Section 1: 3D Channel Base Flow and Poiseuille Steady State (`eq.NS`) -/

section ChannelBaseFlow

/-- Spatial channel slab `{(x, y, z) ∈ ℝ³ | y ∈ (-1, 1)}` between walls at `y = ±1`. -/
def channelSlab : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x 1 ∈ Set.Ioo (-1 : ℝ) 1}

/-- Open channel slab `Ω = ℝ × (-1, 1) × ℝ` as a topological `Opens`. -/
def openChannelSlab : Opens (EuclideanSpace ℝ (Fin 3)) where
  carrier := channelSlab
  is_open' := isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous

@[simp, grind =]
theorem mem_channelSlab_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ channelSlab ↔ x 1 ∈ Set.Ioo (-1 : ℝ) 1 := Iff.rfl

/-- Laminar parallel base velocity field `x ↦ (U(y), 0, 0)` on `ℝ³`. -/
def laminarBaseFlow (U : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  U (x 1) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)

/-- Poiseuille laminar base velocity field `x ↦ (1 - y^2, 0, 0)` on `ℝ³`. -/
def poiseuilleBaseFlow (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  laminarBaseFlow TauCeti.PDE.poiseuilleProfile x

@[simp, grind =]
theorem laminarBaseFlow_apply (U : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    laminarBaseFlow U x i = if i = 0 then U (x 1) else 0 := by
  fin_cases i <;> simp [laminarBaseFlow]

@[simp, grind =]
theorem poiseuilleBaseFlow_apply (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    poiseuilleBaseFlow x i = if i = 0 then 1 - x 1 ^ 2 else 0 := by
  simp [poiseuilleBaseFlow, laminarBaseFlow_apply, TauCeti.PDE.poiseuilleProfile_apply]

theorem fderiv_laminarBaseFlow {U : ℝ → ℝ} {y : ℝ} (hU : DifferentiableAt ℝ U y)
    (x : EuclideanSpace ℝ (Fin 3)) (hx : x 1 = y) :
    fderiv ℝ (laminarBaseFlow U) x =
      (deriv U y • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).smulRight
        (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) := by
  have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ U (z 1))
      (deriv U (x 1) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3))) x := by
    simpa only [Function.comp_def, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, mul_comm] using
      (hx ▸ hU).hasDerivAt.comp_hasFDerivAt x
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt
  have h2 := h1.smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
  rw [← hx]
  exact h2.fderiv

/-- Any `C^1` parallel base flow `(U(y), 0, 0)` is classically divergence-free everywhere. -/
theorem isClassicalDivergenceFreeOn_laminarBaseFlow {U : ℝ → ℝ}
    (hU : Differentiable ℝ U) (Ω : Set (EuclideanSpace ℝ (Fin 3))) :
    TauCeti.PDE.IsClassicalDivergenceFreeOn Ω (laminarBaseFlow U) := by
  refine ⟨Differentiable.differentiableOn ?_, fun x _ ↦ ?_⟩
  · intro x
    exact ((hU (x 1)).comp x (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).differentiableAt).smul_const
      (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
  · rw [TauCeti.PDE.pointwiseDiv_apply, fderiv_laminarBaseFlow (hU (x 1)) x rfl]
    change LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3))
      (((deriv U (x 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).smulRight
        (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) = 0
    rw [ContinuousLinearMap.coe_smulRight, LinearMap.trace_smulRight]
    simp

/-- Self-convection of any differentiable parallel base flow `(U(y), 0, 0)` vanishes identically. -/
theorem directionalConvection_laminarBaseFlow_self {U : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hU : DifferentiableAt ℝ U (x 1)) :
    TauCeti.PDE.directionalConvection (laminarBaseFlow U) (laminarBaseFlow U) x = 0 := by
  rw [TauCeti.PDE.directionalConvection_apply, fderiv_laminarBaseFlow hU x rfl]
  simp

/-- For any Reynolds number `Re ≠ 0`, the steady laminar Poiseuille velocity field
`(1 - y^2, 0, 0)` with streamwise pressure field `p(t, x) = -(2 / Re) * x_0` solves the steady
3D unforced incompressible Navier–Stokes equations on `ℝ × channelSlab`. -/
theorem poiseuilleFlow_isClassicalNavierStokesOn {Re : ℝ} (hRe : Re ≠ 0) :
    TauCeti.PDE.IsClassicalNavierStokesOn (1 / Re) 0 Set.univ channelSlab
      (fun q ↦ poiseuilleBaseFlow q.2) (fun q ↦ -(2 / Re) * q.2 0) := by
  have hU_cd : ContDiff ℝ ∞ TauCeti.PDE.poiseuilleProfile := by
    change ContDiff ℝ ∞ fun y : ℝ ↦ 1 - y ^ 2
    fun_prop
  have hflow_cd : ContDiff ℝ ∞ poiseuilleBaseFlow :=
    (hU_cd.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff).smul
      contDiff_const
  have hp_diff : Differentiable ℝ fun x : EuclideanSpace ℝ (Fin 3) ↦ -(2 / Re) * x 0 :=
    (differentiable_const _).mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).differentiable
  have hlap : ∀ x : EuclideanSpace ℝ (Fin 3),
      Laplacian.laplacian poiseuilleBaseFlow x =
        (-2 : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
    intro x
    let L1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      ((-2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).smulRight
        (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
    let fDeriv : EuclideanSpace ℝ (Fin 3) →
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      fun z ↦ (z 1) • L1
    have hfderiv_eq : fderiv ℝ poiseuilleBaseFlow = fDeriv := by
      ext z w i
      have hU' : deriv TauCeti.PDE.poiseuilleProfile (z 1) = -2 * z 1 := by
        have hd : HasDerivAt (fun s : ℝ ↦ (1 : ℝ) - s ^ 2) (-2 * z 1) (z 1) := by
          have h0 := (hasDerivAt_const (z 1) (1 : ℝ)).fun_sub (hasDerivAt_pow 2 (z 1))
          convert h0 using 1; ring
        exact hd.deriv
      change fderiv ℝ (laminarBaseFlow TauCeti.PDE.poiseuilleProfile) z w i = fDeriv z w i
      rw [fderiv_laminarBaseFlow (hU_cd.differentiable (by simp) (z 1)) z rfl, hU']
      simp only [fDeriv, L1, smul_apply, smul_eq_mul, PiLp.smul_apply, EuclideanSpace.proj]
      fin_cases i <;> simp
      ring
    have hfd2 : fderiv ℝ fDeriv x =
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).smulRight L1 := by
      have hlin : fDeriv = ⇑((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).smulRight L1) := by
        ext z w i; rfl
      rw [hlin, ContinuousLinearMap.fderiv]
    rw [TauCeti.laplacian_eq_traceL, hfderiv_eq, hfd2, TauCeti.traceL_apply]
    set e := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin 3))
    have hterm : ∀ i,
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).smulRight L1) (e i) (e i) =
          (-2 * (⟪EuclideanSpace.single (1 : Fin 3) (1 : ℝ), e i⟫_ℝ *
            ⟪e i, EuclideanSpace.single (1 : Fin 3) (1 : ℝ)⟫_ℝ)) •
            EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
      intro i
      have hcoord : e i 1 = ⟪EuclideanSpace.single (1 : Fin 3) (1 : ℝ), e i⟫_ℝ := by
        rw [PiLp.inner_apply, Fin.sum_univ_three]
        simp
      have hcomm : e i 1 = ⟪e i, EuclideanSpace.single (1 : Fin 3) (1 : ℝ)⟫_ℝ := by
        rw [hcoord, real_inner_comm]
      simp only [ContinuousLinearMap.smulRight_apply, L1, smul_apply, smul_eq_mul, smul_smul]
      change (e i 1 * (-2 * e i 1)) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) =
        (-2 * (⟪EuclideanSpace.single (1 : Fin 3) (1 : ℝ), e i⟫_ℝ *
          ⟪e i, EuclideanSpace.single (1 : Fin 3) (1 : ℝ)⟫_ℝ)) •
          EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
      rw [← hcoord, ← hcomm]
      congr 1; ring
    simp_rw [hterm, ← Finset.sum_smul, ← Finset.mul_sum, e.sum_inner_mul_inner]
    have hself : ⟪EuclideanSpace.single (1 : Fin 3) (1 : ℝ),
        EuclideanSpace.single (1 : Fin 3) (1 : ℝ)⟫_ℝ = 1 := by
      simp
    rw [hself, mul_one]
  have hgrad : ∀ x : EuclideanSpace ℝ (Fin 3),
      gradient (fun z : EuclideanSpace ℝ (Fin 3) ↦ -(2 / Re) * z 0) x =
        (-(2 / Re)) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
    intro x
    let L0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
      (-(2 / Re)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)
    have hf : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 3) ↦ -(2 / Re) * z 0) x = L0 := by
      have hlin : (fun z : EuclideanSpace ℝ (Fin 3) ↦ -(2 / Re) * z 0) = ⇑L0 := by
        ext z; simp [L0]
      rw [hlin, ContinuousLinearMap.fderiv]
    refine ext_inner_right ℝ fun w ↦ ?_
    rw [gradient, InnerProductSpace.toDual_symm_apply, hf, inner_smul_left,
      PiLp.inner_apply, Fin.sum_univ_three]
    simp [L0]
  intro t _
  refine ⟨(hflow_cd.of_le (by simp)).contDiffOn,
    isClassicalDivergenceFreeOn_laminarBaseFlow (hU_cd.differentiable (by simp)) channelSlab,
    hp_diff.differentiableOn, fun x _ ↦ ⟨differentiableAt_const (poiseuilleBaseFlow x), ?_⟩⟩
  change deriv (fun _ : ℝ ↦ poiseuilleBaseFlow x) t +
      TauCeti.PDE.directionalConvection poiseuilleBaseFlow poiseuilleBaseFlow x -
      (1 / Re) • Laplacian.laplacian poiseuilleBaseFlow x +
      gradient (fun y ↦ -(2 / Re) * y 0) x = 0
  have hdc : TauCeti.PDE.directionalConvection poiseuilleBaseFlow poiseuilleBaseFlow x = 0 :=
    directionalConvection_laminarBaseFlow_self (hU_cd.differentiable (by simp) (x 1))
  rw [deriv_const, hdc, hlap x, hgrad x]
  rw [zero_add, zero_sub, smul_smul, ← neg_smul, ← add_smul]
  have hcoeff : -((1 / Re) * (-2)) + -(2 / Re) = 0 := by
    field_simp [hRe]; ring
  rw [hcoeff, zero_smul]

end ChannelBaseFlow

/-! ### Section 2: Perturbation Hierarchy and Quadratic Folding (`eq.NSn`, `eq.d_n`, `eq.dnMN`) -/

section PerturbationExpansion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Quadratic self-interaction operator `N₁(u) := -(u · ∇) u` (`eq.NM`). -/
def nlSelf (u : E → E) (x : E) : E :=
  -TauCeti.PDE.directionalConvection u u x

/-- Quadratic cross-interaction operator `N₂(u, v) := -(u · ∇) v - (v · ∇) u` (`eq.NM`). -/
def nlCross (u v : E → E) (x : E) : E :=
  -TauCeti.PDE.directionalConvection u v x - TauCeti.PDE.directionalConvection v u x

@[simp, grind =]
theorem nlSelf_apply (u : E → E) (x : E) :
    nlSelf u x = -TauCeti.PDE.directionalConvection u u x := rfl

@[simp, grind =]
theorem nlCross_apply (u v : E → E) (x : E) :
    nlCross u v x =
      -TauCeti.PDE.directionalConvection u v x - TauCeti.PDE.directionalConvection v u x := rfl

theorem nlCross_comm (u v : E → E) (x : E) : nlCross u v x = nlCross v u x := by
  simp only [nlCross_apply]; abel

theorem nlCross_self (u : E → E) (x : E) : nlCross u u x = (2 : ℝ) • nlSelf u x := by
  simp only [nlCross_apply, nlSelf_apply, two_smul]; abel

theorem directionalConvection_add_left (u₁ u₂ v : E → E) (x : E) :
    TauCeti.PDE.directionalConvection (u₁ + u₂) v x =
      TauCeti.PDE.directionalConvection u₁ v x + TauCeti.PDE.directionalConvection u₂ v x := by
  simp [TauCeti.PDE.directionalConvection_apply, map_add]

theorem directionalConvection_smul_left (a : ℝ) (u v : E → E) (x : E) :
    TauCeti.PDE.directionalConvection (a • u) v x =
      a • TauCeti.PDE.directionalConvection u v x := by
  simp [TauCeti.PDE.directionalConvection_apply, map_smul]

theorem directionalConvection_add_right {u v₁ v₂ : E → E} {x : E}
    (hv₁ : DifferentiableAt ℝ v₁ x) (hv₂ : DifferentiableAt ℝ v₂ x) :
    TauCeti.PDE.directionalConvection u (v₁ + v₂) x =
      TauCeti.PDE.directionalConvection u v₁ x + TauCeti.PDE.directionalConvection u v₂ x := by
  simp [TauCeti.PDE.directionalConvection_apply, fderiv_add hv₁ hv₂]

theorem directionalConvection_smul_right {a : ℝ} {u v : E → E} {x : E}
    (hv : DifferentiableAt ℝ v x) :
    TauCeti.PDE.directionalConvection u (a • v) x =
      a • TauCeti.PDE.directionalConvection u v x := by
  simp [TauCeti.PDE.directionalConvection_apply, fderiv_const_smul hv a]

/-- Effective nonlinear forcing `d^{(n)}` at order `n`: `0` at `n = 0`, `d^{(1)}` at `n = 1`,
and `-∑_{r=1}^{n-1} (u^{(r)} · ∇) u^{(n-r)}` for `n ≥ 2` (`eq.d_n`). -/
def pertForcing (d₁ : E → E) (u : ℕ → E → E) : ℕ → E → E
  | 0 => 0
  | 1 => d₁
  | n => fun x ↦ -∑ r ∈ Finset.Ico 1 n, TauCeti.PDE.directionalConvection (u r) (u (n - r)) x

@[simp]
theorem pertForcing_zero (d₁ : E → E) (u : ℕ → E → E) : pertForcing d₁ u 0 = 0 := rfl

@[simp]
theorem pertForcing_one (d₁ : E → E) (u : ℕ → E → E) : pertForcing d₁ u 1 = d₁ := rfl

theorem pertForcing_of_two_le (d₁ : E → E) (u : ℕ → E → E) {n : ℕ} (hn : 2 ≤ n) (x : E) :
    pertForcing d₁ u n x =
      -∑ r ∈ Finset.Ico 1 n, TauCeti.PDE.directionalConvection (u r) (u (n - r)) x := by
  match n with
  | 0 => omega
  | 1 => omega
  | k + 2 => rfl

/-- Explicit `O(ε^2)` forcing `d^{(2)} = N₁(u^{(1)})` (`Fig. 2c`). -/
theorem pertForcing_two (d₁ : E → E) (u : ℕ → E → E) (x : E) :
    pertForcing d₁ u 2 x = nlSelf (u 1) x := by
  rw [pertForcing_of_two_le d₁ u le_rfl x]
  simp [show Finset.Ico 1 2 = {1} from rfl]

/-- Explicit `O(ε^3)` forcing `d^{(3)} = N₂(u^{(1)}, u^{(2)})` (`Fig. 2c`). -/
theorem pertForcing_three (d₁ : E → E) (u : ℕ → E → E) (x : E) :
    pertForcing d₁ u 3 x = nlCross (u 1) (u 2) x := by
  rw [pertForcing_of_two_le d₁ u (by omega) x]
  rw [show Finset.Ico 1 3 = {1, 2} from rfl, Finset.sum_pair (by omega)]
  simp [nlCross_apply]; abel

/-- Explicit `O(ε^4)` forcing `d^{(4)} = N₁(u^{(2)}) + N₂(u^{(1)}, u^{(3)})` (`Fig. 2c`). -/
theorem pertForcing_four (d₁ : E → E) (u : ℕ → E → E) (x : E) :
    pertForcing d₁ u 4 x = nlSelf (u 2) x + nlCross (u 1) (u 3) x := by
  rw [pertForcing_of_two_le d₁ u (by omega) x]
  rw [show Finset.Ico 1 4 = {1, 2, 3} from rfl,
    Finset.sum_insert (by simp), Finset.sum_pair (by omega)]
  simp only [nlSelf_apply, nlCross_apply]
  abel

/-- Equivalence between `eq.d_n` and the symmetric `N₁`/`N₂` folding `eq.dnMN` for all `n ≥ 2`,
split by parity (`Even n` vs `Odd n`). -/
theorem pertForcing_eq_nl_even_odd (d₁ : E → E) (u : ℕ → E → E) {n : ℕ} (hn : 2 ≤ n) (x : E) :
    (Even n → pertForcing d₁ u n x =
      nlSelf (u (n / 2)) x + ∑ r ∈ Finset.Ico 1 (n / 2), nlCross (u r) (u (n - r)) x) ∧
    (Odd n → pertForcing d₁ u n x =
      ∑ r ∈ Finset.Ico 1 ((n + 1) / 2), nlCross (u r) (u (n - r)) x) := by
  let f : ℕ → E := fun r ↦ TauCeti.PDE.directionalConvection (u r) (u (n - r)) x
  rw [pertForcing_of_two_le d₁ u hn x]
  constructor
  · rintro ⟨m, rfl⟩
    have hm : 1 ≤ m := by omega
    have hn2 : (m + m) / 2 = m := by omega
    rw [hn2]
    have hsplit : Finset.Ico 1 (m + m) =
        Finset.Ico 1 m ∪ ({m} ∪ Finset.Ico (m + 1) (m + m)) := by
      ext r; simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton]; omega
    have hd1 : Disjoint (Finset.Ico 1 m) ({m} ∪ Finset.Ico (m + 1) (m + m)) := by
      rw [Finset.disjoint_left]; intro r hr1 hr2
      simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton] at hr1 hr2; omega
    have hd2 : Disjoint ({m} : Finset ℕ) (Finset.Ico (m + 1) (m + m)) := by
      rw [Finset.disjoint_singleton_left, Finset.mem_Ico]; omega
    have hbij : ∑ r ∈ Finset.Ico (m + 1) (m + m), f r =
        ∑ r ∈ Finset.Ico 1 m, TauCeti.PDE.directionalConvection (u (m + m - r)) (u r) x := by
      refine Finset.sum_bij (fun r _ ↦ m + m - r) ?_ ?_ ?_ ?_
      · intro r hr; simp only [Finset.mem_Ico] at hr ⊢; omega
      · intro r₁ hr₁ r₂ hr₂ h; simp only [Finset.mem_Ico] at hr₁ hr₂; omega
      · intro s hs; simp only [Finset.mem_Ico] at hs
        refine ⟨m + m - s, ?_, by omega⟩
        simp only [Finset.mem_Ico]; omega
      · intro r hr; simp only [Finset.mem_Ico] at hr
        simp [f, show m + m - (m + m - r) = r by omega]
    rw [hsplit, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton, hbij]
    simp only [nlSelf_apply, nlCross_apply, show m + m - m = m by omega,
      sub_eq_add_neg, Finset.sum_add_distrib, neg_add, ← Finset.sum_neg_distrib]
    abel
  · rintro ⟨m, rfl⟩
    have hm : 1 ≤ m := by omega
    have hn2 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    rw [hn2]
    have hsplit : Finset.Ico 1 (2 * m + 1) =
        Finset.Ico 1 (m + 1) ∪ Finset.Ico (m + 1) (2 * m + 1) := by
      ext r; simp only [Finset.mem_union, Finset.mem_Ico]; omega
    have hd : Disjoint (Finset.Ico 1 (m + 1)) (Finset.Ico (m + 1) (2 * m + 1)) := by
      rw [Finset.disjoint_left]; intro r hr1 hr2
      simp only [Finset.mem_Ico] at hr1 hr2; omega
    have hbij : ∑ r ∈ Finset.Ico (m + 1) (2 * m + 1), f r =
        ∑ r ∈ Finset.Ico 1 (m + 1),
          TauCeti.PDE.directionalConvection (u (2 * m + 1 - r)) (u r) x := by
      refine Finset.sum_bij (fun r _ ↦ 2 * m + 1 - r) ?_ ?_ ?_ ?_
      · intro r hr; simp only [Finset.mem_Ico] at hr ⊢; omega
      · intro r₁ hr₁ r₂ hr₂ h; simp only [Finset.mem_Ico] at hr₁ hr₂; omega
      · intro s hs; simp only [Finset.mem_Ico] at hs
        refine ⟨2 * m + 1 - s, ?_, by omega⟩
        simp only [Finset.mem_Ico]; omega
      · intro r hr; simp only [Finset.mem_Ico] at hr
        simp [f, show 2 * m + 1 - (2 * m + 1 - r) = r by omega]
    rw [hsplit, Finset.sum_union hd, hbij]
    simp only [nlCross_apply, sub_eq_add_neg, Finset.sum_add_distrib, neg_add,
      ← Finset.sum_neg_distrib]

/-- Finite perturbation velocity expansion `ū(x) + ∑_{n=1}^N ε^n u^{(n)}(t, x)`. -/
def pertSeriesVel (N : ℕ) (ε : ℝ) (uBar : E → E) (u : ℕ → ℝ × E → E) (q : ℝ × E) : E :=
  uBar q.2 + ∑ n ∈ Finset.Icc 1 N, ε ^ n • u n q

/-- Finite perturbation pressure expansion `p̄(x) + ∑_{n=1}^N ε^n p^{(n)}(t, x)`. -/
def pertSeriesPres (N : ℕ) (ε : ℝ) (pBar : E → ℝ) (p : ℕ → ℝ × E → ℝ) (q : ℝ × E) : ℝ :=
  pBar q.2 + ∑ n ∈ Finset.Icc 1 N, ε ^ n * p n q

/-- Higher-order `O(ε^{N+1})` convective truncation tail
`- ∑_{r, s ∈ [1, N], r + s > N} ε^{r+s} (u^{(r)} · ∇) u^{(s)}`. -/
def pertConvectionTail (N : ℕ) (ε : ℝ) (u : ℕ → ℝ × E → E) (t : ℝ) (x : E) : E :=
  -∑ rs ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun rs ↦ N < rs.1 + rs.2),
    ε ^ (rs.1 + rs.2) •
      TauCeti.PDE.directionalConvection (fun y ↦ u rs.1 (t, y)) (fun y ↦ u rs.2 (t, y)) x

/-- Exact Navier–Stokes perturbation hierarchy theorem (`eq.NS`, `eq.NSn`, `eq.d_n`):
given a steady Navier–Stokes base flow `(uBar, pBar)` and order-by-order linearized solutions
`(u n, p n)` for `1 ≤ n ≤ N` (`1 ≤ N`) driven by `d^{(n)} = pertForcing d₁ (u · (t, ·)) n`,
the truncated expansion `(u_N, p_N)` is classically divergence-free on `Ω` and satisfies the forced
Navier–Stokes momentum balance with exogenous forcing `ε d₁` up to the explicit `O(ε^{N+1})`
convective tail `pertConvectionTail N ε u t x`. -/
theorem navierStokes_perturbation_truncation [FiniteDimensional ℝ E] {N : ℕ} (hN : 1 ≤ N)
    (ε ν : ℝ) (I : Set ℝ) (Ω : Set E) (uBar : E → E) (pBar : E → ℝ)
    (u : ℕ → ℝ × E → E) (p : ℕ → ℝ × E → ℝ) (d₁ : ℝ × E → E)
    (hBar_div : TauCeti.PDE.IsClassicalDivergenceFreeOn Ω uBar)
    (hBar_ns : TauCeti.PDE.IsClassicalNavierStokesOn ν 0 Set.univ Ω
      (fun q ↦ uBar q.2) (fun q ↦ pBar q.2))
    (hu_div : ∀ n ∈ Finset.Icc 1 N, ∀ t ∈ I,
      TauCeti.PDE.IsClassicalDivergenceFreeOn Ω (fun x ↦ u n (t, x)))
    (hu_ns : ∀ n ∈ Finset.Icc 1 N, ∀ t ∈ I,
      ContDiffOn ℝ 2 (fun x ↦ u n (t, x)) Ω ∧
      DifferentiableOn ℝ (fun x ↦ p n (t, x)) Ω ∧
      ∀ x ∈ Ω,
        DifferentiableAt ℝ (fun s ↦ u n (s, x)) t ∧
        deriv (fun s ↦ u n (s, x)) t +
          TauCeti.PDE.directionalConvection uBar (fun y ↦ u n (t, y)) x +
          TauCeti.PDE.directionalConvection (fun y ↦ u n (t, y)) uBar x -
          ν • Laplacian.laplacian (fun y ↦ u n (t, y)) x +
          gradient (fun y ↦ p n (t, y)) x =
            pertForcing (fun y ↦ d₁ (t, y)) (fun k y ↦ u k (t, y)) n x)
    (hΩ_open : IsOpen Ω) :
    ∀ t ∈ I,
      TauCeti.PDE.IsClassicalDivergenceFreeOn Ω (fun x ↦ pertSeriesVel N ε uBar u (t, x)) ∧
      ∀ x ∈ Ω,
        deriv (fun s ↦ pertSeriesVel N ε uBar u (s, x)) t +
          TauCeti.PDE.directionalConvection
            (fun y ↦ pertSeriesVel N ε uBar u (t, y))
            (fun y ↦ pertSeriesVel N ε uBar u (t, y)) x -
          ν • Laplacian.laplacian (fun y ↦ pertSeriesVel N ε uBar u (t, y)) x +
          gradient (fun y ↦ pertSeriesPres N ε pBar p (t, y)) x =
          ε • d₁ (t, x) - pertConvectionTail N ε u t x := by
  classical
  intro t ht
  have hbar_spec := hBar_ns t (Set.mem_univ t)
  have hu_cd2 : ∀ n ∈ Finset.Icc 1 N, ContDiffOn ℝ 2 (fun x ↦ u n (t, x)) Ω :=
    fun n hn ↦ (hu_ns n hn t ht).1
  have hu_diff_x : ∀ n ∈ Finset.Icc 1 N, ∀ x ∈ Ω, DifferentiableAt ℝ (fun y ↦ u n (t, y)) x :=
    fun n hn x hx ↦ ((hu_div n hn t ht).differentiableOn).differentiableAt (hΩ_open.mem_nhds hx)
  have hp_diff_x : ∀ n ∈ Finset.Icc 1 N, ∀ x ∈ Ω, DifferentiableAt ℝ (fun y ↦ p n (t, y)) x :=
    fun n hn x hx ↦ (hu_ns n hn t ht).2.1.differentiableAt (hΩ_open.mem_nhds hx)
  have hbar_diff_x : ∀ x ∈ Ω, DifferentiableAt ℝ uBar x :=
    fun x hx ↦ hBar_div.differentiableOn.differentiableAt (hΩ_open.mem_nhds hx)
  have hpbar_diff_x : ∀ x ∈ Ω, DifferentiableAt ℝ pBar x :=
    fun x hx ↦ hbar_spec.2.2.1.differentiableAt (hΩ_open.mem_nhds hx)
  have hsum_diff_x : ∀ x ∈ Ω,
      DifferentiableAt ℝ (fun y ↦ ∑ n ∈ Finset.Icc 1 N, ε ^ n • u n (t, y)) x := by
    intro x hx
    exact DifferentiableAt.fun_sum fun n hn ↦ (hu_diff_x n hn x hx).const_smul (ε ^ n)
  constructor
  · refine ⟨DifferentiableOn.add hBar_div.differentiableOn ?_, fun x hx ↦ ?_⟩
    · intro x hx; exact (hsum_diff_x x hx).differentiableWithinAt
    · rw [TauCeti.PDE.pointwiseDiv_apply,
        show (fun x ↦ pertSeriesVel N ε uBar u (t, x)) =
          uBar + fun x ↦ ∑ n ∈ Finset.Icc 1 N, ε ^ n • u n (t, x) from rfl,
        fderiv_add (hbar_diff_x x hx) (hsum_diff_x x hx)]
      have hfd_sum :
          fderiv ℝ (fun y ↦ ∑ n ∈ Finset.Icc 1 N, ε ^ n • u n (t, y)) x =
            ∑ n ∈ Finset.Icc 1 N, ε ^ n • fderiv ℝ (fun y ↦ u n (t, y)) x := by
        simpa [Function.comp_def] using
          (HasFDerivAt.fun_sum (u := Finset.Icc 1 N)
            fun n hn ↦ ((hu_diff_x n hn x hx).hasFDerivAt.const_smul (ε ^ n))).fderiv
      let divMap : (E →L[ℝ] E) →ₗ[ℝ] ℝ :=
        (LinearMap.trace ℝ E).comp (ContinuousLinearMap.coeLM ℝ)
      change divMap (fderiv ℝ uBar x +
        fderiv ℝ (fun y ↦ ∑ n ∈ Finset.Icc 1 N, ε ^ n • u n (t, y)) x) = 0
      rw [hfd_sum, map_add, map_sum]
      have h0 : divMap (fderiv ℝ uBar x) = 0 := by
        simpa [divMap, TauCeti.PDE.pointwiseDiv_apply] using hBar_div.pointwiseDiv_eq_zero hx
      rw [h0, zero_add]
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      rw [map_smul]
      have hn0 : divMap (fderiv ℝ (fun y ↦ u n (t, y)) x) = 0 := by
        simpa [divMap, TauCeti.PDE.pointwiseDiv_apply] using
          (hu_div n hn t ht).pointwiseDiv_eq_zero hx
      rw [hn0, smul_zero]
  · intro x hx
    have hu_dt : ∀ n ∈ Finset.Icc 1 N, DifferentiableAt ℝ (fun s ↦ u n (s, x)) t :=
      fun n hn ↦ (hu_ns n hn t ht).2.2 x hx |>.1
    have hdt_total :
        deriv (fun s ↦ pertSeriesVel N ε uBar u (s, x)) t =
          ∑ n ∈ Finset.Icc 1 N, ε ^ n • deriv (fun s ↦ u n (s, x)) t := by
      have h1 : (fun s ↦ pertSeriesVel N ε uBar u (s, x)) =
          fun s ↦ uBar x + ∑ n ∈ Finset.Icc 1 N, ε ^ n • u n (s, x) := rfl
      rw [h1]
      have hd : HasDerivAt (fun s ↦ uBar x + ∑ n ∈ Finset.Icc 1 N, ε ^ n • u n (s, x))
          (0 + ∑ n ∈ Finset.Icc 1 N, ε ^ n • deriv (fun s ↦ u n (s, x)) t) t :=
        (hasDerivAt_const t (uBar x)).add
          (HasDerivAt.fun_sum fun n hn ↦ (hu_dt n hn).hasDerivAt.const_smul (ε ^ n))
      rw [hd.deriv, zero_add]
    have hlap_total :
        Laplacian.laplacian (fun y ↦ pertSeriesVel N ε uBar u (t, y)) x =
          Laplacian.laplacian uBar x +
            ∑ n ∈ Finset.Icc 1 N, ε ^ n • Laplacian.laplacian (fun y ↦ u n (t, y)) x := by
      have hbar_d2 : DifferentiableAt ℝ (fderiv ℝ uBar) x :=
        ((hbar_spec.1.contDiffAt (hΩ_open.mem_nhds hx)).fderiv_right (m := 1)
          (by norm_num)).differentiableAt one_ne_zero
      have hn_d2 : ∀ n ∈ Finset.Icc 1 N, DifferentiableAt ℝ (fderiv ℝ (fun y ↦ u n (t, y))) x :=
        fun n hn ↦ (((hu_cd2 n hn).contDiffAt (hΩ_open.mem_nhds hx)).fderiv_right (m := 1)
          (by norm_num)).differentiableAt one_ne_zero
      have hfd_loc :
          fderiv ℝ (fun y ↦ uBar y + ∑ n ∈ Finset.Icc 1 N, ε ^ n • u n (t, y)) =ᶠ[𝓝 x]
            fun y ↦ fderiv ℝ uBar y +
              ∑ n ∈ Finset.Icc 1 N, ε ^ n • fderiv ℝ (fun z ↦ u n (t, z)) y := by
        filter_upwards [hΩ_open.mem_nhds hx] with y hy
        change fderiv ℝ (uBar + fun z ↦ ∑ n ∈ Finset.Icc 1 N, ε ^ n • u n (t, z)) y = _
        rw [fderiv_add (hbar_diff_x y hy) (hsum_diff_x y hy)]
        congr 1
        simpa [Function.comp_def] using
          (HasFDerivAt.fun_sum (u := Finset.Icc 1 N)
            fun n hn ↦ ((hu_diff_x n hn y hy).hasFDerivAt.const_smul (ε ^ n))).fderiv
      have hvel_eq : (fun y ↦ pertSeriesVel N ε uBar u (t, y)) =
          fun y ↦ uBar y + ∑ n ∈ Finset.Icc 1 N, ε ^ n • u n (t, y) := rfl
      have hfd_sum2 :
          fderiv ℝ (fun y ↦ fderiv ℝ uBar y +
              ∑ n ∈ Finset.Icc 1 N, ε ^ n • fderiv ℝ (fun z ↦ u n (t, z)) y) x =
            fderiv ℝ (fderiv ℝ uBar) x +
              ∑ n ∈ Finset.Icc 1 N, ε ^ n • fderiv ℝ (fderiv ℝ (fun z ↦ u n (t, z))) x :=
        ((hbar_d2.hasFDerivAt).add (HasFDerivAt.fun_sum (u := Finset.Icc 1 N)
          fun n hn ↦ ((hn_d2 n hn).hasFDerivAt.const_smul (ε ^ n)))).fderiv
      rw [TauCeti.laplacian_eq_traceL, hvel_eq, hfd_loc.fderiv_eq, hfd_sum2, map_add, map_sum,
        TauCeti.laplacian_eq_traceL]
      congr 1
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [map_smul, TauCeti.laplacian_eq_traceL]
    have hgrad_total :
        gradient (fun y ↦ pertSeriesPres N ε pBar p (t, y)) x =
          gradient pBar x +
            ∑ n ∈ Finset.Icc 1 N, ε ^ n • gradient (fun y ↦ p n (t, y)) x := by
      have h1 : (fun y ↦ pertSeriesPres N ε pBar p (t, y)) =
          fun y ↦ pBar y + ∑ n ∈ Finset.Icc 1 N, ε ^ n * p n (t, y) := rfl
      have hp_fd :
          fderiv ℝ (fun y ↦ pBar y + ∑ n ∈ Finset.Icc 1 N, ε ^ n * p n (t, y)) x =
            fderiv ℝ pBar x +
              ∑ n ∈ Finset.Icc 1 N, ε ^ n • fderiv ℝ (fun y ↦ p n (t, y)) x :=
        ((hpbar_diff_x x hx).hasFDerivAt.add
          (HasFDerivAt.fun_sum (u := Finset.Icc 1 N)
            fun n hn ↦ ((hp_diff_x n hn x hx).hasFDerivAt.const_smul (ε ^ n)))).fderiv
      rw [h1, gradient, hp_fd, map_add, map_sum]
      simp only [map_smul, gradient]
    have hconv_total :
        TauCeti.PDE.directionalConvection
            (fun y ↦ pertSeriesVel N ε uBar u (t, y))
            (fun y ↦ pertSeriesVel N ε uBar u (t, y)) x =
          TauCeti.PDE.directionalConvection uBar uBar x +
            ∑ n ∈ Finset.Icc 1 N, ε ^ n •
              (TauCeti.PDE.directionalConvection uBar (fun y ↦ u n (t, y)) x +
               TauCeti.PDE.directionalConvection (fun y ↦ u n (t, y)) uBar x) +
            ∑ rs ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N,
              ε ^ (rs.1 + rs.2) •
                TauCeti.PDE.directionalConvection
                  (fun y ↦ u rs.1 (t, y)) (fun y ↦ u rs.2 (t, y)) x := by
      let S : E → E := fun y ↦ ∑ n ∈ Finset.Icc 1 N, ε ^ n • u n (t, y)
      have hS_diff : DifferentiableAt ℝ S x := hsum_diff_x x hx
      have hbar_right :
          TauCeti.PDE.directionalConvection (uBar + S) S x =
            TauCeti.PDE.directionalConvection uBar S x +
              TauCeti.PDE.directionalConvection S S x :=
        directionalConvection_add_left uBar S S x
      have hfull :
          TauCeti.PDE.directionalConvection (fun y ↦ pertSeriesVel N ε uBar u (t, y))
              (fun y ↦ pertSeriesVel N ε uBar u (t, y)) x =
            TauCeti.PDE.directionalConvection uBar uBar x +
              (TauCeti.PDE.directionalConvection uBar S x +
                TauCeti.PDE.directionalConvection S uBar x) +
              TauCeti.PDE.directionalConvection S S x := by
        change TauCeti.PDE.directionalConvection (uBar + S) (uBar + S) x = _
        rw [directionalConvection_add_right (hbar_diff_x x hx) hS_diff,
          directionalConvection_add_left uBar S uBar x, hbar_right]
        abel
      have hS_lin1 :
          TauCeti.PDE.directionalConvection uBar S x +
            TauCeti.PDE.directionalConvection S uBar x =
              ∑ n ∈ Finset.Icc 1 N, ε ^ n •
                (TauCeti.PDE.directionalConvection uBar (fun y ↦ u n (t, y)) x +
                 TauCeti.PDE.directionalConvection (fun y ↦ u n (t, y)) uBar x) := by
        have hS_r : TauCeti.PDE.directionalConvection uBar S x =
            ∑ n ∈ Finset.Icc 1 N, ε ^ n •
              TauCeti.PDE.directionalConvection uBar (fun y ↦ u n (t, y)) x := by
          change (fderiv ℝ S x) (uBar x) = _
          have hfd : fderiv ℝ S x =
              ∑ n ∈ Finset.Icc 1 N, ε ^ n • fderiv ℝ (fun y ↦ u n (t, y)) x :=
            (HasFDerivAt.fun_sum (u := Finset.Icc 1 N)
              fun n hn ↦ ((hu_diff_x n hn x hx).hasFDerivAt.const_smul (ε ^ n))).fderiv
          rw [hfd, sum_apply]
          simp [TauCeti.PDE.directionalConvection_apply]
        have hS_l : TauCeti.PDE.directionalConvection S uBar x =
            ∑ n ∈ Finset.Icc 1 N, ε ^ n •
              TauCeti.PDE.directionalConvection (fun y ↦ u n (t, y)) uBar x := by
          simp [TauCeti.PDE.directionalConvection_apply, S, map_sum, map_smul]
        rw [hS_r, hS_l, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun n _ ↦ (smul_add _ _ _).symm
      have hS_bilin :
          TauCeti.PDE.directionalConvection S S x =
            ∑ rs ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N,
              ε ^ (rs.1 + rs.2) •
                TauCeti.PDE.directionalConvection
                  (fun y ↦ u rs.1 (t, y)) (fun y ↦ u rs.2 (t, y)) x := by
        have hfd : fderiv ℝ S x =
            ∑ s ∈ Finset.Icc 1 N, ε ^ s • fderiv ℝ (fun y ↦ u s (t, y)) x :=
          (HasFDerivAt.fun_sum (u := Finset.Icc 1 N)
            fun s hs ↦ ((hu_diff_x s hs x hx).hasFDerivAt.const_smul (ε ^ s))).fderiv
        change (fderiv ℝ S x) (S x) = _
        rw [hfd, sum_apply, Finset.sum_product_right]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        simp only [S, smul_apply, map_sum, map_smul]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [TauCeti.PDE.directionalConvection_apply, pow_add, mul_smul]
      rw [hfull, hS_lin1, hS_bilin]
    have hsplit_pair :
        ∑ rs ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N,
          ε ^ (rs.1 + rs.2) •
            TauCeti.PDE.directionalConvection (fun y ↦ u rs.1 (t, y)) (fun y ↦ u rs.2 (t, y)) x =
        (∑ n ∈ Finset.Icc 2 N, ε ^ n •
          (-pertForcing (fun y ↦ d₁ (t, y)) (fun k y ↦ u k (t, y)) n x)) -
          pertConvectionTail N ε u t x := by
      let term : ℕ × ℕ → E := fun rs ↦ ε ^ (rs.1 + rs.2) •
        TauCeti.PDE.directionalConvection (fun y ↦ u rs.1 (t, y)) (fun y ↦ u rs.2 (t, y)) x
      have hpart := (Finset.sum_filter_add_sum_filter_not
        (Finset.Icc 1 N ×ˢ Finset.Icc 1 N) (fun rs ↦ rs.1 + rs.2 ≤ N) term).symm
      have hnot : (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun rs ↦ ¬ rs.1 + rs.2 ≤ N) =
          (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun rs ↦ N < rs.1 + rs.2) := by
        ext rs; simp [not_le]
      rw [hnot] at hpart
      have hlow :
          ∑ rs ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun rs ↦ rs.1 + rs.2 ≤ N), term rs =
            ∑ n ∈ Finset.Icc 2 N, ε ^ n •
              (-pertForcing (fun y ↦ d₁ (t, y)) (fun k y ↦ u k (t, y)) n x) := by
        have hfiber :
            ∑ rs ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun rs ↦ rs.1 + rs.2 ≤ N), term rs =
              ∑ n ∈ Finset.Icc 2 N,
                ∑ rs ∈ ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter
                  (fun rs ↦ rs.1 + rs.2 ≤ N)).filter (fun rs ↦ rs.1 + rs.2 = n), term rs := by
          refine (Finset.sum_fiberwise_of_maps_to (fun rs hrs ↦ ?_) term).symm
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hrs ⊢; omega
        rw [hfiber]
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        rw [Finset.mem_Icc] at hn
        rw [pertForcing_of_two_le _ _ hn.1 x, neg_neg, Finset.smul_sum]
        refine Finset.sum_bij (fun rs _ ↦ rs.1) ?_ ?_ ?_ ?_
        · intro rs hrs
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Ico]
            at hrs ⊢
          omega
        · intro a ha b hb h
          simp only [Finset.mem_filter] at ha hb
          exact Prod.ext h (by omega)
        · intro r hr
          simp only [Finset.mem_Ico] at hr
          refine ⟨(r, n - r), ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]; omega
        · intro rs hrs
          simp only [Finset.mem_filter] at hrs
          have hsub : rs.2 = n - rs.1 := by omega
          have hadd : rs.1 + (n - rs.1) = n := by omega
          simp only [term, hsub, hadd]
      rw [hpart, hlow]
      change _ = _ - (- ∑ rs ∈ _, term rs)
      abel
    have hlin_cancel :
        (∑ n ∈ Finset.Icc 1 N, ε ^ n •
          (deriv (fun s ↦ u n (s, x)) t +
            TauCeti.PDE.directionalConvection uBar (fun y ↦ u n (t, y)) x +
            TauCeti.PDE.directionalConvection (fun y ↦ u n (t, y)) uBar x -
            ν • Laplacian.laplacian (fun y ↦ u n (t, y)) x +
            gradient (fun y ↦ p n (t, y)) x)) =
        (∑ n ∈ Finset.Icc 1 N, ε ^ n •
          pertForcing (fun y ↦ d₁ (t, y)) (fun k y ↦ u k (t, y)) n x) := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [(hu_ns n hn t ht).2.2 x hx |>.2]
    have hbar_zero :
        TauCeti.PDE.directionalConvection uBar uBar x -
          ν • Laplacian.laplacian uBar x +
          gradient pBar x = 0 := by
      have hm := (hbar_spec.2.2.2 x hx).2
      have hdt0 : deriv (fun _ : ℝ ↦ uBar x) t = 0 := deriv_const t (uBar x)
      rw [hdt0, zero_add] at hm
      exact hm
    have hforcing_split :
        (∑ n ∈ Finset.Icc 1 N, ε ^ n •
          pertForcing (fun y ↦ d₁ (t, y)) (fun k y ↦ u k (t, y)) n x) +
        (∑ n ∈ Finset.Icc 2 N, ε ^ n •
          (-pertForcing (fun y ↦ d₁ (t, y)) (fun k y ↦ u k (t, y)) n x)) =
        ε • d₁ (t, x) := by
      have hsplit1 : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit1, Finset.sum_insert (by simp)]
      simp only [pow_one, pertForcing_one, smul_neg, Finset.sum_neg_distrib]
      abel
    rw [hdt_total, hconv_total, hlap_total, hgrad_total, hsplit_pair]
    have hexpand :
        (∑ n ∈ Finset.Icc 1 N, ε ^ n • deriv (fun s ↦ u n (s, x)) t) +
          (TauCeti.PDE.directionalConvection uBar uBar x +
            ∑ n ∈ Finset.Icc 1 N, ε ^ n •
              (TauCeti.PDE.directionalConvection uBar (fun y ↦ u n (t, y)) x +
               TauCeti.PDE.directionalConvection (fun y ↦ u n (t, y)) uBar x) +
            (∑ n ∈ Finset.Icc 2 N, ε ^ n •
              (-pertForcing (fun y ↦ d₁ (t, y)) (fun k y ↦ u k (t, y)) n x) -
              pertConvectionTail N ε u t x)) -
          ν • (Laplacian.laplacian uBar x +
            ∑ n ∈ Finset.Icc 1 N, ε ^ n • Laplacian.laplacian (fun y ↦ u n (t, y)) x) +
          (gradient pBar x +
            ∑ n ∈ Finset.Icc 1 N, ε ^ n • gradient (fun y ↦ p n (t, y)) x) =
        (TauCeti.PDE.directionalConvection uBar uBar x -
          ν • Laplacian.laplacian uBar x + gradient pBar x) +
          (∑ n ∈ Finset.Icc 1 N, ε ^ n •
            (deriv (fun s ↦ u n (s, x)) t +
              TauCeti.PDE.directionalConvection uBar (fun y ↦ u n (t, y)) x +
              TauCeti.PDE.directionalConvection (fun y ↦ u n (t, y)) uBar x -
              ν • Laplacian.laplacian (fun y ↦ u n (t, y)) x +
              gradient (fun y ↦ p n (t, y)) x)) +
          (∑ n ∈ Finset.Icc 2 N, ε ^ n •
            (-pertForcing (fun y ↦ d₁ (t, y)) (fun k y ↦ u k (t, y)) n x)) -
          pertConvectionTail N ε u t x := by
      simp only [smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.smul_sum, smul_comm ν]
      abel
    rw [hexpand, hbar_zero, zero_add, hlin_cancel, hforcing_split]

end PerturbationExpansion

/-! ### Section 3: Galilean Transformation (`Sec. 3.1`) -/

section GalileanTransform

/-- Galilean moving-frame spatial coordinate `x̄ = x - c t`, `(x̄, y, z)` (`Sec. 3.1`). -/
def galileanCoord (c t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  x - (c * t) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)

/-- Moving-frame pullback `(t, x) ↦ f(t, x - c t e_0)`. -/
def galileanLift {F : Type*} (c : ℝ) (f : ℝ × EuclideanSpace ℝ (Fin 3) → F)
    (q : ℝ × EuclideanSpace ℝ (Fin 3)) : F :=
  f (q.1, galileanCoord c q.1 q.2)

/-- Exact Galilean time-derivative transformation `∂_t (f(t, x - c t e_0)) = ∂_t f - c ∂_x f`
(`eq.NS-c`). -/
theorem deriv_galileanLift_time {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : ℝ) {f : ℝ × EuclideanSpace ℝ (Fin 3) → F} {t : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hf : DifferentiableAt ℝ f (t, galileanCoord c t x)) :
    deriv (fun s ↦ galileanLift c f (s, x)) t =
      fderiv ℝ f (t, galileanCoord c t x) (1, 0) -
        c • fderiv ℝ f (t, galileanCoord c t x)
          (0, EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) := by
  have hcoord : HasDerivAt (fun s : ℝ ↦ (s, galileanCoord c s x))
      ((1 : ℝ), (-c) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) t := by
    have hs : HasDerivAt (fun s : ℝ ↦ s) 1 t := hasDerivAt_id' t
    have hlin : HasDerivAt (fun s : ℝ ↦ (c * s) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
        (c • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) t := by
      simpa using ((hasDerivAt_id' t).const_mul c).smul_const
        (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
    have hx : HasDerivAt
        (fun s : ℝ ↦ x - (c * s) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
        ((-c) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) t := by
      simpa [neg_smul] using (hasDerivAt_const t x).fun_sub hlin
    exact hs.prodMk hx
  have hcomp : HasDerivAt (fun s ↦ galileanLift c f (s, x))
      (fderiv ℝ f (t, galileanCoord c t x)
        ((1 : ℝ), (-c) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) t :=
    hf.hasFDerivAt.comp_hasDerivAt t hcoord
  have hvec : ((1 : ℝ), (-c) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) =
      (1, (0 : EuclideanSpace ℝ (Fin 3))) -
        c • ((0 : ℝ), EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) := by
    ext <;> simp [neg_smul]
  rw [hcomp.deriv, hvec, map_sub, map_smul]

/-- Under `ω = -k_x * c` and `x̄ = x - c t`, the unsteady single-harmonic oblique-wave forcing
`eq.dow` equals the stationary moving-frame expression `eq.dow-new`. -/
theorem obliqueHarmonic_galilean (k_x k_z c x z t : ℝ) (dPlus dMinus : ℂ) :
    let freq := -k_x * c
    let xBar := x - c * t
    ((dPlus * Complex.exp (Complex.I * ((k_x * x + freq * t : ℝ) : ℂ)) +
      dMinus * Complex.exp (-Complex.I * ((k_x * x + freq * t : ℝ) : ℂ))) *
      Complex.exp (Complex.I * (k_z * z : ℂ))).re =
    (Complex.exp (Complex.I * (k_z * z : ℂ)) *
      (dPlus * Complex.exp (Complex.I * (k_x * xBar : ℂ)) +
       dMinus * Complex.exp (-Complex.I * (k_x * xBar : ℂ)))).re := by
  intro freq xBar
  have harg : ((k_x * x + freq * t : ℝ) : ℂ) = (k_x * xBar : ℂ) := by
    simp only [freq, xBar]; push_cast; ring
  rw [harg, mul_comm]

end GalileanTransform

end Papers.arxiv_2602_09137

end
