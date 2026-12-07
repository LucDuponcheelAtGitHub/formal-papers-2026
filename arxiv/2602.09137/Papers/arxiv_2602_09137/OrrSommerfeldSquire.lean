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
public import PaperLib.Analysis.PDE.ChannelStokes.ModeStokes

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Orr–Sommerfeld / Squire State Representation, `k_x = 0` Reduction & Appendix A Errata

Formalization of the Fourier-mode velocity-vorticity `(v, η)` state equivalence (`eq.ss-On`,
`eq.NSveta`), the streamwise-constant `(k_x = 0, k_z ≠ 0)` streamfunction-velocity bridge
(`eq.ss-kx0-epsn`), and compiling counterexamples to the three sign/factor typos in printed
Eq. `(A1)` of Dušan Božić, Anubhav Dwivedi, and Mihailo R. Jovanović (`arXiv:2602.09137v3`).

## Main declarations

* Wall-normal Dirichlet Helmholtz solver & Fourier differential operators: `dirichletLapInv`,
  `dirichletLapInv_isInH2`, `dirichletLapInv_bc`, `dirichletLapInv_ae_eq`,
  `dirichletLapInv_unique_on_Icc`, `modeLaplacian`, `modeBiharmonic`, `modeGrad`, `modeDiv`,
  `modeVorticity`.
* Repaired `(v, η)` operators: `osSqARepaired11`, `osSqA21`, `osSqA22`, `osSqBRepaired1`,
  `osSqBRepaired2`, `osSqCRepaired`.
* Exact equivalences: `modeDiv_osSqCRepaired`, `modeVorticity_osSqCRepaired`,
  `eq_osSqCRepaired_of_modeDiv_zero`, `osSqBRepaired_modeGrad_eq_zero`,
  `osSq_system_equivalence`, `kx0_stream_vorticity_bridge`.
* Printed-equation errata counterexamples for Eq. `(A1)`:
  `erratum_osSqAPrinted_fails_kx0_decoupling`,
  `erratum_osSqBPrinted_fails_pressure_annihilation`,
  `erratum_osSqCPrinted_fails_divergence`, `erratum_osSqCPrinted_fails_vorticity`.

## Source correspondence

* Section 2 (`\label{eq.ss-On}`, `\label{eq.ss-kx0-epsn}`) and Appendix A
  (`\label{app.Operators}`, `\label{eq.NSveta}`, lines 1987–2018 & 2442 of
  `PRF2026_channel_wnl_arxiv_final.tex` in `arXiv:2602.09137v3`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2602_09137

open Complex Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Topology

section OrrSommerfeldSquire

private lemma ae_zero_eq_zero_of_continuousOn {f : ℝ → ℂ}
    (hf : ContinuousOn f (Set.Ioo (-1 : ℝ) 1))
    (hae : f =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)] 0)
    {y : ℝ} (hy : y ∈ Set.Ioo (-1 : ℝ) 1) : f y = 0 := by
  by_contra hne
  let S : Set ℝ := Set.Ioo (-1 : ℝ) 1 ∩ {t | f t ≠ 0}
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    have hct : ContinuousAt f t := hf.continuousAt (isOpen_Ioo.mem_nhds ht.1)
    have hnh : {s | f s ≠ 0} ∈ 𝓝 t := hct.eventually_ne ht.2
    exact Filter.inter_mem (isOpen_Ioo.mem_nhds ht.1) hnh
  have hpos : 0 < volume S := hS_open.measure_pos volume ⟨y, hy, hne⟩
  have hzero : volume S = 0 := by
    have hsub : S = {a | a ∈ Set.Ioo (-1 : ℝ) 1 ∧ ¬ f a = 0} := by
      ext x; simp [S]
    rw [hsub]
    simpa only [EventuallyEq, ae_restrict_iff' measurableSet_Ioo, ae_iff, Pi.zero_apply,
      not_imp] using hae
  exact hpos.ne' hzero

/-- Inverse of the Fourier-mode wall-normal Laplacian `Δ_k := ∂_{yy} - (k_x² + k_z²)` with
homogeneous Dirichlet boundary conditions `u(±1) = 0`, solving `Δ_k u = f` a.e. on `(-1, 1)` via
`TauCeti.PDE.ChannelStokes.existsUnique_helmholtz_dirichlet`. -/
def dirichletLapInv (k : ℝ × ℝ) (f : ℝ → ℂ) (hf : TauCeti.IsInL2Interval (-1) 1 f) : ℝ → ℂ :=
  (TauCeti.PDE.ChannelStokes.existsUnique_helmholtz_dirichlet
    (Real.sqrt (k.1 ^ 2 + k.2 ^ 2)) hf.neg).choose

theorem dirichletLapInv_isInH2 (k : ℝ × ℝ) (f : ℝ → ℂ) (hf : TauCeti.IsInL2Interval (-1) 1 f) :
    TauCeti.PDE.ChannelStokes.IsInH2Interval (dirichletLapInv k f hf) :=
  (TauCeti.PDE.ChannelStokes.existsUnique_helmholtz_dirichlet
    (Real.sqrt (k.1 ^ 2 + k.2 ^ 2)) hf.neg).choose_spec.1

theorem dirichletLapInv_bc (k : ℝ × ℝ) (f : ℝ → ℂ) (hf : TauCeti.IsInL2Interval (-1) 1 f) :
    dirichletLapInv k f hf (-1) = 0 ∧ dirichletLapInv k f hf 1 = 0 :=
  ⟨(TauCeti.PDE.ChannelStokes.existsUnique_helmholtz_dirichlet
      (Real.sqrt (k.1 ^ 2 + k.2 ^ 2)) hf.neg).choose_spec.2.1,
    (TauCeti.PDE.ChannelStokes.existsUnique_helmholtz_dirichlet
      (Real.sqrt (k.1 ^ 2 + k.2 ^ 2)) hf.neg).choose_spec.2.2.1⟩

/-- `dirichletLapInv k f hf` solves `u'' - (k_x² + k_z²) u = f` a.e. on `(-1, 1)`. -/
theorem dirichletLapInv_ae_eq (k : ℝ × ℝ) (f : ℝ → ℂ) (hf : TauCeti.IsInL2Interval (-1) 1 f) :
    ∀ᵐ y ∂(volume.restrict (Set.Ioo (-1 : ℝ) 1)),
      deriv (deriv (dirichletLapInv k f hf)) y - ((k.1 ^ 2 + k.2 ^ 2 : ℝ) : ℂ) *
        dirichletLapInv k f hf y = f y := by
  have hpde := (TauCeti.PDE.ChannelStokes.existsUnique_helmholtz_dirichlet
    (Real.sqrt (k.1 ^ 2 + k.2 ^ 2)) hf.neg).choose_spec.2.2.2.2.1
  have hsq : ((Real.sqrt (k.1 ^ 2 + k.2 ^ 2) : ℝ) : ℂ) ^ 2 = ((k.1 ^ 2 + k.2 ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
  filter_upwards [hpde] with y hy
  have hy' : -deriv (deriv (dirichletLapInv k f hf)) y +
      ((Real.sqrt (k.1 ^ 2 + k.2 ^ 2) : ℝ) : ℂ) ^ 2 * dirichletLapInv k f hf y = -f y := hy
  rw [hsq] at hy'
  linear_combination -hy'

/-- Uniqueness on `[-1, 1]` of `dirichletLapInv`: any `u ∈ H² ∩ H¹₀` solving `u'' - k² u = f`
agrees with `dirichletLapInv k f hf` on `[-1, 1]`. -/
theorem dirichletLapInv_unique_on_Icc (k : ℝ × ℝ) (f : ℝ → ℂ)
    (hf : TauCeti.IsInL2Interval (-1) 1 f) {u : ℝ → ℂ}
    (hu : TauCeti.PDE.ChannelStokes.IsInH2Interval u) (hu0 : u (-1) = 0) (hu1 : u 1 = 0)
    (hpde : ∀ᵐ y ∂(volume.restrict (Set.Ioo (-1 : ℝ) 1)),
      deriv (deriv u) y - ((k.1 ^ 2 + k.2 ^ 2 : ℝ) : ℂ) * u y = f y) :
    Set.EqOn u (dirichletLapInv k f hf) (Set.Icc (-1 : ℝ) 1) := by
  have huniq := (TauCeti.PDE.ChannelStokes.existsUnique_helmholtz_dirichlet
    (Real.sqrt (k.1 ^ 2 + k.2 ^ 2)) hf.neg).choose_spec.2.2.2.2.2.2
  have hsq : ((Real.sqrt (k.1 ^ 2 + k.2 ^ 2) : ℝ) : ℂ) ^ 2 = ((k.1 ^ 2 + k.2 ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
  refine huniq u hu hu0 hu1 ?_
  filter_upwards [hpde] with y hy
  rw [Pi.neg_apply]
  rw [hsq]
  linear_combination -hy

/-- Fourier-mode Laplacian `Δ_k u = ∂_{yy} u - (k_x² + k_z²) u`. -/
def modeLaplacian (k : ℝ × ℝ) (u : ℝ → ℂ) (y : ℝ) : ℂ :=
  deriv (deriv u) y - ((k.1 ^ 2 + k.2 ^ 2 : ℝ) : ℂ) * u y

@[simp, grind =]
theorem modeLaplacian_apply (k : ℝ × ℝ) (u : ℝ → ℂ) (y : ℝ) :
    modeLaplacian k u y = deriv (deriv u) y - ((k.1 ^ 2 + k.2 ^ 2 : ℝ) : ℂ) * u y := rfl

/-- Fourier-mode biharmonic `Δ_k² u = Δ_k (Δ_k u)`. -/
def modeBiharmonic (k : ℝ × ℝ) (u : ℝ → ℂ) (y : ℝ) : ℂ :=
  modeLaplacian k (modeLaplacian k u) y

@[simp, grind =]
theorem modeBiharmonic_apply (k : ℝ × ℝ) (u : ℝ → ℂ) (y : ℝ) :
    modeBiharmonic k u y = modeLaplacian k (modeLaplacian k u) y := rfl

/-- Fourier-mode gradient `∇_k φ = [i k_x φ, ∂_y φ, i k_z φ]ᵀ`. -/
def modeGrad (k : ℝ × ℝ) (φ : ℝ → ℂ) (y : ℝ) : Fin 3 → ℂ :=
  ![Complex.I * (k.1 : ℂ) * φ y, deriv φ y, Complex.I * (k.2 : ℂ) * φ y]

@[simp, grind =]
theorem modeGrad_apply (k : ℝ × ℝ) (φ : ℝ → ℂ) (y : ℝ) :
    modeGrad k φ y = ![Complex.I * (k.1 : ℂ) * φ y, deriv φ y, Complex.I * (k.2 : ℂ) * φ y] :=
  rfl

/-- Fourier-mode divergence `∇_k · f = i k_x f₀ + ∂_y f₁ + i k_z f₂`. -/
def modeDiv (k : ℝ × ℝ) (f : ℝ → Fin 3 → ℂ) (y : ℝ) : ℂ :=
  Complex.I * (k.1 : ℂ) * f y 0 + deriv (fun s ↦ f s 1) y + Complex.I * (k.2 : ℂ) * f y 2

@[simp, grind =]
theorem modeDiv_apply (k : ℝ × ℝ) (f : ℝ → Fin 3 → ℂ) (y : ℝ) :
    modeDiv k f y =
      Complex.I * (k.1 : ℂ) * f y 0 + deriv (fun s ↦ f s 1) y + Complex.I * (k.2 : ℂ) * f y 2 :=
  rfl

/-- Fourier-mode wall-normal vorticity `η(u) = i k_z u₀ - i k_x u₂`. -/
def modeVorticity (k : ℝ × ℝ) (u : ℝ → Fin 3 → ℂ) (y : ℝ) : ℂ :=
  Complex.I * (k.2 : ℂ) * u y 0 - Complex.I * (k.1 : ℂ) * u y 2

@[simp, grind =]
theorem modeVorticity_apply (k : ℝ × ℝ) (u : ℝ → Fin 3 → ℂ) (y : ℝ) :
    modeVorticity k u y = Complex.I * (k.2 : ℂ) * u y 0 - Complex.I * (k.1 : ℂ) * u y 2 := rfl

/-- **Repaired** velocity-vorticity reconstruction operator `C_k (v, η)` (`eq.NSveta`):
`C_k (v, η) = (1 / (k_x² + k_z²)) * [i k_x ∂_y v - i k_z η, (k_x² + k_z²) v,`
`i k_z ∂_y v + i k_x η]ᵀ` (repairing `(1,1)` from printed `-i k_x ∂_y` to `+i k_x ∂_y`). -/
def osSqCRepaired (k : ℝ × ℝ) (v η : ℝ → ℂ) (y : ℝ) : Fin 3 → ℂ :=
  let kSq : ℂ := ((k.1 ^ 2 + k.2 ^ 2 : ℝ) : ℂ)
  ![(Complex.I * (k.1 : ℂ) * deriv v y - Complex.I * (k.2 : ℂ) * η y) / kSq,
    v y,
    (Complex.I * (k.2 : ℂ) * deriv v y + Complex.I * (k.1 : ℂ) * η y) / kSq]

@[simp, grind =]
theorem osSqCRepaired_apply (k : ℝ × ℝ) (v η : ℝ → ℂ) (y : ℝ) :
    osSqCRepaired k v η y =
      let kSq : ℂ := ((k.1 ^ 2 + k.2 ^ 2 : ℝ) : ℂ)
      ![(Complex.I * (k.1 : ℂ) * deriv v y - Complex.I * (k.2 : ℂ) * η y) / kSq,
        v y,
        (Complex.I * (k.2 : ℂ) * deriv v y + Complex.I * (k.1 : ℂ) * η y) / kSq] :=
  rfl

/-- **Printed** `C_k (v, η)` from Eq. `(A1)` (`\label{eq.NSveta}`, line 2012), with `-i k_x ∂_y`
in entry `(1,1)`. -/
def osSqCPrinted (k : ℝ × ℝ) (v η : ℝ → ℂ) (y : ℝ) : Fin 3 → ℂ :=
  let kSq : ℂ := ((k.1 ^ 2 + k.2 ^ 2 : ℝ) : ℂ)
  ![(-Complex.I * (k.1 : ℂ) * deriv v y - Complex.I * (k.2 : ℂ) * η y) / kSq,
    v y,
    (Complex.I * (k.2 : ℂ) * deriv v y + Complex.I * (k.1 : ℂ) * η y) / kSq]

/-- **Repaired** `B_k` forcing operator (`eq.NSveta`): first component applies
`Δ_k⁻¹ (-i k_x ∂_y d_u - (k_x² + k_z²) d_v - i k_z ∂_y d_w)`, second applies
`i k_z d_u - i k_x d_w` (repairing `(1,3)` from `-i k_x Δ⁻¹ ∂_y` to `-i k_z Δ⁻¹ ∂_y`). -/
def osSqBRepaired1 (k : ℝ × ℝ) (d : ℝ → Fin 3 → ℂ) (hd : TauCeti.IsInL2Interval (-1) 1 fun y ↦
    -Complex.I * (k.1 : ℂ) * deriv (fun s ↦ d s 0) y -
      ((k.1 ^ 2 + k.2 ^ 2 : ℝ) : ℂ) * d y 1 -
      Complex.I * (k.2 : ℂ) * deriv (fun s ↦ d s 2) y) : ℝ → ℂ :=
  dirichletLapInv k _ hd

@[simp, grind =]
theorem osSqBRepaired1_apply (k : ℝ × ℝ) (d : ℝ → Fin 3 → ℂ)
    (hd : TauCeti.IsInL2Interval (-1) 1 fun y ↦
      -Complex.I * (k.1 : ℂ) * deriv (fun s ↦ d s 0) y -
        ((k.1 ^ 2 + k.2 ^ 2 : ℝ) : ℂ) * d y 1 -
        Complex.I * (k.2 : ℂ) * deriv (fun s ↦ d s 2) y) (y : ℝ) :
    osSqBRepaired1 k d hd y = dirichletLapInv k _ hd y := rfl

/-- **Repaired** `B_k` second (wall-normal vorticity) component (`eq.NSveta`):
`i k_z d_u - i k_x d_w`. -/
def osSqBRepaired2 (k : ℝ × ℝ) (d : ℝ → Fin 3 → ℂ) (y : ℝ) : ℂ :=
  Complex.I * (k.2 : ℂ) * d y 0 - Complex.I * (k.1 : ℂ) * d y 2

@[simp, grind =]
theorem osSqBRepaired2_apply (k : ℝ × ℝ) (d : ℝ → Fin 3 → ℂ) (y : ℝ) :
    osSqBRepaired2 k d y = Complex.I * (k.2 : ℂ) * d y 0 - Complex.I * (k.1 : ℂ) * d y 2 := rfl

/-- **Printed** `B_k` first component from Eq. `(A1)` (`\label{eq.NSveta}`, line 2002), with
`-i k_x Δ⁻¹ ∂_y` in entry `(1,3)`. -/
def osSqBPrinted1 (k : ℝ × ℝ) (d : ℝ → Fin 3 → ℂ) (hd : TauCeti.IsInL2Interval (-1) 1 fun y ↦
    -Complex.I * (k.1 : ℂ) * deriv (fun s ↦ d s 0) y -
      ((k.1 ^ 2 + k.2 ^ 2 : ℝ) : ℂ) * d y 1 -
      Complex.I * (k.1 : ℂ) * deriv (fun s ↦ d s 2) y) : ℝ → ℂ :=
  dirichletLapInv k _ hd

/-- **Repaired** Orr–Sommerfeld diagonal entry `A_{11} v` (`eq.NSveta` in moving frame `c`):
`Δ_k⁻¹ ( (1/Re) Δ_k² v - i k_x (U - c) Δ_k v + i k_x U'' v )`
(repairing the missing `k_x` factor on `+i k_x Δ_k⁻¹ U'' v`). -/
def osSqARepaired11 (Re : ℝ) (U U'' : ℝ → ℝ) (c : ℝ) (k : ℝ × ℝ) (v : ℝ → ℂ)
    (hv : TauCeti.IsInL2Interval (-1) 1 fun y ↦
      ((1 / Re : ℝ) : ℂ) * modeBiharmonic k v y -
        Complex.I * (k.1 : ℂ) * ((U y - c : ℝ) : ℂ) * modeLaplacian k v y +
        Complex.I * (k.1 : ℂ) * ((U'' y : ℝ) : ℂ) * v y) : ℝ → ℂ :=
  dirichletLapInv k _ hv

@[simp, grind =]
theorem osSqARepaired11_apply (Re : ℝ) (U U'' : ℝ → ℝ) (c : ℝ) (k : ℝ × ℝ) (v : ℝ → ℂ)
    (hv : TauCeti.IsInL2Interval (-1) 1 fun y ↦
      ((1 / Re : ℝ) : ℂ) * modeBiharmonic k v y -
        Complex.I * (k.1 : ℂ) * ((U y - c : ℝ) : ℂ) * modeLaplacian k v y +
        Complex.I * (k.1 : ℂ) * ((U'' y : ℝ) : ℂ) * v y) (y : ℝ) :
    osSqARepaired11 Re U U'' c k v hv y = dirichletLapInv k _ hv y := rfl

/-- **Printed** `(1,1)` entry of `A_k` from Eq. `(A1)` (`\label{eq.NSveta}`, line 1993 & App. G
Eq. `(G1)`, line 2442), omitting `k_x` on `i Δ⁻¹ U''`. -/
def osSqAPrinted11 (Re : ℝ) (U U'' : ℝ → ℝ) (c : ℝ) (k : ℝ × ℝ) (v : ℝ → ℂ)
    (hv : TauCeti.IsInL2Interval (-1) 1 fun y ↦
      ((1 / Re : ℝ) : ℂ) * modeBiharmonic k v y -
        Complex.I * (k.1 : ℂ) * ((U y - c : ℝ) : ℂ) * modeLaplacian k v y +
        Complex.I * ((U'' y : ℝ) : ℂ) * v y) : ℝ → ℂ :=
  dirichletLapInv k _ hv

/-- **Off-diagonal entry** `A_{21} v` (`eq.NSveta`): `-i k_z U' v`. -/
def osSqA21 (U' : ℝ → ℝ) (k : ℝ × ℝ) (v : ℝ → ℂ) (y : ℝ) : ℂ :=
  -Complex.I * (k.2 : ℂ) * ((U' y : ℝ) : ℂ) * v y

@[simp, grind =]
theorem osSqA21_apply (U' : ℝ → ℝ) (k : ℝ × ℝ) (v : ℝ → ℂ) (y : ℝ) :
    osSqA21 U' k v y = -Complex.I * (k.2 : ℂ) * ((U' y : ℝ) : ℂ) * v y := rfl

/-- **Squire diagonal entry** `A_{22} η` (`eq.NSveta` in moving frame `c`):
`(1/Re) Δ_k η - i k_x (U - c) η`. -/
def osSqA22 (Re : ℝ) (U : ℝ → ℝ) (c : ℝ) (k : ℝ × ℝ) (η : ℝ → ℂ) (y : ℝ) : ℂ :=
  ((1 / Re : ℝ) : ℂ) * modeLaplacian k η y - Complex.I * (k.1 : ℂ) * ((U y - c : ℝ) : ℂ) * η y

@[simp, grind =]
theorem osSqA22_apply (Re : ℝ) (U : ℝ → ℝ) (c : ℝ) (k : ℝ × ℝ) (η : ℝ → ℂ) (y : ℝ) :
    osSqA22 Re U c k η y =
      ((1 / Re : ℝ) : ℂ) * modeLaplacian k η y -
        Complex.I * (k.1 : ℂ) * ((U y - c : ℝ) : ℂ) * η y := rfl

/-- Repaired `C_k` produces an exact Fourier divergence-free velocity field for every
`v`, `η` whenever `k_x² + k_z² ≠ 0`. -/
theorem modeDiv_osSqCRepaired {k : ℝ × ℝ} (hk : k.1 ^ 2 + k.2 ^ 2 ≠ 0) (v η : ℝ → ℂ) (y : ℝ) :
    modeDiv k (osSqCRepaired k v η) y = 0 := by
  have hkC : ((k.1 ^ 2 + k.2 ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  have hdv : deriv (fun s ↦ osSqCRepaired k v η s 1) y = deriv v y := rfl
  rw [modeDiv, osSqCRepaired, hdv]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  field_simp [hkC]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Repaired `C_k` exactly inverts the `(v, η)` representation:
`(osSqCRepaired k v η y 1) = v y` and `modeVorticity k (osSqCRepaired k v η) y = η y`. -/
theorem modeVorticity_osSqCRepaired {k : ℝ × ℝ} (hk : k.1 ^ 2 + k.2 ^ 2 ≠ 0)
    (v η : ℝ → ℂ) (y : ℝ) :
    osSqCRepaired k v η y 1 = v y ∧ modeVorticity k (osSqCRepaired k v η) y = η y := by
  refine ⟨rfl, ?_⟩
  have hkC : ((k.1 ^ 2 + k.2 ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  rw [modeVorticity, osSqCRepaired]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  field_simp [hkC]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Velocity reconstruction identity: every divergence-free Fourier mode `u` with vorticity
`η = modeVorticity k u` equals `osSqCRepaired k (u · 1) η`. -/
theorem eq_osSqCRepaired_of_modeDiv_zero {k : ℝ × ℝ} (hk : k.1 ^ 2 + k.2 ^ 2 ≠ 0)
    {u : ℝ → Fin 3 → ℂ} (hdiv : ∀ y, modeDiv k u y = 0) (y : ℝ) :
    u y = osSqCRepaired k (fun s ↦ u s 1) (modeVorticity k u) y := by
  have hkC : ((k.1 ^ 2 + k.2 ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  have hd := hdiv y
  rw [modeDiv] at hd
  have hdv : deriv (fun s ↦ u s 1) y =
      -(Complex.I * (k.1 : ℂ) * u y 0 + Complex.I * (k.2 : ℂ) * u y 2) := by
    linear_combination hd
  ext i
  fin_cases i
  · simp only [osSqCRepaired, modeVorticity, hdv]
    symm
    apply div_eq_of_eq_mul hkC
    push_cast; ring_nf; rw [Complex.I_sq]; ring
  · rfl
  · simp only [osSqCRepaired, modeVorticity, hdv]
    symm
    apply div_eq_of_eq_mul hkC
    push_cast; ring_nf; rw [Complex.I_sq]; ring

/-- Repaired `B_k` exactly annihilates every Fourier pressure gradient `∇_k φ` for `φ ∈ H²(-1, 1)`.
-/
theorem osSqBRepaired_modeGrad_eq_zero (k : ℝ × ℝ) (φ : ℝ → ℂ)
    (hd : TauCeti.IsInL2Interval (-1) 1 fun y ↦
      -Complex.I * (k.1 : ℂ) * deriv (fun s ↦ modeGrad k φ s 0) y -
        ((k.1 ^ 2 + k.2 ^ 2 : ℝ) : ℂ) * modeGrad k φ y 1 -
        Complex.I * (k.2 : ℂ) * deriv (fun s ↦ modeGrad k φ s 2) y) :
    Set.EqOn (osSqBRepaired1 k (modeGrad k φ) hd) 0 (Set.Icc (-1 : ℝ) 1) ∧
      ∀ y : ℝ, osSqBRepaired2 k (modeGrad k φ) y = 0 := by
  constructor
  · have heq_f : ∀ᵐ y ∂(volume.restrict (Set.Ioo (-1 : ℝ) 1)),
        deriv (deriv (0 : ℝ → ℂ)) y - ((k.1 ^ 2 + k.2 ^ 2 : ℝ) : ℂ) * (0 : ℝ → ℂ) y =
          -Complex.I * (k.1 : ℂ) * deriv (fun s ↦ modeGrad k φ s 0) y -
            ((k.1 ^ 2 + k.2 ^ 2 : ℝ) : ℂ) * modeGrad k φ y 1 -
            Complex.I * (k.2 : ℂ) * deriv (fun s ↦ modeGrad k φ s 2) y := by
      rw [ae_restrict_iff' measurableSet_Ioo]
      refine Eventually.of_forall fun y _ ↦ ?_
      have hz : deriv (deriv (0 : ℝ → ℂ)) y = 0 := by simp [Pi.zero_def]
      rw [hz]
      simp only [Pi.zero_apply, mul_zero, sub_zero, modeGrad,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, deriv_const_mul_field']
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring
    exact (dirichletLapInv_unique_on_Icc k _ hd
      TauCeti.PDE.ChannelStokes.isInH2Interval_zero rfl rfl heq_f).symm
  · intro y
    simp only [osSqBRepaired2, modeGrad, Matrix.cons_val_zero, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring

/-- Pointwise differential equivalence of the linearized Fourier-mode Navier–Stokes equations in
the `(v, η)` state representation (`eq.ss-On` ↔ `eq.NSveta`): eliminating pressure from a
divergence-free momentum solution yields `Δ_k (∂_t v) = (1/Re) Δ_k² v - i k_x (U - c) Δ_k v +
i k_x U'' v - i k_x d_u' - k² d_v - i k_z d_w'` and `∂_t η = A₂₁ v + A₂₂ η + B₂ d`. -/
theorem osSq_system_equivalence (Re : ℝ) (U : ℝ → ℝ) (c : ℝ) (k : ℝ × ℝ)
    (u dt_u d : ℝ → Fin 3 → ℂ) (p : ℝ → ℂ)
    (hU : ContDiff ℝ 2 U)
    (hu_cd : ∀ j : Fin 3, ContDiff ℝ 3 (fun s ↦ u s j))
    (hv_cd4 : ContDiff ℝ 4 (fun s ↦ u s 1))
    (hp : Differentiable ℝ p)
    (hd_diff : ∀ j : Fin 3, Differentiable ℝ (fun s ↦ d s j))
    (hdiv_u : ∀ y, modeDiv k u y = 0)
    (hdiv_dt : ∀ y, modeDiv k dt_u y = 0)
    (hmom0 : ∀ y, dt_u y 0 = ((1 / Re : ℝ) : ℂ) * modeLaplacian k (fun s ↦ u s 0) y -
      Complex.I * (k.1 : ℂ) * ((U y - c : ℝ) : ℂ) * u y 0 -
      ((deriv U y : ℝ) : ℂ) * u y 1 - Complex.I * (k.1 : ℂ) * p y + d y 0)
    (hmom1 : ∀ y, dt_u y 1 = ((1 / Re : ℝ) : ℂ) * modeLaplacian k (fun s ↦ u s 1) y -
      Complex.I * (k.1 : ℂ) * ((U y - c : ℝ) : ℂ) * u y 1 - deriv p y + d y 1)
    (hmom2 : ∀ y, dt_u y 2 = ((1 / Re : ℝ) : ℂ) * modeLaplacian k (fun s ↦ u s 2) y -
      Complex.I * (k.1 : ℂ) * ((U y - c : ℝ) : ℂ) * u y 2 -
      Complex.I * (k.2 : ℂ) * p y + d y 2)
    (y : ℝ) :
    modeLaplacian k (fun s ↦ dt_u s 1) y =
      (((1 / Re : ℝ) : ℂ) * modeBiharmonic k (fun s ↦ u s 1) y -
        Complex.I * (k.1 : ℂ) * ((U y - c : ℝ) : ℂ) * modeLaplacian k (fun s ↦ u s 1) y +
        Complex.I * (k.1 : ℂ) * ((deriv (deriv U) y : ℝ) : ℂ) * u y 1) +
      (-Complex.I * (k.1 : ℂ) * deriv (fun s ↦ d s 0) y -
        ((k.1 ^ 2 + k.2 ^ 2 : ℝ) : ℂ) * d y 1 -
        Complex.I * (k.2 : ℂ) * deriv (fun s ↦ d s 2) y) ∧
    modeVorticity k dt_u y =
      osSqA21 (deriv U) k (fun s ↦ u s 1) y + osSqA22 Re U c k (modeVorticity k u) y +
        osSqBRepaired2 k d y := by
  have hU_diff : Differentiable ℝ U := hU.differentiable (by norm_num)
  have hU'_diff : Differentiable ℝ (deriv U) := hU.differentiable_deriv_two
  have hu_diff : ∀ j, Differentiable ℝ (fun s ↦ u s j) := fun j ↦
    (hu_cd j).differentiable (by norm_num)
  have hu'_diff : ∀ j, Differentiable ℝ (deriv (fun s ↦ u s j)) := fun j ↦
    ((hu_cd j).deriv' (n := 2)).differentiable (by norm_num)
  have hu''_diff : ∀ j, Differentiable ℝ (deriv (deriv (fun s ↦ u s j))) := fun j ↦
    ((hu_cd j).deriv' (n := 2)).differentiable_deriv_two
  have hv_cd3 : ContDiff ℝ 3 (deriv (fun s ↦ u s 1)) := hv_cd4.deriv' (n := 3)
  have hv_cd2 : ContDiff ℝ 2 (deriv (deriv (fun s ↦ u s 1))) := hv_cd3.deriv' (n := 2)
  have hv_cd1 : ContDiff ℝ 1 (deriv (deriv (deriv (fun s ↦ u s 1)))) := hv_cd2.deriv' (n := 1)
  have hv'''_diff : Differentiable ℝ (deriv (deriv (deriv (fun s ↦ u s 1)))) :=
    hv_cd1.differentiable one_ne_zero
  constructor
  · have hdiv_dt_fn :
        (fun s ↦ Complex.I * (k.1 : ℂ) * dt_u s 0 + Complex.I * (k.2 : ℂ) * dt_u s 2) =
        fun s ↦ -deriv (fun t ↦ dt_u t 1) s := funext fun s ↦ by
      have h0 := hdiv_dt s; rw [modeDiv] at h0; linear_combination h0
    have hdiv_u_fn : (fun s ↦ Complex.I * (k.1 : ℂ) * u s 0 + Complex.I * (k.2 : ℂ) * u s 2) =
        fun s ↦ -deriv (fun t ↦ u t 1) s := funext fun s ↦ by
      have h0 := hdiv_u s; rw [modeDiv] at h0; linear_combination h0
    have hcomb_fn :
        (fun s ↦ -deriv (fun t ↦ dt_u t 1) s) =
        fun s ↦ ((1 / Re : ℝ) : ℂ) * (-deriv (modeLaplacian k (fun t ↦ u t 1)) s) -
          Complex.I * (k.1 : ℂ) * ((U s - c : ℝ) : ℂ) * (-deriv (fun t ↦ u t 1) s) -
          Complex.I * (k.1 : ℂ) * ((deriv U s : ℝ) : ℂ) * u s 1 +
          ((k.1 ^ 2 + k.2 ^ 2 : ℝ) : ℂ) * p s +
          (Complex.I * (k.1 : ℂ) * d s 0 + Complex.I * (k.2 : ℂ) * d s 2) := by
      rw [← hdiv_dt_fn]
      ext s
      have hlap_div : Complex.I * (k.1 : ℂ) * modeLaplacian k (fun t ↦ u t 0) s +
          Complex.I * (k.2 : ℂ) * modeLaplacian k (fun t ↦ u t 2) s =
          -deriv (modeLaplacian k (fun t ↦ u t 1)) s := by
        have h1 : deriv (deriv (fun t ↦ Complex.I * (k.1 : ℂ) * u t 0 +
            Complex.I * (k.2 : ℂ) * u t 2)) s =
            deriv (deriv (fun t ↦ -deriv (fun r ↦ u r 1) t)) s := by
          rw [hdiv_u_fn]
        have hd1 : deriv (fun t ↦ Complex.I * (k.1 : ℂ) * u t 0 +
            Complex.I * (k.2 : ℂ) * u t 2) =
            fun t ↦ Complex.I * (k.1 : ℂ) * deriv (fun r ↦ u r 0) t +
              Complex.I * (k.2 : ℂ) * deriv (fun r ↦ u r 2) t := funext fun t ↦ by
          rw [deriv_fun_add ((hu_diff 0 t).const_mul _) ((hu_diff 2 t).const_mul _),
            deriv_const_mul _ (hu_diff 0 t), deriv_const_mul _ (hu_diff 2 t)]
        have hd2 : deriv (fun t ↦ Complex.I * (k.1 : ℂ) * deriv (fun r ↦ u r 0) t +
            Complex.I * (k.2 : ℂ) * deriv (fun r ↦ u r 2) t) s =
            Complex.I * (k.1 : ℂ) * deriv (deriv (fun r ↦ u r 0)) s +
              Complex.I * (k.2 : ℂ) * deriv (deriv (fun r ↦ u r 2)) s := by
          rw [deriv_fun_add ((hu'_diff 0 s).const_mul _) ((hu'_diff 2 s).const_mul _),
            deriv_const_mul _ (hu'_diff 0 s), deriv_const_mul _ (hu'_diff 2 s)]
        have hd3 : deriv (fun t ↦ -deriv (fun r ↦ u r 1) t) =
            fun t ↦ -deriv (deriv (fun r ↦ u r 1)) t := funext fun t ↦ deriv.neg
        have hd4 : deriv (fun t ↦ -deriv (deriv (fun r ↦ u r 1)) t) s =
            -deriv (deriv (deriv (fun r ↦ u r 1))) s := deriv.neg
        have hlap1 : deriv (modeLaplacian k (fun t ↦ u t 1)) s =
            deriv (deriv (deriv (fun r ↦ u r 1))) s -
              ((k.1 ^ 2 + k.2 ^ 2 : ℝ) : ℂ) * deriv (fun r ↦ u r 1) s := by
          change deriv (fun t ↦ deriv (deriv (fun r ↦ u r 1)) t -
            ((k.1 ^ 2 + k.2 ^ 2 : ℝ) : ℂ) * u t 1) s = _
          rw [deriv_fun_sub (hu''_diff 1 s) ((hu_diff 1 s).const_mul _),
            deriv_const_mul _ (hu_diff 1 s)]
        rw [hd1, hd2, hd3, hd4] at h1
        have h0 := hdiv_u s; rw [modeDiv] at h0
        simp only [modeLaplacian]
        linear_combination h1 + hlap1 - ((k.1 ^ 2 + k.2 ^ 2 : ℝ) : ℂ) * h0
      rw [← hlap_div, ← congrFun hdiv_u_fn s, hmom0 s, hmom2 s]
      push_cast; ring_nf; rw [Complex.I_sq]; ring
    have hUc : ∀ s, DifferentiableAt ℝ (fun r : ℝ ↦ ((U r - c : ℝ) : ℂ)) s := fun s ↦
      Complex.ofRealCLM.differentiableAt.comp s ((hU_diff s).sub_const c)
    have hUd : deriv (fun r : ℝ ↦ ((U r - c : ℝ) : ℂ)) y = ((deriv U y : ℝ) : ℂ) :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y
        ((hU_diff y).hasDerivAt.sub_const c)).deriv
    have hU'c : ∀ s, DifferentiableAt ℝ (fun r : ℝ ↦ ((deriv U r : ℝ) : ℂ)) s := fun s ↦
      Complex.ofRealCLM.differentiableAt.comp s (hU'_diff s)
    have hU'd : deriv (fun r : ℝ ↦ ((deriv U r : ℝ) : ℂ)) y =
        ((deriv (deriv U) y : ℝ) : ℂ) :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y (hU'_diff y).hasDerivAt).deriv
    have hdlap_eq : deriv (modeLaplacian k (fun t ↦ u t 1)) =
        fun t ↦ deriv (deriv (deriv (fun r ↦ u r 1))) t -
          ((k.1 ^ 2 + k.2 ^ 2 : ℝ) : ℂ) * deriv (fun r ↦ u r 1) t := funext fun t ↦ by
      change deriv (fun r ↦ deriv (deriv (fun s ↦ u s 1)) r -
        ((k.1 ^ 2 + k.2 ^ 2 : ℝ) : ℂ) * u r 1) t = _
      rw [deriv_fun_sub (hu''_diff 1 t) ((hu_diff 1 t).const_mul _),
        deriv_const_mul _ (hu_diff 1 t)]
    have hdlap_diff : DifferentiableAt ℝ (deriv (modeLaplacian k (fun t ↦ u t 1))) y := by
      rw [hdlap_eq]
      exact (hv'''_diff y).sub ((hu'_diff 1 y).const_mul _)
    have hddlap : deriv (deriv (modeLaplacian k (fun t ↦ u t 1))) y =
        modeBiharmonic k (fun t ↦ u t 1) y +
          ((k.1 ^ 2 + k.2 ^ 2 : ℝ) : ℂ) * modeLaplacian k (fun t ↦ u t 1) y := by
      change _ = modeLaplacian k (modeLaplacian k (fun t ↦ u t 1)) y +
        ((k.1 ^ 2 + k.2 ^ 2 : ℝ) : ℂ) * modeLaplacian k (fun t ↦ u t 1) y
      rw [modeLaplacian]; ring
    have t1d : DifferentiableAt ℝ (fun s ↦ ((1 / Re : ℝ) : ℂ) *
        (-deriv (modeLaplacian k (fun t ↦ u t 1)) s)) y :=
      (hdlap_diff.fun_neg).const_mul _
    have t2d : DifferentiableAt ℝ (fun s ↦ Complex.I * (k.1 : ℂ) * ((U s - c : ℝ) : ℂ) *
        (-deriv (fun t ↦ u t 1) s)) y :=
      (((hUc y).const_mul _).fun_mul (hu'_diff 1 y).fun_neg)
    have t3d : DifferentiableAt ℝ (fun s ↦ Complex.I * (k.1 : ℂ) *
        ((deriv U s : ℝ) : ℂ) * u s 1) y :=
      (((hU'c y).const_mul _).fun_mul (hu_diff 1 y))
    have t4d : DifferentiableAt ℝ (fun s ↦ ((k.1 ^ 2 + k.2 ^ 2 : ℝ) : ℂ) * p s) y :=
      (hp y).const_mul _
    have t5d : DifferentiableAt ℝ (fun s ↦ Complex.I * (k.1 : ℂ) * d s 0 +
        Complex.I * (k.2 : ℂ) * d s 2) y :=
      ((hd_diff 0 y).const_mul _).fun_add ((hd_diff 2 y).const_mul _)
    have hderiv_comb := congrArg (fun fn ↦ deriv fn y) hcomb_fn
    rw [deriv.fun_neg, deriv_fun_add (((t1d.fun_sub t2d).fun_sub t3d).fun_add t4d) t5d,
      deriv_fun_add ((t1d.fun_sub t2d).fun_sub t3d) t4d,
      deriv_fun_sub (t1d.fun_sub t2d) t3d, deriv_fun_sub t1d t2d,
      deriv_const_mul _ hdlap_diff.fun_neg, deriv.fun_neg, hddlap,
      deriv_fun_mul ((hUc y).const_mul _) (hu'_diff 1 y).fun_neg,
      deriv_const_mul _ (hUc y), hUd, deriv.fun_neg,
      deriv_fun_mul ((hU'c y).const_mul _) (hu_diff 1 y),
      deriv_const_mul _ (hU'c y), hU'd,
      deriv_const_mul _ (hp y),
      deriv_fun_add ((hd_diff 0 y).const_mul _) ((hd_diff 2 y).const_mul _),
      deriv_const_mul _ (hd_diff 0 y), deriv_const_mul _ (hd_diff 2 y)] at hderiv_comb
    have hmom1_y := hmom1 y
    simp only [modeLaplacian] at hderiv_comb hmom1_y ⊢
    linear_combination -hderiv_comb - ((k.1 ^ 2 + k.2 ^ 2 : ℝ) : ℂ) * hmom1_y
  · have hdt0 : deriv (fun s ↦ Complex.I * (k.2 : ℂ) * u s 0 - Complex.I * (k.1 : ℂ) * u s 2) =
        fun s ↦ Complex.I * (k.2 : ℂ) * deriv (fun t ↦ u t 0) s -
          Complex.I * (k.1 : ℂ) * deriv (fun t ↦ u t 2) s := funext fun s ↦ by
      rw [deriv_fun_sub ((hu_diff 0 s).const_mul _) ((hu_diff 2 s).const_mul _),
        deriv_const_mul _ (hu_diff 0 s), deriv_const_mul _ (hu_diff 2 s)]
    have hdt2 : deriv (deriv (modeVorticity k u)) y =
        Complex.I * (k.2 : ℂ) * deriv (deriv (fun s ↦ u s 0)) y -
          Complex.I * (k.1 : ℂ) * deriv (deriv (fun s ↦ u s 2)) y := by
      change deriv (fun s ↦ deriv (fun t ↦ Complex.I * (k.2 : ℂ) * u t 0 -
        Complex.I * (k.1 : ℂ) * u t 2) s) y = _
      rw [hdt0, deriv_fun_sub ((hu'_diff 0 y).const_mul _) ((hu'_diff 2 y).const_mul _),
        deriv_const_mul _ (hu'_diff 0 y), deriv_const_mul _ (hu'_diff 2 y)]
    rw [modeVorticity, hmom0 y, hmom2 y, osSqA21, osSqA22, osSqBRepaired2]
    simp only [modeLaplacian]
    rw [hdt2]
    simp only [modeVorticity]
    ring

/-- Streamwise-constant `(k_x = 0, k_z ≠ 0)` equivalence (`eq.ss-kx0-epsn`): substituting
`v = i k_z ψ` and `η = i k_z u` converts `osSqARepaired11` and `(osSqA21, osSqA22)` into
the `(ψ, u)` equations `∂_t ψ = (1/Re) Δ⁻¹ Δ² ψ + d_ψ` and `∂_t u = -i k_z U' ψ + (1/Re) Δ u + d_u`.
-/
theorem kx0_stream_vorticity_bridge (Re : ℝ) (U U' U'' : ℝ → ℝ) (c k_z : ℝ)
    (ψ u : ℝ → ℂ)
    (hLψ : TauCeti.IsInL2Interval (-1) 1 fun y ↦
      ((1 / Re : ℝ) : ℂ) * modeBiharmonic (0, k_z) (fun s ↦ Complex.I * (k_z : ℂ) * ψ s) y -
        Complex.I * (0 : ℂ) * ((U y - c : ℝ) : ℂ) *
          modeLaplacian (0, k_z) (fun s ↦ Complex.I * (k_z : ℂ) * ψ s) y +
        Complex.I * (0 : ℂ) * ((U'' y : ℝ) : ℂ) * (Complex.I * (k_z : ℂ) * ψ y))
    (hLψ0 : TauCeti.IsInL2Interval (-1) 1 fun y ↦
      ((1 / Re : ℝ) : ℂ) * modeBiharmonic (0, k_z) ψ y) :
    (Set.EqOn
      (osSqARepaired11 Re U U'' c (0, k_z) (fun s ↦ Complex.I * (k_z : ℂ) * ψ s) hLψ)
      (fun y ↦ Complex.I * (k_z : ℂ) * dirichletLapInv (0, k_z)
        (fun s ↦ ((1 / Re : ℝ) : ℂ) * modeBiharmonic (0, k_z) ψ s) hLψ0 y)
      (Set.Icc (-1 : ℝ) 1)) ∧
    (∀ y : ℝ, osSqA21 U' (0, k_z) (fun s ↦ Complex.I * (k_z : ℂ) * ψ s) y +
        osSqA22 Re U c (0, k_z) (fun s ↦ Complex.I * (k_z : ℂ) * u s) y =
      Complex.I * (k_z : ℂ) *
        (-((U' y : ℝ) : ℂ) * (Complex.I * (k_z : ℂ) * ψ y) +
          ((1 / Re : ℝ) : ℂ) * modeLaplacian (0, k_z) u y)) := by
  constructor
  · have hm_lap : ∀ f : ℝ → ℂ, ∀ y : ℝ,
        modeLaplacian (0, k_z) (fun s ↦ Complex.I * (k_z : ℂ) * f s) y =
          Complex.I * (k_z : ℂ) * modeLaplacian (0, k_z) f y := by
      intro f y
      simp only [modeLaplacian, deriv_const_mul_field']; ring
    have hm_bih : ∀ y : ℝ,
        modeBiharmonic (0, k_z) (fun s ↦ Complex.I * (k_z : ℂ) * ψ s) y =
          Complex.I * (k_z : ℂ) * modeBiharmonic (0, k_z) ψ y := by
      intro y
      have hfn : (fun s ↦ modeLaplacian (0, k_z) (fun t ↦ Complex.I * (k_z : ℂ) * ψ t) s) =
          fun s ↦ Complex.I * (k_z : ℂ) * modeLaplacian (0, k_z) ψ s :=
        funext fun s ↦ hm_lap ψ s
      change modeLaplacian (0, k_z)
        (fun s ↦ modeLaplacian (0, k_z) (fun t ↦ Complex.I * (k_z : ℂ) * ψ t) s) y = _
      rw [hfn, hm_lap]
      rfl
    let w : ℝ → ℂ := fun y ↦ Complex.I * (k_z : ℂ) *
      dirichletLapInv (0, k_z) (fun s ↦ ((1 / Re : ℝ) : ℂ) * modeBiharmonic (0, k_z) ψ s) hLψ0 y
    have hw_h2 : TauCeti.PDE.ChannelStokes.IsInH2Interval w :=
      (dirichletLapInv_isInH2 (0, k_z) _ hLψ0).const_smul (Complex.I * (k_z : ℂ))
    have hw_bc := dirichletLapInv_bc (0, k_z) _ hLψ0
    have hw_pde : ∀ᵐ y ∂(volume.restrict (Set.Ioo (-1 : ℝ) 1)),
        deriv (deriv w) y - ((0 ^ 2 + k_z ^ 2 : ℝ) : ℂ) * w y =
          ((1 / Re : ℝ) : ℂ) * modeBiharmonic (0, k_z) (fun s ↦ Complex.I * (k_z : ℂ) * ψ s) y -
            Complex.I * (0 : ℂ) * ((U y - c : ℝ) : ℂ) *
              modeLaplacian (0, k_z) (fun s ↦ Complex.I * (k_z : ℂ) * ψ s) y +
            Complex.I * (0 : ℂ) * ((U'' y : ℝ) : ℂ) * (Complex.I * (k_z : ℂ) * ψ y) := by
      filter_upwards [dirichletLapInv_ae_eq (0, k_z) _ hLψ0] with y hy
      simp only [w, deriv_const_mul_field', zero_pow (by decide : 2 ≠ 0), zero_add,
        mul_zero, zero_mul, sub_zero, add_zero] at hy ⊢
      rw [hm_bih y]
      linear_combination (Complex.I * (k_z : ℂ)) * hy
    refine (dirichletLapInv_unique_on_Icc (0, k_z) _ hLψ hw_h2 ?_ ?_ hw_pde).symm
    · dsimp only [w]; rw [hw_bc.1, mul_zero]
    · dsimp only [w]; rw [hw_bc.2, mul_zero]
  · intro y
    simp only [osSqA21, osSqA22, modeLaplacian, deriv_const_mul_field']
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, sub_zero]
    ring

/-- Polynomial test profile `v₀(y) = (1 - y^2)^2 ∈ H³₀(-1, 1; ℂ)` for Appendix A counterexamples.
-/
def clampedQuartic (y : ℝ) : ℂ :=
  (((1 - y ^ 2) ^ 2 : ℝ) : ℂ)

@[simp, grind =]
theorem clampedQuartic_apply (y : ℝ) :
    clampedQuartic y = (((1 - y ^ 2) ^ 2 : ℝ) : ℂ) := rfl

theorem contDiff_clampedQuartic : ContDiff ℝ ⊤ clampedQuartic :=
  Complex.ofRealCLM.contDiff.comp (((contDiff_const (c := (1 : ℝ))).sub (contDiff_id.pow 2)).pow 2)

private lemma hasDerivAt_clampedQuartic (y : ℝ) :
    HasDerivAt clampedQuartic ((-4 * y * (1 - y ^ 2) : ℝ) : ℂ) y := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (1 : ℝ) - s ^ 2) (0 - 2 * y ^ (2 - 1)) y :=
    (hasDerivAt_const y (1 : ℝ)).fun_sub (hasDerivAt_pow 2 y)
  have h2 : HasDerivAt (fun s : ℝ ↦ ((1 : ℝ) - s ^ 2) ^ 2)
      (2 * (1 - y ^ 2) ^ (2 - 1) * (0 - 2 * y ^ (2 - 1))) y :=
    h1.fun_pow 2
  have h0 : HasDerivAt (fun s : ℝ ↦ ((1 - s ^ 2) ^ 2 : ℝ)) (-4 * y * (1 - y ^ 2)) y := by
    convert h2 using 1; ring
  exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y h0

theorem deriv_clampedQuartic (y : ℝ) :
    deriv clampedQuartic y = ((-4 * y * (1 - y ^ 2) : ℝ) : ℂ) :=
  (hasDerivAt_clampedQuartic y).deriv

theorem isInH3ZeroInterval_clampedQuartic :
    TauCeti.PDE.ChannelStokes.IsInH3ZeroInterval clampedQuartic := by
  have h3 : TauCeti.PDE.ChannelStokes.IsInH3Interval clampedQuartic :=
    TauCeti.PDE.ChannelStokes.isInH3Interval_of_contDiff
      (contDiff_clampedQuartic.of_le (by simp))
  have hdw : ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      derivWithin clampedQuartic (Set.Icc (-1 : ℝ) 1) y = ((-4 * y * (1 - y ^ 2) : ℝ) : ℂ) :=
    fun y hy ↦ (hasDerivAt_clampedQuartic y).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc (by norm_num) y hy)
  refine ⟨h3, h3.isInH2Interval, by simp [clampedQuartic], by simp [clampedQuartic], ?_, ?_⟩
  · rw [hdw (-1) (Set.left_mem_Icc.2 (by norm_num))]; norm_num
  · rw [hdw 1 (Set.right_mem_Icc.2 (by norm_num))]; norm_num

theorem isInH2Interval_one_sub_sq :
    TauCeti.PDE.ChannelStokes.IsInH2Interval (fun y : ℝ ↦ ((1 - y ^ 2 : ℝ) : ℂ)) :=
  TauCeti.PDE.ChannelStokes.isInH2Interval_of_contDiff
    (Complex.ofRealCLM.contDiff.comp
      ((contDiff_const (c := (1 : ℝ))).sub (contDiff_id.pow 2)))

/-- Square-integrability of the repaired `(0, 1)` Orr–Sommerfeld forcing expression on `(-1, 1)`
evaluated at `clampedQuartic`. -/
lemma erratum_osSqA_l2_repaired (Re c : ℝ) :
    TauCeti.IsInL2Interval (-1) 1 fun y ↦
      ((1 / Re : ℝ) : ℂ) * modeBiharmonic (0, 1) clampedQuartic y -
        Complex.I * (0 : ℂ) * ((TauCeti.PDE.poiseuilleProfile y - c : ℝ) : ℂ) *
          modeLaplacian (0, 1) clampedQuartic y +
        Complex.I * (0 : ℂ) * ((-2 : ℝ) : ℂ) * clampedQuartic y := by
  refine TauCeti.isInL2Interval_of_continuousOn ?_
  have hc4 : Continuous (deriv (deriv (deriv (deriv clampedQuartic)))) := by
    have hcd : ContDiff ℝ 4 clampedQuartic := contDiff_clampedQuartic.of_le (by simp)
    exact ((((hcd.deriv' (n := 3)).deriv' (n := 2)).deriv' (n := 1)).deriv'
      (n := 0)).continuous
  have hc2 : Continuous (deriv (deriv clampedQuartic)) :=
    (((contDiff_clampedQuartic.of_le (by simp : (2 : ℕ∞ω) ≤ ⊤)).deriv'
      (n := 1)).deriv' (n := 0)).continuous
  have hc0 : Continuous clampedQuartic := contDiff_clampedQuartic.continuous
  have hdlap : deriv (deriv (modeLaplacian (0, 1) clampedQuartic)) =
      fun y ↦ deriv (deriv (deriv (deriv clampedQuartic))) y -
        (((0 : ℝ) ^ 2 + (1 : ℝ) ^ 2 : ℝ) : ℂ) * deriv (deriv clampedQuartic) y := funext fun y ↦ by
    have hml : modeLaplacian (0, 1) clampedQuartic =
        fun s ↦ deriv (deriv clampedQuartic) s -
          (((0 : ℝ) ^ 2 + (1 : ℝ) ^ 2 : ℝ) : ℂ) * clampedQuartic s := rfl
    have hc3 : ContDiff ℝ 2 (deriv (deriv clampedQuartic)) :=
      ((contDiff_clampedQuartic.of_le (by simp : (4 : ℕ∞ω) ≤ ⊤)).deriv'
        (n := 3)).deriv' (n := 2)
    have hcd0 : ContDiff ℝ 2 clampedQuartic := contDiff_clampedQuartic.of_le (by simp)
    have h1 : deriv (fun s ↦ deriv (deriv clampedQuartic) s -
        (((0 : ℝ) ^ 2 + (1 : ℝ) ^ 2 : ℝ) : ℂ) * clampedQuartic s) =
        fun s ↦ deriv (deriv (deriv clampedQuartic)) s -
          (((0 : ℝ) ^ 2 + (1 : ℝ) ^ 2 : ℝ) : ℂ) * deriv clampedQuartic s := funext fun s ↦ by
      rw [deriv_fun_sub (hc3.differentiable (by norm_num) s)
          ((hcd0.differentiable (by norm_num) s).const_mul _),
        deriv_const_mul _ (hcd0.differentiable (by norm_num) s)]
    rw [hml, h1]
    have hc3' : DifferentiableAt ℝ (deriv (deriv (deriv clampedQuartic))) y :=
      (hc3.deriv' (n := 1)).differentiable one_ne_zero y
    have hc1' : DifferentiableAt ℝ (deriv clampedQuartic) y :=
      (hcd0.deriv' (n := 1)).differentiable one_ne_zero y
    rw [deriv_fun_sub hc3' (hc1'.const_mul _), deriv_const_mul _ hc1']
  have hmb : Continuous (modeBiharmonic (0, 1) clampedQuartic) := by
    have heq : modeBiharmonic (0, 1) clampedQuartic =
        fun y ↦ deriv (deriv (modeLaplacian (0, 1) clampedQuartic)) y -
          (((0 : ℝ) ^ 2 + (1 : ℝ) ^ 2 : ℝ) : ℂ) * modeLaplacian (0, 1) clampedQuartic y := rfl
    rw [heq, hdlap]
    refine (hc4.sub (continuous_const.mul hc2)).sub (continuous_const.mul ?_)
    exact hc2.sub (continuous_const.mul hc0)
  have hzero : (fun y ↦ ((1 / Re : ℝ) : ℂ) * modeBiharmonic (0, 1) clampedQuartic y -
        Complex.I * (0 : ℂ) * ((TauCeti.PDE.poiseuilleProfile y - c : ℝ) : ℂ) *
          modeLaplacian (0, 1) clampedQuartic y +
        Complex.I * (0 : ℂ) * ((-2 : ℝ) : ℂ) * clampedQuartic y) =
      fun y ↦ ((1 / Re : ℝ) : ℂ) * modeBiharmonic (0, 1) clampedQuartic y := funext fun y ↦ by
    ring
  rw [hzero]
  exact (continuous_const.mul hmb).continuousOn

/-- Square-integrability of the printed `(0, 1)` Orr–Sommerfeld expression on `(-1, 1)` evaluated at
`clampedQuartic`. -/
lemma erratum_osSqA_l2_printed (Re c : ℝ) :
    TauCeti.IsInL2Interval (-1) 1 fun y ↦
      ((1 / Re : ℝ) : ℂ) * modeBiharmonic (0, 1) clampedQuartic y -
        Complex.I * (0 : ℂ) * ((TauCeti.PDE.poiseuilleProfile y - c : ℝ) : ℂ) *
          modeLaplacian (0, 1) clampedQuartic y +
        Complex.I * ((-2 : ℝ) : ℂ) * clampedQuartic y := by
  have h := (erratum_osSqA_l2_repaired Re c).add
    ((TauCeti.isInL2Interval_of_continuousOn
      contDiff_clampedQuartic.continuous.continuousOn).const_smul
      (Complex.I * ((-2 : ℝ) : ℂ)))
  convert h using 1
  ext y
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Square-integrability of the printed `B_k` forcing expression evaluated at `modeGrad (1, 2)` of
`y ↦ 1 - y^2`. -/
lemma erratum_osSqB_l2_printed :
    TauCeti.IsInL2Interval (-1) 1 fun y ↦
      -Complex.I * ((1 : ℝ) : ℂ) * deriv (fun s ↦ modeGrad (1, 2)
          (fun t ↦ ((1 - t ^ 2 : ℝ) : ℂ)) s 0) y -
        (((1 : ℝ) ^ 2 + (2 : ℝ) ^ 2 : ℝ) : ℂ) *
          modeGrad (1, 2) (fun t ↦ ((1 - t ^ 2 : ℝ) : ℂ)) y 1 -
        Complex.I * ((1 : ℝ) : ℂ) * deriv (fun s ↦ modeGrad (1, 2)
          (fun t ↦ ((1 - t ^ 2 : ℝ) : ℂ)) s 2) y := by
  let φ : ℝ → ℂ := fun t ↦ ((1 - t ^ 2 : ℝ) : ℂ)
  have hdφ : ∀ t : ℝ, deriv φ t = ((-2 * t : ℝ) : ℂ) := fun t ↦ by
    have h0 : HasDerivAt (fun s : ℝ ↦ (1 : ℝ) - s ^ 2) (-2 * t) t := by
      convert (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_pow 2 t) using 1; ring
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h0).deriv
  have heq : (fun y ↦
      -Complex.I * ((1 : ℝ) : ℂ) * deriv (fun s ↦ modeGrad (1, 2) φ s 0) y -
        (((1 : ℝ) ^ 2 + (2 : ℝ) ^ 2 : ℝ) : ℂ) * modeGrad (1, 2) φ y 1 -
        Complex.I * ((1 : ℝ) : ℂ) * deriv (fun s ↦ modeGrad (1, 2) φ s 2) y) =
      fun y ↦ ((4 * y : ℝ) : ℂ) := funext fun y ↦ by
    simp only [modeGrad, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, deriv_const_mul_field', hdφ]
    push_cast; ring_nf; rw [Complex.I_sq]; ring
  rw [heq]
  exact TauCeti.isInL2Interval_of_continuousOn
    (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).continuousOn

/-- **Erratum 1 for Eq. `(A1)` (`\label{eq.NSveta}`, lines 1993 & 2442)**:
Because `A_{11}` omits `k_x` in `+i Δ⁻¹ U''`, at `k = (0, 1)` for Poiseuille flow
`U(y) = 1 - y^2` (`U'' = -2`) and `v₀(y) = (1 - y^2)^2 ∈ H³₀`, the printed `A_{11}` fails to match
the streamwise-constant Orr–Sommerfeld operator `A_{11}^{\text{rep}} v₀ = (1/Re) Δ⁻¹ Δ² v₀`:
their difference `Δ⁻¹ (-2 i v₀)` is nonzero on `[-1, 1]`. -/
theorem erratum_osSqAPrinted_fails_kx0_decoupling (Re : ℝ) (c : ℝ) :
    ¬ Set.EqOn
      (osSqAPrinted11 Re TauCeti.PDE.poiseuilleProfile (fun _ ↦ -2) c (0, 1) clampedQuartic
        (erratum_osSqA_l2_printed Re c))
      (osSqARepaired11 Re TauCeti.PDE.poiseuilleProfile (fun _ ↦ -2) c (0, 1) clampedQuartic
        (erratum_osSqA_l2_repaired Re c))
      (Set.Icc (-1 : ℝ) 1) := by
  let h1 := erratum_osSqA_l2_repaired Re c
  let h2 := erratum_osSqA_l2_printed Re c
  intro heq
  let uP := osSqAPrinted11 Re TauCeti.PDE.poiseuilleProfile (fun _ ↦ -2) c (0, 1)
    clampedQuartic h2
  let uR := osSqARepaired11 Re TauCeti.PDE.poiseuilleProfile (fun _ ↦ -2) c (0, 1)
    clampedQuartic h1
  have hu_eq : ∀ y ∈ Set.Ioo (-1 : ℝ) 1, uP y = uR y := fun y hy ↦ heq (Ioo_subset_Icc_self hy)
  have hd2_eq : ∀ y ∈ Set.Ioo (-1 : ℝ) 1, deriv (deriv uP) y = deriv (deriv uR) y := by
    intro y hy
    have hd1 : deriv uP =ᶠ[𝓝 y] deriv uR :=
      Filter.eventually_of_mem (Ioo_mem_nhds hy.1 hy.2) fun t ht ↦
        (show uP =ᶠ[𝓝 t] uR from
          Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun r hr ↦ hu_eq r hr).deriv_eq
    exact hd1.deriv_eq
  have hae_diff : (fun y ↦ Complex.I * ((-2 : ℝ) : ℂ) * clampedQuartic y) =ᵐ[
      volume.restrict (Set.Ioo (-1 : ℝ) 1)] 0 := by
    have hP := dirichletLapInv_ae_eq (0, 1) _ h2
    have hR := dirichletLapInv_ae_eq (0, 1) _ h1
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 hP,
      (ae_restrict_iff' measurableSet_Ioo).1 hR] with y hyP hyR hyO
    have he1 : deriv (deriv uP) y - (((0 : ℝ) ^ 2 + (1 : ℝ) ^ 2 : ℝ) : ℂ) * uP y = _ := hyP hyO
    have he2 : deriv (deriv uR) y - (((0 : ℝ) ^ 2 + (1 : ℝ) ^ 2 : ℝ) : ℂ) * uR y = _ := hyR hyO
    rw [hu_eq y hyO, hd2_eq y hyO] at he1
    have hs := he1.symm.trans he2
    simp only [mul_zero, zero_mul, sub_zero, add_zero] at hs
    change Complex.I * ((-2 : ℝ) : ℂ) * clampedQuartic y = (0 : ℝ → ℂ) y
    simpa only [Pi.zero_apply] using (by linear_combination hs :
      Complex.I * ((-2 : ℝ) : ℂ) * clampedQuartic y = 0)
  have h0 : Complex.I * ((-2 : ℝ) : ℂ) * clampedQuartic 0 = 0 :=
    ae_zero_eq_zero_of_continuousOn
      ((continuous_const.mul (contDiff_clampedQuartic.continuous)).continuousOn) hae_diff
      ⟨by norm_num, by norm_num⟩
  simp [clampedQuartic, Complex.I_ne_zero] at h0

/-- **Erratum 2 for Eq. `(A1)` (`\label{eq.NSveta}`, line 2002)**:
Because entry `(1,3)` of `B_k` is written as `-i k_x Δ⁻¹ ∂_y` rather than `-i k_z Δ⁻¹ ∂_y`,
at `k = (1, 2)` and pressure `φ(y) = 1 - y^2 ∈ H²(-1, 1)`, the printed `B_k` fails to annihilate
`∇_k φ`. -/
theorem erratum_osSqBPrinted_fails_pressure_annihilation :
    ¬ Set.EqOn
      (osSqBPrinted1 (1, 2) (modeGrad (1, 2) (fun t ↦ ((1 - t ^ 2 : ℝ) : ℂ)))
        erratum_osSqB_l2_printed)
      0 (Set.Icc (-1 : ℝ) 1) := by
  let hd := erratum_osSqB_l2_printed
  intro heq
  let φ : ℝ → ℂ := fun t ↦ ((1 - t ^ 2 : ℝ) : ℂ)
  let uB := osSqBPrinted1 (1, 2) (modeGrad (1, 2) φ) hd
  have hu_eq : ∀ y ∈ Set.Ioo (-1 : ℝ) 1, uB y = 0 := fun y hy ↦ heq (Ioo_subset_Icc_self hy)
  have hd2_eq : ∀ y ∈ Set.Ioo (-1 : ℝ) 1, deriv (deriv uB) y = 0 := by
    intro y hy
    have hd1 : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, deriv uB t = 0 := fun t ht ↦ by
      have hloc : uB =ᶠ[𝓝 t] (0 : ℝ → ℂ) :=
        Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun r hr ↦ hu_eq r hr
      simpa using hloc.deriv_eq
    have hloc2 : deriv uB =ᶠ[𝓝 y] (0 : ℝ → ℂ) :=
      Filter.eventually_of_mem (Ioo_mem_nhds hy.1 hy.2) fun t ht ↦ hd1 t ht
    simpa using hloc2.deriv_eq
  have hdφ : ∀ t : ℝ, deriv φ t = ((-2 * t : ℝ) : ℂ) := fun t ↦ by
    have h0 : HasDerivAt (fun s : ℝ ↦ (1 : ℝ) - s ^ 2) (-2 * t) t := by
      convert (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_pow 2 t) using 1; ring
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h0).deriv
  have hrhs_eq : ∀ y : ℝ,
      (-Complex.I * ((1 : ℝ) : ℂ) * deriv (fun s ↦ modeGrad (1, 2) φ s 0) y -
        (((1 : ℝ) ^ 2 + (2 : ℝ) ^ 2 : ℝ) : ℂ) * modeGrad (1, 2) φ y 1 -
        Complex.I * ((1 : ℝ) : ℂ) * deriv (fun s ↦ modeGrad (1, 2) φ s 2) y) =
      ((4 * y : ℝ) : ℂ) := fun y ↦ by
    simp only [modeGrad, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, deriv_const_mul_field', hdφ]
    push_cast; ring_nf; rw [Complex.I_sq]; ring
  have hae : (fun y ↦ ((4 * y : ℝ) : ℂ)) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)] 0 := by
    have hB := dirichletLapInv_ae_eq (1, 2) _ hd
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 hB] with y hyB hyO
    have he : deriv (deriv uB) y - (((1 : ℝ) ^ 2 + (2 : ℝ) ^ 2 : ℝ) : ℂ) * uB y = _ := hyB hyO
    rw [hu_eq y hyO, hd2_eq y hyO, mul_zero, sub_self, hrhs_eq y] at he
    simpa only [Pi.zero_apply] using he.symm
  have hhalf : ((4 * (1 / 2 : ℝ) : ℝ) : ℂ) = 0 :=
    ae_zero_eq_zero_of_continuousOn
      ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).continuousOn)
      hae ⟨by norm_num, by norm_num⟩
  norm_num at hhalf

/-- **Erratum 3a for Eq. `(A1)` (`\label{eq.NSveta}`, line 2012)**:
Because entry `(1,1)` of `C_k` is written as `-i k_x ∂_y` rather than `+i k_x ∂_y`,
for `k = (1, 1)`, `v₀(y) = (1 - y^2)^2 ∈ H³₀`, `η = 0`, the reconstructed field
`osSqCPrinted (1, 1) v₀ 0` fails to be divergence-free at `y = 1 / 2`: `modeDiv = -3 / 2 ≠ 0`. -/
theorem erratum_osSqCPrinted_fails_divergence :
    modeDiv (1, 1) (osSqCPrinted (1, 1) clampedQuartic 0) (1 / 2) ≠ 0 := by
  have hkC : (((1 : ℝ) ^ 2 + (1 : ℝ) ^ 2 : ℝ) : ℂ) = 2 := by norm_num
  have hdc : deriv clampedQuartic (1 / 2) = ((-3 / 2 : ℝ) : ℂ) := by
    rw [deriv_clampedQuartic]; norm_num
  rw [modeDiv, show (fun s ↦ osSqCPrinted (1, 1) clampedQuartic 0 s 1) = clampedQuartic from rfl]
  simp only [osSqCPrinted, Pi.zero_apply, mul_zero, sub_zero, add_zero, Matrix.cons_val_zero,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Complex.ofReal_one, mul_one,
    hdc]
  rw [hkC]
  have hcalc : Complex.I * (-Complex.I * ((-3 / 2 : ℝ) : ℂ) / 2) + ((-3 / 2 : ℝ) : ℂ) +
      Complex.I * (Complex.I * ((-3 / 2 : ℝ) : ℂ) / 2) = ((-3 / 2 : ℝ) : ℂ) := by
    ring_nf
  rw [hcalc]
  norm_num

/-- **Erratum 3b for Eq. `(A1)` (`\label{eq.NSveta}`, line 2012)**:
With the same printed sign `-i k_x ∂_y`, `modeVorticity (1, 1) (osSqCPrinted (1, 1) v₀ 0) (1 / 2)
= -3 / 2 ≠ 0`, failing to recover `η = 0`. -/
theorem erratum_osSqCPrinted_fails_vorticity :
    modeVorticity (1, 1) (osSqCPrinted (1, 1) clampedQuartic 0) (1 / 2) ≠ 0 := by
  have hkC : (((1 : ℝ) ^ 2 + (1 : ℝ) ^ 2 : ℝ) : ℂ) = 2 := by norm_num
  have hdc : deriv clampedQuartic (1 / 2) = ((-3 / 2 : ℝ) : ℂ) := by
    rw [deriv_clampedQuartic]; norm_num
  rw [modeVorticity, osSqCPrinted]
  simp only [Pi.zero_apply, mul_zero, sub_zero, add_zero, Matrix.cons_val_zero,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Complex.ofReal_one, mul_one,
    hdc]
  rw [hkC]
  have hcalc : Complex.I * (-Complex.I * ((-3 / 2 : ℝ) : ℂ) / 2) -
      Complex.I * (Complex.I * ((-3 / 2 : ℝ) : ℂ) / 2) = ((-3 / 2 : ℝ) : ℂ) := by
    ring_nf; rw [Complex.I_sq]; ring
  rw [hcalc]
  norm_num

end OrrSommerfeldSquire

end Papers.arxiv_2602_09137

end
