module

/- Source paper attribution (adapted work):
   Adapted from: A. I. Komech, E. A. Kopylova, "On single-frequency asymptotics
   for the Maxwell-Bloch equations: pure states", arXiv:2603.17888 (2026-03-30),
   https://arxiv.org/abs/2603.17888v5. Copyright (c) 2026 A. I. Komech and
   E. A. Kopylova, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/, legal code:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties. Modifications: AI-generated Lean 4 formalization adapted from
   the preprint; no endorsement by the original authors is implied.
-/

public import PaperLib.Analysis.ODE.NonautonomousFlow
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Complex.Wirtinger.Basic
public import TauCeti.Analysis.Normed.Module.Ball.Retraction

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric

/-!
# Maxwell--Bloch Equations: Model, Symmetries, Hamiltonian Structure, and Global Well-Posedness

Formalization of the damped driven Maxwell--Bloch system for pure states, parameter space,
quasiperiodic pumping, genuine phase space $\mathbb{R}^2 \times S^3$, complex Maxwell amplitude,
charge conservation, Hamiltonian structure, Lyapunov a priori bounds, and global well-posedness.

## Main declarations

- **Parameters**: `MBEParams`, `MBEParams.ω`, `MBEParams.vka`, `MBEParams.b`, `MBEParams.vkaTilde`,
  `MBEParams.r`, `MBEParams.γ₁`, `MBEParams.vka₁`, `MBEParams.b₁`, `MBEParams.withRatio`,
  `unitResonantParams`, `rubyScaleParams`.
- **Pumping**: `rawQuasiperiodicEval`, `QuasiperiodicPumping`, `QuasiperiodicPumping.eval`,
  `QuasiperiodicPumping.continuous_eval`, `QuasiperiodicPumping.bounded_eval`, `twoTonePumping`.
- **Phase space & ODE**: `AmbientState`, `PhasePoint`, `PhasePoint.toAmbient`, `PhasePoint.A`,
  `PhasePoint.B`, `PhasePoint.C₁`, `PhasePoint.C₂`, `PhasePoint.normSq_C_eq_one`,
  `PhasePoint.dist`, `unitGroundState`, `current`, `coupling`, `mbeField`, `IsMBESolutionOn`,
  `IsMBESolution`, `maxwellComplex`, `hasDerivWithinAt_maxwellComplex_of_isMBESolutionOn`,
  `hasDerivWithinAt_normSq_C_of_isMBESolutionOn`, `normSq_C_eq_of_isMBESolution`.
- **Hamiltonian**: `mbeHamiltonian`, `mbe_eq_hamilton_equations`.
- **Lyapunov & well-posedness**: `maxwellEnergy`, `lyapunovV`, `exists_lyapunov_constants`,
  `apriori_AB_bound_uniform`, `exists_uniform_apriori_bound`, `apriori_AB_bound_fixed`, `mbeSol`,
  `mbePhaseSol`, `isMBESolution_mbeSol`, `existsUnique_mbeSolution`.

## Source correspondence

- `\label{HMB2}`, `\label{JOm}`: `mbeField`, `current`, `coupling`, `IsMBESolutionOn`.
- `\label{qpp}`: `QuasiperiodicPumping`, `QuasiperiodicPumping.eval`, `rawQuasiperiodicEval`.
- `\label{Blcc}`: `PhasePoint`, `PhasePoint.normSq_C_eq_one`, `normSq_C_eq_of_isMBESolution`.
- `\label{Max}`: `maxwellComplex`, `hasDerivWithinAt_maxwellComplex_of_isMBESolutionOn`.
- `\label{apri}`--`\label{apr2}`: `maxwellEnergy`, `lyapunovV`, `exists_lyapunov_constants`,
  `apriori_AB_bound_uniform`, `exists_uniform_apriori_bound`, `mbeSol`, `existsUnique_mbeSolution`.
- `\label{sMB}`, `\label{Hc33}`: `mbeHamiltonian`, `mbe_eq_hamilton_equations`.

## Formalization Notes

- In `\label{qpp}` of `arXiv:2603.17888`, pumping frequencies only require $\Omega_k \ne \Omega$,
  omitting $\Omega_k \ne -\Omega$; a mode $\Omega_k = -\Omega$ contributes
  $\overline{\mathbf{A}^e_k}$ to $2 \langle A^e(t) e^{i\Omega t} \rangle$ in `\label{Apav}`.
  `QuasiperiodicPumping` enforces `freqs k ≠ Ω ∧ freqs k ≠ -Ω`, while `rawQuasiperiodicEval`
  retains the unrestricted formula.
- In `\label{Vder2}`--`\label{Vder3}`, $|j(t)| \le \varkappa = p\omega$ assumes $p > 0$; for
  general $p \in \mathbb{R}$, $|j(t)| \le |p|\omega$ yields $j(t)^2 \le p^2 \omega^2$.
-/

@[expose] public section

open Filter Metric Real Set Topology
open scoped ComplexConjugate NNReal

namespace Papers.arxiv_2603_17888

/-! ### 1. Physical Parameters -/

/-- Physical parameters of the damped driven Maxwell--Bloch system in Heaviside--Lorentz units. -/
@[ext]
structure MBEParams where
  /-- Cavity resonance frequency `Ω > 0`. -/
  Ω : ℝ
  /-- Lower molecular level `ω₁`. -/
  ω₁ : ℝ
  /-- Upper molecular level `ω₂ > ω₁`. -/
  ω₂ : ℝ
  /-- Cavity dissipation `γ > 0`. -/
  γ : ℝ
  /-- Speed of light `c > 0`. -/
  c : ℝ
  /-- Reduced Planck constant `hbar > 0`. -/
  hbar : ℝ
  /-- Molecular dipole parameter `p ∈ ℝ`. -/
  p : ℝ
  /-- Positivity `0 < Ω`. -/
  hΩ : 0 < Ω
  /-- Ordering `ω₁ < ω₂`. -/
  hω : ω₁ < ω₂
  /-- Positivity `0 < γ`. -/
  hγ : 0 < γ
  /-- Positivity `0 < c`. -/
  hc : 0 < c
  /-- Positivity `0 < hbar`. -/
  hhbar : 0 < hbar

namespace MBEParams

/-- Molecular transition frequency `ω = ω₂ - ω₁`. -/
noncomputable def ω (P : MBEParams) : ℝ := P.ω₂ - P.ω₁
lemma ω_def (P : MBEParams) : P.ω = P.ω₂ - P.ω₁ := rfl
/-- Positivity of `P.ω`. -/
theorem ω_pos (P : MBEParams) : 0 < P.ω := sub_pos.mpr P.hω
/-- Interaction coupling constant `ϰ = p * ω`. -/
noncomputable def vka (P : MBEParams) : ℝ := P.p * P.ω
lemma vka_def (P : MBEParams) : P.vka = P.p * P.ω := rfl
/-- Bloch coupling coefficient `b = ϰ / (c * hbar)`. -/
noncomputable def b (P : MBEParams) : ℝ := P.vka / (P.c * P.hbar)
lemma b_def (P : MBEParams) : P.b = P.vka / (P.c * P.hbar) := rfl
/-- Rescaled Maxwell coupling `ϰ̃ = 2 * c * ϰ / Ω`. -/
noncomputable def vkaTilde (P : MBEParams) : ℝ := 2 * P.c * P.vka / P.Ω
lemma vkaTilde_def (P : MBEParams) : P.vkaTilde = 2 * P.c * P.vka / P.Ω := rfl
/-- Dipole-to-dissipation ratio `r = p / γ`. -/
noncomputable def r (P : MBEParams) : ℝ := P.p / P.γ
lemma r_def (P : MBEParams) : P.r = P.p / P.γ := rfl
/-- Normalized dissipation parameter `γ₁ = γ / p`. -/
noncomputable def γ₁ (P : MBEParams) : ℝ := P.γ / P.p
lemma γ₁_def (P : MBEParams) : P.γ₁ = P.γ / P.p := rfl
/-- Normalized Maxwell coupling `ϰ₁ = 2 * c * ω / Ω`. -/
noncomputable def vka₁ (P : MBEParams) : ℝ := 2 * P.c * P.ω / P.Ω
lemma vka₁_def (P : MBEParams) : P.vka₁ = 2 * P.c * P.ω / P.Ω := rfl
/-- Positivity of `P.vka₁`. -/
theorem vka₁_pos (P : MBEParams) : 0 < P.vka₁ :=
  div_pos (mul_pos (mul_pos zero_lt_two P.hc) P.ω_pos) P.hΩ
/-- Normalized Bloch coupling `b₁ = ω / (c * hbar)`. -/
noncomputable def b₁ (P : MBEParams) : ℝ := P.ω / (P.c * P.hbar)
lemma b₁_def (P : MBEParams) : P.b₁ = P.ω / (P.c * P.hbar) := rfl
/-- Positivity of `P.b₁`. -/
theorem b₁_pos (P : MBEParams) : 0 < P.b₁ := div_pos P.ω_pos (mul_pos P.hc P.hhbar)

section WithRatio
variable (P : MBEParams) {p' r' : ℝ} (hp' : 0 < p') (hr' : 0 < r')
/-- Re-parameterize `P` with dipole `p'` and fixed ratio `r' = p' / γ'`, so `γ' = p' / r'`. -/
noncomputable def withRatio (P : MBEParams) (p' r' : ℝ) (hp' : 0 < p') (hr' : 0 < r') :
    MBEParams where
  Ω := P.Ω; ω₁ := P.ω₁; ω₂ := P.ω₂; γ := p' / r'; c := P.c; hbar := P.hbar; p := p'
  hΩ := P.hΩ; hω := P.hω; hγ := div_pos hp' hr'; hc := P.hc; hhbar := P.hhbar
@[simp, grind =] lemma withRatio_Ω : (P.withRatio p' r' hp' hr').Ω = P.Ω := rfl
@[simp, grind =] lemma withRatio_ω₁ : (P.withRatio p' r' hp' hr').ω₁ = P.ω₁ := rfl
@[simp, grind =] lemma withRatio_ω₂ : (P.withRatio p' r' hp' hr').ω₂ = P.ω₂ := rfl
@[simp, grind =] lemma withRatio_γ : (P.withRatio p' r' hp' hr').γ = p' / r' := rfl
@[simp, grind =] lemma withRatio_c : (P.withRatio p' r' hp' hr').c = P.c := rfl
@[simp, grind =] lemma withRatio_hbar : (P.withRatio p' r' hp' hr').hbar = P.hbar := rfl
@[simp, grind =] lemma withRatio_p : (P.withRatio p' r' hp' hr').p = p' := rfl
@[simp, grind =] lemma withRatio_ω : (P.withRatio p' r' hp' hr').ω = P.ω := rfl
@[simp, grind =] lemma withRatio_r : (P.withRatio p' r' hp' hr').r = r' := by
  rw [r_def, withRatio_p, withRatio_γ]; field_simp [hp'.ne']
@[simp, grind =] lemma withRatio_γ₁ : (P.withRatio p' r' hp' hr').γ₁ = 1 / r' := by
  rw [γ₁_def, withRatio_γ, withRatio_p]; field_simp [hp'.ne']
@[simp, grind =] lemma withRatio_vka₁ : (P.withRatio p' r' hp' hr').vka₁ = P.vka₁ := rfl
@[simp, grind =] lemma withRatio_b₁ : (P.withRatio p' r' hp' hr').b₁ = P.b₁ := rfl
end WithRatio

end MBEParams

/-- Concrete unit-scale resonant Maxwell--Bloch parameters (`Ω = ω = 1`, `r = 1`). -/
noncomputable def unitResonantParams : MBEParams where
  Ω := 1; ω₁ := 0; ω₂ := 1; γ := 1; c := 1; hbar := 1; p := 1
  hΩ := one_pos; hω := zero_lt_one; hγ := one_pos; hc := one_pos; hhbar := one_pos
lemma unitResonantParams_def : unitResonantParams =
    { Ω := 1, ω₁ := 0, ω₂ := 1, γ := 1, c := 1, hbar := 1, p := 1,
      hΩ := one_pos, hω := zero_lt_one, hγ := one_pos, hc := one_pos, hhbar := one_pos } := rfl

/-- Concrete ruby-scale Maxwell--Bloch parameters (`γ = 10⁻¹⁴`, `p = 10⁻¹⁸`, `Ω = ω = 1`). -/
noncomputable def rubyScaleParams : MBEParams where
  Ω := 1; ω₁ := 1; ω₂ := 2; γ := 1 / 10 ^ 14; c := 1; hbar := 1; p := 1 / 10 ^ 18
  hΩ := one_pos; hω := one_lt_two; hγ := (by positivity); hc := one_pos; hhbar := one_pos

/-! ### 2. Quasiperiodic Pumping -/

/-- Unrestricted quasiperiodic external field evaluation retained without `freqs k ≠ -Ω`. -/
noncomputable def rawQuasiperiodicEval (Ω : ℝ) {N : ℕ} (Ae : ℂ) (amps : Fin N → ℂ)
    (freqs : Fin N → ℝ) (t : ℝ) : ℝ :=
  (Ae * Complex.exp (-Complex.I * (Ω : ℂ) * (t : ℂ)) +
    ∑ k, amps k * Complex.exp (-Complex.I * (freqs k : ℂ) * (t : ℂ))).re
lemma rawQuasiperiodicEval_def (Ω : ℝ) {N : ℕ} (Ae : ℂ) (amps : Fin N → ℂ)
    (freqs : Fin N → ℝ) (t : ℝ) :
    rawQuasiperiodicEval Ω Ae amps freqs t =
      (Ae * Complex.exp (-Complex.I * (Ω : ℂ) * (t : ℂ)) +
        ∑ k, amps k * Complex.exp (-Complex.I * (freqs k : ℂ) * (t : ℂ))).re := rfl

/-- Quasiperiodic pumping with resonant mode `Ω` and non-resonant modes `freqs k ≠ ±Ω`. -/
structure QuasiperiodicPumping (Ω : ℝ) where
  /-- Number of non-resonant harmonics. -/
  numFreqs : ℕ
  /-- Complex amplitude `A^e` of the resonant frequency `Ω`. -/
  resAmp : ℂ
  /-- Complex amplitudes of the non-resonant harmonics. -/
  amps : Fin numFreqs → ℂ
  /-- Frequencies of the non-resonant harmonics. -/
  freqs : Fin numFreqs → ℝ
  /-- Non-resonance condition `Ω_k ≠ Ω` and `Ω_k ≠ -Ω`. -/
  hfreqs : ∀ k, freqs k ≠ Ω ∧ freqs k ≠ -Ω

namespace QuasiperiodicPumping

/-- Real-valued time-dependent pumping amplitude `A^e(t)` associated with `P`. -/
noncomputable def eval {Ω : ℝ} (P : QuasiperiodicPumping Ω) (t : ℝ) : ℝ :=
  (P.resAmp * Complex.exp (-Complex.I * (Ω : ℂ) * (t : ℂ)) +
    ∑ k, P.amps k * Complex.exp (-Complex.I * (P.freqs k : ℂ) * (t : ℂ))).re
lemma eval_def {Ω : ℝ} (P : QuasiperiodicPumping Ω) (t : ℝ) :
    P.eval t = (P.resAmp * Complex.exp (-Complex.I * (Ω : ℂ) * (t : ℂ)) +
      ∑ k, P.amps k * Complex.exp (-Complex.I * (P.freqs k : ℂ) * (t : ℂ))).re := rfl
lemma eval_eq_rawQuasiperiodicEval {Ω : ℝ} (P : QuasiperiodicPumping Ω) (t : ℝ) :
    P.eval t = rawQuasiperiodicEval Ω P.resAmp P.amps P.freqs t := rfl

/-- Continuity of `P.eval` on `ℝ`. -/
theorem continuous_eval {Ω : ℝ} (P : QuasiperiodicPumping Ω) : Continuous P.eval := by
  unfold eval; fun_prop

/-- Explicit uniform bound `|P.eval t| ≤ ‖P.resAmp‖ + ∑ k, ‖P.amps k‖`. -/
theorem abs_eval_le {Ω : ℝ} (P : QuasiperiodicPumping Ω) (t : ℝ) :
    |P.eval t| ≤ ‖P.resAmp‖ + ∑ k, ‖P.amps k‖ := by
  have hunit (r : ℝ) : ‖Complex.exp (-Complex.I * (r : ℂ) * (t : ℂ))‖ = 1 := by
    rw [show -Complex.I * (r : ℂ) * (t : ℂ) = ((-(r * t) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [eval_def]
  calc _ ≤ ‖P.resAmp * Complex.exp (-Complex.I * (Ω : ℂ) * (t : ℂ)) +
          ∑ k, P.amps k * Complex.exp (-Complex.I * (P.freqs k : ℂ) * (t : ℂ))‖ :=
        Complex.abs_re_le_norm _
    _ ≤ ‖P.resAmp‖ * 1 + ∑ k, ‖P.amps k * Complex.exp (-Complex.I * (P.freqs k : ℂ) * (t : ℂ))‖ :=
        (norm_add_le _ _).trans (add_le_add (by rw [norm_mul, hunit Ω]) (norm_sum_le _ _))
    _ = ‖P.resAmp‖ + ∑ k, ‖P.amps k‖ := by simp only [mul_one, norm_mul, hunit]

/-- Uniform boundedness of `P.eval` on `ℝ`. -/
theorem bounded_eval {Ω : ℝ} (P : QuasiperiodicPumping Ω) : ∃ M ≥ 0, ∀ t, |P.eval t| ≤ M :=
  ⟨‖P.resAmp‖ + ∑ k, ‖P.amps k‖, by positivity, P.abs_eval_le⟩

end QuasiperiodicPumping

/-- Concrete nontrivial quasiperiodic pumping with resonant tone `Ω` and overtones `2Ω, 3Ω`. -/
noncomputable def twoTonePumping (Ω : ℝ) (hΩ : 0 < Ω) : QuasiperiodicPumping Ω where
  numFreqs := 2; resAmp := 1; amps := ![1 / 2, Complex.I / 2]; freqs := ![2 * Ω, 3 * Ω]
  hfreqs k := by fin_cases k <;> constructor <;> simp <;> linarith

/-! ### 3. Phase Space and Maxwell--Bloch Differential System -/

/-- Ambient Euclidean state space `ℝ × ℝ × ℂ × ℂ` carrying `(A, B, C₁, C₂)`. -/
abbrev AmbientState := ℝ × ℝ × ℂ × ℂ
/-- True phase space `ℝ² × S³` of the pure-state Maxwell--Bloch system. -/
abbrev PhasePoint := ℝ × ℝ × Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1

namespace PhasePoint

/-- Embed a phase point `(A, B, C)` into `ℝ × ℝ × ℂ × ℂ`. -/
def toAmbient (X : PhasePoint) : AmbientState := (X.1, X.2.1, X.2.2.1 0, X.2.2.1 1)
/-- Maxwell vector-potential coordinate `A`. -/
def A (X : PhasePoint) : ℝ := X.1
/-- Maxwell conjugate velocity coordinate `B`. -/
def B (X : PhasePoint) : ℝ := X.2.1
/-- First Schrödinger amplitude `C₁`. -/
def C₁ (X : PhasePoint) : ℂ := X.2.2.1 0
/-- Second Schrödinger amplitude `C₂`. -/
def C₂ (X : PhasePoint) : ℂ := X.2.2.1 1
/-- Construct a `PhasePoint` from `(A, B, C₁, C₂)` satisfying `‖C₁‖² + ‖C₂‖² = 1`. -/
noncomputable def ofCoords (A B : ℝ) (C₁ C₂ : ℂ) (hC : ‖C₁‖ ^ 2 + ‖C₂‖ ^ 2 = 1) : PhasePoint :=
  (A, B, ⟨(EuclideanSpace.equiv (Fin 2) ℂ).symm ![C₁, C₂], by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simpa using hC⟩)
/-- Canonical product metric on `PhasePoint = ℝ × ℝ × S³`. -/
noncomputable def dist (X Y : PhasePoint) : ℝ := Dist.dist X Y
lemma dist_def (X Y : PhasePoint) : X.dist Y = Dist.dist X Y := rfl

@[simp, grind =] lemma toAmbient_fst (X : PhasePoint) : X.toAmbient.1 = X.A := rfl
@[simp, grind =] lemma toAmbient_snd_fst (X : PhasePoint) : X.toAmbient.2.1 = X.B := rfl
@[simp, grind =] lemma toAmbient_snd_snd_fst (X : PhasePoint) : X.toAmbient.2.2.1 = X.C₁ := rfl
@[simp, grind =] lemma toAmbient_snd_snd_snd (X : PhasePoint) : X.toAmbient.2.2.2 = X.C₂ := rfl
section Coords
variable {A B : ℝ} {C₁ C₂ : ℂ} (hC : ‖C₁‖ ^ 2 + ‖C₂‖ ^ 2 = 1)
@[simp, grind =] lemma ofCoords_A : (ofCoords A B C₁ C₂ hC).A = A := rfl
@[simp, grind =] lemma ofCoords_B : (ofCoords A B C₁ C₂ hC).B = B := rfl
@[simp, grind =] lemma ofCoords_C₁ : (ofCoords A B C₁ C₂ hC).C₁ = C₁ := rfl
@[simp, grind =] lemma ofCoords_C₂ : (ofCoords A B C₁ C₂ hC).C₂ = C₂ := rfl
@[simp, grind =] lemma ofCoords_toAmbient : (ofCoords A B C₁ C₂ hC).toAmbient = (A, B, C₁, C₂) :=
  rfl
end Coords

/-- Normalization identity `‖X.C₁‖² + ‖X.C₂‖² = 1` on `PhasePoint`. -/
theorem normSq_C_eq_one (X : PhasePoint) : ‖X.C₁‖ ^ 2 + ‖X.C₂‖ ^ 2 = 1 := by
  have hsq : ‖X.2.2.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp X.2.2.2, one_pow]
  rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hsq

/-- Injectivity of the ambient embedding `PhasePoint.toAmbient`. -/
theorem toAmbient_injective : Function.Injective toAmbient := by
  intro X Y hXY
  have hC : X.2.2 = Y.2.2 := Subtype.ext <| by
    ext i; fin_cases i
    · exact congrArg (fun z : AmbientState ↦ z.2.2.1) hXY
    · exact congrArg (fun z : AmbientState ↦ z.2.2.2) hXY
  exact Prod.ext (congrArg (fun z : AmbientState ↦ z.1) hXY)
    (Prod.ext (congrArg (fun z : AmbientState ↦ z.2.1) hXY) hC)

/-- Ambient distance is dominated by the `PhasePoint` product metric. -/
theorem dist_toAmbient_le_dist (X Y : PhasePoint) :
    Dist.dist X.toAmbient Y.toAmbient ≤ X.dist Y := by
  have hcoord (i : Fin 2) : Dist.dist (X.2.2.1 i) (Y.2.2.1 i) ≤ Dist.dist X.2.2 Y.2.2 := by
    rw [Subtype.dist_eq, dist_eq_norm, dist_eq_norm]; exact PiLp.norm_apply_le (X.2.2.1 - Y.2.2.1) i
  rw [dist_def]; simp only [toAmbient, Prod.dist_eq, max_le_iff]
  exact ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
    (hcoord 0).trans ((le_max_right _ _).trans (le_max_right _ _)),
    (hcoord 1).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

end PhasePoint

/-- Concrete phase-space point `(0, 0, (1, 0))` (ground molecular state with zero field). -/
noncomputable def unitGroundState : PhasePoint := PhasePoint.ofCoords 0 0 1 0 (by simp)

/-- Quantum current `j = 2 * ϰ * Im (conj C₁ * C₂)`. -/
noncomputable def current (P : MBEParams) (C₁ C₂ : ℂ) : ℝ :=
  2 * P.vka * (starRingEnd ℂ C₁ * C₂).im
lemma current_def (P : MBEParams) (C₁ C₂ : ℂ) :
    current P C₁ C₂ = 2 * P.vka * (starRingEnd ℂ C₁ * C₂).im := rfl

/-- Pointwise bound `|j| ≤ |P.vka|` whenever `‖C₁‖² + ‖C₂‖² ≤ 1`. -/
theorem abs_current_le (P : MBEParams) {C₁ C₂ : ℂ} (hC : ‖C₁‖ ^ 2 + ‖C₂‖ ^ 2 ≤ 1) :
    |current P C₁ C₂| ≤ |P.vka| := by
  have him : 2 * |(starRingEnd ℂ C₁ * C₂).im| ≤ 1 := by
    have h1 : |(starRingEnd ℂ C₁ * C₂).im| ≤ ‖C₁‖ * ‖C₂‖ :=
      (Complex.abs_im_le_norm _).trans_eq (by rw [norm_mul, Complex.norm_conj])
    nlinarith [sq_nonneg (‖C₁‖ - ‖C₂‖)]
  rw [current_def, show 2 * P.vka * (starRingEnd ℂ C₁ * C₂).im =
      P.vka * (2 * (starRingEnd ℂ C₁ * C₂).im) by ring, abs_mul, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  exact (mul_le_mul_of_nonneg_left him (abs_nonneg _)).trans_eq (mul_one _)

/-- Squared current bound `(current P C₁ C₂)² ≤ P.p² * P.ω²` when `‖C₁‖² + ‖C₂‖² ≤ 1`. -/
theorem current_sq_le (P : MBEParams) {C₁ C₂ : ℂ} (hC : ‖C₁‖ ^ 2 + ‖C₂‖ ^ 2 ≤ 1) :
    (current P C₁ C₂) ^ 2 ≤ P.p ^ 2 * P.ω ^ 2 := by
  have h1 : |current P C₁ C₂| ≤ |P.p * P.ω| := by
    simpa only [MBEParams.vka_def] using abs_current_le P hC
  simpa only [mul_pow] using sq_le_sq.mpr h1

/-- Dipole-field coupling `a(t) = (ϰ / c) * (A + A_ext t)`. -/
noncomputable def coupling (P : MBEParams) (A_ext : ℝ → ℝ) (A t : ℝ) : ℝ :=
  (P.vka / P.c) * (A + A_ext t)
lemma coupling_def (P : MBEParams) (A_ext : ℝ → ℝ) (A t : ℝ) :
    coupling P A_ext A t = (P.vka / P.c) * (A + A_ext t) := rfl

/-- Vector field of the damped driven Maxwell--Bloch system on `AmbientState = ℝ × ℝ × ℂ × ℂ`. -/
noncomputable def mbeField (P : MBEParams) (A_ext : ℝ → ℝ) (t : ℝ) (X : AmbientState) :
    AmbientState :=
  (X.2.1, -P.Ω ^ 2 * X.1 - P.γ * X.2.1 + P.c * current P X.2.2.1 X.2.2.2,
   -Complex.I * (P.ω₁ : ℂ) * X.2.2.1 + ((coupling P A_ext X.1 t / P.hbar : ℝ) : ℂ) * X.2.2.2,
   -Complex.I * (P.ω₂ : ℂ) * X.2.2.2 - ((coupling P A_ext X.1 t / P.hbar : ℝ) : ℂ) * X.2.2.1)
lemma mbeField_def (P : MBEParams) (A_ext : ℝ → ℝ) (t : ℝ) (X : AmbientState) :
    mbeField P A_ext t X =
      (X.2.1, -P.Ω ^ 2 * X.1 - P.γ * X.2.1 + P.c * current P X.2.2.1 X.2.2.2,
       -Complex.I * (P.ω₁ : ℂ) * X.2.2.1 + ((coupling P A_ext X.1 t / P.hbar : ℝ) : ℂ) * X.2.2.2,
       -Complex.I * (P.ω₂ : ℂ) * X.2.2.2 -
         ((coupling P A_ext X.1 t / P.hbar : ℝ) : ℂ) * X.2.2.1) := rfl

/-- Predicate expressing that `X : ℝ → AmbientState` solves the Maxwell--Bloch ODE on `s`. -/
def IsMBESolutionOn (P : MBEParams) (A_ext : ℝ → ℝ) (X : ℝ → AmbientState) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasDerivWithinAt X (mbeField P A_ext t (X t)) s t
/-- Predicate expressing that `X` solves the Maxwell--Bloch ODE on `[0, ∞)`. -/
def IsMBESolution (P : MBEParams) (A_ext : ℝ → ℝ) (X : ℝ → AmbientState) : Prop :=
  IsMBESolutionOn P A_ext X (Ici 0)
lemma isMBESolutionOn_def (P : MBEParams) (A_ext : ℝ → ℝ) (X : ℝ → AmbientState) (s : Set ℝ) :
    IsMBESolutionOn P A_ext X s ↔
      ∀ t ∈ s, HasDerivWithinAt X (mbeField P A_ext t (X t)) s t := Iff.rfl
lemma isMBESolution_def (P : MBEParams) (A_ext : ℝ → ℝ) (X : ℝ → AmbientState) :
    IsMBESolution P A_ext X ↔ IsMBESolutionOn P A_ext X (Ici 0) := Iff.rfl

/-- Componentwise characterization of `IsMBESolutionOn`. -/
theorem isMBESolutionOn_iff (P : MBEParams) (A_ext : ℝ → ℝ) (X : ℝ → AmbientState) (s : Set ℝ) :
    IsMBESolutionOn P A_ext X s ↔
      ∀ t ∈ s,
        HasDerivWithinAt (fun τ ↦ (X τ).1) (X t).2.1 s t ∧
        HasDerivWithinAt (fun τ ↦ (X τ).2.1)
          (-P.Ω ^ 2 * (X t).1 - P.γ * (X t).2.1 + P.c * current P (X t).2.2.1 (X t).2.2.2) s t ∧
        HasDerivWithinAt (fun τ ↦ (X τ).2.2.1)
          (-Complex.I * (P.ω₁ : ℂ) * (X t).2.2.1 +
            ((coupling P A_ext (X t).1 t / P.hbar : ℝ) : ℂ) * (X t).2.2.2) s t ∧
        HasDerivWithinAt (fun τ ↦ (X τ).2.2.2)
          (-Complex.I * (P.ω₂ : ℂ) * (X t).2.2.2 -
            ((coupling P A_ext (X t).1 t / P.hbar : ℝ) : ℂ) * (X t).2.2.1) s t :=
  ⟨fun h t ht ↦ let h' := h t ht; ⟨h'.fst, h'.snd.fst, h'.snd.snd.fst, h'.snd.snd.snd⟩,
   fun h t ht ↦ let ⟨hA, hB, hC₁, hC₂⟩ := h t ht; hA.prodMk (hB.prodMk (hC₁.prodMk hC₂))⟩

/-- Restriction of a Maxwell--Bloch solution to a subset `u ⊆ s`. -/
theorem IsMBESolutionOn.mono {P : MBEParams} {A_ext : ℝ → ℝ} {X : ℝ → AmbientState}
    {s u : Set ℝ} (hX : IsMBESolutionOn P A_ext X s) (hus : u ⊆ s) :
    IsMBESolutionOn P A_ext X u := fun t ht ↦ (hX t (hus ht)).mono hus

/-- Continuity of any Maxwell--Bloch solution on its domain `s`. -/
theorem IsMBESolutionOn.continuousOn {P : MBEParams} {A_ext : ℝ → ℝ} {X : ℝ → AmbientState}
    {s : Set ℝ} (hX : IsMBESolutionOn P A_ext X s) : ContinuousOn X s :=
  fun t ht ↦ (hX t ht).continuousWithinAt

/-- Complex Maxwell amplitude `M = A + i * (B / Ω)`. -/
noncomputable def maxwellComplex (P : MBEParams) (A B : ℝ) : ℂ :=
  (A : ℂ) + Complex.I * ((B / P.Ω : ℝ) : ℂ)
lemma maxwellComplex_def (P : MBEParams) (A B : ℝ) :
    maxwellComplex P A B = (A : ℂ) + Complex.I * ((B / P.Ω : ℝ) : ℂ) := rfl
@[simp, grind =] lemma maxwellComplex_re (P : MBEParams) (A B : ℝ) :
    (maxwellComplex P A B).re = A := by simp [maxwellComplex_def]
@[simp, grind =] lemma maxwellComplex_im (P : MBEParams) (A B : ℝ) :
    (maxwellComplex P A B).im = B / P.Ω := by simp [maxwellComplex_def]

private lemma hasDerivWithinAt_re {f : ℝ → ℂ} {f' : ℂ} {s : Set ℝ} {t : ℝ}
    (hf : HasDerivWithinAt f f' s t) : HasDerivWithinAt (fun τ ↦ (f τ).re) f'.re s t := by
  simpa only [Function.comp_def, Complex.reCLM_apply] using!
    Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t hf

private lemma hasDerivWithinAt_im {f : ℝ → ℂ} {f' : ℂ} {s : Set ℝ} {t : ℝ}
    (hf : HasDerivWithinAt f f' s t) : HasDerivWithinAt (fun τ ↦ (f τ).im) f'.im s t := by
  simpa only [Function.comp_def, Complex.imCLM_apply] using!
    Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt t hf

/-- Equivalence between the `(A, B)` Maxwell equations and the complex amplitude ODE. -/
theorem hasDerivWithinAt_maxwellComplex_iff (P : MBEParams)
    (X : ℝ → AmbientState) (s : Set ℝ) (t : ℝ) :
    (HasDerivWithinAt (fun τ ↦ (X τ).1) (X t).2.1 s t ∧
     HasDerivWithinAt (fun τ ↦ (X τ).2.1)
       (-P.Ω ^ 2 * (X t).1 - P.γ * (X t).2.1 + P.c * current P (X t).2.2.1 (X t).2.2.2) s t) ↔
    HasDerivWithinAt (fun τ ↦ maxwellComplex P (X τ).1 (X τ).2.1)
      (-Complex.I * (P.Ω : ℂ) * maxwellComplex P (X t).1 (X t).2.1 -
        Complex.I * (P.γ : ℂ) * ((maxwellComplex P (X t).1 (X t).2.1).im : ℂ) +
        Complex.I * (((2 * P.c * P.p * P.ω *
          (starRingEnd ℂ (X t).2.2.1 * (X t).2.2.2).im / P.Ω : ℝ) : ℂ))) s t := by
  have hΩ0 := P.hΩ.ne'
  let rhs : ℂ := -Complex.I * (P.Ω : ℂ) * maxwellComplex P (X t).1 (X t).2.1 -
    Complex.I * (P.γ : ℂ) * ((maxwellComplex P (X t).1 (X t).2.1).im : ℂ) + Complex.I *
      (((2 * P.c * P.p * P.ω * (starRingEnd ℂ (X t).2.2.1 * (X t).2.2.2).im / P.Ω : ℝ) : ℂ))
  have hrhs_re : rhs.re = (X t).2.1 := by dsimp [rhs]; simp [maxwellComplex_def]; field_simp [hΩ0]
  have hrhs_im : rhs.im =
      (-P.Ω ^ 2 * (X t).1 - P.γ * (X t).2.1 + P.c * current P (X t).2.2.1 (X t).2.2.2) / P.Ω := by
    dsimp [rhs]; simp [maxwellComplex_def, current_def, MBEParams.vka_def]; field_simp [hΩ0]
  constructor
  · rintro ⟨hA, hB⟩
    refine (hA.ofReal_comp.add ((hB.div_const P.Ω).ofReal_comp.const_mul Complex.I)).congr_deriv ?_
    apply Complex.ext
    · rw [hrhs_re]
      simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    · rw [hrhs_im]
      simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
  · intro hM
    have hA : HasDerivWithinAt (fun τ ↦ (X τ).1) (X t).2.1 s t :=
      ((hasDerivWithinAt_re hM).congr (fun _ _ ↦ (maxwellComplex_re P _ _).symm)
        (maxwellComplex_re P _ _).symm).congr_deriv hrhs_re
    have hBdiv : HasDerivWithinAt (fun τ ↦ (X τ).2.1 / P.Ω)
        ((-P.Ω ^ 2 * (X t).1 - P.γ * (X t).2.1 +
          P.c * current P (X t).2.2.1 (X t).2.2.2) / P.Ω) s t :=
      ((hasDerivWithinAt_im hM).congr (fun _ _ ↦ (maxwellComplex_im P _ _).symm)
        (maxwellComplex_im P _ _).symm).congr_deriv hrhs_im
    exact ⟨hA, by simpa only [div_mul_cancel₀ _ hΩ0] using hBdiv.mul_const P.Ω⟩

/-- Any Maxwell--Bloch solution satisfies the complex Maxwell amplitude equation. -/
theorem hasDerivWithinAt_maxwellComplex_of_isMBESolutionOn {P : MBEParams} {A_ext : ℝ → ℝ}
    {X : ℝ → AmbientState} {s : Set ℝ} (hX : IsMBESolutionOn P A_ext X s) {t : ℝ} (ht : t ∈ s) :
    HasDerivWithinAt (fun τ ↦ maxwellComplex P (X τ).1 (X τ).2.1)
      (-Complex.I * (P.Ω : ℂ) * maxwellComplex P (X t).1 (X t).2.1 -
        Complex.I * (P.γ : ℂ) * ((maxwellComplex P (X t).1 (X t).2.1).im : ℂ) +
        Complex.I * (((2 * P.c * P.p * P.ω *
          (starRingEnd ℂ (X t).2.2.1 * (X t).2.2.2).im / P.Ω : ℝ) : ℂ))) s t := by
  rcases (isMBESolutionOn_iff P A_ext X s).mp hX t ht with ⟨hA, hB, _⟩
  exact (hasDerivWithinAt_maxwellComplex_iff P X s t).mp ⟨hA, hB⟩

/-- Charge conservation derivative identity: along any Maxwell--Bloch solution, the derivative of
`‖C₁(t)‖² + ‖C₂(t)‖²` vanishes everywhere on `s`. -/
theorem hasDerivWithinAt_normSq_C_of_isMBESolutionOn {P : MBEParams} {A_ext : ℝ → ℝ}
    {X : ℝ → AmbientState} {s : Set ℝ} (hX : IsMBESolutionOn P A_ext X s) {t : ℝ} (ht : t ∈ s) :
    HasDerivWithinAt (fun τ ↦ ‖(X τ).2.2.1‖ ^ 2 + ‖(X τ).2.2.2‖ ^ 2) 0 s t := by
  rcases (isMBESolutionOn_iff P A_ext X s).mp hX t ht with ⟨_, _, hC₁, hC₂⟩
  have hsq {f : ℝ → ℂ} {f' : ℂ} (hf : HasDerivWithinAt f f' s t) :
      HasDerivWithinAt (fun τ ↦ ‖f τ‖ ^ 2) (2 * ((f t).re * f'.re + (f t).im * f'.im)) s t := by
    refine (((hasDerivWithinAt_re hf).pow 2).add ((hasDerivWithinAt_im hf).pow 2)).congr
      (fun τ _ ↦ by
        simp only [Pi.add_apply, Pi.pow_apply]
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq])
      (by
        simp only [Pi.add_apply, Pi.pow_apply]
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]) |>.congr_deriv (by ring)
  refine ((hsq hC₁).add (hsq hC₂)).congr_deriv ?_
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- Charge conservation on any convex domain `s` containing `0`. -/
theorem normSq_C_eq_of_isMBESolutionOn {P : MBEParams} {A_ext : ℝ → ℝ} {X : ℝ → AmbientState}
    {s : Set ℝ} (hX : IsMBESolutionOn P A_ext X s) (hs : Convex ℝ s) (h0 : (0 : ℝ) ∈ s)
    {t : ℝ} (ht : t ∈ s) :
    ‖(X t).2.2.1‖ ^ 2 + ‖(X t).2.2.2‖ ^ 2 = ‖(X 0).2.2.1‖ ^ 2 + ‖(X 0).2.2.2‖ ^ 2 := by
  let f : ℝ → ℝ := fun τ ↦ ‖(X τ).2.2.1‖ ^ 2 + ‖(X τ).2.2.2‖ ^ 2
  have hfc : ContinuousOn f s := fun τ hτ ↦
    (hasDerivWithinAt_normSq_C_of_isMBESolutionOn hX hτ).continuousWithinAt
  have hfd : ∀ τ ∈ interior s, HasDerivWithinAt f 0 (interior s) τ := fun τ hτ ↦
    (hasDerivWithinAt_normSq_C_of_isMBESolutionOn hX (interior_subset hτ)).mono interior_subset
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg hs hfc hfd (fun _ _ ↦ le_rfl)
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos hs hfc hfd (fun _ _ ↦ le_rfl)
  rcases le_total 0 t with ht0 | ht0
  · exact le_antisymm (hanti h0 ht ht0) (hmono h0 ht ht0)
  · exact le_antisymm (hmono ht h0 ht0) (hanti ht h0 ht0)

/-- Charge conservation on `[0, ∞)` for any global Maxwell--Bloch solution. -/
theorem normSq_C_eq_of_isMBESolution {P : MBEParams} {A_ext : ℝ → ℝ} {X : ℝ → AmbientState}
    (hX : IsMBESolution P A_ext X) {t : ℝ} (ht : 0 ≤ t) :
    ‖(X t).2.2.1‖ ^ 2 + ‖(X t).2.2.2‖ ^ 2 = ‖(X 0).2.2.1‖ ^ 2 + ‖(X 0).2.2.2‖ ^ 2 :=
  normSq_C_eq_of_isMBESolutionOn hX (convex_Ici 0) (mem_Ici.mpr le_rfl) ht

/-- Charge conservation preserving the unit sphere `S³` for initial states in `PhasePoint`. -/
theorem normSq_C_eq_one_of_isMBESolution {P : MBEParams} {A_ext : ℝ → ℝ} {X : ℝ → AmbientState}
    {X₀ : PhasePoint} (hX : IsMBESolution P A_ext X) (hX0 : X 0 = X₀.toAmbient)
    {t : ℝ} (ht : 0 ≤ t) : ‖(X t).2.2.1‖ ^ 2 + ‖(X t).2.2.2‖ ^ 2 = 1 := by
  rw [normSq_C_eq_of_isMBESolution hX ht, hX0]; exact X₀.normSq_C_eq_one

/-! ### 4. Hamiltonian Structure -/

/-- Classical dipole-approximation Hamiltonian `H(A, B, C₁, C₂, t)` (`\ref{Hc33}`). -/
noncomputable def mbeHamiltonian (P : MBEParams) (A_ext : ℝ → ℝ) (t A B : ℝ) (C₁ C₂ : ℂ) : ℝ :=
  (B ^ 2 + P.Ω ^ 2 * A ^ 2) / (2 * P.c ^ 2) +
    P.hbar * P.ω₁ * ‖C₁‖ ^ 2 + P.hbar * P.ω₂ * ‖C₂‖ ^ 2 -
    (2 * P.vka / P.c) * (A + A_ext t) * (starRingEnd ℂ C₁ * C₂).im
lemma mbeHamiltonian_def (P : MBEParams) (A_ext : ℝ → ℝ) (t A B : ℝ) (C₁ C₂ : ℂ) :
    mbeHamiltonian P A_ext t A B C₁ C₂ =
      (B ^ 2 + P.Ω ^ 2 * A ^ 2) / (2 * P.c ^ 2) +
        P.hbar * P.ω₁ * ‖C₁‖ ^ 2 + P.hbar * P.ω₂ * ‖C₂‖ ^ 2 -
        (2 * P.vka / P.c) * (A + A_ext t) * (starRingEnd ℂ C₁ * C₂).im := rfl

/-- Partial derivative `∂_A H` of `mbeHamiltonian`. -/
theorem hasDerivAt_mbeHamiltonian_A (P : MBEParams) (A_ext : ℝ → ℝ) (t A B : ℝ) (C₁ C₂ : ℂ) :
    HasDerivAt (fun a ↦ mbeHamiltonian P A_ext t a B C₁ C₂)
      (P.Ω ^ 2 * A / P.c ^ 2 - current P C₁ C₂ / P.c) A := by
  have hc0 := P.hc.ne'
  have h1 : HasDerivAt (fun a : ℝ ↦ (B ^ 2 + P.Ω ^ 2 * a ^ 2) / (2 * P.c ^ 2) +
      P.hbar * P.ω₁ * ‖C₁‖ ^ 2 + P.hbar * P.ω₂ * ‖C₂‖ ^ 2) (P.Ω ^ 2 * A / P.c ^ 2) A := by
    have ha2 := (((hasDerivAt_id' A).pow 2).const_mul (P.Ω ^ 2)).const_add (B ^ 2)
    refine (((ha2.div_const (2 * P.c ^ 2)).add_const _).add_const _).congr_deriv ?_
    field_simp [hc0]; ring
  have h2 : HasDerivAt (fun a : ℝ ↦ (2 * P.vka / P.c) * (a + A_ext t) *
      (starRingEnd ℂ C₁ * C₂).im) (current P C₁ C₂ / P.c) A :=
    (((hasDerivAt_id' A).add_const _).const_mul _ |>.mul_const _).congr_deriv
      (by rw [current_def]; ring)
  exact h1.sub h2

/-- Partial derivative `∂_B H` of `mbeHamiltonian`. -/
theorem hasDerivAt_mbeHamiltonian_B (P : MBEParams) (A_ext : ℝ → ℝ) (t A B : ℝ) (C₁ C₂ : ℂ) :
    HasDerivAt (fun b ↦ mbeHamiltonian P A_ext t A b C₁ C₂) (B / P.c ^ 2) B := by
  have hc0 := P.hc.ne'
  have h1 : HasDerivAt (fun b : ℝ ↦ (b ^ 2 + P.Ω ^ 2 * A ^ 2) / (2 * P.c ^ 2) +
      P.hbar * P.ω₁ * ‖C₁‖ ^ 2 + P.hbar * P.ω₂ * ‖C₂‖ ^ 2) (B / P.c ^ 2) B := by
    have hb2 := ((hasDerivAt_id' B).pow 2).add_const (P.Ω ^ 2 * A ^ 2)
    refine (((hb2.div_const (2 * P.c ^ 2)).add_const _).add_const _).congr_deriv ?_
    field_simp [hc0]; ring
  simpa only [mbeHamiltonian_def] using h1.sub_const _

private lemma conjWirtingerDeriv_quad (a₀ a₁ b₁ b₂ : ℝ) (z : ℂ) :
    TauCeti.conjWirtingerDeriv
      (fun w : ℂ ↦ ((a₀ + a₁ * ‖w‖ ^ 2 + b₁ * w.re + b₂ * w.im : ℝ) : ℂ)) z 1 =
      (a₁ : ℂ) * z + ((b₁ : ℂ) + Complex.I * (b₂ : ℂ)) / 2 := by
  let f : ℂ → ℝ := fun w ↦ a₀ + a₁ * ‖w‖ ^ 2 + b₁ * w.re + b₂ * w.im
  let Df : ℂ →L[ℝ] ℝ :=
    (2 * a₁ * z.re + b₁) • Complex.reCLM + (2 * a₁ * z.im + b₂) • Complex.imCLM
  have hf : HasFDerivAt f Df z := by
    have hnorm : HasFDerivAt (fun w : ℂ ↦ ‖w‖ ^ 2)
        ((2 * z.re) • Complex.reCLM + (2 * z.im) • Complex.imCLM) z := by
      have h := ((Complex.reCLM.hasFDerivAt (x := z)).pow 2).add
        ((Complex.imCLM.hasFDerivAt (x := z)).pow 2)
      refine (h.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ ?_)).congr_fderiv ?_
      · simp only [Pi.add_apply, Complex.reCLM_apply, Complex.imCLM_apply]
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
      · ext u; simp [smul_eq_mul]
    have h1 := ((hnorm.const_mul a₁).const_add a₀).add (Complex.reCLM.hasFDerivAt.const_mul b₁)
    refine (h1.add (Complex.imCLM.hasFDerivAt.const_mul b₂)).congr_fderiv ?_
    ext u; simp [Df, smul_eq_mul]; ring
  have hfc : HasFDerivAt (fun w : ℂ ↦ (f w : ℂ)) (Complex.ofRealCLM.comp Df) z :=
    Complex.ofRealCLM.hasFDerivAt.comp z hf
  rw [TauCeti.conjWirtingerDeriv_apply, hfc.fderiv]
  apply Complex.ext <;> simp [Df, smul_eq_mul, ← Complex.ofReal_ofNat, ← Complex.ofReal_inv] <;>
    ring

/-- Conjugate Wirtinger derivative `∂_{conj C₁} H` of `mbeHamiltonian`. -/
theorem conjWirtingerDeriv_mbeHamiltonian_C₁ (P : MBEParams) (A_ext : ℝ → ℝ) (t A B : ℝ)
    (C₁ C₂ : ℂ) :
    TauCeti.conjWirtingerDeriv (fun c₁ : ℂ ↦ (mbeHamiltonian P A_ext t A B c₁ C₂ : ℂ)) C₁ 1 =
      (P.hbar * P.ω₁ : ℂ) * C₁ + Complex.I * (coupling P A_ext A t : ℂ) * C₂ := by
  let a₀ := (B ^ 2 + P.Ω ^ 2 * A ^ 2) / (2 * P.c ^ 2) + P.hbar * P.ω₂ * ‖C₂‖ ^ 2
  let κ := (2 * P.vka / P.c) * (A + A_ext t)
  have heq : (fun c₁ : ℂ ↦ (mbeHamiltonian P A_ext t A B c₁ C₂ : ℂ)) =
      fun c₁ : ℂ ↦ ((a₀ + (P.hbar * P.ω₁) * ‖c₁‖ ^ 2 + (-κ * C₂.im) * c₁.re +
        (κ * C₂.re) * c₁.im : ℝ) : ℂ) := by
    ext c₁; congr 1
    simp [mbeHamiltonian_def, a₀, κ, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
  rw [heq, conjWirtingerDeriv_quad]
  apply Complex.ext <;> simp [κ, coupling_def] <;> ring

/-- Conjugate Wirtinger derivative `∂_{conj C₂} H` of `mbeHamiltonian`. -/
theorem conjWirtingerDeriv_mbeHamiltonian_C₂ (P : MBEParams) (A_ext : ℝ → ℝ) (t A B : ℝ)
    (C₁ C₂ : ℂ) :
    TauCeti.conjWirtingerDeriv (fun c₂ : ℂ ↦ (mbeHamiltonian P A_ext t A B C₁ c₂ : ℂ)) C₂ 1 =
      (P.hbar * P.ω₂ : ℂ) * C₂ - Complex.I * (coupling P A_ext A t : ℂ) * C₁ := by
  let a₀ := (B ^ 2 + P.Ω ^ 2 * A ^ 2) / (2 * P.c ^ 2) + P.hbar * P.ω₁ * ‖C₁‖ ^ 2
  let κ := (2 * P.vka / P.c) * (A + A_ext t)
  have heq : (fun c₂ : ℂ ↦ (mbeHamiltonian P A_ext t A B C₁ c₂ : ℂ)) =
      fun c₂ : ℂ ↦ ((a₀ + (P.hbar * P.ω₂) * ‖c₂‖ ^ 2 + (κ * C₁.im) * c₂.re +
        (-κ * C₁.re) * c₂.im : ℝ) : ℂ) := by
    ext c₂; congr 1
    simp [mbeHamiltonian_def, a₀, κ, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
  rw [heq, conjWirtingerDeriv_quad]
  apply Complex.ext <;> simp [κ, coupling_def] <;> ring

private lemma hasDerivWithinAt_inv_sq_mul_iff {f : ℝ → ℝ} {f' c : ℝ} (hc : c ≠ 0)
    {s : Set ℝ} {t : ℝ} :
    HasDerivWithinAt f f' s t ↔ HasDerivWithinAt (fun τ ↦ (1 / c ^ 2) * f τ) (f' / c ^ 2) s t := by
  refine ⟨fun h ↦ (h.const_mul (1 / c ^ 2)).congr_deriv (by ring), fun h ↦ ?_⟩
  have h1 := (h.const_mul (c ^ 2)).congr
    (fun τ _ ↦ by rw [← mul_assoc, mul_one_div_cancel (pow_ne_zero 2 hc), one_mul])
    (by rw [← mul_assoc, mul_one_div_cancel (pow_ne_zero 2 hc), one_mul])
  exact h1.congr_deriv (by field_simp [hc])

private lemma hasDerivWithinAt_schrodinger_iff {f : ℝ → ℂ} {z w : ℂ} {ω α hbar : ℝ}
    (hh : hbar ≠ 0) {s : Set ℝ} {t : ℝ} :
    HasDerivWithinAt f (-Complex.I * (ω : ℂ) * z + (α : ℂ) * w) s t ↔
      HasDerivWithinAt (fun τ ↦ Complex.I * (hbar : ℂ) * f τ)
        ((hbar * ω : ℂ) * z + Complex.I * ((hbar * α : ℝ) : ℂ) * w) s t := by
  have hhC : Complex.I * (hbar : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hh)
  have hid : Complex.I * (hbar : ℂ) * (-Complex.I * (ω : ℂ) * z + (α : ℂ) * w) =
      (hbar * ω : ℂ) * z + Complex.I * ((hbar * α : ℝ) : ℂ) * w := by
    calc _ = (-(Complex.I * Complex.I)) * (hbar : ℂ) * (ω : ℂ) * z +
          Complex.I * ((hbar : ℂ) * (α : ℂ)) * w := by ring
      _ = _ := by rw [Complex.I_mul_I, neg_neg, one_mul]; push_cast; ring
  refine ⟨fun h ↦ (h.const_mul (Complex.I * (hbar : ℂ))).congr_deriv hid, fun h ↦ ?_⟩
  have h1 := (h.const_mul ((Complex.I * (hbar : ℂ))⁻¹)).congr
    (fun τ _ ↦ by rw [← mul_assoc, inv_mul_cancel₀ hhC, one_mul])
    (by rw [← mul_assoc, inv_mul_cancel₀ hhC, one_mul])
  exact h1.congr_deriv (by rw [← hid, ← mul_assoc, inv_mul_cancel₀ hhC, one_mul])

/-- Equivalence between the Maxwell--Bloch system (`\ref{HMB2}`) and the dissipative Hamilton
equations (`\ref{HMB}`) generated by `mbeHamiltonian` (`\ref{Hc33}`). -/
theorem mbe_eq_hamilton_equations (P : MBEParams) (A_ext : ℝ → ℝ) (X : ℝ → AmbientState)
    (s : Set ℝ) :
    IsMBESolutionOn P A_ext X s ↔
      ∀ t ∈ s,
        HasDerivWithinAt (fun τ ↦ (1 / P.c ^ 2) * (X τ).1)
          (deriv (fun b ↦ mbeHamiltonian P A_ext t (X t).1 b (X t).2.2.1 (X t).2.2.2)
            (X t).2.1) s t ∧
        HasDerivWithinAt (fun τ ↦ (1 / P.c ^ 2) * (X τ).2.1)
          (-deriv (fun a ↦ mbeHamiltonian P A_ext t a (X t).2.1 (X t).2.2.1 (X t).2.2.2)
            (X t).1 - (P.γ / P.c ^ 2) * (X t).2.1) s t ∧
        HasDerivWithinAt (fun τ ↦ Complex.I * (P.hbar : ℂ) * (X τ).2.2.1)
          (TauCeti.conjWirtingerDeriv
            (fun c₁ ↦ (mbeHamiltonian P A_ext t (X t).1 (X t).2.1 c₁ (X t).2.2.2 : ℂ))
            (X t).2.2.1 1) s t ∧
        HasDerivWithinAt (fun τ ↦ Complex.I * (P.hbar : ℂ) * (X τ).2.2.2)
          (TauCeti.conjWirtingerDeriv
            (fun c₂ ↦ (mbeHamiltonian P A_ext t (X t).1 (X t).2.1 (X t).2.2.1 c₂ : ℂ))
            (X t).2.2.2 1) s t := by
  have hc0 := P.hc.ne'; have hh0 := P.hhbar.ne'
  rw [isMBESolutionOn_iff]; refine forall₂_congr fun t _ ↦ ?_
  rw [(hasDerivAt_mbeHamiltonian_B P A_ext t (X t).1 (X t).2.1 (X t).2.2.1 (X t).2.2.2).deriv,
    (hasDerivAt_mbeHamiltonian_A P A_ext t (X t).1 (X t).2.1 (X t).2.2.1 (X t).2.2.2).deriv,
    conjWirtingerDeriv_mbeHamiltonian_C₁, conjWirtingerDeriv_mbeHamiltonian_C₂]
  have h1 := hasDerivWithinAt_inv_sq_mul_iff (f := fun τ ↦ (X τ).1) (f' := (X t).2.1) hc0
    (s := s) (t := t)
  have h2 := hasDerivWithinAt_inv_sq_mul_iff (f := fun τ ↦ (X τ).2.1)
    (f' := -P.Ω ^ 2 * (X t).1 - P.γ * (X t).2.1 + P.c * current P (X t).2.2.1 (X t).2.2.2) hc0
    (s := s) (t := t)
  rw [show (-P.Ω ^ 2 * (X t).1 - P.γ * (X t).2.1 + P.c * current P (X t).2.2.1 (X t).2.2.2) /
      P.c ^ 2 = -(P.Ω ^ 2 * (X t).1 / P.c ^ 2 - current P (X t).2.2.1 (X t).2.2.2 / P.c) -
      (P.γ / P.c ^ 2) * (X t).2.1 by field_simp [hc0]; ring] at h2
  have h3 := hasDerivWithinAt_schrodinger_iff (f := fun τ ↦ (X τ).2.2.1) (z := (X t).2.2.1)
    (w := (X t).2.2.2) (ω := P.ω₁) (α := coupling P A_ext (X t).1 t / P.hbar) hh0 (s := s) (t := t)
  rw [mul_div_cancel₀ _ hh0] at h3
  have h4 := hasDerivWithinAt_schrodinger_iff (f := fun τ ↦ (X τ).2.2.2) (z := (X t).2.2.2)
    (w := (X t).2.2.1) (ω := P.ω₂) (α := -(coupling P A_ext (X t).1 t / P.hbar))
    hh0 (s := s) (t := t)
  rw [show (-Complex.I * (P.ω₂ : ℂ) * (X t).2.2.2 +
      ((-(coupling P A_ext (X t).1 t / P.hbar) : ℝ) : ℂ) * (X t).2.2.1) =
      (-Complex.I * (P.ω₂ : ℂ) * (X t).2.2.2 -
        ((coupling P A_ext (X t).1 t / P.hbar : ℝ) : ℂ) * (X t).2.2.1) by push_cast; ring,
    show (P.hbar * P.ω₂ : ℂ) * (X t).2.2.2 +
      Complex.I * ((P.hbar * -(coupling P A_ext (X t).1 t / P.hbar) : ℝ) : ℂ) * (X t).2.2.1 =
      (P.hbar * P.ω₂ : ℂ) * (X t).2.2.2 - Complex.I * (coupling P A_ext (X t).1 t : ℂ) *
        (X t).2.2.1 by rw [mul_neg, mul_div_cancel₀ _ hh0]; push_cast; ring] at h4
  rw [h1, h2, h3, h4]

/-! ### 5. Lyapunov Function, Uniform A Priori Bounds, and Global Well-Posedness -/

/-- Maxwell field energy `E(A, B) = (Ω² A² + B²) / 2`. -/
noncomputable def maxwellEnergy (P : MBEParams) (A B : ℝ) : ℝ := (P.Ω ^ 2 * A ^ 2 + B ^ 2) / 2
lemma maxwellEnergy_def (P : MBEParams) (A B : ℝ) :
    maxwellEnergy P A B = (P.Ω ^ 2 * A ^ 2 + B ^ 2) / 2 := rfl
/-- Nonnegativity of `maxwellEnergy`. -/
theorem maxwellEnergy_nonneg (P : MBEParams) (A B : ℝ) : 0 ≤ maxwellEnergy P A B := by
  rw [maxwellEnergy_def]; positivity

/-- Perturbed Lyapunov functional `V(A, B) = E(A, B) + eps * A * B`. -/
noncomputable def lyapunovV (P : MBEParams) (eps A B : ℝ) : ℝ := maxwellEnergy P A B + eps * A * B
lemma lyapunovV_def (P : MBEParams) (eps A B : ℝ) :
    lyapunovV P eps A B = maxwellEnergy P A B + eps * A * B := rfl

/-- Uniform lower Lyapunov equivalence constant `min (Ω²) 1 / 4`. -/
noncomputable def lyapunovLower (Ω : ℝ) : ℝ := min (Ω ^ 2) 1 / 4
/-- Positivity of `lyapunovLower Ω`. -/
theorem lyapunovLower_pos {Ω : ℝ} (hΩ : 0 < Ω) : 0 < lyapunovLower Ω := by
  unfold lyapunovLower; positivity
/-- Uniform upper Lyapunov equivalence constant `3 * max (Ω²) 1 / 4`. -/
noncomputable def lyapunovUpper (Ω : ℝ) : ℝ := 3 * max (Ω ^ 2) 1 / 4
/-- Positivity of `lyapunovUpper Ω`. -/
theorem lyapunovUpper_pos (Ω : ℝ) : 0 < lyapunovUpper Ω := by
  unfold lyapunovUpper; linarith [le_max_right (Ω ^ 2) 1]
/-- Uniform Lyapunov decay constant `1 / 12`. -/
noncomputable def lyapunovB : ℝ := 1 / 12
/-- Uniform Lyapunov source constant `3 * c² * ω²`. -/
noncomputable def lyapunovD (c ω : ℝ) : ℝ := 3 * c ^ 2 * ω ^ 2

/-- Fixed-`γ` Lyapunov coupling `ε = min (γ / 4) (min (Ω / 2) (Ω² / (2 * γ)))` (`γ > 0`). -/
noncomputable def lyapunovEps (P : MBEParams) : ℝ :=
  min (P.γ / 4) (min (P.Ω / 2) (P.Ω ^ 2 / (2 * P.γ)))
lemma lyapunovEps_def (P : MBEParams) :
    lyapunovEps P = min (P.γ / 4) (min (P.Ω / 2) (P.Ω ^ 2 / (2 * P.γ))) := rfl
/-- Positivity of `lyapunovEps P`. -/
theorem lyapunovEps_pos (P : MBEParams) : 0 < lyapunovEps P := by
  have hΩ := P.hΩ; have hγ := P.hγ
  rw [lyapunovEps_def]; exact lt_min (by positivity) (lt_min (by positivity) (by positivity))

/-- Energy comparison and quadratic equivalence (`\ref{aprL}`) for `|eps| ≤ P.Ω / 2`. -/
theorem lyapunovV_bounds (P : MBEParams) {eps : ℝ} (heps : |eps| ≤ P.Ω / 2) (A B : ℝ) :
    maxwellEnergy P A B / 2 ≤ lyapunovV P eps A B ∧
    lyapunovV P eps A B ≤ 3 * maxwellEnergy P A B / 2 ∧
    lyapunovLower P.Ω * (A ^ 2 + B ^ 2) ≤ lyapunovV P eps A B ∧
    lyapunovV P eps A B ≤ lyapunovUpper P.Ω * (A ^ 2 + B ^ 2) := by
  have hcross : |eps * A * B| ≤ maxwellEnergy P A B / 2 := by
    have h1 : |eps * A * B| ≤ (P.Ω / 2) * |A| * |B| := by rw [abs_mul, abs_mul]; gcongr
    have hsq : 0 ≤ (P.Ω * |A| - |B|) ^ 2 / 4 := by positivity
    have h2 : (P.Ω / 2) * |A| * |B| ≤ (P.Ω ^ 2 * A ^ 2 + B ^ 2) / 4 := by
      linarith [show (P.Ω * |A| - |B|) ^ 2 / 4 =
        (P.Ω ^ 2 * A ^ 2 + B ^ 2) / 4 - (P.Ω / 2) * |A| * |B| by rw [← sq_abs A, ← sq_abs B]; ring]
    rw [maxwellEnergy_def]; linarith
  have hmin : min (P.Ω ^ 2) 1 * (A ^ 2 + B ^ 2) ≤ P.Ω ^ 2 * A ^ 2 + B ^ 2 := by
    have hA := mul_le_mul_of_nonneg_right (min_le_left (P.Ω ^ 2) 1) (sq_nonneg A)
    have hB := mul_le_mul_of_nonneg_right (min_le_right (P.Ω ^ 2) 1) (sq_nonneg B)
    linarith
  have hmax : P.Ω ^ 2 * A ^ 2 + B ^ 2 ≤ max (P.Ω ^ 2) 1 * (A ^ 2 + B ^ 2) := by
    have hA := mul_le_mul_of_nonneg_right (le_max_left (P.Ω ^ 2) 1) (sq_nonneg A)
    have hB := mul_le_mul_of_nonneg_right (le_max_right (P.Ω ^ 2) 1) (sq_nonneg B)
    linarith
  rw [lyapunovV_def, lyapunovLower, lyapunovUpper]
  refine ⟨by linarith [(abs_le.mp hcross).1], by linarith [(abs_le.mp hcross).2], ?_, ?_⟩
  · have hE : min (P.Ω ^ 2) 1 * (A ^ 2 + B ^ 2) / 2 ≤ maxwellEnergy P A B := by
      rw [maxwellEnergy_def]; linarith
    linarith [(abs_le.mp hcross).1]
  · have hE : maxwellEnergy P A B ≤ max (P.Ω ^ 2) 1 * (A ^ 2 + B ^ 2) / 2 := by
      rw [maxwellEnergy_def]; linarith
    linarith [(abs_le.mp hcross).2]

/-- Time derivative of `lyapunovV P eps (X τ).1 (X τ).2.1` along any Maxwell--Bloch solution. -/
theorem hasDerivWithinAt_lyapunovV_of_isMBESolutionOn {P : MBEParams} {A_ext : ℝ → ℝ}
    {X : ℝ → AmbientState} {s : Set ℝ} (hX : IsMBESolutionOn P A_ext X s) {t : ℝ} (ht : t ∈ s)
    (eps : ℝ) :
    HasDerivWithinAt (fun τ ↦ lyapunovV P eps (X τ).1 (X τ).2.1)
      (-(P.γ - eps) * (X t).2.1 ^ 2 - eps * P.Ω ^ 2 * (X t).1 ^ 2 -
        eps * P.γ * (X t).1 * (X t).2.1 +
        P.c * current P (X t).2.2.1 (X t).2.2.2 * (eps * (X t).1 + (X t).2.1)) s t := by
  rcases (isMBESolutionOn_iff P A_ext X s).mp hX t ht with ⟨hA, hB, _⟩
  have hE := (((hA.pow 2).const_mul (P.Ω ^ 2)).add (hB.pow 2)).div_const 2
  refine ((hE.add ((hA.const_mul eps).mul hB)).congr
    (fun _ _ ↦ by
      simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply]
      rw [lyapunovV_def, maxwellEnergy_def])
    (by
      simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply]
      rw [lyapunovV_def, maxwellEnergy_def])).congr_deriv
    (by simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring)

private lemma lyapunov_source_quad_bound (P : MBEParams) {C₁ C₂ : ℂ}
    (hC : ‖C₁‖ ^ 2 + ‖C₂‖ ^ 2 ≤ 1) {eps A B μA : ℝ}
    (heps_nn : 0 ≤ eps) (heps_le : eps ≤ P.Ω ^ 2 / P.γ) (hμA : eps / 4 ≤ μA) :
    P.c * current P C₁ C₂ * (eps * A + B) ≤
      (P.γ / 8) * B ^ 2 + μA * P.Ω ^ 2 * A ^ 2 + lyapunovD P.c P.ω * (P.p ^ 2 / P.γ) := by
  set j := current P C₁ C₂
  have hγ := P.hγ; have hΩ := P.hΩ; have hΩ2 : 0 < P.Ω ^ 2 := sq_pos_of_pos hΩ
  have hB : P.c * j * B ≤ (P.γ / 8) * B ^ 2 + 2 * (P.c * j) ^ 2 / P.γ := by
    have hsq : 0 ≤ (P.γ * B - 4 * P.c * j) ^ 2 / (8 * P.γ) := by positivity
    linarith [show (P.γ * B - 4 * P.c * j) ^ 2 / (8 * P.γ) =
      (P.γ / 8) * B ^ 2 + 2 * (P.c * j) ^ 2 / P.γ - P.c * j * B by field_simp [hγ.ne']; ring]
  have hA : P.c * j * (eps * A) ≤ μA * P.Ω ^ 2 * A ^ 2 + eps * (P.c * j) ^ 2 / P.Ω ^ 2 := by
    have hsq : 0 ≤ eps * (P.Ω ^ 2 * A - 2 * P.c * j) ^ 2 / (4 * P.Ω ^ 2) := by positivity
    have h1 : P.c * j * (eps * A) ≤
        (eps / 4) * P.Ω ^ 2 * A ^ 2 + eps * (P.c * j) ^ 2 / P.Ω ^ 2 := by
      linarith [show eps * (P.Ω ^ 2 * A - 2 * P.c * j) ^ 2 / (4 * P.Ω ^ 2) =
        (eps / 4) * P.Ω ^ 2 * A ^ 2 + eps * (P.c * j) ^ 2 / P.Ω ^ 2 - P.c * j * (eps * A) by
        field_simp [hΩ.ne']; ring]
    linarith [mul_le_mul_of_nonneg_right hμA (by positivity : 0 ≤ P.Ω ^ 2 * A ^ 2)]
  have heps_ratio : eps / P.Ω ^ 2 ≤ 1 / P.γ :=
    (div_le_div_of_nonneg_right heps_le hΩ2.le).trans_eq (by field_simp [hΩ.ne'])
  have hj2 : (P.c * j) ^ 2 ≤ P.c ^ 2 * (P.p ^ 2 * P.ω ^ 2) := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_left (current_sq_le P hC) (sq_nonneg P.c)
  have hsrc : 2 * (P.c * j) ^ 2 / P.γ + eps * (P.c * j) ^ 2 / P.Ω ^ 2 ≤
      lyapunovD P.c P.ω * (P.p ^ 2 / P.γ) := by
    have hle : 2 / P.γ + eps / P.Ω ^ 2 ≤ 3 / P.γ :=
      (add_le_add_right heps_ratio _).trans_eq (by ring)
    calc _ = (2 / P.γ + eps / P.Ω ^ 2) * (P.c * j) ^ 2 := by ring
      _ ≤ (3 / P.γ) * (P.c ^ 2 * (P.p ^ 2 * P.ω ^ 2)) :=
          (mul_le_mul_of_nonneg_right hle (sq_nonneg _)).trans
            (mul_le_mul_of_nonneg_left hj2 (by positivity))
      _ = lyapunovD P.c P.ω * (P.p ^ 2 / P.γ) := by rw [lyapunovD]; ring
  linarith [show P.c * j * (eps * A + B) = P.c * j * (eps * A) + P.c * j * B by ring]

private lemma lyapunovV_deriv_le_uniform {P : MBEParams} (hγ : P.γ ≤ 2 * P.Ω)
    {A_ext : ℝ → ℝ} {X : ℝ → AmbientState} {s : Set ℝ} (hX : IsMBESolutionOn P A_ext X s)
    {t : ℝ} (ht : t ∈ s) (hC : ‖(X t).2.2.1‖ ^ 2 + ‖(X t).2.2.2‖ ^ 2 ≤ 1) :
    ∃ v' : ℝ, HasDerivWithinAt (fun τ ↦ lyapunovV P (P.γ / 4) (X τ).1 (X τ).2.1) v' s t ∧
      v' ≤ -P.γ * lyapunovB * lyapunovV P (P.γ / 4) (X t).1 (X t).2.1 +
        lyapunovD P.c P.ω * (P.p ^ 2 / P.γ) := by
  refine ⟨_, hasDerivWithinAt_lyapunovV_of_isMBESolutionOn hX ht (P.γ / 4), ?_⟩
  set A := (X t).1; set B := (X t).2.1; have hΩ := P.hΩ
  have heps_abs : |P.γ / 4| ≤ P.Ω / 2 := by rw [abs_of_pos (div_pos P.hγ (by norm_num))]; linarith
  have h_quad : -(P.γ - P.γ / 4) * B ^ 2 - (P.γ / 4) * P.Ω ^ 2 * A ^ 2 -
      (P.γ / 4) * P.γ * A * B ≤ -(P.γ / 4) * B ^ 2 - (P.γ / 8) * P.Ω ^ 2 * A ^ 2 := by
    have hAB : |P.γ / 4 * A * B| ≤ B ^ 2 / 2 + P.Ω ^ 2 * A ^ 2 / 8 := by
      have h1 : |P.γ / 4 * A * B| ≤ (P.Ω / 2) * |A| * |B| := by
        rw [abs_mul, abs_mul, abs_of_pos (div_pos P.hγ (by norm_num))]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
          (abs_nonneg _)
      have hsq : 0 ≤ (|B| - P.Ω * |A| / 2) ^ 2 / 2 := by positivity
      linarith [show (|B| - P.Ω * |A| / 2) ^ 2 / 2 = B ^ 2 / 2 +
        P.Ω ^ 2 * A ^ 2 / 8 - (P.Ω / 2) * |A| * |B| by rw [← sq_abs A, ← sq_abs B]; ring]
    have hgam : P.γ * (-(P.γ / 4 * A * B)) ≤ P.γ * (B ^ 2 / 2 + P.Ω ^ 2 * A ^ 2 / 8) :=
      mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp hAB).1]) P.hγ.le
    linarith
  have h_diss : -(P.γ / 8) * B ^ 2 - (P.γ / 16) * P.Ω ^ 2 * A ^ 2 ≤
      -P.γ * lyapunovB * lyapunovV P (P.γ / 4) A B := by
    have hV1 : P.γ * lyapunovB * lyapunovV P (P.γ / 4) A B ≤
        (P.γ / 16) * P.Ω ^ 2 * A ^ 2 + (P.γ / 16) * B ^ 2 := by
      rw [lyapunovB]
      exact (mul_le_mul_of_nonneg_left ((lyapunovV_bounds P heps_abs A B).2.1.trans_eq
        (by rw [maxwellEnergy_def])) (mul_nonneg P.hγ.le (by norm_num))).trans_eq (by ring)
    have hB : 0 ≤ (P.γ / 16) * B ^ 2 := mul_nonneg (div_nonneg P.hγ.le (by norm_num)) (sq_nonneg B)
    linarith
  have heps_le : P.γ / 4 ≤ P.Ω ^ 2 / P.γ := by
    rw [le_div_iff₀ P.hγ]; linarith [mul_le_mul hγ hγ P.hγ.le (by positivity)]
  have h_src := lyapunov_source_quad_bound P hC (eps := P.γ / 4) (A := A) (B := B)
    (μA := P.γ / 16) (div_pos P.hγ (by norm_num)).le heps_le (by ring_nf; exact le_rfl)
  linarith

/-- Uniform Lyapunov equivalence (`\ref{aprL}`) and differential inequality (`\ref{Vder3}`) with
constants `a₁, a₂, bL, dL > 0` independent of `γ ∈ (0, 2 * Ω]` and `p ∈ ℝ` (`eps = γ / 4`). -/
theorem exists_lyapunov_constants (Ω c ω : ℝ) (hΩ : 0 < Ω) (hc : 0 < c) (hω : 0 < ω) :
    ∃ a₁ > 0, ∃ a₂ > 0, ∃ bL > 0, ∃ dL > 0,
      ∀ (P : MBEParams), P.Ω = Ω → P.c = c → P.ω = ω → P.γ ≤ 2 * Ω →
        (∀ A B : ℝ, a₁ * (A ^ 2 + B ^ 2) ≤ lyapunovV P (P.γ / 4) A B ∧
          lyapunovV P (P.γ / 4) A B ≤ a₂ * (A ^ 2 + B ^ 2)) ∧
        (∀ (A_ext : ℝ → ℝ) (X : ℝ → AmbientState) (s : Set ℝ) (t : ℝ),
          IsMBESolutionOn P A_ext X s → ‖(X t).2.2.1‖ ^ 2 + ‖(X t).2.2.2‖ ^ 2 ≤ 1 → t ∈ s →
          ∃ v' : ℝ, HasDerivWithinAt (fun τ ↦ lyapunovV P (P.γ / 4) (X τ).1 (X τ).2.1) v' s t ∧
            v' ≤ -P.γ * bL * lyapunovV P (P.γ / 4) (X t).1 (X t).2.1 +
              dL * (P.p ^ 2 / P.γ)) := by
  refine ⟨lyapunovLower Ω, lyapunovLower_pos hΩ, lyapunovUpper Ω, lyapunovUpper_pos Ω,
    lyapunovB, by rw [lyapunovB]; positivity, lyapunovD c ω, by rw [lyapunovD]; positivity, ?_⟩
  rintro P rfl rfl rfl hγ2
  have heps_abs : |P.γ / 4| ≤ P.Ω / 2 := by rw [abs_of_pos (div_pos P.hγ (by norm_num))]; linarith
  exact ⟨fun A B ↦ ⟨(lyapunovV_bounds P heps_abs A B).2.2.1,
      (lyapunovV_bounds P heps_abs A B).2.2.2⟩,
    fun _ _ _ _ hX hC ht ↦ lyapunovV_deriv_le_uniform hγ2 hX ht hC⟩

private lemma lyapunov_Icc_bound {V : ℝ → ℝ} {T μ C_src : ℝ} (hT : 0 < T) (hμ : 0 < μ)
    (hC_nn : 0 ≤ C_src) (hV0 : 0 ≤ V 0) (hV_cont : ContinuousOn V (Icc 0 T))
    (hV_deriv : ∀ τ ∈ Ico 0 T, ∃ v' : ℝ, HasDerivWithinAt V v' (Ici τ) τ ∧ v' ≤ -μ * V τ + C_src)
    {t : ℝ} (ht : t ∈ Icc 0 T) : V t ≤ V 0 + C_src / μ := by
  let V' : ℝ → ℝ := fun τ ↦ if h : τ ∈ Ico 0 T then Classical.choose (hV_deriv τ h) else 0
  have hIco : ∀ τ ∈ Ico 0 T, V τ ≤ V 0 + C_src / μ := fun τ hτ ↦ by
    have hcmp := ODE.le_affine_exp_of_hasDerivWithinAt_le_Ico_zero (V := V) (V' := V')
      hμ (hV_cont.mono Ico_subset_Icc_self)
      (fun s hs ↦ by dsimp [V']; split_ifs; exact (Classical.choose_spec (hV_deriv s hs)).1)
      (fun s hs ↦ by dsimp [V']; split_ifs; exact (Classical.choose_spec (hV_deriv s hs)).2) hτ
    have h1 : Real.exp (-μ * τ) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hμ.le) hτ.1)
    exact hcmp.trans (add_le_add (mul_le_of_le_one_right hV0 h1)
      (mul_le_of_le_one_right (div_nonneg hC_nn hμ.le) (by linarith [Real.exp_pos (-μ * τ)])))
  rcases eq_or_lt_of_le ht.2 with htT_eq | htT
  · rw [htT_eq]
    have hne : (𝓝[Ico 0 T] T).NeBot := by rw [nhdsWithin_Ico_eq_nhdsLT hT]; infer_instance
    exact le_of_tendsto ((hV_cont T ⟨hT.le, le_rfl⟩).mono Ico_subset_Icc_self)
      (eventually_nhdsWithin_of_forall fun τ hτ ↦ hIco τ hτ)
  · exact hIco t ⟨ht.1, htT⟩

private lemma lyapunov_Icc_AB_bound {P : MBEParams} {A_ext : ℝ → ℝ} {X : ℝ → AmbientState}
    {T eps μ C_src : ℝ} (hT : 0 < T) (hμ : 0 < μ) (hC_nn : 0 ≤ C_src) (heps : |eps| ≤ P.Ω / 2)
    (hX : IsMBESolutionOn P A_ext X (Icc 0 T))
    (hC0 : ‖(X 0).2.2.1‖ ^ 2 + ‖(X 0).2.2.2‖ ^ 2 ≤ 1)
    (hderiv : ∀ τ ∈ Icc 0 T, ‖(X τ).2.2.1‖ ^ 2 + ‖(X τ).2.2.2‖ ^ 2 ≤ 1 →
      ∃ v' : ℝ, HasDerivWithinAt (fun s ↦ lyapunovV P eps (X s).1 (X s).2.1) v' (Icc 0 T) τ ∧
        v' ≤ -μ * lyapunovV P eps (X τ).1 (X τ).2.1 + C_src)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (X t).1 ^ 2 + (X t).2.1 ^ 2 ≤
      (lyapunovUpper P.Ω / lyapunovLower P.Ω) * ((X 0).1 ^ 2 + (X 0).2.1 ^ 2) +
        C_src / (lyapunovLower P.Ω * μ) := by
  have hC_all : ∀ τ ∈ Icc 0 T, ‖(X τ).2.2.1‖ ^ 2 + ‖(X τ).2.2.2‖ ^ 2 ≤ 1 := fun τ hτ ↦ by
    rw [normSq_C_eq_of_isMBESolutionOn hX (convex_Icc 0 T) ⟨le_rfl, hT.le⟩ hτ]; exact hC0
  have ha₁ := lyapunovLower_pos P.hΩ
  have hV0 : 0 ≤ lyapunovV P eps (X 0).1 (X 0).2.1 :=
    (mul_nonneg ha₁.le (add_nonneg (sq_nonneg _) (sq_nonneg _))).trans
      (lyapunovV_bounds P heps (X 0).1 (X 0).2.1).2.2.1
  have hbound := lyapunov_Icc_bound hT hμ hC_nn hV0
    (fun τ hτ ↦ (hderiv τ hτ (hC_all τ hτ)).choose_spec.1.continuousWithinAt)
    (fun τ hτ ↦ by
      obtain ⟨v', hv', hle⟩ := hderiv τ (Ico_subset_Icc_self hτ) (hC_all τ (Ico_subset_Icc_self hτ))
      exact ⟨v', hv'.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hτ), hle⟩) ht
  have hlow := (lyapunovV_bounds P heps (X t).1 (X t).2.1).2.2.1
  have hup := (lyapunovV_bounds P heps (X 0).1 (X 0).2.1).2.2.2
  refine le_of_mul_le_mul_left ?_ ha₁
  calc lyapunovLower P.Ω * ((X t).1 ^ 2 + (X t).2.1 ^ 2)
    _ ≤ lyapunovV P eps (X t).1 (X t).2.1 := hlow
    _ ≤ lyapunovUpper P.Ω * ((X 0).1 ^ 2 + (X 0).2.1 ^ 2) + C_src / μ := by linarith
    _ = _ := by field_simp [ha₁.ne', hμ.ne']

/-- Uniform Lyapunov decay and barrier bound (`\ref{Vdec}`) for `γ ≤ 2 * Ω` and `|p| / γ = r`. -/
theorem lyapunovV_le_of_isMBESolution {P : MBEParams} (hγ : P.γ ≤ 2 * P.Ω) {r : ℝ}
    (hr : |P.p| / P.γ = r) {A_ext : ℝ → ℝ} {X : ℝ → AmbientState}
    (hX : IsMBESolution P A_ext X) (hC0 : ‖(X 0).2.2.1‖ ^ 2 + ‖(X 0).2.2.2‖ ^ 2 = 1)
    {t : ℝ} (ht : 0 ≤ t) :
    lyapunovV P (P.γ / 4) (X t).1 (X t).2.1 ≤
      lyapunovV P (P.γ / 4) (X 0).1 (X 0).2.1 + (lyapunovD P.c P.ω / lyapunovB) * r ^ 2 := by
  let T := t + 1; have hbL : 0 < lyapunovB := by rw [lyapunovB]; positivity
  have hC_nn : 0 ≤ lyapunovD P.c P.ω * (P.p ^ 2 / P.γ) := by
    rw [lyapunovD]; exact mul_nonneg (by positivity) (div_nonneg (sq_nonneg _) P.hγ.le)
  have heps : |P.γ / 4| ≤ P.Ω / 2 := by rw [abs_of_pos (div_pos P.hγ (by norm_num))]; linarith
  have hV0 : 0 ≤ lyapunovV P (P.γ / 4) (X 0).1 (X 0).2.1 :=
    (mul_nonneg (lyapunovLower_pos P.hΩ).le (add_nonneg (sq_nonneg _) (sq_nonneg _))).trans
      (lyapunovV_bounds P heps (X 0).1 (X 0).2.1).2.2.1
  have hC_all : ∀ τ ∈ Icc 0 T, ‖(X τ).2.2.1‖ ^ 2 + ‖(X τ).2.2.2‖ ^ 2 ≤ 1 := fun τ hτ ↦ by
    rw [normSq_C_eq_of_isMBESolution hX hτ.1, hC0]
  have hbound := lyapunov_Icc_bound (by linarith : 0 < T) (mul_pos P.hγ hbL) hC_nn hV0
    (fun τ hτ ↦ (lyapunovV_deriv_le_uniform hγ (hX.mono Icc_subset_Ici_self) hτ
      (hC_all τ hτ)).choose_spec.1.continuousWithinAt)
    (fun τ hτ ↦ by
      obtain ⟨v', hv', hle⟩ := lyapunovV_deriv_le_uniform hγ (hX.mono Icc_subset_Ici_self)
        (Ico_subset_Icc_self hτ) (hC_all τ (Ico_subset_Icc_self hτ))
      exact ⟨v', hv'.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hτ), by linarith⟩)
    ⟨ht, by linarith⟩
  have hratio : lyapunovD P.c P.ω * (P.p ^ 2 / P.γ) / (P.γ * lyapunovB) =
      (lyapunovD P.c P.ω / lyapunovB) * r ^ 2 := by
    rw [← hr, div_pow, sq_abs]; field_simp [P.hγ.ne', hbL.ne']
  linarith

/-- Uniform a priori bound (`\ref{apr2}`, `\ref{apri}`) for `γ ≤ 2 * Ω` and `|p| / γ = r`. -/
theorem apriori_AB_bound_uniform {P : MBEParams} (hγ : P.γ ≤ 2 * P.Ω) {r : ℝ}
    (hr : |P.p| / P.γ = r) {A_ext : ℝ → ℝ} {X : ℝ → AmbientState}
    (hX : IsMBESolution P A_ext X) (hC0 : ‖(X 0).2.2.1‖ ^ 2 + ‖(X 0).2.2.2‖ ^ 2 = 1)
    {t : ℝ} (ht : 0 ≤ t) :
    (X t).1 ^ 2 + (X t).2.1 ^ 2 ≤
      (lyapunovUpper P.Ω / lyapunovLower P.Ω) * ((X 0).1 ^ 2 + (X 0).2.1 ^ 2) +
        (lyapunovD P.c P.ω / (lyapunovLower P.Ω * lyapunovB)) * r ^ 2 := by
  have hbL : 0 < lyapunovB := by rw [lyapunovB]; positivity
  have hC_nn : 0 ≤ lyapunovD P.c P.ω * (P.p ^ 2 / P.γ) := by
    rw [lyapunovD]; exact mul_nonneg (by positivity) (div_nonneg (sq_nonneg _) P.hγ.le)
  have heps : |P.γ / 4| ≤ P.Ω / 2 := by rw [abs_of_pos (div_pos P.hγ (by norm_num))]; linarith
  have hb := lyapunov_Icc_AB_bound (by linarith : 0 < t + 1) (mul_pos P.hγ hbL) hC_nn heps
    (hX.mono Icc_subset_Ici_self) hC0.le
    (fun τ hτ hCτ ↦ by
      obtain ⟨v', hv', hle⟩ := lyapunovV_deriv_le_uniform hγ (hX.mono Icc_subset_Ici_self) hτ hCτ
      exact ⟨v', hv', by linarith⟩) ⟨ht, by linarith⟩
  have hratio : lyapunovD P.c P.ω * (P.p ^ 2 / P.γ) / (lyapunovLower P.Ω * (P.γ * lyapunovB)) =
      (lyapunovD P.c P.ω / (lyapunovLower P.Ω * lyapunovB)) * r ^ 2 := by
    rw [← hr, div_pow, sq_abs]; field_simp [(lyapunovLower_pos P.hΩ).ne', P.hγ.ne', hbL.ne']
  linarith

/-- Existential uniform a priori bound (`\ref{apr2}`, `\ref{apri}`) independent of
`γ ∈ (0, 2 * Ω]` and `p ∈ ℝ` for fixed ratio `|p| / γ = r`. -/
theorem exists_uniform_apriori_bound (Ω c ω r : ℝ) (hΩ : 0 < Ω) (hc : 0 < c) (hω : 0 < ω) :
    ∃ a₁ > 0, ∃ a₂ > 0, ∃ bL > 0, ∃ dL > 0,
      ∀ (P : MBEParams), P.Ω = Ω → P.c = c → P.ω = ω → P.γ ≤ 2 * Ω → |P.p| / P.γ = r →
        ∀ (A_ext : ℝ → ℝ) (X : ℝ → AmbientState),
          IsMBESolution P A_ext X → ‖(X 0).2.2.1‖ ^ 2 + ‖(X 0).2.2.2‖ ^ 2 = 1 →
          ∀ t ≥ 0, (X t).1 ^ 2 + (X t).2.1 ^ 2 ≤
            (a₂ / a₁) * ((X 0).1 ^ 2 + (X 0).2.1 ^ 2) + (dL / (a₁ * bL)) * r ^ 2 := by
  refine ⟨lyapunovLower Ω, lyapunovLower_pos hΩ, lyapunovUpper Ω, lyapunovUpper_pos Ω,
    lyapunovB, by rw [lyapunovB]; positivity, lyapunovD c ω, by rw [lyapunovD]; positivity, ?_⟩
  rintro P rfl rfl rfl hγ hr A_ext X hX hC0 t ht; exact apriori_AB_bound_uniform hγ hr hX hC0 ht

private lemma lyapunovV_deriv_le_fixed {P : MBEParams} {A_ext : ℝ → ℝ} {X : ℝ → AmbientState}
    {s : Set ℝ} (hX : IsMBESolutionOn P A_ext X s) {t : ℝ} (ht : t ∈ s)
    (hC : ‖(X t).2.2.1‖ ^ 2 + ‖(X t).2.2.2‖ ^ 2 ≤ 1) :
    ∃ v' : ℝ, HasDerivWithinAt (fun τ ↦ lyapunovV P (lyapunovEps P) (X τ).1 (X τ).2.1) v' s t ∧
      v' ≤ -(lyapunovEps P / 3) * lyapunovV P (lyapunovEps P) (X t).1 (X t).2.1 +
        lyapunovD P.c P.ω * (P.p ^ 2 / P.γ) := by
  refine ⟨_, hasDerivWithinAt_lyapunovV_of_isMBESolutionOn hX ht (lyapunovEps P), ?_⟩
  have hγ := P.hγ; have hΩ := P.hΩ
  have heps_γ : lyapunovEps P ≤ P.γ / 4 := by rw [lyapunovEps_def]; exact min_le_left _ _
  have heps_Ω : lyapunovEps P ≤ P.Ω / 2 := by
    rw [lyapunovEps_def]; exact (min_le_right _ _).trans (min_le_left _ _)
  have heps_Ωγ : lyapunovEps P ≤ P.Ω ^ 2 / (2 * P.γ) := by
    rw [lyapunovEps_def]; exact (min_le_right _ _).trans (min_le_right _ _)
  set eps := lyapunovEps P; set A := (X t).1; set B := (X t).2.1
  have heps_pos := lyapunovEps_pos P
  have heps_abs : |eps| ≤ P.Ω / 2 := by rw [abs_of_pos heps_pos]; exact heps_Ω
  have h1 : eps * (2 * P.γ) ≤ P.Ω ^ 2 := (le_div_iff₀ (by positivity : 0 < 2 * P.γ)).mp heps_Ωγ
  have h0 : 0 ≤ eps * P.γ := mul_nonneg heps_pos.le P.hγ.le
  have h2 : eps * P.γ ≤ P.Ω ^ 2 / 2 := by linarith [show eps * (2 * P.γ) = 2 * (eps * P.γ) by ring]
  have h_quad : -(P.γ - eps) * B ^ 2 - eps * P.Ω ^ 2 * A ^ 2 - eps * P.γ * A * B ≤
      -(P.γ / 4) * B ^ 2 - (eps / 2) * P.Ω ^ 2 * A ^ 2 := by
    have hsq1 : 0 ≤ (P.γ / 4) * (B + 2 * eps * A) ^ 2 := by positivity
    have hsq2 : 0 ≤ (P.γ / 2 - eps) * B ^ 2 := mul_nonneg (by linarith) (sq_nonneg B)
    have hsq3 : 0 ≤ eps * (P.Ω ^ 2 / 2 - eps * P.γ) * A ^ 2 :=
      mul_nonneg (mul_nonneg heps_pos.le (by linarith)) (sq_nonneg A)
    linarith [show -(P.γ / 4) * B ^ 2 - (eps / 2) * P.Ω ^ 2 * A ^ 2 -
        (-(P.γ - eps) * B ^ 2 - eps * P.Ω ^ 2 * A ^ 2 - eps * P.γ * A * B) =
        (P.γ / 4) * (B + 2 * eps * A) ^ 2 + (P.γ / 2 - eps) * B ^ 2 +
          eps * (P.Ω ^ 2 / 2 - eps * P.γ) * A ^ 2 by ring]
  have h_diss : -(P.γ / 8) * B ^ 2 - (eps / 4) * P.Ω ^ 2 * A ^ 2 ≤
      -(eps / 3) * lyapunovV P eps A B := by
    have hV : (eps / 3) * lyapunovV P eps A B ≤ (eps / 4) * P.Ω ^ 2 * A ^ 2 + (eps / 4) * B ^ 2 :=
      (mul_le_mul_of_nonneg_left ((lyapunovV_bounds P heps_abs A B).2.1.trans_eq
        (by rw [maxwellEnergy_def])) (by positivity : 0 ≤ eps / 3)).trans_eq (by ring)
    linarith [mul_le_mul_of_nonneg_right (by linarith : eps / 4 ≤ P.γ / 8) (sq_nonneg B)]
  have heps_le : eps ≤ P.Ω ^ 2 / P.γ := (le_div_iff₀ P.hγ).mpr (by linarith [sq_nonneg P.Ω])
  have h_src := lyapunov_source_quad_bound P hC (eps := eps) (A := A) (B := B)
    (μA := eps / 4) heps_pos.le heps_le le_rfl
  linarith

/-- Fixed-`γ` a priori bound constant for `A(t)² + B(t)²`, valid for arbitrary `P : MBEParams`. -/
noncomputable def aprioriABBoundFixed (P : MBEParams) (A₀ B₀ : ℝ) : ℝ :=
  (lyapunovUpper P.Ω / lyapunovLower P.Ω) * (A₀ ^ 2 + B₀ ^ 2) +
    (lyapunovD P.c P.ω * (P.p ^ 2 / P.γ)) / (lyapunovLower P.Ω * (lyapunovEps P / 3))
lemma aprioriABBoundFixed_def (P : MBEParams) (A₀ B₀ : ℝ) :
    aprioriABBoundFixed P A₀ B₀ =
      (lyapunovUpper P.Ω / lyapunovLower P.Ω) * (A₀ ^ 2 + B₀ ^ 2) +
        (lyapunovD P.c P.ω * (P.p ^ 2 / P.γ)) / (lyapunovLower P.Ω * (lyapunovEps P / 3)) := rfl

private lemma sq_sum_le_aprioriABBoundFixed (P : MBEParams) (A₀ B₀ : ℝ) :
    A₀ ^ 2 + B₀ ^ 2 ≤ aprioriABBoundFixed P A₀ B₀ := by
  have ha₁ := lyapunovLower_pos P.hΩ; have heps := lyapunovEps_pos P
  have hratio : 1 ≤ lyapunovUpper P.Ω / lyapunovLower P.Ω := by
    rw [one_le_div ha₁, lyapunovLower, lyapunovUpper]
    linarith [min_le_left (P.Ω ^ 2) 1, le_max_left (P.Ω ^ 2) 1,
      le_min (sq_nonneg P.Ω) zero_le_one]
  have hsrc : 0 ≤ (lyapunovD P.c P.ω * (P.p ^ 2 / P.γ)) /
      (lyapunovLower P.Ω * (lyapunovEps P / 3)) := by
    rw [lyapunovD]; exact div_nonneg (mul_nonneg (by positivity) (div_nonneg (sq_nonneg _) P.hγ.le))
      (mul_pos ha₁ (div_pos heps (by norm_num))).le
  linarith [mul_le_mul_of_nonneg_right hratio (add_nonneg (sq_nonneg A₀) (sq_nonneg B₀)),
    aprioriABBoundFixed_def P A₀ B₀]

/-- Fixed-`γ` a priori bound on `[0, T]` for any `P : MBEParams` (including `γ > 2 * Ω`). -/
theorem apriori_AB_bound_fixed_Icc {P : MBEParams} {A_ext : ℝ → ℝ} {X : ℝ → AmbientState}
    {T : ℝ} (hT : 0 < T) (hX : IsMBESolutionOn P A_ext X (Icc 0 T))
    (hC0 : ‖(X 0).2.2.1‖ ^ 2 + ‖(X 0).2.2.2‖ ^ 2 ≤ 1) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (X t).1 ^ 2 + (X t).2.1 ^ 2 ≤ aprioriABBoundFixed P (X 0).1 (X 0).2.1 := by
  have heps_abs : |lyapunovEps P| ≤ P.Ω / 2 := by
    rw [abs_of_pos (lyapunovEps_pos P), lyapunovEps_def]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hC_nn : 0 ≤ lyapunovD P.c P.ω * (P.p ^ 2 / P.γ) := by
    rw [lyapunovD]; exact mul_nonneg (by positivity) (div_nonneg (sq_nonneg _) P.hγ.le)
  have hb := lyapunov_Icc_AB_bound hT (div_pos (lyapunovEps_pos P) (by norm_num)) hC_nn heps_abs
    hX hC0 (fun τ hτ hCτ ↦ lyapunovV_deriv_le_fixed hX hτ hCτ) ht
  simpa only [aprioriABBoundFixed_def] using hb

/-- Fixed-`γ` global a priori bound on `[0, ∞)` for any `P : MBEParams`. -/
theorem apriori_AB_bound_fixed {P : MBEParams} {A_ext : ℝ → ℝ} {X : ℝ → AmbientState}
    (hX : IsMBESolution P A_ext X) (hC0 : ‖(X 0).2.2.1‖ ^ 2 + ‖(X 0).2.2.2‖ ^ 2 ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) :
    (X t).1 ^ 2 + (X t).2.1 ^ 2 ≤ aprioriABBoundFixed P (X 0).1 (X 0).2.1 :=
  apriori_AB_bound_fixed_Icc (by linarith : 0 < t + 1)
    (hX.mono Icc_subset_Ici_self) hC0 ⟨ht, by linarith⟩

/-- Cutoff radius `R = 2 + aprioriABBoundFixed P X₀.A X₀.B` strictly dominating `‖X(t)‖`. -/
noncomputable def mbeCutoffRadius (P : MBEParams) (X₀ : PhasePoint) : ℝ :=
  2 + aprioriABBoundFixed P X₀.A X₀.B
lemma mbeCutoffRadius_def (P : MBEParams) (X₀ : PhasePoint) :
    mbeCutoffRadius P X₀ = 2 + aprioriABBoundFixed P X₀.A X₀.B := rfl

private lemma mbeCutoffRadius_pos (P : MBEParams) (X₀ : PhasePoint) : 0 < mbeCutoffRadius P X₀ := by
  have h := (add_nonneg (sq_nonneg X₀.A) (sq_nonneg X₀.B)).trans
    (sq_sum_le_aprioriABBoundFixed P X₀.A X₀.B)
  rw [mbeCutoffRadius_def]; linarith

private lemma norm_ambient_lt_mbeCutoffRadius {P : MBEParams} {X₀ : PhasePoint} {X : AmbientState}
    (hAB : X.1 ^ 2 + X.2.1 ^ 2 ≤ aprioriABBoundFixed P X₀.A X₀.B)
    (hC : ‖X.2.2.1‖ ^ 2 + ‖X.2.2.2‖ ^ 2 ≤ 1) : ‖X‖ < mbeCutoffRadius P X₀ := by
  have habs (x : ℝ) : |x| ≤ 1 + x ^ 2 := by
    have hsq : 0 ≤ (|x| - 1) ^ 2 := sq_nonneg _; have hnn := abs_nonneg x
    linarith [show (|x| - 1) ^ 2 = x ^ 2 - 2 * |x| + 1 by rw [sub_sq, sq_abs]; ring]
  have hC₁ : ‖X.2.2.1‖ ≤ 1 := by
    by_contra h; have h1 := not_le.mp h
    linarith [sq_nonneg ‖X.2.2.2‖, show 1 < ‖X.2.2.1‖ ^ 2 by nlinarith [norm_nonneg X.2.2.1]]
  have hC₂ : ‖X.2.2.2‖ ≤ 1 := by
    by_contra h; have h1 := not_le.mp h
    linarith [sq_nonneg ‖X.2.2.1‖, show 1 < ‖X.2.2.2‖ ^ 2 by nlinarith [norm_nonneg X.2.2.2]]
  have h0 : 0 ≤ aprioriABBoundFixed P X₀.A X₀.B :=
    (add_nonneg (sq_nonneg X₀.A) (sq_nonneg X₀.B)).trans
      (sq_sum_le_aprioriABBoundFixed P X₀.A X₀.B)
  have hle : ‖X‖ ≤ 1 + aprioriABBoundFixed P X₀.A X₀.B := by
    simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff]
    exact ⟨(habs X.1).trans (by linarith [sq_nonneg X.2.1]),
      (habs X.2.1).trans (by linarith [sq_nonneg X.1]), hC₁.trans (by linarith),
      hC₂.trans (by linarith)⟩
  rw [mbeCutoffRadius_def]; linarith

/-- Radially truncated Maxwell--Bloch vector field using `TauCeti.radialRetraction R`. -/
noncomputable def mbeTruncField (P : MBEParams) (A_ext : ℝ → ℝ) (R t : ℝ)
    (X : AmbientState) : AmbientState :=
  mbeField P A_ext t (TauCeti.radialRetraction R X)
lemma mbeTruncField_def (P : MBEParams) (A_ext : ℝ → ℝ) (R t : ℝ) (X : AmbientState) :
    mbeTruncField P A_ext R t X = mbeField P A_ext t (TauCeti.radialRetraction R X) := rfl

private lemma continuousOn_mbeTruncField {P : MBEParams} {A_ext : ℝ → ℝ}
    (hA_ext : ContinuousOn A_ext (Ici 0)) {R T : ℝ} (hR : 0 ≤ R) :
    ContinuousOn (Function.uncurry (mbeTruncField P A_ext R)) (Icc 0 T ×ˢ univ) := by
  let g : ℝ × AmbientState → AmbientState := fun p ↦ TauCeti.radialRetraction R p.2
  have hg : Continuous g :=
    (TauCeti.lipschitzWith_radialRetraction hR).continuous.comp continuous_snd
  have ha : ContinuousOn (fun p : ℝ × AmbientState ↦ A_ext p.1) (Icc 0 T ×ˢ univ) :=
    (hA_ext.mono Icc_subset_Ici_self).comp continuousOn_fst fun _ hp ↦ hp.1
  have hcur : Continuous (fun X : AmbientState ↦ current P X.2.2.1 X.2.2.2) := by
    unfold current; fun_prop
  have h2 : Continuous (fun p : ℝ × AmbientState ↦
      -P.Ω ^ 2 * (g p).1 - P.γ * (g p).2.1 + P.c * current P (g p).2.2.1 (g p).2.2.2) :=
    (((continuous_const (y := -P.Ω ^ 2)).mul hg.fst).sub
      ((continuous_const (y := P.γ)).mul hg.snd.fst)).add
      ((continuous_const (y := P.c)).mul (hcur.comp hg))
  have hcoup : ContinuousOn (fun p : ℝ × AmbientState ↦
      ((coupling P A_ext (g p).1 p.1 / P.hbar : ℝ) : ℂ)) (Icc 0 T ×ˢ univ) :=
    Complex.continuous_ofReal.comp_continuousOn
      ((continuousOn_const.mul (hg.fst.continuousOn.add ha)).div_const P.hbar)
  have h3 : ContinuousOn (fun p : ℝ × AmbientState ↦ -Complex.I * (P.ω₁ : ℂ) * (g p).2.2.1 +
      ((coupling P A_ext (g p).1 p.1 / P.hbar : ℝ) : ℂ) * (g p).2.2.2) (Icc 0 T ×ˢ univ) :=
    ((continuous_const (y := -Complex.I * (P.ω₁ : ℂ))).mul hg.snd.snd.fst).continuousOn.add
      (hcoup.mul hg.snd.snd.snd.continuousOn)
  have h4 : ContinuousOn (fun p : ℝ × AmbientState ↦ -Complex.I * (P.ω₂ : ℂ) * (g p).2.2.2 -
      ((coupling P A_ext (g p).1 p.1 / P.hbar : ℝ) : ℂ) * (g p).2.2.1) (Icc 0 T ×ˢ univ) :=
    ((continuous_const (y := -Complex.I * (P.ω₂ : ℂ))).mul hg.snd.snd.snd).continuousOn.sub
      (hcoup.mul hg.snd.snd.fst.continuousOn)
  exact (hg.snd.fst.continuousOn.prodMk (h2.continuousOn.prodMk (h3.prodMk h4))).congr
    fun _ _ ↦ rfl

private lemma coupling_sub_norm_le {P : MBEParams} {A_ext : ℝ → ℝ} {t R M d : ℝ}
    (hA : |A_ext t| ≤ M) {U₁ V₁ : ℝ} {W₁ W₂ : ℂ} (hV₁ : |V₁| ≤ R) (hW₁ : ‖W₁‖ ≤ R)
    (hUV : |U₁ - V₁| ≤ d) (hW : ‖W₁ - W₂‖ ≤ d) (hd : 0 ≤ d) :
    ‖((coupling P A_ext U₁ t / P.hbar : ℝ) : ℂ) * W₁ -
      ((coupling P A_ext V₁ t / P.hbar : ℝ) : ℂ) * W₂‖ ≤ |P.b| * (2 * R + M) * d := by
  have hsp : ((coupling P A_ext U₁ t / P.hbar : ℝ) : ℂ) * W₁ -
      ((coupling P A_ext V₁ t / P.hbar : ℝ) : ℂ) * W₂ =
      (P.b : ℂ) * (((U₁ - V₁ : ℝ) : ℂ) * W₁ + ((V₁ + A_ext t : ℝ) : ℂ) * (W₁ - W₂)) := by
    simp only [coupling_def, MBEParams.b_def]; push_cast; ring
  rw [hsp, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc _ ≤ ‖((U₁ - V₁ : ℝ) : ℂ) * W₁‖ + ‖((V₁ + A_ext t : ℝ) : ℂ) * (W₁ - W₂)‖ := norm_add_le _ _
    _ = |U₁ - V₁| * ‖W₁‖ + |V₁ + A_ext t| * ‖W₁ - W₂‖ := by
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ d * R + (|V₁| + |A_ext t|) * d :=
        add_le_add (mul_le_mul hUV hW₁ (norm_nonneg _) hd)
          (mul_le_mul (abs_add_le _ _) hW (norm_nonneg _) (by positivity))
    _ ≤ (2 * R + M) * d := by
        have hR : 0 ≤ R := (abs_nonneg V₁).trans hV₁
        linarith [mul_le_mul_of_nonneg_right (by linarith : R + (|V₁| + |A_ext t|) ≤ 2 * R + M) hd]

private lemma schrodinger_sub_norm_le {P : MBEParams} {A_ext : ℝ → ℝ} {t R M d ω K₀ : ℝ}
    (σ : ℝ) (hσ : |σ| = 1) (hA : |A_ext t| ≤ M) {U₁ V₁ : ℝ} {W₁ W₂ Z₁ Z₂ : ℂ}
    (hV₁ : |V₁| ≤ R) (hZ₁ : ‖Z₁‖ ≤ R) (hUV : |U₁ - V₁| ≤ d) (hW : ‖W₁ - W₂‖ ≤ d)
    (hZ : ‖Z₁ - Z₂‖ ≤ d) (hd : 0 ≤ d) (hωK : |ω| + |P.b| * (2 * R + M) ≤ K₀) :
    ‖(-Complex.I * (ω : ℂ) * W₁ + (σ : ℂ) * (((coupling P A_ext U₁ t / P.hbar : ℝ) : ℂ) * Z₁)) -
      (-Complex.I * (ω : ℂ) * W₂ +
        (σ : ℂ) * (((coupling P A_ext V₁ t / P.hbar : ℝ) : ℂ) * Z₂))‖ ≤ K₀ * d := by
  have hsp : (-Complex.I * (ω : ℂ) * W₁ +
      (σ : ℂ) * (((coupling P A_ext U₁ t / P.hbar : ℝ) : ℂ) * Z₁)) -
      (-Complex.I * (ω : ℂ) * W₂ +
        (σ : ℂ) * (((coupling P A_ext V₁ t / P.hbar : ℝ) : ℂ) * Z₂)) =
      -Complex.I * (ω : ℂ) * (W₁ - W₂) + (σ : ℂ) *
        (((coupling P A_ext U₁ t / P.hbar : ℝ) : ℂ) * Z₁ -
          ((coupling P A_ext V₁ t / P.hbar : ℝ) : ℂ) * Z₂) := by ring
  have h1 : ‖-Complex.I * (ω : ℂ) * (W₁ - W₂)‖ ≤ |ω| * d := by
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hW (abs_nonneg _)
  have h2 : ‖(σ : ℂ) * (((coupling P A_ext U₁ t / P.hbar : ℝ) : ℂ) * Z₁ -
      ((coupling P A_ext V₁ t / P.hbar : ℝ) : ℂ) * Z₂)‖ ≤ |P.b| * (2 * R + M) * d := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hσ, one_mul]
    exact coupling_sub_norm_le hA hV₁ hZ₁ hUV hZ hd
  rw [hsp]
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans (by
    rw [← add_mul]; exact mul_le_mul_of_nonneg_right hωK hd))

private lemma exists_lipschitz_mbeTruncField {P : MBEParams} {A_ext : ℝ → ℝ}
    (hA_ext : ContinuousOn A_ext (Ici 0)) {R T : ℝ} (hR : 0 ≤ R) :
    ∃ K : ℝ, ∀ t ∈ Icc 0 T, ∀ X Y : AmbientState,
      ‖mbeTruncField P A_ext R t X - mbeTruncField P A_ext R t Y‖ ≤ K * ‖X - Y‖ := by
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T)
    (f := A_ext) (hA_ext.mono Icc_subset_Ici_self)
  set M := max M₀ 0; have hM_nn : 0 ≤ M := le_max_right M₀ 0
  have hM_bd : ∀ t ∈ Icc 0 T, |A_ext t| ≤ M := fun t ht ↦
    le_trans (by simpa [Real.norm_eq_abs] using hM₀ t ht) (le_max_left M₀ 0)
  have hc := P.hc
  let K₀ : ℝ := 1 + P.Ω ^ 2 + P.γ + 4 * P.c * |P.vka| * R +
    |P.ω₁| + |P.ω₂| + |P.b| * (2 * R + M)
  have hpos : 0 ≤ 4 * P.c * |P.vka| * R ∧ 0 ≤ |P.b| * (2 * R + M) :=
    ⟨mul_nonneg (mul_nonneg (mul_nonneg zero_le_four P.hc.le) (abs_nonneg _)) hR,
     mul_nonneg (abs_nonneg _) (by linarith)⟩
  have hK₀_nn : 0 ≤ K₀ := by
    dsimp [K₀]; linarith [sq_nonneg P.Ω, P.hγ.le, hpos.1, abs_nonneg P.ω₁, abs_nonneg P.ω₂, hpos.2]
  refine ⟨((K₀.toNNReal * 2 : ℝ≥0) : ℝ), fun t ht X Y ↦ ?_⟩
  have hLipOn : LipschitzOnWith K₀.toNNReal (mbeField P A_ext t) (closedBall 0 R) := by
    refine LipschitzOnWith.of_dist_le_mul fun U hU V hV ↦ ?_
    rw [Real.coe_toNNReal K₀ hK₀_nn, dist_eq_norm, dist_eq_norm]
    have hU' := mem_closedBall_zero_iff.mp hU; have hV' := mem_closedBall_zero_iff.mp hV
    have hU3 : ‖U.2.2.1‖ ≤ R :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hU'
    have hU4 : ‖U.2.2.2‖ ≤ R :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hU'
    have hV1 : |V.1| ≤ R := (le_max_left _ _).trans hV'
    have hV3 : ‖V.2.2.1‖ ≤ R :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hV'
    have hd1 : |U.1 - V.1| ≤ ‖U - V‖ := le_max_left _ _
    have hd2 : |U.2.1 - V.2.1| ≤ ‖U - V‖ := (le_max_left _ _).trans (le_max_right _ _)
    have hd3 : ‖U.2.2.1 - V.2.2.1‖ ≤ ‖U - V‖ :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hd4 : ‖U.2.2.2 - V.2.2.2‖ ≤ ‖U - V‖ :=
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hc1 : |U.2.1 - V.2.1| ≤ K₀ * ‖U - V‖ := hd2.trans (le_mul_of_one_le_left (norm_nonneg _)
      (by dsimp [K₀]; linarith [sq_nonneg P.Ω, P.hγ.le, hpos.1, abs_nonneg P.ω₁,
        abs_nonneg P.ω₂, hpos.2]))
    have him : |(starRingEnd ℂ U.2.2.1 * U.2.2.2).im -
        (starRingEnd ℂ V.2.2.1 * V.2.2.2).im| ≤ 2 * R * ‖U - V‖ := by
      have hsp : starRingEnd ℂ U.2.2.1 * U.2.2.2 - starRingEnd ℂ V.2.2.1 * V.2.2.2 =
          starRingEnd ℂ (U.2.2.1 - V.2.2.1) * U.2.2.2 +
            starRingEnd ℂ V.2.2.1 * (U.2.2.2 - V.2.2.2) := by simp only [map_sub]; ring
      calc _ = |(starRingEnd ℂ U.2.2.1 * U.2.2.2 - starRingEnd ℂ V.2.2.1 * V.2.2.2).im| := by simp
        _ ≤ ‖starRingEnd ℂ (U.2.2.1 - V.2.2.1) * U.2.2.2‖ +
              ‖starRingEnd ℂ V.2.2.1 * (U.2.2.2 - V.2.2.2)‖ :=
            (Complex.abs_im_le_norm _).trans (by rw [hsp]; exact norm_add_le _ _)
        _ ≤ ‖U - V‖ * R + R * ‖U - V‖ := by
            simp only [norm_mul, Complex.norm_conj]
            exact add_le_add (mul_le_mul hd3 hU4 (norm_nonneg _) (norm_nonneg _))
              (mul_le_mul hV3 hd4 (norm_nonneg _) hR)
        _ = 2 * R * ‖U - V‖ := by ring
    have hc2 : |(-P.Ω ^ 2 * U.1 - P.γ * U.2.1 + P.c * current P U.2.2.1 U.2.2.2) -
        (-P.Ω ^ 2 * V.1 - P.γ * V.2.1 + P.c * current P V.2.2.1 V.2.2.2)| ≤ K₀ * ‖U - V‖ := by
      rw [show (-P.Ω ^ 2 * U.1 - P.γ * U.2.1 + P.c * current P U.2.2.1 U.2.2.2) -
          (-P.Ω ^ 2 * V.1 - P.γ * V.2.1 + P.c * current P V.2.2.1 V.2.2.2) =
          -(P.Ω ^ 2 * (U.1 - V.1)) - P.γ * (U.2.1 - V.2.1) + 2 * P.c * P.vka *
            ((starRingEnd ℂ U.2.2.1 * U.2.2.2).im - (starRingEnd ℂ V.2.2.1 * V.2.2.2).im) by
        simp [current_def]; ring]
      have h12 : |-(P.Ω ^ 2 * (U.1 - V.1)) - P.γ * (U.2.1 - V.2.1)| ≤
          (P.Ω ^ 2 + P.γ) * ‖U - V‖ := (abs_sub _ _).trans (by
        rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos P.hγ]
        linarith [mul_le_mul_of_nonneg_left hd1 (sq_nonneg P.Ω),
          mul_le_mul_of_nonneg_left hd2 P.hγ.le])
      have hcur : |2 * P.c * P.vka * ((starRingEnd ℂ U.2.2.1 * U.2.2.2).im -
          (starRingEnd ℂ V.2.2.1 * V.2.2.2).im)| ≤ (4 * P.c * |P.vka| * R) * ‖U - V‖ := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg zero_le_two, abs_of_pos P.hc]
        exact (mul_le_mul_of_nonneg_left him (by positivity)).trans_eq (by ring)
      have hK2 : P.Ω ^ 2 + P.γ + 4 * P.c * |P.vka| * R ≤ K₀ := by
        dsimp [K₀]; linarith [abs_nonneg P.ω₁, abs_nonneg P.ω₂, hpos.2]
      exact (abs_add_le _ _).trans ((add_le_add h12 hcur).trans (by
        rw [← add_mul]; exact mul_le_mul_of_nonneg_right hK2 (norm_nonneg _)))
    have hc3 := schrodinger_sub_norm_le (P := P) (ω := P.ω₁) (K₀ := K₀) 1 (by norm_num)
      (hM_bd t ht) hV1 hU4 hd1 hd3 hd4 (norm_nonneg _)
      (by dsimp [K₀]; linarith [sq_nonneg P.Ω, P.hγ.le, hpos.1, abs_nonneg P.ω₂])
    have hc4 := schrodinger_sub_norm_le (P := P) (ω := P.ω₂) (K₀ := K₀) (-1) (by norm_num)
      (hM_bd t ht) hV1 hU3 hd1 hd4 hd3 (norm_nonneg _)
      (by dsimp [K₀]; linarith [sq_nonneg P.Ω, P.hγ.le, hpos.1, abs_nonneg P.ω₁])
    simp only [Complex.ofReal_one, one_mul, Complex.ofReal_neg, neg_one_mul,
      ← sub_eq_add_neg] at hc3 hc4
    rw [mbeField_def, mbeField_def]
    refine max_le hc1 (max_le hc2 (max_le hc3 hc4))
  simpa only [dist_eq_norm, Function.comp_apply, mbeTruncField_def] using
    (hLipOn.comp_radialRetraction hR).dist_le_mul X Y

/-- Truncated flow on `[0, T]` used to construct `mbeSol`. -/
noncomputable def mbeTruncFlow (P : MBEParams) (A_ext : ℝ → ℝ) (X₀ : PhasePoint)
    (T : ℝ) : ℝ → AmbientState :=
  ODE.nonautFlow (mbeTruncField P A_ext (mbeCutoffRadius P X₀)) 0 T 0 X₀.toAmbient

private lemma mbeTruncFlow_props {P : MBEParams} {A_ext : ℝ → ℝ}
    (hA_ext : ContinuousOn A_ext (Ici 0)) (X₀ : PhasePoint) {T : ℝ} (hT : 0 ≤ T) :
    ContinuousOn (mbeTruncFlow P A_ext X₀ T) (Icc 0 T) ∧
    mbeTruncFlow P A_ext X₀ T 0 = X₀.toAmbient ∧
    (∀ t ∈ Icc 0 T, HasDerivWithinAt (mbeTruncFlow P A_ext X₀ T)
      (mbeTruncField P A_ext (mbeCutoffRadius P X₀) t (mbeTruncFlow P A_ext X₀ T t)) (Icc 0 T) t) ∧
    (∃ K : ℝ, ∀ t ∈ Icc 0 T, ∀ X Y,
      ‖mbeTruncField P A_ext (mbeCutoffRadius P X₀) t X -
        mbeTruncField P A_ext (mbeCutoffRadius P X₀) t Y‖ ≤ K * ‖X - Y‖) := by
  have hR_pos := mbeCutoffRadius_pos P X₀
  have hF_cont := continuousOn_mbeTruncField (P := P) hA_ext (T := T) hR_pos.le
  obtain ⟨K, hF_lip⟩ := exists_lipschitz_mbeTruncField (P := P) hA_ext (T := T) hR_pos.le
  have ht0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  exact ⟨ODE.continuousOn_nonautFlow ht0 hF_cont hF_lip _, ODE.nonautFlow_init _ ht0 _,
    fun t ht ↦ ODE.hasDerivWithinAt_nonautFlow ht0 hF_cont hF_lip _ ht, K, hF_lip⟩

private lemma norm_mbeTruncFlow_lt {P : MBEParams} {A_ext : ℝ → ℝ}
    (hA_ext : ContinuousOn A_ext (Ici 0)) (X₀ : PhasePoint) {T : ℝ} (hT : 0 < T) :
    ∀ t ∈ Icc 0 T, ‖mbeTruncFlow P A_ext X₀ T t‖ < mbeCutoffRadius P X₀ := by
  let R := mbeCutoffRadius P X₀; let Y := mbeTruncFlow P A_ext X₀ T
  obtain ⟨hY_cont, hY0, hY_deriv, _⟩ := mbeTruncFlow_props hA_ext X₀ hT.le
  have hY0_lt : ‖Y 0‖ < R := by
    dsimp only [Y]; rw [hY0]
    exact norm_ambient_lt_mbeCutoffRadius (sq_sum_le_aprioriABBoundFixed P X₀.A X₀.B)
      (by simpa using X₀.normSq_C_eq_one.le)
  intro t ht; by_contra hnot
  let S : Set ℝ := {s ∈ Icc 0 T | R ≤ ‖Y s‖}
  have hS_closed : IsClosed S :=
    hY_cont.norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  let tstar := sInf S
  have hmem : tstar ∈ S := hS_closed.csInf_mem ⟨t, ht, not_lt.mp hnot⟩ ⟨0, fun _ hs ↦ hs.1.1⟩
  have htstar_pos : 0 < tstar := lt_of_le_of_ne hmem.1.1 fun h0 ↦ by linarith [hmem.2, h0 ▸ hY0_lt]
  have hlt_before : ∀ s ∈ Ico 0 tstar, ‖Y s‖ < R := fun s hs ↦ by
    by_contra hns; exact (not_le_of_gt hs.2)
      (csInf_le ⟨0, fun _ h ↦ h.1.1⟩ ⟨⟨hs.1, hs.2.le.trans hmem.1.2⟩, not_lt.mp hns⟩)
  have hle_on : ∀ s ∈ Icc 0 tstar, ‖Y s‖ ≤ R := fun s hs ↦ by
    rcases hs.2.eq_or_lt with hst_eq | hst
    · rw [hst_eq]
      have hne : (𝓝[Ico 0 tstar] tstar).NeBot := by
        rw [nhdsWithin_Ico_eq_nhdsLT htstar_pos]; infer_instance
      exact le_of_tendsto ((hY_cont.norm tstar hmem.1).mono
        (Ico_subset_Icc_self.trans (Icc_subset_Icc_right hmem.1.2)))
        (eventually_nhdsWithin_of_forall fun τ hτ ↦ (hlt_before τ hτ).le)
    · exact (hlt_before s ⟨hs.1, hst⟩).le
  have hsol : IsMBESolutionOn P A_ext Y (Icc 0 tstar) := fun s hs ↦ by
    have hd := (hY_deriv s (Icc_subset_Icc_right hmem.1.2 hs)).mono (Icc_subset_Icc_right hmem.1.2)
    rwa [mbeTruncField_def, TauCeti.radialRetraction_of_norm_le (hle_on s hs)] at hd
  have hC_tstar : ‖(Y tstar).2.2.1‖ ^ 2 + ‖(Y tstar).2.2.2‖ ^ 2 ≤ 1 := by
    rw [normSq_C_eq_of_isMBESolutionOn hsol (convex_Icc 0 tstar) ⟨le_rfl, htstar_pos.le⟩
      ⟨htstar_pos.le, le_rfl⟩]; dsimp only [Y]; rw [hY0]; simpa using X₀.normSq_C_eq_one.le
  have hAB_tstar : (Y tstar).1 ^ 2 + (Y tstar).2.1 ^ 2 ≤ aprioriABBoundFixed P X₀.A X₀.B := by
    have h0_C : ‖(Y 0).2.2.1‖ ^ 2 + ‖(Y 0).2.2.2‖ ^ 2 ≤ 1 := by
      dsimp only [Y]; rw [hY0]; simpa using X₀.normSq_C_eq_one.le
    have hAB := apriori_AB_bound_fixed_Icc htstar_pos hsol h0_C ⟨htstar_pos.le, le_rfl⟩
    dsimp only [Y] at hAB ⊢
    simpa only [hY0, PhasePoint.toAmbient_fst, PhasePoint.toAmbient_snd_fst] using hAB
  linarith [norm_ambient_lt_mbeCutoffRadius hAB_tstar hC_tstar, hmem.2]

/-- Canonical global Maxwell--Bloch solution curve `t ↦ X(t)` starting at `X₀ : PhasePoint`. -/
noncomputable def mbeSol (P : MBEParams) (A_ext : ℝ → ℝ) (X₀ : PhasePoint) (t : ℝ) :
    AmbientState := mbeTruncFlow P A_ext X₀ (max t 0 + 1) t
lemma mbeSol_def (P : MBEParams) (A_ext : ℝ → ℝ) (X₀ : PhasePoint) (t : ℝ) :
    mbeSol P A_ext X₀ t = ODE.nonautFlow (mbeTruncField P A_ext (mbeCutoffRadius P X₀))
      0 (max t 0 + 1) 0 X₀.toAmbient t := rfl

/-- Initial condition `mbeSol P A_ext X₀ 0 = X₀.toAmbient`. -/
@[simp, grind =]
theorem mbeSol_zero (P : MBEParams) (A_ext : ℝ → ℝ) (X₀ : PhasePoint) :
    mbeSol P A_ext X₀ 0 = X₀.toAmbient := by
  rw [mbeSol_def, max_self, zero_add]; exact ODE.nonautFlow_init _ ⟨le_rfl, zero_le_one⟩ _

private lemma mbeTruncFlow_congr {P : MBEParams} {A_ext : ℝ → ℝ}
    (hA_ext : ContinuousOn A_ext (Ici 0)) (X₀ : PhasePoint) {T₁ T₂ t : ℝ}
    (ht1 : t ∈ Icc 0 T₁) (ht2 : t ∈ Icc 0 T₂) :
    mbeTruncFlow P A_ext X₀ T₁ t = mbeTruncFlow P A_ext X₀ T₂ t := by
  let R := mbeCutoffRadius P X₀; let T := min T₁ T₂
  have hR_pos := mbeCutoffRadius_pos P X₀
  have htT : t ∈ Icc 0 T := ⟨ht1.1, le_min ht1.2 ht2.2⟩
  have hT0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, htT.1.trans htT.2⟩
  have hF_cont := continuousOn_mbeTruncField (P := P) hA_ext (T := T) hR_pos.le
  obtain ⟨K, hF_lip⟩ := exists_lipschitz_mbeTruncField (P := P) hA_ext (T := T) hR_pos.le
  have hagree (U : ℝ) (hTU : T ≤ U) :
      EqOn (mbeTruncFlow P A_ext X₀ U) (mbeTruncFlow P A_ext X₀ T) (Icc 0 T) := by
    obtain ⟨hU_cont, hU0, hU_deriv, _⟩ := mbeTruncFlow_props hA_ext X₀ (hT0.2.trans hTU)
    exact ODE.eq_nonautFlow_of_hasDerivAt hT0 hF_cont hF_lip
      (hU_cont.mono (Icc_subset_Icc_right hTU)) hU0 fun τ hτ ↦
      (hU_deriv τ ⟨hτ.1.le, hτ.2.le.trans hTU⟩).hasDerivAt (Icc_mem_nhds hτ.1 (hτ.2.trans_le hTU))
  rw [hagree T₁ (min_le_left _ _) htT, hagree T₂ (min_le_right _ _) htT]

/-- `mbeSol` coincides with `mbeTruncFlow` on `[0, T]` for every `T ≥ t ≥ 0`. -/
theorem mbeSol_eq_truncFlow {P : MBEParams} {A_ext : ℝ → ℝ}
    (hA_ext : ContinuousOn A_ext (Ici 0)) (X₀ : PhasePoint) {T t : ℝ} (ht : t ∈ Icc 0 T) :
    mbeSol P A_ext X₀ t = mbeTruncFlow P A_ext X₀ T t :=
  mbeTruncFlow_congr hA_ext X₀ ⟨ht.1, by linarith [le_max_left t 0]⟩ ht

/-- Global existence: `mbeSol P A_ext X₀` solves the Maxwell--Bloch equations on `[0, ∞)`. -/
theorem isMBESolution_mbeSol {P : MBEParams} {A_ext : ℝ → ℝ}
    (hA_ext : ContinuousOn A_ext (Ici 0)) (X₀ : PhasePoint) :
    IsMBESolution P A_ext (mbeSol P A_ext X₀) := by
  intro t ht
  have ht0 : 0 ≤ t := ht
  let T := t + 1; have hT : 0 < T := by linarith
  have htT : t ∈ Icc 0 T := ⟨ht0, by linarith⟩
  obtain ⟨_, _, hY_deriv, _⟩ := mbeTruncFlow_props (P := P) hA_ext X₀ hT.le
  have hmem : Icc 0 T ∈ 𝓝[Ici 0] t :=
    mem_of_superset (inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds (by linarith : t < T)))
      fun _ hs ↦ ⟨hs.1, hs.2.le⟩
  have hev : mbeSol P A_ext X₀ =ᶠ[𝓝[Ici 0] t] mbeTruncFlow P A_ext X₀ T :=
    Filter.eventually_of_mem hmem fun _ hs ↦ mbeSol_eq_truncFlow (P := P) hA_ext X₀ (T := T) hs
  have heq_t := mbeSol_eq_truncFlow (P := P) hA_ext X₀ (T := T) htT
  have hlt := norm_mbeTruncFlow_lt (P := P) hA_ext X₀ hT t htT
  have hfield : mbeTruncField P A_ext (mbeCutoffRadius P X₀) t (mbeTruncFlow P A_ext X₀ T t) =
      mbeField P A_ext t (mbeSol P A_ext X₀ t) := by
    rw [mbeTruncField_def, TauCeti.radialRetraction_of_norm_le hlt.le, ← heq_t]
  exact (((hY_deriv t htT).mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq hev heq_t).congr_deriv
    hfield

/-- Charge conservation for the canonical global solution `mbeSol`. -/
theorem normSq_C_mbeSol {P : MBEParams} {A_ext : ℝ → ℝ} (hA_ext : ContinuousOn A_ext (Ici 0))
    (X₀ : PhasePoint) {t : ℝ} (ht : 0 ≤ t) :
    ‖(mbeSol P A_ext X₀ t).2.2.1‖ ^ 2 + ‖(mbeSol P A_ext X₀ t).2.2.2‖ ^ 2 = 1 :=
  normSq_C_eq_one_of_isMBESolution (isMBESolution_mbeSol hA_ext X₀) (mbeSol_zero P A_ext X₀) ht

/-- Global trajectory in the genuine phase space `PhasePoint = ℝ² × S³` for `t ≥ 0`. -/
noncomputable def mbePhaseSol (P : MBEParams) (A_ext : ℝ → ℝ) (X₀ : PhasePoint) (t : ℝ) :
    PhasePoint :=
  @dite _ (ContinuousOn A_ext (Ici 0) ∧ 0 ≤ t) (Classical.propDecidable _)
    (fun h ↦ let X := mbeSol P A_ext X₀ t
      PhasePoint.ofCoords X.1 X.2.1 X.2.2.1 X.2.2.2 (normSq_C_mbeSol h.1 X₀ h.2))
    (fun _ ↦ X₀)

@[simp, grind =]
theorem mbePhaseSol_zero (P : MBEParams) (A_ext : ℝ → ℝ) (X₀ : PhasePoint) :
    mbePhaseSol P A_ext X₀ 0 = X₀ := by
  by_cases h : ContinuousOn A_ext (Ici 0)
  · rw [mbePhaseSol, dite_eq_left ⟨h, le_rfl⟩]
    exact PhasePoint.toAmbient_injective (by simp [mbeSol_zero]; rfl)
  · rw [mbePhaseSol, dite_eq_right (fun hc ↦ h hc.1)]

@[simp, grind =]
theorem mbePhaseSol_toAmbient {P : MBEParams} {A_ext : ℝ → ℝ}
    (hA_ext : ContinuousOn A_ext (Ici 0)) (X₀ : PhasePoint) {t : ℝ} (ht : 0 ≤ t) :
    (mbePhaseSol P A_ext X₀ t).toAmbient = mbeSol P A_ext X₀ t := by
  rw [mbePhaseSol, dite_eq_left ⟨hA_ext, ht⟩]; simp

/-- Uniqueness of global Maxwell--Bloch solutions on `[0, ∞)` starting from `X₀.toAmbient`. -/
theorem eq_mbeSol_of_isMBESolution {P : MBEParams} {A_ext : ℝ → ℝ}
    (hA_ext : ContinuousOn A_ext (Ici 0)) {X₀ : PhasePoint} {X : ℝ → AmbientState}
    (hX : IsMBESolution P A_ext X) (hX0 : X 0 = X₀.toAmbient) {t : ℝ} (ht : 0 ≤ t) :
    X t = mbeSol P A_ext X₀ t := by
  let T := t + 1; have hT : 0 < T := by linarith
  have hR_pos := mbeCutoffRadius_pos P X₀
  have hF_cont := continuousOn_mbeTruncField (P := P) hA_ext (T := T) hR_pos.le
  obtain ⟨K, hF_lip⟩ := exists_lipschitz_mbeTruncField (P := P) hA_ext (T := T) hR_pos.le
  have h0_C : ‖(X 0).2.2.1‖ ^ 2 + ‖(X 0).2.2.2‖ ^ 2 ≤ 1 := by
    rw [hX0]; simpa using X₀.normSq_C_eq_one.le
  have hbound : ∀ s ∈ Icc 0 T, ‖X s‖ < mbeCutoffRadius P X₀ := fun s hs ↦
    norm_ambient_lt_mbeCutoffRadius
      (by simpa only [hX0, PhasePoint.toAmbient_fst, PhasePoint.toAmbient_snd_fst] using
        apriori_AB_bound_fixed hX h0_C hs.1)
      (by rw [normSq_C_eq_one_of_isMBESolution hX hX0 hs.1])
  have heq := ODE.eq_nonautFlow_of_hasDerivAt ⟨le_rfl, hT.le⟩ hF_cont hF_lip
    (hX.mono Icc_subset_Ici_self).continuousOn hX0 fun s hs ↦ by
      have hd := (hX s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)
      rw [← TauCeti.radialRetraction_of_norm_le (hbound s (Ioo_subset_Icc_self hs)).le,
        ← mbeTruncField_def] at hd
      exact hd
  rw [mbeSol_eq_truncFlow hA_ext X₀ (T := T) ⟨ht, by linarith⟩]
  exact heq ⟨ht, by linarith⟩

/-- Global existence and uniqueness of pure-state Maxwell--Bloch solutions on `[0, ∞)` for any
continuous pumping `A_ext` on `[0, ∞)`. -/
theorem existsUnique_mbeSolution (P : MBEParams) {A_ext : ℝ → ℝ}
    (hA_ext : ContinuousOn A_ext (Ici 0)) (X₀ : PhasePoint) :
    ∃ X : ℝ → AmbientState,
      IsMBESolution P A_ext X ∧ X 0 = X₀.toAmbient ∧
      (∀ t ≥ 0, ‖(X t).2.2.1‖ ^ 2 + ‖(X t).2.2.2‖ ^ 2 = 1) ∧
      ∀ Y : ℝ → AmbientState, IsMBESolution P A_ext Y → Y 0 = X₀.toAmbient →
        ∀ t ≥ 0, Y t = X t :=
  ⟨mbeSol P A_ext X₀, isMBESolution_mbeSol hA_ext X₀, mbeSol_zero P A_ext X₀,
    fun _ ht ↦ normSq_C_mbeSol hA_ext X₀ ht,
    fun _ hY hY0 _ ht ↦ eq_mbeSol_of_isMBESolution hA_ext hY hY0 ht⟩

/-- Uniform a priori bound specialized to `mbeSol` for `γ ≤ 2 * Ω` and `|p| / γ = r`. -/
theorem mbeSol_uniform_apriori_bound {P : MBEParams} (hγ : P.γ ≤ 2 * P.Ω) {r : ℝ}
    (hr : |P.p| / P.γ = r) {A_ext : ℝ → ℝ} (hA_ext : ContinuousOn A_ext (Ici 0))
    (X₀ : PhasePoint) {t : ℝ} (ht : 0 ≤ t) :
    (mbeSol P A_ext X₀ t).1 ^ 2 + (mbeSol P A_ext X₀ t).2.1 ^ 2 ≤
      (lyapunovUpper P.Ω / lyapunovLower P.Ω) * (X₀.A ^ 2 + X₀.B ^ 2) +
        (lyapunovD P.c P.ω / (lyapunovLower P.Ω * lyapunovB)) * r ^ 2 := by
  have hC0 : ‖(mbeSol P A_ext X₀ 0).2.2.1‖ ^ 2 + ‖(mbeSol P A_ext X₀ 0).2.2.2‖ ^ 2 = 1 := by
    rw [mbeSol_zero]; exact X₀.normSq_C_eq_one
  simpa only [mbeSol_zero, PhasePoint.toAmbient_fst, PhasePoint.toAmbient_snd_fst] using
    apriori_AB_bound_uniform hγ hr (isMBESolution_mbeSol hA_ext X₀) hC0 ht

end Papers.arxiv_2603_17888
