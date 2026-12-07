module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ohad Vilk, Baruch Meerson, "Lattice
   Brownian bees with cooperative reproduction: steady states, collapse, and spreading",
   arXiv:2605.29958 (v1), https://arxiv.org/abs/2605.29958. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cooperative Lattice Brownian Bees: Core Model Definitions and Scaling Laws

This module defines the microscopic lattice particle model, the one-dimensional hydrodynamic
free-boundary problem (`arXiv:2605.29958v2`, Sec. 2), the rescaled fixed-domain PDE (Appendix A),
the dimensional rescaling transformations, and the steady-state boundary value problem (Sec. 3.1).

## Main declarations

* `Papers.arxiv_2605_29958.totalParticles`, `coopPropensity`, `totalHopRate`, `totalRxnRate`,
  `totalEventRate`, `farthestSites`, `hopStep`, `birthRemoveStep`: microscopic Gillespie dynamics
  with exact particle-number conservation.
* `Papers.arxiv_2605_29958.IsFreeBoundarySol`, `IsEvenFreeBoundarySol`, `IsRescaledPDE`:
  the free-boundary reaction-diffusion PDE on `|x| < L(t)` and its fixed-domain transform on
  `[0, 1]`.
* `Papers.arxiv_2605_29958.charLength`, `charTime`, `isFreeBoundarySol_rescale_iff`,
  `isFreeBoundarySol_k3_scale_invariance`: dimensional rescaling reducing `k ≠ 3` to `D = λ = 1`
  and `k = 3` to scale-invariant form with ratio `α = λ / D`.
* `Papers.arxiv_2605_29958.IsSteadyState`, `evenExt`: the Lane-Emden steady-state BVP on
  `[0, L]` with symmetric extension to `[-L, L]`.

## Source correspondence

* Sec. 2 (`eq:rxn`, `eq:pde`, `eq:bc`, `eq:mass`, `eq:scales`), Sec. 3.1 (`eq:ss_ode`),
  Appendix A (`eq:pde_rescaled`), Appendix B (`eq:propensity`) of `arXiv:2605.29958v2`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2605_29958

public section

open MeasureTheory Set

/-! ### Microscopic Gillespie dynamics -/

/-- Total number of particles in a finitely supported lattice occupancy `n : ℤ →₀ ℕ`. -/
def totalParticles (n : ℤ →₀ ℕ) : ℕ :=
  n.sum fun _ c ↦ c

theorem totalParticles_def (n : ℤ →₀ ℕ) :
    totalParticles n = n.sum fun _ c ↦ c := by rfl

@[simp]
theorem totalParticles_zero : totalParticles 0 = 0 := by
  simp [totalParticles_def]

@[simp]
theorem totalParticles_single (x : ℤ) (c : ℕ) :
    totalParticles (Finsupp.single x c) = c := by
  by_cases hc : c = 0
  · subst hc; simp [totalParticles_def]
  · simp [totalParticles_def, Finsupp.sum_single_index]

theorem totalParticles_add (n₁ n₂ : ℤ →₀ ℕ) :
    totalParticles (n₁ + n₂) = totalParticles n₁ + totalParticles n₂ := by
  simp only [totalParticles_def]
  exact Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

/-- Cooperative reproduction propensity `Λ * (n)_k / k!` at a single lattice site. -/
noncomputable def coopPropensity (Λ : ℝ) (k n : ℕ) : ℝ :=
  Λ * (Nat.descFactorial n k : ℝ) / (Nat.factorial k : ℝ)

theorem coopPropensity_def (Λ : ℝ) (k n : ℕ) :
    coopPropensity Λ k n = Λ * (Nat.descFactorial n k : ℝ) / (Nat.factorial k : ℝ) := by rfl

/-- The falling-factorial propensity matches the binomial rate `Λ * C(n, k)`. -/
theorem coopPropensity_eq_choose (Λ : ℝ) (k n : ℕ) :
    coopPropensity Λ k n = Λ * (Nat.choose n k : ℝ) := by
  rw [coopPropensity_def, Nat.descFactorial_eq_factorial_mul_choose]
  have hk : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  push_cast
  field_simp

theorem coopPropensity_nonneg {Λ : ℝ} (hΛ : 0 ≤ Λ) (k n : ℕ) :
    0 ≤ coopPropensity Λ k n := by
  rw [coopPropensity_eq_choose]
  positivity

/-- Total hopping rate `2 * 𝒟 * N` across `N` symmetric random walkers. -/
noncomputable def totalHopRate (𝒟 : ℝ) (N : ℕ) : ℝ :=
  2 * 𝒟 * (N : ℝ)

theorem totalHopRate_def (𝒟 : ℝ) (N : ℕ) :
    totalHopRate 𝒟 N = 2 * 𝒟 * (N : ℝ) := by rfl

/-- Total cooperative reproduction propensity `∑_j w_j` over all occupied sites. -/
noncomputable def totalRxnRate (Λ : ℝ) (k : ℕ) (n : ℤ →₀ ℕ) : ℝ :=
  n.sum fun _ c ↦ coopPropensity Λ k c

theorem totalRxnRate_def (Λ : ℝ) (k : ℕ) (n : ℤ →₀ ℕ) :
    totalRxnRate Λ k n = n.sum fun _ c ↦ coopPropensity Λ k c := by rfl

/-- Total Gillespie event rate `W_tot = W_hop + W_rxn`. -/
noncomputable def totalEventRate (𝒟 Λ : ℝ) (k : ℕ) (n : ℤ →₀ ℕ) : ℝ :=
  totalHopRate 𝒟 (totalParticles n) + totalRxnRate Λ k n

theorem totalEventRate_def (𝒟 Λ : ℝ) (k : ℕ) (n : ℤ →₀ ℕ) :
    totalEventRate 𝒟 Λ k n = totalHopRate 𝒟 (totalParticles n) + totalRxnRate Λ k n := by rfl

/-- Occupied lattice sites attaining the maximum distance `|i|` from the origin. -/
def farthestSites (n : ℤ →₀ ℕ) : Finset ℤ :=
  n.support.filter fun i ↦ ∀ j ∈ n.support, |j| ≤ |i|

theorem farthestSites_def (n : ℤ →₀ ℕ) :
    farthestSites n = n.support.filter fun i ↦ ∀ j ∈ n.support, |j| ≤ |i| := by rfl

@[simp]
theorem mem_farthestSites_iff {n : ℤ →₀ ℕ} {i : ℤ} :
    i ∈ farthestSites n ↔ i ∈ n.support ∧ ∀ j ∈ n.support, |j| ≤ |i| := by
  simp [farthestSites_def]

theorem farthestSites_nonempty {n : ℤ →₀ ℕ} (hn : n ≠ 0) :
    (farthestSites n).Nonempty := by
  have hsupp : n.support.Nonempty := Finsupp.support_nonempty_iff.mpr hn
  obtain ⟨i, hi, himax⟩ := Finset.exists_max_image n.support (fun x ↦ |x|) hsupp
  exact ⟨i, mem_farthestSites_iff.mpr ⟨hi, himax⟩⟩

/-- Nearest-neighbor hop of one particle from site `j` to `j + δ`. -/
noncomputable def hopStep (n : ℤ →₀ ℕ) (j δ : ℤ) : ℤ →₀ ℕ :=
  n - Finsupp.single j 1 + Finsupp.single (j + δ) 1

theorem hopStep_def (n : ℤ →₀ ℕ) (j δ : ℤ) :
    hopStep n j δ = n - Finsupp.single j 1 + Finsupp.single (j + δ) 1 := by rfl

/-- Exact conservation of particle number under a nearest-neighbor hop from an occupied site. -/
theorem totalParticles_hopStep {n : ℤ →₀ ℕ} {j : ℤ} (hj : 1 ≤ n j) (δ : ℤ) :
    totalParticles (hopStep n j δ) = totalParticles n := by
  rw [hopStep_def, totalParticles_add, totalParticles_single (j + δ) 1]
  have hsub : n - Finsupp.single j 1 + Finsupp.single j 1 = n := by
    ext i
    simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
      Finsupp.single_apply]
    split_ifs with h
    · subst h; omega
    · omega
  have htot := congrArg totalParticles hsub
  rw [totalParticles_add, totalParticles_single j 1] at htot
  omega

/-- Coupled birth at site `j` and removal of one particle at site `r`. -/
noncomputable def birthRemoveStep (n : ℤ →₀ ℕ) (j r : ℤ) : ℤ →₀ ℕ :=
  (n + Finsupp.single j 1) - Finsupp.single r 1

theorem birthRemoveStep_def (n : ℤ →₀ ℕ) (j r : ℤ) :
    birthRemoveStep n j r = (n + Finsupp.single j 1) - Finsupp.single r 1 := by rfl

/-- Exact conservation of particle number under coupled cooperative reproduction and removal. -/
theorem totalParticles_birthRemoveStep {n : ℤ →₀ ℕ} {j r : ℤ}
    (hr : r ∈ farthestSites (n + Finsupp.single j 1)) :
    totalParticles (birthRemoveStep n j r) = totalParticles n := by
  have hr_supp : r ∈ (n + Finsupp.single j 1).support := (mem_farthestSites_iff.mp hr).1
  have hr_pos : 1 ≤ (n + Finsupp.single j 1 : ℤ →₀ ℕ) r :=
    Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hr_supp))
  have hadd : birthRemoveStep n j r + Finsupp.single r 1 = n + Finsupp.single j 1 := by
    ext i
    simp only [birthRemoveStep_def, Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply,
      Pi.sub_apply, Finsupp.single_apply]
    by_cases h1 : j = i <;> by_cases h2 : r = i
    · subst h1; subst h2; simp
    · subst h1; simp [h2]
    · subst h2; simp only [h1, ↓reduceIte, add_zero]
      have : 1 ≤ n r + (if j = r then 1 else 0) := by
        simpa [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply] using hr_pos
      simp only [h1, ↓reduceIte, add_zero] at this
      omega
    · simp [h1, h2]
  have htot := congrArg totalParticles hadd
  rw [totalParticles_add, totalParticles_add, totalParticles_single r 1,
    totalParticles_single j 1] at htot
  omega

/-- When `1 ≤ k` and site `j` can reproduce (`k ≤ n j`), birth at `j` does not move the
farthest occupied sites. -/
theorem farthestSites_add_single_eq {n : ℤ →₀ ℕ} {k : ℕ} {j : ℤ}
    (hk : 1 ≤ k) (hj : k ≤ n j) :
    farthestSites (n + Finsupp.single j 1) = farthestSites n := by
  have hsupp : (n + Finsupp.single j 1).support = n.support := by
    ext i
    simp only [Finsupp.mem_support_iff, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
    split_ifs with h
    · subst h; constructor <;> omega
    · simp
  simp only [farthestSites_def, hsupp]

/-! ### Hydrodynamic free-boundary problem -/

/-- The one-dimensional hydrodynamic free-boundary problem (`Eqs. (3)-(5)`):
`∂_t u = D ∂_{xx} u + λ u^k` on `|x| < L(t)` with absorbing boundaries `u(±L(t), t) = 0`,
nonnegativity `u ≥ 0`, and unit mass `∫_{-L(t)}^{L(t)} u(x, t) dx = 1`. -/
def IsFreeBoundarySol (D lam : ℝ) (k : ℕ) (I : Set ℝ) (L : ℝ → ℝ)
    (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ t ∈ I, 0 < L t) ∧
  (∀ t ∈ I, ContinuousOn (fun x ↦ u x t) (Icc (-L t) (L t))) ∧
  (∀ t ∈ I, ∀ x ∈ Ioo (-L t) (L t),
    DifferentiableAt ℝ (fun y ↦ u y t) x ∧
    DifferentiableAt ℝ (deriv (fun z ↦ u z t)) x ∧
    HasDerivWithinAt (fun s ↦ u x s)
      (D * deriv (deriv (fun z ↦ u z t)) x + lam * (u x t) ^ k) I t) ∧
  (∀ t ∈ I, ∀ x ∈ Icc (-L t) (L t), 0 ≤ u x t) ∧
  (∀ t ∈ I, u (-L t) t = 0 ∧ u (L t) t = 0) ∧
  (∀ t ∈ I, (∫ x in (-L t)..(L t), u x t) = 1)

theorem isFreeBoundarySol_def (D lam : ℝ) (k : ℕ) (I : Set ℝ) (L : ℝ → ℝ)
    (u : ℝ → ℝ → ℝ) :
    IsFreeBoundarySol D lam k I L u =
      ((∀ t ∈ I, 0 < L t) ∧
       (∀ t ∈ I, ContinuousOn (fun x ↦ u x t) (Icc (-L t) (L t))) ∧
       (∀ t ∈ I, ∀ x ∈ Ioo (-L t) (L t),
         DifferentiableAt ℝ (fun y ↦ u y t) x ∧
         DifferentiableAt ℝ (deriv (fun z ↦ u z t)) x ∧
         HasDerivWithinAt (fun s ↦ u x s)
           (D * deriv (deriv (fun z ↦ u z t)) x + lam * (u x t) ^ k) I t) ∧
       (∀ t ∈ I, ∀ x ∈ Icc (-L t) (L t), 0 ≤ u x t) ∧
       (∀ t ∈ I, u (-L t) t = 0 ∧ u (L t) t = 0) ∧
       (∀ t ∈ I, (∫ x in (-L t)..(L t), u x t) = 1)) := by rfl

/-- Symmetric half-line hydrodynamic free-boundary problem on `[0, L(t)]` (`Sec. 2` + `App. A`). -/
def IsEvenFreeBoundarySol (D lam : ℝ) (k : ℕ) (I : Set ℝ) (L : ℝ → ℝ)
    (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ t ∈ I, 0 < L t) ∧
  (∀ t ∈ I, ContinuousOn (fun x ↦ u x t) (Icc 0 (L t))) ∧
  (∀ t ∈ I, ∀ x ∈ Ico 0 (L t),
    DifferentiableAt ℝ (fun y ↦ u y t) x ∧
    DifferentiableAt ℝ (deriv (fun z ↦ u z t)) x ∧
    HasDerivWithinAt (fun s ↦ u x s)
      (D * deriv (deriv (fun z ↦ u z t)) x + lam * (u x t) ^ k) I t) ∧
  (∀ t ∈ I, deriv (fun y ↦ u y t) 0 = 0) ∧
  (∀ t ∈ I, ∀ x ∈ Icc 0 (L t), 0 ≤ u x t) ∧
  (∀ t ∈ I, u (L t) t = 0) ∧
  (∀ t ∈ I, (∫ x in (0 : ℝ)..(L t), u x t) = 1 / 2)

theorem isEvenFreeBoundarySol_def (D lam : ℝ) (k : ℕ) (I : Set ℝ) (L : ℝ → ℝ)
    (u : ℝ → ℝ → ℝ) :
    IsEvenFreeBoundarySol D lam k I L u =
      ((∀ t ∈ I, 0 < L t) ∧
       (∀ t ∈ I, ContinuousOn (fun x ↦ u x t) (Icc 0 (L t))) ∧
       (∀ t ∈ I, ∀ x ∈ Ico 0 (L t),
         DifferentiableAt ℝ (fun y ↦ u y t) x ∧
         DifferentiableAt ℝ (deriv (fun z ↦ u z t)) x ∧
         HasDerivWithinAt (fun s ↦ u x s)
           (D * deriv (deriv (fun z ↦ u z t)) x + lam * (u x t) ^ k) I t) ∧
       (∀ t ∈ I, deriv (fun y ↦ u y t) 0 = 0) ∧
       (∀ t ∈ I, ∀ x ∈ Icc 0 (L t), 0 ≤ u x t) ∧
       (∀ t ∈ I, u (L t) t = 0) ∧
       (∀ t ∈ I, (∫ x in (0 : ℝ)..(L t), u x t) = 1 / 2)) := by rfl

/-- Fixed-domain rescaled PDE (`Eq. (41)`, Appendix A) for `W(y, t) = L(t) u(L(t) y, t)` on
`[0, 1]`. -/
def IsRescaledPDE (D lam : ℝ) (k : ℕ) (I : Set ℝ) (L : ℝ → ℝ) (W : ℝ → ℝ → ℝ) : Prop :=
  (∀ t ∈ I, 0 < L t ∧ DifferentiableWithinAt ℝ L I t) ∧
  (∀ t ∈ I, ContinuousOn (fun y ↦ W y t) (Icc 0 1)) ∧
  (∀ t ∈ I, ∀ y ∈ Ico 0 1,
    DifferentiableAt ℝ (fun z ↦ W z t) y ∧
    DifferentiableAt ℝ (deriv (fun z ↦ W z t)) y ∧
    HasDerivWithinAt (fun s ↦ W y s)
      (D / (L t) ^ 2 * deriv (deriv (fun z ↦ W z t)) y +
       (derivWithin L I t / L t) * (W y t + y * deriv (fun z ↦ W z t) y) +
       lam * (W y t) ^ k / (L t) ^ (k - 1)) I t) ∧
  (∀ t ∈ I, deriv (fun y ↦ W y t) 0 = 0) ∧
  (∀ t ∈ I, ∀ y ∈ Icc 0 1, 0 ≤ W y t) ∧
  (∀ t ∈ I, W 1 t = 0) ∧
  (∀ t ∈ I, (∫ y in (0 : ℝ)..1, W y t) = 1 / 2)

theorem isRescaledPDE_def (D lam : ℝ) (k : ℕ) (I : Set ℝ) (L : ℝ → ℝ) (W : ℝ → ℝ → ℝ) :
    IsRescaledPDE D lam k I L W =
      ((∀ t ∈ I, 0 < L t ∧ DifferentiableWithinAt ℝ L I t) ∧
       (∀ t ∈ I, ContinuousOn (fun y ↦ W y t) (Icc 0 1)) ∧
       (∀ t ∈ I, ∀ y ∈ Ico 0 1,
         DifferentiableAt ℝ (fun z ↦ W z t) y ∧
         DifferentiableAt ℝ (deriv (fun z ↦ W z t)) y ∧
         HasDerivWithinAt (fun s ↦ W y s)
           (D / (L t) ^ 2 * deriv (deriv (fun z ↦ W z t)) y +
            (derivWithin L I t / L t) * (W y t + y * deriv (fun z ↦ W z t) y) +
            lam * (W y t) ^ k / (L t) ^ (k - 1)) I t) ∧
       (∀ t ∈ I, deriv (fun y ↦ W y t) 0 = 0) ∧
       (∀ t ∈ I, ∀ y ∈ Icc 0 1, 0 ≤ W y t) ∧
       (∀ t ∈ I, W 1 t = 0) ∧
       (∀ t ∈ I, (∫ y in (0 : ℝ)..1, W y t) = 1 / 2)) := by rfl

/-! ### Dimensional analysis and rescaling (Eq. (6)) -/

/-- Characteristic macroscopic length scale `ℓ = (D / λ)^(1 / (3 - k))` for `k ≠ 3`. -/
noncomputable def charLength (D lam : ℝ) (k : ℕ) : ℝ :=
  (D / lam) ^ ((1 : ℝ) / (3 - (k : ℝ)))

theorem charLength_def (D lam : ℝ) (k : ℕ) :
    charLength D lam k = (D / lam) ^ ((1 : ℝ) / (3 - (k : ℝ))) := by rfl

/-- Characteristic macroscopic time scale `τ = (D^(k - 1) / λ^2)^(1 / (3 - k))` for `k ≠ 3`. -/
noncomputable def charTime (D lam : ℝ) (k : ℕ) : ℝ :=
  (D ^ ((k : ℝ) - 1) / lam ^ 2) ^ ((1 : ℝ) / (3 - (k : ℝ)))

theorem charTime_def (D lam : ℝ) (k : ℕ) :
    charTime D lam k = (D ^ ((k : ℝ) - 1) / lam ^ 2) ^ ((1 : ℝ) / (3 - (k : ℝ))) := by rfl

theorem charLength_pos {D lam : ℝ} (hD : 0 < D) (hlam : 0 < lam) (k : ℕ) :
    0 < charLength D lam k :=
  Real.rpow_pos_of_pos (div_pos hD hlam) _

theorem charTime_pos {D lam : ℝ} (hD : 0 < D) (hlam : 0 < lam) (k : ℕ) :
    0 < charTime D lam k :=
  Real.rpow_pos_of_pos (div_pos (Real.rpow_pos_of_pos hD _) (sq_pos_of_pos hlam)) _

/-- Diffusion rescaling identity `τ * D / ℓ^2 = 1` for `k ≠ 3`. -/
theorem charTime_mul_div_charLength_sq {D lam : ℝ} (hD : 0 < D) (hlam : 0 < lam)
    {k : ℕ} (hk : k ≠ 3) :
    charTime D lam k * D / (charLength D lam k) ^ 2 = 1 := by
  have hk3 : (3 : ℝ) - (k : ℝ) ≠ 0 := by
    intro h
    apply hk
    have : (k : ℝ) = 3 := by linarith
    exact_mod_cast this
  rw [charTime_def, charLength_def]
  set e : ℝ := (1 : ℝ) / (3 - (k : ℝ))
  have h1 : (D ^ ((k : ℝ) - 1) / lam ^ 2) ^ e =
      D ^ (((k : ℝ) - 1) * e) / lam ^ (2 * e) := by
    rw [Real.div_rpow (Real.rpow_nonneg hD.le _) (sq_nonneg lam),
      ← Real.rpow_mul hD.le, show lam ^ 2 = lam ^ (2 : ℝ) by norm_cast,
      ← Real.rpow_mul hlam.le]
  have h2 : ((D / lam) ^ e) ^ 2 = D ^ (2 * e) / lam ^ (2 * e) := by
    rw [Real.div_rpow hD.le hlam.le, div_pow, ← Real.rpow_natCast (D ^ e) 2,
      ← Real.rpow_natCast (lam ^ e) 2, ← Real.rpow_mul hD.le, ← Real.rpow_mul hlam.le]
    ring_nf
  rw [h1, h2]
  have hlam_pow : lam ^ (2 * e) ≠ 0 := (Real.rpow_pos_of_pos hlam _).ne'
  have hD_pow : D ^ (2 * e) ≠ 0 := (Real.rpow_pos_of_pos hD _).ne'
  have hexp : ((k : ℝ) - 1) * e + 1 = 2 * e := by
    dsimp [e]
    field_simp [hk3]
    ring
  calc
    D ^ (((k : ℝ) - 1) * e) / lam ^ (2 * e) * D / (D ^ (2 * e) / lam ^ (2 * e))
      = (D ^ (((k : ℝ) - 1) * e) * D ^ (1 : ℝ)) / D ^ (2 * e) := by
        rw [Real.rpow_one]; field_simp
    _ = D ^ (((k : ℝ) - 1) * e + 1) / D ^ (2 * e) := by
        rw [← Real.rpow_add hD]
    _ = D ^ (2 * e) / D ^ (2 * e) := by rw [hexp]
    _ = 1 := div_self hD_pow

/-- Reaction rescaling identity `τ * λ / ℓ^(k - 1) = 1` for `k ≠ 3`, `1 ≤ k`. -/
theorem charTime_mul_lam_div_charLength_pow {D lam : ℝ} (hD : 0 < D) (hlam : 0 < lam)
    {k : ℕ} (hk1 : 1 ≤ k) (hk3 : k ≠ 3) :
    charTime D lam k * lam / (charLength D lam k) ^ (k - 1) = 1 := by
  have hk3' : (3 : ℝ) - (k : ℝ) ≠ 0 := by
    intro h
    apply hk3
    have : (k : ℝ) = 3 := by linarith
    exact_mod_cast this
  rw [charTime_def, charLength_def]
  set e : ℝ := (1 : ℝ) / (3 - (k : ℝ))
  have h1 : (D ^ ((k : ℝ) - 1) / lam ^ 2) ^ e =
      D ^ (((k : ℝ) - 1) * e) / lam ^ (2 * e) := by
    rw [Real.div_rpow (Real.rpow_nonneg hD.le _) (sq_nonneg lam),
      ← Real.rpow_mul hD.le, show lam ^ 2 = lam ^ (2 : ℝ) by norm_cast,
      ← Real.rpow_mul hlam.le]
  have hk_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub hk1, Nat.cast_one]
  have h2 : ((D / lam) ^ e) ^ (k - 1) =
      D ^ (((k : ℝ) - 1) * e) / lam ^ (((k : ℝ) - 1) * e) := by
    rw [Real.div_rpow hD.le hlam.le, div_pow, ← Real.rpow_natCast (D ^ e) (k - 1),
      ← Real.rpow_natCast (lam ^ e) (k - 1), ← Real.rpow_mul hD.le, ← Real.rpow_mul hlam.le,
      hk_cast]
    ring_nf
  rw [h1, h2]
  have hlam_pow : lam ^ (((k : ℝ) - 1) * e) ≠ 0 := (Real.rpow_pos_of_pos hlam _).ne'
  have hD_pow : D ^ (((k : ℝ) - 1) * e) ≠ 0 := (Real.rpow_pos_of_pos hD _).ne'
  have hexp : 1 - 2 * e = -(((k : ℝ) - 1) * e) := by
    dsimp [e]
    field_simp [hk3']
    ring
  calc
    D ^ (((k : ℝ) - 1) * e) / lam ^ (2 * e) * lam /
        (D ^ (((k : ℝ) - 1) * e) / lam ^ (((k : ℝ) - 1) * e))
      = lam ^ (1 : ℝ) / lam ^ (2 * e) * lam ^ (((k : ℝ) - 1) * e) := by
        rw [Real.rpow_one]; field_simp
    _ = lam ^ (1 - 2 * e) * lam ^ (((k : ℝ) - 1) * e) := by
        rw [Real.rpow_sub hlam]
    _ = lam ^ (-(((k : ℝ) - 1) * e)) * lam ^ (((k : ℝ) - 1) * e) := by rw [hexp]
    _ = 1 := by
        rw [← Real.rpow_add hlam, neg_add_cancel, Real.rpow_zero]

private lemma deriv_comp_mul_left_real (f : ℝ → ℝ) (c x : ℝ) :
    deriv (fun y ↦ f (c * y)) x = c * deriv f (c * x) := by
  simpa [Function.comp_def, smul_eq_mul] using
    (deriv_comp_mul_left c f x)

private lemma hasDerivWithinAt_rescale_time {u : ℝ → ℝ → ℝ} {x τ ut t : ℝ} {I : Set ℝ}
    (hu : HasDerivWithinAt (fun s ↦ u x s) ut I (τ * t)) :
    HasDerivWithinAt (fun s ↦ u x (τ * s)) (τ * ut) ((fun s ↦ τ * s) ⁻¹' I) t := by
  have hmul : HasDerivWithinAt (fun s ↦ τ * s) τ ((fun s ↦ τ * s) ⁻¹' I) t := by
    simpa using ((hasDerivAt_id t).const_mul τ).hasDerivWithinAt
  have hcomp : HasDerivWithinAt ((fun s ↦ u x s) ∘ fun s ↦ τ * s) (ut * τ)
      ((fun s ↦ τ * s) ⁻¹' I) t :=
    hu.comp t hmul (fun _ hy ↦ hy)
  exact hcomp.congr_deriv (mul_comm _ _)

/-- General space-time rescaling invariance (`Eq. (6)`): for any positive scales `ℓ, τ`,
`(xs, ts) ↦ ℓ u(ℓ xs, τ ts)` with `L̃(ts) = L(τ ts) / ℓ` solves the PDE with parameters
`(τ D / ℓ^2, τ λ / ℓ^(k - 1))` iff `(L, u)` solves it with `(D, λ)`. -/
theorem isFreeBoundarySol_scale_iff {D lam ℓ τ : ℝ} (hℓ : 0 < ℓ) (hτ : 0 < τ)
    {k : ℕ} (hk : 1 ≤ k) {I : Set ℝ} {L : ℝ → ℝ} {u : ℝ → ℝ → ℝ} :
    IsFreeBoundarySol (τ * D / ℓ ^ 2) (τ * lam / ℓ ^ (k - 1)) k
      ((fun s ↦ τ * s) ⁻¹' I) (fun ts ↦ L (τ * ts) / ℓ)
      (fun xs ts ↦ ℓ * u (ℓ * xs) (τ * ts)) ↔
    IsFreeBoundarySol D lam k I L u := by
  simp only [isFreeBoundarySol_def]
  constructor
  · rintro ⟨hL, hcont, hpde, hnonneg, hbc, hmass⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t ht
      have ht' : t / τ ∈ (fun s ↦ τ * s) ⁻¹' I := by
        simpa [mul_div_cancel₀ _ hτ.ne'] using ht
      have hpos := hL (t / τ) ht'
      rw [mul_div_cancel₀ _ hτ.ne'] at hpos
      exact (div_pos_iff_of_pos_right hℓ).mp hpos
    · intro t ht
      have ht' : t / τ ∈ (fun s ↦ τ * s) ⁻¹' I := by
        simpa [mul_div_cancel₀ _ hτ.ne'] using ht
      have hc := hcont (t / τ) ht'
      rw [mul_div_cancel₀ _ hτ.ne'] at hc
      have hscale : ContinuousOn (fun x ↦ x / ℓ) (Icc (-L t) (L t)) :=
        (continuous_id.div_const ℓ).continuousOn
      have hmap : MapsTo (fun x ↦ x / ℓ) (Icc (-L t) (L t)) (Icc (-(L t / ℓ)) (L t / ℓ)) := by
        intro x hx
        simp only [mem_Icc] at hx ⊢
        constructor
        · rw [← neg_div]; exact div_le_div_of_nonneg_right hx.1 hℓ.le
        · exact div_le_div_of_nonneg_right hx.2 hℓ.le
      have hcomp := (hc.comp hscale hmap).const_mul (1 / ℓ)
      refine hcomp.congr (fun x _ ↦ ?_)
      simp only [Function.comp_def, one_div]
      rw [mul_div_cancel₀ _ hℓ.ne', ← mul_assoc, inv_mul_cancel₀ hℓ.ne', one_mul]
    · intro t ht x hx
      have ht' : t / τ ∈ (fun s ↦ τ * s) ⁻¹' I := by
        simpa [mul_div_cancel₀ _ hτ.ne'] using ht
      have hx' : x / ℓ ∈ Ioo (-(L (τ * (t / τ)) / ℓ)) (L (τ * (t / τ)) / ℓ) := by
        rw [mul_div_cancel₀ _ hτ.ne']
        simp only [mem_Ioo] at hx ⊢
        constructor
        · rw [← neg_div]; exact div_lt_div_of_pos_right hx.1 hℓ
        · exact div_lt_div_of_pos_right hx.2 hℓ
      obtain ⟨hd1, hd2, hdt⟩ := hpde (t / τ) ht' (x / ℓ) hx'
      have hcongr_t : (fun y ↦ ℓ * u (ℓ * y) (τ * (t / τ))) = fun y ↦ ℓ * u (ℓ * y) t := by
        ext y; rw [mul_div_cancel₀ _ hτ.ne']
      rw [hcongr_t] at hd1 hd2 hdt
      rw [mul_div_cancel₀ _ hℓ.ne', mul_div_cancel₀ _ hτ.ne'] at hdt
      have hd1u : DifferentiableAt ℝ (fun y ↦ u y t) x := by
        have hcomp : DifferentiableAt ℝ (fun y ↦ ℓ⁻¹ * (ℓ * u (ℓ * (y / ℓ)) t)) x :=
          (DifferentiableAt.comp (g := fun z ↦ ℓ * u (ℓ * z) t) x hd1
            (by fun_prop : DifferentiableAt ℝ (fun y ↦ y / ℓ) x)).const_mul ℓ⁻¹
        refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
        dsimp only
        rw [mul_div_cancel₀ _ hℓ.ne', ← mul_assoc, inv_mul_cancel₀ hℓ.ne', one_mul]
      have hderiv_eq : ∀ y, deriv (fun z ↦ ℓ * u (ℓ * z) t) y =
          ℓ ^ 2 * deriv (fun w ↦ u w t) (ℓ * y) := by
        intro y
        rw [deriv_const_mul_field, deriv_comp_mul_left_real (fun w ↦ u w t)]
        ring
      have hd2u : DifferentiableAt ℝ (deriv (fun w ↦ u w t)) x := by
        have h2 : DifferentiableAt ℝ
            (fun y ↦ ℓ⁻¹ ^ 2 * deriv (fun z ↦ ℓ * u (ℓ * z) t) (y / ℓ)) x :=
          (hd2.comp x (by fun_prop : DifferentiableAt ℝ (fun y ↦ y / ℓ) x)).const_mul (ℓ⁻¹ ^ 2)
        refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
        dsimp only
        rw [hderiv_eq, mul_div_cancel₀ _ hℓ.ne']
        field_simp
      refine ⟨hd1u, hd2u, ?_⟩
      have hdd_eq : deriv (deriv (fun z ↦ ℓ * u (ℓ * z) t)) (x / ℓ) =
          ℓ ^ 3 * deriv (deriv (fun w ↦ u w t)) x := by
        have hfun : deriv (fun z ↦ ℓ * u (ℓ * z) t) =
            fun y ↦ ℓ ^ 2 * deriv (fun w ↦ u w t) (ℓ * y) := funext hderiv_eq
        rw [hfun, deriv_const_mul_field,
          deriv_comp_mul_left_real (deriv (fun w ↦ u w t)), mul_div_cancel₀ _ hℓ.ne']
        ring
      have htime : HasDerivWithinAt (fun s ↦ ℓ⁻¹ * (ℓ * u x (τ * (s / τ))))
          (ℓ⁻¹ * ((τ * D / ℓ ^ 2 * (ℓ ^ 3 * deriv (deriv (fun w ↦ u w t)) x) +
            τ * lam / ℓ ^ (k - 1) * (ℓ * u x t) ^ k) * τ⁻¹)) I t := by
        have hdiv : HasDerivWithinAt (fun s ↦ s / τ) τ⁻¹ I t := by
          simpa [one_div] using ((hasDerivAt_id t).div_const τ).hasDerivWithinAt
        have hcomp := hdt.comp t hdiv (fun s hs ↦ by simpa [mul_div_cancel₀ _ hτ.ne'] using hs)
        rw [hdd_eq] at hcomp
        exact hcomp.const_mul ℓ⁻¹
      have hcongr : (fun s ↦ ℓ⁻¹ * (ℓ * u x (τ * (s / τ)))) = fun s ↦ u x s := by
        ext s; rw [mul_div_cancel₀ _ hτ.ne', ← mul_assoc, inv_mul_cancel₀ hℓ.ne', one_mul]
      rw [hcongr] at htime
      refine htime.congr_deriv ?_
      have hpow : ℓ ^ k = ℓ ^ (k - 1) * ℓ := by
        cases k with
        | zero => omega
        | succ k' => simp [pow_succ]
      rw [mul_pow, hpow]
      field_simp
    · intro t ht x hx
      have ht' : t / τ ∈ (fun s ↦ τ * s) ⁻¹' I := by
        simpa [mul_div_cancel₀ _ hτ.ne'] using ht
      have hx' : x / ℓ ∈ Icc (-(L (τ * (t / τ)) / ℓ)) (L (τ * (t / τ)) / ℓ) := by
        rw [mul_div_cancel₀ _ hτ.ne']
        simp only [mem_Icc] at hx ⊢
        constructor
        · rw [← neg_div]; exact div_le_div_of_nonneg_right hx.1 hℓ.le
        · exact div_le_div_of_nonneg_right hx.2 hℓ.le
      have hnn := hnonneg (t / τ) ht' (x / ℓ) hx'
      rw [mul_div_cancel₀ _ hτ.ne', mul_div_cancel₀ _ hℓ.ne'] at hnn
      exact nonneg_of_mul_nonneg_right hnn hℓ
    · intro t ht
      have ht' : t / τ ∈ (fun s ↦ τ * s) ⁻¹' I := by
        simpa [mul_div_cancel₀ _ hτ.ne'] using ht
      obtain ⟨hl, hr⟩ := hbc (t / τ) ht'
      rw [mul_div_cancel₀ _ hτ.ne'] at hl hr
      have hl' : u (-L t) t = 0 := by
        rcases mul_eq_zero.mp hl with h0 | h0
        · exact absurd h0 hℓ.ne'
        · simpa [mul_div_cancel₀ _ hℓ.ne', mul_neg] using h0
      have hr' : u (L t) t = 0 := by
        rcases mul_eq_zero.mp hr with h0 | h0
        · exact absurd h0 hℓ.ne'
        · simpa [mul_div_cancel₀ _ hℓ.ne'] using h0
      exact ⟨hl', hr'⟩
    · intro t ht
      have ht' : t / τ ∈ (fun s ↦ τ * s) ⁻¹' I := by
        simpa [mul_div_cancel₀ _ hτ.ne'] using ht
      have hm := hmass (t / τ) ht'
      rw [mul_div_cancel₀ _ hτ.ne'] at hm
      rw [← hm]
      have hsub := intervalIntegral.integral_comp_mul_left (fun x ↦ u x t) hℓ.ne'
        (a := -(L t / ℓ)) (b := L t / ℓ)
      simp only [mul_neg, mul_div_cancel₀ _ hℓ.ne', smul_eq_mul] at hsub
      rw [intervalIntegral.integral_const_mul, hsub, ← mul_assoc, mul_inv_cancel₀ hℓ.ne',
        one_mul]
  · rintro ⟨hL, hcont, hpde, hnonneg, hbc, hmass⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro ts hts
      exact div_pos (hL (τ * ts) hts) hℓ
    · intro ts hts
      have hc := hcont (τ * ts) hts
      have hscale : ContinuousOn (fun xs ↦ ℓ * xs)
          (Icc (-(L (τ * ts) / ℓ)) (L (τ * ts) / ℓ)) :=
        (continuous_const.mul continuous_id).continuousOn
      have hmap : MapsTo (fun xs ↦ ℓ * xs) (Icc (-(L (τ * ts) / ℓ)) (L (τ * ts) / ℓ))
          (Icc (-L (τ * ts)) (L (τ * ts))) := by
        intro xs hxs
        simp only [mem_Icc] at hxs ⊢
        constructor
        · calc -L (τ * ts) = ℓ * (-(L (τ * ts) / ℓ)) := by field_simp
            _ ≤ ℓ * xs := mul_le_mul_of_nonneg_left hxs.1 hℓ.le
        · calc ℓ * xs ≤ ℓ * (L (τ * ts) / ℓ) := mul_le_mul_of_nonneg_left hxs.2 hℓ.le
            _ = L (τ * ts) := by field_simp
      exact (hc.comp hscale hmap).const_mul ℓ
    · intro ts hts xs hxs
      have hx : ℓ * xs ∈ Ioo (-L (τ * ts)) (L (τ * ts)) := by
        simp only [mem_Ioo] at hxs ⊢
        constructor
        · calc -L (τ * ts) = ℓ * (-(L (τ * ts) / ℓ)) := by field_simp
            _ < ℓ * xs := mul_lt_mul_of_pos_left hxs.1 hℓ
        · calc ℓ * xs < ℓ * (L (τ * ts) / ℓ) := mul_lt_mul_of_pos_left hxs.2 hℓ
            _ = L (τ * ts) := by field_simp
      obtain ⟨hd1, hd2, hdt⟩ := hpde (τ * ts) hts (ℓ * xs) hx
      have hd1' : DifferentiableAt ℝ (fun z ↦ ℓ * u (ℓ * z) (τ * ts)) xs :=
        (hd1.comp xs ((differentiableAt_id).const_mul ℓ)).const_mul ℓ
      have hderiv_eq : ∀ y, deriv (fun z ↦ ℓ * u (ℓ * z) (τ * ts)) y =
          ℓ ^ 2 * deriv (fun w ↦ u w (τ * ts)) (ℓ * y) := by
        intro y
        rw [deriv_const_mul_field, deriv_comp_mul_left_real (fun w ↦ u w (τ * ts))]
        ring
      have hd2' : DifferentiableAt ℝ (deriv (fun z ↦ ℓ * u (ℓ * z) (τ * ts))) xs := by
        have hfun : deriv (fun z ↦ ℓ * u (ℓ * z) (τ * ts)) =
            fun y ↦ ℓ ^ 2 * deriv (fun w ↦ u w (τ * ts)) (ℓ * y) := funext hderiv_eq
        rw [hfun]
        exact (hd2.comp xs ((differentiableAt_id).const_mul ℓ)).const_mul (ℓ ^ 2)
      refine ⟨hd1', hd2', ?_⟩
      have hdd_eq : deriv (deriv (fun z ↦ ℓ * u (ℓ * z) (τ * ts))) xs =
          ℓ ^ 3 * deriv (deriv (fun w ↦ u w (τ * ts))) (ℓ * xs) := by
        have hfun : deriv (fun z ↦ ℓ * u (ℓ * z) (τ * ts)) =
            fun y ↦ ℓ ^ 2 * deriv (fun w ↦ u w (τ * ts)) (ℓ * y) := funext hderiv_eq
        rw [hfun, deriv_const_mul_field, deriv_comp_mul_left_real (deriv (fun w ↦ u w (τ * ts)))]
        ring
      have hcomp := (hasDerivWithinAt_rescale_time hdt).const_mul ℓ
      rw [hdd_eq]
      refine hcomp.congr_deriv ?_
      have hpow : ℓ ^ k = ℓ ^ (k - 1) * ℓ := by
        cases k with
        | zero => omega
        | succ k' => simp [pow_succ]
      rw [mul_pow, hpow]
      field_simp
    · intro ts hts xs hxs
      have hx : ℓ * xs ∈ Icc (-L (τ * ts)) (L (τ * ts)) := by
        simp only [mem_Icc] at hxs ⊢
        constructor
        · calc -L (τ * ts) = ℓ * (-(L (τ * ts) / ℓ)) := by field_simp
            _ ≤ ℓ * xs := mul_le_mul_of_nonneg_left hxs.1 hℓ.le
        · calc ℓ * xs ≤ ℓ * (L (τ * ts) / ℓ) := mul_le_mul_of_nonneg_left hxs.2 hℓ.le
            _ = L (τ * ts) := by field_simp
      exact mul_nonneg hℓ.le (hnonneg (τ * ts) hts (ℓ * xs) hx)
    · intro ts hts
      obtain ⟨hl, hr⟩ := hbc (τ * ts) hts
      constructor
      · have hmul : ℓ * (-(L (τ * ts) / ℓ)) = -L (τ * ts) := by field_simp
        rw [hmul, hl, mul_zero]
      · have hmul : ℓ * (L (τ * ts) / ℓ) = L (τ * ts) := by field_simp
        rw [hmul, hr, mul_zero]
    · intro ts hts
      have hsub := intervalIntegral.integral_comp_mul_left (fun x ↦ u x (τ * ts)) hℓ.ne'
        (a := -(L (τ * ts) / ℓ)) (b := L (τ * ts) / ℓ)
      simp only [mul_neg, mul_div_cancel₀ _ hℓ.ne', smul_eq_mul] at hsub
      rw [intervalIntegral.integral_const_mul, hsub, ← mul_assoc, mul_inv_cancel₀ hℓ.ne',
        one_mul, hmass (τ * ts) hts]

/-- Dimensional rescaling (`Eq. (6)`) for `k ≠ 3`: setting `ℓ = charLength D lam k` and
`τ = charTime D lam k` renders the free-boundary problem parameter-free (`D = 1, λ = 1`). -/
theorem isFreeBoundarySol_rescale_iff {D lam : ℝ} (hD : 0 < D) (hlam : 0 < lam)
    {k : ℕ} (hk1 : 1 ≤ k) (hk3 : k ≠ 3) {I : Set ℝ} {L : ℝ → ℝ} {u : ℝ → ℝ → ℝ} :
    IsFreeBoundarySol 1 1 k ((fun s ↦ charTime D lam k * s) ⁻¹' I)
      (fun ts ↦ L (charTime D lam k * ts) / charLength D lam k)
      (fun xs ts ↦ charLength D lam k * u (charLength D lam k * xs) (charTime D lam k * ts)) ↔
    IsFreeBoundarySol D lam k I L u := by
  have h1 := charTime_mul_div_charLength_sq hD hlam hk3
  have h2 := charTime_mul_lam_div_charLength_pow hD hlam hk1 hk3
  have hiff := isFreeBoundarySol_scale_iff (D := D) (lam := lam)
    (charLength_pos hD hlam k) (charTime_pos hD hlam k) hk1 (I := I) (L := L) (u := u)
  rwa [h1, h2] at hiff

/-- Scale invariance for `k = 3`: for any `ℓ > 0`, rescaling by `(ℓ, ℓ^2 / D)` transforms the
`k = 3` free-boundary PDE with parameters `(D, λ)` into `(1, λ / D)`. -/
theorem isFreeBoundarySol_k3_scale_invariance {D lam ℓ : ℝ} (hD : 0 < D) (hℓ : 0 < ℓ)
    {I : Set ℝ} {L : ℝ → ℝ} {u : ℝ → ℝ → ℝ} :
    IsFreeBoundarySol 1 (lam / D) 3 ((fun s ↦ (ℓ ^ 2 / D) * s) ⁻¹' I)
      (fun ts ↦ L ((ℓ ^ 2 / D) * ts) / ℓ)
      (fun xs ts ↦ ℓ * u (ℓ * xs) ((ℓ ^ 2 / D) * ts)) ↔
    IsFreeBoundarySol D lam 3 I L u := by
  have hτ : 0 < ℓ ^ 2 / D := div_pos (sq_pos_of_pos hℓ) hD
  have h1 : (ℓ ^ 2 / D) * D / ℓ ^ 2 = 1 := by field_simp
  have h2 : (ℓ ^ 2 / D) * lam / ℓ ^ (3 - 1) = lam / D := by
    norm_num; field_simp
  have hiff := isFreeBoundarySol_scale_iff (D := D) (lam := lam)
    hℓ hτ (k := 3) (by omega) (I := I) (L := L) (u := u)
  rwa [h1, h2] at hiff

/-! ### Steady-state boundary value problem (Eq. (7)) -/

/-- Steady-state Lane-Emden boundary value problem on `[0, L]` (`Eq. (7)`):
`D u'' + λ u^k = 0`, `u'(0) = 0`, `u(L) = 0`, `u > 0` on `[0, L)`, and `∫_0^L u = 1 / 2`. -/
def IsSteadyState (D lam : ℝ) (k : ℕ) (L : ℝ) (u : ℝ → ℝ) : Prop :=
  0 < L ∧
  (∃ du ddu : ℝ → ℝ,
    (∀ x ∈ Icc 0 L,
      HasDerivWithinAt u (du x) (Icc 0 L) x ∧
      HasDerivWithinAt du (ddu x) (Icc 0 L) x ∧
      D * ddu x + lam * (u x) ^ k = 0) ∧
    du 0 = 0) ∧
  u L = 0 ∧
  (∀ x ∈ Ico 0 L, 0 < u x) ∧
  (∫ x in (0 : ℝ)..L, u x) = 1 / 2

theorem isSteadyState_def (D lam : ℝ) (k : ℕ) (L : ℝ) (u : ℝ → ℝ) :
    IsSteadyState D lam k L u =
      (0 < L ∧
       (∃ du ddu : ℝ → ℝ,
         (∀ x ∈ Icc 0 L,
           HasDerivWithinAt u (du x) (Icc 0 L) x ∧
           HasDerivWithinAt du (ddu x) (Icc 0 L) x ∧
           D * ddu x + lam * (u x) ^ k = 0) ∧
         du 0 = 0) ∧
       u L = 0 ∧
       (∀ x ∈ Ico 0 L, 0 < u x) ∧
       (∫ x in (0 : ℝ)..L, u x) = 1 / 2) := by rfl

theorem IsSteadyState.halfWidth_pos {D lam : ℝ} {k : ℕ} {L : ℝ} {u : ℝ → ℝ}
    (h : IsSteadyState D lam k L u) : 0 < L :=
  (isSteadyState_def D lam k L u ▸ h).1

theorem IsSteadyState.continuousOn {D lam : ℝ} {k : ℕ} {L : ℝ} {u : ℝ → ℝ}
    (h : IsSteadyState D lam k L u) : ContinuousOn u (Icc 0 L) := by
  rw [isSteadyState_def] at h
  obtain ⟨_, ⟨du, _, hdu, _⟩, _⟩ := h
  exact fun x hx ↦ (hdu x hx).1.continuousWithinAt

theorem IsSteadyState.peak_pos {D lam : ℝ} {k : ℕ} {L : ℝ} {u : ℝ → ℝ}
    (h : IsSteadyState D lam k L u) : 0 < u 0 := by
  rw [isSteadyState_def] at h
  exact h.2.2.2.1 0 (left_mem_Ico.mpr h.1)

theorem IsSteadyState.nonneg {D lam : ℝ} {k : ℕ} {L : ℝ} {u : ℝ → ℝ}
    (h : IsSteadyState D lam k L u) {x : ℝ} (hx : x ∈ Icc 0 L) : 0 ≤ u x := by
  rw [isSteadyState_def] at h
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · exact h.2.2.1.ge
  · exact (h.2.2.2.1 x ⟨hx.1, hlt⟩).le

/-- Even extension of a half-line profile `u` to `[-L, L]`. -/
def evenExt (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  u |x|

theorem evenExt_def (u : ℝ → ℝ) : evenExt u = fun x ↦ u |x| := by rfl

@[simp]
theorem evenExt_apply (u : ℝ → ℝ) (x : ℝ) : evenExt u x = u |x| := by rfl

theorem evenExt_neg (u : ℝ → ℝ) (x : ℝ) : evenExt u (-x) = evenExt u x := by
  simp [evenExt_apply]

theorem integral_evenExt {L : ℝ} (hL : 0 ≤ L) {u : ℝ → ℝ}
    (hu : IntervalIntegrable u volume 0 L) :
    (∫ x in (-L)..L, evenExt u x) = 2 * ∫ x in (0 : ℝ)..L, u x := by
  have hint : IntervalIntegrable (evenExt u) volume 0 L :=
    hu.congr (fun x hx ↦ by
      rw [Set.uIoc_of_le hL] at hx
      simp [evenExt_apply, abs_of_pos hx.1])
  have heven : ∀ x, evenExt u (-x) = evenExt u x := evenExt_neg u
  have h1 : (∫ x in (-L)..0, evenExt u x) = ∫ x in (0 : ℝ)..L, evenExt u x := by
    have hcomp := intervalIntegral.integral_comp_neg (fun x ↦ evenExt u x) (a := -L) (b := 0)
    simp only [neg_neg, neg_zero] at hcomp
    have hcongr : (∫ x in (-L)..0, evenExt u (-x)) = ∫ x in (-L)..0, evenExt u x :=
      intervalIntegral.integral_congr (fun x _ ↦ heven x)
    rw [hcomp] at hcongr
    exact hcongr.symm
  have hint_neg : IntervalIntegrable (evenExt u) volume (-L) 0 := by
    have hsub : IntervalIntegrable (fun x ↦ evenExt u (-x)) volume (-L) 0 := by
      simpa [neg_one_mul, div_neg, div_one, neg_zero] using
        (hint.comp_mul_left (c := (-1 : ℝ))).symm
    exact hsub.congr (fun x _ ↦ heven x)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hint_neg hint
  rw [← hsplit, h1, two_mul]
  have hpos : (∫ x in (0 : ℝ)..L, evenExt u x) = ∫ x in (0 : ℝ)..L, u x := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx ↦ ?_)
    rw [Set.uIoc_of_le hL] at hx
    simp [evenExt_apply, abs_of_pos hx.1]
  rw [hpos]

/-- Explicit cosine steady state for `k = 1` (`Sec. 3.1`, Table 1):
`u(x) = cos(x / ℓ) / (2 ℓ)` with `ℓ = √(D / λ)` and half-width `L = π ℓ / 2`. -/
theorem isSteadyState_k1_cosine {D lam : ℝ} (hD : 0 < D) (hlam : 0 < lam) :
    let ℓ := Real.sqrt (D / lam)
    IsSteadyState D lam 1 (Real.pi * ℓ / 2) (fun x ↦ Real.cos (x / ℓ) / (2 * ℓ)) := by
  intro ℓ
  have hℓ : 0 < ℓ := Real.sqrt_pos.mpr (div_pos hD hlam)
  have hℓ_sq : ℓ ^ 2 = D / lam := Real.sq_sqrt (div_pos hD hlam).le
  set L := Real.pi * ℓ / 2
  set u : ℝ → ℝ := fun x ↦ Real.cos (x / ℓ) / (2 * ℓ)
  set du : ℝ → ℝ := fun x ↦ -Real.sin (x / ℓ) / (2 * ℓ ^ 2)
  set ddu : ℝ → ℝ := fun x ↦ -Real.cos (x / ℓ) / (2 * ℓ ^ 3)
  rw [isSteadyState_def]
  refine ⟨by positivity, ⟨du, ddu, ?_, by simp [du]⟩, ?_, ?_, ?_⟩
  · intro x _
    have hdiv : HasDerivAt (fun y ↦ y / ℓ) (1 / ℓ) x := (hasDerivAt_id x).div_const ℓ
    have h1 : HasDerivAt u (du x) x := by
      have h0 := (Real.hasDerivAt_cos (x / ℓ)).comp x hdiv |>.div_const (2 * ℓ)
      refine h0.congr_deriv ?_
      dsimp [du]; ring
    have h2 : HasDerivAt du (ddu x) x := by
      have h0 := ((Real.hasDerivAt_sin (x / ℓ)).comp x hdiv).neg.div_const (2 * ℓ ^ 2)
      refine h0.congr_deriv ?_
      dsimp [ddu]; ring
    refine ⟨h1.hasDerivWithinAt, h2.hasDerivWithinAt, ?_⟩
    dsimp [u, ddu]
    have hDℓ : D = lam * ℓ ^ 2 := by rw [hℓ_sq]; field_simp
    rw [pow_one, hDℓ]
    field_simp
    ring
  · dsimp [u, L]
    have hpi : Real.pi * ℓ / 2 / ℓ = Real.pi / 2 := by field_simp
    rw [hpi, Real.cos_pi_div_two, zero_div]
  · intro x hx
    dsimp [u]
    refine div_pos (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩) (by positivity)
    · have : -(Real.pi / 2) < 0 := by linarith [Real.pi_pos]
      exact this.trans_le (div_nonneg hx.1 hℓ.le)
    · calc x / ℓ < L / ℓ := div_lt_div_of_pos_right hx.2 hℓ
        _ = Real.pi / 2 := by dsimp [L]; field_simp
  · have hFTC : (∫ x in (0 : ℝ)..L, u x) =
        Real.sin (L / ℓ) / 2 - Real.sin (0 / ℓ) / 2 := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x ↦ Real.sin (x / ℓ) / 2)
        (fun x _ ↦ ?_) ?_
      · have hdiv : HasDerivAt (fun y ↦ y / ℓ) (1 / ℓ) x := (hasDerivAt_id x).div_const ℓ
        have h0 := (Real.hasDerivAt_sin (x / ℓ)).comp x hdiv |>.div_const 2
        refine h0.congr_deriv ?_
        dsimp [u]; ring
      · exact (Continuous.intervalIntegrable (by fun_prop) 0 L)
    rw [hFTC]
    have hpi : L / ℓ = Real.pi / 2 := by dsimp [L]; field_simp
    simp [hpi]

end

end Papers.arxiv_2605_29958
