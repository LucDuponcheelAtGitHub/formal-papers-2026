module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michel Planat, "Symmetry-Fixed Holonomies
   and Spectral Isolation in Two-Cycle Photonic Geometries A Square Parent Manifold for a Qubit
   and a Hexagonal Qutrit Manifold", arXiv:2608.16501 (v1), https://arxiv.org/abs/2608.16501,
   DOI: https://doi.org/10.3390/quantum8030088. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Finite Phase-Seamed Microring Torus and Device Predictions

This module formalizes Section 7 and Appendix B
of Michel Planat's paper *Symmetry-Fixed Holonomies and Spectral Isolation in Two-Cycle Photonic
Geometries: A Square Parent Manifold for a Qubit and a Hexagonal Qutrit Manifold*
(`arXiv:2608.16501v1`). Section 6 lives in `Papers/arxiv_2608_16501/PhotonicEncoding.lean`;
Bloch completeness and triangular gap/centroid linkage live in `PhotonicDeviceSpectral.lean`.

## Main declarations

- **Finite $N \times N$ twisted square & triangular Hamiltonians**:
  - `Papers.arxiv_2608_16501.squareDeviceLaplacian`,
    `Papers.arxiv_2608_16501.squareDeviceHamiltonian`,
    `Papers.arxiv_2608_16501.blochMode`,
    `Papers.arxiv_2608_16501.squareDeviceHamiltonian_mulVec_blochMode`: exact Hermiticity and
    Bloch eigenvalues $\nu_{pq}^\square(u, v)$.
  - `Papers.arxiv_2608_16501.triangularDeviceLaplacian`,
    `Papers.arxiv_2608_16501.triangularDeviceHamiltonian`,
    `Papers.arxiv_2608_16501.triangularDeviceHamiltonian_mulVec_blochMode`: exact Hermiticity and
    Bloch eigenvalues $\nu_{pq}^\triangle(u, v)$.
- **Exact gaps, branches, centroids, slopes, and Lorentzian merging threshold**:
  - `Papers.arxiv_2608_16501.squareLowestFreq_half_half`,
    `Papers.arxiv_2608_16501.squareLowestFreq_le_half_half`,
    `Papers.arxiv_2608_16501.squareShellGap`,
    `Papers.arxiv_2608_16501.squareCentroid_eq_avg_branches`,
    `Papers.arxiv_2608_16501.hasDerivAt_squareBranchFreq_u`,
    `Papers.arxiv_2608_16501.hasDerivAt_deriv_squareCentroid_u`: global maximization at
    $(1/2, 1/2)$, exact four branches, centroid, slope $A_N$, and curvature $C_N$.
  - `Papers.arxiv_2608_16501.triangular_threefold_degeneracy`,
    `Papers.arxiv_2608_16501.hasDerivAt_triangular_u_branches`: threefold degeneracy at
    $(1/3, 2/3)$, shell gap $\Delta_N^\triangle$, and $u$-scan slopes $-B_N, 0, B_N$.
  - `Papers.arxiv_2608_16501.twoLorentzianSum_merging_threshold`: two-Lorentzian midpoint
    curvature criterion $I''(0) > 0 \iff \Gamma < \sqrt{3}\,\Delta$.
- **Numerical verifications at $N = 8, j = 16$ GHz (`tab:device-numbers` & Appendix B)**:
  - Certified rational interval bounds for all square and triangular frequencies, gaps, splittings,
    slopes, curvatures, centroid shifts, and large-detuning quartets.

## Formalization Notes

None.
-/

public section

open Matrix Complex Real

namespace Papers.arxiv_2608_16501

/-! ### Section 7: Finite $N \times N$ Phase-Seamed Microring Torus -/

private def nextMod (N : ℕ) [NeZero N] (r : Fin N) : Fin N :=
  ⟨(r.val + 1) % N, Nat.mod_lt _ (NeZero.pos N)⟩

private def prevMod (N : ℕ) [NeZero N] (r : Fin N) : Fin N :=
  ⟨(r.val + (N - 1)) % N, Nat.mod_lt _ (NeZero.pos N)⟩

private lemma prevMod_nextMod (N : ℕ) [NeZero N] (r : Fin N) :
    prevMod N (nextMod N r) = r := by
  ext
  dsimp only [prevMod, nextMod]
  have hN : 1 ≤ N := NeZero.pos N
  rw [Nat.mod_add_mod, show r.val + 1 + (N - 1) = r.val + N by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]

private lemma nextMod_prevMod (N : ℕ) [NeZero N] (r : Fin N) :
    nextMod N (prevMod N r) = r := by
  ext
  dsimp only [prevMod, nextMod]
  have hN : 1 ≤ N := NeZero.pos N
  rw [Nat.mod_add_mod, show r.val + (N - 1) + 1 = r.val + N by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]

private lemma nextMod_injective (N : ℕ) [NeZero N] : Function.Injective (nextMod N) := by
  intro a b h
  simpa [prevMod_nextMod] using congrArg (prevMod N) h

private noncomputable def seamPhase (N : ℕ) (u : ℝ) (r : Fin N) : ℂ :=
  if r.val + 1 = N then Complex.exp (2 * Real.pi * u * Complex.I) else 1

private lemma star_seamPhase_mul_self (N : ℕ) (u : ℝ) (r : Fin N) :
    starRingEnd ℂ (seamPhase N u r) * seamPhase N u r = 1 := by
  unfold seamPhase
  split_ifs with h
  · rw [← Complex.exp_conj, ← Complex.exp_add]
    have hconj :
        starRingEnd ℂ (2 * Real.pi * u * Complex.I) + 2 * Real.pi * u * Complex.I = 0 := by
      simp [mul_comm, map_ofNat]
    rw [hconj, Complex.exp_zero]
  · simp

private lemma self_mul_star_seamPhase (N : ℕ) (u : ℝ) (r : Fin N) :
    seamPhase N u r * starRingEnd ℂ (seamPhase N u r) = 1 := by
  rw [mul_comm, star_seamPhase_mul_self]

/-- Unitary right-shift hopping operator on the $N \times N$ torus with phase $e^{2\pi i u}$ across
the right wrap-around seam. -/
noncomputable def shiftRightTwisted (N : ℕ) [NeZero N] (u : ℝ) :
    Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  fun a b ↦ if b.2 = a.2 ∧ b.1 = nextMod N a.1 then seamPhase N u a.1 else 0

/-- Unitary up-shift hopping operator on the $N \times N$ torus with phase $e^{2\pi i v}$ across
the top wrap-around seam. -/
noncomputable def shiftUpTwisted (N : ℕ) [NeZero N] (v : ℝ) :
    Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  fun a b ↦ if b.1 = a.1 ∧ b.2 = nextMod N a.2 then seamPhase N v a.2 else 0

lemma shiftRightTwisted_mul_conjTranspose (N : ℕ) [NeZero N] (u : ℝ) :
    shiftRightTwisted N u * (shiftRightTwisted N u)ᴴ = 1 := by
  ext ⟨r, s⟩ ⟨r', s'⟩
  rw [Matrix.mul_apply]
  have hsum :
      ∑ x : Fin N × Fin N,
          shiftRightTwisted N u (r, s) x * (shiftRightTwisted N u)ᴴ x (r', s') =
        shiftRightTwisted N u (r, s) (nextMod N r, s) *
          (shiftRightTwisted N u)ᴴ (nextMod N r, s) (r', s') := by
    refine Finset.sum_eq_single (nextMod N r, s) ?_ (fun h ↦ absurd (Finset.mem_univ _) h)
    intro x _ hx
    have h0 : ¬(x.2 = s ∧ x.1 = nextMod N r) := by
      rintro ⟨h2, h1⟩
      exact hx (Prod.ext h1 h2)
    simp [shiftRightTwisted, h0]
  rw [hsum]
  simp only [shiftRightTwisted, conjTranspose_apply, and_true, ↓reduceIte]
  by_cases hs : s = s'
  · subst hs
    by_cases hr : r = r'
    · subst hr
      simp [self_mul_star_seamPhase]
    · have hne : ¬(nextMod N r = nextMod N r') := fun h ↦ hr (nextMod_injective N h)
      simp [hr, hne]
  · simp [hs]

lemma conjTranspose_mul_shiftRightTwisted (N : ℕ) [NeZero N] (u : ℝ) :
    (shiftRightTwisted N u)ᴴ * shiftRightTwisted N u = 1 := by
  ext ⟨r, s⟩ ⟨r', s'⟩
  rw [Matrix.mul_apply]
  have hsum :
      ∑ x : Fin N × Fin N,
          (shiftRightTwisted N u)ᴴ (r, s) x * shiftRightTwisted N u x (r', s') =
        (shiftRightTwisted N u)ᴴ (r, s) (prevMod N r, s) *
          shiftRightTwisted N u (prevMod N r, s) (r', s') := by
    refine Finset.sum_eq_single (prevMod N r, s) ?_ (fun h ↦ absurd (Finset.mem_univ _) h)
    intro x _ hx
    have h0 : ¬(s = x.2 ∧ r = nextMod N x.1) := by
      rintro ⟨h2, h1⟩
      apply hx
      rcases x with ⟨x1, x2⟩
      dsimp only at h1 h2
      subst h2
      rw [h1, prevMod_nextMod]
    simp [shiftRightTwisted, conjTranspose_apply, h0]
  rw [hsum]
  simp only [shiftRightTwisted, conjTranspose_apply, nextMod_prevMod, and_self, ↓reduceIte]
  by_cases hs : s' = s
  · subst hs
    by_cases hr : r' = r
    · subst hr
      simp [star_seamPhase_mul_self]
    · have hne : ¬(r' = nextMod N (prevMod N r)) := by rw [nextMod_prevMod]; exact hr
      simp [hr, Ne.symm hr]
  · simp [hs, Ne.symm hs]

lemma shiftUpTwisted_mul_conjTranspose (N : ℕ) [NeZero N] (v : ℝ) :
    shiftUpTwisted N v * (shiftUpTwisted N v)ᴴ = 1 := by
  ext ⟨r, s⟩ ⟨r', s'⟩
  rw [Matrix.mul_apply]
  have hsum :
      ∑ x : Fin N × Fin N,
          shiftUpTwisted N v (r, s) x * (shiftUpTwisted N v)ᴴ x (r', s') =
        shiftUpTwisted N v (r, s) (r, nextMod N s) *
          (shiftUpTwisted N v)ᴴ (r, nextMod N s) (r', s') := by
    refine Finset.sum_eq_single (r, nextMod N s) ?_ (fun h ↦ absurd (Finset.mem_univ _) h)
    intro x _ hx
    have h0 : ¬(x.1 = r ∧ x.2 = nextMod N s) := by
      rintro ⟨h1, h2⟩
      exact hx (Prod.ext h1 h2)
    simp [shiftUpTwisted, h0]
  rw [hsum]
  simp only [shiftUpTwisted, conjTranspose_apply, true_and, ↓reduceIte]
  by_cases hr : r = r'
  · subst hr
    by_cases hs : s = s'
    · subst hs
      simp [self_mul_star_seamPhase]
    · have hne : ¬(nextMod N s = nextMod N s') := fun h ↦ hs (nextMod_injective N h)
      simp [hs, hne]
  · simp [hr]

lemma conjTranspose_mul_shiftUpTwisted (N : ℕ) [NeZero N] (v : ℝ) :
    (shiftUpTwisted N v)ᴴ * shiftUpTwisted N v = 1 := by
  ext ⟨r, s⟩ ⟨r', s'⟩
  rw [Matrix.mul_apply]
  have hsum :
      ∑ x : Fin N × Fin N,
          (shiftUpTwisted N v)ᴴ (r, s) x * shiftUpTwisted N v x (r', s') =
        (shiftUpTwisted N v)ᴴ (r, s) (r, prevMod N s) *
          shiftUpTwisted N v (r, prevMod N s) (r', s') := by
    refine Finset.sum_eq_single (r, prevMod N s) ?_ (fun h ↦ absurd (Finset.mem_univ _) h)
    intro x _ hx
    have h0 : ¬(r = x.1 ∧ s = nextMod N x.2) := by
      rintro ⟨h1, h2⟩
      apply hx
      rcases x with ⟨x1, x2⟩
      dsimp only at h1 h2
      subst h1
      rw [h2, prevMod_nextMod]
    simp [shiftUpTwisted, conjTranspose_apply, h0]
  rw [hsum]
  simp only [shiftUpTwisted, conjTranspose_apply, nextMod_prevMod, and_self, ↓reduceIte]
  by_cases hr : r' = r
  · subst hr
    by_cases hs : s' = s
    · subst hs
      simp [star_seamPhase_mul_self]
    · have hne : ¬(s' = nextMod N (prevMod N s)) := by rw [nextMod_prevMod]; exact hs
      simp [hs, Ne.symm hs]
  · simp [hr, Ne.symm hr]

/-- Twisted square graph Laplacian $L_\square(u, v)$ on the $N \times N$ microring torus. -/
noncomputable def squareDeviceLaplacian (N : ℕ) [NeZero N] (u v : ℝ) :
    Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  (4 : ℂ) • (1 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) -
    (shiftRightTwisted N u + (shiftRightTwisted N u)ᴴ +
      shiftUpTwisted N v + (shiftUpTwisted N v)ᴴ)

/-- Square microring torus Hamiltonian $H_\square / h = \nu_{\mathrm{ref}} I + j L_\square(u,
v)$. -/
noncomputable def squareDeviceHamiltonian (N : ℕ) [NeZero N] (ν_ref j u v : ℝ) :
    Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  (ν_ref : ℂ) • (1 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) +
    (j : ℂ) • squareDeviceLaplacian N u v

theorem squareDeviceLaplacian_isHermitian (N : ℕ) [NeZero N] (u v : ℝ) :
    (squareDeviceLaplacian N u v).IsHermitian := by
  unfold squareDeviceLaplacian
  rw [IsHermitian, conjTranspose_sub, conjTranspose_smul, conjTranspose_one]
  simp only [star_ofNat, conjTranspose_add, conjTranspose_conjTranspose]
  congr 1
  abel

theorem squareDeviceHamiltonian_isHermitian (N : ℕ) [NeZero N] (ν_ref j u v : ℝ) :
    (squareDeviceHamiltonian N ν_ref j u v).IsHermitian := by
  unfold squareDeviceHamiltonian
  rw [IsHermitian, conjTranspose_add, conjTranspose_smul, conjTranspose_smul, conjTranspose_one,
    (squareDeviceLaplacian_isHermitian N u v).eq]
  simp only [Complex.star_def, Complex.conj_ofReal]

/-- Twisted triangular graph Laplacian $L_\triangle(u, v)$ on the $N \times N$ microring torus
with diagonal links along $a_1 - a_2$ carrying seam phases $e^{2\pi i u}$, $e^{-2\pi i v}$, and
$e^{2\pi i (u - v)}$. -/
noncomputable def triangularDeviceLaplacian (N : ℕ) [NeZero N] (u v : ℝ) :
    Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  (6 : ℂ) • (1 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) -
    (shiftRightTwisted N u + (shiftRightTwisted N u)ᴴ +
      shiftUpTwisted N v + (shiftUpTwisted N v)ᴴ +
      shiftRightTwisted N u * (shiftUpTwisted N v)ᴴ +
      shiftUpTwisted N v * (shiftRightTwisted N u)ᴴ)

/-- Triangular microring torus Hamiltonian
$H_\triangle / h = \nu_{\mathrm{ref}} I + j L_\triangle(u, v)$. -/
noncomputable def triangularDeviceHamiltonian (N : ℕ) [NeZero N] (ν_ref j u v : ℝ) :
    Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  (ν_ref : ℂ) • (1 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) +
    (j : ℂ) • triangularDeviceLaplacian N u v

theorem triangularDeviceLaplacian_isHermitian (N : ℕ) [NeZero N] (u v : ℝ) :
    (triangularDeviceLaplacian N u v).IsHermitian := by
  unfold triangularDeviceLaplacian
  rw [IsHermitian, conjTranspose_sub, conjTranspose_smul, conjTranspose_one]
  simp only [star_ofNat, conjTranspose_add, conjTranspose_mul, conjTranspose_conjTranspose]
  congr 1
  abel

theorem triangularDeviceHamiltonian_isHermitian (N : ℕ) [NeZero N] (ν_ref j u v : ℝ) :
    (triangularDeviceHamiltonian N ν_ref j u v).IsHermitian := by
  unfold triangularDeviceHamiltonian
  rw [IsHermitian, conjTranspose_add, conjTranspose_smul, conjTranspose_smul, conjTranspose_one,
    (triangularDeviceLaplacian_isHermitian N u v).eq]
  simp only [Complex.star_def, Complex.conj_ofReal]

/-- Twisted Bloch eigenmode
$\psi_{p,q}(r, s) = \exp\!\bigl(2\pi i[(p + u)r / N + (q + v)s / N]\bigr)$
on the $N \times N$ torus. -/
noncomputable def blochMode (N : ℕ) (u v : ℝ) (p q : Fin N) : Fin N × Fin N → ℂ :=
  fun rs ↦ Complex.exp
    (2 * Real.pi *
      (((p.val : ℝ) + u) * (rs.1.val : ℝ) / N + ((q.val : ℝ) + v) * (rs.2.val : ℝ) / N) *
      Complex.I)

lemma blochMode_apply (N : ℕ) (u v : ℝ) (p q : Fin N) (rs : Fin N × Fin N) :
    blochMode N u v p q rs = Complex.exp (2 * Real.pi * (((p.val : ℝ) + u) * (rs.1.val : ℝ) / N +
      ((q.val : ℝ) + v) * (rs.2.val : ℝ) / N) * Complex.I) := by unfold blochMode; rfl

lemma blochMode_ne_zero (N : ℕ) (u v : ℝ) (p q : Fin N) :
    blochMode N u v p q ≠ 0 := by
  intro h
  have h0 := congrFun h (p, q)
  simp [blochMode] at h0

private lemma exp_phase_step (N : ℕ) [NeZero N] (u : ℝ) (p r : Fin N) :
    seamPhase N u r *
        Complex.exp (2 * Real.pi * (((p.val : ℝ) + u) * ((nextMod N r).val : ℝ) / N) * Complex.I) =
      Complex.exp (2 * Real.pi * (((p.val : ℝ) + u) / N) * Complex.I) *
        Complex.exp (2 * Real.pi * (((p.val : ℝ) + u) * (r.val : ℝ) / N) * Complex.I) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  unfold seamPhase nextMod
  split_ifs with h
  · have hmod : ((⟨(r.val + 1) % N, Nat.mod_lt _ (NeZero.pos N)⟩ : Fin N).val : ℝ) = 0 := by
      dsimp only
      have : (r.val + 1) % N = 0 := by rw [h, Nat.mod_self]
      exact_mod_cast this
    rw [hmod, ← Complex.exp_add, ← Complex.exp_add]
    have hr1 : (r.val : ℝ) + 1 = (N : ℝ) := by exact_mod_cast h
    have hexp :
        2 * Real.pi * u * Complex.I +
            2 * Real.pi * (((p.val : ℝ) + u) * 0 / N) * Complex.I -
          (2 * Real.pi * (((p.val : ℝ) + u) / N) * Complex.I +
            2 * Real.pi * (((p.val : ℝ) + u) * (r.val : ℝ) / N) * Complex.I) =
          -(p.val : ℂ) * (2 * Real.pi * Complex.I) := by
      have hsub :
          u + ((p.val : ℝ) + u) * 0 / (N : ℝ) -
            (((p.val : ℝ) + u) / (N : ℝ) + ((p.val : ℝ) + u) * (r.val : ℝ) / (N : ℝ)) =
            -(p.val : ℝ) := by
        calc u + ((p.val : ℝ) + u) * 0 / (N : ℝ) -
              (((p.val : ℝ) + u) / (N : ℝ) + ((p.val : ℝ) + u) * (r.val : ℝ) / (N : ℝ))
            = u - ((p.val : ℝ) + u) * ((r.val : ℝ) + 1) / (N : ℝ) := by ring
          _ = u - ((p.val : ℝ) + u) * (N : ℝ) / (N : ℝ) := by rw [hr1]
          _ = -(p.val : ℝ) := by field_simp [hN]; ring
      calc 2 * Real.pi * u * Complex.I +
              2 * Real.pi * (((p.val : ℝ) + u) * 0 / N) * Complex.I -
            (2 * Real.pi * (((p.val : ℝ) + u) / N) * Complex.I +
              2 * Real.pi * (((p.val : ℝ) + u) * (r.val : ℝ) / N) * Complex.I)
          = ((u + ((p.val : ℝ) + u) * 0 / (N : ℝ) -
              (((p.val : ℝ) + u) / (N : ℝ) + ((p.val : ℝ) + u) * (r.val : ℝ) / (N : ℝ)) : ℝ) : ℂ) *
              (2 * Real.pi * Complex.I) := by push_cast; ring
        _ = -(p.val : ℂ) * (2 * Real.pi * Complex.I) := by rw [hsub]; push_cast; ring
    have hper : Complex.exp (-(p.val : ℂ) * (2 * Real.pi * Complex.I)) = 1 := by
      simpa [neg_mul] using Complex.exp_int_mul_two_pi_mul_I (-(p.val : ℤ))
    calc Complex.exp (2 * Real.pi * u * Complex.I +
            2 * Real.pi * (((p.val : ℝ) + u) * 0 / N) * Complex.I)
        = Complex.exp ((2 * Real.pi * (((p.val : ℝ) + u) / N) * Complex.I +
            2 * Real.pi * (((p.val : ℝ) + u) * (r.val : ℝ) / N) * Complex.I) +
            -(p.val : ℂ) * (2 * Real.pi * Complex.I)) := by congr 1; linear_combination hexp
      _ = Complex.exp (2 * Real.pi * (((p.val : ℝ) + u) / N) * Complex.I +
            2 * Real.pi * (((p.val : ℝ) + u) * (r.val : ℝ) / N) * Complex.I) *
            Complex.exp (-(p.val : ℂ) * (2 * Real.pi * Complex.I)) := Complex.exp_add _ _
      _ = Complex.exp (2 * Real.pi * (((p.val : ℝ) + u) / N) * Complex.I +
            2 * Real.pi * (((p.val : ℝ) + u) * (r.val : ℝ) / N) * Complex.I) := by
          rw [hper, mul_one]
  · have hlt : r.val + 1 < N := by have := r.isLt; omega
    have hmod : ((⟨(r.val + 1) % N, Nat.mod_lt _ (NeZero.pos N)⟩ : Fin N).val : ℝ) =
        (r.val : ℝ) + 1 := by
      dsimp only
      have : (r.val + 1) % N = r.val + 1 := Nat.mod_eq_of_lt hlt
      exact_mod_cast this
    rw [hmod, one_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring

private lemma shiftRightTwisted_mulVec_blochMode (N : ℕ) [NeZero N] (u v : ℝ) (p q : Fin N) :
    shiftRightTwisted N u *ᵥ blochMode N u v p q =
      Complex.exp (2 * Real.pi * (((p.val : ℝ) + u) / N) * Complex.I) • blochMode N u v p q := by
  ext ⟨r, s⟩
  rw [mulVec, dotProduct]
  have hsum :
      ∑ x : Fin N × Fin N, shiftRightTwisted N u (r, s) x * blochMode N u v p q x =
        shiftRightTwisted N u (r, s) (nextMod N r, s) * blochMode N u v p q (nextMod N r, s) := by
    refine Finset.sum_eq_single (nextMod N r, s) ?_ (fun h ↦ absurd (Finset.mem_univ _) h)
    intro x _ hx
    have h0 : ¬(x.2 = s ∧ x.1 = nextMod N r) := by
      rintro ⟨h2, h1⟩
      exact hx (Prod.ext h1 h2)
    simp [shiftRightTwisted, h0]
  rw [hsum]
  simp only [shiftRightTwisted, and_self, ↓reduceIte, Pi.smul_apply, smul_eq_mul, blochMode]
  have hsplit :
      ∀ r' : Fin N,
        Complex.exp (2 * Real.pi *
          (((p.val : ℝ) + u) * (r'.val : ℝ) / N + ((q.val : ℝ) + v) * (s.val : ℝ) / N) *
          Complex.I) =
        Complex.exp (2 * Real.pi * (((p.val : ℝ) + u) * (r'.val : ℝ) / N) * Complex.I) *
          Complex.exp (2 * Real.pi * (((q.val : ℝ) + v) * (s.val : ℝ) / N) * Complex.I) := by
    intro r'
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [hsplit (nextMod N r), hsplit r, ← mul_assoc, exp_phase_step, mul_assoc]

private lemma shiftUpTwisted_mulVec_blochMode (N : ℕ) [NeZero N] (u v : ℝ) (p q : Fin N) :
    shiftUpTwisted N v *ᵥ blochMode N u v p q =
      Complex.exp (2 * Real.pi * (((q.val : ℝ) + v) / N) * Complex.I) • blochMode N u v p q := by
  ext ⟨r, s⟩
  rw [mulVec, dotProduct]
  have hsum :
      ∑ x : Fin N × Fin N, shiftUpTwisted N v (r, s) x * blochMode N u v p q x =
        shiftUpTwisted N v (r, s) (r, nextMod N s) * blochMode N u v p q (r, nextMod N s) := by
    refine Finset.sum_eq_single (r, nextMod N s) ?_ (fun h ↦ absurd (Finset.mem_univ _) h)
    intro x _ hx
    have h0 : ¬(x.1 = r ∧ x.2 = nextMod N s) := by
      rintro ⟨h1, h2⟩
      exact hx (Prod.ext h1 h2)
    simp [shiftUpTwisted, h0]
  rw [hsum]
  simp only [shiftUpTwisted, and_self, ↓reduceIte, Pi.smul_apply, smul_eq_mul, blochMode]
  have hsplit :
      ∀ s' : Fin N,
        Complex.exp (2 * Real.pi *
          (((p.val : ℝ) + u) * (r.val : ℝ) / N + ((q.val : ℝ) + v) * (s'.val : ℝ) / N) *
          Complex.I) =
        Complex.exp (2 * Real.pi * (((p.val : ℝ) + u) * (r.val : ℝ) / N) * Complex.I) *
          Complex.exp (2 * Real.pi * (((q.val : ℝ) + v) * (s'.val : ℝ) / N) * Complex.I) := by
    intro s'
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [hsplit (nextMod N s), hsplit s]
  calc seamPhase N v s *
        (Complex.exp (2 * Real.pi * (((p.val : ℝ) + u) * (r.val : ℝ) / N) * Complex.I) *
          Complex.exp (2 * Real.pi * (((q.val : ℝ) + v) * ((nextMod N s).val : ℝ) / N) * Complex.I))
      = Complex.exp (2 * Real.pi * (((p.val : ℝ) + u) * (r.val : ℝ) / N) * Complex.I) *
          (seamPhase N v s *
            Complex.exp (2 * Real.pi * (((q.val : ℝ) + v) * ((nextMod N s).val : ℝ) / N) *
              Complex.I)) := by ring
    _ = Complex.exp (2 * Real.pi * (((p.val : ℝ) + u) * (r.val : ℝ) / N) * Complex.I) *
          (Complex.exp (2 * Real.pi * (((q.val : ℝ) + v) / N) * Complex.I) *
            Complex.exp (2 * Real.pi * (((q.val : ℝ) + v) * (s.val : ℝ) / N) * Complex.I)) := by
        rw [exp_phase_step]
    _ = Complex.exp (2 * Real.pi * (((q.val : ℝ) + v) / N) * Complex.I) *
          (Complex.exp (2 * Real.pi * (((p.val : ℝ) + u) * (r.val : ℝ) / N) * Complex.I) *
            Complex.exp (2 * Real.pi * (((q.val : ℝ) + v) * (s.val : ℝ) / N) * Complex.I)) := by
        ring

private lemma conjTranspose_mulVec_of_unitary_eig {m : Type*} [Fintype m] [DecidableEq m]
    {T : Matrix m m ℂ} (hT : Tᴴ * T = 1) {ψ : m → ℂ} {θ : ℝ}
    (heig : T *ᵥ ψ = Complex.exp ((θ : ℂ) * Complex.I) • ψ) :
    Tᴴ *ᵥ ψ = Complex.exp ((-(θ : ℂ)) * Complex.I) • ψ := by
  have h1 : ψ = Complex.exp ((θ : ℂ) * Complex.I) • (Tᴴ *ᵥ ψ) := by
    calc ψ = (1 : Matrix m m ℂ) *ᵥ ψ := (one_mulVec ψ).symm
      _ = (Tᴴ * T) *ᵥ ψ := by rw [hT]
      _ = Tᴴ *ᵥ (T *ᵥ ψ) := (mulVec_mulVec ψ Tᴴ T).symm
      _ = Tᴴ *ᵥ (Complex.exp ((θ : ℂ) * Complex.I) • ψ) := by rw [heig]
      _ = Complex.exp ((θ : ℂ) * Complex.I) • (Tᴴ *ᵥ ψ) := mulVec_smul Tᴴ _ ψ
  calc Tᴴ *ᵥ ψ = Complex.exp ((-(θ : ℂ)) * Complex.I) •
          (Complex.exp ((θ : ℂ) * Complex.I) • (Tᴴ *ᵥ ψ)) := by
        rw [smul_smul, ← Complex.exp_add]
        have : -(θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I = 0 := by ring
        rw [this, Complex.exp_zero, one_smul]
    _ = Complex.exp ((-(θ : ℂ)) * Complex.I) • ψ := by rw [← h1]

private lemma exp_add_exp_neg_mul_I (θ : ℝ) :
    Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp ((-(θ : ℂ)) * Complex.I) =
      ((2 * Real.cos θ : ℝ) : ℂ) := by
  rw [Complex.exp_mul_I,
    show (-(θ : ℂ)) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I]
  push_cast
  rw [Complex.cos_neg, Complex.sin_neg]
  ring

/-- Exact resonance frequency $\nu_{pq}^\square(u, v)$ of the $N \times N$ twisted square microring
torus. -/
noncomputable def squareDeviceFreq (N : ℕ) (ν_ref j u v : ℝ) (p q : Fin N) : ℝ :=
  ν_ref + 4 * j - 2 * j *
    (Real.cos (2 * Real.pi * ((p.val : ℝ) + u) / N) +
      Real.cos (2 * Real.pi * ((q.val : ℝ) + v) / N))

/-- **Equation**: every Bloch mode $\psi_{p,q}$ is an exact
eigenvector of $H_\square / h$ with eigenvalue $\nu_{pq}^\square(u, v)$. -/
theorem squareDeviceHamiltonian_mulVec_blochMode (N : ℕ) [NeZero N] (ν_ref j u v : ℝ)
    (p q : Fin N) :
    squareDeviceHamiltonian N ν_ref j u v *ᵥ blochMode N u v p q =
      (squareDeviceFreq N ν_ref j u v p q : ℂ) • blochMode N u v p q := by
  set ψ := blochMode N u v p q
  set θp : ℝ := 2 * Real.pi * ((p.val : ℝ) + u) / N
  set θq : ℝ := 2 * Real.pi * ((q.val : ℝ) + v) / N
  have h1 : shiftRightTwisted N u *ᵥ ψ = Complex.exp ((θp : ℂ) * Complex.I) • ψ := by
    rw [show (θp : ℂ) = 2 * Real.pi * (((p.val : ℝ) + u) / N) by dsimp [θp]; push_cast; ring]
    exact shiftRightTwisted_mulVec_blochMode N u v p q
  have h2 : shiftUpTwisted N v *ᵥ ψ = Complex.exp ((θq : ℂ) * Complex.I) • ψ := by
    rw [show (θq : ℂ) = 2 * Real.pi * (((q.val : ℝ) + v) / N) by dsimp [θq]; push_cast; ring]
    exact shiftUpTwisted_mulVec_blochMode N u v p q
  have h1c := conjTranspose_mulVec_of_unitary_eig (conjTranspose_mul_shiftRightTwisted N u) h1
  have h2c := conjTranspose_mulVec_of_unitary_eig (conjTranspose_mul_shiftUpTwisted N v) h2
  unfold squareDeviceHamiltonian squareDeviceLaplacian squareDeviceFreq
  rw [add_mulVec, smul_mulVec, smul_mulVec, sub_mulVec, smul_mulVec, one_mulVec,
    add_mulVec, add_mulVec, add_mulVec, h1, h1c, h2, h2c]
  simp only [← add_smul, ← sub_smul, smul_smul]
  congr 1
  have he1 : Complex.exp ((θp : ℂ) * Complex.I) + Complex.exp ((-(θp : ℂ)) * Complex.I) =
      (2 * Real.cos θp : ℂ) := by simpa using exp_add_exp_neg_mul_I θp
  have he2 : Complex.exp ((θq : ℂ) * Complex.I) + Complex.exp ((-(θq : ℂ)) * Complex.I) =
      (2 * Real.cos θq : ℂ) := by simpa using exp_add_exp_neg_mul_I θq
  rw [show (ν_ref : ℂ) + (j : ℂ) * (4 -
      (Complex.exp ((θp : ℂ) * Complex.I) + Complex.exp ((-(θp : ℂ)) * Complex.I) +
        Complex.exp ((θq : ℂ) * Complex.I) + Complex.exp ((-(θq : ℂ)) * Complex.I))) =
    (ν_ref : ℂ) + (j : ℂ) * (4 - ((Complex.exp ((θp : ℂ) * Complex.I) +
      Complex.exp ((-(θp : ℂ)) * Complex.I)) + (Complex.exp ((θq : ℂ) * Complex.I) +
      Complex.exp ((-(θq : ℂ)) * Complex.I)))) by ring, he1, he2]
  dsimp only [θp, θq]; push_cast; ring

/-- Exact resonance frequency $\nu_{pq}^\triangle(u, v)$ of the $N \times N$ twisted triangular
microring torus. -/
noncomputable def triangularDeviceFreq (N : ℕ) (ν_ref j u v : ℝ) (p q : Fin N) : ℝ :=
  let θp := 2 * Real.pi * ((p.val : ℝ) + u) / N
  let θq := 2 * Real.pi * ((q.val : ℝ) + v) / N
  ν_ref + 6 * j - 2 * j * (Real.cos θp + Real.cos θq + Real.cos (θp - θq))

lemma triangularDeviceFreq_def (N : ℕ) (ν_ref j u v : ℝ) (p q : Fin N) :
    triangularDeviceFreq N ν_ref j u v p q =
      let θp := 2 * Real.pi * ((p.val : ℝ) + u) / N; let θq := 2 * Real.pi * ((q.val : ℝ) + v) / N
      ν_ref + 6 * j - 2 * j * (Real.cos θp + Real.cos θq + Real.cos (θp - θq)) := by
  unfold triangularDeviceFreq; rfl

/-- **Equation**: every Bloch mode $\psi_{p,q}$ is an
exact eigenvector of $H_\triangle / h$ with eigenvalue $\nu_{pq}^\triangle(u, v)$. -/
theorem triangularDeviceHamiltonian_mulVec_blochMode (N : ℕ) [NeZero N] (ν_ref j u v : ℝ)
    (p q : Fin N) :
    triangularDeviceHamiltonian N ν_ref j u v *ᵥ blochMode N u v p q =
      (triangularDeviceFreq N ν_ref j u v p q : ℂ) • blochMode N u v p q := by
  set ψ := blochMode N u v p q
  set θp : ℝ := 2 * Real.pi * ((p.val : ℝ) + u) / N
  set θq : ℝ := 2 * Real.pi * ((q.val : ℝ) + v) / N
  have h1 : shiftRightTwisted N u *ᵥ ψ = Complex.exp ((θp : ℂ) * Complex.I) • ψ := by
    rw [show (θp : ℂ) = 2 * Real.pi * (((p.val : ℝ) + u) / N) by dsimp [θp]; push_cast; ring]
    exact shiftRightTwisted_mulVec_blochMode N u v p q
  have h2 : shiftUpTwisted N v *ᵥ ψ = Complex.exp ((θq : ℂ) * Complex.I) • ψ := by
    rw [show (θq : ℂ) = 2 * Real.pi * (((q.val : ℝ) + v) / N) by dsimp [θq]; push_cast; ring]
    exact shiftUpTwisted_mulVec_blochMode N u v p q
  have h1c := conjTranspose_mulVec_of_unitary_eig (conjTranspose_mul_shiftRightTwisted N u) h1
  have h2c := conjTranspose_mulVec_of_unitary_eig (conjTranspose_mul_shiftUpTwisted N v) h2
  have h3 : (shiftRightTwisted N u * (shiftUpTwisted N v)ᴴ) *ᵥ ψ =
      Complex.exp (((θp - θq : ℝ) : ℂ) * Complex.I) • ψ := by
    rw [← mulVec_mulVec, h2c, mulVec_smul, h1, smul_smul, ← Complex.exp_add]
    congr 2; push_cast; ring
  have h3c : (shiftUpTwisted N v * (shiftRightTwisted N u)ᴴ) *ᵥ ψ =
      Complex.exp ((-((θp - θq : ℝ) : ℂ)) * Complex.I) • ψ := by
    rw [← mulVec_mulVec, h1c, mulVec_smul, h2, smul_smul, ← Complex.exp_add]
    congr 2; push_cast; ring
  unfold triangularDeviceHamiltonian triangularDeviceLaplacian triangularDeviceFreq
  dsimp only
  rw [add_mulVec, smul_mulVec, smul_mulVec, sub_mulVec, smul_mulVec, one_mulVec,
    add_mulVec, add_mulVec, add_mulVec, add_mulVec, add_mulVec, h1, h1c, h2, h2c, h3, h3c]
  simp only [← add_smul, ← sub_smul, smul_smul]
  congr 1
  have he1 : Complex.exp ((θp : ℂ) * Complex.I) + Complex.exp ((-(θp : ℂ)) * Complex.I) =
      (2 * Real.cos θp : ℂ) := by simpa using exp_add_exp_neg_mul_I θp
  have he2 : Complex.exp ((θq : ℂ) * Complex.I) + Complex.exp ((-(θq : ℂ)) * Complex.I) =
      (2 * Real.cos θq : ℂ) := by simpa using exp_add_exp_neg_mul_I θq
  have he3 : Complex.exp (((θp - θq : ℝ) : ℂ) * Complex.I) +
      Complex.exp ((-((θp - θq : ℝ) : ℂ)) * Complex.I) =
      (2 * Real.cos (θp - θq) : ℂ) := by simpa using exp_add_exp_neg_mul_I (θp - θq)
  rw [show (ν_ref : ℂ) + (j : ℂ) * (6 -
      (Complex.exp ((θp : ℂ) * Complex.I) + Complex.exp ((-(θp : ℂ)) * Complex.I) +
        Complex.exp ((θq : ℂ) * Complex.I) + Complex.exp ((-(θq : ℂ)) * Complex.I) +
        Complex.exp (((θp - θq : ℝ) : ℂ) * Complex.I) +
        Complex.exp ((-((θp - θq : ℝ) : ℂ)) * Complex.I))) =
    (ν_ref : ℂ) + (j : ℂ) * (6 - ((Complex.exp ((θp : ℂ) * Complex.I) +
      Complex.exp ((-(θp : ℂ)) * Complex.I)) + (Complex.exp ((θq : ℂ) * Complex.I) +
      Complex.exp ((-(θq : ℂ)) * Complex.I)) + (Complex.exp (((θp - θq : ℝ) : ℂ) * Complex.I) +
      Complex.exp ((-((θp - θq : ℝ) : ℂ)) * Complex.I)))) by ring, he1, he2, he3]
  dsimp only [θp, θq]; push_cast; ring

/-! ### Section 7: Exact Finite-Device Gaps, Branches, Centroids, Slopes & Merging Threshold -/

/-- Lowest frequency $\min_{p,q} \nu_{pq}^\square(u, v)$ of the $N \times N$ square device. -/
noncomputable def squareLowestFreq (N : ℕ) [NeZero N] (ν_ref j u v : ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty
    (fun pq : Fin N × Fin N ↦ squareDeviceFreq N ν_ref j u v pq.1 pq.2)

/-- Square next-shell gap $\Delta_N^\square = 2j(\cos(\pi/N) - \cos(3\pi/N))$. -/
noncomputable def squareShellGap (N : ℕ) (j : ℝ) : ℝ :=
  2 * j * (Real.cos (Real.pi / N) - Real.cos (3 * Real.pi / N))

/-- Four exact square branches $\nu_{s,t}^\square(\varepsilon_u, \varepsilon_v)$ near $(1/2, 1/2)$
for $s, t \in \{-1, +1\}$. -/
noncomputable def squareBranchFreq (N : ℕ) (ν_ref j ε_u ε_v : ℝ) (s t : ℤ) : ℝ :=
  ν_ref + 4 * j - 2 * j *
    (Real.cos (2 * Real.pi * (ε_u + (s : ℝ) / 2) / N) +
      Real.cos (2 * Real.pi * (ε_v + (t : ℝ) / 2) / N))

/-- Exact four-line centroid $\bar{\nu}_\square(\varepsilon_u, \varepsilon_v)$. -/
noncomputable def squareCentroid (N : ℕ) (ν_ref j ε_u ε_v : ℝ) : ℝ :=
  ν_ref + 4 * j - 2 * j * Real.cos (Real.pi / N) *
    (Real.cos (2 * Real.pi * ε_u / N) + Real.cos (2 * Real.pi * ε_v / N))

/-- First-order square splitting slope $A_N = \frac{4\pi j}{N}\sin(\pi/N)$. -/
noncomputable def squareSlope (N : ℕ) (j : ℝ) : ℝ :=
  4 * Real.pi * j / N * Real.sin (Real.pi / N)

/-- Second-order square centroid curvature $C_N = \frac{8\pi^2 j}{N^2}\cos(\pi/N)$. -/
noncomputable def squareCurvature (N : ℕ) (j : ℝ) : ℝ :=
  8 * Real.pi ^ 2 * j / (N : ℝ) ^ 2 * Real.cos (Real.pi / N)

private lemma exists_fin_cos_ge_cos_pi_div (N : ℕ) (hN : 2 ≤ N) (u : ℝ) :
    ∃ p : Fin N, Real.cos (Real.pi / N) ≤ Real.cos (2 * Real.pi * ((p.val : ℝ) + u) / N) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  let k : ℤ := round (-u)
  have hk_abs : |u + (k : ℝ)| ≤ 1 / 2 := by
    have h1 := abs_sub_round (-u)
    have h2 : -u - (k : ℝ) = -(u + (k : ℝ)) := by ring
    rwa [h2, abs_neg] at h1
  let r : ℤ := k % (N : ℤ)
  have hr_nonneg : 0 ≤ r := Int.emod_nonneg k (Nat.cast_ne_zero.mpr (by omega))
  have hr_lt : r < (N : ℤ) := Int.emod_lt_of_pos k (Nat.cast_pos.mpr (by omega))
  let q : ℤ := k / (N : ℤ)
  have hk_decomp : (k : ℝ) = (N : ℝ) * (q : ℝ) + (r : ℝ) := by
    have : k = (N : ℤ) * q + r := (Int.mul_ediv_add_emod k (N : ℤ)).symm
    exact_mod_cast this
  refine ⟨⟨r.toNat, by omega⟩, ?_⟩
  have hr_cast : ((r.toNat : ℕ) : ℝ) = (r : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hr_nonneg
  have hangle :
      2 * Real.pi * (((r.toNat : ℕ) : ℝ) + u) / (N : ℝ) =
        2 * Real.pi * (u + (k : ℝ)) / (N : ℝ) - (q : ℝ) * (2 * Real.pi) := by
    rw [hr_cast, hk_decomp]
    field_simp [hNne]
    ring
  have hper :
      Real.cos (2 * Real.pi * (((r.toNat : ℕ) : ℝ) + u) / (N : ℝ)) =
        Real.cos (2 * Real.pi * |u + (k : ℝ)| / (N : ℝ)) := by
    rw [hangle, Real.cos_sub_int_mul_two_pi]
    rcases le_total 0 (u + (k : ℝ)) with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, show 2 * Real.pi * -(u + (k : ℝ)) / (N : ℝ) =
        -(2 * Real.pi * (u + (k : ℝ)) / (N : ℝ)) by ring, Real.cos_neg]
  rw [hper]
  refine Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) ?_ ?_
  · have : Real.pi / (N : ℝ) ≤ Real.pi :=
      div_le_self Real.pi_pos.le (Nat.one_le_cast.mpr (by omega))
    linarith [show 2 * Real.pi * |u + (k : ℝ)| / (N : ℝ) ≤ Real.pi / (N : ℝ) by
      rw [div_le_div_iff_of_pos_right hNpos]
      nlinarith [Real.pi_pos]]
  · rw [div_le_div_iff_of_pos_right hNpos]
    nlinarith [Real.pi_pos]

private lemma cos_two_pi_half_le (N : ℕ) (hN : 2 ≤ N) (p : Fin N) :
    Real.cos (2 * Real.pi * ((p.val : ℝ) + 1 / 2) / N) ≤ Real.cos (Real.pi / N) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hp0 : (0 : ℝ) ≤ p.val := Nat.cast_nonneg _
  have hp1 : (p.val : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (by omega : p.val + 1 ≤ N)
  have hlo : Real.pi / N ≤ 2 * Real.pi * ((p.val : ℝ) + 1 / 2) / N := by
    rw [div_le_div_iff_of_pos_right hNpos]
    nlinarith [Real.pi_pos]
  have hhi : 2 * Real.pi * ((p.val : ℝ) + 1 / 2) / N ≤ 2 * Real.pi - Real.pi / N := by
    have hsum : 2 * Real.pi * ((p.val : ℝ) + 1 / 2) / N + Real.pi / N =
        2 * Real.pi * ((p.val : ℝ) + 1) / N := by ring
    rw [le_sub_iff_add_le, hsum, div_le_iff₀ hNpos]
    nlinarith [Real.pi_pos]
  rcases le_total (2 * Real.pi * ((p.val : ℝ) + 1 / 2) / N) Real.pi with hmid | hmid
  · exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hmid hlo
  · rw [← Real.cos_two_pi_sub]
    refine Real.cos_le_cos_of_nonneg_of_le_pi
      (by linarith [Real.pi_pos, div_pos Real.pi_pos hNpos])
      (by linarith [Real.pi_pos, div_pos Real.pi_pos hNpos]) ?_
    linarith

private lemma cos_two_pi_half_le_three (N : ℕ) (hN : 2 ≤ N) (p : Fin N)
    (hp0 : p.val ≠ 0) (hpN : p.val ≠ N - 1) :
    Real.cos (2 * Real.pi * ((p.val : ℝ) + 1 / 2) / N) ≤ Real.cos (3 * Real.pi / N) := by
  have hN3 : 3 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hp1 : (1 : ℝ) ≤ p.val := by exact_mod_cast (by omega : 1 ≤ p.val)
  have hp2 : (p.val : ℝ) + 2 ≤ (N : ℝ) := by exact_mod_cast (by omega : p.val + 2 ≤ N)
  have hlo : 3 * Real.pi / N ≤ 2 * Real.pi * ((p.val : ℝ) + 1 / 2) / N := by
    rw [div_le_div_iff_of_pos_right hNpos]
    nlinarith [Real.pi_pos]
  have hhi : 2 * Real.pi * ((p.val : ℝ) + 1 / 2) / N ≤ 2 * Real.pi - 3 * Real.pi / N := by
    rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ hNpos]
    nlinarith [Real.pi_pos]
  rcases le_total (2 * Real.pi * ((p.val : ℝ) + 1 / 2) / N) Real.pi with hmid | hmid
  · exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hmid hlo
  · rw [← Real.cos_two_pi_sub]
    have h3pi : 0 < 3 * Real.pi / (N : ℝ) := by positivity
    refine Real.cos_le_cos_of_nonneg_of_le_pi
      (by linarith [Real.pi_pos, h3pi]) (by linarith [Real.pi_pos, h3pi]) ?_
    linarith

/-- **Equation**: at $(u, v) = (1/2, 1/2)$, each of the four modes
$(p, q) \in \{0, N - 1\}^2$ has frequency $\nu_{\mathrm{ref}} + 4j(1 - \cos(\pi/N))$. -/
theorem squareDeviceFreq_half_half_ground (N : ℕ) (hN : 2 ≤ N) (ν_ref j : ℝ) (p q : Fin N)
    (hp : p.val = 0 ∨ p.val = N - 1) (hq : q.val = 0 ∨ q.val = N - 1) :
    squareDeviceFreq N ν_ref j (1 / 2) (1 / 2) p q =
      ν_ref + 4 * j * (1 - Real.cos (Real.pi / N)) := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcos : ∀ r : Fin N, r.val = 0 ∨ r.val = N - 1 →
      Real.cos (2 * Real.pi * ((r.val : ℝ) + 1 / 2) / N) = Real.cos (Real.pi / N) := by
    rintro r (h0 | hlast)
    · rw [h0]; congr 1; field_simp [hNne]; ring
    · have hr : (r.val : ℝ) + 1 = (N : ℝ) := by exact_mod_cast (by omega : r.val + 1 = N)
      have hr' : (r.val : ℝ) = (N : ℝ) - 1 := by linarith
      rw [hr', show 2 * Real.pi * ((N : ℝ) - 1 + 1 / 2) / (N : ℝ) =
        2 * Real.pi - Real.pi / (N : ℝ) by field_simp [hNne]; ring, Real.cos_two_pi_sub]
  unfold squareDeviceFreq
  rw [hcos p hp, hcos q hq]
  ring

/-- Every mode outside $\{0, N - 1\}^2$ at $(u, v) = (1/2, 1/2)$ lies at least
$\Delta_N^\square = 2j(\cos(\pi/N) - \cos(3\pi/N))$ above the fourfold ground manifold. -/
theorem squareDeviceFreq_half_half_excited_ge (N : ℕ) (hN : 2 ≤ N) (ν_ref j : ℝ) (hj : 0 < j)
    (p q : Fin N) (hnot : ¬((p.val = 0 ∨ p.val = N - 1) ∧ (q.val = 0 ∨ q.val = N - 1))) :
    ν_ref + 4 * j * (1 - Real.cos (Real.pi / N)) + squareShellGap N j ≤
      squareDeviceFreq N ν_ref j (1 / 2) (1 / 2) p q := by
  have hcp := cos_two_pi_half_le N hN p
  have hcq := cos_two_pi_half_le N hN q
  unfold squareDeviceFreq squareShellGap
  by_cases hp : p.val = 0 ∨ p.val = N - 1
  · have hq : ¬(q.val = 0 ∨ q.val = N - 1) := fun h ↦ hnot ⟨hp, h⟩
    push Not at hq
    have hcq3 := cos_two_pi_half_le_three N hN q hq.1 hq.2
    nlinarith
  · push Not at hp
    have hcp3 := cos_two_pi_half_le_three N hN p hp.1 hp.2
    nlinarith

/-- Exact lowest frequency at $(u, v) = (1/2, 1/2)$ for every $N \ge 2$ and $j > 0$. -/
theorem squareLowestFreq_half_half (N : ℕ) [NeZero N] (hN : 2 ≤ N) (ν_ref j : ℝ) (hj : 0 < j) :
    squareLowestFreq N ν_ref j (1 / 2) (1 / 2) =
      ν_ref + 4 * j * (1 - Real.cos (Real.pi / N)) := by
  apply le_antisymm
  · calc squareLowestFreq N ν_ref j (1 / 2) (1 / 2)
        ≤ squareDeviceFreq N ν_ref j (1 / 2) (1 / 2) 0 0 :=
          Finset.inf'_le _ (Finset.mem_univ ((0, 0) : Fin N × Fin N))
      _ = ν_ref + 4 * j * (1 - Real.cos (Real.pi / N)) :=
          squareDeviceFreq_half_half_ground N hN ν_ref j 0 0 (Or.inl rfl) (Or.inl rfl)
  · refine Finset.le_inf' _ _ fun ⟨p, q⟩ _ ↦ ?_
    unfold squareDeviceFreq
    nlinarith [cos_two_pi_half_le N hN p, cos_two_pi_half_le N hN q]

/-- **Global maximization of the square lowest frequency at $(1/2, 1/2)$**: for every $N \ge 2$,
$j > 0$, and $(u, v) \in \mathbb{R}^2$, $\nu_{\min}^\square(u, v) \le \nu_\star^\square$. -/
theorem squareLowestFreq_le_half_half (N : ℕ) [NeZero N] (hN : 2 ≤ N) (ν_ref j u v : ℝ)
    (hj : 0 < j) :
    squareLowestFreq N ν_ref j u v ≤ squareLowestFreq N ν_ref j (1 / 2) (1 / 2) := by
  obtain ⟨p, hp⟩ := exists_fin_cos_ge_cos_pi_div N hN u
  obtain ⟨q, hq⟩ := exists_fin_cos_ge_cos_pi_div N hN v
  rw [squareLowestFreq_half_half N hN ν_ref j hj]
  calc squareLowestFreq N ν_ref j u v
      ≤ squareDeviceFreq N ν_ref j u v p q :=
        Finset.inf'_le _ (Finset.mem_univ ((p, q) : Fin N × Fin N))
    _ ≤ ν_ref + 4 * j * (1 - Real.cos (Real.pi / N)) := by
        unfold squareDeviceFreq; nlinarith

/-- **Equation**: near $(1/2, 1/2)$, the four lowest modes
$(p, q) \in \{0, N - 1\}^2$ equal $\nu_{s,t}^\square(\varepsilon_u, \varepsilon_v)$ with
$s = +1$ for $p = 0$ and $s = -1$ for $p = N - 1$. -/
theorem squareDeviceFreq_near_half_eq_branch (N : ℕ) (hN : 2 ≤ N) (ν_ref j ε_u ε_v : ℝ)
    (p q : Fin N) (s t : ℤ)
    (hp : (p.val = 0 ∧ s = 1) ∨ (p.val = N - 1 ∧ s = -1))
    (hq : (q.val = 0 ∧ t = 1) ∨ (q.val = N - 1 ∧ t = -1)) :
    squareDeviceFreq N ν_ref j (1 / 2 + ε_u) (1 / 2 + ε_v) p q =
      squareBranchFreq N ν_ref j ε_u ε_v s t := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcos : ∀ (r : Fin N) (σ : ℤ) (ε : ℝ),
      (r.val = 0 ∧ σ = 1) ∨ (r.val = N - 1 ∧ σ = -1) →
      Real.cos (2 * Real.pi * ((r.val : ℝ) + (1 / 2 + ε)) / N) =
        Real.cos (2 * Real.pi * (ε + (σ : ℝ) / 2) / N) := by
    rintro r σ ε (⟨h0, hs1⟩ | ⟨hlast, hsm1⟩)
    · rw [h0, hs1]; congr 1; field_simp [hNne]; ring
    · have hr1 : (r.val : ℝ) + 1 = (N : ℝ) := by exact_mod_cast (by omega : r.val + 1 = N)
      have hr : (r.val : ℝ) = (N : ℝ) - 1 := by linarith
      rw [hr, hsm1]
      have harg :
          2 * Real.pi * ((N : ℝ) - 1 + (1 / 2 + ε)) / (N : ℝ) =
            2 * Real.pi * (ε + (-1 : ℤ) / 2) / (N : ℝ) + 2 * Real.pi := by
        field_simp [hNne]; ring
      rw [harg, Real.cos_add_two_pi]
  unfold squareDeviceFreq squareBranchFreq
  rw [hcos p s ε_u hp, hcos q t ε_v hq]

/-- **Equation**: the average of the four square branches is
$\bar{\nu}_\square(\varepsilon_u, \varepsilon_v)$. -/
theorem squareCentroid_eq_avg_branches (N : ℕ) (ν_ref j ε_u ε_v : ℝ) :
    (squareBranchFreq N ν_ref j ε_u ε_v 1 1 +
      squareBranchFreq N ν_ref j ε_u ε_v 1 (-1) +
      squareBranchFreq N ν_ref j ε_u ε_v (-1) 1 +
      squareBranchFreq N ν_ref j ε_u ε_v (-1) (-1)) / 4 =
      squareCentroid N ν_ref j ε_u ε_v := by
  unfold squareBranchFreq squareCentroid
  have hcos_pair : ∀ ε : ℝ,
      Real.cos (2 * Real.pi * (ε + (1 : ℤ) / 2) / N) +
        Real.cos (2 * Real.pi * (ε + (-1 : ℤ) / 2) / N) =
        2 * Real.cos (Real.pi / N) * Real.cos (2 * Real.pi * ε / N) := by
    intro ε
    have ha : 2 * Real.pi * (ε + (1 : ℤ) / 2) / (N : ℝ) =
        2 * Real.pi * ε / (N : ℝ) + Real.pi / (N : ℝ) := by push_cast; ring
    have hb : 2 * Real.pi * (ε + (-1 : ℤ) / 2) / (N : ℝ) =
        2 * Real.pi * ε / (N : ℝ) - Real.pi / (N : ℝ) := by push_cast; ring
    rw [ha, hb, Real.cos_add, Real.cos_sub]
    ring
  have h1 := hcos_pair ε_u
  have h2 := hcos_pair ε_v
  linear_combination -j * h1 - j * h2

/-- **Equation (24, slope $A_N$)**: at
$(\varepsilon_u, \varepsilon_v) = (0, 0)$, $\partial_{\varepsilon_u} \nu_{s,t}^\square = s A_N$. -/
theorem hasDerivAt_squareBranchFreq_u (N : ℕ) (_hN : 1 ≤ N) (ν_ref j ε_v : ℝ) (s t : ℤ)
    (hs : s = 1 ∨ s = -1) :
    HasDerivAt (fun ε_u ↦ squareBranchFreq N ν_ref j ε_u ε_v s t)
      ((s : ℝ) * squareSlope N j) 0 := by
  let g : ℝ → ℝ := fun ε_u ↦ 2 * Real.pi * (ε_u + (s : ℝ) / 2) / (N : ℝ)
  have hg : HasDerivAt g (2 * Real.pi / (N : ℝ)) 0 := by
    convert ((hasDerivAt_id (0 : ℝ)).add_const ((s : ℝ) / 2)).const_mul
      (2 * Real.pi / (N : ℝ)) using 1
    · ext x; dsimp [g]; ring
    · ring
  have hcos : HasDerivAt (fun ε_u ↦ Real.cos (g ε_u))
      (-Real.sin (g 0) * (2 * Real.pi / (N : ℝ))) 0 := (Real.hasDerivAt_cos (g 0)).comp 0 hg
  have hfull : HasDerivAt (fun ε_u ↦ squareBranchFreq N ν_ref j ε_u ε_v s t)
      (0 - 2 * j * (-Real.sin (g 0) * (2 * Real.pi / (N : ℝ)) + 0)) 0 := by
    convert (hasDerivAt_const (0 : ℝ) (ν_ref + 4 * j)).sub
      ((hcos.add_const (Real.cos (2 * Real.pi * (ε_v + (t : ℝ) / 2) / (N : ℝ)))).const_mul
        (2 * j)) using 1
    · ext x; unfold squareBranchFreq; dsimp [g]
    · ring
  have hsin : Real.sin (g 0) = (s : ℝ) * Real.sin (Real.pi / (N : ℝ)) := by
    rcases hs with rfl | rfl
    · have : g 0 = Real.pi / (N : ℝ) := by dsimp [g]; push_cast; ring
      rw [this]; ring
    · have : g 0 = -(Real.pi / (N : ℝ)) := by dsimp [g]; push_cast; ring
      rw [this, Real.sin_neg]; push_cast; ring
  convert hfull using 1
  unfold squareSlope
  rw [hsin]
  ring

/-- **Equation (24, curvature $C_N$)**: at $\varepsilon_u = 0$,
$\partial_{\varepsilon_u}^2 \bar{\nu}_\square = C_N$. -/
theorem hasDerivAt_deriv_squareCentroid_u (N : ℕ) (hN : 1 ≤ N) (ν_ref j ε_v : ℝ) :
    HasDerivAt (deriv (fun ε_u ↦ squareCentroid N ν_ref j ε_u ε_v))
      (squareCurvature N j) 0 := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let c : ℝ := 2 * j * Real.cos (Real.pi / (N : ℝ))
  let ω : ℝ := 2 * Real.pi / (N : ℝ)
  have hderiv_eq : deriv (fun ε_u ↦ squareCentroid N ν_ref j ε_u ε_v) =
      fun ε_u ↦ c * ω * Real.sin (ω * ε_u) := by
    ext ε_u
    have hω : HasDerivAt (fun x ↦ ω * x) ω ε_u := by
      simpa using (hasDerivAt_id ε_u).const_mul ω
    have hcos : HasDerivAt (fun x ↦ Real.cos (ω * x)) (-Real.sin (ω * ε_u) * ω) ε_u :=
      (Real.hasDerivAt_cos (ω * ε_u)).comp ε_u hω
    have hfull : HasDerivAt (fun x ↦ squareCentroid N ν_ref j x ε_v)
        (0 - c * (-Real.sin (ω * ε_u) * ω + 0)) ε_u := by
      convert (hasDerivAt_const ε_u (ν_ref + 4 * j)).sub
        ((hcos.add_const (Real.cos (2 * Real.pi * ε_v / (N : ℝ)))).const_mul c) using 1
      · ext x
        unfold squareCentroid
        rw [show 2 * Real.pi * x / (N : ℝ) = ω * x by dsimp [ω]; ring]
        dsimp [c, ω]
      · ring
    rw [hfull.deriv]
    ring
  rw [hderiv_eq]
  have hω0 : HasDerivAt (fun x ↦ ω * x) ω 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_mul ω
  have hsin0 : HasDerivAt (fun x ↦ Real.sin (ω * x)) (Real.cos (ω * 0) * ω) 0 :=
    (Real.hasDerivAt_sin (ω * 0)).comp 0 hω0
  convert hsin0.const_mul (c * ω) using 1
  unfold squareCurvature c ω
  simp only [mul_zero, Real.cos_zero]
  field_simp [hNne]
  ring

/-- Triangular ground frequency $\nu_\star^\triangle = \nu_{\mathrm{ref}} + 6j -
2j(2\cos(\alpha/3) + \cos(2\alpha/3))$ with $\alpha = 2\pi / N$. -/
noncomputable def triangularBaseFreq (N : ℕ) (ν_ref j : ℝ) : ℝ :=
  let α := 2 * Real.pi / N
  ν_ref + 6 * j - 2 * j * (2 * Real.cos (α / 3) + Real.cos (2 * α / 3))

lemma triangularBaseFreq_def (N : ℕ) (ν_ref j : ℝ) :
    triangularBaseFreq N ν_ref j = let α := 2 * Real.pi / N
      ν_ref + 6 * j - 2 * j * (2 * Real.cos (α / 3) + Real.cos (2 * α / 3)) := by
  unfold triangularBaseFreq; rfl

/-- Triangular shell gap $\Delta_N^\triangle = 2j(2\cos(\alpha/3) - \cos(2\alpha/3) -
\cos(4\alpha/3))$ with $\alpha = 2\pi / N$. -/
noncomputable def triangularShellGap (N : ℕ) (j : ℝ) : ℝ :=
  let α := 2 * Real.pi / N
  2 * j * (2 * Real.cos (α / 3) - Real.cos (2 * α / 3) - Real.cos (4 * α / 3))
lemma triangularShellGap_def (N : ℕ) (j : ℝ) :
    triangularShellGap N j = let α := 2 * Real.pi / N
      2 * j * (2 * Real.cos (α / 3) - Real.cos (2 * α / 3) - Real.cos (4 * α / 3)) := by
  unfold triangularShellGap; rfl

/-- Triangular $u$-scan linear slope $B_N = \frac{4\pi j}{N}[\sin(2\pi/(3N)) + \sin(4\pi/(3N))]$. -/
noncomputable def triangularSlope (N : ℕ) (j : ℝ) : ℝ :=
  4 * Real.pi * j / N * (Real.sin (2 * Real.pi / (3 * N)) + Real.sin (4 * Real.pi / (3 * N)))

/-- Exact triangular threefold centroid $\bar{\nu}_\triangle(\varepsilon_u)$ in a $u$-scan
through $(1/3, 2/3)$. -/
noncomputable def triangularCentroid (N : ℕ) (ν_ref j ε_u : ℝ) : ℝ :=
  let α := 2 * Real.pi / N
  ν_ref + 6 * j - (2 * j / 3) * (2 * Real.cos (α / 3) + Real.cos (2 * α / 3)) *
    (1 + 2 * Real.cos (α * ε_u))
lemma triangularCentroid_def (N : ℕ) (ν_ref j ε_u : ℝ) :
    triangularCentroid N ν_ref j ε_u = let α := 2 * Real.pi / N
      ν_ref + 6 * j - (2 * j / 3) * (2 * Real.cos (α / 3) + Real.cos (2 * α / 3)) *
        (1 + 2 * Real.cos (α * ε_u)) := by unfold triangularCentroid; rfl

/-- **Equation**: at $(u, v) = (1/3, 2/3)$, the three modes
$(0, 0)$, $(0, N - 1)$, and $(N - 1, N - 1)$ are exactly degenerate at $\nu_\star^\triangle$. -/
theorem triangular_threefold_degeneracy (N : ℕ) (hN : 2 ≤ N) (ν_ref j : ℝ) :
    let m0 : Fin N := ⟨0, by omega⟩
    let mLast : Fin N := ⟨N - 1, by omega⟩
    triangularDeviceFreq N ν_ref j (1 / 3) (2 / 3) m0 m0 = triangularBaseFreq N ν_ref j ∧
    triangularDeviceFreq N ν_ref j (1 / 3) (2 / 3) m0 mLast = triangularBaseFreq N ν_ref j ∧
    triangularDeviceFreq N ν_ref j (1 / 3) (2 / 3) mLast mLast = triangularBaseFreq N ν_ref j := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmLast : ((⟨N - 1, by omega⟩ : Fin N).val : ℝ) = (N : ℝ) - 1 := by
    have h1 : ((⟨N - 1, by omega⟩ : Fin N).val : ℝ) + 1 = (N : ℝ) := by
      exact_mod_cast (by omega : N - 1 + 1 = N)
    linarith
  dsimp only [triangularDeviceFreq, triangularBaseFreq]
  refine ⟨?_, ?_, ?_⟩
  · have h1 : 2 * Real.pi * ((0 : ℝ) + 1 / 3) / (N : ℝ) = (2 * Real.pi / (N : ℝ)) / 3 := by ring
    have h2 : 2 * Real.pi * ((0 : ℝ) + 2 / 3) / (N : ℝ) = 2 * (2 * Real.pi / (N : ℝ)) / 3 := by ring
    have h3 : (2 * Real.pi / (N : ℝ)) / 3 - 2 * (2 * Real.pi / (N : ℝ)) / 3 =
        -((2 * Real.pi / (N : ℝ)) / 3) := by ring
    rw [Nat.cast_zero, h1, h2, h3, Real.cos_neg]; ring
  · rw [Nat.cast_zero, hmLast]
    have h1 : 2 * Real.pi * ((0 : ℝ) + 1 / 3) / (N : ℝ) = (2 * Real.pi / (N : ℝ)) / 3 := by ring
    have h2 : 2 * Real.pi * ((N : ℝ) - 1 + 2 / 3) / (N : ℝ) =
        2 * Real.pi - (2 * Real.pi / (N : ℝ)) / 3 := by field_simp [hNne]; ring
    have h3 : (2 * Real.pi / (N : ℝ)) / 3 - (2 * Real.pi - (2 * Real.pi / (N : ℝ)) / 3) =
        2 * (2 * Real.pi / (N : ℝ)) / 3 - 2 * Real.pi := by ring
    rw [h1, h2, h3, Real.cos_two_pi_sub, Real.cos_sub_two_pi]; ring
  · rw [hmLast]
    have h1 : 2 * Real.pi * ((N : ℝ) - 1 + 1 / 3) / (N : ℝ) =
        2 * Real.pi - 2 * (2 * Real.pi / (N : ℝ)) / 3 := by field_simp [hNne]; ring
    have h2 : 2 * Real.pi * ((N : ℝ) - 1 + 2 / 3) / (N : ℝ) =
        2 * Real.pi - (2 * Real.pi / (N : ℝ)) / 3 := by field_simp [hNne]; ring
    have h3 : (2 * Real.pi - 2 * (2 * Real.pi / (N : ℝ)) / 3) -
        (2 * Real.pi - (2 * Real.pi / (N : ℝ)) / 3) = -((2 * Real.pi / (N : ℝ)) / 3) := by ring
    rw [h1, h2, h3, Real.cos_two_pi_sub, Real.cos_two_pi_sub, Real.cos_neg]; ring

/-- **Equation**: along the $u$-scan
$(1/3 + \varepsilon_u, 2/3)$, the three modes $(0, 0)$, $(0, N - 1)$, and $(N - 1, N - 1)$ have
exact first-order slopes $0$, $+B_N$, and $-B_N$ at $\varepsilon_u = 0$. -/
theorem hasDerivAt_triangular_u_branches (N : ℕ) (hN : 2 ≤ N) (ν_ref j : ℝ) :
    let m0 : Fin N := ⟨0, by omega⟩
    let mLast : Fin N := ⟨N - 1, by omega⟩
    HasDerivAt (fun ε_u ↦ triangularDeviceFreq N ν_ref j (1 / 3 + ε_u) (2 / 3) m0 m0) 0 0 ∧
    HasDerivAt (fun ε_u ↦ triangularDeviceFreq N ν_ref j (1 / 3 + ε_u) (2 / 3) m0 mLast)
      (triangularSlope N j) 0 ∧
    HasDerivAt (fun ε_u ↦ triangularDeviceFreq N ν_ref j (1 / 3 + ε_u) (2 / 3) mLast mLast)
      (-triangularSlope N j) 0 := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmLast : ((⟨N - 1, by omega⟩ : Fin N).val : ℝ) = (N : ℝ) - 1 := by
    have h1 : ((⟨N - 1, by omega⟩ : Fin N).val : ℝ) + 1 = (N : ℝ) := by
      exact_mod_cast (by omega : N - 1 + 1 = N)
    linarith
  let α : ℝ := 2 * Real.pi / (N : ℝ)
  have hlin : ∀ c : ℝ, HasDerivAt (fun ε_u : ℝ ↦ c + α * ε_u) α 0 := fun c ↦ by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul α).const_add c
  have hcos_lin : ∀ c : ℝ, HasDerivAt (fun ε_u : ℝ ↦ Real.cos (c + α * ε_u))
      (-Real.sin c * α) 0 := fun c ↦ by
    convert (Real.hasDerivAt_cos (c + α * 0)).comp 0 (hlin c) using 1
    · rfl
    · simp
  dsimp only [triangularDeviceFreq, triangularSlope]
  refine ⟨?_, ?_, ?_⟩
  · have hfn : (fun ε_u ↦ ν_ref + 6 * j - 2 * j *
        (Real.cos (2 * Real.pi * ((0 : ℕ) + (1 / 3 + ε_u)) / (N : ℝ)) +
          Real.cos (2 * Real.pi * ((0 : ℕ) + 2 / 3) / (N : ℝ)) +
          Real.cos (2 * Real.pi * ((0 : ℕ) + (1 / 3 + ε_u)) / (N : ℝ) -
            2 * Real.pi * ((0 : ℕ) + 2 / 3) / (N : ℝ)))) =
        fun ε_u ↦ ν_ref + 6 * j - 2 * j *
          (Real.cos (α / 3 + α * ε_u) + Real.cos (2 * α / 3) +
            Real.cos (-(α / 3) + α * ε_u)) := by
      ext ε_u; congr 2; dsimp [α]; ring_nf
    rw [hfn]
    have hd := (hasDerivAt_const (0 : ℝ) (ν_ref + 6 * j)).sub
      ((((hcos_lin (α / 3)).add_const (Real.cos (2 * α / 3))).add
        (hcos_lin (-(α / 3)))).const_mul (2 * j))
    convert hd using 1
    rw [Real.sin_neg]; ring
  · have hfn : (fun ε_u ↦ ν_ref + 6 * j - 2 * j *
        (Real.cos (2 * Real.pi * ((0 : ℕ) + (1 / 3 + ε_u)) / (N : ℝ)) +
          Real.cos (2 * Real.pi * ((⟨N - 1, by omega⟩ : Fin N).val + 2 / 3) / (N : ℝ)) +
          Real.cos (2 * Real.pi * ((0 : ℕ) + (1 / 3 + ε_u)) / (N : ℝ) -
            2 * Real.pi * ((⟨N - 1, by omega⟩ : Fin N).val + 2 / 3) / (N : ℝ)))) =
        fun ε_u ↦ ν_ref + 6 * j - 2 * j *
          (Real.cos (α / 3 + α * ε_u) + Real.cos (α / 3) +
            Real.cos (2 * α / 3 + α * ε_u)) := by
      ext ε_u
      rw [Nat.cast_zero, hmLast]
      have ha : 2 * Real.pi * (0 + (1 / 3 + ε_u)) / (N : ℝ) = α / 3 + α * ε_u := by dsimp [α]; ring
      have hb : 2 * Real.pi * ((N : ℝ) - 1 + 2 / 3) / (N : ℝ) = 2 * Real.pi - α / 3 := by
        dsimp [α]; field_simp [hNne]; ring
      have hc : (α / 3 + α * ε_u) - (2 * Real.pi - α / 3) =
          (2 * α / 3 + α * ε_u) - 2 * Real.pi := by ring
      rw [ha, hb, hc, Real.cos_two_pi_sub, Real.cos_sub_two_pi]
    rw [hfn]
    have hd := (hasDerivAt_const (0 : ℝ) (ν_ref + 6 * j)).sub
      ((((hcos_lin (α / 3)).add_const (Real.cos (α / 3))).add
        (hcos_lin (2 * α / 3))).const_mul (2 * j))
    convert hd using 1
    dsimp [α]
    have h1 : (2 * Real.pi / (N : ℝ)) / 3 = 2 * Real.pi / (3 * (N : ℝ)) := by ring
    have h2 : 2 * (2 * Real.pi / (N : ℝ)) / 3 = 4 * Real.pi / (3 * (N : ℝ)) := by ring
    rw [h1, h2]; ring
  · have hfn : (fun ε_u ↦ ν_ref + 6 * j - 2 * j *
        (Real.cos (2 * Real.pi * ((⟨N - 1, by omega⟩ : Fin N).val + (1 / 3 + ε_u)) / (N : ℝ)) +
          Real.cos (2 * Real.pi * ((⟨N - 1, by omega⟩ : Fin N).val + 2 / 3) / (N : ℝ)) +
          Real.cos (2 * Real.pi * ((⟨N - 1, by omega⟩ : Fin N).val + (1 / 3 + ε_u)) / (N : ℝ) -
            2 * Real.pi * ((⟨N - 1, by omega⟩ : Fin N).val + 2 / 3) / (N : ℝ)))) =
        fun ε_u ↦ ν_ref + 6 * j - 2 * j *
          (Real.cos (-(2 * α / 3) + α * ε_u) + Real.cos (α / 3) +
            Real.cos (-(α / 3) + α * ε_u)) := by
      ext ε_u
      rw [hmLast]
      have ha : 2 * Real.pi * ((N : ℝ) - 1 + (1 / 3 + ε_u)) / (N : ℝ) =
          (-(2 * α / 3) + α * ε_u) + 2 * Real.pi := by dsimp [α]; field_simp [hNne]; ring
      have hb : 2 * Real.pi * ((N : ℝ) - 1 + 2 / 3) / (N : ℝ) = 2 * Real.pi - α / 3 := by
        dsimp [α]; field_simp [hNne]; ring
      have hc : ((-(2 * α / 3) + α * ε_u) + 2 * Real.pi) - (2 * Real.pi - α / 3) =
          -(α / 3) + α * ε_u := by ring
      rw [ha, hb, hc, Real.cos_add_two_pi, Real.cos_two_pi_sub]
    rw [hfn]
    have hd := (hasDerivAt_const (0 : ℝ) (ν_ref + 6 * j)).sub
      ((((hcos_lin (-(2 * α / 3))).add_const (Real.cos (α / 3))).add
        (hcos_lin (-(α / 3)))).const_mul (2 * j))
    convert hd using 1
    rw [Real.sin_neg, Real.sin_neg]
    dsimp [α]
    have h1 : (2 * Real.pi / (N : ℝ)) / 3 = 2 * Real.pi / (3 * (N : ℝ)) := by ring
    have h2 : 2 * (2 * Real.pi / (N : ℝ)) / 3 = 4 * Real.pi / (3 * (N : ℝ)) := by ring
    rw [h1, h2]; ring

/-- Sum of two equal incoherent Lorentzian lines of FWHM $\Gamma$ and separation $\Delta$
(Sec. 7.2, line 639). -/
noncomputable def twoLorentzianSum (Γ Δ ω : ℝ) : ℝ :=
  ((ω - Δ / 2) ^ 2 + (Γ / 2) ^ 2)⁻¹ + ((ω + Δ / 2) ^ 2 + (Γ / 2) ^ 2)⁻¹

/-- Exact second derivative of the two-Lorentzian intensity profile at the midpoint $\omega = 0$. -/
theorem twoLorentzianSum_second_deriv_zero {Γ Δ : ℝ} (hΓ : 0 < Γ) :
    deriv (deriv (twoLorentzianSum Γ Δ)) 0 =
      (3 * Δ ^ 2 - Γ ^ 2) / ((Δ / 2) ^ 2 + (Γ / 2) ^ 2) ^ 3 := by
  have hb : 0 < (Γ / 2) ^ 2 := sq_pos_of_pos (half_pos hΓ)
  have hden : ∀ (c ω : ℝ), (ω + c) ^ 2 + (Γ / 2) ^ 2 ≠ 0 := fun c ω ↦ by
    have : 0 < (ω + c) ^ 2 + (Γ / 2) ^ 2 := by positivity
    exact this.ne'
  have hd1 : ∀ c : ℝ, deriv (fun ω : ℝ ↦ ((ω + c) ^ 2 + (Γ / 2) ^ 2)⁻¹) =
      fun ω ↦ -2 * (ω + c) * ((ω + c) ^ 2 + (Γ / 2) ^ 2)⁻¹ ^ 2 := by
    intro c
    ext ω
    have hinner : HasDerivAt (fun x : ℝ ↦ (x + c) ^ 2 + (Γ / 2) ^ 2) (2 * (ω + c)) ω := by
      simpa using (((hasDerivAt_id ω).add_const c).pow 2).add_const ((Γ / 2) ^ 2)
    convert (hinner.inv (hden c ω)).deriv using 1
    rw [div_eq_mul_inv, inv_pow]; ring
  have hd2 : ∀ c : ℝ,
      HasDerivAt (fun ω : ℝ ↦ -2 * (ω + c) * ((ω + c) ^ 2 + (Γ / 2) ^ 2)⁻¹ ^ 2)
        ((6 * c ^ 2 - 2 * (Γ / 2) ^ 2) / (c ^ 2 + (Γ / 2) ^ 2) ^ 3) 0 := by
    intro c
    have hlin : HasDerivAt (fun x : ℝ ↦ -2 * (x + c)) (-2) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).add_const c).const_mul (-2)
    have hinner : HasDerivAt (fun x : ℝ ↦ (x + c) ^ 2 + (Γ / 2) ^ 2) (2 * c) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).add_const c).pow 2).add_const ((Γ / 2) ^ 2)
    have hinv2 : HasDerivAt (fun x : ℝ ↦ ((x + c) ^ 2 + (Γ / 2) ^ 2)⁻¹ ^ 2)
        (2 * (c ^ 2 + (Γ / 2) ^ 2)⁻¹ * (-(2 * c) / ((c ^ 2 + (Γ / 2) ^ 2) ^ 2))) 0 := by
      convert (hinner.inv (hden c 0)).pow 2 using 1
      simp only [Pi.inv_apply, zero_add]; norm_num
    convert hlin.mul hinv2 using 1
    simp only [zero_add]
    have hc : c ^ 2 + (Γ / 2) ^ 2 ≠ 0 := by simpa using hden c 0
    field_simp [hc]; ring
  have h1_eq : deriv (twoLorentzianSum Γ Δ) =
      (fun ω ↦ -2 * (ω + (-Δ / 2)) * ((ω + (-Δ / 2)) ^ 2 + (Γ / 2) ^ 2)⁻¹ ^ 2) +
        (fun ω ↦ -2 * (ω + Δ / 2) * ((ω + Δ / 2) ^ 2 + (Γ / 2) ^ 2)⁻¹ ^ 2) := by
    ext ω
    have hsum_fn :
        (fun x : ℝ ↦ ((x - Δ / 2) ^ 2 + (Γ / 2) ^ 2)⁻¹ + ((x + Δ / 2) ^ 2 + (Γ / 2) ^ 2)⁻¹) =
          (fun x : ℝ ↦ ((x + (-Δ / 2)) ^ 2 + (Γ / 2) ^ 2)⁻¹) +
            (fun x : ℝ ↦ ((x + Δ / 2) ^ 2 + (Γ / 2) ^ 2)⁻¹) := by
      ext x; simp only [Pi.add_apply]; ring_nf
    have hd_a : DifferentiableAt ℝ (fun x : ℝ ↦ ((x + (-Δ / 2)) ^ 2 + (Γ / 2) ^ 2)⁻¹) ω := by
      refine (((differentiableAt_id.add_const (-Δ / 2)).pow 2).add_const _).inv (hden _ ω)
    have hd_b : DifferentiableAt ℝ (fun x : ℝ ↦ ((x + Δ / 2) ^ 2 + (Γ / 2) ^ 2)⁻¹) ω := by
      refine (((differentiableAt_id.add_const (Δ / 2)).pow 2).add_const _).inv (hden _ ω)
    unfold twoLorentzianSum
    rw [hsum_fn, deriv_add hd_a hd_b, hd1 (-Δ / 2), hd1 (Δ / 2)]
    rfl
  rw [h1_eq, ((hd2 (-Δ / 2)).add (hd2 (Δ / 2))).deriv]
  have hc : (Δ / 2) ^ 2 + (Γ / 2) ^ 2 ≠ 0 := by simpa using hden (Δ / 2) 0
  have hneg : (-Δ / 2) ^ 2 + (Γ / 2) ^ 2 = (Δ / 2) ^ 2 + (Γ / 2) ^ 2 := by ring
  rw [hneg]
  field_simp [hc]
  ring

/-- **Lorentzian two-line merging threshold (Sec. 7.2, line 639)**: for $\Gamma > 0$
and $\Delta > 0$, the midpoint $\omega = 0$ is a strict local minimum ($I''(0) > 0$) if and only
if $\Gamma < \sqrt{3}\,\Delta$. -/
theorem twoLorentzianSum_merging_threshold {Γ Δ : ℝ} (hΓ : 0 < Γ) (hΔ : 0 < Δ) :
    0 < deriv (deriv (twoLorentzianSum Γ Δ)) 0 ↔ Γ < Real.sqrt 3 * Δ := by
  rw [twoLorentzianSum_second_deriv_zero hΓ]
  have hden : 0 < ((Δ / 2) ^ 2 + (Γ / 2) ^ 2) ^ 3 := by positivity
  rw [div_pos_iff_of_pos_right hden, sub_pos]
  constructor
  · intro hlt
    have hsq : Γ ^ 2 < (Real.sqrt 3 * Δ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      linarith
    by_contra! hge
    have : (Real.sqrt 3 * Δ) ^ 2 ≤ Γ ^ 2 := by nlinarith [show 0 ≤ Real.sqrt 3 * Δ by positivity]
    linarith
  · intro hlt
    have hsq : Γ ^ 2 < (Real.sqrt 3 * Δ) ^ 2 := by nlinarith
    rw [mul_pow, Real.sq_sqrt (by norm_num)] at hsq
    linarith

/-! ### Section 7 & Appendix B: Exact $N = 8, j = 16$ GHz Numerical Verifications -/

private lemma cos_small_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    1 - t ^ 2 / 2 ≤ Real.cos t ∧ Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 := by
  have hs_ub : Real.sin (t / 2) ≤ t / 2 := by
    rcases eq_or_lt_of_le ht0 with rfl | hpos
    · simp
    · exact (Real.sin_lt (half_pos hpos)).le
  have hs_lb : t / 2 - (t / 2) ^ 3 / 6 ≤ Real.sin (t / 2) := by
    rcases eq_or_lt_of_le ht0 with rfl | hpos
    · simp
    · exact (Real.sin_gt_sub_cube (half_pos hpos)).le
  have hhalf_sq : (t / 2) ^ 2 ≤ 1 := by nlinarith
  have hhalf_nonneg : 0 ≤ t / 2 - (t / 2) ^ 3 / 6 := by nlinarith
  have hcos : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
    have h2 := Real.cos_two_mul (t / 2)
    have hsc := Real.sin_sq_add_cos_sq (t / 2)
    rw [show 2 * (t / 2) = t by ring] at h2
    linarith
  rw [hcos]
  refine ⟨?_, ?_⟩
  · nlinarith
  · have hsq : (t / 2 - (t / 2) ^ 3 / 6) ^ 2 ≤ Real.sin (t / 2) ^ 2 := by nlinarith
    have hpoly : t ^ 2 / 4 - t ^ 4 / 48 ≤ (t / 2 - (t / 2) ^ 3 / 6) ^ 2 := by
      nlinarith [sq_nonneg t]
    linarith

private lemma sin_small_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t - t ^ 3 / 6 ≤ Real.sin t ∧ Real.sin t ≤ t := by
  rcases eq_or_lt_of_le ht0 with rfl | hpos
  · simp
  · exact ⟨(Real.sin_gt_sub_cube hpos).le, (Real.sin_lt hpos).le⟩

private lemma cos_sin_double_bounds {y c_lo c_hi s_lo s_hi : ℝ}
    (hc_lo : 0 ≤ c_lo) (hs_lo : 0 ≤ s_lo)
    (hc : c_lo ≤ Real.cos y ∧ Real.cos y ≤ c_hi)
    (hs : s_lo ≤ Real.sin y ∧ Real.sin y ≤ s_hi) :
    (2 * c_lo ^ 2 - 1 ≤ Real.cos (2 * y) ∧ Real.cos (2 * y) ≤ 2 * c_hi ^ 2 - 1) ∧
      (2 * s_lo * c_lo ≤ Real.sin (2 * y) ∧ Real.sin (2 * y) ≤ 2 * s_hi * c_hi) := by
  rw [Real.cos_two_mul, Real.sin_two_mul]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith

private def iterDoubleCos : ℕ → ℝ → ℝ
  | 0, c => c
  | n + 1, c => iterDoubleCos n (2 * c ^ 2 - 1)

private def iterDoubleSin : ℕ → ℝ → ℝ → ℝ
  | 0, _, s => s
  | n + 1, c, s => iterDoubleSin n (2 * c ^ 2 - 1) (2 * s * c)

private def iterDoubleCosQ : ℕ → ℚ → ℚ
  | 0, c => c
  | n + 1, c => iterDoubleCosQ n (2 * c ^ 2 - 1)

private def iterDoubleSinQ : ℕ → ℚ → ℚ → ℚ
  | 0, _, s => s
  | n + 1, c, s => iterDoubleSinQ n (2 * c ^ 2 - 1) (2 * s * c)

private lemma cast_iterDoubleCosQ (n : ℕ) (c : ℚ) :
    ((iterDoubleCosQ n c : ℚ) : ℝ) = iterDoubleCos n (c : ℝ) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    simp only [iterDoubleCosQ, iterDoubleCos, ih, Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat,
      Rat.cast_pow, Rat.cast_one]

private lemma cast_iterDoubleSinQ (n : ℕ) (c s : ℚ) :
    ((iterDoubleSinQ n c s : ℚ) : ℝ) = iterDoubleSin n (c : ℝ) (s : ℝ) := by
  induction n generalizing c s with
  | zero => rfl
  | succ n ih =>
    simp only [iterDoubleSinQ, iterDoubleSin, ih, Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat,
      Rat.cast_pow, Rat.cast_one]

private lemma iterDouble_cos_sin_bounds :
    ∀ (n : ℕ) {y c_lo c_hi s_lo s_hi : ℝ},
      (∀ k < n, (0 : ℝ) ≤ iterDoubleCos k c_lo) →
      0 ≤ s_lo →
      c_lo ≤ Real.cos y ∧ Real.cos y ≤ c_hi →
      s_lo ≤ Real.sin y ∧ Real.sin y ≤ s_hi →
      (iterDoubleCos n c_lo ≤ Real.cos ((2 : ℝ) ^ n * y) ∧
        Real.cos ((2 : ℝ) ^ n * y) ≤ iterDoubleCos n c_hi) ∧
      (iterDoubleSin n c_lo s_lo ≤ Real.sin ((2 : ℝ) ^ n * y) ∧
        Real.sin ((2 : ℝ) ^ n * y) ≤ iterDoubleSin n c_hi s_hi)
  | 0, y, c_lo, c_hi, s_lo, s_hi, _, _, hc, hs => by
    simpa [iterDoubleCos, iterDoubleSin] using ⟨hc, hs⟩
  | n + 1, y, c_lo, c_hi, s_lo, s_hi, hc_inv, hs_lo, hc, hs => by
    have hc_lo_nonneg : 0 ≤ c_lo := by
      simpa [iterDoubleCos] using hc_inv 0 (Nat.zero_lt_succ n)
    obtain ⟨hc2, hs2⟩ := cos_sin_double_bounds hc_lo_nonneg hs_lo hc hs
    have hc_inv' : ∀ k < n, (0 : ℝ) ≤ iterDoubleCos k (2 * c_lo ^ 2 - 1) := fun k hk ↦ by
      simpa [iterDoubleCos] using hc_inv (k + 1) (Nat.succ_lt_succ hk)
    have hs_lo' : 0 ≤ 2 * s_lo * c_lo := by positivity
    rw [show (2 : ℝ) ^ (n + 1) * y = (2 : ℝ) ^ n * (2 * y) by rw [pow_succ]; ring]
    exact iterDouble_cos_sin_bounds n hc_inv' hs_lo' hc2 hs2

private lemma cos_sin_bounds_of_rat {x : ℝ} {x_lo x_hi : ℚ}
    (hx_lo : (x_lo : ℝ) ≤ x) (hx_hi : x ≤ (x_hi : ℝ))
    (hlo : 0 ≤ x_lo := by norm_num) (hhi : x_hi ≤ 2 := by norm_num)
    (hs0_pos : 0 ≤ x_lo / 16 - (x_hi / 16) ^ 3 / 6 := by norm_num) :
    ((iterDoubleCosQ 4 (1 - (x_hi / 16) ^ 2 / 2) : ℚ) : ℝ) ≤ Real.cos x ∧
      Real.cos x ≤
        ((iterDoubleCosQ 4 (1 - (x_lo / 16) ^ 2 / 2 + (x_hi / 16) ^ 4 / 24) : ℚ) : ℝ) ∧
    ((iterDoubleSinQ 4 (1 - (x_hi / 16) ^ 2 / 2) (x_lo / 16 - (x_hi / 16) ^ 3 / 6) : ℚ) : ℝ) ≤
      Real.sin x ∧
      Real.sin x ≤
        ((iterDoubleSinQ 4 (1 - (x_lo / 16) ^ 2 / 2 + (x_hi / 16) ^ 4 / 24) (x_hi / 16) : ℚ) :
          ℝ) := by
  have hxlo_r : (0 : ℝ) ≤ (x_lo : ℝ) := by exact_mod_cast hlo
  have hxhi_r : (x_hi : ℝ) ≤ 2 := by exact_mod_cast hhi
  have hx0 : 0 ≤ x := hxlo_r.trans hx_lo
  have hxhi0 : 0 ≤ (x_hi : ℝ) := hx0.trans hx_hi
  have ht0 : 0 ≤ x / 16 := by linarith
  have ht1 : x / 16 ≤ 1 := by linarith
  obtain ⟨hca, hcb⟩ := cos_small_bounds ht0 ht1
  obtain ⟨hsa, hsb⟩ := sin_small_bounds ht0 ht1
  have hsq_lo : ((x_lo : ℝ) / 16) ^ 2 ≤ (x / 16) ^ 2 := by nlinarith
  have hsq_hi : (x / 16) ^ 2 ≤ ((x_hi : ℝ) / 16) ^ 2 := by nlinarith
  have hcube_hi : (x / 16) ^ 3 ≤ ((x_hi : ℝ) / 16) ^ 3 := pow_le_pow_left₀ ht0 (by linarith) 3
  have hpow4_hi : (x / 16) ^ 4 ≤ ((x_hi : ℝ) / 16) ^ 4 := pow_le_pow_left₀ ht0 (by linarith) 4
  set c0_loQ : ℚ := 1 - (x_hi / 16) ^ 2 / 2
  set c0_hiQ : ℚ := 1 - (x_lo / 16) ^ 2 / 2 + (x_hi / 16) ^ 4 / 24
  set s0_loQ : ℚ := x_lo / 16 - (x_hi / 16) ^ 3 / 6
  set s0_hiQ : ℚ := x_hi / 16
  have hc0_lo_eq : (c0_loQ : ℝ) = 1 - ((x_hi : ℝ) / 16) ^ 2 / 2 := by
    dsimp only [c0_loQ]; push_cast; ring
  have hc0_hi_eq :
      (c0_hiQ : ℝ) = 1 - ((x_lo : ℝ) / 16) ^ 2 / 2 + ((x_hi : ℝ) / 16) ^ 4 / 24 := by
    dsimp only [c0_hiQ]; push_cast; ring
  have hs0_lo_eq : (s0_loQ : ℝ) = (x_lo : ℝ) / 16 - ((x_hi : ℝ) / 16) ^ 3 / 6 := by
    dsimp only [s0_loQ]; push_cast; ring
  have hs0_hi_eq : (s0_hiQ : ℝ) = (x_hi : ℝ) / 16 := by dsimp only [s0_hiQ]; push_cast; ring
  have hc0 : (c0_loQ : ℝ) ≤ Real.cos (x / 16) ∧ Real.cos (x / 16) ≤ (c0_hiQ : ℝ) :=
    ⟨by rw [hc0_lo_eq]; linarith, by rw [hc0_hi_eq]; linarith⟩
  have hs0 : (s0_loQ : ℝ) ≤ Real.sin (x / 16) ∧ Real.sin (x / 16) ≤ (s0_hiQ : ℝ) :=
    ⟨by rw [hs0_lo_eq]; linarith, by rw [hs0_hi_eq]; linarith⟩
  have hc0_99 : (99 / 100 : ℝ) ≤ (c0_loQ : ℝ) := by rw [hc0_lo_eq]; nlinarith
  have hs0_r : (0 : ℝ) ≤ (s0_loQ : ℝ) := by exact_mod_cast hs0_pos
  have hx_eq : (2 : ℝ) ^ 4 * (x / 16) = x := by ring
  rw [cast_iterDoubleCosQ, cast_iterDoubleCosQ, cast_iterDoubleSinQ, cast_iterDoubleSinQ, ← hx_eq]
  generalize (c0_loQ : ℝ) = c0 at hc0_99 hc0 ⊢
  have hc1_96 : (96 / 100 : ℝ) ≤ 2 * c0 ^ 2 - 1 := by nlinarith
  have hc2_84 : (84 / 100 : ℝ) ≤ 2 * (2 * c0 ^ 2 - 1) ^ 2 - 1 := by nlinarith
  have hc3_41 : (41 / 100 : ℝ) ≤ 2 * (2 * (2 * c0 ^ 2 - 1) ^ 2 - 1) ^ 2 - 1 := by nlinarith
  have hc_inv : ∀ k < 4, (0 : ℝ) ≤ iterDoubleCos k c0 := by
    intro k hk
    interval_cases k <;> simp only [iterDoubleCos] <;> linarith
  obtain ⟨⟨hc4a, hc4b⟩, ⟨hs4a, hs4b⟩⟩ := iterDouble_cos_sin_bounds 4 hc_inv hs0_r hc0 hs0
  exact ⟨hc4a, hc4b, hs4a, hs4b⟩

private lemma sqrt3_bounds : (17320508 / 10000000 : ℝ) < Real.sqrt 3 ∧
    Real.sqrt 3 < 17320509 / 10000000 := by
  refine ⟨?_, ?_⟩
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 17320508 / 10000000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 17320509 / 10000000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma pi_bounds_5 :
    (314159 / 100000 : ℝ) < Real.pi ∧ Real.pi < 314160 / 100000 :=
  ⟨by linarith [Real.pi_gt_d6], by linarith [Real.pi_lt_d6]⟩

private lemma cos_bound_of_rat (x : ℝ) (x_lo x_hi y_lo y_hi : ℚ)
    (hx_lo : (x_lo : ℝ) ≤ x) (hx_hi : x ≤ (x_hi : ℝ))
    (hlo : 0 ≤ x_lo := by norm_num) (hhi : x_hi ≤ 2 := by norm_num)
    (hs0 : 0 ≤ x_lo / 16 - (x_hi / 16) ^ 3 / 6 := by norm_num)
    (hy_lo : y_lo ≤ iterDoubleCosQ 4 (1 - (x_hi / 16) ^ 2 / 2) := by
      norm_num [iterDoubleCosQ])
    (hy_hi :
      iterDoubleCosQ 4 (1 - (x_lo / 16) ^ 2 / 2 + (x_hi / 16) ^ 4 / 24) ≤ y_hi := by
        norm_num [iterDoubleCosQ]) :
    (y_lo : ℝ) ≤ Real.cos x ∧ Real.cos x ≤ (y_hi : ℝ) := by
  obtain ⟨h1, h2, _, _⟩ := cos_sin_bounds_of_rat hx_lo hx_hi hlo hhi hs0
  exact ⟨(Rat.cast_le.mpr hy_lo).trans h1, h2.trans (Rat.cast_le.mpr hy_hi)⟩

private lemma sin_bound_of_rat (x : ℝ) (x_lo x_hi y_lo y_hi : ℚ)
    (hx_lo : (x_lo : ℝ) ≤ x) (hx_hi : x ≤ (x_hi : ℝ))
    (hlo : 0 ≤ x_lo := by norm_num) (hhi : x_hi ≤ 2 := by norm_num)
    (hs0 : 0 ≤ x_lo / 16 - (x_hi / 16) ^ 3 / 6 := by norm_num)
    (hy_lo :
      y_lo ≤ iterDoubleSinQ 4 (1 - (x_hi / 16) ^ 2 / 2) (x_lo / 16 - (x_hi / 16) ^ 3 / 6) := by
        norm_num [iterDoubleSinQ])
    (hy_hi :
      iterDoubleSinQ 4 (1 - (x_lo / 16) ^ 2 / 2 + (x_hi / 16) ^ 4 / 24) (x_hi / 16) ≤ y_hi := by
        norm_num [iterDoubleSinQ]) :
    (y_lo : ℝ) ≤ Real.sin x ∧ Real.sin x ≤ (y_hi : ℝ) := by
  obtain ⟨_, _, h1, h2⟩ := cos_sin_bounds_of_rat hx_lo hx_hi hlo hhi hs0
  exact ⟨(Rat.cast_le.mpr hy_lo).trans h1, h2.trans (Rat.cast_le.mpr hy_hi)⟩

private lemma cos_bound_of_rat_half (x : ℝ) {y_lo y_hi : ℚ}
    (hc : (y_lo : ℝ) ≤ Real.cos (x / 2) ∧ Real.cos (x / 2) ≤ (y_hi : ℝ))
    (hy0 : (0 : ℝ) ≤ (y_lo : ℝ) := by norm_num) :
    2 * (y_lo : ℝ) ^ 2 - 1 ≤ Real.cos x ∧ Real.cos x ≤ 2 * (y_hi : ℝ) ^ 2 - 1 := by
  rw [show x = 2 * (x / 2) by ring, Real.cos_two_mul]
  exact ⟨by nlinarith, by nlinarith⟩

/-- **Table 3 & Appendix B (square ground and gap)**: for $N = 8$,
$j = 16$ GHz, $\nu_\star^\square - \nu_{\mathrm{ref}} \in (4.871, 4.873)$ and
$\Delta_8^\square \in (17.317, 17.319)$. -/
theorem square_N8_ground_and_gap_bounds :
    squareLowestFreq 8 0 16 (1 / 2) (1 / 2) ∈ Set.Ioo (4871 / 1000) (4873 / 1000) ∧
    squareShellGap 8 16 ∈ Set.Ioo (17317 / 1000) (17319 / 1000) := by
  obtain ⟨hpi_lo, hpi_hi⟩ := pi_bounds_5
  have hc1 := cos_bound_of_rat (Real.pi / 8) (314159 / 800000) (314160 / 800000)
    (92387 / 100000) (92388 / 100000) (by linarith) (by linarith)
  have hs1 := sin_bound_of_rat (Real.pi / 8) (314159 / 800000) (314160 / 800000)
    (38268 / 100000) (38273 / 100000) (by linarith) (by linarith)
  have hc3 := cos_bound_of_rat (3 * Real.pi / 8) (3 * 314159 / 800000) (3 * 314160 / 800000)
    (38243 / 100000) (38269 / 100000) (by linarith) (by linarith)
  have hc3_eq : Real.cos (3 * Real.pi / 8) = Real.sin (Real.pi / 8) := by
    rw [show 3 * Real.pi / 8 = Real.pi / 2 - Real.pi / 8 by ring, Real.cos_pi_div_two_sub]
  rw [squareLowestFreq_half_half 8 (by decide) 0 16 (by norm_num)]
  unfold squareShellGap
  simp only [Set.mem_Ioo]
  norm_num only
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, ?_⟩⟩
  rw [hc3_eq]; linarith

/-- **Table 3 & Section 7.2 ($\varepsilon_u = 0.10$ doublet &
merging)**: for $N = 8, j = 16$ GHz at $\varepsilon_u = 0.10, \varepsilon_v = 0$, the two square
lines lie in $(4.001, 4.003)$ and $(5.923, 5.925)$ GHz, their separation lies in $(1.921, 1.923)$
GHz, and the two-Lorentzian merging threshold $\sqrt{3}\,\Delta$ lies in $(3.328, 3.331)$ GHz. -/
theorem square_N8_eps010_lines_and_merging_bounds :
    let ν_lo := squareBranchFreq 8 0 16 (1 / 10) 0 (-1) 1
    let ν_hi := squareBranchFreq 8 0 16 (1 / 10) 0 1 1
    ν_lo ∈ Set.Ioo (4001 / 1000) (4003 / 1000) ∧
    ν_hi ∈ Set.Ioo (5923 / 1000) (5925 / 1000) ∧
    (ν_hi - ν_lo) ∈ Set.Ioo (1921 / 1000) (1923 / 1000) ∧
    (Real.sqrt 3 * (ν_hi - ν_lo)) ∈ Set.Ioo (3328 / 1000) (3331 / 1000) := by
  obtain ⟨hpi_lo, hpi_hi⟩ := pi_bounds_5
  have hc1 := cos_bound_of_rat (Real.pi / 8) (314159 / 800000) (314160 / 800000)
    (92387 / 100000) (92388 / 100000) (by linarith) (by linarith)
  have hc_plus := cos_bound_of_rat (2 * Real.pi * (3 / 5 : ℝ) / 8) (3 * 314159 / 2000000)
    (3 * 314160 / 2000000) (890998 / 1000000) (891007 / 1000000) (by linarith) (by linarith)
  have hc_minus := cos_bound_of_rat (2 * Real.pi * (2 / 5 : ℝ) / 8) (314159 / 1000000)
    (314160 / 1000000) (951054 / 1000000) (951058 / 1000000) (by linarith) (by linarith)
  have hneg_arg : 2 * Real.pi * -(2 / 5 : ℝ) / 8 = -(2 * Real.pi * (2 / 5 : ℝ) / 8) := by ring
  have hhalf_arg : 2 * Real.pi * (1 / 2 : ℝ) / 8 = Real.pi / 8 := by ring
  dsimp only [squareBranchFreq, Set.mem_Ioo]
  norm_num only
  rw [hneg_arg, hhalf_arg, Real.cos_neg]
  obtain ⟨hs3_lo, hs3_hi⟩ := sqrt3_bounds
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩, ⟨?_, ?_⟩⟩ <;> nlinarith

/-- **Section 7.2 & Appendix B (square slope $A_8$, curvature $C_8$, and centroid shift)**:
$A_8 \in (9.617, 9.619)$, $C_8 \in (18.236, 18.238)$, and the centroid shift at
$\varepsilon_u = 0.10$ lies in $(0.0910, 0.0913)$ GHz. -/
theorem square_N8_slope_curvature_centroid_bounds :
    squareSlope 8 16 ∈ Set.Ioo (9617 / 1000) (9619 / 1000) ∧
    squareCurvature 8 16 ∈ Set.Ioo (18236 / 1000) (18238 / 1000) ∧
    (squareCentroid 8 0 16 (1 / 10) 0 - squareLowestFreq 8 0 16 (1 / 2) (1 / 2)) ∈
      Set.Ioo (910 / 10000) (913 / 10000) := by
  obtain ⟨hpi_lo, hpi_hi⟩ := pi_bounds_5
  have hs1 := sin_bound_of_rat (Real.pi / 8) (314159 / 800000) (314160 / 800000)
    (38268 / 100000) (382724 / 1000000) (by linarith) (by linarith)
  have hc1 := cos_bound_of_rat (Real.pi / 8) (314159 / 800000) (314160 / 800000)
    (92387 / 100000) (92388 / 100000) (by linarith) (by linarith)
  have hc40 := cos_bound_of_rat (2 * Real.pi * (1 / 10 : ℝ) / 8) (314159 / 4000000)
    (314160 / 4000000) (996916 / 1000000) (996918 / 1000000) (by linarith) (by linarith)
  have hzero_arg : 2 * Real.pi * 0 / 8 = 0 := by ring
  rw [squareLowestFreq_half_half 8 (by decide) 0 16 (by norm_num)]
  unfold squareSlope squareCurvature squareCentroid
  simp only [Set.mem_Ioo]
  norm_num only
  rw [hzero_arg, Real.cos_zero]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith

/-- **Section 7.2 & Appendix B (large generic detuning $(0.25, 0.125)$)**: the four square lines
at $(\varepsilon_u, \varepsilon_v) = (0.25, 0.125)$ lie in $(1.992, 1.994)$, $(4.392, 4.394)$,
$(6.770, 6.772)$, and $(9.170, 9.172)$ GHz. -/
theorem square_N8_large_detuning_lines_bounds :
    squareBranchFreq 8 0 16 (1 / 4) (1 / 8) (-1) (-1) ∈ Set.Ioo (1992 / 1000) (1994 / 1000) ∧
    squareBranchFreq 8 0 16 (1 / 4) (1 / 8) (-1) 1 ∈ Set.Ioo (4392 / 1000) (4394 / 1000) ∧
    squareBranchFreq 8 0 16 (1 / 4) (1 / 8) 1 (-1) ∈ Set.Ioo (6770 / 1000) (6772 / 1000) ∧
    squareBranchFreq 8 0 16 (1 / 4) (1 / 8) 1 1 ∈ Set.Ioo (9170 / 1000) (9172 / 1000) := by
  obtain ⟨hpi_lo, hpi_hi⟩ := pi_bounds_5
  have hc3_16 := cos_bound_of_rat_half (2 * Real.pi * (3 / 4 : ℝ) / 8)
    (cos_bound_of_rat ((2 * Real.pi * (3 / 4 : ℝ) / 8) / 2) (3 * 314159 / 3200000)
      (3 * 314160 / 3200000) (956938 / 1000000) (956941 / 1000000) (by linarith) (by linarith))
  have hc1_16 := cos_bound_of_rat (2 * Real.pi * (1 / 4 : ℝ) / 8) (314159 / 1600000)
    (314160 / 1600000) (98078 / 100000) (98079 / 100000) (by linarith) (by linarith)
  have hc5_32 := cos_bound_of_rat_half (2 * Real.pi * (5 / 8 : ℝ) / 8)
    (cos_bound_of_rat ((2 * Real.pi * (5 / 8 : ℝ) / 8) / 2) (5 * 314159 / 6400000)
      (5 * 314160 / 6400000) (970030 / 1000000) (970032 / 1000000) (by linarith) (by linarith))
  have hc3_32 := cos_bound_of_rat (2 * Real.pi * (3 / 8 : ℝ) / 8) (3 * 314159 / 3200000)
    (3 * 314160 / 3200000) (95693 / 100000) (95695 / 100000) (by linarith) (by linarith)
  have hneg1 : 2 * Real.pi * -(1 / 4 : ℝ) / 8 = -(2 * Real.pi * (1 / 4 : ℝ) / 8) := by ring
  have hneg3 : 2 * Real.pi * -(3 / 8 : ℝ) / 8 = -(2 * Real.pi * (3 / 8 : ℝ) / 8) := by ring
  dsimp only [squareBranchFreq, Set.mem_Ioo]
  norm_num only
  rw [hneg1, hneg3, Real.cos_neg, Real.cos_neg]
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- **Table 3 & Appendix B (triangular device)**: for $N = 8$,
$j = 16$ GHz at $(1/3, 2/3)$, $\nu_\star^\triangle - \nu_{\mathrm{ref}} \in (6.467, 6.469)$,
$\Delta_8^\triangle \in (18.105, 18.107)$, the three lines at $\varepsilon_u = 0.10$ lie in
$(4.742, 4.744)$, $(6.658, 6.660)$, and $(8.553, 8.555)$ GHz, the slope $B_8 \in (19.070, 19.072)$,
and the centroid shift at $\varepsilon_u = 0.10$ lies in $(0.1839, 0.1841)$ GHz. -/
theorem triangular_N8_ground_gap_lines_slope_centroid_bounds :
    triangularBaseFreq 8 0 16 ∈ Set.Ioo (6467 / 1000) (6469 / 1000) ∧
    triangularShellGap 8 16 ∈ Set.Ioo (18105 / 1000) (18107 / 1000) ∧
    triangularDeviceFreq 8 0 16 (1 / 3 + 1 / 10) (2 / 3) 7 7 ∈
      Set.Ioo (4742 / 1000) (4744 / 1000) ∧
    triangularDeviceFreq 8 0 16 (1 / 3 + 1 / 10) (2 / 3) 0 0 ∈
      Set.Ioo (6658 / 1000) (6660 / 1000) ∧
    triangularDeviceFreq 8 0 16 (1 / 3 + 1 / 10) (2 / 3) 0 7 ∈
      Set.Ioo (8553 / 1000) (8555 / 1000) ∧
    triangularSlope 8 16 ∈ Set.Ioo (19070 / 1000) (19072 / 1000) ∧
    (triangularCentroid 8 0 16 (1 / 10) - triangularBaseFreq 8 0 16) ∈
      Set.Ioo (1839 / 10000) (1841 / 10000) := by
  obtain ⟨hpi_lo, hpi_hi⟩ := pi_bounds_5
  have hc_pi12 := cos_bound_of_rat (Real.pi / 12) (314159 / 1200000) (314160 / 1200000)
    (965924 / 1000000) (96593 / 100000) (by linarith) (by linarith)
  have hs_pi12 := sin_bound_of_rat (Real.pi / 12) (314159 / 1200000) (314160 / 1200000)
    (25881 / 100000) (25884 / 100000) (by linarith) (by linarith)
  have hc_13_120 := cos_bound_of_rat (13 * Real.pi / 120) (13 * 314159 / 12000000)
    (13 * 314160 / 12000000) (942639 / 1000000) (94265 / 100000) (by linarith) (by linarith)
  have hc_7_120 := cos_bound_of_rat (7 * Real.pi / 120) (7 * 314159 / 12000000)
    (7 * 314160 / 12000000) (98325 / 100000) (98326 / 100000) (by linarith) (by linarith)
  have hc_23_120 := cos_bound_of_rat (23 * Real.pi / 120) (23 * 314159 / 12000000)
    (23 * 314160 / 12000000) (824105 / 1000000) (82413 / 100000) (by linarith) (by linarith)
  have hc_17_120 := cos_bound_of_rat (17 * Real.pi / 120) (17 * 314159 / 12000000)
    (17 * 314160 / 12000000) (902578 / 1000000) (90259 / 100000) (by linarith) (by linarith)
  have hc40 := cos_bound_of_rat (Real.pi / 40) (314159 / 4000000) (314160 / 4000000)
    (996916 / 1000000) (996918 / 1000000) (by linarith) (by linarith)
  have hpi6 : Real.cos (Real.pi / 6) = Real.sqrt 3 / 2 := Real.cos_pi_div_six
  have hpi3 : Real.cos (Real.pi / 3) = 1 / 2 := Real.cos_pi_div_three
  have hsin_pi6 : Real.sin (Real.pi / 6) = 1 / 2 := Real.sin_pi_div_six
  have h0 : ((0 : Fin 8).val : ℝ) = 0 := by norm_num
  have h7 : ((7 : Fin 8).val : ℝ) = 7 := by norm_num
  obtain ⟨hs3_lo, hs3_hi⟩ := sqrt3_bounds
  dsimp only [triangularBaseFreq, triangularShellGap, triangularDeviceFreq, triangularSlope,
    triangularCentroid, Set.mem_Ioo]
  rw [h0, h7]
  norm_num only
  rw [show (2 * Real.pi / 8) / 3 = Real.pi / 12 by ring,
    show 2 * (2 * Real.pi / 8) / 3 = Real.pi / 6 by ring,
    show 4 * (2 * Real.pi / 8) / 3 = Real.pi / 3 by ring,
    show 2 * Real.pi / 8 * (1 / 10) = Real.pi / 40 by ring,
    show 2 * Real.pi / 24 = Real.pi / 12 by ring,
    show 4 * Real.pi / 24 = Real.pi / 6 by ring, hpi6, hpi3, hsin_pi6]
  have hb07_1 : 2 * Real.pi * (13 / 30 : ℝ) / 8 = 13 * Real.pi / 120 := by ring
  have hb07_2 : 2 * Real.pi * (23 / 3 : ℝ) / 8 = 2 * Real.pi - Real.pi / 12 := by ring
  have hb07_3 : 13 * Real.pi / 120 - (2 * Real.pi - Real.pi / 12) =
      23 * Real.pi / 120 - 2 * Real.pi := by ring
  have hb00_2 : 2 * Real.pi * (2 / 3 : ℝ) / 8 = Real.pi / 6 := by ring
  have hb00_3 : 13 * Real.pi / 120 - Real.pi / 6 = -(7 * Real.pi / 120) := by ring
  have hb77_1 : 2 * Real.pi * (223 / 30 : ℝ) / 8 = 2 * Real.pi - 17 * Real.pi / 120 := by ring
  have hb77_3 : (2 * Real.pi - 17 * Real.pi / 120) - (2 * Real.pi - Real.pi / 12) =
      -(7 * Real.pi / 120) := by ring
  rw [hb77_1, hb07_2, hb77_3, hb07_1, hb00_2, hb00_3, hb07_3,
    Real.cos_two_pi_sub, Real.cos_two_pi_sub, Real.cos_neg, Real.cos_sub_two_pi, hpi6]
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ?_⟩
  clear hc_13_120 hc_7_120 hc_23_120 hc_17_120
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith

end Papers.arxiv_2608_16501
