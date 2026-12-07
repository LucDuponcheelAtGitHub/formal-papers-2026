module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jishnu Mahmud, Rebekah Herrman,
   "Moment-Structured Block Encodings of Periodic Finite-Difference Operators", arXiv:2607.11596
   (v1), https://arxiv.org/abs/2607.11596v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Data.Finset.MultiIndex
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Circulant
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Data.Nat.Log

/-!
# Core Definitions for Moment-Structured Shift-Stencil Block Encodings

Foundational definitions, norms, discrete moments, and Fourier symbols for translation-invariant
finite-difference operators on periodic grids, following Sections 2–4 of Mahmud and Herrman
(`arXiv:2607.11596v1`).

## Main declarations

- `Papers.arxiv_2607_11596.SystemSpace`: discrete grid Hilbert space $\ell^2(G_N)$ on
  $G_N = \mathbb{Z}_N^d$.
- `Papers.arxiv_2607_11596.ShiftStencil`: finite-support offset set $T \subset \mathbb{Z}^d$
  paired with complex stencil coefficients $c : \mathbb{Z}^d \to \mathbb{C}$.
- `Papers.arxiv_2607_11596.shiftLM`, `Papers.arxiv_2607_11596.stencilLM`,
  `Papers.arxiv_2607_11596.stencilCLM`: periodic lattice shift operators $S_t$ and
  shift-stencil operators $A_h = \sum_{t \in T} c_t S_t$.
- `Papers.arxiv_2607_11596.subnormalization`, `Papers.arxiv_2607_11596.ancillaQubits`:
  $\ell^1$ subnormalization $\lambda = \sum_{t \in T} |c_t|$ and ancilla register size
  $m_a = \lceil \log_2 |T| \rceil$.
- `Papers.arxiv_2607_11596.fourierSymbol`: continuous and discrete Fourier symbol
  $\widehat{H}(\theta) = \sum_{t \in T} c_t e^{-i \theta \cdot t}$.
- `Papers.arxiv_2607_11596.discreteMoment`, `Papers.arxiv_2607_11596.HasMomentOrder`,
  `Papers.arxiv_2607_11596.momentPoly`: discrete moments $\mu_\alpha$, moment order $m$, and
  homogeneous moment polynomial $P_m(\xi)$.
- `Papers.arxiv_2607_11596.scaledGridNorm`, `Papers.arxiv_2607_11596.gridSupNorm`,
  `Papers.arxiv_2607_11596.scaledGridNorm_le_gridSupNorm`: scaled $\ell_h^2$ grid norm and
  $\ell^\infty(G_N) \to \ell_h^2$ control.
- `Papers.arxiv_2607_11596.laplacian5Stencil`: 2D five-point Laplacian stencil ($m = 2$).

## Source correspondence

- Section 2 (`sec:background`), Eq. (`eq:stencil-operator`), Proposition `prop:shift-lcu`(i).
- Section 3 (`sec:moments`), Definition `def:moments`, Example III.2 (5-point Laplacian),
  Definitions `def:2norm`–`def:L2norm`, Lemma `lemma:discrete-continuous-norm`.
- Section 4 (`sec:spectral_analysis`), Eq. (`eq:symbol`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_11596

open Finset

section GridAndPeriodicity

/-- Discrete Hilbert space $\ell^2(G_N)$ on the $d$-dimensional periodic grid
$G_N = \mathbb{Z}_N^d$. -/
abbrev SystemSpace (d N : ℕ) : Type :=
  PiLp 2 (fun _ : (Fin d → ZMod N) ↦ ℂ)

/-- Uniform mesh spacing $h = 1 / N$. -/
noncomputable def gridStep (N : ℕ) : ℝ :=
  (N : ℝ)⁻¹

/-- Definitional formula $h = N^{-1}$ for `gridStep`. -/
theorem gridStep_def (N : ℕ) : gridStep N = (N : ℝ)⁻¹ := by
  rfl

/-- For $[NeZero\ N]$, the grid step $h = 1/N$ is strictly positive. -/
theorem gridStep_pos (N : ℕ) [NeZero N] : 0 < gridStep N :=
  inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))

/-- The grid step $h = 1/N$ is always nonnegative. -/
theorem gridStep_nonneg (N : ℕ) : 0 ≤ gridStep N :=
  inv_nonneg.mpr (Nat.cast_nonneg N)

/-- $\mathbb{Z}^d$-periodicity predicate for a function $v : \mathbb{R}^d \to \mathbb{C}$ on the
flat torus $\mathbb{T}^d = \mathbb{R}^d / \mathbb{Z}^d$. -/
@[expose] def IsZPeriodic (d : ℕ) (v : (Fin d → ℝ) → ℂ) : Prop :=
  ∀ (x : Fin d → ℝ) (k : Fin d → ℤ), v (fun i ↦ x i + (k i : ℝ)) = v x

/-- Shifting a $\mathbb{Z}^d$-periodic function by an integer lattice vector leaves its value
unchanged. -/
theorem IsZPeriodic.add_intCast {d : ℕ} {v : (Fin d → ℝ) → ℂ} (hv : IsZPeriodic d v)
    (x : Fin d → ℝ) (k : Fin d → ℤ) :
    v (fun i ↦ x i + (k i : ℝ)) = v x :=
  hv x k

/-- Subtracting an integer lattice vector from the argument of a $\mathbb{Z}^d$-periodic function
leaves its value unchanged. -/
theorem IsZPeriodic.sub_intCast {d : ℕ} {v : (Fin d → ℝ) → ℂ} (hv : IsZPeriodic d v)
    (x : Fin d → ℝ) (k : Fin d → ℤ) :
    v (fun i ↦ x i - (k i : ℝ)) = v x := by
  have h := hv x (-k)
  simpa [sub_eq_add_neg] using h

/-- Grid sampling $v_h(j) := v(h j)$ for $j \in G_N = \mathbb{Z}_N^d$ via canonical
representatives $(j_i).\mathrm{val} \in \{0, \dots, N-1\}$. -/
noncomputable def sampleGrid {d : ℕ} (N : ℕ) (v : (Fin d → ℝ) → ℂ)
    (j : Fin d → ZMod N) : ℂ :=
  v (fun i ↦ ((j i).val : ℝ) * gridStep N)

/-- Definitional evaluation formula for `sampleGrid`. -/
theorem sampleGrid_def {d : ℕ} (N : ℕ) (v : (Fin d → ℝ) → ℂ) (j : Fin d → ZMod N) :
    sampleGrid N v j = v (fun i ↦ ((j i).val : ℝ) * gridStep N) := by
  rfl

private lemma zmod_sub_intCast_val_real (N : ℕ) [NeZero N] (a : ZMod N) (b : ℤ) :
    ∃ q : ℤ, ((a - (b : ZMod N)).val : ℝ) * gridStep N =
      ((a.val : ℝ) * gridStep N - (b : ℝ) * gridStep N) + (q : ℝ) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hsub_cast : a - (b : ZMod N) = (((a.val : ℤ) - b : ℤ) : ZMod N) := by simp
  have hval : ((a - (b : ZMod N)).val : ℤ) = ((a.val : ℤ) - b) % (N : ℤ) := by
    rw [hsub_cast]
    exact ZMod.val_intCast (n := N) ((a.val : ℤ) - b)
  let d0 : ℤ := ((a.val : ℤ) - b) / (N : ℤ)
  have hdiv : (N : ℤ) * d0 + ((a.val : ℤ) - b) % (N : ℤ) = (a.val : ℤ) - b :=
    Int.mul_ediv_add_emod ((a.val : ℤ) - b) (N : ℤ)
  have hdivR : (N : ℝ) * (d0 : ℝ) + ((((a.val : ℤ) - b) % (N : ℤ) : ℤ) : ℝ) =
      (a.val : ℝ) - (b : ℝ) := by
    exact_mod_cast hdiv
  refine ⟨-d0, ?_⟩
  have hcast_nat : ((a - (b : ZMod N)).val : ℝ) =
      ((((a.val : ℤ) - b) % (N : ℤ) : ℤ) : ℝ) := by
    exact_mod_cast hval
  rw [hcast_nat]
  have hrem : ((((a.val : ℤ) - b) % (N : ℤ) : ℤ) : ℝ) =
      (a.val : ℝ) - (b : ℝ) - (N : ℝ) * (d0 : ℝ) := by
    linarith
  rw [hrem, gridStep_def, Int.cast_neg]
  field_simp [hN0]
  ring

/-- Periodicity of grid sampling under modular shifts: for any $\mathbb{Z}^d$-periodic function $v$,
$v_h((j - t) \bmod N) = v(h j - h t)$. -/
theorem sampleGrid_sub_intCast {d N : ℕ} [NeZero N] {v : (Fin d → ℝ) → ℂ} (hv : IsZPeriodic d v)
    (j : Fin d → ZMod N) (t : Fin d → ℤ) :
    sampleGrid N v (fun i ↦ j i - (t i : ZMod N)) =
      v (fun i ↦ ((j i).val : ℝ) * gridStep N - (t i : ℝ) * gridStep N) := by
  choose q hq using fun i ↦ zmod_sub_intCast_val_real N (j i) (t i)
  rw [sampleGrid_def]
  have hfun : (fun i ↦ ((j i - (t i : ZMod N)).val : ℝ) * gridStep N) =
      (fun i ↦ (((j i).val : ℝ) * gridStep N - (t i : ℝ) * gridStep N) + (q i : ℝ)) :=
    funext hq
  rw [hfun]
  exact hv _ q

end GridAndPeriodicity

section ShiftStencilDefs

/-- A $d$-dimensional finite-difference shift stencil $(T, c)$, consisting of a finite offset set
$T \subset \mathbb{Z}^d$ and complex coefficients $c : \mathbb{Z}^d \to \mathbb{C}$ vanishing
outside $T$. -/
@[ext]
structure ShiftStencil (d : ℕ) where
  /-- Finite set $T \subset \mathbb{Z}^d$ of stencil offsets. -/
  offsets : Finset (Fin d → ℤ)
  /-- Complex stencil coefficient function $t \mapsto c_t$. -/
  coeff : (Fin d → ℤ) → ℂ
  /-- Coefficients vanish outside the offset support `offsets`. -/
  coeff_of_notMem : ∀ t ∉ offsets, coeff t = 0

/-- Construct a `ShiftStencil` from a finite offset set $T \subset \mathbb{Z}^d$ and an arbitrary
coefficient map $c : \mathbb{Z}^d \to \mathbb{C}$ by restricting $c$ to $T$. -/
@[expose] def ShiftStencil.ofFinset {d : ℕ} (T : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) :
    ShiftStencil d where
  offsets := T
  coeff t := by classical exact if t ∈ T then c t else 0
  coeff_of_notMem t ht := by classical exact ite_eq_right_iff.mpr fun h ↦ absurd h ht

/-- Evaluation of `ShiftStencil.ofFinset` at an offset $t \in T$. -/
@[simp, grind =]
theorem ShiftStencil.ofFinset_coeff_of_mem {d : ℕ} (T : Finset (Fin d → ℤ))
    (c : (Fin d → ℤ) → ℂ) {t : Fin d → ℤ} (ht : t ∈ T) :
    (ShiftStencil.ofFinset T c).coeff t = c t := by
  classical
  exact ite_eq_left_iff.mpr fun h ↦ absurd ht h

/-- Evaluation of `ShiftStencil.ofFinset` at an offset $t \notin T$. -/
@[simp, grind =]
theorem ShiftStencil.ofFinset_coeff_of_notMem {d : ℕ} (T : Finset (Fin d → ℤ))
    (c : (Fin d → ℤ) → ℂ) {t : Fin d → ℤ} (ht : t ∉ T) :
    (ShiftStencil.ofFinset T c).coeff t = 0 := by
  classical
  exact ite_eq_right_iff.mpr fun h ↦ absurd h ht

/-- Modulo-$N$ folded stencil coefficient $\bar{c}(r) = \sum_{t \in T,\, t \equiv r \pmod N} c_t$
on $G_N = \mathbb{Z}_N^d$. -/
def ShiftStencil.foldedCoeff {d : ℕ} (N : ℕ) (S : ShiftStencil d) (r : Fin d → ZMod N) : ℂ :=
  by classical exact ∑ t ∈ S.offsets with (fun i ↦ (t i : ZMod N)) = r, S.coeff t

/-- Definitional formula for `ShiftStencil.foldedCoeff`. -/
theorem ShiftStencil.foldedCoeff_def {d : ℕ} (N : ℕ) (S : ShiftStencil d)
    (r : Fin d → ZMod N) :
    S.foldedCoeff N r = by
      classical
      exact ∑ t ∈ S.offsets with (fun i ↦ (t i : ZMod N)) = r, S.coeff t := by rfl

/-- Periodic lattice shift linear map $S_t$ on $\ell^2(G_N)$, defined in coordinates by
$(S_t \psi)(j) = \psi((j - t) \bmod N)$ so that $S_t \ket{j} = \ket{(j + t) \bmod N}$. -/
noncomputable def shiftLM (d N : ℕ) (t : Fin d → ℤ) :
    SystemSpace d N →ₗ[ℂ] SystemSpace d N where
  toFun ψ := WithLp.toLp 2 (fun j : Fin d → ZMod N ↦ ψ.ofLp (fun i ↦ j i - (t i : ZMod N)))
  map_add' _ _ := by
    ext j
    rfl
  map_smul' _ _ := by
    ext j
    rfl

/-- Pointwise coordinate evaluation of `shiftLM`. -/
@[simp, grind =]
theorem shiftLM_apply (d N : ℕ) (t : Fin d → ℤ) (ψ : SystemSpace d N) (j : Fin d → ZMod N) :
    (shiftLM d N t ψ).ofLp j = ψ.ofLp (fun i ↦ j i - (t i : ZMod N)) := by
  rfl

/-- The zero shift $S_0$ is the identity operator. -/
@[simp, grind =]
theorem shiftLM_zero (d N : ℕ) : shiftLM d N 0 = LinearMap.id := by
  ext ψ j
  simp

/-- Composition of periodic shifts adds offsets: $S_s \circ S_t = S_{s + t}$. -/
theorem shiftLM_comp (d N : ℕ) (s t : Fin d → ℤ) :
    (shiftLM d N s).comp (shiftLM d N t) = shiftLM d N (s + t) := by
  ext ψ j
  simp only [LinearMap.comp_apply, shiftLM_apply, Pi.add_apply, Int.cast_add, sub_sub]

/-- Periodic shift $S_t$ preserves the $\ell^2(G_N)$ norm. -/
theorem shiftLM_norm (d N : ℕ) [NeZero N] (t : Fin d → ℤ) (ψ : SystemSpace d N) :
    ‖shiftLM d N t ψ‖ = ‖ψ‖ := by
  simp only [PiLp.norm_eq_of_L2]
  congr 1
  let e : (Fin d → ZMod N) ≃ (Fin d → ZMod N) :=
    Equiv.subRight (fun i ↦ (t i : ZMod N))
  exact Fintype.sum_equiv e _ (fun j ↦ ‖ψ.ofLp j‖ ^ 2) (fun _ ↦ rfl)

/-- Periodic lattice shift as a linear isometry
$S_t : \ell^2(G_N) \to_{\mathrm{li}} \ell^2(G_N)$. -/
noncomputable def shiftLI (d N : ℕ) [NeZero N] (t : Fin d → ℤ) :
    SystemSpace d N →ₗᵢ[ℂ] SystemSpace d N where
  toLinearMap := shiftLM d N t
  norm_map' := shiftLM_norm d N t

/-- Periodic lattice shift as a bounded linear operator
$S_t : \ell^2(G_N) \to_L \ell^2(G_N)$. -/
noncomputable def shiftCLM (d N : ℕ) [NeZero N] (t : Fin d → ℤ) :
    SystemSpace d N →L[ℂ] SystemSpace d N :=
  (shiftLI d N t).toContinuousLinearMap

/-- Pointwise coordinate evaluation of `shiftCLM`. -/
@[simp, grind =]
theorem shiftCLM_apply (d N : ℕ) [NeZero N] (t : Fin d → ℤ) (ψ : SystemSpace d N)
    (j : Fin d → ZMod N) :
    (shiftCLM d N t ψ).ofLp j = ψ.ofLp (fun i ↦ j i - (t i : ZMod N)) := by
  simp only [shiftCLM, LinearIsometry.coe_toContinuousLinearMap, shiftLI, LinearIsometry.coe_mk,
    shiftLM_apply]

/-- Shift-stencil linear operator $A_h = \sum_{t \in T} c_t S_t$ on $\ell^2(G_N)$. -/
noncomputable def stencilLM (d N : ℕ) (S : ShiftStencil d) :
    SystemSpace d N →ₗ[ℂ] SystemSpace d N :=
  ∑ t ∈ S.offsets, S.coeff t • shiftLM d N t

/-- Shift-stencil bounded linear operator $A_h = \sum_{t \in T} c_t S_t$ on $\ell^2(G_N)$. -/
noncomputable def stencilCLM (d N : ℕ) [NeZero N] (S : ShiftStencil d) :
    SystemSpace d N →L[ℂ] SystemSpace d N :=
  ∑ t ∈ S.offsets, S.coeff t • shiftCLM d N t

/-- Pointwise coordinate evaluation of `stencilLM`. -/
theorem stencilLM_apply (d N : ℕ) (S : ShiftStencil d) (ψ : SystemSpace d N)
    (j : Fin d → ZMod N) :
    (stencilLM d N S ψ).ofLp j =
      ∑ t ∈ S.offsets, S.coeff t * ψ.ofLp (fun i ↦ j i - (t i : ZMod N)) := by
  rw [show stencilLM d N S = ∑ t ∈ S.offsets, S.coeff t • shiftLM d N t from rfl,
    LinearMap.sum_apply, WithLp.ofLp_sum]
  simp only [Finset.sum_apply, LinearMap.smul_apply, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul, shiftLM_apply]

/-- Underlying linear map of `stencilCLM` coincides with `stencilLM`. -/
theorem stencilCLM_toLinearMap (d N : ℕ) [NeZero N] (S : ShiftStencil d) :
    (stencilCLM d N S).toLinearMap = stencilLM d N S := by
  ext ψ j
  rw [ContinuousLinearMap.coe_coe,
    show stencilCLM d N S = ∑ t ∈ S.offsets, S.coeff t • shiftCLM d N t from rfl,
    sum_apply, WithLp.ofLp_sum, stencilLM_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [smul_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, shiftCLM_apply]

/-- Pointwise coordinate evaluation of `stencilCLM`. -/
theorem stencilCLM_apply (d N : ℕ) [NeZero N] (S : ShiftStencil d) (ψ : SystemSpace d N)
    (j : Fin d → ZMod N) :
    (stencilCLM d N S ψ).ofLp j =
      ∑ t ∈ S.offsets, S.coeff t * ψ.ofLp (fun i ↦ j i - (t i : ZMod N)) := by
  have h := congrArg (fun f : SystemSpace d N →ₗ[ℂ] SystemSpace d N ↦ (f ψ).ofLp j)
    (stencilCLM_toLinearMap d N S)
  simpa [stencilLM_apply] using h

/-- Action of `stencilLM` expressed via the modulo-$N$ folded coefficients
$\bar{c} : \mathbb{Z}_N^d \to \mathbb{C}$, showing that $A_h$ acts as convolution with $\bar{c}$
(equivalently, as `Matrix.circulant (S.foldedCoeff N)`). -/
theorem stencilLM_eq_circulant_mulVec (d N : ℕ) [NeZero N] (S : ShiftStencil d)
    (ψ : SystemSpace d N) (j : Fin d → ZMod N) :
    (stencilLM d N S ψ).ofLp j =
      Matrix.mulVec (Matrix.circulant (S.foldedCoeff N)) ψ.ofLp j := by
  classical
  rw [stencilLM_apply]
  calc
    ∑ t ∈ S.offsets, S.coeff t * ψ.ofLp (fun i ↦ j i - (t i : ZMod N))
      = ∑ t ∈ S.offsets, ∑ k : Fin d → ZMod N,
          (if (fun i ↦ (t i : ZMod N)) = j - k then S.coeff t else 0) * ψ.ofLp k := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [Finset.sum_eq_single (fun i ↦ j i - (t i : ZMod N))]
        · have hsub : j - (fun i ↦ j i - (t i : ZMod N)) = fun i ↦ (t i : ZMod N) := by
            ext i
            simp
          simp [hsub]
        · intro k _ hk
          have hne : (fun i ↦ (t i : ZMod N)) ≠ j - k := by
            intro heq
            apply hk
            ext i
            have hi := congrFun heq i
            dsimp at hi
            exact eq_sub_of_add_eq
              (add_comm (k i) ((t i : ZMod N)) ▸ (eq_add_of_sub_eq hi.symm).symm)
          simp [hne]
        · intro hnot
          exact absurd (Finset.mem_univ _) hnot
    _ = ∑ k : Fin d → ZMod N, ∑ t ∈ S.offsets,
          (if (fun i ↦ (t i : ZMod N)) = j - k then S.coeff t else 0) * ψ.ofLp k :=
        Finset.sum_comm
    _ = Matrix.mulVec (Matrix.circulant (S.foldedCoeff N)) ψ.ofLp j := by
        simp only [Matrix.mulVec, dotProduct, Matrix.circulant_apply, ShiftStencil.foldedCoeff_def,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_filter]
        simp only [ite_mul, zero_mul]

end ShiftStencilDefs

section SubnormalizationAndAncillas

/-- $\ell^1$ LCU subnormalization $\lambda := \sum_{t \in T} |c_t|$ of a shift stencil. -/
noncomputable def subnormalization {d : ℕ} (S : ShiftStencil d) : ℝ :=
  ∑ t ∈ S.offsets, ‖S.coeff t‖

/-- Definitional formula $\lambda = \sum_{t \in T} \|c_t\|$ for `subnormalization`. -/
theorem subnormalization_def {d : ℕ} (S : ShiftStencil d) :
    subnormalization S = ∑ t ∈ S.offsets, ‖S.coeff t‖ := by rfl

/-- Subnormalization $\lambda$ is always nonnegative. -/
theorem subnormalization_nonneg {d : ℕ} (S : ShiftStencil d) :
    0 ≤ subnormalization S := by
  rw [subnormalization_def S]
  exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- Subnormalization $\lambda = 0$ if and only if every coefficient $c_t$ vanishes. -/
theorem subnormalization_eq_zero_iff {d : ℕ} (S : ShiftStencil d) :
    subnormalization S = 0 ↔ ∀ t, S.coeff t = 0 := by
  rw [subnormalization_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ norm_nonneg _)]
  simp only [norm_eq_zero]
  refine ⟨fun h t ↦ ?_, fun h t _ ↦ h t⟩
  by_cases ht : t ∈ S.offsets
  · exact h t ht
  · exact S.coeff_of_notMem t ht

/-- Ancilla qubit count $m_a := \lceil \log_2 |T| \rceil$ required to index the stencil support $T$
in the Prepare-Select LCU circuit. -/
def ancillaQubits {d : ℕ} (S : ShiftStencil d) : ℕ :=
  Nat.clog 2 S.offsets.card

/-- Definitional formula $m_a = \lceil \log_2 |T| \rceil$ for `ancillaQubits`. -/
theorem ancillaQubits_def {d : ℕ} (S : ShiftStencil d) :
    ancillaQubits S = Nat.clog 2 S.offsets.card := by rfl

/-- The ancilla Hilbert space dimension $2^{m_a}$ accommodates all $|T|$ stencil offsets:
$|T| \le 2^{m_a}$. -/
theorem card_offsets_le_two_pow_ancillaQubits {d : ℕ} (S : ShiftStencil d) :
    S.offsets.card ≤ 2 ^ ancillaQubits S :=
  Nat.le_pow_clog (by decide : 1 < 2) S.offsets.card

end SubnormalizationAndAncillas

section SymbolAndMoments

/-- Fourier symbol $\widehat{H}(\theta) := \sum_{t \in T} c_t e^{-i \theta \cdot t}$ for
$\theta \in \mathbb{R}^d$. -/
noncomputable def fourierSymbol {d : ℕ} (S : ShiftStencil d) (θ : Fin d → ℝ) : ℂ :=
  ∑ t ∈ S.offsets, S.coeff t * Complex.exp (-Complex.I * ∑ i : Fin d, (θ i : ℂ) * (t i : ℂ))

/-- Definitional sum formula for `fourierSymbol`. -/
theorem fourierSymbol_def {d : ℕ} (S : ShiftStencil d) (θ : Fin d → ℝ) :
    fourierSymbol S θ =
      ∑ t ∈ S.offsets,
        S.coeff t *
          Complex.exp (-Complex.I * ∑ i : Fin d, (θ i : ℂ) * (t i : ℂ)) := by rfl

/-- Evaluation of the Fourier symbol at the origin: $\widehat{H}(0) = \sum_{t \in T} c_t$. -/
@[simp, grind =]
theorem fourierSymbol_zero {d : ℕ} (S : ShiftStencil d) :
    fourierSymbol S 0 = ∑ t ∈ S.offsets, S.coeff t := by
  simp [fourierSymbol_def S]

/-- $2\pi \mathbb{Z}^d$-periodicity of the Fourier symbol $\widehat{H}(\theta + 2\pi k) =
\widehat{H}(\theta)$. -/
theorem fourierSymbol_periodic {d : ℕ} (S : ShiftStencil d) (θ : Fin d → ℝ) (k : Fin d → ℤ) :
    fourierSymbol S (fun i ↦ θ i + 2 * Real.pi * (k i : ℝ)) = fourierSymbol S θ := by
  simp only [fourierSymbol_def S]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  congr 1
  have hsum_k :
      (∑ i : Fin d, (2 : ℂ) * (Real.pi : ℂ) * (k i : ℂ) * (t i : ℂ)) =
        (2 : ℂ) * (Real.pi : ℂ) * ∑ i : Fin d, (k i : ℂ) * (t i : ℂ) := by
    simp_rw [mul_assoc, ← Finset.mul_sum]
  have hexp_split :
      -Complex.I * ∑ i : Fin d, ((θ i + 2 * Real.pi * (k i : ℝ) : ℝ) : ℂ) * (t i : ℂ) =
      (-Complex.I * ∑ i : Fin d, (θ i : ℂ) * (t i : ℂ)) +
      ((-(∑ i : Fin d, k i * t i) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    simp only [add_mul, Finset.sum_add_distrib]
    rw [mul_add, hsum_k]
    ring
  rw [hexp_split, Complex.exp_add]
  have hpi :
      Complex.exp (((-(∑ i : Fin d, k i * t i) : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) = 1 :=
    Complex.exp_int_mul_two_pi_mul_I _
  rw [hpi, mul_one]

/-- Real smoothness ($C^\infty$) of the Fourier symbol
$\widehat{H} : \mathbb{R}^d \to \mathbb{C}$. -/
theorem contDiff_fourierSymbol {d : ℕ} (S : ShiftStencil d) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fourierSymbol S) := by
  rw [funext (fourierSymbol_def S)]
  refine ContDiff.sum fun t _ ↦ ContDiff.mul contDiff_const ?_
  refine Complex.contDiff_exp.comp (ContDiff.mul contDiff_const ?_)
  refine ContDiff.sum fun i _ ↦ ContDiff.mul ?_ contDiff_const
  exact Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) i)

/-- Triangle-inequality bound $|\widehat{H}(\theta)| \le \lambda$ for every
$\theta \in \mathbb{R}^d$. -/
theorem norm_fourierSymbol_le_subnormalization {d : ℕ} (S : ShiftStencil d) (θ : Fin d → ℝ) :
    ‖fourierSymbol S θ‖ ≤ subnormalization S := by
  rw [fourierSymbol_def S, subnormalization_def S]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ ↦ ?_)
  rw [norm_mul]
  have harg : -Complex.I * ∑ i : Fin d, (θ i : ℂ) * (t i : ℂ) =
      ((-(∑ i : Fin d, θ i * (t i : ℝ)) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- $\alpha$-th discrete moment $\mu_\alpha := \sum_{t \in T} c_t t^\alpha$ of a shift stencil
for a multi-index $\alpha \in \mathbb{N}^d$. -/
def discreteMoment {d : ℕ} (S : ShiftStencil d) (α : MultiIndex d) : ℂ :=
  ∑ t ∈ S.offsets, S.coeff t * MultiIndex.monomial (fun i ↦ (t i : ℂ)) α

/-- Definitional formula $\mu_\alpha = \sum_{t \in T} c_t t^\alpha$ for `discreteMoment`. -/
theorem discreteMoment_def {d : ℕ} (S : ShiftStencil d) (α : MultiIndex d) :
    discreteMoment S α =
      ∑ t ∈ S.offsets, S.coeff t * MultiIndex.monomial (fun i ↦ (t i : ℂ)) α := by rfl

/-- Zeroth discrete moment $\mu_0 = \sum_{t \in T} c_t$. -/
@[simp, grind =]
theorem discreteMoment_zero {d : ℕ} (S : ShiftStencil d) :
    discreteMoment S 0 = ∑ t ∈ S.offsets, S.coeff t := by
  simp [discreteMoment_def S]

/-- Homogeneous moment polynomial $P_m(\xi) := \sum_{|\alpha| = m} \frac{\mu_\alpha}{\alpha!}
\xi^\alpha$ of degree $m$. -/
noncomputable def momentPoly {d : ℕ} (S : ShiftStencil d) (m : ℕ) (ξ : Fin d → ℝ) : ℂ :=
  ∑ α ∈ Finset.piAntidiag Finset.univ m,
    (discreteMoment S α / (MultiIndex.factorial α : ℂ)) *
      MultiIndex.monomial (fun i ↦ (ξ i : ℂ)) α

/-- Definitional formula for `momentPoly`. -/
theorem momentPoly_def {d : ℕ} (S : ShiftStencil d) (m : ℕ) (ξ : Fin d → ℝ) :
    momentPoly S m ξ =
      ∑ α ∈ Finset.piAntidiag Finset.univ m,
        (discreteMoment S α / (MultiIndex.factorial α : ℂ)) *
          MultiIndex.monomial (fun i ↦ (ξ i : ℂ)) α := by rfl

/-- Degree-$m$ homogeneity of `momentPoly`: $P_m(c \cdot \xi) = c^m P_m(\xi)$ for
$c \in \mathbb{R}$. -/
theorem momentPoly_smul {d : ℕ} (S : ShiftStencil d) (m : ℕ) (c : ℝ) (ξ : Fin d → ℝ) :
    momentPoly S m (c • ξ) = (c : ℂ) ^ m * momentPoly S m ξ := by
  simp only [momentPoly_def S, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hdeg : MultiIndex.degree α = m := by
    rw [Finset.mem_piAntidiag] at hα
    exact hα.1
  have hfun : (fun i : Fin d ↦ ((c • ξ) i : ℂ)) = (c : ℂ) • (fun i : Fin d ↦ (ξ i : ℂ)) := by
    ext i
    simp
  rw [hfun, MultiIndex.monomial_smul, hdeg]
  ring

/-- Continuity of the moment polynomial $P_m : \mathbb{R}^d \to \mathbb{C}$. -/
theorem continuous_momentPoly {d : ℕ} (S : ShiftStencil d) (m : ℕ) :
    Continuous (momentPoly S m) := by
  change Continuous fun ξ : Fin d → ℝ ↦ ∑ α ∈ Finset.piAntidiag Finset.univ m,
    (discreteMoment S α / (MultiIndex.factorial α : ℂ)) *
      MultiIndex.monomial (fun i ↦ (ξ i : ℂ)) α
  rw [← Finset.sum_fn]
  refine Finset.sum_induction _ (fun f : (Fin d → ℝ) → ℂ ↦ Continuous f)
    (fun _ _ ha hb ↦ ha.add hb) continuous_const fun α _ ↦ ?_
  refine Continuous.mul continuous_const ?_
  change Continuous fun ξ : Fin d → ℝ ↦ ∏ i : Fin d, ((ξ i : ℂ)) ^ (α i)
  rw [← Finset.prod_fn]
  refine Finset.prod_induction _ (fun f : (Fin d → ℝ) → ℂ ↦ Continuous f)
    (fun _ _ ha hb ↦ ha.mul hb) continuous_const fun i _ ↦ ?_
  exact (Complex.continuous_ofReal.comp (continuous_apply i)).pow (α i)

/-- Moment order predicate (Definition III.1): a stencil has moment order $m \ge 0$ if
$\mu_\alpha = 0$ for all $|\alpha| < m$ and $\mu_\alpha \neq 0$ for some $|\alpha| = m$. -/
@[expose] def HasMomentOrder {d : ℕ} (S : ShiftStencil d) (m : ℕ) : Prop :=
  (∀ α : MultiIndex d, MultiIndex.degree α < m → discreteMoment S α = 0) ∧
    ∃ α : MultiIndex d, MultiIndex.degree α = m ∧ discreteMoment S α ≠ 0

private lemma exists_moment_ne_zero_of_momentPoly_ne_zero {d m : ℕ} {S : ShiftStencil d}
    {ξ : Fin d → ℝ} (hP : momentPoly S m ξ ≠ 0) :
    ∃ α : MultiIndex d, MultiIndex.degree α = m ∧ discreteMoment S α ≠ 0 := by
  by_contra! hzero
  apply hP
  rw [momentPoly_def]
  refine Finset.sum_eq_zero fun α hα ↦ ?_
  rw [Finset.mem_piAntidiag] at hα
  simp [hzero α hα.1]

private lemma coeff_eq_zero_of_homog_poly_eq_zero {d : ℕ} (l : List (Fin d)) :
    ∀ {m : ℕ} (c : MultiIndex d → ℂ),
      (∀ x : Fin d → ℝ,
        ∑ α ∈ Finset.piAntidiag Finset.univ m,
          (c α / (MultiIndex.factorial α : ℂ)) *
            MultiIndex.monomial (fun i ↦ (x i : ℂ)) α = 0) →
      ∀ β : MultiIndex d, (∀ i, β i = l.count i) → MultiIndex.degree β = m → c β = 0 := by
  induction l with
  | nil =>
    intro m c hc β hβ hdeg
    have hβ0 : β = 0 := by
      ext i
      simp [hβ i]
    subst hβ0
    simp only [MultiIndex.degree_zero] at hdeg
    subst hdeg
    have h0 := hc 0
    simpa using h0
  | cons k tl ih =>
    intro m c hc β hβ hdeg
    have hm1 : 1 ≤ m := by
      rw [← hdeg, MultiIndex.degree_def]
      have hk1 : 1 ≤ β k := by
        rw [hβ k, List.count_cons_self]
        omega
      exact hk1.trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k))
    let c' : MultiIndex d → ℂ := fun γ ↦ c (γ + Pi.single k 1)
    have hc' : ∀ x : Fin d → ℝ,
        ∑ γ ∈ Finset.piAntidiag Finset.univ (m - 1),
          (c' γ / (MultiIndex.factorial γ : ℂ)) *
            MultiIndex.monomial (fun i ↦ (x i : ℂ)) γ = 0 := by
      intro x
      let g : (Fin d → ℝ) → ℂ := fun y ↦
        ∑ α ∈ Finset.piAntidiag Finset.univ m,
          (c α / (MultiIndex.factorial α : ℂ)) *
            MultiIndex.monomial (fun i ↦ (y i : ℂ)) α
      let g' : (Fin d → ℝ) → ℂ := fun y ↦
        ∑ α ∈ Finset.piAntidiag Finset.univ m,
          if 1 ≤ α k then
            (c α / (MultiIndex.factorial (α - Pi.single k 1) : ℂ)) *
              MultiIndex.monomial (fun i ↦ (y i : ℂ)) (α - Pi.single k 1)
          else 0
      have hg_deriv : HasDerivAt (fun s : ℝ ↦ g (Function.update x k s)) (g' x) (x k) := by
        have hfun_eq : (fun s : ℝ ↦ g (Function.update x k s)) =
            fun s : ℝ ↦ ∑ α ∈ Finset.piAntidiag Finset.univ m,
              ((c α / (MultiIndex.factorial α : ℂ)) *
                ∏ i ∈ Finset.univ.erase k, ((x i : ℂ)) ^ (α i)) * (s : ℂ) ^ (α k) := by
          ext s
          dsimp only [g]
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          rw [MultiIndex.monomial_eq_mul_prod_erase _ α k]
          simp only [Function.update_self]
          have herase :
              (∏ i ∈ Finset.univ.erase k, ((Function.update x k s i : ℂ)) ^ (α i)) =
                ∏ i ∈ Finset.univ.erase k, ((x i : ℂ)) ^ (α i) := by
            refine Finset.prod_congr rfl fun i hi ↦ ?_
            simp [Finset.ne_of_mem_erase hi]
          rw [herase]
          ring
        rw [hfun_eq]
        have hsum : HasDerivAt
            (fun s : ℝ ↦ ∑ α ∈ Finset.piAntidiag Finset.univ m,
              ((c α / (MultiIndex.factorial α : ℂ)) *
                ∏ i ∈ Finset.univ.erase k, ((x i : ℂ)) ^ (α i)) * (s : ℂ) ^ (α k))
            (∑ α ∈ Finset.piAntidiag Finset.univ m,
              ((c α / (MultiIndex.factorial α : ℂ)) *
                ∏ i ∈ Finset.univ.erase k, ((x i : ℂ)) ^ (α i)) *
                ((α k : ℂ) * (x k : ℂ) ^ (α k - 1)))
            (x k) := by
          convert HasDerivAt.sum fun α (_ : α ∈ Finset.piAntidiag Finset.univ m) ↦ by
            have hpow : HasDerivAt (fun s : ℝ ↦ (s : ℂ) ^ (α k))
                ((α k : ℂ) * (x k : ℂ) ^ (α k - 1)) (x k) := by
              convert (hasDerivAt_pow (α k) (x k : ℂ)).comp (x k)
                Complex.ofRealCLM.hasFDerivAt.hasDerivAt using 1
              · rfl
              · simp
            exact HasDerivAt.const_mul
              ((c α / (MultiIndex.factorial α : ℂ)) *
                ∏ i ∈ Finset.univ.erase k, ((x i : ℂ)) ^ (α i)) hpow using 1
          ext s
          simp
        convert hsum using 1
        dsimp only [g']
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        by_cases h1 : 1 ≤ α k
        · simp only [h1, ↓reduceIte]
          have hsub_eq : Pi.single k 1 + (α - Pi.single k 1) = α := by
            ext i
            by_cases hik : i = k
            · rw [hik]
              simp [Nat.add_sub_of_le h1]
            · simp [hik]
          have hfac : (MultiIndex.factorial α : ℂ) =
              ((α k : ℂ)) * (MultiIndex.factorial (α - Pi.single k 1) : ℂ) := by
            have hfacN := MultiIndex.factorial_single_one_add k (α - Pi.single k 1)
            rw [hsub_eq, Pi.sub_apply, Pi.single_eq_same, Nat.sub_add_cancel h1] at hfacN
            exact_mod_cast hfacN
          have hk_ne : (α k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hfac_sub_ne : (MultiIndex.factorial (α - Pi.single k 1) : ℂ) ≠ 0 :=
            MultiIndex.cast_factorial_ne_zero _
          rw [MultiIndex.monomial_eq_mul_prod_erase _ (α - Pi.single k 1) k]
          have herase2 :
              (∏ i ∈ Finset.univ.erase k,
                ((x i : ℂ)) ^ ((α - (Pi.single k 1 : MultiIndex d)) i)) =
                ∏ i ∈ Finset.univ.erase k, ((x i : ℂ)) ^ (α i) := by
            refine Finset.prod_congr rfl fun i hi ↦ ?_
            simp [Finset.ne_of_mem_erase hi]
          rw [herase2, Pi.sub_apply, Pi.single_eq_same, hfac]
          field_simp [hk_ne, hfac_sub_ne]
        · have h0k : α k = 0 := by omega
          simp [h0k]
      have hg'_zero : g' x = 0 := by
        have h0 : HasDerivAt (fun s : ℝ ↦ g (Function.update x k s)) 0 (x k) := by
          have hfun0 : (fun s : ℝ ↦ g (Function.update x k s)) = fun _ ↦ 0 :=
            funext fun s ↦ hc _
          rw [hfun0]
          exact hasDerivAt_const (x k) 0
        exact hg_deriv.unique h0
      rw [← hg'_zero]
      dsimp only [c', g']
      rw [← Finset.sum_filter]
      refine Finset.sum_nbij' (fun γ ↦ γ + Pi.single k 1) (fun α ↦ α - Pi.single k 1)
        ?_ ?_ ?_ ?_ ?_
      · intro γ hγ
        rw [Finset.mem_piAntidiag] at hγ
        rw [Finset.mem_filter, Finset.mem_piAntidiag]
        refine ⟨⟨?_, fun _ _ ↦ Finset.mem_univ _⟩, ?_⟩
        · have hdeg_γ : MultiIndex.degree γ = m - 1 := hγ.1
          change MultiIndex.degree (γ + Pi.single k 1) = m
          rw [MultiIndex.degree_add, MultiIndex.degree_single, hdeg_γ]
          omega
        · simp
      · intro α hα
        rw [Finset.mem_filter, Finset.mem_piAntidiag] at hα
        rw [Finset.mem_piAntidiag]
        refine ⟨?_, fun _ _ ↦ Finset.mem_univ _⟩
        have hle : Pi.single k 1 ≤ α := by
          intro i
          by_cases hik : i = k
          · rw [hik]
            simpa using hα.2
          · simp [hik]
        change MultiIndex.degree (α - Pi.single k 1) = m - 1
        rw [MultiIndex.degree_sub hle, MultiIndex.degree_single]
        exact congrArg (· - 1) hα.1.1
      · intro γ _
        ext i
        simp
      · intro α hα
        rw [Finset.mem_filter] at hα
        ext i
        by_cases hik : i = k
        · rw [hik]
          simp [Nat.sub_add_cancel hα.2]
        · simp [hik]
      · intro γ _
        have hsub : (γ + Pi.single k 1) - Pi.single k 1 = γ := by
          ext i
          simp
        simp [hsub]
    let β' : MultiIndex d := β - Pi.single k 1
    have hle : Pi.single k 1 ≤ β := by
      intro i
      by_cases hik : i = k
      · have hk1 : 1 ≤ β k := by
          rw [hβ k, List.count_cons_self]
          omega
        rw [hik]
        simpa using hk1
      · simp [hik]
    have hβ' : ∀ i, β' i = tl.count i := by
      intro i
      dsimp only [β']
      rw [Pi.sub_apply, hβ i]
      by_cases hik : i = k
      · rw [hik]
        simp [List.count_cons_self]
      · simp [hik, List.count_cons_of_ne (Ne.symm hik)]
    have hdeg' : MultiIndex.degree β' = m - 1 := by
      rw [MultiIndex.degree_sub hle, MultiIndex.degree_single, hdeg]
    have hres := ih c' hc' β' hβ' hdeg'
    dsimp only [c', β'] at hres
    have hβ_eq : (β - Pi.single k 1) + Pi.single k 1 = β := by
      ext i
      by_cases hik : i = k
      · have hk1 : 1 ≤ β k := by
          rw [hβ k, List.count_cons_self]
          omega
        rw [hik]
        simp [Nat.sub_add_cancel hk1]
      · simp [hik]
    rwa [hβ_eq] at hres

/-- Equivalence between nonvanishing of some order-$m$ discrete moment and nonvanishing of the
homogeneous moment polynomial $P_m(\xi)$ (Definition III.1). -/
theorem exists_moment_ne_zero_iff_exists_momentPoly_ne_zero {d m : ℕ} (S : ShiftStencil d) :
    (∃ α : MultiIndex d, MultiIndex.degree α = m ∧ discreteMoment S α ≠ 0) ↔
      ∃ ξ : Fin d → ℝ, momentPoly S m ξ ≠ 0 := by
  refine ⟨?_, fun ⟨_, hP⟩ ↦ exists_moment_ne_zero_of_momentPoly_ne_zero hP⟩
  rintro ⟨α₀, hdeg₀, hμ₀⟩
  by_contra! hall
  let l : List (Fin d) := (List.finRange d).flatMap fun i ↦ List.replicate (α₀ i) i
  have hl : ∀ i : Fin d, α₀ i = l.count i := by
    intro i
    dsimp only [l]
    rw [List.count_flatMap]
    have hmap : ((List.finRange d).map fun j ↦ List.count i (List.replicate (α₀ j) j)) =
        (List.finRange d).map fun j ↦ if i = j then α₀ j else 0 := by
      refine List.map_congr_left fun j _ ↦ ?_
      rw [List.count_replicate]
      split_ifs with h1 h2 <;> simp_all
    have hsum_eq :
        (List.map (fun j : Fin d ↦ if i = j then α₀ j else 0) (List.finRange d)).sum =
          ∑ j : Fin d, if i = j then α₀ j else 0 := by
      rw [← List.ofFn_eq_map, List.sum_ofFn]
    change α₀ i = (List.map (fun j ↦ List.count i (List.replicate (α₀ j) j))
      (List.finRange d)).sum
    rw [hmap, hsum_eq]
    simp
  have hzero := coeff_eq_zero_of_homog_poly_eq_zero l (discreteMoment S) hall α₀ hl hdeg₀
  exact hμ₀ hzero

/-- Equivalent characterization of `HasMomentOrder` in terms of the homogeneous moment
polynomial $P_m(\xi) \not\equiv 0$ (Definition III.1). -/
theorem hasMomentOrder_iff_momentPoly_ne_zero {d m : ℕ} (S : ShiftStencil d) :
    HasMomentOrder S m ↔
      (∀ α : MultiIndex d, MultiIndex.degree α < m → discreteMoment S α = 0) ∧
        ∃ ξ : Fin d → ℝ, momentPoly S m ξ ≠ 0 := by
  rw [HasMomentOrder, exists_moment_ne_zero_iff_exists_momentPoly_ne_zero S]

end SymbolAndMoments

section GridNorms

/-- Scaled discrete grid norm $\|x\|_{\ell_h^2} := \left(h^d \sum_{j \in G_N} |x(j)|^2\right)^{1/2}$
with $h = 1/N$ (Lemma III.5). -/
noncomputable def scaledGridNorm {d N : ℕ} [NeZero N] (x : (Fin d → ZMod N) → ℂ) : ℝ :=
  Real.sqrt ((gridStep N) ^ d * ∑ j : Fin d → ZMod N, ‖x j‖ ^ 2)

/-- Definitional formula for `scaledGridNorm`. -/
theorem scaledGridNorm_def {d N : ℕ} [NeZero N] (x : (Fin d → ZMod N) → ℂ) :
    scaledGridNorm x = Real.sqrt ((gridStep N) ^ d * ∑ j : Fin d → ZMod N, ‖x j‖ ^ 2) := by
  rfl

/-- `scaledGridNorm` is always nonnegative. -/
theorem scaledGridNorm_nonneg {d N : ℕ} [NeZero N] (x : (Fin d → ZMod N) → ℂ) :
    0 ≤ scaledGridNorm x :=
  Real.sqrt_nonneg _

/-- Grid sup norm $\|x\|_{\ell^\infty(G_N)} := \max_{j \in G_N} |x(j)|$ for $[NeZero\ N]$. -/
noncomputable def gridSupNorm {d N : ℕ} [NeZero N] (x : (Fin d → ZMod N) → ℂ) : ℝ :=
  Finset.sup' Finset.univ Finset.univ_nonempty (fun j ↦ ‖x j‖)

/-- Definitional formula for `gridSupNorm`. -/
theorem gridSupNorm_def {d N : ℕ} [NeZero N] (x : (Fin d → ZMod N) → ℂ) :
    gridSupNorm x = Finset.sup' Finset.univ Finset.univ_nonempty (fun j ↦ ‖x j‖) := by
  rfl

/-- Pointwise bound $|x(j)| \le \|x\|_{\ell^\infty(G_N)}$ for every grid point $j \in G_N$. -/
theorem norm_le_gridSupNorm {d N : ℕ} [NeZero N] (x : (Fin d → ZMod N) → ℂ)
    (j : Fin d → ZMod N) :
    ‖x j‖ ≤ gridSupNorm x :=
  Finset.le_sup' (fun k ↦ ‖x k‖) (Finset.mem_univ j)

/-- **Lemma III.5** (`lemma:discrete-continuous-norm`): the scaled $\ell_h^2$ norm of any grid
function $x : G_N \to \mathbb{C}$ is bounded above by its $\ell^\infty(G_N)$ norm:
$\|x\|_{\ell_h^2} \le \|x\|_{\ell^\infty(G_N)}$. -/
theorem scaledGridNorm_le_gridSupNorm {d N : ℕ} [NeZero N] (x : (Fin d → ZMod N) → ℂ) :
    scaledGridNorm x ≤ gridSupNorm x := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hsup_nonneg : 0 ≤ gridSupNorm x :=
    (norm_nonneg (x 0)).trans (norm_le_gridSupNorm x 0)
  rw [scaledGridNorm_def]
  refine (Real.sqrt_le_sqrt ?_).trans (by rw [Real.sqrt_sq hsup_nonneg])
  have hsum : ∑ j : Fin d → ZMod N, ‖x j‖ ^ 2 ≤
      ∑ _ : Fin d → ZMod N, (gridSupNorm x) ^ 2 := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    exact sq_le_sq.mpr (by
      rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hsup_nonneg]
      exact norm_le_gridSupNorm x j)
  have hhd : (gridStep N) ^ d * ∑ _ : Fin d → ZMod N, (gridSupNorm x) ^ 2 =
      (gridSupNorm x) ^ 2 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, gridStep_def]
    have hpow : ((N : ℝ)⁻¹) ^ d * (N : ℝ) ^ d = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hN0, one_pow]
    rw [← mul_assoc, hpow, one_mul]
  calc
    (gridStep N) ^ d * ∑ j : Fin d → ZMod N, ‖x j‖ ^ 2
      ≤ (gridStep N) ^ d * ∑ _ : Fin d → ZMod N, (gridSupNorm x) ^ 2 :=
        mul_le_mul_of_nonneg_left hsum (pow_nonneg (gridStep_nonneg N) d)
    _ = (gridSupNorm x) ^ 2 := hhd

/-- Pointwise consequence of Lemma III.5: if $\|x(j)\| \le \varepsilon_h$ for all $j \in G_N$, then
$\|x\|_{\ell_h^2} \le \varepsilon_h$. -/
theorem scaledGridNorm_le_of_pointwise {d N : ℕ} [NeZero N] (x : (Fin d → ZMod N) → ℂ)
    {ε : ℝ} (hx : ∀ j : Fin d → ZMod N, ‖x j‖ ≤ ε) :
    scaledGridNorm x ≤ ε := by
  refine (scaledGridNorm_le_gridSupNorm x).trans ?_
  rw [gridSupNorm_def]
  exact Finset.sup'_le _ _ fun j _ ↦ hx j

end GridNorms

section FivePointLaplacianExample

/-- Offset set $T = \{(0,0), (1,0), (-1,0), (0,1), (0,-1)\} \subset \mathbb{Z}^2$ of the
five-point Laplacian stencil (Example III.2). -/
def laplacian5Offsets : Finset (Fin 2 → ℤ) :=
  {![0, 0], ![1, 0], ![-1, 0], ![0, 1], ![0, -1]}

/-- Five-point 2D Laplacian stencil on $T = \{(0,0), (\pm 1, 0), (0, \pm 1)\}$ with weights
$c_{(0,0)} = -4$ and $c_{(\pm 1, 0)} = c_{(0, \pm 1)} = 1$ (Example III.2). -/
def laplacian5Stencil : ShiftStencil 2 :=
  ShiftStencil.ofFinset laplacian5Offsets fun t ↦
    if t = ![0, 0] then (-4 : ℂ) else 1

/-- Example III.2: all moments of the five-point Laplacian stencil of degree $< 2$ vanish. -/
theorem laplacian5Stencil_moment_lt_two (α : MultiIndex 2) (hα : MultiIndex.degree α < 2) :
    discreteMoment laplacian5Stencil α = 0 := by
  have hsum : α 0 + α 1 < 2 := by
    simpa [MultiIndex.degree_def, Fin.sum_univ_two] using hα
  rw [discreteMoment_def]
  change ∑ t ∈ laplacian5Offsets,
    (ShiftStencil.ofFinset laplacian5Offsets fun s ↦ if s = ![0, 0] then (-4 : ℂ) else 1).coeff t *
      MultiIndex.monomial (fun i ↦ (t i : ℂ)) α = 0
  rw [laplacian5Offsets, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [ShiftStencil.ofFinset_coeff_of_mem, Finset.mem_insert, Finset.mem_singleton,
    true_or, or_true, ↓reduceIte, MultiIndex.monomial_def, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Int.cast_zero, Int.cast_one, Int.cast_neg]
  have hcases : (α 0 = 0 ∧ α 1 = 0) ∨ (α 0 = 1 ∧ α 1 = 0) ∨ (α 0 = 0 ∧ α 1 = 1) := by
    omega
  rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
  · simp [h0, h1]
    norm_num
  · simp [h0, h1]
  · simp [h0, h1]

/-- Example III.2: the second-order discrete moments of the five-point Laplacian satisfy
$\mu_{(2,0)} = 2$, $\mu_{(1,1)} = 0$, and $\mu_{(0,2)} = 2$. -/
theorem laplacian5Stencil_moments_two :
    discreteMoment laplacian5Stencil ![2, 0] = 2 ∧
    discreteMoment laplacian5Stencil ![1, 1] = 0 ∧
    discreteMoment laplacian5Stencil ![0, 2] = 2 := by
  rw [discreteMoment_def, discreteMoment_def, discreteMoment_def]
  change (∑ t ∈ laplacian5Offsets,
      (ShiftStencil.ofFinset laplacian5Offsets
        fun s ↦ if s = ![0, 0] then (-4 : ℂ) else 1).coeff t *
        MultiIndex.monomial (fun i ↦ (t i : ℂ)) ![2, 0] = 2) ∧
    (∑ t ∈ laplacian5Offsets,
      (ShiftStencil.ofFinset laplacian5Offsets
        fun s ↦ if s = ![0, 0] then (-4 : ℂ) else 1).coeff t *
        MultiIndex.monomial (fun i ↦ (t i : ℂ)) ![1, 1] = 0) ∧
    (∑ t ∈ laplacian5Offsets,
      (ShiftStencil.ofFinset laplacian5Offsets
        fun s ↦ if s = ![0, 0] then (-4 : ℂ) else 1).coeff t *
        MultiIndex.monomial (fun i ↦ (t i : ℂ)) ![0, 2] = 2)
  refine ⟨?_, ?_, ?_⟩
  · rw [laplacian5Offsets, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp [MultiIndex.monomial_def, Fin.prod_univ_two]
    norm_num
  · rw [laplacian5Offsets, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp [MultiIndex.monomial_def, Fin.prod_univ_two]
  · rw [laplacian5Offsets, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp [MultiIndex.monomial_def, Fin.prod_univ_two]
    norm_num

/-- Example III.2: the five-point Laplacian stencil has moment order $m = 2$. -/
theorem laplacian5Stencil_hasMomentOrder_two :
    HasMomentOrder laplacian5Stencil 2 := by
  refine ⟨laplacian5Stencil_moment_lt_two, ![2, 0], ?_, ?_⟩
  · simp [MultiIndex.degree_def, Fin.sum_univ_two]
  · rw [laplacian5Stencil_moments_two.1]
    norm_num

/-- Example III.2: the homogeneous moment polynomial of the five-point Laplacian at $m = 2$ is
$P_2(\xi) = \xi_1^2 + \xi_2^2$. -/
theorem laplacian5Stencil_momentPoly_two (ξ : Fin 2 → ℝ) :
    momentPoly laplacian5Stencil 2 ξ = (ξ 0 : ℂ) ^ 2 + (ξ 1 : ℂ) ^ 2 := by
  rw [momentPoly_def]
  have hanti : Finset.piAntidiag (Finset.univ : Finset (Fin 2)) 2 =
      {![2, 0], ![1, 1], ![0, 2]} := by
    ext α
    simp only [Finset.mem_piAntidiag, Fin.sum_univ_two, Finset.mem_univ, implies_true, and_true,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h
      have hcases : (α 0 = 2 ∧ α 1 = 0) ∨ (α 0 = 1 ∧ α 1 = 1) ∨ (α 0 = 0 ∧ α 1 = 2) := by
        omega
      rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
      · left
        ext i
        fin_cases i <;> simp [h0, h1]
      · right
        left
        ext i
        fin_cases i <;> simp [h0, h1]
      · right
        right
        ext i
        fin_cases i <;> simp [h0, h1]
    · rintro (rfl | rfl | rfl) <;> simp
  rw [hanti, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  rcases laplacian5Stencil_moments_two with ⟨h20, h11, h02⟩
  have hf20 : MultiIndex.factorial ![2, 0] = 2 := by
    simp [MultiIndex.factorial_def, Fin.prod_univ_two]
  have hf02 : MultiIndex.factorial ![0, 2] = 2 := by
    simp [MultiIndex.factorial_def, Fin.prod_univ_two]
  rw [h20, h11, h02, hf20, hf02]
  simp [MultiIndex.monomial_def, Fin.prod_univ_two]

end FivePointLaplacianExample

end Papers.arxiv_2607_11596
