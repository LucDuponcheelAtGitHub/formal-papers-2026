module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Morris Ang, Gefei Cai, Jesper Lykke
   Jacobsen, Rongvoram Nivesvivat, Paul Roux, Xin Sun, Baojun Wu, "Exact solution of three-point
   functions in critical loop models", arXiv:2604.05503 (v1), https://arxiv.org/abs/2604.05503v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_05503.Defs
public import TauCeti.Algebra.TemperleyLieb.Basic
public import Mathlib.Data.ZMod.Basic

/-! # Lattice Transfer Matrix and Conformal Bootstrap for Critical Loop Models

This module formalizes the lattice transfer-matrix setup on a discretized three-punctured sphere
cylinder and the four-point conformal bootstrap structure for 2D critical $O(n)$ loop models:

1. **Square-lattice $O(n)$ 9-vertex model & cylinder cyclic shifts**:
   - `SquareVertexConfig` (`Fin 9`), `SquareVertexWeights`, and even half-edge occupancy
     `SquareVertexConfig.edgeOccupancy`.
   - Trigonometric Baxterization / crossing inversion in the Temperley–Lieb transfer-matrix
     algebra `TauCeti.TemperleyLieb ℂ (loopFugacity β) L`.
   - Cyclic defect-rotation group `CyclicDefectShift twoR₁ twoR₂ twoR₃`, cardinality
     `card_cyclicDefectShift`, twist phase factors `cyclicPhaseFactor`, periodicity equivalence
     `cyclicPhaseFactor_add_period_iff` ($2r_i$-periodicity iff $r_i s_i \in \mathbb{Z}$), and
     the twisted cylinder partition sum `twistedCylinderPartition`.
2. **Conformal bootstrap & loop spectrum**:
   - Three OPE channels `CrossingChannel` (`s`, `t`, `u`) and three-channel crossing symmetry
     `CrossingSymmetric`.
   - The critical loop model spectrum decomposition `loopSpectrum β s₀` into
     `degenerateDiagonalSpectrum β`, `genericDiagonalSpectrum s₀`, and `nonDiagonalSpectrum`,
     together with pairwise disjointness theorems (`disjoint_degenerate_nonDiagonal`,
     `disjoint_generic_nonDiagonal`, `disjoint_degenerate_generic`).
   - Leading four-point OPE ratio `fourPointLeadingCoeff` and the four-point bootstrap relation
     `BootstrapFourPointConjecture` for $\langle V_{(1,0)} V_{(1,0)} V_{(1,0)} V_{(1,0)} \rangle$.

## Source correspondence

* `main-text.tex` (`arXiv:2604.05503v1`), Sections
  *Transfer matrix* and *Conformal bootstrap*.

## Formalization Notes

* In `main-text.tex` (`\label{spec}`, lines 434–442), the spectrum
  $\mathcal{S}^{\mathrm{loop}}_{s_0}$ is stated to be a disjoint union for
  $s_0 \in \mathbb{C} \setminus (2\mathbb{N} - \beta^2)$.
  Theorem `loopSpectrum_not_disjoint_at_neg_one_sub_sq` exhibits a counterexample at
  $s_0 = -1 - \beta^2$, and `disjoint_degenerate_generic_iff` characterizes exact disjointness as
  $s_0 \notin (2\mathbb{Z} + 1) - \beta^2$. See `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open Complex Real Set Finset

namespace Papers.arxiv_2604_05503

/-! ### 1. Square-Lattice $O(n)$ 9-Vertex Model and Temperley–Lieb Algebra -/

section LatticeNineVertex

/-- The $9$ local vertex configurations $\rho_1, \dots, \rho_9$ of the square-lattice $O(n)$
loop model (empty vertex, four corner turns, two straight crossings, and two double-turn
non-intersecting pairings). -/
abbrev SquareVertexConfig := Fin 9

/-- Local Boltzmann weight assignment $(\rho_1, \dots, \rho_9) \in \mathbb{C}^9$ for the
square-lattice $O(n)$ 9-vertex model. -/
abbrev SquareVertexWeights := SquareVertexConfig → ℂ

/-- Number of occupied incident loop half-edges at each of the $9$ vertex configurations:
$0$ for $\rho_1$, $2$ for $\rho_2, \dots, \rho_7$, and $4$ for $\rho_8, \rho_9$. -/
def SquareVertexConfig.edgeOccupancy (c : SquareVertexConfig) : ℕ :=
  if c.val = 0 then 0 else if c.val ≤ 6 then 2 else 4

theorem SquareVertexConfig.edgeOccupancy_def (c : SquareVertexConfig) :
    c.edgeOccupancy = if c.val = 0 then 0 else if c.val ≤ 6 then 2 else 4 := rfl

@[simp, grind =]
theorem SquareVertexConfig.edgeOccupancy_zero :
    (0 : SquareVertexConfig).edgeOccupancy = 0 := rfl

@[simp, grind =]
theorem SquareVertexConfig.edgeOccupancy_last :
    (8 : SquareVertexConfig).edgeOccupancy = 4 := rfl

/-- Every local vertex configuration in the square-lattice $O(n)$ model has an even number of
occupied incident loop half-edges ($0$, $2$, or $4$), preserving closed-loop parity. -/
theorem SquareVertexConfig.edgeOccupancy_even (c : SquareVertexConfig) :
    Even c.edgeOccupancy := by
  fin_cases c <;> decide

/-- The Temperley–Lieb transfer-matrix algebra $\mathrm{TL}_L(n(\beta))$ on $L$ strands with
loop fugacity $\delta = n(\beta) = -2\cos(\pi\beta^2)$. -/
abbrev LoopTransferAlgebra (β : ℂ) (L : ℕ) :=
  TauCeti.TemperleyLieb ℂ (loopFugacity β) L

/-- Each Temperley–Lieb generator $e_i \in \mathrm{TL}_L(n(\beta))$ satisfies the bubble-removal
relation $e_i^2 = n(\beta)\,e_i$. -/
theorem loopTransferGenerator_sq (β : ℂ) (L : ℕ) (i : Fin (L - 1)) :
    (TauCeti.TemperleyLieb.e (R := ℂ) (loopFugacity β) i) ^ 2 =
      loopFugacity β • TauCeti.TemperleyLieb.e (R := ℂ) (loopFugacity β) i := by
  rw [sq, TauCeti.TemperleyLieb.e_mul_self]

/-- Trigonometric Boltzmann weights: with spectral parameter $q = e^{i\pi\beta^2 / 2}$, the
loop fugacity satisfies $n(\beta) = -(q^2 + q^{-2})$, so the Temperley–Lieb crossing operators
$R_i(q, q^{-1})$ and $R_i(q^{-1}, q)$ are mutual inverses. -/
theorem loopTransferBraiding_unit (β : ℂ) (L : ℕ) (i : Fin (L - 1)) :
    TauCeti.TemperleyLieb.crossing (R := ℂ) (loopFugacity β)
      (Complex.exp (Complex.I * Real.pi * β ^ 2 / 2))
      (Complex.exp (-(Complex.I * Real.pi * β ^ 2 / 2))) i *
    TauCeti.TemperleyLieb.crossing (R := ℂ) (loopFugacity β)
      (Complex.exp (-(Complex.I * Real.pi * β ^ 2 / 2)))
      (Complex.exp (Complex.I * Real.pi * β ^ 2 / 2)) i = 1 := by
  apply TauCeti.TemperleyLieb.crossing_mul_crossing_swap_eq_one
  · rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  · rw [loopFugacity_def, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, Complex.cos]
    have h1 : (2 : ℕ) * (Complex.I * (Real.pi : ℂ) * β ^ 2 / 2) =
        ((Real.pi : ℂ) * β ^ 2) * Complex.I := by ring
    have h2 : (2 : ℕ) * -(Complex.I * (Real.pi : ℂ) * β ^ 2 / 2) =
        -((Real.pi : ℂ) * β ^ 2) * Complex.I := by ring
    rw [h1, h2]
    field_simp

end LatticeNineVertex

/-! ### 2. Cylinder Cyclic Rotations and Twisted Partition Sums -/

section CylinderRotations

/-- Cyclic defect-rotation group $\mathbb{Z}_{2r_1} \times \mathbb{Z}_{2r_2} \times
\mathbb{Z}_{2r_3}$ acting on the labelled defect origins at the three punctures $R_1, R_2, R_3$
of the discretized cylinder. -/
abbrev CyclicDefectShift (twoR₁ twoR₂ twoR₃ : ℕ) :=
  ZMod twoR₁ × ZMod twoR₂ × ZMod twoR₃

/-- Total number $N = (2r_1)(2r_2)(2r_3)$ of cyclically shifted defect configurations on the
three-punctured cylinder when $2r_1, 2r_2, 2r_3 > 0$. -/
theorem card_cyclicDefectShift (twoR₁ twoR₂ twoR₃ : ℕ)
    [NeZero twoR₁] [NeZero twoR₂] [NeZero twoR₃] :
    Fintype.card (CyclicDefectShift twoR₁ twoR₂ twoR₃) = twoR₁ * twoR₂ * twoR₃ := by
  simp [Fintype.card_prod, ZMod.card, mul_assoc]

/-- The cyclic defect-twist phase factor $e^{i\pi s \sigma}$ weighting a cyclic shift
$\sigma \in \mathbb{Z}$ of defect legs around a puncture of twist parameter $s \in \mathbb{C}$. -/
def cyclicPhaseFactor (s : ℂ) (σ : ℤ) : ℂ :=
  Complex.exp (Complex.I * Real.pi * s * σ)

theorem cyclicPhaseFactor_def (s : ℂ) (σ : ℤ) :
    cyclicPhaseFactor s σ = Complex.exp (Complex.I * Real.pi * s * σ) := rfl

@[simp, grind =]
theorem cyclicPhaseFactor_zero (s : ℂ) :
    cyclicPhaseFactor s 0 = 1 := by
  simp [cyclicPhaseFactor_def]

@[simp, grind =]
theorem cyclicPhaseFactor_zero_left (σ : ℤ) :
    cyclicPhaseFactor 0 σ = 1 := by
  simp [cyclicPhaseFactor_def]

/-- Multiplicativity of the cyclic twist phase factor under addition of shift steps. -/
theorem cyclicPhaseFactor_add (s : ℂ) (σ₁ σ₂ : ℤ) :
    cyclicPhaseFactor s (σ₁ + σ₂) = cyclicPhaseFactor s σ₁ * cyclicPhaseFactor s σ₂ := by
  rw [cyclicPhaseFactor_def, cyclicPhaseFactor_def, cyclicPhaseFactor_def, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Inversion of the cyclic twist phase factor under negated shift step. -/
theorem cyclicPhaseFactor_neg (s : ℂ) (σ : ℤ) :
    cyclicPhaseFactor s (-σ) = (cyclicPhaseFactor s σ)⁻¹ := by
  rw [cyclicPhaseFactor_def, cyclicPhaseFactor_def, ← Complex.exp_neg]
  congr 1
  push_cast
  ring

/-- A full cyclic rotation $\sigma = 2r$ yields trivial phase $e^{i\pi s (2r)} = 1$ if and only
if $r s \in \mathbb{Z}$. -/
theorem cyclicPhaseFactor_twoR_eq_one_iff (twoR : ℕ) (s : ℂ) :
    cyclicPhaseFactor s (twoR : ℤ) = 1 ↔ ∃ m : ℤ, ((twoR : ℂ) / 2) * s = (m : ℂ) := by
  rw [cyclicPhaseFactor_def, Complex.exp_eq_one_iff]
  have hpi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have hmul : (((twoR : ℂ) / 2) * s) * (2 * Real.pi * Complex.I) =
        (m : ℂ) * (2 * Real.pi * Complex.I) := by
      calc
        (((twoR : ℂ) / 2) * s) * (2 * Real.pi * Complex.I)
            = Complex.I * Real.pi * s * ((twoR : ℤ) : ℂ) := by
              push_cast
              ring
        _ = (m : ℂ) * (2 * Real.pi * Complex.I) := hm
    exact mul_right_cancel₀ hpi hmul
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    calc
      Complex.I * Real.pi * s * ((twoR : ℤ) : ℂ)
          = (((twoR : ℂ) / 2) * s) * (2 * Real.pi * Complex.I) := by
            push_cast
            ring
      _ = (m : ℂ) * (2 * Real.pi * Complex.I) := by rw [hm]

/-- The cyclic twist phase $e^{i\pi s \sigma}$ is $2r$-periodic in $\sigma \in \mathbb{Z}$
if and only if $r s \in \mathbb{Z}$, i.e. the puncture field $V_{(r,s)}$ satisfies the
single-valuedness constraint `PrimaryLabel.IsPhysical`. -/
theorem cyclicPhaseFactor_add_period_iff {twoR : ℕ} (htwoR : 0 < twoR) (s : ℂ) :
    (∀ σ : ℤ, cyclicPhaseFactor s (σ + twoR) = cyclicPhaseFactor s σ) ↔
      ∃ m : ℤ, ((twoR : ℂ) / 2) * s = (m : ℂ) := by
  have _ := htwoR
  rw [← cyclicPhaseFactor_twoR_eq_one_iff]
  constructor
  · intro h
    simpa using h 0
  · intro h2R σ
    rw [cyclicPhaseFactor_add, h2R, mul_one]

/-- Restates $2r$-periodicity of `cyclicPhaseFactor s` directly as `PrimaryLabel.IsPhysical` for
$V_{(r,s)}$. -/
theorem cyclicPhaseFactor_add_period_iff_isPhysical {twoR : ℕ} (htwoR : 0 < twoR) (s : ℂ) :
    (∀ σ : ℤ, cyclicPhaseFactor s (σ + twoR) = cyclicPhaseFactor s σ) ↔
      (⟨twoR, s⟩ : PrimaryLabel).IsPhysical := by
  rw [cyclicPhaseFactor_add_period_iff htwoR, PrimaryLabel.isPhysical_iff]

/-- Under $r s \in \mathbb{Z}$, shifting $\sigma$ by any integer multiple $k \cdot (2r)$ leaves
`cyclicPhaseFactor s σ` invariant. -/
theorem cyclicPhaseFactor_add_mul_twoR {twoR : ℕ} (htwoR : 0 < twoR) {s : ℂ}
    (hs : (⟨twoR, s⟩ : PrimaryLabel).IsPhysical) (σ k : ℤ) :
    cyclicPhaseFactor s (σ + k * twoR) = cyclicPhaseFactor s σ := by
  have hper := (cyclicPhaseFactor_add_period_iff_isPhysical htwoR s).mpr hs
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have hstep : σ + ((n : ℤ) + 1) * twoR = (σ + (n : ℤ) * twoR) + twoR := by ring
    rw [hstep, hper, ih]
  | pred n ih =>
    have hstep : (σ + (-(n : ℤ) - 1) * twoR) + twoR = σ + (-(n : ℤ)) * twoR := by ring
    rw [← ih, ← hstep, hper]

/-- The twisted cylinder partition function
$$Z_{123}(L, M) = \sum_{\sigma_i \in \mathbb{Z}_{2r_i}}
  e^{i\pi(s_1 \sigma_1 + s_2 \sigma_2 + s_3 \sigma_3)} Z_{\sigma_1, \sigma_2, \sigma_3}$$
combining the $N = \prod_{i=1}^3 (2r_i)$ conditioned lattice partition sums. -/
def twistedCylinderPartition {twoR₁ twoR₂ twoR₃ : ℕ}
    [NeZero twoR₁] [NeZero twoR₂] [NeZero twoR₃]
    (s₁ s₂ s₃ : ℂ) (Z : CyclicDefectShift twoR₁ twoR₂ twoR₃ → ℂ) : ℂ :=
  ∑ σ : CyclicDefectShift twoR₁ twoR₂ twoR₃,
    cyclicPhaseFactor s₁ (σ.1.val : ℤ) *
      cyclicPhaseFactor s₂ (σ.2.1.val : ℤ) *
      cyclicPhaseFactor s₃ (σ.2.2.val : ℤ) * Z σ

theorem twistedCylinderPartition_def {twoR₁ twoR₂ twoR₃ : ℕ}
    [NeZero twoR₁] [NeZero twoR₂] [NeZero twoR₃]
    (s₁ s₂ s₃ : ℂ) (Z : CyclicDefectShift twoR₁ twoR₂ twoR₃ → ℂ) :
    twistedCylinderPartition s₁ s₂ s₃ Z =
      ∑ σ : CyclicDefectShift twoR₁ twoR₂ twoR₃,
        cyclicPhaseFactor s₁ (σ.1.val : ℤ) *
          cyclicPhaseFactor s₂ (σ.2.1.val : ℤ) *
          cyclicPhaseFactor s₃ (σ.2.2.val : ℤ) * Z σ := rfl

/-- At vanishing twist parameters $s_1 = s_2 = s_3 = 0$ (watermelon operators
$V_{(r_1,0)}, V_{(r_2,0)}, V_{(r_3,0)}$), `twistedCylinderPartition` reduces to the untwisted
defect sum $\sum_{\sigma} Z_{\sigma_1,\sigma_2,\sigma_3}$. -/
theorem twistedCylinderPartition_zero_twist {twoR₁ twoR₂ twoR₃ : ℕ}
    [NeZero twoR₁] [NeZero twoR₂] [NeZero twoR₃]
    (Z : CyclicDefectShift twoR₁ twoR₂ twoR₃ → ℂ) :
    twistedCylinderPartition 0 0 0 Z = ∑ σ, Z σ := by
  simp only [twistedCylinderPartition_def, cyclicPhaseFactor_zero_left, one_mul]

/-- For an isotropic conditioned partition weight $Z_\sigma = Z_{\mathrm{ref}}$ independent of the
cyclic shift, the untwisted watermelon partition sum equals
$(2r_1)(2r_2)(2r_3)\,Z_{\mathrm{ref}}$. -/
theorem twistedCylinderPartition_zero_twist_const {twoR₁ twoR₂ twoR₃ : ℕ}
    [NeZero twoR₁] [NeZero twoR₂] [NeZero twoR₃] (Zref : ℂ) :
    twistedCylinderPartition (twoR₁ := twoR₁) (twoR₂ := twoR₂) (twoR₃ := twoR₃)
      0 0 0 (fun _ ↦ Zref) = (twoR₁ * twoR₂ * twoR₃ : ℂ) * Zref := by
  rw [twistedCylinderPartition_zero_twist, Finset.sum_const, Finset.card_univ,
    card_cyclicDefectShift, nsmul_eq_mul]
  push_cast
  ring

/-- Finite-size cylinder ratio $C_{123}(L, M) = Z_{123}(L, M) / Z_{000}(L, M)$ approaching
$C_{123}(L)$ as $M \to \infty$, where `Z₀₀₀` is the defect-free (empty-cylinder) identity
partition function $Z_{000}(L, M)$ corresponding to three identity insertions
$V_{(0, 1 - \beta^2)}$. -/
def finiteSizeThreePointRatio {twoR₁ twoR₂ twoR₃ : ℕ}
    [NeZero twoR₁] [NeZero twoR₂] [NeZero twoR₃]
    (s₁ s₂ s₃ : ℂ) (Z : CyclicDefectShift twoR₁ twoR₂ twoR₃ → ℂ) (Z₀₀₀ : ℂ) : ℂ :=
  twistedCylinderPartition s₁ s₂ s₃ Z / Z₀₀₀

theorem finiteSizeThreePointRatio_def {twoR₁ twoR₂ twoR₃ : ℕ}
    [NeZero twoR₁] [NeZero twoR₂] [NeZero twoR₃]
    (s₁ s₂ s₃ : ℂ) (Z : CyclicDefectShift twoR₁ twoR₂ twoR₃ → ℂ) (Z₀₀₀ : ℂ) :
    finiteSizeThreePointRatio s₁ s₂ s₃ Z Z₀₀₀ =
      twistedCylinderPartition s₁ s₂ s₃ Z / Z₀₀₀ := rfl

/-- At vanishing twist parameters $s_1 = s_2 = s_3 = 0$ (watermelon operators $V_{(r_i, 0)}$),
the finite-size cylinder ratio equals the untwisted defect sum divided by the defect-free
identity partition function $Z_{000}(L, M)$. -/
theorem finiteSizeThreePointRatio_zero_twist {twoR₁ twoR₂ twoR₃ : ℕ}
    [NeZero twoR₁] [NeZero twoR₂] [NeZero twoR₃]
    (Z : CyclicDefectShift twoR₁ twoR₂ twoR₃ → ℂ) (Z₀₀₀ : ℂ) :
    finiteSizeThreePointRatio 0 0 0 Z Z₀₀₀ = (∑ σ, Z σ) / Z₀₀₀ := by
  rw [finiteSizeThreePointRatio_def, twistedCylinderPartition_zero_twist]

/-- Discrete Fourier orthogonality of `cyclicPhaseFactor s` over $\mathbb{Z}_{2r}$: if
$e^{i\pi s} \neq 1$ and $r s \in \mathbb{Z}$, the average over all cyclic shifts vanishes. -/
theorem sum_cyclicPhaseFactor_zmod_eq_zero {twoR : ℕ} [NeZero twoR] {s : ℂ}
    (hs : (⟨twoR, s⟩ : PrimaryLabel).IsPhysical)
    (hneq : cyclicPhaseFactor s 1 ≠ 1) :
    ∑ σ : ZMod twoR, cyclicPhaseFactor s (σ.val : ℤ) = 0 := by
  set ω : ℂ := cyclicPhaseFactor s 1
  have hnat : ∀ k : ℕ, cyclicPhaseFactor s (k : ℤ) = ω ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_add, Nat.cast_one, cyclicPhaseFactor_add, ih, pow_succ]
  have hpow_twoR : ω ^ twoR = 1 := by
    rw [← hnat twoR, cyclicPhaseFactor_twoR_eq_one_iff]
    exact hs
  calc
    ∑ σ : ZMod twoR, cyclicPhaseFactor s (σ.val : ℤ)
        = ∑ σ : ZMod twoR, ω ^ σ.val :=
          Finset.sum_congr rfl fun σ _ ↦ hnat σ.val
    _ = ∑ k ∈ Finset.range twoR, ω ^ k := by
          refine Finset.sum_bij (fun σ _ ↦ σ.val) (fun σ _ ↦ Finset.mem_range.mpr σ.val_lt)
            (fun σ₁ _ σ₂ _ h ↦ ZMod.val_injective twoR h) ?_ (fun _ _ ↦ rfl)
          intro k hk
          refine ⟨(k : ZMod twoR), Finset.mem_univ _, ?_⟩
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hk)]
    _ = (ω ^ twoR - 1) / (ω - 1) := geom_sum_eq hneq twoR
    _ = 0 := by rw [hpow_twoR, sub_self, zero_div]

/-- Finite-size renormalization-invariant normalized ratio squared $\omega_{123}(L)^2$ formed
from finite-size cylinder three-point ratios (`\label{om123}` at finite $L$). -/
def finiteSizeNormalizedRatioSq (C₁₂₃ C₀₀₀ C₀₁₁ C₀₂₂ C₀₃₃ : ℂ) : ℂ :=
  C₁₂₃ ^ 2 * C₀₀₀ / (C₀₁₁ * C₀₂₂ * C₀₃₃)

theorem finiteSizeNormalizedRatioSq_def (C₁₂₃ C₀₀₀ C₀₁₁ C₀₂₂ C₀₃₃ : ℂ) :
    finiteSizeNormalizedRatioSq C₁₂₃ C₀₀₀ C₀₁₁ C₀₂₂ C₀₃₃ =
      C₁₂₃ ^ 2 * C₀₀₀ / (C₀₁₁ * C₀₂₂ * C₀₃₃) := rfl

end CylinderRotations

/-! ### 3. Conformal Bootstrap Channels, Spectrum, and Four-Point OPE -/

section ConformalBootstrap

/-- The three operator-product expansion (OPE) channels $x \in \{s, t, u\}$ of a four-point
correlation function. -/
inductive CrossingChannel
  | s
  | t
  | u
  deriving DecidableEq

instance : Fintype CrossingChannel where
  elems := {.s, .t, .u}
  complete x := by cases x <;> simp

theorem card_crossingChannel : Fintype.card CrossingChannel = 3 := rfl

/-- Cyclic permutation $s \mapsto t \mapsto u \mapsto s$ of the three OPE channels. -/
def CrossingChannel.next : CrossingChannel → CrossingChannel
  | .s => .t
  | .t => .u
  | .u => .s

@[simp, grind =]
theorem CrossingChannel.next_s : CrossingChannel.next .s = .t := rfl

@[simp, grind =]
theorem CrossingChannel.next_t : CrossingChannel.next .t = .u := rfl

@[simp, grind =]
theorem CrossingChannel.next_u : CrossingChannel.next .u = .s := rfl

/-- Applying the cyclic channel permutation three times returns to the original channel. -/
theorem CrossingChannel.next_iterate_three (x : CrossingChannel) :
    x.next.next.next = x := by
  cases x <;> rfl

/-- Three-channel crossing symmetry $\Phi(s) = \Phi(t) = \Phi(u)$ for channel-decomposed
four-point correlator expansions. -/
def CrossingSymmetric (Φ : CrossingChannel → ℂ) : Prop :=
  Φ .s = Φ .t ∧ Φ .t = Φ .u

theorem crossingSymmetric_iff (Φ : CrossingChannel → ℂ) :
    CrossingSymmetric Φ ↔ Φ .s = Φ .t ∧ Φ .t = Φ .u := Iff.rfl

/-- `CrossingSymmetric Φ` is equivalent to pairwise equality $\Phi(x) = \Phi(y)$ across all
channels $x, y \in \{s, t, u\}$. -/
theorem crossingSymmetric_iff_all_eq (Φ : CrossingChannel → ℂ) :
    CrossingSymmetric Φ ↔ ∀ x y : CrossingChannel, Φ x = Φ y := by
  constructor
  · rintro ⟨hst, htu⟩ x y
    cases x <;> cases y
    · rfl
    · exact hst
    · exact hst.trans htu
    · exact hst.symm
    · rfl
    · exact htu
    · exact (hst.trans htu).symm
    · exact htu.symm
    · rfl
  · intro h
    exact ⟨h .s .t, h .t .u⟩

/-- Degenerate diagonal sector $\{V_{(0,s)} : s + \beta^2 \in 2\mathbb{N} + 1\}$ of the
critical loop model spectrum. -/
def degenerateDiagonalSpectrum (β : ℂ) : Set PrimaryLabel :=
  {V | V.twoR = 0 ∧ ∃ k : ℕ, V.s + β ^ 2 = (2 * k + 1 : ℕ)}

theorem mem_degenerateDiagonalSpectrum_iff (β : ℂ) (V : PrimaryLabel) :
    V ∈ degenerateDiagonalSpectrum β ↔
      V.twoR = 0 ∧ ∃ k : ℕ, V.s + β ^ 2 = (2 * k + 1 : ℕ) := Iff.rfl

/-- Generic diagonal sector $\{V_{(0,s)} : s \in s_0 + 2\mathbb{Z}\}$ of the critical loop
model spectrum. -/
def genericDiagonalSpectrum (s₀ : ℂ) : Set PrimaryLabel :=
  {V | V.twoR = 0 ∧ ∃ m : ℤ, V.s = s₀ + 2 * (m : ℂ)}

theorem mem_genericDiagonalSpectrum_iff (s₀ : ℂ) (V : PrimaryLabel) :
    V ∈ genericDiagonalSpectrum s₀ ↔
      V.twoR = 0 ∧ ∃ m : ℤ, V.s = s₀ + 2 * (m : ℂ) := Iff.rfl

/-- Non-diagonal legged sector $\{V_{(r,s)} : r \in \frac{1}{2}\mathbb{N}^*,\ r s \in \mathbb{Z}\}$
of the critical loop model spectrum. -/
def nonDiagonalSpectrum : Set PrimaryLabel :=
  {V | 0 < V.twoR ∧ V.IsPhysical}

theorem mem_nonDiagonalSpectrum_iff (V : PrimaryLabel) :
    V ∈ nonDiagonalSpectrum ↔ 0 < V.twoR ∧ V.IsPhysical := Iff.rfl

/-- Full critical loop model primary spectrum $\mathcal{S}^{\mathrm{loop}}_{s_0}$,
decomposed into degenerate diagonal, generic diagonal, and non-diagonal sectors. -/
def loopSpectrum (β s₀ : ℂ) : Set PrimaryLabel :=
  degenerateDiagonalSpectrum β ∪ genericDiagonalSpectrum s₀ ∪ nonDiagonalSpectrum

theorem loopSpectrum_def (β s₀ : ℂ) :
    loopSpectrum β s₀ =
      degenerateDiagonalSpectrum β ∪ genericDiagonalSpectrum s₀ ∪ nonDiagonalSpectrum := rfl

/-- The degenerate identity field $V_{(0, 1 - \beta^2)}$ lies in `degenerateDiagonalSpectrum β`
(at $k = 0$) and hence in `loopSpectrum β s₀`. -/
theorem identityLabel_mem_degenerateDiagonalSpectrum (β : ℂ) :
    identityLabel β ∈ degenerateDiagonalSpectrum β := by
  refine ⟨rfl, 0, ?_⟩
  simp [identityLabel_def]

theorem identityLabel_mem_loopSpectrum (β s₀ : ℂ) :
    identityLabel β ∈ loopSpectrum β s₀ :=
  Or.inl (Or.inl (identityLabel_mem_degenerateDiagonalSpectrum β))

/-- Every field in `degenerateDiagonalSpectrum β` is diagonal ($2r = 0$) and degenerate. -/
theorem mem_degenerateDiagonalSpectrum_isDegenerate {β : ℂ} {V : PrimaryLabel}
    (hV : V ∈ degenerateDiagonalSpectrum β) : V.IsDegenerate β := by
  rcases hV with ⟨hr, k, hk⟩
  exact ⟨hr, 2 * k + 1, Nat.succ_pos _, hk⟩

/-- The two-leg watermelon operator $V_{(1,0)}$ belongs to `nonDiagonalSpectrum` and hence to
`loopSpectrum β s₀`. -/
theorem twoLegWatermelon_mem_nonDiagonalSpectrum :
    twoLegWatermelon ∈ nonDiagonalSpectrum :=
  ⟨by decide, twoLegWatermelon_isPhysical⟩

theorem twoLegWatermelon_mem_loopSpectrum (β s₀ : ℂ) :
    twoLegWatermelon ∈ loopSpectrum β s₀ :=
  Or.inr twoLegWatermelon_mem_nonDiagonalSpectrum

/-- Every $k$-leg watermelon operator $V_{(k/2, 0)}$ with $k > 0$ belongs to
`nonDiagonalSpectrum`. -/
theorem watermelonLabel_mem_nonDiagonalSpectrum {k : ℕ} (hk : 0 < k) :
    watermelonLabel k ∈ nonDiagonalSpectrum :=
  ⟨hk, watermelonLabel_isPhysical k⟩

/-- Interchiral $2\mathbb{Z}$-shift on the second Kac index (`main-text.tex`, line 444):
for every primary field $V_{(r,s)}$ (including half-integer $r \in \frac{1}{2}\mathbb{N}$),
shifting $s \mapsto s + 2k$ ($k \in \mathbb{Z}$) preserves single-valuedness `IsPhysical`,
since $r(s + 2k) = rs + (2r)k \in \mathbb{Z}$. -/
theorem isPhysical_add_two_int {V : PrimaryLabel} (hV : V.IsPhysical) (k : ℤ) :
    (⟨V.twoR, V.s + 2 * (k : ℂ)⟩ : PrimaryLabel).IsPhysical := by
  rcases hV with ⟨m, hm⟩
  refine ⟨m + (V.twoR : ℤ) * k, ?_⟩
  rw [PrimaryLabel.r_def] at hm ⊢
  calc
    ((V.twoR : ℂ) / 2) * (V.s + 2 * (k : ℂ))
        = ((V.twoR : ℂ) / 2) * V.s + (V.twoR : ℂ) * (k : ℂ) := by ring
    _ = (m : ℂ) + (V.twoR : ℂ) * (k : ℂ) := by rw [hm]
    _ = ((m + (V.twoR : ℤ) * k : ℤ) : ℂ) := by push_cast; ring

/-- Interchiral $2\mathbb{Z}$-shift equivalence on `IsPhysical` for every `V : PrimaryLabel`
and every `k : ℤ`. -/
theorem isPhysical_add_two_int_iff (V : PrimaryLabel) (k : ℤ) :
    (⟨V.twoR, V.s + 2 * (k : ℂ)⟩ : PrimaryLabel).IsPhysical ↔ V.IsPhysical := by
  constructor
  · intro h
    have h' := isPhysical_add_two_int h (-k)
    have hs : V.s + 2 * (k : ℂ) + 2 * ((-k : ℤ) : ℂ) = V.s := by
      push_cast; ring
    simpa [hs] using h'
  · exact fun h ↦ isPhysical_add_two_int h k

/-- The degenerate diagonal sector ($2r = 0$) and non-diagonal sector ($2r > 0$) are
pairwise disjoint. -/
theorem disjoint_degenerate_nonDiagonal (β : ℂ) :
    Disjoint (degenerateDiagonalSpectrum β) nonDiagonalSpectrum := by
  rw [Set.disjoint_left]
  intro V hdeg hnondiag
  have hr0 : V.twoR = 0 := hdeg.1
  have hrpos : 0 < V.twoR := hnondiag.1
  omega

/-- The generic diagonal sector ($2r = 0$) and non-diagonal sector ($2r > 0$) are pairwise
disjoint. -/
theorem disjoint_generic_nonDiagonal (s₀ : ℂ) :
    Disjoint (genericDiagonalSpectrum s₀) nonDiagonalSpectrum := by
  rw [Set.disjoint_left]
  intro V hgen hnondiag
  have hr0 : V.twoR = 0 := hgen.1
  have hrpos : 0 < V.twoR := hnondiag.1
  omega

/-- Exact characterization of disjointness between `degenerateDiagonalSpectrum β` and
`genericDiagonalSpectrum s₀`: they are disjoint if and only if
$s_0 + \beta^2 \neq (2k + 1) - 2m$ for all $k \in \mathbb{N}$ and $m \in \mathbb{Z}$
(so $s_0 \notin (2\mathbb{Z} + 1) - \beta^2$, matching $s_0 \notin 2\mathbb{N} - \beta^2$ only
up to parity). -/
theorem disjoint_degenerate_generic_iff (β s₀ : ℂ) :
    Disjoint (degenerateDiagonalSpectrum β) (genericDiagonalSpectrum s₀) ↔
      ∀ m : ℤ, ∀ k : ℕ, s₀ + β ^ 2 ≠ (2 * k + 1 : ℕ) - 2 * (m : ℂ) := by
  rw [Set.disjoint_left]
  constructor
  · intro hdisj m k heq
    set V : PrimaryLabel := ⟨0, s₀ + 2 * (m : ℂ)⟩
    have hdeg : V ∈ degenerateDiagonalSpectrum β := by
      refine ⟨rfl, k, ?_⟩
      change (s₀ + 2 * (m : ℂ)) + β ^ 2 = (2 * k + 1 : ℕ)
      rw [add_right_comm, heq]
      ring
    have hgen : V ∈ genericDiagonalSpectrum s₀ := ⟨rfl, m, rfl⟩
    exact hdisj hdeg hgen
  · intro hs₀ V ⟨_, k, hk⟩ ⟨_, m, hm⟩
    apply hs₀ m k
    calc
      s₀ + β ^ 2 = (V.s + β ^ 2) - 2 * (m : ℂ) := by rw [hm]; ring
      _ = (2 * k + 1 : ℕ) - 2 * (m : ℂ) := by rw [hk]

/-- For generic momentum parameter $s_0$ satisfying $s_0 + \beta^2 \neq (2k + 1) - 2m$ for all
$k \in \mathbb{N}$ and $m \in \mathbb{Z}$, the degenerate diagonal and generic diagonal sectors
in `\label{spec}` are disjoint. -/
theorem disjoint_degenerate_generic {β s₀ : ℂ}
    (hs₀ : ∀ m : ℤ, ∀ k : ℕ, s₀ + β ^ 2 ≠ (2 * k + 1 : ℕ) - 2 * (m : ℂ)) :
    Disjoint (degenerateDiagonalSpectrum β) (genericDiagonalSpectrum s₀) :=
  (disjoint_degenerate_generic_iff β s₀).mpr hs₀

/-- Compiling counterexample for `\label{spec}` (`main-text.tex`, line 434): taking
$s_0 = -1 - \beta^2$ satisfies $s_0 \notin 2\mathbb{N} - \beta^2$ (since $2n + 1 = 0$ has no
natural solution), yet $V_{(0, 1 - \beta^2)} \in \mathrm{degenerateDiagonalSpectrum}(\beta) \cap
\mathrm{genericDiagonalSpectrum}(s_0)$, so the union in `\label{spec}` is not disjoint without
excluding odd shifts $2\mathbb{Z} + 1 - \beta^2$ (or $s_0 \notin \mathbb{Z} - \beta^2$). -/
theorem loopSpectrum_not_disjoint_at_neg_one_sub_sq (β : ℂ) :
    let s₀ : ℂ := -1 - β ^ 2
    (∀ n : ℕ, s₀ ≠ (2 * n : ℕ) - β ^ 2) ∧
      identityLabel β ∈ degenerateDiagonalSpectrum β ∩ genericDiagonalSpectrum s₀ ∧
      ¬ Disjoint (degenerateDiagonalSpectrum β) (genericDiagonalSpectrum s₀) := by
  dsimp only
  refine ⟨fun n heq ↦ ?_, ⟨identityLabel_mem_degenerateDiagonalSpectrum β, ⟨rfl, 1, ?_⟩⟩, ?_⟩
  · have hsum : (-1 - β ^ 2) + β ^ 2 = ((2 * n : ℕ) : ℂ) := by
      rw [heq]; ring
    have hnat : (-1 : ℂ) = ((2 * n : ℕ) : ℂ) := by
      calc (-1 : ℂ) = (-1 - β ^ 2) + β ^ 2 := by ring
        _ = ((2 * n : ℕ) : ℂ) := hsum
    have hre := congrArg Complex.re hnat
    simp only [Complex.neg_re, Complex.one_re, Complex.natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) (2 * n)]
  · simp [identityLabel_def]
    ring
  · intro hdisj
    exact (Set.disjoint_left.mp hdisj) (identityLabel_mem_degenerateDiagonalSpectrum β)
      ⟨rfl, 1, by simp [identityLabel_def]; ring⟩

/-- Leading $s$-channel four-point OPE coefficient ratio
$A = d_{V_{(1,0)}}^{(s)} / d_{V_{(0,1-\beta^2)}}^{(s)}$ in the expansion of
$\langle V_{(1,0)}(z) V_{(1,0)}(0) V_{(1,0)}(1) V_{(1,0)}(\infty) \rangle$. -/
def fourPointLeadingCoeff (d_10 d_id : ℂ) : ℂ :=
  d_10 / d_id

theorem fourPointLeadingCoeff_def (d_10 d_id : ℂ) :
    fourPointLeadingCoeff d_10 d_id = d_10 / d_id := rfl

/-- Four-point conformal bootstrap relation (`\label{ex1}`, line 527):
$$A = \left(\frac{C_{(1,0)(1,0)(1,0)}}{n(\beta)}\right)^2,$$
expressing the ratio $A = d_{V_{(1,0)}}^{(s)} / d_{V_{(0,1-\beta^2)}}^{(s)}$ as the square of the
single-loop three-point amplitude $C_{(1,0)(1,0)(1,0)} / n(\beta)$. -/
def BootstrapFourPointConjecture (β : ℝ) (d_10 d_id : ℂ) : Prop :=
  fourPointLeadingCoeff d_10 d_id =
    (structureConstant β twoLegWatermelon twoLegWatermelon twoLegWatermelon /
      loopFugacity (β : ℂ)) ^ 2

theorem bootstrapFourPointConjecture_iff (β : ℝ) (d_10 d_id : ℂ) :
    BootstrapFourPointConjecture β d_10 d_id ↔
      fourPointLeadingCoeff d_10 d_id =
        (structureConstant β twoLegWatermelon twoLegWatermelon twoLegWatermelon /
          loopFugacity (β : ℂ)) ^ 2 := Iff.rfl

/-- Clearing the identity-channel normalization $d_{V_{(0,1-\beta^2)}}^{(s)} \neq 0$ in
`BootstrapFourPointConjecture`. -/
theorem bootstrapFourPointConjecture_iff_mul {β : ℝ} {d_10 d_id : ℂ} (hid : d_id ≠ 0) :
    BootstrapFourPointConjecture β d_10 d_id ↔
      d_10 = d_id *
        (structureConstant β twoLegWatermelon twoLegWatermelon twoLegWatermelon /
          loopFugacity (β : ℂ)) ^ 2 := by
  rw [bootstrapFourPointConjecture_iff, fourPointLeadingCoeff_def, div_eq_iff hid, mul_comm]

/-- Extracting the squared three-point structure constant $C_{(1,0)(1,0)(1,0)}^2$ from the
four-point bootstrap coefficient $A$ when $n(\beta) \neq 0$. -/
theorem structureConstant_twoLeg_sq_of_bootstrap {β : ℝ} {d_10 d_id : ℂ}
    (hboot : BootstrapFourPointConjecture β d_10 d_id) (hn : loopFugacity (β : ℂ) ≠ 0) :
    (structureConstant β twoLegWatermelon twoLegWatermelon twoLegWatermelon) ^ 2 =
      fourPointLeadingCoeff d_10 d_id * (loopFugacity (β : ℂ)) ^ 2 := by
  rw [bootstrapFourPointConjecture_iff] at hboot
  rw [hboot, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hn)]

end ConformalBootstrap

end Papers.arxiv_2604_05503
