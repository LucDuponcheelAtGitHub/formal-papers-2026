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

public import Mathlib.Data.Int.ModEq
public import Mathlib.LinearAlgebra.Vandermonde
public import Papers.arxiv_2602_09137.PerturbationHierarchy

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Higher-Order Harmonic Cascade and DNS Series Extraction

Formalization of the perturbation harmonic-support cascade (Appendices B and Figure 13) and
higher-order DNS extraction identities (Appendix J) of Dušan Božić, Anubhav Dwivedi, and
Mihailo R. Jovanović (`arXiv:2602.09137v3`), under standard Lean axioms.

## Main declarations

* Harmonic parity & mode cascade: `harmonicSupport`, `mem_harmonicSupport_iff`,
  `harmonicSupport_odd_parity`, `harmonicSupport_even_parity`,
  `zero_streak_notMem_harmonicSupport_of_odd`, `oblique_notMem_harmonicSupport_of_even`,
  `mem_harmonicSupport_two`, `mem_harmonicSupport_three`, `mem_harmonicSupport_four`,
  `fourierMode`, `fourierGrad`, `fourierConvect`, `complexConvection`,
  `complexConvection_fourierMode`, `complexConvection_fourierMode_int`.
* DNS series extraction: `dnsEvenExtractMatrix`, `det_dnsEvenExtractMatrix`,
  `dns_extract_even_order_iff`, `dns_extract_even_matrix_iff`, `dns_extract_third_order_iff`.

## Source correspondence

* Appendix B (`\label{app.terms-eval}`, `\label{eq.4th-O-response}`, Figure 13) and Appendix J
  (`\label{app.dns-higher-order}`, `\label{eq.dns-Opes4}`) of `arXiv:2602.09137v3`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2602_09137

open Complex

/-! ### Section 1: Harmonic Parity Cascade and Fourier Mode Addition -/

section HarmonicCascade

/-- Normalized wavenumber-multiplier support `(p, q) ∈ ℤ × ℤ` generated at perturbation order
`n` from the fundamental oblique-wave modes `(±1, ±1)`. -/
def harmonicSupport : ℕ → Finset (ℤ × ℤ)
  | 0 => ∅
  | 1 => {(1, 1), (1, -1), (-1, 1), (-1, -1)}
  | n + 2 =>
    (Finset.Icc 1 (n + 1)).attach.biUnion fun r ↦
      (harmonicSupport r.1 ×ˢ harmonicSupport (n + 2 - r.1)).image fun ab ↦ ab.1 + ab.2
termination_by n => n
decreasing_by
  · exact Nat.lt_succ_of_le (Finset.mem_Icc.mp r.2).2
  · have hr := (Finset.mem_Icc.mp r.2).1; omega

/-- The order-zero harmonic support is empty. -/
@[simp]
theorem harmonicSupport_zero : harmonicSupport 0 = ∅ := by
  rw [harmonicSupport]

/-- The first-order harmonic support consists of the four oblique modes `(±1, ±1)`. -/
@[simp]
theorem harmonicSupport_one :
    harmonicSupport 1 = {(1, 1), (1, -1), (-1, 1), (-1, -1)} := by
  rw [harmonicSupport]

/-- Membership characterization for `harmonicSupport n` when `n ≥ 2` as pairwise mode sums. -/
theorem mem_harmonicSupport_of_two_le {n : ℕ} (hn : 2 ≤ n) (z : ℤ × ℤ) :
    z ∈ harmonicSupport n ↔
      ∃ r ∈ Finset.Icc 1 (n - 1),
        ∃ a ∈ harmonicSupport r, ∃ b ∈ harmonicSupport (n - r), a + b = z := by
  match n with
  | 0 => omega
  | 1 => omega
  | k + 2 =>
    rw [harmonicSupport]
    simp only [Finset.mem_biUnion, Finset.mem_attach, true_and,
      Finset.mem_image, Finset.mem_product, Subtype.exists]
    constructor
    · rintro ⟨r, hr, ⟨a, b⟩, ⟨ha, hb⟩, hab⟩
      exact ⟨r, hr, a, ha, b, hb, hab⟩
    · rintro ⟨r, hr, a, ha, b, hb, hab⟩
      exact ⟨r, hr, (a, b), ⟨ha, hb⟩, hab⟩

private lemma int_abs_le_one_and_mod_two {a : ℤ} :
    (|a| ≤ 1 ∧ a ≡ 1 [ZMOD 2]) ↔ (a = 1 ∨ a = -1) := by
  rw [Int.ModEq, abs_le]
  omega

/-- Exact parity and box-bound characterization of `harmonicSupport n` for all `n ≥ 1`: a pair
`(a, b)` lies in `harmonicSupport n` if and only if `|a| ≤ n`, `|b| ≤ n`, and both `a` and `b`
are congruent to `n` modulo `2`. -/
theorem mem_harmonicSupport_iff {n : ℕ} (hn : 1 ≤ n) {a b : ℤ} :
    (a, b) ∈ harmonicSupport n ↔
      |a| ≤ (n : ℤ) ∧ |b| ≤ (n : ℤ) ∧ a ≡ (n : ℤ) [ZMOD 2] ∧ b ≡ (n : ℤ) [ZMOD 2] := by
  induction n using Nat.strong_induction_on generalizing a b with
  | ind n ih =>
    rcases eq_or_lt_of_le hn with rfl | hn2
    · simp only [harmonicSupport_one, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
        Nat.cast_one]
      rw [show (|a| ≤ (1 : ℤ) ∧ |b| ≤ (1 : ℤ) ∧ a ≡ (1 : ℤ) [ZMOD 2] ∧
          b ≡ (1 : ℤ) [ZMOD 2]) ↔
          ((|a| ≤ (1 : ℤ) ∧ a ≡ (1 : ℤ) [ZMOD 2]) ∧
           (|b| ≤ (1 : ℤ) ∧ b ≡ (1 : ℤ) [ZMOD 2])) by tauto,
        int_abs_le_one_and_mod_two, int_abs_le_one_and_mod_two]
      tauto
    · have hn_ge : 2 ≤ n := hn2
      rw [mem_harmonicSupport_of_two_le hn_ge]
      constructor
      · rintro ⟨r, hr, ⟨a₁, b₁⟩, ha₁, ⟨a₂, b₂⟩, ha₂, hsum⟩
        have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
        have hrn : r ≤ n - 1 := (Finset.mem_Icc.mp hr).2
        have hr_lt : r < n := by omega
        have hnr1 : 1 ≤ n - r := by omega
        have hnr_lt : n - r < n := by omega
        obtain ⟨ha1_bd, hb1_bd, ha1_mod, hb1_mod⟩ := (ih r hr_lt hr1).mp ha₁
        obtain ⟨ha2_bd, hb2_bd, ha2_mod, hb2_mod⟩ := (ih (n - r) hnr_lt hnr1).mp ha₂
        have ha_eq : a₁ + a₂ = a := congrArg Prod.fst hsum
        have hb_eq : b₁ + b₂ = b := congrArg Prod.snd hsum
        have hn_cast : (r : ℤ) + ((n - r : ℕ) : ℤ) = (n : ℤ) := by omega
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [← ha_eq]; exact (abs_add_le a₁ a₂).trans (by omega)
        · rw [← hb_eq]; exact (abs_add_le b₁ b₂).trans (by omega)
        · rw [← ha_eq, ← hn_cast]; exact ha1_mod.add ha2_mod
        · rw [← hb_eq, ← hn_cast]; exact hb1_mod.add hb2_mod
      · rintro ⟨ha_bd, hb_bd, ha_mod, hb_mod⟩
        let a₁ : ℤ := if 0 ≤ a then 1 else -1
        let b₁ : ℤ := if 0 ≤ b then 1 else -1
        have ha1_mem : (a₁, b₁) ∈ harmonicSupport 1 := by
          dsimp [a₁, b₁]; split_ifs <;> simp
        have hnr1 : 1 ≤ n - 1 := by omega
        have hnr_lt : n - 1 < n := by omega
        have ha_bd' : -(n : ℤ) ≤ a ∧ a ≤ n := abs_le.mp ha_bd
        have hb_bd' : -(n : ℤ) ≤ b ∧ b ≤ n := abs_le.mp hb_bd
        have ha2_bd : |a - a₁| ≤ ((n - 1 : ℕ) : ℤ) := by
          dsimp [a₁]; rw [abs_le]; split_ifs <;> omega
        have hb2_bd : |b - b₁| ≤ ((n - 1 : ℕ) : ℤ) := by
          dsimp [b₁]; rw [abs_le]; split_ifs <;> omega
        have ha1_mod : a₁ ≡ (1 : ℤ) [ZMOD 2] := by
          dsimp [a₁]; rw [Int.ModEq]; split_ifs <;> omega
        have hb1_mod : b₁ ≡ (1 : ℤ) [ZMOD 2] := by
          dsimp [b₁]; rw [Int.ModEq]; split_ifs <;> omega
        have ha2_mod : a - a₁ ≡ ((n - 1 : ℕ) : ℤ) [ZMOD 2] := by
          have hsub := ha_mod.sub ha1_mod
          rwa [show (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) by omega] at hsub
        have hb2_mod : b - b₁ ≡ ((n - 1 : ℕ) : ℤ) [ZMOD 2] := by
          have hsub := hb_mod.sub hb1_mod
          rwa [show (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) by omega] at hsub
        have ha2_mem : (a - a₁, b - b₁) ∈ harmonicSupport (n - 1) :=
          (ih (n - 1) hnr_lt hnr1).mpr ⟨ha2_bd, hb2_bd, ha2_mod, hb2_mod⟩
        refine ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, (a₁, b₁), ha1_mem,
          (a - a₁, b - b₁), ha2_mem, ?_⟩
        ext <;> simp

/-- Every harmonic generated at an odd perturbation order has odd streamwise and spanwise
multipliers. -/
theorem harmonicSupport_odd_parity {n : ℕ} (hn : Odd n) {a b : ℤ}
    (h : (a, b) ∈ harmonicSupport n) : Odd a ∧ Odd b := by
  have hn1 : 1 ≤ n := by obtain ⟨k, rfl⟩ := hn; omega
  obtain ⟨-, -, ha, hb⟩ := (mem_harmonicSupport_iff hn1).mp h
  rw [Int.ModEq] at ha hb
  obtain ⟨k, rfl⟩ := hn
  rw [Int.odd_iff, Int.odd_iff]
  omega

/-- Every harmonic generated at an even perturbation order `n ≥ 1` has even streamwise and
spanwise multipliers. -/
theorem harmonicSupport_even_parity {n : ℕ} (hn1 : 1 ≤ n) (hn : Even n) {a b : ℤ}
    (h : (a, b) ∈ harmonicSupport n) : Even a ∧ Even b := by
  obtain ⟨-, -, ha, hb⟩ := (mem_harmonicSupport_iff hn1).mp h
  rw [Int.ModEq] at ha hb
  obtain ⟨k, rfl⟩ := hn
  rw [Int.even_iff, Int.even_iff]
  omega

/-- Streamwise-constant modes `(0, b)` (including mean-flow modifications `(0, 0)` and streaks
`(0, 2k)`) never occur at odd perturbation orders. -/
theorem zero_streak_notMem_harmonicSupport_of_odd {n : ℕ} (hn : Odd n) (b : ℤ) :
    (0, b) ∉ harmonicSupport n := by
  intro h
  have ha := (harmonicSupport_odd_parity hn h).1
  rw [Int.odd_iff] at ha
  omega

/-- Modes with an odd multiplier component (in particular oblique fundamentals `(±1, ±1)`) never
occur at even perturbation orders. -/
theorem oblique_notMem_harmonicSupport_of_even {n : ℕ} (hn : Even n) {a b : ℤ}
    (hodd : Odd a ∨ Odd b) : (a, b) ∉ harmonicSupport n := by
  intro h
  rcases eq_or_ne n 0 with rfl | hn0
  · simp at h
  have hpar := harmonicSupport_even_parity (Nat.pos_of_ne_zero hn0) hn h
  rcases hodd with ha | hb
  · rw [Int.odd_iff] at ha; have he := Int.even_iff.mp hpar.1; omega
  · rw [Int.odd_iff] at hb; have he := Int.even_iff.mp hpar.2; omega

/-- Second-order harmonic support equals `{-2, 0, 2} × {-2, 0, 2}`. -/
theorem mem_harmonicSupport_two (a b : ℤ) :
    (a, b) ∈ harmonicSupport 2 ↔
      a ∈ ({-2, 0, 2} : Finset ℤ) ∧ b ∈ ({-2, 0, 2} : Finset ℤ) := by
  rw [mem_harmonicSupport_iff (by omega), abs_le, abs_le, Int.ModEq, Int.ModEq]
  simp only [Nat.cast_ofNat, Finset.mem_insert, Finset.mem_singleton]
  omega

/-- All third-order harmonics `(±1, ±1)`, `(±1, ±3)`, `(±3, ±1)`, `(±3, ±3)` lie in
`harmonicSupport 3`. -/
theorem mem_harmonicSupport_three {a b : ℤ}
    (ha : a ∈ ({-3, -1, 1, 3} : Finset ℤ)) (hb : b ∈ ({-3, -1, 1, 3} : Finset ℤ)) :
    (a, b) ∈ harmonicSupport 3 := by
  rw [mem_harmonicSupport_iff (by omega), abs_le, abs_le, Int.ModEq, Int.ModEq]
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  omega

/-- All fourth-order harmonics `(0, 0)`, `(0, ±2)`, `(±2, 0)`, `(0, ±4)`, `(±4, 0)`,
`(±2, ±2)`, `(±2, ±4)`, `(±4, ±2)`, `(±4, ±4)` lie in `harmonicSupport 4`. -/
theorem mem_harmonicSupport_four {a b : ℤ}
    (ha : a ∈ ({-4, -2, 0, 2, 4} : Finset ℤ)) (hb : b ∈ ({-4, -2, 0, 2, 4} : Finset ℤ)) :
    (a, b) ∈ harmonicSupport 4 := by
  rw [mem_harmonicSupport_iff (by omega), abs_le, abs_le, Int.ModEq, Int.ModEq]
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  omega

/-- Spatial complex Fourier mode `x ↦ a(y) exp(i (k_x x + k_z z))` on `ℝ³`. -/
def fourierMode (k : ℝ × ℝ) (a : ℝ → Fin 3 → ℂ)
    (x : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℂ :=
  fun j ↦ a (x 1) j * Complex.exp (Complex.I * (k.1 * x 0 + k.2 * x 2 : ℂ))

/-- Evaluation of `fourierMode` at coordinate `j`. -/
@[simp, grind =]
theorem fourierMode_apply (k : ℝ × ℝ) (a : ℝ → Fin 3 → ℂ)
    (x : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    fourierMode k a x j =
      a (x 1) j * Complex.exp (Complex.I * (k.1 * x 0 + k.2 * x 2 : ℂ)) := rfl

/-- Complex Fourier-space gradient operator `∇_k u(y) = [i k_x u(y), ∂_y u(y), i k_z u(y)]`. -/
def fourierGrad (k : ℝ × ℝ) (u : ℝ → ℂ) (y : ℝ) : Fin 3 → ℂ :=
  ![Complex.I * k.1 * u y, deriv u y, Complex.I * k.2 * u y]

/-- Evaluation of `fourierGrad` at each spatial index. -/
@[simp, grind =]
theorem fourierGrad_apply (k : ℝ × ℝ) (u : ℝ → ℂ) (y : ℝ) :
    fourierGrad k u y = ![Complex.I * k.1 * u y, deriv u y, Complex.I * k.2 * u y] := rfl

/-- Fourier-space directional convection `(u₁ · ∇_{k₂}) u₂(y)`. -/
def fourierConvect (k₂ : ℝ × ℝ) (u₁ u₂ : ℝ → Fin 3 → ℂ) (y : ℝ) : Fin 3 → ℂ :=
  fun j ↦ ∑ m : Fin 3, u₁ y m * fourierGrad k₂ (fun s ↦ u₂ s j) y m

/-- Evaluation of `fourierConvect` at component `j`. -/
@[simp, grind =]
theorem fourierConvect_apply (k₂ : ℝ × ℝ) (u₁ u₂ : ℝ → Fin 3 → ℂ) (y : ℝ) (j : Fin 3) :
    fourierConvect k₂ u₁ u₂ y j =
      ∑ m : Fin 3, u₁ y m * fourierGrad k₂ (fun s ↦ u₂ s j) y m := rfl

/-- Complex spatial directional convection `(f₁ · ∇) f₂(x)` on `EuclideanSpace ℝ (Fin 3)`. -/
def complexConvection (f₁ f₂ : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℂ)
    (x : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℂ :=
  ∑ m : Fin 3, f₁ x m • fderiv ℝ f₂ x (EuclideanSpace.single m (1 : ℝ))

/-- Evaluation of `complexConvection` at `x`. -/
@[simp, grind =]
theorem complexConvection_apply (f₁ f₂ : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℂ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    complexConvection f₁ f₂ x =
      ∑ m : Fin 3, f₁ x m • fderiv ℝ f₂ x (EuclideanSpace.single m (1 : ℝ)) := rfl

private noncomputable def phaseLinearMap (k : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ :=
  (Complex.I * (k.1 : ℂ)) • (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) 0)) +
  (Complex.I * (k.2 : ℂ)) • (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) 2))

private lemma phaseLinearMap_apply (k : ℝ × ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    phaseLinearMap k w = Complex.I * (k.1 * w 0 + k.2 * w 2 : ℂ) := by
  have h0 : EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) w = w 0 := rfl
  have h2 : EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) w = w 2 := rfl
  simp only [phaseLinearMap, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul, h0, h2]
  ring

private lemma hasFDerivAt_fourierMode (k : ℝ × ℝ) (b : ℝ → Fin 3 → ℂ)
    (x : EuclideanSpace ℝ (Fin 3))
    (hb : ∀ j : Fin 3, DifferentiableAt ℝ (fun s ↦ b s j) (x 1)) :
    HasFDerivAt (fourierMode k b)
      (ContinuousLinearMap.pi fun j ↦
        (Complex.exp (phaseLinearMap k x) •
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).smulRight
            (deriv (fun s ↦ b s j) (x 1)))) +
        (b (x 1) j * Complex.exp (phaseLinearMap k x)) • phaseLinearMap k) x := by
  have hθ_fd : HasFDerivAt (fun w ↦ phaseLinearMap k w) (phaseLinearMap k) x :=
    (phaseLinearMap k).hasFDerivAt
  have hexp_fd : HasFDerivAt (fun w ↦ Complex.exp (phaseLinearMap k w))
      (Complex.exp (phaseLinearMap k x) • phaseLinearMap k) x :=
    hθ_fd.cexp
  rw [hasFDerivAt_pi]
  intro j
  have hby : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 3) ↦ b (w 1) j)
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).smulRight (deriv (fun s ↦ b s j) (x 1))) x := by
    have hp1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 1)
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) x := by
      simpa using (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt
    have hcomp := (hb j).hasDerivAt.hasFDerivAt.comp x hp1
    exact hcomp.congr_fderiv <| by
      ext v
      have hv1 : EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) v = v 1 := rfl
      simp [ContinuousLinearMap.smulRight_apply, Complex.real_smul, hv1]
  have hprod := hby.mul hexp_fd
  have hfun : ((fun w : EuclideanSpace ℝ (Fin 3) ↦ b (w 1) j) *
      fun w ↦ Complex.exp (phaseLinearMap k w)) = fun w ↦ fourierMode k b w j := by
    ext w
    simp [fourierMode_apply, phaseLinearMap_apply]
  rw [hfun] at hprod
  convert hprod using 1
  ext v
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  ring

/-- `fourierMode k b` is Fréchet differentiable at `x` whenever `b` is differentiable at `x 1`. -/
lemma differentiableAt_fourierMode (k : ℝ × ℝ) (b : ℝ → Fin 3 → ℂ)
    (x : EuclideanSpace ℝ (Fin 3))
    (hb : ∀ j : Fin 3, DifferentiableAt ℝ (fun s ↦ b s j) (x 1)) :
    DifferentiableAt ℝ (fourierMode k b) x :=
  (hasFDerivAt_fourierMode k b x hb).differentiableAt

/-- Directional `fderiv` of `fourierMode k b` along standard basis vector `e_m`. -/
lemma fderiv_fourierMode_single (k : ℝ × ℝ) (b : ℝ → Fin 3 → ℂ)
    (x : EuclideanSpace ℝ (Fin 3))
    (hb : ∀ j : Fin 3, DifferentiableAt ℝ (fun s ↦ b s j) (x 1)) (m j : Fin 3) :
    fderiv ℝ (fourierMode k b) x (EuclideanSpace.single m (1 : ℝ)) j =
      fourierGrad k (fun s ↦ b s j) (x 1) m *
        Complex.exp (Complex.I * (k.1 * x 0 + k.2 * x 2 : ℂ)) := by
  have hfd := (hasFDerivAt_fourierMode k b x hb).fderiv
  rw [hfd]
  have h1s : ∀ n : Fin 3,
      EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) (EuclideanSpace.single n (1 : ℝ)) =
        if n = 1 then 1 else 0 := fun n ↦ by fin_cases n <;> rfl
  simp only [ContinuousLinearMap.pi_apply, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, h1s, phaseLinearMap_apply,
    PiLp.single_apply, smul_eq_mul, Complex.real_smul]
  fin_cases m <;> simp [fourierGrad_apply] <;> ring

/-- Directional convection of two spatial Fourier modes adds their horizontal wavenumbers and
reduces to the Fourier-space directional-convection operator on the wall-normal profiles. -/
theorem complexConvection_fourierMode (k₁ k₂ : ℝ × ℝ) (a b : ℝ → Fin 3 → ℂ)
    (x : EuclideanSpace ℝ (Fin 3))
    (hb : ∀ j : Fin 3, DifferentiableAt ℝ (fun s ↦ b s j) (x 1)) :
    complexConvection (fourierMode k₁ a) (fourierMode k₂ b) x =
      fourierMode (k₁.1 + k₂.1, k₁.2 + k₂.2) (fourierConvect k₂ a b) x := by
  ext j
  simp only [complexConvection, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    fderiv_fourierMode_single k₂ b x hb, fourierMode_apply, fourierConvect_apply]
  have hexp_mul :
      Complex.exp (Complex.I * (k₁.1 * x 0 + k₁.2 * x 2 : ℂ)) *
        Complex.exp (Complex.I * (k₂.1 * x 0 + k₂.2 * x 2 : ℂ)) =
      Complex.exp (Complex.I * ((k₁.1 + k₂.1 : ℝ) * x 0 + (k₁.2 + k₂.2 : ℝ) * x 2 : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [← hexp_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  ring

/-- Integer-harmonic mode-addition law for spatial Fourier directional convection. -/
theorem complexConvection_fourierMode_int (p₁ q₁ p₂ q₂ : ℤ) (kx kz : ℝ)
    (a b : ℝ → Fin 3 → ℂ) (x : EuclideanSpace ℝ (Fin 3))
    (hb : ∀ j : Fin 3, DifferentiableAt ℝ (fun s ↦ b s j) (x 1)) :
    complexConvection (fourierMode ((p₁ : ℝ) * kx, (q₁ : ℝ) * kz) a)
      (fourierMode ((p₂ : ℝ) * kx, (q₂ : ℝ) * kz) b) x =
      fourierMode (((p₁ + p₂ : ℤ) : ℝ) * kx, ((q₁ + q₂ : ℤ) : ℝ) * kz)
        (fourierConvect ((p₂ : ℝ) * kx, (q₂ : ℝ) * kz) a b) x := by
  have h := complexConvection_fourierMode ((p₁ : ℝ) * kx, (q₁ : ℝ) * kz)
    ((p₂ : ℝ) * kx, (q₂ : ℝ) * kz) a b x hb
  refine h.trans ?_
  congr 1
  ext <;> push_cast <;> ring

end HarmonicCascade

/-! ### Section 2: Higher-Order Perturbation Responses Extracted from DNS -/

section DnsExtraction

/-- Two-amplitude scaling matrix `[[ε₁², ε₁⁴], [ε₂², ε₂⁴]]` used to extract `O(ε²)` and
`O(ε⁴)` responses from two DNS runs. -/
def dnsEvenExtractMatrix (ε₁ ε₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![ε₁ ^ 2, ε₁ ^ 4], ![ε₂ ^ 2, ε₂ ^ 4]]

/-- Factorization of `dnsEvenExtractMatrix` as a diagonal row scaling of the `2 × 2` Vandermonde
matrix at `![ε₁², ε₂²]`. -/
theorem dnsEvenExtractMatrix_eq_diagonal_mul_vandermonde (ε₁ ε₂ : ℝ) :
    dnsEvenExtractMatrix ε₁ ε₂ =
      Matrix.diagonal ![ε₁ ^ 2, ε₂ ^ 2] * Matrix.vandermonde ![ε₁ ^ 2, ε₂ ^ 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dnsEvenExtractMatrix, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.vandermonde_apply] <;>
    ring

/-- Determinant of the `2 × 2` Vandermonde matrix. -/
theorem det_vandermonde_two (v₀ v₁ : ℝ) :
    (Matrix.vandermonde ![v₀, v₁]).det = v₁ - v₀ := by
  rw [Matrix.det_vandermonde, Fin.prod_univ_two]
  have h0 : Finset.Ioi (0 : Fin 2) = {1} := by decide
  have h1 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
  simp [h0, h1]

/-- Exact determinant `ε₁² ε₂² (ε₂² - ε₁²)` of `dnsEvenExtractMatrix` via
`Matrix.det_vandermonde`. -/
theorem det_dnsEvenExtractMatrix (ε₁ ε₂ : ℝ) :
    (dnsEvenExtractMatrix ε₁ ε₂).det = ε₁ ^ 2 * ε₂ ^ 2 * (ε₂ ^ 2 - ε₁ ^ 2) := by
  rw [dnsEvenExtractMatrix_eq_diagonal_mul_vandermonde, Matrix.det_mul, Matrix.det_diagonal,
    det_vandermonde_two]
  simp [Fin.prod_univ_two]

/-- Invertibility criterion for `dnsEvenExtractMatrix`. -/
theorem det_dnsEvenExtractMatrix_ne_zero_iff (ε₁ ε₂ : ℝ) :
    (dnsEvenExtractMatrix ε₁ ε₂).det ≠ 0 ↔ ε₁ ≠ 0 ∧ ε₂ ≠ 0 ∧ ε₁ ^ 2 ≠ ε₂ ^ 2 := by
  rw [det_dnsEvenExtractMatrix]
  constructor
  · intro h
    refine ⟨fun h0 ↦ h (by simp [h0]), fun h0 ↦ h (by simp [h0]), fun heq ↦ h (by simp [heq])⟩
  · rintro ⟨h1, h2, hne⟩
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 h1) (pow_ne_zero 2 h2)) (sub_ne_zero.mpr hne.symm)

/-- Unique `O(ε²)` and `O(ε⁴)` extraction from two DNS responses at nonzero distinct-magnitude
forcing amplitudes `ε₁`, `ε₂` (`ε₁² ≠ ε₂²`) over any real vector space. -/
theorem dns_extract_even_order_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    {ε₁ ε₂ : ℝ} (hε₁ : ε₁ ≠ 0) (hε₂ : ε₂ ≠ 0) (hne : ε₁ ^ 2 ≠ ε₂ ^ 2)
    (u₂ u₄ u₁DNS u₂DNS : V) :
    (ε₁ ^ 2 • u₂ + ε₁ ^ 4 • u₄ = u₁DNS ∧ ε₂ ^ 2 • u₂ + ε₂ ^ 4 • u₄ = u₂DNS) ↔
      (u₂ = (ε₁ ^ 2 * ε₂ ^ 2 * (ε₂ ^ 2 - ε₁ ^ 2))⁻¹ •
          (ε₂ ^ 4 • u₁DNS - ε₁ ^ 4 • u₂DNS) ∧
       u₄ = (ε₁ ^ 2 * ε₂ ^ 2 * (ε₂ ^ 2 - ε₁ ^ 2))⁻¹ •
          (ε₁ ^ 2 • u₂DNS - ε₂ ^ 2 • u₁DNS)) := by
  set d : ℝ := ε₁ ^ 2 * ε₂ ^ 2 * (ε₂ ^ 2 - ε₁ ^ 2)
  have hd : d ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hε₁) (pow_ne_zero 2 hε₂)) (sub_ne_zero.mpr hne.symm)
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · rw [← h1, ← h2]
      have hcomb : d⁻¹ • (ε₂ ^ 4 • (ε₁ ^ 2 • u₂ + ε₁ ^ 4 • u₄) -
          ε₁ ^ 4 • (ε₂ ^ 2 • u₂ + ε₂ ^ 4 • u₄)) =
          (d⁻¹ * (ε₂ ^ 4 * ε₁ ^ 2 - ε₁ ^ 4 * ε₂ ^ 2)) • u₂ +
          (d⁻¹ * (ε₂ ^ 4 * ε₁ ^ 4 - ε₁ ^ 4 * ε₂ ^ 4)) • u₄ := by
        module
      rw [hcomb]
      have hc1 : d⁻¹ * (ε₂ ^ 4 * ε₁ ^ 2 - ε₁ ^ 4 * ε₂ ^ 2) = 1 := by
        dsimp [d]; field_simp [hε₁, hε₂, sub_ne_zero.mpr hne.symm]
      have hc2 : d⁻¹ * (ε₂ ^ 4 * ε₁ ^ 4 - ε₁ ^ 4 * ε₂ ^ 4) = 0 := by ring
      rw [hc1, hc2, one_smul, zero_smul, add_zero]
    · rw [← h1, ← h2]
      have hcomb : d⁻¹ • (ε₁ ^ 2 • (ε₂ ^ 2 • u₂ + ε₂ ^ 4 • u₄) -
          ε₂ ^ 2 • (ε₁ ^ 2 • u₂ + ε₁ ^ 4 • u₄)) =
          (d⁻¹ * (ε₁ ^ 2 * ε₂ ^ 2 - ε₂ ^ 2 * ε₁ ^ 2)) • u₂ +
          (d⁻¹ * (ε₁ ^ 2 * ε₂ ^ 4 - ε₂ ^ 2 * ε₁ ^ 4)) • u₄ := by
        module
      rw [hcomb]
      have hc1 : d⁻¹ * (ε₁ ^ 2 * ε₂ ^ 2 - ε₂ ^ 2 * ε₁ ^ 2) = 0 := by ring
      have hc2 : d⁻¹ * (ε₁ ^ 2 * ε₂ ^ 4 - ε₂ ^ 2 * ε₁ ^ 4) = 1 := by
        dsimp [d]; field_simp [hε₁, hε₂, sub_ne_zero.mpr hne.symm]
      rw [hc1, hc2, zero_smul, one_smul, zero_add]
  · rintro ⟨hu2, hu4⟩
    subst hu2; subst hu4
    constructor
    · have hcomb : ε₁ ^ 2 • (d⁻¹ • (ε₂ ^ 4 • u₁DNS - ε₁ ^ 4 • u₂DNS)) +
          ε₁ ^ 4 • (d⁻¹ • (ε₁ ^ 2 • u₂DNS - ε₂ ^ 2 • u₁DNS)) =
          (d⁻¹ * (ε₁ ^ 2 * ε₂ ^ 4 - ε₁ ^ 4 * ε₂ ^ 2)) • u₁DNS +
          (d⁻¹ * (ε₁ ^ 4 * ε₁ ^ 2 - ε₁ ^ 2 * ε₁ ^ 4)) • u₂DNS := by
        module
      rw [hcomb]
      have hA : d⁻¹ * (ε₁ ^ 2 * ε₂ ^ 4 - ε₁ ^ 4 * ε₂ ^ 2) = 1 := by
        dsimp [d]; field_simp [hε₁, hε₂, sub_ne_zero.mpr hne.symm]
      have hB : d⁻¹ * (ε₁ ^ 4 * ε₁ ^ 2 - ε₁ ^ 2 * ε₁ ^ 4) = 0 := by ring
      rw [hA, hB, one_smul, zero_smul, add_zero]
    · have hcomb : ε₂ ^ 2 • (d⁻¹ • (ε₂ ^ 4 • u₁DNS - ε₁ ^ 4 • u₂DNS)) +
          ε₂ ^ 4 • (d⁻¹ • (ε₁ ^ 2 • u₂DNS - ε₂ ^ 2 • u₁DNS)) =
          (d⁻¹ * (ε₂ ^ 2 * ε₂ ^ 4 - ε₂ ^ 4 * ε₂ ^ 2)) • u₁DNS +
          (d⁻¹ * (ε₂ ^ 4 * ε₁ ^ 2 - ε₂ ^ 2 * ε₁ ^ 4)) • u₂DNS := by
        module
      rw [hcomb]
      have hA : d⁻¹ * (ε₂ ^ 2 * ε₂ ^ 4 - ε₂ ^ 4 * ε₂ ^ 2) = 0 := by ring
      have hB : d⁻¹ * (ε₂ ^ 4 * ε₁ ^ 2 - ε₂ ^ 2 * ε₁ ^ 4) = 1 := by
        dsimp [d]; field_simp [hε₁, hε₂, sub_ne_zero.mpr hne.symm]
      rw [hA, hB, zero_smul, one_smul, zero_add]

/-- Matrix-vector equivalence form of the even-order DNS extraction formula for scalar fields. -/
theorem dns_extract_even_matrix_iff {ε₁ ε₂ : ℝ} (hε₁ : ε₁ ≠ 0) (hε₂ : ε₂ ≠ 0)
    (hne : ε₁ ^ 2 ≠ ε₂ ^ 2) (u₂ u₄ u₁DNS u₂DNS : ℝ) :
    Matrix.mulVec (dnsEvenExtractMatrix ε₁ ε₂) ![u₂, u₄] = ![u₁DNS, u₂DNS] ↔
      (u₂ = (ε₁ ^ 2 * ε₂ ^ 2 * (ε₂ ^ 2 - ε₁ ^ 2))⁻¹ *
          (ε₂ ^ 4 * u₁DNS - ε₁ ^ 4 * u₂DNS) ∧
       u₄ = (ε₁ ^ 2 * ε₂ ^ 2 * (ε₂ ^ 2 - ε₁ ^ 2))⁻¹ *
          (ε₁ ^ 2 * u₂DNS - ε₂ ^ 2 * u₁DNS)) := by
  have hmv : Matrix.mulVec (dnsEvenExtractMatrix ε₁ ε₂) ![u₂, u₄] = ![u₁DNS, u₂DNS] ↔
      (ε₁ ^ 2 • u₂ + ε₁ ^ 4 • u₄ = u₁DNS ∧ ε₂ ^ 2 • u₂ + ε₂ ^ 4 • u₄ = u₂DNS) := by
    constructor
    · intro h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, dnsEvenExtractMatrix,
        Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      exact ⟨h0, h1⟩
    · rintro ⟨h0, h1⟩
      rw [smul_eq_mul, smul_eq_mul] at h0 h1
      ext i
      fin_cases i
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, dnsEvenExtractMatrix, h0]
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, dnsEvenExtractMatrix, h1]
  rw [hmv]
  simpa [smul_eq_mul] using dns_extract_even_order_iff hε₁ hε₂ hne u₂ u₄ u₁DNS u₂DNS

/-- Unique `O(ε³)` oblique-wave extraction from two DNS responses `u₁DNS = ε₁ • u₁` and
`u₂DNS = ε₂ • u₁ + ε₂³ • u₃` with `ε₁ ≠ 0` and `ε₂ ≠ 0`. -/
theorem dns_extract_third_order_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    {ε₁ ε₂ : ℝ} (hε₁ : ε₁ ≠ 0) (hε₂ : ε₂ ≠ 0) (u₁ u₃ u₁DNS u₂DNS : V) :
    (u₁DNS = ε₁ • u₁ ∧ u₂DNS = ε₂ • u₁ + ε₂ ^ 3 • u₃) ↔
      (u₁ = ε₁⁻¹ • u₁DNS ∧ u₃ = (ε₂ ^ 3)⁻¹ • u₂DNS - (ε₁ * ε₂ ^ 2)⁻¹ • u₁DNS) := by
  constructor
  · rintro ⟨h1, h2⟩
    have hu1 : u₁ = ε₁⁻¹ • u₁DNS := by
      rw [h1, smul_smul, inv_mul_cancel₀ hε₁, one_smul]
    refine ⟨hu1, ?_⟩
    calc u₃ = (ε₂ ^ 3)⁻¹ • (ε₂ ^ 3 • u₃) := by
          rw [smul_smul, inv_mul_cancel₀ (pow_ne_zero 3 hε₂), one_smul]
      _ = (ε₂ ^ 3)⁻¹ • (u₂DNS - ε₂ • u₁) := by rw [h2, add_sub_cancel_left]
      _ = (ε₂ ^ 3)⁻¹ • u₂DNS - ((ε₂ ^ 3)⁻¹ * ε₂ * ε₁⁻¹) • u₁DNS := by
          rw [smul_sub, hu1, smul_smul, smul_smul, mul_assoc]
      _ = (ε₂ ^ 3)⁻¹ • u₂DNS - (ε₁ * ε₂ ^ 2)⁻¹ • u₁DNS := by
          congr 2; field_simp [hε₁, hε₂]
  · rintro ⟨hu1, hu3⟩
    subst hu1; subst hu3
    constructor
    · rw [smul_smul, mul_inv_cancel₀ hε₁, one_smul]
    · simp only [smul_sub, smul_smul]
      have h1 : ε₂ ^ 3 * (ε₂ ^ 3)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 3 hε₂)
      have h2 : ε₂ * ε₁⁻¹ = ε₂ ^ 3 * (ε₁ * ε₂ ^ 2)⁻¹ := by
        field_simp [hε₁, hε₂]
      rw [h1, one_smul, h2]
      abel

end DnsExtraction

end Papers.arxiv_2602_09137

end
