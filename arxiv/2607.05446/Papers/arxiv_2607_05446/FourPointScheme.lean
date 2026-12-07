module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassan Ugail, Alfonso Carriazo, "A
   Heisenberg Subdivision Scheme with Central Smoothness Loss", arXiv:2607.05446 (v1),
   https://arxiv.org/abs/2607.05446. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.Topology.Algebra.Ring.Real

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Four-Point Subdivision Operator and Its Derived Schemes

This module defines the classical interpolatory four-point subdivision operator $L_4(\omega)$ on
bi-infinite real sequences $\mathbb{Z} \to \mathbb{R}$, its forward difference operator $\Delta$,
the first-difference scheme $D_1(\omega)$, the scaled derived operator $S(\omega) = 2 D_1(\omega)$,
the second-difference scheme $D_2(\omega)$, and dyadic piecewise-linear interpolants in the
segment-unit parametrisation $t = i \cdot 2^{-k}$.

## Main declarations

* `Papers.arxiv_2607_05446.fwdDiff`, `Papers.arxiv_2607_05446.sndDiff`: first and second
  forward differences on $\mathbb{Z} \to \mathbb{R}$.
* `Papers.arxiv_2607_05446.fourPointOp`: the linear four-point subdivision operator $L_4(\omega)$
  with tension parameter $\omega \in \mathbb{R}$.
* `Papers.arxiv_2607_05446.diff1Op`, `Papers.arxiv_2607_05446.scaledDerivOp`,
  `Papers.arxiv_2607_05446.diff2Op`: the derived difference schemes satisfying
  $\Delta \circ L_4 = D_1 \circ \Delta$, $S = 2 D_1$, and $\Delta \circ S = D_2 \circ \Delta$.
* `Papers.arxiv_2607_05446.dyadicInterp`: dyadic piecewise-linear interpolation at level
  $k \in \mathbb{N}$ on nodes $i \cdot 2^{-k}$.

## Source correspondence

* `UgaileatlHeisenbergSubdivision.tex` (`arXiv:2607.05446v1`, Section 2):
  Eq. (2) (`fourPointOp`), Eq. (3) (`diff1Op`), Eq. (4) (`scaledDerivOp`),
  and Eq. (5) (`diff2Op`).
-/

public section

namespace Papers.arxiv_2607_05446

open Filter Topology

noncomputable section

/-! ### Forward difference operators on bi-infinite sequences -/

/-- Forward first difference $(\Delta u)_i = u_{i+1} - u_i$ on bi-infinite sequences. -/
def fwdDiff (u : ℤ → ℝ) (i : ℤ) : ℝ :=
  u (i + 1) - u i

/-- Pointwise evaluation of `fwdDiff`. -/
@[grind =]
theorem fwdDiff_apply (u : ℤ → ℝ) (i : ℤ) : fwdDiff u i = u (i + 1) - u i := by rfl

/-- Forward first difference of the zero sequence vanishes. -/
theorem fwdDiff_zero (i : ℤ) : fwdDiff (fun _ ↦ 0) i = 0 := by simp [fwdDiff_apply]

/-- Forward first difference is additive. -/
theorem fwdDiff_add (u v : ℤ → ℝ) (i : ℤ) :
    fwdDiff (fun j ↦ u j + v j) i = fwdDiff u i + fwdDiff v i := by
  simp only [fwdDiff_apply]; ring

/-- Forward first difference commutes with scalar multiplication. -/
theorem fwdDiff_smul (c : ℝ) (u : ℤ → ℝ) (i : ℤ) :
    fwdDiff (fun j ↦ c * u j) i = c * fwdDiff u i := by
  simp only [fwdDiff_apply]; ring

/-- Forward second difference $(\Delta^2 u)_i = u_{i+2} - 2 u_{i+1} + u_i$. -/
def sndDiff (u : ℤ → ℝ) (i : ℤ) : ℝ :=
  u (i + 2) - 2 * u (i + 1) + u i

/-- Pointwise evaluation of `sndDiff`. -/
@[grind =]
theorem sndDiff_apply (u : ℤ → ℝ) (i : ℤ) : sndDiff u i = u (i + 2) - 2 * u (i + 1) + u i := by
  rfl

/-- The second difference equals the first difference of the first difference. -/
theorem sndDiff_eq_fwdDiff_fwdDiff (u : ℤ → ℝ) (i : ℤ) :
    sndDiff u i = fwdDiff (fwdDiff u) i := by
  have h1 : i + 1 + 1 = i + 2 := by ring
  simp only [sndDiff_apply, fwdDiff_apply, h1]; ring

/-- Forward second difference is additive. -/
theorem sndDiff_add (u v : ℤ → ℝ) (i : ℤ) :
    sndDiff (fun j ↦ u j + v j) i = sndDiff u i + sndDiff v i := by
  simp only [sndDiff_apply]; ring

/-- Forward second difference commutes with scalar multiplication. -/
theorem sndDiff_smul (c : ℝ) (u : ℤ → ℝ) (i : ℤ) :
    sndDiff (fun j ↦ c * u j) i = c * sndDiff u i := by
  simp only [sndDiff_apply]; ring

/-! ### Four-point subdivision operator and derived difference operators -/

/-- Even/odd evaluation rule for the four-point subdivision operator $L_4(\omega)$. -/
def fourPointFun (ω : ℝ) (u : ℤ → ℝ) (n : ℤ) : ℝ :=
  if Even n then
    u (n / 2)
  else
    let i := (n - 1) / 2;
    (-ω) * u (i - 1) + (1 / 2 + ω) * u i + (1 / 2 + ω) * u (i + 1) - ω * u (i + 2)

/-- Even-node interpolation property $(L_4(\omega) u)_{2i} = u_i$. -/
@[simp, grind =]
theorem fourPointFun_two_mul (ω : ℝ) (u : ℤ → ℝ) (i : ℤ) :
    fourPointFun ω u (2 * i) = u i := by
  have hev : Even (2 * i) := even_two_mul i
  simp [fourPointFun, hev]

/-- Odd-node insertion rule $(L_4(\omega) u)_{2i+1}$. -/
@[simp, grind =]
theorem fourPointFun_two_mul_add_one (ω : ℝ) (u : ℤ → ℝ) (i : ℤ) :
    fourPointFun ω u (2 * i + 1) =
      (-ω) * u (i - 1) + (1 / 2 + ω) * u i + (1 / 2 + ω) * u (i + 1) - ω * u (i + 2) := by
  have hodd : ¬ Even (2 * i + 1) := by
    rw [Int.not_even_iff_odd]
    exact odd_two_mul_add_one i
  simp [fourPointFun, hodd]

/-- The four-point subdivision operator $L_4(\omega)$ as an $\mathbb{R}$-linear map on
$\mathbb{Z} \to \mathbb{R}$. -/
def fourPointOp (ω : ℝ) : (ℤ → ℝ) →ₗ[ℝ] (ℤ → ℝ) where
  toFun := fourPointFun ω
  map_add' u v := by
    ext n
    rcases Int.even_or_odd' n with ⟨i, rfl | rfl⟩
    · simp
    · simp; ring
  map_smul' c u := by
    ext n
    rcases Int.even_or_odd' n with ⟨i, rfl | rfl⟩
    · simp
    · simp; ring

/-- Evaluation of `fourPointOp` at an even index $2i$. -/
@[simp]
theorem fourPointOp_even (ω : ℝ) (u : ℤ → ℝ) (i : ℤ) :
    fourPointOp ω u (2 * i) = u i :=
  fourPointFun_two_mul ω u i

/-- Evaluation of `fourPointOp` at an odd index $2i+1$. -/
@[simp]
theorem fourPointOp_odd (ω : ℝ) (u : ℤ → ℝ) (i : ℤ) :
    fourPointOp ω u (2 * i + 1) =
      (-ω) * u (i - 1) + (1 / 2 + ω) * u i + (1 / 2 + ω) * u (i + 1) - ω * u (i + 2) :=
  fourPointFun_two_mul_add_one ω u i

/-- Iterated four-point subdivision preserves the origin value $(L_4(\omega)^k u)_0 = u_0$. -/
@[simp]
theorem iterate_fourPointOp_zero (ω : ℝ) (k : ℕ) (u : ℤ → ℝ) :
    ((fourPointOp ω)^[k] u) 0 = u 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h0 : (0 : ℤ) = 2 * 0 := by norm_num
    rw [Function.iterate_succ_apply', h0, fourPointOp_even, ← h0, ih]

/-- Iterated four-point subdivision preserves dyadic ancestor values
$(L_4(\omega)^{k+1} u)_{2i} = (L_4(\omega)^k u)_i$. -/
@[simp]
theorem iterate_fourPointOp_succ_two_mul (ω : ℝ) (k : ℕ) (u : ℤ → ℝ) (i : ℤ) :
    ((fourPointOp ω)^[k + 1] u) (2 * i) = ((fourPointOp ω)^[k] u) i := by
  rw [Function.iterate_succ_apply', fourPointOp_even]

/-- Even/odd evaluation rule for the first-difference scheme $D_1(\omega)$. -/
def diff1Fun (ω : ℝ) (v : ℤ → ℝ) (n : ℤ) : ℝ :=
  if Even n then
    let i := n / 2;
    ω * v (i - 1) + (1 / 2) * v i - ω * v (i + 1)
  else
    let i := (n - 1) / 2;
    (-ω) * v (i - 1) + (1 / 2) * v i + ω * v (i + 1)

/-- Even-index formula for `diff1Fun`. -/
@[simp, grind =]
theorem diff1Fun_two_mul (ω : ℝ) (v : ℤ → ℝ) (i : ℤ) :
    diff1Fun ω v (2 * i) = ω * v (i - 1) + (1 / 2) * v i - ω * v (i + 1) := by
  have hev : Even (2 * i) := even_two_mul i
  simp [diff1Fun, hev]

/-- Odd-index formula for `diff1Fun`. -/
@[simp, grind =]
theorem diff1Fun_two_mul_add_one (ω : ℝ) (v : ℤ → ℝ) (i : ℤ) :
    diff1Fun ω v (2 * i + 1) = (-ω) * v (i - 1) + (1 / 2) * v i + ω * v (i + 1) := by
  have hodd : ¬ Even (2 * i + 1) := by
    rw [Int.not_even_iff_odd]
    exact odd_two_mul_add_one i
  simp [diff1Fun, hodd]

/-- The first-difference scheme $D_1(\omega)$ acting on $v = \Delta u$. -/
def diff1Op (ω : ℝ) : (ℤ → ℝ) →ₗ[ℝ] (ℤ → ℝ) where
  toFun := diff1Fun ω
  map_add' u v := by
    ext n
    rcases Int.even_or_odd' n with ⟨i, rfl | rfl⟩ <;> simp <;> ring
  map_smul' c u := by
    ext n
    rcases Int.even_or_odd' n with ⟨i, rfl | rfl⟩ <;> simp <;> ring

/-- Even-index formula for $D_1(\omega)$. -/
@[simp]
theorem diff1Op_even (ω : ℝ) (v : ℤ → ℝ) (i : ℤ) :
    diff1Op ω v (2 * i) = ω * v (i - 1) + (1 / 2) * v i - ω * v (i + 1) :=
  diff1Fun_two_mul ω v i

/-- Odd-index formula for $D_1(\omega)$. -/
@[simp]
theorem diff1Op_odd (ω : ℝ) (v : ℤ → ℝ) (i : ℤ) :
    diff1Op ω v (2 * i + 1) = (-ω) * v (i - 1) + (1 / 2) * v i + ω * v (i + 1) :=
  diff1Fun_two_mul_add_one ω v i

/-- Exact intertwining $\Delta (L_4(\omega) u) = D_1(\omega) (\Delta u)$. -/
theorem fwdDiff_fourPointOp (ω : ℝ) (u : ℤ → ℝ) (n : ℤ) :
    fwdDiff (fourPointOp ω u) n = diff1Op ω (fwdDiff u) n := by
  have h1 : ∀ i : ℤ, i - 1 + 1 = i := fun i ↦ by ring
  have h3 : ∀ i : ℤ, i + 1 + 1 = i + 2 := fun i ↦ by ring
  rcases Int.even_or_odd' n with ⟨i, rfl | rfl⟩
  · simp only [fwdDiff_apply, fourPointOp_even, fourPointOp_odd, diff1Op_even]
    rw [h1, h3]; ring
  · have h2 : 2 * i + 1 + 1 = 2 * (i + 1) := by ring
    simp only [fwdDiff_apply, h2, fourPointOp_even, fourPointOp_odd, diff1Op_odd]
    rw [h1, h3]; ring

/-- The scaled derived operator $S(\omega) = 2 D_1(\omega)$ governing scaled first differences. -/
def scaledDerivOp (ω : ℝ) : (ℤ → ℝ) →ₗ[ℝ] (ℤ → ℝ) :=
  (2 : ℝ) • diff1Op ω

/-- Pointwise evaluation of `scaledDerivOp`. -/
theorem scaledDerivOp_apply (ω : ℝ) (e : ℤ → ℝ) (n : ℤ) :
    scaledDerivOp ω e n = 2 * diff1Op ω e n := by rfl

/-- Even-index formula for $S(\omega)$. -/
@[simp]
theorem scaledDerivOp_even (ω : ℝ) (e : ℤ → ℝ) (i : ℤ) :
    scaledDerivOp ω e (2 * i) = 2 * ω * e (i - 1) + e i - 2 * ω * e (i + 1) := by
  simp only [scaledDerivOp, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, diff1Op_even]
  ring

/-- Odd-index formula for $S(\omega)$. -/
@[simp]
theorem scaledDerivOp_odd (ω : ℝ) (e : ℤ → ℝ) (i : ℤ) :
    scaledDerivOp ω e (2 * i + 1) = (-2) * ω * e (i - 1) + e i + 2 * ω * e (i + 1) := by
  simp only [scaledDerivOp, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, diff1Op_odd]
  ring

/-- $S(\omega)$ reproduces constant sequences. -/
theorem scaledDerivOp_const (ω c : ℝ) (n : ℤ) :
    scaledDerivOp ω (fun _ ↦ c) n = c := by
  rcases Int.even_or_odd' n with ⟨i, rfl | rfl⟩
  · rw [scaledDerivOp_even]; ring
  · rw [scaledDerivOp_odd]; ring

/-- $S(\omega)$ preserves the supremum amplitude of the alternating sequence $\chi_i = (-1)^i$,
showing that $S(\omega)$ is not a contraction. -/
theorem scaledDerivOp_alt (ω : ℝ) (n : ℤ) :
    scaledDerivOp ω (fun i : ℤ ↦ (-1 : ℝ) ^ i) n = (-1 : ℝ) ^ (n / 2) := by
  rcases Int.even_or_odd' n with ⟨i, rfl | rfl⟩
  · have hdiv : (2 * i) / 2 = i := by omega
    rw [scaledDerivOp_even, hdiv]
    have hm : (-1 : ℝ) ^ (i - 1) = -((-1 : ℝ) ^ i) := by
      have hi : i = (i - 1) + 1 := by ring
      conv_rhs => rw [hi, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_one]
      ring
    have hp : (-1 : ℝ) ^ (i + 1) = -((-1 : ℝ) ^ i) := by
      rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_one]; ring
    rw [hm, hp]; ring
  · have hdiv : (2 * i + 1) / 2 = i := by omega
    rw [scaledDerivOp_odd, hdiv]
    have hm : (-1 : ℝ) ^ (i - 1) = -((-1 : ℝ) ^ i) := by
      have hi : i = (i - 1) + 1 := by ring
      conv_rhs => rw [hi, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_one]
      ring
    have hp : (-1 : ℝ) ^ (i + 1) = -((-1 : ℝ) ^ i) := by
      rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_one]; ring
    rw [hm, hp]; ring

/-- Scaled first differences evolve by $S(\omega)$ under four-point subdivision:
$2^{k+1} \Delta(L_4^{k+1} u) = S(\omega)(2^k \Delta(L_4^k u))$. -/
theorem scaled_fwdDiff_iterate_fourPointOp (ω : ℝ) (k : ℕ) (u : ℤ → ℝ) (n : ℤ) :
    (2 : ℝ) ^ (k + 1) * fwdDiff ((fourPointOp ω)^[k + 1] u) n =
      scaledDerivOp ω (fun i ↦ (2 : ℝ) ^ k * fwdDiff ((fourPointOp ω)^[k] u) i) n := by
  rw [Function.iterate_succ_apply', fwdDiff_fourPointOp]
  have hlin : diff1Op ω (fun i ↦ (2 : ℝ) ^ k * fwdDiff ((fourPointOp ω)^[k] u) i) n =
      (2 : ℝ) ^ k * diff1Op ω (fwdDiff ((fourPointOp ω)^[k] u)) n := by
    have hsmul : (fun i ↦ (2 : ℝ) ^ k * fwdDiff ((fourPointOp ω)^[k] u) i) =
        ((2 : ℝ) ^ k) • fwdDiff ((fourPointOp ω)^[k] u) := rfl
    rw [hsmul, map_smul, Pi.smul_apply, smul_eq_mul]
  simp only [scaledDerivOp, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, hlin, pow_succ']
  ring

/-- Even/odd evaluation rule for the second-difference scheme $D_2(\omega)$. -/
def diff2Fun (ω : ℝ) (h : ℤ → ℝ) (n : ℤ) : ℝ :=
  if Even n then
    let i := n / 2;
    4 * ω * h (i - 1) + 4 * ω * h i
  else
    let i := (n - 1) / 2;
    (-2) * ω * h (i - 1) + (1 - 4 * ω) * h i - 2 * ω * h (i + 1)

/-- Even-index formula for `diff2Fun`. -/
@[simp, grind =]
theorem diff2Fun_two_mul (ω : ℝ) (h : ℤ → ℝ) (i : ℤ) :
    diff2Fun ω h (2 * i) = 4 * ω * h (i - 1) + 4 * ω * h i := by
  have hev : Even (2 * i) := even_two_mul i
  simp [diff2Fun, hev]

/-- Odd-index formula for `diff2Fun`. -/
@[simp, grind =]
theorem diff2Fun_two_mul_add_one (ω : ℝ) (h : ℤ → ℝ) (i : ℤ) :
    diff2Fun ω h (2 * i + 1) = (-2) * ω * h (i - 1) + (1 - 4 * ω) * h i - 2 * ω * h (i + 1) := by
  have hodd : ¬ Even (2 * i + 1) := by
    rw [Int.not_even_iff_odd]
    exact odd_two_mul_add_one i
  simp [diff2Fun, hodd]

/-- The second-difference scheme $D_2(\omega)$ satisfying $\Delta \circ S = D_2 \circ \Delta$. -/
def diff2Op (ω : ℝ) : (ℤ → ℝ) →ₗ[ℝ] (ℤ → ℝ) where
  toFun := diff2Fun ω
  map_add' u v := by
    ext n
    rcases Int.even_or_odd' n with ⟨i, rfl | rfl⟩ <;> simp <;> ring
  map_smul' c u := by
    ext n
    rcases Int.even_or_odd' n with ⟨i, rfl | rfl⟩ <;> simp <;> ring

/-- Even-index formula for $D_2(\omega)$. -/
@[simp]
theorem diff2Op_even (ω : ℝ) (h : ℤ → ℝ) (i : ℤ) :
    diff2Op ω h (2 * i) = 4 * ω * h (i - 1) + 4 * ω * h i :=
  diff2Fun_two_mul ω h i

/-- Odd-index formula for $D_2(\omega)$. -/
@[simp]
theorem diff2Op_odd (ω : ℝ) (h : ℤ → ℝ) (i : ℤ) :
    diff2Op ω h (2 * i + 1) = (-2) * ω * h (i - 1) + (1 - 4 * ω) * h i - 2 * ω * h (i + 1) :=
  diff2Fun_two_mul_add_one ω h i

/-- Exact intertwining $\Delta (S(\omega) e) = D_2(\omega) (\Delta e)$. -/
theorem fwdDiff_scaledDerivOp (ω : ℝ) (e : ℤ → ℝ) (n : ℤ) :
    fwdDiff (scaledDerivOp ω e) n = diff2Op ω (fwdDiff e) n := by
  have h1 : ∀ i : ℤ, i - 1 + 1 = i := fun i ↦ by ring
  have h3 : ∀ i : ℤ, i + 1 + 1 = i + 2 := fun i ↦ by ring
  have h4 : ∀ i : ℤ, i + 1 - 1 = i := fun i ↦ by ring
  rcases Int.even_or_odd' n with ⟨i, rfl | rfl⟩
  · simp only [fwdDiff_apply, scaledDerivOp_even, scaledDerivOp_odd, diff2Op_even]
    rw [h1]; ring
  · have h2 : 2 * i + 1 + 1 = 2 * (i + 1) := by ring
    simp only [fwdDiff_apply, h2, scaledDerivOp_even, scaledDerivOp_odd, diff2Op_odd]
    rw [h1, h3, h4]; ring

/-- Pointwise $\ell^\infty$ bound for one step of $D_1(1/16)$ with factor $5/8$. -/
theorem abs_diff1Op_one_sixteenth_le {v : ℤ → ℝ} {B : ℝ} (hv : ∀ i, |v i| ≤ B) (n : ℤ) :
    |diff1Op (1 / 16) v n| ≤ (5 / 8) * B := by
  rcases Int.even_or_odd' n with ⟨i, rfl | rfl⟩
  · rw [diff1Op_even]
    calc
      |(1 / 16 : ℝ) * v (i - 1) + (1 / 2) * v i - (1 / 16) * v (i + 1)|
        ≤ |(1 / 16 : ℝ) * v (i - 1) + (1 / 2) * v i| + |(1 / 16 : ℝ) * v (i + 1)| := abs_sub _ _
      _ ≤ |(1 / 16 : ℝ) * v (i - 1)| + |(1 / 2 : ℝ) * v i| + |(1 / 16 : ℝ) * v (i + 1)| := by
        linarith [abs_add_le ((1 / 16 : ℝ) * v (i - 1)) ((1 / 2 : ℝ) * v i)]
      _ = (1 / 16) * |v (i - 1)| + (1 / 2) * |v i| + (1 / 16) * |v (i + 1)| := by
        simp [abs_mul]
      _ ≤ (1 / 16) * B + (1 / 2) * B + (1 / 16) * B := by
        linarith [hv (i - 1), hv i, hv (i + 1)]
      _ = (5 / 8) * B := by ring
  · rw [diff1Op_odd]
    calc
      |(-(1 / 16 : ℝ)) * v (i - 1) + (1 / 2) * v i + (1 / 16) * v (i + 1)|
        ≤ |(-(1 / 16 : ℝ)) * v (i - 1) + (1 / 2) * v i| + |(1 / 16 : ℝ) * v (i + 1)| :=
        abs_add_le _ _
      _ ≤ |(-(1 / 16 : ℝ)) * v (i - 1)| + |(1 / 2 : ℝ) * v i| + |(1 / 16 : ℝ) * v (i + 1)| := by
        linarith [abs_add_le ((-(1 / 16 : ℝ)) * v (i - 1)) ((1 / 2 : ℝ) * v i)]
      _ = (1 / 16) * |v (i - 1)| + (1 / 2) * |v i| + (1 / 16) * |v (i + 1)| := by
        simp [abs_mul]
      _ ≤ (1 / 16) * B + (1 / 2) * B + (1 / 16) * B := by
        linarith [hv (i - 1), hv i, hv (i + 1)]
      _ = (5 / 8) * B := by ring

/-- Pointwise $\ell^\infty$ bound for one step of $D_2(1/16)$ with factor $1$. -/
theorem abs_diff2Op_one_sixteenth_le {h : ℤ → ℝ} {B : ℝ} (hh : ∀ i, |h i| ≤ B) (n : ℤ) :
    |diff2Op (1 / 16) h n| ≤ B := by
  have hB : 0 ≤ B := le_trans (abs_nonneg (h 0)) (hh 0)
  rcases Int.even_or_odd' n with ⟨i, rfl | rfl⟩
  · rw [diff2Op_even]
    have h1 : 4 * (1 / 16 : ℝ) * h (i - 1) + 4 * (1 / 16) * h i =
        (1 / 4) * h (i - 1) + (1 / 4) * h i := by ring
    rw [h1]
    calc
      |(1 / 4 : ℝ) * h (i - 1) + (1 / 4) * h i|
        ≤ |(1 / 4 : ℝ) * h (i - 1)| + |(1 / 4 : ℝ) * h i| := abs_add_le _ _
      _ = (1 / 4) * |h (i - 1)| + (1 / 4) * |h i| := by simp [abs_mul]
      _ ≤ (1 / 4) * B + (1 / 4) * B := by linarith [hh (i - 1), hh i]
      _ ≤ B := by linarith
  · rw [diff2Op_odd]
    have h1 :
        (-2) * (1 / 16 : ℝ) * h (i - 1) + (1 - 4 * (1 / 16)) * h i - 2 * (1 / 16) * h (i + 1) =
          (-(1 / 8)) * h (i - 1) + (3 / 4) * h i - (1 / 8) * h (i + 1) := by ring
    rw [h1]
    calc
      |(-(1 / 8 : ℝ)) * h (i - 1) + (3 / 4) * h i - (1 / 8) * h (i + 1)|
        ≤ |(-(1 / 8 : ℝ)) * h (i - 1) + (3 / 4) * h i| + |(1 / 8 : ℝ) * h (i + 1)| := abs_sub _ _
      _ ≤ |(-(1 / 8 : ℝ)) * h (i - 1)| + |(3 / 4 : ℝ) * h i| + |(1 / 8 : ℝ) * h (i + 1)| := by
        linarith [abs_add_le ((-(1 / 8 : ℝ)) * h (i - 1)) ((3 / 4 : ℝ) * h i)]
      _ = (1 / 8) * |h (i - 1)| + (3 / 4) * |h i| + (1 / 8) * |h (i + 1)| := by
        simp [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]
      _ ≤ (1 / 8) * B + (3 / 4) * B + (1 / 8) * B := by linarith [hh (i - 1), hh i, hh (i + 1)]
      _ = B := by ring

/-! ### Dyadic piecewise-linear interpolants -/

/-- Dyadic piecewise-linear interpolant of a sequence $u : \mathbb{Z} \to \mathbb{R}$ at level
$k \in \mathbb{N}$ in the segment-unit parametrisation $t = i \cdot 2^{-k}$. -/
def dyadicInterp (k : ℕ) (u : ℤ → ℝ) (t : ℝ) : ℝ :=
  let s := t * (2 : ℝ) ^ k
  let i := ⌊s⌋
  u i + (s - (i : ℝ)) * (u (i + 1) - u i)

/-- Evaluation of `dyadicInterp k u` on a dyadic cell $[i \cdot 2^{-k}, (i+1) \cdot 2^{-k})$. -/
theorem dyadicInterp_of_mem_Ico {k : ℕ} {u : ℤ → ℝ} {i : ℤ} {t : ℝ}
    (ht1 : (i : ℝ) * (2 : ℝ)⁻¹ ^ k ≤ t) (ht2 : t < ((i + 1 : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ k) :
    dyadicInterp k u t = u i + (t * (2 : ℝ) ^ k - (i : ℝ)) * (u (i + 1) - u i) := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hfl : ⌊t * (2 : ℝ) ^ k⌋ = i := by
    rw [Int.floor_eq_iff]
    constructor
    · have h1 := mul_le_mul_of_nonneg_right ht1 hpow.le
      rwa [mul_assoc, ← mul_pow, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
        one_pow, mul_one] at h1
    · have h2 := mul_lt_mul_of_pos_right ht2 hpow
      rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
        one_pow, mul_one] at h2
      exact_mod_cast h2
  simp [dyadicInterp, hfl]

/-- Evaluation of `dyadicInterp k u` on the closed dyadic cell
$[i \cdot 2^{-k}, (i+1) \cdot 2^{-k}]$. -/
theorem dyadicInterp_of_mem_Icc {k : ℕ} {u : ℤ → ℝ} {i : ℤ} {t : ℝ}
    (ht1 : (i : ℝ) * (2 : ℝ)⁻¹ ^ k ≤ t) (ht2 : t ≤ ((i + 1 : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ k) :
    dyadicInterp k u t = u i + (t * (2 : ℝ) ^ k - (i : ℝ)) * (u (i + 1) - u i) := by
  rcases eq_or_lt_of_le ht2 with rfl | hlt
  · simp [dyadicInterp]
  · exact dyadicInterp_of_mem_Ico ht1 hlt

/-- At dyadic nodes $t = i \cdot 2^{-k}$, `dyadicInterp k u` reproduces $u_i$. -/
theorem dyadicInterp_node (k : ℕ) (u : ℤ → ℝ) (i : ℤ) :
    dyadicInterp k u ((i : ℝ) * (2 : ℝ)⁻¹ ^ k) = u i := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  rw [dyadicInterp_of_mem_Ico le_rfl (mul_lt_mul_of_pos_right
    (by exact_mod_cast Int.lt_succ i) (by positivity))]
  have hmul : (i : ℝ) * (2 : ℝ)⁻¹ ^ k * (2 : ℝ) ^ k = (i : ℝ) := by
    rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow, mul_one]
  rw [hmul]; ring

/-- At dyadic half-nodes $(2i+1) \cdot 2^{-(k+1)}$, `dyadicInterp k u` takes the midpoint value
$\frac{1}{2}(u_i + u_{i+1})$. -/
theorem dyadicInterp_half_node (k : ℕ) (u : ℤ → ℝ) (i : ℤ) :
    dyadicInterp k u (((2 * i + 1 : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ (k + 1)) =
      (u i + u (i + 1)) / 2 := by
  have ht1 : (i : ℝ) * (2 : ℝ)⁻¹ ^ k ≤ ((2 * i + 1 : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ (k + 1) := by
    rw [pow_succ', ← mul_assoc]
    have h1 : (i : ℝ) ≤ ((2 * i + 1 : ℤ) : ℝ) * (2 : ℝ)⁻¹ := by push_cast; linarith
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have ht2 : ((2 * i + 1 : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ (k + 1) ≤
      ((i + 1 : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ k := by
    rw [pow_succ', ← mul_assoc]
    have h2 : ((2 * i + 1 : ℤ) : ℝ) * (2 : ℝ)⁻¹ ≤ ((i + 1 : ℤ) : ℝ) := by push_cast; linarith
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  rw [dyadicInterp_of_mem_Icc ht1 ht2]
  have hmul : ((2 * i + 1 : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ (k + 1) * (2 : ℝ) ^ k = (i : ℝ) + 1 / 2 := by
    rw [pow_succ', ← mul_assoc, mul_assoc (((2 * i + 1 : ℤ) : ℝ) * (2 : ℝ)⁻¹),
      ← mul_pow, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow, mul_one]
    push_cast; ring
  rw [hmul]; ring

/-- Every dyadic piecewise-linear interpolant `dyadicInterp k u` is continuous on $\mathbb{R}$. -/
theorem continuous_dyadicInterp (k : ℕ) (u : ℤ → ℝ) : Continuous (dyadicInterp k u) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  let m : ℤ := ⌊t₀ * (2 : ℝ) ^ k⌋
  have hinv_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k := by positivity
  have hm_le : (m : ℝ) * (2 : ℝ)⁻¹ ^ k ≤ t₀ := by
    have h1 := mul_le_mul_of_nonneg_right (Int.floor_le (t₀ * (2 : ℝ) ^ k)) hinv_pos.le
    rwa [mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow, mul_one] at h1
  have hm_lt : t₀ < ((m + 1 : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ k := by
    have hfl : t₀ * (2 : ℝ) ^ k < ((m + 1 : ℤ) : ℝ) := by
      push_cast; exact Int.lt_floor_add_one (t₀ * (2 : ℝ) ^ k)
    have h2 := mul_lt_mul_of_pos_right hfl hinv_pos
    rwa [mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow, mul_one] at h2
  let fL : ℝ → ℝ := fun t ↦ u (m - 1) + (t * (2 : ℝ) ^ k - ((m - 1 : ℤ) : ℝ)) * (u m - u (m - 1))
  let fR : ℝ → ℝ := fun t ↦ u m + (t * (2 : ℝ) ^ k - (m : ℝ)) * (u (m + 1) - u m)
  have hfL_cont : Continuous fL := by
    dsimp [fL]
    exact continuous_const.add
      (((continuous_id.mul continuous_const).sub continuous_const).mul continuous_const)
  have hfR_cont : Continuous fR := by
    dsimp [fR]
    exact continuous_const.add
      (((continuous_id.mul continuous_const).sub continuous_const).mul continuous_const)
  have hpatch : ContinuousOn (dyadicInterp k u)
      (Set.Icc (((m - 1 : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ k) (((m + 1 : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ k)) := by
    have hm_sub : ((m - 1 : ℤ) : ℝ) ≤ (m : ℝ) := by push_cast; linarith
    have hm_add : (m : ℝ) ≤ ((m + 1 : ℤ) : ℝ) := by push_cast; linarith
    have hunion :
        Set.Icc (((m - 1 : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ k) (((m + 1 : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ k) =
          Set.Icc (((m - 1 : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ k) ((m : ℝ) * (2 : ℝ)⁻¹ ^ k) ∪
            Set.Icc ((m : ℝ) * (2 : ℝ)⁻¹ ^ k) (((m + 1 : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ k) :=
      (Set.Icc_union_Icc_eq_Icc (mul_le_mul_of_nonneg_right hm_sub hinv_pos.le)
        (mul_le_mul_of_nonneg_right hm_add hinv_pos.le)).symm
    rw [hunion]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · refine hfL_cont.continuousOn.congr fun t ht ↦ ?_
      have hm1 : ((m - 1 + 1 : ℤ) : ℝ) = (m : ℝ) := by push_cast; ring
      have hm1' : m - 1 + 1 = m := by ring
      rw [dyadicInterp_of_mem_Icc ht.1 (by simpa [hm1] using ht.2), hm1']
    · exact hfR_cont.continuousOn.congr fun t ht ↦ dyadicInterp_of_mem_Icc ht.1 ht.2
  have hmem : Set.Icc (((m - 1 : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ k) (((m + 1 : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ k) ∈
      𝓝 t₀ := by
    have hm_sub_lt : ((m - 1 : ℤ) : ℝ) < (m : ℝ) := by push_cast; linarith
    refine Filter.mem_of_superset (Ioo_mem_nhds ?_ hm_lt) Set.Ioo_subset_Icc_self
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hm_sub_lt hinv_pos) hm_le
  exact hpatch.continuousAt hmem

/-- Global supremum bound on `dyadicInterp k u` in terms of nodal bounds. -/
theorem abs_dyadicInterp_le {k : ℕ} {u : ℤ → ℝ} {B : ℝ} (hu : ∀ i, |u i| ≤ B) (t : ℝ) :
    |dyadicInterp k u t| ≤ B := by
  let s := t * (2 : ℝ) ^ k
  let i := ⌊s⌋
  have hs1 : 0 ≤ s - (i : ℝ) := sub_nonneg.mpr (Int.floor_le s)
  have hs2 : s - (i : ℝ) ≤ 1 := by linarith [Int.lt_floor_add_one s]
  have hcomb : dyadicInterp k u t = (1 - (s - (i : ℝ))) * u i + (s - (i : ℝ)) * u (i + 1) := by
    dsimp [dyadicInterp, s, i]; ring
  rw [hcomb]
  calc
    |(1 - (s - (i : ℝ))) * u i + (s - (i : ℝ)) * u (i + 1)|
      ≤ |(1 - (s - (i : ℝ))) * u i| + |(s - (i : ℝ)) * u (i + 1)| := abs_add_le _ _
    _ = (1 - (s - (i : ℝ))) * |u i| + (s - (i : ℝ)) * |u (i + 1)| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hs1]
    _ ≤ (1 - (s - (i : ℝ))) * B + (s - (i : ℝ)) * B := by
      nlinarith [hu i, hu (i + 1)]
    _ = B := by ring

/-- Pointwise comparison between `dyadicInterp k u t` and its left cell value
$u_{\lfloor t 2^k \rfloor}$. -/
theorem abs_dyadicInterp_sub_floor_le {k : ℕ} {u : ℤ → ℝ} {D : ℝ}
    (hd : ∀ i, |fwdDiff u i| ≤ D) (t : ℝ) :
    |dyadicInterp k u t - u ⌊t * (2 : ℝ) ^ k⌋| ≤ D := by
  let s := t * (2 : ℝ) ^ k
  let i := ⌊s⌋
  have hs1 : 0 ≤ s - (i : ℝ) := sub_nonneg.mpr (Int.floor_le s)
  have hs2 : s - (i : ℝ) ≤ 1 := by linarith [Int.lt_floor_add_one s]
  have heq : dyadicInterp k u t - u i = (s - (i : ℝ)) * fwdDiff u i := by
    simp [dyadicInterp, s, i, fwdDiff_apply]
  rw [heq, abs_mul, abs_of_nonneg hs1]
  nlinarith [hd i, abs_nonneg (fwdDiff u i)]

/-- Maximum principle for the difference of two consecutive dyadic interpolants:
$\sup_{t \in \mathbb{R}} |\mathrm{interp}_{k+1}(v)(t) - \mathrm{interp}_k(u)(t)|$ is achieved at the
level-$(k+1)$ dyadic nodes. -/
theorem abs_dyadicInterp_succ_sub_le {k : ℕ} {u v : ℤ → ℝ} {M : ℝ}
    (heven : ∀ i : ℤ, |v (2 * i) - u i| ≤ M)
    (hodd : ∀ i : ℤ, |v (2 * i + 1) - (u i + u (i + 1)) / 2| ≤ M) (t : ℝ) :
    |dyadicInterp (k + 1) v t - dyadicInterp k u t| ≤ M := by
  let s := t * (2 : ℝ) ^ (k + 1)
  let m := ⌊s⌋
  have hs1 : 0 ≤ s - (m : ℝ) := sub_nonneg.mpr (Int.floor_le s)
  have hs2 : s - (m : ℝ) ≤ 1 := by linarith [Int.lt_floor_add_one s]
  have hinv_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (k + 1) := by positivity
  have hm_le : (m : ℝ) * (2 : ℝ)⁻¹ ^ (k + 1) ≤ t := by
    have h1 := mul_le_mul_of_nonneg_right (Int.floor_le s) hinv_pos.le
    rwa [mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow, mul_one] at h1
  have hm_le' : t ≤ ((m + 1 : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ (k + 1) := by
    have hfl : s ≤ ((m + 1 : ℤ) : ℝ) := by push_cast; exact (Int.lt_floor_add_one s).le
    have h2 := mul_le_mul_of_nonneg_right hfl hinv_pos.le
    rwa [mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow, mul_one] at h2
  have hv_eq : dyadicInterp (k + 1) v t =
      (1 - (s - (m : ℝ))) * v m + (s - (m : ℝ)) * v (m + 1) := by
    have h1 : dyadicInterp (k + 1) v t = v m + (s - (m : ℝ)) * (v (m + 1) - v m) := rfl
    linarith
  have hu_eq : dyadicInterp k u t =
      (1 - (s - (m : ℝ))) * dyadicInterp k u ((m : ℝ) * (2 : ℝ)⁻¹ ^ (k + 1)) +
        (s - (m : ℝ)) * dyadicInterp k u (((m + 1 : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ (k + 1)) := by
    rcases Int.even_or_odd' m with ⟨i, hm_eq | hm_eq⟩
    · have hcell1 : (i : ℝ) * (2 : ℝ)⁻¹ ^ k ≤ t := by
        calc
          (i : ℝ) * (2 : ℝ)⁻¹ ^ k = ((2 * i : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ (k + 1) := by
            rw [pow_succ', ← mul_assoc]; push_cast; ring
          _ = (m : ℝ) * (2 : ℝ)⁻¹ ^ (k + 1) := by rw [hm_eq]
          _ ≤ t := hm_le
      have hcell2 : t ≤ ((i + 1 : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ k := by
        calc
          t ≤ ((m + 1 : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ (k + 1) := hm_le'
          _ = ((2 * i + 1 : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ (k + 1) := by rw [hm_eq]
          _ ≤ ((i + 1 : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ k := by
            rw [pow_succ', ← mul_assoc]
            exact mul_le_mul_of_nonneg_right (by push_cast; linarith) (by positivity)
      rw [dyadicInterp_of_mem_Icc hcell1 hcell2, hm_eq]
      have hn0 : ((2 * i : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ (k + 1) = (i : ℝ) * (2 : ℝ)⁻¹ ^ k := by
        rw [pow_succ', ← mul_assoc]; push_cast; ring
      rw [hn0, dyadicInterp_node, dyadicInterp_half_node]
      have hs_eq : t * (2 : ℝ) ^ k - (i : ℝ) = (s - ((2 * i : ℤ) : ℝ)) / 2 := by
        dsimp [s]; rw [pow_succ']; push_cast; ring
      rw [hs_eq]; ring
    · have hcell1 : (i : ℝ) * (2 : ℝ)⁻¹ ^ k ≤ t := by
        calc
          (i : ℝ) * (2 : ℝ)⁻¹ ^ k ≤ ((2 * i + 1 : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ (k + 1) := by
            rw [pow_succ', ← mul_assoc]
            exact mul_le_mul_of_nonneg_right (by push_cast; linarith) (by positivity)
          _ = (m : ℝ) * (2 : ℝ)⁻¹ ^ (k + 1) := by rw [hm_eq]
          _ ≤ t := hm_le
      have hcell2 : t ≤ ((i + 1 : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ k := by
        calc
          t ≤ ((m + 1 : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ (k + 1) := hm_le'
          _ = ((2 * i + 1 + 1 : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ (k + 1) := by rw [hm_eq]
          _ = ((i + 1 : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ k := by
            rw [pow_succ', ← mul_assoc]; push_cast; ring
      rw [dyadicInterp_of_mem_Icc hcell1 hcell2, hm_eq]
      have hn1 : ((2 * i + 1 + 1 : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ (k + 1) =
          ((i + 1 : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ k := by
        rw [pow_succ', ← mul_assoc]; push_cast; ring
      rw [dyadicInterp_half_node, hn1, dyadicInterp_node]
      have hs_eq : t * (2 : ℝ) ^ k - (i : ℝ) = (1 + (s - ((2 * i + 1 : ℤ) : ℝ))) / 2 := by
        dsimp [s]; rw [pow_succ']; push_cast; ring
      rw [hs_eq]; ring
  have hnode : ∀ r : ℤ, |v r - dyadicInterp k u ((r : ℝ) * (2 : ℝ)⁻¹ ^ (k + 1))| ≤ M := by
    intro r
    rcases Int.even_or_odd' r with ⟨j, rfl | rfl⟩
    · have hn0 : ((2 * j : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ (k + 1) = (j : ℝ) * (2 : ℝ)⁻¹ ^ k := by
        rw [pow_succ', ← mul_assoc]; push_cast; ring
      rw [hn0, dyadicInterp_node]
      exact heven j
    · rw [dyadicInterp_half_node]
      exact hodd j
  rw [hv_eq, hu_eq]
  have hdiff_eq :
      ((1 - (s - (m : ℝ))) * v m + (s - (m : ℝ)) * v (m + 1)) -
        ((1 - (s - (m : ℝ))) * dyadicInterp k u ((m : ℝ) * (2 : ℝ)⁻¹ ^ (k + 1)) +
          (s - (m : ℝ)) * dyadicInterp k u (((m + 1 : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ (k + 1))) =
      (1 - (s - (m : ℝ))) * (v m - dyadicInterp k u ((m : ℝ) * (2 : ℝ)⁻¹ ^ (k + 1))) +
        (s - (m : ℝ)) *
          (v (m + 1) - dyadicInterp k u (((m + 1 : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ (k + 1))) := by
    ring
  rw [hdiff_eq]
  calc
    |(1 - (s - (m : ℝ))) * (v m - dyadicInterp k u ((m : ℝ) * (2 : ℝ)⁻¹ ^ (k + 1))) +
        (s - (m : ℝ)) *
          (v (m + 1) - dyadicInterp k u (((m + 1 : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ (k + 1)))|
      ≤ |(1 - (s - (m : ℝ))) * (v m - dyadicInterp k u ((m : ℝ) * (2 : ℝ)⁻¹ ^ (k + 1)))| +
          |(s - (m : ℝ)) *
            (v (m + 1) - dyadicInterp k u (((m + 1 : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ (k + 1)))| :=
        abs_add_le _ _
    _ = (1 - (s - (m : ℝ))) * |v m - dyadicInterp k u ((m : ℝ) * (2 : ℝ)⁻¹ ^ (k + 1))| +
          (s - (m : ℝ)) *
            |v (m + 1) - dyadicInterp k u (((m + 1 : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ (k + 1))| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hs1]
    _ ≤ (1 - (s - (m : ℝ))) * M + (s - (m : ℝ)) * M := by
        nlinarith [hnode m, hnode (m + 1)]
    _ = M := by ring

end

end Papers.arxiv_2607_05446
