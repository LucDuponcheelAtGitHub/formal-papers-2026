module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael J. W. Hall, "Matrices with integer
   eigenvalues for all permutations of coefficients (thanks to Pythagoras!)", arXiv:2601.01083
   (v2), https://arxiv.org/abs/2601.01083. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_01083.BasicEquations
public import Mathlib.NumberTheory.PythagoreanTriples

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Solving the Permutation Eigenvalue Equations via Pythagorean Triples

This module formalizes Section "Solving the equations via Pythagorean triples" (together with the
canonical example highlighted in the Introduction) of Michael J. W. Hall, *Matrices with integer
eigenvalues for all permutations of coefficients (thanks to Pythagoras!)* (`arXiv:2601.01083v2`,
Parabola 61(3), 2025).

## Main declarations

- `SatisfiesSumAnsatz`: the sum ansatz $a + d = b + c = t$.
- `disc_c3_to_c6_of_satisfiesSumAnsatz`: automatic satisfaction of the last four discriminant
  conditions under the sum ansatz via explicit integer witnesses.
- `satisfiesSixDiscriminants_iff_uv_of_ansatz`: reduction of `SatisfiesSixDiscriminants` under
  the sum ansatz to the pair of equations $u^2 = t^2 + 4(a-b)(b-d)$ and
  $v^2 = t^2 - 4(a-b)(b-d)$.
- `satisfiesSixDiscriminants_iff_exists_pythagoreanTriple_of_ansatz`: equivalence between
  `SatisfiesSixDiscriminants` under the sum ansatz and the existence of a Pythagorean triple
  $(r, s, t)$ satisfying $rs = 2(a - b)(b - d)$.
- `solQuad` and `IsSolParams`: general $(k, l)$ parametrization
  $\{(t \pm k \pm l) / 2\}$ with $2kl = rs$, together with both the sufficiency theorem
  `solQuad_all_perms_hasIntegerEigenvalues` and the ansatz-necessity converse
  `exists_pythagoreanTriple_solQuad_of_ansatz`.
- `triangular` and `pythagoreanTriple_parity_dvd_four`: proof that every Pythagorean triple
  $(r, s, t)$ has at least one leg of the same parity as $t$ and the other divisible by $4$.
- `canQuad`, `canQuad_all_perms_hasIntegerEigenvalues`, and
  `exists_canQuad_of_pythagoreanTriple`: canonical Pythagorean solutions and concrete examples
  for $(3, 4, 5)$ and $(5, 12, 13)$.

## Source correspondence

- Sum ansatz `\eqref{ansatz}`: `SatisfiesSumAnsatz`, `satisfiesSumAnsatz_iff`.
- Equations `\eqref{c3}`–`\eqref{c6}` and witnesses `\eqref{eig1}`:
  `sub_eq_of_satisfiesSumAnsatz`, `disc_c3_to_c6_of_satisfiesSumAnsatz`.
- Simplified equations `\eqref{y}` and `\eqref{z}`: `disc_c1_c2_eq_of_satisfiesSumAnsatz`,
  `satisfiesSixDiscriminants_iff_uv_of_ansatz`.
- Pythagorean triple reduction `\eqref{yz}` and `\eqref{py}`: `sq_sub_sq_even_factors`,
  `pythagoreanTriple_of_uv_disc_sq`, `uv_disc_sq_of_pythagoreanTriple`,
  `satisfiesSixDiscriminants_iff_exists_pythagoreanTriple_of_ansatz`.
- General parametrization `\eqref{sol}`: `solQuad`, `IsSolParams`, `two_dvd_sol_iff`,
  `solQuad_invariants`, `solQuad_all_perms_hasIntegerEigenvalues`,
  `exists_pythagoreanTriple_solQuad_of_ansatz`.
- Footnote 1 parity and divisibility-by-4 lemma: `triangular`,
  `odd_sq_sub_odd_sq_eq_eight_triangular`, `pythagoreanTriple_parity_dvd_four`.
- Canonical solution `\eqref{can}`: `canQuad`, `canQuad_all_perms_hasIntegerEigenvalues`,
  `exists_canQuad_of_pythagoreanTriple`.
- Examples `\eqref{ex}` and Introduction teaser: `canQuad_3_4_5`,
  `all_perms_hasIntegerEigenvalues_5_3_2_0`, `canQuad_5_12_13`,
  `all_perms_hasIntegerEigenvalues_12_6_7_1`, `hasIntegerEigenvalues_mat2_12_6_7_1`,
  `hasIntegerEigenvalues_mat2_6_1_7_12`.

## Formalization Notes

- In Footnote 1, for odd integers $r = 2p + 1$ and $t = 2q + 1$, the displayed identity
  $s^2 = t^2 - r^2 = 8(T_p - T_q)$ has a reversed sign in the difference of triangular numbers;
  the exact identity is $t^2 - r^2 = 8(T_q - T_p)$ (e.g., $(r, s, t) = (3, 4, 5)$ gives
  $p = 1, q = 2$ and $8(T_1 - T_2) = -16 \neq 16 = s^2$), though $8 \mid s^2$ and $4 \mid s$
  still hold.
- In Footnote 1, repeated division by $2$ terminates at opposite parities for every nonzero
  even Pythagorean triple; the trivial triple $(0, 0, 0)$ satisfies the conclusion directly.
-/

public section

namespace Papers.arxiv_2601_01083

/-! ### Sum ansatz and automatic discriminant equations -/

/-- The sum ansatz $a + d = t$ and $b + c = t$ on a four-tuple `(a, b, c, d)`. -/
def SatisfiesSumAnsatz (a b c d t : ℤ) : Prop :=
  a + d = t ∧ b + c = t

/-- Unfolding equivalence for `SatisfiesSumAnsatz`. -/
@[simp]
theorem satisfiesSumAnsatz_iff (a b c d t : ℤ) :
    SatisfiesSumAnsatz a b c d t ↔ a + d = t ∧ b + c = t :=
  Iff.rfl

/-- Scaling `(a, b, c, d, t)` by an integer `s` preserves `SatisfiesSumAnsatz`. -/
theorem satisfiesSumAnsatz_smul {a b c d t : ℤ} (s : ℤ)
    (h : SatisfiesSumAnsatz a b c d t) :
    SatisfiesSumAnsatz (s * a) (s * b) (s * c) (s * d) (s * t) := by
  rw [satisfiesSumAnsatz_iff] at h ⊢
  constructor
  · linear_combination s * h.1
  · linear_combination s * h.2

/-- Under the sum ansatz $a + d = b + c = t$, one has $a - b = c - d$ and $a - c = b - d$. -/
theorem sub_eq_of_satisfiesSumAnsatz {a b c d t : ℤ}
    (h : SatisfiesSumAnsatz a b c d t) :
    a - b = c - d ∧ a - c = b - d := by
  rw [satisfiesSumAnsatz_iff] at h
  exact ⟨by linarith, by linarith⟩

/-- Under the sum ansatz $a + d = b + c = t$, the last four discriminant-square equations are
satisfied with explicit witnesses $w = c + d$, $x = a + b$, $y = b + d$, and $z = a + c$. -/
theorem disc_c3_to_c6_of_satisfiesSumAnsatz {a b c d t : ℤ}
    (h : SatisfiesSumAnsatz a b c d t) :
    (c + d) ^ 2 = (a - b) ^ 2 + 4 * c * d ∧
    (a + b) ^ 2 = (c - d) ^ 2 + 4 * a * b ∧
    (b + d) ^ 2 = (a - c) ^ 2 + 4 * b * d ∧
    (a + c) ^ 2 = (b - d) ^ 2 + 4 * a * c := by
  obtain ⟨hab, hac⟩ := sub_eq_of_satisfiesSumAnsatz h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hab]
    ring
  · rw [← hab]
    ring
  · rw [hac]
    ring
  · rw [← hac]
    ring

/-! ### Simplification of the first two equations and Pythagorean triple reduction -/

/-- Under the sum ansatz $a + d = b + c = t$, the first two discriminant expressions simplify to
$t^2 + 4(a - b)(b - d)$ and $t^2 - 4(a - b)(b - d)$. -/
theorem disc_c1_c2_eq_of_satisfiesSumAnsatz {a b c d t : ℤ}
    (h : SatisfiesSumAnsatz a b c d t) :
    (a - d) ^ 2 + 4 * b * c = t ^ 2 + 4 * (a - b) * (b - d) ∧
    (b - c) ^ 2 + 4 * a * d = t ^ 2 - 4 * (a - b) * (b - d) := by
  rw [satisfiesSumAnsatz_iff] at h
  obtain ⟨had, hbc⟩ := h
  have hc : c = a + d - b := by linarith
  have ht : t = a + d := had.symm
  constructor
  · rw [hc, ht]
    ring
  · rw [hc, ht]
    ring

/-- Under the sum ansatz $a + d = b + c = t$, `SatisfiesSixDiscriminants a b c d` reduces to
existence of integers $u, v$ solving $u^2 = t^2 + 4(a - b)(b - d)$ and
$v^2 = t^2 - 4(a - b)(b - d)$. -/
theorem satisfiesSixDiscriminants_iff_uv_of_ansatz {a b c d t : ℤ}
    (h : SatisfiesSumAnsatz a b c d t) :
    SatisfiesSixDiscriminants a b c d ↔
      ∃ u v : ℤ,
        u ^ 2 = t ^ 2 + 4 * (a - b) * (b - d) ∧
        v ^ 2 = t ^ 2 - 4 * (a - b) * (b - d) := by
  obtain ⟨hc1, hc2⟩ := disc_c1_c2_eq_of_satisfiesSumAnsatz h
  obtain ⟨hw, hx, hy, hz⟩ := disc_c3_to_c6_of_satisfiesSumAnsatz h
  rw [satisfiesSixDiscriminants_iff]
  constructor
  · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩, _⟩
    refine ⟨u, v, ?_, ?_⟩
    · rw [← hc1]
      exact hu
    · rw [← hc2]
      exact hv
  · rintro ⟨u, v, hu, hv⟩
    refine ⟨⟨u, ?_⟩, ⟨v, ?_⟩, ⟨c + d, hw⟩, ⟨a + b, hx⟩, ⟨b + d, hy⟩, ⟨a + c, hz⟩⟩
    · rw [hc1]
      exact hu
    · rw [hc2]
      exact hv

/-- Subtracting $v^2 = t^2 - 4(a - b)(b - d)$ from $u^2 = t^2 + 4(a - b)(b - d)$ gives
$(u + v)(u - v) = 8(a - b)(b - d)$, forcing both $u + v$ and $u - v$ to be even. -/
theorem sq_sub_sq_even_factors {a b d t u v : ℤ}
    (hu : u ^ 2 = t ^ 2 + 4 * (a - b) * (b - d))
    (hv : v ^ 2 = t ^ 2 - 4 * (a - b) * (b - d)) :
    (u + v) * (u - v) = 8 * (a - b) * (b - d) ∧ 2 ∣ u + v ∧ 2 ∣ u - v := by
  have hprod : (u + v) * (u - v) = 8 * (a - b) * (b - d) := by
    linear_combination hu - hv
  have hmod : ((u + v) * (u - v)) % 2 = 0 := by
    rw [hprod, mul_assoc]
    omega
  rw [Int.mul_emod] at hmod
  have hplus : 2 ∣ u + v := by
    by_contra hp
    have hp1 : (u + v) % 2 = 1 := by omega
    have hm1 : (u - v) % 2 = 1 := by omega
    rw [hp1, hm1] at hmod
    norm_num at hmod
  have hminus : 2 ∣ u - v := by omega
  exact ⟨hprod, hplus, hminus⟩

/-- Any integer solution $(u, v)$ to $u^2 = t^2 + 4(a - b)(b - d)$ and
$v^2 = t^2 - 4(a - b)(b - d)$ yields a Pythagorean triple $(r, s, t)$ with $u = r + s$,
$v = r - s$, and $r s = 2(a - b)(b - d)$. -/
theorem pythagoreanTriple_of_uv_disc_sq {a b d t u v : ℤ}
    (hu : u ^ 2 = t ^ 2 + 4 * (a - b) * (b - d))
    (hv : v ^ 2 = t ^ 2 - 4 * (a - b) * (b - d)) :
    ∃ r s : ℤ,
      u = r + s ∧ v = r - s ∧ PythagoreanTriple r s t ∧ r * s = 2 * (a - b) * (b - d) := by
  obtain ⟨hprod, ⟨r, hr⟩, ⟨s, hs⟩⟩ := sq_sub_sq_even_factors hu hv
  have hur : u = r + s := by omega
  have hvs : v = r - s := by omega
  have hrs : r * s = 2 * (a - b) * (b - d) := by
    have h4 : 4 * (r * s) = 4 * (2 * (a - b) * (b - d)) := by
      calc
        4 * (r * s) = (2 * r) * (2 * s) := by ring
        _ = (u + v) * (u - v) := by rw [← hr, ← hs]
        _ = 8 * (a - b) * (b - d) := hprod
        _ = 4 * (2 * (a - b) * (b - d)) := by ring
    linarith
  have hpy : PythagoreanTriple r s t := by
    rw [PythagoreanTriple]
    have h2 : 2 * (r * r + s * s) = 2 * (t * t) := by
      calc
        2 * (r * r + s * s) = (r + s) ^ 2 + (r - s) ^ 2 := by ring
        _ = u ^ 2 + v ^ 2 := by rw [← hur, ← hvs]
        _ = 2 * (t * t) := by linear_combination hu + hv
    linarith
  exact ⟨r, s, hur, hvs, hpy, hrs⟩

/-- Conversely, a Pythagorean triple $(r, s, t)$ with $r s = 2(a - b)(b - d)$ produces the
explicit witnesses $u = r + s$ and $v = r - s$ solving $u^2 = t^2 + 4(a - b)(b - d)$ and
$v^2 = t^2 - 4(a - b)(b - d)$. -/
theorem uv_disc_sq_of_pythagoreanTriple {a b d r s t : ℤ}
    (hpy : PythagoreanTriple r s t) (hrs : r * s = 2 * (a - b) * (b - d)) :
    (r + s) ^ 2 = t ^ 2 + 4 * (a - b) * (b - d) ∧
    (r - s) ^ 2 = t ^ 2 - 4 * (a - b) * (b - d) := by
  have heq := hpy.eq
  constructor
  · linear_combination heq + 2 * hrs
  · linear_combination heq - 2 * hrs

/-- Under the sum ansatz $a + d = b + c = t$, `SatisfiesSixDiscriminants a b c d` holds iff
there exist integers $r, s$ forming a Pythagorean triple $(r, s, t)$ with
$r s = 2(a - b)(b - d)$. -/
theorem satisfiesSixDiscriminants_iff_exists_pythagoreanTriple_of_ansatz {a b c d t : ℤ}
    (h : SatisfiesSumAnsatz a b c d t) :
    SatisfiesSixDiscriminants a b c d ↔
      ∃ r s : ℤ, PythagoreanTriple r s t ∧ r * s = 2 * (a - b) * (b - d) := by
  rw [satisfiesSixDiscriminants_iff_uv_of_ansatz h]
  constructor
  · rintro ⟨u, v, hu, hv⟩
    obtain ⟨r, s, _, _, hpy, hrs⟩ := pythagoreanTriple_of_uv_disc_sq hu hv
    exact ⟨r, s, hpy, hrs⟩
  · rintro ⟨r, s, hpy, hrs⟩
    obtain ⟨hu, hv⟩ := uv_disc_sq_of_pythagoreanTriple hpy hrs
    exact ⟨r + s, r - s, hu, hv⟩

/-- Under the sum ansatz $a + d = b + c = t$, all `24` coefficient permutations of
`(a, b, c, d)` have integer eigenvalues iff there exist integers $r, s$ with
`PythagoreanTriple r s t` and $r s = 2(a - b)(b - d)$. -/
theorem all_perms_hasIntegerEigenvalues_iff_pythagoreanTriple_of_ansatz {a b c d t : ℤ}
    (h : SatisfiesSumAnsatz a b c d t) :
    (∀ σ : Equiv.Perm (Fin 4), HasIntegerEigenvalues (permMat (quad a b c d) σ)) ↔
      ∃ r s : ℤ, PythagoreanTriple r s t ∧ r * s = 2 * (a - b) * (b - d) := by
  rw [all_perms_hasIntegerEigenvalues_iff,
    satisfiesSixDiscriminants_iff_exists_pythagoreanTriple_of_ansatz h]

/-! ### General `(k, l)` parametrization -/

/-- The general `(t, k, l)` four-tuple parametrization
$((t + k + l)/2, (t + k - l)/2, (t - k + l)/2, (t - k - l)/2)$. -/
def solQuad (t k l : ℤ) : Fin 4 → ℤ :=
  quad ((t + k + l) / 2) ((t + k - l) / 2) ((t - k + l) / 2) ((t - k - l) / 2)

/-- Definitional unfolding of `solQuad`. -/
theorem solQuad_def (t k l : ℤ) :
    solQuad t k l =
      quad ((t + k + l) / 2) ((t + k - l) / 2) ((t - k + l) / 2) ((t - k - l) / 2) := by
  unfold solQuad
  rfl

@[simp]
theorem solQuad_zero (t k l : ℤ) : solQuad t k l 0 = (t + k + l) / 2 := by
  simp [solQuad_def]

@[simp]
theorem solQuad_one (t k l : ℤ) : solQuad t k l 1 = (t + k - l) / 2 := by
  simp [solQuad_def]

@[simp]
theorem solQuad_two (t k l : ℤ) : solQuad t k l 2 = (t - k + l) / 2 := by
  simp [solQuad_def]

@[simp]
theorem solQuad_three (t k l : ℤ) : solQuad t k l 3 = (t - k - l) / 2 := by
  simp [solQuad_def]

/-- Parameter-consistency relation connecting `(a, b, c, d)` with `(r, s, t, k, l)`:
$2a = t + k + l$, $2b = t + k - l$, $2c = t - k + l$, $2d = t - k - l$, and $2kl = rs$. -/
def IsSolParams (a b c d r s t k l : ℤ) : Prop :=
  2 * a = t + k + l ∧
  2 * b = t + k - l ∧
  2 * c = t - k + l ∧
  2 * d = t - k - l ∧
  2 * k * l = r * s

/-- Unfolding equivalence for `IsSolParams`. -/
@[simp]
theorem isSolParams_iff (a b c d r s t k l : ℤ) :
    IsSolParams a b c d r s t k l ↔
      2 * a = t + k + l ∧
      2 * b = t + k - l ∧
      2 * c = t - k + l ∧
      2 * d = t - k - l ∧
      2 * k * l = r * s :=
  Iff.rfl

/-- All four numerators $t \pm k \pm l$ share the same parity. -/
theorem two_dvd_sol_iff (t k l : ℤ) :
    (2 ∣ t + k + l ↔ 2 ∣ t + k - l) ∧
    (2 ∣ t + k + l ↔ 2 ∣ t - k + l) ∧
    (2 ∣ t + k + l ↔ 2 ∣ t - k - l) := by
  refine ⟨⟨fun h ↦ ?_, fun h ↦ ?_⟩, ⟨fun h ↦ ?_, fun h ↦ ?_⟩, ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩ <;>
    omega

/-- When `2 ∣ t + k + l`, `solQuad t k l` satisfies the sum ansatz with sum `t` and has
$b - d = k$ and $a - b = l$. -/
theorem solQuad_invariants {t k l : ℤ} (hdiv : 2 ∣ t + k + l) :
    SatisfiesSumAnsatz (solQuad t k l 0) (solQuad t k l 1)
      (solQuad t k l 2) (solQuad t k l 3) t ∧
    solQuad t k l 1 - solQuad t k l 3 = k ∧
    solQuad t k l 0 - solQuad t k l 1 = l := by
  obtain ⟨h1, h2, h3⟩ := two_dvd_sol_iff t k l
  have ha : 2 ∣ t + k + l := hdiv
  have hb : 2 ∣ t + k - l := h1.mp hdiv
  have hc : 2 ∣ t - k + l := h2.mp hdiv
  have hd : 2 ∣ t - k - l := h3.mp hdiv
  simp only [solQuad_zero, solQuad_one, solQuad_two, solQuad_three, satisfiesSumAnsatz_iff]
  omega

/-- From `2 ∣ t + k + l` and `2 * k * l = r * s`, the entries of `solQuad t k l` satisfy
`IsSolParams`. -/
theorem isSolParams_solQuad_of_dvd {r s t k l : ℤ}
    (hdiv : 2 ∣ t + k + l) (hkl : 2 * k * l = r * s) :
    IsSolParams (solQuad t k l 0) (solQuad t k l 1)
      (solQuad t k l 2) (solQuad t k l 3) r s t k l := by
  obtain ⟨h1, h2, h3⟩ := two_dvd_sol_iff t k l
  have hb : 2 ∣ t + k - l := h1.mp hdiv
  have hc : 2 ∣ t - k + l := h2.mp hdiv
  have hd : 2 ∣ t - k - l := h3.mp hdiv
  rw [isSolParams_iff]
  simp only [solQuad_zero, solQuad_one, solQuad_two, solQuad_three]
  refine ⟨by omega, by omega, by omega, by omega, hkl⟩

/-- Any tuple satisfying `IsSolParams a b c d r s t k l` equals `solQuad t k l`, satisfies the
divisibility condition `2 ∣ t + k + l` and the sum ansatz with sum `t`, and has `b - d = k`,
`a - b = l`. -/
theorem quad_eq_solQuad_of_isSolParams {a b c d r s t k l : ℤ}
    (h : IsSolParams a b c d r s t k l) :
    quad a b c d = solQuad t k l ∧
    2 ∣ t + k + l ∧
    SatisfiesSumAnsatz a b c d t ∧
    b - d = k ∧
    a - b = l := by
  rw [isSolParams_iff] at h
  obtain ⟨ha, hb, hc, hd, _⟩ := h
  refine ⟨?_, ⟨a, ha.symm⟩, ?_, by omega, by omega⟩
  · ext i
    fin_cases i <;> simp <;> omega
  · rw [satisfiesSumAnsatz_iff]
    omega

/-- Forward sufficiency for `solQuad`: if `PythagoreanTriple r s t`, `2 * k * l = r * s`, and
`2 ∣ t + k + l`, then `solQuad t k l` satisfies `SatisfiesSixDiscriminants`. -/
theorem solQuad_satisfiesSixDiscriminants {r s t k l : ℤ}
    (hpy : PythagoreanTriple r s t) (hkl : 2 * k * l = r * s) (hdiv : 2 ∣ t + k + l) :
    SatisfiesSixDiscriminants (solQuad t k l 0) (solQuad t k l 1)
      (solQuad t k l 2) (solQuad t k l 3) := by
  obtain ⟨hans, hbd, hab⟩ := solQuad_invariants hdiv
  rw [satisfiesSixDiscriminants_iff_exists_pythagoreanTriple_of_ansatz hans]
  refine ⟨r, s, hpy, ?_⟩
  rw [hab, hbd]
  linarith

/-- Forward sufficiency for `solQuad`: if `PythagoreanTriple r s t`, `2 * k * l = r * s`, and
`2 ∣ t + k + l`, then all `24` permutations of `solQuad t k l` have integer eigenvalues. -/
theorem solQuad_all_perms_hasIntegerEigenvalues {r s t k l : ℤ}
    (hpy : PythagoreanTriple r s t) (hkl : 2 * k * l = r * s) (hdiv : 2 ∣ t + k + l) :
    ∀ σ : Equiv.Perm (Fin 4), HasIntegerEigenvalues (permMat (solQuad t k l) σ) := by
  have hsix := solQuad_satisfiesSixDiscriminants hpy hkl hdiv
  simp only [solQuad_zero, solQuad_one, solQuad_two, solQuad_three] at hsix
  intro σ
  rw [solQuad_def]
  exact (all_perms_hasIntegerEigenvalues_iff _ _ _ _).mpr hsix σ

/-- Any tuple satisfying `IsSolParams a b c d r s t k l` with `PythagoreanTriple r s t` yields
integer eigenvalues for all `24` coefficient permutations. -/
theorem isSolParams_all_perms_hasIntegerEigenvalues {a b c d r s t k l : ℤ}
    (hpy : PythagoreanTriple r s t) (h : IsSolParams a b c d r s t k l) :
    SatisfiesSixDiscriminants a b c d ∧
      ∀ σ : Equiv.Perm (Fin 4), HasIntegerEigenvalues (permMat (quad a b c d) σ) := by
  obtain ⟨hq, hdiv, _, _, _⟩ := quad_eq_solQuad_of_isSolParams h
  rw [isSolParams_iff] at h
  have hall :
      ∀ σ : Equiv.Perm (Fin 4), HasIntegerEigenvalues (permMat (quad a b c d) σ) := by
    rw [hq]
    exact solQuad_all_perms_hasIntegerEigenvalues hpy h.2.2.2.2 hdiv
  exact ⟨(all_perms_hasIntegerEigenvalues_iff a b c d).mp hall, hall⟩

/-- Converse under the sum ansatz: if `SatisfiesSumAnsatz a b c d t` and every permutation of
`(a, b, c, d)` has integer eigenvalues, then setting $k = b - d$ and $l = a - b$, there exist
integers $r, s$ with `PythagoreanTriple r s t`, $2 k l = r s$, `2 ∣ t + k + l`, and
`quad a b c d = solQuad t k l`. -/
theorem exists_pythagoreanTriple_solQuad_of_ansatz {a b c d t : ℤ}
    (hans : SatisfiesSumAnsatz a b c d t)
    (hall : ∀ σ : Equiv.Perm (Fin 4), HasIntegerEigenvalues (permMat (quad a b c d) σ)) :
    ∃ r s : ℤ,
      PythagoreanTriple r s t ∧
      2 * (b - d) * (a - b) = r * s ∧
      2 ∣ t + (b - d) + (a - b) ∧
      quad a b c d = solQuad t (b - d) (a - b) := by
  obtain ⟨r, s, hpy, hrs⟩ :=
    (all_perms_hasIntegerEigenvalues_iff_pythagoreanTriple_of_ansatz hans).mp hall
  have hpar : IsSolParams a b c d r s t (b - d) (a - b) := by
    rw [satisfiesSumAnsatz_iff] at hans
    rw [isSolParams_iff]
    refine ⟨by omega, by omega, by omega, by omega, by linarith⟩
  obtain ⟨hq, hdiv, _, _, _⟩ := quad_eq_solQuad_of_isSolParams hpar
  exact ⟨r, s, hpy, by linarith, hdiv, hq⟩

/-! ### Footnote 1 parity and divisibility-by-4 lemma -/

/-- The `m`-th triangular number $T_m = m(m + 1) / 2$ (extended to `ℤ`). -/
def triangular (m : ℤ) : ℤ :=
  m * (m + 1) / 2

/-- Definitional unfolding of `triangular`. -/
theorem triangular_def (m : ℤ) : triangular m = m * (m + 1) / 2 := by
  unfold triangular
  rfl

/-- Twice the `m`-th triangular number equals $m(m + 1)$. -/
theorem two_mul_triangular (m : ℤ) : 2 * triangular m = m * (m + 1) := by
  rw [triangular_def]
  have hdvd : 2 ∣ m * (m + 1) := by
    rcases Int.emod_two_eq_zero_or_one m with hm | hm
    · exact dvd_mul_of_dvd_left (Int.dvd_of_emod_eq_zero hm) _
    · exact dvd_mul_of_dvd_right (by omega) _
  exact Int.mul_ediv_cancel' hdvd

/-- Difference of squares of odd integers via triangular numbers:
$(2q + 1)^2 - (2p + 1)^2 = 8(T_q - T_p)$. -/
theorem odd_sq_sub_odd_sq_eq_eight_triangular (p q : ℤ) :
    (2 * q + 1) ^ 2 - (2 * p + 1) ^ 2 = 8 * (triangular q - triangular p) := by
  have hq := two_mul_triangular q
  have hp := two_mul_triangular p
  linear_combination -4 * hq + 4 * hp

private theorem dvd_four_of_eight_dvd_sq {s : ℤ} (hs : 8 ∣ s ^ 2) : 4 ∣ s := by
  rcases hs with ⟨k, hk⟩
  have hq : s = 4 * (s / 4) + s % 4 := by omega
  have hr : s % 4 = 0 ∨ s % 4 = 1 ∨ s % 4 = 2 ∨ s % 4 = 3 := by omega
  have hmod8 : (s % 4) ^ 2 % 8 = 0 := by
    have hs2 : s ^ 2 = 8 * (2 * (s / 4) ^ 2 + (s / 4) * (s % 4)) + (s % 4) ^ 2 := by
      calc
        s ^ 2 = (4 * (s / 4) + s % 4) ^ 2 := by rw [← hq]
        _ = 8 * (2 * (s / 4) ^ 2 + (s / 4) * (s % 4)) + (s % 4) ^ 2 := by ring
    rw [hk] at hs2
    omega
  rcases hr with h0 | h1 | h2 | h3
  · omega
  · rw [h1] at hmod8
    norm_num at hmod8
  · rw [h2] at hmod8
    norm_num at hmod8
  · rw [h3] at hmod8
    norm_num at hmod8

private theorem pythagoreanTriple_not_both_odd {r s t : ℤ}
    (h : PythagoreanTriple r s t) (hr : r % 2 = 1) (hs : s % 2 = 1) : False := by
  have hp : r = 2 * ((r - 1) / 2) + 1 := by omega
  have hq : s = 2 * ((s - 1) / 2) + 1 := by omega
  have heq := h.eq
  have h4 : t * t = 4 * (((r - 1) / 2) ^ 2 + (r - 1) / 2 +
      ((s - 1) / 2) ^ 2 + (s - 1) / 2) + 2 := by
    calc
      t * t = r * r + s * s := heq.symm
      _ = (2 * ((r - 1) / 2) + 1) * (2 * ((r - 1) / 2) + 1) +
            (2 * ((s - 1) / 2) + 1) * (2 * ((s - 1) / 2) + 1) := by
          nth_rw 1 2 [hp]
          nth_rw 1 2 [hq]
      _ = 4 * (((r - 1) / 2) ^ 2 + (r - 1) / 2 +
            ((s - 1) / 2) ^ 2 + (s - 1) / 2) + 2 := by ring
  have hmod : t * t % 4 = 2 := by omega
  exact Int.sq_ne_two_mod_four t hmod

private theorem pythagoreanTriple_odd_even_case {r s t : ℤ}
    (h : PythagoreanTriple r s t) (hr : r % 2 = 1) (hs : s % 2 = 0) :
    r % 2 = t % 2 ∧ 4 ∣ s := by
  have heq := h.eq
  have hr_sq : r * r % 2 = 1 := by
    rw [Int.mul_emod, hr]
    norm_num
  have hs_sq : s * s % 2 = 0 := by
    rw [Int.mul_emod, hs]
    norm_num
  have ht_sq : t * t % 2 = 1 := by omega
  have ht : t % 2 = 1 := by
    rcases Int.emod_two_eq_zero_or_one t with ht0 | ht1
    · rw [Int.mul_emod, ht0] at ht_sq
      norm_num at ht_sq
    · exact ht1
  have hrp : r = 2 * ((r - 1) / 2) + 1 := by omega
  have htq : t = 2 * ((t - 1) / 2) + 1 := by omega
  have hs_sq_8 : s ^ 2 = 8 * (triangular ((t - 1) / 2) - triangular ((r - 1) / 2)) := by
    calc
      s ^ 2 = t ^ 2 - r ^ 2 := by linear_combination heq
      _ = (2 * ((t - 1) / 2) + 1) ^ 2 - (2 * ((r - 1) / 2) + 1) ^ 2 := by
          rw [← hrp, ← htq]
      _ = 8 * (triangular ((t - 1) / 2) - triangular ((r - 1) / 2)) :=
          odd_sq_sub_odd_sq_eq_eight_triangular ((r - 1) / 2) ((t - 1) / 2)
  have hdvd8 : 8 ∣ s ^ 2 := ⟨triangular ((t - 1) / 2) - triangular ((r - 1) / 2), hs_sq_8⟩
  exact ⟨by omega, dvd_four_of_eight_dvd_sq hdvd8⟩

private theorem pythagoreanTriple_parity_dvd_four_aux (n : ℕ) :
    ∀ r s t : ℤ, t.natAbs = n → PythagoreanTriple r s t →
      (r % 2 = t % 2 ∧ 4 ∣ s) ∨ (s % 2 = t % 2 ∧ 4 ∣ r) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro r s t hn h
    by_cases ht0 : t = 0
    · have hrs0 : r * r + s * s = 0 := by
        rw [h.eq, ht0]
        norm_num
      have hr0 : r = 0 := by nlinarith
      have hs0 : s = 0 := by nlinarith
      left
      rw [hr0, hs0, ht0]
      exact ⟨rfl, dvd_zero 4⟩
    · rcases Int.emod_two_eq_zero_or_one r with hr | hr <;>
        rcases Int.emod_two_eq_zero_or_one s with hs | hs
      · have heq := h.eq
        have ht2 : 2 ∣ t := by
          have ht_sq : t * t % 2 = 0 := by
            have hr_sq : r * r % 2 = 0 := by
              rw [Int.mul_emod, hr]
              norm_num
            have hs_sq : s * s % 2 = 0 := by
              rw [Int.mul_emod, hs]
              norm_num
            omega
          rcases Int.emod_two_eq_zero_or_one t with ht0' | ht1'
          · exact Int.dvd_of_emod_eq_zero ht0'
          · rw [Int.mul_emod, ht1'] at ht_sq
            norm_num at ht_sq
        have hr_eq : r = 2 * (r / 2) := by omega
        have hs_eq : s = 2 * (s / 2) := by omega
        have ht_eq : t = 2 * (t / 2) := by omega
        have hpy' : PythagoreanTriple (r / 2) (s / 2) (t / 2) := by
          rw [PythagoreanTriple]
          have h4 : 4 * ((r / 2) * (r / 2) + (s / 2) * (s / 2)) =
              4 * ((t / 2) * (t / 2)) := by
            calc
              4 * ((r / 2) * (r / 2) + (s / 2) * (s / 2))
                = (2 * (r / 2)) * (2 * (r / 2)) + (2 * (s / 2)) * (2 * (s / 2)) := by ring
              _ = r * r + s * s := by rw [← hr_eq, ← hs_eq]
              _ = t * t := heq
              _ = (2 * (t / 2)) * (2 * (t / 2)) := by rw [← ht_eq]
              _ = 4 * ((t / 2) * (t / 2)) := by ring
          nlinarith
        have hlt : (t / 2).natAbs < n := by
          rw [← hn]
          omega
        rcases ih (t / 2).natAbs hlt (r / 2) (s / 2) (t / 2) rfl hpy' with
            ⟨_, hdvd_s⟩ | ⟨_, hdvd_r⟩
        · left
          refine ⟨by omega, ?_⟩
          rcases hdvd_s with ⟨m, hm⟩
          refine ⟨2 * m, ?_⟩
          omega
        · right
          refine ⟨by omega, ?_⟩
          rcases hdvd_r with ⟨m, hm⟩
          refine ⟨2 * m, ?_⟩
          omega
      · exact Or.inr (pythagoreanTriple_odd_even_case h.symm hs hr)
      · exact Or.inl (pythagoreanTriple_odd_even_case h hr hs)
      · exact False.elim (pythagoreanTriple_not_both_odd h hr hs)

/-- For any Pythagorean triple `(r, s, t)`, at least one of `r` or `s` has the same parity as
`t` while the other is divisible by `4`. -/
theorem pythagoreanTriple_parity_dvd_four {r s t : ℤ} (h : PythagoreanTriple r s t) :
    (r % 2 = t % 2 ∧ 4 ∣ s) ∨ (s % 2 = t % 2 ∧ 4 ∣ r) :=
  pythagoreanTriple_parity_dvd_four_aux t.natAbs r s t rfl h

/-! ### Canonical solution and concrete examples -/

/-- Canonical Pythagorean quadruple `solQuad t r (s / 2)` generated by `(r, s, t)`. -/
def canQuad (r s t : ℤ) : Fin 4 → ℤ :=
  solQuad t r (s / 2)

/-- Definitional unfolding of `canQuad`. -/
theorem canQuad_def (r s t : ℤ) : canQuad r s t = solQuad t r (s / 2) := by
  unfold canQuad
  rfl

@[simp]
theorem canQuad_zero (r s t : ℤ) : canQuad r s t 0 = (t + r + s / 2) / 2 := by
  simp [canQuad_def]

@[simp]
theorem canQuad_one (r s t : ℤ) : canQuad r s t 1 = (t + r - s / 2) / 2 := by
  simp [canQuad_def]

@[simp]
theorem canQuad_two (r s t : ℤ) : canQuad r s t 2 = (t - r + s / 2) / 2 := by
  simp [canQuad_def]

@[simp]
theorem canQuad_three (r s t : ℤ) : canQuad r s t 3 = (t - r - s / 2) / 2 := by
  simp [canQuad_def]

/-- If `r % 2 = t % 2` and `4 ∣ s`, then `k = r` and `l = s / 2` satisfy `2 ∣ t + r + s / 2`
and `2 * r * (s / 2) = r * s`. -/
theorem canQuad_params_of_parity_dvd_four {r s t : ℤ}
    (hpar : r % 2 = t % 2) (hdvd : 4 ∣ s) :
    2 ∣ t + r + s / 2 ∧ 2 * r * (s / 2) = r * s := by
  rcases hdvd with ⟨m, rfl⟩
  have hs2 : 4 * m / 2 = 2 * m := by omega
  refine ⟨?_, ?_⟩
  · rw [hs2]
    omega
  · rw [hs2]
    ring

/-- If `PythagoreanTriple r s t`, `r % 2 = t % 2`, and `4 ∣ s`, then `canQuad r s t` satisfies
`SatisfiesSixDiscriminants`. -/
theorem canQuad_satisfiesSixDiscriminants {r s t : ℤ}
    (hpy : PythagoreanTriple r s t) (hpar : r % 2 = t % 2) (hdvd : 4 ∣ s) :
    SatisfiesSixDiscriminants (canQuad r s t 0) (canQuad r s t 1)
      (canQuad r s t 2) (canQuad r s t 3) := by
  obtain ⟨hdiv, hkl⟩ := canQuad_params_of_parity_dvd_four hpar hdvd
  simpa [canQuad_def] using solQuad_satisfiesSixDiscriminants hpy hkl hdiv

/-- If `PythagoreanTriple r s t`, `r % 2 = t % 2`, and `4 ∣ s`, then all `24` coefficient
permutations of `canQuad r s t` have integer eigenvalues. -/
theorem canQuad_all_perms_hasIntegerEigenvalues {r s t : ℤ}
    (hpy : PythagoreanTriple r s t) (hpar : r % 2 = t % 2) (hdvd : 4 ∣ s) :
    ∀ σ : Equiv.Perm (Fin 4), HasIntegerEigenvalues (permMat (canQuad r s t) σ) := by
  obtain ⟨hdiv, hkl⟩ := canQuad_params_of_parity_dvd_four hpar hdvd
  intro σ
  rw [canQuad_def]
  exact solQuad_all_perms_hasIntegerEigenvalues hpy hkl hdiv σ

/-- Up to swapping `r` and `s`, every Pythagorean triple `(r, s, t)` yields a canonical
quadruple whose `24` permutations all have integer eigenvalues. -/
theorem exists_canQuad_of_pythagoreanTriple {r s t : ℤ} (hpy : PythagoreanTriple r s t) :
    ∃ r' s' : ℤ,
      ((r' = r ∧ s' = s) ∨ (r' = s ∧ s' = r)) ∧
      PythagoreanTriple r' s' t ∧
      r' % 2 = t % 2 ∧
      4 ∣ s' ∧
      ∀ σ : Equiv.Perm (Fin 4), HasIntegerEigenvalues (permMat (canQuad r' s' t) σ) := by
  rcases pythagoreanTriple_parity_dvd_four hpy with ⟨hpar, hdvd⟩ | ⟨hpar, hdvd⟩
  · exact ⟨r, s, Or.inl ⟨rfl, rfl⟩, hpy, hpar, hdvd,
      canQuad_all_perms_hasIntegerEigenvalues hpy hpar hdvd⟩
  · exact ⟨s, r, Or.inr ⟨rfl, rfl⟩, hpy.symm, hpar, hdvd,
      canQuad_all_perms_hasIntegerEigenvalues hpy.symm hpar hdvd⟩

/-- The `(3, 4, 5)` Pythagorean triple. -/
theorem pythagoreanTriple_3_4_5 : PythagoreanTriple 3 4 5 := by
  rw [PythagoreanTriple]
  norm_num

/-- The `(3, 4, 5)` triple generates the canonical quadruple `(5, 3, 2, 0)`. -/
theorem canQuad_3_4_5 : canQuad 3 4 5 = quad 5 3 2 0 := by
  ext i
  fin_cases i <;> simp

/-- Every permutation of `(5, 3, 2, 0)` yields a matrix with integer eigenvalues. -/
theorem all_perms_hasIntegerEigenvalues_5_3_2_0 :
    ∀ σ : Equiv.Perm (Fin 4), HasIntegerEigenvalues (permMat (quad 5 3 2 0) σ) := by
  rw [← canQuad_3_4_5]
  exact canQuad_all_perms_hasIntegerEigenvalues pythagoreanTriple_3_4_5
    (by norm_num) ⟨1, by norm_num⟩

/-- The `(5, 12, 13)` Pythagorean triple. -/
theorem pythagoreanTriple_5_12_13 : PythagoreanTriple 5 12 13 := by
  rw [PythagoreanTriple]
  norm_num

/-- The `(5, 12, 13)` triple generates the canonical quadruple `(12, 6, 7, 1)`. -/
theorem canQuad_5_12_13 : canQuad 5 12 13 = quad 12 6 7 1 := by
  ext i
  fin_cases i <;> simp

/-- Every permutation of `(12, 6, 7, 1)` yields a matrix with integer eigenvalues. -/
theorem all_perms_hasIntegerEigenvalues_12_6_7_1 :
    ∀ σ : Equiv.Perm (Fin 4), HasIntegerEigenvalues (permMat (quad 12 6 7 1) σ) := by
  rw [← canQuad_5_12_13]
  exact canQuad_all_perms_hasIntegerEigenvalues pythagoreanTriple_5_12_13
    (by norm_num) ⟨3, by norm_num⟩

/-- The matrix `mat2 12 6 7 1` has integer eigenvalues. -/
theorem hasIntegerEigenvalues_mat2_12_6_7_1 : HasIntegerEigenvalues (mat2 12 6 7 1) := by
  have h := all_perms_hasIntegerEigenvalues_12_6_7_1 1
  simpa [permMat_def] using h

/-- The permuted matrix `mat2 6 1 7 12` highlighted in the introduction has integer
eigenvalues. -/
theorem hasIntegerEigenvalues_mat2_6_1_7_12 : HasIntegerEigenvalues (mat2 6 1 7 12) := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 3
  have hm : permMat (quad 12 6 7 1) σ = mat2 6 1 7 12 := by
    rw [permMat_def]
    have h0 : σ 0 = 1 := by decide
    have h1 : σ 1 = 3 := by decide
    have h2 : σ 2 = 2 := by decide
    have h3 : σ 3 = 0 := by decide
    rw [h0, h1, h2, h3, quad_one, quad_three, quad_two, quad_zero]
  rw [← hm]
  exact all_perms_hasIntegerEigenvalues_12_6_7_1 σ

end Papers.arxiv_2601_01083
