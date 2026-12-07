module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Gripaios, "Millicharged particles and
   the degree-3 Prouhet-Tarry-Escott problem", arXiv:2610.26092 (v2),
   https://arxiv.org/abs/2610.26092. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.RingTheory.Polynomial.PrescribedPowerSums

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The Degree-3 Prouhet-Tarry-Escott Problem: Symmetries, Newton Uniqueness, and $(u,v)$ Coordinates

This module formalizes the foundational definitions and algebraic reductions from Section 1 and
the opening of Section 2 of Ben Gripaios, *Millicharged particles and the degree-3
Prouhet-Tarry-Escott problem* (`arXiv:2610.26092v2`), under standard Lean axioms:

1. **Degree-`n` and degree-`3` Prouhet-Tarry-Escott systems (`IsPTE`, `IsDegreeThreePTE`)**:
   power-sum equations $\sum_{i=1}^m x_i^k = \sum_{i=1}^m y_i^k$ for $1 \le k \le n$ over an
   arbitrary commutative ring, integer/rational equivalence by clearing denominators, invariance
   under coordinate permutations and common affine transformations $(x_i, y_i) \mapsto
   (a x_i + b, a y_i + b)$, and existence and uniqueness of the zero-sum translation
   representative $\sum_{i=1}^m x_i = 0$ on each translation orbit (`existsUnique_shift_sum_zero`).
2. **Low-size multiset uniqueness (`isPTE_multiset_eq_of_le`)**:
   for $m \le n$ over any characteristic-zero field, Newton's power-sum polynomial identity
   (`TauCeti.newtonPolynomial`) implies that the multisets $\{x_i\}$ and $\{y_i\}$ coincide, so
   $y$ is a permutation of $x$.
3. **Half-sum / half-difference coordinates (`toU`, `toV`, `IsPTEUV`)**:
   the linear change of coordinates $u_i = (x_i + y_i)/2$, $v_i = (x_i - y_i)/2$ and equivalence
   of the zero-sum degree-3 PTE equations with the four equations
   $\sum_i u_i = 0$, $\sum_i v_i = 0$, $\sum_i u_i v_i = 0$, and
   $\sum_i (3 u_i^2 v_i + v_i^3) = 0$ (`isDegreeThreePTE_zeroSum_iff_uv`).

The projective variety $X_m \subset \mathbb{P}^{2m-1}_{\mathbb{Q}}$ (Definition 1) is constructed
in `Papers.«arxiv-2610.26092».OrbitVariety`.

## Main declarations

* `Papers.«arxiv-2610.26092».powerSum`, `Papers.«arxiv-2610.26092».IsPTE`,
  `Papers.«arxiv-2610.26092».IsDegreeThreePTE`: power sums and the Prouhet-Tarry-Escott predicate.
* `Papers.«arxiv-2610.26092».IsDegreeThreePTE.ratCast_iff`,
  `Papers.«arxiv-2610.26092».exists_int_scale_isDegreeThreePTE`: equivalence of integer and
  rational solutions up to scaling by a positive integer denominator.
* `Papers.«arxiv-2610.26092».IsPTE.perm`, `Papers.«arxiv-2610.26092».IsDegreeThreePTE.affineMap`,
  `Papers.«arxiv-2610.26092».existsUnique_shift_sum_zero`: permutation and affine symmetries and
  unique zero-sum orbit representative.
* `Papers.«arxiv-2610.26092».isPTE_multiset_eq_of_le`,
  `Papers.«arxiv-2610.26092».exists_perm_of_isPTE_of_le`: multiset equality and permutation
  characterization for $m \le n$.
* `Papers.«arxiv-2610.26092».IsPTEUV`, `Papers.«arxiv-2610.26092».isDegreeThreePTE_zeroSum_iff_uv`:
  equivalence between zero-sum degree-3 PTE solutions and the $(u, v)$ equations.

## Source correspondence

* `millicharge.tex` (`arXiv:2610.26092v2`):
  * `\label{eq:pte}` (lines 229–232): `powerSum`, `IsPTE`, `IsDegreeThreePTE`.
  * Footnote 1 (lines 234–235): `isPTE_multiset_eq_of_le`, `exists_perm_of_isPTE_of_le`.
  * Clearing denominators & affine/permutation orbits (lines 244–247, 281–284):
    `IsDegreeThreePTE.ratCast_iff`, `exists_int_scale_isDegreeThreePTE`, `IsPTE.perm`,
    `IsDegreeThreePTE.affineMap`, `existsUnique_shift_sum_zero`.
  * `\label{eq:pteuv}` (`\label{eq:pteuva}`–`\label{eq:pteuvd}`, lines 253–264):
    `IsPTEUV`, `isDegreeThreePTE_zeroSum_iff_uv`.
-/

public section

namespace Papers.arxiv_2610_26092

/-! ### 1. Power sums and the Prouhet-Tarry-Escott problem -/

section PowerSums

variable {R : Type*} [CommRing R] {m : ℕ}

/-- The $k$-th power sum $\sum_{i=0}^{m-1} x_i^k$ of an $m$-tuple $x : \mathrm{Fin}\, m \to R$. -/
def powerSum (k : ℕ) (x : Fin m → R) : R :=
  ∑ i : Fin m, x i ^ k

/-- Unapplied definition of `powerSum`. -/
theorem powerSum_def (k : ℕ) :
    powerSum (R := R) (m := m) k = fun x ↦ ∑ i : Fin m, x i ^ k := by
  ext x; rfl

@[simp, grind =]
theorem powerSum_apply (k : ℕ) (x : Fin m → R) :
    powerSum k x = ∑ i : Fin m, x i ^ k := by
  rfl

theorem powerSum_zero (x : Fin m → R) : powerSum 0 x = m := by
  simp

theorem powerSum_one (x : Fin m → R) : powerSum 1 x = ∑ i : Fin m, x i := by
  simp

/-- Permuting the coordinates of $x$ preserves every $k$-th power sum. -/
theorem powerSum_comp_equiv (k : ℕ) (x : Fin m → R) (σ : Equiv.Perm (Fin m)) :
    powerSum k (x ∘ σ) = powerSum k x :=
  Equiv.sum_comp σ fun i ↦ x i ^ k

/-- Scaling every entry of $x$ by $a$ scales the $k$-th power sum by $a^k$. -/
theorem powerSum_smul (k : ℕ) (a : R) (x : Fin m → R) :
    powerSum k (fun i ↦ a * x i) = a ^ k * powerSum k x := by
  simp only [powerSum_apply, mul_pow, Finset.mul_sum]

/-- Mapping an $m$-tuple through a ring homomorphism commutes with `powerSum`. -/
theorem map_powerSum {S : Type*} [CommRing S] (φ : R →+* S) (k : ℕ) (x : Fin m → R) :
    φ (powerSum k x) = powerSum k (fun i ↦ φ (x i)) := by
  simp [powerSum]

/-- **Prouhet-Tarry-Escott (PTE) problem of degree `n` and size `m`**:
$\sum_{i=1}^m x_i^k = \sum_{i=1}^m y_i^k$ for every $k \in \{1, \dots, n\}$. -/
def IsPTE (n : ℕ) (x y : Fin m → R) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ n → powerSum k x = powerSum k y

/-- Definitional unfolding of `IsPTE`. -/
theorem isPTE_def (n : ℕ) (x y : Fin m → R) :
    IsPTE n x y = (∀ k : ℕ, 1 ≤ k → k ≤ n → powerSum k x = powerSum k y) := by
  rfl

@[simp, grind =]
theorem isPTE_iff {n : ℕ} {x y : Fin m → R} :
    IsPTE n x y ↔ ∀ k : ℕ, 1 ≤ k → k ≤ n → powerSum k x = powerSum k y := by
  rfl

/-- **Degree-3 Prouhet-Tarry-Escott problem of size `m`**:
$\sum_{i=1}^m x_i^k = \sum_{i=1}^m y_i^k$ for $k \in \{1, 2, 3\}$. -/
def IsDegreeThreePTE (x y : Fin m → R) : Prop :=
  IsPTE 3 x y

/-- Definitional unfolding of `IsDegreeThreePTE`. -/
theorem isDegreeThreePTE_def (x y : Fin m → R) :
    IsDegreeThreePTE x y = IsPTE 3 x y := by
  rfl

/-- Explicit three-equation characterization of `IsDegreeThreePTE` for $k = 1, 2, 3$. -/
@[simp, grind =]
theorem isDegreeThreePTE_iff {x y : Fin m → R} :
    IsDegreeThreePTE x y ↔
      (∑ i, x i = ∑ i, y i) ∧
        (∑ i, x i ^ 2 = ∑ i, y i ^ 2) ∧
          (∑ i, x i ^ 3 = ∑ i, y i ^ 3) := by
  rw [isDegreeThreePTE_def, isPTE_iff]
  constructor
  · intro h
    refine ⟨?_, h 2 (by decide) (by decide), h 3 (by decide) (by decide)⟩
    simpa [powerSum] using h 1 (by decide) (by decide)
  · rintro ⟨h1, h2, h3⟩ k hk1 hk3
    have hk : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hk with rfl | rfl | rfl
    · simpa [powerSum] using h1
    · exact h2
    · exact h3

/-- Reflexivity of `IsPTE`: setting $y_i = x_i$ gives a solution. -/
theorem IsPTE.refl (n : ℕ) (x : Fin m → R) : IsPTE n x x :=
  fun _ _ _ ↦ rfl

/-- Symmetry of `IsPTE`. -/
theorem IsPTE.symm {n : ℕ} {x y : Fin m → R} (h : IsPTE n x y) : IsPTE n y x :=
  fun k hk1 hkn ↦ (h k hk1 hkn).symm

/-- Transitivity of `IsPTE`. -/
theorem IsPTE.trans {n : ℕ} {x y z : Fin m → R} (hxy : IsPTE n x y) (hyz : IsPTE n y z) :
    IsPTE n x z :=
  fun k hk1 hkn ↦ (hxy k hk1 hkn).trans (hyz k hk1 hkn)

/-- Independent permutations of $x$ and $y$ preserve `IsPTE`. -/
theorem IsPTE.perm {n : ℕ} {x y : Fin m → R} (h : IsPTE n x y)
    (σ τ : Equiv.Perm (Fin m)) : IsPTE n (x ∘ σ) (y ∘ τ) := by
  intro k hk1 hkn
  rw [powerSum_comp_equiv, powerSum_comp_equiv]
  exact h k hk1 hkn

/-- Common scaling $(x_i, y_i) \mapsto (a x_i, a y_i)$ preserves `IsPTE`. -/
theorem IsPTE.smul {n : ℕ} {x y : Fin m → R} (h : IsPTE n x y) (a : R) :
    IsPTE n (fun i ↦ a * x i) (fun i ↦ a * y i) := by
  intro k hk1 hkn
  rw [powerSum_smul, powerSum_smul, h k hk1 hkn]

/-- Common translation $(x_i, y_i) \mapsto (x_i + b, y_i + b)$ preserves `IsDegreeThreePTE`. -/
theorem IsDegreeThreePTE.shift {x y : Fin m → R} (h : IsDegreeThreePTE x y) (b : R) :
    IsDegreeThreePTE (fun i ↦ x i + b) (fun i ↦ y i + b) := by
  rw [isDegreeThreePTE_iff] at h ⊢
  rcases h with ⟨h1, h2, h3⟩
  have expand2 : ∀ z : Fin m → R,
      ∑ i, (z i + b) ^ 2 = (∑ i, z i ^ 2) + 2 * b * (∑ i, z i) + ∑ _i : Fin m, b ^ 2 := by
    intro z
    calc
      ∑ i, (z i + b) ^ 2 = ∑ i, (z i ^ 2 + 2 * b * z i + b ^ 2) :=
        Finset.sum_congr rfl fun i _ ↦ by ring
      _ = (∑ i, z i ^ 2) + (∑ i, 2 * b * z i) + ∑ _i : Fin m, b ^ 2 := by
        simp [Finset.sum_add_distrib]
      _ = (∑ i, z i ^ 2) + 2 * b * (∑ i, z i) + ∑ _i : Fin m, b ^ 2 := by
        rw [← Finset.mul_sum]
  have expand3 : ∀ z : Fin m → R,
      ∑ i, (z i + b) ^ 3 =
        (∑ i, z i ^ 3) + 3 * b * (∑ i, z i ^ 2) + 3 * b ^ 2 * (∑ i, z i) +
          ∑ _i : Fin m, b ^ 3 := by
    intro z
    calc
      ∑ i, (z i + b) ^ 3 = ∑ i, (z i ^ 3 + 3 * b * z i ^ 2 + 3 * b ^ 2 * z i + b ^ 3) :=
        Finset.sum_congr rfl fun i _ ↦ by ring
      _ = (∑ i, z i ^ 3) + (∑ i, 3 * b * z i ^ 2) + (∑ i, 3 * b ^ 2 * z i) +
            ∑ _i : Fin m, b ^ 3 := by
        simp [Finset.sum_add_distrib]
      _ = (∑ i, z i ^ 3) + 3 * b * (∑ i, z i ^ 2) + 3 * b ^ 2 * (∑ i, z i) +
            ∑ _i : Fin m, b ^ 3 := by
        rw [← Finset.mul_sum, ← Finset.mul_sum]
  refine ⟨?_, ?_, ?_⟩
  · simp [Finset.sum_add_distrib, h1]
  · rw [expand2 x, expand2 y, h1, h2]
  · rw [expand3 x, expand3 y, h1, h2, h3]

/-- Common affine transformations $(x_i, y_i) \mapsto (a x_i + b, a y_i + b)$ preserve
`IsDegreeThreePTE`. -/
theorem IsDegreeThreePTE.affineMap {x y : Fin m → R} (h : IsDegreeThreePTE x y) (a b : R) :
    IsDegreeThreePTE (fun i ↦ a * x i + b) (fun i ↦ a * y i + b) := by
  have hs : IsDegreeThreePTE (fun i ↦ a * x i) (fun i ↦ a * y i) := IsPTE.smul h a
  exact IsDegreeThreePTE.shift hs b

/-- Appending equal entries at extra coordinates (in particular zeroes) embeds solutions at size
`m` into solutions at size `m + r`. -/
theorem IsPTE.appendEq {n r : ℕ} {x y : Fin m → R} (h : IsPTE n x y) (z : Fin r → R) :
    IsPTE n (Fin.append x z) (Fin.append y z) := by
  intro k hk1 hkn
  simp only [powerSum_apply, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
  have hk := h k hk1 hkn
  simp only [powerSum_apply] at hk
  rw [hk]

end PowerSums

/-! ### 2. Integer vs. rational solutions and canonical zero-sum orbit representatives -/

section RationalAndOrbits

/-- An integer tuple pair $(x, y)$ satisfies the degree-3 PTE equations over $\mathbb{Z}$ if and
only if its cast to $\mathbb{Q}$ satisfies the degree-3 PTE equations over $\mathbb{Q}$. -/
theorem IsDegreeThreePTE.ratCast_iff {m : ℕ} {x y : Fin m → ℤ} :
    IsDegreeThreePTE (fun i ↦ (x i : ℚ)) (fun i ↦ (y i : ℚ)) ↔ IsDegreeThreePTE x y := by
  simp only [isDegreeThreePTE_def, isPTE_iff]
  constructor
  · intro h k hk1 hk3
    have hq : powerSum k (fun i ↦ Int.castRingHom ℚ (x i)) =
        powerSum k (fun i ↦ Int.castRingHom ℚ (y i)) := h k hk1 hk3
    rw [← map_powerSum (Int.castRingHom ℚ), ← map_powerSum (Int.castRingHom ℚ)] at hq
    exact Int.cast_injective hq
  · intro h k hk1 hk3
    change powerSum k (fun i ↦ Int.castRingHom ℚ (x i)) =
      powerSum k (fun i ↦ Int.castRingHom ℚ (y i))
    rw [← map_powerSum (Int.castRingHom ℚ), ← map_powerSum (Int.castRingHom ℚ)]
    exact congrArg (Int.castRingHom ℚ) (h k hk1 hk3)

/-- Clearing denominators: every rational solution $(x, y) \in \mathbb{Q}^m \times \mathbb{Q}^m$ to
the degree-$n$ PTE problem is obtained from an integer solution $(x', y') \in \mathbb{Z}^m \times
\mathbb{Z}^m$ by dividing by a positive integer common denominator $D > 0$. -/
theorem exists_int_scale_isPTE {n m : ℕ} {x y : Fin m → ℚ} (h : IsPTE n x y) :
    ∃ (D : ℕ) (x' y' : Fin m → ℤ), 0 < D ∧ IsPTE n x' y' ∧
      (∀ i, (D : ℚ) * x i = x' i) ∧ (∀ i, (D : ℚ) * y i = y' i) := by
  let D : ℕ := (∏ i : Fin m, (x i).den) * (∏ i : Fin m, (y i).den)
  have hDx_pos : 0 < ∏ i : Fin m, (x i).den :=
    Finset.prod_pos fun i _ ↦ (x i).pos
  have hDy_pos : 0 < ∏ i : Fin m, (y i).den :=
    Finset.prod_pos fun i _ ↦ (y i).pos
  have hD_pos : 0 < D := Nat.mul_pos hDx_pos hDy_pos
  have hx_dvd : ∀ i, (x i).den ∣ D := fun i ↦
    dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _
  have hy_dvd : ∀ i, (y i).den ∣ D := fun i ↦
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _
  let x' : Fin m → ℤ := fun i ↦ (x i).num * ((D / (x i).den : ℕ) : ℤ)
  let y' : Fin m → ℤ := fun i ↦ (y i).num * ((D / (y i).den : ℕ) : ℤ)
  have hx_eq : ∀ i, (D : ℚ) * x i = x' i := by
    intro i
    obtain ⟨c, hc⟩ := hx_dvd i
    have hdiv : D / (x i).den = c := by
      rw [hc, Nat.mul_div_cancel_left _ (x i).pos]
    change (D : ℚ) * x i = (((x i).num * ((D / (x i).den : ℕ) : ℤ) : ℤ) : ℚ)
    rw [hdiv, hc, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
    calc
      (((x i).den : ℚ) * (c : ℚ)) * x i = (x i * ((x i).den : ℚ)) * (c : ℚ) := by ring
      _ = ((x i).num : ℚ) * (c : ℚ) := by rw [Rat.mul_den_eq_num]
  have hy_eq : ∀ i, (D : ℚ) * y i = y' i := by
    intro i
    obtain ⟨c, hc⟩ := hy_dvd i
    have hdiv : D / (y i).den = c := by
      rw [hc, Nat.mul_div_cancel_left _ (y i).pos]
    change (D : ℚ) * y i = (((y i).num * ((D / (y i).den : ℕ) : ℤ) : ℤ) : ℚ)
    rw [hdiv, hc, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
    calc
      (((y i).den : ℚ) * (c : ℚ)) * y i = (y i * ((y i).den : ℚ)) * (c : ℚ) := by ring
      _ = ((y i).num : ℚ) * (c : ℚ) := by rw [Rat.mul_den_eq_num]
  refine ⟨D, x', y', hD_pos, ?_, hx_eq, hy_eq⟩
  intro k hk1 hkn
  have hscaled := IsPTE.smul h (D : ℚ) k hk1 hkn
  simp_rw [hx_eq, hy_eq] at hscaled
  have hcast : powerSum k (fun i ↦ Int.castRingHom ℚ (x' i)) =
      powerSum k (fun i ↦ Int.castRingHom ℚ (y' i)) := hscaled
  rw [← map_powerSum (Int.castRingHom ℚ), ← map_powerSum (Int.castRingHom ℚ)] at hcast
  exact Int.cast_injective hcast

/-- Specialization of denominator clearing to `IsDegreeThreePTE`. -/
theorem exists_int_scale_isDegreeThreePTE {m : ℕ} {x y : Fin m → ℚ} (h : IsDegreeThreePTE x y) :
    ∃ (D : ℕ) (x' y' : Fin m → ℤ), 0 < D ∧ IsDegreeThreePTE x' y' ∧
      (∀ i, (D : ℚ) * x i = x' i) ∧ (∀ i, (D : ℚ) * y i = y' i) :=
  exists_int_scale_isPTE h

/-- Over any characteristic-zero field $K$ and $m \ge 1$, every translation orbit
$t \mapsto (x_i + b, y_i + b)$ contains a unique representative satisfying $\sum_{i=1}^m x_i = 0$,
namely $b = -(\sum_i x_i)/m$. -/
theorem existsUnique_shift_sum_zero {K : Type*} [Field K] [CharZero K] {m : ℕ} (hm : 1 ≤ m)
    (x : Fin m → K) :
    ∃! b : K, ∑ i : Fin m, (x i + b) = 0 := by
  have hm0 : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨-(∑ i, x i) / (m : K), ?_, ?_⟩
  · simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp [hm0]
    ring
  · intro b hb
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hb
    apply (eq_div_iff hm0).mpr
    have hmul : b * (m : K) = -(∑ i, x i) := by
      calc
        b * (m : K) = ((∑ i, x i) + (m : K) * b) - ∑ i, x i := by ring
        _ = 0 - ∑ i, x i := by rw [hb]
        _ = -(∑ i, x i) := by ring
    exact hmul

end RationalAndOrbits

/-! ### 3. Low-size uniqueness ($m \le n$) via Newton identities -/

section SmallSizePTE

private theorem multiset_map_fin_eq_iff_exists_perm {X : Type*} :
    ∀ {r : ℕ} (y x : Fin r → X),
      Multiset.map y Finset.univ.val = Multiset.map x Finset.univ.val →
        ∃ σ : Equiv.Perm (Fin r), y = x ∘ σ
  | 0, y, x, _ => ⟨Equiv.refl _, funext fun b ↦ b.elim0⟩
  | r + 1, y, x, hm => by
    classical
    have hmem : y (Fin.last r) ∈ Multiset.map x Finset.univ.val :=
      hm ▸ Multiset.mem_map_of_mem y (Finset.mem_val.mpr (Finset.mem_univ _))
    rcases Multiset.mem_map.mp hmem with ⟨a₀, _, ha₀⟩
    let τ : Equiv.Perm (Fin (r + 1)) := Equiv.swap a₀ (Fin.last r)
    have hτ_last : x (τ (Fin.last r)) = y (Fin.last r) := by simp [τ, ha₀]
    have hsplit : ∀ z : Fin (r + 1) → X, Multiset.map z Finset.univ.val =
        z (Fin.last r) ::ₘ Multiset.map (fun i : Fin r ↦ z i.castSucc) Finset.univ.val := by
      intro z
      have huniv : (Finset.univ : Finset (Fin (r + 1))) =
          insert (Fin.last r) (Finset.univ.map Fin.castSuccEmb) := by
        ext i
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map,
          Fin.castSuccEmb_apply, true_and, true_iff]
        exact Fin.lastCases (Or.inl rfl) (fun j ↦ Or.inr ⟨j, rfl⟩) i
      rw [huniv, Finset.insert_val_of_notMem (by simp [Fin.castSucc_ne_last]), Multiset.map_cons,
        Finset.map_val, Multiset.map_map]
      rfl
    have huniv_perm : Multiset.map τ Finset.univ.val = Finset.univ.val := by
      have hmap : Finset.univ.map τ.toEmbedding = (Finset.univ : Finset (Fin (r + 1))) := by
        ext i
        simp only [Finset.mem_map, Finset.mem_univ, Equiv.coe_toEmbedding, true_and, iff_true]
        exact ⟨τ.symm i, τ.apply_symm_apply i⟩
      have hval := congrArg Finset.val hmap
      rwa [Finset.map_val, Equiv.coe_toEmbedding] at hval
    have hmτ : Multiset.map (x ∘ τ) Finset.univ.val = Multiset.map x Finset.univ.val := by
      rw [← Multiset.map_map, huniv_perm]
    rw [← hmτ, hsplit y, hsplit (x ∘ τ), Function.comp_apply, hτ_last] at hm
    obtain ⟨σ₀, hσ₀⟩ := multiset_map_fin_eq_iff_exists_perm
      (fun i : Fin r ↦ y i.castSucc) (fun i : Fin r ↦ x (τ i.castSucc))
      ((Multiset.cons_inj_right _).mp hm)
    let σ₁ : Equiv.Perm (Fin (r + 1)) :=
      ⟨Fin.lastCases (Fin.last r) (fun i ↦ (σ₀ i).castSucc),
        Fin.lastCases (Fin.last r) (fun i ↦ (σ₀.symm i).castSucc),
        fun i ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) i,
        fun i ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) i⟩
    refine ⟨σ₁.trans τ, funext fun b ↦ ?_⟩
    refine Fin.lastCases ?_ (fun j ↦ ?_) b
    · simp [σ₁, hτ_last]
    · have hj := congrFun hσ₀ j
      simpa [σ₁] using hj

/-- Appending $n - m$ zeroes reduces size $m \le n$ to size $n$; by Newton's identities
(`TauCeti.newtonPolynomial`), any two $m$-tuples $x, y$ over a characteristic-zero field $K$
satisfying `IsPTE n x y` with $m \le n$ define the exact same multiset $\{x_i\} = \{y_i\}$. -/
theorem isPTE_multiset_eq_of_le {K : Type*} [Field K] [CharZero K] {m n : ℕ} (hmn : m ≤ n)
    {x y : Fin m → K} (h : IsPTE n x y) :
    Finset.univ.val.map x = Finset.univ.val.map y := by
  let sx : Multiset K := Finset.univ.val.map x + Multiset.replicate (n - m) 0
  let sy : Multiset K := Finset.univ.val.map y + Multiset.replicate (n - m) 0
  have hcard_x : Multiset.card sx = n := by
    simp [sx, Nat.add_sub_of_le hmn]
  have hcard_y : Multiset.card sy = n := by
    simp [sy, Nat.add_sub_of_le hmn]
  have hpow_eq : ∀ j : ℕ, 1 ≤ j → j ≤ n →
      (sx.map (· ^ j)).sum = (sy.map (· ^ j)).sum := by
    intro j hj1 hjn
    have hj0 : j ≠ 0 := by omega
    have hx_sum : (sx.map (· ^ j)).sum = powerSum j x := by
      rw [Multiset.map_add, Multiset.sum_add, Multiset.map_map, Multiset.map_replicate,
        zero_pow hj0, Multiset.sum_replicate, smul_zero, add_zero]
      rfl
    have hy_sum : (sy.map (· ^ j)).sum = powerSum j y := by
      rw [Multiset.map_add, Multiset.sum_add, Multiset.map_map, Multiset.map_replicate,
        zero_pow hj0, Multiset.sum_replicate, smul_zero, add_zero]
      rfl
    rw [hx_sum, hy_sum, h j hj1 hjn]
  have hnewton_coeff :
      ∀ k ≤ n,
        TauCeti.newtonCoeff (fun j ↦ (sx.map (· ^ j)).sum) k =
          TauCeti.newtonCoeff (fun j ↦ (sy.map (· ^ j)).sum) k := by
    intro k hk
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      rcases eq_or_ne k 0 with rfl | hk0
      · simp
      · rw [TauCeti.newtonCoeff_of_ne_zero _ hk0, TauCeti.newtonCoeff_of_ne_zero _ hk0]
        congr 2
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        rcases Finset.mem_filter.mp ha with ⟨ha_anti, ha_lt⟩
        have hab : a.1 + a.2 = k := Finset.mem_antidiagonal.mp ha_anti
        have ha2_pos : 1 ≤ a.2 := by omega
        have ha2_le : a.2 ≤ n := by omega
        have ha1_le : a.1 ≤ n := by omega
        rw [ih a.1 ha_lt ha1_le, hpow_eq a.2 ha2_pos ha2_le]
  have hpoly :
      TauCeti.newtonPolynomial (fun j ↦ (sx.map (· ^ j)).sum) n =
        TauCeti.newtonPolynomial (fun j ↦ (sy.map (· ^ j)).sum) n := by
    rw [TauCeti.newtonPolynomial_eq_monicOfCoeff, TauCeti.newtonPolynomial_eq_monicOfCoeff]
    congr 1
    funext i
    rw [hnewton_coeff (n - i) (Nat.sub_le n i)]
  have hroots : sx = sy := by
    have hx_r := TauCeti.roots_newtonPolynomial_sum_map_pow sx
    have hy_r := TauCeti.roots_newtonPolynomial_sum_map_pow sy
    rw [hcard_x] at hx_r
    rw [hcard_y] at hy_r
    rw [← hx_r, hpoly, hy_r]
  exact add_right_cancel hroots

/-- For $m \le n$ over a characteristic-zero field, every solution $(x, y)$ of `IsPTE n x y`
satisfies $y = x \circ \sigma$ for some permutation $\sigma \in S_m$. -/
theorem exists_perm_of_isPTE_of_le {K : Type*} [Field K] [CharZero K] {m n : ℕ} (hmn : m ≤ n)
    {x y : Fin m → K} (h : IsPTE n x y) :
    ∃ σ : Equiv.Perm (Fin m), y = x ∘ σ :=
  multiset_map_fin_eq_iff_exists_perm y x (isPTE_multiset_eq_of_le hmn h).symm

end SmallSizePTE

/-! ### 4. Half-sum / half-difference coordinates $(u_i, v_i)$ -/

section UVCoordinates

variable {K : Type*} [Field K] {m : ℕ}

/-- Half-sum coordinate $u_i = (x_i + y_i)/2$. -/
noncomputable def toU (x y : Fin m → K) (i : Fin m) : K :=
  (x i + y i) / 2

/-- Unapplied definition of `toU`. -/
theorem toU_def (x y : Fin m → K) : toU x y = fun i ↦ (x i + y i) / 2 := by
  ext i; rfl

@[simp, grind =]
theorem toU_apply (x y : Fin m → K) (i : Fin m) : toU x y i = (x i + y i) / 2 := by
  rfl

/-- Half-difference coordinate $v_i = (x_i - y_i)/2$. -/
noncomputable def toV (x y : Fin m → K) (i : Fin m) : K :=
  (x i - y i) / 2

/-- Unapplied definition of `toV`. -/
theorem toV_def (x y : Fin m → K) : toV x y = fun i ↦ (x i - y i) / 2 := by
  ext i; rfl

@[simp, grind =]
theorem toV_apply (x y : Fin m → K) (i : Fin m) : toV x y i = (x i - y i) / 2 := by
  rfl

/-- Inverse coordinate $x_i = u_i + v_i$. -/
def fromUVX (u v : Fin m → K) (i : Fin m) : K :=
  u i + v i

/-- Unapplied definition of `fromUVX`. -/
theorem fromUVX_def (u v : Fin m → K) : fromUVX u v = fun i ↦ u i + v i := by
  ext i; rfl

@[simp, grind =]
theorem fromUVX_apply (u v : Fin m → K) (i : Fin m) : fromUVX u v i = u i + v i := by
  rfl

/-- Inverse coordinate $y_i = u_i - v_i$. -/
def fromUVY (u v : Fin m → K) (i : Fin m) : K :=
  u i - v i

/-- Unapplied definition of `fromUVY`. -/
theorem fromUVY_def (u v : Fin m → K) : fromUVY u v = fun i ↦ u i - v i := by
  ext i; rfl

@[simp, grind =]
theorem fromUVY_apply (u v : Fin m → K) (i : Fin m) : fromUVY u v i = u i - v i := by
  rfl

/-- Over a characteristic-zero field, `fromUVX` and `fromUVY` invert `toU` and `toV`. -/
theorem fromUV_toUV [CharZero K] (x y : Fin m → K) :
    fromUVX (toU x y) (toV x y) = x ∧ fromUVY (toU x y) (toV x y) = y := by
  constructor
  · ext i; simp only [fromUVX_apply, toU_apply, toV_apply]; ring
  · ext i; simp only [fromUVY_apply, toU_apply, toV_apply]; ring

/-- Over a characteristic-zero field, `toU` and `toV` invert `fromUVX` and `fromUVY`. -/
theorem toUV_fromUV [CharZero K] (u v : Fin m → K) :
    toU (fromUVX u v) (fromUVY u v) = u ∧ toV (fromUVX u v) (fromUVY u v) = v := by
  constructor
  · ext i; simp only [toU_apply, fromUVX_apply, fromUVY_apply]; ring
  · ext i; simp only [toV_apply, fromUVX_apply, fromUVY_apply]; ring

/-- **System (2) in $(u_i, v_i)$ coordinates** (`\label{eq:pteuv}`):
$\sum_i u_i = 0$, $\sum_i v_i = 0$, $\sum_i u_i v_i = 0$, and
$\sum_i (3 u_i^2 v_i + v_i^3) = 0$. -/
def IsPTEUV {R : Type*} [CommRing R] (u v : Fin m → R) : Prop :=
  (∑ i, u i = 0) ∧ (∑ i, v i = 0) ∧ (∑ i, u i * v i = 0) ∧
    (∑ i, (3 * u i ^ 2 * v i + v i ^ 3) = 0)

/-- Definitional unfolding of `IsPTEUV`. -/
theorem isPTEUV_def {R : Type*} [CommRing R] (u v : Fin m → R) :
    IsPTEUV u v =
      ((∑ i, u i = 0) ∧ (∑ i, v i = 0) ∧ (∑ i, u i * v i = 0) ∧
        (∑ i, (3 * u i ^ 2 * v i + v i ^ 3) = 0)) := by
  rfl

@[simp, grind =]
theorem isPTEUV_iff {R : Type*} [CommRing R] {u v : Fin m → R} :
    IsPTEUV u v ↔
      (∑ i, u i = 0) ∧ (∑ i, v i = 0) ∧ (∑ i, u i * v i = 0) ∧
        (∑ i, (3 * u i ^ 2 * v i + v i ^ 3) = 0) := by
  rfl

/-- Over any characteristic-zero field, $(u, v)$ satisfies `IsPTEUV` if and only if
$(x, y) = (u + v, u - v)$ satisfies `IsDegreeThreePTE` with the orbit-fixing condition
$\sum_i x_i = 0$. -/
theorem isPTEUV_iff_isDegreeThreePTE_fromUV [CharZero K] {u v : Fin m → K} :
    IsPTEUV u v ↔ IsDegreeThreePTE (fromUVX u v) (fromUVY u v) ∧ ∑ i, fromUVX u v i = 0 := by
  rw [isPTEUV_iff, isDegreeThreePTE_iff]
  simp only [fromUVX_apply, fromUVY_apply]
  set sx1 : K := ∑ i, (u i + v i)
  set sy1 : K := ∑ i, (u i - v i)
  set sx2 : K := ∑ i, (u i + v i) ^ 2
  set sy2 : K := ∑ i, (u i - v i) ^ 2
  set sx3 : K := ∑ i, (u i + v i) ^ 3
  set sy3 : K := ∑ i, (u i - v i) ^ 3
  set su : K := ∑ i, u i
  set sv : K := ∑ i, v i
  set suv : K := ∑ i, u i * v i
  set sc : K := ∑ i, (3 * u i ^ 2 * v i + v i ^ 3)
  have hdiff1 : sx1 - sy1 = 2 * sv := by
    dsimp [sx1, sy1, sv]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hsum1 : sx1 + sy1 = 2 * su := by
    dsimp [sx1, sy1, su]
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hdiff2 : sx2 - sy2 = 4 * suv := by
    dsimp [sx2, sy2, suv]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hdiff3 : sx3 - sy3 = 2 * sc := by
    dsimp [sx3, sy3, sc]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have h2ne : (2 : K) ≠ 0 := two_ne_zero
  have h4ne : (4 : K) ≠ 0 := by norm_num
  constructor
  · rintro ⟨hu, hv, huv, hc⟩
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · exact sub_eq_zero.mp (by rw [hdiff1, hv, mul_zero])
    · exact sub_eq_zero.mp (by rw [hdiff2, huv, mul_zero])
    · exact sub_eq_zero.mp (by rw [hdiff3, hc, mul_zero])
    · have hxy : sx1 = sy1 := sub_eq_zero.mp (by rw [hdiff1, hv, mul_zero])
      have h2x : 2 * sx1 = 0 := by
        calc
          2 * sx1 = sx1 + sy1 := by rw [hxy]; ring
          _ = 2 * su := hsum1
          _ = 0 := by rw [hu, mul_zero]
      exact (mul_eq_zero.mp h2x).resolve_left h2ne
  · rintro ⟨⟨h1, h2, h3⟩, hx0⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h2u : 2 * su = 0 := by rw [← hsum1, ← h1, hx0, add_zero]
      exact (mul_eq_zero.mp h2u).resolve_left h2ne
    · have h2v : 2 * sv = 0 := by rw [← hdiff1, h1, sub_self]
      exact (mul_eq_zero.mp h2v).resolve_left h2ne
    · have h4uv : 4 * suv = 0 := by rw [← hdiff2, h2, sub_self]
      exact (mul_eq_zero.mp h4uv).resolve_left h4ne
    · have h2c : 2 * sc = 0 := by rw [← hdiff3, h3, sub_self]
      exact (mul_eq_zero.mp h2c).resolve_left h2ne

/-- Direct equivalence for $(x, y)$: `IsDegreeThreePTE x y ∧ ∑ x_i = 0` holds if and only if
`IsPTEUV (toU x y) (toV x y)` holds. -/
theorem isDegreeThreePTE_zeroSum_iff_uv [CharZero K] {x y : Fin m → K} :
    (IsDegreeThreePTE x y ∧ ∑ i, x i = 0) ↔ IsPTEUV (toU x y) (toV x y) := by
  rw [isPTEUV_iff_isDegreeThreePTE_fromUV]
  obtain ⟨hx, hy⟩ := fromUV_toUV x y
  rw [hx, hy]

end UVCoordinates

end Papers.arxiv_2610_26092

end
