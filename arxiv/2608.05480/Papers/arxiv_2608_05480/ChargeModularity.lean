module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenny Lau, Ken Ono, "Modularity of Point
   Counts for the Curves $X^a=Y^b$: New Rogers--Ramanujan Identities", arXiv:2608.05480,
   https://arxiv.org/abs/2608.05480. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.NumberTheory.ModularForms.LevelThetaQuotient
public import PaperLib.NumberTheory.NumericalSemigroup.CurvePointCount
public import PaperLib.NumberTheory.QSeries.WarnaarAndrewsGordon

import TauCeti.Analysis.SpecialFunctions.QPochhammer
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Charge Residue Formulas, Theta Product Identification, and $\Gamma(b + 3)$ Modularity

This module formalizes Warnaar's $A_2$ Andrews--Gordon identities, the residue-class evaluation of
the $(3, b)$-charge $r_{3,b}(i)$ modulo $L = b + 3$, the identification of the infinite product
$P_{3,b}(q) = \prod_{i \ge 1} (1 - q^i)^{-r_{3,b}(i)}$ with level-$(b + 3)$ Jacobi theta quotients,
and the resulting modularity with finite-order character on $\Gamma(b + 3)$ and cusp meromorphicity
in Kenny Lau and Ken Ono, *"Modularity of Point Counts for the Curves $X^a = Y^b$: New
Rogers--Ramanujan Identities"* (`arXiv:2608.05480v1`) under standard Lean axioms.

## Main declarations

* `warnaar_a2_minus`, `warnaar_a2_plus`: Warnaar's $A_2$ Andrews--Gordon identities.
* `semigroupCharge_three_eq`, `semigroupCharge_three_mul_sub_one`,
  `semigroupCharge_three_mul_add_one`: residue-class formulas and distinctness for $r_{3,b}(i)$.
* `thetaShifts3`, `semigroupChargeProduct_three_mul_sub_one`,
  `semigroupChargeProduct_three_mul_add_one`, `semigroupChargeProduct_three_eq_thetaQuotient`,
  `semigroupChargeProduct_three_ten`: infinite-product identifications with Jacobi theta quotients.
* `levelThetaQuotientExponent_thetaShifts3`, `modularChargeFunction3`, `modularChargeCharacter3`,
  `modularChargeFunction3_smul`, `exists_rat_cusp_asymptotics_modularChargeFunction3`: modularity
  with character on $\Gamma(b + 3)$ and rational-$q$-power cusp asymptotics.

## Source correspondence

- Source: `main.tex` (`arXiv:2608.05480v1`)
  - `\label{prop:warnaar}`, `\label{eq:WarnaarMinus}`, `\label{eq:WarnaarPlus}`:
    `warnaar_a2_minus`, `warnaar_a2_minus_prod`, `warnaar_a2_plus`, `warnaar_a2_plus_prod`.
  - `\label{eq:charge}`, `\label{eq:Pab}`, `\label{eq:prod-minus}`, `\label{eq:prod-plus}`:
    `semigroupCharge_three_eq`, `semigroupCharge_three_mul_sub_one`,
    `semigroupCharge_three_mul_add_one`, `semigroupChargeProduct_three_mul_sub_one`,
    `semigroupChargeProduct_three_mul_add_one`, `semigroupChargeProduct_three_eq_thetaQuotient`,
    `semigroupChargeProduct_three_ten`.
  - `\label{thm:main}` (part 3 modularity): `levelThetaQuotientExponent_thetaShifts3`,
    `modularChargeFunction3`, `modularChargeFunction3_eq_levelThetaQuotientModularUnit`,
    `mdifferentiable_modularChargeFunction3`, `modularChargeFunction3_ne_zero`,
    `modularChargeCharacter3`, `modularChargeCharacter3_pow`, `modularChargeFunction3_smul`,
    `exists_rat_cusp_asymptotics_modularChargeFunction3`.
-/

public section

namespace Papers.arxiv_2608_05480

open Complex Filter
open UpperHalfPlane hiding I
open scoped Manifold MatrixGroups ModularForm Real Topology

/-! ### 1. Warnaar's $A_2$ Andrews--Gordon Identities -/

/-- Warnaar's negative $A_2$ Andrews--Gordon identity for $k \ge 2$ and $\lVert q \rVert < 1$. -/
theorem warnaar_a2_minus {q : ℂ} (hq : ‖q‖ < 1) {k : ℕ} (hk : 2 ≤ k) :
    (∑' r : Fin k → ℕ, ∑' m : Fin (k - 1) → ℕ, QSeries.warnaarA2MinusTermOfGeTwo q hk r m) =
      (TauCeti.qPochhammerInf (q ^ (3 * k + 2)) (q ^ (3 * k + 2))) ^ 2 /
        (TauCeti.qPochhammerInf q q) ^ 2 * (TauCeti.qTheta (q ^ (3 * k + 2)) (q ^ k) *
          TauCeti.qTheta (q ^ (3 * k + 2)) (q ^ (k + 1)) *
          TauCeti.qTheta (q ^ (3 * k + 2)) (q ^ (k + 1))) := by
  rw [QSeries.tsum_warnaarA2MinusOfGeTwo hq hk]; ring

/-- Joint product-sum formulation of `warnaar_a2_minus` for $k \ge 2$ and $\lVert q \rVert < 1$. -/
theorem warnaar_a2_minus_prod {q : ℂ} (hq : ‖q‖ < 1) {k : ℕ} (hk : 2 ≤ k) :
    (∑' p : (Fin k → ℕ) × (Fin (k - 1) → ℕ), QSeries.warnaarA2MinusTermOfGeTwo q hk p.1 p.2) =
      (TauCeti.qPochhammerInf (q ^ (3 * k + 2)) (q ^ (3 * k + 2))) ^ 2 /
        (TauCeti.qPochhammerInf q q) ^ 2 * (TauCeti.qTheta (q ^ (3 * k + 2)) (q ^ k) *
          TauCeti.qTheta (q ^ (3 * k + 2)) (q ^ (k + 1)) *
          TauCeti.qTheta (q ^ (3 * k + 2)) (q ^ (k + 1))) := by
  rw [QSeries.tsum_warnaarA2MinusOfGeTwo_prod hq hk]; ring

/-- Warnaar's positive $A_2$ Andrews--Gordon identity for $k \ge 1$ and $\lVert q \rVert < 1$. -/
theorem warnaar_a2_plus {q : ℂ} (hq : ‖q‖ < 1) {k : ℕ} (hk : 1 ≤ k) :
    (∑' r : Fin k → ℕ, ∑' m : Fin k → ℕ, QSeries.warnaarA2PlusTermOfPos q hk r m) =
      (TauCeti.qPochhammerInf (q ^ (3 * k + 4)) (q ^ (3 * k + 4))) ^ 2 /
        (TauCeti.qPochhammerInf q q) ^ 2 * (TauCeti.qTheta (q ^ (3 * k + 4)) (q ^ (k + 1)) *
          TauCeti.qTheta (q ^ (3 * k + 4)) (q ^ (k + 1)) *
          TauCeti.qTheta (q ^ (3 * k + 4)) (q ^ (k + 2))) := by
  rw [QSeries.tsum_warnaarA2PlusOfPos hq hk]; ring

/-- Joint product-sum formulation of `warnaar_a2_plus` for $k \ge 1$ and $\lVert q \rVert < 1$. -/
theorem warnaar_a2_plus_prod {q : ℂ} (hq : ‖q‖ < 1) {k : ℕ} (hk : 1 ≤ k) :
    (∑' p : (Fin k → ℕ) × (Fin k → ℕ), QSeries.warnaarA2PlusTermOfPos q hk p.1 p.2) =
      (TauCeti.qPochhammerInf (q ^ (3 * k + 4)) (q ^ (3 * k + 4))) ^ 2 /
        (TauCeti.qPochhammerInf q q) ^ 2 * (TauCeti.qTheta (q ^ (3 * k + 4)) (q ^ (k + 1)) *
          TauCeti.qTheta (q ^ (3 * k + 4)) (q ^ (k + 1)) *
          TauCeti.qTheta (q ^ (3 * k + 4)) (q ^ (k + 2))) := by
  rw [QSeries.tsum_warnaarA2PlusOfPos_prod hq hk]; ring

/-! ### 2. Residue-Class Evaluation of the $(3, b)$-Charge $r_{3,b}(i)$ -/

private lemma emod_eq_iff_dvd_sub {L x r : ℤ} (hr0 : 0 ≤ r) (hrL : r < L) :
    x % L = r ↔ L ∣ (x - r) := by
  refine ⟨fun h ↦ ⟨x / L, ?_⟩, ?_⟩
  · have hdiv := Int.mul_ediv_add_emod x L; linarith
  · rintro ⟨t, ht⟩
    rw [show x = r + L * t by linarith, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hr0 hrL]

private lemma emod_eq_sub_iff_dvd_add {L x c : ℤ} (hc0 : 0 < c) (hcL : c ≤ L) :
    x % L = L - c ↔ L ∣ (x + c) := by
  rw [emod_eq_iff_dvd_sub (by omega) (by omega)]
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨t + 1, by linarith⟩, fun ⟨t, ht⟩ ↦ ⟨t - 1, by linarith⟩⟩

private lemma coprime_three_mul_sub_one {k : ℕ} (hk : 1 ≤ k) : Nat.Coprime 3 (3 * k - 1) :=
  Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)

private lemma coprime_three_mul_add_one (k : ℕ) : Nat.Coprime 3 (3 * k + 1) :=
  Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)

private lemma eq_three_mul_add_one_or_sub_one {b : ℕ} (hb : 3 < b) (hcop : Nat.Coprime 3 b) :
    (∃ k : ℕ, 1 ≤ k ∧ b = 3 * k + 1) ∨ (∃ k : ℕ, 2 ≤ k ∧ b = 3 * k - 1) := by
  have hnot : ¬ 3 ∣ b := Nat.prime_three.coprime_iff_not_dvd.mp hcop
  rcases (by omega : b % 3 = 1 ∨ b % 3 = 2) with h1 | h2
  · exact Or.inl ⟨b / 3, by omega, by omega⟩
  · exact Or.inr ⟨(b + 1) / 3, by omega, by omega⟩

private lemma dvd_three_mul_iff_of_coprime {b : ℕ} (hb : 3 < b) (hcop : Nat.Coprime 3 b) (i : ℤ) :
    ((b + 3 : ℕ) : ℤ) ∣ 3 * i ↔ ((b + 3 : ℕ) : ℤ) ∣ i := by
  have hiso : IsCoprime ((b + 3 : ℕ) : ℤ) (3 : ℤ) := by
    rcases eq_three_mul_add_one_or_sub_one hb hcop with ⟨k, _, rfl⟩ | ⟨k, hk, rfl⟩
    · exact ⟨1, -((k : ℤ) + 1), by push_cast; ring⟩
    · refine ⟨-1, (k : ℤ) + 1, ?_⟩
      have hcast : ((3 * k - 1 + 3 : ℕ) : ℤ) = 3 * (k : ℤ) + 2 := by omega
      rw [hcast]; ring
  exact ⟨fun h ↦ hiso.dvd_of_dvd_mul_left h, fun h ↦ dvd_mul_of_dvd_right h 3⟩

/-- General evaluation of the $(3, b)$-charge $r_{3,b}(i)$ for $b > 3$ with $\gcd(3, b) = 1$:
modulo $L = b + 3$, $r_{3,b}(i)$ equals $0$ when $L \mid i$ or $3 i \equiv \pm 1 \pmod L$,
$1$ when $3 i \equiv \pm 2 \pmod L$, and $2$ otherwise. -/
theorem semigroupCharge_three_eq {b : ℕ} (hb : 3 < b) (hcop : Nat.Coprime 3 b) (i : ℤ) :
    AddSubmonoid.semigroupCharge 3 b i =
      if ((b + 3 : ℕ) : ℤ) ∣ i ∨ ((b + 3 : ℕ) : ℤ) ∣ (3 * i - 1) ∨
          ((b + 3 : ℕ) : ℤ) ∣ (3 * i + 1) then 0
      else if ((b + 3 : ℕ) : ℤ) ∣ (3 * i - 2) ∨ ((b + 3 : ℕ) : ℤ) ∣ (3 * i + 2) then 1
      else 2 := by
  set L : ℕ := b + 3
  have hL_pos : (0 : ℤ) < (L : ℤ) := by omega
  rw [AddSubmonoid.semigroupCharge_def, show 3 + b = L by omega, Nat.cast_ofNat,
    show min (3 : ℤ) (b : ℤ) = 3 by omega, AddSubmonoid.intModDist_def,
    ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (by omega)]
  set u : ℤ := (3 * i) % (L : ℤ)
  have hu0 : 0 ≤ u := Int.emod_nonneg _ hL_pos.ne'
  have huL : u < (L : ℤ) := Int.emod_lt_of_pos _ hL_pos
  have hd0 : ((L : ℤ) ∣ i) ↔ u = 0 := by
    rw [← dvd_three_mul_iff_of_coprime hb hcop i, ← Int.dvd_iff_emod_eq_zero]
  have hm1 : ((L : ℤ) ∣ (3 * i - 1)) ↔ u = 1 := (emod_eq_iff_dvd_sub (by omega) (by omega)).symm
  have hp1 : ((L : ℤ) ∣ (3 * i + 1)) ↔ u = (L : ℤ) - 1 :=
    (emod_eq_sub_iff_dvd_add (by omega) (by omega)).symm
  have hm2 : ((L : ℤ) ∣ (3 * i - 2)) ↔ u = 2 := (emod_eq_iff_dvd_sub (by omega) (by omega)).symm
  have hp2 : ((L : ℤ) ∣ (3 * i + 2)) ↔ u = (L : ℤ) - 2 :=
    (emod_eq_sub_iff_dvd_add (by omega) (by omega)).symm
  have hcast : ((min u.toNat ((L : ℤ) - u).toNat : ℕ) : ℤ) = min u ((L : ℤ) - u) := by
    rw [Nat.cast_min, Int.toNat_of_nonneg hu0, Int.toNat_of_nonneg (by omega)]
  rw [hcast]; simp only [hd0, hm1, hp1, hm2, hp2]; split_ifs <;> omega

private lemma dvd_three_mul_add_iff_modEq {L : ℤ} (hcop : IsCoprime L 3) (s u : ℤ)
    (hu : L ∣ (3 * u + s)) (i : ℤ) :
    L ∣ (3 * i + s) ↔ i ≡ u [ZMOD L] := by
  rw [Int.modEq_iff_dvd]
  refine ⟨fun h ↦ hcop.dvd_of_dvd_mul_left ?_, fun h ↦ ?_⟩
  · convert dvd_sub hu h using 1; ring
  · convert dvd_sub hu (dvd_mul_of_dvd_right h 3) using 1; ring

/-- Explicit residue-class formula for the charge $r_{3, 3k - 1}(i)$ ($k \ge 2$, modulus
$L = 3 k + 2$): $0$ on $0, \pm(k + 1) \bmod L$, $1$ on $\pm k \bmod L$, and $2$ elsewhere. -/
theorem semigroupCharge_three_mul_sub_one {k : ℕ} (hk : 2 ≤ k) (i : ℤ) :
    AddSubmonoid.semigroupCharge 3 (3 * k - 1) i =
      if i ≡ 0 [ZMOD (3 * k + 2 : ℤ)] ∨ i ≡ (k + 1 : ℤ) [ZMOD (3 * k + 2 : ℤ)] ∨
          i ≡ -(k + 1 : ℤ) [ZMOD (3 * k + 2 : ℤ)] then 0
      else if i ≡ (k : ℤ) [ZMOD (3 * k + 2 : ℤ)] ∨
          i ≡ -(k : ℤ) [ZMOD (3 * k + 2 : ℤ)] then 1
      else 2 := by
  rw [semigroupCharge_three_eq (by omega) (coprime_three_mul_sub_one (by omega)) i,
    show 3 * k - 1 + 3 = 3 * k + 2 by omega]
  set L : ℤ := 3 * (k : ℤ) + 2
  have hcop : IsCoprime L 3 := ⟨-1, (k : ℤ) + 1, by dsimp [L]; ring⟩
  rw [show ((3 * k + 2 : ℕ) : ℤ) = L by push_cast; ring, show 3 * i - 1 = 3 * i + (-1) by ring,
    show 3 * i - 2 = 3 * i + (-2) by ring]
  simp only [(Int.modEq_zero_iff_dvd (n := L) (a := i)).symm,
    dvd_three_mul_add_iff_modEq hcop (-1) ((k : ℤ) + 1) ⟨1, by dsimp [L]; ring⟩ i,
    dvd_three_mul_add_iff_modEq hcop 1 (-((k : ℤ) + 1)) ⟨-1, by dsimp [L]; ring⟩ i,
    dvd_three_mul_add_iff_modEq hcop (-2) (-(k : ℤ)) ⟨-1, by dsimp [L]; ring⟩ i,
    dvd_three_mul_add_iff_modEq hcop 2 (k : ℤ) ⟨1, by dsimp [L]; ring⟩ i,
    @or_comm (i ≡ -(k : ℤ) [ZMOD L]) (i ≡ (k : ℤ) [ZMOD L])]

/-- In the minus family ($b = 3k - 1$, $k \ge 2$, $L = 3k + 2$), the five special residue
representatives $0, k, L - k, k + 1, L - (k + 1)$ in $\{0, \dots, L - 1\}$ are pairwise
distinct. -/
theorem nodup_chargeResidues_minus {k : ℕ} (hk : 2 ≤ k) :
    ([0, k, 3 * k + 2 - k, k + 1, 3 * k + 2 - (k + 1)] : List ℕ).Nodup ∧
      ∀ r ∈ ([0, k, 3 * k + 2 - k, k + 1, 3 * k + 2 - (k + 1)] : List ℕ), r < 3 * k + 2 := by
  simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true, forall_eq_or_imp, forall_eq]; omega

/-- Explicit residue-class formula for the charge $r_{3, 3k + 1}(i)$ ($k \ge 1$, modulus
$L = 3 k + 4$): $0$ on $0, \pm(k + 1) \bmod L$, $1$ on $\pm(k + 2) \bmod L$, and $2$ elsewhere. -/
theorem semigroupCharge_three_mul_add_one {k : ℕ} (hk : 1 ≤ k) (i : ℤ) :
    AddSubmonoid.semigroupCharge 3 (3 * k + 1) i =
      if i ≡ 0 [ZMOD (3 * k + 4 : ℤ)] ∨ i ≡ (k + 1 : ℤ) [ZMOD (3 * k + 4 : ℤ)] ∨
          i ≡ -(k + 1 : ℤ) [ZMOD (3 * k + 4 : ℤ)] then 0
      else if i ≡ (k + 2 : ℤ) [ZMOD (3 * k + 4 : ℤ)] ∨
          i ≡ -(k + 2 : ℤ) [ZMOD (3 * k + 4 : ℤ)] then 1
      else 2 := by
  rw [semigroupCharge_three_eq (by omega) (coprime_three_mul_add_one k) i,
    show 3 * k + 1 + 3 = 3 * k + 4 by omega]
  set L : ℤ := 3 * (k : ℤ) + 4
  have hcop : IsCoprime L 3 := ⟨1, -((k : ℤ) + 1), by dsimp [L]; ring⟩
  rw [show ((3 * k + 4 : ℕ) : ℤ) = L by push_cast; ring, show 3 * i - 1 = 3 * i + (-1) by ring,
    show 3 * i - 2 = 3 * i + (-2) by ring]
  simp only [(Int.modEq_zero_iff_dvd (n := L) (a := i)).symm,
    dvd_three_mul_add_iff_modEq hcop (-1) (-((k : ℤ) + 1)) ⟨-1, by dsimp [L]; ring⟩ i,
    dvd_three_mul_add_iff_modEq hcop 1 ((k : ℤ) + 1) ⟨1, by dsimp [L]; ring⟩ i,
    dvd_three_mul_add_iff_modEq hcop (-2) ((k : ℤ) + 2) ⟨1, by dsimp [L]; ring⟩ i,
    dvd_three_mul_add_iff_modEq hcop 2 (-((k : ℤ) + 2)) ⟨-1, by dsimp [L]; ring⟩ i,
    @or_comm (i ≡ -(k + 1 : ℤ) [ZMOD L]) (i ≡ (k + 1 : ℤ) [ZMOD L])]

/-- In the plus family ($b = 3k + 1$, $k \ge 1$, $L = 3k + 4$), the five special residue
representatives $0, k + 1, L - (k + 1), k + 2, L - (k + 2)$ in $\{0, \dots, L - 1\}$ are pairwise
distinct. -/
theorem nodup_chargeResidues_plus {k : ℕ} (hk : 1 ≤ k) :
    ([0, k + 1, 3 * k + 4 - (k + 1), k + 2, 3 * k + 4 - (k + 2)] : List ℕ).Nodup ∧
      ∀ r ∈ ([0, k + 1, 3 * k + 4 - (k + 1), k + 2, 3 * k + 4 - (k + 2)] : List ℕ),
        r < 3 * k + 4 := by
  simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true, forall_eq_or_imp, forall_eq]; omega

/-! ### 3. Infinite-Product Identification $P_{3,b}(q) = \text{Theta Quotient}$ -/

private lemma hasProd_one_sub_pow_arith {L c : ℕ} (hL : 0 < L) {q : ℂ} (hq : ‖q‖ < 1) :
    HasProd (fun n : ℕ ↦ 1 - q ^ (L * n + c)) (TauCeti.qPochhammerInf (q ^ c) (q ^ L)) := by
  have hqL : ‖q ^ L‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hL.ne'
  have h1 : HasProd (fun n : ℕ ↦ 1 - q ^ (L * (n + 1) + c))
      (∏' n : ℕ, (1 - (q ^ L) ^ (n + 1) * q ^ c)) := by
    have heq : (fun n : ℕ ↦ 1 - q ^ (L * (n + 1) + c)) =
        fun n : ℕ ↦ 1 - (q ^ L) ^ (n + 1) * q ^ c := by ext n; simp only [← pow_mul, ← pow_add]
    rw [heq]; exact (TauCeti.multipliable_one_sub_pow_mul hqL (q ^ c)).hasProd
  simpa [TauCeti.qPochhammerInf_def] using
    HasProd.zero_mul (f := fun n ↦ 1 - q ^ (L * n + c)) h1

private lemma hasProd_one_sub_pow_arith_pow {L c : ℕ} (hL : 0 < L) {q : ℂ} (hq : ‖q‖ < 1)
    (e : ℕ) :
    HasProd (fun n : ℕ ↦ (1 - q ^ (L * n + c)) ^ e)
      ((TauCeti.qPochhammerInf (q ^ c) (q ^ L)) ^ e) := by
  induction e with
  | zero => exact hasProd_one
  | succ e ih => simpa only [pow_succ] using ih.mul (hasProd_one_sub_pow_arith hL hq)

private lemma semigroupCharge_add_mul_period (a b : ℕ) (i : ℤ) (n : ℕ) :
    AddSubmonoid.semigroupCharge a b (i + (n : ℤ) * ((a + b : ℕ) : ℤ)) =
      AddSubmonoid.semigroupCharge a b i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show i + ((n + 1 : ℕ) : ℤ) * ((a + b : ℕ) : ℤ) =
        (i + (n : ℤ) * ((a + b : ℕ) : ℤ)) + ((a + b : ℕ) : ℤ) by push_cast; ring,
      AddSubmonoid.semigroupCharge_periodic, ih]

private lemma semigroupChargeProduct_mul_qPochhammerInf_sq {b L : ℕ} (hb : 3 < b)
    (hcop : Nat.Coprime 3 b) (hL_eq : b + 3 = L) {q : ℂ} (hq : ‖q‖ < 1) :
    AddSubmonoid.semigroupChargeProduct 3 b q * (TauCeti.qPochhammerInf q q) ^ 2 =
      ∏ r : Fin L, (TauCeti.qPochhammerInf (q ^ (r.val + 1)) (q ^ L)) ^
        (2 - AddSubmonoid.semigroupCharge 3 b (r.val + 1)).toNat := by
  subst hL_eq
  have hL : 0 < b + 3 := by omega
  have : NeZero (b + 3) := ⟨hL.ne'⟩
  have hbase : HasProd (fun i : ℕ ↦ 1 - q ^ (i + 1)) (TauCeti.qPochhammerInf q q) := by
    simpa using hasProd_one_sub_pow_arith Nat.zero_lt_one hq (c := 1)
  have hsq : HasProd (fun i : ℕ ↦ (1 - q ^ (i + 1)) ^ 2) ((TauCeti.qPochhammerInf q q) ^ 2) := by
    simpa only [sq] using hbase.mul hbase
  have hprod :=
    ((AddSubmonoid.hasProd_semigroupChargeProduct 3 b hq).mul hsq).prod_fin_mul_add_nat (b + 3)
  let e : Fin (b + 3) → ℕ := fun r ↦ (2 - AddSubmonoid.semigroupCharge 3 b (r.val + 1)).toNat
  have hfin (s : Finset (Fin (b + 3))) :
      HasProd (fun n : ℕ ↦ ∏ r ∈ s, (1 - q ^ ((b + 3) * n + (r.val + 1))) ^ e r)
        (∏ r ∈ s, (TauCeti.qPochhammerInf (q ^ (r.val + 1)) (q ^ (b + 3))) ^ e r) := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using hasProd_one
    | insert r s hr ih =>
      simpa only [Finset.prod_insert hr] using (hasProd_one_sub_pow_arith_pow hL hq (e r)).mul ih
  refine hprod.unique ((hfin Finset.univ).congr_fun fun n ↦ Finset.prod_congr rfl fun r _ ↦ ?_)
  have hper : AddSubmonoid.semigroupCharge 3 b (((n * (b + 3) + r.val : ℕ) : ℤ) + 1) =
      AddSubmonoid.semigroupCharge 3 b (r.val + 1) := by
    rw [show ((n * (b + 3) + r.val : ℕ) : ℤ) + 1 =
      ((r.val : ℤ) + 1) + (n : ℤ) * ((3 + b : ℕ) : ℤ) by push_cast; ring,
      semigroupCharge_add_mul_period]
  have hle : AddSubmonoid.semigroupCharge 3 b (r.val + 1) ≤ 2 := by
    have hc := semigroupCharge_three_eq hb hcop (r.val + 1); split_ifs at hc <;> omega
  have hne : 1 - q ^ (n * (b + 3) + r.val + 1) ≠ 0 := fun h0 ↦ by
    have hnorm : ‖q ^ (n * (b + 3) + r.val + 1)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
    simp [(sub_eq_zero.mp h0).symm] at hnorm
  rw [hper, ← zpow_natCast _ 2, ← zpow_add₀ hne,
    show -AddSubmonoid.semigroupCharge 3 b (r.val + 1) + ((2 : ℕ) : ℤ) = (e r : ℤ) by
      dsimp [e]; omega, zpow_natCast,
    show n * (b + 3) + r.val + 1 = (b + 3) * n + (r.val + 1) by ring]

private lemma qPochhammerInf_pair_eq_qTheta {L d : ℕ} (hd1 : 1 ≤ d) (hdL : d < L) {q : ℂ}
    (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf (q ^ d) (q ^ L) * TauCeti.qPochhammerInf (q ^ (L - d)) (q ^ L) =
      TauCeti.qTheta (q ^ L) (q ^ d) := by
  have hqL : ‖q ^ L‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  rw [TauCeti.qTheta_eq_qPochhammerInf_mul hqL (q ^ d)]; congr 2
  rcases eq_or_ne q 0 with rfl | hq0
  · rw [zero_pow (by omega), zero_pow (by omega), zero_mul]
  · rw [show q ^ L = q ^ (L - d) * q ^ d by rw [← pow_add]; congr 1; omega,
      mul_inv_cancel_right₀ (pow_ne_zero d hq0)]

private lemma fin_succ_modEq_zero_iff {L : ℕ} (hL : 2 ≤ L) (r : Fin L) :
    ((r.val + 1 : ℤ) ≡ 0 [ZMOD (L : ℤ)]) ↔ r.val = L - 1 := by
  rw [Int.modEq_zero_iff_dvd]
  refine ⟨fun h ↦ ?_, fun hr ↦ by rw [hr]; exact ⟨1, by omega⟩⟩
  by_contra hne
  have h0 := Int.eq_zero_of_abs_lt_dvd h (by rw [abs_of_pos (by omega)]; omega); omega

private lemma fin_succ_modEq_pos_iff {L d : ℕ} (hd1 : 1 ≤ d) (hdL : d < L) (r : Fin L) :
    ((r.val + 1 : ℤ) ≡ (d : ℤ) [ZMOD (L : ℤ)]) ↔ r.val = d - 1 := by
  rw [Int.modEq_iff_dvd]
  refine ⟨fun h ↦ ?_, fun hr ↦ ⟨0, by omega⟩⟩
  have h0 := Int.eq_zero_of_abs_lt_dvd h (by rw [abs_lt]; omega); omega

private lemma fin_succ_modEq_neg_iff {L d : ℕ} (hd1 : 1 ≤ d) (hdL : d < L) (r : Fin L) :
    ((r.val + 1 : ℤ) ≡ -(d : ℤ) [ZMOD (L : ℤ)]) ↔ r.val = L - d - 1 := by
  have hmod : (-(d : ℤ)) ≡ ((L - d : ℕ) : ℤ) [ZMOD (L : ℤ)] :=
    Int.modEq_iff_dvd.mpr ⟨1, by omega⟩
  exact ⟨fun h ↦ (fin_succ_modEq_pos_iff (by omega) (by omega) r).mp (h.trans hmod),
    fun hr ↦ ((fin_succ_modEq_pos_iff (by omega) (by omega) r).mpr hr).trans hmod.symm⟩

private lemma fin_prod_five_classes {L d₁ d₂ : ℕ} (hL : 5 ≤ L) (hd₁ : 1 ≤ d₁ ∧ d₁ < L)
    (hd₂ : 1 ≤ d₂ ∧ d₂ < L) (hne : d₁ ≠ d₂ ∧ d₁ + d₂ ≠ L ∧ 2 * d₁ ≠ L ∧ 2 * d₂ ≠ L)
    (e : Fin L → ℕ)
    (he : ∀ r : Fin L, e r =
      if r.val = L - 1 ∨ r.val = d₁ - 1 ∨ r.val = L - d₁ - 1 then 2
      else if r.val = d₂ - 1 ∨ r.val = L - d₂ - 1 then 1 else 0)
    {q : ℂ} (hq : ‖q‖ < 1) :
    (∏ r : Fin L, (TauCeti.qPochhammerInf (q ^ (r.val + 1)) (q ^ L)) ^ e r) =
      (TauCeti.qPochhammerInf (q ^ L) (q ^ L)) ^ 2 *
        (TauCeti.qTheta (q ^ L) (q ^ d₁)) ^ 2 *
        TauCeti.qTheta (q ^ L) (q ^ d₂) := by
  classical
  let r₀ : Fin L := ⟨L - 1, by omega⟩
  let r₁ : Fin L := ⟨d₁ - 1, by omega⟩
  let r₁' : Fin L := ⟨L - d₁ - 1, by omega⟩
  let r₂ : Fin L := ⟨d₂ - 1, by omega⟩
  let r₂' : Fin L := ⟨L - d₂ - 1, by omega⟩
  let l : List (Fin L) := [r₀, r₁, r₁', r₂, r₂']
  have hnodup : l.Nodup := by
    simp only [l, r₀, r₁, r₁', r₂, r₂', List.nodup_cons, List.mem_cons, List.mem_nil_iff,
      or_false, not_or, not_false_eq_true, List.nodup_nil, Fin.mk.injEq, and_true]; omega
  have hsub : (∏ r : Fin L, (TauCeti.qPochhammerInf (q ^ (r.val + 1)) (q ^ L)) ^ e r) =
      ∏ r ∈ l.toFinset, (TauCeti.qPochhammerInf (q ^ (r.val + 1)) (q ^ L)) ^ e r := by
    refine (Finset.prod_subset (Finset.subset_univ l.toFinset) fun r _ hr ↦ ?_).symm
    rw [List.mem_toFinset] at hr
    have he0 : e r = 0 := by
      rw [he r]
      simp only [l, r₀, r₁, r₁', r₂, r₂', List.mem_cons, List.mem_nil_iff, or_false,
        Fin.ext_iff] at hr
      split_ifs <;> omega
    rw [he0, pow_zero]
  rw [hsub, List.prod_toFinset _ hnodup]
  simp only [l, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  have he0 : e r₀ = 2 := by rw [he]; simp [r₀]
  have he1 : e r₁ = 2 := by rw [he]; simp [r₁]
  have he1' : e r₁' = 2 := by rw [he]; simp [r₁']
  have he2 : e r₂ = 1 := by
    rw [he, ite_eq_right_iff.mpr fun h ↦ by dsimp [r₂] at h; rcases h with h | h | h <;> omega]
    exact ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl rfl) h
  have he2' : e r₂' = 1 := by
    rw [he, ite_eq_right_iff.mpr fun h ↦ by dsimp [r₂'] at h; rcases h with h | h | h <;> omega]
    exact ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr rfl) h
  rw [he0, he1, he1', he2, he2']
  simp only [r₀, r₁, r₁', r₂, r₂', show L - 1 + 1 = L by omega,
    show d₁ - 1 + 1 = d₁ by omega, show L - d₁ - 1 + 1 = L - d₁ by omega,
    show d₂ - 1 + 1 = d₂ by omega, show L - d₂ - 1 + 1 = L - d₂ by omega, pow_one]
  rw [← qPochhammerInf_pair_eq_qTheta hd₁.1 hd₁.2 hq,
    ← qPochhammerInf_pair_eq_qTheta hd₂.1 hd₂.2 hq]; ring

/-- Infinite-product identification in the minus family ($b = 3k - 1$, $k \ge 2$, modulus
$L = 3 k + 2$) for all $\lVert q \rVert < 1$. -/
theorem semigroupChargeProduct_three_mul_sub_one {k : ℕ} (hk : 2 ≤ k) {q : ℂ} (hq : ‖q‖ < 1) :
    AddSubmonoid.semigroupChargeProduct 3 (3 * k - 1) q =
      (TauCeti.qPochhammerInf (q ^ (3 * k + 2)) (q ^ (3 * k + 2))) ^ 2 /
          (TauCeti.qPochhammerInf q q) ^ 2 *
        (TauCeti.qTheta (q ^ (3 * k + 2)) (q ^ k) *
          TauCeti.qTheta (q ^ (3 * k + 2)) (q ^ (k + 1)) *
          TauCeti.qTheta (q ^ (3 * k + 2)) (q ^ (k + 1))) := by
  have hqq_ne : (TauCeti.qPochhammerInf q q) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq)
  have hprod := semigroupChargeProduct_mul_qPochhammerInf_sq (b := 3 * k - 1) (L := 3 * k + 2)
    (by omega) (coprime_three_mul_sub_one (by omega)) (by omega) hq
  let e : Fin (3 * k + 2) → ℕ :=
    fun r ↦ (2 - AddSubmonoid.semigroupCharge 3 (3 * k - 1) (r.val + 1)).toNat
  have he (r : Fin (3 * k + 2)) : e r =
      if r.val = (3 * k + 2) - 1 ∨ r.val = (k + 1) - 1 ∨ r.val = (3 * k + 2) - (k + 1) - 1 then 2
      else if r.val = k - 1 ∨ r.val = (3 * k + 2) - k - 1 then 1 else 0 := by
    dsimp only [e]; rw [semigroupCharge_three_mul_sub_one hk (r.val + 1),
      show (3 * (k : ℤ) + 2) = ((3 * k + 2 : ℕ) : ℤ) by push_cast; ring,
      show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by push_cast; ring]
    simp only [fin_succ_modEq_zero_iff (L := 3 * k + 2) (by omega) r,
      fin_succ_modEq_pos_iff (L := 3 * k + 2) (d := k + 1) (by omega) (by omega) r,
      fin_succ_modEq_neg_iff (L := 3 * k + 2) (d := k + 1) (by omega) (by omega) r,
      fin_succ_modEq_pos_iff (L := 3 * k + 2) (d := k) (by omega) (by omega) r,
      fin_succ_modEq_neg_iff (L := 3 * k + 2) (d := k) (by omega) (by omega) r]; split_ifs <;> rfl
  change AddSubmonoid.semigroupChargeProduct 3 (3 * k - 1) q * (TauCeti.qPochhammerInf q q) ^ 2 =
    ∏ r : Fin (3 * k + 2),
      (TauCeti.qPochhammerInf (q ^ (r.val + 1)) (q ^ (3 * k + 2))) ^ e r at hprod
  rw [fin_prod_five_classes (L := 3 * k + 2) (d₁ := k + 1) (d₂ := k) (by omega)
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega⟩ e he hq]
    at hprod
  rw [div_mul_eq_mul_div, eq_div_iff hqq_ne]; linear_combination hprod

/-- Infinite-product identification in the plus family ($b = 3k + 1$, $k \ge 1$, modulus
$L = 3 k + 4$) for all $\lVert q \rVert < 1$. -/
theorem semigroupChargeProduct_three_mul_add_one {k : ℕ} (hk : 1 ≤ k) {q : ℂ} (hq : ‖q‖ < 1) :
    AddSubmonoid.semigroupChargeProduct 3 (3 * k + 1) q =
      (TauCeti.qPochhammerInf (q ^ (3 * k + 4)) (q ^ (3 * k + 4))) ^ 2 /
        (TauCeti.qPochhammerInf q q) ^ 2 * (TauCeti.qTheta (q ^ (3 * k + 4)) (q ^ (k + 1)) *
          TauCeti.qTheta (q ^ (3 * k + 4)) (q ^ (k + 1)) *
          TauCeti.qTheta (q ^ (3 * k + 4)) (q ^ (k + 2))) := by
  have hqq_ne : (TauCeti.qPochhammerInf q q) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq)
  have hprod := semigroupChargeProduct_mul_qPochhammerInf_sq (b := 3 * k + 1) (L := 3 * k + 4)
    (by omega) (coprime_three_mul_add_one k) (by omega) hq
  let e : Fin (3 * k + 4) → ℕ :=
    fun r ↦ (2 - AddSubmonoid.semigroupCharge 3 (3 * k + 1) (r.val + 1)).toNat
  have he (r : Fin (3 * k + 4)) : e r =
      if r.val = (3 * k + 4) - 1 ∨ r.val = (k + 1) - 1 ∨ r.val = (3 * k + 4) - (k + 1) - 1 then 2
      else if r.val = (k + 2) - 1 ∨ r.val = (3 * k + 4) - (k + 2) - 1 then 1 else 0 := by
    dsimp only [e]; rw [semigroupCharge_three_mul_add_one hk (r.val + 1),
      show (3 * (k : ℤ) + 4) = ((3 * k + 4 : ℕ) : ℤ) by push_cast; ring,
      show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by push_cast; ring,
      show ((k : ℤ) + 2) = ((k + 2 : ℕ) : ℤ) by push_cast; ring]
    simp only [fin_succ_modEq_zero_iff (L := 3 * k + 4) (by omega) r,
      fin_succ_modEq_pos_iff (L := 3 * k + 4) (d := k + 1) (by omega) (by omega) r,
      fin_succ_modEq_neg_iff (L := 3 * k + 4) (d := k + 1) (by omega) (by omega) r,
      fin_succ_modEq_pos_iff (L := 3 * k + 4) (d := k + 2) (by omega) (by omega) r,
      fin_succ_modEq_neg_iff (L := 3 * k + 4) (d := k + 2) (by omega) (by omega) r]
    split_ifs <;> rfl
  change AddSubmonoid.semigroupChargeProduct 3 (3 * k + 1) q * (TauCeti.qPochhammerInf q q) ^ 2 =
    ∏ r : Fin (3 * k + 4),
      (TauCeti.qPochhammerInf (q ^ (r.val + 1)) (q ^ (3 * k + 4))) ^ e r at hprod
  rw [fin_prod_five_classes (L := 3 * k + 4) (d₁ := k + 1) (d₂ := k + 2) (by omega)
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega⟩ e he hq]
    at hprod
  rw [div_mul_eq_mul_div, eq_div_iff hqq_ne]; linear_combination hprod

/-- Uniform level-$(b + 3)$ Jacobi theta shift triple for $(3, b)$:
$(k + 1, k + 1, k + 2)$ when $b = 3k + 1$, and $(k, k + 1, k + 1)$ when $b = 3k - 1$. -/
def thetaShifts3 (b : ℕ) : Fin 3 → ℕ :=
  if b % 3 = 1 then ![b / 3 + 1, b / 3 + 1, b / 3 + 2]
  else ![(b + 1) / 3, (b + 1) / 3 + 1, (b + 1) / 3 + 1]
/-- Defining formula for `thetaShifts3`. -/
theorem thetaShifts3_def (b : ℕ) :
    thetaShifts3 b = if b % 3 = 1 then ![b / 3 + 1, b / 3 + 1, b / 3 + 2]
      else ![(b + 1) / 3, (b + 1) / 3 + 1, (b + 1) / 3 + 1] := by rw [thetaShifts3]
@[simp, grind =]
theorem thetaShifts3_three_mul_add_one (k : ℕ) :
    thetaShifts3 (3 * k + 1) = ![k + 1, k + 1, k + 2] := by
  rw [thetaShifts3, ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h,
    show (3 * k + 1) / 3 = k by omega]
@[simp, grind =]
theorem thetaShifts3_three_mul_sub_one {k : ℕ} (hk : 1 ≤ k) :
    thetaShifts3 (3 * k - 1) = ![k, k + 1, k + 1] := by
  rw [thetaShifts3, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
    show (3 * k - 1 + 1) / 3 = k by omega]

/-- For $b > 3$ coprime to $3$, every entry of `thetaShifts3 b` lies strictly between $1$ and
$b + 3$. -/
theorem thetaShifts3_bounds {b : ℕ} (hb : 3 < b) (hcop : Nat.Coprime 3 b) (j : Fin 3) :
    1 ≤ thetaShifts3 b j ∧ thetaShifts3 b j < b + 3 := by
  rcases eq_three_mul_add_one_or_sub_one hb hcop with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
  · rw [thetaShifts3_three_mul_add_one]; fin_cases j <;> simp <;> omega
  · rw [thetaShifts3_three_mul_sub_one (by omega)]; fin_cases j <;> simp <;> omega

/-- Uniform theta-quotient formula for $P_{3,b}(q)$ across all $b > 3$ coprime to $3$ on
$\lVert q \rVert < 1$. -/
theorem semigroupChargeProduct_three_eq_thetaQuotient {b : ℕ} (hb : 3 < b)
    (hcop : Nat.Coprime 3 b) {q : ℂ} (hq : ‖q‖ < 1) :
    AddSubmonoid.semigroupChargeProduct 3 b q =
      (TauCeti.qPochhammerInf (q ^ (b + 3)) (q ^ (b + 3))) ^ 2 /
          (TauCeti.qPochhammerInf q q) ^ 2 *
        ∏ j : Fin 3, TauCeti.qTheta (q ^ (b + 3)) (q ^ thetaShifts3 b j) := by
  rcases eq_three_mul_add_one_or_sub_one hb hcop with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
  · rw [semigroupChargeProduct_three_mul_add_one hk hq, thetaShifts3_three_mul_add_one,
      Fin.prod_univ_three, show 3 * k + 1 + 3 = 3 * k + 4 by omega]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Nat.succ_eq_add_one, mul_assoc]
  · rw [semigroupChargeProduct_three_mul_sub_one hk hq, thetaShifts3_three_mul_sub_one (by omega),
      Fin.prod_univ_three, show 3 * k - 1 + 3 = 3 * k + 2 by omega]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Nat.succ_eq_add_one, mul_assoc]

/-- Concrete specialization of the product side at $(a, b) = (3, 10)$ ($L = 13$, shifts
$(4, 4, 5)$) for all $\lVert q \rVert < 1$. -/
theorem semigroupChargeProduct_three_ten {q : ℂ} (hq : ‖q‖ < 1) :
    AddSubmonoid.semigroupChargeProduct 3 10 q =
      (TauCeti.qPochhammerInf (q ^ 13) (q ^ 13)) ^ 2 / (TauCeti.qPochhammerInf q q) ^ 2 *
        (TauCeti.qTheta (q ^ 13) (q ^ 4)) ^ 2 * TauCeti.qTheta (q ^ 13) (q ^ 5) := by
  have h := semigroupChargeProduct_three_mul_add_one (k := 3) (by decide) hq
  norm_num at h; linear_combination h

/-! ### 4. Modularity on $\Gamma(b + 3)$ and Cusp Asymptotics -/

/-- Closed-form identity for the Kubert--Lang rational $q$-exponent of $P_{3,b}(e^{2\pi i \tau})$:
for every $b > 3$ coprime to $3$, the exponent equals $-(b - 1) / (12 (b + 3))$. -/
theorem levelThetaQuotientExponent_thetaShifts3 {b : ℕ} (hb : 3 < b) (hcop : Nat.Coprime 3 b) :
    ModularForm.levelThetaQuotientExponent (b + 3) (thetaShifts3 b) =
      -(((b : ℚ) - 1) / (12 * ((b : ℚ) + 3))) := by
  rcases eq_three_mul_add_one_or_sub_one hb hcop with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
  · rw [thetaShifts3_three_mul_add_one, ModularForm.levelThetaQuotientExponent_def,
      Fin.sum_univ_three]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Nat.succ_eq_add_one]
    have hden : ((3 * k + 1 + 3 : ℕ) : ℚ) ≠ 0 := by positivity
    have hden2 : (12 : ℚ) * (((3 * k + 1 : ℕ) : ℚ) + 3) ≠ 0 := by positivity
    push_cast at hden hden2 ⊢; field_simp [hden, hden2]; ring
  · rw [thetaShifts3_three_mul_sub_one (by omega), ModularForm.levelThetaQuotientExponent_def,
      Fin.sum_univ_three]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Nat.succ_eq_add_one]
    have hsub : ((3 * k - 1 : ℕ) : ℚ) = 3 * (k : ℚ) - 1 := by
      exact_mod_cast (by omega : ((3 * k - 1 : ℕ) : ℤ) = 3 * (k : ℤ) - 1)
    have hL : ((3 * k - 1 + 3 : ℕ) : ℚ) = 3 * (k : ℚ) + 2 := by
      exact_mod_cast (by omega : ((3 * k - 1 + 3 : ℕ) : ℤ) = 3 * (k : ℤ) + 2)
    have hden : (3 * (k : ℚ) + 2) ≠ 0 := by positivity
    rw [hL, hsub, show (3 * (k : ℚ) - 1 + 3) = 3 * (k : ℚ) + 2 by ring]
    push_cast; field_simp [hden]; ring

/-- The $q$-power-corrected $(3, b)$-charge product $q^{-(b - 1) / (12 (b + 3))} P_{3,b}(q)$ on the
Poincaré upper half-plane $\mathbb{H}$ ($q = e^{2\pi i \tau}$). -/
noncomputable def modularChargeFunction3 (b : ℕ) (τ : ℍ) : ℂ :=
  cexp (2 * π * I * ((-(((b : ℚ) - 1) / (12 * ((b : ℚ) + 3))) : ℚ) : ℂ) * τ) *
    AddSubmonoid.semigroupChargeProduct 3 b (cexp (2 * π * I * τ))
/-- Defining formula for `modularChargeFunction3`. -/
theorem modularChargeFunction3_def (b : ℕ) (τ : ℍ) :
    modularChargeFunction3 b τ =
      cexp (2 * π * I * ((-(((b : ℚ) - 1) / (12 * ((b : ℚ) + 3))) : ℚ) : ℂ) * τ) *
        AddSubmonoid.semigroupChargeProduct 3 b (cexp (2 * π * I * τ)) := by
  rw [modularChargeFunction3]

/-- Identification of `modularChargeFunction3 b` with the level-$(b + 3)$ Kubert--Lang modular unit
attached to `thetaShifts3 b`. -/
theorem modularChargeFunction3_eq_levelThetaQuotientModularUnit {b : ℕ} (hb : 3 < b)
    (hcop : Nat.Coprime 3 b) (τ : ℍ) :
    modularChargeFunction3 b τ =
      ModularForm.levelThetaQuotientModularUnit (b + 3) (thetaShifts3 b) τ := by
  have hpow (n : ℕ) : (cexp (2 * π * I * (τ : ℂ))) ^ n = cexp (2 * π * I * (n : ℂ) * (τ : ℂ)) := by
    rw [← Complex.exp_nat_mul]; congr 1; ring
  rw [modularChargeFunction3_def, ← levelThetaQuotientExponent_thetaShifts3 hb hcop,
    semigroupChargeProduct_three_eq_thetaQuotient hb hcop
      (UpperHalfPlane.norm_exp_two_pi_I_lt_one τ),
    ModularForm.levelThetaQuotientModularUnit_def, hpow (b + 3)]; simp_rw [hpow]

/-- For $b > 3$ coprime to $3$, `modularChargeFunction3 b` is holomorphic on $\mathbb{H}$. -/
theorem mdifferentiable_modularChargeFunction3 {b : ℕ} (hb : 3 < b) (hcop : Nat.Coprime 3 b) :
    MDiff (modularChargeFunction3 b) := by
  rw [funext (modularChargeFunction3_eq_levelThetaQuotientModularUnit hb hcop)]
  exact ModularForm.mdifferentiable_levelThetaQuotientModularUnit (by omega) (thetaShifts3 b)

/-- For $b > 3$ coprime to $3$, `modularChargeFunction3 b` vanishes nowhere on $\mathbb{H}$. -/
theorem modularChargeFunction3_ne_zero {b : ℕ} (hb : 3 < b) (hcop : Nat.Coprime 3 b) (τ : ℍ) :
    modularChargeFunction3 b τ ≠ 0 := by
  rw [modularChargeFunction3_eq_levelThetaQuotientModularUnit hb hcop τ]
  exact ModularForm.levelThetaQuotientModularUnit_ne_zero (by omega) (thetaShifts3_bounds hb hcop) τ

/-- Multiplicative character $\chi_{3,b} : \Gamma(b + 3) \to \mathbb{C}^\times$ of
`modularChargeFunction3 b` on the principal congruence subgroup $\Gamma(b + 3)$. -/
noncomputable def modularChargeCharacter3 {b : ℕ} (hb : 3 < b) (hcop : Nat.Coprime 3 b) :
    CongruenceSubgroup.Gamma (b + 3) →* ℂˣ :=
  ModularForm.levelThetaQuotientCharacter (b + 3) (by omega) (thetaShifts3 b)
    (thetaShifts3_bounds hb hcop)
/-- Defining formula for `modularChargeCharacter3`. -/
theorem modularChargeCharacter3_def {b : ℕ} (hb : 3 < b) (hcop : Nat.Coprime 3 b) :
    modularChargeCharacter3 hb hcop =
      ModularForm.levelThetaQuotientCharacter (b + 3) (by omega) (thetaShifts3 b)
        (thetaShifts3_bounds hb hcop) := by rw [modularChargeCharacter3]

/-- Every value of `modularChargeCharacter3` on $\Gamma(b + 3)$ is a $(12 (b + 3))$-th root of 1. -/
theorem modularChargeCharacter3_pow {b : ℕ} (hb : 3 < b) (hcop : Nat.Coprime 3 b)
    (γ : CongruenceSubgroup.Gamma (b + 3)) :
    (modularChargeCharacter3 hb hcop γ : ℂ) ^ (12 * (b + 3)) = 1 := by
  rw [modularChargeCharacter3_def]
  exact ModularForm.levelThetaQuotientCharacter_pow (b + 3) (by omega) (thetaShifts3 b)
    (thetaShifts3_bounds hb hcop) γ

/-- Group-unit formulation of `modularChargeCharacter3_pow`. -/
theorem modularChargeCharacter3_pow_eq_one {b : ℕ} (hb : 3 < b) (hcop : Nat.Coprime 3 b)
    (γ : CongruenceSubgroup.Gamma (b + 3)) :
    modularChargeCharacter3 hb hcop γ ^ (12 * (b + 3)) = 1 := by
  ext; simpa using modularChargeCharacter3_pow hb hcop γ

/-- Weight-$0$ modular transformation of `modularChargeFunction3 b` on $\Gamma(b + 3)$ with
character `modularChargeCharacter3`. -/
theorem modularChargeFunction3_smul {b : ℕ} (hb : 3 < b) (hcop : Nat.Coprime 3 b)
    (γ : CongruenceSubgroup.Gamma (b + 3)) (τ : ℍ) :
    modularChargeFunction3 b (γ • τ) =
      (modularChargeCharacter3 hb hcop γ : ℂ) * modularChargeFunction3 b τ := by
  rw [modularChargeFunction3_eq_levelThetaQuotientModularUnit hb hcop (γ • τ),
    modularChargeFunction3_eq_levelThetaQuotientModularUnit hb hcop τ, modularChargeCharacter3_def]
  exact ModularForm.levelThetaQuotientModularUnit_smul (b + 3) (by omega) (thetaShifts3 b)
    (thetaShifts3_bounds hb hcop) γ τ

/-- Membership-hypothesis variant of `modularChargeFunction3_smul`. -/
theorem modularChargeFunction3_smul_of_mem {b : ℕ} (hb : 3 < b) (hcop : Nat.Coprime 3 b)
    {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma (b + 3)) (τ : ℍ) :
    modularChargeFunction3 b (γ • τ) =
      (modularChargeCharacter3 hb hcop ⟨γ, hγ⟩ : ℂ) * modularChargeFunction3 b τ :=
  modularChargeFunction3_smul hb hcop ⟨γ, hγ⟩ τ

/-- Meromorphic rational-$q$-power asymptotics of `modularChargeFunction3 b` at every cusp
$\sigma \in \mathrm{SL}(2, \mathbb{Z})$. -/
theorem exists_rat_cusp_asymptotics_modularChargeFunction3 {b : ℕ} (hb : 3 < b)
    (hcop : Nat.Coprime 3 b) (σ : SL(2, ℤ)) :
    ∃ (ν : ℚ) (c₀ : ℝ), 0 < c₀ ∧ Tendsto (fun τ : ℍ ↦
      ‖modularChargeFunction3 b (σ • τ)‖ / ‖cexp (2 * π * I * (τ : ℂ))‖ ^ (ν : ℝ))
      atImInfty (𝓝 c₀) := by
  obtain ⟨ν, c₀, hc₀, hlim⟩ :=
    ModularForm.exists_rat_tendsto_norm_levelThetaQuotientModularUnit_smul_div_rpow
      (L := b + 3) (by omega) (thetaShifts3_bounds hb hcop) σ
  exact ⟨ν, c₀, hc₀, hlim.congr fun τ ↦
    (modularChargeFunction3_eq_levelThetaQuotientModularUnit hb hcop (σ • τ)).symm ▸ rfl⟩

/-- Non-vacuity witness at $(a, b) = (3, 4)$ ($L = 7$) and $(a, b) = (3, 10)$ ($L = 13$): both
modular charge functions are nonzero at $\tau = i \in \mathbb{H}$. -/
theorem modularChargeFunction3_four_and_ten_I_ne_zero :
    modularChargeFunction3 4 UpperHalfPlane.I ≠ 0 ∧
      modularChargeFunction3 10 UpperHalfPlane.I ≠ 0 :=
  ⟨modularChargeFunction3_ne_zero (by decide) (by decide) UpperHalfPlane.I,
    modularChargeFunction3_ne_zero (by decide) (by decide) UpperHalfPlane.I⟩

end Papers.arxiv_2608_05480
