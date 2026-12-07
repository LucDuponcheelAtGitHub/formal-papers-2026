module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kanat Abdukhalikov, Gyanendra K. Verma,
   "Quasi-twisted codes and their connection with additive constacyclic codes over finite
   fields", arXiv:2603.06309 (v1), https://arxiv.org/abs/2603.06309. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_06309.SelfOrthogonality

/-!
# Concrete Self-Orthogonality and CSS Containment Examples (Section 7)

Formalization of Examples 7.1–7.4 from Section 7 (`\label{selfdualcodes}`) of Abdukhalikov and
Verma, *Quasi-twisted codes and their connection with additive constacyclic codes over finite
fields* (`arXiv:2603.06309v2`), in Lean under standard Lean axioms.

## Main declarations

* `example_7_1_euclidean_self_orthogonal` (Example 7.1): Euclidean self-orthogonality over
  `ZMod 3` at `m = 13`, `lam = -1`.
* `example_7_2_symplectic_self_orthogonal` (Example 7.2): symplectic self-orthogonality over
  `ZMod 3` at `m = 10`, `lam = -1`.
* `example_7_3_hermitian_self_orthogonal` (Example 7.3): Hermitian self-orthogonality over a
  characteristic-`2` field `E` with `w^2 + w + 1 = 0`, `σ w = w^2`, `m = 11`, `lam = w`.
* `example_7_4_css_dual_containment` (Example 7.4): CSS dual containment `C₁ ≤ C₂^{⊥_e}` over a
  characteristic-`2` field `E` with `w^2 + w + 1 = 0`, `m = 5`, `lam = w`.

## Source correspondence

* Section 7 (`\label{selfdualcodes}`): Examples 7.1, 7.2, 7.3, and 7.4.

## Formalization notes

None.
-/

public section

open Finset Polynomial TauCeti

namespace Papers.arxiv_2603_06309

local notation "CQuot" => ConstacyclicQuot
local notation "toCQuot" => toConstacyclicQuot
local notation "QTCode2" => QuasiTwistedCode2

/-! #### Concrete Examples -/

local instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨by decide⟩

private lemma reverse_eq_of_natDegree_eq {R : Type*} [Semiring R] {d : ℕ} {p q : R[X]}
    (hp : p.natDegree = d) (h : ∀ k ≤ d, q.coeff k = p.coeff (d - k))
    (hq : ∀ k, d < k → q.coeff k = 0) : p.reverse = q := by
  ext k; rw [coeff_reverse, hp]
  by_cases hk : k ≤ d
  · rw [revAt_le hk, h k hk]
  · have hlt : d < k := Nat.lt_of_not_ge hk
    rw [revAt_eq_self_of_lt hlt, hq k hlt, coeff_eq_zero_of_natDegree_lt (hp ▸ hlt)]

private lemma degree_C_mul_X_pow_le' {R : Type*} [CommRing R] (a : R) (k : ℕ) :
    (C a * X ^ k).degree ≤ (k : WithBot ℕ) := by
  have h := (degree_mul_le (C a) (X ^ k)).trans (add_le_add degree_C_le (degree_X_pow_le k))
  rwa [zero_add] at h

private lemma degree_C_mul_X_le' {R : Type*} [CommRing R] (a : R) :
    (C a * X).degree ≤ (1 : WithBot ℕ) := by
  rw [← pow_one (X : R[X])]
  exact degree_C_mul_X_pow_le' a 1

private lemma degree_poly_deg1 {R : Type*} [CommRing R] [IsDomain R] (a : R) :
    (X + C a).degree = 1 := by
  simp

private lemma degree_poly2_le {R : Type*} [CommRing R] (a b c : R) :
    (C a * X ^ 2 + C b * X + C c).degree ≤ (2 : WithBot ℕ) :=
  (degree_add_le _ _).trans (max_le ((degree_add_le _ _).trans (max_le
    (degree_C_mul_X_pow_le' a 2) ((degree_C_mul_X_le' b).trans (by decide))))
    (degree_C_le.trans (by decide)))

private lemma degree_poly3_le {R : Type*} [CommRing R] (a b c d : R) :
    (C a * X ^ 3 + C b * X ^ 2 + C c * X + C d).degree ≤ (3 : WithBot ℕ) :=
  (degree_add_le _ _).trans (max_le ((degree_add_le _ _).trans (max_le
    ((degree_add_le _ _).trans (max_le (degree_C_mul_X_pow_le' a 3)
      ((degree_C_mul_X_pow_le' b 2).trans (by decide))))
    ((degree_C_mul_X_le' c).trans (by decide)))) (degree_C_le.trans (by decide)))

private lemma degree_poly4_le {R : Type*} [CommRing R] (a b c d e : R) :
    (C a * X ^ 4 + C b * X ^ 3 + C c * X ^ 2 + C d * X + C e).degree ≤ (4 : WithBot ℕ) :=
  (degree_add_le _ _).trans (max_le ((degree_add_le _ _).trans (max_le
    ((degree_add_le _ _).trans (max_le ((degree_add_le _ _).trans (max_le
      (degree_C_mul_X_pow_le' a 4) ((degree_C_mul_X_pow_le' b 3).trans (by decide))))
      ((degree_C_mul_X_pow_le' c 2).trans (by decide))))
    ((degree_C_mul_X_le' d).trans (by decide)))) (degree_C_le.trans (by decide)))

private lemma degree_poly_deg2 {R : Type*} [CommRing R] {a b c : R} (ha : a ≠ 0) :
    (C a * X ^ 2 + C b * X + C c).degree = 2 := by
  have hlt : (C b * X + C c).degree < (C a * X ^ 2).degree := by
    rw [degree_C_mul_X_pow 2 ha]
    exact (degree_add_le _ _).trans_lt (max_lt
      ((degree_C_mul_X_le' b).trans_lt (by decide)) (degree_C_le.trans_lt (by decide)))
  rw [add_assoc, degree_add_eq_left_of_degree_lt hlt, degree_C_mul_X_pow 2 ha]; rfl

private lemma degree_poly_deg3 {R : Type*} [CommRing R] {a b c d : R} (ha : a ≠ 0) :
    (C a * X ^ 3 + C b * X ^ 2 + C c * X + C d).degree = 3 := by
  have heq : C a * X ^ 3 + C b * X ^ 2 + C c * X + C d =
      C a * X ^ 3 + (C b * X ^ 2 + C c * X + C d) := by ring
  have hlt : (C b * X ^ 2 + C c * X + C d).degree < (C a * X ^ 3).degree := by
    rw [degree_C_mul_X_pow 3 ha]; exact (degree_poly2_le b c d).trans_lt (by decide)
  rw [heq, degree_add_eq_left_of_degree_lt hlt, degree_C_mul_X_pow 3 ha]; rfl

private lemma degree_poly_deg4 {R : Type*} [CommRing R] {a b c d e : R} (ha : a ≠ 0) :
    (C a * X ^ 4 + C b * X ^ 3 + C c * X ^ 2 + C d * X + C e).degree = 4 := by
  have heq : C a * X ^ 4 + C b * X ^ 3 + C c * X ^ 2 + C d * X + C e =
      C a * X ^ 4 + (C b * X ^ 3 + C c * X ^ 2 + C d * X + C e) := by ring
  have hlt : (C b * X ^ 3 + C c * X ^ 2 + C d * X + C e).degree < (C a * X ^ 4).degree := by
    rw [degree_C_mul_X_pow 4 ha]; exact (degree_poly3_le b c d e).trans_lt (by decide)
  rw [heq, degree_add_eq_left_of_degree_lt hlt, degree_C_mul_X_pow 4 ha]; rfl

private lemma degree_poly_deg5 {R : Type*} [CommRing R] {a b c d e f : R} (ha : a ≠ 0) :
    (C a * X ^ 5 + C b * X ^ 4 + C c * X ^ 3 + C d * X ^ 2 + C e * X + C f).degree = 5 := by
  have heq : C a * X ^ 5 + C b * X ^ 4 + C c * X ^ 3 + C d * X ^ 2 + C e * X + C f =
      C a * X ^ 5 + (C b * X ^ 4 + C c * X ^ 3 + C d * X ^ 2 + C e * X + C f) := by ring
  have hlt : (C b * X ^ 4 + C c * X ^ 3 + C d * X ^ 2 + C e * X + C f).degree <
      (C a * X ^ 5).degree := by
    rw [degree_C_mul_X_pow 5 ha]; exact (degree_poly4_le b c d e f).trans_lt (by decide)
  rw [heq, degree_add_eq_left_of_degree_lt hlt, degree_C_mul_X_pow 5 ha]; rfl

private lemma coeff_poly2 {R : Type*} [CommRing R] (a b c : R) (k : ℕ) :
    (C a * X ^ 2 + C b * X + C c).coeff k =
      if k = 2 then a else if k = 1 then b else if k = 0 then c else 0 := by
  rcases k with _ | _ | _ | k <;> simp

private lemma coeff_poly3 {R : Type*} [CommRing R] (a b c d : R) (k : ℕ) :
    (C a * X ^ 3 + C b * X ^ 2 + C c * X + C d).coeff k =
      if k = 3 then a else if k = 2 then b else if k = 1 then c else if k = 0 then d else 0 := by
  rcases k with _ | _ | _ | _ | k <;> simp

private lemma coeff_poly4 {R : Type*} [CommRing R] (a b c d e : R) (k : ℕ) :
    (C a * X ^ 4 + C b * X ^ 3 + C c * X ^ 2 + C d * X + C e).coeff k =
      if k = 4 then a else if k = 3 then b else if k = 2 then c else
        if k = 1 then d else if k = 0 then e else 0 := by
  rcases k with _ | _ | _ | _ | _ | k <;> simp

private lemma coeff_poly5 {R : Type*} [CommRing R] (a b c d e f : R) (k : ℕ) :
    (C a * X ^ 5 + C b * X ^ 4 + C c * X ^ 3 + C d * X ^ 2 + C e * X + C f).coeff k =
      if k = 5 then a else if k = 4 then b else if k = 3 then c else
        if k = 2 then d else if k = 1 then e else if k = 0 then f else 0 := by
  rcases k with _ | _ | _ | _ | _ | _ | k <;> simp

private lemma reverse_poly1 {R : Type*} [CommRing R] [IsDomain R] (a : R) :
    (X + C a).reverse = C a * X + 1 := by
  have hdeg : (X + C a).natDegree = 1 := natDegree_eq_of_degree_eq_some (degree_poly_deg1 a)
  refine reverse_eq_of_natDegree_eq hdeg (fun k hk ↦ ?_) (fun k hk ↦ ?_)
  · interval_cases k <;> simp [coeff_one]
  · rcases k with _ | _ | k
    · omega
    · omega
    · simp [coeff_one]

private lemma reverse_poly2 {R : Type*} [CommRing R] {a b c : R} (ha : a ≠ 0) :
    (C a * X ^ 2 + C b * X + C c).reverse = C c * X ^ 2 + C b * X + C a := by
  have hdeg : (C a * X ^ 2 + C b * X + C c).natDegree = 2 :=
    natDegree_eq_of_degree_eq_some (degree_poly_deg2 ha)
  refine reverse_eq_of_natDegree_eq hdeg (fun k hk ↦ ?_) (fun k hk ↦ ?_)
  · rw [coeff_poly2, coeff_poly2]; interval_cases k <;> rfl
  · rw [coeff_poly2]; split_ifs <;> first | rfl | omega

private lemma reverse_poly3 {R : Type*} [CommRing R] {a b c d : R} (ha : a ≠ 0) :
    (C a * X ^ 3 + C b * X ^ 2 + C c * X + C d).reverse =
      C d * X ^ 3 + C c * X ^ 2 + C b * X + C a := by
  have hdeg : (C a * X ^ 3 + C b * X ^ 2 + C c * X + C d).natDegree = 3 :=
    natDegree_eq_of_degree_eq_some (degree_poly_deg3 ha)
  refine reverse_eq_of_natDegree_eq hdeg (fun k hk ↦ ?_) (fun k hk ↦ ?_)
  · rw [coeff_poly3, coeff_poly3]; interval_cases k <;> rfl
  · rw [coeff_poly3]; split_ifs <;> first | rfl | omega

private lemma reverse_poly4 {R : Type*} [CommRing R] {a b c d e : R} (ha : a ≠ 0) :
    (C a * X ^ 4 + C b * X ^ 3 + C c * X ^ 2 + C d * X + C e).reverse =
      C e * X ^ 4 + C d * X ^ 3 + C c * X ^ 2 + C b * X + C a := by
  have hdeg : (C a * X ^ 4 + C b * X ^ 3 + C c * X ^ 2 + C d * X + C e).natDegree = 4 :=
    natDegree_eq_of_degree_eq_some (degree_poly_deg4 ha)
  refine reverse_eq_of_natDegree_eq hdeg (fun k hk ↦ ?_) (fun k hk ↦ ?_)
  · rw [coeff_poly4, coeff_poly4]; interval_cases k <;> rfl
  · rw [coeff_poly4]; split_ifs <;> first | rfl | omega

private lemma reverse_poly5 {R : Type*} [CommRing R] {a b c d e f : R} (ha : a ≠ 0) :
    (C a * X ^ 5 + C b * X ^ 4 + C c * X ^ 3 + C d * X ^ 2 + C e * X + C f).reverse =
      C f * X ^ 5 + C e * X ^ 4 + C d * X ^ 3 + C c * X ^ 2 + C b * X + C a := by
  have hdeg :
      (C a * X ^ 5 + C b * X ^ 4 + C c * X ^ 3 + C d * X ^ 2 + C e * X + C f).natDegree = 5 :=
    natDegree_eq_of_degree_eq_some (degree_poly_deg5 ha)
  refine reverse_eq_of_natDegree_eq hdeg (fun k hk ↦ ?_) (fun k hk ↦ ?_)
  · rw [coeff_poly5, coeff_poly5]; interval_cases k <;> rfl
  · rw [coeff_poly5]; split_ifs <;> first | rfl | omega

private lemma char2_omega_facts {E : Type*} [Field E] [CharP E 2] {w : E}
    (hw : w ^ 2 + w + 1 = 0) :
    (2 : E[X]) = 0 ∧ w ^ 2 = w + 1 ∧ w * w ^ 2 = 1 ∧ w ≠ 0 ∧
      C w ^ 2 + C w + 1 = 0 ∧ C (w ^ 2) = C w + 1 ∧ ∀ a : E, -C a = C a := by
  have h2E : (2 : E) = 0 := (CharP.cast_eq_zero_iff E 2 2).mpr dvd_rfl
  have h2P : (2 : E[X]) = 0 := by change C (2 : E) = 0; rw [h2E, map_zero]
  have hw2 : w ^ 2 = w + 1 := by
    calc w ^ 2 = (w ^ 2 + w + 1) + (w + 1) - 2 * w - 2 := by ring
      _ = w + 1 := by rw [hw, zero_add, h2E, zero_mul, sub_zero, sub_zero]
  have hw3 : w * w ^ 2 = 1 := by
    calc w * w ^ 2 = (w - 1) * (w ^ 2 + w + 1) + 1 := by ring
      _ = 1 := by rw [hw, mul_zero, zero_add]
  have hCw_rel : C w ^ 2 + C w + 1 = 0 := by
    rw [← map_pow, ← map_one C, ← map_add, ← map_add, hw, map_zero]
  have hCw2 : C (w ^ 2) = C w + 1 := by rw [hw2, map_add, map_one]
  have hneg1 : (-1 : E[X]) = 1 := by
    rw [neg_eq_iff_add_eq_zero]; simpa only [one_add_one_eq_two] using h2P
  have hneg_C : ∀ a : E, -C a = C a := fun a ↦ by
    rw [show -C a = (-1 : E[X]) * C a by ring, hneg1, one_mul]
  exact ⟨h2P, hw2, hw3, left_ne_zero_of_mul_eq_one hw3, hCw_rel, hCw2, hneg_C⟩

/-- Euclidean self-orthogonality verification over `ZMod 3` at `m = 13`, `lam = -1`. -/
theorem example_7_1_euclidean_self_orthogonal :
    let a : (ZMod 3)[X] := X + 1
    let b : (ZMod 3)[X] := X ^ 3 + 2 * X + 1
    let c : (ZMod 3)[X] := X ^ 3 + X ^ 2 + 2 * X + 1
    let d : (ZMod 3)[X] := X ^ 3 + 2 * X ^ 2 + X + 1
    let u : (ZMod 3)[X] := 2 * X ^ 3 + X ^ 2 + X + 1
    let g₁₁ : (ZMod 3)[X] := a * b
    let g₁₂ : (ZMod 3)[X] := a * b * u
    let g₂₂ : (ZMod 3)[X] := a * b * c * d
    IsCanonicalGenPair 13 (-1 : ZMod 3) g₁₁ g₁₂ g₂₂ ∧
      codeOfGenPair 13 (-1 : ZMod 3) g₁₁ g₁₂ g₂₂ ≤
        castQTCode2 13 (by simp)
          (euclideanDualQT2 13 (-1 : ZMod 3) (codeOfGenPair 13 (-1 : ZMod 3) g₁₁ g₁₂ g₂₂)) := by
  dsimp only
  set a : (ZMod 3)[X] := X + 1
  set b : (ZMod 3)[X] := X ^ 3 + 2 * X + 1
  set c : (ZMod 3)[X] := X ^ 3 + X ^ 2 + 2 * X + 1
  set d : (ZMod 3)[X] := X ^ 3 + 2 * X ^ 2 + X + 1
  set u : (ZMod 3)[X] := 2 * X ^ 3 + X ^ 2 + X + 1
  set b' : (ZMod 3)[X] := X ^ 3 + 2 * X ^ 2 + 1
  set u' : (ZMod 3)[X] := X ^ 3 + X ^ 2 + X + 2
  set g₁₁ : (ZMod 3)[X] := a * b
  set g₁₂ : (ZMod 3)[X] := a * b * u
  set g₂₂ : (ZMod 3)[X] := a * b * c * d
  have h3 : (3 : (ZMod 3)[X]) = 0 := by
    change C (3 : ZMod 3) = 0; rw [(by decide : (3 : ZMod 3) = 0), map_zero]
  have hfact : X ^ 13 - C (-1 : ZMod 3) = g₂₂ * b' := by
    have hneg1 : C (-1 : ZMod 3) = -1 := by rw [map_neg, map_one]
    rw [hneg1, sub_neg_eq_add]
    have hexp : g₂₂ * b' - (X ^ 13 + 1) =
        3 * (2 * X ^ 12 + 6 * X ^ 11 + 14 * X ^ 10 + 26 * X ^ 9 + 38 * X ^ 8 + 47 * X ^ 7 +
          47 * X ^ 6 + 38 * X ^ 5 + 26 * X ^ 4 + 14 * X ^ 3 + 6 * X ^ 2 + 2 * X) := by
      dsimp only [g₂₂, a, b, c, d, b']; ring
    rw [eq_add_of_sub_eq hexp, h3, zero_mul, zero_add]
  have hC2 : (2 : (ZMod 3)[X]) = C 2 := rfl
  have hb_eq : b = C 1 * X ^ 3 + C 0 * X ^ 2 + C 2 * X + C 1 := by simp [b, hC2]
  have hc_eq : c = C 1 * X ^ 3 + C 1 * X ^ 2 + C 2 * X + C 1 := by simp [c, hC2]
  have hd_eq : d = C 1 * X ^ 3 + C 2 * X ^ 2 + C 1 * X + C 1 := by simp [d, hC2]
  have hu_eq : u = C 2 * X ^ 3 + C 1 * X ^ 2 + C 1 * X + C 1 := by simp [u, hC2]
  have ha_deg : a.degree = 1 := by simpa only [a, map_one] using degree_poly_deg1 (1 : ZMod 3)
  have hb_deg : b.degree = 3 := hb_eq ▸ degree_poly_deg3 (by decide : (1 : ZMod 3) ≠ 0)
  have hc_deg : c.degree = 3 := hc_eq ▸ degree_poly_deg3 (by decide : (1 : ZMod 3) ≠ 0)
  have hd_deg : d.degree = 3 := hd_eq ▸ degree_poly_deg3 (by decide : (1 : ZMod 3) ≠ 0)
  have hu_deg : u.degree = 3 := hu_eq ▸ degree_poly_deg3 (by decide : (2 : ZMod 3) ≠ 0)
  have hg₁₁_dvd : g₁₁ ∣ X ^ 13 - C (-1 : ZMod 3) :=
    ⟨c * d * b', by rw [hfact]; dsimp [g₂₂, g₁₁]; ring⟩
  have hg₂₂_dvd : g₂₂ ∣ X ^ 13 - C (-1 : ZMod 3) := ⟨b', hfact⟩
  have hdeg_lt : g₁₂.degree < g₂₂.degree := by
    have hg₁₂_deg : g₁₂.degree = 7 := by
      dsimp only [g₁₂]; rw [degree_mul, degree_mul, ha_deg, hb_deg, hu_deg]; rfl
    have hg₂₂_deg : g₂₂.degree = 10 := by
      dsimp only [g₂₂]
      rw [degree_mul, degree_mul, degree_mul, ha_deg, hb_deg, hc_deg, hd_deg]; rfl
    rw [hg₁₂_deg, hg₂₂_deg]; decide
  have hcan_dvd : g₁₁ * g₂₂ ∣ (X ^ 13 - C (-1 : ZMod 3)) * g₁₂ :=
    ⟨u * b', by rw [hfact]; dsimp only [g₁₁, g₁₂, g₂₂]; ring⟩
  have hcan : IsCanonicalGenPair 13 (-1 : ZMod 3) g₁₁ g₁₂ g₂₂ :=
    isCanonicalGenPair_iff.mpr ⟨hg₁₁_dvd, hg₂₂_dvd, hdeg_lt, hcan_dvd⟩
  refine ⟨hcan, ?_⟩
  rw [codeOfGenPair_le_cast_euclideanDualQT2_iff (Or.inr rfl) hcan]
  have ha_rev : a.reverse = a := by
    have ha' : a = X + C 1 := by simp [a]
    rw [ha', reverse_poly1, map_one, one_mul]
  have hb_rev : b.reverse = b' := by
    have hb'_eq : b' = C 1 * X ^ 3 + C 2 * X ^ 2 + C 0 * X + C 1 := by simp [b', hC2]
    rw [hb_eq, hb'_eq]; exact reverse_poly3 (by decide : (1 : ZMod 3) ≠ 0)
  have hc_rev : c.reverse = d := by
    rw [hc_eq, hd_eq]; exact reverse_poly3 (by decide : (1 : ZMod 3) ≠ 0)
  have hd_rev : d.reverse = c := by
    rw [hd_eq, hc_eq]; exact reverse_poly3 (by decide : (1 : ZMod 3) ≠ 0)
  have hu_rev : u.reverse = u' := by
    have hu'_eq : u' = C 1 * X ^ 3 + C 1 * X ^ 2 + C 1 * X + C 2 := by simp [u', hC2]
    rw [hu_eq, hu'_eq]; exact reverse_poly3 (by decide : (2 : ZMod 3) ≠ 0)
  have hg₁₁_rev : g₁₁.reverse = a * b' := by
    dsimp only [g₁₁]; rw [reverse_mul_of_domain, ha_rev, hb_rev]
  have hg₁₂_rev : g₁₂.reverse = a * b' * u' := by
    dsimp only [g₁₂]; rw [reverse_mul_of_domain, reverse_mul_of_domain, ha_rev, hb_rev, hu_rev]
  have hg₂₂_rev : g₂₂.reverse = a * b' * d * c := by
    dsimp only [g₂₂]
    rw [reverse_mul_of_domain, reverse_mul_of_domain, reverse_mul_of_domain, ha_rev, hb_rev,
      hc_rev, hd_rev]
  have hcond1 : (X ^ 13 - C (-1 : ZMod 3)) ∣ g₂₂ * g₂₂.reverse :=
    ⟨a * d * c, by rw [hfact, hg₂₂_rev]; ring⟩
  have hcond2 : (X ^ 13 - C (-1 : ZMod 3)) ∣ g₂₂ * g₁₂.reverse :=
    ⟨a * u', by rw [hfact, hg₁₂_rev]; ring⟩
  have ha_ne : a ≠ 0 := fun h0 ↦ by simp [h0] at ha_deg
  have hb_ne : b ≠ 0 := fun h0 ↦ by simp [h0] at hb_deg
  have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu_deg
  have hdeg₁₁ : g₁₁.natDegree = 4 := by
    dsimp only [g₁₁]
    rw [natDegree_mul ha_ne hb_ne, natDegree_eq_of_degree_eq_some ha_deg,
      natDegree_eq_of_degree_eq_some hb_deg]; rfl
  have hdeg₁₂ : g₁₂.natDegree = 7 := by
    dsimp only [g₁₂]
    rw [natDegree_mul (mul_ne_zero ha_ne hb_ne) hu_ne, natDegree_mul ha_ne hb_ne,
      natDegree_eq_of_degree_eq_some ha_deg, natDegree_eq_of_degree_eq_some hb_deg,
      natDegree_eq_of_degree_eq_some hu_deg]; rfl
  have hcond3_alg : X ^ 3 + u * u' = 2 * c * d := by
    have hexp : (X ^ 3 + u * u') - 2 * c * d =
        3 * (-X ^ 5 - 2 * X ^ 4 - 2 * X ^ 3 - 2 * X ^ 2 - X) := by
      dsimp only [u, u', c, d]; ring
    rw [eq_add_of_sub_eq hexp, h3, zero_mul, zero_add]
  have hcond3 : (X ^ 13 - C (-1 : ZMod 3)) ∣
      X ^ g₁₂.natDegree * g₁₁ * g₁₁.reverse + X ^ g₁₁.natDegree * g₁₂ * g₁₂.reverse := by
    refine ⟨2 * X ^ 4 * a, ?_⟩
    rw [hdeg₁₁, hdeg₁₂, hfact, hg₁₁_rev, hg₁₂_rev]
    calc
      X ^ 7 * g₁₁ * (a * b') + X ^ 4 * g₁₂ * (a * b' * u') =
          X ^ 4 * a * b * a * b' * (X ^ 3 + u * u') := by dsimp only [g₁₁, g₁₂]; ring
      _ = X ^ 4 * a * b * a * b' * (2 * c * d) := by rw [hcond3_alg]
      _ = (g₂₂ * b') * (2 * X ^ 4 * a) := by dsimp only [g₂₂]; ring
  exact ⟨hcond1, hcond2, hcond3⟩

/-- Symplectic self-orthogonality verification over `ZMod 3` at `m = 10`, `lam = -1`. -/
theorem example_7_2_symplectic_self_orthogonal :
    let g₁₁ : (ZMod 3)[X] := X ^ 4 + 2 * X ^ 3 + X + 1
    let g₁₂ : (ZMod 3)[X] := X ^ 4 + 2 * X ^ 3 + X + 1
    let g₂₂ : (ZMod 3)[X] := (X ^ 2 + 1) * (X ^ 4 + 2 * X ^ 3 + X + 1)
    IsCanonicalGenPair 10 (-1 : ZMod 3) g₁₁ g₁₂ g₂₂ ∧
      codeOfGenPair 10 (-1 : ZMod 3) g₁₁ g₁₂ g₂₂ ≤
        castQTCode2 10 (by simp)
          (symplecticDualQT2 10 (-1 : ZMod 3) (codeOfGenPair 10 (-1 : ZMod 3) g₁₁ g₁₂ g₂₂)) := by
  dsimp only
  set g₁₁ : (ZMod 3)[X] := X ^ 4 + 2 * X ^ 3 + X + 1
  set g₁₂ : (ZMod 3)[X] := X ^ 4 + 2 * X ^ 3 + X + 1
  set q₂ : (ZMod 3)[X] := X ^ 2 + 1
  set g₂₂ : (ZMod 3)[X] := q₂ * g₁₁
  set g₁₁' : (ZMod 3)[X] := X ^ 4 + X ^ 3 + 2 * X + 1
  have h3 : (3 : (ZMod 3)[X]) = 0 := by
    change C (3 : ZMod 3) = 0; rw [(by decide : (3 : ZMod 3) = 0), map_zero]
  have hfact : X ^ 10 - C (-1 : ZMod 3) = g₂₂ * g₁₁' := by
    have hneg1 : C (-1 : ZMod 3) = -1 := by rw [map_neg, map_one]
    rw [hneg1, sub_neg_eq_add]
    have hexp : g₂₂ * g₁₁' - (X ^ 10 + 1) =
        3 * (X ^ 9 + X ^ 8 + 2 * X ^ 7 + 3 * X ^ 6 + 2 * X ^ 5 + 3 * X ^ 4 + 2 * X ^ 3 +
          X ^ 2 + X) := by
      dsimp only [g₂₂, q₂, g₁₁, g₁₁']; ring
    rw [eq_add_of_sub_eq hexp, h3, zero_mul, zero_add]
  have hC2 : (2 : (ZMod 3)[X]) = C 2 := rfl
  have hg_eq : g₁₁ = C 1 * X ^ 4 + C 2 * X ^ 3 + C 0 * X ^ 2 + C 1 * X + C 1 := by simp [g₁₁, hC2]
  have hq_eq : q₂ = C 1 * X ^ 2 + C 0 * X + C 1 := by simp [q₂]
  have hg₁₁_deg : g₁₁.degree = 4 := hg_eq ▸ degree_poly_deg4 (by decide : (1 : ZMod 3) ≠ 0)
  have hq₂_deg : q₂.degree = 2 := hq_eq ▸ degree_poly_deg2 (by decide : (1 : ZMod 3) ≠ 0)
  have hg₁₁_dvd : g₁₁ ∣ X ^ 10 - C (-1 : ZMod 3) := ⟨q₂ * g₁₁', by rw [hfact]; dsimp [g₂₂]; ring⟩
  have hg₂₂_dvd : g₂₂ ∣ X ^ 10 - C (-1 : ZMod 3) := ⟨g₁₁', hfact⟩
  have hdeg_lt : g₁₂.degree < g₂₂.degree := by
    have hg₁₂_deg : g₁₂.degree = 4 := hg₁₁_deg
    have hg₂₂_deg : g₂₂.degree = 6 := by
      dsimp only [g₂₂]; rw [degree_mul, hq₂_deg, hg₁₁_deg]; rfl
    rw [hg₁₂_deg, hg₂₂_deg]; decide
  have hcan_dvd : g₁₁ * g₂₂ ∣ (X ^ 10 - C (-1 : ZMod 3)) * g₁₂ :=
    ⟨g₁₁', by rw [hfact]; dsimp only [g₁₁, g₁₂, g₂₂]; ring⟩
  have hcan : IsCanonicalGenPair 10 (-1 : ZMod 3) g₁₁ g₁₂ g₂₂ :=
    isCanonicalGenPair_iff.mpr ⟨hg₁₁_dvd, hg₂₂_dvd, hdeg_lt, hcan_dvd⟩
  refine ⟨hcan, ?_⟩
  rw [codeOfGenPair_le_cast_symplecticDualQT2_iff (Or.inr rfl) hcan]
  have hq₂_rev : q₂.reverse = q₂ := by
    rw [hq_eq]; exact reverse_poly2 (by decide : (1 : ZMod 3) ≠ 0)
  have hg₁₁_rev : g₁₁.reverse = g₁₁' := by
    have hg'_eq : g₁₁' = C 1 * X ^ 4 + C 1 * X ^ 3 + C 0 * X ^ 2 + C 2 * X + C 1 := by
      simp [g₁₁', hC2]
    rw [hg_eq, hg'_eq]; exact reverse_poly4 (by decide : (1 : ZMod 3) ≠ 0)
  have hg₂₂_rev : g₂₂.reverse = q₂ * g₁₁' := by
    dsimp only [g₂₂]; rw [reverse_mul_of_domain, hq₂_rev, hg₁₁_rev]
  refine ⟨⟨1, by rw [hfact, hg₂₂_rev, mul_one]; dsimp [g₂₂]; ring⟩, ?_⟩
  have hzero : X ^ g₁₁.natDegree * g₁₁ * g₁₂.reverse - X ^ g₁₂.natDegree * g₁₂ * g₁₁.reverse =
      0 := by
    change X ^ g₁₁.natDegree * g₁₁ * g₁₁.reverse - X ^ g₁₁.natDegree * g₁₁ * g₁₁.reverse = 0
    ring
  rw [hzero]
  exact dvd_zero _

/-- Hermitian self-orthogonality verification over a characteristic-`2` field `E` with `w^2 + w +
1 = 0`, `σ w = w^2`, `lam = w`, and `m = 11`. -/
theorem example_7_3_hermitian_self_orthogonal {E : Type*} [Field E] [CharP E 2] {σ : E ≃+* E}
    (hσ : Function.Involutive σ) {w : E} (hw : w ^ 2 + w + 1 = 0) (hσw : σ w = w ^ 2) :
    let g₁₁ : E[X] := X + C (w ^ 2)
    let g₁₂ : E[X] :=
      (X + C (w ^ 2)) * (C (w ^ 2) * X ^ 5 + X ^ 4 + X ^ 3 + C (w ^ 2) * X ^ 2 + X + 1)
    let g₂₂ : E[X] := X ^ 11 - C w
    IsCanonicalGenPair 11 w g₁₁ g₁₂ g₂₂ ∧
      codeOfGenPair 11 w g₁₁ g₁₂ g₂₂ ≤
        castQTCode2 11 (inv_eq_of_mul_eq_one_right (show σ.toRingHom w * w = 1 by
          change σ w * w = 1; rw [hσw]
          calc w ^ 2 * w = (w - 1) * (w ^ 2 + w + 1) + 1 := by ring
            _ = 1 := by rw [hw, mul_zero, zero_add]))
          (hermitianDualQT2 σ.toRingHom 11 w (codeOfGenPair 11 w g₁₁ g₁₂ g₂₂)) := by
  dsimp only
  set u : E[X] := C (w ^ 2) * X ^ 5 + X ^ 4 + X ^ 3 + C (w ^ 2) * X ^ 2 + X + 1
  set u_conj : E[X] := X ^ 5 + X ^ 4 + C w * X ^ 3 + X ^ 2 + X + C w
  set g₁₁ : E[X] := X + C (w ^ 2)
  set g₁₂ : E[X] := g₁₁ * u
  set g₂₂ : E[X] := X ^ 11 - C w
  obtain ⟨h2P, _, hw3, hw_ne, hCw_rel, hCw2, hneg_C⟩ := char2_omega_facts hw
  have hw2_ne : w ^ 2 ≠ 0 := pow_ne_zero 2 hw_ne
  have hlam_herm : w * σ w = 1 := by rw [hσw]; exact hw3
  have hσw2 : σ (w ^ 2) = w := by rw [map_pow, hσw]; linear_combination w * hw3
  have hu_conj_rev : conjReciprocal σ.toRingHom u = u_conj := by
    have hu_map : u.map σ.toRingHom =
        C w * X ^ 5 + C 1 * X ^ 4 + C 1 * X ^ 3 + C w * X ^ 2 + C 1 * X + C 1 := by
      dsimp only [u]
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_C, Polynomial.map_one]
      change C (σ (w ^ 2)) * X ^ 5 + X ^ 4 + X ^ 3 + C (σ (w ^ 2)) * X ^ 2 + X + 1 = _
      rw [hσw2, map_one, one_mul, one_mul, one_mul]
    have huc_eq :
        u_conj = C 1 * X ^ 5 + C 1 * X ^ 4 + C w * X ^ 3 + C 1 * X ^ 2 + C 1 * X + C w := by
      simp [u_conj]
    rw [conjReciprocal_def, hu_map, huc_eq]
    exact reverse_poly5 hw_ne
  have hg₁₁_conj_rev : conjReciprocal σ.toRingHom g₁₁ = C w * g₁₁ := by
    have hg_map : g₁₁.map σ.toRingHom = X + C w := by
      dsimp only [g₁₁]
      simp only [Polynomial.map_add, Polynomial.map_X, Polynomial.map_C]
      change X + C (σ (w ^ 2)) = X + C w
      rw [hσw2]
    rw [conjReciprocal_def, hg_map, reverse_poly1]
    calc C w * X + 1 = C w * (X + (C w + 1)) - (C w ^ 2 + C w + 1) + 2 := by ring
      _ = C w * g₁₁ := by
          dsimp only [g₁₁]
          rw [hCw_rel, sub_zero, h2P, add_zero, hCw2]
  have hg₁₂_conj_rev : conjReciprocal σ.toRingHom g₁₂ = C w * g₁₁ * u_conj := by
    dsimp only [g₁₂]
    rw [conjReciprocal_def, Polynomial.map_mul, reverse_mul_of_domain, ← conjReciprocal_def,
      ← conjReciprocal_def, hg₁₁_conj_rev, hu_conj_rev]
  have hfact : g₂₂ = g₁₁ * (C w * (X ^ 5 + u * u_conj)) := by
    dsimp only [g₂₂]
    rw [sub_eq_add_neg, hneg_C]
    set q1 : E[X] :=
      X ^ 11 + 2 * X ^ 10 + 2 * X ^ 9 + 4 * X ^ 8 + 6 * X ^ 7 + 4 * X ^ 6 + 6 * X ^ 5 +
        6 * X ^ 4 + 2 * X ^ 3 + 2 * X ^ 2 + 2 * X +
        C w ^ 2 * (X ^ 8 + 2 * X ^ 5 + X ^ 2) +
        C w * (X ^ 10 + 2 * X ^ 9 + X ^ 8 + 3 * X ^ 7 + 5 * X ^ 6 + 2 * X ^ 5 + 3 * X ^ 4 +
          4 * X ^ 3 + X ^ 2 + X + 1)
    set q2 : E[X] :=
      -X ^ 11 - X ^ 10 - X ^ 9 - 2 * X ^ 8 - X ^ 7 * C w - 3 * X ^ 7 - 2 * X ^ 6 - 3 * X ^ 5 -
        2 * X ^ 4 * C w - 3 * X ^ 4 - X ^ 3 * C w - X ^ 3 - X ^ 2 - X * C w - X - C w
    have hexp : g₁₁ * (C w * (X ^ 5 + u * u_conj)) - (X ^ 11 + C w) =
        (C w ^ 2 + C w + 1) * q1 + 2 * q2 := by
      dsimp only [g₁₁, u, u_conj, q1, q2]
      rw [hCw2]
      ring
    rw [eq_add_of_sub_eq hexp, hCw_rel, zero_mul, zero_add, h2P, zero_mul, zero_add]
  have hg₁₁_dvd : g₁₁ ∣ X ^ 11 - C w := ⟨C w * (X ^ 5 + u * u_conj), hfact⟩
  have hg₂₂_dvd : g₂₂ ∣ X ^ 11 - C w := dvd_refl _
  have hu_deg : u.degree = 5 := by
    have hu_eq : u =
        C (w ^ 2) * X ^ 5 + C 1 * X ^ 4 + C 1 * X ^ 3 + C (w ^ 2) * X ^ 2 + C 1 * X + C 1 := by
      simp [u]
    rw [hu_eq]; exact degree_poly_deg5 hw2_ne
  have hg₁₁_deg : g₁₁.degree = 1 := degree_poly_deg1 (w ^ 2)
  have hdeg_lt : g₁₂.degree < g₂₂.degree := by
    have hg₁₂_deg : g₁₂.degree = 6 := by
      dsimp only [g₁₂]; rw [degree_mul, hg₁₁_deg, hu_deg]; rfl
    have hg₂₂_deg : g₂₂.degree = 11 := degree_X_pow_sub_C (by decide : 0 < 11) w
    rw [hg₁₂_deg, hg₂₂_deg]; decide
  have hcan_dvd : g₁₁ * g₂₂ ∣ (X ^ 11 - C w) * g₁₂ :=
    ⟨u, by dsimp only [g₁₂, g₂₂]; ring⟩
  have hcan : IsCanonicalGenPair 11 w g₁₁ g₁₂ g₂₂ :=
    isCanonicalGenPair_iff.mpr ⟨hg₁₁_dvd, hg₂₂_dvd, hdeg_lt, hcan_dvd⟩
  refine ⟨hcan, ?_⟩
  rw [codeOfGenPair_le_cast_hermitianDualQT2_iff hσ hlam_herm hcan]
  refine ⟨⟨conjReciprocal σ.toRingHom g₂₂, rfl⟩, ⟨conjReciprocal σ.toRingHom g₁₂, rfl⟩, ?_⟩
  have hg₁₁_ne : g₁₁ ≠ 0 := fun h0 ↦ by simp [h0] at hg₁₁_deg
  have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu_deg
  have hdeg₁₁ : g₁₁.natDegree = 1 := natDegree_eq_of_degree_eq_some hg₁₁_deg
  have hdeg₁₂ : g₁₂.natDegree = 6 := by
    dsimp only [g₁₂]
    rw [natDegree_mul hg₁₁_ne hu_ne, natDegree_eq_of_degree_eq_some hg₁₁_deg,
      natDegree_eq_of_degree_eq_some hu_deg]; rfl
  refine ⟨X * g₁₁, ?_⟩
  rw [hdeg₁₁, hdeg₁₂, hg₁₁_conj_rev, hg₁₂_conj_rev]
  calc
    X ^ 6 * g₁₁ * (C w * g₁₁) + X ^ 1 * (g₁₁ * u) * (C w * g₁₁ * u_conj) =
        X * g₁₁ * (g₁₁ * (C w * (X ^ 5 + u * u_conj))) := by ring
    _ = g₂₂ * (X * g₁₁) := by rw [← hfact]; dsimp only [g₂₂]; ring

/-- CSS Euclidean dual containment verification over a characteristic-`2` field `E` with `w^2 + w
+ 1 = 0`, `lam = w`, and `m = 5`. -/
theorem example_7_4_css_dual_containment {E : Type*} [Field E] [CharP E 2] {w : E}
    (hw : w ^ 2 + w + 1 = 0) :
    let g₁₁ : E[X] := X ^ 2 + C w * X + C w
    let g₁₂ : E[X] := C (w ^ 2) * (X ^ 2 + C w * X + C w)
    let g₂₂ : E[X] := (X ^ 2 + X + C w) * (X ^ 2 + C w * X + C w)
    let f₁₁ : E[X] := X ^ 5 - C (w ^ 2)
    let f₂₁ : E[X] :=
      (X + C w) * (C w * X ^ 3 + C w * X ^ 2 + C (w ^ 2) * X + C (w ^ 2))
    let f₂₂ : E[X] := C w * (X + C w)
    IsCanonicalGenPair 5 w g₁₁ g₁₂ g₂₂ ∧
      codeOfGenPair 5 w g₁₁ g₁₂ g₂₂ ≤
        castQTCode2 5 (inv_inv w)
          (euclideanDualQT2 5 w⁻¹ (codeOfLowerGenPair 5 w⁻¹ f₁₁ f₂₁ f₂₂)) := by
  dsimp only
  set b : E[X] := X ^ 2 + X + C w
  set g₁₁ : E[X] := X ^ 2 + C w * X + C w
  set g₁₂ : E[X] := C (w ^ 2) * g₁₁
  set g₂₂ : E[X] := b * g₁₁
  set f₁₁ : E[X] := X ^ 5 - C (w ^ 2)
  set f₂₁ : E[X] := (X + C w) * (C w * X ^ 3 + C w * X ^ 2 + C (w ^ 2) * X + C (w ^ 2))
  set f₂₂ : E[X] := C w * (X + C w)
  obtain ⟨h2P, _, hw3, hw_ne, hCw_rel, hCw2, hneg_C⟩ := char2_omega_facts hw
  have hwinv : w⁻¹ = w ^ 2 := inv_eq_of_mul_eq_one_right hw3
  have hw2_ne : w ^ 2 ≠ 0 := pow_ne_zero 2 hw_ne
  have hfact : X ^ 5 - C w = (X + C (w ^ 2)) * g₂₂ := by
    rw [sub_eq_add_neg, hneg_C w]
    set q1 : E[X] := X ^ 3 + 4 * X ^ 2 + 2 * X + C w * (X + 1)
    set q2 : E[X] := X ^ 4 * C w + X ^ 4 + 2 * X ^ 3 * C w - 2 * X ^ 2 - X * C w - X - C w
    have hexp : (X + C (w ^ 2)) * g₂₂ - (X ^ 5 + C w) = (C w ^ 2 + C w + 1) * q1 + 2 * q2 := by
      dsimp only [g₂₂, b, g₁₁, q1, q2]; rw [hCw2]; ring
    symm
    rw [eq_add_of_sub_eq hexp, hCw_rel, zero_mul, zero_add, h2P, zero_mul, zero_add]
  have hg_eq : g₁₁ = C 1 * X ^ 2 + C w * X + C w := by simp [g₁₁]
  have hb_eq : b = C 1 * X ^ 2 + C 1 * X + C w := by simp [b]
  have hg₁₁_deg : g₁₁.degree = 2 := hg_eq ▸ degree_poly_deg2 one_ne_zero
  have hb_deg : b.degree = 2 := hb_eq ▸ degree_poly_deg2 one_ne_zero
  have hg₁₁_dvd : g₁₁ ∣ X ^ 5 - C w := ⟨(X + C (w ^ 2)) * b, by rw [hfact]; dsimp [g₂₂]; ring⟩
  have hg₂₂_dvd : g₂₂ ∣ X ^ 5 - C w := ⟨X + C (w ^ 2), by rw [hfact, mul_comm]⟩
  have hdeg_lt : g₁₂.degree < g₂₂.degree := by
    have hg₁₂_deg : g₁₂.degree = 2 := by
      dsimp only [g₁₂]; rw [degree_mul, degree_C hw2_ne, zero_add, hg₁₁_deg]
    have hg₂₂_deg : g₂₂.degree = 4 := by
      dsimp only [g₂₂]; rw [degree_mul, hb_deg, hg₁₁_deg]; rfl
    rw [hg₁₂_deg, hg₂₂_deg]; decide
  have hcan_dvd : g₁₁ * g₂₂ ∣ (X ^ 5 - C w) * g₁₂ :=
    ⟨(X + C (w ^ 2)) * C (w ^ 2), by rw [hfact]; dsimp only [g₁₂]; ring⟩
  have hcan : IsCanonicalGenPair 5 w g₁₁ g₁₂ g₂₂ :=
    isCanonicalGenPair_iff.mpr ⟨hg₁₁_dvd, hg₂₂_dvd, hdeg_lt, hcan_dvd⟩
  refine ⟨hcan, ?_⟩
  rw [codeOfGenPair_le_cast_euclideanDualQT2_lower_iff hw_ne hcan]
  have hg₁₁_rev : g₁₁.reverse = C w * X ^ 2 + C w * X + 1 := by
    rw [hg_eq, reverse_poly2 one_ne_zero, map_one]
  have hb_rev : b.reverse = C w * X ^ 2 + X + 1 := by
    rw [hb_eq, reverse_poly2 one_ne_zero, map_one, one_mul]
  have hg₂₂_rev : g₂₂.reverse = (C w * X ^ 2 + X + 1) * (C w * X ^ 2 + C w * X + 1) := by
    dsimp only [g₂₂]; rw [reverse_mul_of_domain, hb_rev, hg₁₁_rev]
  have hg₁₂_rev : g₁₂.reverse = C (w ^ 2) * (C w * X ^ 2 + C w * X + 1) := by
    dsimp only [g₁₂]; rw [reverse_mul_of_domain, reverse_C, hg₁₁_rev]
  have hcond1 : (X ^ 5 - C w⁻¹) ∣ g₁₁.reverse * f₁₁ := by
    rw [hwinv]; exact ⟨g₁₁.reverse, mul_comm _ _⟩
  have hcond2_eq : g₂₂.reverse * f₂₂ = X ^ 5 - C w⁻¹ := by
    rw [hwinv, sub_eq_add_neg, hneg_C (w ^ 2), hg₂₂_rev]
    set q1 : E[X] :=
      -X ^ 5 + 2 * X ^ 3 - 2 * X ^ 2 + C w ^ 2 * (X ^ 4 + X ^ 3) +
        C w * (X ^ 5 + 3 * X ^ 2 + X) + 1
    set q2 : E[X] := -X ^ 3 * C w - X ^ 3 + X ^ 2 - C w - 1
    have hexp :
        (C w * X ^ 2 + X + 1) * (C w * X ^ 2 + C w * X + 1) * f₂₂ - (X ^ 5 + C (w ^ 2)) =
          (C w ^ 2 + C w + 1) * q1 + 2 * q2 := by
      dsimp only [f₂₂, q1, q2]; rw [hCw2]; ring
    rw [eq_add_of_sub_eq hexp, hCw_rel, zero_mul, zero_add, h2P, zero_mul, zero_add]
  have hcond2 : (X ^ 5 - C w⁻¹) ∣ g₂₂.reverse * f₂₂ := ⟨1, by rw [hcond2_eq, mul_one]⟩
  have hdeg₁₁ : g₁₁.natDegree = 2 := natDegree_eq_of_degree_eq_some hg₁₁_deg
  have hdeg₁₂ : g₁₂.natDegree = 2 := by
    dsimp only [g₁₂]
    have hg₁₁_ne : g₁₁ ≠ 0 := fun h0 ↦ by simp [h0] at hg₁₁_deg
    rw [natDegree_mul (C_ne_zero.mpr hw2_ne) hg₁₁_ne, natDegree_C, zero_add, hdeg₁₁]
  have hcond3 : (X ^ 5 - C w⁻¹) ∣
      X ^ g₁₂.natDegree * f₂₁ * g₁₁.reverse + X ^ g₁₁.natDegree * f₂₂ * g₁₂.reverse := by
    refine ⟨X ^ 2 * C (w ^ 2) * (X + C w), ?_⟩
    rw [hwinv, sub_eq_add_neg, hneg_C (w ^ 2), hdeg₁₁, hdeg₁₂, hg₁₁_rev, hg₁₂_rev]
    set q1 : E[X] :=
      X ^ 8 + 2 * X ^ 5 + X ^ 4 + C w ^ 2 * (X ^ 4 + X ^ 3) +
        C w * (X ^ 7 + 2 * X ^ 6 + 3 * X ^ 5 + 3 * X ^ 4 + X ^ 3)
    set q2 : E[X] :=
      -X ^ 8 * C w - X ^ 8 - X ^ 7 * C w - X ^ 5 * C w - X ^ 5 - X ^ 4 * C w
    have hexp :
        X ^ 2 * f₂₁ * (C w * X ^ 2 + C w * X + 1) +
            X ^ 2 * f₂₂ * (C (w ^ 2) * (C w * X ^ 2 + C w * X + 1)) -
          (X ^ 5 + C (w ^ 2)) * (X ^ 2 * C (w ^ 2) * (X + C w)) =
          (C w ^ 2 + C w + 1) * q1 + 2 * q2 := by
      dsimp only [f₂₁, f₂₂, q1, q2]; rw [hCw2]; ring
    rw [eq_add_of_sub_eq hexp, hCw_rel, zero_mul, zero_add, h2P, zero_mul, zero_add]
  exact ⟨hcond1, hcond2, hcond3⟩

end Papers.arxiv_2603_06309
