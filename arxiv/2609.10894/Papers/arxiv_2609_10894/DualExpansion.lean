module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Lvov, "A dynamic point of view on
   universality for random matrices over finite local rings", arXiv:2609.10894v1,
   https://arxiv.org/abs/2609.10894v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_10894.RankConcentration

import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Subgroup-Tower Coset Bounds and Sparse Dual Expansion

Additive-character `R`-scaling, subgroup-tower product-measure coset concentration, invertible
linear image coset bounds, and sparse left and right dual expansion bounds for i.i.d. random
matrices over finite commutative rings.

## Main declarations

* `Papers.arxiv_2609_10894.smulAddChar`, `Papers.arxiv_2609_10894.prod_addChar_apply`:
  left `R`-scaling `(smulAddChar r χ) x = χ (r * x)` on `AddChar R ℂ` and finset product
  evaluation.
* `Papers.arxiv_2609_10894.charSupportCard`, `Papers.arxiv_2609_10894.leftDualColCount`,
  `Papers.arxiv_2609_10894.rightDualRowCount`: support size of character tuples and counts of
  annihilated columns and rows.
* `Papers.arxiv_2609_10894.prob_pi_mem_addSubgroup_coset_le`,
  `Papers.arxiv_2609_10894.prob_mulVec_mem_addSubgroup_coset_le`: subgroup-tower coset
  probability bounds under product measures.
* `Papers.arxiv_2609_10894.prob_exists_leftDual_fail_le`,
  `Papers.arxiv_2609_10894.prob_exists_rightDual_fail_le`: union-bound tail estimates for
  sparse left and right dual expansion failure.

## Source correspondence

* Supports the dual-character and coset-concentration estimates in the proof of Equation (2.2)
  (lines 233–253) in Section 2 of Nikita Lvov, *A dynamic point of view on universality for
  random matrices over finite local rings* (`arXiv:2609.10894v1`), proved under standard Lean
  axioms.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Matrix ENNReal

namespace Papers.arxiv_2609_10894

/-! ### 1. Character scaling and dual-annihilation counts -/

section DualExpansion

/-- Natural `R`-scaling on `AddChar R ℂ`: `(smulAddChar r χ) x = χ (r * x)`. -/
def smulAddChar {R : Type*} [Ring R] (r : R) (χ : AddChar R ℂ) : AddChar R ℂ :=
  χ.mulShift r

/-- Definitional unfolding of `smulAddChar`. -/
theorem smulAddChar_def {R : Type*} [Ring R] (r : R) (χ : AddChar R ℂ) :
    smulAddChar r χ = χ.mulShift r := by
  rfl

@[simp, grind =]
theorem smulAddChar_apply {R : Type*} [Ring R] (r : R) (χ : AddChar R ℂ) (x : R) :
    smulAddChar r χ x = χ (r * x) := by
  rfl

/-- Scaling an additive character by `0 : R` yields the trivial character `1`. -/
@[simp]
theorem smulAddChar_zero_left {R : Type*} [Ring R] (χ : AddChar R ℂ) :
    smulAddChar (0 : R) χ = 1 :=
  χ.mulShift_zero

/-- Scaling an additive character by `1 : R` is the identity. -/
@[simp]
theorem smulAddChar_one_left {R : Type*} [Ring R] (χ : AddChar R ℂ) :
    smulAddChar (1 : R) χ = χ := by
  ext x; simp

/-- Scaling an additive character by `r + s` multiplies the scaled characters. -/
theorem smulAddChar_add_left {R : Type*} [Ring R] (r s : R) (χ : AddChar R ℂ) :
    smulAddChar (r + s) χ = smulAddChar r χ * smulAddChar s χ :=
  (χ.mulShift_mul r s).symm

/-- Scaling an additive character by `-r` inverts `smulAddChar r χ`. -/
theorem smulAddChar_neg_left {R : Type*} [Ring R] (r : R) (χ : AddChar R ℂ) :
    smulAddChar (-r) χ = (smulAddChar r χ)⁻¹ := by
  ext x
  rw [AddChar.inv_apply, smulAddChar_apply, smulAddChar_apply, mul_neg, neg_mul]

/-- Product of additive characters over a finset, evaluated at `x : R`. -/
theorem prod_addChar_apply {R ι : Type*} [Ring R] (s : Finset ι) (f : ι → AddChar R ℂ) (x : R) :
    (∏ i ∈ s, f i) x = ∏ i ∈ s, f i x := by
  simp

/-- Number of nontrivial coordinates of a tuple of additive characters. -/
noncomputable def charSupportCard {R : Type*} [AddMonoid R] {n : ℕ}
    (η : Fin n → AddChar R ℂ) : ℕ :=
  (@Finset.filter (Fin n) (fun i ↦ η i ≠ 1) (Classical.decPred _) Finset.univ).card

/-- Filtered-cardinality formula for `charSupportCard`. -/
theorem charSupportCard_eq_card_filter {R : Type*} [AddMonoid R] {n : ℕ}
    (η : Fin n → AddChar R ℂ) [DecidablePred fun i ↦ η i ≠ 1] :
    charSupportCard η = (Finset.univ.filter fun i ↦ η i ≠ 1).card := by
  rw [charSupportCard]
  congr 1
  exact Finset.filter_congr_decidable Finset.univ (fun i ↦ η i ≠ 1) _

/-- The trivial character tuple has support cardinality `0`. -/
@[simp]
theorem charSupportCard_one {R : Type*} [AddMonoid R] {n : ℕ} :
    charSupportCard (1 : Fin n → AddChar R ℂ) = 0 := by
  classical
  rw [charSupportCard_eq_card_filter]
  simp

/-- Any character tuple with a nontrivial coordinate has support cardinality at least `1`. -/
theorem one_le_charSupportCard_of_ne_one {R : Type*} [AddMonoid R] {n : ℕ}
    {η : Fin n → AddChar R ℂ} {i : Fin n} (hi : η i ≠ 1) :
    1 ≤ charSupportCard η := by
  classical
  rw [charSupportCard_eq_card_filter]
  exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩

/-- Number of columns `j : Fin m` annihilated by `η : Fin n → AddChar R ℂ`. -/
noncomputable def leftDualColCount {R : Type*} [CommRing R] {n m : ℕ}
    (M : Matrix (Fin n) (Fin m) R) (η : Fin n → AddChar R ℂ) : ℕ :=
  (@Finset.filter (Fin m) (fun j : Fin m ↦ (∏ i : Fin n, smulAddChar (M i j) (η i)) = 1)
    (Classical.decPred _) Finset.univ).card

/-- Filtered-cardinality formula for `leftDualColCount`. -/
theorem leftDualColCount_eq_card_filter {R : Type*} [CommRing R] {n m : ℕ}
    (M : Matrix (Fin n) (Fin m) R) (η : Fin n → AddChar R ℂ)
    [DecidablePred fun j : Fin m ↦ (∏ i : Fin n, smulAddChar (M i j) (η i)) = 1] :
    leftDualColCount M η =
      (Finset.univ.filter fun j : Fin m ↦ (∏ i : Fin n, smulAddChar (M i j) (η i)) = 1).card := by
  rw [leftDualColCount]
  congr 1
  exact Finset.filter_congr_decidable Finset.univ _ _

/-- Number of rows `i : Fin n` annihilated by `ζ : Fin m → AddChar R ℂ`. -/
noncomputable def rightDualRowCount {R : Type*} [CommRing R] {n m : ℕ}
    (M : Matrix (Fin n) (Fin m) R) (ζ : Fin m → AddChar R ℂ) : ℕ :=
  (@Finset.filter (Fin n) (fun i : Fin n ↦ (∏ j : Fin m, smulAddChar (M i j) (ζ j)) = 1)
    (Classical.decPred _) Finset.univ).card

/-- Filtered-cardinality formula for `rightDualRowCount`. -/
theorem rightDualRowCount_eq_card_filter {R : Type*} [CommRing R] {n m : ℕ}
    (M : Matrix (Fin n) (Fin m) R) (ζ : Fin m → AddChar R ℂ)
    [DecidablePred fun i : Fin n ↦ (∏ j : Fin m, smulAddChar (M i j) (ζ j)) = 1] :
    rightDualRowCount M ζ =
      (Finset.univ.filter fun i : Fin n ↦ (∏ j : Fin m, smulAddChar (M i j) (ζ j)) = 1).card := by
  rw [rightDualRowCount]
  congr 1
  exact Finset.filter_congr_decidable Finset.univ _ _

/-! ### 2. Subgroup-tower coset concentration -/

private lemma piSumEquiv_symm_apply {R ι α β : Type*} (e : α ⊕ β ≃ ι)
    (p : (α → R) × (β → R)) (i : ι) :
    (piSumEquiv e).symm p i = Sum.elim p.1 p.2 (e.symm i) :=
  rfl

/-- Subgroup-tower counting and product-measure coset bound for any finite abelian group `R`. -/
theorem exists_card_le_and_pi_coset_le {R : Type*} [AddCommGroup R] [Finite R]
    [MeasurableSpace R] [MeasurableSingletonClass R] (ξ : Measure R) [IsProbabilityMeasure ξ]
    {η : ℝ} (hη1 : η ≤ 1)
    (hη : ∀ (H : AddSubgroup R), H ≠ ⊤ → ∀ c : R, ξ.real ((c + ·) '' (H : Set R)) ≤ 1 - η) :
    ∀ (s : ℕ) (K : AddSubgroup (Fin s → R)),
      ∃ b ≤ s, (Nat.card R) ^ s ≤ Nat.card K * (Nat.card R) ^ b ∧
        ∀ c₀ : Fin s → R,
          (Measure.pi fun _ : Fin s ↦ ξ).real ((c₀ + ·) '' (K : Set (Fin s → R))) ≤
            (1 - η) ^ b := by
  classical
  let : Fintype R := Fintype.ofFinite R
  intro s
  induction s with
  | zero =>
    intro K
    refine ⟨0, le_rfl, ?_, fun _ ↦ by simp [measureReal_le_one]⟩
    simp only [Nat.pow_zero, mul_one]
    exact Nat.card_pos
  | succ s ih =>
    intro K
    let K_head : AddSubgroup R := K.map (Pi.evalAddMonoidHom (fun _ ↦ R) 0)
    let cons0 : (Fin s → R) →+ (Fin (s + 1) → R) :=
      { toFun := fun u ↦ Fin.cons (0 : R) u
        map_zero' := by ext i; exact Fin.cases rfl (fun _ ↦ rfl) i
        map_add' := fun _ _ ↦ by ext i; exact Fin.cases (add_zero 0).symm (fun _ ↦ rfl) i }
    let K_tail : AddSubgroup (Fin s → R) := K.comap cons0
    have hcard_eq : Nat.card K = Nat.card K_head * Nat.card K_tail := by
      let f : K →+ K_head :=
        { toFun := fun w ↦ ⟨w.1 0, ⟨w.1, w.2, rfl⟩⟩
          map_zero' := Subtype.ext rfl
          map_add' := fun _ _ ↦ Subtype.ext rfl }
      have hf_surj : Function.Surjective f := fun ⟨_, w, hw, rfl⟩ ↦ ⟨⟨w, hw⟩, Subtype.ext rfl⟩
      let eKer : f.ker ≃+ K_tail :=
        { toFun := fun ⟨⟨w, hw⟩, h0⟩ ↦ ⟨fun i ↦ w i.succ, by
            change Fin.cons (0 : R) (fun i ↦ w i.succ) ∈ K
            convert hw using 1; ext i
            exact Fin.cases (congrArg Subtype.val h0).symm (fun _ ↦ rfl) i⟩
          invFun := fun ⟨u, hu⟩ ↦ ⟨⟨Fin.cons (0 : R) u, hu⟩, Subtype.ext rfl⟩
          left_inv := fun ⟨⟨w, _⟩, h0⟩ ↦ by
            apply Subtype.ext; apply Subtype.ext; ext i
            exact Fin.cases (congrArg Subtype.val h0).symm (fun _ ↦ rfl) i
          right_inv := fun ⟨_, _⟩ ↦ Subtype.ext rfl
          map_add' := fun _ _ ↦ Subtype.ext rfl }
      rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker,
        Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f hf_surj).toEquiv,
        Nat.card_congr eKer.toEquiv]
    obtain ⟨b', hb'_le, hcard_tail, hmeas_tail⟩ := ih K_tail
    have hpi_split : ∀ (c₀ : Fin (s + 1) → R),
        (Measure.pi fun _ : Fin (s + 1) ↦ ξ).real ((c₀ + ·) '' (K : Set (Fin (s + 1) → R))) ≤
          ξ.real ((c₀ 0 + ·) '' (K_head : Set R)) * (1 - η) ^ b' := by
      intro c₀
      let e₀ : Unit ⊕ Fin s ≃ Fin (s + 1) :=
        { toFun := Sum.elim (fun _ ↦ 0) Fin.succ
          invFun := Fin.cases (Sum.inl ()) Sum.inr
          left_inv := by rintro (_ | i) <;> simp
          right_inv := Fin.cases (by simp) (fun i ↦ by simp) }
      let eFin : (Fin (s + 1) → R) ≃ R × (Fin s → R) :=
        (piSumEquiv e₀).trans ((Equiv.funUnique Unit R).prodCongr (Equiv.refl _))
      let S : Set (Fin (s + 1) → R) := (c₀ + ·) '' (K : Set (Fin (s + 1) → R))
      have heFin_symm : ∀ (a : R) (u : Fin s → R), eFin.symm (a, u) = Fin.cons a u := by
        intro a u; ext i; refine Fin.cases ?_ (fun j ↦ ?_) i
        · simp [eFin, piSumEquiv_symm_apply, e₀]
        · simp [eFin, piSumEquiv_symm_apply, e₀]
      have hmr : (Measure.pi fun _ : Fin (s + 1) ↦ ξ).real S =
          ∑ a : R, ∑ u : Fin s → R,
            (if eFin.symm (a, u) ∈ S then ξ.real {a} * ∏ i : Fin s, ξ.real {u i} else 0) := by
        rw [measureReal_eq_sum_filter, Finset.sum_filter]
        refine (Fintype.sum_equiv eFin
          (fun w ↦ if w ∈ S then (Measure.pi fun _ : Fin (s + 1) ↦ ξ).real {w} else 0)
          (fun p ↦ if eFin.symm p ∈ S then ξ.real {p.1} * ∏ i : Fin s, ξ.real {p.2 i} else 0)
          fun w ↦ ?_).trans (Fintype.sum_prod_type _)
        have h0 : (eFin w).1 = w 0 := rfl
        rw [eFin.symm_apply_apply]
        change (if w ∈ S then _ else 0) = if w ∈ S then _ else 0
        split_ifs
        · rw [measureReal_pi_singleton, Fin.prod_univ_succ (fun i ↦ ξ.real {w i}), h0]
          rfl
        · rfl
      rw [hmr]
      calc ∑ a : R, ∑ u : Fin s → R,
            (if eFin.symm (a, u) ∈ S then ξ.real {a} * ∏ i : Fin s, ξ.real {u i} else 0)
          ≤ ∑ a : R, (if a ∈ (c₀ 0 + ·) '' (K_head : Set R) then ξ.real {a} else 0) *
              (1 - η) ^ b' := by
            refine Finset.sum_le_sum fun a _ ↦ ?_
            by_cases ha : a ∈ (c₀ 0 + ·) '' (K_head : Set R)
            · rw [ite_eq_left ha]
              obtain ⟨_, ⟨w₀, hw₀K, rfl⟩, hxa⟩ := ha
              change c₀ 0 + w₀ 0 = a at hxa
              let u₀ : Fin s → R := fun i ↦ (c₀ + w₀) i.succ
              have heq_sub : ∀ u : Fin s → R,
                  eFin.symm (a, u) ∈ S ↔ u ∈ (u₀ + ·) '' (K_tail : Set (Fin s → R)) := by
                intro u
                rw [heFin_symm a u]; constructor
                · rintro ⟨w, hwK, hwu⟩
                  refine ⟨fun i ↦ (w - w₀) i.succ, ?_,
                    by ext i; simpa [u₀] using congrFun hwu i.succ⟩
                  change Fin.cons (0 : R) (fun i ↦ (w - w₀) i.succ) ∈ K
                  have h0 : (w - w₀) 0 = 0 := by
                    have h0' : c₀ 0 + w 0 = c₀ 0 + w₀ 0 := (congrFun hwu 0).trans hxa.symm
                    exact sub_eq_zero.mpr (add_left_cancel h0')
                  convert K.sub_mem hwK hw₀K using 1
                  ext i; exact Fin.cases h0.symm (fun _ ↦ rfl) i
                · rintro ⟨v, hvK, hvu⟩
                  have hvK' : Fin.cons (0 : R) v ∈ K := hvK
                  refine ⟨w₀ + Fin.cons (0 : R) v, K.add_mem hw₀K hvK', ?_⟩
                  ext i; refine Fin.cases (by simpa using hxa) (fun j ↦ ?_) i
                  change c₀ j.succ + (w₀ j.succ + v j) = u j
                  rw [← add_assoc]
                  exact congrFun hvu j
              calc ∑ u : Fin s → R, (if eFin.symm (a, u) ∈ S then
                      ξ.real {a} * ∏ i : Fin s, ξ.real {u i} else 0)
                  = ξ.real {a} * (Measure.pi fun _ : Fin s ↦ ξ).real
                      ((u₀ + ·) '' (K_tail : Set (Fin s → R))) := by
                    rw [measureReal_eq_sum_filter (Measure.pi fun _ : Fin s ↦ ξ),
                      Finset.sum_filter, Finset.mul_sum]
                    refine Finset.sum_congr rfl fun u _ ↦ ?_
                    change (if eFin.symm (a, u) ∈ S then _ else 0) =
                      ξ.real {a} * if u ∈ (u₀ + ·) '' (K_tail : Set (Fin s → R)) then _ else 0
                    rw [heq_sub u]; split_ifs
                    · rw [measureReal_pi_singleton]
                    · simp
                _ ≤ ξ.real {a} * (1 - η) ^ b' :=
                    mul_le_mul_of_nonneg_left (hmeas_tail u₀) measureReal_nonneg
            · rw [ite_eq_right ha, zero_mul]
              refine le_of_eq (Finset.sum_eq_zero fun u _ ↦ ite_eq_right fun hmem ↦ ?_)
              obtain ⟨w, hwK, hwu⟩ := hmem
              refine absurd ⟨w 0, ⟨w, hwK, rfl⟩, ?_⟩ ha
              have h0 := congrFun hwu 0
              rw [heFin_symm] at h0
              simpa using h0
        _ = ξ.real ((c₀ 0 + ·) '' (K_head : Set R)) * (1 - η) ^ b' := by
            rw [← Finset.sum_mul, measureReal_eq_sum_filter, Finset.sum_filter]
            rfl
    by_cases htop : K_head = ⊤
    · refine ⟨b', Nat.le_succ_of_le hb'_le, ?_, fun c₀ ↦ (hpi_split c₀).trans
        (mul_le_of_le_one_left (pow_nonneg (sub_nonneg.mpr hη1) _) measureReal_le_one)⟩
      have hhead_card : Nat.card K_head = Nat.card R := by
        rw [htop]; simp
      rw [hcard_eq, hhead_card, pow_succ', mul_assoc]
      exact Nat.mul_le_mul_left _ hcard_tail
    · refine ⟨b' + 1, Nat.succ_le_succ hb'_le, ?_, fun c₀ ↦ ?_⟩
      · rw [hcard_eq, pow_succ', pow_succ', mul_assoc]
        calc Nat.card R * (Nat.card R) ^ s
            ≤ Nat.card R * (Nat.card K_tail * (Nat.card R) ^ b') :=
              Nat.mul_le_mul_left _ hcard_tail
          _ = Nat.card K_tail * (Nat.card R * (Nat.card R) ^ b') := by ring
          _ ≤ Nat.card K_head * (Nat.card K_tail * (Nat.card R * (Nat.card R) ^ b')) :=
              Nat.le_mul_of_pos_left _ Nat.card_pos
      · rw [pow_succ']
        exact (hpi_split c₀).trans (mul_le_mul_of_nonneg_right (hη K_head htop (c₀ 0))
          (pow_nonneg (sub_nonneg.mpr hη1) _))

/-- Subgroup-tower bound specialized to `2^s * Nat.card K ≤ (Nat.card R)^s`. -/
theorem prob_pi_mem_addSubgroup_coset_le {R : Type*} [AddCommGroup R] [Finite R]
    [MeasurableSpace R] [MeasurableSingletonClass R] (ξ : Measure R) [IsProbabilityMeasure ξ]
    {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hη : ∀ (H : AddSubgroup R), H ≠ ⊤ → ∀ c : R, ξ.real ((c + ·) '' (H : Set R)) ≤ 1 - η)
    {s : ℕ} (K : AddSubgroup (Fin s → R))
    (hK : 2 ^ s * Nat.card K ≤ (Nat.card R) ^ s)
    (c₀ : Fin s → R) :
    (Measure.pi fun _ : Fin s ↦ ξ).real ((c₀ + ·) '' (K : Set (Fin s → R))) ≤
      (1 - η) ^ (s / Nat.clog 2 (Nat.card R)) := by
  obtain ⟨b, _, hcard, hmeas⟩ := exists_card_le_and_pi_coset_le ξ hη1 hη s K
  refine (hmeas c₀).trans (pow_le_pow_of_le_one (sub_nonneg.mpr hη1) (sub_le_self _ hη0) ?_)
  have h1 : 2 ^ s * Nat.card K ≤ Nat.card K * (2 ^ Nat.clog 2 (Nat.card R)) ^ b :=
    hK.trans (hcard.trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.le_pow_clog (by norm_num) _) b)))
  rw [mul_comm (2 ^ s), ← pow_mul] at h1
  have h3 : s ≤ Nat.clog 2 (Nat.card R) * b :=
    (Nat.pow_le_pow_iff_right (by norm_num)).mp (Nat.le_of_mul_le_mul_left h1 Nat.card_pos)
  by_cases hclog : Nat.clog 2 (Nat.card R) = 0
  · rw [hclog, zero_mul] at h3; simp [Nat.le_zero.mp h3]
  · exact Nat.div_le_of_le_mul h3

/-- Probability that an i.i.d. vector `w : Fin r → R` maps via an `s × r` matrix with an
invertible `s × s` minor into cosets of a proper additive subgroup `H ≠ ⊤`. -/
theorem prob_mulVec_mem_addSubgroup_coset_le {R : Type*} [CommRing R]
    [Finite R] [MeasurableSpace R] [MeasurableSingletonClass R] (ξ : Measure R)
    [IsProbabilityMeasure ξ] {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hη : ∀ (H : AddSubgroup R), H ≠ ⊤ → ∀ c : R, ξ.real ((c + ·) '' (H : Set R)) ≤ 1 - η)
    {r s : ℕ} (B : Matrix (Fin s) (Fin r) R) (J : Fin s ↪ Fin r)
    (hBJ : IsUnit (B.submatrix id J)) (H : AddSubgroup R) (hH : H ≠ ⊤)
    (P : Fin s → R → Prop) (hP : ∀ k x y, P k x → P k y → x - y ∈ H) :
    (Measure.pi fun _ : Fin r ↦ ξ).real {w : Fin r → R | ∀ k : Fin s, P k ((B *ᵥ w) k)} ≤
      (1 - η) ^ (s / Nat.clog 2 (Nat.card R)) := by
  classical
  let p : Fin r → Prop := fun j ↦ j ∈ Set.range J
  let eJ : Fin s ≃ {j : Fin r // p j} :=
    { toFun := fun l ↦ ⟨J l, ⟨l, rfl⟩⟩
      invFun := fun j ↦ Classical.choose j.2
      left_inv := fun l ↦ J.injective (Classical.choose_spec (⟨l, rfl⟩ : J l ∈ Set.range J))
      right_inv := fun ⟨_, hj⟩ ↦ Subtype.ext (Classical.choose_spec hj) }
  let e : Fin s ⊕ {j : Fin r // ¬ p j} ≃ Fin r :=
    (eJ.sumCongr (Equiv.refl _)).trans (Equiv.sumCompl p)
  let C : Matrix (Fin s) (Fin s) R := B.submatrix id J
  have hCdet : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det _).mp hBJ
  have hCinv : C⁻¹ * C = 1 := Matrix.nonsing_inv_mul C hCdet
  let K : AddSubgroup (Fin s → R) :=
    (AddSubgroup.pi Set.univ fun _ : Fin s ↦ H).comap C.mulVecLin.toAddMonoidHom
  have hK_card : 2 ^ s * Nat.card K ≤ (Nat.card R) ^ s := by
    let hK_iso : K ≃+ AddSubgroup.pi Set.univ (fun _ : Fin s ↦ H) :=
      { toFun := fun ⟨v, hv⟩ ↦ ⟨C *ᵥ v, by simpa [K] using hv⟩
        invFun := fun ⟨z, hz⟩ ↦ ⟨C⁻¹ *ᵥ z, by
          change C *ᵥ (C⁻¹ *ᵥ z) ∈ AddSubgroup.pi Set.univ fun _ ↦ H
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv C hCdet, Matrix.one_mulVec]
          exact hz⟩
        left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by simp [Matrix.mulVec_mulVec, hCinv])
        right_inv := fun ⟨_, _⟩ ↦
          Subtype.ext (by simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv C hCdet])
        map_add' := fun ⟨_, _⟩ ⟨_, _⟩ ↦ Subtype.ext (Matrix.mulVec_add C _ _) }
    let hpi_iso : AddSubgroup.pi Set.univ (fun _ : Fin s ↦ H) ≃ (Fin s → H) :=
      { toFun := fun ⟨z, hz⟩ k ↦ ⟨z k, hz k (Set.mem_univ k)⟩
        invFun := fun f ↦ ⟨fun k ↦ (f k).1, fun k _ ↦ (f k).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr hK_iso.toEquiv, Nat.card_congr hpi_iso, Nat.card_fun, Nat.card_fin]
    have hH2 : 2 * Nat.card H ≤ Nat.card R := by
      have hdvd := H.card_mul_index
      have hidx : 2 ≤ H.index := by
        by_contra hlt
        have hpos : 0 < H.index := Nat.pos_of_ne_zero fun hz ↦ by
          rw [hz, mul_zero] at hdvd
          exact Nat.card_pos.ne' hdvd.symm
        exact hH (AddSubgroup.index_eq_one.mp (by omega))
      calc 2 * Nat.card H ≤ H.index * Nat.card H := Nat.mul_le_mul_right _ hidx
        _ = Nat.card R := by rw [mul_comm, hdvd]
    calc 2 ^ s * (Nat.card H) ^ s = (2 * Nat.card H) ^ s := (mul_pow 2 (Nat.card H) s).symm
      _ ≤ (Nat.card R) ^ s := Nat.pow_le_pow_left hH2 s
  refine measureReal_pi_cond_le_of_equiv ξ e _ fun y ↦ ?_
  by_cases hex : ∃ u₀ : Fin s → R, ∀ k : Fin s, P k ((B *ᵥ ((piSumEquiv e).symm (u₀, y))) k)
  · obtain ⟨u₀, hu₀⟩ := hex
    have hsub : {u : Fin s → R | ∀ k : Fin s, P k ((B *ᵥ ((piSumEquiv e).symm (u, y))) k)} ⊆
        (u₀ + ·) '' (K : Set (Fin s → R)) := by
      intro u hu; refine ⟨u - u₀, ?_, add_sub_cancel u₀ u⟩
      change ∀ k ∈ Set.univ, (C *ᵥ (u - u₀)) k ∈ H; intro k _
      have hdiff : B *ᵥ ((piSumEquiv e).symm (u, y)) - B *ᵥ ((piSumEquiv e).symm (u₀, y)) =
          C *ᵥ (u - u₀) := by
        ext k'; simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib]
        have hnz : ∀ j ∈ (Finset.univ : Finset (Fin r)), j ∉ Finset.univ.image J →
            B k' j * ((piSumEquiv e).symm (u, y)) j -
              B k' j * ((piSumEquiv e).symm (u₀, y)) j = 0 := by
          intro j _ hj
          have hnp : ¬ p j := fun ⟨l, hl⟩ ↦ hj (Finset.mem_image.mpr ⟨l, Finset.mem_univ l, hl⟩)
          have he : e.symm j = Sum.inr ⟨j, hnp⟩ := by
            simp [e, Equiv.sumCompl_symm_apply_of_neg hnp]
          simp [piSumEquiv_symm_apply, he]
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image J)) hnz,
          Finset.sum_image (fun _ _ _ _ h ↦ J.injective h)]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        have hpJ : p (J l) := ⟨l, rfl⟩
        have heJ_eq : eJ.symm ⟨J l, hpJ⟩ = l := J.injective (Classical.choose_spec hpJ)
        have he : e.symm (J l) = Sum.inl l := by
          simp [e, Equiv.sumCompl_symm_apply_of_pos hpJ, heJ_eq]
        simp [piSumEquiv_symm_apply, he, C, mul_sub]
      rw [← congrFun hdiff k, Pi.sub_apply]; exact hP k _ _ (hu k) (hu₀ k)
    exact (measureReal_mono hsub).trans
      (prob_pi_mem_addSubgroup_coset_le ξ hη0 hη1 hη K hK_card u₀)
  · push Not at hex
    have hempty :
        {u : Fin s → R | ∀ k : Fin s, P k ((B *ᵥ ((piSumEquiv e).symm (u, y))) k)} = ∅ := by
      ext u; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall]
      exact hex u
    rw [hempty, measureReal_empty]; exact pow_nonneg (sub_nonneg.mpr hη1) _

/-! ### 3. Left and right sparse dual expansion bounds -/

private lemma prob_sum_smulAddChar_eq_one_le {R : Type*} [CommRing R] [Finite R]
    [MeasurableSpace R] [MeasurableSingletonClass R] (ξ : Measure R) [IsProbabilityMeasure ξ]
    {η : ℝ} (hη1 : η ≤ 1)
    (hη : ∀ (H : AddSubgroup R), H ≠ ⊤ → ∀ c : R, ξ.real ((c + ·) '' (H : Set R)) ≤ 1 - η)
    {n : ℕ} (φ : Fin n → AddChar R ℂ) (hφ : φ ≠ 1) :
    (Measure.pi fun _ : Fin n ↦ ξ).real
        {v : Fin n → R | (∏ i : Fin n, smulAddChar (v i) (φ i)) = 1} ≤ 1 - η := by
  classical
  let : Fintype R := Fintype.ofFinite R
  have hex : ∃ i₀ : Fin n, φ i₀ ≠ 1 := by by_contra h; push Not at h; exact hφ (funext h)
  obtain ⟨i₀, hi₀⟩ := hex
  let H : AddSubgroup R :=
    { carrier := {r : R | smulAddChar r (φ i₀) = 1}
      zero_mem' := smulAddChar_zero_left _
      add_mem' := fun {a b} ha hb ↦ by
        change smulAddChar (a + b) (φ i₀) = 1; rw [smulAddChar_add_left, ha, hb, mul_one]
      neg_mem' := fun {a} ha ↦ by
        change smulAddChar (-a) (φ i₀) = 1; rw [smulAddChar_neg_left, ha, inv_one] }
  have hH : H ≠ ⊤ := fun htop ↦ hi₀ (by simpa [H] using (htop ▸ trivial : (1 : R) ∈ H))
  let p : Fin n → Prop := fun i ↦ i = i₀
  let eUnit : Unit ≃ {i : Fin n // p i} :=
    { toFun := fun _ ↦ ⟨i₀, rfl⟩
      invFun := fun _ ↦ ()
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, hi⟩ ↦ Subtype.ext hi.symm }
  let e : Unit ⊕ {i : Fin n // ¬ p i} ≃ Fin n :=
    (eUnit.sumCongr (Equiv.refl _)).trans (Equiv.sumCompl p)
  refine measureReal_pi_cond_le_of_equiv ξ e _ fun y ↦ ?_
  let ψ : AddChar R ℂ := ∏ j : {i : Fin n // i ≠ i₀}, smulAddChar (y j) (φ j.1)
  have hev : ∀ u : Unit → R, (∏ i : Fin n, smulAddChar ((piSumEquiv e).symm (u, y) i) (φ i)) =
      smulAddChar (u ()) (φ i₀) * ψ := fun u ↦ by
    rw [Fintype.prod_eq_mul_prod_subtype_ne
      (fun i : Fin n ↦ smulAddChar ((piSumEquiv e).symm (u, y) i) (φ i)) i₀]
    congr 1
    · have he : e.symm i₀ = Sum.inl () := e.symm_apply_eq.mpr rfl
      simp [piSumEquiv_symm_apply, he]
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      have he : e.symm j.1 = Sum.inr j := e.symm_apply_eq.mpr rfl
      simp [piSumEquiv_symm_apply, he]
  let eU : (Unit → R) ≃ R := Equiv.funUnique Unit R
  have hmeas_eq : (Measure.pi fun _ : Unit ↦ ξ).real
        {u : Unit → R | (∏ i : Fin n, smulAddChar ((piSumEquiv e).symm (u, y) i) (φ i)) = 1} =
      ξ.real {r : R | smulAddChar r (φ i₀) * ψ = 1} := by
    rw [measureReal_eq_sum_filter, Finset.sum_filter,
      measureReal_eq_sum_filter, Finset.sum_filter]
    refine Fintype.sum_equiv eU
      (fun u ↦ if (∏ i : Fin n, smulAddChar ((piSumEquiv e).symm (u, y) i) (φ i)) = 1
        then (Measure.pi fun _ ↦ ξ).real {u} else 0)
      (fun r ↦ if smulAddChar r (φ i₀) * ψ = 1 then ξ.real {r} else 0) fun u ↦ ?_
    simp only [hev u, eU, Equiv.funUnique_apply]
    split_ifs
    · rw [measureReal_pi_singleton, Fintype.prod_unique]
    · rfl
  rw [hmeas_eq]
  by_cases hex_r : ∃ r₀ : R, smulAddChar r₀ (φ i₀) * ψ = 1
  · obtain ⟨r₀, hr₀⟩ := hex_r
    have hset : {r : R | smulAddChar r (φ i₀) * ψ = 1} = (r₀ + ·) '' (H : Set R) := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe]
      refine ⟨fun hr ↦ ⟨r - r₀, ?_, add_sub_cancel r₀ r⟩, fun ⟨h, hh, hadd⟩ ↦ ?_⟩
      · change smulAddChar (r - r₀) (φ i₀) = 1
        rw [sub_eq_add_neg, smulAddChar_add_left, smulAddChar_neg_left,
          eq_inv_of_mul_eq_one_left hr, eq_inv_of_mul_eq_one_left hr₀, mul_inv_cancel]
      · rw [← hadd, smulAddChar_add_left, show smulAddChar h (φ i₀) = 1 from hh, mul_one, hr₀]
    rw [hset]; exact hη H hH r₀
  · have hempty : {r : R | smulAddChar r (φ i₀) * ψ = 1} = ∅ := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hr ↦ hex_r ⟨r, hr⟩
    rw [hempty, measureReal_empty]; exact sub_nonneg.mpr hη1

private lemma prob_pi_col_subset_vanish_le {R : Type*} [CommRing R] [Finite R]
    [MeasurableSpace R] [MeasurableSingletonClass R] (ξ : Measure R) [IsProbabilityMeasure ξ]
    {η : ℝ} (hη1 : η ≤ 1)
    (hη : ∀ (H : AddSubgroup R), H ≠ ⊤ → ∀ c : R, ξ.real ((c + ·) '' (H : Set R)) ≤ 1 - η)
    {n m : ℕ} (φ : Fin n → AddChar R ℂ) (hφ : φ ≠ 1) (S : Finset (Fin m)) :
    (iidMatMeasure ξ n m).real
        {x | ∀ j ∈ S, (∏ i : Fin n, smulAddChar ((matOfPair x) i j) (φ i)) = 1} ≤
      (1 - η) ^ S.card := by
  classical
  let : Fintype R := Fintype.ofFinite R
  let p : Fin n × Fin m → Prop := fun a ↦ a.2 ∈ S
  let eCol : (Fin n × {j : Fin m // j ∈ S}) ≃ {a : Fin n × Fin m // p a} :=
    { toFun := fun ⟨i, j⟩ ↦ ⟨(i, j.1), j.2⟩
      invFun := fun a ↦ (a.1.1, ⟨a.1.2, a.2⟩)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let e : (Fin n × {j : Fin m // j ∈ S}) ⊕ {a : Fin n × Fin m // ¬ p a} ≃ Fin n × Fin m :=
    (eCol.sumCongr (Equiv.refl _)).trans (Equiv.sumCompl p)
  refine measureReal_pi_cond_le_of_equiv ξ e _ fun y ↦ ?_
  let Q := fun v : Fin n → R ↦ (∏ i : Fin n, smulAddChar (v i) (φ i)) = 1
  have hQ_iff : ∀ u : Fin n × {j : Fin m // j ∈ S} → R,
      (∀ j ∈ S,
        (∏ i : Fin n, smulAddChar ((matOfPair ((piSumEquiv e).symm (u, y))) i j) (φ i)) = 1) ↔
        ∀ j : {j // j ∈ S}, Q (fun i ↦ u (i, j)) := fun u ↦ by
    refine ⟨fun h j ↦ ?_, fun h j hj ↦ ?_⟩
    · have hcol : ∀ i : Fin n, (piSumEquiv e).symm (u, y) (i, j.1) = u (i, j) := fun i ↦ by
        have he : e.symm (i, j.1) = Sum.inl (i, j) := by
          simp [e, Equiv.sumCompl_symm_apply_of_pos (show p (i, j.1) from j.2), eCol]
        simp [piSumEquiv_symm_apply, he]
      simpa [Q, hcol] using h j.1 j.2
    · have hcol : ∀ i : Fin n, (piSumEquiv e).symm (u, y) (i, j) = u (i, ⟨j, hj⟩) := fun i ↦ by
        have he : e.symm (i, j) = Sum.inl (i, ⟨j, hj⟩) := by
          simp [e, Equiv.sumCompl_symm_apply_of_pos (show p (i, j) from hj), eCol]
        simp [piSumEquiv_symm_apply, he]
      simpa [Q, hcol] using h ⟨j, hj⟩
  rw [measureReal_eq_sum_filter, Finset.sum_filter]
  let eMat : (Fin n × {j : Fin m // j ∈ S} → R) ≃ ({j : Fin m // j ∈ S} → (Fin n → R)) :=
    (Equiv.curry (Fin n) {j : Fin m // j ∈ S} R).trans (Equiv.piComm (fun _ _ ↦ R))
  calc ∑ u : Fin n × {j : Fin m // j ∈ S} → R,
        (if ∀ j ∈ S, (∏ i : Fin n, smulAddChar
            ((matOfPair ((piSumEquiv e).symm (u, y))) i j) (φ i)) = 1
          then (Measure.pi fun _ ↦ ξ).real {u} else 0)
      = ∑ u : Fin n × {j : Fin m // j ∈ S} → R,
          ∏ j : {j // j ∈ S},
            if Q (fun i ↦ u (i, j))
            then (Measure.pi fun _ ↦ ξ).real {fun i ↦ u (i, j)} else 0 := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        by_cases hq : ∀ j : {j // j ∈ S}, Q (fun i ↦ u (i, j))
        · rw [ite_eq_left ((hQ_iff u).mpr hq), measureReal_pi_singleton,
            Fintype.prod_prod_type_right]
          refine (Finset.prod_congr rfl fun j _ ↦ ?_).symm
          rw [ite_eq_left (hq j), measureReal_pi_singleton]
        · obtain ⟨j, hj⟩ := not_forall.mp hq
          rw [ite_eq_right (mt (hQ_iff u).mp hq)]
          exact (Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)).symm
    _ = ∑ f : {j // j ∈ S} → (Fin n → R),
          ∏ j : {j // j ∈ S}, if Q (f j) then (Measure.pi fun _ ↦ ξ).real {f j} else 0 :=
        Fintype.sum_equiv eMat _ _ fun _ ↦ rfl
    _ = ∏ j : {j // j ∈ S}, (Measure.pi fun _ : Fin n ↦ ξ).real {v | Q v} := by
        rw [← Fintype.prod_sum (fun (_ : {j // j ∈ S}) (v : Fin n → R) ↦
          if Q v then (Measure.pi fun _ ↦ ξ).real {v} else 0)]
        exact Finset.prod_congr rfl fun _ _ ↦ by rw [measureReal_eq_sum_filter, Finset.sum_filter]
    _ ≤ ∏ _ : {j // j ∈ S}, (1 - η) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ measureReal_nonneg) fun _ _ ↦
          prob_sum_smulAddChar_eq_one_le ξ hη1 hη φ hφ
    _ = (1 - η) ^ S.card := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]

private lemma card_le_of_charSupportCard_mem_Icc {R : Type*} [CommRing R] [Finite R]
    {n K : ℕ} (cands : Finset (Fin n → AddChar R ℂ))
    (hcands : ∀ φ ∈ cands, 1 ≤ charSupportCard φ ∧ charSupportCard φ ≤ K) :
    cands.card ≤ ∑ k ∈ Finset.Icc 1 K, (Nat.choose n k) * (Nat.card R) ^ k := by
  classical
  let : Fintype R := Fintype.ofFinite R
  have hsub_all : cands ⊆ (Finset.Icc 1 K).biUnion fun k ↦
      Finset.univ.filter fun φ : Fin n → AddChar R ℂ ↦ charSupportCard φ = k := by
    intro φ hφ
    obtain ⟨h1, h2⟩ := hcands φ hφ
    exact Finset.mem_biUnion.mpr ⟨charSupportCard φ, Finset.mem_Icc.mpr ⟨h1, h2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  refine (Finset.card_le_card hsub_all).trans (Finset.card_biUnion_le.trans ?_)
  refine Finset.sum_le_sum fun k _ ↦ ?_
  let cover := (Finset.powersetCard k (Finset.univ : Finset (Fin n))).biUnion fun T ↦
    (Finset.univ : Finset (T → AddChar R ℂ)).image fun g i ↦ if hi : i ∈ T then g ⟨i, hi⟩ else 1
  have hsub :
      (Finset.univ.filter fun φ : Fin n → AddChar R ℂ ↦ charSupportCard φ = k) ⊆ cover := by
    intro φ hφ
    have hcard_eq : (Finset.univ.filter fun i ↦ φ i ≠ 1).card = k := by
      rw [← charSupportCard_eq_card_filter]; exact (Finset.mem_filter.mp hφ).2
    refine Finset.mem_biUnion.mpr ⟨Finset.univ.filter fun i ↦ φ i ≠ 1,
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard_eq⟩,
      Finset.mem_image.mpr ⟨fun i ↦ φ i.1, Finset.mem_univ _, ?_⟩⟩
    ext i x
    by_cases hi : i ∈ Finset.univ.filter fun i ↦ φ i ≠ 1
    · simp [hi]
    · have h1 : φ i = 1 := by simpa using hi
      simp [hi, h1]
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  calc ∑ T ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
        ((Finset.univ : Finset (T → AddChar R ℂ)).image _).card
      ≤ ∑ _ ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)), (Nat.card R) ^ k :=
        Finset.sum_le_sum fun T hT ↦ Finset.card_image_le.trans (by
          rw [Finset.card_univ, Fintype.card_fun, AddChar.card_eq, Fintype.card_coe,
            (Finset.mem_powersetCard.mp hT).2, Nat.card_eq_fintype_card])
    _ = (Nat.choose n k) * (Nat.card R) ^ k := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul]

/-- Left dual expansion failure probability bound. -/
theorem prob_exists_leftDual_fail_le {R : Type*} [CommRing R] [Finite R]
    [MeasurableSpace R] [MeasurableSingletonClass R] (ξ : Measure R) [IsProbabilityMeasure ξ]
    {η : ℝ} (hη1 : η ≤ 1)
    (hη : ∀ (H : AddSubgroup R), H ≠ ⊤ → ∀ c : R, ξ.real ((c + ·) '' (H : Set R)) ≤ 1 - η)
    (n m K r : ℕ) :
    (iidMatMeasure ξ n m).real
        {x | ∃ φ : Fin n → AddChar R ℂ,
          1 ≤ charSupportCard φ ∧ charSupportCard φ ≤ K ∧
            r ≤ leftDualColCount (matOfPair x) φ} ≤
      (∑ k ∈ Finset.Icc 1 K, (Nat.choose n k : ℝ) * (Nat.card R : ℝ) ^ k) *
        (Nat.choose m r : ℝ) * (1 - η) ^ r := by
  classical
  let : Fintype R := Fintype.ofFinite R
  let cands := Finset.univ.filter fun φ : Fin n → AddChar R ℂ ↦
    1 ≤ charSupportCard φ ∧ charSupportCard φ ≤ K
  let colSets := Finset.powersetCard r (Finset.univ : Finset (Fin m))
  have hcover :
      {x : Fin n × Fin m → R | ∃ φ : Fin n → AddChar R ℂ,
        1 ≤ charSupportCard φ ∧ charSupportCard φ ≤ K ∧
          r ≤ leftDualColCount (matOfPair x) φ} ⊆
      ⋃ φ ∈ cands, ⋃ S ∈ colSets,
        {x | ∀ j ∈ S, (∏ i : Fin n, smulAddChar ((matOfPair x) i j) (φ i)) = 1} := by
    rintro x ⟨φ, h1, h2, hr⟩
    rw [leftDualColCount_eq_card_filter] at hr
    obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hr
    exact Set.mem_iUnion₂.mpr ⟨φ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩,
      Set.mem_iUnion₂.mpr ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS_card⟩,
        fun j hj ↦ (Finset.mem_filter.mp (hS_sub hj)).2⟩⟩
  have hcands_card : cands.card ≤ ∑ k ∈ Finset.Icc 1 K, (Nat.choose n k) * (Nat.card R) ^ k :=
    card_le_of_charSupportCard_mem_Icc cands fun _ hφ ↦ (Finset.mem_filter.mp hφ).2
  calc (iidMatMeasure ξ n m).real _
      ≤ (iidMatMeasure ξ n m).real (⋃ φ ∈ cands, ⋃ S ∈ colSets, _) :=
        measureReal_mono hcover (measure_ne_top _ _)
    _ ≤ ∑ φ ∈ cands, (iidMatMeasure ξ n m).real (⋃ S ∈ colSets, _) :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ φ ∈ cands, ∑ S ∈ colSets, (1 - η) ^ r := by
        refine Finset.sum_le_sum fun φ hφ ↦ (measureReal_biUnion_finset_le _ _).trans ?_
        refine Finset.sum_le_sum fun S hS ↦ ?_
        have hφ_ne : φ ≠ 1 := fun h1 ↦ by
          have hpos := (Finset.mem_filter.mp hφ).2.1
          rw [h1, charSupportCard_one] at hpos
          omega
        simpa [(Finset.mem_powersetCard.mp hS).2] using
          prob_pi_col_subset_vanish_le ξ hη1 hη φ hφ_ne S
    _ = (cands.card : ℝ) * (Nat.choose m r : ℝ) * (1 - η) ^ r := by
        simp only [Finset.sum_const, nsmul_eq_mul, colSets, Finset.card_powersetCard,
          Finset.card_univ, Fintype.card_fin]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (by exact_mod_cast hcands_card)
          (Nat.cast_nonneg _)) (pow_nonneg (sub_nonneg.mpr hη1) _)

/-- Right dual expansion failure probability bound, deduced by matrix transposition. -/
theorem prob_exists_rightDual_fail_le {R : Type*} [CommRing R] [Finite R]
    [MeasurableSpace R] [MeasurableSingletonClass R] (ξ : Measure R) [IsProbabilityMeasure ξ]
    {η : ℝ} (hη1 : η ≤ 1)
    (hη : ∀ (H : AddSubgroup R), H ≠ ⊤ → ∀ c : R, ξ.real ((c + ·) '' (H : Set R)) ≤ 1 - η)
    (n m K r : ℕ) :
    (iidMatMeasure ξ n m).real
        {x | ∃ ζ : Fin m → AddChar R ℂ,
          1 ≤ charSupportCard ζ ∧ charSupportCard ζ ≤ K ∧
            r ≤ rightDualRowCount (matOfPair x) ζ} ≤
      (∑ k ∈ Finset.Icc 1 K, (Nat.choose m k : ℝ) * (Nat.card R : ℝ) ^ k) *
        (Nat.choose n r : ℝ) * (1 - η) ^ r := by
  classical
  let : Fintype R := Fintype.ofFinite R
  let eSwap : (Fin n × Fin m → R) ≃ (Fin m × Fin n → R) :=
    Equiv.piCongrLeft' (fun _ ↦ R) (Equiv.prodComm (Fin n) (Fin m))
  have hmeas_eq :
      (iidMatMeasure ξ n m).real
        {x | ∃ ζ : Fin m → AddChar R ℂ,
          1 ≤ charSupportCard ζ ∧ charSupportCard ζ ≤ K ∧
            r ≤ rightDualRowCount (matOfPair x) ζ} =
      (iidMatMeasure ξ m n).real
        {y | ∃ ζ : Fin m → AddChar R ℂ,
          1 ≤ charSupportCard ζ ∧ charSupportCard ζ ≤ K ∧
            r ≤ leftDualColCount (matOfPair y) ζ} := by
    rw [measureReal_eq_sum_filter, Finset.sum_filter,
      measureReal_eq_sum_filter, Finset.sum_filter]
    refine Fintype.sum_equiv eSwap _ _ fun x ↦ ?_
    have heq_cnt : ∀ ζ : Fin m → AddChar R ℂ,
        rightDualRowCount (matOfPair x) ζ = leftDualColCount (matOfPair (eSwap x)) ζ := fun ζ ↦ by
      rw [rightDualRowCount_eq_card_filter, leftDualColCount_eq_card_filter]
      rfl
    simp only [heq_cnt]
    split_ifs
    · rw [iidMatMeasure_def, iidMatMeasure_def,
        measureReal_pi_singleton, measureReal_pi_singleton]
      exact (Equiv.prodComm (Fin m) (Fin n)).prod_comp (fun p ↦ ξ.real {x p}) |>.symm
    · rfl
  rw [hmeas_eq]
  exact prob_exists_leftDual_fail_le ξ hη1 hη m n K r

end DualExpansion

end Papers.arxiv_2609_10894
