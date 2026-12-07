module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel González-Regadera, Raúl M. Falcón,
   María Dolores Frau, "Critical sets of Latin squares based on autoparatopisms",
   arXiv:2609.21532 (v1), https://arxiv.org/abs/2609.21532, DOI:
   https://doi.org/10.1007/s10623-026-01959-y. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_21532.Defs
public import Papers.arxiv_2609_21532.PowersAndOrbits
public import Papers.arxiv_2609_21532.OrderFourBounds

/-!
# Example 2.8: Paratopism Powers, Entry Orbits, and Critical-Set Spectra

Complete formalization of Example 2.8 (lines 208--270) from
`arXiv:2609.21532v1` (*Critical sets of Latin squares based on autoparatopisms*), proved under
standard Lean axioms inside `namespace Papers.arxiv_2609_21532`:

- `ex28Theta := ((0 1); (1, (0 1 2), (0 1)))`, proof of `orderOf ex28Theta = 6`, and explicit
  evaluations of the powers `k = 2..5`.
- `ex28Square` and `ex28AltSquare`, their exact membership characterizations in
  `fixedLatinSquares (ex28Theta ^ k)` across odd and even `k`, and the `2`-orbit partition
  `ncard_entryOrbits_ex28 = 2`.
- Verification of `ex28P1` and `ex28P2` across all `k = 0..5`, including the disproof
  `ex28P2_not_mem_thetaCriticalSets_zero` of line 251's `l = 0` claim, complete singleton and
  non-critical orbit characterizations for odd powers `k ∈ {1, 5}` and `k = 3`, and exact
  evaluations `scsTheta = lcsTheta = 1` for `k ∈ {1, 3, 5}` and `scsTheta = lcsTheta = 2` for
  `l ∈ {2, 4}`.

## Main declarations

- `Papers.arxiv_2609_21532.ex28Theta`, `Papers.arxiv_2609_21532.orderOf_ex28Theta`,
  `Papers.arxiv_2609_21532.ex28Theta_pow_two`,
  `Papers.arxiv_2609_21532.ex28Theta_pow_three`,
  `Papers.arxiv_2609_21532.ex28Theta_pow_four`,
  `Papers.arxiv_2609_21532.ex28Theta_pow_five`.
- `Papers.arxiv_2609_21532.ex28Square`, `Papers.arxiv_2609_21532.ex28AltSquare`,
  `Papers.arxiv_2609_21532.ncard_entryOrbits_ex28`.
- `Papers.arxiv_2609_21532.ex28P1`, `Papers.arxiv_2609_21532.ex28P2`,
  `Papers.arxiv_2609_21532.ex28P1_mem_thetaCriticalSets`,
  `Papers.arxiv_2609_21532.ex28P1_not_mem_thetaCriticalSets_zero`,
  `Papers.arxiv_2609_21532.ex28P2_mem_thetaCriticalSets`,
  `Papers.arxiv_2609_21532.ex28P2_not_mem_thetaCriticalSets_zero`,
  `Papers.arxiv_2609_21532.ex28P2_not_mem_thetaCriticalSets_odd`,
  `Papers.arxiv_2609_21532.not_mem_thetaCriticalSets_of_subset_orbit_012`.
- `Papers.arxiv_2609_21532.ex28_singleton_mem_thetaCriticalSets_of_odd`,
  `Papers.arxiv_2609_21532.ex28_singleton_mem_thetaCriticalSets_one_five`,
  `Papers.arxiv_2609_21532.not_mem_thetaCriticalSets_of_subset_orbit_012_pow`,
  `Papers.arxiv_2609_21532.ex28_singleton_mem_thetaCriticalSets_three`,
  `Papers.arxiv_2609_21532.ex28_pow_three_remaining_orbits_sym`,
  `Papers.arxiv_2609_21532.not_mem_thetaCriticalSets_of_pow_three_remaining`.
- `Papers.arxiv_2609_21532.scsTheta_ex28_odd`, `Papers.arxiv_2609_21532.lcsTheta_ex28_odd`,
  `Papers.arxiv_2609_21532.scsTheta_ex28_even`, `Papers.arxiv_2609_21532.lcsTheta_ex28_even`.

## Source correspondence

`main_arxiv.tex` (`arXiv:2609.21532v1`):
- Example 2.8 (lines 208--270): all definitions and theorems in this
  module; in particular, bullets 1 and 3 (lines 252--269) are formalized by
  `ex28_singleton_mem_thetaCriticalSets_of_odd`,
  `ex28_singleton_mem_thetaCriticalSets_one_five`,
  `not_mem_thetaCriticalSets_of_subset_orbit_012_pow`,
  `ex28_singleton_mem_thetaCriticalSets_three`, `ex28_pow_three_remaining_orbits_sym`, and
  `not_mem_thetaCriticalSets_of_pow_three_remaining`.

## Formalization Notes

See `README.md#formalization-notes`:
- Example 2.8 (line 251) claims `P₂ ∈ CS_{Θ^l}(L)` for
  `l ∈ {0, 2, 4}`; this fails at `l = 0` (`ex28P2_not_mem_thetaCriticalSets_zero`).
-/

public section

namespace Papers.arxiv_2609_21532

/-! ### Computable step-triple helpers -/

private def stepTriple3 {α : Type*} (π : Equiv.Perm (Fin 3)) (f : Fin 3 → Equiv.Perm α)
    (e : Fin 3 → α) : Fin 3 → α :=
  fun i ↦ f (π i) (e (π i))

private lemma ofPair_smul_eq_stepTriple3 {α : Type*} (π : Equiv.Perm (Fin 3))
    (f : Fin 3 → Equiv.Perm α) (e : Fin 3 → α) :
    Paratopism.ofPair π f • e = stepTriple3 π f e := by
  ext i; exact Paratopism.ofPair_smul_triple_apply π f e i

private lemma ofPair_pow_smul_eq_iterate3 {α : Type*} (π : Equiv.Perm (Fin 3))
    (f : Fin 3 → Equiv.Perm α) (k : ℕ) (e : Fin 3 → α) :
    (Paratopism.ofPair π f ^ k) • e = (stepTriple3 π f)^[k] e := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_smul, ih, ofPair_smul_eq_stepTriple3, Function.iterate_succ_apply']

private lemma ofPair_pow_eq_one_of_stepTriple3 {α : Type*} (π : Equiv.Perm (Fin 3))
    (f : Fin 3 → Equiv.Perm α) (k : ℕ) (hπ : ∀ i : Fin 3, (π ^ k) i = i)
    (hf : ∀ (a : α) (i : Fin 3), ((stepTriple3 π f)^[k] ![a, a, a]) i = a) :
    Paratopism.ofPair π f ^ k = 1 := by
  have hcoord : (Paratopism.ofPair π f ^ k).coordPerm = 1 := by
    rw [Paratopism.coordPerm_pow, Paratopism.coordPerm_ofPair]
    exact Equiv.ext hπ
  apply Paratopism.ext_pair
  · simp [hcoord]
  · refine funext fun i ↦ Equiv.ext fun a ↦ ?_
    simp only [Paratopism.compPerm_one, Pi.one_apply, Equiv.Perm.coe_one, id_eq]
    have hsmul := hf a i
    rw [← ofPair_pow_smul_eq_iterate3, Paratopism.smul_triple_apply, hcoord] at hsmul
    have hvec : (![a, a, a] : Fin 3 → α) i = a := by
      rcases i with ⟨v, hv⟩; match v with | 0 | 1 | 2 => rfl | _ + 3 => omega
    simpa [hvec] using hsmul

private lemma mem_fixedLatinSquares_iff_forall_step {α : Type*} [Finite α]
    (π : Equiv.Perm (Fin 3)) (f : Fin 3 → Equiv.Perm α) (L : LatinSquare α) :
    L ∈ fixedLatinSquares (Paratopism.ofPair π f) ↔
      ∀ r c : α,
        L (stepTriple3 π f ![r, c, L r c] 0) (stepTriple3 π f ![r, c, L r c] 1) =
          stepTriple3 π f ![r, c, L r c] 2 := by
  rw [mem_fixedLatinSquares_iff, mem_autoparatopismGroup_iff_tripleSet]
  constructor
  · intro h r c
    have hm : Paratopism.ofPair π f • ![r, c, L r c] ∈
        (Paratopism.ofPair π f • ·) '' L.tripleSet :=
      ⟨![r, c, L r c], LatinSquare.mem_tripleSet_iff.mpr rfl, rfl⟩
    rw [h, LatinSquare.mem_tripleSet_iff, ofPair_smul_eq_stepTriple3] at hm
    exact hm
  · intro h
    refine Set.eq_of_subset_of_ncard_le ?_
      (by rw [Set.ncard_image_of_injective _ (MulAction.injective _)]) (Set.toFinite _)
    rintro _ ⟨e, he, rfl⟩
    have he' : e = ![e 0, e 1, L (e 0) (e 1)] :=
      finThree_ext rfl rfl (LatinSquare.mem_tripleSet_iff.mp he).symm
    dsimp only
    rw [he', LatinSquare.mem_tripleSet_iff, ofPair_smul_eq_stepTriple3]
    exact h (e 0) (e 1)

/-! ### Example 2.8 (lines 208--270) -/

/-- The order-`6` paratopism $\Theta = ((0\,1); (1, (0\,1\,2), (0\,1))) \in S_3 \wr S_3$. -/
def ex28Theta : Paratopism (Fin 3) :=
  Paratopism.ofPair (Equiv.swap 0 1) ![1, cycle012, Equiv.swap 0 1]

lemma ex28Theta_def :
    ex28Theta = Paratopism.ofPair (Equiv.swap 0 1) ![1, cycle012, Equiv.swap 0 1] := by
  rfl

/-- The order-`3` Latin square `![![0, 2, 1], ![1, 0, 2], ![2, 1, 0]]` on `Fin 3`. -/
def ex28Square : LatinSquare (Fin 3) := fin3Square 2

lemma ex28Square_def : ex28Square = fin3Square 2 := by
  rfl

@[simp]
lemma ex28Square_apply (r c : Fin 3) :
    ex28Square r c = (![![0, 2, 1], ![1, 0, 2], ![2, 1, 0]] : Fin 3 → Fin 3 → Fin 3) r c := by
  rw [ex28Square_def, fin3Square_apply]; rfl

/-- Alternative order-`3` Latin square `![![1, 2, 0], ![0, 1, 2], ![2, 0, 1]]` fixed by
`ex28Theta ^ k` for odd `k`. -/
def ex28AltSquare : LatinSquare (Fin 3) := fin3Square 6

lemma ex28AltSquare_def : ex28AltSquare = fin3Square 6 := by
  rfl

@[simp]
lemma ex28AltSquare_apply (r c : Fin 3) :
    ex28AltSquare r c =
      (![![1, 2, 0], ![0, 1, 2], ![2, 0, 1]] : Fin 3 → Fin 3 → Fin 3) r c := by
  rw [ex28AltSquare_def, fin3Square_apply]; rfl

private lemma orderOf_ex28Theta_aux :
    ex28Theta ^ 6 = 1 ∧ ex28Theta ^ 2 ≠ 1 ∧ ex28Theta ^ 3 ≠ 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [ex28Theta_def]
    refine ofPair_pow_eq_one_of_stepTriple3 _ _ 6 (by decide) ?_
    rw [cycle012_def]; decide
  · intro h
    have h0 : ((ex28Theta ^ 2) • (![0, 0, 0] : Fin 3 → Fin 3)) 0 = 0 := by simp [h]
    rw [ex28Theta_def, ofPair_pow_smul_eq_iterate3, cycle012_def] at h0
    revert h0; decide
  · intro h
    have h0 : ((ex28Theta ^ 3) • (![0, 0, 0] : Fin 3 → Fin 3)) 0 = 0 := by simp [h]
    rw [ex28Theta_def, ofPair_pow_smul_eq_iterate3, cycle012_def] at h0
    revert h0; decide

/-- `ex28Theta` has order `6`. -/
theorem orderOf_ex28Theta : orderOf ex28Theta = 6 := by
  have ⟨h6, h2, h3⟩ := orderOf_ex28Theta_aux
  have hdvd : orderOf ex28Theta ∣ 6 := orderOf_dvd_iff_pow_eq_one.mpr h6
  have hn2 : ¬ (orderOf ex28Theta ∣ 2) := mt orderOf_dvd_iff_pow_eq_one.mp h2
  have hn3 : ¬ (orderOf ex28Theta ∣ 3) := mt orderOf_dvd_iff_pow_eq_one.mp h3
  have hle : orderOf ex28Theta ≤ 6 := Nat.le_of_dvd (by omega) hdvd
  match hk : orderOf ex28Theta with
  | 0 => simp [hk] at hdvd
  | 1 | 2 => exfalso; rw [hk] at hn2; revert hn2; decide
  | 3 => exfalso; rw [hk] at hn3; revert hn3; decide
  | 4 | 5 => exfalso; rw [hk] at hdvd; revert hdvd; decide
  | 6 => rfl
  | _ + 7 => omega

private lemma ex28Theta_pow_eq_ofPair (π : Equiv.Perm (Fin 3)) (f : Fin 3 → Equiv.Perm (Fin 3))
    (k : ℕ) (hπ : ∀ i : Fin 3, (Equiv.swap (0 : Fin 3) 1 ^ k) i = π i)
    (hf : ∀ (i : Fin 3) (a : Fin 3),
      ((stepTriple3 (Equiv.swap 0 1) ![1, cycle012, Equiv.swap 0 1])^[k] ![a, a, a]) i =
        stepTriple3 π f ![a, a, a] i) :
    ex28Theta ^ k = Paratopism.ofPair π f := by
  have hcoord : (ex28Theta ^ k).coordPerm = π := by
    rw [ex28Theta_def, Paratopism.coordPerm_pow, Paratopism.coordPerm_ofPair]
    exact Equiv.ext hπ
  apply Paratopism.ext_pair
  · simp [hcoord]
  · refine funext fun i ↦ Equiv.ext fun a ↦ ?_
    rw [Paratopism.compPerm_ofPair]
    obtain ⟨j, rfl⟩ : ∃ j : Fin 3, π j = i := ⟨π.symm i, π.apply_symm_apply i⟩
    have hsmul_j := hf j a
    rw [← ofPair_pow_smul_eq_iterate3, ← ex28Theta_def, Paratopism.smul_triple_apply, hcoord]
      at hsmul_j
    have hvec_j : (![a, a, a] : Fin 3 → Fin 3) (π j) = a := by
      rcases π j with ⟨v, hv⟩; match v with | 0 | 1 | 2 => rfl | _ + 3 => omega
    simpa [stepTriple3, hvec_j] using hsmul_j

/-- Explicit form of `ex28Theta ^ 2`. -/
theorem ex28Theta_pow_two : ex28Theta ^ 2 = Paratopism.ofPair 1 ![cycle012, cycle012, 1] := by
  refine ex28Theta_pow_eq_ofPair _ _ 2 (by decide) ?_
  rw [cycle012_def]; decide

/-- Explicit form of `ex28Theta ^ 3`. -/
theorem ex28Theta_pow_three :
    ex28Theta ^ 3 = Paratopism.ofPair (Equiv.swap 0 1) ![cycle012, cycle012⁻¹, Equiv.swap 0 1] := by
  refine ex28Theta_pow_eq_ofPair _ _ 3 (by decide) ?_
  rw [cycle012_def]; decide

/-- Explicit form of `ex28Theta ^ 4`. -/
theorem ex28Theta_pow_four :
    ex28Theta ^ 4 = Paratopism.ofPair 1 ![cycle012⁻¹, cycle012⁻¹, 1] := by
  refine ex28Theta_pow_eq_ofPair _ _ 4 (by decide) ?_
  rw [cycle012_def]; decide

/-- Explicit form of `ex28Theta ^ 5`. -/
theorem ex28Theta_pow_five :
    ex28Theta ^ 5 = Paratopism.ofPair (Equiv.swap 0 1) ![cycle012⁻¹, 1, Equiv.swap 0 1] := by
  refine ex28Theta_pow_eq_ofPair _ _ 5 (by decide) ?_
  rw [cycle012_def]; decide

/-- `ex28Square` belongs to `fixedLatinSquares (ex28Theta ^ k)` for all `k`. -/
theorem ex28Square_mem_fixedLatinSquares_pow (k : ℕ) :
    ex28Square ∈ fixedLatinSquares (ex28Theta ^ k) := by
  refine fixedLatinSquares_subset_pow ex28Theta k ?_
  rw [ex28Theta_def, mem_fixedLatinSquares_iff_forall_step, cycle012_def]
  simp only [ex28Square_apply]
  decide

/-- `ex28AltSquare` belongs to `fixedLatinSquares ex28Theta`. -/
theorem ex28AltSquare_mem_fixedLatinSquares :
    ex28AltSquare ∈ fixedLatinSquares ex28Theta := by
  rw [ex28Theta_def, mem_fixedLatinSquares_iff_forall_step, cycle012_def]
  simp only [ex28AltSquare_apply]
  decide

private lemma ex28_fixed_odd {k : ℕ} (hk : k = 1 ∨ k = 3 ∨ k = 5) {L' : LatinSquare (Fin 3)} :
    L' ∈ fixedLatinSquares (ex28Theta ^ k) ↔ L' = ex28Square ∨ L' = ex28AltSquare := by
  rcases hk with rfl | rfl | rfl
  · rw [pow_one, ex28Theta_def, mem_fixedLatinSquares_iff_forall_step]
    constructor
    · intro h
      obtain ⟨i, rfl⟩ := latinSquare_fin_three_mem L'
      have hall : ∀ j : Fin 12,
          (∀ r c : Fin 3, fin3Square j
            (stepTriple3 (Equiv.swap 0 1) ![1, cycle012, Equiv.swap 0 1]
              ![r, c, fin3Square j r c] 0)
            (stepTriple3 (Equiv.swap 0 1) ![1, cycle012, Equiv.swap 0 1]
              ![r, c, fin3Square j r c] 1) =
            stepTriple3 (Equiv.swap 0 1) ![1, cycle012, Equiv.swap 0 1]
              ![r, c, fin3Square j r c] 2) → j = 2 ∨ j = 6 := by
        simp only [fin3Square_apply, cycle012_def]; decide
      rcases hall i h with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]
    · rintro (rfl | rfl) <;>
        (simp only [ex28Square_apply, ex28AltSquare_apply, cycle012_def]; decide)
  · rw [ex28Theta_pow_three, mem_fixedLatinSquares_iff_forall_step]
    constructor
    · intro h
      obtain ⟨i, rfl⟩ := latinSquare_fin_three_mem L'
      have hall : ∀ j : Fin 12,
          (∀ r c : Fin 3, fin3Square j
            (stepTriple3 (Equiv.swap 0 1) ![cycle012, cycle012⁻¹, Equiv.swap 0 1]
              ![r, c, fin3Square j r c] 0)
            (stepTriple3 (Equiv.swap 0 1) ![cycle012, cycle012⁻¹, Equiv.swap 0 1]
              ![r, c, fin3Square j r c] 1) =
            stepTriple3 (Equiv.swap 0 1) ![cycle012, cycle012⁻¹, Equiv.swap 0 1]
              ![r, c, fin3Square j r c] 2) → j = 2 ∨ j = 6 := by
        simp only [fin3Square_apply, cycle012_def]; decide
      rcases hall i h with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]
    · rintro (rfl | rfl) <;>
        (simp only [ex28Square_apply, ex28AltSquare_apply, cycle012_def]; decide)
  · rw [ex28Theta_pow_five, mem_fixedLatinSquares_iff_forall_step]
    constructor
    · intro h
      obtain ⟨i, rfl⟩ := latinSquare_fin_three_mem L'
      have hall : ∀ j : Fin 12,
          (∀ r c : Fin 3, fin3Square j
            (stepTriple3 (Equiv.swap 0 1) ![cycle012⁻¹, 1, Equiv.swap 0 1]
              ![r, c, fin3Square j r c] 0)
            (stepTriple3 (Equiv.swap 0 1) ![cycle012⁻¹, 1, Equiv.swap 0 1]
              ![r, c, fin3Square j r c] 1) =
            stepTriple3 (Equiv.swap 0 1) ![cycle012⁻¹, 1, Equiv.swap 0 1]
              ![r, c, fin3Square j r c] 2) → j = 2 ∨ j = 6 := by
        simp only [fin3Square_apply, cycle012_def]; decide
      rcases hall i h with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]
    · rintro (rfl | rfl) <;>
        (simp only [ex28Square_apply, ex28AltSquare_apply, cycle012_def]; decide)

private lemma ex28_fixed_even {l : ℕ} (hl : l = 2 ∨ l = 4) {L' : LatinSquare (Fin 3)} :
    L' ∈ fixedLatinSquares (ex28Theta ^ l) ↔
      L' = fin3Square 1 ∨ L' = fin3Square 2 ∨ L' = fin3Square 5 ∨
        L' = fin3Square 6 ∨ L' = fin3Square 9 ∨ L' = fin3Square 10 := by
  rcases hl with rfl | rfl
  · rw [ex28Theta_pow_two, mem_fixedLatinSquares_iff_forall_step]
    constructor
    · intro h
      obtain ⟨i, rfl⟩ := latinSquare_fin_three_mem L'
      have hall : ∀ j : Fin 12,
          (∀ r c : Fin 3, fin3Square j
            (stepTriple3 1 ![cycle012, cycle012, 1] ![r, c, fin3Square j r c] 0)
            (stepTriple3 1 ![cycle012, cycle012, 1] ![r, c, fin3Square j r c] 1) =
            stepTriple3 1 ![cycle012, cycle012, 1] ![r, c, fin3Square j r c] 2) →
          j = 1 ∨ j = 2 ∨ j = 5 ∨ j = 6 ∨ j = 9 ∨ j = 10 := by
        simp only [fin3Square_apply, cycle012_def]; decide
      rcases hall i h with rfl | rfl | rfl | rfl | rfl | rfl <;> tauto
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;>
        (simp only [fin3Square_apply, cycle012_def]; decide)
  · rw [ex28Theta_pow_four, mem_fixedLatinSquares_iff_forall_step]
    constructor
    · intro h
      obtain ⟨i, rfl⟩ := latinSquare_fin_three_mem L'
      have hall : ∀ j : Fin 12,
          (∀ r c : Fin 3, fin3Square j
            (stepTriple3 1 ![cycle012⁻¹, cycle012⁻¹, 1] ![r, c, fin3Square j r c] 0)
            (stepTriple3 1 ![cycle012⁻¹, cycle012⁻¹, 1] ![r, c, fin3Square j r c] 1) =
            stepTriple3 1 ![cycle012⁻¹, cycle012⁻¹, 1] ![r, c, fin3Square j r c] 2) →
          j = 1 ∨ j = 2 ∨ j = 5 ∨ j = 6 ∨ j = 9 ∨ j = 10 := by
        simp only [fin3Square_apply, cycle012_def]; decide
      rcases hall i h with rfl | rfl | rfl | rfl | rfl | rfl <;> tauto
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;>
        (simp only [fin3Square_apply, cycle012_def]; decide)

private def inOrbit6 (π : Equiv.Perm (Fin 3)) (f : Fin 3 → Equiv.Perm (Fin 3))
    (e x : Fin 3 → Fin 3) : Bool :=
  (List.range 7).any fun k ↦
    let y := (stepTriple3 π f)^[k] e
    decide (y 0 = x 0 ∧ y 1 = x 1 ∧ y 2 = x 2)

private lemma inOrbit6_eq_true_iff {e x : Fin 3 → Fin 3} :
    inOrbit6 (Equiv.swap 0 1) ![1, cycle012, Equiv.swap 0 1] e x = true ↔
      x ∈ entryOrbit ex28Theta e := by
  have hord : orderOf (Paratopism.ofPair (Equiv.swap (0 : Fin 3) 1)
      ![1, cycle012, Equiv.swap 0 1]) = 6 :=
    ex28Theta_def ▸ orderOf_ex28Theta
  simp only [inOrbit6, List.any_eq_true, List.mem_range, decide_eq_true_eq, mem_entryOrbit_iff,
    ex28Theta_def, hord]
  refine ⟨fun ⟨k, hk, h0, h1, h2⟩ ↦
      ⟨k, by omega, by rw [ofPair_pow_smul_eq_iterate3]; exact finThree_ext h0 h1 h2⟩,
    fun ⟨k, hk, hEq⟩ ↦ ?_⟩
  rw [ofPair_pow_smul_eq_iterate3] at hEq
  exact ⟨k, by omega, congrFun hEq 0, congrFun hEq 1, congrFun hEq 2⟩

private lemma entryOrbit_ex28_000_ne_012 :
    entryOrbit ex28Theta ![0, 0, 0] ≠ entryOrbit ex28Theta ![0, 1, 2] := by
  intro hEq
  have hmem : (![0, 1, 2] : Fin 3 → Fin 3) ∈ entryOrbit ex28Theta ![0, 0, 0] :=
    hEq ▸ self_mem_entryOrbit ex28Theta ![0, 1, 2]
  rw [← inOrbit6_eq_true_iff, cycle012_def] at hmem
  revert hmem; decide

/-- Under `ex28Theta`, `ex28Square` partitions into `2` entry orbits (`![0, 0, 0]` and
`![0, 1, 2]`). -/
theorem ncard_entryOrbits_ex28 : (entryOrbits ex28Theta ex28Square).ncard = 2 := by
  have heq : entryOrbits ex28Theta ex28Square =
      {entryOrbit ex28Theta ![0, 0, 0], entryOrbit ex28Theta ![0, 1, 2]} := by
    have hbool : ∀ r c : Fin 3,
        inOrbit6 (Equiv.swap 0 1) ![1, cycle012, Equiv.swap 0 1]
            ![0, 0, 0] ![r, c, ex28Square r c] = true ∨
          inOrbit6 (Equiv.swap 0 1) ![1, cycle012, Equiv.swap 0 1]
            ![0, 1, 2] ![r, c, ex28Square r c] = true := by
      simp only [ex28Square_apply, cycle012_def]; decide
    ext O
    simp only [mem_entryOrbits_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨e, he, rfl⟩
      have he' : e = ![e 0, e 1, ex28Square (e 0) (e 1)] :=
        finThree_ext rfl rfl (LatinSquare.mem_tripleSet_iff.mp he).symm
      rw [he']
      rcases hbool (e 0) (e 1) with h1 | h2
      · exact Or.inl (entryOrbit_eq_of_mem (inOrbit6_eq_true_iff.mp h1))
      · exact Or.inr (entryOrbit_eq_of_mem (inOrbit6_eq_true_iff.mp h2))
    · rintro (rfl | rfl)
      · exact ⟨![0, 0, 0], by rw [LatinSquare.mem_tripleSet_iff, ex28Square_apply]; decide, rfl⟩
      · exact ⟨![0, 1, 2], by rw [LatinSquare.mem_tripleSet_iff, ex28Square_apply]; decide, rfl⟩
  rw [heq, Set.ncard_pair entryOrbit_ex28_000_ne_012]

/-- Partial Latin square $P_1 = \{(0, 0, 0)\}$ (1-indexed $\{(1, 1, 1)\}$) on `Fin 3`. -/
noncomputable def ex28P1 : Fin 3 → Fin 3 → Option (Fin 3) :=
  partialOfTripleSet {![0, 0, 0]}

/-- Partial Latin square $P_2 = \{(0, 0, 0), (0, 1, 2)\}$ (1-indexed $\{(1, 1, 1), (1, 2, 3)\}$)
on `Fin 3`. -/
noncomputable def ex28P2 : Fin 3 → Fin 3 → Option (Fin 3) :=
  partialOfTripleSet {![0, 0, 0], ![0, 1, 2]}

private lemma ex28_isPartialOA_pair :
    IsPartialOrthogonalArray3 ({![0, 0, 0], ![0, 1, 2]} : Set (Fin 3 → Fin 3)) := by
  have hL : IsPartialOrthogonalArray3 ex28Square.tripleSet := by
    rw [← partialTripleSet_some, ← isPartialLatinSquare_iff_isPartialOrthogonalArray3]
    exact ex28Square.isLatinRectangle.isPartialLatinSquare_some
  rw [isPartialOrthogonalArray3_iff] at hL ⊢
  intro i j hij e₁ he₁ e₂ he₂
  have hsub : ({![0, 0, 0], ![0, 1, 2]} : Set (Fin 3 → Fin 3)) ⊆ ex28Square.tripleSet := by
    rintro x (rfl | rfl) <;> (rw [LatinSquare.mem_tripleSet_iff, ex28Square_apply]; decide)
  exact hL i j hij e₁ (hsub he₁) e₂ (hsub he₂)

private lemma ex28_isPartialOA_single :
    IsPartialOrthogonalArray3 ({![0, 0, 0]} : Set (Fin 3 → Fin 3)) := by
  rw [isPartialOrthogonalArray3_iff]
  rintro i j hij e₁ rfl e₂ rfl _ _; rfl

private lemma ex28AltSquare_ne_ex28Square : ex28AltSquare ≠ ex28Square := by
  intro hEq
  have h00 := congrFun (congrFun (congrArg LatinSquare.toFun hEq) 0) 0
  rw [ex28AltSquare_apply, ex28Square_apply] at h00
  revert h00; decide

/-- `ex28P1` belongs to `thetaCriticalSets (ex28Theta ^ k) ex28Square` for $k \in \{1, 3, 5\}$. -/
theorem ex28P1_mem_thetaCriticalSets {k : ℕ} (hk : k = 1 ∨ k = 3 ∨ k = 5) :
    ex28P1 ∈ thetaCriticalSets (ex28Theta ^ k) ex28Square := by
  have hPTS : partialTripleSet ex28P1 = {![0, 0, 0]} :=
    ex28_isPartialOA_single.partialTripleSet_partialOfTripleSet
  rw [mem_thetaCriticalSets_iff, isThetaCriticalSet_iff_eraseCell]
  refine ⟨isUniquelyThetaCompletableTo_iff.mpr ⟨isThetaCompletableTo_iff.mpr
      ⟨ex28_isPartialOA_single.isPartialLatinSquare_partialOfTripleSet,
        ex28Square_mem_fixedLatinSquares_pow k,
        partialExtends_iff_partialTripleSet_subset.mpr (by
          rw [hPTS]; rintro x rfl; rw [LatinSquare.mem_tripleSet_iff, ex28Square_apply]; decide)⟩,
      fun L' hL' hExt' ↦ ?_⟩, fun r c hrc ↦ ?_⟩
  · have h00 : L' 0 0 = 0 :=
      hExt' 0 0 0 (mem_partialTripleSet_iff.mp (hPTS ▸ Set.mem_singleton _))
    rcases (ex28_fixed_odd hk).mp hL' with rfl | rfl
    · rfl
    · rw [ex28AltSquare_apply] at h00; exfalso; revert h00; decide
  · obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hrc
    have hm : ![r, c, s] ∈ ({![0, 0, 0]} : Set (Fin 3 → Fin 3)) := by
      rw [← hPTS, mem_partialTripleSet_iff]; exact hs
    have h0 : r = 0 := congrFun hm 0
    have h1 : c = 0 := congrFun hm 1
    subst h0 h1
    refine ⟨ex28AltSquare, (ex28_fixed_odd hk).mpr (Or.inr rfl), ex28AltSquare_ne_ex28Square, ?_⟩
    intro u v w huv
    rw [LatinSquare.eraseCell_apply] at huv
    split_ifs at huv with huv0
    have huw : ![u, v, w] ∈ ({![0, 0, 0]} : Set (Fin 3 → Fin 3)) := by
      rw [← hPTS, mem_partialTripleSet_iff]; exact huv
    exact absurd ⟨congrFun huw 0, congrFun huw 1⟩ huv0

/-- `ex28P1` does not belong to `thetaCriticalSets (ex28Theta ^ 0) ex28Square`. -/
theorem ex28P1_not_mem_thetaCriticalSets_zero :
    ex28P1 ∉ thetaCriticalSets (ex28Theta ^ 0) ex28Square := by
  intro hP
  have hU := isUniquelyThetaCompletableTo_iff.mp
    (isThetaCriticalSet_iff.mp (mem_thetaCriticalSets_iff.mp hP)).1
  have hExt : PartialExtends ex28P1 (fin3Square 3) := by
    rw [partialExtends_iff_partialTripleSet_subset, ex28P1,
      ex28_isPartialOA_single.partialTripleSet_partialOfTripleSet]
    rintro x rfl
    rw [LatinSquare.mem_tripleSet_iff, fin3Square_apply]; decide
  have hEq := hU.2 (fin3Square 3) (by simp [pow_zero]) hExt
  have h10 := congrFun (congrFun (congrArg LatinSquare.toFun hEq) 1) 0
  rw [fin3Square_apply, ex28Square_apply] at h10
  revert h10; decide

/-- `ex28P2` belongs to `thetaCriticalSets (ex28Theta ^ l) ex28Square` for $l \in \{2, 4\}$. -/
theorem ex28P2_mem_thetaCriticalSets {l : ℕ} (hl : l = 2 ∨ l = 4) :
    ex28P2 ∈ thetaCriticalSets (ex28Theta ^ l) ex28Square := by
  have hPTS : partialTripleSet ex28P2 = {![0, 0, 0], ![0, 1, 2]} :=
    ex28_isPartialOA_pair.partialTripleSet_partialOfTripleSet
  rw [mem_thetaCriticalSets_iff, isThetaCriticalSet_iff_eraseCell]
  refine ⟨isUniquelyThetaCompletableTo_iff.mpr ⟨isThetaCompletableTo_iff.mpr
      ⟨ex28_isPartialOA_pair.isPartialLatinSquare_partialOfTripleSet,
        ex28Square_mem_fixedLatinSquares_pow l,
        partialExtends_iff_partialTripleSet_subset.mpr (by
          rw [hPTS]; rintro x (rfl | rfl) <;>
            (rw [LatinSquare.mem_tripleSet_iff, ex28Square_apply]; decide))⟩,
      fun L' hL' hExt' ↦ ?_⟩, fun r c hrc ↦ ?_⟩
  · have hm00 : ![0, 0, 0] ∈ partialTripleSet ex28P2 := by rw [hPTS]; simp
    have hm01 : ![0, 1, 2] ∈ partialTripleSet ex28P2 := by rw [hPTS]; simp
    have h00 : L' 0 0 = 0 := hExt' 0 0 0 (mem_partialTripleSet_iff.mp hm00)
    have h01 : L' 0 1 = 2 := hExt' 0 1 2 (mem_partialTripleSet_iff.mp hm01)
    rcases (ex28_fixed_even hl).mp hL' with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [fin3Square_apply] at h01; exfalso; revert h01; decide
    · rfl
    · rw [fin3Square_apply] at h00; exfalso; revert h00; decide
    · rw [fin3Square_apply] at h00; exfalso; revert h00; decide
    · rw [fin3Square_apply] at h00; exfalso; revert h00; decide
    · rw [fin3Square_apply] at h00; exfalso; revert h00; decide
  · obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hrc
    have hm : ![r, c, s] ∈ ({![0, 0, 0], ![0, 1, 2]} : Set (Fin 3 → Fin 3)) := by
      rw [← hPTS, mem_partialTripleSet_iff]; exact hs
    rcases hm with hm | hm
    · have h0 : r = 0 := congrFun hm 0
      have h1 : c = 0 := congrFun hm 1
      subst h0 h1
      refine ⟨fin3Square 6, (ex28_fixed_even hl).mpr (by tauto),
        fun hEq ↦ ?_, ?_⟩
      · have h00 := congrFun (congrFun (congrArg LatinSquare.toFun hEq) 0) 0
        rw [fin3Square_apply, ex28Square_apply] at h00
        revert h00; decide
      · intro u v w huv
        rw [LatinSquare.eraseCell_apply] at huv
        split_ifs at huv with huv0
        have huw : ![u, v, w] ∈ ({![0, 0, 0], ![0, 1, 2]} : Set (Fin 3 → Fin 3)) := by
          rw [← hPTS, mem_partialTripleSet_iff]; exact huv
        rcases huw with hA | hB
        · exact absurd ⟨congrFun hA 0, congrFun hA 1⟩ huv0
        · rw [Set.mem_singleton_iff] at hB
          have hu : u = 0 := congrFun hB 0
          have hv : v = 1 := congrFun hB 1
          have hw : w = 2 := congrFun hB 2
          subst hu hv hw
          rw [fin3Square_apply]; decide
    · have h0 : r = 0 := congrFun hm 0
      have h1 : c = 1 := congrFun hm 1
      subst h0 h1
      refine ⟨fin3Square 1, (ex28_fixed_even hl).mpr (by tauto),
        fun hEq ↦ ?_, ?_⟩
      · have h01 := congrFun (congrFun (congrArg LatinSquare.toFun hEq) 0) 1
        rw [fin3Square_apply, ex28Square_apply] at h01
        revert h01; decide
      · intro u v w huv
        rw [LatinSquare.eraseCell_apply] at huv
        split_ifs at huv with huv0
        have huw : ![u, v, w] ∈ ({![0, 0, 0], ![0, 1, 2]} : Set (Fin 3 → Fin 3)) := by
          rw [← hPTS, mem_partialTripleSet_iff]; exact huv
        rcases huw with hA | hB
        · have hu : u = 0 := congrFun hA 0
          have hv : v = 0 := congrFun hA 1
          have hw : w = 0 := congrFun hA 2
          subst hu hv hw
          rw [fin3Square_apply]; decide
        · rw [Set.mem_singleton_iff] at hB
          exact absurd ⟨congrFun hB 0, congrFun hB 1⟩ huv0

/-- `ex28P2` is not uniquely `ex28Theta ^ 0`-completable to `ex28Square` because `fin3Square 3`
also extends `ex28P2`. -/
theorem ex28P2_not_mem_thetaCriticalSets_zero :
    ex28P2 ∉ thetaCriticalSets (ex28Theta ^ 0) ex28Square := by
  intro hP
  have hU := isUniquelyThetaCompletableTo_iff.mp
    (isThetaCriticalSet_iff.mp (mem_thetaCriticalSets_iff.mp hP)).1
  have hExt : PartialExtends ex28P2 (fin3Square 3) := by
    rw [partialExtends_iff_partialTripleSet_subset, ex28P2,
      ex28_isPartialOA_pair.partialTripleSet_partialOfTripleSet]
    rintro x (rfl | rfl) <;> (rw [LatinSquare.mem_tripleSet_iff, fin3Square_apply]; decide)
  have hEq := hU.2 (fin3Square 3) (by simp [pow_zero]) hExt
  have h10 := congrFun (congrFun (congrArg LatinSquare.toFun hEq) 1) 0
  rw [fin3Square_apply, ex28Square_apply] at h10
  revert h10; decide

/-- `ex28P2` does not belong to `thetaCriticalSets (ex28Theta ^ k) ex28Square` for
$k \in \{1, 3, 5\}$. -/
theorem ex28P2_not_mem_thetaCriticalSets_odd {k : ℕ} (hk : k = 1 ∨ k = 3 ∨ k = 5) :
    ex28P2 ∉ thetaCriticalSets (ex28Theta ^ k) ex28Square := by
  intro hP
  have hMin := (isThetaCriticalSet_iff.mp (mem_thetaCriticalSets_iff.mp hP)).2
  have hRef : PartialRefines ex28P1 ex28P2 := by
    rw [partialRefines_iff_partialTripleSet_subset, ex28P1, ex28P2,
      ex28_isPartialOA_single.partialTripleSet_partialOfTripleSet,
      ex28_isPartialOA_pair.partialTripleSet_partialOfTripleSet]
    rintro x rfl; exact Or.inl rfl
  have hNe : ex28P1 ≠ ex28P2 := fun hEq ↦ by
    have h01 := congrFun (congrFun hEq 0) 1
    have h1 : ex28P1 0 1 = none := by
      cases h : ex28P1 0 1 with
      | none => rfl
      | some s =>
        have hm : ![0, 1, s] ∈ partialTripleSet ex28P1 := mem_partialTripleSet_iff.mpr h
        rw [ex28P1, ex28_isPartialOA_single.partialTripleSet_partialOfTripleSet,
          Set.mem_singleton_iff] at hm
        have h10 : (1 : Fin 3) = 0 := congrFun hm 1
        exact absurd h10 (by decide)
    have h2 : ex28P2 0 1 = some 2 := by
      have hm : ![0, 1, 2] ∈ partialTripleSet ex28P2 := by
        rw [ex28P2, ex28_isPartialOA_pair.partialTripleSet_partialOfTripleSet]; simp
      exact mem_partialTripleSet_iff.mp hm
    rw [h1, h2] at h01
    cases h01
  exact hMin ex28P1 hRef hNe (isUniquelyThetaCompletable_iff.mpr
    ⟨ex28Square, (isThetaCriticalSet_iff.mp
      (mem_thetaCriticalSets_iff.mp (ex28P1_mem_thetaCriticalSets hk))).1⟩)

/-- No subset of `entryOrbit ex28Theta ![0, 1, 2]` is `ex28Theta`-critical for `ex28Square`,
because `ex28AltSquare` agrees with `ex28Square` on all of `entryOrbit ex28Theta ![0, 1, 2]`. -/
theorem not_mem_thetaCriticalSets_of_subset_orbit_012 {P : Fin 3 → Fin 3 → Option (Fin 3)}
    (hsub : partialTripleSet P ⊆ entryOrbit ex28Theta ![0, 1, 2]) :
    P ∉ thetaCriticalSets ex28Theta ex28Square := by
  intro hP
  have hU := isUniquelyThetaCompletableTo_iff.mp
    (isThetaCriticalSet_iff.mp (mem_thetaCriticalSets_iff.mp hP)).1
  have hExt : PartialExtends P ex28AltSquare := by
    rw [partialExtends_iff_partialTripleSet_subset]
    intro e he
    have horb : e ∈ entryOrbit ex28Theta ![0, 1, 2] := hsub he
    rw [← inOrbit6_eq_true_iff] at horb
    have hall : ∀ x : Fin 3 → Fin 3,
        inOrbit6 (Equiv.swap 0 1) ![1, cycle012, Equiv.swap 0 1] ![0, 1, 2] x = true →
          ex28AltSquare (x 0) (x 1) = x 2 := by
      simp only [ex28AltSquare_apply, cycle012_def]; decide
    exact LatinSquare.mem_tripleSet_iff.mpr (hall e horb)
  exact ex28AltSquare_ne_ex28Square
    (hU.2 ex28AltSquare ex28AltSquare_mem_fixedLatinSquares hExt)

/-- $\mathrm{scs}_{\Theta^k}(\mathrm{ex28Square}) = 1$ for $k \in \{1, 3, 5\}$. -/
theorem scsTheta_ex28_odd {k : ℕ} (hk : k = 1 ∨ k = 3 ∨ k = 5) :
    scsTheta (ex28Theta ^ k) ex28Square = 1 := by
  have hP1 := ex28P1_mem_thetaCriticalSets hk
  have hcnt1 : LatinSquare.filledCellCount ex28P1 = 1 := by
    rw [filledCellCount_eq_ncard_partialTripleSet, ex28P1,
      ex28_isPartialOA_single.partialTripleSet_partialOfTripleSet, Set.ncard_singleton]
  have hle : scsTheta (ex28Theta ^ k) ex28Square ≤ 1 :=
    (scsTheta_le_filledCellCount hP1).trans_eq hcnt1
  have hge : 1 ≤ scsTheta (ex28Theta ^ k) ex28Square := by
    obtain ⟨P, hP, hcnt⟩ := exists_mem_thetaCriticalSets_filledCellCount_eq_scsTheta
      (ex28Square_mem_fixedLatinSquares_pow k)
    rw [← hcnt, LatinSquare.filledCellCount_def]
    by_contra hlt
    have hempty : LatinSquare.filledCells P = ∅ := Finset.card_eq_zero.mp (by omega)
    have hExt : PartialExtends P ex28AltSquare := fun r c s hs ↦ by
      have hm : (r, c) ∈ LatinSquare.filledCells P :=
        LatinSquare.mem_filledCells_iff.mpr (by simp [hs])
      rw [hempty] at hm; cases hm
    have hU := isUniquelyThetaCompletableTo_iff.mp
      (isThetaCriticalSet_iff.mp (mem_thetaCriticalSets_iff.mp hP)).1
    exact ex28AltSquare_ne_ex28Square
      (hU.2 ex28AltSquare ((ex28_fixed_odd hk).mpr (Or.inr rfl)) hExt)
  omega

/-- $\mathrm{lcs}_{\Theta^k}(\mathrm{ex28Square}) = 1$ for $k \in \{1, 3, 5\}$. -/
theorem lcsTheta_ex28_odd {k : ℕ} (hk : k = 1 ∨ k = 3 ∨ k = 5) :
    lcsTheta (ex28Theta ^ k) ex28Square = 1 := by
  have hle : lcsTheta (ex28Theta ^ k) ex28Square ≤ 1 := by
    obtain ⟨P, hP, hcnt⟩ := exists_mem_thetaCriticalSets_filledCellCount_eq_lcsTheta
      (ex28Square_mem_fixedLatinSquares_pow k)
    rw [← hcnt]
    by_contra hgt
    have hcard : 1 < (LatinSquare.filledCells P).card := by
      rw [← LatinSquare.filledCellCount_def]; omega
    obtain ⟨⟨r₁, c₁⟩, h1, ⟨r₂, c₂⟩, h2, hne⟩ := Finset.one_lt_card.mp hcard
    have hU := isUniquelyThetaCompletableTo_iff.mp
      (isThetaCriticalSet_iff.mp (mem_thetaCriticalSets_iff.mp hP)).1
    have hExtL : PartialExtends P ex28Square :=
      (isThetaCompletableTo_iff.mp hU.1).2.2
    have hdif : ∃ p ∈ LatinSquare.filledCells P,
        ex28AltSquare p.1 p.2 ≠ ex28Square p.1 p.2 := by
      by_contra hall
      push Not at hall
      have hExtA : PartialExtends P ex28AltSquare := fun r c s hs ↦ by
        have hm : (r, c) ∈ LatinSquare.filledCells P :=
          LatinSquare.mem_filledCells_iff.mpr (by simp [hs])
        rw [hall (r, c) hm, hExtL r c s hs]
      exact ex28AltSquare_ne_ex28Square
        (hU.2 ex28AltSquare ((ex28_fixed_odd hk).mpr (Or.inr rfl)) hExtA)
    obtain ⟨⟨r₀, c₀⟩, hmem₀, hdiff₀⟩ := hdif
    let Q : Fin 3 → Fin 3 → Option (Fin 3) :=
      fun r c ↦ if r = r₀ ∧ c = c₀ then some (ex28Square r₀ c₀) else none
    have hRef : PartialRefines Q P := fun r c s hs ↦ by
      dsimp only [Q] at hs
      split_ifs at hs with hrc
      · rcases hrc with ⟨rfl, rfl⟩
        obtain ⟨s', hs'⟩ := Option.isSome_iff_exists.mp (LatinSquare.mem_filledCells_iff.mp hmem₀)
        have hs_eq : ex28Square r c = s := Option.some.inj hs
        rw [← hs_eq, hExtL (r, c).1 (r, c).2 s' hs']
        exact hs'
    have hQne : Q ≠ P := fun hEq ↦ by
      have hp_mem : ∃ p ∈ LatinSquare.filledCells P, p ≠ (r₀, c₀) := by
        by_cases h1eq : (r₁, c₁) = (r₀, c₀)
        · exact ⟨(r₂, c₂), h2, fun h2eq ↦ hne (h1eq.trans h2eq.symm)⟩
        · exact ⟨(r₁, c₁), h1, h1eq⟩
      obtain ⟨⟨r', c'⟩, hm', hne'⟩ := hp_mem
      obtain ⟨s', hs'⟩ := Option.isSome_iff_exists.mp (LatinSquare.mem_filledCells_iff.mp hm')
      have hQnone : Q r' c' = none := by
        dsimp only [Q]
        exact ite_eq_right_iff.mpr fun h ↦ absurd (Prod.ext h.1 h.2) hne'
      rw [hEq, hs'] at hQnone
      cases hQnone
    have hQU : IsUniquelyThetaCompletable (ex28Theta ^ k) Q := by
      refine isUniquelyThetaCompletable_iff.mpr
        ⟨ex28Square, isUniquelyThetaCompletableTo_iff.mpr ⟨isThetaCompletableTo_iff.mpr
          ⟨?_, ex28Square_mem_fixedLatinSquares_pow k, ?_⟩, fun L' hL' hExt' ↦ ?_⟩⟩
      · rw [isPartialLatinSquare_iff]
        refine ⟨fun r a b s ha hb ↦ ?_, fun c a b s ha hb ↦ ?_⟩
        · dsimp only [Q] at ha hb
          split_ifs at ha hb with ha' hb'
          exact ha'.2.trans hb'.2.symm
        · dsimp only [Q] at ha hb
          split_ifs at ha hb with ha' hb'
          exact ha'.1.trans hb'.1.symm
      · intro r c s hs
        dsimp only [Q] at hs
        split_ifs at hs with hrc
        rcases hrc with ⟨rfl, rfl⟩
        exact Option.some.inj hs
      · rcases (ex28_fixed_odd hk).mp hL' with rfl | rfl
        · rfl
        · exact absurd (hExt' r₀ c₀ (ex28Square r₀ c₀) (by simp [Q])) hdiff₀
    exact (isThetaCriticalSet_iff.mp (mem_thetaCriticalSets_iff.mp hP)).2 Q hRef hQne hQU
  exact le_antisymm hle ((scsTheta_ex28_odd hk) ▸
    scsTheta_le_lcsTheta (ex28Square_mem_fixedLatinSquares_pow k))

/-- $\mathrm{scs}_{\Theta^l}(\mathrm{ex28Square}) = 2$ for $l \in \{2, 4\}$. -/
theorem scsTheta_ex28_even {l : ℕ} (hl : l = 2 ∨ l = 4) :
    scsTheta (ex28Theta ^ l) ex28Square = 2 := by
  have hle : scsTheta (ex28Theta ^ l) ex28Square ≤ 2 := by
    have hcnt : LatinSquare.filledCellCount ex28P2 = 2 := by
      rw [filledCellCount_eq_ncard_partialTripleSet, ex28P2,
        ex28_isPartialOA_pair.partialTripleSet_partialOfTripleSet,
        Set.ncard_pair (fun h ↦ absurd (congrFun h 1) (by decide))]
    exact (scsTheta_le_filledCellCount (ex28P2_mem_thetaCriticalSets hl)).trans_eq hcnt
  have hge : 2 ≤ scsTheta (ex28Theta ^ l) ex28Square := by
    obtain ⟨P, hP, hcnt⟩ := exists_mem_thetaCriticalSets_filledCellCount_eq_scsTheta
      (ex28Square_mem_fixedLatinSquares_pow l)
    rw [← hcnt]
    by_contra hlt
    have hcard : (LatinSquare.filledCells P).card ≤ 1 := by
      rw [← LatinSquare.filledCellCount_def]; omega
    have hU := isUniquelyThetaCompletableTo_iff.mp
      (isThetaCriticalSet_iff.mp (mem_thetaCriticalSets_iff.mp hP)).1
    have hExtL : PartialExtends P ex28Square := (isThetaCompletableTo_iff.mp hU.1).2.2
    have hex_alt : ∃ j : Fin 12,
        (j = 1 ∨ j = 5 ∨ j = 6 ∨ j = 9 ∨ j = 10) ∧
        PartialExtends P (fin3Square j) := by
      rcases (LatinSquare.filledCells P).eq_empty_or_nonempty with hempty | ⟨⟨r₀, c₀⟩, hmem⟩
      · refine ⟨1, Or.inl rfl, fun r c s hs ↦ ?_⟩
        have hm : (r, c) ∈ LatinSquare.filledCells P :=
          LatinSquare.mem_filledCells_iff.mpr (by simp [hs])
        rw [hempty] at hm; cases hm
      · have halt_cell : ∀ r c : Fin 3,
            ∃ j : Fin 12, (j = 1 ∨ j = 5 ∨ j = 6 ∨ j = 9 ∨ j = 10) ∧
              fin3Square j r c = ex28Square r c := by
          simp only [fin3Square_apply, ex28Square_apply]; decide
        obtain ⟨j, hj, hjeq⟩ := halt_cell r₀ c₀
        refine ⟨j, hj, fun r c s hs ↦ ?_⟩
        have hm : (r, c) ∈ LatinSquare.filledCells P :=
          LatinSquare.mem_filledCells_iff.mpr (by simp [hs])
        have hrc : (r, c) = (r₀, c₀) := Finset.card_le_one.mp hcard (r, c) hm (r₀, c₀) hmem
        rcases Prod.mk.inj hrc with ⟨rfl, rfl⟩
        rw [hjeq, hExtL r c s hs]
    obtain ⟨j, hj, hExtJ⟩ := hex_alt
    have hJfixed : fin3Square j ∈ fixedLatinSquares (ex28Theta ^ l) :=
      (ex28_fixed_even hl).mpr (by rcases hj with rfl | rfl | rfl | rfl | rfl <;> tauto)
    have hJne : fin3Square j ≠ ex28Square := by
      have hdiff : ∃ r c : Fin 3, fin3Square j r c ≠ ex28Square r c := by
        rcases hj with rfl | rfl | rfl | rfl | rfl <;>
          (simp only [fin3Square_apply, ex28Square_apply]; decide)
      obtain ⟨r, c, hrc⟩ := hdiff
      exact fun hEq ↦ hrc (congrFun (congrFun (congrArg LatinSquare.toFun hEq) r) c)
    exact hJne (hU.2 (fin3Square j) hJfixed hExtJ)
  omega

/-- $\mathrm{lcs}_{\Theta^l}(\mathrm{ex28Square}) = 2$ for $l \in \{2, 4\}$. -/
theorem lcsTheta_ex28_even {l : ℕ} (hl : l = 2 ∨ l = 4) :
    lcsTheta (ex28Theta ^ l) ex28Square = 2 := by
  have hle : lcsTheta (ex28Theta ^ l) ex28Square ≤ 2 := by
    obtain ⟨P, hP, hcnt⟩ := exists_mem_thetaCriticalSets_filledCellCount_eq_lcsTheta
      (ex28Square_mem_fixedLatinSquares_pow l)
    rw [← hcnt]
    by_contra hgt
    have hcard : 2 < (LatinSquare.filledCells P).card := by
      rw [← LatinSquare.filledCellCount_def]; omega
    obtain ⟨p₁, hp₁, p₂, hp₂, hp12⟩ := Finset.one_lt_card.mp (Nat.lt_trans Nat.one_lt_two hcard)
    have hU := isUniquelyThetaCompletableTo_iff.mp
      (isThetaCriticalSet_iff.mp (mem_thetaCriticalSets_iff.mp hP)).1
    have hExtL : PartialExtends P ex28Square := (isThetaCompletableTo_iff.mp hU.1).2.2
    let Q : Fin 3 → Fin 3 → Option (Fin 3) := fun r c ↦
      if (r, c) = p₁ ∨ (r, c) = p₂ then some (ex28Square r c) else none
    have hRef : PartialRefines Q P := fun r c s hs ↦ by
      dsimp only [Q] at hs
      split_ifs at hs with hrc
      · have hm : (r, c) ∈ LatinSquare.filledCells P := by
          rcases hrc with rfl | rfl <;> assumption
        obtain ⟨s', hs'⟩ := Option.isSome_iff_exists.mp (LatinSquare.mem_filledCells_iff.mp hm)
        have hs_eq : ex28Square r c = s := Option.some.inj hs
        rw [← hs_eq, hExtL (r, c).1 (r, c).2 s' hs']
        exact hs'
    have hQne : Q ≠ P := fun hEq ↦ by
      have hex : ∃ p₃ ∈ LatinSquare.filledCells P, p₃ ≠ p₁ ∧ p₃ ≠ p₂ := by
        by_contra hno
        push Not at hno
        have hsub : LatinSquare.filledCells P ⊆ {p₁, p₂} := fun x hx ↦ by
          by_cases h1 : x = p₁
          · simp [h1]
          · simp [hno x hx h1]
        have := (Finset.card_le_card hsub).trans Finset.card_le_two
        omega
      obtain ⟨p₃, hp₃, h31, h32⟩ := hex
      obtain ⟨s', hs'⟩ := Option.isSome_iff_exists.mp (LatinSquare.mem_filledCells_iff.mp hp₃)
      have hQnone : Q p₃.1 p₃.2 = none := by
        dsimp only [Q]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_or.mpr ⟨h31, h32⟩)
      rw [hEq, hs'] at hQnone
      cases hQnone
    have he1 : ![p₁.1, p₁.2, ex28Square p₁.1 p₁.2] ∈ partialTripleSet P := by
      obtain ⟨s₁, hs₁⟩ := Option.isSome_iff_exists.mp (LatinSquare.mem_filledCells_iff.mp hp₁)
      exact mem_partialTripleSet_iff.mpr
        (hs₁.trans (congrArg some (hExtL p₁.1 p₁.2 s₁ hs₁).symm))
    have he2 : ![p₂.1, p₂.2, ex28Square p₂.1 p₂.2] ∈ partialTripleSet P := by
      obtain ⟨s₂, hs₂⟩ := Option.isSome_iff_exists.mp (LatinSquare.mem_filledCells_iff.mp hp₂)
      exact mem_partialTripleSet_iff.mpr
        (hs₂.trans (congrArg some (hExtL p₂.1 p₂.2 s₂ hs₂).symm))
    have horb_ne : entryOrbit (ex28Theta ^ l) ![p₁.1, p₁.2, ex28Square p₁.1 p₁.2] ≠
        entryOrbit (ex28Theta ^ l) ![p₂.1, p₂.2, ex28Square p₂.1 p₂.2] := by
      intro hOrb
      have heq := injOn_entryOrbit_of_mem_thetaCriticalSets hP he1 he2 hOrb
      exact hp12 (Prod.ext (congrFun heq 0) (congrFun heq 1))
    have huniq_pair : ∀ (a b : Fin 3 × Fin 3),
        entryOrbit (ex28Theta ^ l) ![a.1, a.2, ex28Square a.1 a.2] ≠
          entryOrbit (ex28Theta ^ l) ![b.1, b.2, ex28Square b.1 b.2] →
        ∀ j : Fin 12,
          (j = 1 ∨ j = 5 ∨ j = 6 ∨ j = 9 ∨ j = 10) →
          fin3Square j a.1 a.2 ≠ ex28Square a.1 a.2 ∨
            fin3Square j b.1 b.2 ≠ ex28Square b.1 b.2 := by
      intro a b hab j hj
      have hn : ex28Square a.1 a.2 ≠ ex28Square b.1 b.2 := by
        intro hEqVal
        apply hab
        have hconst : ∀ x y : Fin 3 × Fin 3, ex28Square x.1 x.2 = ex28Square y.1 y.2 →
            inOrbit6 1 ![cycle012, cycle012, 1]
              ![x.1, x.2, ex28Square x.1 x.2] ![y.1, y.2, ex28Square y.1 y.2] = true := by
          simp only [ex28Square_apply, cycle012_def]; decide
        have hbool := hconst a b hEqVal
        have hmem_l : ![b.1, b.2, ex28Square b.1 b.2] ∈
            entryOrbit (ex28Theta ^ l) ![a.1, a.2, ex28Square a.1 a.2] := by
          simp only [inOrbit6, List.any_eq_true, List.mem_range, decide_eq_true_eq] at hbool
          obtain ⟨m, _, h0, h1, h2⟩ := hbool
          have hm_pow : (ex28Theta ^ 2) ^ m • ![a.1, a.2, ex28Square a.1 a.2] =
              ![b.1, b.2, ex28Square b.1 b.2] := by
            rw [ex28Theta_pow_two, ofPair_pow_smul_eq_iterate3]
            exact finThree_ext h0 h1 h2
          rcases hl with rfl | rfl
          · exact mem_entryOrbit_iff_exists_nat.mpr ⟨m, hm_pow⟩
          · refine mem_entryOrbit_iff_exists_nat.mpr ⟨2 * m, ?_⟩
            rw [← pow_mul, show 4 * (2 * m) = 6 * m + 2 * m by omega, pow_add, pow_mul,
              orderOf_ex28Theta_aux.1, one_pow, one_mul, pow_mul]
            exact hm_pow
        exact (entryOrbit_eq_of_mem hmem_l).symm
      have hfin : ∀ (u v : Fin 3 × Fin 3), ex28Square u.1 u.2 ≠ ex28Square v.1 v.2 →
          ∀ i : Fin 12, (i = 1 ∨ i = 5 ∨ i = 6 ∨ i = 9 ∨ i = 10) →
            fin3Square i u.1 u.2 ≠ ex28Square u.1 u.2 ∨
              fin3Square i v.1 v.2 ≠ ex28Square v.1 v.2 := by
        simp only [fin3Square_apply, ex28Square_apply]; decide
      exact hfin a b hn j hj
    have hQU : IsUniquelyThetaCompletable (ex28Theta ^ l) Q := by
      refine isUniquelyThetaCompletable_iff.mpr
        ⟨ex28Square, isUniquelyThetaCompletableTo_iff.mpr ⟨isThetaCompletableTo_iff.mpr
          ⟨?_, ex28Square_mem_fixedLatinSquares_pow l, ?_⟩, fun L' hL' hExt' ↦ ?_⟩⟩
      · rw [isPartialLatinSquare_iff]
        refine ⟨fun r a b s ha hb ↦ ?_, fun c a b s ha hb ↦ ?_⟩
        · dsimp only [Q] at ha hb
          split_ifs at ha hb with ha' hb'
          · exact ex28Square.row_injective r ((Option.some.inj ha).trans (Option.some.inj hb).symm)
        · dsimp only [Q] at ha hb
          split_ifs at ha hb with ha' hb'
          · exact ex28Square.col_injective c ((Option.some.inj ha).trans (Option.some.inj hb).symm)
      · intro r c s hs
        dsimp only [Q] at hs
        split_ifs at hs
        exact Option.some.inj hs
      · rcases (ex28_fixed_even hl).mp hL' with rfl | rfl | rfl | rfl | rfl | rfl
        · rcases huniq_pair p₁ p₂ horb_ne 1 (Or.inl rfl) with h1 | h2
          · exact absurd (hExt' p₁.1 p₁.2 (ex28Square p₁.1 p₁.2) (by simp [Q])) h1
          · exact absurd (hExt' p₂.1 p₂.2 (ex28Square p₂.1 p₂.2) (by simp [Q])) h2
        · rfl
        · rcases huniq_pair p₁ p₂ horb_ne 5 (by tauto) with h1 | h2
          · exact absurd (hExt' p₁.1 p₁.2 (ex28Square p₁.1 p₁.2) (by simp [Q])) h1
          · exact absurd (hExt' p₂.1 p₂.2 (ex28Square p₂.1 p₂.2) (by simp [Q])) h2
        · rcases huniq_pair p₁ p₂ horb_ne 6 (by tauto) with h1 | h2
          · exact absurd (hExt' p₁.1 p₁.2 (ex28Square p₁.1 p₁.2) (by simp [Q])) h1
          · exact absurd (hExt' p₂.1 p₂.2 (ex28Square p₂.1 p₂.2) (by simp [Q])) h2
        · rcases huniq_pair p₁ p₂ horb_ne 9 (by tauto) with h1 | h2
          · exact absurd (hExt' p₁.1 p₁.2 (ex28Square p₁.1 p₁.2) (by simp [Q])) h1
          · exact absurd (hExt' p₂.1 p₂.2 (ex28Square p₂.1 p₂.2) (by simp [Q])) h2
        · rcases huniq_pair p₁ p₂ horb_ne 10 (by tauto) with h1 | h2
          · exact absurd (hExt' p₁.1 p₁.2 (ex28Square p₁.1 p₁.2) (by simp [Q])) h1
          · exact absurd (hExt' p₂.1 p₂.2 (ex28Square p₂.1 p₂.2) (by simp [Q])) h2
    exact (isThetaCriticalSet_iff.mp (mem_thetaCriticalSets_iff.mp hP)).2 Q hRef hQne hQU
  exact le_antisymm hle ((scsTheta_ex28_even hl) ▸
    scsTheta_le_lcsTheta (ex28Square_mem_fixedLatinSquares_pow l))

/-! ### Singleton and non-critical orbit characterizations for odd powers -/

private lemma ex28Theta_pow_six_pow (k : ℕ) : (ex28Theta ^ k) ^ 6 = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, orderOf_ex28Theta_aux.1, one_pow]

private lemma ex28Theta_pow_three_six :
    Paratopism.ofPair (Equiv.swap (0 : Fin 3) 1)
      ![cycle012, cycle012⁻¹, Equiv.swap 0 1] ^ 6 = 1 :=
  ex28Theta_pow_three ▸ ex28Theta_pow_six_pow 3

private lemma ex28Theta_pow_five_six :
    Paratopism.ofPair (Equiv.swap (0 : Fin 3) 1)
      ![cycle012⁻¹, 1, Equiv.swap 0 1] ^ 6 = 1 :=
  ex28Theta_pow_five ▸ ex28Theta_pow_six_pow 5

private lemma inOrbit6_eq_true_iff_of_pow_six {π : Equiv.Perm (Fin 3)}
    {f : Fin 3 → Equiv.Perm (Fin 3)} (h6 : Paratopism.ofPair π f ^ 6 = 1)
    {e x : Fin 3 → Fin 3} :
    inOrbit6 π f e x = true ↔ x ∈ entryOrbit (Paratopism.ofPair π f) e := by
  simp only [inOrbit6, List.any_eq_true, List.mem_range, decide_eq_true_eq,
    mem_entryOrbit_iff_exists_nat]
  refine ⟨fun ⟨m, _, h0, h1, h2⟩ ↦
      ⟨m, by rw [ofPair_pow_smul_eq_iterate3]; exact finThree_ext h0 h1 h2⟩,
    fun ⟨m, hEq⟩ ↦ ⟨m % 6, by omega, ?_⟩⟩
  have hmod : Paratopism.ofPair π f ^ (m % 6) • e = x := by
    have hpow : Paratopism.ofPair π f ^ m = Paratopism.ofPair π f ^ (m % 6) := by
      conv_lhs => rw [← Nat.div_add_mod m 6]
      rw [pow_add, pow_mul, h6, one_pow, one_mul]
    rw [← hpow, hEq]
  rw [← ofPair_pow_smul_eq_iterate3, hmod]
  exact ⟨rfl, rfl, rfl⟩

/-- For any odd power $k \in \{1, 3, 5\}$, every entry `e` of `ex28Square` where `ex28AltSquare`
differs from `ex28Square` forms a singleton `(ex28Theta ^ k)`-critical set of `ex28Square`. -/
theorem ex28_singleton_mem_thetaCriticalSets_of_odd {k : ℕ} (hk : k = 1 ∨ k = 3 ∨ k = 5)
    {e : Fin 3 → Fin 3} (he : e ∈ ex28Square.tripleSet)
    (hdiff : ex28AltSquare (e 0) (e 1) ≠ e 2) :
    partialOfTripleSet {e} ∈ thetaCriticalSets (ex28Theta ^ k) ex28Square := by
  have hOA : IsPartialOrthogonalArray3 ({e} : Set (Fin 3 → Fin 3)) := by
    rw [isPartialOrthogonalArray3_iff]
    rintro i j hij e₁ rfl e₂ rfl _ _; rfl
  have hPTS : partialTripleSet (partialOfTripleSet {e}) = {e} :=
    hOA.partialTripleSet_partialOfTripleSet
  rw [mem_thetaCriticalSets_iff, isThetaCriticalSet_iff_eraseCell]
  refine ⟨isUniquelyThetaCompletableTo_iff.mpr ⟨isThetaCompletableTo_iff.mpr
      ⟨hOA.isPartialLatinSquare_partialOfTripleSet,
        ex28Square_mem_fixedLatinSquares_pow k,
        partialExtends_iff_partialTripleSet_subset.mpr (by
          rw [hPTS]; exact Set.singleton_subset_iff.mpr he)⟩,
      fun L' hL' hExt' ↦ ?_⟩, fun r c hrc ↦ ?_⟩
  · have hm : e ∈ partialTripleSet (partialOfTripleSet {e}) := by rw [hPTS]; rfl
    have he' : L' (e 0) (e 1) = e 2 := hExt' (e 0) (e 1) (e 2) (mem_partialTripleSet_iff.mp hm)
    rcases (ex28_fixed_odd hk).mp hL' with rfl | rfl
    · rfl
    · exact absurd he' hdiff
  · obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hrc
    have hm : ![r, c, s] ∈ ({e} : Set (Fin 3 → Fin 3)) := by
      rw [← hPTS, mem_partialTripleSet_iff]; exact hs
    rw [Set.mem_singleton_iff] at hm
    refine ⟨ex28AltSquare, (ex28_fixed_odd hk).mpr (Or.inr rfl), ex28AltSquare_ne_ex28Square, ?_⟩
    intro u v w huv
    rw [LatinSquare.eraseCell_apply] at huv
    split_ifs at huv with huv0
    have huw : ![u, v, w] ∈ ({e} : Set (Fin 3 → Fin 3)) := by
      rw [← hPTS, mem_partialTripleSet_iff]; exact huv
    rw [Set.mem_singleton_iff] at huw
    have hu : u = r := (congrFun huw 0).trans (congrFun hm 0).symm
    have hv : v = c := (congrFun huw 1).trans (congrFun hm 1).symm
    exact absurd ⟨hu, hv⟩ huv0

/-- For $k \in \{1, 5\}$, every singleton formed by an entry in
`entryOrbit (ex28Theta ^ k) ![0, 0, 0]` is an `(ex28Theta ^ k)`-critical set of `ex28Square`. -/
theorem ex28_singleton_mem_thetaCriticalSets_one_five {k : ℕ} (hk : k = 1 ∨ k = 5)
    {e : Fin 3 → Fin 3} (he : e ∈ entryOrbit (ex28Theta ^ k) ![0, 0, 0]) :
    partialOfTripleSet {e} ∈ thetaCriticalSets (ex28Theta ^ k) ex28Square := by
  have h000 : (![0, 0, 0] : Fin 3 → Fin 3) ∈ ex28Square.tripleSet := by
    rw [LatinSquare.mem_tripleSet_iff, ex28Square_apply]; decide
  have heL : e ∈ ex28Square.tripleSet :=
    entryOrbit_subset_tripleSet (ex28Square_mem_fixedLatinSquares_pow k) h000 he
  have hdiff : ex28AltSquare (e 0) (e 1) ≠ e 2 := by
    rcases hk with rfl | rfl
    · rw [pow_one, ← inOrbit6_eq_true_iff] at he
      have hall : ∀ x : Fin 3 → Fin 3,
          inOrbit6 (Equiv.swap 0 1) ![1, cycle012, Equiv.swap 0 1] ![0, 0, 0] x = true →
            ex28AltSquare (x 0) (x 1) ≠ x 2 := by
        simp only [ex28AltSquare_apply, cycle012_def]; decide
      exact hall e he
    · rw [ex28Theta_pow_five, ← inOrbit6_eq_true_iff_of_pow_six ex28Theta_pow_five_six] at he
      have hall : ∀ x : Fin 3 → Fin 3,
          inOrbit6 (Equiv.swap 0 1) ![cycle012⁻¹, 1, Equiv.swap 0 1] ![0, 0, 0] x = true →
            ex28AltSquare (x 0) (x 1) ≠ x 2 := by
        simp only [ex28AltSquare_apply, cycle012_def]; decide
      exact hall e he
  exact ex28_singleton_mem_thetaCriticalSets_of_odd
    (hk.elim (fun h ↦ Or.inl h) (fun h ↦ Or.inr (Or.inr h))) heL hdiff

/-- For $k \in \{1, 5\}$, no subset of `entryOrbit (ex28Theta ^ k) ![0, 1, 2]` is
`(ex28Theta ^ k)`-critical for `ex28Square`, because `ex28AltSquare` agrees with `ex28Square`
on that orbit. -/
theorem not_mem_thetaCriticalSets_of_subset_orbit_012_pow {k : ℕ} (hk : k = 1 ∨ k = 5)
    {P : Fin 3 → Fin 3 → Option (Fin 3)}
    (hsub : partialTripleSet P ⊆ entryOrbit (ex28Theta ^ k) ![0, 1, 2]) :
    P ∉ thetaCriticalSets (ex28Theta ^ k) ex28Square := by
  rcases hk with rfl | rfl
  · rw [pow_one] at hsub ⊢
    exact not_mem_thetaCriticalSets_of_subset_orbit_012 hsub
  · intro hP
    have hU := isUniquelyThetaCompletableTo_iff.mp
      (isThetaCriticalSet_iff.mp (mem_thetaCriticalSets_iff.mp hP)).1
    have hExt : PartialExtends P ex28AltSquare := by
      rw [partialExtends_iff_partialTripleSet_subset]
      intro e he
      have horb : e ∈ entryOrbit (ex28Theta ^ 5) ![0, 1, 2] := hsub he
      rw [ex28Theta_pow_five,
        ← inOrbit6_eq_true_iff_of_pow_six ex28Theta_pow_five_six] at horb
      have hall : ∀ x : Fin 3 → Fin 3,
          inOrbit6 (Equiv.swap 0 1) ![cycle012⁻¹, 1, Equiv.swap 0 1] ![0, 1, 2] x = true →
            ex28AltSquare (x 0) (x 1) = x 2 := by
        simp only [ex28AltSquare_apply, cycle012_def]; decide
      exact LatinSquare.mem_tripleSet_iff.mpr (hall e horb)
    exact ex28AltSquare_ne_ex28Square
      (hU.2 ex28AltSquare ((ex28_fixed_odd (Or.inr (Or.inr rfl))).mpr (Or.inr rfl)) hExt)

/-- Every singleton formed by an entry in the union of the three `ex28Theta ^ 3`-orbits
generated by `![0, 0, 0]`, `![0, 2, 1]`, and `![1, 0, 1]` is an `(ex28Theta ^ 3)`-critical set
of `ex28Square`. -/
theorem ex28_singleton_mem_thetaCriticalSets_three {e : Fin 3 → Fin 3}
    (he : e ∈ entryOrbit (ex28Theta ^ 3) ![0, 0, 0] ∪
      entryOrbit (ex28Theta ^ 3) ![0, 2, 1] ∪
      entryOrbit (ex28Theta ^ 3) ![1, 0, 1]) :
    partialOfTripleSet {e} ∈ thetaCriticalSets (ex28Theta ^ 3) ex28Square := by
  have h000 : (![0, 0, 0] : Fin 3 → Fin 3) ∈ ex28Square.tripleSet := by
    rw [LatinSquare.mem_tripleSet_iff, ex28Square_apply]; decide
  have h021 : (![0, 2, 1] : Fin 3 → Fin 3) ∈ ex28Square.tripleSet := by
    rw [LatinSquare.mem_tripleSet_iff, ex28Square_apply]; decide
  have h101 : (![1, 0, 1] : Fin 3 → Fin 3) ∈ ex28Square.tripleSet := by
    rw [LatinSquare.mem_tripleSet_iff, ex28Square_apply]; decide
  have heL : e ∈ ex28Square.tripleSet := by
    rcases he with (he1 | he2) | he3
    · exact entryOrbit_subset_tripleSet (ex28Square_mem_fixedLatinSquares_pow 3) h000 he1
    · exact entryOrbit_subset_tripleSet (ex28Square_mem_fixedLatinSquares_pow 3) h021 he2
    · exact entryOrbit_subset_tripleSet (ex28Square_mem_fixedLatinSquares_pow 3) h101 he3
  have hdiff : ex28AltSquare (e 0) (e 1) ≠ e 2 := by
    simp only [Set.mem_union, ex28Theta_pow_three,
      ← inOrbit6_eq_true_iff_of_pow_six ex28Theta_pow_three_six] at he
    have hall : ∀ x : Fin 3 → Fin 3,
        ((inOrbit6 (Equiv.swap 0 1) ![cycle012, cycle012⁻¹, Equiv.swap 0 1]
            ![0, 0, 0] x = true ∨
          inOrbit6 (Equiv.swap 0 1) ![cycle012, cycle012⁻¹, Equiv.swap 0 1]
            ![0, 2, 1] x = true) ∨
          inOrbit6 (Equiv.swap 0 1) ![cycle012, cycle012⁻¹, Equiv.swap 0 1]
            ![1, 0, 1] x = true) →
          ex28AltSquare (x 0) (x 1) ≠ x 2 := by
      simp only [ex28AltSquare_apply, cycle012_def]; decide
    exact hall e he
  exact ex28_singleton_mem_thetaCriticalSets_of_odd (Or.inr (Or.inl rfl)) heL hdiff

/-- Every entry of `ex28Square` outside the union of the `ex28Theta ^ 3`-orbits of
`![0, 0, 0]`, `![0, 2, 1]`, and `![1, 0, 1]` carries symbol `2` and agrees with
`ex28AltSquare`. -/
theorem ex28_pow_three_remaining_orbits_sym {e : Fin 3 → Fin 3}
    (heL : e ∈ ex28Square.tripleSet)
    (heNot : e ∉ entryOrbit (ex28Theta ^ 3) ![0, 0, 0] ∪
      entryOrbit (ex28Theta ^ 3) ![0, 2, 1] ∪
      entryOrbit (ex28Theta ^ 3) ![1, 0, 1]) :
    e 2 = 2 ∧ ex28AltSquare (e 0) (e 1) = e 2 := by
  rw [LatinSquare.mem_tripleSet_iff] at heL
  simp only [Set.mem_union, ex28Theta_pow_three,
    ← inOrbit6_eq_true_iff_of_pow_six ex28Theta_pow_three_six, not_or] at heNot
  have hall : ∀ x : Fin 3 → Fin 3, ex28Square (x 0) (x 1) = x 2 →
      (inOrbit6 (Equiv.swap 0 1) ![cycle012, cycle012⁻¹, Equiv.swap 0 1]
          ![0, 0, 0] x ≠ true ∧
        inOrbit6 (Equiv.swap 0 1) ![cycle012, cycle012⁻¹, Equiv.swap 0 1]
          ![0, 2, 1] x ≠ true) ∧
      inOrbit6 (Equiv.swap 0 1) ![cycle012, cycle012⁻¹, Equiv.swap 0 1]
          ![1, 0, 1] x ≠ true →
      x 2 = 2 ∧ ex28AltSquare (x 0) (x 1) = x 2 := by
    simp only [ex28Square_apply, ex28AltSquare_apply, cycle012_def]; decide
  exact hall e heL heNot

/-- No partial Latin square supported on the remaining `ex28Theta ^ 3`-orbits of `ex28Square`
(outside the orbits of `![0, 0, 0]`, `![0, 2, 1]`, and `![1, 0, 1]`) is
`(ex28Theta ^ 3)`-critical for `ex28Square`. -/
theorem not_mem_thetaCriticalSets_of_pow_three_remaining
    {P : Fin 3 → Fin 3 → Option (Fin 3)}
    (hsub : partialTripleSet P ⊆
      ex28Square.tripleSet \
        (entryOrbit (ex28Theta ^ 3) ![0, 0, 0] ∪
          entryOrbit (ex28Theta ^ 3) ![0, 2, 1] ∪
          entryOrbit (ex28Theta ^ 3) ![1, 0, 1])) :
    P ∉ thetaCriticalSets (ex28Theta ^ 3) ex28Square := by
  intro hP
  have hU := isUniquelyThetaCompletableTo_iff.mp
    (isThetaCriticalSet_iff.mp (mem_thetaCriticalSets_iff.mp hP)).1
  have hExt : PartialExtends P ex28AltSquare := by
    rw [partialExtends_iff_partialTripleSet_subset]
    intro e he
    obtain ⟨heL, heNot⟩ := hsub he
    exact LatinSquare.mem_tripleSet_iff.mpr (ex28_pow_three_remaining_orbits_sym heL heNot).2
  exact ex28AltSquare_ne_ex28Square
    (hU.2 ex28AltSquare ((ex28_fixed_odd (Or.inr (Or.inl rfl))).mpr (Or.inr rfl)) hExt)

end Papers.arxiv_2609_21532
