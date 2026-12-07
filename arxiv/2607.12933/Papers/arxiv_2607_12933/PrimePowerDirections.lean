module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simeon Ball, Robin Simoens, "Large sets of
   mutually orthogonal quantum Latin squares", arXiv:2607.12933,
   https://arxiv.org/abs/2607.12933. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.FiniteDirection.Theorem
public import Papers.arxiv_2607_12933.FrobeniusConstruction

import Mathlib.Algebra.IsPrimePow
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Finite-Field Directions, Megyesi's Subgroup Indicator, and Prime-Power MOQLS

This module formalizes Section 4.1 and Corollary `cor:construction` of `arXiv:2607.12933v2`,
connecting undetermined directions of maps `f : F → F` over finite fields to the Frobenius-ring
slope construction of mutually orthogonal quantum Latin squares (MOQLS). We prove the equivalence
between undetermined directions and slope permutations, establish Megyesi's multiplicative-subgroup
indicator `megyesiIndicator` with exact direction set and cardinality `q + 1 - |H|`, verify its
non-affine-additivity when `H ≠ ⊤`, derive Rédei's `(q + 3) / 2` bound for prime order, and deduce
Corollary `cor:construction` and the `(q - 3) / 2` lower bound for odd prime powers `q ≥ 7`. All
results are proved under standard Lean axioms.

## Source correspondence (`arXiv:2607.12933v2`)

- Section 4.1 (L383–385): `notMem_directionSet_iff_bijective_sub_mul`,
  `exists_moqls_of_finiteField_undeterminedDirections`.
- Section 4.1 (`ex:f2`, L387–396, L406–408): `megyesiIndicator`, `megyesiIndicator_def`,
  `megyesiIndicator_zero`, `megyesiIndicator_one`, `megyesiIndicator_coe_unit_of_mem`,
  `megyesiIndicator_of_notMem`, `directionSet_megyesiIndicator`,
  `ncard_directionSet_megyesiIndicator`, `ncard_compl_directionSet_megyesiIndicator`,
  `not_isAffineAdditive_megyesiIndicator`.
- Section 4.1 (L398–400): `exists_subgroup_units_card_eq`, `exists_proper_subgroup_units_card_eq`,
  `isAffineAdditive_iff_exists_affine_of_prime_card`, `redei_direction_bound_of_prime`,
  `redei_direction_bound_of_prime_not_isAffineAdditive`.
- Sections 1 & 4.1 (`cor:construction`, L127–129, L398, L402–408):
  `exists_moqls_prime_pow_of_proper_divisor`,
  `existsNonclassicalMOQLS_prime_pow_of_proper_divisor`,
  `sub_one_le_maxNonclassicalMOQLS_of_prime_pow`, `exists_moqls_odd_prime_pow`,
  `existsNonclassicalMOQLS_odd_prime_pow`, `odd_prime_pow_le_maxNonclassicalMOQLS`.
-/

public section

namespace Papers.arxiv_2607_12933

/-! ### Direction-permutation equivalence and finite-field MOQLS bridge (Section 4.1, L383–385) -/

/-- Over a finite field `F`, a slope `m : F` is not determined by `f : F → F` if and only if
`x ↦ f x - m * x` is a permutation of `F`. -/
theorem notMem_directionSet_iff_bijective_sub_mul {F : Type*} [Field F] [Finite F]
    {f : F → F} {m : F} :
    m ∉ FiniteField.directionSet f ↔ Function.Bijective (fun x : F ↦ f x - m * x) :=
  FiniteField.notMem_directionSet_iff_injective.trans Finite.injective_iff_bijective

/-- Over a finite field `F` of cardinality `q`, if `f : F → F` is not affine-additive and has
`t ≥ 1` undetermined directions (`(FiniteField.directionSet f).ncard + t = q`), then there exist
`t` mutually orthogonal quantum Latin squares of order `q`, exactly one of which is
non-classical. -/
theorem exists_moqls_of_finiteField_undeterminedDirections {F : Type*} [Field F] [Fintype F]
    {q t : ℕ} (hq : Fintype.card F = q) {f : F → F} (hf_na : ¬ IsAffineAdditive f)
    (ht_pos : 1 ≤ t) (ht_eq : (FiniteField.directionSet f).ncard + t = q) :
    ∃ G : Fin t → QuantumLatinSquareOn (Fin q),
      QuantumLatinSquareOn.AreMutuallyOrthogonal G ∧ ∃! r : Fin t, ¬ (G r).IsClassical := by
  classical
  let M : Finset F := Finset.univ.filter fun m : F ↦ m ∉ FiniteField.directionSet f
  have hM_coe : (M : Set F) = (FiniteField.directionSet f)ᶜ := by ext m; simp [M]
  have hM_card : M.card = t := by
    have hnc : (M : Set F).ncard = M.card := Set.ncard_coe_finset M
    rw [hM_coe, Set.ncard_compl (FiniteField.directionSet f) (Set.toFinite _),
      Nat.card_eq_fintype_card, hq] at hnc
    omega
  have hM_ne : M.Nonempty := Finset.card_pos.mp (by omega)
  have hperm : ∀ m ∈ M, Function.Bijective (fun x : F ↦ f x - m * x) := fun m hm ↦
    notMem_directionSet_iff_bijective_sub_mul.mp (Finset.mem_filter.mp hm).2
  have hunit : ∀ m ∈ M, ∀ m' ∈ M, m ≠ m' → IsUnit (m - m') :=
    fun _ _ _ _ hne ↦ (sub_ne_zero.mpr hne).isUnit
  obtain ⟨G₀, hG₀_orth, r₀, hr₀_nc, hr₀_uniq⟩ :=
    exists_moqls_of_frobenius_slopes hq (FiniteField.isFrobeniusRing F) hf_na hM_ne hperm hunit
  let e : Fin t ≃ Fin M.card := finCongr hM_card.symm
  have hG_orth : QuantumLatinSquareOn.AreMutuallyOrthogonal (G₀ ∘ e) :=
    QuantumLatinSquareOn.areMutuallyOrthogonal_iff.mpr fun r s hrs ↦
      QuantumLatinSquareOn.areMutuallyOrthogonal_iff.mp hG₀_orth (e.injective.ne hrs)
  refine ⟨G₀ ∘ e, hG_orth, e.symm r₀, ?_, fun r hr ↦ ?_⟩
  · simpa [Function.comp_apply] using hr₀_nc
  · exact e.eq_symm_apply.mpr (hr₀_uniq (e r) hr)

/-! ### Megyesi's multiplicative-subgroup indicator (`ex:f2`, L387–396 & L406–408) -/

/-- Megyesi's subgroup indicator `f : F → F` associated with `H : Subgroup Fˣ`, sending elements of
`H` (coerced to `F`) to themselves and all other elements of `F` to `0`. -/
noncomputable def megyesiIndicator {F : Type*} [Field F] (H : Subgroup Fˣ) (x : F) : F := by
  classical exact if ∃ u ∈ H, (u : F) = x then x else 0

/-- Definitional expansion of `megyesiIndicator`. -/
theorem megyesiIndicator_def {F : Type*} [Field F] (H : Subgroup Fˣ) (x : F) :
    megyesiIndicator H x =
      @ite F (∃ u ∈ H, (u : F) = x) (Classical.propDecidable _) x 0 := by
  unfold megyesiIndicator; rfl

/-- `megyesiIndicator H` maps `0` to `0`. -/
@[simp] theorem megyesiIndicator_zero {F : Type*} [Field F] (H : Subgroup Fˣ) :
    megyesiIndicator H 0 = 0 := by
  rw [megyesiIndicator_def, ite_eq_right]
  rintro ⟨u, -, hu⟩; exact u.ne_zero hu

/-- `megyesiIndicator H` maps `1` to `1` since `1 ∈ H`. -/
@[simp] theorem megyesiIndicator_one {F : Type*} [Field F] (H : Subgroup Fˣ) :
    megyesiIndicator H 1 = 1 := by
  rw [megyesiIndicator_def, ite_eq_left ⟨1, H.one_mem, Units.val_one⟩]

/-- On any unit `u ∈ H`, `megyesiIndicator H (u : F) = (u : F)`. -/
theorem megyesiIndicator_coe_unit_of_mem {F : Type*} [Field F] {H : Subgroup Fˣ} {u : Fˣ}
    (hu : u ∈ H) : megyesiIndicator H (u : F) = (u : F) := by
  rw [megyesiIndicator_def, ite_eq_left ⟨u, hu, rfl⟩]

/-- Outside the image of `H` in `F`, `megyesiIndicator H x = 0`. -/
theorem megyesiIndicator_of_notMem {F : Type*} [Field F] {H : Subgroup Fˣ} {x : F}
    (hx : ¬ ∃ u ∈ H, (u : F) = x) : megyesiIndicator H x = 0 := by
  rw [megyesiIndicator_def, ite_eq_right hx]

private lemma exists_unit_notMem_of_ne_top {F : Type*} [Field F] {H : Subgroup Fˣ}
    (hH : H ≠ ⊤) : ∃ v : Fˣ, v ∉ H := by
  by_contra! hall
  exact hH ((Subgroup.eq_top_iff' H).mpr hall)

private lemma not_exists_unit_mem_of_notMem {F : Type*} [Field F] {H : Subgroup Fˣ} {v : Fˣ}
    (hv : v ∉ H) : ¬ ∃ u ∈ H, (u : F) = (v : F) := by
  rintro ⟨u, hu, huv⟩
  exact hv (Units.ext huv ▸ hu)

/-- Exact direction set of `megyesiIndicator H` for a proper subgroup `H ≠ ⊤` of `Fˣ`:
`directionSet (megyesiIndicator H)` is `{0, 1}` together with `(1 - z)⁻¹` for all nonzero `z : F`
outside `H`. -/
theorem directionSet_megyesiIndicator {F : Type*} [Field F] {H : Subgroup Fˣ} (hH : H ≠ ⊤) :
    FiniteField.directionSet (megyesiIndicator H) =
      ({0, 1} : Set F) ∪ (fun z : F ↦ (1 - z)⁻¹) '' {z : F | z ≠ 0 ∧ ¬ ∃ u ∈ H, (u : F) = z} := by
  ext d; simp only [FiniteField.mem_directionSet, Set.mem_union, Set.mem_insert_iff,
    Set.mem_singleton_iff, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, y, hxy, rfl⟩
    have hsub : x - y ≠ 0 := sub_ne_zero.mpr hxy
    by_cases hx : ∃ u ∈ H, (u : F) = x
    · obtain ⟨u, huH, rfl⟩ := hx
      by_cases hy : ∃ v ∈ H, (v : F) = y
      · obtain ⟨v, hvH, rfl⟩ := hy
        left; right
        rw [megyesiIndicator_coe_unit_of_mem huH, megyesiIndicator_coe_unit_of_mem hvH,
          div_self hsub]
      · rw [megyesiIndicator_coe_unit_of_mem huH, megyesiIndicator_of_notMem hy, sub_zero]
        by_cases hy0 : y = 0
        · subst hy0; left; right; rw [sub_zero, div_self u.ne_zero]
        · right; refine ⟨y / (u : F), ⟨div_ne_zero hy0 u.ne_zero, ?_⟩, ?_⟩
          · rintro ⟨w, hwH, hw⟩
            refine hy ⟨u * w, H.mul_mem huH hwH, ?_⟩
            rw [Units.val_mul, hw, mul_div_cancel₀ _ u.ne_zero]
          · have h1 : (1 - y / (u : F)) * (u : F) = (u : F) - y := by
              rw [sub_mul, one_mul, div_mul_cancel₀ _ u.ne_zero]
            have h1_ne : 1 - y / (u : F) ≠ 0 := fun h0 ↦ hsub (by rw [← h1, h0, zero_mul])
            rw [eq_comm, div_eq_iff hsub, ← h1, ← mul_assoc, inv_mul_cancel₀ h1_ne, one_mul]
    · by_cases hy : ∃ v ∈ H, (v : F) = y
      · obtain ⟨v, hvH, rfl⟩ := hy
        rw [megyesiIndicator_of_notMem hx, megyesiIndicator_coe_unit_of_mem hvH, zero_sub]
        by_cases hx0 : x = 0
        · subst hx0; left; right; rw [zero_sub, neg_div_neg_eq, div_self v.ne_zero]
        · right; refine ⟨x / (v : F), ⟨div_ne_zero hx0 v.ne_zero, ?_⟩, ?_⟩
          · rintro ⟨w, hwH, hw⟩
            refine hx ⟨v * w, H.mul_mem hvH hwH, ?_⟩
            rw [Units.val_mul, hw, mul_div_cancel₀ _ v.ne_zero]
          · have h1 : (1 - x / (v : F)) * -(v : F) = x - (v : F) := by
              rw [mul_neg, sub_mul, one_mul, div_mul_cancel₀ _ v.ne_zero, neg_sub]
            have h1_ne : 1 - x / (v : F) ≠ 0 := fun h0 ↦ hsub (by rw [← h1, h0, zero_mul])
            rw [eq_comm, div_eq_iff hsub, ← h1, ← mul_assoc, inv_mul_cancel₀ h1_ne, one_mul]
      · left; left
        rw [megyesiIndicator_of_notMem hx, megyesiIndicator_of_notMem hy, sub_self, zero_div]
  · rintro ((rfl | rfl) | ⟨z, ⟨hz0, hzH⟩, rfl⟩)
    · obtain ⟨v, hvH⟩ := exists_unit_notMem_of_ne_top hH
      refine ⟨(v : F), 0, v.ne_zero, ?_⟩
      rw [megyesiIndicator_of_notMem (not_exists_unit_mem_of_notMem hvH), megyesiIndicator_zero,
        sub_self, zero_div]
    · refine ⟨1, 0, one_ne_zero, ?_⟩
      rw [megyesiIndicator_one, megyesiIndicator_zero, sub_zero, div_one]
    · have hz1 : z ≠ 1 := fun h1 ↦ hzH ⟨1, H.one_mem, h1 ▸ Units.val_one⟩
      refine ⟨1, z, hz1.symm, ?_⟩
      rw [megyesiIndicator_one, megyesiIndicator_of_notMem hzH, sub_zero, one_div]

/-- Exact direction count of `megyesiIndicator H`: for a proper subgroup `H ≠ ⊤` of `Fˣ`,
`megyesiIndicator H` determines `Fintype.card F + 1 - Nat.card H` directions. -/
theorem ncard_directionSet_megyesiIndicator {F : Type*} [Field F] [Fintype F]
    {H : Subgroup Fˣ} (hH : H ≠ ⊤) :
    (FiniteField.directionSet (megyesiIndicator H)).ncard = Fintype.card F + 1 - Nat.card H := by
  classical
  let S : Set F := {z : F | z ≠ 0 ∧ ¬ ∃ u ∈ H, (u : F) = z}
  let g : F → F := fun z ↦ (1 - z)⁻¹
  have hdisj : Disjoint ({0, 1} : Set F) (g '' S) := by
    rw [Set.disjoint_iff_forall_ne]
    rintro a (rfl | rfl) _ ⟨z, ⟨hz0, hzH⟩, rfl⟩
    · intro h0
      have hz1 : 1 - z = 0 := inv_eq_zero.mp h0.symm
      exact hzH ⟨1, H.one_mem, (sub_eq_zero.mp hz1).symm ▸ Units.val_one⟩
    · intro h1
      have hz : 1 - z = 1 := inv_eq_one.mp h1.symm
      exact hz0 (by linear_combination -hz)
  have hinj : Set.InjOn g S := fun z₁ _ z₂ _ hgz ↦ by
    have hsub : 1 - z₁ = 1 - z₂ := inv_inj.mp hgz
    linear_combination -hsub
  let Hset : Set F := (fun u : Fˣ ↦ (u : F)) '' (H : Set Fˣ)
  have hHset_card : Hset.ncard = Nat.card H := by
    rw [Set.ncard_image_of_injective _ Units.val_injective, ← Nat.card_coe_set_eq]; rfl
  have hpart : S ∪ (insert (0 : F) Hset) = Set.univ := by
    ext x; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_univ, iff_true, S, Hset,
      Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe]
    by_cases hx0 : x = 0
    · right; left; exact hx0
    · by_cases hxH : ∃ u ∈ H, (u : F) = x
      · right; right; exact hxH
      · left; exact ⟨hx0, hxH⟩
  have hdisj_S : Disjoint S (insert (0 : F) Hset) := by
    rw [Set.disjoint_iff_forall_ne]
    rintro z ⟨hz0, hzH⟩ w (rfl | ⟨u, huH, rfl⟩)
    · exact hz0
    · intro hzw; exact hzH ⟨u, huH, hzw.symm⟩
  have h0_notMem : (0 : F) ∉ Hset := by rintro ⟨u, -, hu⟩; exact u.ne_zero hu
  have hScard_sum : S.ncard + (1 + Nat.card H) = Fintype.card F := by
    have hu := congrArg Set.ncard hpart
    rw [Set.ncard_union_eq hdisj_S (Set.toFinite _) (Set.toFinite _),
      Set.ncard_insert_of_notMem h0_notMem (Set.toFinite _), hHset_card, Set.ncard_univ,
      @Nat.card_eq_fintype_card F _] at hu
    omega
  have h01 : ({0, 1} : Set F).ncard = 2 := Set.ncard_pair zero_ne_one
  rw [directionSet_megyesiIndicator hH, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    h01, hinj.ncard_image]
  omega

/-- Number of undetermined directions of `megyesiIndicator H`: for `H ≠ ⊤`,
`((FiniteField.directionSet (megyesiIndicator H))ᶜ).ncard = Nat.card H - 1`. -/
theorem ncard_compl_directionSet_megyesiIndicator {F : Type*} [Field F] [Finite F]
    {H : Subgroup Fˣ} (hH : H ≠ ⊤) :
    ((FiniteField.directionSet (megyesiIndicator H))ᶜ).ncard = Nat.card H - 1 := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  have hcard_u : Nat.card Fˣ = Fintype.card F - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units]
  have hle : Nat.card H < Fintype.card F := by
    have hle_u : Nat.card H ≤ Nat.card Fˣ :=
      Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card H)
    have hcard_ge2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
    omega
  rw [Set.ncard_compl (FiniteField.directionSet (megyesiIndicator H)) (Set.toFinite _),
    Nat.card_eq_fintype_card, ncard_directionSet_megyesiIndicator hH]
  omega

/-- Megyesi's subgroup indicator `megyesiIndicator H` is not affine-additive for any proper subgroup
`H ≠ ⊤` of `Fˣ`. -/
theorem not_isAffineAdditive_megyesiIndicator {F : Type*} [Field F] {H : Subgroup Fˣ}
    (hH : H ≠ ⊤) : ¬ IsAffineAdditive (megyesiIndicator H) := by
  rw [isAffineAdditive_iff]
  rintro ⟨g, c, hgc⟩
  have hc0 : c = 0 := by
    have h0 := hgc 0
    rw [megyesiIndicator_zero, map_zero, zero_add] at h0
    exact h0.symm
  have hadd : ∀ x y : F,
      megyesiIndicator H (x + y) = megyesiIndicator H x + megyesiIndicator H y := fun x y ↦ by
    simp only [hgc, hc0, add_zero, map_add]
  obtain ⟨v, hvH⟩ := exists_unit_notMem_of_ne_top hH
  have hv0 : megyesiIndicator H (v : F) = 0 :=
    megyesiIndicator_of_notMem (not_exists_unit_mem_of_notMem hvH)
  have hv1 : megyesiIndicator H ((v : F) + 1) = 1 := by
    rw [hadd, hv0, megyesiIndicator_one, zero_add]
  rw [megyesiIndicator_def] at hv1
  split_ifs at hv1 with hmem
  · exact v.ne_zero (by linear_combination hv1)
  · exact zero_ne_one hv1

/-! ### Subgroups of `Fˣ` and Rédei's prime-order direction bound (Section 4.1, L398–400) -/

/-- Over a finite field `F`, for every divisor `d` of `Fintype.card F - 1`, the cyclic unit group
`Fˣ` contains a subgroup `H` of cardinality `d`. -/
theorem exists_subgroup_units_card_eq {F : Type*} [Field F] [Fintype F] {d : ℕ}
    (hd : d ∣ Fintype.card F - 1) : ∃ H : Subgroup Fˣ, Nat.card H = d := by
  classical
  have hcard_u : Nat.card Fˣ = Fintype.card F - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units]
  have hu_pos : 0 < Fintype.card F - 1 := by
    have h2 : 2 ≤ Fintype.card F := Fintype.one_lt_card; omega
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hu_pos
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (inferInstance : IsCyclic Fˣ)
  rw [hcard_u] at hg
  let k : ℕ := (Fintype.card F - 1) / d
  have hk_mul : d * k = Fintype.card F - 1 := Nat.mul_div_cancel' hd
  have hk_ne : k ≠ 0 := fun hk0 ↦ by rw [hk0, mul_zero] at hk_mul; omega
  have hk_dvd : k ∣ orderOf g := ⟨d, by rw [hg, mul_comm, hk_mul]⟩
  refine ⟨Subgroup.zpowers (g ^ k), ?_⟩
  rw [Nat.card_zpowers, orderOf_pow_of_dvd hk_ne hk_dvd, hg]
  exact Nat.div_eq_of_eq_mul_left (Nat.pos_of_ne_zero hk_ne) hk_mul.symm

/-- If `d` is a proper divisor of `Fintype.card F - 1` (`d < Fintype.card F - 1`), then `Fˣ` has a
proper subgroup `H ≠ ⊤` of cardinality `d`. -/
theorem exists_proper_subgroup_units_card_eq {F : Type*} [Field F] [Fintype F] {d : ℕ}
    (hd_dvd : d ∣ Fintype.card F - 1) (hd_lt : d < Fintype.card F - 1) :
    ∃ H : Subgroup Fˣ, Nat.card H = d ∧ H ≠ ⊤ := by
  classical
  obtain ⟨H, hH⟩ := exists_subgroup_units_card_eq hd_dvd
  refine ⟨H, hH, fun htop ↦ ?_⟩
  have htop_card : Nat.card H = Fintype.card F - 1 := by
    rw [htop, Subgroup.card_top, Nat.card_eq_fintype_card, Fintype.card_units]
  omega

/-- Over a finite field `F` of prime cardinality, `IsAffineAdditive f` is equivalent to `f` being an
affine linear map `x ↦ a * x + b`. -/
theorem isAffineAdditive_iff_exists_affine_of_prime_card {F : Type*} [Field F] [Fintype F]
    (hp : (Fintype.card F).Prime) {f : F → F} :
    IsAffineAdditive f ↔ ∃ a b : F, ∀ x : F, f x = a * x + b := by
  rw [isAffineAdditive_iff]
  constructor
  · rintro ⟨g, b, hgb⟩
    let e : ZMod (Fintype.card F) ≃+* F := ZMod.ringEquivOfPrime F hp rfl
    refine ⟨g 1, b, fun x ↦ ?_⟩
    obtain ⟨z, hzx⟩ := ZMod.intCast_surjective (e.symm x)
    have hx : x = (z : F) := by simpa [map_intCast] using (congrArg e hzx).symm
    have hgx : g x = g 1 * x := by
      calc g x = g (z • (1 : F)) := by rw [hx, zsmul_one]
        _ = (z : F) * g 1 := by rw [g.map_zsmul, zsmul_eq_mul]
        _ = g 1 * x := by rw [← hx, mul_comm]
    rw [hgb x, hgx]
  · rintro ⟨a, b, hab⟩
    exact ⟨AddMonoidHom.mulLeft a, b, hab⟩

/-- **Rédei's Prime-Order Direction Bound**: over a finite field `F` of prime order `q`, every
non-affine map `f : F → F` determines at least `(q + 3) / 2` directions. -/
theorem redei_direction_bound_of_prime {F : Type*} [Field F] [Fintype F]
    (hp : (Fintype.card F).Prime) {f : F → F} (hna : ¬ ∃ a b : F, ∀ x : F, f x = a * x + b) :
    (Fintype.card F + 3) / 2 ≤ (FiniteField.directionSet f).ncard := by
  let _ : Algebra (ZMod (ringChar F)) F := ZMod.algebra F (ringChar F)
  obtain ⟨e, hmax, -⟩ := FiniteField.existsUnique_isMaxDirectionPrimePow f
  have hchar_dvd : ringChar F ∣ Fintype.card F := by
    obtain ⟨n, _, hcard⟩ := FiniteField.card F (ringChar F)
    have hn_ne : (n : ℕ) ≠ 0 := by
      intro hn0; rw [hn0, pow_zero] at hcard; exact hp.ne_one hcard
    exact ⟨ringChar F ^ ((n : ℕ) - 1), by rw [hcard, ← pow_succ', Nat.sub_add_cancel (by omega)]⟩
  have hchar_eq : ringChar F = Fintype.card F :=
    (hp.eq_one_or_self_of_dvd _ hchar_dvd).resolve_left CharP.ringChar_ne_one
  rcases FiniteField.directionSet_trichotomy hmax with ⟨_, h2N, _⟩ | ⟨_, hs1, hlt, _, _⟩ | ⟨hsq, _⟩
  · rw [Nat.card_eq_fintype_card] at h2N; omega
  · exfalso
    rw [hchar_eq] at hs1; rw [hchar_eq, Nat.card_eq_fintype_card] at hlt
    rcases e with _ | _ | e
    · rw [pow_zero] at hs1; exact lt_irrefl 1 hs1
    · rw [pow_one] at hlt; exact lt_irrefl _ hlt
    · have h2 : Fintype.card F ^ 2 ≤ Fintype.card F ^ (e + 2) :=
        Nat.pow_le_pow_right hp.pos (by omega)
      have hgt : Fintype.card F < Fintype.card F ^ 2 := by
        calc Fintype.card F = Fintype.card F * 1 := (mul_one _).symm
          _ < Fintype.card F * Fintype.card F :=
            Nat.mul_lt_mul_of_pos_left hp.one_lt hp.pos
          _ = Fintype.card F ^ 2 := (sq _).symm
      exact not_lt_of_ge h2 (lt_trans hlt hgt)
  · exfalso
    have he : FiniteField.HasLineMultiplicityDvd (Nat.card F) f :=
      hsq ▸ (FiniteField.isMaxDirectionPrimePow_iff.mp hmax).1
    exact hna ((FiniteField.hasLineMultiplicityDvd_natCard_iff_exists_affine f).mp he)

/-- Over a finite field `F` of prime order `q`, every map `f : F → F` satisfying
`¬ IsAffineAdditive f` determines at least `(q + 3) / 2` directions. -/
theorem redei_direction_bound_of_prime_not_isAffineAdditive {F : Type*} [Field F] [Fintype F]
    (hp : (Fintype.card F).Prime) {f : F → F} (hf_na : ¬ IsAffineAdditive f) :
    (Fintype.card F + 3) / 2 ≤ (FiniteField.directionSet f).ncard :=
  redei_direction_bound_of_prime hp
    (fun h ↦ hf_na ((isAffineAdditive_iff_exists_affine_of_prime_card hp).mpr h))

/-! ### Prime-power MOQLS from proper divisors of `q - 1` -/

/-- If `q` is a prime power and `d ≠ 1` is a proper divisor of `q - 1`, then there exist `d - 1`
mutually orthogonal quantum Latin squares of order `q`, exactly one of which is non-classical. -/
theorem exists_moqls_prime_pow_of_proper_divisor {q d : ℕ} (hq : IsPrimePow q)
    (hd_dvd : d ∣ q - 1) (hd_lt : d < q - 1) (hd_ne : d ≠ 1) :
    ∃ F : Fin (d - 1) → QuantumLatinSquareOn (Fin q),
      QuantumLatinSquareOn.AreMutuallyOrthogonal F ∧ ∃! r : Fin (d - 1), ¬ (F r).IsClassical := by
  have hq1_pos : 0 < q - 1 := by omega
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hq1_pos
  have hd_ge2 : 2 ≤ d := by omega
  obtain ⟨p, k, hp, hk_pos, hp_pow⟩ := (isPrimePow_nat_iff q).mp hq
  have : Fact p.Prime := ⟨hp⟩
  let _ : Fintype (GaloisField p k) := Fintype.ofFinite (GaloisField p k)
  have hcard : Fintype.card (GaloisField p k) = q := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p k hk_pos.ne', hp_pow]
  obtain ⟨H, hH_card, hH_proper⟩ :=
    exists_proper_subgroup_units_card_eq (F := GaloisField p k) (hcard.symm ▸ hd_dvd)
      (hcard.symm ▸ hd_lt)
  have hdir_sum : (FiniteField.directionSet (megyesiIndicator H)).ncard + (d - 1) = q := by
    rw [ncard_directionSet_megyesiIndicator hH_proper, hcard, hH_card]
    omega
  exact exists_moqls_of_finiteField_undeterminedDirections hcard
    (not_isAffineAdditive_megyesiIndicator hH_proper) (by omega) hdir_sum

/-- Existence of a non-classical `(d - 1)`-MOQLS of prime-power order `q` for any proper divisor
`d ≠ 1` of `q - 1`. -/
theorem existsNonclassicalMOQLS_prime_pow_of_proper_divisor {q d : ℕ} (hq : IsPrimePow q)
    (hd_dvd : d ∣ q - 1) (hd_lt : d < q - 1) (hd_ne : d ≠ 1) :
    QuantumLatinSquareOn.ExistsNonclassicalMOQLS (d - 1) q := by
  obtain ⟨F, hF_orth, r₀, hr₀_nc, -⟩ :=
    exists_moqls_prime_pow_of_proper_divisor hq hd_dvd hd_lt hd_ne
  exact (QuantumLatinSquareOn.existsNonclassicalMOQLS_def (d - 1) q).mpr
    ⟨F, hF_orth, fun hCF ↦
      hr₀_nc ((QuantumLatinSquareOn.isClassicalFamily_iff_forall_isClassical.mp hCF) r₀)⟩

/-- Lower bound `d - 1 ≤ maxNonclassicalMOQLS q` for any prime power `q` and proper divisor `d ≠ 1`
of `q - 1`. -/
theorem sub_one_le_maxNonclassicalMOQLS_of_prime_pow {q d : ℕ} (hq : IsPrimePow q)
    (hd_dvd : d ∣ q - 1) (hd_lt : d < q - 1) (hd_ne : d ≠ 1) :
    d - 1 ≤ QuantumLatinSquareOn.maxNonclassicalMOQLS q :=
  QuantumLatinSquareOn.le_maxNonclassicalMOQLS
    (existsNonclassicalMOQLS_prime_pow_of_proper_divisor hq hd_dvd hd_lt hd_ne)

/-- For any odd prime power `q ≥ 7`, taking `d = (q - 1) / 2` yields `(q - 3) / 2` mutually
orthogonal quantum Latin squares of order `q`, exactly one of which is non-classical. -/
theorem exists_moqls_odd_prime_pow {q : ℕ} (hq : IsPrimePow q) (hodd : Odd q) (hq7 : 7 ≤ q) :
    ∃ F : Fin ((q - 3) / 2) → QuantumLatinSquareOn (Fin q),
      QuantumLatinSquareOn.AreMutuallyOrthogonal F ∧
      ∃! r : Fin ((q - 3) / 2), ¬ (F r).IsClassical := by
  obtain ⟨m, rfl⟩ := hodd
  have hd_dvd : (2 * m + 1 - 1) / 2 ∣ 2 * m + 1 - 1 := ⟨2, by omega⟩
  have hd_lt : (2 * m + 1 - 1) / 2 < 2 * m + 1 - 1 := by omega
  have hd_ne : (2 * m + 1 - 1) / 2 ≠ 1 := by omega
  have heq : (2 * m + 1 - 1) / 2 - 1 = (2 * m + 1 - 3) / 2 := by omega
  rw [← heq]
  exact exists_moqls_prime_pow_of_proper_divisor hq hd_dvd hd_lt hd_ne

/-- Existence of a non-classical `((q - 3) / 2)`-MOQLS of odd prime-power order `q ≥ 7`. -/
theorem existsNonclassicalMOQLS_odd_prime_pow {q : ℕ} (hq : IsPrimePow q) (hodd : Odd q)
    (hq7 : 7 ≤ q) : QuantumLatinSquareOn.ExistsNonclassicalMOQLS ((q - 3) / 2) q := by
  obtain ⟨F, hF_orth, r₀, hr₀_nc, -⟩ := exists_moqls_odd_prime_pow hq hodd hq7
  exact (QuantumLatinSquareOn.existsNonclassicalMOQLS_def ((q - 3) / 2) q).mpr
    ⟨F, hF_orth, fun hCF ↦
      hr₀_nc ((QuantumLatinSquareOn.isClassicalFamily_iff_forall_isClassical.mp hCF) r₀)⟩

/-- Lower bound `(q - 3) / 2 ≤ maxNonclassicalMOQLS q` for every odd prime power `q ≥ 7`. -/
theorem odd_prime_pow_le_maxNonclassicalMOQLS {q : ℕ} (hq : IsPrimePow q) (hodd : Odd q)
    (hq7 : 7 ≤ q) : (q - 3) / 2 ≤ QuantumLatinSquareOn.maxNonclassicalMOQLS q :=
  QuantumLatinSquareOn.le_maxNonclassicalMOQLS (existsNonclassicalMOQLS_odd_prime_pow hq hodd hq7)

end Papers.arxiv_2607_12933

end
