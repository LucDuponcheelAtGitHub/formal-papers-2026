module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Su Gao, Tianhao Wang, "Strong Marker Sets for Arbitrary Generating Sets", arXiv:2606.15627,
https://arxiv.org/abs/2606.15627. Original paper copyright (c) 2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2606_15627.Polyhedra

import TauCeti.Analysis.Convex.Intrinsic

/-!
# Main Polyhedral Package Lemma, Facet Reduction, and $\ell^\infty$ Counterexamples

Formalization of Section 3.6 (Lemma 3.8, lines 684–830) from Su Gao and Tianhao Wang,
*Strong Marker Sets for Arbitrary Generating Sets* (`arXiv:2606.15627`), plus Section 4 helpers:

1. **Deduplication & hyperplane thickening**: `isNDimLeMHedron_of_normals_subset`,
   `thickening_of_hyperplane_polyhedron_specs`, `polyPackage_eq_polyhedronOfSpecs`.
2. **Minimal irredundant facet reduction**: `exists_irredundant_facets`.
3. **Explicit failures of Gao–Wang's `‖v‖_∞` displacement**:
   `not_mainpoly_supNorm_explicit_displacement` (`6D` `7`-facet simplex infimum `(3)` failure) and
   `not_mainpoly_supNorm_box_hausdorff` (`[0, 100]^{50}` Hausdorff `(3)` failure).
4. **Repaired Lemma 3.8 & witness**: `exists_mainpoly_packages` (`‖v‖_2` scaling,
   Hausdorff `(3)`, normal provenance) and `exists_two_dim_mainpoly_packages_witness`.

## Source correspondence

- `SMLAG.tex` (Section 3.6, lines 684–830):
  Lemma 3.8 (lines 691–720) and package assembly (lines 722–830).

## Formalization Notes

In Lemma 3.8 (`SMLAG.tex`, lines 700, 711–713, 740–753, 813–827), Gao and Wang scale facet
displacements and the `d`-bound using `‖v‖_∞` instead of `‖v‖_2` (`euclidNorm v`), omitting up to
a `√n` factor. Both infimum `(3)` (`not_mainpoly_supNorm_explicit_displacement`) and the Hausdorff
bound needed in Section 4 (`not_mainpoly_supNorm_box_hausdorff`) fail for the Step-1 explicit
`‖v‖_∞` displacement construction under all literal hypotheses; using `euclidNorm v` yields full
Hausdorff `(3)` (`exists_mainpoly_packages`).
-/

public section

namespace Papers.arxiv_2606_15627

open Set Metric Filter Topology
open scoped RealInnerProductSpace ENNReal BigOperators

/-! ### 1. Half-Space Deduplication and Thickening Helpers -/

section PolyhedronHelpers

private lemma inner_single_one {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ⟪x, EuclideanSpace.single i (1 : ℝ)⟫ = x i := by
  simpa using EuclideanSpace.inner_single_right (𝕜 := ℝ) i (1 : ℝ) x

private lemma one_le_euclidNorm_of_ne_zero {n : ℕ} {w : Fin n → ℤ} (hw : w ≠ 0) :
    1 ≤ ‖intToEuclid w‖ := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hw
  have hk1 : (1 : ℝ) ≤ |(w k : ℝ)| := by
    have : (1 : ℤ) ≤ |w k| := Int.one_le_abs hk
    exact_mod_cast this
  exact hk1.trans (by simpa [intToEuclid_apply, Real.norm_eq_abs] using
    PiLp.norm_apply_le (intToEuclid w) k)

private lemma intToEuclid_ne_zero_of_isPrimitive {n : ℕ} {u : Fin n → ℤ}
    (hu : IsPrimitiveIntVec u) : intToEuclid u ≠ 0 :=
  fun h0 ↦ (isPrimitiveIntVec_iff.mp hu).1 (intToEuclid_eq_zero_iff.mp h0)

private lemma isBounded_coord_image {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS : Bornology.IsBounded S) (i : Fin n) :
    Bornology.IsBounded ((fun y : EuclideanSpace ℝ (Fin n) ↦ y i) '' S) := by
  obtain ⟨R, hR⟩ :=
    (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin n))).mp hS
  refine (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mpr ⟨R, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
  exact (PiLp.norm_apply_le y i).trans
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hR hy)

private lemma not_isBounded_univ {n : ℕ} (hn : 1 ≤ n) :
    ¬ Bornology.IsBounded (Set.univ : Set (EuclideanSpace ℝ (Fin n))) := fun hbd ↦ by
  obtain ⟨R, hR⟩ :=
    (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin n))).mp hbd
  have hle : ‖(max R 0 + 1) • EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR (Set.mem_univ _)
  rw [norm_smul, Real.norm_of_nonneg (by positivity),
    show ‖EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)‖ = 1 by simp, mul_one] at hle
  linarith [le_max_left R 0]

private lemma le_dist_of_hyperplane_shift {n : ℕ} {h : HalfSpaceSpec n}
    {p y v_E : EuclideanSpace ℝ (Fin n)} (hp : p ∈ h.hyperplane) (hy : y ∈ h.toSet)
    (hv : 0 < ⟪v_E, h.normal⟫) {t c : ℝ} (hct : c ≤ t) :
    c * (⟪v_E, h.normal⟫ / ‖h.normal‖) ≤ dist (p + t • v_E) y := by
  have h1 : c * ⟪v_E, h.normal⟫ ≤ ⟪(p + t • v_E) - y, h.normal⟫ := by
    rw [show (p + t • v_E) - y = ((p - h.point) - (y - h.point)) + t • v_E by abel,
      inner_add_left, inner_sub_left, HalfSpaceSpec.mem_hyperplane.mp hp, zero_sub,
      real_inner_smul_left]
    have hy' : ⟪y - h.point, h.normal⟫ ≤ 0 := HalfSpaceSpec.mem_toSet.mp hy
    nlinarith [mul_le_mul_of_nonneg_right hct hv.le]
  rw [← mul_div_assoc, div_le_iff₀ (norm_pos_iff.mpr h.normal_ne)]
  exact h1.trans (by rw [dist_eq_norm]; exact real_inner_le_norm _ _)

private lemma normalizeIntVec_eq_self_of_stdBasis {n : ℕ} (i : Fin n) :
    normalizeIntVec (Combinatorics.Grid.stdBasisVec n i) =
      Combinatorics.Grid.stdBasisVec n i := by
  have hgcd : Finset.univ.gcd
      (fun j : Fin n ↦ (Combinatorics.Grid.stdBasisVec n i j).natAbs) = 1 := by
    refine Nat.dvd_one.mp ?_
    have hdvd := Finset.gcd_dvd
      (f := fun j : Fin n ↦ (Combinatorics.Grid.stdBasisVec n i j).natAbs) (Finset.mem_univ i)
    simpa using hdvd
  ext j; rw [normalizeIntVec_def, hgcd]; simp

private lemma normalizeIntVec_neg_eq_neg_of_stdBasis {n : ℕ} (i : Fin n) :
    normalizeIntVec (-Combinatorics.Grid.stdBasisVec n i) =
      -Combinatorics.Grid.stdBasisVec n i := by
  have hgcd : Finset.univ.gcd
      (fun j : Fin n ↦ ((-Combinatorics.Grid.stdBasisVec n i) j).natAbs) = 1 := by
    refine Nat.dvd_one.mp ?_
    have hdvd := Finset.gcd_dvd
      (f := fun j : Fin n ↦ ((-Combinatorics.Grid.stdBasisVec n i) j).natAbs) (Finset.mem_univ i)
    simpa using hdvd
  ext j; rw [normalizeIntVec_def, hgcd]; simp

private lemma mem_candidatePrimitiveNormals_mono {n : ℕ} {𝒩 W₁ W₂ : Set (Fin n → ℤ)}
    (hsub : W₁ ⊆ W₂) :
    candidatePrimitiveNormals 𝒩 W₁ ⊆ candidatePrimitiveNormals 𝒩 W₂ := by
  intro u hu; rw [candidatePrimitiveNormals_def] at hu ⊢
  rcases hu with ⟨hp, w₁, hw₁, w₂, hw₂, v, hv, hu₀⟩
  exact ⟨hp, w₁, hsub hw₁, w₂, hsub hw₂, v, hv, hu₀⟩

private lemma polyhedronOfSpecs_relInterior_hyperplane {n : ℕ} (h₀ : HalfSpaceSpec n)
    {B : Set (EuclideanSpace ℝ (Fin n))} (hBsub : B ⊆ h₀.hyperplane)
    (hB : IsPolyhedronDim (n - 1) B) :
    ∃ p₀ ∈ B, ∃ r₀ > 0, Metric.ball p₀ r₀ ∩ h₀.hyperplane ⊆ B := by
  obtain ⟨p₀, hp₀_int⟩ := hB.nonempty.intrinsicInterior hB.convex
  have hp₀_B : p₀ ∈ B := intrinsicInterior_subset hp₀_int
  have hvec_eq : vectorSpan ℝ B = vectorSpan ℝ h₀.hyperplane :=
    Submodule.eq_of_le_of_finrank_eq (vectorSpan_mono ℝ hBsub)
      (by rw [(isPolyhedronDim_iff.mp hB).2, h₀.finrank_vectorSpan_hyperplane])
  obtain ⟨r₀, hr₀, hr₀_ball⟩ :=
    Metric.eventually_nhds_iff.mp (TauCeti.mem_intrinsicInterior_iff_eventually.mp hp₀_int).2
  refine ⟨p₀, hp₀_B, r₀, hr₀, fun y ⟨hy_ball, hy_hyp⟩ ↦ hr₀_ball hy_ball ?_⟩
  have hvsub : y -ᵥ p₀ ∈ (affineSpan ℝ B).direction := by
    rw [direction_affineSpan, hvec_eq]; exact vsub_mem_vectorSpan ℝ hy_hyp (hBsub hp₀_B)
  simpa only [vsub_vadd] using
    AffineSubspace.vadd_mem_of_mem_direction hvsub (subset_affineSpan ℝ B hp₀_B)

/-- Deduplicating a bounded `n`-dimensional polyhedron's half-spaces by integer normal vector:
if every normal of `specs` belongs to `A_fin` (`A_fin.Nonempty`, `0 ∉ A_fin`), then
`polyhedronOfSpecs specs` is an `n`-dimensional `≤ A_fin.card`-hedron admitting a presentation of
length `A_fin.card` with normals in `A_fin`. -/
theorem isNDimLeMHedron_of_normals_subset {m' n : ℕ} {specs : Fin m' → HalfSpaceSpec n}
    {A_fin : Finset (Fin n → ℤ)} (hAne : A_fin.Nonempty)
    (hA0 : (0 : Fin n → ℤ) ∉ A_fin)
    (hnorm : ∀ r : Fin m', ∃ u ∈ A_fin, (specs r).normal = intToEuclid u)
    (hPne : (polyhedronOfSpecs specs).Nonempty)
    (hPbd : Bornology.IsBounded (polyhedronOfSpecs specs))
    (hPdim : Module.finrank ℝ (vectorSpan ℝ (polyhedronOfSpecs specs)) = n) :
    IsNDimLeMHedron A_fin.card (polyhedronOfSpecs specs) ∧
      ∃ specs' : Fin A_fin.card → HalfSpaceSpec n,
        polyhedronOfSpecs specs = polyhedronOfSpecs specs' ∧
        ∀ j : Fin A_fin.card, ∃ u ∈ A_fin, (specs' j).normal = intToEuclid u := by
  classical
  have hm' : 0 < m' := Nat.pos_of_ne_zero fun hm0 ↦ by
    subst hm0; obtain ⟨u₀, hu₀⟩ := hAne
    obtain ⟨k, _⟩ := Function.ne_iff.mp (fun h0 : u₀ = 0 ↦ hA0 (h0 ▸ hu₀))
    exact not_isBounded_univ k.pos ((by ext x; simp [polyhedronOfSpecs_def] :
      polyhedronOfSpecs specs = Set.univ) ▸ hPbd)
  let e : Fin A_fin.card ≃ A_fin := A_fin.equivFin.symm
  let S : (Fin n → ℤ) → Finset (Fin m') := fun u ↦
    Finset.univ.filter fun r : Fin m' ↦ (specs r).normal = intToEuclid u
  let pick : (Fin n → ℤ) → Fin m' := fun u ↦
    if hS : (S u).Nonempty then
      (Finset.exists_min_image (S u) (fun r ↦ ⟪(specs r).point, intToEuclid u⟫) hS).choose
    else ⟨0, hm'⟩
  let specs' : Fin A_fin.card → HalfSpaceSpec n := fun j ↦ specs (pick (e j).1)
  have hEq : polyhedronOfSpecs specs = polyhedronOfSpecs specs' := by
    ext x; simp only [mem_polyhedronOfSpecs]
    refine ⟨fun hx j ↦ hx _, fun hx r ↦ ?_⟩
    obtain ⟨u, huA, hur⟩ := hnorm r
    have hS_ne : (S u).Nonempty := ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hur⟩⟩
    have hspec :=
      (Finset.exists_min_image (S u) (fun r ↦ ⟪(specs r).point, intToEuclid u⟫) hS_ne).choose_spec
    have hxj := hx (e.symm ⟨u, huA⟩)
    dsimp only [specs', pick] at hxj
    rw [Equiv.apply_symm_apply, dite_eq_left hS_ne, (Finset.mem_filter.mp hspec.1).2,
      inner_sub_left, sub_nonpos] at hxj
    rw [hur, inner_sub_left, sub_nonpos]
    exact hxj.trans (hspec.2 r (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hur⟩))
  exact ⟨isNDimLeMHedron_iff.mpr ⟨isLeMHedron_iff.mpr ⟨hPne, hPbd, specs', hEq⟩, hPdim⟩,
    specs', hEq, fun j ↦ hnorm (pick (e j).1)⟩

/-- Thickening an `(n - 1)`-dimensional polyhedron `B = h₀.hyperplane ∩ polyhedronOfSpecs specs_B`
along an integer direction `v` satisfying `0 < ⟪intToEuclid v, h₀.normal⟫` by parameter
`0 < L` produces an `n`-dimensional `≤ (m_B + 2)`-hedron whose normals are primitive integer
vectors drawn from `{±normalizeIntVec w₀} ∪ candidatePrimitiveNormals {v} (W ∪ {w₀})`. -/
theorem thickening_of_hyperplane_polyhedron_specs {m_B n : ℕ} (_ : 1 ≤ n)
    {h₀ : HalfSpaceSpec n} {w₀ : Fin n → ℤ} (hw₀ : h₀.normal = intToEuclid w₀)
    {specs_B : Fin m_B → HalfSpaceSpec n} {W : Set (Fin n → ℤ)}
    (hW : ∀ r : Fin m_B, ∃ w ∈ W, (specs_B r).normal = intToEuclid w)
    (hB : IsPolyhedronDim (n - 1) (h₀.hyperplane ∩ polyhedronOfSpecs specs_B))
    {v : Fin n → ℤ} (hv_pos : 0 < ⟪intToEuclid v, h₀.normal⟫) {L : ℝ} (hL : 0 < L) :
    let B := h₀.hyperplane ∩ polyhedronOfSpecs specs_B
    let T := ⋃ (t : ℝ) (_ : 0 ≤ t ∧ t ≤ L), (fun x ↦ x + t • intToEuclid v) '' B
    ∃ specs_T : Fin (m_B + 2) → HalfSpaceSpec n,
      T = polyhedronOfSpecs specs_T ∧
      IsNDimLeMHedron (m_B + 2) T ∧
      ∀ r : Fin (m_B + 2), ∃ u : Fin n → ℤ,
        (specs_T r).normal = intToEuclid u ∧
        (u = normalizeIntVec w₀ ∨ u = -normalizeIntVec w₀ ∨
          u ∈ candidatePrimitiveNormals {v} (W ∪ {w₀})) := by
  classical
  let B := h₀.hyperplane ∩ polyhedronOfSpecs specs_B
  let v_E := intToEuclid v
  let T := ⋃ (t : ℝ) (_ : 0 ≤ t ∧ t ≤ L), (fun x ↦ x + t • v_E) '' B
  obtain ⟨p₀, hp₀_B, r₀, hr₀_pos, hr₀_ball⟩ :=
    polyhedronOfSpecs_relInterior_hyperplane h₀ inter_subset_left hB
  have hw₀_ne : w₀ ≠ 0 := fun h0 ↦ h₀.normal_ne (by rw [hw₀, h0, intToEuclid_zero])
  let g₀ := Finset.univ.gcd (fun k : Fin n ↦ (w₀ k).natAbs)
  have hg₀_pos : (0 : ℝ) < (g₀ : ℝ) := Nat.cast_pos.mpr (gcd_natAbs_pos_of_ne_zero hw₀_ne)
  let u_hi := normalizeIntVec w₀
  let u_lo := -normalizeIntVec w₀
  have hu_hi_prim : IsPrimitiveIntVec u_hi := isPrimitiveIntVec_normalizeIntVec hw₀_ne
  have hw₀_scale : h₀.normal = (g₀ : ℝ) • intToEuclid u_hi := by
    rw [hw₀, show (g₀ : ℝ) = ((g₀ : ℤ) : ℝ) by norm_cast, ← intToEuclid_smul]
    exact congrArg intToEuclid (gcd_smul_normalizeIntVec w₀).symm
  let hiSpec : HalfSpaceSpec n :=
    { point := h₀.point + L • v_E, normal := intToEuclid u_hi
      normal_ne := intToEuclid_ne_zero_of_isPrimitive hu_hi_prim }
  let loSpec : HalfSpaceSpec n :=
    { point := h₀.point, normal := intToEuclid u_lo
      normal_ne := intToEuclid_ne_zero_of_isPrimitive hu_hi_prim.neg }
  let α := ⟪v_E, h₀.normal⟫
  let tOf : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ⟪x - h₀.point, h₀.normal⟫ / α
  let πOf : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ x - tOf x • v_E
  have hπ_hyp : ∀ x, πOf x ∈ h₀.hyperplane := fun x ↦ by
    rw [HalfSpaceSpec.mem_hyperplane, show πOf x - h₀.point =
      (x - h₀.point) - tOf x • v_E by simp only [πOf]; abel, inner_sub_left,
      real_inner_smul_left, div_mul_cancel₀ _ hv_pos.ne', sub_self]
  have ht_shift : ∀ b t, b ∈ h₀.hyperplane → tOf (b + t • v_E) = t ∧ πOf (b + t • v_E) = b :=
    fun b t hb ↦ by
      have ht_eq : tOf (b + t • v_E) = t := by
        simp only [tOf, α, add_sub_right_comm, inner_add_left, HalfSpaceSpec.mem_hyperplane.mp hb,
          zero_add, real_inner_smul_left]
        exact mul_div_cancel_right₀ t hv_pos.ne'
      exact ⟨ht_eq, by simp [πOf, ht_eq]⟩
  have hT_char : ∀ x, x ∈ T ↔ (0 ≤ tOf x ∧ tOf x ≤ L) ∧
      ∀ r : Fin m_B, ⟪πOf x - (specs_B r).point, (specs_B r).normal⟫ ≤ 0 := fun x ↦ by
    constructor
    · rintro ⟨_, ⟨t, rfl⟩, _, ⟨⟨ht0, htL⟩, rfl⟩, b, hbB, rfl⟩
      obtain ⟨ht_eq, hπ_eq⟩ := ht_shift b t hbB.1
      rw [ht_eq, hπ_eq]; exact ⟨⟨ht0, htL⟩, mem_polyhedronOfSpecs.mp hbB.2⟩
    · rintro ⟨⟨ht0, htL⟩, hπ_specs⟩
      exact Set.mem_iUnion₂.mpr ⟨tOf x, ⟨ht0, htL⟩, πOf x,
        ⟨hπ_hyp x, mem_polyhedronOfSpecs.mpr hπ_specs⟩, by simp only [πOf]; abel⟩
  have hlo_iff : ∀ x, x ∈ loSpec.toSet ↔ 0 ≤ tOf x := fun x ↦ by
    rw [HalfSpaceSpec.mem_toSet]; dsimp only [loSpec, u_lo, tOf]
    rw [intToEuclid_neg, inner_neg_right, neg_nonpos,
      show ⟪x - h₀.point, intToEuclid u_hi⟫ = ⟪x - h₀.point, h₀.normal⟫ / (g₀ : ℝ) by
        rw [hw₀_scale, real_inner_smul_right, mul_div_cancel_left₀ _ hg₀_pos.ne'],
      le_div_iff₀ hg₀_pos, le_div_iff₀ hv_pos, zero_mul, zero_mul]
  have hhi_iff : ∀ x, x ∈ hiSpec.toSet ↔ tOf x ≤ L := fun x ↦ by
    rw [HalfSpaceSpec.mem_toSet, div_le_iff₀ hv_pos]
    have hcalc : (g₀ : ℝ) * ⟪x - hiSpec.point, hiSpec.normal⟫ =
        ⟪x - h₀.point, h₀.normal⟫ - L * α := by
      dsimp only [hiSpec]
      rw [show x - (h₀.point + L • v_E) = (x - h₀.point) - L • v_E by abel,
        ← real_inner_smul_right, ← hw₀_scale, inner_sub_left, real_inner_smul_left]
    exact ⟨fun h ↦ sub_nonpos.mp (hcalc ▸ mul_nonpos_of_nonneg_of_nonpos hg₀_pos.le h),
      fun h ↦ nonpos_of_mul_nonpos_right (hcalc.symm ▸ sub_nonpos.mpr h) hg₀_pos⟩
  let w_r : Fin m_B → Fin n → ℤ := fun r ↦ (hW r).choose
  let u₀ : Fin m_B → Fin n → ℤ := fun r ↦ rawCrossingNormal (w_r r) w₀ v
  let baseSpecs : Fin m_B → HalfSpaceSpec n := fun r ↦
    if hu₀ : u₀ r = 0 then loSpec else
      let s_r := (α * ⟪(specs_B r).point, intToEuclid (w_r r)⟫ -
        ⟪v_E, intToEuclid (w_r r)⟫ * ⟪h₀.point, h₀.normal⟫) / ‖intToEuclid (u₀ r)‖ ^ 2
      { point := s_r • intToEuclid (u₀ r)
        normal := intToEuclid (normalizeIntVec (u₀ r))
        normal_ne := intToEuclid_ne_zero_of_isPrimitive (isPrimitiveIntVec_normalizeIntVec hu₀) }
  have hbase_norm : ∀ r : Fin m_B, ∃ u : Fin n → ℤ, (baseSpecs r).normal = intToEuclid u ∧
      (u = u_hi ∨ u = u_lo ∨ u ∈ candidatePrimitiveNormals {v} (W ∪ {w₀})) := fun r ↦ by
    dsimp only [baseSpecs]; by_cases hu₀ : u₀ r = 0
    · rw [dite_eq_left hu₀]; exact ⟨u_lo, rfl, Or.inr (Or.inl rfl)⟩
    · rw [dite_eq_right hu₀]
      exact ⟨normalizeIntVec (u₀ r), rfl, Or.inr (Or.inr (by
        rw [candidatePrimitiveNormals_def]
        exact ⟨isPrimitiveIntVec_normalizeIntVec hu₀, w_r r, Or.inl (hW r).choose_spec.1,
          w₀, Or.inr rfl, v, rfl, hu₀, Or.inl rfl⟩))⟩
  have hbase_iff : ∀ r : Fin m_B, ∀ x, 0 ≤ tOf x → (x ∈ (baseSpecs r).toSet ↔
      ⟪πOf x - (specs_B r).point, (specs_B r).normal⟫ ≤ 0) := fun r x ht0 ↦ by
    have hw_r : (specs_B r).normal = intToEuclid (w_r r) := (hW r).choose_spec.2
    have hu₀_euc : intToEuclid (u₀ r) =
        α • intToEuclid (w_r r) - ⟪v_E, intToEuclid (w_r r)⟫ • h₀.normal := by
      ext k
      simp only [u₀, rawCrossingNormal_def, α, v_E, hw₀, smul_eq_mul, intToEuclid_sub,
        intToEuclid_smul, intToEuclid_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.inner_apply,
        RCLike.inner_apply, conj_trivial, Int.cast_mul, Int.cast_sum]
    dsimp only [baseSpecs]; by_cases hu₀ : u₀ r = 0
    · rw [dite_eq_left hu₀, hlo_iff]
      have hlin : α • intToEuclid (w_r r) = ⟪v_E, intToEuclid (w_r r)⟫ • h₀.normal :=
        sub_eq_zero.mp (hu₀_euc ▸ by rw [hu₀, intToEuclid_zero])
      have hπ_p₀ : ⟪πOf x - p₀, h₀.normal⟫ = 0 := by
        rw [show πOf x - p₀ = (πOf x - h₀.point) - (p₀ - h₀.point) by abel, inner_sub_left,
          HalfSpaceSpec.mem_hyperplane.mp (hπ_hyp x),
          HalfSpaceSpec.mem_hyperplane.mp hp₀_B.1, sub_zero]
      have hdiff : ⟪πOf x - p₀, (specs_B r).normal⟫ = 0 :=
        (mul_eq_zero.mp (by rw [hw_r, ← real_inner_smul_right, hlin, real_inner_smul_right,
          hπ_p₀, mul_zero])).resolve_left hv_pos.ne'
      rw [show πOf x - (specs_B r).point = (πOf x - p₀) + (p₀ - (specs_B r).point) by abel,
        inner_add_left, hdiff, zero_add]
      exact ⟨fun _ ↦ mem_polyhedronOfSpecs.mp hp₀_B.2 r, fun _ ↦ ht0⟩
    · rw [dite_eq_right hu₀, HalfSpaceSpec.mem_toSet]
      let g_r := Finset.univ.gcd (fun k : Fin n ↦ (u₀ r k).natAbs)
      have hg_r_pos : (0 : ℝ) < (g_r : ℝ) := Nat.cast_pos.mpr (gcd_natAbs_pos_of_ne_zero hu₀)
      have hu₀_scale : intToEuclid (u₀ r) = (g_r : ℝ) • intToEuclid (normalizeIntVec (u₀ r)) := by
        rw [show (g_r : ℝ) = ((g_r : ℤ) : ℝ) by norm_cast, ← intToEuclid_smul]
        exact congrArg intToEuclid (gcd_smul_normalizeIntVec (u₀ r)).symm
      have hu₀_norm_ne : ‖intToEuclid (u₀ r)‖ ^ 2 ≠ 0 :=
        pow_ne_zero 2 (norm_ne_zero_iff.mpr fun h0 ↦ hu₀ (intToEuclid_eq_zero_iff.mp h0))
      have hcalc : (g_r : ℝ) * ⟪x - (((α * ⟪(specs_B r).point, intToEuclid (w_r r)⟫ -
          ⟪v_E, intToEuclid (w_r r)⟫ * ⟪h₀.point, h₀.normal⟫) / ‖intToEuclid (u₀ r)‖ ^ 2) •
          intToEuclid (u₀ r)), intToEuclid (normalizeIntVec (u₀ r))⟫ =
          α * ⟪πOf x - (specs_B r).point, (specs_B r).normal⟫ := by
        rw [← real_inner_smul_right, ← hu₀_scale, inner_sub_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hu₀_norm_ne, hu₀_euc, inner_sub_right,
          real_inner_smul_right, real_inner_smul_right, hw_r,
          show πOf x - (specs_B r).point = (x - (specs_B r).point) - tOf x • v_E by
            simp only [πOf]; abel, inner_sub_left, real_inner_smul_left, mul_sub, inner_sub_left]
        dsimp only [tOf]
        have hα_ne : α ≠ 0 := hv_pos.ne'
        rw [show α * (⟪x - h₀.point, h₀.normal⟫ / α * ⟪v_E, intToEuclid (w_r r)⟫) =
            ⟪v_E, intToEuclid (w_r r)⟫ * (⟪x, h₀.normal⟫ - ⟪h₀.point, h₀.normal⟫) by
          rw [inner_sub_left]; field_simp [hα_ne]]
        ring
      exact ⟨fun h ↦ nonpos_of_mul_nonpos_right
        (hcalc ▸ mul_nonpos_of_nonneg_of_nonpos hg_r_pos.le h) hv_pos,
        fun h ↦ nonpos_of_mul_nonpos_right
          (hcalc.symm ▸ mul_nonpos_of_nonneg_of_nonpos hv_pos.le h) hg_r_pos⟩
  let specs_T : Fin (m_B + 2) → HalfSpaceSpec n :=
    Fin.snoc (Fin.snoc baseSpecs loSpec) hiSpec
  have hT_eq : T = polyhedronOfSpecs specs_T := by
    ext x
    rw [hT_char x, mem_polyhedronOfSpecs, Fin.forall_fin_succ', Fin.forall_fin_succ']
    simp only [specs_T, Fin.snoc_castSucc, Fin.snoc_last, ← HalfSpaceSpec.mem_toSet]
    exact ⟨fun ⟨⟨ht0, htL⟩, hb⟩ ↦
        ⟨⟨fun r ↦ (hbase_iff r x ht0).mpr (HalfSpaceSpec.mem_toSet.mp (hb r)),
          (hlo_iff x).mpr ht0⟩, (hhi_iff x).mpr htL⟩,
      fun ⟨⟨hb, hlo⟩, hhi⟩ ↦
        have ht0 := (hlo_iff x).mp hlo
        ⟨⟨ht0, (hhi_iff x).mp hhi⟩,
          fun r ↦ HalfSpaceSpec.mem_toSet.mpr ((hbase_iff r x ht0).mp (hb r))⟩⟩
  have hT_ne : T.Nonempty :=
    ⟨p₀, Set.mem_iUnion₂.mpr ⟨0, ⟨le_rfl, hL.le⟩, p₀, hp₀_B, by simp⟩⟩
  have hT_cpt : IsCompact T := by
    have heq : T = (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ p.2 + p.1 • v_E) ''
        (Set.Icc 0 L ×ˢ B) := by
      ext x; simp only [T, Set.mem_iUnion, Set.mem_image, Set.mem_prod, Set.mem_Icc, Prod.exists,
        exists_prop]
      exact ⟨fun ⟨t, ht, b, hb, h⟩ ↦ ⟨t, b, ⟨ht, hb⟩, h⟩,
        fun ⟨t, b, ⟨ht, hb⟩, h⟩ ↦ ⟨t, ht, b, hb, h⟩⟩
    rw [heq]; exact (isCompact_Icc.prod hB.isCompact).image (by fun_prop)
  have hT_int : (interior T).Nonempty := by
    let U : Set (EuclideanSpace ℝ (Fin n)) := {y | 0 < tOf y ∧ tOf y < L ∧ dist (πOf y) p₀ < r₀}
    have hcont_t : Continuous tOf :=
      ((continuous_id.sub continuous_const).inner continuous_const).div_const α
    have hU_open : IsOpen U := (isOpen_lt continuous_const hcont_t).inter ((isOpen_lt hcont_t
      continuous_const).inter (isOpen_lt ((continuous_id.sub (hcont_t.smul continuous_const)).dist
      continuous_const) continuous_const))
    have hx₀_U : p₀ + (L / 2) • v_E ∈ U := by
      obtain ⟨ht0, hπ0⟩ := ht_shift p₀ (L / 2) hp₀_B.1
      change 0 < tOf _ ∧ tOf _ < L ∧ dist (πOf _) p₀ < r₀
      rw [ht0, hπ0, dist_self]; exact ⟨half_pos hL, half_lt_self hL, hr₀_pos⟩
    have hU_sub : U ⊆ T := fun y ⟨hy0, hyL, hyd⟩ ↦ (hT_char y).mpr
      ⟨⟨hy0.le, hyL.le⟩, mem_polyhedronOfSpecs.mp
        (hr₀_ball ⟨by simpa [Metric.mem_ball] using hyd, hπ_hyp y⟩).2⟩
    exact ⟨p₀ + (L / 2) • v_E, interior_maximal hU_sub hU_open hx₀_U⟩
  refine ⟨specs_T, hT_eq, isNDimLeMHedron_iff_nonempty_interior_aux.mpr
    ⟨isLeMHedron_iff.mpr ⟨hT_ne, hT_cpt.isBounded, specs_T, hT_eq⟩, hT_int⟩, ?_⟩
  refine Fin.lastCases ⟨u_hi, by simp only [specs_T, Fin.snoc_last]; rfl, Or.inl rfl⟩
    (Fin.lastCases ⟨u_lo, by simp only [specs_T, Fin.snoc_castSucc, Fin.snoc_last]; rfl,
      Or.inr (Or.inl rfl)⟩ fun r₂ ↦ by simpa [specs_T] using hbase_norm r₂)

/-- Thickening an `(n - 1)`-dimensional polyhedron `B = polyhedronOfSpecs specs_B` lying in a
coordinate hyperplane `{x | x i = c}` along integer direction `v` (`v i ≠ 0`) with positive
height `H` produces `polyPackage B (intToEuclid v) i H` as an `n`-dimensional
`≤ (m_B + 2)`-hedron whose normals lie in
`{e_i, -e_i} ∪ candidatePrimitiveNormals {v} (W ∪ {e_i, -e_i})`. -/
theorem polyPackage_eq_polyhedronOfSpecs {m_B n : ℕ} (hn : 1 ≤ n) (i : Fin n) (c : ℝ)
    {specs_B : Fin m_B → HalfSpaceSpec n} {W : Set (Fin n → ℤ)}
    (hW : ∀ r : Fin m_B, ∃ w ∈ W, (specs_B r).normal = intToEuclid w)
    (hB_dim : IsPolyhedronDim (n - 1) (polyhedronOfSpecs specs_B))
    (hB_coord : ∀ x ∈ polyhedronOfSpecs specs_B, x i = c)
    {v : Fin n → ℤ} (hvi : v i ≠ 0) {H : ℝ} (hH : 0 < H) :
    let P := polyPackage (polyhedronOfSpecs specs_B) (intToEuclid v) i H
    ∃ specs_P : Fin (m_B + 2) → HalfSpaceSpec n,
      P = polyhedronOfSpecs specs_P ∧
      IsNDimLeMHedron (m_B + 2) P ∧
      ∀ r : Fin (m_B + 2), ∃ u : Fin n → ℤ,
        (specs_P r).normal = intToEuclid u ∧
        (u = Combinatorics.Grid.stdBasisVec n i ∨
          u = -Combinatorics.Grid.stdBasisVec n i ∨
          u ∈ candidatePrimitiveNormals {v}
            (W ∪ {Combinatorics.Grid.stdBasisVec n i, -Combinatorics.Grid.stdBasisVec n i})) := by
  let e_i := Combinatorics.Grid.stdBasisVec n i
  let w₀ := if 0 < v i then e_i else -e_i
  let h₀ : HalfSpaceSpec n :=
    { point := c • EuclideanSpace.single i (1 : ℝ), normal := intToEuclid w₀
      normal_ne := fun h0 ↦ by
        have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) h0
        dsimp only [w₀, e_i] at h1; split_ifs at h1 <;> simp at h1 }
  have hB_eq : h₀.hyperplane ∩ polyhedronOfSpecs specs_B = polyhedronOfSpecs specs_B :=
    inter_eq_right.mpr fun x hx ↦ by
      rw [HalfSpaceSpec.mem_hyperplane]; dsimp only [h₀, w₀, e_i]; split_ifs <;>
        simp [intToEuclid_stdBasisVec, inner_sub_left, inner_single_one, real_inner_smul_left,
          hB_coord x hx]
  have hv_pos : 0 < ⟪intToEuclid v, h₀.normal⟫ := by
    dsimp only [h₀, w₀, e_i]; split_ifs with hpos
    · rw [intToEuclid_stdBasisVec, inner_single_one, intToEuclid_apply]; exact_mod_cast hpos
    · rw [intToEuclid_neg, intToEuclid_stdBasisVec, inner_neg_right, inner_single_one,
        intToEuclid_apply]
      exact_mod_cast Int.neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hpos) hvi)
  have hL : 0 < H / |(intToEuclid v) i| :=
    div_pos hH (by rw [intToEuclid_apply, abs_pos]; exact Int.cast_ne_zero.mpr hvi)
  obtain ⟨specs_P, hP_eq, hP_ndim, hP_norms⟩ :=
    thickening_of_hyperplane_polyhedron_specs hn (h₀ := h₀) rfl hW (hB_eq.symm ▸ hB_dim) hv_pos hL
  rw [hB_eq, ← polyPackage_def] at hP_eq hP_ndim
  refine ⟨specs_P, hP_eq, hP_ndim, fun r ↦ ?_⟩
  obtain ⟨u, hu_eq, h1 | h2 | h3⟩ := hP_norms r
  · refine ⟨u, hu_eq, ?_⟩; dsimp only [w₀] at h1; split_ifs at h1
    · exact Or.inl (h1.trans (normalizeIntVec_eq_self_of_stdBasis i))
    · exact Or.inr (Or.inl (h1.trans (normalizeIntVec_neg_eq_neg_of_stdBasis i)))
  · refine ⟨u, hu_eq, ?_⟩; dsimp only [w₀] at h2; split_ifs at h2
    · exact Or.inr (Or.inl (h2.trans (congrArg Neg.neg (normalizeIntVec_eq_self_of_stdBasis i))))
    · exact Or.inl (h2.trans (by rw [normalizeIntVec_neg_eq_neg_of_stdBasis i, neg_neg]))
  · exact ⟨u, hu_eq, Or.inr (Or.inr (mem_candidatePrimitiveNormals_mono (Set.union_subset
      Set.subset_union_left
        (Set.singleton_subset_iff.mpr (by dsimp only [w₀, e_i]; split_ifs <;> simp))) h3))⟩

end PolyhedronHelpers

/-! ### 2. Minimal Irredundant Facet Reduction -/

section IrredundantFacets

/-- **Irredundant facet reduction**: every `n`-dimensional `≤ m`-hedron (`n, m ≥ 1`) admits a
nonempty minimal defining subset `J : Finset (Fin m)` of facets such that every `j ∈ J` cuts out
an `(n - 1)`-dimensional facet `F j` with nonempty relative interior in `(specs j).hyperplane`,
and every line in nonzero direction `v` crossing the polyhedron crosses an exit facet `F j` with
`j ∈ J` and `0 < ⟪v, (specs j).normal⟫`. -/
theorem exists_irredundant_facets {n m : ℕ} (hn : 1 ≤ n) (_ : 1 ≤ m)
    (specs : Fin m → HalfSpaceSpec n)
    (hR : IsNDimLeMHedron m (polyhedronOfSpecs specs)) :
    ∃ J : Finset (Fin m),
      J.Nonempty ∧
      polyhedronOfSpecs specs = ⋂ j ∈ J, (specs j).toSet ∧
      (∀ j ∈ J,
        let F := (specs j).hyperplane ∩ polyhedronOfSpecs specs
        IsPolyhedronDim (n - 1) F ∧
          ∃ p₀ ∈ F, ∃ r₀ > 0, Metric.ball p₀ r₀ ∩ (specs j).hyperplane ⊆ F) ∧
      (∀ v : EuclideanSpace ℝ (Fin n), v ≠ 0 →
        ∀ x : EuclideanSpace ℝ (Fin n), Crosses (polyhedronOfSpecs specs) v x →
          ∃ j ∈ J, 0 < ⟪v, (specs j).normal⟫ ∧
            Crosses ((specs j).hyperplane ∩ polyhedronOfSpecs specs) v x) := by
  classical
  let R' := polyhedronOfSpecs specs
  let S_set := Finset.univ.filter fun K : Finset (Fin m) ↦ (⋂ j ∈ K, (specs j).toSet) = R'
  obtain ⟨J, hJ_mem, hJ_min⟩ := Finset.exists_min_image S_set Finset.card ⟨Finset.univ,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by ext x; simp [R', polyhedronOfSpecs_def]⟩⟩
  have hJ_eq : R' = ⋂ j ∈ J, (specs j).toSet := (Finset.mem_filter.mp hJ_mem).2.symm
  have hJ_ne : J.Nonempty := by
    by_contra hJ_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hJ_empty
    exact not_isBounded_univ hn ((by simpa [hJ_empty] using hJ_eq.symm) ▸ hR.isBounded)
  have hJ_facets : ∀ j ∈ J,
      IsPolyhedronDim (n - 1) ((specs j).hyperplane ∩ R') ∧
        ∃ p₀ ∈ (specs j).hyperplane ∩ R', ∃ r₀ > 0,
          Metric.ball p₀ r₀ ∩ (specs j).hyperplane ⊆ (specs j).hyperplane ∩ R' := by
    intro j hj
    let K := J.erase j
    have hK_ne : (⋂ k ∈ K, (specs k).toSet) ≠ R' := fun heq ↦
      Nat.not_lt_of_ge (hJ_min K (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩))
        (Finset.card_erase_lt_of_mem hj)
    obtain ⟨x₁, hx₁_K, hx₁_notR⟩ : ∃ x₁ ∈ ⋂ k ∈ K, (specs k).toSet, x₁ ∉ R' := by
      by_contra hall; push Not at hall
      exact hK_ne (Subset.antisymm hall (hJ_eq ▸ Set.biInter_subset_biInter_left
        (Finset.erase_subset j J)))
    have hx₁_gt : 0 < ⟪x₁ - (specs j).point, (specs j).normal⟫ := by
      by_contra hle; push Not at hle; apply hx₁_notR; rw [hJ_eq, Set.mem_iInter₂]
      intro k hk; by_cases hkj : k = j
      · subst hkj; exact HalfSpaceSpec.mem_toSet.mpr hle
      · exact Set.mem_iInter₂.mp hx₁_K k (Finset.mem_erase.mpr ⟨hkj, hk⟩)
    obtain ⟨x₀, hx₀_int⟩ := hR.nonempty_interior
    have hx₀_lt : ∀ k : Fin m, ⟪x₀ - (specs k).point, (specs k).normal⟫ < 0 := by
      simpa [R', interior_polyhedronOfSpecs] using hx₀_int
    let a := ⟪x₀ - (specs j).point, (specs j).normal⟫
    let b := ⟪x₁ - (specs j).point, (specs j).normal⟫
    let t := (-a) / (b - a)
    have ht_pos : 0 < t := div_pos (neg_pos.mpr (hx₀_lt j)) (by linarith [hx₀_lt j])
    have ht_lt : t < 1 := (div_lt_one (by linarith [hx₀_lt j])).mpr (by linarith [hx₀_lt j])
    let p₀ := (1 - t) • x₀ + t • x₁
    have hp₀_sub : ∀ q, p₀ - q = (1 - t) • (x₀ - q) + t • (x₁ - q) := fun q ↦ by
      dsimp only [p₀]; rw [smul_sub, smul_sub, sub_smul, one_smul, sub_smul, one_smul]; abel
    have hp₀_hyp : p₀ ∈ (specs j).hyperplane := by
      rw [HalfSpaceSpec.mem_hyperplane, hp₀_sub, inner_add_left, real_inner_smul_left,
        real_inner_smul_left]
      change (1 - t) * a + t * b = 0
      dsimp only [t]; field_simp [(by linarith [hx₀_lt j] : b - a ≠ 0)]; ring
    have hp₀_K_int : ∀ k ∈ K, ⟪p₀ - (specs k).point, (specs k).normal⟫ < 0 := fun k hk ↦ by
      rw [hp₀_sub, inner_add_left, real_inner_smul_left, real_inner_smul_left]
      linarith [mul_neg_of_pos_of_neg (sub_pos.mpr ht_lt) (hx₀_lt k),
        mul_nonpos_of_nonneg_of_nonpos ht_pos.le
          (HalfSpaceSpec.mem_toSet.mp (Set.mem_iInter₂.mp hx₁_K k hk))]
    have hp₀_F : p₀ ∈ (specs j).hyperplane ∩ R' := ⟨hp₀_hyp, by
      rw [hJ_eq, Set.mem_iInter₂]; intro k hk; by_cases hkj : k = j
      · subst hkj; exact HalfSpaceSpec.mem_toSet.mpr (HalfSpaceSpec.mem_hyperplane.mp hp₀_hyp).le
      · exact HalfSpaceSpec.mem_toSet.mpr (hp₀_K_int k (Finset.mem_erase.mpr ⟨hkj, hk⟩)).le⟩
    obtain ⟨r₀, hr₀_pos, hr₀_ball⟩ := Metric.isOpen_iff.mp
      (K.finite_toSet.isOpen_biInter fun _ _ ↦ isOpen_interior) p₀
      (Set.mem_iInter₂.mpr fun k hk ↦ by rw [(specs k).interior_toSet]; exact hp₀_K_int k hk)
    have hball_sub : Metric.ball p₀ r₀ ∩ (specs j).hyperplane ⊆ (specs j).hyperplane ∩ R' := by
      rintro y ⟨hy_ball, hy_hyp⟩; refine ⟨hy_hyp, ?_⟩; rw [hJ_eq, Set.mem_iInter₂]
      intro k hk; by_cases hkj : k = j
      · subst hkj; exact HalfSpaceSpec.mem_toSet.mpr (HalfSpaceSpec.mem_hyperplane.mp hy_hyp).le
      · exact interior_subset
          (Set.mem_iInter₂.mp (hr₀_ball hy_ball) k (Finset.mem_erase.mpr ⟨hkj, hk⟩))
    have hF_vec :
        vectorSpan ℝ ((specs j).hyperplane ∩ R') = vectorSpan ℝ (specs j).hyperplane := by
      refine le_antisymm (vectorSpan_mono ℝ inter_subset_left) fun w hw ↦ ?_
      let ε := r₀ / (2 * (‖w‖ + 1))
      have hε_pos : 0 < ε := div_pos hr₀_pos (by positivity)
      have hw_orth : ⟪w, (specs j).normal⟫ = 0 := by
        rw [(specs j).vectorSpan_hyperplane,
          Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm] at hw
        exact hw
      have hpw_hyp : p₀ + ε • w ∈ (specs j).hyperplane := by
        rw [HalfSpaceSpec.mem_hyperplane, add_sub_right_comm, inner_add_left,
          HalfSpaceSpec.mem_hyperplane.mp hp₀_hyp, real_inner_smul_left, hw_orth, mul_zero,
          add_zero]
      have hpw_ball : p₀ + ε • w ∈ Metric.ball p₀ r₀ := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hε_pos.le]
        dsimp only [ε]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [norm_nonneg w, hr₀_pos]
      have hsmul : ε • w ∈ vectorSpan ℝ ((specs j).hyperplane ∩ R') := by
        simpa only [vsub_eq_sub, add_sub_cancel_left] using
          vsub_mem_vectorSpan ℝ (hball_sub ⟨hpw_ball, hpw_hyp⟩) hp₀_F
      simpa only [inv_smul_smul₀ hε_pos.ne'] using
        (vectorSpan ℝ ((specs j).hyperplane ∩ R')).smul_mem ε⁻¹ hsmul
    exact ⟨isPolyhedronDim_iff.mpr ⟨⟨m + 1, hR.isLeMHedron.face j ⟨p₀, hp₀_F⟩⟩,
      by rw [hF_vec]; exact (specs j).finrank_vectorSpan_hyperplane⟩,
      p₀, hp₀_F, r₀, hr₀_pos, hball_sub⟩
  refine ⟨J, hJ_ne, hJ_eq, hJ_facets, fun v hv x hx ↦ ?_⟩
  rcases crosses_iff.mp hx with ⟨a₀, ha₀⟩
  have hf_emb : Topology.IsClosedEmbedding (fun t : ℝ ↦ x + t • v) := by
    rw [show (fun t : ℝ ↦ x + t • v) = (· + x) ∘ fun t : ℝ ↦ t • v by ext; simp [add_comm]]
    exact (Homeomorph.addRight x).isClosedEmbedding.comp (isClosedEmbedding_smul_left hv)
  obtain ⟨t_max, ht_mem, ht_max⟩ :=
    (hf_emb.isCompact_preimage hR.isCompact).exists_isGreatest ⟨a₀, ha₀⟩
  by_contra hno; push Not at hno
  have hev : ∀ j ∈ J, ∀ᶠ t in 𝓝[>] t_max,
      ⟪(x + t • v) - (specs j).point, (specs j).normal⟫ ≤ 0 := fun j hj ↦ by
    rcases eq_or_lt_of_le (mem_polyhedronOfSpecs.mp ht_mem j) with heq | hlt
    · have hvj : ⟪v, (specs j).normal⟫ ≤ 0 := by
        by_contra hpos; push Not at hpos
        exact hno j hj hpos
          (crosses_iff.mpr ⟨t_max, HalfSpaceSpec.mem_hyperplane.mpr heq, ht_mem⟩)
      refine Filter.eventually_of_mem (self_mem_nhdsWithin (s := Ioi t_max)) fun t ht ↦ ?_
      rw [show x + t • v - (specs j).point =
        ((x + t_max • v) - (specs j).point) + (t - t_max) • v by rw [sub_smul]; abel,
        inner_add_left, heq, zero_add, real_inner_smul_left]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr (mem_Ioi.mp ht)).le hvj
    · have hcont : Continuous (fun t : ℝ ↦ ⟪(x + t • v) - (specs j).point, (specs j).normal⟫) :=
        ((continuous_const.add (continuous_id.smul continuous_const)).sub
          continuous_const).inner continuous_const
      exact ((hcont.continuousAt.eventually_lt continuousAt_const hlt).filter_mono
        (nhdsWithin_le_nhds (s := Ioi t_max))).mono fun _ ht ↦ ht.le
  obtain ⟨t, ht_gt, ht_all⟩ := (Filter.Eventually.and (self_mem_nhdsWithin (s := Ioi t_max))
    (Filter.eventually_all.mpr fun j ↦ Filter.eventually_imp_distrib_left.mpr (hev j))).exists
  have ht_R : x + t • v ∈ R' := by
    rw [hJ_eq, Set.mem_iInter₂]; exact fun j hj ↦ HalfSpaceSpec.mem_toSet.mpr (ht_all j hj)
  linarith [mem_Ioi.mp ht_gt, ht_max ht_R]

end IrredundantFacets

/-! ### 3. Failure of the `‖v‖_∞` Displacement Construction -/

section SupNormCounterexamples

private noncomputable def boxSpecs (n M : ℕ) : Fin (2 * n) → HalfSpaceSpec n := fun r ↦
  if hr : r.1 < n then
    let k : Fin n := ⟨r.1, hr⟩
    { point := (M : ℝ) • EuclideanSpace.single k (1 : ℝ)
      normal := EuclideanSpace.single k (1 : ℝ)
      normal_ne := fun h0 ↦ by
        have := congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x k) h0; simp at this }
  else
    let k : Fin n := ⟨r.1 - n, by omega⟩
    { point := 0, normal := -EuclideanSpace.single k (1 : ℝ)
      normal_ne := fun h0 ↦ by
        have := congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x k) h0; simp at this }

private lemma isIntNormal_boxSpecs (n M : ℕ) (r : Fin (2 * n)) :
    (boxSpecs n M r).IsIntNormal := by
  dsimp only [boxSpecs]; split_ifs with hr
  · exact HalfSpaceSpec.isIntNormal_iff_eq_intToEuclid.mpr
      ⟨Combinatorics.Grid.stdBasisVec n ⟨r.1, hr⟩, (intToEuclid_stdBasisVec _).symm⟩
  · exact HalfSpaceSpec.isIntNormal_iff_eq_intToEuclid.mpr
      ⟨-Combinatorics.Grid.stdBasisVec n ⟨r.1 - n, by omega⟩,
        by rw [intToEuclid_neg, intToEuclid_stdBasisVec]⟩

private lemma rectHull_zero_eq_boxSpecs {n M : ℕ} (hM : ∀ _ : Fin n, (0 : ℤ) ≤ (M : ℤ)) :
    rectHull ⟨fun _ ↦ 0, fun _ ↦ (M : ℤ), hM⟩ = polyhedronOfSpecs (boxSpecs n M) := by
  ext x; simp only [mem_rectHull_iff, mem_polyhedronOfSpecs]
  constructor
  · intro hx r; dsimp only [boxSpecs]; split_ifs with hr
    · rw [inner_sub_left, inner_single_one, real_inner_smul_left, inner_single_one,
        PiLp.single_eq_same, mul_one, sub_nonpos]
      simpa using (hx ⟨r.1, hr⟩).2
    · rw [sub_zero, inner_neg_right, inner_single_one, neg_nonpos]
      simpa using (hx ⟨r.1 - n, by omega⟩).1
  · intro hx k
    have hup := hx ⟨k.1, by omega⟩
    have hlo := hx ⟨n + k.1, by omega⟩
    dsimp only [boxSpecs] at hup hlo
    simp only [k.isLt, dite_true, show ¬ (n + k.1 < n) by omega, dite_false, inner_sub_left,
      inner_single_one, real_inner_smul_left, PiLp.single_eq_same, mul_one, sub_nonpos, sub_zero,
      inner_neg_right, neg_nonpos] at hup hlo
    have hsub : (⟨n + k.1 - n, by omega⟩ : Fin n) = k := Fin.ext (Nat.add_sub_cancel_left n k.1)
    exact ⟨by simpa using hsub ▸ hlo, by simpa using hup⟩

/-- **Infimum distance `(3)` failure of Gao–Wang's `‖v‖_∞` displacement construction**:
for `n = 6`, `m = 7`, `H = 1`, `d = 3000`, `t₀ = 1/10`, `v = (1, ..., 1)` (`‖v‖_∞ = 1`), and the
`7`-facet `6`-dimensional tilted simplex `R'`, all hypotheses hold and all `6` exit facets are
nonempty, yet the displaced `6`-th exit facet
`P₆' = F₅ + ((2 * 6 - 1) * d / (8 * 7 * ‖v‖_∞)) • v` and its package `polyPackage P₆' v 0 1`
satisfy `ENNReal.ofReal (d / 3) < setEuclidDist ... R'`. -/
theorem not_mainpoly_supNorm_explicit_displacement :
    ∃ (specs : Fin 7 → HalfSpaceSpec 6) (v : Fin 6 → ℤ) (d t₀ : ℝ),
      0 < d ∧ (0 < t₀ ∧ t₀ < 1) ∧ v 0 ≠ 0 ∧
      (∀ j : Fin 7, (specs j).IsIntNormal) ∧
      (∀ j : Fin 7, 0 < ⟪intToEuclid v, (specs j).normal⟫ →
        t₀ ≤ ⟪intToEuclid v, (specs j).normal⟫ / ‖(specs j).normal‖ ^ 2) ∧
      IsNDimLeMHedron 7 (polyhedronOfSpecs specs) ∧
      40 * (7 : ℝ) * (Descriptive.intVecSupNorm v : ℝ) ^ 2 * (1 : ℝ) < d * t₀ ∧
      (∀ j : Fin 6, ((specs j.castSucc).hyperplane ∩ polyhedronOfSpecs specs).Nonempty ∧
        0 < ⟪intToEuclid v, (specs j.castSucc).normal⟫) ∧
      let s : ℝ :=
        (2 * (6 : ℝ) - 1) * d / (8 * (7 : ℝ) * (Descriptive.intVecSupNorm v : ℝ))
      let P6' : Set (EuclideanSpace ℝ (Fin 6)) :=
        (fun x ↦ x + s • intToEuclid v) ''
          ((specs ⟨5, by decide⟩).hyperplane ∩ polyhedronOfSpecs specs)
      P6'.Nonempty ∧
      ENNReal.ofReal (d / 3) < setEuclidDist P6' (polyhedronOfSpecs specs) ∧
      ENNReal.ofReal (d / 3) <
        setEuclidDist (polyPackage P6' (intToEuclid v) 0 1) (polyhedronOfSpecs specs) := by
  let wVec : Fin 6 → Fin 6 → ℤ := fun j k ↦ if k = j then 9 else 10
  let w₆ : Fin 6 → ℤ := fun _ ↦ -1
  let v : Fin 6 → ℤ := fun _ ↦ 1
  let v_E := intToEuclid v
  have hwVec_ne : ∀ j : Fin 6, intToEuclid (wVec j) ≠ 0 := fun j h0 ↦ by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 6) ↦ x j) h0; simp [wVec] at this
  have hw₆_ne : intToEuclid w₆ ≠ 0 := fun h0 ↦ by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 6) ↦ x 0) h0; simp [w₆] at this
  let specs : Fin 7 → HalfSpaceSpec 6 := fun r ↦
    if hr : r.1 < 6 then
      { point := (50 : ℝ) • EuclideanSpace.single ⟨r.1, hr⟩ (1 : ℝ)
        normal := intToEuclid (wVec ⟨r.1, hr⟩), normal_ne := hwVec_ne ⟨r.1, hr⟩ }
    else { point := 0, normal := intToEuclid w₆, normal_ne := hw₆_ne }
  have hv_norm : (Descriptive.intVecSupNorm v : ℝ) = 1 := by
    have h1 : Descriptive.intVecSupNorm v = 1 := by rw [Descriptive.intVecSupNorm_def]; decide
    simp [h1]
  have hinner_w : ∀ j x, ⟪x, intToEuclid (wVec j)⟫ = 10 * (∑ k : Fin 6, x k) - x j := fun j x ↦ by
    rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial, intToEuclid_apply, wVec,
      Int.cast_ite, Int.cast_ofNat]
    rw [Finset.sum_congr rfl fun k _ ↦ show (if k = j then (9 : ℝ) else 10) * x k =
        10 * x k - if k = j then x k else 0 by split_ifs <;> ring,
      Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq']
    simp
  have hinner_w₆ : ∀ x, ⟪x, intToEuclid w₆⟫ = -∑ k : Fin 6, x k := fun x ↦ by
    rw [PiLp.inner_apply]; simp [w₆, Finset.sum_neg_distrib]
  have hpt : ∀ j : Fin 6,
      ⟪(50 : ℝ) • EuclideanSpace.single j (1 : ℝ), intToEuclid (wVec j)⟫ = 450 := fun j ↦ by
    rw [real_inner_smul_left, real_inner_comm, inner_single_one, intToEuclid_apply]
    simp [wVec]; norm_num
  have hmem_specs : ∀ x, x ∈ polyhedronOfSpecs specs ↔
      (∀ j : Fin 6, 10 * (∑ k : Fin 6, x k) - x j ≤ 450) ∧ 0 ≤ ∑ k : Fin 6, x k := fun x ↦ by
    rw [mem_polyhedronOfSpecs]; constructor
    · intro hx; refine ⟨fun j ↦ ?_, ?_⟩
      · have hxj := hx ⟨j.1, by omega⟩
        dsimp only [specs] at hxj; simp only [j.isLt, dite_true] at hxj
        rw [inner_sub_left, hpt j, hinner_w j x] at hxj; linarith
      · have hx6 := hx ⟨6, by decide⟩; dsimp only [specs] at hx6
        simp only [show ¬ ((6 : ℕ) < 6) by decide, dite_false, sub_zero, hinner_w₆ x] at hx6
        linarith
    · rintro ⟨hupper, hsum⟩ r; by_cases hr : r.1 < 6
      · dsimp only [specs]; simp only [hr, dite_true, inner_sub_left]
        rw [hpt ⟨r.1, hr⟩, hinner_w ⟨r.1, hr⟩ x]; linarith [hupper ⟨r.1, hr⟩]
      · have hr6 : r = ⟨6, by decide⟩ := Fin.ext (by have := r.isLt; dsimp; omega)
        subst hr6; dsimp only [specs]
        simp only [show ¬ ((6 : ℕ) < 6) by decide, dite_false, sub_zero, hinner_w₆ x]; linarith
  have hinner_v : ∀ j : Fin 6, ⟪v_E, intToEuclid (wVec j)⟫ = 59 := fun j ↦ by
    rw [hinner_w j v_E, show (∑ k : Fin 6, v_E k) = 6 by simp [v_E, v]]; simp [v_E, v]; norm_num
  have hnorm_w : ∀ j : Fin 6, ‖intToEuclid (wVec j)‖ ^ 2 = 581 := fun j ↦ by
    rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_congr rfl fun k _ ↦
      show (intToEuclid (wVec j) k : ℝ) ^ 2 = 100 - if k = j then (19 : ℝ) else 0 by
        simp only [intToEuclid_apply, wVec]; split_ifs <;> norm_num]
    simp [Finset.sum_sub_distrib]; norm_num
  have hR_bdd : Bornology.IsBounded (polyhedronOfSpecs specs) := by
    refine (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 6))).mpr
      ⟨√(6 * 2700 ^ 2), fun x hx ↦ ?_⟩
    obtain ⟨hupper, hsum0⟩ := (hmem_specs x).mp hx
    have hcoord_bd : ∀ j : Fin 6, |x j| ≤ 2700 := fun j ↦ by
      have hj := hupper j
      have hother : -2250 ≤ ∑ k ∈ Finset.univ.erase j, x k := by
        calc (-2250 : ℝ) = ∑ _k ∈ Finset.univ.erase j, (-450 : ℝ) := by
              simp [Finset.card_erase_of_mem (Finset.mem_univ j)]; norm_num
          _ ≤ ∑ k ∈ Finset.univ.erase j, x k := Finset.sum_le_sum fun k _ ↦ by linarith [hupper k]
      have hsplit := (Finset.add_sum_erase Finset.univ x (Finset.mem_univ j)).symm
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    exact Real.sqrt_le_sqrt (calc ∑ k : Fin 6, ‖x k‖ ^ 2
      _ ≤ ∑ _k : Fin 6, (2700 : ℝ) ^ 2 := Finset.sum_le_sum fun k _ ↦ by
          simpa [Real.norm_eq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hcoord_bd k) 2
      _ = 6 * 2700 ^ 2 := by simp)
  have hR_int : (interior (polyhedronOfSpecs specs)).Nonempty := ⟨v_E, by
    rw [interior_polyhedronOfSpecs]; intro r; by_cases hr : r.1 < 6
    · dsimp only [specs]; simp only [hr, dite_true, inner_sub_left]
      rw [hpt ⟨r.1, hr⟩, hinner_v ⟨r.1, hr⟩]; norm_num
    · have hr6 : r = ⟨6, by decide⟩ := Fin.ext (by have := r.isLt; dsimp; omega)
      subst hr6; dsimp only [specs]
      simp only [show ¬ ((6 : ℕ) < 6) by decide, dite_false, sub_zero, hinner_w₆ v_E]
      rw [show (∑ k : Fin 6, v_E k) = 6 by simp [v_E, v]]; norm_num⟩
  have hR_ndim : IsNDimLeMHedron 7 (polyhedronOfSpecs specs) :=
    isNDimLeMHedron_iff_nonempty_interior_aux.mpr
      ⟨isLeMHedron_iff.mpr ⟨⟨hR_int.choose, interior_subset hR_int.choose_spec⟩,
        hR_bdd, specs, rfl⟩, hR_int⟩
  have hfacets : ∀ j : Fin 6,
      ((specs j.castSucc).hyperplane ∩ polyhedronOfSpecs specs).Nonempty ∧
        0 < ⟪v_E, (specs j.castSucc).normal⟫ := fun j ↦ by
    let p_j : EuclideanSpace ℝ (Fin 6) := (9 : ℝ) • (v_E - EuclideanSpace.single j (1 : ℝ))
    have hp_coords : ∀ k : Fin 6, p_j k = if k = j then 0 else 9 := fun k ↦ by
      simp only [p_j, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply, v_E, intToEuclid_apply, v,
        Int.cast_one, PiLp.single_apply]; split_ifs <;> norm_num
    have hsum_pj : ∑ k : Fin 6, p_j k = 45 := by
      rw [Finset.sum_congr rfl fun k _ ↦ show p_j k = 9 - if k = j then (9 : ℝ) else 0 by
        rw [hp_coords k]; split_ifs <;> ring, Finset.sum_sub_distrib, Finset.sum_ite_eq']
      simp; norm_num
    have hp_hyp : p_j ∈ (specs j.castSucc).hyperplane := by
      rw [HalfSpaceSpec.mem_hyperplane]; dsimp only [specs]
      simp only [j.isLt, dite_true, Fin.val_castSucc, inner_sub_left]
      rw [hpt j, hinner_w j p_j, hsum_pj, hp_coords j]; simp; norm_num
    have hp_R : p_j ∈ polyhedronOfSpecs specs := (hmem_specs p_j).mpr ⟨fun k ↦ by
      rw [hsum_pj, hp_coords k]; split_ifs <;> norm_num, by rw [hsum_pj]; norm_num⟩
    have hnorm_pos : 0 < ⟪v_E, (specs j.castSucc).normal⟫ := by
      dsimp only [specs]; simp only [j.isLt, dite_true, Fin.val_castSucc, hinner_v j]; norm_num
    exact ⟨⟨p_j, hp_hyp, hp_R⟩, hnorm_pos⟩
  refine ⟨specs, v, 3000, 1 / 10, by norm_num, ⟨by norm_num, by norm_num⟩, by decide, ?_, ?_,
    hR_ndim, by rw [hv_norm]; norm_num, hfacets, ?_⟩
  · intro r; by_cases hr : r.1 < 6
    · exact HalfSpaceSpec.isIntNormal_iff_eq_intToEuclid.mpr ⟨wVec ⟨r.1, hr⟩, by simp [specs, hr]⟩
    · exact HalfSpaceSpec.isIntNormal_iff_eq_intToEuclid.mpr ⟨w₆, by simp [specs, hr]⟩
  · intro r hr_pos; by_cases hr : r.1 < 6
    · rw [show (specs r).normal = intToEuclid (wVec ⟨r.1, hr⟩) by simp [specs, hr],
        hinner_v ⟨r.1, hr⟩, hnorm_w ⟨r.1, hr⟩]; norm_num
    · have hr6 : r = ⟨6, by decide⟩ := Fin.ext (by have := r.isLt; dsimp; omega)
      subst hr6; dsimp only [specs] at hr_pos
      simp only [show ¬ ((6 : ℕ) < 6) by decide, dite_false] at hr_pos
      change 0 < ⟪v_E, intToEuclid w₆⟫ at hr_pos
      rw [hinner_w₆ v_E, show (∑ k : Fin 6, v_E k) = 6 by simp [v_E, v]] at hr_pos; linarith
  · intro s P6'
    have hs_eq : s = 11 * 3000 / 56 := by dsimp only [s]; rw [hv_norm]; norm_num
    obtain ⟨p₅, hp₅⟩ := (hfacets ⟨5, by decide⟩).1
    have hspec5 : (specs ⟨5, by decide⟩).normal = intToEuclid (wVec 5) := by simp [specs]
    have hpkg_ge : ENNReal.ofReal 1001 ≤
        setEuclidDist (polyPackage P6' v_E 0 1) (polyhedronOfSpecs specs) := by
      rw [ofReal_le_setEuclidDist_iff]; intro z hz y hy
      rcases mem_polyPackage.mp hz with ⟨τ, ⟨hτ0, _⟩, _, ⟨p, hpF, rfl⟩, rfl⟩
      rw [add_assoc, ← add_smul]
      have hstep := le_dist_of_hyperplane_shift hpF.1
        (HalfSpaceSpec.mem_toSet.mpr (mem_polyhedronOfSpecs.mp hy ⟨5, by decide⟩))
        (hfacets ⟨5, by decide⟩).2 (t := s + τ) (c := s) (by linarith)
      have hw5_lt : ‖(specs ⟨5, by decide⟩).normal‖ < 25 := by
        nlinarith [norm_nonneg (specs ⟨5, by decide⟩).normal,
          show ‖(specs ⟨5, by decide⟩).normal‖ ^ 2 < 25 ^ 2 by rw [hspec5, hnorm_w 5]; norm_num]
      have hpos : 0 < ‖(specs ⟨5, by decide⟩).normal‖ :=
        norm_pos_iff.mpr (specs ⟨5, by decide⟩).normal_ne
      have hle : 1001 ≤
          s * (⟪v_E, (specs ⟨5, by decide⟩).normal⟫ / ‖(specs ⟨5, by decide⟩).normal‖) := by
        rw [← mul_div_assoc, le_div_iff₀ hpos]
        have : s * ⟪v_E, (specs ⟨5, by decide⟩).normal⟫ = 11 * 3000 / 56 * 59 := by
          rw [hs_eq, hspec5, hinner_v 5]
        nlinarith
      exact hle.trans hstep
    have hP6'_sub : P6' ⊆ polyPackage P6' v_E 0 1 := fun q hq ↦
      mem_polyPackage.mpr ⟨0, ⟨le_rfl, by positivity⟩, q, hq, by simp⟩
    have hlt : ENNReal.ofReal ((3000 : ℝ) / 3) < ENNReal.ofReal 1001 :=
      (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
    exact ⟨⟨p₅ + s • v_E, p₅, hp₅, rfl⟩,
      hlt.trans_le (hpkg_ge.trans (setEuclidDist_mono hP6'_sub Subset.rfl)), hlt.trans_le hpkg_ge⟩

/-- **Hausdorff `(3)` failure on `[0, 100]^{50}`**: for `n = 50`, `m = 100`, `H = 1`, `d = 500000`,
`t₀ = 1/2`, `v = (1, ..., 1)`, and `R' = [0, 100]^{50}`, the shifted corner
`(100, ..., 100) + ((2 * 50 - 1) * d / (8 * 100 * ‖v‖_∞)) • v` lies in the displaced facet `P₅₀'`
and its package `polyPackage P₅₀' v 0 1`, at distance strictly greater than `d / 3` from `R'`. -/
theorem not_mainpoly_supNorm_box_hausdorff :
    let rect : Combinatorics.Grid.GenIntRect 50 := ⟨fun _ ↦ 0, fun _ ↦ 100, fun _ ↦ by norm_num⟩
    let R' := rectHull rect
    let v : Fin 50 → ℤ := fun _ ↦ 1
    let d : ℝ := 500000
    let t₀ : ℝ := 1 / 2
    ∃ (specs : Fin 100 → HalfSpaceSpec 50) (j₀ : Fin 100),
      R' = polyhedronOfSpecs specs ∧
      IsNDimLeMHedron 100 R' ∧
      (∀ j : Fin 100, (specs j).IsIntNormal) ∧
      (∀ j : Fin 100, 0 < ⟪intToEuclid v, (specs j).normal⟫ →
        t₀ ≤ ⟪intToEuclid v, (specs j).normal⟫ / ‖(specs j).normal‖ ^ 2) ∧
      40 * (100 : ℝ) * (Descriptive.intVecSupNorm v : ℝ) ^ 2 * (1 : ℝ) < d * t₀ ∧
      0 < ⟪intToEuclid v, (specs j₀).normal⟫ ∧
      let s : ℝ :=
        (2 * (50 : ℝ) - 1) * d / (8 * (100 : ℝ) * (Descriptive.intVecSupNorm v : ℝ))
      let P50' : Set (EuclideanSpace ℝ (Fin 50)) :=
        (fun x ↦ x + s • intToEuclid v) '' ((specs j₀).hyperplane ∩ R')
      ∃ q ∈ polyPackage P50' (intToEuclid v) 0 1,
        q ∈ P50' ∧ ENNReal.ofReal (d / 3) < setEuclidDist {q} R' := by
  intro rect R' v d t₀
  let specs := boxSpecs 50 100
  have hR_eq : R' = polyhedronOfSpecs specs := rectHull_zero_eq_boxSpecs _
  have hR : IsNDimLeMHedron 100 R' :=
    isNDimLeMHedron_rectHull (R := rect) fun _ ↦ by dsimp only [rect]; omega
  have hv_sup : (Descriptive.intVecSupNorm v : ℝ) = 1 := by
    have : Descriptive.intVecSupNorm v = 1 := by rw [Descriptive.intVecSupNorm_def]; decide
    simp [this]
  have hj₀_pos : 0 < ⟪intToEuclid v, (specs ⟨49, by decide⟩).normal⟫ := by
    dsimp only [specs, boxSpecs]; simp [inner_single_one, v]
  refine ⟨specs, ⟨49, by decide⟩, hR_eq, hR, isIntNormal_boxSpecs 50 100, ?_,
    by rw [hv_sup]; norm_num, hj₀_pos, ?_⟩
  · intro j hj; dsimp only [specs, boxSpecs] at hj ⊢; split_ifs at hj ⊢
    · rw [inner_single_one, intToEuclid_apply]; simp [v, t₀]; norm_num
    · rw [inner_neg_right, inner_single_one, intToEuclid_apply] at hj; simp [v] at hj; linarith
  · intro s P50'
    let p : EuclideanSpace ℝ (Fin 50) := intToEuclid (fun _ ↦ 100)
    have hp_R : p ∈ R' := mem_rectHull_iff.mpr fun k ↦ by simp [p, rect]
    have hp_hyp : p ∈ (specs ⟨49, by decide⟩).hyperplane := by
      rw [HalfSpaceSpec.mem_hyperplane]; dsimp only [specs, boxSpecs]
      simp [p, inner_sub_left, inner_single_one, real_inner_smul_left]
    let q := p + s • intToEuclid v
    have hq_P : q ∈ P50' := ⟨p, ⟨hp_hyp, hp_R⟩, rfl⟩
    have hq_pkg : q ∈ polyPackage P50' (intToEuclid v) 0 1 :=
      mem_polyPackage.mpr ⟨0, ⟨le_rfl, by simp [v]⟩, q, hq_P, by simp⟩
    have hs_val : s = 61875 := by dsimp only [s, d]; rw [hv_sup]; norm_num
    have hset_ge : ENNReal.ofReal 400000 ≤ setEuclidDist {q} R' := by
      rw [ofReal_le_setEuclidDist_iff]; intro z hz y hy
      rw [Set.mem_singleton_iff.mp hz, dist_eq_norm, EuclideanSpace.norm_eq]
      have hy_le : ∀ k : Fin 50, s ≤ q k - y k := fun k ↦ by
        have hyk := (mem_rectHull_iff.mp hy k).2
        simp only [q, p, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, intToEuclid_apply,
          Int.cast_ofNat, Int.cast_one, mul_one, v, rect] at hyk ⊢
        linarith
      calc (400000 : ℝ) = √((400000 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ √(∑ k : Fin 50, ‖(q - y) k‖ ^ 2) := Real.sqrt_le_sqrt (calc (400000 : ℝ) ^ 2
            _ ≤ ∑ _k : Fin 50, s ^ 2 := by simp [hs_val]; norm_num
            _ ≤ ∑ k : Fin 50, ‖(q - y) k‖ ^ 2 := Finset.sum_le_sum fun k _ ↦ by
                rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
                exact sq_le_sq' (by rw [hs_val]; linarith [hy_le k]) (hy_le k))
    have hlt : ENNReal.ofReal (d / 3) < ENNReal.ofReal 400000 :=
      (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by dsimp only [d]; norm_num)
    exact ⟨q, hq_pkg, hq_P, hlt.trans_le hset_ge⟩

end SupNormCounterexamples

/-! ### 4. Repaired Main Polyhedral Lemma and Non-Vacuity Witness -/

section MainPolyTheorem

private noncomputable def translateHalfSpace {n : ℕ} (u : EuclideanSpace ℝ (Fin n))
    (h : HalfSpaceSpec n) : HalfSpaceSpec n where
  point := h.point + u
  normal := h.normal
  normal_ne := h.normal_ne

private lemma mem_translateHalfSpace_toSet {n : ℕ} {u x : EuclideanSpace ℝ (Fin n)}
    {h : HalfSpaceSpec n} : x + u ∈ (translateHalfSpace u h).toSet ↔ x ∈ h.toSet := by
  simp only [HalfSpaceSpec.mem_toSet, translateHalfSpace, add_sub_add_right_eq_sub]

private lemma mem_translateHalfSpace_hyperplane {n : ℕ} {u x : EuclideanSpace ℝ (Fin n)}
    {h : HalfSpaceSpec n} : x + u ∈ (translateHalfSpace u h).hyperplane ↔ x ∈ h.hyperplane := by
  simp only [HalfSpaceSpec.mem_hyperplane, translateHalfSpace, add_sub_add_right_eq_sub]

private lemma isPolyhedronDim_translate {n k : ℕ} {B : Set (EuclideanSpace ℝ (Fin n))}
    (hB : IsPolyhedronDim k B) (u : EuclideanSpace ℝ (Fin n)) :
    IsPolyhedronDim k ((fun y ↦ y + u) '' B) := by
  obtain ⟨⟨m, hm⟩, hdim⟩ := isPolyhedronDim_iff.mp hB
  obtain ⟨hne, hbd, specs, rfl⟩ := isLeMHedron_iff.mp hm
  refine isPolyhedronDim_iff.mpr ⟨⟨m, isLeMHedron_iff.mpr
    ⟨hne.image _, ?_, fun j ↦ translateHalfSpace u (specs j), ?_⟩⟩, ?_⟩
  · obtain ⟨R, hR⟩ :=
      (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin n))).mp hbd
    refine (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin n))).mpr
      ⟨R + ‖u‖, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have hyR : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hy
    simpa [Metric.mem_closedBall, dist_zero_right] using (norm_add_le y u).trans (by linarith)
  · ext x; simp only [Set.mem_image, mem_polyhedronOfSpecs, translateHalfSpace]
    exact ⟨fun ⟨y, hy, hyx⟩ j ↦ by simpa [← hyx] using hy j, fun hx ↦ ⟨x - u, fun j ↦ by
      simpa [show (x - u) - (specs j).point = x - ((specs j).point + u) by abel] using hx j,
      sub_add_cancel x u⟩⟩
  · have hvec : vectorSpan ℝ ((fun y ↦ y + u) '' polyhedronOfSpecs specs) =
        vectorSpan ℝ (polyhedronOfSpecs specs) := by
      let f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y ↦ y + u
      refine le_antisymm ?_ ?_
      · rw [vectorSpan_def, Submodule.span_le]
        rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
        have hsub : (x + u) -ᵥ (y + u) = x -ᵥ y := by
          simp only [vsub_eq_sub, add_sub_add_right_eq_sub]
        dsimp only
        rw [hsub]
        exact vsub_mem_vectorSpan ℝ hx hy
      · rw [vectorSpan_def, Submodule.span_le]
        rintro _ ⟨x, hx, y, hy, rfl⟩
        have hsub : x -ᵥ y = f x -ᵥ f y := by
          simp only [f, vsub_eq_sub, add_sub_add_right_eq_sub]
        dsimp only
        rw [hsub]
        exact vsub_mem_vectorSpan ℝ (Set.mem_image_of_mem f hx) (Set.mem_image_of_mem f hy)
    rw [hvec, hdim]

/-- **Repaired main polyhedral lemma**: replacing `‖v‖_∞` with `euclidNorm v` (`‖v‖_2`) in
`40 * m * (euclidNorm v) ^ 2 * H < d * t₀` and the facet-displacement parameter
`d / (8 * m * euclidNorm v)` produces `K` `(n - 1)`-dimensional cross-sectional polyhedra `B k`
(`1 ≤ K`) lying in coordinate hyperplanes `x i = c_k` with tracked primitive normals from
`candidatePrimitiveNormals`, satisfying pairwise package separation `(2)`, Hausdorff and lower
distance bounds `(3)` to `R'`, coordinate-diameter bounds `(4)`, and crossing coverage `(5)`. -/
theorem exists_mainpoly_packages {n m H : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hH : 1 ≤ H)
    {d t₀ : ℝ} (hd : 0 < d) (ht₀ : 0 < t₀ ∧ t₀ < 1) (i : Fin n)
    {v : Fin n → ℤ} (hvi : v i ≠ 0) {specs : Fin m → HalfSpaceSpec n}
    (hInt : ∀ j : Fin m, (specs j).IsIntNormal)
    (ht₀_min : ∀ j : Fin m, 0 < ⟪intToEuclid v, (specs j).normal⟫ →
      t₀ ≤ ⟪intToEuclid v, (specs j).normal⟫ / ‖(specs j).normal‖ ^ 2)
    (hR : IsNDimLeMHedron m (polyhedronOfSpecs specs))
    (hd_cond : 40 * (m : ℝ) * (euclidNorm v) ^ 2 * (H : ℝ) < d * t₀) :
    ∃ (K : ℕ) (B : Fin K → Set (EuclideanSpace ℝ (Fin n))),
      1 ≤ K ∧
      (K : ℝ) ≤ (m : ℝ) * ↑(Nat.ceil (8 * (m : ℝ) *
        Metric.diam ((fun y : EuclideanSpace ℝ (Fin n) ↦ y i) '' polyhedronOfSpecs specs) *
          euclidNorm v / d + 1)) ∧
      (∀ k : Fin K, IsPolyhedronDim (n - 1) (B k)) ∧
      (∀ k : Fin K, ∃ c : ℝ, ∀ x ∈ B k, x i = c) ∧
      (∀ k : Fin K, ∃ (m_k : ℕ) (sk : Fin m_k → HalfSpaceSpec n),
        B k = polyhedronOfSpecs sk ∧
        ∀ r : Fin m_k, ∃ u : Fin n → ℤ,
          (sk r).normal = intToEuclid u ∧
          (u = Combinatorics.Grid.stdBasisVec n i ∨
            u = -Combinatorics.Grid.stdBasisVec n i ∨
            (∃ w, (∃ j : Fin m, (specs j).normal = intToEuclid w) ∧
              (u = normalizeIntVec w ∨ u = -normalizeIntVec w)) ∨
            u ∈ candidatePrimitiveNormals {v}
              {w | ∃ j : Fin m, (specs j).normal = intToEuclid w})) ∧
      (∀ k₁ k₂ : Fin K, k₁ ≠ k₂ →
        ENNReal.ofReal (d * t₀ / (10 * (m : ℝ) * euclidNorm v)) ≤
          setEuclidDist (polyPackage (B k₁) (intToEuclid v) i (H : ℝ))
            (polyPackage (B k₂) (intToEuclid v) i (H : ℝ))) ∧
      (∀ k : Fin K,
        ENNReal.ofReal (d * t₀ / (10 * (m : ℝ) * euclidNorm v)) ≤
          setEuclidDist (polyPackage (B k) (intToEuclid v) i (H : ℝ))
            (polyhedronOfSpecs specs) ∧
        ∀ x ∈ polyPackage (B k) (intToEuclid v) i (H : ℝ),
          setEuclidDist {x} (polyhedronOfSpecs specs) ≤ ENNReal.ofReal (d / 3)) ∧
      (∀ k : Fin K, ∀ i' : Fin n,
        Metric.diam ((fun y : EuclideanSpace ℝ (Fin n) ↦ y i') '' B k) ≤
          Metric.diam ((fun y : EuclideanSpace ℝ (Fin n) ↦ y i') '' polyhedronOfSpecs specs) +
            d / (8 * (m : ℝ))) ∧
      (∀ x : EuclideanSpace ℝ (Fin n),
        Crosses (polyhedronOfSpecs specs) (intToEuclid v) x →
          ∃ k : Fin K, Crosses (B k) (intToEuclid v) x) := by
  classical
  let R' := polyhedronOfSpecs specs
  let v_E := intToEuclid v
  let π_i : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ y i
  have hv_ne : v ≠ 0 := fun h0 ↦ hvi (by simp [h0])
  have hv_E_ne : v_E ≠ 0 := fun h0 ↦ hv_ne (intToEuclid_eq_zero_iff.mp h0)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  have hvi_ge_one : (1 : ℝ) ≤ |(v i : ℝ)| := by exact_mod_cast Int.one_le_abs hvi
  have hvi_pos : (0 : ℝ) < |(v i : ℝ)| := by linarith
  have hv_norm_eq : euclidNorm v = ‖v_E‖ := euclidNorm_def v
  have hv_norm_ge_one : (1 : ℝ) ≤ ‖v_E‖ := one_le_euclidNorm_of_ne_zero hv_ne
  have hv_norm_pos : 0 < ‖v_E‖ := by linarith
  let W₀ : Set (Fin n → ℤ) := {w | ∃ j : Fin m, (specs j).normal = intToEuclid w}
  have hW₀ : ∀ j : Fin m, ∃ w ∈ W₀, (specs j).normal = intToEuclid w := fun j ↦ by
    obtain ⟨w, hw⟩ := HalfSpaceSpec.isIntNormal_iff_eq_intToEuclid.mp (hInt j)
    exact ⟨w, ⟨j, hw⟩, hw⟩
  have hnorm_ge_one : ∀ j : Fin m, 1 ≤ ‖(specs j).normal‖ := fun j ↦ by
    obtain ⟨w, _, hw⟩ := hW₀ j
    rw [hw]
    exact one_le_euclidNorm_of_ne_zero fun h0 ↦ (specs j).normal_ne (by rw [hw, h0,
      intToEuclid_zero])
  have ht₀_orth : ∀ j : Fin m, 0 < ⟪v_E, (specs j).normal⟫ →
      t₀ ≤ ⟪v_E, (specs j).normal⟫ / ‖(specs j).normal‖ := fun j hj ↦ by
    have hne : ‖(specs j).normal‖ ≠ 0 := norm_ne_zero_iff.mpr (specs j).normal_ne
    calc t₀ ≤ ⟪v_E, (specs j).normal⟫ / ‖(specs j).normal‖ ^ 2 := ht₀_min j hj
      _ ≤ (⟪v_E, (specs j).normal⟫ / ‖(specs j).normal‖ ^ 2) * ‖(specs j).normal‖ :=
          le_mul_of_one_le_right (div_nonneg hj.le (sq_nonneg _)) (hnorm_ge_one j)
      _ = ⟪v_E, (specs j).normal⟫ / ‖(specs j).normal‖ := by field_simp
  obtain ⟨J, _, _, hJ_facets, hJ_cross⟩ := exists_irredundant_facets hn hm specs hR
  let J_exit := J.filter fun j ↦ 0 < ⟪v_E, (specs j).normal⟫
  have hJ_exit_ne : J_exit.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hR.nonempty
    obtain ⟨j, hjJ, hjpos, _⟩ := hJ_cross v_E hv_E_ne x₀ (crosses_iff.mpr ⟨0, by simpa using hx₀⟩)
    exact ⟨j, Finset.mem_filter.mpr ⟨hjJ, hjpos⟩⟩
  let m'' := J_exit.card
  have hm''_pos : 0 < m'' := hJ_exit_ne.card_pos
  have hm''_le : m'' ≤ m := (Finset.card_le_univ J_exit).trans_eq (Fintype.card_fin m)
  let e_exit : Fin m'' ≃ J_exit := J_exit.equivFin.symm
  let j_idx : Fin m'' → Fin m := fun r ↦ (e_exit r).1
  have hj_exit : ∀ r : Fin m'', j_idx r ∈ J ∧ 0 < ⟪v_E, (specs (j_idx r)).normal⟫ := fun r ↦
    Finset.mem_filter.mp (e_exit r).2
  let F_face : Fin m'' → Set (EuclideanSpace ℝ (Fin n)) :=
    fun r ↦ (specs (j_idx r)).hyperplane ∩ R'
  let δ := d / (8 * (m : ℝ) * ‖v_E‖)
  have hδ_pos : 0 < δ := by positivity
  let s_shift : Fin m'' → ℝ := fun r ↦ (2 * (r.1 : ℝ) + 1) * δ
  let P' : Fin m'' → Set (EuclideanSpace ℝ (Fin n)) :=
    fun r ↦ (fun y ↦ y + s_shift r • v_E) '' F_face r
  have hP'_eq : ∀ r : Fin m'',
      P' r = (translateHalfSpace (s_shift r • v_E) (specs (j_idx r))).hyperplane ∩
        polyhedronOfSpecs (fun k ↦ translateHalfSpace (s_shift r • v_E) (specs k)) := fun r ↦ by
    ext x; simp only [P', F_face, Set.mem_image, Set.mem_inter_iff]
    constructor
    · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
      refine ⟨mem_translateHalfSpace_hyperplane.mpr hy1, mem_polyhedronOfSpecs.mpr fun k ↦ ?_⟩
      exact HalfSpaceSpec.mem_toSet.mp
        (mem_translateHalfSpace_toSet.mpr
          (HalfSpaceSpec.mem_toSet.mpr (mem_polyhedronOfSpecs.mp hy2 k)))
    · rintro ⟨hx1, hx2⟩
      refine ⟨x - s_shift r • v_E, ⟨(mem_translateHalfSpace_hyperplane (u := s_shift r • v_E)).mp
        (by rwa [sub_add_cancel]), mem_polyhedronOfSpecs.mpr fun k ↦ ?_⟩, sub_add_cancel _ _⟩
      have hkx := mem_polyhedronOfSpecs.mp hx2 k; dsimp only [translateHalfSpace] at hkx
      rwa [show x - ((specs k).point + s_shift r • v_E) =
        (x - s_shift r • v_E) - (specs k).point by abel] at hkx
  let Q : Fin m'' → Set (EuclideanSpace ℝ (Fin n)) := fun r ↦
    ⋃ (t : ℝ) (_ : 0 ≤ t ∧ t ≤ δ), (fun x ↦ x + t • v_E) '' P' r
  have hQ_pkg : ∀ r : Fin m'', ∃ specs_Q : Fin (m + 2) → HalfSpaceSpec n,
      Q r = polyhedronOfSpecs specs_Q ∧ IsNDimLeMHedron (m + 2) (Q r) ∧
      ∀ idx : Fin (m + 2), ∃ u : Fin n → ℤ, (specs_Q idx).normal = intToEuclid u ∧
        (u = normalizeIntVec (hW₀ (j_idx r)).choose ∨
          u = -normalizeIntVec (hW₀ (j_idx r)).choose ∨
          u ∈ candidatePrimitiveNormals {v} W₀) := fun r ↦ by
    have hP'_dim : IsPolyhedronDim (n - 1) (P' r) :=
      isPolyhedronDim_translate (hJ_facets (j_idx r) (hj_exit r).1).1 (s_shift r • v_E)
    obtain ⟨specs_Q, hQ_eq, hQ_ndim, hQ_norms⟩ := thickening_of_hyperplane_polyhedron_specs hn
      (h₀ := translateHalfSpace (s_shift r • v_E) (specs (j_idx r)))
      (specs_B := fun k ↦ translateHalfSpace (s_shift r • v_E) (specs k))
      (hW₀ (j_idx r)).choose_spec.2 hW₀ (hP'_eq r ▸ hP'_dim) (hj_exit r).2 hδ_pos
    rw [← hP'_eq r] at hQ_eq hQ_ndim
    rw [Set.union_eq_self_of_subset_right
      (Set.singleton_subset_iff.mpr (hW₀ (j_idx r)).choose_spec.1)] at hQ_norms
    exact ⟨specs_Q, hQ_eq, hQ_ndim, hQ_norms⟩
  choose specs_Q hQ_eq hQ_ndim hQ_norms using hQ_pkg
  let d_slice := δ * |(v i : ℝ)|
  have hd_slice_pos : 0 < d_slice := mul_pos hδ_pos hvi_pos
  have hQ_slice : ∀ r : Fin m'', ∀ x ∈ polyhedronOfSpecs (specs_Q r), d_slice ≤ Metric.diam
      (π_i '' {y ∈ polyhedronOfSpecs (specs_Q r) | ∃ a : ℝ, y = x + a • v_E}) := fun r x hx ↦ by
    rw [← hQ_eq r] at hx ⊢
    rcases hx with ⟨_, ⟨t₀', rfl⟩, _, ⟨_, rfl⟩, p', hp'_P, rfl⟩
    have hy₀_Q : p' ∈ Q r := Set.mem_iUnion₂.mpr ⟨0, ⟨le_rfl, hδ_pos.le⟩, p', hp'_P, by simp⟩
    have hy₁_Q : p' + δ • v_E ∈ Q r :=
      Set.mem_iUnion₂.mpr ⟨δ, ⟨hδ_pos.le, le_rfl⟩, p', hp'_P, rfl⟩
    have hdist : d_slice ≤ dist ((p' + δ • v_E) i) (p' i) := by
      rw [Real.dist_eq]; simp [abs_mul, abs_of_pos hδ_pos, v_E, d_slice]
    exact hdist.trans (Metric.dist_le_diam_of_mem
      ((isBounded_coord_image (hQ_ndim r).isBounded i).subset (Set.image_mono fun _ h ↦ h.1))
      ⟨_, ⟨hy₁_Q, δ - t₀', by simp [sub_smul]⟩, rfl⟩ ⟨_, ⟨hy₀_Q, -t₀', by simp⟩, rfl⟩)
  have hQ_layers : ∀ r : Fin m'', _ := fun r ↦ exists_polyhedron_layers_subset hn hd_slice_pos i
    (by rw [intToEuclid_apply]; exact Int.cast_ne_zero.mpr hvi) (hQ_eq r ▸ hQ_ndim r) (hQ_slice r)
  let K_r : Fin m'' → ℕ := fun r ↦ Nat.ceil ((sSup (π_i '' polyhedronOfSpecs (specs_Q r)) -
    sInf (π_i '' polyhedronOfSpecs (specs_Q r))) / d_slice)
  let E_r : (r : Fin m'') → Fin (K_r r) → Set (EuclideanSpace ℝ (Fin n)) :=
    fun r ↦ (hQ_layers r).choose
  let c_r : (r : Fin m'') → Fin (K_r r) → ℝ := fun r ↦ (hQ_layers r).choose_spec.choose
  let hE := fun r ↦ (hQ_layers r).choose_spec.choose_spec
  have hE_eq : ∀ r q, E_r r q = {x ∈ Q r | x i = c_r r q} := fun r q ↦ hQ_eq r ▸ (hE r).1 q
  have hQ_mem : ∀ r x, x ∈ Q r ↔ ∃ p ∈ F_face r, ∃ t : ℝ, (0 ≤ t ∧ t ≤ δ) ∧
      x = p + (s_shift r + t) • v_E := fun r x ↦ by
    simp only [Q, P', Set.mem_iUnion, Set.mem_image, exists_prop]
    constructor
    · rintro ⟨t, ht, _, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨p, hp, t, ht, by rw [add_assoc, ← add_smul]⟩
    · rintro ⟨p, hp, t, ht, rfl⟩
      exact ⟨t, ht, p + s_shift r • v_E, ⟨p, hp, rfl⟩, by rw [add_assoc, ← add_smul]⟩
  have hQ_diam : ∀ r : Fin m'', ∀ i' : Fin n,
      Metric.diam ((fun y : EuclideanSpace ℝ (Fin n) ↦ y i') '' Q r) ≤
        Metric.diam ((fun y : EuclideanSpace ℝ (Fin n) ↦ y i') '' R') + δ * |(v i' : ℝ)| := by
    intro r i'
    refine Metric.diam_le_of_forall_dist_le (by positivity) ?_
    rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩
    obtain ⟨p₁, hp₁, t₁, ht₁, rfl⟩ := (hQ_mem r x₁).mp hx₁
    obtain ⟨p₂, hp₂, t₂, ht₂, rfl⟩ := (hQ_mem r x₂).mp hx₂
    have hp_dist : |p₁ i' - p₂ i'| ≤
        Metric.diam ((fun y : EuclideanSpace ℝ (Fin n) ↦ y i') '' R') := by
      rw [← Real.dist_eq]
      exact Metric.dist_le_diam_of_mem (isBounded_coord_image hR.isBounded i')
        ⟨p₁, hp₁.2, rfl⟩ ⟨p₂, hp₂.2, rfl⟩
    have ht_abs : |t₁ - t₂| ≤ δ :=
      abs_sub_le_iff.mpr ⟨by linarith [ht₁.2, ht₂.1], by linarith [ht₂.2, ht₁.1]⟩
    rw [Real.dist_eq, show (p₁ + (s_shift r + t₁) • v_E) i' - (p₂ + (s_shift r + t₂) • v_E) i' =
      (p₁ i' - p₂ i') + (t₁ - t₂) * (v i' : ℝ) by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, v_E, intToEuclid_apply]; ring]
    calc |(p₁ i' - p₂ i') + (t₁ - t₂) * (v i' : ℝ)|
      _ ≤ |p₁ i' - p₂ i'| + |t₁ - t₂| * |(v i' : ℝ)| :=
          (abs_add_le _ _).trans_eq (by rw [abs_mul])
      _ ≤ Metric.diam ((fun y : EuclideanSpace ℝ (Fin n) ↦ y i') '' R') + δ * |(v i' : ℝ)| :=
          add_le_add hp_dist (mul_le_mul_of_nonneg_right ht_abs (abs_nonneg _))
  let M_ceil := Nat.ceil (8 * (m : ℝ) * Metric.diam (π_i '' R') * ‖v_E‖ / d + 1)
  have hK_r_le : ∀ r : Fin m'', K_r r ≤ M_ceil := fun r ↦ by
    apply Nat.ceil_mono
    have hcoord := coord_image_eq_Icc_of_nonempty_compact_convex (hQ_ndim r).nonempty
      (hQ_ndim r).isCompact (hQ_ndim r).convex i
    rw [← hQ_eq r, ← hcoord.2.2.2.2]
    have hd2 : Metric.diam (π_i '' Q r) / d_slice ≤ Metric.diam (π_i '' R') / d_slice + 1 := by
      rw [div_le_iff₀ hd_slice_pos, add_mul, one_mul, div_mul_cancel₀ _ hd_slice_pos.ne']
      exact hQ_diam r i
    have hd3 : Metric.diam (π_i '' R') / d_slice ≤
      8 * (m : ℝ) * Metric.diam (π_i '' R') * ‖v_E‖ / d := by
      rw [show 8 * (m : ℝ) * Metric.diam (π_i '' R') * ‖v_E‖ / d = Metric.diam (π_i '' R') / δ by
        dsimp only [δ]; field_simp]
      exact div_le_div_of_nonneg_left Metric.diam_nonneg hδ_pos
        (le_mul_of_one_le_right hδ_pos.le hvi_ge_one)
    linarith
  have hK_r_pos : ∀ r : Fin m'', 1 ≤ K_r r := fun r ↦ by
    obtain ⟨x, hx⟩ := (hQ_ndim r).nonempty
    have hcoord := coord_image_eq_Icc_of_nonempty_compact_convex (hQ_ndim r).nonempty
      (hQ_ndim r).isCompact (hQ_ndim r).convex i
    have hd_le := (hQ_slice r x (hQ_eq r ▸ hx)).trans (Metric.diam_mono
      (Set.image_mono fun y ⟨hy, _⟩ ↦ hQ_eq r ▸ hy) (isBounded_coord_image (hQ_ndim r).isBounded i))
    rw [hcoord.2.2.2.2, hQ_eq r] at hd_le
    exact Nat.succ_le_of_lt
      (Nat.ceil_pos.mpr (div_pos (hd_slice_pos.trans_le hd_le) hd_slice_pos))
  let K := Fintype.card ((r : Fin m'') × Fin (K_r r))
  let e_K : ((r : Fin m'') × Fin (K_r r)) ≃ Fin K := Fintype.equivFin _
  let B : Fin K → Set (EuclideanSpace ℝ (Fin n)) := fun k ↦ E_r (e_K.symm k).1 (e_K.symm k).2
  have hK_card : K = ∑ r : Fin m'', K_r r := by dsimp only [K]; rw [Fintype.card_sigma]; simp
  have hK_ge_one : 1 ≤ K := hK_card ▸ (hK_r_pos ⟨0, hm''_pos⟩).trans
    (Finset.single_le_sum (fun r _ ↦ Nat.zero_le (K_r r)) (Finset.mem_univ _))
  have hK_le : (K : ℝ) ≤ (m : ℝ) * (M_ceil : ℝ) := by
    exact_mod_cast (hK_card ▸ (Finset.sum_le_sum fun r _ ↦ hK_r_le r).trans (by
      simpa using Nat.mul_le_mul_right M_ceil hm''_le))
  have hH_lt : (H : ℝ) * ‖v_E‖ < d * t₀ / (40 * (m : ℝ) * ‖v_E‖) := by
    rw [lt_div_iff₀ (by positivity), show (H : ℝ) * ‖v_E‖ * (40 * (m : ℝ) * ‖v_E‖) =
      40 * (m : ℝ) * (euclidNorm v) ^ 2 * (H : ℝ) by rw [hv_norm_eq]; ring]
    exact hd_cond
  have hH_lt_d40 : (H : ℝ) * ‖v_E‖ < d / 40 := hH_lt.trans_le (div_le_div₀ hd.le
    (mul_le_of_le_one_right hd.le ht₀.2.le) (by positivity)
    (by have := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hm : (1 : ℝ) ≤ m) hv_norm_ge_one
        linarith))
  have hδt₀_sub : δ * t₀ - d * t₀ / (40 * (m : ℝ) * ‖v_E‖) = d * t₀ / (10 * (m : ℝ) * ‖v_E‖) := by
    dsimp only [δ]; field_simp; ring
  have hδ_gt_H : (H : ℝ) / |(v i : ℝ)| < δ := by
    have h3 : d * t₀ / (40 * (m : ℝ) * ‖v_E‖) < δ := by
      dsimp only [δ]; rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [ht₀.2, mul_pos hd (mul_pos hm_pos hv_norm_pos)]
    exact ((div_le_self hH_pos.le hvi_ge_one).trans
      (le_mul_of_one_le_right hH_pos.le hv_norm_ge_one)).trans_lt (hH_lt.trans h3)
  have hpkg_dist_other : ∀ r₁ r₂ : Fin m'', r₁.1 < r₂.1 → ∀ b₁ ∈ Q r₁, ∀ b₂ ∈ Q r₂,
      ∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → τ₁ ≤ (H : ℝ) / |(v i : ℝ)| →
        0 ≤ τ₂ → τ₂ ≤ (H : ℝ) / |(v i : ℝ)| →
        d * t₀ / (10 * (m : ℝ) * ‖v_E‖) ≤ dist (b₁ + τ₁ • v_E) (b₂ + τ₂ • v_E) := by
    intro r₁ r₂ hr_lt b₁ hb₁ b₂ hb₂ τ₁ τ₂ hτ₁0 hτ₁H hτ₂0 _
    obtain ⟨p₁, hp₁, t₁, _, ht₁_le, rfl⟩ := (hQ_mem r₁ b₁).mp hb₁
    obtain ⟨p₂, hp₂, t₂, ht₂_ge, _, rfl⟩ := (hQ_mem r₂ b₂).mp hb₂
    have hr12 : ((r₁.1 : ℝ) + 1) ≤ (r₂.1 : ℝ) := by exact_mod_cast hr_lt
    have hs_diff : 2 * δ ≤ s_shift r₂ - s_shift r₁ := by dsimp only [s_shift]; nlinarith
    have hstep := le_dist_of_hyperplane_shift hp₂.1
      (HalfSpaceSpec.mem_toSet.mpr (mem_polyhedronOfSpecs.mp hp₁.2 (j_idx r₂))) (hj_exit r₂).2
      (t := (s_shift r₂ + t₂ + τ₂) - (s_shift r₁ + t₁ + τ₁)) (c := δ - (H : ℝ) / |(v i : ℝ)|)
      (by linarith)
    rw [show dist (p₂ + ((s_shift r₂ + t₂ + τ₂) - (s_shift r₁ + t₁ + τ₁)) • v_E) p₁ =
        dist (p₁ + (s_shift r₁ + t₁) • v_E + τ₁ • v_E)
          (p₂ + (s_shift r₂ + t₂) • v_E + τ₂ • v_E) by
      rw [dist_eq_norm, dist_eq_norm,
        show p₂ + (s_shift r₂ + t₂ + τ₂ - (s_shift r₁ + t₁ + τ₁)) • v_E - p₁ =
          -((p₁ + (s_shift r₁ + t₁) • v_E + τ₁ • v_E) -
            (p₂ + (s_shift r₂ + t₂) • v_E + τ₂ • v_E)) by module, norm_neg]] at hstep
    have ht₀_ge := mul_le_mul_of_nonneg_left (ht₀_orth (j_idx r₂) (hj_exit r₂).2)
      (sub_pos.mpr hδ_gt_H).le
    have hHt₀ : (H : ℝ) / |(v i : ℝ)| * t₀ ≤ (H : ℝ) :=
      (mul_le_mul_of_nonneg_right (div_le_self hH_pos.le hvi_ge_one) ht₀.1.le).trans
        (mul_le_of_le_one_right hH_pos.le ht₀.2.le)
    have hH_le : (H : ℝ) ≤ (H : ℝ) * ‖v_E‖ := le_mul_of_one_le_right hH_pos.le hv_norm_ge_one
    calc d * t₀ / (10 * (m : ℝ) * ‖v_E‖) =
          δ * t₀ - d * t₀ / (40 * (m : ℝ) * ‖v_E‖) := hδt₀_sub.symm
      _ ≤ δ * t₀ - (H : ℝ) := by linarith
      _ ≤ (δ - (H : ℝ) / |(v i : ℝ)|) * t₀ := by rw [sub_mul]; linarith
      _ ≤ _ := ht₀_ge.trans hstep
  have hB_sub_Q : ∀ k' : Fin K, B k' ⊆ Q (e_K.symm k').1 := fun k' x hx ↦ by
    change x ∈ E_r _ _ at hx; rw [hE_eq] at hx; exact hx.1
  refine ⟨K, B, hK_ge_one, by simpa only [R', hv_norm_eq] using hK_le, fun k ↦ (hE _).2.1 _,
    fun k ↦ ⟨c_r _ _, fun x hx ↦ by change x ∈ E_r _ _ at hx; rw [hE_eq] at hx; exact hx.2⟩,
    fun k ↦ ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨hi, lo, hhi, hlo, hspec_eq⟩ := (hE (e_K.symm k).1).2.2.1 (e_K.symm k).2
    refine ⟨m + 2 + 1 + 1, Fin.snoc (Fin.snoc (specs_Q (e_K.symm k).1) hi) lo, hspec_eq,
      Fin.lastCases ⟨-Combinatorics.Grid.stdBasisVec n i,
        by simp [Fin.snoc_last, hlo, intToEuclid_neg, intToEuclid_stdBasisVec],
        Or.inr (Or.inl rfl)⟩
        (fun idx₁ ↦ Fin.lastCases ⟨Combinatorics.Grid.stdBasisVec n i,
          by simp [Fin.snoc_castSucc, Fin.snoc_last, hhi, intToEuclid_stdBasisVec], Or.inl rfl⟩
          (fun idx₂ ↦ ?_) idx₁)⟩
    rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
    obtain ⟨u, hu_eq, hu1 | hu2 | hu3⟩ := hQ_norms (e_K.symm k).1 idx₂
    · exact ⟨u, hu_eq, Or.inr (Or.inr (Or.inl ⟨_, (hW₀ _).choose_spec.1, Or.inl hu1⟩))⟩
    · exact ⟨u, hu_eq, Or.inr (Or.inr (Or.inl ⟨_, (hW₀ _).choose_spec.1, Or.inr hu2⟩))⟩
    · exact ⟨u, hu_eq, Or.inr (Or.inr (Or.inr hu3))⟩
  · intro k₁ k₂ hne
    rw [hv_norm_eq, ofReal_le_setEuclidDist_iff]; intro z₁ hz₁ z₂ hz₂
    rcases mem_polyPackage.mp hz₁ with ⟨τ₁, ⟨hτ₁0, hτ₁H⟩, b₁, hb₁, rfl⟩
    rcases mem_polyPackage.mp hz₂ with ⟨τ₂, ⟨hτ₂0, hτ₂H⟩, b₂, hb₂, rfl⟩
    have hτ₁H' : τ₁ ≤ (H : ℝ) / |(v i : ℝ)| := by simpa only [v_E, intToEuclid_apply] using hτ₁H
    have hτ₂H' : τ₂ ≤ (H : ℝ) / |(v i : ℝ)| := by simpa only [v_E, intToEuclid_apply] using hτ₂H
    rcases h1_eq : e_K.symm k₁ with ⟨r₁, q₁⟩
    rcases h2_eq : e_K.symm k₂ with ⟨r₂, q₂⟩
    have hp_ne : (⟨r₁, q₁⟩ : (r : Fin m'') × Fin (K_r r)) ≠ ⟨r₂, q₂⟩ := fun heq ↦
      hne (e_K.symm.injective (h1_eq.trans (heq.trans h2_eq.symm)))
    dsimp only [B] at hb₁ hb₂; rw [h1_eq] at hb₁; rw [h2_eq] at hb₂
    by_cases hr_eq : r₁ = r₂
    · subst hr_eq
      have hsep := ofReal_le_setEuclidDist_iff.mp
        ((hE r₁).2.2.2.1 q₁ q₂ fun hq ↦ by subst hq; exact hp_ne rfl) b₁ hb₁ b₂ hb₂
      have htri : dist b₁ b₂ ≤ dist (b₁ + τ₁ • v_E) (b₂ + τ₂ • v_E) + |τ₁ - τ₂| * ‖v_E‖ :=
        calc dist b₁ b₂ = ‖(b₁ + τ₁ • v_E - (b₂ + τ₂ • v_E)) - (τ₁ - τ₂) • v_E‖ := by
              rw [dist_eq_norm]; congr 1; module
          _ ≤ ‖b₁ + τ₁ • v_E - (b₂ + τ₂ • v_E)‖ + ‖(τ₁ - τ₂) • v_E‖ := norm_sub_le _ _
          _ = dist (b₁ + τ₁ • v_E) (b₂ + τ₂ • v_E) + |τ₁ - τ₂| * ‖v_E‖ := by
              rw [dist_eq_norm, norm_smul, Real.norm_eq_abs]
      have hτ_diff : |τ₁ - τ₂| * ‖v_E‖ ≤ (H : ℝ) * ‖v_E‖ := mul_le_mul_of_nonneg_right
        (abs_sub_le_iff.mpr ⟨by linarith [div_le_self hH_pos.le hvi_ge_one],
          by linarith [div_le_self hH_pos.le hvi_ge_one]⟩) hv_norm_pos.le
      have hd_slice_ge : δ * t₀ ≤ d_slice :=
        (mul_le_mul_of_nonneg_left ht₀.2.le hδ_pos.le).trans
          (by rw [mul_one]; exact le_mul_of_one_le_right hδ_pos.le hvi_ge_one)
      calc d * t₀ / (10 * (m : ℝ) * ‖v_E‖) =
            δ * t₀ - d * t₀ / (40 * (m : ℝ) * ‖v_E‖) := hδt₀_sub.symm
        _ ≤ d_slice - (H : ℝ) * ‖v_E‖ := by linarith
        _ ≤ dist (b₁ + τ₁ • v_E) (b₂ + τ₂ • v_E) := by linarith
    · have hb₁_Q : b₁ ∈ Q r₁ := (hE_eq r₁ q₁ ▸ hb₁).1
      have hb₂_Q : b₂ ∈ Q r₂ := (hE_eq r₂ q₂ ▸ hb₂).1
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hr_eq) with hlt | hgt
      · exact hpkg_dist_other r₁ r₂ hlt b₁ hb₁_Q b₂ hb₂_Q τ₁ τ₂ hτ₁0 hτ₁H' hτ₂0 hτ₂H'
      · rw [dist_comm]
        exact hpkg_dist_other r₂ r₁ hgt b₂ hb₂_Q b₁ hb₁_Q τ₂ τ₁ hτ₂0 hτ₂H' hτ₁0 hτ₁H'
  · intro k; let r := (e_K.symm k).1; refine ⟨?_, ?_⟩
    · rw [hv_norm_eq, ofReal_le_setEuclidDist_iff]; intro z hz y hy
      rcases mem_polyPackage.mp hz with ⟨τ, ⟨hτ0, _⟩, b, hb, rfl⟩
      obtain ⟨p, hp, t, ht0, _, rfl⟩ := (hQ_mem r b).mp (hB_sub_Q k hb)
      have hs0 : δ ≤ s_shift r := by
        dsimp only [s_shift]; nlinarith [Nat.cast_nonneg (α := ℝ) r.1]
      have hstep := le_dist_of_hyperplane_shift hp.1
        (HalfSpaceSpec.mem_toSet.mpr (mem_polyhedronOfSpecs.mp hy (j_idx r)))
        (hj_exit r).2 (t := s_shift r + t + τ) (c := δ) (by linarith)
      calc d * t₀ / (10 * (m : ℝ) * ‖v_E‖) ≤ d * t₀ / (8 * (m : ℝ) * ‖v_E‖) :=
            div_le_div_of_nonneg_left (mul_nonneg hd.le ht₀.1.le) (by positivity)
              (by nlinarith [mul_pos hm_pos hv_norm_pos])
        _ = δ * t₀ := by dsimp only [δ]; ring
        _ ≤ δ * (⟪v_E, (specs (j_idx r)).normal⟫ / ‖(specs (j_idx r)).normal‖) :=
            mul_le_mul_of_nonneg_left (ht₀_orth (j_idx r) (hj_exit r).2) hδ_pos.le
        _ ≤ dist (p + (s_shift r + t) • v_E + τ • v_E) y := by
            rwa [show p + (s_shift r + t) • v_E + τ • v_E = p + (s_shift r + t + τ) • v_E by
              module]
    · intro z hz; rcases mem_polyPackage.mp hz with ⟨τ, ⟨hτ0, hτH⟩, b, hb, rfl⟩
      obtain ⟨p, hp, t, ht0, htδ, rfl⟩ := (hQ_mem r b).mp (hB_sub_Q k hb)
      have hτH' : τ ≤ (H : ℝ) / |(v i : ℝ)| := by simpa only [v_E, intToEuclid_apply] using hτH
      have hsr_le : s_shift r + t ≤ 2 * (m : ℝ) * δ := by
        have hcast : ((r.1 + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by
          exact_mod_cast Nat.lt_of_lt_of_le r.isLt hm''_le
        push_cast at hcast; dsimp only [s_shift]; nlinarith
      have hdist_p : dist (p + (s_shift r + t) • v_E + τ • v_E) p ≤ d / 3 := by
        have hs0 : 0 ≤ s_shift r := by dsimp only [s_shift]; positivity
        rw [dist_eq_norm, show p + (s_shift r + t) • v_E + τ • v_E - p =
          (s_shift r + t +
            τ) • v_E by module, norm_smul, Real.norm_of_nonneg (by linarith), add_mul]
        have h1 : (s_shift r + t) * ‖v_E‖ ≤ d / 4 :=
          (mul_le_mul_of_nonneg_right hsr_le hv_norm_pos.le).trans_eq
            (by dsimp only [δ]; field_simp; ring)
        have h2 : τ * ‖v_E‖ < d / 40 :=
          ((mul_le_mul_of_nonneg_right hτH' hv_norm_pos.le).trans
            (mul_le_mul_of_nonneg_right (div_le_self hH_pos.le hvi_ge_one)
              hv_norm_pos.le)).trans_lt hH_lt_d40
        linarith
      exact (setEuclidDist_le_ofReal_dist_of_mem (Set.mem_singleton _) hp.2).trans
        (ENNReal.ofReal_le_ofReal hdist_p)
  · intro k i'
    have h1 := (Metric.diam_mono (Set.image_mono (hB_sub_Q k))
      (isBounded_coord_image (hQ_ndim _).isBounded i')).trans (hQ_diam (e_K.symm k).1 i')
    have h2 : δ * |(v i' : ℝ)| ≤ d / (8 * (m : ℝ)) := by
      have hle : |(v i' : ℝ)| ≤ ‖v_E‖ := by
        simpa [v_E, intToEuclid_apply, Real.norm_eq_abs] using PiLp.norm_apply_le v_E i'
      calc δ * |(v i' : ℝ)| ≤ δ * ‖v_E‖ := mul_le_mul_of_nonneg_left hle hδ_pos.le
        _ = d / (8 * (m : ℝ)) := by dsimp only [δ]; field_simp
    linarith
  · intro x hx; obtain ⟨j, hjJ, hjpos, hFx⟩ := hJ_cross v_E hv_E_ne x hx
    let r : Fin m'' := e_exit.symm ⟨j, Finset.mem_filter.mpr ⟨hjJ, hjpos⟩⟩
    have hj_r : j_idx r = j := by simp [j_idx, r]
    have hFx' : Crosses (F_face r) v_E x := by dsimp only [F_face]; rwa [hj_r]
    rcases crosses_iff.mp hFx' with ⟨a, ha⟩
    obtain ⟨q, hEq⟩ := (hE r).2.2.2.2 x (by
      rw [← hQ_eq r]
      exact crosses_iff.mpr ⟨a + s_shift r, (hQ_mem r _).mpr ⟨x + a • v_E, ha, 0,
        ⟨le_rfl, hδ_pos.le⟩, by rw [add_zero, add_smul, add_assoc]⟩⟩)
    refine ⟨e_K ⟨r, q⟩, ?_⟩
    dsimp only [B]; rwa [Equiv.symm_apply_apply]

end MainPolyTheorem

/-! ### 5. Non-Vacuity Witness -/

section Witnesses

/-- Non-vacuity witness for `exists_mainpoly_packages`: on the $2$-dimensional box
`[0, 100] × [0, 100]` (`m = 4`, `H = 1`, `v = (1, 1)`, `t₀ = 1/2`, `d = 700`), there exists a
nonempty family of `1`-dimensional cross-sectional bases satisfying all separation, Hausdorff,
diameter, and crossing conclusions. -/
theorem exists_two_dim_mainpoly_packages_witness :
    ∃ (K : ℕ) (B : Fin K → Set (EuclideanSpace ℝ (Fin 2))),
      1 ≤ K ∧
      (∀ k : Fin K, IsPolyhedronDim 1 (B k)) ∧
      (∀ k₁ k₂ : Fin K, k₁ ≠ k₂ →
        ENNReal.ofReal (700 * (1 / 2 : ℝ) / (10 * 4 * euclidNorm (fun _ : Fin 2 ↦ (1 : ℤ)))) ≤
          setEuclidDist (polyPackage (B k₁) (intToEuclid (fun _ ↦ 1)) 0 1)
            (polyPackage (B k₂) (intToEuclid (fun _ ↦ 1)) 0 1)) ∧
      (∀ k : Fin K,
        ∀ x ∈ polyPackage (B k) (intToEuclid (fun _ ↦ 1)) 0 1,
          setEuclidDist {x}
            (rectHull ⟨fun _ ↦ 0, fun _ ↦ 100, fun _ ↦ by norm_num⟩) ≤
            ENNReal.ofReal (700 / 3)) := by
  let rect : Combinatorics.Grid.GenIntRect 2 := ⟨fun _ ↦ 0, fun _ ↦ 100, fun _ ↦ by norm_num⟩
  let specs := boxSpecs 2 100
  let v : Fin 2 → ℤ := fun _ ↦ 1
  have hR_eq : rectHull rect = polyhedronOfSpecs specs := rectHull_zero_eq_boxSpecs _
  have hR : IsNDimLeMHedron 4 (polyhedronOfSpecs specs) :=
    hR_eq ▸ isNDimLeMHedron_rectHull (R := rect) fun _ ↦ by dsimp only [rect]; omega
  have hv_sq : euclidNorm v ^ 2 = 2 := by rw [euclidNorm_sq]; simp [v]
  have ht₀_min : ∀ j : Fin 4, 0 < ⟪intToEuclid v, (specs j).normal⟫ →
      (1 / 2 : ℝ) ≤ ⟪intToEuclid v, (specs j).normal⟫ / ‖(specs j).normal‖ ^ 2 := fun j hj ↦ by
    dsimp only [specs, boxSpecs] at hj ⊢; split_ifs at hj ⊢
    · rw [inner_single_one, intToEuclid_apply]; simp [v]; norm_num
    · rw [inner_neg_right, inner_single_one, intToEuclid_apply] at hj; simp [v] at hj; linarith
  have hd_cond :
      40 * ((4 : ℕ) : ℝ) * euclidNorm v ^ 2 * ((1 : ℕ) : ℝ) < (700 : ℝ) * (1 / 2 : ℝ) := by
    rw [hv_sq]; norm_num
  obtain ⟨K, B, hK1, _, hBdim, _, _, hsep, hdist, _, _⟩ :=
    exists_mainpoly_packages (n := 2) (m := 4) (H := 1) (by decide) (by decide) (by decide)
      (by norm_num : (0 : ℝ) < 700) ⟨by norm_num, by norm_num⟩ 0 (by decide)
      (isIntNormal_boxSpecs 2 100) ht₀_min hR hd_cond
  refine ⟨K, B, hK1, hBdim, fun k₁ k₂ hne ↦ ?_, fun k x hx ↦ ?_⟩
  · simpa [v] using hsep k₁ k₂ hne
  · rw [hR_eq]; exact (hdist k).2 x (by simpa [v] using hx)

end Witnesses

end Papers.arxiv_2606_15627
