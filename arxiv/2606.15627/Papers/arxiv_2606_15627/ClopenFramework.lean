module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Su Gao, Tianhao Wang, "Strong Marker Sets for Arbitrary Generating Sets", arXiv:2606.15627,
https://arxiv.org/abs/2606.15627. Original paper copyright (c) 2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2606_15627.ConstructionParams

/-!
# Clopen Marker-Region Framework and Volume Bound

Formalization of Section 4.2 of Su Gao and Tianhao Wang, *Strong Marker Sets for Arbitrary
Generating Sets* (`arXiv:2606.15627`) in Lean 4 with standard Lean axioms:

1. **Clopen marker-region framework (`ClopenFramework`)**: `exists_clopenFramework`, canonical
   corner projection `cornerOf`, clopen corner set `cornerSet`, separated partition `X s`,
   deterministic `nearbyFinset`, and the `(4 * t + 5) ^ n` volume bound
   `card_nearby_corners_le` for all `n ≥ 1`.
2. **Non-vacuity witness**: explicit instantiation
   `exists_two_dim_constructionParams_and_clopenFramework_witness` for `n = 2`, `d₀ = 2`, and
   `S₀ = {e₀, e₁}`.

## Main declarations

- `Papers.arxiv_2606_15627.ClopenFramework`,
  `Papers.arxiv_2606_15627.exists_clopenFramework`,
  `Papers.arxiv_2606_15627.ClopenFramework.cornerOf`,
  `Papers.arxiv_2606_15627.ClopenFramework.cornerSet`,
  `Papers.arxiv_2606_15627.ClopenFramework.nearbyFinset`,
  `Papers.arxiv_2606_15627.ClopenFramework.card_nearby_corners_le`.
- `Papers.arxiv_2606_15627.exists_two_dim_constructionParams_and_clopenFramework_witness`.

## Source correspondence

- `SMLAG.tex` (Section 4.2, lines 935–937, 1022–1060, 1130–1132):
  - Clopen framework and volume bound: `ClopenFramework`, `exists_clopenFramework`,
    `ClopenFramework.cornerOf`, `ClopenFramework.cornerSet`, `ClopenFramework.nearbyFinset`,
    `ClopenFramework.card_nearby_corners_le`.
  - To guarantee the `(4 * t + 5) ^ n` volume bound `card_nearby_corners_le` in all dimensions
    `n ≥ 1`, the scale parameter `D` satisfies the explicit lower bound `n * (4 * t + 6) ^ (n -
    1) ≤ D`.
-/

public section

namespace Papers.arxiv_2606_15627

open Set Descriptive

/-! ### 1. Clopen Marker-Region Framework and Volume Bound -/

section ClopenMarkerFramework

/-- Clopen marker-region equivalence relation `E`, locally constant rectangle map `reg`, and
finite `(delta + 1)`-separated clopen partition `(X s)_{s < K}` of the canonical corners
`{z | (reg z).lower = 0}`. -/
structure ClopenFramework (n D delta : ℕ) where
  hn : 1 ≤ n
  hD : 1 ≤ D
  hdelta : 1 ≤ delta
  /-- Clopen marker-region equivalence relation on `F(2^{ℤ^n})` as a set of pairs. -/
  rel : Set (addFreePart Bool (Fin n → ℤ) × addFreePart Bool (Fin n → ℤ))
  /-- Locally constant map assigning each point its relative marker-region rectangle. -/
  reg : addFreePart Bool (Fin n → ℤ) → Combinatorics.Grid.GenIntRect n
  rel_equiv : Equivalence fun x y ↦ (x, y) ∈ rel
  rel_closed : IsClosed rel
  rel_shift_clopen : ∀ g : Fin n → ℤ, IsClopen {x | (x, freeShift g x) ∈ rel}
  rel_sub_sameOrbit : ∀ x y, (x, y) ∈ rel → SameOrbit x y
  reg_locallyConstant : IsLocallyConstant reg
  zero_mem_reg : ∀ x, (0 : Fin n → ℤ) ∈ (reg x).toSet
  reg_nondegen : ∀ x, (reg x).IsNondegen
  reg_sideLen : ∀ x i, (reg x).sideLen i = D ∨ (reg x).sideLen i = D + 1
  reg_shift : ∀ x, ∀ g ∈ (reg x).toSet,
    (reg (freeShift g x)).lower = (reg x).lower - g ∧
    (reg (freeShift g x)).upper = (reg x).upper - g
  rel_freeShift_iff : ∀ x g, (x, freeShift g x) ∈ rel ↔ g ∈ (reg x).toSet
  /-- Number of clopen slices in the separated partition of canonical corners. -/
  K : ℕ
  /-- `(delta + 1)`-separated clopen partition of `{z | (reg z).lower = 0}`. -/
  X : Fin K → Set (addFreePart Bool (Fin n → ℤ))
  X_clopen : ∀ s, IsClopen (X s)
  X_subset : ∀ s, X s ⊆ {z | (reg z).lower = 0}
  X_disjoint : Pairwise fun s₁ s₂ ↦ Disjoint (X s₁) (X s₂)
  iUnion_X_eq : (⋃ s : Fin K, X s) = {z | (reg z).lower = 0}
  X_sep : ∀ s, IsOrbitSeparated (delta + 1) (X s)

/-- Existence of `ClopenFramework n D delta` for any `1 ≤ n, D, delta`. -/
theorem exists_clopenFramework {n D delta : ℕ} (hn : 1 ≤ n) (hD : 1 ≤ D) (hdelta : 1 ≤ delta) :
    Nonempty (ClopenFramework n D delta) := by
  obtain ⟨E, reg, hE_equiv, hE_closed, hE_shift, hE_orb, hlc, h0, hnd, hlen, hsh, hiff⟩ :=
    exists_clopen_markerRegions_bool_intVec n D hD
  have hcorner_clopen : IsClopen {z : addFreePart Bool (Fin n → ℤ) | (reg z).lower = 0} :=
    ⟨(hlc.comp Combinatorics.Grid.GenIntRect.lower).isClosed_fiber 0,
     (hlc.comp Combinatorics.Grid.GenIntRect.lower).isOpen_fiber 0⟩
  obtain ⟨M, hM⟩ := Descriptive.exists_isClopenOrbitMarker_bool_intVec n (delta + 1)
    (Nat.le_add_left 1 delta)
  obtain ⟨K, X, hX_clop, hX_sub, hX_disj, hX_union, hX_sep⟩ :=
    Descriptive.exists_clopen_partition_of_isClopenOrbitMarker (Nat.le_add_left 1 delta) hM
      hcorner_clopen
  exact ⟨{
    hn := hn
    hD := hD
    hdelta := hdelta
    rel := {p | E p.1 p.2}
    reg := reg
    rel_equiv := hE_equiv
    rel_closed := hE_closed
    rel_shift_clopen := hE_shift
    rel_sub_sameOrbit := hE_orb
    reg_locallyConstant := hlc
    zero_mem_reg := h0
    reg_nondegen := hnd
    reg_sideLen := hlen
    reg_shift := hsh
    rel_freeShift_iff := hiff
    K := K
    X := X
    X_clopen := hX_clop
    X_subset := hX_sub
    X_disjoint := hX_disj
    iUnion_X_eq := hX_union
    X_sep := hX_sep }⟩

namespace ClopenFramework

variable {n D delta : ℕ} (F : ClopenFramework n D delta)

/-- The marker-region equivalence relation `F.E x y` associated to `F.rel`. -/
def E (x y : addFreePart Bool (Fin n → ℤ)) : Prop :=
  (x, y) ∈ F.rel

lemma E_def (x y : addFreePart Bool (Fin n → ℤ)) :
    F.E x y = ((x, y) ∈ F.rel) := by
  unfold E; rfl

lemma E_equiv : Equivalence F.E :=
  F.rel_equiv

lemma E_closed :
    IsClosed {p : addFreePart Bool (Fin n → ℤ) × addFreePart Bool (Fin n → ℤ) | F.E p.1 p.2} :=
  F.rel_closed

lemma E_shift_clopen (g : Fin n → ℤ) : IsClopen {x | F.E x (freeShift g x)} :=
  F.rel_shift_clopen g

lemma E_sub_sameOrbit (x y : addFreePart Bool (Fin n → ℤ)) (h : F.E x y) : SameOrbit x y :=
  F.rel_sub_sameOrbit x y h

lemma E_freeShift_iff (x : addFreePart Bool (Fin n → ℤ)) (g : Fin n → ℤ) :
    F.E x (freeShift g x) ↔ g ∈ (F.reg x).toSet :=
  F.rel_freeShift_iff x g

/-- Canonical least corner `x_R` of the marker region containing `x`. -/
def cornerOf (x : addFreePart Bool (Fin n → ℤ)) : addFreePart Bool (Fin n → ℤ) :=
  freeShift (F.reg x).lower x

lemma cornerOf_def (x : addFreePart Bool (Fin n → ℤ)) :
    F.cornerOf x = freeShift (F.reg x).lower x := by
  unfold cornerOf; rfl

/-- Set of canonical least corners `{z | (F.reg z).lower = 0}`. -/
def cornerSet : Set (addFreePart Bool (Fin n → ℤ)) :=
  {z | (F.reg z).lower = 0}

lemma cornerSet_def : F.cornerSet = {z | (F.reg z).lower = 0} := by
  unfold cornerSet; rfl

@[simp, grind =] lemma mem_cornerSet_iff {z : addFreePart Bool (Fin n → ℤ)} :
    z ∈ F.cornerSet ↔ (F.reg z).lower = 0 := Iff.rfl

lemma isClopen_cornerSet : IsClopen F.cornerSet :=
  ⟨(F.reg_locallyConstant.comp Combinatorics.Grid.GenIntRect.lower).isClosed_fiber 0,
   (F.reg_locallyConstant.comp Combinatorics.Grid.GenIntRect.lower).isOpen_fiber 0⟩

lemma cornerOf_mem_cornerSet (x : addFreePart Bool (Fin n → ℤ)) :
    F.cornerOf x ∈ F.cornerSet := by
  rw [mem_cornerSet_iff, cornerOf_def]
  have hlo := (F.reg_shift x (F.reg x).lower (F.reg x).lower_mem_toSet).1
  rw [hlo, sub_self]

lemma cornerOf_eq_self {z : addFreePart Bool (Fin n → ℤ)} (hz : z ∈ F.cornerSet) :
    F.cornerOf z = z := by
  rw [cornerOf_def, F.mem_cornerSet_iff.mp hz, freeShift_zero]

lemma E_cornerOf (x : addFreePart Bool (Fin n → ℤ)) : F.E x (F.cornerOf x) := by
  rw [cornerOf_def, F.E_freeShift_iff]
  exact (F.reg x).lower_mem_toSet

lemma E_iff_cornerOf_eq (x y : addFreePart Bool (Fin n → ℤ)) :
    F.E x y ↔ F.cornerOf x = F.cornerOf y := by
  constructor
  · intro hxy
    obtain ⟨g, rfl⟩ := F.E_sub_sameOrbit x y hxy
    have hg : g ∈ (F.reg x).toSet := (F.E_freeShift_iff x g).mp hxy
    have hlo := (F.reg_shift x g hg).1
    rw [cornerOf_def, cornerOf_def, hlo, ← freeShift_add, sub_add_cancel]
  · intro h
    exact F.E_equiv.trans (F.E_cornerOf x) (h ▸ F.E_equiv.symm (F.E_cornerOf y))

lemma reg_lower_of_mem_cornerSet {z : addFreePart Bool (Fin n → ℤ)} (hz : z ∈ F.cornerSet)
    (i : Fin n) : (F.reg z).lower i = 0 := by
  rw [F.mem_cornerSet_iff.mp hz]; rfl

lemma reg_upper_le_of_mem_cornerSet {z : addFreePart Bool (Fin n → ℤ)} (hz : z ∈ F.cornerSet)
    (i : Fin n) : 0 ≤ (F.reg z).upper i ∧ (F.reg z).upper i ≤ (D : ℤ) + 1 := by
  have hlo : (F.reg z).lower i = 0 := F.reg_lower_of_mem_cornerSet hz i
  have hlen := F.reg_sideLen z i
  have hcast := (F.reg z).natCast_sideLen i
  rw [hlo, sub_zero] at hcast
  rcases hlen with h | h <;> omega

lemma D_add_one_le_sideCard (z : addFreePart Bool (Fin n → ℤ)) (i : Fin n) :
    D + 1 ≤ (F.reg z).sideCard i := by
  have h1 := (F.reg z).sideCard_eq_sideLen_add_one i
  rcases F.reg_sideLen z i with h | h <;> omega

lemma mem_reg_toSet_bounds {z : addFreePart Bool (Fin n → ℤ)} (hz : z ∈ F.cornerSet)
    {u : Fin n → ℤ} (hu : u ∈ (F.reg z).toSet) (i : Fin n) :
    0 ≤ u i ∧ u i ≤ (D : ℤ) + 1 := by
  have hui := hu i
  have hlo := F.reg_lower_of_mem_cornerSet hz i
  have hup := (F.reg_upper_le_of_mem_cornerSet hz i).2
  omega

lemma orbitDist_ge_of_mem_X {s : Fin F.K} {z₁ z₂ : addFreePart Bool (Fin n → ℤ)}
    (hz₁ : z₁ ∈ F.X s) (hz₂ : z₂ ∈ F.X s) (hne : z₁ ≠ z₂) (horb : SameOrbit z₁ z₂) :
    ((delta + 1 : ℕ) : ℕ∞) ≤ Descriptive.orbitDist z₁ z₂ :=
  F.X_sep s z₁ hz₁ z₂ hz₂ hne horb

lemma intVecSupNorm_gt_of_mem_X {t : ℕ}
    (hdelta_gt : Real.sqrt n * (6 * (t : ℝ) + 6) * ((D : ℝ) + 1) < (delta : ℝ))
    {s : Fin F.K} {z₁ z₂ : addFreePart Bool (Fin n → ℤ)}
    (hz₁ : z₁ ∈ F.X s) (hz₂ : z₂ ∈ F.X s) (hne : z₁ ≠ z₂) {g : Fin n → ℤ}
    (hg : freeShift g z₁ = z₂) :
    (6 * t + 6) * (D + 1) < intVecSupNorm g ∧
      Real.sqrt n * (6 * (t : ℝ) + 6) * ((D : ℝ) + 1) < euclidNorm g := by
  have hdist := F.orbitDist_ge_of_mem_X hz₁ hz₂ hne ⟨g, hg⟩
  rw [← hg, Descriptive.orbitDist_freeShift_eq, Nat.cast_le] at hdist
  have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt n := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (Nat.one_le_cast.mpr F.hn)
  have hnn : 0 ≤ (6 * (t : ℝ) + 6) * ((D : ℝ) + 1) := by positivity
  have h1 : (6 * (t : ℝ) + 6) * ((D : ℝ) + 1) ≤
      Real.sqrt n * (6 * (t : ℝ) + 6) * ((D : ℝ) + 1) := by
    calc (6 * (t : ℝ) + 6) * ((D : ℝ) + 1) = 1 * ((6 * (t : ℝ) + 6) * ((D : ℝ) + 1)) := by ring
      _ ≤ Real.sqrt n * ((6 * (t : ℝ) + 6) * ((D : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right hsqrt_ge hnn
      _ = Real.sqrt n * (6 * (t : ℝ) + 6) * ((D : ℝ) + 1) := by ring
  have hltR : (delta : ℝ) < (intVecSupNorm g : ℝ) := by
    exact_mod_cast (by omega : delta < intVecSupNorm g)
  have hnat : (6 * t + 6) * (D + 1) < intVecSupNorm g := by
    exact_mod_cast h1.trans_lt (hdelta_gt.trans hltR)
  have heuc : Real.sqrt n * (6 * (t : ℝ) + 6) * ((D : ℝ) + 1) < euclidNorm g :=
    (hdelta_gt.trans hltR).trans_le (intVecSupNorm_le_euclidNorm g)
  exact ⟨hnat, heuc⟩

lemma disjoint_nbhd_of_mem_X {t : ℕ}
    (hdelta_gt : Real.sqrt n * (6 * (t : ℝ) + 6) * ((D : ℝ) + 1) < (delta : ℝ))
    {s : Fin F.K} {z₁ z₂ : addFreePart Bool (Fin n → ℤ)}
    (hz₁ : z₁ ∈ F.X s) (hz₂ : z₂ ∈ F.X s) (hne : z₁ ≠ z₂) {g : Fin n → ℤ}
    (hg : freeShift g z₁ = z₂) :
    (∀ u ∈ (F.reg z₁).toSet, ∀ w ∈ (F.reg z₂).toSet,
      (6 * t + 4) * (D + 1) < Combinatorics.Grid.intLInfDist u (g + w)) ∧
    (∀ x : Fin n → ℤ, ∀ u ∈ (F.reg z₁).toSet, ∀ w ∈ (F.reg z₂).toSet,
      Combinatorics.Grid.intLInfDist x u ≤ (3 * t + 2) * (D + 1) →
      ¬ Combinatorics.Grid.intLInfDist x (g + w) ≤ (3 * t + 2) * (D + 1)) := by
  have hz₁c : z₁ ∈ F.cornerSet := F.X_subset s hz₁
  have hz₂c : z₂ ∈ F.cornerSet := F.X_subset s hz₂
  have hgnorm := (F.intVecSupNorm_gt_of_mem_X hdelta_gt hz₁ hz₂ hne hg).1
  have hsep : ∀ u ∈ (F.reg z₁).toSet, ∀ w ∈ (F.reg z₂).toSet,
      (6 * t + 4) * (D + 1) < Combinatorics.Grid.intLInfDist u (g + w) := by
    intro u hu w hw
    obtain ⟨i, hi⟩ := Combinatorics.Grid.exists_natAbs_eq_intLInfNorm F.hn g
    have hui := F.mem_reg_toSet_bounds hz₁c hu i
    have hwi := F.mem_reg_toSet_bounds hz₂c hw i
    have hle := Combinatorics.Grid.natAbs_le_intLInfNorm (u - (g + w)) i
    change (u i - (g i + w i)).natAbs ≤ Combinatorics.Grid.intLInfDist u (g + w) at hle
    have hgi : (6 * t + 6) * (D + 1) < (g i).natAbs := by
      rw [hi]; exact hgnorm
    have hdiff : (6 * t + 6) * (D + 1) = (6 * t + 4) * (D + 1) + 2 * (D + 1) := by ring
    omega
  refine ⟨hsep, fun x u hu w hw hx1 hx2 ↦ ?_⟩
  have htri : Combinatorics.Grid.intLInfDist u (g + w) ≤
      Combinatorics.Grid.intLInfDist u x + Combinatorics.Grid.intLInfDist x (g + w) :=
    Combinatorics.Grid.intLInfDist_triangle u x (g + w)
  rw [Combinatorics.Grid.intLInfDist_comm u x] at htri
  have hlt := hsep u hu w hw
  have hdouble : 2 * ((3 * t + 2) * (D + 1)) = (6 * t + 4) * (D + 1) := by ring
  omega

/-- Deterministic finset of shift vectors `g` bringing `z = freeShift g z₀ ∈ cornerSet` so that
`g +ᵥ (reg z)` intersects the `(2 * t + 1) * (D + 1)`-$\ell^\infty$-neighborhood of `reg z₀`. -/
noncomputable def nearbyFinset (t : ℕ) (z₀ : addFreePart Bool (Fin n → ℤ)) :
    Finset (Fin n → ℤ) :=
  let _ := Classical.propDecidable
  (supBallFinset n ((2 * t + 3) * (D + 1))).filter fun g ↦
    freeShift g z₀ ∈ F.cornerSet ∧
      ∃ u ∈ (F.reg z₀).toSet, ∃ w ∈ (F.reg (freeShift g z₀)).toSet,
        Combinatorics.Grid.intLInfDist u (g + w) ≤ (2 * t + 1) * (D + 1)

lemma nearbyFinset_def (t : ℕ) (z₀ : addFreePart Bool (Fin n → ℤ)) :
    F.nearbyFinset t z₀ =
      let _ := Classical.propDecidable
      (supBallFinset n ((2 * t + 3) * (D + 1))).filter fun g ↦
        freeShift g z₀ ∈ F.cornerSet ∧
          ∃ u ∈ (F.reg z₀).toSet, ∃ w ∈ (F.reg (freeShift g z₀)).toSet,
            Combinatorics.Grid.intLInfDist u (g + w) ≤ (2 * t + 1) * (D + 1) := by
  unfold nearbyFinset; rfl

@[simp, grind =] lemma mem_nearbyFinset_iff {t : ℕ} {z₀ : addFreePart Bool (Fin n → ℤ)}
    {g : Fin n → ℤ} :
    g ∈ F.nearbyFinset t z₀ ↔
      intVecSupNorm g ≤ (2 * t + 3) * (D + 1) ∧
      freeShift g z₀ ∈ F.cornerSet ∧
      ∃ u ∈ (F.reg z₀).toSet, ∃ w ∈ (F.reg (freeShift g z₀)).toSet,
        Combinatorics.Grid.intLInfDist u (g + w) ≤ (2 * t + 1) * (D + 1) := by
  rw [nearbyFinset_def]
  simp only [Finset.mem_filter, mem_supBallFinset_iff]

lemma mem_nearbyFinset_of_dist_le {t : ℕ} {z₀ : addFreePart Bool (Fin n → ℤ)}
    (hz₀ : z₀ ∈ F.cornerSet) {g : Fin n → ℤ} (hzc : freeShift g z₀ ∈ F.cornerSet)
    {u w : Fin n → ℤ} (hu : u ∈ (F.reg z₀).toSet) (hw : w ∈ (F.reg (freeShift g z₀)).toSet)
    (hdist : Combinatorics.Grid.intLInfDist u (g + w) ≤ (2 * t + 1) * (D + 1)) :
    g ∈ F.nearbyFinset t z₀ := by
  refine (F.mem_nearbyFinset_iff).mpr ⟨?_, hzc, u, hu, w, hw, hdist⟩
  rw [intVecSupNorm_def, Finset.sup_le_iff]
  intro i _
  have hui := F.mem_reg_toSet_bounds hz₀ hu i
  have hwi := F.mem_reg_toSet_bounds hzc hw i
  have hdi := Combinatorics.Grid.intLInfDist_le_iff.mp hdist i
  change (u i - (g i + w i)).natAbs ≤ (2 * t + 1) * (D + 1) at hdi
  have hdiff : (2 * t + 3) * (D + 1) = (2 * t + 1) * (D + 1) + 2 * (D + 1) := by ring
  omega

private lemma pow_add_one_mul_le_self (m K : ℕ) (hK : 1 ≤ K) (k : ℕ) :
    (m * K + 1) ^ k ≤ (m * K) ^ k + k * (m + 1) ^ (k - 1) * K ^ (k - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp
    | succ k =>
      have hmk1 : m * K + 1 ≤ (m + 1) * K := by nlinarith
      have hmk2 : m * K ≤ (m + 1) * K := by nlinarith
      have h1 : (m * K + 1) ^ (k + 1) * (m * K) ≤
          (m * K) ^ (k + 1 + 1) + (k + 1) * (m + 1) ^ (k + 1) * K ^ (k + 1) := by
        calc (m * K + 1) ^ (k + 1) * (m * K)
            ≤ ((m * K) ^ (k + 1) + (k + 1) * (m + 1) ^ k * K ^ k) * (m * K) :=
              Nat.mul_le_mul_right _ ih
          _ = (m * K) ^ (k + 1 + 1) + (k + 1) * (m + 1) ^ k * K ^ k * (m * K) := by ring
          _ ≤ (m * K) ^ (k + 1 + 1) + (k + 1) * (m + 1) ^ k * K ^ k * ((m + 1) * K) :=
              Nat.add_le_add_left (Nat.mul_le_mul_left _ hmk2) _
          _ = (m * K) ^ (k + 1 + 1) + (k + 1) * (m + 1) ^ (k + 1) * K ^ (k + 1) := by ring
      have h2 : (m * K + 1) ^ (k + 1) ≤ (m + 1) ^ (k + 1) * K ^ (k + 1) := by
        calc (m * K + 1) ^ (k + 1) ≤ ((m + 1) * K) ^ (k + 1) := Nat.pow_le_pow_left hmk1 _
          _ = (m + 1) ^ (k + 1) * K ^ (k + 1) := mul_pow _ _ _
      calc (m * K + 1) ^ (k + 2)
          = (m * K + 1) ^ (k + 1) * (m * K) + (m * K + 1) ^ (k + 1) := by ring
        _ ≤ (m * K) ^ (k + 1 + 1) + (k + 1) * (m + 1) ^ (k + 1) * K ^ (k + 1) +
            (m + 1) ^ (k + 1) * K ^ (k + 1) := Nat.add_le_add h1 h2
        _ = (m * K) ^ (k + 2) + (k + 2) * (m + 1) ^ (k + 1) * K ^ (k + 1) := by ring

private lemma pow_add_one_lt_of_vol_D_le (t D : ℕ) (hn : 1 ≤ n)
    (hvol : n * (4 * t + 6) ^ (n - 1) ≤ D) :
    ((4 * t + 5) * (D + 1) + 1) ^ n < ((4 * t + 5) ^ n + 1) * (D + 1) ^ n := by
  have hK : 1 ≤ D + 1 := Nat.le_add_left 1 D
  have hle := pow_add_one_mul_le_self (4 * t + 5) (D + 1) hK n
  have h1 : n * (4 * t + 5 + 1) ^ (n - 1) * (D + 1) ^ (n - 1) ≤ D * (D + 1) ^ (n - 1) :=
    Nat.mul_le_mul_right _ (by simpa using hvol)
  have hpow_pos : 0 < (D + 1) ^ (n - 1) := Nat.pow_pos hK
  have h2 : D * (D + 1) ^ (n - 1) < (D + 1) * (D + 1) ^ (n - 1) :=
    (Nat.mul_lt_mul_right hpow_pos).mpr (Nat.lt_succ_self D)
  have h3 : (D + 1) * (D + 1) ^ (n - 1) = (D + 1) ^ n := by
    have : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
    conv_rhs => rw [this, pow_succ']
  calc ((4 * t + 5) * (D + 1) + 1) ^ n
      ≤ ((4 * t + 5) * (D + 1)) ^ n + n * (4 * t + 5 + 1) ^ (n - 1) * (D + 1) ^ (n - 1) := hle
    _ < ((4 * t + 5) * (D + 1)) ^ n + (D + 1) ^ n := Nat.add_lt_add_left (by omega) _
    _ = ((4 * t + 5) ^ n + 1) * (D + 1) ^ n := by rw [mul_pow]; ring

/-- Volume bound on the number of nearby canonical corners:
`(F.nearbyFinset t z₀).card ≤ (4 * t + 5) ^ n`. -/
theorem card_nearby_corners_le (t : ℕ) (hvol : n * (4 * t + 6) ^ (n - 1) ≤ D)
    {z₀ : addFreePart Bool (Fin n → ℤ)} (hz₀ : z₀ ∈ F.cornerSet) :
    (F.nearbyFinset t z₀).card ≤ (4 * t + 5) ^ n := by
  let S := F.nearbyFinset t z₀
  let lo : ℤ := -(((2 * t + 2 : ℕ) * (D + 1) : ℕ) : ℤ)
  let hi : ℤ := (((2 * t + 3 : ℕ) * (D + 1) : ℕ) : ℤ)
  let box : Finset (Fin n → ℤ) := Combinatorics.Grid.gridBox n (fun _ ↦ lo) (fun _ ↦ hi)
  let piece : (Fin n → ℤ) → Finset (Fin n → ℤ) := fun g ↦
    (F.reg (freeShift g z₀)).toFinset.map (Equiv.addLeft g).toEmbedding
  have hpiece_card : ∀ g : Fin n → ℤ, (D + 1) ^ n ≤ (piece g).card := fun g ↦ by
    rw [Finset.card_map, Combinatorics.Grid.GenIntRect.card_toFinset]
    calc (D + 1) ^ n = ∏ _i : Fin n, (D + 1) := by simp
      _ ≤ ∏ i : Fin n, (F.reg (freeShift g z₀)).sideCard i :=
        Finset.prod_le_prod fun i _ ↦ F.D_add_one_le_sideCard (freeShift g z₀) i
  have hpiece_disj : (S : Set (Fin n → ℤ)).PairwiseDisjoint piece := by
    intro g₁ hg₁ g₂ hg₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases Finset.mem_map.mp hx₁ with ⟨w₁, hw₁, rfl⟩
    rcases Finset.mem_map.mp hx₂ with ⟨w₂, hw₂, hwEq⟩
    have hw₁s : w₁ ∈ (F.reg (freeShift g₁ z₀)).toSet :=
      (Combinatorics.Grid.GenIntRect.mem_toFinset).mp hw₁
    have hw₂s : w₂ ∈ (F.reg (freeShift g₂ z₀)).toSet :=
      (Combinatorics.Grid.GenIntRect.mem_toFinset).mp hw₂
    have hE₁ : F.E (freeShift g₁ z₀) (freeShift (g₁ + w₁) z₀) := by
      rw [add_comm, freeShift_add, F.E_freeShift_iff]; exact hw₁s
    have hE₂ : F.E (freeShift g₂ z₀) (freeShift (g₁ + w₁) z₀) := by
      have hwEq' : g₂ + w₂ = g₁ + w₁ := hwEq
      rw [← hwEq', add_comm, freeShift_add, F.E_freeShift_iff]; exact hw₂s
    have hE₁₂ : F.E (freeShift g₁ z₀) (freeShift g₂ z₀) :=
      F.E_equiv.trans hE₁ (F.E_equiv.symm hE₂)
    have hc₁ := (F.mem_nearbyFinset_iff.mp (Finset.mem_coe.mp hg₁)).2.1
    have hc₂ := (F.mem_nearbyFinset_iff.mp (Finset.mem_coe.mp hg₂)).2.1
    have hce := (F.E_iff_cornerOf_eq _ _).mp hE₁₂
    rw [F.cornerOf_eq_self hc₁, F.cornerOf_eq_self hc₂] at hce
    exact hne (freeShift_eq_iff_eq.mp hce)
  have hsub_box : S.biUnion piece ⊆ box := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨g, hgS, hxp⟩
    rcases Finset.mem_map.mp hxp with ⟨y, hy, rfl⟩
    obtain ⟨_, hzc, u, hu, w, hw, hdist⟩ := F.mem_nearbyFinset_iff.mp hgS
    have hys : y ∈ (F.reg (freeShift g z₀)).toSet :=
      (Combinatorics.Grid.GenIntRect.mem_toFinset).mp hy
    rw [Combinatorics.Grid.mem_gridBox]
    intro i
    have hui := F.mem_reg_toSet_bounds hz₀ hu i
    have hwi := F.mem_reg_toSet_bounds hzc hw i
    have hyi := F.mem_reg_toSet_bounds hzc hys i
    have hdi := Combinatorics.Grid.intLInfDist_le_iff.mp hdist i
    change (u i - (g i + w i)).natAbs ≤ (2 * t + 1) * (D + 1) at hdi
    have hdi' : |u i - (g i + w i)| ≤ (((2 * t + 1) * (D + 1) : ℕ) : ℤ) := by
      simpa [Int.natCast_natAbs] using Int.ofNat_le.mpr hdi
    have habs := abs_le.mp hdi'
    change lo ≤ g i + y i ∧ g i + y i ≤ hi
    dsimp only [lo, hi]
    push_cast at habs ⊢
    constructor <;> linarith
  have hbox_card : box.card = ((4 * t + 5) * (D + 1) + 1) ^ n := by
    dsimp only [box]
    rw [Combinatorics.Grid.gridBox_def, Fintype.card_piFinset]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc]
    congr 1
    have hspan : hi + 1 - lo = (((4 * t + 5) * (D + 1) + 1 : ℕ) : ℤ) := by
      dsimp only [lo, hi]; push_cast; ring
    rw [hspan, Int.toNat_natCast]
  have hchain : S.card * (D + 1) ^ n < ((4 * t + 5) ^ n + 1) * (D + 1) ^ n := by
    calc S.card * (D + 1) ^ n
        = ∑ _g ∈ S, (D + 1) ^ n := by simp [mul_comm]
      _ ≤ ∑ g ∈ S, (piece g).card := Finset.sum_le_sum fun g _ ↦ hpiece_card g
      _ = (S.biUnion piece).card := (Finset.card_biUnion hpiece_disj).symm
      _ ≤ box.card := Finset.card_le_card hsub_box
      _ = ((4 * t + 5) * (D + 1) + 1) ^ n := hbox_card
      _ < ((4 * t + 5) ^ n + 1) * (D + 1) ^ n := pow_add_one_lt_of_vol_D_le t D F.hn hvol
  have hpow_pos : 0 < (D + 1) ^ n := Nat.pow_pos (Nat.le_add_left 1 D)
  exact Nat.lt_succ_iff.mp ((Nat.mul_lt_mul_right hpow_pos).mp hchain)

end ClopenFramework

end ClopenMarkerFramework

/-! ### 2. Intended-Domain Non-Vacuity Witness -/

section Witnesses

/-- Concrete non-vacuity witness instantiating `exists_constructionParams` and
`exists_clopenFramework` for `n = 2`, `d₀ = 2`, and the standard basis `S₀ = {e₀, e₁}`. -/
theorem exists_two_dim_constructionParams_and_clopenFramework_witness :
    let S₀ : Set (Fin 2 → ℤ) :=
      {Combinatorics.Grid.stdBasisVec 2 0, Combinatorics.Grid.stdBasisVec 2 1}
    ∃ (P : ConstructionParams 2 2 S₀) (F : ClopenFramework 2 P.D P.delta)
      (z₀ : addFreePart Bool (Fin 2 → ℤ)),
      z₀ ∈ F.cornerSet ∧ 4 ≤ P.Q ∧ 4 ≤ P.a ∧
      1 ≤ (F.nearbyFinset P.t z₀).card ∧ (F.nearbyFinset P.t z₀).card ≤ P.N₀ := by
  let S₀ : Set (Fin 2 → ℤ) :=
    {Combinatorics.Grid.stdBasisVec 2 0, Combinatorics.Grid.stdBasisVec 2 1}
  have hS₀_fin : S₀.Finite := (Set.finite_singleton _).insert _
  have h0 : (0 : Fin 2 → ℤ) ∉ S₀ := by
    rintro (h | h)
    · have := congrFun h 0; simp [Combinatorics.Grid.stdBasisVec_self] at this
    · have := congrFun h 1; simp [Combinatorics.Grid.stdBasisVec_self] at this
  have hgen : AddSubgroup.closure S₀ = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x = x 0 • Combinatorics.Grid.stdBasisVec 2 0 +
        x 1 • Combinatorics.Grid.stdBasisVec 2 1 := by
      ext i; fin_cases i <;>
        simp [Combinatorics.Grid.stdBasisVec_self, Combinatorics.Grid.stdBasisVec_ne]
    rw [hx]
    exact AddSubgroup.add_mem _
      (AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Or.inl rfl)) _)
      (AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Or.inr rfl)) _)
  obtain ⟨P⟩ := exists_constructionParams (by decide : 1 ≤ 2) (by decide : 1 ≤ 2) hS₀_fin h0 hgen
  obtain ⟨F⟩ := exists_clopenFramework P.hn P.one_le_D P.one_le_delta
  have := nontrivial_addFreePart_bool_intVec 2
  obtain ⟨x⟩ := (inferInstance : Nonempty (addFreePart Bool (Fin 2 → ℤ)))
  let z₀ := F.cornerOf x
  have hz₀ : z₀ ∈ F.cornerSet := F.cornerOf_mem_cornerSet x
  have h0_mem : (0 : Fin 2 → ℤ) ∈ F.nearbyFinset P.t z₀ :=
    F.mem_nearbyFinset_of_dist_le (u := 0) (w := 0) hz₀ (by simpa using hz₀)
      (F.zero_mem_reg z₀) (by simpa using F.zero_mem_reg z₀) (by simp)
  exact ⟨P, F, z₀, hz₀, P.two_mul_le_Q, P.two_mul_le_a, Finset.card_pos.mpr ⟨0, h0_mem⟩,
    P.N₀_eq ▸ F.card_nearby_corners_le P.t P.vol_D_le hz₀⟩

end Witnesses

end Papers.arxiv_2606_15627
