module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Su Gao, Tianhao Wang, "Strong Marker Sets for Arbitrary Generating Sets", arXiv:2606.15627,
https://arxiv.org/abs/2606.15627. Original paper copyright (c) 2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2606_15627.PolyhedraDefs

/-!
# Face Crossing Equivalence, Polyhedral Slicing, and Polyhedron Division

Formalization of the face-crossing equivalence (`crossesPoly_iff_crosses`), the polyhedral slicing
lemmas (`exists_polyhedron_layers`, `exists_polyhedron_layers_subset`), the literal set-difference
counterexample (`not_exists_polyhedron_division_sdiff_eq`), and the repaired polyhedron division
lemma (`exists_polyhedron_division`) from Su Gao and Tianhao Wang, *Strong Marker Sets for
Arbitrary Generating Sets* (`arXiv:2606.15627`).

## Main declarations

- `Papers.arxiv_2606_15627.crossesPoly_iff_crosses`: for a bounded polyhedron and nonzero
  direction `v`, crossing a face is equivalent to crossing the polyhedron.
- `Papers.arxiv_2606_15627.coord_image_eq_Icc_of_nonempty_compact_convex`: compact convex
  coordinate projections are closed bounded intervals `[sInf, sSup]` with diameter `sSup - sInf`.
- `Papers.arxiv_2606_15627.exists_polyhedron_layers`: slicing a full-dimensional polyhedron
  whose `v`-lines have $\pi_i$-projection diameter at least `d` into $\lceil l / d \rceil$
  bounded $(n-1)$-dimensional integer-normal polyhedra with normal $e_i$ and pairwise distance at
  least `d`.
- `Papers.arxiv_2606_15627.exists_polyhedron_layers_subset`: interior-slice variant yielding
  $E_j = \{x \in F \mid x_i = c_j\} \subseteq F$ while appending only $\pm e_i$ to `specs`.
- `Papers.arxiv_2606_15627.not_exists_polyhedron_division_sdiff_eq`: explicit $1$-dimensional
  counterexample (`R = [0, 2]`, `S = [0, 1]`) showing `R \ S` is not a finite union of closed
  polyhedra.
- `Papers.arxiv_2606_15627.exists_polyhedron_division`: decomposing $\overline{R \setminus S}$
  into at most $2^{qL}$ pairwise interior-disjoint $n$-dimensional $\le (p + qL)$-hedra.

## Source correspondence

- `SMLAG.tex`:
  - Face crossing equivalence (Section 2.3, lines 349–353): `crossesPoly_iff_crosses`.
  - Lemma 3.1 (Section 3.1, lines 392–434): `exists_polyhedron_layers`,
    `exists_polyhedron_layers_subset`.
  - Lemma 3.6 (Section 3.4, lines 609–636):
    `not_exists_polyhedron_division_sdiff_eq`, `exists_polyhedron_division`.

## Formalization Notes

In Lemma 3.6 (`SMLAG.tex`, lines 611–636), the literal
set difference $R \setminus S$ need not be closed (even for $n = 1$, $L = 1$, $R = [0, 2]$,
$S = [0, 1]$), whereas any finite union of closed polyhedra is closed
(`not_exists_polyhedron_division_sdiff_eq`). Replacing $R \setminus S$ by its closure
$\overline{R \setminus S}$ recovers the exact decomposition (`exists_polyhedron_division`),
preserving $R \setminus S \subseteq \bigcup_{T \in \mathcal{T}} T \subseteq R$ and
$\mathrm{int}(T) \cap S = \varnothing$ for every piece $T \in \mathcal{T}$.
-/

public section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace Papers.arxiv_2606_15627

private lemma inner_single_one {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ⟪x, EuclideanSpace.single i (1 : ℝ)⟫ = x i := by
  simpa using EuclideanSpace.inner_single_right (𝕜 := ℝ) i (1 : ℝ) x

/-- For a bounded polyhedron `H = polyhedronOfSpecs specs` and nonzero direction `v`, `CrossesPoly`
is equivalent to `Crosses H v x`. -/
theorem crossesPoly_iff_crosses {m n : ℕ} {specs : Fin m → HalfSpaceSpec n}
    (hbd : Bornology.IsBounded (polyhedronOfSpecs specs))
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) (x : EuclideanSpace ℝ (Fin n)) :
    CrossesPoly specs v x ↔ Crosses (polyhedronOfSpecs specs) v x := by
  refine ⟨CrossesPoly.crosses, fun hx ↦ ?_⟩
  rcases crosses_iff.mp hx with ⟨a₀, ha₀⟩
  let S : Set ℝ := {t : ℝ | x + t • v ∈ polyhedronOfSpecs specs}
  let f : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ x + t • v
  have hf_emb : Topology.IsClosedEmbedding f := by
    have hcomp : f = (· + x) ∘ fun t : ℝ ↦ t • v := by ext t; simp [f, add_comm]
    rw [hcomp]
    exact (Homeomorph.addRight x).isClosedEmbedding.comp (isClosedEmbedding_smul_left hv)
  have hS_cpt : IsCompact S :=
    hf_emb.isCompact_preimage (Metric.isCompact_of_isClosed_isBounded
      (isClosed_polyhedronOfSpecs specs) hbd)
  obtain ⟨t_max, ht_mem, ht_max⟩ := hS_cpt.exists_isGreatest ⟨a₀, ha₀⟩
  have hex : ∃ j : Fin m, ⟪(x + t_max • v) - (specs j).point, (specs j).normal⟫ = 0 := by
    by_contra hall; push Not at hall
    have hlt : ∀ j : Fin m, ⟪(x + t_max • v) - (specs j).point, (specs j).normal⟫ < 0 :=
      fun j ↦ lt_of_le_of_ne (mem_polyhedronOfSpecs.mp ht_mem j) (hall j)
    have hcont : ∀ j : Fin m,
        Continuous (fun t : ℝ ↦ ⟪(x + t • v) - (specs j).point, (specs j).normal⟫) :=
      fun j ↦ ((continuous_const.add (continuous_id.smul continuous_const)).sub
        continuous_const).inner continuous_const
    have hnhds : ∀ j : Fin m,
        ∀ᶠ t in 𝓝 t_max, ⟪(x + t • v) - (specs j).point, (specs j).normal⟫ < 0 := fun j ↦
      (hcont j).continuousAt.eventually_lt continuousAt_const (hlt j)
    obtain ⟨t, ht_gt, ht_all⟩ := (Filter.Eventually.and (self_mem_nhdsWithin (s := Ioi t_max))
      ((Filter.eventually_all.mpr hnhds).filter_mono
        (nhdsWithin_le_nhds (s := Ioi t_max)))).exists
    have ht_S : t ∈ S := mem_polyhedronOfSpecs.mpr fun j ↦ (ht_all j).le
    linarith [mem_Ioi.mp ht_gt, ht_max ht_S]
  obtain ⟨j, hj⟩ := hex
  exact crossesPoly_iff.mpr
    ⟨j, crosses_iff.mpr ⟨t_max, HalfSpaceSpec.mem_hyperplane.mpr hj, ht_mem⟩⟩

/-- The image of a nonempty compact convex set in `EuclideanSpace ℝ (Fin n)` under coordinate
projection `i` is the closed interval `[sInf, sSup]` with diameter `sSup - sInf`. -/
lemma coord_image_eq_Icc_of_nonempty_compact_convex {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hne : K.Nonempty) (hcpt : IsCompact K)
    (hconv : Convex ℝ K) (i : Fin n) :
    let S : Set ℝ := (fun y : EuclideanSpace ℝ (Fin n) ↦ y i) '' K
    S.Nonempty ∧ BddBelow S ∧ BddAbove S ∧
      S = Set.Icc (sInf S) (sSup S) ∧ Metric.diam S = sSup S - sInf S := by
  intro S
  have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦ y i) :=
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin n ↦ ℝ) i).continuous
  have hScpt : IsCompact S := hcpt.image hcont
  have hSne : S.Nonempty := hne.image _
  have hSbb : BddBelow S := hScpt.bddBelow
  have hSba : BddAbove S := hScpt.bddAbove
  have hSconn : IsPreconnected S := hconv.isPreconnected.image _ hcont.continuousOn
  have hinf_mem : sInf S ∈ S := hScpt.isClosed.csInf_mem hSne hSbb
  have hsup_mem : sSup S ∈ S := hScpt.isClosed.csSup_mem hSne hSba
  have hSeq : S = Set.Icc (sInf S) (sSup S) :=
    Subset.antisymm (fun _ ht ↦ ⟨csInf_le hSbb ht, le_csSup hSba ht⟩)
      (hSconn.Icc_subset hinf_mem hsup_mem)
  have hdiam : Metric.diam S = sSup S - sInf S := by
    conv_lhs => rw [hSeq]
    exact Real.diam_Icc (csInf_le hSbb hsup_mem)
  exact ⟨hSne, hSbb, hSba, hSeq, hdiam⟩

private lemma sInf_lt_sSup_coord_of_nonempty_interior {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hbd : Bornology.IsBounded K)
    (hint : (interior K).Nonempty) (k : Fin n) :
    sInf ((fun y : EuclideanSpace ℝ (Fin n) ↦ y k) '' K) <
      sSup ((fun y : EuclideanSpace ℝ (Fin n) ↦ y k) '' K) := by
  obtain ⟨p₀, hp₀⟩ := hint
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp isOpen_interior p₀ hp₀
  let e_k : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single k (1 : ℝ)
  have he_norm : ‖e_k‖ = 1 := by simp [e_k]
  have hminus : p₀ - (r / 2) • e_k ∈ K := interior_subset (hr_ball (by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg (by positivity), he_norm, mul_one]; linarith))
  have hplus : p₀ + (r / 2) • e_k ∈ K := interior_subset (hr_ball (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by positivity), he_norm, mul_one]; linarith))
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin n))).mp hbd
  have hcoord : ∀ y ∈ K, |y k| ≤ R := fun y hyK ↦ by
    have hyR : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hyK
    exact (PiLp.norm_apply_le y k).trans hyR
  have hSba : BddAbove ((fun y : EuclideanSpace ℝ (Fin n) ↦ y k) '' K) :=
    ⟨R, by rintro _ ⟨y, hyK, rfl⟩; exact (le_abs_self _).trans (hcoord y hyK)⟩
  have hSbb : BddBelow ((fun y : EuclideanSpace ℝ (Fin n) ↦ y k) '' K) :=
    ⟨-R, by rintro _ ⟨y, hyK, rfl⟩; linarith [neg_abs_le (y k), hcoord y hyK]⟩
  have hinf_le : sInf ((fun y : EuclideanSpace ℝ (Fin n) ↦ y k) '' K) ≤ p₀ k - r / 2 :=
    csInf_le hSbb ⟨p₀ - (r / 2) • e_k, hminus, by simp [e_k]⟩
  have hle_sup : p₀ k + r / 2 ≤ sSup ((fun y : EuclideanSpace ℝ (Fin n) ↦ y k) '' K) :=
    le_csSup hSba ⟨p₀ + (r / 2) • e_k, hplus, by simp [e_k]⟩
  linarith

private noncomputable def layerSliceSpecs {n : ℕ} (hn : 1 ≤ n) (i : Fin n)
    (infK supK : Fin n → ℝ) (c : ℝ) : Fin (2 * n) → HalfSpaceSpec n :=
  let σ : Equiv.Perm (Fin n) := Equiv.swap ⟨0, hn⟩ i
  fun r ↦
    if hr : r.1 < n then
      let k : Fin n := σ ⟨r.1, hr⟩
      { point := (if k = i then c else supK k) • EuclideanSpace.single k (1 : ℝ)
        normal := EuclideanSpace.single k (1 : ℝ)
        normal_ne := fun h0 ↦ by
          have := congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x k) h0; simp at this }
    else
      let k : Fin n := σ ⟨r.1 - n, by omega⟩
      { point := (if k = i then c else infK k) • EuclideanSpace.single k (1 : ℝ)
        normal := -EuclideanSpace.single k (1 : ℝ)
        normal_ne := fun h0 ↦ by
          have := congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x k) h0; simp at this }

private lemma layerSliceSpecs_zero_normal {n : ℕ} (hn : 1 ≤ n) (i : Fin n)
    (infK supK : Fin n → ℝ) (c : ℝ) :
    (layerSliceSpecs hn i infK supK c ⟨0, by omega⟩).normal =
      EuclideanSpace.single i (1 : ℝ) := by
  dsimp only [layerSliceSpecs]
  simp only [show (0 : ℕ) < n by omega, dite_true]
  change EuclideanSpace.single (Equiv.swap ⟨0, hn⟩ i ⟨0, hn⟩) (1 : ℝ) = _
  rw [Equiv.swap_apply_left]

private lemma isIntNormal_layerSliceSpecs {n : ℕ} (hn : 1 ≤ n) (i : Fin n)
    (infK supK : Fin n → ℝ) (c : ℝ) (r : Fin (2 * n)) :
    (layerSliceSpecs hn i infK supK c r).IsIntNormal := by
  dsimp only [layerSliceSpecs]
  by_cases hr : r.1 < n
  · simp only [hr, dite_true]
    refine HalfSpaceSpec.isIntNormal_iff.mpr
      ⟨Combinatorics.Grid.stdBasisVec n (Equiv.swap ⟨0, hn⟩ i ⟨r.1, hr⟩), fun m ↦ ?_⟩
    change (EuclideanSpace.single (Equiv.swap ⟨0, hn⟩ i ⟨r.1, hr⟩) (1 : ℝ)) m = _
    rw [← intToEuclid_stdBasisVec, intToEuclid_apply]
  · simp only [hr, dite_false]
    refine HalfSpaceSpec.isIntNormal_iff.mpr
      ⟨-Combinatorics.Grid.stdBasisVec n
        (Equiv.swap ⟨0, hn⟩ i ⟨r.1 - n, by omega⟩), fun m ↦ ?_⟩
    change (-EuclideanSpace.single (Equiv.swap ⟨0, hn⟩ i ⟨r.1 - n, by omega⟩) (1 : ℝ)) m = _
    rw [← intToEuclid_stdBasisVec, ← intToEuclid_neg, intToEuclid_apply]

private lemma mem_polyhedronOfSpecs_layerSliceSpecs {n : ℕ} (hn : 1 ≤ n) (i : Fin n)
    {infK supK : Fin n → ℝ} {c : ℝ} (hc : infK i ≤ c ∧ c ≤ supK i)
    (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ polyhedronOfSpecs (layerSliceSpecs hn i infK supK c) ↔
      x i = c ∧ ∀ k : Fin n, infK k ≤ x k ∧ x k ≤ supK k := by
  let σ : Equiv.Perm (Fin n) := Equiv.swap ⟨0, hn⟩ i
  rw [mem_polyhedronOfSpecs]
  constructor
  · intro hx
    have hk_bounds : ∀ k : Fin n,
        (if k = i then c else infK k) ≤ x k ∧ x k ≤ (if k = i then c else supK k) := by
      intro k
      let idx : Fin n := σ.symm k
      have hσ : σ idx = k := σ.apply_symm_apply k
      have hup : ⟪x - (layerSliceSpecs hn i infK supK c ⟨idx.1, by omega⟩).point,
          (layerSliceSpecs hn i infK supK c ⟨idx.1, by omega⟩).normal⟫ ≤ 0 := hx ⟨idx.1, by omega⟩
      have hlo : ⟪x - (layerSliceSpecs hn i infK supK c ⟨n + idx.1, by omega⟩).point,
          (layerSliceSpecs hn i infK supK c ⟨n + idx.1, by omega⟩).normal⟫ ≤ 0 :=
        hx ⟨n + idx.1, by omega⟩
      dsimp only [layerSliceSpecs] at hup hlo
      simp only [idx.isLt, dite_true] at hup
      have hnot : ¬ (n + idx.1 < n) := by omega
      simp only [hnot, dite_false] at hlo
      have hidx_eq : (⟨n + idx.1 - n, by omega⟩ : Fin n) = idx :=
        Fin.ext (Nat.add_sub_cancel_left n idx.1)
      rw [hidx_eq] at hlo
      rw [hσ] at hup hlo
      rw [inner_sub_left, inner_single_one, real_inner_smul_left, inner_single_one,
        PiLp.single_eq_same, mul_one, sub_nonpos] at hup
      rw [inner_sub_left, inner_neg_right, inner_neg_right, inner_single_one,
        real_inner_smul_left, inner_single_one, PiLp.single_eq_same, mul_one,
        neg_sub_neg, sub_nonpos] at hlo
      exact ⟨hlo, hup⟩
    have hxi : x i = c := by
      have hi := hk_bounds i; simp only [ite_true] at hi; exact le_antisymm hi.2 hi.1
    refine ⟨hxi, fun k ↦ ?_⟩
    by_cases hki : k = i
    · subst hki; rw [hxi]; exact hc
    · simpa [hki] using hk_bounds k
  · rintro ⟨hxi, hk⟩ r
    dsimp only [layerSliceSpecs]
    by_cases hr : r.1 < n
    · simp only [hr, dite_true]
      let k : Fin n := σ ⟨r.1, hr⟩
      rw [inner_sub_left, inner_single_one, real_inner_smul_left, inner_single_one,
        PiLp.single_eq_same, mul_one, sub_nonpos]
      change x k ≤ if k = i then c else supK k
      split_ifs with hki
      · rw [hki, hxi]
      · exact (hk k).2
    · simp only [hr, dite_false]
      let k : Fin n := σ ⟨r.1 - n, by omega⟩
      rw [inner_sub_left, inner_neg_right, inner_neg_right, inner_single_one,
        real_inner_smul_left, inner_single_one, PiLp.single_eq_same, mul_one,
        neg_sub_neg, sub_nonpos]
      change (if k = i then c else infK k) ≤ x k
      split_ifs with hki
      · rw [hki, hxi]
      · exact (hk k).1

/-- **Slicing lemma**: for `n ≥ 1`, `d > 0`, direction `v` with `v i ≠ 0`,
and an `n`-dimensional polyhedron `F` such that every line parallel to `v` meeting `F` has
$\pi_i$-projection diameter at least `d`, let `l = sSup (π_i '' F) - sInf (π_i '' F)` and
`K = Nat.ceil (l / d)`. Then there exist `K` bounded `(n - 1)`-dimensional integer-normal polyhedra
`E j` having `e_i` as a normal vector, pairwise separated by distance at least `d`, such that
every point crossing `F` in direction `v` crosses some `E j`. -/
theorem exists_polyhedron_layers {n : ℕ} (hn : 1 ≤ n) {d : ℝ} (hd : 0 < d)
    (i : Fin n) {v : EuclideanSpace ℝ (Fin n)} (hvi : v i ≠ 0)
    {F : Set (EuclideanSpace ℝ (Fin n))} (hF : IsPolyhedronDim n F)
    (hslice : ∀ x ∈ F, d ≤ Metric.diam ((fun y : EuclideanSpace ℝ (Fin n) ↦ y i) ''
      {y ∈ F | ∃ a : ℝ, y = x + a • v})) :
    let l := sSup ((fun y : EuclideanSpace ℝ (Fin n) ↦ y i) '' F) -
      sInf ((fun y : EuclideanSpace ℝ (Fin n) ↦ y i) '' F)
    let K := Nat.ceil (l / d)
    ∃ E : Fin K → Set (EuclideanSpace ℝ (Fin n)),
      (∀ j : Fin K, IsPolyhedronDim (n - 1) (E j) ∧
        ∃ c : ℝ, ∀ y ∈ E j, y i = c) ∧
      (∀ j : Fin K, ∃ specs : Fin (2 * n) → HalfSpaceSpec n,
        (∀ r, (specs r).IsIntNormal) ∧
        E j = polyhedronOfSpecs specs ∧
        (specs ⟨0, by omega⟩).normal = EuclideanSpace.single i (1 : ℝ)) ∧
      (∀ j₁ j₂ : Fin K, j₁ ≠ j₂ → ENNReal.ofReal d ≤ setEuclidDist (E j₁) (E j₂)) ∧
      (∀ x : EuclideanSpace ℝ (Fin n), Crosses F v x → ∃ j : Fin K, Crosses (E j) v x) := by
  intro l K
  let infK : Fin n → ℝ := fun k ↦ sInf ((fun y : EuclideanSpace ℝ (Fin n) ↦ y k) '' F)
  let supK : Fin n → ℝ := fun k ↦ sSup ((fun y : EuclideanSpace ℝ (Fin n) ↦ y k) '' F)
  let a : ℝ := infK i
  let b : ℝ := supK i
  obtain ⟨m, hmF⟩ := (isPolyhedronDim_iff.mp hF).1
  have hF_ndim : IsNDimLeMHedron m F :=
    isNDimLeMHedron_iff.mpr ⟨hmF, (isPolyhedronDim_iff.mp hF).2⟩
  have hF_int : (interior F).Nonempty := hF_ndim.nonempty_interior
  have hcoord_lt : ∀ k : Fin n, infK k < supK k := fun k ↦
    sInf_lt_sSup_coord_of_nonempty_interior hF.isBounded hF_int k
  have hcoord_le : ∀ k : Fin n, infK k ≤ supK k := fun k ↦ (hcoord_lt k).le
  have hl_pos : 0 < l := by have := hcoord_lt i; dsimp only [l]; linarith [a, b]
  have hc_bounds : ∀ j : Fin K, a ≤ a + (j.1 : ℝ) * d ∧ a + (j.1 : ℝ) * d ≤ b := by
    intro j
    have hK_pos : 0 < K := Nat.ceil_pos.mpr (div_pos hl_pos hd)
    have hj_lt : (j.1 : ℝ) < l / d := by
      have hj1 : j.1 ≤ K - 1 := Nat.le_sub_one_of_lt j.isLt
      have hceil := Nat.ceil_lt_add_one (div_nonneg hl_pos.le hd.le)
      have hj_real : (j.1 : ℝ) ≤ (K : ℝ) - 1 := by
        have : (j.1 : ℝ) ≤ ((K - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hj1
        rwa [Nat.cast_sub (Nat.succ_le_of_lt hK_pos), Nat.cast_one] at this
      linarith
    have hjd_lt : (j.1 : ℝ) * d < l := (lt_div_iff₀ hd).mp hj_lt
    exact ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hd.le),
      by dsimp only [l, a, b] at hjd_lt ⊢; linarith⟩
  let c : Fin K → ℝ := fun j ↦ a + (j.1 : ℝ) * d
  let specs : Fin K → Fin (2 * n) → HalfSpaceSpec n := fun j ↦
    layerSliceSpecs hn i infK supK (c j)
  let E : Fin K → Set (EuclideanSpace ℝ (Fin n)) := fun j ↦ polyhedronOfSpecs (specs j)
  have hE_mem : ∀ j x, x ∈ E j ↔ x i = c j ∧ ∀ k, infK k ≤ x k ∧ x k ≤ supK k := fun j x ↦
    mem_polyhedronOfSpecs_layerSliceSpecs hn i (hc_bounds j) x
  refine ⟨E, ?_, ?_, ?_, ?_⟩
  · intro j
    let y₀ : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 (fun k ↦ if k = i then c j else (infK k + supK k) / 2)
    have hy₀ : y₀ ∈ E j := (hE_mem j y₀).mpr ⟨by simp [y₀], fun k ↦ by
      by_cases hki : k = i
      · subst hki; simp only [y₀, ite_true]; exact hc_bounds j
      · simp [y₀, hki]; constructor <;> linarith [hcoord_le k]⟩
    have hbd : Bornology.IsBounded (E j) := by
      let B : Fin n → ℝ := fun k ↦ max |infK k| |supK k|
      refine (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin n))).mpr
        ⟨√(∑ k : Fin n, (B k) ^ 2), fun x hx ↦ ?_⟩
      have hx_bounds := ((hE_mem j x).mp hx).2
      rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
      apply Real.sqrt_le_sqrt
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hle : |infK k| ≤ B k := le_max_left _ _
      have hge : |supK k| ≤ B k := le_max_right _ _
      have hB : |x k| ≤ B k := abs_le.mpr
        ⟨by linarith [neg_abs_le (infK k), (hx_bounds k).1],
         by linarith [le_abs_self (supK k), (hx_bounds k).2]⟩
      rw [Real.norm_eq_abs]
      exact sq_le_sq' (by linarith [abs_nonneg (x k)]) hB
    have hV_eq : vectorSpan ℝ (E j) = (Submodule.span ℝ {EuclideanSpace.single i (1 : ℝ)})ᗮ := by
      refine le_antisymm ?_ ?_
      · rw [vectorSpan_def, Submodule.span_le]
        rintro _ ⟨x, hx, y, hy, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right]
        change ⟪EuclideanSpace.single i (1 : ℝ), x -ᵥ y⟫ = 0
        rw [vsub_eq_sub, real_inner_comm, inner_sub_left, inner_single_one, inner_single_one]
        simp [((hE_mem j x).mp hx).1, ((hE_mem j y).mp hy).1]
      · intro w hw
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm, inner_single_one]
          at hw
        have he_mem : ∀ k : Fin n, k ≠ i →
            EuclideanSpace.single k (1 : ℝ) ∈ vectorSpan ℝ (E j) := by
          intro k hki
          let ε : ℝ := (supK k - infK k) / 2
          have hε : 0 < ε := by dsimp only [ε]; linarith [hcoord_lt k]
          let y₁ : EuclideanSpace ℝ (Fin n) := y₀ + ε • EuclideanSpace.single k (1 : ℝ)
          have hy₁ : y₁ ∈ E j := (hE_mem j y₁).mpr ⟨by
            simp [y₁, y₀, hki.symm], fun m ↦ by
            by_cases hmi : m = i
            · subst hmi; simp only [y₁, y₀, PiLp.add_apply, ite_true, PiLp.smul_apply,
                smul_eq_mul, PiLp.single_apply, hki.symm, ite_false, mul_zero, add_zero]
              exact hc_bounds j
            · by_cases hmk : m = k
              · subst hmk; simp [y₁, y₀, ε, hki]
                constructor <;> linarith [hcoord_le m]
              · simp [y₁, y₀, hmi, hmk]
                constructor <;> linarith [hcoord_le m]⟩
          have hsub : ε • EuclideanSpace.single k (1 : ℝ) ∈ vectorSpan ℝ (E j) := by
            simpa [y₁, vsub_eq_sub] using vsub_mem_vectorSpan ℝ hy₁ hy₀
          simpa [inv_smul_smul₀ hε.ne'] using (vectorSpan ℝ (E j)).smul_mem ε⁻¹ hsub
        have hw_sum : w = ∑ k ∈ Finset.univ.erase i, w k • EuclideanSpace.single k (1 : ℝ) := by
          ext m
          change w m = (PiLp.projₗ (p := 2) (𝕜 := ℝ) (fun _ : Fin n ↦ ℝ) m)
            (∑ k ∈ Finset.univ.erase i, w k • EuclideanSpace.single k (1 : ℝ))
          rw [map_sum]
          by_cases hmi : m = i
          · subst hmi; rw [hw]; symm
            exact Finset.sum_eq_zero fun k hk ↦ by
              simp [PiLp.projₗ_apply, (Finset.mem_erase.mp hk).1]
          · simp [Finset.mem_erase, hmi, PiLp.projₗ_apply]
        rw [hw_sum]
        exact Submodule.sum_mem _ fun k hk ↦
          Submodule.smul_mem _ (w k) (he_mem k (Finset.mem_erase.mp hk).1)
    have hdim : Module.finrank ℝ (vectorSpan ℝ (E j)) = n - 1 := by
      rw [hV_eq]
      have hei_ne : EuclideanSpace.single i (1 : ℝ) ≠ 0 := fun h0 ↦ by
        have := congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) h0; simp at this
      have hsum := Submodule.finrank_add_finrank_orthogonal
        (Submodule.span ℝ {EuclideanSpace.single i (1 : ℝ)})
      rw [finrank_span_singleton hei_ne, finrank_euclideanSpace_fin] at hsum
      omega
    exact ⟨isPolyhedronDim_iff.mpr ⟨⟨2 * n, isLeMHedron_iff.mpr ⟨⟨y₀, hy₀⟩, hbd, specs j, rfl⟩⟩,
      hdim⟩, c j, fun y hy ↦ ((hE_mem j y).mp hy).1⟩
  · intro j
    refine ⟨specs j, isIntNormal_layerSliceSpecs hn i infK supK (c j), rfl, ?_⟩
    exact layerSliceSpecs_zero_normal hn i infK supK (c j)
  · intro j₁ j₂ hne
    rw [ofReal_le_setEuclidDist_iff]
    intro x hx y hy
    have hxi : x i = c j₁ := ((hE_mem j₁ x).mp hx).1
    have hyi : y i = c j₂ := ((hE_mem j₂ y).mp hy).1
    have hne_val : j₁.1 ≠ j₂.1 := Fin.val_ne_of_ne hne
    have hdiff : d ≤ |x i - y i| := by
      rw [hxi, hyi]
      have hcalc : c j₁ - c j₂ = ((j₁.1 : ℤ) - (j₂.1 : ℤ) : ℤ) * d := by
        simp only [c, Int.cast_sub, Int.cast_natCast]; ring
      rw [hcalc, abs_mul, abs_of_pos hd]
      have h1 : (1 : ℝ) ≤ |(((j₁.1 : ℤ) - (j₂.1 : ℤ) : ℤ) : ℝ)| := by
        have hzne : (j₁.1 : ℤ) - (j₂.1 : ℤ) ≠ 0 := by omega
        have h1_int : ((1 : ℤ) : ℝ) ≤ ((|(j₁.1 : ℤ) - (j₂.1 : ℤ)| : ℤ) : ℝ) :=
          Int.cast_le.mpr (Int.one_le_abs hzne)
        simpa [Int.cast_abs] using h1_int
      exact (mul_le_mul_of_nonneg_right h1 hd.le).trans' (by linarith)
    have hcoord : |x i - y i| ≤ dist x y := by
      rw [dist_eq_norm]; simpa using PiLp.norm_apply_le (x - y) i
    exact hdiff.trans hcoord
  · intro x hx
    rcases crosses_iff.mp hx with ⟨a₀, ha₀⟩
    let x₀ : EuclideanSpace ℝ (Fin n) := x + a₀ • v
    let L : Set (EuclideanSpace ℝ (Fin n)) := {y ∈ F | ∃ t : ℝ, y = x₀ + t • v}
    have hL_ne : L.Nonempty := ⟨x₀, ha₀, 0, by simp⟩
    have hL_closed : IsClosed L := by
      have hv_ne : v ≠ 0 := fun h0 ↦ hvi (by simp [h0])
      let f : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ x₀ + t • v
      have hf_emb : Topology.IsClosedEmbedding f := by
        have hcomp : f = (· + x₀) ∘ fun t : ℝ ↦ t • v := by ext t; simp [f, add_comm]
        rw [hcomp]
        exact (Homeomorph.addRight x₀).isClosedEmbedding.comp (isClosedEmbedding_smul_left hv_ne)
      have hL_eq : L = F ∩ Set.range f := by ext y; simp [L, f, eq_comm]
      rw [hL_eq]; exact hF.isClosed.inter hf_emb.isClosed_range
    have hL_cpt : IsCompact L :=
      Metric.isCompact_of_isClosed_isBounded hL_closed (hF.isBounded.subset fun _ h ↦ h.1)
    have hL_conv : Convex ℝ L := by
      intro y₁ hy₁ y₂ hy₂ u₁ u₂ hu₁ hu₂ hu12
      rcases hy₁ with ⟨hy₁F, t₁, rfl⟩; rcases hy₂ with ⟨hy₂F, t₂, rfl⟩
      refine ⟨hF.convex hy₁F hy₂F hu₁ hu₂ hu12, u₁ * t₁ + u₂ * t₂, ?_⟩
      have hx_combo : u₁ • x₀ + u₂ • x₀ = x₀ := by rw [← add_smul, hu12, one_smul]
      simp only [smul_add, smul_smul]
      calc u₁ • x₀ + (u₁ * t₁) • v + (u₂ • x₀ + (u₂ * t₂) • v)
        _ = (u₁ • x₀ + u₂ • x₀) + ((u₁ * t₁) • v + (u₂ * t₂) • v) := by abel
        _ = x₀ + (u₁ * t₁ + u₂ * t₂) • v := by rw [hx_combo, add_smul]
    let I : Set ℝ := (fun y : EuclideanSpace ℝ (Fin n) ↦ y i) '' L
    obtain ⟨_, hIbb, hIba, hI_eq, hIdiam⟩ :=
      coord_image_eq_Icc_of_nonempty_compact_convex hL_ne hL_cpt hL_conv i
    let α : ℝ := sInf I
    let β : ℝ := sSup I
    have hI_eq' : I = Set.Icc α β := hI_eq
    have hI_diam : d ≤ β - α := by rw [← hIdiam]; exact hslice x₀ ha₀
    have hI_sub_F : I ⊆ (fun y : EuclideanSpace ℝ (Fin n) ↦ y i) '' F :=
      Set.image_mono fun _ h ↦ h.1
    have hF_coord := coord_image_eq_Icc_of_nonempty_compact_convex hF.nonempty hF.isCompact
      hF.convex i
    have hα_mem : α ∈ I := by rw [hI_eq']; exact ⟨le_rfl, by linarith⟩
    have hβ_mem : β ∈ I := by rw [hI_eq']; exact ⟨by linarith, le_rfl⟩
    have hα_ge : a ≤ α := (hF_coord.2.2.2.1 ▸ hI_sub_F hα_mem).1
    have hβ_le : β ≤ b := (hF_coord.2.2.2.1 ▸ hI_sub_F hβ_mem).2
    have hK_pos : 0 < K := Nat.ceil_pos.mpr (div_pos hl_pos hd)
    have hex_j : ∃ j : Fin K, c j ∈ I := by
      by_cases hα_eq : α = a
      · refine ⟨⟨0, hK_pos⟩, ?_⟩
        rw [hI_eq']; exact ⟨by simp [c, hα_eq], by simp [c]; linarith⟩
      · let j_nat : ℕ := Nat.ceil ((α - a) / d)
        have hj_ge : α ≤ a + (j_nat : ℝ) * d := by
          have := (div_le_iff₀ hd).mp (Nat.le_ceil ((α - a) / d)); linarith
        have hj_lt_add : a + (j_nat : ℝ) * d < α + d := by
          have h1 : (j_nat : ℝ) < (α - a) / d + 1 :=
            Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.mpr hα_ge) hd.le)
          have h2 : (j_nat : ℝ) * d < α - a + d := by
            have := mul_lt_mul_of_pos_right h1 hd
            rwa [add_mul, div_mul_cancel₀ _ hd.ne', one_mul] at this
          linarith
        have hj_lt_K : j_nat < K := by
          rw [Nat.lt_ceil]
          have : (j_nat : ℝ) * d < l := by dsimp only [l, a, b] at *; linarith
          exact (lt_div_iff₀ hd).mpr this
        refine ⟨⟨j_nat, hj_lt_K⟩, ?_⟩
        rw [hI_eq']; exact ⟨hj_ge, by linarith⟩
    obtain ⟨j, hc_mem⟩ := hex_j
    rcases hc_mem with ⟨z, ⟨hzF, t, rfl⟩, hzi⟩
    refine ⟨j, crosses_iff.mpr ⟨a₀ + t, ?_⟩⟩
    rw [show x + (a₀ + t) • v = x₀ + t • v by simp [x₀, add_smul, add_assoc]]
    refine (hE_mem j (x₀ + t • v)).mpr ⟨hzi, fun k ↦ ?_⟩
    have hFk := coord_image_eq_Icc_of_nonempty_compact_convex hF.nonempty hF.isCompact hF.convex k
    exact Set.mem_Icc.mp (hFk.2.2.2.1 ▸ ⟨x₀ + t • v, hzF, rfl⟩)

/-- **Interior-slice variant of Lemma 3.1**: under the same hypotheses on a presented
$n$-dimensional polyhedron `F = polyhedronOfSpecs specs`, placing slice heights `c j` strictly
inside `(sInf (π_i '' F), sSup (π_i '' F))` produces `E j = {x ∈ F | x i = c j} ⊆ F` whose
half-space presentation appends only `± e_i` to `specs`. -/
theorem exists_polyhedron_layers_subset {m n : ℕ} (hn : 1 ≤ n) {d : ℝ} (hd : 0 < d)
    (i : Fin n) {v : EuclideanSpace ℝ (Fin n)} (hvi : v i ≠ 0)
    {specs : Fin m → HalfSpaceSpec n}
    (hF : IsNDimLeMHedron m (polyhedronOfSpecs specs))
    (hslice : ∀ x ∈ polyhedronOfSpecs specs,
      d ≤ Metric.diam ((fun y : EuclideanSpace ℝ (Fin n) ↦ y i) ''
        {y ∈ polyhedronOfSpecs specs | ∃ a : ℝ, y = x + a • v})) :
    let F := polyhedronOfSpecs specs
    let l := sSup ((fun y : EuclideanSpace ℝ (Fin n) ↦ y i) '' F) -
      sInf ((fun y : EuclideanSpace ℝ (Fin n) ↦ y i) '' F)
    let K := Nat.ceil (l / d)
    ∃ (E : Fin K → Set (EuclideanSpace ℝ (Fin n))) (c : Fin K → ℝ),
      (∀ j : Fin K, E j = {x ∈ F | x i = c j}) ∧
      (∀ j : Fin K, IsPolyhedronDim (n - 1) (E j)) ∧
      (∀ j : Fin K, ∃ hi lo : HalfSpaceSpec n,
        hi.normal = EuclideanSpace.single i (1 : ℝ) ∧
        lo.normal = -EuclideanSpace.single i (1 : ℝ) ∧
        E j = polyhedronOfSpecs (Fin.snoc (Fin.snoc specs hi) lo)) ∧
      (∀ j₁ j₂ : Fin K, j₁ ≠ j₂ → ENNReal.ofReal d ≤ setEuclidDist (E j₁) (E j₂)) ∧
      (∀ x : EuclideanSpace ℝ (Fin n), Crosses F v x → ∃ j : Fin K, Crosses (E j) v x) := by
  intro F l K
  let a : ℝ := sInf ((fun y : EuclideanSpace ℝ (Fin n) ↦ y i) '' F)
  let b : ℝ := sSup ((fun y : EuclideanSpace ℝ (Fin n) ↦ y i) '' F)
  have hcoord_lt := sInf_lt_sSup_coord_of_nonempty_interior hF.isBounded hF.nonempty_interior i
  have hl_pos : 0 < l := by dsimp only [l]; linarith [a, b]
  have hK_pos : 0 < K := Nat.ceil_pos.mpr (div_pos hl_pos hd)
  have hKm1_lt : ((K : ℝ) - 1) * d < l := by
    have h1 : ((K - 1 : ℕ) : ℝ) < l / d := Nat.lt_ceil.mp (Nat.sub_lt hK_pos Nat.one_pos)
    rw [Nat.cast_sub hK_pos, Nat.cast_one] at h1
    exact (lt_div_iff₀ hd).mp h1
  have hl_le_Kd : l ≤ (K : ℝ) * d := (div_le_iff₀ hd).mp (Nat.le_ceil (l / d))
  let ε : ℝ := (l - ((K : ℝ) - 1) * d) / 2
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith
  have hε_le : ε ≤ d / 2 := by dsimp only [ε]; linarith
  let c : Fin K → ℝ := fun j ↦ a + ε + (j.1 : ℝ) * d
  have hc_lt : ∀ j : Fin K, a < c j ∧ c j < b := fun j ↦ by
    have hj_le : (j.1 : ℝ) ≤ (K : ℝ) - 1 := by
      have : (j.1 : ℝ) ≤ ((K - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_sub_one_of_lt j.isLt)
      rwa [Nat.cast_sub hK_pos, Nat.cast_one] at this
    have hjd_le : (j.1 : ℝ) * d ≤ ((K : ℝ) - 1) * d := mul_le_mul_of_nonneg_right hj_le hd.le
    refine ⟨by dsimp only [c]; linarith [mul_nonneg (Nat.cast_nonneg j.1) hd.le], ?_⟩
    dsimp only [c, ε, l, a, b] at *; linarith
  let E : Fin K → Set (EuclideanSpace ℝ (Fin n)) := fun j ↦ {x ∈ F | x i = c j}
  have hei_ne : EuclideanSpace.single i (1 : ℝ) ≠ 0 := fun h0 ↦ by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) h0; simp at this
  let hiSpec : Fin K → HalfSpaceSpec n := fun j ↦
    { point := c j • EuclideanSpace.single i (1 : ℝ)
      normal := EuclideanSpace.single i (1 : ℝ)
      normal_ne := hei_ne }
  let loSpec : Fin K → HalfSpaceSpec n := fun j ↦
    { point := c j • EuclideanSpace.single i (1 : ℝ)
      normal := -EuclideanSpace.single i (1 : ℝ)
      normal_ne := neg_ne_zero.mpr hei_ne }
  have hE_eq_specs : ∀ j : Fin K,
      E j = polyhedronOfSpecs (Fin.snoc (Fin.snoc specs (hiSpec j)) (loSpec j)) := fun j ↦ by
    ext x
    rw [mem_polyhedronOfSpecs, Fin.forall_fin_succ', Fin.forall_fin_succ']
    simp only [Fin.snoc_castSucc, Fin.snoc_last, hiSpec, loSpec]
    constructor
    · rintro ⟨hxF, hxi⟩
      refine ⟨⟨mem_polyhedronOfSpecs.mp hxF, ?_⟩, ?_⟩
      · rw [inner_sub_left, real_inner_smul_left, inner_single_one, inner_single_one,
          PiLp.single_eq_same, mul_one]; linarith
      · rw [inner_sub_left, inner_neg_right, inner_neg_right, real_inner_smul_left,
          inner_single_one, inner_single_one, PiLp.single_eq_same, mul_one]; linarith
    · rintro ⟨⟨hxF, hle⟩, hge⟩
      rw [inner_sub_left, real_inner_smul_left, inner_single_one, inner_single_one,
        PiLp.single_eq_same, mul_one] at hle
      rw [inner_sub_left, inner_neg_right, inner_neg_right, real_inner_smul_left,
        inner_single_one, inner_single_one, PiLp.single_eq_same, mul_one] at hge
      exact ⟨mem_polyhedronOfSpecs.mpr hxF, by linarith⟩
  have hF_coord := coord_image_eq_Icc_of_nonempty_compact_convex hF.nonempty hF.isCompact
    hF.convex i
  have ha_mem : a ∈ (fun y : EuclideanSpace ℝ (Fin n) ↦ y i) '' F :=
    hF_coord.2.2.2.1 ▸ ⟨le_rfl, (hcoord_lt).le⟩
  have hb_mem : b ∈ (fun y : EuclideanSpace ℝ (Fin n) ↦ y i) '' F :=
    hF_coord.2.2.2.1 ▸ ⟨(hcoord_lt).le, le_rfl⟩
  obtain ⟨p_min, hp_min_F, hp_min_i⟩ := ha_mem
  obtain ⟨p_max, hp_max_F, hp_max_i⟩ := hb_mem
  refine ⟨E, c, fun _ ↦ rfl, ?_, ?_, ?_, ?_⟩
  · intro j
    obtain ⟨hcj_gt, hcj_lt⟩ := hc_lt j
    have hp_min_cl : p_min ∈ closure (interior F) := hF.closure_interior_eq.symm ▸ hp_min_F
    have hp_max_cl : p_max ∈ closure (interior F) := hF.closure_interior_eq.symm ▸ hp_max_F
    obtain ⟨u, hu_int, hu_dist⟩ :=
      Metric.mem_closure_iff.mp hp_min_cl (c j - a) (sub_pos.mpr hcj_gt)
    obtain ⟨w, hw_int, hw_dist⟩ :=
      Metric.mem_closure_iff.mp hp_max_cl (b - c j) (sub_pos.mpr hcj_lt)
    have hu_lt : u i < c j := by
      have hcoord : |p_min i - u i| ≤ dist p_min u := by
        rw [dist_eq_norm]; simpa using PiLp.norm_apply_le (p_min - u) i
      linarith [neg_abs_le (p_min i - u i)]
    have hw_gt : c j < w i := by
      have hcoord : |p_max i - w i| ≤ dist p_max w := by
        rw [dist_eq_norm]; simpa using PiLp.norm_apply_le (p_max - w) i
      linarith [le_abs_self (p_max i - w i)]
    let t : ℝ := (c j - u i) / (w i - u i)
    have hw_sub_pos : 0 < w i - u i := sub_pos.mpr (hu_lt.trans hw_gt)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hu_lt.le) hw_sub_pos.le
    have ht1 : t ≤ 1 := (div_le_one hw_sub_pos).mpr (by linarith)
    let y₀ : EuclideanSpace ℝ (Fin n) := (1 - t) • u + t • w
    have hy₀_int : y₀ ∈ interior F :=
      hF.convex.interior hu_int hw_int (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
    have hy₀_i : y₀ i = c j := by
      simp only [y₀, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, t]
      field_simp [hw_sub_pos.ne']; ring
    have hy₀_mem : y₀ ∈ E j := ⟨interior_subset hy₀_int, hy₀_i⟩
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp isOpen_interior y₀ hy₀_int
    have hbd : Bornology.IsBounded (E j) := hF.isBounded.subset fun _ h ↦ h.1
    have hV_eq : vectorSpan ℝ (E j) = (Submodule.span ℝ {EuclideanSpace.single i (1 : ℝ)})ᗮ := by
      refine le_antisymm ?_ ?_
      · rw [vectorSpan_def, Submodule.span_le]
        rintro _ ⟨x, hx, y, hy, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right]
        change ⟪EuclideanSpace.single i (1 : ℝ), x -ᵥ y⟫ = 0
        rw [vsub_eq_sub, real_inner_comm, inner_sub_left, inner_single_one, inner_single_one]
        simp [hx.2, hy.2]
      · intro z hz
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm, inner_single_one]
          at hz
        have he_mem : ∀ k : Fin n, k ≠ i →
            EuclideanSpace.single k (1 : ℝ) ∈ vectorSpan ℝ (E j) := by
          intro k hki
          let y₁ : EuclideanSpace ℝ (Fin n) := y₀ + (r / 2) • EuclideanSpace.single k (1 : ℝ)
          have hy₁_ball : y₁ ∈ Metric.ball y₀ r := by
            rw [Metric.mem_ball, dist_eq_norm, show y₁ - y₀ =
              (r / 2) • EuclideanSpace.single k (1 : ℝ) by dsimp only [y₁]; abel]
            rw [norm_smul, Real.norm_of_nonneg (by positivity),
              show ‖EuclideanSpace.single k (1 : ℝ)‖ = 1 by simp, mul_one]
            linarith
          have hy₁_mem : y₁ ∈ E j := by
            refine ⟨interior_subset (hr_ball hy₁_ball), ?_⟩
            simp [y₁, hy₀_i, hki.symm]
          have hsub : (r / 2) • EuclideanSpace.single k (1 : ℝ) ∈ vectorSpan ℝ (E j) := by
            simpa [y₁, vsub_eq_sub] using vsub_mem_vectorSpan ℝ hy₁_mem hy₀_mem
          have hsmul : (r / 2)⁻¹ • ((r / 2) • EuclideanSpace.single k (1 : ℝ)) =
              EuclideanSpace.single k (1 : ℝ) := inv_smul_smul₀ (by positivity) _
          exact hsmul ▸ (vectorSpan ℝ (E j)).smul_mem (r / 2)⁻¹ hsub
        have hz_sum : z = ∑ k ∈ Finset.univ.erase i, z k • EuclideanSpace.single k (1 : ℝ) := by
          ext m'
          change z m' = (PiLp.projₗ (p := 2) (𝕜 := ℝ) (fun _ : Fin n ↦ ℝ) m')
            (∑ k ∈ Finset.univ.erase i, z k • EuclideanSpace.single k (1 : ℝ))
          rw [map_sum]
          by_cases hmi : m' = i
          · subst hmi; rw [hz]; symm
            exact Finset.sum_eq_zero fun k hk ↦ by
              simp [PiLp.projₗ_apply, (Finset.mem_erase.mp hk).1]
          · simp [Finset.mem_erase, hmi, PiLp.projₗ_apply]
        rw [hz_sum]
        exact Submodule.sum_mem _ fun k hk ↦
          Submodule.smul_mem _ (z k) (he_mem k (Finset.mem_erase.mp hk).1)
    have hdim : Module.finrank ℝ (vectorSpan ℝ (E j)) = n - 1 := by
      rw [hV_eq]
      have hsum := Submodule.finrank_add_finrank_orthogonal
        (Submodule.span ℝ {EuclideanSpace.single i (1 : ℝ)})
      rw [finrank_span_singleton hei_ne, finrank_euclideanSpace_fin] at hsum
      omega
    exact isPolyhedronDim_iff.mpr
      ⟨⟨m + 2, isLeMHedron_iff.mpr ⟨⟨y₀, hy₀_mem⟩, hbd, _, hE_eq_specs j⟩⟩, hdim⟩
  · intro j
    exact ⟨hiSpec j, loSpec j, rfl, rfl, hE_eq_specs j⟩
  · intro j₁ j₂ hne
    rw [ofReal_le_setEuclidDist_iff]
    intro x hx y hy
    have hdiff : d ≤ |x i - y i| := by
      rw [hx.2, hy.2]
      have hcalc : c j₁ - c j₂ = ((j₁.1 : ℤ) - (j₂.1 : ℤ) : ℤ) * d := by
        simp only [c, Int.cast_sub, Int.cast_natCast]; ring
      rw [hcalc, abs_mul, abs_of_pos hd]
      have hzne : (j₁.1 : ℤ) - (j₂.1 : ℤ) ≠ 0 := by
        have := Fin.val_ne_of_ne hne; omega
      have h1 : (1 : ℝ) ≤ |(((j₁.1 : ℤ) - (j₂.1 : ℤ) : ℤ) : ℝ)| := by
        have h1_int : ((1 : ℤ) : ℝ) ≤ ((|(j₁.1 : ℤ) - (j₂.1 : ℤ)| : ℤ) : ℝ) :=
          Int.cast_le.mpr (Int.one_le_abs hzne)
        simpa [Int.cast_abs] using h1_int
      exact (mul_le_mul_of_nonneg_right h1 hd.le).trans' (by linarith)
    have hcoord : |x i - y i| ≤ dist x y := by
      rw [dist_eq_norm]; simpa using PiLp.norm_apply_le (x - y) i
    exact hdiff.trans hcoord
  · intro x hx
    rcases crosses_iff.mp hx with ⟨a₀, ha₀⟩
    let x₀ : EuclideanSpace ℝ (Fin n) := x + a₀ • v
    let L : Set (EuclideanSpace ℝ (Fin n)) := {y ∈ F | ∃ t : ℝ, y = x₀ + t • v}
    have hL_ne : L.Nonempty := ⟨x₀, ha₀, 0, by simp⟩
    have hL_closed : IsClosed L := by
      have hv_ne : v ≠ 0 := fun h0 ↦ hvi (by simp [h0])
      let f : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ x₀ + t • v
      have hf_emb : Topology.IsClosedEmbedding f := by
        have hcomp : f = (· + x₀) ∘ fun t : ℝ ↦ t • v := by ext t; simp [f, add_comm]
        rw [hcomp]
        exact (Homeomorph.addRight x₀).isClosedEmbedding.comp (isClosedEmbedding_smul_left hv_ne)
      have hL_eq : L = F ∩ Set.range f := by ext y; simp [L, f, eq_comm]
      rw [hL_eq]; exact hF.isClosed.inter hf_emb.isClosed_range
    have hL_cpt : IsCompact L :=
      Metric.isCompact_of_isClosed_isBounded hL_closed (hF.isBounded.subset fun _ h ↦ h.1)
    have hL_conv : Convex ℝ L := by
      intro y₁ hy₁ y₂ hy₂ u₁ u₂ hu₁ hu₂ hu12
      rcases hy₁ with ⟨hy₁F, t₁, rfl⟩; rcases hy₂ with ⟨hy₂F, t₂, rfl⟩
      refine ⟨hF.convex hy₁F hy₂F hu₁ hu₂ hu12, u₁ * t₁ + u₂ * t₂, ?_⟩
      have hx_combo : u₁ • x₀ + u₂ • x₀ = x₀ := by rw [← add_smul, hu12, one_smul]
      simp only [smul_add, smul_smul]
      calc u₁ • x₀ + (u₁ * t₁) • v + (u₂ • x₀ + (u₂ * t₂) • v)
        _ = (u₁ • x₀ + u₂ • x₀) + ((u₁ * t₁) • v + (u₂ * t₂) • v) := by abel
        _ = x₀ + (u₁ * t₁ + u₂ * t₂) • v := by rw [hx_combo, add_smul]
    let I : Set ℝ := (fun y : EuclideanSpace ℝ (Fin n) ↦ y i) '' L
    obtain ⟨_, _, _, hI_eq, hIdiam⟩ :=
      coord_image_eq_Icc_of_nonempty_compact_convex hL_ne hL_cpt hL_conv i
    let α : ℝ := sInf I
    let β : ℝ := sSup I
    have hI_eq' : I = Set.Icc α β := hI_eq
    have hI_diam : d ≤ β - α := by rw [← hIdiam]; exact hslice x₀ ha₀
    have hI_sub_F : I ⊆ (fun y : EuclideanSpace ℝ (Fin n) ↦ y i) '' F :=
      Set.image_mono fun _ h ↦ h.1
    have hα_mem : α ∈ I := by rw [hI_eq']; exact ⟨le_rfl, by linarith⟩
    have hβ_mem : β ∈ I := by rw [hI_eq']; exact ⟨by linarith, le_rfl⟩
    have hα_ge : a ≤ α := (hF_coord.2.2.2.1 ▸ hI_sub_F hα_mem).1
    have hβ_le : β ≤ b := (hF_coord.2.2.2.1 ▸ hI_sub_F hβ_mem).2
    let c₀ : ℝ := a + ε
    have hex_j : ∃ j : Fin K, c j ∈ I := by
      by_cases hα_le : α ≤ c₀
      · refine ⟨⟨0, hK_pos⟩, ?_⟩
        rw [hI_eq']
        refine ⟨by simpa [c, c₀] using hα_le, ?_⟩
        have h1 : c ⟨0, hK_pos⟩ = c₀ := by simp [c, c₀]
        rw [h1]; dsimp only [c₀]; linarith
      · push Not at hα_le
        let j_nat : ℕ := Nat.ceil ((α - c₀) / d)
        have hj_ge : α ≤ c₀ + (j_nat : ℝ) * d := by
          have := (div_le_iff₀ hd).mp (Nat.le_ceil ((α - c₀) / d)); linarith
        have hj_lt_add : c₀ + (j_nat : ℝ) * d < α + d := by
          have h1 : (j_nat : ℝ) < (α - c₀) / d + 1 :=
            Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.mpr hα_le.le) hd.le)
          have h2 : (j_nat : ℝ) * d < α - c₀ + d := by
            have := mul_lt_mul_of_pos_right h1 hd
            rwa [add_mul, div_mul_cancel₀ _ hd.ne', one_mul] at this
          linarith
        have hj_lt_K : j_nat < K := by
          have h_le : j_nat ≤ K - 1 := by
            rw [Nat.ceil_le, Nat.cast_sub hK_pos, Nat.cast_one, div_le_iff₀ hd]
            dsimp only [c₀, ε, l, a, b] at *; linarith
          omega
        refine ⟨⟨j_nat, hj_lt_K⟩, ?_⟩
        rw [hI_eq']; exact ⟨hj_ge, by dsimp only [c, c₀] at *; linarith⟩
    obtain ⟨j, hc_mem⟩ := hex_j
    rcases hc_mem with ⟨z, ⟨hzF, t, rfl⟩, hzi⟩
    refine ⟨j, crosses_iff.mpr ⟨a₀ + t, ?_⟩⟩
    rw [show x + (a₀ + t) • v = x₀ + t • v by simp [x₀, add_smul, add_assoc]]
    exact ⟨hzF, hzi⟩

/-! ### Polyhedron Division Lemma and Set-Difference Counterexample -/

section Division

/-- **Counterexample to literal set-difference division**: for `n = 1`,
`L = 1`, `p = 2`, `q = 2`, `R = [0, 2]`, and `S = [0, 1]`, `R \ S = (1, 2]` is not closed and
therefore cannot equal any finite union of closed `1`-dimensional `≤ 4`-hedra. -/
theorem not_exists_polyhedron_division_sdiff_eq :
    ∃ (R S : Set (EuclideanSpace ℝ (Fin 1))),
      IsNDimLeMHedron 2 R ∧ IsNDimLeMHedron 2 S ∧ S ⊆ R ∧
      ¬ ∃ 𝒯 : Finset (Set (EuclideanSpace ℝ (Fin 1))),
        (∀ T ∈ 𝒯, IsNDimLeMHedron 4 T) ∧ (⋃ T ∈ 𝒯, T) = R \ S := by
  let rectR : Combinatorics.Grid.GenIntRect 1 := ⟨fun _ ↦ 0, fun _ ↦ 2, fun _ ↦ by omega⟩
  let rectS : Combinatorics.Grid.GenIntRect 1 := ⟨fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ by omega⟩
  let R : Set (EuclideanSpace ℝ (Fin 1)) := rectHull rectR
  let S : Set (EuclideanSpace ℝ (Fin 1)) := rectHull rectS
  have hR : IsNDimLeMHedron 2 R :=
    isNDimLeMHedron_rectHull (fun _ ↦ by dsimp only [rectR]; omega)
  have hS : IsNDimLeMHedron 2 S :=
    isNDimLeMHedron_rectHull (fun _ ↦ by dsimp only [rectS]; omega)
  have hSR : S ⊆ R := fun x hx ↦ mem_rectHull_iff.mpr fun i ↦ by
    have hxi := mem_rectHull_iff.mp hx i
    dsimp only [rectS, rectR] at hxi ⊢; norm_num at hxi ⊢; exact ⟨by linarith, by linarith⟩
  refine ⟨R, S, hR, hS, hSR, ?_⟩
  rintro ⟨𝒯, h𝒯, hunion⟩
  have hclosed : IsClosed (R \ S) := by
    rw [← hunion]; exact 𝒯.finite_toSet.isClosed_biUnion fun T hT ↦ (h𝒯 T hT).isClosed
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀_not : e₀ ∉ R \ S := fun ⟨_, hnotS⟩ ↦ by
    apply hnotS; refine mem_rectHull_iff.mpr fun i ↦ ?_
    fin_cases i; dsimp only [rectS, e₀]; norm_num
  have he₀_clos : e₀ ∈ closure (R \ S) := by
    rw [Metric.mem_closure_iff]
    intro r hr
    let t : ℝ := min 1 (r / 2)
    have ht_pos : 0 < t := lt_min zero_lt_one (half_pos hr)
    have ht_le : t ≤ 1 := min_le_left _ _
    have ht_lt : t < r := (min_le_right _ _).trans_lt (half_lt_self hr)
    refine ⟨(1 + t) • e₀, ⟨mem_rectHull_iff.mpr fun i ↦ ?_, fun hmemS ↦ ?_⟩, ?_⟩
    · fin_cases i
      simp only [rectR, e₀, PiLp.smul_apply, smul_eq_mul, Int.cast_zero, Int.cast_ofNat]
      rw [show (⟨0, Nat.zero_lt_one⟩ : Fin 1) = 0 from rfl, PiLp.single_eq_same, mul_one]
      exact ⟨by linarith, by linarith⟩
    · have h0 := mem_rectHull_iff.mp hmemS 0
      simp only [rectS, e₀, PiLp.smul_apply, smul_eq_mul, PiLp.single_eq_same, mul_one,
        Int.cast_zero, Int.cast_one] at h0
      linarith
    · rw [dist_eq_norm, show e₀ - (1 + t) • e₀ = (-t) • e₀ by
        rw [add_smul, one_smul, neg_smul]; abel]
      rw [norm_smul, Real.norm_of_nonpos (by linarith), show ‖e₀‖ = 1 by simp [e₀], mul_one]
      linarith
  exact he₀_not (hclosed.closure_eq ▸ he₀_clos)

private lemma dense_compl_hyperplane {n : ℕ} (h : HalfSpaceSpec n) : Dense h.hyperplaneᶜ := by
  rw [Metric.dense_iff]
  intro x r hr
  by_contra h_empty
  have hsub : Metric.ball x r ⊆ h.hyperplane := fun y hy ↦ by
    by_contra hyc
    exact h_empty ⟨y, hy, hyc⟩
  have hx_int : x ∈ interior h.hyperplane :=
    interior_maximal hsub Metric.isOpen_ball (Metric.mem_ball_self hr)
  rw [h.interior_hyperplane] at hx_int
  exact hx_int

private lemma isOpen_and_dense_iInter_fin {X : Type*} [TopologicalSpace X] {q : ℕ}
    (S : Fin q → Set X) (hS : ∀ j : Fin q, IsOpen (S j) ∧ Dense (S j)) :
    IsOpen (⋂ j : Fin q, S j) ∧ Dense (⋂ j : Fin q, S j) := by
  induction q with
  | zero => simp [isOpen_univ, dense_univ]
  | succ q ih =>
    have heq : (⋂ j : Fin (q + 1), S j) =
        (⋂ j : Fin q, S j.castSucc) ∩ S (Fin.last q) := by
      ext x; simp only [Set.mem_iInter, Set.mem_inter_iff, Fin.forall_fin_succ']
    rw [heq]
    obtain ⟨ho, hd⟩ := ih (fun j ↦ S j.castSucc) fun j ↦ hS j.castSucc
    exact ⟨ho.inter (hS (Fin.last q)).1, hd.inter_of_isOpen_left (hS (Fin.last q)).2 ho⟩

private lemma dense_iInter_compl_hyperplane {n q : ℕ} (specs : Fin q → HalfSpaceSpec n) :
    Dense (⋂ j : Fin q, (specs j).hyperplaneᶜ) :=
  (isOpen_and_dense_iInter_fin (fun j ↦ (specs j).hyperplaneᶜ) fun j ↦
    ⟨(specs j).isClosed_hyperplane.isOpen_compl, dense_compl_hyperplane (specs j)⟩).2

private lemma mem_closure_inter_of_isOpen {X : Type*} [TopologicalSpace X] {A U : Set X} {x : X}
    (hxA : x ∈ closure A) (hU : IsOpen U) (hxU : x ∈ U) : x ∈ closure (A ∩ U) := by
  rw [_root_.mem_closure_iff] at hxA ⊢
  intro o ho hxo
  obtain ⟨y, ⟨hyo, hyU⟩, hyA⟩ := hxA (o ∩ U) (ho.inter hU) ⟨hxo, hxU⟩
  exact ⟨y, hyo, hyA, hyU⟩

private lemma division_step {n p q : ℕ} {R T₀ : Set (EuclideanSpace ℝ (Fin n))}
    (hR : IsNDimLeMHedron p R) (hT₀ : IsNDimLeMHedron q T₀) :
    ∃ 𝒯 : Finset (Set (EuclideanSpace ℝ (Fin n))),
      𝒯.card ≤ 2 ^ q ∧
      (𝒯 : Set (Set (EuclideanSpace ℝ (Fin n)))).PairwiseDisjoint interior ∧
      (∀ T ∈ 𝒯, IsNDimLeMHedron (p + q) T) ∧
      (⋃ T ∈ 𝒯, T) = closure (R \ T₀) ∧
      (∀ T ∈ 𝒯, T ⊆ R) ∧
      (∀ T ∈ 𝒯, Disjoint (interior T) T₀) := by
  classical
  obtain ⟨_, hR_bd, specsR, rfl⟩ := isLeMHedron_iff.mp hR.isLeMHedron
  obtain ⟨_, _, specsT, rfl⟩ := isLeMHedron_iff.mp hT₀.isLeMHedron
  let pieceSpecs : (Fin q → Bool) → Fin (p + q) → HalfSpaceSpec n := fun ε ↦
    Fin.append specsR (fun j ↦ if ε j then specsT j else (specsT j).neg)
  let piece : (Fin q → Bool) → Set (EuclideanSpace ℝ (Fin n)) := fun ε ↦
    polyhedronOfSpecs (pieceSpecs ε)
  have hpiece_sub_R : ∀ ε, polyhedronOfSpecs (pieceSpecs ε) ⊆ polyhedronOfSpecs specsR :=
    fun ε x hx ↦ by dsimp only [pieceSpecs] at hx; rw [← polyhedronOfSpecs_inter] at hx; exact hx.1
  have hpiece_eq : ∀ ε, polyhedronOfSpecs (pieceSpecs ε) = polyhedronOfSpecs specsR ∩
      ⋂ j : Fin q, (if ε j then specsT j else (specsT j).neg).toSet := fun ε ↦ by
    dsimp only [pieceSpecs]; rw [← polyhedronOfSpecs_inter, polyhedronOfSpecs_def,
      polyhedronOfSpecs_def]
  let masks : Finset (Fin q → Bool) :=
    Finset.univ.filter fun ε ↦ ε ≠ (fun _ ↦ true) ∧ (interior (piece ε)).Nonempty
  let 𝒯 : Finset (Set (EuclideanSpace ℝ (Fin n))) := masks.image piece
  refine ⟨𝒯, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc 𝒯.card ≤ masks.card := Finset.card_image_le
      _ ≤ (Finset.univ : Finset (Fin q → Bool)).card := Finset.card_filter_le _ _
      _ = 2 ^ q := by simp
  · intro T₁ hT₁ T₂ hT₂ hne
    rcases Finset.mem_image.mp hT₁ with ⟨ε₁, _, rfl⟩
    rcases Finset.mem_image.mp hT₂ with ⟨ε₂, _, rfl⟩
    have hε_ne : ε₁ ≠ ε₂ := fun h ↦ hne (congrArg piece h)
    have hex : ∃ j : Fin q, ε₁ j ≠ ε₂ j := by
      by_contra hall; push Not at hall; exact hε_ne (funext hall)
    obtain ⟨j, hj⟩ := hex
    change Disjoint (interior (polyhedronOfSpecs (pieceSpecs ε₁)))
      (interior (polyhedronOfSpecs (pieceSpecs ε₂)))
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    rw [hpiece_eq ε₁, interior_inter] at hx₁
    rw [hpiece_eq ε₂, interior_inter] at hx₂
    have h1 : x ∈ interior (if ε₁ j then specsT j else (specsT j).neg).toSet :=
      interior_mono (fun y hy ↦ mem_iInter.mp hy j) hx₁.2
    have h2 : x ∈ (if ε₂ j then specsT j else (specsT j).neg).toSet :=
      mem_iInter.mp (interior_subset hx₂.2) j
    cases hε₁j : ε₁ j <;> cases hε₂j : ε₂ j
    · exact hj (hε₁j.trans hε₂j.symm)
    · simp only [hε₁j, Bool.false_eq_true, ↓reduceIte, HalfSpaceSpec.interior_toSet,
        HalfSpaceSpec.neg_point, HalfSpaceSpec.neg_normal, inner_neg_right, Left.neg_neg_iff,
        Set.mem_ofPred_eq] at h1
      simp only [hε₂j, ↓reduceIte, HalfSpaceSpec.mem_toSet] at h2
      linarith
    · simp only [hε₁j, ↓reduceIte, HalfSpaceSpec.interior_toSet, Set.mem_ofPred_eq] at h1
      simp only [hε₂j, Bool.false_eq_true, ↓reduceIte, HalfSpaceSpec.mem_neg_toSet] at h2
      linarith
    · exact hj (hε₁j.trans hε₂j.symm)
  · intro T hT
    rcases Finset.mem_image.mp hT with ⟨ε, hε, rfl⟩
    have hint : (interior (piece ε)).Nonempty := (Finset.mem_filter.mp hε).2.2
    exact isNDimLeMHedron_iff_nonempty_interior_aux.mpr ⟨isLeMHedron_iff.mpr
      ⟨hint.mono interior_subset, hR_bd.subset (hpiece_sub_R ε), pieceSpecs ε, rfl⟩, hint⟩
  · refine Subset.antisymm ?_ ?_
    · rw [Set.iUnion₂_subset_iff]
      intro T hT
      rcases Finset.mem_image.mp hT with ⟨ε, hε, rfl⟩
      have hne_true : ε ≠ (fun _ ↦ true) := (Finset.mem_filter.mp hε).2.1
      have hint : (interior (piece ε)).Nonempty := (Finset.mem_filter.mp hε).2.2
      have hNDim : IsNDimLeMHedron (p + q) (piece ε) :=
        isNDimLeMHedron_iff_nonempty_interior_aux.mpr ⟨isLeMHedron_iff.mpr
          ⟨hint.mono interior_subset, hR_bd.subset (hpiece_sub_R ε), pieceSpecs ε, rfl⟩, hint⟩
      rw [← hNDim.closure_interior_eq]
      apply closure_mono
      intro x hx
      refine ⟨hpiece_sub_R ε (interior_subset hx), ?_⟩
      have hex : ∃ j : Fin q, ε j = false := by
        by_contra hall; push Not at hall
        exact hne_true (funext fun j ↦ Bool.eq_true_of_not_eq_false (hall j))
      obtain ⟨j, hj⟩ := hex
      change x ∈ interior (polyhedronOfSpecs (pieceSpecs ε)) at hx
      rw [hpiece_eq ε, interior_inter] at hx
      have hxi : x ∈ interior (if ε j then specsT j else (specsT j).neg).toSet :=
        interior_mono (fun y hy ↦ mem_iInter.mp hy j) hx.2
      simp only [hj, Bool.false_eq_true, ↓reduceIte, HalfSpaceSpec.interior_toSet,
        HalfSpaceSpec.neg_point, HalfSpaceSpec.neg_normal, inner_neg_right, Left.neg_neg_iff,
        Set.mem_ofPred_eq] at hxi
      intro hxT₀; linarith [mem_polyhedronOfSpecs.mp hxT₀ j]
    · let U : Set (EuclideanSpace ℝ (Fin n)) :=
        interior (polyhedronOfSpecs specsR) ∩ (polyhedronOfSpecs specsT)ᶜ
      let D : Set (EuclideanSpace ℝ (Fin n)) := ⋂ j : Fin q, (specsT j).hyperplaneᶜ
      have hU_open : IsOpen U :=
        isOpen_interior.inter (isClosed_polyhedronOfSpecs specsT).isOpen_compl
      have hD_dense : Dense D := dense_iInter_compl_hyperplane specsT
      have hUD_sub : U ∩ D ⊆ ⋃ T ∈ 𝒯, T := by
        rintro x ⟨⟨hxR, hxnotT⟩, hxD⟩
        have hxnotT' : ∃ j₀ : Fin q, 0 < ⟪x - (specsT j₀).point, (specsT j₀).normal⟫ := by
          by_contra hall; push Not at hall
          exact hxnotT (mem_polyhedronOfSpecs.mpr hall)
        let ε : Fin q → Bool := fun j ↦ decide (⟪x - (specsT j).point, (specsT j).normal⟫ < 0)
        have hε_ne : ε ≠ (fun _ ↦ true) := by
          obtain ⟨j₀, hj₀⟩ := hxnotT'
          intro hEq
          have := congrFun hEq j₀
          simp only [ε, decide_eq_true_eq] at this
          linarith
        have hx_int : x ∈ interior (piece ε) := by
          change x ∈ interior (polyhedronOfSpecs (pieceSpecs ε))
          dsimp only [pieceSpecs]
          rw [← polyhedronOfSpecs_inter, interior_inter, interior_polyhedronOfSpecs]
          refine ⟨by simpa [interior_polyhedronOfSpecs] using hxR, ?_⟩
          rw [interior_polyhedronOfSpecs]
          intro j
          have hne0 : ⟪x - (specsT j).point, (specsT j).normal⟫ ≠ 0 := by
            simpa [D, HalfSpaceSpec.mem_hyperplane] using mem_iInter.mp hxD j
          by_cases hlt : ⟪x - (specsT j).point, (specsT j).normal⟫ < 0
          · simp [ε, hlt]
          · have hgt : 0 < ⟪x - (specsT j).point, (specsT j).normal⟫ :=
              lt_of_le_of_ne (not_lt.mp hlt) hne0.symm
            simpa [ε, hlt, HalfSpaceSpec.neg_point, HalfSpaceSpec.neg_normal,
              inner_neg_right, neg_neg] using hgt
        have hε_mask : ε ∈ masks := Finset.mem_filter.mpr ⟨Finset.mem_univ ε, hε_ne, ⟨x, hx_int⟩⟩
        exact Set.mem_biUnion (Finset.mem_image_of_mem piece hε_mask) (interior_subset hx_int)
      have hU_clos : IsClosed (⋃ T ∈ 𝒯, T) :=
        𝒯.finite_toSet.isClosed_biUnion fun T hT ↦ by
          rcases Finset.mem_image.mp hT with ⟨ε, _, rfl⟩
          exact isClosed_polyhedronOfSpecs _
      have hU_sub_clos : U ⊆ ⋃ T ∈ 𝒯, T := fun x hxU ↦ by
        rw [← hU_clos.closure_eq, Metric.mem_closure_iff]
        intro r hr
        obtain ⟨y, hy⟩ := hD_dense.inter_open_nonempty (U ∩ Metric.ball x r)
          (hU_open.inter Metric.isOpen_ball) ⟨x, hxU, Metric.mem_ball_self hr⟩
        exact ⟨y, hUD_sub ⟨hy.1.1, hy.2⟩, by simpa [Metric.mem_ball, dist_comm] using hy.1.2⟩
      have hdiff_sub : polyhedronOfSpecs specsR \ polyhedronOfSpecs specsT ⊆ closure U := by
        rintro x ⟨hxR, hxnotT⟩
        rw [← hR.closure_interior_eq] at hxR
        exact mem_closure_inter_of_isOpen hxR
          (isClosed_polyhedronOfSpecs specsT).isOpen_compl hxnotT
      exact closure_minimal (hdiff_sub.trans (closure_minimal hU_sub_clos hU_clos)) hU_clos
  · intro T hT; rcases Finset.mem_image.mp hT with ⟨ε, _, rfl⟩; exact hpiece_sub_R ε
  · intro T hT
    rcases Finset.mem_image.mp hT with ⟨ε, hε, rfl⟩
    have hne_true : ε ≠ (fun _ ↦ true) := (Finset.mem_filter.mp hε).2.1
    have hex : ∃ j : Fin q, ε j = false := by
      by_contra hall; push Not at hall
      exact hne_true (funext fun j ↦ Bool.eq_true_of_not_eq_false (hall j))
    obtain ⟨j, hj⟩ := hex
    rw [Set.disjoint_left]
    intro x hx hxT₀
    change x ∈ interior (polyhedronOfSpecs (pieceSpecs ε)) at hx
    rw [hpiece_eq ε, interior_inter] at hx
    have hxi : x ∈ interior (if ε j then specsT j else (specsT j).neg).toSet :=
      interior_mono (fun y hy ↦ mem_iInter.mp hy j) hx.2
    simp only [hj, Bool.false_eq_true, ↓reduceIte, HalfSpaceSpec.interior_toSet,
      HalfSpaceSpec.neg_point, HalfSpaceSpec.neg_normal, inner_neg_right, Left.neg_neg_iff,
      Set.mem_ofPred_eq] at hxi
    linarith [mem_polyhedronOfSpecs.mp hxT₀ j]

private lemma division_induct {n L p q : ℕ} {R : Set (EuclideanSpace ℝ (Fin n))}
    (hR : IsNDimLeMHedron p R) {S : Fin L → Set (EuclideanSpace ℝ (Fin n))}
    (hS : ∀ ℓ : Fin L, IsNDimLeMHedron q (S ℓ)) :
    ∃ 𝒯 : Finset (Set (EuclideanSpace ℝ (Fin n))),
      𝒯.card ≤ 2 ^ (q * L) ∧
      (𝒯 : Set (Set (EuclideanSpace ℝ (Fin n)))).PairwiseDisjoint interior ∧
      (∀ T ∈ 𝒯, IsNDimLeMHedron (p + q * L) T) ∧
      (⋃ T ∈ 𝒯, T) = closure (R \ ⋃ ℓ : Fin L, S ℓ) ∧
      (∀ T ∈ 𝒯, T ⊆ R) ∧
      (∀ T ∈ 𝒯, Disjoint (interior T) (⋃ ℓ : Fin L, S ℓ)) := by
  classical
  induction L with
  | zero =>
    refine ⟨{R}, by simp, by simp, fun T hT ↦ by simpa [Finset.mem_singleton.mp hT] using hR,
      ?_, fun T hT ↦ by simp [Finset.mem_singleton.mp hT], fun T hT ↦ by simp⟩
    simp [hR.isClosed.closure_eq]
  | succ L ih =>
    let S' : Fin L → Set (EuclideanSpace ℝ (Fin n)) := fun ℓ ↦ S ℓ.castSucc
    let T₀ : Set (EuclideanSpace ℝ (Fin n)) := S (Fin.last L)
    obtain ⟨𝒯', hcard', hdisj', hndim', hunion', hsub', hdisjS'⟩ :=
      ih (fun ℓ ↦ hS ℓ.castSucc)
    have hsplit : ∀ P ∈ 𝒯', ∃ 𝒯_P : Finset (Set (EuclideanSpace ℝ (Fin n))),
        𝒯_P.card ≤ 2 ^ q ∧
        (𝒯_P : Set (Set (EuclideanSpace ℝ (Fin n)))).PairwiseDisjoint interior ∧
        (∀ Q ∈ 𝒯_P, IsNDimLeMHedron (p + q * L + q) Q) ∧
        (⋃ Q ∈ 𝒯_P, Q) = closure (P \ T₀) ∧
        (∀ Q ∈ 𝒯_P, Q ⊆ P) ∧
        (∀ Q ∈ 𝒯_P, Disjoint (interior Q) T₀) := fun P hP ↦
      division_step (hndim' P hP) (hS (Fin.last L))
    choose 𝒯_P hP_card hP_disj hP_ndim hP_union hP_sub hP_disjT₀ using hsplit
    let 𝒯 : Finset (Set (EuclideanSpace ℝ (Fin n))) :=
      𝒯'.biUnion fun P ↦ if hP : P ∈ 𝒯' then 𝒯_P P hP else ∅
    have hmem_𝒯 : ∀ Q, Q ∈ 𝒯 ↔ ∃ P, ∃ hP : P ∈ 𝒯', Q ∈ 𝒯_P P hP := fun Q ↦ by
      simp only [𝒯, Finset.mem_biUnion]
      constructor
      · rintro ⟨P, hP, hQ⟩; simp only [hP, dite_true] at hQ
        exact ⟨P, hP, hQ⟩
      · rintro ⟨P, hP, hQ⟩; exact ⟨P, hP, by simpa only [hP, dite_true] using hQ⟩
    have hmul_eq : p + q * (L + 1) = p + q * L + q := by ring
    have hunion_S : (⋃ ℓ : Fin (L + 1), S ℓ) = (⋃ ℓ : Fin L, S' ℓ) ∪ T₀ := by
      ext x; simp only [Set.mem_iUnion, Set.mem_union, Fin.exists_fin_succ', S', T₀]
    refine ⟨𝒯, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · calc 𝒯.card ≤ ∑ P ∈ 𝒯', (if hP : P ∈ 𝒯' then 𝒯_P P hP else ∅).card := Finset.card_biUnion_le
        _ ≤ ∑ _P ∈ 𝒯', 2 ^ q := Finset.sum_le_sum fun P hP ↦ by
            simp only [hP, dite_true]; exact hP_card P hP
        _ = 𝒯'.card * 2 ^ q := by simp
        _ ≤ 2 ^ (q * L) * 2 ^ q := Nat.mul_le_mul_right _ hcard'
        _ = 2 ^ (q * (L + 1)) := by rw [← pow_add, mul_add, mul_one]
    · intro Q₁ hQ₁ Q₂ hQ₂ hne
      obtain ⟨P₁, hP₁, hQ₁P⟩ := (hmem_𝒯 Q₁).mp hQ₁
      obtain ⟨P₂, hP₂, hQ₂P⟩ := (hmem_𝒯 Q₂).mp hQ₂
      by_cases hPeq : P₁ = P₂
      · subst hPeq; exact hP_disj P₁ hP₁ hQ₁P hQ₂P hne
      · exact (hdisj' hP₁ hP₂ hPeq).mono (interior_mono (hP_sub P₁ hP₁ Q₁ hQ₁P))
          (interior_mono (hP_sub P₂ hP₂ Q₂ hQ₂P))
    · intro Q hQ
      obtain ⟨P, hP, hQP⟩ := (hmem_𝒯 Q).mp hQ
      rw [hmul_eq]; exact hP_ndim P hP Q hQP
    · have h𝒯_clos : IsClosed (⋃ Q ∈ 𝒯, Q) :=
        𝒯.finite_toSet.isClosed_biUnion fun Q hQ ↦ by
          obtain ⟨P, hP, hQP⟩ := (hmem_𝒯 Q).mp hQ
          exact (hP_ndim P hP Q hQP).isClosed
      refine Subset.antisymm ?_ ?_
      · rw [Set.iUnion₂_subset_iff]
        intro Q hQ
        obtain ⟨P, hP, hQP⟩ := (hmem_𝒯 Q).mp hQ
        have hQ_sub : Q ⊆ closure (P \ T₀) := by
          rw [← hP_union P hP]; exact fun _ hx ↦ Set.mem_biUnion hQP hx
        have hP_sdiff : P \ T₀ ⊆ closure (R \ (⋃ ℓ : Fin L, S' ℓ) ∩ T₀ᶜ) := by
          rintro x ⟨hxP, hxnotT₀⟩
          have hx_clos : x ∈ closure (R \ ⋃ ℓ : Fin L, S' ℓ) := by
            rw [← hunion']; exact Set.mem_biUnion hP hxP
          exact mem_closure_inter_of_isOpen hx_clos (hS (Fin.last L)).isClosed.isOpen_compl hxnotT₀
        have h_eq : R \ (⋃ ℓ : Fin L, S' ℓ) ∩ T₀ᶜ = R \ ⋃ ℓ : Fin (L + 1), S ℓ := by
          rw [hunion_S]; ext x; simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_compl_iff,
            Set.mem_union]; tauto
        rw [h_eq] at hP_sdiff
        exact hQ_sub.trans (closure_minimal hP_sdiff isClosed_closure)
      · apply closure_minimal _ h𝒯_clos
        rintro x ⟨hxR, hxnotS⟩
        rw [hunion_S, Set.mem_union, not_or] at hxnotS
        have hx_clos : x ∈ closure (R \ ⋃ ℓ : Fin L, S' ℓ) := subset_closure ⟨hxR, hxnotS.1⟩
        rw [← hunion'] at hx_clos
        obtain ⟨P, hP, hxP⟩ := Set.mem_iUnion₂.mp hx_clos
        have hx_P_clos : x ∈ closure (P \ T₀) := subset_closure ⟨hxP, hxnotS.2⟩
        rw [← hP_union P hP] at hx_P_clos
        obtain ⟨Q, hQP, hxQ⟩ := Set.mem_iUnion₂.mp hx_P_clos
        exact Set.mem_biUnion ((hmem_𝒯 Q).mpr ⟨P, hP, hQP⟩) hxQ
    · intro Q hQ
      obtain ⟨P, hP, hQP⟩ := (hmem_𝒯 Q).mp hQ
      exact (hP_sub P hP Q hQP).trans (hsub' P hP)
    · intro Q hQ
      obtain ⟨P, hP, hQP⟩ := (hmem_𝒯 Q).mp hQ
      rw [hunion_S, Set.disjoint_union_right]
      exact ⟨(hdisjS' P hP).mono_left (interior_mono (hP_sub P hP Q hQP)), hP_disjT₀ P hP Q hQP⟩

/-- **Repaired polyhedron division lemma**: for `n, L ≥ 1`, an
`n`-dimensional `≤ p`-hedron `R`, and `S = ⋃ ℓ, S ℓ ⊆ R` a union of `L` `n`-dimensional
`≤ q`-hedra, there exists a finite collection `𝒯` of at most `2 ^ (q * L)` pairwise
interior-disjoint `n`-dimensional `≤ (p + q * L)`-hedra whose union equals `closure (R \ S)`
(in particular `R \ S ⊆ ⋃ T ∈ 𝒯, T ⊆ R` and every `interior T` is disjoint from `S`). -/
theorem exists_polyhedron_division {n L p q : ℕ} (_ : 1 ≤ n) (_ : 1 ≤ L)
    {R : Set (EuclideanSpace ℝ (Fin n))} (hR : IsNDimLeMHedron p R)
    {S : Fin L → Set (EuclideanSpace ℝ (Fin n))} (hS : ∀ ℓ : Fin L, IsNDimLeMHedron q (S ℓ))
    (_ : (⋃ ℓ : Fin L, S ℓ) ⊆ R) :
    ∃ 𝒯 : Finset (Set (EuclideanSpace ℝ (Fin n))),
      𝒯.card ≤ 2 ^ (q * L) ∧
      (𝒯 : Set (Set (EuclideanSpace ℝ (Fin n)))).PairwiseDisjoint interior ∧
      (∀ T ∈ 𝒯, IsNDimLeMHedron (p + q * L) T) ∧
      (⋃ T ∈ 𝒯, T) = closure (R \ ⋃ ℓ : Fin L, S ℓ) ∧
      (R \ ⋃ ℓ : Fin L, S ℓ) ⊆ (⋃ T ∈ 𝒯, T) ∧
      (⋃ T ∈ 𝒯, T) ⊆ R ∧
      (∀ T ∈ 𝒯, Disjoint (interior T) (⋃ ℓ : Fin L, S ℓ)) := by
  obtain ⟨𝒯, hcard, hdisj, hndim, hunion, hsub, hdisjS⟩ := division_induct hR hS
  refine ⟨𝒯, hcard, hdisj, hndim, hunion, ?_, Set.iUnion₂_subset hsub, hdisjS⟩
  rw [hunion]; exact subset_closure

end Division

end Papers.arxiv_2606_15627
