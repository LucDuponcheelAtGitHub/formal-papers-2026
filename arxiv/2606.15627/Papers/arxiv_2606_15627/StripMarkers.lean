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
# Strip Marker Sets and One-Dimensional Packaging Lemmas

Formalization of the strip marker construction, polyhedral-base marker extension, 1-dimensional
subinterval packaging-and-spacing lemmas, and one-direction multi-package placement from Section 3
of Su Gao and Tianhao Wang, *Strong Marker Sets for Arbitrary Generating Sets* (`arXiv:2606.15627`):

1. **Strip marker sets**: base rectangle `stripBaseRect`, fundamental lattice block
   `stripFundamentalSet`, repaired height parameter `stripMarkerHeight` (with the `+ 1` margin
   covering arbitrary real base coordinates and both sign cases of `v i`), and
   `exists_strip_marker_set`.
2. **Polyhedral-base marker sets**: constant-coordinate and `(n - 1)`-dimensional polyhedral-base
   marker lemmas (`exists_polyPackage_marker_set_of_const_coord`,
   `exists_polyhedron_package_marker_set`).
3. **One-dimensional packaging and spacing**: real and integer interval separation lemmas
   (`exists_disjoint_real_subintervals`, `exists_disjoint_int_subintervals`), with the real
   variant free of any ambient containment hypothesis on the obstacle intervals `J`.
4. **One-direction multi-package placement**: real and integer versions of simultaneous separated
   package placement in one direction (`exists_disjoint_shifted_packages_one_dir_real`,
   `exists_disjoint_shifted_packages_one_dir`), together with 2-dimensional non-vacuity witnesses.

## Main declarations

- `Papers.arxiv_2606_15627.stripBaseRect`,
  `Papers.arxiv_2606_15627.stripFundamentalSet`,
  `Papers.arxiv_2606_15627.stripMarkerHeight`,
  `Papers.arxiv_2606_15627.one_le_stripMarkerHeight`,
  `Papers.arxiv_2606_15627.exists_strip_marker_set`: marker sets in one-coordinate strips.
- `Papers.arxiv_2606_15627.exists_polyPackage_marker_set_of_const_coord`,
  `Papers.arxiv_2606_15627.exists_polyhedron_package_marker_set`: marker sets inside polyhedral
  packages over constant-coordinate bases.
- `Papers.arxiv_2606_15627.exists_disjoint_real_subintervals`,
  `Papers.arxiv_2606_15627.exists_disjoint_int_subintervals`: 1D interval packaging and
  separation over `ℝ` and `ℤ`.
- `Papers.arxiv_2606_15627.exists_disjoint_shifted_packages_one_dir_real`,
  `Papers.arxiv_2606_15627.exists_disjoint_shifted_packages_one_dir`: separated shifted packages
  along a single direction.

## Source correspondence

- `SMLAG.tex` (Sections 3.2–3.3, lines 436–608):
  - Lemma 3.2 (lines 441–535): `stripBaseRect`, `stripFundamentalSet`,
    `stripMarkerHeight`, `exists_strip_marker_set`.
  - Lemma 3.3 (lines 540–546): `exists_polyPackage_marker_set_of_const_coord`,
    `exists_polyhedron_package_marker_set`.
  - Lemma 3.4 (lines 554–567): `exists_disjoint_real_subintervals`,
    `exists_disjoint_int_subintervals`.
  - Lemma 3.5 (lines 574–596):
    `exists_disjoint_shifted_packages_one_dir_real`, `exists_disjoint_shifted_packages_one_dir`.

## Formalization Notes

None (the `+ 1` height offset in `stripMarkerHeight` and the negative-`v i` strip shift handle the
unstated positive-coordinate and integer-projection normalizations cleanly).
-/

public section

namespace Papers.arxiv_2606_15627

open Set Metric
open scoped ENNReal

/-! ### 1. Strip Marker Sets -/

section StripMarkers

private lemma abs_sub_le_euclidDist {n : ℕ} (x y : Fin n → ℤ) (j : Fin n) :
    |(x j : ℝ) - (y j : ℝ)| ≤ euclidDist x y := by
  rw [euclidDist_def, ← Real.dist_eq, ← intToEuclid_apply x j, ← intToEuclid_apply y j]
  exact PiLp.dist_apply_le (intToEuclid x) (intToEuclid y) j

private lemma abs_le_euclidNorm {n : ℕ} (v : Fin n → ℤ) (j : Fin n) :
    |(v j : ℝ)| ≤ euclidNorm v := by
  rw [euclidNorm_def, ← Real.norm_eq_abs, ← intToEuclid_apply v j]
  exact PiLp.norm_apply_le (intToEuclid v) j

/-- The degenerate $(n - 1)$-dimensional base rectangle
$[0, d]^{n-1} \times \{0\}$ (with `0` in coordinate `i`) used for strip fundamental blocks. -/
def stripBaseRect (n d : ℕ) (i : Fin n) : Combinatorics.Grid.GenIntRect n where
  lower := 0
  upper := fun j ↦ if j = i then 0 else (d : ℤ)
  le := fun j ↦ by split_ifs <;> simp

lemma stripBaseRect_lower (n d : ℕ) (i : Fin n) :
    (stripBaseRect n d i).lower = 0 := by unfold stripBaseRect; rfl

lemma stripBaseRect_upper (n d : ℕ) (i : Fin n) :
    (stripBaseRect n d i).upper = fun j ↦ if j = i then 0 else (d : ℤ) := by
  unfold stripBaseRect; rfl

@[simp, grind =] lemma stripBaseRect_lower_apply (n d : ℕ) (i j : Fin n) :
    (stripBaseRect n d i).lower j = 0 := by rw [stripBaseRect_lower]; rfl

@[simp, grind =] lemma stripBaseRect_upper_apply (n d : ℕ) (i j : Fin n) :
    (stripBaseRect n d i).upper j = if j = i then 0 else (d : ℤ) := by
  rw [stripBaseRect_upper]

/-- The finite lattice fundamental block inside the parallelepiped based at `stripBaseRect`
with direction `v` and $e_i$-height `|v i|`. -/
noncomputable def stripFundamentalSet (n d : ℕ) (v : Fin n → ℤ) (i : Fin n) :
    Finset (Fin n → ℤ) :=
  let _ := Classical.propDecidable
  (Finset.Icc (fun j ↦ -((d : ℤ) + ((v j).natAbs : ℤ)))
    (fun j ↦ (d : ℤ) + ((v j).natAbs : ℤ))).filter
    fun z ↦ intToEuclid z ∈
      polyPackage (rectHull (stripBaseRect n d i)) (intToEuclid v) i |(v i : ℝ)|

lemma stripFundamentalSet_def (n d : ℕ) (v : Fin n → ℤ) (i : Fin n) :
    stripFundamentalSet n d v i =
      let _ := Classical.propDecidable
      (Finset.Icc (fun j ↦ -((d : ℤ) + ((v j).natAbs : ℤ)))
        (fun j ↦ (d : ℤ) + ((v j).natAbs : ℤ))).filter
        fun z ↦ intToEuclid z ∈
          polyPackage (rectHull (stripBaseRect n d i)) (intToEuclid v) i |(v i : ℝ)| := by
  unfold stripFundamentalSet; rfl

@[simp, grind =] lemma mem_stripFundamentalSet {n d : ℕ} {v : Fin n → ℤ} {i : Fin n}
    {z : Fin n → ℤ} :
    z ∈ stripFundamentalSet n d v i ↔
      intToEuclid z ∈
        polyPackage (rectHull (stripBaseRect n d i)) (intToEuclid v) i |(v i : ℝ)| := by
  rw [stripFundamentalSet_def]
  simp only [Finset.mem_filter, Finset.mem_Icc, Pi.le_def, and_iff_right_iff_imp]
  intro hz
  rcases mem_polyPackage.mp hz with ⟨t, ⟨ht0, ht1⟩, b, hb, hEq⟩
  have ht_le_one : t ≤ 1 := by
    by_cases hvi : v i = 0
    · have : t ≤ 0 := by simpa [hvi] using ht1
      linarith
    · have hne : (v i : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hvi
      have hdiv : |(v i : ℝ)| / |(intToEuclid v) i| = 1 := by
        rw [intToEuclid_apply]; exact div_self (abs_ne_zero.mpr hne)
      linarith
  have hcoord : ∀ j : Fin n, -((d : ℤ) + ((v j).natAbs : ℤ)) ≤ z j ∧
      z j ≤ (d : ℤ) + ((v j).natAbs : ℤ) := fun j ↦ by
    have hbj := mem_rectHull_iff.mp hb j
    simp only [stripBaseRect_lower_apply, Int.cast_zero, stripBaseRect_upper_apply] at hbj
    have hbj_le : b j ≤ (d : ℝ) := hbj.2.trans (by split_ifs <;> simp)
    have hzj : (z j : ℝ) = b j + t * (v j : ℝ) := by
      have := congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x j) hEq
      simpa [intToEuclid_apply] using this.symm
    have habs_real : |(z j : ℝ)| ≤ (d : ℝ) + |(v j : ℝ)| := by
      rw [hzj]
      calc |b j + t * (v j : ℝ)| ≤ |b j| + |t * (v j : ℝ)| := abs_add_le _ _
        _ = b j + t * |(v j : ℝ)| := by
            rw [abs_of_nonneg hbj.1, abs_mul, abs_of_nonneg ht0]
        _ ≤ (d : ℝ) + 1 * |(v j : ℝ)| := by gcongr
        _ = (d : ℝ) + |(v j : ℝ)| := by rw [one_mul]
    have habs_int : |z j| ≤ (d : ℤ) + ((v j).natAbs : ℤ) := by
      rw [← Int.cast_le (R := ℝ)]; simpa [Int.cast_abs, Int.natCast_natAbs] using habs_real
    exact abs_le.mp habs_int
  exact ⟨fun j ↦ (hcoord j).1, fun j ↦ (hcoord j).2⟩

private lemma mem_stripFundamentalSet_iff_of_ne_zero {n d : ℕ} {v : Fin n → ℤ} {i : Fin n}
    (hvi : v i ≠ 0) {z : Fin n → ℤ} :
    z ∈ stripFundamentalSet n d v i ↔
      ∃ t : ℝ, (0 ≤ t ∧ t ≤ 1) ∧
        ∀ j : Fin n,
          (0 : ℝ) ≤ (z j : ℝ) - t * (v j : ℝ) ∧
          (z j : ℝ) - t * (v j : ℝ) ≤ if j = i then (0 : ℝ) else (d : ℝ) := by
  have hdiv : |(v i : ℝ)| / |(intToEuclid v) i| = 1 := by
    rw [intToEuclid_apply]; exact div_self (abs_ne_zero.mpr (Int.cast_ne_zero.mpr hvi))
  rw [mem_stripFundamentalSet, mem_polyPackage, hdiv]
  constructor
  · rintro ⟨t, ht, b, hb, hEq⟩
    refine ⟨t, ht, fun j ↦ ?_⟩
    have hbj := mem_rectHull_iff.mp hb j
    simp only [stripBaseRect_lower_apply, Int.cast_zero, stripBaseRect_upper_apply] at hbj
    have hzj : b j = (z j : ℝ) - t * (v j : ℝ) := by
      have := congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x j) hEq
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, intToEuclid_apply] at this
      linarith
    rw [← hzj]
    exact ⟨hbj.1, hbj.2.trans_eq (by split_ifs <;> simp)⟩
  · rintro ⟨t, ht, hz⟩
    refine ⟨t, ht, intToEuclid z - t • intToEuclid v, mem_rectHull_iff.mpr fun j ↦ ?_,
      sub_add_cancel _ _⟩
    simp only [stripBaseRect_lower_apply, Int.cast_zero, stripBaseRect_upper_apply,
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, intToEuclid_apply]
    exact ⟨(hz j).1, (hz j).2.trans_eq (by split_ifs <;> simp)⟩

/-- Zero belongs to `stripFundamentalSet n d v i`. -/
lemma zero_mem_stripFundamentalSet (n d : ℕ) (v : Fin n → ℤ) (i : Fin n) :
    (0 : Fin n → ℤ) ∈ stripFundamentalSet n d v i := by
  rw [mem_stripFundamentalSet, mem_polyPackage]
  refine ⟨0, ⟨le_rfl, div_nonneg (abs_nonneg _) (abs_nonneg _)⟩, 0,
    mem_rectHull_iff.mpr fun j ↦ ?_, by simp⟩
  simp only [stripBaseRect_lower_apply, Int.cast_zero, PiLp.zero_apply, le_refl,
    stripBaseRect_upper_apply, true_and]
  split_ifs <;> simp

/-- `stripFundamentalSet n d v i` is nonempty (`card ≥ 1`). -/
lemma one_le_card_stripFundamentalSet (n d : ℕ) (v : Fin n → ℤ) (i : Fin n) :
    1 ≤ (stripFundamentalSet n d v i).card :=
  Finset.card_pos.mpr ⟨0, zero_mem_stripFundamentalSet n d v i⟩

private lemma stripFundamentalSet_coord_pos {n d : ℕ} {v : Fin n → ℤ} {i : Fin n}
    (hvi : 0 < v i) {z : Fin n → ℤ} (hz : z ∈ stripFundamentalSet n d v i) :
    0 ≤ z i ∧ z i ≤ v i := by
  obtain ⟨t, ⟨ht0, ht1⟩, hcoord⟩ := (mem_stripFundamentalSet_iff_of_ne_zero hvi.ne').mp hz
  have hi := hcoord i; simp only [ite_true] at hi
  have hzi : (z i : ℝ) = t * (v i : ℝ) := by linarith
  have hviR : (0 : ℝ) < (v i : ℝ) := Int.cast_pos.mpr hvi
  exact ⟨by exact_mod_cast (show (0 : ℝ) ≤ (z i : ℝ) by rw [hzi]; positivity),
    by exact_mod_cast (show (z i : ℝ) ≤ (v i : ℝ) by rw [hzi]; nlinarith)⟩

private lemma stripFundamentalSet_coord_neg {n d : ℕ} {v : Fin n → ℤ} {i : Fin n}
    (hvi : v i < 0) {z : Fin n → ℤ} (hz : z ∈ stripFundamentalSet n d v i) :
    v i ≤ z i ∧ z i ≤ 0 := by
  obtain ⟨t, ⟨ht0, ht1⟩, hcoord⟩ := (mem_stripFundamentalSet_iff_of_ne_zero hvi.ne).mp hz
  have hi := hcoord i; simp only [ite_true] at hi
  have hzi : (z i : ℝ) = t * (v i : ℝ) := by linarith
  have hviR : (v i : ℝ) < 0 := Int.cast_lt_zero.mpr hvi
  exact ⟨by exact_mod_cast (show (v i : ℝ) ≤ (z i : ℝ) by rw [hzi]; nlinarith),
    by exact_mod_cast (show (z i : ℝ) ≤ 0 by
      rw [hzi]; exact mul_nonpos_of_nonneg_of_nonpos ht0 hviR.le)⟩

private lemma abs_sub_coord_le_of_mem_stripFundamentalSet {n d : ℕ} {v : Fin n → ℤ} {i : Fin n}
    (hvi : v i ≠ 0) {z w : Fin n → ℤ} (hz : z ∈ stripFundamentalSet n d v i)
    (hw : w ∈ stripFundamentalSet n d v i) :
    |z i - w i| ≤ ((v i).natAbs : ℤ) := by
  rcases lt_or_gt_of_ne hvi with hneg | hpos
  · have hz' := stripFundamentalSet_coord_neg hneg hz
    have hw' := stripFundamentalSet_coord_neg hneg hw
    exact abs_le.mpr ⟨by omega, by omega⟩
  · have hz' := stripFundamentalSet_coord_pos hpos hz
    have hw' := stripFundamentalSet_coord_pos hpos hw
    exact abs_le.mpr ⟨by omega, by omega⟩

/-- Height bound `H(n, d, v, i)` for strip marker sets, including `+ 1` to absorb fractional
shifts of arbitrary real hyperplane offsets. -/
noncomputable def stripMarkerHeight (n d : ℕ) (v : Fin n → ℤ) (i : Fin n) : ℕ :=
  2 * ((stripFundamentalSet n d v i).card - 1) * d * (v i).natAbs + (v i).natAbs + 1

lemma stripMarkerHeight_def (n d : ℕ) (v : Fin n → ℤ) (i : Fin n) :
    stripMarkerHeight n d v i =
      2 * ((stripFundamentalSet n d v i).card - 1) * d * (v i).natAbs + (v i).natAbs + 1 := by
  unfold stripMarkerHeight; rfl

/-- `stripMarkerHeight` is always at least `1`. -/
lemma one_le_stripMarkerHeight (n d : ℕ) (v : Fin n → ℤ) (i : Fin n) :
    1 ≤ stripMarkerHeight n d v i := by
  rw [stripMarkerHeight_def]; exact Nat.le_add_left 1 _

private theorem exists_strip_marker_set_tight {n d : ℕ} (_ : 1 ≤ n) (hd : 1 ≤ d) (i : Fin n)
    {v : Fin n → ℤ} (hvi : v i ≠ 0) (h : ℤ) :
    ∃ M : Set (Fin n → ℤ),
      (∀ x ∈ M, h ≤ x i ∧ x i ≤ h + ((stripMarkerHeight n d v i - 1 : ℕ) : ℤ)) ∧
      (∀ x ∈ M, ∀ y ∈ M, x ≠ y → (d : ℝ) ≤ euclidDist x y) ∧
      (∀ x : Fin n → ℤ, ∃ a : ℤ, x + a • v ∈ M) := by
  let L₀ : Finset (Fin n → ℤ) := stripFundamentalSet n d v i
  let m : ℕ := L₀.card
  let x_ : Fin m → (Fin n → ℤ) := fun k ↦ (L₀.equivFin.symm k).1
  have hx_mem : ∀ k : Fin m, x_ k ∈ L₀ := fun k ↦ (L₀.equivFin.symm k).2
  let H₀ : ℕ := stripMarkerHeight n d v i - 1
  let h₀ : ℤ := if 0 < v i then h else h + (H₀ : ℤ)
  let shift : (Fin n → ℤ) → (Fin n → ℤ) := fun a j ↦ if j = i then h₀ else a j * (d : ℤ)
  let pt : Fin m → (Fin n → ℤ) → (Fin n → ℤ) :=
    fun k a ↦ x_ k + (2 * (k.1 : ℤ) * (d : ℤ)) • v + shift a
  let M : Set (Fin n → ℤ) := {x | ∃ (k : Fin m) (a : Fin n → ℤ), x = pt k a}
  refine ⟨M, ?_, ?_, ?_⟩
  · rintro _ ⟨k, a, rfl⟩
    have hxi : pt k a i = x_ k i + 2 * (k.1 : ℤ) * (d : ℤ) * v i + h₀ := by simp [pt, shift]
    have hk_le : (k.1 : ℤ) ≤ ((m - 1 : ℕ) : ℤ) := Int.ofNat_le.mpr (Nat.le_sub_one_of_lt k.isLt)
    let u : ℤ := ((v i).natAbs : ℤ)
    have hH₀_cast : (H₀ : ℤ) = 2 * ((m - 1 : ℕ) : ℤ) * (d : ℤ) * u + u := by
      dsimp only [H₀, m, L₀, u]
      rw [stripMarkerHeight_def, Nat.add_sub_cancel]
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    have hmul : 2 * (k.1 : ℤ) * (d : ℤ) * u ≤ 2 * ((m - 1 : ℕ) : ℤ) * (d : ℤ) * u := by gcongr
    rcases lt_or_gt_of_ne hvi with hneg | hpos
    · have hh₀ : h₀ = h + (H₀ : ℤ) := by simp [h₀, not_lt.mpr hneg.le]
      have hxk := stripFundamentalSet_coord_neg hneg (hx_mem k)
      have hvi_neg : v i = -u := by omega
      have hterm_le : -(2 * ((m - 1 : ℕ) : ℤ) * (d : ℤ) * u) ≤
          2 * (k.1 : ℤ) * (d : ℤ) * v i := by
        calc -(2 * ((m - 1 : ℕ) : ℤ) * (d : ℤ) * u)
            ≤ -(2 * (k.1 : ℤ) * (d : ℤ) * u) := by linarith
          _ = 2 * (k.1 : ℤ) * (d : ℤ) * v i := by rw [hvi_neg]; ring
      have hterm_nonpos : 2 * (k.1 : ℤ) * (d : ℤ) * v i ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg.le
      change h ≤ pt k a i ∧ pt k a i ≤ h + (H₀ : ℤ)
      constructor <;> linarith
    · have hh₀ : h₀ = h := by simp [h₀, hpos]
      have hxk := stripFundamentalSet_coord_pos hpos (hx_mem k)
      have hvi_pos : v i = u := by omega
      have hterm_nonneg : 0 ≤ 2 * (k.1 : ℤ) * (d : ℤ) * v i := mul_nonneg (by positivity) hpos.le
      have hterm_le : 2 * (k.1 : ℤ) * (d : ℤ) * v i ≤ 2 * ((m - 1 : ℕ) : ℤ) * (d : ℤ) * u := by
        calc 2 * (k.1 : ℤ) * (d : ℤ) * v i = 2 * (k.1 : ℤ) * (d : ℤ) * u := by rw [hvi_pos]
          _ ≤ 2 * ((m - 1 : ℕ) : ℤ) * (d : ℤ) * u := hmul
      change h ≤ pt k a i ∧ pt k a i ≤ h + (H₀ : ℤ)
      constructor <;> linarith
  · rintro _ ⟨k, a, rfl⟩ _ ⟨k', b, rfl⟩ hne
    by_cases hkk' : k = k'
    · subst hkk'
      obtain ⟨j, hj⟩ : ∃ j : Fin n, pt k a j ≠ pt k b j := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      have hji : j ≠ i := fun heq ↦ by subst heq; apply hj; simp [pt, shift]
      have hdiff : pt k a j - pt k b j = (a j - b j) * (d : ℤ) := by
        simp [pt, shift, hji]; ring
      have hne_ab : a j - b j ≠ 0 := fun h0 ↦ by
        have : pt k a j - pt k b j = 0 := by rw [hdiff, h0, zero_mul]
        exact hj (by omega)
      have hab_ge : (1 : ℝ) ≤ |((a j - b j : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hne_ab
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
      have hcoord : (d : ℝ) ≤ |(pt k a j : ℝ) - (pt k b j : ℝ)| := by
        have hdiffR : (pt k a j : ℝ) - (pt k b j : ℝ) = ((a j - b j : ℤ) : ℝ) * (d : ℝ) := by
          exact_mod_cast hdiff
        rw [hdiffR, abs_mul, abs_of_pos hd_pos]
        exact (one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right hab_ge hd_pos.le)
      exact hcoord.trans (abs_sub_le_euclidDist (pt k a) (pt k b) j)
    · have hdiff : pt k a i - pt k' b i =
          (x_ k i - x_ k' i) + 2 * ((k.1 : ℤ) - (k'.1 : ℤ)) * (d : ℤ) * v i := by
        simp [pt, shift]; ring
      have hdk_ge : (1 : ℤ) ≤ |(k.1 : ℤ) - (k'.1 : ℤ)| :=
        Int.one_le_abs fun h0 ↦ hkk' (Fin.ext (by omega))
      have hvi_ge : (1 : ℤ) ≤ ((v i).natAbs : ℤ) := Int.ofNat_le.mpr (Int.natAbs_pos.mpr hvi)
      have hd_ge : (1 : ℤ) ≤ (d : ℤ) := Int.ofNat_le.mpr hd
      have hT_ge : 2 * (d : ℤ) * ((v i).natAbs : ℤ) ≤
          |2 * ((k.1 : ℤ) - (k'.1 : ℤ)) * (d : ℤ) * v i| := by
        have h1 : |2 * ((k.1 : ℤ) - (k'.1 : ℤ)) * (d : ℤ) * v i| =
            2 * |(k.1 : ℤ) - (k'.1 : ℤ)| * (d : ℤ) * ((v i).natAbs : ℤ) := by
          simp only [abs_mul, Int.abs_natCast, show |(2 : ℤ)| = 2 by decide]
          rw [← Int.natCast_natAbs (v i)]
        rw [h1]
        have hmul : 2 * 1 * (d : ℤ) * ((v i).natAbs : ℤ) ≤
            2 * |(k.1 : ℤ) - (k'.1 : ℤ)| * (d : ℤ) * ((v i).natAbs : ℤ) := by gcongr
        linarith
      have hS_le : |x_ k i - x_ k' i| ≤ ((v i).natAbs : ℤ) :=
        abs_sub_coord_le_of_mem_stripFundamentalSet hvi (hx_mem k) (hx_mem k')
      have hrev : |2 * ((k.1 : ℤ) - (k'.1 : ℤ)) * (d : ℤ) * v i| - |x_ k i - x_ k' i| ≤
          |(x_ k i - x_ k' i) + 2 * ((k.1 : ℤ) - (k'.1 : ℤ)) * (d : ℤ) * v i| := by
        have htri := abs_add_le
          ((x_ k i - x_ k' i) + 2 * ((k.1 : ℤ) - (k'.1 : ℤ)) * (d : ℤ) * v i)
          (-(x_ k i - x_ k' i))
        rw [show (x_ k i - x_ k' i) + 2 * ((k.1 : ℤ) - (k'.1 : ℤ)) * (d : ℤ) * v i +
            -(x_ k i - x_ k' i) = 2 * ((k.1 : ℤ) - (k'.1 : ℤ)) * (d : ℤ) * v i by ring,
          abs_neg] at htri
        linarith
      have habs_int : (d : ℤ) ≤ |pt k a i - pt k' b i| := by
        rw [hdiff]
        have hlow : (d : ℤ) ≤ (2 * (d : ℤ) - 1) * ((v i).natAbs : ℤ) :=
          (show (d : ℤ) ≤ 2 * (d : ℤ) - 1 by omega).trans
            ((mul_one _).symm.trans_le (by gcongr; omega))
        linarith [show (2 * (d : ℤ) - 1) * ((v i).natAbs : ℤ) =
          2 * (d : ℤ) * ((v i).natAbs : ℤ) - ((v i).natAbs : ℤ) by ring]
      have hcoord : (d : ℝ) ≤ |(pt k a i : ℝ) - (pt k' b i : ℝ)| := by
        rw [← Int.cast_le (R := ℝ)] at habs_int
        simpa [Int.cast_abs] using habs_int
      exact hcoord.trans (abs_sub_le_euclidDist (pt k a) (pt k' b) i)
  · intro x
    let x' : Fin n → ℤ := x - h₀ • Combinatorics.Grid.stdBasisVec n i
    have hvi_ne : (v i : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hvi
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    let s₀ : ℝ := -(x' i : ℝ) / (v i : ℝ)
    let t₁ : ℤ := ⌈s₀⌉
    let a : Fin n → ℤ := fun j ↦
      if j = i then 0 else ⌊((x' j : ℝ) + s₀ * (v j : ℝ)) / (d : ℝ)⌋
    let z : Fin n → ℤ := x' + t₁ • v - fun j ↦ if j = i then 0 else a j * (d : ℤ)
    have hz_mem : z ∈ L₀ := by
      refine (mem_stripFundamentalSet_iff_of_ne_zero hvi).mpr ?_
      let t : ℝ := (t₁ : ℝ) - s₀
      refine ⟨t, ⟨sub_nonneg.mpr (Int.le_ceil s₀), by linarith [Int.ceil_lt_add_one s₀]⟩,
        fun j ↦ ?_⟩
      by_cases hji : j = i
      · subst hji
        have hcalc : (z j : ℝ) - t * (v j : ℝ) = (x' j : ℝ) + s₀ * (v j : ℝ) := by
          simp only [z, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ite_true,
            sub_zero, Int.cast_add, Int.cast_mul, t]; ring
        have hzero : (z j : ℝ) - t * (v j : ℝ) = 0 := by
          rw [hcalc, div_mul_cancel₀ _ hvi_ne, add_neg_cancel]
        simp [hzero]
      · have hcalc : (z j : ℝ) - t * (v j : ℝ) =
            ((x' j : ℝ) + s₀ * (v j : ℝ)) - (a j : ℝ) * (d : ℝ) := by
          simp only [z, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hji, ite_false,
            Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast, t]; ring
        have hfl_le : (a j : ℝ) ≤ ((x' j : ℝ) + s₀ * (v j : ℝ)) / (d : ℝ) := by
          simp only [a, hji, ite_false]; exact Int.floor_le _
        have hlt_fl : ((x' j : ℝ) + s₀ * (v j : ℝ)) / (d : ℝ) < (a j : ℝ) + 1 := by
          simp only [a, hji, ite_false]; exact Int.lt_floor_add_one _
        have hmul_le := (le_div_iff₀ hd_pos).mp hfl_le
        have hlt_mul := (div_lt_iff₀ hd_pos).mp hlt_fl
        rw [hcalc, ite_eq_right_iff.mpr fun h ↦ (hji h).elim]
        exact ⟨sub_nonneg.mpr hmul_le, by linarith⟩
    let k : Fin m := L₀.equivFin ⟨z, hz_mem⟩
    have hzk : x_ k = z := by simp [x_, k]
    refine ⟨t₁ + 2 * (k.1 : ℤ) * (d : ℤ), k, a, ?_⟩
    ext j
    have hzkj := congrFun hzk j
    by_cases hji : j = i
    · subst hji
      simp only [z, x', Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Combinatorics.Grid.stdBasisVec_self, mul_one, ite_true, sub_zero] at hzkj
      simp only [pt, shift, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ite_true]
      linarith
    · simp only [z, x', Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Combinatorics.Grid.stdBasisVec_ne hji, mul_zero, sub_zero, hji, ite_false] at hzkj
      simp only [pt, shift, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hji, ite_false]
      linarith

/-- **Strip marker lemma** (`lem:generalH`): for `1 ≤ n`, `1 ≤ d`, `i : Fin n`, `v i ≠ 0`, and
any base offset `h : ℤ`, there exists a `d`-separated marker set `M ⊆ ℤ^n` inside the strip
`h ≤ x i ≤ h + stripMarkerHeight n d v i` that intersects every `v`-line in `ℤ^n`. -/
theorem exists_strip_marker_set {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) (i : Fin n)
    {v : Fin n → ℤ} (hvi : v i ≠ 0) (h : ℤ) :
    ∃ M : Set (Fin n → ℤ),
      (∀ x ∈ M, h ≤ x i ∧ x i ≤ h + (stripMarkerHeight n d v i : ℤ)) ∧
      (∀ x ∈ M, ∀ y ∈ M, x ≠ y → (d : ℝ) ≤ euclidDist x y) ∧
      (∀ x : Fin n → ℤ, ∃ a : ℤ, x + a • v ∈ M) := by
  obtain ⟨M, hstrip, hsep, hcov⟩ := exists_strip_marker_set_tight hn hd i hvi h
  have hmono : ((stripMarkerHeight n d v i - 1 : ℕ) : ℤ) ≤ (stripMarkerHeight n d v i : ℤ) :=
    Int.ofNat_le.mpr (Nat.sub_le _ _)
  exact ⟨M, fun x hx ↦ ⟨(hstrip x hx).1, by linarith [(hstrip x hx).2, hmono]⟩, hsep, hcov⟩

end StripMarkers

/-! ### 2. Polyhedral-Base Marker Sets -/

section PolyhedralBaseMarkers

/-- **Constant-coordinate polyhedral package marker lemma**: for any set `S` whose `i`-th
coordinate is constant equal to `c` and any `H ≥ stripMarkerHeight n d v i`, there is a
`d`-separated lattice subset `M` inside `polyPackage S (intToEuclid v) i H` hitting every lattice
point that crosses `S` in direction `v`. -/
theorem exists_polyPackage_marker_set_of_const_coord {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (i : Fin n) {v : Fin n → ℤ} (hvi : v i ≠ 0) (S : Set (EuclideanSpace ℝ (Fin n)))
    (c : ℝ) (hS_const : ∀ y ∈ S, y i = c) {H : ℝ}
    (hH : (stripMarkerHeight n d v i : ℝ) ≤ H) :
    ∃ M : Set (Fin n → ℤ),
      (∀ x ∈ M, intToEuclid x ∈ polyPackage S (intToEuclid v) i H) ∧
      (∀ x ∈ M, ∀ y ∈ M, x ≠ y → (d : ℝ) ≤ euclidDist x y) ∧
      (∀ x : Fin n → ℤ, Crosses S (intToEuclid v) (intToEuclid x) → ∃ a : ℤ, x + a • v ∈ M) := by
  let H₀ : ℕ := stripMarkerHeight n d v i - 1
  have hH_ge : (H₀ : ℝ) + 1 ≤ H := by
    have hnat : stripMarkerHeight n d v i = H₀ + 1 :=
      (Nat.sub_add_cancel (one_le_stripMarkerHeight n d v i)).symm
    have hcast : (stripMarkerHeight n d v i : ℝ) = (H₀ : ℝ) + 1 := by
      rw [hnat, Nat.cast_add, Nat.cast_one]
    linarith
  let h : ℤ := if 0 < v i then ⌈c⌉ else ⌊c⌋ - (H₀ : ℤ)
  obtain ⟨M₀, hstrip, hsep, hcov⟩ := exists_strip_marker_set_tight hn hd i hvi h
  let M : Set (Fin n → ℤ) := {x ∈ M₀ | Crosses S (intToEuclid v) (intToEuclid x)}
  refine ⟨M, ?_, fun x hx y hy hne ↦ hsep x hx.1 y hy.1 hne, fun x hx ↦ ?_⟩
  · rintro x ⟨hxM, hxC⟩
    obtain ⟨a₀, ha₀⟩ := crosses_iff.mp hxC
    have hcoord : (x i : ℝ) + a₀ * (v i : ℝ) = c := by
      simpa [intToEuclid_apply] using hS_const _ ha₀
    have hxiR : (h : ℝ) ≤ (x i : ℝ) ∧ (x i : ℝ) ≤ (h : ℝ) + (H₀ : ℝ) := by
      exact_mod_cast hstrip x hxM
    have ht_bounds : 0 ≤ -a₀ ∧ -a₀ ≤ H / |(intToEuclid v) i| := by
      rw [show |(intToEuclid v) i| = |(v i : ℝ)| by simp [intToEuclid_apply]]
      rcases lt_or_gt_of_ne hvi with hneg | hpos
      · have hh : (h : ℝ) = (⌊c⌋ : ℝ) - (H₀ : ℝ) := by
          simp only [h, not_lt.mpr hneg.le, ite_false, Int.cast_sub, Int.cast_natCast]
        have hxc : (x i : ℝ) ≤ c := by linarith [hh, hxiR.2, Int.floor_le c]
        have hdiff : c - (x i : ℝ) ≤ H := by linarith [hh, hxiR.1, Int.lt_floor_add_one c, hH_ge]
        have hviR : (v i : ℝ) < 0 := Int.cast_lt_zero.mpr hneg
        have hprod : (-a₀) * (-(v i : ℝ)) = c - (x i : ℝ) := by
          linarith [show (-a₀) * (-(v i : ℝ)) = a₀ * (v i : ℝ) by ring]
        refine ⟨nonneg_of_mul_nonneg_left (hprod ▸ sub_nonneg.mpr hxc) (neg_pos.mpr hviR), ?_⟩
        rw [abs_of_neg hviR, le_div_iff₀ (neg_pos.mpr hviR)]; linarith
      · have hh : (h : ℝ) = (⌈c⌉ : ℝ) := by simp [h, hpos]
        have hcx : c ≤ (x i : ℝ) := by linarith [hh, hxiR.1, Int.le_ceil c]
        have hdiff : (x i : ℝ) - c ≤ H := by linarith [hh, hxiR.2, Int.ceil_lt_add_one c, hH_ge]
        have hviR : (0 : ℝ) < (v i : ℝ) := Int.cast_pos.mpr hpos
        have hprod : (-a₀) * (v i : ℝ) = (x i : ℝ) - c := by
          linarith [show (-a₀) * (v i : ℝ) = -(a₀ * (v i : ℝ)) by ring]
        refine ⟨nonneg_of_mul_nonneg_left (by linarith) hviR, ?_⟩
        rw [abs_of_pos hviR, le_div_iff₀ hviR]; linarith
    exact mem_polyPackage.mpr ⟨-a₀, ht_bounds, intToEuclid x + a₀ • intToEuclid v, ha₀, by simp⟩
  · obtain ⟨a, haM₀⟩ := hcov x
    refine ⟨a, haM₀, ?_⟩
    rw [intToEuclid_add, intToEuclid_smul, crosses_add_smul]
    exact hx

/-- **Polyhedral-base marker lemma** (`lem:H`): for any `(n - 1)`-dimensional polyhedron `S` with
constant `i`-th coordinate, there is a `d`-separated lattice marker set `M` inside
`polyPackage S (intToEuclid v) i (stripMarkerHeight n d v i)` covering every lattice point that
crosses `S` in direction `v`. -/
theorem exists_polyhedron_package_marker_set {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (i : Fin n) {v : Fin n → ℤ} (hvi : v i ≠ 0)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsPolyhedronDim (n - 1) S)
    (hS_const : ∀ x ∈ S, ∀ y ∈ S, x i = y i) :
    ∃ M : Set (Fin n → ℤ),
      (∀ x ∈ M, intToEuclid x ∈
        polyPackage S (intToEuclid v) i (stripMarkerHeight n d v i)) ∧
      (∀ x ∈ M, ∀ y ∈ M, x ≠ y → (d : ℝ) ≤ euclidDist x y) ∧
      (∀ x : Fin n → ℤ, Crosses S (intToEuclid v) (intToEuclid x) → ∃ a : ℤ, x + a • v ∈ M) := by
  obtain ⟨y₀, hy₀⟩ := hS.nonempty
  exact exists_polyPackage_marker_set_of_const_coord hn hd i hvi S (y₀ i)
    (fun y hy ↦ hS_const y hy y₀ hy₀) le_rfl

end PolyhedralBaseMarkers

/-! ### 3. One-Dimensional Packaging and Spacing -/

section Dim1Packaging

private lemma exists_good_block_indices (m k : ℕ) {d A : ℝ} (hd : 0 < d)
    (J : Fin m → ℝ × ℝ) (hJ : ∀ j, (J j).1 ≤ (J j).2 ∧ (J j).2 - (J j).1 ≤ d) :
    ∃ idx : Fin k → Fin (2 * m + k),
      Function.Injective idx ∧
      ∀ j : Fin m, ∀ q : Fin k,
        (J j).2 ≤ A + 3 * d * ((idx q).1 : ℝ) ∨
        A + 3 * d * ((idx q).1 : ℝ) + 3 * d ≤ (J j).1 := by
  let N : ℕ := 2 * m + k
  let bad : Fin m → Finset (Fin N) := fun j ↦
    Finset.univ.filter fun r ↦
      (J j).1 < A + 3 * d * (r.1 : ℝ) + 3 * d ∧ A + 3 * d * (r.1 : ℝ) < (J j).2
  have hbad_card : ∀ j : Fin m, (bad j).card ≤ 2 := by
    intro j
    by_cases hne : (bad j).Nonempty
    · let r₀ : Fin N := (bad j).min' hne
      have hr₀_mem : r₀ ∈ bad j := Finset.min'_mem (bad j) hne
      have hr₀_lt : (J j).1 < A + 3 * d * (r₀.1 : ℝ) + 3 * d := (Finset.mem_filter.mp hr₀_mem).2.1
      have hsub : (bad j).image Fin.val ⊆ ({r₀.1, r₀.1 + 1} : Finset ℕ) := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨r, hr, rfl⟩
        have hr_ge : r₀.1 ≤ r.1 := (Finset.min'_le (bad j) r hr)
        have hr_lt : r.1 < r₀.1 + 2 := by
          by_contra hge
          push Not at hge
          have hr_gt : A + 3 * d * (r.1 : ℝ) < (J j).2 := (Finset.mem_filter.mp hr).2.2
          have hdiff_nat : (1 : ℝ) ≤ (r.1 : ℝ) - (r₀.1 : ℝ) - 1 := by
            have : r₀.1 + 2 ≤ r.1 := hge
            have hcast : ((r₀.1 : ℝ) + 2 : ℝ) ≤ (r.1 : ℝ) := by exact_mod_cast this
            linarith
          have hdiff_len : 3 * d < (J j).2 - (J j).1 := by
            have h1 : 3 * d * ((r.1 : ℝ) - (r₀.1 : ℝ) - 1) < (J j).2 - (J j).1 := by linarith
            have h2 : 3 * d * 1 ≤ 3 * d * ((r.1 : ℝ) - (r₀.1 : ℝ) - 1) := by gcongr
            linarith
          linarith [(hJ j).2]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      have hinj : (bad j).card = ((bad j).image Fin.val).card :=
        (Finset.card_image_of_injective (bad j) Fin.val_injective).symm
      rw [hinj]
      exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; norm_num
  let badAll : Finset (Fin N) := Finset.univ.biUnion bad
  have hbadAll_card : badAll.card ≤ 2 * m := by
    calc badAll.card
        ≤ ∑ j : Fin m, (bad j).card := Finset.card_biUnion_le
      _ ≤ ∑ _j : Fin m, 2 := Finset.sum_le_sum fun j _ ↦ hbad_card j
      _ = 2 * m := by simp [mul_comm]
  let good : Finset (Fin N) := Finset.univ \ badAll
  have hgood_card : k ≤ good.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  let emb : Fin good.card ↪o Fin N := good.orderEmbOfFin rfl
  let idx : Fin k → Fin N := fun q ↦ emb (Fin.castLE hgood_card q)
  refine ⟨idx, fun q₁ q₂ hq ↦ Fin.ext (by simpa using congrArg Fin.val (emb.injective hq)),
    fun j q ↦ ?_⟩
  have hmem_good : idx q ∈ good := Finset.orderEmbOfFin_mem good rfl _
  have hnot_bad : idx q ∉ bad j := fun hmem ↦
    (Finset.mem_sdiff.mp hmem_good).2 (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hmem⟩)
  have hneg : ¬ ((J j).1 < A + 3 * d * ((idx q).1 : ℝ) + 3 * d ∧
      A + 3 * d * ((idx q).1 : ℝ) < (J j).2) :=
    fun hcond ↦ hnot_bad (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcond⟩)
  rw [not_and_or, not_lt, not_lt] at hneg
  exact hneg.symm

private lemma abs_sub_ge_of_separated {d a₁ b₁ a₂ b₂ : ℝ} (h1 : b₁ + d ≤ a₂ ∨ b₂ + d ≤ a₁) :
    ∀ x ∈ Icc a₁ b₁, ∀ y ∈ Icc a₂ b₂, d ≤ |x - y| := by
  intro x hx y hy
  rcases h1 with h12 | h21
  · have hle : d ≤ y - x := by linarith [hx.2, hy.1]
    exact hle.trans (by rw [abs_sub_comm]; exact le_abs_self _)
  · have hle : d ≤ x - y := by linarith [hy.2, hx.1]
    exact hle.trans (le_abs_self _)

/-- **Real 1-dimensional packaging and spacing lemma**: given `m` intervals `J j` of length at
most `d > 0` (not necessarily contained in `[A, B]`) and `B - A ≥ 3 * d * (2 * m + k + 1)`, there
exist `k` intervals `K r ⊆ [A, B]` of length `d` pairwise separated by at least `d` and separated
by at least `d` from every `J j`. -/
theorem exists_disjoint_real_subintervals (m k : ℕ) (_ : 1 ≤ k) {d A B : ℝ} (hd : 0 < d)
    (J : Fin m → ℝ × ℝ) (hJ : ∀ j, (J j).1 ≤ (J j).2 ∧ (J j).2 - (J j).1 ≤ d)
    (hAB : 3 * d * (2 * (m : ℝ) + (k : ℝ) + 1) ≤ B - A) :
    ∃ K : Fin k → ℝ × ℝ,
      (∀ r, A ≤ (K r).1 ∧ (K r).2 ≤ B ∧ (K r).2 - (K r).1 = d) ∧
      (∀ r₁ r₂, r₁ ≠ r₂ → ∀ x ∈ Icc (K r₁).1 (K r₁).2, ∀ y ∈ Icc (K r₂).1 (K r₂).2,
        d ≤ |x - y|) ∧
      (∀ j r, ∀ x ∈ Icc (K r).1 (K r).2, ∀ y ∈ Icc (J j).1 (J j).2, d ≤ |x - y|) := by
  obtain ⟨idx, hinj, hsepJ⟩ := exists_good_block_indices m k (A := A) hd J hJ
  let K : Fin k → ℝ × ℝ := fun r ↦
    (A + 3 * d * ((idx r).1 : ℝ) + d, A + 3 * d * ((idx r).1 : ℝ) + 2 * d)
  refine ⟨K, fun r ↦ ⟨?_, ?_, ?_⟩, fun r₁ r₂ hne ↦ ?_, fun j r ↦ ?_⟩
  · have h0 : 0 ≤ 3 * d * ((idx r).1 : ℝ) + d := by positivity
    dsimp only [K]; linarith
  · have hcast : ((idx r).1 : ℝ) + 1 ≤ 2 * (m : ℝ) + (k : ℝ) := by exact_mod_cast (idx r).isLt
    have hmul : 3 * d * (((idx r).1 : ℝ) + 1) ≤ 3 * d * (2 * (m : ℝ) + (k : ℝ) + 1) := by
      gcongr; linarith
    dsimp only [K]; linarith
  · dsimp only [K]; ring
  · have hne_val : (idx r₁).1 ≠ (idx r₂).1 := fun hval ↦ hne (hinj (Fin.ext hval))
    refine abs_sub_ge_of_separated ?_
    rcases lt_or_gt_of_ne hne_val with hlt | hgt
    · left
      have hle : ((idx r₁).1 : ℝ) + 1 ≤ ((idx r₂).1 : ℝ) := by exact_mod_cast hlt
      have hmul : 3 * d * (((idx r₁).1 : ℝ) + 1) ≤ 3 * d * ((idx r₂).1 : ℝ) := by gcongr
      dsimp only [K]; linarith
    · right
      have hle : ((idx r₂).1 : ℝ) + 1 ≤ ((idx r₁).1 : ℝ) := by exact_mod_cast hgt
      have hmul : 3 * d * (((idx r₂).1 : ℝ) + 1) ≤ 3 * d * ((idx r₁).1 : ℝ) := by gcongr
      dsimp only [K]; linarith
  · refine abs_sub_ge_of_separated ?_
    rcases hsepJ j r with hleft | hright
    · right; dsimp only [K]; linarith
    · left; dsimp only [K]; linarith

/-- **Integer 1-dimensional packaging and spacing lemma** (`lem:dim1packaging`): given `m`
subintervals `J j` of `[A, B]` of length at most `d ≥ 1` and `B - A ≥ 3 * d * (2 * m + k + 1)`,
there exist `k` integer subintervals `K r ⊆ [A, B]` of length `d` pairwise separated by at least
`d` and separated by at least `d` from every `J j`. -/
theorem exists_disjoint_int_subintervals (m d k : ℕ) (hd : 1 ≤ d) (_ : 1 ≤ k) {A B : ℤ}
    (J : Fin m → ℤ × ℤ)
    (hJ : ∀ j, A ≤ (J j).1 ∧ (J j).1 ≤ (J j).2 ∧ (J j).2 ≤ B ∧ (J j).2 - (J j).1 ≤ (d : ℤ))
    (hAB : (3 * d * (2 * m + k + 1) : ℤ) ≤ B - A) :
    ∃ K : Fin k → ℤ × ℤ,
      (∀ r, A ≤ (K r).1 ∧ (K r).2 ≤ B ∧ (K r).2 - (K r).1 = (d : ℤ)) ∧
      (∀ r₁ r₂, r₁ ≠ r₂ → ∀ x ∈ Icc (K r₁).1 (K r₁).2, ∀ y ∈ Icc (K r₂).1 (K r₂).2,
        (d : ℤ) ≤ |x - y|) ∧
      (∀ j r, ∀ x ∈ Icc (K r).1 (K r).2, ∀ y ∈ Icc (J j).1 (J j).2, (d : ℤ) ≤ |x - y|) := by
  let JR : Fin m → ℝ × ℝ := fun j ↦ Prod.mk ((J j).1 : ℝ) ((J j).2 : ℝ)
  have hJR : ∀ j, (JR j).1 ≤ (JR j).2 ∧ (JR j).2 - (JR j).1 ≤ (d : ℝ) := fun j ↦ by
    dsimp only [JR]; exact ⟨Int.cast_le.mpr (hJ j).2.1, by exact_mod_cast (hJ j).2.2.2⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  obtain ⟨idx, hinj, hsepJ⟩ := exists_good_block_indices m k (A := (A : ℝ)) hd_pos JR hJR
  let K : Fin k → ℤ × ℤ := fun r ↦
    (A + 3 * (d : ℤ) * ((idx r).1 : ℤ) + (d : ℤ),
     A + 3 * (d : ℤ) * ((idx r).1 : ℤ) + 2 * (d : ℤ))
  refine ⟨K, fun r ↦ ⟨?_, ?_, ?_⟩, fun r₁ r₂ hne x hx y hy ↦ ?_, fun j r x hx y hy ↦ ?_⟩
  · have : 0 ≤ 3 * (d : ℤ) * ((idx r).1 : ℤ) + (d : ℤ) := by positivity
    dsimp only [K]; omega
  · have hlt : ((idx r).1 : ℤ) + 1 ≤ (2 * m + k : ℤ) := by exact_mod_cast (idx r).isLt
    have hmul : 3 * (d : ℤ) * (((idx r).1 : ℤ) + 1) ≤ 3 * (d : ℤ) * (2 * m + k + 1 : ℤ) := by
      have : (0 : ℤ) ≤ 3 * (d : ℤ) := by positivity
      nlinarith
    have hcast : (3 * (d : ℤ) * (2 * (m : ℤ) + (k : ℤ) + 1)) ≤ B - A := by exact_mod_cast hAB
    dsimp only [K]; linarith
  · dsimp only [K]; ring
  · have hne_val : (idx r₁).1 ≠ (idx r₂).1 := fun hval ↦ hne (hinj (Fin.ext hval))
    have hxR : (x : ℝ) ∈ Icc ((K r₁).1 : ℝ) ((K r₁).2 : ℝ) :=
      ⟨Int.cast_le.mpr hx.1, Int.cast_le.mpr hx.2⟩
    have hyR : (y : ℝ) ∈ Icc ((K r₂).1 : ℝ) ((K r₂).2 : ℝ) :=
      ⟨Int.cast_le.mpr hy.1, Int.cast_le.mpr hy.2⟩
    have hR : (d : ℝ) ≤ |(x : ℝ) - (y : ℝ)| := by
      refine abs_sub_ge_of_separated ?_ (x : ℝ) hxR (y : ℝ) hyR
      rcases lt_or_gt_of_ne hne_val with hlt | hgt
      · left
        have hle : ((idx r₁).1 : ℝ) + 1 ≤ ((idx r₂).1 : ℝ) := by exact_mod_cast hlt
        have hmul : 3 * (d : ℝ) * (((idx r₁).1 : ℝ) + 1) ≤ 3 * (d : ℝ) * ((idx r₂).1 : ℝ) := by
          gcongr
        dsimp only [K]; push_cast; linarith
      · right
        have hle : ((idx r₂).1 : ℝ) + 1 ≤ ((idx r₁).1 : ℝ) := by exact_mod_cast hgt
        have hmul : 3 * (d : ℝ) * (((idx r₂).1 : ℝ) + 1) ≤ 3 * (d : ℝ) * ((idx r₁).1 : ℝ) := by
          gcongr
        dsimp only [K]; push_cast; linarith
    rw [← Int.cast_le (R := ℝ)]; simpa [Int.cast_abs] using hR
  · have hxR : (x : ℝ) ∈ Icc ((K r).1 : ℝ) ((K r).2 : ℝ) :=
      ⟨Int.cast_le.mpr hx.1, Int.cast_le.mpr hx.2⟩
    have hyR : (y : ℝ) ∈ Icc ((J j).1 : ℝ) ((J j).2 : ℝ) :=
      ⟨Int.cast_le.mpr hy.1, Int.cast_le.mpr hy.2⟩
    have hR : (d : ℝ) ≤ |(x : ℝ) - (y : ℝ)| := by
      refine abs_sub_ge_of_separated ?_ (x : ℝ) hxR (y : ℝ) hyR
      rcases hsepJ j r with hleft | hright
      · right; dsimp only [K, JR] at *; push_cast; linarith
      · left; dsimp only [K, JR] at *; push_cast; linarith
    rw [← Int.cast_le (R := ℝ)]; simpa [Int.cast_abs] using hR

end Dim1Packaging

/-! ### 4. One-Direction Multi-Package Placement -/

section OneDirectionMultiple

/-- **Real one-direction multi-package placement lemma**: given `k` constant-$\pi_i$-coordinate
bases `Q q` inside `π_i⁻¹([R.lower i, R.upper i])`, `m` obstacle coordinate intervals `J j` of
length at most `d`, `H + 2 * euclidNorm v < d`, and `3 * d * (2 * m + k + 1) ≤ R.upper i -
R.lower i`, there exist integer shifts `a : Fin k → ℤ` placing all packages `P q` inside the
`i`-th strip of `R`, separated pairwise and from every `J j`-slab by at least `d`. -/
theorem exists_disjoint_shifted_packages_one_dir_real {m n k : ℕ} (_ : 1 ≤ n) (hk : 1 ≤ k)
    (i : Fin n) {d H : ℝ} (hd : 0 < d) (_ : 0 ≤ H) (R : Combinatorics.Grid.GenIntRect n)
    {v : Fin n → ℤ} (hvi : v i ≠ 0) (hdH : H + 2 * euclidNorm v < d)
    (Q : Fin k → Set (EuclideanSpace ℝ (Fin n)))
    (hQ_const : ∀ q : Fin k, ∃ c : ℝ,
      c ∈ Icc (R.lower i : ℝ) (R.upper i : ℝ) ∧ ∀ y ∈ Q q, y i = c)
    (J : Fin m → ℝ × ℝ) (hJ : ∀ j, (J j).1 ≤ (J j).2 ∧ (J j).2 - (J j).1 ≤ d)
    (hside : 3 * d * (2 * (m : ℝ) + (k : ℝ) + 1) ≤ (R.upper i : ℝ) - (R.lower i : ℝ)) :
    ∃ a : Fin k → ℤ,
      let P : Fin k → Set (EuclideanSpace ℝ (Fin n)) := fun q ↦
        polyPackage ((fun y ↦ y + (a q : ℝ) • intToEuclid v) '' Q q) (intToEuclid v) i H
      (∀ q x, x ∈ P q → (R.lower i : ℝ) ≤ x i ∧ x i ≤ (R.upper i : ℝ)) ∧
      (∀ q₁ q₂, q₁ ≠ q₂ → ENNReal.ofReal d ≤ setEuclidDist (P q₁) (P q₂)) ∧
      (∀ j q, ENNReal.ofReal d ≤
        setEuclidDist (P q) {x : EuclideanSpace ℝ (Fin n) | (J j).1 ≤ x i ∧ x i ≤ (J j).2}) := by
  obtain ⟨K, hK_bounds, hK_sep, hKJ_sep⟩ :=
    exists_disjoint_real_subintervals m k hk hd J hJ hside
  choose c hc_bounds hc_eq using hQ_const
  let a : Fin k → ℤ := fun q ↦
    if 0 < v i then ⌈((K q).1 - c q) / (v i : ℝ)⌉
    else -⌈((K q).1 + H - c q) / (-(v i : ℝ))⌉
  have ha_mem : ∀ q x,
      x ∈ polyPackage ((fun y ↦ y + (a q : ℝ) • intToEuclid v) '' Q q) (intToEuclid v) i H →
        x i ∈ Icc (K q).1 (K q).2 := by
    intro q x hx
    rcases mem_polyPackage.mp hx with ⟨t, ⟨ht0, ht1⟩, _, ⟨y, hyQ, rfl⟩, rfl⟩
    have hyi : y i = c q := hc_eq q y hyQ
    have hxi : (y + (a q : ℝ) • intToEuclid v + t • intToEuclid v) i =
        c q + (a q : ℝ) * (v i : ℝ) + t * (v i : ℝ) := by simp [hyi, intToEuclid_apply]
    have hvi_abs_le : |(v i : ℝ)| ≤ euclidNorm v := abs_le_euclidNorm v i
    have hnorm_nonneg : 0 ≤ euclidNorm v := euclidNorm_nonneg v
    have hHd : H + |(v i : ℝ)| < d := by linarith
    have hK_len : (K q).2 = (K q).1 + d := by linarith [(hK_bounds q).2.2]
    rw [hxi, mem_Icc, hK_len]
    rcases lt_or_gt_of_ne hvi with hneg | hpos
    · have hviR : (v i : ℝ) < 0 := Int.cast_lt_zero.mpr hneg
      have hu_pos : 0 < -(v i : ℝ) := by linarith
      rw [intToEuclid_apply, abs_of_neg hviR] at ht1
      have htv0 : t * (v i : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0 hviR.le
      have hmul : t * (-(v i : ℝ)) ≤ H := (le_div_iff₀ hu_pos).mp ht1
      have htvH : -H ≤ t * (v i : ℝ) := by linarith
      let u : ℝ := -(v i : ℝ)
      let b : ℤ := ⌈((K q).1 + H - c q) / u⌉
      have ha_eq : a q = -b := by simp [a, not_lt.mpr hneg.le, b, u]
      have hbu_ge : (K q).1 + H - c q ≤ (b : ℝ) * u := (div_le_iff₀ hu_pos).mp (Int.le_ceil _)
      have hbu_lt : (b : ℝ) * u < (K q).1 + H - c q + u := by
        have := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one (((K q).1 + H - c q) / u)) hu_pos
        rwa [add_mul, div_mul_cancel₀ _ hu_pos.ne', one_mul] at this
      have hau : (a q : ℝ) * (v i : ℝ) = (b : ℝ) * u := by
        rw [ha_eq, Int.cast_neg]; dsimp only [u]; ring
      have hu_abs : u = |(v i : ℝ)| := (abs_of_neg hviR).symm
      rw [hau]
      constructor <;> linarith
    · have hviR : (0 : ℝ) < (v i : ℝ) := Int.cast_pos.mpr hpos
      rw [intToEuclid_apply, abs_of_pos hviR] at ht1
      have htv0 : 0 ≤ t * (v i : ℝ) := mul_nonneg ht0 hviR.le
      have htvH : t * (v i : ℝ) ≤ H := (le_div_iff₀ hviR).mp ht1
      have ha_eq : a q = ⌈((K q).1 - c q) / (v i : ℝ)⌉ := by simp [a, hpos]
      have hau_ge : (K q).1 - c q ≤ (a q : ℝ) * (v i : ℝ) :=
        (div_le_iff₀ hviR).mp (ha_eq ▸ Int.le_ceil _)
      have hau_lt : (a q : ℝ) * (v i : ℝ) < (K q).1 - c q + (v i : ℝ) := by
        have := mul_lt_mul_of_pos_right (ha_eq ▸ Int.ceil_lt_add_one (((K q).1 - c q) / (v i : ℝ)))
          hviR
        rwa [add_mul, div_mul_cancel₀ _ hviR.ne', one_mul] at this
      have hvi_abs : (v i : ℝ) = |(v i : ℝ)| := (abs_of_pos hviR).symm
      constructor <;> linarith
  refine ⟨a, ?_, ?_, ?_⟩
  · intro q x hx
    have hmem := ha_mem q x hx
    exact ⟨(hK_bounds q).1.trans hmem.1, hmem.2.trans (hK_bounds q).2.1⟩
  · intro q₁ q₂ hne
    rw [ofReal_le_setEuclidDist_iff]
    intro x hx y hy
    have hdist_coord : d ≤ |x i - y i| := hK_sep q₁ q₂ hne (x i) (ha_mem q₁ x hx)
      (y i) (ha_mem q₂ y hy)
    exact hdist_coord.trans (Real.dist_eq (x i) (y i) ▸ PiLp.dist_apply_le x y i)
  · intro j q
    rw [ofReal_le_setEuclidDist_iff]
    intro x hx y hy
    have hdist_coord : d ≤ |x i - y i| := hKJ_sep j q (x i) (ha_mem q x hx) (y i) hy
    exact hdist_coord.trans (Real.dist_eq (x i) (y i) ▸ PiLp.dist_apply_le x y i)

/-- **Literal one-direction multi-package placement lemma** (`lem:1directionmultiple`): given `k`
`(n - 1)`-dimensional polyhedra `Q q ⊆ rectUpperFaceHull R i ∪ rectLowerFaceHull R i` with constant
`i`-th coordinate, `m` integer subintervals `J j ⊆ [R.lower i, R.upper i]` of length at most `d`,
`H + 2 * euclidNorm v < d`, and `R.sideLen i ≥ 3 * d * (2 * m + k + 1)`, there exist integer
shifts `a : Fin k → ℤ` placing all packages inside `[R.lower i, R.upper i]` with pairwise and
obstacle-slab Euclidean separation at least `d`. -/
theorem exists_disjoint_shifted_packages_one_dir {m n d k H : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (hk : 1 ≤ k) (_ : 1 ≤ H) (i : Fin n) (R : Combinatorics.Grid.GenIntRect n)
    (_ : R.IsNondegen) {v : Fin n → ℤ} (hvi : v i ≠ 0)
    (hdH : (H : ℝ) + 2 * euclidNorm v < (d : ℝ))
    (Q : Fin k → Set (EuclideanSpace ℝ (Fin n)))
    (hQ_dim : ∀ q : Fin k, IsPolyhedronDim (n - 1) (Q q))
    (hQ_sub : ∀ q : Fin k, Q q ⊆ rectUpperFaceHull R i ∪ rectLowerFaceHull R i)
    (hQ_const : ∀ q : Fin k, ∀ x ∈ Q q, ∀ y ∈ Q q, x i = y i)
    (J : Fin m → ℤ × ℤ)
    (hJ : ∀ j : Fin m,
      R.lower i ≤ (J j).1 ∧ (J j).1 ≤ (J j).2 ∧ (J j).2 ≤ R.upper i ∧ (J j).2 - (J j).1 ≤ (d : ℤ))
    (hside : 3 * d * (2 * m + k + 1) ≤ R.sideLen i) :
    ∃ a : Fin k → ℤ,
      let P : Fin k → Set (EuclideanSpace ℝ (Fin n)) := fun q ↦
        polyPackage ((fun y ↦ y + (a q : ℝ) • intToEuclid v) '' Q q) (intToEuclid v) i (H : ℝ)
      (∀ q x, x ∈ P q → (R.lower i : ℝ) ≤ x i ∧ x i ≤ (R.upper i : ℝ)) ∧
      (∀ q₁ q₂, q₁ ≠ q₂ → ENNReal.ofReal (d : ℝ) ≤ setEuclidDist (P q₁) (P q₂)) ∧
      (∀ j q, ENNReal.ofReal (d : ℝ) ≤
        setEuclidDist (P q)
          (intToEuclid '' {x : Fin n → ℤ | (J j).1 ≤ x i ∧ x i ≤ (J j).2})) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hH_nonneg : (0 : ℝ) ≤ (H : ℝ) := Nat.cast_nonneg H
  have hQ_c : ∀ q : Fin k, ∃ c : ℝ,
      c ∈ Icc (R.lower i : ℝ) (R.upper i : ℝ) ∧ ∀ y ∈ Q q, y i = c := fun q ↦ by
    obtain ⟨y₀, hy₀⟩ := (hQ_dim q).nonempty
    refine ⟨y₀ i, ?_, fun y hy ↦ hQ_const q y hy y₀ hy₀⟩
    have hy₀_hull : y₀ ∈ rectHull R := by
      rcases hQ_sub q hy₀ with hyU | hyL
      · exact rectUpperFaceHull_subset R i hyU
      · exact rectLowerFaceHull_subset R i hyL
    exact mem_rectHull_iff.mp hy₀_hull i
  let JR : Fin m → ℝ × ℝ := fun j ↦ Prod.mk ((J j).1 : ℝ) ((J j).2 : ℝ)
  have hJR : ∀ j, (JR j).1 ≤ (JR j).2 ∧ (JR j).2 - (JR j).1 ≤ (d : ℝ) := fun j ↦ by
    dsimp only [JR]; exact ⟨Int.cast_le.mpr (hJ j).2.1, by exact_mod_cast (hJ j).2.2.2⟩
  have hsideR : 3 * (d : ℝ) * (2 * (m : ℝ) + (k : ℝ) + 1) ≤ (R.upper i : ℝ) - (R.lower i : ℝ) := by
    have hside_real : (R.sideLen i : ℝ) = (R.upper i : ℝ) - (R.lower i : ℝ) := by
      exact_mod_cast R.natCast_sideLen i
    rw [← hside_real]
    exact_mod_cast hside
  obtain ⟨a, h1, h2, h3⟩ := exists_disjoint_shifted_packages_one_dir_real hn hk i hd_pos hH_nonneg
    R hvi hdH Q hQ_c JR hJR hsideR
  refine ⟨a, h1, h2, fun j q ↦ (h3 j q).trans (setEuclidDist_mono Subset.rfl ?_)⟩
  rintro _ ⟨x, hx, rfl⟩
  simp only [Set.mem_ofPred_eq, intToEuclid_apply, JR]
  exact ⟨Int.cast_le.mpr hx.1, Int.cast_le.mpr hx.2⟩

end OneDirectionMultiple

/-! ### 5. Non-Vacuity Witnesses -/

section Witnesses

private lemma isPolyhedronDim_one_rectSlice (R : Combinatorics.Grid.GenIntRect 2)
    (c : ℤ) (hc : R.lower 0 ≤ c ∧ c ≤ R.upper 0) (h1 : R.lower 1 + 1 ≤ R.upper 1) :
    IsPolyhedronDim 1 {x ∈ rectHull R | x 0 = (c : ℝ)} := by
  let R' : Combinatorics.Grid.GenIntRect 2 := R.updateCoord 0 c c le_rfl
  have hEq : {x ∈ rectHull R | x 0 = (c : ℝ)} = rectHull R' := by
    ext x; simp only [mem_ofPred_eq, mem_rectHull_iff]
    refine ⟨fun ⟨hx, hx0⟩ j ↦ ?_, fun hx ↦ ⟨fun j ↦ ?_, ?_⟩⟩
    · fin_cases j
      · simp [R', hx0]
      · simpa [R'] using hx 1
    · fin_cases j
      · have := hx 0; simp only [R', Combinatorics.Grid.GenIntRect.updateCoord_lower,
          Combinatorics.Grid.GenIntRect.updateCoord_upper, Function.update_self] at this
        exact ⟨(Int.cast_le.mpr hc.1).trans this.1, this.2.trans (Int.cast_le.mpr hc.2)⟩
      · simpa [R'] using hx 1
    · have := hx 0; simp only [R', Combinatorics.Grid.GenIntRect.updateCoord_lower,
        Combinatorics.Grid.GenIntRect.updateCoord_upper, Function.update_self] at this
      exact le_antisymm this.2 this.1
  refine isPolyhedronDim_iff.mpr ⟨⟨2 * 2, hEq ▸ isLeMHedron_rectHull R'⟩, ?_⟩
  have hV : vectorSpan ℝ {x ∈ rectHull R | x 0 = (c : ℝ)} =
      Submodule.span ℝ {EuclideanSpace.single (1 : Fin 2) (1 : ℝ)} := by
    refine le_antisymm ?_ ?_
    · rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨x, hx, y, hy, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_span_singleton]
      refine ⟨x 1 - y 1, ?_⟩
      ext j; fin_cases j <;> simp [vsub_eq_sub, hx.2, hy.2]
    · rw [Submodule.span_singleton_le_iff_mem]
      let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(c : ℝ), (R.lower 1 : ℝ)]
      let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(c : ℝ), (R.lower 1 : ℝ) + 1]
      have hx₀ : x₀ ∈ {x ∈ rectHull R | x 0 = (c : ℝ)} := ⟨mem_rectHull_iff.mpr fun j ↦ by
        fin_cases j
        · simp [x₀, Int.cast_le.mpr hc.1, Int.cast_le.mpr hc.2]
        · simp [x₀, show (R.lower 1 : ℝ) ≤ (R.upper 1 : ℝ) by exact_mod_cast R.le 1],
        by simp [x₀]⟩
      have hx₁ : x₁ ∈ {x ∈ rectHull R | x 0 = (c : ℝ)} := ⟨mem_rectHull_iff.mpr fun j ↦ by
        fin_cases j
        · simp [x₁, Int.cast_le.mpr hc.1, Int.cast_le.mpr hc.2]
        · have hle : (R.lower 1 : ℝ) + 1 ≤ (R.upper 1 : ℝ) := by exact_mod_cast h1
          simp [x₁, hle],
        by simp [x₁]⟩
      have hsub : x₁ -ᵥ x₀ = EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
        ext j; fin_cases j <;> simp [vsub_eq_sub, x₀, x₁]
      exact hsub ▸ vsub_mem_vectorSpan ℝ hx₁ hx₀
  rw [hV, finrank_span_singleton]
  intro h0
  have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) h0
  simp at this

/-- Concrete 2-dimensional non-vacuity witness for `exists_polyhedron_package_marker_set` and
`exists_disjoint_shifted_packages_one_dir` along the non-axis direction `v = (1, 1)`. -/
theorem exists_two_dim_strip_and_one_dir_witness :
    (∃ M : Set (Fin 2 → ℤ),
      M.Nonempty ∧
      (∀ x ∈ M, intToEuclid x ∈
        polyPackage (rectLowerFaceHull
          ⟨![0, 0], ![2, 2], fun i ↦ by fin_cases i <;> decide⟩ 0)
          (intToEuclid ![1, 1]) 0 (stripMarkerHeight 2 2 ![1, 1] 0)) ∧
      (∀ x ∈ M, ∀ y ∈ M, x ≠ y → (2 : ℝ) ≤ euclidDist x y)) ∧
    (∃ a : Fin 2 → ℤ,
      let R : Combinatorics.Grid.GenIntRect 2 :=
        ⟨![0, 0], ![90, 2], fun i ↦ by fin_cases i <;> decide⟩
      let Q : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)) :=
        ![rectLowerFaceHull R 0, rectUpperFaceHull R 0]
      let P : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)) := fun q ↦
        polyPackage ((fun y ↦ y + (a q : ℝ) • intToEuclid ![1, 1]) '' Q q)
          (intToEuclid ![1, 1]) 0 1
      (∀ q x, x ∈ P q → (0 : ℝ) ≤ x 0 ∧ x 0 ≤ 90) ∧
      ENNReal.ofReal 6 ≤ setEuclidDist (P 0) (P 1) ∧
      (∀ q : Fin 2, ENNReal.ofReal 6 ≤
        setEuclidDist (P q) (intToEuclid '' {x : Fin 2 → ℤ | 10 ≤ x 0 ∧ x 0 ≤ 15}))) := by
  constructor
  · let R₀ : Combinatorics.Grid.GenIntRect 2 :=
      ⟨![0, 0], ![2, 2], fun i ↦ by fin_cases i <;> decide⟩
    let S : Set (EuclideanSpace ℝ (Fin 2)) := rectLowerFaceHull R₀ 0
    have hS_dim : IsPolyhedronDim (2 - 1) S := by
      change IsPolyhedronDim 1 (rectLowerFaceHull R₀ 0)
      rw [rectLowerFaceHull_eq]
      exact isPolyhedronDim_one_rectSlice R₀ (R₀.lower 0) ⟨le_rfl, R₀.le 0⟩ (by decide)
    have hS_const : ∀ x ∈ S, ∀ y ∈ S, x 0 = y 0 := fun x hx y hy ↦ by
      rw [(mem_rectLowerFaceHull_iff.mp hx).2, (mem_rectLowerFaceHull_iff.mp hy).2]
    obtain ⟨M, hpack, hsep, hcov⟩ := exists_polyhedron_package_marker_set (n := 2) (d := 2)
      (by decide) (by decide) 0 (v := ![1, 1]) (by decide) hS_dim hS_const
    have hcross : Crosses S (intToEuclid ![1, 1]) (intToEuclid 0) := by
      refine crosses_iff.mpr ⟨0, ?_⟩
      simp only [zero_smul, add_zero]
      exact mem_rectLowerFaceHull_iff.mpr ⟨mem_rectHull_iff.mpr fun j ↦ by
        fin_cases j <;> simp [R₀], by simp [R₀]⟩
    obtain ⟨a, haM⟩ := hcov 0 hcross
    exact ⟨M, ⟨0 + a • ![1, 1], haM⟩, hpack, hsep⟩
  · let R : Combinatorics.Grid.GenIntRect 2 :=
      ⟨![0, 0], ![90, 2], fun i ↦ by fin_cases i <;> decide⟩
    have hR : R.IsNondegen := fun i ↦ by fin_cases i <;> decide
    let Q : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)) :=
      ![rectLowerFaceHull R 0, rectUpperFaceHull R 0]
    have hQ_dim : ∀ q : Fin 2, IsPolyhedronDim (2 - 1) (Q q) := fun q ↦ by
      fin_cases q
      · simpa [Q, rectLowerFaceHull_eq] using
          isPolyhedronDim_one_rectSlice R (R.lower 0) ⟨le_rfl, R.le 0⟩ (by decide)
      · simpa [Q, rectUpperFaceHull_eq] using
          isPolyhedronDim_one_rectSlice R (R.upper 0) ⟨R.le 0, le_rfl⟩ (by decide)
    have hQ_sub : ∀ q : Fin 2, Q q ⊆ rectUpperFaceHull R 0 ∪ rectLowerFaceHull R 0 := fun q ↦ by
      fin_cases q <;> [exact subset_union_right; exact subset_union_left]
    have hQ_const : ∀ q : Fin 2, ∀ x ∈ Q q, ∀ y ∈ Q q, x 0 = y 0 := fun q x hx y hy ↦ by
      fin_cases q
      · rw [(mem_rectLowerFaceHull_iff.mp hx).2, (mem_rectLowerFaceHull_iff.mp hy).2]
      · rw [(mem_rectUpperFaceHull_iff.mp hx).2, (mem_rectUpperFaceHull_iff.mp hy).2]
    have hdH : ((1 : ℕ) : ℝ) + 2 * euclidNorm ![1, 1] < ((6 : ℕ) : ℝ) := by
      have hnorm : euclidNorm ![1, 1] = Real.sqrt 2 := by
        rw [euclidNorm_eq_sqrt_sum]; norm_num [Fin.sum_univ_two]
      have hsqrt : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      rw [hnorm]; norm_num; linarith
    let J : Fin 1 → ℤ × ℤ := fun _ ↦ (10, 15)
    have hJ : ∀ j : Fin 1, R.lower 0 ≤ (J j).1 ∧ (J j).1 ≤ (J j).2 ∧
        (J j).2 ≤ R.upper 0 ∧ (J j).2 - (J j).1 ≤ (6 : ℤ) := fun j ↦ by simp [J, R]
    have hside : 3 * 6 * (2 * 1 + 2 + 1) ≤ R.sideLen 0 := by decide
    obtain ⟨a, h1, h2, h3⟩ := exists_disjoint_shifted_packages_one_dir (m := 1) (n := 2) (d := 6)
      (k := 2) (H := 1) (by decide) (by decide) (by decide) (by decide) 0 R hR (v := ![1, 1])
      (by decide) hdH Q hQ_dim hQ_sub hQ_const J hJ hside
    have hc1 : ((1 : ℕ) : ℝ) = (1 : ℝ) := Nat.cast_one
    have hc6 : ((6 : ℕ) : ℝ) = (6 : ℝ) := by norm_num
    dsimp only [Q, J] at h1 h2 h3
    rw [hc1] at h1 h2 h3
    rw [hc6] at h2 h3
    exact ⟨a, fun q x hx ↦ by simpa [R] using h1 q x hx, h2 0 1 (by decide), fun q ↦ h3 0 q⟩

end Witnesses

end Papers.arxiv_2606_15627
