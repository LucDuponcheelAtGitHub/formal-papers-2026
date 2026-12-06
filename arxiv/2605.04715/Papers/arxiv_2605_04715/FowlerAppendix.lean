module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael T. M. Emmerich, Ksenia
   Pereverdieva, André Deutz, "On the Complexity of Minimum Riesz s-Energy Subset Selection in
   Euclidean and Ultrametric Spaces", arXiv:2605.04715, https://arxiv.org/abs/2605.04715.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.SeparatedRieszSum
public import Papers.arxiv_2605_04715.Defs
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.ZetaValues

/-!
# Appendix B: A Fowler-Style Fixed-`s` Route and Its Limitation

Formalizes Appendix B of Emmerich, Pereverdieva, and Deutz, *On the
Complexity of Minimum Riesz s-Energy Subset Selection in Euclidean and Ultrametric Spaces*
(`arXiv:2605.04715`):

* **Lemma 4 (`\label{lem:gap-app}`, Local overlap gap)**
  (`Emmerich2026RieszEuclideanAndUltrametric.tex:929-939`): `local_overlap_gap`.
* **Lemma 5 (`\label{lem:pointwise-budget-app}`, Pointwise far-field budget)** and **Remark 8
  (`\label{rem:basel-app}`, Basel problem special case `s = 3`)**
  (`Emmerich2026RieszEuclideanAndUltrametric.tex:965-1011`):
  * Counterexamples `not_annulus_card_le_six_mul` and `not_pointwise_far_field_budget_six`
    demonstrating that for every disc radius `r > 0`, a finite strictly non-overlapping planar
    configuration (drawn from a slightly dilated hexagonal lattice, so even closed discs of
    radius `r` are pairwise disjoint) places `12 > 6` centres in the first annulus
    `A_1(p) = {x | 2 r ≤ ‖x - p‖ < 4 r}` and at `s = 3` yields
    `∑_{q ∈ S \ {p}} ‖p - q‖ ^ (-3) > 6 (2 r) ^ (-3) ζ(2) = (2 r) ^ (-3) π²`
    (documented in `Papers/arxiv_2605_04715/README.md` under `## Formalization Notes`).
  * Repaired universal theorems `pointwise_far_field_budget` and `basel_pointwise_budget`
    establishing `∑_{q ∈ S \ {p}} ‖p - q‖ ^ (-s) ≤ 24 (2 r) ^ (-s) ∑_{i ≥ 1} i ^ (1 - s)
    = 24 (2 r) ^ (-s) Re ζ(s - 1)` for all `s > 2`, `r > 0`, and non-overlapping planar disc
    configurations `S` (and `≤ 4 π² (2 r) ^ (-3)` at `s = 3`).
* **Corollary 2 (`\label{cor:linear-budget-app}`, Linear admissible-energy budget)**
  (`Emmerich2026RieszEuclideanAndUltrametric.tex:1015-1021`): `linear_admissible_energy_budget`,
  proved verbatim (`∃ C_s > 0, ∀ S, E_s(S) ≤ C_s * |S|`).
* **Proposition 2 (`\label{prop:fowler-obstruction-app}`, Interpretation of the obstruction)**
  (`Emmerich2026RieszEuclideanAndUltrametric.tex:1058-1065`): `fowler_fixed_s_obstruction`.
-/

public section

open PaperLib

namespace Papers.arxiv_2605_04715

/-- Abbreviation for the Euclidean plane `ℝ²`. -/
public abbrev EuclideanPlane : Type := EuclideanSpace ℝ (Fin 2)

/-- Constructing a point `(x, y)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planePt (x y : ℝ) : EuclideanPlane :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x, y]

/-- Squared Euclidean distance between `planePt x₁ y₁` and `planePt x₂ y₂`. -/
theorem dist_sq_planePt (x₁ y₁ x₂ y₂ : ℝ) :
    dist (planePt x₁ y₁) (planePt x₂ y₂) ^ 2 = (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_two]
  simp only [planePt, WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.dist_eq, sq_abs]

/-- Predicate that a finite set `S ⊆ ℝ²` consists of centres of pairwise non-overlapping open
discs of radius `r` (`Emmerich2026RieszEuclideanAndUltrametric.tex:919, 967`), i.e. the open
discs `Metric.ball q r` for `q ∈ S` are pairwise disjoint. -/
def IsNonOverlappingDiscConfig (r : ℝ) (S : Finset EuclideanPlane) : Prop :=
  (S : Set EuclideanPlane).PairwiseDisjoint fun q ↦ Metric.ball q r

/-- Pairwise disjointness of open radius-`r` discs (`r > 0`) is equivalent to minimum pairwise
centre distance at least `2 r`. -/
theorem isNonOverlappingDiscConfig_iff {r : ℝ} (_hr : 0 < r) (S : Finset EuclideanPlane) :
    IsNonOverlappingDiscConfig r S ↔
      (S : Set EuclideanPlane).Pairwise fun p q ↦ 2 * r ≤ dist p q := by
  constructor
  · intro hdisj p hp q hq hpq
    by_contra hlt
    push Not at hlt
    set m : EuclideanPlane := (1 / 2 : ℝ) • (p + q)
    have hmp : dist m p < r := by
      have heq : m - p = (1 / 2 : ℝ) • (q - p) := by
        simp only [m, smul_add]
        module
      rw [dist_eq_norm, heq, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
        ← dist_eq_norm, dist_comm q p]
      linarith
    have hmq : dist m q < r := by
      have heq : m - q = (1 / 2 : ℝ) • (p - q) := by
        simp only [m, smul_add]
        module
      rw [dist_eq_norm, heq, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
        ← dist_eq_norm]
      linarith
    exact Set.disjoint_left.mp (hdisj hp hq hpq) (Metric.mem_ball.mpr hmp)
      (Metric.mem_ball.mpr hmq)
  · intro hsep p hp q hq hpq
    exact PaperLib.EuclideanGeometry.disjoint_ball_of_two_mul_le_dist (hsep hp hq hpq)

/-- Concentric annulus `A_i(p) = {x ∈ ℝ² | 2 i r ≤ ‖x - p‖ < 2 (i + 1) r}` from Appendix B.2
(`Emmerich2026RieszEuclideanAndUltrametric.tex:960`). -/
public abbrev fowlerAnnulus (p : EuclideanPlane) (r : ℝ) (i : ℕ) : Set EuclideanPlane :=
  PaperLib.EuclideanGeometry.separatedAnnulus p r i

/-! ### Lemma 4: Local overlap gap -/

/-- **Lemma 4 (`\label{lem:gap-app}`, Local overlap gap)**
(`Emmerich2026RieszEuclideanAndUltrametric.tex:929-939`): at exponent `s > 0` and disc radius
`r > 0`, any distinct forced-overlap pair with centre distance at most `(3 / 2) r` contributes at
least `((3 / 2) r) ^ (-s)`, any admissible non-overlap pair with centre distance at least `2 r`
contributes at most `(2 r) ^ (-s)`, and `(2 r) ^ (-s) < ((3 / 2) r) ^ (-s)`. -/
theorem local_overlap_gap {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    (∀ p q : EuclideanPlane, p ≠ q → dist p q ≤ (3 / 2 : ℝ) * r →
      ((3 / 2 : ℝ) * r) ^ (-s) ≤ dist p q ^ (-s)) ∧
    (∀ p q : EuclideanPlane, 2 * r ≤ dist p q →
      dist p q ^ (-s) ≤ (2 * r) ^ (-s)) ∧
    (2 * r) ^ (-s) < ((3 / 2 : ℝ) * r) ^ (-s) :=
  ⟨fun _ _ hpq hle ↦ PaperLib.Metric.rpow_neg_le_rpow_neg_of_le hs (dist_pos.mpr hpq) hle,
    fun _ _ hge ↦ PaperLib.Metric.rpow_neg_le_rpow_neg_of_le hs (by positivity) hge,
    PaperLib.Metric.rpow_neg_lt_rpow_neg_of_lt hs (by positivity) (by linarith)⟩

/-! ### Lemma 5 and Remark 8:
Counterexample to factor `6` and universal repaired bound with factor `24` -/

/-- Scaled hexagonal-lattice point `c * (m + n / 2, (√3 / 2) * n)` in `ℝ²`. -/
private noncomputable def hexPoint (c : ℝ) (z : ℤ × ℤ) : EuclideanPlane :=
  planePt (c * ((z.1 : ℝ) + (z.2 : ℝ) / 2)) (c * (Real.sqrt 3 / 2 * (z.2 : ℝ)))

/-- Loeschian quadratic form `m² + m n + n²` giving squared unit hexagonal-lattice norms. -/
private def hexNormSq (z : ℤ × ℤ) : ℕ :=
  (z.1 ^ 2 + z.1 * z.2 + z.2 ^ 2).natAbs

private theorem hexNormSq_cast (z : ℤ × ℤ) :
    (hexNormSq z : ℝ) = (z.1 : ℝ) ^ 2 + (z.1 : ℝ) * (z.2 : ℝ) + (z.2 : ℝ) ^ 2 := by
  have hnn : 0 ≤ z.1 ^ 2 + z.1 * z.2 + z.2 ^ 2 := by
    have h4 : 0 ≤ (2 * z.1 + z.2) ^ 2 + 3 * z.2 ^ 2 := by positivity
    linarith
  have habs : (hexNormSq z : ℤ) = z.1 ^ 2 + z.1 * z.2 + z.2 ^ 2 :=
    Int.natAbs_of_nonneg hnn
  have hreal := congrArg (Int.cast (R := ℝ)) habs
  simpa only [Int.cast_natCast, Int.cast_add, Int.cast_mul, Int.cast_pow] using hreal

private theorem one_le_hexNormSq_of_ne_zero {z : ℤ × ℤ} (hz : z ≠ (0, 0)) :
    1 ≤ hexNormSq z := by
  have hpos : 0 < z.1 ^ 2 + z.1 * z.2 + z.2 ^ 2 := by
    by_cases h2 : z.2 = 0
    · have h1 : z.1 ≠ 0 := fun h1 ↦ hz (Prod.ext h1 h2)
      rw [h2, mul_zero, zero_pow two_ne_zero, add_zero, add_zero]
      exact sq_pos_of_ne_zero h1
    · have hsq1 : 0 ≤ (2 * z.1 + z.2) ^ 2 := sq_nonneg _
      have hsq2 : 0 < z.2 ^ 2 := sq_pos_of_ne_zero h2
      linarith
  unfold hexNormSq
  omega

private theorem dist_hexPoint {c : ℝ} (hc : 0 < c) (z w : ℤ × ℤ) :
    dist (hexPoint c z) (hexPoint c w) = c * Real.sqrt (hexNormSq (z.1 - w.1, z.2 - w.2) : ℝ) := by
  have hsq : dist (hexPoint c z) (hexPoint c w) ^ 2 =
      (c * Real.sqrt (hexNormSq (z.1 - w.1, z.2 - w.2) : ℝ)) ^ 2 := by
    rw [hexPoint, hexPoint, dist_sq_planePt, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
      hexNormSq_cast]
    simp only [Int.cast_sub]
    have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    linear_combination c ^ 2 * (z.2 - w.2 : ℝ) ^ 2 / 4 * hs3
  exact (sq_eq_sq₀ dist_nonneg (by positivity)).mp hsq

private theorem hexPoint_injective {c : ℝ} (hc : 0 < c) : Function.Injective (hexPoint c) := by
  intro z w h
  by_contra hne
  have hdiff : (z.1 - w.1, z.2 - w.2) ≠ (0, 0) := by
    intro h0
    apply hne
    have h1 := (Prod.mk.inj h0).1
    have h2 := (Prod.mk.inj h0).2
    exact Prod.ext (sub_eq_zero.mp h1) (sub_eq_zero.mp h2)
  have h1 : (1 : ℝ) ≤ (hexNormSq (z.1 - w.1, z.2 - w.2) : ℝ) :=
    by exact_mod_cast one_le_hexNormSq_of_ne_zero hdiff
  have hd : c ≤ dist (hexPoint c z) (hexPoint c w) := by
    rw [dist_hexPoint hc]
    calc
      c = c * Real.sqrt 1 := by rw [Real.sqrt_one, mul_one]
      _ ≤ c * Real.sqrt (hexNormSq (z.1 - w.1, z.2 - w.2) : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h1) hc.le
  rw [h, dist_self] at hd
  linarith

/-- Rational lower-bound table for `d ^ (-3 / 2)` on Loeschian integers `1 ≤ d ≤ 49`, satisfying
`hexInvSqrtCubeLB d ^ 2 * d ^ 3 ≤ 1`. -/
private def hexInvSqrtCubeLB : ℕ → ℚ
  | 1 => 9999 / 10000
  | 3 => 1923 / 10000
  | 4 => 1249 / 10000
  | 7 => 269 / 5000
  | 9 => 369 / 10000
  | 12 => 239 / 10000
  | 13 => 53 / 2500
  | 16 => 31 / 2000
  | 19 => 119 / 10000
  | 21 => 51 / 5000
  | 25 => 79 / 10000
  | 27 => 7 / 1000
  | 28 => 33 / 5000
  | 31 => 7 / 1250
  | 36 => 9 / 2000
  | 37 => 43 / 10000
  | 39 => 1 / 250
  | 43 => 17 / 5000
  | 48 => 29 / 10000
  | 49 => 7 / 2500
  | _ => 0

private theorem hexInvSqrtCubeLB_valid (d : ℕ) :
    0 ≤ hexInvSqrtCubeLB d ∧ (hexInvSqrtCubeLB d) ^ 2 * (d : ℚ) ^ 3 ≤ 1 := by
  match d with
  | 1 | 3 | 4 | 7 | 9 | 12 | 13 | 16 | 19 | 21 | 25 | 27 | 28 | 31 | 36 | 37 | 39 | 43 | 48
  | 49 => unfold hexInvSqrtCubeLB; norm_num
  | 0 | 2 | 5 | 6 | 8 | 10 | 11 | 14 | 15 | 17 | 18 | 20 | 22 | 23 | 24 | 26 | 29 | 30 | 32
  | 33 | 34 | 35 | 38 | 40 | 41 | 42 | 44 | 45 | 46 | 47 | _ + 50 =>
      unfold hexInvSqrtCubeLB; norm_num

private theorem hexInvSqrtCubeLB_le_rpow {d : ℕ} (hd : 1 ≤ d) :
    (hexInvSqrtCubeLB d : ℝ) ≤ (Real.sqrt (d : ℝ)) ^ (-(3 : ℝ)) := by
  obtain ⟨hnn, hsq⟩ := hexInvSqrtCubeLB_valid d
  have hnn_r : (0 : ℝ) ≤ (hexInvSqrtCubeLB d : ℝ) := by exact_mod_cast hnn
  have hsq_r : (hexInvSqrtCubeLB d : ℝ) ^ 2 * (d : ℝ) ^ 3 ≤ 1 := by exact_mod_cast hsq
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hsd_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  rw [Real.rpow_neg hsd_pos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    ← one_div, le_div_iff₀ (pow_pos hsd_pos 3)]
  have hsq_prod : ((hexInvSqrtCubeLB d : ℝ) * Real.sqrt (d : ℝ) ^ 3) ^ 2 ≤ 1 ^ 2 := by
    have hpow6 : (Real.sqrt (d : ℝ) ^ 3) ^ 2 = (d : ℝ) ^ 3 := by
      calc
        (Real.sqrt (d : ℝ) ^ 3) ^ 2 = (Real.sqrt (d : ℝ) ^ 2) ^ 3 := by ring
        _ = (d : ℝ) ^ 3 := by rw [Real.sq_sqrt hd_pos.le]
    rw [mul_pow, hpow6, one_pow]
    exact hsq_r
  exact le_of_sq_le_sq hsq_prod zero_le_one

/-- Nonzero hexagonal lattice indices `(m, n)` with `m² + m n + n² ≤ 49` (`174` points). -/
private def hexPatchIndices : Finset (ℤ × ℤ) :=
  ((Finset.Icc (-7 : ℤ) 7 ×ˢ Finset.Icc (-7 : ℤ) 7).erase (0, 0)).filter
    fun z ↦ hexNormSq z ≤ 49

/-- Weight of a single radius-squared shell in `hexPatchIndices`. -/
private def hexShellCount (d : ℕ) : ℕ :=
  match d with
  | 1 | 3 | 4 | 9 | 12 | 16 | 25 | 27 | 36 => 6
  | 7 | 13 | 19 | 21 | 28 | 31 | 37 | 39 | 43 => 12
  | 48 => 2
  | 49 => 10
  | _ => 0

private theorem card_filter_hexPatchIndices (d : ℕ) (hd : d ∈ Finset.Icc 1 49) :
    ({z ∈ hexPatchIndices | hexNormSq z = d} : Finset (ℤ × ℤ)).card = hexShellCount d := by
  revert d
  decide

private theorem sum_hexInvSqrtCubeLB_hexPatchIndices :
    (∑ z ∈ hexPatchIndices, hexInvSqrtCubeLB (hexNormSq z)) = 49813 / 5000 := by
  have hmaps : ∀ z ∈ hexPatchIndices, hexNormSq z ∈ Finset.Icc 1 49 := fun z hz ↦ by
    obtain ⟨hze, hle⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_Icc.mpr ⟨one_le_hexNormSq_of_ne_zero (Finset.mem_erase.mp hze).1, hle⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps fun z ↦ hexInvSqrtCubeLB (hexNormSq z)]
  have hfib : ∀ d ∈ Finset.Icc 1 49,
      (∑ z ∈ ({z ∈ hexPatchIndices | hexNormSq z = d} : Finset _),
        hexInvSqrtCubeLB (hexNormSq z)) =
        (hexShellCount d : ℚ) * hexInvSqrtCubeLB d := by
    intro d hd
    have hc : (∑ z ∈ ({z ∈ hexPatchIndices | hexNormSq z = d} : Finset _),
        hexInvSqrtCubeLB (hexNormSq z)) =
        ∑ _z ∈ ({z ∈ hexPatchIndices | hexNormSq z = d} : Finset _), hexInvSqrtCubeLB d :=
      Finset.sum_congr rfl fun z hz ↦ by rw [(Finset.mem_filter.mp hz).2]
    rw [hc, Finset.sum_const, nsmul_eq_mul, card_filter_hexPatchIndices d hd]
  rw [Finset.sum_congr rfl hfib]
  norm_num [Finset.sum_Icc_succ_top, hexShellCount, hexInvSqrtCubeLB]

/-- **Counterexample to the `6 i` annulus packing step of Lemma 5**
(`Emmerich2026RieszEuclideanAndUltrametric.tex:979`; see `README.md` `## Formalization Notes`):
for every disc radius `r > 0`, there exist a finite configuration `S ⊆ ℝ²` of strictly
non-overlapping discs of radius `r` (even their closed discs `Metric.closedBall q r` are
pairwise disjoint) and a centre `p ∈ S` such that the first annulus
`A_1(p) = {x ∈ ℝ² | 2 r ≤ ‖x - p‖ < 4 r}` contains `12 > 6` centres of `S \ {p}`. -/
theorem not_annulus_card_le_six_mul {r : ℝ} (hr : 0 < r) :
    have : DecidablePred (· ∈ fowlerAnnulus (planePt 0 0) r 1) := Classical.decPred _
    ∃ S : Finset EuclideanPlane,
      planePt 0 0 ∈ S ∧
      IsNonOverlappingDiscConfig r S ∧
      ((S : Set EuclideanPlane).PairwiseDisjoint fun q ↦ Metric.closedBall q r) ∧
      ({q ∈ S.erase (planePt 0 0) | q ∈ fowlerAnnulus (planePt 0 0) r 1} :
        Finset EuclideanPlane).card = 12 := by
  classical
  set c : ℝ := (1001 / 1000 : ℝ) * (2 * r)
  have hc : 0 < c := by positivity
  have hc_gt : 2 * r < c := by dsimp only [c]; linarith
  set ringIdx : Finset (ℤ × ℤ) :=
    {(1, 0), (-1, 0), (0, 1), (0, -1), (1, -1), (-1, 1),
     (1, 1), (-1, -1), (2, -1), (-2, 1), (1, -2), (-1, 2)}
  have h0_notMem : (0, 0) ∉ ringIdx := by decide
  have hcard_idx : ringIdx.card = 12 := by decide
  have hnorm_idx : ∀ z ∈ ringIdx, hexNormSq z = 1 ∨ hexNormSq z = 3 := by decide
  let emb : (ℤ × ℤ) ↪ EuclideanPlane := ⟨hexPoint c, hexPoint_injective hc⟩
  set S : Finset EuclideanPlane := (insert (0, 0) ringIdx).map emb
  have hp0 : emb (0, 0) = planePt 0 0 := by
    change hexPoint c (0, 0) = planePt 0 0
    simp only [hexPoint, Int.cast_zero, zero_div, add_zero, mul_zero]
  have hdist_gt : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2 * r < dist x y := by
    intro x hx y hy hxy
    obtain ⟨z, _, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hy
    have hzw : (z.1 - w.1, z.2 - w.2) ≠ (0, 0) := fun h ↦
      hxy (congrArg emb (Prod.ext (sub_eq_zero.mp (Prod.mk.inj h).1)
        (sub_eq_zero.mp (Prod.mk.inj h).2)))
    have h1 : (1 : ℝ) ≤ (hexNormSq (z.1 - w.1, z.2 - w.2) : ℝ) :=
      by exact_mod_cast one_le_hexNormSq_of_ne_zero hzw
    calc
      2 * r < c * Real.sqrt 1 := by rw [Real.sqrt_one, mul_one]; exact hc_gt
      _ ≤ c * Real.sqrt (hexNormSq (z.1 - w.1, z.2 - w.2) : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h1) hc.le
      _ = dist (emb z) (emb w) := (dist_hexPoint hc z w).symm
  refine ⟨S, hp0 ▸ Finset.mem_map_of_mem emb (Finset.mem_insert_self _ _),
    (isNonOverlappingDiscConfig_iff hr S).mpr fun x hx y hy hxy ↦ (hdist_gt x hx y hy hxy).le,
    fun x hx y hy hxy ↦ Set.disjoint_left.mpr fun u hux huy ↦ ?_,
    ?_⟩
  · rw [Metric.mem_closedBall] at hux huy
    have htri : dist x y ≤ dist x u + dist u y := dist_triangle x u y
    rw [dist_comm u x] at hux
    linarith [hdist_gt x hx y hy hxy]
  · have herase : S.erase (planePt 0 0) = ringIdx.map emb := by
      dsimp only [S]
      rw [← hp0, Finset.map_insert, Finset.erase_insert]
      refine fun h ↦ h0_notMem ?_
      obtain ⟨z, hz, heq⟩ := Finset.mem_map.mp h
      exact emb.injective heq ▸ hz
    have hfilt : ({q ∈ S.erase (planePt 0 0) | q ∈ fowlerAnnulus (planePt 0 0) r 1} :
        Finset EuclideanPlane) = ringIdx.map emb := by
      rw [herase, Finset.filter_eq_self]
      intro q hq
      obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hq
      rw [← hp0, fowlerAnnulus, PaperLib.EuclideanGeometry.mem_separatedAnnulus_iff]
      change 2 * ((1 : ℕ) : ℝ) * r ≤ dist (hexPoint c z) (hexPoint c (0, 0)) ∧
        dist (hexPoint c z) (hexPoint c (0, 0)) < 2 * (((1 : ℕ) : ℝ) + 1) * r
      simp only [Nat.cast_one]
      rw [dist_hexPoint hc, sub_zero, sub_zero]
      rcases hnorm_idx z hz with h1 | h3
      · rw [h1, Nat.cast_one, Real.sqrt_one, mul_one]
        dsimp only [c]
        constructor <;> linarith
      · rw [h3, Nat.cast_ofNat]
        have hs3_lo : (1 : ℝ) ≤ Real.sqrt 3 := by
          rw [← Real.sqrt_one]
          exact Real.sqrt_le_sqrt (by norm_num)
        have hs3_hi : Real.sqrt 3 < 9 / 5 := by
          rw [Real.sqrt_lt' (by norm_num)]
          norm_num
        dsimp only [c]
        constructor <;> nlinarith
    rw [hfilt, Finset.card_map, hcard_idx]

/-- **Counterexample to the literal constant `6` in Lemma 5
and Remark 8 (`\label{rem:basel-app}`, `s = 3`)**
(`Emmerich2026RieszEuclideanAndUltrametric.tex:965-976, 998-1011`; see `README.md`
`## Formalization Notes`): for every disc radius `r > 0`, there exist a finite configuration
`S ⊆ ℝ²` of strictly non-overlapping equal-radius discs of radius `r` (with pairwise disjoint
closed discs `Metric.closedBall q r`) and a selected centre `p ∈ S` such that at `s = 3 > 2`,
`∑_{q ∈ S \ {p}} ‖p - q‖ ^ (-3) > 6 * (2 r) ^ (-3) * ∑_{i ≥ 1} i ^ (-2)
= 6 * (2 r) ^ (-3) * Re ζ(2) = 6 * (2 r) ^ (-3) * (π² / 6)`. -/
theorem not_pointwise_far_field_budget_six {r : ℝ} (hr : 0 < r) :
    ∃ (S : Finset EuclideanPlane) (p : EuclideanPlane),
      p ∈ S ∧
      IsNonOverlappingDiscConfig r S ∧
      ((S : Set EuclideanPlane).PairwiseDisjoint fun q ↦ Metric.closedBall q r) ∧
      6 * (2 * r) ^ (-(3 : ℝ)) * (Real.pi ^ 2 / 6) <
        ∑ q ∈ S.erase p, dist p q ^ (-(3 : ℝ)) ∧
      6 * (2 * r) ^ (-(3 : ℝ)) * (∑' n : ℕ, ((n : ℝ) + 1) ^ ((1 : ℝ) - 3)) <
        ∑ q ∈ S.erase p, dist p q ^ (-(3 : ℝ)) ∧
      6 * (2 * r) ^ (-(3 : ℝ)) * (riemannZeta (((3 : ℝ) - 1 : ℝ) : ℂ)).re <
        ∑ q ∈ S.erase p, dist p q ^ (-(3 : ℝ)) := by
  classical
  set c : ℝ := (1001 / 1000 : ℝ) * (2 * r)
  have hc : 0 < c := by positivity
  have hc_gt : 2 * r < c := by dsimp only [c]; linarith
  let emb : (ℤ × ℤ) ↪ EuclideanPlane := ⟨hexPoint c, hexPoint_injective hc⟩
  have h0_not : (0, 0) ∉ hexPatchIndices := by
    simp only [hexPatchIndices, Finset.mem_filter, Finset.mem_erase, ne_eq, not_true_eq_false,
      false_and, not_false_eq_true]
  set S : Finset EuclideanPlane := (insert (0, 0) hexPatchIndices).map emb
  set p : EuclideanPlane := emb (0, 0)
  have hpS : p ∈ S := Finset.mem_map_of_mem emb (Finset.mem_insert_self _ _)
  have hdist_gt : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2 * r < dist x y := by
    intro x hx y hy hxy
    obtain ⟨z, _, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hy
    have hzw : (z.1 - w.1, z.2 - w.2) ≠ (0, 0) := fun h ↦
      hxy (congrArg emb (Prod.ext (sub_eq_zero.mp (Prod.mk.inj h).1)
        (sub_eq_zero.mp (Prod.mk.inj h).2)))
    have h1 : (1 : ℝ) ≤ (hexNormSq (z.1 - w.1, z.2 - w.2) : ℝ) :=
      by exact_mod_cast one_le_hexNormSq_of_ne_zero hzw
    calc
      2 * r < c * Real.sqrt 1 := by rw [Real.sqrt_one, mul_one]; exact hc_gt
      _ ≤ c * Real.sqrt (hexNormSq (z.1 - w.1, z.2 - w.2) : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h1) hc.le
      _ = dist (emb z) (emb w) := (dist_hexPoint hc z w).symm
  have herase : S.erase p = hexPatchIndices.map emb := by
    dsimp only [S, p]
    rw [Finset.map_insert, Finset.erase_insert]
    intro hmem
    obtain ⟨z, hz, heq⟩ := Finset.mem_map.mp hmem
    exact h0_not (emb.injective heq ▸ hz)
  have hsum_lb : (2 * r) ^ (-(3 : ℝ)) * ((1001 / 1000 : ℝ) ^ (-(3 : ℝ)) * (49813 / 5000 : ℝ)) ≤
      ∑ q ∈ S.erase p, dist p q ^ (-(3 : ℝ)) := by
    rw [herase, Finset.sum_map]
    have hterm : ∀ z ∈ hexPatchIndices,
        c ^ (-(3 : ℝ)) * (hexInvSqrtCubeLB (hexNormSq z) : ℝ) ≤
          dist p (emb z) ^ (-(3 : ℝ)) := by
      intro z hz
      have hz0 : z ≠ (0, 0) := (Finset.mem_erase.mp (Finset.mem_filter.mp hz).1).1
      have hd1 : 1 ≤ hexNormSq z := one_le_hexNormSq_of_ne_zero hz0
      rw [dist_comm p (emb z)]
      change _ ≤ dist (hexPoint c z) (hexPoint c (0, 0)) ^ (-(3 : ℝ))
      rw [dist_hexPoint hc, sub_zero, sub_zero,
        Real.mul_rpow hc.le (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hexInvSqrtCubeLB_le_rpow hd1) (by positivity)
    have hsum_rat : (∑ z ∈ hexPatchIndices, (hexInvSqrtCubeLB (hexNormSq z) : ℝ)) =
        (49813 / 5000 : ℝ) := by
      rw [← Rat.cast_sum, sum_hexInvSqrtCubeLB_hexPatchIndices]
      norm_num
    have hc_pow : c ^ (-(3 : ℝ)) = (1001 / 1000 : ℝ) ^ (-(3 : ℝ)) * (2 * r) ^ (-(3 : ℝ)) :=
      Real.mul_rpow (by norm_num) (by positivity)
    calc
      (2 * r) ^ (-(3 : ℝ)) * ((1001 / 1000 : ℝ) ^ (-(3 : ℝ)) * (49813 / 5000 : ℝ))
          = c ^ (-(3 : ℝ)) * ∑ z ∈ hexPatchIndices, (hexInvSqrtCubeLB (hexNormSq z) : ℝ) := by
            rw [hc_pow, hsum_rat]; ring
      _ = ∑ z ∈ hexPatchIndices, c ^ (-(3 : ℝ)) * (hexInvSqrtCubeLB (hexNormSq z) : ℝ) :=
            Finset.mul_sum _ _ _
      _ ≤ ∑ z ∈ hexPatchIndices, dist p (emb z) ^ (-(3 : ℝ)) := Finset.sum_le_sum hterm
  have hpi_lt : 6 * (2 * r) ^ (-(3 : ℝ)) * (Real.pi ^ 2 / 6) <
      ∑ q ∈ S.erase p, dist p q ^ (-(3 : ℝ)) := by
    have hpi : Real.pi ^ 2 < (315 / 100 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ (by linarith [Real.pi_lt_d2]) Real.pi_pos.le two_ne_zero
    have hrat : (315 / 100 : ℝ) ^ 2 <
        (1001 / 1000 : ℝ) ^ (-(3 : ℝ)) * (49813 / 5000 : ℝ) := by
      rw [Real.rpow_neg (by norm_num), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
      norm_num
    have h2r_pos : 0 < (2 * r) ^ (-(3 : ℝ)) := Real.rpow_pos_of_pos (by positivity) _
    have h1 : 6 * (2 * r) ^ (-(3 : ℝ)) * (Real.pi ^ 2 / 6) =
        (2 * r) ^ (-(3 : ℝ)) * Real.pi ^ 2 := by ring
    rw [h1]
    exact (mul_lt_mul_of_pos_left (hpi.trans hrat) h2r_pos).trans_le hsum_lb
  have htsum_eq : (∑' n : ℕ, ((n : ℝ) + 1) ^ ((1 : ℝ) - 3)) = Real.pi ^ 2 / 6 := by
    simpa only [show (1 : ℝ) - 3 = -(2 : ℝ) by norm_num] using
      PaperLib.EuclideanGeometry.tsum_nat_add_one_rpow_neg_two
  have hzeta_eq : (riemannZeta (((3 : ℝ) - 1 : ℝ) : ℂ)).re = Real.pi ^ 2 / 6 := by
    rw [← PaperLib.EuclideanGeometry.tsum_nat_add_one_rpow_eq_re_riemannZeta (by norm_num)]
    simpa only [show -((3 : ℝ) - 1) = -(2 : ℝ) by norm_num] using
      PaperLib.EuclideanGeometry.tsum_nat_add_one_rpow_neg_two
  refine ⟨S, p, hpS,
    (isNonOverlappingDiscConfig_iff hr S).mpr fun x hx y hy hxy ↦ (hdist_gt x hx y hy hxy).le,
    fun x hx y hy hxy ↦ Set.disjoint_left.mpr fun u hux huy ↦ ?_,
    hpi_lt, htsum_eq ▸ hpi_lt, hzeta_eq ▸ hpi_lt⟩
  rw [Metric.mem_closedBall] at hux huy
  have htri : dist x y ≤ dist x u + dist u y := dist_triangle x u y
  rw [dist_comm u x] at hux
  linarith [hdist_gt x hx y hy hxy]

/-- **Lemma 5 (`\label{lem:pointwise-budget-app}`, Pointwise far-field budget — repaired constant)**
(`Emmerich2026RieszEuclideanAndUltrametric.tex:965-976`; see `README.md`
`## Formalization Notes`): for every fixed `s > 2`, disc radius `r > 0`, finite configuration
`S ⊆ ℝ²` of pairwise non-overlapping radius-`r` discs, and selected centre `p ∈ S`,
`∑_{q ∈ S \ {p}} ‖p - q‖ ^ (-s) ≤ 24 (2 r) ^ (-s) ∑_{i ≥ 1} i ^ (1 - s)
= 24 (2 r) ^ (-s) Re ζ(s - 1)`. -/
theorem pointwise_far_field_budget {s r : ℝ} (hs : 2 < s) (hr : 0 < r)
    {S : Finset EuclideanPlane} (hS : IsNonOverlappingDiscConfig r S)
    {p : EuclideanPlane} (hp : p ∈ S) :
    ∑ q ∈ S.erase p, dist p q ^ (-s) ≤
        24 * (2 * r) ^ (-s) * (∑' i : ℕ, ((i : ℝ) + 1) ^ (1 - s)) ∧
      24 * (2 * r) ^ (-s) * (∑' i : ℕ, ((i : ℝ) + 1) ^ (1 - s)) =
        24 * (2 * r) ^ (-s) * (riemannZeta ((s - 1 : ℝ) : ℂ)).re := by
  have hsep := (isNonOverlappingDiscConfig_iff hr S).mp hS
  refine ⟨PaperLib.EuclideanGeometry.sum_dist_rpow_neg_le_mul_tsum hr hs hsep hp, ?_⟩
  congr 1
  have hexp : (1 : ℝ) - s = -(s - 1) := by ring
  simp_rw [hexp]
  exact PaperLib.EuclideanGeometry.tsum_nat_add_one_rpow_eq_re_riemannZeta (by linarith)

/-- **Remark 8 (`\label{rem:basel-app}`, Basel problem special case `s = 3` — repaired constant)**
(`Emmerich2026RieszEuclideanAndUltrametric.tex:998-1011`): for `s = 3` and `r > 0`, every
selected centre `p ∈ S` in a non-overlapping radius-`r` disc configuration satisfies
`∑_{q ∈ S \ {p}} ‖p - q‖ ^ (-3) ≤ 24 (2 r) ^ (-3) ζ(2) = 24 (2 r) ^ (-3) (π² / 6)`. -/
theorem basel_pointwise_budget {r : ℝ} (hr : 0 < r) {S : Finset EuclideanPlane}
    (hS : IsNonOverlappingDiscConfig r S) {p : EuclideanPlane} (hp : p ∈ S) :
    ∑ q ∈ S.erase p, dist p q ^ (-(3 : ℝ)) ≤
      24 * (2 * r) ^ (-(3 : ℝ)) * (Real.pi ^ 2 / 6) := by
  obtain ⟨hle, _⟩ := pointwise_far_field_budget (by norm_num : (2 : ℝ) < 3) hr hS hp
  have hts : (∑' i : ℕ, ((i : ℝ) + 1) ^ ((1 : ℝ) - 3)) = Real.pi ^ 2 / 6 := by
    simpa only [show (1 : ℝ) - 3 = -(2 : ℝ) by norm_num] using
      PaperLib.EuclideanGeometry.tsum_nat_add_one_rpow_neg_two
  rwa [hts] at hle

/-! ### Corollary 2 and Proposition 2 -/

/-- **Corollary 2 (`\label{cor:linear-budget-app}`, Linear admissible-energy budget)**
(`Emmerich2026RieszEuclideanAndUltrametric.tex:1015-1021`): for every fixed `s > 2` and disc
radius `r > 0`, there exists a constant `C_s > 0` such that every admissible non-overlapping
`k`-point selection `S ⊆ ℝ²` satisfies `E_s(S) ≤ C_s * k`. -/
theorem linear_admissible_energy_budget {s r : ℝ} (hs : 2 < s) (hr : 0 < r) :
    ∃ C_s : ℝ, 0 < C_s ∧
      ∀ (k : ℕ) (S : Finset EuclideanPlane),
        IsNonOverlappingDiscConfig r S → S.card = k → rieszEnergy s S ≤ C_s * (k : ℝ) :=
  ⟨12 * (2 * r) ^ (-s) * (riemannZeta ((s - 1 : ℝ) : ℂ)).re,
    PaperLib.EuclideanGeometry.linear_rieszEnergy_const_pos hr hs,
    fun _ S hS hcard ↦ hcard ▸
      PaperLib.EuclideanGeometry.rieszEnergy_le_mul_card_of_pairwise_le_dist hr hs
        ((isNonOverlappingDiscConfig_iff hr S).mp hS)⟩

/-- **Proposition 2 (`\label{prop:fowler-obstruction-app}`, Interpretation of the obstruction)**
(`Emmerich2026RieszEuclideanAndUltrametric.tex:1058-1065`): for every fixed `s > 2` and `r > 0`,
there exists a linear admissible-energy constant `C_s > 0` such that:
1. every non-overlapping `k`-point selection `S ⊆ ℝ²` satisfies `E_s(S) ≤ C_s * k` (linear, not
   quadratic, growth in `k`);
2. every selection `S' ⊆ ℝ²` containing a distinct forced-overlap pair at distance at most
   `(3 / 2) r` satisfies `((3 / 2) r) ^ (-s) ≤ E_s(S')`;
3. because `C_s * k` grows linearly with `k`, the single-overlap lower bound `((3 / 2) r) ^ (-s)`
   fails to dominate `C_s * k` for all sufficiently large `k` (indeed, there exist concrete
   non-overlapping `k`-point configurations `S ⊆ ℝ²` whose actual energy `E_s(S)` strictly exceeds
   `((3 / 2) r) ^ (-s)` for all sufficiently large `k`). -/
theorem fowler_fixed_s_obstruction {s r : ℝ} (hs : 2 < s) (hr : 0 < r) :
    ∃ C_s : ℝ, 0 < C_s ∧
      (∀ (k : ℕ) (S : Finset EuclideanPlane),
        IsNonOverlappingDiscConfig r S → S.card = k → rieszEnergy s S ≤ C_s * (k : ℝ)) ∧
      (∀ S' : Finset EuclideanPlane,
        (∃ p ∈ S', ∃ q ∈ S', p ≠ q ∧ dist p q ≤ (3 / 2 : ℝ) * r) →
        ((3 / 2 : ℝ) * r) ^ (-s) ≤ rieszEnergy s S') ∧
      (∃ k₀ : ℕ, ∀ k ≥ k₀,
        ((3 / 2 : ℝ) * r) ^ (-s) < C_s * (k : ℝ) ∧
          ∃ S : Finset EuclideanPlane,
            IsNonOverlappingDiscConfig r S ∧ S.card = k ∧
            ((3 / 2 : ℝ) * r) ^ (-s) < rieszEnergy s S) := by
  have hs_pos : 0 < s := by linarith
  obtain ⟨C_s, hC_pos, hlin⟩ := linear_admissible_energy_budget hs hr
  refine ⟨C_s, hC_pos, hlin, fun S' ⟨p, hp, q, hq, hpq, hle⟩ ↦
    PaperLib.Metric.rpow_le_rieszEnergy_of_dist_le hs_pos hp hq hpq (dist_pos.mpr hpq) hle, ?_⟩
  -- Collinear chain `q_j = (2 r j, 0)` for `j ∈ range k` is `2 r`-separated and has
  -- `k - 1` adjacent pairs of exact distance `2 r`, so `E_s(S_k) ≥ (k - 1) * (2 r) ^ (-s)`.
  set pen : ℝ := ((3 / 2 : ℝ) * r) ^ (-s)
  set stepE : ℝ := (2 * r) ^ (-s)
  have hstepE_pos : 0 < stepE := Real.rpow_pos_of_pos (by positivity) _
  set k₀ : ℕ := max (⌊pen / C_s⌋₊ + 1) (2 * (⌊pen / stepE⌋₊ + 2))
  refine ⟨k₀, fun k hk ↦ ⟨?_, ?_⟩⟩
  · have hk1 : ⌊pen / C_s⌋₊ + 1 ≤ k := (le_max_left _ _).trans hk
    have hlt : pen / C_s < (k : ℝ) :=
      (Nat.lt_floor_add_one (pen / C_s)).trans_le (by exact_mod_cast hk1)
    rw [div_lt_iff₀ hC_pos] at hlt
    linarith
  · let pt : ℕ ↪ EuclideanPlane :=
      ⟨fun j ↦ planePt (2 * r * (j : ℝ)) 0, fun i j (h : planePt _ _ = planePt _ _) ↦ by
        have hd := dist_sq_planePt (2 * r * (i : ℝ)) 0 (2 * r * (j : ℝ)) 0
        rw [h, dist_self] at hd
        have heq : 2 * r * (i : ℝ) = 2 * r * (j : ℝ) := by nlinarith
        exact Nat.cast_injective (mul_left_cancel₀ (by positivity : (2 * r) ≠ 0) heq)⟩
    have hdist_pt : ∀ i j : ℕ, dist (pt i) (pt j) = 2 * r * |(i : ℝ) - (j : ℝ)| := fun i j ↦ by
      have hsq := dist_sq_planePt (2 * r * (i : ℝ)) 0 (2 * r * (j : ℝ)) 0
      have hrhs : (2 * r * (i : ℝ) - 2 * r * (j : ℝ)) ^ 2 + (0 - 0) ^ 2 =
          (2 * r * |(i : ℝ) - (j : ℝ)|) ^ 2 := by
        rw [mul_pow, sq_abs]
        ring
      exact (sq_eq_sq₀ dist_nonneg (by positivity)).mp (hsq.trans hrhs)
    set S : Finset EuclideanPlane := (Finset.range k).map pt
    have hsep : IsNonOverlappingDiscConfig r S := by
      refine (isNonOverlappingDiscConfig_iff hr S).mpr fun x hx y hy hxy ↦ ?_
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hy
      have hij : i ≠ j := fun h ↦ hxy (by rw [h])
      have habs : (1 : ℝ) ≤ |(i : ℝ) - (j : ℝ)| := by
        rcases lt_or_gt_of_ne hij with h | h
        · have h1 : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast h
          rw [abs_of_nonpos (by linarith)]
          linarith
        · have h1 : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast h
          rw [abs_of_nonneg (by linarith)]
          linarith
      rw [hdist_pt]
      nlinarith
    -- Disjoint consecutive pairs `{pt (2 m), pt (2 m + 1)}` for `m < k / 2` each contribute
    -- `(2 r) ^ (-s)` to `E_s(S)`.
    have hpair_lb : ∀ m : ℕ, ((m : ℝ) * stepE) ≤ rieszEnergy s ((Finset.range (2 * m)).map pt) := by
      intro m
      induction m with
      | zero => simp only [Nat.cast_zero, zero_mul, Nat.mul_zero, Finset.range_zero,
          Finset.map_empty, PaperLib.Metric.rieszEnergy_empty, le_refl]
      | succ m ih =>
          set A := (Finset.range (2 * m)).map pt
          set B : Finset EuclideanPlane := {pt (2 * m), pt (2 * m + 1)}
          have hdisj : Disjoint A B := by
            refine Finset.disjoint_left.mpr fun x hxA hxB ↦ ?_
            obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hxA
            have hi' := Finset.mem_range.mp hi
            simp only [B, Finset.mem_insert, Finset.mem_singleton, EmbeddingLike.apply_eq_iff_eq]
              at hxB
            omega
          have hsub : A ∪ B ⊆ (Finset.range (2 * (m + 1))).map pt := by
            intro x hx
            rcases Finset.mem_union.mp hx with hxA | hxB
            · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hxA
              exact Finset.mem_map_of_mem pt
                (Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega))
            · simp only [B, Finset.mem_insert, Finset.mem_singleton] at hxB
              rcases hxB with rfl | rfl <;>
                exact Finset.mem_map_of_mem pt (Finset.mem_range.mpr (by omega))
          have hEB : rieszEnergy s B = stepE := by
            refine (PaperLib.Metric.rieszEnergy_pair s
              (pt.injective.ne (show 2 * m ≠ 2 * m + 1 by omega))).trans ?_
            rw [hdist_pt]
            have habs : |(2 * m : ℕ) - ((2 * m + 1 : ℕ) : ℝ)| = 1 := by
              push_cast
              rw [show (2 * (m : ℝ)) - (2 * (m : ℝ) + 1) = -1 by ring, abs_neg, abs_one]
            rw [habs, mul_one]
          calc
            ((m + 1 : ℕ) : ℝ) * stepE = (m : ℝ) * stepE + stepE := by push_cast; ring
            _ ≤ rieszEnergy s A + rieszEnergy s B +
                  PaperLib.Metric.crossRieszEnergy s A B := by
                have hcr := PaperLib.Metric.crossRieszEnergy_nonneg s A B
                linarith [hEB]
            _ = rieszEnergy s (A ∪ B) := (PaperLib.Metric.rieszEnergy_disjoint_union s hdisj).symm
            _ ≤ rieszEnergy s ((Finset.range (2 * (m + 1))).map pt) :=
                PaperLib.Metric.rieszEnergy_mono s hsub
    set m : ℕ := ⌊pen / stepE⌋₊ + 1
    have h2m : 2 * m ≤ k := by
      have hk2 : 2 * (⌊pen / stepE⌋₊ + 2) ≤ k := (le_max_right _ _).trans hk
      omega
    have hm_gt : pen < (m : ℝ) * stepE := by
      rw [← div_lt_iff₀ hstepE_pos]
      simpa only [m, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (pen / stepE)
    have hsubS : (Finset.range (2 * m)).map pt ⊆ S :=
      Finset.map_subset_map.mpr (Finset.range_mono h2m)
    exact ⟨S, hsep, Finset.card_map pt |>.trans (Finset.card_range k),
      hm_gt.trans_le ((hpair_lb m).trans (PaperLib.Metric.rieszEnergy_mono s hsubS))⟩

end Papers.arxiv_2605_04715
