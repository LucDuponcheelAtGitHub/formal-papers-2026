module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Benedek Kovács,
"A superlinear improvement on line-free sets in $\mathbb{F}_p^3$", arXiv:2605.23437 (v2),
https://arxiv.org/abs/2605.23437. Original paper copyright (c) 2026 Benedek Kovács, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2605_23437.Construction
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Prime.Infinite

/-!
# Superlinear Lower Bound for Line-Free Sets in $\mathbb{F}_p^3$ (`arXiv:2605.23437v2`)

Completes the line-freeness proof, real cardinality estimates, superlinear lower bound on
$r_p(\mathbb{F}_p^3)$, and complementary upper bound on $a_2(3, p)$ from Benedek Kovács,
*"A superlinear improvement on line-free sets in $\mathbb{F}_p^3$"* (`arXiv:2605.23437v2`),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2605_23437.isLineFree_initialLayer`,
  `Papers.arxiv_2605_23437.card_layerSet_tripleVaryDeletion_le`,
  `Papers.arxiv_2605_23437.isLineFree_improvedLineFreeSet`,
  `Papers.arxiv_2605_23437.isAPFree_improvedLineFreeSet`: within-layer line-freeness, per-layer
  deletion bound `(ℓ - 1)(s + 1)`, and line-freeness / `p`-AP-freeness of `improvedLineFreeSet p`
  for primes `17 ≤ p`.
- `Papers.arxiv_2605_23437.blockR_real_bounds`, `Papers.arxiv_2605_23437.blockS_real_bounds`,
  `Papers.arxiv_2605_23437.blockL_real_bounds`,
  `Papers.arxiv_2605_23437.card_improvedLineFreeSet_real_ge`,
  `Papers.arxiv_2605_23437.small_prime_hypercube_bound`: real parameter and cardinality bounds.
- `Papers.arxiv_2605_23437.maxAPFreeCard_three_ge`,
  `Papers.arxiv_2605_23437.maxLineFreeCard_three_zmod_ge`,
  `Papers.arxiv_2605_23437.maxAPFreeCard_three_ge_sub_one_pow`,
  `Papers.arxiv_2605_23437.maxAPFreeCard_three_asymptotic`: quantitative (`p ≥ 3`) and asymptotic
  (`p → ∞`) lower bounds on `r_p(\mathbb{F}_p^3)`.
- `Papers.arxiv_2605_23437.affineBlockingNumberPrimePow_two_three_le`,
  `Papers.arxiv_2605_23437.affineBlockingNumberPrimePow_two_three_asymptotic`,
  `Papers.arxiv_2605_23437.affineBlockingNumberPrimePow_two_three_asymptotic_primeSubtype`:
  quantitative and asymptotic upper bounds on `a_2(3, p)`, plus `p = 17` witnesses
  `isLineFree_improvedLineFreeSet_seventeen` and `maxAPFreeCard_three_seventeen_ge`.

## Source correspondence

- `main.tex` (`arXiv:2605.23437v2`):
  - Theorem 1.3 (`\label{thm:mainthm}`, lines 83–85) and Corollary 1.5 (lines 92–94).
  - Section 2 proof: small-prime hypercube check (line 127), five-case line-freeness analysis
    (lines 154–176), Figure 1 (`\label{fig:finalset}`, lines 179–185), and real parameter /
    cardinality inequalities (lines 204–220).

## Formalization Notes

None.
-/

public section

open scoped Affine Asymptotics

namespace Papers.arxiv_2605_23437

open PaperLib.AffineBlocking

/-! ### 1. Line-freeness of `improvedLineFreeSet p` (`17 ≤ p`) -/

section LineFreeness

private theorem natCast_pred_eq_neg_one {p : ℕ} (hp : 1 ≤ p) :
    ((p - 1 : ℕ) : ZMod p) = -1 := by
  rw [eq_neg_iff_add_eq_zero]
  calc
    ((p - 1 : ℕ) : ZMod p) + 1 = ((p - 1 + 1 : ℕ) : ZMod p) := by push_cast; ring
    _ = (p : ZMod p) := by rw [Nat.sub_add_cancel hp]
    _ = 0 := ZMod.natCast_self p

private noncomputable def lineLayerPt {p : ℕ} [Fact p.Prime] (a v : Fin 3 → ZMod p)
    (i : ZMod p) : Fin 3 → ZMod p :=
  a + ((i - a 0) / v 0) • v

private theorem lineLayerPt_mem {p : ℕ} [Fact p.Prime] (a v : Fin 3 → ZMod p) (i : ZMod p) :
    lineLayerPt a v i ∈ affineLineParam (ZMod p) a v :=
  add_smul_mem_affineLineParam a v _

private theorem lineLayerPt_zero {p : ℕ} [Fact p.Prime] (a : Fin 3 → ZMod p)
    {v : Fin 3 → ZMod p} (hv0 : v 0 ≠ 0) (i : ZMod p) :
    lineLayerPt a v i 0 = i := by
  simp [lineLayerPt, div_mul_cancel₀ _ hv0]

private theorem lineLayerPt_coord_sub {p : ℕ} [Fact p.Prime] (a v : Fin 3 → ZMod p)
    (i i' : ZMod p) (m : Fin 3) :
    lineLayerPt a v i m - lineLayerPt a v i' m = ((i - i') / v 0) * v m := by
  simp only [lineLayerPt, Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]; ring

private theorem lineLayerPt_hit {p : ℕ} [Fact p.Prime] {a v : Fin 3 → ZMod p} (hv0 : v 0 ≠ 0)
    {m : Fin 3} (hvm : v m ≠ 0) (i₀ target : ZMod p) (hne : lineLayerPt a v i₀ m ≠ target) :
    ∃ i : ZMod p, i ≠ i₀ ∧ lineLayerPt a v i m = target := by
  let δ : ZMod p := (target - lineLayerPt a v i₀ m) * v 0 / v m
  have hδ : δ ≠ 0 := div_ne_zero (mul_ne_zero (sub_ne_zero.mpr hne.symm) hv0) hvm
  refine ⟨i₀ + δ, fun heq ↦ hδ (by linear_combination heq), ?_⟩
  have hsub := lineLayerPt_coord_sub a v (i₀ + δ) i₀ m
  have hcalc : ((i₀ + δ - i₀) / v 0) * v m = target - lineLayerPt a v i₀ m := by
    rw [add_sub_cancel_left]; dsimp only [δ]; field_simp
  calc
    lineLayerPt a v (i₀ + δ) m =
        (lineLayerPt a v (i₀ + δ) m - lineLayerPt a v i₀ m) + lineLayerPt a v i₀ m :=
      (sub_add_cancel _ _).symm
    _ = (target - lineLayerPt a v i₀ m) + lineLayerPt a v i₀ m := by rw [hsub, hcalc]
    _ = target := sub_add_cancel _ _

private theorem val_le_sub_two_of_ne_pred {p : ℕ} [NeZero p] (hp : 2 ≤ p) {i : ZMod p}
    (hi : i ≠ ((p - 1 : ℕ) : ZMod p)) : i.val ≤ p - 2 := by
  have hlt : i.val < p := i.val_lt
  have hne : i.val ≠ p - 1 := fun hv ↦ hi (by rw [← ZMod.natCast_zmod_val i, hv])
  omega

/-- For every prime `p ≥ 17` and every `i : ZMod p`, the `i`-th initial layer `initialLayer p i`
is line-free in `Fin 2 → ZMod p`. -/
theorem isLineFree_initialLayer {p : ℕ} [Fact p.Prime] (hp : 17 ≤ p) (i : ZMod p) :
    IsLineFree (ZMod p) (initialLayer p i : Set (Fin 2 → ZMod p)) := by
  by_cases h0 : i.val ≤ p - blockL p - 2
  · rw [initialLayer_of_le h0]; exact isLineFree_standardSquare p
  · by_cases h1 : i.val ≤ p - 2
    · rw [initialLayer_of_middle (by omega) (by omega) h1]
      have hcoe :
          ((Finset.univ \ specialBlockingLayer p i.val : Finset (Fin 2 → ZMod p)) :
            Set (Fin 2 → ZMod p)) =
            (specialBlockingLayer p i.val : Set (Fin 2 → ZMod p))ᶜ := by ext x; simp
      rw [hcoe, ← isBlockingSet_one_fin_two_iff_isLineFree_compl]
      exact isBlockingSet_specialBlockingLayer hp h1
    · rw [initialLayer_of_gt (by omega)]
      refine (isLineFree_standardSquare p).anti (Finset.coe_subset.mpr ?_)
      intro x hx; rw [mem_planarProd_iff] at hx
      rw [mem_standardSquare_iff_zmodInterval (by omega)]
      have hlr := blockL_mul_blockR_pred_lt_pred hp; have hsr := blockS_mul_blockR_le p
      intro m; fin_cases m
      · exact zmodInterval_mono (le_refl 0) (by omega) hx.1
      · rcases mem_zmodStepSet_iff.mp hx.2 with ⟨c, hc, hcx⟩
        exact hcx ▸ natCast_mem_zmodInterval (Nat.zero_le _)
          ((Nat.mul_le_mul_right (blockR p) hc).trans hsr)

/-- For prime `p ≥ 17`, no affine line `affineLineParam (ZMod p) a v` with `v ≠ 0` and `v 0 = 0`
is contained in `initialSetFinset p`. -/
theorem not_subset_initialSetFinset_of_dir_zero_eq_zero {p : ℕ} [Fact p.Prime] (hp : 17 ≤ p)
    {a v : Fin 3 → ZMod p} (hv : v ≠ 0) (hv0 : v 0 = 0) :
    ¬ (affineLineParam (ZMod p) a v : Set (Fin 3 → ZMod p)) ⊆
        (initialSetFinset p : Set (Fin 3 → ZMod p)) := by
  intro hsub
  have hv_yz : (![v 1, v 2] : Fin 2 → ZMod p) ≠ 0 := fun h0 ↦ hv <| by
    ext m; fin_cases m <;> [exact hv0; exact congrFun h0 0; exact congrFun h0 1]
  apply isLineFree_initialLayer hp (a 0)
    (affineLineParam (ZMod p) ![a 1, a 2] ![v 1, v 2]) (isAffineLine_affineLineParam hv_yz)
  intro yz hyz; rw [SetLike.mem_coe, mem_affineLineParam_iff] at hyz
  rcases hyz with ⟨t, rfl⟩
  have hmem : a + t • v ∈ initialSetFinset p := hsub (add_smul_mem_affineLineParam a v t)
  rw [mem_initialSetFinset_iff] at hmem
  have hx0 : (a + t • v) 0 = a 0 := by simp [hv0]
  have hxy : (![(a + t • v) 1, (a + t • v) 2] : Fin 2 → ZMod p) =
      ![a 1, a 2] + t • ![v 1, v 2] := by ext m; fin_cases m <;> simp
  rwa [hx0, hxy] at hmem

private theorem lineLayerPt_top_mem {p : ℕ} [Fact p.Prime] (hp : 17 ≤ p)
    {a v : Fin 3 → ZMod p} (hv0 : v 0 ≠ 0)
    (hsub : (affineLineParam (ZMod p) a v : Set (Fin 3 → ZMod p)) ⊆
      (initialSetFinset p : Set (Fin 3 → ZMod p))) :
    lineLayerPt a v ((p - 1 : ℕ) : ZMod p) 1 ∈ zmodInterval p 0 (blockL p * blockR p - 1) ∧
      lineLayerPt a v ((p - 1 : ℕ) : ZMod p) 2 ∈ zmodStepSet p (blockR p) (blockS p) ∧
      lineLayerPt a v ((p - 1 : ℕ) : ZMod p) 1 ≠ ((p - 1 : ℕ) : ZMod p) ∧
      lineLayerPt a v ((p - 1 : ℕ) : ZMod p) 2 ≠ ((p - 1 : ℕ) : ZMod p) := by
  let p1 : ZMod p := ((p - 1 : ℕ) : ZMod p)
  have hP₀ : lineLayerPt a v p1 ∈ initialSetFinset p := hsub (lineLayerPt_mem a v p1)
  rw [mem_initialSetFinset_iff, lineLayerPt_zero a hv0 p1, initialLayer_top (by omega),
    mem_planarProd_iff, Matrix.cons_val_zero, Matrix.cons_val_one] at hP₀
  rcases hP₀ with ⟨hj_int, hk_step⟩
  have hlr := blockL_mul_blockR_pred_lt_pred hp; have hsr := blockS_mul_blockR_le p
  refine ⟨hj_int, hk_step, fun heq ↦ ?_,
    fun heq ↦ notMem_zmodStepSet_pred (by omega) (heq ▸ hk_step)⟩
  have hmem := heq ▸ hj_int
  rw [mem_zmodInterval_iff_val (by omega), ZMod.val_natCast_of_lt (by omega)] at hmem; omega

private theorem hit_pred_middle {p : ℕ} [Fact p.Prime] (hp : 2 ≤ p)
    {a v : Fin 3 → ZMod p} (hv0 : v 0 ≠ 0)
    (hsub : (affineLineParam (ZMod p) a v : Set (Fin 3 → ZMod p)) ⊆
      (initialSetFinset p : Set (Fin 3 → ZMod p)))
    {i : ZMod p} (hi_ne : i ≠ ((p - 1 : ℕ) : ZMod p)) (m : Fin 2)
    (hi_hit : (![lineLayerPt a v i 1, lineLayerPt a v i 2] : Fin 2 → ZMod p) m =
      ((p - 1 : ℕ) : ZMod p)) :
    i ∈ zmodInterval p (p - blockL p - 1) (p - 2) ∧
      ![lineLayerPt a v i 1, lineLayerPt a v i 2] ∉ specialBlockingLayer p i.val := by
  have hi_hi : i.val ≤ p - 2 := val_le_sub_two_of_ne_pred hp hi_ne
  have hPi : lineLayerPt a v i ∈ initialSetFinset p := hsub (lineLayerPt_mem a v i)
  rw [mem_initialSetFinset_iff, lineLayerPt_zero a hv0 i] at hPi
  have hi_lo : p - blockL p - 1 ≤ i.val := by
    by_contra hlt
    rw [initialLayer_of_le (by omega), mem_standardSquare_iff] at hPi
    exact hPi m (hi_hit.trans (natCast_pred_eq_neg_one (by omega)))
  rw [initialLayer_of_middle hp hi_lo hi_hi, Finset.mem_sdiff] at hPi
  exact ⟨(mem_zmodInterval_iff_val (by omega)).mpr ⟨hi_lo, hi_hi⟩, hPi.2⟩

/-- For prime `p ≥ 17`, no affine line `affineLineParam (ZMod p) a v` with `v 0 ≠ 0`, `v 1 = 0`,
and `v 2 = 0` is contained in `initialSetFinset p`. -/
theorem not_subset_initialSetFinset_of_dir_one_zero_two_zero {p : ℕ} [Fact p.Prime] (hp : 17 ≤ p)
    {a v : Fin 3 → ZMod p} (hv0 : v 0 ≠ 0) (hv1 : v 1 = 0) (hv2 : v 2 = 0) :
    ¬ (affineLineParam (ZMod p) a v : Set (Fin 3 → ZMod p)) ⊆
        (initialSetFinset p : Set (Fin 3 → ZMod p)) := by
  intro hsub
  obtain ⟨hj_int, hk_step, _, _⟩ := lineLayerPt_top_mem hp hv0 hsub
  let p1 : ZMod p := ((p - 1 : ℕ) : ZMod p)
  have hr4 := four_le_blockR hp; have hl1 := one_le_blockL hp
  have hl2 := blockL_add_two_le (by omega : 2 ≤ p); have hlr := blockL_mul_blockR_pred_lt_pred hp
  set j := lineLayerPt a v p1 1; set k := lineLayerPt a v p1 2
  set r := blockR p; set ℓ := blockL p
  have hj_lt : j.val ≤ ℓ * r - 1 := ((mem_zmodInterval_iff_val (by omega)).mp hj_int).2
  have hj_lt_lr : j.val < ℓ * r := by have := Nat.mul_pos hl1 (by omega : 0 < r); omega
  let a_idx := j.val / r; let b_idx := j.val % r
  have ha_lt : a_idx < ℓ := (Nat.div_lt_iff_lt_mul (by omega)).mpr hj_lt_lr
  have hb_lt : b_idx < r := Nat.mod_lt j.val (by omega)
  have hj_div : r * a_idx + b_idx = j.val := Nat.div_add_mod j.val r
  let i_nat := (p - ℓ - 1) + a_idx
  have hi_lo : p - blockL p - 1 ≤ i_nat := Nat.le_add_right _ _
  let i : ZMod p := (i_nat : ZMod p)
  have hi_val : i.val = i_nat := ZMod.val_natCast_of_lt (by omega)
  have hPi : lineLayerPt a v i ∈ initialSetFinset p := hsub (lineLayerPt_mem a v i)
  have hPi1 : lineLayerPt a v i 1 = j := by
    have h := lineLayerPt_coord_sub a v i p1 1; rw [hv1, mul_zero, sub_eq_zero] at h; exact h
  have hPi2 : lineLayerPt a v i 2 = k := by
    have h := lineLayerPt_coord_sub a v i p1 2; rw [hv2, mul_zero, sub_eq_zero] at h; exact h
  rw [mem_initialSetFinset_iff, lineLayerPt_zero a hv0 i, hPi1, hPi2,
    initialLayer_of_middle (by omega) (by omega) (by omega), hi_val, Finset.mem_sdiff] at hPi
  apply hPi.2; rw [mem_specialBlockingLayer_iff]; right; left
  have hshift : specialShift p i_nat = a_idx * r := by rw [specialShift_def]; congr 1; omega
  refine ⟨Or.inr ?_, hk_step⟩
  rw [Matrix.cons_val_zero, hshift, show blockR p = r from rfl, mem_zmodInterval_iff_val (by
    have hmul : (a_idx + 1) * r ≤ ℓ * r := Nat.mul_le_mul_right r ha_lt
    have : a_idx * r + r = (a_idx + 1) * r := by ring
    omega)]
  have hj_ar : a_idx * r + b_idx = j.val := by linear_combination hj_div
  exact ⟨by omega, by omega⟩

/-- For prime `p ≥ 17`, no affine line `affineLineParam (ZMod p) a v` with `v 0 ≠ 0`, `v 1 = 0`,
and `v 2 ≠ 0` is contained in `initialSetFinset p`. -/
theorem not_subset_initialSetFinset_of_dir_one_eq_zero {p : ℕ} [Fact p.Prime] (hp : 17 ≤ p)
    {a v : Fin 3 → ZMod p} (hv0 : v 0 ≠ 0) (hv1 : v 1 = 0) (hv2 : v 2 ≠ 0) :
    ¬ (affineLineParam (ZMod p) a v : Set (Fin 3 → ZMod p)) ⊆
        (initialSetFinset p : Set (Fin 3 → ZMod p)) := by
  intro hsub
  obtain ⟨hj_int, _, _, hk_ne⟩ := lineLayerPt_top_mem hp hv0 hsub
  let p1 : ZMod p := ((p - 1 : ℕ) : ZMod p)
  obtain ⟨i, hi_ne, hi_hit⟩ := lineLayerPt_hit hv0 hv2 p1 p1 hk_ne
  obtain ⟨_, hnot_block⟩ := hit_pred_middle (by omega) hv0 hsub hi_ne 1 hi_hit
  have hPi1 : lineLayerPt a v i 1 = lineLayerPt a v p1 1 := by
    have h := lineLayerPt_coord_sub a v i p1 1; rw [hv1, mul_zero, sub_eq_zero] at h; exact h
  exact hnot_block (mem_specialBlockingLayer_iff.mpr (Or.inr (Or.inr ⟨hPi1.symm ▸ hj_int, hi_hit⟩)))

/-- For prime `p ≥ 17`, no affine line `affineLineParam (ZMod p) a v` with `v 0 ≠ 0`, `v 1 ≠ 0`,
and `v 2 = 0` is contained in `initialSetFinset p`. -/
theorem not_subset_initialSetFinset_of_dir_two_eq_zero {p : ℕ} [Fact p.Prime] (hp : 17 ≤ p)
    {a v : Fin 3 → ZMod p} (hv0 : v 0 ≠ 0) (hv1 : v 1 ≠ 0) (hv2 : v 2 = 0) :
    ¬ (affineLineParam (ZMod p) a v : Set (Fin 3 → ZMod p)) ⊆
        (initialSetFinset p : Set (Fin 3 → ZMod p)) := by
  intro hsub
  obtain ⟨_, hk_step, hj_ne, _⟩ := lineLayerPt_top_mem hp hv0 hsub
  let p1 : ZMod p := ((p - 1 : ℕ) : ZMod p)
  obtain ⟨i, hi_ne, hi_hit⟩ := lineLayerPt_hit hv0 hv1 p1 p1 hj_ne
  obtain ⟨_, hnot_block⟩ := hit_pred_middle (by omega) hv0 hsub hi_ne 0 hi_hit
  have hPi2 : lineLayerPt a v i 2 = lineLayerPt a v p1 2 := by
    have h := lineLayerPt_coord_sub a v i p1 2; rw [hv2, mul_zero, sub_eq_zero] at h; exact h
  exact hnot_block (mem_specialBlockingLayer_iff.mpr
    (Or.inr (Or.inl ⟨Or.inl hi_hit, hPi2.symm ▸ hk_step⟩)))

/-- For prime `p ≥ 17`, every affine line `affineLineParam (ZMod p) a v` contained in
`initialSetFinset p` with `v 0 ≠ 0`, `v 1 ≠ 0`, and `v 2 ≠ 0` intersects `tripleVaryDeletion p`. -/
theorem exists_mem_tripleVaryDeletion_of_subset_initialSetFinset {p : ℕ} [Fact p.Prime]
    (hp : 17 ≤ p) {a v : Fin 3 → ZMod p} (hv0 : v 0 ≠ 0) (hv1 : v 1 ≠ 0) (hv2 : v 2 ≠ 0)
    (hsub : (affineLineParam (ZMod p) a v : Set (Fin 3 → ZMod p)) ⊆
      (initialSetFinset p : Set (Fin 3 → ZMod p))) :
    ∃ x ∈ affineLineParam (ZMod p) a v, x ∈ tripleVaryDeletion p := by
  obtain ⟨_, hk_step, hj_ne, hk_ne⟩ := lineLayerPt_top_mem hp hv0 hsub
  let p1 : ZMod p := ((p - 1 : ℕ) : ZMod p)
  obtain ⟨i₁, hi₁_ne, hi₁_hit⟩ := lineLayerPt_hit hv0 hv1 p1 p1 hj_ne
  obtain ⟨i₂, hi₂_ne, hi₂_hit⟩ := lineLayerPt_hit hv0 hv2 p1 p1 hk_ne
  obtain ⟨hi₁_int, hP₁_not_block⟩ := hit_pred_middle (by omega) hv0 hsub hi₁_ne 0 hi₁_hit
  obtain ⟨hi₂_int, _⟩ := hit_pred_middle (by omega) hv0 hsub hi₂_ne 1 hi₂_hit
  have hi₁_ne_i₂ : i₁ ≠ i₂ := fun heq ↦ hP₁_not_block <| by
    rw [mem_specialBlockingLayer_iff]; left
    have hP₁₂ : lineLayerPt a v i₁ 2 = p1 := by simpa [heq] using hi₂_hit
    simp [hi₁_hit, hP₁₂]
  set k := lineLayerPt a v p1 2
  set k₁ := lineLayerPt a v i₁ 2
  have h1 : k₁ - p1 = ((i₁ - i₂) / v 0) * v 2 := by
    simpa [k₁, hi₂_hit] using lineLayerPt_coord_sub a v i₁ i₂ 2
  have h2 : k - p1 = ((p1 - i₂) / v 0) * v 2 := by
    simpa [k, hi₂_hit] using lineLayerPt_coord_sub a v p1 i₂ 2
  have hp1_i₂ : p1 - i₂ ≠ 0 := sub_ne_zero.mpr hi₂_ne.symm
  have hk_p1 : k - p1 ≠ 0 := sub_ne_zero.mpr hk_ne
  have hcol_div : (i₁ - i₂) / (p1 - i₂) = (k₁ - p1) / (k - p1) := by rw [h1, h2]; field_simp
  have hk₁_eq : k₁ = badThirdCoord p i₁ i₂ k := by
    rw [badThirdCoord_eq_div, show ((p - 1 : ℕ) : ZMod p) = p1 from rfl, hcol_div,
      div_mul_cancel₀ _ hk_p1, add_sub_cancel]
  refine ⟨lineLayerPt a v i₁, lineLayerPt_mem a v i₁, mem_tripleVaryDeletion_iff.mpr
    ⟨i₁, hi₁_int, i₂, hi₂_int, k, hk_step, hi₁_ne_i₂, ?_⟩⟩
  ext m; fin_cases m
  · exact lineLayerPt_zero a hv0 i₁
  · exact hi₁_hit
  · exact hk₁_eq

/-- Every planar point deleted from layer `i₁` by `tripleVaryDeletion p` has first coordinate
`((p - 1 : ℕ) : ZMod p)`. -/
theorem mem_layerSet_tripleVaryDeletion_fst {p : ℕ} [NeZero p] {i₁ : ZMod p}
    {yz : Fin 2 → ZMod p} (hyz : yz ∈ layerSet (tripleVaryDeletion p) i₁) :
    yz 0 = ((p - 1 : ℕ) : ZMod p) := by
  rw [mem_layerSet_iff, mem_tripleVaryDeletion_iff] at hyz
  rcases hyz with ⟨_, _, _, _, _, _, _, heq⟩
  simpa using congrFun heq 1

/-- For `17 ≤ p`, at most `(blockL p - 1) * (blockS p + 1)` points are removed from any single
layer `i₁` by `tripleVaryDeletion p`. -/
theorem card_layerSet_tripleVaryDeletion_le {p : ℕ} [NeZero p] (hp : 17 ≤ p) (i₁ : ZMod p) :
    (layerSet (tripleVaryDeletion p) i₁).card ≤ (blockL p - 1) * (blockS p + 1) := by
  have hl2 := blockL_add_two_le (by omega : 2 ≤ p)
  have hr4 := four_le_blockR hp; have hsr := blockS_mul_blockR_le p
  set I := zmodInterval p (p - blockL p - 1) (p - 2)
  set K := zmodStepSet p (blockR p) (blockS p)
  by_cases hi₁ : i₁ ∈ I
  · let f : ZMod p × ZMod p → Fin 2 → ZMod p :=
      fun x ↦ ![((p - 1 : ℕ) : ZMod p), badThirdCoord p i₁ x.1 x.2]
    have hsub : layerSet (tripleVaryDeletion p) i₁ ⊆ ((I.erase i₁) ×ˢ K).image f := by
      intro yz hyz; rw [mem_layerSet_iff, mem_tripleVaryDeletion_iff] at hyz
      rcases hyz with ⟨i₁', _, i₂, hi₂, k, hk, hne, heq⟩
      have hi_eq : i₁ = i₁' := by simpa using congrFun heq 0
      subst hi_eq
      refine Finset.mem_image.mpr ⟨(i₂, k), Finset.mem_product.mpr
        ⟨Finset.mem_erase.mpr ⟨hne.symm, hi₂⟩, hk⟩, ?_⟩
      ext m; fin_cases m
      · simpa [f] using (congrFun heq 1).symm
      · simpa [f] using (congrFun heq 2).symm
    have hI_card : (I.erase i₁).card = blockL p - 1 := by
      rw [Finset.card_erase_of_mem hi₁, card_zmodInterval (by omega)]; omega
    have hK_card : K.card = blockS p + 1 := card_zmodStepSet (by omega) (by omega)
    calc
      (layerSet (tripleVaryDeletion p) i₁).card ≤ (((I.erase i₁) ×ˢ K).image f).card :=
        Finset.card_le_card hsub
      _ ≤ ((I.erase i₁) ×ˢ K).card := Finset.card_image_le
      _ = (I.erase i₁).card * K.card := Finset.card_product _ _
      _ = (blockL p - 1) * (blockS p + 1) := by rw [hI_card, hK_card]
  · have hemp : layerSet (tripleVaryDeletion p) i₁ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro yz hyz
      rw [mem_layerSet_iff, mem_tripleVaryDeletion_iff] at hyz
      rcases hyz with ⟨i₁', hi₁', _, _, _, _, _, heq⟩
      have hi_eq : i₁ = i₁' := by simpa using congrFun heq 0
      exact hi₁ (hi_eq ▸ hi₁')
    rw [hemp, Finset.card_empty]; exact Nat.zero_le _

/-- For every prime `p ≥ 17`, `improvedLineFreeSet p` is line-free in `Fin 3 → ZMod p`. -/
theorem isLineFree_improvedLineFreeSet {p : ℕ} [Fact p.Prime] (hp : 17 ≤ p) :
    IsLineFree (ZMod p) (improvedLineFreeSet p : Set (Fin 3 → ZMod p)) := by
  rw [isLineFree_iff]; intro L hL hsub
  obtain ⟨a, v, hv, rfl⟩ := hL.exists_eq_affineLineParam
  have hsub_init : (affineLineParam (ZMod p) a v : Set (Fin 3 → ZMod p)) ⊆
      (initialSetFinset p : Set (Fin 3 → ZMod p)) :=
    hsub.trans (Finset.coe_subset.mpr (improvedLineFreeSet_subset_initialSetFinset p))
  by_cases hv0 : v 0 = 0
  · exact not_subset_initialSetFinset_of_dir_zero_eq_zero hp hv hv0 hsub_init
  · by_cases hv1 : v 1 = 0
    · by_cases hv2 : v 2 = 0
      · exact not_subset_initialSetFinset_of_dir_one_zero_two_zero hp hv0 hv1 hv2 hsub_init
      · exact not_subset_initialSetFinset_of_dir_one_eq_zero hp hv0 hv1 hv2 hsub_init
    · by_cases hv2 : v 2 = 0
      · exact not_subset_initialSetFinset_of_dir_two_eq_zero hp hv0 hv1 hv2 hsub_init
      · obtain ⟨x, hxL, hxD⟩ :=
          exists_mem_tripleVaryDeletion_of_subset_initialSetFinset hp hv0 hv1 hv2 hsub_init
        exact (mem_improvedLineFreeSet_iff.mp (hsub hxL)).2 hxD

/-- For every prime `p ≥ 17`, `improvedLineFreeSet p` contains no nontrivial `p`-term arithmetic
progression in `Fin 3 → ZMod p`. -/
theorem isAPFree_improvedLineFreeSet {p : ℕ} [Fact p.Prime] (hp : 17 ≤ p) :
    IsAPFree p (improvedLineFreeSet p : Set (Fin 3 → ZMod p)) :=
  isAPFree_prime_iff_isLineFree.mpr (isLineFree_improvedLineFreeSet hp)

end LineFreeness

/-! ### 2. Real parameter and cardinality lower bounds -/

section RealBounds

/-- Real lower and upper bounds `√p - 1 ≤ blockR p ≤ √p` for all `p : ℕ`. -/
theorem blockR_real_bounds (p : ℕ) :
    Real.sqrt (p : ℝ) - 1 ≤ (blockR p : ℝ) ∧ (blockR p : ℝ) ≤ Real.sqrt (p : ℝ) := by
  rw [blockR_eq_natFloor_sqrt]
  exact ⟨by linarith [Nat.lt_floor_add_one (Real.sqrt (p : ℝ))],
    Nat.floor_le (Real.sqrt_nonneg (p : ℝ))⟩

/-- Real lower and upper bounds `√p - 2 ≤ blockS p ≤ √p + 2` for `5 ≤ p`. -/
theorem blockS_real_bounds {p : ℕ} (hp : 5 ≤ p) :
    Real.sqrt (p : ℝ) - 2 ≤ (blockS p : ℝ) ∧ (blockS p : ℝ) ≤ Real.sqrt (p : ℝ) + 2 := by
  rw [blockS_eq_natFloor (by omega)]
  set q := Real.sqrt (p : ℝ)
  have hq_sq : q * q = (p : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg p)
  have hq2 : 2 ≤ q := Real.le_sqrt_of_sq_le (by exact_mod_cast (by omega : 4 ≤ p))
  have hr_bounds := blockR_real_bounds p
  have hr2 : 2 ≤ blockR p := by rw [blockR_def, Nat.le_sqrt]; omega
  have hr_pos : (0 : ℝ) < (blockR p : ℝ) := by exact_mod_cast (by omega : 0 < blockR p)
  have hdiv_nonneg : 0 ≤ ((p : ℝ) - 2) / (blockR p : ℝ) :=
    div_nonneg (by exact_mod_cast (by omega : 0 ≤ (p : ℤ) - 2)) hr_pos.le
  constructor
  · have h1 : q - 1 ≤ ((p : ℝ) - 2) / q := (le_div_iff₀ (by linarith)).mpr (by linarith)
    have h2 : ((p : ℝ) - 2) / q ≤ ((p : ℝ) - 2) / (blockR p : ℝ) :=
      div_le_div_of_nonneg_left (by exact_mod_cast (by omega : 0 ≤ (p : ℤ) - 2)) hr_pos hr_bounds.2
    linarith [Nat.lt_floor_add_one (((p : ℝ) - 2) / (blockR p : ℝ))]
  · have h1 : (⌊((p : ℝ) - 2) / (blockR p : ℝ)⌋₊ : ℝ) ≤ ((p : ℝ) - 2) / (blockR p : ℝ) :=
      Nat.floor_le hdiv_nonneg
    have h2 : ((p : ℝ) - 2) / (blockR p : ℝ) ≤ (p : ℝ) / (blockR p : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hr_pos.le
    have h3 : (p : ℝ) / (blockR p : ℝ) ≤ (p : ℝ) / (q - 1) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg p) (by linarith) hr_bounds.1
    have h4 : (p : ℝ) / (q - 1) ≤ q + 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    linarith

/-- Real lower and upper bounds `(1 / 4) √p - 1 ≤ blockL p ≤ (1 / 4) √p` for all `p : ℕ`. -/
theorem blockL_real_bounds (p : ℕ) :
    (1 / 4 : ℝ) * Real.sqrt (p : ℝ) - 1 ≤ (blockL p : ℝ) ∧
      (blockL p : ℝ) ≤ (1 / 4 : ℝ) * Real.sqrt (p : ℝ) := by
  rw [blockL_eq_natFloor_quarter_sqrt]
  exact ⟨by linarith [Nat.lt_floor_add_one ((1 / 4 : ℝ) * Real.sqrt (p : ℝ))],
    Nat.floor_le (by positivity)⟩

/-- For `0 ≤ x`, the real power `x ^ (3 / 2)` equals `x * √x`. -/
theorem rpow_three_halves {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((3 : ℝ) / 2) = x * Real.sqrt x := by
  rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add' hx (by norm_num),
    Real.rpow_one, Real.sqrt_eq_rpow]

/-- Real cardinality lower bound on `improvedLineFreeSet p` for `17 ≤ p`:
`p^3 - 3p^2 + (1 / 8) p^{3 / 2} - (7 / 16) p ≤ (improvedLineFreeSet p).card`. -/
theorem card_improvedLineFreeSet_real_ge {p : ℕ} [NeZero p] (hp : 17 ≤ p) :
    (p : ℝ) ^ 3 - 3 * (p : ℝ) ^ 2 + (1 / 8 : ℝ) * (p : ℝ) ^ ((3 : ℝ) / 2) -
        (7 / 16 : ℝ) * (p : ℝ) ≤
      ((improvedLineFreeSet p).card : ℝ) := by
  have hint :
      ((p : ℝ) - (blockL p : ℝ) - 1) * ((p : ℝ) - 1) ^ 2 +
          (blockL p : ℝ) * ((p : ℝ) ^ 2 - (p : ℝ) -
            ((blockS p : ℝ) + 1) * ((blockR p : ℝ) + (blockL p : ℝ)) -
            (blockL p : ℝ) * (blockR p : ℝ) + 1) +
          ((blockS p : ℝ) + 1) * ((blockL p : ℝ) * (blockR p : ℝ)) ≤
        ((improvedLineFreeSet p).card : ℝ) := by
    exact_mod_cast card_improvedLineFreeSet_ge p hp
  have hP_ge : (17 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hq4_raw : 4 ≤ Real.sqrt (p : ℝ) :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast (by omega : 16 ≤ p))
  have hl2_raw : (blockL p : ℝ) + 2 ≤ (p : ℝ) := by
    exact_mod_cast blockL_add_two_le (by omega : 2 ≤ p)
  obtain ⟨hR_lo, hR_hi⟩ := blockR_real_bounds p
  obtain ⟨hS_lo, hS_hi⟩ := blockS_real_bounds (by omega : 5 ≤ p)
  obtain ⟨hL_lo, hL_hi⟩ := blockL_real_bounds p
  have hL_nonneg : 0 ≤ (blockL p : ℝ) := Nat.cast_nonneg _
  have hR_nonneg : 0 ≤ (blockR p : ℝ) := Nat.cast_nonneg _
  have hS_nonneg : 0 ≤ (blockS p : ℝ) := Nat.cast_nonneg _
  have hq_sq : Real.sqrt (p : ℝ) ^ 2 = (p : ℝ) := Real.sq_sqrt (Nat.cast_nonneg p)
  rw [rpow_three_halves (Nat.cast_nonneg p)]
  set P := (p : ℝ); set q := Real.sqrt P
  set R := (blockR p : ℝ); set S := (blockS p : ℝ); set L := (blockL p : ℝ)
  have hterm1 : (P - L - 1) * (P ^ 2 - 2 * P) ≤ (P - L - 1) * (P - 1) ^ 2 := by nlinarith
  have hsrl : (S + 1) * (R + L) ≤ (q + 3) * ((5 / 4 : ℝ) * q) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
  have hlr : L * R ≤ (1 / 4 : ℝ) * P := by
    have := mul_le_mul hL_hi hR_hi hR_nonneg (by positivity); nlinarith
  have hterm2 : L * (P ^ 2 - (5 / 2 : ℝ) * P - (15 / 4 : ℝ) * q) ≤
      L * (P ^ 2 - P - (S + 1) * (R + L) - L * R + 1) :=
    mul_le_mul_of_nonneg_left (by nlinarith) hL_nonneg
  have hterm3 : (1 / 4 : ℝ) * (P * q) - (3 / 2 : ℝ) * P ≤ (S + 1) * (L * R) := by
    have hsr : (q - 1) ^ 2 ≤ (S + 1) * R := by
      rw [sq]; exact mul_le_mul (by linarith) hR_lo (by linarith) (by linarith)
    have hprod : (q - 1) ^ 2 * ((1 / 4 : ℝ) * q - 1) ≤ ((S + 1) * R) * L :=
      mul_le_mul hsr hL_lo (by linarith) (by positivity)
    have hexp : (q - 1) ^ 2 * ((1 / 4 : ℝ) * q - 1) =
        (1 / 4 : ℝ) * (P * q) - (3 / 2 : ℝ) * P + (9 / 4 : ℝ) * q - 1 := by
      linear_combination ((1 / 4 : ℝ) * q - 3 / 2) * hq_sq
    linarith [show ((S + 1) * R) * L = (S + 1) * (L * R) by ring]
  have hfinal : P ^ 3 - 3 * P ^ 2 + (1 / 8 : ℝ) * (P * q) - (7 / 16 : ℝ) * P ≤
      (P - L - 1) * (P ^ 2 - 2 * P) + L * (P ^ 2 - (5 / 2 : ℝ) * P - (15 / 4 : ℝ) * q) +
        ((1 / 4 : ℝ) * (P * q) - (3 / 2 : ℝ) * P) := by
    have := mul_le_mul_of_nonneg_right hL_hi (by linarith : 0 ≤ P)
    have := mul_le_mul_of_nonneg_right hL_hi (by linarith : 0 ≤ q)
    nlinarith
  linarith

/-- For integers `3 ≤ p < 17`, the hypercube cardinality `(p - 1)^3` already satisfies
`p^3 - 3p^2 + (1 / 8) p^{3 / 2} - (7 / 16) p ≤ (p - 1)^3`. -/
theorem small_prime_hypercube_bound {p : ℕ} (hp3 : 3 ≤ p) (hp17 : p < 17) :
    (p : ℝ) ^ 3 - 3 * (p : ℝ) ^ 2 + (1 / 8 : ℝ) * (p : ℝ) ^ ((3 : ℝ) / 2) -
        (7 / 16 : ℝ) * (p : ℝ) ≤ ((p - 1 : ℕ) : ℝ) ^ 3 := by
  have hq4 : Real.sqrt (p : ℝ) ≤ 4 :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by exact_mod_cast (by omega : p ≤ 16)⟩
  have hp_real : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
  have hsub : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  rw [rpow_three_halves (Nat.cast_nonneg p), hsub]; nlinarith

end RealBounds

/-! ### 3. Main lower bounds on `r_p(𝔽_p^3)` and upper bounds on `a_2(3, p)` -/

section MainResults

/-- For every prime `p ≥ 3`, the maximum size `maxAPFreeCard p 3 (ZMod p)` of a `p`-AP-free subset
of `Fin 3 → ZMod p` satisfies
`p^3 - 3p^2 + (1 / 8) p^{3 / 2} - (7 / 16) p ≤ maxAPFreeCard p 3 (ZMod p)`. -/
theorem maxAPFreeCard_three_ge (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) :
    (p : ℝ) ^ 3 - 3 * (p : ℝ) ^ 2 + (1 / 8 : ℝ) * (p : ℝ) ^ ((3 : ℝ) / 2) -
        (7 / 16 : ℝ) * (p : ℝ) ≤ (maxAPFreeCard p 3 (ZMod p) : ℝ) := by
  rcases lt_or_ge p 17 with hlt | h17
  · exact (small_prime_hypercube_bound hp hlt).trans
      (by exact_mod_cast pow_pred_le_maxAPFreeCard p 3)
  · exact (card_improvedLineFreeSet_real_ge h17).trans
      (by exact_mod_cast (isAPFree_improvedLineFreeSet h17).card_le_maxAPFreeCard)

/-- For every prime `p ≥ 3`, the maximum size `maxLineFreeCard 3 (ZMod p)` of a line-free subset of
`Fin 3 → ZMod p` satisfies
`p^3 - 3p^2 + (1 / 8) p^{3 / 2} - (7 / 16) p ≤ maxLineFreeCard 3 (ZMod p)`. -/
theorem maxLineFreeCard_three_zmod_ge (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) :
    (p : ℝ) ^ 3 - 3 * (p : ℝ) ^ 2 + (1 / 8 : ℝ) * (p : ℝ) ^ ((3 : ℝ) / 2) -
        (7 / 16 : ℝ) * (p : ℝ) ≤ (maxLineFreeCard 3 (ZMod p) : ℝ) := by
  rw [← maxAPFreeCard_prime_eq_maxLineFreeCard]; exact maxAPFreeCard_three_ge p hp

/-- Shifted hypercube form of the main lower bound for all primes `p ≥ 3`:
`(p - 1)^3 + (1 / 8) p^{3 / 2} - (55 / 16) p + 1 ≤ maxAPFreeCard p 3 (ZMod p)`. -/
theorem maxAPFreeCard_three_ge_sub_one_pow (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) :
    ((p : ℝ) - 1) ^ 3 + (1 / 8 : ℝ) * (p : ℝ) ^ ((3 : ℝ) / 2) -
        (55 / 16 : ℝ) * (p : ℝ) + 1 ≤ (maxAPFreeCard p 3 (ZMod p) : ℝ) := by
  linarith [maxAPFreeCard_three_ge p hp]

/-- The `atTop` filter on the subtype `{p : ℕ // p.Prime}` of prime numbers is nontrivial. -/
theorem primeSubtype_atTop_neBot :
    Filter.NeBot (Filter.atTop : Filter {p : ℕ // p.Prime}) := by
  have : Nonempty {p : ℕ // p.Prime} := ⟨⟨2, Nat.prime_two⟩⟩; exact Filter.atTop_neBot

/-- The prime-restricted `atTop` filter `Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime}` is
nontrivial. -/
theorem atTop_inf_prime_neBot :
    Filter.NeBot (Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime}) := by
  rw [Filter.inf_principal_neBot_iff]; intro S hS
  obtain ⟨N, hN⟩ := Filter.mem_atTop_sets.mp hS
  obtain ⟨p, hpN, hp_prime⟩ := Nat.exists_infinite_primes N
  exact ⟨p, hN p hpN, hp_prime⟩

private theorem const_mul_isBigO {α : Type*} (l : Filter α) {c : ℝ} (hc : 0 ≤ c) (f : α → ℝ) :
    (fun x ↦ c * f x) =O[l] f :=
  Asymptotics.isBigO_iff.mpr ⟨c, Filter.Eventually.of_forall fun x ↦ by
    rw [norm_mul, Real.norm_of_nonneg hc]⟩

/-- Asymptotic superlinear lower bound as the prime `p` tends to infinity: there exists an error
term `E = O(p)` on `{p : ℕ // p.Prime}` such that eventually
`(p - 1)^3 + (1 / 8) p^{3 / 2} - E(p) ≤ maxAPFreeCard p 3 (ZMod p)`. -/
theorem maxAPFreeCard_three_asymptotic :
    ∃ E : {p : ℕ // p.Prime} → ℝ,
      E =O[Filter.atTop] (fun p : {p : ℕ // p.Prime} ↦ (p.1 : ℝ)) ∧
      ∀ᶠ p : {p : ℕ // p.Prime} in Filter.atTop,
        ((p.1 : ℝ) - 1) ^ 3 + (1 / 8 : ℝ) * (p.1 : ℝ) ^ ((3 : ℝ) / 2) - E p ≤
          (let _ : Fact p.1.Prime := ⟨p.2⟩
           maxAPFreeCard p.1 3 (ZMod p.1) : ℝ) := by
  have : Nonempty {p : ℕ // p.Prime} := ⟨⟨2, Nat.prime_two⟩⟩
  refine ⟨fun p ↦ (55 / 16 : ℝ) * (p.1 : ℝ), const_mul_isBigO _ (by norm_num) _,
    Filter.eventually_atTop.mpr ⟨⟨3, Nat.prime_three⟩, fun p hp ↦ ?_⟩⟩
  let _ : Fact p.1.Prime := ⟨p.2⟩; have hp3 : 3 ≤ p.1 := hp
  linarith [maxAPFreeCard_three_ge_sub_one_pow p.1 hp3]

/-- Quantitative upper bound on the `2`-blocking number of `Fin 3 → ZMod p` for every prime
`p ≥ 3`: `affineBlockingNumber 2 3 (ZMod p) ≤ 3p^2 - (1 / 8) p^{3 / 2} + (7 / 16) p`. -/
theorem affineBlockingNumber_two_three_zmod_le (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) :
    (affineBlockingNumber 2 3 (ZMod p) : ℝ) ≤
      3 * (p : ℝ) ^ 2 - (1 / 8 : ℝ) * (p : ℝ) ^ ((3 : ℝ) / 2) + (7 / 16 : ℝ) * (p : ℝ) := by
  have hsum : (affineBlockingNumber 2 3 (ZMod p) : ℝ) + (maxAPFreeCard p 3 (ZMod p) : ℝ) =
      (p : ℝ) ^ 3 := by
    exact_mod_cast affineBlockingNumber_add_maxAPFreeCard (p := p) (n := 3) (by omega)
  linarith [maxAPFreeCard_three_ge p hp]

/-- Quantitative upper bound on `a_2(3, p)` (`affineBlockingNumberPrimePow 2 3 p`) for every prime
`p ≥ 3`: `affineBlockingNumberPrimePow 2 3 p ≤ 3p^2 - (1 / 8) p^{3 / 2} + (7 / 16) p`. -/
theorem affineBlockingNumberPrimePow_two_three_le (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) :
    (affineBlockingNumberPrimePow 2 3 p : ℝ) ≤
      3 * (p : ℝ) ^ 2 - (1 / 8 : ℝ) * (p : ℝ) ^ ((3 : ℝ) / 2) + (7 / 16 : ℝ) * (p : ℝ) := by
  rw [affineBlockingNumberPrimePow_prime]; exact affineBlockingNumber_two_three_zmod_le p hp

/-- Asymptotic upper bound on `a_2(3, p)` along primes `p → ∞`: there exists `E : ℕ → ℝ` with
`E = O(p)` along `Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime}` such that eventually
`affineBlockingNumberPrimePow 2 3 p ≤ 3p^2 - (1 / 8) p^{3 / 2} + E(p)`. -/
theorem affineBlockingNumberPrimePow_two_three_asymptotic :
    ∃ E : ℕ → ℝ,
      E =O[Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime}] (fun p : ℕ ↦ (p : ℝ)) ∧
      ∀ᶠ p in Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime},
        (affineBlockingNumberPrimePow 2 3 p : ℝ) ≤
          3 * (p : ℝ) ^ 2 - (1 / 8 : ℝ) * (p : ℝ) ^ ((3 : ℝ) / 2) + E p := by
  refine ⟨fun p ↦ (7 / 16 : ℝ) * (p : ℝ), const_mul_isBigO _ (by norm_num) _, ?_⟩
  rw [Filter.eventually_inf_principal]
  exact Filter.eventually_atTop.mpr ⟨3, fun p hp3 hp_prime ↦
    let _ : Fact p.Prime := ⟨hp_prime⟩; affineBlockingNumberPrimePow_two_three_le p hp3⟩

/-- Prime-subtype formulation of the asymptotic upper bound on `a_2(3, p)` as `p → ∞`. -/
theorem affineBlockingNumberPrimePow_two_three_asymptotic_primeSubtype :
    ∃ E : {p : ℕ // p.Prime} → ℝ,
      E =O[Filter.atTop] (fun p : {p : ℕ // p.Prime} ↦ (p.1 : ℝ)) ∧
      ∀ᶠ p : {p : ℕ // p.Prime} in Filter.atTop,
        (affineBlockingNumberPrimePow 2 3 p.1 : ℝ) ≤
          3 * (p.1 : ℝ) ^ 2 - (1 / 8 : ℝ) * (p.1 : ℝ) ^ ((3 : ℝ) / 2) + E p := by
  have : Nonempty {p : ℕ // p.Prime} := ⟨⟨2, Nat.prime_two⟩⟩
  exact ⟨fun p ↦ (7 / 16 : ℝ) * (p.1 : ℝ), const_mul_isBigO _ (by norm_num) _,
    Filter.eventually_atTop.mpr ⟨⟨3, Nat.prime_three⟩, fun p hp ↦
      let _ : Fact p.1.Prime := ⟨p.2⟩; affineBlockingNumberPrimePow_two_three_le p.1 hp⟩⟩

end MainResults

/-! ### 4. Concrete intended-domain instantiation (`p = 17`) -/

section SeventeenWitness

/-- Scoped primality witness for `17` enabling typeclass synthesis of `Field (ZMod 17)`. -/
scoped instance instFactPrimeSeventeen : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- Concrete line-freeness witness: at the smallest prime `p = 17` of the modified 3-dimensional
construction, `improvedLineFreeSet 17` is line-free in `Fin 3 → ZMod 17`. -/
theorem isLineFree_improvedLineFreeSet_seventeen :
    IsLineFree (ZMod 17) (improvedLineFreeSet 17 : Set (Fin 3 → ZMod 17)) :=
  isLineFree_improvedLineFreeSet (by decide)

/-- Concrete quantitative lower bound at `p = 17` instantiating the main 3-dimensional bound. -/
theorem maxAPFreeCard_three_seventeen_ge :
    (17 : ℝ) ^ 3 - 3 * (17 : ℝ) ^ 2 + (1 / 8 : ℝ) * (17 : ℝ) ^ ((3 : ℝ) / 2) -
        (7 / 16 : ℝ) * (17 : ℝ) ≤
      (maxAPFreeCard 17 3 (ZMod 17) : ℝ) :=
  maxAPFreeCard_three_ge 17 (by decide)

end SeventeenWitness

end Papers.arxiv_2605_23437
